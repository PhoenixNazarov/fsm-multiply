"""Propose edits to a .docx as tracked changes and comments.

Usage as a library (a round of edits is a small script):

    from docx_review import Doc
    d = Doc("in.docx", author="Claude")
    d.replace("В предыдущей работе", "метод валидации", "подход к валидации")
    d.rewrite("Состав этапов", "Новый текст абзаца целиком.")
    d.insert_after("Для системы из более", "Новый абзац.", like="Для системы из более")
    d.comment("Валидация", "Вопрос автору", anchor="Валидация")
    d.scale_image("Диаграмма состояний автомата A2", 0.7)
    d.replace_image("Диаграмма состояний автомата A4", "a4.png", width_cm=8)
    d.save("out.docx")

CLI:
    python docx_review.py dump in.docx            # numbered paragraphs
    python docx_review.py render in.docx outdir   # PDF + page JPEGs (changes accepted)
    python docx_review.py changes in.docx         # tracked edits as [-old-] {+new+}
    python docx_review.py verify orig.docx edited.docx  # rejecting all edits == original?

Nothing outside tracked changes and comments is modified: untouched
paragraphs are left as they are, and `verify` checks that rejecting every
proposal gives back the original document text and structure.

A paragraph is addressed by a text snippet that must occur in exactly one
paragraph (as it reads before this round's edits). Edits are word-level:
rewrite() diffs old and new text and marks only the changed words. Requires
lxml. Rendering uses LibreOffice (soffice) and pdftoppm.
"""

import copy
import datetime
import difflib
import os
import re
import shutil
import subprocess
import sys
import tempfile
import zipfile

from lxml import etree

W = "http://schemas.openxmlformats.org/wordprocessingml/2006/main"
R = "http://schemas.openxmlformats.org/officeDocument/2006/relationships"
WP = "http://schemas.openxmlformats.org/drawingml/2006/wordprocessingDrawing"
A = "http://schemas.openxmlformats.org/drawingml/2006/main"
PIC = "http://schemas.openxmlformats.org/drawingml/2006/picture"
PKG_REL = "http://schemas.openxmlformats.org/package/2006/relationships"
W14 = "http://schemas.microsoft.com/office/word/2010/wordml"
W15 = "http://schemas.microsoft.com/office/word/2012/wordml"
CT = "http://schemas.openxmlformats.org/package/2006/content-types"
NS = {"w": W, "r": R, "wp": WP, "a": A, "pic": PIC}
EMU_PER_CM = 360000


def q(tag):
    prefix, name = tag.split(":")
    return "{%s}%s" % (NS[prefix], name)


def _tokens(text):
    return re.findall(r"\w+|\s+|[^\w\s]", text)


def _sentences(text):
    return [x for x in re.split(r"(?<=[.!?;:])(?=\s)", text) if x]


def _diff(old_text, new_text):
    """Token lists and opcodes for a tracked rewrite. Sentences are matched
    first: a sentence changed by more than about half is shown as one
    deletion + one insertion; a lightly edited one is diffed word by word."""
    old_s, new_s = _sentences(old_text), _sentences(new_text)
    old_tok, new_tok, ops = [], [], []
    for op, i1, i2, j1, j2 in difflib.SequenceMatcher(None, old_s, new_s, autojunk=False).get_opcodes():
        a, b = len(old_tok), len(new_tok)
        ot = [t for x in old_s[i1:i2] for t in _tokens(x)]
        nt = [t for x in new_s[j1:j2] for t in _tokens(x)]
        old_tok += ot
        new_tok += nt
        if op == "equal":
            ops.append(("equal", a, a + len(ot), b, b + len(nt)))
        elif op == "replace" and i2 - i1 == j2 - j1:
            for k in range(i2 - i1):
                o, n = _tokens(old_s[i1 + k]), _tokens(new_s[j1 + k])
                a2 = a + sum(len(_tokens(x)) for x in old_s[i1:i1 + k])
                b2 = b + sum(len(_tokens(x)) for x in new_s[j1:j1 + k])
                ratio = difflib.SequenceMatcher(None, o, n, autojunk=False).ratio()
                if ratio < 0.6:
                    ops.append(("replace", a2, a2 + len(o), b2, b2 + len(n)))
                else:
                    ops += [(t, a2 + x1, a2 + x2, b2 + y1, b2 + y2) for t, x1, x2, y1, y2 in _merged_opcodes(o, n)]
        else:
            ops.append(("replace" if ot and nt else ("delete" if ot else "insert"), a, a + len(ot), b, b + len(nt)))
    # Join adjacent non-equal operations into one.
    merged = []
    for op in ops:
        if op[1] == op[2] and op[3] == op[4]:
            continue
        if merged and merged[-1][0] != "equal" and op[0] != "equal":
            m = merged[-1]
            merged[-1] = ("replace", m[1], op[2], m[3], op[4])
        else:
            merged.append(op)
    return old_tok, new_tok, merged


def _merged_opcodes(old_tok, new_tok):
    """Word diff where changes separated only by whitespace or a lone short word
    are merged into one deletion + one insertion, so redlines read as phrases."""
    ops = difflib.SequenceMatcher(None, old_tok, new_tok, autojunk=False).get_opcodes()

    def weak(op):
        _, i1, i2, _, _ = op
        toks = old_tok[i1:i2]
        words = [t for t in toks if not t.isspace()]
        return all(t.isspace() for t in toks) or (len(words) == 1 and len(words[0]) <= 3)

    merged = []
    for op in ops:
        merged.append(list(op))
    changed = True
    while changed:
        changed = False
        for k in range(1, len(merged) - 1):
            if merged[k][0] == "equal" and merged[k - 1][0] != "equal" and merged[k + 1][0] != "equal" \
                    and weak(merged[k]):
                a, b, c = merged[k - 1], merged[k], merged[k + 1]
                merged[k - 1:k + 2] = [["replace", a[1], c[2], a[3], c[4]]]
                changed = True
                break
        for k in range(len(merged) - 1):
            if merged[k][0] != "equal" and merged[k + 1][0] != "equal":
                a, c = merged[k], merged[k + 1]
                merged[k:k + 2] = [["replace", a[1], c[2], a[3], c[4]]]
                changed = True
                break
    return [tuple(op) for op in merged]


class Doc:
    def __init__(self, path, author="Claude", date=None):
        self.author = author
        self.date = date or datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
        self.dir = tempfile.mkdtemp(prefix="docx_review_")
        with zipfile.ZipFile(path) as z:
            for info in z.infolist():
                name = os.path.normpath(info.filename)
                if name.startswith("..") or os.path.isabs(name):
                    raise ValueError("unsafe path in archive: %s" % info.filename)
                z.extract(info, self.dir)
        self.doc_path = os.path.join(self.dir, "word", "document.xml")
        self.tree = etree.parse(self.doc_path)
        self.body = self.tree.getroot().find(q("w:body"))
        self._next_id = 1 + max([int(x) for x in self.tree.getroot().xpath("//@w:id", namespaces=NS)
                                 if x.lstrip("-").isdigit()] + [0])
        # Paragraph list frozen at load: snippets match the original text even
        # after earlier edits in the same round changed a paragraph.
        self._paras = list(self.body.iter(q("w:p")))
        self._orig_text = [self._text(p) for p in self._paras]
        self._comments = []  # new comments: (id, text, resolved)
        self._resolve_existing = False
        cpath = os.path.join(self.dir, "word", "comments.xml")
        self._ctree = etree.parse(cpath) if os.path.exists(cpath) else None
        existing = [int(c.get(q("w:id"))) for c in self._ctree.getroot()] if self._ctree is not None else []
        self._next_cid = max(existing + [-1]) + 1

    # ---------- reading ----------
    @staticmethod
    def _text(p):
        out = []
        for el in p.iter(q("w:t"), q("w:delText")):
            if el.tag == q("w:t") and not any(a.tag == q("w:del") for a in el.iterancestors()):
                out.append(el.text or "")
        return "".join(out)

    def dump(self):
        for i, p in enumerate(self._paras):
            t = self._orig_text[i]
            img = " [IMG]" if p.find(".//" + q("w:drawing")) is not None else ""
            if t.strip() or img:
                print("[%d]%s %s" % (i, img, t))

    def para(self, snippet):
        if isinstance(snippet, etree._Element):
            return snippet
        hits = [i for i, t in enumerate(self._orig_text) if snippet in t]
        if len(hits) > 1:
            exact = [i for i in hits if self._orig_text[i].strip() == snippet.strip()]
            if len(exact) == 1:
                hits = exact
        if len(hits) != 1:
            raise KeyError("snippet %r matches %d paragraphs: %s" % (snippet, len(hits), hits[:10]))
        return self._paras[hits[0]]

    def text(self, snippet):
        return self._text(self.para(snippet))

    # ---------- helpers ----------
    def _id(self):
        self._next_id += 1
        return str(self._next_id)

    def _mark(self, tag):
        el = etree.Element(q(tag))
        el.set(q("w:id"), self._id())
        el.set(q("w:author"), self.author)
        el.set(q("w:date"), self.date)
        return el

    @staticmethod
    def _run(rpr, text, deleted=False):
        r = etree.Element(q("w:r"))
        if rpr is not None:
            r.append(copy.deepcopy(rpr))
        t = etree.SubElement(r, q("w:delText") if deleted else q("w:t"))
        t.text = text
        t.set("{http://www.w3.org/XML/1998/namespace}space", "preserve")
        return r

    def _text_runs(self, p):
        # Runs that only carry a comment reference are not text; they stay in place.
        runs = [r for r in p if r.tag == q("w:r") and r.find(q("w:commentReference")) is None]
        for r in runs:
            for ch in r:
                if ch.tag not in (q("w:rPr"), q("w:t")):
                    raise ValueError("paragraph has non-text run content (%s); edit by hand" % etree.QName(ch).localname)
        return runs

    # ---------- edits ----------
    def rewrite(self, snippet, new_text):
        """Replace the whole text of a paragraph, tracking only changed words."""
        p = self.para(snippet)
        if p.find(q("w:ins")) is not None or p.find(q("w:del")) is not None:
            raise ValueError("paragraph %r already edited in this round; combine edits into one rewrite" % snippet)
        # Runs without text (formatting-only) are left untouched in place.
        runs = [r for r in self._text_runs(p) if r.find(q("w:t")) is not None]
        if not runs:
            raise ValueError("no text runs in paragraph %r" % snippet)
        chars = []  # (char, rPr) for the current text
        for r in runs:
            rpr = r.find(q("w:rPr"))
            for t in r.findall(q("w:t")):
                chars.extend((c, rpr) for c in (t.text or ""))
        old_text = "".join(c for c, _ in chars)
        if old_text == new_text:
            return
        old_tok, new_tok, opcodes = _diff(old_text, new_text)
        assert "".join(old_tok) == old_text and "".join(new_tok) == new_text
        starts, pos = [], 0
        for tok in old_tok:
            starts.append(pos)
            pos += len(tok)
        starts.append(pos)

        out = []

        def emit_span(a, b, deleted):
            # Split [a, b) of the old text by formatting so each piece keeps its rPr.
            i = a
            while i < b:
                rpr = chars[i][1]
                j = i
                while j < b and chars[j][1] is rpr:
                    j += 1
                run = self._run(rpr, old_text[i:j], deleted)
                if deleted:
                    wrap = self._mark("w:del")
                    wrap.append(run)
                    out.append(wrap)
                else:
                    out.append(run)
                i = j

        for op, i1, i2, j1, j2 in opcodes:
            a, b = starts[i1], starts[i2]
            if op == "equal":
                emit_span(a, b, False)
                continue
            if op in ("delete", "replace"):
                emit_span(a, b, True)
            if op in ("insert", "replace"):
                ref = chars[a - 1][1] if a > 0 else chars[min(a, len(chars) - 1)][1]
                wrap = self._mark("w:ins")
                wrap.append(self._run(ref, "".join(new_tok[j1:j2])))
                out.append(wrap)

        anchor = runs[0]
        idx = list(p).index(anchor)
        for r in runs:
            p.remove(r)
        for k, el in enumerate(out):
            p.insert(idx + k, el)

    def replace(self, snippet, old, new, count=1):
        """Replace `old` by `new` inside the paragraph found by `snippet`."""
        cur = self.text(snippet)
        if old not in cur:
            raise KeyError("%r not found in paragraph %r" % (old, snippet))
        self.rewrite(snippet, cur.replace(old, new, count))

    def insert_after(self, snippet, text, like=None):
        """Insert a new paragraph after the one found by `snippet`, formatted like `like`."""
        p = self.para(snippet)
        tpl = self.para(like if like is not None else snippet)
        new = etree.Element(q("w:p"))
        ppr = tpl.find(q("w:pPr"))
        ppr = copy.deepcopy(ppr) if ppr is not None else etree.Element(q("w:pPr"))
        if ppr.getparent() is None:
            new.append(ppr)
        rpr_mark = ppr.find(q("w:rPr"))
        if rpr_mark is None:
            rpr_mark = etree.SubElement(ppr, q("w:rPr"))
        for old in rpr_mark.findall(q("w:ins")) + rpr_mark.findall(q("w:del")):
            rpr_mark.remove(old)
        rpr_mark.insert(0, self._mark("w:ins"))
        if ppr.getparent() is None:
            new.append(ppr)
        runs = [r for r in tpl.iter(q("w:r"))
                if "".join(t.text or "" for t in r.iter(q("w:t"), q("w:delText"))).strip()]
        rpr = runs[-1].find(q("w:rPr")) if runs else None
        wrap = self._mark("w:ins")
        # Captions: keep the template's own formatting of "Рис. N." (usually bold).
        m = re.match(r"((?:Рис|Fig)\. \d+\.|(?:Таблица|Table) \d+\.)", text)
        if m and runs and len(runs) > 1:
            first_rpr = runs[0].find(q("w:rPr"))
            wrap.append(self._run(first_rpr, m.group(1)))
            text = text[m.end():]
        for k, piece in enumerate(text.split("\t")):
            if k:
                tab = etree.Element(q("w:r"))
                if rpr is not None:
                    tab.append(copy.deepcopy(rpr))
                etree.SubElement(tab, q("w:tab"))
                wrap.append(tab)
            if piece:
                wrap.append(self._run(rpr, piece))
        new.append(wrap)
        p.addnext(new)
        # Make the new paragraph addressable by its text in later calls.
        self._paras.insert(self._paras.index(p) + 1, new)
        self._orig_text.insert(self._paras.index(new), text)
        return new

    def delete_paragraph(self, snippet):
        p = self.para(snippet)
        runs = [r for r in p if r.tag == q("w:r") and r.find(q("w:commentReference")) is None]
        for r in runs:
            wrap = self._mark("w:del")
            r.addprevious(wrap)
            wrap.append(r)
            for t in r.findall(q("w:t")):
                t.tag = q("w:delText")
        ppr = p.find(q("w:pPr"))
        if ppr is None:
            ppr = etree.Element(q("w:pPr"))
            p.insert(0, ppr)
        rpr = ppr.find(q("w:rPr"))
        if rpr is None:
            rpr = etree.SubElement(ppr, q("w:rPr"))
        rpr.insert(0, self._mark("w:del"))

    def comment(self, snippet, text, anchor=None, resolved=False):
        """Attach a comment to a paragraph (or to the first run containing `anchor`)."""
        self._comment_on(self.para(snippet), text, anchor, resolved)

    def _comment_on(self, p, text, anchor=None, resolved=False):
        cid = str(self._next_cid)
        self._next_cid += 1
        self._comments.append((cid, text, resolved))
        runs = [el for el in p if el.tag in (q("w:r"), q("w:ins"), q("w:del"))]
        if not runs:
            raise ValueError("no runs to anchor a comment")
        first, last = runs[0], runs[-1]
        if anchor:
            for el in runs:
                if anchor in "".join(t.text or "" for t in el.iter(q("w:t"))):
                    first = last = el
                    break
        start = etree.Element(q("w:commentRangeStart"))
        start.set(q("w:id"), cid)
        end = etree.Element(q("w:commentRangeEnd"))
        end.set(q("w:id"), cid)
        ref_run = etree.Element(q("w:r"))
        ref = etree.SubElement(ref_run, q("w:commentReference"))
        ref.set(q("w:id"), cid)
        first.addprevious(start)
        last.addnext(end)
        end.addnext(ref_run)

    def resolve_existing_comments(self):
        """Mark every comment already in the document as resolved (kept visible)."""
        self._resolve_existing = True

    PPR_ORDER = ["pStyle", "keepNext", "keepLines", "pageBreakBefore", "framePr", "widowControl", "numPr",
                 "suppressLineNumbers", "pBdr", "shd", "tabs", "suppressAutoHyphens", "kinsoku", "wordWrap",
                 "overflowPunct", "topLinePunct", "autoSpaceDE", "autoSpaceDN", "bidi", "adjustRightInd",
                 "snapToGrid", "spacing", "ind", "contextualSpacing", "mirrorIndents", "suppressOverlap", "jc",
                 "textDirection", "textAlignment", "textboxTightWrap", "outlineLvl", "divId", "cnfStyle",
                 "rPr", "sectPr", "pPrChange"]

    def _ppr_set(self, ppr, jc=None, before=None, after=None, keep_next=None):
        def child(name):
            el = ppr.find(q("w:" + name))
            if el is None:
                el = etree.Element(q("w:" + name))
                rank = self.PPR_ORDER.index(name)
                for k, ch in enumerate(ppr):
                    local = etree.QName(ch).localname
                    if local in self.PPR_ORDER and self.PPR_ORDER.index(local) > rank:
                        ch.addprevious(el)
                        break
                else:
                    ppr.append(el)
            return el
        if jc is not None:
            child("jc").set(q("w:val"), jc)
        if before is not None:
            child("spacing").set(q("w:before"), str(before))
        if after is not None:
            child("spacing").set(q("w:after"), str(after))
        if keep_next:
            child("keepNext")

    def format(self, snippet, jc=None, before=None, after=None, keep_next=None, tracked=True):
        """Change paragraph alignment/spacing; tracked as w:pPrChange."""
        p = snippet if isinstance(snippet, etree._Element) else self.para(snippet)
        ppr = p.find(q("w:pPr"))
        if ppr is None:
            ppr = etree.Element(q("w:pPr"))
            p.insert(0, ppr)
        if tracked and ppr.find(q("w:pPrChange")) is None:
            old = etree.Element(q("w:pPr"))
            for ch in ppr:
                if etree.QName(ch).localname not in ("rPr", "sectPr", "pPrChange"):
                    old.append(copy.deepcopy(ch))
            change = self._mark("w:pPrChange")
            change.append(old)
            self._ppr_set(ppr, jc, before, after, keep_next)
            ppr.append(change)
            sect = ppr.find(q("w:sectPr"))
            if sect is not None:
                change.addprevious(sect)
        else:
            self._ppr_set(ppr, jc, before, after, keep_next)

    def replace_run_text(self, run, new_text):
        """Tracked replacement of one run's text, keeping its formatting."""
        rpr = run.find(q("w:rPr"))
        new = self._run(rpr, new_text) if new_text else None
        dele = self._mark("w:del")
        run.addprevious(dele)
        dele.append(run)
        for t in run.findall(q("w:t")):
            t.tag = q("w:delText")
        if new is not None:
            ins = self._mark("w:ins")
            ins.append(new)
            dele.addnext(ins)

    def set_run_props(self, run, bold=None):
        """Tracked run formatting change (w:rPrChange)."""
        rpr = run.find(q("w:rPr"))
        if rpr is None:
            rpr = etree.Element(q("w:rPr"))
            run.insert(0, rpr)
        old = etree.Element(q("w:rPr"))
        for ch in rpr:
            if etree.QName(ch).localname != "rPrChange":
                old.append(copy.deepcopy(ch))
        if bold:
            for tag in ("w:bCs", "w:b"):
                if rpr.find(q(tag)) is None:
                    el = etree.Element(q(tag))
                    rf = rpr.find(q("w:rFonts"))
                    (rf.addnext(el) if rf is not None else rpr.insert(0, el))
        change = self._mark("w:rPrChange")
        change.append(old)
        rpr.append(change)

    def table_grid(self, tbl, widths):
        """Change column widths (twips), tracked as w:tblGridChange."""
        grid = tbl.find(q("w:tblGrid"))
        cols = grid.findall(q("w:gridCol"))
        change = grid.find(q("w:tblGridChange"))
        if change is None:
            change = etree.SubElement(grid, q("w:tblGridChange"))
            change.set(q("w:id"), self._id())
            old = etree.SubElement(change, q("w:tblGrid"))
            for c in cols:
                old.append(copy.deepcopy(c))
        for c, w in zip(cols, widths):
            c.set(q("w:w"), str(w))

    def table_borders(self, tbl, sz=4):
        """Give every cell of a table single borders (tracked as w:tcPrChange)."""
        for tc in tbl.iter(q("w:tc")):
            tcpr = tc.find(q("w:tcPr"))
            if tcpr is None:
                tcpr = etree.Element(q("w:tcPr"))
                tc.insert(0, tcpr)
            old = etree.Element(q("w:tcPr"))
            for ch in tcpr:
                if etree.QName(ch).localname != "tcPrChange":
                    old.append(copy.deepcopy(ch))
            b = tcpr.find(q("w:tcBorders"))
            if b is None:
                b = etree.Element(q("w:tcBorders"))
                anchor = tcpr.find(q("w:gridSpan")) if tcpr.find(q("w:gridSpan")) is not None else tcpr.find(q("w:tcW"))
                (anchor.addnext(b) if anchor is not None else tcpr.insert(0, b))
            for side in ("top", "left", "bottom", "right"):
                el = b.find(q("w:" + side))
                if el is None:
                    el = etree.SubElement(b, q("w:" + side))
                for k, v in (("val", "single"), ("sz", str(sz)), ("space", "0"), ("color", "000000")):
                    el.set(q("w:" + k), v)
            change = self._mark("w:tcPrChange")
            change.append(old)
            tcpr.append(change)

    def accept_previous(self, label):
        """Accept every tracked change already in the document. Each changed
        paragraph gets a resolved comment with its text before the changes,
        so the previous round stays visible as history."""
        for p in list(self.body.iter(q("w:p"))):
            if p.find(".//" + q("w:ins")) is None and p.find(".//" + q("w:del")) is None:
                continue
            mark = p.find(q("w:pPr") + "/" + q("w:rPr"))
            if mark is not None and mark.find(q("w:del")) is not None:
                raise ValueError("accepting a deleted paragraph mark is not implemented")
            new_para = mark is not None and mark.find(q("w:ins")) is not None
            old_text = "".join(el.text or "" for el in p.iter(q("w:t"), q("w:delText"))
                               if el.tag == q("w:delText") or not any(a.tag == q("w:ins") for a in el.iterancestors()))
            img_del = any(d.find(".//" + q("w:drawing")) is not None for d in p.iter(q("w:del")))
            img_ins = any(i.find(".//" + q("w:drawing")) is not None for i in p.iter(q("w:ins")))
            for d in list(p.iter(q("w:del"))):
                if d.getparent().tag != q("w:rPr"):
                    d.getparent().remove(d)
            for i in list(p.iter(q("w:ins"))):
                parent = i.getparent()
                if parent.tag == q("w:rPr"):
                    parent.remove(i)
                    continue
                idx = list(parent).index(i)
                for k, child in enumerate(list(i)):
                    parent.insert(idx + k, child)
                parent.remove(i)
            if img_del and img_ins:
                embeds = [b.get(q("r:embed")) for b in p.iter(q("a:blip"))]
                same = len(set(embeds)) == 1
                note = "%s: рисунок %s." % (label, "уменьшен" if same else "заменён (прежний вариант удалён)")
            elif new_para:
                note = "%s: абзац добавлен." % label
            else:
                note = "%s. Было: «%s»" % (label, old_text)
            self._comment_on(p, note, resolved=True)
        # The paragraph texts used for addressing now are the accepted ones.
        self._paras = list(self.body.iter(q("w:p")))
        self._orig_text = [self._text(p) for p in self._paras]

    # ---------- images ----------
    def _drawing_run(self, snippet):
        p = self.para(snippet)
        if p.find(".//" + q("w:drawing")) is None:
            # Allow addressing an image by its caption (the paragraph right after it).
            prev = p.getprevious()
            while prev is not None and prev.find(".//" + q("w:drawing")) is None:
                prev = prev.getprevious()
            if prev is None:
                raise KeyError("no image near %r" % snippet)
            p = prev
        for r in p.iter(q("w:r")):
            if r.find(q("w:drawing")) is not None:
                return r
        raise KeyError("no image run near %r" % snippet)

    @staticmethod
    def _set_extent(run, cx, cy):
        for ext in run.iter(q("wp:extent"), q("a:ext")):
            if ext.tag == q("a:ext") and ext.getparent().tag != q("a:xfrm"):
                continue
            ext.set("cx", str(int(cx)))
            ext.set("cy", str(int(cy)))

    def scale_image(self, snippet, factor):
        """Propose a resized image: the original is marked deleted, a resized copy inserted."""
        run = self._drawing_run(snippet)
        ext = run.find(".//" + q("wp:extent"))
        new_run = copy.deepcopy(run)
        for docpr in new_run.iter(q("wp:docPr")):
            docpr.set("id", str(int(self._id()) + 1000))
        self._set_extent(new_run, int(ext.get("cx")) * factor, int(ext.get("cy")) * factor)
        dele = self._mark("w:del")
        run.addprevious(dele)
        dele.append(run)
        ins = self._mark("w:ins")
        ins.append(new_run)
        dele.addnext(ins)

    def _add_media(self, png_path):
        media_dir = os.path.join(self.dir, "word", "media")
        os.makedirs(media_dir, exist_ok=True)
        n = 1
        while os.path.exists(os.path.join(media_dir, "image_r%d.png" % n)):
            n += 1
        name = "image_r%d.png" % n
        shutil.copy(png_path, os.path.join(media_dir, name))
        rels_path = os.path.join(self.dir, "word", "_rels", "document.xml.rels")
        rels = etree.parse(rels_path)
        ids = {r.get("Id") for r in rels.getroot()}
        k = 1
        while "rIdR%d" % k in ids:
            k += 1
        rid = "rIdR%d" % k
        rel = etree.SubElement(rels.getroot(), "{%s}Relationship" % PKG_REL)
        rel.set("Id", rid)
        rel.set("Type", "http://schemas.openxmlformats.org/officeDocument/2006/relationships/image")
        rel.set("Target", "media/" + name)
        rels.write(rels_path, xml_declaration=True, encoding="UTF-8", standalone=True)
        self._ensure_png_content_type()
        return rid, name

    def insert_image_after(self, snippet, png_path, like, width_cm):
        """Insert a new paragraph holding a picture (tracked insertion), formatted like
        the picture paragraph `like`."""
        p = snippet if isinstance(snippet, etree._Element) else self.para(snippet)
        tpl = like if isinstance(like, etree._Element) else self.para(like)
        run = next(r for r in tpl.iter(q("w:r")) if r.find(q("w:drawing")) is not None)
        rid, name = self._add_media(png_path)
        new = etree.Element(q("w:p"))
        ppr = tpl.find(q("w:pPr"))
        ppr = copy.deepcopy(ppr) if ppr is not None else etree.Element(q("w:pPr"))
        for ch in ppr.findall(q("w:pPrChange")):
            ppr.remove(ch)
        new.append(ppr)
        rpr_mark = ppr.find(q("w:rPr"))
        if rpr_mark is None:
            rpr_mark = etree.SubElement(ppr, q("w:rPr"))
        for old in rpr_mark.findall(q("w:ins")) + rpr_mark.findall(q("w:del")):
            rpr_mark.remove(old)
        rpr_mark.insert(0, self._mark("w:ins"))
        new_run = copy.deepcopy(run)
        for blip in new_run.iter(q("a:blip")):
            blip.set(q("r:embed"), rid)
        for docpr in new_run.iter(q("wp:docPr")):
            docpr.set("id", str(int(self._id()) + 1000))
            docpr.set("name", name)
        w_px, h_px = _png_size(png_path)
        cx = width_cm * EMU_PER_CM
        self._set_extent(new_run, cx, cx * h_px / w_px)
        ins = self._mark("w:ins")
        ins.append(new_run)
        new.append(ins)
        p.addnext(new)
        self._paras.insert(self._paras.index(p) + 1, new)
        self._orig_text.insert(self._paras.index(new), "")
        return new

    def replace_image(self, snippet, png_path, width_cm=None):
        """Replace an image as a tracked change: old one deleted, new one inserted."""
        run = self._drawing_run(snippet)
        rid, name = self._add_media(png_path)

        new_run = copy.deepcopy(run)
        for blip in new_run.iter(q("a:blip")):
            blip.set(q("r:embed"), rid)
        for docpr in new_run.iter(q("wp:docPr")):
            docpr.set("id", str(int(self._id()) + 1000))
            docpr.set("name", name)
        w_px, h_px = _png_size(png_path)
        ext = run.find(".//" + q("wp:extent"))
        cx = width_cm * EMU_PER_CM if width_cm else int(ext.get("cx"))
        self._set_extent(new_run, cx, cx * h_px / w_px)

        dele = self._mark("w:del")
        run.addprevious(dele)
        dele.append(run)
        ins = self._mark("w:ins")
        ins.append(new_run)
        dele.addnext(ins)

    def _ensure_png_content_type(self):
        path = os.path.join(self.dir, "[Content_Types].xml")
        ct = etree.parse(path)
        if not any(el.get("Extension") == "png" for el in ct.getroot()):
            d = etree.SubElement(ct.getroot(), "{%s}Default" % CT)
            d.set("Extension", "png")
            d.set("ContentType", "image/png")
            ct.write(path, xml_declaration=True, encoding="UTF-8", standalone=True)

    # ---------- saving ----------
    def _add_rel(self, rel_type, target):
        rels_path = os.path.join(self.dir, "word", "_rels", "document.xml.rels")
        rels = etree.parse(rels_path)
        if any(r.get("Target") == target for r in rels.getroot()):
            return
        ids = {r.get("Id") for r in rels.getroot()}
        k = 1
        while "rIdC%d" % k in ids:
            k += 1
        rel = etree.SubElement(rels.getroot(), "{%s}Relationship" % PKG_REL)
        rel.set("Id", "rIdC%d" % k)
        rel.set("Type", rel_type)
        rel.set("Target", target)
        rels.write(rels_path, xml_declaration=True, encoding="UTF-8", standalone=True)

    def _add_override(self, part, ctype):
        ct_path = os.path.join(self.dir, "[Content_Types].xml")
        ct = etree.parse(ct_path)
        if any(el.get("PartName") == part for el in ct.getroot()):
            return
        o = etree.SubElement(ct.getroot(), "{%s}Override" % CT)
        o.set("PartName", part)
        o.set("ContentType", ctype)
        ct.write(ct_path, xml_declaration=True, encoding="UTF-8", standalone=True)

    def _write_comments(self):
        if not self._comments and not self._resolve_existing:
            return
        cpath = os.path.join(self.dir, "word", "comments.xml")
        if self._ctree is None:
            self._ctree = etree.ElementTree(etree.Element(q("w:comments"), nsmap={"w": W, "w14": W14}))
        root = self._ctree.getroot()
        if "w14" not in (root.nsmap or {}):
            new_root = etree.Element(root.tag, nsmap={**root.nsmap, "w14": W14})
            for c in list(root):
                new_root.append(c)
            self._ctree = etree.ElementTree(new_root)
            root = new_root
        done_by_para = {}
        ext_path = os.path.join(self.dir, "word", "commentsExtended.xml")
        if os.path.exists(ext_path):
            for ex in etree.parse(ext_path).getroot():
                done_by_para[ex.get("{%s}paraId" % W15)] = ex.get("{%s}done" % W15) == "1"
        resolved = {}
        for c in root:
            last = c.findall(q("w:p"))[-1]
            was_done = done_by_para.get(last.get("{%s}paraId" % W14), False)
            resolved[c.get(q("w:id"))] = self._resolve_existing or was_done
        for cid, text, done in self._comments:
            c = etree.SubElement(root, q("w:comment"))
            c.set(q("w:id"), cid)
            c.set(q("w:author"), self.author)
            c.set(q("w:date"), self.date)
            c.set(q("w:initials"), self.author[:2])
            for line in text.split("\n"):
                p = etree.SubElement(c, q("w:p"))
                r = etree.SubElement(p, q("w:r"))
                t = etree.SubElement(r, q("w:t"))
                t.text = line
                t.set("{http://www.w3.org/XML/1998/namespace}space", "preserve")
            resolved[cid] = done
        # Resolved state lives in commentsExtended.xml, keyed by the paraId of
        # each comment's last paragraph.
        ext_root = etree.Element("{%s}commentsEx" % W15, nsmap={"w15": W15})
        used = set()
        for n, c in enumerate(root):
            last = c.findall(q("w:p"))[-1]
            pid = last.get("{%s}paraId" % W14)
            if pid is None or pid in used:
                pid = "%08X" % (0x10000000 + int(c.get(q("w:id"))) * 7 + 1)
                last.set("{%s}paraId" % W14, pid)
            used.add(pid)
            ex = etree.SubElement(ext_root, "{%s}commentEx" % W15)
            ex.set("{%s}paraId" % W15, pid)
            ex.set("{%s}done" % W15, "1" if resolved.get(c.get(q("w:id"))) else "0")
        self._ctree.write(cpath, xml_declaration=True, encoding="UTF-8", standalone=True)
        etree.ElementTree(ext_root).write(os.path.join(self.dir, "word", "commentsExtended.xml"),
                                          xml_declaration=True, encoding="UTF-8", standalone=True)
        self._add_rel("http://schemas.openxmlformats.org/officeDocument/2006/relationships/comments", "comments.xml")
        self._add_rel("http://schemas.microsoft.com/office/2011/relationships/commentsExtended", "commentsExtended.xml")
        self._add_override("/word/comments.xml",
                           "application/vnd.openxmlformats-officedocument.wordprocessingml.comments+xml")
        self._add_override("/word/commentsExtended.xml",
                           "application/vnd.openxmlformats-officedocument.wordprocessingml.commentsExtended+xml")

    def save(self, out_path):
        self.tree.write(self.doc_path, xml_declaration=True, encoding="UTF-8", standalone=True)
        self._write_comments()
        self._comments = []
        if os.path.exists(out_path):
            os.remove(out_path)
        with zipfile.ZipFile(out_path, "w", zipfile.ZIP_DEFLATED) as z:
            ct = os.path.join(self.dir, "[Content_Types].xml")
            z.write(ct, "[Content_Types].xml")
            for root, _, files in os.walk(self.dir):
                for f in files:
                    full = os.path.join(root, f)
                    rel = os.path.relpath(full, self.dir)
                    if rel != "[Content_Types].xml":
                        z.write(full, rel)


def _reject_all(root):
    """Undo every tracked change and comment marker in a document.xml tree."""
    for tag, keep_names in (("w:rPrChange", ()), ("w:tcPrChange", ())):
        for change in list(root.iter(q(tag))):
            parent = change.getparent()
            old = change.find(q(tag.replace("Change", "")))
            for ch in list(parent):
                parent.remove(ch)
            for ch in list(old if old is not None else []):
                parent.append(ch)
    for change in list(root.iter(q("w:tblGridChange"))):
        grid = change.getparent()
        old = change.find(q("w:tblGrid"))
        for c, o in zip(grid.findall(q("w:gridCol")), old.findall(q("w:gridCol")) if old is not None else []):
            c.set(q("w:w"), o.get(q("w:w")))
    for change in list(root.iter(q("w:pPrChange"))):
        ppr = change.getparent()
        old = change.find(q("w:pPr"))
        keep = [ch for ch in ppr if etree.QName(ch).localname in ("rPr", "sectPr")]
        for ch in list(ppr):
            ppr.remove(ch)
        for ch in list(old if old is not None else []):
            ppr.append(ch)
        for ch in keep:
            ppr.append(ch)
    for p in list(root.iter(q("w:p"))):
        mark = p.find(q("w:pPr") + "/" + q("w:rPr") + "/" + q("w:ins"))
        if mark is not None:
            p.getparent().remove(p)
    for el in list(root.iter(q("w:ins"))):
        el.getparent().remove(el)
    for el in list(root.iter(q("w:del"))):
        parent = el.getparent()
        if parent.tag == q("w:rPr"):
            parent.remove(el)
            continue
        idx = list(parent).index(el)
        for k, child in enumerate(list(el)):
            parent.insert(idx + k, child)
        parent.remove(el)
    for el in list(root.iter(q("w:delText"))):
        el.tag = q("w:t")
    _strip_comments(root)


def _strip_comments(root):
    for el in list(root.iter(q("w:commentRangeStart"), q("w:commentRangeEnd"))):
        el.getparent().remove(el)
    for el in list(root.iter(q("w:commentReference"))):
        run = el.getparent()
        run.getparent().remove(run)


def _normalize(root):
    """Merge adjacent plain-text runs with identical formatting; drop empty rPr and rsid noise."""
    for r in root.iter(q("w:r")):
        for attr in list(r.attrib):
            if "rsid" in attr:
                del r.attrib[attr]
    for p in root.iter(q("w:p")):
        prev = None
        for r in list(p):
            if r.tag != q("w:r") or any(ch.tag not in (q("w:rPr"), q("w:t")) for ch in r):
                prev = None
                continue
            rpr = r.find(q("w:rPr"))
            key = etree.tostring(rpr, method="c14n") if rpr is not None else b""
            if prev is not None and prev[1] == key:
                prev_t = prev[0].findall(q("w:t"))[-1]
                prev_t.text = (prev_t.text or "") + "".join(t.text or "" for t in r.findall(q("w:t")))
                prev_t.set("{http://www.w3.org/XML/1998/namespace}space", "preserve")
                p.remove(r)
            else:
                for t in r.findall(q("w:t"))[1:]:
                    first = r.findall(q("w:t"))[0]
                    first.text = (first.text or "") + (t.text or "")
                    r.remove(t)
                prev = (r, key)
        for t in p.iter(q("w:t")):
            t.set("{http://www.w3.org/XML/1998/namespace}space", "preserve")


def verify_reject(original_docx, edited_docx):
    """True if rejecting every proposed change in `edited` gives back `original` exactly
    (document.xml compared after merging identically formatted runs)."""
    def body(path, reject):
        with zipfile.ZipFile(path) as z:
            root = etree.fromstring(z.read("word/document.xml"))
        if reject:
            _reject_all(root)
        _strip_comments(root)
        _normalize(root)
        return etree.tostring(root, method="c14n")
    a, b = body(original_docx, False), body(edited_docx, True)
    if a != b:
        i = next(k for k in range(min(len(a), len(b))) if a[k] != b[k])
        print("MISMATCH near:\n  original: %r\n  rejected: %r" % (a[max(0, i - 200):i + 200], b[max(0, i - 200):i + 200]))
        return False
    return True


def changes(docx_path):
    """Print each paragraph that has tracked changes: [-deleted-] {+inserted+}."""
    d = Doc(docx_path)
    for i, p in enumerate(d._paras):
        if p.find(".//" + q("w:ins")) is None and p.find(".//" + q("w:del")) is None:
            continue
        parts = []
        for el in p.iter(q("w:t"), q("w:delText"), q("w:drawing"), q("w:commentReference")):
            inside_ins = any(a.tag == q("w:ins") for a in el.iterancestors())
            if el.tag == q("w:delText"):
                parts.append("[-%s-]" % el.text)
            elif el.tag == q("w:drawing"):
                parts.append("[-IMG-]" if any(a.tag == q("w:del") for a in el.iterancestors()) else "{+IMG+}" if inside_ins else "[IMG]")
            elif el.tag == q("w:commentReference"):
                parts.append("[comment %s]" % el.get(q("w:id")))
            else:
                parts.append("{+%s+}" % el.text if inside_ins else el.text or "")
        marked = p.find(q("w:pPr") + "/" + q("w:rPr"))
        para_mark = ""
        if marked is not None and marked.find(q("w:ins")) is not None:
            para_mark = " (new paragraph)"
        if marked is not None and marked.find(q("w:del")) is not None:
            para_mark = " (paragraph deleted)"
        print("[%d]%s %s\n" % (i, para_mark, "".join(parts)))


def _png_size(path):
    with open(path, "rb") as f:
        head = f.read(24)
    if head[:8] != b"\x89PNG\r\n\x1a\n":
        raise ValueError("not a PNG: %s" % path)
    return int.from_bytes(head[16:20], "big"), int.from_bytes(head[20:24], "big")


def render(docx_path, out_dir, dpi=80):
    """Convert to PDF with LibreOffice and to page JPEGs; returns the PDF path."""
    os.makedirs(out_dir, exist_ok=True)
    helper = os.environ.get("SOFFICE_HELPER")
    if helper:
        sys.path.insert(0, helper)
        from office.soffice import run_soffice
        run_soffice(["--headless", "--convert-to", "pdf", "--outdir", out_dir, docx_path])
    else:
        subprocess.run(["soffice", "--headless", "--convert-to", "pdf", "--outdir", out_dir, docx_path],
                       check=True, capture_output=True)
    pdf = os.path.join(out_dir, os.path.splitext(os.path.basename(docx_path))[0] + ".pdf")
    subprocess.run(["pdftoppm", "-jpeg", "-r", str(dpi), pdf, os.path.join(out_dir, "page")], check=True)
    return pdf


if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else ""
    if cmd == "dump":
        Doc(sys.argv[2]).dump()
    elif cmd == "render":
        print(render(sys.argv[2], sys.argv[3]))
    elif cmd == "changes":
        changes(sys.argv[2])
    elif cmd == "verify":
        ok = verify_reject(sys.argv[2], sys.argv[3])
        print("OK: rejecting all proposals restores the original" if ok else "FAILED")
        sys.exit(0 if ok else 1)
    else:
        print(__doc__)
