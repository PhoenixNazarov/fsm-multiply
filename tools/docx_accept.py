"""Accept every tracked change of a .docx and drop all comments.

    python docx_accept.py in.docx out.docx

Insertions are kept, deletions are removed, formatting changes keep the new
formatting, and a paragraph whose mark is deleted and which has no content
left is removed. The result has no revision marks and no comments.
"""

import os
import re
import shutil
import sys
import tempfile
import zipfile

from lxml import etree

W = "http://schemas.openxmlformats.org/wordprocessingml/2006/main"


def q(tag):
    p, t = tag.split(":")
    return "{%s}%s" % ({"w": W}[p], t)


def accept(root):
    for tag in ("w:pPrChange", "w:rPrChange", "w:sectPrChange", "w:tblPrChange", "w:tcPrChange",
                "w:trPrChange", "w:tblGridChange", "w:numberingChange"):
        for el in list(root.iter(q(tag))):
            el.getparent().remove(el)
    dead = []
    for el in list(root.iter(q("w:del"), q("w:moveFrom"))):
        parent = el.getparent()
        if parent.tag == q("w:rPr"):
            if parent.getparent().tag == q("w:pPr"):
                dead.append(parent.getparent().getparent())
            parent.remove(el)
        else:
            parent.remove(el)
    for el in list(root.iter(q("w:ins"), q("w:moveTo"))):
        parent = el.getparent()
        if parent.tag == q("w:rPr"):
            parent.remove(el)
            continue
        idx = list(parent).index(el)
        for k, child in enumerate(list(el)):
            parent.insert(idx + k, child)
        parent.remove(el)
    for p in dead:
        has = any(c.tag not in (q("w:pPr"),) for c in p)
        text = "".join(t.text or "" for t in p.iter(q("w:t")))
        drawing = p.find(".//{%s}drawing" % W) is not None
        if not text and not drawing and p.getparent() is not None:
            p.getparent().remove(p)
        elif has:
            pass
    for tag in ("w:commentRangeStart", "w:commentRangeEnd"):
        for el in list(root.iter(q(tag))):
            el.getparent().remove(el)
    for r in list(root.iter(q("w:r"))):
        if r.find(q("w:commentReference")) is not None:
            r.getparent().remove(r)


def main(src, dst):
    tmp = tempfile.mkdtemp()
    with zipfile.ZipFile(src) as z:
        z.extractall(tmp)
        names = z.namelist()
    for part in ("word/document.xml", "word/footnotes.xml", "word/endnotes.xml"):
        path = os.path.join(tmp, part)
        if os.path.exists(path):
            tree = etree.parse(path)
            accept(tree.getroot())
            tree.write(path, xml_declaration=True, encoding="UTF-8", standalone=True)
    for part in ("word/comments.xml", "word/commentsExtended.xml", "word/commentsIds.xml",
                 "word/commentsExtensible.xml"):
        path = os.path.join(tmp, part)
        if os.path.exists(path):
            os.remove(path)
            names.remove(part)
    rels = os.path.join(tmp, "word", "_rels", "document.xml.rels")
    s = open(rels, encoding="utf-8").read()
    s = re.sub(r'<Relationship [^>]*Target="comments[^"]*"[^>]*/>', "", s)
    open(rels, "w", encoding="utf-8").write(s)
    ct = os.path.join(tmp, "[Content_Types].xml")
    s = open(ct, encoding="utf-8").read()
    s = re.sub(r'<Override [^>]*PartName="/word/comments[^"]*"[^>]*/>', "", s)
    open(ct, "w", encoding="utf-8").write(s)
    with zipfile.ZipFile(dst, "w", zipfile.ZIP_DEFLATED) as z:
        for n in names:
            z.write(os.path.join(tmp, n), n)
    shutil.rmtree(tmp)


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
