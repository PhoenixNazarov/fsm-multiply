"""Round 12: the article rewritten after the editor's remarks.

The editor asked for a scientific structure instead of a list of fixes to the previous work, an abstract
without references (200-250 words), every figure right after the paragraph that first mentions it, and a
comparison with other approaches in the conclusion. The new text is source12/article.tex. It is built on
v8_claude.docx with all changes accepted (source12/v8_accepted.docx) and the result is accepted again, so
v9.docx is a clean document without tracked changes or comments.
"""

import copy
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
TOOLS = os.path.join(HERE, "..", "..", "..", "tools")
sys.path.insert(0, TOOLS)
from docx_review import q  # noqa: E402
from docx_tex import build  # noqa: E402
import docx_accept  # noqa: E402

SRC = os.path.join(HERE, "source12")
BASE = os.path.join(SRC, "v8_accepted.docx")
TEX = os.path.join(SRC, "article.tex")
TRACKED = os.path.join(SRC, "v9_tracked.docx")
OUT = os.path.join(HERE, "v9.docx")
RESULTS = os.path.join(SRC, "results.jsonl")

docx_accept.main(os.path.join(HERE, "v8_claude.docx"), BASE)

ABSTRACT_RU = [
    ("Введение:", " поведение управляющих программ часто задают системой взаимодействующих конечных автоматов, "
     "в которой одни автоматы вложены в состояния других. Для валидации такой спецификации её автоматы можно "
     "объединить в один автомат-произведение, который просматривает разработчик. Известный метод перемножения "
     "вложенных автоматов не допускал, чтобы в одно состояние было вложено несколько автоматов, чтобы автомат был "
     "вложен в несколько состояний и чтобы вложенный автомат сам содержал вложенные автоматы. "),
    ("Цель:", " разработать метод перемножения автоматов, который допускает эти три случая вложенности. "),
    ("Методы:", " в каждом состоянии автомата-произведения хранились состояние каждого исходного автомата и "
     "упорядоченный список вложенных автоматов, ещё не вошедших в произведение. Адресованное событие доставлялось "
     "получателю вместе с автоматами, вложенными в его состояние. До перемножения программа проверяла применимость "
     "метода и выбирала порядок перемножения автоматов. "),
    ("Результаты:", " метод применён к системе «игровой автомат» из пяти автоматов, в которой встречаются все три "
     "случая вложенности. Её автомат-произведение содержал 9 состояний при верхней оценке 160. Метод также проверен "
     "на 17 системах с вложенными автоматами из проектов, выполненных в инструментальном средстве UniMod. Семь из "
     "них нарушают хотя бы одно из прежних ограничений. Все 17 систем перемножены, и на всех проверенных "
     "последовательностях входных воздействий каждый автомат-произведение работал так же, как исходная система. "),
    ("Практическая значимость:", " метод позволяет проверять управляющие программы с многоуровневой вложенностью "
     "автоматов, не записывая проверяемые свойства формулами. Программа, реализующая метод, находится в открытом "
     "доступе. "),
    ("Обсуждение:", " остались два ограничения – обратный вызов и первая реакция вложенного автомата. Оба они "
     "обнаруживаются автоматически до перемножения. Для систем из многих автоматов автомат-произведение может "
     "оказаться слишком большим."),
]

ABSTRACT_EN = [
    ("Introduction:", " control programs are often specified by systems of interacting finite automata, some of which "
     "are nested in the states of others. Such a specification can be validated by combining its automata into one "
     "product automaton for inspection. The known product method did not allow several automata in one "
     "state, an automaton nested in several states, or a nested automaton with its own nested automata. "),
    ("Purpose:", " to develop a product method that allows these three nesting cases. "),
    ("Methods:", " each product state stored the states of all original automata and an ordered list of nested "
     "automata not yet multiplied. An addressed event was delivered to its receiver and to the automata nested in "
     "the receiver's state. Before multiplication, the program checked the applicability of the method and chose "
     "the multiplication order. "),
    ("Results:", " the method was applied to a \u201cslot machine\u201d system of five automata with all three "
     "nesting cases; its product had 9 states with an upper bound of 160. The method was also tested on 17 systems "
     "with nested automata from UniMod projects; seven of them violate at least one of the former restrictions. On "
     "all checked input sequences, all 17 products behaved the same as the original systems. "),
    ("Practical relevance:", " the method validates control programs with multilevel nesting without "
     "writing the checked properties as formulas. The program is publicly available. "),
    ("Discussion:", " two restrictions remain, a callback and the first reaction of a nested automaton; both are "
     "detected automatically. For systems of many automata, the product may be too large."),
]


def text_of(p):
    return "".join(t.text or "" for t in p.iter(q("w:t")))


def find(d, start):
    for p in d.body.iter(q("w:p")):
        if text_of(p).startswith(start):
            return p
    raise KeyError(start)


def set_labeled(p, segments):
    """Replace the runs of an abstract paragraph: bold labels, plain text."""
    runs = [r for r in p.iter(q("w:r")) if text_of(r).strip()]
    bold = copy.deepcopy(runs[0].find(q("w:rPr")))
    plain = copy.deepcopy(runs[1].find(q("w:rPr")))
    for b in plain.findall(q("w:b")) + plain.findall(q("w:bCs")):
        plain.remove(b)
    for child in list(p):
        if child.tag != q("w:pPr"):
            p.remove(child)
    for label, body in segments:
        for rpr, text in ((bold, label), (plain, body)):
            r = etree.SubElement(p, q("w:r"))
            r.append(copy.deepcopy(rpr))
            t = etree.SubElement(r, q("w:t"))
            t.text = text
            t.set("{http://www.w3.org/XML/1998/namespace}space", "preserve")


from lxml import etree  # noqa: E402

UNIMOD = "unimod__"


def table_rows():
    rows = []
    for line in open(RESULTS, encoding="utf-8"):
        r = json.loads(line)
        if not r["system"].startswith(UNIMOD) or not r.get("nesting_links"):
            continue
        name = r["system"][len(UNIMOD):].replace("__", "/")
        dec = lambda v: ("%.1f" % v).replace(".", ",")
        rows.append([name, str(r["automata"]), str(r["states"]), str(r["transitions"]), str(r["nesting_depth"]),
                     str(int(r["upper_bound"])), str(r["product_states"]), str(r["product_transitions"]),
                     "авт." if r["applicable"] == "automatic" else "ручн.",
                     "%s / %s" % (dec(r["multiply_ms"] / 1000), dec(r["equivalence_ms"] / 1000))])
    rows.sort(key=lambda x: x[0].lower())
    return rows


HEAD = ["Система", "Авто-матов", "Состо-яний", "Пере-ходов", "Уровней вложен-ности", "Верхняя оценка",
        "Состояний произве-дения", "Переходов произве-дения", "Режим этапа 1", "Время перемно-жения / проверки, с"]
WIDTHS = [2300, 700, 700, 700, 900, 800, 1000, 1000, 700, 1300]


def cell(text, width, bold=False, center=True):
    tc = etree.Element(q("w:tc"))
    tcpr = etree.SubElement(tc, q("w:tcPr"))
    w = etree.SubElement(tcpr, q("w:tcW"))
    w.set(q("w:w"), str(width))
    w.set(q("w:type"), "dxa")
    etree.SubElement(tcpr, q("w:vAlign")).set(q("w:val"), "center")
    p = etree.SubElement(tc, q("w:p"))
    ppr = etree.SubElement(p, q("w:pPr"))
    sp = etree.SubElement(ppr, q("w:spacing"))
    sp.set(q("w:before"), "0")
    sp.set(q("w:after"), "0")
    sp.set(q("w:line"), "240")
    sp.set(q("w:lineRule"), "auto")
    etree.SubElement(ppr, q("w:jc")).set(q("w:val"), "center" if center else "left")
    r = etree.SubElement(p, q("w:r"))
    rpr = etree.SubElement(r, q("w:rPr"))
    f = etree.SubElement(rpr, q("w:rFonts"))
    for a in ("ascii", "hAnsi", "cs", "eastAsia"):
        f.set(q("w:" + a), "Times New Roman")
    if bold:
        etree.SubElement(rpr, q("w:b"))
    etree.SubElement(rpr, q("w:sz")).set(q("w:val"), "18")
    etree.SubElement(rpr, q("w:szCs")).set(q("w:val"), "18")
    t = etree.SubElement(r, q("w:t"))
    t.text = text
    return tc


def make_table(rows):
    tbl = etree.Element(q("w:tbl"))
    tblpr = etree.SubElement(tbl, q("w:tblPr"))
    tw = etree.SubElement(tblpr, q("w:tblW"))
    tw.set(q("w:w"), str(sum(WIDTHS)))
    tw.set(q("w:type"), "dxa")
    etree.SubElement(tblpr, q("w:jc")).set(q("w:val"), "center")
    borders = etree.SubElement(tblpr, q("w:tblBorders"))
    for side in ("top", "left", "bottom", "right", "insideH", "insideV"):
        b = etree.SubElement(borders, q("w:" + side))
        b.set(q("w:val"), "single")
        b.set(q("w:sz"), "4")
        b.set(q("w:space"), "0")
        b.set(q("w:color"), "000000")
    etree.SubElement(tblpr, q("w:tblLayout")).set(q("w:type"), "fixed")
    mar = etree.SubElement(tblpr, q("w:tblCellMar"))
    for side in ("left", "right"):
        m = etree.SubElement(mar, q("w:" + side))
        m.set(q("w:w"), "40")
        m.set(q("w:type"), "dxa")
    grid = etree.SubElement(tbl, q("w:tblGrid"))
    for w in WIDTHS:
        etree.SubElement(grid, q("w:gridCol")).set(q("w:w"), str(w))
    tr = etree.SubElement(tbl, q("w:tr"))
    etree.SubElement(etree.SubElement(tr, q("w:trPr")), q("w:tblHeader"))
    for h, w in zip(HEAD, WIDTHS):
        tr.append(cell(h.replace("-", "\u00ad"), w, bold=True))
    for row in rows:
        tr = etree.SubElement(tbl, q("w:tr"))
        etree.SubElement(etree.SubElement(tr, q("w:trPr")), q("w:cantSplit"))
        for k, (v, w) in enumerate(zip(row, WIDTHS)):
            tr.append(cell(v, w, center=k > 0))
    return tbl


def english_on_new_page(d):
    """The empty paragraphs between the Russian and the English header pushed the English header to a new
    page for the longer abstract. The abstract is shorter now, so they are replaced by a page break."""
    udc = find(d, "UDC 621.396")
    prev = udc.getprevious()
    while prev is not None and prev.tag == q("w:p") and not text_of(prev).strip() \
            and prev.find(".//" + q("w:drawing")) is None:
        before = prev.getprevious()
        prev.getparent().remove(prev)
        prev = before
    ppr = udc.find(q("w:pPr"))
    pb = ppr.find(q("w:pageBreakBefore"))
    if pb is None:
        pb = etree.Element(q("w:pageBreakBefore"))
        ppr.insert(0, pb)
    pb.set(q("w:val"), "1")


def drop_empty_paragraphs(d):
    """Empty paragraphs of the old text (spacing around the old figures) are kept by build(); in the new
    order they gathered before the conclusion. Remove them between the introduction and the references."""
    inside = False
    for p in list(d.body.iterchildren(q("w:p"))):
        t = text_of(p).strip()
        if t == "Введение":
            inside = True
        elif t == "Литература":
            break
        elif inside and not t and p.find(".//" + q("w:drawing")) is None:
            d.body.remove(p)


def hook(d):
    english_on_new_page(d)
    drop_empty_paragraphs(d)
    set_labeled(find(d, "Введение: поведение"), ABSTRACT_RU)
    set_labeled(find(d, "Introduction: the behavior"), ABSTRACT_EN)
    cap = find(d, "Table 1. The product")
    rows = table_rows()
    assert len(rows) == 17, len(rows)
    tbl = make_table(rows)
    cap.addnext(tbl)
    # an empty paragraph after the table keeps the next paragraph apart from it
    gap = etree.Element(q("w:p"))
    gap.append(copy.deepcopy(cap.find(q("w:pPr"))))
    tbl.addnext(gap)


build(BASE, TEX, TRACKED, hook=hook)
docx_accept.main(TRACKED, OUT)
os.remove(TRACKED)
print(OUT)
