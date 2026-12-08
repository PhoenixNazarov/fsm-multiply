"""Round 8 on v6.docx: "туш" -> "звуковой сигнал"; refinements renumbered in the order of the
steps of stage 4 (old 3, 1, 4, 2 -> 1, 2, 3, 4) and their sections reordered. Builds v6_claude.docx."""

import json
import os
import re
import shutil
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "tools"))
from docx_review import Doc, q, _png_size  # noqa: E402
from docx_tex import export, build, to_tex  # noqa: E402
from interface_scheme import render  # noqa: E402

BASE = os.path.join(HERE, "v6.docx")
TEX = os.path.join(HERE, "source8", "article.tex")
OUT = os.path.join(HERE, "v6_claude.docx")
MEDIA = os.path.join(HERE, "source8", "media")

export(BASE, TEX)

src = open(TEX, encoding="utf-8").read()
base = Doc(BASE)
T = base._orig_text


def block_re(kind, n):
    # marker, content line, then any @-lines already attached
    return re.compile(r"%% @%s %d\n[^\n]*\n(?:%% @(?:comment|format)[^\n]*\n)*" % (kind, n))


def find(kind, n):
    m = block_re(kind, n).search(src)
    if not m:
        raise KeyError((kind, n))
    return m


def prefix(line):
    if line.startswith("\\item "):
        return "\\item ", ""
    if line.startswith("\\subsection*{"):
        return "\\subsection*{", "}"
    return "", ""


def set_text(n, text, comment=None, resolved=False):
    global src
    m = find("p", n)
    lines = m.group(0).split("\n")
    a, b = prefix(lines[1])
    lines[1] = a + to_tex(text) + b
    if comment:
        lines.insert(-1, "%% @comment%s: %s" % (" resolved" if resolved else "", comment))
    src = src[:m.start()] + "\n".join(lines) + src[m.end():]


def comment(n, text):
    set_text(n, T[n], text)


def fmt(n, **kw):
    global src
    m = find("p", n)
    g = m.group(0)
    src = src[:m.end()] + "% @format: " + " ".join("%s=%s" % kv for kv in kw.items()) + "\n" + src[m.end():]


def delete(n):
    global src
    m = find("p", n)
    src = src[:m.start()] + src[m.end():]


def after(kind, n, paras):
    """paras: list of (text, like, comment, fmt dict)."""
    global src
    m = find(kind, n)
    add = ""
    for text, like, com, f in paras:
        add += "%% @new like=%d\n%s\n" % (like, to_tex(text))
        if f:
            add += "% @format: " + " ".join("%s=%s" % kv for kv in f.items()) + "\n"
        if com:
            add += "%% @comment: %s\n" % com
    src = src[:m.end()] + add + src[m.end():]


def image(n, png, width_cm):
    global src
    m = find("img", n)
    line = "\\begin{center}\\includegraphics[width=%.2fcm]{media/%s}\\end{center}" % (width_cm, png)
    src = src[:m.start()] + "%% @img %d\n%s\n" % (n, line) + src[m.end():]


# --- widths: same scale for all interface schemes (A0 fills the text width)
TEXT_W = 16.5
a0_px = 1


def if_width(stem):
    return min(TEXT_W, TEXT_W * _png_size(os.path.join(MEDIA, stem + ".png"))[0] / a0_px)


def old_width(n):
    p = base._paras[n]
    return int(p.find(".//" + q("wp:extent")).get("cx")) / 360000



C1 = "Замечание 1: «туш» → «звуковой сигнал»."
C2 = ("Замечание 2: доработки перенумерованы в порядке шагов этапа 4 (было 3, 1, 4, 2 – стало 1, 2, 3, 4), разделы "
      "доработок переставлены в этом порядке, ссылки на номера в тексте исправлены.")

# 1. туш -> звуковой сигнал (текст и схемы связей A4 и итогового автомата)
set_text(74, T[74].replace("проигрывает туш джекпота", "проигрывает звуковой сигнал джекпота"), C1)
specs = json.load(open(os.path.join(HERE, "v2", "schemes.json"), encoding="utf-8"))
for spec in specs.values():
    for side in ("inputs", "outputs"):
        for _, items in spec[side]:
            for it in items:
                it[1] = it[1].replace("Проиграть туш джекпота", "Проиграть звуковой сигнал джекпота")
json.dump(specs, open(os.path.join(HERE, "v2", "schemes.json"), "w", encoding="utf-8"), ensure_ascii=False, indent=1)
render({k: specs[k] for k in ("if_a4", "if_final")}, MEDIA)
image(126, "if_a4.png", old_width(126))
image(177, "if_final.png", old_width(177))
comment(127, C1 + " То же в описании выхода z42 на схемах связей (рис. 9 и 11).")

# 2. номера доработок: старая -> новая
NEW = {"3": "1", "1": "2", "4": "3", "2": "4"}
for n in (141, 142, 143, 144):
    set_text(n, re.sub(r"\(доработка (\d)\)", lambda m: "(доработка %s)" % NEW[m.group(1)], T[n]))
set_text(146, "В скобках указаны номера доработок, описанных ниже.", C2 + " Объяснение, почему номера идут не по "
         "порядку, больше не нужно.")
set_text(71, T[71].replace("проверка гвардов (доработка 1), построение списка вложенных автоматов (доработка 2) и "
                           "доставка адресованных событий (доработки 3 и 4)",
                           "доставка адресованных событий (доработки 1 и 3), проверка гвардов (доработка 2) и "
                           "построение списка вложенных автоматов (доработка 4)"))
set_text(135, T[135].replace("см. доработку 4", "см. доработку 3"))
set_text(166, T[166].replace("(доработка 4)", "(доработка 3)"))
set_text(168, T[168].replace("(доработка 2)", "(доработка 4)"))
set_text(194, T[194].replace("хранение состояний исходных автоматов (доработка 1) – ограничения 1 и 2, новые правила "
                             "для списка вложенных автоматов и адресованных событий (доработки 2–4) – ограничение 3",
                             "хранение состояний исходных автоматов (доработка 2) – ограничения 1 и 2, новые правила "
                             "для адресованных событий и списка вложенных автоматов (доработки 1, 3 и 4) – "
                             "ограничение 3"))
for n in (71, 135, 166, 168, 194):
    assert re.search(r"доработк", T[n])
# разделы: [старая 3][старая 1][старая 4][старая 2]
old3 = [("Доработка 1", 155)] + [(T[n].replace("воспроизводил туш джекпота", "воспроизводил звуковой сигнал джекпота"), n)
                                 for n in (156, 157, 158)]
old2 = [("Доработка 4", 151)] + [(T[n], n) for n in (152, 153, 154)]
for n in list(range(151, 159)):
    delete(n)
after("p", 146, [(t, like, C2 if k == 0 else None, None) for k, (t, like) in enumerate(old3)])
set_text(147, "Доработка 2")
set_text(159, "Доработка 3")
after("p", 162, [(t, like, None, None) for t, like in old2])
assert "воспроизводил звуковой сигнал" in old3[2][0]

with open(TEX, "w", encoding="utf-8") as f:
    f.write(src)
build(BASE, TEX, OUT)
print("built", OUT)
