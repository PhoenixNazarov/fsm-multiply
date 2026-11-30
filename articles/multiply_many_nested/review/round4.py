"""Round 4: the authors' remarks 4.1-4.14 applied to the new base v4_1.docx.

Exports v4_1.docx to source4/article.tex, applies the edits below and builds
v4_2_claude.docx with every change as a tracked proposal (text, formatting,
table borders, run-level abstract fill, thicker interface schemes).
"""

import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "tools"))
from docx_review import Doc, q, _png_size  # noqa: E402
from docx_tex import export, build, to_tex  # noqa: E402
from interface_scheme import render  # noqa: E402

BASE = os.path.join(HERE, "v4_1.docx")
TEX = os.path.join(HERE, "source4", "article.tex")
OUT = os.path.join(HERE, "v4_2_claude.docx")
MEDIA = os.path.join(HERE, "source4", "media")

export(BASE, TEX)
with open(os.path.join(HERE, "v2", "schemes.json"), encoding="utf-8") as f:
    render(json.load(f), MEDIA)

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
a0_px = _png_size(os.path.join(MEDIA, "if_a0.png"))[0]  # noqa


def if_width(stem):
    return min(TEXT_W, TEXT_W * _png_size(os.path.join(MEDIA, stem + ".png"))[0] / a0_px)


def old_width(n):
    p = base._paras[n]
    return int(p.find(".//" + q("wp:extent")).get("cx")) / 360000




# 4.2, 4.3: references
REF2 = ("Хокканен А. В., Шалыто А. А. Имитатор игрового автомата класса «Однорукий бандит». СПбГУ ИТМО, "
        "2003. 44 с. https://is.ifmo.ru/projects/slotmachine/")
set_text(34, T[34].replace("на системе «игровой автомат» [x] из трёх взаимосвязанных автоматов:",
                           "на системе взаимосвязанных автоматов [2]:"),
         "Замечания 4.2–4.3: ссылка [2] на источник системы, источник добавлен в «Литературу».")
after("p", 206, [("2. " + REF2, 206, None, None)])

# 4.4–4.8: Постановка задачи
set_text(42, "Рассматривается система взаимодействующих автоматов, заданная автоматной спецификацией в виде системы "
             "взаимосвязанных графов переходов конечных автоматов. Автоматы системы взаимодействуют тремя способами: "
             "вкладываются в состояния друг друга, посылают друг другу адресованные события и проверяют состояния "
             "друг друга в гвардах. Гварды также называются условиями переходов или охранными условиями. Определение "
             "гварда приведено ниже. Чтобы проверить такую спецификацию, подход из работы [1] строит из всех "
             "автоматов системы один автомат-произведение. После каждого перемножения автомат-произведение "
             "проверяется визуально, например на наличие дедлоков, и при необходимости делается эвристическая "
             "попытка устранения выявленных проблем путем корректировки перемножаемых автоматов. После перемножения "
             "всех автоматов сравнивается функционирование автомата-произведения с функционированием исходной, но, "
             "возможно, откорректированной системы.",
         "Замечания 4.4–4.6: по вашим правкам. Способы взаимодействия переставлены так, чтобы гварды стояли "
         "последними: тогда предложения о гвардах сразу продолжают перечисление.")
set_text(44, T[44].replace("Задача настоящей работы – доработать метод перемножения так, чтобы снять ограничения 1–3.",
                           "Задача настоящей работы – описать метод перемножения автоматов, в котором сняты "
                           "ограничения 1–3."),
         "Замечание 4.7.")
items = {46: "Определить, какие шаги метода приводят к ограничениям 1–3, и доработать их.",
         47: "Дополнить систему «игровой автомат» из работы [1] так, чтобы в ней встречались все три случая "
             "вложенности, и показать на ней работу доработанного метода.",
         48: "Проверить, что автомат-произведение функционирует так же, как исходная система.",
         49: "Указать ограничения, которые остаются после доработки."}
for n, text in items.items():
    set_text(n, text, "Замечание 4.8: после номера пункта – с прописной буквы, в конце точка." if n == 46 else None)

# 4.9, 4.10, 4.11
set_text(56, T[56].replace("если он получился громоздким.",
                           "если он получился громоздким, и исключить некорректности (например, дедлоки)."),
         "Замечание 4.9.")
set_text(58, T[58].replace("требования 1 и 2 (см. раздел «Замечание о порядке умножения»).",
                           "требования 1 и 2, указанные в разделе «Замечание о порядке умножения»."),
         "Замечание 4.10 («множения» в замечании исправлено на «умножения», как в названии раздела).")
set_text(67, T[67].replace("В предыдущей работе система «игровой автомат» состояла",
                           "В предыдущей работе рассматриваемая система состояла"),
         "Замечание 4.11.")

# 4.12: jackpot
after("p", 67, [(
    "Джекпот – это общий выигрыш, который накапливается от игры к игре. При приёме каждого подлинного жетона "
    "автомат A1 увеличивает сумму джекпота (z30) и обновляет индикатор «Джекпот» (z31). Когда срабатывает таймер "
    "третьего барабана (событие e05), специальный рандомайзер случайно определяет, выпала ли джекпот-комбинация "
    "(входная переменная x30). Если она выпала, то автомат A3 переходит из состояния «Накопление» в состояние "
    "«Выплата джекпота», а автомат A0 – в состояние «Выдача жетона» и выдаёт жетоны. Пока выплачивается джекпот, "
    "автомат A1 не принимает жетоны (условие y3!=1). Когда выдача жетонов заканчивается, автомат A0 адресует "
    "автомату A3 событие e33. По этому событию автомат A3 обнуляет джекпот (z32), обновляет его индикатор (z31) "
    "и возвращается в состояние «Накопление», а автомат A4 проигрывает туш джекпота (z42).", 67,
    "Замечание 4.12: объяснено, что такое джекпот и как в нём участвуют автоматы A0, A1, A3 и A4.", None)])

# 4.14: thicker lines in the interface schemes (same widths as in v4_1)
for n, stem in ((96, "if_a0"), (105, "if_a1"), (120, "if_a2"), (136, "if_a3"), (142, "if_a4"), (187, "if_final")):
    image(n, stem + ".png", old_width(n))
comment(97, "Замечание 4.14: на схемах связей (рис. 1, 3, 5, 7, 9, 11) линии сделаны вдвое толще.")

with open(TEX, "w", encoding="utf-8") as f:
    f.write(src)

# 4.1: abstract (run-level, labels kept); 4.13: table 1
# Links between sentences (for the authors' rule "each sentence follows from the previous one"):
# Введение: 1 вводит «автоматную спецификацию»; 2 «такую спецификацию» -> 1, вводит автомат-произведение;
#   3 «Однако» – противопоставление 2, вводит вложенность; 4 «Он» = подход из 2, раскрывает «простые случаи» из 3.
# Цель: «эти три случая» -> перечень в 4.
# Методы: 1 «эти случаи» -> цель; 2 «Затем» – следующий шаг после изменения метода.
# Результаты: 1 «доработанный метод» -> методы; 2 «этой системы» -> 1.
# Практическая значимость: 1 опирается на результаты; 2 «Для этого» -> 1.
# Обсуждение: 1 вводит ограничения; 2 «Главные из них» -> 1; 3 «эти ограничения» -> 2.
ABSTRACT_RU = {
    1: " поведение системы управления часто задают автоматной спецификацией – несколькими взаимодействующими "
       "конечными автоматами. Чтобы проверить такую спецификацию, авторы ранее предложили объединять все её "
       "автоматы в один – автомат-произведение. Однако автомат спецификации может быть вложен в состояние другого "
       "автомата, а для таких автоматов подход работал только в простых случаях. Он не допускал, чтобы в одно "
       "состояние было вложено несколько автоматов, чтобы автомат был вложен в несколько состояний и чтобы "
       "вложенный автомат сам содержал вложенные автоматы. ",
    3: " доработать метод перемножения автоматов так, чтобы он допускал эти три случая вложенности. ",
    5: " найдены шаги метода, из-за которых эти случаи были недопустимы, и эти шаги изменены. Затем доработанный "
       "метод проверен моделированием: поведение автомата-произведения сравнивалось с поведением исходной системы. ",
    6: "Результаты: ",
    7: "доработанный метод применён к системе «игровой автомат» из пяти автоматов, в которой встречаются все три "
       "случая вложенности. Автомат-произведение этой системы содержит 9 состояний (в исходной системе их 16) и "
       "работает так же, как исходная система, на всех проверенных последовательностях входных воздействий. ",
    9: " подход можно применять для проверки систем логического управления, в которых автоматы вложены друг в "
       "друга, в том числе на нескольких уровнях. Для этого можно использовать программу, реализующую метод: она "
       "находится в открытом доступе. ",
    11: "у доработанного метода остаются ограничения. Главные из них: автоматы нужно перемножать в определённом "
        "порядке, а автомат не может отвечать событием на событие, полученное от другого автомата. Снять эти "
        "ограничения планируется в дальнейшей работе.",
}
ABSTRACT_EN = {
    1: " the behavior of a control system is often given by an automaton specification, that is, by several "
       "interacting finite automata. To validate such a specification, the authors earlier proposed combining all "
       "its automata into one, the product automaton. However, an automaton of the specification may be nested in "
       "a state of another automaton, and for such automata the approach worked only in simple cases. It did not "
       "allow several automata nested in one state, an automaton nested in several states, or a nested automaton "
       "that itself contains nested automata. ",
    3: ": to refine the method for the product of automata so that it allows these three nesting cases. ",
    5: ": the steps of the method that made these cases impossible were found and changed. Then the refined method "
       "was checked by simulation: the behavior of the product automaton was compared with the behavior of the "
       "original system. ",
    7: " the refined method was applied to the \"slot machine\" system of five automata, which contains all three "
       "nesting cases. The product automaton of this system has 9 states (the original system has 16) and works "
       "the same as the original system on all checked input sequences. ",
    9: " the approach can be used to validate logic control systems in which automata are nested in each other, "
       "including several levels of nesting. For this, the program implementing the method can be used: it is "
       "publicly available. ",
    11: "the refined method still has restrictions. The main ones are that the automata must be multiplied in a "
        "certain order and that an automaton cannot answer with an event to an event received from another "
        "automaton. Removing these restrictions is planned in further work.",
}


def hook(d):
    for idx, texts in ((5, ABSTRACT_RU), (28, ABSTRACT_EN)):
        start = T[idx][:12]
        p = next(pp for pp, t in zip(d._paras, d._orig_text) if t.startswith(start))
        runs = [r for r in p if r.tag == q("w:r") and r.find(q("w:t")) is not None]
        for k, text in texts.items():
            d.replace_run_text(runs[k], text)
        d._comment_on(p, "Замечание 4.1: аннотация написана по разделам шаблона журнала, полужирные метки "
                         "сохранены." if idx == 5 else "Замечание 4.1: английская аннотация, перевод русской.")
    tbl = d.body.find(q("w:tbl"))
    d.table_borders(tbl)
    d.table_grid(tbl, [2100, 6585])
    for r in tbl.find(q("w:tr")).iter(q("w:r")):
        if r.find(q("w:t")) is not None:
            d.set_run_props(r, bold=True)
    cap = next(p for p, t in zip(d._paras, d._orig_text) if t.startswith("Таблица 1."))
    d._comment_on(cap, "Замечание 4.13: у таблицы 1 рамки у всех ячеек, заголовки столбцов полужирные, первый "
                       "столбец немного шире, чтобы слово «Ограничение» не переносилось.")


build(BASE, TEX, OUT, hook=hook)
print("built", OUT)
