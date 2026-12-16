"""Round 10 on v7.docx (all earlier edits accepted): 21 references in the journal's format plus the
References list, the introduction paragraph that cites them, and the self-check fixes.
Builds v7_claude.docx."""

import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "tools"))
from docx_review import Doc, q  # noqa: E402
from docx_tex import export, build, to_tex  # noqa: E402

BASE = os.path.join(HERE, "v7.docx")
TEX = os.path.join(HERE, "source10", "article.tex")
OUT = os.path.join(HERE, "v7_claude.docx")

export(BASE, TEX)
src = open(TEX, encoding="utf-8").read()
base = Doc(BASE)
T = base._orig_text


def find(n):
    m = re.compile(r"%% @p %d\n[^\n]*\n(?:%% @(?:comment|format)[^\n]*\n)*" % n).search(src)
    if not m:
        raise KeyError(n)
    return m


def prefix(line):
    if line.startswith("\\item "):
        return "\\item ", ""
    if line.startswith("\\subsection*{"):
        return "\\subsection*{", "}"
    return "", ""


def set_text(n, text, comment=None):
    global src
    m = find(n)
    lines = m.group(0).split("\n")
    a, b = prefix(lines[1])
    lines[1] = a + to_tex(text) + b
    if comment:
        lines.insert(-1, "%% @comment: %s" % comment)
    src = src[:m.start()] + "\n".join(lines) + src[m.end():]


def sub(n, pairs, comment=None):
    t = T[n]
    for old, new in pairs:
        assert t.count(old) == 1, (n, old)
        t = t.replace(old, new)
    set_text(n, t, comment)


def after(n, paras):
    """paras: (text, like, comment)."""
    global src
    m = find(n)
    add = ""
    for text, like, com in paras:
        add += "%% @new like=%d\n%s\n" % (like, to_tex(text))
        if com:
            add += "%% @comment: %s\n" % com
    src = src[:m.end()] + add + src[m.end():]


SC = "Самопроверка: "

# ---------------- литература ----------------
# (русский список, References); формат – как в опубликованной статье [1] (Назаров_Шалыто_Испр_3)
REFS = [
    ("Назаров В. А., Шалыто А. А. Валидация автоматных спецификаций на основе перемножения автоматов. "
     "Информационно-управляющие системы, 2026, № 5, с. 21–36. doi:10.31799/1684-8853-2026-5-21-36",
     "Nazarov V. A., Shalyto A. A. Validation of automata specifications based on automata composition. "
     "Informatsionno-upravliaiushchie sistemy [Information and Control Systems], 2026, no. 5, pp. 21–36 "
     "(In Russian). doi:10.31799/1684-8853-2026-5-21-36"),
    ("Хокканен А. В., Шалыто А. А. Имитатор игрового автомата класса «Однорукий бандит». СПб., ИТМО, 2003, 44 с. "
     "https://is.ifmo.ru/download/SlotMachine_Report.pdf (дата обращения: 20.05.2026).",
     "Khokkanen A. V., Shalyto A. A. Imitator igrovogo avtomata klassa “Odnorukii bandit” [Simulator of the slot "
     "machine of the “One-armed bandit” class]. Saint Petersburg, ITMO Publ., 2003, 44 p. Available at: "
     "https://is.ifmo.ru/download/SlotMachine_Report.pdf (accessed 20 May 2026) (In Russian)."),
    ("Harel D. Statecharts: A visual formalism for complex systems. Science of Computer Programming, 1987, vol. 8, "
     "no. 3, pp. 231–274. doi:10.1016/0167-6423(87)90035-9", None),
    ("André É., Liu S., Liu Y., Choppy C., Sun J., Dong J. S. Formalizing UML state machines for automated "
     "verification – A survey. ACM Computing Surveys, 2023, vol. 55, no. 13s, art. 277. doi:10.1145/3579821", None),
    ("Jurgelaitis M., Ceponiene L., Butkiene R. Solidity code generation from UML state machines in model-driven "
     "smart contract development. IEEE Access, 2022, vol. 10, pp. 33465–33481. doi:10.1109/ACCESS.2022.3162227", None),
    ("Поликарпова Н. И., Шалыто А. А. Автоматное программирование. СПб., Питер, 2008, 167 с. "
     "http://is.ifmo.ru/books/_book.pdf (дата обращения: 22.03.2026).",
     "Polikarpova N. I., Shalyto A. A. Avtomatnoe programmirovanie [Automata-based programming]. Saint Petersburg, "
     "Piter Publ., 2008, 167 p. Available at: http://is.ifmo.ru/books/_book.pdf (accessed 22 March 2026) "
     "(In Russian)."),
    ("Miyazawa A., Ribeiro P., Li W., Cavalcanti A., Timmis J., Woodcock J. RoboChart: modelling and verification "
     "of the functional behaviour of robotic applications. Software and Systems Modeling, 2019, vol. 18, no. 5, "
     "pp. 3097–3149. doi:10.1007/s10270-018-00710-z", None),
    ("Li W., Ribeiro P., Miyazawa A., Redpath R., Cavalcanti A., Alden K., Woodcock J., Timmis J. Formal design, "
     "verification and implementation of robotic controller software via RoboChart and RoboTool. Autonomous Robots, "
     "2024, vol. 48, no. 6, art. 14. doi:10.1007/s10514-024-10163-7", None),
    ("Baier C., Katoen J.-P. Principles of model checking. Cambridge, MIT Press, 2008, 975 p.", None),
    ("Grobelna I. Formal verification of control modules in cyber-physical systems. Sensors, 2020, vol. 20, no. 18, "
     "art. 5154. doi:10.3390/s20185154", None),
    ("Ye K., Cavalcanti A., Foster S., Miyazawa A., Woodcock J. Probabilistic modelling and verification using "
     "RoboChart and PRISM. Software and Systems Modeling, 2022, vol. 21, no. 2, pp. 667–716. "
     "doi:10.1007/s10270-021-00916-8", None),
    ("Dubslaff C., Wienhöft P., Fehnker A. Lazy model checking for recursive state machines. Software and Systems "
     "Modeling, 2024, vol. 23, no. 2, pp. 369–401. doi:10.1007/s10270-024-01159-z", None),
    ("Zhang X., Yang Z., Kong H., Kong W. Formal verification of hierarchical Ptolemy II synchronous-reactive models "
     "with bounded model checking. 2022 IEEE 22nd International Conference on Software Quality, Reliability and "
     "Security (QRS), IEEE, 2022, pp. 410–421. doi:10.1109/QRS57517.2022.00049", None),
    ("Pollard S. D., Armstrong R. C., Bender J., Hulette G. C., Mahmood R. S., Morris K., Rawlings B. C., "
     "Aytac J. M. Q: A sound verification framework for statecharts and their implementations. Proceedings of the "
     "8th ACM SIGPLAN International Workshop on Formal Techniques for Safety-Critical Systems (FTSCS 2022), ACM, "
     "2022, pp. 16–26. doi:10.1145/3563822.3568014", None),
    ("Filipovikj P., Ung G., Gurov D., Nyberg M. Bounded invariant checking for Stateflow. Electronic Proceedings "
     "in Theoretical Computer Science (EPTCS), 2022, vol. 371, pp. 38–52. doi:10.4204/EPTCS.371.3", None),
    ("Doostali S., Babamir S. M., Javani M. Using a process algebra interface for verification and validation of "
     "UML statecharts. Computer Standards & Interfaces, 2023, vol. 86, art. 103739. "
     "doi:10.1016/j.csi.2023.103739", None),
    ("Ferreira D., Lima L. Verifying integrated designs of UML state machines and activities using CSP. Formal "
     "Methods: Foundations and Applications (SBMF 2024), LNCS, Springer, 2024, pp. 68–85. "
     "doi:10.1007/978-3-031-78116-2_5", None),
    ("Wu R., Du Y., Li M. A model transformation method based on Simulink/Stateflow for validation of UML "
     "statechart diagrams. Mathematics, 2025, vol. 13, no. 5, art. 724. doi:10.3390/math13050724", None),
    ("Ануреев И. С., Гаранина Н. О., Лях Т. В., Розов А. С., Зюбин В. Е., Горлач С. П. Дедуктивная верификация "
     "Reflex-программ. Программирование, 2020, № 4, с. 14–26. doi:10.31857/S0132347420040020",
     "Anureev I. S., Garanina N. O., Liakh T. V., Rozov A. S., Zyubin V. E., Gorlatch S. P. Deductive verification "
     "of Reflex programs. Programming and Computer Software, 2020, vol. 46, no. 4, pp. 261–272. "
     "doi:10.1134/S0361768820040027"),
    ("Бурдонов И. Б., Косачев А. С. Система автоматов: условия детерминизма и тестирование. Труды Института "
     "системного программирования РАН, 2016, т. 28, № 1, с. 151–184. doi:10.15514/ISPRAS-2016-28(1)-9, "
     "EDN: WAPNTP",
     "Burdonov I. B., Kossatchev A. S. Automata system: determinism conditions and testing. Proceedings of the "
     "Institute for System Programming of the RAS, 2016, vol. 28, no. 1, pp. 151–184 (In Russian). "
     "doi:10.15514/ISPRAS-2016-28(1)-9, EDN: WAPNTP"),
    ("Tvardovskii A., El-Fakih K., Yevtushenko N. Testing and incremental conformance testing of timed state "
     "machines. Science of Computer Programming, 2024, vol. 233, art. 103053. doi:10.1016/j.scico.2023.103053",
     None),
]
assert len(REFS) == 21

INTRO = ("Автоматы, вложенные в состояния других автоматов, введены в нотации Statecharts [3] и сейчас используются в "
         "диаграммах состояний UML [4, 5], в автоматном программировании [6] и в программах управления роботами "
         "[7, 8]. Для проверки таких автоматов чаще всего применяют верификацию на моделях [9–11]. Вложенные автоматы "
         "при этом проверяют с учётом их иерархии [12, 13]. Отдельно разработаны методы проверки моделей Stateflow "
         "[14, 15] и диаграмм состояний UML [16–18]. Для управляющих программ применяют также дедуктивную "
         "верификацию [19] и тестирование [20, 21]. Однако верификация и валидация вложенных автоматов путём "
         "перемножения автоматов не проводилась.")
set_text(44, INTRO,
         "Список литературы расширен до 21 источника, и этот абзац ссылается на все новые источники по группам. "
         "Ваша последняя фраза сохранена. 16 из 21 источника – 2019–2026 гг.; старые оставлены только там, где без "
         "них нельзя: Statecharts [3] – первоисточник вложенных автоматов, [2] – источник примера, [6] – "
         "автоматное программирование, [9] – учебник по верификации на моделях, [20] – тестирование систем "
         "автоматов. Самоцитирований 3 из 21 (14 %): [1], [2], [6]. Все выходные данные сверены по DOI (Crossref).")

OLD_REFS = list(range(198, 206))
WHOLE = {}
for k, n in enumerate(OLD_REFS):
    if k >= 3:
        WHOLE[T[n]] = "%d. %s" % (k + 1, REFS[k][0])
        continue
    set_text(n, "%d. %s" % (k + 1, REFS[k][0]),
             "Литература оформлена так же, как в опубликованной статье [1]: без «//», через запятые, источники "
             "пронумерованы в порядке ссылок в тексте. Как в образце, после doi точка не ставится, а после "
             "«дата обращения» – ставится." if k == 0 else None)
more = [("%d. %s" % (k + 1, REFS[k][0]), 205, None) for k in range(8, 21)]
more.append(("References", 197, "Добавлен список References, как в статье [1]. Русские источники – в "
                                "транслитерации с переводом названия и пометкой (In Russian); для статьи Кузьмина и "
                                "Соколова указан английский перевод журнала с его doi."))
more += [("%d. %s" % (k + 1, en or ru), 205, None) for k, (ru, en) in enumerate(REFS)]
after(205, more)

# ---------------- самопроверка ----------------
sub(70, [("сравнивается..", "сравнивается.")], SC + "две точки в конце.")
sub(74, [("датчик случайных чисел случайно определяет", "датчик случайных чисел определяет")],
    SC + "«случайных… случайно» – повтор.")
sub(78, [("– ограничения 1;", "– случай ограничения 1;")],
    SC + "«– ограничения 1» читалось как обрыв фразы; теперь как в п. 1 («– случай предыдущей работы»). То же в п. 3 и 4.")
sub(79, [("– ограничения 2;", "– случай ограничения 2;")])
sub(80, [("– ограничения 3.", "– случай ограничения 3.")])
sub(134, [("(перехода из состояния в само себя)", "(перехода в то же состояние)")], SC + "проще и грамотнее.")
sub(159, [("и состояние «Выплата джекпота» автомата A3 – тоже содержит A4.",
           "а состояние «Выплата джекпота» автомата A3 тоже содержит A4.")],
    SC + "лишнее тире между подлежащим и сказуемым.")
sub(160, [("Если же это нарушается происходит ошибка.",
           "Если же вложенный автомат сам содержит вложенные автоматы, возникает ошибка.")],
    SC + "не было запятой, и было неясно, что именно «нарушается».")
sub(166, [("содержит лишь три состояния", "содержит лишь 3 состояния")],
    SC + "в соседнем требовании 3 и в остальном тексте число состояний записано цифрами (как «9» в аннотации).")
ORDER_NOTE = (SC + "из трёх проверяемых условий два («Обратный вызов», «Первая реакция вложенного автомата») были "
    "подзаголовками, а первое – словами в начале абзаца. Теперь «Порядок перемножения» – такой же подзаголовок.")
after(163, [("Порядок перемножения", 169, None)])
sub(194, [("Остаются ограничения: не допускается обратный вызов, первую реакцию вложенного автомата проверяет "
            "разработчик.",
            "Остаются два ограничения: обратный вызов и первая реакция вложенного автомата. Программа обнаруживает "
            "их на этапе 1, после чего делается попытка эвристической корректировки системы автоматов, а если она "
            "не удаётся, метод неприменим.")],
    SC + "заключение согласовано с аннотацией и этапом 1 (ваши правки 7 и 15 прошлого круга).")
set_text(196, T[196], SC + "ссылка ведёт на коммит 0f88ca4, где ещё нет этапа 1 (проверки применимости): он в MR #2, "
                           "который не слит. После слияния MR #2 ссылку нужно заменить на коммит слияния – пришлю его.")

with open(TEX, "w", encoding="utf-8") as f:
    f.write(src)


# ---------------- шапка: как в опубликованной статье [1] ----------------
def swap(d, p, old, parts):
    """Tracked replacement of the run whose text is `old` by runs [(text, rpr_source_run)]."""
    r = next(r for r in p.iter(q("w:r")) if "".join(t.text or "" for t in r.findall(q("w:t"))) == old)
    srcs = [(t, s if s is not None else r) for t, s in parts]
    rprs = [s.find(q("w:rPr")) for _, s in srcs]
    dele = d._mark("w:del")
    r.addprevious(dele)
    dele.append(r)
    for t in r.findall(q("w:t")):
        t.tag = q("w:delText")
    ins = d._mark("w:ins")
    for (t, _), rpr in zip(srcs, rprs):
        ins.append(d._run(rpr, t))
    dele.addnext(ins)


def run_with(p, text):
    return next(r for r in p.iter(q("w:r")) if "".join(t.text or "" for t in r.findall(q("w:t"))) == text)


def text_of(p):
    return "".join(t.text or "" for t in p.iter(q("w:t")))


def replace_whole(d, p, new_text):
    runs = [r for r in p if r.tag == q("w:r") and r.find(q("w:t")) is not None]
    rpr = runs[0].find(q("w:rPr"))
    for r in runs:
        dele = d._mark("w:del")
        r.addprevious(dele)
        dele.append(r)
        for t in r.findall(q("w:t")):
            t.tag = q("w:delText")
    ins = d._mark("w:ins")
    ins.append(d._run(rpr, new_text))
    dele.addnext(ins)


def hook(d):
    for p in list(d._paras):
        t = text_of(p)
        if t in WHOLE:
            replace_whole(d, p, WHOLE[t])
    p = next(p for p in d._paras if text_of(p).startswith("Порядок перемножения. Автомат-произведение"))
    r = [r for r in p if r.tag == q("w:r") and r.find(q("w:t")) is not None][0]
    t = r.find(q("w:t"))
    head = "Порядок перемножения. "
    assert t.text.startswith(head)
    import copy
    rest = copy.deepcopy(r)
    rest.find(q("w:t")).text = t.text[len(head):]
    rest.find(q("w:t")).set("{http://www.w3.org/XML/1998/namespace}space", "preserve")
    t.text = head
    r.addnext(rest)
    dele = d._mark("w:del")
    r.addprevious(dele)
    dele.append(r)
    t.tag = q("w:delText")
    d._comment_on(p, ORDER_NOTE)
    p = next(p for p in d._paras
             if "".join(t.text or "" for t in p.iter(q("w:t"))).startswith("Состояния подписаны"))
    last = [r for r in p if r.tag == q("w:r") and r.find(q("w:t")) is not None][-1]
    assert "".join(t.text or "" for t in last.findall(q("w:t"))).rstrip().endswith("приведено ниже"), [t.text for t in last.iter(q("w:t"))]
    ins = d._mark("w:ins")
    ins.append(d._run(last.find(q("w:rPr")), ":"))
    last.addnext(ins)
    d._comment_on(p, SC + "не было знака в конце фразы перед списком.")
    p3, p4, p33, p34 = (d._paras[n] for n in (3, 4, 33, 34))
    sup_ru, sup_en = run_with(p3, "а"), run_with(p33, "a")
    swap(d, p3, "Бакалавр прикладной математики и информатики", [("бакалавр", None)])
    swap(d, p3, "Докт. техн. наук, Профессор, orcid.org/0000-0002-2723-2077",
         [("доктор техн. наук, профессор, orcid.org/0000-0002-2723-2077", None)])
    bold = run_with(p3, "А. А. Шалыто, ")
    swap(d, p3, "А. А. Шалыто, ", [("А. А. Шалыто", bold), ("а", sup_ru), (", ", bold)])
    d._comment_on(p3, SC + "шапка оформлена как в опубликованной статье [1]: «бакалавр», «доктор техн. наук, "
                          "профессор» со строчной, у второго автора добавлена отметка аффилиации «а». То же в "
                          "английской шапке и в названии университета.")
    swap(d, p4, "Санкт-Петербургский национальный исследовательский университет информационных технологий, механики "
                "и оптики, Кронверкский пр., 49, Санкт-Петербург, 197101, РФ",
         [("Университет ИТМО, Кронверкский пр., 49, Санкт-Петербург, 197101, РФ", None)])
    swap(d, p33, "Bachelor of science in applied mathematics and informatics", [("Bachelor", None)])
    bold = run_with(p33, "A. A. Shalyto, ")
    swap(d, p33, "A. A. Shalyto, ", [("A. A. Shalyto", bold), ("a", sup_en), (", ", bold)])
    swap(d, p34, "Saint Petersburg National Research University of Information Technologies, Mechanics and Optics, "
                 "49 Kronverksky Ave., 197101 St. Petersburg, Russian Federation",
         [("ITMO University, 49, Kronverksky Pr., 197101, Saint-Petersburg, Russian Federation", None)])


build(BASE, TEX, OUT, hook=hook)
print("built", OUT)
