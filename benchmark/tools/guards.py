"""Boolean guards of UniMod transitions: parse, DNF, priority (g_i and not earlier guards)."""
import re

TOK = re.compile(r"\s*(\(|\)|&&|\|\||!(?!=)|[^()&|!\s][^()&|]*?(?=\s*(?:\)|&&|\|\||$)))")
COMPL = {"<=": ">", "<": ">=", "!=": "=="}  # canonical comparison forms
SAN = re.compile(r"[^0-9A-Za-z_]+")


def atom(text):
    """Literal for an atomic condition: (name, positive)."""
    text = text.strip()
    if text in ("true", "false"):
        return text
    m = re.match(r"^(.+?)\s*(<=|>=|==|!=|<|>)\s*(.+)$", text)
    if m:
        a, op, b = m.group(1).strip(), m.group(2), m.group(3).strip()
        pos = True
        if op in COMPL:
            op, pos = COMPL[op], False
        name = "%s_%s_%s" % (a, {">": "gt", ">=": "ge", "==": "eq"}[op], b)
        return (SAN.sub("_", name).strip("_"), pos)
    return (SAN.sub("_", text).strip("_"), True)


def parse(expr):
    """-> nested tuples ('and', a, b) / ('or', a, b) / ('not', a) / literal."""
    toks = [t for t in TOK.findall(expr) if t.strip()]
    pos = 0

    def peek():
        return toks[pos] if pos < len(toks) else None

    def take():
        nonlocal pos
        pos += 1
        return toks[pos - 1]

    def p_or():
        a = p_and()
        while peek() == "||":
            take()
            a = ("or", a, p_and())
        return a

    def p_and():
        a = p_not()
        while peek() == "&&":
            take()
            a = ("and", a, p_not())
        return a

    def p_not():
        if peek() == "!":
            take()
            return ("not", p_not())
        if peek() == "(":
            take()
            a = p_or()
            assert take() == ")", expr
            return a
        return ("lit", atom(take()))

    r = p_or()
    assert pos == len(toks), (expr, toks)
    return r


def dnf(node, neg=False):
    """-> list of terms; term = frozenset of (name, positive). [] = false, [frozenset()] = true."""
    k = node[0]
    if k == "lit":
        a = node[1]
        if a in ("true", "false"):
            return [frozenset()] if (a == "true") != neg else []
        return [frozenset([(a[0], a[1] != neg)])]
    if k == "not":
        return dnf(node[1], not neg)
    if (k == "and") != neg:  # and, or not-or
        left, right = dnf(node[1], neg), dnf(node[2], neg)
        out = [x | y for x in left for y in right]
    else:
        out = dnf(node[1], neg) + dnf(node[2], neg)
    return simplify(out)


def simplify(terms):
    terms = [t for t in terms if not any((n, not p) in t for n, p in t)]  # x and !x
    terms = list(dict.fromkeys(terms))
    return [t for t in terms if not any(o < t for o in terms)]  # absorption


def negate(terms):
    """not (t1 or t2 ...) in DNF."""
    out = [frozenset()]
    for t in terms:
        out = simplify([o | frozenset([(n, not p)]) for o in out for (n, p) in t]) if t else []
    return out


def conj(a, b):
    return simplify([x | y for x in a for y in b])


def guard_dnf(expr):
    return [frozenset()] if not expr else dnf(parse(expr))
