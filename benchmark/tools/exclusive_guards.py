"""Make the guards of one state and one event mutually exclusive in their list order.

    python exclusive_guards.py in.json out.json

The simulator takes the first transition whose guard holds, so the list order is a priority. The method of
multiplication assumes that at most one guard holds. Transition i gets guard_i and not(guard_1 or ... or guard_{i-1})
in DNF; every DNF term becomes a separate transition. y-conditions "yK=V" / "yK!=V" are one variable; two different
values of one automaton exclude each other.
"""
import json
import re
import sys

import guards as G

YV = re.compile(r"^(y\w+?)(!=|=)(\w+)$")


def to_lit(s):
    m = YV.match(s)
    if m:
        return ("%s=%s" % (m.group(1), m.group(3)), m.group(2) == "=")
    return (s[1:], False) if s.startswith("!") else (s, True)


def from_lit(name, pos):
    m = YV.match(name)
    if m:
        return name if pos else "%s!=%s" % (m.group(1), m.group(3))
    return name if pos else "!" + name


def consistent(term):
    vals = {}
    for n, p in term:
        m = YV.match(n)
        if m and p:
            if vals.setdefault(m.group(1), m.group(3)) != m.group(3):
                return False
    return True


def main(src, dst):
    d = json.load(open(src, encoding="utf-8"))
    changed = 0
    for a in d["automata"]:
        declared = {e["id"]: e for e in a["events"]}
        groups, order = {}, []
        for t in a["transitions"]:
            k = (t["from"], t["event"])
            if k not in groups:
                groups[k] = []
                order.append(k)
            groups[k].append(t)
        out = []
        for k in order:
            taken = []
            for t in groups[k]:
                g = [frozenset(to_lit(x) for x in t.get("guard") or [])]
                eff = G.conj(g, G.negate(taken)) if taken else g
                eff = [term for term in eff if consistent(term)]
                taken = G.simplify(taken + g)
                if eff != g:
                    changed += 1
                for term in eff:
                    guard = [from_lit(n, p) for n, p in sorted(term)]
                    for gid in guard:
                        if gid not in declared:
                            base = declared.get(gid.replace("!=", "=")) or declared.get(gid.lstrip("!")) \
                                or declared.get(gid.replace("=", "!=")) or declared.get("!" + gid)
                            if base is None:
                                raise KeyError((a["id"], gid))
                            e = dict(base)
                            e["id"] = gid
                            if e.get("kind") == "state":
                                e["eq"] = "!=" not in gid
                            e["description"] = "не: " + base.get("description", "")
                            a["events"].append(e)
                            declared[gid] = e
                    nt = dict(t)
                    nt["guard"] = guard
                    out.append(nt)
        a["transitions"] = out
    d["name"] = d.get("name", "") + " (взаимоисключающие гварды)"
    json.dump(d, open(dst, "w", encoding="utf-8"), ensure_ascii=False, indent=1)
    print("transitions with a changed guard:", changed,
          "| transitions now:", sum(len(a["transitions"]) for a in d["automata"]))


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
