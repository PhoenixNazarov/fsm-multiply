"""Convert a UniMod model (.unimod) into a benchmark system (JSON, the format read by src/SystemJson.kt).

Mapping (documented in benchmark/README.md):
- every UniMod state machine becomes an automaton; subMachineHandles of a state become nested automata;
- composite states inside one machine are flattened: a transition into a composite state goes to its initial
  substate, transitions of a composite state are inherited by its substates with lower priority;
- guards are put in DNF; transitions of one state and event get mutually exclusive guards in their priority
  order (own before inherited, then file order), each DNF term becomes a separate transition;
- '*' (any event) is expanded into the events that the state has no own transition for;
- actions on entering a state are appended to every transition into that state;
- the root machine declares every event of the system as an environment event, a nested machine declares the
  events it uses as events received from its parent.
"""
import json
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import guards as G  # noqa: E402
from unimod_parse import parse  # noqa: E402

SAN = re.compile(r"[^0-9A-Za-z_]+")


def san(x):
    return SAN.sub("_", x).strip("_")


def convert(path, name, source):
    m = parse(path)
    S, T = m["states"], m["transitions"]
    machines = [x["name"] for x in m["machines"]]
    missing = sorted({sm for s in S.values() for sm in s["submachines"] if sm not in machines})
    for s in S.values():  # nested machines that the archive does not contain
        s["submachines"] = [sm for sm in s["submachines"] if sm in machines]
    nested_in = {}
    for s in S.values():
        for sm in s["submachines"]:
            nested_in.setdefault(sm, s["machine"])
    roots = [x for x in machines if x not in nested_in]
    if len(roots) != 1:
        raise ValueError("expected one root state machine, got %s" % roots)
    # machines reachable from the root through nesting
    order, todo = [], [roots[0]]
    while todo:
        x = todo.pop(0)
        if x in order:
            continue
        order.append(x)
        todo += [sm for s in S.values() if s["machine"] == x for sm in s["submachines"]]

    out_by = {}
    for t in T:
        out_by.setdefault(t["src"], []).append(t)

    def children(sid, kind=None):
        return [c for c in S[sid]["children"] if kind is None or S[c]["kind"] == kind]

    def enter(sid):
        """Entering state sid: (leaf, actions)."""
        acts = list(S[sid]["actions"])
        inits = children(sid, "initial")
        if S[sid]["kind"] in ("normal", "top") and inits and [c for c in S[sid]["children"] if S[c]["kind"] != "initial"]:
            init_t = out_by.get(inits[0], [])
            if not init_t:
                raise ValueError("initial state without transition in %s" % S[sid]["name"])
            t = init_t[0]
            leaf, more = enter(t["dst"])
            return leaf, acts + t["actions"] + more
        return sid, acts

    def ancestors(sid):
        out, p = [], S[sid]["parent"]
        while p is not None and S[p]["kind"] != "top":
            out.append(p)
            p = S[p]["parent"]
        return out

    all_events = []
    for t in T:
        for e in t["events"]:
            if e != "*" and san(e) not in all_events:
                all_events.append(san(e))

    automata = []
    used_events = {}
    for mach in order:
        top = next(x["top"] for x in m["machines"] if x["name"] == mach)
        leaves = [sid for sid, s in S.items() if s["machine"] == mach and s["kind"] in ("normal", "final")
                  and not [c for c in s["children"] if S[c]["kind"] != "initial"]]
        idx = {sid: k for k, sid in enumerate(leaves)}
        start, _ = enter(top)
        trans, conds, outs, evs = [], set(), set(), []
        for sid in leaves:
            chain = [sid] + ancestors(sid)
            cand = [t for st in chain for t in out_by.get(st, [])]  # priority: own first
            by_event = {}
            for t in cand:
                for e in t["events"]:
                    by_event.setdefault(e, []).append(t)
            star = by_event.pop("*", [])
            for e in all_events:
                if e not in {san(x) for x in by_event}:
                    if star:
                        by_event[e] = star
            for e, ts in by_event.items():
                e = san(e)
                taken = []
                for t in ts:
                    g = G.guard_dnf(t["guard"])
                    g_eff = G.conj(g, G.negate(taken)) if taken else g
                    taken = G.simplify(taken + g)
                    if not g_eff:
                        continue
                    leaf, acts = enter(t["dst"])
                    if leaf not in idx:
                        raise ValueError("transition leaves the machine: %s" % t["label"])
                    outputs = [san(a) for a in t["actions"] + acts]
                    for term in g_eff:
                        guard = [n if p else "!" + n for n, p in sorted(term)]
                        conds.update(n for n, _ in term)
                        outs.update(outputs)
                        trans.append({"from": idx[sid], "to": idx[leaf], "event": e, "guard": guard,
                                      "outputs": outputs})
                    if e not in evs:
                        evs.append(e)
        nested = {}
        for sid in leaves:
            subs = []
            for st in [sid] + ancestors(sid):
                subs += [x for x in S[st]["submachines"] if x not in subs]
            nested[sid] = subs
        events = []
        is_root = mach == order[0]
        for e in (all_events if is_root else evs):
            events.append({"id": e, "kind": "env"} if is_root else {"id": e, "kind": "from", "automaton": nested_in[mach]})
        for c in sorted(conds):
            events += [{"id": c, "kind": "env"}, {"id": "!" + c, "kind": "env"}]
        for o in sorted(outs):
            if o not in {x["id"] for x in events}:
                events.append({"id": o, "kind": "env"})
        automata.append({
            "id": san(mach), "name": mach, "start": idx[start],
            "states": [{"id": idx[sid], "name": S[sid]["name"], "nested": [san(x) for x in nested[sid]]}
                       for sid in leaves],
            "events": events, "transitions": trans,
        })
        used_events[mach] = evs
    if missing:
        source = dict(source, note="model is incomplete: nested machines %s are missing in the archive and "
                                   "were dropped" % ", ".join(missing))
    return {"name": name, "source": source, "automata": automata,
            "order_hint": [san(x) for x in order]}


if __name__ == "__main__":
    src, out, name, url = sys.argv[1:5]
    system = convert(src, name, {"url": url, "file": os.path.basename(src)})
    json.dump(system, open(out, "w", encoding="utf-8"), ensure_ascii=False, indent=1)
    a = system["automata"]
    print("%-28s automata=%d states=%d transitions=%d" % (name, len(a), sum(len(x["states"]) for x in a),
                                                           sum(len(x["transitions"]) for x in a)))
