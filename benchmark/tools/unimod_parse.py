"""Parse a UniMod graphical model (.unimod) into a plain structure.

machine: {name, root_state}; state: {id, name, kind (normal|initial|final|top), submachines, actions, children}
transition: {src, dst, events, guard, actions}
"""
import re
import xml.etree.ElementTree as ET

KIND = {"GNormalState": "normal", "GInitialState": "initial", "GFinalState": "final", "GTopState": "top"}


def _props(node):
    return {p.get("name"): p.get("value") for p in node.findall("property")}


def _label(text):
    """'e3, e4 [o2.x3 && !o1.x1] / o2.z4, o1.z10' -> (events, guard, actions)."""
    text = (text or "").strip()
    actions = []
    if "/" in text:
        text, act = text.split("/", 1)
        actions = [a.strip() for a in act.split(",") if a.strip()]
    guard = None
    m = re.search(r"\[(.*)\]", text, re.S)
    if m:
        guard = m.group(1).strip() or None
        text = text[:m.start()] + text[m.end():]
    if ":" in text:  # "Comment: e411" - a free-text comment before the event
        text = text.rsplit(":", 1)[1]
    events = [e.strip() for e in re.split(r"[,\s]+", text.strip()) if e.strip()]
    return events, guard, actions


def parse(path):
    raw = open(path, "rb").read()
    raw = re.sub(rb"<!DOCTYPE[^>]*>", b"", raw)
    root = ET.fromstring(raw)
    elements = root.find("elements")
    machines, states, transitions, providers, objects = [], {}, [], [], []

    def walk_state(node, machine, parent):
        sid = node.get("id")
        kind = KIND.get(node.get("type").rsplit(".", 1)[-1], "normal")
        p = _props(node)
        st = {"id": sid, "name": p.get("name", sid), "kind": kind, "machine": machine, "parent": parent,
              "submachines": [s.strip() for s in (p.get("subMachineHandles") or "").split(",") if s.strip()],
              "actions": [a.strip() for a in (p.get("actions") or "").split(",") if a.strip()],
              "children": []}
        states[sid] = st
        comps = sorted(node.findall("composited"), key=lambda c: c.get("role"))
        for comp in comps:
            for child in comp.findall("node"):
                st["children"].append(walk_state(child, machine, sid))
        return sid

    for node in elements.findall("node"):
        t = node.get("type").rsplit(".", 1)[-1]
        p = _props(node)
        if t == "GStateMachine":
            top = node.find("composited/node")
            machines.append({"name": p["name"], "top": walk_state(top, p["name"], None)})
        elif t == "GEventProviderHandler":
            providers.append(p.get("name"))
        elif t == "GControlledObjectHandler":
            objects.append(p.get("name"))

    def all_edges(el):
        for e in el.iter("edge"):
            yield e

    for e in all_edges(root):
        if not e.get("type").endswith("GTransition"):
            continue
        p = _props(e)
        events, guard, actions = _label(p.get("labelText") or p.get("name") or "")
        if p.get("event") is not None:  # some UniMod versions keep the parts separately
            events = [x.strip() for x in p["event"].split(",") if x.strip()]
            guard = p.get("guard") or guard
            actions = [a.strip() for a in (p.get("actions") or "").split(",") if a.strip()]
        transitions.append({"src": e.get("client"), "dst": e.get("supplier"), "events": events, "guard": guard,
                            "actions": actions, "label": p.get("labelText")})
    return {"machines": machines, "states": states, "transitions": transitions, "providers": providers,
            "objects": objects}


if __name__ == "__main__":
    import sys
    m = parse(sys.argv[1])
    for mach in m["machines"]:
        print(mach["name"])
    for t in m["transitions"][:10]:
        print(t)
