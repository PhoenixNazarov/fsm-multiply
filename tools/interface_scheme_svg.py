"""Interface schemes ("схемы связей") as vector SVG and as PlantUML text.

    python interface_scheme_svg.py spec.json out_dir [stem=name ...]

The layout is the one of interface_scheme.py (the PNG pictures in the article):
the HTML page is laid out in headless Chromium, the position of every cell, its
borders and its text are read back, and the same picture is written as SVG with
rectangles and <text>. Next to it a PlantUML file with the same content is
written (a table: group, description, id | id, description, group).

Optional stem=name arguments rename the output files, e.g. if_a0=fig01_scheme_a0.
"""

import html
import json
import os
import subprocess
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from interface_scheme import page  # noqa: E402

FONT = "'Times New Roman', 'Liberation Serif', serif"

MEASURE = """
const { chromium } = require('playwright');
(async () => {
  const jobs = JSON.parse(process.argv[2]);
  const b = await chromium.launch();
  const p = await b.newPage();
  const out = {};
  for (const [stem, src] of jobs) {
    await p.goto('file://' + src);
    out[stem] = await p.evaluate(() => {
      const s = document.getElementById('s');
      const o = s.getBoundingClientRect();
      const cells = [];
      for (const d of s.children) {
        const r = d.getBoundingClientRect(), cs = getComputedStyle(d);
        const c = { x: r.left - o.left, y: r.top - o.top, w: r.width, h: r.height,
                    bt: parseFloat(cs.borderTopWidth), bb: parseFloat(cs.borderBottomWidth),
                    bl: parseFloat(cs.borderLeftWidth), br: parseFloat(cs.borderRightWidth), text: d.textContent };
        if (d.firstChild) {
          const rg = document.createRange(); rg.selectNodeContents(d);
          const t = rg.getBoundingClientRect();
          c.tx = t.left - o.left; c.ty = t.top - o.top + t.height / 2;
        }
        cells.push(c);
      }
      return { w: o.width, h: o.height, cells };
    });
  }
  console.log(JSON.stringify(out));
  await b.close();
})();
"""


def measure(specs):
    tmp = tempfile.mkdtemp()
    jobs = []
    for stem, spec in specs.items():
        src = os.path.join(tmp, stem + ".html")
        with open(src, "w", encoding="utf-8") as f:
            f.write(page(spec))
        jobs.append([stem, src])
    js = os.path.join(tmp, "measure.js")
    with open(js, "w") as f:
        f.write(MEASURE)
    root = subprocess.run(["npm", "root", "-g"], capture_output=True, text=True).stdout.strip()
    env = dict(os.environ, NODE_PATH=root)
    res = subprocess.run(["node", js, json.dumps(jobs)], check=True, env=env, capture_output=True, text=True)
    return json.loads(res.stdout)


def f(v):
    return ("%.2f" % v).rstrip("0").rstrip(".")


def svg(lay):
    w, h = lay["w"], lay["h"]
    out = ['<?xml version="1.0" encoding="UTF-8"?>',
           '<svg xmlns="http://www.w3.org/2000/svg" width="%spx" height="%spx" viewBox="0 0 %s %s">'
           % (f(w), f(h), f(w), f(h)),
           '<rect x="0" y="0" width="%s" height="%s" fill="#ffffff"/>' % (f(w), f(h)),
           '<g fill="#000000">']
    for c in lay["cells"]:
        x, y, cw, ch = c["x"], c["y"], c["w"], c["h"]
        for side, bw in (("t", c["bt"]), ("b", c["bb"]), ("l", c["bl"]), ("r", c["br"])):
            if bw <= 0:
                continue
            rx, ry, rw, rh = {"t": (x, y, cw, bw), "b": (x, y + ch - bw, cw, bw),
                              "l": (x, y, bw, ch), "r": (x + cw - bw, y, bw, ch)}[side]
            out.append('<rect x="%s" y="%s" width="%s" height="%s"/>' % (f(rx), f(ry), f(rw), f(rh)))
    out.append('</g>')
    out.append('<g font-family="%s" font-size="15" fill="#000000">' % html.escape(FONT))
    for c in lay["cells"]:
        if c["text"]:
            out.append('<text x="%s" y="%s" dominant-baseline="central">%s</text>'
                       % (f(c["tx"]), f(c["ty"]), html.escape(c["text"], quote=False)))
    out.append('</g>')
    out.append('</svg>')
    return "\n".join(out) + "\n"


def puml(spec):
    """Same content as a PlantUML table: inputs on the left, outputs on the right."""
    def rows(groups):
        r = []
        for k, (name, items) in enumerate(groups):
            if k:
                r.append(None)
            for i, (ident, desc) in enumerate(items):
                r.append((name if i == 0 else "", desc, ident))
        return r

    left, right = rows(spec["inputs"]), rows(spec["outputs"])
    n = max(len(left), len(right))
    left += [None] * (n - len(left))
    right += [None] * (n - len(right))
    lines = ["@startuml", "skinparam monochrome true", 'skinparam defaultFontName "Liberation Serif"',
             "skinparam defaultFontSize 15", "skinparam shadowing false",
             "skinparam rectangle {", "  BorderThickness 2", "  RoundCorner 0", "  BackgroundColor white", "}",
             "rectangle scheme [", "Автомат **%s**" % spec["name"], "",
             "|= Источник |= Вход |= id |= id |= Выход |= Получатель |"]
    for a, b in zip(left, right):
        la = a or ("", "", "")
        rb = b or ("", "", "")
        cells = [la[0], la[1], la[2], rb[2], rb[1], rb[0]]
        lines.append("| " + " | ".join(c if c else " " for c in cells) + " |")
    lines += ["]", "@enduml"]
    return "\n".join(lines) + "\n"


def main():
    with open(sys.argv[1], encoding="utf-8") as fh:
        specs = json.load(fh)
    out_dir = sys.argv[2]
    names = dict(a.split("=", 1) for a in sys.argv[3:])
    if names:
        specs = {k: v for k, v in specs.items() if k in names}
    os.makedirs(out_dir, exist_ok=True)
    for stem, lay in measure(specs).items():
        base = os.path.join(out_dir, names.get(stem, stem))
        with open(base + ".svg", "w", encoding="utf-8") as fh:
            fh.write(svg(lay))
        with open(base + ".puml", "w", encoding="utf-8") as fh:
            fh.write(puml(specs[stem]))
        print(base)


if __name__ == "__main__":
    main()
