"""Emit the bilingual static gallery and CSV from formulae and certified centers."""

from decimal import Decimal, localcontext
from fractions import Fraction
from pathlib import Path
import argparse
import cmath
import json
import math
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
BASE = "https://github.com/harrykane8816627373-cell/mordell-research"
BLOB = BASE + "/blob/main/"
PROOFS = {
    **{n: "docs/CONFIGURATIONS.md" for n in range(2, 5)},
    5: "studies/earlier-results/five_point_method.md",
    6: "studies/earlier-results/six_seven_verification.md",
    7: "studies/earlier-results/six_seven_verification.md",
    8: "studies/eight-point-global/README.md",
    9: "studies/nine-point-global/README.md",
    10: "studies/ten-point-sharp-contacts/README.md",
    11: "studies/eleven-point-global/README.md",
    12: "studies/twelve-point-sharp-global/README.md",
    13: "studies/thirteen-point-global/README.md",
    14: "studies/fourteen-point-global/README.md",
    15: "studies/fifteen-point-global/README.md",
    16: "studies/sixteen-point-global/README.md",
    17: "studies/seventeen-point-global/README.md",
    18: "studies/eighteen-point-global/README.md",
    19: "studies/nineteen-point-global/README.md",
    20: "studies/twenty-point-global/README.md",
    21: "studies/twenty-one-point-global/README.md",
    22: "studies/twenty-two-point-global/README.md",
    23: "studies/twenty-three-point/README.md",
    24: "studies/twenty-four-point/README.md",
    25: "studies/twenty-five-point/DIRECTIONS.md",
}
VALUES = {10: "5.382302589566", 11: "3.188832084932", 12: "2.599464093232",
          13: "2.457338543554", 14: "3.163671705335", 15: "4.620677150029",
          16: "9.084490513917", 17: "2.065764737911", 18: "6.458758177121",
          19: "2.607292971257", 20: "1.186728754180", 21: "7.146962623759", 22: "4.892425249790",
          23: "4.145946837805", 24: "4.700526336239", 25: "6.323126292445"}
# Each entry is a population, or a radial level for n = 10, 12.
GROUPS = {10: (2, 4, 4), 11: (3, 8), 12: (3, 3, 6), 13: (4, 9),
          14: (4, 10), 15: (4, 11), 16: (5, 11), 17: (1, 5, 11), 18: (1, 6, 11),
          19: (1, 6, 6, 6), 20: (1, 6, 13), 21: (1, 7, 13), 22: (1, 7, 7, 7),
          23: (1, 8, 14), 24: (2, 8, 14), 25: (3, 8, 14)}
BANDS25 = (("inner", 202, 435), ("middle", 565, 880), ("outer", 1032, 1335))
NAMES = {
    2: ("一对对径点", "Antipodal pair"),
    3: ("正三角形", "Equilateral triangle"),
    4: ("正方形", "Square"),
    5: ("正五边形", "Regular pentagon"),
    6: ("原点与正五边形", "Centre and pentagon"),
    7: ("原点与正六边形", "Centre and hexagon"),
    8: ("原点与正七边形", "Centre and heptagon"),
    9: ("原点与正八边形", "Centre and octagon"),
    10: ("三层 · 两条镜轴", "Three radii · two axes"),
    11: ("七种半径 · 一条镜轴", "Seven radii · one axis"),
    12: ("三层 · 三条镜轴", "Three radii · three axes"),
    13: ("七种半径 · 一条镜轴", "Seven radii · one axis"),
    14: ("五种半径 · 两条镜轴", "Five radii · two axes"),
    15: ("九种半径 · 一条镜轴", "Nine radii · one axis"),
    16: ("九种半径 · 一条镜轴", "Nine radii · one axis"),
    17: ("十种半径 · 一条镜轴", "Ten radii · one axis"),
    18: ("十一种半径 · 一条镜轴", "Eleven radii · one axis"),
    19: ("原点与三个正六边形", "Origin and three regular hexagons"),
    20: ("两点在唯一镜轴上", "Two points on the sole reflection axis"),
    21: ("三点在唯一镜轴上", "Three points on the sole reflection axis"),
    22: ("原点与三个正七边形", "Origin and three regular heptagons"),
    23: ("原点与十一对对径点", "Origin and eleven antipodal pairs"),
    24: ("极值构型的十二对对径点", "Twelve antipodal pairs in the maximizer"),
    25: ("候选构型与唯一镜轴", "Candidate with one reflection axis"),
}


def need(ok, what):
    if not ok:
        raise ValueError(what)


def config(n):
    if n < 10:
        m = n if n <= 5 else n - 1
        z = [0j] * (n - m) + [math.sqrt(n/m)*cmath.exp(2j*math.pi*k/m) for k in range(m)]
        groups = (n,) if n <= 5 else (1, n - 1)
    elif n == 25:
        data = json.loads((ROOT/"studies/validated-maxima-nov8/certificates.json").read_bytes())
        row, = (r for r in data["rows"] if r["n"] == n)
        need(row["classification"] == "strict_local_maximum_mod_rotation", "local root")
        xy = row["center_numerators"][:]
        xy.insert(1, 0)
        # Rotate the ray through vertex 22 to the positive real axis.
        a,b = xy[44:46]
        with localcontext() as ctx:
            ctx.prec = 90
            scale = Decimal(a*a+b*b).sqrt()*2**data["center_exponent"]
            z = [complex(Decimal(a*x+b*y)/scale, Decimal(a*y-b*x)/scale)
                 for x,y in zip(xy[::2],xy[1::2])]
        groups = GROUPS[n]
        need([i for i,v in enumerate(z) if abs(v.imag)<1e-14] == [17,21,22], "axial vertices")
        need(all(min(abs(v.conjugate()-u) for u in z)<1e-14 for v in z), "mirror pairs")
        need(len({round(abs(v),10) for v in z}) == 14, "candidate radii")
        need(tuple(sum(l < abs(v)*1000 < h for v in z) for _,l,h in BANDS25) == groups,
             "25-point populations")
    elif n == 24:
        raw = json.loads((ROOT/"studies/twenty-four-point/peak.json").read_bytes())
        z = [complex(a,b)/2**300 for a,b in raw]
        need(all(-p in z and p.conjugate() in z for p in z), "antipodal pairs and axes")
        need(len(set(a*a+b*b for a,b in raw)) == 8, "eight radii")
        need(all(.53 < abs(p) < .84 for p in z[:8]) and
             all(1.066 < abs(p) < 1.33 for p in z[8:22]) and
             all(.145 < abs(p) < .314 for p in z[22:]), "24-point groups")
        groups = GROUPS[n]
    elif n == 23:
        # Evaluate the same dyadic reference used by the proof at phase zero.
        sys.path.insert(0, str(ROOT/"studies"/"twenty-three-point"))
        import phase
        q, _ = phase.read_curve(8)
        _, _, points, _ = phase.world(q, phase.zero, 8)
        z = [complex((v.a.lo+v.a.hi)/(2*phase.S), (v.b.lo+v.b.hi)/(2*phase.S))
             for v in points]
        need(abs(z[22]) < 1e-80 and all(min(abs(v+w) for w in z) < 1e-14 and
             min(abs(v.conjugate()-w) for w in z) < 1e-14 for v in z), "two axes")
        need(len({round(abs(v),10) for v in z}) == 8, "eight radial levels")
        groups = GROUPS[n]
    elif n == 22:
        file = ROOT / "studies/twenty-two-point-global/radii.json"
        a, b, c = [float(t) for t in json.loads(file.read_bytes())]
        need(0 < a < b < c, "ordered heptagons")
        # Build the remaining rays by reflection to preserve the axis even in the CSV.
        first = [1, complex(.9009688679024191, .4338837391175581),
                 complex(.6234898018587335, .7818314824680298),
                 complex(.2225209339563144, .9749279121818236)]
        half = first + [-v.conjugate() for v in first[:0:-1]]
        rays = half + [-v for v in half]
        need(all(abs(v-cmath.exp(1j*math.pi*j/7)) < 2e-15 for j,v in enumerate(rays)),
             "fourteenth roots of unity")
        z = [a*v for v in rays[::2]] + [(c if j%2 == 0 else b)*v for j,v in enumerate(rays)] + [0j]
        need(all(v.conjugate() in z for v in z), "heptagon reflection")
        need(all(min(abs(v*rays[2]-u) for u in z) < 2e-15 for v in z), "sevenfold rotation")
        groups = GROUPS[n]
    elif n == 19:
        file = ROOT / "studies/nineteen-point-global/radii.json"
        a, b, c = [float(t) for t in json.loads(file.read_bytes())]
        need(0 < a < b < c, "ordered hexagons")
        # Same ordering as in the proof, with opposite and reflected rays paired.
        u = math.sqrt(3)/2
        first = [1, complex(u,.5), complex(.5,u), 1j, complex(-.5,u), complex(-u,.5)]
        rays = first + [-v for v in first]
        z = [a*v for v in rays[::2]] + [(c if j%2 == 0 else b)*v for j,v in enumerate(rays)] + [0j]
        need(all(v.conjugate() in z and -v in z for v in z), "hexagon symmetry")
        groups = GROUPS[n]
    else:
        file = {15: "fifteen-point-global/root.json",
                16: "sixteen-point-global/roots.json",
                17: "seventeen-point-global/roots.json",
                18: "eighteen-point-global/roots.json",
                20: "twenty-point-global/roots.json",
                21: "twenty-one-point-global/roots.json"}.get(n, "validated-maxima/certificates.json")
        data = json.loads((ROOT / "studies" / file).read_bytes())
        rows = [r for r in data["rows"] if r["n"] == n and
                r["classification"] == "strict_local_maximum_mod_rotation"]
        if n == 20:
            # Both populations have a certified local maximum. The first row wins.
            need(len(rows) == 2 and rows[0] == data["rows"][0], "twenty-point branches")
        else:
            need(len(rows) == 1, ("root", n))
        xy = rows[0]["center_numerators"][:]
        xy.insert(1, 0)
        z = [complex(a, b) / 2**data["center_exponent"] for a, b in zip(xy[::2], xy[1::2])]
        groups = GROUPS[n]
        if n == 21:
            need(rows[0] == data["rows"][0], "winning phase")
            need(.000421 < z[20].real < .000422 and z[0].real > 1 and z[16].real < 0,
                 "axial positions")
            need([i for i, v in enumerate(z) if not v.imag] == [0, 16, 20], "three axial points")
            need(all(v.conjugate() in z for v in z), "reflection")
            need(all(.63 < abs(v) < .64 for v in z[13:20]), "middle group")
            need(all(1.16 < abs(v) < 1.2 for v in z[:13]), "outer group")
            need(len(set(map(abs, z))) == 12, "radial levels")
        elif n == 20:
            need(-.000866 < z[19].real < -.000865 and z[0].real > 1, "axial locations")
            need([i for i, v in enumerate(z) if not v.imag] == [0, 19], "two axial points")
            need(all(v.conjugate() in z for v in z), "reflection")
            need(all(.6 < abs(v) < .62 for v in z[13:19]), "middle group")
            need(all(1.14 < abs(v) < 1.2 for v in z[:13]), "outer group")
            need(len(set(map(abs, z))) == 11, "radial levels")
        elif n in (17, 18):
            centre, = (v for v in z if abs(v) < .25)
            need(-.006 < centre.real < -.005 and centre.imag == 0, "near-centre point")
            need(sum(.25 <= abs(v) < .8 for v in z) == n-12, "middle points")
            need(sum(v.imag == 0 for v in z) == n-14, "axial count")
            need(all(v.conjugate() in z for v in z), "reflection")
        else:
            need(sum(abs(v) < .8 for v in z) == groups[0], ("inner count", n))
        if n in (10, 12):
            need(sum(.8 < abs(v) < 1.10 for v in z) == groups[1], ("middle count", n))
    need(len(z) == n == sum(groups) and abs(sum(z)) < 1e-12, ("centering", n))
    need(abs(sum(abs(v)**2 for v in z)-n) < 1e-12, ("mass", n))
    product = math.prod(abs(v-w)**2 for k, v in enumerate(z) for w in z[:k])
    if n <= 5:
        ref = n**n
        value = f"= {ref}"
    elif n <= 9:
        a, b = n*(n-1)//2, (n-1)*(n-2)//2
        ref = n**a/(n-1)**b
        value = f"= {n}<sup>{a}</sup> / {n-1}<sup>{b}</sup>"
    else:
        p = {17: 25, 18: 27, 19: 30, 20: 33, 21: 35, 22: 38, 23: 41, 24: 44, 25: 47}.get(n, 2*n - 10)
        ref = float(VALUES[n])*10**p
        value = f"≈ {VALUES[n]} × 10<sup>{p}</sup>"
    need(abs(product/ref-1) < 5e-13, ("distance product", n, product, ref))
    # Labels, orientation and location of every plotted vertex are retained in the CSV.
    order = sorted(range(n), key=lambda k: abs(z[k]))
    tags = [None]*n
    palette = {1: ("outer",), 2: ("inner", "outer"), 3: ("inner", "middle", "outer"),
               4: ("centre", "inner", "middle", "outer")}
    if n in (23, 24):
        palette[3] = ("centre", "inner", "outer")
    for size, tag in zip(groups, palette[len(groups)]):
        for i in order[:size]:
            tags[i] = tag
        order = order[size:]
    return z, tags, value


def template25():
    """Illustration in proof order at alpha = beta = 0, independent of the CSV."""
    src = (ROOT/"studies/twenty-five-point/mesh.cpp").read_text(encoding="utf8")
    table = src.split("constexpr Mode modes[]={")[1].split("};")[0]
    modes = [tuple(map(int, re.findall(r"-?\d+", row))) for row in table.splitlines() if row.strip()]
    z, tags = [], []
    for g,(n,tag) in enumerate(((8,"middle"),(14,"outer"),(3,"inner"))):
        for j in range(n):
            w = cmath.exp(2j*math.pi*j/n)
            z.append(w*sum(h*w**((q-p,-q,p)[g] % n) for group,p,q,h in modes if group == g)/10**6)
            tags.append(tag)
    distance = {(i,j): abs(z[i]-z[j]) for i in range(25) for j in range(i)}
    need(min(abs(x-cut) for x in distance.values() for cut in (.804,1.044,1.409)) > 1e-5,
         "template drawing precision")
    turns = [e for e,x in distance.items() if x < .804]
    more = [e for e,x in distance.items() if .804 <= x < 1.044]
    old = [e for e,x in distance.items() if 1.044 <= x < 1.409]
    need((len(turns),len(more),len(old)) == (64,39,55) and (22,0) in turns, "template edges")
    xy = [(92*v.real,-92*v.imag) for v in z]
    svg = ['<svg class="template" viewBox="-126 -126 252 252" role="img" aria-labelledby="zero25">',
           '<title id="zero25">零相位模板，三档边长与 22 到 0 的方向 / '
           'Three edge cutoffs at zero phase and the direction from 22 to 0</title>']
    for label,edges in (("old25",old),("more25",more),("new25",turns)):
        path = " ".join(f"M{xy[i][0]:.4f} {xy[i][1]:.4f}L{xy[j][0]:.4f} {xy[j][1]:.4f}"
                        for i,j in edges)
        svg.append(f'<path class="{label}" d="{path}"/>')
    x,y = xy[22][0],xy[0][0]
    svg.append(f'<path d="M{x:.4f} 0H{y-6:.4f}m-5 -3l5 3 -5 3" fill="none" '
               'stroke="var(--rust)" stroke-width="2.3" stroke-linejoin="round"/>')
    for i,(a,b) in enumerate(xy):
        svg.append(f'<circle class="vertex {tags[i]}" cx="{a:.4f}" cy="{b:.4f}" r="5.2"/>')
        if i in (0,22):
            svg.append(f'<text x="{a:.4f}" y="-8" text-anchor="middle" font-size="10" '
                       f'font-weight="bold" fill="var(--ink)" stroke="var(--paper)" '
                       f'stroke-width="2" paint-order="stroke">{i}</text>')
    return "\n".join([*svg, '</svg>'])


def plot(n, z, tags):
    title = f"{n} 点 · {NAMES[n][0]} / {n} points · {NAMES[n][1]}"
    svg = [f'<svg viewBox="-126 -126 252 252" role="img" aria-labelledby="title{n}">',
           f'<title id="title{n}">{title}</title>',
           '<circle class="unit" r="92"/>',
           '<path class="axis" d="M-121 0H121 M0 -121V121"/>']
    def coordinate(value):
        # Different math libraries may round a near-zero SVG coordinate to either sign.
        label = f"{value:.4f}"
        return "0.0000" if label == "-0.0000" else label

    xy = [(coordinate(v.real * 92), coordinate(-v.imag * 92)) for v in z]
    if n == 25:
        for tag,lo,hi in BANDS25:
            svg.append(f'<circle class="band {tag}" r="{92*(lo+hi)/2000:.4f}" '
                       f'stroke-width="{92*(hi-lo)/1000:.4f}"/>')
        svg.append('<path class="mirror" d="M-124 0H124"/>')
    if n == 24:
        edges = [(i,j) for i in range(24) for j in range(i)
                 if j < 22 and abs(z[i]-z[j]) < .85]
        narrow = [(i,j) for i,j in edges if abs(z[i]-z[j]) < .668]
        need(len(edges) == 58 and len(narrow) == 46 and
             min(abs(abs(a-b)-cut) for a in z for b in z for cut in (.668,.85)) > .002,
             "short edges at the displayed orientation")
        for label,segments in (("short-edges",narrow),
                               ("removed-edges",[pair for pair in edges if pair not in narrow])):
            path = " ".join(f"M{xy[i][0]} {xy[i][1]}L{xy[j][0]} {xy[j][1]}" for i,j in segments)
            svg.append(f'<path class="{label}" d="{path}"/>')
    for tag in ("outer", "middle", "inner", "centre"):
        indices = sorted([k for k, t in enumerate(tags) if t == tag], key=lambda k: cmath.phase(z[k]))
        if len(indices) > 1 and tag != "centre":
            coords = " ".join(",".join(xy[k]) for k in indices)
            svg.append(f'<polyline class="{tag}" points="{coords} {",".join(xy[indices[0]])}"/>')
        for k in indices:
            x, y = xy[k]
            svg.append(f'<circle class="vertex {tag}" cx="{x}" cy="{y}" r="5.8"/>')
    if n in (17, 18, 20, 21):
        scale = {20: 300, 21: 600}.get(n, 50)
        origin = 84 if n == 21 else 112
        point = z[tags.index("inner")]
        svg.extend([
            f'<g class="inset" aria-label="原点附近放大 {scale} 倍 · Near the origin, {scale}×">',
            '<rect x="72" y="-124" width="52" height="43" rx="3" fill="none" stroke="#b9c7c2"/>',
            f'<text x="77" y="-111" font-size="10" fill="#48606b">×{scale}</text>',
            f'<path d="M76 -96H120 M{origin} -109V-85" stroke="#82958e" fill="none"/>',
            f'<circle cx="{origin+92*scale*point.real:.4f}" cy="-96" r="4" fill="var(--rust)"/>',
            '</g>'])
    return "\n".join([*svg, '</svg>'])


def card(n, data):
    z, tags, value = data
    cn, en = NAMES[n]
    label = " + ".join(map(str, GROUPS[n])) if n >= 10 else ("1 + " + str(n-1) if n >= 6 else "")
    if n in (6, 7):
        status = "依赖外部分类 · External classification"
    elif n in (8, 9):
        status = "证书重放 · Ji–Xu–Yu"
    elif n in (11, 13, 14, 15, 16):
        status = "预印本待复核 · Preprint"
    elif n in (17, 18, 19, 20, 21):
        status = "证明稿待复核 · Draft"
    else:
        status = "证明 · Proof"
    return f"""<article id="n{n}">
  <h3><span><i>n</i> = {n}</span><small>{label}</small></h3>
  {plot(n, z, tags)}
  <div class="name">{cn}<span lang="en">{en}</span></div>
  <div class="value"><i>M</i><sub>{n}</sub> {value}</div>
  <a href="{BLOB}{PROOFS[n]}">{status} ↗</a>
</article>"""


def section(start, stop, cn, en, data):
    content = "\n".join(card(n, data[n]) for n in range(start, stop+1))
    return f"""<section>
<h2><span>{start}–{stop}</span>{cn} <em lang="en">{en}</em></h2>
<div class="grid cols{stop-start+1}">{content}</div>
</section>"""

STYLE = """
*{box-sizing:border-box}
:root{--ink:#192f3a;--sea:#006f68;--rust:#bc472c;--ochre:#936211;--line:#d3dcd6;--muted:#48606b;--paper:#faf9f5}
body{margin:0;background:var(--paper);color:var(--ink);font:16px/1.55 system-ui,"Microsoft YaHei",sans-serif}
main,header,footer{max-width:1260px;margin:auto;padding:0 4%}
a{color:var(--sea);text-decoration:underline;text-underline-offset:.26em;text-decoration-thickness:1px}
a:hover,a:focus{color:var(--rust)}
header,footer,.links,h3{display:flex;align-items:center;justify-content:space-between;flex-wrap:wrap;gap:12px}
header,footer{font-size:14px;padding-block:22px}
.brand{font-weight:650;letter-spacing:.045em}
.links{gap:9px 22px}
.intro{border-block:1px solid var(--ink);display:grid;grid-template-columns:1.25fr 1fr;align-items:center;gap:4%;padding:38px 0}
h1,h2,h3,.value,.formula,.featured{font-family:Georgia,"Times New Roman","Songti SC","SimSun",serif}
h1{font-size:clamp(36px,4.2vw,62px);line-height:1.16;margin:14px 0 22px;letter-spacing:-.025em}
h1 em,h2 em{display:block;font-weight:400;font-size:.58em;letter-spacing:0;color:var(--muted);margin-top:6px}
.kicker{color:var(--sea);font-weight:650;letter-spacing:.14em;font-size:13px}
p{margin:6px 0}
p[lang=en],.name span{color:var(--muted);font-size:.92em}
.formula,.featured{font-size:clamp(20px,2vw,28px);line-height:1.6}
.formula{margin:0 0 17px}
sub,sup{font-size:.65em;line-height:0}
.featured{margin:12px 0 6px;color:var(--sea)}
.summary .links{justify-content:flex-start;font-size:14px;margin-top:14px}
figure{margin:0;text-align:center}
figcaption{font-size:14px}
svg{display:block;width:100%;max-width:254px;margin:4px auto 10px;overflow:visible}
figure svg{max-width:396px;margin-block:0 6px}
figcaption{display:flex;flex-wrap:wrap;gap:3px 16px;justify-content:center}
figcaption b{white-space:nowrap}
.axis,.unit{fill:none;stroke:#ccd6d2;stroke-width:.85}
.unit{stroke:#a6b7ae;stroke-dasharray:2 3}
polyline{fill:none;stroke:currentColor;stroke-width:1.4;opacity:.68}
.centre{color:var(--ink)}.inner{color:var(--rust)}.outer{color:var(--sea)}.middle{color:var(--ochre)}
.vertex{fill:currentColor;stroke:var(--paper);stroke-width:1.4}
.band{fill:none;stroke:currentColor;opacity:.14}
.mirror{stroke:var(--ink);stroke-width:1;stroke-dasharray:7 2 1 2}
#n25 input{accent-color:var(--sea);vertical-align:middle}
#n25 label{font-size:14px;cursor:pointer}
#mode25+label{margin-right:10px}
#n25 .template,.more25,.old25,.template-copy,.edgechoice{display:none}
#mode25:checked~svg:not(.template),#mode25:checked~.ranges,#mode25:checked~#bands25,
#mode25:checked~#bands25+label,#mode25:checked~.candidate-copy{display:none}
#n25 #mode25:checked~.template,#mode25:checked~.template-copy{display:block}
#n25 #mode25:checked~.edgechoice{display:grid;grid-template-columns:repeat(3,1fr);max-width:390px;margin:10px auto;gap:4px}
#n25 .edgechoice label{display:grid;grid-template-columns:auto auto;gap:3px;justify-content:center;align-items:center;border:1px solid var(--line);border-radius:5px;padding:6px 2px;font-size:13px}
#n25 .edgechoice label:has(:checked){color:var(--sea);border-color:currentColor;background:#08736a0b}
#n25 .edgechoice input{margin:0}
#n25 .edgechoice span{grid-column:1/-1;font-size:12px}
.edgechoice:has(#step25:checked,#old25:checked)~svg .more25,
.edgechoice:has(#old25:checked)~svg .old25{display:block}
.new25,.more25,.old25{stroke:#416371;stroke-width:.78;opacity:.64;fill:none}
.more25{stroke:var(--sea);stroke-dasharray:4 1.5;opacity:.66}
.old25{stroke:var(--rust);stroke-dasharray:2 2;opacity:.6}
.template-copy{font-size:13px;max-width:390px;margin:8px auto 0;color:var(--muted)}
.template-copy b{color:var(--rust)}
#n25 .count25{width:100%;margin:12px 0;font-size:clamp(13px,2vw,16px);font-variant-numeric:tabular-nums;border-collapse:collapse}
#n25 .count25 :is(th,td){padding:6px 2px;text-align:center;border-bottom:1px solid var(--line)}
#n25 .count25 tr:last-child td{color:var(--sea);font-weight:700}
#n25 .formula.edge25{font-size:clamp(17px,2vw,22px);margin:6px 0}
#bands25:not(:checked)~svg .band,#bands25:not(:checked)~.ranges{display:none}
#n25 figcaption,.ranges{display:grid;grid-template-columns:repeat(3,1fr);gap:2px;max-width:372px;margin:auto;text-align:center}
.ranges{margin-top:6px;font-size:clamp(10px,3.2vw,13px);font-variant-numeric:tabular-nums}
.ranges b{white-space:nowrap}
.candidate{font-size:15px;color:var(--rust);margin-bottom:4px}
.short-edges,.removed-edges,.edge-note,#compare24,#compare24+label{display:none}
.removed-edges{fill:none;stroke:var(--rust);stroke-width:1;stroke-dasharray:3 2}
.short-edges{fill:none;stroke:#52747d;stroke-width:1;opacity:.8}
#show24,#compare24{accent-color:var(--sea);vertical-align:middle}
#show24+label,#compare24+label{font-size:14px;cursor:pointer}
#show24:checked~#compare24,#show24:checked~#compare24+label{display:inline}
#show24:checked~#compare24:checked~svg .removed-edges{display:block}
#show24:checked~svg polyline{display:none}
#show24:checked~svg .short-edges,#show24:checked~.edge-note{display:block}
.proof24{margin-top:12px;border-block:1px solid var(--line);padding:10px 0;font-size:15px}
.proof24 summary{cursor:pointer;color:var(--sea);font-weight:600}
.proof24[open] p{margin:10px 0 4px}
.proof24 .formula{color:var(--rust);font-variant-numeric:tabular-nums}
.edge-note{font-size:13px;color:var(--muted);margin-top:10px}
.legend{display:flex;align-items:baseline;justify-content:space-between;flex-wrap:wrap;gap:8px 18px;font-size:14px;padding:18px 0}
.legend b,figcaption b{font-weight:600}
.legend span{display:flex;flex-wrap:wrap;gap:4px 20px}
h2{font-weight:600;font-size:26px;line-height:1.25;margin:24px 0 14px;display:flex;gap:12px;align-items:baseline;flex-wrap:wrap}
h2 span{color:var(--sea);font-size:21px;font-weight:400}
h2 em{font-size:19px;margin:0}
.grid{display:grid;border-top:1px solid var(--line);border-bottom:1px solid var(--line)}
.cols4{grid-template-columns:repeat(4,minmax(0,1fr))}
.cols3{grid-template-columns:repeat(3,minmax(0,1fr))}
article{container-type:inline-size;padding:14px clamp(10px,1.45vw,20px) 18px;text-align:center;border-right:1px solid var(--line)}
article:last-child{border-right:0}
h3{margin:0;font-size:23px;font-weight:400}
h3 small{color:var(--muted);font:14px system-ui}
.name{font-weight:600}
.name span{display:block;font-weight:400}
.value{font-size:17px;font-size:clamp(14px,7.4cqw,19px);margin:8px 0;font-variant-numeric:tabular-nums}
article a{font-size:13px}
.notes{padding:24px 0;font-size:15px}
footer{border-top:1px solid var(--ink);padding-block:24px 42px}
@media(max-width:960px){
.cols4{grid-template-columns:repeat(2,minmax(0,1fr))}
.cols4 article:nth-child(even){border-right:0}
.cols4 article:nth-child(-n+2){border-bottom:1px solid var(--line)}
.intro{gap:2%}
}
@media(max-width:780px){
.intro{grid-template-columns:1fr;padding:22px 0;gap:8px}
.summary{display:contents}
.summary p,.summary .formula,.summary .featured,.summary .links{margin:0}
.summary h1{margin:0 0 6px}
.intro figure{grid-row:4;margin-block:4px 12px}
.intro figcaption{font-size:13px;display:grid;grid-template-columns:auto auto;column-gap:16px;text-align:left}

.summary .links{margin-top:6px;gap:8px 14px}
figure svg{max-width:316px}
.cols3{grid-template-columns:1fr}
.cols3 article{border-right:0;border-bottom:1px solid var(--line)}
h2 em{flex-basis:100%}
h2{gap:5px 12px}
}
@media(max-width:550px){
#n25 figcaption{font-size:clamp(11px,3.3vw,13px)}
.cols4{grid-template-columns:1fr}
article{border:0;border-bottom:1px solid var(--line)}
article:last-child{border-bottom:0}
.links,.summary .links{font-size:13px;gap:8px 12px}
.formula,.featured{font-size:19px}
h1{font-size:34px}
}
@media print{
body{background:white;font-size:11pt}
header,footer,.legend{display:none}
.intro{grid-template-columns:1.25fr 1fr}
.cols4{grid-template-columns:repeat(4,minmax(0,1fr))}
.cols3{grid-template-columns:repeat(3,minmax(0,1fr))}
article,.intro,section{break-inside:avoid}
h2{break-after:avoid}
article{padding:6px}
.value,.name,article a{font-size:10pt}
svg{max-width:160px}
}
"""


def page(data):
    groups = [
        (2, 5, "单位圆上的点", "Points on the unit circle"),
        (6, 9, "中心点与正多边形", "A central point and a regular polygon"),
        (10, 13, "多重半径", "Multiple radii"),
        (14, 17, "反射对称", "Reflection symmetry"),
        (18, 21, "中心与近心点", "Points at or near the centre"),
    ]
    gallery = "\n".join(section(*g, data) for g in groups)
    points25, tags25, value25 = data[25]
    ranges = " ".join(f'<b class="{tag}">({lo/1000:.3f}, {hi/1000:.3f})</b>' for tag,lo,hi in BANDS25)
    points24, tags24, value24 = data[24]
    points23, tags23, value23 = data[23]
    z, tags, value = data[22]
    return f"""<!doctype html>
<html lang="zh-CN">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<link rel="icon" href="data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 32 32'%3E%3Ccircle cx='16' cy='16' r='14' fill='%23006f68'/%3E%3Ccircle cx='16' cy='16' r='8' fill='%23faf9f5'/%3E%3Ccircle cx='16' cy='16' r='4' fill='%23bc472c'/%3E%3C/svg%3E">
<title>Mordell 距离乘积 · Extremal configurations, n = 2–24 · Candidate for n = 25</title>
<style>{STYLE}</style>
</head>
<body>
<!-- Generated by scripts/build_gallery.py from formulas and stationary point boxes. -->
<header><div class="brand">蒋丰灿 · Fengcan Jiang</div>
<nav class="links"><a href="{BLOB}studies/configuration-bounds/PROOF_STATUS.md">证明状态 · Status</a>
<a href="{BLOB}docs/REPRODUCING.md">复核 · Reproduction</a>
<a href="{BASE}">GitHub ↗</a></nav></header>
<main id="results">
<section class="intro" id="n25">
<div class="summary">
<div class="kicker">极值构型图册　/　Extremal configurations</div>
<h1>Mordell 距离乘积<em lang="en">Mordell distance product</em></h1>
<div class="formula"><i>M</i><sub>n</sub> = max ∏<sub>i &lt; j</sub> |z<sub>i</sub> − z<sub>j</sub>|²　 ∑ |z<sub>i</sub>|² = n</div>
<p><strong>二十五点候选</strong>　图中的严格局部极大点有 14 种半径，唯一的镜轴穿过 3 个点。任意全局最大点都按 3 + 8 + 14 分组。全局最优性与唯一性仍待证明。</p>
<p lang="en"><strong>25-point candidate.</strong> This strict local maximum has 14 radii and three points on its sole mirror axis. Every global maximizer splits into groups of 3, 8 and 14. Global optimality and uniqueness remain open.</p>
<div class="featured">Δ(<i>Z</i><sub>∗</sub>) {value25}</div>
<div class="formula">1 ≤ <i>M</i><sub>25</sub> / Δ(<i>Z</i><sub>∗</sub>) &lt; 1.00866</div>
<details class="proof24"><summary>短边还剩哪些可能？ · Which changes remain possible?</summary>
<p>把三组点分别对齐到正多边形，得到随两个相对转角变化的模板。对任何不同的最优轨道，记到模板的距离为 <i>D</i>，在短于 1.044 的模板边上，记最大的向量变化范数为 <i>m</i>。</p>
<div class="formula edge25">0.160 &lt; <i>D</i> &lt; 0.449　 0.1025 &lt; <i>m</i> &lt; 0.309</div>
<p lang="en">Two relative angles determine the template. For any other maximizing orbit, <i>D</i> is the distance to its template and <i>m</i> is the largest change in an edge vector, measured over template edges shorter than 1.044.</p>
<p><strong>转角</strong>　至少一条短于 0.804 的模板边转过的角度超过 0.10 弧度（约 5.73°）。这个结论对边长变化没有额外要求。</p>
<p lang="en"><strong>Turning angle.</strong> Some template edge shorter than 0.804 must turn by more than 0.10 radians (about 5.73°), regardless of its length change.</p>
<p><strong>垂直分量</strong>　在同一边长范围内，至少一条边的向量变化沿模板边法向的分量绝对值超过模板边长的 11.4%。这条边与满足转角下界的边可以不同。</p>
<p lang="en"><strong>Perpendicular component.</strong> For some edge in the same length range, the change perpendicular to the template edge exceeds 11.4% of its template length in magnitude. A different edge may satisfy the turn bound.</p>
<p><strong>同一条边</strong>　至少一条短于 0.804 的模板边同时满足两项条件，转角绝对值超过 0.090 弧度，垂直变化超过模板边长的 10.3%。</p>
<p lang="en"><strong>On a single edge.</strong> At least one template edge shorter than 0.804 both turns by more than 0.090 radians and changes perpendicularly by more than 10.3% of its template length.</p>
<p><strong>条数</strong>　在短于 1.044 的边中，至少两条向量变化超过 0.0785，至少三条超过 0.0635。下表列出限制 <i>m</i> 后，变化超过 0.0865 的最少条数。</p>
<p lang="en"><strong>Counts.</strong> Among edges shorter than 1.044, at least two must change by more than 0.0785 and at least three by more than 0.0635. The table gives lower bounds on the count above 0.0865 for each cap on <i>m</i>.</p>
<table class="count25"><tbody>
<tr><th scope="row"><i>m</i> ≤</th><td>.130</td><td>.116</td><td>.110</td><td>.106</td><td>.103</td></tr>
<tr><th scope="row">至少<br>Min.</th><td>2</td><td>3</td><td>4</td><td>5</td><td>6</td></tr>
</tbody></table>
<p>转角最大与向量变化最大的边可能不同。图中箭头 22 → 0 标出已检验的方向，该边的向量变化沿中组第 0 号射线的投影小于 0.094。</p>
<p lang="en">The largest turn and the largest vector change may occur on different edges. The arrow marks the direction 22 → 0, where the change projected onto the first middle ray is below 0.094.</p>
<p>计算机辅助证明稿待独立复核。 · The computer-assisted bounds await independent review.</p></details>
<div class="links"><a href="{BLOB}{PROOFS[25]}">新界 · Bounds</a>
<a href="{BLOB}studies/twenty-five-point/direction_report.json">验证报告 · Report</a>
<a href="configurations.csv" download>坐标 · CSV</a>
<a href="#n24">二十四点 · n = 24 ↓</a></div>
</div>
<figure>
<div class="candidate"><b>25 点 · 25 points</b></div>
<input id="mode25" type="checkbox"><label for="mode25">模板 · Template</label>
<input id="bands25" type="checkbox" checked><label for="bands25">必要半径带 · Required radial bands</label>
<div class="candidate-copy">候选构型 · Candidate</div>
<div class="template-copy"><b>零相位模板 · Template at α = β = 0</b></div>
<div class="edgechoice" role="group" aria-label="模板边长上限 · Template edge cutoff">
<label><input type="radio" name="cut25" id="turn25" checked>&lt; 0.804<span>64 条 · edges</span></label>
<label><input type="radio" name="cut25" id="step25">&lt; 1.044<span>103 条 · edges</span></label>
<label><input type="radio" name="cut25" id="old25">&lt; 1.409<span>158 条 · edges</span></label>
</div>
{plot(25,points25,tags25)}
{template25()}
<figcaption><b class="inner">3 内 · Inner</b><b class="middle">8 中 · Middle</b><b class="outer">14 外 · Outer</b></figcaption>
<div class="ranges">{ranges}</div>
<div class="template-copy">实线标出转角检验的 64 条边。提高长度上限可叠加虚线。箭头沿用证明编号，边数随相位变化。<br>
<span lang="en">The 64 solid edges enter the turn test. Larger cutoffs add dashed edges. The arrow uses proof labels. Counts vary with phase.</span></div>
</figure>
</section>
<section class="intro" id="n24">
<div class="summary">
<div class="kicker"><i>n</i> = 24　/　全局唯一 · Unique maximizer</div>
<p><strong>二十四点</strong>　2 个近心点、8 个内点和 14 个外点组成十二对对径点。它们分布在八个半径上，两条镜轴互相垂直。</p>
<p lang="en"><strong>Twenty-four points.</strong> The 2 central, 8 inner and 14 outer points form twelve antipodal pairs on eight radii. The two mirror axes are perpendicular.</p>
<div class="featured"><i>M</i><sub>24</sub> {value24}</div>
<p>不预设对称性。全局最大构型在整体旋转和重排下唯一。计算机辅助证明稿待独立复核。</p>
<p lang="en">The global maximizer is unique up to rotation and relabeling, with no symmetry assumption. The computer-assisted proof awaits independent review.</p>
<details class="proof24"><summary>短边怎样排除另一构型？ · Why short edges matter</summary>
<p>若有另一条最优轨道，至少一条模板短边须转向超过 0.264 弧度。结合这条边的伸缩限制，傅里叶平方和与位移的加权和 <i>J</i> 会同时满足两个互相矛盾的界。</p>
<div class="formula"><i>J</i> &lt; 0.00703　 <i>J</i> &gt; 0.00710</div>
<p lang="en">A second maximizing orbit would have to turn a short template edge by more than 0.264 radians. The turn and the limit on stretching force the lower bound above. The Fourier estimate gives the incompatible upper bound for the same weighted sum of Fourier squares and squared displacement.</p>
</details>
<div class="links"><a href="{BLOB}{PROOFS[24]}">主文 · Main text</a>
<a href="{BLOB}studies/twenty-four-point/SEPARATION.md">唯一性证明 · Proof</a>
<a href="{BLOB}studies/twenty-four-point/separation_report.json">验证报告 · Report</a></div>
</div>
<figure>
<input id="show24" type="checkbox"><label for="show24">46 条短边 · 46 short edges</label>
<input id="compare24" type="checkbox"><label for="compare24">原范围 +12 · Previous +12</label>
{plot(24,points24,tags24)}
<div class="edge-note">实线标出极值构型中短于 0.668 的边，略去近心点之间的连线。打开对比可见原门槛 0.85 多出的 12 条虚线。<br>
<span lang="en">Solid lines mark edges shorter than 0.668, excluding the central pair. Compare with the earlier 0.85 cutoff to see 12 more edges as dashed lines.</span></div>
<figcaption><b class="centre">2 近心 · Central</b><b class="inner">8 内 · Inner</b><b class="outer">14 外 · Outer</b></figcaption></figure>
</section>
<section class="intro" id="n23">
<div class="summary">
<div class="kicker"><i>n</i> = 23　/　两条镜轴 · Two mirror axes</div>
<p><strong>二十三点</strong>　原点之外有十一对对径点，恰有两条互相垂直的镜轴。内侧八点分布在三个半径上，外侧十四点分布在四个半径上。两组都略微偏离正多边形。</p>
<p lang="en"><strong>Twenty-three points.</strong> Eleven antipodal pairs surround the origin. There are exactly two perpendicular reflection axes. The inner eight points occupy three radii and the outer fourteen occupy four. Both groups deviate slightly from regular polygons.</p>
<div class="featured"><i>M</i><sub>23</sub> {value23}</div>
<p>计算机辅助证明稿给出旋转和重排下的唯一性，待独立复核。</p>
<p lang="en">The computer-assisted proof of uniqueness up to rotation and permutation awaits independent review.</p>
<div class="links"><a href="{BLOB}{PROOFS[23]}">二十三点证明稿 · Proof draft</a>
<a href="{BLOB}studies/twenty-three-point/CERTIFICATES.md">证书 · Certificates</a>
<a href="{BLOB}studies/twenty-three-point/verification_report.json">验证报告 · Report</a></div>
</div>
<figure>{plot(23,points23,tags23)}
<figcaption><b class="centre">1 原点 · Origin</b><b class="inner">8 内 · Inner</b><b class="outer">14 外 · Outer</b></figcaption></figure>
</section>
<section class="intro" id="n22">
<div class="summary">
<div class="kicker"><i>n</i> = 22　/　七重旋转对称 · Sevenfold symmetry</div>
<p><strong>二十二点</strong>　原点周围有三个同心正七边形，恰有七条镜轴。内圈和外圈的顶点沿同一组射线排列，中圈转过 π/7。外侧十四个点等角排列，半径在 1.19485 与 1.15439 之间交替。</p>
<p lang="en"><strong>Twenty-two points.</strong> Three concentric regular heptagons surround the origin. The inner and outer heptagons align along seven reflection axes. The middle one is rotated by π/7. The outer fourteen points are equally spaced in angle and alternate between radii of about 1.19485 and 1.15439.</p>
<div class="featured"><i>M</i><sub>22</sub> {value}</div>
<p>计算机辅助证明稿给出旋转和重排下的唯一性，待独立复核。</p>
<p lang="en">The computer-assisted proof of uniqueness up to rotation and permutation awaits independent review.</p>
<div class="links"><a href="{BLOB}{PROOFS[22]}">二十二点证明稿 · Proof draft</a>
<a href="{BLOB}studies/twenty-two-point-global/CERTIFICATES.md">证书 · Certificates</a>
<a href="{BLOB}studies/twenty-two-point-global/verification_report.json">验证报告 · Report</a></div>
</div>
<figure>{plot(22,z,tags)}
<figcaption><b class="centre">1 原点 · Origin</b><b class="inner">7 内 · Inner</b><b class="middle">7 中 · Middle</b><b class="outer">7 外 · Outer</b></figcaption></figure>
</section>
<div class="legend" id="visualizer"><span>
<b class="centre">● 原点 · Origin</b><b class="inner">● 内 · Inner</b><b class="middle">● 中 · Middle</b><b class="outer">● 外 · Outer</b>
</span><span>虚线为单位圆 · Dashed unit circle</span>
<a href="configurations.csv" download>全部坐标 · Coordinates CSV</a></div>
{gallery}
<div class="notes">
<p>每幅图给出一个代表构型。颜色表示点组，同组点的半径可以不同。默认连线标示组内顺序。坐标经过舍入，精确值与证明条件见各图下方链接。</p>
<p lang="en">Each plot shows one representative. Colours group points, which may have different radii. The default lines show their order within each group. Coordinates are rounded. The links give the mathematical definitions and proof assumptions.</p>
<p>六、七点依赖外部分类。八、九点采用 Ji、Xu、Yu 的证书。十一、十三至二十四点的证明仍待独立复核。</p>
<p lang="en">The six- and seven-point arguments use an external classification. The eight- and nine-point certificates are due to Ji, Xu and Yu. The cases n = 11 and 13–24 await independent review.</p>
</div>
</main>
<footer><div class="links"><a href="{BLOB}docs/CONFIGURATIONS.md">构型来源 · Data</a>
<a href="https://doi.org/10.5281/zenodo.25393491">十六点 · n = 16 DOI ↗</a>
<a id="papers" href="{BLOB}papers/README.md">论文 · Papers</a>
<a id="lean" href="{BLOB}formalization/README.md">形式化 · Lean</a>
<a id="explorer" href="{BLOB}docs/RESEARCH_INDEX.md">研究索引 · Research</a></div>
<div>蒋丰灿 · Fengcan Jiang　/　AI 协作 · AI-assisted</div></footer>
</body></html>
"""


def check_rounded(rows, n, source, gap_lo, gap_hi, relative):
    coords = [tuple(map(Fraction, row.split(",")[-2:])) for row in rows if row.startswith(f"{n},")]
    need(len(coords) == n, ("CSV count", n))
    mass = sum(x*x + y*y for x, y in coords)
    product = math.prod((x-a)**2 + (y-b)**2
                        for j, (x, y) in enumerate(coords) for a, b in coords[:j])
    normalized = product * (n/mass)**(n*(n-1)//2)
    if n == 25:
        report = ROOT / "studies/twenty-five-point/verification_report.json"
        h = int(json.loads(report.read_bytes())["balls"][0]["delta_times_10^45_floor"])
        lo, hi = Fraction(h,10**45), Fraction(h+1,10**45)
    elif n == 24:
        report = ROOT / "studies/twenty-four-point/verification_report.json"
        h = int(json.loads(report.read_bytes())["peak"]["floor_product_times_10^30"])
        lo, hi = Fraction(h,10**30), Fraction(h+1,10**30)
    elif n == 23:
        report = ROOT / "studies/twenty-three-point/verification_report.json"
        h = int(json.loads(report.read_bytes())["peak"]["floor_delta_times_10^24"])
        lo, hi = Fraction(h,10**24), Fraction(h+1,10**24)
    else:
        report = ROOT / f"studies/{source}-point-global/verification_report.json"
        lo, hi = map(Fraction, json.loads(report.read_bytes())["product_interval"])
    need(Fraction(gap_lo) < lo-normalized <= hi-normalized < Fraction(gap_hi),
         ("normalized CSV product", n))
    need(1-normalized/hi < Fraction(relative), ("relative rounding loss", n))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--check", action="store_true", help="verify without writing")
    check = ap.parse_args().check
    data = {n: config(n) for n in range(2, 26)}
    for name in PROOFS.values():
        need((ROOT / name).is_file(), name)
    rows = ["n,index,group,x,y"]
    for n, (z, tags, _) in data.items():
        for j, (v, tag) in enumerate(zip(z, tags)):
            x, y = (0. if abs(t) < 1e-14 else t for t in (v.real, v.imag))
            rows.append(f"{n},{j},{tag},{x:.14f},{y:.14f}")
    check_rounded(rows, 17, "seventeen", ".03738911", ".03738912", "1.81e-27")
    check_rounded(rows, 18, "eighteen", "16.45265130", "16.45265131", "2.55e-27")
    check_rounded(rows, 19, "nineteen", "3529.26463874", "3529.26463875", "1.36e-27")
    check_rounded(rows, 20, "twenty", "2680416.78959344", "2680416.78959345", "2.26e-27")
    check_rounded(rows, 21, "twenty-one", "2285682137.42264332", "2285682137.42264333", "3.20e-27")
    check_rounded(rows, 22, "twenty-two", "846595897110.53964401", "846595897110.53964402", "1.74E-27")
    check_rounded(rows, 23, "twenty-three", "1067634188186018.46210600", "1067634188186018.46210601", "2.58E-27")
    check_rounded(rows, 24, "twenty-four", "1553867553387812388.87452430",
                  "1553867553387812388.87452431", "3.31e-27")
    check_rounded(rows, 25, "twenty-five", "2961728025203313692728.05706889",
                  "2961728025203313692728.05706890", "4.69e-27")
    files = {"index.html": page(data), "configurations.csv": "\n".join(rows) + "\n"}
    for name, content in files.items():
        path = ROOT / "docs" / name
        if check:
            need(path.read_text(encoding="utf8") == content, f"stale file: {name}")
        else:
            path.write_bytes(content.encode("utf8"))
    print(f"PASS {len(data)} configurations, {len(rows)-1} points")


if __name__ == "__main__":
    main()
