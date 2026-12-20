"""Optional plots of certified coordinates. Rounded display only, never a proof input."""
from cmath import exp, phase
import json
from math import acos, pi
from pathlib import Path

HERE = Path(__file__).resolve().parent
report = json.loads((HERE / "verification_report.json").read_bytes())
free = json.loads((HERE.parent / "validated-maxima-nov8/certificates.json").read_bytes())
ink, teal, blue, orange, violet = "#172d44", "#007b77", "#3967b7", "#ce541d", "#7c459d"


def symmetric(k):
    n = 3*k+1
    if k == 3:
        return [[0], [float(report["values"]["10"]["outer_radius"][0])*exp(2j*pi*i/9)
                      for i in range(9)]]
    data = report["values"][str(n)] if k <= 8 else report["collinear"][str(k)]
    if "cos_alpha" in data:
        a = acos(float(data["cos_alpha"][0]))
        angles = [0, a, -a]
    else:
        angles = [0, pi, 0]
    return [[0]] + [[float(r[0])*exp(1j*(a+2*pi*i)/k) for i in range(k)]
                    for r, a in zip(data["radii"], angles)]


def mirror(n):
    row, = [r for r in free["rows"] if r["n"] == n]
    data = report["free_orbits"][str(n)]
    raw = row["center_numerators"].copy()
    raw.insert(1, 0)
    z = [complex(x, y)/2**256 for x, y in zip(raw[::2], raw[1::2])]
    axis = phase(z[data["fixed_indices"][0]])
    cuts = data["cuts_in_tenths"]
    return [[w*exp(-1j*axis) for w in z if a < 10*abs(w) < b] for a, b in zip(cuts, cuts[1:])]


def draw(name, panels, width, height, scale, size):
    W = len(panels)*width
    svg = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{height}" '
           f'viewBox="0 0 {W} {height}" font-family="Arial,sans-serif" text-anchor="middle">',
           f'<rect width="{W}" height="{height}" fill="#f8fafc"/>']
    cy = height/2
    for col, (title, groups, caption, is_free) in enumerate(panels):
        cx = width*(col+0.5)
        svg.append(f'<g transform="translate({cx:g} {cy:g})">')
        svg.append(f'<text y="{30-cy:g}" font-size="20" font-weight="bold" fill="{ink}">{title}</text>')
        svg.append(f'<text y="{cy-16:g}" font-size="16" fill="#3b526a">{caption}</text>')
        if col:
            svg.append(f'<path d="M{-width/2:g} {16-cy:g}v{height-32}" stroke="#d5dee7"/>')
        if is_free:
            svg.append(f'<path d="M{-1.4*scale:g} 0H{1.4*scale:g}" stroke="#63788e" stroke-dasharray="5 4"/>')
        else:
            for r in sorted({round(abs(g[0]), 5) for g in groups[1:]}):
                svg.append(f'<circle r="{scale*r:.2f}" stroke="#bdccda" fill="none"/>')
        colors = [teal, blue, orange, violet] if is_free else [ink, teal, blue, orange]
        for group, color in zip(groups, colors):
            svg.append(f'<g fill="{color}" stroke="#ffffff" stroke-width="1.2">')
            for z in group:
                svg.append(f'<circle cx="{scale*z.real:.2f}" cy="{-scale*z.imag:.2f}" r="{size}"/>')
            svg.append('</g>')
        svg.append('</g>')
    (HERE/name).write_bytes(("\n".join(svg)+"\n</svg>\n").encode("utf-8"))


if __name__ == "__main__":
    draw("sequence.svg", [(f"k = {k}", symmetric(k), f"n = {3*k+1}", False)
                          for k in range(3, 9)], 200, 268, 68, 5.6)
    panels = []
    for n in (25, 46):
        k = (n-1)//3
        panels.append((f"n = {n}   /   {k}-fold", symmetric(k), f"1 + {k} + {k} + {k}", False))
        panels.append((f"n = {n}   /   1 mirror", mirror(n),
                       " + ".join(map(str, report["free_orbits"][str(n)]["band_counts"])), True))
    draw("comparison.svg", panels, 300, 356, 101, 6.2)
