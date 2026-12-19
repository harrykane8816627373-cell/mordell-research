"""Replay the twenty-point proof with Python integers and the integer C++ cover."""

from pathlib import Path
from fractions import Fraction as F
import json, os, sys, tempfile, subprocess, hashlib
import concurrent.futures
from kernels import B, HERE, need, task, jobs, PARAM
import phase as ph

import verify_all as local  # phase imports the sibling validated-maxima directory


def root_check(paths):
    raw = json.loads((HERE / "roots.json").read_bytes())
    r, rival, other = raw["rows"]
    need(r["n"] == rival["n"] == other["n"] == 20, "point count")
    need(
        raw["center_exponent"] == 256
        and raw["radius_exponent"] == 80
        and raw["matrix_exponent"] == 192
        and ph.S == 2**384,
        "root box",
    )
    need(
        r["classification"] == other["classification"] == "strict_local_maximum_mod_rotation",
        "maxima",
    )
    local.verify_row(r, raw)
    v, old, alt = [local.verify_row(row, dict(raw, radius_exponent=240)) for row in raw["rows"]]
    lo, hi = map(F, v["delta_interval"])
    L = "1186728754179649718613388273950662.873159345467702040752740817363312"
    U = "1186728754179649718613388273950662.873159345467702040752740817363313"
    old_lo, old_hi = map(F, old["delta_interval"])
    need(F(old["positive_quadratic_form_lower"]) > 0, "unstable rival branch")
    need(1 - old_hi / lo > F("4.71131e-11") and hi / old_lo - 1 < F("4.71132e-11"), "rival log gap")
    alt_lo, alt_hi = map(F, alt["delta_interval"])
    need(
        1 - alt_hi / lo > F("4.1914e-5") and hi / alt_lo - 1 < F("4.1917e-5"),
        "other population gap",
    )
    need(F(L) < lo <= hi < F(U), "product bounds")
    term = total = F(1)
    for k in range(1, 161):
        term = term * B / k
        total += term
    need(total + term * B / 161 / (1 - B / 162) < lo, "strict baseline")

    def coord(n):
        return ph.I.dyadic(n, 256) + ph.I(-(ph.S >> 240), ph.S >> 240)

    for j, row in enumerate(raw["rows"]):
        k = 7 if j == 2 else 6
        m = 19 - k
        a = list(row["center_numerators"])
        a.insert(1, 0)
        centers = list(zip(a[::2], a[1::2]))
        boxes = [ph.C(coord(x), coord(y)) for x, y in centers]
        for i, z in enumerate(boxes):
            need(
                z.norm().lo * 25 > 16 * ph.S if i < m else z.norm().hi * 25 < 16 * ph.S,
                "radial group",
            )
        if j == 1:
            continue
        curve = ph.world(paths[k][0], ph.zero, k)[2]
        order = boxes[m:19] + boxes[:m] + boxes[19:]
        need(sum((a - b).size() for a, b in zip(curve, order)) * 10**60 < ph.S, "curve at zero")
        need(
            max(z.norm().hi for z in boxes) < 4 * ph.S
            and min((boxes[i] - boxes[l]).norm().lo for i, l in ph.edge) > ph.S // 4,
            "endpoint geometry",
        )
        if j == 2:
            continue
        mirror = [0, *range(12, 0, -1), *range(18, 12, -1), 19]
        for i, (x, y) in enumerate(centers):
            need(centers[mirror[i]] == (x, -y) and mirror[mirror[i]] == i, "center reflection")
            if i not in (0, 19):
                need(abs(y) > 2**16, "off axis")
        need(
            boxes[0].a.lo > ph.S
            and -866 * ph.S < 10**6 * boxes[19].a.lo <= 10**6 * boxes[19].a.hi < -865 * ph.S,
            "axial orientation",
        )
        levels = [
            [19],
            [15, 16],
            [14, 17],
            [13, 18],
            [0],
            [2, 11],
            [4, 9],
            [6, 7],
            [5, 8],
            [3, 10],
            [1, 12],
        ]
        for first, second in zip(levels, levels[1:]):
            need(
                max(boxes[i].norm().hi for i in first) < min(boxes[l].norm().lo for l in second),
                "radial levels",
            )
    return [L, U]


def coverage():
    # Generate inputs afresh. The solver does not read a saved tree or report.
    with tempfile.TemporaryDirectory() as td:
        binary = Path(td) / ("cover.exe" if os.name == "nt" else "cover")
        compiler = os.environ.get("CXX", "g++")
        subprocess.run(
            [compiler, "-std=c++20", "-O3", str(HERE / "cover.cpp"), "-o", str(binary)], check=True
        )

        def run(item):
            name, j, data = item
            res = subprocess.run([str(binary)], input=data, capture_output=True, text=True)
            need(res.returncode == 0 and res.stdout.startswith("PASS "), name + str(j) + res.stderr)
            n, out, ok, h = map(int, res.stdout.split()[1:])
            need(n == 2 * (out + ok) - 1 and h <= 75, "full binary tree")
            return dict(kernel=name, domain=j, nodes=n, excluded=out, accepted=ok, depth=h)

        inputs = [(n, j, task(n, e)) for n in PARAM for j, e in enumerate(jobs(n))]
        with concurrent.futures.ThreadPoolExecutor(max_workers=6) as pool:
            return list(pool.map(run, inputs))


def main():
    from bounds import scalars

    paths = {k: ph.read_curve(k) for k in (6, 7)}
    result = {"product_interval": root_check(paths), "bootstrap": scalars()}
    print("Root boxes, gaps, reflection, and scalar bounds passed.", flush=True)
    result["trees"] = coverage()
    need(len(result["trees"]) == 236, "all pair domains")
    result["total_nodes"] = sum(r["nodes"] for r in result["trees"])
    print("All pair domains passed:", result["total_nodes"], "nodes.", flush=True)
    for k, (q, t) in paths.items():
        result[f"curve{k}"] = dict(
            residual_power_upper=ph.series(q, t, k), template_millionths_upper=ph.scan(q, k)
        )
    result.update(
        root_halfwidth="2^-240",
        torque_intervals_per_path=1000,
        phase_intervals_per_path=192,
        curve_degree=100,
        quartic_matrix_dimension=820,
        force_error_upper="1e-53",
        rival_log_gap=["4.71131e-11", "4.71132e-11"],
        other_population_log_gap=["4.1914e-5", "4.1917e-5"],
        unresolved=0,
    )
    inputs = [
        HERE / x
        for x in [
            *[name + ".json" for name in PARAM],
            "roots.json",
            "arcs.py",
            "path6.json",
            "path7.json",
            "kernels.py",
            "bounds.py",
            "cover.cpp",
            "phase.py",
            "verify.py",
            "audit.py",
        ]
    ]
    inputs.extend(HERE.parent / "validated-maxima" / x for x in ["dyadic.py", "verify_all.py"])
    result["sha256_lf"] = {
        f.relative_to(HERE.parent)
        .as_posix(): hashlib.sha256(f.read_bytes().replace(b"\r\n", b"\n"))
        .hexdigest()
        for f in inputs
    }
    if sys.argv[1:] == ["--record"]:
        (HERE / "verification_report.json").write_bytes(
            (json.dumps(result, indent=2) + "\n").encode()
        )
    print("PASS. All finite checks in the twenty-point proof succeeded.", flush=True)


if __name__ == "__main__":
    main()
