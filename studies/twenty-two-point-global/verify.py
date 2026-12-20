"""Replay the twenty-two-point proof with Python integers and the integer C++ cover."""

from pathlib import Path
import json, os, sys, tempfile, subprocess, hashlib
import concurrent.futures
from kernels import HERE, need, task, jobs, PARAM
import phase as ph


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

    result = {"geometry": scalars()}
    interval, far = ph.validate()
    need(far == 215, "phase cell counts")
    result.update(
        product_interval=interval,
        root_padding="2^-300",
        phase_cells=256,
        excluded_phase_cells=far,
        near_phase_cells=256 - far,
        quartic_matrix_dimensions=[990, 990],
    )
    print("Radial root, phase cells and both quartic bounds passed.", flush=True)
    result["trees"] = coverage()
    need(len(result["trees"]) == sum(len(jobs(name)) for name in PARAM), "all pair domains")
    result["total_nodes"] = sum(r["nodes"] for r in result["trees"])
    result["unresolved"] = 0
    print("All pair domains passed:", result["total_nodes"], "nodes.", flush=True)
    inputs = [
        HERE / x
        for x in [
            *[name + ".json" for name in PARAM],
            "radii.json",
            "references.json",
            "arcs.py",
            "kernels.py",
            "bounds.py",
            "phase.py",
            "cover.cpp",
            "verify.py",
            "audit.py",
        ]
    ]
    inputs.append(HERE.parent / "validated-maxima" / "dyadic.py")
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
    print("PASS. All finite checks in the twenty-two-point proof succeeded.", flush=True)


if __name__ == "__main__":
    main()
