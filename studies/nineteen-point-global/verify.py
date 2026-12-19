"""Replay the nineteen-point proof with Python integers and the integer C++ cover."""

from pathlib import Path
import json, os, sys, tempfile, subprocess, hashlib
import concurrent.futures
from kernels import B, HERE, need, task, jobs, PARAM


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
    import phase
    from bounds import scalars

    result = {"bootstrap": scalars(), "baseline": str(B)}
    trees = coverage()
    need(len(trees) == 26, "full cover")
    result["trees"] = trees
    result["total_nodes"] = sum(t["nodes"] for t in trees)
    print("All pair domains passed:", result["total_nodes"], "nodes.", flush=True)
    interval, far = phase.validate()
    need(far == 208, "phase split")
    result.update(
        product_interval=interval,
        radial_halfwidth="2^-300",
        unresolved=0,
        phase_cells=256,
        far_cells=far,
        near_cells=256 - far,
        projected_error_upper="1e-8",
        quartic_matrix_dimension=741,
        quartic_multipliers=[18, 70],
    )
    inputs = [
        HERE / n
        for n in [
            "verify.py",
            "kernels.py",
            "cover.cpp",
            "bounds.py",
            "phase.py",
            "audit.py",
            "references.json",
            "radii.json",
            *[k + ".json" for k in PARAM],
        ]
    ]
    inputs.append(HERE.parent / "validated-maxima" / "dyadic.py")
    result["sha256_lf"] = {
        p.relative_to(HERE.parent)
        .as_posix(): hashlib.sha256(p.read_bytes().replace(b"\r\n", b"\n"))
        .hexdigest()
        for p in inputs
    }
    if sys.argv[1:] == ["--record"]:
        (HERE / "verification_report.json").write_bytes(
            (json.dumps(result, indent=2) + "\n").encode()
        )
    print("PASS. All finite checks in the nineteen-point proof succeeded.")


if __name__ == "__main__":
    main()
