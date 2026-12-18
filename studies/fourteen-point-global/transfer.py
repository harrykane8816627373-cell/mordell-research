"""Recheck the local cubic certificate on both existing stationary-point datasets."""

from fractions import Fraction as F
from pathlib import Path
from math import isqrt
import sys, json

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "validated-maxima"))
from verify_all import verify_row, need


def floor_scaled(x, scale):
    return (x * scale) // 1


def local_test(r, raw):
    n = r["n"]
    v = verify_row(r, raw)
    c = r["center_numerators"][:]
    c.insert(1, 0)
    scale = 2**raw["center_exponent"]
    pad = F(1, 2**raw["radius_exponent"])
    z = [(F(x, scale), F(y, scale)) for x, y in zip(c[::2], c[1::2])]
    def sq(x, y):
        return x*x + y*y

    d2 = min(sq(max(0, abs(x-a)-2*pad), max(0, abs(y-b)-2*pad))
             for i, (x, y) in enumerate(z) for a, b in z[:i])
    rho = F(isqrt(floor_scaled(d2, 10**12)), 10**6)
    need(0 < rho*rho <= d2, "edge lower bound")
    cutoff = F(4, 5)**2
    m = sum(sq(abs(x)+pad, abs(y)+pad) < cutoff for x, y in z)
    need(m + sum(sq(max(0, abs(x)-pad), max(0, abs(y)-pad)) > cutoff
                 for x, y in z) == n, "count across the 0.8 circle")
    result = dict(n=n, inside=m, outside=n-m, min_distance_lower=str(rho))
    if r["classification"] == "unstable_stationary_orbit":
        need(F(v["positive_quadratic_form_lower"]) > 0, "positive direction")
        return dict(result, unstable=True)

    W2 = F(sum(t*t for row in r["whitener_numerators"] for t in row),
           2**(2*raw["matrix_exponent"]))
    mu = F(floor_scaled(F(v["whitened_negative_hessian_lower"])/W2, 10**12), 10**12)
    delta = min(rho/12, mu*rho**3/(6*n))
    k = 0
    need(delta > 0, "positive cubic radius")
    while F(1, 2**k) >= delta:
        k += 1
    need(6*n*F(1, 2**k) < mu*rho**3 and 12*F(1, 2**k) < rho, "strict radius")
    return dict(result, mu_lower=str(mu), cubic_radius="2^-"+str(k))


def main():
    t = F(1, 8)
    need(2/(3*(1-t))+t*(2+t)**4/(4*(1-t)**2) < 2, "P3 error")
    result = []
    for folder in ["validated-maxima", "validated-maxima-nov8"]:
        raw = json.loads((HERE.parent / folder / "certificates.json").read_bytes())
        for r in raw["rows"]:
            test = local_test(r, raw)
            print(test, flush=True)
            result.append(test)
    result.sort(key=lambda obj: obj["n"])
    need([r["n"] for r in result] == [10,11,12,13,14,15,17,18,19,25,35,42,46],
         "all existing input rows")
    if sys.argv[1:] == ["--record"]:
        (HERE / "transfer_report.json").write_bytes((json.dumps(result, indent=2)+"\n").encode())


if __name__ == "__main__":
    main()
