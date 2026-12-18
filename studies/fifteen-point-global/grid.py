"""Small exact instances of the uniform grid bound. Exponential in the point count."""

import argparse
import json
from fractions import Fraction as F
from math import isqrt, comb
from pathlib import Path


def need(x, msg):
    if not x:
        raise ArithmeticError(msg)


def norm(x, y):
    return x*x + y*y


def enumerate_grid(n, m):
    need(n >= 2 and m >= 1, "positive parameters")
    N = comb(n, 2)
    h = F(3, 4*m)
    beta = h*F(isqrt((n-1)*10**12)+1, 10**6)
    need(beta**2 > (n-1)*h*h and beta < 1, "relative distance bound")
    error = 2*N*h*h/(1-beta)
    # exp(error) <= (1-error/k)^(-k) for any integer k > error.
    k = 8 + int(error)
    inflate = (1-error/k)**(-k)
    # Each coordinate in a nearest integer cell is at most 1/2 from its center
    # in grid units. Rotate a largest point to the positive real axis first.
    radius2 = F(2*(n-1)*m*m, n)
    top = isqrt(int(radius2))+1
    grid = []
    for x in range(-top, top+1):
        for y in range(-top, top+1):
            if norm(max(0, 2*abs(x)-1), max(0, 2*abs(y)-1)) <= 4*radius2:
                grid.append((x,y))

    def visit(points, start, sx, sy, q, prod):
        nonlocal best, witness, count
        r = n-len(points)
        if r == 0:
            if 4*max(abs(sx), abs(sy))**2 > n*n:
                return
            count += 1
            if prod*n**N*best.denominator > best.numerator*q**N:
                best = F(prod*n**N, q**N)
                witness = points[:]
            return
        for j in range(start, len(grid)):
            x, y = grid[j]
            if r == 1 and 2*max(abs(sx+x), abs(sy+y)) > n:
                continue
            v = prod
            for a, b in points:
                if (n-1)*norm(abs(a-x)+1, abs(b-y)+1) < 4*m*m:
                    break
                v *= norm(a-x, b-y)
            else:
                if v:
                    visit(points+[(x,y)], j+1, sx+x, sy+y, q+norm(x,y), v)

    count = 0
    best, witness = F(0), None
    for x in range(m, top+1):
        visit([(x,0)], 0, x, 0, x*x, 1)
    need(best > 0, "nonempty grid")
    upper = best*inflate
    if n == 3:
        need(best <= 27 <= upper, "equilateral value from AM-GM")
    if n == 4:
        need(best >= 256, "unit square lower bound")
    return dict(n=n, grid_denominator=m, leaves=count, witness=witness,
                lower=str(best), error_exponent_upper=str(error),
                upper=str(upper), upper_rounded_up_millionths=-((-upper*10**6)//1))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case", nargs=2, type=int, metavar=("N", "M"))
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    cases = [args.case] if args.case else [(3,4), (3,8), (3,16), (4,4), (4,8)]
    report = []
    for n,m in cases:
        row = enumerate_grid(n,m)
        print(n,m,row["leaves"],row["lower"],row["upper_rounded_up_millionths"], flush=True)
        report.append(row)
    if args.record and not args.case:
        Path(__file__).with_name("grid_report.json").write_bytes((json.dumps(report,indent=2)+"\n").encode())
