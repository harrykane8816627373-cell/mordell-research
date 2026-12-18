"""A rational witness for removing the radial Ward term with other data fixed."""

import json
from fractions import Fraction as F
from kernels import HERE, PARAM, build, need


def check():
    r = F(".484")
    d = 2*r*r
    need(d > F(4, 13), "admissible right angle")
    t = (1-d)/(1+d)
    need(0 < t < 1, "negative logarithm")
    hi = -2*sum(t**k/k for k in range(1, 51, 2))
    lo = hi - 2*t**51/(51*(1-t*t))
    result = {}
    for name in PARAM:
        data = json.loads((HERE / (name + ".json")).read_bytes(), parse_float=F)
        left, right = data["dom"][0]
        u = (r-left)/(right-left)
        need(0 < u < 1, "inner radius")
        poly = build(name, 0, 0, 0, -1, 1)[0]
        h = sum(a*u**(i+j)*F(1, 2)**k for (i, j, k), a in poly.items())/d
        m = int(data["deg"]) + 2
        coef = data["x"][-2*m-1:-m-1]
        x = 2*u-1
        V = [1, x, 2*x*x-1, 4*x**3-3*x, 8*x**4-8*x*x+1]
        ward = (1-r*r)*sum(a*b for a, b in zip(coef, V))
        need(h-hi > 0 and h-ward-lo < -F(".006"), "Ward ablation " + name)
        result[name] = dict(full_margin_lower_millionths=(h-hi)*10**6//1,
                            removed_deficit_lower_millionths=(lo+ward-h)*10**6//1)
    return result


if __name__ == "__main__":
    print(json.dumps(check(), indent=2))
