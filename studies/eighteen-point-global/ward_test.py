"""Check what fails if one drops a correction while keeping all other coefficients fixed."""

import json
from fractions import Fraction as F
from kernels import HERE, PARAM, build, need


def angle_witness():
    # Same outer radius 1.1875, step one, deviation 0.1 radian.
    from arcs import trig
    import phase as ph
    delta = F(1, 10)
    u = (F("1.1875") - F("1.039")) / (F("1.336") - F("1.039"))
    p, d, _, linear, quadratic = build("cycle", 1, 1, 1, 1, 0)
    c = (ph.omega * trig(delta)).a

    def evaluate(poly):
        coefficients = [F(0)] * (1 + max(k for i,j,k in poly))
        for (i,j,k), v in poly.items():
            coefficients[k] += v * u**(i+j)
        z = ph.zero
        for a in reversed(coefficients):
            z = z * c + ph.num(a.numerator) / a.denominator
        return z

    D = evaluate(d)
    need(D.lo * 4 > ph.S, "outer witness separation")
    t = (D - 1) / (D + 1)
    need(3*t.magnitude() < ph.S, "log series argument")
    y = ph.zero
    for j in range(99, 0, -2):
        y = y*t*t + ph.one / j
    error = 3*ph.S // 3**101 + 1
    log = 2*t*y + ph.I(-error, error)
    removed = (evaluate(p)+evaluate(quadratic)/100)/D - log
    full = removed + evaluate(linear)/D/10
    need(full.lo > 0 and 20*removed.hi < -ph.S, "step angle ablation")
    return dict(full_margin_lower_millionths=full.lo*10**6//ph.S,
                removed_deficit_floor_millionths=-removed.hi*10**6//ph.S)


def check():
    result = {}
    for name in PARAM:
        if name == "cycle":
            continue
        label = int(name in ("offset","radial","sixcore","inner","outer","radius"))
        r = F("1.375" if label else ".644")
        d = (4 if name == "outer" else 2)*r*r
        need(d > F(1,4), "admissible pair")
        t = (d-1)/(d+1)
        need(abs(t) < 1, "logarithm")
        log = 2*sum(t**k/k for k in range(1,101,2))
        err = 2*abs(t)**101/(101*(1-t*t))
        lo, hi = log-err, log+err
        data = json.loads((HERE / (name + ".json")).read_bytes(), parse_float=F)
        left, right = data["dom"][label]
        u = (r-left)/(right-left)
        need(0 < u < 1, "interior radius")
        poly = build(name, label, label, -1 if name == "outer" else 0, -1, 1)[0]
        h = sum(a*u**(i+j)*(F(-1) if name == "outer" else F(1, 2))**k for (i, j, k), a in poly.items())/d
        m = int(data.get("H", int(data["deg"])+1)) + 1
        nd = len(data["dom"])
        start = -(nd*m + nd - 1) + label*m
        coef = data["x"][start:start+m]
        x = 2*u-1
        V = [1, x]
        while len(V) < m:
            V.append(2*x*V[-1]-V[-2])
        ward = (1-r*r)*sum(a*b for a, b in zip(coef, V))
        need(h-hi > 0 and lo+ward-h > F("0"), "Ward ablation " + name)
        result[name] = dict(full_margin_lower_millionths=(h-hi)*10**6//1,
                            removed_deficit_floor_millionths=(lo+ward-h)*10**6//1)
    return result


if __name__ == "__main__":
    print(json.dumps(check(), indent=2))
