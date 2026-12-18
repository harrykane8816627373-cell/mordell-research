"""Rational checks for the geometric and analytic implications in README.md."""
from fractions import Fraction as F
from kernels import need, B, PARAM, jobs, S


def scalars():
    need(B == F("42.5982649590"), "baseline")
    need(PARAM == {"ex": ("-.005", "0", 1), "rad": (".0045", ".18", 1),
                   "angle": (".00072", ".12", 3), "mix": (".00063", ".14", 4)},
         "penalty targets")
    for key in PARAM:
        need(jobs(key) == [(0, 0, 0, -1, 1), (0, 1, 0, -1, 1), (1, 1, 0, -1, 1)],
             "all cosine and radial domains")
    need(F(13, 7) < F("1.37")**2 and F("1.37")**2 * 4 < 8, "outer support")
    y = F(".78")
    need(S == 2**42 and 1 + 75*23 < 2048 and F((4*S)//13, S) > F(".307"),
         "net and distance rounding")
    need(2*y**151 / (151*(1-y**2)) < F(1, S) and 10*10000+100+2048*5+1 < 300000,
         "log error and leaf margin")

    # Radius and circular mean bounds.
    h = F(".159")
    need(F(".0045")/F(".18") < h*h, "radial penalty")
    for r, width, lo, hi in [(F(".484"), h, F(".30"), F(".67")),
                             (F("1.142"), h+F(".030"), F(".93"), F("1.36"))]:
        need(lo < r-width and r+width < hi, "radius band")
    angle = F(".00072") / F(".12")
    need(angle == F(".006"), "angular penalty")
    for n, cost, m, diameter, lo, hi in [
        (4, F(".009"), F(".957"), F(".22"), F(".30"), F(".67")),
        (10, F(".002"), F(".969"), F(".12"), F(".93"), F("1.36"))
    ]:
        need(1 - 2*angle/(n*n*cost) > m*m, "circular mean")
        t = n * diameter / 2
        need(0 < t < 1 and n*(1-m) < t*t - t**4/12 < 1, "phase diameter")
        need((hi-lo)**2 + hi**2*diameter**2 < F(4, 13), "injective labels")

    # Joint control of radial, angular and mixed terms.
    w = F(".239")
    need(F(".008")*4**3*(F(1, 2) - (4*F(".22"))**2/24) > w, "inner coercivity")
    need(F(".002")*10**3*(F(1, 2) - (10*F(".12"))**2/24) == F(".88"),
         "outer coercivity")
    need(4*F(".006") == 2*F(".012") and 5*F(".012")**2 == 10*F(".000072"),
         "mixed square")
    loss = 8*F(".006") + 1 - F(".88")
    budget = F(".00063") / F(".14")
    sigma, a, b = F(".076"), F(".156"), F(".083")
    need(budget == F(".0045") and loss == F(".168"), "joint constants")
    need(angle/F(".88") < b*b and budget+loss*b*b < sigma*sigma < w*a*a,
         "joint norm bounds")
    ten, five = F("3.163"), F("2.237")
    need(ten**2 > 10 and five**2 > 5, "square roots")
    need(F(".12")*b+F(".06")*ten*a*a < F(".015")
         and F(".024")*five*a*a < F(".0014"), "averaged template")
    need(F(".484")*F(".67") < F("1.60")*w and F("1.36")*F("1.172") < F("1.60")
         and F("1.265")**2 > F("1.60"), "polar norms")
    need(F("1.265")*(sigma + F(".0014")) + F(".015") < F(".114"), "template norm")
    need(F("1.142")*F(".012") == F(".013704") and
         ten*(F(".030")*F(".012")+F("1.172")*F(".012")**2/2) < F(".0015"),
         "template linearization")
    for r, x, s, k, c, bound in [
        (F(".484"), a, sigma, 4, 2, F(".008")),
        (F("1.142"), b, sigma+ten*F(".030"), 10, ten, F(".002"))
    ]:
        need(s*x+r*x**3/6 < bound*(k*r-c*s-r*x*x/2), "angle of weighted mean")
    need(5*(F(".03")**2+F(".013704")**2) < F(".074")**2
         and F(".074")*(F(".002")+4*F(".010")) < F(".0032"), "template rotation")

    # Transverse fourth-order error, curve derivative and phase drop.
    R, x = F(".14"), F(".296")
    need(F(".114")+F(".0015")+F(".0032")+F(".015") < R, "curve proximity")
    p = F(".079")
    need(2*(p-p**3/3) > F(22, 7)/20 and F(".158")/(1+p*p) > F(".157"),
         "fundamental sector")
    need(1+p*p < F("1.01")**2 and F("1.01") < 2*F(".67")
         and 1+16*F(".158") < 4, "residual and derivative")
    need(2*R**2 < (F(".67")*x)**2, "relative perturbation")
    need(26*R**2*(F(".5")+F(".8")*x+2*x*x/(1-x)) < F(".55"), "cubic cancellation")
    eps = F("1e-34")
    need(4*eps*4/F(".45") < F("1e-31") and 4*eps*F("1e-31")/3 < F("1e-64"),
         "distance and value errors")
    need(F(".157")*F("1.8")*F("8e-5") > F("2e-5")
         and 2*F(".158")*F("2.1")*F("2e-6")+8*eps < F("1.4e-6"), "phase derivative")
    need(F("2e-5")*F(".6")**2 - 8*eps - F(".4")*F("1.4e-6") > F("6e-6"),
         "late phases")
    t = F("1e-28")
    need(t*(F("2e-5")*t-8*eps) > F("1e-64") and
         4*t+F("1e-31")+F("1e-50") < F("1e-27"), "early phases")

    # Cubic local comparison in squared distances, on y_0=0.
    mu, rho = F(".002"), F(".68")
    t = F(1, 8)
    need(2/(3*(1-t)) + t*(2+t)**4/(4*(1-t)**2) < 2, "cubic local remainder")
    need(F("7e-6") < min(rho/12, mu*rho**3/(6*14)), "endpoint radius")
    need((1+2*4)*F("1e-27") < F("7e-6"), "endpoint gauge")
    return {"tube_radius": str(R), "phase_upper": "1e-28", "endpoint_radius": "7e-6"}
