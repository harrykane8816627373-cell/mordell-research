"""Rational implications in the eighteen-point argument."""
from fractions import Fraction as F
from kernels import B, S, PARAM, PI_LO, need, jobs
from arcs import segments


def scalars():
    def atan(x):
        return sum((-1)**k*x**(2*k+1)/(2*k+1) for k in range(20))
    a,b = F(1,5),F(1,239)
    need(PI_LO < 16*atan(a)-4*(atan(b)+b**41/41)
         and 16*(atan(a)+a**41/41)-4*atan(b) < F(22,7), "Machin bounds")
    need(B == F("64.035234577510") and F(17,9) < F("1.38")**2 < 2, "support")
    expected = {
        "count": ("-.003","0",1,-1,"0 .8 .8 1.38"),
        "sixhole": ("-.01","0",1,6,".242 .8 .8 1.38"),
        "sixcore": ("-.001","0",1,5,".242 .8 .8 1.38 0 .242"),
        "hole": ("-.005","0",1,7,".242 .8 .8 1.38"),
        "offset": ("-.003","0",1,6,".242 .8 .8 1.38 .14 .242"),
        "radial": (".00955",".41",3,6,".345 .8 .8 1.38 0 .14"),
        "inner": (".01025",".002",6,6,".48 .8 1 1.38 0 .14"),
        "outer": (".01135",".46",1,6,".48 .8 1 1.38 0 .14"),
        "radius": (".0079",".49",8,6,".48 .8 1 1.38 0 .14"),
        "cycle": (".0045",".25",9,6,".515 .773 1.039 1.336 0 .13"),
    }
    need(set(expected) == set(PARAM), "kernel list")
    for name, (eta, lam, kind, pop, bands) in expected.items():
        x = PARAM[name]
        need(x[:4] == (eta,lam,kind,pop) and
             [F(v) for pair in x[-1] for v in pair] == list(map(F,bands.split())), "kernel data")
        pairs = [(0,1)] + ([(0,2),(1,2)] if len(x[-1]) == 3 else [])
        if name != "cycle":
            pairs += [(0,0)] + ([] if name == "outer" else [(1,1)])
        want = [(a,b,0,-1,1) for a,b in pairs]
        if name == "outer":
            want += [(1,1,-1,j,0) for j in range(1,40,2)]
            need(40*F(2,25) > F(22,7), "variance domain")
        if name == "cycle":
            for a,k,length in [(0,6,F(".34")),(1,11,F(".225"))]:
                h, centres = segments(a)
                need(4*h == length and centres == (-3,-1,1,3), "fixed steps")
                want += [(a,a,j,t,0) for j in range(1,1+k//2) for t in centres]
        need(sorted(want) == sorted(jobs(name)), "pair domains")
    need(S == 2**42 and 4+75*23 < 2048, "net rounding")
    y = F(".78")
    low = F(4*S//17,S)
    need(F(7,9) < y and (1-low)/(1+low) < y and 2*y**151/(151*(1-y**2)) < F(1,S)
         and 1/(2*low) < 3 and 10*10000+100+2048*6+1 < 300000, "log error")
    need(2*F(".242") < F(".485") and F(".485")**2 < F(4,17)
         and F(".485")-F(".14")==F(".345"), "centre")
    for eta, lam, width, rlo, rhi, slo, shi in [
        (".00955",".41",".153",".48",".8","1","1.38"),
        (".0079",".49",".127",".515",".773","1.039","1.336")
    ]:
        w = F(width)
        need(F(eta)/F(lam) < w*w and F(rlo) < F(".644")-w and F(".644")+w < F(rhi)
             and F(slo)<F("1.1875")-w-F(".019") and F("1.1875")+w+F(".019")<F(shi), "bands")
    m = F(".845")
    t = 3*F(".34")
    need(1-F(".01025")/(18*F(".002")) > m*m and 6*(1-m)<t*t-t**4/12<2, "middle angles")
    need((F(".773")-F(".515"))**2+(F(".773")*F(".34"))**2 < F(4,17), "injective")
    b = F(".158")
    need(F(".01135")/F(".46") < b*b and 2*b*b < F(".225")**2 and
         11*F(".225") < 3 and 6*F(".34") < 3, "oriented steps")
    k,h = F("1.55"),F(".0102")
    need(6*F(".00527")==2*k*h and k*h*h/2 == F(".000080631")
         and F(".00527")*18 == F(".09486"), "completion of square")
    sigma, a = F(".143"), F(".207")
    need(F(".0045")/F(".25")+F(".09486")*b*b < sigma*sigma < F(".48")*a*a, "joint radius")
    root11, half = F("3.317"),F("2.346")
    need(root11**2 > 11 and half**2 > F(11,2) and F("2.45")**2 > 6, "roots")
    need(F(".114")*b+F(".057")*root11*a*a < F(".027")
         and F(".0306")*half*a*a < F(".0031"), "averaging")
    need(F(".644")*F(".773") < F(".48")*F("1.021")**2 and
         F("1.336")*F("1.2065") < k*F("1.021")**2, "polar distance")
    need(F("1.021")*sigma+F(".027")+F("1.27")*F(".0031") < F(".178")
         and F("1.336")*F("1.2065") < F("1.27")**2, "template")
    need(F("1.1875")*h == F(".0121125") and
         root11*(F(".019")*h+F("1.2065")*h*h/2)<F(".001"), "linearization")
    for r, x, d, n, c, limit in [
        (F(".644"),a,sigma,6,F("2.45"),F(".009")),
        (F("1.1875"),b,sigma+root11*F(".019"),11,root11,F(".003"))
    ]:
        need(d*x+r*x**3/6 < limit*(n*r-c*d-r*x*x/2), "mean angle")
    need(F(11,2)*(F(".019")**2+F(".0121125")**2) < F(".053")**2 and
         F(".053")*(F(".003")+6*F(".012")) < F(".004"), "frame change")
    R, p = F(".2"),F(".024")
    need(sum(map(F,[".178",".001",".004",".011"])) < R, "tube")
    need(2*(p-p**3/3) > F(22,7)/66 and F(".048")/(1+p*p) > F(".047"), "sector")
    need(1+p*p<F("1.01")**2 and F("1.01")<2*F(".56") and 1+19*F(".048")<3, "speed")
    need(2*R*R == F(".08") < F(".283")**2 < F(".56")**2
         and 19*R*R/F(".85") < F(".9"), "quartic remainder")
    eps = F("1e-53")
    need(4*eps*4/F(".10") < F("2e-51") and 4*eps*F("2e-51")/3 < F("3e-104"), "transverse")
    need(F(".047")*F("3.8")*F("1e-9")>F("1.7e-10")
         and 2*F(".048")*4*F("5e-11")+6*eps<F("2e-11"), "phase derivative")
    need(F("1.7e-10")*F(".6")**2-6*eps-F(".4")*F("2e-11")>F("5e-11"), "late phase")
    t = F("1e-42")
    need(t*(F("1.7e-10")*t-6*eps)>F("3e-104")
         and 3*t+F("2e-51")+F("1e-60")<F("1e-41"), "early phase")
    need(11*F("1e-41")+F(1,2**240) < F(1,2**80), "endpoint cube")
    return {"tube_radius": str(R), "phase_upper": "1e-42", "endpoint_halfwidth": "2^-80"}
