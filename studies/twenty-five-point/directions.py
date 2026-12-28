"""Replay two-edge and three-edge exclusions and the independent turn test."""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import phase
import refine
import vectors
from phase import need

here = Path(__file__).resolve().parent


def make_source():
    # Use the shared exact checks, with Lyapunov coefficients in tenths.
    src=(here/"mesh.cpp").read_text(encoding="utf8")
    for old,new in (
        ("Y[i][j]=Y[j][i]=c*.5","Y[i][j]=Y[j][i]=c*.05"),
        ("h*coeff/(2*T)","h*coeff/(20*T)"),
        ("I templateError(Chart &Z){","V defect[n]; I templateError(Chart &Z){"),
        ("a+=(Z.w[i]*t-Z.z[i]).mass()+2;","defect[i]=Z.w[i]*t-Z.z[i]; a+=defect[i].mass()+2;"),
        ("Z.quartic(2,140,99*S/1000+1);","verifyLeaf(Z,dx,dy);"),
        ("    fillCaps(R0);","    prepare();")
    ):
        if src.count(old)!=1:
            raise ValueError(old)
        src=src.replace(old,new)
    # Extract the check of c L(Q) - K(Q) for reuse with new edge weights.
    start=src.index("    void quartic(")
    proof=src[src.index("        Mat Q=witness(",start):src.index("    I peakDistance()",start)]
    src=src[:start]+src[src.index("    I peakDistance()",start):]
    src=src[:src.index("void visit(")]+"""
void lyapunov(const Mat &A,const Weights &w,I coeff){
    positive(A);
    Mat M{};
"""+proof+"""
#include "directions.hpp"
"""+src[src.index("// Second cover."):]
    return src[:src.index("    for(int i=shard")]+"""
    I initial=0;
"""+src[src.rindex("    for(int i=shard"):]


def constants():
    eps, upper = F(".0035"), F(".455")
    need(2*upper**2 < F(".644")**2 and F(".309")+eps < F(".313"), "step")
    need(F(".008")*F(".154")**2 > F(1,6000), "residual")
    need(2*F(".2219")**2 > F(".313")**2, "full caps")
    need(F(".46")-eps > 0 and F("1.04")+eps < F("1.044") and
         F(".80")+eps < F(".804"), "edge lengths")

    counts = {}
    for p,r,c,k,hits in ((".082",".1169","2.4","25.5",2), (".067",".0959","2.3","20",3)):
        p,r,c,k = map(F,(p,r,c,k))
        need(2*r**2 > (2*p)**2, "local caps")
        q = (2*(p-eps)+eps)**2
        need(q < 4*p**2 and (hits-1)*k*(q-p*p)+c*upper**2 < 1, "triangle exclusion")
        counts[str(int((p-eps)*10000))] = hits

    # If |y| <= .109(1+x), then y^4 <= .135^2 y^2 + .02 x^4.
    # For x <= .23 use the direct bound. For x >= .46 bound y/x.
    slope, cap = F(".109"), F(".135")
    need(F("1.23")*slope < cap and (slope*146/46)**4 < F(".02"), "tails")
    for lo,hi in ((23,28),(28,35),(35,46)):
        t = (slope*(100+hi)/100)**2
        need(t*(t-cap**2) < F(".02")*F(lo,100)**4, "middle")
    need(eps/F(".46") < F(".008")-F(".008")**3/6, "change of ray")
    need(F(".108") < slope*(1-F(".108")**2/2), "slope")
    need(F(".1")+F(".1")**3/3 > F(".1003"), "signed branches")
    c = F(".9")
    limit = 1/c-F(1,6000)
    need(F(".108")**2*(68+2*F("16.01")*upper+32*upper**2) < limit, "turn")
    need(68*F(".127")**2 < limit, "normal displacement")
    need((1+F(".313")/F(".46"))*eps/(F(".46")-eps) < F(".013"), "normal transfer")
    # A disjunction on each edge still yields a common bound on y^2.
    angle, p, h, k = map(F, (".090", ".116", ".0985", ".035"))
    t = angle+F(".008")
    need(t < h*(1-t*t/2) and h < slope and p == F(".103")+F(".013") < cap, "joint transfer")
    need(k*(p*p-h*h) > p*p*h*h, "complete square")
    need(68*p*p+k*(32*upper**2-F("1.11")) < F("1.11") < limit, "same edge")
    need(angle+angle**3/3 > F(".0902"), "joint signed branches")
    return counts


def replay(work,jobs):
    need(1 <= jobs <= 64, "jobs")
    vectors.geometry()
    counts = constants()
    src = work/"directions.cpp"
    src.write_bytes(make_source().encode())
    exe = vectors.compile_cpp(work,src,"directions",[])
    data = phase.inputs()

    def shard(i):
        fields = refine.invoke([exe,str(i),"32"],data,9)
        need(fields[:6] == [0]*6 and 3*fields[6]+128 == 4*fields[7] and
             fields[8] > 0, "phase subdivision")
        return fields[6:]

    with ThreadPoolExecutor(jobs) as pool:
        rows = list(pool.map(shard,range(32)))
    need(len({r[2] for r in rows}) == 1, "scalar subdivision")
    files = ("directions.py","directions.hpp","mesh.cpp","anglebound.hpp","phase.py",
             "refine.py","vectors.py","vector_report.json")
    return dict(sha256={f:sha256((here/f).read_bytes()).hexdigest() for f in files},
                phase_nodes=sum(r[0] for r in rows), phase_leaves=sum(r[1] for r in rows),
                scalar_nodes=rows[0][2], minimum_changes=dict(template_edge_below="1.044",
                counts_above_in_ten_thousandths=counts),
                directional=dict(template_edge_below=".804", turn_above_radians=".100",
                                 normal_change_over_length_above=".114",
                                 same_edge_required=False),
                joint_on_one_edge=dict(template_edge_below=".804", turn_above_radians=".090",
                                       normal_change_over_length_above=".103"),
                global_orbit_proved=False)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as folder:
        result = replay(Path(folder),args.jobs)
    report = here/"direction_report.json"
    if args.record:
        report.write_bytes((json.dumps(result,indent=2)+"\n").encode())
    else:
        need(json.loads(report.read_bytes()) == result, "report")
    print("PASS",result["phase_leaves"],"phase leaves,",result["scalar_nodes"],"scalar nodes")
    print("Necessary conditions only. Global optimality and uniqueness remain open.")
