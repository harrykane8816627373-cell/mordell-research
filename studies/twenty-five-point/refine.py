"""Replay the incremental 25-point bounds after verify.py and three-k-plus-one/verify.py."""
from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
from fractions import Fraction as F
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from pair import B, HERE, FINAL, need
import balls
import cycles
import phase


def geometry():
    old = json.loads((HERE/'verification_report.json').read_bytes())
    need(F(old['B']) == B and F(old['balls'][0]['radius']) > F('.028'), 'root ball')
    need(old['angular_squared_error_limits'] == ['4/15','19/85','33/380'], 'angles')
    for f,digest in old['sha256'].items():
        need(sha256((HERE/f).read_bytes()).hexdigest() == digest, f)
    for x,k in [(F(68,1024),24), (F(58,512),14)]:
        need(2*k*(x-x**3/3) > F(22,7), 'half-angle domain')
    need(balls.e_bounds(F(cycles.HIGH['cycle32'][0]))[1] < F('1.00866'), 'ratio')
    gap,*cost = map(F,cycles.CARDS['shape'])
    for i,(A,w) in enumerate(zip(['.737','1.204','.299'],['.62','1.60','.13'])):
        need(F(A)*FINAL[i][1] < F('1.05')*F(w) and cost[i] == cost[3]*F(w), 'shape')
    dx,dy = F(68,65536), F(58,65536)
    need(4*8*FINAL[0][1]**2 < 25 and 4*3*FINAL[2][1]**2 < F('1.6')**2, 'gauge')
    need(2*3*F('.737')*dy+2*F('1.74')*F('.299')*(dx+dy) < F('.006'), 'drift')
    need(F('1.05')*gap/cost[3] < F('.411')**2, 'regular polygons')
    need(35*F('.168')**2 < 1 and 2*F('.58')**2 < 1, 'absorption')
    need(F('.411')+F('.129')+F('.006') < F('.5799'), 'scalar radius')
    need(2*F('.0709')**2 > F('.099')**2 and 2*F('.006')**2 < F('.009')**2, 'edge')
    need(F('.154')**2/40 > F(1,6000), 'edge contradiction')
    return dict(log_gap=cycles.HIGH['cycle32'][0], ratio_upper='1.00866',
                shape_gap=cycles.CARDS['shape'][0], global_orbit_proved=False,
                other_orbit_necessary=dict(D_lower='.160', D_upper='.552',
                                          template_edge_upper='1.409', change_lower='.090'))


def invoke(cmd, data, size):
    p = subprocess.run(cmd, input=data, text=True, capture_output=True)
    v = p.stdout.split()
    need(p.returncode == 0 and len(v) == size+1 and v[0] == 'PASS',
         (cmd, p.stdout, p.stderr))
    return list(map(int,v[1:]))


def box(args):
    exe,name,item = args
    try:
        v = invoke([exe],cycles.encode(name,item),4)
    except Exception as exc:
        raise ArithmeticError((name,item,str(exc))) from exc
    nodes,cut,good,depth = v
    need(nodes == 2*(cut+good)-1 and depth <= 85, 'subdivision')
    return [*item,*v]


def check_mesh(exe,jobs):
    data = phase.inputs()
    def shard(i):
        v = invoke([exe,str(i),'32'],data,9)
        n,a,b,h,w,s,m,l,t = v
        need(3*n+128 == 4*(a+b) and 3*m+128 == 4*l, 'quadtrees')
        need(0 <= h <= 16 and 0 <= w < F('.0034')*2**49, 'template')
        return v
    with ThreadPoolExecutor(jobs) as pool:
        rows = list(pool.map(shard,range(32)))
    need(len({(v[5],v[8]) for v in rows}) == 1, 'scalar covers')
    return dict(initial_rectangles=4096, scalar_nodes=[rows[0][5],rows[0][8]],
                phase_nodes=sum(v[0] for v in rows), loss_leaves=sum(v[1] for v in rows),
                root_leaves=sum(v[2] for v in rows), max_depth=max(v[3] for v in rows),
                edge_nodes=sum(v[6] for v in rows), edge_leaves=sum(v[7] for v in rows))


def run(work,jobs):
    result = geometry()
    src = (HERE/'cover.cpp').read_bytes()
    need(src.count(b'1LL<<42') == 1 and cycles.poly.S == 1<<45, 'precision')
    high = work/'cover45.cpp'
    high.write_bytes(src.replace(b'1LL<<42',b'1LL<<45'))
    def compile_cpp(source):
        exe = work/(source.stem+('.exe' if os.name=='nt' else ''))
        subprocess.run([os.environ.get('CXX','g++'),'-O3','-std=c++20',source,'-o',exe],check=True)
        return exe
    cover = compile_cpp(high)
    result['columns'] = 'a b step segment nodes excluded positive depth'
    cards = result['cards'] = {}
    with ProcessPoolExecutor(jobs) as pool:
        for name in cycles.HIGH | cycles.CARDS:
            items = cycles.domains(name)
            need(len(set(items)) == len(items) == 81, name)
            cards[name] = list(pool.map(box,[(cover,name,item) for item in items]))
            print('PASS',name,flush=True)
    result['nodes'] = sum(v[4] for rows in cards.values() for v in rows)
    result['mesh'] = check_mesh(compile_cpp(HERE/'mesh.cpp'),jobs)
    files = ['refine.py','cycles.py','arcs.py','spectrum.py','phase.py','anglebound.hpp',
             'mesh.cpp','verification_report.json']+[name+'.json' for name in cards]
    result['sha256'] = {f:sha256((HERE/f).read_bytes()).hexdigest() for f in files}
    return result


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--jobs',type=int,default=4)
    parser.add_argument('--record',action='store_true')
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        result = run(Path(tmp),args.jobs)
    path = HERE/'refinement_report.json'
    if args.record:
        path.write_bytes((json.dumps(result,indent=2)+'\n').encode())
    need(json.loads(path.read_bytes()) == result,'report mismatch')
    print('PASS',result['nodes'],'pair nodes and both phase covers. Global uniqueness remains open.')
