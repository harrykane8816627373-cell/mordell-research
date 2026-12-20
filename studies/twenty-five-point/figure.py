"""Draw the candidate and established radial bands. No drawing enters the proof."""
from pathlib import Path
from math import atan2
import json

HERE = Path(__file__).resolve().parent
root = json.loads((HERE.parent/"validated-maxima-nov8/certificates.json").read_bytes())
row, = [r for r in root["rows"] if r["n"] == 25]
nums = row["center_numerators"].copy()
nums.insert(1, 0)
z = [complex(x,y)/2**root["center_exponent"] for x,y in zip(nums[::2],nums[1::2])]
z.sort(key=abs)
groups = [(z[:3], "内组", .202, .435, "#c15b26"), (z[3:11], "中组", .565, .880, "#007a6c"),
          (z[11:], "外组", 1.032, 1.335, "#365cb3")]
svg = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1100 524" role="img">',
       '<title>二十五点单镜轴候选与所有最大点必须满足的半径带</title>',
       '<rect width="1100" height="524" rx="15" fill="#f8fafc"/>',
       '<g font-family="Segoe UI, Microsoft YaHei, Noto Sans CJK SC, sans-serif" fill="#182e45">']
put = svg.append


def text(x,y,s,size=17,weight=400,anchor="start",color="#182e45"):
    put(f'<text x="{x}" y="{y}" font-size="{size}" font-weight="{weight}" '
        f'text-anchor="{anchor}" fill="{color}">{s}</text>')


def line(x,y,u,v,color,width=1):
    put(f'<path d="M{x:.2f},{y:.2f} L{u:.2f},{v:.2f}" stroke="{color}" stroke-width="{width}"/>')


def dot(x,y,r,fill,stroke="white"):
    put(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{r}" fill="{fill}" stroke="{stroke}" stroke-width="2"/>')


def coords(u):
    return 238+151*u.real, 264-151*u.imag


def axis(r):
    return 560+350*r


text(238,44,"单镜轴候选的 25 个点",23,600,"middle")
text(512,44,"所有全局最大点的半径限制",23,600)
line(469,30,469,494,"#cdd8e4")
for pts,label,l,h,c in reversed(groups):
    pairs = [coords(u) for u in sorted(pts,key=lambda v: atan2(v.imag,v.real))]
    path = " ".join(f"{x:.2f},{y:.2f}" for x,y in pairs)
    put(f'<polygon points="{path}" stroke="{c}" fill="{c}" fill-opacity=".075" stroke-width="1.6"/>')
    for x,y in pairs:
        dot(x,y,6.5,c)
line(232,264,244,264,"#182e45",1.8)
line(238,258,238,270,"#182e45",1.8)
text(238,492,"十字表示原点，连线按各组辐角排序",16,400,"middle")
for i in range(8):
    x = axis(i/5)
    line(x,105,x,426,"#dbe3ec")
    text(x,92,f"{i/5:.1f}",15,400,"middle","#475b6d")
for i,(pts,label,l,h,c) in enumerate(groups):
    y = 174+108*i
    text(510,y-26,f"{label}   {len(pts)} 点",18,600,color=c)
    text(1054,y-26,f"({l:.3f}, {h:.3f})",18,500,"end")
    line(axis(0),y,axis(1.4),y,"#cdd8e4",2)
    line(axis(l),y,axis(h),y,c,9)
    for r in [l,h]:
        dot(axis(r),y,5,"white",c)
    for u in pts:
        x = axis(abs(u))
        line(x,y-10,x,y+10,"#182e45",1.7)
text(510,464,"色带表示已证明的开区间，黑色短线表示候选半径。",16)
text(510,492,"候选能否达到全局最大值仍待证明。",16,500)
put('</g></svg>')
(HERE/"bands.svg").write_bytes(("\n".join(svg)+"\n").encode())
