import json,os,sys
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from poslib4 import dyadicJ
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
def level_of(x,c,J,levels):
    for j,lev in enumerate(levels):
        if x in lev: return j
    return J+99  # LJ
for (c,J) in [(8,2),(8,3),(16,3),(32,3),(32,4)]:
    p=os.path.join(ROOT,"instances",f"dyadic_partition_c{c}_J{J}_n{len(dyadicJ(c,J)[0])}.json")
    d=json.load(open(p)); A,levels,LJ=dyadicJ(c,J)
    print(f"\n=== c={c} J={J} n={len(A)} LJ={LJ} blocks={len(d['blocks'])} ===")
    levmap={}
    for j,lev in enumerate(levels):
        for x in lev: levmap[x]=j
    levmap[LJ]='L'
    for bi,b in enumerate(d['blocks']):
        lv=[levmap[x] for x in b]
        # residues mod 2^{j+1} per level
        desc=[]
        for x in b:
            j=levmap[x]
            if j=='L': desc.append('L')
            else: desc.append(f"{x}(L{j},r{x%(2**(j+1))})")
        print(f" block{bi} size={len(b)} levels={sorted(set(str(z) for z in lv))} : {b[:20]}{'...' if len(b)>20 else ''}")
