"""Task 4 closure: valuation partition for clean dyadic family.
Claim [proved on paper in POS-LOWER.md]: for c divisible by 4, J>=1,
A = [1..c] U S_1 U ... U S_J U {L_J} has clique partition with
c/4+J+2 blocks:
 - for r=0..J-1: D_r = {x in levels 0..J-1 : v2(x)=r}
 - D_{>=J} = {x in levels 0..J-1 : v2(x)>=J}
 - c/4 complementary pairs in S_J wrt L_J
 - {L_J}
Matching the R3 witness of size c/4+J+2 gives M = c/4+J+2 exactly.
This script verifies every block is a clique and the blocks partition A,
by direct pair-sum checks, and verifies the R3 witness is independent.
"""
import json,os,sys,time
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from poslib4 import dyadicJ, dyadic_witness
from poslib import is_independent, check_clique_blocks
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def v2(x):
    r=0
    while x%2==0: x//=2; r+=1
    return r

def v2_partition(c,J):
    A,levels,LJ=dyadicJ(c,J)
    lower=[x for lev in levels[:J] for x in lev]  # levels 0..J-1
    blocks=[]
    labels=[]
    for r in range(J):
        blocks.append(sorted(x for x in lower if v2(x)==r)); labels.append(f"D_{r} v2={r} levels<J")
    blocks.append(sorted(x for x in lower if v2(x)>=J)); labels.append("D_geJ v2>=J levels<J")
    SJ=levels[J]; used=set(); pairs=[]
    for x in SJ:
        if x in used: continue
        y=LJ-x
        assert y in SJ and y!=x, (x,y)
        pairs.append(sorted([x,y])); used.add(x); used.add(y)
    for p in pairs: blocks.append(p); labels.append("top pair")
    blocks.append([LJ]); labels.append("{LJ}")
    blocks=[b for b in blocks if b]
    return A,blocks,labels,LJ

def main():
    out=[]
    cases=[]
    for J in range(1,10):
        for c in [4,8,12,16,20,32,48,64,96,128,256]:
            cases.append((c,J))
    for (c,J) in cases:
        A,blocks,labels,LJ=v2_partition(c,J)
        _,B=dyadic_witness(c,J)
        ok_clique=check_clique_blocks(A,blocks)
        ok_wit=is_independent(A,B)
        pred=c//4+J+2
        rec={"c":c,"J":J,"n":len(A),"blocks":len(blocks),"predicted":pred,"clique_ok":bool(ok_clique),
             "witness_size":len(B),"witness_ok":bool(ok_wit),"exact_M_proved":pred if (ok_clique and ok_wit and len(blocks)==pred and len(B)==pred) else None,
             "block_sizes":[(labels[i],len(b)) for i,b in enumerate(blocks) if labels[i].startswith("D_")]}
        assert ok_clique and ok_wit and len(blocks)==pred and len(B)==pred, rec
        out.append(rec)
        print(f"c={c} J={J} n={len(A)} blocks={len(blocks)} M={pred} clique_ok={ok_clique} wit_ok={ok_wit}",flush=True)
    json.dump(out,open(os.path.join(ROOT,"results","dyadic_v2partition.json"),"w"),indent=1)
    print(f"ALL {len(out)} PASS: M=c/4+J+2 proved (partition+witness) for all tested clean cases")
    # save a large certificate instance descriptor (blocks can be regenerated)
    c,J=256,9
    A,blocks,labels,LJ=v2_partition(c,J)
    json.dump({"c":c,"J":J,"n":len(A),"LJ":LJ,"blocks":len(blocks),"note":"regenerate via scripts/dyadic_v2partition.py v2_partition(256,9); verified in results/dyadic_v2partition.json"},
              open(os.path.join(ROOT,"instances","dyadic_v2partition_c256_J9_descriptor.json"),"w"),indent=1)

if __name__=="__main__": main()
