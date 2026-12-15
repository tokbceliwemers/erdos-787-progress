"""Test the phi-injectivity needed to prove c_i <= 2i-2.

For fixed pick index i (b=b_i), targets T_i = {t in A cap (b,2b): a=t-b in A, first blocker of a is b}
(|T_i|=c_i). Partition into pick targets P and nonpick targets N.
phi(t) = first-blocker index of t (for t in N), in [1,i-1].
Claim (PHI): phi is injective on N.  Then |N|<=i-1, |P|<=i-1 => c_i<=2i-2.
Also test weaker: |N| <= i-1 alone; and distinctness of blocker *values* (same thing).
Report any collisions t1<t2 with same phi, with full context.
"""
import json, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from greedy_potential import profile, dyadicJ
from counterexample_family import build as build_cex
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def first_blocker_index(Aset,B,a):
    for j,b in enumerate(B):
        if b>a and (a+b) in Aset:
            return j
    return None

def check(A,label,report):
    p=profile(A); B=p["B"]; Aset=set(p["A"]); Bset=set(B); k=p["k"]
    # fb for every nonpick
    fb={}
    for a in p["A"]:
        if a not in Bset:
            fb[a]=first_blocker_index(Aset,B,a)
    for idx,b in enumerate(B):
        im=idx+1
        targets=[]
        for t in p["A"]:
            if b<t<2*b:
                a=t-b
                if a in Aset and a not in Bset and fb.get(a)==idx:
                    targets.append(t)
        assert len(targets)==sum(1 for a in p["A"] if a not in Bset and fb.get(a)==idx)
        N=[t for t in targets if t not in Bset]
        P=[t for t in targets if t in Bset]
        phis=[fb[t] for t in N]
        if len(set(phis))!=len(phis):
            # find collision example
            seen={}
            for t,f in zip(N,phis):
                if f in seen:
                    report.append({"label":label,"i":im,"b":b,"f_index0":f,"blocker_pick":B[f],
                                   "t1":seen[f],"t2":t,"a1":seen[f]-b,"a2":t-b})
                    break
                seen[f]=t
        report_N = len(N) > (im-1)
        if report_N:
            report.append({"label":label,"i":im,"b":b,"type":"|N|>i-1","Nsize":len(N),"Psize":len(P),
                           "phis":phis[:20]})
    return

def main():
    reports=[]
    hosts=[]
    for a in [8,16,20]:
        A,_=build_cex(a); hosts.append((A,f"cex{a}"))
    hosts.append((dyadicJ(64,5),"dyadic64,5"))
    hosts.append((dyadicJ(40,3),"dyadic40,3"))
    hosts.append((list(range(1,201)),"interval200"))
    R4=os.path.normpath(os.path.join(ROOT,"..","round4-pos-lower"))
    hosts.append((json.load(open(os.path.join(R4,"instances","hillU_ratio_host.json")))["A"],"hillU"))
    rng=random.Random(21)
    for t in range(300):
        N=rng.choice([100,300,600]); dens=rng.choice([0.2,0.5,0.8])
        A=sorted(x for x in range(1,N+1) if rng.random()<dens)
        if len(A)>=20: hosts.append((A,f"rand{t}"))
    for A,label in hosts:
        check(A,label,reports)
    print(f"hosts checked, phi-collision/|N| reports: {len(reports)}")
    for r in reports[:30]: print(r)
    json.dump({"n_reports":len(reports),"reports":reports[:100]},open(os.path.join(ROOT,"results","phi_injectivity_test.json"),"w"),indent=1)

if __name__=="__main__":
    main()
