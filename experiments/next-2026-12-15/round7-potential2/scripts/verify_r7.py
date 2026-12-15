"""Independent naive verification of saved witnesses/instances (no CP-SAT, no potential_lib graph)."""
import json, os, glob
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
def indep(A,B):
    S=set(A); B=list(B)
    assert len(set(B))==len(B) and all(x in S for x in B)
    for i,x in enumerate(B):
        for y in B[i+1:]:
            assert x+y not in S, (x,y,x+y)
    return True
def greedy_desc(A):
    S=set(A); picks=[]
    for x in sorted(S,reverse=True):
        if all((x+b) not in S for b in picks): picks.append(x)
    return picks
out=[]
for path in sorted(glob.glob(os.path.join(ROOT,"instances","*.json"))):
    d=json.load(open(path)); name=os.path.basename(path)
    A=d.get("A"); wit=d.get("witness_independent") or d.get("witness")
    rec={"file":name}
    if A:
        rec["n"]=len(A); rec["k_desc"]=len(greedy_desc(A))
    if wit:
        indep(A,wit); rec["witness_size"]=len(wit); rec["witness_independent"]=True
        rec["alpha_claimed"]=d.get("alpha")
    out.append(rec); print(rec)
json.dump(out,open(os.path.join(ROOT,"results","verify_r7.json"),"w"),indent=1)
print("all ok")
