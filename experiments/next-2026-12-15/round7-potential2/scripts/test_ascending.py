"""Remark check: ascending-greedy (smallest first) size on layered hosts.
Not part of the charging step; recorded to show descending greedy is the
specific object that fails. Ascending greedy has no cell theory here."""
import sys, os, json, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

def asc_greedy(A):
    Aset=set(A); B=[]
    for x in sorted(Aset):
        if all((x+b) not in Aset for b in B):
            B.append(x)
    return B

def desc_greedy(A):
    Aset=set(A); B=[]
    for x in sorted(Aset,reverse=True):
        if all((x+b) not in Aset for b in B):
            B.append(x)
    return B

ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
out={}
for name in ["layered_single_s20.json","layered_single_s40.json","layered_depth1multi_t20.json","layered_depth2_t20.json"]:
    d=json.load(open(os.path.join(ROOT,"instances",name))); A=d["A"]
    ad=asc_greedy(A); dd=desc_greedy(A)
    out[name]={"n":len(A),"k_desc":len(dd),"k_asc":len(ad),"sqrt2n":math.sqrt(2*len(A))}
    print(name,out[name])
json.dump(out,open(os.path.join(ROOT,"results","ascending_greedy.json"),"w"),indent=1)
