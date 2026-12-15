"""Independent verifier: naive descending greedy from the definition,
recomputes cells/steps for every saved instance JSON and checks the
stored headline numbers where present. No shared code with cell_lib
except file IO (implementation rewritten here)."""
import os, json, glob

def naive(A):
    A=sorted(set(A)); Aset=set(A)
    picks=[]
    for x in sorted(A, reverse=True):
        if all((x+b) not in Aset for b in picks):
            picks.append(x)
    pickset=set(picks)
    fb={}
    for a in A:
        if a in pickset: continue
        f=None
        for j,b in enumerate(picks):
            if a+b in Aset:
                f=j; break
        assert f is not None
        fb[a]=f
    c=[0]*len(picks)
    for a,f in fb.items(): c[f]+=1
    cum=[]; s=0
    for v in c: s+=v; cum.append(s)
    rows=[]
    for idx in range(1,len(picks)):
        b=picks[idx]; i=idx  # math i
        cell=[a for a,f in fb.items() if f==idx]
        P=[a for a in cell if a+b in pickset]
        N=[a for a in cell if a+b not in pickset]
        q=sum(1 for j in range(idx) if picks[j]>=2*b)
        Ei=i*(i-1)//2-cum[idx-1]
        rows.append({"i":i,"b_next":b,"c_next":len(cell),"P":len(P),"N":len(N),"q":q,"E_i":Ei,
                     "excess_open":len(N)-q-Ei,"slack_P":(i-q)-len(P)})
    return {"n":len(A),"k":len(picks),"picks":picks,"c":c,"sumc":sum(c),
            "Ck2":len(picks)*(len(picks)-1)//2,"rows":rows,
            "max_excess_open":max(r["excess_open"] for r in rows) if rows else None,
            "first_Enext_negative": next((r for r in rows if r["E_i"]+r["i"]-r["c_next"]<0),None)}

def main():
    ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    out={}
    for path in sorted(glob.glob(os.path.join(ROOT,"instances","*.json"))):
        d=json.load(open(path)); A=d["A"]
        r=naive(A)
        name=os.path.basename(path)
        entry={"n":r["n"],"k":r["k"],"sumc":r["sumc"],"Ck2":r["Ck2"],
               "ratio":r["sumc"]/r["Ck2"] if r["Ck2"] else None,
               "max_excess_open":r["max_excess_open"],
               "first_violation_row":r["first_Enext_negative"]}
        # cross-check stored numbers if present
        checks={}
        if "sumc" in d: checks["sumc"]= (d["sumc"]==r["sumc"])
        if "n" in d: checks["n"]=(d["n"]==r["n"])
        if "k" in d: checks["k"]=(d["k"]==r["k"])
        entry["stored_checks"]=checks
        assert all(checks.values()), (name,checks)
        out[name]=entry
        print(name, entry)
    # dyadic cross-check from definition vs values in scan (n,k known)
    r=naive(list(range(1,51)))
    print("interval50 naive",r["n"],r["k"],r["sumc"],r["max_excess_open"])
    json.dump(out,open(os.path.join(ROOT,"results","verify_instances.json"),"w"),indent=1)
    print("saved results/verify_instances.json ALL CHECKS PASS")

if __name__=="__main__": main()
