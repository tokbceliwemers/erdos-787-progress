import sys, time, json
sys.path.insert(0, r"C:\Users\skaya\Desktop\math\erdos-787-progress\experiments\next-2026-12-15\round2-computational\scripts")
from core import exact_alpha_bb, cpsat_alpha, edge_count

def timed(label, A):
    A=sorted(A); print(f"\n{label} n={len(A)} range=[{A[0]},{A[-1]}] edges={edge_count(A)} A={A[:12]}...", flush=True)
    t0=time.time()
    try:
        a,w = exact_alpha_bb(A)
        print(f"  BB alpha={a} w={w} time={time.time()-t0:.2f}s", flush=True)
    except Exception as e:
        print("  BB failed", e, time.time()-t0, flush=True)
    t0=time.time()
    a,w,st,bd = cpsat_alpha(A, time_limit=20.0, workers=8)
    print(f"  CPSAT alpha={a} status={st} bound={bd} time={time.time()-t0:.2f}s w={w}", flush=True)

# intervals
for n in (25,32,40,48,64):
    timed(f"POS interval [1..{n}]", list(range(1,n+1)))
for n in (25,32,40,48,64):
    lo=-(n//2); timed(f"SYM interval n={n}", list(range(lo,lo+n)))
# even AP symmetric
for n in (33,):
    timed("SYM even AP -32..32 step2 (33)", list(range(-32,33,2)))
# core+tail pos
timed("POS core+tail n=32 guess", list(range(1,22))+list(range(22,33,2))+[60])
# verified hosts
path=r"C:\Users\skaya\Desktop\math\erdos-787-progress\data\verified_1_100.txt"
known={}
for line in open(path):
    p=line.split()
    if len(p)>=5 and p[0].isdigit():
        nn=int(p[0]); gg=int(p[1])
        vals=[int(x) for x in p[4:]]
        if len(vals)==nn: known[nn]=(gg,vals,p[3])
for n in (25,32,40,48,56,64):
    if n in known:
        gg,vals,meth=known[n]
        print(f"\nverified n={n} claimed g={gg} method={meth}")
        timed(f"verified n={n}", vals)
