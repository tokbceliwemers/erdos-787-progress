"""Round6 analytic numerics (no solver). Sections:
A digit AP-hitting construction: finite verification + density vs (log M)/k.
B interval-block first-moment lower bound: logFM(f) and threshold f0, K_req(f).
C spectral FD (FD-spec) exponent vs Green-Ruzsa/Sanders container shapes (illustrative constants=1).
D G1'' recomputation table (A=C_A lam^3, C_A=1 illustrative).
E product-digit obstruction to digit-Y for arbitrary U (finite verification).
Writes ../results/exponents2.json
"""
import json, math, os, itertools
from math import lgamma

def logC(n,k):
    return lgamma(n+1)-lgamma(k+1)-lgamma(n-k+1)

def digits_base(x,q,D):
    ds=[]
    for _ in range(D):
        ds.append(x%q); x//=q
    return ds

def digit_zero_set(q,D,M=None):
    Mm = q**D if M is None else M
    return set(x for x in range(Mm) if 0 in digits_base(x,q,D))

out={}

# A: digit construction hitting all q-APs in [0,q^D), q prime
A=[]
for (q,D) in [(3,3),(3,4),(5,2),(5,3),(7,2),(7,3)]:
    M=q**D; k=q
    Y=digit_zero_set(q,D)
    # enumerate k-APs in [0,M)
    nAP=0; missed=0; example=None
    d=1
    while (k-1)*d < M:
        for a in range(M-(k-1)*d):
            ap=[a+t*d for t in range(k)]
            nAP+=1
            if not any(x in Y for x in ap):
                missed+=1; example=example or ap
        d+=1
    dens=len(Y)/M
    A.append({"q_prime":q,"D":D,"M":M,"k":k,"dens_digit":dens,
              "dens_bound_D_over_q":D/q,"logM_over_k":math.log(M)/k,
              "ratio_dens_over_logM_k":dens/(math.log(M)/k),
              "n_APs_checked":nAP,"n_missed":missed,"miss_example":example})
    print(f"A q={q} D={D} M={M} dens={dens:.4f} D/q={D/q:.4f} (logM)/k={math.log(M)/k:.4f} ratio={dens/(math.log(M)/k):.3f} missed={missed}/{nAP}")
out["A_digit_AP_hitting"]=A

# A2: asymptotic ratio along M=q^D, k=q, q prime -> large, D=floor(log M/log q) forms
# application scale: logM=lam, k=2*lam^3, prime q in (k/2,k], D~logM/log q
A2=[]
for lam in (10,20,40,80,160):
    k=2*lam**3
    q=k/2  # lower end Bertrand (conservative for digit density D/q)
    D=lam/math.log(q)
    dens=D/q
    A2.append({"lam_logM":lam,"k=2B,B=lam^3":k,"q~k/2":q,"D~logM/logq":D,
               "dens_digit~D/q":dens,"logM_over_k":lam/k,
               "ratio~1/logq":dens/(lam/k)})
    print(f"A2 lam={lam} k={k} dens_digit~{dens:.3e} (logM)/k={lam/k:.3e} ratio={dens/(lam/k):.3f}")
out["A2_digit_application_scale"]=A2

# B: interval-block first moment lower bound, C=[N], logN=lam, B=lam^3
B=[]
for lam in (10,20,40,80):
    N=math.exp(lam); Bb=lam**3
    for K in (5,):
        eps=K*lam/Bb
        for f in (2,3,4,5,10,20):
            L=f*(Bb+1)
            logcount=lam-math.log(L)+logC(int(round(L)),Bb+1) if L<1e15 else None
            # logC with large floats via lgamma is fine
            logFM=logcount + L*2*math.log(1-eps)  # (1-eps)^{2L} lower bound for each U (Mid<=2L)
            Kreq=(logcount)/(2*f*lam) if f else None
            B.append({"lam":lam,"B":Bb,"K":K,"f":f,"log_count_lb":logcount,
                      "log_first_moment_lb":logFM,"K_req_fixed_f_approx":Kreq})
            print(f"B lam={lam} f={f} logcount={logcount:.1f} logFM_lb={logFM:.1f} K_req~{Kreq:.1f}")
        # threshold f0: smallest integer f>=2 with logFM_lb<0 (search)
        f0=None
        for f in range(2,5000):
            L=f*(Bb+1)
            lc=lam-math.log(L)+logC(L,Bb+1)
            fm=lc+L*2*math.log(1-eps)
            if fm<0:
                f0=f; break
        print(f"  B lam={lam} K={K}: block-scale threshold f0 (logFM_lb<0) ~ {f0}  (B/(K lam)={Bb/(K*lam):.1f})")
        B.append({"lam":lam,"B":Bb,"K":K,"f0_threshold":f0})
out["B_interval_blocks"]=B

# C: FD-spec exponent vs container shapes (ILLUSTRATIVE constants C=1; shapes only)
C=[]
for Dd in (2,3,4,6,8,12,20):
    # Green-Ruzsa (verified form, constant C_GR unknown; use 1 for shape)
    rGR=Dd**4*math.log(Dd+2)
    logFGR=Dd**4*(math.log(Dd+2)**2)
    # Sanders shape via Tointon survey: rank O(log^{O(1)} K); use (log2(2K))^3 illustrative
    rS=(math.log2(2*Dd))**3
    logFS=rS  # exp(O(r)) shape
    C.append({"D_doubling":Dd,"r_GR_C1":rGR,"logF_GR_C1":logFGR,"r_Sanders_shape":rS,"logF_Sanders_shape":logFS})
    print(f"C D={Dd}: rGR(C=1)={rGR:.1f} logFGR={logFGR:.1f} rSand~{rS:.2f}")
out["C_container_shapes_illustrative"]=C

# D: G1'' recomputation, A=C_A lam^3 with C_A=1 illustrative, log|C|~lam
Dtab=[]
for lam in (10,20,40,80,160):
    A_=lam**3
    d_dim=math.floor(2.16*math.log(A_))
    q0=(2.0**(-d_dim))/3
    row={"lam":lam,"A=lam^3":A_,"d=floor(2.16 ln A)":d_dim,"2^d":2.0**d_dim,
         "q0=2^-d/3":q0,
         "log_over_A":lam/A_,"log2_over_A":lam**2/A_,"one_over_A":1/A_,
         "log_over_AlogA (AP-digit scale)":lam/(A_*math.log(A_)),
         "alpha_if_phi=log/B: log/q0":lam/q0,
         "alpha_if_phi=(log)^2/B":lam**2/q0,
         "alpha_if_phi=1/B":1/q0,
         "alpha_log_over_A_ratio_to_A":(lam/q0)/A_,
         "q0_over_log_over_A":q0/(lam/A_),
         "q0_over_APdigit":q0/(lam/(A_*math.log(A_))),
         "Turan_2^-s/A s=2":0.25/A_,"Turan s=d-1":(2.0**(-(d_dim-1)))/A_}
    Dtab.append(row)
    print(f"D lam={lam} A={A_} d={d_dim} q0={q0:.3e} log/A={lam/A_:.3e} q0/(log/A)={row['q0_over_log_over_A']:.3e} "
          f"alpha_log/q0/A={row['alpha_log_over_A_ratio_to_A']:.3e}")
out["D_G1pp_recompute"]=Dtab

# E: product-digit obstruction for digit-Y vs arbitrary U
E=[]
for (q,D) in [(5,3),(7,3),(5,4)]:
    Y=digit_zero_set(q,D)
    # U0 = numbers with all base-q digits in {1,2}: |U0|=2^D, pair sums digits in {2,3,4} (q>4, no carry since 2+2<q for q>4... check q=5: max digit sum 4<5 ok)
    U0=[]
    for x in range(q**D):
        if all(dg in (1,2) for dg in digits_base(x,q,D)):
            U0.append(x)
    sums=set()
    bad=0
    for a,b in itertools.combinations(U0,2):
        s=a+b; sums.add(s)
        if s in Y: bad+=1
    E.append({"q":q,"D":D,"|U0|_digits12":len(U0),"U0_max":max(U0) if U0 else None,
              "pair_sums_in_digitY":bad,"n_pairs":len(U0)*(len(U0)-1)//2,
              "conclusion":"Mid(U0) disjoint from digit-zero Y" if bad==0 else "hits"})
    print(f"E q={q} D={D} |U0|={len(U0)} pairs hitting digitY={bad}")
out["E_product_digit_obstruction"]=E

base=os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),"results")
os.makedirs(base,exist_ok=True)
json.dump(out,open(os.path.join(base,"exponents2.json"),"w"),indent=1)
print("wrote exponents2.json")
