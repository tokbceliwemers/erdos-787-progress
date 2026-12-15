import math
from itertools import product
for a in (1.5, 2.0):
    for k in (6, 8, 10, 12):
        delta = k**(-a/2)
        for sgn in (-1, +1):
            # F_ij = 1+sgn*delta*eps_i*eps_j ; A = first k-1 vertices, j0 = last
            ZA = 0.0; Tl = [0.0]*(k-1); Z = 0.0
            for tup in product((1,-1), repeat=k):
                prA = 1.0
                for i in range(k-1):
                    for j in range(i+1, k-1):
                        prA *= 1+sgn*delta*tup[i]*tup[j]
                ZA += prA
                y = tup[k-1]
                pr = prA
                for i in range(k-1):
                    pr *= 1+sgn*delta*tup[i]*y
                Z += pr
                for l in range(k-1):
                    pref = 1.0
                    for i in range(l):
                        pref *= 1+sgn*delta*tup[i]*y
                    Tl[l] += prA*pref*(sgn*delta*tup[l]*y)
            n = 2**k
            ZA/=n; Z/=n; Tl=[t/n for t in Tl]
            rel=[t/ZA for t in Tl]
            print(f"a={a} k={k} sgn={sgn:+d} delta={delta:.4f} Z={Z:.5f} ZA={ZA:.5f} "
                  f"ratio={Z/ZA:.4f} max|rel|={max(abs(x) for x in rel):.4f} sumRel={sum(rel):.4f} "
                  f"rel={['%.3f'%x for x in rel]}")
