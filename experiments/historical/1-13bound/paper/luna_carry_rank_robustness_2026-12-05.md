# Robust relation-rank locking by carry-enabled digit intervals

**Date:** 2026-12-05

## Result

For every fixed \(a>0\) and fixed deletion exponent \(C_0>0\), there is a sequence of positive-integer hosts \(A_d\) with
\[
\log |A_d|=\Theta((\log k_d)^2),\qquad k_d=M(A_d)=\exp(\Theta(d)),
\]
such that after deleting any at most \(k_d^{C_0}\) vertices, all but \(o(|A_d|/k_d^{C_0})\) of the remaining vertices lie in a one-dimensional subspace of the **actual sum-relation quotient**.

The claim uses only witnessed relations \(a+b=c\) with distinct summands. It assumes no Freiman-2 relations not witnessed in the host. The host is a carry-enabled, guarded lattice-ball tower. For every layer above the norm-tail cutoff and every radix cut, exponentially many translated actual midpoint witnesses realize the carry vector \(Qe_j-e_{j+1}\); any fixed-power deletion leaves at least one such witness. A robust norm-induction argument locks every retained vertex above that cutoff, and the remaining tail has size \(o(|A_d|/k_d^{C_0})\).

This is a robustness obstruction to tame-flat arguments that require the large surviving part of a Ruzsa-scale host to have high relation rank. It is not an improved Erdős–Moser bound or a disproof of the conjectured order.

## Host construction and scales

Fix \(a>0\). Let
\[
R=\lceil e^{ad}\rceil,\qquad
L=\left\lfloor\frac{\sqrt R}{10d}\right\rfloor,\qquad
Q=2L+1,\qquad
P=[-L,L]^d\cap\mathbb Z^d,
\]
and define
\[
\phi(u)=\sum_{j=0}^{d-1}Q^j u_j,\qquad
H=\frac{Q^d-1}{2},\qquad G=20Q^d.
\]
The balanced base-\(Q\) map \(\phi\) is a bijection from \(P\) onto the full interval \(I=[-H,H]\cap\mathbb Z\). Indeed it is injective by successive reduction modulo \(Q\), and its \(Q^d\) values all lie in an interval of exactly \(Q^d\) integers.

For \(0\le i\le R\), put
\[
F_i=P\cap\{u:\|u\|_2^2\le R-i\},\qquad
A_i=\{2^i(G+\phi(u)):u\in F_i\},\qquad
A=\bigcup_{i=0}^R A_i.
\tag{1}
\]
Every element is positive. Each fiber is injectively parametrized by \(F_i\). Since \(H/G<1/40\), the supports \(2^i[G-H,G+H]\) of successive fibers are disjoint. Cross-grade witnessed sums are allowed; one such actual relation below removes the residual affine intercept.

Let \(B=R-dL^2\). For every \(0\le i\le B\), \(F_i=P\), since \(dL^2\le R/(100d)\). Thus these bulk fibers are exactly the intervals
\[
A_i=\{2^i(G+m):m\in I\}.
\tag{2}
\]
All other fibers have at most \(Q^d\) vertices, and there are only \(dL^2\) of them. Consequently
\[
(B+1)Q^d\le |A|\le(R+1)Q^d,\qquad
\log|A|=\tfrac a2d^2+O(d\log d).
\tag{3}
\]

For every \(i<R\), distinct vectors of the same coordinate-parity class in \(F_i\) have an actual next-grade witness: their vector midpoint is integral, remains in \(P\), and
\[
\left\|\frac{u+v}{2}\right\|_2^2
=\frac{\|u\|_2^2+\|v\|_2^2}{2}-\frac{\|u-v\|_2^2}{4}
\le R-i-1.
\]
Hence an independent set contains at most one point per parity class in each such grade, and at most one point in the last grade. For a lower bound, the vertices \(a_i=2^i(G+1)\), \(0\le i<R\), lie in \(A_i\) because \(e_0\in F_i\); append the terminal vertex \(a_R=2^R G\in A_R\). These \(R+1\) points are independent. If \(i<j<R\), then \(a_i+a_j=2^i(G+1)(1+2^{j-i})\) has valuation \(i\). If \(i<R\) and \(j=R\), then \(a_i+a_R=2^i((G+1)+2^{R-i}G)\) also has valuation \(i\). In either case the sum exceeds every vertex in grades \(h\le i\), whose values are at most \(2^i(G+H)\): in the first case the smallest sum is \(3\cdot2^i(G+1)\), and in the terminal case \(2^R G\ge2^{i+1}G>2^i(G+H)\), since \(H<G/40\). It cannot lie in a grade \(h>i\), whose values have valuation at least \(h\). Therefore
\[
R+1\le k:=M(A)\le R\,2^d+1.
\tag{4}
\]
In particular \(\log k=\Theta(d)\), and (3) is the Ruzsa-scale relation \(\log|A|=\Theta((\log k)^2)\).

## Robust actual carry witnesses

The projection has the carry kernel
\[
\phi(Qe_j-e_{j+1})=0\qquad(0\le j<d-1).
\tag{5}
\]
These are witnessed relations, not formal equalities imposed on a model. For a fixed cut \(j\), set the three coordinates \((u_j,v_j,z_j)=(L,L-1,-1)\), the next coordinates \((u_{j+1},v_{j+1},z_{j+1})=(1,0,1)\), and all other coordinates equal to a common translation \(t_\ell\). Then
\[
u+v-2z=Qe_j-e_{j+1},\qquad \phi(u)+\phi(v)=2\phi(z).
\]
All three vectors lie in \(P\). In every full bulk grade \(i<B\), they give the actual relation
\[
2^i(G+\phi(u))+2^i(G+\phi(v))
=2^{i+1}(G+\phi(z)),
\tag{6}
\]
with distinct summands.

Allow each \(t_\ell\), \(\ell\ne j,j+1\), to vary independently over
\([-\lfloor L/4\rfloor,\lfloor L/4\rfloor]\). This gives
\[
N_{\rm tr}=(2\lfloor L/4\rfloor+1)^{d-2}
=\exp\bigl(\tfrac a2d^2+O(d\log d)\bigr)
\tag{7}
\]
translated copies of (6) for each cut and bulk grade. Each vertex can occur in at most three of these translated triples for fixed \(i,j\): the other \(d-2\) coordinates determine \(t\), and the three coordinate patterns at \(j,j+1\) are distinct.

Now delete any set \(D_0\subseteq A\) with \(|D_0|\le k^{C_0}\), where \(C_0\) is fixed independently of \(d\). By (4),
\[
|D_0|\le (R2^d+1)^{C_0}=\exp(O_{a,C_0}(d)).
\]
Thus \(N_{\rm tr}>3|D_0|\) for large \(d\), so at least one actual carry witness (6) survives for every bulk cut in every bulk grade. This is not a small exceptional-palette argument: the translated family has size \(\exp(\Theta(d^2))\), while the deletion budget is only \(\exp(O(d))\).

## The actual relation quotient locks full-box fibers to a line

For \(A'=A\setminus D_0\), let
\[
V(A')=\mathbb Q^{A'}\Big/
 \left\langle e_x+e_y-e_z:
 x,y,z\in A',\ x\ne y,\ x+y=z\right\rangle_{\mathbb Q}.
\tag{8}
\]
Only actual witnessed sums appear in (8). For a bulk grade \(i\le B\), let
\[
X_i=\{m\in I:2^i(G+m)\in A'\};
\]
it omits at most \(|D_0|\) points of \(I\). Write \(f_i(m)=[2^i(G+m)]\in V(A')\). For consecutive full bulk grades \(i,i+1\), (2) gives the actual relation
\[
f_i(m)+f_i(n)=f_{i+1}\!\left(\frac{m+n}{2}\right)
\tag{9}
\]
whenever \(m,n\in X_i\) are distinct, have the same parity, and their midpoint is in \(X_{i+1}\). Every such equation is witnessed by the corresponding vertex in (2).

Here is the one-dimensional robust midpoint lemma used on (9).

**Lemma.** Let \(I=[-H,H]\cap\mathbb Z\), let \(X,Y\subseteq I\) each omit at most \(\Delta\le H/100\) points, and let \(f:X\to W,\ g:Y\to W\) take values in a \(\mathbb Q\)-vector space. If
\[
f(m)+f(n)=g((m+n)/2)
\]
for every distinct same-parity pair \(m,n\in X\) whose midpoint lies in \(Y\), then there are \(b,c\in W\) such that
\[
f(m)=b+\frac m2c\quad(m\in X),\qquad
g(t)=2b+tc\quad(t\in Y\cap[-H/4,H/4]).
\tag{10}
\]

**Proof.** Fix a parity \(\sigma\in\{0,1\}\) and write
\(m=2u+\sigma\). For \(|h|\le H/8\), consider the increment
\(\Delta_h(u)=f(2(u+h)+\sigma)-f(2u+\sigma)\) whenever both points lie in \(X\). Given any two valid bases \(u,v\), choose \(z\) such that \(2z+\sigma,2(z+h)+\sigma\in X\) and
\[
u+z+h+\sigma,\ v+z+h+\sigma\in Y.
\]
There are at least \(H-|h|-O(1)\) candidate \(z\)'s before exclusions; at most \(2\Delta\) are lost to source holes, \(2\Delta\) to target holes, and four to coincident endpoints. The remainder is nonempty. The two actual midpoint equations with common target \(u+z+h+\sigma\) give \(\Delta_h(u)=\Delta_h(z)\), and likewise \(\Delta_h(v)=\Delta_h(z)\). Thus the increment depends only on \(h,\sigma\), not on its base.

A source triple \(u,u+h,u+h+g\) exists for \(|h|,|g|,|h+g|\le H/8\), since its interval of choices has length at least \(H/2\) and at most \(3\Delta\) points are deleted. Telescoping gives \(c_{\sigma,h+g}=c_{\sigma,h}+c_{\sigma,g}\), hence \(c_{\sigma,h}=h c_\sigma\). Consecutive retained \(u\)'s have gap at most \(\Delta+1<H/8\); summing their increments shows
\[
f(2u+\sigma)=b_\sigma+u c_\sigma
\]
on the entire retained parity class, not just a central interval.

For every retained \(t\in[-H/4,H/4]\), there are \(\gg H\) decompositions \(t=u+v+\sigma\) with \(2u+\sigma,2v+\sigma\in I\). At most \(2\Delta+1\) choices fail because of source holes or \(u=v\). Equation (9) therefore gives
\[
g(t)=2b_0+t c_0=2b_1+(t-1)c_1.
\]
There are consecutive retained \(t\)'s in this central interval, so \(c_0=c_1=:c\) and \(2b_0=2b_1-c\). Consequently the two source parity formulas combine as \(f(m)=b_0+\frac m2c\) for every \(m\in X\), and the target formula in (10) follows. \(\square\)

In this construction \(H\asymp Q^d\), while \(|D_0|=\exp(O(d))\), so \(|D_0|\le H/100\) for large \(d\). Apply the lemma to each consecutive full-grade pair \((i,i+1)\). It gives
\[
f_i(m)=b_i+\frac m2\theta_i\quad(m\in X_i),\qquad
f_{i+1}(t)=2b_i+t \theta_i
\quad(t\in X_{i+1}\cap[-H/4,H/4]).
\]
Applying it also to \((i+1,i+2)\) and comparing the two affine formulas on two consecutive retained central values gives
\[
b_{i+1}=2b_i,\qquad \theta_{i+1}=2\theta_i.
\tag{11}
\]
Thus for every \(i\le B-1\) and \(m\in X_i\),
\[
[2^i(G+m)]=2^i b_0+2^{i-1}m \theta_0.
\tag{12}
\]
The bulk is initially contained in the fixed subspace
\(\operatorname{span}_{\mathbb Q}\{b_0,\theta_0\}\subseteq V(A')\).

One actual cross-grade relation reduces this to a line. Choose \(p\in[-H/4,H/4]\cap\mathbb Z\) with \(G+p\equiv0\pmod{2^{12}}\). There are \(\gg H\) choices, and \(|D_0|=o(H)\), so choose one whose grade-zero vertex survives. Set \(r_p=(G+p)/2^{12}\). For any \(q\in[-H/4,H/4]\cap\mathbb Z\), \(r=q+r_p\) belongs to \(I\) for large \(d\), since \(r_p=G/2^{12}+O(H/2^{14})=O(H/100)\). The identity
\[
(G+p)+2^{12}(G+q)=2^{12}(G+r)
\tag{13}
\]
is an actual witnessed relation from grade zero and grade twelve into grade twelve. At most \(2|D_0|\) choices of \(q\) are lost to deletion of the two grade-twelve vertices, so take one for which both survive. Substituting (12) into (13), and using \(b_{12}=2^{12}b_0,\ \theta_{12}=2^{12}\theta_0\), gives
\[
b_0+\frac p2\theta_0+2^{11}q \theta_0=2^{11}r \theta_0,
\qquad\text{hence}\qquad b_0=\frac G2\theta_0.
\tag{14}
\]
Consequently every retained bulk vertex satisfies
\[
[2^i(G+m)]=2^{i-1}(G+m)\theta_0,
\tag{15}
\]
so the bulk classes lie on the line \(\mathbb Q\theta_0\).

In digit coordinates, (15) reads
\[
[2^i(G+\phi(u))]
=\sum_{j=0}^{d-1}u_j\,2^{i-1}Q^j \theta_0+\ 2^{i-1}G \theta_0.
\]
The digit coefficient vectors are \(\gamma_{i,j}=2^{i-1}Q^j \theta_0\) and obey \(Q\gamma_{i,j}=\gamma_{i,j+1}\). The robust actual triples (6) realize the corresponding carry equations at every cut, rather than supplying an implicit Freiman-2 relation.

## Robust affine locking down to the norm-tail cutoff

The interval proof above handles the full-box layers. For non-full layers we use actual vector midpoint geometry. Fix \(D_0\subseteq A\) with \(|D_0|\le k^{C_0}\), put \(A'=A\setminus D_0\), and use the quotient \(V(A')\) from (8). Write
\[
\mathfrak f_i(u)=[2^i(G+\phi(u))]\in V(A'),\qquad s_i=R-i.
\]
Let
\[
S_* = \lceil Q^2\sqrt d\rceil+10,
\qquad
\rho_i=\left\lfloor\min\left\{\frac L8,\sqrt{\frac{s_i}{10^4d}}\right\}\right\rfloor
\quad(s_i\ge S_*).
\tag{16}
\]
For sufficiently large \(d\), uniformly for \(s_i\ge S_*\),
\[
\rho_i\ge \frac{Q}{300d^{1/4}},\qquad
\log\bigl((c\rho_i/\sqrt d)^d\bigr)
=\frac a2d^2-O_a(d\log d)
\tag{17}
\]
for each fixed absolute \(c>0\). From (4), \(|D_0|=\exp(O_{a,C_0}(d))\), so every box and translation family below has size much larger than \(|D_0|\).

### Anchor affine lemma

Fix \(i\) with \(s_i\ge S_*\), and set \(U_i=[-\rho_i,\rho_i]^d\cap\mathbb Z^d\). It is contained in \(F_i\), and its vector midpoints lie in \(F_{i+1}\). For a parity vector \(p\in\{0,1\}^d\), write source vectors as \(p+2u\) with \(u\in J_p:=\{u:p+2u\in U_i\}\). For retained source vertices put \(H_p(u)=\mathfrak f_i(p+2u)\).

For \(\|h\|_\infty\le\rho_i/8\), the increment \(H_p(u+h)-H_p(u)\) is independent of the valid base \(u\). Given two valid bases \(u,v\), choose \(z\) with \(z,z+h\in J_p\), both source vertices retained, and both grade-\(i+1\) targets
\[
p+u+z+h,\qquad p+v+z+h
\]
retained. There are at least \((3\rho_i/4)^d-O(1)\) candidates before deletion; source and target holes remove at most \(4|D_0|\), and at most four choices cause coincident endpoints. The two actual midpoint equations for \((p+2(u+h),p+2z)\) and \((p+2u,p+2(z+h))\) have the same target. Subtraction identifies the increment at \(u\) with that at \(z\), and similarly at \(v\).

Call the common increment \(c_p(h)\). Whenever \(h,g,h+g\) lie in the increment box, a base \(u\) with \(u,u+h,u+h+g\) retained exists: the admissible box has at least \((3\rho_i/4)^d\) points and at most \(3|D_0|\) are lost. Telescoping gives \(c_p(h+g)=c_p(h)+c_p(g)\). Coordinate-unit decomposition gives a linear map \(\lambda_p:\mathbb Z^d\to V(A')\) with \(c_p(h)=\lambda_p(h)\) throughout the increment box. Any two retained points of \(J_p\) can be joined by 32 short steps: subdivide their segment into 32 pieces and choose each intermediate retained point within \(\rho_i/128\) in \(\ell_\infty\)-distance of the corresponding segment point. Each such neighborhood contains at least \((\rho_i/256)^d\) lattice points, even at a boundary, which exceeds \(|D_0|\). Thus
\[
H_p(u)=b_p+\lambda_p(u)
\tag{18}
\]
for every retained source point in the anchor parity class.

For each retained target \(t\in[-\rho_i/4,\rho_i/4]^d\), and each parity \(p\), there are at least \((c\rho_i)^d-2|D_0|-1\) representations
\[
t=(p+2u+p+2v)/2=p+u+v,
\qquad u,v\in J_p,
\]
with both source vertices retained and \(u\ne v\). Their actual sum relation gives \(\mathfrak f_{i+1}(t)=2b_p+\lambda_p(t-p)\). These affine expressions agree for every \(p\) on all retained targets in the central cube. That target set contains \(t_0,t_0+e_1,\ldots,t_0+e_d\): there are \(\gg\rho_i^d\) possible central bases and at most \((d+1)|D_0|\) forbidden ones. Hence the expressions have identical coefficients, and the source formulas (18) combine into a single affine formula on the retained anchor:
\[
\mathfrak f_i(u)=\beta_i+\Gamma_i\cdot u.
\tag{19}
\]

### Norm induction to every retained point

Extend (19) separately on each parity class. Let \(u\in F_i\) be retained and outside the anchor, choose \(j\) with \(|u_j|>\rho_i\), and set \(\delta_i=\rho_i/(100\sqrt d)\). Choose an even \(h_j\), with the sign of \(u_j\), and \(\rho_i/8\le |h_j|\le\rho_i/6\). For \(\ell\ne j\), if \(|u_\ell|\ge\delta_i\), choose an even \(h_\ell\) with the sign of \(u_\ell\) and \(\delta_i/4\le|h_\ell|\le\delta_i/2\); otherwise take any even \(h_\ell\in[-\delta_i/2,\delta_i/2]\). There are at least
\[
c\rho_i(c\delta_i)^{d-1}
=\exp\left(\frac a2d^2-O_a(d\log d)\right)
\tag{20}
\]
choices. They keep \(w=u-h\) in the digit box, preserve its parity, and satisfy
\[
\|u\|_2^2-\|w\|_2^2
\ge \frac{2}{9}\rho_i^2-\frac54d\delta_i^2>0.
\tag{21}
\]
As \(h\mapsto w\) is injective, choose \(h\) with \(w\) retained.

Choose \(z\in[-\rho_i/4,\rho_i/4]^d\) of parity \(u\), so that \(z,z+h\) are retained and \(t=(u+z)/2\) is retained in grade \(i+1\). There are at least \((c\rho_i)^d\) candidates before exclusions; source holes, target holes, and the two diagonal coincidences remove at most \(3|D_0|+2\). Both pairs \((u,z)\) and \((w,z+h)\) are distinct same-parity pairs with common integer midpoint \(t\), and \(t\in F_{i+1}\), since
\[
\|t\|_2^2\le(\|u\|_2^2+\|z\|_2^2)/2\le s_i/2+s_i/320000<s_i-1.
\]
Subtract the two actual quotient relations to obtain
\[
\mathfrak f_i(u)-\mathfrak f_i(w)=\mathfrak f_i(z+h)-\mathfrak f_i(z)=\Gamma_i\cdot h,
\]
where the last equality uses the anchor formula on parity \(p\). Induction on integer \(\|u\|_2^2\), using (21), extends that formula to every retained point of each parity. The target-decomposition argument above then ties the parity classes. Thus (19) holds for every retained \(u\in F_i\).

Applying this to each \(i\) with \(s_i\ge S_*\), and comparing affine formulas on consecutive retained central targets, gives
\[
\beta_{i+1}=2\beta_i,\qquad \Gamma_{i+1}=2\Gamma_i
\quad(s_i\ge S_*+1).
\tag{22}
\]

### Carries and the one-dimensional line

Write \(\Gamma_{i,j}\) for the coordinate coefficients of \(\Gamma_i\), so \(\Gamma_i\cdot u=\sum_j\Gamma_{i,j}u_j\). For every cut \(j<d-1\) and each \(i\) with \(s_i\ge S_*+1\), use the carry triple from (6), restricting common translations to \(|t_\ell|\le\tau_i:=\lfloor\min(L/4,\sqrt{s_i/(100d)})\rfloor\), for \(\ell\ne j,j+1\). All three vectors have squared norm at most \(L^2+2+s_i/100<s_i-1\), hence lie in the source and target balls. Also \(\tau_i\ge Q/(20d^{1/4})\), so there are \((2\tau_i+1)^{d-2}=\exp(\frac a2d^2-O_a(d\log d))>3|D_0|\) translated actual witnesses. At least one survives. Equations (19) and (22) imply
\[
Q\Gamma_{i,j}-\Gamma_{i,j+1}=0.
\tag{23}
\]
Thus \(\Gamma_{i,j}=Q^j c_i\) for a single \(c_i\in V(A')\), and \(c_{i+1}=2c_i\).

Use the actual cross-grade relation (13), with \(p,q\) chosen there. Both grades are above the cutoff. Substituting (19), (22), and (23) gives
\[
\beta_0+c_0p+2^{12}(\beta_0+c_0q)
=2^{12}(\beta_0+c_0r),
\qquad r=q+(G+p)/2^{12},
\]
and therefore \(\beta_0=Gc_0\). It follows that every retained vertex in every layer with \(R-i\ge S_*\) satisfies
\[
[2^i(G+\phi(u))]=2^i c_0(G+\phi(u)).
\tag{24}
\]
All such classes lie on the single line \(\mathbb Qc_0\).

The earlier full-interval notation in (15) used \(\theta_0\) for its scalar coefficient; the two formulas agree with \(\theta_0=2c_0\). The functional \(\sigma:V(A')\to\mathbb Q\) defined by \(\sigma([x])=x\) is well-defined because it annihilates every relation generator. Applying it to (24) gives \(\sigma(c_0)=1\); in particular this is a genuine nonzero line.

### The unlocked tail is below every fixed polynomial fraction

There are at most \(S_*+1\) remaining layers, with \(s_i<S_*\). For \(u\in F_i\), Cauchy gives \(\|u\|_1\le\sqrt{dS_*}\le Qd^{3/4}+O(d)\). Counting signs and nonnegative coordinate compositions,
\[
|F_i|\le 2^d\binom{Qd^{3/4}+O(d)+d}{d}
\le(CQd^{-1/4})^d.
\]
As \(Q^2/R=O(d^{-2})\) and \(|A|\ge(R-dL^2)Q^d\ge RQ^d/2\), the tail size \(T_d\) satisfies
\[
\frac{T_d}{|A|}\le O(d^{-3/2})(Cd^{-1/4})^d.
\tag{25}
\]
By (4), \(k\le R2^d+1=\exp(O_a(d))\); hence for every fixed \(C_0>0\),
\[
T_d=o(|A|/k^{C_0}).
\tag{26}
\]
Combining (24) and (26) proves the stated robust relation-rank obstruction. Cross-grade sums were not excluded; (13) is essential to the line conclusion.

### Consequence for polynomially tame exact flats

Let \(\Delta=|D_0|\) and \(k'=M(A')\). If \(S\subseteq A'\) is independent in the induced host, every conflict of \(S\) in the original \(A\) must have its target in \(D_0\). For a fixed deleted target \(z\), the distinct-endpoint pairs \(x+y=z\) form a matching. The union of the \(\Delta\) matchings has maximum degree at most \(\Delta\), so it has an independent subset of size at least \(|S|/(\Delta+1)\). This subset is independent in \(A\), proving
\[
k'\le k(\Delta+1).
\tag{27}
\]
If \(\Delta\le k^{C_0}\), then \(n':=|A'|\sim n\) and \(k'\le2k^{C_0+1}\). Put \(\bar k=\max(2,k')\). For any fixed \(E\), choose a fixed \(C_1>E(C_0+1)\) in (26); then the unlocked tail is \(o(n'/\bar k^E)\). Consequently, if \(X\subseteq A'\) has size at least \(n'/\bar k^E\), it contains at least two distinct locked points. Their quotient classes lie on \(\ell=\mathbb Qc_0\), and their affine span is this entire line through zero.

Thus any exact affine flat \(L\) containing \(X\) contains \(\ell\), so its full host intersection \(A'\cap L\) contains every locked vertex, not merely the selected points. If this exact intersection is a union of \(m=O(\log(2\bar k))\) affine-lattice pieces with at most \(\eta=\bar k^{O(1)}\) holes per line and with the actual-successor hypotheses of the joint signed origin-line cap (luna_two_lattice_successor_2026-12-05.md, Theorem 13), clip those pieces to \(\ell\). The line slice inherits the hole bound, and every sum of two of its points remains on \(\ell\), so its conflicts are exactly the conflicts in the induced host \(A'\cap\ell\), whose independence number is at most \(k'\). The joint cap gives
\[
|A'\cap\ell|\le L_{\rm all}
=2\bigl(\bar k^4+\bar k^6(4^m\bar k+m\eta)\bigr)+1
=\bar k^{O(1)}.
\]
But \(A'\cap\ell\) contains all \(|A|-T_d-\Delta=\exp(\Theta(d^2)-O(d\log d))\) locked vertices, whereas \(\bar k=\exp(O(d))\). This contradiction rules out such a polynomially tame exact flat containing \(n'/\bar k^E\) host points. The hypotheses are essential: the tower's line image is extremely sparse in its ambient lattice and need not have a polynomial-hole description. This does not contradict arbitrary flat extraction or assert a full-host rank bound.

## Exact scope

The construction has superpolynomial host size in \(k\) and survives deletion of any fixed power \(k^{C_0}\), but it is not a counterexample to the main Erdős–Moser order: \(\log|A|=\Theta((\log k)^2)\), matching the usual Ruzsa scale. It shows a specific modeling obstruction: in naturally carry-enabled, guarded towers, a polynomially large surviving portion has a genuinely one-dimensional actual-relation model even though every needed carry relation is realized by many distinct summand pairs. A tame-flat inverse route cannot assume that a large surviving subset of this host has relation rank comparable to \(d\).

The deletion exponent \(C_0\) is fixed as \(d\to\infty\); this note makes no claim for deletion budgets \(k^{C_d}\) with \(C_d\) growing. The norm tail is not itself locked; (26) only shows it is smaller than every fixed polynomial fraction \(|A|/k^{C_0}\). This does not assert that every such subset has low-dimensional span after including its tail outliers. The result is a robust obstruction to large-chart extraction, not a full-host rank statement or a disproof of the square-root order.
