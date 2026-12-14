# Directness alone does not charge cross-copy witness reuse

**Date:** 2026-12-05

## A precise failed charge

Let \(A\subset\mathbb Z_{>0}\), \(k=\max(2,M(A))\). Suppose \(U,T\subset A\) are disjoint, \(V_j=t_j-U\subset A\) are pairwise disjoint reflected copies, and
\[
(T-T)\cap(U-U)=\{0\}.
\]
Write
\[
\mathcal R_\times=\{v+v'\in A:v\in V_j,\ v'\in V_\ell,\ j\ne\ell\}.
\]
The direct-sum condition makes \((t,u)\mapsto t-u\) injective, but by itself it does **not** imply a charge such as
\[
|\mathcal R_\times|\ge c\,q^2s/k
\tag{1}
\]
for an absolute \(c>0\), even when the \(q\) copies are individually independent, \(U\) is an actual first-generation star palette, all sets lie in three consecutive dyadic shells with adjacent shell-size ratios in \([2,8]\), and \(q\asymp\log k\). The example below has \(|\mathcal R_\times|=1\) and \(q^2s/k\to\infty\).

This is a counterexample to a directness-only local charge, not to a stronger claim requiring a super-quasipolynomially large source shell.

## Exact positive-integer host

Take an even integer \(q\ge4\), let \(s=2^q\), \(r=s/2\), and
\[
S=\{-r,\ldots,-1,1,\ldots,r\},\quad
D=10s,\quad b=4s,\quad C=6s,\quad
R=10^6(q+1)s,\quad m=(q+1)s,\quad h=\lfloor m/3\rfloor.
\]
Choose any \(B_0\subset [R,R+10m]\cap\mathbb Z\) of size \(2m\) that contains
\[
R,\qquad x=R+4s,\qquad y_a=R+2s+a\quad(a\in S).
\]
Such a set exists, since the interval has \(10m+1\) integers and the displayed \(s+2\) points are distinct. Define
\[
u_a=2R+C+a,\qquad
t_j=4R+2C+b+jD\quad(0\le j<q),\qquad
v_{j,a}=t_j-u_a=2R+10s+10js-a.
\]
Let
\[
w_*=4R+2C+2b+(q-1)D
   =4R+(10q+10)s,
\]
choose any \(H\subset (7R,8R)\cap\mathbb Z\) of size \(h\), and set
\[
A=B_0\ \cup\ U\ \cup\ \bigcup_{j=0}^{q-1}V_j\ \cup\ T\ \cup\{w_*\}\cup H,
\]
where \(U=\{u_a:a\in S\}\), \(V_j=\{v_{j,a}:a\in S\}\), and \(T=\{t_j:0\le j<q\}\).

All these displayed pieces are disjoint. Relative to \(\min A=R\), they lie respectively in the dyadic shells
\[
A_0=A\cap[R,2R)=B_0,\quad
A_1=A\cap[2R,4R)=U\cup\bigcup_jV_j,\quad
A_2=A\cap[4R,8R)=T\cup\{w_*\}\cup H.
\]
The inequalities follow from \(10m<R\), \(10qs<R\), and the explicit offsets above. Their sizes are
\[
m_0=2m,\qquad m_1=(q+1)s=m,\qquad m_2=q+1+h.
\]
Thus \(m_0/m_1=2\), and \(2\le m_1/m_2\le8\) for \(q\ge4\).

The set \(H\) is independent in the full host: each of its elements exceeds \(7R\), while every point of \(A\) is at least \(R\) and less than \(8R\). Therefore
\[
h\le k\le |A|=2m+m+(q+1+h)<4m
\]
(the lower bound \(h\ge m/4\) holds here). Consequently \(k=\Theta(qs)\) and \(q=\Theta(\log k)\).

## Actual star, reflected copies, and exact witness classification

The chosen source points satisfy \(x,y_a\in B_0\), \(x\ne y_a\), and
\[
x+y_a=u_a\in A.
\]
Hence \(U\) is an actual first-witness star palette. Also
\[
(T-T)\subseteq D\mathbb Z,\qquad U-U\subseteq[-s,s],
\]
so \((T-T)\cap(U-U)=\{0\}\). Each \(V_j=t_j-U\) is contained in \(A_1\); the \(V_j\)'s are pairwise disjoint, disjoint from \(U\), and each has size \(s\).

The relevant sums can be classified exactly. First,
\[
u_a+v_{j,a'}=4R+16s+10js+(a-a').
\]
This belongs to \(A\) precisely when \(a=a'\), in which case it equals \(t_j\). Indeed, sums here lie strictly between \(4R\) and \(5R\); the only host candidates in that interval are \(T\cup\{w_*\}\). Equality with \(t_\ell\) forces \(10(j-\ell)s=a'-a\), hence \(j=\ell\) and \(a=a'\), while equality with \(w_*\) is impossible since the offset difference is a nonzero multiple of \(s\) of magnitude at least \(4s\). Thus every \(t_j\) realizes a perfect matching between \(U\) and \(V_j\).

For any two copy labels \(j,\ell\),
\[
v_{j,a}+v_{\ell,a'}
=4R+20s+10(j+\ell)s-(a+a').
\tag{2}
\]
These sums also lie in \((4R,5R)\). Equality with \(t_k\) would require
\[
(4+10(j+\ell-k))s=a+a',
\]
impossible because the coefficient is congruent to \(4\pmod {10}\) and \(|a+a'|\le s\). Equality with \(w_*\) holds exactly when
\[
j+\ell=q-1,\qquad a+a'=0.
\tag{3}
\]
The same-copy case \(j=\ell\) never satisfies (3), because \(q\) is even. Hence every \(V_j\) is independent in the full host, and for distinct copies the **entire** actual cross-copy witness palette is
\[
\mathcal R_\times=\{w_*\}.
\]
There are \(q/2\) unordered complementary pairs of copy labels \(j+\ell=q-1\). For each such pair, the \(s\) choices \(a\in S\) give \(s\) distinct cross-copy edges \(v_{j,a}+v_{\ell,-a}=w_*\). Thus \(w_*\) witnesses \(qs/2\) cross-copy edges, and these edges form a perfect matching on \(\bigcup_jV_j\). The copy sets are not merely formal reflected images: their matching edges and the single reused second-generation witness all occur in the original positive-integer host.

For completeness, \(U\) is also independent. Its pair sums lie in \([4R+11s,4R+13s]\), below every \(t_j\) and \(w_*\), and below \(H\). No unlisted host values occur above \(4R\) and below \(7R\).

Now
\[
\frac{q^2s}{k}\ge \frac{q^2}{4(q+1)}\longrightarrow\infty,
\]
whereas \(|\mathcal R_\times|=1\). This disproves (1) for every fixed \(c>0\). The reuse mechanism is exact: complementary center pairs all have the same sum \(t_j+t_\ell\), and the symmetric anchor pairs all have the same sum \(u_a+u_{-a}\).

## What the energy identity does and does not see

For finite \(X\subset\mathbb Z\), define the pair-sum-difference multiplicity
\[
Q_X(h)=|\{(x_1,x_2,x_3,x_4)\in X^4:
                 x_1+x_2-x_3-x_4=h\}|,
\qquad E_+(X)=Q_X(0).
\]
If \((T-T)\cap(U-U)=\{0\}\), the map \(T\times U\to T-U\) is injective. For \(V=T-U\), its exact unrestricted energy identity is
\[
E_+(V)=\sum_h Q_T(h)Q_U(h)
=E_+(T)E_+(U)+\sum_{h\ne0}Q_T(h)Q_U(h).
\tag{4}
\]
Indeed, a pair sum of elements of \(V\) is \((t_1+t_2)-(u_1+u_2)\). Equality of two such pair sums is equivalent to equality of the corresponding pair-sum differences on \(T\) and \(U\).

In this example \(T\) is an arithmetic progression of step \(D=10s\), so \(Q_T(h)\) is supported on \(D\mathbb Z\). The set \(U\) has diameter \(s\), so its pair sums have diameter at most \(2s\), and \(Q_U(h)=0\) for \(|h|>2s\). The off-diagonal term in (4) therefore vanishes exactly:
\[
\sum_{h\ne0}Q_T(h)Q_U(h)=0.
\]
All unrestricted energy is the diagonal product \(E_+(T)E_+(U)\), although the actual cross-copy palette has one label.

More generally, if \(r_\times(w)\) counts **ordered** cross-copy endpoint pairs with sum \(w\), then Cauchy gives the valid actual-target inequality
\[
|\mathcal R_\times|\sum_{w\in\mathcal R_\times}r_\times(w)^2
\ge \left(\sum_w r_\times(w)\right)^2,
\qquad
\sum_w r_\times(w)^2\le E_+(T-U).
\tag{5}
\]
In the construction the left palette has size one and \(r_\times(w_*)=qs\). The bound (5) is consistent but cannot force palette growth: the large unrestricted energy in (4) is dominated by sums that are not host witnesses. Directness alone therefore does not turn unrestricted additive energy into a charge on distinct *actual* witness labels.

## Scope of the obstruction

This host is a realized common-star, direct-sum, moderate-shell example with actual ambient independence \(k=\Theta(qs)\), but its source shell has size only \(m_0=\Theta(k)\). It does not falsify a cross-copy charge that additionally assumes a super-quasipolynomial source shell, rules out high diagonal energy, or exploits information beyond directness and the q-leaf matching structure. It is not a thinned Ruzsa host; no claim is made that the pattern occurs in such a thinning. In particular, the counterexample only blocks the proposed local bridge from direct-sum geometry alone to a palette bound of order \(q^2s/k\). With the q-leaf extraction loss \(k^{O(q)}\) and \(q\asymp\log k\), the unresolved target needs a stronger input that survives an \(\exp(O((\log k)^2))\) loss.
