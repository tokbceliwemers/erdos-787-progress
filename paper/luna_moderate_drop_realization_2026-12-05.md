# Realized moderate-drop pairs force energy in the successor palette

**Date:** 2026-12-05. A realized shell pair with a moderately smaller
successor cannot have an arbitrary witness palette: the actual addition
equations force a polynomially dense additive-energy profile, hence a
polynomially large small-doubling subset. This is a local constraint, not
a bound on the length of a moderate-drop run.

## Theorem

Let \(A\subset\mathbb Z_{>0}\) be finite, let \(a=\min A\), and use
half-open dyadic shells
\[
 A_i=A\cap[2^ia,2^{i+1}a),\qquad m_i=|A_i|,
 \qquad k=\max(2,M(A)).
\]
Suppose \(m=m_i\ge4k^2\) and
\[
 2\le m_i/m_{i+1}\le8.
 \tag{1}
\]
Let the actual same-shell witness palette be
\[
 C_i=\{x+y\in A:x,y\in A_i,\ x\ne y\},\qquad w_i=|C_i|.
\]
Then
\[
 E_+(C_i):=|\{(u_1,u_2,u_3,u_4)\in C_i^4:
                    u_1+u_4=u_2+u_3\}|
 \ge \frac{m_i^3}{5000k^4}
 \ge \frac{w_i^3}{1000k^4}.
 \tag{2}
\]
Consequently, the polynomial Balog--Szemerédi--Gowers theorem gives
\(C_i'\subseteq C_i\) with
\[
 |C_i'|\ge w_i/k^{O(1)},\qquad
 |C_i'+C_i'|\le k^{O(1)}|C_i'|.
 \tag{3}
\]
Moreover (4) and the fact that each witness class on \(A_i\) is a
matching of size at most \(m_i/2\) give \(w_i\ge m_i/(2k)\).
Therefore \(|C_i'|\ge m_i/k^{O(1)}\): the structured successor piece
has only polynomial loss in \(k\), even though its density in the full
successor shell need not be close to one.
All constants are absolute. The proof in fact uses only the lower ratio
bound in (1); the upper bound makes this a moderate-drop subcase of
interest.

## Proof of the energy bound

Put \(B=A_i\). Its conflict graph has independence number at most \(k\),
so Turan gives
\[
 e(G_A[B])\ge \frac{m(m-k)}{2k}\ge\frac{2m^2}{5k},
 \tag{4}
\]
because \(m\ge5k\). Choose a uniformly random balanced partition
\(B=X\sqcup Y\), with \(|X|=\lfloor m/2\rfloor=a_0\) and
\(|Y|=\lceil m/2\rceil=b_0\). Every edge crosses with probability at
least \(1/2\), so some partition has at least
\[
 e=e(X,Y)\ge m^2/(5k)
 \tag{5}
\]
cross-conflicts. Since \(X,Y\subseteq A_i\), their actual witness set
\(W=(X+Y)\cap A\) is contained in \(C_i\) and in \(A_{i+1}\): sums
of two elements of \([2^ia,2^{i+1}a)\) lie in
\([2^{i+1}a,2^{i+2}a)\).

Let \(R_4\) be the number of ordered rectangles
\((x_1,x_2,y_1,y_2)\), with distinct endpoints on each side, for which
all four cross-pairs are edges. The shared-endpoint equations send each
rectangle to the additive quadruple
\[
 (u_1,u_2,u_3,u_4)
 =(x_1+y_1,x_1+y_2,x_2+y_1,x_2+y_2)\in W^4,
 \qquad u_1+u_4=u_2+u_3.
 \tag{6}
\]
For distinct ordered \(x,x'\in X\), put
\(c_{x,x'}=|N(x)\cap N(x')|\). Then
\[
 R_4=\sum_{x\ne x'}c_{x,x'}(c_{x,x'}-1),\qquad
 S:=\sum_{x\ne x'}c_{x,x'}=\sum_{y\in Y}d(y)(d(y)-1)
       \ge e^2/b_0-e.
\]
Set \(e_0=m(m-k)/(4k)\), the lower bound on the balanced-cut edge
count coming directly from Turan. The function
\(f(s)=s^2/b_0-s\) is increasing for \(s\ge b_0/2\); here
\(e\ge e_0\ge b_0/2\), so put \(S_0=f(e_0)\le S\).
Write \(A_0=a_0(a_0-1)\). We estimate \(S_0/A_0\) separately for
small \(k\) to keep the threshold \(m\ge4k^2\).

If \(k\ge3\), then \(e_0\ge11m^2/(48k)\) and
\[
 \frac{e_0}{b_0}-1\ge\frac{m}{3k}.
\]
The latter follows from \(b_0\le(m+1)/2\); after clearing
denominators it is \(m^2-(9k+2)m-6k\ge0\), valid for
\(m\ge4k^2\), \(k\ge3\). Consequently
\[
 S_0\ge\frac{11m^3}{144k^2},\qquad
 \frac{S_0}{A_0}\ge\frac{11m}{36k^2},\qquad
 \frac{S_0}{A_0}-1\ge\frac{m}{18k^2}.
 \tag{7a}
\]
If \(k=2\), then \(m\ge16\), \(e_0=m(m-2)/8\), and parity
gives \(e_0/b_0-1\ge7m/48\): for even \(m\) the left side is
\((m-6)/4\); for odd \(m\) the inequality reduces to
\(5m^2-79m-48\ge0\). Also \(e_0\ge7m^2/64\) and
\(A_0\le m^2/4-m/2\), so
\[
 S_0\ge\frac{49m^3}{3072},\qquad
 \frac{S_0}{A_0}-1\ge\frac m{128}.
 \tag{7b}
\]
The last inequality follows from \(43m^2-756m+1536\ge0\) for
\(m\ge16\).

By Cauchy--Schwarz, \(R_4\ge S^2/A_0-S\). Since
\(S\ge S_0>A_0\), this is at least
\(S_0(S_0/A_0-1)\). Equations (7a)--(7b) imply the uniform bound
\[
 R_4\ge\frac{m^4}{10000k^4}.
 \tag{8}
\]
The witness-rectangle map (6) has at most
\(\min(a_0,b_0)\le m/2\) preimages per ordered witness quadruple:
fixing \(x_1\) determines the other three endpoints, and likewise
fixing \(y_1\). Hence
\[
 E_+(W)\ge 2R_4/m\ge m^3/(5000k^4).
\]
Monotonicity under \(W\subseteq C_i\) proves the first inequality of
(2). Finally, \(w_i\le m_{i+1}\le m/2\) by (1), so
\(m^3/(5000k^4)\ge w_i^3/(625k^4)\ge w_i^3/(1000k^4)\).
This proves (2). Applying BSG to the energy ratio
\(E_+(C_i)/w_i^3\ge1/(1000k^4)\) gives (3).

## What this adds—and does not add

The witness colors may all be sparse matchings; no single center is
assumed to cover many source vertices. Instead the full realized conflict
graph forces many rectangles, and the four **actual** sums around each
rectangle form a parallelogram in the successor palette. Thus the
palette cannot be additively unstructured at scale \(k^{-O(1)}\).
The argument also records the exact common-endpoint relation (6), but it
does not force a common translation or one near-perfect reflection
matching: the two endpoint differences \(x_2-x_1\) and \(y_2-y_1\)
can differ.

This does not rule out the abstract ratio-eight profile. BSG supplies a
polynomially sparse structured core in \(C_i\), not a dense chart and not
an independent set in the original host; its sums may be witnessed
outside the core. Nor does (2) bound how many consecutive shell pairs can
satisfy (1). Pairwise reflection-match rigidity applies only after a
coherent near-complete matching has been extracted, which this energy
argument does not do.

## Cross-shell translation test and its exact gate

The other orientation, \(x\in A_i\), \(y,z\in A_{i+1}\) with
\(x+y=z\), has a direct translation-energy inequality, but it needs
independent cores whose combined sizes exceed the ambient budget. Let
\(I\subseteq A_i\) and \(J\subseteq A_{i+1}\) be independently
sum-avoiding, of sizes \(p,q\), and assume \(p+q>k\). Their cross
conflict graph is bipartite and has independence number at most \(k\).
By Kőnig's theorem it has a matching of size
\(\nu\ge p+q-k\). For \(x\in I\), put
\[
 r_j(x)=|\{y\in J:x+y\in A_j\}|,\qquad j=i+1,i+2.
\]
Every cross sum lies in one of these two shells. At least \(\nu/2\) of
the matching edges have their witness in one shell \(A_j\), and hence
\(\sum_{x\in I}r_j(x)\ge\nu/2\). Cauchy gives
\[
 \sum_{x\in I}r_j(x)^2\ge\frac{(p+q-k)^2}{4p}.
 \tag{9}
\]
For \(j=i+1\), the left side injects into the ordinary additive energy
\(E_+(A_{i+1})\): each pair \((y,y')\) counted at \(x\) gives
\(z=x+y,z'=x+y'\) and \(y+z'=y'+z\). For \(j=i+2\), it injects
into the cross-energy
\[
 E_\times(A_{i+1},A_{i+2})=
 |\{(y,z',y',z):y,y'\in A_{i+1},\ z,z'\in A_{i+2},
                                  y+z'=y'+z\}|.
\]
Thus one of these two actual successor energies is at least the right
side of (9). This is only a diagnostic lower bound: (9) can be supplied
entirely by the diagonal terms (y=y'), since the matching lower bound
(p+q-k) is at most (p) (as (q\le k)). Consequently it does not by
itself force even one non-diagonal energy quadruple. A useful energy
increment would need a lower bound for
\(\sum_x r_j(x)(r_j(x)-1)\), or some other way to rule out this
diagonal-only case.

It does not activate from the mass ratio alone: the maximum independent
cores in adjacent shells can have \(p+q\le k\), in which case the
matching lower bound is zero. The guarded parity-grade Ruzsa model in
[`luna_thinning_sparse_chart_obstruction_2026-12-05.md`](luna_thinning_sparse_chart_obstruction_2026-12-05.md)
illustrates this separate gate: a shell has at most \(2^d\) independent
vertices, while the global budget is on the order of \(R2^d\), even
though the shell masses can be enormous. This is not a counterexample to
the ratio assumptions; it shows why mass ratios alone cannot supply the
core excess. The same-shell energy theorem (2) avoids this core-size gate
but still stops at a BSG subset; neither result yields a coherent
reflection forest or rules out a long moderate-drop run.

The result is compatible with ordinary, guarded, and constant-thinned
Ruzsa hosts: their witness equations are structured and can realize many
parallelograms. In particular, the constant-thinning obstruction to
ultra-dense proper GAPs in a fixed integer model does not rule out the
polynomial-density BSG subset in (3). This local energy constraint is
therefore a candidate input to a later coupling argument, not a run-length
estimate or a global lower bound.
