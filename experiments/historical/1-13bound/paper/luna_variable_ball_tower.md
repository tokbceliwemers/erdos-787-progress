# Variable-lattice ball towers: curvature and axis-count bounds

## Scope and verdict

Let \(B_i=\Lambda_i\cap B_2(0,R_i)\), where
\[
\Lambda_i=\operatorname{diag}(2^{-a_{i,1}},\ldots,2^{-a_{i,d}})\mathbb Z^d,
\qquad a_{0,j}=0,\qquad a_{i+1,j}-a_{i,j}\in\{0,1\},
\]
and \(R_i\) is nonincreasing. Assume full same-class midpoint closure: if \(x\ne y\) lie in \(B_i\) and \(x-y\in2\Lambda_{i+1}\), then \((x+y)/2\in B_{i+1}\). Let
\[
b_i=|B_i|,\qquad
C_T=\sum_{i<T}[\Lambda_i:2\Lambda_{i+1}]+b_T
=\sum_{i<T}2^{u_i}+b_T,
\]
where \(u_i=\#\{j:a_{i+1,j}=a_{i,j}\}\). Assume separated positive layers, so \(n=\sum_{i=0}^T b_i\).

The short-pair method gives a rigorous all-schedule lower bound \(C_T\ge cR_0^2/d\). More strongly, the coordinate-axis recurrence in the final section proves \(\log n=O((\log C_T)^2)\) for every anisotropic schedule in this centered-ball model, ruling out \(C_T=\exp(o(\sqrt{\log n}))\). The common-refinement-subspace lemma below is an additional coupled-curvature estimate, not needed for that final comparison.

Assume \(e^{ad}\le R_0\le e^{bd}\) for fixed \(0<a<b\).

## Tangent-vector lemma on a common sublattice

Let \(S\subseteq[d]\) have size \(s\ge2\), and suppose \(a_{i,j}\ge m\) for all \(j\in S\). Then
\(\delta\mathbb Z^S\subseteq\Lambda_t\) for every \(t\ge i\), where \(\delta=2^{-m}\). Put \(N=R_i/\delta\). If \(N<1\), the scale \(R_i2^m=N\) is already bounded by 1, so assume \(N\ge1\) in the nontrivial tangent estimate below. Choose an integer
\[
L=\left\lceil(4\sqrt{s}\,N)^{1/(s-1)}\right\rceil.
\]
For every \(x\in\delta\mathbb Z^S\) with \(\|x\|_2\le R_i\), there is a nonzero \(v\in2\delta\mathbb Z^S\) such that
\[
x\cdot v=0,\qquad
\|v\|_2^2\le C_0s\delta^2N^{2/(s-1)}. \tag{1}
\]
Indeed write \(x=\delta z\) with \(z\in\mathbb Z^S\), and consider the \((L+1)^s\) vectors \(w\in\{0,\ldots,L\}^S\). The integer dot products \(z\cdot w\) take at most \(2L\sqrt{s}N+1\) values. The choice of \(L\) gives a collision \(z\cdot w=z\cdot w'\) with \(w\ne w'\). Taking \(v=2\delta(w-w')\) proves (1).

Both \(x+v\) and \(x-v\) lie in \(\delta\mathbb Z^S\subseteq\Lambda_i\); their difference \(2v\) lies in \(2\Lambda_{i+1}\), and their midpoint is \(x\). Orthogonality gives
\(\|x\pm v\|_2^2=\|x\|_2^2+\|v\|_2^2\).

Consequently, for any suffix of length \(\ell=T-i\), put
\[
\Delta=C_0s\delta^2N^{2/(s-1)}.
\]
If \(\ell\Delta\le R_i^2/2\), induction using full midpoint closure gives
\[
\delta\mathbb Z^S\cap B_2(0,R_i/\sqrt2)\subseteq B_T,
\]
and therefore
\[
b_T\ge \left(c\,\frac{N}{\sqrt{s}}\right)^s. \tag{2}
\]
If instead \(\ell\Delta>R_i^2/2\), then
\[
T-i=\ell\ge c\,\frac{N^{\,2-2/(s-1)}}{s}. \tag{3}
\]
Since \(C_T\ge b_T\) and \(C_T\ge T\), (2)–(3) imply the block tradeoff
\[
C_T\ge
\min\left\{
 \left(c\,\frac{R_i2^m}{\sqrt{s}}\right)^s,\;
 c\,\frac{(R_i2^m)^{\,2-2/(s-1)}}{s}
\right\}. \tag{4}
\]
This is a coupled-curvature statement: it uses tangent pairs in an \(s\)-dimensional common dyadic sublattice, not coordinatewise interval closure. For \(N<1\), the scale bound itself is trivial and \(C_T\ge1\), so the scale conclusions drawn from (4) need no tangent argument.

## An all-schedule bound from the original lattice

There is a useful unconditional baseline that does not depend on the refinement pattern. Since \(a_{i,j}\ge0\), every \(\Lambda_i\) contains \(\mathbb Z^d\). Choose fixed integer \(L\) with \(\log(L+1)>b\). For every \(x\in\mathbb Z^d\) with \(\|x\|_2\le r\le R_0\), the same pigeonhole argument gives a nonzero even \(v\in2\mathbb Z^d\) with
\[
x\cdot v=0,\qquad \|v\|_2^2\le4L^2d.
\]
The pair \(x+v,x-v\) is in \(B_i\) whenever \(x\) is in the radius-\(\sqrt{r_i^2-4L^2d}\) integer ball already forced into \(B_i\); its difference is in \(2\Lambda_{i+1}\), since \(2\mathbb Z^d\subseteq\Lambda_{i+1}\). Thus, with \(D=4L^2d\),
\[
\mathbb Z^d\cap B_2(0,\sqrt{R_0^2-iD})\subseteq B_i
\quad\text{whenever }iD\le R_0^2. \tag{5}
\]

Set \(t_0=\lfloor R_0^2/(2D)\rfloor\). If \(T\le t_0\), (5) gives
\[
b_T\ge \exp(d\log R_0-O(d\log d))=\exp(\Omega(d^2)).
\]
If \(T>t_0\), then \(C_T\ge T>t_0\). In either case,
\[
C_T\ge c\,R_0^2/d=\exp(2\log R_0-O(\log d))
=\exp(\Omega(d)). \tag{6}
\]
This baseline rules out certificates with \(\log C_T=o(d)\); the coordinate-axis argument in the final section gives the stronger comparison with \(n\).

## All-schedule comparison from coordinate-axis counts

The axis recurrence closes the exceptional-coordinate issue without a tangent estimate. Fix a layer \(i<T\) and coordinate \(j\), and write
\[
\delta_i=2^{-a_{i,j}},\qquad N_{i,j}=\left\lfloor R_i/\delta_i\right\rfloor.
\]
If the coordinate is unrefined at step \(i\), so \(\delta_{i+1}=\delta_i\), and \(N_{i,j}\ge1\), the two axis points
\[
x=N_{i,j}\delta_i e_j,\qquad y=(N_{i,j}-2)\delta_i e_j
\]
are distinct elements of \(B_i\). This remains true for \(N_{i,j}=1\), when \(y=-\delta_i e_j\). Their difference is \(2\delta_i e_j\in2\Lambda_{i+1}\). Closure puts their midpoint \((N_{i,j}-1)\delta_i e_j\) in \(B_{i+1}\), hence
\[
N_{i+1,j}\ge N_{i,j}-1. \tag{7}
\]
If the coordinate is refined, \(\delta_{i+1}=\delta_i/2\). Use instead \(x=N_{i,j}\delta_i e_j\) and \(y=(N_{i,j}-1)\delta_i e_j\). They are distinct elements of \(B_i\), including when \(N_{i,j}=1\), and \(x-y=\delta_i e_j\in2\Lambda_{i+1}\). Their midpoint is \((2N_{i,j}-1)\delta_{i+1}e_j\in B_{i+1}\), so \(N_{i+1,j}\ge2N_{i,j}-1\ge N_{i,j}-1\). If \(N_{i,j}=0\), (7) is automatic. Thus in every case
\[
N_{i,j}\le N_{i+1,j}+1,
\qquad N_{i,j}\le N_{T,j}+T-i. \tag{8}
\]

At the terminal layer the \(2N_{T,j}+1\) points \(q\,2^{-a_{T,j}}e_j\), \(-N_{T,j}\le q\le N_{T,j}\), all lie in \(B_T\). Therefore \(2N_{T,j}+1\le b_T\). Each transition index \([\Lambda_i:2\Lambda_{i+1}]\) is at least 1, so \(C_T\ge T+b_T\). Combining with (8), for every \(i,j\),
\[
N_{i,j}\le N_{T,j}+T\le (b_T-1)/2+T\le C_T. \tag{9}
\]
This also gives \(\lfloor R_0\rfloor=N_{0,j}\le C_T\), since \(a_{0,j}=0\). From \(R_0\ge e^{ad}\), it follows that \(d=O(\log(2C_T))\).

The ball count is bounded by its coordinate box, not equal to it:
\[
b_i=|\Lambda_i\cap B_2(0,R_i)|
\le\prod_{j=1}^d(2N_{i,j}+1)
\le(2C_T+1)^d.
\]
Since \(T\le C_T\) and the separated layers have total size \(n=\sum_{i=0}^T b_i\),
\[
n\le(T+1)(2C_T+1)^d\le(C_T+1)(2C_T+1)^d,
\quad\text{so}\quad
\log n=O((\log(2C_T))^2). \tag{10}
\]
Equivalently, for sufficiently large \(n\), \(C_T\ge\exp(c\sqrt{\log n})\) for some constant \(c>0\). Thus no variable-coordinate centered-ball schedule satisfying these hypotheses has certificate \(\exp(o(\sqrt{\log n}))\). This is a limitation of the specified tower certificate/model, not a lower bound for arbitrary witness constructions.