# Variable-lattice tower: an axis-box obstruction

## Scope

This tests the variable-coordinate witness tower in a concrete schedule class. It does not address anisotropic ellipsoids or arbitrary convex bodies. In the class below, changing coordinates can reduce the parity-index cost, but the full midpoint-closure requirement prevents the boxes from shrinking in two or more active dimensions. The resulting tower certificate is at least of order \(\sqrt n\), so it cannot produce Ruzsa-scale \(\exp(O(\sqrt{\log n}))\) upper bounds.

The obstruction concerns the stated certificate, not a lower bound for the actual independence number of every host built from these boxes.

## Schedule and certificate

Fix \(d\), a transition count \(T\), and a fixed active coordinate set \(J\subseteq[d]\). Coordinates outside \(J\) are singleton coordinates throughout. For each \(i=0,\ldots,T\) and \(j\in[d]\), choose a nonnegative integer exponent \(a_{i,j}\), with
\[
a_{i+1,j}-a_{i,j}\in\{0,1\}\qquad(0\le i<T).
\]
Write \(\delta_{i,j}=2^{-a_{i,j}}\) and
\[
\Lambda_i=\prod_{j=1}^d\delta_{i,j}\mathbb Z,\qquad
K_i=\prod_{j=1}^d[-\delta_{i,j}N_{i,j},\delta_{i,j}N_{i,j}],
\qquad B_i=\Lambda_i\cap K_i,
\]
where \(N_{i,j}\) is a nonnegative integer, \(N_{i,j}=0\) for \(j\notin J\), and singleton coordinates remain singleton. Thus
\[
|B_i|=b_i=\prod_j(2N_{i,j}+1).
\]
At step \(i\), call coordinate \(j\) unchanged if \(a_{i+1,j}=a_{i,j}\), and refined otherwise. Let \(u_i\) be the number of unchanged coordinates. Then
\[
[\Lambda_i:2\Lambda_{i+1}]=2^{u_i}.
\]

Assume the full same-class midpoint condition:
\[
x,y\in B_i,\quad x\ne y,\quad x-y\in2\Lambda_{i+1}
\quad\Longrightarrow\quad (x+y)/2\in B_{i+1}. \tag{1}
\]
Use positive, separated layers \(2^i(c+B_i)\), and a generic integer projection preserving the finite sum relations, as in the proposed tower. Its standard coloring bound is
\[
M(A)\le C_T,\qquad
C_T:=\sum_{i=0}^{T-1}2^{u_i}+b_T,
\]
while separation gives \(n=|A|=\sum_{i=0}^T b_i\).

### Theorem

For every schedule in this fixed-support axis-box class satisfying (1),
\[
n\le 2C_T(C_T+1).
\tag{2}
\]
In particular \(C_T\ge \sqrt{n/2}-1/2\). Hence the quotient-coloring certificate for this variable-coordinate box tower cannot be subpolynomial in \(n\), much less \(\exp(O(\sqrt{\log n}))\).

### Proof

Let \(J_i=\{j:N_{i,j}\ge1\}\) be the active coordinates at step \(i\).

If \(|J_i|\ge2\), then for each active coordinate \(j\) choose another active coordinate \(\ell\ne j\). We construct distinct \(x,y\in B_i\) that agree at the positive endpoint in coordinate \(j\) and differ only in coordinate \(\ell\), while remaining congruent modulo \(2\Lambda_{i+1}\). In coordinate \(\ell\), if it is unchanged choose normalized coordinates \(-1,+1\); if refined choose \(-1,0\). These are available since \(N_{i,\ell}\ge1\), and are in the same coset of the relevant coordinate subgroup. All other coordinates agree. Thus \(x\ne y\), \(x-y\in2\Lambda_{i+1}\), and their midpoint has coordinate \(j\) equal to \(\delta_{i,j}N_{i,j}\).

If coordinate \(j\) is unchanged, this midpoint has normalized next coordinate \(N_{i,j}\); (1) forces \(N_{i+1,j}\ge N_{i,j}\). If \(j\) is refined, the next mesh is \(\delta_{i,j}/2\), so its normalized next coordinate is \(2N_{i,j}\); hence \(N_{i+1,j}\ge2N_{i,j}\). Therefore every active coordinate remains active, and each factor \(2N_{i,j}+1\) is nondecreasing. Once there are at least two active coordinates, \(b_i\) is nondecreasing through the rest of the tower.

In this case \(n\le(T+1)b_T\). Since each index cost is at least one, \(C_T\ge T+b_T\). Therefore
\[
n\le(T+1)b_T\le(C_T+1)C_T,
\]
which implies (2).

It remains to consider \(|J_0|\le1\). The fixed-support condition makes all layers singletons if \(|J_0|=0\), giving \(n=T+1\le C_T\). If \(|J_0|=1\), write \(N_i\) for the sole active half-width. When the coordinate is unchanged, the pair of normalized points \(-N_i,+N_i\) is in the same parity class, so (1) forces \(N_{i+1}\ge N_i-1\). When refined, every pair is in the same class and the distinct pair \(N_i,N_i-1\) has next normalized midpoint \(2N_i-1\), so \(N_{i+1}\ge2N_i-1\ge N_i-1\). Singleton status is permanent by the schedule definition.

Let \(N_{\max}=\max_{0\le i\le T}N_i\). Each transition decreases \(N_i\) by at most one, so \(N_{\max}\le N_T+T\). Consequently
\[
b_i=2N_i+1\le 2N_T+2T+1=b_T+2T.
\]
The sum of color costs is at least \(T\), and \(b_T=2N_T+1\), so \(C_T\ge T+b_T\). It follows that \(b_i\le2C_T\), and hence
\[
n=\sum_{i=0}^T b_i\le2C_T(T+1)\le2C_T(C_T+1).
\]
This proves (2) in the last case as well. \(\square\)

## Interpretation

The coordinatewise quotient index alone suggests refining most coordinates to make \(2^{u_i}\) small. But for a product box with at least two active axes, a pair can vary in one axis while sitting at the boundary in another. Condition (1) then forces every refined boundary width to double in next-lattice coordinates, and every unchanged width to persist. Thus the layer sizes cannot contract. If only one axis remains active, its width can contract by at most one lattice unit per step, which gives at most quadratic total host size relative to the certificate.

This closes only the explicitly defined axis-box schedule above. It does not rule out anisotropic ellipsoids, bodies with coupled curvature, activation of previously singleton directions, or a different witness/certificate argument.

