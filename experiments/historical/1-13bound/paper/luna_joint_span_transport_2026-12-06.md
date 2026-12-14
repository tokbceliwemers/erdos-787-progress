# Multi-layer cap transport for coarse-box chains

**Date:** 2026-12-06. This is a conditional multi-layer bridge for exact
guarded midpoint chains. It tolerates arbitrary holes inside fixed mesh
blocks and gives a constant-volume-loss conclusion over the full
\(\sum_i\alpha_i=K\) budget. The condition is imposed layerwise; this is not
an unrestricted proof of Erdős #787.

## Exact cap lemma

Let \(F_{i+1}\subseteq\operatorname{Mid}(F_i)\), with
\[
\operatorname{Mid}(F_i)=
\{(x+y)/2\in\mathbb Z^r:x,y\in F_i,\ x\ne y\}.
\]
The conflict graph on \(F_i\) joins \(x,y\) exactly when their actual
midpoint lies in \(F_{i+1}\), and has independence number \(\alpha_i\).
For a source subset \(X\subseteq F_i\), retain all its actual successors
\[
Y=\{(x+y)/2\in F_{i+1}:x,y\in X,\ x\ne y\}.
\]
If \(H=\{z:u\cdot z>t\}\) is disjoint from \(Y\), then \(X\cap H\) is
independent: the midpoint of any two points of \(H\) remains in \(H\).
Consequently \(|X\cap H|\le\alpha_i\). Strict separation then gives the
Tukey-core inclusion
\[
\{z:\operatorname{depth}_X(z)>\alpha_i\}\subseteq\operatorname{conv}(Y),
\tag{1}
\]
where \(\operatorname{depth}_X(z)\) is the usual minimum count in a closed
halfspace containing \(z\). For a strict separator \(u\cdot z>h_Y(u)\),
choose a threshold \(t\) strictly between these values and avoiding the
finitely many projections \(u\cdot X\); the open cap \(u\cdot x>t\) and its
closed version then contain the same \(X\)-points. This proves (1) with the
usual depth convention. The argument uses actual midpoint edges only and
allows arbitrary omissions from the candidate midpoints.
If \(Y=\varnothing\), then \(X\) is independent, so \(|X|\le\alpha_i\) and
the depth-\(>\alpha_i\) core is empty as well.

## Fixed-mesh box theorem

Suppose \(F_0,\ldots,F_T\) are nonempty and \(F_{T+1}=\varnothing\), and put
\(K=\sum_{j=0}^{T}\alpha_j\). Thus \(T+1\le K\). Fix an integer mesh
\(b\ge1\), and partition the lattice sites into aligned half-open blocks
\(v+[0,b)^r\), \(v\in b\mathbb Z^r\). Assume that for every
\(0\le j\le T\), every such block whose closure lies in
\(\operatorname{conv}(F_j)\) contains at least \(\delta b^r\) points of
\(F_j\). Assume \(0<\delta\le1\). The locations of the holes inside each
block are unrestricted.

Suppose an axis-parallel box
\[
B=c+[-R,R]^r\subseteq\operatorname{conv}(F_0)
\]
satisfies
\[
R\ge16rKb,\qquad
\delta\left(\frac{R}{16rK}\right)^r>K. \tag{2}
\]
Then the chain cannot terminate at \(F_{T+1}=\varnothing\).

### Proof

Let \(s_j=1-j/(2rK)\) and \(B_j=c+s_j(B-c)\). We show inductively that
\(B_j\subseteq\operatorname{conv}(F_j)\) until the terminal transition.
Assume \(B_j\subseteq\operatorname{conv}(F_j)\), and fix a nonzero support
direction \(u\). Write \(\epsilon_k=\operatorname{sgn}(u_k)\), choosing
either sign when \(u_k=0\), and let
\[
v_j=c+s_jR\epsilon,\qquad a=\frac{R}{4rK}.
\]
The corner cube \(C_{j,u}=v_j-\epsilon[0,a]^r\) lies in \(B_j\). Since
\(s_j\ge1/2\) and \(a\le R/4\), it is inside the box. Its points lie
strictly beyond the support of \(B_{j+1}\), because
\[
u\cdot x\ge h_{B_j}(u)-a\|u\|_1
=h_{B_{j+1}}(u)+a\|u\|_1
>h_{B_{j+1}}(u)
\quad (x\in C_{j,u}).
\]
Here \(h_{B_j}(u)=u\cdot c+s_jR\|u\|_1\).

The side length \(a\) is at least \(4b\). At least
\((a/(4b))^r\) full aligned mesh blocks fit inside \(C_{j,u}\): in each
coordinate interval, discard boundary blocks and use the remaining full
blocks. Their lattice sites are disjoint and lie in
\(\operatorname{conv}(F_j)\), so the mesh hypothesis supplies at least
\[
\delta b^r\left(\frac{a}{4b}\right)^r
=\delta\left(\frac{R}{16rK}\right)^r>K\ge\alpha_j \tag{3}
\]
points of \(F_j\) strictly beyond \(h_{B_{j+1}}(u)\).

If \(j<T\) and \(h_{F_{j+1}}(u)<h_{B_{j+1}}(u)\), all points counted in
(3) lie beyond the support of \(F_{j+1}\); any two have midpoint beyond it
as well, so these points are independent in the conflict graph. This
contradicts (3). Therefore \(h_{F_{j+1}}(u)\ge h_{B_{j+1}}(u)\) for every
\(u\), equivalent to \(B_{j+1}\subseteq\operatorname{conv}(F_{j+1})\).

At the terminal source layer \(j=T\), the same cap count gives more than
\(\alpha_T\) points in a set with no conflict edges at all, since
\(F_{T+1}=\varnothing\). That is impossible. This proves nontermination
under (2).

Moreover, \(T+1\le K\) implies \(s_T\ge1-1/(2r)\), and hence
\[
\operatorname{vol}(B_T)=s_T^r\operatorname{vol}(B)
\ge(1-1/(2r))^r\operatorname{vol}(B)
\ge\tfrac12\operatorname{vol}(B).
\]
The fixed inner box therefore loses at most a factor two in volume over all
layers, not a factor paid anew at every BSG re-embedding.

## Quantitative scope

The cap condition (2) asks for the guaranteed coarse mass scale
\(\delta R^r\) to exceed \(K(16rK)^r\). If \(r=O(\log(2K))\) and
\(\delta\ge K^{-C}\), this is an \(\exp(O(\log^2(2K)))\) scale. The
hypothesis allows a positive fraction of holes in every mesh block, placed
arbitrarily; it is a genuine distributed-hole model rather than uniform
occupancy of every lattice site.

The theorem assumes this occupancy at every layer in the same fixed mesh.
It does not derive it from initial polynomial density or small doubling,
and it does not assert that an arbitrary exact midpoint chain enters this
class. The proved gain is conditional but coherent: a single fixed box
survives up to the full \(K\)-layer budget with constant volume loss.

There is also a size consequence when the initial box controls the ambient
scale. If \(F_0\subseteq c+[-AR,AR]^r\), then termination forces at least one
inequality in (2) to fail, hence
\[
R\le16rK\max\{b,(K/\delta)^{1/r}\}.
\]
If \(A,b,\delta^{-1}\le K^{O(1)}\) and \(r=O(\log(2K))\), this gives
\[
\log |F_0|\le r\log(2AR+1)=O(\log^2(2K)).
\]
Thus the conditional coarse-box criterion proves the desired
square-root-scale size control within this layerwise occupancy class.
