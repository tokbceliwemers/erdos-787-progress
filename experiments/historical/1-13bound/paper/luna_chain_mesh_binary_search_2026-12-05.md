# Binary-searching the odd-mesh schedule of an actual witness chain

**Date:** 2026-12-05  
**Scope:** A finite reduction for full guarded integer chains. It isolates a large witness-generated subchain aligned to one original odd mesh, with polynomial loss when the number of grades and the initial independence budget are polynomially bounded. It does not bound holes in the resulting common lattice or prove the unrestricted asymptotic.

## 1. Full chain and original mesh schedule

Let $A\subset\mathbb Z_{>0}$ be finite. Let $S_0,\ldots,S_{L-1}$ be nonempty finite sets, set $S_L=\varnothing$, and suppose
\[
S_{i+1}=A\cap(S_i\mathbin{\hat+}S_i),\qquad
S_i\mathbin{\hat+}S_i=\{x+y:x,y\in S_i,\ x\ne y\}.
\tag{1}
\]
The recurrence is required for every $0\le i<L$, including the terminal grade. Thus every ambient witness of two source points is in the tracked next grade, and the terminal graph has no edges. Let $G_i$ be the graph on $S_i$ with edge $xy$ if $x+y\in S_{i+1}$, let $\alpha_i=\alpha(G_i)$, and write
\[
K=\sum_{i=0}^{L-1}\alpha_i.
\tag{2}
\]
Each $\alpha_i\ge1$, so $L\le K$. Completeness of (1) means that every distinct pair in $S_i$ whose sum lies in $A$ is an edge of $G_i$; hence if $M(A)=k$, then $\alpha_i\le k$ and $K\le kL$.

If $|S_0|=1$, then (1) forces $L=1$; this is the trivial singleton case, with no mesh assertion. In the rest assume $|S_0|\ge2$. For every non-singleton $S_i$, put
\[
g_i=\gcd\{x-y:x,y\in S_i\},\qquad m_i=\text{the odd part of }g_i.
\]
Since each point of $S_{i+1}$ is a sum of two points of $S_i$, $g_i\mid g_{i+1}$ whenever both are defined, and hence $m_i\mid m_{i+1}$. A singleton has no successor under (1), so can only be the terminal grade; carry the last defined $m_i$ through that terminal singleton for indexing. Thus every $m_j$ used below is defined (if $L=1$, $S_0$ is nonsingleton by the standing assumption). If $S_j$ is a terminal singleton with carried modulus $m_j$, it is still contained in one residue class modulo $m_j$.

## 2. One trace-and-reprune operation

Fix an odd modulus $m$ and residues $c_i\pmod m$ satisfying $c_{i+1}=2c_i\pmod m$. Define
\[
r_i(a)=[2^{-i}(a-c_i)]_m\in\{0,\ldots,m-1\}.
\tag{3}
\]
For any integer interval $I\subseteq[0,m-1]$, let $X_i^I=\{a\in X_i:r_i(a)\in I\}$ for a current chain $X_i\subseteq S_i$.

If $x,y\in X_i^I$ have the same parity as their integer representatives $r_i(x),r_i(y)$, then
\[
r_{i+1}(x+y)=\frac{r_i(x)+r_i(y)}2.
\tag{4}
\]
The right side is an integer in $I$. Thus every same-parity actual edge whose target is in the current next layer remains witnessed in the interval trace.

Write $H_i$ for the current relation graph on $X_i$, with edge when the actual sum lies in $X_{i+1}$. Let $\widehat H_i^I$ be the trace graph on $X_i^I$ whose edges have target in $X_{i+1}^I$. An independent set in $\widehat H_i^I$ splits into at most two $r_i$-parity classes; each class is independent in $H_i$ by (4). Therefore
\[
\alpha(\widehat H_i^I)\le2\alpha(H_i).
\tag{5}
\]
For $I=\{0\}$ there is only one parity and the factor is $1$.

To restore an actual generated chain, retain the whole initial slice $Y_0=X_0^I$ and recursively take the complete trace-reachable palettes
\[
Y_{i+1}=\{x+y:x,y\in Y_i,\ x\ne y,\ x+y\in X_{i+1}^I\}.
\tag{6}
\]
Every retained target is an actual sum. The relation graph on $Y_i$ is the induced subgraph of $\widehat H_i^I$ on $Y_i$: every trace target produced by a pair of retained vertices is included by (6). Hence re-pruning does not increase the trace independence budget, although it can remove many later vertices. Cross-parity witnesses may be retained if their target is in the trace and lost if it is outside; (5), not an assumption that these edges vanish, pays for the loss.

The two intervals $I_0=\{0\}$ and $I_1=[1,m-1]$ partition every grade. Choosing the one with larger initial mass gives
\[
|Y_0|\ge |X_0|/2.
\tag{7}
\]
The central choice $I_0$ has no independence-budget increase and aligns every retained point to the propagated coset. If $X_j$ lies in one terminal residue class modulo $m$, the nonzero choice $I_1$ has $X_j^{I_1}=\varnothing$; after (6), the generated chain cannot reach grade $j$.

## 3. Binary-search theorem

For each original index $j$, choose $c_j^{(j)}$ to be the residue class of $S_j$ modulo $m_j$ and define
\[
c_i^{(j)}=2^{i-j}c_j^{(j)}\pmod {m_j},\qquad
r_i^{(j)}(a)=[2^{-i}(a-c_i^{(j)})]_{m_j}.
\tag{8}
\]
At grade $j$, every point of $S_j$ has $r_j^{(j)}=0$. For $i<j$, the residue is propagated backwards; for $i>j$, it is propagated forwards. Oddness of $m_j$ makes all these powers of two invertible; if $m_j=1$, interpret every residue as $0$ and the nonzero trace as empty.

Maintain an interval $[\ell,h]$ of original grade indices and a current actual generated subchain $X_i$ with:
- every retained grade is aligned to the propagated coset modulo $m_\ell$;
- $X_i=\varnothing$ for $i>h$.

Initially take $X_i=S_i$, $\ell=0$, $h=L-1$. If a current subchain dies earlier, replace $h$ by its last nonempty grade. If $h<\ell$, stop with the early-terminal case below. Otherwise choose the upper median $j=\lfloor(\ell+h+1)/2\rfloor$. Both possible updated intervals then have length at most $\lceil(h-\ell+1)/2\rceil$.

The nested-residue compatibility needed at this step is exact. Since $m_\ell\mid m_j$, the residue $c_j^{(j)}$ reduces modulo $m_\ell$ to the propagated residue of $S_\ell$: every point in $S_j$ is an iterated sum of $2^{j-\ell}$ points of $S_\ell$. Thus $c_i^{(j)}$ reduces to the current $m_\ell$ coset at every grade. The two trace choices below preserve the old alignment unless the central choice strengthens it.

Apply (3)--(6) to the current chain with modulus $m_j$ and terminal class $c_j^{(j)}$, choosing the larger **initial-mass** branch.

- **Zero trace:** If $I_0=\{0\}$ is chosen, the new subchain lies in the propagated coset modulo $m_j$. Set $\ell=j$. Re-pruning may cause the subchain to die before $j$; if its last nonempty grade $s<j$, stop in the early-terminal case. Otherwise replace $h$ by the new last nonempty grade if it has decreased, and continue on $[j,h]$.
- **Nonzero trace:** If $I_1=[1,m_j-1]$ is chosen, grade $j$ is empty and all later generated grades are empty. Set $h\le j-1$ and continue on $[\ell,h]$. The previous $m_\ell$ alignment is retained.

If the interval reaches $\ell=h$ and the chain reaches that grade, the selected chain terminates at original grade $\ell$, and every retained grade lies in its propagated coset modulo the original mesh $m_\ell$. If re-pruning after a central trace produces an earlier terminal grade $s<\ell$, all points of the selected chain are still aligned modulo $m_\ell$; here $s$ is a nonterminal original grade, so $m_s$ is defined and $m_s\mid m_\ell$. If original grade $\ell$ itself is a singleton, its carried modulus is that of the preceding original non-singleton grade. These are statements about the original mesh schedule only: filtering may introduce additional odd gcd factors, and does not show that all meshes of the selected chain are stable.

Each nonterminal step reduces the interval length to at most its previous ceiling-half. There are at most
\[
R=\lceil\log_2 L\rceil
\tag{9}
\]
trace choices. At each step the initial mass loses at most a factor $2$, while the sum of local independence numbers grows by at most a factor $2$ (and does not grow at all for a zero trace). Re-pruning never increases that budget. Thus the terminal selected chain satisfies
\[
|X_0|\ge \frac{|S_0|}{2^R}\ge\frac{|S_0|}{2L},\qquad
\sum_i\alpha(H_i^{\rm final})\le2^R K\le2LK\le2K^2.
\tag{10}
\]
The last inequality uses $L\le K$. These are exact cardinality bounds; no asymptotic rounding assumption is needed.

For a largest-bin guarded chain, $|S_0|\ge n/k^3$, $L\le k^3$, and $\alpha_i\le k$. The procedure therefore retains at least $n/(2k^6)$ initial vertices and a generated chain with total local independence at most $2k^7$.

## 4. Common-lattice form and exact limitation

If the final chain is aligned to modulus $m=m_\ell$, choose an integer $c_0$ representing its initial propagated class and put $c_i=2^ic_0$. Every retained value in grade $i$ has the form
\[
a=2^ic_0+m z,\qquad z\in\mathbb Z.
\tag{11}
\]
For an actual retained witness $a+b=w$ from grade $i$ to grade $i+1$, the corresponding integer coordinates satisfy $z_w=z_a+z_b$. Thus the procedure removes the original odd-mesh changes up to a polynomial loss and produces an actual witness chain on one common odd sublattice.

It does not control holes in the sets of $z$-coordinates. The selected chain may have additional odd gcd factors in individual grades, because filtering can make a sparse subset of one coset. Nor does the argument preserve cross-parity edges whose targets leave the chosen trace; these are charged through the factor-two budget at each binary-search step. The reduction isolates a stable common odd lattice, but a bound on its interior holes or a way to eliminate filter-created mesh changes is still needed for a square-root-order conclusion.
