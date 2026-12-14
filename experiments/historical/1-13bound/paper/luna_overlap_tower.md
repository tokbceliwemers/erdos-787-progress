# Overlapping common-body towers: a ray-slice obstruction and transfer

This note audits the overlap regime \(2R\le c_1\le3R\) for a **fixed common body**. It gives a restricted lower bound, not an unrestricted-host theorem.

## Model and conclusion

Let \(K\subset\mathbb R^d\) be a compact, full-dimensional, origin-symmetric convex body contained in \(\{|x_1|\le R\}\). Let \(\Lambda_0,\ldots,\Lambda_T\) be arbitrary full lattices, and let \(c\in\mathbb R^d\) satisfy \(c_1\in[2R,3R]\). Set
\[
 A_i=2^i\bigl(c+(\Lambda_i\cap K)\bigr),\qquad A=\bigcup_{i=0}^T A_i.
\]
Let \(k\) be the independence number for distinct-summand conflicts \(x+y\in A\). Then
\[
 \log |A|=O(\log^2(2k)).
\]
The vector model has a positive-integer realization with the same conflict graph. The first-coordinate functional is strictly positive on \(A\), since \((c+K)_1\ge c_1-R\ge R>0\). The finite configuration generates a finite-rank free abelian group. Perturb the first-coordinate homomorphism slightly on a basis of that group so it stays positive on every point of \(A\), while avoiding the finitely many hyperplanes that collapse distinct points or make a nonzero difference \(x+y-z\) vanish for \(x,y,z\in A\). Approximate this functional rationally and clear denominators. This preserves every actual sum-versus-host equality and creates no new one. The constant is absolute.

The key difference from separated towers is that a sum of two elements of \(A_i\) can lie in any of \(A_i,A_{i+1},A_{i+2}\). The line argument below treats the union of all these targets; it does not assign a unique successor.

## Target-layer geometry and ray indices

Write
\[
 I_j=[2^j(c_1-R),2^j(c_1+R)].
\]
A pair sum from \(A_i\) has first coordinate in \(I_{i+1}\). Since \(c_1\ge2R\),
\[
 4(c_1-R)>c_1+R.
\]
Thus \(I_{i+1}\) is disjoint from every \(I_j\) with \(j\le i-1\) or \(j\ge i+3\). A same-layer pair sum can therefore be witnessed only in \(A_i,A_{i+1},A_{i+2}\).

Fix a line \(\ell=\mathbb R e\) with unit direction \(e\). If \(\Lambda_i\cap\ell\ne\{0\}\), write \(\Lambda_i\cap\ell=\delta_i\mathbb Z e\), with \(\delta_i>0\), and set \(N_i(\ell)=\lfloor\rho/\delta_i\rfloor\), where \(K\cap\ell=[-\rho e,\rho e]\). If \(\Lambda_i\cap\ell=\{0\}\), set \(N_i(\ell)=0\).
The source ray points have offsets \(m\delta_i e\), \(1\le m\le N_i\), whenever \(N_i>0\). For a pair with \(s=m+m'\), the offset required for its sum to lie in target layer \(i,i+1,i+2\), respectively, is
\[
 c+s\delta_i e,\qquad \frac{s\delta_i}{2}e,\qquad
 -\frac c2+\frac{s\delta_i}{4}e. \tag{1}
\]

For a target in \(A_i\), the slab condition shows that it is impossible if \(e_1\ge0\). If \(e_1<0\), it requires
\[
 s\delta_i|e_1|\ge c_1-R\ge R\ge N_i\delta_i|e_1|,
\]
so every such self-layer witness has \(s\ge N_i\). Also, when \(e_1<0\), the \(A_{i+2}\) offset in (1) has first coordinate below \(-R\), so that target is impossible. Hence for \(e_1<0\), restricting to indices \(1\le m\le L:=\lfloor(N_i-1)/2\rfloor\) removes all \(A_i\) witnesses and leaves only \(A_{i+1}\).

For \(A_{i+1}\), if the next lattice has no nonzero point on \(\ell\), or its ray mesh ratio is irrational, there is no positive-sum witness. Otherwise write \(\delta_{i+1}/\delta_i=p/q\) in lowest terms. The necessary lattice condition in (1) is
\[
 s\equiv0\pmod t,\qquad t=\frac{2p}{\gcd(q,2p)}. \tag{2}
\]
If \(t\le2\), then \(p=1\), so \(\delta_{i+1}=\delta_i/q\le\delta_i\) and, because \(K\) is common, \(N_{i+1}(\ell)\ge N_i(\ell)\). If \(t\ge3\), the sum-congruence graph on any initial interval of length \(L\) has an independent subset of size at least \(L/4\): pair opposite residue classes, take the larger from each pair, and take at most one point from each self-inverse class.

For \(A_{i+2}\), the allowed positive integers \(s\) in (1) are either absent, a single value, or contained in one residue class \(s\equiv a\pmod h\), where
\[
 H:=\{r\in\mathbb Z:(r\delta_i/4)e\in\Lambda_{i+2}\}=h\mathbb Z.
\]
If \(H=\{0\}\), at most one \(s\) occurs and its edges form a matching. If \(h\le2\), then \((h\delta_i/4)e\in\Lambda_{i+2}\), so \(\delta_{i+2}\le\delta_i/2\) and \(N_{i+2}(\ell)\ge2N_i(\ell)\). For \(h\ge3\), its target graph is contained in the single sum-congruence graph \(s\equiv a\pmod h\).

## Two congruence targets

We use the following elementary bound. For integers \(m,n\ge3\) and residues \(a,b\), form the graph on \([L]\) with edges when
\[
 x+y\equiv a\pmod m\quad\hbox{or}\quad x+y\equiv b\pmod n.
\]
Its independence number is at least \(cL^{1/4}\), for an absolute \(c>0\), except when \(m=n=4\) and \(\{a,b\}=\{0,2\}\pmod4\).

Proof. Put \(P=\operatorname{lcm}(m,n)\). A residue \(r\bmod P\) for which \(2r\not\equiv a\pmod m\) and \(2r\not\equiv b\pmod n\) gives an independent residue class. Such an \(r\) always exists except in the stated exception:
- If \(m,n\) share an odd prime \(p\), reduce both conditions modulo \(p\); at most two residues for \(2r\) are forbidden.
- If they have distinct odd prime factors, use one factor from each and the Chinese remainder theorem. If one modulus is a power of two and the other has an odd factor, use \(4\) and that odd prime.
- If both are powers of two and one is divisible by \(8\), reduce modulo \(8\). At most three of the four possible even values of \(2r\bmod8\) are forbidden.
- If both are \(4\), a safe \(r\) exists unless the targets are \(0\) and \(2\).

If \(P>L^{3/4}\), then \(M=\max(m,n)>L^{3/8}\), since \(P\le mn\le M^2\). First take an independent set of size at least \(L/4\) for the congruence with the other, smaller modulus. On that set, the graph for modulus \(M\) has maximum degree at most \(\lceil L/M\rceil\le L^{5/8}+1\); a greedy independent set therefore has size \(\gg L^{3/8}\), which is stronger than required. This proves the bound. \(\square\)

The exceptional case in this lemma does not cause a ray loss here: \(h=4\) for the \(A_{i+2}\) target, so \(\delta_i e\in\Lambda_{i+2}\) and \(N_{i+2}(\ell)\ge N_i(\ell)\).

## Uniform ray cap

For \(i<T\), restrict to the initial \(L=\lfloor(N_i-1)/2\rfloor\) indices. This avoids self-layer witnesses whenever \(e_1<0\); when \(e_1\ge0\), there are no self-layer witnesses anyway.

- If the \(A_{i+1}\) relation has modulus at most \(2\), or the \(A_{i+2}\) affine step has modulus at most \(2\), the corresponding successor count is at least \(N_i\), and no independence estimate is needed.
- Otherwise, each target relation is either absent, a single-sum matching, or a congruence with modulus at least \(3\). If both are absent/matchings, their union has maximum degree at most two, so it has an independent subset of size \(\gg L\). If exactly one is a modulus-\(\ge3\) congruence, take an independent set of size at least \(L/4\) for it; deleting at most one endpoint per edge of the other matching leaves at least half. If both are modulus-\(\ge3\) congruences, apply the two-congruence lemma to their union. Its sole exception has \(h=4\) for the \(A_{i+2}\) target, so \(N_{i+2}\ge N_i\).

Thus, for an absolute \(C\),
\[
 N_i(\ell)\le \max\{Ck^4,N_{i+1}(\ell),N_{i+2}(\ell)\}. \tag{3}
\]
At the terminal level \(T\), only self-layer witnesses can occur; the first half of the ray is independent, so \(N_T(\ell)\le2k+2\). Applying (3) backwards gives
\[
 N_i(\ell)\le Ck^4\qquad\text{for every }i,\ell. \tag{4}
\]
The line-packing argument from the separated case then shows that every nonzero \(\lambda\in\Lambda_i\) has gauge norm \(\|\lambda\|_K>1/(Ck^4+1)\), and that
\[
 |\Lambda_i\cap K|\le (C'k^4)^d.
\]

## Layer count and dimension-free transfer

The layers may overlap, so a maximum-per-layer transversal is unavailable. Instead, use an order-free finite additive homomorphism to positive integers which preserves the conflict graph and point distinctness. The center \(2^ic\) lies in every \(A_i\), and its image is exactly \(2^iC_0\), where \(C_0>0\) is the image of \(c\). These centers occupy \(T+1\) distinct dyadic magnitude bins.

For any positive-integer host with independence number \(k\), at most \(k^3\) magnitude bins are occupied. There are at most \(k\) distinct 2-adic valuations: choosing the largest point of each valuation gives an independent set. Call a bin good if its successor is empty or has maximal valuation no larger than its own. For each valuation \(v\), choosing one point of valuation \(v\) in every good bin whose maximal valuation is \(v\) gives an independent set: pair sums have valuation greater than \(v\) and lie in that bin or its successor, where no such point exists. Hence there are at most \(k^2\) good bins. Along every run of bad bins the maximal valuations strictly increase, so each run has length at most \(k-1\); charging each run to its following good bin gives at most \(k^3\) occupied bins. Consequently
\[
 T+1\le k^3. \tag{5}
\]
No preservation of all dyadic slab assignments under the integer encoding is used; only the exact center identities \(2^ic\mapsto2^iC_0\) matter.

Let \(n=|A|\), and let \(B=A_j\) be a largest layer, of size \(b\ge n/k^3\). If \(n\le2k^4\), the conclusion is immediate. Otherwise \(b>2k\). The conflict graph induced on \(B\) has independence number at most \(k\), so Turán gives at least \(b^2/(4k)\) edges. By the target-layer geometry, all their distinct-summand witnesses lie in \(A_j\cup A_{j+1}\cup A_{j+2}\), a set of size at most \(3n\). Cauchy-Schwarz therefore gives additive energy
\[
 E_+(B)\ge \frac{4|E(G_B)|^2}{3n}
 \ge \frac{b^4}{12k^2n}
 \ge \frac{b^3}{12k^5}. \tag{6}
\]
The last inequality uses \(n\le k^3b\).

Translating and dilating \(A_j\) identifies its additive energy with that of \(\Lambda_j\cap K\). Balog-Szemerédi-Gowers applied to (6), followed by weak PFR over \(\mathbb Z\), gives a subset \(U'\subseteq\Lambda_j\cap K\) with
\[
 |U'|\ge n/k^{O(1)},\qquad r:=\dim_{\mathbb R}U'=O(\log k).
\]
The polynomial-density weak PFR input is unconditional: the proved Marton theorem gives \(C_{\rm PFR}=1\), and Green--Manners--Tao Theorem 1.11 then yields density \(K^{-C}\) and affine dimension \(O(\log K)\) for doubling \(K\). See [*Sumsets and entropy revisited*, Theorem 1.11](https://arxiv.org/html/2306.13403v3) and [*On a conjecture of Marton*, Theorem 1.2](https://arxiv.org/html/2311.05762).

By (4), distinct points of this affine \(r\)-flat are separated in the \(K\)-gauge by \(\mu=1/(Ck^4+1)\). After translating one point to the origin, all of \(U'\) lies in \(2K\cap V\), where \(V\) is its direction space. The translates of \((\mu/2)(K\cap V)\) about those points are disjoint and lie in \((2+\mu/2)(K\cap V)\). Volume comparison yields
\[
 |U'|\le (1+4/\mu)^r\le (C''k^4)^r.
\]
Combining with the polynomial lower bound for \(|U'|\) and \(r=O(\log k)\) proves \(\log n=O(\log^2(2k))\).

## Scope

This is a lower-bound obstruction to \(o(\sqrt{\log n})\) constructions **within the common-body tower model** with \(2R\le c_1\le3R\). It permits arbitrary full lattices, handles the three possible target layers, and needs no long initial ray. It does not cover varying bodies \(K_i\), arbitrary hosts, or external witnesses. The use of the occupied-bin lemma requires only a positive-integer Freiman encoding preserving the conflict graph; the dyadic positions of all non-center points need not be preserved.


## Homothetic moving bodies: strict overlap extension

The common-body theorem above extends to homothetic bodies with a monotone radius, in the strict overlap range. Let \(K\) be as above, \(t_i\in(0,1]\) be nonincreasing, \(K_i=t_iK\), and assume
\[
 2R<c_1\le3R,\qquad
 A_i=2^i\bigl(c+(\Lambda_i\cap K_i)\bigr),\qquad A=\bigcup_{i=0}^T A_i.
\]
For this model, again let \(k\) be the actual distinct-summand independence number. Then
\[
 \log |A|=O(\log^2(2k)).
\]
The constant is absolute. This extension is for a common shape scaled by nonincreasing factors; it does not cover arbitrary changing convex bodies.

Use the same positive-integer Freiman encoding and the same \(T+1\le k^3\) center-bin bound proved above. Put \(\tau=c_1/(3R)\), so \(2/3<\tau\le1\), and let \(j_*=\min\{j:t_j<\tau\}\), if this set is nonempty.

### A one-step ray test valid throughout the overlap range

Fix a line and orient its unit vector \(e\) so \(e_1\le0\). Write \(K\cap\mathbb Re=[-\rho e,\rho e]\), \(\rho_i=t_i\rho\), and, when the lattice meets this line, \(\Lambda_i\cap\mathbb Re=\delta_i\mathbb Ze\) and \(N_i=\lfloor\rho_i/\delta_i\rfloor\); set \(N_i=0\) if it does not meet the line nontrivially.

For any source layer \(i\), its same-layer pair sums have first coordinate in
\[
 2^{i+1}[c_1-t_iR,c_1+t_iR].
\]
The global layer slabs are contained in \(2^j[c_1-R,c_1+R]\). Since \(c_1>2R\) implies \(4(c_1-R)>c_1+R\), a source sum can only have a layer label \(i,i+1,i+2\). On this ray the \(i+2\) target is impossible: its required offset is \(-c/2+(s\delta_i/4)e\), whose first coordinate is at most \(-c_1/2<-R\le-t_{i+2}R\). A self-layer target is impossible for \(e_1=0\); for \(e_1<0\) it requires
\[
 s\delta_i|e_1|\ge c_1-t_iR>t_iR\ge N_i\delta_i|e_1|.
\]
Consequently, on the first \(L=\lfloor(N_i-1)/2\rfloor\) ray indices, self-targets are absent, and the only possible witness layer is \(i+1\).

There is an absolute \(C_0\) (for instance a sufficiently large constant such as \(64\)) with the following implication for every \(i<T\):
\[
 N_i>C_0k\quad\Longrightarrow\quad
 \delta_{i+1}\le\delta_i
 \ \hbox{and}\ \rho_{i+1}\ge\rho_i/4. \tag{7}
\]
Indeed, if the next ray lattice is absent or its mesh ratio is irrational, the first segment is independent. Otherwise write \(\delta_{i+1}/\delta_i=p/q\) in lowest terms. A possible next-layer witness requires \(m+m'\equiv0\pmod{2p/\gcd(q,2p)}\). If this modulus is at least \(3\), the first segment has an independent subset of size at least \(L/4\), forcing \(N_i=O(k)\). If the modulus is at most \(2\), then \(p=1\), so \(\delta_{i+1}\le\delta_i\). If also \(\rho_{i+1}<\rho_i/4\), the indices
\[
 \lfloor\rho_{i+1}/\delta_i\rfloor<m\le L
\]
number at least \(N_i/8\) for \(N_i\ge16\). Any two corresponding points have midpoint beyond the next ray section, hence no next-layer witness; the preceding slab and ray arguments exclude all other layers. This again forces \(N_i=O(k)\). These alternatives prove (7), with rounding absorbed by \(C_0\).

At the terminal level, the same first-half segment is independent, so \(N_T\le2k+2\).

### Rays after the first separated scale

If \(j_*\) exists, then for every \(i\ge j_*\), \(t_iR<c_1/3\). A same-layer sum from \(A_i\) can then be witnessed only in \(A_{i+1}\), without a ray restriction. For the self layer, \(2(c_1-t_iR)>c_1+t_iR\). Earlier layers are excluded by the slab inequality above. For \(i+2\) and all later layers, use
\[
 t_iR+2t_{i+2}R\le3t_iR<c_1,
\]
which puts the source-sum upper endpoint strictly below the lower endpoint of layer \(i+2\); still later layers are farther away.

If the next ray lattice is absent or has irrational mesh ratio, then \(N_i\le k\). If its rational mesh ratio is \(p/q\) with \(p>1\), the sum-congruence graph gives \(N_i\le4k\). If \(p=1\), the old ray lattice is contained in the next one; the points of the old ray still inside \(K_{i+1}\) are at most \(N_{i+1}\), and the remaining positive tail is independent because its pairwise midpoints lie beyond the centered next section. Hence
\[
 N_i\le N_{i+1}+k.
\]
The terminal estimate and \(T+1\le k^3\) give \(N_i=O(k^4)\) for every \(i\ge j_*\) and every ray.

### Rays before the first separated scale (or when none exists)

For \(i<j_*\), \(t_i\ge\tau>2/3\). Suppose first \(j_*\) exists and fix \(i<j_*\). If some first \(\ell\in[i,j_*-1]\) has \(N_\ell\le C_0k\), then (7) at every earlier high-count step gives \(\delta_\ell\le\delta_i\), while
\[
 \rho_\ell/\rho_i=t_\ell/t_i\ge\tau.
\]
Thus \(N_\ell\ge\tau N_i-1\), and \(N_i=O(k)\). If no such \(\ell\) exists, (7) holds from \(i\) through \(j_*-1\). In particular \(\delta_{j_*}\le\delta_i\), and the boundary step gives \(\rho_{j_*}\ge\rho_{j_*-1}/4\). Since \(\rho_{j_*-1}/\rho_i\ge\tau>2/3\),
\[
 N_{j_*}\ge N_i/6-1.
\]
The already-proved tail cap \(N_{j_*}=O(k^4)\) therefore bounds \(N_i=O(k^4)\). This also covers \(j_*=0\) vacuously.

If \(j_*\) does not exist, every \(t_i\ge\tau\). For any fixed \(i\), either a first \(\ell\in[i,T]\) has \(N_\ell\le C_0k\), in which case the same telescoping mesh/radius argument gives \(N_i=O(k)\), or (7) holds through the terminal step. Then \(\delta_T\le\delta_i\) and \(\rho_T/\rho_i=t_T/t_i\ge\tau\), so \(N_T\ge\tau N_i-1\). The terminal bound again gives \(N_i=O(k)\).

We have proved the uniform ray cap \(N_i(\ell)\le Ck^4\) for all layers and all lines, including the cases of a missing ray lattice and all endpoint-rounding cases.

### Dimension-free finish

The ray cap implies every nonzero vector of \(\Lambda_i\) has \(K_i\)-gauge greater than \(\mu=(Ck^4+1)^{-1}\); otherwise its primitive ray generator and its first \(Ck^4+1\) multiples would violate the cap. The volume-packing argument above then gives \(|\Lambda_i\cap K_i|\le(C'k^4)^d\), and in any affine \(r\)-flat the corresponding bound is \((C'k^4)^r\).

For completeness, the dimension-free transfer is unchanged. Choose a largest layer \(B=A_j\) of size \(b\ge n/k^3\), where \(n=|A|\). If \(n\le2k^4\) we are done; otherwise \(b>2k\). Since \(\alpha(G_A[B])\le k\), Turán gives \(\gg b^2/k\) distinct-summand edges. Their witnesses lie among \(A_j,A_{j+1},A_{j+2}\), hence have at most \(3n\) possible values. Cauchy-Schwarz yields
\[
 E_+(B)\gg b^4/(k^2n)\gg b^3/k^5.
\]
BSG followed by weak PFR over the lattice basis gives \(U'\) of size at least \(n/k^{O(1)}\), in affine dimension \(r=O(\log k)\). Its points are \(\mu\)-separated in the \(K_j\)-gauge and, after translation, lie in \(2K_j\); packing in their affine span gives
\[
 |U'|\le(C''k^4)^r.
\]
Therefore \(\log n=O(\log^2(2k))\).

This proves the overlap obstruction for homothetic, nonincreasing bodies and arbitrary full lattices. The common shape and monotone scale are used in the pre-threshold telescoping radius comparison and in the post-threshold next-section tail argument; neither argument is asserted for arbitrary varying \(K_i\).
