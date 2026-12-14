# Conditioned graph-count trichotomy: independent audit

**Scope.** This note checks §§1.1–1.3 of
[`conditioned_moment_configuration_bound.md`](conditioned_moment_configuration_bound.md)
and the graph-count handoff used in
[`luna_published_backend_fallback_2026-12-04.md`](luna_published_backend_fallback_2026-12-04.md).
The argument below works for independent uniform variables on arbitrary,
possibly different, nonempty finite domains. It uses no relative
shift-sampling input. It verifies the finite two-moment graph-count lemma; it
does not prove the later Bohr iteration or the unrestricted square-root
objective.

## Verdict and fixed parameters

I find no mathematical gap in the trichotomy or in the requested graph-count
handoff. The apparent delicate points—the induced-subset upper count, deletion
ratio, old-count-weighted row tail, and signed sum of the two-centered terms—
all hold with constants uniform in the finite domains.

For a concrete choice, take
\[
 k\ge3,\quad \alpha_*\in(0,1],\quad L=\log(2/\alpha_*),\quad
 C_0=50,\quad P=2\lceil C_0 kL\rceil,\quad P_0=kP,
\]
\[
 R=2\lceil5k\log(2k)\rceil,\quad \theta=(100k)^{-1},\quad
 s=2+\frac1{\log(2k)},\quad w=\frac4s-1.
\]
Then P and R are even, \(P\ge100kL\), \(R\ge4\), \(P_0\theta=P/100\ge kL>2\), and
\[
 \frac2s+\frac{k-2}{R}<1,\qquad \frac12<w<1.
\]
The strict reciprocal inequality follows, for example, from
\(1-2/s=1/(2\log(2k)+1)\) and
\((k-2)/R\le1/(10\log(2k))\). Choose
\[
 0<c_*\le \min\{1,(10e^2)^{-2}\}.
\]
The particular small constant is only for explicit absorption below.

Let \(X_1,\ldots,X_k\) be nonempty finite sets with their uniform
probability measures. For \(i<j\), let \(f_{ij}:X_i\times X_j\to\{0,1\}\)
have mean \(\beta_{ij}\ge\alpha_*\), and put
\[
 F_{ij}=f_{ij}/\beta_{ij},\quad
 D_{ij}(x_i)=\mathbb E_{x_j}F_{ij}(x_i,x_j),\quad J_{ij}=F_{ij}-D_{ij}.
\]
The tests are failure of D:
\(\|D_{ij}-1\|_{L^P(X_i)}<1/(8k)\), failure of G:
\(\|F_{ij}\|_{U(R,P_0)}<1+\theta\), and failure of C:
\(\|J_{ij}\|_{U(2,P)}^2<c_*k^{-2}\), on every edge. The conclusion when all fail is
\[
 \mathbb E_{x_1,\ldots,x_k}\prod_{i<j}F_{ij}(x_i,x_j)
 \ge 4^{-(k-1)}.
\]
The grid convention is \(\|K\|_{U(r,p)}^{rp}=\mathbb E\prod_{a\le r,b\le p}K(x_a,y_b)\).

## 1. G alone bounds every induced normalized count

For any subset \(I\subseteq[k]\), write
\(Q_I=\prod_{i<j,\ i,j\in I}F_{ij}(x_i,x_j)\), and
\(\Phi(I)=\mathbb E Q_I\). This statement uses only failure of G.

Add the last variable \(y=x_v\) of an induced subset \(I\), and let
\(S\subseteq I\setminus\{v\}\) be its predecessors. Set
\[
 T_0(\mathbf x)=\mathbb E_y\prod_{i\in S}F_{iv}(x_i,y),\qquad q=P_0.
\]
Expanding the q-th moment with independent sink copies \(y_1,\ldots,y_q\), and then integrating each source coordinate separately, gives the exact identity
\[
 \mathbb E_{\mathbf x}T_0^q
 =\mathbb E_{y_1,\ldots,y_q}\prod_{i\in S}
    A_i(\mathbf y),\qquad
 A_i(\mathbf y)=\mathbb E_{x_i}\prod_{a=1}^qF_{iv}(x_i,y_a)\ge0.
\]
Since \(|S|\le k\le R\), generalized Hölder with exponent R on each
factor and the leftover exponent on 1 yields
\[
 \|T_0\|_q\le\prod_{i\in S}
 \left(\mathbb E_{\mathbf y}A_i(\mathbf y)^R\right)^{1/(Rq)}
 =\prod_{i\in S}\|F_{iv}\|_{U(R,q)}\le(1+\theta)^k.
\]
The equality is the grid-moment definition; no source spaces have been
identified with one another.

With \(A_*:=\alpha_*^{-\binom{k}{2}}\), every old product obeys
\(0\le Q_{I\setminus\{v\}}\le A_*\). For \(q>1\), boundedness gives
\[
 \|Q_{I\setminus\{v\}}\|_{q/(q-1)}
 \le A_*^{1/q}\Phi(I\setminus\{v\})^{1-1/q}.
\]
Therefore
\[
 \Phi(I)\le A_*^{1/P_0}(1+\theta)^k
              \Phi(I\setminus\{v\})^{1-1/P_0}
 \le 2\max\{1,\Phi(I\setminus\{v\})\}.
\]
Indeed,
\[
 A_*^{1/P_0}\le e^{1/(4C_0)},\qquad
 (1+\theta)^k\le e^{1/100},
\]
so the multiplier is <2. Starting at the empty/singleton set and iterating
proves \(\Phi(I)\le2^{|I|}\) for every induced subset. If the old mean is
zero, the new count is zero as well; otherwise the displayed Hölder estimate
applies. This is an upper bound from G alone, with no D or C assumption.

## 2. Exact deleted-count ratios, including heterogeneous domains

At the step adding variable \(j\), let \(Q\) be the old product on
\(\{1,\ldots,j-1\}\). Under the induction hypothesis,
\(\mathbb E Q\ge4^{-(j-2)}\). Delete a set \(S\) of one or two old
vertices and split the old edge product exactly as
\[
 Q(X,Z)=Q_0(Z)Q_1(X,Z),
\]
where \(Q_0\) contains precisely the old edges avoiding S. The induced upper
bound just proved gives \(\mathbb E Q_0\le2^k\), so
\[
 \frac{\mathbb E Q_0}{\mathbb E Q}
 \le 2^k4^{j-2}\le8^k. \tag{A}
\]
If \(|S|=1\), at most k old edges meet S and \(Q_1\le\alpha_*^{-k}\).
If \(|S|=2\), at most 2k old edges meet S and
\(Q_1\le\alpha_*^{-2k}\). These are pointwise bounds because each
\(F_{ab}\le\beta_{ab}^{-1}\le\alpha_*^{-1}\).

The proof needs no equality of the \(X_i\): under the product measure,
\(X\) and \(Z\) are independent even when all their finite types differ;
\(Q_0\) is a function of Z alone. Thus (A) is the required deleted-count
ratio for arbitrary induced deletions, not merely a prefix deletion. It is
also the exact hypothesis used for the pair tilt below.

## 3. Q-weighted bad-row mass

For an incoming edge h at the new sink, define
\[
 E_h=\{x_h:D_{hj}(x_h)<1-1/(4k)\}.
\]
Failure of D and Markov give
\[
 \mathbb P(E_h)\le(4k)^P\|D_{hj}-1\|_P^P\le2^{-P}.
\]
For this one-source event, the split above has \(Q_1\le\alpha_*^{-k}\),
and \(1_{E_h}(x_h)\) is independent of \(Q_0(Z)\). Consequently
\[
 \frac{\mathbb E[Q1_{E_h}]}{\mathbb E Q}
 \le \alpha_*^{-k}\frac{\mathbb E Q_0}{\mathbb E Q}\,2^{-P}
 \le \alpha_*^{-k}8^k2^{-P}.
\]
A union bound over at most k incoming edges is <1/4. For clarity, its log
is at most
\[
 \log k+k\log(8/\alpha_*)-P\log2
 \le 5kL-100kL\log2<-\log4,
\]
using \(\log k\le kL\), \(\log(8/\alpha_*)\le4L\), and
\(P\ge100kL\). Thus at least \(3/4\) of the Q-mass lies on rows where
all incoming degrees satisfy \(D_{hj}\ge1-1/(4k)\). Since D is
nonnegative,
\[
 \prod_hD_{hj}(x_h)\ge(1-1/(4k))^k\ge3/4
\]
on those rows. The independently split sink contribution is therefore at
least \((9/16)\mathbb E Q\). The factor 9/16 is the product of the
weighted good-row mass 3/4 and the pointwise degree product 3/4.

## 4. Signed two-centered terms: relative bound and total budget

For each fixed sink value, the ordered telescoping identity and a second
suffix telescoping give exactly
\[
 \mathbb E_y\prod_{h=1}^{\ell}F_h-\prod_hD_h
 =\sum_{1\le i<j\le\ell}\mathbb E_y\!\left[
 J_iJ_j\prod_{h<j,\ h\ne i}D_h\prod_{h>j}F_h\right]. \tag{B}
\]
The one-centered remainder with all other factors D averages to zero;
expanding the remaining suffix difference assigns each surviving monomial
to its first two centered positions. Thus (B) has no missing or multiply
counted terms. It applies to the actual, signed summands under the old
positive weight Q.

Fix one summand \(T(X,Z)\) in (B), where X consists of the two selected
old source coordinates. Split \(Q=Q_0Q_1\) as in §2, put
\(U(Z)=\mathbb E_XQ_1(X,Z)\),
\(H(Z)=(\mathbb E_X|T(X,Z)|^P)^{1/P}\), and
\(W(Z)=Q_0(Z)U(Z)^{1-1/P}\). Conditional Hölder, followed by the cap
\(Q_1\le B:=\alpha_*^{-2k}\), gives
\[
 |\mathbb E QT|\le B^{1/P}\mathbb E_Z[W H].
\]
Weighted Jensen and (A) imply
\[
 \mathbb E W\le(\mathbb E Q_0)^{1/P}(\mathbb E Q)^{1-1/P}
 \le8^{k/P}\mathbb E Q.
\]
Also \(W\le A_*\): the edge sets in \(Q_0,Q_1\) partition the old
edges, and the power \(1-1/P\) only decreases the cap for \(U\).
For \(p_0=P_0/(P_0-1)\), boundedness yields
\[
 \|W\|_{p_0}\le A_*^{1/P_0}(\mathbb E W)^{1-1/P_0}.
\]
Using \(\mathbb E Q\ge4^{-k}\), these estimates give the relative
finite-tilt bound
\[
 |\mathbb E QT|\le C_{\rm tilt}(\mathbb E Q)\|H\|_{P_0},
\quad
 C_{\rm tilt}:=B^{1/P}A_*^{1/P_0}8^{k/P}4^{k/P_0}<2. \tag{C}
\]
For the last inequality, the logarithm of the right-hand prefactor is at
most
\[
 \frac{2kL}{P}+\frac{\binom{k}{2}L}{kP}
 +\frac{k\log8}{P}+\frac{k\log4}{kP}
 \le .02+.005+.03+.007<\log2.
\]
This is a relative-to-\(\mathbb E Q\) estimate; it does not silently
replace \(\mathbb E Q\) by 1.

It remains to bound the actual mixed moment. Since P is even and \(P_0=kP\),
\[
 \|H\|_{P_0}^{P_0}
 =\mathbb E_Z(\mathbb E_X T^P)^k.
\]
Expand using k independent copies of the selected source pair and an
independent sink array \(y_{b,a}\), \(1\le b\le k,1\le a\le P\),
with the same other source variables Z shared throughout. This identity is
valid for heterogenous \(X_i\); it only uses independence of the product
coordinates. For each centered factor, its array factor is
\[
 V_h=\prod_{b=1}^k u_h(y_{b,1},\ldots,y_{b,P}),\qquad
 u_h(\mathbf y)=\mathbb E_{x_h}\prod_{a=1}^P J_h(x_h,y_a).
\]
For each of the \(\ell-2\) uncentered factors \(K_h\), which is either
F or D, it is
\[
 V_h=\mathbb E_{x_h}\prod_{b,a}K_h(x_h,y_{b,a}).
\]
Hölder on the common sink array with exponents
\(s,s,R,\ldots,R\), and the leftover exponent on 1, is valid since
\(2/s+(\ell-2)/R\le1\). Independence between sink blocks gives
\(\|V_h\|_s^{1/P_0}=\|u_h\|_s^{1/P}\) for centered h. The grid
identities give
\[
 \|u_h\|_2^{1/P}=\|J_h\|_{U(2,P)},\qquad
 \|u_h\|_4^{1/P}=\|J_h\|_{U(4,P)}.
\]
Interpolate between L2 and L4 with \(1/s=w/2+(1-w)/4\). The grid
triangle inequality for even dimensions gives
\[
 \|J_h\|_{U(4,P)}\le\|F_h\|_{U(4,P)}+\|D_h\|_{U(4,P)}
 \le2(1+\theta).
\]
Here G controls the first term by nonnegative-grid monotonicity; for the
second, \(\|D_h\|_{U(4,P)}=\|D_h\|_{L^P(X_h)}
=\|F_h\|_{U(1,P)}\le\|F_h\|_{U(R,P_0)}\). Likewise, every uncentered
F or D factor has the relevant grid cap \(1+\theta\). The triangle
inequality used here is the even-even grid seminorm result (FHKK, Lemma 2.5
and the sentence following its proof, [primary source](https://arxiv.org/html/2311.12248v5)); it applies because 4 and P are both even.

Failure of C on the two selected edges now bounds their product jointly:
\[
 \|J_i\|_{U(2,P)}^w\|J_j\|_{U(2,P)}^w
 \le(c_*k^{-2})^w.
\]
Consequently
\[
 \|H\|_{P_0}
 \le (1+\theta)^k[2(1+\theta)]^{2(1-w)}(c_*k^{-2})^w.
\]
Combining this with (C), \((1+\theta)^k<1.02\),
\([2(1+\theta)]^{2(1-w)}<2.01\), and \(C_{\rm tilt}<2\), each
actual signed summand satisfies the explicit bound
\[
 |\mathbb E QT|<5(\mathbb E Q)(c_*k^{-2})^w. \tag{D}
\]
There are at most \(k^2/2\) such summands. Since
\[
 k^{2-2w}=\exp\!\left(\frac{4\log k}{2\log(2k)+1}\right)<e^2,
\]
(D) implies
\[
 \sum_{i<j}|\mathbb E QT_{ij}|
 \le\frac52 e^2\sqrt{c_*}\,\mathbb E Q
 \le\frac14\mathbb E Q.
\]
This uses absolute values term by term, so no unproved cancellation or
orthogonality is being assumed.

Together with the good-row split, (B) gives
\[
 \Phi(\{1,\ldots,j\})\ge(9/16-1/4)\mathbb E Q
 = (5/16)\mathbb E Q
 \ge4^{-(j-1)},
\]
closing the induction. The use of R, P, and thresholds is simultaneous;
there is no assumption of absent outside witnesses or common source domains.

## 5. Handoff and formalization boundary

The graph-count input to the published-backend fallback is exactly the
finite-domain statement proved above: its sets \(A_i\) are allowed to be
different source domains, the binary edge kernels have means at least
\(\alpha_*\), and the split outcome is the normalized count
\(4^{-(k-1)}\) or one of D/G/C. The fallback correctly labels its result
conditional on the separately stated local-scale and edge-mean setup; it
uses the published Beker v2 Proposition 3.4 and Corollary 3.5, not the
unpublished relative sampler. This audit clears the two-moment graph-count
conditional, not every later Bohr/SSV hypothesis and not the unrestricted
square-root-order problem.

The Lean note `luna_conditioned_graph_pair.md` checks important algebraic
components (mixed-moment resampling, finite Hölder, actual term
factorization, tested grid caps, and the finite weighted signed inequality).
It does not formalize the graph induction just proved here. In particular,
the arbitrary-induced-set G upper count, heterogeneous deletion ratio,
Q-weighted bad-row union bound, and the numerical sum of all actual signed
terms remain conventional paper arguments, not Lean theorems. Its actual
recursive source-tuple development is homogeneous in the vertex type, even
though the mixed-moment interface itself admits heterogeneous types. No claim
that Lean proves the trichotomy or the fallback theorem follows from the
checked lemmas.
