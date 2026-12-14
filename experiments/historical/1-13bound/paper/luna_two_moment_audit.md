# Audit of the two-moment graph-count lemma

## Verdict

Section 1 of [conditioned_moment_configuration_bound.md](conditioned_moment_configuration_bound.md) is valid under its stated hypotheses, with the standard grid-norm facts in [Filmus–Hatami–Hosseini–Kelman, §2.2](https://arxiv.org/html/2311.12248v5): monotonicity in each grid parameter for nonnegative functions and the triangle inequality for even-even grid seminorms. There is no sign or non-integer Hölder gap. The constants can be fixed non-circularly: take a uniform absolute \(C_1\) valid for every \(C_0\ge1\), set \(C_2\) from it, choose \(C_0\) large enough for the bad-row union, then \(C_3\), and finally \(c_*\) small. The induction yields at least \(4^{-(k-1)}\), not merely a positive unspecified constant.

## Upper bound on induced-subset counts when G fails

Write \(m=\binom{k}{2}\) and \(A_*=\alpha_*^{-m}\). Because every edge mean is at most 1, \(0<\alpha_*\le1\). For any induced subgraph on at most \(k\) vertices, add its vertices in inherited order. At a sink with \(\ell\le k\) earlier neighbors,
\[
 T_0(\mathbf x)=\mathbb E_y\prod_{h=1}^{\ell}F_h(x_h,y).
\]
Since \(P_0=kP\) and both \(P_0,R\) are even, expand \(T_0^{P_0}\) using \(P_0\) independent sink copies and integrate each source variable separately. Then apply Hölder over the sink-copy array, with exponent \(R\) on each of at most \(k\) source factors:
\[
 \|T_0\|_{P_0}
 \le\prod_{h=1}^{\ell}\|F_h\|_{U(R,P_0)}
 \le(1+\theta)^k.
\]
The reciprocal Hölder exponents sum to \(\ell/R\le k/R<1\); put the remaining exponent on the constant function 1. For the old normalized edge product \(Q\), \(0\le Q\le A_*\), so
\[
 \mathbb E[QT_0]\le A_*^{1/P_0}(\mathbb E Q)^{1-1/P_0}(1+\theta)^k
 \le C_1\max(1,\mathbb E Q).
\]
Indeed \(P_0\asymp k^2L_*\), hence \(A_*^{1/P_0}=O(1)\), and \( (1+\theta)^k=O(1)\). Induction gives an upper bound \(C_1^k\), uniformly for every induced subset. This applies in particular after deleting one or two specified old source variables.

## Split count and row-degree measure

Suppose none of D, G, C holds and induct on the prefix size \(j\). Let \(Q\) be the old normalized product on the first \(j-1\) variables. Its mean satisfies
\[
 \mathbb E Q\ge4^{-(j-2)}.
\]
For \(X\) consisting of one or two specified old variables, write \(Q=Q_0Q_1\), where \(Q_0\) is the induced product after deleting \(X\). At most \(k\) old edges meet one source and at most \(2k\) meet two, so
\[
 Q_1\le\alpha_*^{-k}\quad(|X|=1),\qquad
 Q_1\le\alpha_*^{-2k}\quad(|X|=2).
\]
The upper bound just proved gives \(\mathbb E Q_0/\mathbb E Q\le C_2^k\), since \(\mathbb E Q_0\le C_1^k\) and \(\mathbb E Q\ge4^{-k}\).

For an incoming row \(h\), failure of D means \(\|D_h-1\|_P<1/(8k)\). Markov gives
\[
 \mathbb P(D_h<1-1/(4k))\le2^{-P}.
\]
For this one-source event \(E_h\), independence of \(Q_0\) and \(1_{E_h}\), followed by the pointwise bound on \(Q_1\), yields
\[
 \frac{\mathbb E[Q1_{E_h}]}{\mathbb E Q}
 \le\alpha_*^{-k}C_2^k2^{-P}.
\]
Thus the \(Q/\mathbb E Q\)-weighted measure of the union of bad rows is at most \(k\alpha_*^{-k}C_2^k2^{-P}<1/4\), after choosing \(C_0\) sufficiently large. This choice is uniform: \(L_*=\log(2/\alpha_*)\ge\log2\), \(P=2\lceil C_0 kL_*\rceil\), and the previously fixed \(C_2\) is absolute.

Off that union, all \(\ell\le k\) row degrees satisfy \(D_h\ge1-1/(4k)\). Bernoulli's inequality gives \(\prod_hD_h\ge(1-1/(4k))^k\ge3/4\). The weighted good mass is \(>3/4\), so the split count is
\[
 \mathbb E\!\left[Q\prod_hD_h\right]\ge(9/16)\mathbb E Q.
\]

## Telescoping and the conditioned Hölder estimate (4)

For each sink \(y\), the exact identity is
\[
 \mathbb E_y\prod_{h=1}^{\ell}F_h-\prod_{h=1}^{\ell}D_h
 =\sum_{1\le i<j'\le\ell}
 \mathbb E_y\!\left[J_iJ_{j'}\prod_{h<j',\,h\ne i}D_h
                                  \prod_{h>j'}F_h\right].
\]
To obtain it, first telescope \(\prod F-\prod D\) with one \(J_i\). The term where every later \(F_h\) is replaced by \(D_h\) averages to zero because \(\mathbb E_yJ_i(x_i,y)=0\). Telescope the remaining later-product difference; its terms supply the second centered factor \(J_{j'}\). The identity is also valid for \(\ell=0,1\), with an empty sum.

Fix one summand \(T(X,Z)\), where \(X=(x_i,x_{j'})\), and write \(Q=Q_0(Z)Q_1(X,Z)\). Let
\[
 U(Z)=\mathbb E_XQ_1(X,Z),\qquad
 H(Z)=(\mathbb E_X|T(X,Z)|^P)^{1/P}.
\]
Conditional weighted Hölder, using \(Q_1\le\alpha_*^{-2k}\), gives
\[
 |\mathbb E[QT]|
 \le\alpha_*^{-2k/P}\mathbb E_Z[W(Z)H(Z)],
 \qquad W=Q_0U^{1-1/P}.
\]
The powers in this step are exact:
\[
 \mathbb E_X Q_1|T|
 \le(\mathbb E_XQ_1)^{1-1/P}
       (\mathbb E_XQ_1|T|^P)^{1/P}
 \le\alpha_*^{-2k/P}U^{1-1/P}H.
\]
Also \(Q_0U\) is the conditional average of \(Q\), so Hölder in \(Z\) yields
\[
 \mathbb E_ZW
 \le(\mathbb E Q)^{1-1/P}(\mathbb E Q_0)^{1/P}
 \le C_2^{k/P}\mathbb E Q
 \le C_3\mathbb E Q.
\]
The factors in \(Q_0,Q_1\) partition the old edges. Since \(0<\alpha_*\le1\),
\[
 0\le W\le \alpha_*^{-e_0}\bigl(\alpha_*^{-e_1}\bigr)^{1-1/P}
       \le\alpha_*^{-m}=A_*,
\]
where \(e_0,e_1\) are their respective edge counts. With \(q_0=P_0/(P_0-1)\),
\[
 \|W\|_{q_0}\le A_*^{1/P_0}(\mathbb E W)^{1-1/P_0}
 \le A_*^{1/P_0}(C_3\mathbb E Q)^{1-1/P_0}
 \ll\mathbb E Q.
\]
For the last comparison, use \(\mathbb E Q\ge4^{-(j-2)}\) and
\[
 \frac{\log(A_*/\mathbb E Q)}{P_0}
 \le\frac{\binom{k}{2}\log(1/\alpha_*)+k\log4}{kP}=O(1).
\]
Likewise \(\alpha_*^{-2k/P}=O(1)\). Hölder with the conjugate exponents \(q_0\) and \(P_0\) now gives precisely
\[
 |\mathbb E[QT]|\ll(\mathbb E Q)\|H\|_{P_0}, \tag{4}
\]
with an absolute implied constant.

## Mixed moment and non-integer Hölder order

Because \(P\) is even and \(P_0=kP\),
\[
 \|H\|_{P_0}^{P_0}
 =\mathbb E_Z(\mathbb E_X T^P)^k.
\]
Expand using \(k\) independent copies \(X_b\) of \(X\), and \(P\) independent sink copies \(y_{b,a}\) within each block. For each centered factor \(J_h\), integration over its independent \(x_h\)-copy in each block gives
\[
 V_h=\prod_{b=1}^k u_h(y_{b,1},\ldots,y_{b,P}),\qquad
 u_h(\mathbf y)=\mathbb E_{x_h}\prod_{a=1}^P J_h(x_h,y_a).
\]
For an uncentered factor \(K_h\in\{F_h,D_h\}\), its old variable is shared across all blocks, giving
\[
 V_h=\mathbb E_{x_h}\prod_{b=1}^k\prod_{a=1}^P K_h(x_h,y_{b,a}).
\]
Fubini therefore gives the exact mixed-moment identity
\[
 \|H\|_{P_0}^{P_0}=\mathbb E_{\mathbf y}\prod_{h=1}^{\ell}V_h.
\]
The \(V_h\) may have signs for centered \(J_h\); apply Hölder to the absolute value.

Set \(s=2+1/\log(2k)\). Since
\[
 1-\frac2s=\frac1{2\log(2k)+1},\qquad
 \frac{\ell-2}{R}\le\frac1{10\log(2k)}
 \le1-\frac2s,
\]
Hölder with exponents \(s,s,R,\ldots,R\) is admissible; any remaining reciprocal weight goes on the constant 1. This is ordinary Hölder for real exponents \(s>2\), not a grid norm with a non-integer index.

For an uncentered factor, \(V_h\) is nonnegative. If \(K_h=F_h\), expansion of its \(R\)th moment uses the same \(P_0\) column variables in all \(R\) factors, and gives the exact identity
\[
 \|V_h\|_R^{1/P_0}=\|F_h\|_{U(R,P_0)}\le1+\theta.
\]
If \(K_h=D_h\), then \(V_h\) is constant in the column variables, and
\[
 \|V_h\|_R^{1/P_0}=\|D_h\|_{P_0}
 =\|F_h\|_{U(1,P_0)}
 \le\|F_h\|_{U(R,P_0)}\le1+\theta.
\]
The last inequality is monotonicity in the row parameter for the nonnegative function \(F_h\) ([FHHK, Corollary 2.6](https://arxiv.org/html/2311.12248v5)); monotonicity is not being applied to the signed centered factors.
For centered \(h\), independence across blocks gives
\[
 \|V_h\|_s^{1/P_0}=\|u_h\|_s^{1/P}.
\]
Let \(w\) be determined by \(1/s=w/2+(1-w)/4\). Since \(2<s<4\), \(0<w<1\). The even-even grid seminorm identities give
\[
 \|u_h\|_2^{1/P}=\|J_h\|_{U(2,P)},\qquad
 \|u_h\|_4^{1/P}=\|J_h\|_{U(4,P)}.
\]
Interpolation in \(L^p\), the triangle inequality for \(U(4,P)\), and G plus monotonicity imply
\[
 \|u_h\|_s^{1/P}
 \le\|J_h\|_{U(2,P)}^w\|J_h\|_{U(4,P)}^{1-w}
 \le\|J_h\|_{U(2,P)}^w(2(1+\theta))^{1-w}.
\]
Here \(\|D_h\|_P\le\|D_h\|_{P_0}\le1+\theta\), and \(R\ge4\), \(P_0\ge P\). Failure of C gives each centered norm \(<\sqrt{c_*}/k\). Thus
\[
 \|H\|_{P_0}\le
 (1+\theta)^{\ell-2}\bigl(2(1+\theta)\bigr)^{2(1-w)}
 (c_*k^{-2})^w
 \ll(c_*k^{-2})^w.
\]

For \(k\ge3\),
\[
 1-w=\frac{2}{2\log(2k)+1}\le\frac1{\log(2k)},\qquad w>\tfrac12.
\]
There are fewer than \(k^2\) summands in (3), so (4) bounds their total absolute contribution by
\[
 C k^2(c_*k^{-2})^w\,\mathbb E Q
 =C c_*^w k^{2(1-w)}\mathbb E Q
 \le C e^2 c_*^{1/2}\mathbb E Q.
\]
Choose \(c_*\) sufficiently small, after fixing the absolute constants above, to make this at most \(\frac14\mathbb E Q\).

Subtracting from the split count leaves at least \((9/16-1/4)\mathbb E Q=5\mathbb E Q/16\), hence at least \(\mathbb E Q/4\). Since \(\mathbb E Q\ge4^{-(j-2)}\),
\[
 \mathbb E\!\left[Q\,\mathbb E_y\prod_hF_h\right]
 \ge\frac14\,4^{-(j-2)}=4^{-(j-1)}.
\]
This closes the induction, including \(j=2\) where the centered sum is empty.

