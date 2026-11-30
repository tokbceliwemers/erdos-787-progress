# A direct target for the Erdős–Moser asymptotic problem

**Status: research target, not a theorem.** This note isolates a sufficient statement for closing the current polylogarithmic-versus-stretched-exponential gap and records why the known \(k\)-configuration route cannot reach it.

## 1. The sharp structural target

For a finite integer set \(A\), write
\[
  \alpha_A=\alpha(G_A),\qquad
  uv\in E(G_A)\iff u\ne v\ \text{and}\ u+v\in A.
\]
Define \(n_{\max}(k)=\max\{|A|:\alpha_A\le k\}\), with the direct one-sided implication \(n>n_{\max}(k)\Rightarrow g(n)\ge k+1\). No monotonicity or exact-inverse assertion is needed below.

The first target is
\[
\boxed{n_{\max}(k)\le \exp(O((\log k)^2)).} \tag{T}
\]
Together with Ruzsa's construction \(g(n)\le \exp(O(\sqrt{\log n}))\), (T) would give
\[
  g(n)=\exp(\Theta(\sqrt{\log n}))
\]
in the exponent-scale sense: for some positive constants \(c,C\),
\(\exp(c\sqrt{\log n})\le g(n)\le\exp(C\sqrt{\log n})\) for all sufficiently large \(n\). Indeed, if \(n_{\max}(k)\le e^{C_0(\log k)^2}\), choose \(k=\lfloor e^{c\sqrt{\log n}}\rfloor\) with \(C_0c^2<1\). Then \(n>n_{\max}(k)\), hence \(g(n)\ge k+1\).

The sharp-constant target would be
\[
  \log n_{\max}(k)\le
  \left(\frac{1}{8\log 2}+o(1)\right)(\log k)^2. \tag{T\(_{\rm sharp}\)}
\]
Ruzsa's construction gives the matching lower side for \(n_{\max}\) at this constant, equivalently the upper coefficient \(\sqrt{8\log 2}\) for \(\log g(n)/\sqrt{\log n}\). Thus (T) would settle the growth class; \(T_{\rm sharp}\) is the stronger constant problem.

## 2. A near-ambient theorem sufficient for (T)

It is enough to prove the following:

> For some absolute constants \(C_0,C_1>0\), whenever \(k\) is large and \(X\subseteq Y\subset\mathbb Z_{>0}\) satisfy
> \[
> |Y|\le(1+k^{-C_0})|X|,\qquad |X|\ge\exp(C_1(\log k)^2),
> \]
> there is a \(k\)-element \(B\subseteq X\) with
> \[
> (B\widehat{+}B)\cap Y=\varnothing.
> \]

Taking \(X=Y=A\) immediately gives (T). This is the same type of near-ambient interface used in Beker's Proposition 4.1, with a much smaller target threshold. The formulation also preserves the ambient-set bookkeeping needed by the existing prefix method. For positive hosts, sort elements decreasingly and grow nested prefixes by a factor \(Q\gg k^{C_0}(1+|S|)\), where \(S\) is the set of already selected points. At each stage remove \(Z_{i-1}\cup(Z_{i-1}-S)\) from the new prefix to form \(X_i\). Then \(|Z_i|/|X_i|\le1+k^{-C_0}\). New-new sums in the host lie in the current prefix by positivity and ordering; an old-new sum in the host would force the new point into the removed difference set. A block theorem therefore yields a global sum-avoiding set. For the growth-class conclusion, the simpler \(X=Y=A\) application already suffices.

## 3. What existing structure supplies—and what it does not

If \(\alpha_A\le k\), Turán's theorem applies to every induced vertex set \(U\subseteq A\):
\[
 e(G_A[U])\ge\frac{|U|(|U|-k)}{2k}.
\]
For \(U=A\), this gives many pairs whose sums lie in \(A\). The formalized energy consequence in proofs/GeometryAndCarriesStandalone.lean (the theorem energy_rigidity_from_small_alpha) is
\[
  E(A)\ge \frac{|A|(|A|-k)^2}{k^2},
\]
up to the exact integer normalization in the Lean statement. This is a strong additive-energy input and a plausible starting point for a direct structural proof of (T).

It is not enough to apply BSG/Freiman to one structured subset and then ignore the rest of \(A\): the target condition is relative to the whole ambient set. The near-ambient SSV argument explicitly tracks this pollution. Its multiplicative lemma only gives a large set \(Y_0\) for which \(2Y_0\cap U=\varnothing\), where \(2Y_0=\{2y:y\in Y_0\}\); it does not itself give pairwise sum-avoidance. The proof then finds a \(k\)-configuration whose pairwise midpoints lie in a structured subset of \(Y_0\), turning pair sums into elements of \(2Y_0\) and hence outside \(U\). This is the precise point where current methods require a large complete midpoint configuration.

Primary source: [Sudakov–Szemerédi–Vu, On a question of Erdős and Moser](https://people.math.ethz.ch/~sudakovb/erdos-moser.pdf), especially Theorem 1.2 and Sections 5–6. The current quantitative route replaces the published Beker threshold by a candidate \(k^{13}(\log k)^9\) configuration threshold, but its global \(1/13\) candidate remains conditional in paper/conditioned_moment_configuration_bound.md.

For the near-ambient statement itself, see Beker's [Proposition 4.1](https://arxiv.org/html/2501.10203v2), which currently requires \(|X|\ge\exp(k^{68+o(1)})\). The older SSV theorem is a related ingredient but has a different size ratio in its two-set formulation.

## 4. The configuration barrier and the required new ingredient

The known uniform \(k\)-configuration route cannot establish (T) at polynomial-in-\(k\) density. In a constant-density setting, random-Cayley constructions give \(k\)-configuration-free sets of size at least \(\exp(\Omega(k))\); thinning preserves configuration-freeness, so the same obstruction applies to every smaller density. Thus improving only the constants in a density theorem whose terminal conclusion is a full \(k\)-configuration cannot reach \(\exp(O((\log k)^2))\). This is a barrier to that route, not a proof that every method using some midpoint information must fail. Beker discusses this limitation in [the paper](https://arxiv.org/abs/2501.10203).

The new ingredient must exploit the sum-conflict graph directly, or find a weaker-than-complete midpoint pattern that still yields a \(k\)-vertex independent set. A precise first lemma to pursue is an ambient-stable structure dichotomy:

> Given \(X\subseteq Y\) with \(|Y|\le(1+k^{-C_0})|X|\), either there is a \(k\)-set \(B\subseteq X\) sum-avoiding with respect to \(Y\), or there is a large subset \(Y'\subseteq Y\) whose additive structure can be exploited while retaining control of every sum landing in \(Y\setminus Y'\).

The size target for the second outcome is roughly \(|Y'|\ge\exp(c(\log k)^2)\) with structural complexity polynomial in \(k\). A BSG subset of size merely \(|Y|/k^{O(1)}\) is not sufficient unless the ambient-witness loss is tracked at the same time.

## 5. Proof and disproof criteria

- **Prove square-root order:** prove (T), preferably via the ambient-stable dichotomy above. The Ruzsa upper construction supplies the matching upper exponent.
- **Disprove square-root order:** construct \(A_k\) with \(\alpha(G_{A_k})\le k\) and \(\log|A_k|/(\log k)^2\to\infty\). Then \(\log\alpha(G_{A_k})=o(\sqrt{\log|A_k|})\), contradicting a universal square-root lower bound.
- **Prove the sharp coefficient:** establish \(T_{\rm sharp}\), accounting for all \(k\) and exact host sizes. This would match the Ruzsa coefficient.
- **Disprove sharpness of Ruzsa's coefficient:** find \(A_j\) with
  \[
  \limsup_j\frac{\log\alpha(G_{A_j})}{\sqrt{\log|A_j|}}<\sqrt{8\log2}.
  \]

The immediate research task is therefore not another optimization of the configuration exponent. It is to prove or refute the ambient-stable structure dichotomy at the \(\exp(O((\log k)^2))\) scale.

## 6. Constant calibration of the target threshold

Ruzsa's extremal family has
\[
\log |A_k|=\left(\frac{1}{8\log 2}+o(1)\right)(\log k)^2,
\qquad \alpha(G_{A_k})\le k.
\]
Therefore the near-ambient theorem in Section 2 cannot hold with any fixed
\(C_1<1/(8\log 2)\): for $X=Y=A_k$, its hypotheses would hold while its
conclusion would contradict $\alpha(G_{A_k})\le k$.

Conversely, if one proves the theorem for every $C_1>1/(8\log 2)$, then
for each $\varepsilon>0$, choose
\[
k=\left\lfloor\exp\left((\sqrt{8\log 2}-\varepsilon)\sqrt{\log n}\right)\right\rfloor.
\]
For sufficiently large $n$, the theorem applies to every $n$-element
host $A$ with $X=Y=A$, and its $k$-set conclusion gives
\[
\log g(n)\ge(\sqrt{8\log 2}-\varepsilon+o(1))\sqrt{\log n}.
\]
Thus a sharp near-ambient threshold would match Ruzsa's leading coefficient;
a merely unspecified $C_1>1/(8\log2)$ already proves the square-root
order.

## 7. Exact inverse-profile equivalence (without assuming monotonicity of \(g\))

The maximum-host profile is monotone in its argument, even though \(g(n)\)
need not be. The two profiles encode the same asymptotic exponent. Put
\[
 \Lambda:=\limsup_{k\to\infty}
       \frac{\log n_{\max}(k)}{(\log k)^2},\qquad
 L:=\liminf_{n\to\infty}
       \frac{\log g(n)}{\sqrt{\log n}}.
\]
The known lower bound \(g(n)\to\infty\) and Ruzsa's construction
\(n_{\max}(k)\ge\exp(c(\log k)^2)\) ensure the relevant size parameters
diverge. Then, with extended-real conventions,
\[
                         L=\Lambda^{-1/2}.
\tag{22}
\]

For the lower inequality when \(\Lambda<\infty\), take a host attaining
\(g(n)\). It has size \(n\) and independence number \(g(n)\), so
\(n\le n_{\max}(g(n))\). For any
\(\varepsilon>0\), eventually
\[
\log n_{\max}(k)\le(\Lambda+\varepsilon)(\log k)^2.
\]
As \(g(n)\to\infty\), substituting \(k=g(n)\) yields
\[
\frac{\log g(n)}{\sqrt{\log n}}
\ge (\Lambda+\varepsilon)^{-1/2}
\]
for all sufficiently large \(n\). Letting \(\varepsilon\downarrow0\) gives
\(L\ge\Lambda^{-1/2}\).

For the reverse inequality when \(0<\Lambda<\infty\), choose \(k_j\to\infty\)
with
\[
\frac{\log n_{\max}(k_j)}{(\log k_j)^2}\longrightarrow\Lambda.
\]
The maximum is attained: the possible host sizes are integers and are bounded
for each fixed \(k\) by the known finiteness theorem. Choose a maximizing host
\(A_j\), and put \(n_j=n_{\max}(k_j)\). Then \(g(n_j)\le k_j\), while
\(n_j\to\infty\) by Ruzsa's lower construction for \(n_{\max}\). Hence
\[
L\le\liminf_j\frac{\log g(n_j)}{\sqrt{\log n_j}}
\le\lim_j\frac{\log k_j}{\sqrt{\log n_{\max}(k_j)}}
=\Lambda^{-1/2}.
\]
If \(\Lambda=0\), the first inequality with every \(\varepsilon>0\) gives
\(L=\infty\). If \(\Lambda=\infty\), choose a sequence with
\(\log n_{\max}(k_j)/(\log k_j)^2\to\infty\); the maximizing hosts have
sizes tending to infinity by Ruzsa's lower construction, and the same
comparison gives \(L=0\). No step assumes that every size below
\(n_{\max}(k)\) is attainable with independence at most \(k\); in particular,
the example in Section 1.2 causes no inverse-function gap.

Consequences:

* The square-root lower-bound order \(g(n)\ge\exp(c\sqrt{\log n})\) for some
  \(c>0\) is equivalent to
  \(n_{\max}(k)\le\exp(O((\log k)^2))\); this is not merely a sufficient
  reduction.
* Ruzsa gives \(\Lambda\ge1/(8\log2)\) and \(L\le\sqrt{8\log2}\).
  Proving the matching upper bound
  \(\Lambda\le1/(8\log2)\) is equivalent to proving
  \(L\ge\sqrt{8\log2}\), and would therefore settle the leading coefficient
  as well as the growth class.
* Disproving square-root order is equivalent to constructing hosts, with
  \(\alpha(G_{A_j})\to\infty\), for which
  \(\log|A_j|/(\log\alpha(G_{A_j}))^2\to\infty\), i.e. making
  \(\Lambda=\infty\). Such a counterexample family need not have
  independence numbers at every integer \(k\).


## 8. The same inverse law at any fixed stretched-log exponent

For a fixed \(\beta>0\), define
\[
 \Lambda_\beta:=\limsup_{k\to\infty}
   \frac{\log n_{\max}(k)}{(\log k)^{1/\beta}},
 \qquad
 L_\beta:=\liminf_{n\to\infty}
   \frac{\log g(n)}{(\log n)^\beta}.
\]
The same argument proves
\[
                         L_\beta=\Lambda_\beta^{-\beta}
\tag{23}
\]
with extended-real conventions. Indeed \(n\le n_{\max}(g(n))\) gives the
lower inequality whenever \(\Lambda_\beta<\infty\); maximizing hosts along a
subsequence realizing \(\Lambda_\beta\) give the reverse inequality. If
\(\Lambda_\beta=0\), the first comparison forces \(L_\beta=\infty\), and if
\(\Lambda_\beta=\infty\), the maximizing-host sequence forces \(L_\beta=0\).
Ruzsa's lower construction ensures the sizes on that sequence diverge, and
the known \(g(n)\to\infty\) handles the substitution \(k=g(n)\).

Thus, for each fixed \(\beta\), the assertion
\(g(n)\ge\exp(c(\log n)^\beta)\) for some \(c>0\) and all large \(n\) is
equivalent to
\(n_{\max}(k)\le\exp(C(\log k)^{1/\beta})\) for some \(C<\infty\) and all
large \(k\). At \(\beta=1/2\), this is the square-root target (T). Ruzsa's
construction gives \(\Lambda_\beta=\infty\) for every \(\beta>1/2\), so
\(L_\beta=0\) there; no lower bound with a larger stretched-log exponent
can hold. For positive stretched-log exponents, the unresolved candidate
range is consequently \(0<\beta\le1/2\); the endpoint \(\beta=1/2\) is
equivalent to the quasipolynomial bound (T). This profile identity does not
assert a matching upper bound for any \(\beta<1/2\), and the polylogarithmic
possibility remains open as well.
