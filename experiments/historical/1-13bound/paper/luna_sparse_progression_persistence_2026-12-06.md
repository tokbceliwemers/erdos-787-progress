# Energy dichotomy for dense progression traces

**Date:** 2026-12-06. This note proves a one-step persistence/compression
bridge for dense but holey progressions in a full-successor chain. It does
not claim a square-root-order bound: repeated structured compressions still
cost \(\exp(O(K))\) in the worst case, and a coherent span update remains
unproved.

## Setup and notation

Use the scalar full-successor notation
\[
S_{i+1}=A\cap(S_i\mathbin{\hat+}S_i),\qquad
S_i\mathbin{\hat+}S_i=\{x+y:x,y\in S_i,\ x\ne y\}.
\]
Let \(\alpha_i\) be the independence number of the conflict graph on \(S_i\),
with an edge \(xy\) exactly when \(x+y\in A\); put
\(K=\sum_i\alpha_i\). Full-successor is essential: every host sum from the
current source pair is in \(S_{i+1}\).

Let \(P=\{a+dt:0\le t<L\}\subset\mathbb Z\), \(d\ne0\), be an AP and
\(X=S_i\cap P\), \(m=|X|\). Define the selected pair-sum set
\[
Y=\{x+y:x,y\in X,\ x\ne y,\ x+y\in S_{i+1}\}\subseteq P+P.
\]
In the guarded midpoint presentation, the normalized target is \((x+y)/2\).
Label that target by twice its normalized value, \(x+y\). This is injective,
and the actual graph induced on all \(X\) has independence number at most
\(\alpha_i\); its edges are exactly the allowed pair sums, which are
automatically even in this midpoint interpretation. Thus the proof applies
to all of \(X\), with no parity split or loss of source mass.

Write the ordered additive energy
\[
E(X)=|\{(x_1,x_2,x_3,x_4)\in X^4:x_1+x_2=x_3+x_4\}|.
\]

## One-step interval-energy dichotomy

**Lemma.** If \(m\ge2\alpha_i\), then
\[
|Y|\ge \frac{m^4}{16\alpha_i^2 E(X)}. \tag{1}
\]
Consequently, for every fixed \(C_0\ge1\):

1. If \(E(X)\le C_0m^4/L\), then
   \[
   |Y|\ge \frac{L}{16C_0\alpha_i^2}. \tag{2}
   \]
   Thus \(Y\) has density at least \(1/(32C_0\alpha_i^2)\) in the
   \(2L-1\)-point AP \(P+P\).

2. If \(m/L\ge K^{-c}\) and
   \(E(X)>C_0m^4/L\), then \(X\) has a subset \(X'\) of polynomial
   relative size and polynomial doubling:
   \[
   |X'|\ge K^{-O(c)}m,\qquad
   |X'+X'|\le K^{O(c)}|X'|. \tag{3}
   \]
   If \(|X'|\ge2\alpha_i\), its selected successor set
   \[
   Y'=\{x+y:x,y\in X',\ x\ne y,\ x+y\in S_{i+1}\}
   \]
   satisfies
   \[
   |Y'|\ge |X'|/(2\alpha_i),\qquad
   Y'\subseteq Q:=X'+X',\qquad
   \frac{|Y'|}{|Q|}\ge K^{-1-O(c)}. \tag{4}
   \]
   The finite additive span \(Q\) has polynomial doubling as well.

Here the hidden exponents are absolute multiples of \(c\); constants may
depend on the fixed energy constant \(C_0\).

**Proof.** The graph induced on \(X\) has independence number at most
\(\alpha_i\). Turán's bound gives
\[
e(X)\ge \frac{m(m/\alpha_i-1)}2\ge\frac{m^2}{4\alpha_i}.
\]
For each \(z\), let \(r_z\) count unordered distinct pairs from \(X\) with
sum \(z\) that are selected host edges. Then \(\sum_zr_z=e(X)\), the support
of \(r_z\) is exactly \(Y\), and \(\sum_zr_z^2\le E(X)\). Cauchy gives
\(e(X)^2\le |Y|E(X)\), proving (1). Substituting the low-energy hypothesis
gives (2).

For the high-energy alternative, put \(\eta=E(X)/m^3\). The density
hypothesis yields \(\eta>C_0m/L\ge C_0K^{-c}\). The
Balog--Szemerédi--Gowers theorem gives \(X'\subseteq X\) with
\(|X'|\ge c_1\eta^{c_2}m\) and
\(|X'+X'|\le c_3\eta^{-c_2}|X'|\), which is (3). Apply Turán to the actual
graph induced on \(X'\). A fixed sum has at most \(|X'|/2\) unordered
distinct representations, so \(Y'\) has at least
\(|X'|/(2\alpha_i)\) labels. Since \(|Q|\le K^{O(c)}|X'|\), (4) follows.
The Plünnecke--Ruzsa inequality gives
\[
|Q+Q|=|4X'|\le K^{O(c)}|X'|\le K^{O(c)}|Q|,
\]
so \(Q\) is a small-doubling additive span. See the
[Plünnecke--Ruzsa bound](https://web.williams.edu/Mathematics/lg5/APM461/LS06.pdf#page=2).
\(\square\)

The upper bound (1) is exact energy bookkeeping: if only a few target labels
are present, the many Turán edges must concentrate on repeated pair sums.
The high-energy branch therefore supplies a structured source subset rather
than merely another \(|S_{i+1}|\ge m/K\) estimate.

## A mass-drop lock charged to the local budget

The high-energy conclusion can be made independent of the density \(m/L\)
when the target loses mass. This part applies to any finite tracked subset
\(X\); an AP is needed only for the low-energy interval-density conclusion.

**Corollary.** For any finite tracked subset \(X\), if \(m\ge2\alpha_i\) and
\(|Y|<m/2\), then there are absolute \(c,C>0\) and \(X'\subseteq X\) such that
\[
|X'|\ge c\,\alpha_i^{-C}m,\qquad
|X'+X'|\le C\,\alpha_i^C|X'|.
\]
If \(m\ge C_*\alpha_i^{C_*+1}\) for a sufficiently large absolute \(C_*\),
the BSG subset satisfies \(|X'|\ge2\alpha_i\). Its successor labels then
occupy at least a \(c\alpha_i^{-C}\) fraction of the additive span
\(Q=X'+X'\), and carry at least \(c\,m\alpha_i^{-C}\) actual successor
points. If this size threshold fails, stop: the tracked mass is already
polynomially bounded by the current \(\alpha_i\).

Indeed, (1)'s proof before dividing by energy gives
\[
E(X)\ge e(X)^2/|Y|>m^3/(8\alpha_i^2).
\]
BSG now has parameter depending only polynomially on \(\alpha_i\), not on
the ambient AP density. The same Turán and representation-count argument
then proves the claim.

Thus each individual transition has a strict alternative:
- either it retains at least half the current AP mass in the full successor,
- or a polynomial fraction (with exponent depending only on that layer's
  \(\alpha_i\)) moves into an exact small-doubling span whose next layer has
  polynomial density.

Let \(J\) be the transitions where the successor mass is below half and use
the structured branch there; at the other transitions the mass factor is at
least \(1/2\). Continue only while the current tracked mass, and the BSG
subset whenever used, meet the required \(m\ge2\alpha_i\) condition; if a
threshold \(m\ge C_*\alpha_i^{C_*+1}\) fails, stop with mass polynomially
bounded by that layer budget. After \(t\le T\) eligible transitions, the
tracked mass is therefore at least
\[
m_0\,2^{-(t-|J|)}\prod_{i\in J}c(2\alpha_i)^{-C}.
\]
The total loss factor is at most
\[
2^T\prod_{i\in J}(2\alpha_i)^C
 =\exp\!\left(O\!\left(T+\sum_{i\in J}\log(2\alpha_i)\right)\right)
 \le \exp(O(K)), \tag{5}
\]
since \(T+1\le K\) and \(\log(2\alpha_i)=O(\alpha_i)\). This is a genuine
amortized charge to the total \(\sum_i\alpha_i\) budget, but not a
multi-step improvement over the simple per-step Turán transfer
\(|Y|\ge m/(2\alpha_i)\): its cumulative loss is only bounded by
\(\exp(O(K))\), not polynomial in \(K\).

## Exact limitation

The low-energy branch gives a stronger density reset than the mass-drop
corollary: whenever \(E(X)\ll m^4/L\), (2) gives
\(|Y|\gg L/\alpha_i^2\), independent of the original density \(m/L\).
If \(m/L\ge K^{-c}\), the high-energy branch also gives a polynomial-size
small-doubling core and a polynomially dense successor inside its sumset.

What remains missing for a many-transition result is a *coherent chart
update*. The span \(Q=X'+X'\) need not be an AP, and the next actual layer
may occupy a dense subset of \(Q\) whose new pair sums leave \(Q\). Reapplying
the interval lemma after an arbitrary re-embedding can lose the actual host
relations. The certified cumulative loss (5) is \(\exp(O(K))\), not
\(K^{-O(1)}\) or \(\exp(O(\log^2K))\). Therefore this bridge does not prove
polynomial-fraction persistence through an arbitrary long run, nor does it
falsify it; it identifies the required interface: an exact additive-span
transition with controlled local budget and a coherent successor chart.

