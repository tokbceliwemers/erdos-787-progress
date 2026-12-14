# A common-frequency lemma for translates of one proper progression

Let \(S=[s]=\{1,\ldots,s\}\), let \(q\) be a prime with
\(2s<q<4s\), and view all target values in \([2,2s]\) in
\(\mathbb Z/q\mathbb Z\). This coordinate is wrap-free for sums of
distinct elements of \(S\).

Suppose a set of actual witness values \(W_1\subseteq[2,2s]\) is
contained in
\[
E\ \cup\ \bigcup_{j=1}^R(a_j+P),
\tag{1}
\]
where \(E\) is a residual set and \(P\) is a proper rank-\(d\)
progression in \(\mathbb Z/q\mathbb Z\):
\[
P=\left\{\sum_{i=1}^d n_i g_i:0\le n_i\le L_i\right\}.
\]
Assume \(R\ge1\), \(L_i\ge1\), and the exact numerical condition
\[
q>\prod_{i=1}^d\left\lceil100R d L_i\right\rceil.
\tag{2}
\]
Then there is a nonzero \(\xi\in\mathbb Z/q\mathbb Z\) such that
\(\xi P/q\) lies in an arc of radius \(1/(100R)\). Consequently there
is an independent subset of \(S\) of size
\[
\gg \frac{s}{R(|E|+1)}.
\tag{3}
\]
For \(R>s/8\), (3) follows from a singleton; below we prove it for
\(R\le s/8\), the nontrivial range.

## Simultaneous approximation and witness-free phase bins

Set \(H_i=\lceil100R d L_i\rceil\), \(H_*=\prod_i H_i\), and
\(\alpha_i=g_i/q\pmod1\). Partition \((\mathbb R/\mathbb Z)^d\)
into \(\prod_iH_i\) boxes with coordinate side lengths \(1/H_i\).
Among \(0,\alpha,\ldots,H_*\alpha\), two points lie in one box.
Their difference is an integer \(1\le\xi\le H_*<q\) satisfying
\[
\|\xi g_i/q\|_{\mathbb R/\mathbb Z}\le 1/H_i
\quad\text{for every }i.
\]
Thus \(\xi\ne0\pmod q\), and for every \(p_0\in P\),
\[
\|\xi p_0/q\|_{\mathbb R/\mathbb Z}
\le\sum_i L_i/H_i\le1/(100R).
\tag{4}
\]
Since \(q\) is prime, multiplication by \(\xi\) is a permutation.
Each translate \(a_j+P\) therefore maps into an arc
\(\mathcal A_j\) of length at most \(1/(50R)\). Let
\(\mathcal W=\bigcup_{j=1}^R\mathcal A_j\); its circular measure is
at most \(1/50\).

Put \(\delta=1/(100R)\), and let \(\mathcal F\) be the preimage under
\(\theta\mapsto2\theta\) of the \(2\delta\)-neighborhood of
\(\mathcal W\). Enlarging each of the \(R\) arcs by \(2\delta\) on
both sides gives
\[
|\mathcal F|\le R(1/(50R)+4\delta)=3/50.
\tag{5}
\]
The map \(x\mapsto2\xi x\) is injective modulo the odd prime \(q\).
The set \([s]\) therefore contributes \(s\) distinct \(q\)-grid
phases, of which at most
\[
\frac{3q}{50}+2R
\le \frac{6s}{25}+\frac{s}{4}<\frac{s}{2}
\tag{6}
\]
lie in \(\mathcal F\), using \(q<4s\), \(R\le s/8\), and the fact
that \(\mathcal F\) has at most \(2R\) component arcs. At least
\(s/2\) source points remain.

The complement of \(\mathcal F\) has at most \(2R\) components.
Partition each component into arcs of diameter at most \(\delta\).
There are at most \(1/\delta+2R\le102R\) bins in total, so one bin
contains at least \(s/(204R)\) source points. If \(x,y\) are in that
bin, their phases \(\xi x/q,\xi y/q\) are within \(\delta\) of one
another. Taking any reference phase \(\theta_0\) in the bin, the
phase of \(\xi(x+y)/q\) is within \(2\delta\) of \(2\theta_0\).
Because the bin lies outside \(\mathcal F\), this phase avoids
\(\mathcal W\). Hence \(x+y\) is in none of the covered translates
\(a_j+P\). The argument applies to distinct pairs as required.

For each \(e\in E\), the pairs \(x\ne y\) with \(x+y=e\) form a
matching. The union of these residual-conflict graphs has maximum
degree at most \(|E|\), so greedy pruning retains at least a
\(1/(|E|+1)\) fraction of the bin. Since any conflict target from
\(S\) lies in \(W_1\), (1) leaves no other edges. This proves (3).

## The first numerical and structural gaps under current FR input

Condition (2) is the exact gate for this Dirichlet proof. If
\(|P|=\prod_i(L_i+1)\), then
\[
\prod_i\lceil100R d L_i\rceil
\le (200R d)^d |P|.
\tag{7}
\]
Thus a convenient sufficient condition is
\[
\log q>\log|P|+d\log(200R d).
\tag{8}
\]
For the known Freiman--Ruzsa cover used in
luna_multistep_witness.md, the available bounds are
\[
R=\exp(O(\mathcal L_k)),\qquad d=O(\mathcal L_k),\qquad
|P|\le |U|\exp(O(\mathcal L_k)),
\quad
\mathcal L_k=\log(2k)\log\log(3k),
\tag{9}
\]
for a small-doubling witness part \(U\). These give only the sufficient
upper estimate
\[
\prod_i\lceil100R d L_i\rceil
\le |U|\exp(O(\mathcal L_k^2)).
\tag{10}
\]
In the rank-one setup \(q=\Theta(s)\). The compatible-witness
extraction supplies a selected part \(U\) of size at least
\(s/k^{O(1)}\), while it may be as large as \(O(s)\). Since \(R\)
translates cover \(U\), \(|P|\ge|U|/R\), so
\[
\frac q{|P|}\le\frac{qR}{|U|}
\le k^{O(1)}\exp(O(\mathcal L_k))
=\exp(O(\mathcal L_k)).
\]
But the required Dirichlet slack is
\[
\frac q{|P|}>(200R d)^d.
\tag{11}
\]
The FR parameter envelope allows \(R=\exp(\Theta(\mathcal L_k))\)
and \(d=\Theta(\mathcal L_k)\), for which the right side of (11) is
\(\exp(\Theta(\mathcal L_k^2))\), much larger than the available
\(\exp(O(\mathcal L_k))\) slack. This is a parameter profile
consistent with the stated cover estimates (for example, a cover near
its cardinality bound \(|U|\asymp R|P|\)); it is not a claim that every
actual cover attains the worst case. Therefore the known estimates do
not verify (2). The first unclosed numerical inequality is
\(q>\prod_i\lceil100R d L_i\rceil\), not the phase-bin or
residual-pruning step.

There is a prior structural issue as well. In the compatible-witness
reduction, Freiman--Ruzsa is applied to individual small-doubling
parts, not to all of \(W_1\) in one common progression. The proof
selects one part for many triangles; the rest of \(W_1\) would be
residual \(E\), with no small bound on \(|E|\). Covering the several
parts separately gives different progression generators; simultaneous
Dirichlet would then have to include all of them, with total rank
potentially \(k^{O(1)}\mathcal L_k\), rather than \(O(\mathcal L_k)\).

Finally, the small-\(W_2\) alternative from the Fourier dichotomy gives
a large single Fourier coefficient of \(1_{W_1}-p1_I\), not a
small-doubling cover of all \(W_1\), a common progression, or a small
residual. The one-part BSG extraction in the two-step argument does
not control the complement. No BSG-to-common-GAP or
small-\(|E|\) conclusion is established here. Thus (3) improves the
loss from \(2^R\) to \(O(R)\) under a strong common-chart and
Dirichlet-volume hypothesis, but the current small-\(W_2\) inputs do
not yet supply those hypotheses.

## Shifted small-body alternative

The preceding Dirichlet condition can be replaced by a volume condition
if one has a small additive body \(B\), rather than a single Fourier
character. Let \(q\) again be prime with \(2s<q<4s\), identify
\(S=[s]\) and all its pair sums with their residues, and let
\(W_{\rm cov}\subseteq\mathbb Z/q\mathbb Z\) be the covered witness
set. For any nonempty \(B\subseteq\mathbb Z/q\mathbb Z\), define a
shift \(x\) to be blocked if
\[
(2x+B+B)\cap W_{\rm cov}\ne\varnothing.
\]
Since \(2\) is invertible modulo \(q\), the blocked shifts are
precisely the elements of
\(\frac12(W_{\rm cov}-(B+B))\), so their number is exactly
\(|W_{\rm cov}-(B+B)|\). Moreover,
\[
\sum_{x\in\mathbb Z/q\mathbb Z}|(x+B)\cap S|=s|B|.
\]
If \(|W_{\rm cov}-(B+B)|\le s/2\), the blocked shifts contribute at
most \(s|B|/2\) to this sum, because each intersection has size at
most \(|B|\). Therefore some unblocked shift has
\[
|(x+B)\cap S|\ge \frac{s|B|}{2q}\ge |B|/8.
\tag{12}
\]
For an unblocked shift all pair sums from \((x+B)\cap S\) avoid
\(W_{\rm cov}\) modulo \(q\). Since the actual sums lie in
\([2,2s]\) and \(q>2s\), this is also exact avoidance of covered
integer witnesses. If \(W_1\subseteq W_{\rm cov}\cup E\), the
remaining conflict graph has maximum degree at most \(|E|\), so
greedy pruning yields an actual independent set of size
\[
\gg \frac{|B|}{|E|+1}.
\tag{13}
\]

Now suppose \(W_{\rm cov}\) is covered by \(R\) translates of a
proper rank-\(d\) box progression
\[
P=\left\{\sum_{i=1}^d n_i g_i:0\le n_i\le L_i\right\},
\qquad L_i\ge1.
\]
Take \(C_0=4\), set
\[
b_i=\left\lfloor\frac{L_i-1}{C_0d}\right\rfloor,\qquad
B=\left\{\sum_i m_i g_i:0\le m_i\le b_i\right\}\subseteq P.
\]
Then \(b_i+1\ge(L_i+1)/(2C_0d)\), whence
\[
|B|\ge |P|/(2C_0d)^d.
\tag{14}
\]
Also \(P-(B+B)\) is contained in the image of the coefficient box
\(\prod_i[-2b_i,L_i]\). Properness gives
\(|P|=\prod_i(L_i+1)\), and
\[
\begin{split}
|P-(B+B)|
&\le\prod_i(L_i+2b_i+1)\\
&\le |P|\prod_i\left(1+\frac{2}{C_0d}\right)
 \le e^{2/C_0}|P|<2|P|.
\end{split}
\tag{15}
\]
The middle product has \(d\) factors. Consequently, if
\[
R|P|\le s/4,
\tag{16}
\]
then
\[
|W_{\rm cov}-(B+B)|
\le R|P-(B+B)|\le s/2.
\]
Equations (12)--(16) give an actual independent subset of size
\[
\gg \frac{|P|}{(8d)^d(|E|+1)}.
\tag{17}
\]
Thus this shifted-body argument avoids the \((Rd)^d\) Dirichlet
condition: it asks for the substantially different condition that the
total cover volume \(R|P|\) be at most \(s/4\). It still pays the
\((O(d))^d\) small-body loss in the independent-set size.

## Mixed-growth consequence when \(W_1\) itself is small-doubling

There is a useful converse test on the actual first-witness set. Put
\(m=|W_1|>0\), \(\rho=k/m\), and take \(W_{\rm cov}=B=W_1\). If
\[
|W_1-(W_1+W_1)|_{\mathbb Z/q\mathbb Z}\le s/2,
\]
then (12) gives an independent subset of \(S\) of size at least
\(m/8\). In fact, if the blocked-shift count is \(b\), the same
averaging gives size at least \((s-b)m/q\). Hence if \(\rho<1/8\),
the inequality \(b\le(1-8\rho)s\) would give an independent set of
size at least \(2k>k\), impossible. Therefore
\[
|W_1-(W_1+W_1)|_{\mathbb Z/q\mathbb Z}
>(1-8\rho)s.
\tag{18}
\]
If \(W_1\) has ordinary integer doubling
\(|W_1+W_1|\le K|W_1|\), the Plünnecke--Ruzsa estimate
\(|2W_1-W_1|\le K^3|W_1|\) bounds the left side of (18) from above:
reducing integer sums modulo \(q\) can only decrease cardinality,
and negation identifies \(W_1-2W_1\) with \(2W_1-W_1\). Thus
\[
K\ge
\left(\frac{(1-8k/m)s}{m}\right)^{1/3}
\qquad\text{whenever }m>8k.
\tag{19}
\]
This is a mixed-growth obstruction: if the first-witness set is much
larger than a maximum independent set, it cannot simultaneously have
small doubling unless its density \(m/s\) is correspondingly large.

## What still fails for small \(W_2\)

The small-\(W_2\) alternative in the preceding Fourier dichotomy gives
a large Fourier coefficient, but does not imply either of the inputs
to the shifted-body lemma: a set \(B\) for which
\(|W_{\rm cov}-(B+B)|\le s/2\), or a common progression cover with
\(R|P|\le s/4\) and small residual \(E\). Even the BSG subset from a
two-step energy argument can leave an uncontrolled complement
\(E=W_1\setminus W_{\rm cov}\); pruning then costs \(|E|+1\).
The mixed-growth bound only says that if \(W_1\) itself is
K-doubling, then \(K\) must satisfy (19) when \(k/m\) is small. It
does not show that \(W_1\) is K-doubling, or that its structured
portion covers most of \(W_1\). The needed inverse step remains a
near-complete small-doubling cover of \(W_1\) (or another large \(B\)
with small \(W_1-(B+B)\)) with quantitative residual control. No
such conclusion follows from the single Fourier coefficient here.

For the known single-part FR parameters (9), the shifted-box condition
also remains open: they yield only
\[
R|P|\le |U|\exp(O(\mathcal L_k)),
\]
not the needed \(R|P|\le s/4\). With the available
\(s/k^{O(1)}\le |U|\le O(s)\), the parameter envelope permits this
upper estimate to be as large as
\(s\exp(O(\mathcal L_k))/k^{O(1)}\), which need not be below \(s/4\);
it gives no guarantee of the required quarter-volume bound. If the condition does hold, the body
loss in (17) is \((8d)^d=\exp(O(\mathcal L_k\log(2\mathcal L_k)))\)
for \(d=O(\mathcal L_k)\). Thus the shift method removes the
\((Rd)^d\) frequency gate, but its first unsupplied hypothesis is the
small total translated volume together with a residual \(E\) small
enough for (17) to exceed \(k\).

## Average residual pruning over shifts

The residual loss in (13) can be improved by counting residual edges
over all shifts before choosing the candidate. Keep the notation of
the shifted-body lemma and assume
\[
|W_{\rm cov}-(B+B)|\le s/4.
\tag{20}
\]
Let \(X_x=(x+B)\cap[s]\), and let \(v_x=|X_x|\). There are at most
\(s/4\) blocked shifts, and each has \(v_x\le|B|\). Since
\(\sum_xv_x=s|B|\), unblocked shifts carry at least
\(3s|B|/4\) total mass. Let \(\mathcal T\) be the unblocked shifts
with \(v_x\ge|B|/16\). The other shifts contribute at most
\(q|B|/16<s|B|/4\), because \(q<4s\). It follows that
\[
|\mathcal T|\ge s/2.
\tag{21}
\]

For a shift \(x\), let \(D_x\) be the number of ordered distinct pairs
\((y,z)\in X_x^2\) with \(y+z\in E\). For each ordered distinct
\((b,b')\in B^2\) and \(e\in E\), the equation
\[
2x+b+b'=e\pmod q
\]
has exactly one solution \(x\), since \(q\) is odd prime. Hence
\[
\sum_{x\in\mathbb Z/q\mathbb Z}D_x
\le |B|(|B|-1)|E|\le |B|^2|E|.
\tag{22}
\]
By (21)--(22), some \(x\in\mathcal T\) has
\[
v_x\ge |B|/16,\qquad
D_x\le 2|B|^2|E|/s.
\tag{23}
\]
The covered witnesses are absent from \(X_x+X_x\); every remaining
conflict is counted in \(D_x\). If \(e_x=D_x/2\) is the number of
unordered conflict edges, the Caro--Wei bound followed by Cauchy--Schwarz
gives
\[
\alpha(G_A[X_x])
\ge\frac{v_x^2}{2e_x+v_x}
=\frac{v_x^2}{D_x+v_x}
\gg \min\left\{|B|,\frac{s}{|E|+1}\right\}.
\tag{24}
\]
For example, substituting (23) bounds the denominator by
\(|B|+2|B|^2|E|/s\), while the numerator is at least
\(|B|^2/256\), which proves (24), including \(E=\varnothing\).
Thus an actual independent subset of this size survives, rather than
only \(|B|/(|E|+1)\).

For a cover by \(R\) translates of the proper box \(P\), use the same
small box \(B\) from (14)--(15). The sufficient volume hypothesis is
now
\[
R|P|\le s/8,
\tag{25}
\]
which implies (20). The resulting bound is
\[
M(A)\gg
\min\left\{\frac{|P|}{(8d)^d},\frac{s}{|E|+1}\right\}.
\tag{26}
\]
To force \(M(A)=k\) upward by this lemma, both entries in the minimum
must exceed a suitable constant multiple of \(k\). In particular it
suffices that
\[
|P|\gg k(8d)^d,\qquad |E|\le c\,s/k
\tag{27}
\]
for a sufficiently small absolute \(c>0\).

Together with (25), the first condition requires
\[
s\gg Rk(8d)^d.
\tag{28}
\]
For \(R=\exp(O(\mathcal L_k))\) and \(d=O(\mathcal L_k)\), this
scale is \(k\exp(O(\mathcal L_k\log(2\mathcal L_k)))\); it is not
itself an obstruction when \(s\) is much larger, but the required
common cover and volume upper bound still have to be proved.

This improves the inverse-gate residual allowance from the previous
max-degree estimate to \(|E|\lesssim s/k\), independently of
\(|B|\). It does not furnish (25) or (27) from small \(W_2\).
The known one-part FR output has only
\(R|P|\le |U|\exp(O(\mathcal L_k))\), not (25), and its selected
structured part does not bound \(E=W_1\setminus U\). The full
compatible-witness decomposition does make the residual outside all
its polynomially many pieces at most \(O(s/k^2)\), which meets the
new \(s/k\) allowance, but the pieces have different
progression generators; combining them into one proper box with
controlled total translated volume is unproved. In the regime
\(|W_1|\gtrsim s\log(2k)/k\), condition \(|E|\lesssim s/k\) also
requires covering all but an \(O(1/\log k)\) fraction of \(W_1\).
The single large Fourier coefficient from the small-\(W_2\) branch
does not supply this near-complete common-chart cover or its volume
bound. This is the remaining inverse step; no such implication is
claimed.
