# Hilbert cubes in missing midpoint sets with source holes

## Result

Let \(I=\{0,1,\ldots,N-1\}\), let \(X=I\setminus H\) be a source, and
let \(T\subseteq I\) be the set of present target labels, and write
\(D=I\setminus T\). Assume there are no \(d=\kappa+1\)
distinct points \(y_1,\ldots,y_d\in X\) such that all pairwise midpoint
coordinates \((y_i+y_j)/2\) lie in \(D\), where \(\kappa\ge1\) is an
integer. Then
\[
 |D|\le C_d (|H|+1)^{1/2^d}N^{1-1/2^d}.               \tag{1}
\]
Here \(C_d\) depends only on \(d\). The endpoints used in the proof are
not required to lie in \(D\); only their pairwise midpoints do. Source
holes are handled by charging bad doubled endpoints.

In an affine ambient chart, the condition follows from \(M(A)\le\kappa\)
provided every \(\phi(u)\), \(u\in X\), is an actual source point and
\(\phi(D)\cap A=\varnothing\) at the target valuation: a forbidden tuple
would be an independent set of \(d\) actual source endpoints. No assertion
is made about pairs whose midpoint lies outside the tested coordinate
window; the cube construction below puts every tested midpoint inside it.

Thus a nearly full one-dimensional source forces a power-saving number
of missing midpoint labels. The same argument on parallel lines gives a
fixed-rank progression-box version. For a common near-full slice carried
through several layers, (1) gives an explicit recurrence for the holes.
It does not control a stage whose source is genuinely sparse in its
coordinate window, and therefore does not resolve arbitrary top bands.

## The coordinate equation and the cube implication

Take an affine arithmetic progression
\[
 \phi(I)=a+\Delta I
\]
in a torsion-free abelian group, with the source \(X\subseteq I\) in these
coordinates and \(\Delta\) chosen so every \(\phi(u)\), \(u\in X\), lies
in the chosen source phase. In the integer top-band setting, one may take
\(\Delta\in4\mathbb Z\) for a fixed odd mod-\(4\) phase. The affine map
preserves the exact midpoint equation
\[
 \phi(x+2h_i)+\phi(x+2h_j)
       =2\phi(x+h_i+h_j).                               \tag{2}
\]
If the slice is at valuation \(v\), the corresponding ambient sum is
\(2^v\phi(x+2h_i)+2^v\phi(x+2h_j)
 =2^{v+1}\phi(x+h_i+h_j)\).
The coordinate window is assumed to contain every point
\(\phi(x+h_i+h_j)\) constructed below, and \(T\) is the pullback of
the actual host witnesses in that window. Therefore a point in
\(D=I\setminus T\) is a genuinely missing ambient witness for (2).

Suppose \(D\) contains a cube base \(x\) and distinct nonzero shifts
\(h_1,\ldots,h_d\) such that
\[
 x+\sum_{i\in J}h_i\in D\qquad
 \text{for every }J\subseteq\{1,\ldots,d\}.             \tag{3}
\]
For each \(i\), set \(y_i=x+2h_i\). If every \(y_i\in X\), then the
\(d\) distinct endpoints \(\phi(y_i)\) have pairwise midpoint
\(\phi(x+h_i+h_j)\in\phi(D)\), so none of those pairwise midpoints is in
the host. This contradicts the cube-free hypothesis (and, in the ambient
application, contradicts \(M(A)\le\kappa=d-1\)).

The distinction from a configuration contained in \(D\) is important:
the cube vertices in (3) only certify missing midpoint labels. The
endpoints \(x+2h_i\) are checked separately against the source \(X\).

## A quantitative popular-difference cube lemma

We use only iterated intersections of popular differences. If
\(A\subseteq J\) is a finite set with \(a=|A|\), and \(J\) is an integer
interval of length \(L\), then
\[
 \sum_{h=1}^{L}|A\cap(A-h)|=\binom a2.                  \tag{4}
\]
After excluding \(s\) previously used shifts, the sum decreases by at
most \(sa\), since each individual intersection has size at most \(a\).
Consequently, when \(a\ge4d+2\), there is a new positive shift \(h\)
such that
\[
 |A\cap(A-h)|\ge \frac{a^2}{4L}.                        \tag{5}
\]
Iterate this with \(A_0\subseteq J\) and
\[
 A_{s+1}=A_s\cap(A_s-h_{s+1}).
\]
Then every \(x\in A_s\) satisfies all \(2^s\) cube conditions for
\(h_1,\ldots,h_s\), and, while the displayed size condition holds,
\[
 |A_s|\ge
 4^{-(2^s-1)}\,\frac{|A_0|^{2^s}}{L^{2^s-1}}.           \tag{6}
\]
The shifts are positive and pairwise distinct. If the iteration hits
\(|A_s|<4d+2\), the earlier instances of (5) instead give
\[
 |A_0|\le C_d L^{1-1/2^d}.                              \tag{7}
\]
Equations (6)–(7) are the only cube-existence input.

## Proof of the hole-sensitive bound

For an interval \(J=[a,b]\cap\mathbb Z\), the full endpoint range from a
cube based in \(J\) with singleton vertices \(x+h_i\in J\) is
\[
 2J-J=[2a-b,\,2b-a]\cap\mathbb Z.
\]
The case \(N=1\) is immediate, so assume \(N\ge2\). Use a dyadic Whitney
partition of \(I\): keep the two endpoint
singletons, and for each scale \(L=1,2,4,\ldots\), partition the points
whose distance to the nearer endpoint of \(I\) lies in \([L,2L)\) into
the left and right intervals, each of length at most \(L\). Truncate the
last scale at the midpoint. Each nonsingleton piece \(J=[a,b]\) then
satisfies \(a\ge L\), \(N-1-b\ge L\), and \(b-a\le L-1\); hence
\[
 0\le 2a-b,\qquad 2b-a\le N-1,
\]
so \(2J-J\subseteq I\). There are at most two such intervals at each
scale, and therefore
\[
 \sum_J |J|^{1-\epsilon}\le C_\epsilon N^{1-\epsilon},
 \qquad \epsilon=2^{-d}.                               \tag{12}
\]

Fix one piece \(J\) of length \(L\), and start the cube iteration with
\(A_0=D\cap J\). For any final cube base \(x\), each singleton cube
vertex \(x+h_i\) is also in \(D\cap J\); thus
\(x+2h_i=2(x+h_i)-x\in2J-J\subseteq I\). For a fixed \(h_i\), at most
\(|H|\) bases \(x\) have \(x+2h_i\in H\), by injectivity of translation.
So at most \(d|H|\) final bases have any doubled endpoint missing from
\(X\). If the cube-base set has more than \(d|H|\) elements, one base
produces \(d\) actual source endpoints whose pairwise midpoints all lie in
\(D\), contradicting the cube-free hypothesis (and, in the ambient
application, contradicting \(M(A)\le\kappa=d-1\)). Otherwise (6) yields
\[
 |D\cap J|\le C_d(|H|+1)^\epsilon L^{1-\epsilon}.
\]
If the iteration stops early, (7) gives the same estimate after enlarging
\(C_d\). Summing over the Whitney pieces and using (12) proves (1).

No endpoint was presumed to be in \(D\). All \(d|H|\) possible failures
of source membership were explicitly charged.

## Fixed-rank progression boxes

Let \(Q=\prod_{\ell=1}^r[0,N_\ell-1]\cap\mathbb Z^r\) be a proper
coordinate box of volume \(N_Q=\prod_\ell N_\ell\), and suppose the
source is \(Q\setminus H\). The affine coordinate map into the ambient
host is assumed to be injective on the box and to preserve the midpoint
equations for all tested pairs; in particular, a point missing from the
actual target in the box is a missing ambient witness.

Take a longest coordinate side of length \(L=\max_\ell N_\ell\), and
partition \(Q\) into \(P=N_Q/L\) parallel lines. On each line \(\lambda\),
let \(H_\lambda\) and \(D_\lambda\) be its source holes and missing
target points. A pair of points on the line has its midpoint on that
same line, so no off-line target can witness such a pair. Applying (1)
line-by-line and using concavity of \(x^{1/2^d}\) gives
\[
 \begin{aligned}
 |D|
 &\le C_d L^{1-\epsilon}
       \sum_\lambda (|H_\lambda|+1)^\epsilon\\
 &\le C_d L^{1-\epsilon}P^{1-\epsilon}(|H|+P)^\epsilon\\
 &= C_d N_Q^{1-\epsilon}(|H|+P)^\epsilon,
 \qquad \epsilon=2^{-d}.                                \tag{8}
 \end{aligned}
\]
For fixed rank \(r\), \(P\le N_Q^{1-1/r}\). In particular, if
\(|H|\le N_Q^{1-\sigma}\) for some fixed \(\sigma>0\), then
\[
 |D|\le C_{d,r,\sigma}
 N_Q^{\,1-2^{-d}\min(\sigma,1/r)}.                      \tag{9}
\]
This is a genuine power saving for a source that is dense in a
fixed-rank proper box. The coordinate/properness hypothesis is essential:
the cube equation (2) must pull back to the actual ambient midpoint
equation, not merely to a formal relation in an unverified chart.

## Cumulative consequence for a common near-full slice

Suppose the same proper box \(Q\) of size \(N_Q\) is used through
consecutive top-band valuations, and the ambient host has \(M(A)\le\kappa\)
for a fixed \(\kappa\). At each stage take the
actual same-phase source slice \(X_i=Q\setminus H_i\), and let
\(T_{i+1}=X_{i+1}\) be the actual next-layer points in this same coordinate
box and phase. Thus the missing target set at stage \(i\) has size
\(|D_i|=|H_{i+1}|\). Equation (8) gives
\[
 |H_{i+1}|
 \le C_d N_Q^{1-\epsilon}(|H_i|+P)^\epsilon,
 \qquad \epsilon=2^{-(\kappa+1)}.                        \tag{10}
\]
Writing \(q_i=|H_i|+P+1\) and enlarging the constant,
\[
 \frac{q_{i+s}}{N_Q}
 \le C_\kappa
 \left(\frac{q_i}{N_Q}\right)^{\epsilon^s}.              \tag{11}
\]
For fixed progression rank, \(q_i/N_Q\le O(N_Q^{-1/r})\) when the source
starts full. Hence for every fixed depth \(s\),
\[
 |H_{i+s}|/N_Q\le C_{\kappa,r,s}N_Q^{-\epsilon^s/r}=o(1).
\]
So a moderate constant-factor loss cannot immediately follow a
near-full slice in this common-chart regime: the actual next layer must
still occupy \(1-o(1)\) of the same box. The estimate certifies this
uniformly for fixed depth; as \(s\) grows, the exponent \(\epsilon^s/r\)
decays to zero. If the chain ends with an empty target in \(Q\), (10)
forces the terminal source to have \(|H_t|+P\ge c_\kappa N_Q\). Starting
from a full slice, (11) permits this only after at least
\[
 t\ge
 \frac{\log\log N_Q-O_{\kappa,r}(1)}
      {\log(1/\epsilon)}.
\]
This is a lower bound on the length needed to escape near-fullness, not an
upper bound on the run length. The estimate gives no useful near-full
guarantee at arbitrary depth depending on \(N_Q\), and does not bound a
later transition after a slice has become sparse.

For each stage, the missing-cube condition is inherited from the ambient
bound \(M(A)\le\kappa\); the proof uses no assumption that witnesses
outside the current coordinate box are absent. The recurrence certifies
near-fullness only at fixed depth and supplies no upper bound on total run
length.

In this same-phase recurrence, the relevant cubes use endpoints with
coordinates \(x+2h_i\), all of one coordinate parity. Their pairwise
midpoint coordinates \(x+h_i+h_j\) therefore lie in the displayed
same-phase chart. Other target phases cannot replace a missing point at
that exact ambient value; this is why taking \(T_{i+1}\) to be the
same-phase slice is valid for the cube argument.

## Ruzsa calibration

The long dense shell run in the standard Ruzsa ball tower is compatible
with this lemma. For the `ruzsaIntSet` parameters \(r=4^d\), every ball
\(B_s\) with \(s\ge r/2\) contains the common full cube
\([-a_d,a_d]^d\), where \(a_d=\lfloor\sqrt{r/(2d)}\rfloor\). In the
natural proper radix chart, this is a persistent full box through
\(\lfloor r/2\rfloor+1\) consecutive shells, not a forced loss. The lemma
makes no claim that the rest of each ball is controlled by this box.
Moreover, inserting the known usable cap
\(\kappa_0=r2^d=2^{3d}\) into (1) gives only
\(\epsilon=2^{-(\kappa_0+1)}\), far too small for the fixed-depth
recurrence to yield a run-length bound. This calibration prevents an
overclaim: the bridge controls missing labels over a near-full chart, not
the total mass or duration of a dense shell run.

## Exact barrier when the source is sparse

The source-hole dependence cannot be removed. Take the coordinate interval
\(I_0=\{0,\ldots,N-1\}\), label map \(\phi(r)=a+2r\), and actual target
window \(\phi(I_0)\), with \(a=4N+1\). Take the much shorter same-phase
source progression
\[
 X_{\rm val}=\{a+4j:0\le j<m\},\qquad 3\le m=o(N),
\]
whose coordinate source is \(X_0=\{2j:0\le j<m\}\subset I_0\). Its
distinct pairwise midpoints are exactly
\(\{a+2r:1\le r\le2m-3\}\). Let \(T_{\rm val}\) contain these points
and the top endpoint of \(\phi(I_0)\). Then the midpoint graph on
\(X_{\rm val}\) is complete, so \(\alpha=1\), while
\(|T_{\rm val}|=O(m)\) and
\(|\phi(I_0)\setminus T_{\rm val}|=(1-o(1))N\). The coordinate
source-hole count is \(|H_0|=N-m=(1-o(1))N\), exactly the regime where
(1) becomes vacuous. Let \(U=a+2(N-1)\), and take \(N\) large enough that
\(m=o(N)\) keeps all pairwise midpoints below \(U\). Then \(U/2<a\) and
\(\phi(I_0)\subset(U/2,U]\). For any integer \(v\ge0\), take the two-layer
host \(A=2^vX_{\rm val}\cup2^{v+1}T_{\rm val}\). The top odd part is
\(U\), and every edge in the source graph is an actual midpoint witness.
This is a local sparse-source barrier, not a claim that the entire
constructed host has independence one.

Thus the Hilbert-cube bridge supplies a power saving for full or
near-full affine slices and a fixed-depth propagation rule for such
slices. It does not propagate to genuinely sparse witness configurations
without a separate structural theorem that finds a dense proper
progression slice and controls its source holes along the true successor
layers. No bound for arbitrary top bands or unrestricted hosts follows.
