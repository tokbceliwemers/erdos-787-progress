# Scalar shell inequalities do not imply the quasipolynomial bound

The shell arguments currently yield three scalar constraints for a positive
host with $k=M(A)$:

1. the top shell has mass at most $k$;
2. $m_i\le k\rho(m_{i+1})$, with
   \(\rho(s)=\max(1,\lfloor(s+3)/2\rfloor)\);
3. for $m_i\ge4k^2$,
   $m_{i+1}\ge c m_i\log(2k)/k$, for an absolute $c>0$.

The degeneracy estimate also gives \(\sum_i m_i\le k(2M+1)\), where
\(M=\max_i m_i\). These constraints are not enough by themselves to
derive \(|A|\le\exp(O((\log k)^2))\). The following numerical profiles
satisfy all of them and have much larger total mass.

For each sufficiently large integer $k$, set
\[
 h=\lceil\log_2(2k)\rceil,\qquad q=\left\lfloor\frac{k}{2h}\right\rfloor,
 \qquad L=k,
\]
so $q\ge2$. Define, for $0\le i\le L$,
\[
 m_i=kq^{L-i}.
\tag{1}
\]
Then $m_L=k$. For $i<L$, $m_i=qm_{i+1}$, and
\(q\le k/2\). Since \(\rho(s)\ge s/2\),
\[
 m_i=qm_{i+1}\le(k/2)m_{i+1}\le k\rho(m_{i+1}).
\]
Also $1/q\ge2h/k\ge\log(2k)/k$, so whenever $m_i\ge4k^2$,
\[
 m_{i+1}=m_i/q\ge m_i\log(2k)/k;
\]
this satisfies the refined recurrence even with $c=1$, hence with any
smaller absolute constant. Finally, with $M=m_0=kq^L$,
\[
 \sum_{i=0}^L m_i
 =k\frac{q^{L+1}-1}{q-1}
 <M\frac{q}{q-1}\le2M\le k(2M+1).
\]
Yet
\[
 \log\left(\sum_i m_i\right)\ge\log M
 =\log k+k\log q
 =\Theta(k\log k),
\]
which is much larger than \((\log k)^2\).

This is **not a counterexample host**: the profile records only masses and
does not realize compatible additive witnesses. It proves that iterating
the scalar palette recurrences and combining them with the degeneracy
budget cannot close the problem. A successful argument needs a genuinely
cross-layer constraint on how the witness matchings for different layers
fit together. The arithmetic checks in
`code/verify_shell_profile_relaxation_barrier.py` test the inequalities for
representative $k$; the asymptotic calculation above is the proof.

## The consecutive-block inequality also fails to close the profile

The actual magnitude shells satisfy more than the one-shell recurrence.
For every interval of indices $0\le a\le b\le L$, all witnesses of pairs
from shells $a$ through $b$ lie in shells $a+1$ through $b+1$. The edge-sum
coloring lemma therefore gives

    sum_(i=a)^b m_i <= k rho(sum_(i=a+1)^(b+1) m_i).                 (B)

The profile (1) satisfies every inequality (B) for sufficiently large
$k$. If $a=b=L$, (B) is just $m_L=k$. Otherwise let
$B=\sum_{i=a}^b m_i$ and $P=\sum_{i=a+1}^{b+1}m_i$, with $m_{L+1}=0$.
If $b<L$, then $P=B/q$. If $b=L$ and $a<L$, then $B=m_a+P$ and
$m_a=q m_{a+1}\le qP$, so in either case $B\le(q+1)P$. Also
$P\ge m_{a+1}\ge k$. For sufficiently large $k$, $q+1\le k/2$,
while $\rho(P)\ge P/2$. Hence $B\le k\rho(P)$. The arithmetic checker
now tests all interval inequalities (B) on the sample profiles as well as
the original constraints.

## The witness-coupled bound rejects the fast profile, but not all profiles

The suffix-max inequality (C) in `magnitude_shell_profile.md` is a
genuine cross-layer restriction. For the profile (1), all $k$ ratios equal $q$,
so (C) would force
\[
 k\ge \frac18 kq,
\]
which fails for sufficiently large $k$. Thus the fast profile is not even
compatible with this cross-layer theorem.

There is still a mass relaxation beyond the target that passes even after
using both the top-shell contribution and the refined bottom-shell bound.
Take $q=8$, $L=\lfloor k/2\rfloor$, and $m_i=8^{L-i}$, so the top shell has
mass $m_L=1$ rather than $k$. For sufficiently large $k$, this satisfies
the one-shell and every consecutive-block inequality, the refined
large-shell recurrence, and the degeneracy budget. Its cross-layer lower
bound is
\[
 \frac18\sum_{i=0}^{L-1}\frac{m_i}{m_{i+1}}
 =L<k,
\]
and even the combined top-shell and refined bottom-shell terms cost only
\[
 \frac{3m_L}{4}+\frac{m_0}{4m_1}
 +\frac18\sum_{i=1}^{L-1}\frac{m_i}{m_{i+1}}
 =\frac34+\frac q4+\frac{(L-1)q}{8}=L+\frac74<k
\]
for $q=8$ and $L=\lfloor k/2\rfloor$ once $k$ is large.
Optimizing the full one-parameter family (D) does not change the
conclusion: its maximum is
\[
 1+\frac{(Lq-1)^2}{8q(L-1)}
 =L+\frac74+\frac{49}{64(L-1)}
\]
when $q=8$ and $L\ge2$, still below $k$ for sufficiently large $k$.

Even the adaptive palette bound (E) does not close this scalar relaxation
if one uses only the trivial palette-size bounds
$w_j\le m_j+m_{j+1}$ and $w_L\le m_L$. For this profile, the resulting
optimized lower bound is
\[
 \max_{0\le a\le1/2}
 \left(1+a(8L-1)-9(L-1)a^2\right)
 =1+\frac{(8L-1)^2}{36(L-1)}
 =\frac{16}{9}L+O(1)<k
\]
for $L=\lfloor k/2\rfloor$ and sufficiently large $k$. Thus the witness
counts themselves must be constrained by additive compatibility, not just
by the sizes of the shells containing them.

The profile total has
\[
 \log\left(\sum_i m_i\right)=L\log8+O(1)=\Theta(k),
\]
still much larger than $(\log k)^2$. This remains only an abstract
profile, not a host. It shows that (C) eliminates sharply contracting
chains but leaves long moderate-drop chains. The adaptive palette bound
(E) in the magnitude-shell paper pinpoints the missing information:
the profile records masses but not the realized cross-witness counts $w_j$.
A closure must show that these palettes cannot all approach their crude
mass upper bounds while the corresponding dense additive relations coexist.

## Local-independence recurrence still does not close the scalar model

The local refinement (Y) in `magnitude_shell_profile.md` replaces the
global factor $k/\log k$ by $\kappa_i/\log(2\kappa_i)$. This extra
parameter alone still does not force the target from the current shell
inequalities. Fix the absolute constant $C$ in (Y), and choose a fixed
integer $K$ so large that
\[
  C\,\frac{K}{\log(2K)}\ge8,
  \qquad c\,\frac{\log(2K)}{K}\le\frac18,
\]
For all sufficiently large $k$, put $L=\lfloor k/2\rfloor$,
$m_i=8^{L-i}$ for $0\le i\le L$, and assign abstract local budgets
$a_i=\min(K,m_i)$. These have $a_i\le k$ and $a_i\le m_i$, with
$a_L=1$. Whenever $m_i\ge4k^2$, we have $a_i=K$ and
\[
  m_i=8m_{i+1}\le C\frac{a_i}{\log(2a_i)}m_{i+1},
\]
so the local recurrence is satisfied. The top-shell bound, all scalar
one-shell and interval inequalities, the refined large-shell recurrence,
the suffix-max cross-layer bound, and the degeneracy budget are the same
checks as for the preceding moderate-drop profile.

At the level of the local witness-count constraints, set the abstract
palette sizes to $w_i=m_{i+1}$ on dense shells. Then
$w_i=m_i/8\ge c m_i\log(2K)/K$ by the choice of $K$, and
$w_i\le m_{i+1}$ holds with equality. Thus even imposing both sides of
the local witness estimate does not rule out this mass/budget profile.

The layer-matching constraints also remain inactive in this relaxation.
Since $a_i+a_j\le2K<k$, every pairwise lower bound
$(a_i+a_j-k)_+$ is zero. For the prefix inequality, let
$N_j=\sum_{i=0}^j a_i$. If $N_j\le k$, its Turan lower bound is zero;
if $N_j>k$, then $j\ge1$ and the palette capacity contains the term
$a_1m_1=K8^{L-1}$. This exceeds
$N_j(N_j-k)/(2k)\le K^2(L+1)^2/(2k)$ for sufficiently large $k$.
Thus the prefix capacity inequalities hold as well. Yet
\[
  \log\Big(\sum_i m_i\Big)=L\log8+O(1)=\Theta(k),
\]
far above the target $O((\log k)^2)$. This remains only a numerical
profile, not a realizable host. It shows that a useful next theorem must
constrain the *actual cross-layer witness pattern* beyond local shell
independence budgets and their current palette-capacity inequalities.
The instance $k=1000$, $K=100$, $c=C=1$ is checked by
`../code/verify_shell_profile_relaxation_barrier.py` (493 dense-shell
recurrences and all 501 prefix capacities); the general obstruction above
is the symbolic argument, not the finite audit.
