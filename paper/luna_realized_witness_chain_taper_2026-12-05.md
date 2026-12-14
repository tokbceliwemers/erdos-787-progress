# Long moderate-drop runs in an exact witness-generated chain

**Date:** 2026-12-05. This gives a realized obstruction to a run-length
route that would bound the number of consecutive factor-\([2,8]\) drops by
\(O(\log K)\). It is not a counterexample to the square-root-order bound.

## Theorem

For every sufficiently large integer \(d\), there is a finite positive
integer host \(A_d\), partitioned into dyadic grades \(A_0,\ldots,A_T\),
with the following properties. Let \(\alpha_i\) be the independence
number of the sum-conflict graph induced on \(A_i\), and put
\(K=\sum_{i=0}^T\alpha_i=M(A_d)\).

* There is an initial run \(A_0,\ldots,A_L\) with
  \[
  2\le |A_i|/|A_{i+1}|\le3\quad(0\le i<L),\qquad
  |A_i|\ge K^2\quad(0\le i\le L).
  \]
* Its length satisfies \(L=\Omega(d\log d)=\omega(\log K)\), while
  \(\log K=\Theta(d)\).
* Every point of every successor grade is the sum of two distinct
  points from its own predecessor grade. All conflicts and all these
  witnesses survive an exact positive-integer realization.

The complete host has
\(\log |A_d|=\Theta(d\log d)\), so this family has
\(\log |A_d|/(\log K)^2\to0\). It only rules out the proposed short
moderate-drop-run mechanism.

## Lattice-ball counts and the halving schedule

Write
\[
B_d(s)=\{u\in\mathbb Z^d:\|u\|_2^2\le s\},\qquad N_d(s)=|B_d(s)|.
\]
We need two uniform estimates for
\[
\tfrac12d^{3/2}\le s\le d^2,\qquad \mu=s/d.
\]
All implied constants below are absolute.

First, adjacent counts have small jumps:
\[
\frac{N_d(s)}{N_d(s-1)}=1+O(\mu^{-1/2}). \tag{1}
\]
To see this, the new shell \(R_s=B_d(s)\setminus B_d(s-1)\) is split
according as \(\|u\|_1\le\varepsilon d\sqrt\mu\) or not. The low-\(\ell^1\)
part has size at most
\[
2^d\binom{\lfloor\varepsilon d\sqrt\mu\rfloor+d}{d}
\le [2e(1+\varepsilon\sqrt\mu)]^d.
\]
On the other hand, \(B_d(s-1)\) contains a cube of side
\(2\lfloor\sqrt{(s-1)/d}\rfloor+1\), so
\[
N_d(s-1)\ge(c\sqrt\mu)^d.
\]
Choose \(\varepsilon>0\) small and then \(d\) large; the low part is at
most \(2^{-d}N_d(s-1)\).

For a high-\(\ell^1\) point \(u\in R_s\), decrease the magnitude of one
coordinate \(u_j\) by any \(q\in\{1,\ldots,|u_j|\}\), leaving all other
coordinates unchanged. Each resulting point lies in \(B_d(s-1)\), and
this gives \(\|u\|_1\ge\varepsilon d\sqrt\mu\) incidences. A fixed target
\(v\in B_d(s-1)\), together with a specified changed coordinate \(j\),
has at most two preimages: the shell equation determines \(|u_j|\), and
there are at most two signs. Thus each target has at most \(2d\)
preimages, and the high part of \(R_s\) is at most
\[
\frac{2d}{\varepsilon d\sqrt\mu}N_d(s-1).
\]
This proves (1).

Second, a drop of \(C\mu\) in squared radius halves the count:
there is an absolute \(C\) such that
\[
N_d(s-\lceil C\mu\rceil)\le \tfrac12N_d(s). \tag{2}
\]
Here is the uniform estimate behind (2). For \(\beta>0\), let
\(\vartheta(\beta)=\sum_{z\in\mathbb Z}e^{-\beta z^2}\), and let \(X\)
have probability proportional to \(e^{-\beta z^2}\). Choose \(\beta\)
so that \(\mathbb E X^2=\mu\). Gaussian Riemann sums, uniformly as
\(\mu\to\infty\), give
\[
\beta\asymp\mu^{-1},\quad
\operatorname{Var}(X^2)\asymp\mu^2,\quad
\mathbb E|X^2-\mu|^3=O(\mu^3).
\]
For \(T=X_1^2+\cdots+X_d^2\), Berry--Esseen therefore implies that
every interval of length \(O(\mu)\) has probability \(O(d^{-1/2})\);
for a sufficiently large fixed \(J\),
\[
\Pr(s-J\mu\le T\le s)\ge c_Jd^{-1/2}.
\]
Using
\[
N_d(t)=\vartheta(\beta)^d e^{\beta t}
  \mathbb E\!\left[e^{-\beta(t-T)}\mathbf1_{T\le t}\right],
\]
partition the lower tail into slabs of width \(\mu\). Since
\(\beta\mu\asymp1\), the slab estimates and a geometric series yield
\[
c\,\vartheta(\beta)^d e^{\beta s}/\sqrt d
\le N_d(s)\le
C_1\,\vartheta(\beta)^d e^{\beta s}/\sqrt d.
\]
The same slab upper bound at \(s-D\) gives
\[
\frac{N_d(s-D)}{N_d(s)}\le C_2e^{-\beta D}.
\]
Taking \(D=\lceil C\mu\rceil\) with a sufficiently large absolute \(C\)
proves (2). In the stated range \(s-D>0\) for all large \(d\).

Set \(s_0=d^2\). Whenever \(s_i>\lfloor d^{3/2}\rfloor\), choose
\[
s_{i+1}=\max\{t<s_i:N_d(t)\le N_d(s_i)/2\}. \tag{3}
\]
By (2), \(s_i-s_{i+1}\le C s_i/d\). The adjacent-jump estimate (1)
shows that for large \(d\), \(N_d(t)/N_d(t-1)<3/2\) throughout the
range reached by (3). Hence \(s_i-s_{i+1}\ge2\), and maximality in (3)
gives
\[
2\le N_d(s_i)/N_d(s_{i+1})<3. \tag{4}
\]
Stop at the first \(s_L\le\lfloor d^{3/2}\rfloor\). The last step has
size \(O(\sqrt d)\), so \(s_L\ge \tfrac12d^{3/2}\) for large \(d\).
Moreover,
\[
\log\frac{N_d(d^2)}{N_d(\lfloor d^{3/2}\rfloor)}
\ge \tfrac14d\log d-O(d). \tag{5}
\]
Indeed the numerator contains the cube
\([-\lfloor\sqrt d\rfloor,\lfloor\sqrt d\rfloor]^d\), while the
denominator is at most the volume of the Euclidean ball of radius
\(d^{3/4}+\sqrt d/2\), which is at most
\((C d^{1/4})^d\). As each step in (4) has ratio \(<3\), (5) implies
\[
L\ge \log_3\!\frac{N_d(d^2)}{N_d(\lfloor d^{3/2}\rfloor)}
=\Omega(d\log d). \tag{6}
\]

## Every target is an actual distinct-pair witness

For \(d\) large, every \(w\in B_d(s-2)\) with \(s\le d^2\) has two
equal coordinates. In fact, fewer than \(d/2\) coordinates can have
absolute value \(>\sqrt{2d}\), since otherwise \(\|w\|_2^2>d^2\).
Among the remaining at least \(d/2\) coordinates there are fewer than
\(d/2\) possible integer values, so two coordinates \(w_j,w_\ell\)
coincide. Put \(h=e_j-e_\ell\). Then
\[
\|w+h\|_2^2=\|w-h\|_2^2=\|w\|_2^2+2\le s,
\qquad (w+h)\ne(w-h),\qquad
\frac{(w+h)+(w-h)}2=w. \tag{7}
\]
Thus if \(S_i=B_d(s_i)\) and \(s_i-s_{i+1}\ge2\), every point of
\(S_{i+1}\) is the normalized midpoint of a distinct pair from \(S_i\).
This applies to every transition (3).

After the moderate run, continue from \(s_L\) by squared-radius steps
of \(2\) until the terminal radius is \(0\) or \(1\). Equation (7)
generates every point of each tail grade as well. The terminal ball has
size \(1\) or \(1+2d\); its full size is charged as the final
independence budget.

## Independence budgets and the \(K^2\) bulk condition

For a transition \(S_i=B_d(s_i)\to S_{i+1}=B_d(s_{i+1})\), let
\(\alpha_i\) be the independence number of the graph joining distinct
\(u,v\in S_i\) when \((u+v)/2\in S_{i+1}\). If an independent subset
has \(u,v\) of the same coordinate-parity vector, their midpoint is
integral and cannot lie in \(B_d(s_{i+1})\). The identity
\[
\left\|\frac{u+v}{2}\right\|_2^2
=\frac{\|u\|_2^2+\|v\|_2^2}{2}-\frac{\|u-v\|_2^2}{4}
\]
then implies
\[
\|u-v\|_2<2\sqrt{s_i-s_{i+1}}. \tag{8}
\]
Every one of the \(2^d\) parity classes in an independent set therefore
has diameter at most \(2\sqrt{\Delta_i}\), where
\(\Delta_i=s_i-s_{i+1}\). A lattice ball of radius \(2\sqrt{\Delta_i}\)
contains at most
\[
\operatorname{vol} B_{\mathbb R^d}(2\sqrt{\Delta_i}+\sqrt d/2)
\le \bigl(C(1+\sqrt{\Delta_i/d})\bigr)^d
\]
integer points. In the moderate run, \(\Delta_i\le C s_i/d\le Cd\);
in the tail \(\Delta_i=2\). Consequently every nonterminal grade has
\[
\alpha_i\le e^{C_3d}. \tag{9}
\]
The number of moderate transitions is \(O(d\log d)\), since each
halves \(N_d(s_i)\le(2d+1)^d\); the tail has \(O(d^{3/2})\) grades.
Charging the terminal ball separately gives
\[
K:=\sum_{i=0}^T\alpha_i\le e^{C_4d}. \tag{10}
\]
Conversely \(B_d(d^2)\) contains \(\{0,1\}^d\). Choosing one point
from each parity class gives an independent set in the first grade,
so \(K\ge2^d\). Therefore \(\log K=\Theta(d)\).

The last moderate ball has squared radius at least
\(\tfrac12d^{3/2}\), and hence contains a cube of side
\(c d^{1/4}\). Thus every grade in the moderate run has size at least
\[
|S_L|\ge(c d^{1/4})^d=\exp(\tfrac14d\log d-O(d))>K^2 \tag{11}
\]
for all sufficiently large \(d\).

## Exact positive scalar host and global budget

Continue the radii by the tail rule above and let \(T\) be the terminal
index. Choose \(C=d+1\), and an integer base
\(\mathcal B>4\cdot2^T(C+d)\). For \(u\in S_i\), define
\[
\Psi_i(u)=2^i\left(\mathcal B^d+
\sum_{j=1}^d(C+u_j)\mathcal B^{d-j}\right)\in\mathbb Z_{>0},
\qquad A_d=\bigcup_{i=0}^T\Psi_i(S_i). \tag{12}
\]
This is the positive-integer encoding of the vector
\((2^i,2^i(C+u_1),\ldots,2^i(C+u_d))\). Every coordinate is positive.
For \(q(u)=\Psi_i(u)/2^i\), the value is independent of \(i\); as
\(u\) ranges over \(S_0\), all \(q(u)\) lie in
\([\mathcal B^d,2\mathcal B^d)\), because the lower-coordinate sum is
less than \(\mathcal B^d\). Since every \(S_i\subseteq S_0\), their
normalized values lie in the same interval. In particular
\(\max_{u\in S_0}q(u)<2\min_{u\in S_0}q(u)\), so
\(\Psi_i(S_i)\) lies in the \(i\)-th dyadic shell relative to
\(\min A_d=\min_{u\in S_0}q(u)\).

The base exceeds the absolute value of every coefficient in a
three-term relation \(x+y-z\) among the underlying vectors. Reducing
the encoded equality modulo \(\mathcal B\), then dividing successively
by \(\mathcal B\), shows that
\[
\Psi_i(u)+\Psi_j(v)=\Psi_h(w)
\quad\Longleftrightarrow\quad
(2^i,2^i(C+u))+(2^j,2^j(C+v))=(2^h,2^h(C+w))
\]
coordinatewise. If \(i\ne j\), the first-coordinate sum \(2^i+2^j\)
is not a power of two, so there is no cross-grade conflict. If \(i=j\),
the target grade is forced to be \(i+1\), and the remaining equations
are exactly \(u+v=2w\), \(w\in S_{i+1}\). Hence the host graph is the
disjoint union of the grade graphs and
\[
M(A_d)=\sum_{i=0}^T\alpha_i=K. \tag{13}
\]
Equation (7) becomes the actual scalar witness equation
\[
\Psi_i(w+h)+\Psi_i(w-h)=\Psi_{i+1}(w)
\]
for each successor point \(w\). This verifies the claimed chain in a
positive integer host, with no lost or added sum relation.

Finally, the largest grade has at most
\((C\sqrt d)^d\) points by the Euclidean ball volume bound, and there
are \(O(d^{3/2})\) grades. Together with the cube lower bound for
\(S_0\), this gives \(\log|A_d|=\Theta(d\log d)\). Since
\(\log K=\Theta(d)\), the construction has
\(\log|A_d|/(\log K)^2\to0\); it falsifies only the proposed
\(O(\log K)\) moderate-run-length route.

## Calibration: optimal run length within full concentric balls

The construction above is sharp up to constants for chains consisting of
full concentric lattice balls. More precisely, suppose
\[
S_i=\{x\in\mathbb Z^d:\|x\|_2\le r_i\}
\]
and every transition has \(|S_i|/|S_{i+1}|\ge2\). Assume the first
transition exists, and let \(\alpha_0\) be its source independence
number. Then
\[
\log |S_0|=O(\log K\,\log\log K),\qquad K\ge\alpha_0,
\]
so the number of transitions is \(O(\log K\,\log\log K)\). The lower
construction above has \(\Omega(\log K\,\log\log K)\) transitions.

Write \(N_d(r)=|\{x\in\mathbb Z^d:\|x\|_2\le r\}|\), and let \(r'\)
be the next radius, so \(N_d(r')\le N_d(r)/2\). Three radius regimes
give the estimate.

* If \(r^2<d\), put \(s=\lfloor r^2\rfloor<d\). Every such lattice
  point has \(\|x\|_1\le s\). Counting by support gives
  \[
  N_d(r)\le\sum_{j=0}^s\binom dj\,2^j\binom sj
  \le4^s\sum_{j=0}^s\binom dj. \tag{14}
  \]
  Every binary vector supported on at most \(s\) coordinates is in
  the source ball. One representative from each of its distinct
  parity classes is independent, so
  \(\alpha_0\ge P_s:=\sum_{j=0}^s\binom dj\ge2^s\).
  Thus \(N_d(r)\le\alpha_0^3\).

* If \(\sqrt d\le r\le d^2\), the source contains \(\{0,1\}^d\),
  giving \(\alpha_0\ge2^d\). Also
  \(N_d(r)\le(2d^2+1)^d\), whence
  \(\log N_d(r)=O(d\log d)=O(\log K\,\log\log K)\).

* If \(r\ge d^2\), set \(a=\sqrt d/2\), and let \(v_d\) be the volume
  of the unit Euclidean ball. The unit-cube sandwich gives
  \[
  v_d(r-a)^d\le N_d(r)\le v_d(r+a)^d.
  \]
  Comparing this with \(N_d(r')\le N_d(r)/2\) yields
  \(r-r'\ge c r/d\): indeed, when \(r'\ge a\),
  \((r'-a)/(r+a)\le2^{-1/d}\), and \(a=o(r/d)\); the case \(r'<a\)
  is immediate.
  Put \(\delta=c r/d\), reducing \(c\) if needed, and consider the
  integer cap
  \[
  r-\delta/2\le x_1\le r-\delta/4,\qquad
  |x_j|\le\varepsilon r/d\quad(2\le j\le d),
  \]
  where \(\varepsilon>0\) is a sufficiently small constant. Since
  \((r-\delta/4)^2+(d-1)(\varepsilon r/d)^2\le r^2\), the cap lies
  in the source ball. Every \(x_1\) in it exceeds \(r'\); hence the
  midpoint of any two cap points has first coordinate \(>r'\), and
  the cap is independent for the successor test. As \(r/d\ge d\),
  it contains at least \((c' r/d)^d\) lattice points. Therefore
  \[
  \alpha_0\ge(c' r/d)^d,\qquad
  N_d(r)\le(C r/\sqrt d)^d,
  \]
  which imply \(\log N_d(r)=O(\log\alpha_0)\).

In all cases \(\log N_d(r_0)=O(\log K\,\log\log K)\). Since each
transition loses a factor at least two, the run has at most
\(\log_2N_d(r_0)\) steps. This calibration is only for full
concentric-ball layers; it does not bound arbitrary or holey witness
chains.
