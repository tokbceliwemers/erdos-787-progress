# Cross-valuation translation-boundary inequality

## Setup

Let $A\subset\mathbb Z_{>0}$ be finite and let $k=M(A)$, where an edge
joins distinct $x,y\in A$ when $x+y\in A$. Fix $v\ge0$ and set
\[
 B=\{b\in A:v_2(b)=v\},\qquad A_{>v}=\{a\in A:v_2(a)>v\}.
\]
Let $S\subseteq A_{>v}$ be any independent set in the *ambient* conflict
graph, and write $m=|B|$, $r=|S|$. For $b\in B$, put
\[
 d_S(b)=|\{s\in S:b+s\in B\}|,\qquad
 E=\sum_{b\in B}d_S(b)=\sum_{s\in S}|B\cap(B-s)|,
 \qquad \lambda=E/m
\]
when $m>0$. Define the simultaneous upper boundary
\[
 \partial_S B=\{b\in B:d_S(b)=0\}.
\]
Let $H_B$ be the conflict graph induced on $B$, let $e_B$ be its edge
count, and let $w_B$ be its number of distinct witness sums
\[
 w_B=|\{b+b'\in A:b,b'\in B,\ b\ne b'\}|.
\]
Every such witness has valuation $>v$, so $w_B\le |A_{>v}|$.
The valuation identity is exact: if $b\in B$ and $s\in A_{>v}$ then
$v_2(b+s)=v$, so $b+s\in A$ if and only if $b+s\in B$. Thus the
cross-neighbors of $b$ in $S$ are precisely the translations counted by
$d_S(b)$; no outside witnesses have been discarded.

In normalized odd-part coordinates, put $O=2^{-v}B\subset2\mathbb Z+1$
and $T=2^{-v}S\subset2\mathbb Z$. Then the translation statistic is the
exact overlap energy
\[
 E=\sum_{t\in T}|\{u\in O:u+t\in O\}|,
 \qquad
 \partial_S B\longleftrightarrow
 \{u\in O:\ u+t\notin O\text{ for every }t\in T\}.
\]
Each fixed $t$ is a partial matching; the nontrivial information is the
joint overlap pattern among the actual even shifts in $T$.

## Random-thinning boundary lemma

For $0<p<1$,
\[
\boxed{\quad
 k\ \ge\ p r+\sum_{b\in B}\frac{(1-p)^{d_S(b)}}{1+d_B(b)}
 \ \ge\ p r+\frac{m^2}{m+2e_B}(1-p)^{E/m},
 \quad}                                                   \tag{1}
\]
where $d_B(b)$ is the degree of $b$ in $H_B$. Consequently, if $E>0$,
\[
\boxed{\quad
 k\ge \frac{r}{1+E/m}
       +\frac{m^2}{e\,(m+2e_B)}.
 \quad}                                                   \tag{2}
\]
The first inequality in (1) is the sharper degree-profile form. Since each
fixed sum has at most one partner at a given endpoint, $d_B(b)\le w_B$;
in particular $2e_B\le m w_B$, and a coarser consequence is
\[
 k\ge pr+\frac{m}{w_B+1}(1-p)^{E/m},\qquad
 k\ge \frac{r}{1+E/m}+\frac{m}{e(w_B+1)}.                 \tag{3}
\]
At the endpoint $p=1$ the same argument gives the exact boundary statement
\[
 k\ge r+\sum_{b\in\partial_S B}\frac1{1+d_B(b)}
   \ge r+\frac{|\partial_S B|^2}{|\partial_S B|+2e_B}
   \ge r+\frac{|\partial_S B|}{w_B+1}.                   \tag{4}
\]
The middle bound follows from Cauchy and $\sum_{b\in\partial_S B}d_B(b)
\le2e_B$.

There is also a useful headroom form. For $0\le\varepsilon<1$, take
$p=1-\varepsilon$ in (1):
\[
 k-r+\varepsilon r\ \ge\
 \frac{m^2}{m+2e_B}\,\varepsilon^{E/m}.
\tag{4a}
\]
At $\varepsilon=0$, use (4) instead. Thus if a chosen ambient-independent
higher-valuation set already has size $r$ close to $k$, a sparse internal
graph on $B$ cannot coexist with low translation energy: otherwise a
positive fraction of $B$ can be appended while retaining almost all of
$S$. This headroom form is useful only when $r$ is close to $k$: alone,
$r/(1+E/m)\le k$ is never contradictory because necessarily $r\le k$.

At the endpoint of this regime there is a clean consequence: if $r=k$ and
$m>0$, then necessarily $E/m\ge1$. Indeed, set $Q=m^2/(m+2e_B)>0$ in
(4a). With $r=k$ it reads $k\varepsilon\ge Q\varepsilon^{E/m}$ for
every $0<\varepsilon<1$. If $E/m<1$, the ratio of the right side to the
left tends to infinity as $\varepsilon\downarrow0$, a contradiction.
Thus any maximum independent set wholly supported above valuation $v$
must have at least $|B|$ actual cross-translation incidences into $B$.
For a profile formulation one can take $S$ to be a maximum independent
set of the induced graph on $A_{>v}$, so $r=\alpha(G_A[A_{>v}])$; the
headroom $k-r$ is then the loss between that upper-valuation subhost and
the full host. It need not be small, which is a key limitation.

### Proof

Retain each point of $S$ independently with probability $p$, obtaining
$S'$. For the realized $S'$, let
\[
 B'=\{b\in B:\ b+s\notin B\text{ for every }s\in S'\}.
\]
The valuation identity shows that $B'$ has no conflict edge to $S'$.
Every conflict graph on a finite vertex set has an independent set of size
at least $\sum_x(1+\deg x)^{-1}$ (Caro--Wei). Applying this to
$H_B[B']$, whose degree at $b$ is at most $d_B(b)$, and adjoining $S'$
gives an ambient independent set of size at least
\[
 |S'|+\sum_{b\in B'}\frac1{1+d_B(b)}.
\]
Now $\mathbb E|S'|=pr$, while
$\mathbb P(b\in B')=(1-p)^{d_S(b)}$. Taking expectations proves the
first inequality in (1).

For the second, set $q_b=(1-p)^{d_S(b)}$. Cauchy--Schwarz gives
\[
 \left(\sum_b\sqrt{q_b}\right)^2
 \le \left(\sum_b\frac{q_b}{1+d_B(b)}\right)
      \left(\sum_b q_b(1+d_B(b))\right)
 \le \left(\sum_b\frac{q_b}{1+d_B(b)}\right)(m+2e_B).
\]
The function $x\mapsto(1-p)^{x/2}$ is convex, so Jensen gives
$\sum_b\sqrt{q_b}\ge m(1-p)^{E/(2m)}$. This proves (1).
For $\lambda=E/m>0$, take $p=(1+\lambda)^{-1}$. Then
$p r=r/(1+\lambda)$ and
$(1-p)^\lambda=(\lambda/(1+\lambda))^\lambda\ge e^{-1}$,
proving (2). Since $2e_B\le mw_B$, (3) follows. For $p=1$, $B'=\partial_S B$; the same expectation argument is deterministic and
Cauchy gives (4). The final estimate in (4) uses $d_B(b)\le w_B$.

In particular, an independent subset of $\partial_S B$ can always be
adjoined to all of $S$. Formula (4) is a quantitative version that also
retains the internal degrees; (1)--(3) interpolate between taking all of
$S$ and leaving some of its vertices unused to protect more of $B$.

## Exact progression stress test: boundary collapse is real

For $N\ge3$, choose an odd integer $u>2N+10$ and put
\[
 B_N=\{u+2j:0\le j<N\},\qquad S=\{4\}.
\]
These are positive integers with $v_2(b)=0$ for $b\in B_N$ and
$v_2(4)=2$. The translations satisfy
\[
 (u+2j)+4=u+2(j+2)\in B_N\quad(0\le j\le N-3),
\]
so $E=N-2$ and $\partial_S B_N=\{u+2N-4,u+2N-2\}$ has size exactly
$2$. Thus no lower bound growing with $|B|$ can follow from $|S|=1$ and
its higher valuation alone.

There are two actual positive-integer hosts realizing opposite internal
regimes. First take $A^-=B_N\cup\{4\}$. No distinct pair from $B_N$
has sum in $A^-$: such sums are even and at least $2u+2>4$, while
$B_N$ is odd. The only edges are from $4$ to the $N-2$ translated
interior points of $B_N$. Hence $M(A^-)=N$ (the whole $B_N$ is
independent, and a set containing $4$ has size at most $3\le N$).
Here $e_B=w_B=0$ and (2) gives the right scale, $k\ge N/e$.

For the opposite extreme, let
\[
 W_N=\{b+b':b,b'\in B_N,\ b<b'\},\qquad A^+=B_N\cup W_N\cup\{4\}.
\]
Then $H_{B_N}$ is complete, $e_B=\binom N2$, and
$w_B=|W_N|=2N-3$; the same translation boundary still has size $2$.
So even a locally complete conflict graph on $B$ does not force a large
simultaneous boundary. The missing cost is visible in the large internal
witness palette/edge count: (2) now only yields a constant contribution
from $B$. No claim about the exact global $M(A^+)$ is needed for this
local obstruction. These examples falsify any proposed inequality of the
form $|\partial_S B|\gg |B|/F(|S|,\alpha(H_B))$ with a universal
unbounded right side: in $A^+$, $|S|=1$, $\alpha(H_B)=1$, but
$|\partial_S B|=2$ for arbitrary $N$.

## Ruzsa calibration and remaining gap

Apply (1) to the ordinary-lattice Ruzsa host described in
`ruzsa_dense_shell_obstruction.md`. For every exact valuation slice
$B_v=A\cap\{x:v_2(x)=v\}$ and every ambient-independent
$S\subseteq A_{>v}$, the valid necessary condition is
\[
 M(A)\ge pr+
 \frac{|B_v|^2}{|B_v|+2e(H_{B_v})}
 \left(1-p\right)^{E_v(S)/|B_v|},
\quad
 E_v(S)=\sum_{s\in S}|B_v\cap(B_v-s)|.                 \tag{5}
\]
The carry-free integer projection preserves these translation equalities
exactly. The construction has $M(A)\le 2^{3d}$ and host size
$\exp(\Theta(d^2))$ (with $R_d=4^d$ and $R_d+1$ nominal magnitude
layers), so (5) is a required stress test, not a contradiction. The known
upper bound does not by itself
control either $E_v(S)$ for a useful independently chosen higher-valuation
set or the internal edge count $e(H_{B_v})$ sharply enough to turn (5)
into a bound on $|B_v|$. In particular, substituting the universal
$e(H_{B_v})\le |B_v|w_{B_v}/2$ leaves a term of order
$|B_v|/(w_{B_v}+1)$, while the trivial bound
$E_v(S)\le |S||B_v|$ makes the first term weak for a large $S$.
The exact valuation slices need not coincide with the Ruzsa construction's
nominal scaled layers; no such identification is used here.

This gives a rigorous local tradeoff between independent higher-valuation
mass, cross-translation energy, and internal conflict degree/palette. It
does **not** control interactions between choices made at different
valuations, nor does it bound the valuation-slice sizes or their number.
Consequently it does not imply $\log n=O((\log k)^2)$ and does not improve
the unrestricted exponent. The next needed input is a host-specific
constraint coupling the translation energies $E_v(S)$ and internal graphs
across many $v$ while preserving that the selected sets are ambient
independent; the one-slice inequality alone has no such coupling.
