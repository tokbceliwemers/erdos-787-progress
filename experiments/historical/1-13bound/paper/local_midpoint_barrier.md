# Short midpoint pairs force quadratic depth in dyadic constructions

The upper construction in [Ruzsa's paper](https://doi.org/10.1007/s11139-005-0826-4)
uses a tower of dilated lattice balls. A proposed improvement is to
discard the radial schedule and keep only those points forced by the
midpoints of close pairs. The estimate below shows why this cannot
improve the leading constant if a thick cap is present initially.
The later layers may have arbitrary shapes and need not be nested.
Only short same-parity pairs are tested, and the test can have
$\exp(o(d^2))$ exceptions across the entire construction.

## Model and result

Fix $0<a<b$ and $c_0,C>0$. Let $d$ tend to infinity and
$e^{ad}\le R\le e^{bd}$. For finite sets $S_i\subset\mathbb Z^d$ put
\[
 A=\bigcup_{i=0}^{\ell}2^iS_i.
\]
Suppose there is a unit vector $e$ and a number $h>0$ such that all
normalized layer points satisfy $\|x\|_2\le U=d^C R$ and
$\langle e,x\rangle\le h$. Write $\mathcal C=\{x:\langle e,x\rangle>h/2\}$.
Assume that $\mathcal C$ contains a ball of radius $c_0R$ in which
$S_0$ contains every integer point of each parity in
$\mathcal R\subseteq(\mathbb Z/2\mathbb Z)^d\setminus\{0\}$, apart
from $H$ missing points. Take $L\ge1$ to be a fixed integer with
$\log(L+1)>b$. Count as a failure a layer $i$ and an unordered pair
$u,v\in S_i\cap\mathcal C$ with the same parity in $\mathcal R$ and
\[
 0<\|u-v\|_2\le 4L\sqrt d,\qquad 2^i(u+v)\notin A.
\]
Let $E$ be the total number of these failures. There are constants
$c_1,c_2>0$, depending only on the fixed parameters, for which
\[
 M(A)\ \ge\ c_1|\mathcal R|\frac{R^2}{d^2(H+E+1)^{2/d}}
 \quad\text{if}\quad R\ge c_2d(H+E+1)^{1/d}.
 \tag{1}
\]
In particular, if $\log(1+H+E)=o(d^2)$ and
$\log|\mathcal R|\ge d\log 2-o(d)$, then
\[
 \log M(A)\ge(\sqrt{8\log 2}-o(1))\sqrt{\log |A|}. \tag{2}
\]
Here $M(A)$ means sum avoidance in the entire union. The graph on the
finite vector host can be preserved by a carry-free integer embedding:
if all its coordinates have absolute value at most $T$, a radix
larger than $6T+1$ preserves both injectivity and all equations
$x+y=z$. In particular (2) applies to such integer embeddings.

For example, the cap hypothesis holds if the initial layer contains
all lattice points of the indicated parities in a convex body $K$
with $B(0,R)\subseteq K\subseteq B(0,d^C R)$, and all later layer
points lie in $K$. For a supporting point $x_0$ in direction $e$, put
$h=\langle e,x_0\rangle\ge R$. Convexity places a ball of radius
$R/8$ about $3x_0/4$ inside the cap of $K$. In the checkerboard
lattice one can take all nonzero parities of even coordinate sum.

## Proof

**Find a cap ball with no local failures.** Write $D=H+E+1$ and
$r=c_0R/(64\sqrt d\,D^{1/d})$. Take $c_2$ large enough that
$r\ge 4L\sqrt d$. The initial cap ball contains a cube of side
$c_0R/\sqrt d$ around its center. Integer centers on the grid of
spacing $\lceil3r\rceil$ in this cube give at least $D$ mutually
disjoint closed balls of radius $r$ inside the initial cap ball.
Indeed the spacing is at most $4r$, and each coordinate interval
in the cube contains at least $D^{1/d}$ grid sites. Each initial
hole spoils at most one small ball, and each failure pair has both
endpoints in at most one of them. There is thus a ball $B(c,r)$,
with $c\in\mathbb Z^d$, containing no initial hole and no pair of
endpoints of a failure from any layer.

**A short tangent move.** For any $x\in\mathbb Z^d\cap B(c,r)$,
the $(L+1)^d$ integer vectors $w\in\{0,\ldots,L\}^d$ take at most
$2Ldr+1$ integer values of $(x-c)\cdot w$. The number of vectors is
larger for all sufficiently large $d$: $r\ll R\le e^{bd}$ while
$\log(L+1)>b$. Taking a difference and doubling produces an even
nonzero vector $v\in(2\mathbb Z)^d$ such that
\[
 (x-c)\cdot v=0,\qquad \|v\|_2^2\le 4L^2d.
\]
Consequently both $x+v$ and $x-v$ have the parity of $x$ and increase
squared distance from $c$ by at most $4L^2d$.

**Both ends force the midpoint into the very next layer.** Inductively
$S_i$ contains all lattice points of parities in $\mathcal R$ in
$B(c,\sqrt{r^2-4L^2di})$ for $0\le i\le\lfloor r^2/(8L^2d)\rfloor$.
The hole-free ball gives the base case. For $x$ in the next smaller
ball use the tangent move. The two endpoints $x+v,x-v$ are in
$S_i\cap B(c,r)$ and are at distance at most $4L\sqrt d$. Thus the
absence of local failures in this ball implies $2^{i+1}x\in A$.
At layer $j\le i$, its normalized projection in direction $e$ would
be $2^{i+1-j}\langle e,x\rangle>h$, which is impossible. And $x$
has nonzero parity, so $2^{i+1}x$ is not divisible by $2^{i+2}$
coordinatewise. The only possible layer for this sum is $i+1$, so
$x\in S_{i+1}$. If the tower had already ended, this would be a
contradiction. Every displayed ball has radius at least $r/\sqrt2$.

**The layers give one independent representative per parity.** For
each of these layers and each parity in $\mathcal R$, choose one
point in its guaranteed ball, which is possible by rounding each
coordinate to the prescribed parity at distance at most $1$. For a
pair of selected points from layers $i\le j$, dividing their sum by
$2^i$ gives a primitive integer vector: if $i=j$ the parities differ,
and if $i<j$ the smaller layer contributes its original nonzero
parity. Thus the sum cannot be in any layer later than $i$. Its
projection in direction $e$, in the same normalization, exceeds
$h/2+2^{j-i}h/2\ge h$. It cannot be in layer $i$ or any earlier
layer either. The representatives are all distinct by parity within
a layer and valuation between layers. We obtain (1) since their
number is at least $|\mathcal R|r^2/(8L^2d)$.

**Compare with the full host size.** Write $k=M(A)$. For a nonzero
vector $x$, let $v_2(x)$ be the largest $q$ with $x\in2^q\mathbb Z^d$.
Every primitive part $2^{-v_2(x)}x$ of a host vector has norm at
most $U$. Among the distinct valuations of $A$, choose a subfamily
with successive differences at least $Q=\lceil\log_2(2U+1)\rceil$;
a greedy choice keeps at least a $1/Q$ fraction. One representative
per retained valuation is independent: a sum with valuations
$p<q$ has valuation $p$, but after division by $2^p$ its norm is
at least $2^{q-p}-U>U$. Thus there are at most $kQ$ valuations and
\[
 |A|\le 1+kQ(2\lfloor U\rfloor+1)^d,
 \qquad \log |A|\le \log k+d\log R+O(d\log d).
\]
In the stated asymptotic regime, (1) gives
$\log k\ge d\log 2+2\log R-o(d)$. Applying
$(d\log 2+2\log R)^2\ge8\log 2\,d\log R$ and using $\log k\gg d$
absorbs the lower-order terms and proves (2).

## Random thinning of the local constraints

The bound in (1) counts failures adversarially. A different statement
applies when the pairs to be realized are chosen independently.
In the setup of the theorem, fix $c_3,c_4\ge0$. Retain each point of
parity in $\mathcal R$ in the initial cap ball independently with
probability $p_0\ge e^{-c_3d}$. For each layer index independently
mark each short pair in that ball independently with probability
$p_1\ge e^{-c_4d}$; a marked pair is required to have its sum in
$A$ **only if both endpoints are in that layer**. Choose the fixed
$L$ large enough that
$\log(L+1)>b+2c_3+c_4$. With probability tending to one, every tower
that includes the retained points in $S_0$, meets these requirements
on marked pairs, and obeys the same outer support bounds satisfies
\[
 M(A)\gg_{c_0,L}|\mathcal R|R^2/d.
\]
No requirement is made for the unmarked pairs. In particular,
the leading-constant obstruction still holds with nearly all
parities. The result does not concern random deletion of the
**midpoints**: that would delete all constraints with the same
midpoint together, rather than independently marking their pairs.

To see this, take a fixed ball $B(c,r)$ in the initial cap ball with
$c\in\mathbb Z^d$ and $r=c_0R/2$ (round its center, then shrink).
For each midpoint $x$ in that ball, the largest equal-dot-product
fiber of $\{0,\ldots,L\}^d$ has at least
$(L+1)^d/(2Ldr+1)$ vectors. Subtract one fixed vector in the fiber
from the others, double the differences, and identify opposite
directions. This exhibits at least
\[
 N_d\ge\exp\big((\log(L+1)-b-o(1))d\big)
\]
vertex-disjoint tangent pairs $x\pm v$ of the desired parity. For
$x$ in the ball for layer $i+1$ in the preceding induction, all
these pairs lie within the ball for layer $i$. At $i=0$, a given
pair survives initial thinning and is marked with probability
$p_0^2p_1$. At $i\ge1$, once the previous ball is filled, it suffices
that a pair is marked, of probability $p_1$. For each fixed $x,i$
the relevant trials are independent across the chosen pairs, so the
probability of no such pair is at most $\exp(-N_dp_0^2p_1)$ in both
cases. There are only $\exp(O(d^2))$ relevant choices of $(x,i)$ in
the first $\lfloor r^2/(8L^2d)\rfloor$ transitions. A union bound
therefore supplies successful pairs at every required $(x,i)$
with probability tending to one. The induction fills the balls
starting at layer $1$, and the same parity reps work in all those
layers. One may sample the marks only up to that many transitions;
if a finite tower terminates earlier, the first missing layer
contradicts the induction exactly as before.

## Consequence for possible constructions

Under the stated balanced-radius and cap hypotheses with nearly all
parities, a fixed improvement below $\sqrt{8\log 2}$ would require
$\exp(\Omega(d^2))$ initial holes or short failure pairs. This follows
quantitatively from (1): if $\log D\le\xi d^2$ for sufficiently small
fixed $\xi>0$, its loss in $\log k$ is at most $2\xi d+O(\log d)$ and
the condition on $r$ still holds. Merely changing how far-apart
pairs are treated, or changing the shapes of the later layers while
preserving the short conflicts, cannot achieve such an improvement.
This leaves open schemes with highly incomplete local midpoint
relations; no unrestricted bound on $g(n)$ follows.
