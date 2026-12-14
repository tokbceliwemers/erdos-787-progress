# Completion budget forces affine rank

**Date:** 2026-12-06. The ordinary midpoint completion of a finite set in a
rank-$r$ saturated affine lattice has budget at least a constant multiple of
$|X|^{1/r}$. In particular, a Ruzsa-scale initial set of size
$\exp(\Theta((\log K)^2))$ cannot have polynomial-in-$K$ completion budget
unless its affine rank is $\Omega(\log K)$. The sparse carry-enabled tower
from [`luna_sparse_affine_rigidity_2026-12-06.md`](luna_sparse_affine_rigidity_2026-12-06.md)
exhibits the opposite geometry: with high probability, even after
$\Theta(Hp^4)$ adversarial deletions, all exact witness-preserving integer
models put its surviving grade-zero labels on one affine line. Thus completing
that grade-zero set has superpolynomial budget. The deletion statement is for
near-all cores, not arbitrary polynomially sparse subsets.

## Completion lower bound

Let $X\ne\varnothing$ be finite in an affine lattice $x_0+L$, where $L$ is
saturated of rank $r\ge1$. Define
\[
 F_0=X,\qquad F_{i+1}=\{(x+y)/2:x,y\in F_i,\ x\ne y,\ (x+y)/2\in x_0+L\},
\]
and stop at the first empty layer. Write $\alpha_i$ for the independence
number of the actual midpoint-witness graph on $F_i$, and
$K_{\rm comp}=\sum_{F_i\ne\varnothing}\alpha_i$. Since each nonempty layer
has $\alpha_i\ge1$, it suffices to count nonempty layers.

**Proposition.** There is an absolute $c>0$ (for example $c=1/64$) such that
\[
 K_{\rm comp}\ge c|X|^{1/r}.
 \tag{1}
\]

**Proof.** Identify $L$ with $\mathbb Z^r$. If
$n=|X|\ge4\cdot2^r+1$, set
\[
 h=\left\lfloor r^{-1}\log_2((n-1)/4)\right\rfloor\ge1.
\]
There are $2^{hr}\le(n-1)/4$ residue classes modulo $2^hL$. If each held at
most four points of $X$, then $n\le4\cdot2^{hr}\le n-1$; hence one class
contains five distinct points. The five-point depth lemma in
[`luna_sparse_full_midpoint_depth_2026-12-05.md`](luna_sparse_full_midpoint_depth_2026-12-05.md)
applies in this lattice: $F_h$ contains an arithmetic progression of length
$2^{h-1}+1$ and nonzero step. Each subsequent full midpoint layer contains
the same progression with its two endpoints removed. If $h\ge2$, this leaves
a nonempty layer through index $h+2^{h-2}$, so
\[
 K_{\rm comp}\ge h+2^{h-2}+1\ge2^{h-2}.
\]
Also $2^h>\frac12((n-1)/4)^{1/r}\ge n^{1/r}/16$, giving (1) with $c=1/64$.
When $h=1$, $F_0,F_1$ are both nonempty and $K_{\rm comp}\ge2$; the definition
of $h$ gives $n^{1/r}\le16$, so the same constant works. If
$n<4\cdot2^r+1$, then $n^{1/r}\le8$ and $K_{\rm comp}\ge1$, again enough.
For rank zero, $X$ is a singleton and the separate bound is
$K_{\rm comp}=1$.

Consequently, if $n=\exp(\Theta((\log K)^2))$ and
$K_{\rm comp}\le K^C$ for a fixed $C$, then
\[
 r\ge \frac{\log n}{C\log K+O(1)}=\Omega(\log K).
 \tag{2}
\]
The statement concerns completion in the saturated affine span, not the
ambient dimension. A guarded dyadic encoding does not evade it: the guard
separates grade transitions, while completion inside the starting affine
lattice still contains every midpoint used above.

## Rank-sensitive selective-chain bound with omissions

There is also a useful converse for a **specified selective chain**, with an
absolute omission budget. Let $F_0,\ldots,F_T$ be nonempty finite subsets of
the same rank-$r$ affine lattice $x_0+L$, let $F_{T+1}=\varnothing$, and
assume $F_{i+1}\subseteq\operatorname{Mid}_L(F_i)$, where
$\operatorname{Mid}_L$ contains the integral midpoints of distinct pairs.
Let $\alpha_i$ be the independence number of the actual witness graph,
$K=\sum_{i=0}^T\alpha_i$, and
\[
 D_i=\operatorname{Mid}_L(F_i)\setminus F_{i+1},\qquad e_i=|D_i|,
 \qquad E=\sum_{i=0}^T e_i.
 \tag{3}
\]
In particular, $D_T=\operatorname{Mid}_L(F_T)$ is included. Put $e_i=0$ for
$i>T$. If $h\ge2$ satisfies
\[
 2^{h-1}>2K+2\sum_{i\ge h}e_i,
 \tag{4}
\]
then, with an absolute implicit constant,
\[
 |F_0|\ll 2^{hr}+\sum_{t=1}^{h}2^{(r+1)t}e_{t-1}.
 \tag{5}
\]

To verify this, translate $x_0$ to zero and partition $F_0$ into its
$2^{hr}$ residue classes $a\in L/2^hL$, of sizes $m_a$. Five distinct
points in one class generate the three labelled two-point rows and their
successive row-amplifications from the five-point lemma. At stage $t$ there
are at most $C2^t$ labelled output forms, each the midpoint of a distinct
pair of preceding row points; every such label lies in the coarser class
$a\bmod 2^{h-t}L$. A tuple whose labelled forms are all present through
stage $h$ would give an AP of length $2^{h-1}+1$ in $F_h$. If $h\le T$,
the selective tail-trimming inequality gives
\[
 |F_T|\ge 2^{h-1}+1-2(T-h)-2\sum_{i=h}^T e_i
 >2(K-T+h)+1.
\]
But $F_T$ has no outgoing witness edges, so
$|F_T|=\alpha_T\le K-T$, a contradiction. If $h>T$, no tuple can be clean
through stage $T+1$: either an earlier form is omitted, or the first failure
at stage $T+1$ is charged to $D_T$. Thus every distinct five-tuple in each class has
some labelled form at stage $t\le h$ omitted in $D_{t-1}$ (only stages
$t\le T+1$ are relevant when $h>T$).

For $z\in D_{t-1}$, let $e_{t-1,a}$ count such omitted labels in the
coarsened class $a\bmod 2^{h-t}L$. For any fixed labelled form and $z$, at
most $m_a^4$ ordered five-tuples in class $a$ map to $z$: fix four inputs
and solve for one input with nonzero coefficient. The non-distinct tuples
also number at most $10m_a^4$. Hence
\[
 m_a\ll 1+\sum_{t=1}^h2^t e_{t-1,a}.
\]
Each omitted label at stage $t$ lies in exactly $2^{tr}$ lifts $a\bmod2^hL$
of its coarser class. Summing the last display over $a$ proves (5).

For example, choose
\[
 h=\left\lceil\log_2\bigl(4(K+E+1)\bigr)\right\rceil.
\]
Then (4) holds, $h=O(\log(K+E+2))$, and $2^h=O(K+E+2)$. In rank one,
(5) becomes
\[
 |F_0|\ll (K+E+2)^2(E+1). \tag{6}
\]
Thus a rank-one selective model with $|F_0|=\exp(\Theta(d^2))$ and
$K=\exp(\Theta(d))$ must have superpolynomial absolute omissions $E$;
indeed (6) forces $E\gg |F_0|^{1/3}$ once $|F_0|\gg K^3$. This is a
bound for the given selective chain in terms of its explicit $E$, not an
unconditional bound for arbitrary hosts.

## Robust rank-one obstruction in the sparse tower

Use the notation of the affine-rigidity note: $I=[-H,H]\cap\mathbb Z$,
$p=e^{-\gamma d}$, $X_0=\{m\in I:G+m\in A_p\}$,
$X_1=\{t\in I:2(G+t)\in A_p\}$. Fix $a,\gamma>0$. With probability
$1-o(1)$, $|X_0|=(2+o(1))pH$ (and each parity class has
$(1+o(1))pH$ points), $k=M(A_p)=\exp(\Theta(d))$, and
$Hp^s\gg\log H$ for each fixed $s$. Moreover
\[
 \log(pH)=\tfrac a2d^2-O(d\log d),
 \tag{7}
\]
so $pH=k^{\omega(1)}$.

Here the affine-rigidity event survives any adversarial deletion
$D\subset A_p$ with
\[
 |D|\le \beta Hp^4,
 \tag{8}
\]
for a sufficiently small fixed $\beta>0$. The details behind this robustness
are useful because the $p^4$ scale is the bottleneck. In the common-increment
argument, for every fixed parity, increment $h\le H/8$, and two surviving
source pairs, the affine-rigidity proof supplies $\gg H$ candidate mediator
supports. Each support consists of two grade-zero mediators and two
grade-one targets; a bounded-overlap greedy selection gives $\gg H$
pairwise vertex-disjoint supports. Conditional on the fixed endpoints,
their success indicators are independent Bernoulli($p^4$). Chernoff bounds
and a union bound over $O(H^3)$ endpoint configurations show that every such
configuration has at least $c_0Hp^4$ successful disjoint supports, with
probability $1-o(1)$. Choosing $\beta<c_0/2$, no deletion set in (8) can
destroy all of them. These high-probability support-count events are
simultaneous, so the conclusion is uniform over all deletion sets $D$ in
(8), not a union bound over such sets.

The other ingredients have larger margins: for every $h\le H/8$ there are
$\gg H$ disjoint candidate grade-zero pairs at distance $h$ (retained count
$\gg Hp^2$); every $(h,g)$ with $h+g\le H/8$ has $\gg H$ disjoint source
triples (retained count $\gg Hp^3$); and every central grade-one target has
$\gg H$ disjoint decompositions in each parity (retained count $\gg Hp^2$).
There are also $\gg H$ disjoint consecutive central grade-one pairs, with
$\gg Hp^2$ retained pairs. All lower-tail bounds hold simultaneously by
Chernoff and union bounds over $O(H^2)$ choices. Since $Hp^4=o(Hp^3),o(Hp^2)$,
the same deletions cannot erase these certificates. Finally, the largest
unoccupied run in either original parity-index set is
$O(p^{-1}\log H)$ w.h.p.; after deleting at most $\beta Hp^4$ points its largest gap is at
most
\[
 O((Hp^4+1)(p^{-1}\log H+1))=o(H),
\]
because $p^3\log H\to0$. Thus the increment bridges still span all remaining
grade-zero points.

Apply these surviving equations to any injective exact witness-preserving map
of $A_p\setminus D$ into an integer lattice (or a rational vector space).
The same common-increment, additivity, gap-bridging, and two-parity central
target argument gives
\[
 \Psi(G+m)=b+\frac m2\theta\qquad(m\in X_0\setminus D),\quad\theta\ne0.
 \tag{9}
\]
Every grade-one target used in these equations is still present and is the
actual midpoint of a pair of surviving grade-zero labels. Hence (9) also
holds after re-pruning the selective chain from its surviving grade zero:
all such targets belong to the first reachable layer. The integer points on
the affine line in (9) form a rank-one saturated affine lattice, regardless
of extra ambient coordinates, translation, or rescaling. Additional exact
conflict equations can only restrict the set of models and do not change this
conclusion.

With high probability $|X_0\setminus D|\ge pH$ under (8), since
$|X_0|=(2+o(1))pH$ and $Hp^4=o(pH)$. Applying (1) at rank one to this
initial set gives
\[
 K_{\rm comp}\ge c|X_0\setminus D|\ge c pH=k^{\omega(1)}.
 \tag{10}
\]
This rules out polynomial completion budget for these near-all grade-zero
cores while retaining their true witnessed sum equations. It does **not**
rule out an arbitrary $K^{-C}$-fraction subcore, and it compares (10) with the
original thinned-host $k$; deleting targets can increase the independence
number of the deleted host.
