# Sparse thinning still rigidifies the first interval fibre

**Date:** 2026-12-06. Fix $a,\gamma>0$ and thin the carry-enabled scalar
Ruzsa tower from
[`luna_carry_rank_robustness_2026-12-05.md`](luna_carry_rank_robustness_2026-12-05.md)
independently with probability $p=e^{-\gamma d}$. Although a vanishing
fraction of each full interval fibre remains, with probability tending
to one every injective map preserving all retained actual witnesses is
affine on the entire retained grade-zero fibre. The same event gives
$M(A_p)=\exp(\Theta(d))$, and shows that long grade-zero arithmetic
progressions have vanishing retained density. These are structural
statements about the thinned host, not a disproof of the Erdős--Moser
order.

## Setup and scale separation

Keep the notation
\[
 R=\lceil e^{ad}\rceil,\quad
 L=\left\lfloor\frac{\sqrt R}{10d}\right\rfloor,\quad
 Q=2L+1,\quad H=\frac{Q^d-1}{2},\quad G=20Q^d,
\]
and $I=[-H,H]\cap\mathbb Z$. The map
$\phi(u)=\sum_{j=0}^{d-1}Q^ju_j$ identifies
$P=[-L,L]^d\cap\mathbb Z^d$ with $I$. The tower has grades
\[
 A_i=\{2^i(G+\phi(u)):u\in F_i\},\qquad
 F_i=P\cap\{u:\|u\|_2^2\le R-i\},\quad 0\le i\le R.
\]
Let $A_p$ retain each vertex of $A=\bigcup_i A_i$ independently with
probability $p$. The full grades $i=0,1$ are both the interval
$2^i(G+I)$, and all $i\le B=R-dL^2$ are full. Write $N=|A|$ and
$k=M(A_p)$. From the construction,
\[
 \log H=\frac a2d^2-O_a(d\log d),\qquad
 \log N=\frac a2d^2+O_a(d\log d).
 \tag{1}
\]
In particular, for each fixed $r$, $Hp^r/\log H\to\infty$.
Also $H/G<1/40$, so the scalar support intervals of distinct grades
are disjoint.

Define independent Bernoulli subsets of the normalized interval by
\[
 X_0=\{m\in I:G+m\in A_p\},\qquad
 X_1=\{t\in I:2(G+t)\in A_p\}.
\]
Whenever $m,n\in X_0$ are distinct, have the same parity, and
$t=(m+n)/2\in X_1$, the tower contains the actual retained witness
\[
 (G+m)+(G+n)=2(G+t). \tag{2}
\]
Let $\Psi:A_p\to V$ be an injective map to a $\mathbb Q$-vector space
that preserves every retained witness equation. Set
$f(m)=\Psi(G+m)$ and $g(t)=\Psi(2(G+t))$ on $X_0,X_1$.

## Affine rigidity on all retained grade-zero labels

For $\sigma\in\{0,1\}$ put
\[
 J_\sigma=\{u\in\mathbb Z:2u+\sigma\in I\},\qquad
 U_\sigma=\{u\in J_\sigma:2u+\sigma\in X_0\}.
\]
Then $|J_\sigma|=H+O(1)$. The following events hold simultaneously
with probability $1-o(1)$.

### Common increments

For $1\le h\le H/8$ and $u\in U_\sigma$ with $u+h\in U_\sigma$,
write
\[
 \Delta_h^\sigma(u)=f(2(u+h)+\sigma)-f(2u+\sigma).
\]
For every $\sigma,h$ and every two valid bases $u,v$, these increments
are equal. To see this, the case $u=v$ is trivial. Otherwise consider
mediator indices $z$ such that $z,z+h\in J_\sigma$. The target
indices
\[
 t_u(z)=u+z+h+\sigma,\qquad t_v(z)=v+z+h+\sigma
\]
automatically belong to $I$: each is the midpoint of two labels from
$I$. There are $|J_\sigma|-h\gg H$ candidates. Discard the $O(1)$ indices where a mediator endpoint
coincides with one of the four fixed endpoints, or where a proposed
source pair has equal endpoints. For each remaining $z$, the four
additional vertices
\[
 2^0(G+2z+\sigma),\quad 2^0(G+2(z+h)+\sigma),\quad
 2^1(G+t_u(z)),\quad 2^1(G+t_v(z))
\]
are distinct. Each of their four normalized coordinates is an injective
function of $z$. Thus each candidate support intersects only $O(1)$
other supports: each vertex belongs to at most four candidates (one per
injective map), so each support intersects at most $16$ others. A greedy
selection gives $\gg H$ pairwise support-disjoint candidates.

Condition on the fixed endpoints being retained. Each selected candidate
is successful when its two mediator vertices and its two target vertices
are retained, an event of probability $p^4$. The candidates are
independent, so the probability that none succeeds is at most
$\exp(-c_1Hp^4)$. A successful $z$ gives the two distinct-summand
equations
\[
\begin{aligned}
 f(2u+\sigma)+f(2(z+h)+\sigma)&=g(t_u(z)),\\
 f(2(u+h)+\sigma)+f(2z+\sigma)&=g(t_u(z)),
\end{aligned}
\]
and the analogous pair with $v$. Subtraction yields
$\Delta_h^\sigma(u)=\Delta_h^\sigma(z)=\Delta_h^\sigma(v)$.
There are $O(H^3)$ choices of $(\sigma,h,u,v)$, whence the union bound
is $O(H^3e^{-c_1Hp^4})=o(1)$. The endpoint-conditioning bound is
uniform; overlapping fixed pairs (for example $v=u+h$) cause no issue,
since candidate mediator endpoints were excluded from all fixed
endpoints. The only trivial case is $u=v$.

### Additivity and bridging the retained gaps

Write the common increment as $a_\sigma(h)$. For each pair
$h,g\ge1$ with $h+g\le H/8$, there are $\gg H$ indices $u$ for
which $u,u+h,u+h+g\in J_\sigma$. Among them choose $\gg H$
pairwise-disjoint triples of source indices; each is retained with
probability $p^3$. Hence, except with probability
$O(H^2e^{-c_2Hp^3})=o(1)$, every such $(\sigma,h,g)$ has a retained
triple. Telescoping its two increments gives
\[
 a_\sigma(h+g)=a_\sigma(h)+a_\sigma(g).
\]
Consequently $a_\sigma(h)=h\theta_\sigma$ for all $1\le h\le H/8$,
where $\theta_\sigma=a_\sigma(1)$.

The longest run of unretained indices in either $U_\sigma$ is at most
\[
 D=\left\lceil 5p^{-1}\log H\right\rceil < H/8
 \tag{3}
\]
with probability $1-o(1)$: a fixed length-$D$ interval is empty with
probability at most $e^{-pD}$, and there are $O(H)$ intervals. For
consecutive retained indices $u<u'$ we therefore have
$h=u'-u\le H/8$. Summing the common increments across the retained
indices gives constants $b_\sigma\in V$ such that
\[
 f(2u+\sigma)=b_\sigma+u\theta_\sigma\qquad(u\in U_\sigma).
 \tag{4}
\]
This covers every retained source point, including those near the
endpoints of $I$.

### Tying the two parity classes

For every $|t|\le H/8$ and each $\sigma$, there are $\gg H$
pairwise endpoint-disjoint decompositions
\[
 t=u+v+\sigma,\qquad 2u+\sigma,2v+\sigma\in I,
 \quad u\ne v.
\]
For example, take $u$ in an interval of length $\gg H$ inside
$[-H/3,-H/4]$ and set $v=t-\sigma-u$; then $v$ lies in a disjoint
positive interval inside $J_\sigma$. Each decomposition is retained
with probability $p^2$. A union bound over all $O(H)$ central targets
and both parities shows that every such $t$ has a retained decomposition
in each parity, with failure probability $O(He^{-c_3Hp^2})=o(1)$.
Also, $X_1$ contains two consecutive central targets $t,t+1$ with
probability $1-o(1)$, by testing $\gg H$ disjoint consecutive pairs.

For either of these retained targets, (2) and (4) give
\[
 g(t)=2b_0+t\theta_0=2b_1+(t-1)\theta_1.
\]
Using both $t$ and $t+1$ yields $\theta_0=\theta_1=:\theta$ and
$b_1=b_0+\theta/2$. Therefore
\[
 \boxed{\ f(m)=b_0+\frac m2\theta\quad\text{for every }m\in X_0.\ }
 \tag{5}
\]
This event is combinatorial and does not depend on $\Psi$, so (5) holds
simultaneously for every witness-preserving map. Injectivity and
$|X_0|\ge2$ imply $\theta\ne0$.

The diagonal exclusions above ensure every used sum has distinct
summands. The mediator and decomposition sets stay inside $I$ by their
central/intersection constructions; no equation is used beyond the
interval boundary. Since $Hp^4\gg\log H$, all displayed failure
probabilities vanish even for $p=e^{-\gamma d}$.

## Independence number of the full thinned host

Let $J=R2^d+1$ be the number of original grade/parity cells, including
the terminal singleton. Each nonterminal cell is a clique in the full
host: two distinct vectors in the same coordinate-parity class have an
integral midpoint in the next grade, and the scalar encoding preserves
that actual sum. Cross-grade scalar conflicts may also occur, but can
only reduce independent sets.

Use the distinct-pair-sum Sidon extraction lemma: every $m$-element
subset of a torsion-free group contains a subset of size at least
$m^{1/3}/5$ whose sums over unordered distinct pairs are all different.
Indeed, a nontrivial collision uses four vertices (a shared endpoint
cancels), and there are at most $m^3$ such four-sets. Sample each point
with probability $1/(4m^{2/3})$ and delete one point per surviving
collision; expected sample size minus collision count is at least
$(63/256)m^{1/3}>m^{1/3}/5$.
For $t=\lceil C p^{-1}\log N\rceil$, the probability that some cell
contains a Sidon $t$-set that is independent in $A_p$ is at most
\[
 JN^t(1-p)^{\binom t2}
 \le \exp\!\left(\log J+t\log N-p\binom t2\right)=o(1)
 \tag{6}
\]
when $C$ is a sufficiently large absolute constant. Indeed every pair
in the set has an actual witness in the next grade, the Sidon property
makes those $\binom t2$ witness labels distinct, and independence
requires all of them to be deleted. The Sidon extraction lemma then
implies that each cell contributes at most $O(t^3)$ vertices to an
independent set. Hence, with probability $1-o(1)$,
\[
 k=M(A_p)\le O(Jt^3)=\exp(O_{a,\gamma}(d)).
 \tag{7}
\]

For the reverse inequality, every full grade $0\le i\le B$ has
$H+O(1)$ choices of odd $m\in I$. Since $G$ is even, each gives a host
vertex $2^i(G+m)$ of exact 2-adic valuation $i$. The probability that a
given full grade has no retained such vertex is at most $e^{-pH/2}$;
a union bound over $R+1$ grades shows that all full grades have one
with probability $1-o(1)$. Thus at least $B+1$ distinct 2-adic
valuations occur in the full thinned host. For each occupied valuation
$r$, choose the largest host element $x_r$ with $v_2(x_r)=r$. If
$r<s$, then $v_2(x_r+x_s)=r$ and $x_r+x_s>x_r$. It cannot be a host
element: any such element would have valuation $r$ and exceed the chosen
largest one. Hence these representatives form an independent set, and
\[
 k\ge B+1=\Theta(R)=\exp(\Omega_a(d)).
 \tag{8}
\]
Together (7)--(8) give $k=\exp(\Theta_{a,\gamma}(d))$.

## The affine witnesses survive reachability pruning

For each grade let
\[
 X_i=\{m\in\phi(F_i):2^i(G+m)\in A_p\},\qquad
 Y_0=X_0,\qquad
 Y_{i+1}=X_{i+1}\cap\operatorname{Mid}(Y_i)\quad(0\le i<R),
 \tag{9a}
\]
where
$\operatorname{Mid}(S)=\{(m+n)/2\in\mathbb Z:m,n\in S,\ m\ne n\}$.
Set $Y_{R+1}=\varnothing$. In particular the $Y_1$ targets used in
the affine-rigidity proof are present: every retained midpoint of a
pair from $Y_0=X_0$ is, by definition, in $Y_1$.

Let $\alpha_i$ be the independence number of the graph on $Y_i$ with an
edge when the scalar midpoint belongs to $Y_{i+1}$, and set
$K_Y=\sum_i\alpha_i$. A sum of two grade-$i$ vertices lies in the
support interval for grade $i+1$, which is disjoint from every other
grade's support. It is a host vertex exactly when its normalized scalar
midpoint is integral and retained there. Since $Y_{i+1}$ contains every
such reachable target, the local graph is the actual conflict graph
restricted to $Y_i$. Hence $\alpha_i\le k$ and
\[
 K_Y\le(R+1)k=\exp(O_{a,\gamma}(d)).
 \tag{9b}
\]

For the lower bound choose
\[
 D_* =\left\lceil 5p^{-2}\log(HR)\right\rceil,
 \qquad C_i=[-H+iD_*,H-iD_*]\cap\mathbb Z\quad(0\le i\le B).
\]
Here $BD_*=o(H)$, so $|C_i|\ge H$ for all $i\le B$ when $d$ is
large. For every $i<B$, $t\in C_{i+1}$ and $1\le h\le D_*$, both
$t-h,t+h$ lie in $C_i$. These $D_*$ predecessor pairs are
endpoint-disjoint, and each is retained in grade $i$ with probability
$p^2$. Thus
\[
 \Pr[\text{no retained predecessor pair for a fixed }(i,t)]
 \le(1-p^2)^{D_*}\le(HR)^{-5}.
\]
A union bound over $O(HR)$ pairs $(i,t)$ shows that every raw retained
$t\in X_{i+1}\cap C_{i+1}$ is reachable from two points of
$X_i\cap C_i$. Inductively,
$X_i\cap C_i\subseteq Y_i$ for all $i\le B$. Also, with probability
$1-o(1)$ every $X_i\cap C_i$ is nonempty: the failure probability per
grade is at most $e^{-pH}$, and $R e^{-pH}=o(1)$. Therefore
\[
 K_Y\ge B+1=\Theta(R)=\exp(\Omega_a(d)),
 \qquad K_Y=\exp(\Theta_{a,\gamma}(d)).
 \tag{9c}
\]

The chain has an exact carry-free dyadic guard if desired: use the
vector vertices
$v_{i,m}=(2^i,2^i(G+m))$ for $m\in Y_i$. Cross-grade pairs cannot have
power-of-two first coordinate, and a same-grade pair sums to a vertex
of grade $i+1$ exactly when its normalized scalar midpoint is in
$Y_{i+1}$. A radix larger than twice every coordinate gives a positive
integer encoding with the same conflict graph, so its independence
number is exactly $K_Y$. This guarded chain is auxiliary; $A_p$ above
remains the full carry-enabled scalar host.

## Grade-zero progressions have vanishing retained density

For every fixed $p=e^{-\gamma d}$, with probability $1-o(1)$ every
nonconstant integer arithmetic progression of length $\ell\ge2$ contained
in the grade-zero interval $G+I$ has at most
\[
 C\bigl(p\ell+\log H\bigr)
 \tag{9}
\]
retained points, for an absolute sufficiently large $C$. There are
$O(H^3)$ possible progressions (choose the first term, nonzero integer
step, and length). For any one, the retained count is $\operatorname{Bin}(\ell,p)$.
If $s=C(p\ell+\log H)\le\ell$, Chernoff's bound gives
\[
 \Pr[\operatorname{Bin}(\ell,p)\ge s]
 \le\left(\frac{ep\ell}{s}\right)^s\le2^{-s};
\]
if $s>\ell$, (9) is automatic. Taking $C$ large enough makes the
union bound over $O(H^3)$ progressions tend to zero.

Since $k\ge\Theta(R)$, for every fixed $\varepsilon>0$ and every
length $\ell\ge k^\varepsilon$,
\[
 \frac{C(p\ell+\log H)}{\ell}
 =O\!\left(p+\frac{\log H}{k^\varepsilon}\right)=o(1).
 \tag{10}
\]
Thus no grade-zero scalar AP of length at least $k^\varepsilon$ has
constant retained density. The same conclusion controls the intersection
of an arbitrary nonconstant real-vector AP with the affine image of
$X_0$ in any injective exact model. The image lies on the line
$\ell_0=\{b_0+(m/2)\theta:m\in\mathbb R\}$. A different AP line meets
$\ell_0$ at most once. If the lines coincide, write the AP terms as
$b_0+((\beta+j\delta)/2)\theta$, $0\le j<\ell$, with $\delta\ne0$.
If there are at least two grade-zero hits, then $\delta\in\mathbb Q$;
write $\delta=r/s$ in lowest terms. Integral scalar slots occur in
one residue class modulo $s$, and those slots form a subprogression
whose scalar coordinates are an integer AP. Restrict to the consecutive
block of such slots lying in $I$, of length $q\le\ell+1$; if $y$ of
them are retained, (9) gives $y\le C(pq+\log H)$. If the original
length-$\ell$ vector AP had at least $\eta\ell$ hits in $X_0$ for fixed
$\eta>0$, then $q\ge y\ge\eta\ell$ and $q\le\ell+1$, so
$y/q\ge\eta/2$ for large $\ell$. For $\ell\ge k^\varepsilon$ we also
have $q\ge\eta k^\varepsilon$, while (9) forces
$y/q\le C(p+\log H/q)=o(1)$, a contradiction. This is a grade-zero
constant-density obstruction only; it does not rule out all
polynomial-size subsets or all polynomial densities in other layers.
