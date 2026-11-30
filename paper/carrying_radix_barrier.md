# Carrying radix projections of dyadic balls

In the usual integer realization of [Ruzsa's construction](https://doi.org/10.1007/s11139-005-0826-4)
the radix is chosen large enough to rule out carries. A smaller radix
can create new conflicts and even leave the host size unchanged in
small instances. However, a single uniform radix, of **any** size,
cannot improve the leading constant for the standard balanced
dyadic lattice balls.

## The projection bound

Fix $0<a<b$, let $e^{ad}\le R\le e^{bd}$, and set $s_0=R^2$,
an integer. Let $\Lambda$ be $\mathbb Z^d$ or the checkerboard lattice
$D_d=\{x\in\mathbb Z^d:\sum_j x_j\equiv0\pmod2\}$. Take $\tau=1$
in the first case and $\tau=2$ in the second. Put $s_i=s_0-\tau i$
and use every layer with $s_i\ge0$. For an integer radix $B\ge2$ put
\[
 \phi_B(x)=\sum_{j=0}^{d-1}x_jB^j,\qquad
 A_B=\bigcup_{0\le i\le s_0/\tau}
       \{2^i\phi_B(x):x\in\Lambda,\ \|x\|_2^2\le s_i\}.
\]
No injectivity or preservation of non-conflicts is assumed for the
projection. Uniformly over $B$ in this model,
\[
 \log M(A_B)\ge (\sqrt{8\log 2}-o(1))\sqrt{\log |A_B|}. \tag{1}
\]

### Use layers where the effective radius fits the radix

Write $T=\min(R,B/8)$ and first assume $B\ge80\sqrt d$; for all sufficiently
large $d$ this gives $T\ge10\sqrt d$. Consider the consecutive layers
with $3T^2/4\le s_i\le T^2$. There are $\gg T^2$ of them, because
the complete schedule decreases by the constant $\tau$. In every
such layer we can select $\gg 2^d$ points of pairwise different
vector parities with a **common scalar phase**. More precisely,
there is a fixed $\nu\in\{0,1\}$ such that all normalized scalar
values in all layers are divisible by $2^\nu$, and the selected
points $x$ satisfy
\[
 \phi_B(x)\equiv 2^\nu\pmod{2^{\nu+2}},\qquad
 \phi_B(x)\ge 0.7 T B^{d-1}. \tag{2}
\]

To construct them, set $\nu=1$ if $B$ is odd and $\Lambda=D_d$,
since in this case the digit sum modulo two is zero for all host
vectors. Otherwise set $\nu=0$ and use only those parity patterns
in $\Lambda$ whose scalar value is odd. There are at least
$2^{d-2}$ allowed patterns in either case: when $B$ is even the
scalar parity is the zeroth coordinate; when $B$ is odd it is the
sum of the coordinates. For a chosen parity pattern take the last
coordinate in $[3T/4,4T/5]$ with that parity, and use $0$ or $1$ at
the other coordinates. Adjust the zeroth coordinate by an even
integer to obtain the desired residue in (2), keeping its absolute
value at most $8$. The squared norm is at most $(4T/5)^2+d+64\le
3T^2/4$ for large $d$, and the bounded low digits contribute only
$O(B^{d-2})$ to the scalar value. This proves (2).

The selected values are distinct. In a common layer, a difference
of their vectors has all digits of absolute value at most $2T<B$;
if its radix evaluation were zero, reducing successively modulo
$B$ would show all its digits are zero. Between different layers
the scalar valuations differ, by (2).

### Check conflicts against the entire projected host

For selected values from layers $i\le j$, the sum after dividing by
$2^i$ is at least $1.4TB^{d-1}$. This excludes any witness in layer
$h\le i$, even if that earlier layer is much larger. Indeed, its
normalized scalar values have absolute value at most
\[
 \sqrt{s_h}\left(\sum_{m=0}^{d-1} B^{2m}\right)^{1/2}
 \le (1-B^{-2})^{-1/2}\sqrt{T^2+\tau(i-h)}\,B^{d-1}.
\]
For $\ell\ge0$ one has $2^{-\ell}\sqrt{T^2+\tau\ell}\le T$,
since $4^\ell\ge 1+3\ell$ and $3T^2\ge\tau$. Thus the bound for
layer $h$, after the same division by $2^i$, is less than
$1.4TB^{d-1}$.

If $i<j$, the valuation of the sum is $i+\nu$, so no layer later
than $i$ can contain it. If $i=j$, the common congruence in (2) gives
valuation exactly $i+\nu+1$. Thus only layer $i+1$ is still possible.
A witness $z$ there would satisfy $\phi_B(x+y-2z)=0$. The three
vectors all have norm at most $T$, so each digit in $x+y-2z$ has
absolute value at most $4T<B$. Reducing successively modulo $B$
then forces $x+y=2z$, which is excluded by the different vector
parities. In particular, only this last test uses a carry-free
calculation; the projection as a whole may have many carries.

Thus we have selected an independent set of size $\gg 2^dT^2$.
For $B\ge80\sqrt d$ this gives
\[
 \log M(A_B)\ge d\log 2+2\log\min(R,B)-O(1). \tag{3}
\]

### Size and the very small radix case

When $B\le R$, the absolute value of an unscaled scalar in any layer
is at most $U=2R B^{d-1}$. There are $O(R^2)$ layers, each with at
most $1+2U$ integer values. When $B>R$ instead bound by the number
of unscaled vectors per layer, at most $(2\lfloor R\rfloor+1)^d$.
Both cases give
\[
 \log |A_B|\le d\log\min(R,B)+O_b(d). \tag{4}
\]
For $B<80\sqrt d$ this is $O_b(d\log d)$. In that case $A_B$ contains
points of $\gg R^2$ distinct scalar valuations: use $2^i\phi_B(e_0)$
in $\mathbb Z^d$, or $2^i\phi_B(2e_0)$ in $D_d$, through the layers
of squared radius at least $4$. Any primitive part of a nonzero
scalar host value has absolute value at most $U$. Keep one point
per valuation at gaps at least $\lceil\log_2(2U+1)\rceil$; their
sums have the lower valuation but a primitive part exceeding $U$
in absolute value. These points are independent, giving
$\log M(A_B)\ge 2\log R-O_b(\log d)\gg_a d$. This is stronger than
(1) in the small-radix case.

For the other radices combine (3) and (4) using
$(d\log 2+2\log\min(R,B))^2\ge8\log2\,d\log\min(R,B)$.
The $O_b(d)$ term in (4) is $o(d\log\min(R,B))$ in this case,
uniformly over the allowed radices. This proves (1).

## Mixed radices cannot change the square-root exponent

Now let $B_1,\ldots,B_{d-1}\ge2$ be arbitrary integer radices,
with weights $w_0=1$ and $w_j=B_j w_{j-1}$. Use the same full
dyadic tower, projected by $\phi(x)=\sum_j w_jx_j$, to form $A$.
Let $q$ be the number of distinct values among $\min(B_j,R)$,
for $1\le j\le d-1$. Then uniformly over all choices of radices,
\[
 \log M(A)\ge
 \left(\sqrt{4(1+1/q)\log2}-o(1)\right)\sqrt{\log|A|}. \tag{5}
\]
Thus these projections still cannot beat the square-root exponent,
even with $q$ growing. For more than one radix the leading constant
in (5) need not equal Ruzsa's constant.

**Count the scalar values.** For a vector $x$ in the initial ball,
write $q_0=0$ and perform Euclidean division
\[
 x_j+q_j=a_j+B_{j+1}q_{j+1},\qquad 0\le a_j<B_{j+1},
 \qquad (0\le j<d-1).
\]
Here $q_j$ denotes a carry, not the number $q$ of distinct radices.
Inductively $|q_j|\le R+2$, since $B_{j+1}\ge2$. The remainder $a_j$
has at most $\min(B_{j+1},4R+5)$ possibilities, as $x_j+q_j$ has
absolute value at most $2R+2$. The final signed digit $x_{d-1}+q_{d-1}$
has at most $4R+5$ possibilities. This applies to each of the
$O(R^2)$ layers. Consequently
\[
 \log|A|\le \sum_{j=1}^{d-1}\log\min(B_j,R)+O_b(d). \tag{6}
\]

**Obtain independent sets at every scale.** Fix $T$ with
$10\sqrt d\le T\le R$, and partition the digits into blocks by
cutting between indices $j-1$ and $j$ whenever $B_j>8T$. Write $m$
for the number of blocks. A block has its own integer radix value,
using relative weight $1$ on its first coordinate. The vector of
its block parities is a surjective linear map
$P:\mathbb F_2^d\to\mathbb F_2^m$, since the first digit of each
block has relative weight $1$.

As in (2), select a common scalar phase. If some lattice parity
pattern has odd scalar value, set $\nu=0$ and restrict to parity
patterns with odd scalar value. If no pattern does, set $\nu=1$
and use all lattice parity patterns. In either case there are at
least $2^{d-2}$ eligible patterns, since the checkerboard condition
and the scalar oddness condition each impose at most one linear
constraint. Therefore they give at least $2^{m-2}$ distinct block
parities (the fibers of $P$ have size $2^{d-m}$). Use one vector
pattern per block parity. Take the last coordinate in
$[3T/4,4T/5]$ with its prescribed parity, and choose small lower
digits as in the uniform case, including the phase adjustment at
coordinate zero. This gives $\phi(x)\equiv2^\nu\pmod{2^{\nu+2}}$,
$\|x\|^2\le3T^2/4$ and $\phi(x)\ge0.7Tw_{d-1}$. For the last
inequality use $\sum_{j<d-1}w_j\le w_{d-1}$, which holds since all
radices are at least $2$.

Use these representatives in every layer with
$3T^2/4\le s_i\le T^2$. Sums again miss all earlier layers by size:
the scalar support there is bounded using
$(\sum_j w_j^2)^{1/2}\le\sqrt{4/3}w_{d-1}<1.4w_{d-1}$ and the
same radius comparison as before. The scalar phase rules out all
later layers for cross-layer sums and leaves only a possible witness
at $i+1$ for a same-layer sum.

For such a witness, set $u=x+y-2z$, so $\phi(u)=0$ and every
coordinate of $u$ has absolute value at most $4T$. The radix-zero
condition gives integer carries satisfying
$u_j+q_j=B_{j+1}q_{j+1}$ and $u_{d-1}+q_{d-1}=0$; again start at
$q_0=0$. Now $|q_j|\le4T$ by induction, and hence $q_j=0$ at
every cut $B_j>8T$. The equation therefore holds independently
in each block. This is impossible because the selected points
have different block parities, while the block value of $2z$ is
even. The same argument with $u=x-y$ shows that representatives
in a given layer have different scalar values; different layers
have different scalar valuations. Thus
\[
 \log M(A)\ge m\log2+2\log T-O(1). \tag{7}
\]

**Integrate over the scales.** Put $K=\log M(A)$ and let
$N(t)=\#\{j:\log\min(B_j,R)\ge t\}$. For
$t_0=\log(160\sqrt d)\le t\le\log R$, take $T=e^t/16$ in (7).
Every radix counted by $N(t)$ gives a cut, so
$N(t)\log2+2t\le K+O(1)$. Also $K\ge2\log R-O(1)$ by (7)
at radius $R$. The sum in (6) is exactly the area under $N$;
the part from $0$ to $t_0$ costs only $O(d\log d)$.

On $[t_0,\log R]$ the function $N$ is constant between its at most
$q$ positive step heights. If their endpoints are $t_0=u_0<u_1<
\cdots<u_l$ with $l\le q$, set $v=u_l-t_0$ and
$\Delta_j=u_j-u_{j-1}$. Bound each step by evaluating (7) at its
right endpoint $u_j$ (the count uses $\ge$). Its contribution,
multiplied by $\log2$, is at most $\Delta_j(K+O(1)-2u_j)$.
Summing and using $\sum_j\Delta_j^2\ge v^2/q$ bounds this area by
\[
 (K+O(1))v-v^2-\sum_j\Delta_j^2
 \le \frac{(K+O(1))^2}{4(1+1/q)}.
\]
If there are no steps above $t_0$, their area is zero. The error
$O_b(d\log d)$ is $o(K^2)$ since $K\gg_a d$. Combining with (6)
proves (5).

## Finite effect and scope

The effect of carries at finite size is real. Using the exact
conflict-graph solver in `code/search_dyadic_perturbations.py`, the
$\mathbb Z^3$ tower of squared radii $4,3,2,1$ gives $(|A|,M(A))=(77,15)$
with a carry-free radix and $(77,13)$ with radix $6$. The $\mathbb Z^4$
tower of squared radii $3,2,1$ gives $(105,21)$ and $(105,19)$
respectively. In both examples the smaller radix is injective on the
vector host but adds conflicts. See the exact verification script
`code/check_carrying_radix.py`.

The leading-constant question for arbitrary mixed radices is not
settled by (5): at the radius where the smaller bases stop producing
carries, volume from the larger bases may already have been lost.
The proofs also use the full radius schedule and standard ball shapes.
These limitations do not give examples improving the asymptotic
order of Problem #787.

## A scalar interval can contain nearly all the mass in the exponent

There are positive integer hosts of size \(n\to\infty\) containing
an interval of length \(L\ge n\exp(-O(\sqrt{\log n}))\), while
\[
 M(A)\le\exp\big((\sqrt{8\log 2}+o(1))\sqrt{\log n}\big).
\]
Thus the mere presence of a very long, even full, arithmetic
progression does not imply a bound \(M(A)\ge L^{c}\) for any fixed
\(c>0\).

For the construction take dimension \(d\), \(R=\lfloor 2^{d/2}\rfloor\),
and the standard \(\mathbb Z^d\) tower with squared radii
\(R^2,R^2-1,\ldots,0\), translated in normalized coordinates by
\(c=(R+1,\ldots,R+1)\). Project by the radix
\(B=\lfloor R/(2\sqrt d)\rfloor\). Any independent set in the
scalar image lifts by choosing one preimage per vertex to an
independent set in the vector host, since each vector conflict
would give a scalar conflict. The parity argument on each layer
therefore bounds \(M(A)\) by \((R^2+1)2^d\), whether or not the
radix map is injective.

The first layer contains \(c+\{0,\ldots,B-1\}^d\), whose image
is a full interval of length \(L=B^d\). A normalized layer's
scalar image is in an interval of length \(O(R B^{d-1})\),
by summing the geometric progression of coordinate weights.
Hence
\[
 L\le n\ll (R^2+1)R B^{d-1},\qquad
 \log(n/L)=O(d),\qquad
 \log n=\tfrac12(\log 2)d^2+O(d\log d).
\]
These estimates give the claims.
