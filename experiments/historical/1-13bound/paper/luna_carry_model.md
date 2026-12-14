# Carry multiplicity in a long progression core

This note isolates one precise limitation of radix compression and a
quantitative hypothesis that would still suffice at the Ruzsa scale. It
does not prove an unrestricted bound for Problem #787.

## 1. The exact carry count for an interval

Let $I=a+q[0,N-1]\subset\mathbb Z$, with $q>0$, and choose an integer
radix $B\ge2$. Put $d=\lceil\log_B N\rceil$ (increase $d$ to $1$ if
needed) and encode the normalized index $u$ by its base-$B$ digit vector

\[
 \psi(u)=(u_0,\ldots,u_{d-1})\in[0,B-1]^d,
 \qquad u=\sum_{j=0}^{d-1}u_jB^j.
\]

This is injective on $[0,N-1]$. For any fixed actual witness $w$, all
representations $x+y=w$ with $x,y\in I$ have the same index sum

\[
 m=(w-2a)/q=u+v.
\]

The image pair-sum is the vector $\psi(u)+\psi(v)$, whose coordinates lie
in $[0,2B-2]$. The number of distinct such vectors for this one $m$ is
at most $2^d$. Indeed, if $m_j$ are the canonical base-$B$ digits of
$m$, then the digit sums $s_j=u_j+v_j$ satisfy

\[
 s_j+c_{j-1}=m_j+B c_j,\qquad c_{-1}=0,\qquad c_j\in\{0,1\}.
\]

Once the $d$ carry bits are specified, all $s_j$ are determined.
Consequently a long interval always has a small-side digit model, but the
naive pointwise carry multiplicity is exponential in its digit dimension.

This exponential dependence is attained in aggregate, up to constants,
inside a Ruzsa tower. Take even $d$, $R=2^{d/2}$,
$B=\lfloor R/(2\sqrt d)\rfloor$, the radix map
$\pi_B(x)=\sum_jx_jB^j$, and the standard unshifted tower

\[
 A=\bigcup_{i=0}^{R^2}
 \{2^i\pi_B(x):x\in\mathbb Z^d,\ \|x\|_2^2\le R^2-i\}.
\]

Let $h=\lfloor R/2\rfloor$ and $c_0=(0,\ldots,0,h)$. For all large $d$,
every point $c_0+x$ with $x\in[0,B-1]^d$ lies in the initial ball, since

\[
 (d-1)(B-1)^2+(h+B-1)^2<R^2-1.
\]

Thus the first layer contains the full interval

\[
 S=\pi_B(c_0+[0,B-1]^d)=C+[0,B^d-1],
 \qquad C=hB^{d-1}.
\]

Here $C/B^d=h/B\sim\sqrt d$, so $C>B^d$ for large $d$. Moreover,
the whole elementwise doubled interval $2S$ lies in the next layer:
each $2(C+u)=2\pi_B(c_0+x)$, where $u=\pi_B(x)$ and
$x\in[0,B-1]^d$, is witnessed by $c_0+x$ in the radius-$(R^2-1)$
ball. In particular all these witnesses are external to $S$.

Consider the base-$B$ coordinate box of possible pair-sums
$s=x+y\in[0,2B-2]^d$. At least half of these vectors satisfy
$\pi_B(s)\equiv0\pmod2$: if $B$ is even this is the parity of $s_0$;
if $B$ is odd it is the parity of $\sum_j s_j$. There are at least
$(2B-1)^d/2$ such vectors. Exclude the at most $2^d$ corner vectors
whose every coordinate is either $0$ or $2B-2$. For any remaining
vector $s$, choose $x,y\in[0,B-1]^d$ with $x+y=s$ and $x\ne y$;
an interior coordinate of $s$ permits a distinct split.

Write $\pi_B(s)=2m$. Since
$0\le\pi_B(s)\le2(B^d-1)$, the integer $m$ has a base-$B$ digit
vector $z\in[0,B-1]^d$. The sum of the corresponding two vertices of
$S$ is

\[
 (C+\pi_B(x))+(C+\pi_B(y))
 =2C+\pi_B(s)=2(C+m)=2\pi_B(c_0+z).
\]

The vector $c_0+z$ lies in the radius-$(R^2-1)$ ball by the same
coordinate estimate as above. Hence this sum is an actual next-layer
witness in $A$, outside $S$. Distinct $s$ give distinct digitwise
pair-sum labels. If

\[
 \mathcal Q=\{\psi(u)+\psi(v):u,v\in S,\ u\ne v,\ u+v\in A\},
 \qquad
 v=|(S\mathbin{\hat+}S)\cap A|,
\]

then

\[
 |\mathcal Q|\ge (2B-1)^d/2-2^d,\qquad v\le2B^d-1,
 \qquad |\mathcal Q|/v\gg2^d.
\]

The last estimate uses $d/B=o(1)$. Since a witness has at most $2^d$
digitwise pair-sums, this also forces some one witness to have
$\gg2^d$ different labels. The uniform-radix bound in
paper/carrying_radix_barrier.md gives
$\log k\ge d\log2+2\log B-O(1)$ for this choice of $B$, where
$k=M(A)$; lifting independent sets to the vector tower gives
$k\le(R^2+1)2^d$. Thus $\log k=\Theta(d)$ and the carry ambiguity is
$k^{1/2+o(1)}$, not $O((\log k)^C)$. This rules out a dimension-free or
polylogarithmic-in-$k$ carry-compression claim for the ordinary digit
map, while leaving open better coordinate models or compression of
only the active conflict labels.

## 2. An aggregate carry hypothesis that suffices

Here is a sufficient condition that allows external witnesses and does
not require the model to preserve individual equalities. Let $A\subset\mathbb Z$,
$|A|=n$, $k=\max(2,M(A))$, and $S\subseteq A$, $|S|=s\ge2k$.
Suppose an injective map $\psi:S\to\mathbb Z^d$ puts the image in a
coordinate box whose $i$-th side has at most $W_i+1$ integer points.
Define the active pair-sum labels

\[
 \mathcal Q=\{\psi(x)+\psi(y):x,y\in S,\ x\ne y,\ x+y\in A\}.
\]

If, for fixed constants $C_0,C_1,C_2$,

\[
 s\ge n/k^{C_0},\qquad \max_i W_i\le k^{C_1},\qquad
 |\mathcal Q|\le n k^{C_2},
 \tag{1}
\]

then

\[
 \log n=O_{C_0,C_1,C_2}((\log(2k))^2).
 \tag{2}
\]

**Proof.** Turán's theorem applied to the conflict graph induced on $S$
gives at least $s^2/(2k)$ ordered distinct conflicting pairs. For each
$q\in\mathcal Q$, let $r(q)$ count such ordered pairs with image sum
$q$. The additive energy of $X=\psi(S)$ obeys

\[
 E(X)\ge\sum_{q\in\mathcal Q}r(q)^2
 \ge \frac{s^4}{4k^2|\mathcal Q|}
 =\frac{s^3}{4k^2|\mathcal Q|/s}.
\]

Polynomial Balog--Szemerédi--Gowers therefore gives a nonempty
$U\subseteq X$ with $|U|\ge s\exp(-O(\Lambda))$ and
$K_U:=|U-U|/|U|\le\exp(O(\Lambda))$, where

\[
 \Lambda=\log(2+k^2|\mathcal Q|/s)=O_{C_0,C_2}(\log(2k))
\]

by (1). The standard Plünnecke dilation estimate
$|U-2^bU|\le K_U^{3b}|U|$ holds for every integer $b\ge1$.
Choose $2^b>\max_i W_i$. Since each coordinate of $U$ ranges over an
interval of width at most $W_i$, the map
$(u,v)\mapsto u-2^bv$ is injective on $U^2$, so
$|U|^2\le K_U^{3b}|U|$. Thus

\[
 \log s\le O((b+1)\Lambda)
 =O_{C_1,C_2}((\log(2k))^2).
\]

Finally $n\le k^{C_0}s$, proving (2). No witness is deleted: only the
number of distinct image sums of actual ambient conflict pairs enters.
$\square$

For a digit-coded progression core, the pointwise carry bound above
gives $|\mathcal Q|\le H v$, where $H\le2^d$ and
$v=|(S\mathbin{\hat+}S)\cap A|\le n$. Consequently it suffices that
$s\ge n/k^{O(1)}$, the radix width $B\le k^{O(1)}$, and either
$d=O(\log k)$ (hence $H\le k^{O(1)}$) or, more directly, that the
active carry labels satisfy $|\mathcal Q|\le nk^{O(1)}$. The Ruzsa
interval core above has $d=\Theta(\log k)$; its exponential-in-$d$
carry count is still polynomial in $k$, exactly the scale permitted by
this criterion.

## 3. What remains open in this subcase

The ambient hypothesis $M(A)\le k$ alone has not here been shown to
force a large progression core with bounded radix width and
$|\mathcal Q|\le nk^{O(1)}$. The interval example shows why replacing
that aggregate requirement by a dimension-free or polylogarithmic-in-
$k$ pointwise carry bound is too optimistic. A useful next target is
therefore not “eliminate carries,” but prove that the carry patterns
realized by the actual conflict pairs in a large core have only
$nk^{O(1)}$ distinct image sums (or produce another model with this
property). This statement keeps external witnesses and is quantitatively
strong enough to give the Ruzsa-scale quasipolynomial bound.
