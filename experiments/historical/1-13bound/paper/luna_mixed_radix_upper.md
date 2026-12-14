# A mixed-base obstruction to merging a short kernel parity

This note tests the proposed parity-merging step for a mixed-radix Ruzsa projection. It gives an exact pair in a standard full-radius tower for which a short kernel vector corrects the parity difference, but no projected-host witness exists in any layer. It does not give a new asymptotic upper construction or settle the mixed-radix leading constant.

## The schedule and a pair on the outer shell

Let \(K\ge1\) be an integer, choose an integer \(L\ge4K\), and use the mixed-radix weights
\[
 w_0=1,\qquad w_1=2,\qquad w_2=2L,\qquad
 \phi(z_0,z_1,z_2)=z_0+2z_1+2Lz_2.
\]
Take the standard \(\mathbb Z^3\) dyadic ball tower with squared radii
\[
 s_h=K^2+1-h,\qquad 0\le h\le K^2+1,
\]
and projected host
\[
 A=\bigcup_{h=0}^{K^2+1}
 \left\{2^h\phi(z):z\in\mathbb Z^3,\ \|z\|_2^2\le s_h\right\}.
\]
At layer \(0\), consider
\[
 x=(0,0,K),\qquad y=(0,1,K).
\]
They are distinct and lie in the radius-\(\sqrt{K^2+1}\) ball. Their parity difference is
\[
 x-y\equiv(0,1,0)\equiv v\pmod2,\qquad
 v=(2,-1,0)\in\ker\phi,\quad \|v\|_2^2=5.
\]
Thus \(v\) is precisely a short carry-kernel vector correcting their parity difference.

The two sign choices supplied by that correction are
\[
 \frac{x+y+v}{2}=(1,0,K),\qquad
 \frac{x+y-v}{2}=(-1,1,K).
\]
Their squared norms are \(K^2+1\) and \(K^2+2\), both exceeding the next-layer radius squared \(s_1=K^2\). The suggested norm estimate also fails to close the gap:
\[
 \frac{\|x\|^2+\|y\|^2}{2}
 -\frac{\|x-y\|^2}{4}+\frac{\|v\|^2}{4}
 =K^2+\frac32>s_1.
\]

## No alternative carry gives a witness

In fact \(x+y\notin A\), not merely by these two choices. We have
\[
 \phi(x)+\phi(y)=4LK+2=2(2LK+1),
\]
whose 2-adic valuation is exactly \(1\).

A witness in layer \(h\ge2\) is impossible because every such projected value is divisible by \(4\). A layer-1 witness would require an integer \(z=(z_0,z_1,z_2)\) with
\[
 \phi(z)=2LK+1,\qquad \|z\|^2\le K^2.
\]
Put \(t=K-z_2\). Then
\[
 z_0+2z_1=2Lt+1.
\]
If \(t\le-1\), then \(z_2\ge K+1\), already outside the ball. If \(t\ge1\), Cauchy gives
\[
 z_0^2+z_1^2\ge\frac{(2Lt+1)^2}{5}
 \ge\frac{(2L+1)^2}{5}>K^2,
\]
using \(L\ge4K\). If \(t=0\), then \(z_2=K\) and \(z_0+2z_1=1\), whose least possible \(z_0^2+z_1^2\) is \(1\); again \(\|z\|^2>K^2\).

A layer-0 witness would require \(\phi(z)=4LK+2\) and \(\|z\|^2\le K^2+1\). The latter implies \(|z_2|\le K\), so
\[
 z_0+2z_1=4LK+2-2Lz_2
 =2L(2K-z_2)+2\ge2LK+2.
\]
Consequently
\[
 z_0^2+z_1^2\ge\frac{(2LK+2)^2}{5}>K^2+1,
\]
a contradiction. There are no layers below \(0\), so \(x+y\notin A\).

## Scope

This is a genuine mixed-base, full-radius tower obstruction to merging parity classes solely because their difference is corrected by a short vector in \(\ker\phi\). Even when the sign is chosen to make the cross term nonpositive, the corrected midpoint can fall outside the next ball, and a different kernel representative need not repair it.

The example is a single outer-shell pair. It does not bound \(M(A)\), establish a better leading constant, or rule out a more global quotient argument that controls the short-pair exceptions. The remaining task is to bound how many such exceptions a large merged parity class can contain, or to exploit additional carry vectors while preserving the ball constraints.

## Alternating-radix boundary clouds retain the Ruzsa constant

A larger version of the preceding obstruction shows that the short-kernel exception can have exponentially many distinct projected scalars, and its contribution exactly recovers the Ruzsa leading constant for one concrete two-scale schedule.

Fix \(a>0\), let \(d=2r+5\to\infty\), take \(R=\lfloor e^{ad}\rfloor\), and choose \(L\) divisible by \(4\) with \(L\ge100R\). Use the alternating radix schedule
\[
 B_{2k-1}=L,\quad B_{2k}=2\quad(1\le k\le r),
 \qquad B_{2r+1}=B_{2r+2}=B_{2r+3}=B_{2r+4}=L.
\]
Thus there are \(r\) short-kernel vectors \(2e_{2k-1}-e_{2k}\), and \(r+4\) separating \(L\)-cuts. Let \(w_0=1\), \(w_j=B_jw_{j-1}\), \(\phi(x)=\sum_jw_jx_j\), and use the full \(\mathbb Z^d\) tower \(s_i=R^2-i\), \(0\le i\le R^2\).

Put \(m=\lfloor r/2\rfloor\). For every layer \(i\) with \(3R^2/4\le s_i\le R^2\), write \(C_i=s_i-m-1\), represent \(C_i\) as a sum of four integer squares, and place a largest square-root coordinate positively in the final (largest-weight) digit. Such a coordinate is at least \(\sqrt{C_i/4}\). For each \(m\)-subset \(S\subseteq[r]\), form \(x_{i,S}\) by setting the anchor digit \(x_0=1\), setting \(x_{2k-1}=0\), \(x_{2k}=1_{k\in S}\), and using the chosen four-square vector in the final four digits. Then
\[
 \|x_{i,S}\|^2=1+m+C_i=s_i.
\]
All non-anchor weights are divisible by \(L\), so \(\phi(x_{i,S})\equiv1\pmod4\). Also, since \(\sum_{j<d-1}w_j\le2w_{d-2}=2w_{d-1}/L\), the top filler digit dominates and, for large \(d\),
\[
 0.4R\,w_{d-1}\le \phi(x_{i,S})\le R\|w\|_2<1.16R\,w_{d-1}. \tag{4}
\]
Within a layer the scalars are distinct: the active right-digit weights are \(w_{2k}=(2L)^k\), so their subset sums are distinct. Between layers the scalar valuations are exactly \(i\). Thus the construction gives \(\asymp R^2\binom rm\) distinct projected host values.

They form an independent set in the *entire* projected host:

1. **Different layers.** For \(i<j\), write \(a=\phi(x_{i,S})\), \(b=\phi(x_{j,T})\). The normalized sum \(a+2^{j-i}b\) is odd, so its valuation is \(i\); no layer later than \(i\) can witness it. It is at least \(1.2R w_{d-1}\) by (4). For a layer \(h=i-\ell\), its normalized scalar support is at most
   \[
   2^{-\ell}\sqrt{R^2+\ell}\,\|w\|_2.
   \]
   At \(\ell=0\) this is \(<1.16R w_{d-1}\), and for \(\ell\ge1\) it is \(<0.6R w_{d-1}\) for large \(R\). Hence no earlier layer witnesses the sum.

2. **Same layer, target valuation.** Since both scalar values are \(1\bmod4\), their sum has valuation \(i+1\). Layers \(h\ge i+2\) are impossible by valuation. Layers \(h<i\) are excluded by the same size bound, since the normalized sum is at least \(0.8R w_{d-1}\).

3. **Same layer \(i\).** A witness \(z\) there would satisfy \(\phi(u)=0\) for \(u=x+y-z\), with \(|u_j|\le3R\). Reducing modulo the successive radix-\(L\) cuts makes this precise: first \(u_0=0\); after a preceding block is zero, the next two-digit block obeys \(u_{2k-1}+2u_{2k}\equiv0\pmod L\). Its absolute value is at most \(9R<L\), so it is zero. After the last such block, the four consecutive final radix-\(L\) digits vanish one by one by the same reduction. In particular the anchor digit of \(z\) must be \(2\), and each of the four filler digits must be twice its value in \(x\) and \(y\). Thus
   \[
   \|z\|^2\ge4+4C_i>s_i
   \]
   for large \(d\), impossible.

4. **Next layer \(i+1\).** A witness would satisfy \(\phi(u)=0\) for \(u=x+y-2z\), with \(|u_j|\le4R\). The same successive reduction applies: each two-digit block sum is a multiple of \(L\) of absolute value at most \(12R<L\), and hence is zero; the final four radix-\(L\) digits vanish individually. Thus the anchor and filler digits of \(z\) are fixed to \(1\) and the four-square vector. In block \(k\), the remaining equation is
   \[
   z_{2k-1}+2z_{2k}=1_{k\in S}+1_{k\in T}.
   \]
   The minimum squared norm of the two digits solving this equation is \(0\) when neither set contains \(k\), and \(1\) otherwise. Consequently
   \[
   \|z\|^2\ge C_i+1+|S\cup T|
   \ge C_i+1+(m+1)=s_i+1>s_{i+1}.
   \]
   So no next-layer witness exists.

It follows that
\[
 \log M(A)\ge 2\log R+r\log2-O(\log r). \tag{5}
\]
The actual host size has the matching leading order. The mixed-radix count (6) gives
\[
 \log|A|\le (r+4)\log R+r\log2+O(d).
\]
Conversely, varying the \(r\) left digits \(x_{2k-1}\) independently through \(0,\ldots,\lfloor R/(2\sqrt r)\rfloor\), with all other coordinates zero, gives distinct layer-0 scalars: their weights are \(w_{2k-1}=L(2L)^{k-1}\), a base-\(2L\) positional system. Hence
\[
 \log|A|\ge r\log R-O(r\log r),
 \qquad
 \log|A|=(1+o(1))r\log R.
\]
Since \(d=2r+5\) and \(\log R=ad+o(d)\), (5) yields
\[
 \frac{\log M(A)}{\sqrt{\log|A|}}
 \ \ge\ \frac{4a+\log2}{\sqrt{2a}}-o(1).
\]
The right side is minimized at \(a=(\log2)/4\), where it equals
\[
 \sqrt{8\log2}.
\]

Thus this alternating schedule does not yield a smaller leading constant through short-kernel parity merging: its outer-shell boundary cloud alone supplies an independent set at least at the Ruzsa constant. The calculation is a lower bound for this schedule, not a universal mixed-radix lower bound or a statement that no other schedule can improve the constant.

## A boundary-cloud theorem with arbitrary internal radices

Here is a class-wide version of the boundary-cloud argument. Fix \(a>0\), let
\(R=\lfloor e^{ad}\rfloor\), take arbitrary integer radices \(B_j\ge2\),
\(w_0=1,\ w_j=B_jw_{j-1}\), and
\(\phi(x)=\sum_{j=0}^{d-1}w_jx_j\). Form the full projected tower
\[
 A=\bigcup_{0\le i\le R^2}
 \{2^i\phi(x):x\in\mathbb Z^d,\ \|x\|_2^2\le R^2-i\}.
\]
Assume the phase/anchor guard \(B_1\) is a multiple of \(4\) and
\(B_1\ge100R\), and the four terminal cuts satisfy
\[
 B_{d-4},B_{d-3},B_{d-2},B_{d-1}\ge100R.
\]
These cuts force the four final coordinates separately in the two possible
same-layer witness equations. Define
\[
 p=\#\{j:2\le j\le d-5,\ B_j>20\sqrt d\}.
\]
Then
\[
 \log M(A)\ge 2\log R+p\log2-O(\log d), \tag{8}
\]
and, using the actual mixed-radix host count (6),
\[
 \log |A|\le(p+5)\log R+(d-p-5)\log(20\sqrt d)+O(d). \tag{9}
\]
In particular, uniformly for every such radix sequence,
\[
 \log M(A)\ge
 \bigl(\sqrt{8\log2}-o(1)\bigr)\sqrt{\log|A|}. \tag{10}
\]
Thus arbitrary internal radices do not improve the Ruzsa leading constant
inside this guarded class.

**Proof of (8).** The \(p\) fine cuts partition the middle coordinates
\(1,\ldots,d-5\) into \(P=p+1\) consecutive blocks. Let
\(m=\lfloor P/2\rfloor\). For every layer \(i\) with
\(3R^2/4\le s_i=R^2-i\le R^2\), put \(C_i=s_i-m-1\), and represent
\(C_i\) as a sum of four squares \(g_{i,1}^2+\cdots+g_{i,4}^2\).
Place a largest square root, chosen positive, in coordinate \(d-1\).
For each \(m\)-subset \(S\) of the \(P\) blocks, make \(x_{i,S}\) by
putting \(1\) at coordinate \(0\), putting \(1\) at the first coordinate
of each block in \(S\), putting \(0\) at the other middle coordinates,
and using \(g_i\) in the final four coordinates. Then
\(\|x_{i,S}\|^2=1+m+C_i=s_i\). Since \(B_1\equiv0\pmod4\),
\(\phi(x_{i,S})\equiv1\pmod4\). The largest filler coordinate is at least
\(\sqrt{C_i/4}\), while
\(\sum_{j<d-1}w_j\le2w_{d-2}=2w_{d-1}/B_{d-1}\). Hence for large \(d\)
\[
 .4R w_{d-1}\le\phi(x_{i,S})
 \le R\|w\|_2<1.16R w_{d-1},
 \qquad \|w\|_2\le(2/\sqrt3)w_{d-1}.
\]
Different patterns give different scalars by reduction at their first
different coordinate modulo the next weight; different layers have
different 2-adic valuations.

These values are independent against the whole tower. For selected points
from layers \(i<j\), their sum divided by \(2^i\) is odd and at least
\(1.2Rw_{d-1}\). A layer \(h=i-\ell\) has normalized support at most
\(2^{-\ell}\sqrt{R^2+\ell}\|w\|_2\), which is \(<1.16Rw_{d-1}\) at
\(\ell=0\) and \(<.6Rw_{d-1}\) for \(\ell\ge1\); thus only \(h\le i\)
could matter by valuation, and all those supports are too small. For a
same-layer pair the valuation is \(i+1\), so only layers \(i\) and \(i+1\)
remain after the same size exclusion for \(h<i\).

For either remaining witness equation \(\phi(u)=0\), use the prefix carries
\[
 c_j=\frac{\sum_{\ell<j}w_\ell u_\ell}{w_j}.
\]
They are integers because the suffix of \(\phi(u)=0\) is divisible by
\(w_j\), and obey \(c_{j+1}=(c_j+u_j)/B_{j+1}\). If \(|u_j|\le Q\)
through a segment and its incoming carry is zero, then \(|c_j|\le Q\);
a cut \(B_j>2Q\) forces \(c_j=0\). The anchor and terminal cuts are
\(>2Q\) for \(Q=4R\), so \(c_1=0\) forces \(u_0=0\). The four
consecutive terminal zero-prefix carries \(c_{d-4},\ldots,c_{d-1}\)
force \(u_{d-4}=u_{d-3}=u_{d-2}=0\) by subtracting adjacent prefix
equations, and \(\phi(u)=0\) then forces \(u_{d-1}=0\). Thus the anchor
and final four digits are forced individually.

At layer \(i\), \(u=x+y-z\), so the witness has anchor digit \(2\) and
final four digits \(2g_i\), giving \(\|z\|^2\ge4+4C_i>s_i\). At layer
\(i+1\), \(u=x+y-2z\), so those digits are \(1\) and \(g_i\); the remaining
squared norm available to \(z\) is at most
\[
 s_{i+1}-C_i-1=m-1.
\]
Consequently \(|u_j|\le2+2\sqrt m\le4\sqrt d\) on the middle coordinates.
Starting with zero carry after the anchor guard, each fine cut
\(B_j>20\sqrt d\) kills the carry and splits the middle coordinates into
independent blocks. If \(S\ne T\) are equal-size patterns, some block has
exactly one selected first digit among them. Its block-relative scalar
value in \(x+y\) is odd, while its value in \(2z\) is even, contradicting
the block equation. This rules out the last possible witness.

There are \(\asymp R^2\) chosen layers and
\(\binom Pm\ge2^P/(P+1)\) patterns per layer, proving (8).

For (9), among the \(d-1\) radices, the guard and four terminal cuts
contribute at most \(5\log R\) to \(\sum_j\log\min(B_j,R)\), the \(p\)
fine cuts at most \(p\log R\), and each of the remaining \(d-p-6\)
radices at most \(\log(20\sqrt d)\). Thus the right side of (9) is a
slightly looser bound; apply (6).

Finally, set \(p/d\to\theta\) along a subsequence. If \(\theta>0\), then
\(\log|A|\le(\theta a+o(1))d^2\) and
\(\log M(A)\ge(2a+\theta\log2+o(1))d\); their ratio is at least
\[
 \frac{2a+\theta\log2}{\sqrt{\theta a}}\ge\sqrt{8\log2}.
\]
If \(\theta=0\), (9) is \(o(d^2)\), whereas (8) gives
\(\log M(A)\ge2ad+o(d)\), so the ratio diverges. Every subsequence has
one of these cases, proving (10).

No energy-gap obstruction occurs under these assumptions: the four-square
filler fits inside the original ball for every layer, and the four large
cuts force exactly that filler in a next-layer witness. The individual
separating cuts are substantive; with a small-radix terminal block, internal
carry representations can occur, so this coordinatewise-forcing argument
does not apply.

## One coarse terminal cut and scalar-energy fillers

The four terminal singleton cuts above can be replaced by one existing coarse
cut, at the cost of a quantitative tail-error term. This version adds no
radix guards: it is conditional on a cut already present in the given
projection.

Let \(1\le J<d\), suppose \(B_J>8R\), and let the terminal block have
\(q=d-J\) coordinates and relative weights
\[
 v_0=1,\qquad v_\ell=\prod_{r=1}^{\ell}C_r
 \quad(1\le\ell<q),\qquad C_r=B_{J+r},
 \qquad U=\Big(\sum_{\ell=0}^{q-1}v_\ell^2\Big)^{1/2}.
\]
Set
\[
 \Delta=q+\sum_{r=1}^{q-1}C_r^2.
\]
For every integer \(t\), the least squared norm \(E(t)\) of an integer
terminal vector with relative scalar \(t\) satisfies
\[
 \frac{t^2}{U^2}\le E(t)\le \frac{t^2}{U^2}+C\Delta \tag{11}
\]
for an absolute \(C\). For the upper bound, round the continuous minimizer
\(tw/U^2\) coordinatewise to \(r\in\mathbb Z^q\). The scalar error
\(\delta=t-v\cdot r\) is an integer with
\(|\delta|\le\frac12\sum_\ell v_\ell\le v_{q-1}\), since the radices are
at least \(2\). A mixed-radix expansion of \(\delta\) has low digits of
size at most \(C_r\) and top digit in \(\{-1,0,1\}\); call that correction
vector \(e\). Then \(z=r+e\) has \(v\cdot z=t\) and
\(\|e\|^2=O(\sum C_r^2+1)\). Since \(z-tw/U^2\) is orthogonal to \(w\),
\[
 \|z\|^2=t^2/U^2+\|z-tw/U^2\|^2
 \le t^2/U^2+O(q+\sum C_r^2),
\]
as claimed. The lower bound is Cauchy–Schwarz.

Here is the resulting conditional boundary-cloud estimate. Assume
\(\Delta=o(R^2)\). Let
\[
 G=d+\Delta+R/U,\qquad T=\kappa\sqrt G
\]
for a sufficiently large absolute \(\kappa\), and let
\(p=\#\{j:1\le j<J,\ B_j>T\}\). Then in the full tower with these same
radices,
\[
 \log M(A)\ge 2\log R+p\log2-O(\log d), \tag{12}
\]
without four terminal singleton guards.

To see this, the \(p\) prefix cuts give \(p\) blocks beginning at their
indices. Put \(m=\lfloor p/2\rfloor\), and choose an \(m\)-subset \(S\) of
the cut indices as the pattern bits (all other non-tail digits vanish except
a scalar anchor \(a_i\in\{0,1,2,3\}\)). Keep a largest mod-\(4\) class of
these fixed-weight patterns, of size at least
\(\binom pm/4\), and denote their common pattern-weight residue
\(\sum_{j\in S}w_j\pmod4\) by \(r_0\). Let \(C_*\) be a fixed
constant at least the upper-bound constant in (11). For
\(3R^2/4\le s_i=R^2-i\le R^2\), put
\[
 H_i=s_i-m-9-C_*\Delta,\qquad
 t_i=\lfloor U\sqrt{H_i}\rfloor,
\]
and put in the terminal block a vector attaining (11) for \(t_i\). Since
\(\Delta=o(R^2)\), \(H_i>0\) throughout these layers. Choose the same
anchor \(a_i\in\{0,1,2,3\}\) for every pattern in layer \(i\) so that
\[
 a_i+r_0+w_Jt_i\equiv1\pmod4.
\]
This adjusts the phase without modifying the radix sequence. The prefix
cost is at most \(m+9\), and the tail cost is at most
\(H_i+C_*\Delta=s_i-m-9\), so the vectors lie in the original layer
ball.

Also \(t_i\ge0.85UR\) for large \(d\). The prefix weight norm is at
most \((2/\sqrt3)w_{J-1}<0.145w_J/R\), so the prefix scalar contributes
at most \(0.145w_J\) in absolute value. The total weight norm is
\(w_J\sqrt{U^2+O(R^{-2})}\). It follows that every selected scalar
\(a_{i,S}=\phi(x_{i,S})\) satisfies
\[
 a_{i,S}\equiv1\pmod4,\qquad
 0.75R\|w\|_2\le a_{i,S}\le R\|w\|_2
\]
for large \(d\). Different patterns in one layer have different scalars
by reducing their difference at the first differing pattern coordinate
modulo its next weight; different layers have different valuations.

The tail minimum for a next-layer witness is close to the boundary:
\[
 t_i^2/U^2\ge s_i-m-9-O(\Delta+R/U). \tag{13}
\]
Indeed flooring loses at most \(2R/U+1/U^2\) in squared normalized
scalar. In a witness \(x+y\in A\) from two selected points, the cut
\(B_J>8R\) kills the prefix carry (all coordinates of the kernel vector
have magnitude at most \(4R\)), so the tail scalar equation is exact.
For a witness in layer \(i+1\), its tail scalar must therefore be \(t_i\);
(13) gives the explicit prefix bound
\[
 \sum_{j<J}z_j^2\le s_i-1-t_i^2/U^2
 \le m+8+O(\Delta+R/U)=O(G).
\]
Thus every prefix coordinate of the kernel vector \(u=x+y-2z\) is
\(O(\sqrt G)\). The prefix carries start at zero; the recurrence
\(c_{j+1}=(c_j+u_j)/B_{j+1}\) keeps them \(O(\sqrt G)\), and each cut
\(B_j>T\), for large enough \(\kappa\), resets its carry to zero. These
zero-prefix cuts split the patterned prefix into blocks. Two distinct
equal-weight patterns
differ in a block whose first digit contributes \(1\) to \(x+y\); the
block equation cannot equal twice an integer. A same-layer pair has sum
at least \(1.5R\|w\|_2\), excluding layer \(i\) by its support bound
\(R\|w\|_2\) and earlier layers: for \(h=i-\ell\), \(\ell\ge1\), the
normalized support is at most
\(2^{-\ell}\sqrt{R^2+\ell}\|w\|_2<0.6R\|w\|_2\).
Its phase leaves only layer \(i+1\), which was just ruled out. For a
cross-layer pair the normalized sum is at least \(2.25R\|w\|_2\),
excluding all layers \(h\le i\); valuation excludes \(h>i\). There are
\(\asymp R^2\) layers and
\(\binom pm/4\) patterns, proving (12).

**Leading-constant criterion.** Write
\[
 \Sigma_{\rm tail}=\sum_{r=1}^{q-1}\log\min(C_r,R),\quad
 \theta=\lim p/d,\quad
 \eta=\lim (J-1-p)/d,\quad
 \lambda=\lim\min\!\left(1,\frac{\log(\kappa\sqrt G)}{\log R}\right),
 \quad \sigma=\limsup\frac{\Sigma_{\rm tail}}{d^2},
\]
along any subsequence where these limits exist. The host count (6) gives
\[
 \log|A|\le (p+1)\log R+(J-1-p)\log\min(T,R)
                 +\Sigma_{\rm tail}+O(d),
\]
which yields
\[
 \log|A|\le
 \bigl(a[\theta+\eta\lambda]+\sigma+o(1)\bigr)d^2,
 \qquad
 \log M(A)\ge(2a+\theta\log2+o(1))d.
\]
So the resulting ratio lower bound is
\[
 \frac{2a+\theta\log2}
 {\sqrt{a[\theta+\eta\lambda]+\sigma}}. \tag{14}
\]
When \(\Sigma_{\rm tail}=o(d^2)\), the best bound after optimizing \(a\)
for fixed \(\theta,\lambda\), with \(\theta>0\), is
\[
 2\sqrt{\frac{2\theta\log2}{\theta+\eta\lambda}}.
\]
It recovers \(\sqrt{8\log2}\) if \(\lambda=0\) (or if \(\theta=1\)).
In particular, if all terminal internal radices are polynomial in \(d\)
and \(U\ge R/\operatorname{poly}(d)\), then
\(\Delta+R/U=\operatorname{poly}(d)\), \(T=\operatorname{poly}(d)\),
\(\Sigma_{\rm tail}=O(d\log d)\), and \(\lambda=\sigma=0\). Hence this
one-cut filler recovers the Ruzsa leading constant for that class; when
\(p/d\to0\), its host has only \(o(d^2)\) logarithmic size while (12)
already gives \(\log M\ge2ad+o(d)\).

There is a real method loss for a short terminal block. If \(q\) is fixed
and \(q\ge2\), then
\[
 U\asymp v_{q-1}=\prod_{r=1}^{q-1}C_r,\qquad
 \Delta\ge\sum_{r=1}^{q-1}C_r^2
 \ge (q-1)v_{q-1}^{\,2/(q-1)}
 \gg_q U^{2/(q-1)}.
\]
Consequently
\[
 G\ge\max(R/U,\ c_qU^{2/(q-1)})
 \ge R^{\,2/(q+1)-o(1)},\qquad
 T\ge R^{\,1/(q+1)-o(1)}.
\]
For \(q=1\), \(U=1\) and the \(R/U\) term gives \(T\asymp R^{1/2}\),
again \(R^{1/(q+1)}\). The two errors balance at
\(U\asymp R^{(q-1)/(q+1)}\). Thus a fixed-length terminal block cannot
make the prefix carry threshold polynomial in \(d\) using this scalar
rounding argument; the residual carries may persist across radices as
large as a fixed power of \(R\). This is a limitation of (11) and the
unit-step choice of integer \(t\), not a counterexample to the desired
independence bound.

For fixed \(q\), one has \(\eta=1-\theta\) up to \(o(1)\). At the
best balanced threshold \(\lambda=1/(q+1)\), the optimized criterion
(14), when \(\sigma=0\) and \(\theta>0\), is
\[
 2\sqrt{\frac{2\theta\log2}
 {\theta+(1-\theta)/(q+1)}}.
\]
This is strictly below \(\sqrt{8\log2}\) when \(\theta<1\). The scalar
rounding method therefore recovers the Ruzsa constant for polynomial
thresholds, but its short-tail error alone does not recover that constant
when a positive fraction of the prefix radices sit below the threshold.

## Iterated max-scalar pinning across coarse cuts

The tail error in (11) is avoidable when the host already has several
coarse cuts. This gives a no-rounding version of the argument, with exact
dependence on the number and location of the cuts.

For any contiguous block of coordinates with positive relative integer
weights \(v_0=1,\ldots,v_{q-1}\), and any integer \(H\ge1\), let
\[
 t(H)=\max\left\{\sum_{\ell=0}^{q-1}v_\ell z_\ell:
 z\in\mathbb Z^q,\ \|z\|_2^2\le H\right\}.
\]
Let \(E(H)\) be the minimum norm squared of a representation of \(t(H)\).
Then
\[
 (\sqrt H-1)^2<E(H)\le H. \tag{15}
\]
Indeed, if a minimum-norm representation \(z\) had
\(\|z\|_2\le\sqrt H-1\), adding one unit to its first coordinate changes
the scalar by \(+1\) and, by the triangle inequality, leaves its norm at
most \(\sqrt H\). This contradicts maximality of \(t(H)\). This argument
uses no condition on the internal radices. For varying blocks, write
\(t_\ell(H)\) and \(E_\ell(H)\) for these block-specific quantities.

Suppose the existing radix sequence has at least \(b\ge1\) cuts
\[
 J_0<J_1<\cdots<J_{b-1},\qquad B_{J_r}>8R,
\]
and use the rightmost \(b\) such cuts. They partition the terminal suffix
\([J_0,d-1]\) into \(b\) nonempty blocks, with all cuts \(>8R\) between
blocks and at the prefix/suffix boundary. First set
\[
 T_b=C\sqrt{d+4R^{2^{1-b}}},\qquad
 p=\#\{j<J_0:B_j>T_b\},\qquad m=\lfloor p/2\rfloor,
\]
where \(C\) is a sufficiently large absolute constant. For each outer
layer \(i\), start with \(H_{i,0}=s_i-m-9\), and process the suffix
blocks from highest to lowest weight. In block \(\ell\), take the maximum scalar
\(t_{i,\ell}=t_\ell(H_{i,\ell})\), use a minimum-energy representation
of that scalar, with energy \(E_{i,\ell}=E_\ell(H_{i,\ell})\), and set
\[
 H_{i,\ell+1}=H_{i,\ell}-E_{i,\ell}.
\]
For \(H_{i,\ell}=0\), use the zero vector in that block and leave
subsequent budgets zero. Suppressing \(i\), (15) gives
\[
 0\le H_{\ell+1}<2\sqrt{H_\ell}-1\quad(H_\ell\ge1),\qquad
 H_b\le4H_0^{\,2^{-b}}\le4R^{\,2^{1-b}}. \tag{16}
\]
The filler vectors have total energy
\(\sum_{\ell<b}E_{i,\ell}=H_{i,0}-H_{i,b}\), so the pattern and anchor plus fillers
fit in the original layer ball, with \(H_{i,b}\) energy left unused.

For every outer layer \(3R^2/4\le s_i\le R^2\), choose the same
\(m\)-weight pattern family in the prefix as above.
The pattern bits are placed at the \(p\) cut-index coordinates and all
other prefix digits vanish except the anchor. Choose a largest mod-\(4\)
class of the patterns, with common residue
\(r_0=\sum_{j\in S}w_j\pmod4\).
The block scalars \(t_{i,\ell}\) are common to all patterns in layer \(i\);
choose a common anchor \(a_i\in\{0,1,2,3\}\) so that
\[
 a_i+r_0+\sum_{\ell<b}w_{J_{b-1-\ell}}t_{i,\ell}\equiv1\pmod4.
\]
Thus the selected scalars have valuation exactly \(i\). In the highest
filler block, let \(q_*=d-J_{b-1}\) and write its relative weights as
\(v^{(0)}_0=1,\ldots,v^{(0)}_{q_*-1}\). Scalar maximization gives
\[
 t_{i,0}\ge v^{(0)}_{q_*-1}\lfloor\sqrt{H_{i,0}}\rfloor,
\]
by testing a vector with only its top digit nonzero. Therefore its
contribution to the global scalar is at least
\(w_{d-1}\lfloor\sqrt{H_{i,0}}\rfloor\); all other filler, pattern, and anchor
contributions are nonnegative. Since \(H_{i,0}\ge3R^2/4-O(d)\) and
\(\|w\|_2\le(2/\sqrt3)w_{d-1}\), each selected scalar is at least
\(0.65R\|w\|_2\) for large \(d\). A same-layer pair sum is at least
\(1.3R\|w\|_2\), excluding layer \(i\) (support at most
\(R\|w\|_2\)) and earlier layers (normalized support below
\(0.6R\|w\|_2\)). Its phase is \(2\bmod4\), so only layer \(i+1\)
remains. A cross-layer normalized sum is at least \(1.95R\|w\|_2\),
excluding all layers \(h\le i\); valuation excludes \(h>i\).

For such a witness, \(u=x+y-2z\) has coordinates bounded by \(4R\).
Every selected \(8R\)-cut resets the prefix carry to zero. Hence the
relative scalar in each filler block is forced to its prescribed
\(t_{i,\ell}\).
Any witness must spend at least
\(\sum_{\ell<b}E_{i,\ell}=H_{i,0}-H_{i,b}\) squared norm on the filler suffix, leaving
at most
\[
 s_i-1-(H_{i,0}-H_{i,b})\le m+8+H_{i,b} \tag{17}
\]
for all prefix coordinates. By (16), \(T_b\) is a sufficiently large
constant times \(\sqrt{d+H_{i,b}}\), so every prefix radix \(B_j>T_b\)
also resets the carry.
The resulting prefix block equations rule out a witness for any two
distinct equal-weight patterns exactly as before. The full-host independent
set satisfies
\[
 \log M(A)\ge2\log R+p\log2-O(\log d). \tag{18}
\]
No terminal singleton or added radix is used; the \(b\) coarse cuts are
assumptions on the given host.

**Entropy and cut-count criterion.** Let \(\Sigma_{\rm fill}\) be the
sum of \(\log\min(B_j,R)\) over suffix radices \(J_0<j\le d-1\) that are
not among the selected \(b\) coarse cuts. The actual host count gives
\[
 \log|A|\le
 (p+b)\log R+(J_0-1-p)\log\min(T_b,R)
 +\Sigma_{\rm fill}+O(d). \tag{19}
\]
Along a subsequence, put
\[
 \theta=p/d,\quad \beta=b/d,\quad
 \eta=(J_0-1-p)/d,\quad
 \lambda=\lim\min(1,\log T_b/\log R),\quad
 \sigma=\limsup\Sigma_{\rm fill}/d^2.
\]
Then the resulting leading-constant criterion is
\[
 \frac{\log M(A)}{\sqrt{\log|A|}}
 \ \ge\
 \frac{2a+\theta\log2+o(1)}
 {\sqrt{a(\theta+\beta+\eta\lambda)+\sigma+o(1)}}. \tag{20}
\]
If \(b=O(\log\log R)\), then \(\beta=0\). If the selected cuts lie in a
suffix of \(o(d)\) coordinates, then
\(\Sigma_{\rm fill}\le o(d)\log R=o(d^2)\); the same holds if the
unselected suffix radices are polynomial in \(d\), even for a long suffix.
If \(\beta=\sigma=0\) and \(\lambda=0\), (20) recovers the Ruzsa
constant for \(\theta>0\), since
\(4a/\theta+\theta(\log2)^2/a\ge4\log2\). More generally, with
\(\beta=\sigma=0\), \(\theta=1\) gives the same constant for every
\(\lambda\), since then \(\eta=0\). If
\(\beta=\sigma=\lambda=0\) and \(\theta=0\), then
\(\log|A|=o(d^2)\) while
\(\log M(A)\ge2ad+o(d)\), so the ratio diverges. The term
\(\Sigma_{\rm fill}\) is the precise entropy cost of a long suffix whose
internal radices are large.

Finally, if only \(b\) coarse cuts are available, (16) gives
\[
 H_b\le4R^{\,2^{1-b}},\qquad
 T_b=O\!\left(\sqrt d+R^{\,2^{-b}}\right). \tag{21}
\]
Thus \(b=1,2,\ldots\) leave respectively \(R^{1/2},R^{1/4},\ldots\)
prefix carry thresholds; \(b\ge\log_2\log R+O(1)\) makes \(H_b=O(1)\)
and \(T_b=O(\sqrt d)\). The required \(O(\log\log R)\) coarse cuts cost
only \(b\log R=o(d^2)\) in host entropy. With fewer cuts the exact loss
is visible in (19): nonfine prefix radices can each contribute up to
\(2^{-b}\log R+O(1)\). This is a criterion, not a claim that hosts with
few cuts attain a smaller independence ratio.

## Two-scale terminal runs with sparse nonzero carries

This section closes the terminal-run case for a concrete two-scale family. It
uses a Hamming code to tolerate the few radix carries that the preceding
coordinate-forcing arguments did not handle.

Let \(R_d=\exp(ad+o(d))\), \(L_d=\exp(\ell d+o(d))\), and
\(B_d=\exp(bd+o(d))\), with fixed \(a,b,\ell>0\) and \(L_d\ge B_d\ge2\).
Take \(d-1-q_d\) initial radices equal to \(L_d\), followed by \(q_d\)
terminal radices equal to \(B_d\). Form the full dyadic-ball projection with
weights \(w_0=1\), \(w_j=B_jw_{j-1}\), and squared radii \(R_d^2-i\).
Put
\[
 T=\left\lfloor\min(R_d,L_d/16)\right\rfloor,
 \qquad \tau=\min(a,\ell)>0.
\]
Then \(\log T=\tau d+o(d)\). For this family,
\[
 \log M(A)\ge(2\tau+\log2)d-o(d),
 \qquad \log|A|\le \tau d^2+o(d^2),
 \tag{22}
\]
so
\[
 \liminf_{d\to\infty}\frac{\log M(A)}{\sqrt{\log|A|}}
 \ge \frac{2\tau+\log2}{\sqrt\tau}
 \ge \sqrt{8\log2}.
 \tag{23}
\]
The statement is for this exact two-scale family, not arbitrary mixed-radix
schedules.

### Carry-count lemma

Suppose a witness equation is \(\phi(u)=0\), and consider a prefix of
coordinates \(0,\ldots,J-1\). Define integer carries
\[
 c_j=\frac{\sum_{r<j}w_ru_r}{w_j},\qquad c_0=0.
\]
They are integers because the suffix of \(\phi(u)=0\) is divisible by
\(w_j\), and satisfy
\[
 B_jc_j=c_{j-1}+u_{j-1}.
\]
If the radix at cut \(j\) is at least \(B\) and \(c_j\ne0\), then
\((u_{j-1}+c_{j-1})^2\ge B^2\). The sequence of carries obeys
\[
 \|(c_0,\ldots,c_{J-1})\|_2\le\|(u_0,\ldots,u_{J-1})\|_2,
\]
since each carry is a convolution of the preceding digits with coefficients
bounded by \(2^{-1},2^{-2},\ldots\), whose sum is one. Hence if
\(\rho=\|(u_0,\ldots,u_{J-1})\|_2\), the number of nonzero carries at
cuts of radix at least \(B\) is at most
\[
 \frac{\|u_{<J}+c_{<J}\|_2^2}{B^2}
 \le \frac{4\rho^2}{B^2}. \tag{24}
\]
A nonzero carry at one cut can shield parity mismatches at at most the two
adjacent digit positions. Thus a code of minimum Hamming distance greater
than twice the number in (24) has no same-layer next-layer witness.

### Long terminal run: \(q_d\ge k\)

Let
\[
 k=\begin{cases}
 1,&T\le B^2,\\
 \lceil\log_B T\rceil,&T>B^2.
 \end{cases}
\]
Here \(k=O_{a,b,\ell}(1)\), and \(q_d\ge k\). Use the top \(k\)
coordinates as a filler block, beginning at \(J=d-k\), with relative
weights \(v_r=B^r\), \(0\le r<k\), and
\(U=(\sum_{r<k}v_r^2)^{1/2}\). For a layer with
\(3T^2/4\le s_i=R_d^2-i\le T^2\), choose
\(m=\lfloor(d-k-1)/2\rfloor\), and set
\[
 H_i=s_i-m-9-C\Delta,
 \qquad \Delta=k+(k-1)B^2,
 \qquad t_i=\lfloor U\sqrt{H_i}\rfloor,
\]
where \(C\) is the absolute constant in (11). When \(k=1\), use the exact
one-coordinate representation \(t_i=\lfloor\sqrt{H_i}\rfloor\), whose
energy is \(t_i^2\le H_i\); there is no \(B^2\) rounding error. When
\(k\ge3\), \(T>B^2\) and \(k=O(1)\), so \(H_i\ge0.7T^2\) for large
\(d\), and (11) gives a minimum-energy tail representation of \(t_i\) with
energy at most \(H_i+C\Delta=s_i-m-9\). In both cases the tail scalar has
\(t_i/U\ge0.8T\) for large \(d\). The source prefix uses \(m\) ones in
coordinates \(1,\ldots,J-1\), plus an anchor \(a_i\in\{0,1,2,3\}\) at
coordinate zero. Its norm cost is at most \(m+9\). Choose a largest mod-4
class of fixed-weight patterns and set the common anchor in each layer so
the whole scalar is \(1\pmod4\). There are \(2^{d-O(1)}\) patterns
before carry-error coding.

For a next-layer witness \(x+y=2z\), write \(u=x+y-2z\) and let
\(c_J\) be the carry into the filler block. Then
\[
 c_J=\frac{\sum_{r<J}w_ru_r}{w_J},\qquad
 |c_J|\le \frac{2}{\sqrt3 B}\rho,
 \quad \rho=\|u_{<J}\|_2,
\]
because the boundary radix is \(B\) and the preceding weights have squared
sum at most \((4/3)w_{J-1}^2\). The tail scalar equation is
\(\phi_F(z)=t_i+c_J/2\). Cauchy-Schwarz in the filler block gives
\[
 \|z_F\|_2^2\ge\frac{(t_i+c_J/2)^2}{U^2}
 \ge H_i-O(T/U)-T|c_J|/U.
\]
Since \(T/U\le B^2\), the square of \(T/(BU)\) is at most \(T/U\) and is absorbed; hence \(\rho^2=O(d+kB^2)\). In the one-digit branch, \(T=O_{a,b}(B)\), the boundary carry satisfies \(|c_J|\le C\rho/B\), and \(\|z_F\|_2^2\ge(t+c_J/2)^2\ge H_0-O(T)-O(T\rho/B)\). Thus \(Z^2\le O(d+T)+O((T/B)\rho)\), giving \(\rho^2=O(d+B^2)\) by completing the square.

For a witness equation \(\phi(u)=0\), the carry-count lemma (24) now shows
that only \(O(k+d/B^2)=O_{a,b}(1)\) prefix cuts have nonzero carries.
Each such cut can shield at most two adjacent pattern positions. Choose a
fixed-weight, mod-\(4\)-constant Hamming code with distance greater than
twice this constant; greedy selection loses only \(O_{a,b}(\log d)\) bits.
A differing bit with zero carries on both sides would force the odd
quantity \(x_j+y_j\) to equal the even \(2z_j\), impossible. Thus no
same-layer next-layer witness exists. Applying the same carry estimate to
\(u=x-y\) gives scalar injectivity within each layer, since then
\(\|u_{<J}\|_2^2\le d\) and \(d/B^2=o(1)\). Different layers have distinct
2-adic valuations.

The common phase and the scalar size bound exclude every other actual
witness layer as well. For \(i<j\), the normalized sum has valuation \(i\)
and size at least \(0.55T+1.1T\), so it exceeds the support of every layer
\(h\le i\); no \(h>i\) can match the valuation. For a same-layer pair the
phase gives valuation \(i+1\); its size excludes \(h\le i\), leaving only
\(i+1\), already ruled out by the code. There are \(\asymp T^2\) selected
layers, so
\[
 \log M(A)\ge2\log T+d\log2-O_{a,b}(\log d)
 =(2\tau+\log2)d-o(d).
\]
Every radix is at most \(L\), so (6) gives
\(\log|A|\le d\log\min(R,L)+O(d)=\tau d^2+o(d^2)\), proving (27).

### Subexponential small radix: \(\log B=o(d)\)

Let \(h\) be the number of \(L\)-cuts and pass to a subsequence where
\(h/d\to\theta\) and \(d^{-1}\log\min(L,R)\to\tau\). Formula (6) gives
\[
 \log|A|\le h\log\min(L,R)+(d-1-h)\log\min(B,R)+O(d)
 =\theta\tau d^2+o(d^2).
\]
When \(\tau>0\), \(T\) is exponential. Cutting at the \(h\) \(L\)-cuts
(they all exceed \(8T\)), the block-parity construction (7) gives
\[
 \log M(A)\ge h\log2+2\log T-O(1)
 =(\theta\log2+2\tau)d+o(d).
\]
If \(\theta>0\), then
\[
 \frac{\theta\log2+2\tau}{\sqrt{\theta\tau}}\ge\sqrt{8\log2};
\]
if \(\theta=0\), the host has \(o(d^2)\) logarithmic size and
\(\log M(A)\ge2\tau d+o(d)\), so the ratio diverges.

If \(\tau=0\), then \(L\), and hence every radix, is subexponential. Put
\(W=R\|w\|_2\) and \(g=\lceil\log_2(2W+1)\rceil\). The values
\(y_r=2^{rg}\phi(e_0)=2^{rg}\), for \(0\le rg\le R^2-1\), lie in the
host. For \(r<r'\), their sum has valuation \(rg\) and primitive part
\(1+2^{(r'-r)g}>W\). A witness in a later layer is excluded by valuation;
a witness in an earlier layer would have scalar magnitude \(>W\). Thus
these values form an independent set. Since
\(\log W\le\log R+\sum_j\log B_j=O(d^2)\), \(g=O(d^2)\), and
\(\log M(A)\ge2\log R-O(\log d)\). Formula (6) gives
\(\log|A|=o(d^2)\), so the ratio again diverges.

This argument uses a single lower carry-cost scale \(B^2\). With three
exponentially separated radices, a filler rounding error may be controlled
by the middle radix squared while nonzero carries are charged only at the
smallest radix squared; the resulting code-distance loss can be exponential
in \(d\). A further multiscale energy allocation would be needed.


## Local Voronoi filling in a terminal uniform run

This is a separate local-energy route for hosts with a long terminal
\(C\)-run; it does not rely on carry-free digit forcing in that run. It gives
the Ruzsa leading constant for a precise three-scale class, including prefix
radices above and below \(C\).

Let \(R=\exp(ad+o(d))\), let \(L=\exp(\ell d+o(d))\) be the largest radix,
and put \(T=\lfloor\min(R,L/16)\rfloor\), with
\(\tau=\min(a,\ell)>0\). Assume the top \(Q\) coordinates lie in a uniform
\(C\)-run, where \(C=\exp(cd+o(d))\), \(c>0\), and
\(Q\ge\max\{5,\lceil\tau/c\rceil+6\}\). All prefix radices lie between \(D_0(d)\) and
\(L\), where \(D_0(d)\to\infty\) and \(D_0(d)^2/d\to\infty\). The prefix
may have several different exponential bases, on either side of \(C\).
Then the full projected tower obeys
\[
 \log M(A)\ge(2\tau+\log2)d-o(d),\qquad
 \log|A|\le\tau d^2+o(d^2),
\]
and hence
\[
 \liminf_{d\to\infty}\frac{\log M(A)}{\sqrt{\log|A|}}
 \ge\frac{2\tau+\log2}{\sqrt\tau}\ge\sqrt{8\log2}. \tag{28}
\]

### Local Voronoi inequality

Let \(h\in(\tfrac12\mathbb Z)^d\), \(z\in\mathbb Z^d\), and
\(\phi(z)=\phi(h)\). Write \(\delta=z-h\). The integer kernel of
\(\phi\) is generated by \(g_j=B_j e_{j-1}-e_j\), and solving from the
last coordinate shows
\[
 \delta=\sum_{j=1}^{d-1}c_jg_j,\qquad c_j\in\tfrac12\mathbb Z.
\]
Put \(a_j=B_jc_j\). In coordinates,
\(\delta_0=a_1\), \(\delta_j=a_{j+1}-c_j\), and
\(\delta_{d-1}=-c_{d-1}\). Since
\(a_{j+1}=\delta_j+a_j/B_j\) and \(B_j\ge2\), the shift-contraction
inequality gives
\[
 \sum_j a_j^2\le4\|\delta\|_2^2.
\]
If the midpoint obeys
\[
 |B_jh_{j-1}-h_j|\le B_j^2/64 \quad\text{for every cut }j, \tag{29}
\]
then
\[
 |2\langle h,\delta\rangle|
 \le\frac1{32}\sum_j|c_j|B_j^2
 \le\frac1{16}\sum_jc_j^2B_j^2.
\]
Consequently
\[
 \|z\|_2^2-\|h\|_2^2
 =\|\delta\|_2^2+2\langle h,\delta\rangle
 \ge\frac3{16}\sum_jB_j^2c_j^2. \tag{30}
\]
Thus any nonzero carry at a cut whose radix is at least
\(\min(D_0,C)\) costs at least
\(3\min(D_0,C)^2/64\gg d\).

### Many locally admissible filler energies

There is a constant \(\gamma>0\), depending only on \(a,c,\tau\), and
\(\Omega(T^2)\) distinct integers \(e\in[0.8T^2,0.9T^2]\) represented by
\(q=O_{\tau/c}(1)\) nonnegative filler digits \(g\), with
\[
 e=\|g\|_2^2,\qquad
 |C g_j-g_{j-1}|\le C^2/64
\]
at every internal cut. The list is in descending coordinate order:
\(g_0\) is the highest-index (largest-weight) digit and the final digits
are the lowest-index ones. Thus the displayed residual is exactly (29).
The bottom four digits are at most \(C/256\), and the cut from the binary
prefix into the filler also satisfies (29).

Set \(M=\lfloor C^2/65536\rfloor\). Every integer \(0\le n\le M\) is a sum
of four squares with each root at most \(C/256\). All constants below are
fixed independently of \(d\); choose \(\varepsilon>0\) sufficiently small
in terms of the absolute constant \(\kappa\) below and the bounded ratio
\(\tau/c\).

**Case 1: \(T\le C^2/1024\).** Use five coordinates: a top digit
\(t\in[0.9T,0.91T]\), followed in descending coordinate order by four
squares summing to
\[
 M'=\min\{M,\lfloor T^2/50\rfloor\}.
\]
Here the four squares may sum to any integer \(n\in[0,M']\). For large
\(d\), \(M'\ge c_1T\) for an absolute \(c_1>0\), since
\(M/T\ge1/64+o(1)\) and \(T^2/50\ge T\). At the top cut,
\[
 C(C/256)+0.91T<C^2/64,
\]
so (29) holds; the other cuts are easier. The energies \(t^2+n\) lie in
\([0.8T^2,0.9T^2]\). For each \(t\), all integers in
\([t^2,t^2+M']\) occur. The starts \(t^2\) for consecutive \(t\)'s are
separated by \(\Theta(T)\), and there are \(\Theta(T)\) such \(t\)'s.
Any integer lies in at most \(O(1+M'/T)\) of these intervals. Their union
therefore has \(\Omega(TM'/(1+M'/T))=\Omega(T^2)\) elements.

**Case 2: \(T>C^2/1024\).** Take
\[
 r=\max\{1,\lfloor\log_C(T/C)\rfloor\}.
\]
Then \(r=O_{\tau/c}(1)\). For \(t\in[0.9T,0.91T]\), put \(Y=t/C^r\).
There is an absolute \(\kappa>0\) such that
\(\kappa C\le Y\le C^2\): if the floor is positive this follows from
\(C\le T/C^r<C^2\), while if the floor is zero the case assumption gives
\(Y>C/1200\) for large \(d\). Set \(g_0=t\). For \(1\le j\le r\), choose
\(g_j\) among the consecutive integers satisfying
\[
 |Cg_j-g_{j-1}|\le\varepsilon C^2,
\]
where \(\varepsilon<\kappa/100\) is fixed. Each band has
\(\Theta(\varepsilon C)\) choices. Iterating gives
\(g_j=t/C^j+O(\varepsilon C)\), uniformly for \(j\le r\). In particular
\(y=g_r\) lies in a positive interval of length
\(\Theta(\varepsilon C)\) around \(Y\), and \(y\le C^2\) for large \(d\).
Set \(z=\lfloor y/C+\tfrac12\rfloor\), and append, in descending
coordinate order, \(z\) and four squares \(a_1,\ldots,a_4\) whose squares
sum to any \(n\in[0,M]\). Then \(z\le C+1\) and \(|Cz-y|\le C/2\).
All remaining cut residuals have the form \(|Ca_{j+1}-a_j|\) or
\(|Ca_1-z|\); each is at most \(C^2/256+C<C^2/64\) for large \(C\).

Fix \(t,g_1,\ldots,g_{r-1}\), so \(y\) ranges over
\(N=\Theta(\varepsilon C)\) consecutive integers. The tail energies
include the intervals
\[
 \bigcup_{y\text{ in its band}}
 [\,y^2+z(y)^2,\ y^2+z(y)^2+M\,]\cap\mathbb Z.
\]
Their starts are increasing, and consecutive starts differ by at least
\(2y+1\gg Y\), since \(z(y)\) is nondecreasing. Hence any point belongs
to at most \(O(1+M/Y)\) intervals, and the union has at least
\[
 \Omega\!\left(\frac{NM}{1+M/Y}\right)
 =\Omega\bigl(\varepsilon C\min(M,Y)\bigr).
\]
Here \(M\ge C^2/131072\) for all sufficiently large \(C\), while the
top-digit choice gives \(Y\le0.91C^2\). Thus
\(\min(M,Y)\ge Y/131072\), so the union has size
\(\Omega(\varepsilon C Y)\), with an absolute constant that absorbs the
factor \(131072\). It also contains one full interval of length \(M+1\);
combining the two lower bounds gives size \(\Omega(M+\varepsilon C Y)\).

The first \(r-1\) bands give
\(\Theta((\varepsilon C)^{r-1})\) choices. Since \(C^rY\asymp T\), the
number of energies for each fixed \(t\), before checking overlap between
different upper tuples, is
\[
 \Omega\!\left((\varepsilon C)^{r-1}(M+\varepsilon C Y)\right)
 =\Omega_{\varepsilon,\tau/c}(T).
\]
These counts do not overcount. If two choices of
\((g_1,\ldots,g_{r-1})\) first differ at \(g_j\), their values differ by
at least one and are both \(X+O(\varepsilon C)\), with
\(X=t/C^j\ge\kappa C^2/2\). Their squared terms differ by at least
\(2X-O(\varepsilon C)\). For fixed \(g_j\), the deterministic center of the
lower coordinates is \(A_jg_j^2\), where
\[
 A_j=\sum_{s=1}^{r-j+1}C^{-2s}.
\]
The actual lower-coordinate energy differs from this by at most
\(M+O(\varepsilon g_j+r\varepsilon^2C^2+C)\). This uses the exact finite
geometric sum, so no large \(g_j^2/C^4\) approximation error is discarded.
Because \(A_j>0\), the center \(A_jg_j^2\) increases with \(g_j\) and cannot
reduce the gap between tuples ordered by their differing digit. Taking
\(\varepsilon\) sufficiently small and using
\(M\le C^2/65536\), \(X\ge\kappa C^2/2\), makes the error around each such
center less than \(X/3\). The \(2X-O(\varepsilon C)\) gap in \(g_j^2\)
therefore proves that energy sets from different upper tuples are disjoint.

For different top digits, the deterministic center of the lower squared
energy is
\[
 L(t)=\sum_{j=1}^{r+1}(t/C^j)^2.
\]
Uniformly over all bands and the square tail, the error from this center
is at most \(M+O(\varepsilon T+r\varepsilon^2C^2+C)\). Since
\(M<T/64\), \(C=o(T)\), and \(r=O_{\tau/c}(1)\), choose \(\varepsilon\)
small enough that this error is less than \(T/4\). The centers
\(t^2+L(t)\) increase by at least
\(1.8T\) between consecutive \(t\)'s. Hence the energy sets for different
top digits are disjoint as well. There are \(\Theta(T)\) top digits, giving
\(\Omega(T^2)\) distinct energies. Their lower-coordinate squared norm is
\(O(T^2/C^2+\varepsilon T+r\varepsilon^2C^2+C+M)=o(T^2)\), so all energies
lie in \([0.8T^2,0.9T^2]\) for large \(d\). The filler length is
\(r+6=O_{\tau/c}(1)=o(d)\).
### Transfer to actual independence

Let \(q\) be the filler length above and \(p=d-q-1\) be the number of
prefix pattern coordinates (excluding coordinate zero). For each filler
energy \(e\) choose the layer whose squared radius is
\(s_i=e+m+9\), where \(m=\lfloor p/2\rfloor\). This lies in
\([0.75T^2,T^2]\) for large \(d\). Use a fixed-weight \(m\)-subset of the
prefix digits, select a largest mod-\(4\) class of its scalar sums, and
choose one anchor \(a_i\in\{0,1,2,3\}\) so the full unscaled scalar is
\(1\pmod4\). Reuse the same filler vector for every pattern in that layer.
The norm is at most \(e+m+9=s_i\), and the filler top digit
\(t\ge0.9T\) makes each selected scalar at least
\((0.75-o(1))T\|w\|_2\). It is at most \(T\|w\|_2\) by Cauchy-Schwarz.

For two distinct patterns in one layer, their midpoint \(h=(x+y)/2\)
satisfies (29): on prefix cuts the coordinates are in \([0,1]\) except
the common anchor (at most \(3\)), so
\(|D h_{j-1}-h_j|\le3D+1\le D^2/64\) for all prefix bases
\(D\ge D_0(d)\); at the prefix/filler boundary the bottom square is at
most \(C/256\) and the cut radix is \(C\); and the filler cuts were
verified above. Also
\[
 \|h\|_2^2=e+a_i^2+m-\tfrac14\,\mathrm{dist}(S,S'),
 \qquad
 s_i-\|h\|_2^2\le9+p/4=O(d).
\]
A witness in layer \(i+1\) would be an integer \(z\) with
\(\phi(z)=\phi(h)\). If \(z\ne h\), (30) raises its squared norm by
\(\gg d\), beyond \(s_i-1\); if \(z=h\), a differing bit makes \(h\)
nonintegral. Thus no next-layer witness exists.

The chosen scalars are positive, \(1\bmod4\), and distinct within each
layer (the prefix weights are superincreasing since \(D_0>2\)); different
layers have different 2-adic valuations. For a same-layer pair the sum
has valuation \(i+1\), excluding layers \(h\ge i+2\). At \(h=i-u\),
\(u\ge0\), its scalar normalized to layer \(h\) is at least
\(1.5\cdot2^uT\|w\|_2\), whereas that layer's support is at most
\(\sqrt{T^2+u}\|w\|_2\); hence all \(h\le i\) are excluded by magnitude.
The only remaining layer is \(i+1\), already excluded by (30). For a
cross-layer pair from \(i<j\), the sum has valuation \(i\), and its
normalization to layer \(i\) is at least
\((0.75+1.5)T\|w\|_2\), larger than that layer's support; earlier layers
have an additional factor \(2^{i-h}\) and are excluded as well. Thus the
selected set is independent in the full host, not merely in the terminal
projection.

There are \(\Omega(T^2)\) energy layers and at least
\(2^{p}/(4(p+1))\) patterns per layer, so
\[
 \log M(A)\ge2\log T+d\log2-O(\log d)
 =(2\tau+\log2)d-o(d).
\]
Finally, (6) and the upper bound \(L\) on every radix give
\(\log|A|\le d\log\min(R,L)+O(d)=\tau d^2+o(d^2)\), proving (28).

The theorem requires all prefix bases to grow past \(\sqrt d\), so that a
nonzero Voronoi carry costs more than the \(O(d)\) midpoint slack. It includes
three exponential scales in the prefix, but does not cover a prefix with
bounded radices; there the local linear-term bound (29) for arbitrary binary
patterns need not hold.
