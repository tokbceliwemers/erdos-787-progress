# Ruzsa hosts rule out a logarithmic dense-run bound

The dense-run reduction in [magnitude_shell_profile.md](magnitude_shell_profile.md)
shows that a universal bound of \(O(\log k)\) on consecutive dyadic shells
of mass at least \(2k\) would imply
\(|A|\le \exp(O((\log k)^2))\). That proposed sufficient condition cannot
hold: Ruzsa's known construction itself has a much longer run.

## Construction and shell alignment

Use the ordinary-lattice Ruzsa host from
`ruzsaIntSet_props` in `AsymptoticClosureStandalone.lean`. Let
\(q=2^d\), \(r=q^2=4^d\), and
\[
 B_s=\{u\in\mathbb Z^d:\|u\|_2^2\le s\},\qquad
 A_i=\pi_Q\bigl(2^i(c+B_{r-i})\bigr),\quad 0\le i\le r,
\]
where \(c=(4r+1,\ldots,4r+1)\),
\(\pi_Q(x)=\sum_{j=0}^{d-1}x_jQ^j\), and
\(Q=2^{r+1}(5r+1)+1\), the base used by `ruzsaIntSet`. The formalized
Ruzsa bound gives
\[
 M(A)\le K_d:=r2^d=2^{3d}.
\tag{1}
\]

Every coordinate of \(c+u\), for \(u\in B_r\), lies in
\([c-q,c+q]\). Since \(c=4q^2+1>3q\), the radix values of all unscaled
vectors lie in an interval whose endpoint ratio is less than 2. Let \(m\)
be the minimum unscaled radix value. Since \(Q-1>2q\), a change of one in
the last coordinate outweighs every possible change in lower coordinates.
Thus the last coordinate is the leading digit: the unique minimizer in
\(B_r\) has last coordinate \(-q\) and all other coordinates zero. Its
squared norm is exactly \(r\), so it is absent from every \(B_{r-i}\)
with \(i\ge1\).
Consequently, every unscaled value from \(B_{r-i}\) is in \([m,2m)\),
and is strictly greater than \(m\) when \(i\ge1\). After scaling by
\(2^i\), the whole layer \(A_i\) lies in dyadic shell \(i\) (with the
usual closed lower endpoint only for shell 0). Injectivity of the radix
map gives
\[
 |A_i|=|B_{r-i}|.
\tag{2}
\]

## A long dense run

For \(0\le i\le\lfloor r/2\rfloor\), set \(s=r-i\ge r/2\), and let
\[
 a_d=\left\lfloor\sqrt{\frac{r}{2d}}\right\rfloor
     =\left\lfloor\frac{2^d}{\sqrt{2d}}\right\rfloor.
\]
The cube \([-a_d,a_d]^d\cap\mathbb Z^d\) lies in \(B_s\), since
\(d a_d^2\le r/2\le s\). Therefore
\[
 |A_i|=|B_s|\ge(2a_d+1)^d.
\tag{3}
\]
As \(d\to\infty\),
\[
 \log((2a_d+1)^d)=d^2\log 2-\tfrac12d\log d+O(d),
 \qquad \log(2K_d)=3d\log2+O(1).
\]
Thus (3) exceeds \(2K_d\), and hence \(2M(A)\), for all sufficiently
large \(d\). The shells \(0,1,\ldots,\lfloor r/2\rfloor\) are then all
dense. Their run length is
\[
 \lfloor r/2\rfloor+1=\Theta(4^d),
\]
whereas \(\log(2M(A))\le\log(2K_d)=O(d)\). In particular,
\[
 \frac{\text{dense-run length}}{\log(2M(A))}\longrightarrow\infty.
\]
Already at \(d=4\), the cube estimate gives \(11^4=14641>2K_d=8192\),
so 129 consecutive shells pass the \(2M(A)\) threshold.

## Consequence for the proof route

The dense-run implication remains valid as a one-way reduction, but the
stronger claim “every host has only \(O(\log k)\) consecutive dense
shells” is contradicted by the standard Ruzsa family. Long dense runs are
compatible with the conjectured quasipolynomial extremal scale. The next
version of a shell argument must therefore control more than run length—
for example, a profile-sensitive quantity coupled to the exact
cross-layer witness structure. The Ruzsa example is a required test case
for any such lemma. The arithmetic inequality behind (3) is checked for
dimensions 4 through 80 by `code/verify_ruzsa_dense_shell_obstruction.py`;
the asymptotic conclusion follows from the displayed logarithmic estimates,
not from finite testing.
