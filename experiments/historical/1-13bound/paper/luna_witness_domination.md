# Maximal-independent domination of successive witness layers

Let \(A\subset\mathbb Z_{>0}\) be finite, put \(k=M(A)\), and let
\(W_1\subseteq A\) be a witness layer (in the rank-one application,
\(W_1=(S\mathbin{\hat+}S)\cap A\)). For \(j\ge1\), define
\[
W_{j+1}=(W_j\mathbin{\hat+}W_j)\cap A.
\]
The following domination relation uses actual witnesses, not a closure
assumption.

## A maximal-independent cover and its iterates

For \(W_j\ne\varnothing\), take an inclusion-maximal independent set
\(D_j\) in the conflict graph induced on \(W_j\). Then \(|D_j|\le k\).
If \(w\in W_j\setminus D_j\), maximality supplies \(d\in D_j\),
\(d\ne w\), with \(w+d\in A\). Thus \(w+d\in W_{j+1}\) and
\[
W_j\subseteq D_j\cup(W_{j+1}-D_j).
\tag{1}
\]
For any nonempty finite \(C\) in the same abelian group,
\[
|W_j-C|
\le |D_j-C|+|D_j|\,|W_{j+1}-C|.
\]
Since \(D_j\ne\varnothing\), \(|D_j-C|\le k|C|\). If
\(W_{j+1}\ne\varnothing\), a translate of \(C\) is contained in
\(W_{j+1}-C\), so \(|W_{j+1}-C|\ge|C|\). Therefore
\[
|W_j-C|\le2k\,|W_{j+1}-C|.
\tag{2}
\]
Iterating, whenever all intervening witness layers are nonempty,
\[
|W_j-C|\le(2k)^t|W_{j+t}-C|.
\tag{3}
\]
For \(j=1\), (2), assuming \(W_2\ne\varnothing\), is exactly
\[
|W_1-(B+B)|\le2k\,|W_2-(B+B)|
\tag{4}
\]
for every nonempty \(B\). This proves the proposed translate bound
under the stated nonemptiness condition.

The transport is only cardinal domination. It gives no upper bound on
\(|W_{j+1}-C|\), and over \(t\) generations it incurs \((2k)^t\).

## Direct application of the averaged-shift lemma

Choose a prime \(q\) with \(4s<q<8s\), so \(S=[s]\), \(W_1\), and
\(W_2\subseteq[4,4s]\) embed without wrap. The averaged-shift proof
from the shifted-body lemma works with this modulus as well: if
\[
|W_{\rm cov}-(B+B)|\le s/4,
\tag{5}
\]
then at least \(s/4\) shifts are unblocked and have
\(|(x+B)\cap S|\ge |B|/16\). The constants weaken from the
\(q<4s\) version, but remain absolute. Averaging the ordered
residual-edge count over these shifts gives an actual independent set
of size
\[
\gg \min\left\{|B|,\frac{s}{|E|+1}\right\}
\tag{6}
\]
when \(W_1\subseteq W_{\rm cov}\cup E\).

First take \(W_{\rm cov}=W_1\), \(E=\varnothing\), and \(B=W_2\).
By (4), if
\[
2k\,|W_2-(W_2+W_2)|\le s/4,
\tag{7}
\]
then (6) gives an independent subset of size
\(\gg\min(|W_2|,s)\). If
\(0<\delta<1\), \(|W_2|\asymp s/k^{2-\delta}\gg k\), and \(W_2\) has integer
doubling \(|W_2+W_2|\le K|W_2|\), Plünnecke--Ruzsa gives
\[
|W_2-(W_2+W_2)|=|W_2-2W_2|\le K^3|W_2|.
\]
Thus \(K\le c k^{(1-\delta)/3}\), for a sufficiently small absolute
\(c\), implies (7), contradicting \(\alpha(G_A)\le k\). This verifies
the stated direct bridge under the explicit small-doubling
hypothesis.

## A near-complete structured subset of \(W_2\) would suffice

There is also a version using the improved \(s/k\) residual allowance.
Let \(B\subseteq W_2\) have integer doubling at most \(K\), and put
\[
W_{\rm cov}=D_1\cup(B-D_1),\qquad E_1=W_1\setminus W_{\rm cov},
\]
where \(D_1\) is the maximal independent set used in (1). A vertex
\(w\in E_1\) has a true witness representation \(w=w_2-d\) with
\(w_2\in W_2\setminus B\), so
\[
|E_1|\le k|W_2\setminus B|.
\tag{8}
\]
This \(W_{\rm cov}\) may contain extra points not in \(W_1\); avoiding
them is harmless. Its difference set is bounded by
\[
\begin{split}
|W_{\rm cov}-(B+B)|
&\le |D_1-(B+B)|+|(B-D_1)-(B+B)|\\
&\le k|B+B|+k|B-2B|\\
&\le 2kK^3|B|.
\end{split}
\tag{9}
\]
Consequently it suffices that
\[
|B|\gg k,\qquad
|W_2\setminus B|\le c\,s/k^2,\qquad
K^3|B|\le c\,s/k
\tag{10}
\]
for small enough absolute \(c\). Equations (5)--(6) then give an
independent subset larger than \(k\). If
\(|W_2|\asymp s/k^{2-\delta}\), the middle condition in (10) asks
for a structured \(B\) covering all but \(O(k^{-\delta})\) of \(W_2\);
the last condition asks \(K\ll k^{(1-\delta)/3}\) when
\(|B|\asymp|W_2|\).

## The remaining inverse gate

The translate domination (1), together with hereditary
\(\alpha\le k\), does not furnish such a \(B\) by the argument here;
this is a missing implication, not a counterexample to one. The
elementary size consequence of (1) is only \(|W_1|\le k+k|W_2|\).
Repeating (1) gives the multi-generation bound (3), not an
additive-energy or small-doubling bound for \(W_2\). A usual BSG
conclusion giving only a polynomially small relative subset of \(W_2\)
does not by itself suffice for (8): if
\(|W_2|\asymp s/k^{2-\delta}\), it may leave a complement of order
\(|W_2|\), while (10) permits only \(O(s/k^2)\).

For this route, a sufficient remaining gate is a large, nearly covering structured part
\(B\subseteq W_2\) with
\[
|W_2\setminus B|\ll s/k^2,\qquad
|B|\gg k,\qquad
K^3|B|\ll s/k,
\]
or some different \(B\) for which
\(|W_2-(B+B)|\ll s/k\) and \(|B|\gg k\). Small \(|W_2|\) and the
single Fourier coefficient from the two-step dichotomy do not provide
this structure or control the complement. No global small-doubling
claim is made.
