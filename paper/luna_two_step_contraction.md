# Two-step contraction: verified logarithmic bound and the remaining gap

Let \(S\) be a full arithmetic progression of size \(s\), let
\[
W_1=(S\mathbin{\hat+}S)\cap A,\qquad
W_2=(W_1\mathbin{\hat+}W_1)\cap A,
\]
and suppose the induced conflict graphs on \(S\) and \(W_1\) both have
independence number at most \(k\). (This follows if \(k\ge M(A)\).)
Write \(m=|W_1|\) and \(u=|W_2|\).

## The unconditional two-step estimate

The single-layer triangle estimate (4) of
[tagged_witness_triangle_bound.md](tagged_witness_triangle_bound.md)
applies to any \(X\subseteq A\) whose induced conflict graph has
independence number at most \(k\), provided \(|X|\ge4k^2\):
\[
 |(X\mathbin{\hat+}X)\cap A|
 \ge c\,|X|\,\frac{\log(2k)}{k}
 \tag{1}
\]
for an absolute \(c>0\). Applying (1) first to \(S\) and then to
\(W_1\) gives
\[
m\ge c s\frac{\log(2k)}k,\qquad
u\ge c m\frac{\log(2k)}k
 \ge c^2s\frac{\log^2(2k)}{k^2}.
\tag{2}
\]
The second application is legitimate as soon as
\(c s\log(2k)/k\ge4k^2\), e.g. for all sufficiently large \(k\)
when \(s\ge k^3\). Thus (2) holds under the stated local hypotheses
and a concrete size threshold. This remains a logarithmic, not a
fixed-power, saving: for every fixed \(\delta>0\),
\(\log^2 k=o(k^\delta)\).

## Why the immediate energy route stops short

Let \(r(z)\) be the number of unordered distinct pairs from \(W_1\)
summing to \(z\). Turán's theorem and \(\alpha(G_{W_1})\le k\) imply
\[
e(G_{W_1})\ge \frac{m^2/k-m}{2},\qquad
\sum_{z\in W_2}r(z)=e(G_{W_1}).
\tag{3}
\]
Consequently \(u\ge m/k-1\), the elementary one-step bound. If one
assumes \(u\le s/k^{2-\delta}\), (3) only forces
\[
\max_{z\in W_2}r(z)
 \ge \frac{e(G_{W_1})}{u}
 \gg \frac{m^2}{ku}.
\]
At the smallest \(m\) allowed by (2), this is only a
\(\gg m\log(2k)/k^\delta\) representation count, a \(k^{-\delta}\)
fraction of all possible representations of one sum. In energy form,
\[
E(W_1):=\sum_z r(z)^2
 \ge \frac{e(G_{W_1})^2}{u},
\qquad
\frac{E(W_1)}{m^3}
 \gg \frac{m}{k^2u}
 \gg \frac{\log(2k)}{k^{1+\delta}}.
\tag{4}
\]
This does not give a large-doubling contradiction: the normalized
energy in (4) still tends to zero by a power of \(k\), and a
Balog–Szemerédi–Gowers extraction from that energy can lose a
power of \(k\). Nor does (3)–(4) control how the high-representation
sums are positioned relative to the full progression \(S\). The
missing bridge is an independence-sensitive statement connecting
such additive structure in \(W_1\) to a large independent subset of
\(S\), or a stronger lower bound on the portion of \(W_1+W_1\) that
must lie in \(A\).

No power-saving two-step bound or matching two-layer construction is
established here. In particular, this is not a counterexample to
\(|W_2|\gg s/k^{2-\delta}\); it records the verified logarithmic
bound and the precise point where the direct triangle/energy attempt
stops.