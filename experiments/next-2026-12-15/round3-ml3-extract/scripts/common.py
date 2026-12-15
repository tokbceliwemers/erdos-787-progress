"""Shared exact-count helpers for round3-ml3-extract.
Definitions (ML3.md §3): B_s(Y,A)=sum_rho 2*min(N/(2s)+1, A*(Y_rho+1)),
Y_rho = #{y in Y: y == rho (mod s)}, N = ambient interval length (Y subset [1,N]).
E_uniform / D_uniform via exact integer FFT convolution (rounding checked).
No heuristic optimiser is used in this track's scripts.
"""
import numpy as np


def B_s(F, N, s, A):
    F = np.asarray(sorted(F), dtype=np.int64)
    counts = np.bincount(F % s, minlength=s)
    cap = N / (2 * s) + 1.0
    terms = 2.0 * np.minimum(cap, A * (counts + 1.0))
    return float(terms.sum()), counts


def sum_counts_exact(F):
    """Ordered pair-sum counts r(s) via FFT, verified by rounding tolerance."""
    F = np.asarray(sorted(F), dtype=np.int64)
    lo = int(F[0]); hi = int(F[-1])
    a = np.zeros(hi - lo + 1, dtype=np.float64)
    a[F - lo] = 1.0
    # next pow2 convolution via rfft for speed at large N
    L = 1 << int(np.ceil(np.log2(2 * len(a))))
    fa = np.fft.rfft(a, L)
    c = np.fft.irfft(fa * fa, L)[: 2 * len(a) - 1]
    r = np.rint(c).astype(np.int64)
    err = float(np.max(np.abs(c - r))) if len(c) else 0.0
    assert err < 1e-3, f"FFT rounding err {err}"
    return r, lo, err


def energy_stats(F):
    F = list(F)
    n = len(F)
    r, lo, err = sum_counts_exact(F)
    E_unif = float(np.sum(r.astype(np.float64) ** 2) / n ** 4)
    out = {
        "n": n,
        "span_grid": int(max(F) - min(F) + 1),
        "maxgap_diff": int(np.max(np.diff(sorted(F)))) if n > 1 else 0,
        "E_uniform_exactFFT": E_unif,
        "D_uniform": float((1.0 / n) / E_unif),
        "W_lower_from_uniform(=1/E_unif)": float(1.0 / E_unif),
        "Rmax_ordered": int(r.max()),
        "sumset_size": int(np.sum(r > 0)),
        "fft_round_err": err,
    }
    return out
