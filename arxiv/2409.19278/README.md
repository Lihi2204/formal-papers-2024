# Explicit Construction of Recurrent Neural Networks Effectively Approximating Discrete Dynamical Systems (`arXiv:2409.19278v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two mathematical discrepancies in the proof and remark statements of Chikara Nakayama and Tsuyoshi Yoneda, *"Explicit construction of recurrent neural networks effectively approximating discrete dynamical systems"* (`arXiv:2409.19278v1`, `main.tex`). Both counterexamples and their adjusted formulations are formalized and verified under standard Lean axioms in `Papers/arxiv_2409_19278/Errata.lean`, `Papers/arxiv_2409_19278/Discretization.lean`, and `Papers/arxiv_2409_19278/RnnConstruction.lean`.

### 1. Section 2 Voronoi Cell-Width Spacing Condition vs. Covering Radius

- **Location**: `main.tex`, Section 2 (lines 186–187), used in the proof of Theorem 1 (line 153).
- **Compiled statement**: For $K \in \mathbb{Z}_{\ge 1}$ and any constant $C > 1$ ("slightly larger than $1$"), Section 2 chooses grid points $-1 < a_1^K < a_2^K < \cdots < a_K^K < 1$ satisfying
  $$\sup\left\{\frac{a_{k+1}^K - a_{k-1}^K}{2}\ (1 < k < K),\ \frac{a_1^K + a_2^K}{2} + 1,\ 1 - \frac{a_{K-1}^K + a_K^K}{2}\right\} \le \frac{C}{K}.$$
- **Why the literal intermediate inequality fails for $1 < C < 2$**: For every $K \ge 2$ and every tuple $(a_1^K, \dots, a_K^K) \in \mathbb{R}^K$, the $K$ Voronoi cell widths telescope identically to the length $2$ of $[-1, 1]$:
  $$\left(\frac{a_1^K + a_2^K}{2} + 1\right) + \sum_{k=2}^{K-1} \frac{a_{k+1}^K - a_{k-1}^K}{2} + \left(1 - \frac{a_{K-1}^K + a_K^K}{2}\right) = 2$$
  (`Papers.arxiv_2409_19278.grid_spacing_sum_eq_two`). Hence their maximum is always at least $2 / K$, so no $K$-point grid satisfies `SatisfiesLiteralCellWidthBound` when $\delta < 2 / K$—in particular for $\delta = C / K$ with $1 < C < 2$ (`not_satisfiesLiteralCellWidthBound_of_lt_two_div`, and concrete instance $K = 3, C = 3/2$ in `counterexample_literal_cell_width_C_three_halves`).
- **Adjusted formulation (preserving Theorem 1 verbatim)**: The nearest-neighbor quantization error bound $|x - \bar{x}| \le C / K$ on $[-1, 1]$ requires only the *covering radius* (half-cell width) bound
  $$a_1^K + 1 \le \frac{C}{K}, \qquad \frac{a_{k+1}^K - a_k^K}{2} \le \frac{C}{K}\ (1 \le k < K), \qquad 1 - a_K^K \le \frac{C}{K}.$$
  Perturbing the uniform cell centers $c_k = -1 + (2k - 1)/K$ within radius $\eta = \min\!\left(\frac{1}{2K}, \frac{C - 1}{K}\right) > 0$ yields a valid non-degenerate grid for **every** $K \ge 1$ and **every** $C > 1$ (`exists_validGrid`, illustrated for $K = 3, C = 3/2$ in `covering_radius_grid_exists_C_three_halves`). Consequently, **Theorem 1 (eq. (3)) holds verbatim** for all $L \ge 1$, $K \ge 1$, and $C > 1$ (`explicit_rnn_approximation_from_past`, `explicit_rnn_approximation`).

### 2. Non-Strict Rank Bound (and Factor-Index Typo) in Remark 1

- **Location**: `main.tex`, Section 2, Remark 1 (lines 376–379).
- **Compiled statement**: *"The rank of $W$ is less than $L-1$, because $Y$ is the product of the $N \times (L-1)$-matrix $[\sigma_i^*(\ell-1)]_{i,\ell}$ and $(L-1) \times N$-matrix $[\sigma_j(\ell)]_{\ell,j}$."*
- **Why the strict inequality fails (and factor-index note)**:
  1. Multiplying an $N \times (L - 1)$ matrix by an $(L - 1) \times N$ matrix bounds $\mathrm{rank}\,W$ above by $L - 1$, not strictly below $L - 1$. Under all standing hypotheses of Section 1 (delay-coordinate map $\Phi$, recursive generated time series $y$, finite $\lambda \ge 0$, valid grid $G$, and invertible Gram matrix $X(h)$), equality $\mathrm{rank}\,W = L - 1$ is attained both at $L = 2$ (`counterexample_remark_rank_L_two`, where $\mathrm{rank}\,W = 1 = L - 1$) and at $L = 1$ (`counterexample_remark_rank_L_one`, where $\mathrm{rank}\,W = 0 = L - 1$).
  2. In the factorization of $Y = \bigl[\sum_{\ell=1}^{L-1} \sigma_i^*(\ell)\sigma_j(\ell)\bigr]_{i,j}$ (eq. (10), line 373), the left factor on line 377 has entry $\sigma_i^*(\ell)$ (`ValidGrid.rnnFactorLeft`), rather than $\sigma_i^*(\ell - 1)$ as printed on line 377.
- **Formalization**: Replace the strict inequality $\mathrm{rank}\,W < L - 1$ by the non-strict bound $\mathrm{rank}\,W \le L - 1$, proved via the corrected factorization $Y = [\sigma_i^*(\ell)]_{i,\ell} [\sigma_j(\ell)]_{\ell,j}$ (`ValidGrid.rnnTargetMatrix_eq_mul` and `ValidGrid.rank_rnnRecurrentMatrix_le` in `RnnConstruction.lean`).

## Source & Attribution

- **Title**: *Explicit construction of recurrent neural networks effectively approximating discrete dynamical systems*
- **Author(s)**: Chikara Nakayama, Tsuyoshi Yoneda
- **Copyright**: Copyright © 2024 Chikara Nakayama, Tsuyoshi Yoneda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.19278 (`arXiv:2409.19278v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of Chikara Nakayama and Tsuyoshi Yoneda, *"Explicit construction of recurrent neural networks effectively approximating discrete dynamical systems"* (`arXiv:2409.19278v1`), verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Given a bounded discrete time series $y : \mathbb{Z} \to [-1, 1]$ generated by a delay-coordinate map $\Phi : [-1, 1]^L \to [-1, 1]^L$ ($L \ge 1$) with finite maximum Lyapunov exponent $\lambda \ge 0$ and backward recursivity, the paper constructs an explicit recurrent neural network (RNN) of hidden dimension $1 \le N \le K^L$ solely from the non-positive history $\{y(t) : t \le 0\}$ (`explicitRnnFromPast`) whose scalar rollout $\hat{y}(t)$ satisfies

$$|\hat{y}(t) - y(t)| \le (2t + 1) e^{\lambda t} \frac{\sqrt{L}\,C}{K} \qquad (t \ge 0)$$

for every $K \ge 1$ and every $C > 1$.

## Module Map

- **`PaperLib/MeasureTheory/Constructions/PolynomialZeroSet.lean`**: Paper-independent multivariate polynomial zero-locus results over $\mathbb{R}$: closedness (`MvPolynomial.isClosed_zeroLocus_real`), Lebesgue nullity (`MvPolynomial.volume_zeroLocus_eq_zero`), and existence of non-roots in every nonempty open hyperrectangle (`MvPolynomial.exists_mem_Ioo_eval_ne_zero`).
- **`Papers/arxiv_2409_19278/Defs.lean`**: Standing definitions from Section 1 (eqs. (1) and (2)) and Section 2 grid carrier: delay cube `DelayCube`, delay-coordinate shift invariance `IsDelayCoordMap`, delay vectors `delayVec`, generated time series `GeneratesTimeSeries`, maximum Lyapunov exponent `HasMaxLyapunovExp`, backward recursivity `IsRecursiveTimeSeries`, discrete-time RNN parameters and recurrence `RnnParams`, non-positive-history extension `extendNonpos`, and covering-radius non-degenerate grid `ValidGrid`.
- **`Papers/arxiv_2409_19278/Discretization.lean`**: Range discretization on $[-1, 1]$ (Section 2, lines 169–229), **Proposition 2** (`exists_closed_null_nondegen_grid`), existence of valid covering-radius grids for all $K \ge 1$ and $\delta > 1 / K$ (`exists_validGrid`), right-tie-breaking nearest-neighbor quantization matching $\arg\min_a |y(t) - (a - 0)|$ (eq. (5), `ValidGrid.quantize`, `ValidGrid.quantize_isRightArgmin`, `ValidGrid.quantize_isStrictLimitArgmin`), quantization error bounds (`ValidGrid.abs_quantize_sub_le`), and midpoint-avoidance stability (`ValidGrid.quantize_eq_of_not_midpoint`).
- **`Papers/arxiv_2409_19278/Dictionary.lean`**: Finite key-value dictionary $\{(\sigma_n^K, a_{k(n)}^K)\}_{n=1}^N$ (eqs. (6) and (7), $1 \le N \le K^L$), well-definedness of the symbolic trajectory $y^*(t)$ for all $t \ge -L$ via backward recursivity (`ValidGrid.symbolicSeries`), one-step delay-vector matching (eq. (8), `ValidGrid.exists_step_window_match`), and inductive Lyapunov error propagation (`ValidGrid.norm_delayVec_symbolicSeries_sub_le_of_eq_nonpos`, `ValidGrid.abs_symbolicSeries_sub_le`).
- **`Papers/arxiv_2409_19278/RnnConstruction.lean`**: Adjoint key operators $\sigma^*_n(\ell - 1) = 1/\sigma_n(\ell)$ (eq. (9)), inner-product set $G$ with $L \in G$ (`ValidGrid.cast_mem_innerProdSet`), **Lemma 3** (`ValidGrid.exists_closed_null_gram_singular`, `ValidGrid.exists_activation_invertible`), explicit RNN matrices $W = Y X^{-1}$, $W^{in}$, $W^{out}$, $r(0)$, and $\hat{y}(0)$ (eq. (10), `ValidGrid.constructedRnn`), **Remark 1** rank bound (`ValidGrid.rank_rnnRecurrentMatrix_le`), exact trajectory identity $\hat{y}(t) = y^*(t)$ (`ValidGrid.constructedRnn_output_eq_symbolicSeries`), **Theorem 1** (`explicitRnnFromPast`, `explicit_rnn_approximation_from_past`, `explicit_rnn_approximation` verbatim for all $L \ge 1, K \ge 1, C > 1$), and nontrivial standing-hypothesis non-vacuity (`theorem_hypotheses_nonvacuous`).
- **`Papers/arxiv_2409_19278/Errata.lean`**: Compiling counterexamples and adjusted formulations for two discrepancies in `arXiv:2409.19278v1` (detailed in `## Formalization Notes`).
- **`Papers/arxiv_2409_19278.lean`**: Umbrella module importing all files in this formalization.

## Source Correspondence

| Source Reference (`arXiv:2409.19278v1`) | Lean Declaration(s) |
|---|---|
| Sec. 1, eq. (1) & $Y_t$ | `IsDelayCoordMap`, `delayVec`, `GeneratesTimeSeries` |
| Sec. 1, max Lyapunov exponent $\lambda$ | `lyapunovQuotientSet`, `HasMaxLyapunovExp` |
| Sec. 1, recursivity | `IsRecursiveTimeSeries` |
| Sec. 1, eq. (2) (RNN dynamics) | `RnnParams`, `RnnParams.IsValid`, `RnnParams.state`, `RnnParams.output` |
| Sec. 1, Theorem 1 (eq. (3)) | `explicitRnnFromPast`, `explicit_rnn_approximation_from_past`, `explicit_rnn_approximation`, `theorem_hypotheses_nonvacuous` |
| Sec. 2, Proposition 2 | `exists_closed_null_nondegen_grid`, `exists_validGrid` |
| Sec. 2, eq. (5) | `ValidGrid.quantizeIdx`, `ValidGrid.quantize`, `ValidGrid.quantize_isRightArgmin`, `ValidGrid.quantize_isStrictLimitArgmin`, `ValidGrid.quantizeSeries` |
| Sec. 2, eqs. (6) and (7) | `ValidGrid.dictSize`, `ValidGrid.keyReal`, `ValidGrid.valReal`, `ValidGrid.dictSize_pos`, `ValidGrid.dictSize_le` |
| Sec. 2, symbolic rollout $y^*(t)$ & eq. (8) | `ValidGrid.symbolicSeries`, `ValidGrid.exists_step_window_match`, `ValidGrid.abs_symbolicSeries_sub_le` |
| Sec. 2, eq. (9) & Lemma 3 | `ValidGrid.adjointKey`, `ValidGrid.cast_mem_innerProdSet`, `ValidGrid.exists_closed_null_gram_singular`, `ValidGrid.exists_activation_invertible` |
| Sec. 2, eq. (10) (recurrent weight matrix $W = Y X^{-1}$) | `ValidGrid.rnnRecurrentMatrix`, `ValidGrid.constructedRnn` |
| Sec. 2, Remark 1 (rank bound on $W$) | `ValidGrid.rank_rnnRecurrentMatrix_le` |
| Sec. 2, exact rollout $\hat{y}(t) = y^*(t)$ | `ValidGrid.constructedRnn_state_and_output_eq`, `ValidGrid.constructedRnn_output_eq_symbolicSeries` |

## Scope

- All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no custom axioms.
- Two minor proof/remark discrepancies in the source preprint—the Section 2 Voronoi cell-width spacing inequality (lines 186–187, bypassed via the sharp covering-radius bound so Theorem 1 holds verbatim for all $K \ge 1$ and $C > 1$) and the non-strict Remark 1 rank inequality ($\mathrm{rank}\,W \le L - 1$ vs. $\mathrm{rank}\,W < L - 1$, plus the left-factor index typo on line 377)—are documented with compiling counterexamples and repairs in `## Formalization Notes` and `Papers/arxiv_2409_19278/Errata.lean`.
