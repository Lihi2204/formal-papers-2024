# Formalization of `arXiv:2405.11947`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yagub N. Aliyev, *The extremal values of the ratio of differences of power mean, arithmetic mean, and geometric mean*, `arXiv:2405.11947`, Mediterr. J. Math. 22, 163 (2025).

## Source & Attribution

- **Title**: *The extremal values of the ratio of differences of power mean, arithmetic mean, and geometric mean*
- **Author(s)**: Yagub Aliyev
- **Copyright**: Copyright © 2025 Yagub Aliyev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.11947 (`arXiv:2405.11947v3`); DOI: https://doi.org/10.1007/s00009-025-02937-9; Mediterr. J. Math. 22, 163 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, preparatory lemmas, reduction arguments, differential calculus, monotonicity analyses, main extremal theorems (Theorems 1 and 2), best-constant interpolation and power-ratio corollaries, and concrete non-vacuity witnesses are formalized in `namespace Papers.arxiv_2405_11947` with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), importing canonical `Real.powerMean` (`PaperLib.Analysis.PowerMean.Basic`), `Optimization.unitSimplex` (`PaperLib.Optimization.ConditionalGradient.SimplexBall`), and monotone L'Hôpital rules (`PaperLib.Analysis.MonotoneRatio.LHopital`).

A minor typographical omission in the prose restatement of Theorem 1(4) at `impan-article-2020Train.tex` line 504 (writing `α ≤ 1/2` rather than `0 < α ≤ 1/2`) is documented in [Formalization Notes](#formalization-notes), proved false in its literal form for `(n, α) = (3, -1)` (`Papers.arxiv_2405_11947.line504_literal_counterexample`), and proved in its repaired `0 < α ≤ 1/2` form matching Theorem 1(4) (`Papers.arxiv_2405_11947.am_gm_interpolation_part4`). Two open questions noted in Section 3 (evaluating extrema of `(P_α - P_β)/(P_γ - P_δ)` and extending the Wen–Cheng–Gao lower bound for `ω₂` to `ω₁` at lines 512–514) are speculative remarks rather than claimed theorems.

## Module Structure

- `Papers/arxiv_2405_11947.lean`: root re-export module for `Papers.arxiv_2405_11947`.
- `Papers/arxiv_2405_11947/Defs.lean`: `arithMean`, `geomMean`, `harmMean`, `quadMean`, `meanRatio`, `qFun` on `Optimization.unitSimplex (Fin n)`, `twoPointTuple`, curves `gCurve`, `pCurve`, `fCurve`, coordinate change `sMap`, auxiliary functions `uFun`, `vFun`, `wFun`, and extremal constants `nu1..nu4`, `omega1..omega4`.
- `Papers/arxiv_2405_11947/Lemmas.lean`: Lemma 2.1 (`tendsto_powerMean_sub_div`), Equation (1) (`tendsto_geom_sub_arith_div_power_sub_arith`), and Lemma 2.3 Hardy–Littlewood–Pólya quotient trichotomies (`quotient_trichotomy_pos`, `quotient_trichotomy_neg`, `quotient_trichotomy_of_deriv_div_strictAnti_*`, `exists_uShape_of_trichotomy`, `exists_capShape_of_trichotomy`).
- `Papers/arxiv_2405_11947/ThreeVarOpt.lean`: Lemma 2.2 three-variable power-sum optimization (`threeVar_powSum_strictAnti`, `threeVar_powSum_strictMono`, `threeVar_powSum_extrema`).
- `Papers/arxiv_2405_11947/Reduction.lean`: continuity of `qFun` and `fCurve` on `Optimization.unitSimplex (Fin n)` (reusing `Optimization.isCompact_unitSimplex` / `Optimization.unitSimplex_nonempty`), permutation invariance, reduction of positive interior extrema (`2 < n`) to `twoPointTuple` (`strict_two_var_straddle`, `pos_extremizer_eq_fCurve`), boundary (`x₁ = 0`) bounds for `r > 0`, unboundedness below for `α < 0`, and global reduction theorems (`qFun_min_on_unitSimplex_attained_by_fCurve_neg`, `qFun_bounds_on_unitSimplex_by_fCurve_pos`).
- `Papers/arxiv_2405_11947/CurveW.lean`: coordinate reparametrization `sMap`/`sInv`, properties and monotonicity of `uFun`, `vFun`, `wS = U * V`, diagonal derivatives (`hasDerivAt_wS_one`), endpoint limits, `r = 2` simplification, and `wS` monotonicity trichotomies.
- `Papers/arxiv_2405_11947/CurveDerivatives.lean`: derivatives `g'`, `g''`, `p'`, `p''`, identity `g''/p'' = (g'/p') * W` (`deriv2_g_div_p_eq`), unit crossings `μ₁..μ₄` of `wFun` (`wFun_cross_*`), and monotonicity intervals of `g'/p'` across all six parameter regimes.
- `Papers/arxiv_2405_11947/CurveExtrema.lean`: monotonicity intervals of `fCurve` via Lemmas 2.3 and 2.4 (`fCurve_shape_*`, `fCurve_strictMono_mid`), interior attainment of `ν₁..ν₄` (`nu1_attained`..`nu4_attained`), and bounds comparing `ω₁..ω₄` with `1 / α` and boundary exponents.
- `Papers/arxiv_2405_11947/MainTheorems.lean`: Theorem 1 (`theorem1_part1`..`theorem1_part5`, `*_sharp`, `theorem1_part1_unbounded_below`), AM–GM interpolation (`am_gm_interpolation_part4`, `am_gm_interpolation_part4_best`), line 504 counterexample (`line504_literal_counterexample`), `P_r^r` / `(P_r^r - G_n^r) / (A_n^r - G_n^r)` substitution corollaries (`rpow_ratio_eq_meanRatio`, `theorem1_rpow_ratio`, `am_gm_rpow_interpolation_part4`), Theorem 2 (`theorem2_part1_strictMono`, `theorem2_part2_strictAnti`, `theorem2_part3_strictMono`, `theorem2_part4_strictAnti`, `theorem2_part1_tendsto`, `theorem2_part2_tendsto`), and concrete witnesses (`witness_*`).

## Source Correspondence

| Source Reference | Lean Declaration(s) | File |
| :--- | :--- | :--- |
| Section 1 (lines 135–148) | `arithMean`, `geomMean`, `harmMean`, `quadMean`, `meanRatio` | `Defs.lean` |
| Lemma 2.1 (lines 161–199) | `tendsto_powerMean_sub_div` | `Lemmas.lean` |
| Equation (1) (lines 201–204) | `tendsto_geom_sub_arith_div_power_sub_arith` | `Lemmas.lean` |
| Lemma 2.2 (lines 208–245) | `threeVar_powSum_strictAnti`, `threeVar_powSum_strictMono`, `threeVar_powSum_extrema` | `ThreeVarOpt.lean` |
| Lemma 2.3 (lines 247–253) | `quotient_trichotomy_pos`, `quotient_trichotomy_neg`, `exists_*Shape_of_trichotomy` | `Lemmas.lean` |
| Lemma 2.4 (lines 255–260) | `Real.strictMonoOn_div_sub_*`, `Real.strictAntiOn_div_sub_*` | `PaperLib.Analysis.MonotoneRatio.LHopital` |
| Section 3 reduction (lines 269–290, 484–486) | `qFun`, `fCurve`, `strict_two_var_straddle`, `pos_extremizer_eq_fCurve`, `qFun_*` | `Defs.lean`, `Reduction.lean` |
| Section 3 calculus of `g, p, U, V, W` (lines 290–426) | `hasDerivAt_*`, `deriv2_g_div_p_eq`, `wFun_cross_*`, `gDeriv_div_pDeriv_mono_*` | `CurveW.lean`, `CurveDerivatives.lean` |
| Section 3 monotonicity of `f` and `ν₁..ν₄` (lines 427–482) | `fCurve_shape_*`, `fCurve_strictMono_mid`, `nu1_attained`..`nu4_attained` | `CurveExtrema.lean` |
| Theorem 1 (lines 489–502) | `theorem1_part1`..`theorem1_part5`, `*_sharp`, `theorem1_part1_unbounded_below` | `MainTheorems.lean` |
| AM–GM & `P_r^r` corollaries (lines 504–514) | `am_gm_interpolation_part4*`, `line504_literal_counterexample`, `theorem1_rpow_ratio`, `am_gm_rpow_interpolation_part4` | `MainTheorems.lean` |
| Theorem 2 (lines 518–538) | `theorem2_part1_strictMono`, `theorem2_part2_strictAnti`, `theorem2_part3_strictMono`, `theorem2_part4_strictAnti`, `theorem2_part1_tendsto`, `theorem2_part2_tendsto` | `MainTheorems.lean` |

## Formalization Notes

Source: Yagub N. Aliyev, *The extremal values of the ratio of differences of power mean, arithmetic mean, and geometric mean*, `arXiv:2405.11947`, `impan-article-2020Train.tex`.

### 1. Prose Corollary Hypothesis Omission (`impan-article-2020Train.tex:504`, Case 1)

- **Compiled statement**: Immediately after Theorem 1 (where part 4 explicitly requires `0 < α ≤ 1/2` at line 498), the informal interpolation restatement on line 504 writes:
  `if 1/2 ≤ α < 1 and n ≥ 1/(1 - α), or if α ≤ 1/2 and n ≥ 1/α, then η = n^(1/α - 1) and δ = (n/(n - 1))^(1/α - 1) are the best constants for δ P_α + (1 - δ) G_n ≤ A_n ≤ η P_α + (1 - η) G_n`.
- **Counterexample (`Papers.arxiv_2405_11947.line504_literal_counterexample`)**: Without `0 < α`, the second branch permits negative `α`. Taking `n = 3` (`2 < n`), `α = -1` (`α ≠ 0, 1`, `α ≤ 1/2`, `1/α = -1 ≤ 3`), `η = 3^(1/(-1) - 1) = 1/9`, and the positive tuple `x = (1, 1, 2)` yields `P_{-1}(x) = 6/5 < G_3(x) = 2^(1/3) < 13/10 < 4/3 = A_3(x)`, so `(1/9) P_{-1}(x) + (8/9) G_3(x) < A_3(x)` violates the upper inequality under standard Lean axioms.
- **Repair (`Papers.arxiv_2405_11947.am_gm_interpolation_part4`, `Papers.arxiv_2405_11947.am_gm_interpolation_part4_best`)**: Restoring `0 < α ≤ 1/2` (matching Theorem 1, part 4 at line 498) makes both interpolation inequalities and both best-constant optimality claims valid for all nonnegative tuples.

### 2. Proof-Exposition Notes (Theorem Statements Unchanged)

- **Lemma 2.1 intermediate Taylor display (`impan-article-2020Train.tex:191`)**: An intermediate expansion omits a `1/n` factor before `((α - β)/2) ∑ (x_j - 1)^2` (matching `1/n` in `P_γ - P_δ`), which cancels in the limit quotient; Lemma 2.1 (`tendsto_powerMean_sub_div`) and Equation (1) (`tendsto_geom_sub_arith_div_power_sub_arith`) hold verbatim as stated.
- **Theorem 2, part 4 monotonicity argument (`impan-article-2020Train.tex:531–536`)**: The proof sketch explicitly verifies `h(x_1, ..., x_n, G_n) > h(x_1, ..., x_n)` (`α < 1, α ≠ 0`), which yields strict monotonicity of the maxima `ω₁` and `ω₃` (and, reversed, `ω₂`), whereas the minimum `ω₄` (`0 < α < 1/2`) requires appending `P_α` rather than `G_n` (`h(x_1, ..., x_n, P_α) < h(x_1, ..., x_n)` via strict weighted AM–GM); formalized in `Papers.arxiv_2405_11947.theorem2_part4_strictAnti`.
- **Theorem 2, part 1 limit for `-1 < α < 0` (`impan-article-2020Train.tex:537`)**: Evaluating `h_n(1, ..., 1, 1/n)` produces a `0/0` indeterminate form as `n → ∞`; `Papers.arxiv_2405_11947.theorem2_part1_tendsto` resolves it rigorously via `A_n - G_n ≤ (log n)/n` and Bernoulli's inequality for `(1 + (n^(-α) - 1)/n)^(-1/α)`.
