# Formalization of `arxiv-2405.06812`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Title**: *A generation theorem for the perturbation of strongly continuous semigroups by unbounded operators*
**Authors**: Xuan-Quang Bui, Nguyen Duc Huy, Vu Trong Luong, and Nguyen Van Minh (`arXiv:2405.06812`)
**Source**: `main.tex`
**Top-level umbrella**: `Papers/arxiv-2405.06812.lean` (`Papers.arxiv_2405_06812`)

---

## Formalization Notes

The notes below record three mathematical discrepancies identified in
`main.tex` (*A generation theorem for the perturbation of strongly
continuous semigroups by unbounded operators*, by Xuan-Quang Bui, Nguyen Duc Huy, Vu Trong Luong,
and Nguyen Van Minh).

---

### Note 1: Feller-Norm Equality in Remark 2.3

1. **Exact source location**:
   `main.tex`, Section 2, Remark 2.3, lines
   244–249:
   ```tex
   |Cx| :=\sup_{t\ge 0}\| T_A(t)Cx\|
   &= M\| Cx\|
   \\
   & \le M\|C\| |x|.
   ```
2. **Mathematical explanation of the counterexample**:
   Under the uniform bound `‖T_A(t)‖ ≤ M` (`M ≥ 1`, `ω = 0`), the Feller norm
   `|y| := sup_{t ≥ 0} ‖T_A(t) y‖` satisfies the **inequality** `|y| ≤ M ‖y‖` (line 206), not the
   equality `|y| = M ‖y‖`. Whenever `M > 1` and `C x ≠ 0` is a fixed point of `T_A(t)` (so
   `T_A(t)(C x) = C x` for all `t ≥ 0`), one has `|C x| = ‖C x‖ < M ‖C x‖`. Even when `M > 1` is the
   **sharp optimal** uniform growth constant of `(T_A(t))_{t ≥ 0}` — for example on `ℂ × ℂ` (equipped
   with the product `sup` norm) with `T_A(t)(x, y) = (x + (1 - e^{-t}) y, e^{-t} y)`, whose optimal
   uniform bound at `ω = 0` is `M = 2` — taking `B(x, y) = (x, 0)` and `u = (1, 0)` gives
   `|B u| = 1 ≠ 2 = 2 ‖B u‖`.
3. **Compiling Lean counterexamples**:
   * `Papers.arxiv_2405_06812.erratum1_fellerNorm_counterexample_tightTwo`
     (`Papers/arxiv-2405.06812/Generation.lean`): on `ℂ × ℂ`, `tightTwoSemigroup` satisfies
     `tightTwoSemigroup_hasGrowthBound : HasGrowthBound 0 2` with `M = 2` optimal
     (`tightTwoSemigroup_growth_tight`), while for `B = fst.prod 0` and `u = (1, 0)` one has
     `tightTwoSemigroup_hasGrowthBound.fellerNorm (B u) = 1` and `2 * ‖B u‖ = 2`, so
     `tightTwoSemigroup_hasGrowthBound.fellerNorm (B u) ≠ 2 * ‖B u‖`.
   * `Papers.arxiv_2405_06812.erratum1_fellerNorm_counterexample_complex`
     (`Papers/arxiv-2405.06812/Generation.lean`): 1D counterexample on `ℂ` with
     `S = StronglyContinuousSemigroup.id ℂ`, `hb : S.HasGrowthBound 0 2`, `B = 1`, `x = 1`.
4. **Sharp amended theorem and valid conclusions**:
   * Replacing `=` on line 246 with `≤` (`|C x| ≤ M ‖C x‖ ≤ M ‖C‖ ‖x‖ ≤ M ‖C‖ |x|`) is proved in
     `Papers.arxiv_2405_06812.fellerNorm_clm_le` (`Papers/arxiv-2405.06812/Generation.lean`):
     `hb.fellerNorm (B x) ≤ M * ‖B‖ * hb.fellerNorm x`.
   * All growth-bound conclusions in Remark 2.3 (line 253) and the closing remark of Section 2
     (lines 295–302) remain valid without extra hypotheses and are proved in
     `Papers.arxiv_2405_06812.existsUnique_complexGenerator_eq_add_bounded_zero` and
     `Papers.arxiv_2405_06812.existsUnique_complexGenerator_eq_add_bounded`.

---

### Note 2: Missing `M ^ 2` Factor in the Yosida-Distance Bound (Theorem 3.4)

1. **Exact source location**:
   `main.tex`, Section 3, Theorem 3.4,
   statement Eq. (3.8) on line 362 (`d_Y(A + C_1, A + C_2) ≤ ‖C_1 - C_2‖_A`), proof lines 397–412,
   and propagated prefactor in the proof of Corollary 3.7 (Eq. (3.15), line 467).
2. **Mathematical explanation of the counterexample**:
   In Eq. (3.2) (Section 3, line 318), the perturbation norm on
   `𝒢ℒ_A(𝕏)` is defined by
   `‖C‖_A := M⁻¹ sup_{μ > ω} ‖(μ - ω) C R(μ, A)‖`.
   Multiplying both sides by `M` gives the sharp operator-norm bound
   `‖C R(μ, A)‖ ≤ M ‖C‖_A / (μ - ω)` for `μ > ω`.
   However, in lines 397–399 of the proof of Theorem 3.4, the authors inverted `M` in the wrong
   direction, writing `‖(C_1 - C_2) R(μ, A)‖ ≤ M⁻¹ ‖C_1 - C_2‖_A / (μ - ω)` (and also introduced a
   typographical slip `ω + M + ‖C_1‖_A` in place of `ω + M^2 ‖C_1‖_A` in line 411). Combined with
   the factor `M` from `‖R(μ, A + C_1)‖ ≤ M / (μ - (ω + M^2 ‖C_1‖_A))` in line 382, the false
   `M⁻¹` canceled `M` instead of multiplying it to `M^2`, dropping a factor of `M^2` in Eq. (3.8):
   - Even on `ℂ` with `T_A(t) = I` (`ω = 0`, `M = 2`), `C_1 = I`, `C_2 = 0`, one has
     `‖C_1 - C_2‖_A = (1 / 2) sup_{μ > 0} μ · μ⁻¹ = 1 / 2`, whereas
     `d_Y(A + C_1, A + C_2) = lim_{λ → +∞} λ^2 |(λ - 1)⁻¹ - λ⁻¹| = 1 > 1 / 2`.
   - Crucially, the unprefactored inequality `d_Y(A + C_1, A + C_2) ≤ ‖C_1 - C_2‖_A` fails even
     when `M > 1` is the **sharp optimal** uniform growth constant of `(T_A(t))_{t ≥ 0}` (not merely
     a loose upper bound): on `ℂ × ℂ` (`sup` norm) with `tightTwoSemigroup`
     `T_A(t)(x, y) = (x + (1 - e^{-t}) y, e^{-t} y)` (optimal `M = 2` at `ω = 0`), `A(x, y) = (y, -y)`,
     `C_1(x, y) = (0, y)`, and `C_2 = 0`, for every `μ > 0`:
     `R(μ, A)(u, v) = (μ⁻¹ u + (μ(μ + 1))⁻¹ v, (μ + 1)⁻¹ v)`,
     `C_1 R(μ, A)(u, v) = (0, (μ + 1)⁻¹ v)`, so `‖C_1 R(μ, A)‖ = (μ + 1)⁻¹` and
     `‖C_1 - C_2‖_A = (1 / 2) sup_{μ > 0} μ / (μ + 1) = 1 / 2`.
     Meanwhile `(A + C_1)(x, y) = (y, 0)` has `R(μ, A + C_1)(u, v) = (μ⁻¹ u + μ⁻² v, μ⁻¹ v)`, so
     `(R(μ, A + C_1) - R(μ, A))(u, v) = ((μ^2(μ + 1))⁻¹ v, (μ(μ + 1))⁻¹ v)` has operator norm
     `(μ(μ + 1))⁻¹`, giving `d_Y(A + C_1, A + C_2) = lim_{μ → +∞} μ^2 / (μ(μ + 1)) = 1 > 1 / 2`
     (attaining `M ‖C_1 - C_2‖_A = 1` for bounded `A` where `lim_{μ → +∞} μ ‖R(μ, A)‖ = 1`; for
     general unbounded generators where `limsup_{μ → +∞} μ ‖R(μ, A)‖ = M`, combining the `M` in
     `‖R(μ, A + C_1)‖` with `M ‖C_1 - C_2‖_A` yields the universal factor `M^2`).
3. **Compiling Lean counterexamples**:
   * `Papers.arxiv_2405_06812.erratum2_yosidaDistance_counterexample_tightTwo`
     (`Papers/arxiv-2405.06812/DichotomyPersistence.lean`): proves on `ℂ × ℂ` at the optimal
     constant `M = 2` for `tightTwoSemigroup` that `‖C₁ - C₂‖ = 1 / 2`,
     `LinearPMap.yosidaDistance (perturbedGenerator hS hb C₁) (perturbedGenerator hS hb C₂) = 1`,
     and `¬ LinearPMap.yosidaDistance ... ≤ ((‖C₁ - C₂‖ : ℝ) : EReal)`.
   * `Papers.arxiv_2405_06812.erratum2_yosidaDistance_counterexample_complex`
     (`Papers/arxiv-2405.06812/DichotomyPersistence.lean`): minimal 1D counterexample on `ℂ` with
     `M = 2`, `‖C₁ - C₂‖ = 1 / 2`, and `d_Y(A + C₁, A + C₂) = 1`.
4. **Sharp amended theorem and valid special/downstream cases**:
   * Sharp general theorem: `Papers.arxiv_2405_06812.yosidaDistance_perturbedGenerator_le`
     (`Papers/arxiv-2405.06812/DichotomyPersistence.lean`) proves
     `LinearPMap.yosidaDistance (perturbedGenerator hS hb C₁) (perturbedGenerator hS hb C₂) ≤ ((M ^ 2 * ‖C₁ - C₂‖ : ℝ) : EReal)`.
   * Valid `M = 1` specialization: `Papers.arxiv_2405_06812.yosidaDistance_perturbedGenerator_le_of_one`
     recovers the exact unprefactored inequality `≤ ((‖C₁ - C₂‖ : ℝ) : EReal)` whenever `M = 1`.
   * Corollary 3.7 (lines 456–460): openness of exponential dichotomy and uniform exponential
     stability in `𝒢ℒ_A(𝕏)` holds **unconditionally with zero added hypotheses**
     (`Papers.arxiv_2405_06812.exists_delta_hasExponentialDichotomy_perturbedSemigroup`,
     `Papers.arxiv_2405_06812.exists_delta_isUniformlyExponentiallyStable_perturbedSemigroup`).

---

### Note 3: Sign-Sensitive `e^{4 \omega_0 t}` Factor in Proof Estimate `(3.15)`

1. **Exact source location**:
   `main.tex`, Section 3, proof of Corollary 3.7, Eq. (3.15) (lines 464–472):
   ```tex
   \left \| T_{A+C_1}(t)-T_{A+C_2}(t)\right \|
   & \le tM^2 e^{4\omega_0 t}d_Y(A+C_1,A+C_2) \notag\\
   & \le tM^2 e^{4\omega_0 t}\| C_1-C_2\|_A ,\label{be}
   ```
   where `\omega_0 := \omega + M^2 (\|C_1\| + \epsilon_0)` with `\epsilon_0 > 0` and
   `\|C_1 - C_2\| < \epsilon_0`.
2. **Mathematical explanation of the counterexample**:
   No nonnegativity assumption `0 ≤ \omega_0` is imposed in Corollary 3.7; indeed, the very next
   sentence (line 473) applies Eq. (3.15) when `(T_{A + C_1}(t))_{t ≥ 0}` is exponentially stable,
   where `\omega < 0` and `\omega_0 < 0` naturally occur. When `\omega_0 < 0` and `t > 0`,
   `4 \omega_0 t < \omega_0 t`, so `e^{4 \omega_0 t}` decays four times faster than the true
   Duhamel–Yosida rate `e^{\omega_0 t}`! Specifically, on `ℂ` with `T_A(t) = e^{-10 t} I` (`M = 1`,
   `\omega = -10`), `C_1 = 0`, `C_2 = (1 / 2) I`, `\epsilon_0 = 1`, one has
   `\|C_1 - C_2\|_A = 1 / 2 < \epsilon_0`, `d_Y(A + C_1, A + C_2) = 1 / 2`, and `\omega_0 = -9 < 0`,
   yet at `t = 1`:
   `‖T_{A + C_1}(1) - T_{A + C_2}(1)‖ = e^{-19/2} - e^{-10} = e^{-10}(e^{1/2} - 1) ≥ (1 / 2) e^{-10} > (1 / 2) e^{-36} = 1 · 1^2 · e^{4(-9)·1} · (1 / 2)`.
3. **Compiling Lean counterexample**:
   * `Papers.arxiv_2405_06812.erratum3_semigroup_sub_exp_four_counterexample`
     (`Papers/arxiv-2405.06812/DichotomyPersistence.lean`): proves on `ℂ` for
     `S = (StronglyContinuousSemigroup.id ℂ).expShift 10` (`M = 1`, `ω = -10`), `C₁ = 0`,
     `C₂ = ofCLM hS hb ((1 / 2 : ℂ) • 1)`, `ε₀ = 1`, `ω₀ = -9`, and `t = 1` that `‖C₁ - C₂‖ < ε₀`,
     yet both `(1 : ℝ) * 1 ^ 4 * Real.exp (4 * ω₀ * 1) * ‖C₁ - C₂‖` and
     `(1 : ℝ) * 1 ^ 2 * Real.exp (4 * ω₀ * 1) * ‖C₁ - C₂‖` strictly underestimate
     `‖perturbedSemigroup hS hb C₁ 1 - perturbedSemigroup hS hb C₂ 1‖`.
4. **Sharp amended theorem and valid `0 ≤ ω₀` case**:
   * Sharp general theorems (`∀ ω ∈ ℝ`): `Papers.arxiv_2405_06812.norm_perturbedSemigroup_sub_le` and
     `Papers.arxiv_2405_06812.norm_perturbedSemigroup_sub_le_of_norm_sub_le`
     (`Papers/arxiv-2405.06812/DichotomyPersistence.lean`) prove
     `‖perturbedSemigroup hS hb C₁ t - perturbedSemigroup hS hb C₂ t‖ ≤ t * M ^ 4 * Real.exp ((ω + M ^ 2 * (‖C₁‖ + ε₀)) * t) * ‖C₁ - C₂‖`,
     which is strictly sharper than `e^{4 \omega_0 t}` when `\omega_0 > 0` and valid for all signs
     of `\omega_0`.
   * Nonnegative-exponent specialization:
     `Papers.arxiv_2405_06812.norm_perturbedSemigroup_sub_le_exp_four_of_nonneg` recovers the
     `e^{4 \omega_0 t}` bound (with the repaired `M ^ 4` prefactor) whenever `0 ≤ \omega_0`.

## Source & Attribution

- **Title**: *A generation theorem for the perturbation of strongly continuous semigroups by unbounded operators*
- **Author(s)**: Xuan-Quang Bui, Nguyen Duc Huy, Vu Trong Luong, Nguyen Van Minh
- **Copyright**: Copyright © 2024 Xuan-Quang Bui, Nguyen Duc Huy, Vu Trong Luong, Nguyen Van Minh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.06812 (`arXiv:2405.06812v2`); DOI: https://doi.org/10.1016/j.jde.2024.12.042; Journal of Differential Equations Volume 422, 25 March 2025, Pages 489-499
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Layer Reuse

### Layer 2 (`TauCeti`) Foundations Used
* `TauCeti.Semigroups.StronglyContinuousSemigroup`, `ContractionSemigroup`, `HasGrowthBound`,
  `fellerNorm`, `IsComplexLinear`, `complexGenerator`, `complexLinearOperator`, `expShift`,
  `hilleYosida_generation_iff`, `exists_generator_eq_vadd`
* `LinearPMap`, `LinearPMap.IsClosed`, `LinearPMap.IsResolventAt`, `LinearPMap.resolventSet`,
  `LinearPMap.resolvent`

### Layer 3 (`PaperLib.Analysis.Semigroups`) Infrastructure Extracted
* `PaperLib/Analysis/Semigroups/ResolventPerturbation.lean`:
  * Resolvent-composed partial linear maps `LinearPMap.compResolventMap` / `LinearPMap.compResolvent`
    and Neumann-series resolvent perturbation identities (`mem_resolventSet_add_of_norm_compResolvent_lt_one`,
    `resolvent_add_sub_resolvent`, `resolvent_add_sub_resolvent_add`, `norm_resolvent_add_le`)
  * Real and complex unbounded resolvent-bounded perturbation generation theorems
    (`existsUnique_generator_eq_add_of_norm_compResolvent_le`,
    `existsUnique_complexGenerator_eq_add_of_norm_compResolvent_le`)
  * `EReal`-valued Yosida distance `LinearPMap.yosidaDistance` (`PseudoEMetric` laws, scalar
    restriction invariance `yosidaDistance_restrictScalars`) and sharp Duhamel–Yosida semigroup
    comparison (`norm_sub_le_of_yosidaDistance_generator_le`,
    `norm_sub_le_of_yosidaDistance_complexGenerator_le`)
* `PaperLib/Analysis/Semigroups/ExponentialDichotomy.lean`:
  * `StronglyContinuousSemigroup.HasExponentialDichotomy` (commuting bounded projection `P`,
    exponential decay on `range P`, invertible restriction with exponential backward decay on
    `ker P`)
  * Spectral characterizations (`isUniformlyExponentiallyStable_iff_spectralRadius_lt_one`,
    `hasExponentialDichotomy_iff_disjoint_spectrum_unitCircle`) via holomorphic Riesz functional
    calculus
  * Quantitative openness of hyperbolicity (`exists_delta_hasExponentialDichotomy`) and uniform
    exponential stability (`exists_time_delta_isUniformlyExponentiallyStable`), plus `saddleSemigroup`

### Layer 4 (`Papers/arxiv-2405.06812/`) Modules
* `Papers/arxiv-2405.06812/Generation.lean` (Sections 1 & 2): complex Hille–Yosida characterizations,
  Lemma 2.1, Lemma 2.2, Remark 2.3 and Note 1 counterexamples, Theorem 2.4, and bounded perturbation
  corollaries.
* `Papers/arxiv-2405.06812/PerturbationSpace.lean` (Section 3, first half): canonical `ℂ`-submodule
  carrier `resolventBoundedSubmodule hS hb` for `𝒢ℒ_A(𝕏)`, `NormedAddCommGroup` and `NormedSpace ℂ`
  instances under `‖C‖_A`, contractive injective embedding `ofCLM hS hb : (X →L[ℂ] X) →L[ℂ] 𝒢ℒ_A(𝕏)`,
  and `ℓ²(ℕ; ℂ)` non-membership witness.
* `Papers/arxiv-2405.06812/DichotomyPersistence.lean` (Section 3, second half): `perturbedGenerator`
  and `perturbedSemigroup`, sharp repaired Yosida-distance theorem (`≤ M ^ 2 * ‖C₁ - C₂‖` and `M = 1`
  specialization), Note 2 & Note 3 counterexamples, spectral characterizations, quantitative
  `M ^ 4` semigroup comparison, and openness of exponential dichotomy and uniform exponential
  stability in `𝒢ℒ_A(𝕏)`.

---

## Source-to-Lean Correspondence

| Source Item (`main.tex`) | Lean Declaration(s) | Status |
|:--- |:--- |:--- |
| Section 1, Theorem 1.1 & `M = 1` note (lines 90–105) | `complex_hilleYosida_iff`, `complex_hilleYosida_norm_iff`, `complex_hilleYosida_one_iff`, `complex_hilleYosida_generation` | Faithful (`iff`, all complex Banach spaces) |
| Section 2, Lemma 2.1 (lines 110–127) | `existsUnique_complexGenerator_eq_add_hasGrowthBound_one`, `existsUnique_complexGenerator_eq_add_of_norm_le_exp` | Generalizes `K > 0` to `0 ≤ K` + uniqueness |
| Section 2, Lemma 2.2 (lines 180–198) | `existsUnique_complexGenerator_eq_add_of_hasGrowthBound_zero`, `existsUnique_complexGenerator_eq_add_of_norm_le_const` | Generalizes `K > 0` to `0 ≤ K` + uniqueness |
| Section 2, Remark 2.3 (lines 231–255) | `fellerNorm_clm_le`, `existsUnique_complexGenerator_eq_add_bounded_zero`, `erratum1_fellerNorm_counterexample_tightTwo`, `erratum1_fellerNorm_counterexample_complex` | Note 1 on line 246 refuted & repaired; final bound `(2.17)` faithful |
| Section 2, Theorem 2.4 (lines 259–276) | `existsUnique_complexGenerator_eq_add_paper`, `existsUnique_complexGenerator_eq_add_of_norm_le_mul_exp` | Generalizes `K > 0` to `0 ≤ K` + uniqueness |
| Section 2, Remark 2.5 (lines 295–302) | `existsUnique_complexGenerator_eq_add_bounded` | Faithful + uniqueness |
| Section 3, Definition 3.1 & Eq. (3.2) (lines 309–319) | `domainLinearMapEquivPMap`, `IsResolventBoundedPerturbation`, `resolventBoundedSubmodule`, `instNormResolventBoundedSubmodule`, `resolventBoundedSubmodule_norm_eq_inv_mul_iSup` | Faithful |
| Section 3, Lemma 3.2 (lines 320–331) | `resolventBoundedSubmodule_core`, `instNormedAddCommGroupResolventBoundedSubmodule`, `instNormedSpaceResolventBoundedSubmodule` | Faithful (canonical typeclasses) |
| Section 3, Remark 3.3 (lines 332–348) | `ofCLM`, `norm_ofCLM_le_one`, `norm_ofCLM_apply_le`, `injective_ofCLM`, `ofCLM_one_ne_zero`, `not_isResolventBoundedPerturbation_lpComplexNatSemigroup` | Faithful + injectivity & witnesses |
| Section 3, Yosida distance (3.6) (lines 352–356) | `LinearPMap.yosidaDistance` | Faithful (`EReal` `limsup`) |
| Section 3, Theorem 3.4 & Eq. (3.8) (lines 359–364) | `yosidaDistance_perturbedGenerator_le`, `yosidaDistance_perturbedGenerator_le_of_one`, `erratum2_yosidaDistance_counterexample_tightTwo`, `erratum2_yosidaDistance_counterexample_complex` | Note 2 refuted & repaired (`M ^ 2` factor; `M = 1` exact) |
| Section 3, Definition 3.5 (lines 419–441) | `StronglyContinuousSemigroup.HasExponentialDichotomy`, `isUniformlyExponentiallyStable_iff_hasExponentialDichotomy_one` | Faithful |
| Section 3, Lemma 3.6 (lines 442–452) | `hasExponentialDichotomy_iff_spectrum_inter_unitCircle_eq_empty`, `StronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff_spectralRadius_lt_one` | Faithful |
| Section 3, Corollary 3.7 & Eq. (3.15) (lines 456–489) | `exists_delta_hasExponentialDichotomy_perturbedSemigroup`, `exists_delta_isUniformlyExponentiallyStable_perturbedSemigroup`, `norm_perturbedSemigroup_sub_le`, `norm_perturbedSemigroup_sub_le_of_norm_sub_le`, `norm_perturbedSemigroup_sub_le_exp_four_of_nonneg`, `erratum3_semigroup_sub_exp_four_counterexample` | Corollary 3.7 faithful; Note 3 in Eq. (3.15) refuted & repaired |

---

## Verification Summary

* **Axioms**: `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` custom axioms, `0` megatheorems)
* **Formalization notes**: 3 documented in `## Formalization Notes` with 5 compiling counterexamples
