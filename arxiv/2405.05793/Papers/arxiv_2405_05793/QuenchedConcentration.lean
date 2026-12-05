module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto M. Campos, "First order of the
   renewal covering of the natural numbers", arXiv:2405.05793 (v1),
   https://arxiv.org/abs/2405.05793. Original paper copyright (c) 2024 Alberto M. Campos,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md. -/

public import Papers.arxiv_2405_05793.ShiftedGeometric
public import Papers.arxiv_2405_05793.SlowlyVaryingSequences

import PaperLib.Probability.Concentration.BoundedDifferences
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Moments.Variance

/-!
# Deterministic Quenched Geometric Truncation, Chebyshev, and McDiarmid Concentration

This module formalizes the deterministic quenched concentration results of
`\label{sec:Concentration}` in `arXiv:2405.05793v1` for sums of independent shifted geometric
random variables `S_n(γ) = ∑_{k=1}^n Geo(γ_k)` along a fixed sequence `γ : ℕ → unitInterval`:

1. **Truncated shifted geometric helpers** (`truncGap`, tail probabilities, and exact mean deficit):
   for `0 ≤ B` and `p ≠ 0`, `(shiftedGeometricMeasure p).real {k : ℕ | B < k} = (1 - p) ^ ⌊B⌋₊ ≤
   exp(1) * exp(-p * B)` and `1 / p - ∫ k, truncGap B k ∂shiftedGeometricMeasure p =
   (1 - p) ^ ⌊B⌋₊ * (1 / p + ⌊B⌋₊)`, specializing at `B_k = β / γ_k * log k` to the summable tail
   bound `exp(1) * k ^ (-β)` and mean-deficit bound
   `exp(1) * k ^ (-β) * (1 / γ_k + β * log k / γ_k)`.
2. **Quenched Chebyshev bound**: for any slowly varying sequence `γ` with `γ_k ≠ 0` (`k ≥ 1`) and
   `α > 1`, `ν.real {ω | √(n^α) ≤ |S_n(ω) - ∑_{k=1}^n 1/γ_k|} → 0`.
3. **Quenched McDiarmid concentration**: for any antitone slowly varying sequence `γ`, `α > 1`, and
   `ε > 0`, there exists `n₀ : ℕ` such that
   `1 - ε ≤ ν.real {ω | ∀ n > n₀, |S_n(ω) - ∑_{k=1}^n 1/γ_k| ≤ √(n^α)}`, proved by combining the
   union bound on the truncation event with `HasBoundedDifferences` / McDiarmid concentration.

## Main declarations

* `truncGap`, `truncGap_def`, `truncGap_apply`, `truncGap_nonneg`, `truncGap_le_natCast`,
  `truncGap_le_self`, `abs_truncGap_sub_le`, `measurable_truncGap`, `integrable_truncGap`
* `shiftedGeometricMeasure_real_Ioi_cast`, `one_sub_pow_floor_le_exp`,
  `shiftedGeometricMeasure_real_Ioi_cast_le`
* `integral_truncGap_sub_eq`, `abs_integral_truncGap_sub_le`, `exp_neg_mul_div_log_eq_rpow`,
  `shiftedGeometricMeasure_real_Ioi_log_le`, `integral_truncGap_log_sub_le`
* `memLp_cast_shiftedGeometricMeasure`, `quenched_chebyshev_tendsto_zero`
* `quenched_mcdiarmid_concentration`, `quenched_mcdiarmid_concentration_compl`,
  `quenched_mcdiarmid_concentration_literal`

## Source correspondence

* `arXiv:2405.05793v1`, `\label{sec:Concentration}` (`main.tex`, lines 462–476):
  `memLp_cast_shiftedGeometricMeasure` and
  `quenched_chebyshev_tendsto_zero`.
* `arXiv:2405.05793v1`, `\label{sec:Concentration}` (`main.tex`, lines 506–558, unlabelled
  Proposition and `\label{eq:Gkneqgeosomavel}`): `truncGap`,
  `shiftedGeometricMeasure_real_Ioi_cast`, `shiftedGeometricMeasure_real_Ioi_cast_le`,
  `integral_truncGap_sub_eq`, `abs_integral_truncGap_sub_le`,
  `shiftedGeometricMeasure_real_Ioi_log_le`, `integral_truncGap_log_sub_le`,
  `quenched_mcdiarmid_concentration`, `quenched_mcdiarmid_concentration_compl`, and
  `quenched_mcdiarmid_concentration_literal`.

## Formalization Notes

* Line 464 of `main.tex` contains the index typo `S_n(\gamma) = \sum_{k=1}^n \mathrm{Geo}(\gamma_n)`
  (writing `\gamma_n` in place of `\gamma_k`), whereas line 507 writes
  `\sum_{k=1}^n \mathrm{Geo}(\gamma_k)`; we formalize the intended independent sum with step
  parameters `\gamma_k`.
* Lines 513–541 of `main.tex` omit the integer floor `\lfloor \beta \gamma_k^{-1} \ln k \rfloor`
  in the geometric tail probability and truncated expectation, write `(1 - \beta) 2^{\beta - 1}`
  (which is negative for `\beta > 1`) instead of `(\beta - 1) 2^{\beta - 1}` at lines 514 and 523,
  use cutoff `0` at `k = 1` (`\ln 1 = 0`, where the truncation failure probability is `1`), and
  write `\le \mathbb{E}[\mathrm{Geo}(\gamma_k)] - \frac{1}{2 k^\beta}(\dots)` at line 537.
  Accounting for the floor via `(1 - p)^{\lfloor B \rfloor} \le \exp(1) \exp(-p B)` yields the
  summable bound `\exp(1) k^{-\beta}` for `k \ge 2`, and choosing a separate finite cutoff at
  `k = 1` completes the union bound.
* Line 509 states the unlabelled Proposition as
  `\mathbb{P}(|S_n(\gamma) - \sum_{k=1}^n \gamma_k^{-1}| > \sqrt{n^\alpha}, \forall n > n_0)
  \le \varepsilon` (and lines 551, 556, 557 repeat this misplaced quantifier and introduce a
  `\sqrt{n^\alpha}/2` mismatch) instead of the intended high-probability event
  `\mathbb{P}(\forall n > n_0, |S_n(\gamma) - \sum_{k=1}^n \gamma_k^{-1}| \le \sqrt{n^\alpha})
  \ge 1 - \varepsilon` (complement
  `\mathbb{P}(\exists n > n_0, |S_n(\gamma) - \sum_{k=1}^n \gamma_k^{-1}| > \sqrt{n^\alpha})
  \le \varepsilon`). We prove the strong high-probability bound `quenched_mcdiarmid_concentration`
  (`\ge 1 - \varepsilon`), from which both `quenched_mcdiarmid_concentration_compl`
  (`\le \varepsilon`) and the strictly weaker literal inequality
  `quenched_mcdiarmid_concentration_literal` (`\le \varepsilon`) follow immediately.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2405_05793

/-! ### 1. Truncated Shifted Geometric Helpers -/

section TruncatedGeometric

/-- Truncated outcome `k ↦ if (k : ℝ) ≤ B then (k : ℝ) else 0` of a natural-number random
variable at upper threshold `B : ℝ`. -/
noncomputable def truncGap (B : ℝ) (k : ℕ) : ℝ :=
  if (k : ℝ) ≤ B then (k : ℝ) else 0

/-- Definitional unfolding of `truncGap B`. -/
theorem truncGap_def (B : ℝ) :
    truncGap B = fun k : ℕ ↦ if (k : ℝ) ≤ B then (k : ℝ) else 0 := by
  rfl

/-- Pointwise evaluation of `truncGap B k`. -/
@[simp, grind =]
theorem truncGap_apply (B : ℝ) (k : ℕ) :
    truncGap B k = if (k : ℝ) ≤ B then (k : ℝ) else 0 := by
  rfl

/-- `truncGap B k` is always nonnegative. -/
theorem truncGap_nonneg (B : ℝ) (k : ℕ) : 0 ≤ truncGap B k := by
  rw [truncGap_apply]
  split_ifs
  · exact Nat.cast_nonneg k
  · exact le_rfl

/-- `truncGap B k` is always bounded above by `(k : ℝ)`. -/
theorem truncGap_le_natCast (B : ℝ) (k : ℕ) : truncGap B k ≤ (k : ℝ) := by
  rw [truncGap_apply]
  split_ifs
  · exact le_rfl
  · exact Nat.cast_nonneg k

/-- For `0 ≤ B`, `truncGap B k` is bounded above by `B`. -/
theorem truncGap_le_self {B : ℝ} (hB : 0 ≤ B) (k : ℕ) : truncGap B k ≤ B := by
  rw [truncGap_apply]
  split_ifs with hk
  · exact hk
  · exact hB

/-- For `0 ≤ B`, the pairwise oscillation of `truncGap B` on `ℕ` is at most `B`. -/
theorem abs_truncGap_sub_le {B : ℝ} (hB : 0 ≤ B) (k k' : ℕ) :
    |truncGap B k - truncGap B k'| ≤ B := by
  rw [abs_sub_le_iff]
  constructor
  · linarith [truncGap_le_self hB k, truncGap_nonneg B k']
  · linarith [truncGap_le_self hB k', truncGap_nonneg B k]

/-- `truncGap B` is Borel measurable on `ℕ`. -/
theorem measurable_truncGap (B : ℝ) : Measurable (truncGap B) :=
  Measurable.of_discrete

/-- `truncGap B` is integrable under `shiftedGeometricMeasure p` for every `p : unitInterval` and
`B : ℝ`. -/
theorem integrable_truncGap (p : unitInterval) (B : ℝ) :
    Integrable (truncGap B) (shiftedGeometricMeasure p) := by
  refine (integrable_const (max B 0)).mono' (measurable_truncGap B).aestronglyMeasurable
    (ae_of_all _ fun k ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (truncGap_nonneg B k), truncGap_apply]
  split_ifs with hk
  · exact hk.trans (le_max_left B 0)
  · exact le_max_right B 0

/-- Exact geometric tail probability with integer floor: for `p ≠ 0` and `0 ≤ B`,
`(shiftedGeometricMeasure p).real {k : ℕ | B < (k : ℝ)} = (1 - (p : ℝ)) ^ ⌊B⌋₊`. -/
theorem shiftedGeometricMeasure_real_Ioi_cast {p : unitInterval} (hp : p ≠ 0)
    {B : ℝ} (hB : 0 ≤ B) :
    (shiftedGeometricMeasure p).real {k : ℕ | B < (k : ℝ)} = (1 - (p : ℝ)) ^ ⌊B⌋₊ := by
  have hset : {k : ℕ | B < (k : ℝ)} = {k : ℕ | ⌊B⌋₊ + 1 ≤ k} := by
    ext k
    simp only [mem_ofPred_eq]
    rw [← Nat.floor_lt hB]
    omega
  rw [hset, shiftedGeometricMeasure_real_Ici hp ⌊B⌋₊]

/-- Floor-to-exponential bound: for any `p : unitInterval` and `B : ℝ`,
`(1 - (p : ℝ)) ^ ⌊B⌋₊ ≤ Real.exp 1 * Real.exp (-(p : ℝ) * B)`. -/
theorem one_sub_pow_floor_le_exp (p : unitInterval) (B : ℝ) :
    (1 - (p : ℝ)) ^ ⌊B⌋₊ ≤ Real.exp 1 * Real.exp (-(p : ℝ) * B) := by
  have h1p : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have h1p_exp : 1 - (p : ℝ) ≤ Real.exp (-(p : ℝ)) := by
    linarith [Real.add_one_le_exp (-(p : ℝ))]
  have hpow : (1 - (p : ℝ)) ^ ⌊B⌋₊ ≤ Real.exp (-(p : ℝ) * (⌊B⌋₊ : ℝ)) := by
    calc (1 - (p : ℝ)) ^ ⌊B⌋₊
        ≤ (Real.exp (-(p : ℝ))) ^ ⌊B⌋₊ := pow_le_pow_left₀ h1p h1p_exp ⌊B⌋₊
      _ = Real.exp ((⌊B⌋₊ : ℝ) * -(p : ℝ)) := (Real.exp_nat_mul (-(p : ℝ)) ⌊B⌋₊).symm
      _ = Real.exp (-(p : ℝ) * (⌊B⌋₊ : ℝ)) := by ring_nf
  have hexp_arg : -(p : ℝ) * (⌊B⌋₊ : ℝ) ≤ 1 + -(p : ℝ) * B := by
    have hfloor : B < (⌊B⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one B
    have hp0 : 0 ≤ (p : ℝ) := p.2.1
    have hp1 : (p : ℝ) ≤ 1 := p.2.2
    nlinarith
  calc (1 - (p : ℝ)) ^ ⌊B⌋₊
      ≤ Real.exp (-(p : ℝ) * (⌊B⌋₊ : ℝ)) := hpow
    _ ≤ Real.exp (1 + -(p : ℝ) * B) := Real.exp_le_exp.mpr hexp_arg
    _ = Real.exp 1 * Real.exp (-(p : ℝ) * B) := Real.exp_add 1 (-(p : ℝ) * B)

/-- Exponential upper bound for the truncation failure probability: for `p ≠ 0` and `0 ≤ B`,
`(shiftedGeometricMeasure p).real {k : ℕ | B < (k : ℝ)} ≤
  Real.exp 1 * Real.exp (-(p : ℝ) * B)`. -/
theorem shiftedGeometricMeasure_real_Ioi_cast_le {p : unitInterval} (hp : p ≠ 0)
    {B : ℝ} (hB : 0 ≤ B) :
    (shiftedGeometricMeasure p).real {k : ℕ | B < (k : ℝ)} ≤
      Real.exp 1 * Real.exp (-(p : ℝ) * B) := by
  rw [shiftedGeometricMeasure_real_Ioi_cast hp hB]
  exact one_sub_pow_floor_le_exp p B

private lemma integral_cast_shiftedGeometric {p : unitInterval} (hp : p ≠ 0) :
    ∫ k : ℕ, (k : ℝ) ∂shiftedGeometricMeasure p = 1 / (p : ℝ) := by
  have h := integral_id_map_cast_shiftedGeometricMeasure hp
  rwa [integral_map (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable
    (by fun_prop)] at h

/-- Exact expectation deficit of the truncated shifted geometric law: for `p ≠ 0` and `0 ≤ B`,
`1 / (p : ℝ) - ∫ k : ℕ, truncGap B k ∂shiftedGeometricMeasure p =
  (1 - (p : ℝ)) ^ ⌊B⌋₊ * (1 / (p : ℝ) + ⌊B⌋₊)`. -/
theorem integral_truncGap_sub_eq {p : unitInterval} (hp : p ≠ 0) {B : ℝ} (hB : 0 ≤ B) :
    1 / (p : ℝ) - ∫ k : ℕ, truncGap B k ∂shiftedGeometricMeasure p =
      (1 - (p : ℝ)) ^ ⌊B⌋₊ * (1 / (p : ℝ) + (⌊B⌋₊ : ℝ)) := by
  let tailGap : ℕ → ℝ := fun k ↦ if B < (k : ℝ) then (k : ℝ) else 0
  have hsplit : ∀ k : ℕ, tailGap k = (k : ℝ) - truncGap B k := fun k ↦ by
    simp only [tailGap, truncGap_apply]
    split_ifs with h1 h2 <;> linarith
  have hint_tail : Integrable tailGap (shiftedGeometricMeasure p) := by
    have hfun : tailGap = fun k : ℕ ↦ (k : ℝ) - truncGap B k := funext hsplit
    rw [hfun]
    exact (integrable_cast_shiftedGeometricMeasure p).sub (integrable_truncGap p B)
  have hdiff : 1 / (p : ℝ) - ∫ k : ℕ, truncGap B k ∂shiftedGeometricMeasure p =
      ∫ k : ℕ, tailGap k ∂shiftedGeometricMeasure p := by
    rw [← integral_cast_shiftedGeometric hp,
      ← integral_sub (integrable_cast_shiftedGeometricMeasure p) (integrable_truncGap p B)]
    exact integral_congr_ae (ae_of_all _ fun k ↦ (hsplit k).symm)
  rw [hdiff, integral_countable hint_tail]
  have hμ_cast : HasSum (fun k : ℕ ↦ (shiftedGeometricMeasure p).real {k} * (k : ℝ))
      (1 / (p : ℝ)) := by
    have hint' : Integrable (Nat.cast : ℕ → ℝ)
        (Measure.sum fun k : ℕ ↦ (shiftedGeometricMeasure p) {k} • Measure.dirac k) := by
      rw [Measure.sum_smul_dirac]
      exact integrable_cast_shiftedGeometricMeasure p
    simpa [Measure.sum_smul_dirac, measureReal_def, integral_cast_shiftedGeometric hp] using
      hasSum_integral_measure hint'
  have hμ_one : HasSum (fun k : ℕ ↦ (shiftedGeometricMeasure p).real {k}) 1 := by
    have hint' : Integrable (fun _ : ℕ ↦ (1 : ℝ))
        (Measure.sum fun k : ℕ ↦ (shiftedGeometricMeasure p) {k} • Measure.dirac k) := by
      rw [Measure.sum_smul_dirac]
      exact integrable_const 1
    simpa [Measure.sum_smul_dirac, measureReal_def] using hasSum_integral_measure hint'
  have hsum_tail :
      Summable (fun k : ℕ ↦ (shiftedGeometricMeasure p).real {k} * tailGap k) := by
    have hint' : Integrable tailGap
        (Measure.sum fun k : ℕ ↦ (shiftedGeometricMeasure p) {k} • Measure.dirac k) := by
      rwa [Measure.sum_smul_dirac]
    simpa [measureReal_def] using (hasSum_integral_measure hint').summable
  let N : ℕ := ⌊B⌋₊
  have hsplit_tsum :
      (∑' k : ℕ, (shiftedGeometricMeasure p).real {k} * tailGap k) =
        (∑ k ∈ Finset.range (N + 1), (shiftedGeometricMeasure p).real {k} * tailGap k) +
          ∑' m : ℕ,
            (shiftedGeometricMeasure p).real {m + (N + 1)} * tailGap (m + (N + 1)) := by
    simpa only [smul_eq_mul] using (hsum_tail.sum_add_tsum_nat_add (N + 1)).symm
  have hhead_zero :
      ∑ k ∈ Finset.range (N + 1), (shiftedGeometricMeasure p).real {k} * tailGap k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hk_real : (k : ℝ) ≤ B :=
      (by exact_mod_cast hk_le : (k : ℝ) ≤ (N : ℝ)).trans (Nat.floor_le hB)
    simp [tailGap, not_lt.mpr hk_real]
  have hcast_shift :
      ∑' m : ℕ, (shiftedGeometricMeasure p).real {m + 1} * ((m + 1 : ℕ) : ℝ) =
        1 / (p : ℝ) := by
    have h0 := hμ_cast.summable.tsum_eq_zero_add
    rw [hμ_cast.tsum_eq, Nat.cast_zero, mul_zero, zero_add] at h0
    exact h0.symm
  have hone_shift : ∑' m : ℕ, (shiftedGeometricMeasure p).real {m + 1} = 1 := by
    have h0 := hμ_one.summable.tsum_eq_zero_add
    rw [hμ_one.tsum_eq, measureReal_def, shiftedGeometricMeasure_singleton_zero,
      ENNReal.toReal_zero, zero_add] at h0
    exact h0.symm
  have hterm_eq : ∀ m : ℕ,
      (shiftedGeometricMeasure p).real {m + (N + 1)} * tailGap (m + (N + 1)) =
        (1 - (p : ℝ)) ^ N *
            ((shiftedGeometricMeasure p).real {m + 1} * ((m + 1 : ℕ) : ℝ)) +
          ((1 - (p : ℝ)) ^ N * (N : ℝ)) * (shiftedGeometricMeasure p).real {m + 1} := by
    intro m
    have hm_gt : B < ((m + (N + 1) : ℕ) : ℝ) := by
      rw [← Nat.floor_lt hB]
      omega
    have hm_tail : tailGap (m + (N + 1)) = ((m + 1 : ℕ) : ℝ) + (N : ℝ) := by
      simp only [tailGap, hm_gt, ↓reduceIte]
      push_cast
      ring
    rw [hm_tail, show m + (N + 1) = (m + N) + 1 by omega,
      shiftedGeometricMeasure_real_singleton hp (m + N),
      shiftedGeometricMeasure_real_singleton hp m, pow_add]
    ring
  have hs1 : Summable fun m : ℕ ↦
      (1 - (p : ℝ)) ^ N * ((shiftedGeometricMeasure p).real {m + 1} * ((m + 1 : ℕ) : ℝ)) :=
    ((summable_nat_add_iff 1).mpr hμ_cast.summable).mul_left _
  have hs2 : Summable fun m : ℕ ↦
      ((1 - (p : ℝ)) ^ N * (N : ℝ)) * (shiftedGeometricMeasure p).real {m + 1} :=
    ((summable_nat_add_iff 1).mpr hμ_one.summable).mul_left _
  simp only [smul_eq_mul] at hsplit_tsum ⊢
  rw [hsplit_tsum, hhead_zero, zero_add]
  simp_rw [hterm_eq]
  rw [hs1.tsum_add hs2, tsum_mul_left, tsum_mul_left, hcast_shift, hone_shift]
  ring

/-- Exponential bound on the absolute expectation deficit of `truncGap B`: for `p ≠ 0` and
`0 ≤ B`,
`|∫ k : ℕ, truncGap B k ∂shiftedGeometricMeasure p - 1 / (p : ℝ)| ≤
  Real.exp 1 * Real.exp (-(p : ℝ) * B) * (1 / (p : ℝ) + B)`. -/
theorem abs_integral_truncGap_sub_le {p : unitInterval} (hp : p ≠ 0) {B : ℝ} (hB : 0 ≤ B) :
    |∫ k : ℕ, truncGap B k ∂shiftedGeometricMeasure p - 1 / (p : ℝ)| ≤
      Real.exp 1 * Real.exp (-(p : ℝ) * B) * (1 / (p : ℝ) + B) := by
  have heq := integral_truncGap_sub_eq hp hB
  have h1p : 0 ≤ (1 - (p : ℝ)) ^ ⌊B⌋₊ := pow_nonneg (sub_nonneg.mpr p.2.2) _
  have hp_pos : 0 < (p : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)
  have hfac_nonneg : 0 ≤ 1 / (p : ℝ) + (⌊B⌋₊ : ℝ) := by positivity
  have hnonneg : 0 ≤ 1 / (p : ℝ) - ∫ k : ℕ, truncGap B k ∂shiftedGeometricMeasure p := by
    rw [heq]
    exact mul_nonneg h1p hfac_nonneg
  rw [abs_sub_comm, abs_of_nonneg hnonneg, heq]
  exact mul_le_mul (one_sub_pow_floor_le_exp p B)
    (add_le_add_right (Nat.floor_le hB) _) hfac_nonneg (by positivity)

/-- Exact identity `exp (-p * (β / p * log k)) = k ^ (-β)` for `p ≠ 0` and `k ≥ 1`. -/
theorem exp_neg_mul_div_log_eq_rpow {p : unitInterval} (hp : p ≠ 0) (β : ℝ) {k : ℕ}
    (hk : 1 ≤ k) :
    Real.exp (-(p : ℝ) * (β / (p : ℝ) * Real.log (k : ℝ))) = (k : ℝ) ^ (-β) := by
  have hp0 : (p : ℝ) ≠ 0 := (unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)).ne'
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  rw [Real.rpow_def_of_pos hk_pos (-β)]
  congr 1
  field_simp [hp0]

/-- Tail bound at the logarithmic cutoff `B_k = β / p * log k`: for `p ≠ 0`, `0 ≤ β`, and
`1 ≤ k`,
`(shiftedGeometricMeasure p).real {m : ℕ | β / p * log k < m} ≤ exp(1) * k ^ (-β)`. -/
theorem shiftedGeometricMeasure_real_Ioi_log_le {p : unitInterval} (hp : p ≠ 0) {β : ℝ}
    (hβ : 0 ≤ β) {k : ℕ} (hk : 1 ≤ k) :
    (shiftedGeometricMeasure p).real {m : ℕ | β / (p : ℝ) * Real.log (k : ℝ) < (m : ℝ)} ≤
      Real.exp 1 * (k : ℝ) ^ (-β) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hB : 0 ≤ β / (p : ℝ) * Real.log (k : ℝ) :=
    mul_nonneg (div_nonneg hβ p.2.1) (Real.log_nonneg hk1)
  refine (shiftedGeometricMeasure_real_Ioi_cast_le hp hB).trans_eq ?_
  rw [exp_neg_mul_div_log_eq_rpow hp β hk]

/-- Mean-deficit bound at the logarithmic cutoff `B_k = β / p * log k`: for `p ≠ 0`, `0 ≤ β`,
and `1 ≤ k`,
`1 / p - ∫ m : ℕ, truncGap (β / p * log k) m ∂shiftedGeometricMeasure p ≤
  exp(1) * k ^ (-β) * (1 / p + β * log k / p)`. -/
theorem integral_truncGap_log_sub_le {p : unitInterval} (hp : p ≠ 0) {β : ℝ} (hβ : 0 ≤ β)
    {k : ℕ} (hk : 1 ≤ k) :
    1 / (p : ℝ) -
        ∫ m : ℕ, truncGap (β / (p : ℝ) * Real.log (k : ℝ)) m ∂shiftedGeometricMeasure p ≤
      Real.exp 1 * (k : ℝ) ^ (-β) * (1 / (p : ℝ) + β * Real.log (k : ℝ) / (p : ℝ)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hB : 0 ≤ β / (p : ℝ) * Real.log (k : ℝ) :=
    mul_nonneg (div_nonneg hβ p.2.1) (Real.log_nonneg hk1)
  have h0 : 0 ≤ 1 / (p : ℝ) -
      ∫ m : ℕ, truncGap (β / (p : ℝ) * Real.log (k : ℝ)) m ∂shiftedGeometricMeasure p := by
    rw [integral_truncGap_sub_eq hp hB]
    have hp_pos : 0 < (p : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)
    exact mul_nonneg (pow_nonneg (sub_nonneg.mpr p.2.2) _) (by positivity)
  have hle := abs_integral_truncGap_sub_le hp hB
  rw [abs_sub_comm, abs_of_nonneg h0, exp_neg_mul_div_log_eq_rpow hp β hk] at hle
  refine hle.trans_eq ?_
  ring_nf

end TruncatedGeometric

/-! ### 2. Quenched Chebyshev Bound (`eq:boundpolyinthelimitgamma`) -/

section QuenchedChebyshev

private lemma integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ) ∧
      (∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    exact ⟨ha_int.add hs_int.1, (integral_add ha_int hs_int.1).trans (by rw [hs_int.2])⟩

/-- The cast `Nat.cast : ℕ → ℝ` belongs to `L²(shiftedGeometricMeasure p)` for every
`p : unitInterval`. -/
theorem memLp_cast_shiftedGeometricMeasure (p : unitInterval) :
    MemLp (Nat.cast : ℕ → ℝ) 2 (shiftedGeometricMeasure p) := by
  rw [memLp_two_iff_integrable_sq (Measurable.of_discrete.aestronglyMeasurable)]
  by_cases hp : p = 0
  · subst hp
    rw [shiftedGeometricMeasure_zero]
    exact integrable_dirac (by simp)
  · let q : ℝ := 1 - (p : ℝ)
    have hq0 : 0 ≤ q := sub_nonneg.mpr p.2.2
    have hq1 : q < 1 :=
      sub_lt_self 1 (unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp))
    have h1q_pos : 0 < 1 + q := by linarith
    have hratio : 1 < 2 / (1 + q) := (one_lt_div h1q_pos).mpr (by linarith)
    let t : ℝ := Real.log (2 / (1 + q))
    have ht_pos : 0 < t := Real.log_pos hratio
    have hqt : (1 - (p : ℝ)) * Real.exp t < 1 := by
      dsimp only [t]
      rw [Real.exp_log (zero_lt_one.trans hratio)]
      change q * (2 / (1 + q)) < 1
      rw [mul_div_assoc', div_lt_one h1q_pos]
      linarith
    have hint : Integrable (fun k : ℕ ↦ Real.exp (t * (k : ℝ))) (shiftedGeometricMeasure p) :=
      (integrable_exp_mul_cast_shiftedGeometricMeasure_iff hp t).mpr hqt
    refine (hint.const_mul ((2 / t) ^ 2)).mono'
      (Measurable.of_discrete.aestronglyMeasurable) (ae_of_all _ fun k ↦ ?_)
    have hlin : (t / 2) * (k : ℝ) ≤ Real.exp ((t / 2) * (k : ℝ)) := by
      linarith [Real.add_one_le_exp ((t / 2) * (k : ℝ))]
    have hsq : ((t / 2) * (k : ℝ)) ^ 2 ≤ (Real.exp ((t / 2) * (k : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (half_pos ht_pos).le (Nat.cast_nonneg k)) hlin 2
    have hexp_sq : (Real.exp ((t / 2) * (k : ℝ))) ^ 2 = Real.exp (t * (k : ℝ)) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h2t : (t / 2) * (2 / t) = 1 := by
      field_simp [ht_pos.ne']
    calc (k : ℝ) ^ 2
        = ((2 / t) * ((t / 2) * (k : ℝ))) ^ 2 := by
            congr 1
            rw [← mul_assoc, mul_comm (2 / t), h2t, one_mul]
      _ = (2 / t) ^ 2 * ((t / 2) * (k : ℝ)) ^ 2 := by ring
      _ ≤ (2 / t) ^ 2 * Real.exp (t * (k : ℝ)) := by
            exact mul_le_mul_of_nonneg_left (hsq.trans_eq hexp_sq) (sq_nonneg _)

/-- **Deterministic quenched Chebyshev concentration.** For any slowly varying parameter sequence
`γ : ℕ → unitInterval` with `γ k ≠ 0` for `k ≥ 1`, an independent sequence `(G_k)` with
`G_k ~ shiftedGeometricMeasure (γ k)`, and `α > 1`,
`Tendsto (fun n ↦ ν.real {ω | √(n^α) ≤ |∑_{k=1}^n G_k(ω) - ∑_{k=1}^n 1/γ_k|}) atTop (𝓝 0)`. -/
theorem quenched_chebyshev_tendsto_zero {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {γ : ℕ → unitInterval} (hγ_ne : ∀ k ≥ 1, γ k ≠ 0)
    (hγ_sv : IsSlowlyVaryingSeq (fun n ↦ (γ n : ℝ))) {G : ℕ → Ω → ℕ}
    (hindep : iIndepFun G ν) (hlaw : ∀ k, HasLaw (G k) (shiftedGeometricMeasure (γ k)) ν)
    {α : ℝ} (hα : 1 < α) :
    Tendsto (fun n : ℕ ↦
      ν.real {ω | Real.sqrt ((n : ℝ) ^ α) ≤
        |∑ k ∈ Finset.Icc 1 n, (G k ω : ℝ) - ∑ k ∈ Finset.Icc 1 n, 1 / (γ k : ℝ)|})
      atTop (𝓝 0) := by
  let X : ℕ → Ω → ℝ := fun k ω ↦ (G k ω : ℝ)
  have hindepX : iIndepFun X ν :=
    hindep.comp (fun _ ↦ (Nat.cast : ℕ → ℝ)) fun _ ↦ Measurable.of_discrete
  have hlawX : ∀ k,
      HasLaw (X k) ((shiftedGeometricMeasure (γ k)).map (Nat.cast : ℕ → ℝ)) ν := fun k ↦
    (hasLaw_map Measurable.of_discrete.aemeasurable).fun_comp (hlaw k)
  have hX_memLp : ∀ k, MemLp (X k) 2 ν := fun k ↦
    (hlaw k).memLp_fun_comp (memLp_cast_shiftedGeometricMeasure (γ k))
  have hX_int : ∀ k ≥ 1, ν[X k] = 1 / (γ k : ℝ) := fun k hk ↦ by
    rw [(hlawX k).integral_eq, integral_id_map_cast_shiftedGeometricMeasure (hγ_ne k hk)]
  have hX_var : ∀ k ≥ 1, Var[X k; ν] = (1 - (γ k : ℝ)) / (γ k : ℝ) ^ 2 := fun k hk ↦ by
    rw [(hlawX k).variance_eq, variance_id_map_cast_shiftedGeometricMeasure (hγ_ne k hk)]
  let u : ℕ → ℝ := fun k ↦ ((γ k : ℝ) ^ 2)⁻¹
  have hu_sv : IsSlowlyVaryingSeq u := hγ_sv.sq.inv
  have hlim_kara :
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, u k) / ((n : ℝ) * u n)) atTop (𝓝 1) :=
    tendsto_sum_Icc_div_mul_seqCeil_one hu_sv
  have hlim_poly : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(α - 1)) * u n) atTop (𝓝 0) :=
    tendsto_rpow_neg_mul_nat_zero hu_sv (sub_pos.mpr hα)
  have hprod : Tendsto (fun n : ℕ ↦
      ((∑ k ∈ Finset.Icc 1 n, u k) / ((n : ℝ) * u n)) *
        ((n : ℝ) ^ (-(α - 1)) * u n)) atTop (𝓝 0) := by
    simpa only [one_mul] using hlim_kara.mul hlim_poly
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprod
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn_rpow_pos : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos hn_pos α
  have hc_pos : 0 < Real.sqrt ((n : ℝ) ^ α) := Real.sqrt_pos.mpr hn_rpow_pos
  let S : Ω → ℝ := ∑ k ∈ Finset.Icc 1 n, X k
  have hS_memLp : MemLp S 2 ν := memLp_finsetSum' (Finset.Icc 1 n) fun k _ ↦ hX_memLp k
  have hS_eq : S = fun ω ↦ ∑ k ∈ Finset.Icc 1 n, X k ω := by
    ext ω
    simp [S]
  have hS_int : ν[S] = ∑ k ∈ Finset.Icc 1 n, 1 / (γ k : ℝ) := by
    rw [hS_eq, (integral_finset_sum_fun (Finset.Icc 1 n)
      fun k _ ↦ (hX_memLp k).integrable one_le_two).2]
    exact Finset.sum_congr rfl fun k hk ↦ hX_int k (Finset.mem_Icc.mp hk).1
  have hS_var : Var[S; ν] = ∑ k ∈ Finset.Icc 1 n, (1 - (γ k : ℝ)) / (γ k : ℝ) ^ 2 := by
    rw [IndepFun.variance_sum (fun k _ ↦ hX_memLp k)
      (fun i _ j _ hij ↦ hindepX.indepFun hij)]
    exact Finset.sum_congr rfl fun k hk ↦ hX_var k (Finset.mem_Icc.mp hk).1
  have hS_var_le : Var[S; ν] ≤ ∑ k ∈ Finset.Icc 1 n, u k := by
    rw [hS_var]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (sq_nonneg _)) (sub_le_self 1 (γ k).2.1)
  have hcheb : ν.real {ω | Real.sqrt ((n : ℝ) ^ α) ≤ |S ω - ν[S]|} ≤
      Var[S; ν] / (Real.sqrt ((n : ℝ) ^ α)) ^ 2 := by
    rw [measureReal_def]
    refine ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg S ν) (sq_nonneg _)) ?_
    exact meas_ge_le_variance_div_sq hS_memLp hc_pos
  have hset_eq : {ω | Real.sqrt ((n : ℝ) ^ α) ≤
      |∑ k ∈ Finset.Icc 1 n, (G k ω : ℝ) - ∑ k ∈ Finset.Icc 1 n, 1 / (γ k : ℝ)|} =
      {ω | Real.sqrt ((n : ℝ) ^ α) ≤ |S ω - ν[S]|} := by
    ext ω
    simp only [mem_ofPred_eq, hS_int]
    simp only [S, X, Finset.sum_apply]
  rw [hset_eq]
  refine hcheb.trans ?_
  rw [Real.sq_sqrt hn_rpow_pos.le]
  have hun_pos : 0 < u n := by
    have hγn_pos : 0 < (γ n : ℝ) :=
      unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr (hγ_ne n hn))
    exact inv_pos.mpr (sq_pos_of_pos hγn_pos)
  have hrpow_id : (n : ℝ) ^ (-(α - 1)) / (n : ℝ) = ((n : ℝ) ^ α)⁻¹ := by
    rw [Real.rpow_neg hn_pos.le, div_eq_mul_inv, ← mul_inv,
      show (n : ℝ) ^ (α - 1) * (n : ℝ) = (n : ℝ) ^ α by
        conv_rhs => rw [show α = (α - 1) + 1 by ring]
        rw [Real.rpow_add hn_pos, Real.rpow_one]]
  calc Var[S; ν] / (n : ℝ) ^ α
      ≤ (∑ k ∈ Finset.Icc 1 n, u k) / (n : ℝ) ^ α :=
        div_le_div_of_nonneg_right hS_var_le hn_rpow_pos.le
    _ = ((∑ k ∈ Finset.Icc 1 n, u k) / ((n : ℝ) * u n)) * ((n : ℝ) ^ (-(α - 1)) * u n) := by
        rw [div_eq_mul_inv, ← hrpow_id]
        field_simp [hn_pos.ne', hun_pos.ne']

end QuenchedChebyshev

/-! ### 3. Quenched McDiarmid Concentration (`main.tex:506–511`) -/

section QuenchedMcDiarmid

private lemma ne_zero_of_antitone_isSlowlyVaryingSeq {γ : ℕ → unitInterval}
    (hγ_anti : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → (γ j : ℝ) ≤ (γ i : ℝ))
    (hγ_sv : IsSlowlyVaryingSeq (fun n ↦ (γ n : ℝ))) :
    ∀ k ≥ 1, γ k ≠ 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hγ_sv.eventually_pos
  intro k hk
  have hpos : 0 < (γ k : ℝ) :=
    (hN (max k N) (le_max_right k N)).trans_le (hγ_anti hk (le_max_left k N))
  exact fun h0 ↦ hpos.ne' (by simp [h0])

private lemma ofReal_measureReal {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (s : Set α) : ENNReal.ofReal (μ.real s) = μ s := by
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ s)]

private lemma sum_fin_succ_eq_sum_Icc (g : ℕ → ℝ) (n : ℕ) :
    ∑ i : Fin n, g (i.1 + 1) = ∑ k ∈ Finset.Icc 1 n, g k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n)]
    simp only [Fin.val_castSucc, Fin.val_last, ih]

private lemma exists_cutoff_param_and_tail {p : unitInterval} (hp : p ≠ 0) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (M : ℕ) (β : ℝ), 1 ≤ M ∧ 2 ≤ β ∧
      (shiftedGeometricMeasure p).real {m : ℕ | (M : ℝ) < (m : ℝ)} < ε / 4 ∧
      Real.exp 1 * ∑' k : ℕ, (if 2 ≤ k then (k : ℝ) ^ (-β) else 0) < ε / 4 := by
  have h1p0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have h1p1 : 1 - (p : ℝ) < 1 :=
    sub_lt_self 1 (unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp))
  have hM_lim : Tendsto (fun M : ℕ ↦ (1 - (p : ℝ)) ^ M) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one h1p0 h1p1
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    (hM_lim.eventually (gt_mem_nhds (by positivity : 0 < ε / 4)))
  let M : ℕ := max 1 M₀
  have hM1 : 1 ≤ M := le_max_left 1 M₀
  have hM_tail : (shiftedGeometricMeasure p).real {m : ℕ | (M : ℝ) < (m : ℝ)} < ε / 4 := by
    rw [shiftedGeometricMeasure_real_Ioi_cast hp (Nat.cast_nonneg M), Nat.floor_natCast]
    exact hM₀ M (le_max_right 1 M₀)
  have hsum2 : Summable fun k : ℕ ↦ (k : ℝ) ^ (-2 : ℝ) := by
    simpa only [Real.rpow_neg (Nat.cast_nonneg _)] using
      (Real.summable_nat_rpow_inv.mpr one_lt_two)
  let S₂ : ℝ := ∑' k : ℕ, (k : ℝ) ^ (-2 : ℝ)
  have hpow_lim : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hhalf_lim : Tendsto (fun m : ℕ ↦ Real.exp 1 * S₂ * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hpow_lim
  obtain ⟨m, hm⟩ := eventually_atTop.mp
    (hhalf_lim.eventually (gt_mem_nhds (by positivity : 0 < ε / 4)))
  let β : ℝ := (m : ℝ) + 2
  have hβ2 : 2 ≤ β := by
    dsimp only [β]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hle_term : ∀ k : ℕ,
      (if 2 ≤ k then (k : ℝ) ^ (-β) else 0) ≤ (1 / 2 : ℝ) ^ m * (k : ℝ) ^ (-2 : ℝ) := by
    intro k
    split_ifs with hk
    · have hk_pos : (0 : ℝ) < k := by positivity
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have hpow_le : (2 : ℝ) ^ m ≤ (k : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) hk2 m
      have hinv_le : ((k : ℝ) ^ m)⁻¹ ≤ (1 / 2 : ℝ) ^ m := by
        rw [one_div, inv_pow]
        exact inv_anti₀ (pow_pos (by norm_num) m) hpow_le
      have hdecomp : (k : ℝ) ^ (-β) = ((k : ℝ) ^ m)⁻¹ * (k : ℝ) ^ (-2 : ℝ) := by
        dsimp only [β]
        rw [neg_add, Real.rpow_add hk_pos, Real.rpow_neg hk_pos.le, Real.rpow_natCast]
      rw [hdecomp]
      exact mul_le_mul_of_nonneg_right hinv_le (Real.rpow_nonneg hk_pos.le (-2))
    · positivity
  have hsum_beta : Summable fun k : ℕ ↦ if 2 ≤ k then (k : ℝ) ^ (-β) else 0 :=
    Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity) hle_term (hsum2.mul_left _)
  have htsum_le :
      ∑' k : ℕ, (if 2 ≤ k then (k : ℝ) ^ (-β) else 0) ≤ (1 / 2 : ℝ) ^ m * S₂ := by
    refine (hsum_beta.tsum_le_tsum hle_term (hsum2.mul_left _)).trans_eq ?_
    exact tsum_mul_left
  refine ⟨M, β, hM1, hβ2, hM_tail, ?_⟩
  calc Real.exp 1 * ∑' k : ℕ, (if 2 ≤ k then (k : ℝ) ^ (-β) else 0)
      ≤ Real.exp 1 * ((1 / 2 : ℝ) ^ m * S₂) :=
        mul_le_mul_of_nonneg_left htsum_le (Real.exp_pos 1).le
    _ = Real.exp 1 * S₂ * (1 / 2 : ℝ) ^ m := by ring
    _ < ε / 4 := hm m le_rfl

private lemma summable_truncGap_log_bias {γ : ℕ → unitInterval} (hγ_ne : ∀ k ≥ 1, γ k ≠ 0)
    (hγ_sv : IsSlowlyVaryingSeq (fun n ↦ (γ n : ℝ))) {β : ℝ} (hβ : 2 ≤ β) :
    Summable fun k : ℕ ↦
      if 2 ≤ k then Real.exp 1 * (k : ℝ) ^ (-β) *
        (1 / (γ k : ℝ) + β * Real.log (k : ℝ) / (γ k : ℝ)) else 0 := by
  let δ : ℝ := (β - 1) / 2
  have hδ : 0 < δ := by
    dsimp only [δ]
    linarith
  have h1δ : 1 < 1 + δ := by linarith
  have hsum_p : Summable fun k : ℕ ↦ (k : ℝ) ^ (-(1 + δ)) := by
    simpa only [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr h1δ)
  have hsv1 : IsSlowlyVaryingSeq (fun n ↦ (γ n : ℝ)⁻¹) := hγ_sv.inv
  have hsv2 : IsSlowlyVaryingSeq (fun n ↦ Real.log (n : ℝ) * (γ n : ℝ)⁻¹) :=
    isSlowlyVaryingSeq_log.mul hγ_sv.inv
  have hlim1 := tendsto_rpow_neg_mul_nat_zero hsv1 hδ
  have hlim2 := tendsto_rpow_neg_mul_nat_zero hsv2 hδ
  have hev1 : ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ (-δ) * (γ k : ℝ)⁻¹ ≤ 1 :=
    (hlim1.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  have hev2 : ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ (-δ) * (Real.log (k : ℝ) * (γ k : ℝ)⁻¹) ≤ 1 :=
    (hlim2.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((eventually_ge_atTop 2).and (hev1.and hev2))
  let C₀ : ℝ := Real.exp 1 * (1 + β)
  rw [← summable_nat_add_iff K]
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) ((hsum_p.comp_injective
    (add_left_injective K)).mul_left C₀)
  · split_ifs with hk
    · have hγ_pos : 0 < (γ (n + K) : ℝ) :=
        unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr (hγ_ne (n + K) (by omega)))
      have hk1 : (1 : ℝ) ≤ ((n + K : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + K)
      have hlog : 0 ≤ Real.log ((n + K : ℕ) : ℝ) := Real.log_nonneg hk1
      have hβ0 : 0 ≤ β := by linarith
      positivity
    · exact le_rfl
  · obtain ⟨hk2, hk1_bd, hk2_bd⟩ := hK (n + K) (Nat.le_add_left K n)
    have hk_pos : (0 : ℝ) < ((n + K : ℕ) : ℝ) := by positivity
    simp only [hk2, ↓reduceIte]
    have hpow : ((n + K : ℕ) : ℝ) ^ (-β) =
        ((n + K : ℕ) : ℝ) ^ (-(1 + δ)) * ((n + K : ℕ) : ℝ) ^ (-δ) := by
      rw [← Real.rpow_add hk_pos]
      congr 1
      dsimp only [δ]
      ring
    have hsplit : 1 / (γ (n + K) : ℝ) + β * Real.log ((n + K : ℕ) : ℝ) / (γ (n + K) : ℝ) =
        (γ (n + K) : ℝ)⁻¹ + β * (Real.log ((n + K : ℕ) : ℝ) * (γ (n + K) : ℝ)⁻¹) := by
      ring
    rw [hpow, hsplit]
    calc Real.exp 1 * (((n + K : ℕ) : ℝ) ^ (-(1 + δ)) * ((n + K : ℕ) : ℝ) ^ (-δ)) *
          ((γ (n + K) : ℝ)⁻¹ + β * (Real.log ((n + K : ℕ) : ℝ) * (γ (n + K) : ℝ)⁻¹))
        = Real.exp 1 * ((n + K : ℕ) : ℝ) ^ (-(1 + δ)) *
            (((n + K : ℕ) : ℝ) ^ (-δ) * (γ (n + K) : ℝ)⁻¹ +
              β * (((n + K : ℕ) : ℝ) ^ (-δ) *
                (Real.log ((n + K : ℕ) : ℝ) * (γ (n + K) : ℝ)⁻¹))) := by ring
      _ ≤ Real.exp 1 * ((n + K : ℕ) : ℝ) ^ (-(1 + δ)) * (1 + β * 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact add_le_add hk1_bd (mul_le_mul_of_nonneg_left hk2_bd (by linarith))
      _ = C₀ * ((n + K : ℕ) : ℝ) ^ (-(1 + δ)) := by
            dsimp only [C₀]
            ring

private lemma summable_exp_neg_rpow {δ : ℝ} (hδ : 0 < δ) :
    Summable fun n : ℕ ↦ 2 * Real.exp (-((n : ℝ) ^ δ)) := by
  let p : ℕ := ⌈2 / δ⌉₊
  have hp_ge : 2 / δ ≤ (p : ℝ) := Nat.le_ceil (2 / δ)
  have h1dp : 1 < δ * (p : ℝ) := by
    have h2 : 2 ≤ (p : ℝ) * δ := (div_le_iff₀ hδ).mp hp_ge
    linarith
  have hsum_p : Summable fun n : ℕ ↦ (n : ℝ) ^ (-(δ * (p : ℝ))) := by
    simpa only [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr h1dp)
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((hsum_p.comp_injective (add_left_injective 1)).mul_left (2 * (Nat.factorial p : ℝ)))
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hu_nonneg : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ δ := Real.rpow_nonneg hn_pos.le δ
  have hfact : (((n + 1 : ℕ) : ℝ) ^ δ) ^ p / (Nat.factorial p : ℝ) ≤
      Real.exp (((n + 1 : ℕ) : ℝ) ^ δ) :=
    Real.pow_div_factorial_le_exp (((n + 1 : ℕ) : ℝ) ^ δ) hu_nonneg p
  have hrpow : (((n + 1 : ℕ) : ℝ) ^ δ) ^ p = ((n + 1 : ℕ) : ℝ) ^ (δ * (p : ℝ)) := by
    rw [← Real.rpow_mul_natCast hn_pos.le]
  have hp_fact_pos : (0 : ℝ) < (Nat.factorial p : ℝ) := by positivity
  have hexp_inv : Real.exp (-(((n + 1 : ℕ) : ℝ) ^ δ)) ≤
      (Nat.factorial p : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(δ * (p : ℝ))) := by
    rw [Real.exp_neg, Real.rpow_neg hn_pos.le, ← hrpow]
    have hpos_pow : 0 < (((n + 1 : ℕ) : ℝ) ^ δ) ^ p := pow_pos (Real.rpow_pos_of_pos hn_pos δ) p
    calc (Real.exp (((n + 1 : ℕ) : ℝ) ^ δ))⁻¹
        ≤ ((((n + 1 : ℕ) : ℝ) ^ δ) ^ p)⁻¹ * (Nat.factorial p : ℝ) := by
          have hinv' := inv_anti₀ (div_pos hpos_pow hp_fact_pos) hfact
          rwa [inv_div, div_eq_mul_inv, mul_comm (Nat.factorial p : ℝ)] at hinv'
      _ = (Nat.factorial p : ℝ) * ((((n + 1 : ℕ) : ℝ) ^ δ) ^ p)⁻¹ := mul_comm _ _
  calc 2 * Real.exp (-(((n + 1 : ℕ) : ℝ) ^ δ))
      ≤ 2 * ((Nat.factorial p : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(δ * (p : ℝ)))) :=
        mul_le_mul_of_nonneg_left hexp_inv (by norm_num)
    _ = 2 * (Nat.factorial p : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(δ * (p : ℝ))) := by ring

private lemma nullMeasurableSet_forall_abs_sum_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {G : ℕ → Ω → ℕ} {γ : ℕ → unitInterval}
    (hlaw : ∀ k, HasLaw (G k) (shiftedGeometricMeasure (γ k)) ν) (α : ℝ) (n₀ : ℕ) :
    NullMeasurableSet {ω | ∀ n > n₀,
      |∑ k ∈ Finset.Icc 1 n, (G k ω : ℝ) - ∑ k ∈ Finset.Icc 1 n, 1 / (γ k : ℝ)| ≤
        Real.sqrt ((n : ℝ) ^ α)} ν := by
  have hA_eq : {ω | ∀ n > n₀,
      |∑ k ∈ Finset.Icc 1 n, (G k ω : ℝ) - ∑ k ∈ Finset.Icc 1 n, 1 / (γ k : ℝ)| ≤
        Real.sqrt ((n : ℝ) ^ α)} =
      ⋂ m : ℕ, {ω |
        |∑ k ∈ Finset.Icc 1 (m + (n₀ + 1)), (G k ω : ℝ) -
          ∑ k ∈ Finset.Icc 1 (m + (n₀ + 1)), 1 / (γ k : ℝ)| ≤
        Real.sqrt (((m + (n₀ + 1) : ℕ) : ℝ) ^ α)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro h m
      exact h (m + (n₀ + 1)) (by omega)
    · intro h n hn
      have hn_eq : (n - (n₀ + 1)) + (n₀ + 1) = n := Nat.sub_add_cancel hn
      simpa only [hn_eq] using h (n - (n₀ + 1))
  rw [hA_eq]
  refine NullMeasurableSet.iInter fun m ↦ ?_
  have hsum_ae : AEMeasurable (fun ω ↦
      ∑ k ∈ Finset.Icc 1 (m + (n₀ + 1)), (G k ω : ℝ)) ν :=
    Finset.aemeasurable_fun_sum _ fun k _ ↦
      Measurable.of_discrete.comp_aemeasurable (hlaw k).aemeasurable
  have hae : AEMeasurable (fun ω ↦
      |∑ k ∈ Finset.Icc 1 (m + (n₀ + 1)), (G k ω : ℝ) -
        ∑ k ∈ Finset.Icc 1 (m + (n₀ + 1)), 1 / (γ k : ℝ)|) ν := by
    simpa only [Real.norm_eq_abs] using (hsum_ae.sub_const _).norm
  exact nullMeasurableSet_le hae aemeasurable_const

/-- **Quenched McDiarmid concentration, high-probability form.** For an antitone slowly varying
parameter sequence `γ : ℕ → unitInterval`, an independent sequence `(G_k)` with
`G_k ~ shiftedGeometricMeasure (γ k)`, `α > 1`, and `ε > 0`, there exists `n₀ : ℕ` such that
`1 - ε ≤ ν.real {ω | ∀ n > n₀, |∑_{k=1}^n G_k(ω) - ∑_{k=1}^n 1/γ_k| ≤ √(n^α)}`. -/
theorem quenched_mcdiarmid_concentration {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {γ : ℕ → unitInterval}
    (hγ_anti : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → (γ j : ℝ) ≤ (γ i : ℝ))
    (hγ_sv : IsSlowlyVaryingSeq (fun n ↦ (γ n : ℝ))) {G : ℕ → Ω → ℕ}
    (hindep : iIndepFun G ν) (hlaw : ∀ k, HasLaw (G k) (shiftedGeometricMeasure (γ k)) ν)
    {α : ℝ} (hα : 1 < α) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, 1 - ε ≤ ν.real {ω | ∀ n > n₀,
      |∑ k ∈ Finset.Icc 1 n, (G k ω : ℝ) - ∑ k ∈ Finset.Icc 1 n, 1 / (γ k : ℝ)| ≤
        Real.sqrt ((n : ℝ) ^ α)} := by
  have hγ_ne : ∀ k ≥ 1, γ k ≠ 0 := ne_zero_of_antitone_isSlowlyVaryingSeq hγ_anti hγ_sv
  obtain ⟨M, β, hM1, hβ2, hM_tail, hbeta_tail⟩ :=
    exists_cutoff_param_and_tail (hγ_ne 1 le_rfl) hε
  let B : ℕ → ℝ := fun k ↦
    if k = 1 then (M : ℝ) else if 2 ≤ k then β / (γ k : ℝ) * Real.log (k : ℝ) else 0
  have hB_nonneg : ∀ k : ℕ, 0 ≤ B k := fun k ↦ by
    dsimp only [B]
    split_ifs with hk1 hk2
    · exact Nat.cast_nonneg M
    · have hk_one : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      exact mul_nonneg (div_nonneg (by linarith) (γ k).2.1) (Real.log_nonneg hk_one)
    · exact le_rfl
  let a : ℕ → ℝ := fun k ↦
    if 2 ≤ k then Real.exp 1 * (k : ℝ) ^ (-β) *
      (1 / (γ k : ℝ) + β * Real.log (k : ℝ) / (γ k : ℝ)) else 0
  have hsum_a : Summable a := summable_truncGap_log_bias hγ_ne hγ_sv hβ2
  let d : ℕ → ℝ := fun k ↦
    1 / (γ k : ℝ) - ∫ m : ℕ, truncGap (B k) m ∂shiftedGeometricMeasure (γ k)
  let C₁ : ℝ := d 1
  let C : ℝ := C₁ + ∑' k : ℕ, a k
  have hd1_nonneg : 0 ≤ C₁ := by
    simp only [C₁, d, B, ↓reduceIte]
    rw [integral_truncGap_sub_eq (hγ_ne 1 le_rfl) (Nat.cast_nonneg M)]
    have hγ1_pos : 0 < (γ 1 : ℝ) :=
      unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr (hγ_ne 1 le_rfl))
    exact mul_nonneg (pow_nonneg (sub_nonneg.mpr (γ 1).2.2) _) (by positivity)
  have ha_nonneg : ∀ k : ℕ, 0 ≤ a k := fun k ↦ by
    dsimp only [a]
    split_ifs with hk
    · have hγk_pos : 0 < (γ k : ℝ) :=
        unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr (hγ_ne k (by omega)))
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      have hlog : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hk1
      have hβ0 : 0 ≤ β := by linarith
      positivity
    · exact le_rfl
  have hbias_bound : ∀ n : ℕ,
      |∑ k ∈ Finset.Icc 1 n, (∫ m : ℕ, truncGap (B k) m ∂shiftedGeometricMeasure (γ k)) -
        ∑ k ∈ Finset.Icc 1 n, 1 / (γ k : ℝ)| ≤ C := by
    intro n
    have hsum_eq :
        ∑ k ∈ Finset.Icc 1 n, 1 / (γ k : ℝ) -
          ∑ k ∈ Finset.Icc 1 n, ∫ m : ℕ, truncGap (B k) m ∂shiftedGeometricMeasure (γ k) =
        ∑ k ∈ Finset.Icc 1 n, d k := by
      rw [← Finset.sum_sub_distrib]
    have hd_nonneg : ∀ k ∈ Finset.Icc 1 n, 0 ≤ d k := fun k hk ↦ by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      dsimp only [d]
      rw [integral_truncGap_sub_eq (hγ_ne k hk1) (hB_nonneg k)]
      have hγk_pos : 0 < (γ k : ℝ) :=
        unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr (hγ_ne k hk1))
      exact mul_nonneg (pow_nonneg (sub_nonneg.mpr (γ k).2.2) _) (by positivity)
    have hd_le : ∀ k ∈ Finset.Icc 1 n, d k ≤ (if k = 1 then C₁ else 0) + a k := fun k hk ↦ by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rcases eq_or_lt_of_le hk1 with rfl | hk2
      · simp only [C₁, ↓reduceIte, a, show ¬ (2 ≤ 1) by omega, add_zero, le_rfl]
      · have hk2' : 2 ≤ k := hk2
        have hk_ne : k ≠ 1 := by omega
        simp only [d, a, B, hk_ne, hk2', ↓reduceIte, zero_add]
        exact integral_truncGap_log_sub_le (hγ_ne k hk1) (by linarith) hk1
    rw [abs_sub_comm, abs_of_nonneg (hsum_eq.symm ▸ Finset.sum_nonneg hd_nonneg), hsum_eq]
    calc ∑ k ∈ Finset.Icc 1 n, d k
        ≤ ∑ k ∈ Finset.Icc 1 n, ((if k = 1 then C₁ else 0) + a k) := Finset.sum_le_sum hd_le
      _ = (∑ k ∈ Finset.Icc 1 n, if k = 1 then C₁ else 0) + ∑ k ∈ Finset.Icc 1 n, a k :=
          Finset.sum_add_distrib
      _ ≤ C₁ + ∑' k : ℕ, a k := by
          refine add_le_add ?_ (hsum_a.sum_le_tsum (Finset.Icc 1 n) fun k _ ↦ ha_nonneg k)
          rw [Finset.sum_ite_eq' (Finset.Icc 1 n) 1 (fun _ ↦ C₁)]
          split_ifs <;> linarith
  let δ : ℝ := (α - 1) / 2
  have hδ : 0 < δ := by
    dsimp only [δ]
    linarith
  let w : ℕ → ℝ := fun k ↦ (β * Real.log (k : ℝ) / (γ k : ℝ)) ^ 2
  have hw_sv : IsSlowlyVaryingSeq w :=
    (((isSlowlyVaryingSeq_const (by linarith : 0 < β)).mul isSlowlyVaryingSeq_log).div hγ_sv).sq
  have hlim_w : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-δ) * w n) atTop (𝓝 0) :=
    tendsto_rpow_neg_mul_nat_zero hw_sv hδ
  have hev_w : ∀ᶠ n : ℕ in atTop, 4 * ((n : ℝ) ^ (-δ) * w n) ≤ 1 := by
    filter_upwards [hlim_w.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with n hn
    linarith
  have hev_sqrt : ∀ᶠ n : ℕ in atTop, C ≤ Real.sqrt ((n : ℝ) ^ α) / 2 := by
    have hsqrt_top : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) ^ α) / 2) atTop atTop := by
      refine Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) ?_
      exact (tendsto_sqrt_atTop.comp (tendsto_rpow_atTop (by linarith : 0 < α))).comp
        tendsto_natCast_atTop_atTop
    exact hsqrt_top.eventually_ge_atTop C
  have hev_M : ∀ᶠ n : ℕ in atTop, (M : ℝ) ≤ Real.log (n : ℝ) := by
    exact (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (M : ℝ)
  let f_tail : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (2 * Real.exp (-((n : ℝ) ^ δ)))
  have hf_tail_sum : Summable fun n : ℕ ↦ 2 * Real.exp (-((n : ℝ) ^ δ)) :=
    summable_exp_neg_rpow hδ
  have hf_tail_ne : ∑' n : ℕ, f_tail n ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hf_tail_sum]
    exact ENNReal.ofReal_ne_top
  have hev_tail : ∀ᶠ i : ℕ in atTop, ∑' m : ℕ, f_tail (m + i) < ENNReal.ofReal (ε / 2) :=
    (ENNReal.tendsto_sum_nat_add f_tail hf_tail_ne).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity)))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 2).and (hev_w.and (hev_sqrt.and (hev_M.and hev_tail))))
  have hE_trunc : ν {ω | ∃ k : ℕ, 1 ≤ k ∧ B k < (G k ω : ℝ)} < ENNReal.ofReal (ε / 2) := by
    let E₁ : Set Ω := {ω | (M : ℝ) < (G 1 ω : ℝ)}
    let E₂ : ℕ → Set Ω := fun k ↦ if 2 ≤ k then {ω | B k < (G k ω : ℝ)} else ∅
    have hsub : {ω | ∃ k : ℕ, 1 ≤ k ∧ B k < (G k ω : ℝ)} ⊆ E₁ ∪ ⋃ k : ℕ, E₂ k := by
      intro ω ⟨k, hk1, hkB⟩
      rcases eq_or_lt_of_le hk1 with rfl | hk2
      · left
        simpa only [E₁, B, ↓reduceIte, mem_ofPred_eq] using hkB
      · right
        refine mem_iUnion.mpr ⟨k, ?_⟩
        have hk2' : 2 ≤ k := hk2
        dsimp only [E₂]
        simp only [hk2', ↓reduceIte]
        exact hkB
    have hE₁_lt : ν E₁ < ENNReal.ofReal (ε / 4) := by
      have hmeas : MeasurableSet {m : ℕ | (M : ℝ) < (m : ℝ)} := MeasurableSet.of_discrete
      rw [show E₁ = {ω | (M : ℝ) < (G 1 ω : ℝ)} from rfl, (hlaw 1).measure_eq hmeas,
        ← ofReal_measureReal]
      exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr hM_tail
    have hE₂_le : ∀ k : ℕ,
        ν (E₂ k) ≤ ENNReal.ofReal (if 2 ≤ k then Real.exp 1 * (k : ℝ) ^ (-β) else 0) := by
      intro k
      by_cases hk2 : 2 ≤ k
      · dsimp only [E₂]
        simp only [hk2, ↓reduceIte]
        have hmeas : MeasurableSet {m : ℕ | B k < (m : ℝ)} := MeasurableSet.of_discrete
        rw [(hlaw k).measure_eq hmeas, ← ofReal_measureReal]
        refine ENNReal.ofReal_le_ofReal ?_
        have hk_ne : k ≠ 1 := by omega
        have hBk : B k = β / (γ k : ℝ) * Real.log (k : ℝ) := by
          simp only [B, hk_ne, hk2, ↓reduceIte]
        rw [hBk]
        exact shiftedGeometricMeasure_real_Ioi_log_le (hγ_ne k (by omega)) (by linarith)
          (by omega)
      · simp [E₂, hk2]
    have hsum_rpow : Summable fun k : ℕ ↦
        if 2 ≤ k then Real.exp 1 * (k : ℝ) ^ (-β) else 0 := by
      have hsub_sum : Summable fun k : ℕ ↦ if 2 ≤ k then (k : ℝ) ^ (-β) else 0 := by
        have h1b : 1 < β := by linarith
        have hfull : Summable fun k : ℕ ↦ (k : ℝ) ^ (-β) := by
          simpa only [Real.rpow_neg (Nat.cast_nonneg _)] using
            (Real.summable_nat_rpow_inv.mpr h1b)
        exact Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity)
          (fun k ↦ by split_ifs with hk; exacts [le_rfl, by positivity]) hfull
      simpa only [mul_ite, mul_zero] using hsub_sum.mul_left (Real.exp 1)
    have hE₂_union_lt : ν (⋃ k : ℕ, E₂ k) < ENNReal.ofReal (ε / 4) := by
      calc ν (⋃ k : ℕ, E₂ k)
          ≤ ∑' k : ℕ, ν (E₂ k) := measure_iUnion_le E₂
        _ ≤ ∑' k : ℕ, ENNReal.ofReal (if 2 ≤ k then Real.exp 1 * (k : ℝ) ^ (-β) else 0) :=
            tsum_le_tsum hE₂_le
        _ = ENNReal.ofReal (∑' k : ℕ, if 2 ≤ k then Real.exp 1 * (k : ℝ) ^ (-β) else 0) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by split_ifs <;> positivity) hsum_rpow).symm
        _ = ENNReal.ofReal (Real.exp 1 * ∑' k : ℕ, if 2 ≤ k then (k : ℝ) ^ (-β) else 0) := by
            congr 1
            rw [← tsum_mul_left]
            congr 1 with k
            split_ifs <;> ring
        _ < ENNReal.ofReal (ε / 4) :=
            ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr hbeta_tail
    calc ν {ω | ∃ k : ℕ, 1 ≤ k ∧ B k < (G k ω : ℝ)}
        ≤ ν (E₁ ∪ ⋃ k : ℕ, E₂ k) := measure_mono hsub
      _ ≤ ν E₁ + ν (⋃ k : ℕ, E₂ k) := measure_union_le _ _
      _ < ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) :=
          ENNReal.add_lt_add hE₁_lt hE₂_union_lt
      _ = ENNReal.ofReal (ε / 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
  have hE_mcd_step : ∀ n : ℕ, n₀ < n →
      ν {ω | Real.sqrt ((n : ℝ) ^ α) <
          |∑ k ∈ Finset.Icc 1 n, truncGap (B k) (G k ω) -
            ∑ k ∈ Finset.Icc 1 n, 1 / (γ k : ℝ)|} ≤
        f_tail n := by
    intro n hn
    obtain ⟨_, hwn, hsqrtn, hMn, _⟩ := hn₀ n hn.le
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    let μ_sp : ∀ _ : Fin n, Measure ℕ := fun i ↦ shiftedGeometricMeasure (γ (i.1 + 1))
    let f : (Fin n → ℕ) → ℝ := fun x ↦ ∑ i : Fin n, truncGap (B (i.1 + 1)) (x i)
    have hf_meas : Measurable f :=
      Finset.measurable_sum Finset.univ fun i _ ↦
        (measurable_truncGap _).comp (measurable_pi_apply i)
    have hf_bd : HasBoundedDifferences f (fun i : Fin n ↦ B (i.1 + 1)) :=
      hasBoundedDifferences_sum_coord fun i y y' ↦ abs_truncGap_sub_le (hB_nonneg _) y y'
    have hindep_fin : iIndepFun (fun i : Fin n ↦ G (i.1 + 1)) ν :=
      hindep.precomp fun i j hij ↦ Fin.ext (by
        have : i.1 + 1 = j.1 + 1 := hij
        omega)
    have hpi : HasLaw (fun ω (i : Fin n) ↦ G (i.1 + 1) ω) (Measure.pi μ_sp) ν :=
      hindep_fin.hasLaw_pi fun i ↦ hlaw (i.1 + 1)
    have hf_int_eq : ∫ x, f x ∂Measure.pi μ_sp =
        ∑ k ∈ Finset.Icc 1 n, ∫ m : ℕ, truncGap (B k) m ∂shiftedGeometricMeasure (γ k) := by
      have hint_coord : ∀ i : Fin n,
          Integrable (fun x : Fin n → ℕ ↦ truncGap (B (i.1 + 1)) (x i)) (Measure.pi μ_sp) :=
        fun i ↦ integrable_comp_eval (integrable_truncGap (γ (i.1 + 1)) (B (i.1 + 1)))
      dsimp only [f]
      rw [(integral_finset_sum_fun Finset.univ fun i _ ↦ hint_coord i).2]
      have hcoord_eq : ∀ i : Fin n,
          ∫ x : Fin n → ℕ, truncGap (B (i.1 + 1)) (x i) ∂Measure.pi μ_sp =
            ∫ m : ℕ, truncGap (B (i.1 + 1)) m ∂shiftedGeometricMeasure (γ (i.1 + 1)) :=
        fun i ↦
          integral_comp_eval (measurable_truncGap (B (i.1 + 1))).aestronglyMeasurable
      simp_rw [hcoord_eq]
      exact sum_fin_succ_eq_sum_Icc
        (fun k ↦ ∫ m : ℕ, truncGap (B k) m ∂shiftedGeometricMeasure (γ k)) n
    let m_n : ℝ := ∑ k ∈ Finset.Icc 1 n, 1 / (γ k : ℝ)
    have hm_n : |(∫ x, f x ∂Measure.pi μ_sp) - m_n| ≤ Real.sqrt ((n : ℝ) ^ α) / 2 := by
      rw [hf_int_eq]
      exact (hbias_bound n).trans hsqrtn
    have hmcd := hf_bd.measureReal_abs_sub_ge_le_of_abs_integral_sub_le μ_sp hf_meas hm_n
    have hsum_Bsq_pos : 0 < ∑ i : Fin n, (B (i.1 + 1)) ^ 2 := by
      rw [sum_fin_succ_eq_sum_Icc (fun k ↦ (B k) ^ 2) n]
      have h1_mem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩
      have hB1 : 0 < (B 1) ^ 2 := by
        simp only [B, ↓reduceIte]
        have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM1
        exact sq_pos_of_pos hM_pos
      exact lt_of_lt_of_le hB1 (Finset.single_le_sum (fun k _ ↦ sq_nonneg (B k)) h1_mem)
    have hsum_Bsq_le : ∑ i : Fin n, (B (i.1 + 1)) ^ 2 ≤ 2 * (n : ℝ) * w n := by
      rw [sum_fin_succ_eq_sum_Icc (fun k ↦ (B k) ^ 2) n]
      have hterm_le : ∀ k ∈ Finset.Icc 1 n,
          (B k) ^ 2 ≤ (if k = 1 then (M : ℝ) ^ 2 else 0) + w k := by
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        rcases eq_or_lt_of_le hk1 with rfl | hk2
        · simp [B, w]
        · have hk2' : 2 ≤ k := hk2
          have hk_ne : k ≠ 1 := by omega
          simp only [B, hk_ne, hk2', ↓reduceIte, w, zero_add]
          exact le_of_eq (by ring)
      have hw_le : ∀ k ∈ Finset.Icc 1 n, w k ≤ w n := fun k hk ↦ by
        obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
        have hγk_pos : 0 < (γ k : ℝ) :=
          unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr (hγ_ne k hk1))
        have hγn_pos : 0 < (γ n : ℝ) :=
          unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr (hγ_ne n hn1))
        have hanti : (γ n : ℝ) ≤ (γ k : ℝ) := hγ_anti hk1 hkn
        have hlog_le : Real.log (k : ℝ) ≤ Real.log (n : ℝ) :=
          Real.log_le_log (by exact_mod_cast hk1) (by exact_mod_cast hkn)
        have hlog_nonneg : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk1)
        have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) := hlog_nonneg.trans hlog_le
        have hβ0 : 0 ≤ β := by linarith
        have hratio : β * Real.log (k : ℝ) / (γ k : ℝ) ≤ β * Real.log (n : ℝ) / (γ n : ℝ) := by
          refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hlog_le hβ0)
            hγn_pos hanti
        exact pow_le_pow_left₀ (by positivity) hratio 2
      have hM_le_wn : (M : ℝ) ^ 2 ≤ w n := by
        have hγn1 : (γ n : ℝ) ≤ 1 := (γ n).2.2
        have hγn_pos : 0 < (γ n : ℝ) :=
          unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr (hγ_ne n hn1))
        have h1_div : 1 ≤ 1 / (γ n : ℝ) := (one_le_div hγn_pos).mpr hγn1
        have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := le_trans (Nat.cast_nonneg M) hMn
        have hβ0 : 0 ≤ β := by linarith
        have hM_le_b : (M : ℝ) ≤ β * Real.log (n : ℝ) / (γ n : ℝ) := by
          calc (M : ℝ) ≤ Real.log (n : ℝ) := hMn
            _ ≤ β * Real.log (n : ℝ) := le_mul_of_one_le_left hlog_nonneg (by linarith)
            _ = (β * Real.log (n : ℝ)) * 1 := (mul_one _).symm
            _ ≤ (β * Real.log (n : ℝ)) * (1 / (γ n : ℝ)) :=
                mul_le_mul_of_nonneg_left h1_div (by positivity)
            _ = β * Real.log (n : ℝ) / (γ n : ℝ) := by ring
        exact pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le_b 2
      have hM_le_nwn : (M : ℝ) ^ 2 ≤ (n : ℝ) * w n :=
        hM_le_wn.trans (le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast hn1))
      calc ∑ k ∈ Finset.Icc 1 n, (B k) ^ 2
          ≤ ∑ k ∈ Finset.Icc 1 n, ((if k = 1 then (M : ℝ) ^ 2 else 0) + w k) :=
            Finset.sum_le_sum hterm_le
        _ = (∑ k ∈ Finset.Icc 1 n, if k = 1 then (M : ℝ) ^ 2 else 0) +
              ∑ k ∈ Finset.Icc 1 n, w k := Finset.sum_add_distrib
        _ ≤ (M : ℝ) ^ 2 + ∑ k ∈ Finset.Icc 1 n, w n := by
            refine add_le_add ?_ (Finset.sum_le_sum hw_le)
            rw [Finset.sum_ite_eq' (Finset.Icc 1 n) 1 (fun _ ↦ (M : ℝ) ^ 2)]
            simp [hn1]
        _ = (M : ℝ) ^ 2 + (n : ℝ) * w n := by
            simp [Nat.card_Icc, nsmul_eq_mul]
        _ ≤ (n : ℝ) * w n + (n : ℝ) * w n := by linarith
        _ = 2 * (n : ℝ) * w n := by ring
    have hexp_bound :
        -(Real.sqrt ((n : ℝ) ^ α)) ^ 2 / (2 * ∑ i : Fin n, (B (i.1 + 1)) ^ 2) ≤
          -((n : ℝ) ^ δ) := by
      have hn_rpow_pos : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos hn_pos α
      have hn_delta_pos : 0 < (n : ℝ) ^ δ := Real.rpow_pos_of_pos hn_pos δ
      rw [Real.sq_sqrt hn_rpow_pos.le, neg_div, neg_le_neg_iff]
      have hw_mul : 4 * (n : ℝ) * w n ≤ (n : ℝ) * (n : ℝ) ^ δ := by
        have hwn' : 4 * w n ≤ (n : ℝ) ^ δ := by
          have h1 := mul_le_mul_of_nonneg_left hwn hn_delta_pos.le
          have hcancel : (n : ℝ) ^ δ * (4 * ((n : ℝ) ^ (-δ) * w n)) = 4 * w n := by
            calc (n : ℝ) ^ δ * (4 * ((n : ℝ) ^ (-δ) * w n))
                = 4 * (((n : ℝ) ^ δ * (n : ℝ) ^ (-δ)) * w n) := by ring
              _ = 4 * (1 * w n) := by
                  rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
              _ = 4 * w n := by ring
          linarith
        have h2 := mul_le_mul_of_nonneg_left hwn' hn_pos.le
        linarith
      have hdenom_pos : 0 < 2 * ∑ i : Fin n, (B (i.1 + 1)) ^ 2 := by positivity
      have hdenom_le : 2 * ∑ i : Fin n, (B (i.1 + 1)) ^ 2 ≤ (n : ℝ) * (n : ℝ) ^ δ := by
        linarith
      have halpha_eq : (n : ℝ) ^ α = (n : ℝ) ^ δ * ((n : ℝ) * (n : ℝ) ^ δ) := by
        calc (n : ℝ) ^ α
            = (n : ℝ) ^ (δ + (1 + δ)) := by congr 1; dsimp only [δ]; ring
          _ = (n : ℝ) ^ δ * (n : ℝ) ^ (1 + δ) := Real.rpow_add hn_pos _ _
          _ = (n : ℝ) ^ δ * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ δ) := by
              rw [Real.rpow_add hn_pos]
          _ = (n : ℝ) ^ δ * ((n : ℝ) * (n : ℝ) ^ δ) := by rw [Real.rpow_one]
      rw [le_div_iff₀ hdenom_pos]
      calc (n : ℝ) ^ δ * (2 * ∑ i : Fin n, (B (i.1 + 1)) ^ 2)
          ≤ (n : ℝ) ^ δ * ((n : ℝ) * (n : ℝ) ^ δ) :=
            mul_le_mul_of_nonneg_left hdenom_le hn_delta_pos.le
        _ = (n : ℝ) ^ α := halpha_eq.symm
    have hmcd' :
        (Measure.pi μ_sp).real {x | Real.sqrt ((n : ℝ) ^ α) ≤ |f x - m_n|} ≤
          2 * Real.exp (-((n : ℝ) ^ δ)) :=
      hmcd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_bound) (by norm_num))
    have hset_sub : {ω | Real.sqrt ((n : ℝ) ^ α) <
        |∑ k ∈ Finset.Icc 1 n, truncGap (B k) (G k ω) - m_n|} ⊆
        {ω | Real.sqrt ((n : ℝ) ^ α) ≤ |f (fun i : Fin n ↦ G (i.1 + 1) ω) - m_n|} := by
      intro ω hω
      simp only [mem_ofPred_eq, f] at hω ⊢
      rw [sum_fin_succ_eq_sum_Icc (fun k ↦ truncGap (B k) (G k ω)) n]
      exact hω.le
    have hmeas_abs : Measurable fun x : Fin n → ℕ ↦ |f x - m_n| := by
      simpa only [Real.norm_eq_abs] using (hf_meas.sub_const m_n).norm
    have hmeas_set : MeasurableSet {x : Fin n → ℕ | Real.sqrt ((n : ℝ) ^ α) ≤ |f x - m_n|} :=
      measurableSet_le measurable_const hmeas_abs
    calc ν {ω | Real.sqrt ((n : ℝ) ^ α) <
          |∑ k ∈ Finset.Icc 1 n, truncGap (B k) (G k ω) - m_n|}
        ≤ ν {ω | Real.sqrt ((n : ℝ) ^ α) ≤ |f (fun i : Fin n ↦ G (i.1 + 1) ω) - m_n|} :=
          measure_mono hset_sub
      _ = (Measure.pi μ_sp) {x | Real.sqrt ((n : ℝ) ^ α) ≤ |f x - m_n|} :=
          hpi.measure_eq hmeas_set
      _ = ENNReal.ofReal ((Measure.pi μ_sp).real
            {x | Real.sqrt ((n : ℝ) ^ α) ≤ |f x - m_n|}) :=
          (ofReal_measureReal _ _).symm
      _ ≤ ENNReal.ofReal (2 * Real.exp (-((n : ℝ) ^ δ))) := ENNReal.ofReal_le_ofReal hmcd'
  have hE_mcd : ν {ω | ∃ n > n₀, Real.sqrt ((n : ℝ) ^ α) <
      |∑ k ∈ Finset.Icc 1 n, truncGap (B k) (G k ω) - ∑ k ∈ Finset.Icc 1 n, 1 / (γ k : ℝ)|} <
      ENNReal.ofReal (ε / 2) := by
    have hunion : {ω | ∃ n > n₀, Real.sqrt ((n : ℝ) ^ α) <
        |∑ k ∈ Finset.Icc 1 n, truncGap (B k) (G k ω) -
          ∑ k ∈ Finset.Icc 1 n, 1 / (γ k : ℝ)|} =
        ⋃ m : ℕ, {ω | Real.sqrt (((m + (n₀ + 1) : ℕ) : ℝ) ^ α) <
          |∑ k ∈ Finset.Icc 1 (m + (n₀ + 1)), truncGap (B k) (G k ω) -
            ∑ k ∈ Finset.Icc 1 (m + (n₀ + 1)), 1 / (γ k : ℝ)|} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · rintro ⟨n, hn, hω⟩
        refine ⟨n - (n₀ + 1), ?_⟩
        rwa [Nat.sub_add_cancel hn]
      · rintro ⟨m, hω⟩
        exact ⟨m + (n₀ + 1), by omega, hω⟩
    rw [hunion]
    have htail_lt := (hn₀ (n₀ + 1) (Nat.le_succ n₀)).2.2.2.2
    calc ν (⋃ m : ℕ, {ω | Real.sqrt (((m + (n₀ + 1) : ℕ) : ℝ) ^ α) <
          |∑ k ∈ Finset.Icc 1 (m + (n₀ + 1)), truncGap (B k) (G k ω) -
            ∑ k ∈ Finset.Icc 1 (m + (n₀ + 1)), 1 / (γ k : ℝ)|})
        ≤ ∑' m : ℕ, ν {ω | Real.sqrt (((m + (n₀ + 1) : ℕ) : ℝ) ^ α) <
            |∑ k ∈ Finset.Icc 1 (m + (n₀ + 1)), truncGap (B k) (G k ω) -
              ∑ k ∈ Finset.Icc 1 (m + (n₀ + 1)), 1 / (γ k : ℝ)|} := measure_iUnion_le _
      _ ≤ ∑' m : ℕ, f_tail (m + (n₀ + 1)) :=
          tsum_le_tsum fun m ↦ hE_mcd_step (m + (n₀ + 1)) (by omega)
      _ < ENNReal.ofReal (ε / 2) := htail_lt
  let A : Set Ω := {ω | ∀ n > n₀,
    |∑ k ∈ Finset.Icc 1 n, (G k ω : ℝ) - ∑ k ∈ Finset.Icc 1 n, 1 / (γ k : ℝ)| ≤
      Real.sqrt ((n : ℝ) ^ α)}
  have hA_compl : Aᶜ ⊆
      {ω | ∃ k : ℕ, 1 ≤ k ∧ B k < (G k ω : ℝ)} ∪
      {ω | ∃ n > n₀, Real.sqrt ((n : ℝ) ^ α) <
        |∑ k ∈ Finset.Icc 1 n, truncGap (B k) (G k ω) -
          ∑ k ∈ Finset.Icc 1 n, 1 / (γ k : ℝ)|} := by
    intro ω hω
    by_cases htrunc : ∃ k : ℕ, 1 ≤ k ∧ B k < (G k ω : ℝ)
    · exact Or.inl htrunc
    · right
      push Not at htrunc
      simp only [A, mem_compl_iff, mem_ofPred_eq, not_forall, not_le] at hω
      obtain ⟨n, hn, hωn⟩ := hω
      refine ⟨n, hn, ?_⟩
      have hsum_eq :
          ∑ k ∈ Finset.Icc 1 n, truncGap (B k) (G k ω) =
            ∑ k ∈ Finset.Icc 1 n, (G k ω : ℝ) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hle := htrunc k (Finset.mem_Icc.mp hk).1
        simp [truncGap_apply, hle]
      rwa [hsum_eq]
  have hcompl_lt : ν Aᶜ < ENNReal.ofReal ε := by
    calc ν Aᶜ
        ≤ ν ({ω | ∃ k : ℕ, 1 ≤ k ∧ B k < (G k ω : ℝ)} ∪
            {ω | ∃ n > n₀, Real.sqrt ((n : ℝ) ^ α) <
              |∑ k ∈ Finset.Icc 1 n, truncGap (B k) (G k ω) -
                ∑ k ∈ Finset.Icc 1 n, 1 / (γ k : ℝ)|}) := measure_mono hA_compl
      _ ≤ ν {ω | ∃ k : ℕ, 1 ≤ k ∧ B k < (G k ω : ℝ)} +
            ν {ω | ∃ n > n₀, Real.sqrt ((n : ℝ) ^ α) <
              |∑ k ∈ Finset.Icc 1 n, truncGap (B k) (G k ω) -
                ∑ k ∈ Finset.Icc 1 n, 1 / (γ k : ℝ)|} := measure_union_le _ _
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hE_trunc hE_mcd
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
  have hcompl_real_le : ν.real Aᶜ ≤ ε := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal hε.le hcompl_lt.le
  have hA_nullMeas : NullMeasurableSet A ν :=
    nullMeasurableSet_forall_abs_sum_sub_le hlaw α n₀
  refine ⟨n₀, ?_⟩
  have hcompl_eq : ν.real Aᶜ = 1 - ν.real A := probReal_compl_eq_one_sub₀ hA_nullMeas
  linarith

/-- **Quenched McDiarmid concentration, existential complement form.** For an antitone slowly
varying parameter sequence `γ : ℕ → unitInterval`, an independent sequence `(G_k)` with
`G_k ~ shiftedGeometricMeasure (γ k)`, `α > 1`, and `ε > 0`, there exists `n₀ : ℕ` such that
`ν.real {ω | ∃ n > n₀, √(n^α) < |∑_{k=1}^n G_k(ω) - ∑_{k=1}^n 1/γ_k|} ≤ ε`. -/
theorem quenched_mcdiarmid_concentration_compl {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {γ : ℕ → unitInterval}
    (hγ_anti : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → (γ j : ℝ) ≤ (γ i : ℝ))
    (hγ_sv : IsSlowlyVaryingSeq (fun n ↦ (γ n : ℝ))) {G : ℕ → Ω → ℕ}
    (hindep : iIndepFun G ν) (hlaw : ∀ k, HasLaw (G k) (shiftedGeometricMeasure (γ k)) ν)
    {α : ℝ} (hα : 1 < α) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ν.real {ω | ∃ n > n₀, Real.sqrt ((n : ℝ) ^ α) <
      |∑ k ∈ Finset.Icc 1 n, (G k ω : ℝ) - ∑ k ∈ Finset.Icc 1 n, 1 / (γ k : ℝ)|} ≤ ε := by
  obtain ⟨n₀, hn₀⟩ :=
    quenched_mcdiarmid_concentration hγ_anti hγ_sv hindep hlaw hα hε
  let A : Set Ω := {ω | ∀ n > n₀,
    |∑ k ∈ Finset.Icc 1 n, (G k ω : ℝ) - ∑ k ∈ Finset.Icc 1 n, 1 / (γ k : ℝ)| ≤
      Real.sqrt ((n : ℝ) ^ α)}
  have hA_compl : Aᶜ = {ω | ∃ n > n₀, Real.sqrt ((n : ℝ) ^ α) <
      |∑ k ∈ Finset.Icc 1 n, (G k ω : ℝ) - ∑ k ∈ Finset.Icc 1 n, 1 / (γ k : ℝ)|} := by
    ext ω
    simp [A]
  have hA_nullMeas : NullMeasurableSet A ν :=
    nullMeasurableSet_forall_abs_sum_sub_le hlaw α n₀
  refine ⟨n₀, ?_⟩
  rw [← hA_compl, probReal_compl_eq_one_sub₀ hA_nullMeas]
  linarith

/-- **Quenched McDiarmid concentration, universal deviation upper bound.** Since the universal
deviation event `{ω | ∀ n > n₀, √(n^α) < |S_n(ω) - ∑_{k=1}^n 1/γ_k|}` is contained in the
existential complement `{ω | ∃ n > n₀, √(n^α) < |S_n(ω) - ∑_{k=1}^n 1/γ_k|}` (witnessed by
`n = n₀ + 1`), the `≤ ε` bound follows immediately from
`quenched_mcdiarmid_concentration_compl`. -/
theorem quenched_mcdiarmid_concentration_literal {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {γ : ℕ → unitInterval}
    (hγ_anti : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → (γ j : ℝ) ≤ (γ i : ℝ))
    (hγ_sv : IsSlowlyVaryingSeq (fun n ↦ (γ n : ℝ))) {G : ℕ → Ω → ℕ}
    (hindep : iIndepFun G ν) (hlaw : ∀ k, HasLaw (G k) (shiftedGeometricMeasure (γ k)) ν)
    {α : ℝ} (hα : 1 < α) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ν.real {ω | ∀ n > n₀, Real.sqrt ((n : ℝ) ^ α) <
      |∑ k ∈ Finset.Icc 1 n, (G k ω : ℝ) - ∑ k ∈ Finset.Icc 1 n, 1 / (γ k : ℝ)|} ≤ ε := by
  obtain ⟨n₀, hn₀⟩ :=
    quenched_mcdiarmid_concentration_compl hγ_anti hγ_sv hindep hlaw hα hε
  refine ⟨n₀, ?_⟩
  have hsub : {ω | ∀ n > n₀, Real.sqrt ((n : ℝ) ^ α) <
      |∑ k ∈ Finset.Icc 1 n, (G k ω : ℝ) - ∑ k ∈ Finset.Icc 1 n, 1 / (γ k : ℝ)|} ⊆
      {ω | ∃ n > n₀, Real.sqrt ((n : ℝ) ^ α) <
      |∑ k ∈ Finset.Icc 1 n, (G k ω : ℝ) - ∑ k ∈ Finset.Icc 1 n, 1 / (γ k : ℝ)|} :=
    fun ω hω ↦ ⟨n₀ + 1, Nat.lt_succ_self n₀, hω (n₀ + 1) (Nat.lt_succ_self n₀)⟩
  exact (measureReal_mono hsub).trans hn₀

end QuenchedMcDiarmid

end Papers.arxiv_2405_05793
