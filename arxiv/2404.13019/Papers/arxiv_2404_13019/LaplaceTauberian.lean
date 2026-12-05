module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Angot,
   "An elementary Tauberian proof of the Prime Number Theorem", arXiv:2404.13019 (v1),
   https://arxiv.org/abs/2404.13019. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2404_13019.SlowDecrease

import PaperLib.Analysis.Asymptotics.Tauberian.HardyLittlewood

/-!
# Abel–Laplace and Cesàro Tauberian Theorems on the Real Axis

This module formalizes the Cesàro and Abel–Laplace Tauberian theorems for slowly decreasing
functions on `[0, +∞)` and the real-axis Wiener–Ikehara theorem from Sections 2.1 and 2.2 of
Philippe Angot, *An elementary Tauberian proof of the Prime Number Theorem* (`arXiv:2404.13019v1`).

## Main declarations

* `Papers.arxiv_2404_13019.cesaroMean`: the continuous Cesàro mean `(1 / x) * ∫ s in 0..x, u s`
  (with value `0` at `x = 0`), together with its unit-interval rescaling
  `cesaroMean_eq_integral_Icc_zero_one` and constant-shift linearity `cesaroMean_sub_const`.
* `Papers.arxiv_2404_13019.abelLaplaceMean`: the Abel–Laplace mean
  `t * ∫ x in Ioi 0, u x * exp (-t * x)`, together with the unitary kernel identity
  `mul_integral_exp_neg_mul_Ioi_eq_one`, constant-shift linearity `abelLaplaceMean_sub_const`, and
  improper-integral convergence characterizations `tendsto_mul_intervalIntegral_exp_neg_mul` and
  `integrableOn_mul_exp_neg_iff_exists_tendsto`.
* `Papers.arxiv_2404_13019.laplaceCutoffKernel`,
  `Papers.arxiv_2404_13019.laplaceCutoffKernel_zero`,
  `Papers.arxiv_2404_13019.cesaroMean_inv_le_exp_one_mul_abelLaplaceMean`,
  `Papers.arxiv_2404_13019.tendsto_cesaroMean_zero_of_abelLaplaceMean_zero`: the elementary
  cutoff kernel bound `cesaroMean u (1 / t) ≤ exp 1 * abelLaplaceMean u t` for nonnegative `u` and
  the resulting `abelLaplaceMean u t → 0` (`t → 0⁺`) to `cesaroMean u x → 0` (`x → +∞`)
  implication, paired with the sign-changing sharpness witness
  `exists_continuous_abelLaplaceMean_tendsto_zero_not_cesaroMean`.
* `Papers.arxiv_2404_13019.IsSlowlyDecreasingAtTop.exists_uniform_sub_ge_Icc`: Seneta
  measure-overlap lemma producing a shifted dilation subinterval `[lam₁ * x, lam₂ * x]`
  (`1 < lam₁ < lam₂`) on which a locally integrable slowly decreasing function has uniform lower
  oscillation `-ε ≤ u s - u x`.
* `Papers.arxiv_2404_13019.tendsto_of_tendsto_cesaroMean_of_isUniformlySlowlyDecreasingAtTop`,
  `Papers.arxiv_2404_13019.tendsto_of_tendsto_cesaroMean_of_isSlowlyDecreasingAtTop`: Cesàro
  Tauberian inversion under uniform and pointwise slow decrease.
* `Papers.arxiv_2404_13019.tendsto_cesaroMean_of_tendsto_abelLaplaceMean`,
  `Papers.arxiv_2404_13019.tendsto_of_tendsto_abelLaplaceMean_of_isSlowlyDecreasingAtTop`:
  Abel–Laplace to Cesàro and pointwise Tauberian theorems for nonnegative locally integrable
  functions, paired with the constant-shift proof-step counterexample
  `Papers.arxiv_2404_13019.exists_isSlowlyDecreasingAtTop_shift_violates_cutoff_bound`.
* `Papers.arxiv_2404_13019.realLaplace`, `Papers.arxiv_2404_13019.realLaplace_zero_left`,
  `Papers.arxiv_2404_13019.tendsto_abelLaplaceMean_exp_neg_mul_of_realLaplace_pole`,
  `Papers.arxiv_2404_13019.tendsto_exp_neg_mul_of_realLaplace_pole`,
  `Papers.arxiv_2404_13019.isEquivalent_of_realLaplace_pole`: real-axis Wiener–Ikehara theorem
  deducing `exp (-μ * x) * α x → A` (and `α x ~ A * exp (μ * x)` when `A ≠ 0`) from a first-order
  boundary pole of `realLaplace α s` as `s → μ⁺` under slow decrease of
  `x ↦ exp (-μ * x) * α x`.

## Source correspondence

* `crmath_pnt_psd.tex`, Section 2.1, Lemma 1 (`\label{lemma:tauberian_positive}`, Eqs.
  `\label{eq:F_Laplace}`):
  `Papers.arxiv_2404_13019.abelLaplaceMean`, `Papers.arxiv_2404_13019.laplaceCutoffKernel`,
  `Papers.arxiv_2404_13019.cesaroMean_inv_le_exp_one_mul_abelLaplaceMean`,
  `Papers.arxiv_2404_13019.tendsto_cesaroMean_zero_of_abelLaplaceMean_zero`,
  `Papers.arxiv_2404_13019.exists_continuous_abelLaplaceMean_tendsto_zero_not_cesaroMean`.
* `crmath_pnt_psd.tex`, Section 2.1, Lemma 2 (`\label{lemma:Cesaro_inv_sdi}`, Eqs.
  `\label{eq:Cesaro_mean}`):
  `Papers.arxiv_2404_13019.cesaroMean`,
  `Papers.arxiv_2404_13019.cesaroMean_eq_integral_Icc_zero_one`,
  `Papers.arxiv_2404_13019.cesaroMean_sub_const`,
  `Papers.arxiv_2404_13019.IsSlowlyDecreasingAtTop.exists_uniform_sub_ge_Icc`,
  `Papers.arxiv_2404_13019.tendsto_of_tendsto_cesaroMean_of_isUniformlySlowlyDecreasingAtTop`,
  `Papers.arxiv_2404_13019.tendsto_of_tendsto_cesaroMean_of_isSlowlyDecreasingAtTop`.
* `crmath_pnt_psd.tex`, Section 2.1, Theorem 1 (`\label{theo:AL_p-sdi}`, Eqs. `\label{eq:LT}`):
  `Papers.arxiv_2404_13019.mul_integral_exp_neg_mul_Ioi_eq_one`,
  `Papers.arxiv_2404_13019.abelLaplaceMean_sub_const`,
  `Papers.arxiv_2404_13019.tendsto_mul_intervalIntegral_exp_neg_mul`,
  `Papers.arxiv_2404_13019.integrableOn_mul_exp_neg_iff_exists_tendsto`,
  `Papers.arxiv_2404_13019.tendsto_cesaroMean_of_tendsto_abelLaplaceMean`,
  `Papers.arxiv_2404_13019.tendsto_of_tendsto_abelLaplaceMean_of_isSlowlyDecreasingAtTop`,
  `Papers.arxiv_2404_13019.exists_isSlowlyDecreasingAtTop_shift_violates_cutoff_bound`.
* `crmath_pnt_psd.tex`, Section 2.2, Theorem 2 (`\label{theo:Ikehara_sdi}`, Eqs.
  `\label{eq:LT_al_mu}`):
  `Papers.arxiv_2404_13019.realLaplace`,
  `Papers.arxiv_2404_13019.tendsto_intervalIntegral_exp_neg_mul_realLaplace`,
  `Papers.arxiv_2404_13019.tendsto_abelLaplaceMean_exp_neg_mul_of_realLaplace_pole`,
  `Papers.arxiv_2404_13019.tendsto_exp_neg_mul_of_realLaplace_pole`,
  `Papers.arxiv_2404_13019.isEquivalent_of_realLaplace_pole`.

## Formalization Notes

* **Lemma 2 (`\label{lemma:Cesaro_inv_sdi}`, lines 639–697)**: The statement holds unconditionally
  under Angot's pointwise slow-decrease hypothesis `IsSlowlyDecreasingAtTop u` together with
  `LocallyIntegrableOn u (Ici 0) volume`. Its proof in lines 639–697 appeals to Proposition 1's
  uniform `[x, λ x]` supremum/infimum characterization; since `IsSlowlyDecreasingAtTop u` does not
  in general imply `IsUniformlySlowlyDecreasingAtTop u`, our proof establishes a Seneta
  measure-overlap lemma (`IsSlowlyDecreasingAtTop.exists_uniform_sub_ge_Icc`) via Egorov's theorem
  on `[0, δ₀]` and integrates over the shifted subintervals `[λ₁ x, λ₂ x]` and `[x / λ₂, x / λ₁]`
  (`1 < λ₁ < λ₂`).
* **Theorem 1 (`\label{theo:AL_p-sdi}`, lines 740–757)**: The statement holds unconditionally as
  stated. In the proof, lines 753–755 replace `u` by `u - ℓ` to reduce to `ℓ = 0` and then invoke
  Lemma 1, which requires `u - ℓ ≥ 0` on `[0, +∞)` (whereas
  assuming `u ≥ 0` and `ℓ > 0` allows `u(x) - ℓ < 0`, `cesaroMean (u - ℓ) (1 / t) < 0`, and
  `exp 1 * abelLaplaceMean (u - ℓ) t < cesaroMean (u - ℓ) (1 / t)`, as witnessed by
  `Papers.arxiv_2404_13019.exists_isSlowlyDecreasingAtTop_shift_violates_cutoff_bound`). We prove
  the `abelLaplaceMean u t → ℓ` to `cesaroMean u x → ℓ` step unconditionally for `u ≥ 0` via the
  continuous Hardy–Littlewood–Karamata polynomial-squeeze theorem
  (`Asymptotics.IsSlowlyVarying.tendsto_integral_div_of_tendsto_laplace`) and then apply Lemma 2
  (`tendsto_of_tendsto_cesaroMean_of_isSlowlyDecreasingAtTop`).
-/

public section

namespace Papers.arxiv_2404_13019

open Asymptotics Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Continuous Cesàro mean -/

/-- The continuous Cesàro mean of `u : ℝ → ℝ` on `[0, x]`, equal to `(1 / x) * ∫ s in 0..x, u s`
for `x ≠ 0` and `0` at `x = 0`. -/
noncomputable def cesaroMean (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x = 0 then 0 else (1 / x) * ∫ s in (0 : ℝ)..x, u s

/-- Definitional expansion of `cesaroMean`. -/
theorem cesaroMean_def (u : ℝ → ℝ) (x : ℝ) :
    cesaroMean u x = if x = 0 then 0 else (1 / x) * ∫ s in (0 : ℝ)..x, u s := by rfl

/-- Evaluating `cesaroMean u` at `0` gives `0`. -/
@[simp, grind =]
theorem cesaroMean_zero (u : ℝ → ℝ) : cesaroMean u 0 = 0 := by simp [cesaroMean_def]

/-- Formula for `cesaroMean u x` when `x ≠ 0`. -/
theorem cesaroMean_of_ne_zero (u : ℝ → ℝ) {x : ℝ} (hx : x ≠ 0) :
    cesaroMean u x = (1 / x) * ∫ s in (0 : ℝ)..x, u s := by rw [cesaroMean_def, ite_eq_right hx]

/-- Unit-interval rescaling of the Cesàro mean: for `x > 0`,
`cesaroMean u x = ∫ t in 0..1, u (x * t)`. -/
theorem cesaroMean_eq_integral_Icc_zero_one (u : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    cesaroMean u x = ∫ t in (0 : ℝ)..1, u (x * t) := by
  rw [cesaroMean_of_ne_zero u hx.ne', intervalIntegral.integral_comp_mul_left _ hx.ne']
  simp [one_div]

/-- Subtracting a constant `ℓ` from a locally integrable function shifts its Cesàro mean by `-ℓ`
for every `x > 0`. -/
theorem cesaroMean_sub_const {u : ℝ → ℝ}
    (hloc : LocallyIntegrableOn u (Ici 0) volume) (ℓ : ℝ) {x : ℝ} (hx : 0 < x) :
    cesaroMean (fun s ↦ u s - ℓ) x = cesaroMean u x - ℓ := by
  have hu : IntervalIntegrable u volume 0 x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx.le]
    exact hloc.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc
  rw [cesaroMean_of_ne_zero _ hx.ne', cesaroMean_of_ne_zero _ hx.ne',
    intervalIntegral.integral_sub hu intervalIntegrable_const, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, mul_sub]
  congr 1; field_simp [hx.ne']

/-! ### 2. Abel–Laplace mean and unitary kernel -/

/-- The Abel–Laplace mean `t * ∫ x in (0, +∞), u x * exp (-t * x)` of `u : ℝ → ℝ` at parameter
`t : ℝ`. -/
noncomputable def abelLaplaceMean (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  t * ∫ x in Ioi (0 : ℝ), u x * Real.exp (-t * x)

/-- Definitional expansion of `abelLaplaceMean`. -/
theorem abelLaplaceMean_def (u : ℝ → ℝ) (t : ℝ) :
    abelLaplaceMean u t = t * ∫ x in Ioi (0 : ℝ), u x * Real.exp (-t * x) := by rfl

/-- Evaluating `abelLaplaceMean u` at `0` gives `0`. -/
@[simp, grind =]
theorem abelLaplaceMean_zero (u : ℝ → ℝ) : abelLaplaceMean u 0 = 0 := by simp [abelLaplaceMean_def]

/-- Unitary normalization of the Abel–Laplace kernel: for every `t > 0`,
`t * ∫ x in (0, +∞), exp (-t * x) = 1`. -/
theorem mul_integral_exp_neg_mul_Ioi_eq_one {t : ℝ} (ht : 0 < t) :
    t * ∫ x in Ioi (0 : ℝ), Real.exp (-t * x) = 1 := by
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr ht) 0, mul_zero, Real.exp_zero]; field_simp [ht.ne']

/-- Subtracting a constant `ℓ` shifts `abelLaplaceMean u t` by `-ℓ` whenever `t > 0` and
`x ↦ u x * exp (-t * x)` is integrable on `(0, +∞)`. -/
theorem abelLaplaceMean_sub_const {u : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hint : IntegrableOn (fun x ↦ u x * Real.exp (-t * x)) (Ioi 0) volume) (ℓ : ℝ) :
    abelLaplaceMean (fun x ↦ u x - ℓ) t = abelLaplaceMean u t - ℓ := by
  have hexp : IntegrableOn (fun x ↦ Real.exp (-t * x)) (Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ht) 0
  have hsub : (fun x ↦ (u x - ℓ) * Real.exp (-t * x)) =
      fun x ↦ u x * Real.exp (-t * x) - ℓ * Real.exp (-t * x) := funext fun _ ↦ sub_mul _ _ _
  rw [abelLaplaceMean_def, abelLaplaceMean_def, hsub, integral_sub hint (hexp.const_mul ℓ),
    integral_const_mul, mul_sub, ← mul_assoc, mul_comm t ℓ, mul_assoc,
    mul_integral_exp_neg_mul_Ioi_eq_one ht, mul_one]

/-- When `x ↦ u x * exp (-t * x)` is integrable on `(0, +∞)`, the truncated Laplace means
`t * ∫ x in 0..X, u x * exp (-t * x)` converge to `abelLaplaceMean u t` as `X → +∞`. -/
theorem tendsto_mul_intervalIntegral_exp_neg_mul {u : ℝ → ℝ} {t : ℝ}
    (hint : IntegrableOn (fun x ↦ u x * Real.exp (-t * x)) (Ioi 0) volume) :
    Tendsto (fun X : ℝ ↦ t * ∫ x in (0 : ℝ)..X, u x * Real.exp (-t * x)) atTop
      (𝓝 (abelLaplaceMean u t)) := by
  rw [abelLaplaceMean_def]
  exact (intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id).const_mul t

/-- For a nonnegative locally integrable function `u` on `[0, +∞)` and `t > 0`, Lebesgue
integrability of `x ↦ u x * exp (-t * x)` on `(0, +∞)` is equivalent to convergence of the
improper truncated integrals `t * ∫ x in 0..X, u x * exp (-t * x)` as `X → +∞`. -/
theorem integrableOn_mul_exp_neg_iff_exists_tendsto {u : ℝ → ℝ}
    (hloc : LocallyIntegrableOn u (Ici 0) volume) (hnonneg : ∀ x ≥ 0, 0 ≤ u x) {t : ℝ}
    (ht : 0 < t) :
    IntegrableOn (fun x ↦ u x * Real.exp (-t * x)) (Ioi 0) volume ↔
      ∃ I : ℝ, Tendsto (fun X : ℝ ↦ t * ∫ x in (0 : ℝ)..X, u x * Real.exp (-t * x)) atTop
        (𝓝 I) := by
  refine ⟨fun hint ↦ ⟨abelLaplaceMean u t, tendsto_mul_intervalIntegral_exp_neg_mul hint⟩, ?_⟩
  rintro ⟨I, hI⟩
  have hloc_prod : LocallyIntegrableOn (fun x ↦ u x * Real.exp (-t * x)) (Ici 0) volume :=
    hloc.mul_continuousOn (by fun_prop) isClosed_Ici.isLocallyClosed
  have hfi : ∀ X : ℝ, IntegrableOn (fun x ↦ u x * Real.exp (-t * x)) (Ioc 0 X) volume := fun X ↦ by
    rcases le_or_gt X 0 with hX | hX
    · simp [Ioc_eq_empty_of_le hX]
    · exact (hloc_prod.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).mono_set
        Ioc_subset_Icc_self
  have hnorm : Tendsto (fun X : ℝ ↦ ∫ x in (0 : ℝ)..X, ‖u x * Real.exp (-t * x)‖) atTop
      (𝓝 (I / t)) := by
    refine (hI.div_const t).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
    rw [mul_div_cancel_left₀ _ ht.ne']
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hX] at hx
    exact (Real.norm_of_nonneg (mul_nonneg (hnonneg x hx.1) (Real.exp_nonneg _))).symm
  exact integrableOn_Ioi_of_intervalIntegral_norm_tendsto (I / t) 0 hfi tendsto_id hnorm

/-! ### 3. Cutoff kernel and nonnegativity Tauberian lemma -/

/-- The Laplace cutoff kernel equal to `1 / x` for `x ≥ e⁻¹` and `0` otherwise. -/
noncomputable def laplaceCutoffKernel (x : ℝ) : ℝ :=
  if (Real.exp 1)⁻¹ ≤ x then 1 / x else 0

/-- Definitional expansion of `laplaceCutoffKernel`. -/
theorem laplaceCutoffKernel_def (x : ℝ) :
    laplaceCutoffKernel x = if (Real.exp 1)⁻¹ ≤ x then 1 / x else 0 := by rfl

/-- Evaluating `laplaceCutoffKernel` at `0` gives `0`. -/
@[simp, grind =]
theorem laplaceCutoffKernel_zero : laplaceCutoffKernel 0 = 0 := by
  rw [laplaceCutoffKernel_def, ite_eq_right (not_le_of_gt (inv_pos.mpr (Real.exp_pos 1)))]

/-- `laplaceCutoffKernel x` is nonnegative for every `x : ℝ`. -/
theorem laplaceCutoffKernel_nonneg (x : ℝ) : 0 ≤ laplaceCutoffKernel x := by
  rw [laplaceCutoffKernel_def]
  split_ifs with hx
  · exact one_div_nonneg.mpr ((inv_pos.mpr (Real.exp_pos 1)).le.trans hx)
  · exact le_rfl

/-- `laplaceCutoffKernel x` is bounded above by `exp 1` for every `x : ℝ`. -/
theorem laplaceCutoffKernel_le_exp_one (x : ℝ) : laplaceCutoffKernel x ≤ Real.exp 1 := by
  rw [laplaceCutoffKernel_def]
  split_ifs with hx
  · simpa [one_div] using inv_anti₀ (inv_pos.mpr (Real.exp_pos 1)) hx
  · exact (Real.exp_pos 1).le

/-- On `[0, 1 / t]` (`t > 0`), multiplying `exp (-t * x)` by `laplaceCutoffKernel (exp (-t * x))`
gives `1`. -/
theorem exp_mul_laplaceCutoffKernel_of_le {t x : ℝ} (ht : 0 < t) (hx : x ≤ 1 / t) :
    Real.exp (-t * x) * laplaceCutoffKernel (Real.exp (-t * x)) = 1 := by
  have htx : -1 ≤ -t * x := by
    have := mul_le_mul_of_nonneg_left hx ht.le
    rw [mul_one_div_cancel ht.ne'] at this; linarith
  have hexp_ge : (Real.exp 1)⁻¹ ≤ Real.exp (-t * x) := by
    rw [← Real.exp_neg]; exact Real.exp_le_exp.mpr htx
  rw [laplaceCutoffKernel_def, ite_eq_left hexp_ge, mul_one_div_cancel (Real.exp_pos _).ne']

/-- Beyond `1 / t` (`t > 0`), `laplaceCutoffKernel (exp (-t * x))` vanishes. -/
theorem laplaceCutoffKernel_exp_of_gt {t x : ℝ} (ht : 0 < t) (hx : 1 / t < x) :
    laplaceCutoffKernel (Real.exp (-t * x)) = 0 := by
  have htx : -t * x < -1 := by
    have := mul_lt_mul_of_pos_left hx ht
    rw [mul_one_div_cancel ht.ne'] at this; linarith
  have hexp_lt : Real.exp (-t * x) < (Real.exp 1)⁻¹ := by
    rw [← Real.exp_neg]; exact Real.exp_lt_exp.mpr htx
  rw [laplaceCutoffKernel_def, ite_eq_right (not_le_of_gt hexp_lt)]

/-- Truncation bound comparing the Cesàro mean at `1 / t` with the Abel–Laplace mean at `t` for a
nonnegative integrand: `cesaroMean u (1 / t) ≤ exp 1 * abelLaplaceMean u t`. -/
theorem cesaroMean_inv_le_exp_one_mul_abelLaplaceMean {u : ℝ → ℝ}
    (hnonneg : ∀ x ≥ 0, 0 ≤ u x) {t : ℝ} (ht : 0 < t)
    (hint : IntegrableOn (fun x ↦ u x * Real.exp (-t * x)) (Ioi 0) volume) :
    cesaroMean u (1 / t) ≤ Real.exp 1 * abelLaplaceMean u t := by
  have ht_inv : 0 < 1 / t := one_div_pos.mpr ht
  have hsub : Ioc 0 (1 / t) ⊆ Ioi (0 : ℝ) := Ioc_subset_Ioi_self
  have hint_exp : IntegrableOn (fun x ↦ Real.exp 1 * (u x * Real.exp (-t * x))) (Ioi 0) volume :=
    hint.const_mul (Real.exp 1)
  have hint_sub : IntegrableOn (fun x ↦ Real.exp 1 * (u x * Real.exp (-t * x)))
      (Ioc 0 (1 / t)) volume := hint_exp.mono_set hsub
  have hu_le : ∀ x ∈ Ioc 0 (1 / t), u x ≤ Real.exp 1 * (u x * Real.exp (-t * x)) := fun x hx ↦ by
    have hux : 0 ≤ u x := hnonneg x hx.1.le
    calc u x = u x * (Real.exp (-t * x) * laplaceCutoffKernel (Real.exp (-t * x))) := by
          rw [exp_mul_laplaceCutoffKernel_of_le ht hx.2, mul_one]
      _ = laplaceCutoffKernel (Real.exp (-t * x)) * (u x * Real.exp (-t * x)) := by ring
      _ ≤ Real.exp 1 * (u x * Real.exp (-t * x)) :=
          mul_le_mul_of_nonneg_right (laplaceCutoffKernel_le_exp_one _)
            (mul_nonneg hux (Real.exp_nonneg _))
  have hu_int : IntegrableOn u (Ioc 0 (1 / t)) volume := by
    refine hint_sub.mono' ?_ ?_
    · have h_eq : EqOn (fun x ↦ u x * Real.exp (-t * x) * Real.exp (t * x)) u
          (Ioc 0 (1 / t)) := fun x _ ↦ by
        change u x * Real.exp (-t * x) * Real.exp (t * x) = u x
        rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
      exact ((hint.mono_set hsub).aestronglyMeasurable.mul
        (Continuous.aestronglyMeasurable (by fun_prop))).congr
        (ae_restrict_of_forall_mem measurableSet_Ioc h_eq)
    · exact ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
        (Real.norm_of_nonneg (hnonneg x hx.1.le)).trans_le (hu_le x hx)
  have hint_bound : ∫ x in Ioc 0 (1 / t), u x ≤
      Real.exp 1 * ∫ x in Ioi (0 : ℝ), u x * Real.exp (-t * x) := by
    rw [← integral_const_mul]
    exact (setIntegral_mono_on hu_int hint_sub measurableSet_Ioc hu_le).trans
      (setIntegral_mono_set hint_exp
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
          mul_nonneg (Real.exp_pos 1).le (mul_nonneg (hnonneg x hx.le) (Real.exp_nonneg _)))
        hsub.eventuallySubset)
  rw [cesaroMean_of_ne_zero u ht_inv.ne', one_div_one_div,
    intervalIntegral.integral_of_le ht_inv.le, abelLaplaceMean_def]
  calc t * ∫ x in Ioc 0 (1 / t), u x
      ≤ t * (Real.exp 1 * ∫ x in Ioi (0 : ℝ), u x * Real.exp (-t * x)) :=
        mul_le_mul_of_nonneg_left hint_bound ht.le
    _ = Real.exp 1 * (t * ∫ x in Ioi (0 : ℝ), u x * Real.exp (-t * x)) := by ring

/-- Tauberian implication from Abel–Laplace convergence to `0` at `0⁺` to Cesàro convergence to `0`
at `+∞` for nonnegative functions. -/
theorem tendsto_cesaroMean_zero_of_abelLaplaceMean_zero {u : ℝ → ℝ}
    (hnonneg : ∀ x ≥ 0, 0 ≤ u x)
    (hint : ∀ t > 0, IntegrableOn (fun x ↦ u x * Real.exp (-t * x)) (Ioi 0) volume)
    (hlim : Tendsto (abelLaplaceMean u) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (cesaroMean u) atTop (𝓝 0) := by
  have hupper : Tendsto (fun x : ℝ ↦ Real.exp 1 * abelLaplaceMean u (1 / x)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ 1 / x) atTop (𝓝[>] 0) := by
      simpa [one_div] using tendsto_inv_atTop_nhdsGT_zero
    simpa using (hlim.comp h1).const_mul (Real.exp 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [cesaroMean_of_ne_zero u hx.ne']
    exact mul_nonneg (one_div_nonneg.mpr hx.le)
      (intervalIntegral.integral_nonneg hx.le fun s hs ↦ hnonneg s hs.1)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hinv : 0 < 1 / x := one_div_pos.mpr hx
    have h := cesaroMean_inv_le_exp_one_mul_abelLaplaceMean hnonneg hinv (hint (1 / x) hinv)
    rwa [one_div_one_div] at h

/-! ### 3b. Sharpness witness for nonnegativity in the cutoff Tauberian lemma -/

private noncomputable def oscAntideriv (t x : ℝ) : ℝ :=
  Real.exp (-t * x) *
    (((-t * x) * (t ^ 2 + 1) - (t ^ 2 - 1)) * Real.cos x +
      (x * (t ^ 2 + 1) + 2 * t) * Real.sin x) / (t ^ 2 + 1) ^ 2

private lemma hasDerivAt_oscAntideriv (t x : ℝ) :
    HasDerivAt (oscAntideriv t) (x * Real.cos x * Real.exp (-t * x)) x := by
  have hd_exp : HasDerivAt (fun y : ℝ ↦ Real.exp (-t * y)) (-t * Real.exp (-t * x)) x :=
    ((Real.hasDerivAt_exp (-t * x)).comp x ((hasDerivAt_id x).const_mul (-t))).congr_deriv (by ring)
  have hd_lin1 : HasDerivAt (fun y : ℝ ↦ (-t * y) * (t ^ 2 + 1) - (t ^ 2 - 1))
      ((-t) * (t ^ 2 + 1)) x := by
    simpa using (((hasDerivAt_id x).const_mul (-t)).mul_const (t ^ 2 + 1)).sub_const (t ^ 2 - 1)
  have hd_lin2 : HasDerivAt (fun y : ℝ ↦ y * (t ^ 2 + 1) + 2 * t) (t ^ 2 + 1) x := by
    simpa using ((hasDerivAt_id x).mul_const (t ^ 2 + 1)).add_const (2 * t)
  have hd_trig : HasDerivAt
      (fun y : ℝ ↦ ((-t * y) * (t ^ 2 + 1) - (t ^ 2 - 1)) * Real.cos y +
        (y * (t ^ 2 + 1) + 2 * t) * Real.sin y)
      (((-t) * (t ^ 2 + 1)) * Real.cos x +
        ((-t * x) * (t ^ 2 + 1) - (t ^ 2 - 1)) * (-Real.sin x) +
        ((t ^ 2 + 1) * Real.sin x + (x * (t ^ 2 + 1) + 2 * t) * Real.cos x)) x :=
    (hd_lin1.mul (Real.hasDerivAt_cos x)).add (hd_lin2.mul (Real.hasDerivAt_sin x))
  have ht_ne : (t ^ 2 + 1) ^ 2 ≠ 0 := by positivity
  refine ((hd_exp.mul hd_trig).div_const ((t ^ 2 + 1) ^ 2)).congr_deriv ?_
  field_simp [ht_ne]; ring

private lemma tendsto_mul_exp_neg_atTop {t : ℝ} (ht : 0 < t) :
    Tendsto (fun x : ℝ ↦ x * Real.exp (-t * x)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ ↦ y * Real.exp (-y)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hcomp := (h1.comp (Filter.tendsto_id.const_mul_atTop ht)).div_const t
  rw [zero_div] at hcomp
  exact hcomp.congr fun x ↦ by
    change (t * x * Real.exp (-(t * x))) / t = x * Real.exp (-t * x)
    rw [neg_mul]; field_simp [ht.ne']

private lemma tendsto_oscAntideriv_atTop {t : ℝ} (ht : 0 < t) :
    Tendsto (oscAntideriv t) atTop (𝓝 0) := by
  have hexp0 : Tendsto (fun x : ℝ ↦ Real.exp (-t * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ht))
  have hbound : Tendsto
      (fun x : ℝ ↦ ((t + 1) * (t ^ 2 + 1) * (x * Real.exp (-t * x)) +
        (t ^ 2 + 1 + 2 * t) * Real.exp (-t * x)) / (t ^ 2 + 1) ^ 2) atTop (𝓝 0) := by
    simpa using (((tendsto_mul_exp_neg_atTop ht).const_mul ((t + 1) * (t ^ 2 + 1))).add
      (hexp0.const_mul (t ^ 2 + 1 + 2 * t))).div_const ((t ^ 2 + 1) ^ 2)
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [Real.norm_eq_abs, oscAntideriv, abs_div, abs_mul,
    abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity : 0 < (t ^ 2 + 1) ^ 2)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hcos : |((-t * x) * (t ^ 2 + 1) - (t ^ 2 - 1)) * Real.cos x| ≤
      t * x * (t ^ 2 + 1) + (t ^ 2 + 1) := by
    rw [abs_mul]; refine (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one x) (abs_nonneg _)).trans ?_
    rw [mul_one]; refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_neg, abs_of_pos ht, abs_of_nonneg hx, abs_of_pos (by positivity)]
    · exact (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg t), abs_one])
  have hsin : |(x * (t ^ 2 + 1) + 2 * t) * Real.sin x| ≤ x * (t ^ 2 + 1) + 2 * t := by
    rw [abs_mul]; refine (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one x) (abs_nonneg _)).trans ?_
    rw [mul_one, abs_of_nonneg (by positivity)]
  calc Real.exp (-t * x) *
        |((-t * x) * (t ^ 2 + 1) - (t ^ 2 - 1)) * Real.cos x +
          (x * (t ^ 2 + 1) + 2 * t) * Real.sin x|
      ≤ Real.exp (-t * x) * ((t * x * (t ^ 2 + 1) + (t ^ 2 + 1)) + (x * (t ^ 2 + 1) + 2 * t)) :=
        mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hcos hsin))
          (Real.exp_nonneg _)
    _ = (t + 1) * (t ^ 2 + 1) * (x * Real.exp (-t * x)) +
          (t ^ 2 + 1 + 2 * t) * Real.exp (-t * x) := by ring

/-- Sign-changing sharpness witness: there exists a continuous locally integrable function
`v : ℝ → ℝ` whose Abel–Laplace integral converges for every `t > 0` with
`abelLaplaceMean v t → 0` as `t → 0⁺`, while `cesaroMean v x` does not converge to `0` as
`x → +∞`. Thus nonnegativity (or a Tauberian lower-oscillation condition) cannot be omitted in
`tendsto_cesaroMean_zero_of_abelLaplaceMean_zero`. -/
theorem exists_continuous_abelLaplaceMean_tendsto_zero_not_cesaroMean :
    ∃ v : ℝ → ℝ,
      Continuous v ∧
      LocallyIntegrableOn v (Ici 0) volume ∧
      (∀ t > 0, IntegrableOn (fun x ↦ v x * Real.exp (-t * x)) (Ioi 0) volume) ∧
      Tendsto (abelLaplaceMean v) (𝓝[>] 0) (𝓝 0) ∧
      ¬ Tendsto (cesaroMean v) atTop (𝓝 0) := by
  let v : ℝ → ℝ := fun x ↦ x * Real.cos x
  have hv_cont : Continuous v := by fun_prop
  have hv_int : ∀ t > 0, IntegrableOn (fun x ↦ v x * Real.exp (-t * x)) (Ioi 0) volume := by
    intro t ht
    have hdom : IntegrableOn (fun x : ℝ ↦ x * Real.exp (-t * x)) (Ioi 0) volume := by
      have hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ -((t * y + 1) * Real.exp (-t * y)) / t ^ 2)
          (x * Real.exp (-t * x)) x := fun x ↦ by
        have hd_exp : HasDerivAt (fun y : ℝ ↦ Real.exp (-t * y)) (-t * Real.exp (-t * x)) x :=
          ((Real.hasDerivAt_exp (-t * x)).comp x
            ((hasDerivAt_id x).const_mul (-t))).congr_deriv (by ring)
        have hd_lin : HasDerivAt (fun y : ℝ ↦ t * y + 1) t x := by
          simpa using ((hasDerivAt_id x).const_mul t).add_const 1
        exact ((hd_lin.mul hd_exp).neg.div_const (t ^ 2)).congr_deriv (by field_simp [ht.ne']; ring)
      have hlim_antideriv : Tendsto
          (fun y : ℝ ↦ -((t * y + 1) * Real.exp (-t * y)) / t ^ 2) atTop (𝓝 0) := by
        have hexp0 : Tendsto (fun y : ℝ ↦ Real.exp (-t * y)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp
            (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ht))
        have hdiv := (((tendsto_mul_exp_neg_atTop ht).const_mul t).add hexp0).neg.div_const (t ^ 2)
        rw [show -((t * (0 : ℝ) + 0)) / t ^ 2 = 0 by ring] at hdiv
        exact hdiv.congr fun y ↦ by ring
      exact integrableOn_Ioi_deriv_of_nonneg (hd 0).continuousAt.continuousWithinAt
        (fun x _ ↦ hd x) (fun x hx ↦ mul_nonneg hx.le (Real.exp_nonneg _)) hlim_antideriv
    refine hdom.mono' ((hv_cont.mul (by fun_prop)).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hx, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hx.le (Real.abs_cos_le_one x)) (Real.exp_nonneg _))
  refine ⟨v, hv_cont, hv_cont.locallyIntegrable.locallyIntegrableOn _, hv_int, ?_, ?_⟩
  · have h_eval : ∀ t > 0, abelLaplaceMean v t = t * (t ^ 2 - 1) / (t ^ 2 + 1) ^ 2 := fun t ht ↦ by
      have hint_val := integral_Ioi_of_hasDerivAt_of_tendsto'
        (fun x _ ↦ hasDerivAt_oscAntideriv t x) (hv_int t ht) (tendsto_oscAntideriv_atTop ht)
      have h0 : oscAntideriv t 0 = -(t ^ 2 - 1) / (t ^ 2 + 1) ^ 2 := by simp [oscAntideriv]
      rw [abelLaplaceMean_def]
      change t * ∫ x in Ioi (0 : ℝ), x * Real.cos x * Real.exp (-t * x) = _
      rw [hint_val, h0]; ring
    have hc : ContinuousAt (fun t : ℝ ↦ t * (t ^ 2 - 1) / (t ^ 2 + 1) ^ 2) 0 := by
      fun_prop (disch := positivity)
    have hrat : Tendsto (fun t : ℝ ↦ t * (t ^ 2 - 1) / (t ^ 2 + 1) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact hrat.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht using (h_eval t ht).symm)
  · intro hces
    let xseq : ℕ → ℝ := fun k ↦ 2 * Real.pi * (k : ℝ) + Real.pi / 2
    have hx_top : Tendsto xseq atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos two_pos Real.pi_pos)).atTop_add
        tendsto_const_nhds
    have h_antideriv : ∀ s : ℝ, HasDerivAt (fun y ↦ y * Real.sin y + Real.cos y) (v s) s :=
      fun s ↦ (((hasDerivAt_id s).mul (Real.hasDerivAt_sin s)).add
        (Real.hasDerivAt_cos s)).congr_deriv (by dsimp [v]; ring)
    have h_ces_eq : ∀ k : ℕ, cesaroMean v (xseq k) = 1 - 1 / xseq k := fun k ↦ by
      have hxk_pos : 0 < xseq k := by dsimp [xseq]; positivity
      have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := 0) (b := xseq k) (fun s _ ↦ h_antideriv s) (hv_cont.intervalIntegrable _ _)
      have hx_shift : xseq k = Real.pi / 2 + (k : ℝ) * (2 * Real.pi) := by dsimp [xseq]; ring
      rw [cesaroMean_of_ne_zero v hxk_pos.ne', hint_eq, show Real.sin (xseq k) = 1 by
          rw [hx_shift]; simp, show Real.cos (xseq k) = 0 by rw [hx_shift]; simp, Real.cos_zero]
      field_simp [hxk_pos.ne']; ring
    have h1 : Tendsto (fun k : ℕ ↦ cesaroMean v (xseq k)) atTop (𝓝 1) := by
      have h_sub : Tendsto (fun k : ℕ ↦ 1 - 1 / xseq k) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hx_top)
      rw [sub_zero] at h_sub; exact h_sub.congr fun k ↦ (h_ces_eq k).symm
    exact zero_ne_one (tendsto_nhds_unique (hces.comp hx_top) h1)

/-! ### 4. Seneta measure-overlap lemma and Cesàro Tauberian inversion -/

private lemma aemeasurable_comp_exp_of_locallyIntegrableOn {u : ℝ → ℝ}
    (hloc : LocallyIntegrableOn u (Ici 0) volume) :
    AEMeasurable (fun t : ℝ ↦ u (Real.exp t)) volume := by
  have huniv : (univ : Set ℝ) = ⋃ N : ℕ, Ioc (-(N : ℝ)) (N : ℝ) := by
    ext t; simp only [mem_univ, mem_iUnion, mem_Ioc, true_iff]
    obtain ⟨N, hN⟩ := exists_nat_gt |t|
    exact ⟨N, (abs_lt.mp hN).1, (abs_lt.mp hN).2.le⟩
  rw [← Measure.restrict_univ (μ := volume), huniv, aemeasurable_iUnion_iff]
  intro N
  let K : Set ℝ := Icc (Real.exp (-(N : ℝ))) (Real.exp (N : ℝ))
  let fN : ℝ → ℝ := K.indicator (fun v ↦ v⁻¹ * u v)
  have hK_sub : K ⊆ Ici 0 := fun v hv ↦ (Real.exp_pos _).le.trans hv.1
  have hu_K : IntegrableOn u K volume :=
    hloc.integrableOn_compact_subset hK_sub isCompact_Icc
  have hinv_cont : ContinuousOn (fun v : ℝ ↦ v⁻¹) K :=
    ContinuousOn.inv₀ continuousOn_id fun v hv ↦ ((Real.exp_pos _).trans_le hv.1).ne'
  have hfN_K : IntegrableOn (fun v ↦ v⁻¹ * u v) K volume :=
    hu_K.continuousOn_mul hinv_cont isCompact_Icc
  have hfN_Ioi : IntegrableOn fN (Ioi (Real.exp (-(N : ℝ) - 1))) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr hfN_K |>.integrableOn
  have hcomp : IntegrableOn (fun t : ℝ ↦ Real.exp t • fN (Real.exp t))
      (Ioi (-(N : ℝ) - 1)) volume :=
    (integrableOn_comp_exp_Ioi fN (-(N : ℝ) - 1)).mpr hfN_Ioi
  have hsub_Ioc : Ioc (-(N : ℝ)) (N : ℝ) ⊆ Ioi (-(N : ℝ) - 1) := fun t ht ↦
    sub_one_lt (-(N : ℝ)) |>.trans ht.1
  have hae_sub : AEMeasurable (fun t : ℝ ↦ Real.exp t • fN (Real.exp t))
      (volume.restrict (Ioc (-(N : ℝ)) (N : ℝ))) :=
    (hcomp.mono_set hsub_Ioc).aemeasurable
  refine hae_sub.congr (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
  have hmem : Real.exp t ∈ K := ⟨Real.exp_le_exp.mpr ht.1.le, Real.exp_le_exp.mpr ht.2⟩
  dsimp only [fN, smul_eq_mul]
  rw [indicator_of_mem hmem, ← mul_assoc, mul_inv_cancel₀ (Real.exp_pos t).ne', one_mul]

/-- Seneta measure-overlap lemma: if `u : ℝ → ℝ` is locally integrable on `[0, +∞)` and slowly
decreasing at `+∞`, then for every `ε > 0` there exist `1 < lam₁ < lam₂` and `X > 0` such that
`-ε ≤ u s - u x` uniformly for all `x ≥ X` and all `s ∈ [lam₁ * x, lam₂ * x]`. -/
theorem IsSlowlyDecreasingAtTop.exists_uniform_sub_ge_Icc {u : ℝ → ℝ}
    (hloc : LocallyIntegrableOn u (Ici 0) volume)
    (hsdi : IsSlowlyDecreasingAtTop u) {ε : ℝ} (hε : 0 < ε) :
    ∃ lam₁ lam₂ X : ℝ, 1 < lam₁ ∧ lam₁ < lam₂ ∧ 0 < X ∧
      ∀ x ≥ X, ∀ s ∈ Icc (lam₁ * x) (lam₂ * x), -ε ≤ u s - u x := by
  let g : ℝ → ℝ := fun t ↦ u (Real.exp t)
  have hg_aem : AEMeasurable g volume := aemeasurable_comp_exp_of_locallyIntegrableOn hloc
  let g₀ : ℝ → ℝ := hg_aem.mk g
  have hg₀_meas : Measurable g₀ := hg_aem.measurable_mk
  have hg_ae : g =ᵐ[volume] g₀ := hg_aem.ae_eq_mk
  have hev_nhds := hsdi.eventually_sub_ge (ε / 3) (by positivity)
  rw [eventually_nhdsWithin_iff] at hev_nhds
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff.mp hev_nhds
  let δ₀ : ℝ := Real.log (1 + r₀ / 2)
  have h1r : 1 < 1 + r₀ / 2 := by linarith
  have hδ₀_pos : 0 < δ₀ := Real.log_pos h1r
  have h_ptwise : ∀ y ∈ Icc (0 : ℝ) δ₀, ∀ᶠ t : ℝ in atTop, -(ε / 3) ≤ g (t + y) - g t := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
    · filter_upwards with t; simp only [add_zero, sub_self]; linarith
    · have hexp_gt : 1 < Real.exp y := Real.one_lt_exp_iff.mpr hy_pos
      have hexp_le : Real.exp y ≤ 1 + r₀ / 2 := by
        rw [← Real.exp_log (by linarith : 0 < 1 + r₀ / 2)]; exact Real.exp_le_exp.mpr hy.2
      have hdist : dist (Real.exp y) 1 < r₀ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hexp_gt)]; linarith
      filter_upwards [Real.tendsto_exp_atTop.eventually (hr₀ hdist hexp_gt)] with t ht
      dsimp only [g]; rwa [Real.exp_add, mul_comm (Real.exp t) (Real.exp y)]
  let lam₁ : ℝ := Real.exp (δ₀ / 2)
  let lam₂ : ℝ := Real.exp δ₀
  have hlam₁ : 1 < lam₁ := Real.one_lt_exp_iff.mpr (half_pos hδ₀_pos)
  have hlam₁₂ : lam₁ < lam₂ := Real.exp_lt_exp.mpr (half_lt_self hδ₀_pos)
  by_contra! h_contra
  have h_seq : ∀ n : ℕ, ∃ p : ℝ × ℝ, (n : ℝ) ≤ p.1 ∧ p.2 ∈ Icc (δ₀ / 2) δ₀ ∧
      g (p.1 + p.2) - g p.1 < -ε := fun n ↦ by
    obtain ⟨x, hx_ge, s, hs_mem, hs_lt⟩ :=
      h_contra lam₁ lam₂ (Real.exp (n : ℝ)) hlam₁ hlam₁₂ (Real.exp_pos _)
    have hx_pos : 0 < x := (Real.exp_pos _).trans_le hx_ge
    have hs_pos : 0 < s := (mul_pos (zero_lt_one.trans hlam₁) hx_pos).trans_le hs_mem.1
    refine ⟨(Real.log x, Real.log (s / x)), ?_, ?_, ?_⟩
    · exact (Real.log_exp (n : ℝ)).symm.trans_le (Real.log_le_log (Real.exp_pos _) hx_ge)
    · constructor
      · have hle : lam₁ ≤ s / x := (le_div_iff₀ hx_pos).mpr hs_mem.1
        exact (Real.log_exp (δ₀ / 2)).symm.trans_le (Real.log_le_log (Real.exp_pos _) hle)
      · have hle : s / x ≤ lam₂ := (div_le_iff₀ hx_pos).mpr hs_mem.2
        exact (Real.log_le_log (div_pos hs_pos hx_pos) hle).trans (Real.log_exp δ₀).le
    · dsimp only [g]
      rw [Real.exp_add, Real.exp_log hx_pos, Real.exp_log (div_pos hs_pos hx_pos),
        mul_div_cancel₀ _ hx_pos.ne']
      exact hs_lt
  choose p hp_ge hp_mem hp_lt using h_seq
  let tseq : ℕ → ℝ := fun n ↦ (p n).1
  let dseq : ℕ → ℝ := fun n ↦ (p n).2
  let rseq : ℕ → ℝ := fun n ↦ tseq n + dseq n
  have ht_top : Tendsto tseq atTop atTop :=
    tendsto_atTop_mono hp_ge tendsto_natCast_atTop_atTop
  let F₁ : ℕ → ℝ → ℝ := fun n y ↦ max 0 (-(ε / 3) - (g₀ (tseq n + y) - g (tseq n)))
  let F₂ : ℕ → ℝ → ℝ := fun n z ↦ max 0 (-(ε / 3) - (g (rseq n) - g₀ (rseq n - z)))
  have hF₁_sm : ∀ n, StronglyMeasurable (F₁ n) := fun n ↦
    (measurable_const.max (measurable_const.sub
      ((hg₀_meas.comp (measurable_const.add measurable_id)).sub
        measurable_const))).stronglyMeasurable
  have hF₂_sm : ∀ n, StronglyMeasurable (F₂ n) := fun n ↦
    (measurable_const.max (measurable_const.sub
      (measurable_const.sub
        (hg₀_meas.comp (measurable_const.sub measurable_id))))).stronglyMeasurable
  have hae₁ : ∀ᵐ y ∂volume, ∀ n : ℕ, g (tseq n + y) = g₀ (tseq n + y) :=
    ae_all_iff.mpr fun n ↦ (eventually_add_left_iff volume (tseq n)).mpr hg_ae
  have hae₂ : ∀ᵐ z ∂volume, ∀ n : ℕ, g (rseq n - z) = g₀ (rseq n - z) := by
    refine ae_all_iff.mpr fun n ↦ ?_
    have hmp : MeasurePreserving (fun z : ℝ ↦ rseq n - z) volume volume :=
      Measure.measurePreserving_sub_left volume (rseq n)
    exact hmp.quasiMeasurePreserving.ae hg_ae
  have hF₁_lim : ∀ᵐ y ∂volume, y ∈ Icc 0 δ₀ → Tendsto (fun n ↦ F₁ n y) atTop (𝓝 0) := by
    filter_upwards [hae₁] with y hy hy_mem
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht_top.eventually (h_ptwise y hy_mem)] with n hn
    dsimp only [F₁]; rw [← hy n]; exact (max_eq_left (by linarith)).symm
  have hF₂_lim : ∀ᵐ z ∂volume, z ∈ Icc 0 (δ₀ / 2) → Tendsto (fun n ↦ F₂ n z) atTop (𝓝 0) := by
    filter_upwards [hae₂] with z hz hz_mem
    have hr_sub_top : Tendsto (fun n ↦ rseq n - z) atTop atTop :=
      tendsto_atTop_mono (fun n ↦ by dsimp only [rseq]; linarith [(hp_mem n).1, hz_mem.2]) ht_top
    have hz_Icc : z ∈ Icc 0 δ₀ := ⟨hz_mem.1, hz_mem.2.trans (half_le_self hδ₀_pos.le)⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hr_sub_top.eventually (h_ptwise z hz_Icc)] with n hn
    dsimp only [F₂]; rw [← hz n]; rw [sub_add_cancel] at hn; exact (max_eq_left (by linarith)).symm
  have hδ_tol : (0 : ENNReal) < ENNReal.ofReal (δ₀ / 6) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨E₁, _, _, hE₁_le, hE₁_unif⟩ := tendstoUniformlyOn_of_ae_tendsto (μ := volume)
    hF₁_sm stronglyMeasurable_const (s := Icc 0 δ₀) measurableSet_Icc measure_Icc_lt_top.ne
    hF₁_lim hδ_tol
  obtain ⟨E₂, _, _, hE₂_le, hE₂_unif⟩ := tendstoUniformlyOn_of_ae_tendsto (μ := volume)
    hF₂_sm stronglyMeasurable_const (s := Icc 0 (δ₀ / 2)) measurableSet_Icc measure_Icc_lt_top.ne
    hF₂_lim hδ_tol
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp hE₁_unif (ε / 6) (by positivity))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp hE₂_unif (ε / 6) (by positivity))
  let n : ℕ := max N₁ N₂
  let G : Set ℝ := Icc 0 (δ₀ / 2) \ E₂
  let K : Set ℝ := (fun z ↦ dseq n - z) '' G
  have hG_vol : ENNReal.ofReal (δ₀ / 3) ≤ volume G := by
    have h_union : ENNReal.ofReal (δ₀ / 2) ≤ volume G + volume E₂ := by
      have hvol : volume (Icc (0 : ℝ) (δ₀ / 2)) = ENNReal.ofReal (δ₀ / 2) := by
        simp [Real.volume_Icc]
      exact hvol.symm.trans_le
        ((measure_mono fun x hx ↦ (em (x ∈ E₂)).elim Or.inr fun h ↦ Or.inl ⟨hx, h⟩).trans
          (measure_union_le G E₂))
    have hsum : ENNReal.ofReal (δ₀ / 3) + ENNReal.ofReal (δ₀ / 6) = ENNReal.ofReal (δ₀ / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp
      (hsum.trans_le (h_union.trans (add_le_add_right hE₂_le (volume G))))
  have hK_vol : volume K = volume G := by
    have hpre : K = (fun y ↦ dseq n - y) ⁻¹' G := by
      ext y
      simp only [K, mem_image, mem_preimage]
      exact ⟨fun ⟨z, hz, hzy⟩ ↦ by rwa [← hzy, sub_sub_cancel],
        fun hy ↦ ⟨dseq n - y, hy, sub_sub_cancel _ _⟩⟩
    rw [hpre]
    exact (Measure.measurePreserving_sub_left volume (dseq n)).measure_preimage_emb
      (MeasurableEquiv.subLeft (dseq n)).measurableEmbedding G
  have hK_sub : K ⊆ Icc 0 δ₀ := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨by linarith [(hp_mem n).1, hz.1.2], by linarith [(hp_mem n).2, hz.1.1]⟩
  have hKE : (K ∩ (Icc 0 δ₀ \ E₁)).Nonempty := by
    by_contra h_empty; rw [Set.not_nonempty_iff_eq_empty] at h_empty
    have hK_E₁ : K ⊆ E₁ := fun y hyK ↦
      by_contra fun hyE₁ ↦ h_empty.subset ⟨hyK, hK_sub hyK, hyE₁⟩
    have h_le : ENNReal.ofReal (δ₀ / 3) ≤ ENNReal.ofReal (δ₀ / 6) :=
      hG_vol.trans (hK_vol.symm.trans_le ((measure_mono hK_E₁).trans hE₁_le))
    linarith [(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h_le]
  obtain ⟨_, ⟨z, hzG, rfl⟩, hyE⟩ := hKE
  have hb₁ : F₁ n (dseq n - z) < ε / 6 :=
    (le_abs_self _).trans_lt
      (by simpa [Real.dist_eq] using hN₁ n (le_max_left _ _) (dseq n - z) hyE)
  have hb₂ : F₂ n z < ε / 6 :=
    (le_abs_self _).trans_lt
      (by simpa [Real.dist_eq] using hN₂ n (le_max_right _ _) z hzG)
  have h_ineq₁ : -(ε / 3) - (g₀ (tseq n + (dseq n - z)) - g (tseq n)) < ε / 6 :=
    (le_max_right 0 _).trans_lt hb₁
  have h_ineq₂ : -(ε / 3) - (g (rseq n) - g₀ (rseq n - z)) < ε / 6 :=
    (le_max_right 0 _).trans_lt hb₂
  rw [show tseq n + (dseq n - z) = rseq n - z by dsimp only [rseq]; ring] at h_ineq₁
  linarith [hp_lt n]

private lemma intervalIntegrable_of_locallyIntegrableOn_Ici {u : ℝ → ℝ}
    (hloc : LocallyIntegrableOn u (Ici 0) volume) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable u volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  exact hloc.integrableOn_compact_subset (fun s hs ↦ ha.trans hs.1) isCompact_Icc

private lemma tendsto_annulus_cesaroMean_zero {u : ℝ → ℝ}
    (hloc : LocallyIntegrableOn u (Ici 0) volume)
    (hces : Tendsto (cesaroMean u) atTop (𝓝 0))
    {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₁₂ : a₁ < a₂) :
    Tendsto (fun x : ℝ ↦ (1 / ((a₂ - a₁) * x)) * ∫ s in (a₁ * x)..(a₂ * x), u s)
      atTop (𝓝 0) := by
  have ha₂ : 0 < a₂ := ha₁.trans ha₁₂
  have hdiff : 0 < a₂ - a₁ := sub_pos.mpr ha₁₂
  have hlim₁ : Tendsto (fun x : ℝ ↦ (a₂ / (a₂ - a₁)) * cesaroMean u (a₂ * x) -
      (a₁ / (a₂ - a₁)) * cesaroMean u (a₁ * x)) atTop (𝓝 0) := by
    simpa using ((hces.comp (tendsto_id.const_mul_atTop ha₂)).const_mul (a₂ / (a₂ - a₁))).sub
      ((hces.comp (tendsto_id.const_mul_atTop ha₁)).const_mul (a₁ / (a₂ - a₁)))
  refine hlim₁.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have ha₁x : 0 < a₁ * x := mul_pos ha₁ hx
  have ha₂x : 0 < a₂ * x := mul_pos ha₂ hx
  have hu₁ := intervalIntegrable_of_locallyIntegrableOn_Ici hloc le_rfl ha₁x.le
  have hu₁₂ := intervalIntegrable_of_locallyIntegrableOn_Ici hloc ha₁x.le
    (mul_le_mul_of_nonneg_right ha₁₂.le hx.le)
  have hsplit : ∫ s in (a₁ * x)..(a₂ * x), u s =
      (∫ s in (0 : ℝ)..(a₂ * x), u s) - ∫ s in (0 : ℝ)..(a₁ * x), u s := by
    linarith [intervalIntegral.integral_add_adjacent_intervals hu₁ hu₁₂]
  rw [cesaroMean_of_ne_zero u ha₂x.ne', cesaroMean_of_ne_zero u ha₁x.ne', hsplit]
  field_simp [hx.ne', ha₁.ne', ha₂.ne', hdiff.ne']

/-- Cesàro Tauberian inversion for slowly decreasing locally integrable functions: if `u` is
locally integrable on `[0, +∞)`, `IsSlowlyDecreasingAtTop u`, and `cesaroMean u x → ℓ` as
`x → +∞`, then `u x → ℓ` as `x → +∞`. -/
theorem tendsto_of_tendsto_cesaroMean_of_isSlowlyDecreasingAtTop {u : ℝ → ℝ} {ℓ : ℝ}
    (hloc : LocallyIntegrableOn u (Ici 0) volume)
    (hsdi : IsSlowlyDecreasingAtTop u)
    (hces : Tendsto (cesaroMean u) atTop (𝓝 ℓ)) :
    Tendsto u atTop (𝓝 ℓ) := by
  let w : ℝ → ℝ := fun x ↦ u x - ℓ
  have hw_loc : LocallyIntegrableOn w (Ici 0) volume :=
    hloc.sub (locallyIntegrable_const ℓ |>.locallyIntegrableOn _)
  have hw_sdi : IsSlowlyDecreasingAtTop w := (isSlowlyDecreasingAtTop_sub_const ℓ).mpr hsdi
  have hw_ces : Tendsto (cesaroMean w) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ cesaroMean u x - ℓ) atTop (𝓝 0) := by
      simpa using hces.sub_const ℓ
    exact h1.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx using
      (cesaroMean_sub_const hloc ℓ hx).symm)
  suffices hw_tendsto : Tendsto w atTop (𝓝 0) by simpa [w] using hw_tendsto.add_const ℓ
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨lam₁, lam₂, X₀, hlam₁, hlam₁₂, hX₀, hunif⟩ :=
    hw_sdi.exists_uniform_sub_ge_Icc hw_loc (half_pos hε)
  have hlam₁_pos : 0 < lam₁ := zero_lt_one.trans hlam₁
  have hlam₂_pos : 0 < lam₂ := hlam₁_pos.trans hlam₁₂
  have hinv_lt : 1 / lam₂ < 1 / lam₁ := one_div_lt_one_div_of_lt hlam₁_pos hlam₁₂
  have hev_up := (Metric.tendsto_nhds.mp
    (tendsto_annulus_cesaroMean_zero hw_loc hw_ces hlam₁_pos hlam₁₂)) (ε / 2) (half_pos hε)
  have hev_low := (Metric.tendsto_nhds.mp
    (tendsto_annulus_cesaroMean_zero hw_loc hw_ces (one_div_pos.mpr hlam₂_pos) hinv_lt))
    (ε / 2) (half_pos hε)
  filter_upwards [eventually_ge_atTop (lam₂ * X₀), hev_up, hev_low] with x hx hup hlow
  have hx_ge_X₀ : X₀ ≤ x := by
    linarith [mul_le_mul_of_nonneg_right (hlam₁.trans hlam₁₂).le hX₀.le]
  have hx_pos : 0 < x := hX₀.trans_le hx_ge_X₀
  have hw_upper : w x < ε := by
    have hlen_pos : 0 < (lam₂ - lam₁) * x := mul_pos (sub_pos.mpr hlam₁₂) hx_pos
    have hw_int := intervalIntegrable_of_locallyIntegrableOn_Ici hw_loc
      (mul_pos hlam₁_pos hx_pos).le (mul_le_mul_of_nonneg_right hlam₁₂.le hx_pos.le)
    have hmono : ∫ s in (lam₁ * x)..(lam₂ * x), (w x - ε / 2) ≤
        ∫ s in (lam₁ * x)..(lam₂ * x), w s :=
      intervalIntegral.integral_mono_on (mul_le_mul_of_nonneg_right hlam₁₂.le hx_pos.le)
        intervalIntegrable_const hw_int fun s hs ↦ by linarith [hunif x hx_ge_X₀ s hs]
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show lam₂ * x - lam₁ * x = (lam₂ - lam₁) * x by ring] at hmono
    have hm := mul_le_mul_of_nonneg_left hmono (one_div_nonneg.mpr hlen_pos.le)
    rw [← mul_assoc, one_div_mul_cancel hlen_pos.ne', one_mul] at hm
    rw [Real.dist_eq, sub_zero] at hup; linarith [(abs_lt.mp hup).2]
  have hw_lower : -ε < w x := by
    let b₁ : ℝ := 1 / lam₂
    let b₂ : ℝ := 1 / lam₁
    have hlen_pos : 0 < (b₂ - b₁) * x := mul_pos (sub_pos.mpr hinv_lt) hx_pos
    have hb₁x_ge : X₀ ≤ b₁ * x := by
      dsimp only [b₁]; rwa [one_div_mul_eq_div, le_div_iff₀ hlam₂_pos, mul_comm]
    have hw_int := intervalIntegrable_of_locallyIntegrableOn_Ici hw_loc
      (hX₀.le.trans hb₁x_ge) (mul_le_mul_of_nonneg_right hinv_lt.le hx_pos.le)
    have hmono : ∫ s in (b₁ * x)..(b₂ * x), w s ≤
        ∫ s in (b₁ * x)..(b₂ * x), (w x + ε / 2) := by
      refine intervalIntegral.integral_mono_on (mul_le_mul_of_nonneg_right hinv_lt.le hx_pos.le)
        hw_int intervalIntegrable_const fun s hs ↦ ?_
      have hx_mem : x ∈ Icc (lam₁ * s) (lam₂ * s) := ⟨by
        have hm := mul_le_mul_of_nonneg_left hs.2 hlam₁_pos.le
        rwa [← mul_assoc, mul_one_div_cancel hlam₁_pos.ne', one_mul] at hm, by
        have hm := mul_le_mul_of_nonneg_left hs.1 hlam₂_pos.le
        rwa [← mul_assoc, mul_one_div_cancel hlam₂_pos.ne', one_mul] at hm⟩
      linarith [hunif s (hb₁x_ge.trans hs.1) x hx_mem]
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show b₂ * x - b₁ * x = (b₂ - b₁) * x by ring] at hmono
    have hm := mul_le_mul_of_nonneg_left hmono (one_div_nonneg.mpr hlen_pos.le)
    rw [← mul_assoc, one_div_mul_cancel hlen_pos.ne', one_mul] at hm
    rw [Real.dist_eq, sub_zero] at hlow
    dsimp only [b₁, b₂] at hm
    linarith [(abs_lt.mp hlow).1]
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact ⟨hw_lower, hw_upper⟩

/-- Cesàro Tauberian inversion under Schmidt's uniform slow-decrease condition. -/
theorem tendsto_of_tendsto_cesaroMean_of_isUniformlySlowlyDecreasingAtTop {u : ℝ → ℝ} {ℓ : ℝ}
    (hloc : LocallyIntegrableOn u (Ici 0) volume)
    (hsdi : IsUniformlySlowlyDecreasingAtTop u)
    (hces : Tendsto (cesaroMean u) atTop (𝓝 ℓ)) :
    Tendsto u atTop (𝓝 ℓ) :=
  tendsto_of_tendsto_cesaroMean_of_isSlowlyDecreasingAtTop hloc hsdi.isSlowlyDecreasingAtTop hces

/-! ### 5. Karamata Laplace-to-Cesàro bridge and Abel–Laplace Tauberian theorem -/

/-- Continuous Hardy–Littlewood–Karamata implication from Abel–Laplace convergence `abelLaplaceMean
u t → ℓ` (`t → 0⁺`) to Cesàro convergence `cesaroMean u x → ℓ` (`x → +∞`) for nonnegative locally
integrable functions on `[0, +∞)`. -/
theorem tendsto_cesaroMean_of_tendsto_abelLaplaceMean {u : ℝ → ℝ} {ℓ : ℝ}
    (hloc : LocallyIntegrableOn u (Ici 0) volume)
    (hnonneg : ∀ x ≥ 0, 0 ≤ u x)
    (hint : ∀ t > 0, IntegrableOn (fun x ↦ u x * Real.exp (-t * x)) (Ioi 0) volume)
    (hlim : Tendsto (abelLaplaceMean u) (𝓝[>] 0) (𝓝 ℓ)) :
    Tendsto (cesaroMean u) atTop (𝓝 ℓ) := by
  have hint_comm : ∀ s > 0, IntegrableOn (fun t ↦ Real.exp (-s * t) * u t) (Ioi 0) volume :=
    fun s hs ↦ (hint s hs).congr_fun (fun t _ ↦ mul_comm _ _) measurableSet_Ioi
  have hlim_karamata : Tendsto
      (fun s : ℝ ↦ (∫ t in Ioi 0, Real.exp (-s * t) * u t) / (s ^ (-(1 : ℝ)) * (1 : ℝ)))
      (𝓝[>] 0) (𝓝 ℓ) := by
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [abelLaplaceMean_def, Real.rpow_neg_one, mul_one, div_inv_eq_mul, mul_comm _ s]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ mul_comm _ _
  have hhl := (isSlowlyVarying_const (c := 1) one_pos).tendsto_integral_div_of_tendsto_laplace
    (ρ := 1) (C := ℓ) zero_le_one hloc hint_comm (fun t ht ↦ hnonneg t ht.le) hlim_karamata
  have hgamma : Real.Gamma (1 + 1) = 1 := by simpa using Real.Gamma_nat_eq_factorial 1
  rw [hgamma, div_one] at hhl
  refine hhl.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [cesaroMean_of_ne_zero u hT.ne', Real.rpow_one, mul_one]; ring

/-- Abel–Laplace Tauberian inversion for nonnegative slowly decreasing functions: if `u` is locally
integrable and nonnegative on `[0, +∞)`, slowly decreasing at `+∞`, `x ↦ u x * exp (-t * x)` is
integrable on `(0, +∞)` for every `t > 0`, and `abelLaplaceMean u t → ℓ` as `t → 0⁺`, then
`u x → ℓ` as `x → +∞`. -/
theorem tendsto_of_tendsto_abelLaplaceMean_of_isSlowlyDecreasingAtTop {u : ℝ → ℝ} {ℓ : ℝ}
    (hloc : LocallyIntegrableOn u (Ici 0) volume)
    (hnonneg : ∀ x ≥ 0, 0 ≤ u x)
    (hsdi : IsSlowlyDecreasingAtTop u)
    (hint : ∀ t > 0, IntegrableOn (fun x ↦ u x * Real.exp (-t * x)) (Ioi 0) volume)
    (hlim : Tendsto (abelLaplaceMean u) (𝓝[>] 0) (𝓝 ℓ)) :
    Tendsto u atTop (𝓝 ℓ) :=
  tendsto_of_tendsto_cesaroMean_of_isSlowlyDecreasingAtTop hloc hsdi
    (tendsto_cesaroMean_of_tendsto_abelLaplaceMean hloc hnonneg hint hlim)

/-- Constant-shift sharpness witness: there exist a nonnegative locally integrable function
`u : ℝ → ℝ` on `[0, +∞)` that is both uniformly and pointwise slowly decreasing at `+∞`, together
with `ℓ > 0` and `t > 0`, such that `x ↦ u x * exp (-s * x)` is integrable on `(0, +∞)` for every
`s > 0` and `abelLaplaceMean u s → ℓ` as `s → 0⁺`, yet subtracting `ℓ` makes `u 0 - ℓ < 0`,
`cesaroMean (fun x ↦ u x - ℓ) (1 / t) < 0`, and strictly reverses the cutoff inequality
`cesaroMean (fun x ↦ u x - ℓ) (1 / t) ≤ exp 1 * abelLaplaceMean (fun x ↦ u x - ℓ) t`. -/
theorem exists_isSlowlyDecreasingAtTop_shift_violates_cutoff_bound :
    ∃ (u : ℝ → ℝ) (ℓ t : ℝ),
      LocallyIntegrableOn u (Ici 0) volume ∧
      (∀ x ≥ 0, 0 ≤ u x) ∧
      IsUniformlySlowlyDecreasingAtTop u ∧
      IsSlowlyDecreasingAtTop u ∧
      (∀ s > 0, IntegrableOn (fun x ↦ u x * Real.exp (-s * x)) (Ioi 0) volume) ∧
      Tendsto (abelLaplaceMean u) (𝓝[>] 0) (𝓝 ℓ) ∧
      0 < ℓ ∧
      0 < t ∧
      u 0 - ℓ < 0 ∧
      cesaroMean (fun x ↦ u x - ℓ) (1 / t) < 0 ∧
      Real.exp 1 * abelLaplaceMean (fun x ↦ u x - ℓ) t <
        cesaroMean (fun x ↦ u x - ℓ) (1 / t) := by
  let u : ℝ → ℝ := (Ioi (1 : ℝ)).indicator (fun _ ↦ 1)
  have hu_ind : ∀ s : ℝ, (fun x ↦ u x * Real.exp (-s * x)) =
      (Ioi (1 : ℝ)).indicator (fun x ↦ Real.exp (-s * x)) := fun s ↦ by
    ext x; dsimp only [u]; by_cases hx : x ∈ Ioi (1 : ℝ)
    · rw [indicator_of_mem hx, indicator_of_mem hx, one_mul]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]
  have hu_mono : Monotone u := fun x y hxy ↦ by
    dsimp only [u]; by_cases hx : x ∈ Ioi (1 : ℝ)
    · rw [indicator_of_mem hx, indicator_of_mem (mem_Ioi.mpr ((mem_Ioi.mp hx).trans_le hxy))]
    · rw [indicator_of_notMem hx]; exact indicator_nonneg (fun _ _ ↦ zero_le_one) y
  have hu_loc : LocallyIntegrableOn u (Ici 0) volume :=
    ((locallyIntegrable_const 1).indicator measurableSet_Ioi).locallyIntegrableOn _
  have hu_int : ∀ s > 0, IntegrableOn (fun x ↦ u x * Real.exp (-s * x)) (Ioi 0) volume :=
    fun s hs ↦ by
      rw [hu_ind s]
      exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).indicator measurableSet_Ioi
  have hu_al : ∀ s > 0, abelLaplaceMean u s = Real.exp (-s) := fun s hs ↦ by
    have h_inter : Ioi (0 : ℝ) ∩ Ioi (1 : ℝ) = Ioi 1 :=
      inter_eq_right.mpr fun x hx ↦ mem_Ioi.mpr (zero_lt_one.trans (mem_Ioi.mp hx))
    rw [abelLaplaceMean_def, hu_ind s, setIntegral_indicator measurableSet_Ioi, h_inter,
      integral_exp_mul_Ioi (neg_lt_zero.mpr hs) 1, mul_one]
    field_simp [hs.ne']
  have hu_lim : Tendsto (abelLaplaceMean u) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun s : ℝ ↦ Real.exp (-s)) := by fun_prop
    have h0 : Tendsto (fun s : ℝ ↦ Real.exp (-s)) (𝓝[>] 0) (𝓝 1) := by
      simpa using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
    exact h0.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs using (hu_al s hs).symm)
  have hces_u : cesaroMean u 1 = 0 := by
    have h0 : ∫ x in Ioc (0 : ℝ) 1, u x = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        dsimp only [u]; exact indicator_of_notMem (fun h ↦ not_lt_of_ge hx.2 (mem_Ioi.mp h)) _
    rw [cesaroMean_of_ne_zero u one_ne_zero, intervalIntegral.integral_of_le zero_le_one, h0,
      mul_zero]
  have hces_shift : cesaroMean (fun x ↦ u x - 1) (1 / 1) = -1 := by
    rw [div_self one_ne_zero, cesaroMean_sub_const hu_loc 1 zero_lt_one, hces_u, zero_sub]
  have hal_shift : Real.exp 1 * abelLaplaceMean (fun x ↦ u x - 1) 1 = 1 - Real.exp 1 := by
    rw [abelLaplaceMean_sub_const zero_lt_one (hu_int 1 zero_lt_one) 1, hu_al 1 zero_lt_one,
      mul_sub, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hu0 : u 0 - 1 < 0 := by
    dsimp only [u]
    rw [indicator_of_notMem (fun h ↦ not_lt_of_ge zero_le_one (mem_Ioi.mp h)), zero_sub]
    exact neg_one_lt_zero
  refine ⟨u, 1, 1, hu_loc, fun x _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x,
    isUniformlySlowlyDecreasingAtTop_of_monotone hu_mono,
    isSlowlyDecreasingAtTop_of_monotone hu_mono, hu_int, hu_lim, zero_lt_one, zero_lt_one,
    hu0, by linarith, ?_⟩
  linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]

/-! ### 6. Real Laplace transform and generalized Wiener–Ikehara theorem on the real axis -/

/-- The real-variable Laplace transform `∫ x in (0, +∞), α x * exp (-s * x)` of `α : ℝ → ℝ` at
real parameter `s : ℝ`. -/
noncomputable def realLaplace (α : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), α x * Real.exp (-s * x)

/-- Definitional expansion of `realLaplace`. -/
theorem realLaplace_def (α : ℝ → ℝ) (s : ℝ) :
    realLaplace α s = ∫ x in Ioi (0 : ℝ), α x * Real.exp (-s * x) := by rfl

/-- The real Laplace transform of the zero function `0` vanishes identically. -/
@[simp, grind =]
theorem realLaplace_zero_left (s : ℝ) : realLaplace 0 s = 0 := by simp [realLaplace_def]

/-- Improper-integral limit formula for `realLaplace α s` when `x ↦ α x * exp (-s * x)` is
integrable on `(0, +∞)`. -/
theorem tendsto_intervalIntegral_exp_neg_mul_realLaplace {α : ℝ → ℝ} {s : ℝ}
    (hint : IntegrableOn (fun x ↦ α x * Real.exp (-s * x)) (Ioi 0) volume) :
    Tendsto (fun X : ℝ ↦ ∫ x in (0 : ℝ)..X, α x * Real.exp (-s * x)) atTop
      (𝓝 (realLaplace α s)) := by
  rw [realLaplace_def]
  exact intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id

/-- Boundary-pole reduction: if `realLaplace α s - A / (s - μ) → ℓ` as `s → μ⁺`, then the
exponentially damped function `x ↦ exp (-μ * x) * α x` has Abel–Laplace limit `A` as `t → 0⁺`. -/
theorem tendsto_abelLaplaceMean_exp_neg_mul_of_realLaplace_pole {α : ℝ → ℝ} {μ A ℓ : ℝ}
    (hpole : Tendsto (fun s : ℝ ↦ realLaplace α s - A / (s - μ)) (𝓝[>] μ) (𝓝 ℓ)) :
    Tendsto (abelLaplaceMean (fun x ↦ Real.exp (-μ * x) * α x)) (𝓝[>] 0) (𝓝 A) := by
  have hmap : Tendsto (fun t : ℝ ↦ μ + t) (𝓝[>] 0) (𝓝[>] μ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun t : ℝ ↦ μ + t) := by fun_prop
      simpa using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); exact lt_add_of_pos_right μ ht
  have hcomp := hpole.comp hmap
  have hmul : Tendsto
      (fun t : ℝ ↦ t * (realLaplace α (μ + t) - A / ((μ + t) - μ)) + A)
      (𝓝[>] 0) (𝓝 (0 * ℓ + A)) :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).mul hcomp).add_const A
  rw [zero_mul, zero_add] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have h_sub : (μ + t) - μ = t := by ring
  have h_alg : t * (realLaplace α (μ + t) - A / t) + A = t * realLaplace α (μ + t) := by
    rw [mul_sub, mul_div_cancel₀ _ ht.ne', sub_add_cancel]
  rw [h_sub, h_alg, abelLaplaceMean_def, realLaplace_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  calc α x * Real.exp (-(μ + t) * x)
      = α x * (Real.exp (-μ * x) * Real.exp (-t * x)) := by
          rw [← Real.exp_add]; congr 2; ring
    _ = Real.exp (-μ * x) * α x * Real.exp (-t * x) := by ring

/-- Generalized Wiener–Ikehara theorem on the real axis: if `α : ℝ → ℝ` is locally integrable and
nonnegative on `[0, +∞)`, its Laplace transform `realLaplace α s` converges for all `s > μ` and
satisfies `realLaplace α s - A / (s - μ) → ℓ` as `s → μ⁺`, and `x ↦ exp (-μ * x) * α x` is slowly
decreasing at `+∞`, then `exp (-μ * x) * α x → A` as `x → +∞`. -/
theorem tendsto_exp_neg_mul_of_realLaplace_pole {α : ℝ → ℝ} {μ A ℓ : ℝ}
    (hloc : LocallyIntegrableOn α (Ici 0) volume)
    (hnonneg : ∀ x ≥ 0, 0 ≤ α x)
    (hint : ∀ s > μ, IntegrableOn (fun x ↦ α x * Real.exp (-s * x)) (Ioi 0) volume)
    (hpole : Tendsto (fun s : ℝ ↦ realLaplace α s - A / (s - μ)) (𝓝[>] μ) (𝓝 ℓ))
    (hsdi : IsSlowlyDecreasingAtTop (fun x ↦ Real.exp (-μ * x) * α x)) :
    Tendsto (fun x ↦ Real.exp (-μ * x) * α x) atTop (𝓝 A) := by
  have hφ_loc : LocallyIntegrableOn (fun x ↦ Real.exp (-μ * x) * α x) (Ici 0) volume :=
    hloc.continuousOn_mul (by fun_prop) isClosed_Ici.isLocallyClosed
  have hφ_nonneg : ∀ x ≥ 0, 0 ≤ Real.exp (-μ * x) * α x := fun x hx ↦
    mul_nonneg (Real.exp_nonneg _) (hnonneg x hx)
  have hφ_int : ∀ t > 0, IntegrableOn
      (fun x ↦ (Real.exp (-μ * x) * α x) * Real.exp (-t * x)) (Ioi 0) volume := fun t ht ↦ by
    refine (hint (μ + t) (by linarith)).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    calc α x * Real.exp (-(μ + t) * x)
        = α x * (Real.exp (-μ * x) * Real.exp (-t * x)) := by
            rw [← Real.exp_add]; congr 2; ring
      _ = Real.exp (-μ * x) * α x * Real.exp (-t * x) := by ring
  exact tendsto_of_tendsto_abelLaplaceMean_of_isSlowlyDecreasingAtTop hφ_loc hφ_nonneg hsdi hφ_int
    (tendsto_abelLaplaceMean_exp_neg_mul_of_realLaplace_pole hpole)

/-- Asymptotic-equivalence form of the real-axis Wiener–Ikehara theorem when the residue `A` is
nonzero: under the hypotheses of `tendsto_exp_neg_mul_of_realLaplace_pole` and `A ≠ 0`,
`α ~[atTop] fun x ↦ A * exp (μ * x)`. -/
theorem isEquivalent_of_realLaplace_pole {α : ℝ → ℝ} {μ A ℓ : ℝ}
    (hloc : LocallyIntegrableOn α (Ici 0) volume)
    (hnonneg : ∀ x ≥ 0, 0 ≤ α x)
    (hint : ∀ s > μ, IntegrableOn (fun x ↦ α x * Real.exp (-s * x)) (Ioi 0) volume)
    (hpole : Tendsto (fun s : ℝ ↦ realLaplace α s - A / (s - μ)) (𝓝[>] μ) (𝓝 ℓ))
    (hsdi : IsSlowlyDecreasingAtTop (fun x ↦ Real.exp (-μ * x) * α x))
    (hA : A ≠ 0) :
    α ~[atTop] (fun x ↦ A * Real.exp (μ * x)) := by
  have hlim := tendsto_exp_neg_mul_of_realLaplace_pole hloc hnonneg hint hpole hsdi
  refine isEquivalent_of_tendsto_one ?_
  have hdiv := hlim.div_const A
  rw [div_self hA] at hdiv
  refine hdiv.congr fun x ↦ ?_
  change (Real.exp (-μ * x) * α x) / A = α x / (A * Real.exp (μ * x))
  rw [show Real.exp (-μ * x) = (Real.exp (μ * x))⁻¹ by rw [← Real.exp_neg, neg_mul]]
  field_simp [hA, (Real.exp_pos (μ * x)).ne']

end Papers.arxiv_2404_13019
