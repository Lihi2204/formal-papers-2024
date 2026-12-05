/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Deterding, "Approximate Taylor
   theorem for analytic Lipschitz functions", arXiv:2408.02522,
   https://arxiv.org/abs/2408.02522, DOI: https://doi.org/10.1007/s00365-026-09752-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02522.AreaDensity
public import Papers.arxiv_2408_02522.AnalyticLittleHolder
public import Papers.arxiv_2408_02522.PointDerivation
public import Papers.arxiv_2408_02522.PointDerivationRep

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Operator.Mul

/-!
# An Approximate Taylor Theorem for Analytic Lipschitz Functions

Formalization of Section 4 of Stephen Deterding,
*An Approximate Taylor Theorem for Analytic Lipschitz Functions* (`arXiv:2408.02522`):

1. **Rational decomposition (Lemma 6)**: `inv_sub_eq_sum_add_rem` proves the partial
   fraction identity `(z - y)⁻¹ = ∑_{j=1}^t (y - x)^(j - 1) / (z - x)^j +`
   `(y - x)^t / ((z - x)^t * (z - y))` for `z ≠ x` and `z ≠ y`, together with the cleared form
   `sub_pow_mul_inv_sub_eq_sum` valid for all `z ≠ y` (including `z = x`), and the difference forms
   `sub_pow_mul_inv_sub_diff` and `sub_pow_mul_inv_sub_mul_diff`.
2. **Bounds on `c(y)` (Theorem 7)**: `evalWeight_sub_factorial_lt` and
   `exists_fullAreaDensityAt_evalWeight` show that for every representing measure `μ` of a
   `t`-th order bounded point derivation (`1 ≤ t`) at `x ∈ frontier U` and every `δ > 0`, there is
   a set `E` with full area density at `x` on which `c(y) = evalWeight μ α x y t` exists
   (`μ.Integrable`) and satisfies `t! - δ < ‖c(y)‖ < t! + δ`.
3. **Approximate Taylor theorem (Theorem 8)**: `approximate_taylor` and
   `approximate_taylor_of_mem_open` prove that whenever `U ⊆ ℂ` is bounded and open,
   `0 < α < 1`, `x ∈ frontier U`, `1 ≤ t`, and `AnalyticLittleHolder U α` admits a `t`-th order
   bounded point derivation at `x`, for every `ε > 0` there is a set `E ⊆ closure U` with full
   area density at `x` such that for all `y ∈ E` and `f : AnalyticLittleHolder U α`,
   `‖(taylorRemainder ... f).evalClosure hα0 y‖ ≤ ε * ‖y - x‖ ^ t * ‖f‖`.
4. **Concrete witness check**: `approximate_taylor_puncturedBall_witness` verifies all joint
   hypotheses and conclusions on `Metric.ball (0 : ℂ) 1 \ {0}` at `x = 0`, `α = 1 / 2`, `t = 1`
   and `puncturedBallInvSubTwo`.

## Main declarations

* `inv_sub_eq_sum_add_rem`, `sub_pow_mul_inv_sub_eq_sum`, `sub_pow_mul_inv_sub_diff`,
  `sub_pow_mul_inv_sub_mul_diff`: rational decomposition identities (Lemma 6).
* `evalWeight_sub_factorial_lt`, `exists_fullAreaDensityAt_evalWeight`: full-area-density
  bounds on `c(y)` (Theorem 7).
* `approximate_taylor`, `approximate_taylor_of_mem_open`: main approximate Taylor theorem
  (Theorem 8).
* `approximate_taylor_puncturedBall_witness`: concrete joint non-vacuity check.

## Source correspondence

* `main.tex` (`Section 4`, lines 373–539):
  - Lemma 6: `inv_sub_eq_sum_add_rem`, `sub_pow_mul_inv_sub_eq_sum`.
  - Theorem 7: `exists_fullAreaDensityAt_evalWeight`.
  - Theorem 8: `approximate_taylor`, `approximate_taylor_of_mem_open`.

## Formalization notes

* In `main.tex:405`, Theorem 7 states `U` open and `μ` on `∂U × ∂U`; the full formalization
  keeps the Section 2 standing hypotheses (`U` bounded, `0 < α < 1`, `1 ≤ t`, `x ∈ ∂U`) and
  allows representing measures supported on `closure U ×ˢ closure U`.
* In `main.tex:467–526`, the proof of Theorem 8 defines `E` as the union of the six
  sublevel sets, whereas simultaneously bounding `c(y)` (`Sets 5–6`) and the two remainder
  integrals (`Sets 1–4`) requires `y` in the intersection `exceptionalSetInter`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Nat

namespace Papers.arxiv_2408_02522

/-! ### 1. Rational decomposition lemma (Lemma 6) -/

section FracIneq

/-- Partial fraction expansion with remainder (Lemma 6): for `z ≠ x` and `z ≠ y`,
`(z - y)⁻¹ = ∑ j ∈ Finset.Icc 1 t, (y - x) ^ (j - 1) / (z - x) ^ j +`
`(y - x) ^ t / ((z - x) ^ t * (z - y))`. -/
theorem inv_sub_eq_sum_add_rem {z y x : ℂ} (hzx : z ≠ x) (hzy : z ≠ y) (t : ℕ) :
    (z - y)⁻¹ =
      (∑ j ∈ Finset.Icc 1 t, (y - x) ^ (j - 1) / (z - x) ^ j) +
        (y - x) ^ t / ((z - x) ^ t * (z - y)) := by
  have hzx0 : z - x ≠ 0 := sub_ne_zero.2 hzx
  have hzy0 : z - y ≠ 0 := sub_ne_zero.2 hzy
  induction t with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), add_assoc]
    refine ih.trans ?_
    congr 1
    simp only [Nat.add_sub_cancel]
    have hzxk : (z - x) ^ k ≠ 0 := pow_ne_zero k hzx0
    field_simp
    ring

/-- Cleared partial fraction expansion valid for all `z ≠ y` (including `z = x`):
`(z - x) ^ (t + 1) * (z - y)⁻¹ =`
`∑ j ∈ Finset.Icc 1 (t + 1), (y - x) ^ (j - 1) * (z - x) ^ (t + 1 - j) +`
`(y - x) ^ (t + 1) * (z - y)⁻¹`. -/
theorem sub_pow_mul_inv_sub_eq_sum {z y x : ℂ} (hzy : z ≠ y) (t : ℕ) :
    (z - x) ^ (t + 1) * (z - y)⁻¹ =
      (∑ j ∈ Finset.Icc 1 (t + 1), (y - x) ^ (j - 1) * (z - x) ^ (t + 1 - j)) +
        (y - x) ^ (t + 1) * (z - y)⁻¹ := by
  have hzy0 : z - y ≠ 0 := sub_ne_zero.2 hzy
  induction t with
  | zero =>
    simp only [Nat.zero_add, pow_one, Finset.Icc_self, Finset.sum_singleton,
      tsub_self, pow_zero, mul_one]
    field_simp
    ring
  | succ k ih =>
    have hsum :
        (∑ j ∈ Finset.Icc 1 (k + 1 + 1), (y - x) ^ (j - 1) * (z - x) ^ (k + 1 + 1 - j)) =
          (z - x) * (∑ j ∈ Finset.Icc 1 (k + 1), (y - x) ^ (j - 1) * (z - x) ^ (k + 1 - j)) +
            (y - x) ^ (k + 1) := by
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1 + 1), Nat.add_sub_cancel, tsub_self,
        pow_zero, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ k + 1 := (Finset.mem_Icc.1 hj).2
      rw [show k + 1 + 1 - j = (k + 1 - j) + 1 by omega, pow_succ']
      ring
    have hbase : (z - x) * (z - y)⁻¹ = 1 + (y - x) * (z - y)⁻¹ := by
      field_simp
      ring
    calc (z - x) ^ (k + 1 + 1) * (z - y)⁻¹
        = (z - x) * ((z - x) ^ (k + 1) * (z - y)⁻¹) := by rw [pow_succ']; ring
      _ = (z - x) *
            ((∑ j ∈ Finset.Icc 1 (k + 1), (y - x) ^ (j - 1) * (z - x) ^ (k + 1 - j)) +
              (y - x) ^ (k + 1) * (z - y)⁻¹) := by rw [ih]
      _ = (z - x) * (∑ j ∈ Finset.Icc 1 (k + 1), (y - x) ^ (j - 1) * (z - x) ^ (k + 1 - j)) +
            (y - x) ^ (k + 1) * ((z - x) * (z - y)⁻¹) := by ring
      _ = (z - x) * (∑ j ∈ Finset.Icc 1 (k + 1), (y - x) ^ (j - 1) * (z - x) ^ (k + 1 - j)) +
            (y - x) ^ (k + 1) * (1 + (y - x) * (z - y)⁻¹) := by rw [hbase]
      _ = (∑ j ∈ Finset.Icc 1 (k + 1 + 1), (y - x) ^ (j - 1) * (z - x) ^ (k + 1 + 1 - j)) +
            (y - x) ^ (k + 1 + 1) * (z - y)⁻¹ := by
          rw [hsum, pow_succ']; ring

/-- Cleared difference identity for `c(y)`, valid for all `z ≠ y` and `w ≠ y`. -/
theorem sub_pow_mul_inv_sub_diff {z w y x : ℂ} (hzy : z ≠ y) (hwy : w ≠ y) (t : ℕ) :
    (z - x) ^ (t + 1) * (z - y)⁻¹ - (w - x) ^ (t + 1) * (w - y)⁻¹ =
      (∑ j ∈ Finset.Icc 1 t,
          (y - x) ^ (j - 1) * ((z - x) ^ (t + 1 - j) - (w - x) ^ (t + 1 - j))) +
        (y - x) ^ (t + 1) * ((w - z) / ((z - y) * (w - y))) := by
  have hz := sub_pow_mul_inv_sub_eq_sum (x := x) hzy t
  have hw := sub_pow_mul_inv_sub_eq_sum (x := x) hwy t
  have hsplit (u : ℂ) :
      (∑ j ∈ Finset.Icc 1 (t + 1), (y - x) ^ (j - 1) * (u - x) ^ (t + 1 - j)) =
        (∑ j ∈ Finset.Icc 1 t, (y - x) ^ (j - 1) * (u - x) ^ (t + 1 - j)) + (y - x) ^ t := by
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos t), Nat.add_sub_cancel, tsub_self, pow_zero, mul_one]
  rw [hsplit z] at hz
  rw [hsplit w] at hw
  have hsum_sub :
      (∑ j ∈ Finset.Icc 1 t, (y - x) ^ (j - 1) * (z - x) ^ (t + 1 - j)) -
        (∑ j ∈ Finset.Icc 1 t, (y - x) ^ (j - 1) * (w - x) ^ (t + 1 - j)) =
      ∑ j ∈ Finset.Icc 1 t,
        (y - x) ^ (j - 1) * ((z - x) ^ (t + 1 - j) - (w - x) ^ (t + 1 - j)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hzy0 : z - y ≠ 0 := sub_ne_zero.2 hzy
  have hwy0 : w - y ≠ 0 := sub_ne_zero.2 hwy
  have hrem : (y - x) ^ (t + 1) * (z - y)⁻¹ - (y - x) ^ (t + 1) * (w - y)⁻¹ =
      (y - x) ^ (t + 1) * ((w - z) / ((z - y) * (w - y))) := by
    field_simp
    ring
  rw [hz, hw]
  calc ((∑ j ∈ Finset.Icc 1 t, (y - x) ^ (j - 1) * (z - x) ^ (t + 1 - j)) + (y - x) ^ t +
          (y - x) ^ (t + 1) * (z - y)⁻¹) -
        ((∑ j ∈ Finset.Icc 1 t, (y - x) ^ (j - 1) * (w - x) ^ (t + 1 - j)) + (y - x) ^ t +
          (y - x) ^ (t + 1) * (w - y)⁻¹)
      = ((∑ j ∈ Finset.Icc 1 t, (y - x) ^ (j - 1) * (z - x) ^ (t + 1 - j)) -
          (∑ j ∈ Finset.Icc 1 t, (y - x) ^ (j - 1) * (w - x) ^ (t + 1 - j))) +
          ((y - x) ^ (t + 1) * (z - y)⁻¹ - (y - x) ^ (t + 1) * (w - y)⁻¹) := by ring
    _ = (∑ j ∈ Finset.Icc 1 t,
          (y - x) ^ (j - 1) * ((z - x) ^ (t + 1 - j) - (w - x) ^ (t + 1 - j))) +
          (y - x) ^ (t + 1) * ((w - z) / ((z - y) * (w - y))) := by
        rw [hsum_sub, hrem]

/-- Cleared difference identity weighted by `g : ℂ → ℂ` (equation `(3)`), valid for all
`z ≠ y` and `w ≠ y`. -/
theorem sub_pow_mul_inv_sub_mul_diff {z w y x : ℂ} (hzy : z ≠ y) (hwy : w ≠ y)
    (t : ℕ) (g : ℂ → ℂ) :
    (z - x) ^ (t + 1) * (z - y)⁻¹ * g z - (w - x) ^ (t + 1) * (w - y)⁻¹ * g w =
      (∑ j ∈ Finset.Icc 1 (t + 1),
          (y - x) ^ (j - 1) * ((z - x) ^ (t + 1 - j) * g z - (w - x) ^ (t + 1 - j) * g w)) +
        (y - x) ^ (t + 1) *
          ((g z - g w) / (z - y) + g w * (w - z) / ((z - y) * (w - y))) := by
  have hz := congrArg (· * g z) (sub_pow_mul_inv_sub_eq_sum (x := x) hzy t)
  have hw := congrArg (· * g w) (sub_pow_mul_inv_sub_eq_sum (x := x) hwy t)
  have hsum_sub :
      (∑ j ∈ Finset.Icc 1 (t + 1), (y - x) ^ (j - 1) * (z - x) ^ (t + 1 - j)) * g z -
        (∑ j ∈ Finset.Icc 1 (t + 1), (y - x) ^ (j - 1) * (w - x) ^ (t + 1 - j)) * g w =
      ∑ j ∈ Finset.Icc 1 (t + 1),
        (y - x) ^ (j - 1) * ((z - x) ^ (t + 1 - j) * g z - (w - x) ^ (t + 1 - j) * g w) := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hzy0 : z - y ≠ 0 := sub_ne_zero.2 hzy
  have hwy0 : w - y ≠ 0 := sub_ne_zero.2 hwy
  have hrem : (y - x) ^ (t + 1) * (z - y)⁻¹ * g z - (y - x) ^ (t + 1) * (w - y)⁻¹ * g w =
      (y - x) ^ (t + 1) * ((g z - g w) / (z - y) + g w * (w - z) / ((z - y) * (w - y))) := by
    field_simp
    ring
  rw [hz, hw]
  calc ((∑ j ∈ Finset.Icc 1 (t + 1), (y - x) ^ (j - 1) * (z - x) ^ (t + 1 - j)) +
          (y - x) ^ (t + 1) * (z - y)⁻¹) * g z -
        ((∑ j ∈ Finset.Icc 1 (t + 1), (y - x) ^ (j - 1) * (w - x) ^ (t + 1 - j)) +
          (y - x) ^ (t + 1) * (w - y)⁻¹) * g w
      = ((∑ j ∈ Finset.Icc 1 (t + 1), (y - x) ^ (j - 1) * (z - x) ^ (t + 1 - j)) * g z -
          (∑ j ∈ Finset.Icc 1 (t + 1), (y - x) ^ (j - 1) * (w - x) ^ (t + 1 - j)) * g w) +
          ((y - x) ^ (t + 1) * (z - y)⁻¹ * g z - (y - x) ^ (t + 1) * (w - y)⁻¹ * g w) := by ring
    _ = (∑ j ∈ Finset.Icc 1 (t + 1),
          (y - x) ^ (j - 1) * ((z - x) ^ (t + 1 - j) * g z - (w - x) ^ (t + 1 - j) * g w)) +
          (y - x) ^ (t + 1) *
            ((g z - g w) / (z - y) + g w * (w - z) / ((z - y) * (w - y))) := by
        rw [hsum_sub, hrem]

end FracIneq

/-! ### 2. Sublevel integrability, vector-measure helpers, and `c(y)` bounds (Theorem 7) -/

section Helpers

private lemma norm_vectorMeasure_integral_le (μ : ComplexMeasure (ℂ × ℂ)) (g : ℂ × ℂ → ℂ) :
    ‖∫ᵛ p, g p ∂[ContinuousLinearMap.mul ℝ ℂ; μ]‖ ≤ ∫ p, ‖g p‖ ∂μ.variation := by
  refine (VectorMeasure.norm_integral_le_integral_norm).trans ?_
  exact mul_le_of_le_one_left (integral_nonneg fun _ ↦ norm_nonneg _)
    (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)

private lemma measurable_evalClosure {U : Set ℂ} (hUne : U.Nonempty)
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) (f : AnalyticLittleHolder U α) :
    Measurable (f.evalClosure hα0) := by
  obtain ⟨F₀, _, _, hF₀_eq⟩ := f.exists_littleHolder_global_extension hUne hα0 hα1
  have hind : f.evalClosure hα0 = Set.indicator (closure U) (F₀ : ℂ → ℂ) := by
    ext z
    by_cases hz : z ∈ closure U
    · simp [hz, hF₀_eq z hz]
    · simp [hz]
  rw [hind]
  exact F₀.continuous.measurable.indicator isClosed_closure.measurableSet

private lemma diffQuotKernel_evalClosure_integrable {U : Set ℂ} (hUne : U.Nonempty)
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) {μ : ComplexMeasure (ℂ × ℂ)}
    (hsupp : μ.variation (closure U ×ˢ closure U)ᶜ = 0) (f : AnalyticLittleHolder U α) :
    μ.Integrable (HolderSpace.diffQuotKernel α (f.evalClosure hα0)) := by
  obtain ⟨F₀, hF₀_mem, _, hF₀_eq⟩ := f.exists_littleHolder_global_extension hUne hα0 hα1
  have hF₀_int : μ.Integrable (HolderSpace.diffQuotKernel α (F₀ : ℂ → ℂ)) :=
    Integrable.of_bound
      (HolderSpace.continuous_diffQuotKernel hF₀_mem).aestronglyMeasurable
      ‖F₀‖ (ae_of_all _ fun p ↦ (HolderSpace.norm_diffQuotKernel_le F₀ p).trans
        (by simpa [TauCeti.HolderSpace.coe_toBoundedContinuousFunction] using
          TauCeti.HolderSpace.nnHolderNorm_le F₀))
  refine hF₀_int.congr ?_
  filter_upwards [compl_mem_ae_iff.2 hsupp] with p hp
  simp only [compl_compl, Set.mem_prod] at hp
  by_cases h12 : p.1 = p.2
  · have hp' : p = (p.1, p.1) := Prod.ext rfl h12.symm
    rw [hp', HolderSpace.diffQuotKernel_self, HolderSpace.diffQuotKernel_self]
  · have hp_mk : p = (p.1, p.2) := Prod.ext rfl rfl
    rw [hp_mk, HolderSpace.diffQuotKernel_of_ne h12,
      HolderSpace.diffQuotKernel_of_ne h12, hF₀_eq p.1 hp.1, hF₀_eq p.2 hp.2]

private lemma integrable_of_lintegral_div_rpow_lt {ν : Measure (ℂ × ℂ)} {x y : ℂ} (hyx : y ≠ x)
    {a b c δ : ℝ} (hb : 0 < b) (hc : 0 < c) (hδ : 0 < δ)
    (hlt : (∫⁻ p : ℂ × ℂ, ‖y - x‖ₑ ^ a / (‖p.2 - y‖ₑ ^ b * ‖p.1 - y‖ₑ ^ c) ∂ν) <
      ENNReal.ofReal δ) :
    (∀ᵐ p ∂ν, p.1 ≠ y ∧ p.2 ≠ y) ∧
      Integrable (fun p : ℂ × ℂ ↦ ‖y - x‖ ^ a / (‖p.2 - y‖ ^ b * ‖p.1 - y‖ ^ c)) ν ∧
      (∫ p : ℂ × ℂ, ‖y - x‖ ^ a / (‖p.2 - y‖ ^ b * ‖p.1 - y‖ ^ c) ∂ν) < δ := by
  have hyx_pos : 0 < ‖y - x‖ := norm_sub_pos_iff.2 hyx
  have hnum0 : ‖y - x‖ₑ ^ a ≠ 0 :=
    (ENNReal.rpow_pos (by simp [sub_ne_zero.2 hyx]) eNorm_ne_top).ne'
  have hmeas_en : Measurable (fun p : ℂ × ℂ ↦
      ‖y - x‖ₑ ^ a / (‖p.2 - y‖ₑ ^ b * ‖p.1 - y‖ₑ ^ c)) :=
    measurable_const.div
      (((Continuous.eNorm (continuous_snd.sub continuous_const)).measurable.pow_const _).mul
        ((Continuous.eNorm (continuous_fst.sub continuous_const)).measurable.pow_const _))
  have hae_top : ∀ᵐ p ∂ν,
      ‖y - x‖ₑ ^ a / (‖p.2 - y‖ₑ ^ b * ‖p.1 - y‖ₑ ^ c) < ⊤ :=
    ae_lt_top hmeas_en (hlt.trans_le le_top).ne
  have hae_ne : ∀ᵐ p ∂ν, p.1 ≠ y ∧ p.2 ≠ y := hae_top.mono fun p hp ↦ by
    refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
    · simp [h1, ENNReal.zero_rpow_of_pos hc, ENNReal.div_zero hnum0] at hp
    · simp [h2, ENNReal.zero_rpow_of_pos hb, ENNReal.div_zero hnum0] at hp
  let f : ℂ × ℂ → ℝ := fun p ↦ ‖y - x‖ ^ a / (‖p.2 - y‖ ^ b * ‖p.1 - y‖ ^ c)
  have hf_meas : AEStronglyMeasurable f ν := by
    have hm : Measurable f :=
      measurable_const.div
        (((Continuous.norm (continuous_snd.sub continuous_const)).measurable.pow_const _).mul
          ((Continuous.norm (continuous_fst.sub continuous_const)).measurable.pow_const _))
    exact hm.aestronglyMeasurable
  have hf_enorm : (fun p ↦ ‖f p‖ₑ) =ᵐ[ν]
      (fun p ↦ ‖y - x‖ₑ ^ a / (‖p.2 - y‖ₑ ^ b * ‖p.1 - y‖ₑ ^ c)) := by
    filter_upwards [hae_ne] with p ⟨hp1, hp2⟩
    have hp1_pos : 0 < ‖p.1 - y‖ := norm_sub_pos_iff.2 hp1
    have hp2_pos : 0 < ‖p.2 - y‖ := norm_sub_pos_iff.2 hp2
    have hf_nn : 0 ≤ f p := by dsimp only [f]; positivity
    rw [Real.eNorm_eq_ofReal hf_nn]
    dsimp only [f]
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_pos hyx_pos, ← ENNReal.ofReal_rpow_of_pos hp2_pos,
      ← ENNReal.ofReal_rpow_of_pos hp1_pos, ofReal_norm, ofReal_norm, ofReal_norm,
      ← div_eq_mul_inv]
  have hfin : (∫⁻ p : ℂ × ℂ, ‖f p‖ₑ ∂ν) < ENNReal.ofReal δ := by
    rw [lintegral_congr_ae hf_enorm]
    exact hlt
  have hf_int : Integrable f ν := ⟨hf_meas, hfin.trans_le le_top⟩
  have hf_lt : (∫ p : ℂ × ℂ, f p ∂ν) < δ := by
    have hnn : 0 ≤ᵐ[ν] f := ae_of_all _ fun p ↦ by dsimp only [f]; positivity
    have hof : ENNReal.ofReal (∫ p, f p ∂ν) < ENNReal.ofReal δ := by
      rw [ofReal_integral_eq_lintegral_ofReal hf_int hnn]
      refine (lintegral_congr_ae ?_).trans_lt hlt
      filter_upwards [hae_ne, hf_enorm] with p _ hp
      rwa [Real.eNorm_eq_ofReal (by dsimp only [f]; positivity)] at hp
    have h1 := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hof
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun p ↦ by dsimp only [f]; positivity),
      ENNReal.toReal_ofReal hδ.le] at h1
  exact ⟨hae_ne, hf_int, hf_lt⟩

private lemma integrable_of_sublevel₁ {ν : Measure (ℂ × ℂ)} {x y : ℂ} (hyx : y ≠ x)
    {δ : ℝ} (hδ : 0 < δ) (hy₁ : y ∈ exceptionalSublevel₁ ν x δ) :
    (∀ᵐ p ∂ν, p.1 ≠ y) ∧
      Integrable (fun p : ℂ × ℂ ↦ ‖y - x‖ / ‖p.1 - y‖) ν ∧
      (∫ p : ℂ × ℂ, ‖y - x‖ / ‖p.1 - y‖ ∂ν) < δ := by
  have hy₁' : (∫⁻ p : ℂ × ℂ, ‖y - x‖ₑ / ‖p.1 - y‖ₑ ∂ν) < ENNReal.ofReal δ :=
    mem_exceptionalSublevel₁.1 hy₁
  have hyx_pos : 0 < ‖y - x‖ := norm_sub_pos_iff.2 hyx
  have hnum0 : ‖y - x‖ₑ ≠ 0 := by simp [sub_ne_zero.2 hyx]
  have hmeas_en : Measurable (fun p : ℂ × ℂ ↦ ‖y - x‖ₑ / ‖p.1 - y‖ₑ) :=
    measurable_const.div (Continuous.eNorm (continuous_fst.sub continuous_const)).measurable
  have hae_top : ∀ᵐ p ∂ν, ‖y - x‖ₑ / ‖p.1 - y‖ₑ < ⊤ :=
    ae_lt_top hmeas_en (hy₁'.trans_le le_top).ne
  have hae_ne : ∀ᵐ p ∂ν, p.1 ≠ y := hae_top.mono fun p hp heq ↦ by
    simp [heq, ENNReal.div_zero hnum0] at hp
  let f : ℂ × ℂ → ℝ := fun p ↦ ‖y - x‖ / ‖p.1 - y‖
  have hf_meas : AEStronglyMeasurable f ν :=
    (measurable_const.div
      (Continuous.norm (continuous_fst.sub continuous_const)).measurable).aestronglyMeasurable
  have hf_enorm : (fun p ↦ ‖f p‖ₑ) =ᵐ[ν] (fun p ↦ ‖y - x‖ₑ / ‖p.1 - y‖ₑ) := by
    filter_upwards [hae_ne] with p hp
    have hp_pos : 0 < ‖p.1 - y‖ := norm_sub_pos_iff.2 hp
    have hf_nn : 0 ≤ f p := by dsimp only [f]; positivity
    rw [Real.eNorm_eq_ofReal hf_nn]
    dsimp only [f]
    rw [div_eq_mul_inv, ENNReal.ofReal_mul hyx_pos.le, ENNReal.ofReal_inv_of_pos hp_pos,
      ofReal_norm, ofReal_norm, div_eq_mul_inv]
  have hfin : (∫⁻ p : ℂ × ℂ, ‖f p‖ₑ ∂ν) < ENNReal.ofReal δ := by
    rw [lintegral_congr_ae hf_enorm]
    exact hy₁'
  have hf_int : Integrable f ν := ⟨hf_meas, hfin.trans_le le_top⟩
  have hf_lt : (∫ p : ℂ × ℂ, f p ∂ν) < δ := by
    have hnn : 0 ≤ᵐ[ν] f := ae_of_all _ fun p ↦ by dsimp only [f]; positivity
    have hof : ENNReal.ofReal (∫ p, f p ∂ν) < ENNReal.ofReal δ := by
      rw [ofReal_integral_eq_lintegral_ofReal hf_int hnn]
      refine (lintegral_congr_ae ?_).trans_lt hy₁'
      filter_upwards [hae_ne, hf_enorm] with p _ hp
      rwa [Real.eNorm_eq_ofReal (by dsimp only [f]; positivity)] at hp
    have h1 := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hof
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun p ↦ by dsimp only [f]; positivity),
      ENNReal.toReal_ofReal hδ.le] at h1
  exact ⟨hae_ne, hf_int, hf_lt⟩

end Helpers

section BoundsOnCY

/-- Quantitative approximation for `c(y) = evalWeight μ α x y t` on the intersection of the
fifth and sixth exceptional sublevel sets (Theorem 7): if
`y ∈ exceptionalSublevel₅ μ.variation x t α (δ / 2)` and
`y ∈ exceptionalSublevel₆ μ.variation x t α (δ / 2)`,
then `evalWeightKernel α x y t` is `μ`-integrable and `‖evalWeight μ α x y t - (t ! : ℂ)‖ < δ`. -/
theorem evalWeight_sub_factorial_lt {U : Set ℂ} (hUop : IsOpen U) (hUbd : Bornology.IsBounded U)
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) {x : ℂ} (hx : x ∈ frontier U)
    {t : ℕ} (ht1 : 1 ≤ t) (ht : AdmitsBoundedPointDerivationAt U α x t)
    {μ : ComplexMeasure (ℂ × ℂ)} (hsupp : μ.variation (closure U ×ˢ closure U)ᶜ = 0)
    (hrep : ∀ f : AnalyticLittleHolder U α,
      pointDerivCLM hUop
        (Set.nonempty_iff_ne_empty.2 fun h ↦ by rw [h, frontier_empty] at hx; exact hx)
        hα0 hα1 hx ht f =
        ∫ᵛ p, HolderSpace.diffQuotKernel α (f.evalClosure hα0) p
          ∂[ContinuousLinearMap.mul ℝ ℂ; μ])
    {δ : ℝ} (hδ : 0 < δ) {y : ℂ}
    (hy₅ : y ∈ exceptionalSublevel₅ μ.variation x t α (δ / 2))
    (hy₆ : y ∈ exceptionalSublevel₆ μ.variation x t α (δ / 2)) :
    μ.Integrable (evalWeightKernel α x y t) ∧
      ‖evalWeight μ α x y t - (t ! : ℂ)‖ < δ := by
  have hUne : U.Nonempty :=
    Set.nonempty_iff_ne_empty.2 fun h ↦ by rw [h, frontier_empty] at hx; exact hx
  by_cases hyx : y = x
  · subst hyx
    let ft : AnalyticLittleHolder U α := AnalyticLittleHolder.subPow hUbd α hα1 y t
    have hae : evalWeightKernel α y y t =ᵐ[μ.variation]
        HolderSpace.diffQuotKernel α (ft.evalClosure hα0) := by
      filter_upwards [compl_mem_ae_iff.2 hsupp] with p hp
      simp only [compl_compl, Set.mem_prod] at hp
      by_cases h12 : p.1 = p.2
      · have hp' : p = (p.1, p.1) := Prod.ext rfl h12.symm
        rw [hp', evalWeightKernel_self, HolderSpace.diffQuotKernel_self]
      · have hp_mk : p = (p.1, p.2) := Prod.ext rfl rfl
        have hpow (z : ℂ) : (z - y) ^ (t + 1) * (z - y)⁻¹ = (z - y) ^ t := by
          by_cases hzy : z = y
          · subst hzy; simp [Nat.ne_of_gt ht1]
          · have h0 : z - y ≠ 0 := sub_ne_zero.2 hzy
            rw [pow_succ, mul_assoc, mul_inv_cancel₀ h0, mul_one]
        rw [hp_mk, evalWeightKernel_of_ne α y y t h12,
          HolderSpace.diffQuotKernel_of_ne h12,
          AnalyticLittleHolder.subPow_evalClosure hUbd hα0 hα1 y t hp.1,
          AnalyticLittleHolder.subPow_evalClosure hUbd hα0 hα1 y t hp.2,
          hpow p.1, hpow p.2]
    have hft_int := diffQuotKernel_evalClosure_integrable hUne hα0 hα1 hsupp ft
    have hw_int : μ.Integrable (evalWeightKernel α y y t) := hft_int.congr hae.symm
    have hval : evalWeight μ α y y t = (t ! : ℂ) := by
      rw [evalWeight_def, VectorMeasure.integral_congr_ae hae, ← hrep ft,
        pointDerivCLM_subPow hUop hUbd hUne hα0 hα1 hx ht t, ite_eq_left rfl]
    refine ⟨hw_int, ?_⟩
    simpa [hval] using hδ
  · have hα_pos : (0 : ℝ) < (α : ℝ) := hα0
    have h1α_pos : (0 : ℝ) < 1 - (α : ℝ) := sub_pos.2 hα1
    have h1α_nn : (0 : ℝ) ≤ 1 - (α : ℝ) := h1α_pos.le
    obtain ⟨hae₅, hint₅, hlt₅⟩ := integrable_of_lintegral_div_rpow_lt (ν := μ.variation) hyx
      (a := (t : ℝ) + 1) (b := (α : ℝ)) (c := 1) hα_pos one_pos (half_pos hδ)
      (by simpa [mem_exceptionalSublevel₅] using hy₅)
    obtain ⟨_, hint₆, hlt₆⟩ := integrable_of_lintegral_div_rpow_lt (ν := μ.variation) hyx
      (a := (t : ℝ) + 1) (b := 1) (c := (α : ℝ)) one_pos hα_pos (half_pos hδ)
      (by simpa [mem_exceptionalSublevel₆] using hy₆)
    let remW : ℂ × ℂ → ℂ := fun p ↦
      @ite ℂ (p.1 = p.2) (Classical.propDecidable _) 0
        ((y - x) ^ (t + 1) * ((p.2 - p.1) / ((p.1 - y) * (p.2 - y))) /
          ((dist p.1 p.2 ^ (α : ℝ) : ℝ) : ℂ))
    have hremW_meas : AEStronglyMeasurable remW μ.variation := by
      have hm : Measurable remW := by
        refine Measurable.ite measurableSet_diagonal measurable_const ?_
        fun_prop
      exact hm.aestronglyMeasurable
    let maj : ℂ × ℂ → ℝ := fun p ↦
      ‖y - x‖ ^ ((t : ℝ) + 1) / (‖p.2 - y‖ ^ (α : ℝ) * ‖p.1 - y‖ ^ (1 : ℝ)) +
        ‖y - x‖ ^ ((t : ℝ) + 1) / (‖p.2 - y‖ ^ (1 : ℝ) * ‖p.1 - y‖ ^ (α : ℝ))
    have hmaj_int : Integrable maj μ.variation := hint₅.add hint₆
    have hremW_dom : ∀ᵐ p ∂μ.variation, ‖remW p‖ ≤ maj p := by
      filter_upwards [hae₅] with p ⟨hp1y, hp2y⟩
      by_cases h12 : p.1 = p.2
      · simp only [remW, ite_eq_left h12, norm_zero]
        dsimp only [maj]
        positivity
      · have hd_pos : 0 < dist p.1 p.2 := dist_pos.2 h12
        have hdα_pos : 0 < dist p.1 p.2 ^ (α : ℝ) := Real.rpow_pos_of_pos hd_pos _
        have hp1_pos : 0 < ‖p.1 - y‖ := norm_sub_pos_iff.2 hp1y
        have hp2_pos : 0 < ‖p.2 - y‖ := norm_sub_pos_iff.2 hp2y
        have hrem_eq : remW p =
            (y - x) ^ (t + 1) * ((p.2 - p.1) / ((p.1 - y) * (p.2 - y))) /
              ((dist p.1 p.2 ^ (α : ℝ) : ℝ) : ℂ) := ite_eq_right h12
        rw [hrem_eq, norm_div, norm_mul, norm_pow, norm_div, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hdα_pos.le]
        have hpow_eq : ‖y - x‖ ^ (t + 1) = ‖y - x‖ ^ ((t : ℝ) + 1) := by
          norm_cast
        have hdist_rpow : ‖p.2 - p.1‖ / dist p.1 p.2 ^ (α : ℝ) = dist p.1 p.2 ^ (1 - (α : ℝ)) := by
          rw [norm_sub_rev p.2 p.1, ← dist_eq_norm p.1 p.2, Real.rpow_sub hd_pos, Real.rpow_one]
        have htri_rpow : dist p.1 p.2 ^ (1 - (α : ℝ)) ≤
            ‖p.1 - y‖ ^ (1 - (α : ℝ)) + ‖p.2 - y‖ ^ (1 - (α : ℝ)) := by
          have hle : dist p.1 p.2 ≤ ‖p.1 - y‖ + ‖p.2 - y‖ := by
            rw [dist_eq_norm]
            calc ‖p.1 - p.2‖ = ‖(p.1 - y) - (p.2 - y)‖ := by ring_nf
              _ ≤ ‖p.1 - y‖ + ‖p.2 - y‖ := norm_sub_le _ _
          calc dist p.1 p.2 ^ (1 - (α : ℝ))
              ≤ (‖p.1 - y‖ + ‖p.2 - y‖) ^ (1 - (α : ℝ)) :=
                Real.rpow_le_rpow dist_nonneg hle h1α_nn
            _ ≤ ‖p.1 - y‖ ^ (1 - (α : ℝ)) + ‖p.2 - y‖ ^ (1 - (α : ℝ)) :=
                Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) h1α_nn
                  (sub_le_self _ α.coe_nonneg)
        have h1_split : ‖p.1 - y‖ ^ (1 - (α : ℝ)) / (‖p.1 - y‖ * ‖p.2 - y‖) =
            (‖p.2 - y‖ ^ (1 : ℝ) * ‖p.1 - y‖ ^ (α : ℝ))⁻¹ := by
          have hp1_split : ‖p.1 - y‖ = ‖p.1 - y‖ ^ (1 - (α : ℝ)) * ‖p.1 - y‖ ^ (α : ℝ) := by
            rw [← Real.rpow_add hp1_pos, sub_add_cancel, Real.rpow_one]
          have h1 : ‖p.1 - y‖ ^ (1 - (α : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hp1_pos _).ne'
          have h1αp : ‖p.1 - y‖ ^ (α : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hp1_pos _).ne'
          have h2 : ‖p.2 - y‖ ≠ 0 := hp2_pos.ne'
          conv_lhs => rhs; rw [hp1_split]
          rw [Real.rpow_one]
          field_simp
        have h2_split : ‖p.2 - y‖ ^ (1 - (α : ℝ)) / (‖p.1 - y‖ * ‖p.2 - y‖) =
            (‖p.2 - y‖ ^ (α : ℝ) * ‖p.1 - y‖ ^ (1 : ℝ))⁻¹ := by
          have hp2_split : ‖p.2 - y‖ = ‖p.2 - y‖ ^ (1 - (α : ℝ)) * ‖p.2 - y‖ ^ (α : ℝ) := by
            rw [← Real.rpow_add hp2_pos, sub_add_cancel, Real.rpow_one]
          have h2 : ‖p.2 - y‖ ^ (1 - (α : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hp2_pos _).ne'
          have h2αp : ‖p.2 - y‖ ^ (α : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hp2_pos _).ne'
          have h1 : ‖p.1 - y‖ ≠ 0 := hp1_pos.ne'
          conv_lhs => rhs; rw [hp2_split]
          rw [Real.rpow_one]
          field_simp
        calc ‖y - x‖ ^ (t + 1) * (‖p.2 - p.1‖ / (‖p.1 - y‖ * ‖p.2 - y‖)) /
              dist p.1 p.2 ^ (α : ℝ)
            = ‖y - x‖ ^ ((t : ℝ) + 1) *
                ((‖p.2 - p.1‖ / dist p.1 p.2 ^ (α : ℝ)) / (‖p.1 - y‖ * ‖p.2 - y‖)) := by
                rw [hpow_eq]; ring
          _ ≤ ‖y - x‖ ^ ((t : ℝ) + 1) *
                ((‖p.1 - y‖ ^ (1 - (α : ℝ)) + ‖p.2 - y‖ ^ (1 - (α : ℝ))) /
                  (‖p.1 - y‖ * ‖p.2 - y‖)) := by
                rw [hdist_rpow]; gcongr
          _ = ‖y - x‖ ^ ((t : ℝ) + 1) *
                (‖p.1 - y‖ ^ (1 - (α : ℝ)) / (‖p.1 - y‖ * ‖p.2 - y‖)) +
              ‖y - x‖ ^ ((t : ℝ) + 1) *
                (‖p.2 - y‖ ^ (1 - (α : ℝ)) / (‖p.1 - y‖ * ‖p.2 - y‖)) := by
                rw [add_div, mul_add]
          _ = maj p := by
                rw [h1_split, h2_split]
                dsimp only [maj]
                rw [add_comm, div_eq_mul_inv, div_eq_mul_inv]
    have hremW_int : μ.Integrable remW := hmaj_int.mono' hremW_meas hremW_dom
    let gj : ℕ → AnalyticLittleHolder U α := fun j ↦
      AnalyticLittleHolder.subPow hUbd α hα1 x (t + 1 - j)
    let sumTerm : ℕ → ℂ × ℂ → ℂ := fun j p ↦
      (y - x) ^ (j - 1) * HolderSpace.diffQuotKernel α ((gj j).evalClosure hα0) p
    have hsum_int : ∀ j ∈ Finset.Icc 1 t, μ.Integrable (sumTerm j) := fun j _ ↦
      (diffQuotKernel_evalClosure_integrable hUne hα0 hα1 hsupp (gj j)).const_mul _
    have hkern_ae : evalWeightKernel α x y t =ᵐ[μ.variation]
        fun p ↦ (∑ j ∈ Finset.Icc 1 t, sumTerm j p) + remW p := by
      filter_upwards [compl_mem_ae_iff.2 hsupp, hae₅] with p hp ⟨hp1y, hp2y⟩
      simp only [compl_compl, Set.mem_prod] at hp
      by_cases h12 : p.1 = p.2
      · have hp' : p = (p.1, p.1) := Prod.ext rfl h12.symm
        have hrem0 : remW (p.1, p.1) = 0 := ite_eq_left rfl
        rw [hp', evalWeightKernel_self, hrem0, add_zero]
        refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
        dsimp only [sumTerm]
        rw [HolderSpace.diffQuotKernel_self, mul_zero]
      · have hp_mk : p = (p.1, p.2) := Prod.ext rfl rfl
        have hrem_eq : remW p =
            (y - x) ^ (t + 1) * ((p.2 - p.1) / ((p.1 - y) * (p.2 - y))) /
              ((dist p.1 p.2 ^ (α : ℝ) : ℝ) : ℂ) := ite_eq_right h12
        rw [hp_mk, evalWeightKernel_of_ne α x y t h12, hrem_eq,
          sub_pow_mul_inv_sub_diff hp1y hp2y t, add_div, Finset.sum_div]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [sumTerm, gj]
        rw [hp_mk, HolderSpace.diffQuotKernel_of_ne h12,
          AnalyticLittleHolder.subPow_evalClosure hUbd hα0 hα1 x (t + 1 - j) hp.1,
          AnalyticLittleHolder.subPow_evalClosure hUbd hα0 hα1 x (t + 1 - j) hp.2]
        ring
    have hw_int : μ.Integrable (evalWeightKernel α x y t) :=
      ((VectorMeasure.Integrable.fun_finsetSum (Finset.Icc 1 t) hsum_int).add hremW_int).congr
        hkern_ae.symm
    have heval_sum :
        (∫ᵛ p, (∑ j ∈ Finset.Icc 1 t, sumTerm j p) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
          (t ! : ℂ) := by
      rw [VectorMeasure.integral_finsetSum (Finset.Icc 1 t) hsum_int]
      have hterm : ∀ j ∈ Finset.Icc 1 t,
          (∫ᵛ p, sumTerm j p ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
            if j = 1 then (t ! : ℂ) else 0 := fun j hj ↦ by
        simp only [sumTerm, VectorMeasure.integral_const_mul, ← hrep (gj j), gj,
          pointDerivCLM_subPow hUop hUbd hUne hα0 hα1 hx ht]
        have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
        have hjt : j ≤ t := (Finset.mem_Icc.1 hj).2
        by_cases hj_eq : j = 1
        · subst hj_eq
          simp
        · have hm : t + 1 - j ≠ t := by omega
          simp [hj_eq, hm]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp [Finset.mem_Icc, ht1]
    have hdiff_eq : evalWeight μ α x y t - (t ! : ℂ) =
        ∫ᵛ p, remW p ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
      rw [evalWeight_def, VectorMeasure.integral_congr_ae hkern_ae,
        VectorMeasure.integral_fun_add
          (VectorMeasure.Integrable.fun_finsetSum (Finset.Icc 1 t) hsum_int) hremW_int,
        heval_sum]
      ring
    refine ⟨hw_int, ?_⟩
    rw [hdiff_eq]
    calc ‖∫ᵛ p, remW p ∂[ContinuousLinearMap.mul ℝ ℂ; μ]‖
        ≤ ∫ p, ‖remW p‖ ∂μ.variation := norm_vectorMeasure_integral_le μ remW
      _ ≤ ∫ p, maj p ∂μ.variation :=
          integral_mono_ae hremW_int.norm hmaj_int hremW_dom
      _ = (∫ p, ‖y - x‖ ^ ((t : ℝ) + 1) / (‖p.2 - y‖ ^ (α : ℝ) * ‖p.1 - y‖ ^ (1 : ℝ))
              ∂μ.variation) +
            (∫ p, ‖y - x‖ ^ ((t : ℝ) + 1) / (‖p.2 - y‖ ^ (1 : ℝ) * ‖p.1 - y‖ ^ (α : ℝ))
              ∂μ.variation) :=
          integral_add hint₅ hint₆
      _ < δ / 2 + δ / 2 := add_lt_add hlt₅ hlt₆
      _ = δ := add_halves δ

/-- **Bounds on `c(y)` (Theorem 7):** if `μ` is supported on `closure U ×ˢ closure U` and
represents the `t`-th order bounded point derivation (`1 ≤ t`) on `AnalyticLittleHolder U α` at
`x ∈ frontier U`, then for every `δ > 0` there is a set `E` with full area density at `x` such that
for all `y ∈ E`, `evalWeightKernel α x y t` is `μ`-integrable and
`(t ! : ℝ) - δ < ‖evalWeight μ α x y t‖ < (t ! : ℝ) + δ`. -/
theorem exists_fullAreaDensityAt_evalWeight {U : Set ℂ} (hUop : IsOpen U)
    (hUbd : Bornology.IsBounded U) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {x : ℂ} (hx : x ∈ frontier U) {t : ℕ} (ht1 : 1 ≤ t)
    (ht : AdmitsBoundedPointDerivationAt U α x t) {μ : ComplexMeasure (ℂ × ℂ)}
    (hsupp : μ.variation (closure U ×ˢ closure U)ᶜ = 0)
    (hrep : ∀ f : AnalyticLittleHolder U α,
      pointDerivCLM hUop
        (Set.nonempty_iff_ne_empty.2 fun h ↦ by rw [h, frontier_empty] at hx; exact hx)
        hα0 hα1 hx ht f =
        ∫ᵛ p, HolderSpace.diffQuotKernel α (f.evalClosure hα0) p
          ∂[ContinuousLinearMap.mul ℝ ℂ; μ])
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ E : Set ℂ, HasFullAreaDensityAt E x ∧
      ∀ y ∈ E, μ.Integrable (evalWeightKernel α x y t) ∧
        (t ! : ℝ) - δ < ‖evalWeight μ α x y t‖ ∧ ‖evalWeight μ α x y t‖ < (t ! : ℝ) + δ := by
  let E : Set ℂ :=
    exceptionalSublevel₅ μ.variation x t α (δ / 2) ∩
      exceptionalSublevel₆ μ.variation x t α (δ / 2)
  refine ⟨E, ?_, fun y hy ↦ ?_⟩
  · have hm₅ := (measurableSet_exceptionalSublevel₅ μ.variation x t α (δ / 2)).nullMeasurableSet
      (μ := volume)
    exact (exceptionalSublevel₅_hasFullAreaDensityAt μ.variation x ht1 hα0 hα1
      (half_pos hδ)).inter hm₅
      (exceptionalSublevel₆_hasFullAreaDensityAt μ.variation x ht1 hα0 hα1 (half_pos hδ))
  · obtain ⟨hint, hdist⟩ :=
      evalWeight_sub_factorial_lt hUop hUbd hα0 hα1 hx ht1 ht hsupp hrep hδ hy.1 hy.2
    refine ⟨hint, ?_, ?_⟩
    · have htri : ‖(t ! : ℂ)‖ - ‖evalWeight μ α x y t - (t ! : ℂ)‖ ≤
          ‖evalWeight μ α x y t‖ := by
        have h := norm_add_le (evalWeight μ α x y t) ((t ! : ℂ) - evalWeight μ α x y t)
        rw [add_sub_cancel, norm_sub_rev] at h
        linarith
      have hfac : ‖(t ! : ℂ)‖ = (t ! : ℝ) := Complex.norm_natCast _
      linarith
    · have htri : ‖evalWeight μ α x y t‖ ≤
          ‖(t ! : ℂ)‖ + ‖evalWeight μ α x y t - (t ! : ℂ)‖ := by
        calc ‖evalWeight μ α x y t‖
            = ‖(t ! : ℂ) + (evalWeight μ α x y t - (t ! : ℂ))‖ := by ring_nf
          _ ≤ ‖(t ! : ℂ)‖ + ‖evalWeight μ α x y t - (t ! : ℂ)‖ := norm_add_le _ _
      have hfac : ‖(t ! : ℂ)‖ = (t ! : ℝ) := Complex.norm_natCast _
      linarith

end BoundsOnCY

/-! ### 3. Approximate Taylor theorem (Theorem 8) -/

section ApproximateTaylorTheorem

/-- **Approximate Taylor theorem for `A_α(U)` (Theorem 8):** let `U ⊆ ℂ` be bounded and
open, `0 < α < 1`, `x ∈ frontier U`, and `1 ≤ t`, and suppose `AnalyticLittleHolder U α` admits
a `t`-th order bounded point derivation at `x`. Then for every `ε > 0`, there exists a set
`E ⊆ closure U` with full area density at `x` such that for all `y ∈ E` and every
`f : AnalyticLittleHolder U α`,
`‖(taylorRemainder ... f).evalClosure hα0 y‖ ≤ ε * ‖y - x‖ ^ t * ‖f‖`. -/
theorem approximate_taylor {U : Set ℂ} (hUop : IsOpen U) (hUbd : Bornology.IsBounded U)
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) {x : ℂ} (hx : x ∈ frontier U)
    {t : ℕ} (ht1 : 1 ≤ t) (ht : AdmitsBoundedPointDerivationAt U α x t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set ℂ, HasFullAreaDensityAt E x ∧ E ⊆ closure U ∧
      ∀ y ∈ E, ∀ f : AnalyticLittleHolder U α,
        ‖(AnalyticLittleHolder.taylorRemainder hUop hUbd
            (Set.nonempty_iff_ne_empty.2 fun h ↦ by rw [h, frontier_empty] at hx; exact hx)
            hα0 hα1 hx ht f).evalClosure hα0 y‖ ≤
          ε * ‖y - x‖ ^ t * ‖f‖ := by
  have hUne : U.Nonempty :=
    Set.nonempty_iff_ne_empty.2 fun h ↦ by rw [h, frontier_empty] at hx; exact hx
  obtain ⟨μ, hsupp, hdiag, haxis, hrep⟩ :=
    exists_deLeeuw_pointDerivCLM hUop hUbd hUne hα0 hα1 hx ht1 ht
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_norm_taylorRemainder_le hUop hUbd hUne hα0 hα1 hx ht
  let ε' : ℝ := ε / C
  have hε' : 0 < ε' := div_pos hε hC_pos
  let δ : ℝ := min (ε' / 10) (1 / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  let E : Set ℂ := exceptionalSetInter μ.variation x t α δ
  have hE_dens : HasFullAreaDensityAt E x :=
    exceptionalSetInter_hasFullAreaDensityAt μ.variation haxis ht1 hα0 hα1 hδ
  have hmem_core : ∀ y ∈ E, y ∈ closure U ∧
      ∀ g : AnalyticLittleHolder U α,
        (∀ (r : ℕ) (hr : r ≤ t),
          pointDerivCLM hUop hUne hα0 hα1 hx (ht.of_le hUop hUbd hα0 hα1 hx hr) g = 0) →
        ‖g.evalClosure hα0 y‖ ≤ ε' * ‖y - x‖ ^ t * ‖g‖ := by
    intro y hy
    by_cases hyx : y = x
    · subst hyx
      refine ⟨frontier_subset_closure hx, fun g hg ↦ ?_⟩
      have hgx : g.evalClosure hα0 y = 0 := by
        rw [← pointDerivCLM_zero_eq_evalClosure hUop hUne hα0 hα1 hx
          (ht.of_le hUop hUbd hα0 hα1 hx (Nat.zero_le t))]
        exact hg 0 (Nat.zero_le t)
      rw [hgx, norm_zero]
      positivity
    · obtain ⟨hy₁, hy₂, hy₃, hy₄, hy₅, hy₆⟩ := mem_exceptionalSetInter.1 hy
      have hδ_le_eps : δ ≤ ε' / 10 := min_le_left _ _
      have hδ_le_q : δ ≤ 1 / 4 := min_le_right _ _
      have hy₅_q : y ∈ exceptionalSublevel₅ μ.variation x t α ((1 / 2 : ℝ) / 2) := by
        rw [mem_exceptionalSublevel₅]
        exact (mem_exceptionalSublevel₅.1 hy₅).trans_le (ENNReal.ofReal_le_ofReal (by linarith))
      have hy₆_q : y ∈ exceptionalSublevel₆ μ.variation x t α ((1 / 2 : ℝ) / 2) := by
        rw [mem_exceptionalSublevel₆]
        exact (mem_exceptionalSublevel₆.1 hy₆).trans_le (ENNReal.ofReal_le_ofReal (by linarith))
      obtain ⟨hint_c, hcy_dist⟩ :=
        evalWeight_sub_factorial_lt hUop hUbd hα0 hα1 hx ht1 ht hsupp hrep
          (by norm_num : (0 : ℝ) < 1 / 2) hy₅_q hy₆_q
      have hcy_lb : (1 / 2 : ℝ) < ‖evalWeight μ α x y t‖ := by
        have htri : ‖(t ! : ℂ)‖ - ‖evalWeight μ α x y t - (t ! : ℂ)‖ ≤
            ‖evalWeight μ α x y t‖ := by
          have h := norm_add_le (evalWeight μ α x y t) ((t ! : ℂ) - evalWeight μ α x y t)
          rw [add_sub_cancel, norm_sub_rev] at h
          linarith
        have hfac : (1 : ℝ) ≤ (t ! : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos t)
        have hnorm_fac : ‖(t ! : ℂ)‖ = (t ! : ℝ) := Complex.norm_natCast _
        linarith
      have hcy_ne : evalWeight μ α x y t ≠ 0 := norm_pos_iff.mp (by linarith)
      have hcy_inv_le : ‖(evalWeight μ α x y t)⁻¹‖ ≤ 2 := by
        rw [norm_inv]
        exact (inv_anti₀ (by positivity) hcy_lb.le).trans_eq (by norm_num)
      have hy₁_top : (∫⁻ p : ℂ × ℂ, ‖y - x‖ₑ / ‖p.1 - y‖ₑ ∂μ.variation) < ⊤ :=
        (mem_exceptionalSublevel₁.1 hy₁).trans_le le_top
      have hy₃_top : (∫⁻ p : ℂ × ℂ,
          ‖y - x‖ₑ / (‖p.2 - y‖ₑ ^ (1 - (α : ℝ)) * ‖p.1 - y‖ₑ ^ (α : ℝ)) ∂μ.variation) < ⊤ :=
        (mem_exceptionalSublevel₃.1 hy₃).trans_le le_top
      obtain ⟨hy_cl, hrep_all⟩ :=
        integral_rep_of_boundedPointDerivation hUop hUbd hUne hα0 hα1 hx ht hsupp hdiag hrep
          hyx hy₁_top hy₃_top hint_c hcy_ne
      refine ⟨hy_cl, fun g hg ↦ ?_⟩
      obtain ⟨hint_rep, hg_rep⟩ := hrep_all g
      have hgx : g.evalClosure hα0 x = 0 := by
        rw [← pointDerivCLM_zero_eq_evalClosure hUop hUne hα0 hα1 hx
          (ht.of_le hUop hUbd hα0 hα1 hx (Nat.zero_le t))]
        exact hg 0 (Nat.zero_le t)
      have hα_pos : (0 : ℝ) < (α : ℝ) := hα0
      have h1α_pos : (0 : ℝ) < 1 - (α : ℝ) := sub_pos.2 hα1
      have hα_nn : (0 : ℝ) ≤ (α : ℝ) := hα_pos.le
      have h1α_nn : (0 : ℝ) ≤ 1 - (α : ℝ) := h1α_pos.le
      obtain ⟨hae₁, hint₁, hlt₁⟩ := integrable_of_sublevel₁ hyx hδ hy₁
      obtain ⟨hae₂, hint₂, hlt₂⟩ := integrable_of_lintegral_div_rpow_lt (ν := μ.variation) hyx
        (a := 1 + (α : ℝ)) (b := (α : ℝ)) (c := 1) hα_pos one_pos hδ
        (by simpa [mem_exceptionalSublevel₂] using hy₂)
      obtain ⟨hae₃, hint₃, hlt₃⟩ := integrable_of_lintegral_div_rpow_lt (ν := μ.variation) hyx
        (a := 1) (b := 1 - (α : ℝ)) (c := (α : ℝ)) h1α_pos hα_pos hδ
        (by simpa [mem_exceptionalSublevel₃] using hy₃)
      obtain ⟨hae₄, hint₄, hlt₄⟩ := integrable_of_lintegral_div_rpow_lt (ν := μ.variation) hyx
        (a := 1 + (α : ℝ)) (b := 1) (c := (α : ℝ)) one_pos hα_pos hδ
        (by simpa [mem_exceptionalSublevel₄] using hy₄)
      let g_meas := measurable_evalClosure hUne hα0 hα1 g
      let T₁ : ℂ × ℂ → ℂ := fun p ↦
        @ite ℂ (p.1 = p.2) (Classical.propDecidable _) 0
          ((g.evalClosure hα0 p.1 - g.evalClosure hα0 p.2) /
            ((dist p.1 p.2 ^ (α : ℝ) : ℝ) : ℂ) * ((y - x) ^ (t + 1) / (p.1 - y)))
      let T₂ : ℂ × ℂ → ℂ := fun p ↦
        @ite ℂ (p.1 = p.2) (Classical.propDecidable _) 0
          (g.evalClosure hα0 p.2 * (y - x) ^ (t + 1) * (p.2 - p.1) /
            ((p.1 - y) * (p.2 - y) * ((dist p.1 p.2 ^ (α : ℝ) : ℝ) : ℂ)))
      have hT₁_meas : AEStronglyMeasurable T₁ μ.variation := by
        have hm : Measurable T₁ := by
          refine Measurable.ite measurableSet_diagonal measurable_const ?_
          have hg1 : Measurable (fun p : ℂ × ℂ ↦ g.evalClosure hα0 p.1) :=
            g_meas.comp measurable_fst
          have hg2 : Measurable (fun p : ℂ × ℂ ↦ g.evalClosure hα0 p.2) :=
            g_meas.comp measurable_snd
          fun_prop
        exact hm.aestronglyMeasurable
      have hT₂_meas : AEStronglyMeasurable T₂ μ.variation := by
        have hm : Measurable T₂ := by
          refine Measurable.ite measurableSet_diagonal measurable_const ?_
          have hg2 : Measurable (fun p : ℂ × ℂ ↦ g.evalClosure hα0 p.2) :=
            g_meas.comp measurable_snd
          fun_prop
        exact hm.aestronglyMeasurable
      let H_g : ℝ := (_root_.nnHolderNorm α (g.toHolder : U → ℂ) : ℝ)
      have hHg_le : H_g ≤ ‖g‖ := by
        dsimp only [H_g]
        simpa [TauCeti.HolderSpace.coe_toBoundedContinuousFunction,
          AnalyticLittleHolder.norm_def] using TauCeti.HolderSpace.nnHolderNorm_le g.toHolder
      let maj₁ : ℂ × ℂ → ℝ := fun p ↦
        (‖g‖ * ‖y - x‖ ^ t) * (‖y - x‖ / ‖p.1 - y‖)
      have hmaj₁_int : Integrable maj₁ μ.variation := hint₁.const_mul (‖g‖ * ‖y - x‖ ^ t)
      have hT₁_dom : ∀ᵐ p ∂μ.variation, ‖T₁ p‖ ≤ maj₁ p := by
        filter_upwards [compl_mem_ae_iff.2 hsupp, hae₁] with p hp hp1y
        simp only [compl_compl, Set.mem_prod] at hp
        by_cases h12 : p.1 = p.2
        · simp only [T₁, ite_eq_left h12, norm_zero]
          dsimp only [maj₁]
          positivity
        · have hd_pos : 0 < dist p.1 p.2 := dist_pos.2 h12
          have hdα_pos : 0 < dist p.1 p.2 ^ (α : ℝ) := Real.rpow_pos_of_pos hd_pos _
          have hT₁_eq : T₁ p =
              (g.evalClosure hα0 p.1 - g.evalClosure hα0 p.2) /
                ((dist p.1 p.2 ^ (α : ℝ) : ℝ) : ℂ) * ((y - x) ^ (t + 1) / (p.1 - y)) :=
            ite_eq_right h12
          have hgd := g.norm_evalClosure_sub_le hα0 hp.1 hp.2
          rw [← dist_eq_norm p.1 p.2] at hgd
          have hquot : ‖g.evalClosure hα0 p.1 - g.evalClosure hα0 p.2‖ / dist p.1 p.2 ^ (α : ℝ) ≤
              ‖g‖ :=
            ((div_le_iff₀ hdα_pos).2 hgd).trans hHg_le
          rw [hT₁_eq, norm_mul, norm_div, norm_div, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg hdα_pos.le]
          calc (‖g.evalClosure hα0 p.1 - g.evalClosure hα0 p.2‖ / dist p.1 p.2 ^ (α : ℝ)) *
                (‖y - x‖ ^ (t + 1) / ‖p.1 - y‖)
              ≤ ‖g‖ * (‖y - x‖ ^ (t + 1) / ‖p.1 - y‖) := by gcongr
            _ = maj₁ p := by dsimp only [maj₁]; rw [pow_succ']; ring
      have hT₁_int : μ.Integrable T₁ := hmaj₁_int.mono' hT₁_meas hT₁_dom
      let maj₂ : ℂ × ℂ → ℝ := fun p ↦ (‖g‖ * ‖y - x‖ ^ t) * (
        (‖y - x‖ / ‖p.1 - y‖) +
        (‖y - x‖ ^ (1 + (α : ℝ)) / (‖p.2 - y‖ ^ (α : ℝ) * ‖p.1 - y‖ ^ (1 : ℝ))) +
        (‖y - x‖ ^ (1 : ℝ) / (‖p.2 - y‖ ^ (1 - (α : ℝ)) * ‖p.1 - y‖ ^ (α : ℝ))) +
        (‖y - x‖ ^ (1 + (α : ℝ)) / (‖p.2 - y‖ ^ (1 : ℝ) * ‖p.1 - y‖ ^ (α : ℝ))))
      have hmaj₂_int : Integrable maj₂ μ.variation :=
        (((hint₁.add hint₂).add hint₃).add hint₄).const_mul (‖g‖ * ‖y - x‖ ^ t)
      have hT₂_dom : ∀ᵐ p ∂μ.variation, ‖T₂ p‖ ≤ maj₂ p := by
        filter_upwards [compl_mem_ae_iff.2 hsupp, hae₃] with p hp ⟨hp1y, hp2y⟩
        simp only [compl_compl, Set.mem_prod] at hp
        by_cases h12 : p.1 = p.2
        · simp only [T₂, ite_eq_left h12, norm_zero]
          dsimp only [maj₂]
          positivity
        · have hd_pos : 0 < dist p.1 p.2 := dist_pos.2 h12
          have hdα_pos : 0 < dist p.1 p.2 ^ (α : ℝ) := Real.rpow_pos_of_pos hd_pos _
          have hp1_pos : 0 < ‖p.1 - y‖ := norm_sub_pos_iff.2 hp1y
          have hp2_pos : 0 < ‖p.2 - y‖ := norm_sub_pos_iff.2 hp2y
          have hyx_pos : 0 < ‖y - x‖ := norm_sub_pos_iff.2 hyx
          have hT₂_eq : T₂ p =
              g.evalClosure hα0 p.2 * (y - x) ^ (t + 1) * (p.2 - p.1) /
                ((p.1 - y) * (p.2 - y) * ((dist p.1 p.2 ^ (α : ℝ) : ℝ) : ℂ)) :=
            ite_eq_right h12
          have hgw : ‖g.evalClosure hα0 p.2‖ ≤ ‖g‖ * ‖p.2 - x‖ ^ (α : ℝ) := by
            have h := g.norm_evalClosure_sub_le hα0 hp.2 (frontier_subset_closure hx)
            rw [hgx, sub_zero] at h
            exact h.trans (mul_le_mul_of_nonneg_right hHg_le (by positivity))
          have hwx_rpow : ‖p.2 - x‖ ^ (α : ℝ) ≤
              ‖p.2 - y‖ ^ (α : ℝ) + ‖y - x‖ ^ (α : ℝ) := by
            have hle : ‖p.2 - x‖ ≤ ‖p.2 - y‖ + ‖y - x‖ := by
              calc ‖p.2 - x‖ = ‖(p.2 - y) + (y - x)‖ := by ring_nf
                _ ≤ ‖p.2 - y‖ + ‖y - x‖ := norm_add_le _ _
            calc ‖p.2 - x‖ ^ (α : ℝ) ≤ (‖p.2 - y‖ + ‖y - x‖) ^ (α : ℝ) :=
                  Real.rpow_le_rpow (norm_nonneg _) hle hα_nn
              _ ≤ ‖p.2 - y‖ ^ (α : ℝ) + ‖y - x‖ ^ (α : ℝ) :=
                  Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hα_nn hα1.le
          have hwz_rpow : dist p.1 p.2 ^ (1 - (α : ℝ)) ≤
              ‖p.1 - y‖ ^ (1 - (α : ℝ)) + ‖p.2 - y‖ ^ (1 - (α : ℝ)) := by
            have hle : dist p.1 p.2 ≤ ‖p.1 - y‖ + ‖p.2 - y‖ := by
              rw [dist_eq_norm]
              calc ‖p.1 - p.2‖ = ‖(p.1 - y) - (p.2 - y)‖ := by ring_nf
                _ ≤ ‖p.1 - y‖ + ‖p.2 - y‖ := norm_sub_le _ _
            calc dist p.1 p.2 ^ (1 - (α : ℝ))
                ≤ (‖p.1 - y‖ + ‖p.2 - y‖) ^ (1 - (α : ℝ)) :=
                  Real.rpow_le_rpow dist_nonneg hle h1α_nn
              _ ≤ ‖p.1 - y‖ ^ (1 - (α : ℝ)) + ‖p.2 - y‖ ^ (1 - (α : ℝ)) :=
                  Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) h1α_nn
                    (sub_le_self _ hα_nn)
          have hdist_rpow :
              ‖p.2 - p.1‖ / dist p.1 p.2 ^ (α : ℝ) = dist p.1 p.2 ^ (1 - (α : ℝ)) := by
            rw [norm_sub_rev p.2 p.1, ← dist_eq_norm p.1 p.2, Real.rpow_sub hd_pos, Real.rpow_one]
          have hp1_split : ‖p.1 - y‖ = ‖p.1 - y‖ ^ (1 - (α : ℝ)) * ‖p.1 - y‖ ^ (α : ℝ) := by
            rw [← Real.rpow_add hp1_pos, sub_add_cancel, Real.rpow_one]
          have hp2_split : ‖p.2 - y‖ = ‖p.2 - y‖ ^ (1 - (α : ℝ)) * ‖p.2 - y‖ ^ (α : ℝ) := by
            rw [← Real.rpow_add hp2_pos, sub_add_cancel, Real.rpow_one]
          have hyx_split : ‖y - x‖ ^ (1 + (α : ℝ)) = ‖y - x‖ * ‖y - x‖ ^ (α : ℝ) := by
            rw [Real.rpow_add hyx_pos, Real.rpow_one]
          have hq1 : ‖p.2 - y‖ ^ (α : ℝ) * ‖p.2 - y‖ ^ (1 - (α : ℝ)) /
                (‖p.1 - y‖ * ‖p.2 - y‖) = 1 / ‖p.1 - y‖ := by
            have h2 := hp2_pos.ne'
            rw [mul_comm (‖p.2 - y‖ ^ (α : ℝ)), ← hp2_split]
            field_simp
          have hq2 : ‖y - x‖ ^ (α : ℝ) * ‖p.2 - y‖ ^ (1 - (α : ℝ)) /
                (‖p.1 - y‖ * ‖p.2 - y‖) =
              ‖y - x‖ ^ (α : ℝ) / (‖p.2 - y‖ ^ (α : ℝ) * ‖p.1 - y‖ ^ (1 : ℝ)) := by
            have h1 := hp1_pos.ne'
            have h2a := (Real.rpow_pos_of_pos hp2_pos (1 - (α : ℝ))).ne'
            have h2b := (Real.rpow_pos_of_pos hp2_pos (α : ℝ)).ne'
            conv_lhs => rhs; rw [hp2_split]
            rw [Real.rpow_one]
            field_simp
          have hq3 : ‖p.2 - y‖ ^ (α : ℝ) * ‖p.1 - y‖ ^ (1 - (α : ℝ)) /
                (‖p.1 - y‖ * ‖p.2 - y‖) =
              1 / (‖p.2 - y‖ ^ (1 - (α : ℝ)) * ‖p.1 - y‖ ^ (α : ℝ)) := by
            have h1a := (Real.rpow_pos_of_pos hp1_pos (1 - (α : ℝ))).ne'
            have h1b := (Real.rpow_pos_of_pos hp1_pos (α : ℝ)).ne'
            have h2a := (Real.rpow_pos_of_pos hp2_pos (1 - (α : ℝ))).ne'
            have h2b := (Real.rpow_pos_of_pos hp2_pos (α : ℝ)).ne'
            conv_lhs => rhs; rw [hp1_split, hp2_split]
            field_simp
          have hq4 : ‖y - x‖ ^ (α : ℝ) * ‖p.1 - y‖ ^ (1 - (α : ℝ)) /
                (‖p.1 - y‖ * ‖p.2 - y‖) =
              ‖y - x‖ ^ (α : ℝ) / (‖p.2 - y‖ ^ (1 : ℝ) * ‖p.1 - y‖ ^ (α : ℝ)) := by
            have h1a := (Real.rpow_pos_of_pos hp1_pos (1 - (α : ℝ))).ne'
            have h1b := (Real.rpow_pos_of_pos hp1_pos (α : ℝ)).ne'
            have h2 := hp2_pos.ne'
            conv_lhs => rhs; rw [hp1_split]
            rw [Real.rpow_one]
            field_simp
          rw [hT₂_eq, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow,
            Complex.norm_real, Real.norm_of_nonneg hdα_pos.le]
          calc ‖g.evalClosure hα0 p.2‖ * ‖y - x‖ ^ (t + 1) * ‖p.2 - p.1‖ /
                (‖p.1 - y‖ * ‖p.2 - y‖ * dist p.1 p.2 ^ (α : ℝ))
              = ‖g.evalClosure hα0 p.2‖ * ‖y - x‖ ^ (t + 1) *
                  (‖p.2 - p.1‖ / dist p.1 p.2 ^ (α : ℝ)) / (‖p.1 - y‖ * ‖p.2 - y‖) := by ring
            _ ≤ (‖g‖ * (‖p.2 - y‖ ^ (α : ℝ) + ‖y - x‖ ^ (α : ℝ))) * ‖y - x‖ ^ (t + 1) *
                  (‖p.1 - y‖ ^ (1 - (α : ℝ)) + ‖p.2 - y‖ ^ (1 - (α : ℝ))) /
                  (‖p.1 - y‖ * ‖p.2 - y‖) := by
                rw [hdist_rpow]
                gcongr
                exact hgw.trans (mul_le_mul_of_nonneg_left hwx_rpow (norm_nonneg _))
            _ = (‖g‖ * ‖y - x‖ ^ t) * (
                  ‖y - x‖ * (‖p.2 - y‖ ^ (α : ℝ) * ‖p.2 - y‖ ^ (1 - (α : ℝ)) /
                    (‖p.1 - y‖ * ‖p.2 - y‖)) +
                  ‖y - x‖ * (‖y - x‖ ^ (α : ℝ) * ‖p.2 - y‖ ^ (1 - (α : ℝ)) /
                    (‖p.1 - y‖ * ‖p.2 - y‖)) +
                  ‖y - x‖ * (‖p.2 - y‖ ^ (α : ℝ) * ‖p.1 - y‖ ^ (1 - (α : ℝ)) /
                    (‖p.1 - y‖ * ‖p.2 - y‖)) +
                  ‖y - x‖ * (‖y - x‖ ^ (α : ℝ) * ‖p.1 - y‖ ^ (1 - (α : ℝ)) /
                    (‖p.1 - y‖ * ‖p.2 - y‖))) := by
                rw [pow_succ']; ring
            _ = maj₂ p := by
                rw [hq1, hq2, hq3, hq4]
                dsimp only [maj₂]
                simp only [hyx_split, Real.rpow_one]
                ring
      have hT₂_int : μ.Integrable T₂ := hmaj₂_int.mono' hT₂_meas hT₂_dom
      let hjFun : ℕ → AnalyticLittleHolder U α := fun j ↦
        AnalyticLittleHolder.subPow hUbd α hα1 x (t + 1 - j) * g
      let sumTerm : ℕ → ℂ × ℂ → ℂ := fun j p ↦
        (y - x) ^ (j - 1) * HolderSpace.diffQuotKernel α ((hjFun j).evalClosure hα0) p
      have hsum_int : ∀ j ∈ Finset.Icc 1 (t + 1), μ.Integrable (sumTerm j) := fun j _ ↦
        (diffQuotKernel_evalClosure_integrable hUne hα0 hα1 hsupp (hjFun j)).const_mul _
      have hsum_zero :
          (∫ᵛ p, (∑ j ∈ Finset.Icc 1 (t + 1), sumTerm j p)
            ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) = 0 := by
        rw [VectorMeasure.integral_finsetSum (Finset.Icc 1 (t + 1)) hsum_int]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp only [sumTerm, VectorMeasure.integral_const_mul, ← hrep (hjFun j), hjFun]
        rw [pointDerivCLM_subPow_mul_eq_zero_of_vanish hUop hUbd hUne hα0 hα1 hx ht _ hg,
          mul_zero]
      have hkern_ae : evalRepKernel α x y t (g.evalClosure hα0) =ᵐ[μ.variation]
          fun p ↦ (∑ j ∈ Finset.Icc 1 (t + 1), sumTerm j p) + (T₁ p + T₂ p) := by
        filter_upwards [compl_mem_ae_iff.2 hsupp, hae₃] with p hp ⟨hp1y, hp2y⟩
        simp only [compl_compl, Set.mem_prod] at hp
        by_cases h12 : p.1 = p.2
        · have hp' : p = (p.1, p.1) := Prod.ext rfl h12.symm
          have hT₁0 : T₁ (p.1, p.1) = 0 := ite_eq_left rfl
          have hT₂0 : T₂ (p.1, p.1) = 0 := ite_eq_left rfl
          rw [hp', evalRepKernel_self, hT₁0, hT₂0, add_zero, add_zero]
          refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
          dsimp only [sumTerm]
          rw [HolderSpace.diffQuotKernel_self, mul_zero]
        · have hp_mk : p = (p.1, p.2) := Prod.ext rfl rfl
          have hT₁_eq : T₁ p =
              (g.evalClosure hα0 p.1 - g.evalClosure hα0 p.2) /
                ((dist p.1 p.2 ^ (α : ℝ) : ℝ) : ℂ) * ((y - x) ^ (t + 1) / (p.1 - y)) :=
            ite_eq_right h12
          have hT₂_eq : T₂ p =
              g.evalClosure hα0 p.2 * (y - x) ^ (t + 1) * (p.2 - p.1) /
                ((p.1 - y) * (p.2 - y) * ((dist p.1 p.2 ^ (α : ℝ) : ℝ) : ℂ)) := ite_eq_right h12
          rw [hp_mk, evalRepKernel_of_ne α x y t _ h12, hT₁_eq, hT₂_eq,
            sub_pow_mul_inv_sub_mul_diff hp1y hp2y t (g.evalClosure hα0), add_div, Finset.sum_div]
          congr 1
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            dsimp only [sumTerm, hjFun]
            rw [hp_mk, HolderSpace.diffQuotKernel_of_ne h12,
              AnalyticLittleHolder.evalClosure_mul, AnalyticLittleHolder.evalClosure_mul,
              AnalyticLittleHolder.subPow_evalClosure hUbd hα0 hα1 x (t + 1 - j) hp.1,
              AnalyticLittleHolder.subPow_evalClosure hUbd hα0 hα1 x (t + 1 - j) hp.2]
            dsimp only
            ring
          · field_simp [sub_ne_zero.2 hp1y, sub_ne_zero.2 hp2y]
      have hrep_int_val :
          (∫ᵛ p, evalRepKernel α x y t (g.evalClosure hα0) p ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
            (∫ᵛ p, T₁ p ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) +
              ∫ᵛ p, T₂ p ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
        have hT12_int : μ.Integrable (fun p ↦ T₁ p + T₂ p) := hT₁_int.add hT₂_int
        rw [VectorMeasure.integral_congr_ae hkern_ae,
          VectorMeasure.integral_fun_add
            (VectorMeasure.Integrable.fun_finsetSum (Finset.Icc 1 (t + 1)) hsum_int) hT12_int,
          hsum_zero, zero_add, VectorMeasure.integral_fun_add hT₁_int hT₂_int]
      have hnorm₁ : ‖∫ᵛ p, T₁ p ∂[ContinuousLinearMap.mul ℝ ℂ; μ]‖ ≤
          (‖g‖ * ‖y - x‖ ^ t) * (ε' / 10) := by
        calc ‖∫ᵛ p, T₁ p ∂[ContinuousLinearMap.mul ℝ ℂ; μ]‖
            ≤ ∫ p, ‖T₁ p‖ ∂μ.variation := norm_vectorMeasure_integral_le μ T₁
          _ ≤ ∫ p, maj₁ p ∂μ.variation := integral_mono_ae hT₁_int.norm hmaj₁_int hT₁_dom
          _ = (‖g‖ * ‖y - x‖ ^ t) * ∫ p, ‖y - x‖ / ‖p.1 - y‖ ∂μ.variation :=
              integral_const_mul _ _
          _ ≤ (‖g‖ * ‖y - x‖ ^ t) * δ :=
              mul_le_mul_of_nonneg_left hlt₁.le (by positivity)
          _ ≤ (‖g‖ * ‖y - x‖ ^ t) * (ε' / 10) :=
              mul_le_mul_of_nonneg_left hδ_le_eps (by positivity)
      have hnorm₂ : ‖∫ᵛ p, T₂ p ∂[ContinuousLinearMap.mul ℝ ℂ; μ]‖ ≤
          (‖g‖ * ‖y - x‖ ^ t) * (4 * (ε' / 10)) := by
        have hmaj₂_eq : ∫ p, maj₂ p ∂μ.variation =
            (‖g‖ * ‖y - x‖ ^ t) *
              (((∫ p, ‖y - x‖ / ‖p.1 - y‖ ∂μ.variation) +
                (∫ p, ‖y - x‖ ^ (1 + (α : ℝ)) / (‖p.2 - y‖ ^ (α : ℝ) * ‖p.1 - y‖ ^ (1 : ℝ))
                  ∂μ.variation)) +
                (∫ p, ‖y - x‖ ^ (1 : ℝ) / (‖p.2 - y‖ ^ (1 - (α : ℝ)) * ‖p.1 - y‖ ^ (α : ℝ))
                  ∂μ.variation) +
                (∫ p, ‖y - x‖ ^ (1 + (α : ℝ)) / (‖p.2 - y‖ ^ (1 : ℝ) * ‖p.1 - y‖ ^ (α : ℝ))
                  ∂μ.variation)) := by
          have hint12 : Integrable (fun p : ℂ × ℂ ↦
              ‖y - x‖ / ‖p.1 - y‖ +
              ‖y - x‖ ^ (1 + (α : ℝ)) / (‖p.2 - y‖ ^ (α : ℝ) * ‖p.1 - y‖ ^ (1 : ℝ)))
              μ.variation := hint₁.add hint₂
          have hint123 : Integrable (fun p : ℂ × ℂ ↦
              (‖y - x‖ / ‖p.1 - y‖ +
              ‖y - x‖ ^ (1 + (α : ℝ)) / (‖p.2 - y‖ ^ (α : ℝ) * ‖p.1 - y‖ ^ (1 : ℝ))) +
              ‖y - x‖ ^ (1 : ℝ) / (‖p.2 - y‖ ^ (1 - (α : ℝ)) * ‖p.1 - y‖ ^ (α : ℝ)))
              μ.variation := hint12.add hint₃
          dsimp only [maj₂]
          rw [integral_const_mul, integral_add hint123 hint₄, integral_add hint12 hint₃,
            integral_add hint₁ hint₂]
        calc ‖∫ᵛ p, T₂ p ∂[ContinuousLinearMap.mul ℝ ℂ; μ]‖
            ≤ ∫ p, ‖T₂ p‖ ∂μ.variation := norm_vectorMeasure_integral_le μ T₂
          _ ≤ ∫ p, maj₂ p ∂μ.variation := integral_mono_ae hT₂_int.norm hmaj₂_int hT₂_dom
          _ = (‖g‖ * ‖y - x‖ ^ t) * _ := hmaj₂_eq
          _ ≤ (‖g‖ * ‖y - x‖ ^ t) * ((δ + δ) + δ + δ) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact add_le_add (add_le_add (add_le_add hlt₁.le hlt₂.le) hlt₃.le) hlt₄.le
          _ = (‖g‖ * ‖y - x‖ ^ t) * (4 * δ) := by ring
          _ ≤ (‖g‖ * ‖y - x‖ ^ t) * (4 * (ε' / 10)) := by gcongr
      calc ‖g.evalClosure hα0 y‖
          = ‖(evalWeight μ α x y t)⁻¹‖ *
              ‖∫ᵛ p, evalRepKernel α x y t (g.evalClosure hα0) p
                ∂[ContinuousLinearMap.mul ℝ ℂ; μ]‖ := by rw [hg_rep, norm_mul]
        _ = ‖(evalWeight μ α x y t)⁻¹‖ *
              ‖(∫ᵛ p, T₁ p ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) +
                ∫ᵛ p, T₂ p ∂[ContinuousLinearMap.mul ℝ ℂ; μ]‖ := by rw [hrep_int_val]
        _ ≤ 2 * (‖∫ᵛ p, T₁ p ∂[ContinuousLinearMap.mul ℝ ℂ; μ]‖ +
              ‖∫ᵛ p, T₂ p ∂[ContinuousLinearMap.mul ℝ ℂ; μ]‖) :=
            mul_le_mul hcy_inv_le (norm_add_le _ _) (norm_nonneg _) zero_le_two
        _ ≤ 2 * ((‖g‖ * ‖y - x‖ ^ t) * (ε' / 10) +
              (‖g‖ * ‖y - x‖ ^ t) * (4 * (ε' / 10))) := by gcongr
        _ = ε' * ‖y - x‖ ^ t * ‖g‖ := by ring
  refine ⟨E, hE_dens, fun y hy ↦ (hmem_core y hy).1, fun y hy f ↦ ?_⟩
  let g := AnalyticLittleHolder.taylorRemainder hUop hUbd hUne hα0 hα1 hx ht f
  have hg_van : ∀ (r : ℕ) (hr : r ≤ t),
      pointDerivCLM hUop hUne hα0 hα1 hx (ht.of_le hUop hUbd hα0 hα1 hx hr) g = 0 :=
    fun r hr ↦ pointDerivCLM_taylorRemainder_eq_zero hUop hUbd hUne hα0 hα1 hx ht hr f
  have hg_est := (hmem_core y hy).2 g hg_van
  calc ‖g.evalClosure hα0 y‖
      ≤ ε' * ‖y - x‖ ^ t * ‖g‖ := hg_est
    _ ≤ ε' * ‖y - x‖ ^ t * (C * ‖f‖) := by gcongr; exact hC f
    _ = ε * ‖y - x‖ ^ t * ‖f‖ := by
        dsimp only [ε']
        field_simp [hC_pos.ne']

/-- Interior corollary of Theorem 8: on `y ∈ E ∩ U`, the bound applies directly to
`f ⟨y, hy⟩ - ∑ k : Fin (t + 1), (D_k f / k!) * (y - x)^k`. -/
theorem approximate_taylor_of_mem_open {U : Set ℂ} (hUop : IsOpen U) (hUbd : Bornology.IsBounded U)
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) {x : ℂ} (hx : x ∈ frontier U)
    {t : ℕ} (ht1 : 1 ≤ t) (ht : AdmitsBoundedPointDerivationAt U α x t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set ℂ, HasFullAreaDensityAt E x ∧ E ⊆ closure U ∧
      ∀ y ∈ E, ∀ (hy : y ∈ U) (f : AnalyticLittleHolder U α),
        ‖f ⟨y, hy⟩ - ∑ k : Fin (t + 1),
          (pointDerivCLM hUop
              (Set.nonempty_iff_ne_empty.2 fun h ↦ by rw [h, frontier_empty] at hx; exact hx)
            hα0 hα1 hx (ht.of_le hUop hUbd hα0 hα1 hx (Nat.lt_succ_iff.1 k.2)) f /
            (k.1 ! : ℂ)) * (y - x) ^ k.1‖ ≤ ε * ‖y - x‖ ^ t * ‖f‖ := by
  obtain ⟨E, hE_dens, hE_cl, hE_bd⟩ :=
    approximate_taylor hUop hUbd hα0 hα1 hx ht1 ht hε
  refine ⟨E, hE_dens, hE_cl, fun y hy hyU f ↦ ?_⟩
  have hev := AnalyticLittleHolder.taylorRemainder_evalClosure hUop hUbd
    (Set.nonempty_iff_ne_empty.2 fun h ↦ by rw [h, frontier_empty] at hx; exact hx)
    hα0 hα1 hx ht f (subset_closure hyU)
  rw [f.evalClosure_of_mem_U hα0 hyU] at hev
  rw [← hev]
  exact hE_bd y hy f

/-- Concrete joint non-vacuity check on the punctured open unit disc `ball 0 1 \ {0}` at
`x = 0`, `α = 1 / 2`, `t = 1`, `ε = 1 / 2`, and `f = puncturedBallInvSubTwo`. -/
theorem approximate_taylor_puncturedBall_witness :
    let U : Set ℂ := Metric.ball (0 : ℂ) 1 \ {0}
    ∃ (hUop : IsOpen U) (hUbd : Bornology.IsBounded U)
      (hUne : U.Nonempty) (hx : (0 : ℂ) ∈ frontier U)
      (ht : AdmitsBoundedPointDerivationAt U (1 / 2) 0 1),
      ∃ E : Set ℂ, HasFullAreaDensityAt E 0 ∧ E ⊆ closedBall 0 1 ∧
        ∀ y ∈ E, ∀ (hy : y ∈ U),
          ‖puncturedBallInvSubTwo ⟨y, hy⟩ -
              (pointDerivCLM hUop hUne (by norm_num) (by norm_num) hx
                (ht.of_le hUop hUbd (by norm_num) (by norm_num) hx (Nat.zero_le 1))
                puncturedBallInvSubTwo +
              pointDerivCLM hUop hUne (by norm_num) (by norm_num) hx ht
                puncturedBallInvSubTwo * y)‖ ≤
            (1 / 2 : ℝ) * ‖y‖ * ‖puncturedBallInvSubTwo‖ := by
  intro U
  obtain ⟨hUne, hUbd, hUop, hx, ht⟩ :=
    admitsBoundedPointDerivationAt_puncturedBall (α := 1 / 2) (by norm_num) (by norm_num) 1
  obtain ⟨E, hE_dens, hE_cl, hE_bd⟩ :=
    approximate_taylor_of_mem_open hUop hUbd (by norm_num : (0 : ℝ≥0) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ≥0) < 1) hx le_rfl ht (by norm_num : (0 : ℝ) < 1 / 2)
  have hcl_sub : closure U ⊆ closedBall (0 : ℂ) 1 :=
    closure_minimal (sdiff_subset.trans ball_subset_closedBall) isClosed_closedBall
  refine ⟨hUop, hUbd, hUne, hx, ht, E, hE_dens, hE_cl.trans hcl_sub, fun y hy hyU ↦ ?_⟩
  have hspec := hE_bd y hy hyU puncturedBallInvSubTwo
  simpa [Fin.sum_univ_two, Nat.factorial_zero, Nat.factorial_one] using hspec

end ApproximateTaylorTheorem

end Papers.arxiv_2408_02522
