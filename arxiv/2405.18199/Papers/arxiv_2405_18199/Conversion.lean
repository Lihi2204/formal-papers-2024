module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Ashok Cutkosky, "Adam with
   model exponential moving average is effective for nonconvex optimization", arXiv:2405.18199
   (v1), https://arxiv.org/abs/2405.18199v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18199.ConversionBounds

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Discounted-to-Nonconvex Conversion and Causal EMA Variance Bound

This module formalizes Section 3 (`alg:o2nc`, `def:dregret`, `lem:o2nc`, and its Appendix A proof)
together with the shared causal exponential moving average (EMA) variance bound (`lem:variance`)
from Ahn and Cutkosky (`arXiv:2405.18199v1`), under standard Lean axioms. All trajectory, EMA
law, and stochastic integrability definitions and lemmas are re-exported publicly from
`Papers.arxiv_2405_18199.ConversionBounds`.

## Main declarations

* `o2ncComparator`, `o2ncComparator_def`, `norm_o2ncComparator_le`, `inner_sum_o2ncComparator_eq`,
  `o2ncComparator_eq_neg_pow_div`, `measurable_o2ncComparator_o2nc`: optimal bounded comparator for
  the discounted-to-nonconvex conversion.
* `o2nc_averaged_grad_norm_le`: discounted-to-nonconvex conversion lemma.
* `measurable_emaGrad_o2nc`, `integrable_emaGradNorm_o2nc`, `measurable_emaVariance_o2nc`,
  `integrable_emaVariance_o2nc`: measurability and integrability of EMA gradient norms and
  variances.
* `integral_emaVariance_o2nc_le`, `integral_emaVariance_o2nc_le_twelve`: shared causal EMA
  variance bound (`\label{lem:variance}`, sharp constant `2` and paper constant `12`).

## Source correspondence

From `main_neurips.tex` (`arXiv:2405.18199v1`):

* Section 3, `\label{def:dregret}`: re-exported from `ConversionBounds` and
  `Trajectory`.
* Section 3 & Appendix A, `\label{lem:o2nc}` & `\label{pf:lem:o2nc}`: `o2ncComparator`,
  `o2nc_averaged_grad_norm_le`.
* Section 4.1, `\label{lem:variance}`: `integral_emaVariance_o2nc_le`,
  `integral_emaVariance_o2nc_le_twelve`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2405_18199

/-! ### Discounted-to-Nonconvex Conversion (`lem:o2nc`) -/

section DiscountedToNonconvexConversion

/-- Optimal bounded comparator `u_n = -D * S_n / ‖S_n‖` targeting the discounted gradient sum
`S_n = ∑ s < n, β ^ (n - 1 - s) • ∇F(x_{s+1})` (equals `0` when `S_n = 0`). -/
def o2ncComparator {d : ℕ} (D β : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (xs : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) : EuclideanSpace ℝ (Fin d) :=
  -(D / ‖∑ s ∈ Finset.range n, β ^ (n - 1 - s) • gradient F (xs (s + 1))‖) •
    ∑ s ∈ Finset.range n, β ^ (n - 1 - s) • gradient F (xs (s + 1))

/-- Definitional formula for `o2ncComparator`. -/
theorem o2ncComparator_def {d : ℕ} (D β : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (xs : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    o2ncComparator D β F xs n =
      -(D / ‖∑ s ∈ Finset.range n, β ^ (n - 1 - s) • gradient F (xs (s + 1))‖) •
        ∑ s ∈ Finset.range n, β ^ (n - 1 - s) • gradient F (xs (s + 1)) :=
  rfl

/-- Norm bound `‖o2ncComparator D β F xs n‖ ≤ D` for `0 ≤ D`. -/
theorem norm_o2ncComparator_le {d : ℕ} {D : ℝ} (hD : 0 ≤ D) (β : ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (xs : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    ‖o2ncComparator D β F xs n‖ ≤ D := by
  let S := ∑ s ∈ Finset.range n, β ^ (n - 1 - s) • gradient F (xs (s + 1))
  change ‖-(D / ‖S‖) • S‖ ≤ D
  by_cases hS : ‖S‖ = 0
  · simp [hS, hD]
  · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (div_nonneg hD (norm_nonneg S)),
      div_mul_cancel₀ D hS]

/-- Exact pairing identity `⟪∑ s < n, β ^ (n - 1 - s) • ∇F(x_{s+1}), u_n⟫ = -D * ‖...‖`. -/
theorem inner_sum_o2ncComparator_eq {d : ℕ} (D β : ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (xs : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    ⟪∑ s ∈ Finset.range n, β ^ (n - 1 - s) • gradient F (xs (s + 1)),
        o2ncComparator D β F xs n⟫ =
      -D * ‖∑ s ∈ Finset.range n, β ^ (n - 1 - s) • gradient F (xs (s + 1))‖ := by
  let S := ∑ s ∈ Finset.range n, β ^ (n - 1 - s) • gradient F (xs (s + 1))
  change ⟪S, -(D / ‖S‖) • S⟫ = -D * ‖S‖
  by_cases hS : ‖S‖ = 0
  · have hS0 : S = 0 := norm_eq_zero.1 hS
    simp [hS0]
  · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq]
    field_simp [hS]

/-- Equivalent inverse-power form `-D * (∑ s < n, β ^ (-(s+1)) • ∇F(x_{s+1})) / ‖...‖` for
`0 < β`. -/
theorem o2ncComparator_eq_neg_pow_div {d : ℕ} (D : ℝ) {β : ℝ} (hβ : 0 < β)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (xs : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    o2ncComparator D β F xs n =
      -(D / ‖∑ s ∈ Finset.range n, (β ^ (s + 1))⁻¹ • gradient F (xs (s + 1))‖) •
        ∑ s ∈ Finset.range n, (β ^ (s + 1))⁻¹ • gradient F (xs (s + 1)) := by
  let V := ∑ s ∈ Finset.range n, (β ^ (s + 1))⁻¹ • gradient F (xs (s + 1))
  have hS_eq : ∑ s ∈ Finset.range n, β ^ (n - 1 - s) • gradient F (xs (s + 1)) =
      (β ^ n) • V := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsn : s < n := Finset.mem_range.1 hs
    rw [smul_smul]
    congr 1
    have hexp : n - 1 - s + (s + 1) = n := by omega
    conv_rhs => rw [← hexp, pow_add]
    field_simp [pow_ne_zero (s + 1) hβ.ne']
  rw [o2ncComparator_def, hS_eq]
  change -(D / ‖β ^ n • V‖) • (β ^ n • V) = -(D / ‖V‖) • V
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hβ n), smul_smul]
  congr 1
  by_cases hV : ‖V‖ = 0
  · simp [hV]
  · have hβn : β ^ n ≠ 0 := (pow_pos hβ n).ne'
    field_simp [hβn, hV]

/-- Borel measurability of `ω ↦ o2ncComparator D β F (fun s ↦ o2ncX ... s ω) n`. -/
theorem measurable_o2ncComparator_o2nc {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (D β : ℝ) {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Differentiable ℝ F)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (hsto : Measurable (Function.uncurry stoGrad))
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (halg : ∀ k, Measurable (alg k)) (n : ℕ) :
    Measurable (fun ω ↦ o2ncComparator D β F (fun s ↦ o2ncX x₀ stoGrad β alg s ω) n) := by
  have hm_grad : Measurable (gradient F) := measurable_gradient_of_differentiable hF
  have hm_S : Measurable (fun ω ↦ ∑ s ∈ Finset.range n,
      β ^ (n - 1 - s) • gradient F (o2ncX x₀ stoGrad β alg (s + 1) ω)) :=
    Finset.measurable_sum _ fun s _ ↦ (continuous_const_smul _).measurable.comp
      (hm_grad.comp (measurable_o2ncX x₀ stoGrad β alg halg hsto (s + 1)))
  have hm_c : Measurable (fun ω ↦ -(D / ‖∑ s ∈ Finset.range n,
      β ^ (n - 1 - s) • gradient F (o2ncX x₀ stoGrad β alg (s + 1) ω)‖)) :=
    (measurable_const.div hm_S.norm).neg
  exact hm_c.smul hm_S

private lemma o2nc_sum_by_parts (β : ℝ) (f : ℕ → ℝ) :
    ∀ T : ℕ,
      ∑ k ∈ Finset.range T, ∑ s ∈ Finset.range (k + 1), β ^ (k - s) * (1 - β) * (f (s + 1) - f s) =
        (f T - f 0) - ∑ s ∈ Finset.range T, β ^ (T - s) * (f (s + 1) - f s)
  | 0 => by simp
  | T + 1 => by
      have ih := o2nc_sum_by_parts β f T
      rw [Finset.sum_range_succ, ih]
      have hsplit : ∑ s ∈ Finset.range (T + 1), β ^ (T + 1 - s) * (f (s + 1) - f s) =
          β * (∑ s ∈ Finset.range T, β ^ (T - s) * (f (s + 1) - f s)) +
            β * (f (T + 1) - f T) := by
        rw [Finset.sum_range_succ, Nat.add_sub_cancel_left, pow_one, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hsT : s < T := Finset.mem_range.1 hs
        rw [show T + 1 - s = T - s + 1 by omega, pow_succ']
        ring
      have hcur : ∑ s ∈ Finset.range (T + 1), β ^ (T - s) * (1 - β) * (f (s + 1) - f s) =
          (1 - β) * ∑ s ∈ Finset.range T, β ^ (T - s) * (f (s + 1) - f s) +
            (1 - β) * (f (T + 1) - f T) := by
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun s _ ↦ by ring
      rw [hsplit, hcur]
      ring

/-- **Discounted-to-nonconvex conversion lemma**:
for Algorithm 1 run with `β ∈ (0, 1)`, horizon `T > 0`, and any measurable online learner `alg`
with integrable increments `o2ncZ k` (`k < T`), the averaged expected EMA gradient norm satisfies
the bound in terms of `Δ / (DT)`, `(2G + σ) / ((1 - β)T)`, `σ √(1 - β)`, and expected discounted
regrets against `o2ncComparator`. -/
theorem o2nc_averaged_grad_norm_le {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    {ν : Measure 𝒵} {G σ : ℝ} (hF : Assump F x₀ stoGrad ν G σ)
    {β D : ℝ} (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (halg : ∀ k, Measurable (alg k))
    {T : ℕ} (hT : 0 < T) (hD : 0 < D) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hz_int : ∀ k < T, Integrable (o2ncZ x₀ stoGrad β alg k) (o2ncMeasure ν)) :
    (∑ k ∈ Finset.range T,
        ∫ ω, ‖∫ y, gradient F y ∂(emaPointMeasure β
          (fun s ↦ o2ncX x₀ stoGrad β alg s ω) (k + 1))‖ ∂(o2ncMeasure ν)) / (T : ℝ) ≤
      hF.delta / (D * (T : ℝ)) + (2 * G + σ) / ((1 - β) * (T : ℝ)) +
        σ * Real.sqrt (1 - β) +
        (β * ∫ ω, Optimization.discountedRegret β
            (fun s ↦ o2ncG x₀ stoGrad β alg s ω)
            (fun s ↦ o2ncZ x₀ stoGrad β alg s ω) T
            (o2ncComparator D β F (fun s ↦ o2ncX x₀ stoGrad β alg s ω) T)
            ∂(o2ncMeasure ν) +
          (1 - β) * ∑ k ∈ Finset.range T,
            ∫ ω, Optimization.discountedRegret β
              (fun s ↦ o2ncG x₀ stoGrad β alg s ω)
              (fun s ↦ o2ncZ x₀ stoGrad β alg s ω) (k + 1)
              (o2ncComparator D β F (fun s ↦ o2ncX x₀ stoGrad β alg s ω) (k + 1))
              ∂(o2ncMeasure ν)) / (D * (T : ℝ)) := by
  have _ := hF.isProb
  let x := o2ncX x₀ stoGrad β alg
  let z := o2ncZ x₀ stoGrad β alg
  let g := o2ncG x₀ stoGrad β alg
  let u : ℕ → (ℕ → ℝ × 𝒵) → EuclideanSpace ℝ (Fin d) := fun n ω ↦
    o2ncComparator D β F (fun s ↦ x s ω) n
  have hu_meas : ∀ n, Measurable (u n) := fun n ↦
    measurable_o2ncComparator_o2nc D β hF.differentiable x₀ stoGrad hF.measurable_stoGrad
      alg halg n
  have hu_bd : ∀ n ω, ‖u n ω‖ ≤ D := fun n ω ↦ norm_o2ncComparator_le hD.le β F _ n
  let diff : ℕ → (ℕ → ℝ × 𝒵) → ℝ := fun s ω ↦ F (x (s + 1) ω) - F (x s ω)
  have hdiff_int : ∀ s ∈ Finset.range T, Integrable (diff s) (o2ncMeasure ν) := fun s hs ↦
    integrable_sub_o2ncX_of_integrable_o2ncZ hF β alg halg s (hz_int s (Finset.mem_range.1 hs))
  have htel_eq : ∀ ω, F (x T ω) - F x₀ = ∑ s ∈ Finset.range T, diff s ω := fun ω ↦ by
    simpa [diff, x, o2ncX_zero] using (Finset.sum_range_sub (fun s ↦ F (x s ω)) T).symm
  have hF_int : Integrable (fun ω ↦ F (x T ω) - F x₀) (o2ncMeasure ν) := by
    simp_rw [htel_eq]; exact integrable_finsetSum (Finset.range T) hdiff_int
  have hsbp :
      -hF.delta ≤
        ∑ k ∈ Finset.range T, (1 - β) * ∑ s ∈ Finset.range (k + 1),
            β ^ (k - s) * ∫ ω, diff s ω ∂(o2ncMeasure ν) +
          ∑ s ∈ Finset.range T, β ^ (T - s) * ∫ ω, diff s ω ∂(o2ncMeasure ν) := by
    have hdelta_le : -hF.delta ≤ ∫ ω, (F (x T ω) - F x₀) ∂(o2ncMeasure ν) := by
      calc -hF.delta = ∫ _ω, (-hF.delta) ∂(o2ncMeasure ν) := by
            rw [integral_const, probReal_univ, one_smul]
        _ ≤ ∫ ω, (F (x T ω) - F x₀) ∂(o2ncMeasure ν) :=
            integral_mono (integrable_const _) hF_int fun ω ↦ by
              linarith [hF.sub_apply_le_delta (x T ω)]
    have hsum_sbp :
        ∫ ω, (F (x T ω) - F x₀) ∂(o2ncMeasure ν) =
          ∑ k ∈ Finset.range T, (1 - β) * ∑ s ∈ Finset.range (k + 1),
              β ^ (k - s) * ∫ ω, diff s ω ∂(o2ncMeasure ν) +
            ∑ s ∈ Finset.range T, β ^ (T - s) * ∫ ω, diff s ω ∂(o2ncMeasure ν) := by
      have hpt : ∀ ω, F (x T ω) - F x₀ =
          ∑ k ∈ Finset.range T, ∑ s ∈ Finset.range (k + 1),
            (1 - β) * (β ^ (k - s) * diff s ω) +
          ∑ s ∈ Finset.range T, β ^ (T - s) * diff s ω := by
        intro ω
        have h := o2nc_sum_by_parts β (fun s ↦ F (x s ω)) T
        simp only [x, o2ncX_zero] at h
        have h1 : ∑ k ∈ Finset.range T, ∑ s ∈ Finset.range (k + 1),
              β ^ (k - s) * (1 - β) * diff s ω =
            ∑ k ∈ Finset.range T, ∑ s ∈ Finset.range (k + 1),
              (1 - β) * (β ^ (k - s) * diff s ω) :=
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
        linarith
      simp_rw [hpt]
      have hsub_int : ∀ k ∈ Finset.range T,
          Integrable (fun ω ↦ ∑ s ∈ Finset.range (k + 1),
            (1 - β) * (β ^ (k - s) * diff s ω)) (o2ncMeasure ν) := fun k hk ↦
        integrable_finsetSum (Finset.range (k + 1)) fun s hs ↦
          ((hdiff_int s (Finset.mem_range.2 (by
            have := Finset.mem_range.1 hk; have := Finset.mem_range.1 hs; omega))).const_mul
            _).const_mul _
      have hint1 : Integrable (fun ω ↦ ∑ k ∈ Finset.range T, ∑ s ∈ Finset.range (k + 1),
          (1 - β) * (β ^ (k - s) * diff s ω)) (o2ncMeasure ν) :=
        integrable_finsetSum (Finset.range T) hsub_int
      have hint2 : Integrable (fun ω ↦ ∑ s ∈ Finset.range T, β ^ (T - s) * diff s ω)
          (o2ncMeasure ν) :=
        integrable_finsetSum (Finset.range T) fun s hs ↦ (hdiff_int s hs).const_mul _
      rw [integral_add hint1 hint2, integral_finsetSum (Finset.range T) hsub_int,
        integral_finsetSum (Finset.range T) (fun s hs ↦ (hdiff_int s hs).const_mul _)]
      congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [integral_finsetSum (Finset.range (k + 1)) (fun s hs ↦
          ((hdiff_int s (Finset.mem_range.2 (by
            have := Finset.mem_range.1 hk; have := Finset.mem_range.1 hs; omega))).const_mul
            _).const_mul _), Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [integral_const_mul, integral_const_mul]
      · refine Finset.sum_congr rfl fun s _ ↦ integral_const_mul _ _
    linarith
  have hdiff_lin : ∀ s < T, ∫ ω, diff s ω ∂(o2ncMeasure ν) =
      ∫ ω, ⟪gradient F (x (s + 1) ω), z s ω⟫ ∂(o2ncMeasure ν) := fun s hs ↦
    integral_sub_o2ncX_eq_integral_inner hF β alg halg s (hz_int s hs)
  let hm_grad : Measurable (gradient F) := measurable_gradient_of_differentiable hF.differentiable
  have htermA : ∀ k ∈ Finset.range T,
      (1 - β) * ∑ s ∈ Finset.range (k + 1), β ^ (k - s) * ∫ ω, diff s ω ∂(o2ncMeasure ν) ≤
        -D * ∫ ω, ‖∫ y, gradient F y ∂(emaPointMeasure β (fun s ↦ x s ω) (k + 1))‖
            ∂(o2ncMeasure ν) +
          D * G * β ^ (k + 1) +
          D * σ * Real.sqrt (1 - β) +
          (1 - β) * ∫ ω, Optimization.discountedRegret β (fun s ↦ g s ω) (fun s ↦ z s ω)
            (k + 1) (u (k + 1) ω) ∂(o2ncMeasure ν) := by
    intro k hk
    have hkT : k < T := Finset.mem_range.1 hk
    let e : ℕ → (ℕ → ℝ × 𝒵) → EuclideanSpace ℝ (Fin d) := fun s ω ↦
      gradient F (x (s + 1) ω) - g s ω
    have he_int_u : ∀ s ∈ Finset.range (k + 1),
        Integrable (fun ω ↦ ⟪e s ω, -u (k + 1) ω⟫) (o2ncMeasure ν) := by
      intro s _
      have hm_e : Measurable (e s) :=
        (hm_grad.comp (measurable_o2ncX x₀ stoGrad β alg halg hF.measurable_stoGrad (s + 1))).sub
          (measurable_o2ncG x₀ stoGrad β alg halg hF.measurable_stoGrad s)
      have hm_ip : AEStronglyMeasurable (fun ω ↦ ⟪e s ω, -u (k + 1) ω⟫) (o2ncMeasure ν) :=
        (continuous_inner.measurable.comp (hm_e.prodMk (hu_meas (k + 1)).neg)).aestronglyMeasurable
      have hdom : Integrable (fun ω ↦ D * (G + ‖g s ω‖)) (o2ncMeasure ν) :=
        ((integrable_const G).add (integrable_norm_o2ncG hF β alg halg s)).const_mul D
      refine hdom.mono' hm_ip (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      have hgrad_bd : ‖gradient F (x (s + 1) ω)‖ ≤ G := hF.gradNorm_le (x (s + 1) ω)
      have he_bd : ‖e s ω‖ ≤ G + ‖g s ω‖ :=
        (norm_sub_le _ _).trans (add_le_add hgrad_bd le_rfl)
      have hu_neg : ‖-u (k + 1) ω‖ ≤ D := by simpa using hu_bd (k + 1) ω
      calc |⟪e s ω, -u (k + 1) ω⟫|
          ≤ ‖e s ω‖ * ‖-u (k + 1) ω‖ := abs_real_inner_le_norm _ _
        _ ≤ (G + ‖g s ω‖) * D :=
            mul_le_mul he_bd hu_neg (norm_nonneg _) (add_nonneg hF.gradNorm_nonneg (norm_nonneg _))
        _ = D * (G + ‖g s ω‖) := mul_comm _ _
    have hgrad_int_u : ∀ s ∈ Finset.range (k + 1),
        Integrable (fun ω ↦ ⟪gradient F (x (s + 1) ω), u (k + 1) ω⟫) (o2ncMeasure ν) := by
      intro s _
      have hm_ip : AEStronglyMeasurable
          (fun ω ↦ ⟪gradient F (x (s + 1) ω), u (k + 1) ω⟫) (o2ncMeasure ν) :=
        (continuous_inner.measurable.comp
          ((hm_grad.comp (measurable_o2ncX x₀ stoGrad β alg halg hF.measurable_stoGrad
            (s + 1))).prodMk (hu_meas (k + 1)))).aestronglyMeasurable
      refine (integrable_const (G * D)).mono' hm_ip (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hF.gradNorm_le (x (s + 1) ω)) (hu_bd (k + 1) ω)
          (norm_nonneg _) hF.gradNorm_nonneg)
    have hreg_int_s : ∀ s ∈ Finset.range (k + 1),
        Integrable (fun ω ↦ ⟪g s ω, z s ω - u (k + 1) ω⟫) (o2ncMeasure ν) := by
      intro s hs
      have hsT : s < T := by have := Finset.mem_range.1 hs; omega
      simp_rw [inner_sub_right]
      exact (integrable_inner_o2ncG_o2ncZ hF β alg halg s (hz_int s hsT)).sub
        (integrable_inner_o2ncG_const hF β alg halg s (hu_meas (k + 1)) (hu_bd (k + 1)))
    have hdecomp : ∀ s ∈ Finset.range (k + 1),
        ∫ ω, diff s ω ∂(o2ncMeasure ν) =
          ∫ ω, ⟪gradient F (x (s + 1) ω), u (k + 1) ω⟫ ∂(o2ncMeasure ν) +
          ∫ ω, ⟪e s ω, -u (k + 1) ω⟫ ∂(o2ncMeasure ν) +
          ∫ ω, ⟪g s ω, z s ω - u (k + 1) ω⟫ ∂(o2ncMeasure ν) := by
      intro s hs
      have hsT : s < T := by have := Finset.mem_range.1 hs; omega
      rw [hdiff_lin s hsT]
      have hz_orth : ∫ ω, ⟪e s ω, z s ω⟫ ∂(o2ncMeasure ν) = 0 :=
        integral_inner_sub_o2ncG_past_alpha_eq_zero hF β alg halg s
          (v := fun h _ ↦ o2ncZPast x₀ stoGrad β alg s h)
          ((measurable_o2ncZPast x₀ stoGrad β alg halg hF.measurable_stoGrad s).comp measurable_fst)
          (hz_int s hsT)
      have hz_orth_int := integrable_inner_sub_o2ncG_past_alpha hF β alg halg s
        (v := fun h _ ↦ o2ncZPast x₀ stoGrad β alg s h)
        ((measurable_o2ncZPast x₀ stoGrad β alg halg hF.measurable_stoGrad s).comp measurable_fst)
        (hz_int s hsT)
      have hint12 : Integrable (fun ω ↦ ⟪gradient F (x (s + 1) ω), u (k + 1) ω⟫ +
          ⟪e s ω, -u (k + 1) ω⟫) (o2ncMeasure ν) :=
        (hgrad_int_u s hs).add (he_int_u s hs)
      have hint123 : Integrable (fun ω ↦ ⟪gradient F (x (s + 1) ω), u (k + 1) ω⟫ +
          ⟪e s ω, -u (k + 1) ω⟫ + ⟪g s ω, z s ω - u (k + 1) ω⟫) (o2ncMeasure ν) :=
        hint12.add (hreg_int_s s hs)
      have hz_orth_int' : Integrable (fun ω ↦ ⟪e s ω, z s ω⟫) (o2ncMeasure ν) := by
        simpa [e, z, o2ncZ_eq_factor] using hz_orth_int
      have hpt : ∀ ω, ⟪gradient F (x (s + 1) ω), z s ω⟫ =
          (⟪gradient F (x (s + 1) ω), u (k + 1) ω⟫ + ⟪e s ω, -u (k + 1) ω⟫ +
            ⟪g s ω, z s ω - u (k + 1) ω⟫) + ⟪e s ω, z s ω⟫ := by
        intro ω; simp only [e, inner_neg_right, inner_sub_left, inner_sub_right]; ring
      simp_rw [hpt]
      rw [integral_add hint123 hz_orth_int', integral_add hint12 (hreg_int_s s hs),
        integral_add (hgrad_int_u s hs) (he_int_u s hs)]
      linarith
    have hsum_decomp :
        (1 - β) * ∑ s ∈ Finset.range (k + 1), β ^ (k - s) * ∫ ω, diff s ω ∂(o2ncMeasure ν) =
          (1 - β) * ∑ s ∈ Finset.range (k + 1),
              β ^ (k - s) * ∫ ω, ⟪gradient F (x (s + 1) ω), u (k + 1) ω⟫ ∂(o2ncMeasure ν) +
            (1 - β) * ∑ s ∈ Finset.range (k + 1),
              β ^ (k - s) * ∫ ω, ⟪e s ω, -u (k + 1) ω⟫ ∂(o2ncMeasure ν) +
            (1 - β) * ∑ s ∈ Finset.range (k + 1),
              β ^ (k - s) * ∫ ω, ⟪g s ω, z s ω - u (k + 1) ω⟫ ∂(o2ncMeasure ν) := by
      have hrw : ∑ s ∈ Finset.range (k + 1), β ^ (k - s) * ∫ ω, diff s ω ∂(o2ncMeasure ν) =
          ∑ s ∈ Finset.range (k + 1),
            (β ^ (k - s) * ∫ ω, ⟪gradient F (x (s + 1) ω), u (k + 1) ω⟫ ∂(o2ncMeasure ν) +
             β ^ (k - s) * ∫ ω, ⟪e s ω, -u (k + 1) ω⟫ ∂(o2ncMeasure ν) +
             β ^ (k - s) * ∫ ω, ⟪g s ω, z s ω - u (k + 1) ω⟫ ∂(o2ncMeasure ν)) := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [hdecomp s hs]; ring
      rw [hrw, Finset.sum_add_distrib, Finset.sum_add_distrib]
      ring
    have hpiece1 :
        (1 - β) * ∑ s ∈ Finset.range (k + 1),
            β ^ (k - s) * ∫ ω, ⟪gradient F (x (s + 1) ω), u (k + 1) ω⟫ ∂(o2ncMeasure ν) ≤
          -D * ∫ ω, ‖∫ y, gradient F y ∂(emaPointMeasure β (fun s ↦ x s ω) (k + 1))‖
              ∂(o2ncMeasure ν) +
            D * G * β ^ (k + 1) := by
      have hk1_lt : β ^ (k + 1) < 1 := pow_lt_one₀ hβ0.le hβ1 (Nat.succ_ne_zero k)
      have h1β_pos : 0 < 1 - β := sub_pos.2 hβ1
      have h1βk_pos : 0 < 1 - β ^ (k + 1) := sub_pos.2 hk1_lt
      have h_int_sum :
          (1 - β) * ∑ s ∈ Finset.range (k + 1),
              β ^ (k - s) * ∫ ω, ⟪gradient F (x (s + 1) ω), u (k + 1) ω⟫ ∂(o2ncMeasure ν) =
            ∫ ω, -D * (1 - β ^ (k + 1)) *
              ‖∫ y, gradient F y ∂(emaPointMeasure β (fun s ↦ x s ω) (k + 1))‖
                ∂(o2ncMeasure ν) := by
        have h1 :
            (1 - β) * ∑ s ∈ Finset.range (k + 1),
                β ^ (k - s) * ∫ ω, ⟪gradient F (x (s + 1) ω), u (k + 1) ω⟫ ∂(o2ncMeasure ν) =
              ∫ ω, (1 - β) * ⟪∑ s ∈ Finset.range (k + 1),
                  β ^ (k - s) • gradient F (x (s + 1) ω), u (k + 1) ω⟫ ∂(o2ncMeasure ν) := by
          have hfin : ∑ s ∈ Finset.range (k + 1),
              β ^ (k - s) * ∫ ω, ⟪gradient F (x (s + 1) ω), u (k + 1) ω⟫ ∂(o2ncMeasure ν) =
              ∫ ω, ∑ s ∈ Finset.range (k + 1),
                β ^ (k - s) * ⟪gradient F (x (s + 1) ω), u (k + 1) ω⟫ ∂(o2ncMeasure ν) := by
            rw [integral_finsetSum (Finset.range (k + 1))
              (fun s hs ↦ (hgrad_int_u s hs).const_mul _)]
            refine Finset.sum_congr rfl fun s _ ↦ (integral_const_mul _ _).symm
          rw [hfin, ← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
          dsimp only
          congr 1
          rw [sum_inner]
          refine Finset.sum_congr rfl fun s _ ↦ (real_inner_smul_left _ _ _).symm
        rw [h1]
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        dsimp only
        have hu_pair := inner_sum_o2ncComparator_eq D β F (fun s ↦ x s ω) (k + 1)
        simp only [Nat.add_sub_cancel] at hu_pair
        change (1 - β) * ⟪∑ s ∈ Finset.range (k + 1), β ^ (k - s) • gradient F (x (s + 1) ω),
            u (k + 1) ω⟫ = _
        rw [hu_pair]
        have hema : ∫ y, gradient F y ∂(emaPointMeasure β (fun s ↦ x s ω) (k + 1)) =
            ((1 - β) / (1 - β ^ (k + 1))) •
              ∑ s ∈ Finset.range (k + 1), β ^ (k - s) • gradient F (x (s + 1) ω) := by
          rw [integral_emaPointMeasure hβ0 hβ1 _ (by positivity : 0 < k + 1) (gradient F),
            Finset.smul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          simp only [emaWeight_def, Nat.add_sub_cancel, smul_smul]
        rw [hema, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos h1β_pos h1βk_pos)]
        field_simp [h1βk_pos.ne']
      rw [h_int_sum]
      have hema_meas : Measurable (fun ω ↦
          ‖∫ y, gradient F y ∂(emaPointMeasure β (fun s ↦ x s ω) (k + 1))‖) := by
        have hv : Measurable (fun ω ↦
            ∫ y, gradient F y ∂(emaPointMeasure β (fun s ↦ x s ω) (k + 1))) := by
          have hsum_eq : ∀ ω, ∫ y, gradient F y ∂(emaPointMeasure β (fun s ↦ x s ω) (k + 1)) =
              ∑ s ∈ Finset.range (k + 1), emaWeight β (k + 1) s • gradient F (x (s + 1) ω) :=
            fun ω ↦ integral_emaPointMeasure hβ0 hβ1 _ (by positivity : 0 < k + 1) (gradient F)
          simp_rw [hsum_eq]
          exact Finset.measurable_sum _ fun s _ ↦ (continuous_const_smul _).measurable.comp
            (hm_grad.comp (measurable_o2ncX x₀ stoGrad β alg halg hF.measurable_stoGrad (s + 1)))
        exact hv.norm
      have hgn_le : ∀ ω, ‖∫ y, gradient F y ∂(emaPointMeasure β (fun s ↦ x s ω) (k + 1))‖ ≤ G := by
        intro ω
        have _ := isProbabilityMeasure_emaPointMeasure hβ0 hβ1 (fun s ↦ x s ω) (Nat.succ_pos k)
        calc ‖∫ y, gradient F y ∂(emaPointMeasure β (fun s ↦ x s ω) (k + 1))‖
            ≤ ∫ y, ‖gradient F y‖ ∂(emaPointMeasure β (fun s ↦ x s ω) (k + 1)) :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _y, G ∂(emaPointMeasure β (fun s ↦ x s ω) (k + 1)) :=
              integral_mono (integrable_emaPointMeasure β _ _ _).norm (integrable_const _)
                fun y ↦ hF.gradNorm_le y
          _ = G := by rw [integral_const, probReal_univ, one_smul]
      have hema_int : Integrable (fun ω ↦
          ‖∫ y, gradient F y ∂(emaPointMeasure β (fun s ↦ x s ω) (k + 1))‖) (o2ncMeasure ν) :=
        Integrable.of_bound hema_meas.aestronglyMeasurable G (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hgn_le ω)
      calc ∫ ω, -D * (1 - β ^ (k + 1)) *
              ‖∫ y, gradient F y ∂(emaPointMeasure β (fun s ↦ x s ω) (k + 1))‖ ∂(o2ncMeasure ν)
          ≤ ∫ ω, (-D * ‖∫ y, gradient F y ∂(emaPointMeasure β (fun s ↦ x s ω) (k + 1))‖ +
              D * G * β ^ (k + 1)) ∂(o2ncMeasure ν) := by
              refine integral_mono (hema_int.const_mul _)
                ((hema_int.const_mul (-D)).add (integrable_const _)) fun ω ↦ ?_
              have hgn := hgn_le ω
              have hmul : D * ‖∫ y, gradient F y ∂(emaPointMeasure β (fun s ↦ x s ω) (k + 1))‖ *
                  β ^ (k + 1) ≤ D * G * β ^ (k + 1) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgn hD.le)
                  (pow_nonneg hβ0.le (k + 1))
              linarith
        _ = -D * ∫ ω, ‖∫ y, gradient F y ∂(emaPointMeasure β (fun s ↦ x s ω) (k + 1))‖
              ∂(o2ncMeasure ν) + D * G * β ^ (k + 1) := by
              rw [integral_add (hema_int.const_mul _) (integrable_const _), integral_const_mul,
                integral_const, probReal_univ, one_smul]
    have hpiece2 :
        (1 - β) * ∑ s ∈ Finset.range (k + 1),
            β ^ (k - s) * ∫ ω, ⟪e s ω, -u (k + 1) ω⟫ ∂(o2ncMeasure ν) ≤
          D * σ * Real.sqrt (1 - β) := by
      let S_k := fun ω ↦ ∑ s ∈ Finset.range (k + 1), β ^ (k - s) • e s ω
      have hm_S : Measurable S_k := Finset.measurable_sum _ fun s _ ↦
        (continuous_const_smul _).measurable.comp
          ((hm_grad.comp (measurable_o2ncX x₀ stoGrad β alg halg hF.measurable_stoGrad
            (s + 1))).sub (measurable_o2ncG x₀ stoGrad β alg halg hF.measurable_stoGrad s))
      have hint_S2 : Integrable (fun ω ↦ ‖S_k ω‖ ^ 2) (o2ncMeasure ν) := by
        have hdom : Integrable (fun ω ↦ ((k + 1 : ℕ) : ℝ) * ∑ s ∈ Finset.range (k + 1),
            (β ^ (k - s)) ^ 2 * ‖e s ω‖ ^ 2) (o2ncMeasure ν) :=
          (integrable_finsetSum (Finset.range (k + 1)) fun s _ ↦
            (integrable_norm_sq_sub_o2ncG hF β alg halg s).const_mul _).const_mul _
        refine hdom.mono' (hm_S.norm.pow_const 2).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        calc ‖S_k ω‖ ^ 2 ≤ (∑ s ∈ Finset.range (k + 1), ‖β ^ (k - s) • e s ω‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
          _ ≤ ((Finset.range (k + 1)).card : ℝ) * ∑ s ∈ Finset.range (k + 1),
                ‖β ^ (k - s) • e s ω‖ ^ 2 :=
              sq_sum_le_card_mul_sum_sq
          _ = ((k + 1 : ℕ) : ℝ) * ∑ s ∈ Finset.range (k + 1), (β ^ (k - s)) ^ 2 * ‖e s ω‖ ^ 2 := by
              rw [Finset.card_range]
              congr 1
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have hint_S1 : Integrable (fun ω ↦ ‖S_k ω‖) (o2ncMeasure ν) := by
        have hpt : ∀ ω, ‖S_k ω‖ ≤ 1 + ‖S_k ω‖ ^ 2 := fun ω ↦ by nlinarith [sq_nonneg (‖S_k ω‖ - 1)]
        refine ((integrable_const (1 : ℝ)).add hint_S2).mono' hm_S.norm.aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact hpt ω
      have h_eq_S' :
          ∑ s ∈ Finset.range (k + 1), β ^ (k - s) * ∫ ω, ⟪e s ω, -u (k + 1) ω⟫ ∂(o2ncMeasure ν) =
            ∫ ω, ⟪S_k ω, -u (k + 1) ω⟫ ∂(o2ncMeasure ν) := by
        have h1 : ∑ s ∈ Finset.range (k + 1),
            β ^ (k - s) * ∫ ω, ⟪e s ω, -u (k + 1) ω⟫ ∂(o2ncMeasure ν) =
            ∫ ω, ∑ s ∈ Finset.range (k + 1),
              β ^ (k - s) * ⟪e s ω, -u (k + 1) ω⟫ ∂(o2ncMeasure ν) := by
          rw [integral_finsetSum (Finset.range (k + 1)) (fun s hs ↦ (he_int_u s hs).const_mul _)]
          refine Finset.sum_congr rfl fun s _ ↦ (integral_const_mul _ _).symm
        rw [h1]
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        dsimp only [S_k]
        rw [sum_inner]
        refine Finset.sum_congr rfl fun s _ ↦ (real_inner_smul_left _ _ _).symm
      have hint_ip : Integrable (fun ω ↦ ⟪S_k ω, -u (k + 1) ω⟫) (o2ncMeasure ν) := by
        have hm_ip : AEStronglyMeasurable (fun ω ↦ ⟪S_k ω, -u (k + 1) ω⟫) (o2ncMeasure ν) :=
          (continuous_inner.measurable.comp
            (hm_S.prodMk (hu_meas (k + 1)).neg)).aestronglyMeasurable
        refine (hint_S1.const_mul D).mono' hm_ip (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_left (by simpa using hu_bd (k + 1) ω) (norm_nonneg _)).trans_eq
            (mul_comm _ _))
      have hbd1 : ∫ ω, ⟪S_k ω, -u (k + 1) ω⟫ ∂(o2ncMeasure ν) ≤
          D * ∫ ω, ‖S_k ω‖ ∂(o2ncMeasure ν) := by
        rw [← integral_const_mul]
        refine integral_mono hint_ip (hint_S1.const_mul D) fun ω ↦ ?_
        calc ⟪S_k ω, -u (k + 1) ω⟫ ≤ ‖S_k ω‖ * ‖-u (k + 1) ω‖ := real_inner_le_norm _ _
          _ ≤ ‖S_k ω‖ * D := mul_le_mul_of_nonneg_left (by simpa using hu_bd (k + 1) ω)
              (norm_nonneg _)
          _ = D * ‖S_k ω‖ := mul_comm _ _
      have hS2_le : ∫ ω, ‖S_k ω‖ ^ 2 ∂(o2ncMeasure ν) ≤ σ ^ 2 / (1 - β ^ 2) := by
        simpa [S_k, e, Nat.add_sub_cancel] using
          integral_sum_sub_o2ncG_norm_sq_le hF hβ0.le hβ1 alg halg (k + 1)
      have hS1_le : ∫ ω, ‖S_k ω‖ ∂(o2ncMeasure ν) ≤ σ / Real.sqrt (1 - β ^ 2) := by
        have hsq : (∫ ω, ‖S_k ω‖ ∂(o2ncMeasure ν)) ^ 2 ≤ (σ / Real.sqrt (1 - β ^ 2)) ^ 2 := by
          rw [div_pow, Real.sq_sqrt (by nlinarith : 0 ≤ 1 - β ^ 2)]
          exact (sq_integral_le_integral_sq hint_S1 hint_S2).trans hS2_le
        have hnn1 : 0 ≤ ∫ ω, ‖S_k ω‖ ∂(o2ncMeasure ν) := integral_nonneg fun _ ↦ norm_nonneg _
        have hnn2 : 0 ≤ σ / Real.sqrt (1 - β ^ 2) :=
          div_nonneg hF.sigma_nonneg (Real.sqrt_nonneg _)
        nlinarith
      rw [h_eq_S']
      have h1β_pos : 0 < 1 - β := sub_pos.2 hβ1
      have h1pβ_pos : 0 < 1 + β := by linarith
      have hsqrt_id : (1 - β) / Real.sqrt (1 - β ^ 2) =
          Real.sqrt (1 - β) / Real.sqrt (1 + β) := by
        rw [show 1 - β ^ 2 = (1 - β) * (1 + β) by ring, Real.sqrt_mul h1β_pos.le]
        have hs1 : Real.sqrt (1 - β) ≠ 0 := (Real.sqrt_pos.2 h1β_pos).ne'
        have hs2 : Real.sqrt (1 + β) ≠ 0 := (Real.sqrt_pos.2 h1pβ_pos).ne'
        calc (1 - β) / (Real.sqrt (1 - β) * Real.sqrt (1 + β))
            = (Real.sqrt (1 - β) * Real.sqrt (1 - β)) /
                (Real.sqrt (1 - β) * Real.sqrt (1 + β)) := by
              rw [Real.mul_self_sqrt h1β_pos.le]
          _ = Real.sqrt (1 - β) / Real.sqrt (1 + β) := by field_simp [hs1, hs2]
      have hsqrt_le : Real.sqrt (1 - β) / Real.sqrt (1 + β) ≤ Real.sqrt (1 - β) :=
        div_le_self (Real.sqrt_nonneg _) (Real.one_le_sqrt.mpr (by linarith))
      calc (1 - β) * ∫ ω, ⟪S_k ω, -u (k + 1) ω⟫ ∂(o2ncMeasure ν)
          ≤ (1 - β) * (D * ∫ ω, ‖S_k ω‖ ∂(o2ncMeasure ν)) :=
              mul_le_mul_of_nonneg_left hbd1 h1β_pos.le
        _ ≤ (1 - β) * (D * (σ / Real.sqrt (1 - β ^ 2))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS1_le hD.le) h1β_pos.le
        _ = D * σ * ((1 - β) / Real.sqrt (1 - β ^ 2)) := by ring
        _ ≤ D * σ * Real.sqrt (1 - β) := by
              rw [hsqrt_id]
              exact mul_le_mul_of_nonneg_left hsqrt_le (mul_nonneg hD.le hF.sigma_nonneg)
    have hpiece3 :
        (1 - β) * ∑ s ∈ Finset.range (k + 1),
            β ^ (k - s) * ∫ ω, ⟪g s ω, z s ω - u (k + 1) ω⟫ ∂(o2ncMeasure ν) =
          (1 - β) * ∫ ω, Optimization.discountedRegret β (fun s ↦ g s ω) (fun s ↦ z s ω)
            (k + 1) (u (k + 1) ω) ∂(o2ncMeasure ν) := by
      congr 1
      simp_rw [Optimization.discountedRegret_def]
      rw [integral_finsetSum (Finset.range (k + 1)) (fun s hs ↦ (hreg_int_s s hs).const_mul _)]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Nat.add_sub_cancel, integral_const_mul]
    linarith [hsum_decomp, hpiece1, hpiece2, hpiece3]
  have htermB :
      ∑ s ∈ Finset.range T, β ^ (T - s) * ∫ ω, diff s ω ∂(o2ncMeasure ν) ≤
        β * ∫ ω, Optimization.discountedRegret β (fun s ↦ g s ω) (fun s ↦ z s ω) T
            (u T ω) ∂(o2ncMeasure ν) +
          D * (G + σ) / (1 - β) := by
    have hreg_int_T : ∀ s ∈ Finset.range T,
        Integrable (fun ω ↦ ⟪g s ω, z s ω - u T ω⟫) (o2ncMeasure ν) := by
      intro s hs
      simp_rw [inner_sub_right]
      exact (integrable_inner_o2ncG_o2ncZ hF β alg halg s (hz_int s (Finset.mem_range.1 hs))).sub
        (integrable_inner_o2ncG_const hF β alg halg s (hu_meas T) (hu_bd T))
    have hB_decomp :
        ∑ s ∈ Finset.range T, β ^ (T - s) * ∫ ω, diff s ω ∂(o2ncMeasure ν) =
          β * ∫ ω, Optimization.discountedRegret β (fun s ↦ g s ω) (fun s ↦ z s ω) T
              (u T ω) ∂(o2ncMeasure ν) +
            β * ∑ s ∈ Finset.range T, β ^ (T - 1 - s) *
              ∫ ω, ⟪g s ω, u T ω⟫ ∂(o2ncMeasure ν) := by
      simp_rw [Optimization.discountedRegret_def]
      rw [integral_finsetSum (Finset.range T) (fun s hs ↦ (hreg_int_T s hs).const_mul _),
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsT : s < T := Finset.mem_range.1 hs
      rw [hdiff_lin s hsT, ← integral_inner_o2ncG_o2ncZ_eq hF β alg halg s (hz_int s hsT)]
      have hgu := integrable_inner_o2ncG_const hF β alg halg s (hu_meas T) (hu_bd T)
      have hgz := integrable_inner_o2ncG_o2ncZ hF β alg halg s (hz_int s hsT)
      have hsub : ∫ ω, ⟪g s ω, z s ω - u T ω⟫ ∂(o2ncMeasure ν) =
          ∫ ω, ⟪g s ω, z s ω⟫ ∂(o2ncMeasure ν) - ∫ ω, ⟪g s ω, u T ω⟫ ∂(o2ncMeasure ν) := by
        simp_rw [inner_sub_right]; exact integral_sub hgz hgu
      rw [integral_const_mul, hsub, show T - s = T - 1 - s + 1 by omega, pow_succ']
      ring
    have hgu_bd : ∀ s ∈ Finset.range T,
        ∫ ω, ⟪g s ω, u T ω⟫ ∂(o2ncMeasure ν) ≤ D * (G + σ) := by
      intro s _
      have hgu := integrable_inner_o2ncG_const hF β alg halg s (hu_meas T) (hu_bd T)
      calc ∫ ω, ⟪g s ω, u T ω⟫ ∂(o2ncMeasure ν)
          ≤ ∫ ω, D * ‖g s ω‖ ∂(o2ncMeasure ν) := by
              refine integral_mono hgu ((integrable_norm_o2ncG hF β alg halg s).const_mul D)
                fun ω ↦ ?_
              calc ⟪g s ω, u T ω⟫ ≤ ‖g s ω‖ * ‖u T ω‖ := real_inner_le_norm _ _
                _ ≤ ‖g s ω‖ * D := mul_le_mul_of_nonneg_left (hu_bd T ω) (norm_nonneg _)
                _ = D * ‖g s ω‖ := mul_comm _ _
        _ = D * ∫ ω, ‖g s ω‖ ∂(o2ncMeasure ν) := integral_const_mul _ _
        _ ≤ D * (G + σ) := mul_le_mul_of_nonneg_left (integral_norm_o2ncG_le hF β alg halg s)
            hD.le
    have hsum_pow : β * ∑ s ∈ Finset.range T, β ^ (T - 1 - s) * (D * (G + σ)) ≤
        D * (G + σ) / (1 - β) := by
      have hrev : ∑ s ∈ Finset.range T, β ^ (T - 1 - s) = ∑ j ∈ Finset.range T, β ^ j := by
        simpa using Finset.sum_range_reflect (fun j ↦ β ^ j) T
      have h1β_pos : 0 < 1 - β := sub_pos.2 hβ1
      have hne : β - 1 ≠ 0 := sub_ne_zero.2 hβ1.ne
      have hne' : 1 - β ≠ 0 := h1β_pos.ne'
      rw [← Finset.sum_mul, hrev, geom_sum_eq hβ1.ne]
      have hfrac : (β ^ T - 1) / (β - 1) = (1 - β ^ T) / (1 - β) := by
        field_simp [hne, hne']; ring
      rw [hfrac]
      calc β * ((1 - β ^ T) / (1 - β) * (D * (G + σ)))
          = (β * (1 - β ^ T)) * (D * (G + σ)) / (1 - β) := by ring
        _ ≤ 1 * (D * (G + σ)) / (1 - β) := by
            refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
              (mul_nonneg hD.le (add_nonneg hF.gradNorm_nonneg hF.sigma_nonneg))) h1β_pos.le
            have hpow_nn : 0 ≤ β ^ T := pow_nonneg hβ0.le T
            nlinarith
        _ = D * (G + σ) / (1 - β) := by ring
    have hsum_B2 : β * ∑ s ∈ Finset.range T, β ^ (T - 1 - s) *
          ∫ ω, ⟪g s ω, u T ω⟫ ∂(o2ncMeasure ν) ≤ D * (G + σ) / (1 - β) := by
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s hs ↦
        mul_le_mul_of_nonneg_left (hgu_bd s hs) (pow_nonneg hβ0.le _)) hβ0.le).trans hsum_pow
    linarith
  have hsum_A :
      ∑ k ∈ Finset.range T, (1 - β) * ∑ s ∈ Finset.range (k + 1),
          β ^ (k - s) * ∫ ω, diff s ω ∂(o2ncMeasure ν) ≤
        -D * ∑ k ∈ Finset.range T,
            ∫ ω, ‖∫ y, gradient F y ∂(emaPointMeasure β (fun s ↦ x s ω) (k + 1))‖
              ∂(o2ncMeasure ν) +
          D * G / (1 - β) + (T : ℝ) * (D * σ * Real.sqrt (1 - β)) +
          (1 - β) * ∑ k ∈ Finset.range T,
            ∫ ω, Optimization.discountedRegret β (fun s ↦ g s ω) (fun s ↦ z s ω)
              (k + 1) (u (k + 1) ω) ∂(o2ncMeasure ν) := by
    have h1 := Finset.sum_le_sum htermA
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at h1
    have hpull1 : ∑ k ∈ Finset.range T, (-D * ∫ ω, ‖∫ y, gradient F y
          ∂(emaPointMeasure β (fun s ↦ x s ω) (k + 1))‖ ∂(o2ncMeasure ν)) =
        -D * ∑ k ∈ Finset.range T, ∫ ω, ‖∫ y, gradient F y
          ∂(emaPointMeasure β (fun s ↦ x s ω) (k + 1))‖ ∂(o2ncMeasure ν) :=
      (Finset.mul_sum _ _ _).symm
    have hpull2 : ∑ k ∈ Finset.range T, D * G * β ^ (k + 1) =
        D * G * ∑ k ∈ Finset.range T, β ^ (k + 1) := (Finset.mul_sum _ _ _).symm
    have hpull3 : ∑ k ∈ Finset.range T, (1 - β) * ∫ ω, Optimization.discountedRegret β
          (fun s ↦ g s ω) (fun s ↦ z s ω) (k + 1) (u (k + 1) ω) ∂(o2ncMeasure ν) =
        (1 - β) * ∑ k ∈ Finset.range T, ∫ ω, Optimization.discountedRegret β
          (fun s ↦ g s ω) (fun s ↦ z s ω) (k + 1) (u (k + 1) ω) ∂(o2ncMeasure ν) :=
      (Finset.mul_sum _ _ _).symm
    have hgeomA : D * G * ∑ k ∈ Finset.range T, β ^ (k + 1) ≤ D * G / (1 - β) := by
      have h1β_pos : 0 < 1 - β := sub_pos.2 hβ1
      have hne : β - 1 ≠ 0 := sub_ne_zero.2 hβ1.ne
      have hne' : 1 - β ≠ 0 := h1β_pos.ne'
      have hpow : ∑ k ∈ Finset.range T, β ^ (k + 1) = β * ∑ k ∈ Finset.range T, β ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']
      rw [hpow, geom_sum_eq hβ1.ne]
      have hfrac : (β ^ T - 1) / (β - 1) = (1 - β ^ T) / (1 - β) := by
        field_simp [hne, hne']; ring
      rw [hfrac]
      calc D * G * (β * ((1 - β ^ T) / (1 - β)))
          = (β * (1 - β ^ T)) * (D * G) / (1 - β) := by ring
        _ ≤ 1 * (D * G) / (1 - β) := by
            refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
              (mul_nonneg hD.le hF.gradNorm_nonneg)) h1β_pos.le
            have hpow_nn : 0 ≤ β ^ T := pow_nonneg hβ0.le T
            nlinarith
        _ = D * G / (1 - β) := by ring
    linarith
  have hcomb :
      D * ∑ k ∈ Finset.range T,
          ∫ ω, ‖∫ y, gradient F y ∂(emaPointMeasure β (fun s ↦ x s ω) (k + 1))‖
            ∂(o2ncMeasure ν) ≤
        hF.delta + D * (2 * G + σ) / (1 - β) + (T : ℝ) * (D * σ * Real.sqrt (1 - β)) +
          (β * ∫ ω, Optimization.discountedRegret β (fun s ↦ g s ω) (fun s ↦ z s ω) T
              (u T ω) ∂(o2ncMeasure ν) +
            (1 - β) * ∑ k ∈ Finset.range T,
              ∫ ω, Optimization.discountedRegret β (fun s ↦ g s ω) (fun s ↦ z s ω)
                (k + 1) (u (k + 1) ω) ∂(o2ncMeasure ν)) := by
    have h2G : D * G / (1 - β) + D * (G + σ) / (1 - β) = D * (2 * G + σ) / (1 - β) := by ring
    linarith
  have hDT_pos : 0 < D * (T : ℝ) := mul_pos hD (Nat.cast_pos.2 hT)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 hT
  have hdiv :
      (D * ∑ k ∈ Finset.range T,
          ∫ ω, ‖∫ y, gradient F y ∂(emaPointMeasure β (fun s ↦ x s ω) (k + 1))‖
            ∂(o2ncMeasure ν)) / (D * (T : ℝ)) ≤
        (hF.delta + D * (2 * G + σ) / (1 - β) + (T : ℝ) * (D * σ * Real.sqrt (1 - β)) +
          (β * ∫ ω, Optimization.discountedRegret β (fun s ↦ g s ω) (fun s ↦ z s ω) T
              (u T ω) ∂(o2ncMeasure ν) +
            (1 - β) * ∑ k ∈ Finset.range T,
              ∫ ω, Optimization.discountedRegret β (fun s ↦ g s ω) (fun s ↦ z s ω)
                (k + 1) (u (k + 1) ω) ∂(o2ncMeasure ν))) / (D * (T : ℝ)) :=
    div_le_div_of_nonneg_right hcomb hDT_pos.le
  have h1β_ne : 1 - β ≠ 0 := (sub_pos.2 hβ1).ne'
  have hD_ne : D ≠ 0 := hD.ne'
  have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
  calc (∑ k ∈ Finset.range T,
          ∫ ω, ‖∫ y, gradient F y ∂(emaPointMeasure β (fun s ↦ x s ω) (k + 1))‖
            ∂(o2ncMeasure ν)) / (T : ℝ)
      = (D * ∑ k ∈ Finset.range T,
          ∫ ω, ‖∫ y, gradient F y ∂(emaPointMeasure β (fun s ↦ x s ω) (k + 1))‖
            ∂(o2ncMeasure ν)) / (D * (T : ℝ)) := by field_simp [hD_ne, hT_ne]
    _ ≤ _ := hdiv
    _ = hF.delta / (D * (T : ℝ)) + (2 * G + σ) / ((1 - β) * (T : ℝ)) +
          σ * Real.sqrt (1 - β) +
          (β * ∫ ω, Optimization.discountedRegret β (fun s ↦ g s ω) (fun s ↦ z s ω) T
              (u T ω) ∂(o2ncMeasure ν) +
            (1 - β) * ∑ k ∈ Finset.range T,
              ∫ ω, Optimization.discountedRegret β (fun s ↦ g s ω) (fun s ↦ z s ω)
                (k + 1) (u (k + 1) ω) ∂(o2ncMeasure ν)) / (D * (T : ℝ)) := by
          field_simp [hD_ne, hT_ne, h1β_ne]

end DiscountedToNonconvexConversion

/-! ### Shared Causal EMA Variance Bound (`lem:variance`) -/

section CausalEMAVariance

/-- Measurability of the empirical EMA gradient `ω ↦ ∫ y, ∇F y ∂y_{k+1}`. -/
theorem measurable_emaGrad_o2nc {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hFdiff : Differentiable ℝ F)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (hsto : Measurable (Function.uncurry stoGrad))
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (halg : ∀ k, Measurable (alg k)) (k : ℕ) :
    Measurable (fun ω ↦ ∫ y, gradient F y ∂(emaPointMeasure β
      (fun s ↦ o2ncX x₀ stoGrad β alg s ω) (k + 1))) := by
  have hm_grad : Measurable (gradient F) := measurable_gradient_of_differentiable hFdiff
  have heq : ∀ ω, ∫ y, gradient F y ∂(emaPointMeasure β
      (fun s ↦ o2ncX x₀ stoGrad β alg s ω) (k + 1)) =
      ∑ s ∈ Finset.range (k + 1),
        emaWeight β (k + 1) s • gradient F (o2ncX x₀ stoGrad β alg (s + 1) ω) :=
    fun ω ↦ integral_emaPointMeasure hβ0 hβ1 _ (by positivity : 0 < k + 1) (gradient F)
  simp_rw [heq]
  exact Finset.measurable_sum _ fun s _ ↦ (continuous_const_smul _).measurable.comp
    (hm_grad.comp (measurable_o2ncX x₀ stoGrad β alg halg hsto (s + 1)))

/-- Integrability of the norm of the empirical EMA gradient `ω ↦ ‖∫ y, ∇F y ∂y_{k+1}‖`. -/
theorem integrable_emaGradNorm_o2nc {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    {ν : Measure 𝒵} {G σ : ℝ} (hF : Assump F x₀ stoGrad ν G σ)
    (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (halg : ∀ k, Measurable (alg k)) (k : ℕ) :
    Integrable (fun ω ↦ ‖∫ y, gradient F y ∂(emaPointMeasure β
      (fun s ↦ o2ncX x₀ stoGrad β alg s ω) (k + 1))‖) (o2ncMeasure ν) := by
  have _ := hF.isProb
  refine Integrable.of_bound
    ((measurable_emaGrad_o2nc hF.differentiable x₀ stoGrad hF.measurable_stoGrad hβ0 hβ1 alg
      halg k).norm.aestronglyMeasurable) G (Eventually.of_forall fun ω ↦ ?_)
  have _ := isProbabilityMeasure_emaPointMeasure hβ0 hβ1
    (fun s ↦ o2ncX x₀ stoGrad β alg s ω) (Nat.succ_pos k)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  calc ‖∫ y, gradient F y ∂(emaPointMeasure β (fun s ↦ o2ncX x₀ stoGrad β alg s ω) (k + 1))‖
      ≤ ∫ y, ‖gradient F y‖ ∂(emaPointMeasure β (fun s ↦ o2ncX x₀ stoGrad β alg s ω) (k + 1)) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _y, G ∂(emaPointMeasure β (fun s ↦ o2ncX x₀ stoGrad β alg s ω) (k + 1)) :=
        integral_mono (integrable_emaPointMeasure β _ _ _).norm (integrable_const _)
          fun y ↦ hF.gradNorm_le y
    _ = G := by rw [integral_const, probReal_univ, one_smul]

/-- Measurability of the empirical EMA variance `ω ↦ ∫ y, ‖y - x̄_{k+1}‖^2 ∂y_{k+1}`. -/
theorem measurable_emaVariance_o2nc {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (hsto : Measurable (Function.uncurry stoGrad))
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (halg : ∀ k, Measurable (alg k)) (k : ℕ) :
    Measurable (fun ω ↦ ∫ y, ‖y - o2ncXBar x₀ stoGrad β alg (k + 1) ω‖ ^ 2
      ∂(emaPointMeasure β (fun s ↦ o2ncX x₀ stoGrad β alg s ω) (k + 1))) := by
  have heq : ∀ ω, ∫ y, ‖y - o2ncXBar x₀ stoGrad β alg (k + 1) ω‖ ^ 2
      ∂(emaPointMeasure β (fun s ↦ o2ncX x₀ stoGrad β alg s ω) (k + 1)) =
      ∑ s ∈ Finset.range (k + 1), emaWeight β (k + 1) s *
        ‖o2ncX x₀ stoGrad β alg (s + 1) ω - o2ncXBar x₀ stoGrad β alg (k + 1) ω‖ ^ 2 := by
    intro ω
    simpa [smul_eq_mul] using integral_emaPointMeasure hβ0 hβ1
      (fun s ↦ o2ncX x₀ stoGrad β alg s ω) (by positivity : 0 < k + 1)
      (fun y ↦ ‖y - o2ncXBar x₀ stoGrad β alg (k + 1) ω‖ ^ 2)
  simp_rw [heq]
  refine Finset.measurable_sum _ fun s _ ↦ measurable_const.mul ?_
  exact (((measurable_o2ncX x₀ stoGrad β alg halg hsto (s + 1)).sub
    (measurable_o2ncXBar x₀ stoGrad β alg halg hsto (k + 1))).norm).pow_const 2

private lemma abel_pow_sum_identity (β : ℝ) (f : ℕ → ℝ) (hf0 : f 0 = 0) (n : ℕ) :
    (1 - β) * ∑ j ∈ Finset.range n, f j * β ^ j =
      ∑ j ∈ Finset.range n, (f (j + 1) - f j) * β ^ (j + 1) - f n * β ^ n := by
  have htel : ∑ j ∈ Finset.range n, (f (j + 1) * β ^ (j + 1) - f j * β ^ j) =
      f n * β ^ n - f 0 * β ^ 0 := Finset.sum_range_sub (fun j ↦ f j * β ^ j) n
  rw [hf0, zero_mul, sub_zero] at htel
  have hsplit : ∑ j ∈ Finset.range n, (f (j + 1) * β ^ (j + 1) - f j * β ^ j) =
      ∑ j ∈ Finset.range n, (f (j + 1) - f j) * β ^ (j + 1) -
        (1 - β) * ∑ j ∈ Finset.range n, f j * β ^ j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']; ring
  linarith

private lemma sum_mul_succ_pow_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (n : ℕ) :
    (1 - β) * ∑ j ∈ Finset.range n, (j : ℝ) * ((j : ℝ) + 1) * β ^ j ≤
      2 * β * (1 - β ^ n) / (1 - β) ^ 2 := by
  have h1β_pos : 0 < 1 - β := sub_pos.2 hβ1
  have hne : β - 1 ≠ 0 := sub_ne_zero.2 hβ1.ne
  have hne' : 1 - β ≠ 0 := h1β_pos.ne'
  have h1 : (1 - β) * ∑ j ∈ Finset.range n, (j : ℝ) * β ^ j ≤
      β * (1 - β ^ n) / (1 - β) := by
    have hab := abel_pow_sum_identity β (fun j ↦ (j : ℝ)) (by simp) n
    have hT : ∑ j ∈ Finset.range n, (((j + 1 : ℕ) : ℝ) - (j : ℝ)) * β ^ (j + 1) =
        β * ∑ j ∈ Finset.range n, β ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by
        rw [Nat.cast_add, Nat.cast_one, pow_succ']; ring
    have hgeom : β * ∑ j ∈ Finset.range n, β ^ j = β * (1 - β ^ n) / (1 - β) := by
      rw [geom_sum_eq hβ1.ne]
      have hfrac : (β ^ n - 1) / (β - 1) = (1 - β ^ n) / (1 - β) := by
        field_simp [hne, hne']; ring
      rw [hfrac]; ring
    have hnn : 0 ≤ (n : ℝ) * β ^ n := mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hβ0.le n)
    linarith
  have h2 : (1 - β) * ∑ j ∈ Finset.range n, (j : ℝ) * ((j : ℝ) + 1) * β ^ j ≤
      2 * ∑ j ∈ Finset.range n, (j : ℝ) * β ^ j := by
    have hab := abel_pow_sum_identity β (fun j ↦ (j : ℝ) * ((j : ℝ) + 1)) (by simp) n
    have hT : ∑ j ∈ Finset.range n,
        ((((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 1)) - (j : ℝ) * ((j : ℝ) + 1)) * β ^ (j + 1) =
        2 * ∑ j ∈ Finset.range n, ((j : ℝ) + 1) * β ^ (j + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
    have hshift : ∑ j ∈ Finset.range n, ((j : ℝ) + 1) * β ^ (j + 1) =
        ∑ m ∈ Finset.range n, (m : ℝ) * β ^ m + (n : ℝ) * β ^ n := by
      have htel : ∑ j ∈ Finset.range n,
          (((j + 1 : ℕ) : ℝ) * β ^ (j + 1) - (j : ℝ) * β ^ j) =
          (n : ℝ) * β ^ n - 0 := by
        simpa using Finset.sum_range_sub (fun j ↦ (j : ℝ) * β ^ j) n
      rw [Finset.sum_sub_distrib] at htel
      have heq : ∑ j ∈ Finset.range n, ((j : ℝ) + 1) * β ^ (j + 1) =
          ∑ j ∈ Finset.range n, ((j + 1 : ℕ) : ℝ) * β ^ (j + 1) :=
        Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
      rw [heq]; linarith
    have hnn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) * β ^ n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.2 hn1)) (pow_nonneg hβ0.le n)
    have hsub : 2 * (∑ m ∈ Finset.range n, (m : ℝ) * β ^ m + (n : ℝ) * β ^ n) -
        (n : ℝ) * ((n : ℝ) + 1) * β ^ n =
        2 * ∑ m ∈ Finset.range n, (m : ℝ) * β ^ m - (n : ℝ) * ((n : ℝ) - 1) * β ^ n := by ring
    linarith
  have hmul : (1 - β) ^ 2 * ∑ j ∈ Finset.range n, (j : ℝ) * ((j : ℝ) + 1) * β ^ j ≤
      2 * (β * (1 - β ^ n) / (1 - β)) := by
    calc (1 - β) ^ 2 * ∑ j ∈ Finset.range n, (j : ℝ) * ((j : ℝ) + 1) * β ^ j
        = (1 - β) * ((1 - β) * ∑ j ∈ Finset.range n, (j : ℝ) * ((j : ℝ) + 1) * β ^ j) := by ring
      _ ≤ (1 - β) * (2 * ∑ j ∈ Finset.range n, (j : ℝ) * β ^ j) :=
            mul_le_mul_of_nonneg_left h2 h1β_pos.le
      _ = 2 * ((1 - β) * ∑ j ∈ Finset.range n, (j : ℝ) * β ^ j) := by ring
      _ ≤ 2 * (β * (1 - β ^ n) / (1 - β)) := by linarith
  calc (1 - β) * ∑ j ∈ Finset.range n, (j : ℝ) * ((j : ℝ) + 1) * β ^ j
      = ((1 - β) ^ 2 * ∑ j ∈ Finset.range n, (j : ℝ) * ((j : ℝ) + 1) * β ^ j) / (1 - β) := by
          field_simp [hne']
    _ ≤ (2 * (β * (1 - β ^ n) / (1 - β))) / (1 - β) := div_le_div_of_nonneg_right hmul h1β_pos.le
    _ = 2 * β * (1 - β ^ n) / (1 - β) ^ 2 := by field_simp [hne']

private lemma sum_emaWeight_norm_sub_sq {d : ℕ} (w : ℕ → ℝ) (y : ℕ → EuclideanSpace ℝ (Fin d))
    (n : ℕ) (hw : ∑ s ∈ Finset.range n, w s = 1) :
    ∑ s ∈ Finset.range n, w s * ‖y s - ∑ j ∈ Finset.range n, w j • y j‖ ^ 2 =
      ∑ s ∈ Finset.range n, ∑ s' ∈ Finset.range s, w s * w s' * ‖y s - y s'‖ ^ 2 := by
  let xbar := ∑ j ∈ Finset.range n, w j • y j
  have hLHS : ∑ s ∈ Finset.range n, w s * ‖y s - xbar‖ ^ 2 =
      (∑ s ∈ Finset.range n, w s * ‖y s‖ ^ 2) - ‖xbar‖ ^ 2 := by
    have hpt : ∀ s, w s * ‖y s - xbar‖ ^ 2 =
        w s * ‖y s‖ ^ 2 - 2 * ⟪w s • y s, xbar⟫ + w s * ‖xbar‖ ^ 2 := by
      intro s
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_smul_left]
      simp_rw [real_inner_comm xbar (y s)]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hw, one_mul]
    have hsum_ip : ∑ s ∈ Finset.range n, ⟪w s • y s, xbar⟫ = ‖xbar‖ ^ 2 := by
      rw [← sum_inner]
      exact real_inner_self_eq_norm_sq xbar
    rw [hsum_ip]
    ring
  have hRHS_dbl : (1 / 2 : ℝ) * ∑ s ∈ Finset.range n, ∑ s' ∈ Finset.range n,
      w s * w s' * ‖y s - y s'‖ ^ 2 =
      (∑ s ∈ Finset.range n, w s * ‖y s‖ ^ 2) - ‖xbar‖ ^ 2 := by
    have hpt : ∀ s s', w s * w s' * ‖y s - y s'‖ ^ 2 =
        w s' * (w s * ‖y s‖ ^ 2) - 2 * ⟪w s • y s, w s' • y s'⟫ + w s * (w s' * ‖y s'‖ ^ 2) := by
      intro s s'
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_smul_left,
        real_inner_smul_right]
      simp_rw [real_inner_comm (y s') (y s)]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 : ∑ s ∈ Finset.range n, ∑ s' ∈ Finset.range n, w s' * (w s * ‖y s‖ ^ 2) =
        ∑ s ∈ Finset.range n, w s * ‖y s‖ ^ 2 := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Finset.sum_mul, hw, one_mul]
    have h2 : ∑ x ∈ Finset.range n, ∑ x_1 ∈ Finset.range n, ⟪w x • y x, w x_1 • y x_1⟫ =
        ‖xbar‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun s _ ↦
        (inner_sum (Finset.range n) (fun x_1 ↦ w x_1 • y x_1) (w s • y s)).symm
    have h3 : ∑ x ∈ Finset.range n, w x * ∑ x_1 ∈ Finset.range n, w x_1 * ‖y x_1‖ ^ 2 =
        ∑ s ∈ Finset.range n, w s * ‖y s‖ ^ 2 := by
      rw [← Finset.sum_mul, hw, one_mul]
    rw [h1, h2, h3]
    ring
  have htriag : ∀ m, ∑ s ∈ Finset.range m, ∑ s' ∈ Finset.range m, w s * w s' * ‖y s - y s'‖ ^ 2 =
      2 * ∑ s ∈ Finset.range m, ∑ s' ∈ Finset.range s, w s * w s' * ‖y s - y s'‖ ^ 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, sub_self, norm_zero,
          sq, mul_zero, mul_zero, add_zero]
        have hcol : ∑ s ∈ Finset.range m,
            ∑ s' ∈ Finset.range (m + 1), w s * w s' * ‖y s - y s'‖ ^ 2 =
            ∑ s ∈ Finset.range m, ∑ s' ∈ Finset.range m, w s * w s' * ‖y s - y s'‖ ^ 2 +
            ∑ s ∈ Finset.range m, w s * w m * ‖y s - y m‖ ^ 2 := by
          simp_rw [Finset.sum_range_succ, Finset.sum_add_distrib]
        have hsym : ∑ s ∈ Finset.range m, w s * w m * ‖y s - y m‖ ^ 2 =
            ∑ s' ∈ Finset.range m, w m * w s' * ‖y m - y s'‖ ^ 2 := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [norm_sub_rev, mul_comm (w s) (w m)]
        conv_rhs => rw [Finset.sum_range_succ]
        rw [hcol, ih, hsym]
        ring
  rw [hLHS, ← hRHS_dbl, htriag n]
  ring

private lemma integral_abs_fst_exp {𝒵 : Type*} [MeasurableSpace 𝒵] (ν : Measure 𝒵)
    [IsProbabilityMeasure ν] (m : ℕ) :
    ∫ ω, |(ω m).1| ∂(o2ncMeasure ν) = 1 ∧
      ∫ ω, |(ω m).1| ^ 2 ∂(o2ncMeasure ν) = 2 ∧
      Integrable (fun ω ↦ |(ω m).1| ^ 2) (o2ncMeasure ν) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have h1 : Integrable (fun α : ℝ ↦ |α|) (expMeasure 1) := by
    simpa using (TauCeti.Probability.integrable_pow_expMeasure one_pos 1).norm
  have h2 : Integrable (fun α : ℝ ↦ |α| ^ 2) (expMeasure 1) := by
    simp [sq_abs]
  have hmeas_m : Measurable (fun ω : ℕ → ℝ × 𝒵 ↦ (ω m).1) :=
    measurable_fst.comp (measurable_pi_apply m)
  have hint_m2 : Integrable (fun ω ↦ |(ω m).1| ^ 2) (o2ncMeasure ν) := by
    have h2' : Integrable (fun α : ℝ ↦ |α| ^ 2) ((o2ncMeasure ν).map (fun ω ↦ (ω m).1)) := by
      rwa [o2ncMeasure_map_eval_fst ν m]
    exact (integrable_map_measure h2'.aestronglyMeasurable hmeas_m.aemeasurable).1 h2'
  have hi1 : ∫ ω, |(ω m).1| ∂(o2ncMeasure ν) = 1 := by
    calc ∫ ω, |(ω m).1| ∂(o2ncMeasure ν)
        = ∫ α, |α| ∂((o2ncMeasure ν).map (fun ω ↦ (ω m).1)) :=
            (integral_map hmeas_m.aemeasurable
              (by rw [o2ncMeasure_map_eval_fst ν m]; exact h1.aestronglyMeasurable)).symm
      _ = ∫ α, |α| ∂(expMeasure 1) := by rw [o2ncMeasure_map_eval_fst]
      _ = ∫ α, α ∂(expMeasure 1) := by
            refine integral_congr_ae ?_
            filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with α hα
            exact abs_of_pos hα
      _ = 1 := by simp [TauCeti.Probability.integral_id_expMeasure one_pos]
  have hi2 : ∫ ω, |(ω m).1| ^ 2 ∂(o2ncMeasure ν) = 2 := by
    calc ∫ ω, |(ω m).1| ^ 2 ∂(o2ncMeasure ν)
        = ∫ α, |α| ^ 2 ∂((o2ncMeasure ν).map (fun ω ↦ (ω m).1)) :=
            (integral_map hmeas_m.aemeasurable
              (by rw [o2ncMeasure_map_eval_fst ν m]; exact h2.aestronglyMeasurable)).symm
      _ = ∫ α, |α| ^ 2 ∂(expMeasure 1) := by rw [o2ncMeasure_map_eval_fst]
      _ = ∫ α, α ^ 2 ∂(expMeasure 1) := by simp_rw [sq_abs]
      _ = 2 := by simp [TauCeti.Probability.integral_sq_expMeasure one_pos]
  exact ⟨hi1, hi2, hint_m2⟩

private lemma integral_abs_fst_mul {𝒵 : Type*} [MeasurableSpace 𝒵] (ν : Measure 𝒵)
    [IsProbabilityMeasure ν] (m m' : ℕ) :
    Integrable (fun ω ↦ |(ω m).1| * |(ω m').1|) (o2ncMeasure ν) ∧
      ∫ ω, |(ω m).1| * |(ω m').1| ∂(o2ncMeasure ν) = if m = m' then 2 else 1 := by
  by_cases hmm : m = m'
  · subst hmm
    obtain ⟨_, hi2, hint2⟩ := integral_abs_fst_exp ν m
    simpa [sq] using And.intro hint2 hi2
  · have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    have h1 : Integrable (fun α : ℝ ↦ |α|) (expMeasure 1) := by
      simpa using (TauCeti.Probability.integrable_pow_expMeasure one_pos 1).norm
    have hp : Integrable (fun q : ℝ × ℝ ↦ |q.1| * |q.2|) ((expMeasure 1).prod (expMeasure 1)) :=
      h1.mul_prod h1
    have hmeas : Measurable (fun ω : ℕ → ℝ × 𝒵 ↦ ((ω m).1, (ω m').1)) :=
      (measurable_fst.comp (measurable_pi_apply m)).prodMk
        (measurable_fst.comp (measurable_pi_apply m'))
    have hp' : Integrable (fun q : ℝ × ℝ ↦ |q.1| * |q.2|)
        ((o2ncMeasure ν).map (fun ω ↦ ((ω m).1, (ω m').1))) := by
      rwa [o2ncMeasure_map_eval_pair_fst ν hmm]
    have hint : Integrable (fun ω ↦ |(ω m).1| * |(ω m').1|) (o2ncMeasure ν) :=
      (integrable_map_measure hp'.aestronglyMeasurable hmeas.aemeasurable).1 hp'
    have hi1 : ∫ α, |α| ∂(expMeasure 1) = 1 := by
      calc ∫ α, |α| ∂(expMeasure 1)
          = ∫ α, α ∂(expMeasure 1) := by
              refine integral_congr_ae ?_
              filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with α hα
              exact abs_of_pos hα
        _ = 1 := by simp [TauCeti.Probability.integral_id_expMeasure one_pos]
    have hint_eq : ∫ ω, |(ω m).1| * |(ω m').1| ∂(o2ncMeasure ν) = 1 := by
      calc ∫ ω, |(ω m).1| * |(ω m').1| ∂(o2ncMeasure ν)
          = ∫ q : ℝ × ℝ, |q.1| * |q.2| ∂((o2ncMeasure ν).map (fun ω ↦ ((ω m).1, (ω m').1))) :=
              (integral_map hmeas.aemeasurable hp'.aestronglyMeasurable).symm
        _ = ∫ q : ℝ × ℝ, |q.1| * |q.2| ∂((expMeasure 1).prod (expMeasure 1)) := by
              rw [o2ncMeasure_map_eval_pair_fst ν hmm]
        _ = (∫ α, |α| ∂(expMeasure 1)) * (∫ α, |α| ∂(expMeasure 1)) :=
              integral_prod_mul (fun α ↦ |α|) (fun α ↦ |α|)
        _ = 1 := by rw [hi1, mul_one]
    refine ⟨hint, ?_⟩
    simp [hmm, hint_eq]

private lemma integral_norm_sq_o2ncX_sub_le {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (hsto : Measurable (Function.uncurry stoGrad)) (ν : Measure 𝒵) [IsProbabilityMeasure ν]
    (β : ℝ) (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (halg : ∀ k, Measurable (alg k)) {T : ℕ} {R : ℝ}
    (hbd : ∀ k < T, ∀ ω, ‖o2ncZ x₀ stoGrad β alg k ω‖ ≤ R)
    {s' s : ℕ} (hs's : s' ≤ s) (hsT : s < T) :
    Integrable (fun ω ↦ ‖o2ncX x₀ stoGrad β alg (s + 1) ω -
        o2ncX x₀ stoGrad β alg (s' + 1) ω‖ ^ 2) (o2ncMeasure ν) ∧
      ∫ ω, ‖o2ncX x₀ stoGrad β alg (s + 1) ω -
          o2ncX x₀ stoGrad β alg (s' + 1) ω‖ ^ 2 ∂(o2ncMeasure ν) ≤
        ((s - s' : ℕ) : ℝ) * (((s - s' : ℕ) : ℝ) + 1) * R ^ 2 := by
  let I := Finset.Ico (s' + 1) (s + 1)
  have hm_sub : Measurable (fun ω ↦ o2ncX x₀ stoGrad β alg (s + 1) ω -
      o2ncX x₀ stoGrad β alg (s' + 1) ω) :=
    (measurable_o2ncX x₀ stoGrad β alg halg hsto (s + 1)).sub
      (measurable_o2ncX x₀ stoGrad β alg halg hsto (s' + 1))
  have hint_dom : Integrable (fun ω ↦ R ^ 2 * (∑ m ∈ I, |(ω m).1|) ^ 2) (o2ncMeasure ν) := by
    have hexp : ∀ ω : ℕ → ℝ × 𝒵,
        (∑ m ∈ I, |(ω m).1|) ^ 2 = ∑ m ∈ I, ∑ m' ∈ I, |(ω m).1| * |(ω m').1| := fun ω ↦ by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.mul_sum _ _ _
    simp_rw [hexp]
    exact (integrable_finsetSum I fun m _ ↦ integrable_finsetSum I fun m' _ ↦
      (integral_abs_fst_mul ν m m').1).const_mul _
  have hpt : ∀ ω, ‖o2ncX x₀ stoGrad β alg (s + 1) ω - o2ncX x₀ stoGrad β alg (s' + 1) ω‖ ^ 2 ≤
      R ^ 2 * (∑ m ∈ I, |(ω m).1|) ^ 2 := by
    intro ω
    have hnorm : ‖o2ncX x₀ stoGrad β alg (s + 1) ω - o2ncX x₀ stoGrad β alg (s' + 1) ω‖ ≤
        R * ∑ m ∈ I, |(ω m).1| := by
      rw [o2ncX_sub_o2ncX_eq_sum x₀ stoGrad β alg (Nat.add_le_add_right hs's 1) ω, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
      have hmT : m < T := lt_of_lt_of_le (Finset.mem_Ico.1 hm).2 hsT
      rw [norm_smul, Real.norm_eq_abs, mul_comm R]
      exact mul_le_mul_of_nonneg_left (hbd m hmT ω) (abs_nonneg _)
    have hsq : ‖o2ncX x₀ stoGrad β alg (s + 1) ω - o2ncX x₀ stoGrad β alg (s' + 1) ω‖ ^ 2 ≤
        (R * ∑ m ∈ I, |(ω m).1|) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    simpa [mul_pow] using hsq
  have hint : Integrable (fun ω ↦ ‖o2ncX x₀ stoGrad β alg (s + 1) ω -
      o2ncX x₀ stoGrad β alg (s' + 1) ω‖ ^ 2) (o2ncMeasure ν) := by
    refine hint_dom.mono' (hm_sub.norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpt ω
  have hint_dom_val : ∫ ω, R ^ 2 * (∑ m ∈ I, |(ω m).1|) ^ 2 ∂(o2ncMeasure ν) =
      ((s - s' : ℕ) : ℝ) * (((s - s' : ℕ) : ℝ) + 1) * R ^ 2 := by
    have hexp : ∀ ω : ℕ → ℝ × 𝒵,
        (∑ m ∈ I, |(ω m).1|) ^ 2 = ∑ m ∈ I, ∑ m' ∈ I, |(ω m).1| * |(ω m').1| := fun ω ↦ by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.mul_sum _ _ _
    simp_rw [hexp]
    rw [integral_const_mul, integral_finsetSum I (fun m _ ↦ integrable_finsetSum I fun m' _ ↦
      (integral_abs_fst_mul ν m m').1)]
    have hinner : ∑ m ∈ I, ∫ ω, ∑ m' ∈ I, |(ω m).1| * |(ω m').1| ∂(o2ncMeasure ν) =
        (I.card : ℝ) * ((I.card : ℝ) + 1) := by
      have h1 : ∀ m ∈ I, ∫ ω, ∑ m' ∈ I, |(ω m).1| * |(ω m').1| ∂(o2ncMeasure ν) =
          1 + (I.card : ℝ) := by
        intro m hm
        rw [integral_finsetSum I (fun m' _ ↦ (integral_abs_fst_mul ν m m').1)]
        have hsplit : ∑ m' ∈ I, ∫ ω, |(ω m).1| * |(ω m').1| ∂(o2ncMeasure ν) =
            ∑ m' ∈ I, ((if m = m' then (1 : ℝ) else 0) + 1) := by
          refine Finset.sum_congr rfl fun m' _ ↦ ?_
          rw [(integral_abs_fst_mul ν m m').2]
          split_ifs <;> norm_num
        rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left hm,
          Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hinner]
    have hcard : I.card = s - s' := by
      simp [I]
    rw [hcard]
    ring
  exact ⟨hint, (integral_mono hint hint_dom hpt).trans_eq hint_dom_val⟩

/-- Integrability of the empirical EMA variance `ω ↦ ∫ y, ‖y - x̄_{k+1}‖^2 ∂y_{k+1}` whenever
step increments `o2ncZ j` (`j < T`) are uniformly bounded. -/
theorem integrable_emaVariance_o2nc {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (hsto : Measurable (Function.uncurry stoGrad)) (ν : Measure 𝒵) [IsProbabilityMeasure ν]
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (halg : ∀ k, Measurable (alg k)) {T : ℕ} {R : ℝ}
    (hbd : ∀ k < T, ∀ ω, ‖o2ncZ x₀ stoGrad β alg k ω‖ ≤ R) {k : ℕ} (hk : k < T) :
    Integrable (fun ω ↦ ∫ y, ‖y - o2ncXBar x₀ stoGrad β alg (k + 1) ω‖ ^ 2
      ∂(emaPointMeasure β (fun s ↦ o2ncX x₀ stoGrad β alg s ω) (k + 1))) (o2ncMeasure ν) := by
  have heq : ∀ ω, ∫ y, ‖y - o2ncXBar x₀ stoGrad β alg (k + 1) ω‖ ^ 2
      ∂(emaPointMeasure β (fun s ↦ o2ncX x₀ stoGrad β alg s ω) (k + 1)) =
      ∑ s ∈ Finset.range (k + 1), ∑ s' ∈ Finset.range s,
        emaWeight β (k + 1) s * emaWeight β (k + 1) s' *
          ‖o2ncX x₀ stoGrad β alg (s + 1) ω - o2ncX x₀ stoGrad β alg (s' + 1) ω‖ ^ 2 := by
    intro ω
    have hi := integral_emaPointMeasure hβ0 hβ1 (fun s ↦ o2ncX x₀ stoGrad β alg s ω)
      (by positivity : 0 < k + 1) (fun y ↦ ‖y - o2ncXBar x₀ stoGrad β alg (k + 1) ω‖ ^ 2)
    have hxbar : o2ncXBar x₀ stoGrad β alg (k + 1) ω =
        ∑ j ∈ Finset.range (k + 1),
          emaWeight β (k + 1) j • o2ncX x₀ stoGrad β alg (j + 1) ω := by
      rw [← integral_id_emaPointMeasure_o2nc x₀ stoGrad hβ0 hβ1 alg k ω]
      exact integral_emaPointMeasure hβ0 hβ1 _ (by positivity : 0 < k + 1) (fun y ↦ y)
    simp only [smul_eq_mul] at hi
    rw [hi, hxbar]
    exact sum_emaWeight_norm_sub_sq (emaWeight β (k + 1))
      (fun s ↦ o2ncX x₀ stoGrad β alg (s + 1) ω) (k + 1)
      (sum_emaWeight_eq_one hβ0 hβ1 (by positivity : 0 < k + 1))
  simp_rw [heq]
  refine integrable_finsetSum (Finset.range (k + 1)) fun s hs ↦
    integrable_finsetSum (Finset.range s) fun s' hs' ↦ ?_
  have hs_le : s ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
  have hs's : s' ≤ s := (Finset.mem_range.1 hs').le
  exact ((integral_norm_sq_o2ncX_sub_le x₀ stoGrad hsto ν β alg halg hbd hs's
    (lt_of_le_of_lt hs_le hk)).1).const_mul _

/-- **Causal EMA variance bound (sharp constant `2`)**: for any measurable causal algorithm `alg`
with step increments bounded by `R` on rounds `< T`, the expected empirical EMA variance at
round `k + 1 ≤ T` is at most `2 * R ^ 2 / (1 - β) ^ 2`. -/
theorem integral_emaVariance_o2nc_le {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (hsto : Measurable (Function.uncurry stoGrad)) (ν : Measure 𝒵) [IsProbabilityMeasure ν]
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (halg : ∀ k, Measurable (alg k)) {T : ℕ} {R : ℝ}
    (hbd : ∀ k < T, ∀ ω, ‖o2ncZ x₀ stoGrad β alg k ω‖ ≤ R) {k : ℕ} (hk : k < T) :
    ∫ ω, (∫ y, ‖y - o2ncXBar x₀ stoGrad β alg (k + 1) ω‖ ^ 2
        ∂(emaPointMeasure β (fun s ↦ o2ncX x₀ stoGrad β alg s ω) (k + 1)))
        ∂(o2ncMeasure ν) ≤
      2 * R ^ 2 / (1 - β) ^ 2 := by
  let n := k + 1
  have hn : 0 < n := Nat.succ_pos k
  let w := emaWeight β n
  have heq : ∀ ω, ∫ y, ‖y - o2ncXBar x₀ stoGrad β alg n ω‖ ^ 2
      ∂(emaPointMeasure β (fun s ↦ o2ncX x₀ stoGrad β alg s ω) n) =
      ∑ s ∈ Finset.range n, ∑ s' ∈ Finset.range s, w s * w s' *
        ‖o2ncX x₀ stoGrad β alg (s + 1) ω - o2ncX x₀ stoGrad β alg (s' + 1) ω‖ ^ 2 := by
    intro ω
    have hi := integral_emaPointMeasure hβ0 hβ1 (fun s ↦ o2ncX x₀ stoGrad β alg s ω) hn
      (fun y ↦ ‖y - o2ncXBar x₀ stoGrad β alg n ω‖ ^ 2)
    have hxbar : o2ncXBar x₀ stoGrad β alg n ω =
        ∑ j ∈ Finset.range n, w j • o2ncX x₀ stoGrad β alg (j + 1) ω := by
      rw [← integral_id_emaPointMeasure_o2nc x₀ stoGrad hβ0 hβ1 alg k ω]
      exact integral_emaPointMeasure hβ0 hβ1 _ hn (fun y ↦ y)
    simp only [smul_eq_mul] at hi
    rw [hi, hxbar]
    exact sum_emaWeight_norm_sub_sq w (fun s ↦ o2ncX x₀ stoGrad β alg (s + 1) ω) n
      (sum_emaWeight_eq_one hβ0 hβ1 hn)
  change ∫ ω, (∫ y, ‖y - o2ncXBar x₀ stoGrad β alg n ω‖ ^ 2
      ∂(emaPointMeasure β (fun s ↦ o2ncX x₀ stoGrad β alg s ω) n)) ∂(o2ncMeasure ν) ≤
    2 * R ^ 2 / (1 - β) ^ 2
  simp_rw [heq]
  have hint_pair : ∀ s ∈ Finset.range n, ∀ s' ∈ Finset.range s,
      Integrable (fun ω ↦ w s * w s' *
        ‖o2ncX x₀ stoGrad β alg (s + 1) ω - o2ncX x₀ stoGrad β alg (s' + 1) ω‖ ^ 2)
        (o2ncMeasure ν) := by
    intro s hs s' hs'
    have hsn : s < k + 1 := Finset.mem_range.1 hs
    have hs_lt : s < T := by omega
    exact ((integral_norm_sq_o2ncX_sub_le x₀ stoGrad hsto ν β alg halg hbd
      (Finset.mem_range.1 hs').le hs_lt).1).const_mul _
  rw [integral_finsetSum (Finset.range n) (fun s hs ↦ integrable_finsetSum (Finset.range s)
    fun s' hs' ↦ hint_pair s hs s' hs')]
  have hsum_int :
      ∑ s ∈ Finset.range n, ∫ ω, ∑ s' ∈ Finset.range s, w s * w s' *
          ‖o2ncX x₀ stoGrad β alg (s + 1) ω - o2ncX x₀ stoGrad β alg (s' + 1) ω‖ ^ 2
          ∂(o2ncMeasure ν) ≤
        R ^ 2 * ∑ s ∈ Finset.range n, ∑ s' ∈ Finset.range s,
          w s * w s' * (((s - s' : ℕ) : ℝ) * (((s - s' : ℕ) : ℝ) + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs ↦ ?_
    rw [integral_finsetSum (Finset.range s) (fun s' hs' ↦ hint_pair s hs s' hs'), Finset.mul_sum]
    refine Finset.sum_le_sum fun s' hs' ↦ ?_
    have hsn : s < k + 1 := Finset.mem_range.1 hs
    have hs_lt : s < T := by omega
    have hw_nn : 0 ≤ w s * w s' :=
      mul_nonneg (emaWeight_nonneg hβ0 hβ1 hn s) (emaWeight_nonneg hβ0 hβ1 hn s')
    rw [integral_const_mul]
    calc w s * w s' * ∫ ω, ‖o2ncX x₀ stoGrad β alg (s + 1) ω -
            o2ncX x₀ stoGrad β alg (s' + 1) ω‖ ^ 2 ∂(o2ncMeasure ν)
        ≤ w s * w s' * (((s - s' : ℕ) : ℝ) * (((s - s' : ℕ) : ℝ) + 1) * R ^ 2) :=
            mul_le_mul_of_nonneg_left (integral_norm_sq_o2ncX_sub_le x₀ stoGrad hsto ν β alg halg
              hbd (Finset.mem_range.1 hs').le hs_lt).2 hw_nn
      _ = R ^ 2 * (w s * w s' * (((s - s' : ℕ) : ℝ) * (((s - s' : ℕ) : ℝ) + 1))) := by ring
  have hreidx :
      ∑ s ∈ Finset.range n, ∑ s' ∈ Finset.range s,
          w s * w s' * (((s - s' : ℕ) : ℝ) * (((s - s' : ℕ) : ℝ) + 1)) =
        ∑ j ∈ Finset.range n, ((j : ℝ) * ((j : ℝ) + 1)) *
          ∑ s ∈ Finset.range n, ∑ s' ∈ Finset.range s,
            (if s' + j = s then w s * w s' else 0) := by
    have hpt : ∀ s ∈ Finset.range n, ∀ s' ∈ Finset.range s,
        w s * w s' * (((s - s' : ℕ) : ℝ) * (((s - s' : ℕ) : ℝ) + 1)) =
          ∑ j ∈ Finset.range n, (if s' + j = s then
            ((j : ℝ) * ((j : ℝ) + 1)) * (w s * w s') else 0) := by
      intro s hs s' hs'
      have hsn : s < n := Finset.mem_range.1 hs
      have hs's : s' < s := Finset.mem_range.1 hs'
      have hjn : s - s' ∈ Finset.range n := Finset.mem_range.2 (by omega)
      rw [Finset.sum_eq_single (s - s')]
      · simp only [show s' + (s - s') = s by omega, ↓reduceIte]; ring
      · intro j _ hj; exact ite_eq_right (by omega)
      · intro hmem; exact absurd hjn hmem
    calc ∑ s ∈ Finset.range n, ∑ s' ∈ Finset.range s,
            w s * w s' * (((s - s' : ℕ) : ℝ) * (((s - s' : ℕ) : ℝ) + 1))
        = ∑ s ∈ Finset.range n, ∑ s' ∈ Finset.range s, ∑ j ∈ Finset.range n,
            (if s' + j = s then ((j : ℝ) * ((j : ℝ) + 1)) * (w s * w s') else 0) :=
            Finset.sum_congr rfl fun s hs ↦ Finset.sum_congr rfl fun s' hs' ↦ hpt s hs s' hs'
      _ = ∑ s ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ s' ∈ Finset.range s,
            (if s' + j = s then ((j : ℝ) * ((j : ℝ) + 1)) * (w s * w s') else 0) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ j ∈ Finset.range n, ∑ s ∈ Finset.range n, ∑ s' ∈ Finset.range s,
            (if s' + j = s then ((j : ℝ) * ((j : ℝ) + 1)) * (w s * w s') else 0) :=
            Finset.sum_comm
      _ = ∑ j ∈ Finset.range n, ((j : ℝ) * ((j : ℝ) + 1)) *
            ∑ s ∈ Finset.range n, ∑ s' ∈ Finset.range s,
              (if s' + j = s then w s * w s' else 0) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s' _ ↦ ?_
          split_ifs <;> ring
  have hw_diag : ∀ j ∈ Finset.range n,
      ∑ s ∈ Finset.range n, ∑ s' ∈ Finset.range s, (if s' + j = s then w s * w s' else 0) ≤
        ((1 - β) / (1 - β ^ n)) * β ^ j := by
    intro j _
    have hinner : ∀ s ∈ Finset.range n,
        ∑ s' ∈ Finset.range s, (if s' + j = s then w s * w s' else 0) ≤ β ^ j * w s ^ 2 := by
      intro s hs
      have hsn : s < n := Finset.mem_range.1 hs
      by_cases hj0 : j = 0
      · subst hj0
        have hzero : ∑ s' ∈ Finset.range s, (if s' + 0 = s then w s * w s' else 0) = 0 := by
          refine Finset.sum_eq_zero fun s' hs' ↦ ?_
          have := Finset.mem_range.1 hs'
          exact ite_eq_right (by omega)
        rw [hzero]
        exact mul_nonneg (pow_nonneg hβ0.le _) (sq_nonneg _)
      · by_cases hjs : j ≤ s
        · have hs'mem : s - j ∈ Finset.range s := Finset.mem_range.2 (by omega)
          rw [Finset.sum_eq_single (s - j)]
          · simp only [show s - j + j = s by omega, ↓reduceIte]
            have hw_rel : w (s - j) = β ^ j * w s := by
              simp only [w, emaWeight_def]
              rw [show n - 1 - (s - j) = (n - 1 - s) + j by omega, pow_add]
              ring
            rw [hw_rel]; ring_nf; exact le_rfl
          · intro s' _ hs'ne; exact ite_eq_right (by omega)
          · intro hmem; exact absurd hs'mem hmem
        · have hzero : ∑ s' ∈ Finset.range s, (if s' + j = s then w s * w s' else 0) = 0 := by
            refine Finset.sum_eq_zero fun s' _ ↦ ite_eq_right (by omega)
          rw [hzero]
          exact mul_nonneg (pow_nonneg hβ0.le j) (sq_nonneg _)
    have hsum_w2 : ∑ s ∈ Finset.range n, β ^ j * w s ^ 2 ≤ ((1 - β) / (1 - β ^ n)) * β ^ j := by
      rw [← Finset.mul_sum]
      have hle_max : ∑ s ∈ Finset.range n, w s ^ 2 ≤ (1 - β) / (1 - β ^ n) := by
        have h1βn_pos : 0 < 1 - β ^ n := sub_pos.2 (pow_lt_one₀ hβ0.le hβ1 hn.ne')
        have hw_le : ∀ s, w s ≤ (1 - β) / (1 - β ^ n) := fun s ↦ by
          simp only [w, emaWeight_def]
          exact mul_le_of_le_one_right (div_nonneg (sub_pos.2 hβ1).le h1βn_pos.le)
            (pow_le_one₀ hβ0.le hβ1.le)
        calc ∑ s ∈ Finset.range n, w s ^ 2
            ≤ ∑ s ∈ Finset.range n, ((1 - β) / (1 - β ^ n)) * w s := by
                refine Finset.sum_le_sum fun s _ ↦ ?_
                rw [sq]
                exact mul_le_mul_of_nonneg_right (hw_le s) (emaWeight_nonneg hβ0 hβ1 hn s)
          _ = (1 - β) / (1 - β ^ n) := by
              rw [← Finset.mul_sum, sum_emaWeight_eq_one hβ0 hβ1 hn, mul_one]
      calc β ^ j * ∑ s ∈ Finset.range n, w s ^ 2
          ≤ β ^ j * ((1 - β) / (1 - β ^ n)) :=
              mul_le_mul_of_nonneg_left hle_max (pow_nonneg hβ0.le j)
        _ = ((1 - β) / (1 - β ^ n)) * β ^ j := mul_comm _ _
    exact (Finset.sum_le_sum hinner).trans hsum_w2
  have h1βn_pos : 0 < 1 - β ^ n := sub_pos.2 (pow_lt_one₀ hβ0.le hβ1 hn.ne')
  have hsum_final :
      R ^ 2 * ∑ j ∈ Finset.range n, ((j : ℝ) * ((j : ℝ) + 1)) *
          ∑ s ∈ Finset.range n, ∑ s' ∈ Finset.range s, (if s' + j = s then w s * w s' else 0) ≤
        2 * R ^ 2 / (1 - β) ^ 2 := by
    have hstep1 :
        ∑ j ∈ Finset.range n, ((j : ℝ) * ((j : ℝ) + 1)) *
            ∑ s ∈ Finset.range n, ∑ s' ∈ Finset.range s, (if s' + j = s then w s * w s' else 0) ≤
          ((1 - β) / (1 - β ^ n)) *
            ∑ j ∈ Finset.range n, (j : ℝ) * ((j : ℝ) + 1) * β ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjn_nn : 0 ≤ (j : ℝ) * ((j : ℝ) + 1) := by positivity
      calc ((j : ℝ) * ((j : ℝ) + 1)) *
              ∑ s ∈ Finset.range n, ∑ s' ∈ Finset.range s, (if s' + j = s then w s * w s' else 0)
          ≤ ((j : ℝ) * ((j : ℝ) + 1)) * (((1 - β) / (1 - β ^ n)) * β ^ j) :=
              mul_le_mul_of_nonneg_left (hw_diag j hj) hjn_nn
        _ = ((1 - β) / (1 - β ^ n)) * ((j : ℝ) * ((j : ℝ) + 1) * β ^ j) := by ring
    have hstep2 := sum_mul_succ_pow_le hβ0 hβ1 n
    calc R ^ 2 * ∑ j ∈ Finset.range n, ((j : ℝ) * ((j : ℝ) + 1)) *
            ∑ s ∈ Finset.range n, ∑ s' ∈ Finset.range s, (if s' + j = s then w s * w s' else 0)
        ≤ R ^ 2 * (((1 - β) / (1 - β ^ n)) *
            ∑ j ∈ Finset.range n, (j : ℝ) * ((j : ℝ) + 1) * β ^ j) :=
            mul_le_mul_of_nonneg_left hstep1 (sq_nonneg R)
      _ = (R ^ 2 / (1 - β ^ n)) *
            ((1 - β) * ∑ j ∈ Finset.range n, (j : ℝ) * ((j : ℝ) + 1) * β ^ j) := by ring
      _ ≤ (R ^ 2 / (1 - β ^ n)) * (2 * β * (1 - β ^ n) / (1 - β) ^ 2) :=
            mul_le_mul_of_nonneg_left hstep2 (div_nonneg (sq_nonneg R) h1βn_pos.le)
      _ = 2 * β * R ^ 2 / (1 - β) ^ 2 := by
            field_simp [h1βn_pos.ne']
      _ ≤ 2 * R ^ 2 / (1 - β) ^ 2 := by
            refine div_le_div_of_nonneg_right ?_ (sq_nonneg (1 - β))
            nlinarith [sq_nonneg R]
  exact hsum_int.trans ((congrArg (R ^ 2 * ·) hreidx).le.trans hsum_final)

/-- **Causal EMA variance bound (constant `12`)**: corollary of
`integral_emaVariance_o2nc_le` matching the `12 R^2 / (1 - β)^2` constant in the paper. -/
theorem integral_emaVariance_o2nc_le_twelve {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (hsto : Measurable (Function.uncurry stoGrad)) (ν : Measure 𝒵) [IsProbabilityMeasure ν]
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (halg : ∀ k, Measurable (alg k)) {T : ℕ} {R : ℝ}
    (hbd : ∀ k < T, ∀ ω, ‖o2ncZ x₀ stoGrad β alg k ω‖ ≤ R) {k : ℕ} (hk : k < T) :
    ∫ ω, (∫ y, ‖y - o2ncXBar x₀ stoGrad β alg (k + 1) ω‖ ^ 2
        ∂(emaPointMeasure β (fun s ↦ o2ncX x₀ stoGrad β alg s ω) (k + 1)))
        ∂(o2ncMeasure ν) ≤
      12 * R ^ 2 / (1 - β) ^ 2 := by
  refine (integral_emaVariance_o2nc_le x₀ stoGrad hsto ν hβ0 hβ1 alg halg hbd hk).trans ?_
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg (1 - β))
  nlinarith [sq_nonneg R]

end CausalEMAVariance

end Papers.arxiv_2405_18199

end
