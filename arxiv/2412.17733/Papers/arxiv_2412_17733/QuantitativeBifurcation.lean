module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy E. Faver, Hermen Jan Hupkes, J.
   Douglas Wright, "Small-amplitude periodic traveling waves in dimer Fermi-Pasta-Ulam-Tsingou
   lattices", arXiv:2412.17733, https://arxiv.org/abs/2412.17733v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17733.Quantitative

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Quantitative Lyapunov–Schmidt Bounds on Hilbert Scales

This module formalizes under standard Lean axioms Step 6 of Theorem 6.2 in Section 6.1 of Faver,
Hupkes, and Wright (`arXiv:2412.17733v1`): uniform mapping, state-Lipschitz, and
parameter-Lipschitz estimates for the integral Taylor remainder `quantRemainderR` and the modified
Lyapunov–Schmidt fixed-point maps `quantMapPsi` and `quantMapXi`. Base-space quantitative
bifurcation, per-regularity bootstrapping lifts, and uniform-threshold inductive semilinear
bootstrapping (`thm_quant_base`, `thm_quant_per_r`, `scaleLevel`, `thm_quant_semilinear`) are
formalized in `QuantitativeBifurcationTheorems`.

## Main declarations

* `Papers.arxiv_2412_17733.norm_quantRemainderR_le`, `norm_quantRemainderR_sub_le`,
  `norm_quantRemainderR_sub_param_le`: uniform bounds on `quantRemainderR`.
* `Papers.arxiv_2412_17733.norm_quantMapPsi_le`, `norm_quantMapPsi_sub_le`,
  `norm_quantMapPsi_sub_param_le`, `abs_quantMapXi_le`, `abs_quantMapXi_sub_le`,
  `abs_quantMapXi_sub_param_le`: uniform bounds on `quantMapPsi` and `quantMapXi`.

## Source correspondence

* `arXiv:2412.17733v1`, Section 6.1, Theorem 6.2 (`thm: quant`, Step 6 fixed-point estimates):
  `norm_quantRemainderR_le`, `norm_quantRemainderR_sub_le`, `norm_quantRemainderR_sub_param_le`,
  `norm_quantMapPsi_le`, `norm_quantMapPsi_sub_le`, `norm_quantMapPsi_sub_param_le`,
  `abs_quantMapXi_le`, `abs_quantMapXi_sub_le`, `abs_quantMapXi_sub_param_le`.
-/

public section

noncomputable section

open Filter FixedPoint MeasureTheory Real Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2412_17733

/-! ### Uniform mapping and Lipschitz estimates for the remainder and fixed-point maps -/

section RemainderAndFixedPointBounds

universe u

private theorem completeSpace_quantXInfty {E F₀ : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀]
    (ι : E →L[ℝ] F₀) (v₁ v₂ : F₀) : CompleteSpace (quantXInfty ι v₁ v₂) := by
  have h1 : IsClosed (LinearMap.ker ((InnerProductSpace.toDualMap ℝ F₀ v₁).comp ι).toLinearMap :
      Set E) := isClosed_eq ((InnerProductSpace.toDualMap ℝ F₀ v₁).comp ι).continuous
    continuous_const
  have h2 : IsClosed (LinearMap.ker ((InnerProductSpace.toDualMap ℝ F₀ v₂).comp ι).toLinearMap :
      Set E) := isClosed_eq ((InnerProductSpace.toDualMap ℝ F₀ v₂).comp ι).continuous
    continuous_const
  exact (by rw [quantXInfty_def]; exact h1.inter h2 :
    IsClosed (quantXInfty ι v₁ v₂ : Set E)).completeSpace_coe

private theorem norm_quantProjYCompl_apply_le {F₀ : Type u} [NormedAddCommGroup F₀]
    [InnerProductSpace ℝ F₀] {μ₁ μ₂ : F₀} (hμ₁ : ‖μ₁‖ = 1) (hortho : inner ℝ μ₁ μ₂ = 0)
    (hμ₂ : μ₂ = 0 ∨ ‖μ₂‖ = 1) (η : F₀) : ‖quantProjYCompl hμ₁ hortho hμ₂ η‖ ≤ ‖η‖ := by
  change ‖(quantProjYCompl hμ₁ hortho hμ₂ η : F₀)‖ ≤ ‖η‖
  rw [coe_quantProjYCompl_apply]
  have hmem := (mem_quantYInfty μ₁ μ₂ _).1 (sub_quantProjPi_mem_quantYInfty hμ₁ hortho hμ₂ η)
  have hperp : inner ℝ (η - quantProjPi μ₁ μ₂ η) (quantProjPi μ₁ μ₂ η) = 0 := by
    nth_rw 2 [quantProjPi_apply]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hmem.1, hmem.2]; ring
  have hsq : ‖η‖ ^ 2 = ‖η - quantProjPi μ₁ μ₂ η‖ ^ 2 + ‖quantProjPi μ₁ μ₂ η‖ ^ 2 := by
    conv_lhs => rw [show η = (η - quantProjPi μ₁ μ₂ η) + quantProjPi μ₁ μ₂ η from
      (sub_add_cancel _ _).symm]
    rw [norm_add_sq_real, hperp, mul_zero, add_zero]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  linarith [sq_nonneg ‖quantProjPi μ₁ μ₂ η‖]

private lemma norm_smul3_le {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s t a R : ℝ} {u : E} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) (ha : |a| * ‖u‖ ≤ R) :
    ‖(s * t * a) • u‖ ≤ R := by
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hs.1, abs_of_nonneg ht.1]
  have hst : s * t ≤ 1 := (mul_le_mul hs.2 ht.2 ht.1 zero_le_one).trans_eq (one_mul _)
  calc s * t * |a| * ‖u‖
      = (s * t) * (|a| * ‖u‖) := by ring
    _ ≤ 1 * (|a| * ‖u‖) :=
        mul_le_mul_of_nonneg_right hst (mul_nonneg (abs_nonneg a) (norm_nonneg u))
    _ = |a| * ‖u‖ := one_mul _
    _ ≤ R := ha

private theorem intervalIntegrable_quantA {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : ℝ → (E →L[ℝ] F)) {ω₀ b₀ K_ALip : ℝ}
    (hKALip : 0 ≤ K_ALip) (hALip : ∀ ω₁ ω₂ : ℝ, |ω₁ - ω₀| < b₀ → |ω₂ - ω₀| < b₀ →
      ‖A ω₁ - A ω₂‖ ≤ K_ALip * |ω₁ - ω₂|) (u : E) {ξ : ℝ} (hξ : |ξ| < b₀) :
    IntervalIntegrable (fun t : ℝ ↦ A (ω₀ + t * ξ) u - A ω₀ u) volume 0 1 := by
  refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal (K_ALip * |ξ| * ‖u‖))
      fun t ht t' ht' ↦ ?_).continuousOn.intervalIntegrable
  rw [Set.uIcc_of_le zero_le_one] at ht ht'
  have hω (τ : ℝ) (hτ : τ ∈ Icc 0 1) : |ω₀ + τ * ξ - ω₀| < b₀ := by
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hτ.1]
    exact (mul_le_of_le_one_left (abs_nonneg ξ) hτ.2).trans_lt hξ
  rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ (by positivity),
    show (A (ω₀ + t * ξ) u - A ω₀ u) - (A (ω₀ + t' * ξ) u - A ω₀ u) =
      (A (ω₀ + t * ξ) - A (ω₀ + t' * ξ)) u by simp [sub_sub_sub_cancel_right]]
  calc ‖(A (ω₀ + t * ξ) - A (ω₀ + t' * ξ)) u‖
      ≤ (K_ALip * |(ω₀ + t * ξ) - (ω₀ + t' * ξ)|) * ‖u‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
          (hALip _ _ (hω t ht) (hω t' ht')) (norm_nonneg u))
    _ = K_ALip * |ξ| * ‖u‖ * |t - t'| := by
        rw [show (ω₀ + t * ξ) - (ω₀ + t' * ξ) = (t - t') * ξ by ring, abs_mul]; ring

private theorem intervalIntegrable_quantB_inner_ball {E F : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E → ℝ → (E →L[ℝ] E →L[ℝ] F)) {ω₀ b₀ R K_BLip : ℝ} (hKBLip : 0 ≤ K_BLip)
    (hBLip : ∀ (φ₁ φ₂ : E) (ω₁ ω₂ : ℝ), ‖φ₁‖ ≤ R → ‖φ₂‖ ≤ R →
      |ω₁ - ω₀| < b₀ → |ω₂ - ω₀| < b₀ →
      ‖B φ₁ ω₁ - B φ₂ ω₂‖ ≤ K_BLip * (‖φ₁ - φ₂‖ + |ω₁ - ω₂|))
    {u : E} {ξ t a : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha : |a| * ‖u‖ ≤ R) (hξ : |ξ| < b₀) :
    IntervalIntegrable (fun s : ℝ ↦ t • B ((s * t * a) • u) (ω₀ + ξ) u u) volume 0 1 := by
  refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal (K_BLip * |a| * ‖u‖ ^ 3))
      fun s hs s' hs' ↦ ?_).continuousOn.intervalIntegrable
  rw [Set.uIcc_of_le zero_le_one] at hs hs'
  have hω : |ω₀ + ξ - ω₀| < b₀ := by rwa [add_sub_cancel_left]
  rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ (by positivity), ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg ht0]
  have hsmul : ‖(s * t * a) • u - (s' * t * a) • u‖ ≤ |s - s'| * |a| * ‖u‖ := by
    rw [← sub_smul, norm_smul, Real.norm_eq_abs,
      show s * t * a - s' * t * a = t * ((s - s') * a) by ring, abs_mul, abs_mul,
      abs_of_nonneg ht0]
    calc t * (|s - s'| * |a|) * ‖u‖
        ≤ 1 * (|s - s'| * |a|) * ‖u‖ := by gcongr
      _ = |s - s'| * |a| * ‖u‖ := by ring
  have hB_est : ‖B ((s * t * a) • u) (ω₀ + ξ) - B ((s' * t * a) • u) (ω₀ + ξ)‖ ≤
      K_BLip * (|s - s'| * |a| * ‖u‖) := by
    refine (hBLip _ _ _ _ (norm_smul3_le hs ⟨ht0, ht1⟩ ha)
      (norm_smul3_le hs' ⟨ht0, ht1⟩ ha) hω hω).trans ?_
    rw [sub_self, abs_zero, add_zero]
    exact mul_le_mul_of_nonneg_left hsmul hKBLip
  rw [show B ((s * t * a) • u) (ω₀ + ξ) u u - B ((s' * t * a) • u) (ω₀ + ξ) u u =
      (B ((s * t * a) • u) (ω₀ + ξ) - B ((s' * t * a) • u) (ω₀ + ξ)) u u by
    simp only [sub_apply]]
  calc t * ‖(B ((s * t * a) • u) (ω₀ + ξ) - B ((s' * t * a) • u) (ω₀ + ξ)) u u‖
      ≤ 1 * (K_BLip * (|s - s'| * |a| * ‖u‖) * ‖u‖ * ‖u‖) :=
        mul_le_mul ht1 ((ContinuousLinearMap.le_opNorm₂ _ u u).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB_est (norm_nonneg _))
            (norm_nonneg _))) (norm_nonneg _) zero_le_one
    _ = K_BLip * |a| * ‖u‖ ^ 3 * |s - s'| := by ring

private theorem intervalIntegrable_quantB_outer_ball {E F : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E → ℝ → (E →L[ℝ] E →L[ℝ] F)) {ω₀ b₀ R K_B K_BLip : ℝ} (hKB : 0 ≤ K_B)
    (hKBLip : 0 ≤ K_BLip) (hB : ∀ (φ : E) (ω : ℝ), ‖φ‖ ≤ R → |ω - ω₀| < b₀ → ‖B φ ω‖ ≤ K_B)
    (hBLip : ∀ (φ₁ φ₂ : E) (ω₁ ω₂ : ℝ), ‖φ₁‖ ≤ R → ‖φ₂‖ ≤ R →
      |ω₁ - ω₀| < b₀ → |ω₂ - ω₀| < b₀ →
      ‖B φ₁ ω₁ - B φ₂ ω₂‖ ≤ K_BLip * (‖φ₁ - φ₂‖ + |ω₁ - ω₂|))
    {u : E} {ξ a : ℝ} (ha : |a| * ‖u‖ ≤ R) (hξ : |ξ| < b₀) :
    IntervalIntegrable
      (fun t : ℝ ↦ ∫ s in (0 : ℝ)..1, t • B ((s * t * a) • u) (ω₀ + ξ) u u) volume 0 1 := by
  refine (LipschitzOnWith.of_dist_le_mul
      (K := Real.toNNReal (K_B * ‖u‖ ^ 2 + K_BLip * |a| * ‖u‖ ^ 3))
      fun t ht t' ht' ↦ ?_).continuousOn.intervalIntegrable
  rw [Set.uIcc_of_le zero_le_one] at ht ht'
  rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ (by positivity),
    ← intervalIntegral.integral_sub
      (intervalIntegrable_quantB_inner_ball B hKBLip hBLip ht.1 ht.2 ha hξ)
      (intervalIntegrable_quantB_inner_ball B hKBLip hBLip ht'.1 ht'.2 ha hξ)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_).trans_eq
    (by rw [sub_zero, abs_one, mul_one])
  rw [Set.uIoc_of_le zero_le_one] at hs
  have hω : |ω₀ + ξ - ω₀| < b₀ := by rwa [add_sub_cancel_left]
  rw [show t • B ((s * t * a) • u) (ω₀ + ξ) u u - t' • B ((s * t' * a) • u) (ω₀ + ξ) u u =
    (t - t') • B ((s * t * a) • u) (ω₀ + ξ) u u +
      t' • ((B ((s * t * a) • u) (ω₀ + ξ) - B ((s * t' * a) • u) (ω₀ + ξ)) u u) by
    simp only [sub_smul, smul_sub, sub_apply]; abel]
  have h1 : ‖(t - t') • B ((s * t * a) • u) (ω₀ + ξ) u u‖ ≤ K_B * ‖u‖ ^ 2 * |t - t'| := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |t - t'| * ‖B ((s * t * a) • u) (ω₀ + ξ) u u‖
        ≤ |t - t'| * (K_B * ‖u‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm₂ _ u u).trans (by
            gcongr; exact hB _ _ (norm_smul3_le ⟨hs.1.le, hs.2⟩ ht ha) hω)) (abs_nonneg _)
      _ = K_B * ‖u‖ ^ 2 * |t - t'| := by ring
  have h2 : ‖t' • ((B ((s * t * a) • u) (ω₀ + ξ) - B ((s * t' * a) • u) (ω₀ + ξ)) u u)‖ ≤
      K_BLip * |a| * ‖u‖ ^ 3 * |t - t'| := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht'.1]
    have hsmul : ‖(s * t * a) • u - (s * t' * a) • u‖ ≤ |t - t'| * |a| * ‖u‖ := by
      rw [← sub_smul, norm_smul, Real.norm_eq_abs,
        show s * t * a - s * t' * a = s * ((t - t') * a) by ring, abs_mul, abs_mul,
        abs_of_pos hs.1]
      calc s * (|t - t'| * |a|) * ‖u‖
          ≤ 1 * (|t - t'| * |a|) * ‖u‖ := by gcongr; exact hs.2
        _ = |t - t'| * |a| * ‖u‖ := by ring
    have hB_est : ‖B ((s * t * a) • u) (ω₀ + ξ) - B ((s * t' * a) • u) (ω₀ + ξ)‖ ≤
        K_BLip * (|t - t'| * |a| * ‖u‖) := by
      refine (hBLip _ _ _ _ (norm_smul3_le ⟨hs.1.le, hs.2⟩ ht ha)
        (norm_smul3_le ⟨hs.1.le, hs.2⟩ ht' ha) hω hω).trans ?_
      rw [sub_self, abs_zero, add_zero]
      exact mul_le_mul_of_nonneg_left hsmul hKBLip
    calc t' * ‖(B ((s * t * a) • u) (ω₀ + ξ) - B ((s * t' * a) • u) (ω₀ + ξ)) u u‖
        ≤ 1 * (K_BLip * (|t - t'| * |a| * ‖u‖) * ‖u‖ * ‖u‖) :=
          mul_le_mul ht'.2 ((ContinuousLinearMap.le_opNorm₂ _ u u).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB_est (norm_nonneg _))
              (norm_nonneg _))) (norm_nonneg _) zero_le_one
      _ = K_BLip * |a| * ‖u‖ ^ 3 * |t - t'| := by ring
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private theorem norm_quantB_integral_ball_le {E F : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E → ℝ → (E →L[ℝ] E →L[ℝ] F)) {ω₀ b₀ R K_B : ℝ}
    (hB : ∀ (φ : E) (ω : ℝ), ‖φ‖ ≤ R → |ω - ω₀| < b₀ → ‖B φ ω‖ ≤ K_B)
    (u : E) {ξ a : ℝ} (ha : |a| * ‖u‖ ≤ R) (hξ : |ξ| < b₀) :
    ‖∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, t • B ((s * t * a) • u) (ω₀ + ξ) u u‖ ≤
      K_B * ‖u‖ ^ 2 := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_).trans_eq
    (by rw [sub_zero, abs_one, mul_one])
  rw [Set.uIoc_of_le zero_le_one] at ht
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_).trans_eq
    (by rw [sub_zero, abs_one, mul_one])
  rw [Set.uIoc_of_le zero_le_one] at hs
  have hω : |ω₀ + ξ - ω₀| < b₀ := by rwa [add_sub_cancel_left]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
  calc t * ‖B ((s * t * a) • u) (ω₀ + ξ) u u‖
      ≤ 1 * (K_B * ‖u‖ * ‖u‖) :=
        mul_le_mul ht.2 ((ContinuousLinearMap.le_opNorm₂ _ u u).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hB _ _ (norm_smul3_le ⟨hs.1.le, hs.2⟩
            ⟨ht.1.le, ht.2⟩ ha) hω) (norm_nonneg _)) (norm_nonneg _))) (norm_nonneg _) zero_le_one
    _ = K_B * ‖u‖ ^ 2 := by ring

private theorem norm_quantB_integral_sub_ball_le {E F : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E → ℝ → (E →L[ℝ] E →L[ℝ] F)) (ω₀ b₀ R U a₁ K_B K_BLip : ℝ) (hKB : 0 ≤ K_B)
    (hKBLip : 0 ≤ K_BLip) (hU : 0 ≤ U) (ha₁ : 0 ≤ a₁) (ha₁U : a₁ * U ≤ R)
    (hB : ∀ (φ : E) (ω : ℝ), ‖φ‖ ≤ R → |ω - ω₀| < b₀ → ‖B φ ω‖ ≤ K_B)
    (hBLip : ∀ (φ₁ φ₂ : E) (ω₁ ω₂ : ℝ), ‖φ₁‖ ≤ R → ‖φ₂‖ ≤ R →
      |ω₁ - ω₀| < b₀ → |ω₂ - ω₀| < b₀ →
      ‖B φ₁ ω₁ - B φ₂ ω₂‖ ≤ K_BLip * (‖φ₁ - φ₂‖ + |ω₁ - ω₂|))
    {u u' : E} {ξ ξ' a a' : ℝ} (hu : ‖u‖ ≤ U) (hu' : ‖u'‖ ≤ U) (hξ : |ξ| < b₀) (hξ' : |ξ'| < b₀)
    (ha : |a| ≤ a₁) (ha' : |a'| ≤ a₁) :
    ‖(∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, t • B ((s * t * a) • u) (ω₀ + ξ) u u) -
        (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, t • B ((s * t * a') • u') (ω₀ + ξ') u' u')‖ ≤
      K_BLip * U ^ 2 * (a₁ * ‖u - u'‖ + U * |a - a'| + |ξ - ξ'|) +
        2 * K_B * U * ‖u - u'‖ := by
  have h1a : |a| * ‖u‖ ≤ R := (mul_le_mul ha hu (norm_nonneg _) ha₁).trans ha₁U
  have h1b : |a'| * ‖u'‖ ≤ R := (mul_le_mul ha' hu' (norm_nonneg _) ha₁).trans ha₁U
  rw [← intervalIntegral.integral_sub
    (intervalIntegrable_quantB_outer_ball B hKB hKBLip hB hBLip h1a hξ)
    (intervalIntegrable_quantB_outer_ball B hKB hKBLip hB hBLip h1b hξ')]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_).trans_eq
    (by rw [sub_zero, abs_one, mul_one])
  rw [Set.uIoc_of_le zero_le_one] at ht
  rw [← intervalIntegral.integral_sub
    (intervalIntegrable_quantB_inner_ball B hKBLip hBLip ht.1.le ht.2 h1a hξ)
    (intervalIntegrable_quantB_inner_ball B hKBLip hBLip ht.1.le ht.2 h1b hξ')]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_).trans_eq
    (by rw [sub_zero, abs_one, mul_one])
  rw [Set.uIoc_of_le zero_le_one] at hs
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
  have hφ1 := norm_smul3_le ⟨hs.1.le, hs.2⟩ ⟨ht.1.le, ht.2⟩ h1a
  have hφ2 := norm_smul3_le ⟨hs.1.le, hs.2⟩ ⟨ht.1.le, ht.2⟩ h1b
  have hω1 : |ω₀ + ξ - ω₀| < b₀ := by rwa [add_sub_cancel_left]
  have hω2 : |ω₀ + ξ' - ω₀| < b₀ := by rwa [add_sub_cancel_left]
  set B1 := B ((s * t * a) • u) (ω₀ + ξ)
  set B2 := B ((s * t * a') • u') (ω₀ + ξ')
  have hst : s * t ≤ 1 := (mul_le_mul hs.2 ht.2 ht.1.le zero_le_one).trans_eq (one_mul _)
  have hsmul : ‖(s * t * a) • u - (s * t * a') • u'‖ ≤ a₁ * ‖u - u'‖ + U * |a - a'| := by
    rw [show (s * t * a) • u - (s * t * a') • u' =
      (s * t * a) • (u - u') + (s * t * (a - a')) • u' by
      simp only [smul_sub, sub_smul, mul_smul]; abel]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hs.1, abs_of_pos ht.1]
      have hsta : s * t * |a| ≤ a₁ :=
        ((mul_le_mul_of_nonneg_right hst (abs_nonneg a)).trans_eq (one_mul _)).trans ha
      exact mul_le_mul_of_nonneg_right hsta (norm_nonneg _)
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hs.1, abs_of_pos ht.1]
      calc s * t * |a - a'| * ‖u'‖
          ≤ 1 * |a - a'| * U := by gcongr
        _ = U * |a - a'| := by ring
  have hB_est : ‖B1 - B2‖ ≤ K_BLip * (a₁ * ‖u - u'‖ + U * |a - a'| + |ξ - ξ'|) := by
    refine (hBLip _ _ _ _ hφ1 hφ2 hω1 hω2).trans (mul_le_mul_of_nonneg_left ?_ hKBLip)
    rw [show (ω₀ + ξ) - (ω₀ + ξ') = ξ - ξ' by ring]
    exact add_le_add hsmul le_rfl
  have hB_diff :
      ‖(B1 - B2) u u‖ ≤ K_BLip * U ^ 2 * (a₁ * ‖u - u'‖ + U * |a - a'| + |ξ - ξ'|) := by
    refine (ContinuousLinearMap.le_opNorm₂ _ u u).trans ?_
    calc ‖B1 - B2‖ * ‖u‖ * ‖u‖
        ≤ (K_BLip * (a₁ * ‖u - u'‖ + U * |a - a'| + |ξ - ξ'|)) * U * U :=
          mul_le_mul (mul_le_mul hB_est hu (norm_nonneg _) (by positivity))
            hu (norm_nonneg _) (by positivity)
      _ = K_BLip * U ^ 2 * (a₁ * ‖u - u'‖ + U * |a - a'| + |ξ - ξ'|) := by ring
  have hB2_norm : ‖B2‖ ≤ K_B := hB _ _ hφ2 hω2
  have h2 : ‖B2 (u - u') u‖ ≤ K_B * U * ‖u - u'‖ :=
    (ContinuousLinearMap.le_opNorm₂ _ _ _).trans
      ((mul_le_mul (mul_le_mul hB2_norm le_rfl (norm_nonneg _) hKB) hu
        (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have h3 : ‖B2 u' (u - u')‖ ≤ K_B * U * ‖u - u'‖ :=
    (ContinuousLinearMap.le_opNorm₂ _ _ _).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul hB2_norm hu' (norm_nonneg _) hKB) (norm_nonneg _))
  rw [show B1 u u - B2 u' u' = (B1 - B2) u u + B2 (u - u') u + B2 u' (u - u') by
    simp [sub_eq_add_neg, add_assoc]]
  exact (mul_le_mul ht.2 ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add hB_diff h2)) h3)) (norm_nonneg _) zero_le_one).trans_eq (by ring)

private theorem norm_quantA_integral_le {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : ℝ → (E →L[ℝ] F)) {ω₀ b₀ K_ALip : ℝ}
    (hKALip : 0 ≤ K_ALip) (hALip : ∀ ω₁ ω₂ : ℝ, |ω₁ - ω₀| < b₀ → |ω₂ - ω₀| < b₀ →
      ‖A ω₁ - A ω₂‖ ≤ K_ALip * |ω₁ - ω₂|) (u : E) {ξ : ℝ} (hξ : |ξ| < b₀) :
    ‖∫ t in (0 : ℝ)..1, (A (ω₀ + t * ξ) u - A ω₀ u)‖ ≤ K_ALip * |ξ| * ‖u‖ := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_).trans_eq
    (by rw [sub_zero, abs_one, mul_one])
  rw [Set.uIoc_of_le zero_le_one] at ht
  have hω : |ω₀ + t * ξ - ω₀| < b₀ := by
    rw [add_sub_cancel_left, abs_mul, abs_of_pos ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg ξ) ht.2).trans_lt hξ
  have hω0 : |ω₀ - ω₀| < b₀ := by rw [sub_self, abs_zero]; exact (abs_nonneg ξ).trans_lt hξ
  calc ‖(A (ω₀ + t * ξ) - A ω₀) u‖
      ≤ (K_ALip * |(ω₀ + t * ξ) - ω₀|) * ‖u‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
          (hALip _ _ hω hω0) (norm_nonneg u))
    _ ≤ K_ALip * |ξ| * ‖u‖ := by
        rw [add_sub_cancel_left, abs_mul, abs_of_pos ht.1]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (abs_nonneg _) ht.2) hKALip) (norm_nonneg u)).trans_eq (by ring)

private theorem norm_quantA_term_sub_le {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : ℝ → (E →L[ℝ] F)) {ω₀ b₀ U K_ALip : ℝ}
    (hb₀ : 0 < b₀) (hU : 0 ≤ U) (hKALip : 0 ≤ K_ALip)
    (hALip : ∀ ω₁ ω₂ : ℝ, |ω₁ - ω₀| < b₀ → |ω₂ - ω₀| < b₀ →
      ‖A ω₁ - A ω₂‖ ≤ K_ALip * |ω₁ - ω₂|)
    {u u' : E} {ξ ξ' : ℝ} (hu : ‖u‖ ≤ U) (hξ : |ξ| ≤ b₀ / 4) (hξ' : |ξ'| ≤ b₀ / 4) :
    ‖ξ • (∫ t in (0 : ℝ)..1, (A (ω₀ + t * ξ) u - A ω₀ u)) -
        ξ' • (∫ t in (0 : ℝ)..1, (A (ω₀ + t * ξ') u' - A ω₀ u'))‖ ≤
      K_ALip * (U + b₀ / 4) * (|ξ| + |ξ'|) * (‖u - u'‖ + |ξ - ξ'|) := by
  have hξ_lt : |ξ| < b₀ := hξ.trans_lt (by linarith)
  have hξ'_lt : |ξ'| < b₀ := hξ'.trans_lt (by linarith)
  set I := ∫ t in (0 : ℝ)..1, (A (ω₀ + t * ξ) u - A ω₀ u)
  set I' := ∫ t in (0 : ℝ)..1, (A (ω₀ + t * ξ') u' - A ω₀ u')
  have hI : ‖I‖ ≤ K_ALip * |ξ| * U :=
    (norm_quantA_integral_le A hKALip hALip u hξ_lt).trans (by gcongr)
  have hI_diff : ‖I - I'‖ ≤ K_ALip * (U * |ξ - ξ'| + |ξ'| * ‖u - u'‖) := by
    rw [← intervalIntegral.integral_sub (intervalIntegrable_quantA A hKALip hALip u hξ_lt)
      (intervalIntegrable_quantA A hKALip hALip u' hξ'_lt)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_).trans_eq
      (by rw [sub_zero, abs_one, mul_one])
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hω1 : |ω₀ + t * ξ - ω₀| < b₀ := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg ξ) ht.2).trans_lt hξ_lt
    have hω2 : |ω₀ + t * ξ' - ω₀| < b₀ := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg ξ') ht.2).trans_lt hξ'_lt
    rw [show (A (ω₀ + t * ξ) u - A ω₀ u) - (A (ω₀ + t * ξ') u' - A ω₀ u') =
      (A (ω₀ + t * ξ) - A (ω₀ + t * ξ')) u + (A (ω₀ + t * ξ') - A ω₀) (u - u') by
      simp [sub_eq_add_neg]; abel]
    have ha1 : ‖(A (ω₀ + t * ξ) - A (ω₀ + t * ξ')) u‖ ≤ K_ALip * U * |ξ - ξ'| := by
      have hA : ‖A (ω₀ + t * ξ) - A (ω₀ + t * ξ')‖ ≤ K_ALip * |ξ - ξ'| := by
        refine (hALip _ _ hω1 hω2).trans ?_
        rw [show (ω₀ + t * ξ) - (ω₀ + t * ξ') = t * (ξ - ξ') by ring, abs_mul, abs_of_pos ht.1]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) ht.2) hKALip
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul hA hu (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have ha2 : ‖(A (ω₀ + t * ξ') - A ω₀) (u - u')‖ ≤ K_ALip * |ξ'| * ‖u - u'‖ := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      have hω0 : |ω₀ - ω₀| < b₀ := by rw [sub_self, abs_zero]; exact hb₀
      calc ‖A (ω₀ + t * ξ') - A ω₀‖ * ‖u - u'‖
          ≤ (K_ALip * |(ω₀ + t * ξ') - ω₀|) * ‖u - u'‖ :=
            mul_le_mul_of_nonneg_right (hALip _ _ hω2 hω0) (norm_nonneg _)
        _ ≤ K_ALip * |ξ'| * ‖u - u'‖ := by
            rw [add_sub_cancel_left, abs_mul, abs_of_pos ht.1]
            exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_of_le_one_left (abs_nonneg _) ht.2) hKALip) (norm_nonneg _)).trans_eq
              (by ring)
    exact (norm_add_le _ _).trans ((add_le_add ha1 ha2).trans_eq (by ring))
  rw [show ξ • I - ξ' • I' = (ξ - ξ') • I + ξ' • (I - I') by simp only [sub_smul, smul_sub]; abel]
  have hp1 : ‖(ξ - ξ') • I‖ ≤ K_ALip * (U + b₀ / 4) * |ξ| * (‖u - u'‖ + |ξ - ξ'|) := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |ξ - ξ'| * ‖I‖ ≤ (‖u - u'‖ + |ξ - ξ'|) * (K_ALip * |ξ| * (U + b₀ / 4)) :=
          mul_le_mul (le_add_of_nonneg_left (norm_nonneg _)) (hI.trans (by gcongr; linarith))
            (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hp2 : ‖ξ' • (I - I')‖ ≤ K_ALip * (U + b₀ / 4) * |ξ'| * (‖u - u'‖ + |ξ - ξ'|) := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |ξ'| * ‖I - I'‖ ≤ |ξ'| * (K_ALip * (U * |ξ - ξ'| + (b₀ / 4) * ‖u - u'‖)) :=
          mul_le_mul_of_nonneg_left (hI_diff.trans (by gcongr)) (abs_nonneg _)
      _ ≤ |ξ'| * (K_ALip * ((U + b₀ / 4) * |ξ - ξ'| + (U + b₀ / 4) * ‖u - u'‖)) := by
          gcongr <;> linarith
      _ = _ := by ring
  exact (norm_add_le _ _).trans ((add_le_add hp1 hp2).trans_eq (by ring))

/-- Uniform quadratic-in-`(ψ, ξ)` and linear-in-`a` norm bound for `quantRemainderR`. -/
theorem norm_quantRemainderR_le {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : ℝ → (E →L[ℝ] F))
    (B : E → ℝ → (E →L[ℝ] E →L[ℝ] F)) {ω₀ b₀ M_ν K_A K_ALip K_B : ℝ} (hb₀ : 0 < b₀)
    (hMν : 0 ≤ M_ν) (hKA : 0 ≤ K_A) (hKALip : 0 ≤ K_ALip) (hKB : 0 ≤ K_B)
    {ν : E} (hν : ‖ν‖ ≤ M_ν) (hA0 : ‖A ω₀‖ ≤ K_A)
    (hALip : ∀ ω₁ ω₂ : ℝ, |ω₁ - ω₀| < b₀ → |ω₂ - ω₀| < b₀ →
      ‖A ω₁ - A ω₂‖ ≤ K_ALip * |ω₁ - ω₂|)
    (hB : ∀ (φ : E) (ω : ℝ), ‖φ‖ + |ω - ω₀| < b₀ → ‖B φ ω‖ ≤ K_B)
    {ψ : E} {ξ a : ℝ} (hψ : ‖ψ‖ ≤ b₀ / 4) (hξ : |ξ| ≤ b₀ / 4)
    (ha : |a| ≤ b₀ / (4 * (M_ν + b₀ + 1))) :
    ‖quantRemainderR A B ω₀ ν ψ ξ a‖ ≤
      (K_A / 2 + K_ALip * (M_ν + b₀ / 4) + K_B * (M_ν + b₀ / 4) ^ 2) *
        (‖ψ‖ ^ 2 + |ξ| ^ 2 + |a|) := by
  have hu : ‖ν + ψ‖ ≤ M_ν + b₀ / 4 := (norm_add_le ν ψ).trans (add_le_add hν hψ)
  have hu_le : ‖ν + ψ‖ ≤ M_ν + b₀ + 1 := hu.trans (by linarith)
  have hξ_lt : |ξ| < b₀ := hξ.trans_lt (by linarith)
  have ha_mul : |a| * ‖ν + ψ‖ ≤ b₀ / 2 := by
    calc |a| * ‖ν + ψ‖
        ≤ (b₀ / (4 * (M_ν + b₀ + 1))) * (M_ν + b₀ + 1) :=
          mul_le_mul ha hu_le (norm_nonneg _) (by positivity)
      _ = b₀ / 4 := by field_simp [show M_ν + b₀ + 1 ≠ 0 by positivity]
      _ ≤ b₀ / 2 := by linarith
  have hT1 : ‖-(ξ • A ω₀ ψ)‖ ≤ (K_A / 2) * (‖ψ‖ ^ 2 + |ξ| ^ 2) := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs]
    have h1 := (ContinuousLinearMap.le_opNorm (A ω₀) ψ).trans
      (mul_le_mul_of_nonneg_right hA0 (norm_nonneg _))
    calc |ξ| * ‖A ω₀ ψ‖ ≤ (K_A / 2) * (2 * |ξ| * ‖ψ‖) := by
          linarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg ξ)]
      _ ≤ (K_A / 2) * (‖ψ‖ ^ 2 + |ξ| ^ 2) := mul_le_mul_of_nonneg_left
          ((two_mul_le_add_sq |ξ| ‖ψ‖).trans_eq (add_comm _ _)) (by positivity)
  have hB_ball : ∀ (φ : E) (ω : ℝ), ‖φ‖ ≤ b₀ / 2 → |ω - ω₀| < b₀ / 3 → ‖B φ ω‖ ≤ K_B :=
    fun φ ω hφ hω ↦ hB φ ω (by linarith)
  have hT2 : ‖a • ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
        t • B ((s * t * a) • (ν + ψ)) (ω₀ + ξ) (ν + ψ) (ν + ψ)‖ ≤
      K_B * (M_ν + b₀ / 4) ^ 2 * |a| := by
    rw [norm_smul, Real.norm_eq_abs]
    have hBI : ‖∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
          t • B ((s * t * a) • (ν + ψ)) (ω₀ + ξ) (ν + ψ) (ν + ψ)‖ ≤
        K_B * (M_ν + b₀ / 4) ^ 2 :=
      (norm_quantB_integral_ball_le B (b₀ := b₀ / 3) (R := b₀ / 2) hB_ball (ν + ψ) ha_mul
        (hξ.trans_lt (by linarith))).trans (by gcongr)
    exact (mul_le_mul_of_nonneg_left hBI (abs_nonneg _)).trans_eq (by ring)
  have hT3 : ‖ξ • ∫ t in (0 : ℝ)..1, (A (ω₀ + t * ξ) (ν + ψ) - A ω₀ (ν + ψ))‖ ≤
      K_ALip * (M_ν + b₀ / 4) * |ξ| ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    have hAI : ‖∫ t in (0 : ℝ)..1, (A (ω₀ + t * ξ) (ν + ψ) - A ω₀ (ν + ψ))‖ ≤
        K_ALip * |ξ| * (M_ν + b₀ / 4) :=
      (norm_quantA_integral_le A hKALip hALip (ν + ψ) hξ_lt).trans (by gcongr)
    exact (mul_le_mul_of_nonneg_left hAI (abs_nonneg _)).trans_eq (by ring)
  rw [quantRemainderR_def]
  have htri :=
    (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hT1 hT2)) hT3)
  have h1 : (K_A / 2) * (‖ψ‖ ^ 2 + |ξ| ^ 2) ≤ (K_A / 2) * (‖ψ‖ ^ 2 + |ξ| ^ 2 + |a|) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg a)) (by positivity)
  have h2 : K_B * (M_ν + b₀ / 4) ^ 2 * |a| ≤
      K_B * (M_ν + b₀ / 4) ^ 2 * (‖ψ‖ ^ 2 + |ξ| ^ 2 + |a|) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  have h3 : K_ALip * (M_ν + b₀ / 4) * |ξ| ^ 2 ≤
      K_ALip * (M_ν + b₀ / 4) * (‖ψ‖ ^ 2 + |ξ| ^ 2 + |a|) :=
    mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖ψ‖, abs_nonneg a]) (by positivity)
  calc ‖_‖
      ≤ (K_A / 2) * (‖ψ‖ ^ 2 + |ξ| ^ 2) + K_B * (M_ν + b₀ / 4) ^ 2 * |a| +
          K_ALip * (M_ν + b₀ / 4) * |ξ| ^ 2 := htri
    _ ≤ (K_A / 2) * (‖ψ‖ ^ 2 + |ξ| ^ 2 + |a|) +
          K_B * (M_ν + b₀ / 4) ^ 2 * (‖ψ‖ ^ 2 + |ξ| ^ 2 + |a|) +
          K_ALip * (M_ν + b₀ / 4) * (‖ψ‖ ^ 2 + |ξ| ^ 2 + |a|) :=
        add_le_add (add_le_add h1 h2) h3
    _ = _ := by ring

/-- Uniform state-Lipschitz bound for `quantRemainderR` in `(ψ, ξ)`. -/
theorem norm_quantRemainderR_sub_le {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : ℝ → (E →L[ℝ] F))
    (B : E → ℝ → (E →L[ℝ] E →L[ℝ] F)) {ω₀ b₀ M_ν K_A K_ALip K_B K_BLip : ℝ} (hb₀ : 0 < b₀)
    (hMν : 0 ≤ M_ν) (hKA : 0 ≤ K_A) (hKALip : 0 ≤ K_ALip) (hKB : 0 ≤ K_B) (hKBLip : 0 ≤ K_BLip)
    {ν : E} (hν : ‖ν‖ ≤ M_ν) (hA0 : ‖A ω₀‖ ≤ K_A)
    (hALip : ∀ ω₁ ω₂ : ℝ, |ω₁ - ω₀| < b₀ → |ω₂ - ω₀| < b₀ →
      ‖A ω₁ - A ω₂‖ ≤ K_ALip * |ω₁ - ω₂|)
    (hB : ∀ (φ : E) (ω : ℝ), ‖φ‖ + |ω - ω₀| < b₀ → ‖B φ ω‖ ≤ K_B)
    (hBLip : ∀ (φ₁ φ₂ : E) (ω₁ ω₂ : ℝ), ‖φ₁‖ + |ω₁ - ω₀| < b₀ → ‖φ₂‖ + |ω₂ - ω₀| < b₀ →
      ‖B φ₁ ω₁ - B φ₂ ω₂‖ ≤ K_BLip * (‖φ₁ - φ₂‖ + |ω₁ - ω₂|))
    {ψ ψ' : E} {ξ ξ' a : ℝ} (hψ : ‖ψ‖ ≤ b₀ / 4) (hψ' : ‖ψ'‖ ≤ b₀ / 4)
    (hξ : |ξ| ≤ b₀ / 4) (hξ' : |ξ'| ≤ b₀ / 4) (ha : |a| ≤ b₀ / (4 * (M_ν + b₀ + 1))) :
    ‖quantRemainderR A B ω₀ ν ψ ξ a - quantRemainderR A B ω₀ ν ψ' ξ' a‖ ≤
      (K_A + K_ALip * (M_ν + b₀ / 2) +
          K_BLip * (M_ν + b₀ / 4) ^ 2 * (b₀ / (4 * (M_ν + b₀ + 1)) + 1) +
          2 * K_B * (M_ν + b₀ / 4)) *
        (‖ψ‖ + ‖ψ'‖ + |ξ| + |ξ'| + |a|) * (‖ψ - ψ'‖ + |ξ - ξ'|) := by
  set U := M_ν + b₀ / 4
  set a₁ := b₀ / (4 * (M_ν + b₀ + 1))
  set u := ν + ψ
  set u' := ν + ψ'
  have hu : ‖u‖ ≤ U := (norm_add_le ν ψ).trans (add_le_add hν hψ)
  have hu' : ‖u'‖ ≤ U := (norm_add_le ν ψ').trans (add_le_add hν hψ')
  have hu_diff : u - u' = ψ - ψ' := by simp [u, u']
  have hU_le : U ≤ M_ν + b₀ + 1 := by dsimp [U]; linarith
  have ha₁U : a₁ * U ≤ b₀ / 2 := by
    calc a₁ * U ≤ a₁ * (M_ν + b₀ + 1) := mul_le_mul_of_nonneg_left hU_le (by positivity)
      _ = b₀ / 4 := by dsimp [a₁]; field_simp [show M_ν + b₀ + 1 ≠ 0 by positivity]
      _ ≤ b₀ / 2 := by linarith
  have hT1 :
      ‖-(ξ • A ω₀ ψ) - -(ξ' • A ω₀ ψ')‖ ≤ K_A * (‖ψ‖ + |ξ'|) * (‖ψ - ψ'‖ + |ξ - ξ'|) := by
    rw [show -(ξ • A ω₀ ψ) - -(ξ' • A ω₀ ψ') = -((ξ - ξ') • A ω₀ ψ + ξ' • A ω₀ (ψ - ψ')) by
      simp only [sub_smul, map_sub, smul_sub]; abel, norm_neg]
    have h1 : ‖(ξ - ξ') • A ω₀ ψ‖ ≤ K_A * ‖ψ‖ * |ξ - ξ'| := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hA0 (norm_nonneg _))) (abs_nonneg _)).trans_eq (by ring)
    have h2 : ‖ξ' • A ω₀ (ψ - ψ')‖ ≤ K_A * |ξ'| * ‖ψ - ψ'‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hA0 (norm_nonneg _))) (abs_nonneg _)).trans_eq (by ring)
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    have h1' : K_A * ‖ψ‖ * |ξ - ξ'| ≤ K_A * ‖ψ‖ * (‖ψ - ψ'‖ + |ξ - ξ'|) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg (ψ - ψ'))) (by positivity)
    have h2' : K_A * |ξ'| * ‖ψ - ψ'‖ ≤ K_A * |ξ'| * (‖ψ - ψ'‖ + |ξ - ξ'|) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg (ξ - ξ'))) (by positivity)
    linarith
  have hT2 :
      ‖a • (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, t • B ((s * t * a) • u) (ω₀ + ξ) u u) -
          a • (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
            t • B ((s * t * a) • u') (ω₀ + ξ') u' u')‖ ≤
        |a| * (K_BLip * U ^ 2 * (a₁ + 1) + 2 * K_B * U) * (‖ψ - ψ'‖ + |ξ - ξ'|) := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    have hB_sub := norm_quantB_integral_sub_ball_le B ω₀ (b₀ / 3) (b₀ / 2) U a₁ K_B K_BLip
      hKB hKBLip (by positivity) (by positivity) ha₁U
      (fun φ ω hφ hω ↦ hB φ ω (by linarith))
      (fun φ₁ φ₂ ω₁ ω₂ hφ₁ hφ₂ hω₁ hω₂ ↦ hBLip φ₁ φ₂ ω₁ ω₂ (by linarith) (by linarith))
      hu hu' (hξ.trans_lt (by linarith)) (hξ'.trans_lt (by linarith)) ha ha
    rw [sub_self, abs_zero, mul_zero, add_zero, hu_diff] at hB_sub
    have hB_bound :
        K_BLip * U ^ 2 * (a₁ * ‖ψ - ψ'‖ + |ξ - ξ'|) + 2 * K_B * U * ‖ψ - ψ'‖ ≤
          (K_BLip * U ^ 2 * (a₁ + 1) + 2 * K_B * U) * (‖ψ - ψ'‖ + |ξ - ξ'|) := by
      have ha_le : a₁ * ‖ψ - ψ'‖ + |ξ - ξ'| ≤ (a₁ + 1) * (‖ψ - ψ'‖ + |ξ - ξ'|) := by
        have ha_nn : 0 ≤ a₁ := by positivity
        have h1 : a₁ * ‖ψ - ψ'‖ ≤ a₁ * (‖ψ - ψ'‖ + |ξ - ξ'|) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg (ξ - ξ'))) ha_nn
        have h2 : |ξ - ξ'| ≤ ‖ψ - ψ'‖ + |ξ - ξ'| := le_add_of_nonneg_left (norm_nonneg _)
        linarith
      have hu_le : ‖ψ - ψ'‖ ≤ ‖ψ - ψ'‖ + |ξ - ξ'| := le_add_of_nonneg_right (abs_nonneg _)
      calc K_BLip * U ^ 2 * (a₁ * ‖ψ - ψ'‖ + |ξ - ξ'|) + 2 * K_B * U * ‖ψ - ψ'‖
          ≤ K_BLip * U ^ 2 * ((a₁ + 1) * (‖ψ - ψ'‖ + |ξ - ξ'|)) +
              2 * K_B * U * (‖ψ - ψ'‖ + |ξ - ξ'|) := by gcongr
        _ = (K_BLip * U ^ 2 * (a₁ + 1) + 2 * K_B * U) * (‖ψ - ψ'‖ + |ξ - ξ'|) := by ring
    exact (mul_le_mul_of_nonneg_left (hB_sub.trans hB_bound) (abs_nonneg _)).trans_eq (by ring)
  have hT3 :
      ‖ξ • (∫ t in (0 : ℝ)..1, (A (ω₀ + t * ξ) u - A ω₀ u)) -
          ξ' • (∫ t in (0 : ℝ)..1, (A (ω₀ + t * ξ') u' - A ω₀ u'))‖ ≤
        K_ALip * (U + b₀ / 4) * (|ξ| + |ξ'|) * (‖ψ - ψ'‖ + |ξ - ξ'|) := by
    have h := norm_quantA_term_sub_le A hb₀ (by positivity) hKALip hALip (u' := u') hu hξ hξ'
    rwa [hu_diff] at h
  rw [quantRemainderR_def, quantRemainderR_def,
    show (-(ξ • A ω₀ ψ) - a • (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
          t • B ((s * t * a) • (ν + ψ)) (ω₀ + ξ) (ν + ψ) (ν + ψ)) -
        ξ • (∫ t in (0 : ℝ)..1, (A (ω₀ + t * ξ) (ν + ψ) - A ω₀ (ν + ψ)))) -
      (-(ξ' • A ω₀ ψ') - a • (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
          t • B ((s * t * a) • (ν + ψ')) (ω₀ + ξ') (ν + ψ') (ν + ψ')) -
        ξ' • (∫ t in (0 : ℝ)..1, (A (ω₀ + t * ξ') (ν + ψ') - A ω₀ (ν + ψ')))) =
      (-(ξ • A ω₀ ψ) - -(ξ' • A ω₀ ψ')) -
        (a • (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, t • B ((s * t * a) • u) (ω₀ + ξ) u u) -
          a • (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
            t • B ((s * t * a) • u') (ω₀ + ξ') u' u')) -
        (ξ • (∫ t in (0 : ℝ)..1, (A (ω₀ + t * ξ) u - A ω₀ u)) -
          ξ' • (∫ t in (0 : ℝ)..1, (A (ω₀ + t * ξ') u' - A ω₀ u'))) by dsimp [u, u']; abel]
  have htri :=
    (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hT1 hT2)) hT3)
  set S := ‖ψ‖ + ‖ψ'‖ + |ξ| + |ξ'| + |a|
  set D := ‖ψ - ψ'‖ + |ξ - ξ'|
  have h1 : K_A * (‖ψ‖ + |ξ'|) * D ≤ K_A * S * D := by
    gcongr; linarith [norm_nonneg ψ', abs_nonneg ξ, abs_nonneg a]
  have h2 : |a| * (K_BLip * U ^ 2 * (a₁ + 1) + 2 * K_B * U) * D ≤
      S * (K_BLip * U ^ 2 * (a₁ + 1) + 2 * K_B * U) * D := by
    gcongr; linarith [norm_nonneg ψ, norm_nonneg ψ', abs_nonneg ξ, abs_nonneg ξ']
  have h3 : K_ALip * (U + b₀ / 4) * (|ξ| + |ξ'|) * D ≤ K_ALip * (M_ν + b₀ / 2) * S * D := by
    rw [show U + b₀ / 4 = M_ν + b₀ / 2 by dsimp [U]; ring]
    gcongr; linarith [norm_nonneg ψ, norm_nonneg ψ', abs_nonneg a]
  exact htri.trans ((add_le_add (add_le_add h1 h2) h3).trans_eq (by ring))

/-- Uniform parameter-Lipschitz bound for `quantRemainderR` in `a`. -/
theorem norm_quantRemainderR_sub_param_le {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : ℝ → (E →L[ℝ] F))
    (B : E → ℝ → (E →L[ℝ] E →L[ℝ] F)) {ω₀ b₀ M_ν K_B K_BLip : ℝ} (hb₀ : 0 < b₀)
    (hMν : 0 ≤ M_ν) (hKB : 0 ≤ K_B) (hKBLip : 0 ≤ K_BLip)
    {ν : E} (hν : ‖ν‖ ≤ M_ν)
    (hB : ∀ (φ : E) (ω : ℝ), ‖φ‖ + |ω - ω₀| < b₀ → ‖B φ ω‖ ≤ K_B)
    (hBLip : ∀ (φ₁ φ₂ : E) (ω₁ ω₂ : ℝ), ‖φ₁‖ + |ω₁ - ω₀| < b₀ → ‖φ₂‖ + |ω₂ - ω₀| < b₀ →
      ‖B φ₁ ω₁ - B φ₂ ω₂‖ ≤ K_BLip * (‖φ₁ - φ₂‖ + |ω₁ - ω₂|))
    {ψ : E} {ξ a a' : ℝ} (hψ : ‖ψ‖ ≤ b₀ / 4) (hξ : |ξ| ≤ b₀ / 4)
    (ha : |a| ≤ b₀ / (4 * (M_ν + b₀ + 1))) (ha' : |a'| ≤ b₀ / (4 * (M_ν + b₀ + 1))) :
    ‖quantRemainderR A B ω₀ ν ψ ξ a - quantRemainderR A B ω₀ ν ψ ξ a'‖ ≤
      (K_B * (M_ν + b₀ / 4) ^ 2 +
          (b₀ / (4 * (M_ν + b₀ + 1))) * K_BLip * (M_ν + b₀ / 4) ^ 3) * |a - a'| := by
  set U := M_ν + b₀ / 4
  set a₁ := b₀ / (4 * (M_ν + b₀ + 1))
  set u := ν + ψ
  have hu : ‖u‖ ≤ U := (norm_add_le ν ψ).trans (add_le_add hν hψ)
  have hU_le : U ≤ M_ν + b₀ + 1 := by dsimp [U]; linarith
  have ha₁U : a₁ * U ≤ b₀ / 2 := by
    calc a₁ * U ≤ a₁ * (M_ν + b₀ + 1) := mul_le_mul_of_nonneg_left hU_le (by positivity)
      _ = b₀ / 4 := by dsimp [a₁]; field_simp [show M_ν + b₀ + 1 ≠ 0 by positivity]
      _ ≤ b₀ / 2 := by linarith
  have hB_ball : ∀ (φ : E) (ω : ℝ), ‖φ‖ ≤ b₀ / 2 → |ω - ω₀| < b₀ / 3 → ‖B φ ω‖ ≤ K_B :=
    fun φ ω hφ hω ↦ hB φ ω (by linarith)
  have hBLip_ball : ∀ (φ₁ φ₂ : E) (ω₁ ω₂ : ℝ), ‖φ₁‖ ≤ b₀ / 2 → ‖φ₂‖ ≤ b₀ / 2 →
      |ω₁ - ω₀| < b₀ / 3 → |ω₂ - ω₀| < b₀ / 3 →
      ‖B φ₁ ω₁ - B φ₂ ω₂‖ ≤ K_BLip * (‖φ₁ - φ₂‖ + |ω₁ - ω₂|) :=
    fun φ₁ φ₂ ω₁ ω₂ hφ₁ hφ₂ hω₁ hω₂ ↦ hBLip φ₁ φ₂ ω₁ ω₂ (by linarith) (by linarith)
  set J := fun x : ℝ ↦
    ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, t • B ((s * t * x) • u) (ω₀ + ξ) u u
  have hJ_norm : ‖J a‖ ≤ K_B * U ^ 2 :=
    (norm_quantB_integral_ball_le B (b₀ := b₀ / 3) (R := b₀ / 2) hB_ball u
      ((mul_le_mul ha hu (norm_nonneg _) (by positivity)).trans ha₁U)
      (hξ.trans_lt (by linarith))).trans (by gcongr)
  have hJ_diff : ‖J a - J a'‖ ≤ K_BLip * U ^ 3 * |a - a'| := by
    have hsub := norm_quantB_integral_sub_ball_le B ω₀ (b₀ / 3) (b₀ / 2) U a₁ K_B K_BLip
      hKB hKBLip (by positivity) (by positivity) ha₁U hB_ball hBLip_ball hu hu
      (hξ.trans_lt (by linarith)) (hξ.trans_lt (by linarith)) ha ha'
    rw [sub_self, sub_self, norm_zero, abs_zero, mul_zero, zero_add, add_zero, mul_zero,
      add_zero] at hsub
    exact hsub.trans_eq (by ring)
  rw [show quantRemainderR A B ω₀ ν ψ ξ a - quantRemainderR A B ω₀ ν ψ ξ a' =
      -((a - a') • J a + a' • (J a - J a')) by
    rw [quantRemainderR_def, quantRemainderR_def]
    simp only [sub_smul, smul_sub]; dsimp [J, u]; abel, norm_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc |a - a'| * ‖J a‖ + |a'| * ‖J a - J a'‖
      ≤ |a - a'| * (K_B * U ^ 2) + a₁ * (K_BLip * U ^ 3 * |a - a'|) :=
        add_le_add (mul_le_mul_of_nonneg_left hJ_norm (abs_nonneg _))
          (mul_le_mul ha' hJ_diff (norm_nonneg _) (by positivity))
    _ = _ := by ring

private lemma abs_quantLinearProjP_le {F F₀ : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] (ι_cod : F →L[ℝ] F₀) {denom : ℝ} {μ₁₀ : F₀}
    {N_cod δ_tr : ℝ} (hN_cod : ‖ι_cod‖ ≤ N_cod) (hδ_tr : 0 < δ_tr) (hdenom : δ_tr ≤ |denom|)
    (hμ₁ : ‖μ₁₀‖ ≤ 1) (η : F) :
    |quantLinearProjP ι_cod denom μ₁₀ η| ≤ (N_cod / δ_tr) * ‖η‖ := by
  have hι : ‖ι_cod η‖ ≤ N_cod * ‖η‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hN_cod (norm_nonneg _))
  have hN_nn : 0 ≤ N_cod := (norm_nonneg ι_cod).trans hN_cod
  rw [quantLinearProjP_apply, abs_div]
  calc |inner ℝ (ι_cod η) μ₁₀| / |denom|
      ≤ (‖ι_cod η‖ * ‖μ₁₀‖) / δ_tr :=
        div_le_div₀ (by positivity) (abs_real_inner_le_norm _ _) hδ_tr hdenom
    _ ≤ (N_cod * ‖η‖ * 1) / δ_tr := by gcongr
    _ = (N_cod / δ_tr) * ‖η‖ := by ring

private lemma norm_quantPsiLinear_le {E F F₀ Y_tgt : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F₀]
    [InnerProductSpace ℝ F₀] [NormedAddCommGroup Y_tgt] [NormedSpace ℝ Y_tgt]
    (ι_cod : F →L[ℝ] F₀) (Linv : Y_tgt →L[ℝ] E) (projY : F →L[ℝ] Y_tgt)
    (Aν : F) {denom : ℝ} {μ₁₀ : F₀} {M_ν K_A C_coerc C_proj N_cod δ_tr : ℝ}
    (hC_coerc : 0 ≤ C_coerc) (hC_proj : 0 ≤ C_proj) (hN_cod : 0 ≤ N_cod) (hδ_tr : 0 < δ_tr)
    (hLinv : ∀ η, ‖Linv η‖ ≤ C_coerc * ‖η‖) (hprojY : ∀ η, ‖projY η‖ ≤ C_proj * ‖η‖)
    (hι_cod : ‖ι_cod‖ ≤ N_cod) (hdenom : δ_tr ≤ |denom|) (hμ₁ : ‖μ₁₀‖ ≤ 1)
    (hAν : ‖Aν‖ ≤ K_A * M_ν) (r : F) :
    ‖Linv (projY (r - quantLinearProjP ι_cod denom μ₁₀ r • Aν))‖ ≤
      C_coerc * C_proj * (1 + (N_cod / δ_tr) * (K_A * M_ν)) * ‖r‖ := by
  have h1 : ‖r - quantLinearProjP ι_cod denom μ₁₀ r • Aν‖ ≤
      (1 + (N_cod / δ_tr) * (K_A * M_ν)) * ‖r‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have h2 : |quantLinearProjP ι_cod denom μ₁₀ r| * ‖Aν‖ ≤
        ((N_cod / δ_tr) * ‖r‖) * (K_A * M_ν) :=
      mul_le_mul (abs_quantLinearProjP_le ι_cod hι_cod hδ_tr hdenom hμ₁ r) hAν
        (norm_nonneg _) (by positivity)
    linarith
  calc ‖Linv (projY (r - quantLinearProjP ι_cod denom μ₁₀ r • Aν))‖
      ≤ C_coerc * (C_proj * ‖r - quantLinearProjP ι_cod denom μ₁₀ r • Aν‖) :=
        (hLinv _).trans (mul_le_mul_of_nonneg_left (hprojY _) hC_coerc)
    _ ≤ C_coerc * (C_proj * ((1 + (N_cod / δ_tr) * (K_A * M_ν)) * ‖r‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hC_proj) hC_coerc
    _ = _ := by ring

private def quantMapPsiGen {E F F₀ Y_tgt : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀]
    [NormedAddCommGroup Y_tgt] [NormedSpace ℝ Y_tgt]
    (ι_dom : E →L[ℝ] F₀) (ι_cod : F →L[ℝ] F₀) {ν₁₀ ν₂₀ : F₀} (μ₁₀ : F₀)
    (Linv : Y_tgt →L[ℝ] quantXInfty ι_dom ν₁₀ ν₂₀) (projY : F →L[ℝ] Y_tgt)
    (A : ℝ → (E →L[ℝ] F)) (B : E → ℝ → (E →L[ℝ] E →L[ℝ] F))
    (ω₀ denom : ℝ) (ν : E) (ψ : quantXInfty ι_dom ν₁₀ ν₂₀) (ξ a : ℝ) :
    quantXInfty ι_dom ν₁₀ ν₂₀ :=
  let r := quantRemainderR A B ω₀ ν ψ.1 ξ a
  Linv (projY (r - quantLinearProjP ι_cod denom μ₁₀ r • A ω₀ ν))

private def quantMapXiGen {E F F₀ Y_tgt : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀]
    [NormedAddCommGroup Y_tgt] [NormedSpace ℝ Y_tgt]
    (ι_dom : E →L[ℝ] F₀) (ι_cod : F →L[ℝ] F₀) {ν₁₀ ν₂₀ : F₀} (μ₁₀ : F₀)
    (Linv : Y_tgt →L[ℝ] quantXInfty ι_dom ν₁₀ ν₂₀) (projY : F →L[ℝ] Y_tgt)
    (A : ℝ → (E →L[ℝ] F)) (B : E → ℝ → (E →L[ℝ] E →L[ℝ] F))
    (ω₀ denom : ℝ) (ν : E) (ψ : quantXInfty ι_dom ν₁₀ ν₂₀) (ξ a : ℝ) : ℝ :=
  quantLinearProjP ι_cod denom μ₁₀
    (quantRemainderR A B ω₀ ν
      (quantMapPsiGen ι_dom ι_cod μ₁₀ Linv projY A B ω₀ denom ν ψ ξ a).1 ξ a)

private lemma quantMapPsiGen_sub_eq {E F F₀ Y_tgt : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀]
    [NormedAddCommGroup Y_tgt] [NormedSpace ℝ Y_tgt]
    (ι_dom : E →L[ℝ] F₀) (ι_cod : F →L[ℝ] F₀) {ν₁₀ ν₂₀ : F₀} (μ₁₀ : F₀)
    (Linv : Y_tgt →L[ℝ] quantXInfty ι_dom ν₁₀ ν₂₀) (projY : F →L[ℝ] Y_tgt)
    (A : ℝ → (E →L[ℝ] F)) (B : E → ℝ → (E →L[ℝ] E →L[ℝ] F))
    (ω₀ denom : ℝ) (ν : E) (ψ ψ' : quantXInfty ι_dom ν₁₀ ν₂₀) (ξ ξ' a a' : ℝ) :
    quantMapPsiGen ι_dom ι_cod μ₁₀ Linv projY A B ω₀ denom ν ψ ξ a -
        quantMapPsiGen ι_dom ι_cod μ₁₀ Linv projY A B ω₀ denom ν ψ' ξ' a' =
      Linv (projY ((quantRemainderR A B ω₀ ν ψ.1 ξ a - quantRemainderR A B ω₀ ν ψ'.1 ξ' a') -
        quantLinearProjP ι_cod denom μ₁₀
          (quantRemainderR A B ω₀ ν ψ.1 ξ a - quantRemainderR A B ω₀ ν ψ'.1 ξ' a') • A ω₀ ν)) := by
  dsimp [quantMapPsiGen]
  rw [← map_sub Linv, ← map_sub projY]
  refine congr_arg (fun z ↦ Linv (projY z)) ?_
  simp only [quantLinearProjP_apply, map_sub, inner_sub_left, sub_div, sub_smul]
  abel

private lemma quantMapXiGen_sub_eq {E F F₀ Y_tgt : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀]
    [NormedAddCommGroup Y_tgt] [NormedSpace ℝ Y_tgt]
    (ι_dom : E →L[ℝ] F₀) (ι_cod : F →L[ℝ] F₀) {ν₁₀ ν₂₀ : F₀} (μ₁₀ : F₀)
    (Linv : Y_tgt →L[ℝ] quantXInfty ι_dom ν₁₀ ν₂₀) (projY : F →L[ℝ] Y_tgt)
    (A : ℝ → (E →L[ℝ] F)) (B : E → ℝ → (E →L[ℝ] E →L[ℝ] F))
    (ω₀ denom : ℝ) (ν : E) (ψ ψ' : quantXInfty ι_dom ν₁₀ ν₂₀) (ξ ξ' a a' : ℝ) :
    quantMapXiGen ι_dom ι_cod μ₁₀ Linv projY A B ω₀ denom ν ψ ξ a -
        quantMapXiGen ι_dom ι_cod μ₁₀ Linv projY A B ω₀ denom ν ψ' ξ' a' =
      quantLinearProjP ι_cod denom μ₁₀
        (quantRemainderR A B ω₀ ν
          (quantMapPsiGen ι_dom ι_cod μ₁₀ Linv projY A B ω₀ denom ν ψ ξ a).1 ξ a -
        quantRemainderR A B ω₀ ν
          (quantMapPsiGen ι_dom ι_cod μ₁₀ Linv projY A B ω₀ denom ν ψ' ξ' a').1 ξ' a') := by
  dsimp [quantMapXiGen]
  simp only [quantLinearProjP_apply, map_sub, inner_sub_left, sub_div]

private theorem norm_quantMapPsiGen_le {E F F₀ Y_tgt : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F₀]
    [InnerProductSpace ℝ F₀] [NormedAddCommGroup Y_tgt] [NormedSpace ℝ Y_tgt]
    (ι_dom : E →L[ℝ] F₀) (ι_cod : F →L[ℝ] F₀) {ν₁₀ ν₂₀ : F₀} (μ₁₀ : F₀)
    (Linv : Y_tgt →L[ℝ] quantXInfty ι_dom ν₁₀ ν₂₀) (projY : F →L[ℝ] Y_tgt)
    (A : ℝ → (E →L[ℝ] F)) (B : E → ℝ → (E →L[ℝ] E →L[ℝ] F))
    {ω₀ denom b₀ M_ν K_A K_ALip K_B C_coerc C_proj N_cod δ_tr : ℝ}
    (hb₀ : 0 < b₀) (hMν : 0 ≤ M_ν) (hKA : 0 ≤ K_A) (hKALip : 0 ≤ K_ALip) (hKB : 0 ≤ K_B)
    (hC_coerc : 0 ≤ C_coerc) (hC_proj : 0 ≤ C_proj) (hN_cod : 0 ≤ N_cod) (hδ_tr : 0 < δ_tr)
    {ν : E} (hν : ‖ν‖ ≤ M_ν) (hA0 : ‖A ω₀‖ ≤ K_A)
    (hALip : ∀ ω₁ ω₂ : ℝ, |ω₁ - ω₀| < b₀ → |ω₂ - ω₀| < b₀ → ‖A ω₁ - A ω₂‖ ≤ K_ALip * |ω₁ - ω₂|)
    (hB : ∀ (φ : E) (ω : ℝ), ‖φ‖ + |ω - ω₀| < b₀ → ‖B φ ω‖ ≤ K_B)
    (hLinv : ∀ η, ‖Linv η‖ ≤ C_coerc * ‖η‖) (hprojY : ∀ η, ‖projY η‖ ≤ C_proj * ‖η‖)
    (hι_cod : ‖ι_cod‖ ≤ N_cod) (hdenom : δ_tr ≤ |denom|) (hμ₁ : ‖μ₁₀‖ ≤ 1)
    {ψ : quantXInfty ι_dom ν₁₀ ν₂₀} {ξ a : ℝ} (hψ : ‖ψ‖ ≤ b₀ / 4) (hξ : |ξ| ≤ b₀ / 4)
    (ha : |a| ≤ b₀ / (4 * (M_ν + b₀ + 1))) :
    ‖quantMapPsiGen ι_dom ι_cod μ₁₀ Linv projY A B ω₀ denom ν ψ ξ a‖ ≤
      (C_coerc * C_proj * (1 + (N_cod / δ_tr) * (K_A * M_ν))) *
        (K_A / 2 + K_ALip * (M_ν + b₀ / 4) + K_B * (M_ν + b₀ / 4) ^ 2) *
        (‖ψ‖ ^ 2 + |ξ| ^ 2 + |a|) := by
  have hAν : ‖A ω₀ ν‖ ≤ K_A * M_ν :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hA0 hν (norm_nonneg _) hKA)
  have hL := norm_quantPsiLinear_le ι_cod Linv projY (A ω₀ ν) hC_coerc hC_proj hN_cod hδ_tr
    hLinv hprojY hι_cod hdenom hμ₁ hAν (quantRemainderR A B ω₀ ν ψ.1 ξ a)
  have hR := norm_quantRemainderR_le A B hb₀ hMν hKA hKALip hKB hν hA0 hALip hB (ψ := ψ.1) hψ hξ ha
  set K_Psi := C_coerc * C_proj * (1 + (N_cod / δ_tr) * (K_A * M_ν))
  set C_R := K_A / 2 + K_ALip * (M_ν + b₀ / 4) + K_B * (M_ν + b₀ / 4) ^ 2
  set S := ‖ψ‖ ^ 2 + |ξ| ^ 2 + |a|
  have hψ_coe : ‖ψ.1‖ = ‖ψ‖ := rfl
  rw [hψ_coe] at hR
  change ‖quantMapPsiGen ι_dom ι_cod μ₁₀ Linv projY A B ω₀ denom ν ψ ξ a‖ ≤
    K_Psi * ‖quantRemainderR A B ω₀ ν ψ.1 ξ a‖ at hL
  change ‖quantRemainderR A B ω₀ ν ψ.1 ξ a‖ ≤ C_R * S at hR
  change ‖quantMapPsiGen ι_dom ι_cod μ₁₀ Linv projY A B ω₀ denom ν ψ ξ a‖ ≤ K_Psi * C_R * S
  exact hL.trans ((mul_le_mul_of_nonneg_left hR (by dsimp [K_Psi]; positivity)).trans_eq
    (by simp only [mul_assoc]))

private theorem norm_quantMapPsiGen_sub_le {E F F₀ Y_tgt : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F₀]
    [InnerProductSpace ℝ F₀] [NormedAddCommGroup Y_tgt] [NormedSpace ℝ Y_tgt]
    (ι_dom : E →L[ℝ] F₀) (ι_cod : F →L[ℝ] F₀) {ν₁₀ ν₂₀ : F₀} (μ₁₀ : F₀)
    (Linv : Y_tgt →L[ℝ] quantXInfty ι_dom ν₁₀ ν₂₀) (projY : F →L[ℝ] Y_tgt)
    (A : ℝ → (E →L[ℝ] F)) (B : E → ℝ → (E →L[ℝ] E →L[ℝ] F))
    {ω₀ denom b₀ M_ν K_A K_ALip K_B K_BLip C_coerc C_proj N_cod δ_tr : ℝ}
    (hb₀ : 0 < b₀) (hMν : 0 ≤ M_ν) (hKA : 0 ≤ K_A) (hKALip : 0 ≤ K_ALip) (hKB : 0 ≤ K_B)
    (hKBLip : 0 ≤ K_BLip) (hC_coerc : 0 ≤ C_coerc) (hC_proj : 0 ≤ C_proj) (hN_cod : 0 ≤ N_cod)
    (hδ_tr : 0 < δ_tr) {ν : E} (hν : ‖ν‖ ≤ M_ν) (hA0 : ‖A ω₀‖ ≤ K_A)
    (hALip : ∀ ω₁ ω₂ : ℝ, |ω₁ - ω₀| < b₀ → |ω₂ - ω₀| < b₀ → ‖A ω₁ - A ω₂‖ ≤ K_ALip * |ω₁ - ω₂|)
    (hB : ∀ (φ : E) (ω : ℝ), ‖φ‖ + |ω - ω₀| < b₀ → ‖B φ ω‖ ≤ K_B)
    (hBLip : ∀ (φ₁ φ₂ : E) (ω₁ ω₂ : ℝ), ‖φ₁‖ + |ω₁ - ω₀| < b₀ → ‖φ₂‖ + |ω₂ - ω₀| < b₀ →
      ‖B φ₁ ω₁ - B φ₂ ω₂‖ ≤ K_BLip * (‖φ₁ - φ₂‖ + |ω₁ - ω₂|))
    (hLinv : ∀ η, ‖Linv η‖ ≤ C_coerc * ‖η‖) (hprojY : ∀ η, ‖projY η‖ ≤ C_proj * ‖η‖)
    (hι_cod : ‖ι_cod‖ ≤ N_cod) (hdenom : δ_tr ≤ |denom|) (hμ₁ : ‖μ₁₀‖ ≤ 1)
    {ψ ψ' : quantXInfty ι_dom ν₁₀ ν₂₀} {ξ ξ' a : ℝ} (hψ : ‖ψ‖ ≤ b₀ / 4) (hψ' : ‖ψ'‖ ≤ b₀ / 4)
    (hξ : |ξ| ≤ b₀ / 4) (hξ' : |ξ'| ≤ b₀ / 4) (ha : |a| ≤ b₀ / (4 * (M_ν + b₀ + 1))) :
    ‖quantMapPsiGen ι_dom ι_cod μ₁₀ Linv projY A B ω₀ denom ν ψ ξ a -
        quantMapPsiGen ι_dom ι_cod μ₁₀ Linv projY A B ω₀ denom ν ψ' ξ' a‖ ≤
      (C_coerc * C_proj * (1 + (N_cod / δ_tr) * (K_A * M_ν))) *
        (K_A + K_ALip * (M_ν + b₀ / 2) +
            K_BLip * (M_ν + b₀ / 4) ^ 2 * (b₀ / (4 * (M_ν + b₀ + 1)) + 1) +
            2 * K_B * (M_ν + b₀ / 4)) *
        (‖ψ‖ + ‖ψ'‖ + |ξ| + |ξ'| + |a|) * (‖ψ - ψ'‖ + |ξ - ξ'|) := by
  rw [quantMapPsiGen_sub_eq]
  have hAν : ‖A ω₀ ν‖ ≤ K_A * M_ν :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hA0 hν (norm_nonneg _) hKA)
  have hL := norm_quantPsiLinear_le ι_cod Linv projY (A ω₀ ν) hC_coerc hC_proj hN_cod hδ_tr
    hLinv hprojY hι_cod hdenom hμ₁ hAν
    (quantRemainderR A B ω₀ ν ψ.1 ξ a - quantRemainderR A B ω₀ ν ψ'.1 ξ' a)
  have hR := norm_quantRemainderR_sub_le A B hb₀ hMν hKA hKALip hKB hKBLip hν hA0 hALip hB hBLip
    (ψ := ψ.1) (ψ' := ψ'.1) hψ hψ' hξ hξ' ha
  set K_Psi := C_coerc * C_proj * (1 + (N_cod / δ_tr) * (K_A * M_ν))
  set C_sub := K_A + K_ALip * (M_ν + b₀ / 2) +
    K_BLip * (M_ν + b₀ / 4) ^ 2 * (b₀ / (4 * (M_ν + b₀ + 1)) + 1) + 2 * K_B * (M_ν + b₀ / 4)
  set S := ‖ψ‖ + ‖ψ'‖ + |ξ| + |ξ'| + |a|
  set D := ‖ψ - ψ'‖ + |ξ - ξ'|
  have hψ1 : ‖ψ.1‖ = ‖ψ‖ := rfl
  have hψ2 : ‖ψ'.1‖ = ‖ψ'‖ := rfl
  have hψd : ‖ψ.1 - ψ'.1‖ = ‖ψ - ψ'‖ := rfl
  rw [hψ1, hψ2, hψd] at hR
  change ‖Linv (projY _)‖ ≤ K_Psi * ‖_‖ at hL
  change ‖quantRemainderR A B ω₀ ν ψ.1 ξ a - quantRemainderR A B ω₀ ν ψ'.1 ξ' a‖ ≤
    C_sub * S * D at hR
  change ‖Linv (projY _)‖ ≤ K_Psi * C_sub * S * D
  exact hL.trans ((mul_le_mul_of_nonneg_left hR (by dsimp [K_Psi]; positivity)).trans_eq
    (by simp only [mul_assoc]))

private theorem norm_quantMapPsiGen_sub_param_le {E F F₀ Y_tgt : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F₀]
    [InnerProductSpace ℝ F₀] [NormedAddCommGroup Y_tgt] [NormedSpace ℝ Y_tgt]
    (ι_dom : E →L[ℝ] F₀) (ι_cod : F →L[ℝ] F₀) {ν₁₀ ν₂₀ : F₀} (μ₁₀ : F₀)
    (Linv : Y_tgt →L[ℝ] quantXInfty ι_dom ν₁₀ ν₂₀) (projY : F →L[ℝ] Y_tgt)
    (A : ℝ → (E →L[ℝ] F)) (B : E → ℝ → (E →L[ℝ] E →L[ℝ] F))
    {ω₀ denom b₀ M_ν K_A K_B K_BLip C_coerc C_proj N_cod δ_tr : ℝ}
    (hb₀ : 0 < b₀) (hMν : 0 ≤ M_ν) (hKA : 0 ≤ K_A) (hKB : 0 ≤ K_B) (hKBLip : 0 ≤ K_BLip)
    (hC_coerc : 0 ≤ C_coerc) (hC_proj : 0 ≤ C_proj) (hN_cod : 0 ≤ N_cod) (hδ_tr : 0 < δ_tr)
    {ν : E} (hν : ‖ν‖ ≤ M_ν) (hA0 : ‖A ω₀‖ ≤ K_A)
    (hB : ∀ (φ : E) (ω : ℝ), ‖φ‖ + |ω - ω₀| < b₀ → ‖B φ ω‖ ≤ K_B)
    (hBLip : ∀ (φ₁ φ₂ : E) (ω₁ ω₂ : ℝ), ‖φ₁‖ + |ω₁ - ω₀| < b₀ → ‖φ₂‖ + |ω₂ - ω₀| < b₀ →
      ‖B φ₁ ω₁ - B φ₂ ω₂‖ ≤ K_BLip * (‖φ₁ - φ₂‖ + |ω₁ - ω₂|))
    (hLinv : ∀ η, ‖Linv η‖ ≤ C_coerc * ‖η‖) (hprojY : ∀ η, ‖projY η‖ ≤ C_proj * ‖η‖)
    (hι_cod : ‖ι_cod‖ ≤ N_cod) (hdenom : δ_tr ≤ |denom|) (hμ₁ : ‖μ₁₀‖ ≤ 1)
    {ψ : quantXInfty ι_dom ν₁₀ ν₂₀} {ξ a a' : ℝ} (hψ : ‖ψ‖ ≤ b₀ / 4) (hξ : |ξ| ≤ b₀ / 4)
    (ha : |a| ≤ b₀ / (4 * (M_ν + b₀ + 1))) (ha' : |a'| ≤ b₀ / (4 * (M_ν + b₀ + 1))) :
    ‖quantMapPsiGen ι_dom ι_cod μ₁₀ Linv projY A B ω₀ denom ν ψ ξ a -
        quantMapPsiGen ι_dom ι_cod μ₁₀ Linv projY A B ω₀ denom ν ψ ξ a'‖ ≤
      (C_coerc * C_proj * (1 + (N_cod / δ_tr) * (K_A * M_ν))) *
        (K_B * (M_ν + b₀ / 4) ^ 2 +
          (b₀ / (4 * (M_ν + b₀ + 1))) * K_BLip * (M_ν + b₀ / 4) ^ 3) * |a - a'| := by
  rw [quantMapPsiGen_sub_eq]
  have hAν : ‖A ω₀ ν‖ ≤ K_A * M_ν :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hA0 hν (norm_nonneg _) hKA)
  have hL := norm_quantPsiLinear_le ι_cod Linv projY (A ω₀ ν) hC_coerc hC_proj hN_cod hδ_tr
    hLinv hprojY hι_cod hdenom hμ₁ hAν
    (quantRemainderR A B ω₀ ν ψ.1 ξ a - quantRemainderR A B ω₀ ν ψ.1 ξ a')
  have hR := norm_quantRemainderR_sub_param_le A B hb₀ hMν hKB hKBLip hν hB hBLip
    (ψ := ψ.1) hψ hξ ha ha'
  set K_Psi := C_coerc * C_proj * (1 + (N_cod / δ_tr) * (K_A * M_ν))
  set L_R := K_B * (M_ν + b₀ / 4) ^ 2 + (b₀ / (4 * (M_ν + b₀ + 1))) * K_BLip * (M_ν + b₀ / 4) ^ 3
  change ‖Linv (projY _)‖ ≤ K_Psi * ‖_‖ at hL
  change ‖quantRemainderR A B ω₀ ν ψ.1 ξ a - quantRemainderR A B ω₀ ν ψ.1 ξ a'‖ ≤ L_R * |a - a'|
    at hR
  change ‖Linv (projY _)‖ ≤ K_Psi * L_R * |a - a'|
  exact hL.trans ((mul_le_mul_of_nonneg_left hR (by dsimp [K_Psi]; positivity)).trans_eq
    (by simp only [mul_assoc]))

private theorem abs_quantMapXiGen_le {E F F₀ Y_tgt : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F₀]
    [InnerProductSpace ℝ F₀] [NormedAddCommGroup Y_tgt] [NormedSpace ℝ Y_tgt]
    (ι_dom : E →L[ℝ] F₀) (ι_cod : F →L[ℝ] F₀) {ν₁₀ ν₂₀ : F₀} (μ₁₀ : F₀)
    (Linv : Y_tgt →L[ℝ] quantXInfty ι_dom ν₁₀ ν₂₀) (projY : F →L[ℝ] Y_tgt)
    (A : ℝ → (E →L[ℝ] F)) (B : E → ℝ → (E →L[ℝ] E →L[ℝ] F))
    {ω₀ denom b₀ M_ν K_A K_ALip K_B C_coerc C_proj N_cod δ_tr : ℝ}
    (hb₀ : 0 < b₀) (hMν : 0 ≤ M_ν) (hKA : 0 ≤ K_A) (hKALip : 0 ≤ K_ALip) (hKB : 0 ≤ K_B)
    (hC_coerc : 0 ≤ C_coerc) (hC_proj : 0 ≤ C_proj) (hN_cod : 0 ≤ N_cod) (hδ_tr : 0 < δ_tr)
    {ν : E} (hν : ‖ν‖ ≤ M_ν) (hA0 : ‖A ω₀‖ ≤ K_A)
    (hALip : ∀ ω₁ ω₂ : ℝ, |ω₁ - ω₀| < b₀ → |ω₂ - ω₀| < b₀ → ‖A ω₁ - A ω₂‖ ≤ K_ALip * |ω₁ - ω₂|)
    (hB : ∀ (φ : E) (ω : ℝ), ‖φ‖ + |ω - ω₀| < b₀ → ‖B φ ω‖ ≤ K_B)
    (hLinv : ∀ η, ‖Linv η‖ ≤ C_coerc * ‖η‖) (hprojY : ∀ η, ‖projY η‖ ≤ C_proj * ‖η‖)
    (hι_cod : ‖ι_cod‖ ≤ N_cod) (hdenom : δ_tr ≤ |denom|) (hμ₁ : ‖μ₁₀‖ ≤ 1)
    {ψ : quantXInfty ι_dom ν₁₀ ν₂₀} {ξ a : ℝ} (hψ : ‖ψ‖ ≤ b₀ / 4) (hξ : |ξ| ≤ b₀ / 4)
    (ha : |a| ≤ b₀ / (4 * (M_ν + b₀ + 1)))
    (hPsi_ball : ‖quantMapPsiGen ι_dom ι_cod μ₁₀ Linv projY A B ω₀ denom ν ψ ξ a‖ ≤ b₀ / 4) :
    let C_R := K_A / 2 + K_ALip * (M_ν + b₀ / 4) + K_B * (M_ν + b₀ / 4) ^ 2
    let K_Psi := C_coerc * C_proj * (1 + (N_cod / δ_tr) * (K_A * M_ν))
    |quantMapXiGen ι_dom ι_cod μ₁₀ Linv projY A B ω₀ denom ν ψ ξ a| ≤
      (N_cod / δ_tr) * C_R * (1 + (b₀ / 4) * K_Psi * C_R) * (‖ψ‖ ^ 2 + |ξ| ^ 2 + |a|) := by
  intro C_R K_Psi
  set Ψ := quantMapPsiGen ι_dom ι_cod μ₁₀ Linv projY A B ω₀ denom ν ψ ξ a
  set S := ‖ψ‖ ^ 2 + |ξ| ^ 2 + |a|
  have hP := abs_quantLinearProjP_le ι_cod hι_cod hδ_tr hdenom hμ₁
    (quantRemainderR A B ω₀ ν Ψ.1 ξ a)
  have hR := norm_quantRemainderR_le A B hb₀ hMν hKA hKALip hKB hν hA0 hALip hB hPsi_ball hξ ha
  have hPsi := norm_quantMapPsiGen_le ι_dom ι_cod μ₁₀ Linv projY A B hb₀ hMν hKA hKALip hKB
    hC_coerc hC_proj hN_cod hδ_tr hν hA0 hALip hB hLinv hprojY hι_cod hdenom hμ₁ hψ hξ ha
  change ‖Ψ.1‖ ≤ b₀ / 4 at hPsi_ball
  change ‖Ψ.1‖ ≤ K_Psi * C_R * S at hPsi
  change ‖quantRemainderR A B ω₀ ν Ψ.1 ξ a‖ ≤ C_R * (‖Ψ.1‖ ^ 2 + |ξ| ^ 2 + |a|) at hR
  have hsq : ‖Ψ.1‖ ^ 2 ≤ (b₀ / 4) * (K_Psi * C_R * S) := by
    rw [sq]; exact mul_le_mul hPsi_ball hPsi (norm_nonneg _) (by positivity)
  have hsum : ‖Ψ.1‖ ^ 2 + |ξ| ^ 2 + |a| ≤ (1 + (b₀ / 4) * K_Psi * C_R) * S := by
    have h1 : |ξ| ^ 2 + |a| ≤ S := by
      calc |ξ| ^ 2 + |a| = 0 + |ξ| ^ 2 + |a| := by ring
        _ ≤ ‖ψ‖ ^ 2 + |ξ| ^ 2 + |a| := add_le_add (add_le_add (sq_nonneg _) le_rfl) le_rfl
        _ = S := rfl
    calc ‖Ψ.1‖ ^ 2 + |ξ| ^ 2 + |a|
        = ‖Ψ.1‖ ^ 2 + (|ξ| ^ 2 + |a|) := by ring
      _ ≤ (b₀ / 4) * (K_Psi * C_R * S) + S := add_le_add hsq h1
      _ = (1 + (b₀ / 4) * K_Psi * C_R) * S := by ring
  have hCR_nn : 0 ≤ C_R := by dsimp [C_R]; positivity
  have hN_nn : 0 ≤ N_cod / δ_tr := by positivity
  change |quantMapXiGen ι_dom ι_cod μ₁₀ Linv projY A B ω₀ denom ν ψ ξ a| ≤
    (N_cod / δ_tr) * C_R * (1 + (b₀ / 4) * K_Psi * C_R) * S
  exact hP.trans ((mul_le_mul_of_nonneg_left (hR.trans (mul_le_mul_of_nonneg_left hsum hCR_nn))
    hN_nn).trans_eq (by simp only [mul_assoc]))

private theorem abs_quantMapXiGen_sub_le {E F F₀ Y_tgt : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F₀]
    [InnerProductSpace ℝ F₀] [NormedAddCommGroup Y_tgt] [NormedSpace ℝ Y_tgt]
    (ι_dom : E →L[ℝ] F₀) (ι_cod : F →L[ℝ] F₀) {ν₁₀ ν₂₀ : F₀} (μ₁₀ : F₀)
    (Linv : Y_tgt →L[ℝ] quantXInfty ι_dom ν₁₀ ν₂₀) (projY : F →L[ℝ] Y_tgt)
    (A : ℝ → (E →L[ℝ] F)) (B : E → ℝ → (E →L[ℝ] E →L[ℝ] F))
    {ω₀ denom b₀ M_ν K_A K_ALip K_B K_BLip C_coerc C_proj N_cod δ_tr : ℝ}
    (hb₀ : 0 < b₀) (hMν : 0 ≤ M_ν) (hKA : 0 ≤ K_A) (hKALip : 0 ≤ K_ALip) (hKB : 0 ≤ K_B)
    (hKBLip : 0 ≤ K_BLip) (hC_coerc : 0 ≤ C_coerc) (hC_proj : 0 ≤ C_proj) (hN_cod : 0 ≤ N_cod)
    (hδ_tr : 0 < δ_tr) {ν : E} (hν : ‖ν‖ ≤ M_ν) (hA0 : ‖A ω₀‖ ≤ K_A)
    (hALip : ∀ ω₁ ω₂ : ℝ, |ω₁ - ω₀| < b₀ → |ω₂ - ω₀| < b₀ → ‖A ω₁ - A ω₂‖ ≤ K_ALip * |ω₁ - ω₂|)
    (hB : ∀ (φ : E) (ω : ℝ), ‖φ‖ + |ω - ω₀| < b₀ → ‖B φ ω‖ ≤ K_B)
    (hBLip : ∀ (φ₁ φ₂ : E) (ω₁ ω₂ : ℝ), ‖φ₁‖ + |ω₁ - ω₀| < b₀ → ‖φ₂‖ + |ω₂ - ω₀| < b₀ →
      ‖B φ₁ ω₁ - B φ₂ ω₂‖ ≤ K_BLip * (‖φ₁ - φ₂‖ + |ω₁ - ω₂|))
    (hLinv : ∀ η, ‖Linv η‖ ≤ C_coerc * ‖η‖) (hprojY : ∀ η, ‖projY η‖ ≤ C_proj * ‖η‖)
    (hι_cod : ‖ι_cod‖ ≤ N_cod) (hdenom : δ_tr ≤ |denom|) (hμ₁ : ‖μ₁₀‖ ≤ 1)
    {ψ ψ' : quantXInfty ι_dom ν₁₀ ν₂₀} {ξ ξ' a : ℝ} (hψ : ‖ψ‖ ≤ b₀ / 4) (hψ' : ‖ψ'‖ ≤ b₀ / 4)
    (hξ : |ξ| ≤ b₀ / 4) (hξ' : |ξ'| ≤ b₀ / 4) (ha : |a| ≤ b₀ / (4 * (M_ν + b₀ + 1)))
    (hPsi : ‖quantMapPsiGen ι_dom ι_cod μ₁₀ Linv projY A B ω₀ denom ν ψ ξ a‖ ≤ b₀ / 4)
    (hPsi' : ‖quantMapPsiGen ι_dom ι_cod μ₁₀ Linv projY A B ω₀ denom ν ψ' ξ' a‖ ≤ b₀ / 4) :
    let K_Psi := C_coerc * C_proj * (1 + (N_cod / δ_tr) * (K_A * M_ν))
    let C_map := K_A / 2 + K_ALip * (M_ν + b₀ / 4) + K_B * (M_ν + b₀ / 4) ^ 2
    let C_sub := K_A + K_ALip * (M_ν + b₀ / 2) +
      K_BLip * (M_ν + b₀ / 4) ^ 2 * (b₀ / (4 * (M_ν + b₀ + 1)) + 1) + 2 * K_B * (M_ν + b₀ / 4)
    |quantMapXiGen ι_dom ι_cod μ₁₀ Linv projY A B ω₀ denom ν ψ ξ a -
        quantMapXiGen ι_dom ι_cod μ₁₀ Linv projY A B ω₀ denom ν ψ' ξ' a| ≤
      (N_cod / δ_tr) * C_sub * (1 + K_Psi * C_map * (b₀ / 4 + 2)) *
        (1 + K_Psi * C_sub * (b₀ + b₀ / (4 * (M_ν + b₀ + 1)))) *
        (‖ψ‖ + ‖ψ'‖ + |ξ| + |ξ'| + |a|) * (‖ψ - ψ'‖ + |ξ - ξ'|) := by
  intro K_Psi C_map C_sub
  rw [quantMapXiGen_sub_eq]
  set Ψ := quantMapPsiGen ι_dom ι_cod μ₁₀ Linv projY A B ω₀ denom ν ψ ξ a
  set Ψ' := quantMapPsiGen ι_dom ι_cod μ₁₀ Linv projY A B ω₀ denom ν ψ' ξ' a
  set S := ‖ψ‖ + ‖ψ'‖ + |ξ| + |ξ'| + |a|
  set D := ‖ψ - ψ'‖ + |ξ - ξ'|
  set F1 := 1 + K_Psi * C_map * (b₀ / 4 + 2)
  set F2 := 1 + K_Psi * C_sub * (b₀ + b₀ / (4 * (M_ν + b₀ + 1)))
  have hP := abs_quantLinearProjP_le ι_cod hι_cod hδ_tr hdenom hμ₁
    (quantRemainderR A B ω₀ ν Ψ.1 ξ a - quantRemainderR A B ω₀ ν Ψ'.1 ξ' a)
  have hR := norm_quantRemainderR_sub_le A B hb₀ hMν hKA hKALip hKB hKBLip hν hA0 hALip hB hBLip
    (ψ := Ψ.1) (ψ' := Ψ'.1) hPsi hPsi' hξ hξ' ha
  have hPsi_m := norm_quantMapPsiGen_le ι_dom ι_cod μ₁₀ Linv projY A B hb₀ hMν hKA hKALip hKB
    hC_coerc hC_proj hN_cod hδ_tr hν hA0 hALip hB hLinv hprojY hι_cod hdenom hμ₁ hψ hξ ha
  have hPsi'_m := norm_quantMapPsiGen_le ι_dom ι_cod μ₁₀ Linv projY A B hb₀ hMν hKA hKALip hKB
    hC_coerc hC_proj hN_cod hδ_tr hν hA0 hALip hB hLinv hprojY hι_cod hdenom hμ₁ hψ' hξ' ha
  have hPsi_s := norm_quantMapPsiGen_sub_le ι_dom ι_cod μ₁₀ Linv projY A B hb₀ hMν hKA hKALip hKB
    hKBLip hC_coerc hC_proj hN_cod hδ_tr hν hA0 hALip hB hBLip hLinv hprojY hι_cod hdenom hμ₁
    hψ hψ' hξ hξ' ha
  change ‖Ψ.1‖ ≤ K_Psi * C_map * (‖ψ‖ ^ 2 + |ξ| ^ 2 + |a|) at hPsi_m
  change ‖Ψ'.1‖ ≤ K_Psi * C_map * (‖ψ'‖ ^ 2 + |ξ'| ^ 2 + |a|) at hPsi'_m
  change ‖Ψ - Ψ'‖ ≤ K_Psi * C_sub * S * D at hPsi_s
  change ‖quantRemainderR A B ω₀ ν Ψ.1 ξ a - quantRemainderR A B ω₀ ν Ψ'.1 ξ' a‖ ≤
    C_sub * (‖Ψ.1‖ + ‖Ψ'.1‖ + |ξ| + |ξ'| + |a|) * (‖Ψ.1 - Ψ'.1‖ + |ξ - ξ'|) at hR
  have hfac1 : ‖Ψ.1‖ + ‖Ψ'.1‖ + |ξ| + |ξ'| + |a| ≤ F1 * S := by
    have hK_nn : 0 ≤ K_Psi * C_map := by dsimp [K_Psi, C_map]; positivity
    have hsum_quad : (‖ψ‖ ^ 2 + |ξ| ^ 2 + |a|) + (‖ψ'‖ ^ 2 + |ξ'| ^ 2 + |a|) ≤
        (b₀ / 4 + 2) * S := by
      have hw1 : ‖ψ‖ ^ 2 ≤ (b₀ / 4 + 2) * ‖ψ‖ := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hψ.trans (by linarith)) (norm_nonneg _)
      have hw2 : ‖ψ'‖ ^ 2 ≤ (b₀ / 4 + 2) * ‖ψ'‖ := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hψ'.trans (by linarith)) (norm_nonneg _)
      have hz1 : |ξ| ^ 2 ≤ (b₀ / 4 + 2) * |ξ| := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hξ.trans (by linarith)) (abs_nonneg _)
      have hz2 : |ξ'| ^ 2 ≤ (b₀ / 4 + 2) * |ξ'| := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hξ'.trans (by linarith)) (abs_nonneg _)
      have ha2 : 2 * |a| ≤ (b₀ / 4 + 2) * |a| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      calc (‖ψ‖ ^ 2 + |ξ| ^ 2 + |a|) + (‖ψ'‖ ^ 2 + |ξ'| ^ 2 + |a|)
          = ‖ψ‖ ^ 2 + ‖ψ'‖ ^ 2 + |ξ| ^ 2 + |ξ'| ^ 2 + 2 * |a| := by ring
        _ ≤ (b₀ / 4 + 2) * ‖ψ‖ + (b₀ / 4 + 2) * ‖ψ'‖ + (b₀ / 4 + 2) * |ξ| +
              (b₀ / 4 + 2) * |ξ'| + (b₀ / 4 + 2) * |a| :=
            add_le_add (add_le_add (add_le_add (add_le_add hw1 hw2) hz1) hz2) ha2
        _ = (b₀ / 4 + 2) * S := by dsimp [S]; ring
    have hPsi_sum : ‖Ψ.1‖ + ‖Ψ'.1‖ ≤ K_Psi * C_map * (b₀ / 4 + 2) * S :=
      (add_le_add hPsi_m hPsi'_m).trans ((by
        calc K_Psi * C_map * (‖ψ‖ ^ 2 + |ξ| ^ 2 + |a|) +
              K_Psi * C_map * (‖ψ'‖ ^ 2 + |ξ'| ^ 2 + |a|)
            = K_Psi * C_map * ((‖ψ‖ ^ 2 + |ξ| ^ 2 + |a|) +
                (‖ψ'‖ ^ 2 + |ξ'| ^ 2 + |a|)) := by ring
          _ ≤ K_Psi * C_map * ((b₀ / 4 + 2) * S) := mul_le_mul_of_nonneg_left hsum_quad hK_nn
          _ = K_Psi * C_map * (b₀ / 4 + 2) * S := by ring))
    have h3 : |ξ| + |ξ'| + |a| ≤ S := by
      calc |ξ| + |ξ'| + |a| = 0 + 0 + |ξ| + |ξ'| + |a| := by ring
        _ ≤ ‖ψ‖ + ‖ψ'‖ + |ξ| + |ξ'| + |a| :=
            add_le_add (add_le_add (add_le_add (add_le_add (norm_nonneg ψ) (norm_nonneg ψ'))
              le_rfl) le_rfl) le_rfl
        _ = S := rfl
    calc ‖Ψ.1‖ + ‖Ψ'.1‖ + |ξ| + |ξ'| + |a|
        = (‖Ψ.1‖ + ‖Ψ'.1‖) + (|ξ| + |ξ'| + |a|) := by ring
      _ ≤ K_Psi * C_map * (b₀ / 4 + 2) * S + S := add_le_add hPsi_sum h3
      _ = F1 * S := by dsimp [F1]; ring
  have hfac2 : ‖Ψ.1 - Ψ'.1‖ + |ξ - ξ'| ≤ F2 * D := by
    have hs : S ≤ b₀ + b₀ / (4 * (M_ν + b₀ + 1)) := by
      calc S = ‖ψ‖ + ‖ψ'‖ + |ξ| + |ξ'| + |a| := rfl
        _ ≤ b₀ / 4 + b₀ / 4 + b₀ / 4 + b₀ / 4 + b₀ / (4 * (M_ν + b₀ + 1)) :=
            add_le_add (add_le_add (add_le_add (add_le_add hψ hψ') hξ) hξ') ha
        _ = b₀ + b₀ / (4 * (M_ν + b₀ + 1)) := by ring
    have hK_nn : 0 ≤ K_Psi * C_sub := by dsimp [K_Psi, C_sub]; positivity
    have h1 : ‖Ψ - Ψ'‖ ≤ K_Psi * C_sub * (b₀ + b₀ / (4 * (M_ν + b₀ + 1))) * D :=
      hPsi_s.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hK_nn)
        (add_nonneg (norm_nonneg _) (abs_nonneg _)))
    change ‖Ψ - Ψ'‖ + |ξ - ξ'| ≤ F2 * D
    have h2 : |ξ - ξ'| ≤ D := le_add_of_nonneg_left (norm_nonneg _)
    calc ‖Ψ - Ψ'‖ + |ξ - ξ'|
        ≤ K_Psi * C_sub * (b₀ + b₀ / (4 * (M_ν + b₀ + 1))) * D + D := add_le_add h1 h2
      _ = F2 * D := by dsimp [F2]; ring
  have hC_sub_nn : 0 ≤ C_sub := by dsimp [C_sub]; positivity
  have hR' : ‖quantRemainderR A B ω₀ ν Ψ.1 ξ a - quantRemainderR A B ω₀ ν Ψ'.1 ξ' a‖ ≤
      C_sub * F1 * F2 * S * D := by
    have hmul : C_sub * (‖Ψ.1‖ + ‖Ψ'.1‖ + |ξ| + |ξ'| + |a|) * (‖Ψ.1 - Ψ'.1‖ + |ξ - ξ'|) ≤
        (C_sub * (F1 * S)) * (F2 * D) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hfac1 hC_sub_nn) hfac2
        (add_nonneg (norm_nonneg _) (abs_nonneg _)) (by positivity)
    exact hR.trans (hmul.trans_eq (by ac_rfl))
  change |quantLinearProjP ι_cod denom μ₁₀
      (quantRemainderR A B ω₀ ν Ψ.1 ξ a - quantRemainderR A B ω₀ ν Ψ'.1 ξ' a)| ≤
    (N_cod / δ_tr) * C_sub * F1 * F2 * S * D
  exact hP.trans
    ((mul_le_mul_of_nonneg_left hR' (by positivity)).trans_eq (by simp only [mul_assoc]))

private theorem abs_quantMapXiGen_sub_param_le {E F F₀ Y_tgt : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F₀]
    [InnerProductSpace ℝ F₀] [NormedAddCommGroup Y_tgt] [NormedSpace ℝ Y_tgt]
    (ι_dom : E →L[ℝ] F₀) (ι_cod : F →L[ℝ] F₀) {ν₁₀ ν₂₀ : F₀} (μ₁₀ : F₀)
    (Linv : Y_tgt →L[ℝ] quantXInfty ι_dom ν₁₀ ν₂₀) (projY : F →L[ℝ] Y_tgt)
    (A : ℝ → (E →L[ℝ] F)) (B : E → ℝ → (E →L[ℝ] E →L[ℝ] F))
    {ω₀ denom b₀ M_ν K_A K_ALip K_B K_BLip C_coerc C_proj N_cod δ_tr : ℝ}
    (hb₀ : 0 < b₀) (hMν : 0 ≤ M_ν) (hKA : 0 ≤ K_A) (hKALip : 0 ≤ K_ALip) (hKB : 0 ≤ K_B)
    (hKBLip : 0 ≤ K_BLip) (hC_coerc : 0 ≤ C_coerc) (hC_proj : 0 ≤ C_proj) (hN_cod : 0 ≤ N_cod)
    (hδ_tr : 0 < δ_tr) {ν : E} (hν : ‖ν‖ ≤ M_ν) (hA0 : ‖A ω₀‖ ≤ K_A)
    (hALip : ∀ ω₁ ω₂ : ℝ, |ω₁ - ω₀| < b₀ → |ω₂ - ω₀| < b₀ → ‖A ω₁ - A ω₂‖ ≤ K_ALip * |ω₁ - ω₂|)
    (hB : ∀ (φ : E) (ω : ℝ), ‖φ‖ + |ω - ω₀| < b₀ → ‖B φ ω‖ ≤ K_B)
    (hBLip : ∀ (φ₁ φ₂ : E) (ω₁ ω₂ : ℝ), ‖φ₁‖ + |ω₁ - ω₀| < b₀ → ‖φ₂‖ + |ω₂ - ω₀| < b₀ →
      ‖B φ₁ ω₁ - B φ₂ ω₂‖ ≤ K_BLip * (‖φ₁ - φ₂‖ + |ω₁ - ω₂|))
    (hLinv : ∀ η, ‖Linv η‖ ≤ C_coerc * ‖η‖) (hprojY : ∀ η, ‖projY η‖ ≤ C_proj * ‖η‖)
    (hι_cod : ‖ι_cod‖ ≤ N_cod) (hdenom : δ_tr ≤ |denom|) (hμ₁ : ‖μ₁₀‖ ≤ 1)
    {ψ : quantXInfty ι_dom ν₁₀ ν₂₀} {ξ a a' : ℝ} (hψ : ‖ψ‖ ≤ b₀ / 4) (hξ : |ξ| ≤ b₀ / 4)
    (ha : |a| ≤ b₀ / (4 * (M_ν + b₀ + 1))) (ha' : |a'| ≤ b₀ / (4 * (M_ν + b₀ + 1)))
    (hPsi : ‖quantMapPsiGen ι_dom ι_cod μ₁₀ Linv projY A B ω₀ denom ν ψ ξ a‖ ≤ b₀ / 4)
    (hPsi' : ‖quantMapPsiGen ι_dom ι_cod μ₁₀ Linv projY A B ω₀ denom ν ψ ξ a'‖ ≤ b₀ / 4) :
    let K_Psi := C_coerc * C_proj * (1 + (N_cod / δ_tr) * (K_A * M_ν))
    let C_sub := K_A + K_ALip * (M_ν + b₀ / 2) +
      K_BLip * (M_ν + b₀ / 4) ^ 2 * (b₀ / (4 * (M_ν + b₀ + 1)) + 1) + 2 * K_B * (M_ν + b₀ / 4)
    let L_R := K_B * (M_ν + b₀ / 4) ^ 2 +
      (b₀ / (4 * (M_ν + b₀ + 1))) * K_BLip * (M_ν + b₀ / 4) ^ 3
    |quantMapXiGen ι_dom ι_cod μ₁₀ Linv projY A B ω₀ denom ν ψ ξ a -
        quantMapXiGen ι_dom ι_cod μ₁₀ Linv projY A B ω₀ denom ν ψ ξ a'| ≤
      (N_cod / δ_tr) *
        (C_sub * (b₀ + b₀ / (4 * (M_ν + b₀ + 1))) * (K_Psi * L_R) + L_R) * |a - a'| := by
  intro K_Psi C_sub L_R
  rw [quantMapXiGen_sub_eq]
  set Ψ := quantMapPsiGen ι_dom ι_cod μ₁₀ Linv projY A B ω₀ denom ν ψ ξ a
  set Ψ' := quantMapPsiGen ι_dom ι_cod μ₁₀ Linv projY A B ω₀ denom ν ψ ξ a'
  set r := quantRemainderR A B ω₀ ν Ψ.1 ξ a
  set r' := quantRemainderR A B ω₀ ν Ψ'.1 ξ a'
  have hP := abs_quantLinearProjP_le ι_cod hι_cod hδ_tr hdenom hμ₁ (r - r')
  have h1 := norm_quantRemainderR_sub_le A B hb₀ hMν hKA hKALip hKB hKBLip hν hA0 hALip hB hBLip
    (ψ := Ψ.1) (ψ' := Ψ'.1) hPsi hPsi' hξ hξ ha
  have h2 := norm_quantRemainderR_sub_param_le A B hb₀ hMν hKB hKBLip hν hB hBLip
    (ψ := Ψ'.1) hPsi' hξ ha ha'
  have hPsi_p := norm_quantMapPsiGen_sub_param_le ι_dom ι_cod μ₁₀ Linv projY A B hb₀ hMν hKA hKB
    hKBLip hC_coerc hC_proj hN_cod hδ_tr hν hA0 hB hBLip hLinv hprojY hι_cod hdenom hμ₁ hψ hξ ha
    ha'
  change ‖Ψ - Ψ'‖ ≤ K_Psi * L_R * |a - a'| at hPsi_p
  change ‖quantRemainderR A B ω₀ ν Ψ.1 ξ a - quantRemainderR A B ω₀ ν Ψ'.1 ξ a‖ ≤
    C_sub * (‖Ψ.1‖ + ‖Ψ'.1‖ + |ξ| + |ξ| + |a|) * (‖Ψ.1 - Ψ'.1‖ + |ξ - ξ|) at h1
  change ‖quantRemainderR A B ω₀ ν Ψ'.1 ξ a - r'‖ ≤ L_R * |a - a'| at h2
  have hsum_le : ‖Ψ.1‖ + ‖Ψ'.1‖ + |ξ| + |ξ| + |a| ≤ b₀ + b₀ / (4 * (M_ν + b₀ + 1)) := by
    have h1a : ‖Ψ.1‖ ≤ b₀ / 4 := hPsi
    have h2a : ‖Ψ'.1‖ ≤ b₀ / 4 := hPsi'
    linarith
  have h1' : ‖r - quantRemainderR A B ω₀ ν Ψ'.1 ξ a‖ ≤
      C_sub * (b₀ + b₀ / (4 * (M_ν + b₀ + 1))) * (K_Psi * L_R) * |a - a'| := by
    rw [sub_self, abs_zero, add_zero] at h1
    have hC_nn : 0 ≤ C_sub := by dsimp [C_sub]; positivity
    exact h1.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hsum_le hC_nn) hPsi_p
      (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have htot : ‖r - r'‖ ≤ (C_sub * (b₀ + b₀ / (4 * (M_ν + b₀ + 1))) * (K_Psi * L_R) + L_R) *
      |a - a'| := by
    rw [show r - r' = (r - quantRemainderR A B ω₀ ν Ψ'.1 ξ a) +
      (quantRemainderR A B ω₀ ν Ψ'.1 ξ a - r') by abel]
    exact (norm_add_le _ _).trans ((add_le_add h1' h2).trans_eq (by ring))
  exact hP.trans ((mul_le_mul_of_nonneg_left htot (by positivity)).trans_eq (by ring))

private lemma quantMapPsi_eq_gen {E F F₀ : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀]
    (ι_dom : E →L[ℝ] F₀) (ι_cod : F →L[ℝ] F₀) {ν₁₀ ν₂₀ μ₁₀ μ₂₀ : F₀}
    (Linv : quantYInfty μ₁₀ μ₂₀ →L[ℝ] quantXInfty ι_dom ν₁₀ ν₂₀)
    (projY : F →L[ℝ] quantYInfty μ₁₀ μ₂₀) (A : ℝ → (E →L[ℝ] F))
    (B : E → ℝ → (E →L[ℝ] E →L[ℝ] F)) (ω₀ denom : ℝ) (ν : E)
    (ψ : quantXInfty ι_dom ν₁₀ ν₂₀) (ξ a : ℝ) :
    quantMapPsi ι_dom ι_cod Linv projY A B ω₀ denom ν ψ ξ a =
      quantMapPsiGen ι_dom ι_cod μ₁₀ Linv projY A B ω₀ denom ν ψ ξ a := by
  rw [quantMapPsi_def]; rfl

private lemma quantMapXi_eq_gen {E F F₀ : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀]
    (ι_dom : E →L[ℝ] F₀) (ι_cod : F →L[ℝ] F₀) {ν₁₀ ν₂₀ μ₁₀ μ₂₀ : F₀}
    (Linv : quantYInfty μ₁₀ μ₂₀ →L[ℝ] quantXInfty ι_dom ν₁₀ ν₂₀)
    (projY : F →L[ℝ] quantYInfty μ₁₀ μ₂₀) (A : ℝ → (E →L[ℝ] F))
    (B : E → ℝ → (E →L[ℝ] E →L[ℝ] F)) (ω₀ denom : ℝ) (ν : E)
    (ψ : quantXInfty ι_dom ν₁₀ ν₂₀) (ξ a : ℝ) :
    quantMapXi ι_dom ι_cod Linv projY A B ω₀ denom ν ψ ξ a =
      quantMapXiGen ι_dom ι_cod μ₁₀ Linv projY A B ω₀ denom ν ψ ξ a := by
  rw [quantMapXi_def, quantMapPsi_eq_gen]; rfl

/-- Uniform mapping bound for `quantMapPsi`. -/
theorem norm_quantMapPsi_le {E F F₀ : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀]
    (ι_dom : E →L[ℝ] F₀) (ι_cod : F →L[ℝ] F₀) {ν₁₀ ν₂₀ μ₁₀ μ₂₀ : F₀}
    (Linv : quantYInfty μ₁₀ μ₂₀ →L[ℝ] quantXInfty ι_dom ν₁₀ ν₂₀)
    (projY : F →L[ℝ] quantYInfty μ₁₀ μ₂₀) (A : ℝ → (E →L[ℝ] F))
    (B : E → ℝ → (E →L[ℝ] E →L[ℝ] F)) {ω₀ denom b₀ M_ν K_A K_ALip K_B C_coerc C_proj N_cod δ_tr : ℝ}
    (hb₀ : 0 < b₀) (hMν : 0 ≤ M_ν) (hKA : 0 ≤ K_A) (hKALip : 0 ≤ K_ALip) (hKB : 0 ≤ K_B)
    (hC_coerc : 0 ≤ C_coerc) (hC_proj : 0 ≤ C_proj) (hN_cod : 0 ≤ N_cod) (hδ_tr : 0 < δ_tr)
    {ν : E} (hν : ‖ν‖ ≤ M_ν) (hA0 : ‖A ω₀‖ ≤ K_A)
    (hALip : ∀ ω₁ ω₂ : ℝ, |ω₁ - ω₀| < b₀ → |ω₂ - ω₀| < b₀ → ‖A ω₁ - A ω₂‖ ≤ K_ALip * |ω₁ - ω₂|)
    (hB : ∀ (φ : E) (ω : ℝ), ‖φ‖ + |ω - ω₀| < b₀ → ‖B φ ω‖ ≤ K_B)
    (hLinv : ∀ η, ‖Linv η‖ ≤ C_coerc * ‖η‖) (hprojY : ∀ η, ‖projY η‖ ≤ C_proj * ‖η‖)
    (hι_cod : ‖ι_cod‖ ≤ N_cod) (hdenom : δ_tr ≤ |denom|) (hμ₁ : ‖μ₁₀‖ ≤ 1)
    {ψ : quantXInfty ι_dom ν₁₀ ν₂₀} {ξ a : ℝ} (hψ : ‖ψ‖ ≤ b₀ / 4) (hξ : |ξ| ≤ b₀ / 4)
    (ha : |a| ≤ b₀ / (4 * (M_ν + b₀ + 1))) :
    ‖quantMapPsi ι_dom ι_cod Linv projY A B ω₀ denom ν ψ ξ a‖ ≤
      (C_coerc * C_proj * (1 + (N_cod / δ_tr) * (K_A * M_ν))) *
        (K_A / 2 + K_ALip * (M_ν + b₀ / 4) + K_B * (M_ν + b₀ / 4) ^ 2) *
        (‖ψ‖ ^ 2 + |ξ| ^ 2 + |a|) := by
  rw [quantMapPsi_eq_gen]
  exact norm_quantMapPsiGen_le ι_dom ι_cod μ₁₀ Linv projY A B hb₀ hMν hKA hKALip hKB hC_coerc
    hC_proj hN_cod hδ_tr hν hA0 hALip hB hLinv hprojY hι_cod hdenom hμ₁ hψ hξ ha

/-- Uniform state-Lipschitz bound for `quantMapPsi`. -/
theorem norm_quantMapPsi_sub_le {E F F₀ : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀]
    (ι_dom : E →L[ℝ] F₀) (ι_cod : F →L[ℝ] F₀) {ν₁₀ ν₂₀ μ₁₀ μ₂₀ : F₀}
    (Linv : quantYInfty μ₁₀ μ₂₀ →L[ℝ] quantXInfty ι_dom ν₁₀ ν₂₀)
    (projY : F →L[ℝ] quantYInfty μ₁₀ μ₂₀) (A : ℝ → (E →L[ℝ] F))
    (B : E → ℝ → (E →L[ℝ] E →L[ℝ] F))
    {ω₀ denom b₀ M_ν K_A K_ALip K_B K_BLip C_coerc C_proj N_cod δ_tr : ℝ}
    (hb₀ : 0 < b₀) (hMν : 0 ≤ M_ν) (hKA : 0 ≤ K_A) (hKALip : 0 ≤ K_ALip) (hKB : 0 ≤ K_B)
    (hKBLip : 0 ≤ K_BLip) (hC_coerc : 0 ≤ C_coerc) (hC_proj : 0 ≤ C_proj) (hN_cod : 0 ≤ N_cod)
    (hδ_tr : 0 < δ_tr) {ν : E} (hν : ‖ν‖ ≤ M_ν) (hA0 : ‖A ω₀‖ ≤ K_A)
    (hALip : ∀ ω₁ ω₂ : ℝ, |ω₁ - ω₀| < b₀ → |ω₂ - ω₀| < b₀ → ‖A ω₁ - A ω₂‖ ≤ K_ALip * |ω₁ - ω₂|)
    (hB : ∀ (φ : E) (ω : ℝ), ‖φ‖ + |ω - ω₀| < b₀ → ‖B φ ω‖ ≤ K_B)
    (hBLip : ∀ (φ₁ φ₂ : E) (ω₁ ω₂ : ℝ), ‖φ₁‖ + |ω₁ - ω₀| < b₀ → ‖φ₂‖ + |ω₂ - ω₀| < b₀ →
      ‖B φ₁ ω₁ - B φ₂ ω₂‖ ≤ K_BLip * (‖φ₁ - φ₂‖ + |ω₁ - ω₂|))
    (hLinv : ∀ η, ‖Linv η‖ ≤ C_coerc * ‖η‖) (hprojY : ∀ η, ‖projY η‖ ≤ C_proj * ‖η‖)
    (hι_cod : ‖ι_cod‖ ≤ N_cod) (hdenom : δ_tr ≤ |denom|) (hμ₁ : ‖μ₁₀‖ ≤ 1)
    {ψ ψ' : quantXInfty ι_dom ν₁₀ ν₂₀} {ξ ξ' a : ℝ} (hψ : ‖ψ‖ ≤ b₀ / 4) (hψ' : ‖ψ'‖ ≤ b₀ / 4)
    (hξ : |ξ| ≤ b₀ / 4) (hξ' : |ξ'| ≤ b₀ / 4) (ha : |a| ≤ b₀ / (4 * (M_ν + b₀ + 1))) :
    ‖quantMapPsi ι_dom ι_cod Linv projY A B ω₀ denom ν ψ ξ a -
        quantMapPsi ι_dom ι_cod Linv projY A B ω₀ denom ν ψ' ξ' a‖ ≤
      (C_coerc * C_proj * (1 + (N_cod / δ_tr) * (K_A * M_ν))) *
        (K_A + K_ALip * (M_ν + b₀ / 2) +
            K_BLip * (M_ν + b₀ / 4) ^ 2 * (b₀ / (4 * (M_ν + b₀ + 1)) + 1) +
            2 * K_B * (M_ν + b₀ / 4)) *
        (‖ψ‖ + ‖ψ'‖ + |ξ| + |ξ'| + |a|) * (‖ψ - ψ'‖ + |ξ - ξ'|) := by
  simp only [quantMapPsi_eq_gen]
  exact norm_quantMapPsiGen_sub_le ι_dom ι_cod μ₁₀ Linv projY A B hb₀ hMν hKA hKALip hKB hKBLip
    hC_coerc hC_proj hN_cod hδ_tr hν hA0 hALip hB hBLip hLinv hprojY hι_cod hdenom hμ₁ hψ hψ'
    hξ hξ' ha

/-- Uniform parameter-Lipschitz bound for `quantMapPsi` in `a`. -/
theorem norm_quantMapPsi_sub_param_le {E F F₀ : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀]
    (ι_dom : E →L[ℝ] F₀) (ι_cod : F →L[ℝ] F₀) {ν₁₀ ν₂₀ μ₁₀ μ₂₀ : F₀}
    (Linv : quantYInfty μ₁₀ μ₂₀ →L[ℝ] quantXInfty ι_dom ν₁₀ ν₂₀)
    (projY : F →L[ℝ] quantYInfty μ₁₀ μ₂₀) (A : ℝ → (E →L[ℝ] F))
    (B : E → ℝ → (E →L[ℝ] E →L[ℝ] F))
    {ω₀ denom b₀ M_ν K_A K_B K_BLip C_coerc C_proj N_cod δ_tr : ℝ}
    (hb₀ : 0 < b₀) (hMν : 0 ≤ M_ν) (hKA : 0 ≤ K_A) (hKB : 0 ≤ K_B) (hKBLip : 0 ≤ K_BLip)
    (hC_coerc : 0 ≤ C_coerc) (hC_proj : 0 ≤ C_proj) (hN_cod : 0 ≤ N_cod) (hδ_tr : 0 < δ_tr)
    {ν : E} (hν : ‖ν‖ ≤ M_ν) (hA0 : ‖A ω₀‖ ≤ K_A)
    (hB : ∀ (φ : E) (ω : ℝ), ‖φ‖ + |ω - ω₀| < b₀ → ‖B φ ω‖ ≤ K_B)
    (hBLip : ∀ (φ₁ φ₂ : E) (ω₁ ω₂ : ℝ), ‖φ₁‖ + |ω₁ - ω₀| < b₀ → ‖φ₂‖ + |ω₂ - ω₀| < b₀ →
      ‖B φ₁ ω₁ - B φ₂ ω₂‖ ≤ K_BLip * (‖φ₁ - φ₂‖ + |ω₁ - ω₂|))
    (hLinv : ∀ η, ‖Linv η‖ ≤ C_coerc * ‖η‖) (hprojY : ∀ η, ‖projY η‖ ≤ C_proj * ‖η‖)
    (hι_cod : ‖ι_cod‖ ≤ N_cod) (hdenom : δ_tr ≤ |denom|) (hμ₁ : ‖μ₁₀‖ ≤ 1)
    {ψ : quantXInfty ι_dom ν₁₀ ν₂₀} {ξ a a' : ℝ} (hψ : ‖ψ‖ ≤ b₀ / 4) (hξ : |ξ| ≤ b₀ / 4)
    (ha : |a| ≤ b₀ / (4 * (M_ν + b₀ + 1))) (ha' : |a'| ≤ b₀ / (4 * (M_ν + b₀ + 1))) :
    ‖quantMapPsi ι_dom ι_cod Linv projY A B ω₀ denom ν ψ ξ a -
        quantMapPsi ι_dom ι_cod Linv projY A B ω₀ denom ν ψ ξ a'‖ ≤
      (C_coerc * C_proj * (1 + (N_cod / δ_tr) * (K_A * M_ν))) *
        (K_B * (M_ν + b₀ / 4) ^ 2 +
          (b₀ / (4 * (M_ν + b₀ + 1))) * K_BLip * (M_ν + b₀ / 4) ^ 3) * |a - a'| := by
  simp only [quantMapPsi_eq_gen]
  exact norm_quantMapPsiGen_sub_param_le ι_dom ι_cod μ₁₀ Linv projY A B hb₀ hMν hKA hKB hKBLip
    hC_coerc hC_proj hN_cod hδ_tr hν hA0 hB hBLip hLinv hprojY hι_cod hdenom hμ₁ hψ hξ ha ha'

/-- Uniform quadratic-in-`(ψ, ξ)` and linear-in-`a` bound for `quantMapXi`. -/
theorem abs_quantMapXi_le {E F F₀ : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀]
    (ι_dom : E →L[ℝ] F₀) (ι_cod : F →L[ℝ] F₀) {ν₁₀ ν₂₀ μ₁₀ μ₂₀ : F₀}
    (Linv : quantYInfty μ₁₀ μ₂₀ →L[ℝ] quantXInfty ι_dom ν₁₀ ν₂₀)
    (projY : F →L[ℝ] quantYInfty μ₁₀ μ₂₀) (A : ℝ → (E →L[ℝ] F))
    (B : E → ℝ → (E →L[ℝ] E →L[ℝ] F))
    {ω₀ denom b₀ M_ν K_A K_ALip K_B C_coerc C_proj N_cod δ_tr : ℝ}
    (hb₀ : 0 < b₀) (hMν : 0 ≤ M_ν) (hKA : 0 ≤ K_A) (hKALip : 0 ≤ K_ALip) (hKB : 0 ≤ K_B)
    (hC_coerc : 0 ≤ C_coerc) (hC_proj : 0 ≤ C_proj) (hN_cod : 0 ≤ N_cod) (hδ_tr : 0 < δ_tr)
    {ν : E} (hν : ‖ν‖ ≤ M_ν) (hA0 : ‖A ω₀‖ ≤ K_A)
    (hALip : ∀ ω₁ ω₂ : ℝ, |ω₁ - ω₀| < b₀ → |ω₂ - ω₀| < b₀ → ‖A ω₁ - A ω₂‖ ≤ K_ALip * |ω₁ - ω₂|)
    (hB : ∀ (φ : E) (ω : ℝ), ‖φ‖ + |ω - ω₀| < b₀ → ‖B φ ω‖ ≤ K_B)
    (hLinv : ∀ η, ‖Linv η‖ ≤ C_coerc * ‖η‖) (hprojY : ∀ η, ‖projY η‖ ≤ C_proj * ‖η‖)
    (hι_cod : ‖ι_cod‖ ≤ N_cod) (hdenom : δ_tr ≤ |denom|) (hμ₁ : ‖μ₁₀‖ ≤ 1)
    {ψ : quantXInfty ι_dom ν₁₀ ν₂₀} {ξ a : ℝ} (hψ : ‖ψ‖ ≤ b₀ / 4) (hξ : |ξ| ≤ b₀ / 4)
    (ha : |a| ≤ b₀ / (4 * (M_ν + b₀ + 1)))
    (hPsi_ball : ‖quantMapPsi ι_dom ι_cod Linv projY A B ω₀ denom ν ψ ξ a‖ ≤ b₀ / 4) :
    let C_R := K_A / 2 + K_ALip * (M_ν + b₀ / 4) + K_B * (M_ν + b₀ / 4) ^ 2
    let K_Psi := C_coerc * C_proj * (1 + (N_cod / δ_tr) * (K_A * M_ν))
    |quantMapXi ι_dom ι_cod Linv projY A B ω₀ denom ν ψ ξ a| ≤
      (N_cod / δ_tr) * C_R * (1 + (b₀ / 4) * K_Psi * C_R) * (‖ψ‖ ^ 2 + |ξ| ^ 2 + |a|) := by
  rw [quantMapPsi_eq_gen] at hPsi_ball
  rw [quantMapXi_eq_gen]
  exact abs_quantMapXiGen_le ι_dom ι_cod μ₁₀ Linv projY A B hb₀ hMν hKA hKALip hKB hC_coerc
    hC_proj hN_cod hδ_tr hν hA0 hALip hB hLinv hprojY hι_cod hdenom hμ₁ hψ hξ ha hPsi_ball

/-- Uniform state-Lipschitz bound for `quantMapXi`. -/
theorem abs_quantMapXi_sub_le {E F F₀ : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀]
    (ι_dom : E →L[ℝ] F₀) (ι_cod : F →L[ℝ] F₀) {ν₁₀ ν₂₀ μ₁₀ μ₂₀ : F₀}
    (Linv : quantYInfty μ₁₀ μ₂₀ →L[ℝ] quantXInfty ι_dom ν₁₀ ν₂₀)
    (projY : F →L[ℝ] quantYInfty μ₁₀ μ₂₀) (A : ℝ → (E →L[ℝ] F))
    (B : E → ℝ → (E →L[ℝ] E →L[ℝ] F))
    {ω₀ denom b₀ M_ν K_A K_ALip K_B K_BLip C_coerc C_proj N_cod δ_tr : ℝ}
    (hb₀ : 0 < b₀) (hMν : 0 ≤ M_ν) (hKA : 0 ≤ K_A) (hKALip : 0 ≤ K_ALip) (hKB : 0 ≤ K_B)
    (hKBLip : 0 ≤ K_BLip) (hC_coerc : 0 ≤ C_coerc) (hC_proj : 0 ≤ C_proj) (hN_cod : 0 ≤ N_cod)
    (hδ_tr : 0 < δ_tr) {ν : E} (hν : ‖ν‖ ≤ M_ν) (hA0 : ‖A ω₀‖ ≤ K_A)
    (hALip : ∀ ω₁ ω₂ : ℝ, |ω₁ - ω₀| < b₀ → |ω₂ - ω₀| < b₀ → ‖A ω₁ - A ω₂‖ ≤ K_ALip * |ω₁ - ω₂|)
    (hB : ∀ (φ : E) (ω : ℝ), ‖φ‖ + |ω - ω₀| < b₀ → ‖B φ ω‖ ≤ K_B)
    (hBLip : ∀ (φ₁ φ₂ : E) (ω₁ ω₂ : ℝ), ‖φ₁‖ + |ω₁ - ω₀| < b₀ → ‖φ₂‖ + |ω₂ - ω₀| < b₀ →
      ‖B φ₁ ω₁ - B φ₂ ω₂‖ ≤ K_BLip * (‖φ₁ - φ₂‖ + |ω₁ - ω₂|))
    (hLinv : ∀ η, ‖Linv η‖ ≤ C_coerc * ‖η‖) (hprojY : ∀ η, ‖projY η‖ ≤ C_proj * ‖η‖)
    (hι_cod : ‖ι_cod‖ ≤ N_cod) (hdenom : δ_tr ≤ |denom|) (hμ₁ : ‖μ₁₀‖ ≤ 1)
    {ψ ψ' : quantXInfty ι_dom ν₁₀ ν₂₀} {ξ ξ' a : ℝ} (hψ : ‖ψ‖ ≤ b₀ / 4) (hψ' : ‖ψ'‖ ≤ b₀ / 4)
    (hξ : |ξ| ≤ b₀ / 4) (hξ' : |ξ'| ≤ b₀ / 4) (ha : |a| ≤ b₀ / (4 * (M_ν + b₀ + 1)))
    (hPsi : ‖quantMapPsi ι_dom ι_cod Linv projY A B ω₀ denom ν ψ ξ a‖ ≤ b₀ / 4)
    (hPsi' : ‖quantMapPsi ι_dom ι_cod Linv projY A B ω₀ denom ν ψ' ξ' a‖ ≤ b₀ / 4) :
    let K_Psi := C_coerc * C_proj * (1 + (N_cod / δ_tr) * (K_A * M_ν))
    let C_map := K_A / 2 + K_ALip * (M_ν + b₀ / 4) + K_B * (M_ν + b₀ / 4) ^ 2
    let C_sub := K_A + K_ALip * (M_ν + b₀ / 2) +
      K_BLip * (M_ν + b₀ / 4) ^ 2 * (b₀ / (4 * (M_ν + b₀ + 1)) + 1) + 2 * K_B * (M_ν + b₀ / 4)
    |quantMapXi ι_dom ι_cod Linv projY A B ω₀ denom ν ψ ξ a -
        quantMapXi ι_dom ι_cod Linv projY A B ω₀ denom ν ψ' ξ' a| ≤
      (N_cod / δ_tr) * C_sub * (1 + K_Psi * C_map * (b₀ / 4 + 2)) *
        (1 + K_Psi * C_sub * (b₀ + b₀ / (4 * (M_ν + b₀ + 1)))) *
        (‖ψ‖ + ‖ψ'‖ + |ξ| + |ξ'| + |a|) * (‖ψ - ψ'‖ + |ξ - ξ'|) := by
  rw [quantMapPsi_eq_gen] at hPsi hPsi'
  simp only [quantMapXi_eq_gen]
  exact abs_quantMapXiGen_sub_le ι_dom ι_cod μ₁₀ Linv projY A B hb₀ hMν hKA hKALip hKB hKBLip
    hC_coerc hC_proj hN_cod hδ_tr hν hA0 hALip hB hBLip hLinv hprojY hι_cod hdenom hμ₁ hψ hψ'
    hξ hξ' ha hPsi hPsi'

/-- Uniform parameter-Lipschitz bound for `quantMapXi` in `a`. -/
theorem abs_quantMapXi_sub_param_le {E F F₀ : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀]
    (ι_dom : E →L[ℝ] F₀) (ι_cod : F →L[ℝ] F₀) {ν₁₀ ν₂₀ μ₁₀ μ₂₀ : F₀}
    (Linv : quantYInfty μ₁₀ μ₂₀ →L[ℝ] quantXInfty ι_dom ν₁₀ ν₂₀)
    (projY : F →L[ℝ] quantYInfty μ₁₀ μ₂₀) (A : ℝ → (E →L[ℝ] F))
    (B : E → ℝ → (E →L[ℝ] E →L[ℝ] F))
    {ω₀ denom b₀ M_ν K_A K_ALip K_B K_BLip C_coerc C_proj N_cod δ_tr : ℝ}
    (hb₀ : 0 < b₀) (hMν : 0 ≤ M_ν) (hKA : 0 ≤ K_A) (hKALip : 0 ≤ K_ALip) (hKB : 0 ≤ K_B)
    (hKBLip : 0 ≤ K_BLip) (hC_coerc : 0 ≤ C_coerc) (hC_proj : 0 ≤ C_proj) (hN_cod : 0 ≤ N_cod)
    (hδ_tr : 0 < δ_tr) {ν : E} (hν : ‖ν‖ ≤ M_ν) (hA0 : ‖A ω₀‖ ≤ K_A)
    (hALip : ∀ ω₁ ω₂ : ℝ, |ω₁ - ω₀| < b₀ → |ω₂ - ω₀| < b₀ → ‖A ω₁ - A ω₂‖ ≤ K_ALip * |ω₁ - ω₂|)
    (hB : ∀ (φ : E) (ω : ℝ), ‖φ‖ + |ω - ω₀| < b₀ → ‖B φ ω‖ ≤ K_B)
    (hBLip : ∀ (φ₁ φ₂ : E) (ω₁ ω₂ : ℝ), ‖φ₁‖ + |ω₁ - ω₀| < b₀ → ‖φ₂‖ + |ω₂ - ω₀| < b₀ →
      ‖B φ₁ ω₁ - B φ₂ ω₂‖ ≤ K_BLip * (‖φ₁ - φ₂‖ + |ω₁ - ω₂|))
    (hLinv : ∀ η, ‖Linv η‖ ≤ C_coerc * ‖η‖) (hprojY : ∀ η, ‖projY η‖ ≤ C_proj * ‖η‖)
    (hι_cod : ‖ι_cod‖ ≤ N_cod) (hdenom : δ_tr ≤ |denom|) (hμ₁ : ‖μ₁₀‖ ≤ 1)
    {ψ : quantXInfty ι_dom ν₁₀ ν₂₀} {ξ a a' : ℝ} (hψ : ‖ψ‖ ≤ b₀ / 4) (hξ : |ξ| ≤ b₀ / 4)
    (ha : |a| ≤ b₀ / (4 * (M_ν + b₀ + 1))) (ha' : |a'| ≤ b₀ / (4 * (M_ν + b₀ + 1)))
    (hPsi : ‖quantMapPsi ι_dom ι_cod Linv projY A B ω₀ denom ν ψ ξ a‖ ≤ b₀ / 4)
    (hPsi' : ‖quantMapPsi ι_dom ι_cod Linv projY A B ω₀ denom ν ψ ξ a'‖ ≤ b₀ / 4) :
    let K_Psi := C_coerc * C_proj * (1 + (N_cod / δ_tr) * (K_A * M_ν))
    let C_sub := K_A + K_ALip * (M_ν + b₀ / 2) +
      K_BLip * (M_ν + b₀ / 4) ^ 2 * (b₀ / (4 * (M_ν + b₀ + 1)) + 1) + 2 * K_B * (M_ν + b₀ / 4)
    let L_R := K_B * (M_ν + b₀ / 4) ^ 2 +
      (b₀ / (4 * (M_ν + b₀ + 1))) * K_BLip * (M_ν + b₀ / 4) ^ 3
    |quantMapXi ι_dom ι_cod Linv projY A B ω₀ denom ν ψ ξ a -
        quantMapXi ι_dom ι_cod Linv projY A B ω₀ denom ν ψ ξ a'| ≤
      (N_cod / δ_tr) *
        (C_sub * (b₀ + b₀ / (4 * (M_ν + b₀ + 1))) * (K_Psi * L_R) + L_R) * |a - a'| := by
  rw [quantMapPsi_eq_gen] at hPsi hPsi'
  simp only [quantMapXi_eq_gen]
  exact abs_quantMapXiGen_sub_param_le ι_dom ι_cod μ₁₀ Linv projY A B hb₀ hMν hKA hKALip hKB
    hKBLip hC_coerc hC_proj hN_cod hδ_tr hν hA0 hALip hB hBLip hLinv hprojY hι_cod hdenom hμ₁ hψ
    hξ ha ha' hPsi hPsi'

end RemainderAndFixedPointBounds

end Papers.arxiv_2412_17733
