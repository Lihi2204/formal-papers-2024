module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roussel Desmond Nzoyem, David A. W. Barton,
   Tom Deakin, "Neural Context Flows for Meta-Learning of Dynamical Systems", arXiv:2405.02154
   (v1), https://arxiv.org/abs/2405.02154v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2405_02154.Defs
public import TauCeti.Analysis.Calculus.Morse.Linearization

import PaperLib.Optimization.NonlinearProgramming.MeritFunction
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.BasisSpan
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Normed.Lp.ProdLp

/-!
# Proximal Alternating Minimization Operator and Unstable Saddle Linearization

Single-step variational, contraction, regularity, and spectral theory of Proximal Alternating
Minimization (`PAM`) for bi-smooth `L : E₁ → E₂ → ℝ` with `L_lip < β` (`arXiv:2405.02154v1`):
- `IsBiSmooth`, `IsSecondOrderStationary`, `proxObjective_strong_convex`, `proxTheta`, `proxXi`,
  `pamStep`, `isExactPamSeq_iff_pamStep`, `pamStep_eq_self_iff_gradient_eq_zero`.
- `contractingWith_innerGdStep`, `tendsto_innerGd_proxTheta`, `tendsto_innerGd_proxXi`,
  `dist_isInnerGdPamSeq_prox_le`: inner gradient-descent contraction for `0 < η < 2 / (β + L_lip)`.
- `contDiff_pamStep`, `isUnit_fderiv_pamStep`,
  `exists_real_unstable_eigenvector_pamStep_of_not_secondOrder`: `C¹` invertibility and unstable
  real eigenvector (`lam > 1`) at strict saddles (proving Li–Zhu–Tang ICML 2019 from scratch).

## Source correspondence
- `the:convergence`, `alg:ncf_proximal`, `app:convproximal` (`main.tex`, lines 537–580, 611–613,
  1312–1326).

## Formalization Notes
- `alg:ncf_proximal` line 4 (`β ≥ L`, `η_θ, η_ξ > 0`) needs `L_lip < β` and `η < 2 / (β + L_lip)`.
-/

public section
namespace Papers.arxiv_2405_02154

open Filter Function InnerProductSpace Metric Set Topology
open scoped Gradient NNReal

section Definitions
variable {E₁ E₂ H : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Blockwise `L_lip`-smoothness (`L` bi-smoothness) of `L : E₁ → E₂ → ℝ` on real Hilbert spaces. -/
def IsBiSmooth (L : E₁ → E₂ → ℝ) (L_lip : ℝ) : Prop :=
  0 ≤ L_lip ∧
    (∀ ξ : E₂, Differentiable ℝ (fun u ↦ L u ξ) ∧
      ∀ u₁ u₂ : E₁, ‖∇ (fun u ↦ L u ξ) u₁ - ∇ (fun u ↦ L u ξ) u₂‖ ≤ L_lip * ‖u₁ - u₂‖) ∧
    (∀ θ : E₁, Differentiable ℝ (fun v ↦ L θ v) ∧
      ∀ v₁ v₂ : E₂, ‖∇ (fun v ↦ L θ v) v₁ - ∇ (fun v ↦ L θ v) v₂‖ ≤ L_lip * ‖v₁ - v₂‖)
theorem isBiSmooth_def (L : E₁ → E₂ → ℝ) (L_lip : ℝ) : IsBiSmooth L L_lip = (0 ≤ L_lip ∧
    (∀ ξ : E₂, Differentiable ℝ (fun u ↦ L u ξ) ∧
      ∀ u₁ u₂ : E₁, ‖∇ (fun u ↦ L u ξ) u₁ - ∇ (fun u ↦ L u ξ) u₂‖ ≤ L_lip * ‖u₁ - u₂‖) ∧
    (∀ θ : E₁, Differentiable ℝ (fun v ↦ L θ v) ∧
      ∀ v₁ v₂ : E₂, ‖∇ (fun v ↦ L θ v) v₁ - ∇ (fun v ↦ L θ v) v₂‖ ≤ L_lip * ‖v₁ - v₂‖)) := by rfl
@[simp, grind =] theorem isBiSmooth_iff {L : E₁ → E₂ → ℝ} {L_lip : ℝ} :
    IsBiSmooth L L_lip ↔ 0 ≤ L_lip ∧
      (∀ ξ : E₂, Differentiable ℝ (fun u ↦ L u ξ) ∧
        ∀ u₁ u₂ : E₁, ‖∇ (fun u ↦ L u ξ) u₁ - ∇ (fun u ↦ L u ξ) u₂‖ ≤ L_lip * ‖u₁ - u₂‖) ∧
      (∀ θ : E₁, Differentiable ℝ (fun v ↦ L θ v) ∧
        ∀ v₁ v₂ : E₂, ‖∇ (fun v ↦ L θ v) v₁ - ∇ (fun v ↦ L θ v) v₂‖ ≤ L_lip * ‖v₁ - v₂‖) := by rfl
private lemma IsBiSmooth.swap {L : E₁ → E₂ → ℝ} {L_lip : ℝ} (h : IsBiSmooth L L_lip) :
    IsBiSmooth (Function.swap L) L_lip := ⟨h.1, h.2.2, h.2.1⟩

/-- Second-order stationarity of `Φ : H → ℝ` at `z : H`: `∇ Φ z = 0` and positive semidefinite
Hessian `∀ w, 0 ≤ ⟪TauCeti.hessianOperator Φ z w, w⟫_ℝ`. -/
def IsSecondOrderStationary (Φ : H → ℝ) (z : H) : Prop :=
  ∇ Φ z = 0 ∧ ∀ w : H, 0 ≤ ⟪TauCeti.hessianOperator Φ z w, w⟫_ℝ
theorem isSecondOrderStationary_def (Φ : H → ℝ) (z : H) : IsSecondOrderStationary Φ z =
    (∇ Φ z = 0 ∧ ∀ w : H, 0 ≤ ⟪TauCeti.hessianOperator Φ z w, w⟫_ℝ) := by rfl
@[simp, grind =] theorem isSecondOrderStationary_iff {Φ : H → ℝ} {z : H} :
    IsSecondOrderStationary Φ z ↔
      ∇ Φ z = 0 ∧ ∀ w : H, 0 ≤ ⟪TauCeti.hessianOperator Φ z w, w⟫_ℝ := by rfl
end Definitions

section SingleBlockProx
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma hasGradientAt_prox_obj {φ : H → ℝ} (hφ : Differentiable ℝ φ) (β : ℝ) (x_prev u : H) :
    HasGradientAt (fun x ↦ φ x + (β / 2) * ‖x - x_prev‖ ^ 2) (∇ φ u + β • (u - x_prev)) u := by
  have hmul := (hasDerivAt_id ((‖u - x_prev‖ ^ 2 : ℝ))).const_mul (β / 2)
  have hcomp := HasDerivAt.comp_hasGradientAt (f := fun t : ℝ ↦ (β / 2) * t)
    (by simpa using hmul) (TauCeti.hasGradientAt_norm_sq_sub x_prev u)
  have hq : HasGradientAt (fun x : H ↦ (β / 2) * ‖x - x_prev‖ ^ 2) (β • (u - x_prev)) u := by
    simpa [Function.comp_def, smul_smul, div_mul_cancel₀ _ (two_ne_zero' ℝ)] using hcomp
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact HasFDerivAt.add (hasGradientAt_iff_hasFDerivAt.mp (hφ u).hasGradientAt)
    (hasGradientAt_iff_hasFDerivAt.mp hq)
private lemma gradient_prox_obj {φ : H → ℝ} (hφ : Differentiable ℝ φ) (β : ℝ) (x_prev u : H) :
    ∇ (fun x ↦ φ x + (β / 2) * ‖x - x_prev‖ ^ 2) u = ∇ φ u + β • (u - x_prev) :=
  (hasGradientAt_prox_obj hφ β x_prev u).gradient

/-- First-order strong-convexity inequality for `g(u) = φ u + (β / 2) * ‖u - x_prev‖ ^ 2`. -/
theorem proxObjective_strong_convex {φ : H → ℝ} {L_lip : ℝ} (β : ℝ) (hφ : Differentiable ℝ φ)
    (hlip : ∀ u₁ u₂ : H, ‖∇ φ u₁ - ∇ φ u₂‖ ≤ L_lip * ‖u₁ - u₂‖) (x_prev u w : H) :
    ((β - L_lip) / 2) * ‖u - w‖ ^ 2 ≤ (φ u + (β / 2) * ‖u - x_prev‖ ^ 2) -
      (φ w + (β / 2) * ‖w - x_prev‖ ^ 2) -
      ⟪∇ (fun x ↦ φ x + (β / 2) * ‖x - x_prev‖ ^ 2) w, u - w⟫_ℝ := by
  rw [gradient_prox_obj hφ β x_prev w, inner_add_left, real_inner_smul_left]
  have hrem := Optimization.abs_sub_inner_gradient_le_of_gradient_lipschitzOn_segment
    (S := univ) (x := w) (d := u - w) (α := 1) (L := L_lip) zero_le_one
    (fun _ _ ↦ mem_univ _) (fun z _ ↦ hφ z) (fun y _ z _ ↦ hlip y z)
  simp only [one_smul, one_mul, one_pow, add_sub_cancel] at hrem
  rw [show u - x_prev = (w - x_prev) + (u - w) by abel, norm_add_sq_real]
  linarith [(abs_le.mp hrem).1]

/-- When `φ` is `L_lip`-smooth and `L_lip ≤ β`, `IsProxStep φ β x_prev x_next` holds iff
`∇ φ x_next + β • (x_next - x_prev) = 0`. -/
theorem isProxStep_iff_gradient_add_smul_eq_zero {φ : H → ℝ} {L_lip β : ℝ} (hφ : Differentiable ℝ φ)
    (hlip : ∀ u₁ u₂ : H, ‖∇ φ u₁ - ∇ φ u₂‖ ≤ L_lip * ‖u₁ - u₂‖) (hβ : L_lip ≤ β)
    (x_prev x_next : H) :
    IsProxStep φ β x_prev x_next ↔ ∇ φ x_next + β • (x_next - x_prev) = 0 := by
  rw [isProxStep_iff]; refine ⟨fun hmin ↦ ?_, fun hgrad x ↦ ?_⟩
  · have hloc : IsLocalMin (fun x ↦ φ x + (β / 2) * ‖x - x_prev‖ ^ 2) x_next :=
      Filter.Eventually.of_forall hmin
    have hzero := hloc.fderiv_eq_zero
    rwa [(hasGradientAt_prox_obj hφ β x_prev x_next).hasFDerivAt.fderiv,
      EmbeddingLike.map_eq_zero_iff] at hzero
  · have hsc := proxObjective_strong_convex β hφ hlip x_prev x x_next
    rw [gradient_prox_obj hφ β x_prev x_next, hgrad, inner_zero_left, sub_zero] at hsc
    linarith [mul_nonneg (by linarith : 0 ≤ (β - L_lip) / 2) (sq_nonneg ‖x - x_next‖)]
private lemma isProxStep_unique_of_lt {φ : H → ℝ} {L_lip β : ℝ} (hφ : Differentiable ℝ φ)
    (hlip : ∀ u₁ u₂ : H, ‖∇ φ u₁ - ∇ φ u₂‖ ≤ L_lip * ‖u₁ - u₂‖) (hβ : L_lip < β) {x_prev x₁ x₂ : H}
    (h₁ : IsProxStep φ β x_prev x₁) (h₂ : IsProxStep φ β x_prev x₂) : x₁ = x₂ := by
  have hg₁ := (isProxStep_iff_gradient_add_smul_eq_zero hφ hlip hβ.le x_prev x₁).mp h₁
  have hsc := proxObjective_strong_convex β hφ hlip x_prev x₂ x₁
  rw [gradient_prox_obj hφ β x_prev x₁, hg₁, inner_zero_left, sub_zero] at hsc
  have hsq : ‖x₂ - x₁‖ ^ 2 ≤ 0 := by
    nlinarith [isProxStep_iff.mp h₂ x₁, (by linarith : 0 < (β - L_lip) / 2)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))).symm

/-- Contraction of the proximal fixed-point map `u ↦ x_prev - β⁻¹ • ∇ φ u` for `L_lip < β`. -/
theorem contractingWith_proxFixedPointMap {φ : H → ℝ} {L_lip β : ℝ} (hL0 : 0 ≤ L_lip)
    (hlip : ∀ u₁ u₂ : H, ‖∇ φ u₁ - ∇ φ u₂‖ ≤ L_lip * ‖u₁ - u₂‖) (hβ : L_lip < β) (x_prev : H) :
    ContractingWith ⟨β⁻¹ * L_lip, mul_nonneg (inv_nonneg.mpr (by linarith)) hL0⟩
      (fun u ↦ x_prev - β⁻¹ • ∇ φ u) := by
  have hβ_pos : 0 < β := by linarith
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
  · change β⁻¹ * L_lip < (1 : ℝ); exact (inv_mul_lt_iff₀ hβ_pos).mpr (by linarith)
  · simp only [dist_eq_norm]
    rw [show (x_prev - β⁻¹ • ∇ φ u₁) - (x_prev - β⁻¹ • ∇ φ u₂) = -(β⁻¹ • (∇ φ u₁ - ∇ φ u₂)) by
      rw [smul_sub]; abel, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hβ_pos.le)]
    exact (mul_le_mul_of_nonneg_left (hlip u₁ u₂) (inv_nonneg.mpr hβ_pos.le)).trans_eq
      (mul_assoc _ _ _).symm

/-- Strict contraction of the inner gradient-descent map `u ↦ u - η • ∇ G u` when `0 ≤ L_lip < β`
and `0 < η < 2 / (β + L_lip)`. -/
theorem contractingWith_innerGdStep {φ : H → ℝ} {L_lip β η : ℝ} (hL0 : 0 ≤ L_lip)
    (hφ : Differentiable ℝ φ) (hlip : ∀ u₁ u₂ : H, ‖∇ φ u₁ - ∇ φ u₂‖ ≤ L_lip * ‖u₁ - u₂‖)
    (hβ : L_lip < β) (hη_pos : 0 < η) (hη_lt : η < 2 / (β + L_lip)) (x_prev : H) :
    ContractingWith ⟨|1 - η * β| + η * L_lip, add_nonneg (abs_nonneg _) (mul_nonneg hη_pos.le hL0)⟩
      (fun u ↦ u - η • ∇ (fun x ↦ φ x + (β / 2) * ‖x - x_prev‖ ^ 2) u) := by
  have hprod_lt : η * (β + L_lip) < 2 := (lt_div_iff₀ (by linarith)).mp hη_lt
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
  · change |1 - η * β| + η * L_lip < (1 : ℝ)
    rcases le_or_gt (η * β) 1 with hle | hgt
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; nlinarith
    · rw [abs_of_neg (sub_neg.mpr hgt)]; linarith
  · simp only [dist_eq_norm, gradient_prox_obj hφ β x_prev]
    rw [show (u₁ - η • (∇ φ u₁ + β • (u₁ - x_prev))) - (u₂ - η • (∇ φ u₂ + β • (u₂ - x_prev))) =
      (1 - η * β) • (u₁ - u₂) - η • (∇ φ u₁ - ∇ φ u₂) by
        simp only [smul_add, smul_sub, sub_smul, one_smul, mul_smul]; abel]
    calc ‖(1 - η * β) • (u₁ - u₂) - η • (∇ φ u₁ - ∇ φ u₂)‖
        ≤ ‖(1 - η * β) • (u₁ - u₂)‖ + ‖η • (∇ φ u₁ - ∇ φ u₂)‖ := norm_sub_le _ _
      _ = |1 - η * β| * ‖u₁ - u₂‖ + η * ‖∇ φ u₁ - ∇ φ u₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hη_pos.le]
      _ ≤ |1 - η * β| * ‖u₁ - u₂‖ + η * (L_lip * ‖u₁ - u₂‖) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (hlip u₁ u₂) hη_pos.le)
      _ = (|1 - η * β| + η * L_lip) * ‖u₁ - u₂‖ := by ring
end SingleBlockProx

section ProdInjections
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
private noncomputable def inlLp : E₁ →L[ℝ] WithLp 2 (E₁ × E₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.toContinuousLinearMap ∘L .inl ℝ E₁ E₂
private noncomputable def inrLp : E₂ →L[ℝ] WithLp 2 (E₁ × E₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.toContinuousLinearMap ∘L .inr ℝ E₁ E₂
private lemma inlLp_apply (u : E₁) : inlLp (E₂ := E₂) u = WithLp.toLp 2 (u, 0) := rfl
private lemma inrLp_apply (v : E₂) : inrLp (E₁ := E₁) v = WithLp.toLp 2 (0, v) := rfl
private lemma decomp_inlLp_inrLp (z : WithLp 2 (E₁ × E₂)) : inlLp z.fst + inrLp z.snd = z := by
  apply WithLp.ofLp_injective 2; ext <;> simp [inlLp_apply, inrLp_apply]
end ProdInjections

section BiSmoothProx
variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

/-- Exact `θ`-block proximal operator for a bi-smooth objective `L` with `L_lip < β`. -/
noncomputable def proxTheta (L : E₁ → E₂ → ℝ) (β : ℝ) {L_lip : ℝ}
    (hL : IsBiSmooth L L_lip) (hβ : L_lip < β) (θ_prev : E₁) (ξ : E₂) : E₁ :=
  ContractingWith.fixedPoint (fun u ↦ θ_prev - β⁻¹ • ∇ (fun x ↦ L x ξ) u)
    (contractingWith_proxFixedPointMap (isBiSmooth_iff.mp hL).1 ((isBiSmooth_iff.mp hL).2.1 ξ).2 hβ
      θ_prev)
theorem proxTheta_def (L : E₁ → E₂ → ℝ) (β : ℝ) {L_lip : ℝ} (hL : IsBiSmooth L L_lip)
    (hβ : L_lip < β) (θ_prev : E₁) (ξ : E₂) : proxTheta L β hL hβ θ_prev ξ =
      ContractingWith.fixedPoint (fun u ↦ θ_prev - β⁻¹ • ∇ (fun x ↦ L x ξ) u)
        (contractingWith_proxFixedPointMap (isBiSmooth_iff.mp hL).1 ((isBiSmooth_iff.mp hL).2.1 ξ).2
          hβ θ_prev) := by rfl
private lemma proxTheta_eq_sub_inv_smul_gradient (L : E₁ → E₂ → ℝ) (β : ℝ) {L_lip : ℝ}
    (hL : IsBiSmooth L L_lip) (hβ : L_lip < β) (θ_prev : E₁) (ξ : E₂) :
    proxTheta L β hL hβ θ_prev ξ =
      θ_prev - β⁻¹ • ∇ (fun x ↦ L x ξ) (proxTheta L β hL hβ θ_prev ξ) :=
  (ContractingWith.fixedPoint_isFixedPt (contractingWith_proxFixedPointMap
    (isBiSmooth_iff.mp hL).1 ((isBiSmooth_iff.mp hL).2.1 ξ).2 hβ θ_prev)).symm
/-- First-order optimality equation for `proxTheta`. -/
@[simp, grind =] theorem gradient_proxTheta_add_smul_eq_zero (L : E₁ → E₂ → ℝ) (β : ℝ) {L_lip : ℝ}
    (hL : IsBiSmooth L L_lip) (hβ : L_lip < β) (θ_prev : E₁) (ξ : E₂) :
    ∇ (fun x ↦ L x ξ) (proxTheta L β hL hβ θ_prev ξ) +
      β • (proxTheta L β hL hβ θ_prev ξ - θ_prev) = 0 := by
  have hβ_pos : 0 < β := lt_of_le_of_lt hL.1 hβ
  have hsub : proxTheta L β hL hβ θ_prev ξ - θ_prev =
      -(β⁻¹ • ∇ (fun x ↦ L x ξ) (proxTheta L β hL hβ θ_prev ξ)) := by
    nth_rw 1 [proxTheta_eq_sub_inv_smul_gradient L β hL hβ θ_prev ξ]; exact sub_sub_cancel_left _ _
  rw [hsub, smul_neg, smul_smul, mul_inv_cancel₀ hβ_pos.ne', one_smul, add_neg_cancel]
/-- `proxTheta` achieves the global proximal step `IsProxStep (fun u ↦ L u ξ) β θ_prev`. -/
theorem isProxStep_proxTheta (L : E₁ → E₂ → ℝ) (β : ℝ) {L_lip : ℝ} (hL : IsBiSmooth L L_lip)
    (hβ : L_lip < β) (θ_prev : E₁) (ξ : E₂) :
    IsProxStep (fun u ↦ L u ξ) β θ_prev (proxTheta L β hL hβ θ_prev ξ) :=
  (isProxStep_iff_gradient_add_smul_eq_zero (hL.2.1 ξ).1 (hL.2.1 ξ).2 hβ.le θ_prev _).mpr
    (gradient_proxTheta_add_smul_eq_zero L β hL hβ θ_prev ξ)
/-- Uniqueness characterization of `IsProxStep` on the `θ`-block. -/
theorem isProxStep_theta_iff_eq_proxTheta (L : E₁ → E₂ → ℝ) (β : ℝ) {L_lip : ℝ}
    (hL : IsBiSmooth L L_lip) (hβ : L_lip < β) (θ_prev θ_next : E₁) (ξ : E₂) :
    IsProxStep (fun u ↦ L u ξ) β θ_prev θ_next ↔ θ_next = proxTheta L β hL hβ θ_prev ξ :=
  ⟨fun h ↦ isProxStep_unique_of_lt (hL.2.1 ξ).1 (hL.2.1 ξ).2 hβ h
      (isProxStep_proxTheta L β hL hβ θ_prev ξ),
    fun h ↦ h ▸ isProxStep_proxTheta L β hL hβ θ_prev ξ⟩

/-- Exact `ξ`-block proximal operator for a bi-smooth objective `L` with `L_lip < β`. -/
noncomputable def proxXi (L : E₁ → E₂ → ℝ) (β : ℝ) {L_lip : ℝ}
    (hL : IsBiSmooth L L_lip) (hβ : L_lip < β) (θ : E₁) (ξ_prev : E₂) : E₂ :=
  ContractingWith.fixedPoint (fun v ↦ ξ_prev - β⁻¹ • ∇ (fun y ↦ L θ y) v)
    (contractingWith_proxFixedPointMap (isBiSmooth_iff.mp hL).1 ((isBiSmooth_iff.mp hL).2.2 θ).2 hβ
      ξ_prev)
theorem proxXi_def (L : E₁ → E₂ → ℝ) (β : ℝ) {L_lip : ℝ} (hL : IsBiSmooth L L_lip) (hβ : L_lip < β)
    (θ : E₁) (ξ_prev : E₂) : proxXi L β hL hβ θ ξ_prev =
      ContractingWith.fixedPoint (fun v ↦ ξ_prev - β⁻¹ • ∇ (fun y ↦ L θ y) v)
        (contractingWith_proxFixedPointMap (isBiSmooth_iff.mp hL).1 ((isBiSmooth_iff.mp hL).2.2 θ).2
          hβ ξ_prev) := by rfl
private lemma proxXi_eq_proxTheta_swap (L : E₁ → E₂ → ℝ) (β : ℝ) {L_lip : ℝ}
    (hL : IsBiSmooth L L_lip) (hβ : L_lip < β) (θ : E₁) (ξ_prev : E₂) :
    proxXi L β hL hβ θ ξ_prev = proxTheta (Function.swap L) β hL.swap hβ ξ_prev θ := rfl
/-- First-order optimality equation for `proxXi`. -/
@[simp, grind =] theorem gradient_proxXi_add_smul_eq_zero (L : E₁ → E₂ → ℝ) (β : ℝ) {L_lip : ℝ}
    (hL : IsBiSmooth L L_lip) (hβ : L_lip < β) (θ : E₁) (ξ_prev : E₂) :
    ∇ (fun y ↦ L θ y) (proxXi L β hL hβ θ ξ_prev) +
      β • (proxXi L β hL hβ θ ξ_prev - ξ_prev) = 0 :=
  gradient_proxTheta_add_smul_eq_zero (Function.swap L) β hL.swap hβ ξ_prev θ
/-- `proxXi` achieves the global proximal step `IsProxStep (fun v ↦ L θ v) β ξ_prev`. -/
theorem isProxStep_proxXi (L : E₁ → E₂ → ℝ) (β : ℝ) {L_lip : ℝ} (hL : IsBiSmooth L L_lip)
    (hβ : L_lip < β) (θ : E₁) (ξ_prev : E₂) :
    IsProxStep (fun v ↦ L θ v) β ξ_prev (proxXi L β hL hβ θ ξ_prev) :=
  isProxStep_proxTheta (Function.swap L) β hL.swap hβ ξ_prev θ
/-- Uniqueness characterization of `IsProxStep` on the `ξ`-block. -/
theorem isProxStep_xi_iff_eq_proxXi (L : E₁ → E₂ → ℝ) (β : ℝ) {L_lip : ℝ}
    (hL : IsBiSmooth L L_lip) (hβ : L_lip < β) (θ : E₁) (ξ_prev ξ_next : E₂) :
    IsProxStep (fun v ↦ L θ v) β ξ_prev ξ_next ↔ ξ_next = proxXi L β hL hβ θ ξ_prev :=
  isProxStep_theta_iff_eq_proxTheta (Function.swap L) β hL.swap hβ ξ_prev ξ_next θ

/-- Joint Proximal Alternating Minimization (`PAM`) update map on `WithLp 2 (E₁ × E₂)`. -/
noncomputable def pamStep (L : E₁ → E₂ → ℝ) (β : ℝ) {L_lip : ℝ}
    (hL : IsBiSmooth L L_lip) (hβ : L_lip < β) (z : WithLp 2 (E₁ × E₂)) : WithLp 2 (E₁ × E₂) :=
  let θ_next := proxTheta L β hL hβ z.fst z.snd
  WithLp.toLp 2 (θ_next, proxXi L β hL hβ θ_next z.snd)
theorem pamStep_def (L : E₁ → E₂ → ℝ) (β : ℝ) {L_lip : ℝ} (hL : IsBiSmooth L L_lip)
    (hβ : L_lip < β) : pamStep L β hL hβ = fun z ↦ WithLp.toLp 2 (proxTheta L β hL hβ z.fst z.snd,
      proxXi L β hL hβ (proxTheta L β hL hβ z.fst z.snd) z.snd) := by rfl
@[grind =] theorem pamStep_apply (L : E₁ → E₂ → ℝ) (β : ℝ) {L_lip : ℝ} (hL : IsBiSmooth L L_lip)
    (hβ : L_lip < β) (z : WithLp 2 (E₁ × E₂)) : pamStep L β hL hβ z = WithLp.toLp 2
      (proxTheta L β hL hβ z.fst z.snd,
        proxXi L β hL hβ (proxTheta L β hL hβ z.fst z.snd) z.snd) := by rfl
@[simp, grind =] theorem pamStep_fst (L : E₁ → E₂ → ℝ) (β : ℝ) {L_lip : ℝ}
    (hL : IsBiSmooth L L_lip) (hβ : L_lip < β) (z : WithLp 2 (E₁ × E₂)) :
    (pamStep L β hL hβ z).fst = proxTheta L β hL hβ z.fst z.snd := by rfl
@[simp, grind =] theorem pamStep_snd (L : E₁ → E₂ → ℝ) (β : ℝ) {L_lip : ℝ}
    (hL : IsBiSmooth L L_lip) (hβ : L_lip < β) (z : WithLp 2 (E₁ × E₂)) :
    (pamStep L β hL hβ z).snd = proxXi L β hL hβ (proxTheta L β hL hβ z.fst z.snd) z.snd := by rfl

/-- Dynamical equivalence between `IsExactPamSeq` and `pamStep` when `L_lip < β`. -/
theorem isExactPamSeq_iff_pamStep (L : E₁ → E₂ → ℝ) (β : ℝ) {L_lip : ℝ}
    (hL : IsBiSmooth L L_lip) (hβ : L_lip < β) (θ : ℕ → E₁) (ξ : ℕ → E₂) :
    IsExactPamSeq L β θ ξ ↔ ∀ q : ℕ,
      WithLp.toLp 2 (θ (q + 1), ξ (q + 1)) = pamStep L β hL hβ (WithLp.toLp 2 (θ q, ξ q)) := by
  rw [isExactPamSeq_iff]; refine forall_congr' fun q ↦ ?_
  rw [isProxStep_theta_iff_eq_proxTheta L β hL hβ, isProxStep_xi_iff_eq_proxXi L β hL hβ,
    pamStep_apply, ← (WithLp.ofLp_injective 2).eq_iff]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, Prod.mk.injEq]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h1 ▸ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h1.symm ▸ h2⟩⟩
/-- Iterate representation `toLp 2 (θ q, ξ q) = (pamStep L β hL hβ)^[q] (toLp 2 (θ 0, ξ 0))`. -/
theorem isExactPamSeq_eq_iterate_pamStep {L : E₁ → E₂ → ℝ} {β L_lip : ℝ}
    (hL : IsBiSmooth L L_lip) (hβ : L_lip < β) {θ : ℕ → E₁} {ξ : ℕ → E₂}
    (hseq : IsExactPamSeq L β θ ξ) (q : ℕ) :
    WithLp.toLp 2 (θ q, ξ q) = (pamStep L β hL hβ)^[q] (WithLp.toLp 2 (θ 0, ξ 0)) := by
  have hstep := (isExactPamSeq_iff_pamStep L β hL hβ θ ξ).mp hseq
  induction q with
  | zero => simp
  | succ q ih => rw [Function.iterate_succ_apply', ← ih, hstep q]
/-- Unconditional partial-gradient characterization of fixed points of `pamStep`. -/
theorem pamStep_eq_self_iff (L : E₁ → E₂ → ℝ) (β : ℝ) {L_lip : ℝ}
    (hL : IsBiSmooth L L_lip) (hβ : L_lip < β) (z : WithLp 2 (E₁ × E₂)) :
    pamStep L β hL hβ z = z ↔
      ∇ (fun u ↦ L u z.ofLp.2) z.ofLp.1 = 0 ∧ ∇ (fun v ↦ L z.ofLp.1 v) z.ofLp.2 = 0 := by
  refine ⟨fun hfp ↦ ?_, fun ⟨hg₁, hg₂⟩ ↦ ?_⟩
  · have hθ : proxTheta L β hL hβ z.fst z.snd = z.fst := by simpa using congrArg WithLp.fst hfp
    have hξ : proxXi L β hL hβ z.fst z.snd = z.snd := by
      simpa [pamStep_snd, hθ] using congrArg WithLp.snd hfp
    have h1 := gradient_proxTheta_add_smul_eq_zero L β hL hβ z.fst z.snd
    have h2 := gradient_proxXi_add_smul_eq_zero L β hL hβ z.fst z.snd
    rw [hθ, sub_self, smul_zero, add_zero] at h1; rw [hξ, sub_self, smul_zero, add_zero] at h2
    exact ⟨h1, h2⟩
  · have hθ : z.fst = proxTheta L β hL hβ z.fst z.snd :=
      (isProxStep_theta_iff_eq_proxTheta L β hL hβ z.fst z.fst z.snd).mp
        ((isProxStep_iff_gradient_add_smul_eq_zero (hL.2.1 z.snd).1 (hL.2.1 z.snd).2
          hβ.le z.fst z.fst).mpr (by simpa [sub_self] using hg₁))
    have hξ : z.snd = proxXi L β hL hβ z.fst z.snd :=
      (isProxStep_xi_iff_eq_proxXi L β hL hβ z.fst z.snd z.snd).mp
        ((isProxStep_iff_gradient_add_smul_eq_zero (hL.2.2 z.fst).1 (hL.2.2 z.fst).2
          hβ.le z.snd z.snd).mpr (by simpa [sub_self] using hg₂))
    apply WithLp.ofLp_injective 2; ext <;> simp [pamStep_apply, ← hθ, ← hξ]

/-- Block decomposition of `∇ Φ z` on `WithLp 2 (E₁ × E₂)` into the two partial gradients of `L`. -/
theorem gradient_joint_eq_toLp {L : E₁ → E₂ → ℝ} {z : WithLp 2 (E₁ × E₂)}
    (hdiff : DifferentiableAt ℝ (fun w : WithLp 2 (E₁ × E₂) ↦ L w.ofLp.1 w.ofLp.2) z) :
    ∇ (fun w : WithLp 2 (E₁ × E₂) ↦ L w.ofLp.1 w.ofLp.2) z =
      WithLp.toLp 2 (∇ (fun u ↦ L u z.ofLp.2) z.ofLp.1, ∇ (fun v ↦ L z.ofLp.1 v) z.ofLp.2) := by
  let Φ : WithLp 2 (E₁ × E₂) → ℝ := fun w ↦ L w.ofLp.1 w.ofLp.2
  have hg := hasGradientAt_iff_hasFDerivAt.mp hdiff.hasGradientAt
  have hg₁ : HasGradientAt (fun u ↦ L u z.ofLp.2) (∇ Φ z).fst z.ofLp.1 := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hmap : HasFDerivAt (fun u : E₁ ↦ WithLp.toLp 2 (u, z.ofLp.2)) (inlLp (E₂ := E₂))
        z.ofLp.1 := by
      rw [show (fun u : E₁ ↦ WithLp.toLp 2 (u, z.ofLp.2)) = fun u ↦ inlLp u + inrLp z.ofLp.2 by
        ext u; apply WithLp.ofLp_injective 2; ext <;> simp [inlLp_apply, inrLp_apply]]
      simpa using (inlLp (E₂ := E₂)).hasFDerivAt.add_const (inrLp z.ofLp.2)
    refine (hg.comp z.ofLp.1 hmap).congr_fderiv ?_
    ext h₁; rw [ContinuousLinearMap.comp_apply, toDual_apply_apply, toDual_apply_apply,
      WithLp.prod_inner_apply]; simp [Φ, inlLp_apply]
  have hg₂ : HasGradientAt (fun v ↦ L z.ofLp.1 v) (∇ Φ z).snd z.ofLp.2 := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hmap : HasFDerivAt (fun v : E₂ ↦ WithLp.toLp 2 (z.ofLp.1, v)) (inrLp (E₁ := E₁))
        z.ofLp.2 := by
      rw [show (fun v : E₂ ↦ WithLp.toLp 2 (z.ofLp.1, v)) = fun v ↦ inlLp z.ofLp.1 + inrLp v by
        ext v; apply WithLp.ofLp_injective 2; ext <;> simp [inlLp_apply, inrLp_apply]]
      simpa using ((inrLp (E₁ := E₁)).hasFDerivAt).const_add (inlLp z.ofLp.1)
    refine (hg.comp z.ofLp.2 hmap).congr_fderiv ?_
    ext h₂; rw [ContinuousLinearMap.comp_apply, toDual_apply_apply, toDual_apply_apply,
      WithLp.prod_inner_apply]; simp [Φ, inrLp_apply]
  apply WithLp.ofLp_injective 2; ext; exacts [hg₁.gradient.symm, hg₂.gradient.symm]
/-- Fixed points of `pamStep` coincide with critical points `∇ Φ z = 0` wherever `Φ` is
differentiable. -/
theorem pamStep_eq_self_iff_gradient_eq_zero {L : E₁ → E₂ → ℝ} {β L_lip : ℝ}
    (hL : IsBiSmooth L L_lip) (hβ : L_lip < β) {z : WithLp 2 (E₁ × E₂)}
    (hdiff : DifferentiableAt ℝ (fun w : WithLp 2 (E₁ × E₂) ↦ L w.ofLp.1 w.ofLp.2) z) :
    pamStep L β hL hβ z = z ↔ ∇ (fun w : WithLp 2 (E₁ × E₂) ↦ L w.ofLp.1 w.ofLp.2) z = 0 := by
  rw [pamStep_eq_self_iff L β hL hβ z, gradient_joint_eq_toLp hdiff,
    ← (WithLp.ofLp_injective 2).eq_iff]; simp

private lemma isFixedPt_innerGd_proxTheta {L : E₁ → E₂ → ℝ} {β L_lip : ℝ}
    (hL : IsBiSmooth L L_lip) (hβ : L_lip < β) (η : ℝ) (θ_prev : E₁) (ξ : E₂) :
    IsFixedPt (fun u ↦ u - η • ∇ (fun x ↦ L x ξ + (β / 2) * ‖x - θ_prev‖ ^ 2) u)
      (proxTheta L β hL hβ θ_prev ξ) := by
  change proxTheta L β hL hβ θ_prev ξ - _ = _
  rw [gradient_prox_obj (hL.2.1 ξ).1 β θ_prev,
    gradient_proxTheta_add_smul_eq_zero L β hL hβ θ_prev ξ, smul_zero, sub_zero]
private lemma norm_innerGd_iterate_sub_proxTheta_le {L : E₁ → E₂ → ℝ} {β L_lip η : ℝ}
    (hL : IsBiSmooth L L_lip) (hβ : L_lip < β) (hη_pos : 0 < η) (hη_lt : η < 2 / (β + L_lip))
    (θ_prev u₀ : E₁) (ξ : E₂) (k : ℕ) :
    ‖(fun u ↦ u - η • ∇ (fun x ↦ L x ξ + (β / 2) * ‖x - θ_prev‖ ^ 2) u)^[k] u₀ -
        proxTheta L β hL hβ θ_prev ξ‖ ≤
      (|1 - η * β| + η * L_lip) ^ k * ‖u₀ - proxTheta L β hL hβ θ_prev ξ‖ := by
  have hcon := contractingWith_innerGdStep hL.1 (hL.2.1 ξ).1 (hL.2.1 ξ).2 hβ
    hη_pos hη_lt θ_prev
  have hd := (hcon.toLipschitzWith.iterate k).dist_le_mul u₀ (proxTheta L β hL hβ θ_prev ξ)
  rw [(isFixedPt_innerGd_proxTheta hL hβ η θ_prev ξ).iterate k, dist_eq_norm, dist_eq_norm] at hd
  exact_mod_cast hd
/-- Geometric convergence of inner gradient descent on `G u = L u ξ + (β / 2) * ‖u - θ_prev‖ ^ 2`
to `proxTheta L β hL hβ θ_prev ξ` whenever `0 < η < 2 / (β + L_lip)`. -/
theorem tendsto_innerGd_proxTheta {L : E₁ → E₂ → ℝ} {β L_lip η : ℝ} (hL : IsBiSmooth L L_lip)
    (hβ : L_lip < β) (hη_pos : 0 < η) (hη_lt : η < 2 / (β + L_lip)) (θ_prev u₀ : E₁) (ξ : E₂) :
    Tendsto (fun k : ℕ ↦
      (fun u ↦ u - η • ∇ (fun x ↦ L x ξ + (β / 2) * ‖x - θ_prev‖ ^ 2) u)^[k] u₀)
      atTop (𝓝 (proxTheta L β hL hβ θ_prev ξ)) := by
  have hcon := contractingWith_innerGdStep hL.1 (hL.2.1 ξ).1 (hL.2.1 ξ).2
    hβ hη_pos hη_lt θ_prev
  rw [hcon.fixedPoint_unique (isFixedPt_innerGd_proxTheta hL hβ η θ_prev ξ)]
  exact hcon.tendsto_iterate_fixedPoint u₀
/-- Geometric convergence of inner gradient descent on `H v = L θ v + (β / 2) * ‖v - ξ_prev‖ ^ 2`
to `proxXi L β hL hβ θ ξ_prev` whenever `0 < η < 2 / (β + L_lip)`. -/
theorem tendsto_innerGd_proxXi {L : E₁ → E₂ → ℝ} {β L_lip η : ℝ} (hL : IsBiSmooth L L_lip)
    (hβ : L_lip < β) (hη_pos : 0 < η) (hη_lt : η < 2 / (β + L_lip)) (θ : E₁) (ξ_prev v₀ : E₂) :
    Tendsto (fun k : ℕ ↦
      (fun v ↦ v - η • ∇ (fun y ↦ L θ y + (β / 2) * ‖y - ξ_prev‖ ^ 2) v)^[k] v₀)
      atTop (𝓝 (proxXi L β hL hβ θ ξ_prev)) :=
  tendsto_innerGd_proxTheta hL.swap hβ hη_pos hη_lt ξ_prev v₀ θ
/-- Quantitative inexactness bound for `IsInnerGdPamSeq` contracting toward `proxTheta`/`proxXi`. -/
theorem dist_isInnerGdPamSeq_prox_le {L : E₁ → E₂ → ℝ} {β L_lip η_θ η_ξ : ℝ} {k_θ k_ξ : ℕ → ℕ}
    {θ : ℕ → E₁} {ξ : ℕ → E₂} (hL : IsBiSmooth L L_lip) (hβ : L_lip < β)
    (hηθ : η_θ < 2 / (β + L_lip)) (hηξ : η_ξ < 2 / (β + L_lip))
    (hgd : IsInnerGdPamSeq L β η_θ η_ξ k_θ k_ξ θ ξ) (q : ℕ) :
    ‖θ (q + 1) - proxTheta L β hL hβ (θ q) (ξ q)‖ ≤
        (|1 - η_θ * β| + η_θ * L_lip) ^ (k_θ q) * ‖θ q - proxTheta L β hL hβ (θ q) (ξ q)‖ ∧
      ‖ξ (q + 1) - proxXi L β hL hβ (θ (q + 1)) (ξ q)‖ ≤
        (|1 - η_ξ * β| + η_ξ * L_lip) ^ (k_ξ q) * ‖ξ q - proxXi L β hL hβ (θ (q + 1)) (ξ q)‖ := by
  obtain ⟨hηθ_pos, hηξ_pos, hstep⟩ := isInnerGdPamSeq_iff.mp hgd; obtain ⟨hθ_s, hξ_s⟩ := hstep q
  exact ⟨hθ_s ▸ norm_innerGd_iterate_sub_proxTheta_le hL hβ hηθ_pos hηθ (θ q) (θ q) (ξ q) (k_θ q),
    hξ_s ▸ norm_innerGd_iterate_sub_proxTheta_le hL.swap hβ hηξ_pos hηξ (ξ q) (ξ q) (θ (q + 1))
      (k_ξ q)⟩
end BiSmoothProx

section FiniteDimensionalSpectral
variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]

private noncomputable def pamHalf₁ (L : E₁ → E₂ → ℝ) (β : ℝ) {L_lip : ℝ}
    (hL : IsBiSmooth L L_lip) (hβ : L_lip < β) (z : WithLp 2 (E₁ × E₂)) : WithLp 2 (E₁ × E₂) :=
  WithLp.toLp 2 (proxTheta L β hL hβ z.fst z.snd, z.snd)
private noncomputable def pamHalf₂ (L : E₁ → E₂ → ℝ) (β : ℝ) {L_lip : ℝ}
    (hL : IsBiSmooth L L_lip) (hβ : L_lip < β) (z : WithLp 2 (E₁ × E₂)) : WithLp 2 (E₁ × E₂) :=
  WithLp.toLp 2 (z.fst, proxXi L β hL hβ z.fst z.snd)
private lemma pamStep_eq_comp_half (L : E₁ → E₂ → ℝ) (β : ℝ) {L_lip : ℝ}
    (hL : IsBiSmooth L L_lip) (hβ : L_lip < β) :
    pamStep L β hL hβ = pamHalf₂ L β hL hβ ∘ pamHalf₁ L β hL hβ := rfl
private noncomputable def pamInv₁ (L : E₁ → E₂ → ℝ) (β : ℝ)
    (w : WithLp 2 (E₁ × E₂)) : WithLp 2 (E₁ × E₂) :=
  WithLp.toLp 2 (w.fst + β⁻¹ • ∇ (fun u ↦ L u w.snd) w.fst, w.snd)
private lemma pamInv₁_pamHalf₁ {L : E₁ → E₂ → ℝ} {β L_lip : ℝ} (hL : IsBiSmooth L L_lip)
    (hβ : L_lip < β) (z : WithLp 2 (E₁ × E₂)) : pamInv₁ L β (pamHalf₁ L β hL hβ z) = z := by
  apply WithLp.ofLp_injective 2; ext
  · simp only [pamInv₁, pamHalf₁, WithLp.ofLp_toLp, WithLp.toLp_fst, WithLp.toLp_snd]
    nth_rw 1 [proxTheta_eq_sub_inv_smul_gradient L β hL hβ z.fst z.snd]; exact sub_add_cancel _ _
  · rfl
private lemma pamHalf₁_pamInv₁ {L : E₁ → E₂ → ℝ} {β L_lip : ℝ} (hL : IsBiSmooth L L_lip)
    (hβ : L_lip < β) (w : WithLp 2 (E₁ × E₂)) : pamHalf₁ L β hL hβ (pamInv₁ L β w) = w := by
  have hβ_pos : 0 < β := lt_of_le_of_lt hL.1 hβ
  have hprox : w.fst = proxTheta L β hL hβ (w.fst + β⁻¹ • ∇ (fun u ↦ L u w.snd) w.fst) w.snd := by
    rw [← isProxStep_theta_iff_eq_proxTheta L β hL hβ,
      isProxStep_iff_gradient_add_smul_eq_zero (hL.2.1 w.snd).1 (hL.2.1 w.snd).2 hβ.le,
      show w.fst - (w.fst + β⁻¹ • ∇ (fun u ↦ L u w.snd) w.fst) =
        -(β⁻¹ • ∇ (fun u ↦ L u w.snd) w.fst) by abel,
      smul_neg, smul_smul, mul_inv_cancel₀ hβ_pos.ne', one_smul, add_neg_cancel]
  apply WithLp.ofLp_injective 2; ext <;> simp [pamHalf₁, pamInv₁, ← hprox]
private lemma eq_zero_of_smul_add_eq_zero {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {β L_lip : ℝ} (hβ_pos : 0 < β) (hβ : L_lip < β) {u v : G} (hsum : β • u + v = 0)
    (hv : ‖v‖ ≤ L_lip * ‖u‖) : u = 0 := by
  have hle : β * ‖u‖ ≤ L_lip * ‖u‖ := by
    calc β * ‖u‖ = ‖β • u‖ := by rw [norm_smul, Real.norm_of_nonneg hβ_pos.le]
      _ = ‖v‖ := by rw [eq_neg_of_add_eq_zero_left hsum, norm_neg]
      _ ≤ L_lip * ‖u‖ := hv
  by_contra hne; have := norm_pos_iff.mpr hne; nlinarith
private lemma norm_proj_hessian_le {Z G : Type*}
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {Φ : Z → ℝ} {w : Z} (hΦ : ContDiffAt ℝ 2 Φ w)
    (P : Z →L[ℝ] G) (ι : G →L[ℝ] Z) (g : G → G) {L_lip : ℝ}
    (hlip : ∀ x₁ x₂ : G, ‖g x₁ - g x₂‖ ≤ L_lip * ‖x₁ - x₂‖) (u : G)
    (hproj : ∀ t : ℝ, g (P w + t • u) = P (∇ Φ (w + t • ι u))) :
    ‖P (TauCeti.hessianOperator Φ w (ι u))‖ ≤ L_lip * ‖u‖ := by
  let γ : ℝ → Z := fun t ↦ w + t • ι u; have hγ0 : γ 0 = w := by simp [γ]
  have hcurve : HasDerivAt γ (ι u) 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const (ι u)).const_add w
  have hgrad := ((hγ0.symm ▸ hΦ : ContDiffAt ℝ 2 Φ (γ 0))).hasDerivAt_gradient_comp hcurve
  rw [hγ0] at hgrad
  have hd : HasDerivAt (fun t : ℝ ↦ g (P w + t • u)) (P (TauCeti.hessianOperator Φ w (ι u))) 0 :=
    (P.hasFDerivAt.comp_hasDerivAt 0 hgrad).congr_of_eventuallyEq (Eventually.of_forall hproj)
  refine le_of_tendsto hd.tendsto_slope_zero_right.norm ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  change ‖t⁻¹ • (g (P w + (0 + t) • u) - g (P w + (0 : ℝ) • u))‖ ≤ L_lip * ‖u‖
  rw [zero_add, zero_smul, add_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
  calc t⁻¹ * ‖g (P w + t • u) - g (P w)‖
      ≤ t⁻¹ * (L_lip * ‖(P w + t • u) - P w‖) :=
        mul_le_mul_of_nonneg_left (hlip _ _) (inv_nonneg.mpr ht.le)
    _ = L_lip * ‖u‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]; field_simp [ht.ne']
private lemma norm_hessian_block₁₁_le {L : E₁ → E₂ → ℝ} {L_lip : ℝ} (hL : IsBiSmooth L L_lip)
    (hΦ : ContDiff ℝ 2 (fun z : WithLp 2 (E₁ × E₂) ↦ L z.ofLp.1 z.ofLp.2))
    (w : WithLp 2 (E₁ × E₂)) (u : E₁) :
    ‖(TauCeti.hessianOperator (fun z : WithLp 2 (E₁ × E₂) ↦ L z.ofLp.1 z.ofLp.2) w
      (inlLp u)).fst‖ ≤ L_lip * ‖u‖ :=
  norm_proj_hessian_le hΦ.contDiffAt (WithLp.fstL 2 ℝ E₁ E₂) inlLp (∇ (fun x ↦ L x w.snd))
    (hL.2.1 w.snd).2 u fun t ↦ by
      have hdiff := (hΦ.differentiable (by norm_num)).differentiableAt (x := w + t • inlLp u)
      simpa [inlLp_apply] using (congrArg WithLp.fst (gradient_joint_eq_toLp hdiff)).symm
private lemma norm_hessian_block₂₂_le {L : E₁ → E₂ → ℝ} {L_lip : ℝ} (hL : IsBiSmooth L L_lip)
    (hΦ : ContDiff ℝ 2 (fun z : WithLp 2 (E₁ × E₂) ↦ L z.ofLp.1 z.ofLp.2))
    (w : WithLp 2 (E₁ × E₂)) (v : E₂) :
    ‖(TauCeti.hessianOperator (fun z : WithLp 2 (E₁ × E₂) ↦ L z.ofLp.1 z.ofLp.2) w
      (inrLp v)).snd‖ ≤ L_lip * ‖v‖ :=
  norm_proj_hessian_le hΦ.contDiffAt (WithLp.sndL 2 ℝ E₁ E₂) inrLp (∇ (fun y ↦ L w.fst y))
    (hL.2.2 w.fst).2 v fun t ↦ by
      have hdiff := (hΦ.differentiable (by norm_num)).differentiableAt (x := w + t • inrLp v)
      simpa [inrLp_apply] using (congrArg WithLp.snd (gradient_joint_eq_toLp hdiff)).symm

private lemma contDiff_and_isUnit_pamHalf₁ {L : E₁ → E₂ → ℝ} {β L_lip : ℝ} (hL : IsBiSmooth L L_lip)
    (hβ : L_lip < β) (hΦ : ContDiff ℝ 2 (fun z : WithLp 2 (E₁ × E₂) ↦ L z.ofLp.1 z.ofLp.2)) :
    ContDiff ℝ 1 (pamHalf₁ L β hL hβ) ∧
      ∀ z : WithLp 2 (E₁ × E₂), IsUnit (fderiv ℝ (pamHalf₁ L β hL hβ) z) := by
  let Φ : WithLp 2 (E₁ × E₂) → ℝ := fun z ↦ L z.ofLp.1 z.ofLp.2
  let fstL := WithLp.fstL 2 ℝ E₁ E₂; let sndL := WithLp.sndL 2 ℝ E₁ E₂
  let toLpE := (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.toContinuousLinearMap
  have hβ_pos : 0 < β := lt_of_le_of_lt hL.1 hβ
  have hInv_eq : pamInv₁ L β = fun w ↦ toLpE (fstL w + β⁻¹ • fstL (∇ Φ w), sndL w) := by
    ext w; apply WithLp.ofLp_injective 2; ext
    · have hj : (∇ Φ w).fst = ∇ (fun u ↦ L u w.snd) w.fst := congrArg WithLp.fst
        (gradient_joint_eq_toLp ((hΦ.differentiable (by norm_num)).differentiableAt (x := w)))
      simp [pamInv₁, toLpE, fstL, hj]
    · rfl
  have hInv_cd : ContDiff ℝ 1 (pamInv₁ L β) := by
    rw [hInv_eq]; exact toLpE.contDiff.comp ((fstL.contDiff.add
      ((fstL.contDiff.comp (hΦ.gradient_right (by norm_num))).const_smul β⁻¹)).prodMk sndL.contDiff)
  have hlocal : ∀ w : WithLp 2 (E₁ × E₂), ∃ e : WithLp 2 (E₁ × E₂) ≃L[ℝ] WithLp 2 (E₁ × E₂),
      HasFDerivAt (pamInv₁ L β) (e : WithLp 2 (E₁ × E₂) →L[ℝ] WithLp 2 (E₁ × E₂)) w := fun w ↦ by
    let H := TauCeti.hessianOperator Φ w; let D := toLpE ∘L ((fstL + β⁻¹ • (fstL ∘L H)).prod sndL)
    have hD : HasFDerivAt (pamInv₁ L β) D w := by
      rw [hInv_eq]; exact toLpE.hasFDerivAt.comp w ((fstL.hasFDerivAt.add
        ((fstL.hasFDerivAt.comp w (hΦ.contDiffAt (x := w)).hasFDerivAt_gradient).const_smul
          β⁻¹)).prodMk sndL.hasFDerivAt)
    have hinj : Function.Injective D := fun δ₁ δ₂ h_eq ↦ by
      have h0 : D (δ₁ - δ₂) = 0 := by rw [map_sub, h_eq, sub_self]
      set δ := δ₁ - δ₂
      have hsnd : δ.snd = 0 := by simpa [D, toLpE, sndL] using congrArg WithLp.snd h0
      have hδ_inl : δ = inlLp δ.fst := by
        (conv_lhs => rw [← decomp_inlLp_inrLp δ]); rw [hsnd, map_zero, add_zero]
      have hfst : β • δ.fst + (H (inlLp δ.fst)).fst = 0 := by
        have hf := congrArg (β • ·)
          (by simpa [D, toLpE, fstL, ← hδ_inl] using congrArg WithLp.fst h0 :
            δ.fst + β⁻¹ • (H (inlLp δ.fst)).fst = 0)
        simpa [smul_add, smul_smul, mul_inv_cancel₀ hβ_pos.ne'] using hf
      have hfst0 : δ.fst = 0 :=
        eq_zero_of_smul_add_eq_zero hβ_pos hβ hfst (norm_hessian_block₁₁_le hL hΦ w δ.fst)
      have hδ0 : δ = 0 := by rw [hδ_inl, hfst0, map_zero]
      exact sub_eq_zero.mp hδ0
    refine ⟨ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hinj)
      (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hinj)), ?_⟩
    rwa [ContinuousLinearEquiv.coe_ofBijective]
  have hHalf_cd_at : ∀ z, ContDiffAt ℝ 1 (pamHalf₁ L β hL hβ) z := fun z ↦ by
    let w := pamHalf₁ L β hL hβ z; obtain ⟨e, he⟩ := hlocal w
    have hcd_w : ContDiffAt ℝ 1 (pamInv₁ L β) w := hInv_cd.contDiffAt
    have hloc_inv := hcd_w.to_localInverse he (by norm_num)
    have hw_im : pamInv₁ L β w = z := pamInv₁_pamHalf₁ hL hβ z
    rw [hw_im] at hloc_inv; refine hloc_inv.congr_of_eventuallyEq ?_
    let O := hcd_w.toOpenPartialHomeomorph (pamInv₁ L β) he (by norm_num)
    have hz_mem : z ∈ O.target :=
      hw_im ▸ hcd_w.image_mem_toOpenPartialHomeomorph_target he (by norm_num)
    filter_upwards [O.open_target.mem_nhds hz_mem] with y hy
    have hright : (O : WithLp 2 (E₁ × E₂) → WithLp 2 (E₁ × E₂)) (O.symm y) = y := O.right_inv hy
    rw [hcd_w.toOpenPartialHomeomorph_coe he (by norm_num)] at hright
    change pamHalf₁ L β hL hβ y = O.symm y; (conv_lhs => rw [← hright])
    exact pamHalf₁_pamInv₁ hL hβ (O.symm y)
  refine ⟨contDiff_iff_contDiffAt.mpr hHalf_cd_at, fun z ↦ ?_⟩
  obtain ⟨e, he⟩ := hlocal (pamHalf₁ L β hL hβ z)
  have hinv_deriv := (hInv_cd.contDiffAt.hasStrictFDerivAt he (by norm_num)).to_local_left_inverse
    (Filter.Eventually.of_forall (pamHalf₁_pamInv₁ hL hβ))
  rw [pamInv₁_pamHalf₁ hL hβ z] at hinv_deriv
  rw [hinv_deriv.hasFDerivAt.fderiv, ContinuousLinearMap.isUnit_iff_bijective]
  exact e.symm.bijective
private lemma pamHalf₂_eq_swap {L : E₁ → E₂ → ℝ} {β L_lip : ℝ} (hL : IsBiSmooth L L_lip)
    (hβ : L_lip < β) : pamHalf₂ L β hL hβ = ⇑(LinearIsometryEquiv.withLpProdComm 2 ℝ E₁ E₂).symm ∘
      pamHalf₁ (Function.swap L) β hL.swap hβ ∘
        ⇑(LinearIsometryEquiv.withLpProdComm 2 ℝ E₁ E₂) := by
  ext z; apply WithLp.ofLp_injective 2; ext <;> simp [pamHalf₂, pamHalf₁, proxXi_eq_proxTheta_swap]
private lemma contDiff_and_isUnit_pamHalf₂ {L : E₁ → E₂ → ℝ} {β L_lip : ℝ} (hL : IsBiSmooth L L_lip)
    (hβ : L_lip < β) (hΦ : ContDiff ℝ 2 (fun z : WithLp 2 (E₁ × E₂) ↦ L z.ofLp.1 z.ofLp.2)) :
    ContDiff ℝ 1 (pamHalf₂ L β hL hβ) ∧
      ∀ z : WithLp 2 (E₁ × E₂), IsUnit (fderiv ℝ (pamHalf₂ L β hL hβ) z) := by
  let swapE := LinearIsometryEquiv.withLpProdComm 2 ℝ E₁ E₂
  obtain ⟨hcd, hunit⟩ := contDiff_and_isUnit_pamHalf₁ hL.swap hβ
    (hΦ.comp swapE.symm.toContinuousLinearEquiv.contDiff)
  rw [pamHalf₂_eq_swap hL hβ]
  refine ⟨swapE.symm.toContinuousLinearEquiv.contDiff.comp
    (hcd.comp swapE.toContinuousLinearEquiv.contDiff), fun z ↦ ?_⟩
  have hd₁ : DifferentiableAt ℝ (⇑swapE) z := swapE.toContinuousLinearEquiv.differentiableAt
  have hd₂ : DifferentiableAt ℝ (pamHalf₁ (Function.swap L) β hL.swap hβ) (swapE z) :=
    hcd.differentiable (by norm_num) (swapE z)
  have hd₃ : DifferentiableAt ℝ (⇑swapE.symm)
      (pamHalf₁ (Function.swap L) β hL.swap hβ (swapE z)) :=
    swapE.symm.toContinuousLinearEquiv.differentiableAt
  have hf₁ : fderiv ℝ (⇑swapE) z = swapE.toContinuousLinearEquiv.toContinuousLinearMap :=
    swapE.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.fderiv
  have hf₃ : fderiv ℝ (⇑swapE.symm) ((pamHalf₁ (Function.swap L) β hL.swap hβ ∘ ⇑swapE) z) =
      swapE.symm.toContinuousLinearEquiv.toContinuousLinearMap :=
    swapE.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.fderiv
  rw [fderiv_comp z hd₃ (hd₂.comp z hd₁), fderiv_comp z hd₂ hd₁, hf₁, hf₃,
    ContinuousLinearMap.isUnit_iff_bijective]
  exact swapE.symm.bijective.comp
    ((ContinuousLinearMap.isUnit_iff_bijective.mp (hunit (swapE z))).comp swapE.bijective)

/-- On finite-dimensional real Hilbert spaces, when `Φ` is `C²` and `L_lip < β`, `pamStep` is `C¹`.
-/
theorem contDiff_pamStep {L : E₁ → E₂ → ℝ} {β L_lip : ℝ} (hL : IsBiSmooth L L_lip) (hβ : L_lip < β)
    (hΦ : ContDiff ℝ 2 (fun z : WithLp 2 (E₁ × E₂) ↦ L z.ofLp.1 z.ofLp.2)) :
    ContDiff ℝ 1 (pamStep L β hL hβ) := by
  rw [pamStep_eq_comp_half]
  exact (contDiff_and_isUnit_pamHalf₂ hL hβ hΦ).1.comp (contDiff_and_isUnit_pamHalf₁ hL hβ hΦ).1
/-- On finite-dimensional real Hilbert spaces, `fderiv ℝ (pamStep L β hL hβ) z` is invertible. -/
theorem isUnit_fderiv_pamStep {L : E₁ → E₂ → ℝ} {β L_lip : ℝ} (hL : IsBiSmooth L L_lip)
    (hβ : L_lip < β) (hΦ : ContDiff ℝ 2 (fun z : WithLp 2 (E₁ × E₂) ↦ L z.ofLp.1 z.ofLp.2))
    (z : WithLp 2 (E₁ × E₂)) : IsUnit (fderiv ℝ (pamStep L β hL hβ) z) := by
  obtain ⟨hcd₁, hunit₁⟩ := contDiff_and_isUnit_pamHalf₁ hL hβ hΦ
  obtain ⟨hcd₂, hunit₂⟩ := contDiff_and_isUnit_pamHalf₂ hL hβ hΦ
  rw [pamStep_eq_comp_half,
    fderiv_comp z (hcd₂.differentiable (by norm_num) _) (hcd₁.differentiable (by norm_num) z)]
  exact (hunit₂ (pamHalf₁ L β hL hβ z)).mul (hunit₁ z)

private noncomputable def pamLinM (β : ℝ)
    (H : WithLp 2 (E₁ × E₂) →L[ℝ] WithLp 2 (E₁ × E₂)) :
    WithLp 2 (E₁ × E₂) →L[ℝ] WithLp 2 (E₁ × E₂) :=
  let fstL := WithLp.fstL 2 ℝ E₁ E₂; let sndL := WithLp.sndL 2 ℝ E₁ E₂
  (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.toContinuousLinearMap ∘L
    ((β • fstL + (fstL ∘L H ∘L inlLp) ∘L fstL).prod
      ((sndL ∘L H ∘L inlLp) ∘L fstL + β • sndL + (sndL ∘L H ∘L inrLp) ∘L sndL))
private noncomputable def pamLinN (β : ℝ)
    (H : WithLp 2 (E₁ × E₂) →L[ℝ] WithLp 2 (E₁ × E₂)) :
    WithLp 2 (E₁ × E₂) →L[ℝ] WithLp 2 (E₁ × E₂) :=
  let fstL := WithLp.fstL 2 ℝ E₁ E₂; let sndL := WithLp.sndL 2 ℝ E₁ E₂
  (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.toContinuousLinearMap ∘L
    ((β • fstL - (fstL ∘L H ∘L inrLp) ∘L sndL).prod (β • sndL))

private lemma pamStep_linearization_eq {L : E₁ → E₂ → ℝ} {β L_lip : ℝ} (hL : IsBiSmooth L L_lip)
    (hβ : L_lip < β) (hΦ : ContDiff ℝ 2 (fun z : WithLp 2 (E₁ × E₂) ↦ L z.ofLp.1 z.ofLp.2))
    {z : WithLp 2 (E₁ × E₂)} (hcrit : ∇ (fun w : WithLp 2 (E₁ × E₂) ↦ L w.ofLp.1 w.ofLp.2) z = 0) :
    let H := TauCeti.hessianOperator (fun w : WithLp 2 (E₁ × E₂) ↦ L w.ofLp.1 w.ofLp.2) z
    (∀ w : WithLp 2 (E₁ × E₂), pamLinM β H (fderiv ℝ (pamStep L β hL hβ) z w) = pamLinN β H w) ∧
      Function.Injective (pamLinM β H) := by
  let Z := WithLp 2 (E₁ × E₂); let Φ : Z → ℝ := fun w ↦ L w.ofLp.1 w.ofLp.2
  let F : Z → Z := pamStep L β hL hβ; let J : Z →L[ℝ] Z := fderiv ℝ F z
  let H : Z →L[ℝ] Z := TauCeti.hessianOperator Φ z
  let fstL := WithLp.fstL 2 ℝ E₁ E₂; let sndL := WithLp.sndL 2 ℝ E₁ E₂
  let toLpE := (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.toContinuousLinearMap
  have hβ_pos : 0 < β := lt_of_le_of_lt hL.1 hβ
  have hdiffΦ : ∀ y : Z, DifferentiableAt ℝ Φ y := fun _ ↦
    (hΦ.differentiable (by norm_num)).differentiableAt
  have hFz : F z = z := (pamStep_eq_self_iff_gradient_eq_zero hL hβ (hdiffΦ z)).mpr hcrit
  have hF_diff : HasFDerivAt F J z :=
    ((contDiff_pamStep hL hβ hΦ).differentiable (by norm_num) z).hasFDerivAt
  have hH_fst : ∀ x : Z, (H x).fst = (fstL ∘L H ∘L inlLp) x.fst + (fstL ∘L H ∘L inrLp) x.snd :=
    fun x ↦ by
      change fstL (H x) = _; (conv_lhs => rw [← decomp_inlLp_inrLp x]); rw [map_add, map_add]; rfl
  have hH_snd : ∀ x : Z, (H x).snd = (sndL ∘L H ∘L inlLp) x.fst + (sndL ∘L H ∘L inrLp) x.snd :=
    fun x ↦ by
      change sndL (H x) = _; (conv_lhs => rw [← decomp_inlLp_inrLp x]); rw [map_add, map_add]; rfl
  let g₁ : Z → Z := fun y ↦ toLpE (fstL (F y), sndL y)
  have hg₁_z : g₁ z = z := by
    apply WithLp.ofLp_injective 2; ext <;> simp [g₁, toLpE, fstL, sndL, hFz]
  have hg₁_deriv : HasFDerivAt g₁ (toLpE ∘L ((fstL ∘L J).prod sndL)) z :=
    toLpE.hasFDerivAt.comp z ((fstL.hasFDerivAt.comp z hF_diff).prodMk sndL.hasFDerivAt)
  have heq₁ : ∀ y : Z, fstL (∇ Φ (g₁ y)) + β • (fstL (F y) - fstL y) = 0 := fun y ↦ by
    change (∇ Φ (g₁ y)).fst + β • (proxTheta L β hL hβ y.fst y.snd - y.fst) = 0
    rw [congrArg WithLp.fst (gradient_joint_eq_toLp (hdiffΦ (g₁ y)))]
    exact gradient_proxTheta_add_smul_eq_zero L β hL hβ y.fst y.snd
  have heq₂ : ∀ y : Z, sndL (∇ Φ (F y)) + β • (sndL (F y) - sndL y) = 0 := fun y ↦ by
    change (∇ Φ (F y)).snd + β • (proxXi L β hL hβ (F y).fst y.snd - y.snd) = 0
    rw [congrArg WithLp.snd (gradient_joint_eq_toLp (hdiffΦ (F y)))]
    exact gradient_proxXi_add_smul_eq_zero L β hL hβ (F y).fst y.snd
  have hd₁_zero : fstL ∘L (H ∘L (toLpE ∘L ((fstL ∘L J).prod sndL))) + β • (fstL ∘L J - fstL) = 0 :=
    by have hH_g₁ : HasFDerivAt (∇ Φ) H (g₁ z) := hg₁_z.symm ▸ (hΦ.contDiffAt).hasFDerivAt_gradient
       have hd := (fstL.hasFDerivAt.comp z (hH_g₁.comp z hg₁_deriv)).add
         (((fstL.hasFDerivAt.comp z hF_diff).sub fstL.hasFDerivAt).const_smul β)
       exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (heq₁ y).symm)).unique
         (hasFDerivAt_const (0 : E₁) z)
  have hd₂_zero : sndL ∘L (H ∘L J) + β • (sndL ∘L J - sndL) = 0 := by
    have hH_F : HasFDerivAt (∇ Φ) H (F z) := hFz.symm ▸ (hΦ.contDiffAt).hasFDerivAt_gradient
    have hd := (sndL.hasFDerivAt.comp z (hH_F.comp z hF_diff)).add
      (((sndL.hasFDerivAt.comp z hF_diff).sub sndL.hasFDerivAt).const_smul β)
    exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (heq₂ y).symm)).unique
      (hasFDerivAt_const (0 : E₂) z)
  refine ⟨fun w ↦ ?_, fun x₁ x₂ h_eq ↦ ?_⟩
  · have h1 := DFunLike.congr_fun hd₁_zero w
    change (H (toLpE ((J w).fst, w.snd))).fst + β • ((J w).fst - w.fst) = 0 at h1
    rw [hH_fst, smul_sub] at h1
    change (fstL ∘L H ∘L inlLp) (J w).fst + (fstL ∘L H ∘L inrLp) w.snd +
      (β • (J w).fst - β • w.fst) = 0 at h1
    have h2 := DFunLike.congr_fun hd₂_zero w
    change (H (J w)).snd + β • ((J w).snd - w.snd) = 0 at h2; rw [hH_snd, smul_sub] at h2
    apply WithLp.ofLp_injective 2; ext
    · change β • (J w).fst + (fstL ∘L H ∘L inlLp) (J w).fst =
        β • w.fst - (fstL ∘L H ∘L inrLp) w.snd
      exact eq_sub_iff_add_eq.mpr (eq_of_sub_eq_zero (by rw [← h1]; abel))
    · change (sndL ∘L H ∘L inlLp) (J w).fst + β • (J w).snd + (sndL ∘L H ∘L inrLp) (J w).snd =
        β • w.snd
      exact eq_of_sub_eq_zero (by rw [← h2]; abel)
  · have h0 : pamLinM β H (x₁ - x₂) = 0 := by rw [map_sub, h_eq, sub_self]
    set x := x₁ - x₂
    have hfst0 : x.fst = 0 := eq_zero_of_smul_add_eq_zero hβ_pos hβ (congrArg WithLp.fst h0)
      (norm_hessian_block₁₁_le hL hΦ z x.fst)
    have hsnd : (sndL ∘L H ∘L inlLp) x.fst + β • x.snd + (sndL ∘L H ∘L inrLp) x.snd = 0 :=
      congrArg WithLp.snd h0
    rw [hfst0, map_zero, zero_add] at hsnd
    have hsnd0 : x.snd = 0 :=
      eq_zero_of_smul_add_eq_zero hβ_pos hβ hsnd (norm_hessian_block₂₂_le hL hΦ z x.snd)
    have hx0 : x = 0 := by rw [← decomp_inlLp_inrLp x, hfst0, hsnd0, map_zero, map_zero, add_zero]
    exact sub_eq_zero.mp hx0

private lemma exists_gt_one_ker_pencil {Z : Type*}
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    {B_diag B_off H : Z →L[ℝ] Z} {L_lip β : ℝ} (hβ : L_lip < β) (hB_sum : B_diag + B_off = H)
    (hBdiag_symm : (B_diag : Z →ₗ[ℝ] Z).IsSymmetric) (hBoff_symm : (B_off : Z →ₗ[ℝ] Z).IsSymmetric)
    (hBdiag_lb : ∀ x : Z, -L_lip * ‖x‖ ^ 2 ≤ ⟪B_diag x, x⟫_ℝ)
    {w₀ : Z} (hw₀_neg : ⟪(H : Z →ₗ[ℝ] Z) w₀, w₀⟫_ℝ < 0) :
    ∃ (lam : ℝ) (w_tilde : Z), 1 < lam ∧ w_tilde ≠ 0 ∧
      (((lam - 1) / lam * β) • ContinuousLinearMap.id ℝ Z + B_diag +
        (Real.sqrt lam)⁻¹ • B_off) w_tilde = 0 := by
  have hId_symm : ((ContinuousLinearMap.id ℝ Z : Z →L[ℝ] Z) : Z →ₗ[ℝ] Z).IsSymmetric :=
    fun _ _ ↦ rfl
  let S : ℝ → Z →L[ℝ] Z := fun lam ↦
    ((lam - 1) / lam * β) • ContinuousLinearMap.id ℝ Z + B_diag + (Real.sqrt lam)⁻¹ • B_off
  have hS_symm : ∀ lam : ℝ, (S lam : Z →ₗ[ℝ] Z).IsSymmetric := fun lam ↦
    ((hId_symm.smul rfl).add hBdiag_symm).add (hBoff_symm.smul rfl)
  have hw₀_ne : w₀ ≠ 0 := by rintro rfl; simp at hw₀_neg
  have : Nontrivial Z := ⟨⟨w₀, 0, hw₀_ne⟩⟩
  let n := Module.finrank ℝ Z; have hn_eq : Module.finrank ℝ Z = n := rfl
  let k_min : Fin n := ⟨n - 1, Nat.sub_lt Module.finrank_pos Nat.one_pos⟩
  have hμ₁_neg : (hS_symm 1).eigenvalues hn_eq k_min < 0 := by
    have hle_all : ∀ i ∈ (univ : Set (Fin n)),
        (hS_symm 1).eigenvalues hn_eq k_min ≤ (hS_symm 1).eigenvalues hn_eq i :=
      fun i _ ↦ (hS_symm 1).eigenvalues_antitone hn_eq (Nat.le_sub_one_of_lt i.2)
    have hlow := (hS_symm 1).le_re_inner_apply_self_of_mem_spanIndices hn_eq hle_all (x := w₀)
      (by rw [OrthonormalBasis.mem_spanIndices_iff]; simp)
    rw [RCLike.re_to_real, show (S 1 : Z →ₗ[ℝ] Z) w₀ = (H : Z →ₗ[ℝ] Z) w₀ by simp [S, hB_sum]]
      at hlow
    nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hw₀_ne)]
  let δ : ℝ := (β - L_lip) / 3; have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  let Λ : ℝ := max 2 (max (β / δ + 1) ((‖B_off‖ / δ + 1) ^ 2))
  have hΛ_gt1 : 1 < Λ := lt_of_lt_of_le one_lt_two (le_max_left _ _)
  have hΛ_pos : 0 < Λ := zero_lt_one.trans hΛ_gt1
  have hβ_div_Λ : β / Λ ≤ δ := by
    have hgt : β / δ < Λ := (lt_add_one _).trans_le ((le_max_left _ _).trans (le_max_right _ _))
    exact (div_le_iff₀ hΛ_pos).mpr (((div_lt_iff₀ hδ_pos).mp hgt).le.trans_eq (mul_comm _ _))
  have hBoff_div_sqrt : (Real.sqrt Λ)⁻¹ * ‖B_off‖ ≤ δ := by
    have hsqrt_ge : ‖B_off‖ / δ + 1 ≤ Real.sqrt Λ :=
      (Real.le_sqrt (by positivity) hΛ_pos.le).mpr ((le_max_right _ _).trans (le_max_right _ _))
    rw [inv_mul_eq_div, div_le_iff₀ (Real.sqrt_pos.mpr hΛ_pos)]
    nlinarith [(div_lt_iff₀ hδ_pos).mp ((lt_add_one _).trans_le hsqrt_ge)]
  have hμΛ_pos : 0 < (hS_symm Λ).eigenvalues hn_eq k_min := by
    refine eigenvalue_pos_of_pos ((hS_symm Λ).hasEigenvalue_eigenvalues hn_eq k_min) fun x hx ↦ ?_
    rw [RCLike.re_to_real, real_inner_comm]
    have hb : |⟪B_off x, x⟫_ℝ| ≤ ‖B_off‖ * ‖x‖ ^ 2 := (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right (B_off.le_opNorm x) (norm_nonneg _)).trans_eq (by ring))
    have hoff : -((Real.sqrt Λ)⁻¹ * ‖B_off‖) * ‖x‖ ^ 2 ≤ ⟪((Real.sqrt Λ)⁻¹ • B_off) x, x⟫_ℝ := by
      rw [smul_apply, real_inner_smul_left]
      linarith [mul_le_mul_of_nonneg_left (abs_le.mp hb).1 (inv_nonneg.mpr (Real.sqrt_nonneg Λ))]
    have hcoeff : δ ≤ (Λ - 1) / Λ * β - L_lip - (Real.sqrt Λ)⁻¹ * ‖B_off‖ := by
      rw [show (Λ - 1) / Λ * β = β - β / Λ by rw [sub_div, div_self hΛ_pos.ne']; ring]
      dsimp [δ] at hβ_div_Λ hBoff_div_sqrt ⊢; linarith
    have hx_sq : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    rw [show ⟪(S Λ : Z →ₗ[ℝ] Z) x, x⟫_ℝ = ((Λ - 1) / Λ * β) * ‖x‖ ^ 2 + ⟪B_diag x, x⟫_ℝ +
      ⟪((Real.sqrt Λ)⁻¹ • B_off) x, x⟫_ℝ by simp [S, inner_add_left, real_inner_smul_left]]
    nlinarith [hBdiag_lb x, mul_pos hδ_pos hx_sq, mul_le_mul_of_nonneg_right hcoeff hx_sq.le]
  let μ_min : ℝ → ℝ := fun lam ↦ (hS_symm lam).eigenvalues hn_eq k_min
  have hμ_cont : ContinuousOn μ_min (Icc 1 Λ) := by
    have hc₁ : ContinuousOn (fun lam : ℝ ↦ (lam - 1) / lam * β) (Icc 1 Λ) :=
      ((continuousOn_id.sub continuousOn_const).div continuousOn_id
        fun lam hlam ↦ by dsimp; linarith [hlam.1]).mul continuousOn_const
    have hc₂ : ContinuousOn (fun lam : ℝ ↦ (Real.sqrt lam)⁻¹) (Icc 1 Λ) :=
      Real.continuous_sqrt.continuousOn.inv₀ fun lam hlam ↦
        (Real.sqrt_pos.mpr (by linarith [hlam.1])).ne'
    have hS_cont : ContinuousOn S (Icc 1 Λ) :=
      ((hc₁.smul continuousOn_const).add continuousOn_const).add (hc₂.smul continuousOn_const)
    rw [Metric.continuousOn_iff]; intro lam₁ hlam₁ ε hε
    obtain ⟨δ_c, hδ_c, hclose⟩ := Metric.continuousOn_iff.mp hS_cont lam₁ hlam₁ ε hε
    refine ⟨δ_c, hδ_c, fun lam₂ hlam₂ hdist ↦ ?_⟩; rw [Real.dist_eq, abs_sub_comm]
    exact ((hS_symm lam₁).abs_eigenvalue_sub_eigenvalue_le_norm (hS_symm lam₂) hn_eq
      k_min).trans_lt (by simpa [dist_eq_norm, norm_sub_rev] using hclose lam₂ hlam₂ hdist)
  obtain ⟨lam, hlam_mem, hμ_zero⟩ :=
    intermediate_value_Icc hΛ_gt1.le hμ_cont ⟨hμ₁_neg.le, hμΛ_pos.le⟩
  have hlam_gt1 : 1 < lam := lt_of_le_of_ne hlam_mem.1 fun h_eq ↦ hμ₁_neg.ne (h_eq ▸ hμ_zero)
  let w_tilde : Z := (hS_symm lam).eigenvectorBasis hn_eq k_min
  have hw_tilde_ne : w_tilde ≠ 0 := fun h0 ↦ by
    have hn1 : ‖w_tilde‖ = 1 := ((hS_symm lam).eigenvectorBasis hn_eq).orthonormal.1 k_min
    rw [h0, norm_zero] at hn1; norm_num at hn1
  have hSw_zero : S lam w_tilde = 0 := by
    have heig := (hS_symm lam).apply_eigenvectorBasis hn_eq k_min
    change S lam w_tilde = (μ_min lam) • w_tilde at heig; rwa [hμ_zero, zero_smul] at heig
  exact ⟨lam, w_tilde, hlam_gt1, hw_tilde_ne, hSw_zero⟩

/-- Spectral saddle instability of `pamStep`: at any critical point `z` (`∇ Φ z = 0`) of a `C²`
bi-smooth objective `Φ z = L z.ofLp.1 z.ofLp.2` with `L_lip < β` failing `IsSecondOrderStationary`,
`fderiv ℝ (pamStep L β hL hβ) z` admits a nonzero real eigenvector with eigenvalue `lam > 1`. -/
theorem exists_real_unstable_eigenvector_pamStep_of_not_secondOrder
    {L : E₁ → E₂ → ℝ} {β L_lip : ℝ} (hL : IsBiSmooth L L_lip) (hβ : L_lip < β)
    (hΦ : ContDiff ℝ 2 (fun z : WithLp 2 (E₁ × E₂) ↦ L z.ofLp.1 z.ofLp.2))
    {z : WithLp 2 (E₁ × E₂)}
    (hcrit : ∇ (fun w : WithLp 2 (E₁ × E₂) ↦ L w.ofLp.1 w.ofLp.2) z = 0)
    (hnot2 : ¬ IsSecondOrderStationary (fun w : WithLp 2 (E₁ × E₂) ↦ L w.ofLp.1 w.ofLp.2) z) :
    ∃ (w : WithLp 2 (E₁ × E₂)) (lam : ℝ),
      w ≠ 0 ∧ fderiv ℝ (pamStep L β hL hβ) z w = lam • w ∧ 1 < lam := by
  obtain ⟨hMJ_eq_N, hM_inj⟩ := pamStep_linearization_eq hL hβ hΦ hcrit
  let Z := WithLp 2 (E₁ × E₂); let Φ : Z → ℝ := fun w ↦ L w.ofLp.1 w.ofLp.2
  let H : Z →L[ℝ] Z := TauCeti.hessianOperator Φ z
  let fstL := WithLp.fstL 2 ℝ E₁ E₂; let sndL := WithLp.sndL 2 ℝ E₁ E₂
  let toLpE := (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.toContinuousLinearMap
  let H₁₁ := fstL ∘L H ∘L inlLp; let H₁₂ := fstL ∘L H ∘L inrLp
  let H₂₁ := sndL ∘L H ∘L inlLp; let H₂₂ := sndL ∘L H ∘L inrLp
  let B_diag : Z →L[ℝ] Z := toLpE ∘L ((H₁₁ ∘L fstL).prod (H₂₂ ∘L sndL))
  let B_off : Z →L[ℝ] Z := toLpE ∘L ((H₁₂ ∘L sndL).prod (H₂₁ ∘L fstL))
  have hB_sum : B_diag + B_off = H := by
    ext x; apply WithLp.ofLp_injective 2; ext
    · change H₁₁ x.fst + H₁₂ x.snd = fstL (H x)
      (conv_rhs => rw [← decomp_inlLp_inrLp x]); rw [map_add, map_add]; rfl
    · change H₂₂ x.snd + H₂₁ x.fst = sndL (H x)
      rw [add_comm]; (conv_rhs => rw [← decomp_inlLp_inrLp x]); rw [map_add, map_add]; rfl
  have hH_symm : (H : Z →ₗ[ℝ] Z).IsSymmetric :=
    (hΦ.contDiffAt (x := z)).isSelfAdjoint_hessianOperator.isSymmetric
  have hBdiag_symm : (B_diag : Z →ₗ[ℝ] Z).IsSymmetric := fun x y ↦ by
    have h1 := hH_symm (inlLp x.fst) (inlLp y.fst); have h2 := hH_symm (inrLp x.snd) (inrLp y.snd)
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply] at h1 h2
    simp only [inlLp_apply, inrLp_apply, WithLp.ofLp_toLp, inner_zero_left, inner_zero_right,
      add_zero, zero_add] at h1 h2
    change ⟪B_diag x, y⟫_ℝ = ⟪x, B_diag y⟫_ℝ
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]; exact congrArg₂ (· + ·) h1 h2
  have hBoff_symm : (B_off : Z →ₗ[ℝ] Z).IsSymmetric :=
    (eq_sub_of_add_eq' hB_sum) ▸ hH_symm.sub hBdiag_symm
  have hBdiag_lb : ∀ x : Z, -L_lip * ‖x‖ ^ 2 ≤ ⟪B_diag x, x⟫_ℝ := fun x ↦ by
    have hnorm_sq : ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 = ‖x‖ ^ 2 := by
      simp only [← real_inner_self_eq_norm_sq]; exact (WithLp.prod_inner_apply x x).symm
    have h1 : |⟪H₁₁ x.fst, x.fst⟫_ℝ| ≤ L_lip * ‖x.fst‖ ^ 2 :=
      (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right
        (norm_hessian_block₁₁_le hL hΦ z x.fst) (norm_nonneg _)).trans_eq (by ring))
    have h2 : |⟪H₂₂ x.snd, x.snd⟫_ℝ| ≤ L_lip * ‖x.snd‖ ^ 2 :=
      (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right
        (norm_hessian_block₂₂_le hL hΦ z x.snd) (norm_nonneg _)).trans_eq (by ring))
    rw [WithLp.prod_inner_apply, ← hnorm_sq]
    change -L_lip * (‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2) ≤ ⟪H₁₁ x.fst, x.fst⟫_ℝ + ⟪H₂₂ x.snd, x.snd⟫_ℝ
    linarith [(abs_le.mp h1).1, (abs_le.mp h2).1]
  rw [isSecondOrderStationary_iff, not_and_or, not_forall] at hnot2
  obtain ⟨w₀, hw₀_neg⟩ := hnot2.resolve_left (not_not.mpr hcrit)
  obtain ⟨lam, w_tilde, hlam_gt1, hw_tilde_ne, hSw_zero⟩ :=
    exists_gt_one_ker_pencil hβ hB_sum hBdiag_symm hBoff_symm hBdiag_lb (not_le.mp hw₀_neg)
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam_gt1
  have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
  let s : ℝ := (Real.sqrt lam)⁻¹; let w : Z := toLpE (s • w_tilde.fst, w_tilde.snd)
  have hw_snd : w.snd = w_tilde.snd := rfl
  have hw_ne : w ≠ 0 := fun hw0 ↦ hw_tilde_ne (by
    have hfst0 : w_tilde.fst = 0 :=
      (smul_eq_zero.mp (congrArg WithLp.fst hw0)).resolve_left (inv_ne_zero hsqrt_pos.ne')
    have hsnd0 : w_tilde.snd = 0 := hw_snd.symm.trans (congrArg WithLp.snd hw0)
    rw [← decomp_inlLp_inrLp w_tilde, hfst0, hsnd0, map_zero, map_zero, add_zero])
  have hlamM_eq_N : lam • pamLinM β H w = pamLinN β H w := by
    have hS1 : ((lam - 1) / lam * β) • w_tilde.fst + H₁₁ w_tilde.fst + s • H₁₂ w_tilde.snd = 0 := by
      have h := congrArg fstL hSw_zero
      rw [add_apply, add_apply, smul_apply, smul_apply, ContinuousLinearMap.id_apply, map_add,
        map_add, map_smul, map_smul, map_zero] at h; exact h
    have hS2 : H₂₂ w_tilde.snd + ((lam - 1) / lam * β) • w_tilde.snd + s • H₂₁ w_tilde.fst = 0 := by
      have h := congrArg sndL hSw_zero
      rw [add_apply, add_apply, smul_apply, smul_apply, ContinuousLinearMap.id_apply, map_add,
        map_add, map_smul, map_smul, map_zero] at h
      change ((lam - 1) / lam * β) • w_tilde.snd + H₂₂ w_tilde.snd + s • H₂₁ w_tilde.fst = 0 at h
      rw [← h]; abel
    have hw_tilde_fst : w_tilde.fst = Real.sqrt lam • w.fst := by
      change w_tilde.fst = Real.sqrt lam • (s • w_tilde.fst)
      rw [smul_smul, mul_inv_cancel₀ hsqrt_pos.ne', one_smul]
    apply WithLp.ofLp_injective 2; ext
    · change lam • (β • w.fst + H₁₁ w.fst) = β • w.fst - H₁₂ w.snd
      have hscale := congrArg (Real.sqrt lam • ·) hS1
      simp only [smul_add, smul_zero, hw_tilde_fst, map_smul, smul_smul] at hscale
      have hc1 : Real.sqrt lam * (((lam - 1) / lam * β) * Real.sqrt lam) = (lam - 1) * β := by
        rw [show Real.sqrt lam * (((lam - 1) / lam * β) * Real.sqrt lam) =
          (Real.sqrt lam * Real.sqrt lam) * ((lam - 1) / lam * β) by ring,
          Real.mul_self_sqrt hlam_pos.le]; field_simp [hlam_pos.ne']
      rw [hc1, Real.mul_self_sqrt hlam_pos.le, mul_inv_cancel₀ hsqrt_pos.ne', one_smul,
        sub_mul, sub_smul, one_mul] at hscale
      exact eq_sub_iff_add_eq.mpr (eq_of_sub_eq_zero (by
        rw [hw_snd]; simp only [smul_add, smul_smul]; rw [← hscale]; abel))
    · change lam • (H₂₁ w.fst + β • w.snd + H₂₂ w.snd) = β • w.snd
      have hscale := congrArg (lam • ·) hS2
      simp only [smul_add, smul_zero, smul_smul] at hscale
      have hc1 : lam * ((lam - 1) / lam * β) = (lam - 1) * β := by field_simp [hlam_pos.ne']
      have hc2 : (lam * s) • H₂₁ w_tilde.fst = lam • H₂₁ w.fst := by
        change (lam * s) • H₂₁ w_tilde.fst = lam • H₂₁ (s • w_tilde.fst); rw [map_smul, smul_smul]
      rw [hc1, hc2, sub_mul, sub_smul, one_mul] at hscale
      exact eq_of_sub_eq_zero (by
        rw [hw_snd]; simp only [smul_add, smul_smul]; rw [← hscale]; abel)
  exact ⟨w, lam, hw_ne, hM_inj (by rw [hMJ_eq_N w, ← hlamM_eq_N, map_smul]), hlam_gt1⟩
end FiniteDimensionalSpectral

end Papers.arxiv_2405_02154
end
