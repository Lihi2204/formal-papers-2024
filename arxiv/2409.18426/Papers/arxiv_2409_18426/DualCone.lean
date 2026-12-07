module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youngsik Hwang, Dong-Young Lim, "Dual Cone
   Gradient Descent for Training Physics-Informed Neural Networks", arXiv:2409.18426 (v2),
   https://arxiv.org/abs/2409.18426. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.Calculus.Gradient

/-!
# Dual Cone Region, Orthogonal Projections, and PINN Loss Formulation

This module formalizes the geometric dual cone analysis, orthogonal projection cone, Pareto
optimality and stationarity definitions, and the three Dual Cone Gradient Descent (DCGD) update
directions for Physics-Informed Neural Networks (PINNs) over complete real inner product spaces.

## Main declarations

- **PINN loss formulation**: `pinnMeanSqLoss`, `pinnTotalLoss`, `pinnMeanSqLoss_nonneg`,
  `differentiableAt_pinnMeanSqLoss`, `gradient_pinnMeanSqLoss`, `gradient_pinnTotalLoss`,
  `gradient_pinnTotalLoss_unit`.
- **Dual cone and gradient ray cone**: `dualCone`, `gradRayCone`, `mem_dualCone_iff`,
  `mem_gradRayCone_iff`, `mem_dualCone_gradRayCone_iff`, `dualCone_gradRayCone_eq_innerDual_pair`.
- **Conflicting gradients and Dual Cone Region Criterion**: `AreConflicting`,
  `areConflicting_iff_pi_div_two_lt_angle`, `add_mem_dualCone_gradRayCone_iff`,
  `dual_cone_region_criterion`.
- **Orthogonal complement projection and conic region**: `perpProj`, `perpProj_eq_sub`,
  `perpProj_add_left`, `inner_perpProj_self`, `inner_perpProj_left`, `norm_sq_perpProj`,
  `inner_perpProj_other`, `subConeG`, `subConeG_subset_dualCone`,
  `gradient_subConeG_subset_dualCone`.
- **Pareto optimality and stationarity**: `biObj`, `IsParetoOptimal`, `isParetoOptimal_iff`,
  `IsParetoStationary`, `isParetoStationary_iff_isParetoCritical`,
  `IsParetoOptimal.isParetoStationary`, `isParetoStationary_of_angle_eq_pi`,
  `isParetoStationary_of_grad_eq_zero`, `isParetoStationary_of_grad_add_eq_zero`.
- **DCGD update directions**: `dcgdProjDir`, `dcgdAvgDir`, `dcgdBisector`, `dcgdCenterDir`,
  `dcgdProjDir_mem_dualCone`, `dcgdAvgDir_mem_dualCone`, `dcgdCenterDir_mem_dualCone`,
  `dcgdCenterDir_mem_subConeG`, `dcgdCenterDir_mem_subConeG_iff`.
- **Sharpness counterexamples and PINN witness**: `exists_dcgdCenterDir_notMem_subConeG`,
  `not_forall_le_and_le_of_refl`, and a 2D Euclidean PINN witness with conflicting gradients.

## Source correspondence

Anchored to `main_neurips.tex` (arXiv:2409.18426v2):

- Section 2: `pinnMeanSqLoss`, `pinnTotalLoss`,
  `gradient_pinnTotalLoss_unit`.
- Section 3: `AreConflicting`,
  `areConflicting_iff_pi_div_two_lt_angle`.
- Section 4.1: `dualCone`, `gradRayCone`, `add_mem_dualCone_gradRayCone_iff`,
  `dual_cone_region_criterion`, `perpProj`, `subConeG`, `subConeG_subset_dualCone`.
- Section 4.2: `biObj`, `IsParetoOptimal`, `IsParetoStationary`,
  `isParetoStationary_iff_isParetoCritical`, `isParetoStationary_of_angle_eq_pi`.
- Section 4.3 and Appendix E: `dcgdProjDir`, `dcgdAvgDir`,
  `dcgdBisector`, `dcgdCenterDir`, `dcgdProjDir_mem_dualCone`, `dcgdAvgDir_mem_dualCone`,
  `dcgdCenterDir_mem_dualCone`, `dcgdCenterDir_mem_subConeG`.

## Formalization Notes

- In `main_neurips.tex` (`\label{def:pareto}`, Sec. 4.2), the
  displayed definition of Pareto optimality omits the requirement that at least one inequality be
  strict (`\mathcal{L}_r(\theta') < \mathcal{L}_r(\theta)` or
  `\mathcal{L}_b(\theta') < \mathcal{L}_b(\theta)`), making the literal condition vacuous at
  `\theta' = \theta` (`not_forall_le_and_le_of_refl`). We formalize the standard definition via
  `Multiobjective.IsEfficient Set.univ`.
- In `\label{prop: DCGD(center)}` (Sec. 4.3), the claim that `g_t^{\mathrm{dual}} \in \mathbf{G}_t`
  fails when the two gradients are nonzero and positively collinear (`angle gR gB = 0`), where
  `\mathbf{G}_t = \{0\}` while `dcgdCenterDir gR gB = gR + gB \neq 0`
  (`exists_dcgdCenterDir_notMem_subConeG`). Adding `angle gR gB ≠ 0` yields an exact equivalence
  (`dcgdCenterDir_mem_subConeG_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2409_18426

open scoped RealInnerProductSpace Gradient

/-! ### PINN empirical MSE losses and gradient decomposition -/

section PinnLoss

/-- Empirical mean-squared PINN loss over finite sample points `pts : ι → X`, residual operator
`res`, parameterized ansatz `u`, and parameter vector `θ : Θ`. -/
noncomputable def pinnMeanSqLoss {ι X Θ : Type*} [Fintype ι]
    (pts : ι → X) (res : (Θ → X → ℝ) → Θ → X → ℝ) (u : Θ → X → ℝ) (θ : Θ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (res u θ (pts i)) ^ 2

/-- Definitional equality for `pinnMeanSqLoss`. -/
theorem pinnMeanSqLoss_def {ι X Θ : Type*} [Fintype ι]
    (pts : ι → X) (res : (Θ → X → ℝ) → Θ → X → ℝ) (u : Θ → X → ℝ) (θ : Θ) :
    pinnMeanSqLoss pts res u θ =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (res u θ (pts i)) ^ 2 := rfl

/-- Evaluation lemma for `pinnMeanSqLoss`. -/
@[simp, grind =]
theorem pinnMeanSqLoss_apply {ι X Θ : Type*} [Fintype ι]
    (pts : ι → X) (res : (Θ → X → ℝ) → Θ → X → ℝ) (u : Θ → X → ℝ) (θ : Θ) :
    pinnMeanSqLoss pts res u θ =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (res u θ (pts i)) ^ 2 := rfl

/-- Every empirical mean-squared PINN loss is nonnegative. -/
theorem pinnMeanSqLoss_nonneg {ι X Θ : Type*} [Fintype ι]
    (pts : ι → X) (res : (Θ → X → ℝ) → Θ → X → ℝ) (u : Θ → X → ℝ) (θ : Θ) :
    0 ≤ pinnMeanSqLoss pts res u θ := by
  rw [pinnMeanSqLoss_apply]
  positivity

/-- Weighted total PINN loss combining residual loss `lossR` and boundary loss `lossB`. -/
noncomputable def pinnTotalLoss {Θ : Type*} (wR wB : ℝ) (lossR lossB : Θ → ℝ) (θ : Θ) : ℝ :=
  wR * lossR θ + wB * lossB θ

/-- Definitional equality for `pinnTotalLoss`. -/
theorem pinnTotalLoss_def {Θ : Type*} (wR wB : ℝ) (lossR lossB : Θ → ℝ) (θ : Θ) :
    pinnTotalLoss wR wB lossR lossB θ = wR * lossR θ + wB * lossB θ := rfl

/-- Evaluation lemma for `pinnTotalLoss`. -/
@[simp, grind =]
theorem pinnTotalLoss_apply {Θ : Type*} (wR wB : ℝ) (lossR lossB : Θ → ℝ) (θ : Θ) :
    pinnTotalLoss wR wB lossR lossB θ = wR * lossR θ + wB * lossB θ := rfl

/-- Nonnegativity of `pinnTotalLoss` for nonnegative weights and component losses. -/
theorem pinnTotalLoss_nonneg {Θ : Type*} {wR wB : ℝ} {lossR lossB : Θ → ℝ} {θ : Θ}
    (hwR : 0 ≤ wR) (hwB : 0 ≤ wB) (hR : 0 ≤ lossR θ) (hB : 0 ≤ lossB θ) :
    0 ≤ pinnTotalLoss wR wB lossR lossB θ := by
  rw [pinnTotalLoss_apply]
  positivity

/-- Unit-weighted `pinnTotalLoss` coincides pointwise with `lossR + lossB`. -/
theorem pinnTotalLoss_unit_eq_add {Θ : Type*} (lossR lossB : Θ → ℝ) :
    pinnTotalLoss 1 1 lossR lossB = lossR + lossB := by
  ext θ
  simp [pinnTotalLoss_apply]

/-- Differentiability of `pinnMeanSqLoss` when every pointwise residual is differentiable at `θ`. -/
theorem differentiableAt_pinnMeanSqLoss {ι X Θ : Type*} [Fintype ι]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {pts : ι → X} {res : (Θ → X → ℝ) → Θ → X → ℝ} {u : Θ → X → ℝ} {θ : Θ}
    (hres : ∀ i : ι, DifferentiableAt ℝ (fun θ' ↦ res u θ' (pts i)) θ) :
    DifferentiableAt ℝ (pinnMeanSqLoss pts res u) θ := by
  have hsum : DifferentiableAt ℝ (fun θ' ↦ ∑ i : ι, (res u θ' (pts i)) ^ 2) θ :=
    DifferentiableAt.fun_sum fun i _ ↦ (hres i).pow 2
  change DifferentiableAt ℝ (fun θ' ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (res u θ' (pts i)) ^ 2) θ
  exact hsum.const_mul _

/-- Gradient formula for `pinnMeanSqLoss` when every pointwise residual is differentiable at `θ`. -/
theorem gradient_pinnMeanSqLoss {ι X E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {pts : ι → X} {res : (E → X → ℝ) → E → X → ℝ} {u : E → X → ℝ} {θ : E}
    (hres : ∀ i : ι, DifferentiableAt ℝ (fun θ' ↦ res u θ' (pts i)) θ) :
    ∇ (pinnMeanSqLoss pts res u) θ =
      (2 * (Fintype.card ι : ℝ)⁻¹) •
        ∑ i : ι, res u θ (pts i) • ∇ (fun θ' ↦ res u θ' (pts i)) θ := by
  have hhas : HasFDerivAt (pinnMeanSqLoss pts res u)
      ((Fintype.card ι : ℝ)⁻¹ •
        ∑ i : ι, (2 * res u θ (pts i)) •
          fderiv ℝ (fun θ' ↦ res u θ' (pts i)) θ) θ := by
    have hsum : HasFDerivAt (fun θ' ↦ ∑ i : ι, (res u θ' (pts i)) ^ 2)
        (∑ i : ι, (2 * res u θ (pts i)) • fderiv ℝ (fun θ' ↦ res u θ' (pts i)) θ) θ := by
      refine HasFDerivAt.fun_sum fun i _ ↦ ?_
      refine ((hres i).hasFDerivAt.pow 2).congr_fderiv ?_
      ext v
      simp [mul_assoc]
    change HasFDerivAt (fun θ' ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (res u θ' (pts i)) ^ 2) _ θ
    simpa [smul_eq_mul] using hsum.const_mul (Fintype.card ι : ℝ)⁻¹
  have hdual : (InnerProductSpace.toDual ℝ E).symm
      ((Fintype.card ι : ℝ)⁻¹ •
        ∑ i : ι, (2 * res u θ (pts i)) • fderiv ℝ (fun θ' ↦ res u θ' (pts i)) θ) =
      (2 * (Fintype.card ι : ℝ)⁻¹) •
        ∑ i : ι, res u θ (pts i) • ∇ (fun θ' ↦ res u θ' (pts i)) θ := by
    simp only [map_smul, map_sum, gradient]
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, smul_smul]
    congr 1
    ring
  rw [gradient, hhas.fderiv, hdual]

/-- Differentiability of `pinnTotalLoss` at `θ` when both component losses are differentiable. -/
theorem differentiableAt_pinnTotalLoss {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {wR wB : ℝ} {lossR lossB : Θ → ℝ} {θ : Θ}
    (hR : DifferentiableAt ℝ lossR θ) (hB : DifferentiableAt ℝ lossB θ) :
    DifferentiableAt ℝ (pinnTotalLoss wR wB lossR lossB) θ :=
  (hR.const_mul wR).add (hB.const_mul wB)

/-- Gradient linearity for `pinnTotalLoss`: `∇ (wR * lossR + wB * lossB) θ = wR • ∇ lossR θ +
wB • ∇ lossB θ`. -/
theorem gradient_pinnTotalLoss {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {wR wB : ℝ} {lossR lossB : E → ℝ} {θ : E}
    (hR : DifferentiableAt ℝ lossR θ) (hB : DifferentiableAt ℝ lossB θ) :
    ∇ (pinnTotalLoss wR wB lossR lossB) θ = wR • ∇ lossR θ + wB • ∇ lossB θ := by
  have hfun : pinnTotalLoss wR wB lossR lossB = wR • lossR + wB • lossB := by
    ext x
    simp [pinnTotalLoss_apply]
  rw [hfun, TauCeti.gradient_add (hR.const_smul wR) (hB.const_smul wB),
    TauCeti.gradient_const_smul, TauCeti.gradient_const_smul]
  simp

/-- Gradient additivity for unit-weighted `pinnTotalLoss 1 1 lossR lossB`. -/
theorem gradient_pinnTotalLoss_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {lossR lossB : E → ℝ} {θ : E}
    (hR : DifferentiableAt ℝ lossR θ) (hB : DifferentiableAt ℝ lossB θ) :
    ∇ (pinnTotalLoss 1 1 lossR lossB) θ = ∇ lossR θ + ∇ lossB θ := by
  rw [gradient_pinnTotalLoss hR hB, one_smul, one_smul]

end PinnLoss

/-! ### Dual cone and gradient ray cone -/

section RayCone

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- The cone generated by nonnegative rays along two vectors `g₁, g₂ : E`. -/
def gradRayCone (g₁ g₂ : E) : Set E :=
  {v | ∃ c : ℝ, 0 ≤ c ∧ (v = c • g₁ ∨ v = c • g₂)}

/-- Definitional equality for `gradRayCone`. -/
theorem gradRayCone_def (g₁ g₂ : E) :
    gradRayCone g₁ g₂ = {v | ∃ c : ℝ, 0 ≤ c ∧ (v = c • g₁ ∨ v = c • g₂)} := rfl

/-- Membership characterization for `gradRayCone`. -/
@[simp, grind =]
theorem mem_gradRayCone_iff {g₁ g₂ v : E} :
    v ∈ gradRayCone g₁ g₂ ↔ ∃ c : ℝ, 0 ≤ c ∧ (v = c • g₁ ∨ v = c • g₂) := Iff.rfl

/-- The first generator belongs to `gradRayCone g₁ g₂`. -/
theorem left_mem_gradRayCone (g₁ g₂ : E) : g₁ ∈ gradRayCone g₁ g₂ :=
  ⟨1, zero_le_one, Or.inl (one_smul ℝ g₁).symm⟩

/-- The second generator belongs to `gradRayCone g₁ g₂`. -/
theorem right_mem_gradRayCone (g₁ g₂ : E) : g₂ ∈ gradRayCone g₁ g₂ :=
  ⟨1, zero_le_one, Or.inr (one_smul ℝ g₂).symm⟩

end RayCone

section DualCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The dual cone `K^* = {v | ∀ x ∈ K, 0 ≤ ⟪x, v⟫}` of a set `K ⊆ E`, bundled as
`ProperCone ℝ E`. -/
noncomputable def dualCone (K : Set E) : ProperCone ℝ E :=
  ProperCone.innerDual K

/-- Definitional equality for `dualCone`. -/
theorem dualCone_def (K : Set E) : dualCone K = ProperCone.innerDual K := rfl

/-- Membership characterization for `dualCone`. -/
@[simp, grind =]
theorem mem_dualCone_iff {K : Set E} {v : E} :
    v ∈ dualCone K ↔ ∀ x ∈ K, 0 ≤ ⟪x, v⟫ :=
  ProperCone.mem_innerDual

/-- Dual cone membership for `gradRayCone g₁ g₂` reduces to nonnegativity of the inner products
with `g₁` and `g₂`. -/
theorem mem_dualCone_gradRayCone_iff {g₁ g₂ v : E} :
    v ∈ dualCone (gradRayCone g₁ g₂) ↔ 0 ≤ ⟪v, g₁⟫ ∧ 0 ≤ ⟪v, g₂⟫ := by
  rw [mem_dualCone_iff]
  constructor
  · intro hv
    exact ⟨by rw [real_inner_comm]; exact hv g₁ (left_mem_gradRayCone g₁ g₂),
      by rw [real_inner_comm]; exact hv g₂ (right_mem_gradRayCone g₁ g₂)⟩
  · rintro ⟨h₁, h₂⟩ x ⟨c, hc, rfl | rfl⟩
    · rw [real_inner_smul_left, real_inner_comm]
      exact mul_nonneg hc h₁
    · rw [real_inner_smul_left, real_inner_comm]
      exact mul_nonneg hc h₂

/-- The dual cone of the ray cone `gradRayCone g₁ g₂` equals the Mathlib inner dual of
`{g₁, g₂}`. -/
theorem dualCone_gradRayCone_eq_innerDual_pair (g₁ g₂ : E) :
    dualCone (gradRayCone g₁ g₂) = ProperCone.innerDual {g₁, g₂} := by
  ext v
  rw [mem_dualCone_gradRayCone_iff, ProperCone.mem_innerDual]
  simp [real_inner_comm]

end DualCone

/-! ### Conflicting gradients and Dual Cone Region Criterion -/

section Conflicting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two vectors `gR, gB : E` are conflicting if `⟪gR, gB⟫ < 0`. -/
def AreConflicting (gR gB : E) : Prop := ⟪gR, gB⟫ < 0

/-- Definitional equality for `AreConflicting`. -/
theorem areConflicting_def (gR gB : E) : AreConflicting gR gB = (⟪gR, gB⟫ < 0) := rfl

/-- Characterization of `AreConflicting`. -/
@[simp, grind =]
theorem areConflicting_iff {gR gB : E} : AreConflicting gR gB ↔ ⟪gR, gB⟫ < 0 := Iff.rfl

/-- Symmetry of `AreConflicting`. -/
theorem areConflicting_symm {gR gB : E} : AreConflicting gR gB ↔ AreConflicting gB gR := by
  simp only [areConflicting_iff, real_inner_comm]

/-- Two vectors conflict if and only if the unoriented angle between them exceeds `π / 2`. -/
theorem areConflicting_iff_pi_div_two_lt_angle {gR gB : E} :
    AreConflicting gR gB ↔ Real.pi / 2 < InnerProductGeometry.angle gR gB :=
  InnerProductGeometry.inner_neg_iff_pi_div_two_lt_angle

end Conflicting

section DualConeRegion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Vector-level Dual Cone Region Criterion: `gR + gB` lies in the dual cone of
`gradRayCone gR gB` if and only if either `0 ≤ ⟪gB, gR⟫` or `⟪gB, gR⟫ < 0` with
`-cos φ ≤ ‖gR‖ / ‖gB‖ ≤ -1 / cos φ`, where `φ` is the angle between `gR` and `gB`. -/
theorem add_mem_dualCone_gradRayCone_iff (gR gB : E) :
    gR + gB ∈ dualCone (gradRayCone gR gB) ↔
      0 ≤ ⟪gB, gR⟫ ∨
        (⟪gB, gR⟫ < 0 ∧
          -Real.cos (InnerProductGeometry.angle gR gB) ≤ ‖gR‖ / ‖gB‖ ∧
          ‖gR‖ / ‖gB‖ ≤ -1 / Real.cos (InnerProductGeometry.angle gR gB)) := by
  rw [mem_dualCone_gradRayCone_iff]
  have h1 : ⟪gR + gB, gR⟫ = ‖gR‖ ^ 2 + ⟪gB, gR⟫ := by
    rw [inner_add_left, real_inner_self_eq_norm_sq]
  have h2 : ⟪gR + gB, gB⟫ = ⟪gB, gR⟫ + ‖gB‖ ^ 2 := by
    rw [inner_add_left, real_inner_self_eq_norm_sq, real_inner_comm]
  rw [h1, h2]
  by_cases hnonneg : 0 ≤ ⟪gB, gR⟫
  · constructor
    · intro _; exact Or.inl hnonneg
    · intro _; exact ⟨by positivity, by positivity⟩
  · have hneg : ⟪gB, gR⟫ < 0 := lt_of_not_ge hnonneg
    have hgR : gR ≠ 0 := by rintro rfl; simp at hneg
    have hgB : gB ≠ 0 := by rintro rfl; simp at hneg
    have hnR : 0 < ‖gR‖ := norm_pos_iff.mpr hgR
    have hnB : 0 < ‖gB‖ := norm_pos_iff.mpr hgB
    set φ := InnerProductGeometry.angle gR gB
    have hcos_mul : Real.cos φ * (‖gR‖ * ‖gB‖) = ⟪gB, gR⟫ := by
      rw [InnerProductGeometry.cos_angle_mul_norm_mul_norm, real_inner_comm]
    have hcos_neg : Real.cos φ < 0 := by
      nlinarith [mul_pos hnR hnB]
    have hnegcos_pos : 0 < -Real.cos φ := neg_pos.mpr hcos_neg
    have hR1 : 0 ≤ ‖gR‖ ^ 2 + ⟪gB, gR⟫ ↔ -Real.cos φ ≤ ‖gR‖ / ‖gB‖ := by
      rw [← hcos_mul, le_div_iff₀ hnB]
      constructor <;> intro h
      · exact le_of_mul_le_mul_left (by nlinarith : ‖gR‖ * (-Real.cos φ * ‖gB‖) ≤ ‖gR‖ * ‖gR‖) hnR
      · have h' : ‖gR‖ * (-Real.cos φ * ‖gB‖) ≤ ‖gR‖ * ‖gR‖ :=
          mul_le_mul_of_nonneg_left h hnR.le
        linarith
    have hR2 : 0 ≤ ⟪gB, gR⟫ + ‖gB‖ ^ 2 ↔ ‖gR‖ / ‖gB‖ ≤ -1 / Real.cos φ := by
      rw [← hcos_mul]
      have hdiv : -1 / Real.cos φ = 1 / (-Real.cos φ) := by ring
      rw [hdiv, div_le_div_iff₀ hnB hnegcos_pos]
      constructor <;> intro h <;> nlinarith
    simp only [hnonneg, false_or, hneg, true_and, hR1, hR2]

/-- Gradient-level Dual Cone Region Criterion for differentiable objectives `L_r` and `L_b`. -/
theorem dual_cone_region_criterion {L_r L_b : E → ℝ} {θ : E}
    (hr : DifferentiableAt ℝ L_r θ) (hb : DifferentiableAt ℝ L_b θ) :
    ∇ (L_r + L_b) θ ∈ dualCone (gradRayCone (∇ L_r θ) (∇ L_b θ)) ↔
      0 ≤ ⟪∇ L_b θ, ∇ L_r θ⟫ ∨
        (⟪∇ L_b θ, ∇ L_r θ⟫ < 0 ∧
          -Real.cos (InnerProductGeometry.angle (∇ L_r θ) (∇ L_b θ)) ≤
            ‖∇ L_r θ‖ / ‖∇ L_b θ‖ ∧
          ‖∇ L_r θ‖ / ‖∇ L_b θ‖ ≤
            -1 / Real.cos (InnerProductGeometry.angle (∇ L_r θ) (∇ L_b θ))) := by
  rw [TauCeti.gradient_add hr hb]
  exact add_mem_dualCone_gradRayCone_iff (∇ L_r θ) (∇ L_b θ)

/-- Dual Cone Region Criterion formulated directly in terms of `pinnTotalLoss 1 1 L_r L_b`. -/
theorem dual_cone_region_criterion_pinnTotalLoss {L_r L_b : E → ℝ} {θ : E}
    (hr : DifferentiableAt ℝ L_r θ) (hb : DifferentiableAt ℝ L_b θ) :
    ∇ (pinnTotalLoss 1 1 L_r L_b) θ ∈ dualCone (gradRayCone (∇ L_r θ) (∇ L_b θ)) ↔
      0 ≤ ⟪∇ L_b θ, ∇ L_r θ⟫ ∨
        (⟪∇ L_b θ, ∇ L_r θ⟫ < 0 ∧
          -Real.cos (InnerProductGeometry.angle (∇ L_r θ) (∇ L_b θ)) ≤
            ‖∇ L_r θ‖ / ‖∇ L_b θ‖ ∧
          ‖∇ L_r θ‖ / ‖∇ L_b θ‖ ≤
            -1 / Real.cos (InnerProductGeometry.angle (∇ L_r θ) (∇ L_b θ))) := by
  rw [gradient_pinnTotalLoss_unit hr hb]
  exact add_mem_dualCone_gradRayCone_iff (∇ L_r θ) (∇ L_b θ)

end DualConeRegion

/-! ### Orthogonal complement projections and the conic region `subConeG` -/

section PerpProjAndSubConeG

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Orthogonal projection of `v` onto the orthogonal complement `(ℝ ∙ u)ᗮ`. -/
noncomputable def perpProj (u v : E) : E :=
  (ℝ ∙ u)ᗮ.starProjection v

/-- Definitional equality for `perpProj`. -/
theorem perpProj_def (u v : E) : perpProj u v = (ℝ ∙ u)ᗮ.starProjection v := rfl

/-- Explicit orthogonal projection subtraction formula, valid for all `u, v : E` including
`u = 0`. -/
theorem perpProj_eq_sub (u v : E) : perpProj u v = v - (⟪v, u⟫ / ‖u‖ ^ 2) • u := by
  rw [perpProj, Submodule.starProjection_orthogonal_val, Submodule.starProjection_singleton,
    real_inner_comm]
  simp only [RCLike.ofReal_real_eq_id, id_eq]

/-- `perpProj u` maps `u` to `0`. -/
@[simp]
theorem perpProj_self (u : E) : perpProj u u = 0 := by
  rw [perpProj, Submodule.starProjection_orthogonalComplement_singleton_eq_zero]

/-- `perpProj 0` is the identity map. -/
@[simp]
theorem perpProj_zero_left (v : E) : perpProj 0 v = v := by
  simp [perpProj_eq_sub]

/-- `perpProj u` maps `0` to `0`. -/
@[simp]
theorem perpProj_zero_right (u : E) : perpProj u 0 = 0 := by
  simp [perpProj]

/-- Linearity of `perpProj u` in its second argument. -/
theorem perpProj_add (u v w : E) : perpProj u (v + w) = perpProj u v + perpProj u w := by
  simp [perpProj, map_add]

/-- Homogeneity of `perpProj u` in its second argument. -/
theorem perpProj_smul (u : E) (c : ℝ) (v : E) : perpProj u (c • v) = c • perpProj u v := by
  simp [perpProj, map_smul]

/-- Projecting `g₁ + g₂` onto `(ℝ ∙ g₁)ᗮ` coincides with projecting `g₂` onto `(ℝ ∙ g₁)ᗮ`. -/
@[simp]
theorem perpProj_add_left (g₁ g₂ : E) : perpProj g₁ (g₁ + g₂) = perpProj g₁ g₂ := by
  rw [perpProj_add, perpProj_self, zero_add]

/-- Projecting `g₁ + g₂` onto `(ℝ ∙ g₂)ᗮ` coincides with projecting `g₁` onto `(ℝ ∙ g₂)ᗮ`. -/
@[simp]
theorem perpProj_add_right (g₁ g₂ : E) : perpProj g₂ (g₁ + g₂) = perpProj g₂ g₁ := by
  rw [perpProj_add, perpProj_self, add_zero]

/-- `perpProj u v` is orthogonal to `u`. -/
@[simp]
theorem inner_perpProj_self (u v : E) : ⟪perpProj u v, u⟫ = 0 := by
  have hmem : perpProj u v ∈ (ℝ ∙ u)ᗮ := Submodule.starProjection_apply_mem _ v
  rw [real_inner_comm]
  exact hmem u (Submodule.mem_span_singleton_self u)

/-- Inner product of `perpProj u v` with `v` equals `‖perpProj u v‖ ^ 2`. -/
theorem inner_perpProj_left (u v : E) : ⟪perpProj u v, v⟫ = ‖perpProj u v‖ ^ 2 := by
  have hv : v = perpProj u v + (⟪v, u⟫ / ‖u‖ ^ 2) • u := by
    rw [perpProj_eq_sub, sub_add_cancel]
  conv_lhs => rhs; rw [hv]
  rw [inner_add_right, real_inner_smul_right, inner_perpProj_self, mul_zero, add_zero,
    real_inner_self_eq_norm_sq]

/-- Pythagorean squared-norm formula for `perpProj u v`. -/
theorem norm_sq_perpProj (u v : E) : ‖perpProj u v‖ ^ 2 = ‖v‖ ^ 2 - ⟪v, u⟫ ^ 2 / ‖u‖ ^ 2 := by
  by_cases hu : u = 0
  · subst hu; simp
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  rw [perpProj_eq_sub, norm_sub_pow_two_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  field_simp
  ring

/-- `perpProj u (u + v)` has nonnegative inner product with `v`. -/
theorem inner_perpProj_other (u v : E) : 0 ≤ ⟪perpProj u (u + v), v⟫ := by
  rw [perpProj_add_left, inner_perpProj_left]
  positivity

/-- The conic region `G` spanned by nonnegative combinations of `perpProj gR (gR + gB)` and
`perpProj gB (gR + gB)`. -/
def subConeG (gR gB : E) : Set E :=
  {v | ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧
    v = c₁ • perpProj gR (gR + gB) + c₂ • perpProj gB (gR + gB)}

/-- Definitional equality for `subConeG`. -/
theorem subConeG_def (gR gB : E) :
    subConeG gR gB =
      {v | ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧
        v = c₁ • perpProj gR (gR + gB) + c₂ • perpProj gB (gR + gB)} := rfl

/-- Membership characterization for `subConeG`. -/
@[simp, grind =]
theorem mem_subConeG_iff {gR gB v : E} :
    v ∈ subConeG gR gB ↔
      ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧
        v = c₁ • perpProj gR (gR + gB) + c₂ • perpProj gB (gR + gB) := Iff.rfl

/-- `0` belongs to `subConeG gR gB`. -/
theorem zero_mem_subConeG (gR gB : E) : (0 : E) ∈ subConeG gR gB :=
  ⟨0, 0, le_rfl, le_rfl, by simp⟩

/-- `subConeG gR gB` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_subConeG {gR gB v : E} {a : ℝ} (ha : 0 ≤ a) (hv : v ∈ subConeG gR gB) :
    a • v ∈ subConeG gR gB := by
  obtain ⟨c₁, c₂, hc₁, hc₂, rfl⟩ := hv
  refine ⟨a * c₁, a * c₂, mul_nonneg ha hc₁, mul_nonneg ha hc₂, ?_⟩
  rw [smul_add, smul_smul, smul_smul]

/-- `subConeG gR gB` is closed under vector addition. -/
theorem add_mem_subConeG {gR gB u v : E} (hu : u ∈ subConeG gR gB) (hv : v ∈ subConeG gR gB) :
    u + v ∈ subConeG gR gB := by
  obtain ⟨c₁, c₂, hc₁, hc₂, rfl⟩ := hu
  obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := hv
  refine ⟨c₁ + d₁, c₂ + d₂, add_nonneg hc₁ hd₁, add_nonneg hc₂ hd₂, ?_⟩
  rw [add_smul, add_smul]
  abel

/-- The first generator `perpProj gR (gR + gB)` belongs to `subConeG gR gB`. -/
theorem perpProj_left_mem_subConeG (gR gB : E) :
    perpProj gR (gR + gB) ∈ subConeG gR gB :=
  ⟨1, 0, zero_le_one, le_rfl, by simp⟩

/-- The second generator `perpProj gB (gR + gB)` belongs to `subConeG gR gB`. -/
theorem perpProj_right_mem_subConeG (gR gB : E) :
    perpProj gB (gR + gB) ∈ subConeG gR gB :=
  ⟨0, 1, le_rfl, zero_le_one, by simp⟩

end PerpProjAndSubConeG

section SubConeGSubsetDualCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Every vector in `subConeG gR gB` belongs to `dualCone (gradRayCone gR gB)`. -/
theorem subConeG_subset_dualCone (gR gB : E) :
    subConeG gR gB ⊆ (dualCone (gradRayCone gR gB) : Set E) := by
  rintro v ⟨c₁, c₂, hc₁, hc₂, rfl⟩
  rw [SetLike.mem_coe, mem_dualCone_gradRayCone_iff]
  constructor
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_perpProj_self,
      mul_zero, zero_add]
    refine mul_nonneg hc₂ ?_
    rw [add_comm gR gB]
    exact inner_perpProj_other gB gR
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_perpProj_self,
      mul_zero, add_zero]
    exact mul_nonneg hc₁ (inner_perpProj_other gR gB)

/-- Gradient-level inclusion of `subConeG` inside `dualCone`. -/
theorem gradient_subConeG_subset_dualCone (L_r L_b : E → ℝ) (θ : E) :
    subConeG (∇ L_r θ) (∇ L_b θ) ⊆ (dualCone (gradRayCone (∇ L_r θ) (∇ L_b θ)) : Set E) :=
  subConeG_subset_dualCone (∇ L_r θ) (∇ L_b θ)

end SubConeGSubsetDualCone

/-! ### Pareto optimality and Pareto stationarity -/

section Pareto

/-- Two-objective bundling of `L_r` and `L_b` as a function into `Fin 2 → ℝ`. -/
def biObj {Θ : Type*} (L_r L_b : Θ → ℝ) (θ : Θ) (i : Fin 2) : ℝ :=
  if i = 0 then L_r θ else L_b θ

/-- Definitional equality for `biObj`. -/
theorem biObj_def {Θ : Type*} (L_r L_b : Θ → ℝ) (θ : Θ) (i : Fin 2) :
    biObj L_r L_b θ i = if i = 0 then L_r θ else L_b θ := rfl

/-- Evaluation of `biObj` at coordinate `0`. -/
@[simp, grind =]
theorem biObj_zero {Θ : Type*} (L_r L_b : Θ → ℝ) (θ : Θ) :
    biObj L_r L_b θ 0 = L_r θ := rfl

/-- Evaluation of `biObj` at coordinate `1`. -/
@[simp, grind =]
theorem biObj_one {Θ : Type*} (L_r L_b : Θ → ℝ) (θ : Θ) :
    biObj L_r L_b θ 1 = L_b θ := rfl

/-- `θ` is Pareto-optimal for `(L_r, L_b)` if no `θ'` strictly improves one objective without
worsening the other. -/
def IsParetoOptimal {Θ : Type*} (L_r L_b : Θ → ℝ) (θ : Θ) : Prop :=
  Multiobjective.IsEfficient Set.univ (biObj L_r L_b) θ

/-- Definitional equality for `IsParetoOptimal`. -/
theorem isParetoOptimal_def {Θ : Type*} (L_r L_b : Θ → ℝ) (θ : Θ) :
    IsParetoOptimal L_r L_b θ = Multiobjective.IsEfficient Set.univ (biObj L_r L_b) θ := rfl

/-- Coordinatewise characterization of `IsParetoOptimal`. -/
theorem isParetoOptimal_iff {Θ : Type*} {L_r L_b : Θ → ℝ} {θ : Θ} :
    IsParetoOptimal L_r L_b θ ↔
      ¬ ∃ θ', L_r θ' ≤ L_r θ ∧ L_b θ' ≤ L_b θ ∧ (L_r θ' < L_r θ ∨ L_b θ' < L_b θ) := by
  rw [isParetoOptimal_def, Multiobjective.isEfficient_univ_iff]
  simp only [Pi.lt_def, Pi.le_def, Fin.forall_fin_two, Fin.exists_fin_two, biObj_zero, biObj_one,
    not_exists, and_assoc]

/-- The literal non-strict inequality condition without a strict improvement requirement is
always falsified by choosing `θ' = θ`. -/
theorem not_forall_le_and_le_of_refl {Θ : Type*} (L_r L_b : Θ → ℝ) (θ : Θ) :
    ¬ (¬ ∃ θ', L_r θ' ≤ L_r θ ∧ L_b θ' ≤ L_b θ) :=
  fun h ↦ h ⟨θ, le_rfl, le_rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- `θ` is Pareto-stationary for `(L_r, L_b)` if `0` lies in the convex hull of
`∇ L_r θ` and `∇ L_b θ`. -/
def IsParetoStationary (L_r L_b : E → ℝ) (θ : E) : Prop :=
  ∃ α₁ α₂ : ℝ, 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₁ + α₂ = 1 ∧ α₁ • ∇ L_r θ + α₂ • ∇ L_b θ = 0

/-- Definitional equality for `IsParetoStationary`. -/
theorem isParetoStationary_def (L_r L_b : E → ℝ) (θ : E) :
    IsParetoStationary L_r L_b θ =
      (∃ α₁ α₂ : ℝ, 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₁ + α₂ = 1 ∧ α₁ • ∇ L_r θ + α₂ • ∇ L_b θ = 0) := rfl

/-- Logical characterization of `IsParetoStationary`. -/
@[simp, grind =]
theorem isParetoStationary_iff {L_r L_b : E → ℝ} {θ : E} :
    IsParetoStationary L_r L_b θ ↔
      ∃ α₁ α₂ : ℝ, 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₁ + α₂ = 1 ∧ α₁ • ∇ L_r θ + α₂ • ∇ L_b θ = 0 := Iff.rfl

/-- Bridge identifying `IsParetoStationary L_r L_b θ` with `Multiobjective.IsParetoCritical` of
`biObj L_r L_b` at `θ`. -/
theorem isParetoStationary_iff_isParetoCritical (L_r L_b : E → ℝ) (θ : E) :
    IsParetoStationary L_r L_b θ ↔ Multiobjective.IsParetoCritical (biObj L_r L_b) θ := by
  rw [Multiobjective.isParetoCritical_iff_gradient]
  constructor
  · rintro ⟨α₁, α₂, h₁, h₂, hsum, hgrad⟩
    refine ⟨![α₁, α₂], fun i ↦ by fin_cases i <;> assumption, ?_, ?_⟩
    · simpa [Fin.sum_univ_two] using hsum
    · simpa [Fin.sum_univ_two, biObj] using hgrad
  · rintro ⟨w, hw, hsum, hgrad⟩
    refine ⟨w 0, w 1, hw 0, hw 1, ?_, ?_⟩
    · simpa [Fin.sum_univ_two] using hsum
    · simpa [Fin.sum_univ_two, biObj] using hgrad

/-- First-order necessity: any differentiable Pareto-optimal point is Pareto-stationary. -/
theorem IsParetoOptimal.isParetoStationary {L_r L_b : E → ℝ} {θ : E}
    (hopt : IsParetoOptimal L_r L_b θ)
    (hr : DifferentiableAt ℝ L_r θ) (hb : DifferentiableAt ℝ L_b θ) :
    IsParetoStationary L_r L_b θ := by
  rw [isParetoStationary_iff_isParetoCritical]
  exact hopt.isParetoCritical fun i ↦ by fin_cases i <;> assumption

/-- Opposite-direction gradients (`angle (∇ L_r θ) (∇ L_b θ) = π`) imply Pareto stationarity. -/
theorem isParetoStationary_of_angle_eq_pi {L_r L_b : E → ℝ} {θ : E}
    (hpi : InnerProductGeometry.angle (∇ L_r θ) (∇ L_b θ) = Real.pi) :
    IsParetoStationary L_r L_b θ := by
  obtain ⟨-, r, hr, hrel⟩ := InnerProductGeometry.angle_eq_pi_iff.mp hpi
  have hr_neg : 0 < -r := neg_pos.mpr hr
  have hden : 0 < 1 - r := by linarith
  refine ⟨(-r) / (1 - r), 1 / (1 - r), by positivity, by positivity, ?_, ?_⟩
  · field_simp
    ring
  · rw [hrel, smul_smul, ← add_smul]
    convert zero_smul ℝ (∇ L_r θ)
    field_simp
    ring

/-- Vanishing residual gradient implies Pareto stationarity. -/
theorem isParetoStationary_of_grad_left_eq_zero {L_r L_b : E → ℝ} {θ : E}
    (hr : ∇ L_r θ = 0) : IsParetoStationary L_r L_b θ :=
  ⟨1, 0, zero_le_one, le_rfl, add_zero 1, by simp [hr]⟩

/-- Vanishing boundary gradient implies Pareto stationarity. -/
theorem isParetoStationary_of_grad_right_eq_zero {L_r L_b : E → ℝ} {θ : E}
    (hb : ∇ L_b θ = 0) : IsParetoStationary L_r L_b θ :=
  ⟨0, 1, le_rfl, zero_le_one, zero_add 1, by simp [hb]⟩

/-- If either component gradient vanishes at `θ`, then `θ` is Pareto-stationary. -/
theorem isParetoStationary_of_grad_eq_zero {L_r L_b : E → ℝ} {θ : E}
    (h : ∇ L_r θ = 0 ∨ ∇ L_b θ = 0) : IsParetoStationary L_r L_b θ :=
  h.elim isParetoStationary_of_grad_left_eq_zero isParetoStationary_of_grad_right_eq_zero

/-- If the sum of the two component gradients vanishes at `θ`, then `θ` is Pareto-stationary. -/
theorem isParetoStationary_of_grad_add_eq_zero {L_r L_b : E → ℝ} {θ : E}
    (hsum : ∇ L_r θ + ∇ L_b θ = 0) : IsParetoStationary L_r L_b θ :=
  ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
    rw [← smul_add, hsum, smul_zero]⟩

/-- If `L_r` and `L_b` are differentiable at `θ` and `∇ (L_r + L_b) θ = 0`, then `θ` is
Pareto-stationary. -/
theorem isParetoStationary_of_gradient_add_eq_zero {L_r L_b : E → ℝ} {θ : E}
    (hr : DifferentiableAt ℝ L_r θ) (hb : DifferentiableAt ℝ L_b θ)
    (htot : ∇ (L_r + L_b) θ = 0) : IsParetoStationary L_r L_b θ :=
  isParetoStationary_of_grad_add_eq_zero (TauCeti.gradient_add hr hb ▸ htot)

end Pareto

/-! ### Three DCGD update directions -/

section DcgdBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `gR + gB` cannot simultaneously have strictly negative inner product with both `gR` and
`gB`. -/
theorem not_both_inner_add_neg (gR gB : E) :
    ¬ (⟪gR + gB, gR⟫ < 0 ∧ ⟪gR + gB, gB⟫ < 0) := by
  rintro ⟨hR, hB⟩
  have hsum : ⟪gR + gB, gR⟫ + ⟪gR + gB, gB⟫ = ‖gR + gB‖ ^ 2 := by
    rw [← inner_add_right, real_inner_self_eq_norm_sq]
  linarith [sq_nonneg ‖gR + gB‖]

/-- Update direction of DCGD (Projection): uses `gR + gB` inside `dualCone (gradRayCone gR gB)`,
and otherwise projects onto the orthogonal complement of whichever gradient conflicts with
`gR + gB`. -/
noncomputable def dcgdProjDir (gR gB : E) : E :=
  if 0 ≤ ⟪gR + gB, gR⟫ ∧ 0 ≤ ⟪gR + gB, gB⟫ then gR + gB
  else if ⟪gR + gB, gR⟫ < 0 then perpProj gR (gR + gB)
  else perpProj gB (gR + gB)

/-- Definitional equality for `dcgdProjDir`. -/
theorem dcgdProjDir_def (gR gB : E) :
    dcgdProjDir gR gB =
      if 0 ≤ ⟪gR + gB, gR⟫ ∧ 0 ≤ ⟪gR + gB, gB⟫ then gR + gB
      else if ⟪gR + gB, gR⟫ < 0 then perpProj gR (gR + gB)
      else perpProj gB (gR + gB) := rfl

/-- When `⟪gR + gB, gR⟫ < 0`, `dcgdProjDir gR gB = perpProj gR (gR + gB)`. -/
theorem dcgdProjDir_of_inner_left_neg {gR gB : E} (hR : ⟪gR + gB, gR⟫ < 0) :
    dcgdProjDir gR gB = perpProj gR (gR + gB) := by
  simp [dcgdProjDir_def, hR, not_le_of_gt hR]

/-- When `⟪gR + gB, gB⟫ < 0`, `dcgdProjDir gR gB = perpProj gB (gR + gB)`. -/
theorem dcgdProjDir_of_inner_right_neg {gR gB : E} (hB : ⟪gR + gB, gB⟫ < 0) :
    dcgdProjDir gR gB = perpProj gB (gR + gB) := by
  have hnot : ¬ ⟪gR + gB, gR⟫ < 0 := fun hR ↦ not_both_inner_add_neg gR gB ⟨hR, hB⟩
  simp [dcgdProjDir_def, not_le_of_gt hB, hnot]

/-- Update direction of DCGD (Average): uses `gR + gB` inside `dualCone (gradRayCone gR gB)`,
and otherwise takes the midpoint `(1 / 2) • (perpProj gR (gR + gB) + perpProj gB (gR + gB))`. -/
noncomputable def dcgdAvgDir (gR gB : E) : E :=
  if 0 ≤ ⟪gR + gB, gR⟫ ∧ 0 ≤ ⟪gR + gB, gB⟫ then gR + gB
  else (1 / 2 : ℝ) • (perpProj gR (gR + gB) + perpProj gB (gR + gB))

/-- Definitional equality for `dcgdAvgDir`. -/
theorem dcgdAvgDir_def (gR gB : E) :
    dcgdAvgDir gR gB =
      if 0 ≤ ⟪gR + gB, gR⟫ ∧ 0 ≤ ⟪gR + gB, gB⟫ then gR + gB
      else (1 / 2 : ℝ) • (perpProj gR (gR + gB) + perpProj gB (gR + gB)) := rfl

/-- Angle bisector vector `g_t^c = ‖gB‖⁻¹ • gB + ‖gR‖⁻¹ • gR` used in DCGD (Center). -/
noncomputable def dcgdBisector (gR gB : E) : E :=
  ‖gB‖⁻¹ • gB + ‖gR‖⁻¹ • gR

/-- Definitional equality for `dcgdBisector`. -/
theorem dcgdBisector_def (gR gB : E) :
    dcgdBisector gR gB = ‖gB‖⁻¹ • gB + ‖gR‖⁻¹ • gR := rfl

/-- Symmetry of `dcgdBisector`. -/
theorem dcgdBisector_comm (gR gB : E) : dcgdBisector gR gB = dcgdBisector gB gR := by
  simp only [dcgdBisector_def, add_comm]

/-- Update direction of DCGD (Center): orthogonal projection of `gR + gB` onto the angle
bisector `dcgdBisector gR gB`. -/
noncomputable def dcgdCenterDir (gR gB : E) : E :=
  (⟪dcgdBisector gR gB, gR + gB⟫ / ‖dcgdBisector gR gB‖ ^ 2) • dcgdBisector gR gB

/-- Definitional equality for `dcgdCenterDir`. -/
theorem dcgdCenterDir_def (gR gB : E) :
    dcgdCenterDir gR gB =
      (⟪dcgdBisector gR gB, gR + gB⟫ / ‖dcgdBisector gR gB‖ ^ 2) • dcgdBisector gR gB := rfl

/-- Symmetry of `dcgdCenterDir`. -/
theorem dcgdCenterDir_comm (gR gB : E) : dcgdCenterDir gR gB = dcgdCenterDir gB gR := by
  simp only [dcgdCenterDir_def, dcgdBisector_comm, add_comm gR gB]

/-- `dcgdCenterDir gR gB` coincides with the orthogonal projection of `gR + gB` onto the
1-dimensional subspace spanned by `dcgdBisector gR gB`. -/
theorem dcgdCenterDir_eq_starProjection (gR gB : E) :
    dcgdCenterDir gR gB = (ℝ ∙ dcgdBisector gR gB).starProjection (gR + gB) := by
  rw [dcgdCenterDir_def, Submodule.starProjection_singleton]
  simp only [RCLike.ofReal_real_eq_id, id_eq]

/-- Nonnegativity of `⟪dcgdBisector gR gB, gR⟫`. -/
theorem inner_dcgdBisector_left_nonneg (gR gB : E) :
    0 ≤ ⟪dcgdBisector gR gB, gR⟫ := by
  rw [dcgdBisector_def, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  by_cases hgR : gR = 0
  · subst hgR; simp
  by_cases hgB : gB = 0
  · subst hgB
    simp only [norm_zero, inv_zero, inner_zero_left, mul_zero, zero_add]
    positivity
  · have hnR : 0 < ‖gR‖ := norm_pos_iff.mpr hgR
    have hnB : 0 < ‖gB‖ := norm_pos_iff.mpr hgB
    have hcs : -(‖gB‖ * ‖gR‖) ≤ ⟪gB, gR⟫ := (abs_le.mp (abs_real_inner_le_norm gB gR)).1
    have h1 : -‖gR‖ ≤ ‖gB‖⁻¹ * ⟪gB, gR⟫ := by
      have hmul := mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hnB.le)
      have hcancel : ‖gB‖⁻¹ * -(‖gB‖ * ‖gR‖) = -‖gR‖ := by field_simp [hnB.ne']
      linarith
    have h2 : ‖gR‖⁻¹ * ‖gR‖ ^ 2 = ‖gR‖ := by field_simp [hnR.ne']
    linarith

/-- Nonnegativity of `⟪dcgdBisector gR gB, gB⟫`. -/
theorem inner_dcgdBisector_right_nonneg (gR gB : E) :
    0 ≤ ⟪dcgdBisector gR gB, gB⟫ := by
  rw [dcgdBisector_comm]
  exact inner_dcgdBisector_left_nonneg gB gR

/-- Nonnegativity of `⟪dcgdBisector gR gB, gR + gB⟫`. -/
theorem inner_dcgdBisector_add_nonneg (gR gB : E) :
    0 ≤ ⟪dcgdBisector gR gB, gR + gB⟫ := by
  rw [inner_add_right]
  exact add_nonneg (inner_dcgdBisector_left_nonneg gR gB) (inner_dcgdBisector_right_nonneg gR gB)

/-- Whenever `angle gR gB ≠ 0`, the angle bisector `dcgdBisector gR gB` belongs to
`subConeG gR gB`. -/
theorem dcgdBisector_mem_subConeG {gR gB : E}
    (h : InnerProductGeometry.angle gR gB ≠ 0) :
    dcgdBisector gR gB ∈ subConeG gR gB := by
  by_cases hgR : gR = 0
  · subst hgR
    by_cases hgB : gB = 0
    · subst hgB
      simpa [dcgdBisector_def] using zero_mem_subConeG (0 : E) 0
    · refine ⟨‖gB‖⁻¹, 0, inv_nonneg.mpr (norm_nonneg gB), le_rfl, ?_⟩
      simp [dcgdBisector_def]
  by_cases hgB : gB = 0
  · subst hgB
    refine ⟨0, ‖gR‖⁻¹, le_rfl, inv_nonneg.mpr (norm_nonneg gR), ?_⟩
    simp [dcgdBisector_def]
  have hnR : 0 < ‖gR‖ := norm_pos_iff.mpr hgR
  have hnB : 0 < ‖gB‖ := norm_pos_iff.mpr hgB
  set φ := InnerProductGeometry.angle gR gB
  have hcos_lt : Real.cos φ < 1 :=
    lt_of_le_of_ne (Real.cos_le_one φ)
      (fun heq ↦ h (InnerProductGeometry.cos_eq_one_iff_angle_eq_zero.mp heq))
  have h1cos : 0 < 1 - Real.cos φ := sub_pos.mpr hcos_lt
  have hcos_mul : ⟪gR, gB⟫ = Real.cos φ * (‖gR‖ * ‖gB‖) :=
    (InnerProductGeometry.cos_angle_mul_norm_mul_norm gR gB).symm
  have hcos_mul' : ⟪gB, gR⟫ = Real.cos φ * (‖gR‖ * ‖gB‖) := by
    rw [real_inner_comm, hcos_mul]
  set c₁ := (‖gB‖ * (1 - Real.cos φ))⁻¹
  set c₂ := (‖gR‖ * (1 - Real.cos φ))⁻¹
  refine ⟨c₁, c₂, by positivity, by positivity, ?_⟩
  rw [dcgdBisector_def, perpProj_add_left, perpProj_add_right, perpProj_eq_sub, perpProj_eq_sub]
  have hsum :
      c₁ • (gB - (⟪gB, gR⟫ / ‖gR‖ ^ 2) • gR) + c₂ • (gR - (⟪gR, gB⟫ / ‖gB‖ ^ 2) • gB) =
        (c₁ - c₂ * (⟪gR, gB⟫ / ‖gB‖ ^ 2)) • gB +
          (c₂ - c₁ * (⟪gB, gR⟫ / ‖gR‖ ^ 2)) • gR := by
    rw [smul_sub, smul_sub, smul_smul, smul_smul, sub_smul, sub_smul]
    abel
  have hcoefB : c₁ - c₂ * (⟪gR, gB⟫ / ‖gB‖ ^ 2) = ‖gB‖⁻¹ := by
    rw [hcos_mul]
    dsimp [c₁, c₂]
    field_simp [hnR.ne', hnB.ne', h1cos.ne']
  have hcoefR : c₂ - c₁ * (⟪gB, gR⟫ / ‖gR‖ ^ 2) = ‖gR‖⁻¹ := by
    rw [hcos_mul']
    dsimp [c₁, c₂]
    field_simp [hnR.ne', hnB.ne', h1cos.ne']
  rw [hsum, hcoefB, hcoefR]

/-- Repaired inclusion of DCGD (Center) in `subConeG`: whenever `angle gR gB ≠ 0`,
`dcgdCenterDir gR gB ∈ subConeG gR gB` (note that `gR = 0 ∧ gB = 0` already satisfies
`angle 0 0 = π / 2 ≠ 0`). -/
theorem dcgdCenterDir_mem_subConeG (gR gB : E)
    (h : InnerProductGeometry.angle gR gB ≠ 0) :
    dcgdCenterDir gR gB ∈ subConeG gR gB := by
  rw [dcgdCenterDir_def]
  exact smul_mem_subConeG (div_nonneg (inner_dcgdBisector_add_nonneg gR gB) (sq_nonneg _))
    (dcgdBisector_mem_subConeG h)

/-- Exact characterization of when `dcgdCenterDir gR gB` belongs to `subConeG gR gB`. -/
theorem dcgdCenterDir_mem_subConeG_iff (gR gB : E) :
    dcgdCenterDir gR gB ∈ subConeG gR gB ↔ InnerProductGeometry.angle gR gB ≠ 0 := by
  refine ⟨fun hmem hzero ↦ ?_, dcgdCenterDir_mem_subConeG gR gB⟩
  obtain ⟨hgR, r, hr, rfl⟩ := InnerProductGeometry.angle_eq_zero_iff.mp hzero
  have hp1 : perpProj gR (gR + r • gR) = 0 := by
    rw [perpProj_add_left, perpProj_smul, perpProj_self, smul_zero]
  have hp2 : perpProj (r • gR) (gR + r • gR) = 0 := by
    have hsum : gR + r • gR = ((1 + r) / r) • (r • gR) := by
      rw [smul_smul]
      have hmul : (1 + r) / r * r = 1 + r := by field_simp [hr.ne']
      rw [hmul, add_smul, one_smul]
    rw [hsum, perpProj_smul, perpProj_self, smul_zero]
  obtain ⟨c₁, c₂, -, -, hEq⟩ := hmem
  rw [hp1, hp2, smul_zero, smul_zero, add_zero] at hEq
  have hbis : dcgdBisector gR (r • gR) = (2 * ‖gR‖⁻¹) • gR := by
    rw [dcgdBisector_def, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_inv, smul_smul,
      ← add_smul]
    congr 1
    field_simp [hr.ne']
    ring
  have hcent : dcgdCenterDir gR (r • gR) = (1 + r) • gR := by
    have hnR : ‖gR‖ ≠ 0 := norm_ne_zero_iff.mpr hgR
    have hpos : 0 < 2 * ‖gR‖⁻¹ := by positivity
    rw [dcgdCenterDir_def, hbis, real_inner_smul_left, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, smul_smul]
    congr 1
    field_simp [hnR]
  rw [hcent, smul_eq_zero] at hEq
  rcases hEq with h1r | h0
  · linarith
  · exact hgR h0

end DcgdBasic

section DcgdDualCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Characterization of `dcgdProjDir` in terms of membership in `dualCone (gradRayCone gR gB)`. -/
theorem dcgdProjDir_eq_ite_mem_dualCone (gR gB : E)
    [Decidable (gR + gB ∈ dualCone (gradRayCone gR gB))] :
    dcgdProjDir gR gB =
      if gR + gB ∈ dualCone (gradRayCone gR gB) then gR + gB
      else if ⟪gR + gB, gR⟫ < 0 then perpProj gR (gR + gB)
      else perpProj gB (gR + gB) := by
  rw [dcgdProjDir_def]
  simp only [mem_dualCone_gradRayCone_iff]

/-- When `gR + gB ∈ dualCone (gradRayCone gR gB)`, `dcgdProjDir gR gB = gR + gB`. -/
theorem dcgdProjDir_of_mem_dualCone {gR gB : E}
    (hmem : gR + gB ∈ dualCone (gradRayCone gR gB)) :
    dcgdProjDir gR gB = gR + gB := by
  have h := mem_dualCone_gradRayCone_iff.mp hmem
  simp [dcgdProjDir_def, h.1, h.2]

/-- Outside `dualCone (gradRayCone gR gB)`, `dcgdProjDir gR gB` lies in `subConeG gR gB`. -/
theorem dcgdProjDir_mem_subConeG_of_notMem_dualCone {gR gB : E}
    (hnot : gR + gB ∉ dualCone (gradRayCone gR gB)) :
    dcgdProjDir gR gB ∈ subConeG gR gB := by
  rw [dcgdProjDir_def]
  split_ifs with hmem _
  · exact absurd (mem_dualCone_gradRayCone_iff.mpr hmem) hnot
  · exact perpProj_left_mem_subConeG gR gB
  · exact perpProj_right_mem_subConeG gR gB

/-- Unconditional dual cone membership of DCGD (Projection). -/
theorem dcgdProjDir_mem_dualCone (gR gB : E) :
    dcgdProjDir gR gB ∈ dualCone (gradRayCone gR gB) := by
  by_cases hmem : gR + gB ∈ dualCone (gradRayCone gR gB)
  · rwa [dcgdProjDir_of_mem_dualCone hmem]
  · exact subConeG_subset_dualCone gR gB (dcgdProjDir_mem_subConeG_of_notMem_dualCone hmem)

/-- Characterization of `dcgdAvgDir` in terms of membership in `dualCone (gradRayCone gR gB)`. -/
theorem dcgdAvgDir_eq_ite_mem_dualCone (gR gB : E)
    [Decidable (gR + gB ∈ dualCone (gradRayCone gR gB))] :
    dcgdAvgDir gR gB =
      if gR + gB ∈ dualCone (gradRayCone gR gB) then gR + gB
      else (1 / 2 : ℝ) • (perpProj gR (gR + gB) + perpProj gB (gR + gB)) := by
  rw [dcgdAvgDir_def]
  simp only [mem_dualCone_gradRayCone_iff]

/-- When `gR + gB ∈ dualCone (gradRayCone gR gB)`, `dcgdAvgDir gR gB = gR + gB`. -/
theorem dcgdAvgDir_of_mem_dualCone {gR gB : E}
    (hmem : gR + gB ∈ dualCone (gradRayCone gR gB)) :
    dcgdAvgDir gR gB = gR + gB := by
  have h := mem_dualCone_gradRayCone_iff.mp hmem
  simp [dcgdAvgDir_def, h.1, h.2]

/-- When `gR + gB ∉ dualCone (gradRayCone gR gB)`, `dcgdAvgDir gR gB` equals the average of the
two orthogonal complement projections. -/
theorem dcgdAvgDir_of_notMem_dualCone {gR gB : E}
    (hnot : gR + gB ∉ dualCone (gradRayCone gR gB)) :
    dcgdAvgDir gR gB = (1 / 2 : ℝ) • (perpProj gR (gR + gB) + perpProj gB (gR + gB)) := by
  have h : ¬ (0 ≤ ⟪gR + gB, gR⟫ ∧ 0 ≤ ⟪gR + gB, gB⟫) :=
    fun hc ↦ hnot (mem_dualCone_gradRayCone_iff.mpr hc)
  simp [dcgdAvgDir_def, h]

/-- Outside `dualCone (gradRayCone gR gB)`, `dcgdAvgDir gR gB` lies in `subConeG gR gB`. -/
theorem dcgdAvgDir_mem_subConeG_of_notMem_dualCone {gR gB : E}
    (hnot : gR + gB ∉ dualCone (gradRayCone gR gB)) :
    dcgdAvgDir gR gB ∈ subConeG gR gB := by
  rw [dcgdAvgDir_of_notMem_dualCone hnot]
  exact smul_mem_subConeG (by norm_num)
    (add_mem_subConeG (perpProj_left_mem_subConeG gR gB) (perpProj_right_mem_subConeG gR gB))

/-- Unconditional dual cone membership of DCGD (Average). -/
theorem dcgdAvgDir_mem_dualCone (gR gB : E) :
    dcgdAvgDir gR gB ∈ dualCone (gradRayCone gR gB) := by
  by_cases hmem : gR + gB ∈ dualCone (gradRayCone gR gB)
  · rwa [dcgdAvgDir_of_mem_dualCone hmem]
  · exact subConeG_subset_dualCone gR gB (dcgdAvgDir_mem_subConeG_of_notMem_dualCone hmem)

/-- The angle bisector `dcgdBisector gR gB` always lies in `dualCone (gradRayCone gR gB)`. -/
theorem dcgdBisector_mem_dualCone (gR gB : E) :
    dcgdBisector gR gB ∈ dualCone (gradRayCone gR gB) :=
  mem_dualCone_gradRayCone_iff.mpr
    ⟨inner_dcgdBisector_left_nonneg gR gB, inner_dcgdBisector_right_nonneg gR gB⟩

/-- Unconditional dual cone membership of DCGD (Center). -/
theorem dcgdCenterDir_mem_dualCone (gR gB : E) :
    dcgdCenterDir gR gB ∈ dualCone (gradRayCone gR gB) := by
  rw [dcgdCenterDir_def]
  exact (dualCone (gradRayCone gR gB)).smul_mem (dcgdBisector_mem_dualCone gR gB)
    (div_nonneg (inner_dcgdBisector_add_nonneg gR gB) (sq_nonneg _))

end DcgdDualCone

/-! ### Sharpness counterexamples and benchmark PINN witness -/

section CounterexamplesAndWitness

/-- Counterexample showing that the hypothesis `angle gR gB ≠ 0` in `dcgdCenterDir_mem_subConeG`
is sharp on every nontrivial real inner product space `E`. -/
theorem exists_dcgdCenterDir_notMem_subConeG (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    ∃ gR gB : E, gR ≠ 0 ∧ gB ≠ 0 ∧ dcgdCenterDir gR gB ∉ subConeG gR gB := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨v, v, hv, hv, fun hmem ↦ ?_⟩
  rw [dcgdCenterDir_mem_subConeG_iff, InnerProductGeometry.angle_self hv] at hmem
  exact hmem rfl

/-- Differentiable non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` using `pinnMeanSqLoss`
realizing conflicting gradients with `∇ L θ ∉ dualCone (gradRayCone (∇ L_r θ) (∇ L_b θ))` and all
three DCGD update directions lying in the dual cone. -/
theorem exists_pinn_conflicting_dcgd_witness :
    ∃ (L_r L_b : EuclideanSpace ℝ (Fin 2) → ℝ) (θ : EuclideanSpace ℝ (Fin 2)),
      DifferentiableAt ℝ L_r θ ∧ DifferentiableAt ℝ L_b θ ∧
      AreConflicting (∇ L_r θ) (∇ L_b θ) ∧
      ∇ (pinnTotalLoss 1 1 L_r L_b) θ ∉
        dualCone (gradRayCone (∇ L_r θ) (∇ L_b θ)) ∧
      dcgdProjDir (∇ L_r θ) (∇ L_b θ) ∈
        dualCone (gradRayCone (∇ L_r θ) (∇ L_b θ)) ∧
      dcgdAvgDir (∇ L_r θ) (∇ L_b θ) ∈
        dualCone (gradRayCone (∇ L_r θ) (∇ L_b θ)) ∧
      dcgdCenterDir (∇ L_r θ) (∇ L_b θ) ∈
        dualCone (gradRayCone (∇ L_r θ) (∇ L_b θ)) := by
  let u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun θ x ↦ (x - 1) * θ 0 + x * θ 1
  let ptsR : Fin 1 → ℝ := fun _ ↦ 0
  let ptsB : Fin 1 → ℝ := fun _ ↦ 1 / 2
  let resR : (EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
    fun v θ x ↦ v θ x - 3 / 2
  let resB : (EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
    fun v θ x ↦ v θ x + 1
  let L_r : EuclideanSpace ℝ (Fin 2) → ℝ := pinnMeanSqLoss ptsR resR u
  let L_b : EuclideanSpace ℝ (Fin 2) → ℝ := pinnMeanSqLoss ptsB resB u
  let θ0 : EuclideanSpace ℝ (Fin 2) := 0
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have hcoord0 : DifferentiableAt ℝ (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 0) θ0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).differentiableAt
  have hcoord1 : DifferentiableAt ℝ (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 1) θ0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).differentiableAt
  have hgrad0 : ∇ (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 0) θ0 = e0 := by
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
    rw [toDual_gradient]
    change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) θ0 =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e0
    rw [(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt.fderiv]
    ext v
    simp [e0, EuclideanSpace.inner_single_left]
  have hgrad1 : ∇ (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 1) θ0 = e1 := by
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
    rw [toDual_gradient]
    change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) θ0 =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e1
    rw [(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt.fderiv]
    ext v
    simp [e1, EuclideanSpace.inner_single_left]
  have hresR_eq : (fun θ' ↦ resR u θ' (ptsR 0)) =
      fun θ' ↦ (-1 : ℝ) * θ' 0 + (-3 / 2 : ℝ) := by
    ext θ'; dsimp [resR, u, ptsR]; ring
  have hresB_eq : (fun θ' ↦ resB u θ' (ptsB 0)) =
      fun θ' ↦ (-1 / 2 : ℝ) * θ' 0 + (1 / 2 : ℝ) * θ' 1 + 1 := by
    ext θ'; dsimp [resB, u, ptsB]; ring
  have hresR_diff : ∀ i : Fin 1, DifferentiableAt ℝ (fun θ' ↦ resR u θ' (ptsR i)) θ0 := by
    intro i; fin_cases i
    rw [hresR_eq]
    exact (hcoord0.const_mul (-1)).add_const _
  have hresB_diff : ∀ i : Fin 1, DifferentiableAt ℝ (fun θ' ↦ resB u θ' (ptsB i)) θ0 := by
    intro i; fin_cases i
    rw [hresB_eq]
    exact ((hcoord0.const_mul (-1 / 2)).add (hcoord1.const_mul (1 / 2))).add_const 1
  have hLr_diff : DifferentiableAt ℝ L_r θ0 := differentiableAt_pinnMeanSqLoss hresR_diff
  have hLb_diff : DifferentiableAt ℝ L_b θ0 := differentiableAt_pinnMeanSqLoss hresB_diff
  have hgrad_resR : ∇ (fun θ' ↦ resR u θ' (ptsR 0)) θ0 = (-1 : ℝ) • e0 := by
    rw [hresR_eq]
    have hfun : (fun θ' : EuclideanSpace ℝ (Fin 2) ↦ (-1 : ℝ) * θ' 0 + (-3 / 2 : ℝ)) =
        (-1 : ℝ) • (fun θ' ↦ θ' 0) + (fun _ ↦ (-3 / 2 : ℝ)) := by ext θ'; simp
    rw [hfun, TauCeti.gradient_add (hcoord0.const_smul _) (differentiableAt_const _),
      TauCeti.gradient_const_smul]
    simp [hgrad0]
  have hgrad_resB : ∇ (fun θ' ↦ resB u θ' (ptsB 0)) θ0 =
      (-1 / 2 : ℝ) • e0 + (1 / 2 : ℝ) • e1 := by
    rw [hresB_eq]
    have hfun : (fun θ' : EuclideanSpace ℝ (Fin 2) ↦
        (-1 / 2 : ℝ) * θ' 0 + (1 / 2 : ℝ) * θ' 1 + 1) =
        ((-1 / 2 : ℝ) • (fun θ' ↦ θ' 0) + (1 / 2 : ℝ) • (fun θ' ↦ θ' 1)) + (fun _ ↦ 1) := by
      ext θ'; simp
    rw [hfun, TauCeti.gradient_add
        ((hcoord0.const_smul _).add (hcoord1.const_smul _)) (differentiableAt_const _),
      TauCeti.gradient_add (hcoord0.const_smul _) (hcoord1.const_smul _),
      TauCeti.gradient_const_smul, TauCeti.gradient_const_smul]
    simp [hgrad0, hgrad1]
  have hLr_grad : ∇ L_r θ0 = (3 : ℝ) • e0 := by
    rw [show L_r = pinnMeanSqLoss ptsR resR u from rfl, gradient_pinnMeanSqLoss hresR_diff]
    simp only [Fintype.card_fin, Nat.cast_one, inv_one, mul_one, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, hgrad_resR]
    have hv : resR u θ0 (ptsR 0) = -3 / 2 := by
      dsimp [resR, u, ptsR, θ0]
      norm_num
    rw [hv, smul_smul, smul_smul]
    norm_num
  have hLb_grad : ∇ L_b θ0 = -e0 + e1 := by
    rw [show L_b = pinnMeanSqLoss ptsB resB u from rfl, gradient_pinnMeanSqLoss hresB_diff]
    simp only [Fintype.card_fin, Nat.cast_one, inv_one, mul_one, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, hgrad_resB]
    have hv : resB u θ0 (ptsB 0) = 1 := by simp [resB, u, ptsB, θ0]
    rw [hv, one_smul, smul_add, smul_smul, smul_smul]
    norm_num
  have he00 : ⟪e0, e0⟫ = 1 := by simp [e0]
  have he11 : ⟪e1, e1⟫ = 1 := by simp [e1]
  have he01 : ⟪e0, e1⟫ = 0 := by simp [e0, e1, EuclideanSpace.inner_single_left]
  have he10 : ⟪e1, e0⟫ = 0 := by rw [real_inner_comm, he01]
  have hconf : AreConflicting (∇ L_r θ0) (∇ L_b θ0) := by
    rw [hLr_grad, hLb_grad, areConflicting_iff]
    rw [inner_add_right, real_inner_smul_left, real_inner_smul_left, inner_neg_right,
      he00, he01]
    norm_num
  have hnot : ∇ (pinnTotalLoss 1 1 L_r L_b) θ0 ∉
      dualCone (gradRayCone (∇ L_r θ0) (∇ L_b θ0)) := by
    rw [gradient_pinnTotalLoss_unit hLr_diff hLb_diff, hLr_grad, hLb_grad,
      mem_dualCone_gradRayCone_iff]
    rintro ⟨-, h2⟩
    have hcalc : ⟪(3 : ℝ) • e0 + (-e0 + e1), -e0 + e1⟫ = -1 := by
      simp only [inner_add_left, inner_add_right, real_inner_smul_left,
        inner_neg_left, inner_neg_right, he00, he01, he10, he11]
      norm_num
    linarith
  exact ⟨L_r, L_b, θ0, hLr_diff, hLb_diff, hconf, hnot,
    dcgdProjDir_mem_dualCone _ _, dcgdAvgDir_mem_dualCone _ _, dcgdCenterDir_mem_dualCone _ _⟩

end CounterexamplesAndWitness

end Papers.arxiv_2409_18426
