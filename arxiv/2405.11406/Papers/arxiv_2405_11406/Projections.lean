module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingdong Zhang, Luan Yang, Qunxi Zhu, Wei
   Lin, "FESSNC: Fast Exponentially Stable and Safe Neural Controller", arXiv:2405.11406,
   https://arxiv.org/abs/2405.11406. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneEquation.HalfspaceProjection
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2405_11406.Defs
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import TauCeti.Analysis.Calculus.Gradient

/-!
# Closed-Form Approximate Projections, Pointwise QP Optimality, and Lipschitz Membership

Pointwise half-space projection geometry, quadratic-program optimality, equilibrium preservation,
and compact-domain Lipschitz membership criteria for the exponential-stability and zeroing-barrier
safety projection operators of `arXiv:2405.11406` (*"FESSNC: Fast Exponentially Stable and Safe
Neural Controller"*), under standard Lean axioms.

## Main declarations
- **Half-space projection bridge & pointwise QP optimality**: `expStableAnchor`, `safetyAnchor`,
  `approxExpStableProj_eq_projSepHalfspace`, `approxSafetyProj_eq_projSepHalfspace`,
  `approxExpStableProj_isPointwiseQPMinimizer`, `approxSafetyProj_isPointwiseQPMinimizer`,
  `derivativeOperator_approxExpStableProj_le`, `derivativeOperator_approxSafetyProj_ge`,
  `approxExpStableProj_isUniformProjMinimizer`, `approxSafetyProj_isUniformProjMinimizer`,
  `approxExpStableProj_zero_eq_zero`, `approxSafetyProj_zero_eq_zero`,
  `safetyResidual_neg_at_equilibrium_on`, `safetyResidual_neg_at_equilibrium`,
  `itoApproxSafetyProj_eq_approxSafetyProj_of_tangent`,
  `itoSafetyResidual_itoApproxSafetyProj_le`, `itoApproxSafetyProj_zero_eq_zero`.
- **Sharp compact-set controller membership**: `approxExpStableProj_mem_expStableControllers`,
  `approxExpStableProj_mem_expStableControllers_of_c2_lipHess`,
  `approxExpStableProj_mem_expStableControllers_of_active_grad_ne_zero`,
  `approxSafetyProj_mem_safeControllerSet_of_nhds`,
  `approxSafetyProj_mem_safeControllerSet_of_c2_lipHess`,
  `approxSafetyProj_mem_safeControllerSet`,
  `itoApproxSafetyProj_lipschitzOnWith_of_c2_lipHess`, `itoApproxSafetyProj_lipschitzOnWith`.

## Source correspondence
Anchored to `main.tex` (`arXiv:2405.11406v1`): Sections 3.2 and 4.2
(Eq. (6), Theorem 3.1, Eq. (9), Theorem 4.2) and Appendices A.1.2 and A.1.5
(Proofs of Theorems 3.1 and 4.2).

## Formalization notes
In `arXiv:2405.11406v1`, the bounded-state equivalence in Theorem 3.1 and unconditional safety
projection membership in Theorem 4.2 omit critical-point / active-locus regularity conditions
on `∇ V` and `∇ h`, and the reverse implication of Theorem 3.1 does not hold on unbounded
quadratic-potential systems. Sharp repaired compact-domain theorems are proved here under both
`C^{2,1}` (`ContDiff ℝ 2` with locally Lipschitz Hessian) and `C³` (`ContDiff ℝ 3`), and explicit
counterexamples on `EuclideanSpace ℝ (Fin 1)` and `EuclideanSpace ℝ (Fin 2)` are proved in
`Papers.arxiv_2405_11406.ProjectionCounterexamples`. While `approxSafetyProj` targets the paper's
unadjusted ZBF inequality (`safeControllerSet`, guaranteeing trajectory safety under the tangent- or
quadratic-diffusion hypotheses of `SafetyBarrier.lean`), `itoApproxSafetyProj` implements the
Itô-corrected safety projection aligned directly with `stochastic_zbf_safety_ito_corrected` on
`safeStrictRegion h`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2405_11406

noncomputable section

open Filter Finset MonotoneEquation ProbabilityTheory Set TauCeti Topology
open scoped NNReal Gradient Matrix Matrix.Norms.Elementwise RealInnerProductSpace

/-! ### 1. Separating half-space bridge, pointwise QP optimality, and equilibrium preservation -/

section PointwiseProjection

variable {d r : ℕ}
  (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)

/-- Base point on the affine exponential-stability boundary hyperplane at state `x`. -/
def expStableAnchor (V : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  u x - ((derivativeOperator f g u V x - c * V x) / ‖∇ V x‖ ^ 2) • ∇ V x

/-- Function-level unfolding equation for `expStableAnchor`. -/
theorem expStableAnchor_def (V c u) : expStableAnchor f g V c u = fun x ↦
    u x - ((derivativeOperator f g u V x - c * V x) / ‖∇ V x‖ ^ 2) • ∇ V x := by
  ext x i; rw [expStableAnchor]

/-- Pointwise evaluation equation for `expStableAnchor`. -/
@[simp, grind =] theorem expStableAnchor_apply (V c u x) : expStableAnchor f g V c u x =
    u x - ((derivativeOperator f g u V x - c * V x) / ‖∇ V x‖ ^ 2) • ∇ V x := by
  rw [expStableAnchor]

/-- Base point on the affine zeroing-barrier safety boundary hyperplane at state `x`. -/
def safetyAnchor (h : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  u x + ((-derivativeOperator f g u h x - α (h x)) / ‖∇ h x‖ ^ 2) • ∇ h x

/-- Function-level unfolding equation for `safetyAnchor`. -/
theorem safetyAnchor_def (h α u) : safetyAnchor f g h α u = fun x ↦
    u x + ((-derivativeOperator f g u h x - α (h x)) / ‖∇ h x‖ ^ 2) • ∇ h x := by
  ext x i; rw [safetyAnchor]

/-- Pointwise evaluation equation for `safetyAnchor`. -/
@[simp, grind =] theorem safetyAnchor_apply (h α u x) : safetyAnchor f g h α u x =
    u x + ((-derivativeOperator f g u h x - α (h x)) / ‖∇ h x‖ ^ 2) • ∇ h x := by
  rw [safetyAnchor]

private lemma inner_sub_expStableAnchor (V : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)}
    (hgrad : ∇ V x ≠ 0) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v - expStableAnchor f g V c u x, ∇ V x⟫ =
      ⟪∇ V x, f x + v⟫ + (1 / 2 : ℝ) * Matrix.trace ((g x)ᵀ * hessianMatrix V x * g x) -
        c * V x := by
  have hn2 : ‖∇ V x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hgrad)
  have hsub : v - expStableAnchor f g V c u x =
      (v - u x) + ((derivativeOperator f g u V x - c * V x) / ‖∇ V x‖ ^ 2) • ∇ V x := by
    rw [expStableAnchor_apply]; abel
  have hv : f x + v = controlledDrift f u x + (v - u x) := by
    rw [controlledDrift_apply]; abel
  rw [hsub, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ hn2, real_inner_comm (∇ V x) (v - u x), hv, inner_add_right,
    derivativeOperator_apply]
  ring

private lemma inner_sub_safetyAnchor (h : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)}
    (hgrad : ∇ h x ≠ 0) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v - safetyAnchor f g h α u x, -∇ h x⟫ =
      -(⟪∇ h x, f x + v⟫ + (1 / 2 : ℝ) * Matrix.trace ((g x)ᵀ * hessianMatrix h x * g x)) -
        α (h x) := by
  have hn2 : ‖∇ h x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hgrad)
  have hsub : v - safetyAnchor f g h α u x =
      (v - u x) - ((-derivativeOperator f g u h x - α (h x)) / ‖∇ h x‖ ^ 2) • ∇ h x := by
    rw [safetyAnchor_apply]; abel
  have hv : f x + v = controlledDrift f u x + (v - u x) := by
    rw [controlledDrift_apply]; abel
  rw [hsub, inner_sub_left, inner_neg_right, inner_neg_right, real_inner_smul_left,
    real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hn2, real_inner_comm (∇ h x) (v - u x), hv,
    inner_add_right, derivativeOperator_apply]
  ring

/-- When the exponential-stability constraint is strictly violated at `x`, `approxExpStableProj`
coincides with `MonotoneEquation.projSepHalfspace` onto the feasible half-space of controls. -/
theorem approxExpStableProj_eq_projSepHalfspace {V : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hgrad : ∇ V x ≠ 0) (hact : c * V x < derivativeOperator f g u V x) :
    approxExpStableProj f g V c u x =
        projSepHalfspace (expStableAnchor f g V c u x) (∇ V x) (u x) ∧
      ∀ v, (⟪∇ V x, f x + v⟫ +
          (1 / 2 : ℝ) * Matrix.trace ((g x)ᵀ * hessianMatrix V x * g x) ≤ c * V x) ↔
        v ∈ sepHalfspace (expStableAnchor f g V c u x) (∇ V x) := by
  have hpos : 0 < derivativeOperator f g u V x - c * V x := sub_pos.mpr hact
  have hu_eq : ⟪u x - expStableAnchor f g V c u x, ∇ V x⟫ =
      derivativeOperator f g u V x - c * V x := by
    rw [inner_sub_expStableAnchor f g V c u hgrad (u x), ← controlledDrift_apply,
      ← derivativeOperator_apply]
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [approxExpStableProj_apply, projSepHalfspace_apply, max_eq_right hpos.le, hu_eq]
  · rw [mem_sepHalfspace_iff, inner_sub_expStableAnchor f g V c u hgrad v, sub_nonpos]

/-- When the zeroing-barrier safety constraint is strictly violated at `x`, `approxSafetyProj`
coincides with `MonotoneEquation.projSepHalfspace` onto the feasible half-space of controls. -/
theorem approxSafetyProj_eq_projSepHalfspace {h : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hgrad : ∇ h x ≠ 0) (hact : 0 < -derivativeOperator f g u h x - α (h x)) :
    approxSafetyProj f g h α u x =
        projSepHalfspace (safetyAnchor f g h α u x) (-∇ h x) (u x) ∧
      ∀ v, (⟪∇ h x, f x + v⟫ +
          (1 / 2 : ℝ) * Matrix.trace ((g x)ᵀ * hessianMatrix h x * g x) ≥ -α (h x)) ↔
        v ∈ sepHalfspace (safetyAnchor f g h α u x) (-∇ h x) := by
  have hu_eq : ⟪u x - safetyAnchor f g h α u x, -∇ h x⟫ =
      -derivativeOperator f g u h x - α (h x) := by
    rw [inner_sub_safetyAnchor f g h α u hgrad (u x), ← controlledDrift_apply,
      ← derivativeOperator_apply]
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [approxSafetyProj_apply, projSepHalfspace_apply, max_eq_right hact.le, hu_eq, norm_neg,
      smul_neg, sub_neg_eq_add]
  · rw [mem_sepHalfspace_iff, inner_sub_safetyAnchor f g h α u hgrad v]
    constructor <;> intro hv <;> linarith

/-- Pointwise quadratic-program optimality and Pythagorean strong-convexity inequality for
`approxExpStableProj` whenever `∇ V x ≠ 0` or `u` is already feasible at `x`. -/
theorem approxExpStableProj_isPointwiseQPMinimizer {V : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∇ V x ≠ 0 ∨ derivativeOperator f g u V x ≤ c * V x) :
    IsPointwiseExpStableQPMinimizer f g V c u x (approxExpStableProj f g V c u x) ∧
      ∀ v, ⟪∇ V x, f x + v⟫ +
          (1 / 2 : ℝ) * Matrix.trace ((g x)ᵀ * hessianMatrix V x * g x) ≤ c * V x →
        ‖u x - approxExpStableProj f g V c u x‖ ^ 2 +
          ‖approxExpStableProj f g V c u x - v‖ ^ 2 ≤ ‖u x - v‖ ^ 2 := by
  by_cases hle : derivativeOperator f g u V x ≤ c * V x
  · have hproj : approxExpStableProj f g V c u x = u x := by
      rw [approxExpStableProj_apply, max_eq_left (sub_nonpos.mpr hle), zero_div, zero_smul,
        sub_zero]
    have hfeas : ⟪∇ V x, f x + u x⟫ +
        (1 / 2 : ℝ) * Matrix.trace ((g x)ᵀ * hessianMatrix V x * g x) ≤ c * V x := by
      rwa [← controlledDrift_apply, ← derivativeOperator_apply]
    rw [hproj, isPointwiseExpStableQPMinimizer_iff]
    exact ⟨⟨hfeas, fun _ _ ↦ by simp⟩, fun _ _ ↦ by simp⟩
  · have hact : c * V x < derivativeOperator f g u V x := lt_of_not_ge hle
    have hgrad : ∇ V x ≠ 0 := hx.resolve_right hle
    obtain ⟨heq, hiff⟩ := approxExpStableProj_eq_projSepHalfspace f g hgrad hact
    have hin_pos : 0 < ⟪u x - expStableAnchor f g V c u x, ∇ V x⟫ := by
      rw [inner_sub_expStableAnchor f g V c u hgrad (u x), ← controlledDrift_apply,
        ← derivativeOperator_apply]
      exact sub_pos.mpr hact
    have hfeas : ⟪∇ V x, f x + approxExpStableProj f g V c u x⟫ +
        (1 / 2 : ℝ) * Matrix.trace ((g x)ᵀ * hessianMatrix V x * g x) ≤ c * V x := by
      rw [hiff, heq]; exact projSepHalfspace_mem_sepHalfspace hin_pos
    have hpyth : ∀ v, ⟪∇ V x, f x + v⟫ +
        (1 / 2 : ℝ) * Matrix.trace ((g x)ᵀ * hessianMatrix V x * g x) ≤ c * V x →
        ‖u x - approxExpStableProj f g V c u x‖ ^ 2 +
          ‖approxExpStableProj f g V c u x - v‖ ^ 2 ≤ ‖u x - v‖ ^ 2 := by
      intro v hv
      have hd := norm_projSepHalfspace_sub_sq_le_sub_norm_sq hin_pos ((hiff v).mp hv)
      rw [← heq, norm_sub_rev (approxExpStableProj f g V c u x) (u x)] at hd
      linarith
    rw [isPointwiseExpStableQPMinimizer_iff]
    exact ⟨⟨hfeas, fun v hv ↦ by
      linarith [hpyth v hv, sq_nonneg ‖approxExpStableProj f g V c u x - v‖]⟩, hpyth⟩

/-- Pointwise quadratic-program optimality and Pythagorean strong-convexity inequality for
`approxSafetyProj` whenever `∇ h x ≠ 0` or `u` is already safety-feasible at `x`. -/
theorem approxSafetyProj_isPointwiseQPMinimizer {h : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∇ h x ≠ 0 ∨ -derivativeOperator f g u h x - α (h x) ≤ 0) :
    IsPointwiseSafetyQPMinimizer f g h α u x (approxSafetyProj f g h α u x) ∧
      ∀ v, ⟪∇ h x, f x + v⟫ +
          (1 / 2 : ℝ) * Matrix.trace ((g x)ᵀ * hessianMatrix h x * g x) ≥ -α (h x) →
        ‖u x - approxSafetyProj f g h α u x‖ ^ 2 +
          ‖approxSafetyProj f g h α u x - v‖ ^ 2 ≤ ‖u x - v‖ ^ 2 := by
  by_cases hle : -derivativeOperator f g u h x - α (h x) ≤ 0
  · have hproj : approxSafetyProj f g h α u x = u x := by
      rw [approxSafetyProj_apply, max_eq_left hle, zero_div, zero_smul, add_zero]
    have hfeas : ⟪∇ h x, f x + u x⟫ +
        (1 / 2 : ℝ) * Matrix.trace ((g x)ᵀ * hessianMatrix h x * g x) ≥ -α (h x) := by
      rw [← controlledDrift_apply, ← derivativeOperator_apply]; linarith
    rw [hproj, isPointwiseSafetyQPMinimizer_iff]
    exact ⟨⟨hfeas, fun _ _ ↦ by simp⟩, fun _ _ ↦ by simp⟩
  · have hact : 0 < -derivativeOperator f g u h x - α (h x) := lt_of_not_ge hle
    have hgrad : ∇ h x ≠ 0 := hx.resolve_right hle
    obtain ⟨heq, hiff⟩ := approxSafetyProj_eq_projSepHalfspace f g hgrad hact
    have hin_pos : 0 < ⟪u x - safetyAnchor f g h α u x, -∇ h x⟫ := by
      rw [inner_sub_safetyAnchor f g h α u hgrad (u x), ← controlledDrift_apply,
        ← derivativeOperator_apply]
      exact hact
    have hfeas : ⟪∇ h x, f x + approxSafetyProj f g h α u x⟫ +
        (1 / 2 : ℝ) * Matrix.trace ((g x)ᵀ * hessianMatrix h x * g x) ≥ -α (h x) := by
      rw [hiff, heq]; exact projSepHalfspace_mem_sepHalfspace hin_pos
    have hpyth : ∀ v, ⟪∇ h x, f x + v⟫ +
        (1 / 2 : ℝ) * Matrix.trace ((g x)ᵀ * hessianMatrix h x * g x) ≥ -α (h x) →
        ‖u x - approxSafetyProj f g h α u x‖ ^ 2 +
          ‖approxSafetyProj f g h α u x - v‖ ^ 2 ≤ ‖u x - v‖ ^ 2 := by
      intro v hv
      have hd := norm_projSepHalfspace_sub_sq_le_sub_norm_sq hin_pos ((hiff v).mp hv)
      rw [← heq, norm_sub_rev (approxSafetyProj f g h α u x) (u x)] at hd
      linarith
    rw [isPointwiseSafetyQPMinimizer_iff]
    exact ⟨⟨hfeas, fun v hv ↦ by
      linarith [hpyth v hv, sq_nonneg ‖approxSafetyProj f g h α u x - v‖]⟩, hpyth⟩

/-- Pointwise exponential-stability generator inequality `ℒ_{π̂_es(u)} V(x) ≤ c V(x)` whenever
`∇ V x ≠ 0` or `ℒ_u V(x) ≤ c V(x)`. -/
theorem derivativeOperator_approxExpStableProj_le {V : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∇ V x ≠ 0 ∨ derivativeOperator f g u V x ≤ c * V x) :
    derivativeOperator f g (approxExpStableProj f g V c u) V x ≤ c * V x := by
  have hqp := (approxExpStableProj_isPointwiseQPMinimizer f g hx).1
  rw [isPointwiseExpStableQPMinimizer_iff] at hqp
  rw [derivativeOperator_apply, controlledDrift_apply]
  exact hqp.1

/-- Pointwise zeroing-barrier safety inequality `-ℒ_{π̂_sf(u)} h(x) - α(h(x)) ≤ 0` whenever
`∇ h x ≠ 0` or `-ℒ_u h(x) - α(h(x)) ≤ 0`. -/
theorem derivativeOperator_approxSafetyProj_ge {h : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∇ h x ≠ 0 ∨ -derivativeOperator f g u h x - α (h x) ≤ 0) :
    -derivativeOperator f g (approxSafetyProj f g h α u) h x - α (h x) ≤ 0 := by
  have hqp := (approxSafetyProj_isPointwiseQPMinimizer f g hx).1
  rw [isPointwiseSafetyQPMinimizer_iff] at hqp
  rw [derivativeOperator_apply, controlledDrift_apply]
  linarith [hqp.1]

/-- **Uniform projection optimality**: whenever `approxExpStableProj f g V c u` belongs to
`expStableControllers f g V c Xset`, `‖u - π̂_es(u)‖` is bounded by `B` on `Xset`, and every
point of `Xset` satisfies `∇ V x ≠ 0` or `ℒ_u V(x) ≤ c V(x)`, `approxExpStableProj f g V c u`
is an `IsUniformProjMinimizer` onto `expStableControllers f g V c Xset` over `Xset`. -/
theorem approxExpStableProj_isUniformProjMinimizer {V : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ}
    {Xset : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hmem : approxExpStableProj f g V c u ∈ expStableControllers f g V c Xset)
    (hbdd : ∃ B : ℝ, ∀ x ∈ Xset, ‖u x - approxExpStableProj f g V c u x‖ ≤ B)
    (hreg : ∀ x ∈ Xset, ∇ V x ≠ 0 ∨ derivativeOperator f g u V x ≤ c * V x) :
    IsUniformProjMinimizer (expStableControllers f g V c Xset) Xset u
      (approxExpStableProj f g V c u) := by
  rw [isUniformProjMinimizer_iff]
  refine ⟨hmem, hbdd, fun v hv B hvB _ x hx ↦ ?_⟩
  have hv_es := ((isExpStableController_iff f g V c Xset v).mp
    ((mem_expStableControllers_iff f g V c Xset v).mp hv)).2 x hx
  rw [derivativeOperator_apply, controlledDrift_apply] at hv_es
  have hqp := ((approxExpStableProj_isPointwiseQPMinimizer f g (hreg x hx)).1)
  rw [isPointwiseExpStableQPMinimizer_iff] at hqp
  have hle := hqp.2 (v x) hv_es
  have hnorm : ‖u x - v x‖ ^ 2 ≤ B ^ 2 := by
    nlinarith [hvB x hx, norm_nonneg (u x - v x)]
  linarith

/-- **Uniform safety-projection optimality**: whenever `approxSafetyProj f g h α u` belongs to
`safeControllerSet f g h α Cset`, `‖u - π̂_sf(u)‖` is bounded by `B` on `Cset`, and every point
of `Cset` satisfies `∇ h x ≠ 0` or `-ℒ_u h(x) - α(h(x)) ≤ 0`, `approxSafetyProj f g h α u` is an
`IsUniformProjMinimizer` onto `safeControllerSet f g h α Cset` over `Cset`. -/
theorem approxSafetyProj_isUniformProjMinimizer {h : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ → ℝ}
    {Cset : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hmem : approxSafetyProj f g h α u ∈ safeControllerSet f g h α Cset)
    (hbdd : ∃ B : ℝ, ∀ x ∈ Cset, ‖u x - approxSafetyProj f g h α u x‖ ≤ B)
    (hreg : ∀ x ∈ Cset, ∇ h x ≠ 0 ∨ -derivativeOperator f g u h x - α (h x) ≤ 0) :
    IsUniformProjMinimizer (safeControllerSet f g h α Cset) Cset u
      (approxSafetyProj f g h α u) := by
  rw [isUniformProjMinimizer_iff]
  refine ⟨hmem, hbdd, fun v hv B hvB _ x hx ↦ ?_⟩
  have hv_sf := ((isSafeController_iff f g h α Cset v).mp
    ((mem_safeControllerSet_iff f g h α Cset v).mp hv)).2 x hx
  rw [derivativeOperator_apply, controlledDrift_apply] at hv_sf
  have hqp := ((approxSafetyProj_isPointwiseQPMinimizer f g (hreg x hx)).1)
  rw [isPointwiseSafetyQPMinimizer_iff] at hqp
  have hle := hqp.2 (v x) (by linarith)
  have hnorm : ‖u x - v x‖ ^ 2 ≤ B ^ 2 := by
    nlinarith [hvB x hx, norm_nonneg (u x - v x)]
  linarith

/-- Equilibrium preservation `π̂_es(u)(0) = 0` when `0` is an equilibrium, `u 0 = 0`, and
`V 0 = 0`. -/
theorem approxExpStableProj_zero_eq_zero {V : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hEq : IsEquilibrium f g 0) (hu0 : u 0 = 0) (hV0 : V 0 = 0) :
    approxExpStableProj f g V c u 0 = 0 := by
  rw [approxExpStableProj_apply, derivativeOperator_zero_at_equilibrium V hEq hu0, hV0, hu0]
  simp

/-- Strict inactivity `-ℒ_u h(0) - α(h(0)) < 0` of the safety residual at an interior equilibrium
`0` for a local class-`K` function `IsClassKOn α a` with `0 < h 0 < a`. -/
theorem safetyResidual_neg_at_equilibrium_on {h : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ → ℝ}
    {a : ℝ} {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hEq : IsEquilibrium f g 0) (hu0 : u 0 = 0) (hh0 : h 0 ∈ Set.Ioo 0 a)
    (hα : IsClassKOn α a) : -derivativeOperator f g u h 0 - α (h 0) < 0 := by
  rw [derivativeOperator_zero_at_equilibrium h hEq hu0, neg_zero, zero_sub, neg_lt_zero]
  exact hα.pos_of_pos hh0.1 hh0.2

/-- Strict inactivity `-ℒ_u h(0) - α(h(0)) < 0` of the safety residual at an interior equilibrium
`0` with `0 < h 0`, `u 0 = 0`, and canonical `ODE.IsClassK α`, making `∇ h 0 = 0` automatically
compatible. -/
theorem safetyResidual_neg_at_equilibrium {h : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hEq : IsEquilibrium f g 0) (hu0 : u 0 = 0) (hh0 : 0 < h 0) (hα : ODE.IsClassK α) :
    -derivativeOperator f g u h 0 - α (h 0) < 0 :=
  safetyResidual_neg_at_equilibrium_on f g hEq hu0 ⟨hh0, lt_add_one (h 0)⟩
    (isClassKOn_of_odeIsClassK hα (hh0.trans (lt_add_one (h 0))))

/-- Equilibrium preservation `π̂_sf(u)(0) = 0` when `0` is an equilibrium, `u 0 = 0`, and either
`0 ≤ α (h 0)` or `∇ h 0 = 0`. -/
theorem approxSafetyProj_zero_eq_zero {h : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hEq : IsEquilibrium f g 0) (hu0 : u 0 = 0) (h0 : 0 ≤ α (h 0) ∨ ∇ h 0 = 0) :
    approxSafetyProj f g h α u 0 = 0 := by
  have hL0 : derivativeOperator f g u h 0 = 0 := derivativeOperator_zero_at_equilibrium h hEq hu0
  rcases h0 with hα0 | hgrad0
  · have hle : -derivativeOperator f g u h 0 - α (h 0) ≤ 0 := by linarith
    rw [approxSafetyProj_apply, hu0, max_eq_left hle, zero_div, zero_smul, add_zero]
  · simp [approxSafetyProj_apply, hu0, hgrad0]

/-- When diffusion columns are orthogonal to `∇ h(x)`, the Itô-corrected safety projection
`itoApproxSafetyProj` coincides pointwise with the paper's unadjusted `approxSafetyProj`. -/
theorem itoApproxSafetyProj_eq_approxSafetyProj_of_tangent
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (htan : ∀ k : Fin r, ∑ i : Fin d, ∇ h x i * g x i k = 0) :
    itoApproxSafetyProj f g h α u x = approxSafetyProj f g h α u x := by
  simp [itoApproxSafetyProj_apply, itoSafetyResidual_apply, approxSafetyProj_apply, htan]

/-- Pointwise Itô-corrected zeroing-barrier safety inequality
`ℒ_{π̂_sf^Itô(u)} h(x) - (1 / (2 h(x))) ∑_k (∑_i ∂_i h(x) g_{ik}(x))² ≥ -α(h(x))` whenever
`∇ h x ≠ 0` or `itoSafetyResidual f g h α u x ≤ 0`. -/
theorem itoSafetyResidual_itoApproxSafetyProj_le {h : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∇ h x ≠ 0 ∨ itoSafetyResidual f g h α u x ≤ 0) :
    itoSafetyResidual f g h α (itoApproxSafetyProj f g h α u) x ≤ 0 := by
  rw [itoSafetyResidual_apply, itoApproxSafetyProj_def, derivativeOperator_add_right]
  simp only [inner_smul_right, real_inner_self_eq_norm_sq]
  rcases hx with hnz | hle
  · have hsq : ‖∇ h x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hnz)
    rw [div_mul_cancel₀ _ hsq]
    have hle_max : itoSafetyResidual f g h α u x ≤ max 0 (itoSafetyResidual f g h α u x) :=
      le_max_right _ _
    simp only [itoSafetyResidual_apply] at hle_max ⊢
    linarith
  · rw [max_eq_left hle, zero_div, zero_mul]
    rw [itoSafetyResidual_apply] at hle
    linarith

/-- Equilibrium preservation `π̂_sf^Itô(u)(0) = 0` when `0` is an equilibrium, `u 0 = 0`, and either
`0 ≤ α (h 0)` or `∇ h 0 = 0` (the Itô diffusion term vanishes at `0` since `g 0 = 0`). -/
theorem itoApproxSafetyProj_zero_eq_zero {h : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hEq : IsEquilibrium f g 0) (hu0 : u 0 = 0) (h0 : 0 ≤ α (h 0) ∨ ∇ h 0 = 0) :
    itoApproxSafetyProj f g h α u 0 = 0 := by
  have htan0 : ∀ k : Fin r, ∑ i : Fin d, ∇ h 0 i * g 0 i k = 0 := fun k ↦ by
    simp [hEq.diff_eq_zero]
  rw [itoApproxSafetyProj_eq_approxSafetyProj_of_tangent f g htan0]
  exact approxSafetyProj_zero_eq_zero f g hEq hu0 h0

end PointwiseProjection

/-! ### 2. Compact-domain Lipschitz combinators and repaired projection membership -/

section CompactProjectionMembership

private lemma locallyLipschitzOn_of_lipschitzOnWith {α β : Type*} [PseudoEMetricSpace α]
    [PseudoEMetricSpace β] {K : NNReal} {s : Set α} {φ : α → β}
    (hφ : LipschitzOnWith K φ s) : LocallyLipschitzOn s φ :=
  fun _ _ ↦ ⟨K, s, self_mem_nhdsWithin, hφ⟩

private lemma locallyLipschitzOn_prodMk {α β γ : Type*} [PseudoEMetricSpace α]
    [PseudoEMetricSpace β] [PseudoEMetricSpace γ] {s : Set α} {φ : α → β} {ψ : α → γ}
    (hφ : LocallyLipschitzOn s φ) (hψ : LocallyLipschitzOn s ψ) :
    LocallyLipschitzOn s (fun x ↦ (φ x, ψ x)) := fun x hx ↦ by
  obtain ⟨K₁, t₁, ht₁, hL₁⟩ := hφ hx
  obtain ⟨K₂, t₂, ht₂, hL₂⟩ := hψ hx
  exact ⟨max K₁ K₂, t₁ ∩ t₂, inter_mem ht₁ ht₂,
    (hL₁.mono inter_subset_left).prodMk (hL₂.mono inter_subset_right)⟩

private lemma locallyLipschitzOn_comp_contDiffAt {α E F : Type*} [PseudoEMetricSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set α} {φ : α → E} (hφ : LocallyLipschitzOn s φ) {G : E → F}
    (hG : ∀ x ∈ s, ContDiffAt ℝ 1 G (φ x)) : LocallyLipschitzOn s (fun x ↦ G (φ x)) := by
  intro x hx
  obtain ⟨Kφ, t, ht, hLφ⟩ := hφ hx
  obtain ⟨KG, u, hu, hLG⟩ := (hG x hx).exists_lipschitzOnWith
  have hpre : φ ⁻¹' u ∈ 𝓝[s] x := (hφ.continuousOn x hx).preimage_mem_nhdsWithin hu
  refine ⟨KG * Kφ, t ∩ (φ ⁻¹' u), inter_mem ht hpre, ?_⟩
  exact hLG.comp (hLφ.mono inter_subset_left) fun y hy ↦ hy.2

private lemma locallyLipschitzOn_sum {α : Type*} [PseudoEMetricSpace α] {ι : Type*}
    {s : Set α} (I : Finset ι) {φ : ι → α → ℝ}
    (hφ : ∀ i ∈ I, LocallyLipschitzOn s (φ i)) :
    LocallyLipschitzOn s (fun x ↦ ∑ i ∈ I, φ i x) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (LocallyLipschitz.const (0 : ℝ)).locallyLipschitzOn
  | @insert a I ha ih =>
    have hstep := (hφ a (Finset.mem_insert_self a I)).add
      (ih fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using hstep

private lemma locallyLipschitzOn_hessianMatrix_of_contDiff3 {d : ℕ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 3 V)
    (s : Set (EuclideanSpace ℝ (Fin d))) :
    LocallyLipschitzOn s (hessianMatrix V) := by
  have hf2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ V)) :=
    (hV.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
  have hc1 : ContDiff ℝ 1 (fun x (j k : Fin d) ↦ hessianMatrix V x j k) :=
    contDiff_pi.mpr fun j ↦ contDiff_pi.mpr fun k ↦ by
      simpa [hessianMatrix_apply] using ((hf2.clm_apply contDiff_const).clm_apply contDiff_const)
  intro x₀ hx₀
  obtain ⟨K, t, ht, hL⟩ := hc1.locallyLipschitz.locallyLipschitzOn hx₀
  refine ⟨K, t, ht, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul] at hL ⊢
  intro x hx y hy
  exact hL x hx y hy

private lemma locallyLipschitzOn_matrix_entry {d r : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ} {Kg : NNReal}
    (hg : LipschitzOnWith Kg g s) (j : Fin d) (i : Fin r) :
    LocallyLipschitzOn s (fun x ↦ g x j i) := by
  refine locallyLipschitzOn_of_lipschitzOnWith (K := Kg) ?_
  rw [lipschitzOnWith_iff_dist_le_mul] at hg ⊢
  intro x hx y hy
  exact ((dist_le_pi_dist (g x j) (g y j) i).trans (dist_le_pi_dist (g x) (g y) j)).trans
    (hg x hx y hy)

private lemma locallyLipschitzOn_derivativeOperator_of_c2_lipHess {d r : ℕ}
    {f u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {s : Set (EuclideanSpace ℝ (Fin d))}
    (hV : ContDiff ℝ 2 V) (hHV : LocallyLipschitzOn s (hessianMatrix V))
    {Kf Kg Ku : NNReal} (hf : LipschitzOnWith Kf f s)
    (hg : LipschitzOnWith Kg g s) (hu : LipschitzOnWith Ku u s) :
    LocallyLipschitzOn s (derivativeOperator f g u V) := by
  have hgradV : LocallyLipschitzOn s (∇ V) :=
    (hV.gradient_right (m := 1) (by norm_num)).locallyLipschitz.locallyLipschitzOn
  have hfu : LocallyLipschitzOn s (controlledDrift f u) := by
    simpa [controlledDrift_def] using
      (locallyLipschitzOn_of_lipschitzOnWith hf).add (locallyLipschitzOn_of_lipschitzOnWith hu)
  have hdrift : LocallyLipschitzOn s (fun x ↦ ⟪∇ V x, controlledDrift f u x⟫) :=
    locallyLipschitzOn_comp_contDiffAt (locallyLipschitzOn_prodMk hgradV hfu)
      fun _ _ ↦ contDiffAt_inner (𝕜 := ℝ)
  have hg_entry : ∀ (j : Fin d) (i : Fin r), LocallyLipschitzOn s (fun x ↦ g x j i) :=
    locallyLipschitzOn_matrix_entry hg
  have hH_entry : ∀ j k : Fin d, LocallyLipschitzOn s (fun x ↦ hessianMatrix V x j k) := by
    intro j k x₀ hx₀
    obtain ⟨KH, t, ht, hLH⟩ := hHV hx₀
    refine ⟨KH, t, ht, ?_⟩
    rw [lipschitzOnWith_iff_dist_le_mul] at hLH ⊢
    intro x hx y hy
    exact ((dist_le_pi_dist (hessianMatrix V x j) (hessianMatrix V y j) k).trans
      (dist_le_pi_dist (hessianMatrix V x) (hessianMatrix V y) j)).trans (hLH x hx y hy)
  have hmul : ∀ {a b : EuclideanSpace ℝ (Fin d) → ℝ},
      LocallyLipschitzOn s a → LocallyLipschitzOn s b →
        LocallyLipschitzOn s (fun x ↦ a x * b x) := fun ha hb ↦
    locallyLipschitzOn_comp_contDiffAt (locallyLipschitzOn_prodMk ha hb)
      fun _ _ ↦ contDiff_mul.contDiffAt
  have htrace : LocallyLipschitzOn s (fun x ↦ Matrix.trace ((g x)ᵀ * hessianMatrix V x * g x)) := by
    have heq : (fun x ↦ Matrix.trace ((g x)ᵀ * hessianMatrix V x * g x)) =
        fun x ↦ ∑ i : Fin r, ∑ j : Fin d, ∑ k : Fin d,
          g x j i * hessianMatrix V x j k * g x k i := by
      ext x
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
    rw [heq]
    exact locallyLipschitzOn_sum Finset.univ fun i _ ↦
      locallyLipschitzOn_sum Finset.univ fun j _ ↦
        locallyLipschitzOn_sum Finset.univ fun k _ ↦
          hmul (hmul (hg_entry j i) (hH_entry j k)) (hg_entry k i)
  have hhalf := hmul (LocallyLipschitz.const (1 / 2 : ℝ)).locallyLipschitzOn htrace
  simpa [derivativeOperator_def] using hdrift.add hhalf

private lemma locallyLipschitzOn_derivativeOperator {d r : ℕ}
    {f u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {s : Set (EuclideanSpace ℝ (Fin d))}
    (hV : ContDiff ℝ 3 V) {Kf Kg Ku : NNReal}
    (hf : LipschitzOnWith Kf f s) (hg : LipschitzOnWith Kg g s) (hu : LipschitzOnWith Ku u s) :
    LocallyLipschitzOn s (derivativeOperator f g u V) :=
  locallyLipschitzOn_derivativeOperator_of_c2_lipHess (hV.of_le (by norm_num))
    (locallyLipschitzOn_hessianMatrix_of_contDiff3 hV s) hf hg hu

private lemma locallyLipschitzOn_itoSafetyResidual {d r : ℕ}
    {f u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ → ℝ} {Kset : Set (EuclideanSpace ℝ (Fin d))}
    (hKset : IsCompact Kset) (hpos : Kset ⊆ safeStrictRegion h) (hh : ContDiff ℝ 2 h)
    (hLh : LocallyLipschitzOn Kset (derivativeOperator f g u h))
    {Kg Kα : NNReal} (hg : LipschitzOnWith Kg g Kset) (hα : LipschitzOnWith Kα α (h '' Kset)) :
    LocallyLipschitzOn Kset (itoSafetyResidual f g h α u) := by
  have h_loc : LocallyLipschitzOn Kset h :=
    (hh.of_le (by norm_num)).locallyLipschitz.locallyLipschitzOn
  obtain ⟨Kh, hKh⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hKset h_loc
  have hαh : LocallyLipschitzOn Kset (fun x ↦ α (h x)) :=
    locallyLipschitzOn_of_lipschitzOnWith (hα.comp hKh (mapsTo_image h Kset))
  have hv : LocallyLipschitzOn Kset (∇ h) :=
    (hh.gradient_right (m := 1) (by norm_num)).locallyLipschitz.locallyLipschitzOn
  have hv_coord : ∀ i : Fin d, LocallyLipschitzOn Kset (fun x ↦ ∇ h x i) := by
    intro i x₀ hx₀
    obtain ⟨Kv, t, ht, hLv⟩ := hv hx₀
    refine ⟨Kv, t, ht, ?_⟩
    rw [lipschitzOnWith_iff_dist_le_mul] at hLv ⊢
    intro x hx y hy
    have hcoord : dist (∇ h x i) (∇ h y i) ≤ dist (∇ h x) (∇ h y) := by
      simpa only [dist_eq_norm, PiLp.sub_apply] using PiLp.norm_apply_le (∇ h x - ∇ h y) i
    exact hcoord.trans (hLv x hx y hy)
  have hg_entry : ∀ (j : Fin d) (i : Fin r), LocallyLipschitzOn Kset (fun x ↦ g x j i) :=
    locallyLipschitzOn_matrix_entry hg
  have hmul : ∀ {a b : EuclideanSpace ℝ (Fin d) → ℝ},
      LocallyLipschitzOn Kset a → LocallyLipschitzOn Kset b →
        LocallyLipschitzOn Kset (fun x ↦ a x * b x) := fun ha hb ↦
    locallyLipschitzOn_comp_contDiffAt (locallyLipschitzOn_prodMk ha hb)
      fun _ _ ↦ contDiff_mul.contDiffAt
  have hdiff_norm : LocallyLipschitzOn Kset
      (fun x ↦ ∑ k : Fin r, (∑ i : Fin d, ∇ h x i * g x i k) ^ 2) := by
    refine locallyLipschitzOn_sum Finset.univ fun k _ ↦ ?_
    have hinner : LocallyLipschitzOn Kset (fun x ↦ ∑ i : Fin d, ∇ h x i * g x i k) :=
      locallyLipschitzOn_sum Finset.univ fun i _ ↦ hmul (hv_coord i) (hg_entry i k)
    have hsq : (fun x ↦ (∑ i : Fin d, ∇ h x i * g x i k) ^ 2) =
        fun x ↦ (∑ i : Fin d, ∇ h x i * g x i k) * (∑ i : Fin d, ∇ h x i * g x i k) := by
      ext x; ring
    rw [hsq]
    exact hmul hinner hinner
  have hinv : LocallyLipschitzOn Kset (fun x ↦ (1 : ℝ) / (2 * h x)) := by
    have h2h : LocallyLipschitzOn Kset (fun x ↦ 2 * h x) :=
      hmul (LocallyLipschitz.const (2 : ℝ)).locallyLipschitzOn h_loc
    have heq : (fun x ↦ (1 : ℝ) / (2 * h x)) = fun x ↦ (2 * h x)⁻¹ := by ext x; simp
    rw [heq]
    refine locallyLipschitzOn_comp_contDiffAt h2h fun x hx ↦ ?_
    have hne : h x ≠ 0 := ((mem_safeStrictRegion_iff h x).mp (hpos hx)).ne'
    exact contDiffAt_inv ℝ (mul_ne_zero two_ne_zero hne)
  simpa [itoSafetyResidual_def] using (hLh.neg.add (hmul hinv hdiff_norm)).sub hαh

private lemma exists_lipschitzOnWith_max_div_norm_sq_smul {d : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : IsCompact s)
    {r : EuclideanSpace ℝ (Fin d) → ℝ} {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hr : LocallyLipschitzOn s r) (hv : LocallyLipschitzOn s v)
    (hloc : ∀ x ∈ s, (∀ᶠ y in 𝓝[s] x, r y ≤ 0) ∨ v x ≠ 0) :
    ∃ K : NNReal, LipschitzOnWith K (fun x ↦ (max 0 (r x) / ‖v x‖ ^ 2) • v x) s := by
  refine LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs fun x₀ hx₀ ↦ ?_
  rcases hloc x₀ hx₀ with hnonpos | hv0
  · refine ⟨0, {y ∈ s | r y ≤ 0}, ?_, ?_⟩
    · filter_upwards [self_mem_nhdsWithin, hnonpos] with y hy hle using ⟨hy, hle⟩
    · exact (LipschitzOnWith.zero_iff _).mpr fun x hx y hy ↦ by
        simp [max_eq_left hx.2, max_eq_left hy.2]
  · have hm : LocallyLipschitzOn s (fun x ↦ max 0 (r x)) := fun x hx ↦ by
      obtain ⟨Kr, t, ht, hLr⟩ := hr hx
      exact ⟨1 * Kr, t, ht, (LipschitzWith.const_max LipschitzWith.id 0).comp_lipschitzOnWith hLr⟩
    have hpair := locallyLipschitzOn_prodMk hm hv
    obtain ⟨Kp, tp, htp, hLp⟩ := hpair hx₀
    have hnz : ⟪v x₀, v x₀⟫ ≠ 0 := inner_self_ne_zero.mpr hv0
    have hG : ContDiffAt ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ (p.1 / ⟪p.2, p.2⟫) • p.2)
        (max 0 (r x₀), v x₀) :=
      (contDiffAt_fst.div (ContDiffAt.inner ℝ contDiffAt_snd contDiffAt_snd) hnz).smul
        contDiffAt_snd
    obtain ⟨KG, u, hu, hLG⟩ := hG.exists_lipschitzOnWith
    set φ : EuclideanSpace ℝ (Fin d) → ℝ × EuclideanSpace ℝ (Fin d) := fun x ↦ (max 0 (r x), v x)
    have hpre : φ ⁻¹' u ∈ 𝓝[s] x₀ := (hpair.continuousOn x₀ hx₀).preimage_mem_nhdsWithin hu
    set nb := tp ∩ (φ ⁻¹' u)
    have hcomp : LipschitzOnWith (KG * Kp)
        ((fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ (p.1 / ⟪p.2, p.2⟫) • p.2) ∘ φ) nb :=
      hLG.comp (hLp.mono inter_subset_left) fun y hy ↦ hy.2
    refine ⟨KG * Kp, nb, inter_mem htp hpre, ?_⟩
    simpa only [Function.comp_def, φ, real_inner_self_eq_norm_sq] using hcomp

/-- Sharp `C^{2,1}` compact-domain membership `π̂_es(u) ∈ U_es(V, Xset)` when `V` is `C²` with
locally Lipschitz Hessian on compact `Xset`, `f, g, u` are Lipschitz on `Xset`, and every point
of `Xset` either has a neighborhood in `Xset` where `ℒ_u V ≤ c V` or has `∇ V x ≠ 0`. -/
theorem approxExpStableProj_mem_expStableControllers_of_c2_lipHess {d r : ℕ}
    {f u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ} {Xset : Set (EuclideanSpace ℝ (Fin d))}
    (hXset : IsCompact Xset) (hV : ContDiff ℝ 2 V) (hHV : LocallyLipschitzOn Xset (hessianMatrix V))
    {Kf Kg Ku : NNReal} (hf : LipschitzOnWith Kf f Xset) (hg : LipschitzOnWith Kg g Xset)
    (hu : LipschitzOnWith Ku u Xset)
    (hreg : ∀ x ∈ Xset,
      (∀ᶠ y in 𝓝[Xset] x, derivativeOperator f g u V y ≤ c * V y) ∨ ∇ V x ≠ 0) :
    approxExpStableProj f g V c u ∈ expStableControllers f g V c Xset := by
  rw [mem_expStableControllers_iff, isExpStableController_iff]
  have hLV := locallyLipschitzOn_derivativeOperator_of_c2_lipHess hV hHV hf hg hu
  have hcV : LocallyLipschitzOn Xset (fun x ↦ c * V x) :=
    (contDiff_const.mul (hV.of_le (by norm_num))).locallyLipschitz.locallyLipschitzOn
  have hr : LocallyLipschitzOn Xset (fun x ↦ derivativeOperator f g u V x - c * V x) :=
    hLV.sub hcV
  have hv : LocallyLipschitzOn Xset (∇ V) :=
    (hV.gradient_right (m := 1) (by norm_num)).locallyLipschitz.locallyLipschitzOn
  have hloc : ∀ x ∈ Xset,
      (∀ᶠ y in 𝓝[Xset] x, derivativeOperator f g u V y - c * V y ≤ 0) ∨ ∇ V x ≠ 0 := by
    intro x hx
    rcases hreg x hx with hle | hnz
    · left; filter_upwards [hle] with y hy using sub_nonpos.mpr hy
    · exact Or.inr hnz
  obtain ⟨Kcorr, hcorr⟩ := exists_lipschitzOnWith_max_div_norm_sq_smul hXset hr hv hloc
  refine ⟨⟨Ku + Kcorr, ?_⟩, fun x hx ↦ ?_⟩
  · simpa [approxExpStableProj_def] using hu.sub hcorr
  · refine derivativeOperator_approxExpStableProj_le f g ?_
    rcases hreg x hx with hle | hnz
    · exact Or.inr (hle.self_of_nhdsWithin hx)
    · exact Or.inl hnz

/-- Compact-domain membership `π̂_es(u) ∈ U_es(V, Xset)` when `V` is `C³`, `f, g, u` are Lipschitz
on `Xset`, and every point of `Xset` either has a neighborhood in `Xset` where `ℒ_u V ≤ c V` or
has `∇ V x ≠ 0`. -/
theorem approxExpStableProj_mem_expStableControllers {d r : ℕ}
    {f u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ} {Xset : Set (EuclideanSpace ℝ (Fin d))}
    (hXset : IsCompact Xset) (hV : ContDiff ℝ 3 V) {Kf Kg Ku : NNReal}
    (hf : LipschitzOnWith Kf f Xset) (hg : LipschitzOnWith Kg g Xset)
    (hu : LipschitzOnWith Ku u Xset)
    (hreg : ∀ x ∈ Xset,
      (∀ᶠ y in 𝓝[Xset] x, derivativeOperator f g u V y ≤ c * V y) ∨ ∇ V x ≠ 0) :
    approxExpStableProj f g V c u ∈ expStableControllers f g V c Xset :=
  approxExpStableProj_mem_expStableControllers_of_c2_lipHess hXset (hV.of_le (by norm_num))
    (locallyLipschitzOn_hessianMatrix_of_contDiff3 hV Xset) hf hg hu hreg

/-- Active-locus specialization of `approxExpStableProj_mem_expStableControllers` when `∇ V x ≠ 0`
wherever `0 ≤ ℒ_u V(x) - c V(x)` on compact `Xset`. -/
theorem approxExpStableProj_mem_expStableControllers_of_active_grad_ne_zero {d r : ℕ}
    {f u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ} {Xset : Set (EuclideanSpace ℝ (Fin d))}
    (hXset : IsCompact Xset) (hV : ContDiff ℝ 3 V) {Kf Kg Ku : NNReal}
    (hf : LipschitzOnWith Kf f Xset) (hg : LipschitzOnWith Kg g Xset)
    (hu : LipschitzOnWith Ku u Xset)
    (hgrad : ∀ x ∈ Xset, 0 ≤ derivativeOperator f g u V x - c * V x → ∇ V x ≠ 0) :
    approxExpStableProj f g V c u ∈ expStableControllers f g V c Xset := by
  refine approxExpStableProj_mem_expStableControllers hXset hV hf hg hu fun x hx ↦ ?_
  by_cases h0 : 0 ≤ derivativeOperator f g u V x - c * V x
  · exact Or.inr (hgrad x hx h0)
  · left
    have hLV := locallyLipschitzOn_derivativeOperator hV hf hg hu
    have hcV : LocallyLipschitzOn Xset (fun x ↦ c * V x) :=
      (contDiff_const.mul (hV.of_le (by norm_num))).locallyLipschitz.locallyLipschitzOn
    have hev := ((hLV.sub hcV).continuousOn x hx).eventually (Iio_mem_nhds (lt_of_not_ge h0))
    filter_upwards [hev] with y hy using le_of_lt (sub_neg.mp hy)

/-- Sharp `C^{2,1}` compact-domain membership `π̂_sf(u) ∈ U_sf(α, Cset)` when `h` is `C²` with
locally Lipschitz Hessian on compact `Cset`, `f, g, u` are Lipschitz on `Cset`, `α` is Lipschitz on
`h '' Cset`, and every point of `Cset` either has a neighborhood in `Cset` where
`-ℒ_u h(y) - α(h(y)) ≤ 0` or has `∇ h x ≠ 0`. -/
theorem approxSafetyProj_mem_safeControllerSet_of_c2_lipHess {d r : ℕ}
    {f u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ → ℝ} {Cset : Set (EuclideanSpace ℝ (Fin d))}
    (hCset : IsCompact Cset) (hh : ContDiff ℝ 2 h) (hHh : LocallyLipschitzOn Cset (hessianMatrix h))
    {Kf Kg Ku Kα : NNReal} (hf : LipschitzOnWith Kf f Cset) (hg : LipschitzOnWith Kg g Cset)
    (hu : LipschitzOnWith Ku u Cset) (hα : LipschitzOnWith Kα α (h '' Cset))
    (hreg : ∀ x ∈ Cset,
      (∀ᶠ y in 𝓝[Cset] x, -derivativeOperator f g u h y - α (h y) ≤ 0) ∨ ∇ h x ≠ 0) :
    approxSafetyProj f g h α u ∈ safeControllerSet f g h α Cset := by
  rw [mem_safeControllerSet_iff, isSafeController_iff]
  have hLh := locallyLipschitzOn_derivativeOperator_of_c2_lipHess hh hHh hf hg hu
  obtain ⟨Kh, hKh⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hCset
    (hh.of_le (by norm_num)).locallyLipschitz.locallyLipschitzOn
  have hαh : LocallyLipschitzOn Cset (fun x ↦ α (h x)) :=
    locallyLipschitzOn_of_lipschitzOnWith (hα.comp hKh (mapsTo_image h Cset))
  have hr : LocallyLipschitzOn Cset (fun x ↦ -derivativeOperator f g u h x - α (h x)) :=
    hLh.neg.sub hαh
  have hv : LocallyLipschitzOn Cset (∇ h) :=
    (hh.gradient_right (m := 1) (by norm_num)).locallyLipschitz.locallyLipschitzOn
  obtain ⟨Kcorr, hcorr⟩ := exists_lipschitzOnWith_max_div_norm_sq_smul hCset hr hv hreg
  refine ⟨⟨Ku + Kcorr, ?_⟩, fun x hx ↦ ?_⟩
  · simpa [approxSafetyProj_def] using hu.add hcorr
  · refine derivativeOperator_approxSafetyProj_ge f g ?_
    rcases hreg x hx with hle | hnz
    · exact Or.inr (hle.self_of_nhdsWithin hx)
    · exact Or.inl hnz

/-- Compact-domain membership `π̂_sf(u) ∈ U_sf(α, Cset)` when `h` is `C³`, `f, g, u` are Lipschitz
on `Cset`, `α` is Lipschitz on `h '' Cset`, and every point of `Cset` either has a neighborhood in
`Cset` where `-ℒ_u h(y) - α(h(y)) ≤ 0` or has `∇ h x ≠ 0`. -/
theorem approxSafetyProj_mem_safeControllerSet_of_nhds {d r : ℕ}
    {f u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ → ℝ} {Cset : Set (EuclideanSpace ℝ (Fin d))}
    (hCset : IsCompact Cset) (hh : ContDiff ℝ 3 h) {Kf Kg Ku Kα : NNReal}
    (hf : LipschitzOnWith Kf f Cset) (hg : LipschitzOnWith Kg g Cset)
    (hu : LipschitzOnWith Ku u Cset) (hα : LipschitzOnWith Kα α (h '' Cset))
    (hreg : ∀ x ∈ Cset,
      (∀ᶠ y in 𝓝[Cset] x, -derivativeOperator f g u h y - α (h y) ≤ 0) ∨ ∇ h x ≠ 0) :
    approxSafetyProj f g h α u ∈ safeControllerSet f g h α Cset :=
  approxSafetyProj_mem_safeControllerSet_of_c2_lipHess hCset (hh.of_le (by norm_num))
    (locallyLipschitzOn_hessianMatrix_of_contDiff3 hh Cset) hf hg hu hα hreg

/-- Compact-domain membership `π̂_sf(u) ∈ U_sf(α, Cset)` when `h` is `C³`, `f, g, u` are Lipschitz
on `Cset`, `α` is Lipschitz on `h '' Cset`, and `∇ h x ≠ 0` wherever the safety constraint is
active (`0 ≤ -ℒ_u h(x) - α(h(x))`). -/
theorem approxSafetyProj_mem_safeControllerSet {d r : ℕ}
    {f u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ → ℝ} {Cset : Set (EuclideanSpace ℝ (Fin d))}
    (hCset : IsCompact Cset) (hh : ContDiff ℝ 3 h) {Kf Kg Ku Kα : NNReal}
    (hf : LipschitzOnWith Kf f Cset) (hg : LipschitzOnWith Kg g Cset)
    (hu : LipschitzOnWith Ku u Cset) (hα : LipschitzOnWith Kα α (h '' Cset))
    (hgrad : ∀ x ∈ Cset, 0 ≤ -derivativeOperator f g u h x - α (h x) → ∇ h x ≠ 0) :
    approxSafetyProj f g h α u ∈ safeControllerSet f g h α Cset := by
  refine approxSafetyProj_mem_safeControllerSet_of_nhds hCset hh hf hg hu hα fun x hx ↦ ?_
  by_cases h0 : 0 ≤ -derivativeOperator f g u h x - α (h x)
  · exact Or.inr (hgrad x hx h0)
  · left
    have hLh := locallyLipschitzOn_derivativeOperator hh hf hg hu
    obtain ⟨Kh, hKh⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hCset
      (hh.of_le (by norm_num)).locallyLipschitz.locallyLipschitzOn
    have hαh : LocallyLipschitzOn Cset (fun x ↦ α (h x)) :=
      locallyLipschitzOn_of_lipschitzOnWith (hα.comp hKh (mapsTo_image h Cset))
    have hev := ((hLh.neg.sub hαh).continuousOn x hx).eventually
      (Iio_mem_nhds (lt_of_not_ge h0))
    filter_upwards [hev] with y hy using le_of_lt hy

/-- Sharp `C^{2,1}` compact interior-domain Lipschitz continuity of `itoApproxSafetyProj` on any
compact `K ⊆ safeStrictRegion h` (`0 < h x` on `K`). -/
theorem itoApproxSafetyProj_lipschitzOnWith_of_c2_lipHess {d r : ℕ}
    {f u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ → ℝ} {Kset : Set (EuclideanSpace ℝ (Fin d))}
    (hKset : IsCompact Kset) (hpos : Kset ⊆ safeStrictRegion h)
    (hh : ContDiff ℝ 2 h) (hHh : LocallyLipschitzOn Kset (hessianMatrix h))
    {Kf Kg Ku Kα : NNReal} (hf : LipschitzOnWith Kf f Kset) (hg : LipschitzOnWith Kg g Kset)
    (hu : LipschitzOnWith Ku u Kset) (hα : LipschitzOnWith Kα α (h '' Kset))
    (hreg : ∀ x ∈ Kset,
      (∀ᶠ y in 𝓝[Kset] x, itoSafetyResidual f g h α u y ≤ 0) ∨ ∇ h x ≠ 0) :
    ∃ K : NNReal, LipschitzOnWith K (itoApproxSafetyProj f g h α u) Kset := by
  have hr := locallyLipschitzOn_itoSafetyResidual hKset hpos hh
    (locallyLipschitzOn_derivativeOperator_of_c2_lipHess hh hHh hf hg hu) hg hα
  have hv : LocallyLipschitzOn Kset (∇ h) :=
    (hh.gradient_right (m := 1) (by norm_num)).locallyLipschitz.locallyLipschitzOn
  obtain ⟨Kcorr, hcorr⟩ := exists_lipschitzOnWith_max_div_norm_sq_smul hKset hr hv hreg
  refine ⟨Ku + Kcorr, ?_⟩
  simpa [itoApproxSafetyProj_def] using hu.add hcorr

/-- Compact interior-domain Lipschitz continuity of `itoApproxSafetyProj` on
`Kset ⊆ safeStrictRegion h` when `h` is `C³`, `f, g, u` are Lipschitz on `Kset`, `α` is Lipschitz
on `h '' Kset`, and `∇ h x ≠ 0` on the active locus. -/
theorem itoApproxSafetyProj_lipschitzOnWith {d r : ℕ}
    {f u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ → ℝ} {Kset : Set (EuclideanSpace ℝ (Fin d))}
    (hKset : IsCompact Kset) (hpos : Kset ⊆ safeStrictRegion h) (hh : ContDiff ℝ 3 h)
    {Kf Kg Ku Kα : NNReal} (hf : LipschitzOnWith Kf f Kset) (hg : LipschitzOnWith Kg g Kset)
    (hu : LipschitzOnWith Ku u Kset) (hα : LipschitzOnWith Kα α (h '' Kset))
    (hgrad : ∀ x ∈ Kset, 0 ≤ itoSafetyResidual f g h α u x → ∇ h x ≠ 0) :
    ∃ K : NNReal, LipschitzOnWith K (itoApproxSafetyProj f g h α u) Kset := by
  refine itoApproxSafetyProj_lipschitzOnWith_of_c2_lipHess hKset hpos (hh.of_le (by norm_num))
    (locallyLipschitzOn_hessianMatrix_of_contDiff3 hh Kset) hf hg hu hα fun x hx ↦ ?_
  by_cases h0 : 0 ≤ itoSafetyResidual f g h α u x
  · exact Or.inr (hgrad x hx h0)
  · left
    have hr := locallyLipschitzOn_itoSafetyResidual hKset hpos (hh.of_le (by norm_num))
      (locallyLipschitzOn_derivativeOperator hh hf hg hu) hg hα
    have hev := (hr.continuousOn x hx).eventually (Iio_mem_nhds (lt_of_not_ge h0))
    filter_upwards [hev] with y hy using le_of_lt hy

end CompactProjectionMembership

end
end Papers.arxiv_2405_11406
end
