module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoxi Jia, Kai Wang, "Convergence analysis
   of nonmonotone proximal gradient methods under local Lipschitz continuity and
   Kurdyka–Łojasiewicz property", arXiv:2411.19256v2, https://arxiv.org/abs/2411.19256v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19256.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Standing Assumptions and Proximal Subproblem Infrastructure

This module formalizes Assumption 3.2 (`\label{Ass:ProxGradNonMonotone}`) and the shared proximal
subproblem and backtracking machinery used by both Algorithm 3.1 (average line search) and
Algorithm 4.1 (max line search) in `NMG.tex`, proved under standard
Lean axioms.

## Main declarations

- **Standing assumptions**: `Papers.«arxiv-2411.19256».ProxGradAssumptions` and projections.
- **Proximal subproblem**: `Papers.«arxiv-2411.19256».proxLinearModel`,
  `exists_isMinOn_proxLinearModel`, `mem_effDom_of_isMinOn_proxLinearModel`,
  `proxLinearModel_real_le_of_isMinOn`, `proxLinearModel_step_le_zero_of_isMinOn`,
  `subproblem_mem_innerFrechetSubdiff`, `subproblem_mem_innerLimitingSubdiff`,
  `subproblem_residual_mem_innerLimitingSubdiff`, `norm_sub_le_of_proxLinearModel_min`.
- **Local Lipschitz continuity, smooth descent, and backtracking**:
  `exists_lipschitzOnWith_gradient_of_isCompact`, `lipschitzOnWith_gradient_closedBall`,
  `smooth_descent_bound_of_lipschitzOnWith_convex`, `smooth_descent_bound_of_lipschitzOnWith`,
  `subproblem_value_increase_le`, `exists_backtracking_step`, `rejected_step_grad_diff_gt`,
  `rejected_step_stepsize_lt_of_lipschitzOnWith`, `exists_stepsize_bound_on_ball`.

## Source correspondence

Anchored to `NMG.tex` (`arXiv:2411.19256`):
- Section 3, Assumption 3.2 (`\label{Ass:ProxGradNonMonotone}`, lines 424–432):
  `ProxGradAssumptions`.
- Proximal subproblems (`\label{Eq:NonSubki}`, `\label{Eq:maxNonSubki}`, lines 402–438, 545–614,
  1691–1703): `proxLinearModel`, `exists_isMinOn_proxLinearModel`,
  `norm_sub_le_of_proxLinearModel_min`, `exists_backtracking_step`,
  `rejected_step_grad_diff_gt`, `exists_stepsize_bound_on_ball`.

-/

public section

open Filter Set
open scoped Topology NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_19256

section ProximalSubproblem

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Standing composite assumptions for nonmonotone proximal gradient methods on `min_x f(x) + g(x)`:
`f` is `C¹` with locally Lipschitz gradient, `g` is lower semicontinuous and bounded below by an
affine function, and `compositeObj f g` is bounded below on `effDom g`. -/
def ProxGradAssumptions (f : X → ℝ) (g : X → EReal) : Prop :=
  ContDiff ℝ 1 f ∧
    LowerSemicontinuous g ∧
    BddBelow ((fun x ↦ (compositeObj f g x).toReal) '' effDom g) ∧
    (∃ (a : X) (β : ℝ), ∀ x, (((⟪a, x⟫ + β : ℝ) : EReal) ≤ g x)) ∧
    LocallyLipschitz (gradient f)

/-- Definitional unfolding of `ProxGradAssumptions`. -/
theorem proxGradAssumptions_def (f : X → ℝ) (g : X → EReal) :
    ProxGradAssumptions f g =
      (ContDiff ℝ 1 f ∧
        LowerSemicontinuous g ∧
        BddBelow ((fun x ↦ (compositeObj f g x).toReal) '' effDom g) ∧
        (∃ (a : X) (β : ℝ), ∀ x, (((⟪a, x⟫ + β : ℝ) : EReal) ≤ g x)) ∧
        LocallyLipschitz (gradient f)) := by rfl

/-- Simplification characterization of `ProxGradAssumptions`. -/
@[simp, grind =]
theorem proxGradAssumptions_iff {f : X → ℝ} {g : X → EReal} :
    ProxGradAssumptions f g ↔
      ContDiff ℝ 1 f ∧
        LowerSemicontinuous g ∧
        BddBelow ((fun x ↦ (compositeObj f g x).toReal) '' effDom g) ∧
        (∃ (a : X) (β : ℝ), ∀ x, (((⟪a, x⟫ + β : ℝ) : EReal) ≤ g x)) ∧
        LocallyLipschitz (gradient f) := by rfl

namespace ProxGradAssumptions

/-- `C¹` smoothness of `f`. -/
theorem contDiff_f {f : X → ℝ} {g : X → EReal} (h : ProxGradAssumptions f g) :
    ContDiff ℝ 1 f := by exact h.1

/-- Global differentiability of `f`. -/
theorem differentiable_f {f : X → ℝ} {g : X → EReal} (h : ProxGradAssumptions f g) :
    Differentiable ℝ f := h.contDiff_f.differentiable one_ne_zero

/-- Continuity of `f`. -/
theorem continuous_f {f : X → ℝ} {g : X → EReal} (h : ProxGradAssumptions f g) :
    Continuous f := h.contDiff_f.continuous

/-- Lower semicontinuity of `g`. -/
theorem lsc_g {f : X → ℝ} {g : X → EReal} (h : ProxGradAssumptions f g) :
    LowerSemicontinuous g := by exact h.2.1

/-- Lower boundedness of `compositeObj f g` on `effDom g`. -/
theorem bddBelow_q {f : X → ℝ} {g : X → EReal} (h : ProxGradAssumptions f g) :
    BddBelow ((fun x ↦ (compositeObj f g x).toReal) '' effDom g) := by exact h.2.2.1

/-- Existence of a finite real lower bound `qInf` for `(compositeObj f g x).toReal` on
`effDom g`. -/
theorem exists_lower_bound_q {f : X → ℝ} {g : X → EReal} (h : ProxGradAssumptions f g) :
    ∃ qInf : ℝ, ∀ x ∈ effDom g, qInf ≤ (compositeObj f g x).toReal := by
  obtain ⟨qInf, hq⟩ := h.bddBelow_q
  exact ⟨qInf, fun x hx ↦ hq ⟨x, hx, rfl⟩⟩

/-- Existence of an affine minorant `x ↦ ⟪a, x⟫ + β` for `g`. -/
theorem exists_affine_lower_bound {f : X → ℝ} {g : X → EReal} (h : ProxGradAssumptions f g) :
    ∃ (a : X) (β : ℝ), ∀ x, (((⟪a, x⟫ + β : ℝ) : EReal) ≤ g x) := by exact h.2.2.2.1

/-- Local Lipschitz continuity of `gradient f`. -/
theorem locallyLipschitz_grad {f : X → ℝ} {g : X → EReal} (h : ProxGradAssumptions f g) :
    LocallyLipschitz (gradient f) := by exact h.2.2.2.2

/-- Continuity of `gradient f`. -/
theorem continuous_gradient {f : X → ℝ} {g : X → EReal} (h : ProxGradAssumptions f g) :
    Continuous (gradient f) := h.locallyLipschitz_grad.continuous

/-- Under the affine lower bound, `g` never takes the value `⊥`. -/
theorem g_ne_bot {f : X → ℝ} {g : X → EReal} (h : ProxGradAssumptions f g) (x : X) :
    g x ≠ ⊥ := by
  obtain ⟨a, β, hle⟩ := h.exists_affine_lower_bound
  exact ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) (hle x))

/-- Under `ProxGradAssumptions`, `compositeObj f g` never takes the value `⊥`. -/
theorem q_ne_bot {f : X → ℝ} {g : X → EReal} (h : ProxGradAssumptions f g) (x : X) :
    compositeObj f g x ≠ ⊥ :=
  compositeObj_ne_bot_of_ne_bot (h.g_ne_bot x)

/-- Under `ProxGradAssumptions`, `compositeObj f g` is lower semicontinuous. -/
theorem lsc_q {f : X → ℝ} {g : X → EReal} (h : ProxGradAssumptions f g) :
    LowerSemicontinuous (compositeObj f g) := by
  rw [compositeObj_def]
  exact lowerSemicontinuous_add_coe_left h.continuous_f h.lsc_g

end ProxGradAssumptions

/-- Proximal-linearized subproblem objective at iterate `xk` with proximal parameter `γ`:
`f(xk) + ⟪∇f(xk), x - xk⟫ + (γ / 2) * ‖x - xk‖ ^ 2 + g(x)`. -/
noncomputable def proxLinearModel (f : X → ℝ) (g : X → EReal) (xk : X) (γ : ℝ) (x : X) : EReal :=
  ((f xk + ⟪gradient f xk, x - xk⟫ + (γ / 2) * ‖x - xk‖ ^ 2 : ℝ) : EReal) + g x

/-- Definitional unfolding of `proxLinearModel`. -/
theorem proxLinearModel_def (f : X → ℝ) (g : X → EReal) (xk : X) (γ : ℝ) :
    proxLinearModel f g xk γ = fun x ↦
      ((f xk + ⟪gradient f xk, x - xk⟫ + (γ / 2) * ‖x - xk‖ ^ 2 : ℝ) : EReal) + g x := by rfl

/-- Pointwise evaluation of `proxLinearModel`. -/
@[simp, grind =]
theorem proxLinearModel_apply (f : X → ℝ) (g : X → EReal) (xk : X) (γ : ℝ) (x : X) :
    proxLinearModel f g xk γ x =
      ((f xk + ⟪gradient f xk, x - xk⟫ + (γ / 2) * ‖x - xk‖ ^ 2 : ℝ) : EReal) + g x := by rfl

/-- At the base point `x = xk`, `proxLinearModel` coincides with `compositeObj f g xk`. -/
@[grind =]
theorem proxLinearModel_self (f : X → ℝ) (g : X → EReal) (xk : X) (γ : ℝ) :
    proxLinearModel f g xk γ xk = compositeObj f g xk := by
  simp [proxLinearModel, compositeObj_apply]

private lemma innerSL_gradient_prox (f : X → ℝ) (x : X) :
    innerSL ℝ (gradient f x) = fderiv ℝ f x := by
  have heq : innerSL ℝ (gradient f x) = InnerProductSpace.toDual ℝ X (gradient f x) := by
    ext w; rfl
  rw [heq, toDual_gradient]

private lemma proxLinearModel_eq_compositeObj (f : X → ℝ) (g : X → EReal) (xk : X) (γ : ℝ) :
    proxLinearModel f g xk γ =
      compositeObj (fun y ↦ f xk + ⟪gradient f xk, y - xk⟫ + (γ / 2) * ‖y - xk‖ ^ 2) g := by
  ext y
  rw [proxLinearModel_apply, compositeObj_apply]

/-- Membership in `effDom (proxLinearModel f g xk γ)` is equivalent to membership in `effDom g`. -/
@[grind =]
theorem mem_effDom_proxLinearModel_iff {f : X → ℝ} {g : X → EReal} {xk : X} {γ : ℝ} {x : X} :
    x ∈ effDom (proxLinearModel f g xk γ) ↔ x ∈ effDom g := by
  rw [proxLinearModel_eq_compositeObj, mem_effDom_compositeObj_iff]

/-- Whenever `g x ≠ ⊥`, `proxLinearModel f g xk γ x ≠ ⊥`. -/
theorem proxLinearModel_ne_bot_of_ne_bot {f : X → ℝ} {g : X → EReal} {xk : X} {γ : ℝ} {x : X}
    (hg : g x ≠ ⊥) : proxLinearModel f g xk γ x ≠ ⊥ := by
  rw [proxLinearModel_eq_compositeObj]
  exact compositeObj_ne_bot_of_ne_bot hg

/-- Real-value decomposition of `proxLinearModel` at any point where `g x` is finite. -/
theorem toReal_proxLinearModel {f : X → ℝ} {g : X → EReal} {xk : X} {γ : ℝ} {x : X}
    (hbot : g x ≠ ⊥) (htop : g x ≠ ⊤) :
    (proxLinearModel f g xk γ x).toReal =
      f xk + ⟪gradient f xk, x - xk⟫ + (γ / 2) * ‖x - xk‖ ^ 2 + (g x).toReal := by
  rw [proxLinearModel_eq_compositeObj]
  exact toReal_compositeObj hbot htop

/-- Lower semicontinuity of `proxLinearModel` whenever `g` is lower semicontinuous. -/
theorem lsc_proxLinearModel {f : X → ℝ} {g : X → EReal} {xk : X} {γ : ℝ}
    (hg : LowerSemicontinuous g) :
    LowerSemicontinuous (proxLinearModel f g xk γ) := by
  have hcont : Continuous
      (fun x : X ↦ f xk + ⟪gradient f xk, x - xk⟫ + (γ / 2) * ‖x - xk‖ ^ 2) :=
    (continuous_const.add (continuous_const.inner (continuous_id.sub continuous_const))).add
      (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
  exact lowerSemicontinuous_add_coe_left hcont hg

/-- Weierstrass global minimizer existence for the proximal subproblem: under `ProxGradAssumptions`,
for any `xk ∈ effDom g` and `0 < γ` in finite-dimensional `X`, `proxLinearModel f g xk γ` attains a
global minimum on `Set.univ` at some `xStar ∈ effDom g`. -/
theorem exists_isMinOn_proxLinearModel [FiniteDimensional ℝ X] {f : X → ℝ} {g : X → EReal}
    {xk : X} {γ : ℝ} (hAss : ProxGradAssumptions f g) (hxk : xk ∈ effDom g) (hγ : 0 < γ) :
    ∃ xStar ∈ effDom g, IsMinOn (proxLinearModel f g xk γ) Set.univ xStar := by
  obtain ⟨a, β, haff⟩ := hAss.exists_affine_lower_bound
  let v₀ : ℝ := (compositeObj f g xk).toReal
  have hv₀_eq : proxLinearModel f g xk γ xk = (v₀ : EReal) := by
    rw [proxLinearModel_self]
    exact (EReal.coe_toReal (mem_effDom_iff_ne_top.1 (mem_effDom_compositeObj_iff.2 hxk))
      (hAss.q_ne_bot xk)).symm
  let B : ℝ := ‖gradient f xk + a‖
  let C₀ : ℝ := f xk + ⟪a, xk⟫ + β
  let R : ℝ := max 1 ((2 / γ) * (B + |v₀ - C₀| + 1))
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge1
  have hcoercive : ∀ x : X, x ∉ Metric.closedBall xk R →
      proxLinearModel f g xk γ xk ≤ proxLinearModel f g xk γ x := by
    intro x hx_out
    rw [mem_closedBall_iff_norm_sub_le, not_le] at hx_out
    have hnorm_gt1 : 1 < ‖x - xk‖ := hR_ge1.trans_lt hx_out
    have hnorm_gt : (2 / γ) * (B + |v₀ - C₀| + 1) < ‖x - xk‖ :=
      (le_max_right _ _).trans_lt hx_out
    have hmul_γ : B + |v₀ - C₀| + 1 < (γ / 2) * ‖x - xk‖ := by
      have h1 := mul_lt_mul_of_pos_left hnorm_gt (half_pos hγ)
      have hcancel : (γ / 2) * ((2 / γ) * (B + |v₀ - C₀| + 1)) = B + |v₀ - C₀| + 1 := by
        field_simp [hγ.ne']
      linarith
    have hquad_gt : v₀ < f xk + ⟪gradient f xk, x - xk⟫ + (γ / 2) * ‖x - xk‖ ^ 2 +
        (⟪a, x⟫ + β) := by
      have hinner_split : ⟪gradient f xk, x - xk⟫ + (⟪a, x⟫ + β) =
          ⟪gradient f xk + a, x - xk⟫ + (⟪a, xk⟫ + β) := by
        rw [inner_add_left, inner_sub_right, inner_sub_right]
        ring
      have hcs : -B * ‖x - xk‖ ≤ ⟪gradient f xk + a, x - xk⟫ := by
        have h := neg_le_of_abs_le (abs_real_inner_le_norm (gradient f xk + a) (x - xk))
        dsimp [B]; linarith
      have habs : v₀ - C₀ ≤ |v₀ - C₀| := le_abs_self _
      have hB_nn : 0 ≤ B := norm_nonneg _
      have habs_nn : 0 ≤ |v₀ - C₀| := abs_nonneg _
      nlinarith
    rw [hv₀_eq]
    refine (EReal.coe_le_coe_iff.2 hquad_gt.le).trans ?_
    rw [EReal.coe_add, proxLinearModel_apply]
    exact add_le_add le_rfl (haff x)
  let K : Set X := Metric.closedBall xk R
  have hK_ne : K.Nonempty := ⟨xk, Metric.mem_closedBall_self hR_pos.le⟩
  have hK_comp : IsCompact K := isCompact_closedBall xk R
  have hlsc_on : LowerSemicontinuousOn (proxLinearModel f g xk γ) K :=
    (lsc_proxLinearModel hAss.lsc_g).lowerSemicontinuousOn K
  obtain ⟨xStar, hxStarK, hminK⟩ := LowerSemicontinuousOn.exists_isMinOn hK_ne hK_comp hlsc_on
  have hxStar_le_xk : proxLinearModel f g xk γ xStar ≤ proxLinearModel f g xk γ xk :=
    hminK (Metric.mem_closedBall_self hR_pos.le)
  have hxStar_dom : xStar ∈ effDom g := by
    rw [← mem_effDom_proxLinearModel_iff, mem_effDom_iff]
    exact lt_of_le_of_lt hxStar_le_xk (hv₀_eq ▸ EReal.coe_lt_top v₀)
  refine ⟨xStar, hxStar_dom, fun x _ ↦ ?_⟩
  by_cases hxK : x ∈ K
  · exact hminK hxK
  · exact hxStar_le_xk.trans (hcoercive x hxK)

/-- Any global minimizer `xNext` of `proxLinearModel f g xk γ` (when `xk ∈ effDom g`) lies in
`effDom g`. -/
theorem mem_effDom_of_isMinOn_proxLinearModel {f : X → ℝ} {g : X → EReal} {xk xNext : X}
    {γ : ℝ} (hxk : xk ∈ effDom g) (hmin : IsMinOn (proxLinearModel f g xk γ) Set.univ xNext) :
    xNext ∈ effDom g := by
  have hle : proxLinearModel f g xk γ xNext ≤ compositeObj f g xk := by
    simpa [proxLinearModel_self] using hmin (Set.mem_univ xk)
  rw [← mem_effDom_proxLinearModel_iff, mem_effDom_iff]
  exact lt_of_le_of_lt hle (mem_effDom_iff.1 (mem_effDom_compositeObj_iff.2 hxk))

/-- Real-valued global optimality inequality for any minimizer `xNext` of
`proxLinearModel f g xk γ` against any `y ∈ effDom g`. -/
theorem proxLinearModel_real_le_of_isMinOn {f : X → ℝ} {g : X → EReal} {xk xNext y : X} {γ : ℝ}
    (hbot : ∀ z, g z ≠ ⊥) (hxk : xk ∈ effDom g)
    (hmin : IsMinOn (proxLinearModel f g xk γ) Set.univ xNext) (hy : y ∈ effDom g) :
    ⟪gradient f xk, xNext - xk⟫ + (γ / 2) * ‖xNext - xk‖ ^ 2 + (g xNext).toReal ≤
      ⟪gradient f xk, y - xk⟫ + (γ / 2) * ‖y - xk‖ ^ 2 + (g y).toReal := by
  have hxNext : xNext ∈ effDom g := mem_effDom_of_isMinOn_proxLinearModel hxk hmin
  have hle : proxLinearModel f g xk γ xNext ≤ proxLinearModel f g xk γ y := hmin (Set.mem_univ y)
  have h1 : proxLinearModel f g xk γ xNext =
      (((proxLinearModel f g xk γ xNext).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal (mem_effDom_iff_ne_top.1 (mem_effDom_proxLinearModel_iff.2 hxNext))
      (proxLinearModel_ne_bot_of_ne_bot (hbot xNext))).symm
  have h2 : proxLinearModel f g xk γ y = (((proxLinearModel f g xk γ y).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal (mem_effDom_iff_ne_top.1 (mem_effDom_proxLinearModel_iff.2 hy))
      (proxLinearModel_ne_bot_of_ne_bot (hbot y))).symm
  rw [h1, h2, EReal.coe_le_coe_iff,
    toReal_proxLinearModel (hbot xNext) (mem_effDom_iff_ne_top.1 hxNext),
    toReal_proxLinearModel (hbot y) (mem_effDom_iff_ne_top.1 hy)] at hle
  linarith

/-- Base-point optimality inequality (`y = xk`) for any minimizer `xNext` of
`proxLinearModel f g xk γ`:
`⟪∇f(xk), xNext - xk⟫ + (γ / 2) * ‖xNext - xk‖ ^ 2 + (g xNext).toReal - (g xk).toReal ≤ 0`. -/
theorem proxLinearModel_step_le_zero_of_isMinOn {f : X → ℝ} {g : X → EReal} {xk xNext : X}
    {γ : ℝ} (hbot : ∀ z, g z ≠ ⊥) (hxk : xk ∈ effDom g)
    (hmin : IsMinOn (proxLinearModel f g xk γ) Set.univ xNext) :
    ⟪gradient f xk, xNext - xk⟫ + (γ / 2) * ‖xNext - xk‖ ^ 2 +
      (g xNext).toReal - (g xk).toReal ≤ 0 := by
  have hle := proxLinearModel_real_le_of_isMinOn hbot hxk hmin hxk
  simp only [sub_self, inner_zero_right, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, add_zero, zero_add] at hle
  linarith

private lemma hasFDerivAt_proxSmoothPart (f : X → ℝ) (xk : X) (γ : ℝ) (x : X) :
    HasFDerivAt (fun y : X ↦ f xk + ⟪gradient f xk, y - xk⟫ + (γ / 2) * ‖y - xk‖ ^ 2)
      (innerSL ℝ (gradient f xk + γ • (x - xk))) x := by
  have h1 : HasFDerivAt (fun _ : X ↦ f xk) (0 : X →L[ℝ] ℝ) x := hasFDerivAt_const (f xk) x
  have hsub : HasFDerivAt (fun y : X ↦ y - xk) (ContinuousLinearMap.id ℝ X - 0) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).sub (hasFDerivAt_const xk x)
  have h2 := (innerSL ℝ (gradient f xk)).hasFDerivAt.comp x hsub
  have h3 := (hsub.norm_sq).const_mul (γ / 2)
  have hsum := (h1.add h2).add h3
  have hder : (0 : X →L[ℝ] ℝ) + (innerSL ℝ (gradient f xk)).comp (ContinuousLinearMap.id ℝ X - 0) +
      (γ / 2) • (2 : ℕ) • (innerSL ℝ (x - xk)).comp (ContinuousLinearMap.id ℝ X - 0) =
      innerSL ℝ (gradient f xk + γ • (x - xk)) := by
    ext v
    simp only [map_add, map_smul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      add_apply, zero_apply, smul_apply, nsmul_eq_mul, Nat.cast_ofNat, sub_zero,
      innerSL_apply_apply, smul_eq_mul]
    ring
  rw [hder] at hsum
  exact hsum

/-- First-order subproblem optimality in `innerFrechetSubdiff g`: for any global minimizer `xNext`
of `proxLinearModel f g xk γ`,
`-(gradient f xk + γ • (xNext - xk)) ∈ innerFrechetSubdiff g xNext`. -/
theorem subproblem_mem_innerFrechetSubdiff {f : X → ℝ} {g : X → EReal} {xk xNext : X} {γ : ℝ}
    (hbot : ∀ z, g z ≠ ⊥) (hxk : xk ∈ effDom g)
    (hmin : IsMinOn (proxLinearModel f g xk γ) Set.univ xNext) :
    -(gradient f xk + γ • (xNext - xk)) ∈ VariationalAnalysis.innerFrechetSubdiff g xNext := by
  have hxNext : xNext ∈ effDom g := mem_effDom_of_isMinOn_proxLinearModel hxk hmin
  have h0 : (0 : X →L[ℝ] ℝ) ∈
      VariationalAnalysis.frechetSubdiff (proxLinearModel f g xk γ) xNext :=
    VariationalAnalysis.zero_mem_frechetSubdiff_of_isLocalMin
      (proxLinearModel_ne_bot_of_ne_bot (hbot xNext))
      (mem_effDom_iff_ne_top.1 (mem_effDom_proxLinearModel_iff.2 hxNext))
      (hmin.isLocalMin Filter.univ_mem)
  have hcomm : proxLinearModel f g xk γ =
      fun y ↦ g y + ((f xk + ⟪gradient f xk, y - xk⟫ + (γ / 2) * ‖y - xk‖ ^ 2 : ℝ) : EReal) := by
    ext y; exact add_comm _ _
  rw [hcomm, VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt
    (hasFDerivAt_proxSmoothPart f xk γ xNext), zero_sub] at h0
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff, map_neg]
  exact h0

/-- First-order subproblem optimality in `innerLimitingSubdiff g`:
`-(gradient f xk + γ • (xNext - xk)) ∈ innerLimitingSubdiff g xNext`. -/
theorem subproblem_mem_innerLimitingSubdiff {f : X → ℝ} {g : X → EReal} {xk xNext : X} {γ : ℝ}
    (hbot : ∀ z, g z ≠ ⊥) (hxk : xk ∈ effDom g)
    (hmin : IsMinOn (proxLinearModel f g xk γ) Set.univ xNext) :
    -(gradient f xk + γ • (xNext - xk)) ∈ VariationalAnalysis.innerLimitingSubdiff g xNext :=
  innerFrechetSubdiff_subset_innerLimitingSubdiff g xNext
    (subproblem_mem_innerFrechetSubdiff hbot hxk hmin)

/-- Composite residual subgradient inclusion at a subproblem minimizer `xNext`: under
`ContDiff ℝ 1 f`, `γ • (xk - xNext) + (gradient f xNext - gradient f xk)` belongs to
`innerLimitingSubdiff (compositeObj f g) xNext`. -/
theorem subproblem_residual_mem_innerLimitingSubdiff {f : X → ℝ} {g : X → EReal} {xk xNext : X}
    {γ : ℝ} (hf : ContDiff ℝ 1 f) (hbot : ∀ z, g z ≠ ⊥) (hxk : xk ∈ effDom g)
    (hmin : IsMinOn (proxLinearModel f g xk γ) Set.univ xNext) :
    γ • (xk - xNext) + (gradient f xNext - gradient f xk) ∈
      VariationalAnalysis.innerLimitingSubdiff (compositeObj f g) xNext := by
  rw [mem_innerLimitingSubdiff_compositeObj_iff hf]
  have heq : γ • (xk - xNext) + (gradient f xNext - gradient f xk) - gradient f xNext =
      -(gradient f xk + γ • (xNext - xk)) := by
    rw [smul_sub, smul_sub]
    abel
  rw [heq]
  exact subproblem_mem_innerLimitingSubdiff hbot hxk hmin

/-- Two-stepsize norm monotonicity: if `γ₁ < γ₂`, `x₁` minimizes `proxLinearModel f g xk γ₁`, and
`x₂` minimizes `proxLinearModel f g xk γ₂` (with `xk ∈ effDom g`), then
`‖x₂ - xk‖ ≤ ‖x₁ - xk‖`. -/
theorem norm_sub_le_of_proxLinearModel_min {f : X → ℝ} {g : X → EReal} {xk x₁ x₂ : X}
    {γ₁ γ₂ : ℝ} (hbot : ∀ z, g z ≠ ⊥) (hxk : xk ∈ effDom g) (hγ : γ₁ < γ₂)
    (hmin₁ : IsMinOn (proxLinearModel f g xk γ₁) Set.univ x₁)
    (hmin₂ : IsMinOn (proxLinearModel f g xk γ₂) Set.univ x₂) :
    ‖x₂ - xk‖ ≤ ‖x₁ - xk‖ := by
  have hx₁ : x₁ ∈ effDom g := mem_effDom_of_isMinOn_proxLinearModel hxk hmin₁
  have hx₂ : x₂ ∈ effDom g := mem_effDom_of_isMinOn_proxLinearModel hxk hmin₂
  have h12 := proxLinearModel_real_le_of_isMinOn hbot hxk hmin₁ hx₂
  have h21 := proxLinearModel_real_le_of_isMinOn hbot hxk hmin₂ hx₁
  have hdiff : ((γ₂ - γ₁) / 2) * ‖x₂ - xk‖ ^ 2 ≤ ((γ₂ - γ₁) / 2) * ‖x₁ - xk‖ ^ 2 := by
    linarith
  have hpos : 0 < (γ₂ - γ₁) / 2 := half_pos (sub_pos.2 hγ)
  have hsq : ‖x₂ - xk‖ ^ 2 ≤ ‖x₁ - xk‖ ^ 2 := le_of_mul_le_mul_left hdiff hpos
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt

/-- Every locally Lipschitz gradient `gradient f` is globally Lipschitz with a strictly positive
constant `L > 0` on any compact subset `K : Set X`. -/
theorem exists_lipschitzOnWith_gradient_of_isCompact {f : X → ℝ}
    (hlip : LocallyLipschitz (gradient f)) {K : Set X} (hK : IsCompact K) :
    ∃ L > (0 : ℝ), LipschitzOnWith L.toNNReal (gradient f) K := by
  by_cases hne : K.Nonempty
  · have hloc : ∀ x : K, ∃ (r : ℝ) (C : ℝ≥0),
        0 < r ∧ LipschitzOnWith C (gradient f) (Metric.ball x.1 r) := by
      intro x
      obtain ⟨C, U, hU, hCU⟩ := hlip x.1
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
      exact ⟨r, C, hr, hCU.mono hball⟩
    choose r C hr hC using hloc
    have hcover : K ⊆ ⋃ x : K, Metric.ball x.1 (r x / 2) := fun x hx ↦
      Set.mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hr ⟨x, hx⟩))⟩
    obtain ⟨s, hs_cover⟩ := hK.elim_finite_subcover
      (fun x : K ↦ Metric.ball x.1 (r x / 2)) (fun _ ↦ Metric.isOpen_ball) hcover
    have hs_ne : s.Nonempty := by
      obtain ⟨w, hw⟩ := hne
      obtain ⟨x, hxs, _⟩ := Set.mem_iUnion₂.1 (hs_cover hw)
      exact ⟨x, hxs⟩
    let δ : ℝ := s.inf' hs_ne fun x ↦ r x / 2
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hs_ne).2 fun x _ ↦ half_pos (hr x)
    let L₁ : ℝ := s.sup' hs_ne fun x ↦ (C x : ℝ)
    obtain ⟨D, hD⟩ := (hK.image hlip.continuous).isBounded.exists_pos_norm_le
    let L : ℝ := max (max L₁ (2 * D / δ)) 1
    have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨L, hL_pos, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    rw [Real.coe_toNNReal L hL_pos.le]
    by_cases hd : dist x y < δ
    · obtain ⟨z, hzs, hxz⟩ := Set.mem_iUnion₂.1 (hs_cover hx)
      have hδ_le : δ ≤ r z / 2 := Finset.inf'_le (f := fun u ↦ r u / 2) hzs
      have hx_ball : x ∈ Metric.ball z.1 (r z) :=
        Metric.ball_subset_ball (half_le_self (hr z).le) hxz
      have hy_ball : y ∈ Metric.ball z.1 (r z) := by
        rw [Metric.mem_ball] at hxz ⊢
        have htri : dist y z.1 ≤ dist y x + dist x z.1 := dist_triangle y x z.1
        rw [dist_comm y x] at htri
        linarith
      have hCz_le : (C z : ℝ) ≤ L :=
        (Finset.le_sup' (f := fun u ↦ (C u : ℝ)) hzs).trans
          ((le_max_left L₁ (2 * D / δ)).trans (le_max_left _ 1))
      exact ((hC z).dist_le_mul x hx_ball y hy_ball).trans
        (mul_le_mul_of_nonneg_right hCz_le dist_nonneg)
    · push Not at hd
      have hfx : ‖gradient f x‖ ≤ D := hD.2 _ ⟨x, hx, rfl⟩
      have hfy : ‖gradient f y‖ ≤ D := hD.2 _ ⟨y, hy, rfl⟩
      have hdist_bound : dist (gradient f x) (gradient f y) ≤ 2 * D := by
        rw [dist_eq_norm]
        linarith [norm_sub_le (gradient f x) (gradient f y)]
      have h2D_le : 2 * D / δ ≤ L :=
        (le_max_right L₁ (2 * D / δ)).trans (le_max_left _ 1)
      calc dist (gradient f x) (gradient f y)
          ≤ 2 * D := hdist_bound
        _ = (2 * D / δ) * δ := by field_simp [hδ_pos.ne']
        _ ≤ (2 * D / δ) * dist x y :=
            mul_le_mul_of_nonneg_left hd (div_pos (mul_pos two_pos hD.1) hδ_pos).le
        _ ≤ L * dist x y := mul_le_mul_of_nonneg_right h2D_le dist_nonneg
  · rw [Set.not_nonempty_iff_eq_empty.1 hne]
    exact ⟨1, zero_lt_one, LipschitzOnWith.of_dist_le_mul fun _ hx ↦ False.elim hx⟩

/-- In a finite-dimensional real Hilbert space, a locally Lipschitz `gradient f` is `L`-Lipschitz
for some `L > 0` on every closed ball `Metric.closedBall c R`. -/
theorem lipschitzOnWith_gradient_closedBall [FiniteDimensional ℝ X] {f : X → ℝ}
    (hlip : LocallyLipschitz (gradient f)) (c : X) (R : ℝ) :
    ∃ L > (0 : ℝ), LipschitzOnWith L.toNNReal (gradient f) (Metric.closedBall c R) :=
  exists_lipschitzOnWith_gradient_of_isCompact hlip (isCompact_closedBall c R)

/-- Quadratic smooth descent upper bound on any convex set `S`: if `f` is differentiable and
`gradient f` is `L`-Lipschitz (`0 ≤ L`) on a convex set `S`, then for all `x, y ∈ S`,
`f y - f x ≤ ⟪gradient f x, y - x⟫ + (L / 2) * ‖y - x‖ ^ 2`. -/
theorem smooth_descent_bound_of_lipschitzOnWith_convex {f : X → ℝ} {S : Set X} {L : ℝ}
    (hf : Differentiable ℝ f) (hconv : Convex ℝ S) (hL : 0 ≤ L)
    (hlip : LipschitzOnWith L.toNNReal (gradient f) S) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    f y - f x ≤ ⟪gradient f x, y - x⟫ + (L / 2) * ‖y - x‖ ^ 2 := by
  let z : ℝ → X := fun t ↦ x + t • (y - x)
  have hz_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, z t ∈ S := fun t ht ↦ by
    have heq : z t = (1 - t) • x + t • y := by
      dsimp [z]; rw [sub_smul, one_smul, smul_sub]; abel
    rw [heq]
    exact hconv hx hy (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  let ψ : ℝ → ℝ := fun t ↦
    f (z t) - f x - t * ⟪gradient f x, y - x⟫ - (L / 2) * ‖y - x‖ ^ 2 * t ^ 2
  have hderiv : ∀ t : ℝ, HasDerivAt ψ
      (⟪gradient f (z t) - gradient f x, y - x⟫ - L * ‖y - x‖ ^ 2 * t) t := by
    intro t
    have hz_d : HasDerivAt z (y - x) t := by
      have h0 : HasDerivAt z (0 + (1 : ℝ) • (y - x)) t :=
        (hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const (y - x))
      simpa [zero_add, one_smul] using h0
    have hf_d : HasDerivAt (fun s ↦ f (z s)) ⟪gradient f (z t), y - x⟫ t := by
      have hcomp := (hf (z t)).hasFDerivAt.comp_hasDerivAt t hz_d
      rw [← innerSL_gradient_prox] at hcomp
      exact hcomp
    have hlin_d : HasDerivAt (fun s : ℝ ↦ s * ⟪gradient f x, y - x⟫)
        ⟪gradient f x, y - x⟫ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪gradient f x, y - x⟫
    have hquad_d : HasDerivAt (fun s : ℝ ↦ (L / 2) * ‖y - x‖ ^ 2 * s ^ 2)
        (L * ‖y - x‖ ^ 2 * t) t := by
      have hd := (hasDerivAt_pow 2 t).const_mul ((L / 2) * ‖y - x‖ ^ 2)
      convert hd using 1
      ring
    have hall := ((hf_d.sub (hasDerivAt_const t (f x))).sub hlin_d).sub hquad_d
    convert hall using 1
    rw [inner_sub_left]
    ring
  have hanti : AntitoneOn ψ (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hderiv t).deriv]
    have hzt : z t ∈ S := hz_mem t ⟨ht.1.le, ht.2.le⟩
    have hgrad_lip : ‖gradient f (z t) - gradient f x‖ ≤ L * (t * ‖y - x‖) := by
      have h1 := hlip.dist_le_mul (z t) hzt x hx
      rw [Real.coe_toNNReal L hL, dist_eq_norm, dist_eq_norm] at h1
      have hznorm : ‖z t - x‖ = t * ‖y - x‖ := by
        dsimp [z]
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
      rwa [hznorm] at h1
    have hcs : ⟪gradient f (z t) - gradient f x, y - x⟫ ≤
        ‖gradient f (z t) - gradient f x‖ * ‖y - x‖ :=
      le_trans (le_abs_self _) (abs_real_inner_le_norm _ _)
    have hprod := mul_le_mul_of_nonneg_right hgrad_lip (norm_nonneg (y - x))
    linarith [show L * (t * ‖y - x‖) * ‖y - x‖ = L * ‖y - x‖ ^ 2 * t by ring]
  have h10 : ψ 1 ≤ ψ 0 := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hψ0 : ψ 0 = 0 := by simp [ψ, z]
  have hψ1 : ψ 1 = f y - f x - ⟪gradient f x, y - x⟫ - (L / 2) * ‖y - x‖ ^ 2 := by
    dsimp [ψ, z]
    rw [one_smul, add_sub_cancel, one_mul, one_pow, mul_one]
  linarith

/-- Quadratic smooth descent upper bound on any closed ball `Metric.closedBall c R`: for all
`x, y ∈ Metric.closedBall c R`, `f y - f x ≤ ⟪gradient f x, y - x⟫ + (L / 2) * ‖y - x‖ ^ 2`. -/
theorem smooth_descent_bound_of_lipschitzOnWith {f : X → ℝ} {c : X} {R L : ℝ}
    (hf : Differentiable ℝ f) (hL : 0 ≤ L)
    (hlip : LipschitzOnWith L.toNNReal (gradient f) (Metric.closedBall c R))
    {x y : X} (hx : x ∈ Metric.closedBall c R) (hy : y ∈ Metric.closedBall c R) :
    f y - f x ≤ ⟪gradient f x, y - x⟫ + (L / 2) * ‖y - x‖ ^ 2 :=
  smooth_descent_bound_of_lipschitzOnWith_convex hf (convex_closedBall c R) hL hlip hx hy

/-- Single-step objective-increase upper bound for any proximal subproblem minimizer `xNext` on a
convex set `S` where `gradient f` is `L`-Lipschitz (`0 ≤ L`, `0 ≤ γ`):
`(compositeObj f g xNext).toReal - (compositeObj f g xk).toReal ≤ (L / 2) * ‖xNext - xk‖ ^ 2`. -/
theorem subproblem_value_increase_le {f : X → ℝ} {g : X → EReal} {S : Set X} {xk xNext : X}
    {γ L : ℝ} (hf : Differentiable ℝ f) (hbot : ∀ z, g z ≠ ⊥) (hxk : xk ∈ effDom g)
    (hγ : 0 ≤ γ) (hL : 0 ≤ L) (hconv : Convex ℝ S)
    (hlip : LipschitzOnWith L.toNNReal (gradient f) S) (hxkS : xk ∈ S) (hxNextS : xNext ∈ S)
    (hmin : IsMinOn (proxLinearModel f g xk γ) Set.univ xNext) :
    (compositeObj f g xNext).toReal - (compositeObj f g xk).toReal ≤
      (L / 2) * ‖xNext - xk‖ ^ 2 := by
  have hxNext : xNext ∈ effDom g := mem_effDom_of_isMinOn_proxLinearModel hxk hmin
  have hdesc := smooth_descent_bound_of_lipschitzOnWith_convex hf hconv hL hlip hxkS hxNextS
  have hsub := proxLinearModel_step_le_zero_of_isMinOn hbot hxk hmin
  rw [toReal_compositeObj (hbot xNext) (mem_effDom_iff_ne_top.1 hxNext),
    toReal_compositeObj (hbot xk) (mem_effDom_iff_ne_top.1 hxk)]
  have hγ_nn : 0 ≤ (γ / 2) * ‖xNext - xk‖ ^ 2 :=
    mul_nonneg (div_nonneg hγ zero_le_two) (sq_nonneg _)
  linarith

/-- Universal backtracking finite-termination lemma: under `ProxGradAssumptions f g`, `1 < τ`,
`0 < γ₀`, `δ ∈ Set.Ioo 0 1`, `xk ∈ effDom (compositeObj f g)`, and any merit threshold `Φ : ℝ`
satisfying `(compositeObj f g xk).toReal ≤ Φ`, for any sequence of subproblem minimizers
`xTrial : ℕ → X` solving `min_x proxLinearModel f g xk (τ ^ i * γ₀) x`, there exists `i : ℕ`
satisfying the sufficient decrease acceptance criterion
`(compositeObj f g (xTrial i)).toReal ≤ Φ - δ * ((τ ^ i * γ₀) / 2) * ‖xTrial i - xk‖ ^ 2`. -/
theorem exists_backtracking_step [FiniteDimensional ℝ X] {f : X → ℝ} {g : X → EReal}
    {τ γ₀ δ Φ : ℝ} {xk : X} {xTrial : ℕ → X}
    (hAss : ProxGradAssumptions f g) (hτ : 1 < τ) (hγ₀ : 0 < γ₀) (hδ : δ ∈ Set.Ioo 0 1)
    (hxk : xk ∈ effDom (compositeObj f g)) (hΦ : (compositeObj f g xk).toReal ≤ Φ)
    (hmin : ∀ i : ℕ, IsMinOn (proxLinearModel f g xk (τ ^ i * γ₀)) Set.univ (xTrial i)) :
    ∃ i : ℕ, (compositeObj f g (xTrial i)).toReal ≤
      Φ - δ * ((τ ^ i * γ₀) / 2) * ‖xTrial i - xk‖ ^ 2 := by
  have hxk_g : xk ∈ effDom g := mem_effDom_compositeObj_iff.1 hxk
  let R : ℝ := ‖xTrial 0 - xk‖
  have hR_nn : 0 ≤ R := norm_nonneg _
  have hnorm_le : ∀ i : ℕ, ‖xTrial i - xk‖ ≤ R := by
    intro i
    cases i with
    | zero => exact le_rfl
    | succ n =>
      have hγ_lt : τ ^ 0 * γ₀ < τ ^ (n + 1) * γ₀ := by
        rw [pow_zero, one_mul]
        exact lt_mul_of_one_lt_left hγ₀ (one_lt_pow₀ hτ (Nat.succ_ne_zero n))
      exact norm_sub_le_of_proxLinearModel_min hAss.g_ne_bot hxk_g hγ_lt (hmin 0) (hmin (n + 1))
  obtain ⟨L, hL_pos, hlip⟩ := lipschitzOnWith_gradient_closedBall hAss.locallyLipschitz_grad xk R
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ.2
  have hgrow : Tendsto (fun i : ℕ ↦ (1 - δ) * (τ ^ i * γ₀)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop h1δ
      (Filter.Tendsto.atTop_mul_const hγ₀ (tendsto_pow_atTop_atTop_of_one_lt hτ))
  obtain ⟨i, hi⟩ := (hgrow.eventually_ge_atTop L).exists
  refine ⟨i, ?_⟩
  have hxk_ball : xk ∈ Metric.closedBall xk R := Metric.mem_closedBall_self hR_nn
  have hxi_ball : xTrial i ∈ Metric.closedBall xk R := by
    rw [mem_closedBall_iff_norm_sub_le]
    exact hnorm_le i
  have hdesc := smooth_descent_bound_of_lipschitzOnWith hAss.differentiable_f hL_pos.le hlip
    hxk_ball hxi_ball
  have hsub := proxLinearModel_step_le_zero_of_isMinOn hAss.g_ne_bot hxk_g (hmin i)
  have hxi_g : xTrial i ∈ effDom g := mem_effDom_of_isMinOn_proxLinearModel hxk_g (hmin i)
  rw [toReal_compositeObj (hAss.g_ne_bot (xTrial i)) (mem_effDom_iff_ne_top.1 hxi_g)]
  rw [toReal_compositeObj (hAss.g_ne_bot xk) (mem_effDom_iff_ne_top.1 hxk_g)] at hΦ
  have hsq_nn : 0 ≤ ‖xTrial i - xk‖ ^ 2 := sq_nonneg _
  nlinarith

/-- Mean-value gradient difference lower bound for a rejected backtracking step: if `xHat`
minimizes `proxLinearModel f g xk γHat` and violates the sufficient decrease bound against
`(compositeObj f g xk).toReal`, then `xHat ≠ xk` and there exists `ξ` on the line segment
`segment ℝ xk xHat` (`‖ξ - xk‖ ≤ ‖xHat - xk‖`) such that
`(1 - δ) * (γHat / 2) * ‖xHat - xk‖ < ‖gradient f xk - gradient f ξ‖`. -/
theorem rejected_step_grad_diff_gt {f : X → ℝ} {g : X → EReal} {xk xHat : X} {γHat δ : ℝ}
    (hf : Differentiable ℝ f) (hbot : ∀ z, g z ≠ ⊥) (hxk : xk ∈ effDom g)
    (hmin : IsMinOn (proxLinearModel f g xk γHat) Set.univ xHat)
    (hrej : (compositeObj f g xk).toReal - δ * (γHat / 2) * ‖xHat - xk‖ ^ 2 <
      (compositeObj f g xHat).toReal) :
    xHat ≠ xk ∧ ∃ ξ ∈ segment ℝ xk xHat,
      ‖ξ - xk‖ ≤ ‖xHat - xk‖ ∧
        (1 - δ) * (γHat / 2) * ‖xHat - xk‖ < ‖gradient f xk - gradient f ξ‖ := by
  have hxHat : xHat ∈ effDom g := mem_effDom_of_isMinOn_proxLinearModel hxk hmin
  rw [toReal_compositeObj (hbot xk) (mem_effDom_iff_ne_top.1 hxk),
    toReal_compositeObj (hbot xHat) (mem_effDom_iff_ne_top.1 hxHat)] at hrej
  have hne : xHat ≠ xk := by
    rintro rfl
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, sub_zero] at hrej
    exact lt_irrefl _ hrej
  let φ : ℝ → ℝ := fun t ↦ f (xk + t • (xHat - xk))
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ ⟪gradient f (xk + t • (xHat - xk)), xHat - xk⟫ t := by
    intro t
    have hz_d : HasDerivAt (fun s : ℝ ↦ xk + s • (xHat - xk)) (xHat - xk) t := by
      have h0 : HasDerivAt (fun s : ℝ ↦ xk + s • (xHat - xk)) (0 + (1 : ℝ) • (xHat - xk)) t :=
        (hasDerivAt_const t xk).add ((hasDerivAt_id t).smul_const (xHat - xk))
      simpa [zero_add, one_smul] using h0
    have hcomp := (hf (xk + t • (xHat - xk))).hasFDerivAt.comp_hasDerivAt t hz_d
    rw [← innerSL_gradient_prox] at hcomp
    exact hcomp
  obtain ⟨t, ht, hmvt⟩ := exists_hasDerivAt_eq_slope φ
    (fun s ↦ ⟪gradient f (xk + s • (xHat - xk)), xHat - xk⟫) zero_lt_one
    (fun s _ ↦ (hφ_deriv s).continuousAt.continuousWithinAt)
    (fun s _ ↦ hφ_deriv s)
  have hslope : (φ 1 - φ 0) / (1 - 0) = f xHat - f xk := by
    dsimp [φ]
    rw [one_smul, add_sub_cancel, zero_smul, add_zero, sub_zero, div_one]
  rw [hslope] at hmvt
  let ξ : X := xk + t • (xHat - xk)
  have hξ_seg : ξ ∈ segment ℝ xk xHat := by
    rw [segment_eq_image]
    refine ⟨t, ⟨ht.1.le, ht.2.le⟩, ?_⟩
    dsimp [ξ]; rw [sub_smul, one_smul, smul_sub]; abel
  have hξ_norm : ‖ξ - xk‖ ≤ ‖xHat - xk‖ := by
    dsimp [ξ]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
  have hsub := proxLinearModel_step_le_zero_of_isMinOn hbot hxk hmin
  have hineq1 : (1 - δ) * (γHat / 2) * ‖xHat - xk‖ ^ 2 <
      ⟪gradient f ξ - gradient f xk, xHat - xk⟫ := by
    rw [inner_sub_left]
    change (1 - δ) * (γHat / 2) * ‖xHat - xk‖ ^ 2 < ⟪gradient f ξ, xHat - xk⟫ - _
    linarith
  have hcs : ⟪gradient f ξ - gradient f xk, xHat - xk⟫ ≤
      ‖gradient f xk - gradient f ξ‖ * ‖xHat - xk‖ := by
    rw [norm_sub_rev (gradient f xk) (gradient f ξ)]
    exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  have hnorm_pos : 0 < ‖xHat - xk‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hprod : ((1 - δ) * (γHat / 2) * ‖xHat - xk‖) * ‖xHat - xk‖ <
      ‖gradient f xk - gradient f ξ‖ * ‖xHat - xk‖ := by
    calc ((1 - δ) * (γHat / 2) * ‖xHat - xk‖) * ‖xHat - xk‖
        = (1 - δ) * (γHat / 2) * ‖xHat - xk‖ ^ 2 := by ring
      _ < ⟪gradient f ξ - gradient f xk, xHat - xk⟫ := hineq1
      _ ≤ ‖gradient f xk - gradient f ξ‖ * ‖xHat - xk‖ := hcs
  exact ⟨hne, ξ, hξ_seg, hξ_norm, lt_of_mul_lt_mul_right hprod hnorm_pos.le⟩

/-- Stepsize upper bound on a Lipschitz ball: if `gradient f` is `L`-Lipschitz (`0 < L`) on a
convex set `S` containing both `xk` and a rejected trial minimizer `xHat` (`δ < 1`), then
`γHat < 2 * L / (1 - δ)`. -/
theorem rejected_step_stepsize_lt_of_lipschitzOnWith {f : X → ℝ} {g : X → EReal} {S : Set X}
    {xk xHat : X} {γHat δ L : ℝ} (hf : Differentiable ℝ f) (hbot : ∀ z, g z ≠ ⊥)
    (hxk : xk ∈ effDom g) (hδ : δ < 1) (hL : 0 < L) (hconv : Convex ℝ S)
    (hlip : LipschitzOnWith L.toNNReal (gradient f) S) (hxkS : xk ∈ S) (hxHatS : xHat ∈ S)
    (hmin : IsMinOn (proxLinearModel f g xk γHat) Set.univ xHat)
    (hrej : (compositeObj f g xk).toReal - δ * (γHat / 2) * ‖xHat - xk‖ ^ 2 <
      (compositeObj f g xHat).toReal) :
    γHat < 2 * L / (1 - δ) := by
  obtain ⟨hne, ξ, hξ_seg, hξ_norm, hgt⟩ :=
    rejected_step_grad_diff_gt hf hbot hxk hmin hrej
  have hξS : ξ ∈ S := hconv.segment_subset hxkS hxHatS hξ_seg
  have hlip_bound : ‖gradient f xk - gradient f ξ‖ ≤ L * ‖xHat - xk‖ := by
    have h1 := hlip.dist_le_mul xk hxkS ξ hξS
    rw [Real.coe_toNNReal L hL.le, dist_eq_norm, dist_eq_norm, norm_sub_rev xk ξ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hξ_norm hL.le)
  have hnorm_pos : 0 < ‖xHat - xk‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hlt : (1 - δ) * (γHat / 2) < L :=
    lt_of_mul_lt_mul_right (hgt.trans_le hlip_bound) hnorm_pos.le
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ
  rw [lt_div_iff₀ h1δ]
  linarith

/-- Uniform backtracking stepsize upper bound on any closed ball `Metric.closedBall xBar ρ`
(`ρ > 0`): under `ProxGradAssumptions f g`, given `q₀ : ℝ`, `δ < 1`, there exists `Γ > 0` such that
for any point `xk ∈ Metric.closedBall xBar ρ ∩ effDom g` with `(compositeObj f g xk).toReal ≤ q₀`,
any rejected trial minimizer `xHat` of `proxLinearModel f g xk γHat` violating sufficient decrease
against `(compositeObj f g xk).toReal` must satisfy `γHat ≤ Γ`. -/
theorem exists_rejected_stepsize_bound_on_ball [FiniteDimensional ℝ X] {f : X → ℝ}
    {g : X → EReal} (hAss : ProxGradAssumptions f g) (xBar : X) {ρ q₀ δ : ℝ} (hρ : 0 < ρ)
    (hδ : δ < 1) :
    ∃ Γ > (0 : ℝ), ∀ (xk xHat : X) (γHat : ℝ),
      xk ∈ Metric.closedBall xBar ρ → xk ∈ effDom g → (compositeObj f g xk).toReal ≤ q₀ →
      IsMinOn (proxLinearModel f g xk γHat) Set.univ xHat →
      (compositeObj f g xk).toReal - δ * (γHat / 2) * ‖xHat - xk‖ ^ 2 <
        (compositeObj f g xHat).toReal →
      γHat ≤ Γ := by
  obtain ⟨a, β, haff⟩ := hAss.exists_affine_lower_bound
  have hcomp : IsCompact (Metric.closedBall xBar ρ) := isCompact_closedBall xBar ρ
  obtain ⟨M₁, hM₁pos, hM₁⟩ :=
    (hcomp.image (hAss.continuous_gradient.add continuous_const)).isBounded.exists_pos_norm_le
  have hcont2 : Continuous (fun x : X ↦ |f x| + |⟪a, x⟫|) :=
    hAss.continuous_f.abs.add ((continuous_const.inner continuous_id).abs)
  obtain ⟨M₂, hM₂pos, hM₂⟩ := (hcomp.image hcont2).isBounded.exists_pos_norm_le
  obtain ⟨L, hL_pos, hlip⟩ :=
    lipschitzOnWith_gradient_closedBall hAss.locallyLipschitz_grad xBar (2 * ρ)
  let C₂ : ℝ := |q₀| + M₂ + |β| + 1
  let Γ₀ : ℝ := max (2 * M₁ / ρ + 2 * C₂ / ρ ^ 2 + 1) (2 * L / (1 - δ) + 1)
  have hΓ₀_pos : 0 < Γ₀ := by
    refine lt_of_lt_of_le ?_ (le_max_right _ _)
    have h1δ : 0 < 1 - δ := sub_pos.2 hδ
    positivity
  refine ⟨Γ₀, hΓ₀_pos, fun xk xHat γHat hxkB hxk_dom hqle hmin hrej ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  have hxHat_dom : xHat ∈ effDom g := mem_effDom_of_isMinOn_proxLinearModel hxk_dom hmin
  have hsub := proxLinearModel_step_le_zero_of_isMinOn hAss.g_ne_bot hxk_dom hmin
  have haff_real : ⟪a, xHat⟫ + β ≤ (g xHat).toReal := by
    have hle := haff xHat
    rw [← EReal.coe_toReal (mem_effDom_iff_ne_top.1 hxHat_dom) (hAss.g_ne_bot xHat),
      EReal.coe_le_coe_iff] at hle
    exact hle
  have hg_xk_le : (g xk).toReal ≤ q₀ - f xk := by
    rw [toReal_compositeObj (hAss.g_ne_bot xk) (mem_effDom_iff_ne_top.1 hxk_dom)] at hqle
    linarith
  have hnorm_ga : ‖gradient f xk + a‖ ≤ M₁ := hM₁ _ ⟨xk, hxkB, rfl⟩
  have hfxa : |f xk| + |⟪a, xk⟫| ≤ M₂ := by
    have h := hM₂ _ ⟨xk, hxkB, rfl⟩
    rwa [Real.norm_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))] at h
  have hquad : (γHat / 2) * ‖xHat - xk‖ ^ 2 ≤ M₁ * ‖xHat - xk‖ + C₂ := by
    have hsplit : ⟪gradient f xk, xHat - xk⟫ + ⟪a, xHat⟫ =
        ⟪gradient f xk + a, xHat - xk⟫ + ⟪a, xk⟫ := by
      rw [inner_add_left, inner_sub_right, inner_sub_right]
      ring
    have hcs : -M₁ * ‖xHat - xk‖ ≤ ⟪gradient f xk + a, xHat - xk⟫ := by
      have h1 := neg_le_of_abs_le (abs_real_inner_le_norm (gradient f xk + a) (xHat - xk))
      have h2 := mul_le_mul_of_nonneg_right hnorm_ga (norm_nonneg (xHat - xk))
      linarith
    have hC₂_bound : q₀ - f xk - ⟪a, xk⟫ - β ≤ C₂ := by
      have h1 : q₀ ≤ |q₀| := le_abs_self _
      have h2 : -f xk ≤ |f xk| := neg_le_abs _
      have h3 : -⟪a, xk⟫ ≤ |⟪a, xk⟫| := neg_le_abs _
      have h4 : -β ≤ |β| := neg_le_abs _
      dsimp [C₂]; linarith
    linarith
  have hstep_le_ρ : ‖xHat - xk‖ ≤ ρ := by
    by_contra hnorm_gt
    push Not at hnorm_gt
    have hγ_big : 2 * M₁ / ρ + 2 * C₂ / ρ ^ 2 + 1 < γHat :=
      lt_of_le_of_lt (le_max_left _ _) hgt
    have hC₂_pos : 0 < C₂ := by
      dsimp [C₂]
      linarith [abs_nonneg q₀, abs_nonneg β]
    have h1 : M₁ * ‖xHat - xk‖ < (M₁ / ρ) * ‖xHat - xk‖ ^ 2 := by
      have hmul := mul_lt_mul_of_pos_left hnorm_gt (div_pos hM₁pos hρ)
      have hcancel : (M₁ / ρ) * ρ = M₁ := by field_simp [hρ.ne']
      have hmul2 := mul_lt_mul_of_pos_right (by linarith : M₁ < (M₁ / ρ) * ‖xHat - xk‖)
        (hρ.trans hnorm_gt)
      linarith [show (M₁ / ρ) * ‖xHat - xk‖ * ‖xHat - xk‖ = (M₁ / ρ) * ‖xHat - xk‖ ^ 2 by ring]
    have h2 : C₂ < (C₂ / ρ ^ 2) * ‖xHat - xk‖ ^ 2 := by
      have hsq : ρ ^ 2 < ‖xHat - xk‖ ^ 2 := by nlinarith
      have hmul := mul_lt_mul_of_pos_left hsq (div_pos hC₂_pos (sq_pos_of_pos hρ))
      have hcancel : (C₂ / ρ ^ 2) * ρ ^ 2 = C₂ := by field_simp [hρ.ne']
      linarith
    have hsq_pos : 0 < ‖xHat - xk‖ ^ 2 := sq_pos_of_pos (hρ.trans hnorm_gt)
    have hhalf_gt : M₁ / ρ + C₂ / ρ ^ 2 < γHat / 2 := by
      have heq : 2 * M₁ / ρ + 2 * C₂ / ρ ^ 2 = 2 * (M₁ / ρ + C₂ / ρ ^ 2) := by ring
      linarith
    have h3 : (M₁ / ρ + C₂ / ρ ^ 2) * ‖xHat - xk‖ ^ 2 < (γHat / 2) * ‖xHat - xk‖ ^ 2 :=
      mul_lt_mul_of_pos_right hhalf_gt hsq_pos
    linarith
  have hxk_2ρ : xk ∈ Metric.closedBall xBar (2 * ρ) :=
    Metric.closedBall_subset_closedBall (by linarith) hxkB
  have hxHat_2ρ : xHat ∈ Metric.closedBall xBar (2 * ρ) := by
    rw [mem_closedBall_iff_norm_sub_le] at hxkB ⊢
    calc ‖xHat - xBar‖ = ‖(xHat - xk) + (xk - xBar)‖ := by abel_nf
      _ ≤ ‖xHat - xk‖ + ‖xk - xBar‖ := norm_add_le _ _
      _ ≤ ρ + ρ := add_le_add hstep_le_ρ hxkB
      _ = 2 * ρ := by ring
  have hlt_L := rejected_step_stepsize_lt_of_lipschitzOnWith hAss.differentiable_f hAss.g_ne_bot
    hxk_dom hδ hL_pos (convex_closedBall xBar (2 * ρ)) hlip hxk_2ρ hxHat_2ρ hmin hrej
  have hγ_ge_L : 2 * L / (1 - δ) + 1 < γHat := lt_of_le_of_lt (le_max_right _ _) hgt
  linarith

end ProximalSubproblem

end Papers.arxiv_2411_19256
