module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa M. Bednarczuk, Giovanni Bruccola,
   Jean-Christophe Pesquet, Krzysztof Rutkowski, "Outer Approximation Scheme for Weakly Convex
   Constrained Optimization Problems", arXiv:2409.14895, https://arxiv.org/abs/2409.14895v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2409_14895.OuterApproximation

import TauCeti.Data.EReal.Operations

/-!
# Reformulation of Constrained Weakly Convex Optimization as Minimum-Norm Problems

Epigraphical slack reformulation, lifted minimum-norm reformulation on `WithLp 2 (E × ℝ)`,
inheritance of properness, lower semicontinuity, and weak convexity, intrinsic nonconvexity of
the lifted objective constraint, convex-tilt decomposition, and exactness of the convex
relaxation in the convex regime.

## Main declarations

* `Papers.arxiv_2409_14895.p0SolutionSet`, `Papers.arxiv_2409_14895.reformSetD`:
  global minimizers of `F` over `feasibleSet g` and the subset `D` satisfying
  `(ρ / 2) * ‖x‖ ^ 2 ≤ F x + η`.
* `Papers.arxiv_2409_14895.slackFeasibleSet`, `Papers.arxiv_2409_14895.slackSolutionSet`,
  `Papers.arxiv_2409_14895.slackNormFeasibleSet`,
  `Papers.arxiv_2409_14895.slackNormSolutionSet`: epigraphical slack reformulations with and
  without the quadratic norm bound `‖x‖ ^ 2 ≤ x_n`.
* `Papers.arxiv_2409_14895.reformConstraint`,
  `Papers.arxiv_2409_14895.mem_reformSetD_iff_exists_mem_solutionSet`,
  `Papers.arxiv_2409_14895.mem_reformSetD_iff_exists_isMinOn_norm_sq`: lifted constraint family
  `f̃` on `WithLp 2 (E × ℝ)` and equivalence between `reformSetD` and minimum-norm solutions.
* `Papers.arxiv_2409_14895.isWeaklyConvexEReal_reformConstraint_none`,
  `Papers.arxiv_2409_14895.isWeaklyConvexEReal_reformConstraint_some`,
  `Papers.arxiv_2409_14895.not_isWeaklyConvexEReal_zero_reformConstraint_none`: weak convexity
  of the lifted constraints and strict nonconvexity of the `none` constraint for `0 < ρ`.
* `Papers.arxiv_2409_14895.exists_convex_decomposition_of_isWeaklyConvexEReal`,
  `Papers.arxiv_2409_14895.liftedFeasibleSet`, `Papers.arxiv_2409_14895.liftedSolutionSet`,
  `Papers.arxiv_2409_14895.convexRelaxFeasibleSet`,
  `Papers.arxiv_2409_14895.convexRelaxSolutionSet`,
  `Papers.arxiv_2409_14895.convex_convexRelaxFeasibleSet`,
  `Papers.arxiv_2409_14895.zero_snd_mem_convexRelaxSolutionSet`,
  `Papers.arxiv_2409_14895.zero_snd_mem_convexRelaxSolutionSet_zero_iff`,
  `Papers.arxiv_2409_14895.exists_mem_convexRelaxSolutionSet_zero_iff_mem_reformSetD`:
  convex-tilt decomposition, lifted formulation, convex relaxation, projection of the auxiliary
  coordinate to `0`, and exactness in the convex case.

## Source correspondence

Formalizes Section 1 problem statement (`CopyWeakConv.tex:147-162`) and Section 2
(`CopyWeakConv.tex:319-425`) of `CopyWeakConv.tex`
(`arXiv:2409.14895v1`):
* Equations , , , ,
  , , , .
* Theorem  (`CopyWeakConv.tex:329-381`).
* Remarks on weak convexity and convex decomposition (`CopyWeakConv.tex:384-400`).
* Lifted problem and convex relaxation (`CopyWeakConv.tex:402-425`).

## Formalization notes

None. (Minor index/dimension slips in  writing `1 ≤ i ≤ m` and `ℝ^n` for
`2 ≤ i ≤ m` and `ℝ^{n-1}` are normalized silently by indexing over an arbitrary type `ι` on `E`.)
-/

public section

noncomputable section

open Set

namespace Papers.arxiv_2409_14895

/-! ### Private `EReal` and Quadratic Convexity Helpers -/

section Helpers

private lemma ereal_add_coe_add_coe (z : EReal) (a b : ℝ) :
    z + (a : EReal) + (b : EReal) = z + ((a + b : ℝ) : EReal) := by
  rcases eq_or_ne z ⊥ with rfl | hbot
  · simp
  · rcases eq_or_ne z ⊤ with rfl | htop
    · simp
    · rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
        add_assoc]

private lemma ereal_add_coe_sub_coe (z : EReal) (a b : ℝ) :
    z + (a : EReal) - (b : EReal) = z + ((a - b : ℝ) : EReal) := by
  rw [sub_eq_add_neg, ← EReal.coe_neg, ereal_add_coe_add_coe, sub_eq_add_neg]

private lemma ereal_add_coe_le_coe_iff (z : EReal) (a b : ℝ) :
    z + (a : EReal) ≤ (b : EReal) ↔ z ≤ ((b - a : ℝ) : EReal) := by
  rcases eq_or_ne z ⊥ with rfl | hbot
  · simp
  · rcases eq_or_ne z ⊤ with rfl | htop
    · rw [EReal.top_add_coe, top_le_iff, top_le_iff]
      exact ⟨fun h ↦ absurd h (EReal.coe_ne_top _), fun h ↦ absurd h (EReal.coe_ne_top _)⟩
    · rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.coe_le_coe_iff,
        EReal.coe_le_coe_iff]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma ereal_add_coe_le_zero_iff (z : EReal) (a b : ℝ) :
    z + ((a - b : ℝ) : EReal) ≤ 0 ↔ z + (a : EReal) ≤ (b : EReal) := by
  rw [← EReal.coe_zero, ereal_add_coe_le_coe_iff, ereal_add_coe_le_coe_iff, zero_sub, neg_sub]

private lemma convex_combination_sq_le {a b u₁ u₂ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * u₁ + b * u₂) ^ 2 ≤ a * u₁ ^ 2 + b * u₂ ^ 2 := by
  have hdiff : a * u₁ ^ 2 + b * u₂ ^ 2 - (a * u₁ + b * u₂) ^ 2 = a * b * (u₁ - u₂) ^ 2 := by
    calc a * u₁ ^ 2 + b * u₂ ^ 2 - (a * u₁ + b * u₂) ^ 2
        = a * (a + b) * u₁ ^ 2 + b * (a + b) * u₂ ^ 2 - (a * u₁ + b * u₂) ^ 2 := by
          rw [hab, mul_one, mul_one]
      _ = a * b * (u₁ - u₂) ^ 2 := by ring
  have hnonneg : 0 ≤ a * b * (u₁ - u₂) ^ 2 := by positivity
  linarith

end Helpers

/-! ### Constrained Problem `(P0)` and Slack Reformulations -/

section ProblemP0

variable {E : Type*}

/-- Global solution set of the constrained problem minimizing `F` over `feasibleSet g`,
consisting of feasible points where `F` is finite and minimal on `feasibleSet g`. -/
def p0SolutionSet {ι : Type*} (F : E → EReal) (g : ι → E → EReal) : Set E :=
  {x ∈ feasibleSet g | F x ≠ ⊥ ∧ F x ≠ ⊤ ∧ ∀ y ∈ feasibleSet g, F x ≤ F y}

theorem p0SolutionSet_def {ι : Type*} (F : E → EReal) (g : ι → E → EReal) :
    p0SolutionSet F g =
      {x ∈ feasibleSet g | F x ≠ ⊥ ∧ F x ≠ ⊤ ∧ ∀ y ∈ feasibleSet g, F x ≤ F y} := by rfl

@[simp]
theorem mem_p0SolutionSet_iff {ι : Type*} {F : E → EReal} {g : ι → E → EReal} {x : E} :
    x ∈ p0SolutionSet F g ↔
      x ∈ feasibleSet g ∧ F x ≠ ⊥ ∧ F x ≠ ⊤ ∧ ∀ y ∈ feasibleSet g, F x ≤ F y := Iff.rfl

/-- Any two global minimizers in `p0SolutionSet F g` attain the same objective value. -/
theorem eq_of_mem_p0SolutionSet {ι : Type*} {F : E → EReal} {g : ι → E → EReal} {x₁ x₂ : E}
    (hx₁ : x₁ ∈ p0SolutionSet F g) (hx₂ : x₂ ∈ p0SolutionSet F g) :
    F x₁ = F x₂ :=
  le_antisymm (hx₁.2.2.2 x₂ hx₂.1) (hx₂.2.2.2 x₁ hx₁.1)

/-- Feasible set of the epigraphical slack reformulation minimizing `x_n` subject to
`F x + η ≤ (ρ / 2) * x_n` and `x ∈ feasibleSet g`. -/
def slackFeasibleSet {ι : Type*} (F : E → EReal) (g : ι → E → EReal) (ρ η : ℝ) : Set (E × ℝ) :=
  {p : E × ℝ | F p.1 + (η : EReal) ≤ ((ρ / 2 * p.2 : ℝ) : EReal) ∧ p.1 ∈ feasibleSet g}

theorem slackFeasibleSet_def {ι : Type*} (F : E → EReal) (g : ι → E → EReal) (ρ η : ℝ) :
    slackFeasibleSet F g ρ η =
      {p : E × ℝ | F p.1 + (η : EReal) ≤ ((ρ / 2 * p.2 : ℝ) : EReal) ∧ p.1 ∈ feasibleSet g} := by
  rfl

@[simp]
theorem mem_slackFeasibleSet_iff {ι : Type*} {F : E → EReal} {g : ι → E → EReal} {ρ η : ℝ}
    {p : E × ℝ} :
    p ∈ slackFeasibleSet F g ρ η ↔
      F p.1 + (η : EReal) ≤ ((ρ / 2 * p.2 : ℝ) : EReal) ∧ p.1 ∈ feasibleSet g := Iff.rfl

/-- Global solution set of the epigraphical slack problem minimizing the slack variable `p.2` over
`slackFeasibleSet F g ρ η`. -/
def slackSolutionSet {ι : Type*} (F : E → EReal) (g : ι → E → EReal) (ρ η : ℝ) : Set (E × ℝ) :=
  {p ∈ slackFeasibleSet F g ρ η | IsMinOn Prod.snd (slackFeasibleSet F g ρ η) p}

theorem slackSolutionSet_def {ι : Type*} (F : E → EReal) (g : ι → E → EReal) (ρ η : ℝ) :
    slackSolutionSet F g ρ η =
      {p ∈ slackFeasibleSet F g ρ η | IsMinOn Prod.snd (slackFeasibleSet F g ρ η) p} := by rfl

@[simp]
theorem mem_slackSolutionSet_iff {ι : Type*} {F : E → EReal} {g : ι → E → EReal} {ρ η : ℝ}
    {p : E × ℝ} :
    p ∈ slackSolutionSet F g ρ η ↔
      p ∈ slackFeasibleSet F g ρ η ∧ IsMinOn Prod.snd (slackFeasibleSet F g ρ η) p := Iff.rfl

/-- Characterization of optimal pairs `(xHat, x_n)` of the epigraphical slack problem in terms of
`p0SolutionSet F g` and tightness `(ρ / 2) * x_n = F xHat + η`. -/
theorem mem_slackSolutionSet_iff_mem_p0SolutionSet {ι : Type*} {F : E → EReal}
    {g : ι → E → EReal} {ρ η x_n : ℝ} {xHat : E} (hρ : 0 < ρ) (hbot : ∀ x : E, F x ≠ ⊥) :
    (xHat, x_n) ∈ slackSolutionSet F g ρ η ↔
      xHat ∈ p0SolutionSet F g ∧ ((ρ / 2 * x_n : ℝ) : EReal) = F xHat + (η : EReal) := by
  have hρ2 : 0 < ρ / 2 := half_pos hρ
  constructor
  · rintro ⟨⟨hle, hfeas⟩, hmin⟩
    have htop : F xHat ≠ ⊤ := by
      intro h
      rw [h, EReal.top_add_coe] at hle
      exact EReal.coe_ne_top _ (top_le_iff.mp hle)
    have hcoe : ((F xHat).toReal : EReal) = F xHat := EReal.coe_toReal htop (hbot xHat)
    have hle_real : (F xHat).toReal + η ≤ ρ / 2 * x_n := by
      rw [← hcoe, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
      exact hle
    let t₀ : ℝ := ((F xHat).toReal + η) / (ρ / 2)
    have ht₀_mul : ρ / 2 * t₀ = (F xHat).toReal + η := mul_div_cancel₀ _ hρ2.ne'
    have ht₀_feas : (xHat, t₀) ∈ slackFeasibleSet F g ρ η := by
      refine ⟨?_, hfeas⟩
      rw [← hcoe, ← EReal.coe_add, EReal.coe_le_coe_iff, ht₀_mul]
    have hx_n_le : x_n ≤ t₀ := hmin ht₀_feas
    have hx_n_mul : ρ / 2 * x_n ≤ (F xHat).toReal + η := by
      have := mul_le_mul_of_nonneg_left hx_n_le hρ2.le
      rwa [ht₀_mul] at this
    have heq_real : ρ / 2 * x_n = (F xHat).toReal + η := le_antisymm hx_n_mul hle_real
    refine ⟨⟨hfeas, hbot xHat, htop, fun y hy ↦ ?_⟩, ?_⟩
    · rcases eq_or_ne (F y) ⊤ with hy_top | hy_top
      · rw [hy_top]
        exact le_top
      · have hy_coe : ((F y).toReal : EReal) = F y := EReal.coe_toReal hy_top (hbot y)
        let ty : ℝ := ((F y).toReal + η) / (ρ / 2)
        have hty_mul : ρ / 2 * ty = (F y).toReal + η := mul_div_cancel₀ _ hρ2.ne'
        have hty_feas : (y, ty) ∈ slackFeasibleSet F g ρ η := by
          refine ⟨?_, hy⟩
          rw [← hy_coe, ← EReal.coe_add, EReal.coe_le_coe_iff, hty_mul]
        have hle_ty : x_n ≤ ty := hmin hty_feas
        have hmul_le : ρ / 2 * x_n ≤ ρ / 2 * ty := mul_le_mul_of_nonneg_left hle_ty hρ2.le
        rw [← hcoe, ← hy_coe, EReal.coe_le_coe_iff]
        linarith
    · rw [← hcoe, ← EReal.coe_add, heq_real]
  · rintro ⟨⟨hfeas, hbot_x, htop, hmin_F⟩, heq⟩
    refine ⟨⟨heq.symm.le, hfeas⟩, ?_⟩
    rintro ⟨y, t⟩ ⟨hle, hy⟩
    have hchain : ((ρ / 2 * x_n : ℝ) : EReal) ≤ ((ρ / 2 * t : ℝ) : EReal) := by
      rw [heq]
      exact le_trans (add_le_add_left (hmin_F y hy) (η : EReal)) hle
    exact le_of_mul_le_mul_left (EReal.coe_le_coe_iff.mp hchain) hρ2

/-- Equivalence between `p0SolutionSet F g` and projections of optimal pairs in
`slackSolutionSet F g ρ η`. -/
theorem mem_p0SolutionSet_iff_exists_mem_slackSolutionSet {ι : Type*} {F : E → EReal}
    {g : ι → E → EReal} {ρ η : ℝ} {xHat : E} (hρ : 0 < ρ) (hbot : ∀ x : E, F x ≠ ⊥) :
    xHat ∈ p0SolutionSet F g ↔ ∃ x_n : ℝ, (xHat, x_n) ∈ slackSolutionSet F g ρ η := by
  constructor
  · intro hx
    refine ⟨((F xHat).toReal + η) / (ρ / 2),
      (mem_slackSolutionSet_iff_mem_p0SolutionSet hρ hbot).mpr ⟨hx, ?_⟩⟩
    have hρ2 : ρ / 2 ≠ 0 := (half_pos hρ).ne'
    rw [mul_div_cancel₀ _ hρ2, EReal.coe_add, EReal.coe_toReal hx.2.2.1 hx.2.1]
  · rintro ⟨x_n, hx_n⟩
    exact ((mem_slackSolutionSet_iff_mem_p0SolutionSet hρ hbot).mp hx_n).1

end ProblemP0

/-! ### Set `D`, Norm-Bounded Slack Problem, and Minimum-Norm Reformulation -/

section Reformulation

variable {E : Type*} [NormedAddCommGroup E]

/-- Subset `D` of global minimizers `x ∈ p0SolutionSet F g` satisfying the quadratic lower bound
`(ρ / 2) * ‖x‖ ^ 2 ≤ F x + η`. -/
def reformSetD {ι : Type*} (F : E → EReal) (g : ι → E → EReal) (ρ η : ℝ) : Set E :=
  {x ∈ p0SolutionSet F g | ((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) ≤ F x + (η : EReal)}

theorem reformSetD_def {ι : Type*} (F : E → EReal) (g : ι → E → EReal) (ρ η : ℝ) :
    reformSetD F g ρ η =
      {x ∈ p0SolutionSet F g | ((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) ≤ F x + (η : EReal)} := by rfl

@[simp]
theorem mem_reformSetD_iff {ι : Type*} {F : E → EReal} {g : ι → E → EReal} {ρ η : ℝ} {x : E} :
    x ∈ reformSetD F g ρ η ↔
      x ∈ p0SolutionSet F g ∧ ((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) ≤ F x + (η : EReal) := Iff.rfl

theorem reformSetD_subset_p0SolutionSet {ι : Type*} (F : E → EReal) (g : ι → E → EReal)
    (ρ η : ℝ) :
    reformSetD F g ρ η ⊆ p0SolutionSet F g :=
  fun _ hx ↦ hx.1

/-- Every global minimizer `x₀ ∈ p0SolutionSet F g` belongs to `reformSetD F g ρ η` whenever
`η ≥ (ρ / 2) * ‖x₀‖ ^ 2 - (F x₀).toReal`. -/
theorem mem_reformSetD_of_mem_p0SolutionSet {ι : Type*} {F : E → EReal} {g : ι → E → EReal}
    {ρ η : ℝ} {x₀ : E} (hx₀ : x₀ ∈ p0SolutionSet F g)
    (hη : ρ / 2 * ‖x₀‖ ^ 2 - (F x₀).toReal ≤ η) :
    x₀ ∈ reformSetD F g ρ η := by
  refine ⟨hx₀, ?_⟩
  rw [← EReal.coe_toReal hx₀.2.2.1 hx₀.2.1, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

/-- Feasible set of the norm-bounded slack problem adjoining `‖x‖ ^ 2 ≤ x_n` to
`slackFeasibleSet F g ρ η`. -/
def slackNormFeasibleSet {ι : Type*} (F : E → EReal) (g : ι → E → EReal) (ρ η : ℝ) :
    Set (E × ℝ) :=
  {p ∈ slackFeasibleSet F g ρ η | ‖p.1‖ ^ 2 ≤ p.2}

theorem slackNormFeasibleSet_def {ι : Type*} (F : E → EReal) (g : ι → E → EReal) (ρ η : ℝ) :
    slackNormFeasibleSet F g ρ η = {p ∈ slackFeasibleSet F g ρ η | ‖p.1‖ ^ 2 ≤ p.2} := by rfl

@[simp]
theorem mem_slackNormFeasibleSet_iff {ι : Type*} {F : E → EReal} {g : ι → E → EReal} {ρ η : ℝ}
    {p : E × ℝ} :
    p ∈ slackNormFeasibleSet F g ρ η ↔ p ∈ slackFeasibleSet F g ρ η ∧ ‖p.1‖ ^ 2 ≤ p.2 := Iff.rfl

/-- Global solution set of the norm-bounded slack problem minimizing `p.2` over
`slackNormFeasibleSet F g ρ η`. -/
def slackNormSolutionSet {ι : Type*} (F : E → EReal) (g : ι → E → EReal) (ρ η : ℝ) :
    Set (E × ℝ) :=
  {p ∈ slackNormFeasibleSet F g ρ η | IsMinOn Prod.snd (slackNormFeasibleSet F g ρ η) p}

theorem slackNormSolutionSet_def {ι : Type*} (F : E → EReal) (g : ι → E → EReal) (ρ η : ℝ) :
    slackNormSolutionSet F g ρ η =
      {p ∈ slackNormFeasibleSet F g ρ η | IsMinOn Prod.snd (slackNormFeasibleSet F g ρ η) p} := by
  rfl

@[simp]
theorem mem_slackNormSolutionSet_iff {ι : Type*} {F : E → EReal} {g : ι → E → EReal} {ρ η : ℝ}
    {p : E × ℝ} :
    p ∈ slackNormSolutionSet F g ρ η ↔
      p ∈ slackNormFeasibleSet F g ρ η ∧ IsMinOn Prod.snd (slackNormFeasibleSet F g ρ η) p :=
  Iff.rfl

/-- Any slack-feasible pair `(x, x_n)` with `x ∈ reformSetD F g ρ η` and `0 < ρ` automatically
satisfies the norm bound `‖x‖ ^ 2 ≤ x_n`. -/
theorem norm_sq_le_of_mem_slackFeasibleSet_of_mem_reformSetD {ι : Type*} {F : E → EReal}
    {g : ι → E → EReal} {ρ η x_n : ℝ} {x : E} (hρ : 0 < ρ)
    (hfeas : (x, x_n) ∈ slackFeasibleSet F g ρ η) (hxD : x ∈ reformSetD F g ρ η) :
    ‖x‖ ^ 2 ≤ x_n := by
  have hle : ((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) ≤ ((ρ / 2 * x_n : ℝ) : EReal) :=
    le_trans hxD.2 hfeas.1
  exact le_of_mul_le_mul_left (EReal.coe_le_coe_iff.mp hle) (half_pos hρ)

/-- Under `0 < ρ` and `(reformSetD F g ρ η).Nonempty`, optimal pairs of the norm-bounded slack
problem coincide with pairs `(xHat, x_n)` where `xHat ∈ reformSetD F g ρ η` and
`(ρ / 2) * x_n = F xHat + η`. -/
theorem mem_slackNormSolutionSet_iff_mem_reformSetD {ι : Type*} {F : E → EReal}
    {g : ι → E → EReal} {ρ η x_n : ℝ} {xHat : E} (hρ : 0 < ρ) (hbot : ∀ x : E, F x ≠ ⊥)
    (hne : (reformSetD F g ρ η).Nonempty) :
    (xHat, x_n) ∈ slackNormSolutionSet F g ρ η ↔
      xHat ∈ reformSetD F g ρ η ∧ ((ρ / 2 * x_n : ℝ) : EReal) = F xHat + (η : EReal) := by
  have hρ2 : 0 < ρ / 2 := half_pos hρ
  obtain ⟨x₀, hx₀D⟩ := hne
  let t₀ : ℝ := ((F x₀).toReal + η) / (ρ / 2)
  have ht₀_eq : ((ρ / 2 * t₀ : ℝ) : EReal) = F x₀ + (η : EReal) := by
    rw [mul_div_cancel₀ _ hρ2.ne', EReal.coe_add, EReal.coe_toReal hx₀D.1.2.2.1 hx₀D.1.2.1]
  have ht₀_slack : (x₀, t₀) ∈ slackSolutionSet F g ρ η :=
    (mem_slackSolutionSet_iff_mem_p0SolutionSet hρ hbot).mpr ⟨hx₀D.1, ht₀_eq⟩
  have ht₀_norm : (x₀, t₀) ∈ slackNormFeasibleSet F g ρ η :=
    ⟨ht₀_slack.1, norm_sq_le_of_mem_slackFeasibleSet_of_mem_reformSetD hρ ht₀_slack.1 hx₀D⟩
  constructor
  · rintro ⟨⟨hfeas, hnorm⟩, hmin⟩
    have hx_n_le_t₀ : x_n ≤ t₀ := hmin ht₀_norm
    have hx_slack_sol : (xHat, x_n) ∈ slackSolutionSet F g ρ η :=
      ⟨hfeas, fun p hp ↦ le_trans hx_n_le_t₀ (ht₀_slack.2 hp)⟩
    obtain ⟨hx_p0, heq⟩ := (mem_slackSolutionSet_iff_mem_p0SolutionSet hρ hbot).mp hx_slack_sol
    refine ⟨⟨hx_p0, ?_⟩, heq⟩
    rw [← heq, EReal.coe_le_coe_iff]
    exact mul_le_mul_of_nonneg_left hnorm hρ2.le
  · rintro ⟨hxD, heq⟩
    have hx_slack_sol : (xHat, x_n) ∈ slackSolutionSet F g ρ η :=
      (mem_slackSolutionSet_iff_mem_p0SolutionSet hρ hbot).mpr ⟨hxD.1, heq⟩
    have hnorm : ‖xHat‖ ^ 2 ≤ x_n :=
      norm_sq_le_of_mem_slackFeasibleSet_of_mem_reformSetD hρ hx_slack_sol.1 hxD
    exact ⟨⟨hx_slack_sol.1, hnorm⟩, fun p hp ↦ hx_slack_sol.2 hp.1⟩

/-- Reformulated constraint family `f̃` on `WithLp 2 (E × ℝ)` indexed by `Option ι`, sending
`none` to `y ↦ F y.fst + (η - (ρ / 2) * ‖y‖ ^ 2)` and `some i` to `y ↦ g i y.fst`. -/
def reformConstraint {ι : Type*} (F : E → EReal) (g : ι → E → EReal) (ρ η : ℝ) :
    Option ι → WithLp 2 (E × ℝ) → EReal
  | none, y => F y.fst + ((η - ρ / 2 * ‖y‖ ^ 2 : ℝ) : EReal)
  | some i, y => g i y.fst

theorem reformConstraint_def {ι : Type*} (F : E → EReal) (g : ι → E → EReal) (ρ η : ℝ) :
    reformConstraint F g ρ η = fun j y ↦
      match j with
      | none => F y.fst + ((η - ρ / 2 * ‖y‖ ^ 2 : ℝ) : EReal)
      | some i => g i y.fst := by
  ext j y
  cases j <;> rfl

@[simp]
theorem reformConstraint_none {ι : Type*} (F : E → EReal) (g : ι → E → EReal) (ρ η : ℝ)
    (y : WithLp 2 (E × ℝ)) :
    reformConstraint F g ρ η none y = F y.fst + ((η - ρ / 2 * ‖y‖ ^ 2 : ℝ) : EReal) := by rfl

@[simp]
theorem reformConstraint_some {ι : Type*} (F : E → EReal) (g : ι → E → EReal) (ρ η : ℝ) (i : ι)
    (y : WithLp 2 (E × ℝ)) :
    reformConstraint F g ρ η (some i) y = g i y.fst := by rfl

/-- Subtraction form `F y.fst + η - (ρ / 2) * ‖y‖ ^ 2` of `reformConstraint F g ρ η none`. -/
theorem reformConstraint_none_eq_sub {ι : Type*} (F : E → EReal) (g : ι → E → EReal) (ρ η : ℝ)
    (y : WithLp 2 (E × ℝ)) :
    reformConstraint F g ρ η none y =
      F y.fst + (η : EReal) - ((ρ / 2 * ‖y‖ ^ 2 : ℝ) : EReal) := by
  rw [reformConstraint_none, ereal_add_coe_sub_coe]

/-- At center `z = 0`, `quadObj 0` equals `(1 / 2) * ‖x‖ ^ 2`. -/
theorem quadObj_zero_apply {X : Type*} [NormedAddCommGroup X] (x : X) :
    quadObj (0 : X) x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
  rw [quadObj_apply, sub_zero]

/-- Minimizing `‖x‖ ^ 2` on `S` is equivalent to minimizing `quadObj 0` on `S`. -/
theorem isMinOn_norm_sq_iff_isMinOn_quadObj_zero {X : Type*} [NormedAddCommGroup X]
    {S : Set X} {x₀ : X} :
    IsMinOn (fun x : X ↦ ‖x‖ ^ 2) S x₀ ↔ IsMinOn (quadObj 0) S x₀ := by
  constructor
  · intro h y hy
    change quadObj 0 x₀ ≤ quadObj 0 y
    rw [quadObj_zero_apply, quadObj_zero_apply]
    exact mul_le_mul_of_nonneg_left (h hy) (by positivity)
  · intro h y hy
    have hy' : quadObj 0 x₀ ≤ quadObj 0 y := h hy
    rw [quadObj_zero_apply, quadObj_zero_apply] at hy'
    change ‖x₀‖ ^ 2 ≤ ‖y‖ ^ 2
    linarith

/-- Equivalence between `solutionSet f 0` and global minimizers of `‖x‖ ^ 2` on `feasibleSet f`. -/
theorem mem_solutionSet_zero_iff_isMinOn_norm_sq {X ι : Type*} [NormedAddCommGroup X]
    {f : ι → X → EReal} {x₀ : X} :
    x₀ ∈ solutionSet f 0 ↔
      x₀ ∈ feasibleSet f ∧ IsMinOn (fun x : X ↦ ‖x‖ ^ 2) (feasibleSet f) x₀ := by
  rw [mem_solutionSet_iff, isMinOn_norm_sq_iff_isMinOn_quadObj_zero]

/-- Feasibility of `y : WithLp 2 (E × ℝ)` for `reformConstraint F g ρ η` is equivalent to
`(y.fst, ‖y‖ ^ 2)` belonging to `slackNormFeasibleSet F g ρ η`. -/
theorem mem_feasibleSet_reformConstraint_iff {ι : Type*} {F : E → EReal} {g : ι → E → EReal}
    {ρ η : ℝ} {y : WithLp 2 (E × ℝ)} :
    y ∈ feasibleSet (reformConstraint F g ρ η) ↔
      (y.fst, ‖y‖ ^ 2) ∈ slackNormFeasibleSet F g ρ η := by
  rw [mem_feasibleSet_iff, Option.forall, reformConstraint_none, ereal_add_coe_le_zero_iff,
    mem_slackNormFeasibleSet_iff, mem_slackFeasibleSet_iff, mem_feasibleSet_iff]
  simp only [reformConstraint_some]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2⟩, ?_⟩, fun ⟨⟨h1, h2⟩, _⟩ ↦ ⟨h1, h2⟩⟩
  rw [WithLp.prod_norm_sq_eq_of_L2]
  linarith [sq_nonneg ‖y.snd‖]

/-- Change-of-variables equivalence `x_n = ‖(xHat, y_n)‖ ^ 2` between `slackNormSolutionSet F g ρ η`
and `solutionSet (reformConstraint F g ρ η) 0`. -/
theorem mem_slackNormSolutionSet_iff_exists_mem_solutionSet {ι : Type*} {F : E → EReal}
    {g : ι → E → EReal} {ρ η x_n : ℝ} {xHat : E} :
    (xHat, x_n) ∈ slackNormSolutionSet F g ρ η ↔
      ∃ y_n : ℝ, x_n = ‖WithLp.toLp 2 (xHat, y_n)‖ ^ 2 ∧
        WithLp.toLp 2 (xHat, y_n) ∈ solutionSet (reformConstraint F g ρ η) 0 := by
  constructor
  · rintro ⟨⟨hfeas, hnorm⟩, hmin⟩
    let y_n : ℝ := Real.sqrt (x_n - ‖xHat‖ ^ 2)
    let yHat : WithLp 2 (E × ℝ) := WithLp.toLp 2 (xHat, y_n)
    have hyHat_norm : ‖yHat‖ ^ 2 = x_n := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs,
        sq_abs, Real.sq_sqrt (sub_nonneg.mpr hnorm)]
      ring
    refine ⟨y_n, hyHat_norm.symm, mem_solutionSet_zero_iff_isMinOn_norm_sq.mpr ⟨?_, ?_⟩⟩
    · rw [mem_feasibleSet_reformConstraint_iff, WithLp.toLp_fst, hyHat_norm]
      exact ⟨hfeas, hnorm⟩
    · intro y hy
      have hy_slack := mem_feasibleSet_reformConstraint_iff.mp hy
      change ‖yHat‖ ^ 2 ≤ ‖y‖ ^ 2
      rw [hyHat_norm]
      exact hmin hy_slack
  · rintro ⟨y_n, rfl, hy_sol⟩
    obtain ⟨hy_feas, hy_min⟩ := mem_solutionSet_zero_iff_isMinOn_norm_sq.mp hy_sol
    have hx_feas : (xHat, ‖WithLp.toLp 2 (xHat, y_n)‖ ^ 2) ∈ slackNormFeasibleSet F g ρ η := by
      simpa [WithLp.toLp_fst] using mem_feasibleSet_reformConstraint_iff.mp hy_feas
    refine ⟨hx_feas, ?_⟩
    rintro ⟨x, t⟩ ⟨hxt_feas, hxt_norm⟩
    let z : WithLp 2 (E × ℝ) := WithLp.toLp 2 (x, Real.sqrt (t - ‖x‖ ^ 2))
    have hz_norm : ‖z‖ ^ 2 = t := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs,
        sq_abs, Real.sq_sqrt (sub_nonneg.mpr hxt_norm)]
      ring
    have hz_feas : z ∈ feasibleSet (reformConstraint F g ρ η) := by
      rw [mem_feasibleSet_reformConstraint_iff, WithLp.toLp_fst, hz_norm]
      exact ⟨hxt_feas, hxt_norm⟩
    simpa [hz_norm] using hy_min hz_feas

/-- Equivalence between membership in `reformSetD F g ρ η` and existence of an auxiliary coordinate
`y_n : ℝ` such that `WithLp.toLp 2 (xHat, y_n)` solves Problem `(P)` at `z = 0` for
`reformConstraint F g ρ η`. -/
theorem mem_reformSetD_iff_exists_mem_solutionSet {ι : Type*} {F : E → EReal}
    {g : ι → E → EReal} {ρ η : ℝ} {xHat : E} (hρ : 0 < ρ) (hbot : ∀ x : E, F x ≠ ⊥)
    (hne : (reformSetD F g ρ η).Nonempty) :
    xHat ∈ reformSetD F g ρ η ↔
      ∃ y_n : ℝ, WithLp.toLp 2 (xHat, y_n) ∈ solutionSet (reformConstraint F g ρ η) 0 := by
  constructor
  · intro hxD
    have hρ2 : ρ / 2 ≠ 0 := (half_pos hρ).ne'
    let x_n : ℝ := ((F xHat).toReal + η) / (ρ / 2)
    have hx_eq : ((ρ / 2 * x_n : ℝ) : EReal) = F xHat + (η : EReal) := by
      rw [mul_div_cancel₀ _ hρ2, EReal.coe_add, EReal.coe_toReal hxD.1.2.2.1 hxD.1.2.1]
    have hx_sol : (xHat, x_n) ∈ slackNormSolutionSet F g ρ η :=
      (mem_slackNormSolutionSet_iff_mem_reformSetD hρ hbot hne).mpr ⟨hxD, hx_eq⟩
    obtain ⟨y_n, _, hy_sol⟩ := mem_slackNormSolutionSet_iff_exists_mem_solutionSet.mp hx_sol
    exact ⟨y_n, hy_sol⟩
  · rintro ⟨y_n, hy_sol⟩
    have hx_sol : (xHat, ‖WithLp.toLp 2 (xHat, y_n)‖ ^ 2) ∈ slackNormSolutionSet F g ρ η :=
      mem_slackNormSolutionSet_iff_exists_mem_solutionSet.mpr ⟨y_n, rfl, hy_sol⟩
    exact ((mem_slackNormSolutionSet_iff_mem_reformSetD hρ hbot hne).mp hx_sol).1

/-- Squared-norm minimization form: `xHat ∈ reformSetD F g ρ η` if and only if there exists
`y_n : ℝ` such that `WithLp.toLp 2 (xHat, y_n)` minimizes `‖y‖ ^ 2` over
`feasibleSet (reformConstraint F g ρ η)`. -/
theorem mem_reformSetD_iff_exists_isMinOn_norm_sq {ι : Type*} {F : E → EReal}
    {g : ι → E → EReal} {ρ η : ℝ} {xHat : E} (hρ : 0 < ρ) (hbot : ∀ x : E, F x ≠ ⊥)
    (hne : (reformSetD F g ρ η).Nonempty) :
    xHat ∈ reformSetD F g ρ η ↔
      ∃ y_n : ℝ, WithLp.toLp 2 (xHat, y_n) ∈ feasibleSet (reformConstraint F g ρ η) ∧
        IsMinOn (fun y : WithLp 2 (E × ℝ) ↦ ‖y‖ ^ 2)
          (feasibleSet (reformConstraint F g ρ η)) (WithLp.toLp 2 (xHat, y_n)) := by
  simp_rw [← mem_solutionSet_zero_iff_isMinOn_norm_sq]
  exact mem_reformSetD_iff_exists_mem_solutionSet hρ hbot hne

end Reformulation

/-! ### Properness, Lower Semicontinuity, and Weak Convexity of `reformConstraint` -/

section RegularityAndWeakConvexity

variable {E : Type*} [NormedAddCommGroup E]

private lemma continuous_withLp_fst : Continuous (fun y : WithLp 2 (E × ℝ) ↦ y.fst) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun y₁ y₂ ↦ ?_).continuous
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have hsq : ‖(y₁ - y₂).fst‖ ^ 2 ≤ ‖y₁ - y₂‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    linarith [sq_nonneg ‖(y₁ - y₂).snd‖]
  have hle : ‖(y₁ - y₂).fst‖ ≤ ‖y₁ - y₂‖ :=
    le_of_sq_le_sq hsq (norm_nonneg _)
  simpa using hle

/-- Properness of `F` transfers to `reformConstraint F g ρ η none`. -/
theorem isProperEReal_reformConstraint_none {ι : Type*} {F : E → EReal} {g : ι → E → EReal}
    {ρ η : ℝ} (hF : IsProperEReal F) :
    IsProperEReal (reformConstraint F g ρ η none) := by
  rw [isProperEReal_iff] at hF ⊢
  refine ⟨fun y ↦ ?_, ?_⟩
  · rw [reformConstraint_none, ne_eq, EReal.add_eq_bot_iff]
    exact not_or.mpr ⟨hF.1 y.fst, EReal.coe_ne_bot _⟩
  · obtain ⟨x₀, hx₀⟩ := hF.2
    refine ⟨WithLp.toLp 2 (x₀, 0), ?_⟩
    rw [reformConstraint_none, WithLp.toLp_fst]
    exact EReal.add_ne_top hx₀ (EReal.coe_ne_top _)

/-- Properness of `g i` transfers to `reformConstraint F g ρ η (some i)`. -/
theorem isProperEReal_reformConstraint_some {ι : Type*} {F : E → EReal} {g : ι → E → EReal}
    {ρ η : ℝ} {i : ι} (hgi : IsProperEReal (g i)) :
    IsProperEReal (reformConstraint F g ρ η (some i)) := by
  rw [isProperEReal_iff] at hgi ⊢
  obtain ⟨hbot, x₀, hx₀⟩ := hgi
  refine ⟨fun y ↦ ?_, WithLp.toLp 2 (x₀, 0), ?_⟩
  · rw [reformConstraint_some]
    exact hbot y.fst
  · rw [reformConstraint_some, WithLp.toLp_fst]
    exact hx₀

/-- Lower semicontinuity of `F` (when `∀ x, F x ≠ ⊥`) transfers to
`reformConstraint F g ρ η none`. -/
theorem lowerSemicontinuous_reformConstraint_none {ι : Type*} {F : E → EReal}
    {g : ι → E → EReal} {ρ η : ℝ} (hbot : ∀ x : E, F x ≠ ⊥) (hlsc : LowerSemicontinuous F) :
    LowerSemicontinuous (reformConstraint F g ρ η none) := by
  have hcont_fst : Continuous (fun y : WithLp 2 (E × ℝ) ↦ y.fst) := continuous_withLp_fst
  let F_shift : E → EReal := fun x ↦ F x + (η : EReal)
  have hlsc_shift : LowerSemicontinuous F_shift := by
    intro x b hb
    have hb' : b - (η : EReal) < F x := by
      rcases eq_or_ne b ⊥ with rfl | hb_bot
      · simp only [EReal.bot_sub]
        exact lt_of_le_of_ne bot_le (hbot x).symm
      · have hb_top : b ≠ ⊤ := ne_top_of_lt hb
        rw [← EReal.coe_toReal hb_top hb_bot, ← EReal.coe_sub]
        by_contra hle
        push Not at hle
        have hle' := (ereal_add_coe_le_coe_iff (F x) η b.toReal).mpr hle
        rw [EReal.coe_toReal hb_top hb_bot] at hle'
        exact not_le_of_gt hb hle'
    filter_upwards [hlsc x (b - (η : EReal)) hb'] with z hz
    rcases eq_or_ne b ⊥ with rfl | hb_bot
    · refine lt_of_le_of_ne bot_le (Ne.symm ?_)
      rw [ne_eq, EReal.add_eq_bot_iff]
      exact not_or.mpr ⟨hbot z, EReal.coe_ne_bot _⟩
    · have hb_top : b ≠ ⊤ := ne_top_of_lt hb
      rw [← EReal.coe_toReal hb_top hb_bot] at hz ⊢
      rw [← EReal.coe_sub] at hz
      by_contra hge
      have hle := (ereal_add_coe_le_coe_iff (F z) η b.toReal).mp (not_lt.mp hge)
      exact not_le_of_gt hz hle
  have hlsc_comp : LowerSemicontinuous (fun y : WithLp 2 (E × ℝ) ↦ F_shift y.fst) :=
    hlsc_shift.comp hcont_fst
  have hbot_comp : ∀ y : WithLp 2 (E × ℝ), F_shift y.fst ≠ ⊥ := fun y ↦ by
    dsimp only [F_shift]
    rw [ne_eq, EReal.add_eq_bot_iff]
    exact not_or.mpr ⟨hbot y.fst, EReal.coe_ne_bot _⟩
  have hq := lowerSemicontinuous_quadTilt (a := -(ρ / 2)) hbot_comp hlsc_comp
  have heq : quadTilt (-(ρ / 2)) (fun y : WithLp 2 (E × ℝ) ↦ F_shift y.fst) =
      reformConstraint F g ρ η none := by
    ext y
    dsimp only [F_shift]
    rw [quadTilt_apply, reformConstraint_none, ereal_add_coe_add_coe]
    congr 2
    ring
  rwa [← heq]

/-- Lower semicontinuity of `g i` transfers to `reformConstraint F g ρ η (some i)`. -/
theorem lowerSemicontinuous_reformConstraint_some {ι : Type*} {F : E → EReal}
    {g : ι → E → EReal} {ρ η : ℝ} {i : ι} (hlsc : LowerSemicontinuous (g i)) :
    LowerSemicontinuous (reformConstraint F g ρ η (some i)) := by
  have heq : reformConstraint F g ρ η (some i) =
      (g i) ∘ (fun y : WithLp 2 (E × ℝ) ↦ y.fst) := by
    ext y
    rfl
  rw [heq]
  exact hlsc.comp continuous_withLp_fst

end RegularityAndWeakConvexity

section WeakConvexityAndRelaxation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma convex_lifted_epigraph_aux {H : E → EReal}
    (hH : Convex ℝ {q : E × ℝ | H q.1 ≤ (q.2 : EReal)})
    {c η d : ℝ} (hc : 0 ≤ c) :
    Convex ℝ {p : WithLp 2 (E × ℝ) × ℝ |
      H p.1.fst + ((c * p.1.snd ^ 2 + η : ℝ) : EReal) ≤ ((d * p.2 : ℝ) : EReal)} := by
  rintro ⟨y₁, σ₁⟩ hp₁ ⟨y₂, σ₂⟩ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, ereal_add_coe_le_coe_iff] at hp₁ hp₂ ⊢
  let s₁ : ℝ := d * σ₁ - (c * y₁.snd ^ 2 + η)
  let s₂ : ℝ := d * σ₂ - (c * y₂.snd ^ 2 + η)
  have hp₁' : (y₁.fst, s₁) ∈ {q : E × ℝ | H q.1 ≤ (q.2 : EReal)} := hp₁
  have hp₂' : (y₂.fst, s₂) ∈ {q : E × ℝ | H q.1 ≤ (q.2 : EReal)} := hp₂
  have hcomb : H (a • y₁.fst + b • y₂.fst) ≤ ((a * s₁ + b * s₂ : ℝ) : EReal) := by
    have hm := hH hp₁' hp₂' ha hb hab
    simpa [Set.mem_ofPred_eq, smul_eq_mul] using hm
  have hsq : c * (a * y₁.snd + b * y₂.snd) ^ 2 ≤ c * (a * y₁.snd ^ 2 + b * y₂.snd ^ 2) :=
    mul_le_mul_of_nonneg_left (convex_combination_sq_le ha hb hab) hc
  have hlin : a * s₁ + b * s₂ ≤
      d * (a * σ₁ + b * σ₂) - (c * (a * y₁.snd + b * y₂.snd) ^ 2 + η) := by
    dsimp only [s₁, s₂]
    have hη : a * η + b * η = η := by rw [← add_mul, hab, one_mul]
    linarith
  exact le_trans hcomb (EReal.coe_le_coe_iff.mpr hlin)

/-- If `F` is `β₁`-weakly convex with `0 ≤ β₁`, then `reformConstraint F g ρ η none` is
`(β₁ + ρ)`-weakly convex on `WithLp 2 (E × ℝ)`. -/
theorem isWeaklyConvexEReal_reformConstraint_none {ι : Type*} {F : E → EReal}
    {g : ι → E → EReal} {β₁ ρ η : ℝ} (hF : IsWeaklyConvexEReal β₁ F) (hβ₁ : 0 ≤ β₁) :
    IsWeaklyConvexEReal (β₁ + ρ) (reformConstraint F g ρ η none) := by
  rw [isWeaklyConvexEReal_iff] at hF ⊢
  have hset : {p : WithLp 2 (E × ℝ) × ℝ |
      quadTilt ((β₁ + ρ) / 2) (reformConstraint F g ρ η none) p.1 ≤ (p.2 : EReal)} =
      {p : WithLp 2 (E × ℝ) × ℝ |
        quadTilt (β₁ / 2) F p.1.fst + ((β₁ / 2 * p.1.snd ^ 2 + η : ℝ) : EReal) ≤
          ((1 * p.2 : ℝ) : EReal)} := by
    ext ⟨y, t⟩
    simp only [Set.mem_ofPred_eq, quadTilt_apply, reformConstraint_none, ereal_add_coe_add_coe,
      WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, one_mul]
    have hring : η - ρ / 2 * (‖y.fst‖ ^ 2 + y.snd ^ 2) +
        (β₁ + ρ) / 2 * (‖y.fst‖ ^ 2 + y.snd ^ 2) =
        β₁ / 2 * ‖y.fst‖ ^ 2 + (β₁ / 2 * y.snd ^ 2 + η) := by ring
    rw [hring]
  rw [hset]
  exact convex_lifted_epigraph_aux hF (div_nonneg hβ₁ (by norm_num))

/-- If `g i` is `β i`-weakly convex with `0 ≤ β i`, then `reformConstraint F g ρ η (some i)` is
`β i`-weakly convex on `WithLp 2 (E × ℝ)`. -/
theorem isWeaklyConvexEReal_reformConstraint_some {ι : Type*} {F : E → EReal}
    {g : ι → E → EReal} {β : ι → ℝ} {ρ η : ℝ} {i : ι}
    (hgi : IsWeaklyConvexEReal (β i) (g i)) (hβi : 0 ≤ β i) :
    IsWeaklyConvexEReal (β i) (reformConstraint F g ρ η (some i)) := by
  rw [isWeaklyConvexEReal_iff] at hgi ⊢
  have hset : {p : WithLp 2 (E × ℝ) × ℝ |
      quadTilt (β i / 2) (reformConstraint F g ρ η (some i)) p.1 ≤ (p.2 : EReal)} =
      {p : WithLp 2 (E × ℝ) × ℝ |
        quadTilt (β i / 2) (g i) p.1.fst + ((β i / 2 * p.1.snd ^ 2 + 0 : ℝ) : EReal) ≤
          ((1 * p.2 : ℝ) : EReal)} := by
    ext ⟨y, t⟩
    simp only [Set.mem_ofPred_eq, quadTilt_apply, reformConstraint_some, ereal_add_coe_add_coe,
      WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, add_zero, one_mul]
    rw [mul_add]
  rw [hset]
  exact convex_lifted_epigraph_aux hgi (div_nonneg hβi (by norm_num))

/-- Combined weak convexity of the full constraint family `reformConstraint F g ρ η` with modulus
`j.elim (β₁ + ρ) β`. -/
theorem isWeaklyConvexEReal_reformConstraint {ι : Type*} {F : E → EReal} {g : ι → E → EReal}
    {β₁ : ℝ} {β : ι → ℝ} {ρ η : ℝ} (hF : IsWeaklyConvexEReal β₁ F) (hβ₁ : 0 ≤ β₁)
    (hg : ∀ i : ι, IsWeaklyConvexEReal (β i) (g i)) (hβ : ∀ i : ι, 0 ≤ β i) (j : Option ι) :
    IsWeaklyConvexEReal (j.elim (β₁ + ρ) β) (reformConstraint F g ρ η j) := by
  cases j with
  | none => exact isWeaklyConvexEReal_reformConstraint_none hF hβ₁
  | some i => exact isWeaklyConvexEReal_reformConstraint_some (hg i) (hβ i)

/-- Even when `F` is convex (`0`-weakly convex), for every proper `F` and `0 < ρ` the lifted
constraint `reformConstraint F g ρ η none` fails to be `0`-weakly convex (i.e., is nonconvex). -/
theorem not_isWeaklyConvexEReal_zero_reformConstraint_none {ι : Type*} {F : E → EReal}
    {g : ι → E → EReal} {ρ η : ℝ} (hF : IsProperEReal F) (hρ : 0 < ρ) :
    ¬ IsWeaklyConvexEReal 0 (reformConstraint F g ρ η none) := by
  intro hconv
  rw [isWeaklyConvexEReal_iff] at hconv
  obtain ⟨x₀, hx₀_mem⟩ := hF.nonempty_effDom
  have hx₀_top : F x₀ ≠ ⊤ := mem_effDom_iff.mp hx₀_mem
  have hx₀_bot : F x₀ ≠ ⊥ := hF.ne_bot x₀
  have hcoe : ((F x₀).toReal : EReal) = F x₀ := EReal.coe_toReal hx₀_top hx₀_bot
  let y₁ : WithLp 2 (E × ℝ) := WithLp.toLp 2 (x₀, (1 : ℝ))
  let y₂ : WithLp 2 (E × ℝ) := WithLp.toLp 2 (x₀, (-1 : ℝ))
  let t : ℝ := (F x₀).toReal + (η - ρ / 2 * (‖x₀‖ ^ 2 + 1))
  have hy₁_norm : ‖y₁‖ ^ 2 = ‖x₀‖ ^ 2 + 1 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖x₀‖ ^ 2 + ‖(1 : ℝ)‖ ^ 2 = ‖x₀‖ ^ 2 + 1
    simp
  have hy₂_norm : ‖y₂‖ ^ 2 = ‖x₀‖ ^ 2 + 1 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖x₀‖ ^ 2 + ‖(-1 : ℝ)‖ ^ 2 = ‖x₀‖ ^ 2 + 1
    simp
  have hy₁ : (y₁, t) ∈ {p : WithLp 2 (E × ℝ) × ℝ |
      quadTilt (0 / 2) (reformConstraint F g ρ η none) p.1 ≤ (p.2 : EReal)} := by
    change quadTilt (0 / 2) (reformConstraint F g ρ η none) y₁ ≤ (t : EReal)
    rw [zero_div, quadTilt_zero, reformConstraint_none, hy₁_norm]
    change F x₀ + ((η - ρ / 2 * (‖x₀‖ ^ 2 + 1) : ℝ) : EReal) ≤ (t : EReal)
    rw [← hcoe, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hy₂ : (y₂, t) ∈ {p : WithLp 2 (E × ℝ) × ℝ |
      quadTilt (0 / 2) (reformConstraint F g ρ η none) p.1 ≤ (p.2 : EReal)} := by
    change quadTilt (0 / 2) (reformConstraint F g ρ η none) y₂ ≤ (t : EReal)
    rw [zero_div, quadTilt_zero, reformConstraint_none, hy₂_norm]
    change F x₀ + ((η - ρ / 2 * (‖x₀‖ ^ 2 + 1) : ℝ) : EReal) ≤ (t : EReal)
    rw [← hcoe, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hmid := hconv hy₁ hy₂ (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by positivity) (by positivity) (by norm_num)
  have hmid_y : (1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂ = WithLp.toLp 2 (x₀, (0 : ℝ)) := by
    apply (WithLp.ofLp_injective 2)
    ext
    · change (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • x₀ = x₀
      rw [← add_smul]
      norm_num
    · change (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * (-1) = 0
      ring
  have hmid_t : (1 / 2 : ℝ) * t + (1 / 2 : ℝ) * t = t := by ring
  have hmid_norm : ‖WithLp.toLp 2 (x₀, (0 : ℝ))‖ ^ 2 = ‖x₀‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖x₀‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 = ‖x₀‖ ^ 2
    simp
  have hmid_pair :
      (1 / 2 : ℝ) • (y₁, t) + (1 / 2 : ℝ) • (y₂, t) = (WithLp.toLp 2 (x₀, (0 : ℝ)), t) :=
    Prod.ext hmid_y hmid_t
  have hmid' : quadTilt (0 / 2) (reformConstraint F g ρ η none)
      (WithLp.toLp 2 (x₀, (0 : ℝ))) ≤ (t : EReal) := by
    rw [hmid_pair] at hmid
    exact hmid
  rw [zero_div, quadTilt_zero, reformConstraint_none, hmid_norm] at hmid'
  change F x₀ + ((η - ρ / 2 * ‖x₀‖ ^ 2 : ℝ) : EReal) ≤ (t : EReal) at hmid'
  rw [← hcoe, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmid'
  dsimp only [t] at hmid'
  linarith

/-- Specialization to the constant zero objective `F = 0`: `F` is `0`-weakly convex, while for
`0 < ρ`, `reformConstraint (fun _ ↦ 0) g ρ η none` is not `0`-weakly convex. -/
theorem not_isWeaklyConvexEReal_zero_reformConstraint_zero {ι : Type*} (g : ι → E → EReal)
    {ρ η : ℝ} (hρ : 0 < ρ) :
    IsWeaklyConvexEReal 0 (fun _ : E ↦ (0 : EReal)) ∧
      ¬ IsWeaklyConvexEReal 0 (reformConstraint (fun _ : E ↦ (0 : EReal)) g ρ η none) := by
  refine ⟨?_, not_isWeaklyConvexEReal_zero_reformConstraint_none ?_ hρ⟩
  · rw [isWeaklyConvexEReal_iff]
    rintro ⟨x₁, t₁⟩ ht₁ ⟨x₂, t₂⟩ ht₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, zero_div, quadTilt_zero, ← EReal.coe_zero,
      EReal.coe_le_coe_iff] at ht₁ ht₂ ⊢
    exact add_nonneg (mul_nonneg ha ht₁) (mul_nonneg hb ht₂)
  · exact isProperEReal_iff.mpr ⟨fun _ ↦ EReal.coe_ne_bot 0, ⟨0, EReal.coe_ne_top 0⟩⟩

/-! ### Convex Decomposition, Lifted Problem, and Convex Relaxation -/

/-- A function `f : E → EReal` is `β`-weakly convex if and only if its quadratic tilt
`quadTilt (β / 2) f` is `0`-weakly convex (has convex epigraph). -/
theorem isWeaklyConvexEReal_iff_zero_quadTilt {β : ℝ} {f : E → EReal} :
    IsWeaklyConvexEReal β f ↔ IsWeaklyConvexEReal 0 (quadTilt (β / 2) f) := by
  simp only [isWeaklyConvexEReal_iff, zero_div, quadTilt_zero]

end WeakConvexityAndRelaxation

section LiftedDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- Exact recovery of `f` from its quadratic tilt `H = quadTilt (β / 2) f` via
`f x = H x - (β / 2) * ‖x‖ ^ 2`. -/
theorem eq_quadTilt_sub_norm_sq (β : ℝ) (f : E → EReal) (x : E) :
    f x = quadTilt (β / 2) f x - ((β / 2 * ‖x‖ ^ 2 : ℝ) : EReal) := by
  rw [quadTilt_apply, ereal_add_coe_sub_coe, sub_self, EReal.coe_zero, add_zero]

/-- Additive form `f x = quadTilt (β / 2) f x + (-(β / 2) * ‖x‖ ^ 2)` of the convex-tilt
decomposition. -/
theorem eq_quadTilt_add_neg_norm_sq (β : ℝ) (f : E → EReal) (x : E) :
    f x = quadTilt (β / 2) f x + ((-(β / 2) * ‖x‖ ^ 2 : ℝ) : EReal) := by
  rw [neg_mul, EReal.coe_neg, ← sub_eq_add_neg, ← eq_quadTilt_sub_norm_sq]

/-- Common epigraphical constraints of the lifted formulation and its convex relaxation on
`(y, σ) ∈ WithLp 2 (E × ℝ) × ℝ` written in terms of the convex tilts `quadTilt (β₁ / 2) F` and
`quadTilt (β i / 2) (g i)`. -/
def liftedEpigraphSet {ι : Type*} (F : E → EReal) (g : ι → E → EReal)
    (β₁ : ℝ) (β : ι → ℝ) (ρ η : ℝ) : Set (WithLp 2 (E × ℝ) × ℝ) :=
  {p : WithLp 2 (E × ℝ) × ℝ |
    quadTilt (β₁ / 2) F p.1.fst + ((β₁ / 2 * p.1.snd ^ 2 + η : ℝ) : EReal) ≤
      (((ρ + β₁) / 2 * p.2 : ℝ) : EReal) ∧
    ∀ i : ι, quadTilt (β i / 2) (g i) p.1.fst + ((β i / 2 * p.1.snd ^ 2 : ℝ) : EReal) ≤
      ((β i / 2 * p.2 : ℝ) : EReal)}

theorem liftedEpigraphSet_def {ι : Type*} (F : E → EReal) (g : ι → E → EReal)
    (β₁ : ℝ) (β : ι → ℝ) (ρ η : ℝ) :
    liftedEpigraphSet F g β₁ β ρ η =
      {p : WithLp 2 (E × ℝ) × ℝ |
        quadTilt (β₁ / 2) F p.1.fst + ((β₁ / 2 * p.1.snd ^ 2 + η : ℝ) : EReal) ≤
          (((ρ + β₁) / 2 * p.2 : ℝ) : EReal) ∧
        ∀ i : ι, quadTilt (β i / 2) (g i) p.1.fst + ((β i / 2 * p.1.snd ^ 2 : ℝ) : EReal) ≤
          ((β i / 2 * p.2 : ℝ) : EReal)} := by rfl

@[simp]
theorem mem_liftedEpigraphSet_iff {ι : Type*} {F : E → EReal} {g : ι → E → EReal}
    {β₁ : ℝ} {β : ι → ℝ} {ρ η : ℝ} {p : WithLp 2 (E × ℝ) × ℝ} :
    p ∈ liftedEpigraphSet F g β₁ β ρ η ↔
      quadTilt (β₁ / 2) F p.1.fst + ((β₁ / 2 * p.1.snd ^ 2 + η : ℝ) : EReal) ≤
        (((ρ + β₁) / 2 * p.2 : ℝ) : EReal) ∧
      ∀ i : ι, quadTilt (β i / 2) (g i) p.1.fst + ((β i / 2 * p.1.snd ^ 2 : ℝ) : EReal) ≤
        ((β i / 2 * p.2 : ℝ) : EReal) := Iff.rfl

/-- Feasible set of the exact lifted problem enforcing `σ = ‖y‖ ^ 2`. -/
def liftedFeasibleSet {ι : Type*} (F : E → EReal) (g : ι → E → EReal)
    (β₁ : ℝ) (β : ι → ℝ) (ρ η : ℝ) : Set (WithLp 2 (E × ℝ) × ℝ) :=
  {p ∈ liftedEpigraphSet F g β₁ β ρ η | p.2 = ‖p.1‖ ^ 2}

theorem liftedFeasibleSet_def {ι : Type*} (F : E → EReal) (g : ι → E → EReal)
    (β₁ : ℝ) (β : ι → ℝ) (ρ η : ℝ) :
    liftedFeasibleSet F g β₁ β ρ η =
      {p ∈ liftedEpigraphSet F g β₁ β ρ η | p.2 = ‖p.1‖ ^ 2} := by rfl

@[simp]
theorem mem_liftedFeasibleSet_iff {ι : Type*} {F : E → EReal} {g : ι → E → EReal}
    {β₁ : ℝ} {β : ι → ℝ} {ρ η : ℝ} {p : WithLp 2 (E × ℝ) × ℝ} :
    p ∈ liftedFeasibleSet F g β₁ β ρ η ↔
      p ∈ liftedEpigraphSet F g β₁ β ρ η ∧ p.2 = ‖p.1‖ ^ 2 := Iff.rfl

/-- Global solution set of the exact lifted problem minimizing `σ` (`Prod.snd`) over
`liftedFeasibleSet F g β₁ β ρ η`. -/
def liftedSolutionSet {ι : Type*} (F : E → EReal) (g : ι → E → EReal)
    (β₁ : ℝ) (β : ι → ℝ) (ρ η : ℝ) : Set (WithLp 2 (E × ℝ) × ℝ) :=
  {p ∈ liftedFeasibleSet F g β₁ β ρ η | IsMinOn Prod.snd (liftedFeasibleSet F g β₁ β ρ η) p}

theorem liftedSolutionSet_def {ι : Type*} (F : E → EReal) (g : ι → E → EReal)
    (β₁ : ℝ) (β : ι → ℝ) (ρ η : ℝ) :
    liftedSolutionSet F g β₁ β ρ η =
      {p ∈ liftedFeasibleSet F g β₁ β ρ η |
        IsMinOn Prod.snd (liftedFeasibleSet F g β₁ β ρ η) p} := by rfl

@[simp]
theorem mem_liftedSolutionSet_iff {ι : Type*} {F : E → EReal} {g : ι → E → EReal}
    {β₁ : ℝ} {β : ι → ℝ} {ρ η : ℝ} {p : WithLp 2 (E × ℝ) × ℝ} :
    p ∈ liftedSolutionSet F g β₁ β ρ η ↔
      p ∈ liftedFeasibleSet F g β₁ β ρ η ∧
        IsMinOn Prod.snd (liftedFeasibleSet F g β₁ β ρ η) p := Iff.rfl

/-- Exact equivalence between `liftedFeasibleSet F g β₁ β ρ η` and the graph of `y ↦ ‖y‖ ^ 2` over
`feasibleSet (reformConstraint F g ρ η)`. -/
theorem mem_liftedFeasibleSet_iff_mem_feasibleSet_reformConstraint {ι : Type*} {F : E → EReal}
    {g : ι → E → EReal} {β₁ : ℝ} {β : ι → ℝ} {ρ η σ : ℝ} {y : WithLp 2 (E × ℝ)} :
    (y, σ) ∈ liftedFeasibleSet F g β₁ β ρ η ↔
      y ∈ feasibleSet (reformConstraint F g ρ η) ∧ σ = ‖y‖ ^ 2 := by
  rw [mem_liftedFeasibleSet_iff, mem_liftedEpigraphSet_iff, mem_feasibleSet_iff, Option.forall,
    reformConstraint_none]
  simp only [reformConstraint_some, quadTilt_apply, ereal_add_coe_add_coe]
  constructor
  · rintro ⟨⟨h1, h2⟩, rfl⟩
    refine ⟨⟨?_, fun i ↦ ?_⟩, rfl⟩
    · rw [← ereal_add_coe_le_zero_iff] at h1
      have hring : β₁ / 2 * ‖y.fst‖ ^ 2 + (β₁ / 2 * y.snd ^ 2 + η) - (ρ + β₁) / 2 * ‖y‖ ^ 2 =
          η - ρ / 2 * ‖y‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
        ring
      rwa [hring] at h1
    · have hi := (ereal_add_coe_le_zero_iff (g i y.fst)
        (β i / 2 * ‖y.fst‖ ^ 2 + β i / 2 * y.snd ^ 2) (β i / 2 * ‖y‖ ^ 2)).mpr (h2 i)
      have hring : β i / 2 * ‖y.fst‖ ^ 2 + β i / 2 * y.snd ^ 2 - β i / 2 * ‖y‖ ^ 2 = 0 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
        ring
      rwa [hring, EReal.coe_zero, add_zero] at hi
  · rintro ⟨⟨h1, h2⟩, rfl⟩
    refine ⟨⟨?_, fun i ↦ ?_⟩, rfl⟩
    · rw [← ereal_add_coe_le_zero_iff]
      have hring : β₁ / 2 * ‖y.fst‖ ^ 2 + (β₁ / 2 * y.snd ^ 2 + η) - (ρ + β₁) / 2 * ‖y‖ ^ 2 =
          η - ρ / 2 * ‖y‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
        ring
      rwa [hring]
    · rw [← ereal_add_coe_le_zero_iff]
      have hring : β i / 2 * ‖y.fst‖ ^ 2 + β i / 2 * y.snd ^ 2 - β i / 2 * ‖y‖ ^ 2 = 0 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
        ring
      rw [hring, EReal.coe_zero, add_zero]
      exact h2 i

/-- Exact equivalence between `liftedSolutionSet F g β₁ β ρ η` and
`solutionSet (reformConstraint F g ρ η) 0`. -/
theorem mem_liftedSolutionSet_iff_mem_solutionSet_reformConstraint {ι : Type*} {F : E → EReal}
    {g : ι → E → EReal} {β₁ : ℝ} {β : ι → ℝ} {ρ η σ : ℝ} {y : WithLp 2 (E × ℝ)} :
    (y, σ) ∈ liftedSolutionSet F g β₁ β ρ η ↔
      y ∈ solutionSet (reformConstraint F g ρ η) 0 ∧ σ = ‖y‖ ^ 2 := by
  rw [mem_liftedSolutionSet_iff, mem_liftedFeasibleSet_iff_mem_feasibleSet_reformConstraint,
    mem_solutionSet_zero_iff_isMinOn_norm_sq]
  constructor
  · rintro ⟨⟨hy, rfl⟩, hmin⟩
    refine ⟨⟨hy, fun z hz ↦ ?_⟩, rfl⟩
    exact hmin (mem_liftedFeasibleSet_iff_mem_feasibleSet_reformConstraint.mpr ⟨hz, rfl⟩)
  · rintro ⟨⟨hy, hmin⟩, rfl⟩
    refine ⟨⟨hy, rfl⟩, ?_⟩
    rintro ⟨z, τ⟩ hz
    obtain ⟨hz_feas, rfl⟩ := mem_liftedFeasibleSet_iff_mem_feasibleSet_reformConstraint.mp hz
    exact hmin hz_feas

/-- Feasible set of the convex relaxation replacing `σ = ‖y‖ ^ 2` with `‖y‖ ^ 2 ≤ σ`. -/
def convexRelaxFeasibleSet {ι : Type*} (F : E → EReal) (g : ι → E → EReal)
    (β₁ : ℝ) (β : ι → ℝ) (ρ η : ℝ) : Set (WithLp 2 (E × ℝ) × ℝ) :=
  {p ∈ liftedEpigraphSet F g β₁ β ρ η | ‖p.1‖ ^ 2 ≤ p.2}

theorem convexRelaxFeasibleSet_def {ι : Type*} (F : E → EReal) (g : ι → E → EReal)
    (β₁ : ℝ) (β : ι → ℝ) (ρ η : ℝ) :
    convexRelaxFeasibleSet F g β₁ β ρ η =
      {p ∈ liftedEpigraphSet F g β₁ β ρ η | ‖p.1‖ ^ 2 ≤ p.2} := by rfl

@[simp]
theorem mem_convexRelaxFeasibleSet_iff {ι : Type*} {F : E → EReal} {g : ι → E → EReal}
    {β₁ : ℝ} {β : ι → ℝ} {ρ η : ℝ} {p : WithLp 2 (E × ℝ) × ℝ} :
    p ∈ convexRelaxFeasibleSet F g β₁ β ρ η ↔
      p ∈ liftedEpigraphSet F g β₁ β ρ η ∧ ‖p.1‖ ^ 2 ≤ p.2 := Iff.rfl

/-- Every feasible point of the exact lifted problem is feasible for `convexRelaxFeasibleSet`,
and every relaxed feasible point satisfies `0 ≤ σ`. -/
theorem liftedFeasibleSet_subset_convexRelaxFeasibleSet {ι : Type*} (F : E → EReal)
    (g : ι → E → EReal) (β₁ : ℝ) (β : ι → ℝ) (ρ η : ℝ) :
    liftedFeasibleSet F g β₁ β ρ η ⊆ convexRelaxFeasibleSet F g β₁ β ρ η :=
  fun _ ⟨hp, heq⟩ ↦ ⟨hp, heq.symm.le⟩

theorem nonneg_snd_of_mem_convexRelaxFeasibleSet {ι : Type*} {F : E → EReal}
    {g : ι → E → EReal} {β₁ : ℝ} {β : ι → ℝ} {ρ η : ℝ} {p : WithLp 2 (E × ℝ) × ℝ}
    (hp : p ∈ convexRelaxFeasibleSet F g β₁ β ρ η) :
    0 ≤ p.2 :=
  le_trans (sq_nonneg ‖p.1‖) hp.2

/-- Global solution set of the convex relaxation minimizing `σ` (`Prod.snd`) over
`convexRelaxFeasibleSet F g β₁ β ρ η`. -/
def convexRelaxSolutionSet {ι : Type*} (F : E → EReal) (g : ι → E → EReal)
    (β₁ : ℝ) (β : ι → ℝ) (ρ η : ℝ) : Set (WithLp 2 (E × ℝ) × ℝ) :=
  {p ∈ convexRelaxFeasibleSet F g β₁ β ρ η |
    IsMinOn Prod.snd (convexRelaxFeasibleSet F g β₁ β ρ η) p}

theorem convexRelaxSolutionSet_def {ι : Type*} (F : E → EReal) (g : ι → E → EReal)
    (β₁ : ℝ) (β : ι → ℝ) (ρ η : ℝ) :
    convexRelaxSolutionSet F g β₁ β ρ η =
      {p ∈ convexRelaxFeasibleSet F g β₁ β ρ η |
        IsMinOn Prod.snd (convexRelaxFeasibleSet F g β₁ β ρ η) p} := by rfl

@[simp]
theorem mem_convexRelaxSolutionSet_iff {ι : Type*} {F : E → EReal} {g : ι → E → EReal}
    {β₁ : ℝ} {β : ι → ℝ} {ρ η : ℝ} {p : WithLp 2 (E × ℝ) × ℝ} :
    p ∈ convexRelaxSolutionSet F g β₁ β ρ η ↔
      p ∈ convexRelaxFeasibleSet F g β₁ β ρ η ∧
        IsMinOn Prod.snd (convexRelaxFeasibleSet F g β₁ β ρ η) p := Iff.rfl

/-- Setting the auxiliary coordinate `y_n` to `0` preserves membership in
`convexRelaxFeasibleSet F g β₁ β ρ η` whenever `0 ≤ β₁` and `∀ i, 0 ≤ β i`. -/
theorem zero_snd_mem_convexRelaxFeasibleSet {ι : Type*} {F : E → EReal} {g : ι → E → EReal}
    {β₁ : ℝ} {β : ι → ℝ} {ρ η y_n σ : ℝ} {x : E} (hβ₁ : 0 ≤ β₁) (hβ : ∀ i : ι, 0 ≤ β i)
    (hp : (WithLp.toLp 2 (x, y_n), σ) ∈ convexRelaxFeasibleSet F g β₁ β ρ η) :
    (WithLp.toLp 2 (x, 0), σ) ∈ convexRelaxFeasibleSet F g β₁ β ρ η := by
  rcases hp with ⟨⟨h1, h2⟩, h3⟩
  refine ⟨⟨?_, fun i ↦ ?_⟩, ?_⟩
  · simp only [WithLp.toLp_fst, WithLp.toLp_snd] at h1 ⊢
    refine le_trans (add_le_add_right (EReal.coe_le_coe_iff.mpr ?_) _) h1
    nlinarith [sq_nonneg y_n]
  · simp only [WithLp.toLp_fst, WithLp.toLp_snd] at h2 ⊢
    refine le_trans (add_le_add_right (EReal.coe_le_coe_iff.mpr ?_) _) (h2 i)
    nlinarith [hβ i, sq_nonneg y_n]
  · rw [WithLp.prod_norm_sq_eq_of_L2] at h3 ⊢
    change ‖x‖ ^ 2 + ‖(y_n : ℝ)‖ ^ 2 ≤ σ at h3
    change ‖x‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 ≤ σ
    rw [norm_zero]
    linarith [sq_nonneg ‖(y_n : ℝ)‖]

/-- If `(WithLp.toLp 2 (xHat, yHat_n), σHat)` solves the convex relaxation, then
`(WithLp.toLp 2 (xHat, 0), σHat)` is also a global solution of the convex relaxation. -/
theorem zero_snd_mem_convexRelaxSolutionSet {ι : Type*} {F : E → EReal} {g : ι → E → EReal}
    {β₁ : ℝ} {β : ι → ℝ} {ρ η yHat_n σHat : ℝ} {xHat : E} (hβ₁ : 0 ≤ β₁) (hβ : ∀ i : ι, 0 ≤ β i)
    (hp : (WithLp.toLp 2 (xHat, yHat_n), σHat) ∈ convexRelaxSolutionSet F g β₁ β ρ η) :
    (WithLp.toLp 2 (xHat, 0), σHat) ∈ convexRelaxSolutionSet F g β₁ β ρ η :=
  ⟨zero_snd_mem_convexRelaxFeasibleSet hβ₁ hβ hp.1, hp.2⟩

/-- In the convex case (`β₁ = 0`, `β = 0`), `(WithLp.toLp 2 (xHat, 0), σHat)` is feasible for the
convex relaxation if and only if `(xHat, σHat)` is feasible for `slackNormFeasibleSet F g ρ η`. -/
theorem zero_snd_mem_convexRelaxFeasibleSet_zero_iff {ι : Type*} {F : E → EReal}
    {g : ι → E → EReal} {ρ η σHat : ℝ} {xHat : E} :
    (WithLp.toLp 2 (xHat, 0), σHat) ∈ convexRelaxFeasibleSet F g 0 0 ρ η ↔
      (xHat, σHat) ∈ slackNormFeasibleSet F g ρ η := by
  simp [convexRelaxFeasibleSet_def, liftedEpigraphSet_def, slackNormFeasibleSet_def,
    slackFeasibleSet_def, WithLp.prod_norm_sq_eq_of_L2, feasibleSet_def]

/-- In the convex case (`β₁ = 0`, `β = 0`), `(WithLp.toLp 2 (xHat, 0), σHat)` solves the convex
relaxation if and only if `(xHat, σHat)` solves the norm-bounded slack problem. -/
theorem zero_snd_mem_convexRelaxSolutionSet_zero_iff {ι : Type*} {F : E → EReal}
    {g : ι → E → EReal} {ρ η σHat : ℝ} {xHat : E} :
    (WithLp.toLp 2 (xHat, 0), σHat) ∈ convexRelaxSolutionSet F g 0 0 ρ η ↔
      (xHat, σHat) ∈ slackNormSolutionSet F g ρ η := by
  constructor
  · rintro ⟨hfeas, hmin⟩
    refine ⟨zero_snd_mem_convexRelaxFeasibleSet_zero_iff.mp hfeas, ?_⟩
    rintro ⟨x, σ⟩ hx
    exact hmin (zero_snd_mem_convexRelaxFeasibleSet_zero_iff.mpr hx)
  · rintro ⟨hfeas, hmin⟩
    refine ⟨zero_snd_mem_convexRelaxFeasibleSet_zero_iff.mpr hfeas, ?_⟩
    rintro ⟨y, σ⟩ hy
    have hy_ofLp : (WithLp.toLp 2 (y.fst, y.snd), σ) ∈ convexRelaxFeasibleSet F g 0 0 ρ η := hy
    have hy0 := zero_snd_mem_convexRelaxFeasibleSet le_rfl (fun _ ↦ le_rfl) hy_ofLp
    exact hmin (zero_snd_mem_convexRelaxFeasibleSet_zero_iff.mp hy0)

/-- In the convex case (`β₁ = 0`, `β = 0`), the set of objective values `σ` achieved on
`convexRelaxFeasibleSet F g 0 0 ρ η` coincides with the set of squared norms `‖y‖ ^ 2` achieved on
`feasibleSet (reformConstraint F g ρ η)`. -/
theorem image_snd_convexRelaxFeasibleSet_zero_eq {ι : Type*} (F : E → EReal)
    (g : ι → E → EReal) (ρ η : ℝ) :
    Prod.snd '' convexRelaxFeasibleSet F g 0 0 ρ η =
      (fun y : WithLp 2 (E × ℝ) ↦ ‖y‖ ^ 2) '' feasibleSet (reformConstraint F g ρ η) := by
  ext σ
  constructor
  · rintro ⟨⟨y, t⟩, hy, rfl⟩
    have hy_ofLp :
        (WithLp.toLp 2 (y.fst, y.snd), t) ∈ convexRelaxFeasibleSet F g 0 0 ρ η := hy
    have hy0 := zero_snd_mem_convexRelaxFeasibleSet_zero_iff.mp
      (zero_snd_mem_convexRelaxFeasibleSet le_rfl (fun _ ↦ le_rfl) hy_ofLp)
    let z : WithLp 2 (E × ℝ) := WithLp.toLp 2 (y.fst, Real.sqrt (t - ‖y.fst‖ ^ 2))
    have hz_norm : ‖z‖ ^ 2 = t := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs,
        sq_abs, Real.sq_sqrt (sub_nonneg.mpr hy0.2)]
      ring
    refine ⟨z, ?_, hz_norm⟩
    rw [mem_feasibleSet_reformConstraint_iff, WithLp.toLp_fst, hz_norm]
    exact hy0
  · rintro ⟨y, hy, rfl⟩
    refine ⟨(y, ‖y‖ ^ 2), liftedFeasibleSet_subset_convexRelaxFeasibleSet F g 0 0 ρ η ?_, rfl⟩
    exact mem_liftedFeasibleSet_iff_mem_feasibleSet_reformConstraint.mpr ⟨hy, rfl⟩

/-- Optimal-value exactness of the convex relaxation in the convex case (`β₁ = 0`, `β = 0`): the
infimum of `σ` over `convexRelaxFeasibleSet F g 0 0 ρ η` equals
`2 * optVal (reformConstraint F g ρ η) 0`. -/
theorem sInf_convexRelaxFeasibleSet_zero_eq_two_mul_optVal {ι : Type*} (F : E → EReal)
    (g : ι → E → EReal) (ρ η : ℝ) :
    sInf (Prod.snd '' convexRelaxFeasibleSet F g 0 0 ρ η) =
      2 * optVal (reformConstraint F g ρ η) 0 := by
  rw [image_snd_convexRelaxFeasibleSet_zero_eq, optVal_def]
  by_cases hne : (feasibleSet (reformConstraint F g ρ η)).Nonempty
  · apply le_antisymm
    · rw [← div_le_iff₀' (by norm_num : (0 : ℝ) < 2)]
      refine le_csInf (hne.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      rw [div_le_iff₀' (by norm_num : (0 : ℝ) < 2), quadObj_zero_apply]
      have hle : sInf ((fun w : WithLp 2 (E × ℝ) ↦ ‖w‖ ^ 2) ''
          feasibleSet (reformConstraint F g ρ η)) ≤ ‖y‖ ^ 2 :=
        csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; positivity⟩ ⟨y, hy, rfl⟩
      linarith
    · refine le_csInf (hne.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      have hle : sInf (quadObj 0 '' feasibleSet (reformConstraint F g ρ η)) ≤ quadObj 0 y :=
        csInf_le (bddBelow_quadObj_image 0 _) ⟨y, hy, rfl⟩
      rw [quadObj_zero_apply] at hle
      linarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Set.image_empty, Real.sInf_empty,
      mul_zero]

/-- Exactness of the convex relaxation in the convex case (`β₁ = 0`, `β = 0`): under `0 < ρ`,
`∀ x, F x ≠ ⊥`, and `(reformSetD F g ρ η).Nonempty`, the projections `xHat` of global solutions of
`convexRelaxSolutionSet F g 0 0 ρ η` coincide with `reformSetD F g ρ η`. -/
theorem exists_mem_convexRelaxSolutionSet_zero_iff_mem_reformSetD {ι : Type*} {F : E → EReal}
    {g : ι → E → EReal} {ρ η : ℝ} {xHat : E} (hρ : 0 < ρ) (hbot : ∀ x : E, F x ≠ ⊥)
    (hne : (reformSetD F g ρ η).Nonempty) :
    (∃ (yHat_n σHat : ℝ),
        (WithLp.toLp 2 (xHat, yHat_n), σHat) ∈ convexRelaxSolutionSet F g 0 0 ρ η) ↔
      xHat ∈ reformSetD F g ρ η := by
  constructor
  · rintro ⟨yHat_n, σHat, hsol⟩
    have hsol0 := zero_snd_mem_convexRelaxSolutionSet (E := E) le_rfl (fun _ ↦ le_rfl) hsol
    have hslack := zero_snd_mem_convexRelaxSolutionSet_zero_iff.mp hsol0
    exact ((mem_slackNormSolutionSet_iff_mem_reformSetD hρ hbot hne).mp hslack).1
  · intro hxD
    have hρ2 : ρ / 2 ≠ 0 := (half_pos hρ).ne'
    let σHat : ℝ := ((F xHat).toReal + η) / (ρ / 2)
    have hσHat : ((ρ / 2 * σHat : ℝ) : EReal) = F xHat + (η : EReal) := by
      rw [mul_div_cancel₀ _ hρ2, EReal.coe_add, EReal.coe_toReal hxD.1.2.2.1 hxD.1.2.1]
    have hslack : (xHat, σHat) ∈ slackNormSolutionSet F g ρ η :=
      (mem_slackNormSolutionSet_iff_mem_reformSetD hρ hbot hne).mpr ⟨hxD, hσHat⟩
    exact ⟨0, σHat, zero_snd_mem_convexRelaxSolutionSet_zero_iff.mpr hslack⟩

end LiftedDefs

section ConvexRelaxationConvexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Convex-tilt decomposition: if `F` is `β₁`-weakly convex and each `g i` is `β i`-weakly convex,
then `H = quadTilt (β₁ / 2) F` and `h i = quadTilt (β i / 2) (g i)` are `0`-weakly convex and
satisfy `F x = H x - (β₁ / 2) * ‖x‖ ^ 2` and `g i x = h i x - (β i / 2) * ‖x‖ ^ 2`. -/
theorem exists_convex_decomposition_of_isWeaklyConvexEReal {ι : Type*} {F : E → EReal}
    {g : ι → E → EReal} {β₁ : ℝ} {β : ι → ℝ}
    (hF : IsWeaklyConvexEReal β₁ F) (hg : ∀ i : ι, IsWeaklyConvexEReal (β i) (g i)) :
    ∃ (H : E → EReal) (h : ι → E → EReal),
      IsWeaklyConvexEReal 0 H ∧ (∀ i : ι, IsWeaklyConvexEReal 0 (h i)) ∧
        (∀ x : E, F x = H x - ((β₁ / 2 * ‖x‖ ^ 2 : ℝ) : EReal)) ∧
        (∀ (i : ι) (x : E), g i x = h i x - ((β i / 2 * ‖x‖ ^ 2 : ℝ) : EReal)) :=
  ⟨quadTilt (β₁ / 2) F, fun i ↦ quadTilt (β i / 2) (g i),
    isWeaklyConvexEReal_iff_zero_quadTilt.mp hF,
    fun i ↦ isWeaklyConvexEReal_iff_zero_quadTilt.mp (hg i),
    eq_quadTilt_sub_norm_sq β₁ F,
    fun i ↦ eq_quadTilt_sub_norm_sq (β i) (g i)⟩

/-- Convexity of the relaxed feasible set `convexRelaxFeasibleSet F g β₁ β ρ η` when `F` is
`β₁`-weakly convex (`0 ≤ β₁`) and each `g i` is `β i`-weakly convex (`0 ≤ β i`). -/
theorem convex_convexRelaxFeasibleSet {ι : Type*} {F : E → EReal} {g : ι → E → EReal}
    {β₁ : ℝ} {β : ι → ℝ} {ρ η : ℝ}
    (hF : IsWeaklyConvexEReal β₁ F) (hβ₁ : 0 ≤ β₁)
    (hg : ∀ i : ι, IsWeaklyConvexEReal (β i) (g i)) (hβ : ∀ i : ι, 0 ≤ β i) :
    Convex ℝ (convexRelaxFeasibleSet F g β₁ β ρ η) := by
  have h1 : Convex ℝ {p : WithLp 2 (E × ℝ) × ℝ |
      quadTilt (β₁ / 2) F p.1.fst + ((β₁ / 2 * p.1.snd ^ 2 + η : ℝ) : EReal) ≤
        (((ρ + β₁) / 2 * p.2 : ℝ) : EReal)} :=
    convex_lifted_epigraph_aux (isWeaklyConvexEReal_iff.mp hF) (div_nonneg hβ₁ (by norm_num))
  have h2 : ∀ i : ι, Convex ℝ {p : WithLp 2 (E × ℝ) × ℝ |
      quadTilt (β i / 2) (g i) p.1.fst + ((β i / 2 * p.1.snd ^ 2 : ℝ) : EReal) ≤
        ((β i / 2 * p.2 : ℝ) : EReal)} := by
    intro i
    simpa [add_zero] using convex_lifted_epigraph_aux (isWeaklyConvexEReal_iff.mp (hg i))
      (η := 0) (d := β i / 2) (div_nonneg (hβ i) (by norm_num))
  have h3 : Convex ℝ {p : WithLp 2 (E × ℝ) × ℝ | ‖p.1‖ ^ 2 ≤ p.2} := by
    rintro ⟨y₁, σ₁⟩ hσ₁ ⟨y₂, σ₂⟩ hσ₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hσ₁ hσ₂ ⊢
    have htri : ‖a • y₁ + b • y₂‖ ≤ a * ‖y₁‖ + b * ‖y₂‖ := by
      calc ‖a • y₁ + b • y₂‖ ≤ ‖a • y₁‖ + ‖b • y₂‖ := norm_add_le _ _
        _ = a * ‖y₁‖ + b * ‖y₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hsq1 : ‖a • y₁ + b • y₂‖ ^ 2 ≤ (a * ‖y₁‖ + b * ‖y₂‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hsq2 : (a * ‖y₁‖ + b * ‖y₂‖) ^ 2 ≤ a * ‖y₁‖ ^ 2 + b * ‖y₂‖ ^ 2 :=
      convex_combination_sq_le ha hb hab
    linarith [mul_le_mul_of_nonneg_left hσ₁ ha, mul_le_mul_of_nonneg_left hσ₂ hb]
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  exact ⟨⟨h1 hp₁.1.1 hp₂.1.1 ha hb hab, fun i ↦ h2 i (hp₁.1.2 i) (hp₂.1.2 i) ha hb hab⟩,
    h3 hp₁.2 hp₂.2 ha hb hab⟩

end ConvexRelaxationConvexity

end Papers.arxiv_2409_14895
