/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moslem Zamani, François Glineur, Julien M.
   Hendrickx, "On the Set of Possible Minimizers of a Sum of Convex Functions",
   arXiv:2403.05467, https://arxiv.org/abs/2403.05467. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_05467.Prelim

/-!
# Section 3: Sum of Two Smooth or One-Smooth Strongly Convex Functions

Formalization under standard Lean axioms of Propositions 3.1 and 3.2 of Zamani, Glineur, and
Hendrickx, "On the Set of Possible Minimizers of a Sum of Convex Functions" (`arXiv:2403.05467`),
including exact potential-minimizer characterizations, boundedness, closedness, zero-curvature
universality, weighted-focal-point interiority, and the `L₂ → ∞` limiting correspondence.

## Main declarations

- `Papers.arxiv_2403_05467.prop_3_1_two_smooth`: characterization for two smooth strongly convex
  summands (`0 ≤ μ₁ < L₁ < ∞`, `0 ≤ μ₂ < L₂ < ∞`).
- `Papers.arxiv_2403_05467.prop_3_1_bounded`: explicit norm bound and `Bornology.IsBounded`
  when `0 < μ₁ + μ₂`.
- `Papers.arxiv_2403_05467.prop_3_1_closed`: `IsClosed` for the two-smooth minimizer set.
- `Papers.arxiv_2403_05467.prop_3_1_zero_mu`: universality of `Set.univ` when `μ₁ = μ₂ = 0`.
- `Papers.arxiv_2403_05467.prop_3_1_focal_strict_and_nonempty_interior`: strict feasibility and
  nonempty topological interior at the weighted focal point when `x₁Star ≠ x₂Star`.
- `Papers.arxiv_2403_05467.prop_3_2_one_smooth`: characterization when `L₁ < ∞` and `L₂ = ⊤`.
- `Papers.arxiv_2403_05467.prop_3_2_bounded`: `Bornology.IsBounded` when `0 < μ₁ + μ₂`.
- `Papers.arxiv_2403_05467.prop_3_2_closed`: `IsClosed` for the one-smooth minimizer set.
- `Papers.arxiv_2403_05467.prop_3_1_tendsto_prop_3_2`: `L₂ → ∞` limiting convergence of the
  normalized Proposition 3.1 inequality to Proposition 3.2 and asymptotic implication.

## Source correspondence

Anchored to `main.tex` (`arXiv:2403.05467`), Section 3
(`\label{Prop.1}` and `\label{Prop.2}`, lines 282–414).

## Formalization Notes

None in this module (the subscript typo `f₁, f₂ ∈ M_{μ, L}` on line 367 for
`M_{μ₁, L₁}(x₁Star)` and `M_{μ₂, ∞}(x₂Star)` is resolved directly in `prop_3_2_one_smooth`).
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators NNReal InnerProductSpace RealInnerProductSpace
open PaperLib.Optimization

namespace Papers.arxiv_2403_05467

section Helpers

private lemma two_smul_sub_add_two_smul_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a₁ a₂ : ℝ) (xStar x₁Star x₂Star : H) :
    ((a₁ / 2) • (xStar - x₁Star)) - (-((a₂ / 2) • (xStar - x₂Star))) =
      (1 / 2 : ℝ) • (a₁ • (xStar - x₁Star) + a₂ • (xStar - x₂Star)) := by
  module

end Helpers

/-! ### Section 3: Two Smooth Strongly Convex Functions (Proposition 3.1) -/

section TwoSmooth

/-- **Characterization of potential minimizers for two smooth strongly convex functions
(`Proposition \ref{Prop.1}`)**: for `0 ≤ μ₁ < L₁` and `0 ≤ μ₂ < L₂` on a real Hilbert space `H`,
`xStar` minimizes `f₁ + f₂` for some `f₁ ∈ Optimization.IsSmoothStronglyConvexMin μ₁ ↑L₁ x₁Star`
and `f₂ ∈ Optimization.IsSmoothStronglyConvexMin μ₂ ↑L₂ x₂Star` if and only if
`‖(L₁ + μ₁) • (xStar - x₁Star) + (L₂ + μ₂) • (xStar - x₂Star)‖ ≤
(L₁ - μ₁) * ‖xStar - x₁Star‖ + (L₂ - μ₂) * ‖xStar - x₂Star‖`. -/
theorem prop_3_1_two_smooth
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {μ₁ L₁ μ₂ L₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (hμL₁ : μ₁ < L₁)
    (hμ₂ : 0 ≤ μ₂) (hμL₂ : μ₂ < L₂) (x₁Star x₂Star xStar : H) :
    (∃ f₁ f₂ : H → EReal,
      IsSmoothStronglyConvexMin μ₁ (L₁ : WithTop ℝ) x₁Star f₁ ∧
      IsSmoothStronglyConvexMin μ₂ (L₂ : WithTop ℝ) x₂Star f₂ ∧
      IsMinOn (fun x ↦ f₁ x + f₂ x) Set.univ xStar) ↔
      ‖(L₁ + μ₁) • (xStar - x₁Star) + (L₂ + μ₂) • (xStar - x₂Star)‖ ≤
        (L₁ - μ₁) * ‖xStar - x₁Star‖ + (L₂ - μ₂) * ‖xStar - x₂Star‖ := by
  have hL₁_nn : 0 ≤ L₁ := hμ₁.trans hμL₁.le
  have hr₁ : 0 ≤ ((L₁ - μ₁) / 2) * ‖xStar - x₁Star‖ :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hμL₁.le) (by norm_num)) (norm_nonneg _)
  have hr₂ : 0 ≤ ((L₂ - μ₂) / 2) * ‖xStar - x₂Star‖ :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hμL₂.le) (by norm_num)) (norm_nonneg _)
  have hball := exists_mem_ball_pair_iff
    (c₁ := ((L₁ + μ₁) / 2) • (xStar - x₁Star))
    (c₂ := -(((L₂ + μ₂) / 2) • (xStar - x₂Star))) hr₁ hr₂
  rw [two_smul_sub_add_two_smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)] at hball
  have hscale : (1 / 2 : ℝ) * ‖(L₁ + μ₁) • (xStar - x₁Star) + (L₂ + μ₂) • (xStar - x₂Star)‖ ≤
      ((L₁ - μ₁) / 2) * ‖xStar - x₁Star‖ + ((L₂ - μ₂) / 2) * ‖xStar - x₂Star‖ ↔
      ‖(L₁ + μ₁) • (xStar - x₁Star) + (L₂ + μ₂) • (xStar - x₂Star)‖ ≤
        (L₁ - μ₁) * ‖xStar - x₁Star‖ + (L₂ - μ₂) * ‖xStar - x₂Star‖ := by
    constructor <;> intro h <;> linarith
  rw [← hscale, ← hball]
  constructor
  · rintro ⟨f₁, f₂, hf₁, hf₂, hmin⟩
    obtain ⟨g, hg₁, hg₂⟩ := (isMinOn_add_iff_exists_mem_subdifferential
      hf₁.toIsSmoothStronglyConvex hL₁_nn hf₂.toIsSmoothStronglyConvex).mp hmin
    refine ⟨g, ?_, ?_⟩
    · exact (exists_isSmoothStronglyConvexMin_mem_subdifferential_iff_ball
        hμ₁ hμL₁ xStar x₁Star g).mp ⟨f₁, hf₁, hg₁⟩
    · have h2 := (exists_isSmoothStronglyConvexMin_mem_subdifferential_iff_ball
        hμ₂ hμL₂ xStar x₂Star (-g)).mp ⟨f₂, hf₂, hg₂⟩
      rwa [show -g - ((L₂ + μ₂) / 2) • (xStar - x₂Star) =
        -(g - -(((L₂ + μ₂) / 2) • (xStar - x₂Star))) by abel, norm_neg] at h2
  · rintro ⟨g, hg₁, hg₂⟩
    obtain ⟨f₁, hf₁, hsub₁⟩ := (exists_isSmoothStronglyConvexMin_mem_subdifferential_iff_ball
      hμ₁ hμL₁ xStar x₁Star g).mpr hg₁
    have hg₂' : ‖-g - ((L₂ + μ₂) / 2) • (xStar - x₂Star)‖ ≤
        ((L₂ - μ₂) / 2) * ‖xStar - x₂Star‖ := by
      rwa [show -g - ((L₂ + μ₂) / 2) • (xStar - x₂Star) =
        -(g - -(((L₂ + μ₂) / 2) • (xStar - x₂Star))) by abel, norm_neg]
    obtain ⟨f₂, hf₂, hsub₂⟩ := (exists_isSmoothStronglyConvexMin_mem_subdifferential_iff_ball
      hμ₂ hμL₂ xStar x₂Star (-g)).mpr hg₂'
    exact ⟨f₁, f₂, hf₁, hf₂,
      isMinOn_add_of_mem_subdifferential_neg hf₁.ne_bot hf₂.ne_bot hsub₁ hsub₂⟩

private lemma prop_3_1_norm_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ₁ L₁ μ₂ L₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (hμL₁ : μ₁ < L₁)
    (hμ₂ : 0 ≤ μ₂) (hμL₂ : μ₂ < L₂) {x₁Star x₂Star xStar : H}
    (hineq : ‖(L₁ + μ₁) • (xStar - x₁Star) + (L₂ + μ₂) • (xStar - x₂Star)‖ ≤
      (L₁ - μ₁) * ‖xStar - x₁Star‖ + (L₂ - μ₂) * ‖xStar - x₂Star‖) :
    (μ₁ + μ₂) * ‖xStar‖ ≤ L₁ * ‖x₁Star‖ + L₂ * ‖x₂Star‖ := by
  have hS_pos : 0 < L₁ + μ₁ + L₂ + μ₂ := by linarith
  have hsplit : (L₁ + μ₁) • (xStar - x₁Star) + (L₂ + μ₂) • (xStar - x₂Star) =
      (L₁ + μ₁ + L₂ + μ₂) • xStar - ((L₁ + μ₁) • x₁Star + (L₂ + μ₂) • x₂Star) := by
    module
  have hrev : (L₁ + μ₁ + L₂ + μ₂) * ‖xStar‖ -
      ‖(L₁ + μ₁) • x₁Star + (L₂ + μ₂) • x₂Star‖ ≤
      ‖(L₁ + μ₁) • (xStar - x₁Star) + (L₂ + μ₂) • (xStar - x₂Star)‖ := by
    rw [hsplit]
    calc (L₁ + μ₁ + L₂ + μ₂) * ‖xStar‖ - ‖(L₁ + μ₁) • x₁Star + (L₂ + μ₂) • x₂Star‖
        = ‖(L₁ + μ₁ + L₂ + μ₂) • xStar‖ - ‖(L₁ + μ₁) • x₁Star + (L₂ + μ₂) • x₂Star‖ := by
          rw [norm_smul, Real.norm_of_nonneg hS_pos.le]
      _ ≤ ‖(L₁ + μ₁ + L₂ + μ₂) • xStar - ((L₁ + μ₁) • x₁Star + (L₂ + μ₂) • x₂Star)‖ :=
          norm_sub_norm_le _ _
  have hc_tri : ‖(L₁ + μ₁) • x₁Star + (L₂ + μ₂) • x₂Star‖ ≤
      (L₁ + μ₁) * ‖x₁Star‖ + (L₂ + μ₂) * ‖x₂Star‖ := by
    calc ‖(L₁ + μ₁) • x₁Star + (L₂ + μ₂) • x₂Star‖
        ≤ ‖(L₁ + μ₁) • x₁Star‖ + ‖(L₂ + μ₂) • x₂Star‖ := norm_add_le _ _
      _ = (L₁ + μ₁) * ‖x₁Star‖ + (L₂ + μ₂) * ‖x₂Star‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
            Real.norm_of_nonneg (by linarith)]
  have hr_tri : (L₁ - μ₁) * ‖xStar - x₁Star‖ + (L₂ - μ₂) * ‖xStar - x₂Star‖ ≤
      (L₁ - μ₁) * (‖xStar‖ + ‖x₁Star‖) + (L₂ - μ₂) * (‖xStar‖ + ‖x₂Star‖) :=
    add_le_add (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by linarith))
      (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by linarith))
  linarith

/-- **Boundedness of the potential minimizer set for two smooth strongly convex functions**: if
`0 < μ₁ + μ₂`, every point `xStar` satisfying the two-ball inequality obeys
`(μ₁ + μ₂) * ‖xStar‖ ≤ L₁ * ‖x₁Star‖ + L₂ * ‖x₂Star‖`, and the set of potential minimizers is
bounded (`Bornology.IsBounded`). -/
theorem prop_3_1_bounded
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {μ₁ L₁ μ₂ L₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (hμL₁ : μ₁ < L₁)
    (hμ₂ : 0 ≤ μ₂) (hμL₂ : μ₂ < L₂) (hμ_pos : 0 < μ₁ + μ₂) (x₁Star x₂Star : H) :
    (∀ xStar : H,
      ‖(L₁ + μ₁) • (xStar - x₁Star) + (L₂ + μ₂) • (xStar - x₂Star)‖ ≤
        (L₁ - μ₁) * ‖xStar - x₁Star‖ + (L₂ - μ₂) * ‖xStar - x₂Star‖ →
      (μ₁ + μ₂) * ‖xStar‖ ≤ L₁ * ‖x₁Star‖ + L₂ * ‖x₂Star‖) ∧
    Bornology.IsBounded {xStar : H | ∃ f₁ f₂ : H → EReal,
      IsSmoothStronglyConvexMin μ₁ (L₁ : WithTop ℝ) x₁Star f₁ ∧
      IsSmoothStronglyConvexMin μ₂ (L₂ : WithTop ℝ) x₂Star f₂ ∧
      IsMinOn (fun x ↦ f₁ x + f₂ x) Set.univ xStar} := by
  refine ⟨fun xStar h ↦ prop_3_1_norm_le hμ₁ hμL₁ hμ₂ hμL₂ h, ?_⟩
  rw [isBounded_iff_forall_norm_le]
  refine ⟨(L₁ * ‖x₁Star‖ + L₂ * ‖x₂Star‖) / (μ₁ + μ₂), fun xStar hx ↦ ?_⟩
  rw [mem_ofPred_eq, prop_3_1_two_smooth hμ₁ hμL₁ hμ₂ hμL₂] at hx
  exact (le_div_iff₀ hμ_pos).mpr (by linarith [prop_3_1_norm_le hμ₁ hμL₁ hμ₂ hμL₂ hx])

/-- **Closedness of the potential minimizer set for two smooth strongly convex functions**. -/
theorem prop_3_1_closed
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {μ₁ L₁ μ₂ L₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (hμL₁ : μ₁ < L₁)
    (hμ₂ : 0 ≤ μ₂) (hμL₂ : μ₂ < L₂) (x₁Star x₂Star : H) :
    IsClosed {xStar : H | ∃ f₁ f₂ : H → EReal,
      IsSmoothStronglyConvexMin μ₁ (L₁ : WithTop ℝ) x₁Star f₁ ∧
      IsSmoothStronglyConvexMin μ₂ (L₂ : WithTop ℝ) x₂Star f₂ ∧
      IsMinOn (fun x ↦ f₁ x + f₂ x) Set.univ xStar} := by
  have heq : {xStar : H | ∃ f₁ f₂ : H → EReal,
        IsSmoothStronglyConvexMin μ₁ (L₁ : WithTop ℝ) x₁Star f₁ ∧
        IsSmoothStronglyConvexMin μ₂ (L₂ : WithTop ℝ) x₂Star f₂ ∧
        IsMinOn (fun x ↦ f₁ x + f₂ x) Set.univ xStar} =
      {xStar : H |
        ‖(L₁ + μ₁) • (xStar - x₁Star) + (L₂ + μ₂) • (xStar - x₂Star)‖ ≤
          (L₁ - μ₁) * ‖xStar - x₁Star‖ + (L₂ - μ₂) * ‖xStar - x₂Star‖} := by
    ext xStar
    exact prop_3_1_two_smooth hμ₁ hμL₁ hμ₂ hμL₂ x₁Star x₂Star xStar
  rw [heq]
  have hlhs : Continuous (fun x : H ↦
      ‖(L₁ + μ₁) • (x - x₁Star) + (L₂ + μ₂) • (x - x₂Star)‖) := by fun_prop
  have hrhs : Continuous (fun x : H ↦
      (L₁ - μ₁) * ‖x - x₁Star‖ + (L₂ - μ₂) * ‖x - x₂Star‖) := by fun_prop
  exact isClosed_le hlhs hrhs

/-- **Universality of the potential minimizer set in the unregularized convex case**: when
`μ₁ = 0` and `μ₂ = 0` (with `0 < L₁` and `0 < L₂`), every `xStar : H` is a potential minimizer of
`f₁ + f₂`. -/
theorem prop_3_1_zero_mu
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ₁ L₁ μ₂ L₂ : ℝ} (hμ₁ : μ₁ = 0) (hμ₂ : μ₂ = 0) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (x₁Star x₂Star xStar : H) :
    ∃ f₁ f₂ : H → EReal,
      IsSmoothStronglyConvexMin μ₁ (L₁ : WithTop ℝ) x₁Star f₁ ∧
      IsSmoothStronglyConvexMin μ₂ (L₂ : WithTop ℝ) x₂Star f₂ ∧
      IsMinOn (fun x ↦ f₁ x + f₂ x) Set.univ xStar := by
  subst hμ₁ hμ₂
  refine ⟨quadMinFun 0 x₁Star, quadMinFun 0 x₂Star,
    (isSmoothStronglyConvexMin_quadMinFun 0 le_rfl x₁Star).mono le_rfl
      (WithTop.coe_le_coe.mpr hL₁.le),
    (isSmoothStronglyConvexMin_quadMinFun 0 le_rfl x₂Star).mono le_rfl
      (WithTop.coe_le_coe.mpr hL₂.le), ?_⟩
  rw [isMinOn_univ_iff]
  intro y
  simp [quadMinFun_apply]

/-- **Strict feasibility and nonempty interior at the weighted focal point**: when
`x₁Star ≠ x₂Star`, the focal point `x_f = ((L₁ + μ₁) / (L₁ + μ₁ + L₂ + μ₂)) • x₁Star +
((L₂ + μ₂) / (L₁ + μ₁ + L₂ + μ₂)) • x₂Star` strictly satisfies the characterization inequality and
lies in the topological `interior` of the potential minimizer set. -/
theorem prop_3_1_focal_strict_and_nonempty_interior
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {μ₁ L₁ μ₂ L₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (hμL₁ : μ₁ < L₁)
    (hμ₂ : 0 ≤ μ₂) (hμL₂ : μ₂ < L₂) {x₁Star x₂Star : H} (hx_ne : x₁Star ≠ x₂Star) :
    let x_f : H :=
      ((L₁ + μ₁) / (L₁ + μ₁ + L₂ + μ₂)) • x₁Star +
        ((L₂ + μ₂) / (L₁ + μ₁ + L₂ + μ₂)) • x₂Star
    ‖(L₁ + μ₁) • (x_f - x₁Star) + (L₂ + μ₂) • (x_f - x₂Star)‖ <
        (L₁ - μ₁) * ‖x_f - x₁Star‖ + (L₂ - μ₂) * ‖x_f - x₂Star‖ ∧
      x_f ∈ interior {xStar : H | ∃ f₁ f₂ : H → EReal,
        IsSmoothStronglyConvexMin μ₁ (L₁ : WithTop ℝ) x₁Star f₁ ∧
        IsSmoothStronglyConvexMin μ₂ (L₂ : WithTop ℝ) x₂Star f₂ ∧
        IsMinOn (fun x ↦ f₁ x + f₂ x) Set.univ xStar} := by
  intro x_f
  have hS_pos : 0 < L₁ + μ₁ + L₂ + μ₂ := by linarith
  have hS_ne : L₁ + μ₁ + L₂ + μ₂ ≠ 0 := hS_pos.ne'
  have hlhs_zero : (L₁ + μ₁) • (x_f - x₁Star) + (L₂ + μ₂) • (x_f - x₂Star) = 0 := by
    dsimp only [x_f]
    have h1 : (L₁ + μ₁) * ((L₁ + μ₁) / (L₁ + μ₁ + L₂ + μ₂) - 1) +
        (L₂ + μ₂) * ((L₁ + μ₁) / (L₁ + μ₁ + L₂ + μ₂)) = 0 := by
      field_simp [hS_ne]
      ring
    have h2 : (L₁ + μ₁) * ((L₂ + μ₂) / (L₁ + μ₁ + L₂ + μ₂)) +
        (L₂ + μ₂) * ((L₂ + μ₂) / (L₁ + μ₁ + L₂ + μ₂) - 1) = 0 := by
      field_simp [hS_ne]
      ring
    calc (L₁ + μ₁) • (((L₁ + μ₁) / (L₁ + μ₁ + L₂ + μ₂)) • x₁Star +
            ((L₂ + μ₂) / (L₁ + μ₁ + L₂ + μ₂)) • x₂Star - x₁Star) +
          (L₂ + μ₂) • (((L₁ + μ₁) / (L₁ + μ₁ + L₂ + μ₂)) • x₁Star +
            ((L₂ + μ₂) / (L₁ + μ₁ + L₂ + μ₂)) • x₂Star - x₂Star)
        = ((L₁ + μ₁) * ((L₁ + μ₁) / (L₁ + μ₁ + L₂ + μ₂) - 1) +
            (L₂ + μ₂) * ((L₁ + μ₁) / (L₁ + μ₁ + L₂ + μ₂))) • x₁Star +
          ((L₁ + μ₁) * ((L₂ + μ₂) / (L₁ + μ₁ + L₂ + μ₂)) +
            (L₂ + μ₂) * ((L₂ + μ₂) / (L₁ + μ₁ + L₂ + μ₂) - 1)) • x₂Star := by module
      _ = 0 := by rw [h1, h2, zero_smul, zero_smul, zero_add]
  have hxf_diff₁ : x_f - x₁Star = ((L₂ + μ₂) / (L₁ + μ₁ + L₂ + μ₂)) • (x₂Star - x₁Star) := by
    dsimp only [x_f]
    have hc : (L₁ + μ₁) / (L₁ + μ₁ + L₂ + μ₂) - 1 = -((L₂ + μ₂) / (L₁ + μ₁ + L₂ + μ₂)) := by
      field_simp [hS_ne]
      ring
    calc ((L₁ + μ₁) / (L₁ + μ₁ + L₂ + μ₂)) • x₁Star +
          ((L₂ + μ₂) / (L₁ + μ₁ + L₂ + μ₂)) • x₂Star - x₁Star
        = ((L₁ + μ₁) / (L₁ + μ₁ + L₂ + μ₂) - 1) • x₁Star +
          ((L₂ + μ₂) / (L₁ + μ₁ + L₂ + μ₂)) • x₂Star := by module
      _ = -((L₂ + μ₂) / (L₁ + μ₁ + L₂ + μ₂)) • x₁Star +
          ((L₂ + μ₂) / (L₁ + μ₁ + L₂ + μ₂)) • x₂Star := by rw [hc]
      _ = ((L₂ + μ₂) / (L₁ + μ₁ + L₂ + μ₂)) • (x₂Star - x₁Star) := by module
  have hstrict : ‖(L₁ + μ₁) • (x_f - x₁Star) + (L₂ + μ₂) • (x_f - x₂Star)‖ <
      (L₁ - μ₁) * ‖x_f - x₁Star‖ + (L₂ - μ₂) * ‖x_f - x₂Star‖ := by
    rw [hlhs_zero, norm_zero, hxf_diff₁, norm_smul,
      Real.norm_of_nonneg (div_nonneg (by linarith) hS_pos.le)]
    have hpos₁ : 0 < (L₁ - μ₁) * (((L₂ + μ₂) / (L₁ + μ₁ + L₂ + μ₂)) * ‖x₂Star - x₁Star‖) := by
      have hL₂μ₂ : 0 < L₂ + μ₂ := by linarith
      have hM₁ : 0 < L₁ - μ₁ := sub_pos.mpr hμL₁
      have hnorm : 0 < ‖x₂Star - x₁Star‖ := norm_sub_pos_iff.mpr hx_ne.symm
      positivity
    have hnn₂ : 0 ≤ (L₂ - μ₂) * ‖x_f - x₂Star‖ :=
      mul_nonneg (sub_nonneg.mpr hμL₂.le) (norm_nonneg _)
    linarith
  refine ⟨hstrict, ?_⟩
  let lhs : H → ℝ := fun x ↦ ‖(L₁ + μ₁) • (x - x₁Star) + (L₂ + μ₂) • (x - x₂Star)‖
  let rhs : H → ℝ := fun x ↦ (L₁ - μ₁) * ‖x - x₁Star‖ + (L₂ - μ₂) * ‖x - x₂Star‖
  have hlhs_cont : Continuous lhs := by dsimp only [lhs]; fun_prop
  have hrhs_cont : Continuous rhs := by dsimp only [rhs]; fun_prop
  have hU_open : IsOpen {x : H | lhs x < rhs x} := isOpen_lt hlhs_cont hrhs_cont
  have hU_sub : {x : H | lhs x < rhs x} ⊆ {xStar : H | ∃ f₁ f₂ : H → EReal,
      IsSmoothStronglyConvexMin μ₁ (L₁ : WithTop ℝ) x₁Star f₁ ∧
      IsSmoothStronglyConvexMin μ₂ (L₂ : WithTop ℝ) x₂Star f₂ ∧
      IsMinOn (fun x ↦ f₁ x + f₂ x) Set.univ xStar} := by
    intro x hx
    rw [mem_ofPred_eq, prop_3_1_two_smooth hμ₁ hμL₁ hμ₂ hμL₂]
    exact le_of_lt hx
  exact mem_interior.mpr ⟨{x : H | lhs x < rhs x}, hU_sub, hU_open, hstrict⟩

end TwoSmooth

/-! ### Section 3: One Smooth and One Nonsmooth Function (Proposition 3.2) -/

section OneSmooth

/-- **Characterization of potential minimizers when one summand is nonsmooth
(`Proposition \ref{Prop.2}`)**: for `0 ≤ μ₁ < L₁` and `0 ≤ μ₂` on a real Hilbert space `H`,
`xStar` minimizes `f₁ + f₂` for some `f₁ ∈ Optimization.IsSmoothStronglyConvexMin μ₁ ↑L₁ x₁Star`
and `f₂ ∈ Optimization.IsSmoothStronglyConvexMin μ₂ ⊤ x₂Star` if and only if
`μ₂ * ‖xStar - x₂Star‖ ^ 2 + ((L₁ + μ₁) / 2) * ⟪xStar - x₁Star, xStar - x₂Star⟫_ℝ ≤
((L₁ - μ₁) / 2) * ‖xStar - x₁Star‖ * ‖xStar - x₂Star‖`. -/
theorem prop_3_2_one_smooth
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {μ₁ L₁ μ₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (hμL₁ : μ₁ < L₁) (hμ₂ : 0 ≤ μ₂)
    (x₁Star x₂Star xStar : H) :
    (∃ f₁ f₂ : H → EReal,
      IsSmoothStronglyConvexMin μ₁ (L₁ : WithTop ℝ) x₁Star f₁ ∧
      IsSmoothStronglyConvexMin μ₂ ⊤ x₂Star f₂ ∧
      IsMinOn (fun x ↦ f₁ x + f₂ x) Set.univ xStar) ↔
      μ₂ * ‖xStar - x₂Star‖ ^ 2 + ((L₁ + μ₁) / 2) * ⟪xStar - x₁Star, xStar - x₂Star⟫_ℝ ≤
        ((L₁ - μ₁) / 2) * ‖xStar - x₁Star‖ * ‖xStar - x₂Star‖ := by
  have hL₁_nn : 0 ≤ L₁ := hμ₁.trans hμL₁.le
  have hr : 0 ≤ ((L₁ - μ₁) / 2) * ‖xStar - x₁Star‖ :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hμL₁.le) (by norm_num)) (norm_nonneg _)
  have hbh := exists_mem_ball_halfspace_iff
    (c := ((L₁ + μ₁) / 2) • (xStar - x₁Star)) (v := xStar - x₂Star)
    (b := μ₂ * ‖xStar - x₂Star‖ ^ 2) hr
  rw [real_inner_smul_left] at hbh
  rw [← hbh]
  constructor
  · rintro ⟨f₁, f₂, hf₁, hf₂, hmin⟩
    obtain ⟨g, hg₁, hg₂⟩ := (isMinOn_add_iff_exists_mem_subdifferential
      hf₁.toIsSmoothStronglyConvex hL₁_nn hf₂.toIsSmoothStronglyConvex).mp hmin
    refine ⟨g, ?_, ?_⟩
    · exact (exists_isSmoothStronglyConvexMin_mem_subdifferential_iff_ball
        hμ₁ hμL₁ xStar x₁Star g).mp ⟨f₁, hf₁, hg₁⟩
    · have h2 := (exists_isSmoothStronglyConvexMin_mem_subdifferential_iff
        hμ₂ (WithTop.coe_lt_top μ₂) xStar x₂Star (-g)).mp ⟨f₂, hf₂, hg₂⟩
      rwa [interpolableMinCond_top_iff] at h2
  · rintro ⟨g, hg₁, hg₂⟩
    obtain ⟨f₁, hf₁, hsub₁⟩ := (exists_isSmoothStronglyConvexMin_mem_subdifferential_iff_ball
      hμ₁ hμL₁ xStar x₁Star g).mpr hg₁
    have hg₂' : interpolableMinCond μ₂ ⊤ xStar x₂Star (-g) :=
      interpolableMinCond_top_iff.mpr hg₂
    obtain ⟨f₂, hf₂, hsub₂⟩ := (exists_isSmoothStronglyConvexMin_mem_subdifferential_iff
      hμ₂ (WithTop.coe_lt_top μ₂) xStar x₂Star (-g)).mpr hg₂'
    exact ⟨f₁, f₂, hf₁, hf₂,
      isMinOn_add_of_mem_subdifferential_neg hf₁.ne_bot hf₂.ne_bot hsub₁ hsub₂⟩

/-- **Boundedness of the potential minimizer set when one summand is nonsmooth**: if
`0 < μ₁ + μ₂`, the set of potential minimizers in `prop_3_2_one_smooth` is bounded
(`Bornology.IsBounded`). -/
theorem prop_3_2_bounded
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {μ₁ L₁ μ₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (hμL₁ : μ₁ < L₁) (hμ₂ : 0 ≤ μ₂)
    (hμ_pos : 0 < μ₁ + μ₂) (x₁Star x₂Star : H) :
    Bornology.IsBounded {xStar : H | ∃ f₁ f₂ : H → EReal,
      IsSmoothStronglyConvexMin μ₁ (L₁ : WithTop ℝ) x₁Star f₁ ∧
      IsSmoothStronglyConvexMin μ₂ ⊤ x₂Star f₂ ∧
      IsMinOn (fun x ↦ f₁ x + f₂ x) Set.univ xStar} := by
  have hL₁_pos : 0 < L₁ := hμ₁.trans_lt hμL₁
  let M : ℝ := μ₁ + μ₂
  let C₁ : ℝ := 2 * μ₂ * ‖x₂Star‖ + L₁ * (‖x₁Star‖ + ‖x₂Star‖)
  let C₀ : ℝ := L₁ * (‖x₁Star‖ * ‖x₂Star‖)
  let R : ℝ := max (C₁ / M + 1) (C₀ / M)
  rw [isBounded_iff_forall_norm_le]
  refine ⟨R, fun xStar hx ↦ ?_⟩
  rw [mem_ofPred_eq, prop_3_2_one_smooth hμ₁ hμL₁ hμ₂] at hx
  have hsq₂ : (‖xStar‖ - ‖x₂Star‖) ^ 2 ≤ ‖xStar - x₂Star‖ ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _)]; exact abs_norm_sub_norm_le xStar x₂Star)
  have hinner : ‖xStar‖ ^ 2 - ‖xStar‖ * (‖x₁Star‖ + ‖x₂Star‖) - ‖x₁Star‖ * ‖x₂Star‖ ≤
      ⟪xStar - x₁Star, xStar - x₂Star⟫_ℝ := by
    have hexp : ⟪xStar - x₁Star, xStar - x₂Star⟫_ℝ =
        ‖xStar‖ ^ 2 - ⟪xStar, x₂Star⟫_ℝ - ⟪x₁Star, xStar⟫_ℝ + ⟪x₁Star, x₂Star⟫_ℝ := by
      simp_rw [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq]
      ring
    have h1 : ⟪xStar, x₂Star⟫_ℝ ≤ ‖xStar‖ * ‖x₂Star‖ := real_inner_le_norm xStar x₂Star
    have h2 : ⟪x₁Star, xStar⟫_ℝ ≤ ‖x₁Star‖ * ‖xStar‖ := real_inner_le_norm x₁Star xStar
    have h3 : -⟪x₁Star, x₂Star⟫_ℝ ≤ ‖x₁Star‖ * ‖x₂Star‖ := by
      rw [← inner_neg_left]
      simpa [norm_neg] using real_inner_le_norm (-x₁Star) x₂Star
    linarith
  have hprod : ‖xStar - x₁Star‖ * ‖xStar - x₂Star‖ ≤
      ‖xStar‖ ^ 2 + ‖xStar‖ * (‖x₁Star‖ + ‖x₂Star‖) + ‖x₁Star‖ * ‖x₂Star‖ := by
    calc ‖xStar - x₁Star‖ * ‖xStar - x₂Star‖
        ≤ (‖xStar‖ + ‖x₁Star‖) * (‖xStar‖ + ‖x₂Star‖) :=
          mul_le_mul (norm_sub_le _ _) (norm_sub_le _ _) (norm_nonneg _) (by positivity)
      _ = ‖xStar‖ ^ 2 + ‖xStar‖ * (‖x₁Star‖ + ‖x₂Star‖) + ‖x₁Star‖ * ‖x₂Star‖ := by ring
  have hterm₁ : μ₂ * (‖xStar‖ - ‖x₂Star‖) ^ 2 ≤ μ₂ * ‖xStar - x₂Star‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hsq₂ hμ₂
  have hterm₂ : ((L₁ + μ₁) / 2) *
      (‖xStar‖ ^ 2 - ‖xStar‖ * (‖x₁Star‖ + ‖x₂Star‖) - ‖x₁Star‖ * ‖x₂Star‖) ≤
      ((L₁ + μ₁) / 2) * ⟪xStar - x₁Star, xStar - x₂Star⟫_ℝ :=
    mul_le_mul_of_nonneg_left hinner (by linarith)
  have hterm₃ : ((L₁ - μ₁) / 2) * ‖xStar - x₁Star‖ * ‖xStar - x₂Star‖ ≤
      ((L₁ - μ₁) / 2) *
        (‖xStar‖ ^ 2 + ‖xStar‖ * (‖x₁Star‖ + ‖x₂Star‖) + ‖x₁Star‖ * ‖x₂Star‖) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hprod (by linarith)
  have hquad : M * ‖xStar‖ ^ 2 ≤ C₁ * ‖xStar‖ + C₀ := by
    have hμ₂_sq : 0 ≤ μ₂ * ‖x₂Star‖ ^ 2 := by positivity
    dsimp only [M, C₁, C₀]
    linarith
  by_contra! hlt
  have h1 : C₁ / M + 1 < ‖xStar‖ := lt_of_le_of_lt (le_max_left _ _) hlt
  have h2 : C₀ / M < ‖xStar‖ := lt_of_le_of_lt (le_max_right _ _) hlt
  have hM_pos : 0 < M := hμ_pos
  have hM_ne : M ≠ 0 := hμ_pos.ne'
  have hM_le : M ≤ M * ‖xStar‖ - C₁ := by
    have hmul : C₁ + M < M * ‖xStar‖ := by
      calc C₁ + M = M * (C₁ / M + 1) := by field_simp [hM_ne]
        _ < M * ‖xStar‖ := mul_lt_mul_of_pos_left h1 hM_pos
    linarith
  have hC₀_lt : C₀ < (M * ‖xStar‖ - C₁) * ‖xStar‖ := by
    have hC₀M : C₀ < M * ‖xStar‖ := by
      have h' : C₀ < ‖xStar‖ * M := (div_lt_iff₀ hM_pos).mp h2
      linarith
    have hmul : M * ‖xStar‖ ≤ (M * ‖xStar‖ - C₁) * ‖xStar‖ :=
      mul_le_mul_of_nonneg_right hM_le (norm_nonneg _)
    linarith
  linarith

/-- **Closedness of the potential minimizer set when one summand is nonsmooth**. -/
theorem prop_3_2_closed
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {μ₁ L₁ μ₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (hμL₁ : μ₁ < L₁) (hμ₂ : 0 ≤ μ₂) (x₁Star x₂Star : H) :
    IsClosed {xStar : H | ∃ f₁ f₂ : H → EReal,
      IsSmoothStronglyConvexMin μ₁ (L₁ : WithTop ℝ) x₁Star f₁ ∧
      IsSmoothStronglyConvexMin μ₂ ⊤ x₂Star f₂ ∧
      IsMinOn (fun x ↦ f₁ x + f₂ x) Set.univ xStar} := by
  have heq : {xStar : H | ∃ f₁ f₂ : H → EReal,
        IsSmoothStronglyConvexMin μ₁ (L₁ : WithTop ℝ) x₁Star f₁ ∧
        IsSmoothStronglyConvexMin μ₂ ⊤ x₂Star f₂ ∧
        IsMinOn (fun x ↦ f₁ x + f₂ x) Set.univ xStar} =
      {xStar : H |
        μ₂ * ‖xStar - x₂Star‖ ^ 2 + ((L₁ + μ₁) / 2) * ⟪xStar - x₁Star, xStar - x₂Star⟫_ℝ ≤
          ((L₁ - μ₁) / 2) * ‖xStar - x₁Star‖ * ‖xStar - x₂Star‖} := by
    ext xStar
    exact prop_3_2_one_smooth hμ₁ hμL₁ hμ₂ x₁Star x₂Star xStar
  rw [heq]
  have hlhs : Continuous (fun x : H ↦
      μ₂ * ‖x - x₂Star‖ ^ 2 + ((L₁ + μ₁) / 2) * ⟪x - x₁Star, x - x₂Star⟫_ℝ) := by fun_prop
  have hrhs : Continuous (fun x : H ↦
      ((L₁ - μ₁) / 2) * ‖x - x₁Star‖ * ‖x - x₂Star‖) := by fun_prop
  exact isClosed_le hlhs hrhs

/-- **Limiting correspondence as `L₂ → ∞`**: expanding Proposition 3.1 (`\eqref{M.inq}`) by
squaring and dividing by `4 * L₂` converges along `atTop` (`L₂ → ∞`) to the LHS and RHS of
Proposition 3.2 (`\eqref{M.inq2}`), so any point feasible in `prop_3_1_two_smooth` for
arbitrarily large `L₂` satisfies `prop_3_2_one_smooth`. -/
theorem prop_3_1_tendsto_prop_3_2
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {μ₁ L₁ μ₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (hμL₁ : μ₁ < L₁) (hμ₂ : 0 ≤ μ₂)
    (x₁Star x₂Star xStar : H) :
    Tendsto (fun L₂ : ℝ ↦
        (‖(L₁ + μ₁) • (xStar - x₁Star) + (L₂ + μ₂) • (xStar - x₂Star)‖ ^ 2 -
          ((L₁ - μ₁) * ‖xStar - x₁Star‖) ^ 2 - ((L₂ - μ₂) * ‖xStar - x₂Star‖) ^ 2) /
          (4 * L₂)) atTop
      (𝓝 (μ₂ * ‖xStar - x₂Star‖ ^ 2 +
        ((L₁ + μ₁) / 2) * ⟪xStar - x₁Star, xStar - x₂Star⟫_ℝ)) ∧
    Tendsto (fun L₂ : ℝ ↦
        (2 * ((L₁ - μ₁) * ‖xStar - x₁Star‖) * ((L₂ - μ₂) * ‖xStar - x₂Star‖)) / (4 * L₂))
      atTop (𝓝 (((L₁ - μ₁) / 2) * ‖xStar - x₁Star‖ * ‖xStar - x₂Star‖)) ∧
    ((∃ᶠ L₂ : ℝ in atTop,
        ∃ f₁ f₂ : H → EReal,
          IsSmoothStronglyConvexMin μ₁ (L₁ : WithTop ℝ) x₁Star f₁ ∧
          IsSmoothStronglyConvexMin μ₂ (L₂ : WithTop ℝ) x₂Star f₂ ∧
          IsMinOn (fun x ↦ f₁ x + f₂ x) Set.univ xStar) →
      ∃ f₁ f₂ : H → EReal,
        IsSmoothStronglyConvexMin μ₁ (L₁ : WithTop ℝ) x₁Star f₁ ∧
        IsSmoothStronglyConvexMin μ₂ ⊤ x₂Star f₂ ∧
        IsMinOn (fun x ↦ f₁ x + f₂ x) Set.univ xStar) := by
  let v₁ : H := xStar - x₁Star
  let v₂ : H := xStar - x₂Star
  have hLHS_eq : ∀ᶠ L₂ : ℝ in atTop,
      (‖(L₁ + μ₁) • v₁ + (L₂ + μ₂) • v₂‖ ^ 2 -
        ((L₁ - μ₁) * ‖v₁‖) ^ 2 - ((L₂ - μ₂) * ‖v₂‖) ^ 2) / (4 * L₂) =
      (μ₁ * L₁ * ‖v₁‖ ^ 2 +
          ((L₁ + μ₁) * μ₂ / 2) * ⟪v₁, v₂⟫_ℝ) * L₂⁻¹ +
        (μ₂ * ‖v₂‖ ^ 2 + ((L₁ + μ₁) / 2) * ⟪v₁, v₂⟫_ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L₂ hL₂
    rw [norm_sq_lin_comb]
    field_simp [hL₂.ne']
    ring
  have hRHS_eq : ∀ᶠ L₂ : ℝ in atTop,
      (2 * ((L₁ - μ₁) * ‖v₁‖) * ((L₂ - μ₂) * ‖v₂‖)) / (4 * L₂) =
      (((L₁ - μ₁) / 2) * ‖v₁‖ * ‖v₂‖) -
        ((μ₂ * (L₁ - μ₁) / 2) * ‖v₁‖ * ‖v₂‖) * L₂⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L₂ hL₂
    field_simp [hL₂.ne']
    ring
  have hLimL : Tendsto (fun L₂ : ℝ ↦
      (‖(L₁ + μ₁) • v₁ + (L₂ + μ₂) • v₂‖ ^ 2 -
        ((L₁ - μ₁) * ‖v₁‖) ^ 2 - ((L₂ - μ₂) * ‖v₂‖) ^ 2) / (4 * L₂)) atTop
      (𝓝 (μ₂ * ‖v₂‖ ^ 2 + ((L₁ + μ₁) / 2) * ⟪v₁, v₂⟫_ℝ)) := by
    refine Tendsto.congr' (hLHS_eq.mono fun _ h ↦ h.symm) ?_
    convert (Tendsto.mul
      (tendsto_const_nhds (x := μ₁ * L₁ * ‖v₁‖ ^ 2 + ((L₁ + μ₁) * μ₂ / 2) * ⟪v₁, v₂⟫_ℝ))
      tendsto_inv_atTop_zero).add
      (tendsto_const_nhds (x := μ₂ * ‖v₂‖ ^ 2 + ((L₁ + μ₁) / 2) * ⟪v₁, v₂⟫_ℝ)) using 2
    ring
  have hLimR : Tendsto (fun L₂ : ℝ ↦
      (2 * ((L₁ - μ₁) * ‖v₁‖) * ((L₂ - μ₂) * ‖v₂‖)) / (4 * L₂)) atTop
      (𝓝 (((L₁ - μ₁) / 2) * ‖v₁‖ * ‖v₂‖)) := by
    refine Tendsto.congr' (hRHS_eq.mono fun _ h ↦ h.symm) ?_
    convert (tendsto_const_nhds (x := ((L₁ - μ₁) / 2) * ‖v₁‖ * ‖v₂‖)).sub
      (Tendsto.mul (tendsto_const_nhds (x := (μ₂ * (L₁ - μ₁) / 2) * ‖v₁‖ * ‖v₂‖))
        tendsto_inv_atTop_zero) using 2
    ring
  refine ⟨hLimL, hLimR, fun hfreq ↦ ?_⟩
  rw [prop_3_2_one_smooth hμ₁ hμL₁ hμ₂]
  have hle_freq : ∃ᶠ L₂ : ℝ in atTop,
      (‖(L₁ + μ₁) • v₁ + (L₂ + μ₂) • v₂‖ ^ 2 -
        ((L₁ - μ₁) * ‖v₁‖) ^ 2 - ((L₂ - μ₂) * ‖v₂‖) ^ 2) / (4 * L₂) ≤
      (2 * ((L₁ - μ₁) * ‖v₁‖) * ((L₂ - μ₂) * ‖v₂‖)) / (4 * L₂) := by
    have hev_gt : ∀ᶠ L₂ : ℝ in atTop, max μ₂ 0 < L₂ := eventually_gt_atTop (max μ₂ 0)
    refine (hfreq.and_eventually hev_gt).mono fun L₂ ⟨hex, hL₂⟩ ↦ ?_
    have hμL₂ : μ₂ < L₂ := lt_of_le_of_lt (le_max_left _ _) hL₂
    have hL₂_pos : 0 < L₂ := lt_of_le_of_lt (le_max_right _ _) hL₂
    have hineq := (prop_3_1_two_smooth hμ₁ hμL₁ hμ₂ hμL₂ x₁Star x₂Star xStar).mp hex
    have hsq := sq_le_sq₀ (norm_nonneg _)
      (add_nonneg (mul_nonneg (sub_nonneg.2 hμL₁.le) (norm_nonneg _))
        (mul_nonneg (sub_nonneg.2 hμL₂.le) (norm_nonneg _))) |>.mpr hineq
    rw [add_sq] at hsq
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  by_contra! hlt
  have hev_lt : ∀ᶠ L₂ : ℝ in atTop,
      (2 * ((L₁ - μ₁) * ‖v₁‖) * ((L₂ - μ₂) * ‖v₂‖)) / (4 * L₂) <
      (‖(L₁ + μ₁) • v₁ + (L₂ + μ₂) • v₂‖ ^ 2 -
        ((L₁ - μ₁) * ‖v₁‖) ^ 2 - ((L₂ - μ₂) * ‖v₂‖) ^ 2) / (4 * L₂) :=
    hLimR.eventually_lt hLimL hlt
  obtain ⟨L₂, hle, hlt'⟩ := (hle_freq.and_eventually hev_lt).exists
  linarith

end OneSmooth

end Papers.arxiv_2403_05467

end
