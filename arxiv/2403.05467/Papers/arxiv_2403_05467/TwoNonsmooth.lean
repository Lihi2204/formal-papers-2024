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

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2403_05467.Prelim

/-!
# Section 3: Sum of Two Nonsmooth Strongly Convex Functions and Focal Distance Bound

Formalization under standard Lean axioms of Proposition 3.3 and Theorem 3.4 of Zamani, Glineur,
and Hendrickx, "On the Set of Possible Minimizers of a Sum of Convex Functions"
(`arXiv:2403.05467`), covering two nonsmooth strongly convex summands (`L₁ = L₂ = ⊤`) under
subgradient norm bound `B`, nonemptiness iff `\eqref{boundB}`, boundedness, closedness, the
tight focal-point distance bound, and 1D counterexamples to two errata in the source text.

## Main declarations

- `Papers.arxiv_2403_05467.erratum_focal_point_typo_counterexample`: 1D counterexample to the
  misprinted focal point `(μ₁ / (μ₁ + μ₂)) • x₁Star + (μ₁ / (μ₁ + μ₂)) • x₂Star`.
- `Papers.arxiv_2403_05467.erratum_prop3_and_thm1_missing_neg_subgrad_counterexample`: 1D
  counterexample showing that omitting `-g ∈ ∂f₂(xStar)` falsifies both `Proposition \ref{Prop.3}`
  and `Theorem \ref{T.1}`.
- `Papers.arxiv_2403_05467.prop3Matrix`, `Papers.arxiv_2403_05467.prop3Matrix_apply`,
  `Papers.arxiv_2403_05467.mul_sq_det_prop3Matrix`: Gram-matrix formulation and cleared
  determinant identity.
- `Papers.arxiv_2403_05467.prop_3_3_nonempty_iff`: necessary and sufficient condition
  `(μ₁ * μ₂ / (μ₁ + μ₂)) * ‖x₁Star - x₂Star‖ ≤ B` for nonemptiness (attained at `x_f`).
- `Papers.arxiv_2403_05467.prop_3_3_two_nonsmooth_repaired`: repaired characterization for
  `L₁ = L₂ = ⊤` under `g ∈ ∂f₁(xStar)`, `-g ∈ ∂f₂(xStar)`, and `‖g‖ ≤ B`.
- `Papers.arxiv_2403_05467.prop_3_3_bounded`, `Papers.arxiv_2403_05467.prop_3_3_closed`:
  boundedness and closedness of the potential minimizer set.
- `Papers.arxiv_2403_05467.thm_3_4_focal_distance_bound_repaired`: repaired tight squared
  distance bound to the focal point `x_f`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2403.05467`), Section 3
(`\eqref{boundB}`, `Proposition \ref{Prop.3}`, and `Theorem \ref{T.1}`, lines 416–581).

## Formalization Notes

1. In Section 3 (line 436), the focal point is printed as
   `x_f = \tfrac{\mu_1}{\mu_1+\mu_2} x_1^\star + \tfrac{\mu_1}{\mu_1+\mu_2} x_2^\star` instead of
   `\tfrac{\mu_1}{\mu_1+\mu_2} x_1^\star + \tfrac{\mu_2}{\mu_1+\mu_2} x_2^\star`
   (`erratum_focal_point_typo_counterexample`).
2. In Section 3 (`Proposition \ref{Prop.3}` and `Theorem \ref{T.1}`, lines 448–540), requiring only
   `g ∈ ∂f₁(x^\star)` with `‖g‖ ≤ B` without `-g ∈ ∂f₂(x^\star)` fails for nonsmooth `f₁`
   (`erratum_prop3_and_thm1_missing_neg_subgrad_counterexample`, repaired in
   `prop_3_3_two_nonsmooth_repaired` and `thm_3_4_focal_distance_bound_repaired`).
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators NNReal InnerProductSpace RealInnerProductSpace Matrix
open PaperLib.Optimization

namespace Papers.arxiv_2403_05467

section Helpers

private lemma stronglyConvexMin_inner_sq_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {μ : ℝ} {L : WithTop ℝ} {xStar x g : H} {f : H → EReal}
    (hf : IsSmoothStronglyConvexMin μ L xStar f)
    (hg : g ∈ TauCeti.subdifferential (innerₗ H) f x) :
    μ * ‖x - xStar‖ ^ 2 ≤ ⟪g, x - xStar⟫_ℝ := by
  have hx_nt : f x ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hg
  have h1 := hf.stronglyConvex.toReal_add_inner_add_sq_le hg hf.ne_top_at
  have h2 := hf.stronglyConvex.toReal_add_inner_add_sq_le hf.zero_mem_subdifferential hx_nt
  rw [show xStar - x = -(x - xStar) by abel, inner_neg_left, norm_neg,
    real_inner_comm] at h1
  rw [inner_zero_right] at h2
  linarith

private lemma norm_mul_le_of_inner_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {μ B : ℝ} {u v : H} (hu : 0 < ‖u‖)
    (hv : ‖v‖ ≤ B) (hin : μ * ‖u‖ ^ 2 ≤ ⟪v, u⟫_ℝ) : μ * ‖u‖ ≤ B := by
  have hcs : μ * ‖u‖ ^ 2 ≤ B * ‖u‖ := by
    calc μ * ‖u‖ ^ 2 ≤ ⟪v, u⟫_ℝ := hin
      _ ≤ ‖v‖ * ‖u‖ := real_inner_le_norm v u
      _ ≤ B * ‖u‖ := mul_le_mul_of_nonneg_right hv hu.le
  exact le_of_mul_le_mul_right (by nlinarith) hu

private def spanProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u₁ u₂ : H) (p q : ℝ) : H :=
  ((p * ‖u₂‖ ^ 2 - q * ⟪u₁, u₂⟫_ℝ) / (‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 - ⟪u₁, u₂⟫_ℝ ^ 2)) • u₁ +
    ((q * ‖u₁‖ ^ 2 - p * ⟪u₁, u₂⟫_ℝ) / (‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 - ⟪u₁, u₂⟫_ℝ ^ 2)) • u₂

private lemma inner_spanProj_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u₁ u₂ : H} (hD : ‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 - ⟪u₁, u₂⟫_ℝ ^ 2 ≠ 0) (p q : ℝ) :
    ⟪spanProj u₁ u₂ p q, u₁⟫_ℝ = p := by
  dsimp only [spanProj]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_comm u₂ u₁,
    div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
    div_eq_iff (by rw [real_inner_comm]; exact hD)]
  ring

private lemma inner_spanProj_right {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u₁ u₂ : H} (hD : ‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 - ⟪u₁, u₂⟫_ℝ ^ 2 ≠ 0) (p q : ℝ) :
    ⟪spanProj u₁ u₂ p q, u₂⟫_ℝ = q := by
  dsimp only [spanProj]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD]
  ring

private lemma norm_sq_spanProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u₁ u₂ : H} (hD : ‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 - ⟪u₁, u₂⟫_ℝ ^ 2 ≠ 0) (p q : ℝ) :
    ‖spanProj u₁ u₂ p q‖ ^ 2 =
      (p ^ 2 * ‖u₂‖ ^ 2 - 2 * p * q * ⟪u₁, u₂⟫_ℝ + q ^ 2 * ‖u₁‖ ^ 2) /
        (‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 - ⟪u₁, u₂⟫_ℝ ^ 2) := by
  have hdef : spanProj u₁ u₂ p q =
      ((p * ‖u₂‖ ^ 2 - q * ⟪u₁, u₂⟫_ℝ) / (‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 - ⟪u₁, u₂⟫_ℝ ^ 2)) • u₁ +
        ((q * ‖u₁‖ ^ 2 - p * ⟪u₁, u₂⟫_ℝ) / (‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 - ⟪u₁, u₂⟫_ℝ ^ 2)) • u₂ := rfl
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => rhs; rw [hdef]
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_spanProj_left hD p q, inner_spanProj_right hD p q]
  field_simp [hD]
  ring

private lemma norm_sq_spanProj_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u₁ u₂ : H} (hD : ‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 - ⟪u₁, u₂⟫_ℝ ^ 2 ≠ 0) (g : H) :
    ‖spanProj u₁ u₂ ⟪g, u₁⟫_ℝ ⟪g, u₂⟫_ℝ‖ ^ 2 ≤ ‖g‖ ^ 2 := by
  set v : H := spanProj u₁ u₂ ⟪g, u₁⟫_ℝ ⟪g, u₂⟫_ℝ
  have hu1 : ⟪u₁, g - v⟫_ℝ = 0 := by
    dsimp only [v]
    rw [inner_sub_right, real_inner_comm g u₁, real_inner_comm _ u₁,
      inner_spanProj_left hD, sub_self]
  have hu2 : ⟪u₂, g - v⟫_ℝ = 0 := by
    dsimp only [v]
    rw [inner_sub_right, real_inner_comm g u₂, real_inner_comm _ u₂,
      inner_spanProj_right hD, sub_self]
  have horth : ⟪v, g - v⟫_ℝ = 0 := by
    change ⟪spanProj u₁ u₂ ⟪g, u₁⟫_ℝ ⟪g, u₂⟫_ℝ, g - v⟫_ℝ = 0
    dsimp only [spanProj]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hu1, hu2,
      mul_zero, mul_zero, add_zero]
  have hpyth : ‖g‖ ^ 2 = ‖v‖ ^ 2 + ‖g - v‖ ^ 2 := by
    calc ‖g‖ ^ 2 = ‖v + (g - v)‖ ^ 2 := by rw [add_sub_cancel]
      _ = ‖v‖ ^ 2 + 2 * ⟪v, g - v⟫_ℝ + ‖g - v‖ ^ 2 := norm_add_sq_real v (g - v)
      _ = ‖v‖ ^ 2 + ‖g - v‖ ^ 2 := by rw [horth]; ring
  linarith [sq_nonneg ‖g - v‖]

private lemma nonparallel_bound_of_quad {μ d D B p : ℝ} (hμ : 0 ≤ μ) (hd : 0 < d)
    (hD : 0 < D) (hB : 0 ≤ B) (hp : μ * d ^ 2 ≤ p)
    (hquad : p ^ 2 * D ≤ d ^ 2 * (B ^ 2 * D)) : μ * d ≤ B := by
  have hp_sq : (μ * d ^ 2) ^ 2 ≤ p ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg (by positivity),
      abs_of_nonneg (le_trans (by positivity) hp)]; exact hp)
  have hmul : (μ * d) ^ 2 * (d ^ 2 * D) ≤ B ^ 2 * (d ^ 2 * D) := by
    calc (μ * d) ^ 2 * (d ^ 2 * D) = (μ * d ^ 2) ^ 2 * D := by ring
      _ ≤ p ^ 2 * D := mul_le_mul_of_nonneg_right hp_sq hD.le
      _ ≤ d ^ 2 * (B ^ 2 * D) := hquad
      _ = B ^ 2 * (d ^ 2 * D) := by ring
  have hsq : (μ * d) ^ 2 ≤ B ^ 2 := le_of_mul_le_mul_right hmul (by positivity)
  exact (sq_le_sq₀ (mul_nonneg hμ hd.le) hB).mp hsq

end Helpers

/-! ### Section 3: Counterexamples and Nonsmooth Characterization -/

section TwoNonsmooth

/-- Counterexample on `EuclideanSpace ℝ (Fin 1)` to the misprinted focal point formula
`(μ₁ / (μ₁ + μ₂)) • x₁Star + (μ₁ / (μ₁ + μ₂)) • x₂Star`: for `μ₁ = 1`, `μ₂ = 2`,
`x₁Star = 0`, `x₂Star = !₂[1]`, and `B = 2 / 3`, the misprinted point violates
`μ₂ * ‖x - x₂Star‖ ≤ B`, whereas the true focal point
`(μ₁ / (μ₁ + μ₂)) • x₁Star + (μ₂ / (μ₁ + μ₂)) • x₂Star` minimizes
`quadMinFun μ₁ x₁Star + quadMinFun μ₂ x₂Star` with subgradient norm bounded by `B`. -/
theorem erratum_focal_point_typo_counterexample :
    let μ₁ : ℝ := 1
    let μ₂ : ℝ := 2
    let x₁Star : EuclideanSpace ℝ (Fin 1) := 0
    let x₂Star : EuclideanSpace ℝ (Fin 1) := !₂[1]
    let B : ℝ := 2 / 3
    let x_typo : EuclideanSpace ℝ (Fin 1) :=
      (μ₁ / (μ₁ + μ₂)) • x₁Star + (μ₁ / (μ₁ + μ₂)) • x₂Star
    let x_f : EuclideanSpace ℝ (Fin 1) :=
      (μ₁ / (μ₁ + μ₂)) • x₁Star + (μ₂ / (μ₁ + μ₂)) • x₂Star
    let f₁ : EuclideanSpace ℝ (Fin 1) → EReal := quadMinFun μ₁ x₁Star
    let f₂ : EuclideanSpace ℝ (Fin 1) → EReal := quadMinFun μ₂ x₂Star
    (μ₁ * μ₂ / (μ₁ + μ₂)) * ‖x₁Star - x₂Star‖ ≤ B ∧
      ¬ (μ₂ * ‖x_typo - x₂Star‖ ≤ B) ∧
      IsMinOn (fun x ↦ f₁ x + f₂ x) Set.univ x_f ∧
      ∃ g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 1))) f₁ x_f,
        -g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 1))) f₂ x_f ∧ ‖g‖ ≤ B := by
  intro μ₁ μ₂ x₁Star x₂Star B x_typo x_f f₁ f₂
  have hx₁₂ : ‖x₁Star - x₂Star‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq]
    simp [x₁Star, x₂Star]
  have hx_typo : ‖x_typo - x₂Star‖ = 2 / 3 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq]
    simp [x_typo, x₁Star, x₂Star, μ₁, μ₂]
    norm_num
  have hg₁ : μ₁ • (x_f - x₁Star) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 1))) f₁ x_f :=
    mem_subdifferential_quadMinFun (by norm_num) x₁Star x_f
  have hg₂ : -(μ₁ • (x_f - x₁Star)) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 1))) f₂ x_f := by
    have heq : -(μ₁ • (x_f - x₁Star)) = μ₂ • (x_f - x₂Star) := by
      ext i
      fin_cases i
      simp [x_f, x₁Star, x₂Star, μ₁, μ₂]
      norm_num
    rw [heq]
    exact mem_subdifferential_quadMinFun (by norm_num) x₂Star x_f
  have hf₁_min : IsSmoothStronglyConvexMin μ₁ (μ₁ : WithTop ℝ) x₁Star f₁ :=
    isSmoothStronglyConvexMin_quadMinFun μ₁ (by norm_num) x₁Star
  have hf₂_min : IsSmoothStronglyConvexMin μ₂ (μ₂ : WithTop ℝ) x₂Star f₂ :=
    isSmoothStronglyConvexMin_quadMinFun μ₂ (by norm_num) x₂Star
  refine ⟨?_, ?_, isMinOn_add_of_mem_subdifferential_neg hf₁_min.ne_bot hf₂_min.ne_bot hg₁ hg₂,
    μ₁ • (x_f - x₁Star), hg₁, hg₂, ?_⟩
  · rw [hx₁₂]
    norm_num [μ₁, μ₂, B]
  · rw [hx_typo]
    norm_num [μ₂, B]
  · rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq]
    simp [x_f, x₁Star, x₂Star, μ₁, μ₂, B]
    norm_num

/-- Counterexample on `EuclideanSpace ℝ (Fin 1)` showing that omitting `-g ∈ ∂f₂(xStar)` in the
nonsmooth characterization falsifies both `μ₂ * ‖xStar - x₂Star‖ ≤ B` and the focal distance
bound: for `μ₁ = 1`, `μ₂ = 1`, `x₁Star = 0`, `x₂Star = !₂[2]`, `B = 1`, `xStar = 0`, the pair
`f₁(x) = ((1 / 2) * ‖x‖ ^ 2 + 2 * max 0 (x 0) : EReal)` and `f₂ = quadMinFun 1 !₂[2]` attains
the global minimum of `f₁ + f₂` at `xStar = 0` and satisfies `0 ∈ ∂f₁(0)` with `‖0‖ ≤ 1`, yet
both `μ₂ * ‖xStar - x₂Star‖ ≤ B` and the focal distance bound fail. -/
theorem erratum_prop3_and_thm1_missing_neg_subgrad_counterexample :
    let μ₁ : ℝ := 1
    let μ₂ : ℝ := 1
    let x₁Star : EuclideanSpace ℝ (Fin 1) := 0
    let x₂Star : EuclideanSpace ℝ (Fin 1) := !₂[2]
    let B : ℝ := 1
    let xStar : EuclideanSpace ℝ (Fin 1) := 0
    let f₁ : EuclideanSpace ℝ (Fin 1) → EReal :=
      fun x ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 + 2 * max 0 (x 0) : ℝ) : EReal)
    let f₂ : EuclideanSpace ℝ (Fin 1) → EReal := quadMinFun 1 x₂Star
    let x_f : EuclideanSpace ℝ (Fin 1) :=
      (μ₁ / (μ₁ + μ₂)) • x₁Star + (μ₂ / (μ₁ + μ₂)) • x₂Star
    x₁Star ≠ x₂Star ∧
      (μ₁ * μ₂ / (μ₁ + μ₂)) * ‖x₁Star - x₂Star‖ ≤ B ∧
      IsSmoothStronglyConvexMin μ₁ ⊤ x₁Star f₁ ∧
      IsSmoothStronglyConvexMin μ₂ ⊤ x₂Star f₂ ∧
      IsMinOn (fun x ↦ f₁ x + f₂ x) Set.univ xStar ∧
      (∃ g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 1))) f₁ xStar,
        ‖g‖ ≤ B) ∧
      ¬ (μ₂ * ‖xStar - x₂Star‖ ≤ B) ∧
      ¬ (‖xStar - x_f‖ ^ 2 ≤
        min ((B / (μ₁ + μ₂)) * ‖x₁Star - x₂Star‖ -
            (μ₁ * μ₂ / (μ₁ + μ₂) ^ 2) * ‖x₁Star - x₂Star‖ ^ 2)
          (B ^ 2 / (μ₁ + μ₂) ^ 2)) := by
  intro μ₁ μ₂ x₁Star x₂Star B xStar f₁ f₂ x_f
  have hx_ne : x₁Star ≠ x₂Star := by
    intro h
    have h0 : x₁Star 0 = x₂Star 0 := congr_fun (congrArg WithLp.ofLp h) 0
    simp [x₁Star, x₂Star] at h0
  have hx₁₂ : ‖x₁Star - x₂Star‖ = 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq]
    simp [x₁Star, x₂Star]
  have hxf_norm : ‖xStar - x_f‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [xStar, x_f, x₁Star, x₂Star, μ₁, μ₂]
    norm_num
  have hf₁_min : IsSmoothStronglyConvexMin μ₁ ⊤ x₁Star f₁ := by
    let u₁ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + 2 * max 0 (x 0)
    have hu₁_cont : Continuous u₁ :=
      (continuous_const.mul (continuous_norm.pow 2)).add
        (continuous_const.mul (continuous_const.max (PiLp.continuous_apply 2 _ 0)))
    have hu₁_sc : StrongConvexOn Set.univ 1 u₁ := by
      rw [strongConvexOn_iff_convex, convexOn_iff_forall_pos]
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      dsimp only [u₁]
      have hmax : max 0 (a * x 0 + b * y 0) ≤ a * max 0 (x 0) + b * max 0 (y 0) := by
        rw [max_le_iff]
        refine ⟨by positivity, ?_⟩
        gcongr
        · exact le_max_right 0 (x 0)
        · exact le_max_right 0 (y 0)
      simp only [smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
      linarith
    have hf₁_ssc : IsSmoothStronglyConvex 1 ⊤ f₁ :=
      isSmoothStronglyConvex_top_of_strongConvexOn zero_le_one hu₁_cont hu₁_sc
    refine { toIsSmoothStronglyConvex := hf₁_ssc, isMinOn := ?_ }
    rw [isMinOn_univ_iff]
    intro y
    change (((1 / 2 : ℝ) * ‖x₁Star‖ ^ 2 + 2 * max 0 (x₁Star 0) : ℝ) : EReal) ≤
      (((1 / 2 : ℝ) * ‖y‖ ^ 2 + 2 * max 0 (y 0) : ℝ) : EReal)
    rw [EReal.coe_le_coe_iff]
    simp only [x₁Star, PiLp.zero_apply, norm_zero, zero_pow two_ne_zero, mul_zero, max_self,
      add_zero]
    have h1 : 0 ≤ (1 / 2 : ℝ) * ‖y‖ ^ 2 := by positivity
    have h2 : 0 ≤ 2 * max 0 (y 0) := by positivity
    linarith
  have hf₂_min : IsSmoothStronglyConvexMin μ₂ ⊤ x₂Star f₂ :=
    (isSmoothStronglyConvexMin_quadMinFun 1 zero_le_one x₂Star).mono le_rfl le_top
  have hg₁_prime : (!₂[2] : EuclideanSpace ℝ (Fin 1)) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 1))) f₁ xStar := by
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun y ↦ ?_⟩
    change (((1 / 2 : ℝ) * ‖xStar‖ ^ 2 + 2 * max 0 (xStar 0) : ℝ) : EReal) +
        ((innerₗ (EuclideanSpace ℝ (Fin 1)) (y - xStar) (!₂[2]) : ℝ) : EReal) ≤
      (((1 / 2 : ℝ) * ‖y‖ ^ 2 + 2 * max 0 (y 0) : ℝ) : EReal)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, innerₗ_apply_apply, PiLp.inner_apply]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, xStar,
      PiLp.zero_apply, norm_zero, zero_pow two_ne_zero, mul_zero, max_self, add_zero, sub_zero,
      RCLike.inner_apply, conj_trivial]
    have hy0 : y 0 ≤ max 0 (y 0) := le_max_right 0 (y 0)
    have hsq : 0 ≤ (1 / 2 : ℝ) * ‖y‖ ^ 2 := by positivity
    simp only [Matrix.cons_val_zero]
    linarith
  have hg₂_prime : -(!₂[2] : EuclideanSpace ℝ (Fin 1)) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 1))) f₂ xStar := by
    have heq : -(!₂[2] : EuclideanSpace ℝ (Fin 1)) = (1 : ℝ) • (xStar - x₂Star) := by
      ext i
      fin_cases i
      simp [xStar, x₂Star]
    rw [heq]
    exact mem_subdifferential_quadMinFun zero_le_one x₂Star xStar
  refine ⟨hx_ne, ?_, hf₁_min, hf₂_min,
    isMinOn_add_of_mem_subdifferential_neg hf₁_min.ne_bot hf₂_min.ne_bot hg₁_prime hg₂_prime,
    ⟨0, hf₁_min.zero_mem_subdifferential, by simp [B]⟩, ?_, ?_⟩
  · rw [hx₁₂]
    norm_num [μ₁, μ₂, B]
  · rw [hx₁₂]
    norm_num [μ₂, B]
  · rw [hxf_norm, hx₁₂]
    norm_num [μ₁, μ₂, B]

/-- Symmetric `3 × 3` matrix `M(xStar, x₁Star, x₂Star, α)` characterizing the Gram-matrix
feasibility condition in the two-nonsmooth-function minimizer characterization. -/
def prop3Matrix {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ₁ μ₂ : ℝ) (xStar x₁Star x₂Star : H) (α : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1, ⟪xStar - x₁Star, xStar - x₂Star⟫_ℝ / (‖xStar - x₁Star‖ * ‖xStar - x₂Star‖),
      μ₁ * ‖xStar - x₁Star‖],
    ![⟪xStar - x₁Star, xStar - x₂Star⟫_ℝ / (‖xStar - x₁Star‖ * ‖xStar - x₂Star‖), 1,
      -(μ₂ * ‖xStar - x₂Star‖)],
    ![μ₁ * ‖xStar - x₁Star‖, -(μ₂ * ‖xStar - x₂Star‖), α]]

/-- Entrywise evaluation lemma for `prop3Matrix`. -/
@[simp]
theorem prop3Matrix_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ₁ μ₂ : ℝ) (xStar x₁Star x₂Star : H) (α : ℝ) (i j : Fin 3) :
    prop3Matrix μ₁ μ₂ xStar x₁Star x₂Star α i j =
      ![![1, ⟪xStar - x₁Star, xStar - x₂Star⟫_ℝ / (‖xStar - x₁Star‖ * ‖xStar - x₂Star‖),
          μ₁ * ‖xStar - x₁Star‖],
        ![⟪xStar - x₁Star, xStar - x₂Star⟫_ℝ / (‖xStar - x₁Star‖ * ‖xStar - x₂Star‖), 1,
          -(μ₂ * ‖xStar - x₂Star‖)],
        ![μ₁ * ‖xStar - x₁Star‖, -(μ₂ * ‖xStar - x₂Star‖), α]] i j := rfl

/-- Cleared-denominator determinant identity for `prop3Matrix`. -/
theorem mul_sq_det_prop3Matrix {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (μ₁ μ₂ : ℝ) (xStar x₁Star x₂Star : H) (α : ℝ)
    (hx₁ : xStar ≠ x₁Star) (hx₂ : xStar ≠ x₂Star) :
    ‖xStar - x₁Star‖ ^ 2 * ‖xStar - x₂Star‖ ^ 2 *
        (prop3Matrix μ₁ μ₂ xStar x₁Star x₂Star α).det =
      α * (‖xStar - x₁Star‖ ^ 2 * ‖xStar - x₂Star‖ ^ 2 -
          ⟪xStar - x₁Star, xStar - x₂Star⟫_ℝ ^ 2) -
        ‖(μ₁ * ‖xStar - x₁Star‖ ^ 2) • (xStar - x₂Star) +
          (μ₂ * ‖xStar - x₂Star‖ ^ 2) • (xStar - x₁Star)‖ ^ 2 := by
  set u₁ : H := xStar - x₁Star
  set u₂ : H := xStar - x₂Star
  have hd₁ : ‖u₁‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx₁)
  have hd₂ : ‖u₂‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx₂)
  rw [Matrix.det_fin_three]
  simp only [prop3Matrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  change ‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 * _ =
    α * (‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 - ⟪u₁, u₂⟫_ℝ ^ 2) -
      ‖(μ₁ * ‖u₁‖ ^ 2) • u₂ + (μ₂ * ‖u₂‖ ^ 2) • u₁‖ ^ 2
  rw [norm_sq_lin_comb, real_inner_comm u₂ u₁]
  dsimp only [u₁, u₂] at hd₁ hd₂ ⊢
  field_simp [hd₁, hd₂]
  ring

private lemma prop_3_3_ball_cone_iff
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hμ_pos : 0 < μ₁ + μ₂)
    {x₁Star x₂Star : H} (hx_ne : x₁Star ≠ x₂Star) {B : ℝ} (hB_nn : 0 ≤ B) (xStar : H) :
    (∃ g : H, ‖g‖ ≤ B ∧
      μ₁ * ‖xStar - x₁Star‖ ^ 2 ≤ ⟪g, xStar - x₁Star⟫_ℝ ∧
      μ₂ * ‖xStar - x₂Star‖ ^ 2 ≤ ⟪-g, xStar - x₂Star⟫_ℝ) ↔
      (μ₁ * ‖xStar - x₁Star‖ ≤ B ∧ μ₂ * ‖xStar - x₂Star‖ ≤ B ∧
        (μ₂ * ‖xStar - x₂Star‖ ^ 2 ≤ μ₁ * ⟪x₁Star - xStar, xStar - x₂Star⟫_ℝ ∨
         μ₁ * ‖xStar - x₁Star‖ ^ 2 ≤ μ₂ * ⟪x₂Star - xStar, xStar - x₁Star⟫_ℝ ∨
         0 ≤ (prop3Matrix μ₁ μ₂ xStar x₁Star x₂Star (B ^ 2)).det)) := by
  by_cases hx₁ : xStar = x₁Star
  · subst hx₁
    have hd₂ : 0 < ‖xStar - x₂Star‖ := norm_sub_pos_iff.mpr hx_ne
    constructor
    · rintro ⟨g, hgB, _, hg₂⟩
      refine ⟨by simp [hB_nn],
        norm_mul_le_of_inner_le hd₂ (by simpa using hgB) hg₂, Or.inr (Or.inl (by simp))⟩
    · rintro ⟨_, hbd₂, _⟩
      refine ⟨μ₂ • (x₂Star - xStar), ?_, by simp, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg hμ₂, norm_sub_rev]
        exact hbd₂
      · rw [← smul_neg, neg_sub, real_inner_smul_left, real_inner_self_eq_norm_sq]
  by_cases hx₂ : xStar = x₂Star
  · subst hx₂
    have hd₁ : 0 < ‖xStar - x₁Star‖ := norm_sub_pos_iff.mpr hx_ne.symm
    constructor
    · rintro ⟨g, hgB, hg₁, _⟩
      refine ⟨norm_mul_le_of_inner_le hd₁ hgB hg₁,
        by simp [hB_nn], Or.inl (by simp)⟩
    · rintro ⟨hbd₁, _, _⟩
      refine ⟨μ₁ • (xStar - x₁Star), ?_, ?_, by simp⟩
      · rw [norm_smul, Real.norm_of_nonneg hμ₁]
        exact hbd₁
      · rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
  set u₁ : H := xStar - x₁Star
  set u₂ : H := xStar - x₂Star
  have hd₁ : 0 < ‖u₁‖ := norm_sub_pos_iff.mpr hx₁
  have hd₂ : 0 < ‖u₂‖ := norm_sub_pos_iff.mpr hx₂
  have hinner₁ : ⟪x₁Star - xStar, xStar - x₂Star⟫_ℝ = -⟪u₁, u₂⟫_ℝ := by
    change ⟪x₁Star - xStar, u₂⟫_ℝ = -⟪u₁, u₂⟫_ℝ
    rw [show x₁Star - xStar = -u₁ by dsimp only [u₁]; abel, inner_neg_left]
  have hinner₂ : ⟪x₂Star - xStar, xStar - x₁Star⟫_ℝ = -⟪u₁, u₂⟫_ℝ := by
    change ⟪x₂Star - xStar, u₁⟫_ℝ = -⟪u₁, u₂⟫_ℝ
    rw [show x₂Star - xStar = -u₂ by dsimp only [u₂]; abel, inner_neg_left, real_inner_comm u₂ u₁]
  rw [hinner₁, hinner₂]
  set D : ℝ := ‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 - ⟪u₁, u₂⟫_ℝ ^ 2
  have hD_nn : 0 ≤ D := by
    have hcs : ⟪u₁, u₂⟫_ℝ ^ 2 ≤ (‖u₁‖ * ‖u₂‖) ^ 2 := by
      have habs := abs_real_inner_le_norm u₁ u₂
      have hnn : 0 ≤ |⟪u₁, u₂⟫_ℝ| := abs_nonneg _
      nlinarith [sq_abs ⟪u₁, u₂⟫_ℝ]
    dsimp only [D]
    linarith [show (‖u₁‖ * ‖u₂‖) ^ 2 = ‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 by ring]
  rcases hD_nn.eq_or_lt with hD0 | hD_pos
  · have hsq_eq : ⟪u₁, u₂⟫_ℝ ^ 2 = (‖u₁‖ * ‖u₂‖) ^ 2 := by
      dsimp only [D] at hD0
      linarith [show (‖u₁‖ * ‖u₂‖) ^ 2 = ‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 by ring]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with hpos | hneg
    · have hpar : ‖u₂‖ • u₁ = ‖u₁‖ • u₂ := by
        rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, norm_sub_sq_real, norm_smul,
          norm_smul, Real.norm_of_nonneg hd₂.le, Real.norm_of_nonneg hd₁.le, real_inner_smul_left,
          real_inner_smul_right, hpos]
        ring
      have hcomb_pos : 0 < μ₁ * ‖u₁‖ + μ₂ * ‖u₂‖ := by
        rcases lt_or_eq_of_le hμ₁ with h1 | rfl
        · positivity
        · have h2 : 0 < μ₂ := by linarith
          positivity
      constructor
      · rintro ⟨g, _, hg₁, hg₂⟩
        exfalso
        have hin : ‖u₂‖ * ⟪g, u₁⟫_ℝ = ‖u₁‖ * ⟪g, u₂⟫_ℝ := by
          rw [← real_inner_smul_right, hpar, real_inner_smul_right]
        rw [inner_neg_left] at hg₂
        have hle0 : ‖u₁‖ * ‖u₂‖ * (μ₁ * ‖u₁‖ + μ₂ * ‖u₂‖) ≤ 0 := by nlinarith
        have hgt0 : 0 < ‖u₁‖ * ‖u₂‖ * (μ₁ * ‖u₁‖ + μ₂ * ‖u₂‖) := by positivity
        linarith
      · rintro ⟨_, _, hi | hii | hdet⟩
        · exfalso
          rw [hpos] at hi
          have hle0 : ‖u₂‖ * (μ₁ * ‖u₁‖ + μ₂ * ‖u₂‖) ≤ 0 := by nlinarith
          have hgt0 : 0 < ‖u₂‖ * (μ₁ * ‖u₁‖ + μ₂ * ‖u₂‖) := by positivity
          linarith
        · exfalso
          rw [hpos] at hii
          have hle0 : ‖u₁‖ * (μ₁ * ‖u₁‖ + μ₂ * ‖u₂‖) ≤ 0 := by nlinarith
          have hgt0 : 0 < ‖u₁‖ * (μ₁ * ‖u₁‖ + μ₂ * ‖u₂‖) := by positivity
          linarith
        · exfalso
          have hmul_det := mul_sq_det_prop3Matrix μ₁ μ₂ xStar x₁Star x₂Star (B ^ 2) hx₁ hx₂
          change ‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 *
              (prop3Matrix μ₁ μ₂ xStar x₁Star x₂Star (B ^ 2)).det =
            B ^ 2 * D - ‖(μ₁ * ‖u₁‖ ^ 2) • u₂ + (μ₂ * ‖u₂‖ ^ 2) • u₁‖ ^ 2 at hmul_det
          rw [← hD0, mul_zero, zero_sub] at hmul_det
          have hdet_nn : 0 ≤ ‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 *
              (prop3Matrix μ₁ μ₂ xStar x₁Star x₂Star (B ^ 2)).det :=
            mul_nonneg (by positivity) hdet
          have hw0 : (μ₁ * ‖u₁‖ ^ 2) • u₂ + (μ₂ * ‖u₂‖ ^ 2) • u₁ = 0 := by
            rw [← norm_eq_zero, ← sq_eq_zero_iff]
            linarith [sq_nonneg ‖(μ₁ * ‖u₁‖ ^ 2) • u₂ + (μ₂ * ‖u₂‖ ^ 2) • u₁‖]
          have hsmul0 : (‖u₁‖ * ‖u₂‖ * (μ₁ * ‖u₁‖ + μ₂ * ‖u₂‖)) • u₁ = 0 := by
            calc (‖u₁‖ * ‖u₂‖ * (μ₁ * ‖u₁‖ + μ₂ * ‖u₂‖)) • u₁
                = (μ₁ * ‖u₁‖ ^ 2) • (‖u₂‖ • u₁) + (μ₂ * ‖u₂‖ ^ 2 * ‖u₁‖) • u₁ := by module
              _ = (μ₁ * ‖u₁‖ ^ 2) • (‖u₁‖ • u₂) + (μ₂ * ‖u₂‖ ^ 2 * ‖u₁‖) • u₁ := by rw [hpar]
              _ = ‖u₁‖ • ((μ₁ * ‖u₁‖ ^ 2) • u₂ + (μ₂ * ‖u₂‖ ^ 2) • u₁) := by module
              _ = 0 := by rw [hw0, smul_zero]
          rcases smul_eq_zero.mp hsmul0 with hsc | hu1_zero
          · have hgt0 : 0 < ‖u₁‖ * ‖u₂‖ * (μ₁ * ‖u₁‖ + μ₂ * ‖u₂‖) := by positivity
            linarith
          · exact hx₁ (sub_eq_zero.mp hu1_zero)
    · constructor
      · rintro ⟨g, hgB, hg₁, hg₂⟩
        refine ⟨norm_mul_le_of_inner_le hd₁ hgB hg₁,
          norm_mul_le_of_inner_le hd₂ (by simpa using hgB) hg₂, ?_⟩
        rcases le_total (μ₂ * ‖u₂‖) (μ₁ * ‖u₁‖) with hle | hle
        · exact Or.inl (by rw [hneg]; nlinarith [hd₂.le])
        · exact Or.inr (Or.inl (by rw [hneg]; nlinarith [hd₁.le]))
      · rintro ⟨hbd₁, hbd₂, _⟩
        let Mmax : ℝ := max (μ₁ * ‖u₁‖) (μ₂ * ‖u₂‖)
        have hM_nn : 0 ≤ Mmax := le_max_of_le_left (mul_nonneg hμ₁ hd₁.le)
        refine ⟨(Mmax / ‖u₁‖) • u₁, ?_, ?_, ?_⟩
        · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hM_nn hd₁.le),
            div_mul_cancel₀ _ hd₁.ne']
          exact max_le hbd₁ hbd₂
        · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, div_mul_eq_mul_div,
            mul_div_assoc, sq, mul_div_cancel_left₀ _ hd₁.ne']
          have hle1 : μ₁ * ‖u₁‖ ≤ Mmax := le_max_left _ _
          nlinarith
        · rw [inner_neg_left, real_inner_smul_left, hneg, mul_neg, neg_neg, div_mul_eq_mul_div,
            mul_div_assoc, mul_div_cancel_left₀ _ hd₁.ne']
          have hle2 : μ₂ * ‖u₂‖ ≤ Mmax := le_max_right _ _
          nlinarith
  · have hD_ne : D ≠ 0 := hD_pos.ne'
    set α₁ : ℝ := μ₁ * ‖u₁‖ ^ 2
    set α₂ : ℝ := μ₂ * ‖u₂‖ ^ 2
    constructor
    · rintro ⟨g, hgB, hg₁, hg₂⟩
      set p : ℝ := ⟪g, u₁⟫_ℝ
      set s : ℝ := ⟪-g, u₂⟫_ℝ
      have hs_eq : ⟪g, u₂⟫_ℝ = -s := by
        dsimp only [s]
        rw [inner_neg_left, neg_neg]
      set Q : ℝ := p ^ 2 * ‖u₂‖ ^ 2 + 2 * p * s * ⟪u₁, u₂⟫_ℝ + s ^ 2 * ‖u₁‖ ^ 2
      have hQ_le : Q ≤ B ^ 2 * D := by
        have hproj := norm_sq_spanProj_le hD_ne g
        rw [norm_sq_spanProj hD_ne, hs_eq] at hproj
        have hnorm_sq : ‖g‖ ^ 2 ≤ B ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hB_nn]; exact hgB)
        have hdiv : Q / D ≤ B ^ 2 := by
          calc Q / D = (p ^ 2 * ‖u₂‖ ^ 2 - 2 * p * (-s) * ⟪u₁, u₂⟫_ℝ + (-s) ^ 2 * ‖u₁‖ ^ 2) / D :=
                by ring
            _ ≤ ‖g‖ ^ 2 := hproj
            _ ≤ B ^ 2 := hnorm_sq
        exact (div_le_iff₀ hD_pos).mp hdiv
      have hid₁ : p ^ 2 * D ≤ ‖u₁‖ ^ 2 * (B ^ 2 * D) := by
        have hid : ‖u₁‖ ^ 2 * Q = (s * ‖u₁‖ ^ 2 + p * ⟪u₁, u₂⟫_ℝ) ^ 2 + p ^ 2 * D := by
          dsimp only [Q, D]; ring
        have h1 : p ^ 2 * D ≤ ‖u₁‖ ^ 2 * Q := by
          linarith [sq_nonneg (s * ‖u₁‖ ^ 2 + p * ⟪u₁, u₂⟫_ℝ)]
        exact h1.trans (mul_le_mul_of_nonneg_left hQ_le (sq_nonneg _))
      have hid₂ : s ^ 2 * D ≤ ‖u₂‖ ^ 2 * (B ^ 2 * D) := by
        have hid : ‖u₂‖ ^ 2 * Q = (p * ‖u₂‖ ^ 2 + s * ⟪u₁, u₂⟫_ℝ) ^ 2 + s ^ 2 * D := by
          dsimp only [Q, D]; ring
        have h1 : s ^ 2 * D ≤ ‖u₂‖ ^ 2 * Q := by
          linarith [sq_nonneg (p * ‖u₂‖ ^ 2 + s * ⟪u₁, u₂⟫_ℝ)]
        exact h1.trans (mul_le_mul_of_nonneg_left hQ_le (sq_nonneg _))
      refine ⟨nonparallel_bound_of_quad hμ₁ hd₁ hD_pos hB_nn hg₁ hid₁,
        nonparallel_bound_of_quad hμ₂ hd₂ hD_pos hB_nn hg₂ hid₂, ?_⟩
      by_cases hi : α₂ ≤ μ₁ * (-⟪u₁, u₂⟫_ℝ)
      · exact Or.inl hi
      by_cases hii : α₁ ≤ μ₂ * (-⟪u₁, u₂⟫_ℝ)
      · exact Or.inr (Or.inl hii)
      refine Or.inr (Or.inr ?_)
      push Not at hi hii
      have hc₁ : 0 < α₁ * ‖u₂‖ ^ 2 + α₂ * ⟪u₁, u₂⟫_ℝ := by
        have hmul : μ₁ * (-⟪u₁, u₂⟫_ℝ) * ‖u₂‖ ^ 2 < α₂ * ‖u₂‖ ^ 2 :=
          mul_lt_mul_of_pos_right hi (sq_pos_of_pos hd₂)
        dsimp only [α₁, α₂] at hi hmul ⊢
        nlinarith
      have hc₂ : 0 < α₂ * ‖u₁‖ ^ 2 + α₁ * ⟪u₁, u₂⟫_ℝ := by
        have hmul : μ₂ * (-⟪u₁, u₂⟫_ℝ) * ‖u₁‖ ^ 2 < α₁ * ‖u₁‖ ^ 2 :=
          mul_lt_mul_of_pos_right hii (sq_pos_of_pos hd₁)
        dsimp only [α₁, α₂] at hii hmul ⊢
        nlinarith
      set Q₀ : ℝ := α₁ ^ 2 * ‖u₂‖ ^ 2 + 2 * α₁ * α₂ * ⟪u₁, u₂⟫_ℝ + α₂ ^ 2 * ‖u₁‖ ^ 2
      have hdiff_id : ‖u₂‖ ^ 2 * (Q - Q₀) =
          ((p - α₁) * ‖u₂‖ ^ 2 + (s - α₂) * ⟪u₁, u₂⟫_ℝ) ^ 2 + (s - α₂) ^ 2 * D +
            2 * ‖u₂‖ ^ 2 * (p - α₁) * (α₁ * ‖u₂‖ ^ 2 + α₂ * ⟪u₁, u₂⟫_ℝ) +
            2 * ‖u₂‖ ^ 2 * (s - α₂) * (α₂ * ‖u₁‖ ^ 2 + α₁ * ⟪u₁, u₂⟫_ℝ) := by
        dsimp only [Q, Q₀, D]; ring
      have hp_ge : 0 ≤ p - α₁ := sub_nonneg.mpr hg₁
      have hs_ge : 0 ≤ s - α₂ := sub_nonneg.mpr hg₂
      have hdiff_nn : 0 ≤ ‖u₂‖ ^ 2 * (Q - Q₀) := by rw [hdiff_id]; positivity
      have hQ₀_le : Q₀ ≤ Q :=
        sub_nonneg.mp (nonneg_of_mul_nonneg_right hdiff_nn (sq_pos_of_pos hd₂))
      have hmul_det := mul_sq_det_prop3Matrix μ₁ μ₂ xStar x₁Star x₂Star (B ^ 2) hx₁ hx₂
      have hw_norm : ‖(μ₁ * ‖u₁‖ ^ 2) • u₂ + (μ₂ * ‖u₂‖ ^ 2) • u₁‖ ^ 2 = Q₀ := by
        rw [norm_sq_lin_comb, real_inner_comm]
      have hdet_mul_nn : 0 ≤ ‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 *
          (prop3Matrix μ₁ μ₂ xStar x₁Star x₂Star (B ^ 2)).det := by
        change ‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 *
            (prop3Matrix μ₁ μ₂ xStar x₁Star x₂Star (B ^ 2)).det =
          B ^ 2 * D - ‖(μ₁ * ‖u₁‖ ^ 2) • u₂ + (μ₂ * ‖u₂‖ ^ 2) • u₁‖ ^ 2 at hmul_det
        rw [hmul_det, hw_norm]
        linarith
      exact nonneg_of_mul_nonneg_right hdet_mul_nn (by positivity)
    · rintro ⟨hbd₁, hbd₂, hi | hii | hdet⟩
      · set s : ℝ := -(α₁ * ⟪u₁, u₂⟫_ℝ) / ‖u₁‖ ^ 2
        refine ⟨spanProj u₁ u₂ α₁ (-s), ?_, ?_, ?_⟩
        · have hnorm_sq : ‖spanProj u₁ u₂ α₁ (-s)‖ ^ 2 = (μ₁ * ‖u₁‖) ^ 2 := by
            rw [norm_sq_spanProj hD_ne]
            have hid : α₁ ^ 2 * ‖u₂‖ ^ 2 - 2 * α₁ * (-s) * ⟪u₁, u₂⟫_ℝ + (-s) ^ 2 * ‖u₁‖ ^ 2 =
                (μ₁ * ‖u₁‖) ^ 2 * D := by dsimp only [s, α₁, D]; field_simp [hd₁.ne']; ring
            rw [hid, mul_div_cancel_right₀ _ hD_ne]
          have hB_sq : (μ₁ * ‖u₁‖) ^ 2 ≤ B ^ 2 :=
            sq_le_sq.mpr (by rw [abs_of_nonneg (mul_nonneg hμ₁ hd₁.le),
              abs_of_nonneg hB_nn]; exact hbd₁)
          exact (sq_le_sq₀ (norm_nonneg _) hB_nn).mp (hnorm_sq.le.trans hB_sq)
        · rw [inner_spanProj_left hD_ne]
        · rw [inner_neg_left, inner_spanProj_right hD_ne, neg_neg, le_div_iff₀ (sq_pos_of_pos hd₁)]
          dsimp only [α₁, α₂] at hi ⊢
          nlinarith
      · set p : ℝ := -(α₂ * ⟪u₁, u₂⟫_ℝ) / ‖u₂‖ ^ 2
        refine ⟨spanProj u₁ u₂ p (-α₂), ?_, ?_, ?_⟩
        · have hnorm_sq : ‖spanProj u₁ u₂ p (-α₂)‖ ^ 2 = (μ₂ * ‖u₂‖) ^ 2 := by
            rw [norm_sq_spanProj hD_ne]
            have hid : p ^ 2 * ‖u₂‖ ^ 2 - 2 * p * (-α₂) * ⟪u₁, u₂⟫_ℝ + (-α₂) ^ 2 * ‖u₁‖ ^ 2 =
                (μ₂ * ‖u₂‖) ^ 2 * D := by dsimp only [p, α₂, D]; field_simp [hd₂.ne']; ring
            rw [hid, mul_div_cancel_right₀ _ hD_ne]
          have hB_sq : (μ₂ * ‖u₂‖) ^ 2 ≤ B ^ 2 :=
            sq_le_sq.mpr (by rw [abs_of_nonneg (mul_nonneg hμ₂ hd₂.le),
              abs_of_nonneg hB_nn]; exact hbd₂)
          exact (sq_le_sq₀ (norm_nonneg _) hB_nn).mp (hnorm_sq.le.trans hB_sq)
        · rw [inner_spanProj_left hD_ne, le_div_iff₀ (sq_pos_of_pos hd₂)]
          dsimp only [α₁, α₂] at hii ⊢
          nlinarith
        · rw [inner_neg_left, inner_spanProj_right hD_ne, neg_neg]
      · refine ⟨spanProj u₁ u₂ α₁ (-α₂), ?_, ?_, ?_⟩
        · have hmul_det := mul_sq_det_prop3Matrix μ₁ μ₂ xStar x₁Star x₂Star (B ^ 2) hx₁ hx₂
          change ‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 *
              (prop3Matrix μ₁ μ₂ xStar x₁Star x₂Star (B ^ 2)).det =
            B ^ 2 * D - ‖(μ₁ * ‖u₁‖ ^ 2) • u₂ + (μ₂ * ‖u₂‖ ^ 2) • u₁‖ ^ 2 at hmul_det
          have hdet_mul_nn : 0 ≤ ‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 *
              (prop3Matrix μ₁ μ₂ xStar x₁Star x₂Star (B ^ 2)).det :=
            mul_nonneg (by positivity) hdet
          have hw_le : ‖(μ₁ * ‖u₁‖ ^ 2) • u₂ + (μ₂ * ‖u₂‖ ^ 2) • u₁‖ ^ 2 ≤ B ^ 2 * D := by
            linarith
          have hnorm_sq : ‖spanProj u₁ u₂ α₁ (-α₂)‖ ^ 2 =
              ‖(μ₁ * ‖u₁‖ ^ 2) • u₂ + (μ₂ * ‖u₂‖ ^ 2) • u₁‖ ^ 2 / D := by
            rw [norm_sq_spanProj hD_ne, norm_sq_lin_comb, real_inner_comm u₂ u₁]
            dsimp only [α₁, α₂, D]
            rw [real_inner_comm u₂ u₁]
            congr 1
            ring
          have hsq_le : ‖spanProj u₁ u₂ α₁ (-α₂)‖ ^ 2 ≤ B ^ 2 := by
            rw [hnorm_sq, div_le_iff₀ hD_pos]
            exact hw_le
          exact (sq_le_sq₀ (norm_nonneg _) hB_nn).mp hsq_le
        · rw [inner_spanProj_left hD_ne]
        · rw [inner_neg_left, inner_spanProj_right hD_ne, neg_neg]

/-- **Nonemptiness of the two-nonsmooth potential minimizer set (`\eqref{boundB}`, line 436)**:
there exist `f₁ ∈ M_{μ₁, ∞}(x₁Star)`, `f₂ ∈ M_{μ₂, ∞}(x₂Star)`, `xStar`, and `g ∈ ∂f₁(xStar)`
with `-g ∈ ∂f₂(xStar)` and `‖g‖ ≤ B` if and only if
`(μ₁ * μ₂ / (μ₁ + μ₂)) * ‖x₁Star - x₂Star‖ ≤ B` (attained at the focal point `x_f` by
`quadMinFun μ₁ x₁Star` and `quadMinFun μ₂ x₂Star`). -/
theorem prop_3_3_nonempty_iff
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hμ_pos : 0 < μ₁ + μ₂)
    (x₁Star x₂Star : H) (B : ℝ) :
    (∃ f₁ f₂ : H → EReal, ∃ xStar g : H,
      IsSmoothStronglyConvexMin μ₁ ⊤ x₁Star f₁ ∧
      IsSmoothStronglyConvexMin μ₂ ⊤ x₂Star f₂ ∧
      IsMinOn (fun x ↦ f₁ x + f₂ x) Set.univ xStar ∧
      g ∈ TauCeti.subdifferential (innerₗ H) f₁ xStar ∧
      -g ∈ TauCeti.subdifferential (innerₗ H) f₂ xStar ∧
      ‖g‖ ≤ B) ↔
      (μ₁ * μ₂ / (μ₁ + μ₂)) * ‖x₁Star - x₂Star‖ ≤ B := by
  constructor
  · rintro ⟨f₁, f₂, xStar, g, hf₁, hf₂, _, hg₁, hg₂, hgB⟩
    have hB_nn : 0 ≤ B := le_trans (norm_nonneg g) hgB
    have hbd₁ : μ₁ * ‖xStar - x₁Star‖ ≤ B := by
      rcases eq_or_ne xStar x₁Star with rfl | hx₁
      · simpa using hB_nn
      · exact norm_mul_le_of_inner_le (norm_sub_pos_iff.mpr hx₁) hgB
          (stronglyConvexMin_inner_sq_le hf₁ hg₁)
    have hbd₂ : μ₂ * ‖xStar - x₂Star‖ ≤ B := by
      rcases eq_or_ne xStar x₂Star with rfl | hx₂
      · simpa using hB_nn
      · exact norm_mul_le_of_inner_le (norm_sub_pos_iff.mpr hx₂) (by simpa using hgB)
          (stronglyConvexMin_inner_sq_le hf₂ hg₂)
    have htri : ‖x₁Star - x₂Star‖ ≤ ‖xStar - x₁Star‖ + ‖xStar - x₂Star‖ := by
      simpa only [norm_sub_rev x₁Star xStar] using
        norm_sub_le_norm_sub_add_norm_sub x₁Star xStar x₂Star
    have hmul : (μ₁ * μ₂) * ‖x₁Star - x₂Star‖ ≤ (μ₁ + μ₂) * B := by
      calc (μ₁ * μ₂) * ‖x₁Star - x₂Star‖
          ≤ (μ₁ * μ₂) * (‖xStar - x₁Star‖ + ‖xStar - x₂Star‖) :=
            mul_le_mul_of_nonneg_left htri (mul_nonneg hμ₁ hμ₂)
        _ = μ₂ * (μ₁ * ‖xStar - x₁Star‖) + μ₁ * (μ₂ * ‖xStar - x₂Star‖) := by ring
        _ ≤ μ₂ * B + μ₁ * B := add_le_add
            (mul_le_mul_of_nonneg_left hbd₁ hμ₂) (mul_le_mul_of_nonneg_left hbd₂ hμ₁)
        _ = (μ₁ + μ₂) * B := by ring
    rw [div_mul_eq_mul_div, div_le_iff₀ hμ_pos]
    linarith
  · intro hB
    let xf : H := (μ₁ / (μ₁ + μ₂)) • x₁Star + (μ₂ / (μ₁ + μ₂)) • x₂Star
    let f₁ : H → EReal := quadMinFun μ₁ x₁Star
    let f₂ : H → EReal := quadMinFun μ₂ x₂Star
    let g : H := μ₁ • (xf - x₁Star)
    have hf₁ : IsSmoothStronglyConvexMin μ₁ ⊤ x₁Star f₁ :=
      (isSmoothStronglyConvexMin_quadMinFun μ₁ hμ₁ x₁Star).mono le_rfl le_top
    have hf₂ : IsSmoothStronglyConvexMin μ₂ ⊤ x₂Star f₂ :=
      (isSmoothStronglyConvexMin_quadMinFun μ₂ hμ₂ x₂Star).mono le_rfl le_top
    have hg₁ : g ∈ TauCeti.subdifferential (innerₗ H) f₁ xf :=
      mem_subdifferential_quadMinFun hμ₁ x₁Star xf
    have hg_eq : g = (μ₁ * μ₂ / (μ₁ + μ₂)) • (x₂Star - x₁Star) := by
      dsimp only [g, xf]
      have hsum1 : μ₁ / (μ₁ + μ₂) - 1 = -(μ₂ / (μ₁ + μ₂)) := by
        field_simp [hμ_pos.ne']; ring
      calc μ₁ • ((μ₁ / (μ₁ + μ₂)) • x₁Star + (μ₂ / (μ₁ + μ₂)) • x₂Star - x₁Star)
          = (μ₁ * (μ₁ / (μ₁ + μ₂) - 1)) • x₁Star + (μ₁ * (μ₂ / (μ₁ + μ₂))) • x₂Star := by module
        _ = -(μ₁ * (μ₂ / (μ₁ + μ₂))) • x₁Star + (μ₁ * (μ₂ / (μ₁ + μ₂))) • x₂Star := by
            rw [hsum1]; module
        _ = (μ₁ * μ₂ / (μ₁ + μ₂)) • (x₂Star - x₁Star) := by
            rw [mul_div_assoc']; module
    have hg_neg_eq : -g = μ₂ • (xf - x₂Star) := by
      rw [hg_eq]
      dsimp only [xf]
      have hsum2 : μ₂ / (μ₁ + μ₂) - 1 = -(μ₁ / (μ₁ + μ₂)) := by
        field_simp [hμ_pos.ne']; ring
      calc -((μ₁ * μ₂ / (μ₁ + μ₂)) • (x₂Star - x₁Star))
          = (μ₂ * (μ₁ / (μ₁ + μ₂))) • x₁Star - (μ₂ * (μ₁ / (μ₁ + μ₂))) • x₂Star := by
            rw [← mul_div_assoc]; module
        _ = (μ₂ * (μ₁ / (μ₁ + μ₂))) • x₁Star + (μ₂ * (μ₂ / (μ₁ + μ₂) - 1)) • x₂Star := by
            rw [hsum2]; module
        _ = μ₂ • ((μ₁ / (μ₁ + μ₂)) • x₁Star + (μ₂ / (μ₁ + μ₂)) • x₂Star - x₂Star) := by module
    have hg₂ : -g ∈ TauCeti.subdifferential (innerₗ H) f₂ xf := by
      rw [hg_neg_eq]
      exact mem_subdifferential_quadMinFun hμ₂ x₂Star xf
    refine ⟨f₁, f₂, xf, g, hf₁, hf₂,
      isMinOn_add_of_mem_subdifferential_neg hf₁.ne_bot hf₂.ne_bot hg₁ hg₂, hg₁, hg₂, ?_⟩
    rw [hg_eq, norm_smul, Real.norm_of_nonneg (by positivity), norm_sub_rev]
    exact hB

/-- **Repaired characterization of potential minimizers for two nonsmooth strongly convex
functions (`Proposition \ref{Prop.3}`)**: for `μ₁, μ₂ ≥ 0` with `0 < μ₁ + μ₂`, `x₁Star ≠ x₂Star`,
and `(μ₁ * μ₂ / (μ₁ + μ₂)) * ‖x₁Star - x₂Star‖ ≤ B`, there exist
`f₁ ∈ Optimization.IsSmoothStronglyConvexMin μ₁ ⊤ x₁Star`,
`f₂ ∈ Optimization.IsSmoothStronglyConvexMin μ₂ ⊤ x₂Star`, and `g` with `g ∈ ∂f₁(xStar)`,
`-g ∈ ∂f₂(xStar)`, and `‖g‖ ≤ B` if and only if
`μ₁ * ‖xStar - x₁Star‖ ≤ B`, `μ₂ * ‖xStar - x₂Star‖ ≤ B`, and at least one of the two
halfspace inequalities or `0 ≤ (prop3Matrix μ₁ μ₂ xStar x₁Star x₂Star (B ^ 2)).det` holds. -/
theorem prop_3_3_two_nonsmooth_repaired
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hμ_pos : 0 < μ₁ + μ₂)
    {x₁Star x₂Star : H} (hx_ne : x₁Star ≠ x₂Star)
    {B : ℝ} (hB : (μ₁ * μ₂ / (μ₁ + μ₂)) * ‖x₁Star - x₂Star‖ ≤ B)
    (xStar : H) :
    (∃ f₁ f₂ : H → EReal, ∃ g : H,
      IsSmoothStronglyConvexMin μ₁ ⊤ x₁Star f₁ ∧
      IsSmoothStronglyConvexMin μ₂ ⊤ x₂Star f₂ ∧
      IsMinOn (fun x ↦ f₁ x + f₂ x) Set.univ xStar ∧
      g ∈ TauCeti.subdifferential (innerₗ H) f₁ xStar ∧
      -g ∈ TauCeti.subdifferential (innerₗ H) f₂ xStar ∧
      ‖g‖ ≤ B) ↔
      (μ₁ * ‖xStar - x₁Star‖ ≤ B ∧ μ₂ * ‖xStar - x₂Star‖ ≤ B ∧
        (μ₂ * ‖xStar - x₂Star‖ ^ 2 ≤ μ₁ * ⟪x₁Star - xStar, xStar - x₂Star⟫_ℝ ∨
         μ₁ * ‖xStar - x₁Star‖ ^ 2 ≤ μ₂ * ⟪x₂Star - xStar, xStar - x₁Star⟫_ℝ ∨
         0 ≤ (prop3Matrix μ₁ μ₂ xStar x₁Star x₂Star (B ^ 2)).det)) := by
  have hB_nn : 0 ≤ B := le_trans (by positivity) hB
  rw [← prop_3_3_ball_cone_iff hμ₁ hμ₂ hμ_pos hx_ne hB_nn xStar]
  constructor
  · rintro ⟨f₁, f₂, g, hf₁, hf₂, _, hg₁, hg₂, hgB⟩
    have h1 := (exists_isSmoothStronglyConvexMin_mem_subdifferential_iff
      hμ₁ (WithTop.coe_lt_top μ₁) xStar x₁Star g).mp ⟨f₁, hf₁, hg₁⟩
    have h2 := (exists_isSmoothStronglyConvexMin_mem_subdifferential_iff
      hμ₂ (WithTop.coe_lt_top μ₂) xStar x₂Star (-g)).mp ⟨f₂, hf₂, hg₂⟩
    rw [interpolableMinCond_top_iff] at h1 h2
    exact ⟨g, hgB, h1, h2⟩
  · rintro ⟨g, hgB, hg₁, hg₂⟩
    obtain ⟨f₁, hf₁, hsub₁⟩ := (exists_isSmoothStronglyConvexMin_mem_subdifferential_iff
      hμ₁ (WithTop.coe_lt_top μ₁) xStar x₁Star g).mpr (interpolableMinCond_top_iff.mpr hg₁)
    obtain ⟨f₂, hf₂, hsub₂⟩ := (exists_isSmoothStronglyConvexMin_mem_subdifferential_iff
      hμ₂ (WithTop.coe_lt_top μ₂) xStar x₂Star (-g)).mpr (interpolableMinCond_top_iff.mpr hg₂)
    exact ⟨f₁, f₂, g, hf₁, hf₂,
      isMinOn_add_of_mem_subdifferential_neg hf₁.ne_bot hf₂.ne_bot hsub₁ hsub₂,
      hsub₁, hsub₂, hgB⟩

/-- **Boundedness of the two-nonsmooth potential minimizer set (line 432)**: every feasible point
satisfies `μ₁ * ‖xStar - x₁Star‖ ≤ B` and `μ₂ * ‖xStar - x₂Star‖ ≤ B`, and whenever
`0 < μ₁ + μ₂`, the potential minimizer set is bounded (`Bornology.IsBounded`). -/
theorem prop_3_3_bounded
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ₁ μ₂ : ℝ} (hμ_pos : 0 < μ₁ + μ₂)
    (x₁Star x₂Star : H) (B : ℝ) :
    Bornology.IsBounded {xStar : H | ∃ f₁ f₂ : H → EReal, ∃ g : H,
      IsSmoothStronglyConvexMin μ₁ ⊤ x₁Star f₁ ∧
      IsSmoothStronglyConvexMin μ₂ ⊤ x₂Star f₂ ∧
      IsMinOn (fun x ↦ f₁ x + f₂ x) Set.univ xStar ∧
      g ∈ TauCeti.subdifferential (innerₗ H) f₁ xStar ∧
      -g ∈ TauCeti.subdifferential (innerₗ H) f₂ xStar ∧
      ‖g‖ ≤ B} := by
  have hbd : ∀ {xStar g : H} {f₁ f₂ : H → EReal},
      IsSmoothStronglyConvexMin μ₁ ⊤ x₁Star f₁ →
      IsSmoothStronglyConvexMin μ₂ ⊤ x₂Star f₂ →
      g ∈ TauCeti.subdifferential (innerₗ H) f₁ xStar →
      -g ∈ TauCeti.subdifferential (innerₗ H) f₂ xStar →
      ‖g‖ ≤ B →
      μ₁ * ‖xStar - x₁Star‖ ≤ B ∧ μ₂ * ‖xStar - x₂Star‖ ≤ B := by
    intro xStar g f₁ f₂ hf₁ hf₂ hg₁ hg₂ hgB
    have hB_nn : 0 ≤ B := le_trans (norm_nonneg g) hgB
    refine ⟨?_, ?_⟩
    · rcases eq_or_ne xStar x₁Star with rfl | hx₁
      · simpa using hB_nn
      · exact norm_mul_le_of_inner_le (norm_sub_pos_iff.mpr hx₁) hgB
          (stronglyConvexMin_inner_sq_le hf₁ hg₁)
    · rcases eq_or_ne xStar x₂Star with rfl | hx₂
      · simpa using hB_nn
      · exact norm_mul_le_of_inner_le (norm_sub_pos_iff.mpr hx₂) (by simpa using hgB)
          (stronglyConvexMin_inner_sq_le hf₂ hg₂)
  rw [isBounded_iff_forall_norm_le]
  rcases lt_or_ge 0 μ₁ with hμ₁_pos | hμ₁_le
  · refine ⟨B / μ₁ + ‖x₁Star‖, ?_⟩
    rintro xStar ⟨f₁, f₂, g, hf₁, hf₂, _, hg₁, hg₂, hgB⟩
    have h1 := (hbd hf₁ hf₂ hg₁ hg₂ hgB).1
    have hdiv : ‖xStar - x₁Star‖ ≤ B / μ₁ := (le_div_iff₀ hμ₁_pos).mpr (by linarith)
    linarith [norm_le_norm_add_norm_sub' xStar x₁Star]
  · have hμ₂_pos : 0 < μ₂ := by linarith
    refine ⟨B / μ₂ + ‖x₂Star‖, ?_⟩
    rintro xStar ⟨f₁, f₂, g, hf₁, hf₂, _, hg₁, hg₂, hgB⟩
    have h2 := (hbd hf₁ hf₂ hg₁ hg₂ hgB).2
    have hdiv : ‖xStar - x₂Star‖ ≤ B / μ₂ := (le_div_iff₀ hμ₂_pos).mpr (by linarith)
    linarith [norm_le_norm_add_norm_sub' xStar x₂Star]

/-- **Closedness of the two-nonsmooth potential minimizer set (line 509)**: under the standing
assumptions of Proposition 3.3, the set of potential minimizers is closed on any real Hilbert
space `H`. -/
theorem prop_3_3_closed
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hμ_pos : 0 < μ₁ + μ₂)
    {x₁Star x₂Star : H} (hx_ne : x₁Star ≠ x₂Star)
    {B : ℝ} (hB : (μ₁ * μ₂ / (μ₁ + μ₂)) * ‖x₁Star - x₂Star‖ ≤ B) :
    IsClosed {xStar : H | ∃ f₁ f₂ : H → EReal, ∃ g : H,
      IsSmoothStronglyConvexMin μ₁ ⊤ x₁Star f₁ ∧
      IsSmoothStronglyConvexMin μ₂ ⊤ x₂Star f₂ ∧
      IsMinOn (fun x ↦ f₁ x + f₂ x) Set.univ xStar ∧
      g ∈ TauCeti.subdifferential (innerₗ H) f₁ xStar ∧
      -g ∈ TauCeti.subdifferential (innerₗ H) f₂ xStar ∧
      ‖g‖ ≤ B} := by
  let poly : H → Prop := fun x ↦
    ‖(μ₁ * ‖x - x₁Star‖ ^ 2) • (x - x₂Star) + (μ₂ * ‖x - x₂Star‖ ^ 2) • (x - x₁Star)‖ ^ 2 ≤
      B ^ 2 * (‖x - x₁Star‖ ^ 2 * ‖x - x₂Star‖ ^ 2 - ⟪x - x₁Star, x - x₂Star⟫_ℝ ^ 2)
  have heq : {xStar : H | ∃ f₁ f₂ : H → EReal, ∃ g : H,
        IsSmoothStronglyConvexMin μ₁ ⊤ x₁Star f₁ ∧
        IsSmoothStronglyConvexMin μ₂ ⊤ x₂Star f₂ ∧
        IsMinOn (fun x ↦ f₁ x + f₂ x) Set.univ xStar ∧
        g ∈ TauCeti.subdifferential (innerₗ H) f₁ xStar ∧
        -g ∈ TauCeti.subdifferential (innerₗ H) f₂ xStar ∧
        ‖g‖ ≤ B} =
      {x : H | μ₁ * ‖x - x₁Star‖ ≤ B} ∩ ({x : H | μ₂ * ‖x - x₂Star‖ ≤ B} ∩
        ({x : H | μ₂ * ‖x - x₂Star‖ ^ 2 ≤ μ₁ * ⟪x₁Star - x, x - x₂Star⟫_ℝ} ∪
         ({x : H | μ₁ * ‖x - x₁Star‖ ^ 2 ≤ μ₂ * ⟪x₂Star - x, x - x₁Star⟫_ℝ} ∪
          {x : H | poly x}))) := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_union, prop_3_3_two_nonsmooth_repaired
      hμ₁ hμ₂ hμ_pos hx_ne hB x]
    apply and_congr_right; intro _
    apply and_congr_right; intro _
    by_cases hx₁ : x = x₁Star
    · subst hx₁
      simp
    by_cases hx₂ : x = x₂Star
    · subst hx₂
      simp
    have hsq_pos : 0 < ‖x - x₁Star‖ ^ 2 * ‖x - x₂Star‖ ^ 2 :=
      mul_pos (sq_pos_of_pos (norm_sub_pos_iff.mpr hx₁))
        (sq_pos_of_pos (norm_sub_pos_iff.mpr hx₂))
    have hmul := mul_sq_det_prop3Matrix μ₁ μ₂ x x₁Star x₂Star (B ^ 2) hx₁ hx₂
    have hpoly : 0 ≤ (prop3Matrix μ₁ μ₂ x x₁Star x₂Star (B ^ 2)).det ↔ poly x := by
      dsimp only [poly]
      constructor
      · intro hdet
        have hpos : 0 ≤ ‖x - x₁Star‖ ^ 2 * ‖x - x₂Star‖ ^ 2 *
            (prop3Matrix μ₁ μ₂ x x₁Star x₂Star (B ^ 2)).det := mul_nonneg hsq_pos.le hdet
        linarith
      · intro hp
        have hpos : 0 ≤ ‖x - x₁Star‖ ^ 2 * ‖x - x₂Star‖ ^ 2 *
            (prop3Matrix μ₁ μ₂ x x₁Star x₂Star (B ^ 2)).det := by linarith
        exact nonneg_of_mul_nonneg_right hpos hsq_pos
    rw [hpoly]
  rw [heq]
  refine (isClosed_le (by fun_prop) continuous_const).inter
    ((isClosed_le (by fun_prop) continuous_const).inter
      ((isClosed_le (by fun_prop) (by fun_prop)).union
        ((isClosed_le (by fun_prop) (by fun_prop)).union
          (isClosed_le (by fun_prop) (by fun_prop)))))

/-- **Repaired tight distance bound to the focal point (`Theorem \ref{T.1}`)**: for `μ₁, μ₂ ≥ 0`
with `0 < μ₁ + μ₂` and `(μ₁ * μ₂ / (μ₁ + μ₂)) * ‖x₁Star - x₂Star‖ ≤ B` (generalizing the
source statement by dropping the unneeded `x₁Star ≠ x₂Star` hypothesis), if
`f₁ ∈ Optimization.IsSmoothStronglyConvexMin μ₁ ⊤ x₁Star`,
`f₂ ∈ Optimization.IsSmoothStronglyConvexMin μ₂ ⊤ x₂Star`, `g ∈ ∂f₁(xStar)`,
`-g ∈ ∂f₂(xStar)`, and `‖g‖ ≤ B`, then the squared distance from `xStar` to the focal point
`x_f = (μ₁ / (μ₁ + μ₂)) • x₁Star + (μ₂ / (μ₁ + μ₂)) • x₂Star` satisfies
`‖xStar - x_f‖ ^ 2 ≤ min ((B / (μ₁ + μ₂)) * ‖x₁Star - x₂Star‖ -
(μ₁ * μ₂ / (μ₁ + μ₂) ^ 2) * ‖x₁Star - x₂Star‖ ^ 2) (B ^ 2 / (μ₁ + μ₂) ^ 2)`. -/
theorem thm_3_4_focal_distance_bound_repaired
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hμ_pos : 0 < μ₁ + μ₂)
    {x₁Star x₂Star : H}
    {B : ℝ} (hB : (μ₁ * μ₂ / (μ₁ + μ₂)) * ‖x₁Star - x₂Star‖ ≤ B)
    {f₁ f₂ : H → EReal} {xStar g : H}
    (hf₁ : IsSmoothStronglyConvexMin μ₁ ⊤ x₁Star f₁)
    (hf₂ : IsSmoothStronglyConvexMin μ₂ ⊤ x₂Star f₂)
    (hg₁ : g ∈ TauCeti.subdifferential (innerₗ H) f₁ xStar)
    (hg₂ : -g ∈ TauCeti.subdifferential (innerₗ H) f₂ xStar)
    (hgB : ‖g‖ ≤ B) :
    let x_f : H := (μ₁ / (μ₁ + μ₂)) • x₁Star + (μ₂ / (μ₁ + μ₂)) • x₂Star
    ‖xStar - x_f‖ ^ 2 ≤
      min ((B / (μ₁ + μ₂)) * ‖x₁Star - x₂Star‖ -
          (μ₁ * μ₂ / (μ₁ + μ₂) ^ 2) * ‖x₁Star - x₂Star‖ ^ 2)
        (B ^ 2 / (μ₁ + μ₂) ^ 2) := by
  intro x_f
  have hB_nn : 0 ≤ B := le_trans (by positivity) hB
  have hM_ne : μ₁ + μ₂ ≠ 0 := hμ_pos.ne'
  have hsc₁ : μ₁ * ‖xStar - x₁Star‖ ^ 2 ≤ ⟪g, xStar - x₁Star⟫_ℝ :=
    stronglyConvexMin_inner_sq_le hf₁ hg₁
  have hsc₂ : μ₂ * ‖xStar - x₂Star‖ ^ 2 ≤ ⟪-g, xStar - x₂Star⟫_ℝ :=
    stronglyConvexMin_inner_sq_le hf₂ hg₂
  refine le_min ?_ ?_
  · have hsum_inner : ⟪g, xStar - x₁Star⟫_ℝ + ⟪-g, xStar - x₂Star⟫_ℝ ≤
        B * ‖x₁Star - x₂Star‖ := by
      have hid : ⟪g, xStar - x₁Star⟫_ℝ + ⟪-g, xStar - x₂Star⟫_ℝ = ⟪g, x₂Star - x₁Star⟫_ℝ := by
        rw [inner_neg_left, ← sub_eq_add_neg, ← inner_sub_right]
        congr 1
        abel
      rw [hid]
      calc ⟪g, x₂Star - x₁Star⟫_ℝ ≤ ‖g‖ * ‖x₂Star - x₁Star‖ := real_inner_le_norm _ _
        _ = ‖g‖ * ‖x₁Star - x₂Star‖ := by rw [norm_sub_rev]
        _ ≤ B * ‖x₁Star - x₂Star‖ := mul_le_mul_of_nonneg_right hgB (norm_nonneg _)
    have hsum1 : μ₁ / (μ₁ + μ₂) + μ₂ / (μ₁ + μ₂) = 1 := by field_simp [hM_ne]
    have hxf₁ : xStar - x₁Star = (xStar - x_f) + (μ₂ / (μ₁ + μ₂)) • (x₂Star - x₁Star) := by
      dsimp only [x_f]
      calc xStar - x₁Star
          = xStar - (μ₁ / (μ₁ + μ₂) + μ₂ / (μ₁ + μ₂)) • x₁Star := by rw [hsum1, one_smul]
        _ = (xStar - ((μ₁ / (μ₁ + μ₂)) • x₁Star + (μ₂ / (μ₁ + μ₂)) • x₂Star)) +
              (μ₂ / (μ₁ + μ₂)) • (x₂Star - x₁Star) := by module
    have hxf₂ : xStar - x₂Star = (xStar - x_f) - (μ₁ / (μ₁ + μ₂)) • (x₂Star - x₁Star) := by
      dsimp only [x_f]
      calc xStar - x₂Star
          = xStar - (μ₁ / (μ₁ + μ₂) + μ₂ / (μ₁ + μ₂)) • x₂Star := by rw [hsum1, one_smul]
        _ = (xStar - ((μ₁ / (μ₁ + μ₂)) • x₁Star + (μ₂ / (μ₁ + μ₂)) • x₂Star)) -
              (μ₁ / (μ₁ + μ₂)) • (x₂Star - x₁Star) := by module
    have hn₁ : ‖xStar - x₁Star‖ ^ 2 =
        ‖xStar - x_f‖ ^ 2 + 2 * (μ₂ / (μ₁ + μ₂)) * ⟪xStar - x_f, x₂Star - x₁Star⟫_ℝ +
          (μ₂ / (μ₁ + μ₂)) ^ 2 * ‖x₁Star - x₂Star‖ ^ 2 := by
      rw [hxf₁, norm_add_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right,
        mul_pow, sq_abs, norm_sub_rev x₂Star x₁Star]
      ring
    have hn₂ : ‖xStar - x₂Star‖ ^ 2 =
        ‖xStar - x_f‖ ^ 2 - 2 * (μ₁ / (μ₁ + μ₂)) * ⟪xStar - x_f, x₂Star - x₁Star⟫_ℝ +
          (μ₁ / (μ₁ + μ₂)) ^ 2 * ‖x₁Star - x₂Star‖ ^ 2 := by
      rw [hxf₂, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right,
        mul_pow, sq_abs, norm_sub_rev x₂Star x₁Star]
      ring
    have hexp : μ₁ * ‖xStar - x₁Star‖ ^ 2 + μ₂ * ‖xStar - x₂Star‖ ^ 2 =
        (μ₁ + μ₂) * ‖xStar - x_f‖ ^ 2 +
          (μ₁ * μ₂ / (μ₁ + μ₂)) * ‖x₁Star - x₂Star‖ ^ 2 := by
      rw [hn₁, hn₂]
      field_simp [hM_ne]
      ring
    have hmul_le : (μ₁ + μ₂) * ‖xStar - x_f‖ ^ 2 ≤
        B * ‖x₁Star - x₂Star‖ - (μ₁ * μ₂ / (μ₁ + μ₂)) * ‖x₁Star - x₂Star‖ ^ 2 := by
      linarith
    have hdiv : ‖xStar - x_f‖ ^ 2 ≤
        (B * ‖x₁Star - x₂Star‖ - (μ₁ * μ₂ / (μ₁ + μ₂)) * ‖x₁Star - x₂Star‖ ^ 2) / (μ₁ + μ₂) :=
      (le_div_iff₀' hμ_pos).mpr hmul_le
    calc ‖xStar - x_f‖ ^ 2
        ≤ (B * ‖x₁Star - x₂Star‖ - (μ₁ * μ₂ / (μ₁ + μ₂)) * ‖x₁Star - x₂Star‖ ^ 2) / (μ₁ + μ₂) :=
          hdiv
      _ = (B / (μ₁ + μ₂)) * ‖x₁Star - x₂Star‖ -
            (μ₁ * μ₂ / (μ₁ + μ₂) ^ 2) * ‖x₁Star - x₂Star‖ ^ 2 := by
          field_simp [hM_ne]
  · set a : H := xStar - x₁Star
    set b : H := xStar - x₂Star
    have hab : μ₁ • a + μ₂ • b = (μ₁ + μ₂) • (xStar - x_f) := by
      have hc₁ : (μ₁ + μ₂) * (μ₁ / (μ₁ + μ₂)) = μ₁ := mul_div_cancel₀ _ hM_ne
      have hc₂ : (μ₁ + μ₂) * (μ₂ / (μ₁ + μ₂)) = μ₂ := mul_div_cancel₀ _ hM_ne
      dsimp only [a, b, x_f]
      conv_rhs => rw [smul_sub, smul_add, smul_smul, smul_smul, hc₁, hc₂]
      module
    have hid : B ^ 2 - ‖μ₁ • a + μ₂ • b‖ ^ 2 - ‖g - μ₁ • a + μ₂ • b‖ ^ 2 =
        (B ^ 2 - ‖g‖ ^ 2) + 2 * μ₁ * (⟪g, a⟫_ℝ - μ₁ * ‖a‖ ^ 2) +
          2 * μ₂ * (⟪-g, b⟫_ℝ - μ₂ * ‖b‖ ^ 2) := by
      rw [show g - μ₁ • a + μ₂ • b = g - (μ₁ • a - μ₂ • b) by abel]
      rw [norm_add_sq_real, norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
        inner_sub_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, inner_neg_left]
      ring
    have hnorm_sq : ‖g‖ ^ 2 ≤ B ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hB_nn]; exact hgB)
    have hrhs_nn : 0 ≤ (B ^ 2 - ‖g‖ ^ 2) + 2 * μ₁ * (⟪g, a⟫_ℝ - μ₁ * ‖a‖ ^ 2) +
        2 * μ₂ * (⟪-g, b⟫_ℝ - μ₂ * ‖b‖ ^ 2) := by
      have h1 : 0 ≤ B ^ 2 - ‖g‖ ^ 2 := sub_nonneg.mpr hnorm_sq
      have h2 : 0 ≤ 2 * μ₁ * (⟪g, a⟫_ℝ - μ₁ * ‖a‖ ^ 2) := by
        have : 0 ≤ ⟪g, a⟫_ℝ - μ₁ * ‖a‖ ^ 2 := sub_nonneg.mpr hsc₁
        positivity
      have h3 : 0 ≤ 2 * μ₂ * (⟪-g, b⟫_ℝ - μ₂ * ‖b‖ ^ 2) := by
        have : 0 ≤ ⟪-g, b⟫_ℝ - μ₂ * ‖b‖ ^ 2 := sub_nonneg.mpr hsc₂
        positivity
      linarith
    have hsum_sq : ‖μ₁ • a + μ₂ • b‖ ^ 2 ≤ B ^ 2 := by
      linarith [sq_nonneg ‖g - μ₁ • a + μ₂ • b‖]
    rw [hab, norm_smul, Real.norm_of_nonneg hμ_pos.le, mul_pow] at hsum_sq
    exact (le_div_iff₀' (sq_pos_of_pos hμ_pos)).mpr hsum_sq

end TwoNonsmooth

end Papers.arxiv_2403_05467

end
