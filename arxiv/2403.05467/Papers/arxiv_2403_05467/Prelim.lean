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

public import PaperLib.Optimization.Convex.ConvexInterpolation.Classes
public import PaperLib.Optimization.Convex.ConvexInterpolation.Interpolation
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Section 2: Preliminaries and Interpolation Conditions

Formalization under standard Lean axioms of Section 2 of Zamani, Glineur, and Hendrickx,
"On the Set of Possible Minimizers of a Sum of Convex Functions" (`arXiv:2403.05467`),
covering the Taylor–Hendrickx–Glineur interpolation theorem (`thm_2_1_sscint`), the
minimizer–subgradient interpolation lemma (`lem_2_2_minimizer_subgradient`), its Euclidean ball
reformulation (`lem_2_2_geom_ball`), and shared quadratic subdifferential and norm identities.

## Main declarations

- `Papers.arxiv_2403_05467.thm_2_1_sscint`: Taylor–Hendrickx–Glineur interpolation theorem for
  `Optimization.IsSmoothStronglyConvex`.
- `Papers.arxiv_2403_05467.lem_2_2_minimizer_subgradient`: minimizer–subgradient interpolation
  equivalence via `Optimization.interpolableMinCond`.
- `Papers.arxiv_2403_05467.lem_2_2_geom_ball`: Euclidean ball reformulation of
  `Optimization.interpolableMinCond` for finite `L₀`.
- `Papers.arxiv_2403_05467.erratum_eq_geom_sign_counterexample`: 1D counterexample to the
  misprinted `(xStar - x)` center in `\eqref{eq:geom}`.
- `Papers.arxiv_2403_05467.mem_subdifferential_quadMinFun`,
  `Papers.arxiv_2403_05467.norm_sq_lin_comb`: shared helper lemmas for Sections 3–5.

## Source correspondence

Anchored to `main.tex` (`arXiv:2403.05467`), Section 2
(`\label{Sec.I}`, lines 181–278).

## Formalization Notes

1. In Section 2 (`\eqref{eq:geom}`, line 276), the ball center is printed as
   `\tfrac{L+\mu}{2}(x^\star - x)` instead of `\tfrac{L+\mu}{2}(x - x^\star)`, reversing the sign
   of the center (`erratum_eq_geom_sign_counterexample`).
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators NNReal InnerProductSpace RealInnerProductSpace
open PaperLib.Optimization

namespace Papers.arxiv_2403_05467

/-! ### Shared quadratic subdifferential and inner-product identities -/

section Helpers

/-- Exact subgradient membership for the centered quadratic potential `Optimization.quadMinFun`:
`c • (x - xStar) ∈ ∂(quadMinFun c xStar)(x)` for any `c ≥ 0`. -/
theorem mem_subdifferential_quadMinFun {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {c : ℝ} (hc : 0 ≤ c) (xStar x : H) :
    c • (x - xStar) ∈ TauCeti.subdifferential (innerₗ H) (quadMinFun c xStar) x := by
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun y ↦ ?_⟩
  simp only [quadMinFun_apply, innerₗ_apply_apply, real_inner_comm, ← EReal.coe_add,
    EReal.coe_le_coe_iff, real_inner_smul_left]
  have hid : ‖y - xStar‖ ^ 2 = ‖x - xStar‖ ^ 2 + 2 * ⟪x - xStar, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
    rw [show y - xStar = (y - x) + (x - xStar) by abel, norm_add_sq_real,
      real_inner_comm (y - x) (x - xStar)]
    ring
  rw [hid]
  have hsq : 0 ≤ (c / 2) * ‖y - x‖ ^ 2 := by positivity
  linarith

/-- Squared norm expansion for a two-term linear combination `a • u + b • v`. -/
theorem norm_sq_lin_comb {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b : ℝ) (u v : H) :
    ‖a • u + b • v‖ ^ 2 =
      a ^ 2 * ‖u‖ ^ 2 + 2 * a * b * ⟪u, v⟫_ℝ + b ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow, sq_abs, sq_abs]
  ring

end Helpers

/-! ### Section 2: Preliminaries and Interpolation Conditions -/

section Section2

/-- **Taylor–Hendrickx–Glineur interpolation characterization (`Theorem \ref{sscint}`)**: for
`0 ≤ μ` and `(μ : WithTop ℝ) < L`, a finite family `{(x i, g i, f i)}_{i ∈ s}` is interpolated
by some `φ ∈ Optimization.IsSmoothStronglyConvex μ L` if and only if
`Optimization.thgInterpolable` holds. -/
theorem thm_2_1_sscint
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {s : Finset ι} {μ : ℝ} {L : WithTop ℝ} (hμ : 0 ≤ μ) (hμL : (μ : WithTop ℝ) < L)
    {x g : ι → H} {f : ι → ℝ} :
    (∃ φ : H → EReal, IsSmoothStronglyConvex μ L φ ∧
      ∀ i ∈ s, φ (x i) = (f i : EReal) ∧
        g i ∈ TauCeti.subdifferential (innerₗ H) φ (x i)) ↔
      thgInterpolable s μ L x g f :=
  exists_isSmoothStronglyConvex_interpolant_iff hμ hμL

/-- **Minimizer–subgradient interpolation equivalence (`Lemma \ref{Lem1}`)**: for `0 ≤ μ` and
`(μ : WithTop ℝ) < L`, there exists `φ ∈ Optimization.IsSmoothStronglyConvexMin μ L xStar` with
`g ∈ ∂φ(x)` if and only if `Optimization.interpolableMinCond μ L x xStar g` holds. -/
theorem lem_2_2_minimizer_subgradient
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {μ : ℝ} {L : WithTop ℝ} (hμ : 0 ≤ μ) (hμL : (μ : WithTop ℝ) < L) (x xStar g : H) :
    (∃ φ : H → EReal, IsSmoothStronglyConvexMin μ L xStar φ ∧
      g ∈ TauCeti.subdifferential (innerₗ H) φ x) ↔
      interpolableMinCond μ L x xStar g :=
  exists_isSmoothStronglyConvexMin_mem_subdifferential_iff hμ hμL x xStar g

/-- **Repaired Euclidean ball characterization of minimizer–subgradient interpolation
(`\eqref{eq:geom}`)**: for finite `L₀` with `0 ≤ μ < L₀`,
`Optimization.interpolableMinCond μ (L₀ : WithTop ℝ) x xStar g` holds if and only if
`‖g - ((L₀ + μ) / 2) • (x - xStar)‖ ≤ ((L₀ - μ) / 2) * ‖x - xStar‖`. -/
theorem lem_2_2_geom_ball
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ L₀ : ℝ} (hμ : 0 ≤ μ) (hμL : μ < L₀) (x xStar g : H) :
    interpolableMinCond μ (L₀ : WithTop ℝ) x xStar g ↔
      ‖g - ((L₀ + μ) / 2) • (x - xStar)‖ ≤ ((L₀ - μ) / 2) * ‖x - xStar‖ :=
  interpolableMinCond_coe_iff_ball hμ hμL x xStar g

/-- Counterexample on `EuclideanSpace ℝ (Fin 1)` to the misprinted center
`((L₀ + μ) / 2) • (xStar - x)` in `\eqref{eq:geom}`: for `μ = 1`, `L₀ = 3`, `xStar = 0`,
`x = !₂[1]`, `g = !₂[2]`, the quadratic `Optimization.quadMinFun 2 0` lies in
`Optimization.IsSmoothStronglyConvexMin 1 3 0` and has `g ∈ ∂(quadMinFun 2 0)(x)`, yet
`‖g - ((L₀ + μ) / 2) • (xStar - x)‖ ≤ ((L₀ - μ) / 2) * ‖xStar - x‖` fails. -/
theorem erratum_eq_geom_sign_counterexample :
    let μ : ℝ := 1
    let L₀ : ℝ := 3
    let xStar : EuclideanSpace ℝ (Fin 1) := 0
    let x : EuclideanSpace ℝ (Fin 1) := !₂[1]
    let g : EuclideanSpace ℝ (Fin 1) := !₂[2]
    0 ≤ μ ∧ μ < L₀ ∧
      IsSmoothStronglyConvexMin μ (L₀ : WithTop ℝ) xStar (quadMinFun 2 0) ∧
      g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 1))) (quadMinFun 2 0) x ∧
      ¬ (‖g - ((L₀ + μ) / 2) • (xStar - x)‖ ≤ ((L₀ - μ) / 2) * ‖xStar - x‖) := by
  intro μ L₀ xStar x g
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact (isSmoothStronglyConvexMin_quadMinFun 2 (by norm_num) 0).mono
      (by norm_num) (WithTop.coe_le_coe.mpr (by norm_num))
  · have hg_eq : g = (2 : ℝ) • (x - xStar) := by
      ext i
      fin_cases i
      simp [g, x, xStar]
    rw [hg_eq]
    exact mem_subdifferential_quadMinFun (by norm_num) xStar x
  · have hx_norm : ‖xStar - x‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq]
      simp [xStar, x]
    have hdiff_norm : ‖g - ((L₀ + μ) / 2) • (xStar - x)‖ = 4 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq]
      simp [g, xStar, x, L₀, μ]
      norm_num
    rw [hx_norm, hdiff_norm]
    norm_num [L₀, μ]

end Section2

end Papers.arxiv_2403_05467

end
