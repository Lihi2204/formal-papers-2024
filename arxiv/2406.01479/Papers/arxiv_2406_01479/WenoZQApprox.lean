module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nanyi Zheng, Xiaofeng Cai, Jing-Mei Qiu,
   Jianxian Qiu, "Non-splitting Eulerian-Lagrangian WENO schemes for two-dimensional nonlinear
   convection-diffusion equations", arXiv:2406.01479, https://arxiv.org/abs/2406.01479. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_01479.WenoZQ

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor

/-!
# 2D Taylor Approximation and $q_0$ / $q_k$ Derivative Bounds for WENO-ZQ

Establishes the quantitative $C^3$ and $C^2$ two-dimensional Taylor bounds and cell-average
polynomial approximation estimates for Step 1 (`wenoZQOptPoly`) and Step 2 (`wenoZQDirPoly`)
of the third-order 2D WENO-ZQ reconstruction (`arXiv:2406.01479v1`, Appendix A).

## Main declarations

- 2D Taylor remainder & coefficient helpers: `Papers.arxiv_2406_01479.taylor2Fun`,
  `Papers.arxiv_2406_01479.taylor1Fun`, `Papers.arxiv_2406_01479.taylor2Coeffs`,
  `Papers.arxiv_2406_01479.taylor1Coeffs`, `Papers.arxiv_2406_01479.taylor_2d_deg1_remainder`,
  `Papers.arxiv_2406_01479.taylor_2d_deg2_remainder`,
  `Papers.arxiv_2406_01479.abs_stencilAvg_sub_taylor1_le`,
  `Papers.arxiv_2406_01479.abs_partialDeriv2D_lipschitz_box`,
  `Papers.arxiv_2406_01479.abs_optCoeffs_sub_taylor2Coeffs_le`.
- Step 1 ($P^2$ central quadratic `q_0`) $O(h^3)$ pointwise & derivative bounds:
  `Papers.arxiv_2406_01479.abs_wenoZQOptPoly_sub_le`,
  `Papers.arxiv_2406_01479.abs_partialDeriv2D_one_zero_optPoly_sub_le`,
  `Papers.arxiv_2406_01479.abs_partialDeriv2D_zero_one_optPoly_sub_le`,
  `Papers.arxiv_2406_01479.abs_partialDeriv2D_two_zero_optPoly_sub_le`,
  `Papers.arxiv_2406_01479.abs_partialDeriv2D_one_one_optPoly_sub_le`,
  `Papers.arxiv_2406_01479.abs_partialDeriv2D_zero_two_optPoly_sub_le`.
- See `Papers.arxiv_2406_01479.WenoZQAccuracy` for Step 2 ($q_k$), Step 5 smoothness & weight
  asymptotics, and Remark A.1 third-order accuracy bounds.

## Source correspondence

- `arXiv:2406.01479v1`, Appendix A (`\label{sec:WENO_ZQ_Eulerian}` Steps 1–2 and
  `\label{remark:WENO_ZQ_accuracy}`): quantitative $O(h^3)$ (`q_0`) and $O(h^2)$ (`q_k`) bounds.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set
open NumericalAnalysis.FiniteVolume

namespace Papers.arxiv_2406_01479

/-! ### 1. 2D Coordinate Partial Calculus & Taylor Remainder Lemmas -/

section TwoDimTaylor

private lemma deriv_partial_x {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u) (q : ℝ × ℝ) :
    deriv (fun x ↦ u (x, q.2)) q.1 = fderiv ℝ u q (1, 0) := by
  have hfd := (hu.differentiable (by norm_num) q).hasFDerivAt
  have hline : HasDerivAt (fun x : ℝ ↦ (x, q.2)) (1, 0) q.1 :=
    (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
  exact (hfd.comp_hasDerivAt q.1 hline).deriv

private lemma deriv_partial_y {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u) (q : ℝ × ℝ) :
    deriv (fun y ↦ u (q.1, y)) q.2 = fderiv ℝ u q (0, 1) := by
  have hfd := (hu.differentiable (by norm_num) q).hasFDerivAt
  have hline : HasDerivAt (fun y : ℝ ↦ (q.1, y)) (0, 1) q.2 :=
    (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
  exact (hfd.comp_hasDerivAt q.2 hline).deriv

lemma contDiff_partial_x {u : ℝ × ℝ → ℝ} {n : ℕ} (hu : ContDiff ℝ (n + 1 : ℕ) u) :
    ContDiff ℝ n (partialDeriv2D 1 0 u) := by
  have heq : partialDeriv2D 1 0 u = fun q ↦ fderiv ℝ u q (1, 0) := by
    ext q; rw [partialDeriv2D_def, iteratedDeriv_one]; simp only [iteratedDeriv_zero]
    exact deriv_partial_x (hu.of_le (by exact_mod_cast Nat.le_add_left 1 n)) q
  rw [heq]; exact (hu.fderiv_right (le_refl _)).clm_apply contDiff_const

lemma contDiff_partial_y {u : ℝ × ℝ → ℝ} {n : ℕ} (hu : ContDiff ℝ (n + 1 : ℕ) u) :
    ContDiff ℝ n (partialDeriv2D 0 1 u) := by
  have heq : partialDeriv2D 0 1 u = fun q ↦ fderiv ℝ u q (0, 1) := by
    ext q; rw [partialDeriv2D_def, iteratedDeriv_zero, iteratedDeriv_one]
    exact deriv_partial_y (hu.of_le (by exact_mod_cast Nat.le_add_left 1 n)) q
  rw [heq]; exact (hu.fderiv_right (le_refl _)).clm_apply contDiff_const

private lemma fderiv_clm_eval {g : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ)} {z : ℝ × ℝ}
    (hg : DifferentiableAt ℝ g z) (u v : ℝ × ℝ) :
    fderiv ℝ (fun p ↦ g p u) z v = fderiv ℝ g z v u := by
  let L : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ u
  have hev : HasFDerivAt (fun p ↦ g p u) (L.comp (fderiv ℝ g z)) z :=
    L.hasFDerivAt.comp z hg.hasFDerivAt
  rw [hev.fderiv]; rfl

lemma partialDeriv2D_symm_one_one {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 u) (q : ℝ × ℝ) :
    partialDeriv2D 1 1 u q = partialDeriv2D 0 1 (partialDeriv2D 1 0 u) q := by
  have h1d : DifferentiableAt ℝ (fderiv ℝ u) q :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) q
  have hsym : fderiv ℝ (fderiv ℝ u) q (1, 0) (0, 1) = fderiv ℝ (fderiv ℝ u) q (0, 1) (1, 0) :=
    (hu.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq (1, 0) (0, 1)
  have hL : partialDeriv2D 1 1 u q = fderiv ℝ (fun p ↦ fderiv ℝ u p (0, 1)) q (1, 0) := by
    rw [partialDeriv2D_def, iteratedDeriv_one]
    have h1 : (fun x ↦ iteratedDeriv 1 (fun y ↦ u (x, y)) q.2) =
        fun x ↦ fderiv ℝ u (x, q.2) (0, 1) := by
      ext x; rw [iteratedDeriv_one]; exact deriv_partial_y (hu.of_le (by norm_num)) (x, q.2)
    rw [h1]
    exact deriv_partial_x (hu.fderiv_right (m := 1) (by norm_num) |>.clm_apply contDiff_const) q
  have hR : partialDeriv2D 0 1 (partialDeriv2D 1 0 u) q =
      fderiv ℝ (fun p ↦ fderiv ℝ u p (1, 0)) q (0, 1) := by
    rw [partialDeriv2D_def, iteratedDeriv_zero, iteratedDeriv_one]
    have h1 : (fun y ↦ partialDeriv2D 1 0 u (q.1, y)) =
        fun y ↦ fderiv ℝ u (q.1, y) (1, 0) := by
      ext y; rw [partialDeriv2D_def, iteratedDeriv_one]; simp only [iteratedDeriv_zero]
      exact deriv_partial_x (hu.of_le (by norm_num)) (q.1, y)
    rw [h1]
    exact deriv_partial_y (hu.fderiv_right (m := 1) (by norm_num) |>.clm_apply contDiff_const) q
  rw [hL, hR, fderiv_clm_eval h1d, fderiv_clm_eval h1d, hsym]

lemma partialDeriv2D_line_hasDerivAt {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u) (xi yj dx dy t : ℝ) :
    HasDerivAt (fun s ↦ u (xi + s * dx, yj + s * dy))
      (dx * partialDeriv2D 1 0 u (xi + t * dx, yj + t * dy) +
        dy * partialDeriv2D 0 1 u (xi + t * dx, yj + t * dy)) t := by
  have hfd := (hu.differentiable (by norm_num) (xi + t * dx, yj + t * dy)).hasFDerivAt
  have hline : HasDerivAt (fun s ↦ (xi + s * dx, yj + s * dy)) (dx, dy) t := by
    have hx : HasDerivAt (fun s ↦ xi + s * dx) dx t := by
      simpa using ((hasDerivAt_id t).mul_const dx).const_add xi
    have hy : HasDerivAt (fun s ↦ yj + s * dy) dy t := by
      simpa using ((hasDerivAt_id t).mul_const dy).const_add yj
    exact hx.prodMk hy
  have hcomp := hfd.comp_hasDerivAt t hline
  have h10 : fderiv ℝ u (xi + t * dx, yj + t * dy) (1, 0) =
      partialDeriv2D 1 0 u (xi + t * dx, yj + t * dy) := by
    rw [partialDeriv2D_def, iteratedDeriv_one]; simp only [iteratedDeriv_zero]
    exact (deriv_partial_x hu _).symm
  have h01 : fderiv ℝ u (xi + t * dx, yj + t * dy) (0, 1) =
      partialDeriv2D 0 1 u (xi + t * dx, yj + t * dy) := by
    rw [partialDeriv2D_def, iteratedDeriv_zero, iteratedDeriv_one]
    exact (deriv_partial_y hu _).symm
  have hlin : fderiv ℝ u (xi + t * dx, yj + t * dy) (dx, dy) =
      dx * partialDeriv2D 1 0 u (xi + t * dx, yj + t * dy) +
        dy * partialDeriv2D 0 1 u (xi + t * dx, yj + t * dy) := by
    rw [show (dx, dy) = dx • (1, 0) + dy • (0, 1) by ext <;> simp, map_add, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, h10, h01]
  rw [hlin] at hcomp; exact hcomp

lemma partialDeriv2D_20_eq {u : ℝ × ℝ → ℝ} (q : ℝ × ℝ) :
    partialDeriv2D 2 0 u q = partialDeriv2D 1 0 (partialDeriv2D 1 0 u) q := by
  simp only [partialDeriv2D_def, iteratedDeriv_zero, iteratedDeriv_succ]

lemma partialDeriv2D_02_eq {u : ℝ × ℝ → ℝ} (q : ℝ × ℝ) :
    partialDeriv2D 0 2 u q = partialDeriv2D 0 1 (partialDeriv2D 0 1 u) q := by
  simp only [partialDeriv2D_def, iteratedDeriv_zero, iteratedDeriv_succ]

lemma partialDeriv2D_30_eq {u : ℝ × ℝ → ℝ} (q : ℝ × ℝ) :
    partialDeriv2D 3 0 u q = partialDeriv2D 1 0 (partialDeriv2D 2 0 u) q := by
  simp only [partialDeriv2D_def, iteratedDeriv_zero, iteratedDeriv_succ]

lemma partialDeriv2D_03_eq {u : ℝ × ℝ → ℝ} (q : ℝ × ℝ) :
    partialDeriv2D 0 3 u q = partialDeriv2D 0 1 (partialDeriv2D 0 2 u) q := by
  simp only [partialDeriv2D_def, iteratedDeriv_zero, iteratedDeriv_succ]

lemma partialDeriv2D_21_eq {u : ℝ × ℝ → ℝ} (q : ℝ × ℝ) :
    partialDeriv2D 2 1 u q = partialDeriv2D 1 0 (partialDeriv2D 1 1 u) q := by
  simp only [partialDeriv2D_def, iteratedDeriv_zero, iteratedDeriv_succ]

lemma partialDeriv2D_12_eq {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 3 u) (q : ℝ × ℝ) :
    partialDeriv2D 1 2 u q = partialDeriv2D 0 1 (partialDeriv2D 1 1 u) q := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have h01_10 : ∀ p : ℝ × ℝ, partialDeriv2D 1 1 u p = partialDeriv2D 0 1 (partialDeriv2D 1 0 u) p :=
    fun p ↦ partialDeriv2D_symm_one_one hu2 p
  have hR : partialDeriv2D 0 1 (partialDeriv2D 1 1 u) q =
      partialDeriv2D 0 2 (partialDeriv2D 1 0 u) q := by
    rw [partialDeriv2D_02_eq]
    simp only [partialDeriv2D_def, iteratedDeriv_zero, iteratedDeriv_one]
    congr 1; ext y
    have hy := h01_10 (q.1, y)
    simp only [partialDeriv2D_def, iteratedDeriv_zero, iteratedDeriv_one] at hy
    exact hy
  rw [hR]
  have h2y : ∀ x : ℝ, iteratedDeriv 2 (fun y ↦ u (x, y)) q.2 =
      fderiv ℝ (fun p ↦ fderiv ℝ u p (0, 1)) (x, q.2) (0, 1) := by
    intro x
    have h1d : deriv (fun y ↦ u (x, y)) = fun y ↦ fderiv ℝ u (x, y) (0, 1) :=
      funext fun y ↦ deriv_partial_y (hu.of_le (by norm_num)) (x, y)
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1d]
    exact deriv_partial_y ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)
      (x, q.2)
  have hL : partialDeriv2D 1 2 u q =
      fderiv ℝ (fun p ↦ fderiv ℝ (fun r ↦ fderiv ℝ u r (0, 1)) p (0, 1)) q (1, 0) := by
    rw [partialDeriv2D_def, iteratedDeriv_one]; simp_rw [h2y]
    have hf2 : ContDiff ℝ 2 (fun p ↦ fderiv ℝ u p (0, 1)) :=
      (hu.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
    exact deriv_partial_x ((hf2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const) q
  have hR' : partialDeriv2D 0 2 (partialDeriv2D 1 0 u) q =
      fderiv ℝ (fun p ↦ fderiv ℝ (fun r ↦ fderiv ℝ u r (1, 0)) p (0, 1)) q (0, 1) := by
    rw [partialDeriv2D_def, iteratedDeriv_zero, iteratedDeriv_succ, iteratedDeriv_one]
    have hcd2 : ContDiff ℝ 2 (fun r ↦ fderiv ℝ u r (1, 0)) :=
      (hu.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
    have h1x : (fun y ↦ partialDeriv2D 1 0 u (q.1, y)) = fun y ↦ fderiv ℝ u (q.1, y) (1, 0) :=
      funext fun y ↦ by
        rw [partialDeriv2D_def, iteratedDeriv_one]; simp only [iteratedDeriv_zero]
        exact deriv_partial_x (hu.of_le (by norm_num)) (q.1, y)
    have h2y' : deriv (fun y ↦ partialDeriv2D 1 0 u (q.1, y)) =
        fun y ↦ fderiv ℝ (fun r ↦ fderiv ℝ u r (1, 0)) (q.1, y) (0, 1) := by
      ext y; rw [h1x]; exact deriv_partial_y (hcd2.of_le (by norm_num)) (q.1, y)
    rw [h2y']
    exact deriv_partial_y ((hcd2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const) q
  have hS1 : (fun r : ℝ × ℝ ↦ fderiv ℝ (fun p ↦ fderiv ℝ u p (1, 0)) r (0, 1)) =
      fun r ↦ fderiv ℝ (fun p ↦ fderiv ℝ u p (0, 1)) r (1, 0) := by
    ext r
    have h1d : DifferentiableAt ℝ (fderiv ℝ u) r :=
      (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) r
    rw [fderiv_clm_eval h1d, fderiv_clm_eval h1d]
    exact ((hu2.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq (1, 0) (0, 1)).symm
  have hcd2 : ContDiff ℝ 2 (fun r ↦ fderiv ℝ u r (0, 1)) :=
    (hu.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have h1d2 : DifferentiableAt ℝ (fderiv ℝ (fun r ↦ fderiv ℝ u r (0, 1))) q :=
    (hcd2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) q
  rw [hL, hR', hS1, fderiv_clm_eval h1d2, fderiv_clm_eval h1d2,
    (hcd2.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq (1, 0) (0, 1)]

lemma partialDeriv2D_21_eq_01 {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 3 u) (q : ℝ × ℝ) :
    partialDeriv2D 2 1 u q = partialDeriv2D 0 1 (partialDeriv2D 2 0 u) q := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have h10_cd : ContDiff ℝ 2 (partialDeriv2D 1 0 u) := contDiff_partial_x (n := 2) hu
  have h11 : partialDeriv2D 1 0 (partialDeriv2D 1 1 u) q =
      partialDeriv2D 1 1 (partialDeriv2D 1 0 u) q := by
    simp only [partialDeriv2D_def, iteratedDeriv_zero, iteratedDeriv_one]
    congr 1; ext x
    have hs := partialDeriv2D_symm_one_one hu2 (x, q.2)
    simp only [partialDeriv2D_def, iteratedDeriv_zero, iteratedDeriv_one] at hs
    exact hs
  have h20 : partialDeriv2D 0 1 (partialDeriv2D 2 0 u) q =
      partialDeriv2D 0 1 (partialDeriv2D 1 0 (partialDeriv2D 1 0 u)) q := by
    simp only [partialDeriv2D_def, iteratedDeriv_zero, iteratedDeriv_succ]
  rw [partialDeriv2D_21_eq q, h11, h20]
  exact partialDeriv2D_symm_one_one h10_cd q

/-- Second-order Taylor polynomial of `u` centered at `(xi, yj)`. -/
noncomputable def taylor2Fun (u : ℝ × ℝ → ℝ) (xi yj : ℝ) (z : ℝ × ℝ) : ℝ :=
  u (xi, yj) + partialDeriv2D 1 0 u (xi, yj) * (z.1 - xi) +
    partialDeriv2D 0 1 u (xi, yj) * (z.2 - yj) +
    (partialDeriv2D 2 0 u (xi, yj) / 2) * (z.1 - xi) ^ 2 +
    partialDeriv2D 1 1 u (xi, yj) * (z.1 - xi) * (z.2 - yj) +
    (partialDeriv2D 0 2 u (xi, yj) / 2) * (z.2 - yj) ^ 2

/-- First-order Taylor polynomial of `u` centered at `(xi, yj)`. -/
noncomputable def taylor1Fun (u : ℝ × ℝ → ℝ) (xi yj : ℝ) (z : ℝ × ℝ) : ℝ :=
  u (xi, yj) + partialDeriv2D 1 0 u (xi, yj) * (z.1 - xi) +
    partialDeriv2D 0 1 u (xi, yj) * (z.2 - yj)

/-- Quantitative 2D first-order Taylor remainder bound on rectangles. -/
theorem taylor_2d_deg1_remainder {u : ℝ × ℝ → ℝ} {xi yj R_x R_y M₂ : ℝ}
    (_hM₂ : 0 ≤ M₂) (hu : ContDiff ℝ 2 u)
    (hder2 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 2 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ R_x → |q.2 - yj| ≤ R_y → |partialDeriv2D l₁ l₂ u q| ≤ M₂)
    {q : ℝ × ℝ} (hqx : |q.1 - xi| ≤ R_x) (hqy : |q.2 - yj| ≤ R_y) :
    |u q - taylor1Fun u xi yj q| ≤ M₂ * (|q.1 - xi| + |q.2 - yj|) ^ 2 / 2 := by
  let dx_q := q.1 - xi; let dy_q := q.2 - yj
  let g : ℝ → ℝ := fun t ↦ u (xi + t * dx_q, yj + t * dy_q)
  let g₁ : ℝ → ℝ := fun t ↦
    dx_q * partialDeriv2D 1 0 u (xi + t * dx_q, yj + t * dy_q) +
      dy_q * partialDeriv2D 0 1 u (xi + t * dx_q, yj + t * dy_q)
  let g₂ : ℝ → ℝ := fun t ↦
    dx_q ^ 2 * partialDeriv2D 2 0 u (xi + t * dx_q, yj + t * dy_q) +
      2 * dx_q * dy_q * partialDeriv2D 1 1 u (xi + t * dx_q, yj + t * dy_q) +
      dy_q ^ 2 * partialDeriv2D 0 2 u (xi + t * dx_q, yj + t * dy_q)
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have h10_cd : ContDiff ℝ 1 (partialDeriv2D 1 0 u) := contDiff_partial_x (n := 1) hu
  have h01_cd : ContDiff ℝ 1 (partialDeriv2D 0 1 u) := contDiff_partial_y (n := 1) hu
  have hg_cd : ContDiff ℝ 2 g :=
    hu.comp₂ (contDiff_const.add (contDiff_id.mul contDiff_const))
      (contDiff_const.add (contDiff_id.mul contDiff_const))
  have hg_deriv : deriv g = g₁ := funext fun t ↦
    (partialDeriv2D_line_hasDerivAt hu1 xi yj dx_q dy_q t).deriv
  have hg₁_deriv : ∀ t : ℝ, HasDerivAt g₁ (g₂ t) t := fun t ↦ by
    have ha := (partialDeriv2D_line_hasDerivAt h10_cd xi yj dx_q dy_q t).const_mul dx_q
    have hb := (partialDeriv2D_line_hasDerivAt h01_cd xi yj dx_q dy_q t).const_mul dy_q
    convert ha.add hb using 1
    rw [← partialDeriv2D_20_eq, ← partialDeriv2D_symm_one_one hu, ← partialDeriv2D_02_eq]
    have h1001 : partialDeriv2D 1 0 (partialDeriv2D 0 1 u) (xi + t * dx_q, yj + t * dy_q) =
        partialDeriv2D 1 1 u (xi + t * dx_q, yj + t * dy_q) := by
      simp only [partialDeriv2D_def, iteratedDeriv_zero, iteratedDeriv_one]
    rw [h1001]; simp only [g₂]; ring
  have hdiff_on : DifferentiableOn ℝ (iteratedDerivWithin 1 g (uIcc 0 1)) (uIoo 0 1) := by
    rw [uIcc_of_le zero_le_one, uIoo_of_le zero_le_one]
    exact (hg_cd.contDiffOn.differentiableOn_iteratedDerivWithin (by norm_num)
      (uniqueDiffOn_Icc zero_lt_one)).mono Ioo_subset_Icc_self
  obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange (f := g) (x := 1) (x₀ := 0) (n := 1)
    zero_ne_one (hg_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffOn hdiff_on
  have htay : taylorWithinEval g 1 (uIcc 0 1) 0 1 = taylor1Fun u xi yj q := by
    rw [uIcc_of_le zero_le_one, taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
    have hd0 : iteratedDerivWithin 0 g (Icc 0 1) 0 = g 0 := by simp
    have hd1 : iteratedDerivWithin 1 g (Icc 0 1) 0 = g₁ 0 := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        (hg_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt (by simp),
        iteratedDeriv_one, hg_deriv]
    rw [hd0, hd1]; simp [g, g₁, taylor1Fun, dx_q, dy_q]; ring
  rw [uIoo_of_le zero_le_one] at hξ
  rw [show g 1 = u q from by simp [g, dx_q, dy_q], htay, uIcc_of_le zero_le_one,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      hg_cd.contDiffAt (Ioo_subset_Icc_self hξ),
    iteratedDeriv_succ, iteratedDeriv_one, hg_deriv, (hg₁_deriv ξ).deriv] at hrem
  have htx : |xi + ξ * dx_q - xi| ≤ R_x := by
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hξ.1.le]
    exact (mul_le_of_le_one_left (abs_nonneg _) hξ.2.le).trans hqx
  have hty : |yj + ξ * dy_q - yj| ≤ R_y := by
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hξ.1.le]
    exact (mul_le_of_le_one_left (abs_nonneg _) hξ.2.le).trans hqy
  have h20 := hder2 2 0 rfl (xi + ξ * dx_q, yj + ξ * dy_q) htx hty
  have h11 := hder2 1 1 rfl (xi + ξ * dx_q, yj + ξ * dy_q) htx hty
  have h02 := hder2 0 2 rfl (xi + ξ * dx_q, yj + ξ * dy_q) htx hty
  have hg2_bd : |g₂ ξ| ≤ M₂ * (|dx_q| + |dy_q|) ^ 2 := by
    calc
      |g₂ ξ| ≤ |dx_q ^ 2 * partialDeriv2D 2 0 u (xi + ξ * dx_q, yj + ξ * dy_q) +
          2 * dx_q * dy_q * partialDeriv2D 1 1 u (xi + ξ * dx_q, yj + ξ * dy_q)| +
          |dy_q ^ 2 * partialDeriv2D 0 2 u (xi + ξ * dx_q, yj + ξ * dy_q)| := abs_add_le _ _
      _ ≤ |dx_q ^ 2 * partialDeriv2D 2 0 u (xi + ξ * dx_q, yj + ξ * dy_q)| +
          |2 * dx_q * dy_q * partialDeriv2D 1 1 u (xi + ξ * dx_q, yj + ξ * dy_q)| +
          |dy_q ^ 2 * partialDeriv2D 0 2 u (xi + ξ * dx_q, yj + ξ * dy_q)| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ |dx_q| ^ 2 * M₂ + 2 * |dx_q| * |dy_q| * M₂ + |dy_q| ^ 2 * M₂ := by
          simp only [abs_mul, abs_pow, Nat.abs_ofNat]; gcongr
      _ = M₂ * (|dx_q| + |dy_q|) ^ 2 := by ring
  have hrem' : |u q - taylor1Fun u xi yj q| = |g₂ ξ| / 2 := by
    rw [hrem, sub_zero, one_pow, mul_one,
      show ((Nat.factorial (1 + 1) : ℕ) : ℝ) = 2 by norm_num [Nat.factorial], abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hrem']
  exact (div_le_div_of_nonneg_right hg2_bd (by norm_num)).trans_eq (by simp [dx_q, dy_q])

/-- Quantitative 2D second-order Taylor remainder bound on rectangles. -/
theorem taylor_2d_deg2_remainder {u : ℝ × ℝ → ℝ} {xi yj R_x R_y M₃ : ℝ}
    (_hM₃ : 0 ≤ M₃) (hu : ContDiff ℝ 3 u)
    (hder3 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 3 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ R_x → |q.2 - yj| ≤ R_y → |partialDeriv2D l₁ l₂ u q| ≤ M₃)
    {q : ℝ × ℝ} (hqx : |q.1 - xi| ≤ R_x) (hqy : |q.2 - yj| ≤ R_y) :
    |u q - taylor2Fun u xi yj q| ≤ M₃ * (|q.1 - xi| + |q.2 - yj|) ^ 3 / 6 := by
  let dx_q := q.1 - xi; let dy_q := q.2 - yj
  let g : ℝ → ℝ := fun t ↦ u (xi + t * dx_q, yj + t * dy_q)
  let g₁ : ℝ → ℝ := fun t ↦
    dx_q * partialDeriv2D 1 0 u (xi + t * dx_q, yj + t * dy_q) +
      dy_q * partialDeriv2D 0 1 u (xi + t * dx_q, yj + t * dy_q)
  let g₂ : ℝ → ℝ := fun t ↦
    dx_q ^ 2 * partialDeriv2D 2 0 u (xi + t * dx_q, yj + t * dy_q) +
      2 * dx_q * dy_q * partialDeriv2D 1 1 u (xi + t * dx_q, yj + t * dy_q) +
      dy_q ^ 2 * partialDeriv2D 0 2 u (xi + t * dx_q, yj + t * dy_q)
  let g₃ : ℝ → ℝ := fun t ↦
    dx_q ^ 3 * partialDeriv2D 3 0 u (xi + t * dx_q, yj + t * dy_q) +
      3 * dx_q ^ 2 * dy_q * partialDeriv2D 2 1 u (xi + t * dx_q, yj + t * dy_q) +
      3 * dx_q * dy_q ^ 2 * partialDeriv2D 1 2 u (xi + t * dx_q, yj + t * dy_q) +
      dy_q ^ 3 * partialDeriv2D 0 3 u (xi + t * dx_q, yj + t * dy_q)
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have h10_cd : ContDiff ℝ 2 (partialDeriv2D 1 0 u) := contDiff_partial_x (n := 2) hu
  have h01_cd : ContDiff ℝ 2 (partialDeriv2D 0 1 u) := contDiff_partial_y (n := 2) hu
  have h20_cd : ContDiff ℝ 1 (partialDeriv2D 2 0 u) := by
    rw [show partialDeriv2D 2 0 u = partialDeriv2D 1 0 (partialDeriv2D 1 0 u) from
      funext fun z ↦ partialDeriv2D_20_eq z]
    exact contDiff_partial_x (n := 1) h10_cd
  have h11_cd : ContDiff ℝ 1 (partialDeriv2D 1 1 u) := by
    rw [show partialDeriv2D 1 1 u = partialDeriv2D 0 1 (partialDeriv2D 1 0 u) from
      funext fun z ↦ partialDeriv2D_symm_one_one hu2 z]
    exact contDiff_partial_y (n := 1) h10_cd
  have h02_cd : ContDiff ℝ 1 (partialDeriv2D 0 2 u) := by
    rw [show partialDeriv2D 0 2 u = partialDeriv2D 0 1 (partialDeriv2D 0 1 u) from
      funext fun z ↦ partialDeriv2D_02_eq z]
    exact contDiff_partial_y (n := 1) h01_cd
  have hg_cd : ContDiff ℝ 3 g :=
    hu.comp₂ (contDiff_const.add (contDiff_id.mul contDiff_const))
      (contDiff_const.add (contDiff_id.mul contDiff_const))
  have hg_deriv : deriv g = g₁ := funext fun t ↦
    (partialDeriv2D_line_hasDerivAt hu1 xi yj dx_q dy_q t).deriv
  have hg₁_deriv : deriv g₁ = g₂ := funext fun t ↦ by
    have ha := (partialDeriv2D_line_hasDerivAt (h10_cd.of_le (by norm_num))
      xi yj dx_q dy_q t).const_mul dx_q
    have hb := (partialDeriv2D_line_hasDerivAt (h01_cd.of_le (by norm_num))
      xi yj dx_q dy_q t).const_mul dy_q
    have hsum := ha.add hb
    have hsum_eq :
        dx_q * (dx_q * partialDeriv2D 1 0 (partialDeriv2D 1 0 u) (xi + t * dx_q, yj + t * dy_q) +
            dy_q * partialDeriv2D 0 1 (partialDeriv2D 1 0 u) (xi + t * dx_q, yj + t * dy_q)) +
          dy_q * (dx_q * partialDeriv2D 1 0 (partialDeriv2D 0 1 u) (xi + t * dx_q, yj + t * dy_q) +
            dy_q * partialDeriv2D 0 1 (partialDeriv2D 0 1 u) (xi + t * dx_q, yj + t * dy_q)) =
        g₂ t := by
      rw [← partialDeriv2D_20_eq, ← partialDeriv2D_symm_one_one hu2, ← partialDeriv2D_02_eq]
      have h1001 : partialDeriv2D 1 0 (partialDeriv2D 0 1 u) (xi + t * dx_q, yj + t * dy_q) =
          partialDeriv2D 1 1 u (xi + t * dx_q, yj + t * dy_q) := by
        simp only [partialDeriv2D_def, iteratedDeriv_zero, iteratedDeriv_one]
      rw [h1001]; simp only [g₂]; ring
    rw [← hsum_eq]; exact hsum.deriv
  have hg₂_deriv : ∀ t : ℝ, HasDerivAt g₂ (g₃ t) t := fun t ↦ by
    have ha := (partialDeriv2D_line_hasDerivAt h20_cd xi yj dx_q dy_q t).const_mul (dx_q ^ 2)
    have hb := (partialDeriv2D_line_hasDerivAt h11_cd xi yj dx_q dy_q t).const_mul (2 * dx_q * dy_q)
    have hc := (partialDeriv2D_line_hasDerivAt h02_cd xi yj dx_q dy_q t).const_mul (dy_q ^ 2)
    convert (ha.add hb).add hc using 1
    rw [← partialDeriv2D_30_eq, ← partialDeriv2D_21_eq, ← partialDeriv2D_12_eq hu,
      ← partialDeriv2D_03_eq, ← partialDeriv2D_21_eq_01 hu]
    have h1002 : partialDeriv2D 1 0 (partialDeriv2D 0 2 u) (xi + t * dx_q, yj + t * dy_q) =
        partialDeriv2D 1 2 u (xi + t * dx_q, yj + t * dy_q) := by
      simp only [partialDeriv2D_def, iteratedDeriv_zero, iteratedDeriv_one]
    rw [h1002]; ring
  have hdiff_on : DifferentiableOn ℝ (iteratedDerivWithin 2 g (uIcc 0 1)) (uIoo 0 1) := by
    rw [uIcc_of_le zero_le_one, uIoo_of_le zero_le_one]
    exact (hg_cd.contDiffOn.differentiableOn_iteratedDerivWithin (by norm_num)
      (uniqueDiffOn_Icc zero_lt_one)).mono Ioo_subset_Icc_self
  obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange (f := g) (x := 1) (x₀ := 0) (n := 2)
    zero_ne_one (hg_cd.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).contDiffOn hdiff_on
  have htay : taylorWithinEval g 2 (uIcc 0 1) 0 1 = taylor2Fun u xi yj q := by
    rw [uIcc_of_le zero_le_one, taylor_within_apply, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    have hd0 : iteratedDerivWithin 0 g (Icc 0 1) 0 = g 0 := by simp
    have hd1 : iteratedDerivWithin 1 g (Icc 0 1) 0 = g₁ 0 := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        (hg_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).contDiffAt (by simp),
        iteratedDeriv_one, hg_deriv]
    have hd2 : iteratedDerivWithin 2 g (Icc 0 1) 0 = g₂ 0 := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        (hg_cd.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt (by simp),
        iteratedDeriv_succ, iteratedDeriv_one, hg_deriv, hg₁_deriv]
    rw [hd0, hd1, hd2]
    simp only [g, g₁, g₂, taylor2Fun, zero_mul, add_zero, sub_zero, one_pow, Nat.factorial,
      mul_one, smul_eq_mul, dx_q, dy_q]
    ring
  rw [uIoo_of_le zero_le_one] at hξ
  rw [show g 1 = u q from by simp [g, dx_q, dy_q], htay, uIcc_of_le zero_le_one,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      hg_cd.contDiffAt (Ioo_subset_Icc_self hξ),
    iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hg_deriv, hg₁_deriv,
    (hg₂_deriv ξ).deriv] at hrem
  have htx : |xi + ξ * dx_q - xi| ≤ R_x := by
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hξ.1.le]
    exact (mul_le_of_le_one_left (abs_nonneg _) hξ.2.le).trans hqx
  have hty : |yj + ξ * dy_q - yj| ≤ R_y := by
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hξ.1.le]
    exact (mul_le_of_le_one_left (abs_nonneg _) hξ.2.le).trans hqy
  have h30 := hder3 3 0 rfl (xi + ξ * dx_q, yj + ξ * dy_q) htx hty
  have h21 := hder3 2 1 rfl (xi + ξ * dx_q, yj + ξ * dy_q) htx hty
  have h12 := hder3 1 2 rfl (xi + ξ * dx_q, yj + ξ * dy_q) htx hty
  have h03 := hder3 0 3 rfl (xi + ξ * dx_q, yj + ξ * dy_q) htx hty
  have hg3_bd : |g₃ ξ| ≤ M₃ * (|dx_q| + |dy_q|) ^ 3 := by
    calc
      |g₃ ξ| ≤ |dx_q ^ 3 * partialDeriv2D 3 0 u (xi + ξ * dx_q, yj + ξ * dy_q) +
          3 * dx_q ^ 2 * dy_q * partialDeriv2D 2 1 u (xi + ξ * dx_q, yj + ξ * dy_q) +
          3 * dx_q * dy_q ^ 2 * partialDeriv2D 1 2 u (xi + ξ * dx_q, yj + ξ * dy_q)| +
          |dy_q ^ 3 * partialDeriv2D 0 3 u (xi + ξ * dx_q, yj + ξ * dy_q)| := abs_add_le _ _
      _ ≤ (|dx_q ^ 3 * partialDeriv2D 3 0 u (xi + ξ * dx_q, yj + ξ * dy_q)| +
          |3 * dx_q ^ 2 * dy_q * partialDeriv2D 2 1 u (xi + ξ * dx_q, yj + ξ * dy_q)| +
          |3 * dx_q * dy_q ^ 2 * partialDeriv2D 1 2 u (xi + ξ * dx_q, yj + ξ * dy_q)|) +
          |dy_q ^ 3 * partialDeriv2D 0 3 u (xi + ξ * dx_q, yj + ξ * dy_q)| :=
          add_le_add
            ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl
      _ ≤ |dx_q| ^ 3 * M₃ + 3 * |dx_q| ^ 2 * |dy_q| * M₃ +
          3 * |dx_q| * |dy_q| ^ 2 * M₃ + |dy_q| ^ 3 * M₃ := by
          simp only [abs_mul, abs_pow, Nat.abs_ofNat]; gcongr
      _ = M₃ * (|dx_q| + |dy_q|) ^ 3 := by ring
  have hrem' : |u q - taylor2Fun u xi yj q| = |g₃ ξ| / 6 := by
    rw [hrem, sub_zero, one_pow, mul_one,
      show ((Nat.factorial (2 + 1) : ℕ) : ℝ) = 6 by norm_num [Nat.factorial], abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  rw [hrem']
  exact (div_le_div_of_nonneg_right hg3_bd (by norm_num)).trans_eq (by simp [dx_q, dy_q])

end TwoDimTaylor

/-! ### 2. Quantitative Step 1 ($q_0$) and Step 2 ($q_k$) Approximation & Derivative Bounds -/

section PolynomialErrorBounds

/-- Local orthogonal basis coefficients of `taylor2Fun u xi yj`. -/
noncomputable def taylor2Coeffs (u : ℝ × ℝ → ℝ) (xi yj dx dy : ℝ) : Fin 6 → ℝ :=
  ![u (xi, yj) + (dx ^ 2 * partialDeriv2D 2 0 u (xi, yj) +
        dy ^ 2 * partialDeriv2D 0 2 u (xi, yj)) / 24,
    dx * partialDeriv2D 1 0 u (xi, yj),
    dy * partialDeriv2D 0 1 u (xi, yj),
    (dx ^ 2 / 2) * partialDeriv2D 2 0 u (xi, yj),
    dx * dy * partialDeriv2D 1 1 u (xi, yj),
    (dy ^ 2 / 2) * partialDeriv2D 0 2 u (xi, yj)]

/-- Local orthogonal basis coefficients of `taylor1Fun u xi yj`. -/
noncomputable def taylor1Coeffs (u : ℝ × ℝ → ℝ) (xi yj dx dy : ℝ) : Fin 6 → ℝ :=
  ![u (xi, yj), dx * partialDeriv2D 1 0 u (xi, yj), dy * partialDeriv2D 0 1 u (xi, yj), 0, 0, 0]

lemma taylor2Coeffs_def (u : ℝ × ℝ → ℝ) (xi yj dx dy : ℝ) :
    taylor2Coeffs u xi yj dx dy =
      ![u (xi, yj) + (dx ^ 2 * partialDeriv2D 2 0 u (xi, yj) +
            dy ^ 2 * partialDeriv2D 0 2 u (xi, yj)) / 24,
        dx * partialDeriv2D 1 0 u (xi, yj),
        dy * partialDeriv2D 0 1 u (xi, yj),
        (dx ^ 2 / 2) * partialDeriv2D 2 0 u (xi, yj),
        dx * dy * partialDeriv2D 1 1 u (xi, yj),
        (dy ^ 2 / 2) * partialDeriv2D 0 2 u (xi, yj)] := rfl

lemma taylor1Coeffs_def (u : ℝ × ℝ → ℝ) (xi yj dx dy : ℝ) :
    taylor1Coeffs u xi yj dx dy =
      ![u (xi, yj), dx * partialDeriv2D 1 0 u (xi, yj),
        dy * partialDeriv2D 0 1 u (xi, yj), 0, 0, 0] := rfl

@[simp, grind =] lemma taylor2Coeffs_one (u : ℝ × ℝ → ℝ) (xi yj dx dy : ℝ) :
    taylor2Coeffs u xi yj dx dy 1 = dx * partialDeriv2D 1 0 u (xi, yj) := rfl
@[simp, grind =] lemma taylor2Coeffs_two (u : ℝ × ℝ → ℝ) (xi yj dx dy : ℝ) :
    taylor2Coeffs u xi yj dx dy 2 = dy * partialDeriv2D 0 1 u (xi, yj) := rfl
@[simp, grind =] lemma taylor2Coeffs_three (u : ℝ × ℝ → ℝ) (xi yj dx dy : ℝ) :
    taylor2Coeffs u xi yj dx dy 3 = (dx ^ 2 / 2) * partialDeriv2D 2 0 u (xi, yj) := rfl
@[simp, grind =] lemma taylor2Coeffs_four (u : ℝ × ℝ → ℝ) (xi yj dx dy : ℝ) :
    taylor2Coeffs u xi yj dx dy 4 = dx * dy * partialDeriv2D 1 1 u (xi, yj) := rfl
@[simp, grind =] lemma taylor2Coeffs_five (u : ℝ × ℝ → ℝ) (xi yj dx dy : ℝ) :
    taylor2Coeffs u xi yj dx dy 5 = (dy ^ 2 / 2) * partialDeriv2D 0 2 u (xi, yj) := rfl

@[simp, grind =] lemma taylor1Coeffs_zero (u : ℝ × ℝ → ℝ) (xi yj dx dy : ℝ) :
    taylor1Coeffs u xi yj dx dy 0 = u (xi, yj) := rfl
@[simp, grind =] lemma taylor1Coeffs_one (u : ℝ × ℝ → ℝ) (xi yj dx dy : ℝ) :
    taylor1Coeffs u xi yj dx dy 1 = dx * partialDeriv2D 1 0 u (xi, yj) := rfl
@[simp, grind =] lemma taylor1Coeffs_two (u : ℝ × ℝ → ℝ) (xi yj dx dy : ℝ) :
    taylor1Coeffs u xi yj dx dy 2 = dy * partialDeriv2D 0 1 u (xi, yj) := rfl
@[simp, grind =] lemma taylor1Coeffs_three (u : ℝ × ℝ → ℝ) (xi yj dx dy : ℝ) :
    taylor1Coeffs u xi yj dx dy 3 = 0 := rfl
@[simp, grind =] lemma taylor1Coeffs_four (u : ℝ × ℝ → ℝ) (xi yj dx dy : ℝ) :
    taylor1Coeffs u xi yj dx dy 4 = 0 := rfl
@[simp, grind =] lemma taylor1Coeffs_five (u : ℝ × ℝ → ℝ) (xi yj dx dy : ℝ) :
    taylor1Coeffs u xi yj dx dy 5 = 0 := rfl

lemma taylor2Poly_eq (u : ℝ × ℝ → ℝ) (xi yj : ℝ) {dx dy : ℝ} (hdx : dx ≠ 0)
    (hdy : dy ≠ 0) (z : ℝ × ℝ) :
    wenoZQPolyEval xi yj dx dy (taylor2Coeffs u xi yj dx dy) z = taylor2Fun u xi yj z := by
  simp only [wenoZQPolyEval_def, Fin.sum_univ_six, wenoZQBasis_zero, wenoZQBasis_one,
    wenoZQBasis_two, wenoZQBasis_three, wenoZQBasis_four, wenoZQBasis_five,
    taylor2Coeffs_def, taylor2Fun, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hdx, hdy]; ring

lemma taylor1Poly_eq (u : ℝ × ℝ → ℝ) (xi yj : ℝ) {dx dy : ℝ} (hdx : dx ≠ 0)
    (hdy : dy ≠ 0) (z : ℝ × ℝ) :
    wenoZQPolyEval xi yj dx dy (taylor1Coeffs u xi yj dx dy) z = taylor1Fun u xi yj z := by
  simp only [wenoZQPolyEval_def, Fin.sum_univ_six, wenoZQBasis_zero, wenoZQBasis_one,
    wenoZQBasis_two, wenoZQBasis_three, wenoZQBasis_four, wenoZQBasis_five,
    taylor1Coeffs_def, taylor1Fun, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hdx, hdy]; ring

private lemma abs_stencilAvg_sub_taylor2_le {u : ℝ × ℝ → ℝ} (xi yj : ℝ) {dx dy M₃ : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hM₃ : 0 ≤ M₃) (hu : ContDiff ℝ 3 u)
    (hder3 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 3 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ 3 / 2 * dx → |q.2 - yj| ≤ 3 / 2 * dy → |partialDeriv2D l₁ l₂ u q| ≤ M₃)
    (s : Fin 9) :
    |wenoZQStencilAvg xi yj dx dy u s -
        wenoZQStencilAvg xi yj dx dy
          (wenoZQPolyEval xi yj dx dy (taylor2Coeffs u xi yj dx dy)) s| ≤
      (9 / 16) * M₃ * (dx + dy) ^ 3 := by
  let T₂ := wenoZQPolyEval xi yj dx dy (taylor2Coeffs u xi yj dx dy)
  let cx := xi + (wenoZQStencilOffset s).1 * dx
  let cy := yj + (wenoZQStencilOffset s).2 * dy
  have hcomp : IsCompact (eulerianCellCenterRect cx cy dx dy) := isCompact_Icc.prod isCompact_Icc
  have hcont_u : ContinuousOn u (eulerianCellCenterRect cx cy dx dy) := hu.continuous.continuousOn
  have hcont_T : ContinuousOn T₂ (eulerianCellCenterRect cx cy dx dy) := by
    have hpol : T₂ = fun z ↦
        u (xi, yj) + partialDeriv2D 1 0 u (xi, yj) * (z.1 - xi) +
          partialDeriv2D 0 1 u (xi, yj) * (z.2 - yj) +
          (partialDeriv2D 2 0 u (xi, yj) / 2) * (z.1 - xi) ^ 2 +
          partialDeriv2D 1 1 u (xi, yj) * (z.1 - xi) * (z.2 - yj) +
          (partialDeriv2D 0 2 u (xi, yj) / 2) * (z.2 - yj) ^ 2 :=
      funext (taylor2Poly_eq u xi yj hdx.ne' hdy.ne')
    rw [hpol]; fun_prop
  rw [wenoZQStencilAvg_def, wenoZQStencilAvg_def,
    ← rectCellAvg_sub (hcont_u.integrableOn_compact hcomp) (hcont_T.integrableOn_compact hcomp)]
  refine abs_rectCellAvg_le cx cy hdx hdy (hcont_u.sub hcont_T) fun p hp ↦ ?_
  obtain ⟨hpx, hpy⟩ := mem_wenoZQStencilCell_abs_sub_le xi yj hdx.le hdy.le s hp
  have hrem := taylor_2d_deg2_remainder hM₃ hu hder3 hpx hpy
  rw [← taylor2Poly_eq u xi yj hdx.ne' hdy.ne'] at hrem
  calc
    |u p - T₂ p| ≤ M₃ * (|p.1 - xi| + |p.2 - yj|) ^ 3 / 6 := hrem
    _ ≤ M₃ * (3 / 2 * dx + 3 / 2 * dy) ^ 3 / 6 := by gcongr
    _ = (9 / 16) * M₃ * (dx + dy) ^ 3 := by ring

/-- Cell-average approximation error comparing `u` to its centered linear Taylor polynomial. -/
theorem abs_stencilAvg_sub_taylor1_le {u : ℝ × ℝ → ℝ} (xi yj : ℝ) {dx dy M₂ : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hM₂ : 0 ≤ M₂) (hu : ContDiff ℝ 2 u)
    (hder2 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 2 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ 3 / 2 * dx → |q.2 - yj| ≤ 3 / 2 * dy → |partialDeriv2D l₁ l₂ u q| ≤ M₂)
    (s : Fin 9) :
    |wenoZQStencilAvg xi yj dx dy u s -
        wenoZQStencilAvg xi yj dx dy
          (wenoZQPolyEval xi yj dx dy (taylor1Coeffs u xi yj dx dy)) s| ≤
      (9 / 8) * M₂ * (dx + dy) ^ 2 := by
  let T₁ := wenoZQPolyEval xi yj dx dy (taylor1Coeffs u xi yj dx dy)
  let cx := xi + (wenoZQStencilOffset s).1 * dx
  let cy := yj + (wenoZQStencilOffset s).2 * dy
  have hcomp : IsCompact (eulerianCellCenterRect cx cy dx dy) := isCompact_Icc.prod isCompact_Icc
  have hcont_u : ContinuousOn u (eulerianCellCenterRect cx cy dx dy) := hu.continuous.continuousOn
  have hcont_T : ContinuousOn T₁ (eulerianCellCenterRect cx cy dx dy) := by
    have hpol : T₁ = fun z ↦
        u (xi, yj) + partialDeriv2D 1 0 u (xi, yj) * (z.1 - xi) +
          partialDeriv2D 0 1 u (xi, yj) * (z.2 - yj) :=
      funext (taylor1Poly_eq u xi yj hdx.ne' hdy.ne')
    rw [hpol]; fun_prop
  rw [wenoZQStencilAvg_def, wenoZQStencilAvg_def,
    ← rectCellAvg_sub (hcont_u.integrableOn_compact hcomp) (hcont_T.integrableOn_compact hcomp)]
  refine abs_rectCellAvg_le cx cy hdx hdy (hcont_u.sub hcont_T) fun p hp ↦ ?_
  obtain ⟨hpx, hpy⟩ := mem_wenoZQStencilCell_abs_sub_le xi yj hdx.le hdy.le s hp
  have hrem := taylor_2d_deg1_remainder hM₂ hu hder2 hpx hpy
  rw [← taylor1Poly_eq u xi yj hdx.ne' hdy.ne'] at hrem
  calc
    |u p - T₁ p| ≤ M₂ * (|p.1 - xi| + |p.2 - yj|) ^ 2 / 2 := hrem
    _ ≤ M₂ * (3 / 2 * dx + 3 / 2 * dy) ^ 2 / 2 := by gcongr
    _ = (9 / 8) * M₂ * (dx + dy) ^ 2 := by ring

/-- Coefficient error estimates comparing `wenoZQOptCoeffs` to `taylor2Coeffs`. -/
theorem abs_optCoeffs_sub_taylor2Coeffs_le {u : ℝ × ℝ → ℝ} (xi yj : ℝ) {dx dy M₃ : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hM₃ : 0 ≤ M₃) (hu : ContDiff ℝ 3 u)
    (hder3 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 3 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ 3 / 2 * dx → |q.2 - yj| ≤ 3 / 2 * dy → |partialDeriv2D l₁ l₂ u q| ≤ M₃) :
    let ubar := wenoZQStencilAvg xi yj dx dy u
    let aT := taylor2Coeffs u xi yj dx dy
    let δ := (9 / 16) * M₃ * (dx + dy) ^ 3
    |wenoZQOptCoeffs ubar 0 - aT 0| ≤ δ ∧
      |wenoZQOptCoeffs ubar 1 - aT 1| ≤ δ ∧
      |wenoZQOptCoeffs ubar 2 - aT 2| ≤ δ ∧
      |wenoZQOptCoeffs ubar 3 - aT 3| ≤ 2 * δ ∧
      |wenoZQOptCoeffs ubar 4 - aT 4| ≤ δ ∧
      |wenoZQOptCoeffs ubar 5 - aT 5| ≤ 2 * δ := by
  intro ubar aT δ
  let vbar := wenoZQStencilAvg xi yj dx dy (wenoZQPolyEval xi yj dx dy aT)
  have hv : wenoZQOptCoeffs vbar = aT := wenoZQOptCoeffs_polyEval xi yj hdx hdy aT
  have hbd : ∀ s : Fin 9, |ubar s - vbar s| ≤ δ :=
    abs_stencilAvg_sub_taylor2_le xi yj hdx hdy hM₃ hu hder3
  have hsub : ∀ l : Fin 6, wenoZQOptCoeffs ubar l - aT l = wenoZQOptCoeffs (ubar - vbar) l := by
    intro l; rw [← hv, wenoZQOptCoeffs_sub]
  simp_rw [hsub]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [wenoZQOptCoeffs_zero_idx] using hbd 4
  · rw [wenoZQOptCoeffs_one_idx, Pi.sub_apply, Pi.sub_apply, abs_div,
      show |(2 : ℝ)| = 2 by norm_num]
    calc
      |ubar 5 - vbar 5 - (ubar 3 - vbar 3)| / 2
        ≤ (|ubar 5 - vbar 5| + |ubar 3 - vbar 3|) / 2 :=
          div_le_div_of_nonneg_right (abs_sub _ _) (by norm_num)
      _ ≤ (δ + δ) / 2 := div_le_div_of_nonneg_right (add_le_add (hbd 5) (hbd 3)) (by norm_num)
      _ = δ := by ring
  · rw [wenoZQOptCoeffs_two_idx, Pi.sub_apply, Pi.sub_apply, abs_div,
      show |(2 : ℝ)| = 2 by norm_num]
    calc
      |ubar 7 - vbar 7 - (ubar 1 - vbar 1)| / 2
        ≤ (|ubar 7 - vbar 7| + |ubar 1 - vbar 1|) / 2 :=
          div_le_div_of_nonneg_right (abs_sub _ _) (by norm_num)
      _ ≤ (δ + δ) / 2 := div_le_div_of_nonneg_right (add_le_add (hbd 7) (hbd 1)) (by norm_num)
      _ = δ := by ring
  · rw [wenoZQOptCoeffs_three_idx, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, abs_div,
      show |(2 : ℝ)| = 2 by norm_num]
    have htri : |ubar 3 - vbar 3 - 2 * (ubar 4 - vbar 4) + (ubar 5 - vbar 5)| ≤
        |ubar 3 - vbar 3| + 2 * |ubar 4 - vbar 4| + |ubar 5 - vbar 5| := by
      calc
        |(ubar 3 - vbar 3 - 2 * (ubar 4 - vbar 4)) + (ubar 5 - vbar 5)|
          ≤ |ubar 3 - vbar 3 - 2 * (ubar 4 - vbar 4)| + |ubar 5 - vbar 5| := abs_add_le _ _
        _ ≤ (|ubar 3 - vbar 3| + |2 * (ubar 4 - vbar 4)|) + |ubar 5 - vbar 5| :=
            add_le_add (abs_sub _ _) le_rfl
        _ = |ubar 3 - vbar 3| + 2 * |ubar 4 - vbar 4| + |ubar 5 - vbar 5| := by
            rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    calc
      |ubar 3 - vbar 3 - 2 * (ubar 4 - vbar 4) + (ubar 5 - vbar 5)| / 2
        ≤ (|ubar 3 - vbar 3| + 2 * |ubar 4 - vbar 4| + |ubar 5 - vbar 5|) / 2 :=
          div_le_div_of_nonneg_right htri (by norm_num)
      _ ≤ (δ + 2 * δ + δ) / 2 := by linarith [hbd 3, hbd 4, hbd 5]
      _ = 2 * δ := by ring
  · rw [wenoZQOptCoeffs_four_idx, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, abs_div,
      show |(4 : ℝ)| = 4 by norm_num]
    have htri : |ubar 8 - vbar 8 - (ubar 6 - vbar 6) - (ubar 2 - vbar 2) + (ubar 0 - vbar 0)| ≤
        |ubar 8 - vbar 8| + |ubar 6 - vbar 6| + |ubar 2 - vbar 2| + |ubar 0 - vbar 0| := by
      calc
        |(ubar 8 - vbar 8 - (ubar 6 - vbar 6) - (ubar 2 - vbar 2)) + (ubar 0 - vbar 0)|
          ≤ |ubar 8 - vbar 8 - (ubar 6 - vbar 6) - (ubar 2 - vbar 2)| + |ubar 0 - vbar 0| :=
            abs_add_le _ _
        _ ≤ (|ubar 8 - vbar 8 - (ubar 6 - vbar 6)| + |ubar 2 - vbar 2|) + |ubar 0 - vbar 0| :=
            add_le_add (abs_sub _ _) le_rfl
        _ ≤ ((|ubar 8 - vbar 8| + |ubar 6 - vbar 6|) + |ubar 2 - vbar 2|) + |ubar 0 - vbar 0| :=
            add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl
    calc
      |ubar 8 - vbar 8 - (ubar 6 - vbar 6) - (ubar 2 - vbar 2) + (ubar 0 - vbar 0)| / 4
        ≤ (|ubar 8 - vbar 8| + |ubar 6 - vbar 6| + |ubar 2 - vbar 2| + |ubar 0 - vbar 0|) / 4 :=
          div_le_div_of_nonneg_right htri (by norm_num)
      _ ≤ (δ + δ + δ + δ) / 4 := by linarith [hbd 8, hbd 6, hbd 2, hbd 0]
      _ = δ := by ring
  · rw [wenoZQOptCoeffs_five_idx, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, abs_div,
      show |(2 : ℝ)| = 2 by norm_num]
    have htri : |ubar 1 - vbar 1 - 2 * (ubar 4 - vbar 4) + (ubar 7 - vbar 7)| ≤
        |ubar 1 - vbar 1| + 2 * |ubar 4 - vbar 4| + |ubar 7 - vbar 7| := by
      calc
        |(ubar 1 - vbar 1 - 2 * (ubar 4 - vbar 4)) + (ubar 7 - vbar 7)|
          ≤ |ubar 1 - vbar 1 - 2 * (ubar 4 - vbar 4)| + |ubar 7 - vbar 7| := abs_add_le _ _
        _ ≤ (|ubar 1 - vbar 1| + |2 * (ubar 4 - vbar 4)|) + |ubar 7 - vbar 7| :=
            add_le_add (abs_sub _ _) le_rfl
        _ = |ubar 1 - vbar 1| + 2 * |ubar 4 - vbar 4| + |ubar 7 - vbar 7| := by
            rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    calc
      |ubar 1 - vbar 1 - 2 * (ubar 4 - vbar 4) + (ubar 7 - vbar 7)| / 2
        ≤ (|ubar 1 - vbar 1| + 2 * |ubar 4 - vbar 4| + |ubar 7 - vbar 7|) / 2 :=
          div_le_div_of_nonneg_right htri (by norm_num)
      _ ≤ (δ + 2 * δ + δ) / 2 := by linarith [hbd 1, hbd 4, hbd 7]
      _ = 2 * δ := by ring

lemma mem_eulerianCellCenterRect_bounds {xi yj dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    {p : ℝ × ℝ} (hp : p ∈ eulerianCellCenterRect xi yj dx dy) :
    |(p.1 - xi) / dx| ≤ 1 / 2 ∧ |(p.2 - yj) / dy| ≤ 1 / 2 ∧
      |p.1 - xi| ≤ dx / 2 ∧ |p.2 - yj| ≤ dy / 2 ∧
      |p.1 - xi| ≤ 3 / 2 * dx ∧ |p.2 - yj| ≤ 3 / 2 * dy := by
  rw [mem_eulerianCellCenterRect] at hp
  have hμ : |(p.1 - xi) / dx| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hdx, div_le_iff₀ hdx]
    exact abs_le.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
  have hν : |(p.2 - yj) / dy| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hdy, div_le_iff₀ hdy]
    exact abs_le.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hpx' : |p.1 - xi| ≤ dx / 2 := abs_le.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
  have hpy' : |p.2 - yj| ≤ dy / 2 := abs_le.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
  exact ⟨hμ, hν, hpx', hpy', by linarith, by linarith⟩

/-- Pointwise third-order $O((dx + dy)^3)$ accuracy of the constrained least-squares central
quadratic polynomial `q_0` (`wenoZQOptPoly`) on `eulerianCellCenterRect xi yj dx dy`. -/
theorem abs_wenoZQOptPoly_sub_le {u : ℝ × ℝ → ℝ} (xi yj : ℝ) {dx dy M₃ : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hM₃ : 0 ≤ M₃) (hu : ContDiff ℝ 3 u)
    (hder3 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 3 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ 3 / 2 * dx → |q.2 - yj| ≤ 3 / 2 * dy → |partialDeriv2D l₁ l₂ u q| ≤ M₃)
    {p : ℝ × ℝ} (hp : p ∈ eulerianCellCenterRect xi yj dx dy) :
    |wenoZQOptPoly xi yj dx dy (wenoZQStencilAvg xi yj dx dy u) p - u p| ≤
      3 * M₃ * (dx + dy) ^ 3 := by
  let ubar := wenoZQStencilAvg xi yj dx dy u
  let aT := taylor2Coeffs u xi yj dx dy
  let T₂ := wenoZQPolyEval xi yj dx dy aT
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := abs_optCoeffs_sub_taylor2Coeffs_le xi yj hdx hdy hM₃ hu hder3
  obtain ⟨hμ, hν, hpx', hpy', hpx, hpy⟩ := mem_eulerianCellCenterRect_bounds hdx hdy hp
  have hb3 : |wenoZQBasis xi yj dx dy 3 p| ≤ 1 / 4 := by
    rw [wenoZQBasis_three, abs_le]
    have hsq : ((p.1 - xi) / dx) ^ 2 ≤ (1 / 2) ^ 2 := by
      rw [← sq_abs ((p.1 - xi) / dx)]; exact pow_le_pow_left₀ (abs_nonneg _) hμ 2
    constructor <;> linarith [sq_nonneg ((p.1 - xi) / dx)]
  have hb4 : |wenoZQBasis xi yj dx dy 4 p| ≤ 1 / 4 := by
    rw [wenoZQBasis_four, abs_mul]
    nlinarith [abs_nonneg ((p.1 - xi) / dx), abs_nonneg ((p.2 - yj) / dy)]
  have hb5 : |wenoZQBasis xi yj dx dy 5 p| ≤ 1 / 4 := by
    rw [wenoZQBasis_five, abs_le]
    have hsq : ((p.2 - yj) / dy) ^ 2 ≤ (1 / 2) ^ 2 := by
      rw [← sq_abs ((p.2 - yj) / dy)]; exact pow_le_pow_left₀ (abs_nonneg _) hν 2
    constructor <;> linarith [sq_nonneg ((p.2 - yj) / dy)]
  have hdiff_pol : |wenoZQOptPoly xi yj dx dy ubar p - T₂ p| ≤
      (9 / 4) * M₃ * (dx + dy) ^ 3 := by
    rw [wenoZQOptPoly_def, ← wenoZQPolyEval_sub, wenoZQPolyEval_def]
    have htri := Finset.abs_sum_le_sum_abs
      (fun l : Fin 6 ↦ (wenoZQOptCoeffs ubar - aT) l * wenoZQBasis xi yj dx dy l p) Finset.univ
    simp only [Fin.sum_univ_six, abs_mul, Pi.sub_apply] at htri
    calc
      |∑ l : Fin 6, (wenoZQOptCoeffs ubar - aT) l * wenoZQBasis xi yj dx dy l p|
        = |(wenoZQOptCoeffs ubar 0 - aT 0) * wenoZQBasis xi yj dx dy 0 p +
            (wenoZQOptCoeffs ubar 1 - aT 1) * wenoZQBasis xi yj dx dy 1 p +
            (wenoZQOptCoeffs ubar 2 - aT 2) * wenoZQBasis xi yj dx dy 2 p +
            (wenoZQOptCoeffs ubar 3 - aT 3) * wenoZQBasis xi yj dx dy 3 p +
            (wenoZQOptCoeffs ubar 4 - aT 4) * wenoZQBasis xi yj dx dy 4 p +
            (wenoZQOptCoeffs ubar 5 - aT 5) * wenoZQBasis xi yj dx dy 5 p| := by
            simp [Fin.sum_univ_six]
      _ ≤ |wenoZQOptCoeffs ubar 0 - aT 0| * |wenoZQBasis xi yj dx dy 0 p| +
            |wenoZQOptCoeffs ubar 1 - aT 1| * |wenoZQBasis xi yj dx dy 1 p| +
            |wenoZQOptCoeffs ubar 2 - aT 2| * |wenoZQBasis xi yj dx dy 2 p| +
            |wenoZQOptCoeffs ubar 3 - aT 3| * |wenoZQBasis xi yj dx dy 3 p| +
            |wenoZQOptCoeffs ubar 4 - aT 4| * |wenoZQBasis xi yj dx dy 4 p| +
            |wenoZQOptCoeffs ubar 5 - aT 5| * |wenoZQBasis xi yj dx dy 5 p| := htri
      _ = |wenoZQOptCoeffs ubar 0 - aT 0| * 1 +
            |wenoZQOptCoeffs ubar 1 - aT 1| * |(p.1 - xi) / dx| +
            |wenoZQOptCoeffs ubar 2 - aT 2| * |(p.2 - yj) / dy| +
            |wenoZQOptCoeffs ubar 3 - aT 3| * |wenoZQBasis xi yj dx dy 3 p| +
            |wenoZQOptCoeffs ubar 4 - aT 4| * |wenoZQBasis xi yj dx dy 4 p| +
            |wenoZQOptCoeffs ubar 5 - aT 5| * |wenoZQBasis xi yj dx dy 5 p| := by
            simp [wenoZQBasis_zero, wenoZQBasis_one, wenoZQBasis_two]
      _ ≤ ((9 / 16) * M₃ * (dx + dy) ^ 3) * 1 +
            ((9 / 16) * M₃ * (dx + dy) ^ 3) * (1 / 2) +
            ((9 / 16) * M₃ * (dx + dy) ^ 3) * (1 / 2) +
            (2 * ((9 / 16) * M₃ * (dx + dy) ^ 3)) * (1 / 4) +
            ((9 / 16) * M₃ * (dx + dy) ^ 3) * (1 / 4) +
            (2 * ((9 / 16) * M₃ * (dx + dy) ^ 3)) * (1 / 4) := by gcongr
      _ ≤ (9 / 4) * M₃ * (dx + dy) ^ 3 := by
          have : 0 ≤ M₃ * (dx + dy) ^ 3 := by positivity
          linarith
  have htay : |T₂ p - u p| ≤ M₃ * (dx + dy) ^ 3 / 48 := by
    rw [abs_sub_comm]
    have hrem := taylor_2d_deg2_remainder hM₃ hu hder3 hpx hpy
    rw [← taylor2Poly_eq u xi yj hdx.ne' hdy.ne'] at hrem
    calc
      |u p - T₂ p| ≤ M₃ * (|p.1 - xi| + |p.2 - yj|) ^ 3 / 6 := hrem
      _ ≤ M₃ * (dx / 2 + dy / 2) ^ 3 / 6 := by gcongr
      _ = M₃ * (dx + dy) ^ 3 / 48 := by ring
  calc
    |wenoZQOptPoly xi yj dx dy ubar p - u p|
      = |(wenoZQOptPoly xi yj dx dy ubar p - T₂ p) + (T₂ p - u p)| := by ring_nf
    _ ≤ |wenoZQOptPoly xi yj dx dy ubar p - T₂ p| + |T₂ p - u p| := abs_add_le _ _
    _ ≤ (9 / 4) * M₃ * (dx + dy) ^ 3 + M₃ * (dx + dy) ^ 3 / 48 := add_le_add hdiff_pol htay
    _ ≤ 3 * M₃ * (dx + dy) ^ 3 := by
        have : 0 ≤ M₃ * (dx + dy) ^ 3 := by positivity
        linarith

private lemma partialDeriv2D_one_zero_taylor2Coeffs {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (xi yj : ℝ) {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0) (p : ℝ × ℝ) :
    partialDeriv2D 1 0 (wenoZQPolyEval xi yj dx dy (taylor2Coeffs u xi yj dx dy)) p =
      taylor1Fun (partialDeriv2D 1 0 u) xi yj p := by
  rw [partialDeriv2D_one_zero_polyEval xi yj dy hdx]
  simp only [taylor2Coeffs, taylor1Fun, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, partialDeriv2D_20_eq]
  rw [partialDeriv2D_symm_one_one hu (xi, yj)]
  field_simp [hdx, hdy]

private lemma partialDeriv2D_zero_one_taylor2Coeffs {u : ℝ × ℝ → ℝ} (xi yj : ℝ)
    {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0) (p : ℝ × ℝ) :
    partialDeriv2D 0 1 (wenoZQPolyEval xi yj dx dy (taylor2Coeffs u xi yj dx dy)) p =
      taylor1Fun (partialDeriv2D 0 1 u) xi yj p := by
  rw [partialDeriv2D_zero_one_polyEval xi yj dx hdy]
  simp only [taylor2Coeffs, taylor1Fun, Matrix.cons_val, partialDeriv2D_02_eq]
  have h1001 : partialDeriv2D 1 0 (partialDeriv2D 0 1 u) (xi, yj) =
      partialDeriv2D 1 1 u (xi, yj) := by
    simp only [partialDeriv2D_def, iteratedDeriv_zero, iteratedDeriv_one]
  rw [h1001]; field_simp [hdx, hdy]

/-- First-order $x$-partial derivative accuracy $O((dx + dy)^3 / dx)$ of `wenoZQOptPoly` on
`eulerianCellCenterRect xi yj dx dy`. -/
theorem abs_partialDeriv2D_one_zero_optPoly_sub_le {u : ℝ × ℝ → ℝ} (xi yj : ℝ) {dx dy M₃ : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hM₃ : 0 ≤ M₃) (hu : ContDiff ℝ 3 u)
    (hder3 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 3 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ 3 / 2 * dx → |q.2 - yj| ≤ 3 / 2 * dy → |partialDeriv2D l₁ l₂ u q| ≤ M₃)
    {p : ℝ × ℝ} (hp : p ∈ eulerianCellCenterRect xi yj dx dy) :
    |partialDeriv2D 1 0 (wenoZQOptPoly xi yj dx dy (wenoZQStencilAvg xi yj dx dy u)) p -
        partialDeriv2D 1 0 u p| ≤
      3 * M₃ * (dx + dy) ^ 3 / dx := by
  let ubar := wenoZQStencilAvg xi yj dx dy u
  let aT := taylor2Coeffs u xi yj dx dy
  obtain ⟨_, h1, _, h3, h4, _⟩ := abs_optCoeffs_sub_taylor2Coeffs_le xi yj hdx hdy hM₃ hu hder3
  obtain ⟨hμ, hν, hpx', hpy', hpx, hpy⟩ := mem_eulerianCellCenterRect_bounds hdx hdy hp
  have hpol : |partialDeriv2D 1 0 (wenoZQOptPoly xi yj dx dy ubar) p -
      partialDeriv2D 1 0 (wenoZQPolyEval xi yj dx dy aT) p| ≤
      (63 / 32) * M₃ * (dx + dy) ^ 3 / dx := by
    rw [wenoZQOptPoly_def, partialDeriv2D_one_zero_polyEval xi yj dy hdx.ne',
      partialDeriv2D_one_zero_polyEval xi yj dy hdx.ne', ← sub_div, abs_div, abs_of_pos hdx]
    refine div_le_div_of_nonneg_right ?_ hdx.le
    have heq : (wenoZQOptCoeffs ubar 1 + 2 * wenoZQOptCoeffs ubar 3 * ((p.1 - xi) / dx) +
          wenoZQOptCoeffs ubar 4 * ((p.2 - yj) / dy)) -
        (aT 1 + 2 * aT 3 * ((p.1 - xi) / dx) + aT 4 * ((p.2 - yj) / dy)) =
        (wenoZQOptCoeffs ubar 1 - aT 1) +
          2 * (wenoZQOptCoeffs ubar 3 - aT 3) * ((p.1 - xi) / dx) +
          (wenoZQOptCoeffs ubar 4 - aT 4) * ((p.2 - yj) / dy) := by ring
    rw [heq]
    calc
      |(wenoZQOptCoeffs ubar 1 - aT 1) +
          2 * (wenoZQOptCoeffs ubar 3 - aT 3) * ((p.1 - xi) / dx) +
          (wenoZQOptCoeffs ubar 4 - aT 4) * ((p.2 - yj) / dy)|
        ≤ |wenoZQOptCoeffs ubar 1 - aT 1| +
            2 * |wenoZQOptCoeffs ubar 3 - aT 3| * |(p.1 - xi) / dx| +
            |wenoZQOptCoeffs ubar 4 - aT 4| * |(p.2 - yj) / dy| := by
            have h12 : |(wenoZQOptCoeffs ubar 1 - aT 1) +
                2 * (wenoZQOptCoeffs ubar 3 - aT 3) * ((p.1 - xi) / dx) +
                (wenoZQOptCoeffs ubar 4 - aT 4) * ((p.2 - yj) / dy)| ≤
                |(wenoZQOptCoeffs ubar 1 - aT 1) +
                2 * (wenoZQOptCoeffs ubar 3 - aT 3) * ((p.1 - xi) / dx)| +
                |(wenoZQOptCoeffs ubar 4 - aT 4) * ((p.2 - yj) / dy)| := abs_add_le _ _
            have h12' : |(wenoZQOptCoeffs ubar 1 - aT 1) +
                2 * (wenoZQOptCoeffs ubar 3 - aT 3) * ((p.1 - xi) / dx)| ≤
                |wenoZQOptCoeffs ubar 1 - aT 1| +
                |2 * (wenoZQOptCoeffs ubar 3 - aT 3) * ((p.1 - xi) / dx)| := abs_add_le _ _
            simpa only [abs_mul, Nat.abs_ofNat, mul_assoc] using
              h12.trans (add_le_add h12' le_rfl)
      _ ≤ (9 / 16) * M₃ * (dx + dy) ^ 3 +
            2 * (2 * ((9 / 16) * M₃ * (dx + dy) ^ 3)) * (1 / 2) +
            ((9 / 16) * M₃ * (dx + dy) ^ 3) * (1 / 2) := by
            have h3m : 2 * |wenoZQOptCoeffs ubar 3 - aT 3| * |(p.1 - xi) / dx| ≤
                2 * (2 * ((9 / 16) * M₃ * (dx + dy) ^ 3)) * (1 / 2) := by
              have : 2 * |wenoZQOptCoeffs ubar 3 - aT 3| ≤
                  2 * (2 * ((9 / 16) * M₃ * (dx + dy) ^ 3)) := by linarith
              exact mul_le_mul this hμ (abs_nonneg _) (by positivity)
            have h4m : |wenoZQOptCoeffs ubar 4 - aT 4| * |(p.2 - yj) / dy| ≤
                ((9 / 16) * M₃ * (dx + dy) ^ 3) * (1 / 2) :=
              mul_le_mul h4 hν (abs_nonneg _) (by positivity)
            linarith
      _ = (63 / 32) * M₃ * (dx + dy) ^ 3 := by ring
  have h10_der2 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 2 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ 3 / 2 * dx → |q.2 - yj| ≤ 3 / 2 * dy →
      |partialDeriv2D l₁ l₂ (partialDeriv2D 1 0 u) q| ≤ M₃ := by
    intro l₁ l₂ hl q hqx hqy
    have hl₁ : l₁ ≤ 2 := by omega
    interval_cases l₁
    · obtain rfl : l₂ = 2 := by omega
      rw [show partialDeriv2D 0 2 (partialDeriv2D 1 0 u) q = partialDeriv2D 1 2 u q by
        rw [partialDeriv2D_12_eq hu, partialDeriv2D_02_eq]
        simp only [partialDeriv2D_def, iteratedDeriv_zero, iteratedDeriv_one]
        congr 1; ext y
        have hy := partialDeriv2D_symm_one_one (hu.of_le (by norm_num)) (q.1, y)
        simp only [partialDeriv2D_def, iteratedDeriv_zero, iteratedDeriv_one] at hy
        exact hy.symm]
      exact hder3 1 2 rfl q hqx hqy
    · obtain rfl : l₂ = 1 := by omega
      rw [show partialDeriv2D 1 1 (partialDeriv2D 1 0 u) q = partialDeriv2D 2 1 u q by
        rw [partialDeriv2D_21_eq]
        simp only [partialDeriv2D_def, iteratedDeriv_zero, iteratedDeriv_one]
        congr 1; ext x
        have hx := partialDeriv2D_symm_one_one (hu.of_le (by norm_num)) (x, q.2)
        simp only [partialDeriv2D_def, iteratedDeriv_zero, iteratedDeriv_one] at hx
        exact hx.symm]
      exact hder3 2 1 rfl q hqx hqy
    · obtain rfl : l₂ = 0 := by omega
      have h20_10 : partialDeriv2D 2 0 (partialDeriv2D 1 0 u) q = partialDeriv2D 3 0 u q := by
        simp only [partialDeriv2D_def, iteratedDeriv_zero, iteratedDeriv_succ]
      rw [h20_10]; exact hder3 3 0 rfl q hqx hqy
  have htay : |partialDeriv2D 1 0 (wenoZQPolyEval xi yj dx dy aT) p -
      partialDeriv2D 1 0 u p| ≤ (1 / 8) * M₃ * (dx + dy) ^ 3 / dx := by
    rw [partialDeriv2D_one_zero_taylor2Coeffs (hu.of_le (by norm_num)) xi yj hdx.ne' hdy.ne',
      abs_sub_comm]
    have hrem := taylor_2d_deg1_remainder hM₃ (contDiff_partial_x (n := 2) hu) h10_der2 hpx hpy
    calc
      |partialDeriv2D 1 0 u p - taylor1Fun (partialDeriv2D 1 0 u) xi yj p|
        ≤ M₃ * (|p.1 - xi| + |p.2 - yj|) ^ 2 / 2 := hrem
      _ ≤ M₃ * (dx / 2 + dy / 2) ^ 2 / 2 := by gcongr
      _ = M₃ * (dx + dy) ^ 2 / 8 := by ring
      _ ≤ (M₃ * (dx + dy) ^ 2 * ((dx + dy) / dx)) / 8 := by
          have h1 : 1 ≤ (dx + dy) / dx := (one_le_div hdx).mpr (by linarith)
          have hnn : 0 ≤ M₃ * (dx + dy) ^ 2 := by positivity
          calc
            M₃ * (dx + dy) ^ 2 / 8 = (M₃ * (dx + dy) ^ 2 * 1) / 8 := by ring
            _ ≤ (M₃ * (dx + dy) ^ 2 * ((dx + dy) / dx)) / 8 := by gcongr
      _ = (1 / 8) * M₃ * (dx + dy) ^ 3 / dx := by ring
  calc
    |partialDeriv2D 1 0 (wenoZQOptPoly xi yj dx dy ubar) p - partialDeriv2D 1 0 u p|
      = |(partialDeriv2D 1 0 (wenoZQOptPoly xi yj dx dy ubar) p -
            partialDeriv2D 1 0 (wenoZQPolyEval xi yj dx dy aT) p) +
          (partialDeriv2D 1 0 (wenoZQPolyEval xi yj dx dy aT) p - partialDeriv2D 1 0 u p)| := by
          ring_nf
    _ ≤ |partialDeriv2D 1 0 (wenoZQOptPoly xi yj dx dy ubar) p -
            partialDeriv2D 1 0 (wenoZQPolyEval xi yj dx dy aT) p| +
          |partialDeriv2D 1 0 (wenoZQPolyEval xi yj dx dy aT) p - partialDeriv2D 1 0 u p| :=
          abs_add_le _ _
    _ ≤ (63 / 32) * M₃ * (dx + dy) ^ 3 / dx + (1 / 8) * M₃ * (dx + dy) ^ 3 / dx :=
          add_le_add hpol htay
    _ ≤ 3 * M₃ * (dx + dy) ^ 3 / dx := by
          have hnum : (63 / 32) * M₃ * (dx + dy) ^ 3 + (1 / 8) * M₃ * (dx + dy) ^ 3 ≤
              3 * M₃ * (dx + dy) ^ 3 := by
            have : 0 ≤ M₃ * (dx + dy) ^ 3 := by positivity
            linarith
          rw [← add_div]
          exact div_le_div_of_nonneg_right hnum hdx.le

/-- First-order $y$-partial derivative accuracy $O((dx + dy)^3 / dy)$ of `wenoZQOptPoly` on
`eulerianCellCenterRect xi yj dx dy`. -/
theorem abs_partialDeriv2D_zero_one_optPoly_sub_le {u : ℝ × ℝ → ℝ} (xi yj : ℝ) {dx dy M₃ : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hM₃ : 0 ≤ M₃) (hu : ContDiff ℝ 3 u)
    (hder3 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 3 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ 3 / 2 * dx → |q.2 - yj| ≤ 3 / 2 * dy → |partialDeriv2D l₁ l₂ u q| ≤ M₃)
    {p : ℝ × ℝ} (hp : p ∈ eulerianCellCenterRect xi yj dx dy) :
    |partialDeriv2D 0 1 (wenoZQOptPoly xi yj dx dy (wenoZQStencilAvg xi yj dx dy u)) p -
        partialDeriv2D 0 1 u p| ≤
      3 * M₃ * (dx + dy) ^ 3 / dy := by
  let ubar := wenoZQStencilAvg xi yj dx dy u
  let aT := taylor2Coeffs u xi yj dx dy
  obtain ⟨_, _, h2, _, h4, h5⟩ := abs_optCoeffs_sub_taylor2Coeffs_le xi yj hdx hdy hM₃ hu hder3
  obtain ⟨hμ, hν, hpx', hpy', hpx, hpy⟩ := mem_eulerianCellCenterRect_bounds hdx hdy hp
  have hpol : |partialDeriv2D 0 1 (wenoZQOptPoly xi yj dx dy ubar) p -
      partialDeriv2D 0 1 (wenoZQPolyEval xi yj dx dy aT) p| ≤
      (63 / 32) * M₃ * (dx + dy) ^ 3 / dy := by
    rw [wenoZQOptPoly_def, partialDeriv2D_zero_one_polyEval xi yj dx hdy.ne',
      partialDeriv2D_zero_one_polyEval xi yj dx hdy.ne', ← sub_div, abs_div, abs_of_pos hdy]
    refine div_le_div_of_nonneg_right ?_ hdy.le
    have heq : (wenoZQOptCoeffs ubar 2 + wenoZQOptCoeffs ubar 4 * ((p.1 - xi) / dx) +
          2 * wenoZQOptCoeffs ubar 5 * ((p.2 - yj) / dy)) -
        (aT 2 + aT 4 * ((p.1 - xi) / dx) + 2 * aT 5 * ((p.2 - yj) / dy)) =
        (wenoZQOptCoeffs ubar 2 - aT 2) +
          (wenoZQOptCoeffs ubar 4 - aT 4) * ((p.1 - xi) / dx) +
          2 * (wenoZQOptCoeffs ubar 5 - aT 5) * ((p.2 - yj) / dy) := by ring
    rw [heq]
    calc
      |(wenoZQOptCoeffs ubar 2 - aT 2) +
          (wenoZQOptCoeffs ubar 4 - aT 4) * ((p.1 - xi) / dx) +
          2 * (wenoZQOptCoeffs ubar 5 - aT 5) * ((p.2 - yj) / dy)|
        ≤ |wenoZQOptCoeffs ubar 2 - aT 2| +
            |wenoZQOptCoeffs ubar 4 - aT 4| * |(p.1 - xi) / dx| +
            2 * |wenoZQOptCoeffs ubar 5 - aT 5| * |(p.2 - yj) / dy| := by
            have h12 : |(wenoZQOptCoeffs ubar 2 - aT 2) +
                (wenoZQOptCoeffs ubar 4 - aT 4) * ((p.1 - xi) / dx) +
                2 * (wenoZQOptCoeffs ubar 5 - aT 5) * ((p.2 - yj) / dy)| ≤
                |(wenoZQOptCoeffs ubar 2 - aT 2) +
                (wenoZQOptCoeffs ubar 4 - aT 4) * ((p.1 - xi) / dx)| +
                |2 * (wenoZQOptCoeffs ubar 5 - aT 5) * ((p.2 - yj) / dy)| := abs_add_le _ _
            have h12' : |(wenoZQOptCoeffs ubar 2 - aT 2) +
                (wenoZQOptCoeffs ubar 4 - aT 4) * ((p.1 - xi) / dx)| ≤
                |wenoZQOptCoeffs ubar 2 - aT 2| +
                |(wenoZQOptCoeffs ubar 4 - aT 4) * ((p.1 - xi) / dx)| := abs_add_le _ _
            simpa only [abs_mul, Nat.abs_ofNat, mul_assoc] using
              h12.trans (add_le_add h12' le_rfl)
      _ ≤ (9 / 16) * M₃ * (dx + dy) ^ 3 +
            ((9 / 16) * M₃ * (dx + dy) ^ 3) * (1 / 2) +
            2 * (2 * ((9 / 16) * M₃ * (dx + dy) ^ 3)) * (1 / 2) := by
            have h4m : |wenoZQOptCoeffs ubar 4 - aT 4| * |(p.1 - xi) / dx| ≤
                ((9 / 16) * M₃ * (dx + dy) ^ 3) * (1 / 2) :=
              mul_le_mul h4 hμ (abs_nonneg _) (by positivity)
            have h5m : 2 * |wenoZQOptCoeffs ubar 5 - aT 5| * |(p.2 - yj) / dy| ≤
                2 * (2 * ((9 / 16) * M₃ * (dx + dy) ^ 3)) * (1 / 2) := by
              have : 2 * |wenoZQOptCoeffs ubar 5 - aT 5| ≤
                  2 * (2 * ((9 / 16) * M₃ * (dx + dy) ^ 3)) := by linarith
              exact mul_le_mul this hν (abs_nonneg _) (by positivity)
            linarith
      _ = (63 / 32) * M₃ * (dx + dy) ^ 3 := by ring
  have h01_der2 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 2 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ 3 / 2 * dx → |q.2 - yj| ≤ 3 / 2 * dy →
      |partialDeriv2D l₁ l₂ (partialDeriv2D 0 1 u) q| ≤ M₃ := by
    intro l₁ l₂ hl q hqx hqy
    have hl₁ : l₁ ≤ 2 := by omega
    interval_cases l₁
    · obtain rfl : l₂ = 2 := by omega
      have h0201 : partialDeriv2D 0 2 (partialDeriv2D 0 1 u) q = partialDeriv2D 0 3 u q := by
        simp only [partialDeriv2D_def, iteratedDeriv_zero, iteratedDeriv_succ]
      rw [h0201]; exact hder3 0 3 rfl q hqx hqy
    · obtain rfl : l₂ = 1 := by omega
      have h1101 : partialDeriv2D 1 1 (partialDeriv2D 0 1 u) q = partialDeriv2D 1 2 u q := by
        simp only [partialDeriv2D_def, iteratedDeriv_zero, iteratedDeriv_succ]
      rw [h1101]; exact hder3 1 2 rfl q hqx hqy
    · obtain rfl : l₂ = 0 := by omega
      have h2001 : partialDeriv2D 2 0 (partialDeriv2D 0 1 u) q = partialDeriv2D 2 1 u q := by
        simp only [partialDeriv2D_def, iteratedDeriv_zero]
      rw [h2001]; exact hder3 2 1 rfl q hqx hqy
  have htay : |partialDeriv2D 0 1 (wenoZQPolyEval xi yj dx dy aT) p -
      partialDeriv2D 0 1 u p| ≤ (1 / 8) * M₃ * (dx + dy) ^ 3 / dy := by
    rw [partialDeriv2D_zero_one_taylor2Coeffs xi yj hdx.ne' hdy.ne', abs_sub_comm]
    have hrem := taylor_2d_deg1_remainder hM₃ (contDiff_partial_y (n := 2) hu) h01_der2 hpx hpy
    calc
      |partialDeriv2D 0 1 u p - taylor1Fun (partialDeriv2D 0 1 u) xi yj p|
        ≤ M₃ * (|p.1 - xi| + |p.2 - yj|) ^ 2 / 2 := hrem
      _ ≤ M₃ * (dx / 2 + dy / 2) ^ 2 / 2 := by gcongr
      _ = M₃ * (dx + dy) ^ 2 / 8 := by ring
      _ ≤ (M₃ * (dx + dy) ^ 2 * ((dx + dy) / dy)) / 8 := by
          have h1 : 1 ≤ (dx + dy) / dy := (one_le_div hdy).mpr (by linarith)
          have hnn : 0 ≤ M₃ * (dx + dy) ^ 2 := by positivity
          calc
            M₃ * (dx + dy) ^ 2 / 8 = (M₃ * (dx + dy) ^ 2 * 1) / 8 := by ring
            _ ≤ (M₃ * (dx + dy) ^ 2 * ((dx + dy) / dy)) / 8 := by gcongr
      _ = (1 / 8) * M₃ * (dx + dy) ^ 3 / dy := by ring
  calc
    |partialDeriv2D 0 1 (wenoZQOptPoly xi yj dx dy ubar) p - partialDeriv2D 0 1 u p|
      = |(partialDeriv2D 0 1 (wenoZQOptPoly xi yj dx dy ubar) p -
            partialDeriv2D 0 1 (wenoZQPolyEval xi yj dx dy aT) p) +
          (partialDeriv2D 0 1 (wenoZQPolyEval xi yj dx dy aT) p - partialDeriv2D 0 1 u p)| := by
          ring_nf
    _ ≤ |partialDeriv2D 0 1 (wenoZQOptPoly xi yj dx dy ubar) p -
            partialDeriv2D 0 1 (wenoZQPolyEval xi yj dx dy aT) p| +
          |partialDeriv2D 0 1 (wenoZQPolyEval xi yj dx dy aT) p - partialDeriv2D 0 1 u p| :=
          abs_add_le _ _
    _ ≤ (63 / 32) * M₃ * (dx + dy) ^ 3 / dy + (1 / 8) * M₃ * (dx + dy) ^ 3 / dy :=
          add_le_add hpol htay
    _ ≤ 3 * M₃ * (dx + dy) ^ 3 / dy := by
          have hnum : (63 / 32) * M₃ * (dx + dy) ^ 3 + (1 / 8) * M₃ * (dx + dy) ^ 3 ≤
              3 * M₃ * (dx + dy) ^ 3 := by
            have : 0 ≤ M₃ * (dx + dy) ^ 3 := by positivity
            linarith
          rw [← add_div]
          exact div_le_div_of_nonneg_right hnum hdy.le

/-- Box Lipschitz bound from uniform first partial derivative bounds. -/
theorem abs_partialDeriv2D_lipschitz_box {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    {xi yj R_x R_y M₁ : ℝ} (_hM₁ : 0 ≤ M₁)
    (hder : ∀ q : ℝ × ℝ, |q.1 - xi| ≤ R_x → |q.2 - yj| ≤ R_y →
      |partialDeriv2D 1 0 u q| ≤ M₁ ∧ |partialDeriv2D 0 1 u q| ≤ M₁)
    {p : ℝ × ℝ} (hpx : |p.1 - xi| ≤ R_x) (hpy : |p.2 - yj| ≤ R_y) :
    |u p - u (xi, yj)| ≤ M₁ * (|p.1 - xi| + |p.2 - yj|) := by
  let dx_q := p.1 - xi; let dy_q := p.2 - yj
  let g : ℝ → ℝ := fun t ↦ u (xi + t * dx_q, yj + t * dy_q)
  let g₁ : ℝ → ℝ := fun t ↦
    dx_q * partialDeriv2D 1 0 u (xi + t * dx_q, yj + t * dy_q) +
      dy_q * partialDeriv2D 0 1 u (xi + t * dx_q, yj + t * dy_q)
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g₁ t) (Icc 0 1) t :=
    fun t _ ↦ (partialDeriv2D_line_hasDerivAt hu xi yj dx_q dy_q t).hasDerivWithinAt
  have hbd : ∀ t ∈ Ico (0 : ℝ) 1, ‖g₁ t‖ ≤ M₁ * (|dx_q| + |dy_q|) := by
    intro t ht
    have htx : |xi + t * dx_q - xi| ≤ R_x := by
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2.le).trans hpx
    have hty : |yj + t * dy_q - yj| ≤ R_y := by
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2.le).trans hpy
    obtain ⟨h10, h01⟩ := hder (xi + t * dx_q, yj + t * dy_q) htx hty
    rw [Real.norm_eq_abs]
    calc
      |g₁ t| ≤ |dx_q * partialDeriv2D 1 0 u (xi + t * dx_q, yj + t * dy_q)| +
          |dy_q * partialDeriv2D 0 1 u (xi + t * dx_q, yj + t * dy_q)| := abs_add_le _ _
      _ ≤ |dx_q| * M₁ + |dy_q| * M₁ := by simp only [abs_mul]; gcongr
      _ = M₁ * (|dx_q| + |dy_q|) := by ring
  have hm := norm_image_sub_le_of_norm_deriv_le_segment' h1 hbd 1 (by simp)
  simpa [g, dx_q, dy_q] using hm

/-- Second-order $x$-partial derivative accuracy $O((dx + dy)^3 / dx^2)$ of `wenoZQOptPoly` on
`eulerianCellCenterRect xi yj dx dy`. -/
theorem abs_partialDeriv2D_two_zero_optPoly_sub_le {u : ℝ × ℝ → ℝ} (xi yj : ℝ) {dx dy M₃ : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hM₃ : 0 ≤ M₃) (hu : ContDiff ℝ 3 u)
    (hder3 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 3 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ 3 / 2 * dx → |q.2 - yj| ≤ 3 / 2 * dy → |partialDeriv2D l₁ l₂ u q| ≤ M₃)
    {p : ℝ × ℝ} (hp : p ∈ eulerianCellCenterRect xi yj dx dy) :
    |partialDeriv2D 2 0 (wenoZQOptPoly xi yj dx dy (wenoZQStencilAvg xi yj dx dy u)) p -
        partialDeriv2D 2 0 u p| ≤
      3 * M₃ * (dx + dy) ^ 3 / dx ^ 2 := by
  let ubar := wenoZQStencilAvg xi yj dx dy u
  let aT := taylor2Coeffs u xi yj dx dy
  obtain ⟨_, _, _, h3, _, _⟩ := abs_optCoeffs_sub_taylor2Coeffs_le xi yj hdx hdy hM₃ hu hder3
  obtain ⟨_, _, hpx', hpy', hpx, hpy⟩ := mem_eulerianCellCenterRect_bounds hdx hdy hp
  have hpol : |partialDeriv2D 2 0 (wenoZQOptPoly xi yj dx dy ubar) p -
      partialDeriv2D 2 0 u (xi, yj)| ≤ (9 / 4) * M₃ * (dx + dy) ^ 3 / dx ^ 2 := by
    rw [wenoZQOptPoly_def, partialDeriv2D_two_zero_polyEval xi yj dy hdx.ne']
    have haT3 : 2 * aT 3 / dx ^ 2 = partialDeriv2D 2 0 u (xi, yj) := by
      simp only [aT, taylor2Coeffs_three]; field_simp [hdx.ne']
    rw [← haT3, ← sub_div, show 2 * wenoZQOptCoeffs ubar 3 - 2 * aT 3 =
      2 * (wenoZQOptCoeffs ubar 3 - aT 3) by ring, abs_div, abs_mul,
      abs_of_pos (sq_pos_of_pos hdx), show |(2 : ℝ)| = 2 by norm_num]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg dx)
    calc
      2 * |wenoZQOptCoeffs ubar 3 - aT 3| ≤ 2 * (2 * ((9 / 16) * M₃ * (dx + dy) ^ 3)) := by
          gcongr
      _ = (9 / 4) * M₃ * (dx + dy) ^ 3 := by ring
  have h20_cd : ContDiff ℝ 1 (partialDeriv2D 2 0 u) := by
    rw [show partialDeriv2D 2 0 u = partialDeriv2D 1 0 (partialDeriv2D 1 0 u) from
      funext fun q ↦ partialDeriv2D_20_eq q]
    exact contDiff_partial_x (n := 1) (contDiff_partial_x (n := 2) hu)
  have h20_der : ∀ q : ℝ × ℝ, |q.1 - xi| ≤ 3 / 2 * dx → |q.2 - yj| ≤ 3 / 2 * dy →
      |partialDeriv2D 1 0 (partialDeriv2D 2 0 u) q| ≤ M₃ ∧
        |partialDeriv2D 0 1 (partialDeriv2D 2 0 u) q| ≤ M₃ := fun q hqx hqy ↦ by
    rw [← partialDeriv2D_30_eq, ← partialDeriv2D_21_eq_01 hu]
    exact ⟨hder3 3 0 rfl q hqx hqy, hder3 2 1 rfl q hqx hqy⟩
  have hlip : |partialDeriv2D 2 0 u (xi, yj) - partialDeriv2D 2 0 u p| ≤
      (1 / 2) * M₃ * (dx + dy) ^ 3 / dx ^ 2 := by
    rw [abs_sub_comm]
    calc
      |partialDeriv2D 2 0 u p - partialDeriv2D 2 0 u (xi, yj)|
        ≤ M₃ * (|p.1 - xi| + |p.2 - yj|) :=
          abs_partialDeriv2D_lipschitz_box h20_cd hM₃ h20_der hpx hpy
      _ ≤ M₃ * (dx / 2 + dy / 2) := by gcongr
      _ = (1 / 2) * M₃ * (dx + dy) := by ring
      _ ≤ (1 / 2) * M₃ * (dx + dy) * ((dx + dy) / dx) ^ 2 := by
          have h1 : 1 ≤ ((dx + dy) / dx) ^ 2 :=
            one_le_pow₀ ((one_le_div hdx).mpr (by linarith))
          have hnn : 0 ≤ (1 / 2) * M₃ * (dx + dy) := by positivity
          calc
            (1 / 2) * M₃ * (dx + dy) = (1 / 2) * M₃ * (dx + dy) * 1 := by ring
            _ ≤ (1 / 2) * M₃ * (dx + dy) * ((dx + dy) / dx) ^ 2 := by gcongr
      _ = (1 / 2) * M₃ * (dx + dy) ^ 3 / dx ^ 2 := by ring
  calc
    |partialDeriv2D 2 0 (wenoZQOptPoly xi yj dx dy ubar) p - partialDeriv2D 2 0 u p|
      = |(partialDeriv2D 2 0 (wenoZQOptPoly xi yj dx dy ubar) p - partialDeriv2D 2 0 u (xi, yj)) +
          (partialDeriv2D 2 0 u (xi, yj) - partialDeriv2D 2 0 u p)| := by ring_nf
    _ ≤ |partialDeriv2D 2 0 (wenoZQOptPoly xi yj dx dy ubar) p - partialDeriv2D 2 0 u (xi, yj)| +
          |partialDeriv2D 2 0 u (xi, yj) - partialDeriv2D 2 0 u p| := abs_add_le _ _
    _ ≤ (9 / 4) * M₃ * (dx + dy) ^ 3 / dx ^ 2 + (1 / 2) * M₃ * (dx + dy) ^ 3 / dx ^ 2 :=
          add_le_add hpol hlip
    _ ≤ 3 * M₃ * (dx + dy) ^ 3 / dx ^ 2 := by
          have hnum : (9 / 4) * M₃ * (dx + dy) ^ 3 + (1 / 2) * M₃ * (dx + dy) ^ 3 ≤
              3 * M₃ * (dx + dy) ^ 3 := by
            have : 0 ≤ M₃ * (dx + dy) ^ 3 := by positivity
            linarith
          rw [← add_div]
          exact div_le_div_of_nonneg_right hnum (sq_nonneg dx)

/-- Mixed second-order partial derivative accuracy $O((dx + dy)^3 / (dx * dy))$ of
`wenoZQOptPoly` on `eulerianCellCenterRect xi yj dx dy`. -/
theorem abs_partialDeriv2D_one_one_optPoly_sub_le {u : ℝ × ℝ → ℝ} (xi yj : ℝ) {dx dy M₃ : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hM₃ : 0 ≤ M₃) (hu : ContDiff ℝ 3 u)
    (hder3 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 3 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ 3 / 2 * dx → |q.2 - yj| ≤ 3 / 2 * dy → |partialDeriv2D l₁ l₂ u q| ≤ M₃)
    {p : ℝ × ℝ} (hp : p ∈ eulerianCellCenterRect xi yj dx dy) :
    |partialDeriv2D 1 1 (wenoZQOptPoly xi yj dx dy (wenoZQStencilAvg xi yj dx dy u)) p -
        partialDeriv2D 1 1 u p| ≤
      2 * M₃ * (dx + dy) ^ 3 / (dx * dy) := by
  let ubar := wenoZQStencilAvg xi yj dx dy u
  let aT := taylor2Coeffs u xi yj dx dy
  obtain ⟨_, _, _, _, h4, _⟩ := abs_optCoeffs_sub_taylor2Coeffs_le xi yj hdx hdy hM₃ hu hder3
  obtain ⟨_, _, hpx', hpy', hpx, hpy⟩ := mem_eulerianCellCenterRect_bounds hdx hdy hp
  have hpol : |partialDeriv2D 1 1 (wenoZQOptPoly xi yj dx dy ubar) p -
      partialDeriv2D 1 1 u (xi, yj)| ≤ (9 / 16) * M₃ * (dx + dy) ^ 3 / (dx * dy) := by
    rw [wenoZQOptPoly_def, partialDeriv2D_one_one_polyEval xi yj hdx.ne' hdy.ne']
    have haT4 : aT 4 / (dx * dy) = partialDeriv2D 1 1 u (xi, yj) := by
      simp only [aT, taylor2Coeffs_four]; field_simp [hdx.ne', hdy.ne']
    rw [← haT4, ← sub_div, abs_div, abs_of_pos (mul_pos hdx hdy)]
    exact div_le_div_of_nonneg_right h4 (mul_pos hdx hdy).le
  have h11_cd : ContDiff ℝ 1 (partialDeriv2D 1 1 u) := by
    rw [show partialDeriv2D 1 1 u = partialDeriv2D 0 1 (partialDeriv2D 1 0 u) from
      funext fun q ↦ partialDeriv2D_symm_one_one (hu.of_le (by norm_num)) q]
    exact contDiff_partial_y (n := 1) (contDiff_partial_x (n := 2) hu)
  have h11_der : ∀ q : ℝ × ℝ, |q.1 - xi| ≤ 3 / 2 * dx → |q.2 - yj| ≤ 3 / 2 * dy →
      |partialDeriv2D 1 0 (partialDeriv2D 1 1 u) q| ≤ M₃ ∧
        |partialDeriv2D 0 1 (partialDeriv2D 1 1 u) q| ≤ M₃ := fun q hqx hqy ↦ by
    rw [← partialDeriv2D_21_eq, ← partialDeriv2D_12_eq hu]
    exact ⟨hder3 2 1 rfl q hqx hqy, hder3 1 2 rfl q hqx hqy⟩
  have hlip : |partialDeriv2D 1 1 u (xi, yj) - partialDeriv2D 1 1 u p| ≤
      (1 / 2) * M₃ * (dx + dy) ^ 3 / (dx * dy) := by
    rw [abs_sub_comm]
    have h4prod : 4 * dx * dy ≤ (dx + dy) ^ 2 := by nlinarith [sq_nonneg (dx - dy)]
    have h1 : 1 ≤ (dx + dy) ^ 2 / (dx * dy) := by
      rw [one_le_div (mul_pos hdx hdy)]; linarith [mul_pos hdx hdy]
    calc
      |partialDeriv2D 1 1 u p - partialDeriv2D 1 1 u (xi, yj)|
        ≤ M₃ * (|p.1 - xi| + |p.2 - yj|) :=
          abs_partialDeriv2D_lipschitz_box h11_cd hM₃ h11_der hpx hpy
      _ ≤ M₃ * (dx / 2 + dy / 2) := by gcongr
      _ = (1 / 2) * M₃ * (dx + dy) * 1 := by ring
      _ ≤ (1 / 2) * M₃ * (dx + dy) * ((dx + dy) ^ 2 / (dx * dy)) := by
          have hnn : 0 ≤ (1 / 2) * M₃ * (dx + dy) := by positivity
          exact mul_le_mul_of_nonneg_left h1 hnn
      _ = (1 / 2) * M₃ * (dx + dy) ^ 3 / (dx * dy) := by ring
  calc
    |partialDeriv2D 1 1 (wenoZQOptPoly xi yj dx dy ubar) p - partialDeriv2D 1 1 u p|
      = |(partialDeriv2D 1 1 (wenoZQOptPoly xi yj dx dy ubar) p - partialDeriv2D 1 1 u (xi, yj)) +
          (partialDeriv2D 1 1 u (xi, yj) - partialDeriv2D 1 1 u p)| := by ring_nf
    _ ≤ |partialDeriv2D 1 1 (wenoZQOptPoly xi yj dx dy ubar) p - partialDeriv2D 1 1 u (xi, yj)| +
          |partialDeriv2D 1 1 u (xi, yj) - partialDeriv2D 1 1 u p| := abs_add_le _ _
    _ ≤ (9 / 16) * M₃ * (dx + dy) ^ 3 / (dx * dy) +
          (1 / 2) * M₃ * (dx + dy) ^ 3 / (dx * dy) := add_le_add hpol hlip
    _ ≤ 2 * M₃ * (dx + dy) ^ 3 / (dx * dy) := by
          have hnum : (9 / 16) * M₃ * (dx + dy) ^ 3 + (1 / 2) * M₃ * (dx + dy) ^ 3 ≤
              2 * M₃ * (dx + dy) ^ 3 := by
            have : 0 ≤ M₃ * (dx + dy) ^ 3 := by positivity
            linarith
          rw [← add_div]
          exact div_le_div_of_nonneg_right hnum (mul_pos hdx hdy).le

/-- Second-order $y$-partial derivative accuracy $O((dx + dy)^3 / dy^2)$ of `wenoZQOptPoly` on
`eulerianCellCenterRect xi yj dx dy`. -/
theorem abs_partialDeriv2D_zero_two_optPoly_sub_le {u : ℝ × ℝ → ℝ} (xi yj : ℝ) {dx dy M₃ : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hM₃ : 0 ≤ M₃) (hu : ContDiff ℝ 3 u)
    (hder3 : ∀ l₁ l₂ : ℕ, l₁ + l₂ = 3 → ∀ q : ℝ × ℝ,
      |q.1 - xi| ≤ 3 / 2 * dx → |q.2 - yj| ≤ 3 / 2 * dy → |partialDeriv2D l₁ l₂ u q| ≤ M₃)
    {p : ℝ × ℝ} (hp : p ∈ eulerianCellCenterRect xi yj dx dy) :
    |partialDeriv2D 0 2 (wenoZQOptPoly xi yj dx dy (wenoZQStencilAvg xi yj dx dy u)) p -
        partialDeriv2D 0 2 u p| ≤
      3 * M₃ * (dx + dy) ^ 3 / dy ^ 2 := by
  let ubar := wenoZQStencilAvg xi yj dx dy u
  let aT := taylor2Coeffs u xi yj dx dy
  obtain ⟨_, _, _, _, _, h5⟩ := abs_optCoeffs_sub_taylor2Coeffs_le xi yj hdx hdy hM₃ hu hder3
  obtain ⟨_, _, hpx', hpy', hpx, hpy⟩ := mem_eulerianCellCenterRect_bounds hdx hdy hp
  have hpol : |partialDeriv2D 0 2 (wenoZQOptPoly xi yj dx dy ubar) p -
      partialDeriv2D 0 2 u (xi, yj)| ≤ (9 / 4) * M₃ * (dx + dy) ^ 3 / dy ^ 2 := by
    rw [wenoZQOptPoly_def, partialDeriv2D_zero_two_polyEval xi yj dx hdy.ne']
    have haT5 : 2 * aT 5 / dy ^ 2 = partialDeriv2D 0 2 u (xi, yj) := by
      simp only [aT, taylor2Coeffs_five]; field_simp [hdy.ne']
    rw [← haT5, ← sub_div, show 2 * wenoZQOptCoeffs ubar 5 - 2 * aT 5 =
      2 * (wenoZQOptCoeffs ubar 5 - aT 5) by ring, abs_div, abs_mul,
      abs_of_pos (sq_pos_of_pos hdy), show |(2 : ℝ)| = 2 by norm_num]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg dy)
    calc
      2 * |wenoZQOptCoeffs ubar 5 - aT 5| ≤ 2 * (2 * ((9 / 16) * M₃ * (dx + dy) ^ 3)) := by
          gcongr
      _ = (9 / 4) * M₃ * (dx + dy) ^ 3 := by ring
  have h02_cd : ContDiff ℝ 1 (partialDeriv2D 0 2 u) := by
    rw [show partialDeriv2D 0 2 u = partialDeriv2D 0 1 (partialDeriv2D 0 1 u) from
      funext fun q ↦ partialDeriv2D_02_eq q]
    exact contDiff_partial_y (n := 1) (contDiff_partial_y (n := 2) hu)
  have h02_der : ∀ q : ℝ × ℝ, |q.1 - xi| ≤ 3 / 2 * dx → |q.2 - yj| ≤ 3 / 2 * dy →
      |partialDeriv2D 1 0 (partialDeriv2D 0 2 u) q| ≤ M₃ ∧
        |partialDeriv2D 0 1 (partialDeriv2D 0 2 u) q| ≤ M₃ := fun q hqx hqy ↦ by
    have h1002 : partialDeriv2D 1 0 (partialDeriv2D 0 2 u) q = partialDeriv2D 1 2 u q := by
      simp only [partialDeriv2D_def, iteratedDeriv_zero, iteratedDeriv_one]
    rw [h1002, ← partialDeriv2D_03_eq]
    exact ⟨hder3 1 2 rfl q hqx hqy, hder3 0 3 rfl q hqx hqy⟩
  have hlip : |partialDeriv2D 0 2 u (xi, yj) - partialDeriv2D 0 2 u p| ≤
      (1 / 2) * M₃ * (dx + dy) ^ 3 / dy ^ 2 := by
    rw [abs_sub_comm]
    calc
      |partialDeriv2D 0 2 u p - partialDeriv2D 0 2 u (xi, yj)|
        ≤ M₃ * (|p.1 - xi| + |p.2 - yj|) :=
          abs_partialDeriv2D_lipschitz_box h02_cd hM₃ h02_der hpx hpy
      _ ≤ M₃ * (dx / 2 + dy / 2) := by gcongr
      _ = (1 / 2) * M₃ * (dx + dy) := by ring
      _ ≤ (1 / 2) * M₃ * (dx + dy) * ((dx + dy) / dy) ^ 2 := by
          have h1 : 1 ≤ ((dx + dy) / dy) ^ 2 :=
            one_le_pow₀ ((one_le_div hdy).mpr (by linarith))
          have hnn : 0 ≤ (1 / 2) * M₃ * (dx + dy) := by positivity
          calc
            (1 / 2) * M₃ * (dx + dy) = (1 / 2) * M₃ * (dx + dy) * 1 := by ring
            _ ≤ (1 / 2) * M₃ * (dx + dy) * ((dx + dy) / dy) ^ 2 := by gcongr
      _ = (1 / 2) * M₃ * (dx + dy) ^ 3 / dy ^ 2 := by ring
  calc
    |partialDeriv2D 0 2 (wenoZQOptPoly xi yj dx dy ubar) p - partialDeriv2D 0 2 u p|
      = |(partialDeriv2D 0 2 (wenoZQOptPoly xi yj dx dy ubar) p - partialDeriv2D 0 2 u (xi, yj)) +
          (partialDeriv2D 0 2 u (xi, yj) - partialDeriv2D 0 2 u p)| := by ring_nf
    _ ≤ |partialDeriv2D 0 2 (wenoZQOptPoly xi yj dx dy ubar) p - partialDeriv2D 0 2 u (xi, yj)| +
          |partialDeriv2D 0 2 u (xi, yj) - partialDeriv2D 0 2 u p| := abs_add_le _ _
    _ ≤ (9 / 4) * M₃ * (dx + dy) ^ 3 / dy ^ 2 + (1 / 2) * M₃ * (dx + dy) ^ 3 / dy ^ 2 :=
          add_le_add hpol hlip
    _ ≤ 3 * M₃ * (dx + dy) ^ 3 / dy ^ 2 := by
          have hnum : (9 / 4) * M₃ * (dx + dy) ^ 3 + (1 / 2) * M₃ * (dx + dy) ^ 3 ≤
              3 * M₃ * (dx + dy) ^ 3 := by
            have : 0 ≤ M₃ * (dx + dy) ^ 3 := by positivity
            linarith
          rw [← add_div]
          exact div_le_div_of_nonneg_right hnum (sq_nonneg dy)

end PolynomialErrorBounds

end Papers.arxiv_2406_01479
