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

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Taylor.Integral

/-!
# Five-Point Finite-Volume Diffusion Stencil and Fourth-Order Accuracy

Formalization of the 5-point fourth-order finite-volume second-derivative stencil, the bivariate
discrete Laplacian `fvLaplacian5Pt`, and the quantitative $\mathcal{O}(\Delta x^4 + \Delta y^4)$
cell-average accuracy theorem for $C^6$ functions (`arXiv:2406.01479v1`, Section 2.2.2 Step 1).

## Main declarations

* `Papers.arxiv_2406_01479.fivePointSecondDeriv`,
  `Papers.arxiv_2406_01479.fvLaplacian5Pt`,
  `Papers.arxiv_2406_01479.exactCellAvg`,
  `Papers.arxiv_2406_01479.exactLaplacian2D`,
  `Papers.arxiv_2406_01479.exactLaplacian2D_eq_laplacian`,
  `Papers.arxiv_2406_01479.abs_fvLaplacian5Pt_sub_exactCellAvg_le`.

## Source correspondence

* `method.tex` (lines 317--345, Section 2.2.2 Step 1): local 5-point fourth-order finite-volume
  Laplacian stencil and
  fourth-order truncation error bound.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_01479

section LocalStencil

/-- Five-point fourth-order finite-volume second-derivative stencil with uniform mesh spacing `h`:
`(-(1/12) uM2 + (4/3) uM1 - (5/2) u0 + (4/3) uP1 - (1/12) uP2) / h^2`. -/
noncomputable def fivePointSecondDeriv (h uM2 uM1 u0 uP1 uP2 : ℝ) : ℝ :=
  (-(1 / 12) * uM2 + (4 / 3) * uM1 - (5 / 2) * u0 + (4 / 3) * uP1 - (1 / 12) * uP2) / h ^ 2

theorem fivePointSecondDeriv_def (h uM2 uM1 u0 uP1 uP2 : ℝ) :
    fivePointSecondDeriv h uM2 uM1 u0 uP1 uP2 =
      (-(1 / 12) * uM2 + (4 / 3) * uM1 - (5 / 2) * u0 + (4 / 3) * uP1 - (1 / 12) * uP2) /
        h ^ 2 := rfl

@[grind =]
theorem fivePointSecondDeriv_zero_right (h : ℝ) : fivePointSecondDeriv h 0 0 0 0 0 = 0 := by
  simp [fivePointSecondDeriv_def]

@[simp, grind =]
theorem fivePointSecondDeriv_const (h c : ℝ) : fivePointSecondDeriv h c c c c c = 0 := by
  rw [fivePointSecondDeriv_def]; ring

theorem fivePointSecondDeriv_add (h aM2 aM1 a0 aP1 aP2 bM2 bM1 b0 bP1 bP2 : ℝ) :
    fivePointSecondDeriv h (aM2 + bM2) (aM1 + bM1) (a0 + b0) (aP1 + bP1) (aP2 + bP2) =
      fivePointSecondDeriv h aM2 aM1 a0 aP1 aP2 +
        fivePointSecondDeriv h bM2 bM1 b0 bP1 bP2 := by
  simp only [fivePointSecondDeriv_def]; ring

theorem fivePointSecondDeriv_smul (h c uM2 uM1 u0 uP1 uP2 : ℝ) :
    fivePointSecondDeriv h (c * uM2) (c * uM1) (c * u0) (c * uP1) (c * uP2) =
      c * fivePointSecondDeriv h uM2 uM1 u0 uP1 uP2 := by
  simp only [fivePointSecondDeriv_def]; ring

/-- Five-point fourth-order finite-volume discrete Laplacian `fvLaplacian5Pt` on uniform cells of
size `dx × dy` acting on cell-average array `U : ℤ → ℤ → ℝ`. -/
noncomputable def fvLaplacian5Pt (dx dy : ℝ) (U : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  fivePointSecondDeriv dx (U (i - 2) j) (U (i - 1) j) (U i j) (U (i + 1) j) (U (i + 2) j) +
    fivePointSecondDeriv dy (U i (j - 2)) (U i (j - 1)) (U i j) (U i (j + 1)) (U i (j + 2))

theorem fvLaplacian5Pt_def (dx dy : ℝ) (U : ℤ → ℤ → ℝ) (i j : ℤ) :
    fvLaplacian5Pt dx dy U i j =
      fivePointSecondDeriv dx (U (i - 2) j) (U (i - 1) j) (U i j) (U (i + 1) j) (U (i + 2) j) +
        fivePointSecondDeriv dy (U i (j - 2)) (U i (j - 1)) (U i j) (U i (j + 1))
          (U i (j + 2)) := rfl

@[simp, grind =]
theorem fvLaplacian5Pt_zero (dx dy : ℝ) (i j : ℤ) :
    fvLaplacian5Pt dx dy (fun _ _ ↦ 0) i j = 0 := by
  simp [fvLaplacian5Pt_def]

theorem fvLaplacian5Pt_const (dx dy c : ℝ) (i j : ℤ) :
    fvLaplacian5Pt dx dy (fun _ _ ↦ c) i j = 0 := by
  simp [fvLaplacian5Pt_def]

theorem fvLaplacian5Pt_add (dx dy : ℝ) (U V : ℤ → ℤ → ℝ) (i j : ℤ) :
    fvLaplacian5Pt dx dy (fun p q ↦ U p q + V p q) i j =
      fvLaplacian5Pt dx dy U i j + fvLaplacian5Pt dx dy V i j := by
  simp only [fvLaplacian5Pt_def, fivePointSecondDeriv_add]; ring

theorem fvLaplacian5Pt_smul (dx dy c : ℝ) (U : ℤ → ℤ → ℝ) (i j : ℤ) :
    fvLaplacian5Pt dx dy (fun p q ↦ c * U p q) i j = c * fvLaplacian5Pt dx dy U i j := by
  simp only [fvLaplacian5Pt_def, fivePointSecondDeriv_smul]; ring

/-- Exact cell average of `u : ℝ × ℝ → ℝ` over the uniform cell
`[i * dx, (i + 1) * dx] × [j * dy, (j + 1) * dy]`, scaled by `(dx * dy)⁻¹`. -/
noncomputable def exactCellAvg (dx dy : ℝ) (u : ℝ × ℝ → ℝ) (i j : ℤ) : ℝ :=
  (dx * dy)⁻¹ *
    ∫ x in ((i : ℝ) * dx)..(((i : ℝ) + 1) * dx),
      ∫ y in ((j : ℝ) * dy)..(((j : ℝ) + 1) * dy), u (x, y)

theorem exactCellAvg_def (dx dy : ℝ) (u : ℝ × ℝ → ℝ) (i j : ℤ) :
    exactCellAvg dx dy u i j =
      (dx * dy)⁻¹ *
        ∫ x in ((i : ℝ) * dx)..(((i : ℝ) + 1) * dx),
          ∫ y in ((j : ℝ) * dy)..(((j : ℝ) + 1) * dy), u (x, y) := rfl

/-- Classical 2D coordinate Laplacian `∂_x^2 u + ∂_y^2 u` of `u : ℝ × ℝ → ℝ`. -/
noncomputable def exactLaplacian2D (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  iteratedDeriv 2 (fun x ↦ u (x, p.2)) p.1 + iteratedDeriv 2 (fun y ↦ u (p.1, y)) p.2

theorem exactLaplacian2D_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    exactLaplacian2D u p =
      iteratedDeriv 2 (fun x ↦ u (x, p.2)) p.1 + iteratedDeriv 2 (fun y ↦ u (p.1, y)) p.2 := rfl

private lemma iteratedDeriv_two_comp_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : E → ℝ} (hU : ContDiff ℝ 2 U) (q v : E) :
    iteratedDeriv 2 (fun t : ℝ ↦ U (q + t • v)) 0 = iteratedFDeriv ℝ 2 U q ![v, v] := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    (hU.contDiffAt : ContDiffAt ℝ 2 U (q + (0 : ℝ) • v)).deriv_deriv_comp_add_smul]
  simp [iteratedFDeriv_two_apply]

/-- Equivalence between `exactLaplacian2D` on `ℝ × ℝ → ℝ` and Mathlib's `Δ` (`Laplacian.laplacian`)
on `EuclideanSpace ℝ (Fin 2) → ℝ` for any `ContDiff ℝ 2 u`. -/
theorem exactLaplacian2D_eq_laplacian {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 u) (p : ℝ × ℝ) :
    exactLaplacian2D u p =
      Laplacian.laplacian (fun v : EuclideanSpace ℝ (Fin 2) ↦ u (v 0, v 1))
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![p.1, p.2]) := by
  let e := EuclideanSpace.equiv (Fin 2) ℝ
  let U : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ u (v 0, v 1)
  have hU_cd : ContDiff ℝ 2 U := by
    have hp0 : ContDiff ℝ 2 (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0).contDiff.comp e.contDiff
    have hp1 : ContDiff ℝ 2 (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) :=
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1).contDiff.comp e.contDiff
    exact hu.comp (hp0.prodMk hp1)
  let q : EuclideanSpace ℝ (Fin 2) := e.symm ![p.1, p.2]
  have hq0 : q 0 = p.1 := rfl
  have hq1 : q 1 = p.2 := rfl
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hx_eq : (fun x : ℝ ↦ u (x, p.2)) = fun x : ℝ ↦ U (q + (x - p.1) • b 0) := by
    ext x; simp [U, b, EuclideanSpace.basisFun_apply, hq0, hq1]
  have hy_eq : (fun y : ℝ ↦ u (p.1, y)) = fun y : ℝ ↦ U (q + (y - p.2) • b 1) := by
    ext y; simp [U, b, EuclideanSpace.basisFun_apply, hq0, hq1]
  have hx2 : iteratedDeriv 2 (fun x : ℝ ↦ u (x, p.2)) p.1 = iteratedFDeriv ℝ 2 U q ![b 0, b 0] := by
    rw [hx_eq, show (fun s : ℝ ↦ U (q + (s - p.1) • b 0)) =
        fun s : ℝ ↦ (fun t : ℝ ↦ U (q + t • b 0)) (s + -p.1) from funext fun s ↦ by
      simp [sub_eq_add_neg], iteratedDeriv_comp_add_const (f := fun t : ℝ ↦ U (q + t • b 0))]
    simpa [add_neg_cancel] using iteratedDeriv_two_comp_add_smul hU_cd q (b 0)
  have hy2 : iteratedDeriv 2 (fun y : ℝ ↦ u (p.1, y)) p.2 = iteratedFDeriv ℝ 2 U q ![b 1, b 1] := by
    rw [hy_eq, show (fun s : ℝ ↦ U (q + (s - p.2) • b 1)) =
        fun s : ℝ ↦ (fun t : ℝ ↦ U (q + t • b 1)) (s + -p.2) from funext fun s ↦ by
      simp [sub_eq_add_neg], iteratedDeriv_comp_add_const (f := fun t : ℝ ↦ U (q + t • b 1))]
    simpa [add_neg_cancel] using iteratedDeriv_two_comp_add_smul hU_cd q (b 1)
  have h_lap : Laplacian.laplacian U q =
      iteratedFDeriv ℝ 2 U q ![b 0, b 0] + iteratedFDeriv ℝ 2 U q ![b 1, b 1] := by
    have h := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis U b) q
    simpa [Fin.sum_univ_two] using h
  rw [exactLaplacian2D_def, hx2, hy2, h_lap]

/-! #### 1.1 Quantitative Fourth-Order Error Estimate for $C^6$ Functions -/

private noncomputable def avg1D (h : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  h⁻¹ * ∫ s in t..(t + h), f s

private lemma taylor_deg5_integral_pos {f : ℝ → ℝ} (hf : ContDiff ℝ 6 f) (x h : ℝ)
    {k : ℝ} (hk : 0 < k) :
    f (x + k * h) - ∑ r ∈ Finset.range 6, ((r.factorial : ℝ)⁻¹ * (k * h) ^ r *
        iteratedDeriv r f x) =
      (h ^ 6 / 120) * ∫ s in (0 : ℝ)..k, (k - s) ^ 5 * iteratedDeriv 6 f (x + s * h) := by
  have htay := map_add_eq_sum_add_integral_iteratedFDeriv (f := f) (x := x) (y := k * h) (n := 5)
    (fun _ _ ↦ hf.contDiffAt)
  have hsum_eq : (∑ r ∈ Finset.range 6, (r.factorial : ℝ)⁻¹ •
        iteratedFDeriv ℝ r f x (fun _ ↦ k * h)) =
      ∑ r ∈ Finset.range 6, ((r.factorial : ℝ)⁻¹ * (k * h) ^ r * iteratedDeriv r f x) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const, Finset.card_fin,
      smul_eq_mul, smul_eq_mul]; ring
  have hint_eq : ((Nat.factorial 5 : ℕ) : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1,
        (1 - t) ^ 5 • iteratedFDeriv ℝ 6 f (x + t • (k * h)) (fun _ ↦ k * h) =
      (h ^ 6 / 120) * ∫ s in (0 : ℝ)..k, (k - s) ^ 5 * iteratedDeriv 6 f (x + s * h) := by
    have hin : (fun t : ℝ ↦ (1 - t) ^ 5 •
          iteratedFDeriv ℝ 6 f (x + t • (k * h)) (fun _ ↦ k * h)) =
        fun t : ℝ ↦ (k * h) ^ 6 * ((1 - t) ^ 5 * iteratedDeriv 6 f (x + (t * k) * h)) := by
      ext t
      rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const, Finset.card_fin,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_assoc t k h]; ring
    rw [hin, intervalIntegral.integral_const_mul, smul_eq_mul]
    have hsub : ∫ t in (0 : ℝ)..1, (1 - t) ^ 5 * iteratedDeriv 6 f (x + (t * k) * h) =
        k⁻¹ * ∫ s in (0 : ℝ)..k, (1 - s / k) ^ 5 * iteratedDeriv 6 f (x + s * h) := by
      have hcomp := intervalIntegral.integral_comp_mul_right
        (f := fun s : ℝ ↦ (1 - s / k) ^ 5 * iteratedDeriv 6 f (x + s * h)) hk.ne' (a := 0) (b := 1)
      simpa [mul_div_cancel_right₀ _ hk.ne', zero_mul, one_mul] using hcomp
    have hpow : ∫ s in (0 : ℝ)..k, (1 - s / k) ^ 5 * iteratedDeriv 6 f (x + s * h) =
        (k ^ 5)⁻¹ * ∫ s in (0 : ℝ)..k, (k - s) ^ 5 * iteratedDeriv 6 f (x + s * h) := by
      have heq : (fun s : ℝ ↦ (1 - s / k) ^ 5 * iteratedDeriv 6 f (x + s * h)) =
          fun s : ℝ ↦ (k ^ 5)⁻¹ * ((k - s) ^ 5 * iteratedDeriv 6 f (x + s * h)) := by
        ext s; rw [show 1 - s / k = k⁻¹ * (k - s) by field_simp [hk.ne'], mul_pow, inv_pow]; ring
      rw [heq, intervalIntegral.integral_const_mul]
    rw [hsub, hpow, show (Nat.factorial 5 : ℝ) = 120 by norm_num [Nat.factorial]]
    have hcoeff : (120 : ℝ)⁻¹ * (k * h) ^ 6 * k⁻¹ * (k ^ 5)⁻¹ = h ^ 6 / 120 := by
      rw [mul_pow]; field_simp [hk.ne']
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hcoeff]
  rw [htay, hsum_eq, hint_eq]; ring

private lemma taylor_deg5_integral_neg {f : ℝ → ℝ} (hf : ContDiff ℝ 6 f) (x h : ℝ)
    {k : ℝ} (hk : 0 < k) :
    f (x - k * h) - ∑ r ∈ Finset.range 6, ((r.factorial : ℝ)⁻¹ * (-k * h) ^ r *
        iteratedDeriv r f x) =
      (h ^ 6 / 120) * ∫ s in (0 : ℝ)..k, (k - s) ^ 5 * iteratedDeriv 6 f (x - s * h) := by
  have ht := taylor_deg5_integral_pos (hf.comp contDiff_neg) (-x) h hk
  dsimp only [Function.comp_def] at ht
  have hid_neg : ∀ (r : ℕ) (z : ℝ), iteratedDeriv r (fun y : ℝ ↦ f (-y)) z =
      (-1 : ℝ) ^ r * iteratedDeriv r f (-z) := fun r z ↦ by
    simpa [smul_eq_mul] using iteratedDeriv_comp_neg r f z
  have hleft : f (-(-x + k * h)) = f (x - k * h) := by congr 1; ring
  have hsum : (∑ r ∈ Finset.range 6, (r.factorial : ℝ)⁻¹ * (k * h) ^ r *
        iteratedDeriv r (fun y : ℝ ↦ f (-y)) (-x)) =
      ∑ r ∈ Finset.range 6, ((r.factorial : ℝ)⁻¹ * (-k * h) ^ r * iteratedDeriv r f x) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hid_neg r (-x), neg_neg, show (-k * h) ^ r = (k * h) ^ r * (-1 : ℝ) ^ r by
      rw [show -k * h = (k * h) * (-1) by ring, mul_pow]]; ring
  have hint_neg :
      ∫ s in (0 : ℝ)..k, (k - s) ^ 5 * iteratedDeriv 6 (fun y : ℝ ↦ f (-y)) (-x + s * h) =
        ∫ s in (0 : ℝ)..k, (k - s) ^ 5 * iteratedDeriv 6 f (x - s * h) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [hid_neg 6 (-x + s * h), show (-1 : ℝ) ^ 6 = 1 by norm_num, one_mul,
      show -(-x + s * h) = x - s * h by ring]
  rw [hleft, hsum, hint_neg] at ht; exact ht

private lemma taylor_deg5_integral_sym {f : ℝ → ℝ} (hf : ContDiff ℝ 6 f) (x h : ℝ)
    {k : ℝ} (hk : 0 < k) :
    f (x + k * h) + f (x - k * h) =
      2 * f x + (k * h) ^ 2 * iteratedDeriv 2 f x + (k * h) ^ 4 / 12 * iteratedDeriv 4 f x +
        (h ^ 6 / 120) * ∫ s in (0 : ℝ)..k,
          (k - s) ^ 5 * (iteratedDeriv 6 f (x + s * h) + iteratedDeriv 6 f (x - s * h)) := by
  have hp := eq_add_of_sub_eq (taylor_deg5_integral_pos hf x h hk)
  have hm := eq_add_of_sub_eq (taylor_deg5_integral_neg hf x h hk)
  have hi1 : IntervalIntegrable (fun s ↦ (k - s) ^ 5 * iteratedDeriv 6 f (x + s * h))
      MeasureTheory.volume 0 k :=
    (((continuous_const.sub continuous_id).pow 5).mul
      ((hf.continuous_iteratedDeriv 6 le_rfl).comp
        (continuous_const.add (continuous_id.mul continuous_const)))).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun s ↦ (k - s) ^ 5 * iteratedDeriv 6 f (x - s * h))
      MeasureTheory.volume 0 k :=
    (((continuous_const.sub continuous_id).pow 5).mul
      ((hf.continuous_iteratedDeriv 6 le_rfl).comp
        (continuous_const.sub (continuous_id.mul continuous_const)))).intervalIntegrable _ _
  have hsum_int :
      (∫ s in (0 : ℝ)..k, (k - s) ^ 5 * iteratedDeriv 6 f (x + s * h)) +
        ∫ s in (0 : ℝ)..k, (k - s) ^ 5 * iteratedDeriv 6 f (x - s * h) =
      ∫ s in (0 : ℝ)..k,
        (k - s) ^ 5 * (iteratedDeriv 6 f (x + s * h) + iteratedDeriv 6 f (x - s * h)) := by
    rw [← intervalIntegral.integral_add hi1 hi2]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [hp, hm]
  calc ((h ^ 6 / 120 * ∫ s in (0 : ℝ)..k, (k - s) ^ 5 * iteratedDeriv 6 f (x + s * h)) +
          ∑ r ∈ Finset.range 6, (r.factorial : ℝ)⁻¹ * (k * h) ^ r * iteratedDeriv r f x) +
        ((h ^ 6 / 120 * ∫ s in (0 : ℝ)..k, (k - s) ^ 5 * iteratedDeriv 6 f (x - s * h)) +
          ∑ r ∈ Finset.range 6, (r.factorial : ℝ)⁻¹ * (-k * h) ^ r * iteratedDeriv r f x)
      = (∑ r ∈ Finset.range 6, (r.factorial : ℝ)⁻¹ * (k * h) ^ r * iteratedDeriv r f x +
          ∑ r ∈ Finset.range 6, (r.factorial : ℝ)⁻¹ * (-k * h) ^ r * iteratedDeriv r f x) +
          (h ^ 6 / 120) * ((∫ s in (0 : ℝ)..k, (k - s) ^ 5 * iteratedDeriv 6 f (x + s * h)) +
            ∫ s in (0 : ℝ)..k, (k - s) ^ 5 * iteratedDeriv 6 f (x - s * h)) := by ring
    _ = 2 * f x + (k * h) ^ 2 * iteratedDeriv 2 f x + (k * h) ^ 4 / 12 * iteratedDeriv 4 f x +
          (h ^ 6 / 120) * ∫ s in (0 : ℝ)..k,
            (k - s) ^ 5 * (iteratedDeriv 6 f (x + s * h) + iteratedDeriv 6 f (x - s * h)) := by
        rw [hsum_int]; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          zero_add, iteratedDeriv_zero]; norm_num [Nat.factorial]; ring

private lemma peano_fivePointSecondDeriv {f : ℝ → ℝ} {h : ℝ} (hh : h ≠ 0) (hf : ContDiff ℝ 6 f)
    (x : ℝ) :
    fivePointSecondDeriv h (f (x - 2 * h)) (f (x - h)) (f x) (f (x + h)) (f (x + 2 * h)) -
        iteratedDeriv 2 f x =
      (h ^ 4 / 120) *
        ((∫ s in (0 : ℝ)..1,
            (-(1 / 12 : ℝ) * (2 - s) ^ 5 + (4 / 3 : ℝ) * (1 - s) ^ 5) *
              (iteratedDeriv 6 f (x + s * h) + iteratedDeriv 6 f (x - s * h))) +
          ∫ s in (1 : ℝ)..2,
            (-(1 / 12 : ℝ) * (2 - s) ^ 5) *
              (iteratedDeriv 6 f (x + s * h) + iteratedDeriv 6 f (x - s * h))) := by
  let g : ℝ → ℝ := fun s ↦ iteratedDeriv 6 f (x + s * h) + iteratedDeriv 6 f (x - s * h)
  have hg_cont : Continuous g :=
    ((hf.continuous_iteratedDeriv 6 le_rfl).comp
      (continuous_const.add (continuous_id.mul continuous_const))).add
      ((hf.continuous_iteratedDeriv 6 le_rfl).comp
        (continuous_const.sub (continuous_id.mul continuous_const)))
  have hi_g : ∀ k a b : ℝ, IntervalIntegrable (fun s ↦ (k - s) ^ 5 * g s)
      MeasureTheory.volume a b := fun k a b ↦
    (((continuous_const.sub continuous_id).pow 5).mul hg_cont).intervalIntegrable _ _
  have hsplit2 : ∫ s in (0 : ℝ)..2, (2 - s) ^ 5 * g s =
      (∫ s in (0 : ℝ)..1, (2 - s) ^ 5 * g s) + ∫ s in (1 : ℝ)..2, (2 - s) ^ 5 * g s :=
    (intervalIntegral.integral_add_adjacent_intervals (hi_g 2 0 1) (hi_g 2 1 2)).symm
  have hcomb01 : (-(1 / 12 : ℝ) * ∫ s in (0 : ℝ)..1, (2 - s) ^ 5 * g s) +
        ((4 / 3 : ℝ) * ∫ s in (0 : ℝ)..1, (1 - s) ^ 5 * g s) =
      ∫ s in (0 : ℝ)..1, (-(1 / 12 : ℝ) * (2 - s) ^ 5 + (4 / 3 : ℝ) * (1 - s) ^ 5) * g s := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hi_g 2 0 1).const_mul _) ((hi_g 1 0 1).const_mul _)]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  have hcomb12 : -(1 / 12 : ℝ) * ∫ s in (1 : ℝ)..2, (2 - s) ^ 5 * g s =
      ∫ s in (1 : ℝ)..2, (-(1 / 12 : ℝ) * (2 - s) ^ 5) * g s := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  have h2 := taylor_deg5_integral_sym hf x h (k := 2) (by norm_num)
  have h1 := taylor_deg5_integral_sym hf x h (k := 1) (by norm_num)
  rw [one_mul] at h1
  set I2 := ∫ s in (0 : ℝ)..2, (2 - s) ^ 5 * g s
  set I1 := ∫ s in (0 : ℝ)..1, (1 - s) ^ 5 * g s
  change f (x + 2 * h) + f (x - 2 * h) =
    2 * f x + (2 * h) ^ 2 * iteratedDeriv 2 f x + (2 * h) ^ 4 / 12 * iteratedDeriv 4 f x +
      (h ^ 6 / 120) * I2 at h2
  change f (x + h) + f (x - h) =
    2 * f x + h ^ 2 * iteratedDeriv 2 f x + h ^ 4 / 12 * iteratedDeriv 4 f x +
      (h ^ 6 / 120) * I1 at h1
  rw [fivePointSecondDeriv_def]
  calc (-(1 / 12) * f (x - 2 * h) + (4 / 3) * f (x - h) - (5 / 2) * f x +
        (4 / 3) * f (x + h) - (1 / 12) * f (x + 2 * h)) / h ^ 2 - iteratedDeriv 2 f x
      = (-(1 / 12) * (f (x + 2 * h) + f (x - 2 * h)) +
          (4 / 3) * (f (x + h) + f (x - h)) - (5 / 2) * f x) / h ^ 2 - iteratedDeriv 2 f x := by
        ring
    _ = (h ^ 4 / 120) * (-(1 / 12 : ℝ) * I2 + (4 / 3 : ℝ) * I1) := by
        rw [h2, h1]; field_simp [hh]; ring
    _ = (h ^ 4 / 120) *
          ((∫ s in (0 : ℝ)..1,
              (-(1 / 12 : ℝ) * (2 - s) ^ 5 + (4 / 3 : ℝ) * (1 - s) ^ 5) * g s) +
            ∫ s in (1 : ℝ)..2, (-(1 / 12 : ℝ) * (2 - s) ^ 5) * g s) := by
        dsimp only [I2, I1] at *; rw [hsplit2]; congr 1; linarith [hcomb01, hcomb12]

private lemma abs_fivePointSecondDeriv_sub_le {f : ℝ → ℝ} {h M₆ : ℝ}
    (hh : 0 < h) (hf : ContDiff ℝ 6 f) (x : ℝ)
    (hM6 : ∀ s ∈ Set.Icc (x - 2 * h) (x + 2 * h), |iteratedDeriv 6 f s| ≤ M₆) :
    |fivePointSecondDeriv h (f (x - 2 * h)) (f (x - h)) (f x) (f (x + h)) (f (x + 2 * h)) -
        iteratedDeriv 2 f x| ≤ (M₆ / 90) * h ^ 4 := by
  let g : ℝ → ℝ := fun s ↦ iteratedDeriv 6 f (x + s * h) + iteratedDeriv 6 f (x - s * h)
  have hg_cont : Continuous g :=
    ((hf.continuous_iteratedDeriv 6 le_rfl).comp
      (continuous_const.add (continuous_id.mul continuous_const))).add
      ((hf.continuous_iteratedDeriv 6 le_rfl).comp
        (continuous_const.sub (continuous_id.mul continuous_const)))
  have hg_bound : ∀ s ∈ Set.Icc (0 : ℝ) 2, |g s| ≤ 2 * M₆ := fun s hs ↦ by
    have hsp : x + s * h ∈ Set.Icc (x - 2 * h) (x + 2 * h) :=
      ⟨by nlinarith [hs.1, hh], by nlinarith [hs.2, hh]⟩
    have hsm : x - s * h ∈ Set.Icc (x - 2 * h) (x + 2 * h) :=
      ⟨by nlinarith [hs.2, hh], by nlinarith [hs.1, hh]⟩
    exact (abs_add_le _ _).trans (by linarith [hM6 (x + s * h) hsp, hM6 (x - s * h) hsm])
  have hK01_nonpos : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      -(1 / 12 : ℝ) * (2 - s) ^ 5 + (4 / 3 : ℝ) * (1 - s) ^ 5 ≤ 0 := fun s hs ↦ by
    have hpow : (2 * (1 - s)) ^ 5 ≤ (2 - s) ^ 5 :=
      pow_le_pow_left₀ (by linarith [hs.2]) (by linarith [hs.1]) 5
    linarith [pow_nonneg (sub_nonneg.mpr hs.2) 5,
      show (2 * (1 - s)) ^ 5 = 32 * (1 - s) ^ 5 by ring]
  have hK12_nonpos : ∀ s ∈ Set.Icc (1 : ℝ) 2, -(1 / 12 : ℝ) * (2 - s) ^ 5 ≤ 0 := fun s hs ↦ by
    linarith [pow_nonneg (sub_nonneg.mpr hs.2) 5]
  have hi_01_abs :
      |∫ s in (0 : ℝ)..1, (-(1 / 12 : ℝ) * (2 - s) ^ 5 + (4 / 3 : ℝ) * (1 - s) ^ 5) * g s| ≤
        ∫ s in (0 : ℝ)..1, ((1 / 12 : ℝ) * (2 - s) ^ 5 - (4 / 3 : ℝ) * (1 - s) ^ 5) * (2 * M₆) := by
    refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num : (0 : ℝ) ≤ 1)).trans ?_
    refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ fun s hs ↦ ?_
    · exact ((((continuous_const.mul ((continuous_const.sub continuous_id).pow 5)).add
        (continuous_const.mul ((continuous_const.sub continuous_id).pow 5))).mul
        hg_cont).abs).intervalIntegrable _ _
    · exact (((continuous_const.mul ((continuous_const.sub continuous_id).pow 5)).sub
        (continuous_const.mul ((continuous_const.sub continuous_id).pow 5))).mul
        continuous_const).intervalIntegrable _ _
    · rw [abs_mul, abs_of_nonpos (hK01_nonpos s hs)]
      calc -(-(1 / 12 : ℝ) * (2 - s) ^ 5 + (4 / 3 : ℝ) * (1 - s) ^ 5) * |g s|
          ≤ -(-(1 / 12 : ℝ) * (2 - s) ^ 5 + (4 / 3 : ℝ) * (1 - s) ^ 5) * (2 * M₆) :=
            mul_le_mul_of_nonneg_left (hg_bound s ⟨hs.1, by linarith [hs.2]⟩)
              (neg_nonneg.mpr (hK01_nonpos s hs))
        _ = ((1 / 12 : ℝ) * (2 - s) ^ 5 - (4 / 3 : ℝ) * (1 - s) ^ 5) * (2 * M₆) := by ring
  have hi_12_abs :
      |∫ s in (1 : ℝ)..2, (-(1 / 12 : ℝ) * (2 - s) ^ 5) * g s| ≤
        ∫ s in (1 : ℝ)..2, ((1 / 12 : ℝ) * (2 - s) ^ 5) * (2 * M₆) := by
    refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num : (1 : ℝ) ≤ 2)).trans ?_
    refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ fun s hs ↦ ?_
    · exact (((continuous_const.mul ((continuous_const.sub continuous_id).pow 5)).mul
        hg_cont).abs).intervalIntegrable _ _
    · exact ((continuous_const.mul ((continuous_const.sub continuous_id).pow 5)).mul
        continuous_const).intervalIntegrable _ _
    · rw [abs_mul, abs_of_nonpos (hK12_nonpos s hs)]
      calc -(-(1 / 12 : ℝ) * (2 - s) ^ 5) * |g s|
          ≤ -(-(1 / 12 : ℝ) * (2 - s) ^ 5) * (2 * M₆) :=
            mul_le_mul_of_nonneg_left (hg_bound s ⟨by linarith [hs.1], hs.2⟩)
              (neg_nonneg.mpr (hK12_nonpos s hs))
        _ = ((1 / 12 : ℝ) * (2 - s) ^ 5) * (2 * M₆) := by ring
  have hint_sub : ∀ (c a b : ℝ),
      ∫ s in a..b, (c - s) ^ 5 = ((c - a) ^ 6 - (c - b) ^ 6) / 6 := fun c a b ↦ by
    have hc := intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ 5) c (a := a) (b := b)
    rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ ((hasDerivAt_pow 6 x).div_const 6).congr_deriv (by ring))
      ((continuous_pow 5).intervalIntegrable _ _)]; ring
  have heval01 :
      ∫ s in (0 : ℝ)..1, ((1 / 12 : ℝ) * (2 - s) ^ 5 - (4 / 3 : ℝ) * (1 - s) ^ 5) * (2 * M₆) =
        (47 / 36 : ℝ) * M₆ := by
    have hi1 : IntervalIntegrable (fun s : ℝ ↦ (1 / 12 : ℝ) * (2 - s) ^ 5)
        MeasureTheory.volume 0 1 :=
      (continuous_const.mul ((continuous_const.sub continuous_id).pow 5)).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun s : ℝ ↦ (4 / 3 : ℝ) * (1 - s) ^ 5)
        MeasureTheory.volume 0 1 :=
      (continuous_const.mul ((continuous_const.sub continuous_id).pow 5)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hint_sub 2 0 1, hint_sub 1 0 1]; ring
  have heval12 :
      ∫ s in (1 : ℝ)..2, ((1 / 12 : ℝ) * (2 - s) ^ 5) * (2 * M₆) = (1 / 36 : ℝ) * M₆ := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, hint_sub 2 1 2]
    ring
  rw [peano_fivePointSecondDeriv hh.ne' hf x, abs_mul, abs_of_pos (by positivity : 0 < h ^ 4 / 120)]
  have hsum_abs := (abs_add_le _ _).trans (add_le_add (hi_01_abs.trans_eq heval01)
    (hi_12_abs.trans_eq heval12))
  calc (h ^ 4 / 120) * |(∫ s in (0 : ℝ)..1,
          (-(1 / 12 : ℝ) * (2 - s) ^ 5 + (4 / 3 : ℝ) * (1 - s) ^ 5) * g s) +
          ∫ s in (1 : ℝ)..2, (-(1 / 12 : ℝ) * (2 - s) ^ 5) * g s|
      ≤ (h ^ 4 / 120) * ((47 / 36 : ℝ) * M₆ + (1 / 36 : ℝ) * M₆) :=
        mul_le_mul_of_nonneg_left hsum_abs (by positivity)
    _ = (M₆ / 90) * h ^ 4 := by ring

private lemma avg1D_eq_integral_unit {h : ℝ} (hh : h ≠ 0) (g : ℝ → ℝ) (t : ℝ) :
    avg1D h g t = ∫ u in (0 : ℝ)..1, g (t + u * h) := by
  rw [avg1D]
  have hc := intervalIntegral.integral_comp_add_mul (f := g) hh t (a := 0) (b := 1)
  simp only [mul_zero, add_zero, mul_one, smul_eq_mul] at hc
  rw [← hc]; exact intervalIntegral.integral_congr fun u _ ↦ by rw [mul_comm h u]

private lemma continuous_fivePoint_err {f : ℝ → ℝ} (hf : ContDiff ℝ 6 f) (x₀ h : ℝ) :
    Continuous fun u : ℝ ↦
      |fivePointSecondDeriv h
          (f ((x₀ + u * h) - 2 * h)) (f ((x₀ + u * h) - h)) (f (x₀ + u * h))
          (f ((x₀ + u * h) + h)) (f ((x₀ + u * h) + 2 * h)) -
        iteratedDeriv 2 f (x₀ + u * h)| := by
  have hshift : ∀ a : ℝ, Continuous fun u : ℝ ↦ f (x₀ + u * h + a) := fun a ↦
    hf.continuous.comp
      ((continuous_const.add (continuous_id.mul continuous_const)).add continuous_const)
  have h0 : Continuous fun u : ℝ ↦ f (x₀ + u * h) :=
    hf.continuous.comp (continuous_const.add (continuous_id.mul continuous_const))
  have hm2 : Continuous fun u : ℝ ↦ f ((x₀ + u * h) - 2 * h) := by
    simpa only [sub_eq_add_neg] using hshift (-(2 * h))
  have hm1 : Continuous fun u : ℝ ↦ f ((x₀ + u * h) - h) := by
    simpa only [sub_eq_add_neg] using hshift (-h)
  have hd2 : Continuous fun u : ℝ ↦ iteratedDeriv 2 f (x₀ + u * h) :=
    (hf.continuous_iteratedDeriv 2 (by norm_num)).comp
      (continuous_const.add (continuous_id.mul continuous_const))
  refine Continuous.abs ?_
  simp only [fivePointSecondDeriv_def]
  exact (((((((continuous_const.mul hm2).add (continuous_const.mul hm1)).sub
    (continuous_const.mul h0)).add (continuous_const.mul (hshift h))).sub
    (continuous_const.mul (hshift (2 * h)))).div_const _).sub hd2)

private lemma abs_fivePointSecondDeriv_avg1D_sub_le {f : ℝ → ℝ} {h M₆ : ℝ}
    (hh : 0 < h) (hf : ContDiff ℝ 6 f) (x₀ : ℝ)
    (hM6 : ∀ s ∈ Set.Icc (x₀ - 2 * h) (x₀ + 3 * h), |iteratedDeriv 6 f s| ≤ M₆) :
    |fivePointSecondDeriv h
        (avg1D h f (x₀ - 2 * h)) (avg1D h f (x₀ - h)) (avg1D h f x₀)
        (avg1D h f (x₀ + h)) (avg1D h f (x₀ + 2 * h)) -
      avg1D h (iteratedDeriv 2 f) x₀| ≤ (M₆ / 90) * h ^ 4 := by
  have hint_shift : ∀ (g : ℝ → ℝ) (hg : Continuous g) (t : ℝ),
      IntervalIntegrable (fun u : ℝ ↦ g (t + u * h)) MeasureTheory.volume 0 1 := fun g hg t ↦
    (hg.comp (continuous_const.add (continuous_id.mul continuous_const))).intervalIntegrable _ _
  have hdiff_eq :
      fivePointSecondDeriv h
          (avg1D h f (x₀ - 2 * h)) (avg1D h f (x₀ - h)) (avg1D h f x₀)
          (avg1D h f (x₀ + h)) (avg1D h f (x₀ + 2 * h)) -
        avg1D h (iteratedDeriv 2 f) x₀ =
      ∫ u in (0 : ℝ)..1,
        (fivePointSecondDeriv h
            (f ((x₀ + u * h) - 2 * h)) (f ((x₀ + u * h) - h)) (f (x₀ + u * h))
            (f ((x₀ + u * h) + h)) (f ((x₀ + u * h) + 2 * h)) -
          iteratedDeriv 2 f (x₀ + u * h)) := by
    rw [avg1D_eq_integral_unit hh.ne' f (x₀ - 2 * h), avg1D_eq_integral_unit hh.ne' f (x₀ - h),
      avg1D_eq_integral_unit hh.ne' f x₀, avg1D_eq_integral_unit hh.ne' f (x₀ + h),
      avg1D_eq_integral_unit hh.ne' f (x₀ + 2 * h),
      avg1D_eq_integral_unit hh.ne' (iteratedDeriv 2 f) x₀]
    have hpt : ∀ u : ℝ,
        fivePointSecondDeriv h
            (f ((x₀ + u * h) - 2 * h)) (f ((x₀ + u * h) - h)) (f (x₀ + u * h))
            (f ((x₀ + u * h) + h)) (f ((x₀ + u * h) + 2 * h)) -
          iteratedDeriv 2 f (x₀ + u * h) =
        ((-(1 / 12) * (h ^ 2)⁻¹) * f (x₀ - 2 * h + u * h) +
          ((4 / 3) * (h ^ 2)⁻¹) * f (x₀ - h + u * h) -
          ((5 / 2) * (h ^ 2)⁻¹) * f (x₀ + u * h) +
          ((4 / 3) * (h ^ 2)⁻¹) * f (x₀ + h + u * h) -
          ((1 / 12) * (h ^ 2)⁻¹) * f (x₀ + 2 * h + u * h)) -
          iteratedDeriv 2 f (x₀ + u * h) := fun u ↦ by
      simp only [fivePointSecondDeriv_def]
      rw [show (x₀ + u * h) - 2 * h = x₀ - 2 * h + u * h by ring,
        show (x₀ + u * h) - h = x₀ - h + u * h by ring,
        show (x₀ + u * h) + h = x₀ + h + u * h by ring,
        show (x₀ + u * h) + 2 * h = x₀ + 2 * h + u * h by ring]; ring
    have hm2 := (hint_shift f hf.continuous (x₀ - 2 * h)).const_mul (-(1 / 12) * (h ^ 2)⁻¹)
    have hm1 := (hint_shift f hf.continuous (x₀ - h)).const_mul ((4 / 3) * (h ^ 2)⁻¹)
    have h0 := (hint_shift f hf.continuous x₀).const_mul ((5 / 2) * (h ^ 2)⁻¹)
    have hp1 := (hint_shift f hf.continuous (x₀ + h)).const_mul ((4 / 3) * (h ^ 2)⁻¹)
    have hp2 := (hint_shift f hf.continuous (x₀ + 2 * h)).const_mul ((1 / 12) * (h ^ 2)⁻¹)
    have hd2 := hint_shift _ (hf.continuous_iteratedDeriv 2 (by norm_num)) x₀
    have hsum_int :
        (∫ u in (0 : ℝ)..1,
          ((-(1 / 12) * (h ^ 2)⁻¹) * f (x₀ - 2 * h + u * h) +
            ((4 / 3) * (h ^ 2)⁻¹) * f (x₀ - h + u * h) -
            ((5 / 2) * (h ^ 2)⁻¹) * f (x₀ + u * h) +
            ((4 / 3) * (h ^ 2)⁻¹) * f (x₀ + h + u * h) -
            ((1 / 12) * (h ^ 2)⁻¹) * f (x₀ + 2 * h + u * h)) -
            iteratedDeriv 2 f (x₀ + u * h)) =
        fivePointSecondDeriv h
            (∫ u in (0 : ℝ)..1, f (x₀ - 2 * h + u * h))
            (∫ u in (0 : ℝ)..1, f (x₀ - h + u * h))
            (∫ u in (0 : ℝ)..1, f (x₀ + u * h))
            (∫ u in (0 : ℝ)..1, f (x₀ + h + u * h))
            (∫ u in (0 : ℝ)..1, f (x₀ + 2 * h + u * h)) -
          ∫ u in (0 : ℝ)..1, iteratedDeriv 2 f (x₀ + u * h) := by
      rw [intervalIntegral.integral_sub ((((hm2.add hm1).sub h0).add hp1).sub hp2) hd2,
        intervalIntegral.integral_sub (((hm2.add hm1).sub h0).add hp1) hp2,
        intervalIntegral.integral_add ((hm2.add hm1).sub h0) hp1,
        intervalIntegral.integral_sub (hm2.add hm1) h0, intervalIntegral.integral_add hm2 hm1]
      simp only [intervalIntegral.integral_const_mul, fivePointSecondDeriv_def]; ring
    rw [← hsum_int]; exact intervalIntegral.integral_congr fun u _ ↦ (hpt u).symm
  rw [hdiff_eq]
  have hpt_bound : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |fivePointSecondDeriv h
          (f ((x₀ + u * h) - 2 * h)) (f ((x₀ + u * h) - h)) (f (x₀ + u * h))
          (f ((x₀ + u * h) + h)) (f ((x₀ + u * h) + 2 * h)) -
        iteratedDeriv 2 f (x₀ + u * h)| ≤ (M₆ / 90) * h ^ 4 := fun u hu ↦ by
    refine abs_fivePointSecondDeriv_sub_le hh hf (x₀ + u * h) fun s hs ↦ hM6 s ?_
    exact ⟨by nlinarith [hs.1, hu.1, hh], by nlinarith [hs.2, hu.2, hh]⟩
  have hmono : |∫ u in (0 : ℝ)..1, fivePointSecondDeriv h
          (f ((x₀ + u * h) - 2 * h)) (f ((x₀ + u * h) - h)) (f (x₀ + u * h))
          (f ((x₀ + u * h) + h)) (f ((x₀ + u * h) + 2 * h)) -
        iteratedDeriv 2 f (x₀ + u * h)| ≤
      ∫ u in (0 : ℝ)..1, |fivePointSecondDeriv h
          (f ((x₀ + u * h) - 2 * h)) (f ((x₀ + u * h) - h)) (f (x₀ + u * h))
          (f ((x₀ + u * h) + h)) (f ((x₀ + u * h) + 2 * h)) -
        iteratedDeriv 2 f (x₀ + u * h)| :=
    intervalIntegral.abs_integral_le_integral_abs (μ := MeasureTheory.volume)
      (by norm_num : (0 : ℝ) ≤ 1)
  simpa using hmono.trans (intervalIntegral.integral_mono_on (by norm_num)
    ((continuous_fivePoint_err hf x₀ h).intervalIntegrable _ _) intervalIntegrable_const hpt_bound)

private lemma avg1D_fivePointSecondDeriv_comm {h c : ℝ} (hc : c ≠ 0) (a b : ℝ)
    (F : ℤ → ℝ → ℝ) (hFc : ∀ k : ℤ, Continuous (F k)) (k₀ : ℤ) :
    fivePointSecondDeriv h
        (c⁻¹ * ∫ s in a..b, F (k₀ - 2) s) (c⁻¹ * ∫ s in a..b, F (k₀ - 1) s)
        (c⁻¹ * ∫ s in a..b, F k₀ s) (c⁻¹ * ∫ s in a..b, F (k₀ + 1) s)
        (c⁻¹ * ∫ s in a..b, F (k₀ + 2) s) =
      c⁻¹ * ∫ s in a..b,
        fivePointSecondDeriv h (F (k₀ - 2) s) (F (k₀ - 1) s) (F k₀ s)
          (F (k₀ + 1) s) (F (k₀ + 2) s) := by
  have hi : ∀ k : ℤ, IntervalIntegrable (fun s ↦ F k s) MeasureTheory.volume a b := fun k ↦
    (hFc k).intervalIntegrable _ _
  have hm2 := (hi (k₀ - 2)).const_mul (-(1 / 12 : ℝ))
  have hm1 := (hi (k₀ - 1)).const_mul (4 / 3 : ℝ)
  have h0 := (hi k₀).const_mul (5 / 2 : ℝ)
  have hp1 := (hi (k₀ + 1)).const_mul (4 / 3 : ℝ)
  have hp2 := (hi (k₀ + 2)).const_mul (1 / 12 : ℝ)
  have hsum :
      ∫ s in a..b,
        fivePointSecondDeriv h (F (k₀ - 2) s) (F (k₀ - 1) s) (F k₀ s)
          (F (k₀ + 1) s) (F (k₀ + 2) s) =
      fivePointSecondDeriv h
        (∫ s in a..b, F (k₀ - 2) s) (∫ s in a..b, F (k₀ - 1) s)
        (∫ s in a..b, F k₀ s) (∫ s in a..b, F (k₀ + 1) s)
        (∫ s in a..b, F (k₀ + 2) s) := by
    have hin : (fun s : ℝ ↦ fivePointSecondDeriv h (F (k₀ - 2) s) (F (k₀ - 1) s) (F k₀ s)
          (F (k₀ + 1) s) (F (k₀ + 2) s)) =
        fun s : ℝ ↦ (h ^ 2)⁻¹ * (-(1 / 12) * F (k₀ - 2) s + (4 / 3) * F (k₀ - 1) s -
          (5 / 2) * F k₀ s + (4 / 3) * F (k₀ + 1) s - (1 / 12) * F (k₀ + 2) s) := by
      ext s; simp only [fivePointSecondDeriv_def]; ring
    rw [hin, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ((((hm2.add hm1).sub h0).add hp1)) hp2,
      intervalIntegral.integral_add ((hm2.add hm1).sub h0) hp1,
      intervalIntegral.integral_sub (hm2.add hm1) h0, intervalIntegral.integral_add hm2 hm1]
    simp only [intervalIntegral.integral_const_mul, fivePointSecondDeriv_def]; ring
  rw [hsum]; simp only [fivePointSecondDeriv_def]; field_simp [hc]

private lemma abs_fivePointSecondDeriv_avg1D_param_le {hx hy B : ℝ} (hhy : 0 < hy)
    (G : ℤ → ℝ → ℝ) (D2 : ℝ → ℝ) (hGc : ∀ m : ℤ, Continuous (G m)) (hD2c : Continuous D2)
    (k l : ℤ)
    (hle : ∀ y ∈ Set.Icc ((l : ℝ) * hy) (((l : ℝ) + 1) * hy),
      |fivePointSecondDeriv hx (G (k - 2) y) (G (k - 1) y) (G k y) (G (k + 1) y) (G (k + 2) y) -
        D2 y| ≤ B) :
    |fivePointSecondDeriv hx
          (avg1D hy (G (k - 2)) ((l : ℝ) * hy)) (avg1D hy (G (k - 1)) ((l : ℝ) * hy))
          (avg1D hy (G k) ((l : ℝ) * hy)) (avg1D hy (G (k + 1)) ((l : ℝ) * hy))
          (avg1D hy (G (k + 2)) ((l : ℝ) * hy)) -
        avg1D hy D2 ((l : ℝ) * hy)| ≤ B := by
  have hcomm := avg1D_fivePointSecondDeriv_comm (h := hx) hhy.ne'
    ((l : ℝ) * hy) (((l : ℝ) + 1) * hy) G hGc k
  simp only [avg1D, show (l : ℝ) * hy + hy = ((l : ℝ) + 1) * hy by ring]
  rw [hcomm, ← mul_sub]
  have hst_c : Continuous fun s : ℝ ↦
      fivePointSecondDeriv hx (G (k - 2) s) (G (k - 1) s) (G k s) (G (k + 1) s) (G (k + 2) s) := by
    simp only [fivePointSecondDeriv_def]
    exact (((((continuous_const.mul (hGc (k - 2))).add (continuous_const.mul (hGc (k - 1)))).sub
      (continuous_const.mul (hGc k))).add (continuous_const.mul (hGc (k + 1)))).sub
      (continuous_const.mul (hGc (k + 2)))).div_const _
  rw [← intervalIntegral.integral_sub (hst_c.intervalIntegrable _ _) (hD2c.intervalIntegrable _ _)]
  have hmono : |∫ s in ((l : ℝ) * hy)..(((l : ℝ) + 1) * hy),
        fivePointSecondDeriv hx (G (k - 2) s) (G (k - 1) s) (G k s) (G (k + 1) s) (G (k + 2) s) -
          D2 s| ≤
      ∫ s in ((l : ℝ) * hy)..(((l : ℝ) + 1) * hy),
        |fivePointSecondDeriv hx (G (k - 2) s) (G (k - 1) s) (G k s) (G (k + 1) s) (G (k + 2) s) -
          D2 s| :=
    intervalIntegral.abs_integral_le_integral_abs (μ := MeasureTheory.volume)
      (by linarith : (l : ℝ) * hy ≤ ((l : ℝ) + 1) * hy)
  have hbound := hmono.trans (intervalIntegral.integral_mono_on (by linarith)
    ((hst_c.sub hD2c).abs.intervalIntegrable _ _) intervalIntegrable_const hle)
  rw [abs_mul, abs_of_pos (inv_pos.mpr hhy)]
  refine (mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hhy.le)).trans_eq ?_
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  rw [show ((l : ℝ) + 1) * hy - (l : ℝ) * hy = hy by ring]; field_simp [hhy.ne']

private lemma abs_add_sub_add_le (a b c d A B : ℝ) (ha : |a - c| ≤ A) (hb : |b - d| ≤ B) :
    |(a + b) - (c + d)| ≤ A + B := by
  rw [show (a + b) - (c + d) = (a - c) + (b - d) by ring]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

private lemma cont_exactLaplacian2D_parts {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 6 u) :
    Continuous (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (fun x ↦ u (x, p.2)) p.1) ∧
      Continuous (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (fun y ↦ u (p.1, y)) p.2) := by
  have hu2_x : ∀ p : ℝ × ℝ, iteratedDeriv 2 (fun x ↦ u (x, p.2)) p.1 =
      iteratedFDeriv ℝ 2 u p ![((1 : ℝ), 0), ((1 : ℝ), 0)] := fun p ↦ by
    have hsh : (fun x : ℝ ↦ u (x, p.2)) =
        fun x : ℝ ↦ (fun t : ℝ ↦ u (p + t • ((1 : ℝ), (0 : ℝ)))) (x + -p.1) := by
      ext x; congr 1; ext <;> simp
    rw [hsh, iteratedDeriv_comp_add_const (f := fun t : ℝ ↦ u (p + t • ((1 : ℝ), (0 : ℝ))))]
    simpa [add_neg_cancel] using
      iteratedDeriv_two_comp_add_smul (hu.of_le (by norm_num)) p ((1 : ℝ), (0 : ℝ))
  have hu2_y : ∀ p : ℝ × ℝ, iteratedDeriv 2 (fun y ↦ u (p.1, y)) p.2 =
      iteratedFDeriv ℝ 2 u p ![((0 : ℝ), 1), ((0 : ℝ), 1)] := fun p ↦ by
    have hsh : (fun y : ℝ ↦ u (p.1, y)) =
        fun y : ℝ ↦ (fun t : ℝ ↦ u (p + t • ((0 : ℝ), (1 : ℝ)))) (y + -p.2) := by
      ext y; congr 1; ext <;> simp
    rw [hsh, iteratedDeriv_comp_add_const (f := fun t : ℝ ↦ u (p + t • ((0 : ℝ), (1 : ℝ))))]
    simpa [add_neg_cancel] using
      iteratedDeriv_two_comp_add_smul (hu.of_le (by norm_num)) p ((0 : ℝ), (1 : ℝ))
  refine ⟨?_, ?_⟩
  · simp_rw [hu2_x]; exact (hu.continuous_iteratedFDeriv (m := 2) (by norm_num)).eval_const _
  · simp_rw [hu2_y]; exact (hu.continuous_iteratedFDeriv (m := 2) (by norm_num)).eval_const _

private lemma exactCellAvg_eq_avg1D_xy (dx dy : ℝ) (u : ℝ × ℝ → ℝ) (p q : ℤ) :
    exactCellAvg dx dy u p q =
      avg1D dx (fun x ↦ avg1D dy (fun y ↦ u (x, y)) ((q : ℝ) * dy)) ((p : ℝ) * dx) := by
  simp only [exactCellAvg_def, avg1D, intervalIntegral.integral_const_mul]
  rw [show ((p : ℝ) + 1) * dx = (p : ℝ) * dx + dx by ring,
    show ((q : ℝ) + 1) * dy = (q : ℝ) * dy + dy by ring, mul_inv]; ring

private lemma exactCellAvg_swap (dx dy : ℝ) {u : ℝ × ℝ → ℝ} (hu : Continuous u) (p q : ℤ) :
    exactCellAvg dx dy u p q = exactCellAvg dy dx (fun r ↦ u (r.2, r.1)) q p := by
  rw [exactCellAvg_def, exactCellAvg_def]
  have hfub := MeasureTheory.intervalIntegral_intervalIntegral_swap (F := fun x y ↦ u (x, y))
    (a := (p : ℝ) * dx) (b := ((p : ℝ) + 1) * dx)
    (c := (q : ℝ) * dy) (d := ((q : ℝ) + 1) * dy)
    ((hu.continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))
  change ∫ x in (p : ℝ) * dx..((p : ℝ) + 1) * dx,
      ∫ y in (q : ℝ) * dy..((q : ℝ) + 1) * dy, u (x, y) =
    ∫ y in (q : ℝ) * dy..((q : ℝ) + 1) * dy,
      ∫ x in (p : ℝ) * dx..((p : ℝ) + 1) * dx, u (x, y) at hfub
  rw [hfub, mul_comm dx dy]

private lemma exactCellAvg_laplacian2D_split (dx dy : ℝ) {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 6 u)
    (i j : ℤ) :
    exactCellAvg dx dy (exactLaplacian2D u) i j =
      avg1D dy (fun y ↦ avg1D dx (fun x ↦ iteratedDeriv 2 (fun s ↦ u (s, y)) x) ((i : ℝ) * dx))
          ((j : ℝ) * dy) +
        avg1D dx (fun x ↦ avg1D dy (fun y ↦ iteratedDeriv 2 (fun s ↦ u (x, s)) y) ((j : ℝ) * dy))
          ((i : ℝ) * dx) := by
  obtain ⟨hu2_cont_x, hu2_cont_y⟩ := cont_exactLaplacian2D_parts hu
  rw [exactCellAvg_def]
  have hinner : ∀ x : ℝ,
      (∫ y in ((j : ℝ) * dy)..(((j : ℝ) + 1) * dy), exactLaplacian2D u (x, y)) =
        (∫ y in ((j : ℝ) * dy)..(((j : ℝ) + 1) * dy), iteratedDeriv 2 (fun s ↦ u (s, y)) x) +
          ∫ y in ((j : ℝ) * dy)..(((j : ℝ) + 1) * dy), iteratedDeriv 2 (fun s ↦ u (x, s)) y :=
    fun x ↦ intervalIntegral.integral_add
      ((hu2_cont_x.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      ((hu2_cont_y.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  simp_rw [hinner]
  have hcx : Continuous fun x : ℝ ↦
      ∫ y in ((j : ℝ) * dy)..(((j : ℝ) + 1) * dy), iteratedDeriv 2 (fun s ↦ u (s, y)) x :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y ↦ iteratedDeriv 2 (fun s ↦ u (s, y)) x) hu2_cont_x _ _
  have hcy : Continuous fun x : ℝ ↦
      ∫ y in ((j : ℝ) * dy)..(((j : ℝ) + 1) * dy), iteratedDeriv 2 (fun s ↦ u (x, s)) y :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y ↦ iteratedDeriv 2 (fun s ↦ u (x, s)) y) hu2_cont_y _ _
  rw [intervalIntegral.integral_add (hcx.intervalIntegrable _ _) (hcy.intervalIntegrable _ _)]
  have hfub_x := MeasureTheory.intervalIntegral_intervalIntegral_swap
    (F := fun x y ↦ iteratedDeriv 2 (fun s ↦ u (s, y)) x)
    (a := (i : ℝ) * dx) (b := ((i : ℝ) + 1) * dx)
    (c := (j : ℝ) * dy) (d := ((j : ℝ) + 1) * dy)
    ((hu2_cont_x.continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))
  change ∫ x in (i : ℝ) * dx..((i : ℝ) + 1) * dx,
      ∫ y in (j : ℝ) * dy..((j : ℝ) + 1) * dy, iteratedDeriv 2 (fun s ↦ u (s, y)) x =
    ∫ y in (j : ℝ) * dy..((j : ℝ) + 1) * dy,
      ∫ x in (i : ℝ) * dx..((i : ℝ) + 1) * dx, iteratedDeriv 2 (fun s ↦ u (s, y)) x at hfub_x
  rw [hfub_x]; simp only [avg1D, intervalIntegral.integral_const_mul]
  rw [show ((i : ℝ) + 1) * dx = (i : ℝ) * dx + dx by ring,
    show ((j : ℝ) + 1) * dy = (j : ℝ) * dy + dy by ring, mul_inv, mul_add]
  congr 1 <;> ring

private lemma abs_fvLaplacian5Pt_Y_err_le {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 6 u)
    {dx dy My6 : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (hMy6 : ∀ p : ℝ × ℝ, |iteratedDeriv 6 (fun y ↦ u (p.1, y)) p.2| ≤ My6) (i j : ℤ) :
    |fivePointSecondDeriv dy (exactCellAvg dx dy u i (j - 2))
        (exactCellAvg dx dy u i (j - 1)) (exactCellAvg dx dy u i j)
        (exactCellAvg dx dy u i (j + 1)) (exactCellAvg dx dy u i (j + 2)) -
      avg1D dx (fun x ↦ avg1D dy (fun y ↦ iteratedDeriv 2 (fun s ↦ u (x, s)) y) ((j : ℝ) * dy))
        ((i : ℝ) * dx)| ≤ (My6 / 90) * dy ^ 4 := by
  have hy_slice : ∀ x : ℝ, ContDiff ℝ 6 fun y : ℝ ↦ u (x, y) := fun x ↦
    hu.comp (contDiff_const.prodMk contDiff_id)
  have hu2_cont_y := (cont_exactLaplacian2D_parts hu).2
  have hGy_c : ∀ q : ℤ, Continuous fun x : ℝ ↦ avg1D dy (fun y ↦ u (x, y)) ((q : ℝ) * dy) := fun q ↦
    continuous_const.mul <| intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y ↦ u (x, y)) hu.continuous _ _
  have hDy2_c : Continuous fun x : ℝ ↦
      avg1D dy (fun y ↦ iteratedDeriv 2 (fun s ↦ u (x, s)) y) ((j : ℝ) * dy) :=
    continuous_const.mul <| intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y ↦ iteratedDeriv 2 (fun s ↦ u (x, s)) y) hu2_cont_y _ _
  rw [exactCellAvg_eq_avg1D_xy dx dy u i (j - 2), exactCellAvg_eq_avg1D_xy dx dy u i (j - 1),
    exactCellAvg_eq_avg1D_xy dx dy u i j, exactCellAvg_eq_avg1D_xy dx dy u i (j + 1),
    exactCellAvg_eq_avg1D_xy dx dy u i (j + 2)]
  exact abs_fivePointSecondDeriv_avg1D_param_le hdx
    (fun q x ↦ avg1D dy (fun y ↦ u (x, y)) ((q : ℝ) * dy))
    (fun x ↦ avg1D dy (fun y ↦ iteratedDeriv 2 (fun s ↦ u (x, s)) y) ((j : ℝ) * dy))
    hGy_c hDy2_c j i fun x _ ↦ by
      rw [show (((j - 2 : ℤ) : ℝ) * dy) = (j : ℝ) * dy - 2 * dy by push_cast; ring,
        show (((j - 1 : ℤ) : ℝ) * dy) = (j : ℝ) * dy - dy by push_cast; ring,
        show (((j + 1 : ℤ) : ℝ) * dy) = (j : ℝ) * dy + dy by push_cast; ring,
        show (((j + 2 : ℤ) : ℝ) * dy) = (j : ℝ) * dy + 2 * dy by push_cast; ring]
      exact abs_fivePointSecondDeriv_avg1D_sub_le hdy (hy_slice x) ((j : ℝ) * dy)
        fun s _ ↦ hMy6 (x, s)

/-- **Quantitative fourth-order $\mathcal{O}(\Delta x^4 + \Delta y^4)$ cell-average error**:
for any `ContDiff ℝ 6 u` (`u : ℝ × ℝ → ℝ`), `0 < dx`, `0 < dy`, and bounds `Mx6`, `My6`
on the 6th coordinate partial derivatives `∂_x^6 u` and `∂_y^6 u`,
`|fvLaplacian5Pt dx dy (exactCellAvg dx dy u) i j - exactCellAvg dx dy (exactLaplacian2D u) i j|`
is at most `(Mx6 / 90) * dx ^ 4 + (My6 / 90) * dy ^ 4`. -/
theorem abs_fvLaplacian5Pt_sub_exactCellAvg_le {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 6 u)
    {dx dy Mx6 My6 : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (hMx6 : ∀ p : ℝ × ℝ, |iteratedDeriv 6 (fun x ↦ u (x, p.2)) p.1| ≤ Mx6)
    (hMy6 : ∀ p : ℝ × ℝ, |iteratedDeriv 6 (fun y ↦ u (p.1, y)) p.2| ≤ My6)
    (i j : ℤ) :
    |fvLaplacian5Pt dx dy (exactCellAvg dx dy u) i j -
        exactCellAvg dx dy (exactLaplacian2D u) i j| ≤
      (Mx6 / 90) * dx ^ 4 + (My6 / 90) * dy ^ 4 := by
  have hu_sw : ContDiff ℝ 6 (fun q : ℝ × ℝ ↦ u (q.2, q.1)) :=
    hu.comp (contDiff_snd.prodMk contDiff_fst)
  have hX_err : |fivePointSecondDeriv dx (exactCellAvg dx dy u (i - 2) j)
        (exactCellAvg dx dy u (i - 1) j) (exactCellAvg dx dy u i j)
        (exactCellAvg dx dy u (i + 1) j) (exactCellAvg dx dy u (i + 2) j) -
      avg1D dy (fun y ↦ avg1D dx (fun x ↦ iteratedDeriv 2 (fun s ↦ u (s, y)) x) ((i : ℝ) * dx))
        ((j : ℝ) * dy)| ≤ (Mx6 / 90) * dx ^ 4 := by
    simp_rw [exactCellAvg_swap dx dy hu.continuous _ j]
    exact abs_fvLaplacian5Pt_Y_err_le hu_sw hdy hdx (fun q ↦ hMx6 (q.2, q.1)) j i
  rw [fvLaplacian5Pt_def, exactCellAvg_laplacian2D_split dx dy hu i j]
  exact abs_add_sub_add_le _ _ _ _ _ _ hX_err
    (abs_fvLaplacian5Pt_Y_err_le hu hdx hdy hMy6 i j)

end LocalStencil

end Papers.arxiv_2406_01479
