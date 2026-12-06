module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Hamil, B. C. Lütfüoğlu, M. Merad,
   "Dunkl-Schrodinger Equation in Higher Dimension", arXiv:2409.12653 (v1),
   https://arxiv.org/abs/2409.12653, DOI: https://doi.org/10.1088/1402-4896/ada9b2. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.DunklOperator
public import PaperLib.MeasureTheory.Integral.SphericalCoordinates
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Core Dunkl Operators, Reflections, Polar Coordinates, and Separated Differential Operators

Defines the canonical operators and coordinate transformations used throughout the formalization
of `arXiv:2409.12653v1`:
* Coordinate reflections `coordReflect` (`R_j`) and operator `reflectOp` on
  `EuclideanSpace ℝ (Fin d)`.
* `d`-dimensional Dunkl derivative `dunklDeriv` (`D_j`), built on
  `Polynomial.dunklAnalyticOp` from `PaperLib.Analysis.OrthogonalPolynomials.DunklOperator`,
  second Dunkl derivative `dunklDerivSq` (`D_j^2`), Dunkl Laplacian `dunklLaplacian` (`∑ D_j^2`),
  and Dunkl–Schrödinger Hamiltonian `dunklSchrodingerOp`.
* One-dimensional Dunkl harmonic oscillator `dunklOscillator1D`.
* Hyperspherical polar coordinate map `polarToCart`, scale factors `polarScale`, angular
  operators `angularOpFirst` and `angularOpHigher`, separation eigenvalues `angularEigenval`
  and `separationConst` (`ϖ²`), and radial operator `radialDunklOp` / `radialDunklODE`.

## Main declarations

* `Papers.arxiv_2409_12653.coordReflect`, `Papers.arxiv_2409_12653.reflectOp`,
  `Papers.arxiv_2409_12653.reflectOp_reflectOp`.
* `Papers.arxiv_2409_12653.dunklDeriv`, `Papers.arxiv_2409_12653.dunklDerivSq`,
  `Papers.arxiv_2409_12653.dunklLaplacian`,
  `Papers.arxiv_2409_12653.dunklLaplacian_eq_laplacian_add`,
  `Papers.arxiv_2409_12653.dunklSchrodingerOp`,
  `Papers.arxiv_2409_12653.dunklHarmonicHamiltonian`,
  `Papers.arxiv_2409_12653.dunklOscillator1D`.
* `Papers.arxiv_2409_12653.polarToCart`, `Papers.arxiv_2409_12653.polarScale`,
  `Papers.arxiv_2409_12653.polarJacobian`, `Papers.arxiv_2409_12653.angularOpFirst`,
  `Papers.arxiv_2409_12653.angularOpHigher`, `Papers.arxiv_2409_12653.angularEigenval`,
  `Papers.arxiv_2409_12653.separationConst`, `Papers.arxiv_2409_12653.radialDunklOp`,
  `Papers.arxiv_2409_12653.radialDunklODE`.

## Source correspondence

`main.tex` (arXiv:2409.12653v1), Section 2:
Eqs. (`e1`, `e4`, `e5`, `schro`, `zam1`, `rad`), `main.tex:90-149, 215-330, 424-435`.

## Formalization notes

`angularOpFirst` is purely angular (matching the overall `ħ² / (2 m r²)` factor in compiled Eq.
`(33)`, `main.tex:286, 297`), and `angularOpHigher` uses the uniform sign
convention `- ∂² - [...] ∂ + ...` for all `k ≥ 1` (`main.tex:308, 329`).
-/

public section

noncomputable section

open Finset Filter
open scoped InnerProductSpace Laplacian Real Topology

namespace Papers.arxiv_2409_12653

section Reflections

/-- Coordinate reflection `R_j` on `EuclideanSpace ℝ (Fin d)` negating the `j`-th coordinate. -/
def coordReflect {d : ℕ} (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ if i = j then -x i else x i

/-- Definitional unfolding of `coordReflect`. -/
theorem coordReflect_def {d : ℕ} (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordReflect j x = WithLp.toLp 2 fun i ↦ if i = j then -x i else x i := by rfl

@[simp]
theorem coordReflect_apply {d : ℕ} (j i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordReflect j x i = if i = j then -x i else x i := by rfl

theorem coordReflect_self {d : ℕ} (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordReflect j x j = -x j := by simp

theorem coordReflect_of_ne {d : ℕ} {i j : Fin d} (hij : i ≠ j)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordReflect j x i = x i := by simp [hij]

@[simp]
theorem coordReflect_coordReflect {d : ℕ} (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordReflect j (coordReflect j x) = x := by
  ext i; by_cases h : i = j <;> simp [h]

theorem coordReflect_comm {d : ℕ} (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordReflect i (coordReflect j x) = coordReflect j (coordReflect i x) := by
  ext k
  by_cases hi : k = i
  · subst hi; by_cases hj : k = j <;> simp [hj]
  · by_cases hj : k = j
    · subst hj; simp [hi]
    · simp [hi, hj]

theorem norm_coordReflect {d : ℕ} (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    ‖coordReflect j x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : i = j <;> simp [h]

/-- Reflection operator `R_j` acting on real-valued functions on `EuclideanSpace ℝ (Fin d)`. -/
def reflectOp {d : ℕ} (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f (coordReflect j x)

/-- Definitional unfolding of `reflectOp`. -/
theorem reflectOp_def {d : ℕ} (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    reflectOp j f x = f (coordReflect j x) := by rfl

@[simp]
theorem reflectOp_apply {d : ℕ} (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    reflectOp j f x = f (coordReflect j x) := by rfl

/-- Involutivity `R_j^2 = 1` of the coordinate reflection operator (`main.tex:106`). -/
@[simp]
theorem reflectOp_reflectOp {d : ℕ} (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    reflectOp j (reflectOp j f) = f := by
  ext x; simp

/-- One-dimensional affine slice through `x` along coordinate axis `j`. -/
def coordSlice {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ if i = j then t else x i

@[simp]
theorem coordSlice_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (j i : Fin d) (t : ℝ) :
    coordSlice x j t i = if i = j then t else x i := by rfl

@[simp]
theorem coordSlice_self {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    coordSlice x j (x j) = x := by
  ext i; by_cases h : i = j <;> simp [h]

@[simp]
theorem coordSlice_neg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    coordSlice x j (-x j) = coordReflect j x := by
  ext i; by_cases h : i = j <;> simp [h]

@[simp]
theorem coordSlice_coordSlice {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) (t s : ℝ) :
    coordSlice (coordSlice x j t) j s = coordSlice x j s := by
  ext i; by_cases h : i = j <;> simp [h]

@[simp]
theorem coordReflect_coordSlice_self {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) (t : ℝ) :
    coordReflect j (coordSlice x j t) = coordSlice x j (-t) := by
  ext i; by_cases h : i = j <;> simp [h]

theorem coordSlice_eq_add_smul {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) (t : ℝ) :
    coordSlice x j t = x + (t - x j) • EuclideanSpace.single j (1 : ℝ) := by
  ext i
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem hasDerivAt_coordSlice {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) (t : ℝ) :
    HasDerivAt (coordSlice x j) (EuclideanSpace.single j (1 : ℝ)) t := by
  have heq : coordSlice x j = fun s : ℝ ↦ x + (s - x j) • EuclideanSpace.single j (1 : ℝ) :=
    funext (coordSlice_eq_add_smul x j)
  rw [heq]
  have h1 : HasDerivAt (fun s : ℝ ↦ (s - x j) • EuclideanSpace.single j (1 : ℝ))
      ((1 : ℝ) • EuclideanSpace.single j (1 : ℝ)) t :=
    ((hasDerivAt_id t).sub_const (x j)).smul_const (EuclideanSpace.single j (1 : ℝ))
  simpa using h1.const_add x

end Reflections

section DunklOperators

/-- Coordinate partial derivative `∂f/∂x_j` at `x` via the coordinate slice `coordSlice x j`. -/
def coordPartialDeriv {d : ℕ} (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  deriv (fun t ↦ f (coordSlice x j t)) (x j)

theorem coordPartialDeriv_def {d : ℕ} (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordPartialDeriv j f x = deriv (fun t ↦ f (coordSlice x j t)) (x j) := by rfl

theorem coordPartialDeriv_eq_fderiv {d : ℕ} (j : Fin d) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) :
    coordPartialDeriv j f x = fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ)) := by
  rw [coordPartialDeriv_def]
  have hf_at : HasFDerivAt f (fderiv ℝ f x) (coordSlice x j (x j)) := by
    simpa only [coordSlice_self] using hf.hasFDerivAt
  have hcomp : HasDerivAt (fun t ↦ f (coordSlice x j t))
      (fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ))) (x j) :=
    hf_at.comp_hasDerivAt (x j) (hasDerivAt_coordSlice x j (x j))
  exact hcomp.deriv

/-- Second coordinate partial derivative `∂²f/∂x_j²` at `x`. -/
def coordSecondPartialDeriv {d : ℕ} (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  deriv (fun t ↦ coordPartialDeriv j f (coordSlice x j t)) (x j)

theorem coordSecondPartialDeriv_eq_iteratedFDeriv {d : ℕ} (j : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ 2 f x) :
    coordSecondPartialDeriv j f x =
      iteratedFDeriv ℝ 2 f x
        ![EuclideanSpace.single j (1 : ℝ), EuclideanSpace.single j (1 : ℝ)] := by
  let v := EuclideanSpace.single j (1 : ℝ)
  have hev : (fun t ↦ coordPartialDeriv j f (coordSlice x j t)) =ᶠ[𝓝 (x j)]
      fun t ↦ fderiv ℝ f (coordSlice x j t) v := by
    have hcont : ContinuousAt (coordSlice x j) (x j) :=
      (hasDerivAt_coordSlice x j (x j)).continuousAt
    have hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
      filter_upwards [hf.eventually (by norm_num)] with y hy
      exact hy.differentiableAt (by norm_num)
    rw [← coordSlice_self x j] at hdiff
    filter_upwards [hcont.tendsto.eventually hdiff] with t ht
    simpa only [coordSlice_apply, ↓reduceIte] using coordPartialDeriv_eq_fderiv j ht
  have hf1_diff : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 f) x :=
    hf.differentiableAt_iteratedFDeriv (m := 1) (by norm_num)
  have hf1_at : HasFDerivAt (iteratedFDeriv ℝ 1 f)
      (fderiv ℝ (iteratedFDeriv ℝ 1 f) x) (coordSlice x j (x j)) := by
    simpa only [coordSlice_self] using hf1_diff.hasFDerivAt
  have hcomp1 : HasDerivAt (fun t ↦ iteratedFDeriv ℝ 1 f (coordSlice x j t))
      (fderiv ℝ (iteratedFDeriv ℝ 1 f) x v) (x j) :=
    hf1_at.comp_hasDerivAt (x j) (hasDerivAt_coordSlice x j (x j))
  have heval : HasDerivAt (fun t ↦ (iteratedFDeriv ℝ 1 f (coordSlice x j t)) ![v])
      ((fderiv ℝ (iteratedFDeriv ℝ 1 f) x v) ![v]) (x j) := by
    have happ := (ContinuousMultilinearMap.apply ℝ
      (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin d)) ℝ ![v]).hasFDerivAt
      (x := iteratedFDeriv ℝ 1 f (coordSlice x j (x j)))
    simpa only [Function.comp_def, ContinuousMultilinearMap.apply_apply] using
      happ.comp_hasDerivAt (x j) hcomp1
  have hfun_eq : (fun t ↦ fderiv ℝ f (coordSlice x j t) v) =
      fun t ↦ (iteratedFDeriv ℝ 1 f (coordSlice x j t)) ![v] := by
    ext t; simp [iteratedFDeriv_one_apply]
  have hstep : ((fderiv ℝ (iteratedFDeriv ℝ 1 f) x v) ![v]) = iteratedFDeriv ℝ 2 f x ![v, v] := by
    rw [iteratedFDeriv_succ_apply_left (m := ![v, v])]
    rfl
  rw [coordSecondPartialDeriv, Filter.EventuallyEq.deriv_eq hev, hfun_eq, heval.deriv, hstep]

/-- `d`-dimensional Dunkl differential-difference operator `D_j` (`main.tex:97`), defined via
`Polynomial.dunklAnalyticOp` along coordinate `j`. -/
def dunklDeriv {d : ℕ} (μ : Fin d → ℝ) (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Polynomial.dunklAnalyticOp (μ j) (fun t ↦ f (coordSlice x j t)) (x j)

theorem dunklDeriv_def {d : ℕ} (μ : Fin d → ℝ) (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    dunklDeriv μ j f x =
      Polynomial.dunklAnalyticOp (μ j) (fun t ↦ f (coordSlice x j t)) (x j) := by rfl

/-- Away from `x j = 0`, `D_j f x = ∂_j f x + (μ_j / x_j)(f x - R_j f x)`. -/
theorem dunklDeriv_of_ne_zero {d : ℕ} (μ : Fin d → ℝ) (j : Fin d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : x j ≠ 0) :
    dunklDeriv μ j f x =
      coordPartialDeriv j f x + (μ j / x j) * (f x - reflectOp j f x) := by
  rw [dunklDeriv_def, Polynomial.dunklAnalyticOp_of_ne_zero _ _ hx, coordPartialDeriv_def,
    coordSlice_self, reflectOp_apply, coordSlice_neg]
  ring

/-- Along `coordSlice x j t`, `dunklDeriv` coincides with 1D `dunklAnalyticOp`. -/
theorem dunklDeriv_coordSlice {d : ℕ} (μ : Fin d → ℝ) (j : Fin d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    dunklDeriv μ j f (coordSlice x j t) =
      Polynomial.dunklAnalyticOp (μ j) (fun s ↦ f (coordSlice x j s)) t := by
  rw [dunklDeriv_def]
  simp only [coordSlice_apply, ↓reduceIte, coordSlice_coordSlice]

/-- Second Dunkl derivative `D_j^2 f = D_j (D_j f)`. -/
def dunklDerivSq {d : ℕ} (μ : Fin d → ℝ) (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  dunklDeriv μ j (dunklDeriv μ j f) x

theorem dunklDerivSq_def {d : ℕ} (μ : Fin d → ℝ) (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    dunklDerivSq μ j f x = dunklDeriv μ j (dunklDeriv μ j f) x := by rfl

private lemma dunklAnalyticOp_sq_of_ne_zero (μ : ℝ) {g : ℝ → ℝ} {x : ℝ} (hx : x ≠ 0)
    (hg_pos : ContDiffAt ℝ 2 g x) (hg_neg : ContDiffAt ℝ 2 g (-x)) :
    Polynomial.dunklAnalyticOp μ (Polynomial.dunklAnalyticOp μ g) x =
      deriv (deriv g) x + (2 * μ / x) * deriv g x - (μ / x ^ 2) * (g x - g (-x)) := by
  have hd_pos : DifferentiableAt ℝ g x := hg_pos.differentiableAt (by simp)
  have hd_neg : DifferentiableAt ℝ g (-x) := hg_neg.differentiableAt (by simp)
  have hd2_pos : DifferentiableAt ℝ (deriv g) x :=
    (hg_pos.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have h1 : Polynomial.dunklAnalyticOp μ g (-x) =
      deriv g (-x) + μ * ((g (-x) - g x) / (-x)) := by
    rw [Polynomial.dunklAnalyticOp_of_ne_zero _ _ (neg_ne_zero.mpr hx), neg_neg]
  have hev : Polynomial.dunklAnalyticOp μ g =ᶠ[𝓝 x]
      fun t ↦ deriv g t + μ * ((g t - g (-t)) / t) := by
    filter_upwards [eventually_ne_nhds hx] with t ht
    exact Polynomial.dunklAnalyticOp_of_ne_zero μ g ht
  have hdg_neg : HasDerivAt (fun t ↦ g (-t)) (-deriv g (-x)) x := by
    have hcomp : HasDerivAt (g ∘ Neg.neg) (deriv g (-x) * (-1)) x :=
      hd_neg.hasDerivAt.comp x (hasDerivAt_neg x)
    exact hcomp.congr_deriv (by ring)
  have hquot : HasDerivAt (fun t ↦ (g t - g (-t)) / t)
      (((deriv g x - (-deriv g (-x))) * x - (g x - g (-x)) * 1) / x ^ 2) x :=
    (hd_pos.hasDerivAt.sub hdg_neg).div (hasDerivAt_id x) hx
  have hdop : HasDerivAt (fun t ↦ deriv g t + μ * ((g t - g (-t)) / t))
      (deriv (deriv g) x +
        μ * (((deriv g x + deriv g (-x)) * x - (g x - g (-x))) / x ^ 2)) x :=
    hd2_pos.hasDerivAt.add ((hquot.const_mul μ).congr_deriv (by ring))
  have hderiv_val : deriv (Polynomial.dunklAnalyticOp μ g) x =
      deriv (deriv g) x +
        μ * (((deriv g x + deriv g (-x)) * x - (g x - g (-x))) / x ^ 2) := by
    rw [hev.deriv_eq]; exact hdop.deriv
  rw [Polynomial.dunklAnalyticOp_of_ne_zero _ _ hx, hderiv_val,
    Polynomial.dunklAnalyticOp_of_ne_zero _ _ hx, h1]
  field_simp [hx]
  ring

/-- Explicit second-order formula for `D_j^2` away from `x j = 0` (`main.tex:144-146, 249-251`). -/
theorem dunklDerivSq_of_ne_zero {d : ℕ} (μ : Fin d → ℝ) (j : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} (hx : x j ≠ 0)
    (hf_pos : ContDiffAt ℝ 2 f x) (hf_neg : ContDiffAt ℝ 2 f (coordReflect j x)) :
    dunklDerivSq μ j f x =
      coordSecondPartialDeriv j f x + (2 * μ j / x j) * coordPartialDeriv j f x -
        (μ j / (x j) ^ 2) * (f x - reflectOp j f x) := by
  let g : ℝ → ℝ := fun t ↦ f (coordSlice x j t)
  have hslice_c : ContDiff ℝ ⊤ (coordSlice x j) := by
    have heq : coordSlice x j = fun s : ℝ ↦ x + (s - x j) • EuclideanSpace.single j (1 : ℝ) :=
      funext (coordSlice_eq_add_smul x j)
    rw [heq]
    exact contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)
  have hf_at_pos : ContDiffAt ℝ 2 f (coordSlice x j (x j)) := by
    simpa only [coordSlice_self] using hf_pos
  have hf_at_neg : ContDiffAt ℝ 2 f (coordSlice x j (-x j)) := by
    simpa only [coordSlice_neg] using hf_neg
  have hg_pos : ContDiffAt ℝ 2 g (x j) := hf_at_pos.comp (x j) (hslice_c.contDiffAt.of_le le_top)
  have hg_neg : ContDiffAt ℝ 2 g (-x j) := hf_at_neg.comp (-x j) (hslice_c.contDiffAt.of_le le_top)
  have hsq : dunklDerivSq μ j f x = Polynomial.dunklAnalyticOp (μ j)
      (Polynomial.dunklAnalyticOp (μ j) g) (x j) := by
    rw [dunklDerivSq_def, dunklDeriv_def]
    congr 1
    ext t
    exact dunklDeriv_coordSlice μ j f x t
  rw [hsq, dunklAnalyticOp_sq_of_ne_zero (μ j) hx hg_pos hg_neg]
  have hder2 : deriv (deriv g) (x j) = coordSecondPartialDeriv j f x := by
    rw [coordSecondPartialDeriv]
    congr 1
    ext t
    simp only [coordPartialDeriv_def, coordSlice_apply, ↓reduceIte, coordSlice_coordSlice]
    rfl
  rw [hder2, coordPartialDeriv_def, reflectOp_apply]
  simp only [g, coordSlice_self, coordSlice_neg]

/-- `d`-dimensional Dunkl Laplacian `∑_{j=1}^d D_j^2` (`main.tex:91, 249`). -/
def dunklLaplacian {d : ℕ} (μ : Fin d → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin d, dunklDerivSq μ j f x

theorem dunklLaplacian_def {d : ℕ} (μ : Fin d → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    dunklLaplacian μ f x = ∑ j : Fin d, dunklDerivSq μ j f x := by rfl

/-- Decomposition of the Dunkl Laplacian into the ordinary Euclidean Laplacian `Δ` plus the
singular first-order and reflection difference terms (`main.tex:249-251`). -/
theorem dunklLaplacian_eq_laplacian_add {d : ℕ} (μ : Fin d → ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ j : Fin d, x j ≠ 0) (hf_pos : ContDiffAt ℝ 2 f x)
    (hf_neg : ∀ j : Fin d, ContDiffAt ℝ 2 f (coordReflect j x)) :
    dunklLaplacian μ f x =
      (Δ f x) + ∑ j : Fin d,
        ((2 * μ j / x j) * coordPartialDeriv j f x -
          (μ j / (x j) ^ 2) * (f x - reflectOp j f x)) := by
  have hlap : (Δ f x) = ∑ j : Fin d, coordSecondPartialDeriv j f x := by
    have heq := congr_fun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (E := EuclideanSpace ℝ (Fin d)) (f := f) (EuclideanSpace.basisFun (Fin d) ℝ)) x
    rw [heq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [EuclideanSpace.basisFun_apply, coordSecondPartialDeriv_eq_iteratedFDeriv j hf_pos]
  rw [dunklLaplacian_def, hlap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dunklDerivSq_of_ne_zero μ j (hx j) hf_pos (hf_neg j)]
  ring

/-- `d`-dimensional Dunkl–Schrödinger Hamiltonian with potential `V` (`main.tex:90-94, 286`). -/
def dunklSchrodingerOp {d : ℕ} (ħ m : ℝ) (μ : Fin d → ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(ħ ^ 2 / (2 * m)) * dunklLaplacian μ f x + V x * f x

theorem dunklSchrodingerOp_def {d : ℕ} (ħ m : ℝ) (μ : Fin d → ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    dunklSchrodingerOp ħ m μ V f x =
      -(ħ ^ 2 / (2 * m)) * dunklLaplacian μ f x + V x * f x := by rfl

/-- Isotropic harmonic oscillator potential `V(x) = (m ω² / 2) ∑ x_j²` (`main.tex:92`). -/
def harmonicPotential (m ω : ℝ) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (m * ω ^ 2 / 2) * ∑ j : Fin d, (x j) ^ 2

theorem harmonicPotential_eq_norm_sq (m ω : ℝ) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    harmonicPotential m ω x = (m * ω ^ 2 / 2) * ‖x‖ ^ 2 := by
  rw [harmonicPotential, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]

/-- `d`-dimensional isotropic Dunkl harmonic oscillator Hamiltonian (`main.tex:90-94`). -/
def dunklHarmonicHamiltonian {d : ℕ} (ħ m ω : ℝ) (μ : Fin d → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  dunklSchrodingerOp ħ m μ (harmonicPotential m ω) f x

theorem dunklHarmonicHamiltonian_def {d : ℕ} (ħ m ω : ℝ) (μ : Fin d → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dunklHarmonicHamiltonian ħ m ω μ f x =
      dunklSchrodingerOp ħ m μ (harmonicPotential m ω) f x := by rfl

/-- One-dimensional Dunkl harmonic oscillator sub-Hamiltonian `H_j` (`main.tex:128, 144-149`). -/
def dunklOscillator1D (ħ m ω μ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(ħ ^ 2 / (2 * m)) *
    Polynomial.dunklAnalyticOp μ (Polynomial.dunklAnalyticOp μ f) x +
    (m * ω ^ 2 / 2) * x ^ 2 * f x

theorem dunklOscillator1D_def (ħ m ω μ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    dunklOscillator1D ħ m ω μ f x =
      -(ħ ^ 2 / (2 * m)) *
        Polynomial.dunklAnalyticOp μ (Polynomial.dunklAnalyticOp μ f) x +
        (m * ω ^ 2 / 2) * x ^ 2 * f x := by rfl

end DunklOperators

section PolarDefinitions

/-- `d`-dimensional polar-to-Cartesian coordinate map (`main.tex:232-241`, Eq. `e5`).
For `d ≥ 2`, `x₀ = r cos θ₀ ∏_{k=1}^{d-2} sin θ_k`, `x₁ = r sin θ₀ ∏_{k=1}^{d-2} sin θ_k`,
and for `2 ≤ j < d`, `x_j = r cos θ_{j-1} ∏_{k=j}^{d-2} sin θ_k`. -/
def polarToCart (d : ℕ) (r : ℝ) (θ : Fin (d - 1) → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦
    if hj0 : j.1 = 0 then
      if hd : 2 ≤ d then
        r * Real.cos (θ ⟨0, by omega⟩) *
          ∏ k : Fin (d - 1), if 1 ≤ k.1 then Real.sin (θ k) else 1
      else r
    else if hj1 : j.1 = 1 then
      r * Real.sin (θ ⟨0, by omega⟩) *
        ∏ k : Fin (d - 1), if 1 ≤ k.1 then Real.sin (θ k) else 1
    else
      r * Real.cos (θ ⟨j.1 - 1, by omega⟩) *
        ∏ k : Fin (d - 1), if j.1 ≤ k.1 then Real.sin (θ k) else 1

theorem polarToCart_zero {d : ℕ} (hd : 2 ≤ d) (r : ℝ) (θ : Fin (d - 1) → ℝ) :
    polarToCart d r θ ⟨0, by omega⟩ =
      r * Real.cos (θ ⟨0, by omega⟩) *
        ∏ k : Fin (d - 1), if 1 ≤ k.1 then Real.sin (θ k) else 1 := by
  simp [polarToCart, hd]

theorem polarToCart_one {d : ℕ} (hd : 2 ≤ d) (r : ℝ) (θ : Fin (d - 1) → ℝ) :
    polarToCart d r θ ⟨1, by omega⟩ =
      r * Real.sin (θ ⟨0, by omega⟩) *
        ∏ k : Fin (d - 1), if 1 ≤ k.1 then Real.sin (θ k) else 1 := by
  simp [polarToCart]

theorem polarToCart_of_two_le {d : ℕ} (r : ℝ) (θ : Fin (d - 1) → ℝ)
    {j : Fin d} (hj : 2 ≤ j.1) :
    polarToCart d r θ j =
      r * Real.cos (θ ⟨j.1 - 1, by omega⟩) *
        ∏ k : Fin (d - 1), if j.1 ≤ k.1 then Real.sin (θ k) else 1 := by
  have hj0 : j.1 ≠ 0 := by omega
  have hj1 : j.1 ≠ 1 := by omega
  simp [polarToCart, hj0, hj1]

theorem polarToCart_last {d : ℕ} (hd : 3 ≤ d) (r : ℝ) (θ : Fin (d - 1) → ℝ) :
    polarToCart d r θ ⟨d - 1, by omega⟩ = r * Real.cos (θ ⟨d - 2, by omega⟩) := by
  rw [polarToCart_of_two_le r θ (by simp; omega)]
  have hprod : (∏ k : Fin (d - 1), if d - 1 ≤ k.1 then Real.sin (θ k) else 1) = 1 := by
    refine Finset.prod_eq_one fun k _ ↦ ?_
    rw [ite_eq_right (by omega)]
  rw [hprod, mul_one]
  congr 2

/-- Lamé scale factors `h_k` for `(q_0, q_1, ..., q_{d-1}) = (r, θ_0, ..., θ_{d-2})`
(`main.tex:269-278`): `h_0 = 1`, `h_k = r ∏_{m=k}^{d-2} sin θ_m` for `k ≥ 1`. -/
def polarScale (d : ℕ) (r : ℝ) (θ : Fin (d - 1) → ℝ) (k : Fin d) : ℝ :=
  if k.1 = 0 then 1
  else r * ∏ m : Fin (d - 1), if k.1 ≤ m.1 then Real.sin (θ m) else 1

@[simp]
theorem polarScale_zero {d : ℕ} (hd : 1 ≤ d) (r : ℝ) (θ : Fin (d - 1) → ℝ) :
    polarScale d r θ ⟨0, hd⟩ = 1 := by simp [polarScale]

theorem polarScale_succ {d : ℕ} (r : ℝ) (θ : Fin (d - 1) → ℝ) {k : Fin d} (hk : 1 ≤ k.1) :
    polarScale d r θ k = r * ∏ m : Fin (d - 1), if k.1 ≤ m.1 then Real.sin (θ m) else 1 := by
  have hk0 : k.1 ≠ 0 := by omega
  simp [polarScale, hk0]

theorem polarScale_last {d : ℕ} (hd : 2 ≤ d) (r : ℝ) (θ : Fin (d - 1) → ℝ) :
    polarScale d r θ ⟨d - 1, by omega⟩ = r := by
  rw [polarScale_succ r θ (by simp; omega)]
  have hprod : (∏ m : Fin (d - 1), if d - 1 ≤ m.1 then Real.sin (θ m) else 1) = 1 := by
    refine Finset.prod_eq_one fun m _ ↦ ?_
    rw [ite_eq_right (by omega)]
  rw [hprod, mul_one]

/-- Volume Jacobian `h = ∏_{k=0}^{d-1} h_k = r^{d-1} ∏_{m=1}^{d-2} sin^m θ_m`
(`main.tex:282`). -/
@[expose]
def polarJacobian (d : ℕ) (r : ℝ) (θ : Fin (d - 1) → ℝ) : ℝ :=
  ∏ k : Fin d, polarScale d r θ k

/-- First angular operator `J_{θ₁}` in `main.tex:297` (without the spurious `/ r²`), evaluated on
an eigenfunction with reflection eigenvalues `s₀, s₁`. -/
@[expose]
def angularOpFirst (μ₀ μ₁ s₀ s₁ : ℝ) (g : ℝ → ℝ) (θ : ℝ) : ℝ :=
  -deriv (deriv g) θ + 2 * (μ₀ * Real.tan θ - μ₁ / Real.tan θ) * deriv g θ +
    (μ₀ * (1 - s₀) / (Real.cos θ) ^ 2 + μ₁ * (1 - s₁) / (Real.sin θ) ^ 2) * g θ

/-- Reflection-operator version of `J_{θ₁}` acting directly via `g (π - θ)` and `g (-θ)`. -/
@[expose]
def angularOpFirstR (μ₀ μ₁ : ℝ) (g : ℝ → ℝ) (θ : ℝ) : ℝ :=
  -deriv (deriv g) θ + 2 * (μ₀ * Real.tan θ - μ₁ / Real.tan θ) * deriv g θ +
    μ₀ * (g θ - g (Real.pi - θ)) / (Real.cos θ) ^ 2 +
    μ₁ * (g θ - g (-θ)) / (Real.sin θ) ^ 2

theorem angularOpFirstR_eq_of_parity (μ₀ μ₁ s₀ s₁ : ℝ) {g : ℝ → ℝ} {θ : ℝ}
    (h0 : g (Real.pi - θ) = s₀ * g θ) (h1 : g (-θ) = s₁ * g θ) :
    angularOpFirstR μ₀ μ₁ g θ = angularOpFirst μ₀ μ₁ s₀ s₁ g θ := by
  rw [angularOpFirstR, angularOpFirst, h0, h1]
  ring

/-- Higher angular operator `J_{θ_j}` for 0-based angle index `k ≥ 1` (corresponding to
1-based `j = k + 1 ∈ {2, ..., d - 1}` in `main.tex:298-308`, with the corrected `- ∂² - [...] ∂`
signs), where `Mprev = ∑_{i=0}^k μ_i`, `μnext = μ_{k+1}`, and `snext` is the eigenvalue of
`R_{k+2}`. -/
@[expose]
def angularOpHigher (Mprev μnext : ℝ) (k : ℕ) (snext : ℝ) (g : ℝ → ℝ) (θ : ℝ) : ℝ :=
  -deriv (deriv g) θ -
    (((k : ℝ) + 2 * Mprev) / Real.tan θ - 2 * μnext * Real.tan θ) * deriv g θ +
    (μnext * (1 - snext) / (Real.cos θ) ^ 2) * g θ

/-- Reflection-operator version of `J_{θ_j}` (`k ≥ 1`) acting via `g (π - θ)`. -/
@[expose]
def angularOpHigherR (Mprev μnext : ℝ) (k : ℕ) (g : ℝ → ℝ) (θ : ℝ) : ℝ :=
  -deriv (deriv g) θ -
    (((k : ℝ) + 2 * Mprev) / Real.tan θ - 2 * μnext * Real.tan θ) * deriv g θ +
    μnext * (g θ - g (Real.pi - θ)) / (Real.cos θ) ^ 2

theorem angularOpHigherR_eq_of_parity (Mprev μnext : ℝ) (k : ℕ) (snext : ℝ)
    {g : ℝ → ℝ} {θ : ℝ} (h : g (Real.pi - θ) = snext * g θ) :
    angularOpHigherR Mprev μnext k g θ = angularOpHigher Mprev μnext k snext g θ := by
  rw [angularOpHigherR, angularOpHigher, h]
  ring

/-- Partial sum of angular quantum numbers `ℓ₀ + ... + ℓ_k` (0-based `k : ℕ`). -/
@[expose]
def partialAngularSum {d : ℕ} (ℓ : Fin (d - 1) → ℝ) (k : ℕ) : ℝ :=
  ∑ i : Fin (d - 1), if i.1 ≤ k then ℓ i else 0

/-- Definitional unfolding of `partialAngularSum`. -/
theorem partialAngularSum_def {d : ℕ} (ℓ : Fin (d - 1) → ℝ) (k : ℕ) :
    partialAngularSum ℓ k = ∑ i : Fin (d - 1), if i.1 ≤ k then ℓ i else 0 := by rfl

/-- Partial sum of Dunkl parameters `μ₀ + ... + μ_{k+1}` (0-based `k : ℕ`). -/
@[expose]
def partialDunklSum {d : ℕ} (μ : Fin d → ℝ) (k : ℕ) : ℝ :=
  ∑ j : Fin d, if j.1 ≤ k then μ j else 0

/-- Definitional unfolding of `partialDunklSum`. -/
theorem partialDunklSum_def {d : ℕ} (μ : Fin d → ℝ) (k : ℕ) :
    partialDunklSum μ k = ∑ j : Fin d, if j.1 ≤ k then μ j else 0 := by rfl

/-- Angular separation eigenvalues `λ_j²` (`main.tex:352, 363, 405-418`, 0-based `k = j - 1`):
`λ_{k+1}² = 4 (∑_{i ≤ k} ℓ_i) (∑_{i ≤ k} ℓ_i + ∑_{j ≤ k+1} μ_j + k / 2)`. -/
@[expose]
def angularEigenval {d : ℕ} (μ : Fin d → ℝ) (ℓ : Fin (d - 1) → ℝ) (k : ℕ) : ℝ :=
  4 * partialAngularSum ℓ k * (partialAngularSum ℓ k + partialDunklSum μ (k + 1) + (k : ℝ) / 2)

/-- Definitional unfolding of `angularEigenval`. -/
theorem angularEigenval_def {d : ℕ} (μ : Fin d → ℝ) (ℓ : Fin (d - 1) → ℝ) (k : ℕ) :
    angularEigenval μ ℓ k =
      4 * partialAngularSum ℓ k *
        (partialAngularSum ℓ k + partialDunklSum μ (k + 1) + (k : ℝ) / 2) := by rfl

/-- Full separation constant `ϖ²` (`main.tex:432-434`):
`ϖ² = 4 L (L + M + (d - 2) / 2)` where `L = ∑ ℓ_i` and `M = ∑ μ_j`. -/
@[expose]
def separationConst {d : ℕ} (μ : Fin d → ℝ) (ℓ : Fin (d - 1) → ℝ) : ℝ :=
  let L := ∑ i : Fin (d - 1), ℓ i
  let M := ∑ j : Fin d, μ j
  4 * L * (L + M + ((d : ℝ) - 2) / 2)

/-- Definitional unfolding of `separationConst`. -/
theorem separationConst_def {d : ℕ} (μ : Fin d → ℝ) (ℓ : Fin (d - 1) → ℝ) :
    separationConst μ ℓ =
      let L := ∑ i : Fin (d - 1), ℓ i
      let M := ∑ j : Fin d, μ j
      4 * L * (L + M + ((d : ℝ) - 2) / 2) := by rfl

theorem separationConst_eq_angularEigenval {d : ℕ} (hd : 2 ≤ d)
    (μ : Fin d → ℝ) (ℓ : Fin (d - 1) → ℝ) :
    separationConst μ ℓ = angularEigenval μ ℓ (d - 2) := by
  have hL : partialAngularSum ℓ (d - 2) = ∑ i : Fin (d - 1), ℓ i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ite_eq_left (by omega)]
  have hM : partialDunklSum μ (d - 2 + 1) = ∑ j : Fin d, μ j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ite_eq_left (by omega)]
  have hcast : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by
    rw [Nat.cast_sub hd]; push_cast; ring
  rw [angularEigenval, hL, hM, hcast, separationConst]

/-- Radial Dunkl–Schrödinger Hamiltonian `H_r U` (`main.tex:321`). -/
@[expose]
def radialDunklOp (d : ℕ) (ħ m Mtotal ϖsq : ℝ) (V U : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(ħ ^ 2 / (2 * m)) *
      (deriv (deriv U) r + ((d - 1 + 2 * Mtotal) / r) * deriv U r) +
    (V r + ħ ^ 2 * ϖsq / (2 * m * r ^ 2)) * U r

/-- Radial Dunkl–Schrödinger ODE expression (`main.tex:425-428`, Eq. `rad`), vanishing iff
`radialDunklOp d ħ m Mtotal ϖsq V U r = E * U r`. -/
@[expose]
def radialDunklODE (d : ℕ) (ħ m Mtotal ϖsq E : ℝ) (V U : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv U) r + ((d - 1 + 2 * Mtotal) / r) * deriv U r +
    (-(2 * m / ħ ^ 2) * V r - ϖsq / r ^ 2 + 2 * m * E / ħ ^ 2) * U r

theorem radialDunklOp_eq_iff_radialDunklODE {d : ℕ} {ħ m Mtotal ϖsq E : ℝ}
    (hħ : ħ ≠ 0) (hm : m ≠ 0) {V U : ℝ → ℝ} {r : ℝ} :
    radialDunklOp d ħ m Mtotal ϖsq V U r = E * U r ↔
      radialDunklODE d ħ m Mtotal ϖsq E V U r = 0 := by
  rw [radialDunklOp, radialDunklODE]
  constructor <;> intro h
  · have hmul := congrArg (fun z ↦ -(2 * m / ħ ^ 2) * z) h
    have heq : -(2 * m / ħ ^ 2) *
        (-(ħ ^ 2 / (2 * m)) *
            (deriv (deriv U) r + ((d - 1 + 2 * Mtotal) / r) * deriv U r) +
          (V r + ħ ^ 2 * ϖsq / (2 * m * r ^ 2)) * U r) -
        -(2 * m / ħ ^ 2) * (E * U r) =
        deriv (deriv U) r + ((d - 1 + 2 * Mtotal) / r) * deriv U r +
          (-(2 * m / ħ ^ 2) * V r - ϖsq / r ^ 2 + 2 * m * E / ħ ^ 2) * U r := by
      by_cases hr : r = 0
      · subst hr; field_simp [hħ, hm]; ring
      · field_simp [hħ, hm, hr]; ring
    linarith
  · have hmul := congrArg (fun z ↦ -(ħ ^ 2 / (2 * m)) * z) h
    have heq : -(ħ ^ 2 / (2 * m)) *
        (deriv (deriv U) r + ((d - 1 + 2 * Mtotal) / r) * deriv U r +
          (-(2 * m / ħ ^ 2) * V r - ϖsq / r ^ 2 + 2 * m * E / ħ ^ 2) * U r) =
        (-(ħ ^ 2 / (2 * m)) *
            (deriv (deriv U) r + ((d - 1 + 2 * Mtotal) / r) * deriv U r) +
          (V r + ħ ^ 2 * ϖsq / (2 * m * r ^ 2)) * U r) - E * U r := by
      by_cases hr : r = 0
      · subst hr; field_simp [hħ, hm]; ring
      · field_simp [hħ, hm, hr]; ring
    rw [heq, mul_zero] at hmul
    linarith

end PolarDefinitions

end Papers.arxiv_2409_12653
