module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Gadella, Luis Pedro Lara, "A note on
   linear differential equations with variable coefficients", arXiv:2410.08630,
   https://arxiv.org/abs/2410.08630. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_08630/README.md.
-/

public import Papers.arxiv_2410_08630.CommutingSystem

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Spectral Decomposition and Closed-Form Planar Matrix Exponentials

This module continues the formalization of Section 2 (`\label{12}` through `\label{17}`) of
M. Gadella and L. P. Lara, *"A note on linear differential equations with variable coefficients"*,
`arXiv:2410.08630v1` (2024; CC0 1.0 Universal public-domain dedication,
`https://arxiv.org/abs/2410.08630`).

Building on `Papers.arxiv_2410_08630.CommutingSystem`, we establish the eigenvalues, modal
eigenvectors, and similarity diagonalization of the traceless generator `planarTracelessGen α β`,
prove closed-form exponential representations across all three discriminant regimes
(`0 < 4 * α + β ^ 2`, `4 * α + β ^ 2 = 0`, and `4 * α + β ^ 2 < 0`) together with the unified
complex hyperbolic formula, upper-triangular (`α = 0`) eigenbasis, and parabolic limit theorem,
and construct real-analytic counterexamples documenting the formula discrepancies in Equations
`(12)`, `(13)`, `(15)`, and `(17)`.

## Main declarations

* `Papers.arxiv_2410_08630.planarDiscr`, `Papers.arxiv_2410_08630.planarGamma`,
  `Papers.arxiv_2410_08630.planarOmega`, `Papers.arxiv_2410_08630.planarEigvecPos`,
  `Papers.arxiv_2410_08630.planarEigvecNeg`, `Papers.arxiv_2410_08630.planarModalMatrix`:
  discriminant, hyperbolic rate `γ`, elliptic frequency `ω`, eigenvectors, and modal matrix `Q`.
* `Papers.arxiv_2410_08630.charpoly_smul_planarTracelessGen`,
  `Papers.arxiv_2410_08630.isRoot_charpoly_smul_planarTracelessGen_iff`,
  `Papers.arxiv_2410_08630.isRoot_charpoly_smul_planarTracelessGen_complex_iff`,
  `Papers.arxiv_2410_08630.planarModalMatrix_inv_mul_smul_planarTracelessGen_mul`,
  `Papers.arxiv_2410_08630.exp_smul_planarTracelessGen_eq_modal_conj`,
  `Papers.arxiv_2410_08630.smul_planarTracelessGen_zero_mulVec_fst`,
  `Papers.arxiv_2410_08630.smul_planarTracelessGen_zero_mulVec_snd`: spectral characterization,
  similarity diagonalization, modal exponential conjugation, and `α = 0` triangular eigenvectors.
* `Papers.arxiv_2410_08630.exp_smul_planarTracelessGen_of_pos`,
  `Papers.arxiv_2410_08630.exp_planarCommMatrix_of_pos`,
  `Papers.arxiv_2410_08630.exp_smul_planarTracelessGen_of_eq_zero`,
  `Papers.arxiv_2410_08630.exp_planarCommMatrix_of_eq_zero`,
  `Papers.arxiv_2410_08630.tendsto_exp_planarCommMatrix_parabolic`,
  `Papers.arxiv_2410_08630.exp_smul_planarTracelessGen_of_neg`,
  `Papers.arxiv_2410_08630.exp_planarCommMatrix_of_neg`,
  `Papers.arxiv_2410_08630.map_ofReal_exp_smul_planarTracelessGen`: closed-form exponentials
  across hyperbolic, parabolic, elliptic, and complex parameter regimes and the `γ → 0` parabolic
  limit.
* `Papers.arxiv_2410_08630.erratum1_eq12_counterexample`,
  `Papers.arxiv_2410_08630.erratum1_eq13_counterexample`,
  `Papers.arxiv_2410_08630.erratum1_eq15_counterexample`,
  `Papers.arxiv_2410_08630.erratum1_eq17_branch_counterexample`: real-analytic counterexample
  witnesses documenting the formula discrepancies in Equations `(12)`, `(13)`, `(15)`, and `(17)`.

## Source correspondence

* `\label{12}`, `\label{14}`: `Papers.arxiv_2410_08630.planarDiscr`,
  `Papers.arxiv_2410_08630.planarGamma`, `Papers.arxiv_2410_08630.planarOmega`,
  `Papers.arxiv_2410_08630.charpoly_smul_planarTracelessGen`,
  `Papers.arxiv_2410_08630.isRoot_charpoly_smul_planarTracelessGen_iff`,
  `Papers.arxiv_2410_08630.isRoot_charpoly_smul_planarTracelessGen_complex_iff`,
  `Papers.arxiv_2410_08630.planarEigvecPos`, `Papers.arxiv_2410_08630.planarEigvecNeg`,
  `Papers.arxiv_2410_08630.planarModalMatrix`,
  `Papers.arxiv_2410_08630.smul_planarTracelessGen_mulVec_planarEigvecPos`,
  `Papers.arxiv_2410_08630.smul_planarTracelessGen_mulVec_planarEigvecNeg`,
  `Papers.arxiv_2410_08630.planarModalMatrix_inv_mul_smul_planarTracelessGen_mul`.
* `\label{15}`, `\label{17}`:
  `Papers.arxiv_2410_08630.exp_smul_planarTracelessGen_eq_modal_conj`,
  `Papers.arxiv_2410_08630.exp_smul_planarTracelessGen_of_pos`,
  `Papers.arxiv_2410_08630.exp_planarCommMatrix_of_pos`,
  `Papers.arxiv_2410_08630.exp_smul_planarTracelessGen_of_eq_zero`,
  `Papers.arxiv_2410_08630.exp_planarCommMatrix_of_eq_zero`,
  `Papers.arxiv_2410_08630.tendsto_exp_planarCommMatrix_parabolic`,
  `Papers.arxiv_2410_08630.exp_smul_planarTracelessGen_of_neg`,
  `Papers.arxiv_2410_08630.exp_planarCommMatrix_of_neg`,
  `Papers.arxiv_2410_08630.map_ofReal_exp_smul_planarTracelessGen`,
  `Papers.arxiv_2410_08630.smul_planarTracelessGen_zero_mulVec_fst`,
  `Papers.arxiv_2410_08630.smul_planarTracelessGen_zero_mulVec_snd`.

## Formalization Notes

In `arXiv:2410.08630v1`, Section 2 contains four related formula discrepancies:
1. Equation `(12)` writes `γ = (1 / 2) √(4 α² + β²)` instead of `γ = (1 / 2) √(4 α + β²)`
   (`Papers.arxiv_2410_08630.erratum1_eq12_counterexample`; note that the parabolic relation
   `α = -β² / 4` in `(16)` and the imaginary-`γ` discussion in Section 2.1 implicitly rely on
   `4 α + β²`).
2. Equation `(13)` writes `v_± = (1 / α) (-β / 2 ± γ, 1)`, scaling both components by `1 / α`
   rather than only the first coordinate as in the columns of `Q` in Equation `(14)`
   (`Papers.arxiv_2410_08630.erratum1_eq13_counterexample`).
3. Equation `(15)` omits the overall factor `1 / (2 γ)` and writes `0` in place of `β` in the
   bottom-right entry of the second matrix summand
   (`Papers.arxiv_2410_08630.erratum1_eq15_counterexample`); the repaired hyperbolic identity is
   proved in `Papers.arxiv_2410_08630.exp_smul_planarTracelessGen_of_pos`.
4. Equation `(17)` pairs `v_+ = (1, 0)` and `v_- = (1 / β, 1)` with `ν_± = ± γ g(t)` (`γ = |β|/2`)
   when `α = 0` and `γ ≠ 0`; in fact `(1, 0)` and `(1 / β, 1)` have eigenvalues `-(β / 2) g(t)` and
   `+(β / 2) g(t)`, which swap the `ν_+` and `ν_-` branches whenever `β > 0` and `g(t) ≠ 0`
   (`Papers.arxiv_2410_08630.erratum1_eq17_branch_counterexample`,
   `Papers.arxiv_2410_08630.smul_planarTracelessGen_zero_mulVec_fst`,
   `Papers.arxiv_2410_08630.smul_planarTracelessGen_zero_mulVec_snd`).
-/

public section

namespace Papers.arxiv_2410_08630

open Set Polynomial
open scoped Matrix Matrix.Norms.Operator Topology

section PrivateHelpers

private lemma hasDerivAt_matrix_iff {m n α : Type*} [Finite m] [Finite n]
    [NormedAddCommGroup α] [NormedSpace ℝ α] {f : ℝ → Matrix m n α} {f' : Matrix m n α} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i j, HasDerivAt (fun s ↦ f s i j) (f' i j) t := by
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  exact (hasDerivAt_pi (φ := fun s i ↦ f s i) (φ' := fun i ↦ f' i)).trans
    (forall_congr' fun _ ↦ hasDerivAt_pi)

private lemma exp_smul_eq_of_hasDerivAt {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] {M : B} {F : ℝ → B} (hF0 : F 0 = 1)
    (hF : ∀ g : ℝ, HasDerivAt F (M * F g) g) (g : ℝ) :
    NormedSpace.exp (g • M) = F g := by
  let G : ℝ → B := fun s ↦ NormedSpace.exp ((-s) • M) * F s
  have hG (s : ℝ) : HasDerivAt G 0 s := by
    have hleft : HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp ((-τ) • M))
        (-(NormedSpace.exp ((-s) • M) * M)) s := by
      simpa only [smul_neg, neg_smul, mul_neg] using hasDerivAt_exp_smul_const (𝕂 := ℝ) (-M) s
    exact (hleft.mul (hF s)).congr_deriv (by rw [neg_mul, mul_assoc, neg_add_cancel])
  have hconst : G g = 1 := by
    rw [is_const_of_deriv_eq_zero (fun s ↦ (hG s).differentiableAt) (fun s ↦ (hG s).deriv) g 0]
    simp [G, hF0]
  calc NormedSpace.exp (g • M)
      = NormedSpace.exp (g • M) * G g := by rw [hconst, mul_one]
    _ = (NormedSpace.exp (g • M) * NormedSpace.exp ((-g) • M)) * F g := by
          simp only [G, mul_assoc]
    _ = NormedSpace.exp ((g + -g) • M) * F g := by rw [← NormedSpace.exp_add_smul]
    _ = F g := by simp

end PrivateHelpers

/-! ### Spectral Decomposition & Closed-Form Exponentials -/

section SpectralAndClosedForm

/-- The discriminant parameter `4 * α + β ^ 2` governing the trichotomy of
`planarTracelessGen α β`. -/
def planarDiscr (α β : ℝ) : ℝ :=
  4 * α + β ^ 2

/-- Unfolded formula for `planarDiscr`. -/
theorem planarDiscr_def (α β : ℝ) : planarDiscr α β = 4 * α + β ^ 2 := by rfl

@[simp, grind =]
theorem planarDiscr_apply (α β : ℝ) : planarDiscr α β = 4 * α + β ^ 2 := by rfl

/-- The nonnegative hyperbolic rate `γ = √(4 * α + β ^ 2) / 2`. -/
noncomputable def planarGamma (α β : ℝ) : ℝ :=
  Real.sqrt (4 * α + β ^ 2) / 2

/-- Unfolded formula for `planarGamma`. -/
theorem planarGamma_def (α β : ℝ) : planarGamma α β = Real.sqrt (4 * α + β ^ 2) / 2 := by rfl

@[simp, grind =]
theorem planarGamma_apply (α β : ℝ) : planarGamma α β = Real.sqrt (4 * α + β ^ 2) / 2 := by rfl

/-- Nonnegativity of `planarGamma`. -/
theorem planarGamma_nonneg (α β : ℝ) : 0 ≤ planarGamma α β := by
  rw [planarGamma_def]
  positivity

/-- Strict positivity characterization `0 < planarGamma α β ↔ 0 < 4 * α + β ^ 2`. -/
theorem planarGamma_pos_iff (α β : ℝ) : 0 < planarGamma α β ↔ 0 < 4 * α + β ^ 2 := by
  rw [planarGamma_def, div_pos_iff_of_pos_right two_pos, Real.sqrt_pos]

/-- Vanishing of `planarGamma` on the parabolic locus `4 * α + β ^ 2 = 0`. -/
theorem planarGamma_eq_zero_of_eq_zero {α β : ℝ} (h : 4 * α + β ^ 2 = 0) :
    planarGamma α β = 0 := by
  simp [h]

/-- Square identity `planarGamma α β ^ 2 = (4 * α + β ^ 2) / 4` when `0 ≤ 4 * α + β ^ 2`. -/
theorem planarGamma_sq {α β : ℝ} (h : 0 ≤ 4 * α + β ^ 2) :
    planarGamma α β ^ 2 = (4 * α + β ^ 2) / 4 := by
  rw [planarGamma_def, div_pow, Real.sq_sqrt h]
  norm_num

/-- The elliptic angular frequency `ω = √(-(4 * α + β ^ 2)) / 2` in the negative-discriminant
regime `4 * α + β ^ 2 < 0`. -/
noncomputable def planarOmega (α β : ℝ) : ℝ :=
  Real.sqrt (-(4 * α + β ^ 2)) / 2

/-- Unfolded formula for `planarOmega`. -/
theorem planarOmega_def (α β : ℝ) : planarOmega α β = Real.sqrt (-(4 * α + β ^ 2)) / 2 := by rfl

@[simp, grind =]
theorem planarOmega_apply (α β : ℝ) : planarOmega α β = Real.sqrt (-(4 * α + β ^ 2)) / 2 := by rfl

/-- Nonnegativity of `planarOmega`. -/
theorem planarOmega_nonneg (α β : ℝ) : 0 ≤ planarOmega α β := by
  rw [planarOmega_def]
  positivity

/-- Strict positivity characterization `0 < planarOmega α β ↔ 4 * α + β ^ 2 < 0`. -/
theorem planarOmega_pos_iff (α β : ℝ) : 0 < planarOmega α β ↔ 4 * α + β ^ 2 < 0 := by
  rw [planarOmega_def, div_pos_iff_of_pos_right two_pos, Real.sqrt_pos, neg_pos]

/-- Square identity `planarOmega α β ^ 2 = -(4 * α + β ^ 2) / 4` when `4 * α + β ^ 2 ≤ 0`. -/
theorem planarOmega_sq {α β : ℝ} (h : 4 * α + β ^ 2 ≤ 0) :
    planarOmega α β ^ 2 = -(4 * α + β ^ 2) / 4 := by
  rw [planarOmega_def, div_pow, Real.sq_sqrt (neg_nonneg.2 h)]
  norm_num

/-- Characteristic polynomial of `g • planarTracelessGen α β` over any characteristic-zero field. -/
theorem charpoly_smul_planarTracelessGen {R : Type*} [Field R] [CharZero R] (α β g : R) :
    (g • planarTracelessGen α β).charpoly =
      Polynomial.X ^ 2 - Polynomial.C ((4 * α + β ^ 2) / 4 * g ^ 2) := by
  rw [Matrix.charpoly_fin_two, Matrix.trace_smul, trace_planarTracelessGen, smul_zero, map_zero,
    zero_mul, sub_zero, Matrix.det_smul, Fintype.card_fin, det_planarTracelessGen,
    sub_eq_add_neg, ← map_neg]
  congr 2
  ring

/-- Real eigenvalue characterization of `g • planarTracelessGen α β` when `0 ≤ 4 * α + β ^ 2`. -/
theorem isRoot_charpoly_smul_planarTracelessGen_iff {α β : ℝ} (h : 0 ≤ 4 * α + β ^ 2)
    (g μ : ℝ) :
    (g • planarTracelessGen α β).charpoly.IsRoot μ ↔
      μ = planarGamma α β * g ∨ μ = -(planarGamma α β * g) := by
  rw [charpoly_smul_planarTracelessGen, Polynomial.IsRoot.def, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, ← planarGamma_sq h, ← mul_pow,
    sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]

/-- Complex eigenvalue characterization of `g • planarTracelessGen α β` for any square root `γ : ℂ`
satisfying `γ ^ 2 = (4 * α + β ^ 2) / 4`. -/
theorem isRoot_charpoly_smul_planarTracelessGen_complex_iff {α β g γ μ : ℂ}
    (hγ : γ ^ 2 = (4 * α + β ^ 2) / 4) :
    (g • planarTracelessGen α β).charpoly.IsRoot μ ↔ μ = γ * g ∨ μ = -(γ * g) := by
  rw [charpoly_smul_planarTracelessGen, Polynomial.IsRoot.def, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, ← hγ, ← mul_pow, sub_eq_zero,
    sq_eq_sq_iff_eq_or_eq_neg]

/-- Positive-branch eigenvector `[(-β / 2 + planarGamma α β) / α, 1]` of
`planarTracelessGen α β` when `α ≠ 0` and `0 < 4 * α + β ^ 2`. -/
noncomputable def planarEigvecPos (α β : ℝ) : Fin 2 → ℝ :=
  ![(-β / 2 + planarGamma α β) / α, 1]

/-- Unfolded vector literal for `planarEigvecPos`. -/
theorem planarEigvecPos_def (α β : ℝ) :
    planarEigvecPos α β = ![(-β / 2 + planarGamma α β) / α, 1] := by rfl

@[simp, grind =]
theorem planarEigvecPos_apply (α β : ℝ) (i : Fin 2) :
    planarEigvecPos α β i = if i = 0 then (-β / 2 + planarGamma α β) / α else 1 := by
  fin_cases i <;> rfl

/-- Negative-branch eigenvector `[(-β / 2 - planarGamma α β) / α, 1]` of
`planarTracelessGen α β` when `α ≠ 0` and `0 < 4 * α + β ^ 2`. -/
noncomputable def planarEigvecNeg (α β : ℝ) : Fin 2 → ℝ :=
  ![(-β / 2 - planarGamma α β) / α, 1]

/-- Unfolded vector literal for `planarEigvecNeg`. -/
theorem planarEigvecNeg_def (α β : ℝ) :
    planarEigvecNeg α β = ![(-β / 2 - planarGamma α β) / α, 1] := by rfl

@[simp, grind =]
theorem planarEigvecNeg_apply (α β : ℝ) (i : Fin 2) :
    planarEigvecNeg α β i = if i = 0 then (-β / 2 - planarGamma α β) / α else 1 := by
  fin_cases i <;> rfl

/-- The `2 × 2` modal matrix whose columns are `planarEigvecPos α β` and
`planarEigvecNeg α β`. -/
noncomputable def planarModalMatrix (α β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if j = 0 then planarEigvecPos α β i else planarEigvecNeg α β i

/-- Unfolded `Matrix.of` formula for `planarModalMatrix`. -/
theorem planarModalMatrix_def (α β : ℝ) :
    planarModalMatrix α β =
      Matrix.of fun i j ↦ if j = 0 then planarEigvecPos α β i else planarEigvecNeg α β i := by
  rfl

@[simp, grind =]
theorem planarModalMatrix_apply (α β : ℝ) (i j : Fin 2) :
    planarModalMatrix α β i j =
      if j = 0 then planarEigvecPos α β i else planarEigvecNeg α β i := by
  rfl

/-- Positive-branch eigenvector identity `(g • K) *ᵥ v_+ = (γ g) • v_+` for `α ≠ 0` and
`0 < 4 * α + β ^ 2`. -/
theorem smul_planarTracelessGen_mulVec_planarEigvecPos {α β : ℝ} (hα : α ≠ 0)
    (hΔ : 0 < 4 * α + β ^ 2) (g : ℝ) :
    (g • planarTracelessGen α β) *ᵥ planarEigvecPos α β =
      (planarGamma α β * g) • planarEigvecPos α β := by
  have hsq : (Real.sqrt (4 * α + β ^ 2) / 2) ^ 2 = (4 * α + β ^ 2) / 4 := planarGamma_sq hΔ.le
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.smul_apply, planarTracelessGen_apply, ↓reduceIte, one_ne_zero, planarEigvecPos_apply,
      planarGamma_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hα]
    linear_combination -4 * g * hsq
  · simp only [Fin.mk_one, Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.smul_apply, planarTracelessGen_apply, one_ne_zero, ↓reduceIte, planarEigvecPos_apply,
      planarGamma_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    field_simp [hα]
    ring

/-- Negative-branch eigenvector identity `(g • K) *ᵥ v_- = -(γ g) • v_-` for `α ≠ 0` and
`0 < 4 * α + β ^ 2`. -/
theorem smul_planarTracelessGen_mulVec_planarEigvecNeg {α β : ℝ} (hα : α ≠ 0)
    (hΔ : 0 < 4 * α + β ^ 2) (g : ℝ) :
    (g • planarTracelessGen α β) *ᵥ planarEigvecNeg α β =
      -(planarGamma α β * g) • planarEigvecNeg α β := by
  have hsq : (Real.sqrt (4 * α + β ^ 2) / 2) ^ 2 = (4 * α + β ^ 2) / 4 := planarGamma_sq hΔ.le
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.smul_apply, planarTracelessGen_apply, ↓reduceIte, one_ne_zero, planarEigvecNeg_apply,
      planarGamma_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hα]
    linear_combination -4 * g * hsq
  · simp only [Fin.mk_one, Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.smul_apply, planarTracelessGen_apply, one_ne_zero, ↓reduceIte, planarEigvecNeg_apply,
      planarGamma_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    field_simp [hα]
    ring

/-- Determinant of the modal matrix `planarModalMatrix`. -/
@[simp]
theorem det_planarModalMatrix (α β : ℝ) :
    (planarModalMatrix α β).det = 2 * planarGamma α β / α := by
  rw [Matrix.det_fin_two]
  simp only [Fin.isValue, planarModalMatrix_apply, ↓reduceIte, one_ne_zero, planarEigvecPos_apply,
    planarEigvecNeg_apply, planarGamma_apply]
  ring

/-- Invertibility of `planarModalMatrix α β` when `α ≠ 0` and `0 < 4 * α + β ^ 2`. -/
theorem isUnit_planarModalMatrix {α β : ℝ} (hα : α ≠ 0) (hΔ : 0 < 4 * α + β ^ 2) :
    IsUnit (planarModalMatrix α β) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_planarModalMatrix]
  have hγ : 0 < planarGamma α β := (planarGamma_pos_iff α β).2 hΔ
  exact div_ne_zero (mul_ne_zero two_ne_zero hγ.ne') hα

/-- Spectral diagonalization `Q⁻¹ * (g • K) * Q = diagonal ![γ g, -γ g]` when `α ≠ 0` and
`0 < 4 * α + β ^ 2`. -/
theorem planarModalMatrix_inv_mul_smul_planarTracelessGen_mul {α β : ℝ} (hα : α ≠ 0)
    (hΔ : 0 < 4 * α + β ^ 2) (g : ℝ) :
    (planarModalMatrix α β)⁻¹ * (g • planarTracelessGen α β) * planarModalMatrix α β =
      Matrix.diagonal ![planarGamma α β * g, -(planarGamma α β * g)] := by
  have hQunit : IsUnit (planarModalMatrix α β).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_planarModalMatrix hα hΔ)
  have hcol : (g • planarTracelessGen α β) * planarModalMatrix α β =
      planarModalMatrix α β * Matrix.diagonal ![planarGamma α β * g, -(planarGamma α β * g)] := by
    have hpos := smul_planarTracelessGen_mulVec_planarEigvecPos hα hΔ g
    have hneg := smul_planarTracelessGen_mulVec_planarEigvecNeg hα hΔ g
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using
        congrFun hpos 0
    · simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using
        congrFun hneg 0
    · simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using
        congrFun hpos 1
    · simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using
        congrFun hneg 1
  rw [Matrix.mul_assoc, hcol, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQunit, Matrix.one_mul]

/-- Modal-diagonalized exponential identity `Q * exp(diag ![γ g, -γ g]) * Q⁻¹ = exp(g • K)` when
`α ≠ 0` and `0 < 4 * α + β ^ 2`. -/
theorem exp_smul_planarTracelessGen_eq_modal_conj {α β : ℝ} (hα : α ≠ 0)
    (hΔ : 0 < 4 * α + β ^ 2) (g : ℝ) :
    planarModalMatrix α β *
        NormedSpace.exp (Matrix.diagonal ![planarGamma α β * g, -(planarGamma α β * g)]) *
        (planarModalMatrix α β)⁻¹ =
      NormedSpace.exp (g • planarTracelessGen α β) := by
  let _ : NormedAlgebra ℚ ℝ := NormedAlgebra.restrictScalars ℚ ℝ ℝ
  have hQunit : IsUnit (planarModalMatrix α β).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_planarModalMatrix hα hΔ)
  let u : (Matrix (Fin 2) (Fin 2) ℝ)ˣ := (isUnit_planarModalMatrix hα hΔ).unit
  have hu_val : (u : Matrix (Fin 2) (Fin 2) ℝ) = planarModalMatrix α β := rfl
  have hu_inv : (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) = (planarModalMatrix α β)⁻¹ := by
    calc (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℝ)
        = (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *
            (planarModalMatrix α β * (planarModalMatrix α β)⁻¹) := by
            rw [Matrix.mul_nonsing_inv _ hQunit, Matrix.mul_one]
      _ = ((↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) * ↑u) * (planarModalMatrix α β)⁻¹ := by
            rw [hu_val, Matrix.mul_assoc]
      _ = (planarModalMatrix α β)⁻¹ := by rw [Units.inv_mul, Matrix.one_mul]
  have hconj := Matrix.exp_units_conj u
    (Matrix.diagonal ![planarGamma α β * g, -(planarGamma α β * g)])
  rw [hu_val, hu_inv] at hconj
  rw [← hconj]
  congr 1
  calc planarModalMatrix α β *
        Matrix.diagonal ![planarGamma α β * g, -(planarGamma α β * g)] *
        (planarModalMatrix α β)⁻¹
      = planarModalMatrix α β *
          ((planarModalMatrix α β)⁻¹ * (g • planarTracelessGen α β) * planarModalMatrix α β) *
          (planarModalMatrix α β)⁻¹ := by
          rw [← planarModalMatrix_inv_mul_smul_planarTracelessGen_mul hα hΔ g]
    _ = (planarModalMatrix α β * (planarModalMatrix α β)⁻¹) * (g • planarTracelessGen α β) *
          (planarModalMatrix α β * (planarModalMatrix α β)⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = g • planarTracelessGen α β := by
          rw [Matrix.mul_nonsing_inv _ hQunit, Matrix.one_mul, Matrix.mul_one]

/-- First upper-triangular eigenvector `![1, 0]` of `g • planarTracelessGen 0 β` with eigenvalue
`-β / 2 * g`. -/
theorem smul_planarTracelessGen_zero_mulVec_fst (β g : ℝ) :
    (g • planarTracelessGen 0 β) *ᵥ ![1, 0] = (-β / 2 * g) • ![1, 0] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

/-- Second upper-triangular eigenvector `![1 / β, 1]` of `g • planarTracelessGen 0 β` with
eigenvalue `β / 2 * g` when `β ≠ 0`. -/
theorem smul_planarTracelessGen_zero_mulVec_snd {β : ℝ} (hβ : β ≠ 0) (g : ℝ) :
    (g • planarTracelessGen 0 β) *ᵥ ![1 / β, 1] = (β / 2 * g) • ![1 / β, 1] := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.smul_apply, planarTracelessGen_apply, ↓reduceIte, one_ne_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
    field_simp [hβ]
    ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma exp_smul_planarTracelessGen_aux {𝕜 : Type*} [RCLike 𝕜] (α β : 𝕜) (u v : ℝ → 𝕜)
    (hu0 : u 0 = 1) (hv0 : v 0 = 0)
    (hu : ∀ s : ℝ, HasDerivAt u (((4 * α + β ^ 2) / 4) * v s) s)
    (hv : ∀ s : ℝ, HasDerivAt v (u s) s) (g : ℝ) :
    NormedSpace.exp ((g : ℝ) • planarTracelessGen α β) =
      u g • 1 + v g • planarTracelessGen α β := by
  let F : ℝ → Matrix (Fin 2) (Fin 2) 𝕜 :=
    fun s ↦ u s • 1 + v s • planarTracelessGen α β
  have hF0 : F 0 = 1 := by simp [F, hu0, hv0]
  have hF (s : ℝ) : HasDerivAt F (planarTracelessGen α β * F s) s := by
    have hmul : planarTracelessGen α β * F s =
        (((4 * α + β ^ 2) / 4) * v s) • 1 + u s • planarTracelessGen α β := by
      dsimp only [F]
      rw [mul_add, mul_smul_comm, mul_one, mul_smul_comm, ← sq, planarTracelessGen_sq, smul_smul,
        mul_comm (v s), add_comm]
    rw [hmul, hasDerivAt_matrix_iff]
    intro i j
    change HasDerivAt (fun τ ↦ u τ * (1 : Matrix (Fin 2) (Fin 2) 𝕜) i j +
        v τ * planarTracelessGen α β i j)
      (((4 * α + β ^ 2) / 4) * v s * (1 : Matrix (Fin 2) (Fin 2) 𝕜) i j +
        u s * planarTracelessGen α β i j) s
    exact ((hu s).mul_const ((1 : Matrix (Fin 2) (Fin 2) 𝕜) i j)).add
      ((hv s).mul_const (planarTracelessGen α β i j))
  exact exp_smul_eq_of_hasDerivAt hF0 hF g

/-- Closed-form hyperbolic matrix exponential: when `0 < 4 * α + β ^ 2`,
`NormedSpace.exp (g • K) = Real.cosh (γ * g) • 1 + (Real.sinh (γ * g) / γ) • K` for
`K = planarTracelessGen α β` and `γ = planarGamma α β`. -/
theorem exp_smul_planarTracelessGen_of_pos {α β : ℝ} (hΔ : 0 < 4 * α + β ^ 2) (g : ℝ) :
    NormedSpace.exp (g • planarTracelessGen α β) =
      Real.cosh (planarGamma α β * g) • 1 +
        (Real.sinh (planarGamma α β * g) / planarGamma α β) • planarTracelessGen α β := by
  set γ := planarGamma α β
  have hγ : γ ≠ 0 := ((planarGamma_pos_iff α β).2 hΔ).ne'
  have hsq : γ ^ 2 = (4 * α + β ^ 2) / 4 := planarGamma_sq hΔ.le
  refine exp_smul_planarTracelessGen_aux α β (fun s ↦ Real.cosh (γ * s))
    (fun s ↦ Real.sinh (γ * s) / γ) (by simp) (by simp) (fun s ↦ ?_) (fun s ↦ ?_) g
  · refine ((Real.hasDerivAt_cosh (γ * s)).comp s ((hasDerivAt_id s).const_mul γ)).congr_deriv ?_
    rw [mul_one, ← hsq]
    field_simp [hγ]
  · refine (((Real.hasDerivAt_sinh (γ * s)).comp s ((hasDerivAt_id s).const_mul γ)).div_const
        γ).congr_deriv ?_
    rw [mul_one, mul_div_cancel_right₀ _ hγ]

/-- Closed-form hyperbolic exponential of `planarCommMatrix α β f g` when `0 < 4 * α + β ^ 2`
(holding for all real `α`, including `α = 0` with `β ≠ 0`). -/
theorem exp_planarCommMatrix_of_pos {α β : ℝ} (hΔ : 0 < 4 * α + β ^ 2) (f g : ℝ) :
    NormedSpace.exp (planarCommMatrix α β f g) =
      Real.exp (f + β / 2 * g) •
        (Real.cosh (planarGamma α β * g) • 1 +
          (Real.sinh (planarGamma α β * g) / planarGamma α β) • planarTracelessGen α β) := by
  rw [exp_planarCommMatrix_eq_exp_smul_exp, exp_smul_planarTracelessGen_of_pos hΔ]

/-- Closed-form parabolic matrix exponential: on the repeated-root locus `4 * α + β ^ 2 = 0`,
`planarTracelessGen α β` is nilpotent of index `2` and `exp (g • K) = 1 + g • K`. -/
theorem exp_smul_planarTracelessGen_of_eq_zero {α β : ℝ} (hΔ : 4 * α + β ^ 2 = 0) (g : ℝ) :
    NormedSpace.exp (g • planarTracelessGen α β) = 1 + g • planarTracelessGen α β := by
  simpa only [one_smul] using exp_smul_planarTracelessGen_aux α β (fun _ ↦ 1) (fun s ↦ s)
    rfl rfl (fun s ↦ by simpa [hΔ] using hasDerivAt_const s (1 : ℝ)) hasDerivAt_id g

/-- Closed-form parabolic exponential of `planarCommMatrix α β f g` entrywise when
`4 * α + β ^ 2 = 0`. -/
theorem exp_planarCommMatrix_of_eq_zero {α β : ℝ} (hΔ : 4 * α + β ^ 2 = 0) (f g : ℝ) :
    NormedSpace.exp (planarCommMatrix α β f g) =
      Real.exp (f + β / 2 * g) • Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 1 - β / 2 * g else g)
        else (if j = 0 then -β ^ 2 / 4 * g else 1 + β / 2 * g) := by
  have hα : α = -β ^ 2 / 4 := by linarith
  rw [exp_planarCommMatrix_eq_exp_smul_exp, exp_smul_planarTracelessGen_of_eq_zero hΔ]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.add_apply, Matrix.one_apply,
      ↓reduceIte, zero_ne_one, one_ne_zero, Matrix.smul_apply, planarTracelessGen_apply,
      smul_eq_mul, Matrix.of_apply, hα] <;>
    ring

/-- Parabolic limit theorem: as `α → -β ^ 2 / 4`, `NormedSpace.exp (planarCommMatrix α β f g)`
converges to the parabolic exponential matrix. -/
theorem tendsto_exp_planarCommMatrix_parabolic (β f g : ℝ) :
    Filter.Tendsto (fun α ↦ NormedSpace.exp (planarCommMatrix α β f g)) (𝓝 (-β ^ 2 / 4))
      (𝓝 (Real.exp (f + β / 2 * g) • Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 1 - β / 2 * g else g)
        else (if j = 0 then -β ^ 2 / 4 * g else 1 + β / 2 * g))) := by
  rw [← exp_planarCommMatrix_of_eq_zero (α := -β ^ 2 / 4) (by ring) f g]
  have hM : Continuous fun α : ℝ ↦ planarCommMatrix α β f g := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
      planarCommMatrix_apply, ↓reduceIte, one_ne_zero] <;> fun_prop
  exact ((NormedSpace.exp_analytic (𝕂 := ℝ) _).continuousAt.comp hM.continuousAt).tendsto

/-- Closed-form elliptic matrix exponential: when `4 * α + β ^ 2 < 0`,
`NormedSpace.exp (g • K) = Real.cos (ω * g) • 1 + (Real.sin (ω * g) / ω) • K` where
`ω = planarOmega α β`. -/
theorem exp_smul_planarTracelessGen_of_neg {α β : ℝ} (hΔ : 4 * α + β ^ 2 < 0) (g : ℝ) :
    NormedSpace.exp (g • planarTracelessGen α β) =
      Real.cos (planarOmega α β * g) • 1 +
        (Real.sin (planarOmega α β * g) / planarOmega α β) • planarTracelessGen α β := by
  set ω := planarOmega α β
  have hω : ω ≠ 0 := ((planarOmega_pos_iff α β).2 hΔ).ne'
  have hsq : ω ^ 2 = -(4 * α + β ^ 2) / 4 := planarOmega_sq hΔ.le
  refine exp_smul_planarTracelessGen_aux α β (fun s ↦ Real.cos (ω * s))
    (fun s ↦ Real.sin (ω * s) / ω) (by simp) (by simp) (fun s ↦ ?_) (fun s ↦ ?_) g
  · refine ((Real.hasDerivAt_cos (ω * s)).comp s ((hasDerivAt_id s).const_mul ω)).congr_deriv ?_
    have hc : (4 * α + β ^ 2) / 4 = -ω ^ 2 := by linarith
    rw [mul_one, hc]
    field_simp [hω]
  · refine (((Real.hasDerivAt_sin (ω * s)).comp s ((hasDerivAt_id s).const_mul ω)).div_const
        ω).congr_deriv ?_
    rw [mul_one, mul_div_cancel_right₀ _ hω]

/-- Closed-form elliptic exponential of `planarCommMatrix α β f g` when `4 * α + β ^ 2 < 0`. -/
theorem exp_planarCommMatrix_of_neg {α β : ℝ} (hΔ : 4 * α + β ^ 2 < 0) (f g : ℝ) :
    NormedSpace.exp (planarCommMatrix α β f g) =
      Real.exp (f + β / 2 * g) •
        (Real.cos (planarOmega α β * g) • 1 +
          (Real.sin (planarOmega α β * g) / planarOmega α β) • planarTracelessGen α β) := by
  rw [exp_planarCommMatrix_eq_exp_smul_exp, exp_smul_planarTracelessGen_of_neg hΔ]

/-- Unified complex hyperbolic exponential formula: for any `γ : ℂ` with `γ ≠ 0` and
`γ ^ 2 = ((4 * α + β ^ 2 : ℝ) : ℂ) / 4`, embedding `exp (g • planarTracelessGen α β)` into `ℂ`
yields `Complex.cosh (γ * g) • 1 + (Complex.sinh (γ * g) / γ) • (planarTracelessGen α β).map ...`.
-/
theorem map_ofReal_exp_smul_planarTracelessGen {α β : ℝ} (g : ℝ) {γ : ℂ} (hγ0 : γ ≠ 0)
    (hγ : γ ^ 2 = ((4 * α + β ^ 2 : ℝ) : ℂ) / 4) :
    (NormedSpace.exp (g • planarTracelessGen α β)).map Complex.ofReal =
      Complex.cosh (γ * g) • 1 +
        (Complex.sinh (γ * g) / γ) • (planarTracelessGen α β).map Complex.ofReal := by
  let K : Matrix (Fin 2) (Fin 2) ℝ := planarTracelessGen α β
  let Kℂ : Matrix (Fin 2) (Fin 2) ℂ := K.map Complex.ofReal
  have hmap_exp : ∀ s : ℝ, (NormedSpace.exp (s • K)).map Complex.ofReal =
      NormedSpace.exp (s • Kℂ) := by
    refine fun s ↦ (exp_smul_eq_of_hasDerivAt (M := Kℂ)
      (F := fun τ ↦ (NormedSpace.exp (τ • K)).map Complex.ofReal) ?_ (fun τ ↦ ?_) s).symm
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · have hreal : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • K))
          (K * NormedSpace.exp (τ • K)) τ :=
        hasDerivAt_exp_smul_const' (𝕂 := ℝ) K τ
      refine hasDerivAt_matrix_iff.2 fun i j ↦ ?_
      have hij := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ
        (hasDerivAt_matrix_iff.1 hreal i j)
      refine hij.congr_deriv ?_
      simp [Kℂ, Matrix.mul_apply, Fin.sum_univ_two]
  have hKℂ : Kℂ = planarTracelessGen (α : ℂ) (β : ℂ) := planarTracelessGen_map_ofReal α β
  rw [hmap_exp g, hKℂ, planarTracelessGen_map_ofReal]
  refine exp_smul_planarTracelessGen_aux (α : ℂ) (β : ℂ)
    (fun s : ℝ ↦ Complex.cosh (γ * s)) (fun s : ℝ ↦ Complex.sinh (γ * s) / γ)
    (by simp) (by simp) (fun s ↦ ?_) (fun s ↦ ?_) g
  · have hlin : HasDerivAt (fun τ : ℝ ↦ γ * (τ : ℂ)) γ s :=
      ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul γ).congr_deriv (by simp)
    refine ((Complex.hasDerivAt_cosh (γ * s)).scomp s hlin).congr_deriv ?_
    have hc : ((4 : ℂ) * α + (β : ℂ) ^ 2) / 4 = γ ^ 2 := by
      simpa using hγ.symm
    rw [smul_eq_mul, hc]
    field_simp [hγ0]
  · have hlin : HasDerivAt (fun τ : ℝ ↦ γ * (τ : ℂ)) γ s :=
      ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul γ).congr_deriv (by simp)
    refine (((Complex.hasDerivAt_sinh (γ * s)).scomp s hlin).div_const γ).congr_deriv ?_
    rw [smul_eq_mul, mul_comm, mul_div_cancel_right₀ _ hγ0]

end SpectralAndClosedForm

/-! ### Real-Analytic Counterexample Witnesses -/

section ErratumWitnesses

/-- For constant real-analytic coefficients `a₁₁ = 0` and `a₁₂ = 1` with `t₀ = 0` evaluated at
`t = 1`, (1) `planarTracelessGen (-1) 0` has no real characteristic root while
`√(4 * (-1) ^ 2 + 0 ^ 2) / 2 = 1`, and (2) at `α = 2, β = 0` (`0 < 4 * α + β ^ 2`),
`√(4 * 2 ^ 2 + 0 ^ 2) / 2` is not a root of `(planarTracelessGen 2 0).charpoly`. -/
theorem erratum1_eq12_counterexample :
    (AnalyticOnNhd ℝ (fun _ : ℝ ↦ (0 : ℝ)) Set.univ ∧
      AnalyticOnNhd ℝ (fun _ : ℝ ↦ (1 : ℝ)) Set.univ) ∧
    matrixPrimitive (fun _ ↦ planarCommMatrix (-1) 0 0 1) 0 1 = planarTracelessGen (-1) 0 ∧
    (∀ μ : ℝ, ¬ (planarTracelessGen (-1 : ℝ) 0).charpoly.IsRoot μ) ∧
    ((0 : ℝ) < 4 * 2 + 0 ^ 2 ∧
      matrixPrimitive (fun _ ↦ planarCommMatrix 2 0 0 1) 0 1 = planarTracelessGen 2 0 ∧
      ¬ (planarTracelessGen (2 : ℝ) 0).charpoly.IsRoot
        (Real.sqrt (4 * (2 : ℝ) ^ 2 + 0 ^ 2) / 2)) := by
  refine ⟨⟨analyticOnNhd_const, analyticOnNhd_const⟩, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro μ hroot
    have h1 : (planarTracelessGen (-1 : ℝ) 0) = (1 : ℝ) • planarTracelessGen (-1 : ℝ) 0 := by simp
    rw [h1, charpoly_smul_planarTracelessGen, Polynomial.IsRoot.def] at hroot
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at hroot
    nlinarith [sq_nonneg μ]
  · norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro hroot
    have hval : Real.sqrt (4 * (2 : ℝ) ^ 2 + 0 ^ 2) / 2 = 2 := by
      rw [show (4 * (2 : ℝ) ^ 2 + 0 ^ 2 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    have h1 : (planarTracelessGen (2 : ℝ) 0) = (1 : ℝ) • planarTracelessGen (2 : ℝ) 0 := by simp
    rw [hval, h1, charpoly_smul_planarTracelessGen, Polynomial.IsRoot.def] at hroot
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at hroot
    norm_num at hroot

/-- For `α = 2, β = 0` (`α ≠ 0` and `0 < 4 * α + β ^ 2`) with constant real-analytic coefficients
`a₁₁ = 0, a₁₂ = 1`, the uniformly rescaled vector `(1 / 2) • ![-0 / 2 + planarGamma 2 0, 1]` is
not an eigenvector of `planarTracelessGen 2 0`. -/
theorem erratum1_eq13_counterexample :
    ((2 : ℝ) ≠ 0 ∧ (0 : ℝ) < 4 * 2 + 0 ^ 2) ∧
    (AnalyticOnNhd ℝ (fun _ : ℝ ↦ (0 : ℝ)) Set.univ ∧
      AnalyticOnNhd ℝ (fun _ : ℝ ↦ (1 : ℝ)) Set.univ) ∧
    ∀ μ : ℝ,
      planarTracelessGen (2 : ℝ) 0 *ᵥ ((1 / (2 : ℝ)) • ![-0 / 2 + planarGamma 2 0, 1]) ≠
        μ • ((1 / (2 : ℝ)) • ![-0 / 2 + planarGamma 2 0, 1]) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨analyticOnNhd_const, analyticOnNhd_const⟩, ?_⟩
  intro μ h
  have hγsq : planarGamma 2 0 ^ 2 = 2 :=
    (planarGamma_sq (α := 2) (β := 0) (by norm_num)).trans (by norm_num)
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, planarTracelessGen_apply,
    ↓reduceIte, one_ne_zero, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul] at h0 h1
  have hμ : μ = 2 * (Real.sqrt (4 * 2 + 0 ^ 2) / 2) := by
    simp only [planarGamma_apply] at h1
    linarith
  simp only [planarGamma_apply] at hγsq h0
  rw [hμ] at h0
  nlinarith

/-- For `α = 1, β = 2` (`α ≠ 0` and `0 < 4 * α + β ^ 2`) with constant real-analytic coefficients
`a₁₁ = 0, a₁₂ = 1`, both at `g = 0` and at `g = 1`, `NormedSpace.exp (g • planarTracelessGen 1 2)`
differs from `(2 γ cosh (γ g) - 2 sinh (γ g)) • 1 + (2 sinh (γ g)) • [[0, 1], [1, 0]]`. -/
theorem erratum1_eq15_counterexample :
    ((1 : ℝ) ≠ 0 ∧ (0 : ℝ) < 4 * 1 + 2 ^ 2) ∧
    (AnalyticOnNhd ℝ (fun _ : ℝ ↦ (0 : ℝ)) Set.univ ∧
      AnalyticOnNhd ℝ (fun _ : ℝ ↦ (1 : ℝ)) Set.univ) ∧
    NormedSpace.exp ((0 : ℝ) • planarTracelessGen 1 2) ≠
      (2 * planarGamma 1 2 * Real.cosh (planarGamma 1 2 * 0) -
          2 * Real.sinh (planarGamma 1 2 * 0)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (2 * Real.sinh (planarGamma 1 2 * 0)) •
          Matrix.of (fun i j : Fin 2 ↦
            if i = 0 then (if j = 0 then (0 : ℝ) else 1) else (if j = 0 then 1 else 0)) ∧
    NormedSpace.exp ((1 : ℝ) • planarTracelessGen 1 2) ≠
      (2 * planarGamma 1 2 * Real.cosh (planarGamma 1 2 * 1) -
          2 * Real.sinh (planarGamma 1 2 * 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (2 * Real.sinh (planarGamma 1 2 * 1)) •
          Matrix.of (fun i j : Fin 2 ↦
            if i = 0 then (if j = 0 then (0 : ℝ) else 1) else (if j = 0 then 1 else 0)) := by
  have hΔ : (0 : ℝ) < 4 * 1 + 2 ^ 2 := by norm_num
  have hγpos : 0 < planarGamma 1 2 := (planarGamma_pos_iff 1 2).2 hΔ
  have hγsq : planarGamma 1 2 ^ 2 = 2 :=
    (planarGamma_sq hΔ.le).trans (by norm_num)
  refine ⟨⟨one_ne_zero, hΔ⟩, ⟨analyticOnNhd_const, analyticOnNhd_const⟩, ?_, ?_⟩
  · intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_apply_eq, mul_zero, Real.cosh_zero,
      mul_one, Real.sinh_zero, sub_zero, add_zero, Matrix.smul_apply, smul_eq_mul,
      planarGamma_apply] at h00 hγsq
    nlinarith
  · intro h1
    rw [exp_smul_planarTracelessGen_of_pos hΔ 1] at h1
    have h01 := congrFun (congrFun h1 0) 1
    have hsinh : 0 < Real.sinh (planarGamma 1 2) := Real.sinh_pos_iff.2 hγpos
    have hne : Real.sinh (planarGamma 1 2) ≠ 0 := hsinh.ne'
    have hγne : planarGamma 1 2 ≠ 0 := hγpos.ne'
    simp only [Fin.isValue, mul_one, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      zero_ne_one, one_ne_zero, ↓reduceIte, smul_eq_mul, mul_zero, zero_add,
      planarTracelessGen_apply, Matrix.of_apply] at h01
    simp only [planarGamma_apply] at hγsq hne hγne h01
    field_simp [hγne] at h01
    have hsq1 : (1 : ℝ) ^ 2 = (Real.sqrt (4 + 2 ^ 2)) ^ 2 := congrArg (· ^ 2) h01
    rw [Real.sq_sqrt (by norm_num)] at hsq1
    norm_num at hsq1

/-- For `α = 0, β = 2` (`planarGamma 0 2 = 1 ≠ 0`) with constant real-analytic coefficients
`a₁₁ = 0, a₁₂ = 1` at `t = 1` (`g = 1`), `![1, 0]` has eigenvalue `-1 = -planarGamma 0 2` rather
than `+planarGamma 0 2`, and `![1 / 2, 1]` has eigenvalue `+1 = +planarGamma 0 2` rather than
`-planarGamma 0 2`. -/
theorem erratum1_eq17_branch_counterexample :
    planarGamma 0 2 = 1 ∧
    (AnalyticOnNhd ℝ (fun _ : ℝ ↦ (0 : ℝ)) Set.univ ∧
      AnalyticOnNhd ℝ (fun _ : ℝ ↦ (1 : ℝ)) Set.univ) ∧
    ((1 : ℝ) • planarTracelessGen (0 : ℝ) 2) *ᵥ ![(1 : ℝ), 0] ≠
      (planarGamma 0 2 * 1) • ![(1 : ℝ), 0] ∧
    ((1 : ℝ) • planarTracelessGen (0 : ℝ) 2) *ᵥ ![(1 : ℝ) / 2, 1] ≠
      -(planarGamma 0 2 * 1) • ![(1 : ℝ) / 2, 1] := by
  have hγ : planarGamma 0 2 = 1 := by
    rw [planarGamma_def, show (4 * (0 : ℝ) + 2 ^ 2 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨hγ, ⟨analyticOnNhd_const, analyticOnNhd_const⟩, ?_, ?_⟩
  · rw [smul_planarTracelessGen_zero_mulVec_fst, hγ]
    intro h
    have h0 := congrFun h 0
    norm_num at h0
  · rw [smul_planarTracelessGen_zero_mulVec_snd (two_ne_zero : (2 : ℝ) ≠ 0), hγ]
    intro h
    have h1 := congrFun h 1
    norm_num at h1

end ErratumWitnesses

end Papers.arxiv_2410_08630

end
