module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Lorraine, "Scalable Nested
   Optimization for Deep Learning", arXiv:2407.01526 (v1), https://arxiv.org/abs/2407.01526.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchurTriangular
public import PaperLib.Optimization.GameTheory.ZeroSum
public import Papers.arxiv_2407_01526.ComplexMomentumDynamics

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Complex Momentum Spectrum Factorization, Characteristic Cubics, and Bilinear Zero-Sum Convergence

Formalizes the spectral decomposition, characteristic cubic hierarchy, real-momentum impossibility,
and complex-momentum convergence theorems of Chapter 4 (*Complex Momentum for Optimization in
Games*) of Jonathan Lorraine, *Scalable Nested Optimization for Deep Learning*
(`arXiv:2407.01526v1`), under standard Lean axioms.

## Main declarations

- $3 \times 3$ eigenspace block and polynomial hierarchy (`cm_sec:poly`): `augEigenBlock`,
  `augEigenDetPoly`, `eval_charpoly_augEigenBlock`, `augEigenDetPoly_eq_R_poly`,
  `augEigenDetPoly_imag_eig`, `augEigenDetPoly_imag_conj_symm`, `augEigenDetPoly_imag_realLr`,
  `augEigenDetPoly_imag_propLr`, `augEigenDetPoly_imag_propLr_normSq`,
  `augEigenDetPoly_imag_propLr_polar`, `augEigenDetPoly_imag_propLr_pureImagBeta`.
- $3d \times 3d$ spectrum factorization (`cm_eq:spectrum_desired`):
  `hasEigenvalue_augDynamicsMatrix_iff`, `realMatrixSpectralRadius_augDynamicsMatrix_lt_iff`.
- Bilinear zero-sum games and real-momentum impossibility (`cm_thm:theorem_existence`):
  `bilinearGameHessian`, `bilinearGameHessian_ker_iff_isSaddlePointOn`,
  `eigenvalue_bilinearGameHessian_re_eq_zero`, `real_momentum_bilinear_not_contractive`.

## Source correspondence & errata

Anchored to `latex/complexMomentum/{main.tex,appendix.tex}`
(`arXiv:2407.01526v1`), `main.tex` lines 770–798 (`cm_eq:spectrum_desired`,
`cm_thm:theorem_existence`) and `appendix.tex` lines 424–583 (`cm_sec:poly`, `cm_sec:thm2`).
Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2407_01526

open Filter Polynomial
open scoped Topology InnerProductSpace RealInnerProductSpace Matrix

/-! ### 1. $3 \times 3$ Eigenspace Block and Characteristic Cubic Hierarchy -/

section EigenBlockPolynomials

/-- The $3 \times 3$ complex eigenspace block `J_k(λ)` of the augmented dynamics associated with a
joint-gradient Jacobian eigenvalue `lam : ℂ`. -/
def augEigenBlock (α β lam : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![(β.re : ℂ), -(β.im : ℂ), -lam],
    ![(β.im : ℂ), (β.re : ℂ), 0],
    ![((α * β).re : ℂ), -((α * β).im : ℂ), 1 - (α.re : ℂ) * lam]]

/-- Determinant polynomial `p_k(x) = det(J_k(λ) - x I)` matching Mathematica's
`CharacteristicPolynomial[J_k, x]`. -/
noncomputable def augEigenDetPoly (α β lam x : ℂ) : ℂ :=
  (augEigenBlock α β lam - x • 1).det

theorem eval_charpoly_augEigenBlock (α β lam x : ℂ) :
    (augEigenBlock α β lam).charpoly.eval x = -augEigenDetPoly α β lam x := by
  rw [Matrix.eval_charpoly, augEigenDetPoly]
  have hneg : Matrix.scalar (Fin 3) x - augEigenBlock α β lam = -(augEigenBlock α β lam - x • 1) :=
    Matrix.ext fun i j ↦ by by_cases h : i = j <;> simp [h]
  rw [hneg, Matrix.det_neg, Fintype.card_fin]; ring

private lemma hasEigenvalue_toLin'_iff_det_sub_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (μ : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' A) μ ↔ (A - μ • 1).det = 0 := by
  rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin',
    Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, Matrix.eval_charpoly]
  have hneg : Matrix.scalar n μ - A = -(A - μ • 1) :=
    Matrix.ext fun i j ↦ by by_cases h : i = j <;> simp [h]
  rw [hneg, Matrix.det_neg, mul_eq_zero]
  exact or_iff_right (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

theorem hasEigenvalue_augEigenBlock_iff (α β lam μ : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' (augEigenBlock α β lam)) μ ↔
      augEigenDetPoly α β lam μ = 0 :=
  hasEigenvalue_toLin'_iff_det_sub_eq_zero (augEigenBlock α β lam) μ

/-- Full symbolic expansion of `augEigenDetPoly α β lam x` in terms of `a = Re(β)`, `b = Im(β)`,
`c = Re(α)`, `d = Im(α)`, `r = Re(lam)`, and `u = Im(lam)`. -/
theorem augEigenDetPoly_eq_R_poly (α β lam x : ℂ) :
    let a : ℂ := β.re; let b : ℂ := β.im; let c : ℂ := α.re; let d : ℂ := α.im
    let r : ℂ := lam.re; let u : ℂ := lam.im
    augEigenDetPoly α β lam x =
      -a ^ 2 * x + a ^ 2 + a * c * r * x + Complex.I * a * c * u * x + 2 * a * x ^ 2 - 2 * a * x -
        b ^ 2 * x + b ^ 2 + b * d * r * x + Complex.I * b * d * u * x - c * r * x ^ 2 -
        Complex.I * c * u * x ^ 2 - x ^ 3 + x ^ 2 := by
  dsimp only; rw [augEigenDetPoly, augEigenBlock, Matrix.det_fin_three]
  conv_lhs => rw [← Complex.re_add_im lam]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1),
    Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 2),
    Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 0),
    Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 2),
    Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 0),
    Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 1),
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Complex.mul_re, Complex.mul_im, smul_eq_mul, mul_one,
    mul_zero, sub_zero]
  push_cast; ring

/-- Specialization of `augEigenDetPoly` to purely imaginary eigenvalue `lam = i u` (`u : ℝ`). -/
theorem augEigenDetPoly_imag_eig (α β : ℂ) (u : ℝ) (x : ℂ) :
    let a : ℂ := β.re; let b : ℂ := β.im; let c : ℂ := α.re; let d : ℂ := α.im
    augEigenDetPoly α β (Complex.I * (u : ℂ)) x =
      -a ^ 2 * x + a ^ 2 + Complex.I * a * c * u * x + 2 * a * x ^ 2 - 2 * a * x - b ^ 2 * x +
        b ^ 2 + Complex.I * b * d * u * x - Complex.I * c * u * x ^ 2 - x ^ 3 + x ^ 2 := by
  have h := augEigenDetPoly_eq_R_poly α β (Complex.I * (u : ℂ)) x
  have hre : (Complex.I * (u : ℂ)).re = 0 := by simp
  have him : (Complex.I * (u : ℂ)).im = u := by simp
  dsimp only at h ⊢; rw [h, hre, him]; push_cast; ring

/-- Specialization of `augEigenDetPoly` to real step size `α : ℝ` and imaginary `lam = i u`. -/
theorem augEigenDetPoly_imag_realLr (α : ℝ) (β : ℂ) (u : ℝ) (x : ℂ) :
    let a : ℂ := β.re; let b : ℂ := β.im
    augEigenDetPoly (α : ℂ) β (Complex.I * (u : ℂ)) x =
      x * (-a ^ 2 + Complex.I * a * α * u - 2 * a - b ^ 2) + a ^ 2 +
        x ^ 2 * (2 * a - Complex.I * α * u + 1) + b ^ 2 - x ^ 3 := by
  have h := augEigenDetPoly_imag_eig (α : ℂ) β u x
  dsimp only at h ⊢; rw [h, Complex.ofReal_re, Complex.ofReal_im]; push_cast; ring

/-- Conjugate symmetry of `augEigenDetPoly` between `+i u` and `-i u` when `α : ℝ`. -/
theorem augEigenDetPoly_imag_conj_symm (α : ℝ) (β : ℂ) (u : ℝ) (x : ℂ) :
    augEigenDetPoly (α : ℂ) β (-Complex.I * (u : ℂ)) (star x) =
      star (augEigenDetPoly (α : ℂ) β (Complex.I * (u : ℂ)) x) := by
  have hneg : -Complex.I * (u : ℂ) = Complex.I * ((-u : ℝ) : ℂ) := by push_cast; ring
  rw [hneg, augEigenDetPoly_imag_realLr, augEigenDetPoly_imag_realLr]
  simp only [map_sub, map_add, map_mul, map_pow, map_neg, Complex.star_def, Complex.conj_ofReal,
    Complex.conj_I, map_ofNat, map_one, Complex.ofReal_neg]; ring

theorem hasEigenvalue_augEigenBlock_neg_imag_iff (α : ℝ) (β : ℂ) (u : ℝ) (μ : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' (augEigenBlock (α : ℂ) β (-Complex.I * (u : ℂ)))) μ ↔
      Module.End.HasEigenvalue
        (Matrix.toLin' (augEigenBlock (α : ℂ) β (Complex.I * (u : ℂ)))) (star μ) := by
  rw [hasEigenvalue_augEigenBlock_iff, hasEigenvalue_augEigenBlock_iff]
  have h := augEigenDetPoly_imag_conj_symm α β u (star μ)
  rw [star_star] at h; rw [h, star_eq_zero]

/-- Inverse-eigenvalue proportional step size `α = α' / u` (`u ≠ 0`) eliminates `u` from
`augEigenDetPoly`. -/
theorem augEigenDetPoly_imag_propLr (α' : ℝ) {u : ℝ} (hu : u ≠ 0) (β x : ℂ) :
    let a : ℂ := β.re; let b : ℂ := β.im
    augEigenDetPoly ((α' / u : ℝ) : ℂ) β (Complex.I * (u : ℂ)) x =
      x * (-a ^ 2 + Complex.I * a * α' - 2 * a - b ^ 2) + a ^ 2 +
        x ^ 2 * (2 * a - Complex.I * α' + 1) + b ^ 2 - x ^ 3 := by
  rw [augEigenDetPoly_imag_realLr]; dsimp only
  have hcancel : (((α' / u : ℝ) : ℂ)) * (u : ℂ) = (α' : ℂ) := by
    norm_cast; exact div_mul_cancel₀ α' hu
  linear_combination (x * Complex.I * (β.re : ℂ) - x ^ 2 * Complex.I) * hcancel

/-- Squared-modulus form (`a^2 + b^2 = ‖β‖^2`) of `augEigenDetPoly` under `α = α' / u`. -/
theorem augEigenDetPoly_imag_propLr_normSq (α' : ℝ) {u : ℝ} (hu : u ≠ 0) (β x : ℂ) :
    augEigenDetPoly ((α' / u : ℝ) : ℂ) β (Complex.I * (u : ℂ)) x =
      x * ((β.re : ℂ) * (Complex.I * α' - 2) - (‖β‖ : ℂ) ^ 2) +
        x ^ 2 * (2 * (β.re : ℂ) - Complex.I * α' + 1) + (‖β‖ : ℂ) ^ 2 - x ^ 3 := by
  rw [augEigenDetPoly_imag_propLr α' hu β x]
  have hsq : ((‖β‖ : ℂ) ^ 2) = (β.re : ℂ) ^ 2 + (β.im : ℂ) ^ 2 := by
    norm_cast; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hsq]; ring

/-- Polar form (`Re(β) = ‖β‖ cos(arg β)`) of `augEigenDetPoly` under `α = α' / u`. -/
theorem augEigenDetPoly_imag_propLr_polar (α' : ℝ) {u : ℝ} (hu : u ≠ 0) (β x : ℂ) :
    augEigenDetPoly ((α' / u : ℝ) : ℂ) β (Complex.I * (u : ℂ)) x =
      x * ((‖β‖ : ℂ) * (Real.cos β.arg : ℂ) * (Complex.I * α' - 2) - (‖β‖ : ℂ) ^ 2) +
        x ^ 2 * (2 * (‖β‖ : ℂ) * (Real.cos β.arg : ℂ) - Complex.I * α' + 1) +
        (‖β‖ : ℂ) ^ 2 - x ^ 3 := by
  rw [augEigenDetPoly_imag_propLr_normSq α' hu β x]
  have hre : β.re = ‖β‖ * Real.cos β.arg := by
    have hp := congrArg Complex.re (complex_pow_eq_norm_pow_mul_cos_add_sin_arg β 1)
    simp only [pow_one, Nat.cast_one, one_mul, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im] at hp
    linear_combination hp
  rw [hre]; push_cast; ring

/-- Purely imaginary momentum (`Re(β) = 0`) form of `augEigenDetPoly` under `α = α' / u`. -/
theorem augEigenDetPoly_imag_propLr_pureImagBeta (α' : ℝ) {u : ℝ} (hu : u ≠ 0) {β : ℂ}
    (hβ : β.re = 0) (x : ℂ) :
    augEigenDetPoly ((α' / u : ℝ) : ℂ) β (Complex.I * (u : ℂ)) x =
      (‖β‖ : ℂ) ^ 2 - x * (‖β‖ : ℂ) ^ 2 - x ^ 2 * (Complex.I * α' - 1) - x ^ 3 := by
  rw [augEigenDetPoly_imag_propLr_normSq α' hu β x, hβ]; push_cast; ring

end EigenBlockPolynomials

/-! ### 2. Full $3d \times 3d$ Spectrum Factorization -/

section SpectrumFactorization

private lemma hasEigenvalue_conj_of_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {P Q : Matrix n n ℂ} (hPQ : P * Q = 1) (A : Matrix n n ℂ) (μ : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' (P * A * Q)) μ ↔
      Module.End.HasEigenvalue (Matrix.toLin' A) μ := by
  rw [hasEigenvalue_toLin'_iff_det_sub_eq_zero, hasEigenvalue_toLin'_iff_det_sub_eq_zero]
  have hdet : P.det * Q.det = 1 := by rw [← Matrix.det_mul, hPQ, Matrix.det_one]
  have hP : P.det ≠ 0 := left_ne_zero_of_mul_eq_one hdet
  have hQ : Q.det ≠ 0 := right_ne_zero_of_mul_eq_one hdet
  have hsub : P * A * Q - μ • 1 = P * (A - μ • 1) * Q := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPQ]
  rw [hsub, Matrix.det_mul, Matrix.det_mul, mul_eq_zero, mul_eq_zero]; simp [hP, hQ]

private lemma hasEigenvalue_reindex_iff {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) (A : Matrix m m ℂ) (μ : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' (A.reindex e e)) μ ↔
      Module.End.HasEigenvalue (Matrix.toLin' A) μ := by
  rw [hasEigenvalue_toLin'_iff_det_sub_eq_zero, hasEigenvalue_toLin'_iff_det_sub_eq_zero]
  have hsub : A.reindex e e - μ • 1 = (A - μ • 1).reindex e e := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [hsub, Matrix.det_reindex_self]

private def augDynamicsComplex {ι : Type*} [DecidableEq ι] (T : Matrix ι ι ℂ) (α β : ℂ) :
    Matrix (Fin 3 × ι) (Fin 3 × ι) ℂ :=
  Matrix.of fun p q ↦ match p.1, q.1 with
    | 0, 0 => if p.2 = q.2 then β.re else 0 | 0, 1 => if p.2 = q.2 then -β.im else 0
    | 0, 2 => -T p.2 q.2 | 1, 0 => if p.2 = q.2 then β.im else 0
    | 1, 1 => if p.2 = q.2 then β.re else 0 | 1, 2 => 0
    | 2, 0 => if p.2 = q.2 then (α * β).re else 0 | 2, 1 => if p.2 = q.2 then -(α * β).im else 0
    | 2, 2 => (if p.2 = q.2 then 1 else 0) - α.re * T p.2 q.2

private lemma map_ofReal_augDynamicsMatrix {ι : Type*} [DecidableEq ι] (H : Matrix ι ι ℝ)
    (α β : ℂ) : (augDynamicsMatrix H α β).map Complex.ofReal =
      augDynamicsComplex (H.map Complex.ofReal) α β := by
  ext ⟨i, k⟩ ⟨j, l⟩
  fin_cases i <;> fin_cases j <;> simp [augDynamicsComplex] <;> split_ifs <;> simp

private lemma reindex_augDynamicsComplex {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ)
    (T : Matrix ι ι ℂ) (α β : ℂ) :
    (augDynamicsComplex T α β).reindex (Equiv.prodCongr (Equiv.refl (Fin 3)) e)
      (Equiv.prodCongr (Equiv.refl (Fin 3)) e) = augDynamicsComplex (T.reindex e e) α β := by
  ext ⟨i, k⟩ ⟨j, l⟩; fin_cases i <;> fin_cases j <;> simp [augDynamicsComplex]

private lemma conj_blockDiag_augDynamicsComplex {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : star U * U = 1) (A : Matrix (Fin d) (Fin d) ℂ) (α β : ℂ) :
    let U₃ : Matrix (Fin 3 × Fin d) (Fin 3 × Fin d) ℂ :=
      Matrix.of fun p q ↦ if p.1 = q.1 then U p.2 q.2 else 0
    star U₃ * U₃ = 1 ∧
      star U₃ * augDynamicsComplex A α β * U₃ = augDynamicsComplex (star U * A * U) α β := by
  intro U₃
  have hblock : ∀ (M : Matrix (Fin 3 × Fin d) (Fin 3 × Fin d) ℂ) (i j : Fin 3) (k l : Fin d),
      (star U₃ * M * U₃) (i, k) (j, l) =
        (star U * (Matrix.of fun s₁ s₂ ↦ M (i, s₁) (j, s₂)) * U) k l := by
    intro M i j k l
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.star_apply, U₃, Matrix.of_apply]
    rw [Finset.sum_eq_single j (fun m₂ _ hm₂ ↦ by simp [hm₂])
      (fun h ↦ absurd (Finset.mem_univ j) h)]
    simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
    rw [Finset.sum_eq_single i (fun m₁ _ hm₁ ↦ by simp [hm₁])
      (fun h ↦ absurd (Finset.mem_univ i) h)]; simp
  have hscalar : ∀ (c : ℂ) (k l : Fin d),
      (star U * (Matrix.of fun s₁ s₂ : Fin d ↦ if s₁ = s₂ then c else 0) * U) k l =
        if k = l then c else 0 := by
    intro c k l
    have hc : (Matrix.of fun s₁ s₂ : Fin d ↦ if s₁ = s₂ then c else 0) = c • 1 := by
      ext s₁ s₂; by_cases h : s₁ = s₂ <;> simp [h]
    rw [hc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU]
    by_cases h : k = l <;> simp [h]
  refine ⟨Matrix.ext fun ⟨i, k⟩ ⟨j, l⟩ ↦ ?_, Matrix.ext fun ⟨i, k⟩ ⟨j, l⟩ ↦ ?_⟩
  · rw [← Matrix.mul_one (star U₃), hblock 1]
    by_cases hij : i = j
    · subst hij
      have hone : (Matrix.of fun s₁ s₂ : Fin d ↦ (1 : Matrix (Fin 3 × Fin d) _ ℂ) (i, s₁) (i, s₂)) =
          1 := by ext s₁ s₂; simp [Matrix.one_apply]
      rw [hone, Matrix.mul_one, hU]; simp [Matrix.one_apply]
    · have hzero : (Matrix.of fun s₁ s₂ : Fin d ↦
          (1 : Matrix (Fin 3 × Fin d) _ ℂ) (i, s₁) (j, s₂)) = 0 := by
        ext s₁ s₂; simp [hij]
      rw [hzero, Matrix.mul_zero, Matrix.zero_mul]; simp [hij]
  · rw [hblock]
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
    · simpa [augDynamicsComplex] using hscalar (β.re : ℂ) k l
    · simpa [augDynamicsComplex] using hscalar (-(β.im : ℂ)) k l
    · dsimp only [augDynamicsComplex, Matrix.of_apply]
      rw [show (Matrix.of fun s₁ s₂ ↦ -A s₁ s₂) = -A from rfl, Matrix.mul_neg, Matrix.neg_mul]; rfl
    · simpa [augDynamicsComplex] using hscalar (β.im : ℂ) k l
    · simpa [augDynamicsComplex] using hscalar (β.re : ℂ) k l
    · dsimp only [augDynamicsComplex, Matrix.of_apply]
      rw [show (Matrix.of fun _ _ : Fin d ↦ (0 : ℂ)) = 0 from rfl, Matrix.mul_zero, Matrix.zero_mul]
      rfl
    · simpa [augDynamicsComplex] using hscalar ((α * β).re : ℂ) k l
    · simpa [augDynamicsComplex] using hscalar (-((α * β).im : ℂ)) k l
    · have h22 : (Matrix.of fun s₁ s₂ : Fin d ↦
          (if s₁ = s₂ then (1 : ℂ) else 0) - (α.re : ℂ) * A s₁ s₂) = 1 - (α.re : ℂ) • A := by
        ext s₁ s₂; simp [Matrix.one_apply]
      simp only [augDynamicsComplex, Matrix.of_apply, h22, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one, hU, Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.one_apply]

private lemma det_augDynamicsComplex_sub_of_isUpperTriangular {d : ℕ}
    {T : Matrix (Fin d) (Fin d) ℂ} (hT : T.IsUpperTriangular) (α β x : ℂ) :
    (augDynamicsComplex T α β - x • 1).det = ∏ k : Fin d, augEigenDetPoly α β (T k k) x := by
  let M := augDynamicsComplex T α β - x • 1
  have hBT : M.BlockTriangular Prod.snd := by
    rintro ⟨i, k⟩ ⟨j, l⟩ hlk; change l < k at hlk
    have hkl : k ≠ l := ne_of_gt hlk
    have hTkl : T k l = 0 := hT hlk
    fin_cases i <;> fin_cases j <;> simp [M, augDynamicsComplex, hkl, hTkl]
  rw [hBT.det_fintype]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  let ek : Fin 3 ≃ { p : Fin 3 × Fin d // p.2 = k } :=
    ⟨fun i ↦ ⟨(i, k), rfl⟩, fun p ↦ p.1.1, fun _ ↦ rfl, fun ⟨⟨_, _⟩, h⟩ ↦ by subst h; rfl⟩
  rw [← Matrix.det_reindex_self ek.symm, augEigenDetPoly]
  refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
  change M (i, k) (j, k) = (augEigenBlock α β (T k k) - x • 1) i j
  fin_cases i <;> fin_cases j <;> simp [M, augDynamicsComplex, augEigenBlock]

private lemma det_sub_smul_one_of_isUpperTriangular {d : ℕ} {T : Matrix (Fin d) (Fin d) ℂ}
    (hT : T.IsUpperTriangular) (lam : ℂ) :
    (T - lam • 1).det = ∏ k : Fin d, (T k k - lam) := by
  have hsub : (T - lam • 1).IsUpperTriangular := fun i j hij ↦ by
    have hne : i ≠ j := ne_of_gt hij
    rw [Matrix.sub_apply, hT hij, Matrix.smul_apply, Matrix.one_apply_ne hne, smul_zero, sub_zero]
  rw [Matrix.det_of_isUpperTriangular hsub]
  exact Finset.prod_congr rfl fun k _ ↦ by simp

/-- **Spectrum Factorization of the $3d \times 3d$ Augmented Dynamics**: `μ : ℂ` is an eigenvalue of
the complexified augmented Jacobian `augDynamicsMatrix H α β` if and only if there exists a complex
eigenvalue `lam` of `H` such that `μ` is an eigenvalue of `augEigenBlock α β lam`. -/
theorem hasEigenvalue_augDynamicsMatrix_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (α β μ : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' ((augDynamicsMatrix H α β).map Complex.ofReal)) μ ↔
      ∃ lam : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (H.map Complex.ofReal)) lam ∧
        Module.End.HasEigenvalue (Matrix.toLin' (augEigenBlock α β lam)) μ := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let A : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ :=
    (H.map Complex.ofReal).reindex e e
  obtain ⟨U, hU_mem, hT_tri⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular A
  have hU : star U * U = 1 := Unitary.star_mul_self_of_mem hU_mem
  obtain ⟨hU₃, hconj₃⟩ := conj_blockDiag_augDynamicsComplex hU A α β
  rw [map_ofReal_augDynamicsMatrix,
    ← hasEigenvalue_reindex_iff (Equiv.prodCongr (Equiv.refl (Fin 3)) e),
    reindex_augDynamicsComplex, ← hasEigenvalue_conj_of_mul_eq_one hU₃, hconj₃,
    hasEigenvalue_toLin'_iff_det_sub_eq_zero,
    det_augDynamicsComplex_sub_of_isUpperTriangular hT_tri, Finset.prod_eq_zero_iff]
  have hH_eig : ∀ lam : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (H.map Complex.ofReal)) lam ↔
      ∃ k, (star U * A * U) k k = lam := fun lam ↦ by
    rw [← hasEigenvalue_reindex_iff e (H.map Complex.ofReal) lam,
      ← hasEigenvalue_conj_of_mul_eq_one hU A lam, hasEigenvalue_toLin'_iff_det_sub_eq_zero,
      det_sub_smul_one_of_isUpperTriangular hT_tri lam, Finset.prod_eq_zero_iff]
    simp [sub_eq_zero]
  simp only [Finset.mem_univ, true_and, hH_eig, hasEigenvalue_augEigenBlock_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨(star U * A * U) k k, ⟨k, rfl⟩, hk⟩, fun ⟨_, ⟨k, rfl⟩, hk⟩ ↦ ⟨k, hk⟩⟩

/-- Spectral-radius criterion for `augDynamicsMatrix H α β`: for `r > 0`,
`Dynamics.realMatrixSpectralRadius (augDynamicsMatrix H α β) < r` holds if and only if for every
complex eigenvalue `lam` of `H`, all three eigenvalues `μ` of `augEigenBlock α β lam` satisfy
`‖μ‖ < r`. -/
theorem realMatrixSpectralRadius_augDynamicsMatrix_lt_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (α β : ℂ) {r : ℝ} (hr : 0 < r) :
    Dynamics.realMatrixSpectralRadius (augDynamicsMatrix H α β) < r ↔
      ∀ lam : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (H.map Complex.ofReal)) lam →
        ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (augEigenBlock α β lam)) μ → ‖μ‖ < r := by
  refine ⟨fun hρ lam hlam μ hμ ↦ (Dynamics.norm_eigenvalue_le_realMatrixSpectralRadius
    ((hasEigenvalue_augDynamicsMatrix_iff H α β μ).mpr ⟨lam, hlam, hμ⟩)).trans_lt hρ,
    fun hall ↦ Dynamics.realMatrixSpectralRadius_lt_of_forall_eigenvalue_lt hr fun μ hμ ↦ ?_⟩
  obtain ⟨lam, hlam, hμ_blk⟩ := (hasEigenvalue_augDynamicsMatrix_iff H α β μ).mp hμ
  exact hall lam hlam μ hμ_blk

/-- Characteristic-polynomial factorization of the $3d \times 3d$ complexified augmented Jacobian
into the product of the $3 \times 3$ eigenspace characteristic cubics along any Schur
upper-triangularization `T = star U * ((H.map Complex.ofReal).reindex e e) * U`. -/
theorem charpoly_augDynamicsMatrix_eq_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (α β : ℂ) (e : ι ≃ Fin (Fintype.card ι))
    {U : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ}
    (hU_mem : U ∈ Matrix.unitaryGroup (Fin (Fintype.card ι)) ℂ)
    (hT_tri : (star U * (H.map Complex.ofReal).reindex e e * U).IsUpperTriangular) :
    ((augDynamicsMatrix H α β).map Complex.ofReal).charpoly =
      ∏ k : Fin (Fintype.card ι),
        (augEigenBlock α β ((star U * (H.map Complex.ofReal).reindex e e * U) k k)).charpoly := by
  let d := Fintype.card ι
  let A := (H.map Complex.ofReal).reindex e e
  have hU : star U * U = 1 := Unitary.star_mul_self_of_mem hU_mem
  obtain ⟨hU₃, hconj₃⟩ := conj_blockDiag_augDynamicsComplex hU A α β
  refine Polynomial.funext fun x ↦ ?_
  rw [Matrix.eval_charpoly, Polynomial.eval_prod]
  have hneg : Matrix.scalar (Fin 3 × ι) x - (augDynamicsMatrix H α β).map Complex.ofReal =
      -((augDynamicsMatrix H α β).map Complex.ofReal - x • 1) :=
    Matrix.ext fun p q ↦ by by_cases h : p = q <;> simp [h]
  rw [hneg, Matrix.det_neg, Fintype.card_prod, Fintype.card_fin, pow_mul,
    show (-1 : ℂ) ^ 3 = -1 by norm_num]
  let e₃ := Equiv.prodCongr (Equiv.refl (Fin 3)) e
  have hre : ((augDynamicsMatrix H α β).map Complex.ofReal - x • 1).det =
      (augDynamicsComplex A α β - x • 1).det := by
    rw [map_ofReal_augDynamicsMatrix, ← Matrix.det_reindex_self e₃ (augDynamicsComplex _ α β - _)]
    refine congrArg Matrix.det ?_
    have hsub : (augDynamicsComplex (H.map Complex.ofReal) α β - x • 1).reindex e₃ e₃ =
        (augDynamicsComplex (H.map Complex.ofReal) α β).reindex e₃ e₃ - x • 1 := by
      ext p q; by_cases h : p = q <;> simp [h]
    rw [hsub, reindex_augDynamicsComplex]
  let U₃ : Matrix (Fin 3 × Fin d) (Fin 3 × Fin d) ℂ :=
    Matrix.of fun p q ↦ if p.1 = q.1 then U p.2 q.2 else 0
  have hdetU₃ : (star U₃).det * U₃.det = 1 := by rw [← Matrix.det_mul, hU₃, Matrix.det_one]
  have hconj_det : (augDynamicsComplex A α β - x • 1).det =
      (augDynamicsComplex (star U * A * U) α β - x • 1).det := by
    calc (augDynamicsComplex A α β - x • 1).det
        = (star U₃).det * (augDynamicsComplex A α β - x • 1).det * U₃.det := by
          linear_combination -(augDynamicsComplex A α β - x • 1).det * hdetU₃
      _ = (star U₃ * (augDynamicsComplex A α β - x • 1) * U₃).det := by
          rw [Matrix.det_mul, Matrix.det_mul]
      _ = (augDynamicsComplex (star U * A * U) α β - x • 1).det := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
            hU₃, hconj₃]
  rw [hre, hconj_det, det_augDynamicsComplex_sub_of_isUpperTriangular hT_tri]
  have hrhs : (∏ i : Fin d, (augEigenBlock α β ((star U * A * U) i i)).charpoly.eval x) =
      (-1 : ℂ) ^ d * ∏ i : Fin d, augEigenDetPoly α β ((star U * A * U) i i) x := by
    rw [show (∏ i : Fin d, (augEigenBlock α β ((star U * A * U) i i)).charpoly.eval x) =
        ∏ i : Fin d, ((-1 : ℂ) * augEigenDetPoly α β ((star U * A * U) i i) x) from
      Finset.prod_congr rfl fun i _ ↦ by rw [eval_charpoly_augEigenBlock, neg_one_mul],
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hrhs]

end SpectrumFactorization

/-! ### 3. Bilinear Zero-Sum Games, Purely Imaginary Spectrum, and Real-Momentum Impossibility -/

section BilinearGames

/-- Joint-gradient Jacobian `[[0, M], [-Mᵀ, 0]]` of the two-player bilinear zero-sum game
`min_{θ_A} max_{θ_B} θ_Aᵀ M θ_B`. -/
def bilinearGameHessian {ιA ιB : Type*} (M : Matrix ιA ιB ℝ) :
    Matrix (ιA ⊕ ιB) (ιA ⊕ ιB) ℝ :=
  Matrix.fromBlocks 0 M (-Mᵀ) 0

theorem bilinearGameHessian_def {ιA ιB : Type*} (M : Matrix ιA ιB ℝ) :
    bilinearGameHessian M = Matrix.fromBlocks 0 M (-Mᵀ) 0 := rfl

@[simp, grind =] theorem bilinearGameHessian_inl_inl {ιA ιB : Type*} (M : Matrix ιA ιB ℝ)
    (i₁ i₂ : ιA) : bilinearGameHessian M (Sum.inl i₁) (Sum.inl i₂) = 0 := rfl

@[simp, grind =] theorem bilinearGameHessian_inl_inr {ιA ιB : Type*} (M : Matrix ιA ιB ℝ)
    (i : ιA) (j : ιB) : bilinearGameHessian M (Sum.inl i) (Sum.inr j) = M i j := rfl

@[simp, grind =] theorem bilinearGameHessian_inr_inl {ιA ιB : Type*} (M : Matrix ιA ιB ℝ)
    (j : ιB) (i : ιA) : bilinearGameHessian M (Sum.inr j) (Sum.inl i) = -M i j := rfl

@[simp, grind =] theorem bilinearGameHessian_inr_inr {ιA ιB : Type*} (M : Matrix ιA ιB ℝ)
    (j₁ j₂ : ιB) : bilinearGameHessian M (Sum.inr j₁) (Sum.inr j₂) = 0 := rfl

@[simp] theorem transpose_bilinearGameHessian {ιA ιB : Type*} (M : Matrix ιA ιB ℝ) :
    (bilinearGameHessian M)ᵀ = -bilinearGameHessian M := by
  simp [bilinearGameHessian, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]

/-- Packing two player parameter vectors `(θA, θB)` into `EuclideanSpace ℝ (ιA ⊕ ιB)`. -/
def bilinearJointParam {ιA ιB : Type*} (θA : EuclideanSpace ℝ ιA) (θB : EuclideanSpace ℝ ιB) :
    EuclideanSpace ℝ (ιA ⊕ ιB) :=
  WithLp.toLp 2 (Sum.elim θA.ofLp θB.ofLp)

@[simp, grind =] theorem bilinearJointParam_inl {ιA ιB : Type*} (θA : EuclideanSpace ℝ ιA)
    (θB : EuclideanSpace ℝ ιB) (i : ιA) :
    (bilinearJointParam θA θB).ofLp (Sum.inl i) = θA.ofLp i := rfl

@[simp, grind =] theorem bilinearJointParam_inr {ιA ιB : Type*} (θA : EuclideanSpace ℝ ιA)
    (θB : EuclideanSpace ℝ ιB) (j : ιB) :
    (bilinearJointParam θA θB).ofLp (Sum.inr j) = θB.ofLp j := rfl

private lemma real_dotProduct_self_eq_zero_of_le_zero {n : Type*} [Fintype n] {v : n → ℝ}
    (hle : v ⬝ᵥ v ≤ 0) : v = 0 := by
  ext i
  have h0 : ∑ j, v j * v j = 0 :=
    le_antisymm hle (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (v j))
  exact mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (v j)).mp h0 i (Finset.mem_univ i))

private lemma dotProduct_mulVec_eq_mulVec_transpose_dotProduct {ιA ιB : Type*} [Fintype ιA]
    [Fintype ιB] (M : Matrix ιA ιB ℝ) (x : ιA → ℝ) (y : ιB → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = (Mᵀ *ᵥ x) ⬝ᵥ y := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Stationary points `(bilinearGameHessian M).toEuclideanLin (bilinearJointParam θA θB) = 0` are
precisely global saddle points (`IsSaddlePointOn Set.univ Set.univ`) of `θAᵀ M θB`. -/
theorem bilinearGameHessian_ker_iff_isSaddlePointOn {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] (M : Matrix ιA ιB ℝ)
    (θA : EuclideanSpace ℝ ιA) (θB : EuclideanSpace ℝ ιB) :
    (bilinearGameHessian M).toEuclideanLin (bilinearJointParam θA θB) = 0 ↔
      IsSaddlePointOn Set.univ Set.univ
        (fun (a : EuclideanSpace ℝ ιA) (b : EuclideanSpace ℝ ιB) ↦ a.ofLp ⬝ᵥ (M *ᵥ b.ofLp))
        θA θB := by
  have hker : (bilinearGameHessian M).toEuclideanLin (bilinearJointParam θA θB) = 0 ↔
      M *ᵥ θB.ofLp = 0 ∧ Mᵀ *ᵥ θA.ofLp = 0 := by
    rw [← WithLp.ofLp_eq_zero]
    change (bilinearGameHessian M *ᵥ Sum.elim θA.ofLp θB.ofLp) = 0 ↔ _
    rw [bilinearGameHessian, Matrix.fromBlocks_mulVec]
    simp only [Matrix.zero_mulVec, zero_add, add_zero, Matrix.neg_mulVec]
    refine ⟨fun h ↦ ⟨funext fun i ↦ congrFun h (Sum.inl i),
      neg_eq_zero.mp (funext fun j ↦ congrFun h (Sum.inr j))⟩,
      fun ⟨h1, h2⟩ ↦ funext fun x ↦ ?_⟩
    cases x <;> simp [h1, h2]
  rw [hker]
  refine ⟨fun ⟨hB, hA⟩ a _ b _ ↦ ?_, fun hs ↦ ⟨?_, ?_⟩⟩
  · dsimp only
    rw [dotProduct_mulVec_eq_mulVec_transpose_dotProduct, hA, zero_dotProduct, hB, dotProduct_zero]
  · have h := hs (θA - WithLp.toLp 2 (M *ᵥ θB.ofLp)) trivial θB trivial
    dsimp only at h
    have hsub : (θA - WithLp.toLp 2 (M *ᵥ θB.ofLp)).ofLp ⬝ᵥ (M *ᵥ θB.ofLp) =
        θA.ofLp ⬝ᵥ (M *ᵥ θB.ofLp) - (M *ᵥ θB.ofLp) ⬝ᵥ (M *ᵥ θB.ofLp) := by
      simp [sub_dotProduct]
    exact real_dotProduct_self_eq_zero_of_le_zero (by linarith)
  · have h := hs θA trivial (θB + WithLp.toLp 2 (Mᵀ *ᵥ θA.ofLp)) trivial
    dsimp only at h
    have hadd : θA.ofLp ⬝ᵥ (M *ᵥ (θB + WithLp.toLp 2 (Mᵀ *ᵥ θA.ofLp)).ofLp) =
        θA.ofLp ⬝ᵥ (M *ᵥ θB.ofLp) + (Mᵀ *ᵥ θA.ofLp) ⬝ᵥ (Mᵀ *ᵥ θA.ofLp) := by
      change θA.ofLp ⬝ᵥ (M *ᵥ (θB.ofLp + Mᵀ *ᵥ θA.ofLp)) = _
      rw [Matrix.mulVec_add, dotProduct_add,
        dotProduct_mulVec_eq_mulVec_transpose_dotProduct M θA.ofLp (Mᵀ *ᵥ θA.ofLp)]
    exact real_dotProduct_self_eq_zero_of_le_zero (by linarith)

lemma skewSymmetric_eigenvalue_re_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : Hᵀ = -H) {lam : ℂ}
    (hlam : Module.End.HasEigenvalue (Matrix.toLin' (H.map Complex.ofReal)) lam) :
    lam.re = 0 := by
  let HC := H.map Complex.ofReal
  have hH_entry : ∀ i j, H j i = -H i j := fun i j ↦ by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hH i) j
  obtain ⟨v, hv_eig, hv_ne⟩ := hlam.exists_hasEigenvector
  have hv : HC *ᵥ v = lam • v := Module.End.mem_eigenspace_iff.mp hv_eig
  have hquad_skew : star (star v ⬝ᵥ (HC *ᵥ v)) = -(star v ⬝ᵥ (HC *ᵥ v)) := by
    simp only [HC, dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Finset.mul_sum,
      map_sum, map_mul, Complex.star_def, Complex.conj_conj, Complex.conj_ofReal]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hH_entry j i, Complex.ofReal_neg]; ring
  have h1 : star v ⬝ᵥ (HC *ᵥ v) = lam * (star v ⬝ᵥ v) := by rw [hv, dotProduct_smul, smul_eq_mul]
  have hvv_self : star (star v ⬝ᵥ v) = star v ⬝ᵥ v := by simp [dotProduct, mul_comm]
  rw [h1, star_mul', hvv_self] at hquad_skew
  have hvv : star v ⬝ᵥ v ≠ 0 := fun h0 ↦ hv_ne (by
    ext i
    have hsum : ∑ j, ((v j).re ^ 2 + (v j).im ^ 2) = 0 := by
      have hr := congrArg Complex.re h0
      simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.mul_re,
        Complex.conj_re, Complex.conj_im, Complex.zero_re] at hr
      convert hr using 2 with j; ring
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      add_nonneg (sq_nonneg _) (sq_nonneg _)).mp hsum i (Finset.mem_univ i)
    exact Complex.ext (by simp only [Pi.zero_apply, Complex.zero_re]; nlinarith)
      (by simp only [Pi.zero_apply, Complex.zero_im]; nlinarith))
  have hre := congrArg Complex.re (mul_right_cancel₀ hvv (by linear_combination hquad_skew) :
    star lam = -lam)
  simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre; linarith

/-- Every complex eigenvalue `lam` of `bilinearGameHessian M` is purely imaginary (`lam.re = 0`). -/
theorem eigenvalue_bilinearGameHessian_re_eq_zero {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] (M : Matrix ιA ιB ℝ) {lam : ℂ}
    (hlam : Module.End.HasEigenvalue
      (Matrix.toLin' ((bilinearGameHessian M).map Complex.ofReal)) lam) :
    lam.re = 0 :=
  skewSymmetric_eigenvalue_re_eq_zero (transpose_bilinearGameHessian M) hlam

private lemma exists_nonzero_eigenvalue_of_skewSymmetric_ne_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] {H : Matrix ι ι ℝ} (hH : Hᵀ = -H) (hne : H ≠ 0) :
    ∃ u : ℝ, u ≠ 0 ∧ Module.End.HasEigenvalue
      (Matrix.toLin' (H.map Complex.ofReal)) (Complex.I * (u : ℂ)) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let A := (H.map Complex.ofReal).reindex e e
  have hH_entry : ∀ i j, H j i = -H i j := fun i j ↦ by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hH i) j
  have hA_skew : Aᴴ = -A := by
    ext i j
    dsimp only [A, Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.map_apply, Matrix.neg_apply]
    rw [hH_entry (e.symm i) (e.symm j)]; simp
  obtain ⟨U, hU_mem, hT_tri⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular A
  let T := star U * A * U
  have hT_skew : star T = -T := by
    simp only [T, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, hA_skew, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]
    rw [Matrix.conjTranspose_conjTranspose]
  have hT_norm : IsStarNormal T := ⟨show star T * T = T * star T by rw [hT_skew, neg_mul, mul_neg]⟩
  have hT_diag : T.IsDiag := hT_tri.isDiag_of_isStarNormal
  have hT_ne : T ≠ 0 := fun h0 ↦ hne (by
    ext i j
    have hUT : U * T * star U = A := by
      dsimp only [T]
      have hU_mul : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU_mem
      calc U * (star U * A * U) * star U
          = (U * star U) * A * (U * star U) := by simp only [Matrix.mul_assoc]
        _ = A := by rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
    have hA0 : A = 0 := by rw [← hUT, h0, Matrix.mul_zero, Matrix.zero_mul]
    simpa [A] using congrFun (congrFun hA0 (e i)) (e j))
  have hex_k : ∃ k, T k k ≠ 0 := by
    by_contra! hall
    exact hT_ne (Matrix.ext fun i j ↦ if h : i = j then h ▸ hall i else hT_diag h)
  obtain ⟨k, hk_ne⟩ := hex_k
  have hTk_eig : Module.End.HasEigenvalue (Matrix.toLin' (H.map Complex.ofReal)) (T k k) := by
    rw [← hasEigenvalue_reindex_iff e,
      ← hasEigenvalue_conj_of_mul_eq_one (Unitary.star_mul_self_of_mem hU_mem),
      hasEigenvalue_toLin'_iff_det_sub_eq_zero,
      det_sub_smul_one_of_isUpperTriangular hT_tri (T k k), Finset.prod_eq_zero_iff]
    exact ⟨k, Finset.mem_univ k, sub_self _⟩
  have hre0 := skewSymmetric_eigenvalue_re_eq_zero hH hTk_eig
  have hTk_eq : T k k = Complex.I * ((T k k).im : ℂ) := by
    conv_lhs => rw [← Complex.re_add_im (T k k), hre0]
    simp [mul_comm]
  exact ⟨(T k k).im, fun him0 ↦ hk_ne (by rw [hTk_eq, him0]; simp), hTk_eq ▸ hTk_eig⟩

/-- **Gidel et al. Real-Momentum Impossibility**: for ANY real step size `α : ℝ`, ANY real momentum
`β : ℝ`, and ANY nonzero bilinear game matrix `M ≠ 0`, `augDynamicsMatrix` has spectral radius at
least `1`. -/
theorem real_momentum_bilinear_not_contractive {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] {M : Matrix ιA ιB ℝ} (hM : M ≠ 0) (α β : ℝ) :
    1 ≤ Dynamics.realMatrixSpectralRadius
      (augDynamicsMatrix (bilinearGameHessian M) (α : ℂ) (β : ℂ)) := by
  have hH_ne : bilinearGameHessian M ≠ 0 := fun h0 ↦ hM (Matrix.ext fun i j ↦ by
    simpa [bilinearGameHessian] using congrFun (congrFun h0 (Sum.inl i)) (Sum.inr j))
  obtain ⟨u, hu_ne, hu_eig⟩ := exists_nonzero_eigenvalue_of_skewSymmetric_ne_zero
    (transpose_bilinearGameHessian M) hH_ne
  by_contra! hlt
  have hall := (realMatrixSpectralRadius_augDynamicsMatrix_lt_iff
    (bilinearGameHessian M) (α : ℂ) (β : ℂ) one_pos).mp hlt _ hu_eig
  have hpoly : ∀ x : ℂ, augEigenDetPoly (α : ℂ) (β : ℂ) (Complex.I * (u : ℂ)) x =
      -(x - (β : ℂ)) * (x ^ 2 - (((1 + β : ℝ) : ℂ) - Complex.I * ((α * u : ℝ) : ℂ)) * x +
        (β : ℂ)) := fun x ↦ by
    rw [augEigenDetPoly_imag_realLr]
    simp only [Complex.ofReal_re, Complex.ofReal_im]; push_cast; ring
  have hβ_lt : |β| < 1 := by
    simpa [Complex.norm_real] using hall (β : ℂ)
      ((hasEigenvalue_augEigenBlock_iff _ _ _ _).mpr (by rw [hpoly]; ring))
  by_cases hα : α = 0
  · subst hα
    have h1 : ‖(1 : ℂ)‖ < 1 := hall 1 ((hasEigenvalue_augEigenBlock_iff _ _ _ _).mpr (by
      rw [hpoly]; push_cast; ring))
    norm_num at h1
  · set t : ℝ := α * u
    have ht_ne : t ≠ 0 := mul_ne_zero hα hu_ne
    set c : ℂ := ((1 + β : ℝ) : ℂ) - Complex.I * (t : ℂ)
    let p : ℂ[X] := X ^ 2 - C (c ^ 2 - 4 * (β : ℂ))
    have hp_deg : p.degree ≠ 0 := by
      erw [Polynomial.degree_X_pow_sub_C (by norm_num) (c ^ 2 - 4 * (β : ℂ))]; decide
    obtain ⟨w, hw_root⟩ := (IsAlgClosed.splits p).exists_eval_eq_zero hp_deg
    have hw : w ^ 2 = c ^ 2 - 4 * (β : ℂ) := sub_eq_zero.mp (by simpa [p] using hw_root)
    let z₁ : ℂ := (c + w) / 2; let z₂ : ℂ := (c - w) / 2
    have hsum : z₁ + z₂ = c := by dsimp [z₁, z₂]; ring
    have hprod : z₁ * z₂ = (β : ℂ) := by dsimp [z₁, z₂]; linear_combination -hw / 4
    have hfac : ∀ x : ℂ, x ^ 2 - c * x + (β : ℂ) = (x - z₁) * (x - z₂) := fun x ↦ by
      rw [← hsum, ← hprod]; ring
    have hz₁ : ‖z₁‖ < 1 := hall z₁ ((hasEigenvalue_augEigenBlock_iff _ _ _ _).mpr (by
      rw [hpoly, hfac]; ring))
    have hz₂ : ‖z₂‖ < 1 := hall z₂ ((hasEigenvalue_augEigenBlock_iff _ _ _ _).mpr (by
      rw [hpoly, hfac]; ring))
    have hschur : (1 - Complex.normSq (z₁ * z₂)) ^ 2 -
        Complex.normSq ((z₁ + z₂) - star (z₁ + z₂) * (z₁ * z₂)) =
        (1 - Complex.normSq z₁) * (1 - Complex.normSq z₂) *
          Complex.normSq (1 - z₁ * star z₂) := by
      simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.sub_re,
        Complex.sub_im, Complex.add_re, Complex.add_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.one_re, Complex.one_im]; ring
    have hrhs_nn : 0 ≤ (1 - Complex.normSq z₁) * (1 - Complex.normSq z₂) *
        Complex.normSq (1 - z₁ * star z₂) := by
      have h1 : 0 < 1 - Complex.normSq z₁ := by
        rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z₁]
      have h2 : 0 < 1 - Complex.normSq z₂ := by
        rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z₂]
      exact mul_nonneg (mul_nonneg h1.le h2.le) (Complex.normSq_nonneg _)
    rw [hsum, hprod] at hschur
    have hlhs : (1 - Complex.normSq (β : ℂ)) ^ 2 -
        Complex.normSq (c - star c * (β : ℂ)) = -(t ^ 2 * (1 + β) ^ 2) := by
      simp only [c, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    rw [hlhs] at hschur
    have hpos : 0 < t ^ 2 * (1 + β) ^ 2 :=
      mul_pos (sq_pos_of_ne_zero ht_ne) (sq_pos_of_pos (by linarith [(abs_lt.mp hβ_lt).1]))
    linarith

lemma hasEigenvalue_augEigenBlock_scale_imag {α : ℝ} (hα : α ≠ 0) (β : ℂ) (u : ℝ) (μ : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' (augEigenBlock (α : ℂ) β (Complex.I * (u : ℂ)))) μ ↔
      Module.End.HasEigenvalue
        (Matrix.toLin' (augEigenBlock 1 β (Complex.I * ((α * u : ℝ) : ℂ)))) μ := by
  let P : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, 1, ((α : ℂ))⁻¹]
  let Q : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, 1, (α : ℂ)]
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hPQ : P * Q = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Q, hαC]
  have hconj : P * augEigenBlock (α : ℂ) β (Complex.I * (u : ℂ)) * Q =
      augEigenBlock 1 β (Complex.I * ((α * u : ℝ) : ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Q, augEigenBlock, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [hαC]
  rw [← hasEigenvalue_conj_of_mul_eq_one hPQ, hconj]

end BilinearGames

end Papers.arxiv_2407_01526
