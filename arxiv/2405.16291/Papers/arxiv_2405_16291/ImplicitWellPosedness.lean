module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samardhi Yadav, Vishal Vaibhav,
   "Transparent boundary condition and its high frequency approximation for the Schr\"odinger
   equation on a rectangular computational domain", arXiv:2405.16291 (v1),
   https://arxiv.org/abs/2405.16291v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16291.NovelPadeSchemes
public import Papers.arxiv_2405_16291.PadeSchemes

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coercivity and Unique Solvability of 1D/2D Implicit Step Operators

Formalizes the coercivity, invertibility, and unique solvability of the 1D auxiliary segment
operators and the 2D NP and CP implicit step operators for Samardhi Yadav and Vishal Vaibhav,
*"Transparent boundary condition and its high frequency approximation for the Schrödinger equation
on a rectangular computational domain"* (`arXiv:2405.16291v1`), under standard Lean axioms.

## Main declarations

* `npSegImplicitMat`, `npSegImplicitLeft_eq_mul`, `npSegImplicitRight_eq_mul`,
  `star_dotProduct_npSegImplicitMat_re_pos`, `npSegImplicitMat_isUnit`,
  `npSegImplicitLeft_unique`, `npSegImplicitRight_unique`: unconditional coercivity, invertibility,
  and unique solvability of the 1D segment implicit operators for $\rho > 0$, $\beta > 0$, and
  $\varpi^{(1/2)} \ge 0$.
* `trace_conjTranspose_map_ofReal_eq`, `real_trace_transpose_mul_posSemidef_nonneg`,
  `real_trace_transpose_mul_posDef_pos`, `matrix_conjTranspose_mul_posDef_trace_pos`,
  `matrix_conjTranspose_mul_posSemidef_trace_nonneg`: real/complex Frobenius bilinear trace
  positivity theorems for symmetric positive (semi)definite matrices.
* `npImplicitLHS_eq_zero_iff` and `npImplicitLHS_unique`: unconditional injectivity and unique
  solvability of the 2D NP-BDF1 / NP-TR implicit step operator.
* `cpImplicitLHS_eq_zero_iff_of_large_rho` and `cpImplicitLHS_unique_of_large_rho`: quantitative
  high-frequency ($\rho \ge \rho_0$) coercivity and unique solvability of the 2D CP-BDF1 /
  CP-BDF2 / CP-TR implicit step operator.

## Source correspondence

* `fse2d_sq_lb_v1.tex`, Section 4.2 (CP implicit linear systems,
  lines 1603–1830) and Section 5.2 (NP 1D auxiliary and 2D main linear systems, lines 2385–2707).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_16291

open Complex Matrix
open scoped BigOperators ComplexOrder

/-! ### 1D Segment Implicit Operator Coercivity & Unique Solvability -/

/-- 1D implicit segment operator matrix
$A_p = M_p + \alpha_p^{-2} S_p + \varpi^{(1/2)} \alpha_p^{-1} \Lambda_p$
appearing in `npSegImplicitLeft` and `npSegImplicitRight`. -/
noncomputable def npSegImplicitMat (N : ℕ) (α : ℂ) (ϖPos : ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  lobattoMassMatrixC N +
    (α⁻¹ ^ 2) • lobattoStiffnessMatrixC N +
    ((ϖPos : ℂ) * α⁻¹) • lobattoBoundaryProjC N

theorem npSegImplicitLeft_eq_mul {N1 N2 : ℕ} (α1 : ℂ) (ϖPos : ℝ)
    (A : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    npSegImplicitLeft α1 ϖPos A = npSegImplicitMat N1 α1 ϖPos * A := rfl

theorem npSegImplicitRight_eq_mul {N1 N2 : ℕ} (α2 : ℂ) (ϖPos : ℝ)
    (A : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    npSegImplicitRight α2 ϖPos A = A * npSegImplicitMat N2 α2 ϖPos := rfl

/-- Quadratic form coercivity for `npSegImplicitMat`: when $\rho > 0$, $\beta > 0$,
$\alpha = \sqrt{\rho / \beta} e^{-i\pi/4}$, and $\varpi^{(1/2)} \ge 0$, every nonzero vector
$z \in \mathbb{C}^{N+1}$ satisfies $\mathrm{Re}(z^* A z) > 0$. -/
theorem star_dotProduct_npSegImplicitMat_re_pos (N : ℕ) {ρ β ϖPos : ℝ}
    (hρ : 0 < ρ) (hβ : 0 < β) (hϖ : 0 ≤ ϖPos) {z : Fin (N + 1) → ℂ} (hz : z ≠ 0) :
    0 < (star z ⬝ᵥ (npSegImplicitMat N (stepAlpha ρ β) ϖPos *ᵥ z)).re := by
  rw [npSegImplicitMat, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
    Complex.add_re, Complex.add_re, smul_eq_mul, smul_eq_mul]
  have hM_pos : 0 < (star z ⬝ᵥ (lobattoMassMatrixC N *ᵥ z)).re :=
    star_dotProduct_lobattoMassMatrixC_mulVec_re_pos N hz
  have hS_re0 :
      (((stepAlpha ρ β)⁻¹ ^ 2) * (star z ⬝ᵥ (lobattoStiffnessMatrixC N *ᵥ z))).re = 0 := by
    rw [stepAlpha_inv_sq hρ hβ, star_dotProduct_lobattoStiffnessMatrixC_mulVec, Complex.ofReal_div]
    set rS : ℝ := (fun i ↦ (z i).re) ⬝ᵥ (lobattoStiffnessMatrix N *ᵥ fun i ↦ (z i).re) +
      (fun i ↦ (z i).im) ⬝ᵥ (lobattoStiffnessMatrix N *ᵥ fun i ↦ (z i).im)
    rw [show Complex.I * ((β : ℂ) / (ρ : ℂ)) * (rS : ℂ) =
      (((β / ρ * rS : ℝ) : ℂ)) * Complex.I by push_cast; ring]
    simp
  have hL_real : ∃ r : ℝ, star z ⬝ᵥ (lobattoBoundaryProjC N *ᵥ z) = (r : ℂ) ∧ 0 ≤ r := by
    have hL_eq : star z ⬝ᵥ (lobattoBoundaryProjC N *ᵥ z) =
        ∑ i : Fin (N + 1), (if i.val < 2 then (Complex.normSq (z i) : ℂ) else 0) := by
      simp only [dotProduct, lobattoBoundaryProjC_mulVec_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs
      · simp [Complex.normSq_eq_conj_mul_self, mul_comm]
      · simp
    refine ⟨∑ i : Fin (N + 1), (if i.val < 2 then Complex.normSq (z i) else 0), ?_, ?_⟩
    · rw [hL_eq]; push_cast
      refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    · refine Finset.sum_nonneg fun i _ ↦ by split_ifs; exacts [Complex.normSq_nonneg _, le_rfl]
  rcases hL_real with ⟨rL, hrL_eq, hrL_nn⟩
  have hL_nonneg : 0 ≤ (((ϖPos : ℂ) * (stepAlpha ρ β)⁻¹) *
      (star z ⬝ᵥ (lobattoBoundaryProjC N *ᵥ z))).re := by
    rw [stepAlpha_inv hρ hβ, hrL_eq, phasePosPiFour_eq_sqrt_two_div_two]
    have hre : ((ϖPos : ℂ) * (((Real.sqrt (β / ρ) : ℝ) : ℂ) *
        (((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + Complex.I))) * (rL : ℂ)).re =
        ϖPos * Real.sqrt (β / ρ) * (Real.sqrt 2 / 2) * rL := by
      rw [show (ϖPos : ℂ) * (((Real.sqrt (β / ρ) : ℝ) : ℂ) *
            (((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + Complex.I))) * (rL : ℂ) =
          ((ϖPos * Real.sqrt (β / ρ) * (Real.sqrt 2 / 2) * rL : ℝ) : ℂ) +
          ((ϖPos * Real.sqrt (β / ρ) * (Real.sqrt 2 / 2) * rL : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      simp
    rw [hre]; positivity
  linarith

/-- Invertibility (`IsUnit`) of the 1D segment implicit matrix
`npSegImplicitMat N (stepAlpha ρ β) ϖPos` for every $N \in \mathbb{N}$, $\rho > 0$, $\beta > 0$,
and $\varpi^{(1/2)} \ge 0$. -/
theorem npSegImplicitMat_isUnit (N : ℕ) {ρ β ϖPos : ℝ}
    (hρ : 0 < ρ) (hβ : 0 < β) (hϖ : 0 ≤ ϖPos) :
    IsUnit (npSegImplicitMat N (stepAlpha ρ β) ϖPos) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨z, hz_ne, hz_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hpos := star_dotProduct_npSegImplicitMat_re_pos N hρ hβ hϖ hz_ne
  rw [hz_ker, dotProduct_zero, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- Unique solvability of the left 1D NP segment implicit equation
`npSegImplicitLeft (stepAlpha ρ β1) ϖPos A = B`. -/
theorem npSegImplicitLeft_unique {N1 N2 : ℕ} {ρ β1 ϖPos : ℝ}
    (hρ : 0 < ρ) (hβ1 : 0 < β1) (hϖ : 0 ≤ ϖPos)
    (B : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    ∃! A : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ,
      npSegImplicitLeft (stepAlpha ρ β1) ϖPos A = B := by
  obtain ⟨u, hu⟩ := npSegImplicitMat_isUnit N1 hρ hβ1 hϖ
  let uinv : Matrix (Fin (N1 + 1)) (Fin (N1 + 1)) ℂ := ↑u⁻¹
  refine ⟨uinv * B, ?_, ?_⟩
  · change npSegImplicitLeft (stepAlpha ρ β1) ϖPos (uinv * B) = B
    rw [npSegImplicitLeft_eq_mul, ← hu, ← Matrix.mul_assoc]; simp [uinv]
  · intro A hA
    change npSegImplicitLeft (stepAlpha ρ β1) ϖPos A = B at hA
    rw [npSegImplicitLeft_eq_mul, ← hu] at hA
    simpa [uinv, ← Matrix.mul_assoc] using congrArg (uinv * ·) hA

/-- Unique solvability of the right 1D NP segment implicit equation
`npSegImplicitRight (stepAlpha ρ β2) ϖPos A = B`. -/
theorem npSegImplicitRight_unique {N1 N2 : ℕ} {ρ β2 ϖPos : ℝ}
    (hρ : 0 < ρ) (hβ2 : 0 < β2) (hϖ : 0 ≤ ϖPos)
    (B : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    ∃! A : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ,
      npSegImplicitRight (stepAlpha ρ β2) ϖPos A = B := by
  obtain ⟨u, hu⟩ := npSegImplicitMat_isUnit N2 hρ hβ2 hϖ
  let uinv : Matrix (Fin (N2 + 1)) (Fin (N2 + 1)) ℂ := ↑u⁻¹
  refine ⟨B * uinv, ?_, ?_⟩
  · change npSegImplicitRight (stepAlpha ρ β2) ϖPos (B * uinv) = B
    rw [npSegImplicitRight_eq_mul, ← hu, Matrix.mul_assoc]; simp [uinv]
  · intro A hA
    change npSegImplicitRight (stepAlpha ρ β2) ϖPos A = B at hA
    rw [npSegImplicitRight_eq_mul, ← hu] at hA
    simpa [uinv, Matrix.mul_assoc] using congrArg (· * uinv) hA

/-! ### Frobenius Bilinear Trace Positivity and Spectral Bounds -/

/-- Real-and-imaginary Frobenius trace identity: for real symmetric matrices
$A \in \mathbb{R}^{m\times m}$, $B \in \mathbb{R}^{n\times n}$ and $U \in \mathbb{C}^{m\times n}$,
$\mathrm{tr}(U^* A U B) = \mathrm{tr}(\mathrm{Re}(U)^\top A \mathrm{Re}(U) B) +
\mathrm{tr}(\mathrm{Im}(U)^\top A \mathrm{Im}(U) B) \in \mathbb{R}$. -/
theorem trace_conjTranspose_map_ofReal_eq {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (U : Matrix (Fin m) (Fin n) ℂ) :
    Matrix.trace (Uᴴ * (A.map Complex.ofReal * U * B.map Complex.ofReal)) =
      ((Matrix.trace ((U.map Complex.re)ᵀ * (A * (U.map Complex.re) * B)) +
        Matrix.trace ((U.map Complex.im)ᵀ * (A * (U.map Complex.im) * B)) : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.transpose_apply, Matrix.map_apply, Complex.ofReal_re, Complex.re_sum,
      Finset.mul_sum, Finset.sum_mul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ by simp [Complex.mul_re]
  · simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.map_apply, Complex.ofReal_im, Complex.im_sum, Finset.mul_sum, Finset.sum_mul]
    have him2 : (∑ k : Fin n, ∑ i : Fin m, ∑ l : Fin n, ∑ j : Fin m,
        (star (U i k) * (↑(A i j) * U j l * ↑(B l k))).im) =
        (∑ k : Fin n, ∑ i : Fin m, ∑ l : Fin n, ∑ j : Fin m,
          A i j * B l k * ((U i k).re * (U j l).im)) -
        (∑ k : Fin n, ∑ i : Fin m, ∑ l : Fin n, ∑ j : Fin m,
          A i j * B l k * ((U i k).im * (U j l).re)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by simp [Complex.mul_im, Complex.mul_re]; ring
    rw [him2, sub_eq_zero]
    calc (∑ k : Fin n, ∑ i : Fin m, ∑ l : Fin n, ∑ j : Fin m,
            A i j * B l k * ((U i k).re * (U j l).im))
        = ∑ i : Fin m, ∑ k : Fin n, ∑ l : Fin n, ∑ j : Fin m,
            A i j * B l k * ((U i k).re * (U j l).im) := Finset.sum_comm
      _ = ∑ i : Fin m, ∑ l : Fin n, ∑ k : Fin n, ∑ j : Fin m,
            A i j * B l k * ((U i k).re * (U j l).im) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i : Fin m, ∑ l : Fin n, ∑ j : Fin m, ∑ k : Fin n,
            A i j * B l k * ((U i k).re * (U j l).im) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ l : Fin n, ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin n,
            A i j * B l k * ((U i k).re * (U j l).im) := Finset.sum_comm
      _ = ∑ l : Fin n, ∑ j : Fin m, ∑ i : Fin m, ∑ k : Fin n,
            A i j * B l k * ((U i k).re * (U j l).im) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ l : Fin n, ∑ j : Fin m, ∑ k : Fin n, ∑ i : Fin m,
            A i j * B l k * ((U i k).re * (U j l).im) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ l : Fin n, ∑ j : Fin m, ∑ k : Fin n, ∑ i : Fin m,
            A j i * B k l * ((U j l).im * (U i k).re) :=
          Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by
              rw [hA.apply i j, hB.apply l k]; ring
      _ = _ := rfl

private lemma real_trace_spectral_eq {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsHermitian) (X : Matrix (Fin m) (Fin n) ℝ) :
    let Q : Matrix (Fin n) (Fin n) ℝ := (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    let Y : Matrix (Fin m) (Fin n) ℝ := X * Q
    Matrix.trace (Xᵀ * (A * X * B)) =
      ∑ k : Fin n, hB.eigenvalues k * ((fun i ↦ Y i k) ⬝ᵥ (A *ᵥ fun i ↦ Y i k)) := by
  intro Q Y
  have hBQ : B = Q * Matrix.diagonal hB.eigenvalues * Qᵀ := by
    simpa [Q, Matrix.star_eq_conjTranspose] using hB.spectral_theorem
  have hQQ_r : Q * Qᵀ = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose] using hB.eigenvectorUnitary.prop.2
  have hQQ_l : Qᵀ * Q = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose] using hB.eigenvectorUnitary.prop.1
  have hXQ_id : X = Y * Qᵀ := by
    calc X = X * (Q * Qᵀ) := by rw [hQQ_r, Matrix.mul_one]
      _ = Y * Qᵀ := by simp only [Y, Matrix.mul_assoc]
  have hmul' : Xᵀ * (A * X * B) = Q * ((Yᵀ * A * Y) * Matrix.diagonal hB.eigenvalues) * Qᵀ := by
    calc Xᵀ * (A * X * B)
        = (Y * Qᵀ)ᵀ * (A * (Y * Qᵀ) * (Q * Matrix.diagonal hB.eigenvalues * Qᵀ)) := by
            conv_lhs => rw [hXQ_id, hBQ]
      _ = Q * (Yᵀ * (A * (Y * (Qᵀ * Q))) * Matrix.diagonal hB.eigenvalues) * Qᵀ := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Q * ((Yᵀ * A * Y) * Matrix.diagonal hB.eigenvalues) * Qᵀ := by
            rw [hQQ_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  calc Matrix.trace (Xᵀ * (A * X * B))
      = Matrix.trace (Q * ((Yᵀ * A * Y) * Matrix.diagonal hB.eigenvalues) * Qᵀ) := by rw [hmul']
    _ = Matrix.trace (Qᵀ * (Q * ((Yᵀ * A * Y) * Matrix.diagonal hB.eigenvalues))) := by
        rw [Matrix.trace_mul_comm]
    _ = Matrix.trace ((Yᵀ * A * Y) * Matrix.diagonal hB.eigenvalues) := by
        rw [← Matrix.mul_assoc Qᵀ Q, hQQ_l, Matrix.one_mul]
    _ = ∑ k : Fin n, (Yᵀ * A * Y) k k * hB.eigenvalues k := by
        simp [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
    _ = ∑ k : Fin n, hB.eigenvalues k * ((fun i ↦ Y i k) ⬝ᵥ (A *ᵥ fun i ↦ Y i k)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_comm]; congr 1
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Real Frobenius inner product nonnegativity: if $A \in \mathbb{R}^{m\times m}$ and
$B \in \mathbb{R}^{n\times n}$ are symmetric positive semidefinite, then
$\mathrm{tr}(X^\top A X B) \ge 0$ for all $X \in \mathbb{R}^{m\times n}$. -/
theorem real_trace_transpose_mul_posSemidef_nonneg {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (X : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ Matrix.trace (Xᵀ * (A * X * B)) := by
  rw [real_trace_spectral_eq hB.isHermitian X]
  refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (hB.eigenvalues_nonneg k) ?_
  simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg _

/-- Strict positivity $\mathrm{tr}(X^\top A X B) > 0$ when $A$ and $B$ are real symmetric
positive definite and $X \ne 0$. -/
theorem real_trace_transpose_mul_posDef_pos {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {X : Matrix (Fin m) (Fin n) ℝ} (hX : X ≠ 0) :
    0 < Matrix.trace (Xᵀ * (A * X * B)) := by
  let Q : Matrix (Fin n) (Fin n) ℝ := (hB.isHermitian.eigenvectorUnitary : Matrix (Fin n) _ ℝ)
  have hQQ_r : Q * Qᵀ = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose] using hB.isHermitian.eigenvectorUnitary.prop.2
  have hY_ne : X * Q ≠ 0 := fun hY0 ↦ hX <| by
    calc X = X * (Q * Qᵀ) := by rw [hQQ_r, Matrix.mul_one]
      _ = (X * Q) * Qᵀ := (Matrix.mul_assoc X Q Qᵀ).symm
      _ = 0 := by rw [hY0, Matrix.zero_mul]
  have hcol : ∃ k₀ : Fin n, (fun i ↦ (X * Q) i k₀) ≠ 0 := by
    by_contra h; push Not at h
    exact hY_ne (Matrix.ext fun i k ↦ congrFun (h k) i)
  rcases hcol with ⟨k₀, hk₀⟩
  rw [real_trace_spectral_eq hB.isHermitian X]
  refine Finset.sum_pos' (fun k _ ↦ mul_nonneg (hB.eigenvalues_pos k).le ?_)
    ⟨k₀, Finset.mem_univ k₀, mul_pos (hB.eigenvalues_pos k₀) ?_⟩
  · simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg _
  · simpa only [star_trivial] using hA.dotProduct_mulVec_pos hk₀

/-- Strict positivity of $\mathrm{tr}(U^* A U B)$ for nonzero $U \in \mathbb{C}^{m\times n}$ and
real symmetric positive-definite matrices $A, B$. -/
theorem matrix_conjTranspose_mul_posDef_trace_pos {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {U : Matrix (Fin m) (Fin n) ℂ} (hU : U ≠ 0) :
    0 < (Matrix.trace (Uᴴ * (A.map Complex.ofReal * U * B.map Complex.ofReal))).re := by
  rw [trace_conjTranspose_map_ofReal_eq hA.isHermitian.isSymm hB.isHermitian.isSymm U,
    Complex.ofReal_re]
  by_cases hre : U.map Complex.re = 0
  · have him : U.map Complex.im ≠ 0 := fun him0 ↦ hU <| Matrix.ext fun i j ↦
      Complex.ext (congrArg (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M i j) hre)
        (congrArg (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M i j) him0)
    have h1 := real_trace_transpose_mul_posSemidef_nonneg hA.posSemidef hB.posSemidef
      (U.map Complex.re)
    have h2 := real_trace_transpose_mul_posDef_pos hA hB him
    linarith
  · have h1 := real_trace_transpose_mul_posDef_pos hA hB hre
    have h2 := real_trace_transpose_mul_posSemidef_nonneg hA.posSemidef hB.posSemidef
      (U.map Complex.im)
    linarith

/-- Nonnegativity of $\mathrm{tr}(U^* A U B)$ for all $U \in \mathbb{C}^{m\times n}$ when
$A, B$ are real symmetric positive semidefinite. -/
theorem matrix_conjTranspose_mul_posSemidef_trace_nonneg {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (U : Matrix (Fin m) (Fin n) ℂ) :
    0 ≤ (Matrix.trace (Uᴴ * (A.map Complex.ofReal * U * B.map Complex.ofReal))).re := by
  rw [trace_conjTranspose_map_ofReal_eq hA.isHermitian.isSymm hB.isHermitian.isSymm U,
    Complex.ofReal_re]
  exact add_nonneg (real_trace_transpose_mul_posSemidef_nonneg hA hB (U.map Complex.re))
    (real_trace_transpose_mul_posSemidef_nonneg hA hB (U.map Complex.im))

private lemma trace_pure_imag_smul_re_zero {m n : ℕ} {c : ℝ}
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (U : Matrix (Fin m) (Fin n) ℂ) :
    (Matrix.trace (Uᴴ * ((Complex.I * (c : ℂ)) •
      (A.map Complex.ofReal * U * B.map Complex.ofReal)))).re = 0 := by
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    trace_conjTranspose_map_ofReal_eq hA hB U]
  set t : ℝ := Matrix.trace ((U.map Complex.re)ᵀ * (A * U.map Complex.re * B)) +
    Matrix.trace ((U.map Complex.im)ᵀ * (A * U.map Complex.im * B))
  rw [show Complex.I * (c : ℂ) * (t : ℂ) = ((c * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
  simp

private lemma trace_phasePos_smul_re_nonneg {m n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (U : Matrix (Fin m) (Fin n) ℂ) :
    0 ≤ (Matrix.trace (Uᴴ * (((c : ℂ) * phasePosPiFour) •
      (A.map Complex.ofReal * U * B.map Complex.ofReal)))).re := by
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    trace_conjTranspose_map_ofReal_eq hA.isHermitian.isSymm hB.isHermitian.isSymm U,
    phasePosPiFour_eq_sqrt_two_div_two]
  set t : ℝ := Matrix.trace ((U.map Complex.re)ᵀ * (A * U.map Complex.re * B)) +
    Matrix.trace ((U.map Complex.im)ᵀ * (A * U.map Complex.im * B))
  have ht : 0 ≤ t :=
    add_nonneg (real_trace_transpose_mul_posSemidef_nonneg hA hB _)
      (real_trace_transpose_mul_posSemidef_nonneg hA hB _)
  rw [show (c : ℂ) * (((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + Complex.I)) * (t : ℂ) =
    ((c * (Real.sqrt 2 / 2) * t : ℝ) : ℂ) +
      ((c * (Real.sqrt 2 / 2) * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, mul_zero, zero_mul]
  positivity

/-! ### Unconditional Coercivity & Unique Solvability of `npImplicitLHS` -/

/-- Coercivity and injectivity of the 2D NP-BDF1 / NP-TR implicit step operator `npImplicitLHS`:
for any nondegenerate domain $d$, $\rho > 0$, and $\varpi^{(1/2)} \ge 0$, if
$\mathrm{npImplicitLHS}(\alpha_1, \alpha_2, \varpi^{(1/2)}) U = 0$, then $U = 0$. -/
theorem npImplicitLHS_eq_zero_iff {N1 N2 : ℕ} {d : RectDomain} (hd : d.IsNonDegenerate)
    {ρ ϖPos : ℝ} (hρ : 0 < ρ) (hϖ : 0 ≤ ϖPos)
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    npImplicitLHS (stepAlpha ρ (rectBeta1 d)) (stepAlpha ρ (rectBeta2 d)) ϖPos U = 0 ↔
      U = 0 := by
  constructor
  · intro hU
    by_contra hne
    have htr_zero : (Matrix.trace (Uᴴ *
        npImplicitLHS (stepAlpha ρ (rectBeta1 d)) (stepAlpha ρ (rectBeta2 d))
          ϖPos U)).re = 0 := by
      rw [hU, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
    have hβ1 : 0 < rectBeta1 d := rectBeta1_pos hd
    have hβ2 : 0 < rectBeta2 d := rectBeta2_pos hd
    have hM1 := lobattoMassMatrix_posDef N1
    have hM2 := lobattoMassMatrix_posDef N2
    have hS1 := lobattoStiffnessMatrix_posSemidef N1
    have hS2 := lobattoStiffnessMatrix_posSemidef N2
    have hL1 := lobattoBoundaryProj_posSemidef N1
    have hL2 := lobattoBoundaryProj_posSemidef N2
    have h1 : 0 < (Matrix.trace (Uᴴ * (lobattoMassMatrixC N1 * U * lobattoMassMatrixC N2))).re :=
      matrix_conjTranspose_mul_posDef_trace_pos hM1 hM2 hne
    have h2 : (Matrix.trace (Uᴴ * (((stepAlpha ρ (rectBeta1 d))⁻¹ ^ 2) •
        (lobattoStiffnessMatrixC N1 * U * lobattoMassMatrixC N2)))).re = 0 := by
      rw [stepAlpha_inv_sq hρ hβ1]
      exact trace_pure_imag_smul_re_zero hS1.isHermitian.isSymm hM2.isHermitian.isSymm U
    have h3 : (Matrix.trace (Uᴴ * (((stepAlpha ρ (rectBeta2 d))⁻¹ ^ 2) •
        (lobattoMassMatrixC N1 * U * lobattoStiffnessMatrixC N2)))).re = 0 := by
      rw [stepAlpha_inv_sq hρ hβ2]
      exact trace_pure_imag_smul_re_zero hM1.isHermitian.isSymm hS2.isHermitian.isSymm U
    have h4a : 0 ≤ (Matrix.trace (Uᴴ * (((ϖPos : ℂ) * (stepAlpha ρ (rectBeta1 d))⁻¹) •
        (lobattoBoundaryProjC N1 * U * lobattoMassMatrixC N2)))).re := by
      rw [stepAlpha_inv hρ hβ1, ← mul_assoc, ← Complex.ofReal_mul]
      exact trace_phasePos_smul_re_nonneg (by positivity) hL1 hM2.posSemidef U
    have h4b : 0 ≤ (Matrix.trace (Uᴴ * (((ϖPos : ℂ) * (stepAlpha ρ (rectBeta2 d))⁻¹) •
        (lobattoMassMatrixC N1 * U * lobattoBoundaryProjC N2)))).re := by
      rw [stepAlpha_inv hρ hβ2, ← mul_assoc, ← Complex.ofReal_mul]
      exact trace_phasePos_smul_re_nonneg (by positivity) hM1.posSemidef hL2 U
    have hsplit : (Matrix.trace (Uᴴ *
        npImplicitLHS (stepAlpha ρ (rectBeta1 d)) (stepAlpha ρ (rectBeta2 d)) ϖPos U)).re =
        (Matrix.trace (Uᴴ * (lobattoMassMatrixC N1 * U * lobattoMassMatrixC N2))).re +
        (Matrix.trace (Uᴴ * (((stepAlpha ρ (rectBeta1 d))⁻¹ ^ 2) •
          (lobattoStiffnessMatrixC N1 * U * lobattoMassMatrixC N2)))).re +
        (Matrix.trace (Uᴴ * (((stepAlpha ρ (rectBeta2 d))⁻¹ ^ 2) •
          (lobattoMassMatrixC N1 * U * lobattoStiffnessMatrixC N2)))).re +
        (Matrix.trace (Uᴴ * (((ϖPos : ℂ) * (stepAlpha ρ (rectBeta1 d))⁻¹) •
          (lobattoBoundaryProjC N1 * U * lobattoMassMatrixC N2)))).re +
        (Matrix.trace (Uᴴ * (((ϖPos : ℂ) * (stepAlpha ρ (rectBeta2 d))⁻¹) •
          (lobattoMassMatrixC N1 * U * lobattoBoundaryProjC N2)))).re := by
      rw [npImplicitLHS_def]
      simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Complex.add_re, smul_add,
        smul_smul]
      ring
    linarith
  · intro hU; subst hU; exact npImplicitLHS_zero _ _ _

/-- Unique solvability of the 2D NP-BDF1 / NP-TR linear implicit step system `npImplicitLHS α1 α2
ϖPos U = R` via finite-dimensional linear map injectivity. -/
theorem npImplicitLHS_unique {N1 N2 : ℕ} {d : RectDomain} (hd : d.IsNonDegenerate)
    {ρ ϖPos : ℝ} (hρ : 0 < ρ) (hϖ : 0 ≤ ϖPos)
    (R : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    ∃! U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ,
      npImplicitLHS (stepAlpha ρ (rectBeta1 d)) (stepAlpha ρ (rectBeta2 d)) ϖPos U = R := by
  let L : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ →ₗ[ℂ]
      Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ :=
    { toFun := npImplicitLHS (stepAlpha ρ (rectBeta1 d)) (stepAlpha ρ (rectBeta2 d)) ϖPos
      map_add' := fun U V ↦ npImplicitLHS_add _ _ _ U V
      map_smul' := fun c U ↦ npImplicitLHS_smul _ _ _ c U }
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro U hU; exact (npImplicitLHS_eq_zero_iff hd hρ hϖ U).mp hU
  have hbij : Function.Bijective L := ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  exact hbij.existsUnique R

/-! ### Quantitative High-Frequency Coercivity & Unique Solvability of `cpImplicitLHS` -/

private lemma posDef_min_eigenvalue_lower_bound {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosDef) :
    ∃ μ : ℝ, 0 < μ ∧ (∀ k : Fin m, μ ≤ hM.isHermitian.eigenvalues k) ∧
      ∀ x : Fin m → ℝ, μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x) := by
  by_cases hm : Nonempty (Fin m)
  · let S := Finset.univ.image hM.isHermitian.eigenvalues
    have hSne : S.Nonempty := Finset.univ_nonempty.image _
    refine ⟨S.min' hSne, ?_,
      fun k ↦ Finset.min'_le S _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)), fun x ↦ ?_⟩
    · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.min'_mem S hSne)
      rw [← hk]; exact hM.eigenvalues_pos k
    · let Q : Matrix (Fin m) (Fin m) ℝ := (hM.isHermitian.eigenvectorUnitary : Matrix (Fin m) _ ℝ)
      have hMQ : M = Q * Matrix.diagonal hM.isHermitian.eigenvalues * Qᵀ := by
        simpa [Q, Matrix.star_eq_conjTranspose] using hM.isHermitian.spectral_theorem
      have hQQ_r : Q * Qᵀ = 1 := by
        simpa [Q, Matrix.star_eq_conjTranspose] using hM.isHermitian.eigenvectorUnitary.prop.2
      let y : Fin m → ℝ := Qᵀ *ᵥ x
      have hvecMul_Q : ∀ v : Fin m → ℝ, v ᵥ* Q = Qᵀ *ᵥ v := fun v ↦ by
        ext k; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
      have hy_norm : y ⬝ᵥ y = x ⬝ᵥ x := by
        have hstep1 : y ⬝ᵥ y = (x ᵥ* Q) ⬝ᵥ (Qᵀ *ᵥ x) := by
          change (Qᵀ *ᵥ x) ⬝ᵥ (Qᵀ *ᵥ x) = (x ᵥ* Q) ⬝ᵥ (Qᵀ *ᵥ x)
          rw [← hvecMul_Q x]
        have hstep2 : (x ᵥ* Q) ⬝ᵥ (Qᵀ *ᵥ x) = x ⬝ᵥ (Q *ᵥ (Qᵀ *ᵥ x)) :=
          (Matrix.dotProduct_mulVec x Q (Qᵀ *ᵥ x)).symm
        rw [hstep1, hstep2, Matrix.mulVec_mulVec, hQQ_r, Matrix.one_mulVec]
      have hxMx : x ⬝ᵥ (M *ᵥ x) = ∑ k : Fin m, hM.isHermitian.eigenvalues k * (y k * y k) := by
        have h1 : x ⬝ᵥ (M *ᵥ x) =
            x ⬝ᵥ (Q *ᵥ (Matrix.diagonal hM.isHermitian.eigenvalues *ᵥ y)) := by
          conv_lhs => rw [hMQ]
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        have h2 : x ⬝ᵥ (Q *ᵥ (Matrix.diagonal hM.isHermitian.eigenvalues *ᵥ y)) =
            y ⬝ᵥ (Matrix.diagonal hM.isHermitian.eigenvalues *ᵥ y) := by
          rw [Matrix.dotProduct_mulVec, hvecMul_Q]
        rw [h1, h2]
        simp only [dotProduct, Matrix.mulVec_diagonal]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hxMx, ← hy_norm, dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (mul_self_nonneg (y k))
      exact Finset.min'_le S _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  · have hEmpty : IsEmpty (Fin m) := not_nonempty_iff.mp hm
    refine ⟨1, one_pos, fun k ↦ hEmpty.elim k, fun x ↦ ?_⟩
    simp [dotProduct]

private lemma real_trace_posSemidef_le_posDef {m n : ℕ}
    {A M : Matrix (Fin m) (Fin m) ℝ} {B N : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hM : M.PosDef) (hN : N.PosDef) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : Matrix (Fin m) (Fin n) ℝ,
      Matrix.trace (Xᵀ * (A * X * B)) ≤ C * Matrix.trace (Xᵀ * (M * X * N)) := by
  obtain ⟨μ1, hμ1, _, hM_lb⟩ := posDef_min_eigenvalue_lower_bound hM
  obtain ⟨μ2, hμ2, hN_eig_lb, _⟩ := posDef_min_eigenvalue_lower_bound hN
  have hA_max : ∃ cA : ℝ, 0 ≤ cA ∧ ∀ x : Fin m → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ cA * (x ⬝ᵥ x) := by
    let cA := ∑ i : Fin m, ∑ j : Fin m, |A i j|
    refine ⟨cA, Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun x ↦ ?_⟩
    have hbd : ∀ i j : Fin m, x i * (A i j * x j) ≤ |A i j| * ((x i ^ 2 + x j ^ 2) / 2) := by
      intro i j
      have h1 : x i * (A i j * x j) ≤ |A i j| * |x i * x j| := by
        calc x i * (A i j * x j) = A i j * (x i * x j) := by ring
          _ ≤ |A i j * (x i * x j)| := le_abs_self _
          _ = |A i j| * |x i * x j| := abs_mul _ _
      have h2 : |x i * x j| ≤ (x i ^ 2 + x j ^ 2) / 2 := by
        rw [abs_mul]; nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    have htr_le : x ⬝ᵥ (A *ᵥ x) ≤
        ∑ i : Fin m, ∑ j : Fin m, |A i j| * ((x i ^ 2 + x j ^ 2) / 2) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hbd i j
    have hsq_le : ∀ i : Fin m, x i ^ 2 ≤ x ⬝ᵥ x := fun i ↦ by
      rw [dotProduct]
      exact Finset.single_le_sum (f := fun k ↦ x k * x k) (fun k _ ↦ mul_self_nonneg (x k))
        (Finset.mem_univ i) |> fun h ↦ by simpa only [sq] using h
    refine htr_le.trans ?_
    calc ∑ i : Fin m, ∑ j : Fin m, |A i j| * ((x i ^ 2 + x j ^ 2) / 2)
        ≤ ∑ i : Fin m, ∑ j : Fin m, |A i j| * (x ⬝ᵥ x) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (by linarith [hsq_le i, hsq_le j]) (abs_nonneg _)
      _ = cA * (x ⬝ᵥ x) := by simp only [cA, Finset.sum_mul]
  let cB := ∑ k : Fin n, hB.isHermitian.eigenvalues k
  have hcB : 0 ≤ cB := Finset.sum_nonneg fun k _ ↦ hB.eigenvalues_nonneg k
  have hB_ub : ∀ k : Fin n, hB.isHermitian.eigenvalues k ≤ cB := fun k ↦
    Finset.single_le_sum (fun j _ ↦ hB.eigenvalues_nonneg j) (Finset.mem_univ k)
  rcases hA_max with ⟨cA, hcA, hA_ub⟩
  refine ⟨(cA * cB) / (μ1 * μ2), by positivity, fun X ↦ ?_⟩
  have hFrob : ∀ (U : Matrix (Fin m) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ),
      Q * Qᵀ = 1 →
      ∑ k : Fin n, ((fun i ↦ (U * Q) i k) ⬝ᵥ fun i ↦ (U * Q) i k) =
        Matrix.trace (Uᵀ * U) := fun U Q hQQ ↦ by
    have h1 : ∑ k : Fin n, ((fun i ↦ (U * Q) i k) ⬝ᵥ fun i ↦ (U * Q) i k) =
        Matrix.trace ((U * Q)ᵀ * (U * Q)) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, dotProduct]
    rw [h1, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U,
      Matrix.trace_mul_comm Qᵀ, Matrix.mul_assoc, hQQ, Matrix.mul_one]
  have hLHS : Matrix.trace (Xᵀ * (A * X * B)) ≤ cA * cB * Matrix.trace (Xᵀ * X) := by
    let QB : Matrix (Fin n) (Fin n) ℝ := (hB.isHermitian.eigenvectorUnitary : Matrix (Fin n) _ ℝ)
    have hQB_r : QB * QBᵀ = 1 := by
      simpa [QB, Matrix.star_eq_conjTranspose] using hB.isHermitian.eigenvectorUnitary.prop.2
    rw [real_trace_spectral_eq hB.isHermitian X, ← hFrob X QB hQB_r, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have h1 := hA_ub (fun i ↦ (X * QB) i k)
    have h2 : 0 ≤ (fun i ↦ (X * QB) i k) ⬝ᵥ (A *ᵥ fun i ↦ (X * QB) i k) := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg _
    have h3 : hB.isHermitian.eigenvalues k *
          ((fun i ↦ (X * QB) i k) ⬝ᵥ (A *ᵥ fun i ↦ (X * QB) i k)) ≤
        cB * (cA * ((fun i ↦ (X * QB) i k) ⬝ᵥ fun i ↦ (X * QB) i k)) :=
      mul_le_mul (hB_ub k) h1 h2 hcB
    linarith
  have hRHS : μ1 * μ2 * Matrix.trace (Xᵀ * X) ≤ Matrix.trace (Xᵀ * (M * X * N)) := by
    let QN : Matrix (Fin n) (Fin n) ℝ := (hN.isHermitian.eigenvectorUnitary : Matrix (Fin n) _ ℝ)
    have hQN_r : QN * QNᵀ = 1 := by
      simpa [QN, Matrix.star_eq_conjTranspose] using hN.isHermitian.eigenvectorUnitary.prop.2
    rw [real_trace_spectral_eq hN.isHermitian X, ← hFrob X QN hQN_r, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have h1 := hM_lb (fun i ↦ (X * QN) i k)
    have h2 : 0 ≤ μ1 * ((fun i ↦ (X * QN) i k) ⬝ᵥ fun i ↦ (X * QN) i k) :=
      mul_nonneg hμ1.le (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    have h3 : μ2 * (μ1 * ((fun i ↦ (X * QN) i k) ⬝ᵥ fun i ↦ (X * QN) i k)) ≤
        hN.isHermitian.eigenvalues k *
          ((fun i ↦ (X * QN) i k) ⬝ᵥ (M *ᵥ fun i ↦ (X * QN) i k)) :=
      mul_le_mul (hN_eig_lb k) h1 h2 (hN.eigenvalues_pos k).le
    linarith
  have hμ12 : 0 < μ1 * μ2 := mul_pos hμ1 hμ2
  calc Matrix.trace (Xᵀ * (A * X * B))
      ≤ cA * cB * Matrix.trace (Xᵀ * X) := hLHS
    _ = (cA * cB) / (μ1 * μ2) * (μ1 * μ2 * Matrix.trace (Xᵀ * X)) := by field_simp [hμ12.ne']
    _ ≤ (cA * cB) / (μ1 * μ2) * Matrix.trace (Xᵀ * (M * X * N)) :=
        mul_le_mul_of_nonneg_left hRHS (by positivity)

private lemma cp_neg_term_re_lower_bound {m n K : ℕ} {ρ βa βb C : ℝ}
    (hρ : 0 < ρ) (hβa : 0 < βa) (hβb : 0 < βb) (_hC : 0 ≤ C)
    {A M : Matrix (Fin m) (Fin m) ℝ} {B N : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hM : M.PosDef) (hN : N.PosDef)
    (hC_le : ∀ X : Matrix (Fin m) (Fin n) ℝ,
      Matrix.trace (Xᵀ * (A * X * B)) ≤ C * Matrix.trace (Xᵀ * (M * X * N)))
    (U : Matrix (Fin m) (Fin n) ℂ) :
    -((1 / 2 : ℝ) * (Real.sqrt 2 / 2) * (padeB0 K * Real.sqrt βa * βb * C / ρ ^ 2) *
        (Matrix.trace (Uᴴ * (M.map Complex.ofReal * U * N.map Complex.ofReal))).re) ≤
      (Matrix.trace (Uᴴ * (((1 / 2 : ℂ) * (cpVarphiNeg K ρ : ℂ) *
        ((stepAlpha ρ βa)⁻¹ * (stepAlpha ρ βb)⁻¹ ^ 2)) •
        (A.map Complex.ofReal * U * B.map Complex.ofReal)))).re := by
  have hϖ_ub : cpVarphiNeg K ρ ≤ padeB0 K / Real.sqrt ρ := by
    rw [cpVarphiNeg_eq_cpVarphiPos hρ, cpVarphiPos_def, padeBarB0_def]
    have hsum_nn : 0 ≤ (1 / ρ) * ∑ k : Fin K, cpGammaPos K ρ k :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ (cpGammaPos_pos hρ k).le)
    linarith
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, stepAlpha_inv_mul_inv_sq hρ hβa hβb,
    phaseNegPiFour_eq_sqrt_two_div_two,
    trace_conjTranspose_map_ofReal_eq hA.isHermitian.isSymm hB.isHermitian.isSymm U]
  set t : ℝ := Matrix.trace ((U.map Complex.re)ᵀ * (A * U.map Complex.re * B)) +
    Matrix.trace ((U.map Complex.im)ᵀ * (A * U.map Complex.im * B))
  have ht_nn : 0 ≤ t := add_nonneg (real_trace_transpose_mul_posSemidef_nonneg hA hB _)
    (real_trace_transpose_mul_posSemidef_nonneg hA hB _)
  have ht_le : t ≤ C * (Matrix.trace (Uᴴ *
      (M.map Complex.ofReal * U * N.map Complex.ofReal))).re := by
    rw [trace_conjTranspose_map_ofReal_eq hM.isHermitian.isSymm hN.isHermitian.isSymm U,
      Complex.ofReal_re]
    linarith [hC_le (U.map Complex.re), hC_le (U.map Complex.im)]
  have hre : ((1 / 2 : ℂ) * (cpVarphiNeg K ρ : ℂ) *
      (-(((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 - Complex.I)) *
        ((Real.sqrt βa * βb / (ρ * Real.sqrt ρ) : ℝ) : ℂ)) * (t : ℂ)).re =
      -((1 / 2 : ℝ) * cpVarphiNeg K ρ * (Real.sqrt 2 / 2) *
        (Real.sqrt βa * βb / (ρ * Real.sqrt ρ)) * t) := by
    set r : ℝ := (1 / 2 : ℝ) * cpVarphiNeg K ρ * (Real.sqrt 2 / 2) *
      (Real.sqrt βa * βb / (ρ * Real.sqrt ρ)) * t
    have hval : (1 / 2 : ℂ) * (cpVarphiNeg K ρ : ℂ) *
        (-(((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 - Complex.I)) *
          ((Real.sqrt βa * βb / (ρ * Real.sqrt ρ) : ℝ) : ℂ)) * (t : ℂ) =
        ((-r : ℝ) : ℂ) + (r : ℂ) * Complex.I := by
      simp only [r, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_ofNat]
      ring
    rw [hval]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, zero_mul]
    ring
  rw [hre]
  have hsr : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt hρ.le
  have hstep : cpVarphiNeg K ρ * (Real.sqrt βa * βb / (ρ * Real.sqrt ρ)) ≤
      padeB0 K * Real.sqrt βa * βb / ρ ^ 2 := by
    calc cpVarphiNeg K ρ * (Real.sqrt βa * βb / (ρ * Real.sqrt ρ))
        ≤ (padeB0 K / Real.sqrt ρ) * (Real.sqrt βa * βb / (ρ * Real.sqrt ρ)) :=
          mul_le_mul_of_nonneg_right hϖ_ub (by positivity)
      _ = padeB0 K * Real.sqrt βa * βb / ρ ^ 2 := by
          have hne : Real.sqrt ρ ≠ 0 := (Real.sqrt_pos.mpr hρ).ne'
          field_simp [hne, hρ.ne']; rw [hsr]
  have ha : (1 / 2 : ℝ) * (Real.sqrt 2 / 2) *
        (cpVarphiNeg K ρ * (Real.sqrt βa * βb / (ρ * Real.sqrt ρ))) * t ≤
      (1 / 2 : ℝ) * (Real.sqrt 2 / 2) * (padeB0 K * Real.sqrt βa * βb / ρ ^ 2) * t :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep (by positivity)) ht_nn
  have hb : (1 / 2 : ℝ) * (Real.sqrt 2 / 2) * (padeB0 K * Real.sqrt βa * βb / ρ ^ 2) * t ≤
      (1 / 2 : ℝ) * (Real.sqrt 2 / 2) * (padeB0 K * Real.sqrt βa * βb / ρ ^ 2) *
        (C * (Matrix.trace (Uᴴ * (M.map Complex.ofReal * U * N.map Complex.ofReal))).re) :=
    mul_le_mul_of_nonneg_left ht_le (by have := (padeB0_pos K).le; positivity)
  have hc : (1 / 2 : ℝ) * (Real.sqrt 2 / 2) * (padeB0 K * Real.sqrt βa * βb / ρ ^ 2) *
        (C * (Matrix.trace (Uᴴ * (M.map Complex.ofReal * U * N.map Complex.ofReal))).re) =
      (1 / 2 : ℝ) * (Real.sqrt 2 / 2) * (padeB0 K * Real.sqrt βa * βb * C / ρ ^ 2) *
        (Matrix.trace (Uᴴ * (M.map Complex.ofReal * U * N.map Complex.ofReal))).re := by ring
  linarith

/-- Quantitative high-frequency coercivity and injectivity of the 2D CP-BDF1 / CP-BDF2 / CP-TR
implicit step operator `cpImplicitLHS`: for every polynomial degree pair $(N_1, N_2)$,
Padé order $K \in \mathbb{N}$, and nondegenerate domain $d$, there exists an explicit threshold
$\rho_0 > 0$ such that for all $\rho \ge \rho_0$ (equivalently sufficiently small time step
$\Delta t$), `cpImplicitLHS α1 α2 (cpVarphiPos K ρ) (cpVarphiNeg K ρ) U = 0 ↔ U = 0`. -/
theorem cpImplicitLHS_eq_zero_iff_of_large_rho (N1 N2 K : ℕ) {d : RectDomain}
    (hd : d.IsNonDegenerate) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ {ρ : ℝ}, ρ₀ ≤ ρ →
      ∀ U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ,
        cpImplicitLHS (stepAlpha ρ (rectBeta1 d)) (stepAlpha ρ (rectBeta2 d))
          (cpVarphiPos K ρ) (cpVarphiNeg K ρ) U = 0 ↔ U = 0 := by
  have hM1 := lobattoMassMatrix_posDef N1
  have hM2 := lobattoMassMatrix_posDef N2
  have hS1 := lobattoStiffnessMatrix_posSemidef N1
  have hS2 := lobattoStiffnessMatrix_posSemidef N2
  have hL1 := lobattoBoundaryProj_posSemidef N1
  have hL2 := lobattoBoundaryProj_posSemidef N2
  obtain ⟨C1, hC1_nn, hC1⟩ := real_trace_posSemidef_le_posDef hL1 hS2 hM1 hM2
  obtain ⟨C2, hC2_nn, hC2⟩ := real_trace_posSemidef_le_posDef hS1 hL2 hM1 hM2
  have hβ1 : 0 < rectBeta1 d := rectBeta1_pos hd
  have hβ2 : 0 < rectBeta2 d := rectBeta2_pos hd
  let Kcoeff : ℝ :=
    (padeB0 K) * (Real.sqrt (rectBeta1 d) * rectBeta2 d * C1 +
      rectBeta1 d * Real.sqrt (rectBeta2 d) * C2)
  have hK_nn : 0 ≤ Kcoeff := by have := (padeB0_pos K).le; positivity
  let ρ₀ : ℝ := max 1 (Kcoeff + 1)
  refine ⟨ρ₀, lt_of_lt_of_le one_pos (le_max_left _ _), fun {ρ} hρ_ge U ↦ ?_⟩
  have hρ : 0 < ρ := lt_of_lt_of_le (lt_of_lt_of_le one_pos (le_max_left _ _)) hρ_ge
  have hρ1 : 1 ≤ ρ := le_trans (le_max_left _ _) hρ_ge
  constructor
  · intro hU
    by_contra hne
    have htr_zero : (Matrix.trace (Uᴴ *
        cpImplicitLHS (stepAlpha ρ (rectBeta1 d)) (stepAlpha ρ (rectBeta2 d))
          (cpVarphiPos K ρ) (cpVarphiNeg K ρ) U)).re = 0 := by
      rw [hU, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
    have h1 : 0 < (Matrix.trace (Uᴴ * (lobattoMassMatrixC N1 * U * lobattoMassMatrixC N2))).re :=
      matrix_conjTranspose_mul_posDef_trace_pos hM1 hM2 hne
    have h2 : (Matrix.trace (Uᴴ * (((stepAlpha ρ (rectBeta1 d))⁻¹ ^ 2) •
        (lobattoStiffnessMatrixC N1 * U * lobattoMassMatrixC N2)))).re = 0 := by
      rw [stepAlpha_inv_sq hρ hβ1]
      exact trace_pure_imag_smul_re_zero hS1.isHermitian.isSymm hM2.isHermitian.isSymm U
    have h3 : (Matrix.trace (Uᴴ * (((stepAlpha ρ (rectBeta2 d))⁻¹ ^ 2) •
        (lobattoMassMatrixC N1 * U * lobattoStiffnessMatrixC N2)))).re = 0 := by
      rw [stepAlpha_inv_sq hρ hβ2]
      exact trace_pure_imag_smul_re_zero hM1.isHermitian.isSymm hS2.isHermitian.isSymm U
    have hϖ_pos : 0 ≤ cpVarphiPos K ρ := (cpVarphiPos_pos hρ).le
    have h4a : 0 ≤ (Matrix.trace (Uᴴ * (((cpVarphiPos K ρ : ℂ) * (stepAlpha ρ (rectBeta1 d))⁻¹) •
        (lobattoBoundaryProjC N1 * U * lobattoMassMatrixC N2)))).re := by
      rw [stepAlpha_inv hρ hβ1, ← mul_assoc, ← Complex.ofReal_mul]
      exact trace_phasePos_smul_re_nonneg (by positivity) hL1 hM2.posSemidef U
    have h4b : 0 ≤ (Matrix.trace (Uᴴ * (((cpVarphiPos K ρ : ℂ) * (stepAlpha ρ (rectBeta2 d))⁻¹) •
        (lobattoMassMatrixC N1 * U * lobattoBoundaryProjC N2)))).re := by
      rw [stepAlpha_inv hρ hβ2, ← mul_assoc, ← Complex.ofReal_mul]
      exact trace_phasePos_smul_re_nonneg (by positivity) hM1.posSemidef hL2 U
    have h6 : (Matrix.trace (Uᴴ * (((3 / 4 : ℂ) *
        ((stepAlpha ρ (rectBeta1 d))⁻¹ * (stepAlpha ρ (rectBeta2 d))⁻¹)) •
        (lobattoBoundaryProjC N1 * U * lobattoBoundaryProjC N2)))).re = 0 := by
      rw [stepAlpha_inv_mul_inv hρ hβ1 hβ2,
        show (3 / 4 : ℂ) * (Complex.I * ((Real.sqrt (rectBeta1 d * rectBeta2 d) / ρ : ℝ) : ℂ)) =
          Complex.I * (((3 / 4 : ℝ) * (Real.sqrt (rectBeta1 d * rectBeta2 d) / ρ) : ℝ) : ℂ) by
          push_cast; ring]
      exact trace_pure_imag_smul_re_zero hL1.isHermitian.isSymm hL2.isHermitian.isSymm U
    have h5a := cp_neg_term_re_lower_bound (K := K) hρ hβ1 hβ2 hC1_nn hL1 hS2 hM1 hM2 hC1 U
    have h5b := cp_neg_term_re_lower_bound (K := K) hρ hβ2 hβ1 hC2_nn hS1 hL2 hM1 hM2 hC2 U
    rw [mul_comm ((stepAlpha ρ (rectBeta2 d))⁻¹) ((stepAlpha ρ (rectBeta1 d))⁻¹ ^ 2)] at h5b
    have hsplit : (Matrix.trace (Uᴴ *
        cpImplicitLHS (stepAlpha ρ (rectBeta1 d)) (stepAlpha ρ (rectBeta2 d))
          (cpVarphiPos K ρ) (cpVarphiNeg K ρ) U)).re =
        (Matrix.trace (Uᴴ * (lobattoMassMatrixC N1 * U * lobattoMassMatrixC N2))).re +
        (Matrix.trace (Uᴴ * (((stepAlpha ρ (rectBeta1 d))⁻¹ ^ 2) •
          (lobattoStiffnessMatrixC N1 * U * lobattoMassMatrixC N2)))).re +
        (Matrix.trace (Uᴴ * (((stepAlpha ρ (rectBeta2 d))⁻¹ ^ 2) •
          (lobattoMassMatrixC N1 * U * lobattoStiffnessMatrixC N2)))).re +
        (Matrix.trace (Uᴴ * (((cpVarphiPos K ρ : ℂ) * (stepAlpha ρ (rectBeta1 d))⁻¹) •
          (lobattoBoundaryProjC N1 * U * lobattoMassMatrixC N2)))).re +
        (Matrix.trace (Uᴴ * (((cpVarphiPos K ρ : ℂ) * (stepAlpha ρ (rectBeta2 d))⁻¹) •
          (lobattoMassMatrixC N1 * U * lobattoBoundaryProjC N2)))).re +
        (Matrix.trace (Uᴴ * (((1 / 2 : ℂ) * (cpVarphiNeg K ρ : ℂ) *
          ((stepAlpha ρ (rectBeta1 d))⁻¹ * (stepAlpha ρ (rectBeta2 d))⁻¹ ^ 2)) •
          (lobattoBoundaryProjC N1 * U * lobattoStiffnessMatrixC N2)))).re +
        (Matrix.trace (Uᴴ * (((1 / 2 : ℂ) * (cpVarphiNeg K ρ : ℂ) *
          ((stepAlpha ρ (rectBeta1 d))⁻¹ ^ 2 * (stepAlpha ρ (rectBeta2 d))⁻¹)) •
          (lobattoStiffnessMatrixC N1 * U * lobattoBoundaryProjC N2)))).re +
        (Matrix.trace (Uᴴ * (((3 / 4 : ℂ) *
          ((stepAlpha ρ (rectBeta1 d))⁻¹ * (stepAlpha ρ (rectBeta2 d))⁻¹)) •
          (lobattoBoundaryProjC N1 * U * lobattoBoundaryProjC N2)))).re := by
      rw [cpImplicitLHS_def]
      simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Complex.add_re, smul_add,
        smul_smul]
      ring
    have hK_lt : (1 / 2 : ℝ) * (Real.sqrt 2 / 2) * (Kcoeff / ρ ^ 2) < 1 := by
      have hsq2_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hK_le : Kcoeff < ρ := lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hρ_ge)
      have hK_div : Kcoeff / ρ ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
      nlinarith [Real.sqrt_nonneg 2]
    have hcoeff_sum :
        (1 / 2 : ℝ) * (Real.sqrt 2 / 2) * (padeB0 K * Real.sqrt (rectBeta1 d) *
          rectBeta2 d * C1 / ρ ^ 2) +
        (1 / 2 : ℝ) * (Real.sqrt 2 / 2) * (padeB0 K * Real.sqrt (rectBeta2 d) *
          rectBeta1 d * C2 / ρ ^ 2) =
        (1 / 2 : ℝ) * (Real.sqrt 2 / 2) * (Kcoeff / ρ ^ 2) := by
      simp only [Kcoeff]; ring
    have hneg_lt : (1 / 2 : ℝ) * (Real.sqrt 2 / 2) * (Kcoeff / ρ ^ 2) *
        (Matrix.trace (Uᴴ * (lobattoMassMatrixC N1 * U * lobattoMassMatrixC N2))).re <
        (Matrix.trace (Uᴴ * (lobattoMassMatrixC N1 * U * lobattoMassMatrixC N2))).re := by
      nlinarith
    have h5a' : -((1 / 2 : ℝ) * (Real.sqrt 2 / 2) * (padeB0 K * Real.sqrt (rectBeta1 d) *
          rectBeta2 d * C1 / ρ ^ 2) *
          (Matrix.trace (Uᴴ * (lobattoMassMatrixC N1 * U * lobattoMassMatrixC N2))).re) ≤
        (Matrix.trace (Uᴴ * (((1 / 2 : ℂ) * (cpVarphiNeg K ρ : ℂ) *
          ((stepAlpha ρ (rectBeta1 d))⁻¹ * (stepAlpha ρ (rectBeta2 d))⁻¹ ^ 2)) •
          (lobattoBoundaryProjC N1 * U * lobattoStiffnessMatrixC N2)))).re := h5a
    have h5b' : -((1 / 2 : ℝ) * (Real.sqrt 2 / 2) * (padeB0 K * Real.sqrt (rectBeta2 d) *
          rectBeta1 d * C2 / ρ ^ 2) *
          (Matrix.trace (Uᴴ * (lobattoMassMatrixC N1 * U * lobattoMassMatrixC N2))).re) ≤
        (Matrix.trace (Uᴴ * (((1 / 2 : ℂ) * (cpVarphiNeg K ρ : ℂ) *
          ((stepAlpha ρ (rectBeta1 d))⁻¹ ^ 2 * (stepAlpha ρ (rectBeta2 d))⁻¹)) •
          (lobattoStiffnessMatrixC N1 * U * lobattoBoundaryProjC N2)))).re := h5b
    nlinarith
  · intro hU; subst hU; exact cpImplicitLHS_zero _ _ _ _

/-- Unique solvability of the 2D CP-BDF1 / CP-BDF2 / CP-TR linear implicit step system
`cpImplicitLHS α1 α2 (cpVarphiPos K ρ) (cpVarphiNeg K ρ) U = R` for sufficiently high frequency
$\rho \ge \rho_0$ (small time step $\Delta t$). -/
theorem cpImplicitLHS_unique_of_large_rho (N1 N2 K : ℕ) {d : RectDomain}
    (hd : d.IsNonDegenerate) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ {ρ : ℝ}, ρ₀ ≤ ρ →
      ∀ R : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ,
        ∃! U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ,
          cpImplicitLHS (stepAlpha ρ (rectBeta1 d)) (stepAlpha ρ (rectBeta2 d))
            (cpVarphiPos K ρ) (cpVarphiNeg K ρ) U = R := by
  obtain ⟨ρ₀, hρ₀, hinj_iff⟩ := cpImplicitLHS_eq_zero_iff_of_large_rho N1 N2 K hd
  refine ⟨ρ₀, hρ₀, fun {ρ} hρ R ↦ ?_⟩
  let L : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ →ₗ[ℂ]
      Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ :=
    { toFun := cpImplicitLHS (stepAlpha ρ (rectBeta1 d)) (stepAlpha ρ (rectBeta2 d))
        (cpVarphiPos K ρ) (cpVarphiNeg K ρ)
      map_add' := fun U V ↦ cpImplicitLHS_add _ _ _ _ U V
      map_smul' := fun c U ↦ cpImplicitLHS_smul _ _ _ _ c U }
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro U hU; exact (hinj_iff hρ U).mp hU
  have hbij : Function.Bijective L := ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  exact hbij.existsUnique R

end Papers.arxiv_2405_16291
