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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2405_16291.LobattoBasis

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Lobatto-Galerkin Spectral Positivity and 1D/2D Variational Formulations

Formalizes the spectral positivity properties and one- and two-dimensional Lobatto-Galerkin
variational identities on $(-1, 1)$ and $(-1, 1)^2$ for `arXiv:2405.16291v1`, Sections 3 and 4.2,
under standard Lean axioms:

1. **Spectral positivity, invertibility, and complex lifts**: positive definiteness of $M_N$
   (`lobattoMassMatrix_posDef`, `lobattoMassMatrixC_posDef`), invertibility / positive determinant,
   and positive semidefiniteness of $S_N$ and $\Lambda_N$ (`lobattoStiffnessMatrix_posSemidef`,
   `lobattoStiffnessMatrixC_posSemidef`, `lobattoBoundaryProjC_posSemidef`).
2. **2D tensor-product expansion and boundary restrictions**: `lobattoBasis2D`,
   `lobattoExpansion2D`, and segment/corner restriction identities.
3. **2D variational integration by parts and Galerkin matrix identities**:
   `variational_form_2d_lobattoExpansion2D`, `integral_lobattoExpansion2D_mul_basis`,
   `integral_deriv_fst_lobattoExpansion2D_mul`, `integral_deriv_snd_lobattoExpansion2D_mul`,
   `boundary_mass_fst_lobattoExpansion2D`, `boundary_mass_snd_lobattoExpansion2D`,
   `boundary_stiffness_fst_lobattoExpansion2D`, `boundary_stiffness_snd_lobattoExpansion2D`, and
   `corner_sum_lobattoExpansion2D`.
4. **1D auxiliary-field expansion and variational integration by parts**: `lobattoExpansion1D`,
   endpoint evaluations, `endpoint_sum_lobattoExpansion1D`, and
   `variational_form_1d_lobattoExpansion1D`.

## Source correspondence

- `fse2d_sq_lb_v1.tex`, Section 3 (`\label{sec:variational-prelim}`,
  lines 905--970) and Section 4.2 (`\label{eq:vform-aux}`, lines 1927--1977): 2D variational
  formulation, boundary integrals,
  boundary segment/corner restrictions, and 1D auxiliary variational
  integration by parts.

## Formalization Notes

None (see `Papers/arxiv_2405_16291/LobattoBasis.lean` for Section 3 matrix entry errata).
-/

@[expose] public section

noncomputable section

open MeasureTheory Polynomial Set
open scoped ComplexOrder Matrix

namespace Papers.arxiv_2405_16291

/-! ### 4. Spectral Positivity, Invertibility, and Complex Matrix Lifts -/

/-- Quadratic form identity $v^\top M_N v = \int_{-1}^1 (\sum_p v_p \phi_p(y))^2\,dy$. -/
theorem dotProduct_lobattoMassMatrix_mulVec (N : ℕ) (v : Fin (N + 1) → ℝ) :
    v ⬝ᵥ (lobattoMassMatrix N *ᵥ v) =
      ∫ y in (-1 : ℝ)..1, (∑ p : Fin (N + 1), v p * (lobattoPoly p.val).eval y) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, lobattoMassMatrix_apply, Finset.mul_sum]
  have hinner (j : Fin (N + 1)) :
      (∑ k : Fin (N + 1), v j * ((∫ y in (-1 : ℝ)..1,
          (lobattoPoly j.val).eval y * (lobattoPoly k.val).eval y) * v k)) =
        ∫ y in (-1 : ℝ)..1, ∑ k : Fin (N + 1),
          v j * ((lobattoPoly j.val).eval y * (lobattoPoly k.val).eval y * v k) := by
    rw [intervalIntegral.integral_finsetSum fun k _ ↦
      (by fun_prop : Continuous fun y : ℝ ↦ _).intervalIntegrable (-1) 1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have heq : (fun y : ℝ ↦ v j * ((lobattoPoly j.val).eval y * (lobattoPoly k.val).eval y * v k)) =
        fun y ↦ (v j * v k) * ((lobattoPoly j.val).eval y * (lobattoPoly k.val).eval y) := by
      ext y; ring
    rw [heq, intervalIntegral.integral_const_mul]; ring
  simp_rw [hinner]
  rw [← intervalIntegral.integral_finsetSum fun j _ ↦
    (by fun_prop : Continuous fun y : ℝ ↦ _).intervalIntegrable (-1) 1]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Quadratic form identity $v^\top S_N v = \int_{-1}^1 (\sum_p v_p \phi_p'(y))^2\,dy$. -/
theorem dotProduct_lobattoStiffnessMatrix_mulVec (N : ℕ) (v : Fin (N + 1) → ℝ) :
    v ⬝ᵥ (lobattoStiffnessMatrix N *ᵥ v) =
      ∫ y in (-1 : ℝ)..1,
        (∑ p : Fin (N + 1), v p * (lobattoPoly p.val).derivative.eval y) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, lobattoStiffnessMatrix_apply, Finset.mul_sum]
  have hinner (j : Fin (N + 1)) :
      (∑ k : Fin (N + 1), v j * ((∫ y in (-1 : ℝ)..1,
          (lobattoPoly j.val).derivative.eval y *
            (lobattoPoly k.val).derivative.eval y) * v k)) =
        ∫ y in (-1 : ℝ)..1, ∑ k : Fin (N + 1),
          v j * ((lobattoPoly j.val).derivative.eval y *
            (lobattoPoly k.val).derivative.eval y * v k) := by
    rw [intervalIntegral.integral_finsetSum fun k _ ↦
      (by fun_prop : Continuous fun y : ℝ ↦ _).intervalIntegrable (-1) 1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have heq : (fun y : ℝ ↦ v j * ((lobattoPoly j.val).derivative.eval y *
          (lobattoPoly k.val).derivative.eval y * v k)) =
        fun y ↦ (v j * v k) * ((lobattoPoly j.val).derivative.eval y *
          (lobattoPoly k.val).derivative.eval y) := by ext y; ring
    rw [heq, intervalIntegral.integral_const_mul]; ring
  simp_rw [hinner]
  rw [← intervalIntegral.integral_finsetSum fun j _ ↦
    (by fun_prop : Continuous fun y : ℝ ↦ _).intervalIntegrable (-1) 1]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma integral_eval_sq_pos_of_ne_zero {P : ℝ[X]} (hP : P ≠ 0) :
    0 < ∫ y in (-1 : ℝ)..1, (P.eval y) ^ 2 := by
  have hdeg : P.degree < ((P.natDegree + 1 : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree hP]; exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)
  obtain ⟨c, hc⟩ := exists_eq_sum_legendreReal hdeg
  have hparseval : ∫ y in (-1 : ℝ)..1, (P.eval y) ^ 2 =
      ∑ k ∈ Finset.range (P.natDegree + 1), (c k) ^ 2 * (2 / (2 * (k : ℝ) + 1)) := by
    have hev (y : ℝ) : (P.eval y) ^ 2 =
        ∑ j ∈ Finset.range (P.natDegree + 1), ∑ k ∈ Finset.range (P.natDegree + 1),
          (c j * c k) * ((legendreReal j).eval y * (legendreReal k).eval y) := by
      have hs : P.eval y =
          ∑ j ∈ Finset.range (P.natDegree + 1), c j * (legendreReal j).eval y := by
        conv_lhs => rw [hc]
        rw [eval_finsetSum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [eval_mul, eval_C]
      rw [hs, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    simp_rw [hev]
    rw [intervalIntegral.integral_finsetSum fun j _ ↦
      (by fun_prop : Continuous fun y : ℝ ↦ _).intervalIntegrable (-1) 1]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun k _ ↦
      (by fun_prop : Continuous fun y : ℝ ↦ _).intervalIntegrable (-1) 1]
    simp_rw [intervalIntegral.integral_const_mul, integral_legendreReal_mul]
    rw [Finset.sum_eq_single j]
    · simp [sq]
    · intro k _ hkj; simp [Ne.symm hkj]
    · intro hj'; exact absurd hj hj'
  rw [hparseval]
  have hnn : ∀ k ∈ Finset.range (P.natDegree + 1),
      0 ≤ (c k) ^ 2 * (2 / (2 * (k : ℝ) + 1)) := fun k _ ↦ by positivity
  refine lt_of_le_of_ne (Finset.sum_nonneg hnn) fun hzero ↦ hP ?_
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero.symm
  rw [hc]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hpos : (0 : ℝ) < 2 / (2 * (k : ℝ) + 1) := by positivity
  have hck0 : c k = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (hall k hk)).resolve_right hpos.ne')
  simp [hck0]

/-- The Lobatto mass matrix $M_N$ is strictly positive definite for every $N \in \mathbb{N}$. -/
theorem lobattoMassMatrix_posDef (N : ℕ) : (lobattoMassMatrix N).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (lobattoMassMatrix_isSymm N)) fun v hv ↦ ?_
  rw [star_trivial, dotProduct_lobattoMassMatrix_mulVec]
  let P : ℝ[X] := ∑ p : Fin (N + 1), v p • lobattoPoly p.val
  have hP_ne : P ≠ 0 := by
    intro h0
    have hli := Fintype.linearIndependent_iff.mp (linearIndependent_lobattoPoly N) v h0
    exact hv (funext hli)
  have hev : (fun y : ℝ ↦ (∑ p : Fin (N + 1), v p * (lobattoPoly p.val).eval y) ^ 2) =
      fun y ↦ (P.eval y) ^ 2 := by
    ext y; congr 1
    rw [eval_finsetSum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Polynomial.eval_smul, smul_eq_mul]
  rw [hev]
  exact integral_eval_sq_pos_of_ne_zero hP_ne

/-- Positive determinant $\det(M_N) > 0$ for every $N \in \mathbb{N}$. -/
theorem lobattoMassMatrix_det_pos (N : ℕ) : 0 < (lobattoMassMatrix N).det :=
  (lobattoMassMatrix_posDef N).det_pos

/-- Nonvanishing determinant $\det(M_N) \ne 0$ for every $N \in \mathbb{N}$. -/
theorem lobattoMassMatrix_det_ne_zero (N : ℕ) : (lobattoMassMatrix N).det ≠ 0 :=
  (lobattoMassMatrix_det_pos N).ne'

/-- Invertibility of $M_N$ in the matrix ring for every $N \in \mathbb{N}$. -/
theorem lobattoMassMatrix_isUnit (N : ℕ) : IsUnit (lobattoMassMatrix N) :=
  (lobattoMassMatrix_posDef N).isUnit

/-- The Lobatto stiffness matrix $S_N$ is positive semidefinite for every $N \in \mathbb{N}$. -/
theorem lobattoStiffnessMatrix_posSemidef (N : ℕ) : (lobattoStiffnessMatrix N).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (lobattoStiffnessMatrix_isSymm N)) fun v ↦ ?_
  rw [star_trivial, dotProduct_lobattoStiffnessMatrix_mulVec]
  exact intervalIntegral.integral_nonneg_of_forall (by norm_num) fun y ↦ sq_nonneg _

private lemma star_dotProduct_map_ofReal_mulVec {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) (z : n → ℂ) :
    star z ⬝ᵥ (A.map Complex.ofReal *ᵥ z) =
      (((fun i ↦ (z i).re) ⬝ᵥ (A *ᵥ fun i ↦ (z i).re) +
        (fun i ↦ (z i).im) ⬝ᵥ (A *ᵥ fun i ↦ (z i).im) : ℝ) : ℂ) := by
  let x : n → ℝ := fun i ↦ (z i).re
  let y : n → ℝ := fun i ↦ (z i).im
  have him : ∑ i : n, ∑ j : n, (x i * A i j * y j - y i * A i j * x j) = 0 := by
    simp_rw [Finset.sum_sub_distrib, sub_eq_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hA.apply j i]; ring
  apply Complex.ext
  · simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Complex.star_def,
      Finset.mul_sum, Complex.re_sum, Complex.ofReal_re, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_im]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  · simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Complex.star_def,
      Finset.mul_sum, Complex.im_sum, Complex.ofReal_im, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re]
    have him1 : ∑ i : n, ∑ j : n, ((z i).re * (A i j * (z j).im + 0 * (z j).re) +
          -(z i).im * (↑(A i j) * z j).re) =
        ∑ i : n, ∑ j : n, (x i * A i j * y j - y i * A i j * x j) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      dsimp [x, y]; ring
    exact him1.trans him

/-- Exact real-plus-imaginary quadratic form decomposition for `lobattoMassMatrixC`. -/
theorem star_dotProduct_lobattoMassMatrixC_mulVec (N : ℕ) (z : Fin (N + 1) → ℂ) :
    star z ⬝ᵥ (lobattoMassMatrixC N *ᵥ z) =
      (((fun i ↦ (z i).re) ⬝ᵥ (lobattoMassMatrix N *ᵥ fun i ↦ (z i).re) +
        (fun i ↦ (z i).im) ⬝ᵥ (lobattoMassMatrix N *ᵥ fun i ↦ (z i).im) : ℝ) : ℂ) :=
  star_dotProduct_map_ofReal_mulVec (lobattoMassMatrix_isSymm N) z

/-- Exact real-plus-imaginary quadratic form decomposition for `lobattoStiffnessMatrixC`. -/
theorem star_dotProduct_lobattoStiffnessMatrixC_mulVec (N : ℕ) (z : Fin (N + 1) → ℂ) :
    star z ⬝ᵥ (lobattoStiffnessMatrixC N *ᵥ z) =
      (((fun i ↦ (z i).re) ⬝ᵥ (lobattoStiffnessMatrix N *ᵥ fun i ↦ (z i).re) +
        (fun i ↦ (z i).im) ⬝ᵥ (lobattoStiffnessMatrix N *ᵥ fun i ↦ (z i).im) : ℝ) : ℂ) :=
  star_dotProduct_map_ofReal_mulVec (lobattoStiffnessMatrix_isSymm N) z

/-- Positive definiteness of the complex-lifted Lobatto mass matrix `lobattoMassMatrixC N`. -/
theorem lobattoMassMatrixC_posDef (N : ℕ) : (lobattoMassMatrixC N).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (lobattoMassMatrixC_isHermitian N) fun z hz ↦ ?_
  rw [star_dotProduct_lobattoMassMatrixC_mulVec, Complex.zero_lt_real]
  have hpd := lobattoMassMatrix_posDef N
  have hpsd := hpd.posSemidef
  by_cases hre : (fun i ↦ (z i).re) = 0
  · have him : (fun i ↦ (z i).im) ≠ 0 := by
      intro him0; exact hz (funext fun i ↦ Complex.ext (congrFun hre i) (congrFun him0 i))
    have h1 : 0 ≤ (fun i ↦ (z i).re) ⬝ᵥ (lobattoMassMatrix N *ᵥ fun i ↦ (z i).re) := by
      simpa using hpsd.dotProduct_mulVec_nonneg (fun i ↦ (z i).re)
    have h2 : 0 < (fun i ↦ (z i).im) ⬝ᵥ (lobattoMassMatrix N *ᵥ fun i ↦ (z i).im) := by
      simpa using hpd.dotProduct_mulVec_pos him
    linarith
  · have h1 : 0 < (fun i ↦ (z i).re) ⬝ᵥ (lobattoMassMatrix N *ᵥ fun i ↦ (z i).re) := by
      simpa using hpd.dotProduct_mulVec_pos hre
    have h2 : 0 ≤ (fun i ↦ (z i).im) ⬝ᵥ (lobattoMassMatrix N *ᵥ fun i ↦ (z i).im) := by
      simpa using hpsd.dotProduct_mulVec_nonneg (fun i ↦ (z i).im)
    linarith

/-- Strict positivity of $\mathrm{Re}(z^* M_N z)$ for nonzero $z \in \mathbb{C}^{N+1}$. -/
theorem star_dotProduct_lobattoMassMatrixC_mulVec_re_pos (N : ℕ) {z : Fin (N + 1) → ℂ}
    (hz : z ≠ 0) :
    0 < (star z ⬝ᵥ (lobattoMassMatrixC N *ᵥ z)).re :=
  (Complex.lt_def.mp ((lobattoMassMatrixC_posDef N).dotProduct_mulVec_pos hz)).1

/-- Invertibility of `lobattoMassMatrixC N` for every $N \in \mathbb{N}$. -/
theorem lobattoMassMatrixC_isUnit (N : ℕ) : IsUnit (lobattoMassMatrixC N) :=
  (lobattoMassMatrixC_posDef N).isUnit

/-- Nonvanishing determinant of `lobattoMassMatrixC N` for every $N \in \mathbb{N}$. -/
theorem lobattoMassMatrixC_det_ne_zero (N : ℕ) : (lobattoMassMatrixC N).det ≠ 0 :=
  Matrix.isUnit_iff_isUnit_det _ |>.mp (lobattoMassMatrixC_isUnit N) |>.ne_zero

/-- Positive semidefiniteness of `lobattoStiffnessMatrixC N` for every $N \in \mathbb{N}$. -/
theorem lobattoStiffnessMatrixC_posSemidef (N : ℕ) : (lobattoStiffnessMatrixC N).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (lobattoStiffnessMatrixC_isHermitian N) fun z ↦ ?_
  rw [star_dotProduct_lobattoStiffnessMatrixC_mulVec, Complex.zero_le_real]
  have hpsd := lobattoStiffnessMatrix_posSemidef N
  have h1 : 0 ≤ (fun i ↦ (z i).re) ⬝ᵥ (lobattoStiffnessMatrix N *ᵥ fun i ↦ (z i).re) := by
    simpa using hpsd.dotProduct_mulVec_nonneg (fun i ↦ (z i).re)
  have h2 : 0 ≤ (fun i ↦ (z i).im) ⬝ᵥ (lobattoStiffnessMatrix N *ᵥ fun i ↦ (z i).im) := by
    simpa using hpsd.dotProduct_mulVec_nonneg (fun i ↦ (z i).im)
  linarith

/-- Nonnegativity of $\mathrm{Re}(z^* S_N z)$ for all $z \in \mathbb{C}^{N+1}$. -/
theorem star_dotProduct_lobattoStiffnessMatrixC_mulVec_re_nonneg (N : ℕ) (z : Fin (N + 1) → ℂ) :
    0 ≤ (star z ⬝ᵥ (lobattoStiffnessMatrixC N *ᵥ z)).re :=
  (Complex.le_def.mp ((lobattoStiffnessMatrixC_posSemidef N).dotProduct_mulVec_nonneg z)).1

/-- Positive semidefiniteness of `lobattoBoundaryProjC N`. -/
theorem lobattoBoundaryProjC_posSemidef (N : ℕ) : (lobattoBoundaryProjC N).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (lobattoBoundaryProjC_isHermitian N) fun z ↦ ?_
  rw [lobattoBoundaryProjC_def, star_dotProduct_map_ofReal_mulVec (lobattoBoundaryProj_isSymm N),
    Complex.zero_le_real]
  have hpsd := lobattoBoundaryProj_posSemidef N
  have h1 : 0 ≤ (fun i ↦ (z i).re) ⬝ᵥ (lobattoBoundaryProj N *ᵥ fun i ↦ (z i).re) := by
    simpa using hpsd.dotProduct_mulVec_nonneg (fun i ↦ (z i).re)
  have h2 : 0 ≤ (fun i ↦ (z i).im) ⬝ᵥ (lobattoBoundaryProj N *ᵥ fun i ↦ (z i).im) := by
    simpa using hpsd.dotProduct_mulVec_nonneg (fun i ↦ (z i).im)
  linarith

/-! ### 5. 2D Lobatto Expansion and Boundary Restrictions -/

/-- 2D tensor-product Lobatto basis function
$\theta_{p_1, p_2}(y_1, y_2) = \phi_{p_1}(y_1) \phi_{p_2}(y_2)$ on $[-1, 1]^2$. -/
def lobattoBasis2D (p1 p2 : ℕ) (y1 y2 : ℝ) : ℝ :=
  (lobattoPoly p1).eval y1 * (lobattoPoly p2).eval y2

/-- Definitional unfolding of `lobattoBasis2D`. -/
theorem lobattoBasis2D_def (p1 p2 : ℕ) (y1 y2 : ℝ) :
    lobattoBasis2D p1 p2 y1 y2 = (lobattoPoly p1).eval y1 * (lobattoPoly p2).eval y2 := rfl

@[simp, grind =]
theorem lobattoBasis2D_apply (p1 p2 : ℕ) (y1 y2 : ℝ) :
    lobattoBasis2D p1 p2 y1 y2 = (lobattoPoly p1).eval y1 * (lobattoPoly p2).eval y2 := rfl

/-- 2D Lobatto spectral field expansion
$u_{N_1, N_2}(y_1, y_2) = \sum_{p_1 = 0}^{N_1} \sum_{p_2 = 0}^{N_2}
\widehat{U}_{p_1, p_2}\, \theta_{p_1, p_2}(y_1, y_2)$. -/
def lobattoExpansion2D {N1 N2 : ℕ} (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (y1 y2 : ℝ) : ℂ :=
  ∑ p1 : Fin (N1 + 1), ∑ p2 : Fin (N2 + 1),
    U p1 p2 * ((lobattoBasis2D p1.val p2.val y1 y2 : ℝ) : ℂ)

/-- Definitional unfolding of `lobattoExpansion2D`. -/
theorem lobattoExpansion2D_def {N1 N2 : ℕ} (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (y1 y2 : ℝ) :
    lobattoExpansion2D U y1 y2 =
      ∑ p1 : Fin (N1 + 1), ∑ p2 : Fin (N2 + 1),
        U p1 p2 * ((lobattoBasis2D p1.val p2.val y1 y2 : ℝ) : ℂ) := rfl

/-- Restriction of `lobattoExpansion2D U` to the left boundary $y_1 = -1$:
$u(-1, y_2) = \sum_{p_2} \widehat{U}_{0, p_2} \phi_{p_2}(y_2)$. -/
theorem lobattoExpansion2D_neg_one_left {N1 N2 : ℕ}
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) (y2 : ℝ) :
    lobattoExpansion2D U (-1) y2 =
      ∑ p2 : Fin (N2 + 1), U 0 p2 * (((lobattoPoly p2.val).eval y2 : ℝ) : ℂ) := by
  rw [lobattoExpansion2D_def, Finset.sum_eq_single (0 : Fin (N1 + 1))]
  · simp [lobattoBasis2D_apply]
  · intro p1 _ hp1
    have hp1_ne : p1.val ≠ 0 := fun h0 ↦ hp1 (Fin.ext h0)
    simp [lobattoBasis2D_apply, hp1_ne]
  · intro h0; exact absurd (Finset.mem_univ _) h0

/-- Agreement of `lobattoExpansion2D (Λ₁ U)` with `lobattoExpansion2D U` on $y_1 = -1$. -/
theorem lobattoExpansion2D_boundaryProj_neg_one_left {N1 N2 : ℕ}
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) (y2 : ℝ) :
    lobattoExpansion2D (lobattoBoundaryProjC N1 * U) (-1) y2 =
      lobattoExpansion2D U (-1) y2 := by
  simp [lobattoExpansion2D_neg_one_left]

/-- Restriction of `lobattoExpansion2D U` to the right boundary $y_1 = 1$ for $N_1 \ge 1$:
$u(1, y_2) = \sum_{p_2} \widehat{U}_{1, p_2} \phi_{p_2}(y_2)$. -/
theorem lobattoExpansion2D_one_left {N1 N2 : ℕ} (hN1 : 1 ≤ N1)
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) (y2 : ℝ) :
    lobattoExpansion2D U 1 y2 =
      ∑ p2 : Fin (N2 + 1), U ⟨1, by omega⟩ p2 * (((lobattoPoly p2.val).eval y2 : ℝ) : ℂ) := by
  rw [lobattoExpansion2D_def, Finset.sum_eq_single (⟨1, by omega⟩ : Fin (N1 + 1))]
  · simp [lobattoBasis2D_apply]
  · intro p1 _ hp1
    have hp1_ne : p1.val ≠ 1 := fun h1 ↦ hp1 (Fin.ext h1)
    simp [lobattoBasis2D_apply, hp1_ne]
  · intro h1; exact absurd (Finset.mem_univ _) h1

/-- Agreement of `lobattoExpansion2D (Λ₁ U)` with `lobattoExpansion2D U` on $y_1 = 1$. -/
theorem lobattoExpansion2D_boundaryProj_one_left {N1 N2 : ℕ}
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) (y2 : ℝ) :
    lobattoExpansion2D (lobattoBoundaryProjC N1 * U) 1 y2 =
      lobattoExpansion2D U 1 y2 := by
  rcases eq_or_ne N1 0 with rfl | hN1
  · simp [lobattoExpansion2D_def, lobattoBasis2D_apply]
  · have h1 : 1 ≤ N1 := Nat.one_le_iff_ne_zero.mpr hN1
    simp [lobattoExpansion2D_one_left h1]

/-- Restriction of `lobattoExpansion2D U` to the bottom boundary $y_2 = -1$:
$u(y_1, -1) = \sum_{p_1} \widehat{U}_{p_1, 0} \phi_{p_1}(y_1)$. -/
theorem lobattoExpansion2D_neg_one_right {N1 N2 : ℕ}
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) (y1 : ℝ) :
    lobattoExpansion2D U y1 (-1) =
      ∑ p1 : Fin (N1 + 1), U p1 0 * (((lobattoPoly p1.val).eval y1 : ℝ) : ℂ) := by
  rw [lobattoExpansion2D_def]
  refine Finset.sum_congr rfl fun p1 _ ↦ ?_
  rw [Finset.sum_eq_single (0 : Fin (N2 + 1))]
  · simp [lobattoBasis2D_apply]
  · intro p2 _ hp2
    have hp2_ne : p2.val ≠ 0 := fun h0 ↦ hp2 (Fin.ext h0)
    simp [lobattoBasis2D_apply, hp2_ne]
  · intro h0; exact absurd (Finset.mem_univ _) h0

/-- Agreement of `lobattoExpansion2D (U Λ₂)` with `lobattoExpansion2D U` on $y_2 = -1$. -/
theorem lobattoExpansion2D_boundaryProj_neg_one_right {N1 N2 : ℕ}
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) (y1 : ℝ) :
    lobattoExpansion2D (U * lobattoBoundaryProjC N2) y1 (-1) =
      lobattoExpansion2D U y1 (-1) := by
  simp [lobattoExpansion2D_neg_one_right]

/-- Restriction of `lobattoExpansion2D U` to the top boundary $y_2 = 1$ for $N_2 \ge 1$:
$u(y_1, 1) = \sum_{p_1} \widehat{U}_{p_1, 1} \phi_{p_1}(y_1)$. -/
theorem lobattoExpansion2D_one_right {N1 N2 : ℕ} (hN2 : 1 ≤ N2)
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) (y1 : ℝ) :
    lobattoExpansion2D U y1 1 =
      ∑ p1 : Fin (N1 + 1), U p1 ⟨1, by omega⟩ * (((lobattoPoly p1.val).eval y1 : ℝ) : ℂ) := by
  rw [lobattoExpansion2D_def]
  refine Finset.sum_congr rfl fun p1 _ ↦ ?_
  rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin (N2 + 1))]
  · simp [lobattoBasis2D_apply]
  · intro p2 _ hp2
    have hp2_ne : p2.val ≠ 1 := fun h1 ↦ hp2 (Fin.ext h1)
    simp [lobattoBasis2D_apply, hp2_ne]
  · intro h1; exact absurd (Finset.mem_univ _) h1

/-- Agreement of `lobattoExpansion2D (U Λ₂)` with `lobattoExpansion2D U` on $y_2 = 1$. -/
theorem lobattoExpansion2D_boundaryProj_one_right {N1 N2 : ℕ}
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) (y1 : ℝ) :
    lobattoExpansion2D (U * lobattoBoundaryProjC N2) y1 1 =
      lobattoExpansion2D U y1 1 := by
  rcases eq_or_ne N2 0 with rfl | hN2
  · simp [lobattoExpansion2D_def, lobattoBasis2D_apply]
  · have h2 : 1 ≤ N2 := Nat.one_le_iff_ne_zero.mpr hN2
    simp [lobattoExpansion2D_one_right h2]

/-- Bottom-left corner evaluation $u(-1, -1) = \widehat{U}_{0, 0}$. -/
@[simp, grind =]
theorem lobattoExpansion2D_neg_one_neg_one {N1 N2 : ℕ}
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    lobattoExpansion2D U (-1) (-1) = U 0 0 := by
  rw [lobattoExpansion2D_neg_one_left, Finset.sum_eq_single (0 : Fin (N2 + 1))]
  · simp
  · intro p2 _ hp2
    have hne : p2.val ≠ 0 := fun h0 ↦ hp2 (Fin.ext h0)
    simp [hne]
  · intro h0; exact absurd (Finset.mem_univ _) h0

/-- Bottom-right corner evaluation $u(1, -1) = \widehat{U}_{1, 0}$ for $N_1 \ge 1$. -/
theorem lobattoExpansion2D_one_neg_one {N1 N2 : ℕ} (hN1 : 1 ≤ N1)
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    lobattoExpansion2D U 1 (-1) = U ⟨1, by omega⟩ 0 := by
  rw [lobattoExpansion2D_one_left hN1, Finset.sum_eq_single (0 : Fin (N2 + 1))]
  · simp
  · intro p2 _ hp2
    have hne : p2.val ≠ 0 := fun h0 ↦ hp2 (Fin.ext h0)
    simp [hne]
  · intro h0; exact absurd (Finset.mem_univ _) h0

/-- Top-left corner evaluation $u(-1, 1) = \widehat{U}_{0, 1}$ for $N_2 \ge 1$. -/
theorem lobattoExpansion2D_neg_one_one {N1 N2 : ℕ} (hN2 : 1 ≤ N2)
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    lobattoExpansion2D U (-1) 1 = U 0 ⟨1, by omega⟩ := by
  rw [lobattoExpansion2D_neg_one_left, Finset.sum_eq_single (⟨1, by omega⟩ : Fin (N2 + 1))]
  · simp
  · intro p2 _ hp2
    have hne : p2.val ≠ 1 := fun h1 ↦ hp2 (Fin.ext h1)
    simp [hne]
  · intro h1; exact absurd (Finset.mem_univ _) h1

/-- Top-right corner evaluation $u(1, 1) = \widehat{U}_{1, 1}$ for $N_1 \ge 1$ and $N_2 \ge 1$. -/
theorem lobattoExpansion2D_one_one {N1 N2 : ℕ} (hN1 : 1 ≤ N1) (hN2 : 1 ≤ N2)
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    lobattoExpansion2D U 1 1 = U ⟨1, by omega⟩ ⟨1, by omega⟩ := by
  rw [lobattoExpansion2D_one_left hN1, Finset.sum_eq_single (⟨1, by omega⟩ : Fin (N2 + 1))]
  · simp
  · intro p2 _ hp2
    have hne : p2.val ≠ 1 := fun h1 ↦ hp2 (Fin.ext h1)
    simp [hne]
  · intro h1; exact absurd (Finset.mem_univ _) h1

/-- Agreement of `lobattoExpansion2D (Λ₁ U Λ₂)` with `lobattoExpansion2D U` at all four corners
$(\sigma_1, \sigma_2) \in \{-1, 1\}^2$. -/
theorem lobattoExpansion2D_boundaryProj_corners {N1 N2 : ℕ}
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    {σ1 σ2 : ℝ} (hσ1 : σ1 = -1 ∨ σ1 = 1) (hσ2 : σ2 = -1 ∨ σ2 = 1) :
    lobattoExpansion2D (lobattoBoundaryProjC N1 * U * lobattoBoundaryProjC N2) σ1 σ2 =
      lobattoExpansion2D U σ1 σ2 := by
  rcases hσ2 with rfl | rfl
  · rw [lobattoExpansion2D_boundaryProj_neg_one_right]
    rcases hσ1 with rfl | rfl
    · exact lobattoExpansion2D_boundaryProj_neg_one_left U (-1)
    · exact lobattoExpansion2D_boundaryProj_one_left U (-1)
  · rw [lobattoExpansion2D_boundaryProj_one_right]
    rcases hσ1 with rfl | rfl
    · exact lobattoExpansion2D_boundaryProj_neg_one_left U 1
    · exact lobattoExpansion2D_boundaryProj_one_left U 1

/-! ### 6. 2D Variational Integration by Parts and Galerkin Matrix Identities -/

private lemma hasDerivAt_const_mul_poly_eval (c : ℂ) (P : ℝ[X]) (y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c * ((P.eval s : ℝ) : ℂ)) (c * ((P.derivative.eval y : ℝ) : ℂ)) y :=
  ((P.hasDerivAt y).ofReal_comp).const_mul c

private lemma integral_const_mul_ofReal (c : ℂ) (f : ℝ → ℝ) :
    (∫ y in (-1 : ℝ)..1, c * ((f y : ℝ) : ℂ)) = c * ((∫ y in (-1 : ℝ)..1, f y : ℝ) : ℂ) := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]

/-- First partial derivative $\partial_{y_1} u_{N_1, N_2}$ of `lobattoExpansion2D`. -/
theorem hasDerivAt_lobattoExpansion2D_fst {N1 N2 : ℕ}
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) (y1 y2 : ℝ) :
    HasDerivAt (fun s ↦ lobattoExpansion2D U s y2)
      (∑ p1 : Fin (N1 + 1), ∑ p2 : Fin (N2 + 1),
        U p1 p2 * (((lobattoPoly p1.val).derivative.eval y1 *
          (lobattoPoly p2.val).eval y2 : ℝ) : ℂ)) y1 := by
  have heq : (fun s : ℝ ↦ lobattoExpansion2D U s y2) =
      fun s ↦ ∑ p1 : Fin (N1 + 1), ∑ p2 : Fin (N2 + 1),
        (U p1 p2 * (((lobattoPoly p2.val).eval y2 : ℝ) : ℂ)) *
          (((lobattoPoly p1.val).eval s : ℝ) : ℂ) := by
    ext s; rw [lobattoExpansion2D_def]
    refine Finset.sum_congr rfl fun p1 _ ↦ Finset.sum_congr rfl fun p2 _ ↦ ?_
    simp only [lobattoBasis2D_apply, Complex.ofReal_mul]; ring
  rw [heq]
  refine HasDerivAt.fun_sum fun p1 _ ↦ ?_
  refine (HasDerivAt.fun_sum fun p2 _ ↦
    hasDerivAt_const_mul_poly_eval _ (lobattoPoly p1.val) y1).congr_deriv ?_
  refine Finset.sum_congr rfl fun p2 _ ↦ ?_
  push_cast; ring

/-- Closed form for `deriv` of `lobattoExpansion2D U` with respect to $y_1$. -/
theorem deriv_lobattoExpansion2D_fst {N1 N2 : ℕ}
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) (y1 y2 : ℝ) :
    deriv (fun s ↦ lobattoExpansion2D U s y2) y1 =
      ∑ p1 : Fin (N1 + 1), ∑ p2 : Fin (N2 + 1),
        U p1 p2 * (((lobattoPoly p1.val).derivative.eval y1 *
          (lobattoPoly p2.val).eval y2 : ℝ) : ℂ) :=
  (hasDerivAt_lobattoExpansion2D_fst U y1 y2).deriv

/-- Second partial derivative $\partial_{y_1}^2 u_{N_1, N_2}$ of `lobattoExpansion2D`. -/
theorem hasDerivAt_deriv_lobattoExpansion2D_fst {N1 N2 : ℕ}
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) (y1 y2 : ℝ) :
    HasDerivAt (fun r ↦ deriv (fun s ↦ lobattoExpansion2D U s y2) r)
      (∑ p1 : Fin (N1 + 1), ∑ p2 : Fin (N2 + 1),
        U p1 p2 * (((lobattoPoly p1.val).derivative.derivative.eval y1 *
          (lobattoPoly p2.val).eval y2 : ℝ) : ℂ)) y1 := by
  have heq : (fun r : ℝ ↦ deriv (fun s ↦ lobattoExpansion2D U s y2) r) =
      fun r ↦ ∑ p1 : Fin (N1 + 1), ∑ p2 : Fin (N2 + 1),
        (U p1 p2 * (((lobattoPoly p2.val).eval y2 : ℝ) : ℂ)) *
          (((lobattoPoly p1.val).derivative.eval r : ℝ) : ℂ) := by
    ext r; rw [deriv_lobattoExpansion2D_fst]
    refine Finset.sum_congr rfl fun p1 _ ↦ Finset.sum_congr rfl fun p2 _ ↦ ?_
    push_cast; ring
  rw [heq]
  refine HasDerivAt.fun_sum fun p1 _ ↦ ?_
  refine (HasDerivAt.fun_sum fun p2 _ ↦
    hasDerivAt_const_mul_poly_eval _ (lobattoPoly p1.val).derivative y1).congr_deriv ?_
  refine Finset.sum_congr rfl fun p2 _ ↦ ?_
  push_cast; ring

/-- First partial derivative $\partial_{y_2} u_{N_1, N_2}$ of `lobattoExpansion2D`. -/
theorem hasDerivAt_lobattoExpansion2D_snd {N1 N2 : ℕ}
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) (y1 y2 : ℝ) :
    HasDerivAt (fun s ↦ lobattoExpansion2D U y1 s)
      (∑ p1 : Fin (N1 + 1), ∑ p2 : Fin (N2 + 1),
        U p1 p2 * (((lobattoPoly p1.val).eval y1 *
          (lobattoPoly p2.val).derivative.eval y2 : ℝ) : ℂ)) y2 := by
  have heq : (fun s : ℝ ↦ lobattoExpansion2D U y1 s) =
      fun s ↦ ∑ p1 : Fin (N1 + 1), ∑ p2 : Fin (N2 + 1),
        (U p1 p2 * (((lobattoPoly p1.val).eval y1 : ℝ) : ℂ)) *
          (((lobattoPoly p2.val).eval s : ℝ) : ℂ) := by
    ext s; rw [lobattoExpansion2D_def]
    refine Finset.sum_congr rfl fun p1 _ ↦ Finset.sum_congr rfl fun p2 _ ↦ ?_
    simp only [lobattoBasis2D_apply, Complex.ofReal_mul]; ring
  rw [heq]
  refine HasDerivAt.fun_sum fun p1 _ ↦ ?_
  refine (HasDerivAt.fun_sum fun p2 _ ↦
    hasDerivAt_const_mul_poly_eval _ (lobattoPoly p2.val) y2).congr_deriv ?_
  refine Finset.sum_congr rfl fun p2 _ ↦ ?_
  push_cast; ring

/-- Closed form for `deriv` of `lobattoExpansion2D U` with respect to $y_2$. -/
theorem deriv_lobattoExpansion2D_snd {N1 N2 : ℕ}
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) (y1 y2 : ℝ) :
    deriv (fun s ↦ lobattoExpansion2D U y1 s) y2 =
      ∑ p1 : Fin (N1 + 1), ∑ p2 : Fin (N2 + 1),
        U p1 p2 * (((lobattoPoly p1.val).eval y1 *
          (lobattoPoly p2.val).derivative.eval y2 : ℝ) : ℂ) :=
  (hasDerivAt_lobattoExpansion2D_snd U y1 y2).deriv

/-- Second partial derivative $\partial_{y_2}^2 u_{N_1, N_2}$ of `lobattoExpansion2D`. -/
theorem hasDerivAt_deriv_lobattoExpansion2D_snd {N1 N2 : ℕ}
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) (y1 y2 : ℝ) :
    HasDerivAt (fun r ↦ deriv (fun s ↦ lobattoExpansion2D U y1 s) r)
      (∑ p1 : Fin (N1 + 1), ∑ p2 : Fin (N2 + 1),
        U p1 p2 * (((lobattoPoly p1.val).eval y1 *
          (lobattoPoly p2.val).derivative.derivative.eval y2 : ℝ) : ℂ)) y2 := by
  have heq : (fun r : ℝ ↦ deriv (fun s ↦ lobattoExpansion2D U y1 s) r) =
      fun r ↦ ∑ p1 : Fin (N1 + 1), ∑ p2 : Fin (N2 + 1),
        (U p1 p2 * (((lobattoPoly p1.val).eval y1 : ℝ) : ℂ)) *
          (((lobattoPoly p2.val).derivative.eval r : ℝ) : ℂ) := by
    ext r; rw [deriv_lobattoExpansion2D_snd]
    refine Finset.sum_congr rfl fun p1 _ ↦ Finset.sum_congr rfl fun p2 _ ↦ ?_
    push_cast; ring
  rw [heq]
  refine HasDerivAt.fun_sum fun p1 _ ↦ ?_
  refine (HasDerivAt.fun_sum fun p2 _ ↦
    hasDerivAt_const_mul_poly_eval _ (lobattoPoly p2.val).derivative y2).congr_deriv ?_
  refine Finset.sum_congr rfl fun p2 _ ↦ ?_
  push_cast; ring

/-- Horizontal boundary integral $\mathcal{I}_1$ from the 2D variational formulation:
$J_1^{-2} \int_{-1}^1 \bigl([\theta_{p_1,p_2}\partial_{y_1} u]_{+1} -
[\theta_{p_1,p_2}\partial_{y_1} u]_{-1}\bigr)\,dy_2$. -/
def lobattoBoundaryIntegral1 (J1 : ℝ) (p1 p2 : ℕ) (u : ℝ → ℝ → ℂ) : ℂ :=
  ((J1 ^ (-2 : ℤ) : ℝ) : ℂ) *
    ∫ y2 in (-1 : ℝ)..1,
      (((lobattoBasis2D p1 p2 1 y2 : ℝ) : ℂ) * deriv (fun s ↦ u s y2) 1 -
        ((lobattoBasis2D p1 p2 (-1) y2 : ℝ) : ℂ) * deriv (fun s ↦ u s y2) (-1))

/-- Definitional unfolding of `lobattoBoundaryIntegral1`. -/
theorem lobattoBoundaryIntegral1_def (J1 : ℝ) (p1 p2 : ℕ) (u : ℝ → ℝ → ℂ) :
    lobattoBoundaryIntegral1 J1 p1 p2 u =
      ((J1 ^ (-2 : ℤ) : ℝ) : ℂ) *
        ∫ y2 in (-1 : ℝ)..1,
          (((lobattoBasis2D p1 p2 1 y2 : ℝ) : ℂ) * deriv (fun s ↦ u s y2) 1 -
            ((lobattoBasis2D p1 p2 (-1) y2 : ℝ) : ℂ) * deriv (fun s ↦ u s y2) (-1)) := rfl

/-- Vertical boundary integral $\mathcal{I}_2$ from the 2D variational formulation:
$J_2^{-2} \int_{-1}^1 \bigl([\theta_{p_1,p_2}\partial_{y_2} u]_{+1} -
[\theta_{p_1,p_2}\partial_{y_2} u]_{-1}\bigr)\,dy_1$. -/
def lobattoBoundaryIntegral2 (J2 : ℝ) (p1 p2 : ℕ) (u : ℝ → ℝ → ℂ) : ℂ :=
  ((J2 ^ (-2 : ℤ) : ℝ) : ℂ) *
    ∫ y1 in (-1 : ℝ)..1,
      (((lobattoBasis2D p1 p2 y1 1 : ℝ) : ℂ) * deriv (fun s ↦ u y1 s) 1 -
        ((lobattoBasis2D p1 p2 y1 (-1) : ℝ) : ℂ) * deriv (fun s ↦ u y1 s) (-1))

/-- Definitional unfolding of `lobattoBoundaryIntegral2`. -/
theorem lobattoBoundaryIntegral2_def (J2 : ℝ) (p1 p2 : ℕ) (u : ℝ → ℝ → ℂ) :
    lobattoBoundaryIntegral2 J2 p1 p2 u =
      ((J2 ^ (-2 : ℤ) : ℝ) : ℂ) *
        ∫ y1 in (-1 : ℝ)..1,
          (((lobattoBasis2D p1 p2 y1 1 : ℝ) : ℂ) * deriv (fun s ↦ u y1 s) 1 -
            ((lobattoBasis2D p1 p2 y1 (-1) : ℝ) : ℂ) * deriv (fun s ↦ u y1 s) (-1)) := rfl

private lemma separable_single_integral {N1 N2 : ℕ}
    (c : Fin (N1 + 1) → Fin (N2 + 1) → ℂ) (f : Fin (N1 + 1) → Fin (N2 + 1) → ℝ → ℝ)
    (hf : ∀ q1 q2, Continuous (f q1 q2)) :
    (∫ y in (-1 : ℝ)..1,
        ∑ q1 : Fin (N1 + 1), ∑ q2 : Fin (N2 + 1), c q1 q2 * ((f q1 q2 y : ℝ) : ℂ)) =
      ∑ q1 : Fin (N1 + 1), ∑ q2 : Fin (N2 + 1),
        c q1 q2 * ((∫ y in (-1 : ℝ)..1, f q1 q2 y : ℝ) : ℂ) := by
  have hint1 : ∀ q1 ∈ (Finset.univ : Finset (Fin (N1 + 1))),
      IntervalIntegrable (fun y : ℝ ↦ ∑ q2 : Fin (N2 + 1), c q1 q2 * ((f q1 q2 y : ℝ) : ℂ))
        volume (-1) 1 := fun q1 _ ↦
    (continuous_finsetSum _ fun q2 _ ↦
      continuous_const.mul (Complex.continuous_ofReal.comp (hf q1 q2))).intervalIntegrable (-1) 1
  have hint2 (q1 : Fin (N1 + 1)) : ∀ q2 ∈ (Finset.univ : Finset (Fin (N2 + 1))),
      IntervalIntegrable (fun y : ℝ ↦ c q1 q2 * ((f q1 q2 y : ℝ) : ℂ)) volume (-1) 1 :=
    fun q2 _ ↦ (continuous_const.mul (Complex.continuous_ofReal.comp (hf q1 q2))).intervalIntegrable
      (-1) 1
  rw [intervalIntegral.integral_finsetSum hint1]
  refine Finset.sum_congr rfl fun q1 _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum (hint2 q1)]
  refine Finset.sum_congr rfl fun q2 _ ↦ ?_
  exact integral_const_mul_ofReal (c q1 q2) (f q1 q2)

private lemma separable_double_integral {N1 N2 : ℕ}
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (f1 : Fin (N1 + 1) → ℝ → ℝ) (f2 : Fin (N2 + 1) → ℝ → ℝ)
    (hf1 : ∀ q1, Continuous (f1 q1)) (hf2 : ∀ q2, Continuous (f2 q2)) :
    (∫ y1 in (-1 : ℝ)..1, ∫ y2 in (-1 : ℝ)..1,
        ∑ q1 : Fin (N1 + 1), ∑ q2 : Fin (N2 + 1),
          U q1 q2 * ((f1 q1 y1 : ℝ) : ℂ) * ((f2 q2 y2 : ℝ) : ℂ)) =
      ∑ q1 : Fin (N1 + 1), ∑ q2 : Fin (N2 + 1),
        U q1 q2 * ((∫ y1 in (-1 : ℝ)..1, f1 q1 y1 : ℝ) : ℂ) *
          ((∫ y2 in (-1 : ℝ)..1, f2 q2 y2 : ℝ) : ℂ) := by
  have hinter (y1 : ℝ) :
      (∫ y2 in (-1 : ℝ)..1,
          ∑ q1 : Fin (N1 + 1), ∑ q2 : Fin (N2 + 1),
            U q1 q2 * ((f1 q1 y1 : ℝ) : ℂ) * ((f2 q2 y2 : ℝ) : ℂ)) =
        ∑ q1 : Fin (N1 + 1), ∑ q2 : Fin (N2 + 1),
          (U q1 q2 * ((f1 q1 y1 : ℝ) : ℂ)) * ((∫ y2 in (-1 : ℝ)..1, f2 q2 y2 : ℝ) : ℂ) :=
    separable_single_integral (fun q1 q2 ↦ U q1 q2 * ((f1 q1 y1 : ℝ) : ℂ))
      (fun _ q2 y2 ↦ f2 q2 y2) (fun _ q2 ↦ hf2 q2)
  simp_rw [hinter]
  have houter : (fun y1 : ℝ ↦
        ∑ q1 : Fin (N1 + 1), ∑ q2 : Fin (N2 + 1),
          (U q1 q2 * ((f1 q1 y1 : ℝ) : ℂ)) * ((∫ y2 in (-1 : ℝ)..1, f2 q2 y2 : ℝ) : ℂ)) =
      fun y1 ↦ ∑ q1 : Fin (N1 + 1), ∑ q2 : Fin (N2 + 1),
        (U q1 q2 * ((∫ y2 in (-1 : ℝ)..1, f2 q2 y2 : ℝ) : ℂ)) * ((f1 q1 y1 : ℝ) : ℂ) := by
    ext y1; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [houter, separable_single_integral (fun q1 q2 ↦ U q1 q2 *
      ((∫ y2 in (-1 : ℝ)..1, f2 q2 y2 : ℝ) : ℂ))
    (fun q1 _ y1 ↦ f1 q1 y1) (fun q1 _ ↦ hf1 q1)]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- 2D Galerkin mass bilinear identity:
$\int_{-1}^1 \int_{-1}^1 u_{N_1, N_2}(y_1, y_2)\, \theta_{p_1, p_2}(y_1, y_2)\,dy_2\,dy_1 =
(M_1 \widehat{U} M_2)_{p_1, p_2}$. -/
theorem integral_lobattoExpansion2D_mul_basis {N1 N2 : ℕ}
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (p1 : Fin (N1 + 1)) (p2 : Fin (N2 + 1)) :
    (∫ y1 in (-1 : ℝ)..1, ∫ y2 in (-1 : ℝ)..1,
        lobattoExpansion2D U y1 y2 * ((lobattoBasis2D p1.val p2.val y1 y2 : ℝ) : ℂ)) =
      (lobattoMassMatrixC N1 * U * lobattoMassMatrixC N2) p1 p2 := by
  have heq (y1 y2 : ℝ) :
      lobattoExpansion2D U y1 y2 * ((lobattoBasis2D p1.val p2.val y1 y2 : ℝ) : ℂ) =
        ∑ q1 : Fin (N1 + 1), ∑ q2 : Fin (N2 + 1),
          U q1 q2 * (((lobattoPoly p1.val).eval y1 * (lobattoPoly q1.val).eval y1 : ℝ) : ℂ) *
            (((lobattoPoly q2.val).eval y2 * (lobattoPoly p2.val).eval y2 : ℝ) : ℂ) := by
    rw [lobattoExpansion2D_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q1 _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q2 _ ↦ ?_
    simp only [lobattoBasis2D_apply]; push_cast; ring
  simp_rw [heq]
  rw [separable_double_integral U
    (fun q1 y1 ↦ (lobattoPoly p1.val).eval y1 * (lobattoPoly q1.val).eval y1)
    (fun q2 y2 ↦ (lobattoPoly q2.val).eval y2 * (lobattoPoly p2.val).eval y2)
    (fun _ ↦ by fun_prop) (fun _ ↦ by fun_prop)]
  simp only [Matrix.mul_apply, lobattoMassMatrixC_apply, lobattoMassMatrix_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q1 _ ↦ Finset.sum_congr rfl fun q2 _ ↦ by ring

/-- 2D Galerkin $y_1$-stiffness bilinear identity:
$\int_{-1}^1 \int_{-1}^1 \partial_{y_1} u_{N_1, N_2}(y_1, y_2)\,
\phi_{p_1}'(y_1)\phi_{p_2}(y_2)\,dy_2\,dy_1 = (S_1 \widehat{U} M_2)_{p_1, p_2}$. -/
theorem integral_deriv_fst_lobattoExpansion2D_mul {N1 N2 : ℕ}
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (p1 : Fin (N1 + 1)) (p2 : Fin (N2 + 1)) :
    (∫ y1 in (-1 : ℝ)..1, ∫ y2 in (-1 : ℝ)..1,
        deriv (fun s ↦ lobattoExpansion2D U s y2) y1 *
          (((lobattoPoly p1.val).derivative.eval y1 * (lobattoPoly p2.val).eval y2 : ℝ) : ℂ)) =
      (lobattoStiffnessMatrixC N1 * U * lobattoMassMatrixC N2) p1 p2 := by
  have heq (y1 y2 : ℝ) :
      deriv (fun s ↦ lobattoExpansion2D U s y2) y1 *
          (((lobattoPoly p1.val).derivative.eval y1 * (lobattoPoly p2.val).eval y2 : ℝ) : ℂ) =
        ∑ q1 : Fin (N1 + 1), ∑ q2 : Fin (N2 + 1),
          U q1 q2 * (((lobattoPoly p1.val).derivative.eval y1 *
              (lobattoPoly q1.val).derivative.eval y1 : ℝ) : ℂ) *
            (((lobattoPoly q2.val).eval y2 * (lobattoPoly p2.val).eval y2 : ℝ) : ℂ) := by
    rw [deriv_lobattoExpansion2D_fst, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q1 _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q2 _ ↦ ?_
    push_cast; ring
  simp_rw [heq]
  rw [separable_double_integral U
    (fun q1 y1 ↦ (lobattoPoly p1.val).derivative.eval y1 * (lobattoPoly q1.val).derivative.eval y1)
    (fun q2 y2 ↦ (lobattoPoly q2.val).eval y2 * (lobattoPoly p2.val).eval y2)
    (fun _ ↦ by fun_prop) (fun _ ↦ by fun_prop)]
  simp only [Matrix.mul_apply, lobattoStiffnessMatrixC_apply, lobattoStiffnessMatrix_apply,
    lobattoMassMatrixC_apply, lobattoMassMatrix_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q1 _ ↦ Finset.sum_congr rfl fun q2 _ ↦ by ring

/-- 2D Galerkin $y_2$-stiffness bilinear identity:
$\int_{-1}^1 \int_{-1}^1 \partial_{y_2} u_{N_1, N_2}(y_1, y_2)\,
\phi_{p_1}(y_1)\phi_{p_2}'(y_2)\,dy_2\,dy_1 = (M_1 \widehat{U} S_2)_{p_1, p_2}$. -/
theorem integral_deriv_snd_lobattoExpansion2D_mul {N1 N2 : ℕ}
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (p1 : Fin (N1 + 1)) (p2 : Fin (N2 + 1)) :
    (∫ y1 in (-1 : ℝ)..1, ∫ y2 in (-1 : ℝ)..1,
        deriv (fun s ↦ lobattoExpansion2D U y1 s) y2 *
          (((lobattoPoly p1.val).eval y1 * (lobattoPoly p2.val).derivative.eval y2 : ℝ) : ℂ)) =
      (lobattoMassMatrixC N1 * U * lobattoStiffnessMatrixC N2) p1 p2 := by
  have heq (y1 y2 : ℝ) :
      deriv (fun s ↦ lobattoExpansion2D U y1 s) y2 *
          (((lobattoPoly p1.val).eval y1 * (lobattoPoly p2.val).derivative.eval y2 : ℝ) : ℂ) =
        ∑ q1 : Fin (N1 + 1), ∑ q2 : Fin (N2 + 1),
          U q1 q2 * (((lobattoPoly p1.val).eval y1 * (lobattoPoly q1.val).eval y1 : ℝ) : ℂ) *
            (((lobattoPoly q2.val).derivative.eval y2 *
              (lobattoPoly p2.val).derivative.eval y2 : ℝ) : ℂ) := by
    rw [deriv_lobattoExpansion2D_snd, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q1 _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q2 _ ↦ ?_
    push_cast; ring
  simp_rw [heq]
  rw [separable_double_integral U
    (fun q1 y1 ↦ (lobattoPoly p1.val).eval y1 * (lobattoPoly q1.val).eval y1)
    (fun q2 y2 ↦ (lobattoPoly q2.val).derivative.eval y2 * (lobattoPoly p2.val).derivative.eval y2)
    (fun _ ↦ by fun_prop) (fun _ ↦ by fun_prop)]
  simp only [Matrix.mul_apply, lobattoStiffnessMatrixC_apply, lobattoStiffnessMatrix_apply,
    lobattoMassMatrixC_apply, lobattoMassMatrix_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q1 _ ↦ Finset.sum_congr rfl fun q2 _ ↦ by ring

/-- Left-right boundary mass Galerkin identity:
$\phi_{p_1}(1)\int_{-1}^1 \phi_{p_2}(y_2) u(1, y_2)\,dy_2 +
\phi_{p_1}(-1)\int_{-1}^1 \phi_{p_2}(y_2) u(-1, y_2)\,dy_2 = (\Lambda_1 \widehat{U} M_2)_{p_1,p_2}$.
-/
theorem boundary_mass_fst_lobattoExpansion2D {N1 N2 : ℕ}
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (p1 : Fin (N1 + 1)) (p2 : Fin (N2 + 1)) :
    (((lobattoPoly p1.val).eval 1 : ℝ) : ℂ) *
        (∫ y2 in (-1 : ℝ)..1,
          (((lobattoPoly p2.val).eval y2 : ℝ) : ℂ) * lobattoExpansion2D U 1 y2) +
      (((lobattoPoly p1.val).eval (-1) : ℝ) : ℂ) *
        (∫ y2 in (-1 : ℝ)..1,
          (((lobattoPoly p2.val).eval y2 : ℝ) : ℂ) * lobattoExpansion2D U (-1) y2) =
      (lobattoBoundaryProjC N1 * U * lobattoMassMatrixC N2) p1 p2 := by
  have hint (σ : ℝ) :
      (∫ y2 in (-1 : ℝ)..1,
          (((lobattoPoly p2.val).eval y2 : ℝ) : ℂ) * lobattoExpansion2D U σ y2) =
        ∑ q1 : Fin (N1 + 1), ∑ q2 : Fin (N2 + 1),
          U q1 q2 * (((lobattoPoly q1.val).eval σ : ℝ) : ℂ) *
            ((lobattoMassMatrix N2 q2 p2 : ℝ) : ℂ) := by
    have heq : (fun y2 : ℝ ↦
          (((lobattoPoly p2.val).eval y2 : ℝ) : ℂ) * lobattoExpansion2D U σ y2) =
        fun y2 ↦ ∑ q1 : Fin (N1 + 1), ∑ q2 : Fin (N2 + 1),
          (U q1 q2 * (((lobattoPoly q1.val).eval σ : ℝ) : ℂ)) *
            (((lobattoPoly q2.val).eval y2 * (lobattoPoly p2.val).eval y2 : ℝ) : ℂ) := by
      ext y2; rw [lobattoExpansion2D_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q1 _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q2 _ ↦ ?_
      simp only [lobattoBasis2D_apply]; push_cast; ring
    rw [heq, separable_single_integral _ _ (fun _ _ ↦ by fun_prop)]
    refine Finset.sum_congr rfl fun q1 _ ↦ Finset.sum_congr rfl fun q2 _ ↦ ?_
    rw [lobattoMassMatrix_apply, mul_assoc]
  rw [hint 1, hint (-1), Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [Matrix.mul_apply, Finset.sum_mul, lobattoBoundaryProjC_def, Matrix.map_apply,
    lobattoMassMatrixC_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q1 _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q2 _ ↦ ?_
  rw [← lobattoPoly_endpoint_pair_eq_boundaryProj N1 p1 q1]; push_cast; ring

/-- Bottom-top boundary mass Galerkin identity:
$\phi_{p_2}(1)\int_{-1}^1 \phi_{p_1}(y_1) u(y_1, 1)\,dy_1 +
\phi_{p_2}(-1)\int_{-1}^1 \phi_{p_1}(y_1) u(y_1, -1)\,dy_1 = (M_1 \widehat{U} \Lambda_2)_{p_1,p_2}$.
-/
theorem boundary_mass_snd_lobattoExpansion2D {N1 N2 : ℕ}
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (p1 : Fin (N1 + 1)) (p2 : Fin (N2 + 1)) :
    (((lobattoPoly p2.val).eval 1 : ℝ) : ℂ) *
        (∫ y1 in (-1 : ℝ)..1,
          (((lobattoPoly p1.val).eval y1 : ℝ) : ℂ) * lobattoExpansion2D U y1 1) +
      (((lobattoPoly p2.val).eval (-1) : ℝ) : ℂ) *
        (∫ y1 in (-1 : ℝ)..1,
          (((lobattoPoly p1.val).eval y1 : ℝ) : ℂ) * lobattoExpansion2D U y1 (-1)) =
      (lobattoMassMatrixC N1 * U * lobattoBoundaryProjC N2) p1 p2 := by
  have hint (σ : ℝ) :
      (∫ y1 in (-1 : ℝ)..1,
          (((lobattoPoly p1.val).eval y1 : ℝ) : ℂ) * lobattoExpansion2D U y1 σ) =
        ∑ q1 : Fin (N1 + 1), ∑ q2 : Fin (N2 + 1),
          U q1 q2 * ((lobattoMassMatrix N1 p1 q1 : ℝ) : ℂ) *
            (((lobattoPoly q2.val).eval σ : ℝ) : ℂ) := by
    have heq : (fun y1 : ℝ ↦
          (((lobattoPoly p1.val).eval y1 : ℝ) : ℂ) * lobattoExpansion2D U y1 σ) =
        fun y1 ↦ ∑ q1 : Fin (N1 + 1), ∑ q2 : Fin (N2 + 1),
          (U q1 q2 * (((lobattoPoly q2.val).eval σ : ℝ) : ℂ)) *
            (((lobattoPoly p1.val).eval y1 * (lobattoPoly q1.val).eval y1 : ℝ) : ℂ) := by
      ext y1; rw [lobattoExpansion2D_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q1 _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q2 _ ↦ ?_
      simp only [lobattoBasis2D_apply]; push_cast; ring
    rw [heq, separable_single_integral _ _ (fun _ _ ↦ by fun_prop)]
    refine Finset.sum_congr rfl fun q1 _ ↦ Finset.sum_congr rfl fun q2 _ ↦ ?_
    rw [lobattoMassMatrix_apply]; ring
  rw [hint 1, hint (-1), Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [Matrix.mul_apply, Finset.sum_mul, lobattoBoundaryProjC_def, Matrix.map_apply,
    lobattoMassMatrixC_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q1 _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q2 _ ↦ ?_
  rw [← lobattoPoly_endpoint_pair_eq_boundaryProj N2 q2 p2]; push_cast; ring

/-- Left-right tangential-stiffness boundary Galerkin identity:
$\phi_{p_1}(1)\int_{-1}^1 \phi_{p_2}'(y_2) \partial_{y_2} u(1, y_2)\,dy_2 +
\phi_{p_1}(-1)\int_{-1}^1 \phi_{p_2}'(y_2) \partial_{y_2} u(-1, y_2)\,dy_2 =
(\Lambda_1 \widehat{U} S_2)_{p_1, p_2}$. -/
theorem boundary_stiffness_fst_lobattoExpansion2D {N1 N2 : ℕ}
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (p1 : Fin (N1 + 1)) (p2 : Fin (N2 + 1)) :
    (((lobattoPoly p1.val).eval 1 : ℝ) : ℂ) *
        (∫ y2 in (-1 : ℝ)..1,
          (((lobattoPoly p2.val).derivative.eval y2 : ℝ) : ℂ) *
            deriv (fun s ↦ lobattoExpansion2D U 1 s) y2) +
      (((lobattoPoly p1.val).eval (-1) : ℝ) : ℂ) *
        (∫ y2 in (-1 : ℝ)..1,
          (((lobattoPoly p2.val).derivative.eval y2 : ℝ) : ℂ) *
            deriv (fun s ↦ lobattoExpansion2D U (-1) s) y2) =
      (lobattoBoundaryProjC N1 * U * lobattoStiffnessMatrixC N2) p1 p2 := by
  have hint (σ : ℝ) :
      (∫ y2 in (-1 : ℝ)..1,
          (((lobattoPoly p2.val).derivative.eval y2 : ℝ) : ℂ) *
            deriv (fun s ↦ lobattoExpansion2D U σ s) y2) =
        ∑ q1 : Fin (N1 + 1), ∑ q2 : Fin (N2 + 1),
          U q1 q2 * (((lobattoPoly q1.val).eval σ : ℝ) : ℂ) *
            ((lobattoStiffnessMatrix N2 q2 p2 : ℝ) : ℂ) := by
    have heq : (fun y2 : ℝ ↦
          (((lobattoPoly p2.val).derivative.eval y2 : ℝ) : ℂ) *
            deriv (fun s ↦ lobattoExpansion2D U σ s) y2) =
        fun y2 ↦ ∑ q1 : Fin (N1 + 1), ∑ q2 : Fin (N2 + 1),
          (U q1 q2 * (((lobattoPoly q1.val).eval σ : ℝ) : ℂ)) *
            (((lobattoPoly q2.val).derivative.eval y2 *
              (lobattoPoly p2.val).derivative.eval y2 : ℝ) : ℂ) := by
      ext y2; rw [deriv_lobattoExpansion2D_snd, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q1 _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q2 _ ↦ ?_
      push_cast; ring
    rw [heq, separable_single_integral _ _ (fun _ _ ↦ by fun_prop)]
    refine Finset.sum_congr rfl fun q1 _ ↦ Finset.sum_congr rfl fun q2 _ ↦ ?_
    rw [lobattoStiffnessMatrix_apply, mul_assoc]
  rw [hint 1, hint (-1), Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [Matrix.mul_apply, Finset.sum_mul, lobattoBoundaryProjC_def, Matrix.map_apply,
    lobattoStiffnessMatrixC_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q1 _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q2 _ ↦ ?_
  rw [← lobattoPoly_endpoint_pair_eq_boundaryProj N1 p1 q1]; push_cast; ring

/-- Bottom-top tangential-stiffness boundary Galerkin identity:
$\phi_{p_2}(1)\int_{-1}^1 \phi_{p_1}'(y_1) \partial_{y_1} u(y_1, 1)\,dy_1 +
\phi_{p_2}(-1)\int_{-1}^1 \phi_{p_1}'(y_1) \partial_{y_1} u(y_1, -1)\,dy_1 =
(S_1 \widehat{U} \Lambda_2)_{p_1, p_2}$. -/
theorem boundary_stiffness_snd_lobattoExpansion2D {N1 N2 : ℕ}
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (p1 : Fin (N1 + 1)) (p2 : Fin (N2 + 1)) :
    (((lobattoPoly p2.val).eval 1 : ℝ) : ℂ) *
        (∫ y1 in (-1 : ℝ)..1,
          (((lobattoPoly p1.val).derivative.eval y1 : ℝ) : ℂ) *
            deriv (fun s ↦ lobattoExpansion2D U s 1) y1) +
      (((lobattoPoly p2.val).eval (-1) : ℝ) : ℂ) *
        (∫ y1 in (-1 : ℝ)..1,
          (((lobattoPoly p1.val).derivative.eval y1 : ℝ) : ℂ) *
            deriv (fun s ↦ lobattoExpansion2D U s (-1)) y1) =
      (lobattoStiffnessMatrixC N1 * U * lobattoBoundaryProjC N2) p1 p2 := by
  have hint (σ : ℝ) :
      (∫ y1 in (-1 : ℝ)..1,
          (((lobattoPoly p1.val).derivative.eval y1 : ℝ) : ℂ) *
            deriv (fun s ↦ lobattoExpansion2D U s σ) y1) =
        ∑ q1 : Fin (N1 + 1), ∑ q2 : Fin (N2 + 1),
          U q1 q2 * ((lobattoStiffnessMatrix N1 p1 q1 : ℝ) : ℂ) *
            (((lobattoPoly q2.val).eval σ : ℝ) : ℂ) := by
    have heq : (fun y1 : ℝ ↦
          (((lobattoPoly p1.val).derivative.eval y1 : ℝ) : ℂ) *
            deriv (fun s ↦ lobattoExpansion2D U s σ) y1) =
        fun y1 ↦ ∑ q1 : Fin (N1 + 1), ∑ q2 : Fin (N2 + 1),
          (U q1 q2 * (((lobattoPoly q2.val).eval σ : ℝ) : ℂ)) *
            (((lobattoPoly p1.val).derivative.eval y1 *
              (lobattoPoly q1.val).derivative.eval y1 : ℝ) : ℂ) := by
      ext y1; rw [deriv_lobattoExpansion2D_fst, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q1 _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q2 _ ↦ ?_
      push_cast; ring
    rw [heq, separable_single_integral _ _ (fun _ _ ↦ by fun_prop)]
    refine Finset.sum_congr rfl fun q1 _ ↦ Finset.sum_congr rfl fun q2 _ ↦ ?_
    rw [lobattoStiffnessMatrix_apply]; ring
  rw [hint 1, hint (-1), Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [Matrix.mul_apply, Finset.sum_mul, lobattoBoundaryProjC_def, Matrix.map_apply,
    lobattoStiffnessMatrixC_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q1 _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q2 _ ↦ ?_
  rw [← lobattoPoly_endpoint_pair_eq_boundaryProj N2 q2 p2]; push_cast; ring

/-- Four-corner Galerkin sum identity:
$\sum_{\sigma_1, \sigma_2 \in \{-1, 1\}} \theta_{p_1, p_2}(\sigma_1, \sigma_2)\,
u(\sigma_1, \sigma_2) = (\Lambda_1 \widehat{U} \Lambda_2)_{p_1, p_2}$. -/
theorem corner_sum_lobattoExpansion2D {N1 N2 : ℕ}
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (p1 : Fin (N1 + 1)) (p2 : Fin (N2 + 1)) :
    ((lobattoBasis2D p1.val p2.val 1 1 : ℝ) : ℂ) * lobattoExpansion2D U 1 1 +
      ((lobattoBasis2D p1.val p2.val (-1) 1 : ℝ) : ℂ) * lobattoExpansion2D U (-1) 1 +
      ((lobattoBasis2D p1.val p2.val 1 (-1) : ℝ) : ℂ) * lobattoExpansion2D U 1 (-1) +
      ((lobattoBasis2D p1.val p2.val (-1) (-1) : ℝ) : ℂ) * lobattoExpansion2D U (-1) (-1) =
        (lobattoBoundaryProjC N1 * U * lobattoBoundaryProjC N2) p1 p2 := by
  simp only [lobattoExpansion2D_def, lobattoBasis2D_apply, Finset.mul_sum, Matrix.mul_apply,
    Finset.sum_mul, lobattoBoundaryProjC_def, Matrix.map_apply]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q1 _ ↦ ?_
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q2 _ ↦ ?_
  rw [← lobattoPoly_endpoint_pair_eq_boundaryProj N1 p1 q1,
    ← lobattoPoly_endpoint_pair_eq_boundaryProj N2 q2 p2]
  push_cast; ring

private lemma poly_second_deriv_ibp (P Q : ℝ[X]) :
    (∫ y in (-1 : ℝ)..1, P.derivative.derivative.eval y * Q.eval y) =
      (Q.eval 1 * P.derivative.eval 1 - Q.eval (-1) * P.derivative.eval (-1)) -
        ∫ y in (-1 : ℝ)..1, P.derivative.eval y * Q.derivative.eval y := by
  have h1 : IntervalIntegrable (fun y ↦ P.derivative.derivative.eval y * Q.eval y)
      volume (-1) 1 := (by fun_prop : Continuous fun y : ℝ ↦ _).intervalIntegrable (-1) 1
  have h2 : IntervalIntegrable (fun y ↦ P.derivative.eval y * Q.derivative.eval y)
      volume (-1) 1 := (by fun_prop : Continuous fun y : ℝ ↦ _).intervalIntegrable (-1) 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1 : ℝ)) (b := 1)
    (f := fun y ↦ P.derivative.eval y * Q.eval y)
    (f' := fun y ↦
      P.derivative.derivative.eval y * Q.eval y + P.derivative.eval y * Q.derivative.eval y)
    (fun y _ ↦ (P.derivative.hasDerivAt y).mul (Q.hasDerivAt y)) (h1.add h2)
  rw [intervalIntegral.integral_add h1 h2] at hftc; linarith

/-- Spatial integration-by-parts identity in $y_1$ for `lobattoExpansion2D`:
$J_1^{-2}(\partial_{y_1}^2 u, \theta_{p_1, p_2}) =
-J_1^{-2}(\partial_{y_1} u, \phi_{p_1}'\phi_{p_2}) + \mathcal{I}_1$. -/
theorem integral_second_deriv_fst_lobattoExpansion2D {N1 N2 : ℕ} (J1 : ℝ)
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (p1 : Fin (N1 + 1)) (p2 : Fin (N2 + 1)) :
    ((J1 ^ (-2 : ℤ) : ℝ) : ℂ) *
        (∫ y1 in (-1 : ℝ)..1, ∫ y2 in (-1 : ℝ)..1,
          deriv (fun r ↦ deriv (fun s ↦ lobattoExpansion2D U s y2) r) y1 *
            ((lobattoBasis2D p1.val p2.val y1 y2 : ℝ) : ℂ)) =
      -((J1 ^ (-2 : ℤ) : ℝ) : ℂ) *
          (∫ y1 in (-1 : ℝ)..1, ∫ y2 in (-1 : ℝ)..1,
            deriv (fun s ↦ lobattoExpansion2D U s y2) y1 *
              (((lobattoPoly p1.val).derivative.eval y1 *
                (lobattoPoly p2.val).eval y2 : ℝ) : ℂ)) +
        lobattoBoundaryIntegral1 J1 p1.val p2.val (lobattoExpansion2D U) := by
  have hd2 (y1 y2 : ℝ) :
      deriv (fun r ↦ deriv (fun s ↦ lobattoExpansion2D U s y2) r) y1 *
          ((lobattoBasis2D p1.val p2.val y1 y2 : ℝ) : ℂ) =
        ∑ q1 : Fin (N1 + 1), ∑ q2 : Fin (N2 + 1),
          U q1 q2 *
            (((lobattoPoly q1.val).derivative.derivative.eval y1 *
              (lobattoPoly p1.val).eval y1 : ℝ) : ℂ) *
            (((lobattoPoly q2.val).eval y2 * (lobattoPoly p2.val).eval y2 : ℝ) : ℂ) := by
    rw [(hasDerivAt_deriv_lobattoExpansion2D_fst U y1 y2).deriv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q1 _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q2 _ ↦ ?_
    simp only [lobattoBasis2D_apply]; push_cast; ring
  have hd1 (y1 y2 : ℝ) :
      deriv (fun s ↦ lobattoExpansion2D U s y2) y1 *
          (((lobattoPoly p1.val).derivative.eval y1 * (lobattoPoly p2.val).eval y2 : ℝ) : ℂ) =
        ∑ q1 : Fin (N1 + 1), ∑ q2 : Fin (N2 + 1),
          U q1 q2 *
            (((lobattoPoly q1.val).derivative.eval y1 *
              (lobattoPoly p1.val).derivative.eval y1 : ℝ) : ℂ) *
            (((lobattoPoly q2.val).eval y2 * (lobattoPoly p2.val).eval y2 : ℝ) : ℂ) := by
    rw [deriv_lobattoExpansion2D_fst, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q1 _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q2 _ ↦ ?_
    push_cast; ring
  have hbd :
      (∫ y2 in (-1 : ℝ)..1,
          (((lobattoBasis2D p1.val p2.val 1 y2 : ℝ) : ℂ) *
              deriv (fun s ↦ lobattoExpansion2D U s y2) 1 -
            ((lobattoBasis2D p1.val p2.val (-1) y2 : ℝ) : ℂ) *
              deriv (fun s ↦ lobattoExpansion2D U s y2) (-1))) =
        ∑ q1 : Fin (N1 + 1), ∑ q2 : Fin (N2 + 1),
          U q1 q2 *
            (((lobattoPoly p1.val).eval 1 * (lobattoPoly q1.val).derivative.eval 1 -
              (lobattoPoly p1.val).eval (-1) *
                (lobattoPoly q1.val).derivative.eval (-1) : ℝ) : ℂ) *
            ((∫ y2 in (-1 : ℝ)..1,
              (lobattoPoly q2.val).eval y2 * (lobattoPoly p2.val).eval y2 : ℝ) : ℂ) := by
    have hb_eq : (fun y2 : ℝ ↦
          (((lobattoBasis2D p1.val p2.val 1 y2 : ℝ) : ℂ) *
              deriv (fun s ↦ lobattoExpansion2D U s y2) 1 -
            ((lobattoBasis2D p1.val p2.val (-1) y2 : ℝ) : ℂ) *
              deriv (fun s ↦ lobattoExpansion2D U s y2) (-1))) =
        fun y2 ↦ ∑ q1 : Fin (N1 + 1), ∑ q2 : Fin (N2 + 1),
          (U q1 q2 *
            (((lobattoPoly p1.val).eval 1 * (lobattoPoly q1.val).derivative.eval 1 -
              (lobattoPoly p1.val).eval (-1) *
                (lobattoPoly q1.val).derivative.eval (-1) : ℝ) : ℂ)) *
            (((lobattoPoly q2.val).eval y2 * (lobattoPoly p2.val).eval y2 : ℝ) : ℂ) := by
      ext y2
      rw [deriv_lobattoExpansion2D_fst, deriv_lobattoExpansion2D_fst, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q1 _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q2 _ ↦ ?_
      simp only [lobattoBasis2D_apply]; push_cast; ring
    rw [hb_eq, separable_single_integral _ _ (fun _ _ ↦ by fun_prop)]
  simp_rw [hd2, hd1]
  rw [separable_double_integral U _ _ (fun _ ↦ by fun_prop) (fun _ ↦ by fun_prop),
    separable_double_integral U _ _ (fun _ ↦ by fun_prop) (fun _ ↦ by fun_prop),
    lobattoBoundaryIntegral1_def, hbd]
  simp_rw [poly_second_deriv_ibp]
  rw [← sub_eq_iff_eq_add', neg_mul, sub_neg_eq_add, ← mul_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q1 _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q2 _ ↦ ?_
  push_cast; ring

/-- Spatial integration-by-parts identity in $y_2$ for `lobattoExpansion2D`:
$J_2^{-2}(\partial_{y_2}^2 u, \theta_{p_1, p_2}) =
-J_2^{-2}(\partial_{y_2} u, \phi_{p_1}\phi_{p_2}') + \mathcal{I}_2$. -/
theorem integral_second_deriv_snd_lobattoExpansion2D {N1 N2 : ℕ} (J2 : ℝ)
    (U : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (p1 : Fin (N1 + 1)) (p2 : Fin (N2 + 1)) :
    ((J2 ^ (-2 : ℤ) : ℝ) : ℂ) *
        (∫ y1 in (-1 : ℝ)..1, ∫ y2 in (-1 : ℝ)..1,
          deriv (fun r ↦ deriv (fun s ↦ lobattoExpansion2D U y1 s) r) y2 *
            ((lobattoBasis2D p1.val p2.val y1 y2 : ℝ) : ℂ)) =
      -((J2 ^ (-2 : ℤ) : ℝ) : ℂ) *
          (∫ y1 in (-1 : ℝ)..1, ∫ y2 in (-1 : ℝ)..1,
            deriv (fun s ↦ lobattoExpansion2D U y1 s) y2 *
              (((lobattoPoly p1.val).eval y1 *
                (lobattoPoly p2.val).derivative.eval y2 : ℝ) : ℂ)) +
        lobattoBoundaryIntegral2 J2 p1.val p2.val (lobattoExpansion2D U) := by
  have hd2 (y1 y2 : ℝ) :
      deriv (fun r ↦ deriv (fun s ↦ lobattoExpansion2D U y1 s) r) y2 *
          ((lobattoBasis2D p1.val p2.val y1 y2 : ℝ) : ℂ) =
        ∑ q1 : Fin (N1 + 1), ∑ q2 : Fin (N2 + 1),
          U q1 q2 *
            (((lobattoPoly q1.val).eval y1 * (lobattoPoly p1.val).eval y1 : ℝ) : ℂ) *
            (((lobattoPoly q2.val).derivative.derivative.eval y2 *
              (lobattoPoly p2.val).eval y2 : ℝ) : ℂ) := by
    rw [(hasDerivAt_deriv_lobattoExpansion2D_snd U y1 y2).deriv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q1 _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q2 _ ↦ ?_
    simp only [lobattoBasis2D_apply]; push_cast; ring
  have hd1 (y1 y2 : ℝ) :
      deriv (fun s ↦ lobattoExpansion2D U y1 s) y2 *
          (((lobattoPoly p1.val).eval y1 * (lobattoPoly p2.val).derivative.eval y2 : ℝ) : ℂ) =
        ∑ q1 : Fin (N1 + 1), ∑ q2 : Fin (N2 + 1),
          U q1 q2 *
            (((lobattoPoly q1.val).eval y1 * (lobattoPoly p1.val).eval y1 : ℝ) : ℂ) *
            (((lobattoPoly q2.val).derivative.eval y2 *
              (lobattoPoly p2.val).derivative.eval y2 : ℝ) : ℂ) := by
    rw [deriv_lobattoExpansion2D_snd, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q1 _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q2 _ ↦ ?_
    push_cast; ring
  have hbd :
      (∫ y1 in (-1 : ℝ)..1,
          (((lobattoBasis2D p1.val p2.val y1 1 : ℝ) : ℂ) *
              deriv (fun s ↦ lobattoExpansion2D U y1 s) 1 -
            ((lobattoBasis2D p1.val p2.val y1 (-1) : ℝ) : ℂ) *
              deriv (fun s ↦ lobattoExpansion2D U y1 s) (-1))) =
        ∑ q1 : Fin (N1 + 1), ∑ q2 : Fin (N2 + 1),
          U q1 q2 *
            ((∫ y1 in (-1 : ℝ)..1,
              (lobattoPoly q1.val).eval y1 * (lobattoPoly p1.val).eval y1 : ℝ) : ℂ) *
            (((lobattoPoly p2.val).eval 1 * (lobattoPoly q2.val).derivative.eval 1 -
              (lobattoPoly p2.val).eval (-1) *
                (lobattoPoly q2.val).derivative.eval (-1) : ℝ) : ℂ) := by
    have hb_eq : (fun y1 : ℝ ↦
          (((lobattoBasis2D p1.val p2.val y1 1 : ℝ) : ℂ) *
              deriv (fun s ↦ lobattoExpansion2D U y1 s) 1 -
            ((lobattoBasis2D p1.val p2.val y1 (-1) : ℝ) : ℂ) *
              deriv (fun s ↦ lobattoExpansion2D U y1 s) (-1))) =
        fun y1 ↦ ∑ q1 : Fin (N1 + 1), ∑ q2 : Fin (N2 + 1),
          (U q1 q2 *
            (((lobattoPoly p2.val).eval 1 * (lobattoPoly q2.val).derivative.eval 1 -
              (lobattoPoly p2.val).eval (-1) *
                (lobattoPoly q2.val).derivative.eval (-1) : ℝ) : ℂ)) *
            (((lobattoPoly q1.val).eval y1 * (lobattoPoly p1.val).eval y1 : ℝ) : ℂ) := by
      ext y1
      rw [deriv_lobattoExpansion2D_snd, deriv_lobattoExpansion2D_snd, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q1 _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q2 _ ↦ ?_
      simp only [lobattoBasis2D_apply]; push_cast; ring
    rw [hb_eq, separable_single_integral _ _ (fun _ _ ↦ by fun_prop)]
    refine Finset.sum_congr rfl fun q1 _ ↦ Finset.sum_congr rfl fun q2 _ ↦ ?_; ring
  simp_rw [hd2, hd1]
  rw [separable_double_integral U _ _ (fun _ ↦ by fun_prop) (fun _ ↦ by fun_prop),
    separable_double_integral U _ _ (fun _ ↦ by fun_prop) (fun _ ↦ by fun_prop),
    lobattoBoundaryIntegral2_def, hbd]
  simp_rw [poly_second_deriv_ibp]
  rw [← sub_eq_iff_eq_add', neg_mul, sub_neg_eq_add, ← mul_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q1 _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q2 _ ↦ ?_
  push_cast; ring

/-- Time derivative of `lobattoExpansion2D (U τ) y1 y2` for an entrywise differentiable
coefficient trajectory `U : ℝ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ`. -/
theorem hasDerivAt_lobattoExpansion2D_time {N1 N2 : ℕ}
    {U : ℝ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ}
    {U' : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ} {t : ℝ}
    (hU : ∀ q1 q2, HasDerivAt (fun τ ↦ U τ q1 q2) (U' q1 q2) t) (y1 y2 : ℝ) :
    HasDerivAt (fun τ ↦ lobattoExpansion2D (U τ) y1 y2) (lobattoExpansion2D U' y1 y2) t := by
  simp only [lobattoExpansion2D_def]
  exact HasDerivAt.fun_sum fun q1 _ ↦ HasDerivAt.fun_sum fun q2 _ ↦ (hU q1 q2).mul_const _

/-- Complete 2D Lobatto-Galerkin variational identity on $(-1, 1)^2$ combining temporal
differentiation under the integral sign, spatial integration by parts in $y_1$ and $y_2$, and
matrix evaluation via `lobattoMassMatrixC` and `lobattoStiffnessMatrixC`. -/
theorem variational_form_2d_lobattoExpansion2D {N1 N2 : ℕ} (J1 J2 : ℝ)
    {U : ℝ → Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ}
    {U' : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ} {t : ℝ}
    (hU : ∀ q1 q2, HasDerivAt (fun τ ↦ U τ q1 q2) (U' q1 q2) t)
    (p1 : Fin (N1 + 1)) (p2 : Fin (N2 + 1)) :
    (∫ y1 in (-1 : ℝ)..1, ∫ y2 in (-1 : ℝ)..1,
        (Complex.I * deriv (fun τ ↦ lobattoExpansion2D (U τ) y1 y2) t) *
          ((lobattoBasis2D p1.val p2.val y1 y2 : ℝ) : ℂ)) +
      ((J1 ^ (-2 : ℤ) : ℝ) : ℂ) *
        (∫ y1 in (-1 : ℝ)..1, ∫ y2 in (-1 : ℝ)..1,
          deriv (fun r ↦ deriv (fun s ↦ lobattoExpansion2D (U t) s y2) r) y1 *
            ((lobattoBasis2D p1.val p2.val y1 y2 : ℝ) : ℂ)) +
      ((J2 ^ (-2 : ℤ) : ℝ) : ℂ) *
        (∫ y1 in (-1 : ℝ)..1, ∫ y2 in (-1 : ℝ)..1,
          deriv (fun r ↦ deriv (fun s ↦ lobattoExpansion2D (U t) y1 s) r) y2 *
            ((lobattoBasis2D p1.val p2.val y1 y2 : ℝ) : ℂ)) =
      Complex.I * (lobattoMassMatrixC N1 * U' * lobattoMassMatrixC N2) p1 p2 -
        ((J1 ^ (-2 : ℤ) : ℝ) : ℂ) *
          (lobattoStiffnessMatrixC N1 * U t * lobattoMassMatrixC N2) p1 p2 -
        ((J2 ^ (-2 : ℤ) : ℝ) : ℂ) *
          (lobattoMassMatrixC N1 * U t * lobattoStiffnessMatrixC N2) p1 p2 +
        lobattoBoundaryIntegral1 J1 p1.val p2.val (lobattoExpansion2D (U t)) +
        lobattoBoundaryIntegral2 J2 p1.val p2.val (lobattoExpansion2D (U t)) := by
  have htime :
      (∫ y1 in (-1 : ℝ)..1, ∫ y2 in (-1 : ℝ)..1,
          (Complex.I * deriv (fun τ ↦ lobattoExpansion2D (U τ) y1 y2) t) *
            ((lobattoBasis2D p1.val p2.val y1 y2 : ℝ) : ℂ)) =
        Complex.I * (lobattoMassMatrixC N1 * U' * lobattoMassMatrixC N2) p1 p2 := by
    have heq (y1 : ℝ) :
        (∫ y2 in (-1 : ℝ)..1,
            (Complex.I * deriv (fun τ ↦ lobattoExpansion2D (U τ) y1 y2) t) *
              ((lobattoBasis2D p1.val p2.val y1 y2 : ℝ) : ℂ)) =
          Complex.I * ∫ y2 in (-1 : ℝ)..1,
            lobattoExpansion2D U' y1 y2 * ((lobattoBasis2D p1.val p2.val y1 y2 : ℝ) : ℂ) := by
      have hcongr : (fun y2 : ℝ ↦
            (Complex.I * deriv (fun τ ↦ lobattoExpansion2D (U τ) y1 y2) t) *
              ((lobattoBasis2D p1.val p2.val y1 y2 : ℝ) : ℂ)) =
          fun y2 ↦ Complex.I *
            (lobattoExpansion2D U' y1 y2 * ((lobattoBasis2D p1.val p2.val y1 y2 : ℝ) : ℂ)) := by
        ext y2; rw [(hasDerivAt_lobattoExpansion2D_time hU y1 y2).deriv, mul_assoc]
      rw [hcongr, intervalIntegral.integral_const_mul]
    simp_rw [heq, intervalIntegral.integral_const_mul, integral_lobattoExpansion2D_mul_basis]
  rw [htime, integral_second_deriv_fst_lobattoExpansion2D,
    integral_second_deriv_snd_lobattoExpansion2D,
    integral_deriv_fst_lobattoExpansion2D_mul,
    integral_deriv_snd_lobattoExpansion2D_mul]
  ring

/-! ### 7. 1D Lobatto Expansion and Variational Integration by Parts -/

/-- 1D Lobatto spectral expansion $\varphi_N(y) = \sum_{q=0}^N c_q \phi_q(y)$ on $[-1, 1]$. -/
def lobattoExpansion1D {N : ℕ} (c : Fin (N + 1) → ℂ) (y : ℝ) : ℂ :=
  ∑ q : Fin (N + 1), c q * (((lobattoPoly q.val).eval y : ℝ) : ℂ)

/-- Definitional unfolding of `lobattoExpansion1D`. -/
theorem lobattoExpansion1D_def {N : ℕ} (c : Fin (N + 1) → ℂ) (y : ℝ) :
    lobattoExpansion1D c y =
      ∑ q : Fin (N + 1), c q * (((lobattoPoly q.val).eval y : ℝ) : ℂ) := rfl

/-- Left-endpoint evaluation $\varphi_N(-1) = c_0$ of `lobattoExpansion1D`. -/
@[simp]
theorem lobattoExpansion1D_neg_one {N : ℕ} (c : Fin (N + 1) → ℂ) :
    lobattoExpansion1D c (-1) = c 0 := by
  rw [lobattoExpansion1D_def, Finset.sum_eq_single 0]
  · simp
  · intro q _ hq
    have hq0 : q.val ≠ 0 := fun h ↦ hq (Fin.ext h)
    simp [hq0]
  · intro h0; exact absurd (Finset.mem_univ _) h0

/-- Right-endpoint evaluation $\varphi_N(1) = c_1$ of `lobattoExpansion1D` for $N \ge 1$. -/
theorem lobattoExpansion1D_one {N : ℕ} (hN : 1 ≤ N) (c : Fin (N + 1) → ℂ) :
    lobattoExpansion1D c 1 = c ⟨1, by omega⟩ := by
  rw [lobattoExpansion1D_def, Finset.sum_eq_single ⟨1, by omega⟩]
  · simp
  · intro q _ hq
    have hq1 : q.val ≠ 1 := fun h ↦ hq (Fin.ext h)
    simp [hq1]
  · intro h1; exact absurd (Finset.mem_univ _) h1

/-- First spatial derivative $\partial_y \varphi_N$ of `lobattoExpansion1D`. -/
theorem hasDerivAt_lobattoExpansion1D {N : ℕ} (v : Fin (N + 1) → ℂ) (y : ℝ) :
    HasDerivAt (lobattoExpansion1D v)
      (∑ q : Fin (N + 1), v q * (((lobattoPoly q.val).derivative.eval y : ℝ) : ℂ)) y :=
  HasDerivAt.fun_sum fun q _ ↦ hasDerivAt_const_mul_poly_eval (v q) (lobattoPoly q.val) y

/-- Closed form for `deriv (lobattoExpansion1D v) y`. -/
theorem deriv_lobattoExpansion1D {N : ℕ} (v : Fin (N + 1) → ℂ) (y : ℝ) :
    deriv (lobattoExpansion1D v) y =
      ∑ q : Fin (N + 1), v q * (((lobattoPoly q.val).derivative.eval y : ℝ) : ℂ) :=
  (hasDerivAt_lobattoExpansion1D v y).deriv

/-- Second spatial derivative $\partial_y^2 \varphi_N$ of `lobattoExpansion1D`. -/
theorem hasDerivAt_deriv_lobattoExpansion1D {N : ℕ} (v : Fin (N + 1) → ℂ) (y : ℝ) :
    HasDerivAt (fun r ↦ deriv (lobattoExpansion1D v) r)
      (∑ q : Fin (N + 1), v q *
        (((lobattoPoly q.val).derivative.derivative.eval y : ℝ) : ℂ)) y := by
  have heq : (fun r ↦ deriv (lobattoExpansion1D v) r) =
      fun r ↦ ∑ q : Fin (N + 1), v q * (((lobattoPoly q.val).derivative.eval r : ℝ) : ℂ) :=
    funext (deriv_lobattoExpansion1D v)
  rw [heq]
  exact HasDerivAt.fun_sum fun q _ ↦
    hasDerivAt_const_mul_poly_eval (v q) (lobattoPoly q.val).derivative y

/-- Time derivative of `lobattoExpansion1D (c τ) y` for a differentiable coefficient vector
trajectory. -/
theorem hasDerivAt_lobattoExpansion1D_time {N : ℕ}
    {c : ℝ → Fin (N + 1) → ℂ} {c' : Fin (N + 1) → ℂ} {t : ℝ}
    (hc : ∀ q, HasDerivAt (fun τ ↦ c τ q) (c' q) t) (y : ℝ) :
    HasDerivAt (fun τ ↦ lobattoExpansion1D (c τ) y) (lobattoExpansion1D c' y) t :=
  HasDerivAt.fun_sum fun q _ ↦ (hc q).mul_const _

private lemma integral_finsetSum_const_mul_ofReal {N : ℕ}
    (v : Fin (N + 1) → ℂ) (f : Fin (N + 1) → ℝ → ℝ) (hf : ∀ q, Continuous (f q)) :
    (∫ y in (-1 : ℝ)..1, ∑ q : Fin (N + 1), v q * ((f q y : ℝ) : ℂ)) =
      ∑ q : Fin (N + 1), v q * ((∫ y in (-1 : ℝ)..1, f q y : ℝ) : ℂ) := by
  have hint : ∀ q ∈ (Finset.univ : Finset (Fin (N + 1))),
      IntervalIntegrable (fun y : ℝ ↦ v q * ((f q y : ℝ) : ℂ)) volume (-1) 1 :=
    fun q _ ↦ (continuous_const.mul (Complex.continuous_ofReal.comp (hf q))).intervalIntegrable
      (-1) 1
  rw [intervalIntegral.integral_finsetSum hint]
  exact Finset.sum_congr rfl fun q _ ↦ integral_const_mul_ofReal (v q) (f q)

/-- 1D Galerkin mass identity:
$\int_{-1}^1 \varphi_N(y)\,\phi_p(y)\,dy = (M_N v)_p$. -/
theorem integral_lobattoExpansion1D_mul_basis {N : ℕ}
    (v : Fin (N + 1) → ℂ) (p : Fin (N + 1)) :
    (∫ y in (-1 : ℝ)..1, lobattoExpansion1D v y * (((lobattoPoly p.val).eval y : ℝ) : ℂ)) =
      (lobattoMassMatrixC N *ᵥ v) p := by
  have heq : (fun y : ℝ ↦ lobattoExpansion1D v y * (((lobattoPoly p.val).eval y : ℝ) : ℂ)) =
      fun y ↦ ∑ q : Fin (N + 1),
        v q * (((lobattoPoly p.val).eval y * (lobattoPoly q.val).eval y : ℝ) : ℂ) := by
    ext y; rw [lobattoExpansion1D_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ by push_cast; ring
  rw [heq, integral_finsetSum_const_mul_ofReal v _ (fun _ ↦ by fun_prop)]
  simp only [Matrix.mulVec, dotProduct, lobattoMassMatrixC_apply, lobattoMassMatrix_apply]
  exact Finset.sum_congr rfl fun q _ ↦ mul_comm _ _

/-- 1D Galerkin stiffness identity:
$\int_{-1}^1 \partial_y \varphi_N(y)\,\phi_p'(y)\,dy = (S_N v)_p$. -/
theorem integral_deriv_lobattoExpansion1D_mul {N : ℕ}
    (v : Fin (N + 1) → ℂ) (p : Fin (N + 1)) :
    (∫ y in (-1 : ℝ)..1, deriv (lobattoExpansion1D v) y *
        (((lobattoPoly p.val).derivative.eval y : ℝ) : ℂ)) =
      (lobattoStiffnessMatrixC N *ᵥ v) p := by
  have heq : (fun y : ℝ ↦ deriv (lobattoExpansion1D v) y *
        (((lobattoPoly p.val).derivative.eval y : ℝ) : ℂ)) =
      fun y ↦ ∑ q : Fin (N + 1),
        v q * (((lobattoPoly p.val).derivative.eval y *
          (lobattoPoly q.val).derivative.eval y : ℝ) : ℂ) := by
    ext y; rw [deriv_lobattoExpansion1D, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ by push_cast; ring
  rw [heq, integral_finsetSum_const_mul_ofReal v _ (fun _ ↦ by fun_prop)]
  simp only [Matrix.mulVec, dotProduct, lobattoStiffnessMatrixC_apply, lobattoStiffnessMatrix_apply]
  exact Finset.sum_congr rfl fun q _ ↦ mul_comm _ _

/-- 1D endpoint pairing sum identity:
$\phi_p(1)\varphi_N(1) + \phi_p(-1)\varphi_N(-1) = (\Lambda_N v)_p$. -/
theorem endpoint_sum_lobattoExpansion1D {N : ℕ}
    (v : Fin (N + 1) → ℂ) (p : Fin (N + 1)) :
    (((lobattoPoly p.val).eval 1 : ℝ) : ℂ) * lobattoExpansion1D v 1 +
      (((lobattoPoly p.val).eval (-1) : ℝ) : ℂ) * lobattoExpansion1D v (-1) =
        (lobattoBoundaryProjC N *ᵥ v) p := by
  simp only [lobattoExpansion1D_def, Finset.mul_sum, ← Finset.sum_add_distrib,
    Matrix.mulVec, dotProduct, lobattoBoundaryProjC_def, Matrix.map_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← lobattoPoly_endpoint_pair_eq_boundaryProj N p q]; push_cast; ring

/-- Complete 1D Lobatto-Galerkin variational integration-by-parts identity on $(-1, 1)$ for the
auxiliary initial-boundary value problems:
$(i\partial_\tau \varphi + J^{-2}\partial_y^2 \varphi, \phi_p)_{(-1,1)} =
i(M_N c')_p - J^{-2}(S_N c(t))_p + J^{-2}\bigl(\phi_p(1)\partial_y\varphi(1) -
\phi_p(-1)\partial_y\varphi(-1)\bigr)$. -/
theorem variational_form_1d_lobattoExpansion1D {N : ℕ} (J : ℝ)
    {c : ℝ → Fin (N + 1) → ℂ} {c' : Fin (N + 1) → ℂ} {t : ℝ}
    (hc : ∀ q, HasDerivAt (fun τ ↦ c τ q) (c' q) t)
    (p : Fin (N + 1)) :
    (∫ y in (-1 : ℝ)..1,
        (Complex.I * deriv (fun τ ↦ lobattoExpansion1D (c τ) y) t +
          ((J ^ (-2 : ℤ) : ℝ) : ℂ) *
            deriv (fun r ↦ deriv (lobattoExpansion1D (c t)) r) y) *
          (((lobattoPoly p.val).eval y : ℝ) : ℂ)) =
      Complex.I * (lobattoMassMatrixC N *ᵥ c') p -
        ((J ^ (-2 : ℤ) : ℝ) : ℂ) * (lobattoStiffnessMatrixC N *ᵥ c t) p +
        ((J ^ (-2 : ℤ) : ℝ) : ℂ) *
          ((((lobattoPoly p.val).eval 1 : ℝ) : ℂ) * deriv (lobattoExpansion1D (c t)) 1 -
            (((lobattoPoly p.val).eval (-1) : ℝ) : ℂ) *
              deriv (lobattoExpansion1D (c t)) (-1)) := by
  have heq : (fun y : ℝ ↦
        (Complex.I * deriv (fun τ ↦ lobattoExpansion1D (c τ) y) t +
          ((J ^ (-2 : ℤ) : ℝ) : ℂ) *
            deriv (fun r ↦ deriv (lobattoExpansion1D (c t)) r) y) *
          (((lobattoPoly p.val).eval y : ℝ) : ℂ)) =
      fun y ↦ Complex.I * (lobattoExpansion1D c' y * (((lobattoPoly p.val).eval y : ℝ) : ℂ)) +
        ((J ^ (-2 : ℤ) : ℝ) : ℂ) *
          ∑ q : Fin (N + 1), c t q *
            (((lobattoPoly q.val).derivative.derivative.eval y *
              (lobattoPoly p.val).eval y : ℝ) : ℂ) := by
    ext y
    rw [(hasDerivAt_lobattoExpansion1D_time hc y).deriv,
      (hasDerivAt_deriv_lobattoExpansion1D (c t) y).deriv, add_mul, mul_assoc, mul_assoc,
      Finset.sum_mul]
    congr 2
    exact Finset.sum_congr rfl fun q _ ↦ by push_cast; ring
  have hint1 : IntervalIntegrable
      (fun y : ℝ ↦ Complex.I *
        (lobattoExpansion1D c' y * (((lobattoPoly p.val).eval y : ℝ) : ℂ)))
      volume (-1) 1 := by
    unfold lobattoExpansion1D
    exact (by fun_prop : Continuous fun y : ℝ ↦ _).intervalIntegrable _ _
  have hint2 : IntervalIntegrable
      (fun y : ℝ ↦ ((J ^ (-2 : ℤ) : ℝ) : ℂ) *
        ∑ q : Fin (N + 1), c t q *
          (((lobattoPoly q.val).derivative.derivative.eval y *
            (lobattoPoly p.val).eval y : ℝ) : ℂ))
      volume (-1) 1 :=
    (continuous_const.mul (continuous_finsetSum _ fun q _ ↦
      continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop)))).intervalIntegrable _ _
  rw [intervalIntegral.integral_congr fun y _ ↦ congrFun heq y,
    intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_const_mul, integral_lobattoExpansion1D_mul_basis,
    intervalIntegral.integral_const_mul,
    integral_finsetSum_const_mul_ofReal (c t) _ (fun _ ↦ by fun_prop)]
  simp_rw [poly_second_deriv_ibp]
  simp only [Matrix.mulVec, dotProduct, lobattoStiffnessMatrixC_apply, lobattoStiffnessMatrix_apply,
    deriv_lobattoExpansion1D, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [show (∫ y in (-1 : ℝ)..1,
        (lobattoPoly p.val).derivative.eval y * (lobattoPoly q.val).derivative.eval y) =
      ∫ y in (-1 : ℝ)..1,
        (lobattoPoly q.val).derivative.eval y * (lobattoPoly p.val).derivative.eval y from by
    refine intervalIntegral.integral_congr fun y _ ↦ mul_comm _ _]
  push_cast; ring

end Papers.arxiv_2405_16291
