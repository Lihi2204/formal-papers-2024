module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge A. C. Huarcaya, Joe Palacios, "On
   polynomial automorphisms of Nagata type", arXiv:2401.12523, https://arxiv.org/abs/2401.12523.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12523.NagataMap
public import TauCeti.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Linear PDE Characterization of Nagata Polynomial Automorphisms

This module formalizes the linear partial differential equation characterization of Nagata
polynomial automorphisms over a field `F` of characteristic zero: homogeneity reduction for linear
first-order PDEs, the `X 2`-polynomial decomposition and differential recurrence on homogeneous
solutions, the general solution theorem `nagataPDEOp φ = 0 ↔ φ = p(X 0 * X 2 + X 1 ^ 2, X 2)`, the
parity structure of homogeneous solutions, and the equivalence between a nonzero constant Jacobian
determinant and polynomial invertibility (an instance of the Jacobian conjecture). All results are
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_12523.nagataPDEOp`,
  `Papers.arxiv_2401_12523.nagataPDEOp_def`,
  `Papers.arxiv_2401_12523.nagataPDEOp_add`,
  `Papers.arxiv_2401_12523.nagataPDEOp_sub`,
  `Papers.arxiv_2401_12523.nagataPDEOp_smul`,
  `Papers.arxiv_2401_12523.nagataPDEOp_mul`,
  `Papers.arxiv_2401_12523.nagataPDEOp_classicalNagataPhi`,
  `Papers.arxiv_2401_12523.nagataPDEOp_aeval_eq_zero`: the Nagata linear PDE operator
  `-2 * X 1 * pderiv 0 φ + X 2 * pderiv 1 φ` and its derivation properties.
- `Papers.arxiv_2401_12523.homogeneousComponent_eq_zero_of_pde`,
  `Papers.arxiv_2401_12523.nagataPDEOp_homogeneousComponent_eq_zero`: preservation of linear PDE
  solutions under homogeneous component projection.
- `Papers.arxiv_2401_12523.splitZEquiv`,
  `Papers.arxiv_2401_12523.isHomogeneous_coeff_splitZEquiv`,
  `Papers.arxiv_2401_12523.dpch_decomposition`,
  `Papers.arxiv_2401_12523.coeff_splitZEquiv_of_nagataPDEOp_eq_zero`: `X 2`-polynomial
  splitting of `MvPolynomial (Fin 3) R`, homogeneous `X 2`-decomposition, and coefficient
  differential recurrence.
- `Papers.arxiv_2401_12523.nagataPDEOp_eq_zero_iff_exists_aeval`: general polynomial solution
  characterization `nagataPDEOp φ = 0 ↔ ∃ p, φ = MvPolynomial.aeval ![X 0 * X 2 + X 1 ^ 2, X 2] p`.
- `Papers.arxiv_2401_12523.pr1_even`, `Papers.arxiv_2401_12523.pr1_odd`: even- and odd-degree
  structural decompositions of homogeneous solutions.
- `Papers.arxiv_2401_12523.exists_ne_zero_det_jacobianMatrix_nagataMap_iff_hasPolyInverse`,
  `Papers.arxiv_2401_12523.exists_aeval_and_isPolyInverse_of_det_jacobianMatrix`,
  `Papers.arxiv_2401_12523.exists_aeval_and_isPolyInverse_of_hasPolyInverse`,
  `Papers.arxiv_2401_12523.hasPolyInverse_nagataMap_iff_exists_algEquiv`,
  `Papers.arxiv_2401_12523.exists_ne_zero_det_jacobianMatrix_nagataMap_iff_exists_algEquiv`:
  Jacobian determinant characterization of Nagata polynomial automorphisms, explicit parameter and
  inverse form, and algebra automorphism equivalence.

## Source correspondence

- `article.tex` (Sections 3 and 4):
  - Equation `\eqref{eq1}`: `nagataPDEOp`, `nagataPDEOp_def`, `nagataPDEOp_add`,
    `nagataPDEOp_sub`, `nagataPDEOp_smul`, `nagataPDEOp_mul`, `nagataPDEOp_classicalNagataPhi`,
    `nagataPDEOp_aeval_eq_zero`.
  - Lemma 3 (`\label{lemahom}`, `\eqref{eq111}`): `homogeneousComponent_eq_zero_of_pde`,
    `nagataPDEOp_homogeneousComponent_eq_zero`.
  - Equation `\eqref{dpch}`: `splitZEquiv`, `isHomogeneous_coeff_splitZEquiv`,
    `dpch_decomposition`.
  - Lemma 4: `coeff_splitZEquiv_of_nagataPDEOp_eq_zero`.
  - Theorem 1: `nagataPDEOp_eq_zero_iff_exists_aeval`.
  - Proposition 4: `pr1_even`, `pr1_odd`.
  - Corollary 3:
    `exists_ne_zero_det_jacobianMatrix_nagataMap_iff_hasPolyInverse`,
    `exists_aeval_and_isPolyInverse_of_det_jacobianMatrix`,
    `exists_aeval_and_isPolyInverse_of_hasPolyInverse`,
    `hasPolyInverse_nagataMap_iff_exists_algEquiv`,
    `exists_ne_zero_det_jacobianMatrix_nagataMap_iff_exists_algEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_12523

open MvPolynomial

section NagataPDEOperator

/-- The linear partial differential operator `-2 * X 1 * pderiv 0 φ + X 2 * pderiv 1 φ` on
`MvPolynomial (Fin 3) R`. -/
@[expose]
noncomputable def nagataPDEOp {R : Type*} [CommRing R] (φ : MvPolynomial (Fin 3) R) :
    MvPolynomial (Fin 3) R :=
  -2 * X 1 * MvPolynomial.pderiv 0 φ + X 2 * MvPolynomial.pderiv 1 φ

/-- Definitional expansion of `nagataPDEOp`. -/
theorem nagataPDEOp_def {R : Type*} [CommRing R] (φ : MvPolynomial (Fin 3) R) :
    nagataPDEOp φ = -2 * X 1 * MvPolynomial.pderiv 0 φ + X 2 * MvPolynomial.pderiv 1 φ :=
  rfl

/-- `nagataPDEOp` vanishes at `0`. -/
@[simp]
theorem nagataPDEOp_zero {R : Type*} [CommRing R] :
    nagataPDEOp (0 : MvPolynomial (Fin 3) R) = 0 := by
  simp [nagataPDEOp_def]

/-- `nagataPDEOp` annihilates constant polynomials `C r`. -/
@[simp]
theorem nagataPDEOp_C {R : Type*} [CommRing R] (r : R) :
    nagataPDEOp (C r : MvPolynomial (Fin 3) R) = 0 := by
  simp [nagataPDEOp_def]

/-- `nagataPDEOp` vanishes at `1`. -/
@[simp]
theorem nagataPDEOp_one {R : Type*} [CommRing R] :
    nagataPDEOp (1 : MvPolynomial (Fin 3) R) = 0 := by
  simpa using nagataPDEOp_C (1 : R)

/-- `nagataPDEOp` vanishes on `X 2`. -/
@[simp]
theorem nagataPDEOp_X_two {R : Type*} [CommRing R] :
    nagataPDEOp (X 2 : MvPolynomial (Fin 3) R) = 0 := by
  simp [nagataPDEOp_def]

/-- `nagataPDEOp` commutes with negation. -/
@[simp]
theorem nagataPDEOp_neg {R : Type*} [CommRing R] (φ : MvPolynomial (Fin 3) R) :
    nagataPDEOp (-φ) = -nagataPDEOp φ := by
  simp only [nagataPDEOp_def, map_neg]
  ring

/-- Additivity of `nagataPDEOp`. -/
@[simp]
theorem nagataPDEOp_add {R : Type*} [CommRing R] (φ ψ : MvPolynomial (Fin 3) R) :
    nagataPDEOp (φ + ψ) = nagataPDEOp φ + nagataPDEOp ψ := by
  simp only [nagataPDEOp_def, map_add]
  ring

/-- Subtractivity of `nagataPDEOp`. -/
@[simp]
theorem nagataPDEOp_sub {R : Type*} [CommRing R] (φ ψ : MvPolynomial (Fin 3) R) :
    nagataPDEOp (φ - ψ) = nagataPDEOp φ - nagataPDEOp ψ := by
  simp only [nagataPDEOp_def, map_sub]
  ring

/-- `R`-scalar linearity of `nagataPDEOp`. -/
@[simp]
theorem nagataPDEOp_smul {R : Type*} [CommRing R] (r : R) (φ : MvPolynomial (Fin 3) R) :
    nagataPDEOp (r • φ) = r • nagataPDEOp φ := by
  simp only [nagataPDEOp_def, Derivation.map_smul, smul_add, mul_smul_comm]

/-- Leibniz product rule for `nagataPDEOp`. -/
theorem nagataPDEOp_mul {R : Type*} [CommRing R] (φ ψ : MvPolynomial (Fin 3) R) :
    nagataPDEOp (φ * ψ) = φ * nagataPDEOp ψ + ψ * nagataPDEOp φ := by
  simp only [nagataPDEOp_def, Derivation.leibniz, smul_eq_mul]
  ring

/-- Power rule for `nagataPDEOp`. -/
theorem nagataPDEOp_pow {R : Type*} [CommRing R] (φ : MvPolynomial (Fin 3) R) (n : ℕ) :
    nagataPDEOp (φ ^ n) = n * φ ^ (n - 1) * nagataPDEOp φ := by
  simp only [nagataPDEOp_def, MvPolynomial.pderiv_pow]
  ring

/-- Multiplying by `X 2` commutes with `nagataPDEOp`. -/
theorem nagataPDEOp_X_two_mul {R : Type*} [CommRing R] (φ : MvPolynomial (Fin 3) R) :
    nagataPDEOp (X 2 * φ) = X 2 * nagataPDEOp φ := by
  rw [nagataPDEOp_mul, nagataPDEOp_X_two, mul_zero, add_zero]

/-- The classical Nagata invariant `X 0 * X 2 + X 1 ^ 2` lies in the kernel of `nagataPDEOp`. -/
theorem nagataPDEOp_classicalNagataPhi {R : Type*} [CommRing R] :
    nagataPDEOp (X 0 * X 2 + X 1 ^ 2 : MvPolynomial (Fin 3) R) = 0 := by
  simp only [nagataPDEOp_def, map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_X_self]
  simp
  ring

/-- Any polynomial of the form `MvPolynomial.aeval ![X 0 * X 2 + X 1 ^ 2, X 2] p` satisfies
`nagataPDEOp φ = 0`. -/
theorem nagataPDEOp_aeval_eq_zero {R : Type*} [CommRing R] (p : MvPolynomial (Fin 2) R) :
    nagataPDEOp
        (MvPolynomial.aeval (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) R) p) =
      0 := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp
  | add p q hp hq =>
    rw [map_add, nagataPDEOp_add, hp, hq, add_zero]
  | mul_X p i hp =>
    rw [map_mul, nagataPDEOp_mul, hp, mul_zero, add_zero]
    fin_cases i
    · rw [aeval_X]
      dsimp
      rw [nagataPDEOp_classicalNagataPhi, mul_zero]
    · simp

/-- The formal Jacobian determinant of `nagataMap φ` equals `1 + nagataPDEOp φ`. -/
theorem det_jacobianMatrix_nagataMap_eq_one_add_nagataPDEOp {R : Type*} [CommRing R]
    (φ : MvPolynomial (Fin 3) R) :
    (MvPolynomial.jacobianMatrix (nagataMap φ)).det = 1 + nagataPDEOp φ := by
  rw [det_jacobianMatrix_nagataMap, nagataPDEOp_def]
  ring

/-- Over an integral domain `R`, `(MvPolynomial.jacobianMatrix (nagataMap φ)).det` is a nonzero
constant polynomial if and only if `nagataPDEOp φ = 0`. -/
theorem exists_ne_zero_det_jacobianMatrix_nagataMap_iff_nagataPDEOp {R : Type*} [CommRing R]
    [IsDomain R] (φ : MvPolynomial (Fin 3) R) :
    (∃ c : R, c ≠ 0 ∧ (MvPolynomial.jacobianMatrix (nagataMap φ)).det = MvPolynomial.C c) ↔
      nagataPDEOp φ = 0 := by
  rw [exists_ne_zero_det_jacobianMatrix_nagataMap_iff, nagataPDEOp_def]

end NagataPDEOperator

section HomogeneousPDE

private lemma pderiv_homogeneousComponent {R σ : Type*} [CommSemiring R] (i : σ) (k : ℕ)
    (φ : MvPolynomial σ R) :
    MvPolynomial.pderiv i (MvPolynomial.homogeneousComponent k φ) =
      if k = 0 then 0 else MvPolynomial.homogeneousComponent (k - 1) (MvPolynomial.pderiv i φ) := by
  classical
  ext m
  rw [coeff_pderiv]
  by_cases hk : k = 0
  · subst hk
    simp only [↓reduceIte, homogeneousComponent_zero, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply, coeff_C]
    have hne : (0 : σ →₀ ℕ) ≠ m + Finsupp.single i 1 := fun h ↦ by
      have hi := DFunLike.congr_fun h i
      simp at hi
    rw [ite_eq_right hne, zero_mul]
  · simp only [hk, ↓reduceIte, coeff_homogeneousComponent, coeff_pderiv]
    have hdeg : (m + Finsupp.single i 1).degree = m.degree + 1 := by
      simp
    have hiff : (m + Finsupp.single i 1).degree = k ↔ m.degree = k - 1 := by
      rw [hdeg]
      omega
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · simp

/-- If `A, B, C` are homogeneous of the same degree `d` and `φ` solves the linear PDE
`A * pderiv 0 φ + B * pderiv 1 φ + C * pderiv 2 φ = 0`, then every homogeneous component
`homogeneousComponent k φ` also solves that PDE. -/
theorem homogeneousComponent_eq_zero_of_pde {R : Type*} [CommRing R]
    {A B C φ : MvPolynomial (Fin 3) R} {d : ℕ}
    (hA : A.IsHomogeneous d) (hB : B.IsHomogeneous d) (hC : C.IsHomogeneous d)
    (hpde : A * MvPolynomial.pderiv 0 φ + B * MvPolynomial.pderiv 1 φ +
      C * MvPolynomial.pderiv 2 φ = 0)
    (k : ℕ) :
    A * MvPolynomial.pderiv 0 (MvPolynomial.homogeneousComponent k φ) +
      B * MvPolynomial.pderiv 1 (MvPolynomial.homogeneousComponent k φ) +
      C * MvPolynomial.pderiv 2 (MvPolynomial.homogeneousComponent k φ) = 0 := by
  rcases k with _ | k
  · simp
  · have hcomp := congrArg (MvPolynomial.homogeneousComponent (d + k)) hpde
    simp only [map_add, map_zero] at hcomp
    have hmul : ∀ {T : MvPolynomial (Fin 3) R} (_ : T.IsHomogeneous d) (i : Fin 3),
        MvPolynomial.homogeneousComponent (d + k) (T * MvPolynomial.pderiv i φ) =
          T * MvPolynomial.pderiv i (MvPolynomial.homogeneousComponent (k + 1) φ) := by
      intro T hT i
      rw [mul_comm T, hT.homogeneousComponent_mul_right, ite_eq_left (Nat.le_add_right d k),
        Nat.add_sub_cancel_left, mul_comm _ T, pderiv_homogeneousComponent,
        ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel]
    rw [hmul hA 0, hmul hB 1, hmul hC 2] at hcomp
    exact hcomp

/-- If `nagataPDEOp φ = 0`, then every homogeneous component `homogeneousComponent k φ` satisfies
`nagataPDEOp (homogeneousComponent k φ) = 0`. -/
theorem nagataPDEOp_homogeneousComponent_eq_zero {R : Type*} [CommRing R]
    {φ : MvPolynomial (Fin 3) R} (hφ : nagataPDEOp φ = 0) (k : ℕ) :
    nagataPDEOp (MvPolynomial.homogeneousComponent k φ) = 0 := by
  have hA : (-2 * X 1 : MvPolynomial (Fin 3) R).IsHomogeneous 1 := by
    rw [show (-2 * X 1 : MvPolynomial (Fin 3) R) = C (-2) * X 1 by rw [map_neg, map_ofNat]]
    exact MvPolynomial.isHomogeneous_C_mul_X (-2) 1
  have hB : (X 2 : MvPolynomial (Fin 3) R).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X R 2
  have hC : (0 : MvPolynomial (Fin 3) R).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_zero (Fin 3) R 1
  have hpde : (-2 * X 1) * MvPolynomial.pderiv 0 φ + X 2 * MvPolynomial.pderiv 1 φ +
      0 * MvPolynomial.pderiv 2 φ = 0 := by
    rw [zero_mul, add_zero]
    exact hφ
  have hres := homogeneousComponent_eq_zero_of_pde hA hB hC hpde k
  rw [zero_mul, add_zero] at hres
  exact hres

end HomogeneousPDE

section ZDecomposition

/-- Canonical `R`-algebra isomorphism
`MvPolynomial (Fin 3) R ≃ₐ[R] Polynomial (MvPolynomial (Fin 2) R)` isolating `X 2` as
`Polynomial.X` and mapping `(X 0, X 1)` to `(X 0, X 1)` in `MvPolynomial (Fin 2) R`. -/
@[expose]
noncomputable def splitZEquiv (R : Type*) [CommSemiring R] :
    MvPolynomial (Fin 3) R ≃ₐ[R] Polynomial (MvPolynomial (Fin 2) R) :=
  (renameEquiv R
    { toFun := fun i ↦ match i with
        | 0 => some 0
        | 1 => some 1
        | 2 => none
      invFun := fun o ↦ Option.elim o 2 Fin.castSucc
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun o ↦ by
        rcases o with _ | j
        · rfl
        · fin_cases j <;> rfl }).trans
    (optionEquivLeft R (Fin 2))

/-- Image of `X 0` under `splitZEquiv`. -/
@[simp, grind =]
theorem splitZEquiv_X_zero (R : Type*) [CommSemiring R] :
    splitZEquiv R (X 0) = Polynomial.C (X 0) := by
  simp [splitZEquiv]

/-- Image of `X 1` under `splitZEquiv`. -/
@[simp, grind =]
theorem splitZEquiv_X_one (R : Type*) [CommSemiring R] :
    splitZEquiv R (X 1) = Polynomial.C (X 1) := by
  simp [splitZEquiv]

/-- Image of `X 2` under `splitZEquiv`. -/
@[simp, grind =]
theorem splitZEquiv_X_two (R : Type*) [CommSemiring R] :
    splitZEquiv R (X 2) = Polynomial.X := by
  simp [splitZEquiv]

/-- Image of a constant `C r` under `splitZEquiv`. -/
@[simp, grind =]
theorem splitZEquiv_C (R : Type*) [CommSemiring R] (r : R) :
    splitZEquiv R (C r) = Polynomial.C (C r) := by
  simp [splitZEquiv]

/-- Image of `Polynomial.C q` under `(splitZEquiv R).symm`. -/
@[simp, grind =]
theorem splitZEquiv_symm_C (R : Type*) [CommSemiring R] (q : MvPolynomial (Fin 2) R) :
    (splitZEquiv R).symm (Polynomial.C q) = MvPolynomial.rename Fin.castSucc q := by
  apply (splitZEquiv R).injective
  rw [AlgEquiv.apply_symm_apply]
  induction q using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    fin_cases i
    · simp [map_mul, hp]
    · simp [map_mul, hp]

/-- Image of `Polynomial.X` under `(splitZEquiv R).symm`. -/
@[simp, grind =]
theorem splitZEquiv_symm_X (R : Type*) [CommSemiring R] :
    (splitZEquiv R).symm Polynomial.X = X 2 := by
  apply (splitZEquiv R).injective
  simp

private lemma natDegree_splitZEquiv_le {R : Type*} [CommSemiring R]
    {φ : MvPolynomial (Fin 3) R} {n : ℕ} (hφ : φ.IsHomogeneous n) :
    (splitZEquiv R φ).natDegree ≤ n := by
  have h1 : (splitZEquiv R φ).natDegree =
      (MvPolynomial.rename (fun i : Fin 3 ↦ match i with
        | 0 => some (0 : Fin 2)
        | 1 => some (1 : Fin 2)
        | 2 => none) φ).degreeOf none := by
    rw [splitZEquiv, AlgEquiv.trans_apply, renameEquiv_apply, natDegree_optionEquivLeft]
    rfl
  rw [h1]
  refine (degreeOf_le_totalDegree _ none).trans ?_
  exact (hφ.rename_isHomogeneous).totalDegree_le

/-- Each coefficient `(splitZEquiv R φ).coeff k` of a degree-`n` homogeneous polynomial `φ` is
homogeneous of degree `n - k` in `MvPolynomial (Fin 2) R`. -/
theorem isHomogeneous_coeff_splitZEquiv {R : Type*} [CommSemiring R]
    {φ : MvPolynomial (Fin 3) R} {n : ℕ} (hφ : φ.IsHomogeneous n) (k : ℕ) :
    ((splitZEquiv R φ).coeff k).IsHomogeneous (n - k) := by
  by_cases hk : k ≤ n
  · have hren : ((optionEquivLeft R (Fin 2)).symm (splitZEquiv R φ)).IsHomogeneous n := by
      have heq : (optionEquivLeft R (Fin 2)).symm (splitZEquiv R φ) =
          MvPolynomial.rename (fun i : Fin 3 ↦ match i with
            | 0 => some (0 : Fin 2)
            | 1 => some (1 : Fin 2)
            | 2 => none) φ := by
        rw [splitZEquiv, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
        rfl
      rw [heq]
      exact hφ.rename_isHomogeneous
    exact IsHomogeneous.coeff_isHomogeneous_of_optionEquivLeft_symm hren k (n - k) (by omega)
  · have hlt : (splitZEquiv R φ).natDegree < k :=
      lt_of_le_of_lt (natDegree_splitZEquiv_le hφ) (Nat.lt_of_not_le hk)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
    exact MvPolynomial.isHomogeneous_zero (Fin 2) R (n - k)

/-- Homogeneous `X 2`-decomposition of a degree-`n` homogeneous polynomial `φ` in
`MvPolynomial (Fin 3) R`. -/
theorem dpch_decomposition {R : Type*} [CommSemiring R]
    {φ : MvPolynomial (Fin 3) R} {n : ℕ} (hφ : φ.IsHomogeneous n) :
    φ = ∑ k ∈ Finset.range (n + 1),
      (splitZEquiv R).symm (Polynomial.C ((splitZEquiv R φ).coeff k)) * X 2 ^ k := by
  have hlt : (splitZEquiv R φ).natDegree < n + 1 :=
    Nat.lt_succ_of_le (natDegree_splitZEquiv_le hφ)
  have hsum : splitZEquiv R φ = ∑ k ∈ Finset.range (n + 1),
      Polynomial.C ((splitZEquiv R φ).coeff k) * Polynomial.X ^ k := by
    have h := Polynomial.as_sum_range' (splitZEquiv R φ) (n + 1) hlt
    simpa only [Polynomial.C_mul_X_pow_eq_monomial] using h
  have hsymm := congrArg (splitZEquiv R).symm hsum
  simpa only [AlgEquiv.symm_apply_apply, map_sum, map_mul, map_pow, splitZEquiv_symm_X] using hsymm

private lemma coeff_splitZEquiv_pderiv {R : Type*} [CommSemiring R] (φ : MvPolynomial (Fin 3) R)
    (i : Fin 2) (k : ℕ) :
    (splitZEquiv R (MvPolynomial.pderiv i.castSucc φ)).coeff k =
      MvPolynomial.pderiv i ((splitZEquiv R φ).coeff k) := by
  induction φ using MvPolynomial.induction_on generalizing k with
  | C r =>
    rcases k with _ | k <;> simp
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p j hp =>
    fin_cases j
    · change (splitZEquiv R (MvPolynomial.pderiv i.castSucc (p * X 0))).coeff k =
        MvPolynomial.pderiv i ((splitZEquiv R (p * X 0)).coeff k)
      rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, map_mul, splitZEquiv_X_zero,
        Polynomial.coeff_add, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C, hp]
      fin_cases i
      · simp
        ring
      · simp
        ring
    · change (splitZEquiv R (MvPolynomial.pderiv i.castSucc (p * X 1))).coeff k =
        MvPolynomial.pderiv i ((splitZEquiv R (p * X 1)).coeff k)
      rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, map_mul, splitZEquiv_X_one,
        Polynomial.coeff_add, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C, hp]
      fin_cases i
      · simp
        ring
      · simp
        ring
    · change (splitZEquiv R (MvPolynomial.pderiv i.castSucc (p * X 2))).coeff k =
        MvPolynomial.pderiv i ((splitZEquiv R (p * X 2)).coeff k)
      have hne : (2 : Fin 3) ≠ i.castSucc := by
        fin_cases i <;> decide
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne hne, mul_zero, add_zero, map_mul,
        map_mul, splitZEquiv_X_two]
      rcases k with _ | k
      · simp
      · simp [Polynomial.coeff_mul_X, hp k]

private lemma splitZEquiv_nagataPDEOp {R : Type*} [CommRing R] (φ : MvPolynomial (Fin 3) R) :
    splitZEquiv R (nagataPDEOp φ) =
      Polynomial.C (-2 * X 1) * splitZEquiv R (MvPolynomial.pderiv 0 φ) +
        Polynomial.X * splitZEquiv R (MvPolynomial.pderiv 1 φ) := by
  simp only [nagataPDEOp_def, map_add, map_mul, map_neg, map_ofNat, splitZEquiv_X_one,
    splitZEquiv_X_two]

private lemma eq_C_mul_X_pow_of_isHomogeneous_of_pderiv_zero {F : Type*} [Field F] [CharZero F]
    {g : MvPolynomial (Fin 2) F} {d : ℕ} (hg : g.IsHomogeneous d) (i : Fin 2)
    (hp : MvPolynomial.pderiv i g = 0) :
    ∃ c : F, g = C c * X (1 - i) ^ d := by
  have hnot : i ∉ g.vars := MvPolynomial.pderiv_eq_zero_iff_notMem_vars.mp hp
  let s₀ : Fin 2 →₀ ℕ := Finsupp.single (1 - i) d
  refine ⟨g.coeff s₀, ?_⟩
  ext m
  by_cases hm : m = s₀
  · subst hm
    have hcoeff : (C (g.coeff s₀) * X (1 - i) ^ d).coeff s₀ = g.coeff s₀ := by
      simp [s₀, C_mul_X_pow_eq_monomial]
    exact hcoeff.symm
  · have hzero : g.coeff m = 0 := by
      by_contra hne
      have hm_supp : m ∈ g.support := MvPolynomial.mem_support_iff.mpr hne
      have hmi : m i = 0 := by
        by_contra hmi_ne
        have hi_vars : i ∈ g.vars :=
          (MvPolynomial.mem_vars_iff_mem_support i).mpr
            ⟨m, hm_supp, Finsupp.mem_support_iff.mpr hmi_ne⟩
        exact hnot hi_vars
      have hm_deg : m 0 + m 1 = d := by
        have h := hg hne
        rw [Finsupp.weight_apply, Finsupp.sum] at h
        simp only [smul_eq_mul, Pi.one_apply, mul_one] at h
        rw [Finset.sum_subset (Finset.subset_univ m.support) (fun k _ hk ↦
          Finsupp.notMem_support_iff.mp hk), Fin.sum_univ_two] at h
        exact h
      have hmeq : m = s₀ := by
        ext j
        fin_cases i <;> fin_cases j <;> simp_all [s₀]
      exact hm hmeq
    have hcoeff : (C (g.coeff s₀) * X (1 - i) ^ d).coeff m = 0 := by
      simp [s₀, C_mul_X_pow_eq_monomial, MvPolynomial.coeff_monomial, Ne.symm hm]
    rw [hzero, hcoeff]

/-- Differential recurrence and boundary identities on the `X 2`-coefficients of a homogeneous
solution to `nagataPDEOp φ = 0` over a characteristic-zero field `F`. -/
theorem coeff_splitZEquiv_of_nagataPDEOp_eq_zero {F : Type*} [Field F] [CharZero F]
    {φ : MvPolynomial (Fin 3) F} {n : ℕ} (hφ : φ.IsHomogeneous n)
    (hpde : nagataPDEOp φ = 0) :
    (∃ a : F, (splitZEquiv F φ).coeff 0 = C a * X 1 ^ n) ∧
      (1 ≤ n → ∃ b : F, (splitZEquiv F φ).coeff (n - 1) = C b * X 0) ∧
      (∀ k : ℕ, k + 2 ≤ n →
        2 * X 1 * MvPolynomial.pderiv 0 ((splitZEquiv F φ).coeff (k + 1)) =
          MvPolynomial.pderiv 1 ((splitZEquiv F φ).coeff k)) := by
  have hsplit : splitZEquiv F (nagataPDEOp φ) = 0 := by rw [hpde, map_zero]
  rw [splitZEquiv_nagataPDEOp] at hsplit
  have h0eq : (0 : Fin 3) = (0 : Fin 2).castSucc := rfl
  have h1eq : (1 : Fin 3) = (1 : Fin 2).castSucc := rfl
  have hrec : ∀ k : ℕ,
      2 * X 1 * MvPolynomial.pderiv 0 ((splitZEquiv F φ).coeff (k + 1)) =
        MvPolynomial.pderiv 1 ((splitZEquiv F φ).coeff k) := by
    intro k
    have hc := congrArg (fun P : Polynomial (MvPolynomial (Fin 2) F) ↦ P.coeff (k + 1)) hsplit
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
      Polynomial.coeff_zero] at hc
    rw [h0eq, h1eq, coeff_splitZEquiv_pderiv φ 0 (k + 1), coeff_splitZEquiv_pderiv φ 1 k] at hc
    calc
      2 * X 1 * MvPolynomial.pderiv 0 ((splitZEquiv F φ).coeff (k + 1))
          = MvPolynomial.pderiv 1 ((splitZEquiv F φ).coeff k) -
              (-2 * X 1 * MvPolynomial.pderiv 0 ((splitZEquiv F φ).coeff (k + 1)) +
                MvPolynomial.pderiv 1 ((splitZEquiv F φ).coeff k)) := by ring
      _ = MvPolynomial.pderiv 1 ((splitZEquiv F φ).coeff k) - 0 := by rw [hc]
      _ = MvPolynomial.pderiv 1 ((splitZEquiv F φ).coeff k) := sub_zero _
  refine ⟨?_, ?_, fun k _ ↦ hrec k⟩
  · have hc0 := congrArg (fun P : Polynomial (MvPolynomial (Fin 2) F) ↦ P.coeff 0) hsplit
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero,
      add_zero, Polynomial.coeff_zero] at hc0
    rw [h0eq, coeff_splitZEquiv_pderiv φ 0 0] at hc0
    have h2x1 : (-2 * X 1 : MvPolynomial (Fin 2) F) ≠ 0 := by
      intro h
      have hc := congrArg (fun p : MvPolynomial (Fin 2) F ↦ p.coeff (Finsupp.single 1 1)) h
      rw [show (-2 * X 1 : MvPolynomial (Fin 2) F) = C (-2) * X 1 by rw [map_neg, map_ofNat],
        ← pow_one (X 1 : MvPolynomial (Fin 2) F), C_mul_X_pow_eq_monomial, coeff_monomial] at hc
      simp at hc
    have hp0 : MvPolynomial.pderiv (0 : Fin 2) ((splitZEquiv F φ).coeff 0) = 0 :=
      (mul_eq_zero.mp hc0).resolve_left h2x1
    have hhom0 : ((splitZEquiv F φ).coeff 0).IsHomogeneous n := by
      simpa using isHomogeneous_coeff_splitZEquiv hφ 0
    simpa using eq_C_mul_X_pow_of_isHomogeneous_of_pderiv_zero hhom0 0 hp0
  · intro hn
    have hrec_n := hrec (n - 1)
    have hsucc : n - 1 + 1 = n := Nat.sub_add_cancel hn
    rw [hsucc] at hrec_n
    have hhom_n : ((splitZEquiv F φ).coeff n).IsHomogeneous 0 := by
      simpa using isHomogeneous_coeff_splitZEquiv hφ n
    have hp0_n : MvPolynomial.pderiv (0 : Fin 2) ((splitZEquiv F φ).coeff n) = 0 := by
      rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hhom_n
      rw [hhom_n, MvPolynomial.pderiv_C]
    rw [hp0_n, mul_zero] at hrec_n
    have hp1 : MvPolynomial.pderiv (1 : Fin 2) ((splitZEquiv F φ).coeff (n - 1)) = 0 := hrec_n.symm
    have hhom_pred : ((splitZEquiv F φ).coeff (n - 1)).IsHomogeneous 1 := by
      have hdeg : n - (n - 1) = 1 := by omega
      simpa [hdeg] using isHomogeneous_coeff_splitZEquiv hφ (n - 1)
    simpa using eq_C_mul_X_pow_of_isHomogeneous_of_pderiv_zero hhom_pred 1 hp1

end ZDecomposition

section GeneralSolutionTheorem

private noncomputable def evalZ {R : Type*} [CommRing R] :
    MvPolynomial (Fin 3) R →ₐ[R] Polynomial R :=
  MvPolynomial.aeval (![0, 0, Polynomial.X] : Fin 3 → Polynomial R)

private lemma evalZ_aeval_X_two {R : Type*} [CommRing R] (Q : Polynomial R) :
    evalZ (Polynomial.aeval (X 2 : MvPolynomial (Fin 3) R) Q) = Q := by
  rw [evalZ, ← Polynomial.aeval_algHom_apply]
  simp

private lemma aeval_nagataInvs_aeval_X_one {R : Type*} [CommRing R] (Q : Polynomial R) :
    MvPolynomial.aeval (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) R)
        (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) R) Q) =
      Polynomial.aeval (X 2 : MvPolynomial (Fin 3) R) Q := by
  rw [← Polynomial.aeval_algHom_apply]
  simp

private lemma totalDegree_aeval_X_two_evalZ_le {R : Type*} [CommRing R]
    (φ : MvPolynomial (Fin 3) R) :
    (Polynomial.aeval (X 2 : MvPolynomial (Fin 3) R) (evalZ φ)).totalDegree ≤ φ.totalDegree := by
  have heq : Polynomial.aeval (X 2 : MvPolynomial (Fin 3) R) (evalZ φ) =
      MvPolynomial.aeval (![0, 0, X 2] : Fin 3 → MvPolynomial (Fin 3) R) φ := by
    have hcomp : (Polynomial.aeval (X 2 : MvPolynomial (Fin 3) R)).comp (evalZ (R := R)) =
        MvPolynomial.aeval (![0, 0, X 2] : Fin 3 → MvPolynomial (Fin 3) R) := by
      refine MvPolynomial.algHom_ext fun i ↦ ?_
      fin_cases i <;> simp [evalZ]
    exact AlgHom.congr_fun hcomp φ
  rw [heq]
  conv_lhs => rw [φ.as_sum]
  rw [map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun d hd ↦ ?_
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  have hle :
      ∑ i ∈ d.support,
        ((![0, 0, X 2] : Fin 3 → MvPolynomial (Fin 3) R) i ^ d i).totalDegree ≤
      d.sum fun _ e ↦ e := by
    rw [Finsupp.sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    fin_cases i
    · simp
    · simp
    · have hX2 : (X 2 : MvPolynomial (Fin 3) R).totalDegree ≤ 1 := by
        rcases subsingleton_or_nontrivial R with hR | hR
        · simp [Subsingleton.elim (X 2 : MvPolynomial (Fin 3) R) 0]
        · exact (MvPolynomial.totalDegree_X (R := R) (2 : Fin 3)).le
      exact Nat.mul_le_mul_left _ hX2 |>.trans (by simp)
  exact hle.trans (MvPolynomial.le_totalDegree hd)

private lemma derivative_mvPolynomial_aeval {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (v : Fin 3 → Polynomial S) (φ : MvPolynomial (Fin 3) R) :
    Polynomial.derivative (MvPolynomial.aeval v φ) =
      ∑ i : Fin 3,
        MvPolynomial.aeval v (MvPolynomial.pderiv i φ) * Polynomial.derivative (v i) := by
  induction φ using MvPolynomial.induction_on with
  | C r =>
    simp [Polynomial.algebraMap_apply]
  | add p q hp hq =>
    simp [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [map_mul, aeval_X, Polynomial.derivative_mul, hp, Finset.sum_mul]
    have hsum : ∑ i : Fin 3, MvPolynomial.aeval v (MvPolynomial.pderiv i (p * X j)) *
        Polynomial.derivative (v i) =
        ∑ i : Fin 3, (MvPolynomial.aeval v (MvPolynomial.pderiv i p) * v j *
          Polynomial.derivative (v i) +
          (if j = i then MvPolynomial.aeval v p * Polynomial.derivative (v i) else 0)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [MvPolynomial.pderiv_mul, map_add, map_mul, aeval_X, MvPolynomial.pderiv_X,
        Pi.single_apply]
      split_ifs with hij
      · simp only [mul_one, add_mul]
      · simp only [map_zero, mul_zero, add_zero]
    rw [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    refine congrArg₂ (· + ·) ?_ rfl
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

private noncomputable def substCurve {R : Type*} [CommRing R] :
    MvPolynomial (Fin 3) R →ₐ[R] Polynomial (Polynomial R) :=
  MvPolynomial.aeval
    (![-Polynomial.C (Polynomial.X : Polynomial R) * Polynomial.X ^ 2,
      Polynomial.C (Polynomial.X : Polynomial R) * Polynomial.X,
      Polynomial.C (Polynomial.X : Polynomial R)] : Fin 3 → Polynomial (Polynomial R))

private lemma derivative_substCurve {R : Type*} [CommRing R] (φ : MvPolynomial (Fin 3) R) :
    Polynomial.derivative (substCurve φ) = substCurve (nagataPDEOp φ) := by
  rw [substCurve, derivative_mvPolynomial_aeval, Fin.sum_univ_three]
  let v : Fin 3 → Polynomial (Polynomial R) :=
    ![-Polynomial.C (Polynomial.X : Polynomial R) * Polynomial.X ^ 2,
      Polynomial.C (Polynomial.X : Polynomial R) * Polynomial.X,
      Polynomial.C (Polynomial.X : Polynomial R)]
  have hv0 : v 0 = -Polynomial.C (Polynomial.X : Polynomial R) * Polynomial.X ^ 2 := rfl
  have hv1 : v 1 = Polynomial.C (Polynomial.X : Polynomial R) * Polynomial.X := rfl
  have hv2 : v 2 = Polynomial.C (Polynomial.X : Polynomial R) := rfl
  change MvPolynomial.aeval v (MvPolynomial.pderiv 0 φ) * Polynomial.derivative (v 0) +
      MvPolynomial.aeval v (MvPolynomial.pderiv 1 φ) * Polynomial.derivative (v 1) +
      MvPolynomial.aeval v (MvPolynomial.pderiv 2 φ) * Polynomial.derivative (v 2) =
    substCurve (nagataPDEOp φ)
  have hd0 : Polynomial.derivative (v 0) = substCurve (-2 * X 1 : MvPolynomial (Fin 3) R) := by
    rw [hv0]
    simp only [substCurve, map_mul, map_neg, map_ofNat, aeval_X, Matrix.cons_val_one,
      Matrix.cons_val_zero, neg_mul, Polynomial.derivative_C_mul, Polynomial.derivative_X_sq]
    ring
  have hd1 : Polynomial.derivative (v 1) = substCurve (X 2 : MvPolynomial (Fin 3) R) := by
    rw [hv1]
    simp [substCurve]
  have hd2 : Polynomial.derivative (v 2) = 0 := by
    rw [hv2]
    simp
  rw [hd0, hd1, hd2, mul_zero, add_zero]
  simp only [substCurve, nagataPDEOp_def, map_add, map_mul, map_neg, map_ofNat, aeval_X, v]
  ring

private lemma eval_zero_substCurve {R : Type*} [CommRing R] (φ : MvPolynomial (Fin 3) R) :
    Polynomial.eval 0 (substCurve φ) = evalZ φ := by
  have hcomp : (Polynomial.evalRingHom (0 : Polynomial R)).comp (substCurve (R := R)).toRingHom =
      (evalZ (R := R)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [substCurve, evalZ, Polynomial.algebraMap_apply]
    · intro i
      fin_cases i <;> simp [substCurve, evalZ]
  exact RingHom.congr_fun hcomp φ

private lemma substCurve_classicalNagataPhi {R : Type*} [CommRing R] :
    substCurve (X 0 * X 2 + X 1 ^ 2 : MvPolynomial (Fin 3) R) = 0 := by
  simp [substCurve]
  ring

private lemma coeff_coeff_aeval_curve_fin2 {R : Type*} [CommRing R]
    (s : MvPolynomial (Fin 2) R) (d : Fin 2 →₀ ℕ) :
    ((MvPolynomial.aeval (![Polynomial.C (Polynomial.X : Polynomial R) * Polynomial.X,
        Polynomial.C (Polynomial.X : Polynomial R)] :
          Fin 2 → Polynomial (Polynomial R)) s).coeff (d 0)).coeff (d 0 + d 1) =
      s.coeff d := by
  induction s using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | monomial m c =>
    have hterm : MvPolynomial.aeval
        (![Polynomial.C (Polynomial.X : Polynomial R) * Polynomial.X,
          Polynomial.C (Polynomial.X : Polynomial R)] : Fin 2 → Polynomial (Polynomial R))
          (monomial m c) =
        Polynomial.monomial (m 0) (Polynomial.monomial (m 0 + m 1) c) := by
      rw [aeval_monomial, Finsupp.prod]
      have hfin : (∏ i ∈ m.support,
          (![Polynomial.C (Polynomial.X : Polynomial R) * Polynomial.X,
            Polynomial.C (Polynomial.X : Polynomial R)] :
              Fin 2 → Polynomial (Polynomial R)) i ^ m i) =
          (Polynomial.C (Polynomial.X : Polynomial R) * Polynomial.X) ^ m 0 *
            (Polynomial.C (Polynomial.X : Polynomial R)) ^ m 1 := by
        have huniv : m.support ⊆ Finset.univ := Finset.subset_univ _
        rw [Finset.prod_subset huniv fun i _ hi ↦ by
          rw [Finsupp.notMem_support_iff.mp hi, pow_zero], Fin.prod_univ_two]
        rfl
      rw [hfin]
      have halg : algebraMap R (Polynomial (Polynomial R)) c =
          Polynomial.C (Polynomial.C c) := by
        rw [Polynomial.algebraMap_apply, Polynomial.algebraMap_eq]
      rw [halg, ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [mul_pow, Polynomial.C_mul, Polynomial.C_pow, pow_add]
      ring
    rw [hterm, Polynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases hmd : m = d
    · subst hmd
      simp
    · rw [ite_eq_right hmd]
      by_cases hm0 : m 0 = d 0
      · have hm1' : m 1 ≠ d 1 := by
          intro h1
          apply hmd
          ext i
          fin_cases i
          · exact hm0
          · exact h1
        simp [hm0, Polynomial.coeff_monomial, hm1']
      · simp [hm0]

private lemma finSuccEquiv_symm_C {R : Type*} [CommSemiring R] (n : ℕ)
    (q : MvPolynomial (Fin n) R) :
    (finSuccEquiv R n).symm (Polynomial.C q) = MvPolynomial.rename Fin.succ q := by
  apply (finSuccEquiv R n).injective
  rw [AlgEquiv.apply_symm_apply]
  induction q using MvPolynomial.induction_on with
  | C a =>
    rw [rename_C, finSuccEquiv_apply, eval₂Hom_C]
    rfl
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp, finSuccEquiv_X_succ]

private lemma eq_zero_of_notMem_vars_of_substCurve_eq_zero {R : Type*} [CommRing R]
    {r : MvPolynomial (Fin 3) R} (hr_vars : (0 : Fin 3) ∉ r.vars)
    (hr : substCurve r = 0) : r = 0 := by
  have hdeg0 : r.degreeOf 0 = 0 := by
    by_contra hne
    exact hr_vars (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr hne)
  have hnat0 : (finSuccEquiv R 2 r).natDegree = 0 := by
    rw [natDegree_finSuccEquiv, hdeg0]
  set s : MvPolynomial (Fin 2) R := (finSuccEquiv R 2 r).coeff 0
  have hrs : r = MvPolynomial.rename Fin.succ s := by
    have hC : finSuccEquiv R 2 r = Polynomial.C s := Polynomial.eq_C_of_natDegree_eq_zero hnat0
    have hsymm := congrArg (finSuccEquiv R 2).symm hC
    rw [AlgEquiv.symm_apply_apply, finSuccEquiv_symm_C] at hsymm
    exact hsymm
  have hs_sub : MvPolynomial.aeval (![Polynomial.C (Polynomial.X : Polynomial R) * Polynomial.X,
      Polynomial.C (Polynomial.X : Polynomial R)] : Fin 2 → Polynomial (Polynomial R)) s = 0 := by
    have hcomp : substCurve (MvPolynomial.rename Fin.succ s) =
        MvPolynomial.aeval (![Polynomial.C (Polynomial.X : Polynomial R) * Polynomial.X,
          Polynomial.C (Polynomial.X : Polynomial R)] : Fin 2 → Polynomial (Polynomial R)) s := by
      rw [substCurve, aeval_rename]
      refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦ ?_) s
      fin_cases i <;> simp
    rw [← hcomp, ← hrs, hr]
  have hs0 : s = 0 := by
    ext d
    have h := congrArg (fun P : Polynomial (Polynomial R) ↦ (P.coeff (d 0)).coeff (d 0 + d 1))
      hs_sub
    rw [coeff_coeff_aeval_curve_fin2] at h
    simpa using h
  rw [hrs, hs0, map_zero]

private lemma clear_X_two_div_nagataPhi {R : Type*} [CommRing R] (f : MvPolynomial (Fin 3) R) :
    ∃ (N : ℕ) (q r : MvPolynomial (Fin 3) R),
      (0 : Fin 3) ∉ r.vars ∧ X 2 ^ N * f = (X 0 * X 2 + X 1 ^ 2) * q + r := by
  induction hd : f.degreeOf 0 using Nat.strong_induction_on generalizing f with
  | ind d ih =>
    rcases d with _ | d
    · refine ⟨0, 0, f, ?_, by simp⟩
      intro h0
      exact MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp h0 hd
    · set P := finSuccEquiv R 2 f
      have hdegP : P.natDegree = d + 1 := by
        rw [natDegree_finSuccEquiv, hd]
      let c : MvPolynomial (Fin 3) R := MvPolynomial.rename Fin.succ (P.coeff (d + 1))
      let f' : MvPolynomial (Fin 3) R := (finSuccEquiv R 2).symm (P.erase (d + 1))
      have hc_eq : (finSuccEquiv R 2).symm (Polynomial.C (P.coeff (d + 1))) = c :=
        finSuccEquiv_symm_C 2 (P.coeff (d + 1))
      have hf_eq : f = c * X 0 ^ (d + 1) + f' := by
        have hP : P = Polynomial.C (P.coeff (d + 1)) * Polynomial.X ^ (d + 1) +
            P.erase (d + 1) := by
          ext m
          by_cases hm : m = d + 1
          · subst hm
            simp
          · simp [hm]
        have hsymm := congrArg (finSuccEquiv R 2).symm hP
        have hX0 : (finSuccEquiv R 2).symm Polynomial.X = X 0 := by
          apply (finSuccEquiv R 2).injective
          simp [finSuccEquiv_X_zero]
        simpa [P, f', hc_eq, hX0] using hsymm
      have hf'_deg : f'.degreeOf 0 ≤ d := by
        rw [← natDegree_finSuccEquiv f']
        have hPf' : finSuccEquiv R 2 f' = P.erase (d + 1) := by simp [f']
        rw [hPf']
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
        by_cases hmd : m = d + 1
        · subst hmd
          simp
        · rw [Polynomial.coeff_erase, ite_eq_right]
          · apply Polynomial.coeff_eq_zero_of_natDegree_lt
            rw [hdegP]
            omega
          · exact hmd
      have hc_deg : c.degreeOf 0 = 0 := by
        rw [← natDegree_finSuccEquiv, ← hc_eq, AlgEquiv.apply_symm_apply, Polynomial.natDegree_C]
      have hX1_deg : (X 1 : MvPolynomial (Fin 3) R).degreeOf 0 = 0 :=
        MvPolynomial.degreeOf_X_of_ne (by decide)
      have hX2_deg : (X 2 : MvPolynomial (Fin 3) R).degreeOf 0 = 0 :=
        MvPolynomial.degreeOf_X_of_ne (by decide)
      have hX0_deg : (X 0 : MvPolynomial (Fin 3) R).degreeOf 0 ≤ 1 := by
        rcases subsingleton_or_nontrivial R with hR | hR
        · simp [Subsingleton.elim (X 0 : MvPolynomial (Fin 3) R) 0]
        · simp
      let g : MvPolynomial (Fin 3) R := X 2 * f' - c * X 1 ^ 2 * X 0 ^ d
      have hg_deg : g.degreeOf 0 ≤ d := by
        refine (MvPolynomial.degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
        · exact (MvPolynomial.degreeOf_mul_le _ _ _).trans
            (by rw [hX2_deg, zero_add]; exact hf'_deg)
        · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
          have hcX1 : (c * X 1 ^ 2).degreeOf 0 = 0 := by
            apply Nat.eq_zero_of_le_zero
            refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
            rw [hc_deg, zero_add]
            exact (MvPolynomial.degreeOf_pow_le _ _ _).trans (by simp [hX1_deg])
          rw [hcX1, zero_add]
          exact (MvPolynomial.degreeOf_pow_le _ _ _).trans
            (Nat.mul_le_mul_left _ hX0_deg |>.trans (by simp))
      obtain ⟨N, q', r, hr_vars, hqr⟩ := ih (g.degreeOf 0) (Nat.lt_succ_of_le hg_deg) g rfl
      refine ⟨N + 1, X 2 ^ N * (c * X 0 ^ d) + q', r, hr_vars, ?_⟩
      have hstep : X 2 * f = (X 0 * X 2 + X 1 ^ 2) * (c * X 0 ^ d) + g := by
        rw [hf_eq]
        simp only [g]
        ring
      calc
        X 2 ^ (N + 1) * f = X 2 ^ N * (X 2 * f) := by ring
        _ = X 2 ^ N * ((X 0 * X 2 + X 1 ^ 2) * (c * X 0 ^ d) + g) := by rw [hstep]
        _ = (X 0 * X 2 + X 1 ^ 2) * (X 2 ^ N * (c * X 0 ^ d)) + X 2 ^ N * g := by ring
        _ = (X 0 * X 2 + X 1 ^ 2) * (X 2 ^ N * (c * X 0 ^ d)) +
            ((X 0 * X 2 + X 1 ^ 2) * q' + r) := by rw [hqr]
        _ = (X 0 * X 2 + X 1 ^ 2) * (X 2 ^ N * (c * X 0 ^ d) + q') + r := by ring

private lemma aeval_zero_splitZEquiv {R : Type*} [CommRing R] (B : MvPolynomial (Fin 3) R) :
    MvPolynomial.aeval (![X 0, X 1, 0] : Fin 3 → MvPolynomial (Fin 2) R) B =
      (splitZEquiv R B).coeff 0 := by
  have hB : B = X 2 * (splitZEquiv R).symm (splitZEquiv R B).divX +
      (splitZEquiv R).symm (Polynomial.C ((splitZEquiv R B).coeff 0)) := by
    have hdiv := Polynomial.X_mul_divX_add (splitZEquiv R B)
    have hsymm := congrArg (splitZEquiv R).symm hdiv
    rw [map_add, map_mul, splitZEquiv_symm_X, AlgEquiv.symm_apply_apply] at hsymm
    exact hsymm.symm
  conv_lhs => rw [hB]
  rw [map_add, map_mul, aeval_X]
  have h0 : (![X 0, X 1, 0] : Fin 3 → MvPolynomial (Fin 2) R) 2 = 0 := rfl
  rw [h0, zero_mul, zero_add, splitZEquiv_symm_C, aeval_rename]
  have hid : ((![X 0, X 1, 0] : Fin 3 → MvPolynomial (Fin 2) R) ∘ Fin.castSucc) = X := by
    ext i
    fin_cases i <;> rfl
  rw [hid]
  simp

private lemma dvd_of_X_two_mul_dvd_nagataPhi {R : Type*} [CommRing R] [IsDomain R]
    {A : MvPolynomial (Fin 3) R} (h : (X 0 * X 2 + X 1 ^ 2) ∣ X 2 * A) :
    (X 0 * X 2 + X 1 ^ 2) ∣ A := by
  rcases h with ⟨B, hB⟩
  have hev := congrArg
    (MvPolynomial.aeval (![X 0, X 1, 0] : Fin 3 → MvPolynomial (Fin 2) R)) hB
  simp only [map_mul, map_add, map_pow, aeval_X, aeval_zero_splitZEquiv] at hev
  have hv0 : (![X 0, X 1, 0] : Fin 3 → MvPolynomial (Fin 2) R) 0 = X 0 := rfl
  have hv1 : (![X 0, X 1, 0] : Fin 3 → MvPolynomial (Fin 2) R) 1 = X 1 := rfl
  have hv2 : (![X 0, X 1, 0] : Fin 3 → MvPolynomial (Fin 2) R) 2 = 0 := rfl
  rw [hv0, hv1, hv2, mul_zero, zero_mul, zero_add] at hev
  have hX1sq : (X 1 ^ 2 : MvPolynomial (Fin 2) R) ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : MvPolynomial (Fin 2) R ↦ p.coeff (Finsupp.single 1 2)) h0
    have hcoeff : ((X 1 ^ 2 : MvPolynomial (Fin 2) R)).coeff (Finsupp.single 1 2) = 1 := by
      rw [← one_mul (X 1 ^ 2), ← C_1, C_mul_X_pow_eq_monomial, coeff_monomial]
      simp
    rw [hcoeff] at hc
    exact one_ne_zero hc
  have hc0 : (splitZEquiv R B).coeff 0 = 0 :=
    ((mul_eq_zero.mp hev.symm).resolve_left hX1sq)
  have hdiv : splitZEquiv R B = Polynomial.X * (splitZEquiv R B).divX := by
    have h := Polynomial.X_mul_divX_add (splitZEquiv R B)
    rw [hc0, map_zero, add_zero] at h
    exact h.symm
  have hB' : B = X 2 * (splitZEquiv R).symm (splitZEquiv R B).divX := by
    have hsymm := congrArg (splitZEquiv R).symm hdiv
    simpa [map_mul, splitZEquiv_symm_X] using hsymm
  rw [hB'] at hB
  have hX2 : (X 2 : MvPolynomial (Fin 3) R) ≠ 0 := X_ne_zero 2
  have hmul : X 2 * A =
      X 2 * ((X 0 * X 2 + X 1 ^ 2) * (splitZEquiv R).symm (splitZEquiv R B).divX) := by
    rw [hB]
    ring
  exact ⟨(splitZEquiv R).symm (splitZEquiv R B).divX, mul_left_cancel₀ hX2 hmul⟩

private lemma dvd_of_X_two_pow_mul_dvd_nagataPhi {R : Type*} [CommRing R] [IsDomain R]
    {N : ℕ} {A : MvPolynomial (Fin 3) R} (h : (X 0 * X 2 + X 1 ^ 2) ∣ X 2 ^ N * A) :
    (X 0 * X 2 + X 1 ^ 2) ∣ A := by
  induction N with
  | zero => simpa using h
  | succ N ih =>
    apply ih
    apply dvd_of_X_two_mul_dvd_nagataPhi
    rw [show X 2 * (X 2 ^ N * A) = X 2 ^ (N + 1) * A by ring]
    exact h

/-- Over a field `F` of characteristic zero, a polynomial `φ : MvPolynomial (Fin 3) F` satisfies
`nagataPDEOp φ = 0` if and only if `φ = MvPolynomial.aeval ![X 0 * X 2 + X 1 ^ 2, X 2] p` for
some `p : MvPolynomial (Fin 2) F`. -/
theorem nagataPDEOp_eq_zero_iff_exists_aeval {F : Type*} [Field F] [CharZero F]
    (φ : MvPolynomial (Fin 3) F) :
    nagataPDEOp φ = 0 ↔
      ∃ p : MvPolynomial (Fin 2) F,
        φ = MvPolynomial.aeval
          (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) F) p := by
  refine ⟨fun hpde ↦ ?_, fun ⟨p, hp⟩ ↦ hp ▸ nagataPDEOp_aeval_eq_zero p⟩
  induction hn : φ.totalDegree using Nat.strong_induction_on generalizing φ with
  | ind n ih =>
    let Q : Polynomial F := evalZ φ
    let p₀ : MvPolynomial (Fin 2) F := Polynomial.aeval (X 1 : MvPolynomial (Fin 2) F) Q
    let φ₁ : MvPolynomial (Fin 3) F := φ - Polynomial.aeval (X 2 : MvPolynomial (Fin 3) F) Q
    have hp₀ : MvPolynomial.aeval
          (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) F) p₀ =
        Polynomial.aeval (X 2 : MvPolynomial (Fin 3) F) Q :=
      aeval_nagataInvs_aeval_X_one Q
    by_cases hφ₁ : φ₁ = 0
    · refine ⟨p₀, ?_⟩
      rw [hp₀]
      exact sub_eq_zero.mp hφ₁
    · have hpde₁ : nagataPDEOp φ₁ = 0 := by
        rw [show φ₁ = φ - MvPolynomial.aeval
            (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) F) p₀ by
          rw [hp₀]]
        rw [nagataPDEOp_sub, hpde, nagataPDEOp_aeval_eq_zero, sub_self]
      have heval₁ : evalZ φ₁ = 0 := by
        simp only [φ₁, map_sub]
        have hQ : evalZ (Polynomial.aeval (X 2 : MvPolynomial (Fin 3) F) Q) = Q :=
          evalZ_aeval_X_two Q
        rw [hQ, sub_self]
      have hcurve : substCurve φ₁ = 0 := by
        have hderiv : Polynomial.derivative (substCurve φ₁) = 0 := by
          rw [derivative_substCurve, hpde₁, map_zero]
        have hC := Polynomial.eq_C_of_derivative_eq_zero hderiv
        have hc0 : (substCurve φ₁).coeff 0 = 0 := by
          have hev := eval_zero_substCurve φ₁
          rw [heval₁] at hev
          rw [hC, Polynomial.eval_C] at hev
          exact hev
        rw [hC, hc0, map_zero]
      obtain ⟨N, q, r, hr_vars, hqr⟩ := clear_X_two_div_nagataPhi φ₁
      have hr0 : r = 0 := by
        apply eq_zero_of_notMem_vars_of_substCurve_eq_zero hr_vars
        have hsub := congrArg (substCurve (R := F)) hqr
        rw [map_mul, map_pow, hcurve, mul_zero, map_add, map_mul, substCurve_classicalNagataPhi,
          zero_mul, zero_add] at hsub
        exact hsub.symm
      rw [hr0, add_zero] at hqr
      have hdvd : (X 0 * X 2 + X 1 ^ 2 : MvPolynomial (Fin 3) F) ∣ φ₁ :=
        dvd_of_X_two_pow_mul_dvd_nagataPhi ⟨q, hqr⟩
      obtain ⟨ψ, hψ⟩ := hdvd
      have hphi_ne : (X 0 * X 2 + X 1 ^ 2 : MvPolynomial (Fin 3) F) ≠ 0 := by
        intro h0
        have hc := congrArg (fun f : MvPolynomial (Fin 3) F ↦ f.coeff (Finsupp.single 1 2)) h0
        have hcoeff : (X 0 * X 2 + X 1 ^ 2 : MvPolynomial (Fin 3) F).coeff (Finsupp.single 1 2) =
            1 := by
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
            show (X 0 * X 2 : MvPolynomial (Fin 3) F) =
              monomial (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 2 1) 1 by
              simp [X, monomial_mul_monomial],
            coeff_monomial]
          have hne : Finsupp.single (0 : Fin 3) 1 + Finsupp.single 2 1 ≠ Finsupp.single 1 2 := by
            intro heq
            have h1 := DFunLike.congr_fun heq 1
            simp at h1
          rw [ite_eq_right hne, zero_add, ← one_mul (X 1 ^ 2 : MvPolynomial (Fin 3) F), ← C_1,
            C_mul_X_pow_eq_monomial, coeff_monomial]
          simp
        rw [hcoeff] at hc
        exact one_ne_zero hc
      have hψ_ne : ψ ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hψ
        exact hφ₁ hψ
      have hphi_deg : (X 0 * X 2 + X 1 ^ 2 : MvPolynomial (Fin 3) F).totalDegree = 2 := by
        have hhom : (X 0 * X 2 + X 1 ^ 2 : MvPolynomial (Fin 3) F).IsHomogeneous 2 :=
          ((MvPolynomial.isHomogeneous_X F 0).mul (MvPolynomial.isHomogeneous_X F 2)).add
            ((MvPolynomial.isHomogeneous_X F 1).pow 2)
        exact hhom.totalDegree hphi_ne
      have hφ₁_deg : φ₁.totalDegree ≤ n := by
        dsimp only [φ₁]
        rw [← hn, sub_eq_add_neg]
        refine (MvPolynomial.totalDegree_add _ _).trans ?_
        have hneg : (-Polynomial.aeval (X 2 : MvPolynomial (Fin 3) F) Q).totalDegree =
            (Polynomial.aeval (X 2 : MvPolynomial (Fin 3) F) Q).totalDegree := by
          simp only [MvPolynomial.totalDegree, MvPolynomial.support_neg]
        rw [hneg]
        exact max_le le_rfl (totalDegree_aeval_X_two_evalZ_le φ)
      have hψ_lt : ψ.totalDegree < n := by
        have htot := congrArg MvPolynomial.totalDegree hψ
        rw [MvPolynomial.totalDegree_mul_of_isDomain hphi_ne hψ_ne, hphi_deg] at htot
        omega
      have hpde_ψ : nagataPDEOp ψ = 0 := by
        have hmul_pde : (X 0 * X 2 + X 1 ^ 2) * nagataPDEOp ψ = 0 := by
          calc
            (X 0 * X 2 + X 1 ^ 2) * nagataPDEOp ψ
                = (X 0 * X 2 + X 1 ^ 2) * nagataPDEOp ψ +
                    ψ * nagataPDEOp (X 0 * X 2 + X 1 ^ 2) := by
                  rw [nagataPDEOp_classicalNagataPhi, mul_zero, add_zero]
            _ = nagataPDEOp ((X 0 * X 2 + X 1 ^ 2) * ψ) := (nagataPDEOp_mul _ _).symm
            _ = nagataPDEOp φ₁ := by rw [hψ]
            _ = 0 := hpde₁
        exact (mul_eq_zero.mp hmul_pde).resolve_left hphi_ne
      obtain ⟨q_rec, hq_rec⟩ := ih ψ.totalDegree hψ_lt ψ hpde_ψ rfl
      refine ⟨X 0 * q_rec + p₀, ?_⟩
      rw [map_add, map_mul, aeval_X, Matrix.cons_val_zero, ← hq_rec, ← hψ, hp₀]
      simp only [φ₁]
      ring

end GeneralSolutionTheorem

section HomogeneousStructure

private lemma aeval_monomial_nagataInvs {R : Type*} [CommRing R] (c : R) (d : Fin 2 →₀ ℕ) :
    MvPolynomial.aeval (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) R)
        (monomial d c) =
      C c * (X 0 * X 2 + X 1 ^ 2) ^ d 0 * X 2 ^ d 1 := by
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
  have huniv : d.support ⊆ Finset.univ := Finset.subset_univ _
  rw [Finset.prod_subset huniv fun i _ hi ↦ by rw [Finsupp.notMem_support_iff.mp hi, pow_zero],
    Fin.prod_univ_two, mul_assoc]
  rfl

private lemma isHomogeneous_nagataTerm {R : Type*} [CommRing R] (c : R) (a b : ℕ) :
    (C c * (X 0 * X 2 + X 1 ^ 2 : MvPolynomial (Fin 3) R) ^ a * X 2 ^ b).IsHomogeneous
      (2 * a + b) := by
  have hphi : (X 0 * X 2 + X 1 ^ 2 : MvPolynomial (Fin 3) R).IsHomogeneous 2 :=
    ((MvPolynomial.isHomogeneous_X R 0).mul (MvPolynomial.isHomogeneous_X R 2)).add
      ((MvPolynomial.isHomogeneous_X R 1).pow 2)
  simpa [one_mul] using ((hphi.pow a).C_mul c).mul ((MvPolynomial.isHomogeneous_X R 2).pow b)

private lemma homogeneous_nagata_decomposition {F : Type*} [Field F] [CharZero F]
    {φ : MvPolynomial (Fin 3) F} {m : ℕ} (hφ : φ.IsHomogeneous m) (hpde : nagataPDEOp φ = 0) :
    ∃ p : MvPolynomial (Fin 2) F,
      φ = ∑ d ∈ p.support with 2 * d 0 + d 1 = m,
        C (p.coeff d) * (X 0 * X 2 + X 1 ^ 2) ^ d 0 * X 2 ^ d 1 := by
  obtain ⟨p, hp⟩ := (nagataPDEOp_eq_zero_iff_exists_aeval φ).mp hpde
  refine ⟨p, ?_⟩
  have hsum : φ = ∑ d ∈ p.support,
      C (p.coeff d) * (X 0 * X 2 + X 1 ^ 2) ^ d 0 * X 2 ^ d 1 := by
    conv_lhs => rw [hp, p.as_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ aeval_monomial_nagataInvs (p.coeff d) d
  have hcomp := congrArg (MvPolynomial.homogeneousComponent m) hsum
  rw [MvPolynomial.homogeneousComponent_eq_self hφ, map_sum] at hcomp
  rw [hcomp, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [MvPolynomial.homogeneousComponent_of_mem
    ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
      (isHomogeneous_nagataTerm (p.coeff d) (d 0) (d 1)))]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

/-- Even-degree homogeneous solutions of `nagataPDEOp φ = 0` split as
`C a * (X 0 * X 2 + X 1 ^ 2) ^ n + X 2 * ψ`, where `ψ` is homogeneous of degree `2 * n - 1` and
satisfies `nagataPDEOp ψ = 0`. -/
theorem pr1_even {F : Type*} [Field F] [CharZero F] {φ : MvPolynomial (Fin 3) F} {n : ℕ}
    (hφ : φ.IsHomogeneous (2 * n)) (hpde : nagataPDEOp φ = 0) :
    ∃ (a : F) (ψ : MvPolynomial (Fin 3) F),
      ψ.IsHomogeneous (2 * n - 1) ∧ nagataPDEOp ψ = 0 ∧
        φ = C a * (X 0 * X 2 + X 1 ^ 2) ^ n + X 2 * ψ := by
  obtain ⟨p, hdecomp⟩ := homogeneous_nagata_decomposition hφ hpde
  let s₀ : Fin 2 →₀ ℕ := Finsupp.single 0 n
  let a : F := p.coeff s₀
  let S := {d ∈ p.support | 2 * d 0 + d 1 = 2 * n}
  let term : (Fin 2 →₀ ℕ) → MvPolynomial (Fin 3) F := fun d ↦
    C (p.coeff d) * (X 0 * X 2 + X 1 ^ 2) ^ d 0 * X 2 ^ d 1
  let ψ : MvPolynomial (Fin 3) F :=
    ∑ d ∈ S with d 1 ≠ 0, C (p.coeff d) * (X 0 * X 2 + X 1 ^ 2) ^ d 0 * X 2 ^ (d 1 - 1)
  have hS_split : (∑ d ∈ S, term d) =
      (∑ d ∈ S with d 1 = 0, term d) + (∑ d ∈ S with d 1 ≠ 0, term d) :=
    (Finset.sum_filter_add_sum_filter_not S (fun d ↦ d 1 = 0) term).symm
  have hzero_term : (∑ d ∈ S with d 1 = 0, term d) = C a * (X 0 * X 2 + X 1 ^ 2) ^ n := by
    have hsub : {d ∈ S | d 1 = 0} ⊆ {s₀} := by
      intro d hd
      simp only [Finset.mem_filter, S, Finset.mem_singleton] at hd ⊢
      ext i
      fin_cases i
      · simp [s₀]
        omega
      · simp [s₀, hd.2]
    by_cases hs₀ : s₀ ∈ {d ∈ S | d 1 = 0}
    · have heq_set : {d ∈ S | d 1 = 0} = {s₀} :=
        Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hs₀)
      rw [heq_set, Finset.sum_singleton]
      have hs0 : s₀ 0 = n := by simp [s₀]
      have hs1 : s₀ 1 = 0 := by simp [s₀]
      simp only [term, hs0, hs1, pow_zero, mul_one]
      rfl
    · have hempty : {d ∈ S | d 1 = 0} = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro d hd
        have hds := hsub hd
        rw [Finset.mem_singleton] at hds
        exact hs₀ (hds ▸ hd)
      have ha0 : a = 0 := by
        by_contra hane
        apply hs₀
        simp only [Finset.mem_filter, S, MvPolynomial.mem_support_iff, s₀]
        exact ⟨⟨hane, by simp⟩, by simp⟩
      rw [hempty, Finset.sum_empty, ha0, map_zero, zero_mul]
  have hnonzero_term : (∑ d ∈ S with d 1 ≠ 0, term d) = X 2 * ψ := by
    simp only [ψ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd1 : d 1 ≠ 0 := (Finset.mem_filter.mp hd).2
    have hpow : (X 2 : MvPolynomial (Fin 3) F) ^ d 1 =
        (X 2 : MvPolynomial (Fin 3) F) ^ (d 1 - 1) * X 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hd1), pow_succ]
    simp only [term]
    rw [hpow]
    ring
  have hphi_eq : φ = C a * (X 0 * X 2 + X 1 ^ 2) ^ n + X 2 * ψ := by
    calc
      φ = ∑ d ∈ S, term d := hdecomp
      _ = (∑ d ∈ S with d 1 = 0, term d) + (∑ d ∈ S with d 1 ≠ 0, term d) := hS_split
      _ = C a * (X 0 * X 2 + X 1 ^ 2) ^ n + X 2 * ψ :=
          congrArg₂ (· + ·) hzero_term hnonzero_term
  have hψ_hom : ψ.IsHomogeneous (2 * n - 1) := by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd ↦ ?_
    have hdS := Finset.mem_filter.mp hd
    have hdeg_d := (Finset.mem_filter.mp hdS.1).2
    have hd1 : d 1 ≠ 0 := hdS.2
    have hdeg_eq : 2 * d 0 + (d 1 - 1) = 2 * n - 1 := by omega
    rw [← hdeg_eq]
    exact isHomogeneous_nagataTerm (p.coeff d) (d 0) (d 1 - 1)
  have hψ_pde : nagataPDEOp ψ = 0 := by
    have hpde_lead : nagataPDEOp (C a * (X 0 * X 2 + X 1 ^ 2) ^ n) = 0 := by
      rw [nagataPDEOp_mul, nagataPDEOp_C, mul_zero, add_zero, nagataPDEOp_pow,
        nagataPDEOp_classicalNagataPhi, mul_zero, mul_zero]
    have hmul0 : X 2 * nagataPDEOp ψ = 0 := by
      have hpde' := hpde
      rw [hphi_eq, nagataPDEOp_add, hpde_lead, zero_add, nagataPDEOp_X_two_mul] at hpde'
      exact hpde'
    exact (mul_eq_zero.mp hmul0).resolve_left (X_ne_zero 2)
  exact ⟨a, ψ, hψ_hom, hψ_pde, hphi_eq⟩

/-- Odd-degree homogeneous solutions of `nagataPDEOp φ = 0` factor as `X 2 * ψ`, where `ψ` is
homogeneous of degree `2 * n` and satisfies `nagataPDEOp ψ = 0`. -/
theorem pr1_odd {F : Type*} [Field F] [CharZero F] {φ : MvPolynomial (Fin 3) F} {n : ℕ}
    (hφ : φ.IsHomogeneous (2 * n + 1)) (hpde : nagataPDEOp φ = 0) :
    ∃ ψ : MvPolynomial (Fin 3) F,
      ψ.IsHomogeneous (2 * n) ∧ nagataPDEOp ψ = 0 ∧ φ = X 2 * ψ := by
  obtain ⟨p, hdecomp⟩ := homogeneous_nagata_decomposition hφ hpde
  let S := {d ∈ p.support | 2 * d 0 + d 1 = 2 * n + 1}
  let ψ : MvPolynomial (Fin 3) F :=
    ∑ d ∈ S, C (p.coeff d) * (X 0 * X 2 + X 1 ^ 2) ^ d 0 * X 2 ^ (d 1 - 1)
  have hphi_eq : φ = X 2 * ψ := by
    rw [hdecomp]
    simp only [ψ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdeg_d := (Finset.mem_filter.mp hd).2
    have hd1 : d 1 ≠ 0 := by omega
    have hpow : (X 2 : MvPolynomial (Fin 3) F) ^ d 1 =
        (X 2 : MvPolynomial (Fin 3) F) ^ (d 1 - 1) * X 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hd1), pow_succ]
    rw [hpow]
    ring
  have hψ_hom : ψ.IsHomogeneous (2 * n) := by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd ↦ ?_
    have hdeg_d := (Finset.mem_filter.mp hd).2
    have hdeg_eq : 2 * d 0 + (d 1 - 1) = 2 * n := by omega
    rw [← hdeg_eq]
    exact isHomogeneous_nagataTerm (p.coeff d) (d 0) (d 1 - 1)
  have hψ_pde : nagataPDEOp ψ = 0 := by
    have hmul0 : X 2 * nagataPDEOp ψ = 0 := by
      have hpde' := hpde
      rw [hphi_eq, nagataPDEOp_X_two_mul] at hpde'
      exact hpde'
    exact (mul_eq_zero.mp hmul0).resolve_left (X_ne_zero 2)
  exact ⟨ψ, hψ_hom, hψ_pde, hphi_eq⟩

end HomogeneousStructure

section MainCharacterization

/-- Over a field `F` of characteristic zero, the Nagata map `nagataMap φ` has a nonzero constant
Jacobian determinant if and only if it admits a polynomial inverse. -/
theorem exists_ne_zero_det_jacobianMatrix_nagataMap_iff_hasPolyInverse {F : Type*} [Field F]
    [CharZero F] (φ : MvPolynomial (Fin 3) F) :
    (∃ c : F, c ≠ 0 ∧ (MvPolynomial.jacobianMatrix (nagataMap φ)).det = MvPolynomial.C c) ↔
      MvPolynomial.HasPolyInverse (nagataMap φ) := by
  constructor
  · intro hdet
    rw [exists_ne_zero_det_jacobianMatrix_nagataMap_iff_nagataPDEOp] at hdet
    obtain ⟨p, hp⟩ := (nagataPDEOp_eq_zero_iff_exists_aeval φ).mp hdet
    rw [hp, MvPolynomial.hasPolyInverse_def]
    exact ⟨_, isPolyInverse_nagataMap_of_eq_aeval p⟩
  · intro hinv
    obtain ⟨hC, hu⟩ := hinv.det_jacobianMatrix_eq_C
    exact ⟨_, hu.ne_zero, hC⟩

/-- If `nagataMap φ` has a nonzero constant Jacobian determinant over a characteristic-zero field
`F`, then `φ = MvPolynomial.aeval ![X 0 * X 2 + X 1 ^ 2, X 2] p` for some `p` and `nagataInvMap φ`
is a two-sided polynomial inverse of `nagataMap φ`. -/
theorem exists_aeval_and_isPolyInverse_of_det_jacobianMatrix {F : Type*} [Field F] [CharZero F]
    {φ : MvPolynomial (Fin 3) F}
    (hdet : ∃ c : F, c ≠ 0 ∧ (MvPolynomial.jacobianMatrix (nagataMap φ)).det = MvPolynomial.C c) :
    ∃ p : MvPolynomial (Fin 2) F,
      φ = MvPolynomial.aeval (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) F) p ∧
        MvPolynomial.IsPolyInverse (nagataMap φ) (nagataInvMap φ) := by
  rw [exists_ne_zero_det_jacobianMatrix_nagataMap_iff_nagataPDEOp] at hdet
  obtain ⟨p, hp⟩ := (nagataPDEOp_eq_zero_iff_exists_aeval φ).mp hdet
  refine ⟨p, hp, ?_⟩
  rw [hp]
  exact isPolyInverse_nagataMap_of_eq_aeval p

/-- If `nagataMap φ` has a polynomial inverse over a characteristic-zero field `F`, then
`φ = MvPolynomial.aeval ![X 0 * X 2 + X 1 ^ 2, X 2] p` for some `p` and `nagataInvMap φ` is a
two-sided polynomial inverse of `nagataMap φ`. -/
theorem exists_aeval_and_isPolyInverse_of_hasPolyInverse {F : Type*} [Field F] [CharZero F]
    {φ : MvPolynomial (Fin 3) F} (hinv : MvPolynomial.HasPolyInverse (nagataMap φ)) :
    ∃ p : MvPolynomial (Fin 2) F,
      φ = MvPolynomial.aeval (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) F) p ∧
        MvPolynomial.IsPolyInverse (nagataMap φ) (nagataInvMap φ) :=
  exists_aeval_and_isPolyInverse_of_det_jacobianMatrix
    ((exists_ne_zero_det_jacobianMatrix_nagataMap_iff_hasPolyInverse φ).mpr hinv)

/-- Over any commutative ring `R`, `nagataMap φ` has a polynomial inverse if and only if
`nagataAlgHom φ` is the underlying homomorphism of an `R`-algebra automorphism of
`MvPolynomial (Fin 3) R`. -/
theorem hasPolyInverse_nagataMap_iff_exists_algEquiv {R : Type*} [CommRing R]
    (φ : MvPolynomial (Fin 3) R) :
    MvPolynomial.HasPolyInverse (nagataMap φ) ↔
      ∃ e : MvPolynomial (Fin 3) R ≃ₐ[R] MvPolynomial (Fin 3) R,
        e.toAlgHom = nagataAlgHom φ := by
  rw [MvPolynomial.hasPolyInverse_iff_exists_algEquiv]
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e, MvPolynomial.algHom_ext fun i ↦ ?_⟩
    simp [he i]
  · rintro ⟨e, he⟩
    refine ⟨e, fun i ↦ ?_⟩
    simpa using AlgHom.congr_fun he (X i)

/-- Over a field `F` of characteristic zero, `(MvPolynomial.jacobianMatrix (nagataMap φ)).det` is a
nonzero constant polynomial if and only if `nagataAlgHom φ` comes from an `F`-algebra automorphism
of `MvPolynomial (Fin 3) F`. -/
theorem exists_ne_zero_det_jacobianMatrix_nagataMap_iff_exists_algEquiv {F : Type*} [Field F]
    [CharZero F] (φ : MvPolynomial (Fin 3) F) :
    (∃ c : F, c ≠ 0 ∧ (MvPolynomial.jacobianMatrix (nagataMap φ)).det = MvPolynomial.C c) ↔
      ∃ e : MvPolynomial (Fin 3) F ≃ₐ[F] MvPolynomial (Fin 3) F,
        e.toAlgHom = nagataAlgHom φ :=
  (exists_ne_zero_det_jacobianMatrix_nagataMap_iff_hasPolyInverse φ).trans
    (hasPolyInverse_nagataMap_iff_exists_algEquiv φ)

end MainCharacterization

end Papers.arxiv_2401_12523
