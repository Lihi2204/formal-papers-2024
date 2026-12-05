module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kálmán Liptai, László Németh, Tamás
   Szakács, László Szalay, "On certain Fibonacci representations", arXiv:2403.15053,
   https://arxiv.org/abs/2403.15053. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_15053.NormalForm
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.LinearRecurrence.ClosedForm

/-!
# General Binet Representation and Characteristic Polynomials

This module formalizes Section 2.1 of Kálmán Liptai, László Németh, Tamás Szakács, and László
Szalay, *"On certain Fibonacci representations"* (`arXiv:2403.15053`), in Lean with standard
axioms.

For any finite polynomial-Fibonacci linear combination
`w_n = ∑ t : Fin s, p_t(n) F_{n - j_t}`, expanding `F_{n - j_t}` via Binet's formula expresses
`w_n` as `q_\varphi(n) \varphi^n - q_\psi(n) \psi^n` for explicit coefficient polynomials `qPhi j p`
and `qPsi j p` over `ℝ` (and `qPhiComplex j p`, `qPsiComplex j p` over `ℂ`). The associated
characteristic polynomial `charPolyBinet (qPhi j p) (qPsi j p)` has degree
`deg qPhi + deg qPsi + 2`, factors into a power of `X ^ 2 - X - 1` times at most one residual
linear factor, and annihilates `w_n` on `ℕ`.

We also formalize the counterexample over `ℝ` showing that `deg qPhi` and `deg qPsi` can differ
when the input polynomials have irrational coefficients in `ℚ(√5)`, and prove via embeddings of
`QuadraticAlgebra ℚ 1 1` into `ℝ` that when all input polynomials have rational coefficients,
`qPhi` and `qPsi` are conjugate images of a single polynomial `qQuad j p` over `ℚ(√5)` and hence
have equal degrees, making `charPolyBinet` a pure power of `X ^ 2 - X - 1`.

## Main declarations

* `qPhi`, `qPsi`, `qPhiComplex`, `qPsiComplex`: Binet coefficient polynomials over `ℝ` and `ℂ`, with
  `_def` and `@[simp, grind =] _apply` lemmas.
* `fibPolyCombo_eq_binet`, `fibPolyCombo_complex_eq_binet`: general Binet polynomial decomposition
  over `ℝ` and `ℂ`.
* `charPolyBinet`, `charPolyBinet_monic`, `natDegree_charPolyBinet`, `charPolyBinet_eq_fib_mul`,
  `min_sub_eq_zero_or`, `isSolution_ofMonic_charPolyBinet`: characteristic polynomial, degree,
  factorization, and annihilation of `fibPolyCombo` over `ℝ`.
* `charPolyBinetComplex`, `charPolyBinetComplex_monic`, `natDegree_charPolyBinetComplex`,
  `charPolyBinetComplex_eq_fib_mul`, `isSolution_ofMonic_charPolyBinetComplex_binet`,
  `isSolution_ofMonic_charPolyBinetComplex`: characteristic polynomial, degree, factorization,
  and annihilation of `fibPolyCombo` over `ℂ`.
* `unequalDegShifts`, `unequalDegPolys`, `qPhi_unequalDeg`, `qPsi_unequalDeg`,
  `fibPolyCombo_unequalDeg`, `natDegree_qPhi_unequalDeg_ne`: counterexample over `ℝ` with
  `deg qPhi = 0 ≠ 1 = deg qPsi`.
* `quadToRealPhi`, `quadToRealPsi`, `quadToRealPhi_injective`, `quadToRealPsi_injective`,
  `sqrt5Quad`, `omegaInv`, `sqrt5QuadInv`, `qQuad`, `qPhi_eq_map_qQuad`, `qPsi_eq_neg_map_qQuad`:
  quadratic field embeddings and `ℚ(√5)[X]` representation for rational input polynomials.
* `degree_qPhi_eq_qPsi`, `natDegree_qPhi_eq_qPsi`, `natDegree_charPolyBinet_rat`,
  `charPolyBinet_rat_eq`: degree equality and simplified characteristic polynomial over `ℚ`.

## Source correspondence

* Section 2.1 (`eq:genw`): `qPhi`, `qPsi`, `qPhiComplex`, `qPsiComplex`, `fibPolyCombo_eq_binet`,
  `fibPolyCombo_complex_eq_binet`
* Section 2.1 (characteristic polynomial and recurrence order over `ℝ` and `ℂ`): `charPolyBinet`,
  `charPolyBinet_monic`, `natDegree_charPolyBinet`, `charPolyBinet_eq_fib_mul`,
  `min_sub_eq_zero_or`, `isSolution_ofMonic_charPolyBinet`, `charPolyBinetComplex`,
  `charPolyBinetComplex_monic`, `natDegree_charPolyBinetComplex`,
  `charPolyBinetComplex_eq_fib_mul`, `isSolution_ofMonic_charPolyBinetComplex`
* Section 2.1 (non-equal degree example over `ℝ`): `unequalDegShifts`, `unequalDegPolys`,
  `qPhi_unequalDeg`, `qPsi_unequalDeg`, `fibPolyCombo_unequalDeg`, `natDegree_qPhi_unequalDeg_ne`
* Section 2.1 (`ℚ(\alpha)[x]` membership and equal-degree theorem for rational polynomials):
  `quadToRealPhi`, `quadToRealPsi`, `quadToRealPhi_injective`, `quadToRealPsi_injective`,
  `qQuad`, `qPhi_eq_map_qQuad`, `qPsi_eq_neg_map_qQuad`, `degree_qPhi_eq_qPsi`,
  `natDegree_qPhi_eq_qPsi`, `natDegree_charPolyBinet_rat`, `charPolyBinet_rat_eq`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_15053

open Finset Polynomial
open scoped QuadraticAlgebra

/-! ### Binet polynomial decomposition over `ℝ` and `ℂ` -/

/-- Binet coefficient polynomial for `Real.goldenRatio` associated to shifts `j` and real
polynomials `p`, given by `∑ t : Fin s, C ((√5 * Real.goldenRatio ^ j t)⁻¹) * p t`. -/
noncomputable def qPhi {s : ℕ} (j : Fin s → ℕ) (p : Fin s → ℝ[X]) : ℝ[X] :=
  ∑ t : Fin s, Polynomial.C ((√5 * Real.goldenRatio ^ j t)⁻¹) * p t

/-- Defining equation for `qPhi`. -/
theorem qPhi_def {s : ℕ} (j : Fin s → ℕ) (p : Fin s → ℝ[X]) :
    qPhi j p = ∑ t : Fin s, Polynomial.C ((√5 * Real.goldenRatio ^ j t)⁻¹) * p t :=
  rfl

/-- Pointwise polynomial evaluation formula for `qPhi`. -/
@[simp, grind =]
theorem qPhi_apply {s : ℕ} (j : Fin s → ℕ) (p : Fin s → ℝ[X]) (x : ℝ) :
    (qPhi j p).eval x = ∑ t : Fin s, (p t).eval x / (√5 * Real.goldenRatio ^ j t) := by
  simp only [qPhi, eval_finsetSum, eval_mul, eval_C, div_eq_inv_mul]

/-- Binet coefficient polynomial for `Real.goldenConj` associated to shifts `j` and real
polynomials `p`, given by `∑ t : Fin s, C ((√5 * Real.goldenConj ^ j t)⁻¹) * p t`. -/
noncomputable def qPsi {s : ℕ} (j : Fin s → ℕ) (p : Fin s → ℝ[X]) : ℝ[X] :=
  ∑ t : Fin s, Polynomial.C ((√5 * Real.goldenConj ^ j t)⁻¹) * p t

/-- Defining equation for `qPsi`. -/
theorem qPsi_def {s : ℕ} (j : Fin s → ℕ) (p : Fin s → ℝ[X]) :
    qPsi j p = ∑ t : Fin s, Polynomial.C ((√5 * Real.goldenConj ^ j t)⁻¹) * p t :=
  rfl

/-- Pointwise polynomial evaluation formula for `qPsi`. -/
@[simp, grind =]
theorem qPsi_apply {s : ℕ} (j : Fin s → ℕ) (p : Fin s → ℝ[X]) (x : ℝ) :
    (qPsi j p).eval x = ∑ t : Fin s, (p t).eval x / (√5 * Real.goldenConj ^ j t) := by
  simp only [qPsi, eval_finsetSum, eval_mul, eval_C, div_eq_inv_mul]

/-- Binet coefficient polynomial for `(Real.goldenRatio : ℂ)` associated to shifts `j` and
complex polynomials `p`. -/
noncomputable def qPhiComplex {s : ℕ} (j : Fin s → ℕ) (p : Fin s → ℂ[X]) : ℂ[X] :=
  ∑ t : Fin s, Polynomial.C (((√5 : ℂ) * (Real.goldenRatio : ℂ) ^ j t)⁻¹) * p t

/-- Defining equation for `qPhiComplex`. -/
theorem qPhiComplex_def {s : ℕ} (j : Fin s → ℕ) (p : Fin s → ℂ[X]) :
    qPhiComplex j p =
      ∑ t : Fin s, Polynomial.C (((√5 : ℂ) * (Real.goldenRatio : ℂ) ^ j t)⁻¹) * p t :=
  rfl

/-- Pointwise polynomial evaluation formula for `qPhiComplex`. -/
@[simp, grind =]
theorem qPhiComplex_apply {s : ℕ} (j : Fin s → ℕ) (p : Fin s → ℂ[X]) (z : ℂ) :
    (qPhiComplex j p).eval z =
      ∑ t : Fin s, (p t).eval z / ((√5 : ℂ) * (Real.goldenRatio : ℂ) ^ j t) := by
  simp only [qPhiComplex, eval_finsetSum, eval_mul, eval_C, div_eq_inv_mul]

/-- Binet coefficient polynomial for `(Real.goldenConj : ℂ)` associated to shifts `j` and
complex polynomials `p`. -/
noncomputable def qPsiComplex {s : ℕ} (j : Fin s → ℕ) (p : Fin s → ℂ[X]) : ℂ[X] :=
  ∑ t : Fin s, Polynomial.C (((√5 : ℂ) * (Real.goldenConj : ℂ) ^ j t)⁻¹) * p t

/-- Defining equation for `qPsiComplex`. -/
theorem qPsiComplex_def {s : ℕ} (j : Fin s → ℕ) (p : Fin s → ℂ[X]) :
    qPsiComplex j p =
      ∑ t : Fin s, Polynomial.C (((√5 : ℂ) * (Real.goldenConj : ℂ) ^ j t)⁻¹) * p t :=
  rfl

/-- Pointwise polynomial evaluation formula for `qPsiComplex`. -/
@[simp, grind =]
theorem qPsiComplex_apply {s : ℕ} (j : Fin s → ℕ) (p : Fin s → ℂ[X]) (z : ℂ) :
    (qPsiComplex j p).eval z =
      ∑ t : Fin s, (p t).eval z / ((√5 : ℂ) * (Real.goldenConj : ℂ) ^ j t) := by
  simp only [qPsiComplex, eval_finsetSum, eval_mul, eval_C, div_eq_inv_mul]

/-- General Binet polynomial representation of `fibPolyCombo` over `ℝ`:
`fibPolyCombo j p n = (qPhi j p).eval n * Real.goldenRatio ^ n -
(qPsi j p).eval n * Real.goldenConj ^ n`. -/
theorem fibPolyCombo_eq_binet {s : ℕ} (j : Fin s → ℕ) (p : Fin s → ℝ[X]) (n : ℤ) :
    fibPolyCombo j p n =
      (qPhi j p).eval (n : ℝ) * Real.goldenRatio ^ n -
        (qPsi j p).eval (n : ℝ) * Real.goldenConj ^ n := by
  rw [fibPolyCombo_apply, qPhi_apply, qPsi_apply, Finset.sum_mul, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Real.coe_intFib_eq (n - j t), zpow_sub₀ Real.goldenRatio_ne_zero,
    zpow_sub₀ Real.goldenConj_ne_zero, zpow_natCast, zpow_natCast]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private theorem complex_coe_intFib_eq (n : ℤ) :
    (Int.fib n : ℂ) =
      ((Real.goldenRatio : ℂ) ^ n - (Real.goldenConj : ℂ) ^ n) / (√5 : ℂ) := by
  have h := congrArg Complex.ofRealHom (Real.coe_intFib_eq n)
  simpa using h

/-- General Binet polynomial representation of `fibPolyCombo` over `ℂ`:
`fibPolyCombo j p n = (qPhiComplex j p).eval n * (Real.goldenRatio : ℂ) ^ n -
(qPsiComplex j p).eval n * (Real.goldenConj : ℂ) ^ n`. -/
theorem fibPolyCombo_complex_eq_binet {s : ℕ} (j : Fin s → ℕ) (p : Fin s → ℂ[X]) (n : ℤ) :
    fibPolyCombo j p n =
      (qPhiComplex j p).eval (n : ℂ) * (Real.goldenRatio : ℂ) ^ n -
        (qPsiComplex j p).eval (n : ℂ) * (Real.goldenConj : ℂ) ^ n := by
  rw [fibPolyCombo_apply, qPhiComplex_apply, qPsiComplex_apply, Finset.sum_mul, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hφ : (Real.goldenRatio : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.goldenRatio_ne_zero
  have hψ : (Real.goldenConj : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.goldenConj_ne_zero
  rw [complex_coe_intFib_eq (n - j t), zpow_sub₀ hφ, zpow_sub₀ hψ, zpow_natCast, zpow_natCast]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-! ### Characteristic polynomial and recurrence annihilation -/

/-- Characteristic polynomial `(X - C Real.goldenRatio) ^ (q₁.natDegree + 1) *
(X - C Real.goldenConj) ^ (q₂.natDegree + 1)` associated with Binet coefficient polynomials
`q₁, q₂ : ℝ[X]`. -/
noncomputable def charPolyBinet (q₁ q₂ : ℝ[X]) : ℝ[X] :=
  (X - Polynomial.C Real.goldenRatio) ^ (q₁.natDegree + 1) *
    (X - Polynomial.C Real.goldenConj) ^ (q₂.natDegree + 1)

/-- Defining equation for `charPolyBinet`. -/
theorem charPolyBinet_def (q₁ q₂ : ℝ[X]) :
    charPolyBinet q₁ q₂ =
      (X - Polynomial.C Real.goldenRatio) ^ (q₁.natDegree + 1) *
        (X - Polynomial.C Real.goldenConj) ^ (q₂.natDegree + 1) :=
  rfl

/-- `charPolyBinet q₁ q₂` is monic for all `q₁, q₂ : ℝ[X]`. -/
theorem charPolyBinet_monic (q₁ q₂ : ℝ[X]) : (charPolyBinet q₁ q₂).Monic := by
  rw [charPolyBinet_def]
  exact ((Polynomial.monic_X_sub_C Real.goldenRatio).pow _).mul
    ((Polynomial.monic_X_sub_C Real.goldenConj).pow _)

/-- The degree of `charPolyBinet q₁ q₂` equals `q₁.natDegree + q₂.natDegree + 2`. -/
theorem natDegree_charPolyBinet (q₁ q₂ : ℝ[X]) :
    (charPolyBinet q₁ q₂).natDegree = q₁.natDegree + q₂.natDegree + 2 := by
  rw [charPolyBinet_def]
  have h1 : ((X - Polynomial.C Real.goldenRatio) ^ (q₁.natDegree + 1)).Monic :=
    (Polynomial.monic_X_sub_C Real.goldenRatio).pow _
  have h2 : ((X - Polynomial.C Real.goldenConj) ^ (q₂.natDegree + 1)).Monic :=
    (Polynomial.monic_X_sub_C Real.goldenConj).pow _
  rw [h1.natDegree_mul' h2.ne_zero, (Polynomial.monic_X_sub_C Real.goldenRatio).natDegree_pow,
    (Polynomial.monic_X_sub_C Real.goldenConj).natDegree_pow,
    Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  omega

private theorem X_sub_goldenRatio_mul_X_sub_goldenConj :
    (X - Polynomial.C Real.goldenRatio) * (X - Polynomial.C Real.goldenConj) =
      X ^ 2 - X - 1 := by
  calc
    (X - Polynomial.C Real.goldenRatio) * (X - Polynomial.C Real.goldenConj)
      = X ^ 2 - (Polynomial.C Real.goldenRatio + Polynomial.C Real.goldenConj) * X +
          Polynomial.C (Real.goldenRatio * Real.goldenConj) := by
        simp only [Polynomial.C_mul]
        ring
    _ = X ^ 2 - Polynomial.C (Real.goldenRatio + Real.goldenConj) * X +
          Polynomial.C (Real.goldenRatio * Real.goldenConj) := by
        rw [← Polynomial.C_add]
    _ = X ^ 2 - X - 1 := by
        rw [Real.goldenRatio_add_goldenConj, Real.goldenRatio_mul_goldenConj,
          Polynomial.C_1, Polynomial.C_neg, Polynomial.C_1]
        ring

/-- Factorization of `charPolyBinet q₁ q₂` into a power of `X ^ 2 - X - 1` and residual linear
factors in `Real.goldenRatio` and `Real.goldenConj`. -/
theorem charPolyBinet_eq_fib_mul (q₁ q₂ : ℝ[X]) :
    charPolyBinet q₁ q₂ =
      (X ^ 2 - X - 1) ^ (min q₁.natDegree q₂.natDegree + 1) *
        (X - Polynomial.C Real.goldenRatio) ^
          (q₁.natDegree - min q₁.natDegree q₂.natDegree) *
        (X - Polynomial.C Real.goldenConj) ^
          (q₂.natDegree - min q₁.natDegree q₂.natDegree) := by
  set m := min q₁.natDegree q₂.natDegree
  have hm1 : m ≤ q₁.natDegree := min_le_left _ _
  have hm2 : m ≤ q₂.natDegree := min_le_right _ _
  have h1 : q₁.natDegree + 1 = (m + 1) + (q₁.natDegree - m) := by omega
  have h2 : q₂.natDegree + 1 = (m + 1) + (q₂.natDegree - m) := by omega
  rw [charPolyBinet_def, h1, h2, pow_add _ (m + 1), pow_add _ (m + 1)]
  calc
    ((X - Polynomial.C Real.goldenRatio) ^ (m + 1) *
        (X - Polynomial.C Real.goldenRatio) ^ (q₁.natDegree - m)) *
      ((X - Polynomial.C Real.goldenConj) ^ (m + 1) *
        (X - Polynomial.C Real.goldenConj) ^ (q₂.natDegree - m))
      = ((X - Polynomial.C Real.goldenRatio) *
          (X - Polynomial.C Real.goldenConj)) ^ (m + 1) *
        (X - Polynomial.C Real.goldenRatio) ^ (q₁.natDegree - m) *
        (X - Polynomial.C Real.goldenConj) ^ (q₂.natDegree - m) := by
        rw [mul_pow]
        ring
    _ = (X ^ 2 - X - 1) ^ (m + 1) *
        (X - Polynomial.C Real.goldenRatio) ^ (q₁.natDegree - m) *
        (X - Polynomial.C Real.goldenConj) ^ (q₂.natDegree - m) := by
        rw [X_sub_goldenRatio_mul_X_sub_goldenConj]

/-- At least one of the residual exponents `q₁.natDegree - min q₁.natDegree q₂.natDegree` or
`q₂.natDegree - min q₁.natDegree q₂.natDegree` vanishes. -/
theorem min_sub_eq_zero_or (q₁ q₂ : ℝ[X]) :
    q₁.natDegree - min q₁.natDegree q₂.natDegree = 0 ∨
      q₂.natDegree - min q₁.natDegree q₂.natDegree = 0 := by
  omega

private theorem isSolution_ofMonic_term {K : Type*} [Field K] {P q : K[X]} {θ : K}
    (hP : P.Monic) (hdvd : (X - Polynomial.C θ) ^ (q.natDegree + 1) ∣ P) :
    (LinearRecurrence.ofMonic P).IsSolution (fun n : ℕ ↦ q.eval (n : K) * θ ^ n) := by
  have hmult : q.natDegree + 1 ≤ P.rootMultiplicity θ :=
    (Polynomial.le_rootMultiplicity_iff hP.ne_zero).mpr hdvd
  have hdeg :
      q.degree < ((LinearRecurrence.ofMonic P).charPoly.rootMultiplicity θ : WithBot ℕ) := by
    rw [LinearRecurrence.charPoly_ofMonic hP]
    calc
      q.degree ≤ (q.natDegree : WithBot ℕ) := Polynomial.degree_le_natDegree
      _ < ((q.natDegree + 1 : ℕ) : WithBot ℕ) := WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)
      _ ≤ (P.rootMultiplicity θ : WithBot ℕ) := WithBot.coe_le_coe.mpr hmult
  exact (LinearRecurrence.ofMonic P).isSolution_eval_mul_pow hdeg

/-- Any Binet-form sequence `n ↦ q₁.eval n * Real.goldenRatio ^ n -
q₂.eval n * Real.goldenConj ^ n` solves `LinearRecurrence.ofMonic (charPolyBinet q₁ q₂)`. -/
theorem isSolution_ofMonic_charPolyBinet_binet (q₁ q₂ : ℝ[X]) :
    (LinearRecurrence.ofMonic (charPolyBinet q₁ q₂)).IsSolution
      (fun n : ℕ ↦ q₁.eval (n : ℝ) * Real.goldenRatio ^ n -
        q₂.eval (n : ℝ) * Real.goldenConj ^ n) := by
  set E := LinearRecurrence.ofMonic (charPolyBinet q₁ q₂)
  have hmonic : (charPolyBinet q₁ q₂).Monic := charPolyBinet_monic q₁ q₂
  have h1 : E.IsSolution (fun n : ℕ ↦ q₁.eval (n : ℝ) * Real.goldenRatio ^ n) :=
    isSolution_ofMonic_term hmonic (dvd_mul_right _ _)
  have h2 : E.IsSolution (fun n : ℕ ↦ q₂.eval (n : ℝ) * Real.goldenConj ^ n) :=
    isSolution_ofMonic_term hmonic (dvd_mul_left _ _)
  exact (E.is_sol_iff_mem_solSpace _).mpr
    (E.solSpace.sub_mem ((E.is_sol_iff_mem_solSpace _).mp h1)
      ((E.is_sol_iff_mem_solSpace _).mp h2))

/-- The sequence `n ↦ fibPolyCombo j p n` solves the homogeneous linear recurrence of order
`(qPhi j p).natDegree + (qPsi j p).natDegree + 2` with characteristic polynomial
`charPolyBinet (qPhi j p) (qPsi j p)`. -/
theorem isSolution_ofMonic_charPolyBinet {s : ℕ} (j : Fin s → ℕ) (p : Fin s → ℝ[X]) :
    (LinearRecurrence.ofMonic (charPolyBinet (qPhi j p) (qPsi j p))).IsSolution
      (fun n : ℕ ↦ fibPolyCombo j p n) := by
  have hfun : (fun n : ℕ ↦ fibPolyCombo j p n) =
      (fun n : ℕ ↦ (qPhi j p).eval (n : ℝ) * Real.goldenRatio ^ n -
        (qPsi j p).eval (n : ℝ) * Real.goldenConj ^ n) := by
    funext n
    simpa only [Int.cast_natCast, zpow_natCast] using fibPolyCombo_eq_binet j p n
  rw [hfun]
  exact isSolution_ofMonic_charPolyBinet_binet (qPhi j p) (qPsi j p)

/-- Complex characteristic polynomial `(X - C (Real.goldenRatio : ℂ)) ^ (q₁.natDegree + 1) *
(X - C (Real.goldenConj : ℂ)) ^ (q₂.natDegree + 1)` associated with `q₁, q₂ : ℂ[X]`. -/
noncomputable def charPolyBinetComplex (q₁ q₂ : ℂ[X]) : ℂ[X] :=
  (X - Polynomial.C (Real.goldenRatio : ℂ)) ^ (q₁.natDegree + 1) *
    (X - Polynomial.C (Real.goldenConj : ℂ)) ^ (q₂.natDegree + 1)

/-- Defining equation for `charPolyBinetComplex`. -/
theorem charPolyBinetComplex_def (q₁ q₂ : ℂ[X]) :
    charPolyBinetComplex q₁ q₂ =
      (X - Polynomial.C (Real.goldenRatio : ℂ)) ^ (q₁.natDegree + 1) *
        (X - Polynomial.C (Real.goldenConj : ℂ)) ^ (q₂.natDegree + 1) :=
  rfl

/-- `charPolyBinetComplex q₁ q₂` is monic for all `q₁, q₂ : ℂ[X]`. -/
theorem charPolyBinetComplex_monic (q₁ q₂ : ℂ[X]) : (charPolyBinetComplex q₁ q₂).Monic := by
  rw [charPolyBinetComplex_def]
  exact ((Polynomial.monic_X_sub_C (Real.goldenRatio : ℂ)).pow _).mul
    ((Polynomial.monic_X_sub_C (Real.goldenConj : ℂ)).pow _)

/-- The degree of `charPolyBinetComplex q₁ q₂` equals `q₁.natDegree + q₂.natDegree + 2`. -/
theorem natDegree_charPolyBinetComplex (q₁ q₂ : ℂ[X]) :
    (charPolyBinetComplex q₁ q₂).natDegree = q₁.natDegree + q₂.natDegree + 2 := by
  rw [charPolyBinetComplex_def]
  have h1 : ((X - Polynomial.C (Real.goldenRatio : ℂ)) ^ (q₁.natDegree + 1)).Monic :=
    (Polynomial.monic_X_sub_C (Real.goldenRatio : ℂ)).pow _
  have h2 : ((X - Polynomial.C (Real.goldenConj : ℂ)) ^ (q₂.natDegree + 1)).Monic :=
    (Polynomial.monic_X_sub_C (Real.goldenConj : ℂ)).pow _
  rw [h1.natDegree_mul' h2.ne_zero,
    (Polynomial.monic_X_sub_C (Real.goldenRatio : ℂ)).natDegree_pow,
    (Polynomial.monic_X_sub_C (Real.goldenConj : ℂ)).natDegree_pow,
    Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  omega

/-- Factorization of `charPolyBinetComplex q₁ q₂` over `ℂ[X]` into a power of `X ^ 2 - X - 1` and
residual linear factors in `Real.goldenRatio` and `Real.goldenConj`. -/
theorem charPolyBinetComplex_eq_fib_mul (q₁ q₂ : ℂ[X]) :
    charPolyBinetComplex q₁ q₂ =
      (X ^ 2 - X - 1) ^ (min q₁.natDegree q₂.natDegree + 1) *
        (X - Polynomial.C (Real.goldenRatio : ℂ)) ^
          (q₁.natDegree - min q₁.natDegree q₂.natDegree) *
        (X - Polynomial.C (Real.goldenConj : ℂ)) ^
          (q₂.natDegree - min q₁.natDegree q₂.natDegree) := by
  have hmap : charPolyBinetComplex q₁ q₂ =
      ((X - Polynomial.C Real.goldenRatio) ^ (q₁.natDegree + 1) *
        (X - Polynomial.C Real.goldenConj) ^ (q₂.natDegree + 1)).map
        (algebraMap ℝ ℂ) := by
    simp [charPolyBinetComplex_def, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  have hreal :
      (X - Polynomial.C Real.goldenRatio) ^ (q₁.natDegree + 1) *
        (X - Polynomial.C Real.goldenConj) ^ (q₂.natDegree + 1) =
      (X ^ 2 - X - 1) ^ (min q₁.natDegree q₂.natDegree + 1) *
        (X - Polynomial.C Real.goldenRatio) ^
          (q₁.natDegree - min q₁.natDegree q₂.natDegree) *
        (X - Polynomial.C Real.goldenConj) ^
          (q₂.natDegree - min q₁.natDegree q₂.natDegree) := by
    simpa only [charPolyBinet_def, Polynomial.natDegree_X_pow] using
      charPolyBinet_eq_fib_mul (X ^ q₁.natDegree : ℝ[X]) (X ^ q₂.natDegree : ℝ[X])
  rw [hmap, hreal]
  simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C]

/-- Any complex Binet-form sequence `n ↦ q₁.eval n * (Real.goldenRatio : ℂ) ^ n -
q₂.eval n * (Real.goldenConj : ℂ) ^ n` solves
`LinearRecurrence.ofMonic (charPolyBinetComplex q₁ q₂)`. -/
theorem isSolution_ofMonic_charPolyBinetComplex_binet (q₁ q₂ : ℂ[X]) :
    (LinearRecurrence.ofMonic (charPolyBinetComplex q₁ q₂)).IsSolution
      (fun n : ℕ ↦ q₁.eval (n : ℂ) * (Real.goldenRatio : ℂ) ^ n -
        q₂.eval (n : ℂ) * (Real.goldenConj : ℂ) ^ n) := by
  set E := LinearRecurrence.ofMonic (charPolyBinetComplex q₁ q₂)
  have hmonic : (charPolyBinetComplex q₁ q₂).Monic := charPolyBinetComplex_monic q₁ q₂
  have h1 : E.IsSolution (fun n : ℕ ↦ q₁.eval (n : ℂ) * (Real.goldenRatio : ℂ) ^ n) :=
    isSolution_ofMonic_term hmonic (dvd_mul_right _ _)
  have h2 : E.IsSolution (fun n : ℕ ↦ q₂.eval (n : ℂ) * (Real.goldenConj : ℂ) ^ n) :=
    isSolution_ofMonic_term hmonic (dvd_mul_left _ _)
  exact (E.is_sol_iff_mem_solSpace _).mpr
    (E.solSpace.sub_mem ((E.is_sol_iff_mem_solSpace _).mp h1)
      ((E.is_sol_iff_mem_solSpace _).mp h2))

/-- For any complex polynomial-Fibonacci combination `p : Fin s → ℂ[X]`, the sequence
`n ↦ fibPolyCombo j p n` solves `LinearRecurrence.ofMonic
(charPolyBinetComplex (qPhiComplex j p) (qPsiComplex j p))`. -/
theorem isSolution_ofMonic_charPolyBinetComplex {s : ℕ} (j : Fin s → ℕ) (p : Fin s → ℂ[X]) :
    (LinearRecurrence.ofMonic (charPolyBinetComplex (qPhiComplex j p) (qPsiComplex j p))).IsSolution
      (fun n : ℕ ↦ fibPolyCombo j p n) := by
  have hfun : (fun n : ℕ ↦ fibPolyCombo j p n) =
      (fun n : ℕ ↦ (qPhiComplex j p).eval (n : ℂ) * (Real.goldenRatio : ℂ) ^ n -
        (qPsiComplex j p).eval (n : ℂ) * (Real.goldenConj : ℂ) ^ n) := by
    funext n
    simpa only [Int.cast_natCast, zpow_natCast] using fibPolyCombo_complex_eq_binet j p n
  rw [hfun]
  exact isSolution_ofMonic_charPolyBinetComplex_binet (qPhiComplex j p) (qPsiComplex j p)

/-! ### Non-equal degrees counterexample over `ℝ` -/

/-- Shifts `[0, 1]` for the counterexample showing `deg qPhi ≠ deg qPsi` over `ℝ`. -/
def unequalDegShifts : Fin 2 → ℕ := ![0, 1]

/-- Defining equation for `unequalDegShifts`. -/
theorem unequalDegShifts_def : unequalDegShifts = ![0, 1] := rfl

/-- Real polynomials `[X + 1, -C Real.goldenRatio * X + 2]` for the counterexample showing
`deg qPhi ≠ deg qPsi` over `ℝ`. -/
noncomputable def unequalDegPolys : Fin 2 → ℝ[X] :=
  ![X + 1, -Polynomial.C Real.goldenRatio * X + 2]

/-- Defining equation for `unequalDegPolys`. -/
theorem unequalDegPolys_def :
    unequalDegPolys = ![X + 1, -Polynomial.C Real.goldenRatio * X + 2] :=
  rfl

private theorem sqrt5_ne_zero_real : √5 ≠ 0 := by
  rw [← Real.goldenRatio_sub_goldenConj]
  exact sub_ne_zero.mpr (ne_of_gt (Real.goldenConj_neg.trans Real.goldenRatio_pos))

/-- For `unequalDegShifts` and `unequalDegPolys`, the `Real.goldenRatio` Binet polynomial
collapses to the constant polynomial `1`. -/
theorem qPhi_unequalDeg : qPhi unequalDegShifts unequalDegPolys = 1 := by
  rw [qPhi_def, Fin.sum_univ_two]
  simp only [unequalDegShifts, unequalDegPolys, Matrix.cons_val_zero, Matrix.cons_val_one,
    pow_zero, pow_one, mul_one]
  set φ := Real.goldenRatio
  set ψ := Real.goldenConj
  have h5 : √5 ≠ 0 := sqrt5_ne_zero_real
  have hφ : φ ≠ 0 := Real.goldenRatio_ne_zero
  have hsqrt5_φ : √5 * φ = φ + 2 := by
    calc
      √5 * φ = (φ - ψ) * φ := by rw [Real.goldenRatio_sub_goldenConj]
      _ = φ ^ 2 - φ * ψ := by ring
      _ = φ + 2 := by
        rw [Real.goldenRatio_sq, Real.goldenRatio_mul_goldenConj]
        ring
  have hc1 : (√5)⁻¹ + (√5 * φ)⁻¹ * (-φ) = 0 := by
    field_simp
    ring
  have hc0 : (√5)⁻¹ + (√5 * φ)⁻¹ * 2 = 1 := by
    field_simp
    rw [hsqrt5_φ]
  calc
    Polynomial.C (√5)⁻¹ * (X + 1) +
        Polynomial.C (√5 * φ)⁻¹ * (-Polynomial.C φ * X + 2)
      = Polynomial.C ((√5)⁻¹ + (√5 * φ)⁻¹ * (-φ)) * X +
          Polynomial.C ((√5)⁻¹ + (√5 * φ)⁻¹ * 2) := by
        simp only [Polynomial.C_add, Polynomial.C_mul, Polynomial.C_neg, Polynomial.C_ofNat]
        ring
    _ = 1 := by
        rw [hc1, hc0, Polynomial.C_0, Polynomial.C_1, zero_mul, zero_add]

/-- For `unequalDegShifts` and `unequalDegPolys`, the `Real.goldenConj` Binet polynomial
equals `Polynomial.C Real.goldenRatio * X - 1`. -/
theorem qPsi_unequalDeg :
    qPsi unequalDegShifts unequalDegPolys = Polynomial.C Real.goldenRatio * X - 1 := by
  rw [qPsi_def, Fin.sum_univ_two]
  simp only [unequalDegShifts, unequalDegPolys, Matrix.cons_val_zero, Matrix.cons_val_one,
    pow_zero, pow_one, mul_one]
  set φ := Real.goldenRatio
  set ψ := Real.goldenConj
  have h5 : √5 ≠ 0 := sqrt5_ne_zero_real
  have hψ : ψ ≠ 0 := Real.goldenConj_ne_zero
  have hsqrt5_ψ : √5 * ψ = -(ψ + 2) := by
    calc
      √5 * ψ = (φ - ψ) * ψ := by rw [Real.goldenRatio_sub_goldenConj]
      _ = φ * ψ - ψ ^ 2 := by ring
      _ = -(ψ + 2) := by
        rw [Real.goldenConj_sq, Real.goldenRatio_mul_goldenConj]
        ring
  have hc1 : (√5)⁻¹ + (√5 * ψ)⁻¹ * (-φ) = φ := by
    field_simp
    calc
      ψ - φ = -(φ - ψ) := by ring
      _ = -√5 := by rw [Real.goldenRatio_sub_goldenConj]
      _ = -(2 * φ - (φ + ψ)) := by ring
      _ = -(2 * φ - 1) := by rw [Real.goldenRatio_add_goldenConj]
      _ = -(2 * φ + φ * ψ) := by
        rw [Real.goldenRatio_mul_goldenConj]
        ring
      _ = φ * -(ψ + 2) := by ring
      _ = √5 * ψ * φ := by rw [hsqrt5_ψ, mul_comm]
  have hc0 : (√5)⁻¹ + (√5 * ψ)⁻¹ * 2 = -1 := by
    field_simp
    rw [hsqrt5_ψ]
    ring
  calc
    Polynomial.C (√5)⁻¹ * (X + 1) +
        Polynomial.C (√5 * ψ)⁻¹ * (-Polynomial.C φ * X + 2)
      = Polynomial.C ((√5)⁻¹ + (√5 * ψ)⁻¹ * (-φ)) * X +
          Polynomial.C ((√5)⁻¹ + (√5 * ψ)⁻¹ * 2) := by
        simp only [Polynomial.C_add, Polynomial.C_mul, Polynomial.C_neg, Polynomial.C_ofNat]
        ring
    _ = Polynomial.C φ * X - 1 := by
        rw [hc1, hc0, Polynomial.C_neg, Polynomial.C_1]
        ring

/-- Explicit Binet evaluation of the counterexample sequence `fibPolyCombo unequalDegShifts
unequalDegPolys`. -/
theorem fibPolyCombo_unequalDeg (n : ℤ) :
    fibPolyCombo unequalDegShifts unequalDegPolys n =
      Real.goldenRatio ^ n - (Real.goldenRatio * n - 1) * Real.goldenConj ^ n := by
  rw [fibPolyCombo_eq_binet, qPhi_unequalDeg, qPsi_unequalDeg]
  simp

/-- The degrees of `qPhi` and `qPsi` differ on `unequalDegShifts` and `unequalDegPolys`
(`0 ≠ 1`). -/
theorem natDegree_qPhi_unequalDeg_ne :
    (qPhi unequalDegShifts unequalDegPolys).natDegree ≠
      (qPsi unequalDegShifts unequalDegPolys).natDegree := by
  rw [qPhi_unequalDeg, qPsi_unequalDeg, Polynomial.natDegree_one]
  have hlt : (-1 : ℝ[X]).natDegree < (Polynomial.C Real.goldenRatio * X).natDegree := by
    rw [Polynomial.natDegree_neg, Polynomial.natDegree_one,
      Polynomial.natDegree_C_mul_X Real.goldenRatio Real.goldenRatio_ne_zero]
    omega
  have hdeg : (Polynomial.C Real.goldenRatio * X - 1).natDegree = 1 := by
    rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt,
      Polynomial.natDegree_C_mul_X Real.goldenRatio Real.goldenRatio_ne_zero]
  omega

/-! ### Quadratic field `ℚ(√5)[X]` membership and equal degrees over `ℚ` -/

private theorem quadToReal_map_mul {θ : ℝ} (hsq : θ ^ 2 = θ + 1)
    (z w : QuadraticAlgebra ℚ 1 1) :
    ((z * w).re : ℝ) + ((z * w).im : ℝ) * θ =
      ((z.re : ℝ) + (z.im : ℝ) * θ) * ((w.re : ℝ) + (w.im : ℝ) * θ) := by
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, one_mul,
    Rat.cast_add, Rat.cast_mul]
  have hmul : θ * θ = θ + 1 := by rw [← sq, hsq]
  calc
    (z.re : ℝ) * w.re + (z.im : ℝ) * w.im +
        ((z.re : ℝ) * w.im + (z.im : ℝ) * w.re + (z.im : ℝ) * w.im) * θ
      = (z.re : ℝ) * w.re + ((z.re : ℝ) * w.im + (z.im : ℝ) * w.re) * θ +
          (z.im : ℝ) * w.im * (θ + 1) := by ring
    _ = (z.re : ℝ) * w.re + ((z.re : ℝ) * w.im + (z.im : ℝ) * w.re) * θ +
          (z.im : ℝ) * w.im * (θ * θ) := by rw [hmul]
    _ = ((z.re : ℝ) + (z.im : ℝ) * θ) * ((w.re : ℝ) + (w.im : ℝ) * θ) := by ring

/-- Ring embedding `QuadraticAlgebra ℚ 1 1 →+* ℝ` sending `QuadraticAlgebra.omega` to
`Real.goldenRatio`. -/
noncomputable def quadToRealPhi : QuadraticAlgebra ℚ 1 1 →+* ℝ where
  toFun z := (z.re : ℝ) + (z.im : ℝ) * Real.goldenRatio
  map_one' := by simp
  map_mul' z w := by exact quadToReal_map_mul Real.goldenRatio_sq z w
  map_zero' := by simp
  map_add' z w := by
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, Rat.cast_add]
    ring

/-- Evaluation formula for `quadToRealPhi`. -/
@[simp, grind =]
theorem quadToRealPhi_apply (z : QuadraticAlgebra ℚ 1 1) :
    quadToRealPhi z = (z.re : ℝ) + (z.im : ℝ) * Real.goldenRatio :=
  rfl

/-- Ring embedding `QuadraticAlgebra ℚ 1 1 →+* ℝ` sending `QuadraticAlgebra.omega` to
`Real.goldenConj`. -/
noncomputable def quadToRealPsi : QuadraticAlgebra ℚ 1 1 →+* ℝ where
  toFun z := (z.re : ℝ) + (z.im : ℝ) * Real.goldenConj
  map_one' := by simp
  map_mul' z w := by exact quadToReal_map_mul Real.goldenConj_sq z w
  map_zero' := by simp
  map_add' z w := by
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, Rat.cast_add]
    ring

/-- Evaluation formula for `quadToRealPsi`. -/
@[simp, grind =]
theorem quadToRealPsi_apply (z : QuadraticAlgebra ℚ 1 1) :
    quadToRealPsi z = (z.re : ℝ) + (z.im : ℝ) * Real.goldenConj :=
  rfl

private theorem injective_of_irrational {θ : ℝ} (hθ : Irrational θ)
    (f : QuadraticAlgebra ℚ 1 1 →+* ℝ)
    (hf : ∀ z, f z = (z.re : ℝ) + (z.im : ℝ) * θ) :
    Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  rw [hf] at hz
  have him : z.im = 0 := by
    by_contra him
    apply hθ
    refine ⟨-z.re / z.im, ?_⟩
    have himR : (z.im : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr him
    have hsub : (z.im : ℝ) * θ = -(z.re : ℝ) := eq_neg_of_add_eq_zero_right hz
    push_cast
    rw [div_eq_iff himR, mul_comm, hsub]
  have hre : z.re = 0 := by
    rw [him, Rat.cast_zero, zero_mul, add_zero, Rat.cast_eq_zero] at hz
    exact hz
  ext <;> simp [hre, him]

/-- `quadToRealPhi` is injective because `Real.goldenRatio` is irrational. -/
theorem quadToRealPhi_injective : Function.Injective quadToRealPhi :=
  injective_of_irrational Real.goldenRatio_irrational quadToRealPhi quadToRealPhi_apply

/-- `quadToRealPsi` is injective because `Real.goldenConj` is irrational. -/
theorem quadToRealPsi_injective : Function.Injective quadToRealPsi :=
  injective_of_irrational Real.goldenConj_irrational quadToRealPsi quadToRealPsi_apply

/-- Element `2 * ω - 1` of `QuadraticAlgebra ℚ 1 1` representing `√5` under `quadToRealPhi`. -/
def sqrt5Quad : QuadraticAlgebra ℚ 1 1 :=
  2 * QuadraticAlgebra.omega - 1

/-- Defining equation for `sqrt5Quad`. -/
theorem sqrt5Quad_def : sqrt5Quad = 2 * QuadraticAlgebra.omega - 1 := rfl

/-- Element `ω - 1` of `QuadraticAlgebra ℚ 1 1` representing `ω⁻¹`. -/
def omegaInv : QuadraticAlgebra ℚ 1 1 :=
  QuadraticAlgebra.omega - 1

/-- Defining equation for `omegaInv`. -/
theorem omegaInv_def : omegaInv = QuadraticAlgebra.omega - 1 := rfl

/-- Multiplicative inverse `(2 * ω - 1) / 5` of `sqrt5Quad` in `QuadraticAlgebra ℚ 1 1`. -/
def sqrt5QuadInv : QuadraticAlgebra ℚ 1 1 :=
  QuadraticAlgebra.C (1 / 5 : ℚ) * (2 * QuadraticAlgebra.omega - 1)

/-- Defining equation for `sqrt5QuadInv`. -/
theorem sqrt5QuadInv_def :
    sqrt5QuadInv = QuadraticAlgebra.C (1 / 5 : ℚ) * (2 * QuadraticAlgebra.omega - 1) :=
  rfl

/-- `sqrt5Quad * sqrt5QuadInv = 1` in `QuadraticAlgebra ℚ 1 1`. -/
theorem sqrt5Quad_mul_sqrt5QuadInv : sqrt5Quad * sqrt5QuadInv = 1 := by
  ext <;> simp [sqrt5Quad, sqrt5QuadInv] <;> norm_num

/-- `QuadraticAlgebra.omega * omegaInv = 1` in `QuadraticAlgebra ℚ 1 1`. -/
theorem omega_mul_omegaInv : QuadraticAlgebra.omega * omegaInv = 1 := by
  ext <;> simp [omegaInv]

private theorem sqrt5Quad_re : sqrt5Quad.re = -1 := by simp [sqrt5Quad]

private theorem sqrt5Quad_im : sqrt5Quad.im = 2 := by simp [sqrt5Quad]

private theorem quadToRealPhi_sqrt5QuadInv : quadToRealPhi sqrt5QuadInv = (√5)⁻¹ := by
  have hmul : quadToRealPhi sqrt5Quad * quadToRealPhi sqrt5QuadInv = 1 := by
    rw [← map_mul, sqrt5Quad_mul_sqrt5QuadInv, map_one]
  have hs : quadToRealPhi sqrt5Quad = √5 := by
    rw [quadToRealPhi_apply, sqrt5Quad_re, sqrt5Quad_im, Rat.cast_neg, Rat.cast_one,
      Rat.cast_ofNat, ← Real.goldenRatio_sub_goldenConj, ← Real.goldenRatio_add_goldenConj]
    ring
  rw [hs] at hmul
  exact (inv_eq_of_mul_eq_one_right hmul).symm

private theorem quadToRealPsi_sqrt5QuadInv : quadToRealPsi sqrt5QuadInv = -(√5)⁻¹ := by
  have hmul : quadToRealPsi sqrt5Quad * quadToRealPsi sqrt5QuadInv = 1 := by
    rw [← map_mul, sqrt5Quad_mul_sqrt5QuadInv, map_one]
  have hs : quadToRealPsi sqrt5Quad = -√5 := by
    rw [quadToRealPsi_apply, sqrt5Quad_re, sqrt5Quad_im, Rat.cast_neg, Rat.cast_one,
      Rat.cast_ofNat, ← Real.goldenRatio_sub_goldenConj, ← Real.goldenRatio_add_goldenConj]
    ring
  rw [hs] at hmul
  rw [← inv_neg]
  exact (inv_eq_of_mul_eq_one_right hmul).symm

private theorem quadToRealPhi_omegaInv : quadToRealPhi omegaInv = Real.goldenRatio⁻¹ := by
  have hmul : quadToRealPhi QuadraticAlgebra.omega * quadToRealPhi omegaInv = 1 := by
    rw [← map_mul, omega_mul_omegaInv, map_one]
  have hω : quadToRealPhi QuadraticAlgebra.omega = Real.goldenRatio := by
    simp
  rw [hω] at hmul
  exact (inv_eq_of_mul_eq_one_right hmul).symm

private theorem quadToRealPsi_omegaInv : quadToRealPsi omegaInv = Real.goldenConj⁻¹ := by
  have hmul : quadToRealPsi QuadraticAlgebra.omega * quadToRealPsi omegaInv = 1 := by
    rw [← map_mul, omega_mul_omegaInv, map_one]
  have hω : quadToRealPsi QuadraticAlgebra.omega = Real.goldenConj := by
    simp
  rw [hω] at hmul
  exact (inv_eq_of_mul_eq_one_right hmul).symm

/-- Binet coefficient polynomial in `(QuadraticAlgebra ℚ 1 1)[X]` associated with shifts `j` and
rational polynomials `p`. -/
noncomputable def qQuad {s : ℕ} (j : Fin s → ℕ) (p : Fin s → ℚ[X]) :
    (QuadraticAlgebra ℚ 1 1)[X] :=
  ∑ t : Fin s,
    Polynomial.C (sqrt5QuadInv * omegaInv ^ j t) *
      (p t).map (algebraMap ℚ (QuadraticAlgebra ℚ 1 1))

/-- Defining equation for `qQuad`. -/
theorem qQuad_def {s : ℕ} (j : Fin s → ℕ) (p : Fin s → ℚ[X]) :
    qQuad j p =
      ∑ t : Fin s,
        Polynomial.C (sqrt5QuadInv * omegaInv ^ j t) *
          (p t).map (algebraMap ℚ (QuadraticAlgebra ℚ 1 1)) :=
  rfl

/-- Pointwise polynomial evaluation formula for `qQuad`. -/
@[simp, grind =]
theorem qQuad_apply {s : ℕ} (j : Fin s → ℕ) (p : Fin s → ℚ[X])
    (x : QuadraticAlgebra ℚ 1 1) :
    (qQuad j p).eval x =
      ∑ t : Fin s,
        sqrt5QuadInv * omegaInv ^ j t *
          ((p t).map (algebraMap ℚ (QuadraticAlgebra ℚ 1 1))).eval x := by
  simp only [qQuad, eval_finsetSum, eval_mul, eval_C]

private theorem quadToRealPhi_comp_algebraMap :
    quadToRealPhi.comp (algebraMap ℚ (QuadraticAlgebra ℚ 1 1)) = algebraMap ℚ ℝ :=
  RingHom.ext fun r ↦ by simp

private theorem quadToRealPsi_comp_algebraMap :
    quadToRealPsi.comp (algebraMap ℚ (QuadraticAlgebra ℚ 1 1)) = algebraMap ℚ ℝ :=
  RingHom.ext fun r ↦ by simp

/-- For rational polynomials `p : Fin s → ℚ[X]`, `qPhi` is the image of `qQuad j p` under
`quadToRealPhi`. -/
theorem qPhi_eq_map_qQuad {s : ℕ} (j : Fin s → ℕ) (p : Fin s → ℚ[X]) :
    qPhi j (fun t ↦ (p t).map (algebraMap ℚ ℝ)) = (qQuad j p).map quadToRealPhi := by
  rw [qPhi_def, qQuad_def, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map, quadToRealPhi_comp_algebraMap,
    map_mul, map_pow, quadToRealPhi_sqrt5QuadInv, quadToRealPhi_omegaInv, mul_inv, inv_pow]

/-- For rational polynomials `p : Fin s → ℚ[X]`, `qPsi` is the negation of the image of
`qQuad j p` under `quadToRealPsi`. -/
theorem qPsi_eq_neg_map_qQuad {s : ℕ} (j : Fin s → ℕ) (p : Fin s → ℚ[X]) :
    qPsi j (fun t ↦ (p t).map (algebraMap ℚ ℝ)) = -(qQuad j p).map quadToRealPsi := by
  rw [qPsi_def, qQuad_def, Polynomial.map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map, quadToRealPsi_comp_algebraMap,
    ← neg_mul, ← Polynomial.C_neg, map_mul, map_pow, quadToRealPsi_sqrt5QuadInv,
    quadToRealPsi_omegaInv]
  congr 2
  rw [mul_inv, inv_pow, neg_mul, neg_neg]

/-- For rational polynomials `p : Fin s → ℚ[X]`, `qPhi` and `qPsi` have equal `WithBot ℕ`
degrees. -/
theorem degree_qPhi_eq_qPsi {s : ℕ} (j : Fin s → ℕ) (p : Fin s → ℚ[X]) :
    (qPhi j (fun t ↦ (p t).map (algebraMap ℚ ℝ))).degree =
      (qPsi j (fun t ↦ (p t).map (algebraMap ℚ ℝ))).degree := by
  rw [qPhi_eq_map_qQuad, qPsi_eq_neg_map_qQuad, Polynomial.degree_neg,
    Polynomial.degree_map_eq_of_injective quadToRealPhi_injective,
    Polynomial.degree_map_eq_of_injective quadToRealPsi_injective]

/-- For rational polynomials `p : Fin s → ℚ[X]`, `qPhi` and `qPsi` have equal natural degrees. -/
theorem natDegree_qPhi_eq_qPsi {s : ℕ} (j : Fin s → ℕ) (p : Fin s → ℚ[X]) :
    (qPhi j (fun t ↦ (p t).map (algebraMap ℚ ℝ))).natDegree =
      (qPsi j (fun t ↦ (p t).map (algebraMap ℚ ℝ))).natDegree := by
  rw [qPhi_eq_map_qQuad, qPsi_eq_neg_map_qQuad, Polynomial.natDegree_neg,
    Polynomial.natDegree_map_eq_of_injective quadToRealPhi_injective,
    Polynomial.natDegree_map_eq_of_injective quadToRealPsi_injective]

/-- For rational polynomials `p : Fin s → ℚ[X]`, the characteristic polynomial `charPolyBinet` has
even degree `2 * ((qPhi j ...).natDegree + 1)`. -/
theorem natDegree_charPolyBinet_rat {s : ℕ} (j : Fin s → ℕ) (p : Fin s → ℚ[X]) :
    (charPolyBinet
      (qPhi j (fun t ↦ (p t).map (algebraMap ℚ ℝ)))
      (qPsi j (fun t ↦ (p t).map (algebraMap ℚ ℝ)))).natDegree =
    2 * ((qPhi j (fun t ↦ (p t).map (algebraMap ℚ ℝ))).natDegree + 1) := by
  rw [natDegree_charPolyBinet, natDegree_qPhi_eq_qPsi]
  omega

/-- For rational polynomials `p : Fin s → ℚ[X]`, `charPolyBinet` simplifies to a pure power of
`X ^ 2 - X - 1`. -/
theorem charPolyBinet_rat_eq {s : ℕ} (j : Fin s → ℕ) (p : Fin s → ℚ[X]) :
    charPolyBinet
      (qPhi j (fun t ↦ (p t).map (algebraMap ℚ ℝ)))
      (qPsi j (fun t ↦ (p t).map (algebraMap ℚ ℝ))) =
    (X ^ 2 - X - 1) ^
      ((qPhi j (fun t ↦ (p t).map (algebraMap ℚ ℝ))).natDegree + 1) := by
  rw [charPolyBinet_eq_fib_mul, natDegree_qPhi_eq_qPsi, min_self, Nat.sub_self,
    pow_zero, pow_zero, mul_one, mul_one]

end Papers.arxiv_2403_15053
