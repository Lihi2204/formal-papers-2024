module

public import PaperLib.Combinatorics.AssociationScheme.Krein
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Papers.arxiv_2405_10491.SelfDuality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $P$-Polynomial and $Q$-Polynomial Schemes, Askey--Wilson Duality, and Self-Duality Equivalence

This module formalizes Sections 6–8 (`\label{sec:Ppoly}`, `\label{sec:duality}`,
`\label{sec:proof}`) of Kazumasa Nomura and Paul Terwilliger, *"Formal self-duality and numerical
self-duality for symmetric association schemes"* (arXiv:2405.10491) under standard Lean axioms:

1. **$P$-polynomial and $Q$-polynomial predicates**: triangle-vanishing and boundary-positivity
   conditions `IsSymmAssociationScheme.IsPPolynomial` and
   `IsAssociationScheme.IsPrimitiveIdempotentBasis.IsQPolynomial`, indexed cleanly over
   `Fin (d + 1)` with `.val : ℕ` comparisons (guarding against modular wraparound).
2. **Intersection parameters, orthogonal polynomials, and Askey--Wilson duality (Section 7)**:
   for $d \ge 1$ (`hd : 1 ≤ d`), definitions and positivity of the tridiagonal intersection
   parameters $c_i, a_i, b_i$ (`pPolyC`, `pPolyA`, `pPolyB`) and Krein parameters
   $c^*_i, a^*_i, b^*_i$ (`qPolyC`, `qPolyA`, `qPolyB`), three-term polynomial recurrences
   $u_i, u^*_i \in \mathbb{R}[\lambda]$ (`ppoly`, `qpoly`), eigenvalues
   $\theta_i = P_{i, 1}$ and $\theta^*_i = Q_{i, 1}$ (`theta`, `thetaDual`), proofs (under standard
   Lean axioms) of
   $P_{i, j} = k_j u_j(\theta_i)$
   (`IsSymmAssociationScheme.IsPPolynomial.firstEigenmatrix_eq_valency_mul_ppoly`) and
   $Q_{i, j} = m_j u^*_j(\theta^*_i)$
   (`AssociationScheme.secondEigenmatrix_eq_multiplicity_mul_qpoly`), and Askey--Wilson duality
   $u_i(\theta_j) = u^*_j(\theta^*_i)$ (`ppoly_eval_theta_eq_qpoly_eval_thetaDual`).
3. **Equivalence of formal and numerical self-duality (`\label{thm:main2}` & `\label{thm:main4}`)**:
   proofs (under standard Lean axioms) that for both $P$-polynomial symmetric schemes and
   $Q$-polynomial idempotent
   orderings (for all $d \in \mathbb{N}$), formal self-duality and numerical self-duality are
   equivalent.
4. **Intended-domain witnesses**: positive joint witness on the $2$-class Hamming scheme $H(2, 2)$
   (`cycleFourSchemeAdj`, both $P$-polynomial and $Q$-polynomial), positive $d = 1$ complete-graph
   witness (`completeSchemeAdj (Fin 3)`), and negative $Q$-polynomial witness under swapped
   idempotent ordering.

## Main declarations

* `IsSymmAssociationScheme.IsPPolynomial`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.IsQPolynomial`: triangle conditions for
  $P$-polynomial schemes and $Q$-polynomial orderings.
* `AssociationScheme.pPolyC`, `AssociationScheme.pPolyA`, `AssociationScheme.pPolyB`,
  `AssociationScheme.ppoly`, `AssociationScheme.theta`,
  `AssociationScheme.qPolyC`, `AssociationScheme.qPolyA`, `AssociationScheme.qPolyB`,
  `AssociationScheme.qpoly`, `AssociationScheme.thetaDual`: tridiagonal parameters, orthogonal
  polynomials, and first-associate eigenvalues for $d \ge 1$.
* `IsSymmAssociationScheme.IsPPolynomial.firstEigenmatrix_eq_valency_mul_ppoly`,
  `AssociationScheme.secondEigenmatrix_eq_multiplicity_mul_qpoly`,
  `AssociationScheme.ppoly_eval_theta_eq_qpoly_eval_thetaDual`: proofs (under standard Lean axioms)
  of
  $P_{i, j} = k_j u_j(\theta_i)$, $Q_{i, j} = m_j u^*_j(\theta^*_i)$, and Askey--Wilson duality.
* `AssociationScheme.isFormallySelfDual_iff_isNumericallySelfDual_of_isPPolynomial`,
  `AssociationScheme.isFormallySelfDual_iff_isNumericallySelfDual_of_isQPolynomial`:
  equivalence of formal and numerical self-duality for $P$-polynomial and $Q$-polynomial schemes.

## Source correspondence

Sections 6–8 (`\label{sec:Ppoly}`, `\label{sec:duality}`, `\label{sec:proof}`) of
`main.tex`:
* `\label{def:Ppoly}`: `IsSymmAssociationScheme.IsPPolynomial`, `isPPolynomial_iff`.
* `\label{thm:main2}`:
  `AssociationScheme.isFormallySelfDual_iff_isNumericallySelfDual_of_isPPolynomial`.
* `\label{def:Qpoly}`: `IsAssociationScheme.IsPrimitiveIdempotentBasis.IsQPolynomial`,
  `isQPolynomial_iff`, `isQPolynomial_iff_re`.
* `\label{thm:main4}`:
  `AssociationScheme.isFormallySelfDual_iff_isNumericallySelfDual_of_isQPolynomial`.
* Section `\label{sec:duality}` parameters and recurrences: `pPolyC`, `pPolyA`, `pPolyB`, `ppoly`,
  `theta`, `qPolyC`, `qPolyA`, `qPolyB`, `qpoly`, `thetaDual`.
* `\label{lem:Pij}`: `IsSymmAssociationScheme.IsPPolynomial.firstEigenmatrix_eq_valency_mul_ppoly`.
* `\label{lem:Qij}`:
  `AssociationScheme.secondEigenmatrix_eq_multiplicity_mul_qpoly`.
* `\label{prop:AW}` (`\eqref{eq:AW}`): `AssociationScheme.ppoly_eval_theta_eq_qpoly_eval_thetaDual`.
-/

@[expose] public section

open scoped Matrix
open AssociationScheme

namespace Papers.arxiv_2405_10491

section PolynomialSchemeDefs

namespace IsSymmAssociationScheme

/-- A symmetric association scheme $(A_i)_{i=0}^d$ is *$P$-polynomial* whenever its intersection
numbers $p_{i, j}^h$ satisfy for all $0 \le h, i, j \le d$:
(i) $p_{i, j}^h = 0$ if one of $h, i, j$ is greater than the sum of the other two;
(ii) $p_{i, j}^h \ne 0$ if one of $h, i, j$ equals the sum of the other two. -/
def IsPPolynomial {X : Type*} {d : ℕ} [Fintype X] [DecidableEq X]
    {A : Fin (d + 1) → Matrix X X ℂ} (_hsym : IsSymmAssociationScheme (0 : Fin (d + 1)) A) :
    Prop :=
  (∀ h i j : Fin (d + 1),
    (i.val + j.val < h.val ∨ h.val + j.val < i.val ∨ h.val + i.val < j.val) →
      intersectionNumber A i j h = 0) ∧
  (∀ h i j : Fin (d + 1),
    (h.val = i.val + j.val ∨ i.val = h.val + j.val ∨ j.val = h.val + i.val) →
      intersectionNumber A i j h ≠ 0)

/-- Unfolding characterization of `IsSymmAssociationScheme.IsPPolynomial`. -/
@[simp, grind =] lemma isPPolynomial_iff {X : Type*} {d : ℕ} [Fintype X] [DecidableEq X]
    {A : Fin (d + 1) → Matrix X X ℂ} (hsym : IsSymmAssociationScheme (0 : Fin (d + 1)) A) :
    IsSymmAssociationScheme.IsPPolynomial hsym ↔
      (∀ h i j : Fin (d + 1),
        (i.val + j.val < h.val ∨ h.val + j.val < i.val ∨ h.val + i.val < j.val) →
          intersectionNumber A i j h = 0) ∧
      (∀ h i j : Fin (d + 1),
        (h.val = i.val + j.val ∨ i.val = h.val + j.val ∨ j.val = h.val + i.val) →
          intersectionNumber A i j h ≠ 0) := Iff.rfl

end IsSymmAssociationScheme

namespace IsAssociationScheme.IsPrimitiveIdempotentBasis

/-- A primitive idempotent ordering $(E_i)_{i=0}^d$ is *$Q$-polynomial* whenever its Krein
parameters $q_{i, j}^h$ satisfy for all $0 \le h, i, j \le d$:
(i) $q_{i, j}^h = 0$ if one of $h, i, j$ is greater than the sum of the other two;
(ii) $q_{i, j}^h \ne 0$ if one of $h, i, j$ equals the sum of the other two. -/
def IsQPolynomial {X : Type*} {d : ℕ} [Fintype X] [DecidableEq X]
    {A : Fin (d + 1) → Matrix X X ℂ} {hA : IsAssociationScheme (0 : Fin (d + 1)) A}
    {E : Fin (d + 1) → Matrix X X ℂ} (_hE : hA.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E) :
    Prop :=
  (∀ h i j : Fin (d + 1),
    (i.val + j.val < h.val ∨ h.val + j.val < i.val ∨ h.val + i.val < j.val) →
      kreinParam E i j h = 0) ∧
  (∀ h i j : Fin (d + 1),
    (h.val = i.val + j.val ∨ i.val = h.val + j.val ∨ j.val = h.val + i.val) →
      kreinParam E i j h ≠ 0)

/-- Unfolding characterization of `IsQPolynomial`. -/
@[simp, grind =] lemma isQPolynomial_iff {X : Type*} {d : ℕ} [Fintype X] [DecidableEq X]
    {A : Fin (d + 1) → Matrix X X ℂ} {hA : IsAssociationScheme (0 : Fin (d + 1)) A}
    {E : Fin (d + 1) → Matrix X X ℂ} (hE : hA.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E) :
    IsAssociationScheme.IsPrimitiveIdempotentBasis.IsQPolynomial hE ↔
      (∀ h i j : Fin (d + 1),
        (i.val + j.val < h.val ∨ h.val + j.val < i.val ∨ h.val + i.val < j.val) →
          kreinParam E i j h = 0) ∧
      (∀ h i j : Fin (d + 1),
        (h.val = i.val + j.val ∨ i.val = h.val + j.val ∨ j.val = h.val + i.val) →
          kreinParam E i j h ≠ 0) := Iff.rfl

/-- Real-part characterization of `IsQPolynomial`. -/
lemma isQPolynomial_iff_re {X : Type*} {d : ℕ} [Fintype X] [DecidableEq X]
    {A : Fin (d + 1) → Matrix X X ℂ} {hA : IsAssociationScheme (0 : Fin (d + 1)) A}
    {E : Fin (d + 1) → Matrix X X ℂ} (hE : hA.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E) :
    IsAssociationScheme.IsPrimitiveIdempotentBasis.IsQPolynomial hE ↔
      (∀ h i j : Fin (d + 1),
        (i.val + j.val < h.val ∨ h.val + j.val < i.val ∨ h.val + i.val < j.val) →
          (kreinParam E i j h).re = 0) ∧
      (∀ h i j : Fin (d + 1),
        (h.val = i.val + j.val ∨ i.val = h.val + j.val ∨ j.val = h.val + i.val) →
          (kreinParam E i j h).re ≠ 0) := by
  rw [isQPolynomial_iff]
  have hre : ∀ h i j, (kreinParam E i j h = 0 ↔ (kreinParam E i j h).re = 0) := fun h i j ↦ by
    conv_lhs => rw [hE.kreinParam_eq_ofReal_re i j h]
    exact Complex.ofReal_eq_zero
  simp_rw [ne_eq, hre]

end IsAssociationScheme.IsPrimitiveIdempotentBasis

namespace AssociationScheme

/-- If a scheme is numerically self-dual and $P$-polynomial, the ordering is $Q$-polynomial. -/
lemma isQPolynomial_of_isPPolynomial {X : Type*} {d : ℕ} [Fintype X] [DecidableEq X]
    {A E : Fin (d + 1) → Matrix X X ℂ} {hsym : IsSymmAssociationScheme (0 : Fin (d + 1)) A}
    (hP : IsSymmAssociationScheme.IsPPolynomial hsym)
    {hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E}
    (hnsd : hE.IsNumericallySelfDual) :
    IsAssociationScheme.IsPrimitiveIdempotentBasis.IsQPolynomial hE := by
  refine ⟨fun h i j htri ↦ ?_, fun h i j htri ↦ ?_⟩
  · rw [← hnsd h i j, hP.1 h i j htri, Nat.cast_zero]
  · rw [← hnsd h i j]
    exact Nat.cast_ne_zero.mpr (hP.2 h i j htri)

/-- If a scheme is numerically self-dual with a $Q$-polynomial ordering, it is $P$-polynomial. -/
lemma isPPolynomial_of_isQPolynomial {X : Type*} {d : ℕ} [Fintype X] [DecidableEq X]
    {A E : Fin (d + 1) → Matrix X X ℂ} (hsym : IsSymmAssociationScheme (0 : Fin (d + 1)) A)
    {hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E}
    (hQ : IsAssociationScheme.IsPrimitiveIdempotentBasis.IsQPolynomial hE)
    (hnsd : hE.IsNumericallySelfDual) : IsSymmAssociationScheme.IsPPolynomial hsym := by
  refine ⟨fun h i j htri ↦ ?_, fun h i j htri ↦ ?_⟩
  · have hz : (intersectionNumber A i j h : ℂ) = 0 := (hnsd h i j).trans (hQ.1 h i j htri)
    exact Nat.cast_eq_zero.mp hz
  · intro hz
    have hq0 : kreinParam E i j h = 0 := by rw [← hnsd h i j, hz, Nat.cast_zero]
    exact hQ.2 h i j htri hq0

end AssociationScheme

end PolynomialSchemeDefs

section AskeyWilsonParametersAndDuality

namespace AssociationScheme

/-- For $1 \le d$, intersection number $c_i = p_{1, i-1}^i$ ($1 \le i \le d$), totalized to `0`
outside $1 \le i \le d$. -/
noncomputable def pPolyC {X : Type*} {d : ℕ} [Fintype X] (hd : 1 ≤ d)
    (A : Fin (d + 1) → Matrix X X ℂ) (i : ℕ) : ℝ :=
  if hi : 1 ≤ i ∧ i ≤ d then
    (intersectionNumber A ⟨1, Nat.succ_lt_succ hd⟩
      ⟨i - 1, by omega⟩ ⟨i, Nat.lt_succ_of_le hi.2⟩ : ℝ)
  else 0

/-- Definitional unfolding of `AssociationScheme.pPolyC`. -/
lemma pPolyC_def {X : Type*} {d : ℕ} [Fintype X] (hd : 1 ≤ d)
    (A : Fin (d + 1) → Matrix X X ℂ) (i : ℕ) :
    pPolyC hd A i =
      if hi : 1 ≤ i ∧ i ≤ d then
        (intersectionNumber A ⟨1, Nat.succ_lt_succ hd⟩
          ⟨i - 1, by omega⟩ ⟨i, Nat.lt_succ_of_le hi.2⟩ : ℝ)
      else 0 := rfl

/-- Evaluation of `pPolyC` on $1 \le i \le d$. -/
@[simp, grind =] lemma pPolyC_apply {X : Type*} {d : ℕ} [Fintype X] (hd : 1 ≤ d)
    (A : Fin (d + 1) → Matrix X X ℂ) {i : ℕ} (hi1 : 1 ≤ i) (hid : i ≤ d) :
    pPolyC hd A i =
      (intersectionNumber A ⟨1, Nat.succ_lt_succ hd⟩
        ⟨i - 1, by omega⟩ ⟨i, Nat.lt_succ_of_le hid⟩ : ℝ) := by
  simp [pPolyC_def, hi1, hid]

/-- For $1 \le d$, intersection number $a_i = p_{1, i}^i$ ($0 \le i \le d$), totalized to `0`
outside $i \le d$. -/
noncomputable def pPolyA {X : Type*} {d : ℕ} [Fintype X] (hd : 1 ≤ d)
    (A : Fin (d + 1) → Matrix X X ℂ) (i : ℕ) : ℝ :=
  if hi : i ≤ d then
    (intersectionNumber A ⟨1, Nat.succ_lt_succ hd⟩
      ⟨i, Nat.lt_succ_of_le hi⟩ ⟨i, Nat.lt_succ_of_le hi⟩ : ℝ)
  else 0

/-- Definitional unfolding of `AssociationScheme.pPolyA`. -/
lemma pPolyA_def {X : Type*} {d : ℕ} [Fintype X] (hd : 1 ≤ d)
    (A : Fin (d + 1) → Matrix X X ℂ) (i : ℕ) :
    pPolyA hd A i =
      if hi : i ≤ d then
        (intersectionNumber A ⟨1, Nat.succ_lt_succ hd⟩
          ⟨i, Nat.lt_succ_of_le hi⟩ ⟨i, Nat.lt_succ_of_le hi⟩ : ℝ)
      else 0 := rfl

/-- Evaluation of `pPolyA` on $0 \le i \le d$. -/
@[simp, grind =] lemma pPolyA_apply {X : Type*} {d : ℕ} [Fintype X] (hd : 1 ≤ d)
    (A : Fin (d + 1) → Matrix X X ℂ) {i : ℕ} (hid : i ≤ d) :
    pPolyA hd A i =
      (intersectionNumber A ⟨1, Nat.succ_lt_succ hd⟩
        ⟨i, Nat.lt_succ_of_le hid⟩ ⟨i, Nat.lt_succ_of_le hid⟩ : ℝ) := by
  simp [pPolyA_def, hid]

/-- For $1 \le d$, intersection number $b_i = p_{1, i+1}^i$ ($0 \le i \le d - 1$, i.e.
$i + 1 \le d$), totalized to `0` outside range. -/
noncomputable def pPolyB {X : Type*} {d : ℕ} [Fintype X] (hd : 1 ≤ d)
    (A : Fin (d + 1) → Matrix X X ℂ) (i : ℕ) : ℝ :=
  if hi : i + 1 ≤ d then
    (intersectionNumber A ⟨1, Nat.succ_lt_succ hd⟩
      ⟨i + 1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) hi)⟩
      ⟨i, Nat.lt_succ_of_le (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) hi))⟩ : ℝ)
  else 0

/-- Definitional unfolding of `AssociationScheme.pPolyB`. -/
lemma pPolyB_def {X : Type*} {d : ℕ} [Fintype X] (hd : 1 ≤ d)
    (A : Fin (d + 1) → Matrix X X ℂ) (i : ℕ) :
    pPolyB hd A i =
      if hi : i + 1 ≤ d then
        (intersectionNumber A ⟨1, Nat.succ_lt_succ hd⟩
          ⟨i + 1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) hi)⟩
          ⟨i, Nat.lt_succ_of_le (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) hi))⟩ : ℝ)
      else 0 := rfl

/-- Evaluation of `pPolyB` on $0 \le i \le d - 1$. -/
@[simp, grind =] lemma pPolyB_apply {X : Type*} {d : ℕ} [Fintype X] (hd : 1 ≤ d)
    (A : Fin (d + 1) → Matrix X X ℂ) {i : ℕ} (hi : i + 1 ≤ d) :
    pPolyB hd A i =
      (intersectionNumber A ⟨1, Nat.succ_lt_succ hd⟩
        ⟨i + 1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) hi)⟩
        ⟨i, Nat.lt_succ_of_le (by omega)⟩ : ℝ) := by
  simp [pPolyB_def, hi]

/-- Three-term orthogonal polynomials $u_i \in \mathbb{R}[\lambda]$ ($0 \le i \le d$) for a
$P$-polynomial scheme with $d \ge 1$, defined by $u_0 = 1$, $u_1 = \lambda / k_1$, and
$\lambda u_i = c_i u_{i-1} + a_i u_i + b_i u_{i+1}$ ($1 \le i \le d - 1$), returning `0` beyond $d$.
-/
noncomputable def ppoly {X : Type*} {d : ℕ} [Fintype X] (hd : 1 ≤ d)
    (A : Fin (d + 1) → Matrix X X ℂ) : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.C ((valency A ⟨1, Nat.succ_lt_succ hd⟩ : ℝ)⁻¹) * Polynomial.X
  | n + 2 =>
      if _ : n + 2 ≤ d then
        Polynomial.C ((pPolyB hd A (n + 1))⁻¹) *
          ((Polynomial.X - Polynomial.C (pPolyA hd A (n + 1))) * ppoly hd A (n + 1) -
            Polynomial.C (pPolyC hd A (n + 1)) * ppoly hd A n)
      else 0

@[simp] lemma ppoly_zero {X : Type*} {d : ℕ} [Fintype X] (hd : 1 ≤ d)
    (A : Fin (d + 1) → Matrix X X ℂ) : ppoly hd A 0 = 1 := rfl

@[simp] lemma ppoly_one {X : Type*} {d : ℕ} [Fintype X] (hd : 1 ≤ d)
    (A : Fin (d + 1) → Matrix X X ℂ) :
    ppoly hd A 1 = Polynomial.C ((valency A ⟨1, Nat.succ_lt_succ hd⟩ : ℝ)⁻¹) * Polynomial.X := rfl

lemma ppoly_add_two {X : Type*} {d : ℕ} [Fintype X] (hd : 1 ≤ d)
    (A : Fin (d + 1) → Matrix X X ℂ) {n : ℕ} (hn : n + 2 ≤ d) :
    ppoly hd A (n + 2) =
      Polynomial.C ((pPolyB hd A (n + 1))⁻¹) *
        ((Polynomial.X - Polynomial.C (pPolyA hd A (n + 1))) * ppoly hd A (n + 1) -
          Polynomial.C (pPolyC hd A (n + 1)) * ppoly hd A n) := by
  simp [ppoly, hn]

/-- Eigenvalues $\theta_i = P_{i, 1} \in \mathbb{R}$ ($0 \le i \le d$) for $d \ge 1$. -/
noncomputable def theta {X : Type*} {d : ℕ} [Fintype X] (hd : 1 ≤ d)
    (A E : Fin (d + 1) → Matrix X X ℂ) (i : Fin (d + 1)) : ℝ :=
  (firstEigenmatrix A E i ⟨1, Nat.succ_lt_succ hd⟩).re

/-- Definitional unfolding of `AssociationScheme.theta`. -/
lemma theta_def {X : Type*} {d : ℕ} [Fintype X] (hd : 1 ≤ d)
    (A E : Fin (d + 1) → Matrix X X ℂ) (i : Fin (d + 1)) :
    theta hd A E i = (firstEigenmatrix A E i ⟨1, Nat.succ_lt_succ hd⟩).re := rfl

/-- For $1 \le d$, dual Krein parameter $c^*_i = q_{1, i-1}^i$ ($1 \le i \le d$), totalized to `0`
outside $1 \le i \le d$. -/
noncomputable def qPolyC {X : Type*} {d : ℕ} [Fintype X] (hd : 1 ≤ d)
    (E : Fin (d + 1) → Matrix X X ℂ) (i : ℕ) : ℝ :=
  if hi : 1 ≤ i ∧ i ≤ d then
    (kreinParam E ⟨1, Nat.succ_lt_succ hd⟩
      ⟨i - 1, by omega⟩ ⟨i, Nat.lt_succ_of_le hi.2⟩).re
  else 0

/-- Definitional unfolding of `AssociationScheme.qPolyC`. -/
lemma qPolyC_def {X : Type*} {d : ℕ} [Fintype X] (hd : 1 ≤ d)
    (E : Fin (d + 1) → Matrix X X ℂ) (i : ℕ) :
    qPolyC hd E i =
      if hi : 1 ≤ i ∧ i ≤ d then
        (kreinParam E ⟨1, Nat.succ_lt_succ hd⟩
          ⟨i - 1, by omega⟩ ⟨i, Nat.lt_succ_of_le hi.2⟩).re
      else 0 := rfl

/-- Evaluation of `qPolyC` on $1 \le i \le d$. -/
@[simp, grind =] lemma qPolyC_apply {X : Type*} {d : ℕ} [Fintype X] (hd : 1 ≤ d)
    (E : Fin (d + 1) → Matrix X X ℂ) {i : ℕ} (hi1 : 1 ≤ i) (hid : i ≤ d) :
    qPolyC hd E i =
      (kreinParam E ⟨1, Nat.succ_lt_succ hd⟩
        ⟨i - 1, by omega⟩ ⟨i, Nat.lt_succ_of_le hid⟩).re := by
  simp [qPolyC_def, hi1, hid]

/-- For $1 \le d$, dual Krein parameter $a^*_i = q_{1, i}^i$ ($0 \le i \le d$), totalized to `0`
outside $i \le d$. -/
noncomputable def qPolyA {X : Type*} {d : ℕ} [Fintype X] (hd : 1 ≤ d)
    (E : Fin (d + 1) → Matrix X X ℂ) (i : ℕ) : ℝ :=
  if hi : i ≤ d then
    (kreinParam E ⟨1, Nat.succ_lt_succ hd⟩
      ⟨i, Nat.lt_succ_of_le hi⟩ ⟨i, Nat.lt_succ_of_le hi⟩).re
  else 0

/-- Definitional unfolding of `AssociationScheme.qPolyA`. -/
lemma qPolyA_def {X : Type*} {d : ℕ} [Fintype X] (hd : 1 ≤ d)
    (E : Fin (d + 1) → Matrix X X ℂ) (i : ℕ) :
    qPolyA hd E i =
      if hi : i ≤ d then
        (kreinParam E ⟨1, Nat.succ_lt_succ hd⟩
          ⟨i, Nat.lt_succ_of_le hi⟩ ⟨i, Nat.lt_succ_of_le hi⟩).re
      else 0 := rfl

/-- Evaluation of `qPolyA` on $0 \le i \le d$. -/
@[simp, grind =] lemma qPolyA_apply {X : Type*} {d : ℕ} [Fintype X] (hd : 1 ≤ d)
    (E : Fin (d + 1) → Matrix X X ℂ) {i : ℕ} (hid : i ≤ d) :
    qPolyA hd E i =
      (kreinParam E ⟨1, Nat.succ_lt_succ hd⟩
        ⟨i, Nat.lt_succ_of_le hid⟩ ⟨i, Nat.lt_succ_of_le hid⟩).re := by
  simp [qPolyA_def, hid]

/-- For $1 \le d$, dual Krein parameter $b^*_i = q_{1, i+1}^i$ ($0 \le i \le d - 1$), totalized to
`0` outside range. -/
noncomputable def qPolyB {X : Type*} {d : ℕ} [Fintype X] (hd : 1 ≤ d)
    (E : Fin (d + 1) → Matrix X X ℂ) (i : ℕ) : ℝ :=
  if hi : i + 1 ≤ d then
    (kreinParam E ⟨1, Nat.succ_lt_succ hd⟩
      ⟨i + 1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) hi)⟩
      ⟨i, Nat.lt_succ_of_le (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) hi))⟩).re
  else 0

/-- Definitional unfolding of `AssociationScheme.qPolyB`. -/
lemma qPolyB_def {X : Type*} {d : ℕ} [Fintype X] (hd : 1 ≤ d)
    (E : Fin (d + 1) → Matrix X X ℂ) (i : ℕ) :
    qPolyB hd E i =
      if hi : i + 1 ≤ d then
        (kreinParam E ⟨1, Nat.succ_lt_succ hd⟩
          ⟨i + 1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) hi)⟩
          ⟨i, Nat.lt_succ_of_le (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) hi))⟩).re
      else 0 := rfl

/-- Evaluation of `qPolyB` on $0 \le i \le d - 1$. -/
@[simp, grind =] lemma qPolyB_apply {X : Type*} {d : ℕ} [Fintype X] (hd : 1 ≤ d)
    (E : Fin (d + 1) → Matrix X X ℂ) {i : ℕ} (hi : i + 1 ≤ d) :
    qPolyB hd E i =
      (kreinParam E ⟨1, Nat.succ_lt_succ hd⟩
        ⟨i + 1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) hi)⟩
        ⟨i, Nat.lt_succ_of_le (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) hi))⟩).re := by
  simp [qPolyB_def, hi]

/-- Three-term dual orthogonal polynomials $u^*_i \in \mathbb{R}[\lambda]$ ($0 \le i \le d$) for a
$Q$-polynomial ordering with $d \ge 1$, defined by $u^*_0 = 1$, $u^*_1 = \lambda / m_1$, and
$\lambda u^*_i = c^*_i u^*_{i-1} + a^*_i u^*_i + b^*_i u^*_{i+1}$ ($1 \le i \le d - 1$),
returning `0` beyond $d$. -/
noncomputable def qpoly {X : Type*} {d : ℕ} [Fintype X] (hd : 1 ≤ d)
    (E : Fin (d + 1) → Matrix X X ℂ) : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.C ((AssociationScheme.multiplicity (E ⟨1, Nat.succ_lt_succ hd⟩) : ℝ)⁻¹) *
      Polynomial.X
  | n + 2 =>
      if _ : n + 2 ≤ d then
        Polynomial.C ((qPolyB hd E (n + 1))⁻¹) *
          ((Polynomial.X - Polynomial.C (qPolyA hd E (n + 1))) * qpoly hd E (n + 1) -
            Polynomial.C (qPolyC hd E (n + 1)) * qpoly hd E n)
      else 0

@[simp] lemma qpoly_zero {X : Type*} {d : ℕ} [Fintype X] (hd : 1 ≤ d)
    (E : Fin (d + 1) → Matrix X X ℂ) : qpoly hd E 0 = 1 := rfl

@[simp] lemma qpoly_one {X : Type*} {d : ℕ} [Fintype X] (hd : 1 ≤ d)
    (E : Fin (d + 1) → Matrix X X ℂ) :
    qpoly hd E 1 =
      Polynomial.C ((AssociationScheme.multiplicity (E ⟨1, Nat.succ_lt_succ hd⟩) : ℝ)⁻¹) *
        Polynomial.X := rfl

lemma qpoly_add_two {X : Type*} {d : ℕ} [Fintype X] (hd : 1 ≤ d)
    (E : Fin (d + 1) → Matrix X X ℂ) {n : ℕ} (hn : n + 2 ≤ d) :
    qpoly hd E (n + 2) =
      Polynomial.C ((qPolyB hd E (n + 1))⁻¹) *
        ((Polynomial.X - Polynomial.C (qPolyA hd E (n + 1))) * qpoly hd E (n + 1) -
          Polynomial.C (qPolyC hd E (n + 1)) * qpoly hd E n) := by
  simp [qpoly, hn]

/-- Dual eigenvalues $\theta^*_i = Q_{i, 1} \in \mathbb{R}$ ($0 \le i \le d$) for $d \ge 1$. -/
noncomputable def thetaDual {X : Type*} {d : ℕ} [Fintype X] (hd : 1 ≤ d)
    (A E : Fin (d + 1) → Matrix X X ℂ) (i : Fin (d + 1)) : ℝ :=
  (secondEigenmatrix A E i ⟨1, Nat.succ_lt_succ hd⟩).re

/-- Definitional unfolding of `AssociationScheme.thetaDual`. -/
lemma thetaDual_def {X : Type*} {d : ℕ} [Fintype X] (hd : 1 ≤ d)
    (A E : Fin (d + 1) → Matrix X X ℂ) (i : Fin (d + 1)) :
    thetaDual hd A E i = (secondEigenmatrix A E i ⟨1, Nat.succ_lt_succ hd⟩).re := rfl

end AssociationScheme

end AskeyWilsonParametersAndDuality

open Papers.arxiv_2405_10491.AssociationScheme

section PAndQPolynomialEigenvalueLemmas

variable {X : Type*} {d : ℕ} [Fintype X] [DecidableEq X]

lemma IsSymmAssociationScheme.IsPPolynomial.pPolyC_pos
    {A : Fin (d + 1) → Matrix X X ℂ} {hsym : IsSymmAssociationScheme (0 : Fin (d + 1)) A}
    (hP : IsSymmAssociationScheme.IsPPolynomial hsym) (hd : 1 ≤ d) {i : ℕ} (hi1 : 1 ≤ i)
    (hid : i ≤ d) : 0 < pPolyC hd A i := by
  rw [pPolyC_apply hd A hi1 hid]
  have hne := hP.2 ⟨i, Nat.lt_succ_of_le hid⟩ ⟨1, Nat.succ_lt_succ hd⟩
    ⟨i - 1, by omega⟩ (Or.inl (by dsimp; omega))
  exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)

lemma IsSymmAssociationScheme.IsPPolynomial.pPolyB_pos
    {A : Fin (d + 1) → Matrix X X ℂ} {hsym : IsSymmAssociationScheme (0 : Fin (d + 1)) A}
    (hP : IsSymmAssociationScheme.IsPPolynomial hsym) (hd : 1 ≤ d) {i : ℕ} (hi : i + 1 ≤ d) :
    0 < pPolyB hd A i := by
  rw [pPolyB_apply hd A hi]
  let i₀ : Fin (d + 1) := ⟨i, Nat.lt_succ_of_le (by omega)⟩
  let i₁ : Fin (d + 1) := ⟨i + 1, Nat.succ_lt_succ (by omega)⟩
  let e₁ : Fin (d + 1) := ⟨1, Nat.succ_lt_succ hd⟩
  have hrec := hsym.1.valency_mul_intersectionNumber_right e₁ i₁ i₀
  rw [hsym.1.transposeIndex_eq_self_of_isSymm (hsym.isSymm e₁)] at hrec
  have hne : intersectionNumber A e₁ i₀ i₁ ≠ 0 :=
    hP.2 i₁ e₁ i₀ (Or.inl (by dsimp [i₁, e₁, i₀]; omega))
  have hki₀ : 0 < valency A i₀ := hsym.1.valency_pos i₀
  have hki₁ : 0 < valency A i₁ := hsym.1.valency_pos i₁
  have hpos_rhs : 0 < valency A i₁ * intersectionNumber A e₁ i₀ i₁ :=
    Nat.mul_pos hki₁ (Nat.pos_of_ne_zero hne)
  rw [← hrec] at hpos_rhs
  exact Nat.cast_pos.mpr (Nat.pos_of_mul_pos_left hpos_rhs)

lemma IsAssociationScheme.IsPrimitiveIdempotentBasis.IsQPolynomial.qPolyC_pos
    {A E : Fin (d + 1) → Matrix X X ℂ} {hA : IsAssociationScheme (0 : Fin (d + 1)) A}
    {hE : hA.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E}
    (hQ : IsAssociationScheme.IsPrimitiveIdempotentBasis.IsQPolynomial hE)
    (hd : 1 ≤ d) {i : ℕ} (hi1 : 1 ≤ i) (hid : i ≤ d) :
    0 < qPolyC hd E i := by
  rw [qPolyC_apply hd E hi1 hid]
  have hnonneg := hE.re_kreinParam_nonneg ⟨1, Nat.succ_lt_succ hd⟩
    ⟨i - 1, by omega⟩ ⟨i, Nat.lt_succ_of_le hid⟩
  have hne := ((IsAssociationScheme.IsPrimitiveIdempotentBasis.isQPolynomial_iff_re hE).mp hQ).2
    ⟨i, Nat.lt_succ_of_le hid⟩ ⟨1, Nat.succ_lt_succ hd⟩ ⟨i - 1, by omega⟩
    (Or.inl (by dsimp; omega))
  exact lt_of_le_of_ne hnonneg hne.symm

lemma IsAssociationScheme.IsPrimitiveIdempotentBasis.IsQPolynomial.qPolyB_pos
    {A E : Fin (d + 1) → Matrix X X ℂ} (hsym : IsSymmAssociationScheme (0 : Fin (d + 1)) A)
    {hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E}
    (hQ : IsAssociationScheme.IsPrimitiveIdempotentBasis.IsQPolynomial hE)
    (hd : 1 ≤ d) {i : ℕ} (hi : i + 1 ≤ d) :
    0 < qPolyB hd E i := by
  rw [qPolyB_apply hd E hi]
  let i₀ : Fin (d + 1) := ⟨i, Nat.lt_succ_of_le (by omega)⟩
  let i₁ : Fin (d + 1) := ⟨i + 1, Nat.succ_lt_succ (by omega)⟩
  let e₁ : Fin (d + 1) := ⟨1, Nat.succ_lt_succ hd⟩
  have hrec := congr_arg Complex.re (hE.multiplicity_mul_kreinParam_of_isSymm hsym e₁ i₁ i₀)
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] at hrec
  have hpos_c : 0 < (kreinParam E e₁ i₀ i₁).re := by
    have hnonneg := hE.re_kreinParam_nonneg e₁ i₀ i₁
    have hne := ((IsAssociationScheme.IsPrimitiveIdempotentBasis.isQPolynomial_iff_re hE).mp hQ).2
      i₁ e₁ i₀ (Or.inl (by dsimp [i₁, e₁, i₀]; omega))
    exact lt_of_le_of_ne hnonneg hne.symm
  have hm₀ : (0 : ℝ) < AssociationScheme.multiplicity (E i₀) :=
    Nat.cast_pos.mpr (hE.multiplicity_pos i₀)
  have hm₁ : (0 : ℝ) < AssociationScheme.multiplicity (E i₁) :=
    Nat.cast_pos.mpr (hE.multiplicity_pos i₁)
  have hprod_pos : 0 < (AssociationScheme.multiplicity (E i₀) : ℝ) *
      (kreinParam E e₁ i₁ i₀).re := by
    rw [hrec]
    exact mul_pos hm₁ hpos_c
  exact pos_of_mul_pos_right hprod_pos hm₀.le

private lemma firstEigenmatrix_mul_three_term {A E : Fin (d + 1) → Matrix X X ℂ}
    {hsym : IsSymmAssociationScheme (0 : Fin (d + 1)) A}
    (hP : IsSymmAssociationScheme.IsPPolynomial hsym)
    (hd : 1 ≤ d) (hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E)
    (i : Fin (d + 1)) {n : ℕ} (hn : n + 2 ≤ d) :
    let e₁ : Fin (d + 1) := ⟨1, Nat.succ_lt_succ hd⟩
    let fn : Fin (d + 1) := ⟨n, by omega⟩
    let fn1 : Fin (d + 1) := ⟨n + 1, by omega⟩
    let fn2 : Fin (d + 1) := ⟨n + 2, Nat.lt_succ_of_le hn⟩
    theta hd A E i * (firstEigenmatrix A E i fn1).re =
      (intersectionNumber A e₁ fn1 fn : ℝ) * (firstEigenmatrix A E i fn).re +
        pPolyA hd A (n + 1) * (firstEigenmatrix A E i fn1).re +
        (intersectionNumber A e₁ fn1 fn2 : ℝ) * (firstEigenmatrix A E i fn2).re := by
  intro e₁ fn fn1 fn2
  have hmul : (A e₁ * A fn1) * E i =
      (firstEigenmatrix A E i e₁ * firstEigenmatrix A E i fn1) • E i := by
    rw [Matrix.mul_assoc, hE.adj_mul_idempotent, Matrix.mul_smul, hE.adj_mul_idempotent,
      smul_smul, mul_comm]
  have hsum : (A e₁ * A fn1) * E i =
      (∑ h : Fin (d + 1),
        (intersectionNumber A e₁ fn1 h : ℂ) * firstEigenmatrix A E i h) • E i := by
    rw [hsym.1.mul_eq_sum_intersectionNumber e₁ fn1, Finset.sum_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Matrix.smul_mul, hE.adj_mul_idempotent, smul_smul]
  have hscalar_c : firstEigenmatrix A E i e₁ * firstEigenmatrix A E i fn1 =
      ∑ h : Fin (d + 1), (intersectionNumber A e₁ fn1 h : ℂ) * firstEigenmatrix A E i h := by
    have hdiff : ((firstEigenmatrix A E i e₁ * firstEigenmatrix A E i fn1) -
        ∑ h : Fin (d + 1),
          (intersectionNumber A e₁ fn1 h : ℂ) * firstEigenmatrix A E i h) • E i = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact hmul.symm.trans hsum
    exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right (hE.ne_zero i))
  have hscalar : theta hd A E i * (firstEigenmatrix A E i fn1).re =
      ∑ h : Fin (d + 1),
        (intersectionNumber A e₁ fn1 h : ℝ) * (firstEigenmatrix A E i h).re := by
    have hc := congr_arg Complex.re hscalar_c
    rw [Complex.mul_re, hE.im_firstEigenmatrix_eq_zero_of_isSymm hsym i e₁,
      hE.im_firstEigenmatrix_eq_zero_of_isSymm hsym i fn1, mul_zero, sub_zero, Complex.re_sum]
      at hc
    rw [theta_def, hc]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    simp [Complex.mul_re]
  rw [hscalar]
  have h01 : fn ≠ fn1 := by simp [Fin.ext_iff, fn, fn1]
  have h02 : fn ≠ fn2 := by simp [Fin.ext_iff, fn, fn2]
  have h12 : fn1 ≠ fn2 := by simp [Fin.ext_iff, fn1, fn2]
  have hvanish : ∀ h : Fin (d + 1), h ≠ fn → h ≠ fn1 → h ≠ fn2 →
      intersectionNumber A e₁ fn1 h = 0 := fun h hf0 hf1 hf2 ↦ by
    have hvals : h.val ≠ n ∧ h.val ≠ n + 1 ∧ h.val ≠ n + 2 :=
      ⟨fun hv ↦ hf0 (Fin.ext hv), fun hv ↦ hf1 (Fin.ext hv), fun hv ↦ hf2 (Fin.ext hv)⟩
    refine hP.1 h e₁ fn1 ?_
    dsimp [e₁, fn1]
    omega
  have hsum3 : (∑ h : Fin (d + 1),
      (intersectionNumber A e₁ fn1 h : ℝ) * (firstEigenmatrix A E i h).re) =
      (intersectionNumber A e₁ fn1 fn : ℝ) * (firstEigenmatrix A E i fn).re +
        (intersectionNumber A e₁ fn1 fn1 : ℝ) * (firstEigenmatrix A E i fn1).re +
        (intersectionNumber A e₁ fn1 fn2 : ℝ) * (firstEigenmatrix A E i fn2).re := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ fn),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ fn1⟩),
      ← Finset.add_sum_erase _ _
        (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_erase.mpr ⟨h02.symm, Finset.mem_univ fn2⟩⟩)]
    have hrest : ∑ h ∈ ((Finset.univ.erase fn).erase fn1).erase fn2,
        (intersectionNumber A e₁ fn1 h : ℝ) * (firstEigenmatrix A E i h).re = 0 := by
      refine Finset.sum_eq_zero fun h hh ↦ ?_
      have hh2 := Finset.mem_erase.mp hh
      have hh1 := Finset.mem_erase.mp hh2.2
      have hh0 := Finset.mem_erase.mp hh1.2
      rw [hvanish h hh0.1 hh1.1 hh2.1, Nat.cast_zero, zero_mul]
    rw [hrest, add_zero, add_assoc]
  rw [hsum3, pPolyA_apply hd A (by omega : n + 1 ≤ d)]

/-- Lemma `\label{lem:Pij}`: in a $P$-polynomial symmetric association scheme with $d \ge 1$,
$P_{i, j} = k_j u_j(\theta_i)$ for all $0 \le i, j \le d$. -/
theorem IsSymmAssociationScheme.IsPPolynomial.firstEigenmatrix_eq_valency_mul_ppoly
    {A E : Fin (d + 1) → Matrix X X ℂ} {hsym : IsSymmAssociationScheme (0 : Fin (d + 1)) A}
    (hP : IsSymmAssociationScheme.IsPPolynomial hsym) (hd : 1 ≤ d)
    (hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E) (i j : Fin (d + 1)) :
    (firstEigenmatrix A E i j).re =
      (valency A j : ℝ) * (ppoly hd A j.val).eval (theta hd A E i) := by
  have hmain : ∀ n : ℕ, ∀ hn : n ≤ d,
      (firstEigenmatrix A E i ⟨n, Nat.lt_succ_of_le hn⟩).re =
        (valency A ⟨n, Nat.lt_succ_of_le hn⟩ : ℝ) *
          (ppoly hd A n).eval (theta hd A E i) := fun n ↦
    Nat.strong_induction_on n fun n ih hn ↦ by
      rcases n with _ | _ | k
      · rw [ppoly_zero, Polynomial.eval_one, mul_one]
        have hf0 : firstEigenmatrix A E i (0 : Fin (d + 1)) = 1 := hE.firstEigenmatrix_i₀ i
        have hv0 : valency A (0 : Fin (d + 1)) = 1 := hsym.1.valency_i₀
        change (firstEigenmatrix A E i (0 : Fin (d + 1))).re = (valency A (0 : Fin (d + 1)) : ℝ)
        rw [hf0, hv0]
        simp
      · rw [ppoly_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ← mul_assoc]
        have hkpos : (valency A ⟨1, Nat.succ_lt_succ hd⟩ : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (hsym.1.valency_pos ⟨1, Nat.succ_lt_succ hd⟩).ne'
        rw [mul_inv_cancel₀ hkpos, one_mul, theta_def]
      · have hk0 : k ≤ d := by omega
        have hk1 : k + 1 ≤ d := by omega
        have ih0 := ih k (by omega) hk0
        have ih1 := ih (k + 1) (by omega) hk1
        let e₁ : Fin (d + 1) := ⟨1, Nat.succ_lt_succ hd⟩
        let fk : Fin (d + 1) := ⟨k, Nat.lt_succ_of_le hk0⟩
        let fk1 : Fin (d + 1) := ⟨k + 1, Nat.lt_succ_of_le hk1⟩
        let fk2 : Fin (d + 1) := ⟨k + 2, Nat.lt_succ_of_le hn⟩
        have h3 := firstEigenmatrix_mul_three_term hP hd hE i hn
        change theta hd A E i * (firstEigenmatrix A E i fk1).re =
          (intersectionNumber A e₁ fk1 fk : ℝ) * (firstEigenmatrix A E i fk).re +
            pPolyA hd A (k + 1) * (firstEigenmatrix A E i fk1).re +
            (intersectionNumber A e₁ fk1 fk2 : ℝ) * (firstEigenmatrix A E i fk2).re at h3
        have hrecL : (valency A fk : ℝ) * (intersectionNumber A e₁ fk1 fk : ℝ) =
            (valency A fk1 : ℝ) * pPolyC hd A (k + 1) := by
          rw [pPolyC_apply hd A (by omega) hk1]
          have hr := hsym.1.valency_mul_intersectionNumber_right e₁ fk1 fk
          rw [hsym.1.transposeIndex_eq_self_of_isSymm (hsym.isSymm e₁)] at hr
          exact_mod_cast hr
        have hrecR : (valency A fk2 : ℝ) * (intersectionNumber A e₁ fk1 fk2 : ℝ) =
            (valency A fk1 : ℝ) * pPolyB hd A (k + 1) := by
          rw [pPolyB_apply hd A hn]
          have hr := hsym.1.valency_mul_intersectionNumber_right e₁ fk1 fk2
          rw [hsym.1.transposeIndex_eq_self_of_isSymm (hsym.isSymm e₁)] at hr
          exact_mod_cast hr
        have hp_ne : (intersectionNumber A e₁ fk1 fk2 : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (hP.2 fk2 e₁ fk1 (Or.inl (by dsimp [fk2, e₁, fk1]; omega)))
        have hb_pos : 0 < pPolyB hd A (k + 1) := hP.pPolyB_pos hd hn
        have heval_rec : pPolyB hd A (k + 1) * (ppoly hd A (k + 2)).eval (theta hd A E i) =
            (theta hd A E i - pPolyA hd A (k + 1)) * (ppoly hd A (k + 1)).eval (theta hd A E i) -
              pPolyC hd A (k + 1) * (ppoly hd A k).eval (theta hd A E i) := by
          rw [ppoly_add_two hd A hn, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C,
            ← mul_assoc, mul_inv_cancel₀ hb_pos.ne', one_mul]
        have heval_fk : (firstEigenmatrix A E i fk).re =
            (valency A fk : ℝ) * (ppoly hd A k).eval (theta hd A E i) := ih0
        have heval_fk1 : (firstEigenmatrix A E i fk1).re =
            (valency A fk1 : ℝ) * (ppoly hd A (k + 1)).eval (theta hd A E i) := ih1
        rw [heval_fk, heval_fk1] at h3
        have hstep : (intersectionNumber A e₁ fk1 fk2 : ℝ) * (firstEigenmatrix A E i fk2).re =
            (intersectionNumber A e₁ fk1 fk2 : ℝ) *
              ((valency A fk2 : ℝ) * (ppoly hd A (k + 2)).eval (theta hd A E i)) := by
          calc (intersectionNumber A e₁ fk1 fk2 : ℝ) * (firstEigenmatrix A E i fk2).re
              = (valency A fk1 : ℝ) *
                  ((theta hd A E i - pPolyA hd A (k + 1)) *
                      (ppoly hd A (k + 1)).eval (theta hd A E i)) -
                  ((valency A fk : ℝ) * (intersectionNumber A e₁ fk1 fk : ℝ)) *
                    (ppoly hd A k).eval (theta hd A E i) := by linarith
            _ = (valency A fk1 : ℝ) *
                  ((theta hd A E i - pPolyA hd A (k + 1)) *
                      (ppoly hd A (k + 1)).eval (theta hd A E i) -
                    pPolyC hd A (k + 1) * (ppoly hd A k).eval (theta hd A E i)) := by
                rw [hrecL]; ring
            _ = (valency A fk1 : ℝ) * pPolyB hd A (k + 1) *
                  (ppoly hd A (k + 2)).eval (theta hd A E i) := by
                rw [← heval_rec]; ring
            _ = (intersectionNumber A e₁ fk1 fk2 : ℝ) *
                  ((valency A fk2 : ℝ) * (ppoly hd A (k + 2)).eval (theta hd A E i)) := by
                rw [← hrecR]; ring
        exact mul_left_cancel₀ hp_ne hstep
  simpa using hmain j.val (Nat.le_of_lt_succ j.isLt)

private lemma secondEigenmatrix_mul_three_term {A E : Fin (d + 1) → Matrix X X ℂ}
    (hsym : IsSymmAssociationScheme (0 : Fin (d + 1)) A)
    {hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E}
    (hQ : IsAssociationScheme.IsPrimitiveIdempotentBasis.IsQPolynomial hE)
    (hd : 1 ≤ d) (i : Fin (d + 1)) {n : ℕ} (hn : n + 2 ≤ d) :
    let e₁ : Fin (d + 1) := ⟨1, Nat.succ_lt_succ hd⟩
    let fn : Fin (d + 1) := ⟨n, by omega⟩
    let fn1 : Fin (d + 1) := ⟨n + 1, by omega⟩
    let fn2 : Fin (d + 1) := ⟨n + 2, Nat.lt_succ_of_le hn⟩
    thetaDual hd A E i * (secondEigenmatrix A E i fn1).re =
      (kreinParam E e₁ fn1 fn).re * (secondEigenmatrix A E i fn).re +
        qPolyA hd E (n + 1) * (secondEigenmatrix A E i fn1).re +
        (kreinParam E e₁ fn1 fn2).re * (secondEigenmatrix A E i fn2).re := by
  intro e₁ fn fn1 fn2
  have hcard_ne : (Fintype.card X : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hsym.1.nonempty_vertex).ne'
  have hlhs := hE.hadamard_eq_sum_secondEigenmatrix e₁ fn1
  have hrhs : E e₁ ⊙ E fn1 = (((Fintype.card X : ℂ) ^ 2)⁻¹) •
      ∑ r : Fin (d + 1),
        (∑ h : Fin (d + 1), kreinParam E e₁ fn1 h * secondEigenmatrix A E r h) • A r := by
    have h1 : ∀ h : Fin (d + 1),
        kreinParam E e₁ fn1 h •
          (((Fintype.card X : ℂ)⁻¹) • ∑ r : Fin (d + 1), secondEigenmatrix A E r h • A r) =
          ((Fintype.card X : ℂ)⁻¹) •
            ∑ r : Fin (d + 1), (kreinParam E e₁ fn1 h * secondEigenmatrix A E r h) • A r :=
      fun h ↦ by
        rw [smul_comm, Finset.smul_sum]
        refine congr_arg _ (Finset.sum_congr rfl fun r _ ↦ ?_)
        rw [smul_smul]
    calc E e₁ ⊙ E fn1
        = ((Fintype.card X : ℂ)⁻¹) •
            ∑ h : Fin (d + 1), kreinParam E e₁ fn1 h •
              (((Fintype.card X : ℂ)⁻¹) • ∑ r : Fin (d + 1), secondEigenmatrix A E r h • A r) := by
          rw [hE.hadamard_eq_smul_sum_kreinParam e₁ fn1]
          congr 1
          exact Finset.sum_congr rfl fun h _ ↦ by rw [← hE.idempotent_eq_sum_secondEigenmatrix h]
      _ = (((Fintype.card X : ℂ) ^ 2)⁻¹) •
            ∑ h : Fin (d + 1), ∑ r : Fin (d + 1),
              (kreinParam E e₁ fn1 h * secondEigenmatrix A E r h) • A r := by
          simp_rw [h1, ← Finset.smul_sum, smul_smul, ← mul_inv, ← pow_two]
      _ = (((Fintype.card X : ℂ) ^ 2)⁻¹) •
            ∑ r : Fin (d + 1),
              (∑ h : Fin (d + 1), kreinParam E e₁ fn1 h * secondEigenmatrix A E r h) • A r := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp_rw [← Finset.sum_smul]
  have hdiff : ∑ r : Fin (d + 1),
      (secondEigenmatrix A E r e₁ * secondEigenmatrix A E r fn1 -
        ∑ h : Fin (d + 1), kreinParam E e₁ fn1 h * secondEigenmatrix A E r h) • A r = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
    exact smul_right_injective (Matrix X X ℂ) (inv_ne_zero (pow_ne_zero 2 hcard_ne))
      (hlhs.symm.trans hrhs)
  have hscalar_c := sub_eq_zero.mp
    (Fintype.linearIndependent_iff.mp hsym.1.linearIndependent _ hdiff i)
  have hscalar : thetaDual hd A E i * (secondEigenmatrix A E i fn1).re =
      ∑ h : Fin (d + 1), (kreinParam E e₁ fn1 h).re * (secondEigenmatrix A E i h).re := by
    have hc := congr_arg Complex.re hscalar_c
    rw [Complex.mul_re, hE.im_secondEigenmatrix_eq_zero_of_isSymm hsym i e₁,
      hE.im_secondEigenmatrix_eq_zero_of_isSymm hsym i fn1, mul_zero, sub_zero, Complex.re_sum]
      at hc
    rw [thetaDual_def, hc]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Complex.mul_re, hE.im_kreinParam_eq_zero e₁ fn1 h,
      hE.im_secondEigenmatrix_eq_zero_of_isSymm hsym i h, mul_zero, sub_zero]
  rw [hscalar]
  have h01 : fn ≠ fn1 := by simp [Fin.ext_iff, fn, fn1]
  have h02 : fn ≠ fn2 := by simp [Fin.ext_iff, fn, fn2]
  have h12 : fn1 ≠ fn2 := by simp [Fin.ext_iff, fn1, fn2]
  have hvanish : ∀ h : Fin (d + 1), h ≠ fn → h ≠ fn1 → h ≠ fn2 →
      (kreinParam E e₁ fn1 h).re = 0 := fun h hf0 hf1 hf2 ↦ by
    have hvals : h.val ≠ n ∧ h.val ≠ n + 1 ∧ h.val ≠ n + 2 :=
      ⟨fun hv ↦ hf0 (Fin.ext hv), fun hv ↦ hf1 (Fin.ext hv), fun hv ↦ hf2 (Fin.ext hv)⟩
    refine ((IsAssociationScheme.IsPrimitiveIdempotentBasis.isQPolynomial_iff_re hE).mp hQ).1
      h e₁ fn1 ?_
    dsimp [e₁, fn1]
    omega
  have hsum3 : (∑ h : Fin (d + 1),
      (kreinParam E e₁ fn1 h).re * (secondEigenmatrix A E i h).re) =
      (kreinParam E e₁ fn1 fn).re * (secondEigenmatrix A E i fn).re +
        (kreinParam E e₁ fn1 fn1).re * (secondEigenmatrix A E i fn1).re +
        (kreinParam E e₁ fn1 fn2).re * (secondEigenmatrix A E i fn2).re := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ fn),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ fn1⟩),
      ← Finset.add_sum_erase _ _
        (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_erase.mpr ⟨h02.symm, Finset.mem_univ fn2⟩⟩)]
    have hrest : ∑ h ∈ ((Finset.univ.erase fn).erase fn1).erase fn2,
        (kreinParam E e₁ fn1 h).re * (secondEigenmatrix A E i h).re = 0 := by
      refine Finset.sum_eq_zero fun h hh ↦ ?_
      have hh2 := Finset.mem_erase.mp hh
      have hh1 := Finset.mem_erase.mp hh2.2
      have hh0 := Finset.mem_erase.mp hh1.2
      rw [hvanish h hh0.1 hh1.1 hh2.1, zero_mul]
    rw [hrest, add_zero, add_assoc]
  rw [hsum3, qPolyA_apply hd E (by omega : n + 1 ≤ d)]

/-- Lemma `\label{lem:Qij}`: for a $Q$-polynomial ordering of a symmetric association scheme with
$d \ge 1$, $Q_{i, j} = m_j u^*_j(\theta^*_i)$ for all $0 \le i, j \le d$. -/
theorem AssociationScheme.secondEigenmatrix_eq_multiplicity_mul_qpoly
    {A E : Fin (d + 1) → Matrix X X ℂ} (hsym : IsSymmAssociationScheme (0 : Fin (d + 1)) A)
    {hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E}
    (hQ : IsAssociationScheme.IsPrimitiveIdempotentBasis.IsQPolynomial hE)
    (hd : 1 ≤ d) (i j : Fin (d + 1)) :
    (secondEigenmatrix A E i j).re =
      (AssociationScheme.multiplicity (E j) : ℝ) *
        (qpoly hd E j.val).eval (thetaDual hd A E i) := by
  have hmain : ∀ n : ℕ, ∀ hn : n ≤ d,
      (secondEigenmatrix A E i ⟨n, Nat.lt_succ_of_le hn⟩).re =
        (AssociationScheme.multiplicity (E ⟨n, Nat.lt_succ_of_le hn⟩) : ℝ) *
          (qpoly hd E n).eval (thetaDual hd A E i) := fun n ↦
    Nat.strong_induction_on n fun n ih hn ↦ by
      rcases n with _ | _ | k
      · rw [qpoly_zero, Polynomial.eval_one, mul_one]
        have hq0 : secondEigenmatrix A E i (0 : Fin (d + 1)) = 1 := hE.secondEigenmatrix_j₀ i
        have hm0 : AssociationScheme.multiplicity (E (0 : Fin (d + 1))) = 1 := hE.multiplicity_j₀
        change (secondEigenmatrix A E i (0 : Fin (d + 1))).re =
          (AssociationScheme.multiplicity (E (0 : Fin (d + 1))) : ℝ)
        rw [hq0, hm0]
        simp
      · rw [qpoly_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ← mul_assoc]
        have hmpos : (AssociationScheme.multiplicity (E ⟨1, Nat.succ_lt_succ hd⟩) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (hE.multiplicity_pos ⟨1, Nat.succ_lt_succ hd⟩).ne'
        rw [mul_inv_cancel₀ hmpos, one_mul, thetaDual_def]
      · have hk0 : k ≤ d := by omega
        have hk1 : k + 1 ≤ d := by omega
        have ih0 := ih k (by omega) hk0
        have ih1 := ih (k + 1) (by omega) hk1
        let e₁ : Fin (d + 1) := ⟨1, Nat.succ_lt_succ hd⟩
        let fk : Fin (d + 1) := ⟨k, Nat.lt_succ_of_le hk0⟩
        let fk1 : Fin (d + 1) := ⟨k + 1, Nat.lt_succ_of_le hk1⟩
        let fk2 : Fin (d + 1) := ⟨k + 2, Nat.lt_succ_of_le hn⟩
        have h3 := secondEigenmatrix_mul_three_term hsym hQ hd i hn
        change thetaDual hd A E i * (secondEigenmatrix A E i fk1).re =
          (kreinParam E e₁ fk1 fk).re * (secondEigenmatrix A E i fk).re +
            qPolyA hd E (k + 1) * (secondEigenmatrix A E i fk1).re +
            (kreinParam E e₁ fk1 fk2).re * (secondEigenmatrix A E i fk2).re at h3
        have hrecL : (AssociationScheme.multiplicity (E fk) : ℝ) *
            (kreinParam E e₁ fk1 fk).re =
            (AssociationScheme.multiplicity (E fk1) : ℝ) * qPolyC hd E (k + 1) := by
          rw [qPolyC_apply hd E (by omega) hk1,
            show (⟨k + 1 - 1, by omega⟩ : Fin (d + 1)) = fk from Fin.ext (Nat.add_sub_cancel k 1)]
          have hr := congr_arg Complex.re
            (hE.multiplicity_mul_kreinParam_of_isSymm hsym e₁ fk1 fk)
          simpa only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
            using hr
        have hrecR : (AssociationScheme.multiplicity (E fk2) : ℝ) *
            (kreinParam E e₁ fk1 fk2).re =
            (AssociationScheme.multiplicity (E fk1) : ℝ) * qPolyB hd E (k + 1) := by
          rw [qPolyB_apply hd E hn]
          have hr := congr_arg Complex.re
            (hE.multiplicity_mul_kreinParam_of_isSymm hsym e₁ fk1 fk2)
          simpa only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
            using hr
        have hq_ne : (kreinParam E e₁ fk1 fk2).re ≠ 0 :=
          ((IsAssociationScheme.IsPrimitiveIdempotentBasis.isQPolynomial_iff_re hE).mp hQ).2
            fk2 e₁ fk1 (Or.inl (by dsimp [fk2, e₁, fk1]; omega))
        have hb_pos : 0 < qPolyB hd E (k + 1) := hQ.qPolyB_pos hsym hd hn
        have heval_rec : qPolyB hd E (k + 1) * (qpoly hd E (k + 2)).eval (thetaDual hd A E i) =
            (thetaDual hd A E i - qPolyA hd E (k + 1)) *
                (qpoly hd E (k + 1)).eval (thetaDual hd A E i) -
              qPolyC hd E (k + 1) * (qpoly hd E k).eval (thetaDual hd A E i) := by
          rw [qpoly_add_two hd E hn, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C,
            ← mul_assoc, mul_inv_cancel₀ hb_pos.ne', one_mul]
        have heval_fk : (secondEigenmatrix A E i fk).re =
            (AssociationScheme.multiplicity (E fk) : ℝ) *
              (qpoly hd E k).eval (thetaDual hd A E i) := ih0
        have heval_fk1 : (secondEigenmatrix A E i fk1).re =
            (AssociationScheme.multiplicity (E fk1) : ℝ) *
              (qpoly hd E (k + 1)).eval (thetaDual hd A E i) := ih1
        rw [heval_fk, heval_fk1] at h3
        have hstep : (kreinParam E e₁ fk1 fk2).re * (secondEigenmatrix A E i fk2).re =
            (kreinParam E e₁ fk1 fk2).re *
              ((AssociationScheme.multiplicity (E fk2) : ℝ) *
                (qpoly hd E (k + 2)).eval (thetaDual hd A E i)) := by
          calc (kreinParam E e₁ fk1 fk2).re * (secondEigenmatrix A E i fk2).re
              = (AssociationScheme.multiplicity (E fk1) : ℝ) *
                  ((thetaDual hd A E i - qPolyA hd E (k + 1)) *
                      (qpoly hd E (k + 1)).eval (thetaDual hd A E i)) -
                  ((AssociationScheme.multiplicity (E fk) : ℝ) *
                      (kreinParam E e₁ fk1 fk).re) *
                    (qpoly hd E k).eval (thetaDual hd A E i) := by linarith
            _ = (AssociationScheme.multiplicity (E fk1) : ℝ) *
                  ((thetaDual hd A E i - qPolyA hd E (k + 1)) *
                      (qpoly hd E (k + 1)).eval (thetaDual hd A E i) -
                    qPolyC hd E (k + 1) * (qpoly hd E k).eval (thetaDual hd A E i)) := by
                rw [hrecL]; ring
            _ = (AssociationScheme.multiplicity (E fk1) : ℝ) * qPolyB hd E (k + 1) *
                  (qpoly hd E (k + 2)).eval (thetaDual hd A E i) := by
                rw [← heval_rec]; ring
            _ = (kreinParam E e₁ fk1 fk2).re *
                  ((AssociationScheme.multiplicity (E fk2) : ℝ) *
                    (qpoly hd E (k + 2)).eval (thetaDual hd A E i)) := by
                rw [← hrecR]; ring
        exact mul_left_cancel₀ hq_ne hstep
  simpa using hmain j.val (Nat.le_of_lt_succ j.isLt)

/-- **Askey--Wilson duality** (`prop:AW`, `\eqref{eq:AW}`): if a symmetric association scheme with
$d \ge 1$ is $P$-polynomial and $(E_i)_{i=0}^d$ is a $Q$-polynomial ordering of its primitive
idempotents, then $u_i(\theta_j) = u^*_j(\theta^*_i)$ for all $0 \le i, j \le d$. -/
theorem AssociationScheme.ppoly_eval_theta_eq_qpoly_eval_thetaDual
    {A E : Fin (d + 1) → Matrix X X ℂ} {hsym : IsSymmAssociationScheme (0 : Fin (d + 1)) A}
    (hP : IsSymmAssociationScheme.IsPPolynomial hsym) (hd : 1 ≤ d)
    {hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E}
    (hQ : IsAssociationScheme.IsPrimitiveIdempotentBasis.IsQPolynomial hE)
    (i j : Fin (d + 1)) :
    (ppoly hd A i.val).eval (theta hd A E j) =
      (qpoly hd E j.val).eval (thetaDual hd A E i) := by
  have hp := hP.firstEigenmatrix_eq_valency_mul_ppoly hd hE j i
  have hq := AssociationScheme.secondEigenmatrix_eq_multiplicity_mul_qpoly hsym hQ hd i j
  have hrec := congr_arg Complex.re (hE.reciprocity i j)
  have hconj : star (firstEigenmatrix A E j i) = firstEigenmatrix A E j i :=
    Complex.conj_eq_iff_im.mpr (hE.im_firstEigenmatrix_eq_zero_of_isSymm hsym j i)
  rw [hconj] at hrec
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    hE.im_firstEigenmatrix_eq_zero_of_isSymm hsym j i, mul_zero, zero_mul, sub_zero] at hrec
  rw [hp, hq] at hrec
  have hk_ne : (valency A i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hsym.1.valency_pos i).ne'
  have hm_ne : (AssociationScheme.multiplicity (E j) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (hE.multiplicity_pos j).ne'
  refine mul_left_cancel₀ (mul_ne_zero hk_ne hm_ne) ?_
  calc ((valency A i : ℝ) * (AssociationScheme.multiplicity (E j) : ℝ)) *
          (ppoly hd A i.val).eval (theta hd A E j)
      = (valency A i : ℝ) * (ppoly hd A i.val).eval (theta hd A E j) *
          (AssociationScheme.multiplicity (E j) : ℝ) := by ring
    _ = (valency A i : ℝ) * ((AssociationScheme.multiplicity (E j) : ℝ) *
          (qpoly hd E j.val).eval (thetaDual hd A E i)) := hrec
    _ = ((valency A i : ℝ) * (AssociationScheme.multiplicity (E j) : ℝ)) *
          (qpoly hd E j.val).eval (thetaDual hd A E i) := by ring

end PAndQPolynomialEigenvalueLemmas

section SelfDualityEquivalence

variable {X : Type*} {d : ℕ} [Fintype X] [DecidableEq X]

private lemma isFormallySelfDual_of_fin_zero {A E : Fin 1 → Matrix X X ℂ}
    {hA : IsAssociationScheme (0 : Fin 1) A}
    (hE : hA.IsPrimitiveIdempotentBasis (0 : Fin 1) E) :
    hE.IsFormallySelfDual := by
  ext i j
  rcases Fin.eq_zero i with rfl
  rcases Fin.eq_zero j with rfl
  rw [hE.firstEigenmatrix_i₀ 0, hE.secondEigenmatrix_j₀ 0]

private lemma ppoly_eq_qpoly_of_isNumericallySelfDual
    {A E : Fin (d + 1) → Matrix X X ℂ} (hsym : IsSymmAssociationScheme (0 : Fin (d + 1)) A)
    {hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E}
    (hnsd : hE.IsNumericallySelfDual) (hd : 1 ≤ d) :
    ∀ n : ℕ, ppoly hd A n = qpoly hd E n := by
  have hm : ∀ r : Fin (d + 1), AssociationScheme.multiplicity (E r) = valency A r :=
    hnsd.multiplicity_eq_valency hsym
  have hC : ∀ n : ℕ, pPolyC hd A n = qPolyC hd E n := fun n ↦ by
    by_cases h : 1 ≤ n ∧ n ≤ d
    · rw [pPolyC_apply hd A h.1 h.2, qPolyC_apply hd E h.1 h.2,
        ← hnsd ⟨n, Nat.lt_succ_of_le h.2⟩ ⟨1, Nat.succ_lt_succ hd⟩ ⟨n - 1, by omega⟩]
      simp
    · simp [pPolyC_def, qPolyC_def, h]
  have hA_eq : ∀ n : ℕ, pPolyA hd A n = qPolyA hd E n := fun n ↦ by
    by_cases h : n ≤ d
    · rw [pPolyA_apply hd A h, qPolyA_apply hd E h,
        ← hnsd ⟨n, Nat.lt_succ_of_le h⟩ ⟨1, Nat.succ_lt_succ hd⟩ ⟨n, Nat.lt_succ_of_le h⟩]
      simp
    · simp [pPolyA_def, qPolyA_def, h]
  have hB : ∀ n : ℕ, pPolyB hd A n = qPolyB hd E n := fun n ↦ by
    by_cases h : n + 1 ≤ d
    · rw [pPolyB_apply hd A h, qPolyB_apply hd E h,
        ← hnsd ⟨n, Nat.lt_succ_of_le (by omega)⟩ ⟨1, Nat.succ_lt_succ hd⟩
          ⟨n + 1, Nat.succ_lt_succ (by omega)⟩]
      simp
    · simp [pPolyB_def, qPolyB_def, h]
  intro n
  exact Nat.strong_induction_on n fun n ih ↦ by
    rcases n with _ | _ | k
    · rfl
    · rw [ppoly_one, qpoly_one, hm]
    · by_cases hk : k + 2 ≤ d
      · rw [ppoly_add_two hd A hk, qpoly_add_two hd E hk, hB (k + 1), hA_eq (k + 1), hC (k + 1),
          ih (k + 1) (by omega), ih k (by omega)]
      · simp [ppoly, qpoly, hk]

/-- Theorem `\label{thm:main2}`: in a $P$-polynomial symmetric association scheme, formal
self-duality and numerical self-duality with respect to any ordering $(E_i)_{i=0}^d$ of the
primitive idempotents are equivalent. -/
theorem AssociationScheme.isFormallySelfDual_iff_isNumericallySelfDual_of_isPPolynomial
    {A E : Fin (d + 1) → Matrix X X ℂ} {hsym : IsSymmAssociationScheme (0 : Fin (d + 1)) A}
    (hP : IsSymmAssociationScheme.IsPPolynomial hsym)
    (hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E) :
    hE.IsFormallySelfDual ↔ hE.IsNumericallySelfDual := by
  refine ⟨fun hfsd ↦ hfsd.isNumericallySelfDual, fun hnsd ↦ ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact isFormallySelfDual_of_fin_zero hE
  · have hQ : IsAssociationScheme.IsPrimitiveIdempotentBasis.IsQPolynomial hE :=
      AssociationScheme.isQPolynomial_of_isPPolynomial hP hnsd
    have hu : ∀ n : ℕ, ppoly hd A n = qpoly hd E n :=
      ppoly_eq_qpoly_of_isNumericallySelfDual hsym hnsd hd
    have hm : ∀ r : Fin (d + 1), AssociationScheme.multiplicity (E r) = valency A r :=
      hnsd.multiplicity_eq_valency hsym
    let e₁ : Fin (d + 1) := ⟨1, Nat.succ_lt_succ hd⟩
    have hk₁ : (valency A e₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hsym.1.valency_pos e₁).ne'
    have hθ1 : theta hd A E e₁ = thetaDual hd A E e₁ := by
      have haw1 := ppoly_eval_theta_eq_qpoly_eval_thetaDual hP hd hQ e₁ e₁
      rw [ppoly_one, qpoly_one, hm e₁] at haw1
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at haw1
      exact mul_left_cancel₀ (inv_ne_zero hk₁) haw1
    have hθ : ∀ i : Fin (d + 1), theta hd A E i = thetaDual hd A E i := fun i ↦ by
      have h2 := ppoly_eval_theta_eq_qpoly_eval_thetaDual hP hd hQ e₁ i
      have h3 := ppoly_eval_theta_eq_qpoly_eval_thetaDual hP hd hQ i e₁
      rw [ppoly_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at h2
      rw [qpoly_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hm e₁] at h3
      rw [← hu i.val, ← hθ1] at h2
      exact mul_left_cancel₀ (inv_ne_zero hk₁) (h2.trans h3)
    ext i j
    have hre : (firstEigenmatrix A E i j).re = (secondEigenmatrix A E i j).re := by
      rw [hP.firstEigenmatrix_eq_valency_mul_ppoly hd hE i j,
        AssociationScheme.secondEigenmatrix_eq_multiplicity_mul_qpoly hsym hQ hd i j,
        hm j, hu j.val, hθ i]
    exact Complex.ext hre
      ((hE.im_firstEigenmatrix_eq_zero_of_isSymm hsym i j).trans
        (hE.im_secondEigenmatrix_eq_zero_of_isSymm hsym i j).symm)

/-- Theorem `\label{thm:main4}`: for a $Q$-polynomial ordering $(E_i)_{i=0}^d$ of the primitive
idempotents of a symmetric association scheme, formal self-duality and numerical self-duality are
equivalent. -/
theorem AssociationScheme.isFormallySelfDual_iff_isNumericallySelfDual_of_isQPolynomial
    {A E : Fin (d + 1) → Matrix X X ℂ} (hsym : IsSymmAssociationScheme (0 : Fin (d + 1)) A)
    {hE : hsym.1.IsPrimitiveIdempotentBasis (0 : Fin (d + 1)) E}
    (hQ : IsAssociationScheme.IsPrimitiveIdempotentBasis.IsQPolynomial hE) :
    hE.IsFormallySelfDual ↔ hE.IsNumericallySelfDual := by
  refine ⟨fun hfsd ↦ hfsd.isNumericallySelfDual, fun hnsd ↦ ?_⟩
  have hP : IsSymmAssociationScheme.IsPPolynomial hsym :=
    AssociationScheme.isPPolynomial_of_isQPolynomial hsym hQ hnsd
  exact (AssociationScheme.isFormallySelfDual_iff_isNumericallySelfDual_of_isPPolynomial
    hP hE).mpr hnsd

end SelfDualityEquivalence

section ConcreteWitnesses

namespace AssociationScheme

/-- Concrete $d = 2$ intended-domain witness: `cycleFourSchemeAdj` (the $4$-cycle / Hamming scheme
$H(2, 2)$ on `Bool × Bool`) is $P$-polynomial. -/
theorem isPPolynomial_cycleFourSchemeAdj :
    IsSymmAssociationScheme.IsPPolynomial isSymmAssociationScheme_cycleFourSchemeAdj := by
  have hcls : ∀ a b : Bool × Bool, ∀ r : Fin 3,
      cycleFourSchemeAdj r a b = 1 ↔ cycleFourClass a b = r := fun a b r ↦ by
    rw [cycleFourSchemeAdj_def, ← mem_matrixRel_iff, matrixRel_relAdjMatrix]; rfl
  have h012 : ∀ i j k : Fin 3,
      intersectionNumber cycleFourSchemeAdj i j k =
        (Finset.univ.filter fun z : Bool × Bool ↦
          cycleFourClass (false, false) z = i ∧
            cycleFourClass z (if k = 0 then (false, false) else if k = 1 then (false, true) else
              (true, true)) = j).card := fun i j k ↦ by
    let p : Bool × Bool :=
      if k = 0 then (false, false) else if k = 1 then (false, true) else (true, true)
    have h1 : cycleFourSchemeAdj k (false, false) p = 1 := by
      rw [cycleFourSchemeAdj_def]
      apply relAdjMatrix_apply_of_mem
      fin_cases k <;> decide
    have hcard := (isSymmAssociationScheme_cycleFourSchemeAdj.1.card_filter_eq_intersectionNumber
      (i := i) (j := j) h1).symm
    have hfilt : (Finset.univ.filter fun z : Bool × Bool ↦
          cycleFourSchemeAdj i (false, false) z = 1 ∧ cycleFourSchemeAdj j z p = 1) =
        Finset.univ.filter fun z : Bool × Bool ↦
          cycleFourClass (false, false) z = i ∧ cycleFourClass z p = j := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcls]
    exact hcard.trans (congr_arg Finset.card hfilt)
  refine ⟨fun h i j htri ↦ ?_, fun h i j htri ↦ ?_⟩
  · rw [h012]
    exact (by decide : ∀ h i j : Fin 3,
      (i.val + j.val < h.val ∨ h.val + j.val < i.val ∨ h.val + i.val < j.val) →
        (Finset.univ.filter fun z : Bool × Bool ↦
          cycleFourClass (false, false) z = i ∧
            cycleFourClass z (if h = 0 then (false, false) else if h = 1 then (false, true) else
              (true, true)) = j).card = 0) h i j htri
  · rw [h012]
    exact (by decide : ∀ h i j : Fin 3,
      (h.val = i.val + j.val ∨ i.val = h.val + j.val ∨ j.val = h.val + i.val) →
        (Finset.univ.filter fun z : Bool × Bool ↦
          cycleFourClass (false, false) z = i ∧
            cycleFourClass z (if h = 0 then (false, false) else if h = 1 then (false, true) else
              (true, true)) = j).card ≠ 0) h i j htri

/-- Concrete $d = 2$ intended-domain witness: `cycleFourSchemeIdempotent` is a $Q$-polynomial
ordering of the primitive idempotents of $H(2, 2)$, jointly witnessing all hypotheses of the
$P$- and $Q$-polynomial self-duality equivalences, eigenvalue polynomial evaluations, and
Askey--Wilson duality. -/
theorem isQPolynomial_cycleFourSchemeIdempotent :
    IsAssociationScheme.IsPrimitiveIdempotentBasis.IsQPolynomial
      isPrimitiveIdempotentBasis_cycleFourSchemeIdempotent :=
  AssociationScheme.isQPolynomial_of_isPPolynomial
    isPPolynomial_cycleFourSchemeAdj isNumericallySelfDual_cycleFourScheme

/-- Concrete $d = 1$ positive witness: the complete graph $K_3$ (`completeSchemeAdj (Fin 3)`) is
$P$-polynomial. -/
theorem isPPolynomial_completeScheme_fin_three :
    IsSymmAssociationScheme.IsPPolynomial (isSymmAssociationScheme_completeSchemeAdj (Fin 3)) := by
  have hS := isSymmAssociationScheme_completeSchemeAdj (Fin 3)
  have hfin : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  refine ⟨fun h i j htri ↦ ?_, fun h i j htri ↦ ?_⟩
  · rcases hfin h with rfl | rfl <;> rcases hfin i with rfl | rfl <;>
      rcases hfin j with rfl | rfl
    all_goals try exact absurd htri (by decide)
    · rw [hS.1.intersectionNumber_i₀_left, ite_eq_right (by decide)]
    · rw [hS.1.intersectionNumber_i₀_right, ite_eq_right (by decide)]
    · rw [hS.1.intersectionNumber_i₀_left, ite_eq_right (by decide)]
  · rcases hfin h with rfl | rfl <;> rcases hfin i with rfl | rfl <;>
      rcases hfin j with rfl | rfl
    all_goals try exact absurd htri (by decide)
    · rw [hS.1.intersectionNumber_i₀_left, ite_eq_left rfl]; exact one_ne_zero
    · rw [← IsSymmAssociationScheme.valency_eq_intersectionNumber_zero hS 1]
      exact (hS.1.valency_pos 1).ne'
    · rw [hS.1.intersectionNumber_i₀_left, ite_eq_left rfl]; exact one_ne_zero
    · rw [hS.1.intersectionNumber_i₀_right, ite_eq_left rfl]; exact one_ne_zero

/-- Sharpness witness: swapping the two non-trivial idempotents $E_1, E_2$ of $H(2, 2)$ destroys the
$Q$-polynomial property because $q'^2_{1, 1} = q^1_{2, 2} = 0$. -/
theorem not_isQPolynomial_cycleFourScheme_swap :
    ¬ IsAssociationScheme.IsPrimitiveIdempotentBasis.IsQPolynomial
      (isPrimitiveIdempotentBasis_cycleFourSchemeIdempotent.reindex (k₀ := 0)
        (Equiv.swap (1 : Fin 3) 2) (by decide)) := by
  intro hQ
  have hne := hQ.2 2 1 1 (Or.inl rfl)
  rw [kreinParam_reindex] at hne
  have h12 : Equiv.swap (1 : Fin 3) 2 1 = 2 ∧ Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
  rw [h12.1, h12.2] at hne
  have hnsd := isNumericallySelfDual_cycleFourScheme 1 2 2
  rw [← hnsd] at hne
  have hcls : ∀ a b : Bool × Bool, ∀ r : Fin 3,
      cycleFourSchemeAdj r a b = 1 ↔ cycleFourClass a b = r := fun a b r ↦ by
    rw [cycleFourSchemeAdj_def, ← mem_matrixRel_iff, matrixRel_relAdjMatrix]; rfl
  have h1 : cycleFourSchemeAdj 1 (false, false) (false, true) = 1 := by
    rw [cycleFourSchemeAdj_def]
    exact relAdjMatrix_apply_of_mem (by decide)
  have hcard := (isSymmAssociationScheme_cycleFourSchemeAdj.1.card_filter_eq_intersectionNumber
    (i := 2) (j := 2) h1).symm
  have hfilt : (Finset.univ.filter fun z : Bool × Bool ↦
        cycleFourSchemeAdj 2 (false, false) z = 1 ∧
          cycleFourSchemeAdj 2 z (false, true) = 1) =
      Finset.univ.filter fun z : Bool × Bool ↦
        cycleFourClass (false, false) z = 2 ∧ cycleFourClass z (false, true) = 2 := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcls]
  have hp0 : intersectionNumber cycleFourSchemeAdj 2 2 1 = 0 := by
    rw [hcard.trans (congr_arg Finset.card hfilt)]
    decide
  exact hne (by simp [hp0])

end AssociationScheme

end ConcreteWitnesses

end Papers.arxiv_2405_10491
