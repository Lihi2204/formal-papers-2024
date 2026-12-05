module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tea Martinić Bilać, Stjepan Meljanac,
   Salvatore Mignemi, "Generalized Triply Special Relativity models and their classical limit",
   arXiv:2407.10616 (v1), https://arxiv.org/abs/2407.10616v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10616.Minkowski
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Quantum Heisenberg, Lorentz, and Snyder Algebras

This module formalizes the quantum operator algebra of the 4-dimensional Minkowski Heisenberg
algebra, orbital Lorentz generators, polynomial functional calculus commutators, and general
polynomial Snyder realizations over an arbitrary associative unital `ℂ`-algebra `A` (without
commutativity assumptions), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2407_10616.minkowskiAlgDot`, `Papers.arxiv_2407_10616.minkowskiAlgSq`,
  `Papers.arxiv_2407_10616.lorentzAlgGen`: Minkowski contractions and Lorentz generators
  `M_{μν} = x_μ p_ν - x_ν p_μ` in an associative `ℂ`-algebra.
- `Papers.arxiv_2407_10616.IsMinkowskiHeisenberg`,
  `Papers.arxiv_2407_10616.IsLorentzAlgebra`,
  `Papers.arxiv_2407_10616.IsLorentzVector`,
  `Papers.arxiv_2407_10616.IsSnyderAlgebra`: quantum Heisenberg, Lorentz, and Snyder algebra
  predicates.
- `Papers.arxiv_2407_10616.comm_x_aeval_pSq`,
  `Papers.arxiv_2407_10616.comm_xDotP_aeval_pSq`,
  `Papers.arxiv_2407_10616.comm_p_aeval_xSq`,
  `Papers.arxiv_2407_10616.comm_pDotX_aeval_xSq`: polynomial functional calculus commutator
  identities.
- `Papers.arxiv_2407_10616.snyderX`, `Papers.arxiv_2407_10616.snyderXShift`,
  `Papers.arxiv_2407_10616.snyderX_isSnyderAlgebra`,
  `Papers.arxiv_2407_10616.snyderX_original_isSnyderAlgebra`,
  `Papers.arxiv_2407_10616.snyder_poly_nontrivial_solution`: general and shifted polynomial
  Snyder realizations, Jacobi compatibility condition, original Snyder specialization, and a
  non-constant polynomial solution.
- `Papers.arxiv_2407_10616.tsrMomentum`, `Papers.arxiv_2407_10616.tsrQuadTerm`,
  `Papers.arxiv_2407_10616.tsrInvOp`,
  `Papers.arxiv_2407_10616.IsGeneralizedTSRRelations`,
  `Papers.arxiv_2407_10616.IsPolyTSRAlgebra`: deformed TSR momentum, quadratic tensor,
  invariant operator, and 14-generator generalized TSR algebra predicates.

## Source correspondence

From `main.tex` (`arXiv:2407.10616v1`):
- Section 2 (`\label{cor}`--`\label{s-j}`): Snyder algebra, Heisenberg algebra, Lorentz action,
  commutator `[x̂_μ, p_ν]`, and polynomial Snyder realizations.
- Section 3: generalized TSR algebra definitions.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2407_10616

section AssociativeCommutators

section RingOnly

variable {A : Type*} [Ring A]

private lemma lie_eq_sub (a b : A) : ⁅a, b⁆ = a * b - b * a := Ring.lie_def a b
private lemma lie_self' (a : A) : ⁅a, a⁆ = 0 := by simp [Ring.lie_def]
private lemma lie_skew' (a b : A) : ⁅a, b⁆ = -⁅b, a⁆ := by simp [Ring.lie_def]
private lemma add_lie' (a b c : A) : ⁅a + b, c⁆ = ⁅a, c⁆ + ⁅b, c⁆ := by
  simp only [Ring.lie_def]; noncomm_ring
private lemma lie_add' (a b c : A) : ⁅a, b + c⁆ = ⁅a, b⁆ + ⁅a, c⁆ := by
  simp only [Ring.lie_def]; noncomm_ring
private lemma sub_lie' (a b c : A) : ⁅a - b, c⁆ = ⁅a, c⁆ - ⁅b, c⁆ := by
  simp only [Ring.lie_def]; noncomm_ring
private lemma lie_sub' (a b c : A) : ⁅a, b - c⁆ = ⁅a, b⁆ - ⁅a, c⁆ := by
  simp only [Ring.lie_def]; noncomm_ring
private lemma neg_lie' (a b : A) : ⁅-a, b⁆ = -⁅a, b⁆ := by simp only [Ring.lie_def]; noncomm_ring
private lemma lie_neg' (a b : A) : ⁅a, -b⁆ = -⁅a, b⁆ := by simp only [Ring.lie_def]; noncomm_ring
private lemma lie_zero' (a : A) : ⁅a, (0 : A)⁆ = 0 := by simp [Ring.lie_def]
private lemma zero_lie' (a : A) : ⁅(0 : A), a⁆ = 0 := by simp [Ring.lie_def]
private lemma lie_one' (a : A) : ⁅a, (1 : A)⁆ = 0 := by simp [Ring.lie_def]
private lemma one_lie' (a : A) : ⁅(1 : A), a⁆ = 0 := by simp [Ring.lie_def]
private lemma lie_mul_left' (a b c : A) : ⁅a, b * c⁆ = ⁅a, b⁆ * c + b * ⁅a, c⁆ := by
  simp only [Ring.lie_def]; noncomm_ring
private lemma lie_mul_right' (a b c : A) : ⁅a * b, c⁆ = a * ⁅b, c⁆ + ⁅a, c⁆ * b := by
  simp only [Ring.lie_def]; noncomm_ring
private lemma lie_sum_left' {ι : Type*} (s : Finset ι) (f : ι → A) (b : A) :
    ⁅∑ i ∈ s, f i, b⁆ = ∑ i ∈ s, ⁅f i, b⁆ := by
  induction s using Finset.cons_induction with
  | empty => simp [zero_lie']
  | cons a s ha ih => simp [Finset.sum_cons, add_lie', ih]
private lemma lie_sum_right' {ι : Type*} (a : A) (s : Finset ι) (f : ι → A) :
    ⁅a, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅a, f i⁆ := by
  induction s using Finset.cons_induction with
  | empty => simp [lie_zero']
  | cons i s hi ih => simp [Finset.sum_cons, lie_add', ih]
private lemma mul_eq_of_lie {a b c : A} (h : ⁅a, b⁆ = c) : a * b = b * a + c := by
  rw [Ring.lie_def] at h; rw [← h]; abel
private lemma mul_eq_sub_lie {a b c : A} (h : ⁅a, b⁆ = c) : b * a = a * b - c := by
  rw [Ring.lie_def] at h; rw [← h]; abel

end RingOnly

section AlgebraOnly

variable {A : Type*} [Ring A] [Algebra ℂ A]

private lemma smul_lie' (z : ℂ) (a b : A) : ⁅z • a, b⁆ = z • ⁅a, b⁆ := by
  simp only [Ring.lie_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]

private lemma lie_smul' (z : ℂ) (a b : A) : ⁅a, z • b⁆ = z • ⁅a, b⁆ := by
  simp only [Ring.lie_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]

private lemma lie_aeval_eq_zero_of_lie_eq_zero {a u : A} (h : ⁅a, u⁆ = 0) (P : Polynomial ℂ) :
    ⁅a, Polynomial.aeval u P⁆ = 0 := by
  induction P using Polynomial.induction_on with
  | C c =>
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, lie_smul', lie_one', smul_zero]
  | add P Q hp hq =>
    rw [map_add, lie_add', hp, hq, add_zero]
  | monomial n c ih =>
    rw [pow_succ', mul_left_comm, map_mul, Polynomial.aeval_X, lie_mul_left', h, zero_mul,
      zero_add, ih, mul_zero]

private lemma mul_aeval_comm_of_lie_eq_zero {a u : A} (h : ⁅a, u⁆ = 0) (P : Polynomial ℂ) :
    a * Polynomial.aeval u P = Polynomial.aeval u P * a :=
  mul_eq_of_lie (lie_aeval_eq_zero_of_lie_eq_zero h P) |>.trans (add_zero _)

end AlgebraOnly

end AssociativeCommutators

section MinkowskiAlgebra

/-- Orbital Lorentz generator `M_{μν} = x_μ p_ν - x_ν p_μ` in an associative ring. -/
def lorentzAlgGen {A : Type*} [Ring A] (x p : Fin 4 → A) (μ ν : Fin 4) : A :=
  x μ * p ν - x ν * p μ

/-- Definitional unfolding of `lorentzAlgGen`. -/
theorem lorentzAlgGen_def {A : Type*} [Ring A] (x p : Fin 4 → A) (μ ν : Fin 4) :
    lorentzAlgGen x p μ ν = x μ * p ν - x ν * p μ :=
  rfl

/-- Antisymmetry `M_{νμ} = -M_{μν}` of `lorentzAlgGen`. -/
theorem lorentzAlgGen_antisymm {A : Type*} [Ring A] (x p : Fin 4 → A) (μ ν : Fin 4) :
    lorentzAlgGen x p ν μ = -lorentzAlgGen x p μ ν := by
  simp [lorentzAlgGen]

@[simp]
theorem lorentzAlgGen_self {A : Type*} [Ring A] (x p : Fin 4 → A) (μ : Fin 4) :
    lorentzAlgGen x p μ μ = 0 := by
  simp [lorentzAlgGen]

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- Minkowski contraction `x · y = ∑ μ, η_{μμ} x_μ y_μ` in an associative `ℂ`-algebra. -/
def minkowskiAlgDot (x y : Fin 4 → A) : A :=
  ∑ μ : Fin 4, (minkowskiSign μ : ℂ) • (x μ * y μ)

/-- Definitional unfolding of `minkowskiAlgDot`. -/
theorem minkowskiAlgDot_def (x y : Fin 4 → A) :
    minkowskiAlgDot x y = ∑ μ : Fin 4, (minkowskiSign μ : ℂ) • (x μ * y μ) :=
  rfl

@[simp]
theorem minkowskiAlgDot_zero_left (y : Fin 4 → A) : minkowskiAlgDot 0 y = 0 := by
  simp [minkowskiAlgDot]

@[simp]
theorem minkowskiAlgDot_zero_right (x : Fin 4 → A) : minkowskiAlgDot x 0 = 0 := by
  simp [minkowskiAlgDot]

@[simp]
theorem minkowskiAlgDot_neg_left (x y : Fin 4 → A) :
    minkowskiAlgDot (-x) y = -minkowskiAlgDot x y := by
  simp [minkowskiAlgDot, Finset.sum_neg_distrib]

@[simp]
theorem minkowskiAlgDot_neg_right (x y : Fin 4 → A) :
    minkowskiAlgDot x (-y) = -minkowskiAlgDot x y := by
  simp [minkowskiAlgDot, Finset.sum_neg_distrib]

/-- Left additivity of `minkowskiAlgDot`. -/
theorem minkowskiAlgDot_add_left (x₁ x₂ y : Fin 4 → A) :
    minkowskiAlgDot (x₁ + x₂) y = minkowskiAlgDot x₁ y + minkowskiAlgDot x₂ y := by
  simp only [minkowskiAlgDot, Pi.add_apply, add_mul, smul_add, Finset.sum_add_distrib]

/-- Right additivity of `minkowskiAlgDot`. -/
theorem minkowskiAlgDot_add_right (x y₁ y₂ : Fin 4 → A) :
    minkowskiAlgDot x (y₁ + y₂) = minkowskiAlgDot x y₁ + minkowskiAlgDot x y₂ := by
  simp only [minkowskiAlgDot, Pi.add_apply, mul_add, smul_add, Finset.sum_add_distrib]

/-- Left subtraction law for `minkowskiAlgDot`. -/
theorem minkowskiAlgDot_sub_left (x₁ x₂ y : Fin 4 → A) :
    minkowskiAlgDot (x₁ - x₂) y = minkowskiAlgDot x₁ y - minkowskiAlgDot x₂ y := by
  simp only [minkowskiAlgDot, Pi.sub_apply, sub_mul, smul_sub, Finset.sum_sub_distrib]

/-- Right subtraction law for `minkowskiAlgDot`. -/
theorem minkowskiAlgDot_sub_right (x y₁ y₂ : Fin 4 → A) :
    minkowskiAlgDot x (y₁ - y₂) = minkowskiAlgDot x y₁ - minkowskiAlgDot x y₂ := by
  simp only [minkowskiAlgDot, Pi.sub_apply, mul_sub, smul_sub, Finset.sum_sub_distrib]

/-- Left `ℂ`-homogeneity of `minkowskiAlgDot`. -/
theorem minkowskiAlgDot_smul_left (z : ℂ) (x y : Fin 4 → A) :
    minkowskiAlgDot (fun μ ↦ z • x μ) y = z • minkowskiAlgDot x y := by
  simp only [minkowskiAlgDot, Algebra.smul_mul_assoc, smul_comm z, Finset.smul_sum]

/-- Right `ℂ`-homogeneity of `minkowskiAlgDot`. -/
theorem minkowskiAlgDot_smul_right (z : ℂ) (x y : Fin 4 → A) :
    minkowskiAlgDot x (fun μ ↦ z • y μ) = z • minkowskiAlgDot x y := by
  simp only [minkowskiAlgDot, Algebra.mul_smul_comm, smul_comm z, Finset.smul_sum]

/-- Minkowski Lorentzian square `x² = x · x` in an associative `ℂ`-algebra. -/
def minkowskiAlgSq (x : Fin 4 → A) : A :=
  minkowskiAlgDot x x

/-- Definitional unfolding of `minkowskiAlgSq`. -/
theorem minkowskiAlgSq_def (x : Fin 4 → A) : minkowskiAlgSq x = minkowskiAlgDot x x :=
  rfl

@[simp]
theorem minkowskiAlgSq_zero : minkowskiAlgSq (0 : Fin 4 → A) = 0 := by
  simp [minkowskiAlgSq]

@[simp]
theorem minkowskiAlgSq_neg (x : Fin 4 → A) : minkowskiAlgSq (-x) = minkowskiAlgSq x := by
  simp [minkowskiAlgSq]

@[simp]
theorem minkowskiAlgSq_smul (z : ℂ) (x : Fin 4 → A) :
    minkowskiAlgSq (fun μ ↦ z • x μ) = (z ^ 2) • minkowskiAlgSq x := by
  simp only [minkowskiAlgSq, minkowskiAlgDot_smul_left, minkowskiAlgDot_smul_right, smul_smul, sq]

/-- Expansion of `minkowskiAlgSq (x + y)` in an associative `ℂ`-algebra. -/
theorem minkowskiAlgSq_add (x y : Fin 4 → A) :
    minkowskiAlgSq (x + y) =
      minkowskiAlgSq x + minkowskiAlgDot x y + minkowskiAlgDot y x + minkowskiAlgSq y := by
  simp only [minkowskiAlgSq, minkowskiAlgDot_add_left, minkowskiAlgDot_add_right]
  abel

private lemma sum_minkowskiMetric_smul (μ : Fin 4) (v : Fin 4 → A) :
    (∑ ρ : Fin 4, (minkowskiSign ρ : ℂ) • ((minkowskiMetric μ ρ : ℂ) • v ρ)) = v μ := by
  have hterm : ∀ ρ : Fin 4,
      (minkowskiSign ρ : ℂ) • ((minkowskiMetric μ ρ : ℂ) • v ρ) =
        if ρ = μ then v μ else 0 := by
    intro ρ
    rcases eq_or_ne ρ μ with rfl | hne
    · simp only [minkowskiMetric_self, ↓reduceIte, smul_smul]
      have hsq : (minkowskiSign ρ : ℂ) * (minkowskiSign ρ : ℂ) = 1 := by
        exact_mod_cast minkowskiSign_mul_self ρ
      rw [hsq, one_smul]
    · simp [minkowskiMetric_of_ne hne.symm, hne]
  rw [Finset.sum_congr rfl fun ρ _ ↦ hterm ρ]
  simp

/-- Canonical Minkowski Heisenberg commutation relations in an associative `ℂ`-algebra. -/
def IsMinkowskiHeisenberg (x p : Fin 4 → A) : Prop :=
  (∀ μ ν, ⁅x μ, x ν⁆ = 0) ∧
  (∀ μ ν, ⁅p μ, p ν⁆ = 0) ∧
  (∀ μ ν, ⁅x μ, p ν⁆ = (Complex.I * (minkowskiMetric μ ν : ℂ)) • (1 : A))

/-- Definitional unfolding of `IsMinkowskiHeisenberg`. -/
theorem isMinkowskiHeisenberg_def (x p : Fin 4 → A) :
    IsMinkowskiHeisenberg x p ↔
      (∀ μ ν, ⁅x μ, x ν⁆ = 0) ∧
      (∀ μ ν, ⁅p μ, p ν⁆ = 0) ∧
      (∀ μ ν, ⁅x μ, p ν⁆ = (Complex.I * (minkowskiMetric μ ν : ℂ)) • (1 : A)) :=
  Iff.rfl

/-- Lorentz algebra commutation relations `so(1, 3)` in an associative `ℂ`-algebra. -/
def IsLorentzAlgebra (M : Fin 4 → Fin 4 → A) : Prop :=
  ∀ μ ν ρ σ, ⁅M μ ν, M ρ σ⁆ =
    Complex.I • ((minkowskiMetric μ ρ : ℂ) • M ν σ - (minkowskiMetric μ σ : ℂ) • M ν ρ -
      (minkowskiMetric ν ρ : ℂ) • M μ σ + (minkowskiMetric ν σ : ℂ) • M μ ρ)

/-- Definitional unfolding of `IsLorentzAlgebra`. -/
theorem isLorentzAlgebra_def (M : Fin 4 → Fin 4 → A) :
    IsLorentzAlgebra M ↔
      ∀ μ ν ρ σ, ⁅M μ ν, M ρ σ⁆ =
        Complex.I • ((minkowskiMetric μ ρ : ℂ) • M ν σ - (minkowskiMetric μ σ : ℂ) • M ν ρ -
          (minkowskiMetric ν ρ : ℂ) • M μ σ + (minkowskiMetric ν σ : ℂ) • M μ ρ) :=
  Iff.rfl

/-- Lorentz 4-vector transformation law under `M_{μν}` in an associative `ℂ`-algebra. -/
def IsLorentzVector (M : Fin 4 → Fin 4 → A) (v : Fin 4 → A) : Prop :=
  ∀ μ ν ρ, ⁅M μ ν, v ρ⁆ =
    Complex.I • ((minkowskiMetric μ ρ : ℂ) • v ν - (minkowskiMetric ν ρ : ℂ) • v μ)

/-- Definitional unfolding of `IsLorentzVector`. -/
theorem isLorentzVector_def (M : Fin 4 → Fin 4 → A) (v : Fin 4 → A) :
    IsLorentzVector M v ↔
      ∀ μ ν ρ, ⁅M μ ν, v ρ⁆ =
        Complex.I • ((minkowskiMetric μ ρ : ℂ) • v ν - (minkowskiMetric ν ρ : ℂ) • v μ) :=
  Iff.rfl

namespace IsLorentzVector

/-- Sum of two Lorentz vectors is a Lorentz vector. -/
theorem add {M : Fin 4 → Fin 4 → A} {v w : Fin 4 → A}
    (hv : IsLorentzVector M v) (hw : IsLorentzVector M w) :
    IsLorentzVector M (v + w) := by
  intro μ ν ρ
  simp only [Pi.add_apply, lie_add', hv μ ν ρ, hw μ ν ρ, smul_add, smul_sub]
  abel

/-- Difference of two Lorentz vectors is a Lorentz vector. -/
theorem sub {M : Fin 4 → Fin 4 → A} {v w : Fin 4 → A}
    (hv : IsLorentzVector M v) (hw : IsLorentzVector M w) :
    IsLorentzVector M (v - w) := by
  intro μ ν ρ
  simp only [Pi.sub_apply, lie_sub', hv μ ν ρ, hw μ ν ρ, smul_sub]
  abel

/-- Negation of a Lorentz vector is a Lorentz vector. -/
theorem neg {M : Fin 4 → Fin 4 → A} {v : Fin 4 → A} (hv : IsLorentzVector M v) :
    IsLorentzVector M (-v) := by
  intro μ ν ρ
  simp only [Pi.neg_apply, lie_neg', hv μ ν ρ, smul_neg, smul_sub]
  abel

/-- Scalar multiple of a Lorentz vector is a Lorentz vector. -/
theorem smul {M : Fin 4 → Fin 4 → A} (z : ℂ) {v : Fin 4 → A} (hv : IsLorentzVector M v) :
    IsLorentzVector M (fun ρ ↦ z • v ρ) := by
  intro μ ν ρ
  rw [lie_smul', hv μ ν ρ, smul_comm z Complex.I, smul_sub, smul_comm z, smul_comm z]

/-- Right multiplication of a Lorentz vector by a Lorentz-invariant element preserves
`IsLorentzVector`. -/
theorem mul_right {M : Fin 4 → Fin 4 → A} {v : Fin 4 → A} {φ : A}
    (hv : IsLorentzVector M v) (hφ : ∀ μ ν, ⁅M μ ν, φ⁆ = 0) :
    IsLorentzVector M (fun ρ ↦ v ρ * φ) := by
  intro μ ν ρ
  dsimp only
  rw [lie_mul_left', hφ μ ν, mul_zero, add_zero, hv μ ν ρ]
  simp only [smul_mul_assoc, sub_mul]

/-- The Minkowski contraction `v · w` of two Lorentz vectors commutes with `M_{μν}`. -/
theorem comm_minkowskiAlgDot {M : Fin 4 → Fin 4 → A} {v w : Fin 4 → A}
    (hv : IsLorentzVector M v) (hw : IsLorentzVector M w) (μ ν : Fin 4) :
    ⁅M μ ν, minkowskiAlgDot v w⁆ = 0 := by
  rw [minkowskiAlgDot, lie_sum_right']
  have hterm : ∀ ρ : Fin 4,
      ⁅M μ ν, (minkowskiSign ρ : ℂ) • (v ρ * w ρ)⁆ =
        Complex.I • ((minkowskiSign ρ : ℂ) •
          ((minkowskiMetric μ ρ : ℂ) • (v ν * w ρ + v ρ * w ν) -
           (minkowskiMetric ν ρ : ℂ) • (v μ * w ρ + v ρ * w μ))) := by
    intro ρ
    rw [lie_smul', lie_mul_left', hv μ ν ρ, hw μ ν ρ]
    simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, ← smul_add]
    rw [smul_comm (minkowskiSign ρ : ℂ) Complex.I]
    congr 2
    simp only [smul_add]
    abel
  simp_rw [hterm, ← Finset.smul_sum, smul_sub, Finset.sum_sub_distrib,
    sum_minkowskiMetric_smul μ (fun ρ ↦ v ν * w ρ + v ρ * w ν),
    sum_minkowskiMetric_smul ν (fun ρ ↦ v μ * w ρ + v ρ * w μ)]
  have hsymm : v ν * w μ + v μ * w ν - (v μ * w ν + v ν * w μ) = 0 := by abel
  rw [hsymm, smul_zero]

/-- The Minkowski square `v²` of a Lorentz vector commutes with `M_{μν}`. -/
theorem comm_minkowskiAlgSq {M : Fin 4 → Fin 4 → A} {v : Fin 4 → A}
    (hv : IsLorentzVector M v) (μ ν : Fin 4) :
    ⁅M μ ν, minkowskiAlgSq v⁆ = 0 :=
  hv.comm_minkowskiAlgDot hv μ ν

end IsLorentzVector

namespace IsMinkowskiHeisenberg

variable {x p : Fin 4 → A}

/-- Coordinates commute in a Minkowski Heisenberg algebra. -/
theorem comm_x (h : IsMinkowskiHeisenberg x p) (μ ν : Fin 4) : ⁅x μ, x ν⁆ = 0 :=
  h.1 μ ν

/-- Momenta commute in a Minkowski Heisenberg algebra. -/
theorem comm_p (h : IsMinkowskiHeisenberg x p) (μ ν : Fin 4) : ⁅p μ, p ν⁆ = 0 :=
  h.2.1 μ ν

/-- Canonical coordinate-momentum commutator `[x_μ, p_ν] = i η_{μν} 1`. -/
theorem lie_x_p (h : IsMinkowskiHeisenberg x p) (μ ν : Fin 4) :
    ⁅x μ, p ν⁆ = (Complex.I * (minkowskiMetric μ ν : ℂ)) • (1 : A) :=
  h.2.2 μ ν

/-- Canonical momentum-coordinate commutator `[p_μ, x_ν] = -i η_{μν} 1`. -/
theorem lie_p_x (h : IsMinkowskiHeisenberg x p) (μ ν : Fin 4) :
    ⁅p μ, x ν⁆ = -(Complex.I * (minkowskiMetric μ ν : ℂ)) • (1 : A) := by
  rw [lie_skew', h.lie_x_p ν μ, minkowskiMetric_symm, neg_smul]

/-- Coordinates transform as a Lorentz 4-vector under `lorentzAlgGen x p`. -/
theorem isLorentzVector_x (h : IsMinkowskiHeisenberg x p) :
    IsLorentzVector (lorentzAlgGen x p) x := by
  intro μ ν ρ
  rw [lorentzAlgGen, sub_lie', lie_mul_right', lie_mul_right',
    h.comm_x μ ρ, h.comm_x ν ρ, zero_mul, zero_mul, add_zero, add_zero,
    h.lie_p_x ν ρ, h.lie_p_x μ ρ]
  simp only [neg_smul, mul_neg, Algebra.mul_smul_comm, mul_one, smul_sub, ← smul_assoc,
    smul_eq_mul]
  abel

/-- Momenta transform as a Lorentz 4-vector under `lorentzAlgGen x p`. -/
theorem isLorentzVector_p (h : IsMinkowskiHeisenberg x p) :
    IsLorentzVector (lorentzAlgGen x p) p := by
  intro μ ν ρ
  rw [lorentzAlgGen, sub_lie', lie_mul_right', lie_mul_right',
    h.comm_p ν ρ, h.comm_p μ ρ, mul_zero, mul_zero, zero_add, zero_add,
    h.lie_x_p μ ρ, h.lie_x_p ν ρ]
  simp only [Algebra.smul_mul_assoc, one_mul, smul_sub, ← smul_assoc, smul_eq_mul]

/-- `lorentzAlgGen x p` satisfies the `so(1, 3)` Lorentz algebra commutation relations. -/
theorem isLorentzAlgebra (h : IsMinkowskiHeisenberg x p) :
    IsLorentzAlgebra (lorentzAlgGen x p) := by
  intro μ ν ρ σ
  have hx := h.isLorentzVector_x
  have hp := h.isLorentzVector_p
  rw [lorentzAlgGen_def x p ρ σ, lie_sub', lie_mul_left', lie_mul_left',
    hx μ ν ρ, hp μ ν σ, hx μ ν σ, hp μ ν ρ]
  simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, ← smul_sub, ← smul_add, lorentzAlgGen]
  congr 1
  simp only [smul_sub]
  abel

/-- `[M_{μν}, p²] = 0` for the Heisenberg realization. -/
theorem lie_lorentzAlgGen_minkowskiAlgSq_p (h : IsMinkowskiHeisenberg x p) (μ ν : Fin 4) :
    ⁅lorentzAlgGen x p μ ν, minkowskiAlgSq p⁆ = 0 :=
  h.isLorentzVector_p.comm_minkowskiAlgSq μ ν

/-- `[M_{μν}, x²] = 0` for the Heisenberg realization. -/
theorem lie_lorentzAlgGen_minkowskiAlgSq_x (h : IsMinkowskiHeisenberg x p) (μ ν : Fin 4) :
    ⁅lorentzAlgGen x p μ ν, minkowskiAlgSq x⁆ = 0 :=
  h.isLorentzVector_x.comm_minkowskiAlgSq μ ν

/-- `[M_{μν}, x · p] = 0` for the Heisenberg realization. -/
theorem lie_lorentzAlgGen_minkowskiAlgDot (h : IsMinkowskiHeisenberg x p) (μ ν : Fin 4) :
    ⁅lorentzAlgGen x p μ ν, minkowskiAlgDot x p⁆ = 0 :=
  h.isLorentzVector_x.comm_minkowskiAlgDot h.isLorentzVector_p μ ν

/-- Operator ordering relation `p · x = x · p - 4 i 1` in 4D Minkowski Heisenberg space. -/
theorem minkowskiAlgDot_p_x (h : IsMinkowskiHeisenberg x p) :
    minkowskiAlgDot p x = minkowskiAlgDot x p - (4 * Complex.I) • (1 : A) := by
  have hterm : ∀ μ : Fin 4,
      (minkowskiSign μ : ℂ) • (p μ * x μ) =
        (minkowskiSign μ : ℂ) • (x μ * p μ) - Complex.I • (1 : A) := by
    intro μ
    have hpx : p μ * x μ = x μ * p μ - (Complex.I * (minkowskiSign μ : ℂ)) • (1 : A) := by
      have hcomm := mul_eq_sub_lie (h.lie_x_p μ μ)
      rwa [minkowskiMetric_self] at hcomm
    rw [hpx, smul_sub, smul_smul]
    have hsq : (minkowskiSign μ : ℂ) * (Complex.I * (minkowskiSign μ : ℂ)) = Complex.I := by
      have h1 : (minkowskiSign μ : ℂ) * (minkowskiSign μ : ℂ) = 1 := by
        exact_mod_cast minkowskiSign_mul_self μ
      linear_combination Complex.I * h1
    rw [hsq]
  simp only [minkowskiAlgDot, hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ 4 (Complex.I • (1 : A)), Nat.cast_ofNat, smul_smul]

/-- Born-dual canonical transformation `(x, p) ↦ (-p, x)` preserves `IsMinkowskiHeisenberg`. -/
theorem swap_neg_left (h : IsMinkowskiHeisenberg x p) :
    IsMinkowskiHeisenberg (fun μ ↦ -p μ) x := by
  refine ⟨fun μ ν ↦ ?_, h.comm_x, fun μ ν ↦ ?_⟩
  · rw [neg_lie', lie_neg', neg_neg, h.comm_p μ ν]
  · rw [neg_lie', ← lie_skew', h.lie_x_p ν μ, minkowskiMetric_symm]

/-- Dual canonical transformation `(x, p) ↦ (p, -x)` preserves `IsMinkowskiHeisenberg`. -/
theorem swap_neg_right (h : IsMinkowskiHeisenberg x p) :
    IsMinkowskiHeisenberg p (fun μ ↦ -x μ) := by
  refine ⟨h.comm_p, fun μ ν ↦ ?_, fun μ ν ↦ ?_⟩
  · rw [neg_lie', lie_neg', neg_neg, h.comm_x μ ν]
  · rw [lie_neg', ← lie_skew', h.lie_x_p ν μ, minkowskiMetric_symm]

/-- Orbital Lorentz generators are invariant under `(x, p) ↦ (-p, x)`. -/
theorem lorentzAlgGen_swap_neg_left (h : IsMinkowskiHeisenberg x p) :
    lorentzAlgGen (fun μ ↦ -p μ) x = lorentzAlgGen x p := by
  ext μ ν
  have h1 : p μ * x ν = x ν * p μ - (Complex.I * (minkowskiMetric ν μ : ℂ)) • (1 : A) :=
    mul_eq_sub_lie (h.lie_x_p ν μ)
  have h2 : p ν * x μ = x μ * p ν - (Complex.I * (minkowskiMetric μ ν : ℂ)) • (1 : A) :=
    mul_eq_sub_lie (h.lie_x_p μ ν)
  simp only [lorentzAlgGen, neg_mul, h1, h2, minkowskiMetric_symm ν μ]
  abel

/-- Orbital Lorentz generators are invariant under `(x, p) ↦ (p, -x)`. -/
theorem lorentzAlgGen_swap_neg_right (h : IsMinkowskiHeisenberg x p) :
    lorentzAlgGen p (fun μ ↦ -x μ) = lorentzAlgGen x p := by
  have h1 : lorentzAlgGen p (fun μ ↦ -x μ) = lorentzAlgGen (fun μ ↦ -p μ) x := by
    ext μ ν
    simp [lorentzAlgGen]
  rw [h1, h.lorentzAlgGen_swap_neg_left]

end IsMinkowskiHeisenberg

end MinkowskiAlgebra

section PolynomialFunctionalCalculus

variable {A : Type*} [Ring A] [Algebra ℂ A]

private lemma lie_aeval_of_commute (d u d_u : A) (hdu : ⁅d, u⁆ = d_u)
    (hcomm : d_u * u = u * d_u) (P : Polynomial ℂ) :
    ⁅d, Polynomial.aeval u P⁆ = d_u * Polynomial.aeval u (Polynomial.derivative P) := by
  induction P using Polynomial.induction_on with
  | C c =>
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, lie_smul', lie_one', smul_zero,
      Polynomial.derivative_C, map_zero, mul_zero]
  | add P Q hp hq =>
    rw [map_add, lie_add', hp, hq, Polynomial.derivative_add, map_add, mul_add]
  | monomial n c ih =>
    have hpow : Polynomial.C c * Polynomial.X ^ (n + 1) =
        (Polynomial.C c * Polynomial.X ^ n) * Polynomial.X := by
      rw [pow_succ, mul_assoc]
    rw [hpow, map_mul, Polynomial.aeval_X, lie_mul_left', ih, hdu]
    conv_rhs => rw [Polynomial.derivative_mul, Polynomial.derivative_X, mul_one]
    have hadd : ∀ p q : Polynomial ℂ,
        Polynomial.aeval u (p + q) = Polynomial.aeval u p + Polynomial.aeval u q := map_add _
    have hmul : ∀ p q : Polynomial ℂ,
        Polynomial.aeval u (p * q) = Polynomial.aeval u p * Polynomial.aeval u q := map_mul _
    have hcomm_pow : (Polynomial.aeval u) (Polynomial.C c * Polynomial.X ^ n) * d_u =
        d_u * (Polynomial.aeval u) (Polynomial.C c * Polynomial.X ^ n) :=
      (mul_aeval_comm_of_lie_eq_zero
        (Ring.lie_def d_u u ▸ sub_eq_zero.mpr hcomm) (Polynomial.C c * Polynomial.X ^ n)).symm
    rw [hadd, hmul _ Polynomial.X, Polynomial.aeval_X, mul_add, ← mul_assoc d_u, hcomm_pow]

private lemma lie_p_minkowskiAlgSq_p {x p : Fin 4 → A} (h : IsMinkowskiHeisenberg x p)
    (μ : Fin 4) : ⁅p μ, minkowskiAlgSq p⁆ = 0 := by
  rw [minkowskiAlgSq, minkowskiAlgDot, lie_sum_right']
  refine Finset.sum_eq_zero fun ν _ ↦ ?_
  rw [lie_smul', lie_mul_left', h.comm_p μ ν, zero_mul, mul_zero, add_zero, smul_zero]

private lemma lie_x_minkowskiAlgSq_x {x p : Fin 4 → A} (h : IsMinkowskiHeisenberg x p)
    (μ : Fin 4) : ⁅x μ, minkowskiAlgSq x⁆ = 0 := by
  rw [minkowskiAlgSq, minkowskiAlgDot, lie_sum_right']
  refine Finset.sum_eq_zero fun ν _ ↦ ?_
  rw [lie_smul', lie_mul_left', h.comm_x μ ν, zero_mul, mul_zero, add_zero, smul_zero]

/-- Commutator `[x_μ, p²] = 2 i p_μ` in a Minkowski Heisenberg algebra. -/
theorem IsMinkowskiHeisenberg.lie_x_minkowskiAlgSq_p {x p : Fin 4 → A}
    (h : IsMinkowskiHeisenberg x p) (μ : Fin 4) :
    ⁅x μ, minkowskiAlgSq p⁆ = (2 * Complex.I) • p μ := by
  rw [minkowskiAlgSq, minkowskiAlgDot, lie_sum_right']
  have hterm : ∀ ν : Fin 4,
      ⁅x μ, (minkowskiSign ν : ℂ) • (p ν * p ν)⁆ =
        (2 * Complex.I) • ((minkowskiSign ν : ℂ) • ((minkowskiMetric μ ν : ℂ) • p ν)) := by
    intro ν
    rw [lie_smul', lie_mul_left', h.lie_x_p μ ν]
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one, ← two_smul ℂ,
      smul_smul]
    congr 1
    ring
  simp_rw [hterm, ← Finset.smul_sum, sum_minkowskiMetric_smul]

/-- Commutator `[x · p, p_ν] = i p_ν` in a Minkowski Heisenberg algebra. -/
theorem IsMinkowskiHeisenberg.lie_minkowskiAlgDot_x_p_p {x p : Fin 4 → A}
    (h : IsMinkowskiHeisenberg x p) (ν : Fin 4) :
    ⁅minkowskiAlgDot x p, p ν⁆ = Complex.I • p ν := by
  rw [minkowskiAlgDot, lie_sum_left']
  have hterm : ∀ μ : Fin 4,
      ⁅(minkowskiSign μ : ℂ) • (x μ * p μ), p ν⁆ =
        Complex.I • ((minkowskiSign μ : ℂ) • ((minkowskiMetric ν μ : ℂ) • p μ)) := by
    intro μ
    rw [smul_lie', lie_mul_right', h.comm_p μ ν, mul_zero, zero_add, h.lie_x_p μ ν]
    simp only [Algebra.smul_mul_assoc, one_mul, smul_smul, minkowskiMetric_symm μ ν]
    congr 1
    ring
  simp_rw [hterm, ← Finset.smul_sum, sum_minkowskiMetric_smul]

/-- Commutator `[x · p, x_ν] = -i x_ν` in a Minkowski Heisenberg algebra. -/
theorem IsMinkowskiHeisenberg.lie_minkowskiAlgDot_x_p_x {x p : Fin 4 → A}
    (h : IsMinkowskiHeisenberg x p) (ν : Fin 4) :
    ⁅minkowskiAlgDot x p, x ν⁆ = -Complex.I • x ν := by
  rw [minkowskiAlgDot, lie_sum_left']
  have hterm : ∀ μ : Fin 4,
      ⁅(minkowskiSign μ : ℂ) • (x μ * p μ), x ν⁆ =
        -Complex.I • ((minkowskiSign μ : ℂ) • ((minkowskiMetric ν μ : ℂ) • x μ)) := by
    intro μ
    rw [smul_lie', lie_mul_right', h.lie_p_x μ ν, h.comm_x μ ν, zero_mul, add_zero]
    simp only [mul_neg, Algebra.mul_smul_comm, mul_one, smul_smul,
      minkowskiMetric_symm μ ν]
    congr 1
    ring
  simp_rw [hterm, ← Finset.smul_sum, sum_minkowskiMetric_smul]

/-- Commutator `[x · p, p²] = 2 i p²` in a Minkowski Heisenberg algebra. -/
theorem IsMinkowskiHeisenberg.lie_minkowskiAlgDot_x_p_sq_p {x p : Fin 4 → A}
    (h : IsMinkowskiHeisenberg x p) :
    ⁅minkowskiAlgDot x p, minkowskiAlgSq p⁆ = (2 * Complex.I) • minkowskiAlgSq p := by
  conv_lhs =>
    rhs
    rw [minkowskiAlgSq, minkowskiAlgDot]
  rw [lie_sum_right']
  have hterm : ∀ μ : Fin 4,
      ⁅minkowskiAlgDot x p, (minkowskiSign μ : ℂ) • (p μ * p μ)⁆ =
        (2 * Complex.I) • ((minkowskiSign μ : ℂ) • (p μ * p μ)) := by
    intro μ
    rw [lie_smul', lie_mul_left', h.lie_minkowskiAlgDot_x_p_p μ]
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← two_smul ℂ, smul_smul]
    congr 1
    ring
  simp_rw [hterm, ← Finset.smul_sum]
  rfl

/-- Polynomial functional calculus commutator `[x_μ, P(β² p²)] = 2 i β² p_μ P'(β² p²)`. -/
theorem comm_x_aeval_pSq {x p : Fin 4 → A} (h : IsMinkowskiHeisenberg x p)
    (β : ℝ) (P : Polynomial ℂ) (μ : Fin 4) :
    let u : A := (β ^ 2 : ℂ) • minkowskiAlgSq p
    ⁅x μ, Polynomial.aeval u P⁆ =
      (2 * Complex.I * (β ^ 2 : ℂ)) • (p μ * Polynomial.aeval u (Polynomial.derivative P)) := by
  intro u
  have hdu : ⁅x μ, u⁆ = (2 * Complex.I * (β ^ 2 : ℂ)) • p μ := by
    rw [lie_smul', h.lie_x_minkowskiAlgSq_p μ, smul_smul]
    congr 1
    ring
  have hpu : p μ * u = u * p μ := by
    have h0 : ⁅p μ, u⁆ = 0 := by rw [lie_smul', lie_p_minkowskiAlgSq_p h μ, smul_zero]
    exact mul_eq_of_lie h0 |>.trans (add_zero _)
  have hcomm : ((2 * Complex.I * (β ^ 2 : ℂ)) • p μ) * u =
      u * ((2 * Complex.I * (β ^ 2 : ℂ)) • p μ) := by
    rw [Algebra.smul_mul_assoc, hpu, Algebra.mul_smul_comm]
  rw [lie_aeval_of_commute (x μ) u ((2 * Complex.I * (β ^ 2 : ℂ)) • p μ) hdu hcomm P,
    Algebra.smul_mul_assoc]

/-- Polynomial functional calculus commutator `[x · p, P(β² p²)] = 2 i β² p² P'(β² p²)`. -/
theorem comm_xDotP_aeval_pSq {x p : Fin 4 → A} (h : IsMinkowskiHeisenberg x p)
    (β : ℝ) (P : Polynomial ℂ) :
    let u : A := (β ^ 2 : ℂ) • minkowskiAlgSq p
    ⁅minkowskiAlgDot x p, Polynomial.aeval u P⁆ =
      (2 * Complex.I) • (u * Polynomial.aeval u (Polynomial.derivative P)) := by
  intro u
  have hdu : ⁅minkowskiAlgDot x p, u⁆ = (2 * Complex.I) • u := by
    rw [lie_smul', h.lie_minkowskiAlgDot_x_p_sq_p, smul_comm]
  have hcomm : ((2 * Complex.I) • u) * u = u * ((2 * Complex.I) • u) :=
    (Algebra.smul_mul_assoc (2 * Complex.I) u u).trans
      (Algebra.mul_smul_comm (2 * Complex.I) u u).symm
  rw [lie_aeval_of_commute (minkowskiAlgDot x p) u ((2 * Complex.I) • u) hdu hcomm P,
    Algebra.smul_mul_assoc]

/-- Commutator `[p_μ, α² x²] = -2 i α² x_μ` in a Minkowski Heisenberg algebra. -/
theorem IsMinkowskiHeisenberg.lie_p_minkowskiAlgSq_x {x p : Fin 4 → A}
    (h : IsMinkowskiHeisenberg x p) (α : ℝ) (μ : Fin 4) :
    ⁅p μ, (α ^ 2 : ℂ) • minkowskiAlgSq x⁆ = (-2 * Complex.I * (α ^ 2 : ℂ)) • x μ := by
  have h2 := h.swap_neg_right.lie_x_minkowskiAlgSq_p μ
  have hsqx : minkowskiAlgSq (fun ν ↦ -x ν) = minkowskiAlgSq x := minkowskiAlgSq_neg x
  rw [hsqx] at h2
  rw [lie_smul', h2, smul_neg, ← neg_smul, smul_smul]
  congr 1
  ring

/-- Commutator `[α² x², p · x] = 2 i α² x²` in a Minkowski Heisenberg algebra. -/
theorem IsMinkowskiHeisenberg.lie_xSq_minkowskiAlgDot_p_x {x p : Fin 4 → A}
    (h : IsMinkowskiHeisenberg x p) (α : ℝ) :
    ⁅(α ^ 2 : ℂ) • minkowskiAlgSq x, minkowskiAlgDot p x⁆ =
      (2 * Complex.I) • ((α ^ 2 : ℂ) • minkowskiAlgSq x) := by
  have h1 := h.swap_neg_right.lie_minkowskiAlgDot_x_p_sq_p
  have hdot : minkowskiAlgDot p (fun ν ↦ -x ν) = -minkowskiAlgDot p x :=
    minkowskiAlgDot_neg_right p x
  have hsq : minkowskiAlgSq (fun ν ↦ -x ν) = minkowskiAlgSq x := minkowskiAlgSq_neg x
  rw [hdot, hsq, neg_lie', ← lie_skew'] at h1
  rw [smul_lie', h1, smul_comm]

/-- Dual polynomial commutator `[p_μ, P(α² x²)] = -2 i α² x_μ P'(α² x²)`. -/
theorem comm_p_aeval_xSq {x p : Fin 4 → A} (h : IsMinkowskiHeisenberg x p)
    (α : ℝ) (P : Polynomial ℂ) (μ : Fin 4) :
    let v : A := (α ^ 2 : ℂ) • minkowskiAlgSq x
    ⁅p μ, Polynomial.aeval v P⁆ =
      (-2 * Complex.I * (α ^ 2 : ℂ)) • (x μ * Polynomial.aeval v (Polynomial.derivative P)) := by
  intro v
  have hdv : ⁅p μ, v⁆ = (-2 * Complex.I * (α ^ 2 : ℂ)) • x μ :=
    h.lie_p_minkowskiAlgSq_x α μ
  have hxv : x μ * v = v * x μ := by
    have h0 : ⁅x μ, v⁆ = 0 := by rw [lie_smul', lie_x_minkowskiAlgSq_x h μ, smul_zero]
    exact mul_eq_of_lie h0 |>.trans (add_zero _)
  have hcomm : ((-2 * Complex.I * (α ^ 2 : ℂ)) • x μ) * v =
      v * ((-2 * Complex.I * (α ^ 2 : ℂ)) • x μ) := by
    rw [Algebra.smul_mul_assoc, hxv, Algebra.mul_smul_comm]
  rw [lie_aeval_of_commute (p μ) v ((-2 * Complex.I * (α ^ 2 : ℂ)) • x μ) hdv hcomm P,
    Algebra.smul_mul_assoc]

/-- Dual polynomial commutator `[p · x, P(α² x²)] = -2 i α² x² P'(α² x²)`. -/
theorem comm_pDotX_aeval_xSq {x p : Fin 4 → A} (h : IsMinkowskiHeisenberg x p)
    (α : ℝ) (P : Polynomial ℂ) :
    let v : A := (α ^ 2 : ℂ) • minkowskiAlgSq x
    ⁅minkowskiAlgDot p x, Polynomial.aeval v P⁆ =
      (-2 * Complex.I) • (v * Polynomial.aeval v (Polynomial.derivative P)) := by
  intro v
  have hdv : ⁅minkowskiAlgDot p x, v⁆ = (-2 * Complex.I) • v := by
    rw [lie_skew', h.lie_xSq_minkowskiAlgDot_p_x α, ← neg_smul]
    congr 1
    ring
  have hcomm : ((-2 * Complex.I) • v) * v = v * ((-2 * Complex.I) • v) :=
    (Algebra.smul_mul_assoc (-2 * Complex.I) v v).trans
      (Algebra.mul_smul_comm (-2 * Complex.I) v v).symm
  rw [lie_aeval_of_commute (minkowskiAlgDot p x) v ((-2 * Complex.I) • v) hdv hcomm P,
    Algebra.smul_mul_assoc]

end PolynomialFunctionalCalculus

section SnyderModel

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- General Snyder noncommutative coordinate realization
`\hat{x}_μ = x_μ φ₁ + β² (x · p) p_μ φ₂`. -/
def snyderX (β : ℝ) (x p : Fin 4 → A) (φ₁ φ₂ : A) (μ : Fin 4) : A :=
  x μ * φ₁ + (β ^ 2 : ℂ) • (minkowskiAlgDot x p * p μ * φ₂)

/-- Definitional unfolding of `snyderX`. -/
theorem snyderX_def (β : ℝ) (x p : Fin 4 → A) (φ₁ φ₂ : A) (μ : Fin 4) :
    snyderX β x p φ₁ φ₂ μ = x μ * φ₁ + (β ^ 2 : ℂ) • (minkowskiAlgDot x p * p μ * φ₂) :=
  rfl

/-- Snyder noncommutative spacetime algebra relations for `(x̂, M)`. -/
def IsSnyderAlgebra (β : ℝ) (xHat : Fin 4 → A) (M : Fin 4 → Fin 4 → A) : Prop :=
  (∀ μ ν, ⁅xHat μ, xHat ν⁆ = (Complex.I * (β ^ 2 : ℝ)) • M μ ν) ∧
  IsLorentzVector M xHat ∧
  IsLorentzAlgebra M

/-- Definitional unfolding of `IsSnyderAlgebra`. -/
theorem isSnyderAlgebra_def (β : ℝ) (xHat : Fin 4 → A) (M : Fin 4 → Fin 4 → A) :
    IsSnyderAlgebra β xHat M ↔
      (∀ μ ν, ⁅xHat μ, xHat ν⁆ = (Complex.I * (β ^ 2 : ℝ)) • M μ ν) ∧
      IsLorentzVector M xHat ∧
      IsLorentzAlgebra M :=
  Iff.rfl

/-- Shifted Snyder realization `x_μ φ₁ + β² (x · p) p_μ φ₂ + β² p_μ ψ`, used for interpolating
families and Hermitian realizations. -/
def snyderXShift (β : ℝ) (x p : Fin 4 → A) (φ₁ φ₂ ψ : A) (μ : Fin 4) : A :=
  snyderX β x p φ₁ φ₂ μ + (β ^ 2 : ℂ) • (p μ * ψ)

/-- Definitional unfolding of `snyderXShift`. -/
theorem snyderXShift_def (β : ℝ) (x p : Fin 4 → A) (φ₁ φ₂ ψ : A) (μ : Fin 4) :
    snyderXShift β x p φ₁ φ₂ ψ μ = snyderX β x p φ₁ φ₂ μ + (β ^ 2 : ℂ) • (p μ * ψ) :=
  rfl

@[simp]
theorem snyderXShift_zero (β : ℝ) (x p : Fin 4 → A) (φ₁ φ₂ : A) (μ : Fin 4) :
    snyderXShift β x p φ₁ φ₂ 0 μ = snyderX β x p φ₁ φ₂ μ := by
  simp [snyderXShift]

private lemma snyderXShift_zero_fun (β : ℝ) (x p : Fin 4 → A) (φ₁ φ₂ : A) :
    snyderXShift β x p φ₁ φ₂ 0 = snyderX β x p φ₁ φ₂ :=
  funext (snyderXShift_zero β x p φ₁ φ₂)

private lemma lie_p_u {x p : Fin 4 → A} (h : IsMinkowskiHeisenberg x p) (β : ℝ) (ν : Fin 4) :
    ⁅p ν, (β ^ 2 : ℂ) • minkowskiAlgSq p⁆ = 0 := by
  rw [lie_smul', lie_p_minkowskiAlgSq_p h ν, smul_zero]

private lemma lie_M_u {x p : Fin 4 → A} (h : IsMinkowskiHeisenberg x p) (β : ℝ)
    (μ ν : Fin 4) : ⁅lorentzAlgGen x p μ ν, (β ^ 2 : ℂ) • minkowskiAlgSq p⁆ = 0 := by
  rw [lie_smul', h.lie_lorentzAlgGen_minkowskiAlgSq_p μ ν, smul_zero]

/-- Commutator `[x̂_μ, p_ν]` for shifted polynomial Snyder realizations. -/
theorem snyderXShift_lie_p {x p : Fin 4 → A} (h : IsMinkowskiHeisenberg x p)
    (β : ℝ) (P₁ P₂ Q : Polynomial ℂ) (μ ν : Fin 4) :
    let u : A := (β ^ 2 : ℂ) • minkowskiAlgSq p
    let φ₁ := Polynomial.aeval u P₁
    let φ₂ := Polynomial.aeval u P₂
    let ψ := Polynomial.aeval u Q
    ⁅snyderXShift β x p φ₁ φ₂ ψ μ, p ν⁆ =
      Complex.I • ((minkowskiMetric μ ν : ℂ) • φ₁ + (β ^ 2 : ℂ) • (p μ * p ν) * φ₂) := by
  intro u φ₁ φ₂ ψ
  have hφ₁ : ⁅φ₁, p ν⁆ = 0 := by
    rw [lie_skew', lie_aeval_eq_zero_of_lie_eq_zero (lie_p_u h β ν) P₁, neg_zero]
  have hφ₂ : ⁅φ₂, p ν⁆ = 0 := by
    rw [lie_skew', lie_aeval_eq_zero_of_lie_eq_zero (lie_p_u h β ν) P₂, neg_zero]
  have hψ : ⁅ψ, p ν⁆ = 0 := by
    rw [lie_skew', lie_aeval_eq_zero_of_lie_eq_zero (lie_p_u h β ν) Q, neg_zero]
  have hpμν : p μ * p ν = p ν * p μ := mul_eq_of_lie (h.comm_p μ ν) |>.trans (add_zero _)
  rw [snyderXShift, snyderX, add_lie', add_lie', lie_mul_right', hφ₁, mul_zero, zero_add,
    h.lie_x_p μ ν, smul_lie', lie_mul_right', hφ₂, mul_zero, zero_add, lie_mul_right',
    h.comm_p μ ν, mul_zero, zero_add, h.lie_minkowskiAlgDot_x_p_p ν, smul_lie',
    lie_mul_right', hψ, mul_zero, zero_add, h.comm_p μ ν, zero_mul, smul_zero, add_zero]
  simp only [Algebra.smul_mul_assoc, one_mul, hpμν, smul_add, ← smul_assoc, smul_eq_mul]
  congr 2
  ring

private lemma snyderXShift_lie_aeval {x p : Fin 4 → A} (h : IsMinkowskiHeisenberg x p)
    (β : ℝ) (P₁ P₂ R : Polynomial ℂ) (μ : Fin 4) :
    let u : A := (β ^ 2 : ℂ) • minkowskiAlgSq p
    let φ₁ := Polynomial.aeval u P₁
    let φ₂ := Polynomial.aeval u P₂
    let χ := Polynomial.aeval u R
    let χ' := Polynomial.aeval u (Polynomial.derivative R)
    ⁅snyderX β x p φ₁ φ₂ μ, χ⁆ =
      (2 * Complex.I * (β ^ 2 : ℂ)) • ((φ₁ + u * φ₂) * χ' * p μ) := by
  intro u φ₁ φ₂ χ χ'
  have hp_comm : ∀ S, p μ * Polynomial.aeval u S = Polynomial.aeval u S * p μ :=
    fun S ↦ mul_aeval_comm_of_lie_eq_zero (lie_p_u h β μ) S
  have hcomm1 : φ₁ * (p μ * χ') = p μ * χ' * φ₁ := by
    calc
      φ₁ * (p μ * χ') = (φ₁ * p μ) * χ' := by noncomm_ring
      _ = (p μ * φ₁) * χ' := by rw [hp_comm P₁]
      _ = p μ * (φ₁ * χ') := by noncomm_ring
      _ = p μ * (χ' * φ₁) := by rw [← map_mul, ← map_mul, mul_comm P₁ (Polynomial.derivative R)]
      _ = p μ * χ' * φ₁ := by noncomm_ring
  have hcomm3 : φ₂ * (p μ * χ') = p μ * χ' * φ₂ := by
    calc
      φ₂ * (p μ * χ') = (φ₂ * p μ) * χ' := by noncomm_ring
      _ = (p μ * φ₂) * χ' := by rw [hp_comm P₂]
      _ = p μ * (φ₂ * χ') := by noncomm_ring
      _ = p μ * (χ' * φ₂) := by rw [← map_mul, ← map_mul, mul_comm P₂ (Polynomial.derivative R)]
      _ = p μ * χ' * φ₂ := by noncomm_ring
  have hpχ : ⁅p μ, χ⁆ = 0 := lie_aeval_eq_zero_of_lie_eq_zero (lie_p_u h β μ) R
  have hφ₁χ : ⁅φ₁, χ⁆ = 0 := by
    rw [Ring.lie_def, ← map_mul, ← map_mul, mul_comm P₁ R, sub_self]
  have hφ₂χ : ⁅φ₂, χ⁆ = 0 := by
    rw [Ring.lie_def, ← map_mul, ← map_mul, mul_comm P₂ R, sub_self]
  rw [snyderX, add_lie', lie_mul_right', hφ₁χ, mul_zero, zero_add,
    comm_x_aeval_pSq h β R μ, smul_lie', lie_mul_right', hφ₂χ, mul_zero, zero_add,
    lie_mul_right', hpχ, mul_zero, zero_add, comm_xDotP_aeval_pSq h β R]
  have hpR : p μ * χ' = χ' * p μ := hp_comm (Polynomial.derivative R)
  have hφ₂p : φ₂ * p μ = p μ * φ₂ := (hp_comm P₂).symm
  have termA : ((2 * Complex.I * (β ^ 2 : ℂ)) • (p μ * χ')) * φ₁ =
      (2 * Complex.I * (β ^ 2 : ℂ)) • (φ₁ * χ' * p μ) := by
    rw [Algebra.smul_mul_assoc (2 * Complex.I * (β ^ 2 : ℂ)) (p μ * χ') φ₁, ← hcomm1, hpR,
      mul_assoc φ₁ χ' (p μ)]
  have termB : (β ^ 2 : ℂ) • (((2 * Complex.I) • (u * χ')) * p μ * φ₂) =
      (2 * Complex.I * (β ^ 2 : ℂ)) • (u * φ₂ * χ' * p μ) := by
    rw [Algebra.smul_mul_assoc (2 * Complex.I) (u * χ') (p μ),
      Algebra.smul_mul_assoc (2 * Complex.I) (u * χ' * p μ) φ₂, smul_smul,
      show (β ^ 2 : ℂ) * (2 * Complex.I) = 2 * Complex.I * (β ^ 2 : ℂ) from by ring]
    congr 1
    calc
      u * χ' * p μ * φ₂ = u * (p μ * χ' * φ₂) := by rw [hpR]; noncomm_ring
      _ = u * (φ₂ * (p μ * χ')) := by rw [hcomm3]
      _ = u * (p μ * φ₂ * χ') := by rw [← mul_assoc φ₂ (p μ) χ', hφ₂p]
      _ = u * (φ₂ * χ' * p μ) := by
        congr 1
        calc
          p μ * φ₂ * χ' = (φ₂ * p μ) * χ' := by rw [hφ₂p]
          _ = φ₂ * (p μ * χ') := by noncomm_ring
          _ = φ₂ * (χ' * p μ) := by rw [hpR]
          _ = φ₂ * χ' * p μ := by noncomm_ring
      _ = u * φ₂ * χ' * p μ := by noncomm_ring
  rw [termA, termB, ← smul_add, ← add_mul, ← add_mul]

private lemma snyderX_lie_snyderX_aux {x p : Fin 4 → A} (h : IsMinkowskiHeisenberg x p)
    (β : ℝ) (P₁ P₂ : Polynomial ℂ) (μ ν : Fin 4) :
    let u : A := (β ^ 2 : ℂ) • minkowskiAlgSq p
    let φ₁ := Polynomial.aeval u P₁
    let φ₂ := Polynomial.aeval u P₂
    ⁅snyderX β x p φ₁ φ₂ μ, snyderX β x p φ₁ φ₂ ν⁆ =
      (Complex.I * (β ^ 2 : ℝ)) • (lorentzAlgGen x p μ ν *
        Polynomial.aeval u
          ((P₁ - 2 * Polynomial.X * Polynomial.derivative P₁) * P₂ -
            2 * P₁ * Polynomial.derivative P₁)) := by
  intro u φ₁ φ₂
  set D : A := minkowskiAlgDot x p
  set φ₁' : A := Polynomial.aeval u (Polynomial.derivative P₁)
  set φ₂' : A := Polynomial.aeval u (Polynomial.derivative P₂)
  -- Commutativity among {p μ, p ν, u, φ₁, φ₂, φ₁', φ₂'}
  have hpμν : p μ * p ν = p ν * p μ := mul_eq_of_lie (h.comm_p μ ν) |>.trans (add_zero _)
  have hpμ_φ₁ : p μ * φ₁ = φ₁ * p μ := mul_aeval_comm_of_lie_eq_zero (lie_p_u h β μ) P₁
  have hpν_φ₁ : p ν * φ₁ = φ₁ * p ν := mul_aeval_comm_of_lie_eq_zero (lie_p_u h β ν) P₁
  have hpμ_φ₂ : p μ * φ₂ = φ₂ * p μ := mul_aeval_comm_of_lie_eq_zero (lie_p_u h β μ) P₂
  have hpν_φ₂ : p ν * φ₂ = φ₂ * p ν := mul_aeval_comm_of_lie_eq_zero (lie_p_u h β ν) P₂
  have hpμ_φ₁' : p μ * φ₁' = φ₁' * p μ :=
    mul_aeval_comm_of_lie_eq_zero (lie_p_u h β μ) (Polynomial.derivative P₁)
  have hpν_φ₁' : p ν * φ₁' = φ₁' * p ν :=
    mul_aeval_comm_of_lie_eq_zero (lie_p_u h β ν) (Polynomial.derivative P₁)
  have hpμ_φ₂' : p μ * φ₂' = φ₂' * p μ :=
    mul_aeval_comm_of_lie_eq_zero (lie_p_u h β μ) (Polynomial.derivative P₂)
  have hpμ_u : p μ * u = u * p μ := by
    rw [← Polynomial.aeval_X (R := ℂ) u]
    exact mul_aeval_comm_of_lie_eq_zero (lie_p_u h β μ) Polynomial.X
  have hφ₁_φ₂ : φ₁ * φ₂ = φ₂ * φ₁ := by rw [← map_mul, ← map_mul, mul_comm P₁ P₂]
  have hφ₁'_φ₁ : φ₁' * φ₁ = φ₁ * φ₁' := by
    rw [← map_mul, ← map_mul, mul_comm (Polynomial.derivative P₁) P₁]
  have hφ₁'_φ₂ : φ₁' * φ₂ = φ₂ * φ₁' := by
    rw [← map_mul, ← map_mul, mul_comm (Polynomial.derivative P₁) P₂]
  have hu_φ₁' : u * φ₁' = φ₁' * u := by
    rw [← Polynomial.aeval_X (R := ℂ) u, ← map_mul, ← map_mul, mul_comm Polynomial.X]
  have hu_φ₂ : u * φ₂ = φ₂ * u := by
    rw [← Polynomial.aeval_X (R := ℂ) u, ← map_mul, ← map_mul, mul_comm Polynomial.X]
  have hu_φ₂' : u * φ₂' = φ₂' * u := by
    rw [← Polynomial.aeval_X (R := ℂ) u, ← map_mul, ← map_mul, mul_comm Polynomial.X]
  -- Fundamental commutation identities for moving x and D
  have hφ₁_x : ∀ ρ, φ₁ * x ρ = x ρ * φ₁ - (2 * Complex.I * (β ^ 2 : ℂ)) • (p ρ * φ₁') :=
    fun ρ ↦ mul_eq_sub_lie (comm_x_aeval_pSq h β P₁ ρ)
  have hφ₂_x : ∀ ρ, φ₂ * x ρ = x ρ * φ₂ - (2 * Complex.I * (β ^ 2 : ℂ)) • (p ρ * φ₂') :=
    fun ρ ↦ mul_eq_sub_lie (comm_x_aeval_pSq h β P₂ ρ)
  have hp_x : ∀ α ρ, p α * x ρ = x ρ * p α - (Complex.I * (minkowskiMetric ρ α : ℂ)) • (1 : A) :=
    fun α ρ ↦ mul_eq_sub_lie (h.lie_x_p ρ α)
  have hD_x : ∀ ρ, D * x ρ = x ρ * D - Complex.I • x ρ := by
    intro ρ
    have hc := mul_eq_of_lie (h.lie_minkowskiAlgDot_x_p_x ρ)
    rw [hc, sub_eq_add_neg, neg_smul]
  have hφ₁_D : φ₁ * D = D * φ₁ - (2 * Complex.I) • (u * φ₁') :=
    mul_eq_sub_lie (comm_xDotP_aeval_pSq h β P₁)
  have hφ₂_D : φ₂ * D = D * φ₂ - (2 * Complex.I) • (u * φ₂') :=
    mul_eq_sub_lie (comm_xDotP_aeval_pSq h β P₂)
  have hpμ_D : p μ * D = D * p μ - Complex.I • p μ :=
    mul_eq_sub_lie (h.lie_minkowskiAlgDot_x_p_p μ)
  -- Term 1: [x μ * φ₁, x ν * φ₁]
  have hx_comm : x μ * x ν = x ν * x μ := mul_eq_of_lie (h.comm_x μ ν) |>.trans (add_zero _)
  have term1 : ⁅x μ * φ₁, x ν * φ₁⁆ =
      -(2 * Complex.I * (β ^ 2 : ℂ)) • (lorentzAlgGen x p μ ν * (φ₁ * φ₁')) := by
    rw [Ring.lie_def]
    calc
      (x μ * φ₁) * (x ν * φ₁) - (x ν * φ₁) * (x μ * φ₁)
          = x μ * (φ₁ * x ν) * φ₁ - x ν * (φ₁ * x μ) * φ₁ := by noncomm_ring
      _ = x μ * (x ν * φ₁ - (2 * Complex.I * (β ^ 2 : ℂ)) • (p ν * φ₁')) * φ₁ -
            x ν * (x μ * φ₁ - (2 * Complex.I * (β ^ 2 : ℂ)) • (p μ * φ₁')) * φ₁ := by
          rw [hφ₁_x ν, hφ₁_x μ]
      _ = (x μ * x ν - x ν * x μ) * (φ₁ * φ₁) +
            (2 * Complex.I * (β ^ 2 : ℂ)) •
              ((x ν * p μ - x μ * p ν) * (φ₁' * φ₁)) := by
          simp only [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
            smul_sub]
          noncomm_ring
      _ = -(2 * Complex.I * (β ^ 2 : ℂ)) • (lorentzAlgGen x p μ ν * (φ₁ * φ₁')) := by
          have hantisym : x ν * p μ - x μ * p ν = -lorentzAlgGen x p μ ν := by
            simp only [lorentzAlgGen]
            abel
          rw [hx_comm, sub_self, zero_mul, zero_add, hφ₁'_φ₁, hantisym, neg_mul, smul_neg,
            neg_smul]
  -- Cross term T(α, γ) = [x α * φ₁, D * p γ * φ₂]
  have cross : ∀ α γ,
      ⁅x α * φ₁, D * p γ * φ₂⁆ =
        Complex.I • (x α * p γ * (φ₁ * φ₂) - (2 : ℂ) • (x α * p γ * (u * φ₁' * φ₂)) +
          (minkowskiMetric α γ : ℂ) • (D * (φ₁ * φ₂)) +
          (2 * (β ^ 2 : ℂ)) • (D * (p α * p γ) * (φ₁ * φ₂'))) := by
    intro α γ
    have hpγ_φ₁ : p γ * φ₁ = φ₁ * p γ := mul_aeval_comm_of_lie_eq_zero (lie_p_u h β γ) P₁
    have hpγ_φ₁' : p γ * φ₁' = φ₁' * p γ :=
      mul_aeval_comm_of_lie_eq_zero (lie_p_u h β γ) (Polynomial.derivative P₁)
    have hprod1 : (x α * φ₁) * (D * p γ * φ₂) =
        x α * D * p γ * (φ₁ * φ₂) -
          (2 * Complex.I) • (x α * p γ * (u * φ₁' * φ₂)) := by
      calc
        (x α * φ₁) * (D * p γ * φ₂)
            = x α * (φ₁ * D) * p γ * φ₂ := by noncomm_ring
        _ = x α * (D * φ₁ - (2 * Complex.I) • (u * φ₁')) * p γ * φ₂ := by rw [hφ₁_D]
        _ = x α * D * (φ₁ * p γ) * φ₂ -
              (2 * Complex.I) • (x α * (u * φ₁' * p γ) * φ₂) := by
            simp only [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
            noncomm_ring
        _ = x α * D * p γ * (φ₁ * φ₂) -
              (2 * Complex.I) • (x α * p γ * (u * φ₁' * φ₂)) := by
            rw [← hpγ_φ₁]
            have hup : u * φ₁' * p γ = p γ * (u * φ₁') := by
              have hpγ_u : p γ * u = u * p γ := by
                rw [← Polynomial.aeval_X (R := ℂ) u]
                exact mul_aeval_comm_of_lie_eq_zero (lie_p_u h β γ) Polynomial.X
              rw [mul_assoc, ← hpγ_φ₁', ← mul_assoc, ← hpγ_u, mul_assoc]
            rw [hup]
            noncomm_ring
    have hprod2 : (D * p γ * φ₂) * (x α * φ₁) =
        x α * D * p γ * (φ₁ * φ₂) -
          Complex.I • (x α * p γ * (φ₁ * φ₂) +
            (minkowskiMetric α γ : ℂ) • (D * (φ₁ * φ₂)) +
            (2 * (β ^ 2 : ℂ)) • (D * (p α * p γ) * (φ₁ * φ₂'))) := by
      calc
        (D * p γ * φ₂) * (x α * φ₁)
            = D * p γ * (φ₂ * x α) * φ₁ := by noncomm_ring
        _ = D * p γ * (x α * φ₂ - (2 * Complex.I * (β ^ 2 : ℂ)) • (p α * φ₂')) * φ₁ := by
            rw [hφ₂_x α]
        _ = D * (p γ * x α) * φ₂ * φ₁ -
              (2 * Complex.I * (β ^ 2 : ℂ)) • (D * (p γ * p α) * (φ₂' * φ₁)) := by
            simp only [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
            noncomm_ring
        _ = D * (x α * p γ - (Complex.I * (minkowskiMetric α γ : ℂ)) • (1 : A)) * φ₂ * φ₁ -
              (2 * Complex.I * (β ^ 2 : ℂ)) • (D * (p α * p γ) * (φ₁ * φ₂')) := by
            have hpα_φ₂' : p α * φ₂' = φ₂' * p α :=
              mul_aeval_comm_of_lie_eq_zero (lie_p_u h β α) (Polynomial.derivative P₂)
            have hφ₂'_φ₁ : φ₂' * φ₁ = φ₁ * φ₂' := by
              rw [← map_mul, ← map_mul, mul_comm (Polynomial.derivative P₂) P₁]
            have hpγα : p γ * p α = p α * p γ :=
              mul_eq_of_lie (h.comm_p γ α) |>.trans (add_zero _)
            rw [hp_x γ α, hpγα, hφ₂'_φ₁]
        _ = (D * x α) * p γ * (φ₂ * φ₁) -
              (Complex.I * (minkowskiMetric α γ : ℂ)) • (D * (φ₂ * φ₁)) -
              (2 * Complex.I * (β ^ 2 : ℂ)) • (D * (p α * p γ) * (φ₁ * φ₂')) := by
            simp only [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one]
            noncomm_ring
        _ = (x α * D - Complex.I • x α) * p γ * (φ₁ * φ₂) -
              (Complex.I * (minkowskiMetric α γ : ℂ)) • (D * (φ₁ * φ₂)) -
              (2 * Complex.I * (β ^ 2 : ℂ)) • (D * (p α * p γ) * (φ₁ * φ₂')) := by
            rw [hD_x α, hφ₁_φ₂]
        _ = x α * D * p γ * (φ₁ * φ₂) -
              Complex.I • (x α * p γ * (φ₁ * φ₂) +
                (minkowskiMetric α γ : ℂ) • (D * (φ₁ * φ₂)) +
                (2 * (β ^ 2 : ℂ)) • (D * (p α * p γ) * (φ₁ * φ₂'))) := by
            simp only [sub_mul, Algebra.smul_mul_assoc, smul_add, smul_smul]
            have h2I : Complex.I * (2 * (β ^ 2 : ℂ)) = 2 * Complex.I * (β ^ 2 : ℂ) := by ring
            rw [h2I]
            abel
    rw [Ring.lie_def, hprod1, hprod2]
    simp only [smul_add, smul_sub, smul_smul]
    have h2I : (2 : ℂ) * Complex.I = Complex.I * 2 := by ring
    rw [h2I]
    abel
  have term23 : ⁅x μ * φ₁, D * p ν * φ₂⁆ - ⁅x ν * φ₁, D * p μ * φ₂⁆ =
      Complex.I • (lorentzAlgGen x p μ ν * ((φ₁ - (2 : ℂ) • (u * φ₁')) * φ₂)) := by
    rw [cross μ ν, cross ν μ, minkowskiMetric_symm ν μ, ← hpμν, ← smul_sub]
    congr 1
    simp only [sub_mul, Algebra.smul_mul_assoc, lorentzAlgGen]
    noncomm_ring
  -- Term 4: [D * p μ * φ₂, D * p ν * φ₂] = 0
  have quad : ∀ α γ,
      (D * p α * φ₂) * (D * p γ * φ₂) =
        (D * D * (φ₂ * φ₂) - Complex.I • (D * (φ₂ * φ₂)) -
          (2 * Complex.I) • (D * (u * φ₂ * φ₂'))) * (p α * p γ) := by
    intro α γ
    have hpα_D : p α * D = D * p α - Complex.I • p α :=
      mul_eq_sub_lie (h.lie_minkowskiAlgDot_x_p_p α)
    have hpα_φ₂ : p α * φ₂ = φ₂ * p α := mul_aeval_comm_of_lie_eq_zero (lie_p_u h β α) P₂
    have hpα_u : p α * u = u * p α := by
      rw [← Polynomial.aeval_X (R := ℂ) u]
      exact mul_aeval_comm_of_lie_eq_zero (lie_p_u h β α) Polynomial.X
    have hpα_φ₂' : p α * φ₂' = φ₂' * p α :=
      mul_aeval_comm_of_lie_eq_zero (lie_p_u h β α) (Polynomial.derivative P₂)
    calc
      (D * p α * φ₂) * (D * p γ * φ₂)
          = D * p α * (φ₂ * D) * (p γ * φ₂) := by noncomm_ring
      _ = D * p α * (D * φ₂ - (2 * Complex.I) • (u * φ₂')) * (p γ * φ₂) := by rw [hφ₂_D]
      _ = D * (p α * D) * φ₂ * (p γ * φ₂) -
            (2 * Complex.I) • (D * (p α * u * φ₂') * (p γ * φ₂)) := by
          simp only [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
          noncomm_ring
      _ = D * (D * p α - Complex.I • p α) * φ₂ * (p γ * φ₂) -
            (2 * Complex.I) • (D * (u * φ₂' * p α) * (p γ * φ₂)) := by
          rw [hpα_D]
          have hpu2 : p α * u * φ₂' = u * φ₂' * p α := by
            rw [hpα_u, mul_assoc, hpα_φ₂', ← mul_assoc]
          rw [hpu2]
      _ = (D * D * (φ₂ * φ₂) - Complex.I • (D * (φ₂ * φ₂)) -
            (2 * Complex.I) • (D * (u * φ₂ * φ₂'))) * (p α * p γ) := by
          simp only [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
          have h1 : D * (D * p α) * φ₂ * (p γ * φ₂) = D * D * (φ₂ * φ₂) * (p α * p γ) := by
            calc
              D * (D * p α) * φ₂ * (p γ * φ₂)
                  = D * D * (p α * φ₂) * (p γ * φ₂) := by noncomm_ring
              _ = D * D * (φ₂ * p α) * (φ₂ * p γ) := by
                  rw [hpα_φ₂, mul_aeval_comm_of_lie_eq_zero (lie_p_u h β γ) P₂]
              _ = D * D * φ₂ * (p α * φ₂) * p γ := by noncomm_ring
              _ = D * D * φ₂ * (φ₂ * p α) * p γ := by rw [hpα_φ₂]
              _ = D * D * (φ₂ * φ₂) * (p α * p γ) := by noncomm_ring
          have h2 : D * p α * φ₂ * (p γ * φ₂) = D * (φ₂ * φ₂) * (p α * p γ) := by
            calc
              D * p α * φ₂ * (p γ * φ₂)
                  = D * (p α * φ₂) * (p γ * φ₂) := by noncomm_ring
              _ = D * (φ₂ * p α) * (φ₂ * p γ) := by
                  rw [hpα_φ₂, mul_aeval_comm_of_lie_eq_zero (lie_p_u h β γ) P₂]
              _ = D * φ₂ * (p α * φ₂) * p γ := by noncomm_ring
              _ = D * φ₂ * (φ₂ * p α) * p γ := by rw [hpα_φ₂]
              _ = D * (φ₂ * φ₂) * (p α * p γ) := by noncomm_ring
          have h3 : D * (u * φ₂' * p α) * (p γ * φ₂) = D * (u * φ₂ * φ₂') * (p α * p γ) := by
            calc
              D * (u * φ₂' * p α) * (p γ * φ₂)
                  = D * u * φ₂' * (p α * (p γ * φ₂)) := by noncomm_ring
              _ = D * u * φ₂' * (p α * (φ₂ * p γ)) := by
                  rw [mul_aeval_comm_of_lie_eq_zero (lie_p_u h β γ) P₂]
              _ = D * u * φ₂' * ((p α * φ₂) * p γ) := by noncomm_ring
              _ = D * u * φ₂' * ((φ₂ * p α) * p γ) := by rw [hpα_φ₂]
              _ = D * u * (φ₂' * φ₂) * (p α * p γ) := by noncomm_ring
              _ = D * u * (φ₂ * φ₂') * (p α * p γ) := by
                  have hcomm22 : φ₂' * φ₂ = φ₂ * φ₂' := by
                    rw [← map_mul, ← map_mul, mul_comm (Polynomial.derivative P₂) P₂]
                  rw [hcomm22]
              _ = D * (u * φ₂ * φ₂') * (p α * p γ) := by noncomm_ring
          rw [h1, h2, h3]
  have term4 : ⁅D * p μ * φ₂, D * p ν * φ₂⁆ = 0 := by
    rw [Ring.lie_def, quad μ ν, quad ν μ, hpμν, sub_self]
  -- Combine all four terms
  simp_rw [snyderX]
  rw [lie_add', add_lie', add_lie', smul_lie', smul_lie', lie_smul', lie_smul']
  change ⁅x μ * φ₁, x ν * φ₁⁆ + (β ^ 2 : ℂ) • ⁅D * p μ * φ₂, x ν * φ₁⁆ +
      ((β ^ 2 : ℂ) • ⁅x μ * φ₁, D * p ν * φ₂⁆ +
        (β ^ 2 : ℂ) • ((β ^ 2 : ℂ) • ⁅D * p μ * φ₂, D * p ν * φ₂⁆)) = _
  rw [term1, term4, smul_zero, smul_zero, add_zero]
  have hmid : (β ^ 2 : ℂ) • ⁅D * p μ * φ₂, x ν * φ₁⁆ + (β ^ 2 : ℂ) • ⁅x μ * φ₁, D * p ν * φ₂⁆ =
      (β ^ 2 : ℂ) • (⁅x μ * φ₁, D * p ν * φ₂⁆ - ⁅x ν * φ₁, D * p μ * φ₂⁆) := by
    rw [lie_skew' (D * p μ * φ₂) (x ν * φ₁), smul_neg, neg_add_eq_sub, ← smul_sub]
  rw [add_assoc, hmid, term23]
  have h2smul : ∀ y : A, (2 : ℂ) • y = 2 * y := fun y ↦ by rw [two_smul ℂ y, ← two_mul]
  have hpoly : Polynomial.aeval u
      ((P₁ - 2 * Polynomial.X * Polynomial.derivative P₁) * P₂ -
        2 * P₁ * Polynomial.derivative P₁) =
      (φ₁ - (2 : ℂ) • (u * φ₁')) * φ₂ - (2 : ℂ) • (φ₁ * φ₁') := by
    simp only [map_sub, map_mul, map_ofNat, Polynomial.aeval_X, h2smul, ← mul_assoc,
      φ₁, φ₂, φ₁']
  rw [hpoly]
  simp only [mul_sub, sub_mul, Algebra.mul_smul_comm, smul_sub, smul_smul, neg_smul,
    Complex.ofReal_pow]
  rw [show (β ^ 2 : ℂ) * Complex.I = Complex.I * (β ^ 2 : ℂ) by ring,
    show 2 * Complex.I * (β ^ 2 : ℂ) = Complex.I * (β ^ 2 : ℂ) * 2 by ring]
  abel

/-- Shifted Snyder commutator `[x̂_μ, x̂_ν]` for arbitrary polynomials `P₁, P₂, Q`. -/
theorem snyderXShift_lie_snyderXShift {x p : Fin 4 → A} (h : IsMinkowskiHeisenberg x p)
    (β : ℝ) (P₁ P₂ Q : Polynomial ℂ) (μ ν : Fin 4) :
    let u : A := (β ^ 2 : ℂ) • minkowskiAlgSq p
    let φ₁ := Polynomial.aeval u P₁
    let φ₂ := Polynomial.aeval u P₂
    let ψ := Polynomial.aeval u Q
    ⁅snyderXShift β x p φ₁ φ₂ ψ μ, snyderXShift β x p φ₁ φ₂ ψ ν⁆ =
      (Complex.I * (β ^ 2 : ℝ)) • (lorentzAlgGen x p μ ν *
        Polynomial.aeval u
          ((P₁ - 2 * Polynomial.X * Polynomial.derivative P₁) * P₂ -
            2 * P₁ * Polynomial.derivative P₁)) := by
  intro u φ₁ φ₂ ψ
  set X₀ := snyderX β x p φ₁ φ₂
  have hpμν : p μ * p ν = p ν * p μ := mul_eq_of_lie (h.comm_p μ ν) |>.trans (add_zero _)
  have hp_ψ : ∀ α, p α * ψ = ψ * p α :=
    fun α ↦ mul_aeval_comm_of_lie_eq_zero (lie_p_u h β α) Q
  have hcomm_pψ : ⁅p μ * ψ, p ν * ψ⁆ = 0 := by
    rw [Ring.lie_def]
    have h1 : (p μ * ψ) * (p ν * ψ) = (p ν * ψ) * (p μ * ψ) := by
      calc
        (p μ * ψ) * (p ν * ψ) = p μ * (ψ * p ν) * ψ := by noncomm_ring
        _ = p μ * (p ν * ψ) * ψ := by rw [hp_ψ ν]
        _ = (p μ * p ν) * (ψ * ψ) := by noncomm_ring
        _ = (p ν * p μ) * (ψ * ψ) := by rw [hpμν]
        _ = p ν * (p μ * ψ) * ψ := by noncomm_ring
        _ = p ν * (ψ * p μ) * ψ := by rw [hp_ψ μ]
        _ = (p ν * ψ) * (p μ * ψ) := by noncomm_ring
    rw [h1, sub_self]
  have hcross : ∀ α γ,
      ⁅X₀ α, p γ * ψ⁆ =
        Complex.I • ((minkowskiMetric α γ : ℂ) • (φ₁ * ψ) +
          (β ^ 2 : ℂ) • (p α * p γ * (φ₂ * ψ)) +
          (2 * (β ^ 2 : ℂ)) • ((φ₁ + u * φ₂) * Polynomial.aeval u (Polynomial.derivative Q) *
            (p α * p γ))) := by
    intro α γ
    have hpγ_φ₁ : p γ * φ₁ = φ₁ * p γ := mul_aeval_comm_of_lie_eq_zero (lie_p_u h β γ) P₁
    have hpγ_φ₂ : p γ * φ₂ = φ₂ * p γ := mul_aeval_comm_of_lie_eq_zero (lie_p_u h β γ) P₂
    have hpγ_u : p γ * u = u * p γ := by
      rw [← Polynomial.aeval_X (R := ℂ) u]
      exact mul_aeval_comm_of_lie_eq_zero (lie_p_u h β γ) Polynomial.X
    have hpγ_Q' : p γ * Polynomial.aeval u (Polynomial.derivative Q) =
        Polynomial.aeval u (Polynomial.derivative Q) * p γ :=
      mul_aeval_comm_of_lie_eq_zero (lie_p_u h β γ) (Polynomial.derivative Q)
    have hX₀p := snyderXShift_lie_p h β P₁ P₂ 0 α γ
    simp only [snyderXShift_zero, map_zero] at hX₀p
    have hX₀ψ := snyderXShift_lie_aeval h β P₁ P₂ Q α
    change ⁅X₀ α, p γ⁆ = Complex.I • ((minkowskiMetric α γ : ℂ) • φ₁ +
        (β ^ 2 : ℂ) • (p α * p γ) * φ₂) at hX₀p
    change ⁅X₀ α, ψ⁆ = (2 * Complex.I * (β ^ 2 : ℂ)) •
        ((φ₁ + u * φ₂) * Polynomial.aeval u (Polynomial.derivative Q) * p α) at hX₀ψ
    rw [lie_mul_left', hX₀p, hX₀ψ]
    simp only [smul_mul_assoc, mul_smul_comm]
    have hp_move : p γ * ((φ₁ + u * φ₂) * Polynomial.aeval u (Polynomial.derivative Q) * p α) =
        (φ₁ + u * φ₂) * Polynomial.aeval u (Polynomial.derivative Q) * (p α * p γ) := by
      have hpαγ : p γ * p α = p α * p γ :=
        mul_eq_of_lie (h.comm_p γ α) |>.trans (add_zero _)
      calc
        p γ * ((φ₁ + u * φ₂) * Polynomial.aeval u (Polynomial.derivative Q) * p α)
            = (p γ * φ₁ + p γ * (u * φ₂)) *
                Polynomial.aeval u (Polynomial.derivative Q) * p α := by noncomm_ring
        _ = (φ₁ * p γ + u * (p γ * φ₂)) *
              Polynomial.aeval u (Polynomial.derivative Q) * p α := by
            rw [hpγ_φ₁, ← mul_assoc (p γ) u φ₂, hpγ_u, mul_assoc u (p γ) φ₂]
        _ = (φ₁ + u * φ₂) * (p γ * Polynomial.aeval u (Polynomial.derivative Q)) * p α := by
            rw [hpγ_φ₂]
            noncomm_ring
        _ = (φ₁ + u * φ₂) * Polynomial.aeval u (Polynomial.derivative Q) * (p γ * p α) := by
            rw [hpγ_Q']
            noncomm_ring
        _ = (φ₁ + u * φ₂) * Polynomial.aeval u (Polynomial.derivative Q) * (p α * p γ) := by
            rw [hpαγ]
    rw [hp_move]
    simp only [add_mul, smul_add, Algebra.smul_mul_assoc, mul_assoc, smul_smul]
    rw [show 2 * (Complex.I * (β ^ 2 : ℂ)) = Complex.I * (2 * (β ^ 2 : ℂ)) by ring]
  have hcross_symm : ⁅X₀ μ, p ν * ψ⁆ - ⁅X₀ ν, p μ * ψ⁆ = 0 := by
    rw [hcross μ ν, hcross ν μ, minkowskiMetric_symm ν μ, hpμν, sub_self]
  simp_rw [snyderXShift]
  rw [lie_add', add_lie', add_lie', smul_lie', smul_lie', lie_smul', lie_smul']
  change ⁅X₀ μ, X₀ ν⁆ + (β ^ 2 : ℂ) • ⁅p μ * ψ, X₀ ν⁆ +
      ((β ^ 2 : ℂ) • ⁅X₀ μ, p ν * ψ⁆ + (β ^ 2 : ℂ) • ((β ^ 2 : ℂ) • ⁅p μ * ψ, p ν * ψ⁆)) = _
  rw [snyderX_lie_snyderX_aux h β P₁ P₂ μ ν, hcomm_pψ, smul_zero, smul_zero, add_zero]
  have hmid : (β ^ 2 : ℂ) • ⁅p μ * ψ, X₀ ν⁆ + (β ^ 2 : ℂ) • ⁅X₀ μ, p ν * ψ⁆ = 0 := by
    rw [lie_skew' (p μ * ψ) (X₀ ν), smul_neg, neg_add_eq_sub, ← smul_sub,
      hcross_symm, smul_zero]
  rw [add_assoc, hmid, add_zero]

/-- Shifted polynomial Snyder coordinates transform as Lorentz 4-vectors. -/
theorem snyderXShift_isLorentzVector {x p : Fin 4 → A} (h : IsMinkowskiHeisenberg x p)
    (β : ℝ) (P₁ P₂ Q : Polynomial ℂ) :
    let u : A := (β ^ 2 : ℂ) • minkowskiAlgSq p
    IsLorentzVector (lorentzAlgGen x p)
      (snyderXShift β x p (Polynomial.aeval u P₁)
        (Polynomial.aeval u P₂) (Polynomial.aeval u Q)) := by
  intro u
  set M := lorentzAlgGen x p
  have hMφ₁ : ∀ μ ν, ⁅M μ ν, Polynomial.aeval u P₁⁆ = 0 :=
    fun μ ν ↦ lie_aeval_eq_zero_of_lie_eq_zero (lie_M_u h β μ ν) P₁
  have hMφ₂ : ∀ μ ν, ⁅M μ ν, Polynomial.aeval u P₂⁆ = 0 :=
    fun μ ν ↦ lie_aeval_eq_zero_of_lie_eq_zero (lie_M_u h β μ ν) P₂
  have hMψ : ∀ μ ν, ⁅M μ ν, Polynomial.aeval u Q⁆ = 0 :=
    fun μ ν ↦ lie_aeval_eq_zero_of_lie_eq_zero (lie_M_u h β μ ν) Q
  have h1 : IsLorentzVector M (fun ρ ↦ x ρ * Polynomial.aeval u P₁) :=
    h.isLorentzVector_x.mul_right hMφ₁
  have hDp : IsLorentzVector M (fun ρ ↦ minkowskiAlgDot x p * p ρ) := by
    intro μ ν ρ
    dsimp only
    rw [lie_mul_left', h.lie_lorentzAlgGen_minkowskiAlgDot μ ν, zero_mul, zero_add,
      h.isLorentzVector_p μ ν ρ]
    simp only [mul_smul_comm, mul_sub]
  have h2 : IsLorentzVector M
      (fun ρ ↦ (β ^ 2 : ℂ) • (minkowskiAlgDot x p * p ρ * Polynomial.aeval u P₂)) :=
    (hDp.mul_right hMφ₂).smul (β ^ 2 : ℂ)
  have h3 : IsLorentzVector M (fun ρ ↦ (β ^ 2 : ℂ) • (p ρ * Polynomial.aeval u Q)) :=
    (h.isLorentzVector_p.mul_right hMψ).smul (β ^ 2 : ℂ)
  exact (h1.add h2).add h3

/-- Commutator `[x̂_μ, p_ν]` for general polynomial Snyder realizations. -/
theorem snyderX_lie_p {x p : Fin 4 → A} (h : IsMinkowskiHeisenberg x p)
    (β : ℝ) (P₁ P₂ : Polynomial ℂ) (μ ν : Fin 4) :
    let u : A := (β ^ 2 : ℂ) • minkowskiAlgSq p
    let φ₁ := Polynomial.aeval u P₁
    let φ₂ := Polynomial.aeval u P₂
    ⁅snyderX β x p φ₁ φ₂ μ, p ν⁆ =
      Complex.I • ((minkowskiMetric μ ν : ℂ) • φ₁ + (β ^ 2 : ℂ) • (p μ * p ν) * φ₂) := by
  intro u φ₁ φ₂
  have h0 := snyderXShift_lie_p h β P₁ P₂ 0 μ ν
  simpa only [snyderXShift_zero, map_zero] using h0

/-- General Snyder commutator `[x̂_μ, x̂_ν]` for arbitrary polynomials `P₁, P₂`. -/
theorem snyderX_lie_snyderX {x p : Fin 4 → A} (h : IsMinkowskiHeisenberg x p)
    (β : ℝ) (P₁ P₂ : Polynomial ℂ) (μ ν : Fin 4) :
    let u : A := (β ^ 2 : ℂ) • minkowskiAlgSq p
    let φ₁ := Polynomial.aeval u P₁
    let φ₂ := Polynomial.aeval u P₂
    ⁅snyderX β x p φ₁ φ₂ μ, snyderX β x p φ₁ φ₂ ν⁆ =
      (Complex.I * (β ^ 2 : ℝ)) • (lorentzAlgGen x p μ ν *
        Polynomial.aeval u
          ((P₁ - 2 * Polynomial.X * Polynomial.derivative P₁) * P₂ -
            2 * P₁ * Polynomial.derivative P₁)) :=
  snyderX_lie_snyderX_aux h β P₁ P₂ μ ν

/-- General polynomial Snyder coordinates transform as Lorentz 4-vectors. -/
theorem snyderX_isLorentzVector {x p : Fin 4 → A} (h : IsMinkowskiHeisenberg x p)
    (β : ℝ) (P₁ P₂ : Polynomial ℂ) :
    let u : A := (β ^ 2 : ℂ) • minkowskiAlgSq p
    IsLorentzVector (lorentzAlgGen x p)
      (snyderX β x p (Polynomial.aeval u P₁) (Polynomial.aeval u P₂)) := by
  intro u
  have h0 := snyderXShift_isLorentzVector h β P₁ P₂ 0
  dsimp only at h0
  rw [map_zero, snyderXShift_zero_fun] at h0
  exact h0

/-- General polynomial Snyder realization theorem: if `(1 + 2 P₁ P₁') = (P₁ - 2 X P₁') P₂`,
then `snyderX` together with `lorentzAlgGen x p` satisfies `IsSnyderAlgebra`. -/
theorem snyderX_isSnyderAlgebra {x p : Fin 4 → A} (h : IsMinkowskiHeisenberg x p)
    (β : ℝ) (P₁ P₂ : Polynomial ℂ)
    (hJac : (1 + 2 * P₁ * Polynomial.derivative P₁) =
      (P₁ - 2 * Polynomial.X * Polynomial.derivative P₁) * P₂) :
    let u : A := (β ^ 2 : ℂ) • minkowskiAlgSq p
    IsSnyderAlgebra β
      (snyderX β x p (Polynomial.aeval u P₁) (Polynomial.aeval u P₂))
      (lorentzAlgGen x p) := by
  intro u
  refine ⟨fun μ ν ↦ ?_, snyderX_isLorentzVector h β P₁ P₂, h.isLorentzAlgebra⟩
  rw [snyderX_lie_snyderX h β P₁ P₂ μ ν]
  have hpoly : (P₁ - 2 * Polynomial.X * Polynomial.derivative P₁) * P₂ -
      2 * P₁ * Polynomial.derivative P₁ = 1 := by
    rw [← hJac]
    ring
  rw [hpoly, map_one, mul_one]

/-- Original Snyder realization (`P₁ = 1, P₂ = 1`) satisfies `IsSnyderAlgebra`. -/
theorem snyderX_original_isSnyderAlgebra {x p : Fin 4 → A} (h : IsMinkowskiHeisenberg x p)
    (β : ℝ) :
    IsSnyderAlgebra β (snyderX β x p 1 1) (lorentzAlgGen x p) := by
  have hJac : (1 + 2 * (1 : Polynomial ℂ) * Polynomial.derivative 1) =
      ((1 : Polynomial ℂ) - 2 * Polynomial.X * Polynomial.derivative 1) * 1 := by
    simp
  have hS := snyderX_isSnyderAlgebra h β 1 1 hJac
  simpa only [map_one] using hS

/-- Non-constant polynomial benchmark solution to the Snyder Jacobi condition
`1 + 2 P₁ P₁' = (P₁ - 2 X P₁') P₂` with quadratic `P₁` and linear `P₂`. -/
theorem snyder_poly_nontrivial_solution :
    let P₁ : Polynomial ℂ :=
      1 - Polynomial.C (9 / 32) * Polynomial.X - Polynomial.C (27 / 4096) * Polynomial.X ^ 2
    let P₂ : Polynomial ℂ := Polynomial.C (7 / 16) + Polynomial.C (9 / 1024) * Polynomial.X
    (1 + 2 * P₁ * Polynomial.derivative P₁) =
      (P₁ - 2 * Polynomial.X * Polynomial.derivative P₁) * P₂ := by
  intro P₁ P₂
  have hd : Polynomial.derivative P₁ =
      -Polynomial.C (9 / 32) - Polynomial.C (27 / 2048) * Polynomial.X := by
    simp only [P₁, Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_one, Polynomial.derivative_C, Polynomial.derivative_X,
      Polynomial.derivative_X_pow]
    norm_num
    rw [← mul_assoc, ← Polynomial.C_mul]
    norm_num
  rw [hd]
  dsimp only [P₁, P₂]
  set X : Polynomial ℂ := Polynomial.X
  have hL : 1 + 2 * (1 - Polynomial.C (9 / 32) * X - Polynomial.C (27 / 4096) * X ^ 2) *
      (-Polynomial.C (9 / 32) - Polynomial.C (27 / 2048) * X) =
      Polynomial.C (7 / 16) + Polynomial.C (135 / 1024) * X +
        Polynomial.C (729 / 65536) * X ^ 2 + Polynomial.C (729 / 4194304) * X ^ 3 := by
    have h1 : 1 + 2 * (1 - Polynomial.C (9 / 32) * X - Polynomial.C (27 / 4096) * X ^ 2) *
        (-Polynomial.C (9 / 32) - Polynomial.C (27 / 2048) * X) =
        (Polynomial.C 1 - Polynomial.C 2 * Polynomial.C (9 / 32)) +
        (Polynomial.C 2 * Polynomial.C (9 / 32) * Polynomial.C (9 / 32) -
          Polynomial.C 2 * Polynomial.C (27 / 2048)) * X +
        (Polynomial.C 2 * Polynomial.C (9 / 32) * Polynomial.C (27 / 2048) +
          Polynomial.C 2 * Polynomial.C (27 / 4096) * Polynomial.C (9 / 32)) * X ^ 2 +
        (Polynomial.C 2 * Polynomial.C (27 / 4096) * Polynomial.C (27 / 2048)) * X ^ 3 := by
      simp only [Polynomial.C_1, Polynomial.C_ofNat]
      ring
    rw [h1]
    simp only [← Polynomial.C_mul, ← Polynomial.C_add, ← Polynomial.C_sub]
    norm_num
  have hR : ((1 - Polynomial.C (9 / 32) * X - Polynomial.C (27 / 4096) * X ^ 2) -
      2 * X * (-Polynomial.C (9 / 32) - Polynomial.C (27 / 2048) * X)) *
      (Polynomial.C (7 / 16) + Polynomial.C (9 / 1024) * X) =
      Polynomial.C (7 / 16) + Polynomial.C (135 / 1024) * X +
        Polynomial.C (729 / 65536) * X ^ 2 + Polynomial.C (729 / 4194304) * X ^ 3 := by
    have h2 : ((1 - Polynomial.C (9 / 32) * X - Polynomial.C (27 / 4096) * X ^ 2) -
        2 * X * (-Polynomial.C (9 / 32) - Polynomial.C (27 / 2048) * X)) *
        (Polynomial.C (7 / 16) + Polynomial.C (9 / 1024) * X) =
        Polynomial.C (7 / 16) +
        (Polynomial.C (9 / 1024) + Polynomial.C (9 / 32) * Polynomial.C (7 / 16)) * X +
        (Polynomial.C (9 / 32) * Polynomial.C (9 / 1024) +
          Polynomial.C (81 / 4096) * Polynomial.C (7 / 16)) * X ^ 2 +
        (Polynomial.C (81 / 4096) * Polynomial.C (9 / 1024)) * X ^ 3 := by
      have h3 : (1 : Polynomial ℂ) - Polynomial.C (9 / 32) * X - Polynomial.C (27 / 4096) * X ^ 2 -
          2 * X * (-Polynomial.C (9 / 32) - Polynomial.C (27 / 2048) * X) =
          1 + Polynomial.C (9 / 32) * X + Polynomial.C (81 / 4096) * X ^ 2 := by
        have h4 : (2 * Polynomial.C (27 / 2048) - Polynomial.C (27 / 4096) : Polynomial ℂ) =
            Polynomial.C (81 / 4096) := by
          simp only [← Polynomial.C_ofNat, ← Polynomial.C_mul, ← Polynomial.C_sub]
          norm_num
        have h5 : (2 * Polynomial.C (9 / 32) - Polynomial.C (9 / 32) : Polynomial ℂ) =
            Polynomial.C (9 / 32) := by
          simp only [← Polynomial.C_ofNat, ← Polynomial.C_mul, ← Polynomial.C_sub]
          norm_num
        linear_combination X * h5 + X ^ 2 * h4
      rw [h3]
      ring
    rw [h2]
    simp only [← Polynomial.C_mul, ← Polynomial.C_add]
    norm_num
  exact hL.trans hR.symm

end SnyderModel

section GeneralizedTSRDefs

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- Noncommutative TSR momentum `p̂_μ = p_μ - (α / β) x̂_μ`. -/
def tsrMomentum (α β : ℝ) (p xHat : Fin 4 → A) (μ : Fin 4) : A :=
  p μ - ((α / β : ℝ) : ℂ) • xHat μ

/-- Definitional unfolding of `tsrMomentum`. -/
theorem tsrMomentum_def (α β : ℝ) (p xHat : Fin 4 → A) (μ : Fin 4) :
    tsrMomentum α β p xHat μ = p μ - ((α / β : ℝ) : ℂ) • xHat μ :=
  rfl

/-- Quadratic operator tensor `α² x̂_μ x̂_ν + β² p̂_μ p̂_ν + α β x̂_μ p̂_ν + α β p̂_μ x̂_ν`. -/
def tsrQuadTerm (α β : ℝ) (xHat pHat : Fin 4 → A) (μ ν : Fin 4) : A :=
  ((α ^ 2 : ℝ) : ℂ) • (xHat μ * xHat ν) +
    ((β ^ 2 : ℝ) : ℂ) • (pHat μ * pHat ν) +
    ((α * β : ℝ) : ℂ) • (xHat μ * pHat ν) +
    ((α * β : ℝ) : ℂ) • (pHat μ * xHat ν)

/-- Definitional unfolding of `tsrQuadTerm`. -/
theorem tsrQuadTerm_def (α β : ℝ) (xHat pHat : Fin 4 → A) (μ ν : Fin 4) :
    tsrQuadTerm α β xHat pHat μ ν =
      ((α ^ 2 : ℝ) : ℂ) • (xHat μ * xHat ν) +
        ((β ^ 2 : ℝ) : ℂ) • (pHat μ * pHat ν) +
        ((α * β : ℝ) : ℂ) • (xHat μ * pHat ν) +
        ((α * β : ℝ) : ℂ) • (pHat μ * xHat ν) :=
  rfl

/-- Lorentz-invariant TSR argument `α² x̂² + β² p̂² + α β x̂ · p̂ + α β p̂ · x̂`. -/
def tsrInvOp (α β : ℝ) (xHat pHat : Fin 4 → A) : A :=
  ((α ^ 2 : ℝ) : ℂ) • minkowskiAlgSq xHat +
    ((β ^ 2 : ℝ) : ℂ) • minkowskiAlgSq pHat +
    ((α * β : ℝ) : ℂ) • minkowskiAlgDot xHat pHat +
    ((α * β : ℝ) : ℂ) • minkowskiAlgDot pHat xHat

/-- Definitional unfolding of `tsrInvOp`. -/
theorem tsrInvOp_def (α β : ℝ) (xHat pHat : Fin 4 → A) :
    tsrInvOp α β xHat pHat =
      ((α ^ 2 : ℝ) : ℂ) • minkowskiAlgSq xHat +
        ((β ^ 2 : ℝ) : ℂ) • minkowskiAlgSq pHat +
        ((α * β : ℝ) : ℂ) • minkowskiAlgDot xHat pHat +
        ((α * β : ℝ) : ℂ) • minkowskiAlgDot pHat xHat :=
  rfl

/-- Generalized TSR commutation relations for `(x̂, p̂, M)` with structure operators `φ₁, φ₂`. -/
def IsGeneralizedTSRRelations (α β : ℝ) (xHat pHat : Fin 4 → A) (M : Fin 4 → Fin 4 → A)
    (φ₁ φ₂ : A) : Prop :=
  (∀ μ ν, ⁅xHat μ, xHat ν⁆ = (Complex.I * (β ^ 2 : ℝ)) • M μ ν) ∧
  (∀ μ ν, ⁅pHat μ, pHat ν⁆ = (Complex.I * (α ^ 2 : ℝ)) • M μ ν) ∧
  IsLorentzVector M xHat ∧
  IsLorentzVector M pHat ∧
  IsLorentzAlgebra M ∧
  (∀ μ ν, ⁅xHat μ, pHat ν⁆ =
    Complex.I • ((minkowskiMetric μ ν : ℂ) • φ₁ +
      tsrQuadTerm α β xHat pHat μ ν * φ₂ - ((α * β : ℝ) : ℂ) • M μ ν))

/-- Definitional unfolding of `IsGeneralizedTSRRelations`. -/
theorem isGeneralizedTSRRelations_def (α β : ℝ) (xHat pHat : Fin 4 → A)
    (M : Fin 4 → Fin 4 → A) (φ₁ φ₂ : A) :
    IsGeneralizedTSRRelations α β xHat pHat M φ₁ φ₂ ↔
      (∀ μ ν, ⁅xHat μ, xHat ν⁆ = (Complex.I * (β ^ 2 : ℝ)) • M μ ν) ∧
      (∀ μ ν, ⁅pHat μ, pHat ν⁆ = (Complex.I * (α ^ 2 : ℝ)) • M μ ν) ∧
      IsLorentzVector M xHat ∧
      IsLorentzVector M pHat ∧
      IsLorentzAlgebra M ∧
      (∀ μ ν, ⁅xHat μ, pHat ν⁆ =
        Complex.I • ((minkowskiMetric μ ν : ℂ) • φ₁ +
          tsrQuadTerm α β xHat pHat μ ν * φ₂ - ((α * β : ℝ) : ℂ) • M μ ν)) :=
  Iff.rfl

/-- Polynomial generalized TSR algebra where
`φᵢ = Pᵢ(α² x̂² + β² p̂² + α β x̂ · p̂ + α β p̂ · x̂)`. -/
def IsPolyTSRAlgebra (α β : ℝ) (xHat pHat : Fin 4 → A) (M : Fin 4 → Fin 4 → A)
    (P₁ P₂ : Polynomial ℂ) : Prop :=
  let u := tsrInvOp α β xHat pHat
  IsGeneralizedTSRRelations α β xHat pHat M (Polynomial.aeval u P₁) (Polynomial.aeval u P₂)

/-- Definitional unfolding of `IsPolyTSRAlgebra`. -/
theorem isPolyTSRAlgebra_def (α β : ℝ) (xHat pHat : Fin 4 → A) (M : Fin 4 → Fin 4 → A)
    (P₁ P₂ : Polynomial ℂ) :
    IsPolyTSRAlgebra α β xHat pHat M P₁ P₂ ↔
      IsGeneralizedTSRRelations α β xHat pHat M
        (Polynomial.aeval (tsrInvOp α β xHat pHat) P₁)
        (Polynomial.aeval (tsrInvOp α β xHat pHat) P₂) :=
  Iff.rfl

end GeneralizedTSRDefs

end Papers.arxiv_2407_10616

end
