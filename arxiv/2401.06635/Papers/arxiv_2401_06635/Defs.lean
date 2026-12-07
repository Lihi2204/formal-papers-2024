module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arieh Iserles, Karolina Kropielnicka, "An
   elementary approach to splittings of unbounded operators", arXiv:2401.06635v1,
   https://arxiv.org/abs/2401.06635v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.LogarithmicNorm
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.Generator.Basic

import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.Semigroups.Identity

/-!
# Exponential Operator Splittings and Error Operators

Definitions and elementary algebraic properties of the Lie--Trotter, palindromic Lie--Trotter,
and Strang splitting operators and their error operators for strongly continuous semigroups on a
real Banach or Hilbert space, together with bounded-operator exponential counterparts and
regularity assumptions for unbounded generator commutators.

## Main declarations

* `Papers.arxiv_2401_06635.lieTrotterOp`,
  `Papers.arxiv_2401_06635.palindromicLieTrotterOp`,
  `Papers.arxiv_2401_06635.strangOp`: the three splitting propagators
  `Y_LT(A, B; t) = e^{tA} e^{tB}`, `Y_PLT(A, B; t) = (1 / 2)(e^{tA} e^{tB} + e^{tB} e^{tA})`, and
  `Y_S(A, B; t) = e^{(t/2)A} e^{tB} e^{(t/2)A}` for strongly continuous semigroups.
* `Papers.arxiv_2401_06635.lieTrotterError`,
  `Papers.arxiv_2401_06635.palindromicLieTrotterError`,
  `Papers.arxiv_2401_06635.strangError`: the splitting error operators
  `Y_*(A, B; t) - e^{t(A+B)}`.
* `Papers.arxiv_2401_06635.boundedLieTrotterOp`,
  `Papers.arxiv_2401_06635.boundedPalindromicLieTrotterOp`,
  `Papers.arxiv_2401_06635.boundedStrangOp` and their error counterparts for bounded operators.
* `Papers.arxiv_2401_06635.pmapApply`, `Papers.arxiv_2401_06635.ContinuousAlongOn`: totalized
  evaluation of partial linear maps on cores and continuity along parameterized curves.
* `Papers.arxiv_2401_06635.IsGeneratorSumOn`, `Papers.arxiv_2401_06635.IsCommutatorOn`,
  `Papers.arxiv_2401_06635.IsBoundedCommutatorOn`: generator additivity `C = A + B` and
  (possibly unbounded or bounded) commutator representations `[A, B]` on a common core.

## Source correspondence

* `Paper1.tex` (`arXiv:2401.06635v1`, Section 1, and Section 2.3 lines 318--321).
-/

public section

noncomputable section

open TauCeti.Semigroups NormedSpace

namespace Papers.arxiv_2401_06635

/-! ### 1. Semigroup Splitting Operators and Errors -/

section SemigroupSplittings

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The Lie--Trotter splitting operator `Y_LT(A, B; t) = e^{tA} e^{tB}` for strongly continuous
semigroups `S_A` and `S_B` at step size `t : ℝ`. -/
@[expose] def lieTrotterOp (S_A S_B : StronglyContinuousSemigroup X) (t : ℝ) : X →L[ℝ] X :=
  (S_A.realOperator t).comp (S_B.realOperator t)

/-- Unfolding of `lieTrotterOp`. -/
theorem lieTrotterOp_def (S_A S_B : StronglyContinuousSemigroup X) (t : ℝ) :
    lieTrotterOp S_A S_B t = (S_A.realOperator t).comp (S_B.realOperator t) := rfl

/-- Pointwise evaluation of `lieTrotterOp`. -/
@[simp, grind =]
theorem lieTrotterOp_apply (S_A S_B : StronglyContinuousSemigroup X) (t : ℝ) (x : X) :
    lieTrotterOp S_A S_B t x = S_A.realOperator t (S_B.realOperator t x) := rfl

/-- At `t = 0`, `lieTrotterOp` is the identity operator. -/
@[simp, grind =]
theorem lieTrotterOp_zero (S_A S_B : StronglyContinuousSemigroup X) :
    lieTrotterOp S_A S_B 0 = ContinuousLinearMap.id ℝ X := by
  ext x; simp

/-- The palindromic Lie--Trotter splitting operator
`Y_PLT(A, B; t) = (1 / 2) (e^{tA} e^{tB} + e^{tB} e^{tA})`. -/
@[expose] def palindromicLieTrotterOp (S_A S_B : StronglyContinuousSemigroup X) (t : ℝ) :
    X →L[ℝ] X :=
  (1 / 2 : ℝ) • (lieTrotterOp S_A S_B t + lieTrotterOp S_B S_A t)

/-- Unfolding of `palindromicLieTrotterOp`. -/
theorem palindromicLieTrotterOp_def (S_A S_B : StronglyContinuousSemigroup X) (t : ℝ) :
    palindromicLieTrotterOp S_A S_B t =
      (1 / 2 : ℝ) • (lieTrotterOp S_A S_B t + lieTrotterOp S_B S_A t) := rfl

/-- Pointwise evaluation of `palindromicLieTrotterOp`. -/
@[simp, grind =]
theorem palindromicLieTrotterOp_apply (S_A S_B : StronglyContinuousSemigroup X) (t : ℝ) (x : X) :
    palindromicLieTrotterOp S_A S_B t x =
      (1 / 2 : ℝ) • (S_A.realOperator t (S_B.realOperator t x) +
        S_B.realOperator t (S_A.realOperator t x)) := rfl

/-- At `t = 0`, `palindromicLieTrotterOp` is the identity operator. -/
@[simp, grind =]
theorem palindromicLieTrotterOp_zero (S_A S_B : StronglyContinuousSemigroup X) :
    palindromicLieTrotterOp S_A S_B 0 = ContinuousLinearMap.id ℝ X := by
  ext x
  simp only [palindromicLieTrotterOp_apply, StronglyContinuousSemigroup.realOperator_zero_apply,
    ContinuousLinearMap.id_apply, ← two_smul ℝ x, smul_smul]
  norm_num

/-- Palindromy: swapping `S_A` and `S_B` leaves `palindromicLieTrotterOp` unchanged. -/
theorem palindromicLieTrotterOp_comm (S_A S_B : StronglyContinuousSemigroup X) (t : ℝ) :
    palindromicLieTrotterOp S_A S_B t = palindromicLieTrotterOp S_B S_A t := by
  rw [palindromicLieTrotterOp_def, palindromicLieTrotterOp_def, add_comm]

/-- The Strang splitting operator `Y_S(A, B; t) = e^{(t/2)A} e^{tB} e^{(t/2)A}`. -/
@[expose] def strangOp (S_A S_B : StronglyContinuousSemigroup X) (t : ℝ) : X →L[ℝ] X :=
  (S_A.realOperator (t / 2)).comp ((S_B.realOperator t).comp (S_A.realOperator (t / 2)))

/-- Unfolding of `strangOp`. -/
theorem strangOp_def (S_A S_B : StronglyContinuousSemigroup X) (t : ℝ) :
    strangOp S_A S_B t =
      (S_A.realOperator (t / 2)).comp ((S_B.realOperator t).comp (S_A.realOperator (t / 2))) := rfl

/-- Pointwise evaluation of `strangOp`. -/
@[simp, grind =]
theorem strangOp_apply (S_A S_B : StronglyContinuousSemigroup X) (t : ℝ) (x : X) :
    strangOp S_A S_B t x =
      S_A.realOperator (t / 2) (S_B.realOperator t (S_A.realOperator (t / 2) x)) := rfl

/-- At `t = 0`, `strangOp` is the identity operator. -/
@[simp, grind =]
theorem strangOp_zero (S_A S_B : StronglyContinuousSemigroup X) :
    strangOp S_A S_B 0 = ContinuousLinearMap.id ℝ X := by
  ext x; simp

/-- Decomposition of Strang's splitting as the composition of two half-step Lie--Trotter
splittings: `Y_S(A, B; t) = Y_LT(A, B; t / 2) ∘ Y_LT(B, A; t / 2)` for `0 ≤ t`. -/
theorem strangOp_eq_comp_lieTrotterOp (S_A S_B : StronglyContinuousSemigroup X) {t : ℝ}
    (ht : 0 ≤ t) :
    strangOp S_A S_B t = (lieTrotterOp S_A S_B (t / 2)).comp (lieTrotterOp S_B S_A (t / 2)) := by
  ext x
  have ht2 : 0 ≤ t / 2 := by positivity
  simp only [strangOp_apply, ContinuousLinearMap.comp_apply, lieTrotterOp_apply]
  rw [← S_B.realOperator_add_apply (t / 2) (t / 2) ht2 ht2, add_halves]

/-- The Lie--Trotter splitting error `E_LT(A, B; t) = Y_LT(A, B; t) - e^{t(A+B)}`. -/
@[expose] def lieTrotterError (S_A S_B S_C : StronglyContinuousSemigroup X) (t : ℝ) :
    X →L[ℝ] X :=
  lieTrotterOp S_A S_B t - S_C.realOperator t

/-- Unfolding of `lieTrotterError`. -/
theorem lieTrotterError_def (S_A S_B S_C : StronglyContinuousSemigroup X) (t : ℝ) :
    lieTrotterError S_A S_B S_C t = lieTrotterOp S_A S_B t - S_C.realOperator t := rfl

/-- Pointwise evaluation of `lieTrotterError`. -/
@[simp, grind =]
theorem lieTrotterError_apply (S_A S_B S_C : StronglyContinuousSemigroup X) (t : ℝ) (x : X) :
    lieTrotterError S_A S_B S_C t x =
      S_A.realOperator t (S_B.realOperator t x) - S_C.realOperator t x := rfl

/-- The palindromic Lie--Trotter splitting error
`E_PLT(A, B; t) = Y_PLT(A, B; t) - e^{t(A+B)}`. -/
@[expose] def palindromicLieTrotterError (S_A S_B S_C : StronglyContinuousSemigroup X) (t : ℝ) :
    X →L[ℝ] X :=
  palindromicLieTrotterOp S_A S_B t - S_C.realOperator t

/-- Unfolding of `palindromicLieTrotterError`. -/
theorem palindromicLieTrotterError_def (S_A S_B S_C : StronglyContinuousSemigroup X) (t : ℝ) :
    palindromicLieTrotterError S_A S_B S_C t =
      palindromicLieTrotterOp S_A S_B t - S_C.realOperator t := rfl

/-- Pointwise evaluation of `palindromicLieTrotterError`. -/
@[simp, grind =]
theorem palindromicLieTrotterError_apply (S_A S_B S_C : StronglyContinuousSemigroup X)
    (t : ℝ) (x : X) :
    palindromicLieTrotterError S_A S_B S_C t x =
      (1 / 2 : ℝ) • (S_A.realOperator t (S_B.realOperator t x) +
        S_B.realOperator t (S_A.realOperator t x)) - S_C.realOperator t x := rfl

/-- Arithmetic-mean decomposition `E_PLT(A, B; t) = (1 / 2) (E_LT(A, B; t) + E_LT(B, A; t))`. -/
theorem palindromicLieTrotterError_eq_midpoint (S_A S_B S_C : StronglyContinuousSemigroup X)
    (t : ℝ) :
    palindromicLieTrotterError S_A S_B S_C t =
      (1 / 2 : ℝ) • (lieTrotterError S_A S_B S_C t + lieTrotterError S_B S_A S_C t) := by
  ext x
  simp only [palindromicLieTrotterError_apply, smul_apply, add_apply, lieTrotterError_apply]
  module

/-- The Strang splitting error `E_S(A, B; t) = Y_S(A, B; t) - e^{t(A+B)}`. -/
@[expose] def strangError (S_A S_B S_C : StronglyContinuousSemigroup X) (t : ℝ) : X →L[ℝ] X :=
  strangOp S_A S_B t - S_C.realOperator t

/-- Unfolding of `strangError`. -/
theorem strangError_def (S_A S_B S_C : StronglyContinuousSemigroup X) (t : ℝ) :
    strangError S_A S_B S_C t = strangOp S_A S_B t - S_C.realOperator t := rfl

/-- Pointwise evaluation of `strangError`. -/
@[simp, grind =]
theorem strangError_apply (S_A S_B S_C : StronglyContinuousSemigroup X) (t : ℝ) (x : X) :
    strangError S_A S_B S_C t x =
      S_A.realOperator (t / 2) (S_B.realOperator t (S_A.realOperator (t / 2) x)) -
        S_C.realOperator t x := rfl

/-- Product expansion of `E_S(A, B; t)` in terms of `E_LT(A, B; t / 2)` and `E_LT(B, A; t / 2)`
for `0 ≤ t`. -/
theorem strangError_eq_sum_lieTrotterError (S_A S_B S_C : StronglyContinuousSemigroup X)
    {t : ℝ} (ht : 0 ≤ t) :
    strangError S_A S_B S_C t =
      (lieTrotterError S_A S_B S_C (t / 2)).comp (S_C.realOperator (t / 2)) +
        (S_C.realOperator (t / 2)).comp (lieTrotterError S_B S_A S_C (t / 2)) +
        (lieTrotterError S_A S_B S_C (t / 2)).comp (lieTrotterError S_B S_A S_C (t / 2)) := by
  ext x
  have ht2 : 0 ≤ t / 2 := by positivity
  simp only [strangError_def, strangOp_eq_comp_lieTrotterOp S_A S_B ht,
    sub_apply, add_apply, ContinuousLinearMap.comp_apply, lieTrotterError_def, map_sub]
  rw [← S_C.realOperator_add_apply (t / 2) (t / 2) ht2 ht2 x, add_halves]
  abel

/-- If `S_A` and `S_B` commute and `S_C(t) = S_A(t) S_B(t)` for `0 ≤ t`, then all three splitting
errors vanish identically at every `0 ≤ t`. -/
theorem splittingErrors_eq_zero_of_commute (S_A S_B S_C : StronglyContinuousSemigroup X)
    (hcomm : ∀ (s t : ℝ), 0 ≤ s → 0 ≤ t → ∀ x : X,
      S_A.realOperator s (S_B.realOperator t x) = S_B.realOperator t (S_A.realOperator s x))
    (hprod : ∀ (t : ℝ), 0 ≤ t → ∀ x : X,
      S_C.realOperator t x = S_A.realOperator t (S_B.realOperator t x))
    {t : ℝ} (ht : 0 ≤ t) :
    lieTrotterError S_A S_B S_C t = 0 ∧
      palindromicLieTrotterError S_A S_B S_C t = 0 ∧
      strangError S_A S_B S_C t = 0 := by
  have ht2 : 0 ≤ t / 2 := by positivity
  have hLT : lieTrotterError S_A S_B S_C t = 0 := by
    ext x
    simp only [lieTrotterError_apply, zero_apply, sub_eq_zero]
    exact (hprod t ht x).symm
  have hLT_rev : lieTrotterError S_B S_A S_C t = 0 := by
    ext x
    simp only [lieTrotterError_apply, zero_apply, sub_eq_zero]
    rw [← hcomm t t ht ht x, hprod t ht x]
  refine ⟨hLT, ?_, ?_⟩
  · rw [palindromicLieTrotterError_eq_midpoint, hLT, hLT_rev, add_zero, smul_zero]
  · ext x
    simp only [strangError_apply, zero_apply, sub_eq_zero]
    rw [hcomm (t / 2) t ht2 ht,
      ← S_A.realOperator_add_apply (t / 2) (t / 2) ht2 ht2, add_halves, hprod t ht x]
    exact (hcomm t t ht ht x).symm

end SemigroupSplittings

/-! ### 2. Bounded-Operator Commutators and Exponential Splittings -/

section BoundedSplittings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The operator commutator `[A, B] = A B - B A` of two bounded operators. -/
@[expose] def commutatorOp (A B : E →L[ℝ] E) : E →L[ℝ] E :=
  A.comp B - B.comp A

/-- Unfolding of `commutatorOp`. -/
theorem commutatorOp_def (A B : E →L[ℝ] E) :
    commutatorOp A B = A.comp B - B.comp A := rfl

/-- Pointwise evaluation of `commutatorOp`. -/
@[simp, grind =]
theorem commutatorOp_apply (A B : E →L[ℝ] E) (x : E) :
    commutatorOp A B x = A (B x) - B (A x) := rfl

/-- Antisymmetry `[B, A] = -[A, B]`. -/
theorem commutatorOp_antisymm (A B : E →L[ℝ] E) :
    commutatorOp B A = -commutatorOp A B := by
  ext x; simp [commutatorOp_apply]

/-- Bounded-operator Lie--Trotter splitting `exp(t A) exp(t B)`. -/
@[expose] def boundedLieTrotterOp (A B : E →L[ℝ] E) (t : ℝ) : E →L[ℝ] E :=
  (exp (t • A)).comp (exp (t • B))

/-- Pointwise evaluation of `boundedLieTrotterOp`. -/
@[simp, grind =]
theorem boundedLieTrotterOp_apply (A B : E →L[ℝ] E) (t : ℝ) (x : E) :
    boundedLieTrotterOp A B t x = exp (t • A) (exp (t • B) x) := rfl

/-- Bounded-operator palindromic Lie--Trotter splitting
`(1 / 2) (exp(t A) exp(t B) + exp(t B) exp(t A))`. -/
@[expose] def boundedPalindromicLieTrotterOp (A B : E →L[ℝ] E) (t : ℝ) : E →L[ℝ] E :=
  (1 / 2 : ℝ) • (boundedLieTrotterOp A B t + boundedLieTrotterOp B A t)

/-- Pointwise evaluation of `boundedPalindromicLieTrotterOp`. -/
@[simp, grind =]
theorem boundedPalindromicLieTrotterOp_apply (A B : E →L[ℝ] E) (t : ℝ) (x : E) :
    boundedPalindromicLieTrotterOp A B t x =
      (1 / 2 : ℝ) • (exp (t • A) (exp (t • B) x) + exp (t • B) (exp (t • A) x)) := rfl

/-- Bounded-operator Strang splitting `exp((t/2) A) exp(t B) exp((t/2) A)`. -/
@[expose] def boundedStrangOp (A B : E →L[ℝ] E) (t : ℝ) : E →L[ℝ] E :=
  (exp ((t / 2) • A)).comp ((exp (t • B)).comp (exp ((t / 2) • A)))

/-- Pointwise evaluation of `boundedStrangOp`. -/
@[simp, grind =]
theorem boundedStrangOp_apply (A B : E →L[ℝ] E) (t : ℝ) (x : E) :
    boundedStrangOp A B t x = exp ((t / 2) • A) (exp (t • B) (exp ((t / 2) • A) x)) := rfl

/-- Bounded-operator Lie--Trotter error `exp(t A) exp(t B) - exp(t (A + B))`. -/
@[expose] def boundedLieTrotterError (A B : E →L[ℝ] E) (t : ℝ) : E →L[ℝ] E :=
  boundedLieTrotterOp A B t - exp (t • (A + B))

/-- Pointwise evaluation of `boundedLieTrotterError`. -/
@[simp, grind =]
theorem boundedLieTrotterError_apply (A B : E →L[ℝ] E) (t : ℝ) (x : E) :
    boundedLieTrotterError A B t x = exp (t • A) (exp (t • B) x) - exp (t • (A + B)) x := rfl

/-- Bounded-operator palindromic Lie--Trotter error. -/
@[expose] def boundedPalindromicLieTrotterError (A B : E →L[ℝ] E) (t : ℝ) : E →L[ℝ] E :=
  boundedPalindromicLieTrotterOp A B t - exp (t • (A + B))

/-- Pointwise evaluation of `boundedPalindromicLieTrotterError`. -/
@[simp, grind =]
theorem boundedPalindromicLieTrotterError_apply (A B : E →L[ℝ] E) (t : ℝ) (x : E) :
    boundedPalindromicLieTrotterError A B t x =
      (1 / 2 : ℝ) • (exp (t • A) (exp (t • B) x) + exp (t • B) (exp (t • A) x)) -
        exp (t • (A + B)) x := rfl

/-- Bounded-operator Strang splitting error. -/
@[expose] def boundedStrangError (A B : E →L[ℝ] E) (t : ℝ) : E →L[ℝ] E :=
  boundedStrangOp A B t - exp (t • (A + B))

/-- Pointwise evaluation of `boundedStrangError`. -/
@[simp, grind =]
theorem boundedStrangError_apply (A B : E →L[ℝ] E) (t : ℝ) (x : E) :
    boundedStrangError A B t x =
      exp ((t / 2) • A) (exp (t • B) (exp ((t / 2) • A) x)) - exp (t • (A + B)) x := rfl

section CompleteBounded

variable [CompleteSpace E]

/-- For `0 ≤ t`, `boundedLieTrotterOp A B t` agrees with
`lieTrotterOp (ofBounded A) (ofBounded B) t`. -/
theorem boundedLieTrotterOp_eq_ofBounded (A B : E →L[ℝ] E) {t : ℝ} (ht : 0 ≤ t) :
    boundedLieTrotterOp A B t =
      lieTrotterOp (StronglyContinuousSemigroup.ofBounded A)
        (StronglyContinuousSemigroup.ofBounded B) t := by
  ext x
  simp [boundedLieTrotterOp_apply, lieTrotterOp_apply,
    StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg, ht]

/-- For `0 ≤ t`, `boundedLieTrotterError A B t` agrees with
`lieTrotterError (ofBounded A) (ofBounded B) (ofBounded (A + B)) t`. -/
theorem boundedLieTrotterError_eq_ofBounded (A B : E →L[ℝ] E) {t : ℝ} (ht : 0 ≤ t) :
    boundedLieTrotterError A B t =
      lieTrotterError (StronglyContinuousSemigroup.ofBounded A)
        (StronglyContinuousSemigroup.ofBounded B)
        (StronglyContinuousSemigroup.ofBounded (A + B)) t := by
  ext x
  simp [boundedLieTrotterError_apply, lieTrotterError_apply,
    StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg, ht]

/-- For `0 ≤ t`, `boundedPalindromicLieTrotterError A B t` agrees with
`palindromicLieTrotterError (ofBounded A) (ofBounded B) (ofBounded (A + B)) t`. -/
theorem boundedPalindromicLieTrotterError_eq_ofBounded (A B : E →L[ℝ] E) {t : ℝ} (ht : 0 ≤ t) :
    boundedPalindromicLieTrotterError A B t =
      palindromicLieTrotterError (StronglyContinuousSemigroup.ofBounded A)
        (StronglyContinuousSemigroup.ofBounded B)
        (StronglyContinuousSemigroup.ofBounded (A + B)) t := by
  ext x
  simp [boundedPalindromicLieTrotterError_apply, palindromicLieTrotterError_apply,
    StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg, ht]

/-- For `0 ≤ t`, `boundedStrangError A B t` agrees with
`strangError (ofBounded A) (ofBounded B) (ofBounded (A + B)) t`. -/
theorem boundedStrangError_eq_ofBounded (A B : E →L[ℝ] E) {t : ℝ} (ht : 0 ≤ t) :
    boundedStrangError A B t =
      strangError (StronglyContinuousSemigroup.ofBounded A)
        (StronglyContinuousSemigroup.ofBounded B)
        (StronglyContinuousSemigroup.ofBounded (A + B)) t := by
  ext x
  have ht2 : 0 ≤ t / 2 := by positivity
  simp [boundedStrangError_apply, strangError_apply,
    StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg, ht, ht2]

end CompleteBounded

end BoundedSplittings

/-! ### 3. Unbounded Generator Additivity and Commutator Representations -/

section UnboundedRegularity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Application of a partial linear map `Q : X →ₗ.[ℝ] X` to `x : X`, taking `0` outside `Q.domain`.
Theorems using `pmapApply` ensure every evaluated trajectory point lies in a core `D ⊆ Q.domain`,
so the fallback value `0` is never reached on the integration domain. -/
@[expose] def pmapApply (Q : X →ₗ.[ℝ] X) (x : X) : X := by
  classical exact if hx : x ∈ Q.domain then Q ⟨x, hx⟩ else 0

/-- Simplification of `pmapApply` on `Q.domain`. -/
@[simp, grind =]
theorem pmapApply_of_mem {Q : X →ₗ.[ℝ] X} {x : X} (hx : x ∈ Q.domain) :
    pmapApply Q x = Q ⟨x, hx⟩ := by
  classical
  simp [pmapApply, hx]

/-- Simplification of `pmapApply` for a bounded linear operator lifted to `⊤`. -/
@[simp, grind =]
theorem pmapApply_toPMap_top (Q : X →L[ℝ] X) (x : X) :
    pmapApply (Q.toLinearMap.toPMap ⊤) x = Q x := by
  rw [pmapApply_of_mem trivial]
  rfl

/-- Negation commutes with `pmapApply`. -/
theorem pmapApply_neg (Q : X →ₗ.[ℝ] X) (x : X) :
    pmapApply (-Q) x = -pmapApply Q x := by
  classical
  by_cases hx : x ∈ Q.domain
  · have hx' : x ∈ (-Q).domain := hx
    rw [pmapApply_of_mem hx', pmapApply_of_mem hx]
    rfl
  · simp [pmapApply, hx]

/-- Continuity of a partial linear map `Q : X →ₗ.[ℝ] X` along a curve `γ : α → X` on `s : Set α`,
requiring `γ a ∈ Q.domain` for all `a ∈ s`. -/
def ContinuousAlongOn {α : Type*} [TopologicalSpace α] (Q : X →ₗ.[ℝ] X) (γ : α → X)
    (s : Set α) : Prop :=
  ∃ g : α → X, ContinuousOn g s ∧ ∀ a ∈ s, ∃ ha : γ a ∈ Q.domain, Q ⟨γ a, ha⟩ = g a

/-- Logical unfolding of `ContinuousAlongOn`. -/
theorem continuousAlongOn_iff {α : Type*} [TopologicalSpace α] {Q : X →ₗ.[ℝ] X} {γ : α → X}
    {s : Set α} :
    ContinuousAlongOn Q γ s ↔
      ∃ g : α → X, ContinuousOn g s ∧ ∀ a ∈ s, ∃ ha : γ a ∈ Q.domain, Q ⟨γ a, ha⟩ = g a :=
  Iff.rfl

/-- A bounded continuous linear operator is `ContinuousAlongOn` along any continuous curve. -/
theorem continuousAlongOn_toPMap_top {α : Type*} [TopologicalSpace α] (B : X →L[ℝ] X)
    {γ : α → X} {s : Set α} (hγ : ContinuousOn γ s) :
    ContinuousAlongOn (B.toLinearMap.toPMap ⊤) γ s :=
  ⟨fun a ↦ B (γ a), B.continuous.comp_continuousOn hγ, fun _ _ ↦ ⟨trivial, rfl⟩⟩

/-- Negating a partial linear map preserves `ContinuousAlongOn`. -/
theorem ContinuousAlongOn.neg {α : Type*} [TopologicalSpace α] {Q : X →ₗ.[ℝ] X}
    {γ : α → X} {s : Set α} (h : ContinuousAlongOn Q γ s) :
    ContinuousAlongOn (-Q) γ s := by
  rcases h with ⟨g, hg, hmem⟩
  refine ⟨-g, hg.neg, fun a ha ↦ ?_⟩
  obtain ⟨haQ, hga⟩ := hmem a ha
  exact ⟨haQ, by change -Q ⟨γ a, haQ⟩ = -g a; rw [hga]⟩

/-- `ContinuousAlongOn` is monotone under taking subsets. -/
theorem ContinuousAlongOn.mono {α : Type*} [TopologicalSpace α] {Q : X →ₗ.[ℝ] X}
    {γ : α → X} {s₁ s₂ : Set α} (h : ContinuousAlongOn Q γ s₂) (hs : s₁ ⊆ s₂) :
    ContinuousAlongOn Q γ s₁ := by
  rcases h with ⟨g, hg, hmem⟩
  exact ⟨g, hg.mono hs, fun a ha ↦ hmem a (hs ha)⟩

/-- `pmapApply Q` is continuous along `γ` on `s` whenever `ContinuousAlongOn Q γ s`. -/
theorem ContinuousAlongOn.continuousOn_pmapApply {α : Type*} [TopologicalSpace α]
    {Q : X →ₗ.[ℝ] X} {γ : α → X} {s : Set α} (h : ContinuousAlongOn Q γ s) :
    ContinuousOn (fun a ↦ pmapApply Q (γ a)) s := by
  rcases h with ⟨g, hg, hmem⟩
  refine hg.congr fun a ha ↦ ?_
  obtain ⟨haQ, hga⟩ := hmem a ha
  rw [pmapApply_of_mem haQ, hga]

/-- Composition of `ContinuousAlongOn` with a continuous map. -/
theorem ContinuousAlongOn.comp {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {Q : X →ₗ.[ℝ] X} {γ : α → X} {s : Set α} (h : ContinuousAlongOn Q γ s)
    {f : β → α} {t : Set β} (hf : ContinuousOn f t) (hmaps : Set.MapsTo f t s) :
    ContinuousAlongOn Q (fun b ↦ γ (f b)) t := by
  rcases h with ⟨g, hg, hmem⟩
  exact ⟨g ∘ f, hg.comp hf hmaps, fun b hb ↦ hmem (f b) (hmaps hb)⟩

/-- Every point on `s` lies in `Q.domain` under `ContinuousAlongOn Q γ s`. -/
theorem ContinuousAlongOn.mem_domain {α : Type*} [TopologicalSpace α]
    {Q : X →ₗ.[ℝ] X} {γ : α → X} {s : Set α} (h : ContinuousAlongOn Q γ s)
    {a : α} (ha : a ∈ s) : γ a ∈ Q.domain :=
  (h.choose_spec.2 a ha).choose

/-- Congruence for `ContinuousAlongOn` along curves that agree on `s`. -/
theorem ContinuousAlongOn.congr {α : Type*} [TopologicalSpace α]
    {Q : X →ₗ.[ℝ] X} {γ₁ γ₂ : α → X} {s : Set α}
    (h : ContinuousAlongOn Q γ₁ s) (heq : ∀ a ∈ s, γ₁ a = γ₂ a) :
    ContinuousAlongOn Q γ₂ s := by
  rcases h with ⟨g, hg, hmem⟩
  exact ⟨g, hg, fun a ha ↦ by rw [← heq a ha]; exact hmem a ha⟩

/-- `C` acts as the formal sum `A + B` on a subspace `D ⊆ dom(A) ∩ dom(B) ∩ dom(C)`. -/
def IsGeneratorSumOn (A B C : X →ₗ.[ℝ] X) (D : Submodule ℝ X) : Prop :=
  ∀ x ∈ D, ∃ (hxA : x ∈ A.domain) (hxB : x ∈ B.domain) (hxC : x ∈ C.domain),
    C ⟨x, hxC⟩ = A ⟨x, hxA⟩ + B ⟨x, hxB⟩

/-- Logical unfolding of `IsGeneratorSumOn`. -/
@[simp, grind =]
theorem isGeneratorSumOn_iff {A B C : X →ₗ.[ℝ] X} {D : Submodule ℝ X} :
    IsGeneratorSumOn A B C D ↔
      ∀ x ∈ D, ∃ (hxA : x ∈ A.domain) (hxB : x ∈ B.domain) (hxC : x ∈ C.domain),
        C ⟨x, hxC⟩ = A ⟨x, hxA⟩ + B ⟨x, hxB⟩ := Iff.rfl

/-- A (possibly unbounded) partial linear operator `Q : X →ₗ.[ℝ] X` represents the commutator
`[A, B]` of unbounded operators `A, B : X →ₗ.[ℝ] X` on a common core `D` when
`D ⊆ dom(A) ∩ dom(B) ∩ dom(Q)`, `B(D) ⊆ dom(A)`, `A(D) ⊆ dom(B)`, and
`A (B x) - B (A x) = Q x` for every `x ∈ D`. -/
def IsCommutatorOn (A B Q : X →ₗ.[ℝ] X) (D : Submodule ℝ X) : Prop :=
  ∀ x ∈ D, ∃ (hxA : x ∈ A.domain) (hxB : x ∈ B.domain)
    (hBA : B ⟨x, hxB⟩ ∈ A.domain) (hAB : A ⟨x, hxA⟩ ∈ B.domain) (hxQ : x ∈ Q.domain),
    A ⟨B ⟨x, hxB⟩, hBA⟩ - B ⟨A ⟨x, hxA⟩, hAB⟩ = Q ⟨x, hxQ⟩

/-- Logical unfolding of `IsCommutatorOn`. -/
@[simp, grind =]
theorem isCommutatorOn_iff {A B Q : X →ₗ.[ℝ] X} {D : Submodule ℝ X} :
    IsCommutatorOn A B Q D ↔
      ∀ x ∈ D, ∃ (hxA : x ∈ A.domain) (hxB : x ∈ B.domain)
        (hBA : B ⟨x, hxB⟩ ∈ A.domain) (hAB : A ⟨x, hxA⟩ ∈ B.domain) (hxQ : x ∈ Q.domain),
        A ⟨B ⟨x, hxB⟩, hBA⟩ - B ⟨A ⟨x, hxA⟩, hAB⟩ = Q ⟨x, hxQ⟩ := Iff.rfl

/-- If `Q` represents `[A, B]` on `D`, then `-Q` represents `[B, A]` on `D`. -/
theorem IsCommutatorOn.symm {A B Q : X →ₗ.[ℝ] X} {D : Submodule ℝ X}
    (hQ : IsCommutatorOn A B Q D) : IsCommutatorOn B A (-Q) D := by
  intro x hx
  obtain ⟨hxA, hxB, hBA, hAB, hxQ, hcomm⟩ := hQ x hx
  refine ⟨hxB, hxA, hAB, hBA, hxQ, ?_⟩
  change B ⟨A ⟨x, hxA⟩, hAB⟩ - A ⟨B ⟨x, hxB⟩, hBA⟩ = -Q ⟨x, hxQ⟩
  rw [← hcomm, neg_sub]

/-- If `Q₁` represents `[A, Q]` on `D`, then `-Q₁` represents `[A, -Q]` on `D`. -/
theorem IsCommutatorOn.neg_right {A Q Q₁ : X →ₗ.[ℝ] X} {D : Submodule ℝ X}
    (hQ : IsCommutatorOn A Q Q₁ D) : IsCommutatorOn A (-Q) (-Q₁) D := by
  intro x hx
  obtain ⟨hxA, hxQ, hQA, hAQ, hxQ₁, hcomm⟩ := hQ x hx
  have hQA' : (-Q) ⟨x, hxQ⟩ ∈ A.domain := by
    change -(Q ⟨x, hxQ⟩) ∈ A.domain
    exact A.domain.neg_mem hQA
  refine ⟨hxA, hxQ, hQA', hAQ, hxQ₁, ?_⟩
  have hmk : (⟨(-Q) ⟨x, hxQ⟩, hQA'⟩ : A.domain) = -⟨Q ⟨x, hxQ⟩, hQA⟩ := Subtype.ext rfl
  change A ⟨(-Q) ⟨x, hxQ⟩, hQA'⟩ - (-Q) ⟨A ⟨x, hxA⟩, hAQ⟩ = -Q₁ ⟨x, hxQ₁⟩
  rw [hmk, A.map_neg]
  change -(A ⟨Q ⟨x, hxQ⟩, hQA⟩) - -(Q ⟨A ⟨x, hxA⟩, hAQ⟩) = -Q₁ ⟨x, hxQ₁⟩
  rw [← hcomm]
  abel

/-- Bounded-operator specialization of `IsCommutatorOn`: a bounded operator `Q : X →L[ℝ] X`
represents `[A, B]` on `D` when `Q.toLinearMap.toPMap ⊤` satisfies `IsCommutatorOn A B _ D`. -/
def IsBoundedCommutatorOn (A B : X →ₗ.[ℝ] X) (Q : X →L[ℝ] X) (D : Submodule ℝ X) : Prop :=
  IsCommutatorOn A B (Q.toLinearMap.toPMap ⊤) D

/-- Logical unfolding of `IsBoundedCommutatorOn`. -/
@[simp, grind =]
theorem isBoundedCommutatorOn_iff {A B : X →ₗ.[ℝ] X} {Q : X →L[ℝ] X} {D : Submodule ℝ X} :
    IsBoundedCommutatorOn A B Q D ↔
      ∀ x ∈ D, ∃ (hxA : x ∈ A.domain) (hxB : x ∈ B.domain)
        (hBA : B ⟨x, hxB⟩ ∈ A.domain) (hAB : A ⟨x, hxA⟩ ∈ B.domain),
        A ⟨B ⟨x, hxB⟩, hBA⟩ - B ⟨A ⟨x, hxA⟩, hAB⟩ = Q x := by
  constructor
  · intro h x hx
    obtain ⟨hxA, hxB, hBA, hAB, _, hcomm⟩ := h x hx
    exact ⟨hxA, hxB, hBA, hAB, hcomm⟩
  · intro h x hx
    obtain ⟨hxA, hxB, hBA, hAB, hcomm⟩ := h x hx
    exact ⟨hxA, hxB, hBA, hAB, trivial, hcomm⟩

/-- If bounded `Q` represents `[A, B]` on `D`, then `-Q` represents `[B, A]` on `D`. -/
theorem IsBoundedCommutatorOn.symm {A B : X →ₗ.[ℝ] X} {Q : X →L[ℝ] X} {D : Submodule ℝ X}
    (hQ : IsBoundedCommutatorOn A B Q D) : IsBoundedCommutatorOn B A (-Q) D := by
  rw [isBoundedCommutatorOn_iff] at hQ ⊢
  intro x hx
  obtain ⟨hxA, hxB, hBA, hAB, hcomm⟩ := hQ x hx
  refine ⟨hxB, hxA, hAB, hBA, ?_⟩
  rw [neg_apply, ← hcomm, neg_sub]

end UnboundedRegularity

end Papers.arxiv_2401_06635

end
