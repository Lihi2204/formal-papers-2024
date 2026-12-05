module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kaygorodov, Farukh Mashurov,
   "Mutations of $\mathfrak{perm}$ algebras", arXiv:2410.10823v1,
   https://arxiv.org/abs/2410.10823. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_10823/README.md.
-/

public import PaperLib.Algebra.NonAssoc.PowerAssociative.Basic
public import PaperLib.Algebra.NonAssociative.Alternative
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Papers.arxiv_2410_10823.Defs

import Mathlib.Data.Multiset.Fold
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Polynomial Identities in Mutations of $\mathfrak{perm}$ Algebras

Polynomial identities of degrees $3$ and $4$ satisfied by $(p,q)$-mutations $P_{p,q}$ of
$\mathfrak{perm}$ algebras and independence of the degree-$3$ identities, corresponding to
Section 3 (Lemmas 6–7, Corollary 8, Proposition 9) and the degree-$4$ identities of Section 5 of
Ivan Kaygorodov and Farukh Mashurov, *Mutations of $\mathfrak{perm}$ algebras*
(`arXiv:2410.10823v1`).

## Main declarations

- `stdId3Left`, `stdId3Right`, `stdId3Left_mutation_eq_zero`, `stdId3Right_mutation_eq_zero`:
  Lemma 6, Eq. (5), and
  Eq. (6).
- `weaklyAssociativePoly`, `dualCyclicAssociativePoly`, `weaklyAssociativePoly_mutation_eq_zero`,
  `associator_add_swap_outer_of_weaklyAssociative`, `isFlexible_of_weaklyAssociative`,
  `instIsFlexibleMutationAlg`, `instIsJordanMutationAlg`, `instIsPowerAssociativeMutationAlg`,
  `dualCyclicAssociativePoly_mutation_eq_zero`: Lemma 7,
  Eq. (7), Eq. (8), noncommutative Jordan, and power-associativity.
- `polyHBar`, `polyIBar`, `polyH`, `polyI`, `polyHBar_mutation_eq_zero`,
  `polyIBar_mutation_eq_zero`: Corollary 8 ($\overline{H} = 0$ and $\overline{I} = 0$).
- `IndepExampleAlg`, `stdId3Left_indepExampleAlg_eq_zero`,
  `weaklyAssociativePoly_indepExampleAlg_ne_zero`, `stdId3Left_matrix_ne_zero`,
  `stdId3Right_eq_sub_weaklyAssociative`: Proposition 9.
- `deg4PermPoly1`, `deg4PermPoly2`, `deg4PermPoly1_mutation_eq_zero`,
  `deg4PermPoly2_mutation_eq_zero`: the two degree-$4$ identities of Section 5.

## Source correspondence

- `main.tex` (`arXiv:2410.10823v1`):
  - Section 3, Lemma 6, Eqs. (5)–(6) —
    `stdId3Left`, `stdId3Right`, `stdId3Left_mutation_eq_zero`, `stdId3Right_mutation_eq_zero`
  - Section 3, Lemma 7, Eqs. (7)–(8) —
    `weaklyAssociativePoly`, `dualCyclicAssociativePoly`, `weaklyAssociativePoly_mutation_eq_zero`,
    `associator_add_swap_outer_of_weaklyAssociative`, `instIsFlexibleMutationAlg`,
    `instIsJordanMutationAlg`, `instIsPowerAssociativeMutationAlg`,
    `dualCyclicAssociativePoly_mutation_eq_zero`
  - Section 3, Corollary 8 — `polyHBar`, `polyIBar`, `polyH`, `polyI`,
    `polyHBar_mutation_eq_zero`, `polyIBar_mutation_eq_zero`
  - Section 3, Proposition 9 — `IndepExampleAlg`,
    `stdId3Left_indepExampleAlg_eq_zero`, `weaklyAssociativePoly_indepExampleAlg_ne_zero`,
    `stdId3Left_matrix_ne_zero`, `stdId3Right_eq_sub_weaklyAssociative`
  - Section 5 (degree-$4$ identities) — `deg4PermPoly1`, `deg4PermPoly2`,
    `deg4PermPoly1_mutation_eq_zero`, `deg4PermPoly2_mutation_eq_zero`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_10823

open MutationAlg

/-! ### 1. Degree-3 Standard and Weakly Associative Identities (Lemmas 6–7, Corollary 8) -/

/-- Left-normed standard polynomial of degree $3$,
`f(x₁, x₂, x₃) = ∑ σ ∈ S₃, sgn(σ) ((x_{σ(1)} * x_{σ(2)}) * x_{σ(3)})`. -/
def stdId3Left {A : Type*} [NonUnitalNonAssocRing A] (x : Fin 3 → A) : A :=
  ∑ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ • ((x (σ 0) * x (σ 1)) * x (σ 2))

/-- Right-normed standard polynomial of degree $3$,
`\tilde{f}(x₁, x₂, x₃) = ∑ σ ∈ S₃, sgn(σ) (x_{σ(1)} * (x_{σ(2)} * x_{σ(3)}))`. -/
def stdId3Right {A : Type*} [NonUnitalNonAssocRing A] (x : Fin 3 → A) : A :=
  ∑ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ • (x (σ 0) * (x (σ 1) * x (σ 2)))

private theorem perm_fin3_univ :
    (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1,
       Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2} := by
  decide

private lemma sum_perm_fin3_sign {M : Type*} [AddCommGroup M] (f : Equiv.Perm (Fin 3) → M) :
    (∑ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ • f σ) =
      (f 1 + f (Equiv.swap 0 1 * Equiv.swap 1 2) + f (Equiv.swap 1 2 * Equiv.swap 0 1)) -
      (f (Equiv.swap 0 1) + f (Equiv.swap 0 2) + f (Equiv.swap 1 2)) := by
  rw [perm_fin3_univ, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have hs1 : Equiv.Perm.sign (1 : Equiv.Perm (Fin 3)) = 1 := rfl
  have hs2 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) = 1 := by decide
  have hs3 : Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1) = 1 := by decide
  have hs4 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 := by decide
  have hs5 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) = -1 := by decide
  have hs6 : Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) = -1 := by decide
  simp only [Units.smul_def, hs1, hs2, hs3, hs4, hs5, hs6, Units.val_one, Units.val_neg,
    one_zsmul, neg_one_zsmul]
  abel

private lemma sum_perm_fin3_sign3 {M : Type*} [AddCommGroup M] (g : Fin 3 → Fin 3 → Fin 3 → M) :
    (∑ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ • g (σ 0) (σ 1) (σ 2)) =
      (g 0 1 2 + g 1 2 0 + g 2 0 1) - (g 1 0 2 + g 2 1 0 + g 0 2 1) := by
  rw [sum_perm_fin3_sign]
  simp only [Equiv.Perm.coe_one, id_eq, Equiv.Perm.coe_mul,
    Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2),
    Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2),
    Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)]

/-- Explicit 6-term expansion of `stdId3Left`. -/
theorem stdId3Left_eq {A : Type*} [NonUnitalNonAssocRing A] (x : Fin 3 → A) :
    stdId3Left x =
      ((x 0 * x 1) * x 2 - (x 0 * x 2) * x 1) +
      ((x 1 * x 2) * x 0 - (x 1 * x 0) * x 2) +
      ((x 2 * x 0) * x 1 - (x 2 * x 1) * x 0) := by
  unfold stdId3Left
  rw [sum_perm_fin3_sign3 (fun i j k ↦ (x i * x j) * x k)]
  abel

/-- Explicit 6-term expansion of `stdId3Right`. -/
theorem stdId3Right_eq {A : Type*} [NonUnitalNonAssocRing A] (x : Fin 3 → A) :
    stdId3Right x =
      (x 0 * (x 1 * x 2) - x 0 * (x 2 * x 1)) +
      (x 1 * (x 2 * x 0) - x 1 * (x 0 * x 2)) +
      (x 2 * (x 0 * x 1) - x 2 * (x 1 * x 0)) := by
  unfold stdId3Right
  rw [sum_perm_fin3_sign3 (fun i j k ↦ x i * (x j * x k))]
  abel

private lemma vec3_zero {α : Type*} (a b c : α) : ![a, b, c] 0 = a := rfl
private lemma vec3_one {α : Type*} (a b c : α) : ![a, b, c] 1 = b := rfl
private lemma vec3_two {α : Type*} (a b c : α) : ![a, b, c] 2 = c := rfl

/-- Every $(p,q)$-mutation `MutationAlg p q` of a $\mathfrak{perm}$ ring satisfies the
left-normed standard identity `stdId3Left x = 0`. -/
theorem stdId3Left_mutation_eq_zero {P : Type*} [NonUnitalRing P] [IsPermRing P]
    (p q : P) (x : Fin 3 → MutationAlg p q) :
    stdId3Left x = 0 := by
  rw [stdId3Left_eq, ← toMutation_ofMutation (x 0), ← toMutation_ofMutation (x 1),
    ← toMutation_ofMutation (x 2)]
  apply MutationAlg.ext
  simp only [ofMutation_add, ofMutation_sub, ofMutation_zero,
    mutation_left_nested_deg3 p q, mul_sub, sub_mul, mul_assoc]
  rw [IsPermRing.mul_left_comm_right (ofMutation p q (x 1)) (ofMutation p q (x 0))
      (ofMutation p q (x 2)),
    IsPermRing.mul_left_comm_right (ofMutation p q (x 2)) (ofMutation p q (x 0))
      (ofMutation p q (x 1)),
    IsPermRing.mul_left_comm_right (ofMutation p q (x 2)) (ofMutation p q (x 1))
      (ofMutation p q (x 0))]
  abel

/-- Every $(p,q)$-mutation `MutationAlg p q` of a $\mathfrak{perm}$ ring satisfies the
right-normed standard identity `stdId3Right x = 0`. -/
theorem stdId3Right_mutation_eq_zero {P : Type*} [NonUnitalRing P] [IsPermRing P]
    (p q : P) (x : Fin 3 → MutationAlg p q) :
    stdId3Right x = 0 := by
  have h1 : stdId3Left x = stdId3Right x :=
    MutationAlg.mutation_associator_alt_sum_eq_zero p q x
  rw [← h1]
  exact stdId3Left_mutation_eq_zero p q x

/-- The weakly associative polynomial
`\mathcal{WA}(x₁, x₂, x₃) = ⟨x₁, x₂, x₃⟩ + ⟨x₂, x₃, x₁⟩ - ⟨x₂, x₁, x₃⟩`. -/
def weaklyAssociativePoly {A : Type*} [NonUnitalNonAssocRing A] (x₁ x₂ x₃ : A) : A :=
  associator x₁ x₂ x₃ + associator x₂ x₃ x₁ - associator x₂ x₁ x₃

/-- The dual cyclic associative polynomial
`\overline{\mathcal{WA}}(x₁, x₂, x₃) = ⟨x₁, x₂, x₃⟩ + ⟨x₂, x₃, x₁⟩ + ⟨x₃, x₁, x₂⟩`. -/
def dualCyclicAssociativePoly {A : Type*} [NonUnitalNonAssocRing A] (x₁ x₂ x₃ : A) : A :=
  associator x₁ x₂ x₃ + associator x₂ x₃ x₁ + associator x₃ x₁ x₂

/-- Every $(p,q)$-mutation of a $\mathfrak{perm}$ ring satisfies the weak associativity identity
`\mathcal{WA}(x₁, x₂, x₃) = 0`. -/
theorem weaklyAssociativePoly_mutation_eq_zero {P : Type*} [NonUnitalRing P] [IsPermRing P]
    (p q : P) (x₁ x₂ x₃ : MutationAlg p q) :
    weaklyAssociativePoly x₁ x₂ x₃ = 0 := by
  rw [← toMutation_ofMutation x₁, ← toMutation_ofMutation x₂,
    ← toMutation_ofMutation x₃]
  apply MutationAlg.ext
  simp only [weaklyAssociativePoly, associator_apply, ofMutation_add, ofMutation_sub,
    ofMutation_zero, mutation_left_nested_deg3 p q, mutation_right_nested_deg3 p q,
    mul_sub, sub_mul]
  rw [IsPermRing.mul_left_comm_right (ofMutation p q x₂) (ofMutation p q x₁)
      (ofMutation p q x₃),
    IsPermRing.mul_left_comm_right (ofMutation p q x₃) (ofMutation p q x₂)
      (ofMutation p q x₁),
    IsPermRing.mul_left_comm_right (ofMutation p q x₃) (ofMutation p q x₁)
      (ofMutation p q x₂)]
  abel

/-- Weak associativity implies outer skew-symmetry of the associator,
`associator a b c + associator c b a = 0`. -/
theorem associator_add_swap_outer_of_weaklyAssociative {A : Type*} [NonUnitalNonAssocRing A]
    (h : ∀ a b c : A, weaklyAssociativePoly a b c = 0) (a b c : A) :
    associator a b c + associator c b a = 0 := by
  have h1 := h a b c
  have h2 := h c b a
  unfold weaklyAssociativePoly at h1 h2
  have hsum : (associator a b c + associator b c a - associator b a c) +
      (associator c b a + associator b a c - associator b c a) =
      associator a b c + associator c b a := by
    abel
  rw [← hsum, h1, h2, add_zero]

/-- Weak associativity implies flexibility `(x * y) * x = x * (y * x)` in any characteristic
(obtained directly by setting `x₁ = x₃ = x` and `x₂ = y` in `\mathcal{WA}(x₁, x₂, x₃) = 0`). -/
theorem isFlexible_of_weaklyAssociative {A : Type*} [NonUnitalNonAssocRing A]
    (h : ∀ a b c : A, weaklyAssociativePoly a b c = 0) :
    IsFlexible A where
  flexible x y := by
    have hx := h x y x
    simp only [weaklyAssociativePoly, add_sub_cancel_right, associator_apply, sub_eq_zero] at hx
    exact hx

/-- Every $(p,q)$-mutation of a $\mathfrak{perm}$ ring is flexible. -/
instance instIsFlexibleMutationAlg {P : Type*} [NonUnitalRing P] [IsPermRing P] (p q : P) :
    IsFlexible (MutationAlg p q) :=
  isFlexible_of_weaklyAssociative (weaklyAssociativePoly_mutation_eq_zero p q)

private lemma ofMutation_sq_perm {P : Type*} [NonUnitalRing P] [IsPermRing P]
    (p q : P) (x : MutationAlg p q) :
    ofMutation p q (x * x) = (p - q) * (ofMutation p q x * ofMutation p q x) := by
  simp only [ofMutation_mul]
  rw [IsPermRing.mul_left_comm_assoc (ofMutation p q x) p (ofMutation p q x),
    IsPermRing.mul_left_comm_assoc (ofMutation p q x) q (ofMutation p q x),
    mul_assoc p, mul_assoc q, ← sub_mul]

private lemma ofMutation_sq_mul_perm {P : Type*} [NonUnitalRing P] [IsPermRing P]
    (p q : P) (x y : MutationAlg p q) :
    ofMutation p q ((x * x) * y) =
      (p - q) * (ofMutation p q x * ofMutation p q (x * y)) := by
  rw [← toMutation_ofMutation (x * x), ← toMutation_ofMutation y, ofMutation_sq_perm,
    mutation_mul_left, mutation_mul_left, toMutation_ofMutation, toMutation_ofMutation]

private lemma associator_sq_left_mutation {P : Type*} [NonUnitalRing P] [IsPermRing P]
    (p q : P) (x y : MutationAlg p q) :
    associator (x * x) y x = 0 := by
  rw [associator_apply, sub_eq_zero]
  apply MutationAlg.ext
  have hL : ofMutation p q (((x * x) * y) * x) =
      (p - q) * (ofMutation p q x * ofMutation p q ((x * y) * x)) := by
    have h1 := mutation_mul_left p q (p - q)
      (ofMutation p q x * ofMutation p q (x * y)) (ofMutation p q x)
    have h2 := mutation_mul_left p q (ofMutation p q x)
      (ofMutation p q (x * y)) (ofMutation p q x)
    rw [← toMutation_ofMutation ((x * x) * y), ofMutation_sq_mul_perm p q x y]
    simp only [toMutation_ofMutation] at h1 h2
    exact h1.trans (congrArg ((p - q) * ·) h2)
  have hR : ofMutation p q ((x * x) * (y * x)) =
      (p - q) * (ofMutation p q x * ofMutation p q (x * (y * x))) :=
    ofMutation_sq_mul_perm p q x (y * x)
  rw [hL, hR, IsFlexible.flexible x y]

private lemma mutation_sq_mul_comm_left {P : Type*} [NonUnitalRing P] [IsPermRing P]
    (p q : P) (x y : MutationAlg p q) :
    (x * x) * (x * y) = x * ((x * x) * y) := by
  apply MutationAlg.ext
  have hR : ofMutation p q (x * ((x * x) * y)) =
      (p - q) * (ofMutation p q x * ofMutation p q (x * (x * y))) := by
    have h1 := mutation_mul_right p q (ofMutation p q x) (p - q)
      (ofMutation p q x * ofMutation p q (x * y))
    have h2 := mutation_mul_right p q (ofMutation p q x)
      (ofMutation p q x) (ofMutation p q (x * y))
    rw [← toMutation_ofMutation ((x * x) * y), ofMutation_sq_mul_perm p q x y]
    simp only [toMutation_ofMutation] at h1 h2
    exact h1.trans (congrArg ((p - q) * ·) h2)
  rw [ofMutation_sq_mul_perm p q x (x * y), hR]

private lemma ofMutation_mul_sq_perm {P : Type*} [NonUnitalRing P] [IsPermRing P]
    (p q : P) (x y : MutationAlg p q) :
    ofMutation p q (y * (x * x)) =
      (p - q) * (ofMutation p q x * ofMutation p q (y * x)) := by
  rw [← toMutation_ofMutation (x * x), ← toMutation_ofMutation y, ofMutation_sq_perm,
    mutation_mul_right, mutation_mul_right, toMutation_ofMutation, toMutation_ofMutation]

/-- Every $(p,q)$-mutation of a $\mathfrak{perm}$ ring is a noncommutative Jordan ring
(`IsJordan`). -/
instance instIsJordanMutationAlg {P : Type*} [NonUnitalRing P] [IsPermRing P] (p q : P) :
    IsJordan (MutationAlg p q) where
  lmul_comm_rmul x y := IsFlexible.flexible x y
  lmul_lmul_comm_lmul x y := mutation_sq_mul_comm_left p q x y
  lmul_lmul_comm_rmul x y := by
    have h := associator_sq_left_mutation p q x y
    rw [associator_apply, sub_eq_zero] at h
    exact h.symm
  lmul_comm_rmul_rmul x y := by
    have h1 := associator_add_swap_outer_of_weaklyAssociative
      (weaklyAssociativePoly_mutation_eq_zero p q) (x * x) y x
    rw [associator_sq_left_mutation, zero_add, associator_apply, sub_eq_zero] at h1
    exact h1
  rmul_comm_rmul_rmul x y := by
    apply MutationAlg.ext
    have hR : ofMutation p q ((y * (x * x)) * x) =
        (p - q) * (ofMutation p q x * ofMutation p q ((y * x) * x)) := by
      have h1 := mutation_mul_left p q (p - q)
        (ofMutation p q x * ofMutation p q (y * x)) (ofMutation p q x)
      have h2 := mutation_mul_left p q (ofMutation p q x)
        (ofMutation p q (y * x)) (ofMutation p q x)
      rw [← toMutation_ofMutation (y * (x * x)), ofMutation_mul_sq_perm p q x y]
      simp only [toMutation_ofMutation] at h1 h2
      exact h1.trans (congrArg ((p - q) * ·) h2)
    rw [ofMutation_mul_sq_perm p q x (y * x), hR]

private lemma perm_mul4_swap {P : Type*} [NonUnitalRing P] [IsPermRing P] (a b c d : P) :
    (a * b * c) * d = c * (a * (b * d)) := by
  rw [mul_assoc, mul_assoc, IsPermRing.mul_left_comm_right b c d,
    IsPermRing.mul_left_comm_right a c (b * d)]

/-- Explicit formula for right-nested powers `rightMulPow x n` inside `MutationAlg p q` for a
$\mathfrak{perm}$ ring `P`:
`ofMutation p q (rightMulPow x n) = rightMulPow (p - q) n * rightMulPow (ofMutation p q x) n`
for `n ≥ 1`. -/
theorem ofMutation_rightMulPow_succ {P : Type*} [NonUnitalRing P] [IsPermRing P]
    (p q : P) (x : MutationAlg p q) (n : ℕ) :
    ofMutation p q (rightMulPow x (n + 1)) =
      rightMulPow (p - q) n * rightMulPow (ofMutation p q x) (n + 1) := by
  induction n with
  | zero =>
    rw [Nat.zero_add, rightMulPow_one, rightMulPow_zero, ofMutation_sq_perm, rightMulPow_one]
  | succ n ih =>
    rw [rightMulPow_succ x (n + 1), ofMutation_mul, ih, rightMulPow_succ (p - q) n,
      rightMulPow_succ (ofMutation p q x) (n + 1)]
    have h1 : (ofMutation p q x * p) *
          (rightMulPow (p - q) n * rightMulPow (ofMutation p q x) (n + 1)) =
        p * (rightMulPow (p - q) n *
          (ofMutation p q x * rightMulPow (ofMutation p q x) (n + 1))) := by
      rw [mul_assoc, IsPermRing.mul_left_comm_right (ofMutation p q x) p _,
        congrArg (p * ·) (IsPermRing.mul_left_comm_right (ofMutation p q x) _ _)]
    have hcomm : rightMulPow (ofMutation p q x) (n + 1) * ofMutation p q x =
        ofMutation p q x * rightMulPow (ofMutation p q x) (n + 1) := by
      simpa [rightMulPow_zero] using rightMulPow_mul_comm (ofMutation p q x) (n + 1) 0
    have h2 : ((rightMulPow (p - q) n * rightMulPow (ofMutation p q x) (n + 1)) * q) *
          ofMutation p q x =
        q * (rightMulPow (p - q) n *
          (ofMutation p q x * rightMulPow (ofMutation p q x) (n + 1))) := by
      rw [perm_mul4_swap, hcomm]
    rw [h1, h2, ← sub_mul, mul_assoc]

/-- Every $(p,q)$-mutation of a $\mathfrak{perm}$ ring is power-associative (`IsPowerAssociative`)
in arbitrary characteristic. -/
instance instIsPowerAssociativeMutationAlg {P : Type*} [NonUnitalRing P] [IsPermRing P]
    (p q : P) : IsPowerAssociative (MutationAlg p q) where
  rightMulPow_mul x a b := by
    apply MutationAlg.ext
    cases a with
    | zero =>
      rw [zero_add, rightMulPow_zero x, rightMulPow_succ x b]
    | succ a =>
      rw [ofMutation_mul, ofMutation_rightMulPow_succ]
      cases b with
      | zero =>
        rw [add_zero, rightMulPow_zero, ofMutation_rightMulPow_succ]
        have hcomm : rightMulPow (ofMutation p q x) (a + 1) * ofMutation p q x =
            ofMutation p q x * rightMulPow (ofMutation p q x) (a + 1) := by
          simpa [rightMulPow_zero] using rightMulPow_mul_comm (ofMutation p q x) (a + 1) 0
        have h1 : (rightMulPow (p - q) a * rightMulPow (ofMutation p q x) (a + 1) * p) *
              ofMutation p q x =
            p * (rightMulPow (p - q) a *
              (ofMutation p q x * rightMulPow (ofMutation p q x) (a + 1))) := by
          rw [perm_mul4_swap, hcomm]
        have h2 : (ofMutation p q x * q) *
              (rightMulPow (p - q) a * rightMulPow (ofMutation p q x) (a + 1)) =
            q * (rightMulPow (p - q) a *
              (ofMutation p q x * rightMulPow (ofMutation p q x) (a + 1))) := by
          rw [mul_assoc, IsPermRing.mul_left_comm_right (ofMutation p q x) q _,
            congrArg (q * ·) (IsPermRing.mul_left_comm_right (ofMutation p q x) _ _)]
        rw [h1, h2, ← sub_mul, ← rightMulPow_succ (ofMutation p q x) (a + 1),
          ← mul_assoc, ← rightMulPow_succ (p - q) a]
      | succ b =>
        rw [ofMutation_rightMulPow_succ p q x b]
        have h1 : ((rightMulPow (p - q) a * rightMulPow (ofMutation p q x) (a + 1)) * p) *
              (rightMulPow (p - q) b * rightMulPow (ofMutation p q x) (b + 1)) =
            p * ((rightMulPow (p - q) a * rightMulPow (p - q) b) *
              (rightMulPow (ofMutation p q x) (a + 1) *
                rightMulPow (ofMutation p q x) (b + 1))) := by
          rw [perm_mul4_swap,
            congrArg (p * ·) (congrArg (rightMulPow (p - q) a * ·)
              (IsPermRing.mul_left_comm_right (rightMulPow (ofMutation p q x) (a + 1))
                (rightMulPow (p - q) b) (rightMulPow (ofMutation p q x) (b + 1)))),
            ← mul_assoc (rightMulPow (p - q) a) (rightMulPow (p - q) b) _]
        have h2 : ((rightMulPow (p - q) b * rightMulPow (ofMutation p q x) (b + 1)) * q) *
              (rightMulPow (p - q) a * rightMulPow (ofMutation p q x) (a + 1)) =
            q * ((rightMulPow (p - q) a * rightMulPow (p - q) b) *
              (rightMulPow (ofMutation p q x) (a + 1) *
                rightMulPow (ofMutation p q x) (b + 1))) := by
          rw [perm_mul4_swap,
            congrArg (q * ·) (congrArg (rightMulPow (p - q) b * ·)
              (IsPermRing.mul_left_comm_right (rightMulPow (ofMutation p q x) (b + 1))
                (rightMulPow (p - q) a) (rightMulPow (ofMutation p q x) (a + 1)))),
            ← mul_assoc (rightMulPow (p - q) b) (rightMulPow (p - q) a) _,
            congrArg (q * ·) (congrArg (· * (rightMulPow (ofMutation p q x) (b + 1) *
              rightMulPow (ofMutation p q x) (a + 1)))
              (rightMulPow_mul_comm (p - q) b a)),
            congrArg (q * ·) (congrArg (rightMulPow (p - q) a * rightMulPow (p - q) b * ·)
              (rightMulPow_mul_comm (ofMutation p q x) (b + 1) (a + 1)))]
        rw [h1, h2, ← sub_mul, IsPowerAssociative.rightMulPow_mul (p - q) a b,
          IsPowerAssociative.rightMulPow_mul (ofMutation p q x) (a + 1) (b + 1),
          ← mul_assoc, ← rightMulPow_succ (p - q) (a + b + 1)]
        have hexp1 : a + b + 1 + 1 = a + (b + 1) + 1 := by omega
        have hexp2 : a + 1 + (b + 1) + 1 = a + (b + 1) + 1 + 1 := by omega
        rw [hexp1, hexp2]
        exact (ofMutation_rightMulPow_succ p q x (a + (b + 1) + 1)).symm

/-- Dual cyclic associativity `\overline{\mathcal{WA}}(a, b, c) = 0` holds in every
$(p,q)$-mutation of a $\mathfrak{perm}$ ring. -/
theorem dualCyclicAssociativePoly_mutation_eq_zero {P : Type*} [NonUnitalRing P] [IsPermRing P]
    (p q : P) (a b c : MutationAlg p q) :
    dualCyclicAssociativePoly a b c = 0 := by
  have h1 := weaklyAssociativePoly_mutation_eq_zero p q a b c
  have h2 := associator_add_swap_outer_of_weaklyAssociative
    (weaklyAssociativePoly_mutation_eq_zero p q) b a c
  unfold weaklyAssociativePoly at h1
  unfold dualCyclicAssociativePoly
  have hsum : (associator a b c + associator b c a - associator b a c) +
      (associator b a c + associator c a b) =
      associator a b c + associator b c a + associator c a b := by
    abel
  rw [← hsum, h1, h2, add_zero]

/-- Jordan anticommutator product `x • y = x * y + y * x`. -/
def jordanProd {A : Type*} [Add A] [Mul A] (x y : A) : A :=
  x * y + y * x

/-- The degree-$4$ multilinear polynomial `\overline{H}(x₁, x₃, x₂, x₄)`. -/
def polyHBar {A : Type*} [NonUnitalNonAssocRing A] (x₁ x₃ x₂ x₄ : A) : A :=
  let v : Fin 3 → A := ![x₁, x₃, x₂]
  ∑ σ : Equiv.Perm (Fin 3),
    ((v (σ 0) * v (σ 1)) * (v (σ 2) * x₄) - v (σ 0) * ((v (σ 1) * v (σ 2)) * x₄))

/-- The degree-$4$ polynomial `H(x₁, x₃, x₂, x₄) = \overline{\mathcal{WA}}(x₁, x₃, x₂) x₄ -
\overline{H}(x₁, x₃, x₂, x₄)` of Bremner–Brox–Sánchez-Ortega. -/
def polyH {A : Type*} [NonUnitalNonAssocRing A] (x₁ x₃ x₂ x₄ : A) : A :=
  dualCyclicAssociativePoly x₁ x₃ x₂ * x₄ - polyHBar x₁ x₃ x₂ x₄

/-- The degree-$4$ multilinear polynomial `\overline{I}(x₁, x₃, x₂, x₄)`. -/
def polyIBar {A : Type*} [NonUnitalNonAssocRing A] (x₁ x₃ x₂ x₄ : A) : A :=
  associator x₂ (jordanProd x₁ x₄) x₃ -
    jordanProd (associator x₂ x₄ x₃) x₁ -
    jordanProd (associator x₂ x₁ x₃) x₄

/-- The degree-$4$ polynomial `I(x₁, x₃, x₂, x₄) = \mathcal{WA}(⟨x₂, x₃⟩, x₁, x₄) +
\overline{I}(x₁, x₃, x₂, x₄)` of Bremner–Brox–Sánchez-Ortega. -/
def polyI {A : Type*} [NonUnitalNonAssocRing A] (x₁ x₃ x₂ x₄ : A) : A :=
  weaklyAssociativePoly (x₂ * x₃) x₁ x₄ + polyIBar x₁ x₃ x₂ x₄

private lemma permMul_leftComm {P : Type*} [NonUnitalRing P] [IsPermRing P] :
    LeftCommutative (fun a b : P ↦ a * b) :=
  ⟨fun a b c ↦ IsPermRing.mul_left_comm_right a b c⟩

private def permFold {P : Type*} [NonUnitalRing P] [IsPermRing P]
    (s : Multiset P) (z : P) : P :=
  @Multiset.foldr P P (· * ·) permMul_leftComm z s

private lemma permFold_zero {P : Type*} [NonUnitalRing P] [IsPermRing P] (z : P) :
    permFold (0 : Multiset P) z = z := by
  have : LeftCommutative (fun a b : P ↦ a * b) := permMul_leftComm
  exact Multiset.foldr_zero _ _

private lemma permFold_cons {P : Type*} [NonUnitalRing P] [IsPermRing P]
    (a : P) (s : Multiset P) (z : P) :
    permFold (a ::ₘ s) z = a * permFold s z := by
  have : LeftCommutative (fun a b : P ↦ a * b) := permMul_leftComm
  exact Multiset.foldr_cons _ _ a s

private lemma permFold_of_list_perm {P : Type*} [NonUnitalRing P] [IsPermRing P]
    {l₁ l₂ : List P} (hp : l₁.Perm l₂) (z : P) :
    permFold (↑l₁ : Multiset P) z = permFold (↑l₂ : Multiset P) z := by
  rw [Multiset.coe_eq_coe.mpr hp]

private lemma perm5_eq {P : Type*} [NonUnitalRing P] [IsPermRing P]
    (u₁ u₂ u₃ u₄ u₅ : P) :
    u₁ * (u₂ * (u₃ * (u₄ * u₅))) =
      permFold (↑[u₁, u₂, u₃, u₄] : Multiset P) u₅ := by
  simp only [← Multiset.cons_coe, Multiset.coe_nil, permFold_cons, permFold_zero]

private lemma perm6_eq {P : Type*} [NonUnitalRing P] [IsPermRing P]
    (u₁ u₂ u₃ u₄ u₅ u₆ : P) :
    u₁ * (u₂ * (u₃ * (u₄ * (u₅ * u₆)))) =
      permFold (↑[u₁, u₂, u₃, u₄, u₅] : Multiset P) u₆ := by
  simp only [← Multiset.cons_coe, Multiset.coe_nil, permFold_cons, permFold_zero]

private lemma perm7_eq {P : Type*} [NonUnitalRing P] [IsPermRing P]
    (u₁ u₂ u₃ u₄ u₅ u₆ u₇ : P) :
    u₁ * (u₂ * (u₃ * (u₄ * (u₅ * (u₆ * u₇))))) =
      permFold (↑[u₁, u₂, u₃, u₄, u₅, u₆] : Multiset P) u₇ := by
  simp only [← Multiset.cons_coe, Multiset.coe_nil, permFold_cons, permFold_zero]

private abbrev get5 {α : Type*} (v : α × α × α × α × α) : Fin 5 → α
  | 0 => v.1
  | 1 => v.2.1
  | 2 => v.2.2.1
  | 3 => v.2.2.2.1
  | 4 => v.2.2.2.2

private abbrev get6 {α : Type*} (v : α × α × α × α × α × α) : Fin 6 → α
  | 0 => v.1
  | 1 => v.2.1
  | 2 => v.2.2.1
  | 3 => v.2.2.2.1
  | 4 => v.2.2.2.2.1
  | 5 => v.2.2.2.2.2

private lemma permFold5_tup {P : Type*} [NonUnitalRing P] [IsPermRing P]
    (i₀ i₁ i₂ i₃ i₄ : Fin 5) (hp : [i₀, i₁, i₂, i₃, i₄].Perm [0, 1, 2, 3, 4])
    (v : P × P × P × P × P) (z : P) :
    permFold (↑[get5 v i₀, get5 v i₁, get5 v i₂, get5 v i₃, get5 v i₄] : Multiset P) z =
      permFold (↑[v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2] : Multiset P) z :=
  permFold_of_list_perm (hp.map (get5 v)) z

private lemma permFold6_tup {P : Type*} [NonUnitalRing P] [IsPermRing P]
    (i₀ i₁ i₂ i₃ i₄ i₅ : Fin 6) (hp : [i₀, i₁, i₂, i₃, i₄, i₅].Perm [0, 1, 2, 3, 4, 5])
    (v : P × P × P × P × P × P) (z : P) :
    permFold (↑[get6 v i₀, get6 v i₁, get6 v i₂, get6 v i₃, get6 v i₄, get6 v i₅] : Multiset P) z =
      permFold (↑[v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, v.2.2.2.2.2] : Multiset P) z :=
  permFold_of_list_perm (hp.map (get6 v)) z

private lemma ofMutation_left4_norm {P : Type*} [NonUnitalRing P] [IsPermRing P]
    (p q : P) (u v w z : MutationAlg p q) :
    ofMutation p q (((u * v) * w) * z) =
      permFold (↑[ofMutation p q u, p, ofMutation p q v, p, ofMutation p q w, p] : Multiset P)
        (ofMutation p q z) -
      permFold (↑[ofMutation p q u, p, ofMutation p q v, p, ofMutation p q w, q] : Multiset P)
        (ofMutation p q z) -
      permFold (↑[ofMutation p q u, p, ofMutation p q v, p, ofMutation p q w, q] : Multiset P)
        (ofMutation p q z) +
      permFold (↑[ofMutation p q u, p, ofMutation p q v, q, ofMutation p q w, q] : Multiset P)
        (ofMutation p q z) -
      permFold (↑[ofMutation p q u, p, ofMutation p q v, p, ofMutation p q z, q] : Multiset P)
        (ofMutation p q w) +
      permFold (↑[ofMutation p q u, p, ofMutation p q v, q, ofMutation p q z, q] : Multiset P)
        (ofMutation p q w) +
      permFold (↑[ofMutation p q u, p, ofMutation p q w, q, ofMutation p q z, q] : Multiset P)
        (ofMutation p q v) -
      permFold (↑[ofMutation p q v, q, ofMutation p q w, q, ofMutation p q z, q] : Multiset P)
        (ofMutation p q u) := by
  simp only [ofMutation_mul, sub_mul, mul_sub, mul_assoc, perm7_eq]
  rw [permFold6_tup 2 5 0 1 4 3 (by decide)
        (ofMutation p q u, p, ofMutation p q v, p, ofMutation p q w, q) (ofMutation p q z),
    permFold6_tup 4 5 0 1 2 3 (by decide)
        (ofMutation p q u, p, ofMutation p q v, p, ofMutation p q w, q) (ofMutation p q z),
    permFold6_tup 4 5 2 3 0 1 (by decide)
        (ofMutation p q u, p, ofMutation p q v, q, ofMutation p q w, q) (ofMutation p q z),
    permFold6_tup 4 5 0 1 2 3 (by decide)
        (ofMutation p q u, p, ofMutation p q v, p, ofMutation p q z, q) (ofMutation p q w),
    permFold6_tup 4 5 2 3 0 1 (by decide)
        (ofMutation p q u, p, ofMutation p q v, q, ofMutation p q z, q) (ofMutation p q w),
    permFold6_tup 4 5 2 3 0 1 (by decide)
        (ofMutation p q u, p, ofMutation p q w, q, ofMutation p q z, q) (ofMutation p q v),
    permFold6_tup 4 5 2 3 0 1 (by decide)
        (ofMutation p q v, q, ofMutation p q w, q, ofMutation p q z, q) (ofMutation p q u)]
  abel

private lemma ofMutation_mid4_norm {P : Type*} [NonUnitalRing P] [IsPermRing P]
    (p q : P) (u v w z : MutationAlg p q) :
    ofMutation p q ((u * (v * w)) * z) =
      permFold (↑[ofMutation p q u, p, ofMutation p q v, p, ofMutation p q w, p] : Multiset P)
        (ofMutation p q z) -
      permFold (↑[ofMutation p q u, p, ofMutation p q v, p, ofMutation p q w, q] : Multiset P)
        (ofMutation p q z) -
      permFold (↑[ofMutation p q u, p, ofMutation p q v, p, ofMutation p q w, q] : Multiset P)
        (ofMutation p q z) +
      permFold (↑[ofMutation p q u, p, ofMutation p q v, q, ofMutation p q w, q] : Multiset P)
        (ofMutation p q z) -
      permFold (↑[ofMutation p q u, p, ofMutation p q v, p, ofMutation p q z, q] : Multiset P)
        (ofMutation p q w) +
      permFold (↑[ofMutation p q u, q, ofMutation p q w, p, ofMutation p q z, q] : Multiset P)
        (ofMutation p q v) +
      permFold (↑[ofMutation p q v, p, ofMutation p q w, q, ofMutation p q z, q] : Multiset P)
        (ofMutation p q u) -
      permFold (↑[ofMutation p q v, q, ofMutation p q w, q, ofMutation p q z, q] : Multiset P)
        (ofMutation p q u) := by
  simp only [ofMutation_mul, sub_mul, mul_sub, mul_assoc, perm7_eq]
  rw [permFold6_tup 0 1 4 5 2 3 (by decide)
        (ofMutation p q u, p, ofMutation p q v, p, ofMutation p q w, q) (ofMutation p q z),
    permFold6_tup 2 3 4 5 0 1 (by decide)
        (ofMutation p q u, p, ofMutation p q v, p, ofMutation p q w, q) (ofMutation p q z),
    permFold6_tup 4 5 2 3 0 1 (by decide)
        (ofMutation p q u, p, ofMutation p q v, q, ofMutation p q w, q) (ofMutation p q z),
    permFold6_tup 4 5 0 1 2 3 (by decide)
        (ofMutation p q u, p, ofMutation p q v, p, ofMutation p q z, q) (ofMutation p q w),
    permFold6_tup 4 5 0 3 2 1 (by decide)
        (ofMutation p q u, q, ofMutation p q w, p, ofMutation p q z, q) (ofMutation p q v),
    permFold6_tup 4 5 0 1 2 3 (by decide)
        (ofMutation p q v, p, ofMutation p q w, q, ofMutation p q z, q) (ofMutation p q u),
    permFold6_tup 4 5 2 3 0 1 (by decide)
        (ofMutation p q v, q, ofMutation p q w, q, ofMutation p q z, q) (ofMutation p q u)]
  abel

private lemma ofMutation_bal4_norm {P : Type*} [NonUnitalRing P] [IsPermRing P]
    (p q : P) (u v w z : MutationAlg p q) :
    ofMutation p q ((u * v) * (w * z)) =
      permFold (↑[ofMutation p q u, p, ofMutation p q v, p, ofMutation p q w, p] : Multiset P)
        (ofMutation p q z) -
      permFold (↑[ofMutation p q u, p, ofMutation p q v, p, ofMutation p q z, q] : Multiset P)
        (ofMutation p q w) -
      permFold (↑[ofMutation p q u, p, ofMutation p q v, p, ofMutation p q w, q] : Multiset P)
        (ofMutation p q z) +
      permFold (↑[ofMutation p q u, p, ofMutation p q v, q, ofMutation p q z, q] : Multiset P)
        (ofMutation p q w) -
      permFold (↑[ofMutation p q u, p, ofMutation p q w, p, ofMutation p q z, q] : Multiset P)
        (ofMutation p q v) +
      permFold (↑[ofMutation p q v, q, ofMutation p q w, p, ofMutation p q z, q] : Multiset P)
        (ofMutation p q u) +
      permFold (↑[ofMutation p q u, p, ofMutation p q w, q, ofMutation p q z, q] : Multiset P)
        (ofMutation p q v) -
      permFold (↑[ofMutation p q v, q, ofMutation p q w, q, ofMutation p q z, q] : Multiset P)
        (ofMutation p q u) := by
  simp only [ofMutation_mul, sub_mul, mul_sub, mul_assoc, perm7_eq]
  rw [permFold6_tup 2 5 0 1 4 3 (by decide)
        (ofMutation p q u, p, ofMutation p q v, p, ofMutation p q w, q) (ofMutation p q z),
    permFold6_tup 2 3 0 1 4 5 (by decide)
        (ofMutation p q u, p, ofMutation p q v, q, ofMutation p q z, q) (ofMutation p q w),
    permFold6_tup 2 3 4 5 0 1 (by decide)
        (ofMutation p q u, p, ofMutation p q w, p, ofMutation p q z, q) (ofMutation p q v),
    permFold6_tup 2 3 4 5 0 1 (by decide)
        (ofMutation p q v, q, ofMutation p q w, p, ofMutation p q z, q) (ofMutation p q u),
    permFold6_tup 4 5 2 3 0 1 (by decide)
        (ofMutation p q u, p, ofMutation p q w, q, ofMutation p q z, q) (ofMutation p q v),
    permFold6_tup 4 5 2 3 0 1 (by decide)
        (ofMutation p q v, q, ofMutation p q w, q, ofMutation p q z, q) (ofMutation p q u)]
  abel

private lemma ofMutation_right_left4_norm {P : Type*} [NonUnitalRing P] [IsPermRing P]
    (p q : P) (u v w z : MutationAlg p q) :
    ofMutation p q (u * ((v * w) * z)) =
      permFold (↑[ofMutation p q u, p, ofMutation p q v, p, ofMutation p q w, p] : Multiset P)
        (ofMutation p q z) -
      permFold (↑[ofMutation p q u, p, ofMutation p q v, p, ofMutation p q z, q] : Multiset P)
        (ofMutation p q w) -
      permFold (↑[ofMutation p q u, p, ofMutation p q v, p, ofMutation p q w, q] : Multiset P)
        (ofMutation p q z) +
      permFold (↑[ofMutation p q u, p, ofMutation p q z, q, ofMutation p q w, q] : Multiset P)
        (ofMutation p q v) -
      permFold (↑[ofMutation p q v, p, ofMutation p q w, p, ofMutation p q z, q] : Multiset P)
        (ofMutation p q u) +
      permFold (↑[ofMutation p q v, p, ofMutation p q w, q, ofMutation p q z, q] : Multiset P)
        (ofMutation p q u) +
      permFold (↑[ofMutation p q v, p, ofMutation p q w, q, ofMutation p q z, q] : Multiset P)
        (ofMutation p q u) -
      permFold (↑[ofMutation p q v, q, ofMutation p q w, q, ofMutation p q z, q] : Multiset P)
        (ofMutation p q u) := by
  simp only [ofMutation_mul, sub_mul, mul_sub, mul_assoc, perm7_eq]
  rw [permFold6_tup 0 1 4 5 2 3 (by decide)
        (ofMutation p q u, p, ofMutation p q v, p, ofMutation p q w, q) (ofMutation p q z),
    permFold6_tup 0 1 4 5 2 3 (by decide)
        (ofMutation p q u, p, ofMutation p q v, p, ofMutation p q z, q) (ofMutation p q w),
    permFold6_tup 4 5 0 1 2 3 (by decide)
        (ofMutation p q v, p, ofMutation p q w, q, ofMutation p q z, q) (ofMutation p q u),
    permFold6_tup 2 3 0 1 4 5 (by decide)
        (ofMutation p q v, p, ofMutation p q w, q, ofMutation p q z, q) (ofMutation p q u),
    permFold6_tup 4 5 2 3 0 1 (by decide)
        (ofMutation p q v, q, ofMutation p q w, q, ofMutation p q z, q) (ofMutation p q u)]
  dsimp only
  abel_nf

private lemma ofMutation_bal_sub_right4_norm {P : Type*} [NonUnitalRing P] [IsPermRing P]
    (p q : P) (u v w z : MutationAlg p q) :
    ofMutation p q ((u * v) * (w * z) - u * ((v * w) * z)) =
      permFold (↑[ofMutation p q u, p, ofMutation p q v, q, ofMutation p q z, q] : Multiset P)
        (ofMutation p q w) -
      permFold
        (↑[ofMutation p q v, p, ofMutation p q w, q, ofMutation p q z, q] : Multiset P)
        (ofMutation p q u) +
      permFold (↑[ofMutation p q v, p, ofMutation p q w, p, ofMutation p q z, q] : Multiset P)
        (ofMutation p q u) -
      permFold (↑[ofMutation p q u, p, ofMutation p q w, p, ofMutation p q z, q] : Multiset P)
        (ofMutation p q v) := by
  rw [ofMutation_sub, ofMutation_bal4_norm, ofMutation_right_left4_norm,
    permFold6_tup 0 1 4 3 2 5 (by decide)
      (ofMutation p q u, p, ofMutation p q w, q, ofMutation p q z, q) (ofMutation p q v),
    permFold6_tup 0 3 2 1 4 5 (by decide)
      (ofMutation p q v, p, ofMutation p q w, q, ofMutation p q z, q) (ofMutation p q u)]
  abel_nf

/-- Multilinear degree-$4$ identity `\overline{H}(x₁, x₃, x₂, x₄) = 0` in every $(p,q)$-mutation
of a $\mathfrak{perm}$ ring. -/
theorem polyHBar_mutation_eq_zero {P : Type*} [NonUnitalRing P] [IsPermRing P]
    (p q : P) (x₁ x₃ x₂ x₄ : MutationAlg p q) :
    polyHBar x₁ x₃ x₂ x₄ = 0 := by
  unfold polyHBar
  dsimp only
  rw [perm_fin3_univ, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Equiv.Perm.coe_one, id_eq, Equiv.Perm.coe_mul, Function.comp_apply,
    Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2),
    Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2),
    Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1),
    vec3_zero, vec3_one, vec3_two]
  apply MutationAlg.ext
  simp only [ofMutation_zero, ofMutation_add, ofMutation_bal_sub_right4_norm]
  rw [permFold6_tup 2 1 0 3 4 5 (by decide)
      (ofMutation p q x₁, p, ofMutation p q x₃, q, ofMutation p q x₄, q) (ofMutation p q x₂),
    permFold6_tup 2 1 0 3 4 5 (by decide)
      (ofMutation p q x₃, p, ofMutation p q x₂, q, ofMutation p q x₄, q) (ofMutation p q x₁),
    permFold6_tup 2 1 0 3 4 5 (by decide)
      (ofMutation p q x₂, p, ofMutation p q x₁, q, ofMutation p q x₄, q) (ofMutation p q x₃)]
  abel_nf

private lemma ofMutation_associator_perm {P : Type*} [NonUnitalRing P] [IsPermRing P]
    (p q : P) (a b c : MutationAlg p q) :
    ofMutation p q (associator a b c) =
      p * (q * (ofMutation p q b * (ofMutation p q c * ofMutation p q a))) -
      p * (q * (ofMutation p q a * (ofMutation p q b * ofMutation p q c))) := by
  rw [associator_apply, ofMutation_sub,
    ← toMutation_ofMutation a, ← toMutation_ofMutation b, ← toMutation_ofMutation c,
    mutation_left_nested_deg3 p q, mutation_right_nested_deg3 p q,
    toMutation_ofMutation, toMutation_ofMutation, toMutation_ofMutation]
  simp only [mul_sub, sub_mul, mul_assoc]
  rw [IsPermRing.mul_left_comm_right q p
      (ofMutation p q a * (ofMutation p q b * ofMutation p q c)),
    IsPermRing.mul_left_comm_right (ofMutation p q b) (ofMutation p q a) (ofMutation p q c),
    IsPermRing.mul_left_comm_right q q
      (ofMutation p q a * (ofMutation p q b * ofMutation p q c))]
  abel_nf

private lemma ofMutation_jordanProd_perm {P : Type*} [NonUnitalRing P] [IsPermRing P]
    (p q : P) (a b : MutationAlg p q) :
    ofMutation p q (jordanProd a b) =
      (p - q) * (ofMutation p q a * ofMutation p q b + ofMutation p q b * ofMutation p q a) := by
  unfold jordanProd
  simp only [ofMutation_add, ofMutation_mul]
  rw [IsPermRing.mul_left_comm_assoc (ofMutation p q a) p (ofMutation p q b),
    IsPermRing.mul_left_comm_assoc (ofMutation p q a) q (ofMutation p q b),
    IsPermRing.mul_left_comm_assoc (ofMutation p q b) p (ofMutation p q a),
    IsPermRing.mul_left_comm_assoc (ofMutation p q b) q (ofMutation p q a),
    mul_assoc p, mul_assoc q, mul_assoc p, mul_assoc q,
    sub_mul, mul_add, mul_add]
  abel_nf

/-- Multilinear degree-$4$ identity `\overline{I}(x₁, x₃, x₂, x₄) = 0` in every $(p,q)$-mutation
of a $\mathfrak{perm}$ ring. -/
theorem polyIBar_mutation_eq_zero {P : Type*} [NonUnitalRing P] [IsPermRing P]
    (p q : P) (x₁ x₃ x₂ x₄ : MutationAlg p q) :
    polyIBar x₁ x₃ x₂ x₄ = 0 := by
  unfold polyIBar
  apply MutationAlg.ext
  rw [ofMutation_sub, ofMutation_sub, ofMutation_zero,
    ofMutation_associator_perm, ofMutation_jordanProd_perm,
    ofMutation_jordanProd_perm, ofMutation_jordanProd_perm,
    ofMutation_associator_perm, ofMutation_associator_perm]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc]
  simp only [perm7_eq]
  rw [
    -- Tail x₂ terms
    permFold6_tup 0 1 2 4 3 5 (by decide)
      (p, q, p, ofMutation p q x₁, ofMutation p q x₄, ofMutation p q x₃) (ofMutation p q x₂),
    permFold6_tup 0 1 2 4 3 5 (by decide)
      (p, q, q, ofMutation p q x₁, ofMutation p q x₄, ofMutation p q x₃) (ofMutation p q x₂),
    permFold6_tup 0 3 2 1 4 5 (by decide)
      (p, q, p, ofMutation p q x₁, ofMutation p q x₄, ofMutation p q x₃) (ofMutation p q x₂),
    permFold6_tup 1 3 0 2 4 5 (by decide)
      (p, q, q, ofMutation p q x₁, ofMutation p q x₄, ofMutation p q x₃) (ofMutation p q x₂),
    permFold6_tup 0 4 2 1 3 5 (by decide)
      (p, q, p, ofMutation p q x₁, ofMutation p q x₄, ofMutation p q x₃) (ofMutation p q x₂),
    permFold6_tup 1 4 0 2 3 5 (by decide)
      (p, q, q, ofMutation p q x₁, ofMutation p q x₄, ofMutation p q x₃) (ofMutation p q x₂),
    -- Tail x₃ terms
    permFold6_tup 0 1 2 3 5 4 (by decide)
      (p, q, ofMutation p q x₂, p, ofMutation p q x₁, ofMutation p q x₄) (ofMutation p q x₃),
    permFold6_tup 0 1 2 3 5 4 (by decide)
      (p, q, ofMutation p q x₂, q, ofMutation p q x₁, ofMutation p q x₄) (ofMutation p q x₃),
    permFold6_tup 0 4 3 1 2 5 (by decide)
      (p, q, ofMutation p q x₂, p, ofMutation p q x₁, ofMutation p q x₄) (ofMutation p q x₃),
    permFold6_tup 1 4 0 3 2 5 (by decide)
      (p, q, ofMutation p q x₂, q, ofMutation p q x₁, ofMutation p q x₄) (ofMutation p q x₃),
    permFold6_tup 0 5 3 1 2 4 (by decide)
      (p, q, ofMutation p q x₂, p, ofMutation p q x₁, ofMutation p q x₄) (ofMutation p q x₃),
    permFold6_tup 1 5 0 3 2 4 (by decide)
      (p, q, ofMutation p q x₂, q, ofMutation p q x₁, ofMutation p q x₄) (ofMutation p q x₃),
    -- Tail x₁ terms
    permFold6_tup 0 1 2 5 3 4 (by decide)
      (p, p, q, ofMutation p q x₄, ofMutation p q x₃, ofMutation p q x₂) (ofMutation p q x₁),
    permFold6_tup 0 1 2 5 3 4 (by decide)
      (q, p, q, ofMutation p q x₄, ofMutation p q x₃, ofMutation p q x₂) (ofMutation p q x₁),
    -- Tail x₄ terms
    permFold6_tup 0 1 2 5 3 4 (by decide)
      (p, p, q, ofMutation p q x₁, ofMutation p q x₃, ofMutation p q x₂) (ofMutation p q x₄),
    permFold6_tup 0 1 2 5 3 4 (by decide)
      (q, p, q, ofMutation p q x₁, ofMutation p q x₃, ofMutation p q x₂) (ofMutation p q x₄)]
  dsimp only
  abel_nf

/-- Bremner–Brox–Sánchez-Ortega's identity `H(x₁, x₃, x₂, x₄) = 0` holds in `MutationAlg p q`. -/
theorem polyH_mutation_eq_zero {P : Type*} [NonUnitalRing P] [IsPermRing P]
    (p q : P) (x₁ x₃ x₂ x₄ : MutationAlg p q) :
    polyH x₁ x₃ x₂ x₄ = 0 := by
  unfold polyH
  rw [dualCyclicAssociativePoly_mutation_eq_zero, zero_mul, polyHBar_mutation_eq_zero, sub_self]

/-- Bremner–Brox–Sánchez-Ortega's identity `I(x₁, x₃, x₂, x₄) = 0` holds in `MutationAlg p q`. -/
theorem polyI_mutation_eq_zero {P : Type*} [NonUnitalRing P] [IsPermRing P]
    (p q : P) (x₁ x₃ x₂ x₄ : MutationAlg p q) :
    polyI x₁ x₃ x₂ x₄ = 0 := by
  unfold polyI
  rw [weaklyAssociativePoly_mutation_eq_zero, polyIBar_mutation_eq_zero, add_zero]

/-! ### 2. Independence of Degree-3 Identities (Proposition 9) -/

/-- Three-dimensional nonassociative algebra over `R` with multiplication table `e₁ * e₂ = e₁`,
`e₂ * e₁ = -e₁`, `e₃ * e₁ = e₂` (and all other basis products zero). -/
@[ext]
structure IndepExampleAlg (R : Type*) where
  /-- Coordinates `(c₁, c₂, c₃)` in the basis `{e₁, e₂, e₃}`. -/
  val : Fin 3 → R

namespace IndepExampleAlg

instance instZero {R : Type*} [Zero R] : Zero (IndepExampleAlg R) :=
  ⟨⟨0⟩⟩

instance instAdd {R : Type*} [Add R] : Add (IndepExampleAlg R) :=
  ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

instance instNeg {R : Type*} [Neg R] : Neg (IndepExampleAlg R) :=
  ⟨fun x ↦ ⟨-x.val⟩⟩

instance instSub {R : Type*} [Sub R] : Sub (IndepExampleAlg R) :=
  ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

instance instSMul {M R : Type*} [SMul M R] : SMul M (IndepExampleAlg R) :=
  ⟨fun c x ↦ ⟨c • x.val⟩⟩

instance instMul {R : Type*} [Ring R] : Mul (IndepExampleAlg R) :=
  ⟨fun x y ↦ ⟨![x.val 0 * y.val 1 - x.val 1 * y.val 0, x.val 2 * y.val 0, 0]⟩⟩

@[local simp] private theorem val_zero {R : Type*} [Zero R] :
    (0 : IndepExampleAlg R).val = 0 := rfl

@[local simp] private theorem val_add {R : Type*} [Add R] (x y : IndepExampleAlg R) :
    (x + y).val = x.val + y.val := rfl

@[local simp] private theorem val_neg {R : Type*} [Neg R] (x : IndepExampleAlg R) :
    (-x).val = -x.val := rfl

@[local simp] private theorem val_sub {R : Type*} [Sub R] (x y : IndepExampleAlg R) :
    (x - y).val = x.val - y.val := rfl

@[local simp] private theorem val_smul {M R : Type*} [SMul M R] (c : M) (x : IndepExampleAlg R) :
    (c • x).val = c • x.val := rfl

@[local simp] private theorem val_mul {R : Type*} [Ring R] (x y : IndepExampleAlg R) :
    (x * y).val = ![x.val 0 * y.val 1 - x.val 1 * y.val 0, x.val 2 * y.val 0, 0] := rfl

instance instNonUnitalNonAssocRing {R : Type*} [CommRing R] :
    NonUnitalNonAssocRing (IndepExampleAlg R) where
  add_assoc a b c := by ext i; exact add_assoc _ _ _
  zero_add a := by ext i; exact zero_add _
  add_zero a := by ext i; exact add_zero _
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := by ext i; exact zero_nsmul _
  nsmul_succ n x := by ext i; exact succ_nsmul _ _
  zsmul z x := ⟨z • x.val⟩
  zsmul_zero' x := by ext i; exact zero_zsmul _
  zsmul_succ' n x := by
    ext i; exact SubNegMonoid.zsmul_succ' n (x.val i)
  zsmul_neg' n x := by
    ext i; exact SubNegMonoid.zsmul_neg' n (x.val i)
  sub_eq_add_neg a b := by ext i; exact sub_eq_add_neg _ _
  neg_add_cancel a := by ext i; exact neg_add_cancel _
  add_comm a b := by ext i; exact add_comm _ _
  left_distrib a b c := by
    ext i; fin_cases i <;>
      (simp only [val_mul, val_add, Pi.add_apply]; dsimp; ring)
  right_distrib a b c := by
    ext i; fin_cases i <;>
      (simp only [val_mul, val_add, Pi.add_apply]; dsimp; ring)
  zero_mul a := by
    ext i; simp only [val_mul, val_zero, Pi.zero_apply]; fin_cases i <;> dsimp <;> ring
  mul_zero a := by
    ext i; simp only [val_mul, val_zero, Pi.zero_apply]; fin_cases i <;> dsimp <;> ring

instance instModule {R : Type*} [CommRing R] : Module R (IndepExampleAlg R) where
  smul_zero r := by ext i; exact smul_zero r
  smul_add r x y := by ext i; exact smul_add r (x.val i) (y.val i)
  add_smul r s x := by ext i; exact add_smul r s (x.val i)
  zero_smul x := by ext i; exact zero_smul R (x.val i)
  one_smul x := by ext i; exact one_smul R (x.val i)
  mul_smul r s x := by ext i; exact mul_smul r s (x.val i)

instance instIsScalarTower {R : Type*} [CommRing R] :
    IsScalarTower R (IndepExampleAlg R) (IndepExampleAlg R) where
  smul_assoc r x y := by
    ext i
    fin_cases i <;>
      (simp only [val_mul, val_smul, Pi.smul_apply, smul_eq_mul]; dsimp; ring)

instance instSMulCommClass {R : Type*} [CommRing R] :
    SMulCommClass R (IndepExampleAlg R) (IndepExampleAlg R) where
  smul_comm r x y := by
    ext i
    fin_cases i <;>
      (simp only [val_mul, val_smul, Pi.smul_apply, smul_eq_mul]; dsimp; ring)

/-- Linear isomorphism between `IndepExampleAlg R` and `Fin 3 → R`. -/
def linearEquiv (R : Type*) [CommRing R] : IndepExampleAlg R ≃ₗ[R] (Fin 3 → R) where
  toFun x := x.val
  invFun v := ⟨v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Over any field `K`, `IndepExampleAlg K` is $3$-dimensional. -/
theorem finrank_indepExampleAlg (K : Type*) [Field K] :
    Module.finrank K (IndepExampleAlg K) = 3 := by
  rw [(linearEquiv K).finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- Basis element `e₁ = (1, 0, 0)`. -/
def e₁ (R : Type*) [Zero R] [One R] : IndepExampleAlg R := ⟨![1, 0, 0]⟩

/-- Basis element `e₂ = (0, 1, 0)`. -/
def e₂ (R : Type*) [Zero R] [One R] : IndepExampleAlg R := ⟨![0, 1, 0]⟩

/-- Basis element `e₃ = (0, 0, 1)`. -/
def e₃ (R : Type*) [Zero R] [One R] : IndepExampleAlg R := ⟨![0, 0, 1]⟩

theorem e₁_mul_e₂ (R : Type*) [Ring R] : e₁ R * e₂ R = e₁ R := by
  ext i; fin_cases i <;> simp [e₁, e₂]

theorem e₂_mul_e₁ (R : Type*) [Ring R] : e₂ R * e₁ R = -e₁ R := by
  ext i; fin_cases i <;> simp [e₁, e₂]

theorem e₃_mul_e₁ (R : Type*) [Ring R] : e₃ R * e₁ R = e₂ R := by
  ext i; fin_cases i <;> simp [e₁, e₂, e₃]

end IndepExampleAlg

/-- `IndepExampleAlg R` satisfies the left-normed degree-3 standard identity `stdId3Left = 0`. -/
theorem stdId3Left_indepExampleAlg_eq_zero {R : Type*} [CommRing R]
    (x y z : IndepExampleAlg R) :
    stdId3Left ![x, y, z] = 0 := by
  rw [stdId3Left_eq]
  simp only [vec3_zero, vec3_one, vec3_two]
  ext i
  fin_cases i <;>
    (simp only [IndepExampleAlg.val_add, IndepExampleAlg.val_sub, IndepExampleAlg.val_mul,
      IndepExampleAlg.val_zero, Pi.add_apply, Pi.sub_apply, Pi.zero_apply];
     dsimp; ring)

/-- In `IndepExampleAlg R`, `\mathcal{WA}(e₁, e₁, e₃) = -e₁ ≠ 0`, so left-normed standard
identity `stdId3Left = 0` does not imply weak associativity `\mathcal{WA} = 0`. -/
theorem weaklyAssociativePoly_indepExampleAlg_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    weaklyAssociativePoly (IndepExampleAlg.e₁ R) (IndepExampleAlg.e₁ R)
      (IndepExampleAlg.e₃ R) ≠ 0 := by
  intro h
  have h0 : (weaklyAssociativePoly (IndepExampleAlg.e₁ R) (IndepExampleAlg.e₁ R)
      (IndepExampleAlg.e₃ R)).val 0 = 0 := congrArg (fun a ↦ a.val 0) h
  simp only [weaklyAssociativePoly, associator, IndepExampleAlg.e₁, IndepExampleAlg.e₃,
    IndepExampleAlg.val_add, IndepExampleAlg.val_sub, IndepExampleAlg.val_mul,
    Pi.add_apply, Pi.sub_apply] at h0
  dsimp at h0
  simp at h0

/-- Every associative ring satisfies `\mathcal{WA}(a, b, c) = 0`. -/
theorem weaklyAssociativePoly_of_associative {A : Type*} [NonUnitalRing A] (a b c : A) :
    weaklyAssociativePoly a b c = 0 := by
  simp [weaklyAssociativePoly, associator, mul_assoc]

/-- `Matrix (Fin 2) (Fin 2) R` is associative (hence satisfies `\mathcal{WA} = 0`) while
violating `stdId3Left ![E₁₁, E₁₂, E₂₂] = 0`, showing independence of `stdId3Left` and
`weaklyAssociativePoly`. -/
theorem stdId3Left_matrix_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    stdId3Left ![Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : R),
      Matrix.single 0 1 1, Matrix.single 1 1 1] ≠ 0 := by
  intro h
  have h01 : (stdId3Left ![Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : R),
      Matrix.single 0 1 1, Matrix.single 1 1 1]) 0 1 = 0 := congrArg (fun M ↦ M 0 1) h
  rw [stdId3Left_eq] at h01
  simp [vec3_two, Matrix.mul_apply, Matrix.single] at h01

/-- Right-normed standard identity `\tilde{f}(x, y, z)` follows identically from `stdId3Left` and
`weaklyAssociativePoly` via `\tilde{f}(x, y, z) = \mathcal{WA}(z, y, x) - \mathcal{WA}(z, x, y)
- f(z, y, x)`. -/
theorem stdId3Right_eq_sub_weaklyAssociative {A : Type*} [NonUnitalNonAssocRing A] (x y z : A) :
    stdId3Right ![x, y, z] =
      weaklyAssociativePoly z y x - weaklyAssociativePoly z x y - stdId3Left ![z, y, x] := by
  rw [stdId3Right_eq, stdId3Left_eq]
  unfold weaklyAssociativePoly associator
  simp only [vec3_zero, vec3_one, vec3_two]
  abel

/-! ### 3. Degree-4 Identities from Section 5 -/

/-- First new degree-$4$ multilinear polynomial identity for $\mathfrak{perm}$ mutations:
`⟨⟨⟨a, b⟩, c⟩, d⟩ + ⟨⟨⟨c, d⟩, a⟩, b⟩ - (⟨⟨⟨a, d⟩, c⟩, b⟩ + ⟨⟨⟨c, b⟩, a⟩, d⟩)`. -/
def deg4PermPoly1 {A : Type*} [NonUnitalNonAssocRing A] (a b c d : A) : A :=
  (((a * b) * c) * d + ((c * d) * a) * b) - (((a * d) * c) * b + ((c * b) * a) * d)

/-- Second new degree-$4$ multilinear polynomial identity for $\mathfrak{perm}$ mutations:
`(⟨⟨a, b⟩, ⟨d, c⟩⟩ + ⟨⟨c, ⟨b, a⟩⟩, d⟩ + ⟨⟨⟨b, a⟩, c⟩, d⟩) -
 (⟨⟨⟨a, b⟩, d⟩, c⟩ + ⟨⟨⟨b, c⟩, a⟩, d⟩ + ⟨⟨⟨c, a⟩, b⟩, d⟩)`. -/
def deg4PermPoly2 {A : Type*} [NonUnitalNonAssocRing A] (a b c d : A) : A :=
  ((a * b) * (d * c) + (c * (b * a)) * d + ((b * a) * c) * d) -
    (((a * b) * d) * c + ((b * c) * a) * d + ((c * a) * b) * d)

/-- `deg4PermPoly1 a b c d = 0` holds in every $(p,q)$-mutation of a $\mathfrak{perm}$ ring. -/
theorem deg4PermPoly1_mutation_eq_zero {P : Type*} [NonUnitalRing P] [IsPermRing P]
    (p q : P) (a b c d : MutationAlg p q) :
    deg4PermPoly1 a b c d = 0 := by
  unfold deg4PermPoly1
  apply MutationAlg.ext
  rw [ofMutation_sub, ofMutation_add, ofMutation_add, ofMutation_zero,
    ofMutation_left4_norm, ofMutation_left4_norm, ofMutation_left4_norm, ofMutation_left4_norm]
  rw [permFold6_tup 4 1 2 3 0 5 (by decide)
        (ofMutation p q a, p, ofMutation p q b, p, ofMutation p q c, p) (ofMutation p q d),
    permFold6_tup 4 1 2 3 0 5 (by decide)
        (ofMutation p q a, p, ofMutation p q b, p, ofMutation p q c, q) (ofMutation p q d),
    permFold6_tup 4 1 2 3 0 5 (by decide)
        (ofMutation p q a, p, ofMutation p q b, q, ofMutation p q c, q) (ofMutation p q d),
    permFold6_tup 2 1 0 3 4 5 (by decide)
        (ofMutation p q c, p, ofMutation p q a, q, ofMutation p q d, q) (ofMutation p q b),
    permFold6_tup 4 1 2 3 0 5 (by decide)
        (ofMutation p q a, p, ofMutation p q d, p, ofMutation p q c, p) (ofMutation p q b),
    permFold6_tup 4 1 2 3 0 5 (by decide)
        (ofMutation p q a, p, ofMutation p q d, p, ofMutation p q c, q) (ofMutation p q b),
    permFold6_tup 4 1 2 3 0 5 (by decide)
        (ofMutation p q a, p, ofMutation p q d, q, ofMutation p q c, q) (ofMutation p q b),
    permFold6_tup 0 1 4 3 2 5 (by decide)
        (ofMutation p q c, p, ofMutation p q b, p, ofMutation p q d, q) (ofMutation p q a),
    permFold6_tup 0 1 4 3 2 5 (by decide)
        (ofMutation p q c, p, ofMutation p q b, q, ofMutation p q d, q) (ofMutation p q a),
    permFold6_tup 2 1 0 3 4 5 (by decide)
        (ofMutation p q a, p, ofMutation p q c, q, ofMutation p q b, q) (ofMutation p q d),
    permFold6_tup 4 1 2 3 0 5 (by decide)
        (ofMutation p q b, q, ofMutation p q a, q, ofMutation p q d, q) (ofMutation p q c),
    permFold6_tup 0 1 4 3 2 5 (by decide)
        (ofMutation p q a, p, ofMutation p q b, p, ofMutation p q d, q) (ofMutation p q c),
    permFold6_tup 0 1 4 3 2 5 (by decide)
        (ofMutation p q a, p, ofMutation p q b, q, ofMutation p q d, q) (ofMutation p q c),
    permFold6_tup 4 1 2 3 0 5 (by decide)
        (ofMutation p q b, q, ofMutation p q c, q, ofMutation p q d, q) (ofMutation p q a)]
  abel

private lemma permFold6_swap24 {P : Type*} [NonUnitalRing P] [IsPermRing P]
    (x₀ x₁ x₂ x₃ x₄ x₅ z : P) :
    permFold (↑[x₀, x₁, x₄, x₃, x₂, x₅] : Multiset P) z =
      permFold (↑[x₀, x₁, x₂, x₃, x₄, x₅] : Multiset P) z :=
  permFold6_tup 0 1 4 3 2 5 (by decide) (x₀, x₁, x₂, x₃, x₄, x₅) z

private lemma permFold6_swap02 {P : Type*} [NonUnitalRing P] [IsPermRing P]
    (x₀ x₁ x₂ x₃ x₄ x₅ z : P) :
    permFold (↑[x₂, x₁, x₀, x₃, x₄, x₅] : Multiset P) z =
      permFold (↑[x₀, x₁, x₂, x₃, x₄, x₅] : Multiset P) z :=
  permFold6_tup 2 1 0 3 4 5 (by decide) (x₀, x₁, x₂, x₃, x₄, x₅) z

private lemma permFold6_swap0123 {P : Type*} [NonUnitalRing P] [IsPermRing P]
    (x₀ x₁ x₂ x₃ x₄ x₅ z : P) :
    permFold (↑[x₂, x₃, x₀, x₁, x₄, x₅] : Multiset P) z =
      permFold (↑[x₀, x₁, x₂, x₃, x₄, x₅] : Multiset P) z :=
  permFold6_tup 2 3 0 1 4 5 (by decide) (x₀, x₁, x₂, x₃, x₄, x₅) z

private lemma permFold6_cyc41230 {P : Type*} [NonUnitalRing P] [IsPermRing P]
    (x₀ x₁ x₂ x₃ x₄ x₅ z : P) :
    permFold (↑[x₄, x₁, x₂, x₃, x₀, x₅] : Multiset P) z =
      permFold (↑[x₀, x₁, x₂, x₃, x₄, x₅] : Multiset P) z :=
  permFold6_tup 4 1 2 3 0 5 (by decide) (x₀, x₁, x₂, x₃, x₄, x₅) z

private lemma permFold6_cyc43012 {P : Type*} [NonUnitalRing P] [IsPermRing P]
    (x₀ x₁ x₂ x₃ x₄ x₅ z : P) :
    permFold (↑[x₄, x₃, x₀, x₁, x₂, x₅] : Multiset P) z =
      permFold (↑[x₀, x₁, x₂, x₃, x₄, x₅] : Multiset P) z :=
  permFold6_tup 4 3 0 1 2 5 (by decide) (x₀, x₁, x₂, x₃, x₄, x₅) z

private lemma permFold6_cyc23410 {P : Type*} [NonUnitalRing P] [IsPermRing P]
    (x₀ x₁ x₂ x₃ x₄ x₅ z : P) :
    permFold (↑[x₂, x₃, x₄, x₁, x₀, x₅] : Multiset P) z =
      permFold (↑[x₀, x₁, x₂, x₃, x₄, x₅] : Multiset P) z :=
  permFold6_tup 2 3 4 1 0 5 (by decide) (x₀, x₁, x₂, x₃, x₄, x₅) z

/-- `deg4PermPoly2 a b c d = 0` holds in every $(p,q)$-mutation of a $\mathfrak{perm}$ ring. -/
theorem deg4PermPoly2_mutation_eq_zero {P : Type*} [NonUnitalRing P] [IsPermRing P]
    (p q : P) (a b c d : MutationAlg p q) :
    deg4PermPoly2 a b c d = 0 := by
  unfold deg4PermPoly2
  apply MutationAlg.ext
  rw [ofMutation_sub, ofMutation_add, ofMutation_add, ofMutation_add, ofMutation_add,
    ofMutation_zero, ofMutation_bal4_norm, ofMutation_mid4_norm,
    ofMutation_left4_norm, ofMutation_left4_norm, ofMutation_left4_norm, ofMutation_left4_norm]
  rw [permFold6_swap24 (ofMutation p q a) p (ofMutation p q c) p (ofMutation p q d) q
        (ofMutation p q b),
    permFold6_swap24 (ofMutation p q b) q (ofMutation p q c) p (ofMutation p q d) q
        (ofMutation p q a),
    permFold6_swap24 (ofMutation p q a) p (ofMutation p q c) q (ofMutation p q d) q
        (ofMutation p q b),
    permFold6_swap24 (ofMutation p q b) q (ofMutation p q c) q (ofMutation p q d) q
        (ofMutation p q a),
    permFold6_cyc41230 (ofMutation p q a) p (ofMutation p q b) p (ofMutation p q c) p
        (ofMutation p q d),
    permFold6_cyc41230 (ofMutation p q a) p (ofMutation p q b) p (ofMutation p q c) q
        (ofMutation p q d),
    permFold6_cyc41230 (ofMutation p q a) p (ofMutation p q b) q (ofMutation p q c) q
        (ofMutation p q d),
    permFold6_swap02 (ofMutation p q b) p (ofMutation p q c) p (ofMutation p q d) q
        (ofMutation p q a),
    permFold6_swap0123 (ofMutation p q a) p (ofMutation p q c) q (ofMutation p q d) q
        (ofMutation p q b),
    permFold6_swap02 (ofMutation p q a) p (ofMutation p q b) q (ofMutation p q d) q
        (ofMutation p q c),
    permFold6_swap02 (ofMutation p q a) q (ofMutation p q b) q (ofMutation p q d) q
        (ofMutation p q c),
    permFold6_swap02 (ofMutation p q a) p (ofMutation p q b) p (ofMutation p q c) p
        (ofMutation p q d),
    permFold6_swap02 (ofMutation p q a) p (ofMutation p q b) p (ofMutation p q c) q
        (ofMutation p q d),
    permFold6_swap02 (ofMutation p q a) p (ofMutation p q b) q (ofMutation p q c) q
        (ofMutation p q d),
    permFold6_swap02 (ofMutation p q a) p (ofMutation p q b) p (ofMutation p q d) q
        (ofMutation p q c),
    permFold6_cyc43012 (ofMutation p q a) p (ofMutation p q b) p (ofMutation p q c) p
        (ofMutation p q d),
    permFold6_cyc43012 (ofMutation p q a) p (ofMutation p q b) p (ofMutation p q c) q
        (ofMutation p q d),
    permFold6_cyc23410 (ofMutation p q a) p (ofMutation p q b) p (ofMutation p q c) q
        (ofMutation p q d),
    permFold6_cyc23410 (ofMutation p q a) q (ofMutation p q b) p (ofMutation p q c) q
        (ofMutation p q d),
    permFold6_tup 0 3 2 1 4 5 (by decide)
        (ofMutation p q a, p, ofMutation p q b, q, ofMutation p q c, q) (ofMutation p q d),
    permFold6_tup 4 1 0 3 2 5 (by decide)
        (ofMutation p q a, p, ofMutation p q b, q, ofMutation p q c, q) (ofMutation p q d),
    permFold6_cyc23410 (ofMutation p q a) p (ofMutation p q b) p (ofMutation p q c) p
        (ofMutation p q d),
    permFold6_swap02 (ofMutation p q a) p (ofMutation p q c) p (ofMutation p q d) q
        (ofMutation p q b),
    permFold6_swap02 (ofMutation p q a) p (ofMutation p q c) q (ofMutation p q d) q
        (ofMutation p q b),
    permFold6_swap0123 (ofMutation p q b) q (ofMutation p q c) p (ofMutation p q d) q
        (ofMutation p q a),
    permFold6_swap02 (ofMutation p q a) q (ofMutation p q c) q (ofMutation p q d) q
        (ofMutation p q b)]
  abel

/-- Non-unital algebra homomorphisms preserve `stdId3Left`. -/
theorem map_stdId3Left {K A B : Type*} [CommRing K] [NonUnitalNonAssocRing A] [Module K A]
    [NonUnitalNonAssocRing B] [Module K B] (f : A →ₙₐ[K] B) (a b c : A) :
    f (stdId3Left ![a, b, c]) = stdId3Left ![f a, f b, f c] := by
  unfold stdId3Left; rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, Units.smul_def, map_zsmul, map_mul, map_mul]
  have h : ∀ k : Fin 3, f (![a, b, c] k) = ![f a, f b, f c] k := fun k ↦ by fin_cases k <;> rfl
  rw [h, h, h]

/-- Non-unital algebra homomorphisms preserve `weaklyAssociativePoly`. -/
theorem map_weaklyAssociativePoly {K A B : Type*} [CommRing K] [NonUnitalNonAssocRing A]
    [Module K A] [NonUnitalNonAssocRing B] [Module K B] (f : A →ₙₐ[K] B) (a b c : A) :
    f (weaklyAssociativePoly a b c) = weaklyAssociativePoly (f a) (f b) (f c) := by
  simp only [weaklyAssociativePoly, associator_apply, map_add, map_sub, map_mul]

/-- Non-unital algebra homomorphisms preserve `polyHBar`. -/
theorem map_polyHBar {K A B : Type*} [CommRing K] [NonUnitalNonAssocRing A] [Module K A]
    [NonUnitalNonAssocRing B] [Module K B] (f : A →ₙₐ[K] B) (a b c d : A) :
    f (polyHBar a b c d) = polyHBar (f a) (f b) (f c) (f d) := by
  simp only [polyHBar, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [map_sub, map_mul]
  have h : ∀ k : Fin 3, f (![a, b, c] k) = ![f a, f b, f c] k := fun k ↦ by fin_cases k <;> rfl
  rw [h, h, h]

/-- Non-unital algebra homomorphisms preserve `polyIBar`. -/
theorem map_polyIBar {K A B : Type*} [CommRing K] [NonUnitalNonAssocRing A] [Module K A]
    [NonUnitalNonAssocRing B] [Module K B] (f : A →ₙₐ[K] B) (a b c d : A) :
    f (polyIBar a b c d) = polyIBar (f a) (f b) (f c) (f d) := by
  simp only [polyIBar, associator_apply, jordanProd, map_add, map_sub, map_mul]

/-- Non-unital algebra homomorphisms preserve `deg4PermPoly1`. -/
theorem map_deg4PermPoly1 {K A B : Type*} [CommRing K] [NonUnitalNonAssocRing A] [Module K A]
    [NonUnitalNonAssocRing B] [Module K B] (f : A →ₙₐ[K] B) (a b c d : A) :
    f (deg4PermPoly1 a b c d) = deg4PermPoly1 (f a) (f b) (f c) (f d) := by
  simp only [deg4PermPoly1, map_add, map_sub, map_mul]

/-- Non-unital algebra homomorphisms preserve `deg4PermPoly2`. -/
theorem map_deg4PermPoly2 {K A B : Type*} [CommRing K] [NonUnitalNonAssocRing A] [Module K A]
    [NonUnitalNonAssocRing B] [Module K B] (f : A →ₙₐ[K] B) (a b c d : A) :
    f (deg4PermPoly2 a b c d) = deg4PermPoly2 (f a) (f b) (f c) (f d) := by
  simp only [deg4PermPoly2, map_add, map_sub, map_mul]

end Papers.arxiv_2410_10823
