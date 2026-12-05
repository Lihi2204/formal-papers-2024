module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yikai Chao, Josh Gabel, Carlye Larson,
   George David Nasr, "Revisiting Dice Relabeling using Cyclotomic Polynomials",
   arXiv:2408.10331 (v2), https://arxiv.org/abs/2408.10331. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Ring.GeomSum

/-!
# Dice, Roll-Sum Frequencies, and Generating Polynomials

This module defines the foundational objects for dice relabeling in Lean with standard axioms,
following Yikai Chao, Josh Gabel, Carlye Larson, and George David Nasr, *Revisiting Dice Relabeling
using Cyclotomic Polynomials* (`arXiv:2408.10331v2`).

A die is modeled by its multiset of positive integer face labels (`Die`), with size given by face
cardinality and roll-sum distributions defined by Minkowski multiset addition (`multisetAdd`,
`pairSums`, `rollSums`). Encoding a die by its integer generating polynomial (`Die.genPoly`)
identifies valid dice bijectively with polynomials in `ℤ[X]` having nonnegative coefficients and
zero constant term (`IsDiePoly`, `dieOfPoly`), and identifies equal roll-sum frequencies with
equality of products of generating polynomials (`sameSumFreq_iff_prod_genPoly_eq`,
`samePairSumFreq_iff_mul_genPoly_eq`).

## Main declarations

* `Papers.arxiv_2408_10331.Die`, `Papers.arxiv_2408_10331.standardDie`: genuine dice with
  positive integer face labels and the standard `m`-sided die `{1, ..., m}`.
* `Papers.arxiv_2408_10331.multisetAdd`, `Papers.arxiv_2408_10331.pairSums`,
  `Papers.arxiv_2408_10331.rollSums`, `Papers.arxiv_2408_10331.SamePairSumFreq`,
  `Papers.arxiv_2408_10331.SameSumFreq`: pairwise and `n`-dice roll-sum frequency multisets and
  frequency-equivalence relations.
* `Papers.arxiv_2408_10331.Die.genPoly`, `Papers.arxiv_2408_10331.IsNonnegPoly`,
  `Papers.arxiv_2408_10331.IsDiePoly`, `Papers.arxiv_2408_10331.dieOfPoly`,
  `Papers.arxiv_2408_10331.freqPoly`: generating polynomials of dice, characterization of die
  polynomials, inverse bijection `dieOfPoly`, and the standard frequency polynomial.

## Source correspondence

* Section 2: `Die`, `Die.size`, `standardDie`.
* Section 3, generating-function correspondence: `Die.genPoly`, `freqPoly`,
  `IsNonnegPoly`, `IsDiePoly`, `dieOfPoly`, `exists_genPoly_eq_iff`,
  `genPoly_standardDie_mul_X_sub_one`, `sameSumFreq_iff_prod_genPoly_eq`,
  `samePairSumFreq_iff_mul_genPoly_eq`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2408_10331

/-! ### 1. Genuine Dice and Roll-Sum Frequencies -/

/-- A die modeled by its multiset of positive integer face labels. -/
@[ext]
structure Die where
  /-- The multiset of positive integer labels on the faces of the die. -/
  faces : Multiset ℕ
  /-- Every face label on a die is at least `1`. -/
  faces_pos : ∀ l ∈ faces, 1 ≤ l

/-- Equality of dice is decidable via equality of their face multisets. -/
instance instDecidableEqDie : DecidableEq Die :=
  fun D₁ D₂ ↦ decidable_of_iff (D₁.faces = D₂.faces) Die.ext_iff.symm

@[simp] theorem Die.zero_notMem_faces (D : Die) : 0 ∉ D.faces :=
  fun h0 ↦ Nat.not_succ_le_zero 0 (D.faces_pos 0 h0)

@[grind =] theorem Die.count_faces_zero (D : Die) : D.faces.count 0 = 0 :=
  Multiset.count_eq_zero.mpr D.zero_notMem_faces

/-- The size (number of faces) of a die. -/
def Die.size (D : Die) : ℕ := D.faces.card

theorem Die.size_def (D : Die) : D.size = D.faces.card := by rfl
@[simp, grind =] theorem Die.card_faces (D : Die) : D.faces.card = D.size := by rfl

/-- The standard `m`-sided die labeled with `1, 2, ..., m` once each. -/
def standardDie (m : ℕ) : Die where
  faces := (Finset.Icc 1 m).val
  faces_pos _ hl := (Finset.mem_Icc.mp hl).1

theorem standardDie_def (m : ℕ) :
    standardDie m = ⟨(Finset.Icc 1 m).val, fun _ hl ↦ (Finset.mem_Icc.mp hl).1⟩ := by rfl

@[simp, grind =] theorem faces_standardDie (m : ℕ) :
    (standardDie m).faces = (Finset.Icc 1 m).val := by rfl

theorem mem_faces_standardDie {m j : ℕ} : j ∈ (standardDie m).faces ↔ 1 ≤ j ∧ j ≤ m := by
  rw [faces_standardDie, Finset.mem_val, Finset.mem_Icc]

@[simp, grind =] theorem size_standardDie (m : ℕ) : (standardDie m).size = m := by
  change (Finset.Icc 1 m).card = m; rw [Nat.card_Icc]; lia

@[grind =] theorem count_faces_standardDie (m j : ℕ) :
    (standardDie m).faces.count j = if 1 ≤ j ∧ j ≤ m then 1 else 0 := by
  rw [faces_standardDie]; split_ifs with h
  · exact Multiset.count_eq_one_of_mem (Finset.Icc 1 m).nodup
      (Finset.mem_val.mpr (Finset.mem_Icc.mpr h))
  · exact Multiset.count_eq_zero.mpr fun hm ↦ h (Finset.mem_Icc.mp (Finset.mem_val.mp hm))

@[simp] theorem standardDie_inj {m₁ m₂ : ℕ} : standardDie m₁ = standardDie m₂ ↔ m₁ = m₂ :=
  ⟨fun h ↦ by simpa using congrArg Die.size h, fun h ↦ h ▸ rfl⟩

/-- Minkowski sum of two multisets of natural numbers. -/
def multisetAdd (A B : Multiset ℕ) : Multiset ℕ := (A ×ˢ B).map fun p ↦ p.1 + p.2

theorem multisetAdd_def (A B : Multiset ℕ) :
    multisetAdd A B = (A ×ˢ B).map fun p ↦ p.1 + p.2 := by rfl

@[simp] theorem multisetAdd_zero_empty (A : Multiset ℕ) : multisetAdd 0 A = 0 := by
  simp [multisetAdd]

@[simp] theorem multisetAdd_empty_zero (A : Multiset ℕ) : multisetAdd A 0 = 0 := by
  simp [multisetAdd]

theorem multisetAdd_cons_left (a : ℕ) (A B : Multiset ℕ) :
    multisetAdd (a ::ₘ A) B = B.map (a + ·) + multisetAdd A B := by
  simp [multisetAdd, Multiset.cons_product]

theorem multisetAdd_add_left (A₁ A₂ B : Multiset ℕ) :
    multisetAdd (A₁ + A₂) B = multisetAdd A₁ B + multisetAdd A₂ B := by
  simp [multisetAdd, Multiset.add_product]

theorem multisetAdd_add_right (A B₁ B₂ : Multiset ℕ) :
    multisetAdd A (B₁ + B₂) = multisetAdd A B₁ + multisetAdd A B₂ := by
  simp [multisetAdd, Multiset.product_add]

@[simp] theorem multisetAdd_singleton_zero_left (A : Multiset ℕ) : multisetAdd {0} A = A := by
  rw [← Multiset.cons_zero, multisetAdd_cons_left]; simp

@[simp] theorem multisetAdd_singleton_zero_right (A : Multiset ℕ) : multisetAdd A {0} = A := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih => rw [multisetAdd_cons_left, ih]; simp

private lemma count_map_add_left (a : ℕ) (B : Multiset ℕ) (j : ℕ) :
    (B.map (a + ·)).count j = if a ≤ j then B.count (j - a) else 0 := by
  split_ifs with h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h; rw [add_tsub_cancel_left]
    exact Multiset.count_map_eq_count' (a + ·) B (add_right_injective a) k
  · rw [Multiset.count_eq_zero]; intro hj; rcases Multiset.mem_map.mp hj with ⟨b, _, rfl⟩; lia

/-- Multiplicity of `j` in `multisetAdd A B` as the antidiagonal convolution of multiplicities. -/
theorem count_multisetAdd (A B : Multiset ℕ) (j : ℕ) :
    (multisetAdd A B).count j = ∑ p ∈ Finset.antidiagonal j, A.count p.1 * B.count p.2 := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih =>
    rw [multisetAdd_cons_left, Multiset.count_add, count_map_add_left, ih]
    have hsum : (∑ p ∈ Finset.antidiagonal j, (if p.1 = a then 1 else 0) * B.count p.2) =
        if a ≤ j then B.count (j - a) else 0 := by
      split_ifs with ha
      · rw [Finset.sum_eq_single (a, j - a)]
        · simp
        · intro p hp hne; rw [Finset.mem_antidiagonal] at hp; split_ifs with hpa
          · exfalso; apply hne; ext <;> lia
          · simp
        · intro hmem; exfalso; apply hmem; rw [Finset.mem_antidiagonal]; lia
      · refine Finset.sum_eq_zero fun p hp ↦ ?_
        rw [Finset.mem_antidiagonal] at hp; split_ifs with hpa <;> lia
    rw [← hsum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [Multiset.count_cons, add_mul]; ring

/-- Minkowski multiset addition is commutative. -/
theorem multisetAdd_comm (A B : Multiset ℕ) : multisetAdd A B = multisetAdd B A := by
  ext j; rw [count_multisetAdd, count_multisetAdd, ← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma multisetAdd_map_add_left (a : ℕ) (B C : Multiset ℕ) :
    multisetAdd (B.map (a + ·)) C = (multisetAdd B C).map (a + ·) := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons b B ihB =>
    rw [Multiset.map_cons, multisetAdd_cons_left, multisetAdd_cons_left, Multiset.map_add, ihB]
    simp [add_assoc]

/-- Minkowski multiset addition is associative. -/
theorem multisetAdd_assoc (A B C : Multiset ℕ) :
    multisetAdd (multisetAdd A B) C = multisetAdd A (multisetAdd B C) := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih =>
    rw [multisetAdd_cons_left, multisetAdd_add_left, ih, multisetAdd_cons_left,
      multisetAdd_map_add_left]

/-- Commutativity of Minkowski multiset addition `multisetAdd`. -/
instance instCommutativeMultisetAdd : Std.Commutative multisetAdd := ⟨multisetAdd_comm⟩

/-- Associativity of Minkowski multiset addition `multisetAdd`. -/
instance instAssociativeMultisetAdd : Std.Associative multisetAdd := ⟨multisetAdd_assoc⟩

/-- The multiset of all `D₁.size * D₂.size` pairwise face sums of two dice `D₁` and `D₂`. -/
def pairSums (D₁ D₂ : Die) : Multiset ℕ := (D₁.faces ×ˢ D₂.faces).map fun p ↦ p.1 + p.2

theorem pairSums_def (D₁ D₂ : Die) :
    pairSums D₁ D₂ = (D₁.faces ×ˢ D₂.faces).map fun p ↦ p.1 + p.2 := by rfl

theorem pairSums_eq_multisetAdd (D₁ D₂ : Die) :
    pairSums D₁ D₂ = multisetAdd D₁.faces D₂.faces := by rfl

/-- Pairwise face sums of two dice are symmetric in the two dice. -/
theorem pairSums_comm (D₁ D₂ : Die) : pairSums D₁ D₂ = pairSums D₂ D₁ :=
  multisetAdd_comm D₁.faces D₂.faces

/-- Two pairs of dice `(D₁, D₂)` and `(E₁, E₂)` have the same frequencies of all possible sums. -/
def SamePairSumFreq (D₁ D₂ E₁ E₂ : Die) : Prop := pairSums D₁ D₂ = pairSums E₁ E₂

theorem samePairSumFreq_def (D₁ D₂ E₁ E₂ : Die) :
    SamePairSumFreq D₁ D₂ E₁ E₂ = (pairSums D₁ D₂ = pairSums E₁ E₂) := by rfl

theorem samePairSumFreq_iff_count {D₁ D₂ E₁ E₂ : Die} :
    SamePairSumFreq D₁ D₂ E₁ E₂ ↔
      ∀ j : ℕ, (pairSums D₁ D₂).count j = (pairSums E₁ E₂).count j := Multiset.ext

/-- Reflexivity of `SamePairSumFreq`. -/
theorem SamePairSumFreq.refl (D₁ D₂ : Die) : SamePairSumFreq D₁ D₂ D₁ D₂ := by rfl

/-- Symmetry of `SamePairSumFreq`. -/
@[symm] theorem SamePairSumFreq.symm {D₁ D₂ E₁ E₂ : Die} (h : SamePairSumFreq D₁ D₂ E₁ E₂) :
    SamePairSumFreq E₁ E₂ D₁ D₂ := Eq.symm h

/-- Transitivity of `SamePairSumFreq`. -/
@[trans] theorem SamePairSumFreq.trans {D₁ D₂ E₁ E₂ F₁ F₂ : Die}
    (h₁ : SamePairSumFreq D₁ D₂ E₁ E₂) (h₂ : SamePairSumFreq E₁ E₂ F₁ F₂) :
    SamePairSumFreq D₁ D₂ F₁ F₂ := Eq.trans h₁ h₂

/-- Swapping the first pair of dice preserves `SamePairSumFreq`. -/
theorem samePairSumFreq_comm_left (D₁ D₂ E₁ E₂ : Die) :
    SamePairSumFreq D₁ D₂ E₁ E₂ ↔ SamePairSumFreq D₂ D₁ E₁ E₂ := by
  simp only [SamePairSumFreq, pairSums_comm D₁ D₂]

/-- Swapping the second pair of dice preserves `SamePairSumFreq`. -/
theorem samePairSumFreq_comm_right (D₁ D₂ E₁ E₂ : Die) :
    SamePairSumFreq D₁ D₂ E₁ E₂ ↔ SamePairSumFreq D₁ D₂ E₂ E₁ := by
  simp only [SamePairSumFreq, pairSums_comm E₁ E₂]

/-- The multiset of all possible face-sum outcomes when rolling a multiset `S` of dice. -/
def rollSums (S : Multiset Die) : Multiset ℕ := (S.map Die.faces).fold multisetAdd {0}

theorem rollSums_def (S : Multiset Die) :
    rollSums S = (S.map Die.faces).fold multisetAdd {0} := by rfl

@[simp] theorem rollSums_zero : rollSums 0 = {0} := by rfl

@[simp] theorem rollSums_cons (D : Die) (S : Multiset Die) :
    rollSums (D ::ₘ S) = multisetAdd D.faces (rollSums S) := by simp [rollSums]

@[simp] theorem rollSums_singleton (D : Die) : rollSums {D} = D.faces := by
  rw [← Multiset.cons_zero, rollSums_cons, rollSums_zero, multisetAdd_singleton_zero_right]

/-- Roll sums of a disjoint union `S + T` of dice equal the Minkowski sum of their roll sums. -/
theorem rollSums_add (S T : Multiset Die) :
    rollSums (S + T) = multisetAdd (rollSums S) (rollSums T) := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons D S ih => rw [Multiset.cons_add, rollSums_cons, ih, rollSums_cons, multisetAdd_assoc]

theorem rollSums_pair (D₁ D₂ : Die) : rollSums {D₁, D₂} = pairSums D₁ D₂ := by
  rw [Multiset.insert_eq_cons, rollSums_cons, rollSums_singleton, pairSums_eq_multisetAdd]

/-- Two multisets of dice have the same frequencies of all possible roll sums. -/
def SameSumFreq (S T : Multiset Die) : Prop := rollSums S = rollSums T

theorem sameSumFreq_def (S T : Multiset Die) : SameSumFreq S T = (rollSums S = rollSums T) := by
  rfl

/-- Reflexivity of `SameSumFreq`. -/
@[refl] theorem SameSumFreq.refl (S : Multiset Die) : SameSumFreq S S := by rfl

/-- Symmetry of `SameSumFreq`. -/
@[symm] theorem SameSumFreq.symm {S T : Multiset Die} (h : SameSumFreq S T) : SameSumFreq T S :=
  Eq.symm h

/-- Transitivity of `SameSumFreq`. -/
@[trans] theorem SameSumFreq.trans {S T U : Multiset Die}
    (h₁ : SameSumFreq S T) (h₂ : SameSumFreq T U) : SameSumFreq S U := Eq.trans h₁ h₂

theorem sameSumFreq_pair_iff {D₁ D₂ E₁ E₂ : Die} :
    SameSumFreq {D₁, D₂} {E₁, E₂} ↔ SamePairSumFreq D₁ D₂ E₁ E₂ := by
  rw [sameSumFreq_def, rollSums_pair, rollSums_pair, samePairSumFreq_def]

/-! ### 2. Generating Polynomials and the Frequency-Polynomial Bijection -/

/-- The generating polynomial `∑_{l ∈ D.faces} X^l` of a die `D` over `ℤ`. -/
noncomputable def Die.genPoly (D : Die) : Polynomial ℤ :=
  (D.faces.map fun l ↦ (Polynomial.X : Polynomial ℤ) ^ l).sum

theorem Die.genPoly_def (D : Die) :
    D.genPoly = (D.faces.map fun l ↦ (Polynomial.X : Polynomial ℤ) ^ l).sum := by rfl

@[simp, grind =] theorem coeff_genPoly (D : Die) (j : ℕ) :
    D.genPoly.coeff j = (D.faces.count j : ℤ) := by
  rw [Die.genPoly]
  induction D.faces using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Polynomial.coeff_add, ih,
      Polynomial.coeff_X_pow, Multiset.count_cons]
    split_ifs with h
    · subst h; simp; ring
    · simp

@[grind =] theorem coeff_genPoly_zero (D : Die) : D.genPoly.coeff 0 = 0 := by simp

/-- Every coefficient of a die's generating polynomial is nonnegative. -/
theorem coeff_genPoly_nonneg (D : Die) (j : ℕ) : 0 ≤ D.genPoly.coeff j := by
  rw [coeff_genPoly]; exact Nat.cast_nonneg _

@[simp, grind =] theorem eval_zero_genPoly (D : Die) : D.genPoly.eval 0 = 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_genPoly_zero]

@[simp, grind =] theorem eval_one_genPoly (D : Die) : D.genPoly.eval 1 = (D.size : ℤ) := by
  rw [Die.genPoly, Die.size]
  induction D.faces using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Polynomial.eval_add, ih]; simp [add_comm]

/-- A die of positive size has nonzero generating polynomial. -/
theorem genPoly_ne_zero_of_size_pos {D : Die} (h : 0 < D.size) : D.genPoly ≠ 0 := by
  intro h0; have := eval_one_genPoly D; rw [h0, Polynomial.eval_zero] at this; lia

/-- Two dice with equal generating polynomials are equal. -/
theorem genPoly_injective : Function.Injective Die.genPoly := by
  intro D₁ D₂ h; ext j; simpa using congrArg (fun P : Polynomial ℤ ↦ P.coeff j) h

@[simp] theorem genPoly_eq_iff {D₁ D₂ : Die} : D₁.genPoly = D₂.genPoly ↔ D₁ = D₂ :=
  genPoly_injective.eq_iff

/-- A polynomial in `ℤ[X]` has nonnegative coefficients when every coefficient is `≥ 0`. -/
def IsNonnegPoly (P : Polynomial ℤ) : Prop := ∀ j : ℕ, 0 ≤ P.coeff j

theorem isNonnegPoly_def (P : Polynomial ℤ) : IsNonnegPoly P = ∀ j : ℕ, 0 ≤ P.coeff j := by rfl

@[simp] theorem isNonnegPoly_iff {P : Polynomial ℤ} :
    IsNonnegPoly P ↔ ∀ j : ℕ, 0 ≤ P.coeff j := by rfl

/-- The zero polynomial has nonnegative coefficients. -/
theorem isNonnegPoly_zero : IsNonnegPoly 0 := fun _ ↦ by simp

/-- The constant polynomial `1` has nonnegative coefficients. -/
theorem isNonnegPoly_one : IsNonnegPoly 1 := fun j ↦ by
  rw [Polynomial.coeff_one]; split_ifs <;> lia

/-- The indeterminate `X` has nonnegative coefficients. -/
theorem isNonnegPoly_X : IsNonnegPoly Polynomial.X := fun j ↦ by
  rw [Polynomial.coeff_X]; split_ifs <;> lia

/-- Every monomial `X^k` has nonnegative coefficients. -/
theorem isNonnegPoly_X_pow (k : ℕ) : IsNonnegPoly (Polynomial.X ^ k) := fun j ↦ by
  rw [Polynomial.coeff_X_pow]; split_ifs <;> lia

/-- A constant polynomial `C c` with `0 ≤ c` has nonnegative coefficients. -/
theorem isNonnegPoly_C {c : ℤ} (hc : 0 ≤ c) : IsNonnegPoly (Polynomial.C c) := fun j ↦ by
  rw [Polynomial.coeff_C]; split_ifs <;> lia

theorem isNonnegPoly_C_iff {c : ℤ} : IsNonnegPoly (Polynomial.C c) ↔ 0 ≤ c :=
  ⟨fun h ↦ by simpa using h 0, isNonnegPoly_C⟩

/-- Every natural-number constant `(n : ℤ[X])` has nonnegative coefficients. -/
theorem isNonnegPoly_natCast (n : ℕ) : IsNonnegPoly (n : Polynomial ℤ) := by
  rw [← Polynomial.C_eq_natCast]; exact isNonnegPoly_C (Nat.cast_nonneg n)

/-- Sums of polynomials with nonnegative coefficients have nonnegative coefficients. -/
theorem IsNonnegPoly.add {P Q : Polynomial ℤ} (hP : IsNonnegPoly P) (hQ : IsNonnegPoly Q) :
    IsNonnegPoly (P + Q) := fun j ↦ by
  rw [Polynomial.coeff_add]; exact add_nonneg (hP j) (hQ j)

/-- Products of polynomials with nonnegative coefficients have nonnegative coefficients. -/
theorem IsNonnegPoly.mul {P Q : Polynomial ℤ} (hP : IsNonnegPoly P) (hQ : IsNonnegPoly Q) :
    IsNonnegPoly (P * Q) := fun j ↦ by
  rw [Polynomial.coeff_mul]; exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hP p.1) (hQ p.2)

/-- Powers of a polynomial with nonnegative coefficients have nonnegative coefficients. -/
theorem IsNonnegPoly.pow {P : Polynomial ℤ} (hP : IsNonnegPoly P) (n : ℕ) :
    IsNonnegPoly (P ^ n) := by
  induction n with
  | zero => exact isNonnegPoly_one
  | succ n ih => rw [pow_succ]; exact ih.mul hP

/-- Finite sums of polynomials with nonnegative coefficients have nonnegative coefficients. -/
theorem isNonnegPoly_sum {ι : Type*} (s : Finset ι) {f : ι → Polynomial ℤ}
    (hf : ∀ i ∈ s, IsNonnegPoly (f i)) : IsNonnegPoly (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isNonnegPoly_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Finite products of polynomials with nonnegative coefficients have nonnegative coefficients. -/
theorem isNonnegPoly_prod {ι : Type*} (s : Finset ι) {f : ι → Polynomial ℤ}
    (hf : ∀ i ∈ s, IsNonnegPoly (f i)) : IsNonnegPoly (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isNonnegPoly_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Evaluating a polynomial with nonnegative coefficients at `1` yields a nonnegative integer. -/
theorem IsNonnegPoly.eval_one_nonneg {P : Polynomial ℤ} (hP : IsNonnegPoly P) :
    0 ≤ P.eval 1 := by
  rw [Polynomial.eval_eq_sum]; exact Finset.sum_nonneg fun j _ ↦ by simpa using hP j

/-- Substituting `X^k` (`Polynomial.expand ℤ k`) preserves nonnegative coefficients. -/
theorem IsNonnegPoly.expand {P : Polynomial ℤ} (hP : IsNonnegPoly P) (k : ℕ) :
    IsNonnegPoly (P.expand ℤ k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Polynomial.expand_zero]; exact isNonnegPoly_C hP.eval_one_nonneg
  · intro j; rw [Polynomial.coeff_expand hk]; split_ifs with h
    · exact hP _
    · exact le_rfl

/-- Every die's generating polynomial has nonnegative coefficients. -/
theorem isNonnegPoly_genPoly (D : Die) : IsNonnegPoly D.genPoly := coeff_genPoly_nonneg D

/-- A polynomial in `ℤ[X]` represents a die when all coefficients are `≥ 0` and `P.coeff 0 = 0`. -/
def IsDiePoly (P : Polynomial ℤ) : Prop := IsNonnegPoly P ∧ P.coeff 0 = 0

theorem isDiePoly_def (P : Polynomial ℤ) :
    IsDiePoly P = (IsNonnegPoly P ∧ P.coeff 0 = 0) := by rfl

@[simp] theorem isDiePoly_iff {P : Polynomial ℤ} :
    IsDiePoly P ↔ IsNonnegPoly P ∧ P.coeff 0 = 0 := by rfl

theorem isDiePoly_genPoly (D : Die) : IsDiePoly D.genPoly :=
  ⟨isNonnegPoly_genPoly D, coeff_genPoly_zero D⟩

/-- Every die polynomial is divisible by `X`. -/
theorem IsDiePoly.X_dvd {P : Polynomial ℤ} (hP : IsDiePoly P) : Polynomial.X ∣ P :=
  Polynomial.X_dvd_iff.mpr hP.2

@[grind =] theorem isDiePoly_X_mul_iff {Q : Polynomial ℤ} :
    IsDiePoly (Polynomial.X * Q) ↔ IsNonnegPoly Q := by
  refine ⟨fun ⟨hnonneg, _⟩ j ↦ ?_, fun hQ ↦ ⟨isNonnegPoly_X.mul hQ, by simp⟩⟩
  simpa [Polynomial.coeff_X_mul] using hnonneg (j + 1)

/-- Reconstructs the unique die whose generating polynomial is `P` from `hP : IsDiePoly P`. -/
noncomputable def dieOfPoly (P : Polynomial ℤ) (hP : IsDiePoly P) : Die where
  faces := P.support.val.bind fun j ↦ Multiset.replicate (P.coeff j).toNat j
  faces_pos l hl := by
    rcases Multiset.mem_bind.mp hl with ⟨j, hj, hlj⟩
    rw [Multiset.mem_replicate] at hlj
    have hj0 : j ≠ 0 := by intro rfl; exact (Polynomial.mem_support_iff.mp hj) hP.2
    lia

@[simp, grind =] theorem count_faces_dieOfPoly (P : Polynomial ℤ) (hP : IsDiePoly P) (j : ℕ) :
    (dieOfPoly P hP).faces.count j = (P.coeff j).toNat := by
  change Multiset.count j (P.support.val.bind fun i ↦ Multiset.replicate (P.coeff i).toNat i) = _
  rw [Multiset.count_bind]
  change (∑ i ∈ P.support, (Multiset.replicate (P.coeff i).toNat i).count j) = _
  simp only [Multiset.count_replicate]
  by_cases hj : j ∈ P.support
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; exact ite_eq_right hij
    · intro hnot; exact absurd hj hnot
  · rw [Finset.sum_eq_zero]
    · rw [Polynomial.notMem_support_iff.mp hj]; rfl
    · intro i hi; exact ite_eq_right fun h : i = j ↦ hj (h ▸ hi)

@[simp] theorem genPoly_dieOfPoly (P : Polynomial ℤ) (hP : IsDiePoly P) :
    (dieOfPoly P hP).genPoly = P := by
  ext j; rw [coeff_genPoly, count_faces_dieOfPoly, Int.toNat_of_nonneg (hP.1 j)]

@[simp] theorem dieOfPoly_genPoly (D : Die) (h : IsDiePoly D.genPoly := isDiePoly_genPoly D) :
    dieOfPoly D.genPoly h = D := genPoly_injective (genPoly_dieOfPoly D.genPoly h)

@[simp] theorem size_dieOfPoly {P : Polynomial ℤ} (hP : IsDiePoly P) :
    (dieOfPoly P hP).size = (P.eval 1).toNat := by
  have h := eval_one_genPoly (dieOfPoly P hP); rw [genPoly_dieOfPoly] at h; lia

/-- A polynomial in `ℤ[X]` is the generating polynomial of a die if and only if `IsDiePoly P`. -/
theorem exists_genPoly_eq_iff {P : Polynomial ℤ} :
    (∃ D : Die, D.genPoly = P) ↔ IsDiePoly P :=
  ⟨fun ⟨D, hD⟩ ↦ hD ▸ isDiePoly_genPoly D, fun hP ↦ ⟨dieOfPoly P hP, genPoly_dieOfPoly P hP⟩⟩

/-- Generating polynomial of the standard `m`-sided die as `∑_{i=1}^m X^i`. -/
theorem genPoly_standardDie (m : ℕ) :
    (standardDie m).genPoly = ∑ i ∈ Finset.Icc 1 m, (Polynomial.X : Polynomial ℤ) ^ i := by rfl

/-- Generating polynomial of the standard `m`-sided die factored as `X * ∑_{i=0}^{m-1} X^i`. -/
theorem genPoly_standardDie_eq_X_mul_geom_sum (m : ℕ) :
    (standardDie m).genPoly =
      Polynomial.X * ∑ i ∈ Finset.range m, (Polynomial.X : Polynomial ℤ) ^ i := by
  rw [genPoly_standardDie, Finset.mul_sum]
  refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; lia
  · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_Icc] at hi₁ hi₂; lia
  · intro j hj; rw [Finset.mem_range] at hj
    exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by lia, by lia⟩, by lia⟩
  · intro i hi; rw [Finset.mem_Icc] at hi; rw [← pow_succ', Nat.sub_add_cancel hi.1]

/-- Rational-function identity `(standardDie m).genPoly * (X - 1) = X * (X^m - 1)` in `ℤ[X]`. -/
theorem genPoly_standardDie_mul_X_sub_one (m : ℕ) :
    (standardDie m).genPoly * (Polynomial.X - 1) = Polynomial.X * (Polynomial.X ^ m - 1) := by
  rw [genPoly_standardDie_eq_X_mul_geom_sum, mul_assoc, geom_sum_mul]

/-- The frequency polynomial `(∑_{i=1}^m X^i)^n` for rolling `n` standard `m`-sided dice. -/
noncomputable def freqPoly (n m : ℕ) : Polynomial ℤ := (standardDie m).genPoly ^ n

theorem freqPoly_def (n m : ℕ) : freqPoly n m = (standardDie m).genPoly ^ n := by rfl
@[simp] theorem freqPoly_zero (m : ℕ) : freqPoly 0 m = 1 := pow_zero _
@[simp] theorem freqPoly_one (m : ℕ) : freqPoly 1 m = (standardDie m).genPoly := pow_one _

/-- Frequency polynomial for two standard `m`-sided dice. -/
theorem freqPoly_two (m : ℕ) : freqPoly 2 m = (standardDie m).genPoly ^ 2 := by rfl

/-- Coefficient `j` of the product of generating polynomials over `S` counts `j` in `rollSums S`. -/
theorem coeff_prod_genPoly (S : Multiset Die) (j : ℕ) :
    (S.map Die.genPoly).prod.coeff j = ((rollSums S).count j : ℤ) := by
  induction S using Multiset.induction_on generalizing j with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Polynomial.coeff_one, rollSums_zero,
      Multiset.count_singleton]
    split_ifs <;> simp
  | cons D S ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.coeff_mul, rollSums_cons,
      count_multisetAdd, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [coeff_genPoly, ih p.2, Nat.cast_mul]

/-- Coefficient `j` of `D₁.genPoly * D₂.genPoly` counts `j` in `pairSums D₁ D₂`. -/
theorem coeff_mul_genPoly (D₁ D₂ : Die) (j : ℕ) :
    (D₁.genPoly * D₂.genPoly).coeff j = ((pairSums D₁ D₂).count j : ℤ) := by
  have h := coeff_prod_genPoly {D₁, D₂} j
  rw [rollSums_pair] at h; simpa [Multiset.insert_eq_cons] using h

/-- Two multisets of dice have the same sum frequencies iff their generating-polynomial products
coincide. -/
theorem sameSumFreq_iff_prod_genPoly_eq {S T : Multiset Die} :
    SameSumFreq S T ↔ (S.map Die.genPoly).prod = (T.map Die.genPoly).prod := by
  rw [SameSumFreq, Multiset.ext]
  simp [AddMonoidAlgebra.ext_iff, DFunLike.ext_iff, coeff_prod_genPoly]

/-- Two pairs of dice have the same sum frequencies iff their generating-polynomial products
coincide. -/
theorem samePairSumFreq_iff_mul_genPoly_eq {D₁ D₂ E₁ E₂ : Die} :
    SamePairSumFreq D₁ D₂ E₁ E₂ ↔ D₁.genPoly * D₂.genPoly = E₁.genPoly * E₂.genPoly := by
  rw [← sameSumFreq_pair_iff, sameSumFreq_iff_prod_genPoly_eq]; simp [Multiset.insert_eq_cons]

theorem prod_genPoly_replicate_standardDie (n m : ℕ) :
    ((Multiset.replicate n (standardDie m)).map Die.genPoly).prod = freqPoly n m := by
  simp [freqPoly]

end Papers.arxiv_2408_10331
