module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suvadip Sana, "A scalar matching factor on
   the Birkhoff polytope characterizing permutation and uniform matrices", arXiv:2406.16284,
   https://arxiv.org/abs/2406.16284. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Vector and Product Inequalities

This module formalizes the finite sum-of-squares, Cauchy–Schwarz, normalized quadratic ratio, and
finite product inequalities and equality rigidity characterizations needed for the scalar matching
factor on bistochastic and `*`-positive matrices.

## Main declarations

- **Sum-of-squares vs. square-of-sum bounds and single-support rigidity**:
  `sum_sq_le_sq_sum_of_nonneg`, `sum_sq_eq_sq_sum_iff_of_nonneg`,
  `exists_eq_one_iff_sum_sq_eq_sq_sum_eq_one`, `existsUnique_eq_one_iff_sum_sq_eq_sq_sum_eq_one`,
  `existsUnique_ne_zero_iff_sum_sq_eq_sq_sum_pos`, `existsUnique_pos_iff_sum_sq_eq_sq_sum_pos`.
- **Lagrange identity and Cauchy–Schwarz bounds**:
  `two_mul_card_mul_sum_sq_sub_sq_sum`, `sq_sum_le_card_mul_sum_sq_real`,
  `sq_sum_eq_card_mul_sum_sq_iff`, `inv_card_le_sum_sq_of_sum_eq_one`,
  `sum_sq_eq_inv_card_iff_of_sum_eq_one`.
- **Normalized quadratic ratio**:
  `vecSqRatio`, `vecSqRatio_def`, `vecSqRatio_nonneg`, `vecSqRatio_le_one`,
  `vecSqRatio_eq_one_iff`, `inv_card_le_vecSqRatio`, `vecSqRatio_eq_inv_card_iff`.
- **Finite product bounds and equality characterizations**:
  `mul_eq_one_iff_of_nonneg_le_one`, `mul_eq_sq_iff_of_pos_le`,
  `prod_le_one_of_nonneg_le_one`, `prod_eq_one_iff_of_nonneg_le_one`,
  `pow_card_le_prod_of_le`, `prod_eq_pow_card_iff_of_pos_le`.

## Source correspondence

- Suvadip Sana, "A scalar matching factor on the Birkhoff polytope characterizing permutation and
  uniform matrices" (`arXiv:2406.16284`, Section 3):
  - `\label{lemma}` and `\label{0.1}` (unit-sum nonnegative single-support characterization):
    `exists_eq_one_iff_sum_sq_eq_sq_sum_eq_one`, `existsUnique_eq_one_iff_sum_sq_eq_sq_sum_eq_one`,
    together with `sum_sq_le_sq_sum_of_nonneg` and `sum_sq_eq_sq_sum_iff_of_nonneg`.
  - Modified positive-sum lemma and `\label{0.2}` (positive-sum single-support characterization):
    `existsUnique_ne_zero_iff_sum_sq_eq_sq_sum_pos`, `existsUnique_pos_iff_sum_sq_eq_sq_sum_pos`.
  - Row/column Cauchy–Schwarz inequalities and normalized ratio bounds:
    `two_mul_card_mul_sum_sq_sub_sq_sum`, `sq_sum_le_card_mul_sum_sq_real`,
    `sq_sum_eq_card_mul_sum_sq_iff`, `inv_card_le_sum_sq_of_sum_eq_one`,
    `sum_sq_eq_inv_card_iff_of_sum_eq_one`, `vecSqRatio`, `vecSqRatio_def`, `vecSqRatio_nonneg`,
    `vecSqRatio_le_one`, `vecSqRatio_eq_one_iff`, `inv_card_le_vecSqRatio`,
    `vecSqRatio_eq_inv_card_iff`.
  - Product bounds over rows and columns:
    `mul_eq_one_iff_of_nonneg_le_one`, `mul_eq_sq_iff_of_pos_le`,
    `prod_le_one_of_nonneg_le_one`, `prod_eq_one_iff_of_nonneg_le_one`,
    `pow_card_le_prod_of_le`, `prod_eq_pow_card_iff_of_pos_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_16284

/-! ### Sum of squares vs. square of sum for nonnegative vectors -/

/-- For a finite family of nonnegative real numbers on `s`, the sum of squares is at most the
square of the sum. -/
theorem sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, a i ^ 2 ≤ (∑ i ∈ s, a i) ^ 2 :=
  Finset.sum_sq_le_sq_sum_of_nonneg ha

/-- For nonnegative real numbers on `s`, the sum of squares equals the square of the sum if and
only if `a i = 0 ∨ a j = 0` for all distinct `i, j ∈ s`. -/
theorem sum_sq_eq_sq_sum_iff_of_nonneg {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, a i ^ 2 = (∑ i ∈ s, a i) ^ 2 ↔
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i = 0 ∨ a j = 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x t hx ih =>
    have hat : ∀ i ∈ t, 0 ≤ a i := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have hx0 : 0 ≤ a x := ha x (Finset.mem_insert_self x t)
    have hsum0 : 0 ≤ ∑ i ∈ t, a i := Finset.sum_nonneg hat
    have hqle : ∑ i ∈ t, a i ^ 2 ≤ (∑ i ∈ t, a i) ^ 2 :=
      sum_sq_le_sq_sum_of_nonneg t hat
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    have hsplit :
        (∑ i ∈ t, a i ^ 2 = (∑ i ∈ t, a i) ^ 2 ∧ (a x = 0 ∨ ∑ i ∈ t, a i = 0)) ↔
          (a x ^ 2 + ∑ i ∈ t, a i ^ 2 = (a x + ∑ i ∈ t, a i) ^ 2) := by
      constructor
      · rintro ⟨hq, hax | hs⟩
        · rw [hq, hax]
          ring
        · rw [hq, hs]
          ring
      · intro heq
        have hcross : 0 ≤ 2 * a x * ∑ i ∈ t, a i := by positivity
        have hdiff : 2 * a x * ∑ i ∈ t, a i + ((∑ i ∈ t, a i) ^ 2 - ∑ i ∈ t, a i ^ 2) = 0 := by
          linarith
        have h1 : 2 * a x * ∑ i ∈ t, a i = 0 := by linarith
        have h2 : (∑ i ∈ t, a i) ^ 2 - ∑ i ∈ t, a i ^ 2 = 0 := by linarith
        refine ⟨by linarith, ?_⟩
        rcases mul_eq_zero.mp h1 with h2ax | hs
        · exact Or.inl (by linarith)
        · exact Or.inr hs
    rw [← hsplit, ih hat, Finset.sum_eq_zero_iff_of_nonneg hat]
    constructor
    · rintro ⟨ht_pair, hzero⟩ i hi j hj hij
      rcases Finset.mem_insert.mp hi with rfl | hit <;>
        rcases Finset.mem_insert.mp hj with rfl | hjt
      · exact (hij rfl).elim
      · exact hzero.imp_right fun h ↦ h j hjt
      · exact (hzero.imp_right fun h ↦ h i hit).symm
      · exact ht_pair i hit j hjt hij
    · intro hall
      refine ⟨fun i hi j hj hij ↦
        hall i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij, ?_⟩
      by_cases hax : a x = 0
      · exact Or.inl hax
      · refine Or.inr fun j hj ↦ ?_
        have hne : x ≠ j := fun h ↦ hx (h ▸ hj)
        exact (hall x (Finset.mem_insert_self x t) j (Finset.mem_insert_of_mem hj) hne).resolve_left
          hax

/-- A finite tuple of nonnegative real numbers has an entry equal to `1` with all other entries
equal to `0` if and only if its sum of squares and square of sum both equal `1`. -/
theorem exists_eq_one_iff_sum_sq_eq_sq_sum_eq_one {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ k, 0 ≤ a k) :
    (∃ k, a k = 1 ∧ ∀ j, j ≠ k → a j = 0) ↔
      ∑ k, a k ^ 2 = (∑ k, a k) ^ 2 ∧ (∑ k, a k) ^ 2 = 1 := by
  constructor
  · rintro ⟨k, hk1, hkj⟩
    have hsum : ∑ j, a j = 1 := by
      rw [Finset.sum_eq_single k (fun j _ hj ↦ hkj j hj)
        (fun h ↦ (h (Finset.mem_univ k)).elim), hk1]
    have hsq : ∑ j, a j ^ 2 = 1 := by
      rw [Finset.sum_eq_single k (fun j _ hj ↦ by rw [hkj j hj, zero_pow two_ne_zero])
        (fun h ↦ (h (Finset.mem_univ k)).elim), hk1, one_pow]
    exact ⟨by rw [hsq, hsum, one_pow], by rw [hsum, one_pow]⟩
  · rintro ⟨heq, hsq1⟩
    have hsum0 : 0 ≤ ∑ k, a k := Finset.sum_nonneg fun k _ ↦ ha k
    have hsum1 : ∑ k, a k = 1 := by nlinarith
    have hne : ∃ k, a k ≠ 0 := by
      by_contra! hzero
      have hsum0' : ∑ k, a k = 0 := Finset.sum_eq_zero fun k _ ↦ hzero k
      linarith
    obtain ⟨k, hk⟩ := hne
    have hpair := (sum_sq_eq_sq_sum_iff_of_nonneg Finset.univ fun i _ ↦ ha i).mp heq
    have hkj : ∀ j, j ≠ k → a j = 0 := fun j hjk ↦
      (hpair j (Finset.mem_univ j) k (Finset.mem_univ k) hjk).resolve_right hk
    have hk1 : a k = 1 := by
      have hsingle : ∑ j, a j = a k :=
        Finset.sum_eq_single k (fun j _ hj ↦ hkj j hj) (fun h ↦ (h (Finset.mem_univ k)).elim)
      linarith
    exact ⟨k, hk1, hkj⟩

/-- Uniqueness form of the unit-sum characterization for nonnegative finite tuples. -/
theorem existsUnique_eq_one_iff_sum_sq_eq_sq_sum_eq_one {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ k, 0 ≤ a k) :
    (∃! k, a k = 1 ∧ ∀ j, j ≠ k → a j = 0) ↔
      ∑ k, a k ^ 2 = (∑ k, a k) ^ 2 ∧ (∑ k, a k) ^ 2 = 1 := by
  rw [← exists_eq_one_iff_sum_sq_eq_sq_sum_eq_one ha]
  constructor
  · rintro ⟨k, hk, _⟩
    exact ⟨k, hk⟩
  · rintro ⟨k, hk1, hkj⟩
    refine ⟨k, ⟨hk1, hkj⟩, fun k' ⟨hk'1, _⟩ ↦ ?_⟩
    by_contra hne
    have hzero : a k' = 0 := hkj k' hne
    linarith

/-- A finite tuple of nonnegative real numbers has a unique nonzero entry if and only if its sum
of squares equals the square of its sum and this common value is strictly positive. -/
theorem existsUnique_ne_zero_iff_sum_sq_eq_sq_sum_pos {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ k, 0 ≤ a k) :
    (∃! k, a k ≠ 0) ↔ ∑ k, a k ^ 2 = (∑ k, a k) ^ 2 ∧ 0 < (∑ k, a k) ^ 2 := by
  constructor
  · rintro ⟨k, hk, huniq⟩
    have hkj : ∀ j, j ≠ k → a j = 0 := by
      intro j hj
      by_contra hne
      exact hj (huniq j hne)
    have hsum : ∑ j, a j = a k :=
      Finset.sum_eq_single k (fun j _ hj ↦ hkj j hj) (fun h ↦ (h (Finset.mem_univ k)).elim)
    have hsq : ∑ j, a j ^ 2 = a k ^ 2 :=
      Finset.sum_eq_single k (fun j _ hj ↦ by rw [hkj j hj, zero_pow two_ne_zero])
        (fun h ↦ (h (Finset.mem_univ k)).elim)
    exact ⟨by rw [hsq, hsum], by rw [hsum]; exact sq_pos_of_ne_zero hk⟩
  · rintro ⟨heq, hpos⟩
    have hsum_ne : ∑ k, a k ≠ 0 := by
      intro hzero
      rw [hzero, zero_pow two_ne_zero] at hpos
      exact lt_irrefl 0 hpos
    have hex : ∃ k, a k ≠ 0 := by
      by_contra! hzero
      exact hsum_ne (Finset.sum_eq_zero fun k _ ↦ hzero k)
    obtain ⟨k, hk⟩ := hex
    have hpair := (sum_sq_eq_sq_sum_iff_of_nonneg Finset.univ fun i _ ↦ ha i).mp heq
    refine ⟨k, hk, fun j hj ↦ ?_⟩
    by_contra hne
    exact hj ((hpair j (Finset.mem_univ j) k (Finset.mem_univ k) hne).resolve_right hk)

/-- A finite tuple of nonnegative real numbers has a unique strictly positive entry if and only if
its sum of squares equals the square of its sum and this common value is strictly positive. -/
theorem existsUnique_pos_iff_sum_sq_eq_sq_sum_pos {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ k, 0 ≤ a k) :
    (∃! k, 0 < a k) ↔ ∑ k, a k ^ 2 = (∑ k, a k) ^ 2 ∧ 0 < (∑ k, a k) ^ 2 := by
  have hiff : (∃! k, 0 < a k) ↔ (∃! k, a k ≠ 0) :=
    existsUnique_congr fun k ↦ ⟨fun h ↦ h.ne', fun h ↦ lt_of_le_of_ne (ha k) h.symm⟩
  exact hiff.trans (existsUnique_ne_zero_iff_sum_sq_eq_sq_sum_pos ha)

/-! ### Lagrange identity and Cauchy–Schwarz bounds -/

/-- Ordered-pair Lagrange identity on `s`: twice
`(s.card : ℝ) * ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s, f i) ^ 2` equals the double sum of `(f i - f j) ^ 2`
over `s × s`. -/
theorem two_mul_card_mul_sum_sq_sub_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    2 * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s, f i) ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 := by
  have h1 : (s.card : ℝ) * ∑ j ∈ s, f j ^ 2 - (∑ i ∈ s, f i) ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, (f j ^ 2 - f i * f j) := by
    have hcard : (s.card : ℝ) * ∑ j ∈ s, f j ^ 2 = ∑ _i ∈ s, ∑ j ∈ s, f j ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have hsq : (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, ∑ j ∈ s, f i * f j := by
      rw [sq, Finset.sum_mul_sum]
    rw [hcard, hsq, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_sub_distrib]
  have h2 : (s.card : ℝ) * ∑ j ∈ s, f j ^ 2 - (∑ i ∈ s, f i) ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, (f i ^ 2 - f j * f i) := by
    rw [h1, Finset.sum_comm]
  rw [two_mul]
  conv_lhs =>
    lhs
    rw [h1]
  conv_lhs =>
    rhs
    rw [h2]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Finite Cauchy–Schwarz inequality for real sums:
`(∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2`. -/
theorem sq_sum_le_card_mul_sum_sq_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hlag := two_mul_card_mul_sum_sq_sub_sq_sum s f
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (f i - f j)
  linarith

/-- Equality holds in the finite Cauchy–Schwarz inequality if and only if `f` is constant on `s`. -/
theorem sq_sum_eq_card_mul_sum_sq_iff {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 = (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 ↔
      ∀ i ∈ s, ∀ j ∈ s, f i = f j := by
  calc (∑ i ∈ s, f i) ^ 2 = (s.card : ℝ) * ∑ i ∈ s, f i ^ 2
      ↔ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s, f i) ^ 2 = 0 := by
        rw [eq_comm, sub_eq_zero]
    _ ↔ 2 * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s, f i) ^ 2) = 0 := by
        simp
    _ ↔ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 = 0 := by
        rw [two_mul_card_mul_sum_sq_sub_sq_sum]
    _ ↔ ∀ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 = 0 :=
        Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
          Finset.sum_nonneg fun j _ ↦ sq_nonneg (f i - f j)
    _ ↔ ∀ i ∈ s, ∀ j ∈ s, f i = f j := by
        refine forall₂_congr fun i _ ↦ ?_
        rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (f i - f j)]
        exact forall₂_congr fun j _ ↦ by rw [sq_eq_zero_iff, sub_eq_zero]

/-- For `0 < n` and any real `n`-tuple summing to `1`, the sum of squares is at least `1 / n`. -/
theorem inv_card_le_sum_sq_of_sum_eq_one {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ}
    (hsum : ∑ k, a k = 1) :
    1 / (n : ℝ) ≤ ∑ k, a k ^ 2 := by
  have hcs := sq_sum_le_card_mul_sum_sq_real Finset.univ a
  rw [hsum, one_pow, Finset.card_fin] at hcs
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact (div_le_iff₀' hn_pos).mpr hcs

/-- For `0 < n` and any real `n`-tuple summing to `1`, the sum of squares equals `1 / n` if and
only if every coordinate equals `1 / n`. -/
theorem sum_sq_eq_inv_card_iff_of_sum_eq_one {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ}
    (hsum : ∑ k, a k = 1) :
    ∑ k, a k ^ 2 = 1 / (n : ℝ) ↔ ∀ k, a k = 1 / (n : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1 : ∑ k, a k ^ 2 = 1 / (n : ℝ) ↔ ∀ i j, a i = a j := by
    calc ∑ k, a k ^ 2 = 1 / (n : ℝ)
        ↔ (∑ k, a k ^ 2) * (n : ℝ) = 1 := eq_div_iff hn_ne
      _ ↔ (∑ k, a k) ^ 2 = ((Finset.univ : Finset (Fin n)).card : ℝ) * ∑ k, a k ^ 2 := by
          rw [hsum, one_pow, Finset.card_fin, mul_comm, eq_comm]
      _ ↔ ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ j ∈ (Finset.univ : Finset (Fin n)),
            a i = a j :=
          sq_sum_eq_card_mul_sum_sq_iff Finset.univ a
      _ ↔ ∀ i j, a i = a j := by
          simp only [Finset.mem_univ, forall_true_left]
  rw [h1]
  constructor
  · intro hconst k
    have hsumk : ∑ i : Fin n, a i = a k * (n : ℝ) := by
      calc ∑ i : Fin n, a i = ∑ _i : Fin n, a k :=
            Finset.sum_congr rfl fun i _ ↦ hconst i k
        _ = a k * (n : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hmul : a k * (n : ℝ) = 1 := by linarith
    exact (eq_div_iff hn_ne).mpr hmul
  · intro hunif i j
    rw [hunif i, hunif j]

/-! ### Normalized quadratic ratio `vecSqRatio` -/

/-- Normalized quadratic ratio `(∑ k, a k ^ 2) / (∑ k, a k) ^ 2` of a finite real tuple. -/
noncomputable def vecSqRatio {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  (∑ k, a k ^ 2) / (∑ k, a k) ^ 2

/-- Definitional expansion of `vecSqRatio`. -/
theorem vecSqRatio_def {n : ℕ} (a : Fin n → ℝ) :
    vecSqRatio a = (∑ k, a k ^ 2) / (∑ k, a k) ^ 2 :=
  rfl

/-- The normalized quadratic ratio `vecSqRatio a` is always nonnegative. -/
theorem vecSqRatio_nonneg {n : ℕ} (a : Fin n → ℝ) : 0 ≤ vecSqRatio a := by
  rw [vecSqRatio_def]
  exact div_nonneg (Finset.sum_nonneg fun k _ ↦ sq_nonneg (a k)) (sq_nonneg (∑ k, a k))

/-- For any tuple of nonnegative real numbers, `vecSqRatio a ≤ 1`. -/
theorem vecSqRatio_le_one {n : ℕ} {a : Fin n → ℝ} (ha : ∀ k, 0 ≤ a k) :
    vecSqRatio a ≤ 1 := by
  rw [vecSqRatio_def]
  exact div_le_one_of_le₀ (sum_sq_le_sq_sum_of_nonneg Finset.univ fun k _ ↦ ha k)
    (sq_nonneg (∑ k, a k))

/-- For a nonnegative real tuple with strictly positive sum, `vecSqRatio a = 1` if and only if
`a` has a unique strictly positive entry. -/
theorem vecSqRatio_eq_one_iff {n : ℕ} {a : Fin n → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hpos : 0 < ∑ k, a k) :
    vecSqRatio a = 1 ↔ ∃! k, 0 < a k := by
  have hsq_pos : 0 < (∑ k, a k) ^ 2 := sq_pos_of_pos hpos
  rw [vecSqRatio_def, div_eq_one_iff_eq hsq_pos.ne']
  rw [existsUnique_pos_iff_sum_sq_eq_sq_sum_pos ha]
  exact ⟨fun h ↦ ⟨h, hsq_pos⟩, fun h ↦ h.1⟩

/-- For `0 < n` and any real `n`-tuple with strictly positive sum, `1 / n ≤ vecSqRatio a`. -/
theorem inv_card_le_vecSqRatio {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ}
    (hpos : 0 < ∑ k, a k) :
    1 / (n : ℝ) ≤ vecSqRatio a := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq_pos : 0 < (∑ k, a k) ^ 2 := sq_pos_of_pos hpos
  have hcs := sq_sum_le_card_mul_sum_sq_real Finset.univ a
  rw [Finset.card_fin] at hcs
  rw [vecSqRatio_def, div_le_div_iff₀ hn_pos hsq_pos]
  linarith

/-- For `0 < n` and any real `n`-tuple with strictly positive sum, `vecSqRatio a = 1 / n` if and
only if all coordinates of `a` are equal. -/
theorem vecSqRatio_eq_inv_card_iff {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ}
    (hpos : 0 < ∑ k, a k) :
    vecSqRatio a = 1 / (n : ℝ) ↔ ∀ i j, a i = a j := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsq_ne : (∑ k, a k) ^ 2 ≠ 0 := (sq_pos_of_pos hpos).ne'
  rw [vecSqRatio_def, div_eq_div_iff hsq_ne hn_ne, one_mul, mul_comm, eq_comm]
  have hcard : (n : ℝ) = ((Finset.univ : Finset (Fin n)).card : ℝ) := by
    rw [Finset.card_fin]
  rw [hcard, sq_sum_eq_card_mul_sum_sq_iff Finset.univ a]
  simp only [Finset.mem_univ, forall_true_left]

/-! ### Finite product bounds and equality characterizations -/

/-- For real numbers `x, y ∈ [0, 1]`, `x * y = 1` if and only if `x = 1` and `y = 1`. -/
theorem mul_eq_one_iff_of_nonneg_le_one {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    x * y = 1 ↔ x = 1 ∧ y = 1 := by
  constructor
  · intro hxy
    have hx_ge : 1 ≤ x := hxy ▸ mul_le_of_le_one_right hx0 hy1
    have hx : x = 1 := le_antisymm hx1 hx_ge
    exact ⟨hx, by simpa [hx] using hxy⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- For real numbers `x, y ≥ c > 0`, `x * y = c ^ 2` if and only if `x = c` and `y = c`. -/
theorem mul_eq_sq_iff_of_pos_le {c x y : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) :
    x * y = c ^ 2 ↔ x = c ∧ y = c := by
  constructor
  · intro hxy
    have hx_pos : 0 < x := hc.trans_le hx
    have hxc : x * c ≤ c * c := by
      calc x * c ≤ x * y := mul_le_mul_of_nonneg_left hy hx_pos.le
        _ = c ^ 2 := hxy
        _ = c * c := sq c
    have hx_le : x ≤ c := le_of_mul_le_mul_right hxc hc
    have hxeq : x = c := le_antisymm hx_le hx
    have hyeq : y = c := mul_left_cancel₀ hc.ne' (by simpa [hxeq, sq] using hxy)
    exact ⟨hxeq, hyeq⟩
  · rintro ⟨rfl, rfl⟩
    ring

/-- A finite product of real numbers in `[0, 1]` is at most `1`. -/
theorem prod_le_one_of_nonneg_le_one {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ k ∈ s, 0 ≤ f k) (h1 : ∀ k ∈ s, f k ≤ 1) :
    ∏ k ∈ s, f k ≤ 1 :=
  Finset.prod_le_one₀ h0 h1

/-- A finite product of real numbers in `[0, 1]` equals `1` if and only if every factor
equals `1`. -/
theorem prod_eq_one_iff_of_nonneg_le_one {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ k ∈ s, 0 ≤ f k) (h1 : ∀ k ∈ s, f k ≤ 1) :
    ∏ k ∈ s, f k = 1 ↔ ∀ k ∈ s, f k = 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    have ht0 : ∀ k ∈ t, 0 ≤ f k := fun k hk ↦ h0 k (Finset.mem_insert_of_mem hk)
    have ht1 : ∀ k ∈ t, f k ≤ 1 := fun k hk ↦ h1 k (Finset.mem_insert_of_mem hk)
    rw [Finset.prod_insert hat,
      mul_eq_one_iff_of_nonneg_le_one (h0 a (Finset.mem_insert_self a t))
        (h1 a (Finset.mem_insert_self a t)) (Finset.prod_nonneg ht0)
        (prod_le_one_of_nonneg_le_one t ht0 ht1),
      ih ht0 ht1, Finset.forall_mem_insert]

/-- If every factor `f k` on `s` satisfies `0 ≤ c ≤ f k`, then `c ^ s.card ≤ ∏ k ∈ s, f k`. -/
theorem pow_card_le_prod_of_le {ι : Type*} (s : Finset ι) {c : ℝ} (hc : 0 ≤ c)
    {f : ι → ℝ} (hf : ∀ k ∈ s, c ≤ f k) :
    c ^ s.card ≤ ∏ k ∈ s, f k := by
  calc c ^ s.card = ∏ _k ∈ s, c := (Finset.prod_const c).symm
    _ ≤ ∏ k ∈ s, f k := Finset.prod_le_prod₀ (fun _ _ ↦ hc) hf

/-- If every factor `f k` on `s` satisfies `0 < c ≤ f k`, then `∏ k ∈ s, f k = c ^ s.card` if and
only if `f k = c` for every `k ∈ s`. -/
theorem prod_eq_pow_card_iff_of_pos_le {ι : Type*} (s : Finset ι) {c : ℝ}
    (hc : 0 < c) {f : ι → ℝ} (hf : ∀ k ∈ s, c ≤ f k) :
    ∏ k ∈ s, f k = c ^ s.card ↔ ∀ k ∈ s, f k = c := by
  have hg0 : ∀ k ∈ s, 0 ≤ c / f k := fun k hk ↦
    div_nonneg hc.le (hc.trans_le (hf k hk)).le
  have hg1 : ∀ k ∈ s, c / f k ≤ 1 := fun k hk ↦
    div_le_one_of_le₀ (hf k hk) (hc.trans_le (hf k hk)).le
  have hprod_pos : 0 < ∏ k ∈ s, f k :=
    lt_of_lt_of_le (pow_pos hc s.card) (pow_card_le_prod_of_le s hc.le hf)
  have hdiv : ∏ k ∈ s, c / f k = c ^ s.card / ∏ k ∈ s, f k := by
    rw [Finset.prod_div_distrib, Finset.prod_const]
  calc ∏ k ∈ s, f k = c ^ s.card
      ↔ c ^ s.card / ∏ k ∈ s, f k = 1 := by
        rw [eq_comm, div_eq_one_iff_eq hprod_pos.ne']
    _ ↔ ∏ k ∈ s, c / f k = 1 := by
        rw [hdiv]
    _ ↔ ∀ k ∈ s, c / f k = 1 :=
        prod_eq_one_iff_of_nonneg_le_one s hg0 hg1
    _ ↔ ∀ k ∈ s, f k = c := by
        refine forall₂_congr fun k hk ↦ ?_
        have hfk : f k ≠ 0 := (hc.trans_le (hf k hk)).ne'
        rw [div_eq_one_iff_eq hfk, eq_comm]

end Papers.arxiv_2406_16284
