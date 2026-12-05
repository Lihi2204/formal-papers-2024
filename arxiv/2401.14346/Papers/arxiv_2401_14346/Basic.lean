module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Éric Angelini, Michael S. Branicky,
   Giovanni Resta, N. J. A. Sloane, and David W. Wilson, "The Comma Sequence: A Simple Sequence
   With Bizarre Properties", arXiv:2401.14346, https://arxiv.org/abs/2401.14346. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Digraph.OutForest
public import Mathlib.Basic.Real.Basic

/-!
# Comma Sequences, Comma Transforms, and Successor and Child Digraphs

This module formalizes the foundational definitions, structural properties, concrete base-`10`
benchmarks, directed graphs, and ancestor root functions of comma sequences in an arbitrary base
`b ≥ 2`, following É. Angelini, M. S. Branicky, G. Resta, N. J. A. Sloane, and D. W. Wilson,
*The Comma Sequence: A Simple Sequence With Bizarre Properties* (`arXiv:2401.14346`).

## Main declarations

- `leadingDigit`: leading base-`b` digit `n / b ^ Nat.log b n` and `Nat.digits` bridges.
- `commaPair`, `sum_possible_commaPair`, `avg_possible_commaPair`: base-`b` comma-pair
  `(k % b) * b + leadingDigit b k'`, bounds, and exact `b ^ 2 / 2` average value.
- `IsCommaChild`, `commaChildren`, `leadingDigit_injective_on_commaChildren`,
  `card_commaChildren_le_two`: comma-child relation, finite child set, and `≤ 2` child bound.
- `commaParentInt`, `eq_commaParentInt_of_isCommaChild`, `isCommaChild_left_unique`,
  `exists_isCommaChild_iff_one_le_commaParentInt`: unique comma-parent formula.
- `IsCommaSuccessor`, `commaSuccessor?`, `commaNumber?`, `commaNumber?_def`,
  `commaNumber?_eq_some_iff`, `commaSuccessorInt`, `commaNumberInt`: comma-successor and
  comma-number operations and `-1`-encoded sequences.
- `commaSeq?`, `commaSeq?_one`, `commaTransform`, `IsMaximalCommaDiffSeq`,
  `commaSeq?_lex_lt_of_isMaximalCommaDiffSeq`: comma sequences, comma transform, and
  lexicographic characterization.
- `commaSuccessorGraph`, `commaChildGraph`,
  `NoInfiniteCommaSuccessorPathConjecture`: successor and child digraphs $G_s, G_c$ on `ℕ+`,
  out-forest and local-finiteness structure, degree bounds, and open finiteness conjecture.
- `commaChildParent?`, `commaSuccessorParent?`, `commaSuccessorParent?_def`,
  `commaRootChild`, `commaRootSuccessor`: computable parent options and ancestor roots
  $R_c, R_s$.

## Source correspondence

- `\label{Sec1}`, `\label{Eq1}`: `commaSeq?_ten_one_prefix`, `commaNumber?_ten_one_prefix`,
  `commaSeq?_ten_three_zero`, `commaSeq?_ten_three_one`, `commaSeq?_ten_three_two`.
- `\label{SecCS}`, `\label{Eq6.1}`:
  `leadingDigit`, `commaPair`, `one_le_commaPair`, `commaPair_le_sq_sub_one`,
  `commaPair_mod_eq_leadingDigit`, `commaPair_mod_ne_zero`, `sum_possible_commaPair`,
  `avg_possible_commaPair`, `IsCommaChild`, `commaChildren`,
  `leadingDigit_injective_on_commaChildren`, `card_commaChildren_le_two`,
  `IsCommaSuccessor`, `commaSuccessor?`, `commaNumber?`,
  `add_eq_of_commaSuccessor?`, `commaSuccessor?_eq_some_of_add_sq_le`, `commaSeq?`,
  `strictMono_of_commaSeq?`.
- `\label{SecCT}`, `\label{Eq367362}`: `commaTransform`, `IsMaximalCommaDiffSeq`,
  `isMaximalCommaDiffSeq_commaSeq?`, `commaSeq?_lex_lt_of_isMaximalCommaDiffSeq`,
  `commaTransform_ten_id_prefix`.
- `\label{SecGraphs}`, `\label{Eq4.5}`: `commaSuccessorInt`,
  `commaNumberInt`, `commaSuccessorGraph`, `commaChildGraph`,
  `commaSuccessorGraph_le_commaChildGraph`, `isOutForest_commaChildGraph`,
  `isOutForest_commaSuccessorGraph`, `instLocallyFiniteCommaChildGraph`,
  `instLocallyFiniteCommaSuccessorGraph`,
  `ncard_outNeighborSet_commaSuccessorGraph_le_one`,
  `ncard_inNeighborSet_commaSuccessorGraph_le_one`,
  `ncard_outNeighborSet_commaChildGraph_le_two`,
  `ncard_inNeighborSet_commaChildGraph_le_one`,
  `NoInfiniteCommaSuccessorPathConjecture`.
- `\label{SubSecNPD}`, `\label{Eq5.L}`: `commaParentInt`,
  `eq_commaParentInt_of_isCommaChild`, `eq_sub_of_isCommaChild`,
  `isCommaChild_left_unique`, `not_exists_isCommaChild_of_commaParentInt_neg`,
  `exists_isCommaChild_iff_one_le_commaParentInt`.
- `\label{SubSecRoot}`, `\label{EqRs}`: `commaChildParent?`, `commaSuccessorParent?`,
  `commaRootChild`, `commaRootSuccessor`, `eq_commaRootChild_iff`,
  `eq_commaRootSuccessor_iff`, `commaRootSuccessor_ten_prefix`,
  `commaRootChild_ten_agree_prefix`, `commaRootChild_ten_sixty`,
  `commaRootSuccessor_ten_sixty`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_14346

open Finset Function Relation Digraph

/-! ### Leading digit in base `b` and bridge to `Nat.digits` -/

/-- The leading (most significant) digit of `n` in base `b`, defined as `n / b ^ Nat.log b n`. -/
def leadingDigit (b n : ℕ) : ℕ := n / b ^ Nat.log b n
theorem leadingDigit_def (b n : ℕ) : leadingDigit b n = n / b ^ Nat.log b n := rfl
@[simp, grind =] theorem leadingDigit_zero (b : ℕ) : leadingDigit b 0 = 0 := by simp [leadingDigit]
@[simp, grind =] theorem leadingDigit_zero_left (n : ℕ) : leadingDigit 0 n = n := by
  simp [leadingDigit]
@[simp, grind =] theorem leadingDigit_one_left (n : ℕ) : leadingDigit 1 n = n := by
  simp [leadingDigit]
/-- Any natural number `n < b` has leading base-`b` digit `n`. -/
@[simp, grind =] theorem leadingDigit_of_lt {b n : ℕ} (hn : n < b) : leadingDigit b n = n := by
  rcases le_or_gt b 1 with hb | hb
  · interval_cases b
    · omega
    · obtain rfl : n = 0 := by omega
      simp
  · rw [leadingDigit, Nat.log_of_lt hn, pow_zero, Nat.div_one]
/-- The leading base-`b` digit of `n` never exceeds `n`. -/
theorem leadingDigit_le_self (b n : ℕ) : leadingDigit b n ≤ n :=
  Nat.div_le_self n (b ^ Nat.log b n)
/-- For `b ≥ 2` and `n ≥ 1`, the leading base-`b` digit of `n` is at least `1`. -/
theorem one_le_leadingDigit {b n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n) : 1 ≤ leadingDigit b n :=
  Nat.div_pos (Nat.pow_log_le_self b (by omega)) (Nat.pow_pos (by omega))
/-- For `b ≥ 2` and `n ≥ 1`, the leading base-`b` digit of `n` is strictly less than `b`. -/
theorem leadingDigit_lt {b n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n) : leadingDigit b n < b := by
  rw [leadingDigit]
  have hlt : n < b ^ (Nat.log b n + 1) :=
    (Nat.log_lt_iff_lt_pow (by omega) (Nat.pos_iff_ne_zero.mp hn)).mp (lt_add_one _)
  rw [pow_succ] at hlt; exact Nat.div_lt_of_lt_mul hlt
/-- For `b ≥ 2`, the leading base-`b` digit of any natural number `n` is strictly less than `b`. -/
theorem leadingDigit_lt_of_two_le {b : ℕ} (hb : 2 ≤ b) (n : ℕ) : leadingDigit b n < b := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [leadingDigit_zero]; omega
  · exact leadingDigit_lt hb (Nat.pos_of_ne_zero hn)
/-- Euclidean radix decomposition `leadingDigit b n * b ^ Nat.log b n + n % b ^ Nat.log b n = n`. -/
theorem leadingDigit_mul_pow_add_mod {b n : ℕ} (hb : 2 ≤ b) :
    leadingDigit b n * b ^ Nat.log b n + n % b ^ Nat.log b n = n ∧
      n % b ^ Nat.log b n < b ^ Nat.log b n :=
  ⟨by rw [leadingDigit, mul_comm, Nat.div_add_mod], Nat.mod_lt n (Nat.pow_pos (by omega))⟩
/-- If `1 ≤ f < b` and `r < b ^ k` in base `b ≥ 2`, then `f * b ^ k + r` has leading digit `f`. -/
theorem leadingDigit_mul_pow_add {b f k r : ℕ} (hb : 2 ≤ b) (hf1 : 1 ≤ f) (hfb : f < b)
    (hr : r < b ^ k) : leadingDigit b (f * b ^ k + r) = f := by
  have hb1 : 1 < b := by omega
  have hbk : 0 < b ^ k := Nat.pow_pos (by omega)
  have hlo : b ^ k ≤ f * b ^ k + r := by nlinarith
  have hhi : f * b ^ k + r < b ^ (k + 1) := by
    rw [pow_succ']
    calc f * b ^ k + r < f * b ^ k + b ^ k := Nat.add_lt_add_left hr _
      _ = (f + 1) * b ^ k := by ring
      _ ≤ b * b ^ k := Nat.mul_le_mul_right _ hfb
  have hlog : Nat.log b (f * b ^ k + r) = k :=
    le_antisymm (Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow hb1 (by omega)).mpr hhi))
      ((Nat.le_log_iff_pow_le hb1 (by omega)).mpr hlo)
  rw [leadingDigit, hlog, mul_comm f, Nat.mul_add_div hbk, Nat.div_eq_of_lt hr, add_zero]
/-- If `f * b ^ k ≤ n < (f + 1) * b ^ k` with `1 ≤ f < b` in base `b ≥ 2`, then
`leadingDigit b n = f`. -/
theorem leadingDigit_eq_of_le_of_lt {b n f k : ℕ} (hb : 2 ≤ b) (hf1 : 1 ≤ f) (hfb : f < b)
    (hlo : f * b ^ k ≤ n) (hhi : n < (f + 1) * b ^ k) : leadingDigit b n = f := by
  have hr : n - f * b ^ k < b ^ k := by
    have hexp : (f + 1) * b ^ k = f * b ^ k + b ^ k := by ring
    omega
  rw [(show n = f * b ^ k + (n - f * b ^ k) by omega), leadingDigit_mul_pow_add hb hf1 hfb hr]
/-- In base `b ≥ 2`, any pure power `b ^ k` has leading base-`b` digit `1`. -/
@[simp, grind =] theorem leadingDigit_pow {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    leadingDigit b (b ^ k) = 1 := by
  simpa using leadingDigit_mul_pow_add hb le_rfl (by omega) (Nat.pow_pos (a := b) (by omega))
/-- In base `b ≥ 2`, `c * b ^ k` has leading base-`b` digit `c` whenever `1 ≤ c < b`. -/
theorem leadingDigit_mul_pow {b c k : ℕ} (hb : 2 ≤ b) (hc1 : 1 ≤ c) (hcb : c < b) :
    leadingDigit b (c * b ^ k) = c := by
  simpa using leadingDigit_mul_pow_add hb hc1 hcb (Nat.pow_pos (a := b) (by omega))
/-- In base `b ≥ 2`, the last element of `Nat.digits b n` equals `leadingDigit b n`. -/
theorem getLast_digits {b n : ℕ} (hb : 2 ≤ b) (h : Nat.digits b n ≠ []) :
    (Nat.digits b n).getLast h = leadingDigit b n := by
  have hn0 : n ≠ 0 := Nat.digits_ne_nil_iff_ne_zero.mp h
  have hlen : (Nat.digits b n).length = Nat.log b n + 1 := Nat.length_digits b n (by omega) hn0
  have hidx : Nat.log b n < (Nat.digits b n).length := by omega
  have hgetD : (Nat.digits b n).getD (Nat.log b n) 0 = n / b ^ Nat.log b n % b :=
    Nat.getD_digits n (Nat.log b n) hb
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some] at hgetD
  rw [List.getLast_eq_getElem]
  have hsub : (Nat.digits b n).length - 1 = Nat.log b n := by omega
  simp only [hsub]
  rw [hgetD, ← leadingDigit_def, Nat.mod_eq_of_lt (leadingDigit_lt_of_two_le hb n)]
/-- In base `b ≥ 2` and `n ≥ 1`, `(Nat.digits b n).reverse.head?` is `some (leadingDigit b n)`. -/
theorem head?_reverse_digits {b n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n) :
    (Nat.digits b n).reverse.head? = some (leadingDigit b n) := by
  have hne : Nat.digits b n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  rw [List.head?_reverse, List.getLast?_eq_some_getLast hne, getLast_digits hb hne]
/-- Base-`b` digit bridge for `b ≥ 2` and `n ≥ 1`: `(Nat.digits b n).head? = some (n % b)`,
`(Nat.digits b n).reverse.head? = some (leadingDigit b n)`, and length is `Nat.log b n + 1`. -/
theorem digits_head?_and_reverse_head?_and_length {b n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n) :
    (Nat.digits b n).head? = some (n % b) ∧
      (Nat.digits b n).reverse.head? = some (leadingDigit b n) ∧
      (Nat.digits b n).length = Nat.log b n + 1 := by
  refine ⟨?_, head?_reverse_digits hb hn, Nat.length_digits b n (by omega) (by omega)⟩
  rw [Nat.digits_eq_cons_digits_div (by omega) (by omega)]; rfl

/-! ### Comma-pair, comma-child, unique parent, comma-successor, and comma-number -/

/-- The base-`b` comma-pair `(k % b) * b + leadingDigit b k'` formed from the last digit of `k`
and the leading digit of `k'`. -/
def commaPair (b k k' : ℕ) : ℕ := (k % b) * b + leadingDigit b k'
theorem commaPair_def (b k k' : ℕ) : commaPair b k k' = (k % b) * b + leadingDigit b k' := rfl
@[simp, grind =] theorem commaPair_mod_eq_leadingDigit {b : ℕ} (hb : 2 ≤ b) (k k' : ℕ) :
    commaPair b k k' % b = leadingDigit b k' := by
  rw [commaPair, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (leadingDigit_lt_of_two_le hb k')]
@[simp, grind =] theorem commaPair_div_eq_mod {b : ℕ} (hb : 2 ≤ b) (k k' : ℕ) :
    commaPair b k k' / b = k % b := by
  rw [commaPair, mul_comm (k % b) b, Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt (leadingDigit_lt_of_two_le hb k'), add_zero]
/-- In base `b ≥ 2`, `commaPair b k k'` is not divisible by `b` whenever `k' ≥ 1`. -/
theorem commaPair_mod_ne_zero {b k' : ℕ} (hb : 2 ≤ b) (hk' : 1 ≤ k') (k : ℕ) :
    commaPair b k k' % b ≠ 0 := by
  rw [commaPair_mod_eq_leadingDigit hb]; have := one_le_leadingDigit hb hk'; omega
/-- For `b ≥ 2` and `k' ≥ 1`, `1 ≤ commaPair b k k'`. -/
theorem one_le_commaPair {b k' : ℕ} (hb : 2 ≤ b) (hk' : 1 ≤ k') (k : ℕ) :
    1 ≤ commaPair b k k' := by
  have := one_le_leadingDigit hb hk'; rw [commaPair]; omega
/-- Strict upper bound `commaPair b k k' < b ^ 2` in base `b ≥ 2`. -/
theorem commaPair_lt_sq {b : ℕ} (hb : 2 ≤ b) (k k' : ℕ) : commaPair b k k' < b ^ 2 := by
  have hmod : k % b ≤ b - 1 := by have := Nat.mod_lt k (by omega : 0 < b); omega
  have hld : leadingDigit b k' ≤ b - 1 := by have := leadingDigit_lt_of_two_le hb k'; omega
  calc commaPair b k k' = (k % b) * b + leadingDigit b k' := rfl
    _ ≤ (b - 1) * b + (b - 1) := Nat.add_le_add (Nat.mul_le_mul_right b hmod) hld
    _ < (b - 1) * b + b := by omega
    _ = b ^ 2 := by
      rcases b with _ | b'
      · omega
      · simp only [Nat.add_sub_cancel]; ring
/-- Sharp upper bound `commaPair b k k' ≤ b ^ 2 - 1` in base `b ≥ 2`. -/
theorem commaPair_le_sq_sub_one {b : ℕ} (hb : 2 ≤ b) (k k' : ℕ) :
    commaPair b k k' ≤ b ^ 2 - 1 := by have := commaPair_lt_sq hb k k'; omega

private lemma two_mul_sum_range (n : ℕ) : 2 * ∑ i ∈ Finset.range n, i = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    rcases m with _ | m'
    · simp
    · simp only [Nat.add_sub_cancel]; ring

private lemma two_mul_sum_Ico_one (b : ℕ) : 2 * ∑ e ∈ Finset.Ico 1 b, e = b * (b - 1) := by
  induction b with
  | zero => simp
  | succ m ih =>
    rcases m with _ | m'
    · simp
    · rw [Finset.sum_Ico_succ_top (by omega), mul_add, ih]; simp only [Nat.add_sub_cancel]; ring

/-- Twice the sum of all `b * (b - 1)` possible comma-numbers `d * b + e` (`0 ≤ d < b`,
`1 ≤ e < b`) equals `b * (b - 1) * b ^ 2`. -/
theorem sum_possible_commaPair (b : ℕ) :
    2 * (∑ d ∈ Finset.range b, ∑ e ∈ Finset.Ico 1 b, (d * b + e)) = b * (b - 1) * b ^ 2 := by
  rcases le_or_gt b 1 with hb | hb
  · interval_cases b <;> simp
  · have inner (d : ℕ) :
        2 * ∑ e ∈ Finset.Ico 1 b, (d * b + e) = 2 * (b - 1) * b * d + b * (b - 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, mul_add, two_mul_sum_Ico_one]
      simp only [smul_eq_mul]; ring
    rw [Finset.mul_sum]; simp_rw [inner]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, ← Finset.mul_sum]
    have hassoc : 2 * (b - 1) * b * ∑ d ∈ Finset.range b, d =
        (b - 1) * b * (2 * ∑ d ∈ Finset.range b, d) := by ring
    rw [hassoc, two_mul_sum_range]
    rcases b with _ | b'
    · omega
    · simp only [smul_eq_mul, Nat.add_sub_cancel]; ring
/-- In base `b ≥ 2`, the arithmetic mean over `ℝ` of all `b * (b - 1)` possible comma-numbers is
`b ^ 2 / 2`. -/
theorem avg_possible_commaPair {b : ℕ} (hb : 2 ≤ b) :
    (∑ d ∈ Finset.range b, ∑ e ∈ Finset.Ico 1 b, ((d * b + e : ℕ) : ℝ)) /
      ((b * (b - 1) : ℕ) : ℝ) = (b : ℝ) ^ 2 / 2 := by
  have hsum : 2 * (∑ d ∈ Finset.range b, ∑ e ∈ Finset.Ico 1 b, ((d * b + e : ℕ) : ℝ)) =
      ((b * (b - 1) : ℕ) : ℝ) * (b : ℝ) ^ 2 := by exact_mod_cast sum_possible_commaPair b
  have hpos : (0 : ℝ) < ((b * (b - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega) (by omega)
  rw [div_eq_iff hpos.ne']; linarith

/-- `k'` is a comma-child of `k` in base `b` if `1 ≤ k`, `1 ≤ k'`, and
`k' = k + commaPair b k k'`. -/
def IsCommaChild (b k k' : ℕ) : Prop := 1 ≤ k ∧ 1 ≤ k' ∧ k' = k + commaPair b k k'
theorem isCommaChild_def (b k k' : ℕ) :
    IsCommaChild b k k' = (1 ≤ k ∧ 1 ≤ k' ∧ k' = k + commaPair b k k') := rfl
@[simp, grind =] theorem isCommaChild_iff {b k k' : ℕ} :
    IsCommaChild b k k' ↔ 1 ≤ k ∧ 1 ≤ k' ∧ k' = k + commaPair b k k' := Iff.rfl
/-- Computable decidability of `Nat.IsCommaChild b k k'`. -/
instance instDecidableIsCommaChild (b k k' : ℕ) : Decidable (IsCommaChild b k k') :=
  inferInstanceAs (Decidable (1 ≤ k ∧ 1 ≤ k' ∧ k' = k + commaPair b k k'))
/-- Computable `DecidableRel` instance for `Nat.IsCommaChild b`. -/
instance instDecidableRelIsCommaChild (b : ℕ) : DecidableRel (IsCommaChild b) :=
  instDecidableIsCommaChild b
/-- Characterization of `Nat.IsCommaChild` via the integer difference `k' - k`. -/
theorem isCommaChild_iff_int_sub {b k k' : ℕ} :
    IsCommaChild b k k' ↔
      1 ≤ k ∧ 1 ≤ k' ∧ (k' : ℤ) - (k : ℤ) = (commaPair b k k' : ℤ) := by
  rw [isCommaChild_iff]; omega
/-- No comma-children exist in degenerate bases `b < 2`. -/
theorem not_isCommaChild_of_lt_two {b k k' : ℕ} (hb : b < 2) : ¬ IsCommaChild b k k' := by
  rw [isCommaChild_iff, commaPair_def]; interval_cases b <;> simp <;> omega
/-- Every comma-child pair `(k, k')` forces `2 ≤ b`. -/
theorem two_le_of_isCommaChild {b k k' : ℕ} (h : IsCommaChild b k k') : 2 ≤ b := by
  by_contra hb; exact not_isCommaChild_of_lt_two (by omega) h
/-- Every comma-child `k'` of `k` in base `b ≥ 2` satisfies `k < k'`. -/
theorem lt_of_isCommaChild {b k k' : ℕ} (hb : 2 ≤ b) (h : IsCommaChild b k k') : k < k' := by
  rcases h with ⟨_, hk', heq⟩; have := one_le_commaPair hb hk' k; omega
/-- Every comma-child `k'` of `k` in base `b ≥ 2` satisfies `k' ≤ k + b ^ 2 - 1`. -/
theorem le_add_sq_sub_one_of_isCommaChild {b k k' : ℕ} (hb : 2 ≤ b) (h : IsCommaChild b k k') :
    k' ≤ k + b ^ 2 - 1 := by
  rcases h with ⟨_, _, heq⟩; have := commaPair_lt_sq hb k k'; omega

/-- Computable finite set of all comma-children of `k` in base `b`. -/
def commaChildren (b k : ℕ) : Finset ℕ :=
  if 1 ≤ k then
    ((Finset.Ico 1 b).filter (fun e ↦ leadingDigit b (k + ((k % b) * b + e)) = e)).image
      (fun e ↦ k + ((k % b) * b + e))
  else ∅
theorem commaChildren_def (b k : ℕ) :
    commaChildren b k =
      if 1 ≤ k then
        ((Finset.Ico 1 b).filter (fun e ↦ leadingDigit b (k + ((k % b) * b + e)) = e)).image
          (fun e ↦ k + ((k % b) * b + e))
      else ∅ := rfl
@[simp, grind =] theorem commaChildren_zero_right (b : ℕ) : commaChildren b 0 = ∅ := by
  simp [commaChildren]
/-- `commaChildren b k` is empty whenever `b < 2`. -/
theorem commaChildren_of_lt_two {b : ℕ} (hb : b < 2) (k : ℕ) : commaChildren b k = ∅ := by
  rw [commaChildren]
  split_ifs
  · simp [Finset.Ico_eq_empty (by omega : ¬ 1 < b)]
  · rfl
@[simp, grind =] theorem mem_commaChildren_iff {b k k' : ℕ} :
    k' ∈ commaChildren b k ↔ IsCommaChild b k k' := by
  rcases lt_or_ge b 2 with hb | hb
  · rw [commaChildren_of_lt_two hb]
    exact ⟨by simp, fun h ↦ (not_isCommaChild_of_lt_two hb h).elim⟩
  · rw [commaChildren]
    split_ifs with hk
    · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ico]
      refine ⟨fun ⟨e, ⟨⟨he1, _⟩, hld⟩, heq⟩ ↦ heq ▸ ⟨hk, by omega, by rw [commaPair_def, hld]⟩,
        fun ⟨_, hk', heq⟩ ↦ ⟨leadingDigit b k',
          ⟨⟨one_le_leadingDigit hb hk', leadingDigit_lt hb hk'⟩, by rw [← commaPair_def, ← heq]⟩,
          by rw [← commaPair_def, ← heq]⟩⟩
    · simp [IsCommaChild, hk]
/-- Distinct comma-children of the same parent `k` have distinct leading base-`b` digits. -/
theorem leadingDigit_injective_on_commaChildren {b k k₁ k₂ : ℕ}
    (h₁ : IsCommaChild b k k₁) (h₂ : IsCommaChild b k k₂)
    (hld : leadingDigit b k₁ = leadingDigit b k₂) : k₁ = k₂ := by
  rw [h₁.2.2, h₂.2.2, commaPair_def, commaPair_def, hld]
/-- Every positive integer `k` has at most two comma-children in base `b ≥ 2`. -/
theorem card_commaChildren_le_two {b k : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k) :
    (commaChildren b k).card ≤ 2 := by
  set M := k + (k % b) * b
  have hM1 : 1 ≤ M := by omega
  have hinj : Set.InjOn (leadingDigit b) (commaChildren b k) := fun x hx y hy hxy ↦
    leadingDigit_injective_on_commaChildren (mem_commaChildren_iff.mp hx)
      (mem_commaChildren_iff.mp hy) hxy
  rcases lt_or_ge M b with hMb | hbM
  · have hsub : (commaChildren b k).image (leadingDigit b) ⊆ {1} := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨k', hk', rfl⟩
      have hchild : IsCommaChild b k k' := mem_commaChildren_iff.mp hk'
      have hk'eq : k' = M + leadingDigit b k' := by
        simpa [M, commaPair_def, add_assoc] using hchild.2.2
      have hld1 := one_le_leadingDigit hb hchild.2.1
      have hldb := leadingDigit_lt hb hchild.2.1
      rcases lt_or_ge k' b with hk'b | hbk'
      · have := leadingDigit_of_lt hk'b; omega
      · simp [leadingDigit_eq_of_le_of_lt (k := 1) hb le_rfl (by omega) (by simpa using hbk')
          (by simpa using (show k' < 2 * b by omega))]
    have hcard_img : ((commaChildren b k).image (leadingDigit b)).card ≤ 1 :=
      (Finset.card_le_card hsub).trans (by simp)
    rw [Finset.card_image_of_injOn hinj] at hcard_img; omega
  · set L := Nat.log b M
    have hL1 : 1 ≤ L := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by simpa using hbM)
    set f := leadingDigit b M
    have hf1 : 1 ≤ f := one_le_leadingDigit hb hM1
    have hfb : f < b := leadingDigit_lt hb hM1
    obtain ⟨hMeq, hMmod⟩ : f * b ^ L + M % b ^ L = M ∧ M % b ^ L < b ^ L :=
      leadingDigit_mul_pow_add_mod hb
    have hbpow : b ≤ b ^ L := by simpa using Nat.pow_le_pow_right (by omega : 0 < b) hL1
    let S : Finset ℕ := if f + 1 < b then {f, f + 1} else {f, 1}
    have hS : S.card ≤ 2 := by dsimp [S]; split_ifs <;> exact Finset.card_le_two
    have hsub : (commaChildren b k).image (leadingDigit b) ⊆ S := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨k', hk', rfl⟩
      have hchild : IsCommaChild b k k' := mem_commaChildren_iff.mp hk'
      have hldb := leadingDigit_lt hb hchild.2.1
      have hk'eq : k' = M + leadingDigit b k' := by
        simpa [M, commaPair_def, add_assoc] using hchild.2.2
      have hk'lo : f * b ^ L ≤ k' :=
        calc f * b ^ L ≤ f * b ^ L + M % b ^ L := Nat.le_add_right _ _
          _ = M := hMeq
          _ ≤ k' := by omega
      have hk'hi : k' < (f + 2) * b ^ L := by
        have : (f + 2) * b ^ L = f * b ^ L + b ^ L + b ^ L := by ring
        omega
      rcases lt_or_ge k' ((f + 1) * b ^ L) with hlow | hhigh
      · have hdf := leadingDigit_eq_of_le_of_lt (k := L) hb hf1 hfb hk'lo hlow
        dsimp [S]; split_ifs <;> simp [hdf]
      · dsimp [S]
        split_ifs with hf1b
        · simp [leadingDigit_eq_of_le_of_lt (k := L) hb (by omega) hf1b hhigh hk'hi]
        · have hfeq : f + 1 = b := by omega
          have hpow1 : 1 * b ^ (L + 1) ≤ k' := by simpa [pow_succ', hfeq] using hhigh
          have hpow2 : k' < 2 * b ^ (L + 1) :=
            lt_of_lt_of_le hk'hi (by rw [pow_succ']; nlinarith)
          simp [leadingDigit_eq_of_le_of_lt (k := L + 1) hb le_rfl (by omega) hpow1 hpow2]
    calc (commaChildren b k).card = ((commaChildren b k).image (leadingDigit b)).card :=
        (Finset.card_image_of_injOn hinj).symm
      _ ≤ S.card := Finset.card_le_card hsub
      _ ≤ 2 := hS

/-! ### Unique comma-parent formula -/

/-- Candidate comma-parent integer `n - ((n - leadingDigit b n) mod b) * b - leadingDigit b n`. -/
def commaParentInt (b n : ℕ) : ℤ :=
  (n : ℤ) - (((n : ℤ) - (leadingDigit b n : ℤ)).emod (b : ℤ)) * (b : ℤ) - (leadingDigit b n : ℤ)
theorem commaParentInt_def (b n : ℕ) :
    commaParentInt b n =
      (n : ℤ) - (((n : ℤ) - (leadingDigit b n : ℤ)).emod (b : ℤ)) * (b : ℤ) -
        (leadingDigit b n : ℤ) := rfl
/-- Natural-subtraction presentation of `Nat.commaParentInt`. -/
theorem commaParentInt_eq_nat_sub (b n : ℕ) :
    commaParentInt b n =
      (n : ℤ) - (((n - leadingDigit b n) % b : ℕ) : ℤ) * (b : ℤ) - (leadingDigit b n : ℤ) := by
  have hle := leadingDigit_le_self b n
  have hsub : (n : ℤ) - (leadingDigit b n : ℤ) = ((n - leadingDigit b n : ℕ) : ℤ) := by omega
  have hemod :
      (((n - leadingDigit b n : ℕ) : ℤ)).emod (b : ℤ) = (((n - leadingDigit b n) % b : ℕ) : ℤ) :=
    Int.natCast_emod (n - leadingDigit b n) b
  rw [commaParentInt_def, hsub, hemod]
/-- If `n` is a comma-child of `k` in base `b ≥ 2`, then `(k : ℤ) = commaParentInt b n`. -/
theorem eq_commaParentInt_of_isCommaChild {b k n : ℕ} (hb : 2 ≤ b) (h : IsCommaChild b k n) :
    (k : ℤ) = commaParentInt b n := by
  have hlt : k < n := lt_of_isCommaChild hb h
  rcases h with ⟨_, _, hkn⟩; rw [commaPair_def] at hkn
  have hsub : n - leadingDigit b n = k + (k % b) * b := by have := hlt; omega
  have hmod : (n - leadingDigit b n) % b = k % b := by rw [hsub, Nat.add_mul_mod_self_right]
  have hkn_z : (n : ℤ) = (k : ℤ) + (((k % b : ℕ) : ℤ) * (b : ℤ) + (leadingDigit b n : ℤ)) := by
    exact_mod_cast hkn
  rw [commaParentInt_eq_nat_sub, hmod]; linarith
/-- Natural-number parent formula: if `n` is a comma-child of `k` in base `b ≥ 2`, then
`k = n - ((n - leadingDigit b n) % b) * b - leadingDigit b n`. -/
theorem eq_sub_of_isCommaChild {b k n : ℕ} (hb : 2 ≤ b) (h : IsCommaChild b k n) :
    k = n - ((n - leadingDigit b n) % b) * b - leadingDigit b n := by
  have hz := eq_commaParentInt_of_isCommaChild hb h; rw [commaParentInt_eq_nat_sub] at hz; omega
/-- Every positive integer `n` is a comma-child of at most one parent `k` in base `b ≥ 2`. -/
theorem isCommaChild_left_unique {b k₁ k₂ n : ℕ} (hb : 2 ≤ b) (h₁ : IsCommaChild b k₁ n)
    (h₂ : IsCommaChild b k₂ n) : k₁ = k₂ := by
  have hz₁ := eq_commaParentInt_of_isCommaChild hb h₁
  have hz₂ := eq_commaParentInt_of_isCommaChild hb h₂; omega
/-- If `commaParentInt b n < 0` in base `b ≥ 2`, then `n` is not a comma-child of any integer. -/
theorem not_exists_isCommaChild_of_commaParentInt_neg {b n : ℕ} (hb : 2 ≤ b)
    (hneg : commaParentInt b n < 0) : ¬ ∃ k, IsCommaChild b k n := by
  rintro ⟨k, hk⟩; have hz := eq_commaParentInt_of_isCommaChild hb hk; omega
/-- Whenever `b ≥ 2`, `n ≥ 1`, and `1 ≤ commaParentInt b n`, `(commaParentInt b n).toNat` is a
comma-parent of `n`. -/
theorem isCommaChild_toNat_commaParentInt {b n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n)
    (hp : 1 ≤ commaParentInt b n) : IsCommaChild b (commaParentInt b n).toNat n := by
  set f := leadingDigit b n
  set x := (n - f) % b
  have hxb : x < b := Nat.mod_lt _ (by omega)
  set k := (commaParentInt b n).toNat
  have hk_int : (k : ℤ) = (n : ℤ) - (x : ℤ) * (b : ℤ) - (f : ℤ) := by
    have hdef : commaParentInt b n = (n : ℤ) - (x : ℤ) * (b : ℤ) - (f : ℤ) :=
      commaParentInt_eq_nat_sub b n
    omega
  have hn_eq : n = k + (x * b + f) := by omega
  have hsub : n - f = k + x * b := by omega
  have hkx : k % b = x := by have := hxb; rw [← Nat.add_mul_mod_self_right k x b, ← hsub]
  exact ⟨by omega, hn, by rw [commaPair_def, hkx]; exact hn_eq⟩
/-- Sharp criterion: for `b ≥ 2` and `n ≥ 1`, `n` is a comma-child of some `k` if and only if
`1 ≤ commaParentInt b n`. -/
theorem exists_isCommaChild_iff_one_le_commaParentInt {b n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n) :
    (∃ k, IsCommaChild b k n) ↔ 1 ≤ commaParentInt b n := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hp ↦ ⟨_, isCommaChild_toNat_commaParentInt hb hn hp⟩⟩
  have hz := eq_commaParentInt_of_isCommaChild hb hk; have hk1 := hk.1; omega

/-! ### Comma-successor and comma-number -/

/-- `k'` is the comma-successor of `k` in base `b` if `k'` is the least comma-child of `k`. -/
def IsCommaSuccessor (b k k' : ℕ) : Prop := IsLeast {m | IsCommaChild b k m} k'
theorem isCommaSuccessor_def (b k k' : ℕ) :
    IsCommaSuccessor b k k' = IsLeast {m | IsCommaChild b k m} k' := rfl
theorem isCommaSuccessor_iff {b k k' : ℕ} :
    IsCommaSuccessor b k k' ↔ IsCommaChild b k k' ∧ ∀ m, IsCommaChild b k m → k' ≤ m := Iff.rfl
/-- Every comma-successor is a comma-child. -/
theorem IsCommaSuccessor.isCommaChild {b k k' : ℕ} (h : IsCommaSuccessor b k k') :
    IsCommaChild b k k' := h.1
/-- The comma-successor of `k` is less than or equal to every comma-child of `k`. -/
theorem IsCommaSuccessor.le {b k k' m : ℕ} (h : IsCommaSuccessor b k k')
    (hm : IsCommaChild b k m) : k' ≤ m := h.2 hm
/-- Every integer `k` has at most one comma-successor in base `b`. -/
theorem isCommaSuccessor_unique {b k k₁ k₂ : ℕ} (h₁ : IsCommaSuccessor b k k₁)
    (h₂ : IsCommaSuccessor b k k₂) : k₁ = k₂ := h₁.unique h₂
/-- Every integer `n` is the comma-successor of at most one integer `k`. -/
theorem isCommaSuccessor_left_unique {b k₁ k₂ n : ℕ} (h₁ : IsCommaSuccessor b k₁ n)
    (h₂ : IsCommaSuccessor b k₂ n) : k₁ = k₂ :=
  isCommaChild_left_unique (two_le_of_isCommaChild h₁.isCommaChild) h₁.isCommaChild h₂.isCommaChild
/-- Characterization of `Nat.IsCommaSuccessor` over `commaChildren b k`. -/
theorem isCommaSuccessor_iff_mem_commaChildren {b k k' : ℕ} :
    IsCommaSuccessor b k k' ↔ k' ∈ commaChildren b k ∧ ∀ m ∈ commaChildren b k, k' ≤ m := by
  simp only [isCommaSuccessor_iff, mem_commaChildren_iff]
/-- Computable decidability of `Nat.IsCommaSuccessor b k k'`. -/
instance instDecidableIsCommaSuccessor (b k k' : ℕ) : Decidable (IsCommaSuccessor b k k') :=
  decidable_of_iff' _ isCommaSuccessor_iff_mem_commaChildren
/-- Computable `DecidableRel` instance for `Nat.IsCommaSuccessor b`. -/
instance instDecidableRelIsCommaSuccessor (b : ℕ) : DecidableRel (IsCommaSuccessor b) :=
  instDecidableIsCommaSuccessor b

/-- Computable comma-successor of `k` in base `b`. -/
def commaSuccessor? (b k : ℕ) : Option ℕ :=
  if h : (commaChildren b k).Nonempty then some ((commaChildren b k).min' h) else none
theorem commaSuccessor?_def (b k : ℕ) :
    commaSuccessor? b k =
      if h : (commaChildren b k).Nonempty then some ((commaChildren b k).min' h) else none := rfl
@[simp, grind =] theorem commaSuccessor?_zero_right (b : ℕ) : commaSuccessor? b 0 = none := by
  simp [commaSuccessor?]
/-- `commaSuccessor? b k = some k'` holds if and only if `IsCommaSuccessor b k k'`. -/
theorem commaSuccessor?_eq_some_iff {b k k' : ℕ} :
    commaSuccessor? b k = some k' ↔ IsCommaSuccessor b k k' := by
  rw [commaSuccessor?, isCommaSuccessor_iff_mem_commaChildren]
  split_ifs with hne
  · simp only [Option.some.injEq]
    exact ⟨fun h ↦ h ▸ ⟨Finset.min'_mem _ hne, fun m hm ↦ Finset.min'_le _ m hm⟩,
      fun ⟨hk', hmin⟩ ↦ le_antisymm (Finset.min'_le _ k' hk') (hmin _ (Finset.min'_mem _ hne))⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [hne]
/-- `commaSuccessor? b k = none` holds if and only if `commaChildren b k = ∅`. -/
theorem commaSuccessor?_eq_none_iff_commaChildren_eq_empty {b k : ℕ} :
    commaSuccessor? b k = none ↔ commaChildren b k = ∅ := by
  rw [commaSuccessor?]
  split_ifs with hne
  · simp [hne.ne_empty]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
/-- `commaSuccessor? b k = none` holds if and only if `k` has no comma-child in base `b`. -/
theorem commaSuccessor?_eq_none_iff {b k : ℕ} :
    commaSuccessor? b k = none ↔ ∀ k', ¬ IsCommaChild b k k' := by
  rw [commaSuccessor?_eq_none_iff_commaChildren_eq_empty, Finset.eq_empty_iff_forall_notMem]
  simp only [mem_commaChildren_iff]
/-- A number `k` has a comma-successor if and only if it has at least one comma-child. -/
theorem exists_isCommaSuccessor_iff_exists_isCommaChild {b k : ℕ} :
    (∃ k', IsCommaSuccessor b k k') ↔ ∃ k', IsCommaChild b k k' := by
  refine ⟨fun ⟨k', hk'⟩ ↦ ⟨k', hk'.isCommaChild⟩, fun ⟨k', hk'⟩ ↦ ?_⟩
  have hne : (commaChildren b k).Nonempty := ⟨k', mem_commaChildren_iff.mpr hk'⟩
  exact ⟨(commaChildren b k).min' hne,
    commaSuccessor?_eq_some_iff.mp (by simp [commaSuccessor?, hne])⟩

/-- Computable comma-number `k' - k` associated with `k` and its comma-successor `k'`. -/
def commaNumber? (b k : ℕ) : Option ℕ := (commaSuccessor? b k).map (· - k)
theorem commaNumber?_def (b k : ℕ) : commaNumber? b k = (commaSuccessor? b k).map (· - k) := rfl
@[simp, grind =] theorem commaNumber?_zero_right (b : ℕ) : commaNumber? b 0 = none := by
  simp [commaNumber?]
theorem commaNumber?_eq_some_iff {b k c : ℕ} :
    commaNumber? b k = some c ↔ ∃ k', commaSuccessor? b k = some k' ∧ k' - k = c := by
  simp [commaNumber?]
@[simp, grind =] theorem commaNumber?_eq_none_iff {b k : ℕ} :
    commaNumber? b k = none ↔ commaSuccessor? b k = none := by simp [commaNumber?]
/-- Fundamental recurrence linking `commaSuccessor?`, `commaNumber?`, and `commaPair`. -/
theorem add_eq_of_commaSuccessor? {b k k' : ℕ} (hb : 2 ≤ b) (h : commaSuccessor? b k = some k') :
    commaNumber? b k = some (commaPair b k k') ∧ k' = k + commaPair b k k' := by
  have hchild : IsCommaChild b k k' := (commaSuccessor?_eq_some_iff.mp h).isCommaChild
  have hcp : 1 ≤ commaPair b k k' := one_le_commaPair hb hchild.2.1 k
  refine ⟨?_, hchild.2.2⟩
  rw [commaNumber?, h, Option.map_some]; have heq := hchild.2.2; exact congrArg some (by omega)
/-- Constant-leading-digit successor formula: when
`k + b ^ 2 ≤ (leadingDigit b k + 1) * b ^ Nat.log b k`, `k + ((k % b) * b + leadingDigit b k)` is
the unique comma-child and hence the comma-successor of `k`. -/
theorem commaSuccessor?_eq_some_of_add_sq_le {b k : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k)
    (hbound : k + b ^ 2 ≤ (leadingDigit b k + 1) * b ^ Nat.log b k) :
    commaSuccessor? b k = some (k + ((k % b) * b + leadingDigit b k)) := by
  set L := Nat.log b k
  set f := leadingDigit b k
  have hf1 : 1 ≤ f := one_le_leadingDigit hb hk
  have hfb : f < b := leadingDigit_lt hb hk
  obtain ⟨hkeq, _⟩ : f * b ^ L + k % b ^ L = k ∧ k % b ^ L < b ^ L :=
    leadingDigit_mul_pow_add_mod hb
  have hk_lo : f * b ^ L ≤ k := hkeq ▸ Nat.le_add_right _ _
  have hconst : ∀ m < b ^ 2, leadingDigit b (k + m) = f := fun m hm ↦
    leadingDigit_eq_of_le_of_lt (k := L) hb hf1 hfb (hk_lo.trans (Nat.le_add_right k m))
      (by change k + b ^ 2 ≤ (f + 1) * b ^ L at hbound; omega)
  set k' := k + ((k % b) * b + f)
  have hdiff : (k % b) * b + f < b ^ 2 := commaPair_lt_sq hb k k
  have hk'_child : IsCommaChild b k k' := ⟨hk, by omega, by rw [commaPair_def, hconst _ hdiff]⟩
  rw [commaSuccessor?_eq_some_iff, isCommaSuccessor_iff]
  refine ⟨hk'_child, fun m hm ↦ ?_⟩
  have hm_ld : leadingDigit b m = f := hm.2.2 ▸ hconst _ (commaPair_lt_sq hb k m)
  have hmeq : m = k' := leadingDigit_injective_on_commaChildren hm hk'_child
    (hm_ld.trans (hconst _ hdiff).symm)
  omega

/-- Integer-encoded comma-successor of `k` in base `b` (`-1` when `none`). -/
def commaSuccessorInt (b k : ℕ) : ℤ :=
  match commaSuccessor? b k with | some k' => (k' : ℤ) | none => -1
theorem commaSuccessorInt_def (b k : ℕ) :
    commaSuccessorInt b k = match commaSuccessor? b k with | some k' => (k' : ℤ) | none => -1 := rfl
theorem commaSuccessorInt_of_eq_some {b k k' : ℕ} (h : commaSuccessor? b k = some k') :
    commaSuccessorInt b k = (k' : ℤ) := by simp [commaSuccessorInt, h]
theorem commaSuccessorInt_of_eq_none {b k : ℕ} (h : commaSuccessor? b k = none) :
    commaSuccessorInt b k = -1 := by simp [commaSuccessorInt, h]
/-- Integer-encoded comma-number of `k` in base `b` (`-1` when `none`). -/
def commaNumberInt (b k : ℕ) : ℤ :=
  match commaNumber? b k with | some c => (c : ℤ) | none => -1
theorem commaNumberInt_def (b k : ℕ) :
    commaNumberInt b k = match commaNumber? b k with | some c => (c : ℤ) | none => -1 := rfl
theorem commaNumberInt_of_eq_some {b k c : ℕ} (h : commaNumber? b k = some c) :
    commaNumberInt b k = (c : ℤ) := by simp [commaNumberInt, h]
theorem commaNumberInt_of_eq_none {b k : ℕ} (h : commaNumber? b k = none) :
    commaNumberInt b k = -1 := by simp [commaNumberInt, h]

/-! ### Comma sequences and the comma transform -/

/-- The `0`-indexed comma sequence in base `b` starting at `s`. -/
def commaSeq? (b s : ℕ) : ℕ → Option ℕ
  | 0 => some s
  | n + 1 => (commaSeq? b s n).bind (commaSuccessor? b)
@[simp, grind =] theorem commaSeq?_zero (b s : ℕ) : commaSeq? b s 0 = some s := rfl
@[simp, grind =] theorem commaSeq?_succ (b s n : ℕ) :
    commaSeq? b s (n + 1) = (commaSeq? b s n).bind (commaSuccessor? b) := rfl
theorem commaSeq?_one (b s : ℕ) : commaSeq? b s 1 = commaSuccessor? b s := rfl
/-- Once `commaSeq? b s` reaches `none` at index `m`, it remains `none` at all `n ≥ m`. -/
theorem commaSeq?_eq_none_of_eq_none {b s m n : ℕ} (hm : commaSeq? b s m = none) (hmn : m ≤ n) :
    commaSeq? b s n = none := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn; clear hmn
  induction d with
  | zero => simpa using hm
  | succ _ ih => rw [Nat.add_succ, commaSeq?_succ, ih]; rfl
/-- Time-translation law: shifting `m` steps from `some t` gives `commaSeq? b t`. -/
theorem commaSeq?_add {b s m t : ℕ} (hm : commaSeq? b s m = some t) (n : ℕ) :
    commaSeq? b s (m + n) = commaSeq? b t n := by
  induction n with
  | zero => simpa using hm
  | succ _ ih => rw [Nat.add_succ, commaSeq?_succ, commaSeq?_succ, ih]
/-- Predecessor witness for a defined successor step in `commaSeq?`. -/
theorem exists_commaSeq?_pred_of_succ_eq_some {b s n y : ℕ}
    (hy : commaSeq? b s (n + 1) = some y) :
    ∃ x, commaSeq? b s n = some x ∧ commaSuccessor? b x = some y := by
  rcases h : commaSeq? b s n with _ | x
  · simp [h] at hy
  · exact ⟨x, rfl, by simpa [h] using hy⟩
/-- Every defined term of `commaSeq? b s` is positive whenever `1 ≤ s`. -/
theorem one_le_of_commaSeq?_eq_some {b s n x : ℕ} (hs : 1 ≤ s)
    (hx : commaSeq? b s n = some x) : 1 ≤ x := by
  induction n generalizing x with
  | zero => simp only [commaSeq?_zero, Option.some.injEq] at hx; omega
  | succ _ _ =>
    obtain ⟨_, _, hsucc⟩ := exists_commaSeq?_pred_of_succ_eq_some hx
    exact (commaSuccessor?_eq_some_iff.mp hsucc).isCommaChild.2.1
/-- Any comma sequence in base `b ≥ 2` is strictly monotonically increasing where defined. -/
theorem strictMono_of_commaSeq? {b s m n x y : ℕ} (hb : 2 ≤ b) (hmn : m < n)
    (hx : commaSeq? b s m = some x) (hy : commaSeq? b s n = some y) : x < y := by
  obtain ⟨d, hd⟩ : ∃ d, n = m + (d + 1) := ⟨n - m - 1, by omega⟩
  clear hmn; subst hd
  induction d generalizing y with
  | zero =>
    obtain ⟨prev, hprev, hsucc⟩ := exists_commaSeq?_pred_of_succ_eq_some hy
    cases hprev.symm.trans hx
    exact lt_of_isCommaChild hb (commaSuccessor?_eq_some_iff.mp hsucc).isCommaChild
  | succ _ ih =>
    obtain ⟨prev, hprev, hsucc⟩ := exists_commaSeq?_pred_of_succ_eq_some hy
    exact (ih hprev).trans
      (lt_of_isCommaChild hb (commaSuccessor?_eq_some_iff.mp hsucc).isCommaChild)

/-- The comma transform of `a : ℕ → ℕ` in base `b`, sending `n` to `commaPair b (a n) (a (n + 1))`.
-/
def commaTransform (b : ℕ) (a : ℕ → ℕ) (n : ℕ) : ℕ := commaPair b (a n) (a (n + 1))
theorem commaTransform_def (b : ℕ) (a : ℕ → ℕ) :
    commaTransform b a = fun n ↦ commaPair b (a n) (a (n + 1)) := rfl
@[simp, grind =] theorem commaTransform_apply (b : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    commaTransform b a n = commaPair b (a n) (a (n + 1)) := rfl

/-- Predicate characterizing maximal positive sequences `seq : ℕ → Option ℕ` starting with `s`
whose first differences coincide with their comma transform in base `b`. -/
def IsMaximalCommaDiffSeq (b s : ℕ) (seq : ℕ → Option ℕ) : Prop :=
  seq 0 = some s ∧ (∀ n x : ℕ, seq n = some x → 1 ≤ x) ∧
    (∀ n : ℕ, seq n = none → seq (n + 1) = none) ∧
    (∀ n x y : ℕ, seq n = some x → seq (n + 1) = some y →
      (y : ℤ) - (x : ℤ) = (commaPair b x y : ℤ)) ∧
    (∀ n x : ℕ, seq n = some x → seq (n + 1) = none →
      ∀ y : ℕ, 1 ≤ y → (y : ℤ) - (x : ℤ) ≠ (commaPair b x y : ℤ))
theorem isMaximalCommaDiffSeq_def (b s : ℕ) (seq : ℕ → Option ℕ) :
    IsMaximalCommaDiffSeq b s seq ↔
      seq 0 = some s ∧ (∀ n x : ℕ, seq n = some x → 1 ≤ x) ∧
        (∀ n : ℕ, seq n = none → seq (n + 1) = none) ∧
        (∀ n x y : ℕ, seq n = some x → seq (n + 1) = some y →
          (y : ℤ) - (x : ℤ) = (commaPair b x y : ℤ)) ∧
        (∀ n x : ℕ, seq n = some x → seq (n + 1) = none →
          ∀ y : ℕ, 1 ≤ y → (y : ℤ) - (x : ℤ) ≠ (commaPair b x y : ℤ)) := Iff.rfl
/-- Infinite-sequence specialization of `IsMaximalCommaDiffSeq` via `commaTransform`. -/
theorem isMaximalCommaDiffSeq_some_iff_commaTransform {b s : ℕ} {a : ℕ → ℕ} :
    IsMaximalCommaDiffSeq b s (fun n ↦ some (a n)) ↔
      a 0 = s ∧ (∀ n, 1 ≤ a n) ∧
        ∀ n, (a (n + 1) : ℤ) - (a n : ℤ) = (commaTransform b a n : ℤ) := by
  simp [IsMaximalCommaDiffSeq, commaTransform]
/-- For every `s ≥ 1`, `commaSeq? b s` satisfies `IsMaximalCommaDiffSeq b s`. -/
theorem isMaximalCommaDiffSeq_commaSeq? {b s : ℕ} (hs : 1 ≤ s) :
    IsMaximalCommaDiffSeq b s (commaSeq? b s) := by
  refine ⟨rfl, fun n x hx ↦ one_le_of_commaSeq?_eq_some hs hx,
    fun n hn ↦ commaSeq?_eq_none_of_eq_none hn (Nat.le_succ n), ?_, ?_⟩
  · intro n x y hx hy
    have hsucc : commaSuccessor? b x = some y := by simpa [hx] using hy
    exact (isCommaChild_iff_int_sub.mp (commaSuccessor?_eq_some_iff.mp hsucc).isCommaChild).2.2
  · intro n x hx hnone y hy1 heq
    have hx1 : 1 ≤ x := one_le_of_commaSeq?_eq_some hs hx
    have hsucc_none : commaSuccessor? b x = none := by simpa [hx] using hnone
    exact commaSuccessor?_eq_none_iff.mp hsucc_none y
      (isCommaChild_iff_int_sub.mpr ⟨hx1, hy1, heq⟩)
/-- Lexicographic characterization of `commaSeq? b s`: among all maximal positive comma-difference
sequences starting at `s ≥ 1`, `commaSeq? b s` is strictly smaller at the first disagreement than
any distinct competitor `seq`. -/
theorem commaSeq?_lex_lt_of_isMaximalCommaDiffSeq {b s : ℕ} {seq : ℕ → Option ℕ} (hs : 1 ≤ s)
    (hseq : IsMaximalCommaDiffSeq b s seq) (hne : seq ≠ commaSeq? b s) :
    ∃ n z y, (∀ i < n, commaSeq? b s i = seq i) ∧
      commaSeq? b s n = some z ∧ seq n = some y ∧ z < y := by
  classical
  have hex : ∃ n, commaSeq? b s n ≠ seq n := by
    by_contra hall; push Not at hall; exact hne (funext hall).symm
  let n := Nat.find hex
  have hn_ne : commaSeq? b s n ≠ seq n := Nat.find_spec hex
  have hn_min : ∀ i < n, commaSeq? b s i = seq i := fun i hi ↦
    Decidable.byContradiction (Nat.find_min hex hi)
  rcases n with _ | m
  · exact (hn_ne (by simp [hseq.1])).elim
  · have hm_eq : commaSeq? b s m = seq m := hn_min m (Nat.lt_succ_self m)
    rcases hx : commaSeq? b s m with _ | x
    · exact (hn_ne (by simp [hx, hseq.2.2.1 m (hm_eq.symm.trans hx)])).elim
    · have hseq_m : seq m = some x := hm_eq.symm.trans hx
      have hx1 : 1 ≤ x := one_le_of_commaSeq?_eq_some hs hx
      rcases hy : seq (m + 1) with _ | y
      · exfalso
        have hno_child : ∀ w, ¬ IsCommaChild b x w := fun w hw ↦
          hseq.2.2.2.2 m x hseq_m hy w (isCommaChild_iff_int_sub.mp hw).2.1
            (isCommaChild_iff_int_sub.mp hw).2.2
        exact hn_ne (by simp [hx, commaSuccessor?_eq_none_iff.mpr hno_child, hy])
      · have hchild_y : IsCommaChild b x y := isCommaChild_iff_int_sub.mpr
          ⟨hx1, hseq.2.1 (m + 1) y hy, hseq.2.2.2.1 m x y hseq_m hy⟩
        obtain ⟨z, hz_succ⟩ := exists_isCommaSuccessor_iff_exists_isCommaChild.mpr ⟨y, hchild_y⟩
        have hcs_m1 : commaSeq? b s (m + 1) = some z := by
          simp [hx, commaSuccessor?_eq_some_iff.mpr hz_succ]
        exact ⟨m + 1, z, y, hn_min, hcs_m1, hy,
          lt_of_le_of_ne (hz_succ.le hchild_y) fun hzy ↦ hn_ne (hcs_m1.trans (hzy ▸ hy.symm))⟩

/-! ### Concrete benchmarks from Sections 1 and 3 -/

/-- The first nine terms of the decimal comma sequence starting at `1` (OEIS A121805). -/
theorem commaSeq?_ten_one_prefix :
    (List.range 9).map (commaSeq? 10 1) =
      [1, 12, 35, 94, 135, 186, 248, 331, 344].map some := by decide
/-- The first eight comma-numbers of the decimal comma sequence starting at `1` (OEIS A366487). -/
theorem commaNumber?_ten_one_prefix :
    (List.range 8).map (fun n ↦ (commaSeq? 10 1 n).bind (commaNumber? 10)) =
      [11, 23, 59, 41, 51, 62, 83, 13].map some := by decide
/-- Initial term of the decimal comma sequence starting at `3`. -/
theorem commaSeq?_ten_three_zero : commaSeq? 10 3 0 = some 3 := rfl
/-- Second term of the decimal comma sequence starting at `3`, equal to `36`. -/
theorem commaSeq?_ten_three_one : commaSeq? 10 3 1 = some 36 := by decide
/-- Termination of the decimal comma sequence starting at `3` after two terms (`3, 36`). -/
theorem commaSeq?_ten_three_two : commaSeq? 10 3 2 = none := by decide
/-- First fourteen terms of the base-`10` comma transform of `0, 1, 2, …` (OEIS A367362). -/
theorem commaTransform_ten_id_prefix :
    (List.range 14).map (commaTransform 10 id) =
      [1, 12, 23, 34, 45, 56, 67, 78, 89, 91, 1, 11, 21, 31] := by decide

/-! ### Computable parent options and ancestor roots $R_c(n)$ and $R_s(n)$ -/

/-- Computable parent of `n` in the base-`b` comma-child relation. -/
def commaChildParent? (b n : ℕ) : Option ℕ :=
  if 2 ≤ b ∧ 1 ≤ n ∧ 1 ≤ commaParentInt b n then some (commaParentInt b n).toNat else none
theorem commaChildParent?_def (b n : ℕ) :
    commaChildParent? b n =
      if 2 ≤ b ∧ 1 ≤ n ∧ 1 ≤ commaParentInt b n then some (commaParentInt b n).toNat else none :=
  rfl
@[simp, grind =] theorem commaChildParent?_eq_some_iff {b n k : ℕ} :
    commaChildParent? b n = some k ↔ IsCommaChild b k n := by
  rw [commaChildParent?]
  split_ifs with h
  · simp only [Option.some.injEq]; rcases h with ⟨hb, hn, hp⟩
    refine ⟨fun heq ↦ heq ▸ isCommaChild_toNat_commaParentInt hb hn hp, fun hchild ↦ ?_⟩
    have hz := eq_commaParentInt_of_isCommaChild hb hchild; omega
  · refine ⟨by simp, fun hchild ↦ ?_⟩
    have hb := two_le_of_isCommaChild hchild
    have hz := eq_commaParentInt_of_isCommaChild hb hchild; have hk1 := hchild.1
    exact h ⟨hb, hchild.2.1, by omega⟩
/-- `commaChildParent? b n = none` holds iff `n` has no comma-parent in base `b`. -/
theorem commaChildParent?_eq_none_iff {b n : ℕ} :
    commaChildParent? b n = none ↔ ∀ k, ¬ IsCommaChild b k n := by
  rw [Option.eq_none_iff_forall_ne_some]; simp only [ne_eq, commaChildParent?_eq_some_iff]
/-- Every comma-child parent `k` of `n` satisfies `k < n`. -/
theorem lt_of_commaChildParent?_eq_some {b n k : ℕ} (h : commaChildParent? b n = some k) :
    k < n :=
  have hchild := commaChildParent?_eq_some_iff.mp h
  lt_of_isCommaChild (two_le_of_isCommaChild hchild) hchild

/-- Computable parent of `n` in the base-`b` comma-successor relation. -/
def commaSuccessorParent? (b n : ℕ) : Option ℕ :=
  match commaChildParent? b n with
  | some k => if commaSuccessor? b k = some n then some k else none
  | none => none
theorem commaSuccessorParent?_def (b n : ℕ) :
    commaSuccessorParent? b n =
      match commaChildParent? b n with
      | some k => if commaSuccessor? b k = some n then some k else none
      | none => none := rfl
@[simp, grind =] theorem commaSuccessorParent?_eq_some_iff {b n k : ℕ} :
    commaSuccessorParent? b n = some k ↔ IsCommaSuccessor b k n := by
  rw [commaSuccessorParent?]
  rcases hp : commaChildParent? b n with _ | p
  · refine ⟨by simp, fun hsucc ↦ ?_⟩
    have hsome := commaChildParent?_eq_some_iff.mpr hsucc.isCommaChild; simp [hp] at hsome
  · dsimp only
    split_ifs with hs
    · simp only [Option.some.injEq]
      refine ⟨fun heq ↦ heq ▸ commaSuccessor?_eq_some_iff.mp hs, fun hsucc ↦ ?_⟩
      have hp' := commaChildParent?_eq_some_iff.mp hp
      exact isCommaChild_left_unique (two_le_of_isCommaChild hp') hp' hsucc.isCommaChild
    · refine ⟨by simp, fun hsucc ↦ ?_⟩
      have hp' := commaChildParent?_eq_some_iff.mp hp
      have hpk := isCommaChild_left_unique (two_le_of_isCommaChild hp') hp' hsucc.isCommaChild
      subst hpk; exact hs (commaSuccessor?_eq_some_iff.mpr hsucc)
/-- `commaSuccessorParent? b n = none` holds iff `n` is not a comma-successor in base `b`. -/
theorem commaSuccessorParent?_eq_none_iff {b n : ℕ} :
    commaSuccessorParent? b n = none ↔ ∀ k, ¬ IsCommaSuccessor b k n := by
  rw [Option.eq_none_iff_forall_ne_some]; simp only [ne_eq, commaSuccessorParent?_eq_some_iff]
/-- Every comma-successor parent `k` of `n` satisfies `k < n`. -/
theorem lt_of_commaSuccessorParent?_eq_some {b n k : ℕ}
    (h : commaSuccessorParent? b n = some k) : k < n :=
  have hchild := (commaSuccessorParent?_eq_some_iff.mp h).isCommaChild
  lt_of_isCommaChild (two_le_of_isCommaChild hchild) hchild

private abbrev recOption (step : ℕ → Option ℕ) (fuel x : ℕ) : ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ → ℕ) id
    (fun _ rec cur ↦ match step cur with | none => cur | some y => rec y) fuel x
private lemma recOption_eq_of_le {step : ℕ → Option ℕ}
    (hstep : ∀ m y, step m = some y → y < m) :
    ∀ x fuel, x ≤ fuel → recOption step fuel x = recOption step x x := by
  intro x; induction x using Nat.strong_induction_on with
  | ind x ih =>
    intro fuel hle; rcases x with _ | x'
    · rcases fuel with _ | f
      · rfl
      · dsimp only [recOption]
        rcases hs : step 0 with _ | y
        · rfl
        · exact absurd (hstep 0 y hs) (Nat.not_lt_zero y)
    · rcases fuel with _ | f
      · omega
      · dsimp only [recOption]
        rcases hs : step (x' + 1) with _ | y
        · rfl
        · have hy : y < x' + 1 := hstep (x' + 1) y hs
          simp only; exact (ih y hy f (by omega)).trans (ih y hy x' (by omega)).symm
private lemma recOption_of_eq_none {step : ℕ → Option ℕ} {x : ℕ} (hs : step x = none) :
    recOption step x x = x := by
  rcases x with _ | x'
  · rfl
  · dsimp only [recOption]; simp only [hs]
private lemma recOption_of_eq_some {step : ℕ → Option ℕ}
    (hstep : ∀ m y, step m = some y → y < m) {x y : ℕ} (hs : step x = some y) :
    recOption step x x = recOption step y y := by
  have hy : y < x := hstep x y hs
  rcases x with _ | x'
  · omega
  · dsimp only [recOption]; simp only [hs]; exact recOption_eq_of_le hstep y x' (by omega)
private lemma recOption_spec {R : ℕ → ℕ → Prop} {step : ℕ → Option ℕ}
    (hiff : ∀ m y, step m = some y ↔ R y m) (hlt : ∀ k m, R k m → k < m) (n : ℕ) :
    (∀ k, ¬ R k (recOption step n n)) ∧ Relation.ReflTransGen R (recOption step n n) n := by
  have hstep : ∀ m y, step m = some y → y < m := fun m y h ↦ hlt y m ((hiff m y).mp h)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases hs : step n with _ | y
    · rw [recOption_of_eq_none hs]; refine ⟨fun k hk ↦ ?_, .refl⟩
      have hsome := (hiff n k).mpr hk; simp [hs] at hsome
    · have hyn : R y n := (hiff n y).mp hs
      rw [recOption_of_eq_some hstep hs]
      exact ⟨(ih y (hlt y n hyn)).1, (ih y (hlt y n hyn)).2.tail hyn⟩
private lemma eq_recOption_iff {R : ℕ → ℕ → Prop} {step : ℕ → Option ℕ}
    (hiff : ∀ m y, step m = some y ↔ R y m) (hlt : ∀ k m, R k m → k < m) {n r : ℕ} :
    r = recOption step n n ↔ (∀ k, ¬ R k r) ∧ Relation.ReflTransGen R r n := by
  have hstep : ∀ m y, step m = some y → y < m := fun m y h ↦ hlt y m ((hiff m y).mp h)
  refine ⟨fun hr ↦ hr ▸ recOption_spec hiff hlt n, ?_⟩
  rintro ⟨hno, hrel⟩
  induction hrel with
  | refl =>
    have hs : step r = none :=
      Option.eq_none_iff_forall_ne_some.mpr fun k hk ↦ hno k ((hiff r k).mp hk)
    exact (recOption_of_eq_none hs).symm
  | @tail x m _ hxm ih => rw [recOption_of_eq_some hstep ((hiff m x).mpr hxm)]; exact ih

/-- Most remote ancestor $R_c(n)$ of `n` in the base-`b` comma-child graph $G_c$. -/
def commaRootChild (b n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ → ℕ) id
    (fun _ rec cur ↦ match commaChildParent? b cur with | none => cur | some y => rec y) n n
theorem commaRootChild_def (b n : ℕ) :
    commaRootChild b n =
      Nat.rec (motive := fun _ ↦ ℕ → ℕ) id
        (fun _ rec cur ↦ match commaChildParent? b cur with | none => cur | some y => rec y) n n :=
  rfl
@[simp, grind =] theorem commaRootChild_of_eq_none {b n : ℕ} (h : commaChildParent? b n = none) :
    commaRootChild b n = n := recOption_of_eq_none h
/-- Stepping equation for `Nat.commaRootChild` when `commaChildParent? b n = some k`. -/
theorem commaRootChild_of_eq_some {b n k : ℕ} (h : commaChildParent? b n = some k) :
    commaRootChild b n = commaRootChild b k :=
  recOption_of_eq_some (step := commaChildParent? b) (fun _ _ ↦ lt_of_commaChildParent?_eq_some) h
/-- `commaRootChild b n` is an in-degree-`0` ancestor of `n` under `IsCommaChild b`. -/
theorem commaRootChild_spec (b n : ℕ) :
    (∀ k, ¬ IsCommaChild b k (commaRootChild b n)) ∧
      Relation.ReflTransGen (IsCommaChild b) (commaRootChild b n) n :=
  recOption_spec (step := commaChildParent? b) (R := IsCommaChild b)
    (fun _ _ ↦ commaChildParent?_eq_some_iff)
    (fun _ _ h ↦ lt_of_isCommaChild (two_le_of_isCommaChild h) h) n
/-- Complete characterization of $R_c(n)$ as the unique in-degree-`0` ancestor of `n` under
`Relation.ReflTransGen (IsCommaChild b)`. -/
theorem eq_commaRootChild_iff {b n r : ℕ} :
    r = commaRootChild b n ↔
      (∀ k, ¬ IsCommaChild b k r) ∧ Relation.ReflTransGen (IsCommaChild b) r n :=
  eq_recOption_iff (step := commaChildParent? b) (R := IsCommaChild b)
    (fun _ _ ↦ commaChildParent?_eq_some_iff)
    (fun _ _ h ↦ lt_of_isCommaChild (two_le_of_isCommaChild h) h)
/-- Every `n` has `commaRootChild b n` as its unique in-degree-`0` comma-child ancestor. -/
theorem existsUnique_commaChild_ancestor (b n : ℕ) :
    ∃! r, (∀ k, ¬ IsCommaChild b k r) ∧ Relation.ReflTransGen (IsCommaChild b) r n :=
  ⟨commaRootChild b n, commaRootChild_spec b n, fun _ hr ↦ eq_commaRootChild_iff.mpr hr⟩
/-- `commaRootChild b n` is positive whenever `n ≥ 1`. -/
theorem one_le_commaRootChild {b n : ℕ} (hn : 1 ≤ n) : 1 ≤ commaRootChild b n := by
  rcases (commaRootChild_spec b n).2.cases_head with heq | ⟨_, hstep, _⟩
  · omega
  · exact hstep.1

/-- Most remote ancestor $R_s(n)$ of `n` in the base-`b` comma-successor graph $G_s$. -/
def commaRootSuccessor (b n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ → ℕ) id
    (fun _ rec cur ↦ match commaSuccessorParent? b cur with | none => cur | some y => rec y) n n
theorem commaRootSuccessor_def (b n : ℕ) :
    commaRootSuccessor b n =
      Nat.rec (motive := fun _ ↦ ℕ → ℕ) id
        (fun _ rec cur ↦
          match commaSuccessorParent? b cur with | none => cur | some y => rec y) n n := rfl
@[simp, grind =] theorem commaRootSuccessor_of_eq_none {b n : ℕ}
    (h : commaSuccessorParent? b n = none) :
    commaRootSuccessor b n = n := recOption_of_eq_none h
/-- Stepping equation for `Nat.commaRootSuccessor` when `commaSuccessorParent? b n = some k`. -/
theorem commaRootSuccessor_of_eq_some {b n k : ℕ} (h : commaSuccessorParent? b n = some k) :
    commaRootSuccessor b n = commaRootSuccessor b k :=
  recOption_of_eq_some (step := commaSuccessorParent? b)
    (fun _ _ ↦ lt_of_commaSuccessorParent?_eq_some) h
/-- `commaRootSuccessor b n` is an in-degree-`0` ancestor of `n` under `IsCommaSuccessor b`. -/
theorem commaRootSuccessor_spec (b n : ℕ) :
    (∀ k, ¬ IsCommaSuccessor b k (commaRootSuccessor b n)) ∧
      Relation.ReflTransGen (IsCommaSuccessor b) (commaRootSuccessor b n) n :=
  recOption_spec (step := commaSuccessorParent? b) (R := IsCommaSuccessor b)
    (fun _ _ ↦ commaSuccessorParent?_eq_some_iff)
    (fun _ _ h ↦ lt_of_isCommaChild (two_le_of_isCommaChild h.isCommaChild) h.isCommaChild) n
/-- Complete characterization of $R_s(n)$ as the unique in-degree-`0` ancestor of `n` under
`Relation.ReflTransGen (IsCommaSuccessor b)`. -/
theorem eq_commaRootSuccessor_iff {b n r : ℕ} :
    r = commaRootSuccessor b n ↔
      (∀ k, ¬ IsCommaSuccessor b k r) ∧ Relation.ReflTransGen (IsCommaSuccessor b) r n :=
  eq_recOption_iff (step := commaSuccessorParent? b) (R := IsCommaSuccessor b)
    (fun _ _ ↦ commaSuccessorParent?_eq_some_iff)
    (fun _ _ h ↦ lt_of_isCommaChild (two_le_of_isCommaChild h.isCommaChild) h.isCommaChild)
/-- Every `n` has `commaRootSuccessor b n` as its unique in-degree-`0` comma-successor ancestor. -/
theorem existsUnique_commaSuccessor_ancestor (b n : ℕ) :
    ∃! r, (∀ k, ¬ IsCommaSuccessor b k r) ∧ Relation.ReflTransGen (IsCommaSuccessor b) r n :=
  ⟨commaRootSuccessor b n, commaRootSuccessor_spec b n,
    fun _ hr ↦ eq_commaRootSuccessor_iff.mpr hr⟩
/-- `commaRootSuccessor b n` is positive whenever `n ≥ 1`. -/
theorem one_le_commaRootSuccessor {b n : ℕ} (hn : 1 ≤ n) : 1 ≤ commaRootSuccessor b n := by
  rcases (commaRootSuccessor_spec b n).2.cases_head with heq | ⟨_, hstep, _⟩
  · omega
  · exact hstep.isCommaChild.1
/-- First `62` values of the decimal successor-root sequence $R_s(n)$ (`1 ≤ n ≤ 62`, OEIS A367366).
-/
theorem commaRootSuccessor_ten_prefix :
    (List.range' 1 62).map (commaRootSuccessor 10) =
      [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 10, 1, 13, 14, 15, 16, 17, 18, 19, 20, 21, 20,
       10, 2, 25, 26, 27, 28, 29, 30, 31, 32, 30, 21, 1, 3, 37, 38, 39, 40, 41, 42,
       43, 40, 31, 20, 13, 4, 49, 50, 51, 52, 53, 54, 50, 41, 32, 10, 14, 60, 5, 62] := by decide
/-- In base `10`, $R_c(n)$ (OEIS A367617) agrees with $R_s(n)$ for `1 ≤ n ≤ 59`. -/
theorem commaRootChild_ten_agree_prefix :
    (List.range' 1 59).map (commaRootChild 10) =
      (List.range' 1 59).map (commaRootSuccessor 10) := by decide
/-- At `n = 60` in base `10`, $R_c(60) = 14$ because `14` has comma-children `59` and `60`. -/
theorem commaRootChild_ten_sixty : commaRootChild 10 60 = 14 := by decide
/-- At `n = 60` in base `10`, $R_s(60) = 60$ since `60` is not the least child of `14`. -/
theorem commaRootSuccessor_ten_sixty : commaRootSuccessor 10 60 = 60 := by decide

/-! ### Successor and child directed graphs $G_s$ and $G_c$ on `ℕ+` -/

/-- The comma-successor directed graph $G_s$ in base `b` on `ℕ+`. -/
def commaSuccessorGraph (b : ℕ) : Digraph ℕ+ where Adj i j := IsCommaSuccessor b i.val j.val
theorem commaSuccessorGraph_def (b : ℕ) :
    commaSuccessorGraph b = ⟨fun i j ↦ IsCommaSuccessor b i.val j.val⟩ := rfl
@[simp, grind =] theorem commaSuccessorGraph_adj (b : ℕ) (i j : ℕ+) :
    (commaSuccessorGraph b).Adj i j ↔ IsCommaSuccessor b i.val j.val := Iff.rfl
/-- Computable decidability of adjacency in `commaSuccessorGraph b`. -/
instance instDecidableRelCommaSuccessorGraphAdj (b : ℕ) :
    DecidableRel (commaSuccessorGraph b).Adj :=
  fun i j ↦ instDecidableIsCommaSuccessor b i.val j.val

/-- The comma-child directed graph $G_c$ in base `b` on `ℕ+`. -/
def commaChildGraph (b : ℕ) : Digraph ℕ+ where Adj i j := IsCommaChild b i.val j.val
theorem commaChildGraph_def (b : ℕ) :
    commaChildGraph b = ⟨fun i j ↦ IsCommaChild b i.val j.val⟩ := rfl
@[simp, grind =] theorem commaChildGraph_adj (b : ℕ) (i j : ℕ+) :
    (commaChildGraph b).Adj i j ↔ IsCommaChild b i.val j.val := Iff.rfl
/-- Computable decidability of adjacency in `commaChildGraph b`. -/
instance instDecidableRelCommaChildGraphAdj (b : ℕ) :
    DecidableRel (commaChildGraph b).Adj :=
  fun i j ↦ instDecidableIsCommaChild b i.val j.val

/-- The successor graph $G_s$ is a spanning subdigraph of the child graph $G_c$. -/
theorem commaSuccessorGraph_le_commaChildGraph (b : ℕ) :
    commaSuccessorGraph b ≤ commaChildGraph b := fun _ _ h ↦ h.isCommaChild
/-- Every directed arc `(i, j)` in `commaChildGraph b` satisfies `i < j`. -/
theorem lt_of_commaChildGraph_adj {b : ℕ} {i j : ℕ+} (h : (commaChildGraph b).Adj i j) : i < j :=
  lt_of_isCommaChild (two_le_of_isCommaChild h) h
/-- Every directed arc `(i, j)` in `commaSuccessorGraph b` satisfies `i < j`. -/
theorem lt_of_commaSuccessorGraph_adj {b : ℕ} {i j : ℕ+} (h : (commaSuccessorGraph b).Adj i j) :
    i < j := lt_of_commaChildGraph_adj (commaSuccessorGraph_le_commaChildGraph b h)
private lemma lt_of_transGen_commaChildGraph {b : ℕ} {i j : ℕ+}
    (h : Relation.TransGen (commaChildGraph b).Adj i j) : i < j := by
  induction h with
  | single hxy => exact lt_of_commaChildGraph_adj hxy
  | tail _ hxy ih => exact ih.trans (lt_of_commaChildGraph_adj hxy)
/-- The child digraph `commaChildGraph b` is directed acyclic. -/
theorem isAcyclic_commaChildGraph (b : ℕ) : (commaChildGraph b).IsAcyclic :=
  fun v hv ↦ lt_irrefl v (lt_of_transGen_commaChildGraph hv)
/-- The child digraph `commaChildGraph b` is an out-forest. -/
theorem isOutForest_commaChildGraph (b : ℕ) : (commaChildGraph b).IsOutForest :=
  ⟨isAcyclic_commaChildGraph b, fun _ _ _ h₁ h₂ ↦
    Subtype.ext (isCommaChild_left_unique (two_le_of_isCommaChild h₁) h₁ h₂)⟩
/-- The successor digraph `commaSuccessorGraph b` is an out-forest. -/
theorem isOutForest_commaSuccessorGraph (b : ℕ) : (commaSuccessorGraph b).IsOutForest :=
  (isOutForest_commaChildGraph b).anti (commaSuccessorGraph_le_commaChildGraph b)
/-- The successor digraph `commaSuccessorGraph b` is directed acyclic. -/
theorem isAcyclic_commaSuccessorGraph (b : ℕ) : (commaSuccessorGraph b).IsAcyclic :=
  (isOutForest_commaSuccessorGraph b).isAcyclic

/-- Computable `Finset ℕ+` of out-neighbors of `i` in `commaChildGraph b`. -/
def commaChildOutFinset (b : ℕ) (i : ℕ+) : Finset ℕ+ :=
  ((commaChildren b i.val).subtype (fun m ↦ 0 < m)).map
    ⟨fun x ↦ ⟨x.1, x.2⟩, fun _ _ h ↦ Subtype.ext (congrArg PNat.val h)⟩
@[simp, grind =] theorem mem_commaChildOutFinset_iff {b : ℕ} {i j : ℕ+} :
    j ∈ commaChildOutFinset b i ↔ (commaChildGraph b).Adj i j := by
  simp only [commaChildOutFinset, Finset.mem_map, Finset.mem_subtype, commaChildGraph_adj]
  refine ⟨?_, fun hj ↦ ⟨⟨j.val, j.pos⟩, mem_commaChildren_iff.mpr hj, Subtype.ext rfl⟩⟩
  rintro ⟨⟨m, hm⟩, hmem, rfl⟩; exact mem_commaChildren_iff.mp hmem
/-- The coercion of `commaChildOutFinset b i` is `(commaChildGraph b).outNeighborSet i`. -/
theorem coe_commaChildOutFinset (b : ℕ) (i : ℕ+) :
    (commaChildOutFinset b i : Set ℕ+) = (commaChildGraph b).outNeighborSet i := by ext j; simp
/-- Every vertex `i : ℕ+` has a finite out-neighborhood in `commaChildGraph b`. -/
theorem finite_outNeighborSet_commaChildGraph (b : ℕ) (i : ℕ+) :
    ((commaChildGraph b).outNeighborSet i).Finite := by
  rw [← coe_commaChildOutFinset]; exact Finset.finite_toSet _
/-- Every vertex `i : ℕ+` has a finite out-neighborhood in `commaSuccessorGraph b`. -/
theorem finite_outNeighborSet_commaSuccessorGraph (b : ℕ) (i : ℕ+) :
    ((commaSuccessorGraph b).outNeighborSet i).Finite :=
  (finite_outNeighborSet_commaChildGraph b i).subset
    fun _ hw ↦ commaSuccessorGraph_le_commaChildGraph b hw
/-- Every vertex `i : ℕ+` has a finite in-neighborhood in `commaChildGraph b`. -/
theorem finite_inNeighborSet_commaChildGraph (b : ℕ) (i : ℕ+) :
    ((commaChildGraph b).inNeighborSet i).Finite :=
  ((isOutForest_commaChildGraph b).inNeighborSet_subsingleton i).finite
/-- Every vertex `i : ℕ+` has a finite in-neighborhood in `commaSuccessorGraph b`. -/
theorem finite_inNeighborSet_commaSuccessorGraph (b : ℕ) (i : ℕ+) :
    ((commaSuccessorGraph b).inNeighborSet i).Finite :=
  ((isOutForest_commaSuccessorGraph b).inNeighborSet_subsingleton i).finite
/-- Local finiteness of the underlying undirected simple graph of `commaChildGraph b`. -/
noncomputable instance instLocallyFiniteCommaChildGraph (b : ℕ) :
    (commaChildGraph b).toSimpleGraphInclusive.LocallyFinite := fun v ↦
  have hsub : {w : ℕ+ | (commaChildGraph b).toSimpleGraphInclusive.Adj v w} ⊆
      (commaChildGraph b).outNeighborSet v ∪ (commaChildGraph b).inNeighborSet v := fun _ hw ↦ hw.2
  (((finite_outNeighborSet_commaChildGraph b v).union
    (finite_inNeighborSet_commaChildGraph b v)).subset hsub).fintype
/-- Local finiteness of the underlying undirected simple graph of `commaSuccessorGraph b`. -/
noncomputable instance instLocallyFiniteCommaSuccessorGraph (b : ℕ) :
    (commaSuccessorGraph b).toSimpleGraphInclusive.LocallyFinite := fun v ↦
  have hsub : {w : ℕ+ | (commaSuccessorGraph b).toSimpleGraphInclusive.Adj v w} ⊆
      (commaSuccessorGraph b).outNeighborSet v ∪ (commaSuccessorGraph b).inNeighborSet v :=
    fun _ hw ↦ hw.2
  (((finite_outNeighborSet_commaSuccessorGraph b v).union
    (finite_inNeighborSet_commaSuccessorGraph b v)).subset hsub).fintype

/-- The out-degree `((commaChildGraph b).outNeighborSet i).ncard` equals
`(commaChildren b i.val).card`. -/
theorem ncard_outNeighborSet_commaChildGraph (b : ℕ) (i : ℕ+) :
    ((commaChildGraph b).outNeighborSet i).ncard = (commaChildren b i.val).card := by
  have himg :
      PNat.val '' (commaChildGraph b).outNeighborSet i = (commaChildren b i.val : Set ℕ) := by
    ext m
    simp only [Set.mem_image, mem_outNeighborSet_iff, commaChildGraph_adj, Finset.mem_coe,
      mem_commaChildren_iff]
    exact ⟨fun ⟨j, hj, hjm⟩ ↦ hjm ▸ hj, fun hm ↦ ⟨⟨m, hm.2.1⟩, hm, rfl⟩⟩
  rw [← Set.ncard_image_of_injective _ PNat.coe_injective, himg, Set.ncard_coe_finset]
/-- Every node in `commaChildGraph b` has out-degree at most `2`. -/
theorem ncard_outNeighborSet_commaChildGraph_le_two (b : ℕ) (i : ℕ+) :
    ((commaChildGraph b).outNeighborSet i).ncard ≤ 2 := by
  rw [ncard_outNeighborSet_commaChildGraph]
  rcases lt_or_ge b 2 with hb | hb
  · simp [commaChildren_of_lt_two hb]
  · exact card_commaChildren_le_two hb i.pos
/-- Every node in `commaChildGraph b` has in-degree at most `1`. -/
theorem ncard_inNeighborSet_commaChildGraph_le_one (b : ℕ) (i : ℕ+) :
    ((commaChildGraph b).inNeighborSet i).ncard ≤ 1 :=
  (Set.ncard_le_one_iff (finite_inNeighborSet_commaChildGraph b i)).mpr fun h₁ h₂ ↦
    (isOutForest_commaChildGraph b).eq_of_adj_right h₁ h₂
/-- Every node in `commaSuccessorGraph b` has out-degree at most `1`. -/
theorem ncard_outNeighborSet_commaSuccessorGraph_le_one (b : ℕ) (i : ℕ+) :
    ((commaSuccessorGraph b).outNeighborSet i).ncard ≤ 1 :=
  (Set.ncard_le_one_iff (finite_outNeighborSet_commaSuccessorGraph b i)).mpr fun h₁ h₂ ↦
    Subtype.ext (isCommaSuccessor_unique h₁ h₂)
/-- Every node in `commaSuccessorGraph b` has in-degree at most `1`. -/
theorem ncard_inNeighborSet_commaSuccessorGraph_le_one (b : ℕ) (i : ℕ+) :
    ((commaSuccessorGraph b).inNeighborSet i).ncard ≤ 1 :=
  (Set.ncard_le_one_iff (finite_inNeighborSet_commaSuccessorGraph b i)).mpr fun h₁ h₂ ↦
    (isOutForest_commaSuccessorGraph b).eq_of_adj_right h₁ h₂
/-- `commaSuccessorGraph b` and `commaChildGraph b` have the exact same sinks (landmines). -/
theorem leafSet_commaSuccessorGraph_eq_leafSet_commaChildGraph (b : ℕ) :
    (commaSuccessorGraph b).leafSet = (commaChildGraph b).leafSet := by
  ext i; simp only [mem_leafSet_iff, isSink_iff, commaSuccessorGraph_adj, commaChildGraph_adj]
  refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ h j hj.isCommaChild⟩
  obtain ⟨m, hm⟩ := exists_isCommaSuccessor_iff_exists_isCommaChild.mpr ⟨j.val, hj⟩
  exact h ⟨m, hm.isCommaChild.2.1⟩ hm

/-- **Open Conjecture** (Angelini–Branicky–Resta–Sloane–Wilson, 2024, `arXiv:2401.14346`):
for every base `b ≥ 3`, the comma-successor directed graph `commaSuccessorGraph b` contains no
infinite directed path. -/
def NoInfiniteCommaSuccessorPathConjecture : Prop :=
  ∀ b ≥ 3, ¬ ∃ f : ℕ → ℕ+, ∀ n, (commaSuccessorGraph b).Adj (f n) (f (n + 1))
theorem noInfiniteCommaSuccessorPathConjecture_def :
    NoInfiniteCommaSuccessorPathConjecture =
      (∀ b ≥ 3, ¬ ∃ f : ℕ → ℕ+, ∀ n, (commaSuccessorGraph b).Adj (f n) (f (n + 1))) := rfl
@[simp, grind =] theorem noInfiniteCommaSuccessorPathConjecture_iff :
    NoInfiniteCommaSuccessorPathConjecture ↔
      ∀ b ≥ 3, ¬ ∃ f : ℕ → ℕ+, ∀ n, (commaSuccessorGraph b).Adj (f n) (f (n + 1)) := Iff.rfl
/-- For any base `b`, `commaSuccessorGraph b` contains no infinite directed path if and only if
every comma sequence `commaSeq? b s` (`s ≥ 1`) eventually terminates. -/
theorem not_exists_infinitePath_commaSuccessorGraph_iff (b : ℕ) :
    (¬ ∃ f : ℕ → ℕ+, ∀ n, (commaSuccessorGraph b).Adj (f n) (f (n + 1))) ↔
      ∀ s ≥ 1, ∃ n, commaSeq? b s n = none := by
  constructor
  · intro hno s hs
    by_contra hall; push Not at hall
    have hsome : ∀ n, ∃ x : ℕ+, commaSeq? b s n = some x.val := fun n ↦ by
      rcases h : commaSeq? b s n with _ | x
      · exact absurd h (hall n)
      · exact ⟨⟨x, one_le_of_commaSeq?_eq_some hs h⟩, rfl⟩
    choose f hf using hsome
    refine hno ⟨f, fun n ↦ commaSuccessor?_eq_some_iff.mp ?_⟩
    have hn1 := hf (n + 1); rw [commaSeq?_succ, hf n] at hn1; simpa using hn1
  · rintro hterm ⟨f, hf⟩
    have hseq : ∀ n, commaSeq? b (f 0).val n = some (f n).val := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [commaSeq?_succ, ih]; simpa using commaSuccessor?_eq_some_iff.mpr (hf n)
    obtain ⟨n, hn⟩ := hterm (f 0).val (f 0).pos
    rw [hseq n] at hn; simp at hn

end Papers.arxiv_2401_14346
