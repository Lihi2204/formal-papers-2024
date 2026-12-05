module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ling Long, Yifan Yang, "Hodge numbers of
   hypergeometric data", arXiv:2404.02834v1, https://arxiv.org/abs/2404.02834v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Rat.Floor
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Multiset.Bind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zig-Zag Combinatorics for Hypergeometric Data

This module formalizes the foundational combinatorial zig-zag construction for rational
hypergeometric data attached to balanced tuples $(p_1, \dots, p_r)$ and $(q_1, \dots, q_s)$ with
$\sum_{i=1}^r p_i = \sum_{j=1}^s q_j = L$:

1. **Hypergeometric multisets $\alpha, \beta$**: `unitFractions`, `alphaMultiset`, `betaMultiset`,
   cardinality $L$, membership in $(0, 1]$, multiplicity formulas (`count_betaMultiset_of_Ioc`,
   `count_alphaMultiset_of_Ioc`), and floor/ceiling prefix counts.
2. **Tagged combined sorted list $\mu$**: `DatumKind` (`.beta < .alpha`), `DatumItem`,
   `taggedMultiset`, `zigZagList`, `combinedList`, and `muVal`.
3. **Zig-zag height function $\Phi$ and Hodge-Tate multiset $HT(HD)$**: `zigZagHeight`,
   `zigZagBetaHeights`, `zigZagAlphaStartHeights`, `zigZagHodgeMultiset`, `zigZagHodgeCount`,
   and closed-walk duality (`zigZagAlphaStartHeights_toMultiset_eq_zigZagBetaHeights`).

## Main declarations

* `Papers.«arxiv-2404.02834».unitFractions`, `alphaMultiset`, `betaMultiset`
* `Papers.«arxiv-2404.02834».count_betaMultiset_of_Ioc`,
  `Papers.«arxiv-2404.02834».count_betaMultiset_eq_filter_exists_int`
* `Papers.«arxiv-2404.02834».DatumKind`, `DatumItem`, `taggedMultiset`, `zigZagList`,
  `combinedList`, `muVal`
* `Papers.«arxiv-2404.02834».zigZagHeight`, `zigZagBetaHeights`, `zigZagAlphaStartHeights`,
  `zigZagHodgeMultiset`, `zigZagHodgeCount`
* `Papers.«arxiv-2404.02834».zigZagAlphaStartHeights_toMultiset_eq_zigZagBetaHeights`,
  `Papers.«arxiv-2404.02834».zigZagHodgeMultiset_eq_alphaStartHeights`

## Source correspondence

Formalized from `Hodge-arxiv.tex` (`arXiv:2404.02834`):
* `eq:HD-G` (interpreting the minor index typo `\{i/p_j\}_{j=1}^{p_i}` in `\alpha` as
  `\{i/p_j\}_{i=1}^{p_j}`): `unitFractions`, `alphaMultiset`, `betaMultiset`,
  `card_alphaMultiset`, `card_betaMultiset`.
* `eq:nb`: `count_betaMultiset_of_Ioc`, `count_betaMultiset_of_lt_one`, `count_betaMultiset_one`,
  `count_betaMultiset_of_mem`, `count_betaMultiset_eq_filter_exists_int`.
* `eq:mu`: `DatumKind`, `DatumItem`, `zigZagList`, `combinedList`, `muVal`,
  `combinedList_pairwise_le`, `combinedList_val_monotone`, `combinedList_tie_le`,
  `combinedList_getLast_val`.
* `eq:Phi`, `eq:HD-z`: `zigZagHeight`, `zigZagHeight_succ`, `zigZagHeight_eq_init_add_sum`,
  `zigZagHeight_end`, `zigZagBetaHeights`, `zigZagAlphaStartHeights`, `zigZagHodgeMultiset`,
  `zigZagHodgeCount`, `zigZagAlphaStartHeights_toMultiset_eq_zigZagBetaHeights`,
  `zigZagHodgeMultiset_eq_alphaStartHeights`.

-/

public section

namespace Papers.arxiv_2404_02834

open Finset

/-! ### 1. Hypergeometric multisets $\alpha$ and $\beta$ -/

/-- The multiset of unit-denominator fractions `{1/n, 2/n, ..., n/n}` in `ℚ`. -/
def unitFractions (n : ℕ) : Multiset ℚ :=
  (Finset.Icc 1 n).val.map fun k : ℕ ↦ (k : ℚ) / (n : ℚ)

/-- Definitional unfolding of `unitFractions`. -/
theorem unitFractions_def (n : ℕ) :
    unitFractions n = (Finset.Icc 1 n).val.map fun k : ℕ ↦ (k : ℚ) / (n : ℚ) := by rfl

@[simp] theorem unitFractions_zero : unitFractions 0 = 0 := by simp [unitFractions]
@[simp] theorem card_unitFractions (n : ℕ) : (unitFractions n).card = n := by simp [unitFractions]

@[simp]
theorem mem_unitFractions {n : ℕ} {x : ℚ} :
    x ∈ unitFractions n ↔ ∃ k, 1 ≤ k ∧ k ≤ n ∧ (k : ℚ) / (n : ℚ) = x := by
  simp [unitFractions, and_assoc]

theorem pos_of_mem_unitFractions {n : ℕ} {x : ℚ} (hx : x ∈ unitFractions n) : 0 < x := by
  rcases mem_unitFractions.1 hx with ⟨k, hk1, hkn, rfl⟩
  exact div_pos (by exact_mod_cast hk1)
    (by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (hk1.trans hkn))

theorem le_one_of_mem_unitFractions {n : ℕ} {x : ℚ} (hx : x ∈ unitFractions n) : x ≤ 1 := by
  rcases mem_unitFractions.1 hx with ⟨k, hk1, hkn, rfl⟩
  exact (div_le_one (by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (hk1.trans hkn))).2
    (by exact_mod_cast hkn)

theorem mem_Ioc_of_mem_unitFractions {n : ℕ} {x : ℚ} (hx : x ∈ unitFractions n) :
    x ∈ Set.Ioc (0 : ℚ) 1 :=
  ⟨pos_of_mem_unitFractions hx, le_one_of_mem_unitFractions hx⟩

theorem one_mem_unitFractions_iff {n : ℕ} : (1 : ℚ) ∈ unitFractions n ↔ 0 < n := by
  refine ⟨fun hx ↦ ?_, fun hn ↦ ?_⟩
  · rcases mem_unitFractions.1 hx with ⟨k, hk1, hkn, _⟩
    exact lt_of_lt_of_le Nat.zero_lt_one (hk1.trans hkn)
  · exact mem_unitFractions.2 ⟨n, hn, le_rfl, div_self (by exact_mod_cast hn.ne')⟩

theorem nodup_unitFractions (n : ℕ) : (unitFractions n).Nodup := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · refine Multiset.Nodup.map_on (fun k₁ _ k₂ _ h ↦ ?_) (Finset.Icc 1 n).nodup
    exact_mod_cast (div_left_inj₀ (by exact_mod_cast hn.ne' : (n : ℚ) ≠ 0)).1 h

theorem count_unitFractions_eq_ite {n : ℕ} (x : ℚ) :
    (unitFractions n).count x = if x ∈ unitFractions n then 1 else 0 := by
  classical
  split_ifs with hx
  · exact Multiset.count_eq_one_of_mem (nodup_unitFractions n) hx
  · exact Multiset.count_eq_zero.2 hx

theorem mem_unitFractions_iff_exists_int {n : ℕ} (hn : 0 < n) {x : ℚ}
    (hx0 : 0 < x) (hx1 : x ≤ 1) : x ∈ unitFractions n ↔ ∃ m : ℤ, x * (n : ℚ) = m := by
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnpos : (0 : ℚ) < n := by exact_mod_cast hn
  constructor
  · rintro hx; rcases mem_unitFractions.1 hx with ⟨k, _, _, rfl⟩
    refine ⟨k, ?_⟩; rw [div_mul_cancel₀ _ hn0]; norm_cast
  · rintro ⟨m, hm⟩
    have hm_pos : 0 < m := by exact_mod_cast (hm ▸ mul_pos hx0 hnpos : (0 : ℚ) < m)
    have hm_le : m ≤ (n : ℤ) := by
      exact_mod_cast (hm ▸ mul_le_of_le_one_left hnpos.le hx1 : (m : ℚ) ≤ n)
    refine mem_unitFractions.2 ⟨m.toNat, by omega, by omega, ?_⟩
    have hcoe : ((m.toNat : ℕ) : ℚ) = (m : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hm_pos.le
    rw [hcoe, ← hm, mul_div_cancel_right₀ _ hn0]

theorem mem_unitFractions_iff_eq_floor {n : ℕ} (hn : 0 < n) {x : ℚ}
    (hx0 : 0 < x) (hx1 : x ≤ 1) : x ∈ unitFractions n ↔ x * (n : ℚ) = (⌊x * (n : ℚ)⌋ : ℚ) := by
  rw [mem_unitFractions_iff_exists_int hn hx0 hx1]
  exact ⟨fun ⟨m, hm⟩ ↦ by rw [hm, Int.floor_intCast], fun h ↦ ⟨⌊x * (n : ℚ)⌋, h⟩⟩

/-- Numerator multiset `α` associated to `p : Fin r → ℕ`. -/
def alphaMultiset {r : ℕ} (p : Fin r → ℕ) : Multiset ℚ := ∑ i : Fin r, unitFractions (p i)

/-- Denominator multiset `β` associated to `q : Fin s → ℕ`. -/
def betaMultiset {s : ℕ} (q : Fin s → ℕ) : Multiset ℚ := ∑ j : Fin s, unitFractions (q j)

/-- Definitional unfolding of `alphaMultiset`. -/
theorem alphaMultiset_def {r : ℕ} (p : Fin r → ℕ) :
    alphaMultiset p = ∑ i : Fin r, unitFractions (p i) := by rfl

/-- Definitional unfolding of `betaMultiset`. -/
theorem betaMultiset_def {s : ℕ} (q : Fin s → ℕ) :
    betaMultiset q = ∑ j : Fin s, unitFractions (q j) := by rfl

private theorem fin_sum_eq_bind {α : Type*} {r : ℕ} (f : Fin r → Multiset α) :
    ∑ i : Fin r, f i = (Finset.univ : Finset (Fin r)).val.bind f := by
  classical
  change (Finset.univ : Finset (Fin r)).sum f = _
  induction (Finset.univ : Finset (Fin r)) using Finset.induction with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, Multiset.ndinsert_of_notMem hi, ih]

private theorem card_fin_sum {α : Type*} {r : ℕ} (f : Fin r → Multiset α) :
    (∑ i : Fin r, f i).card = ∑ i : Fin r, (f i).card := by
  classical
  change ((Finset.univ : Finset (Fin r)).sum f).card = (Finset.univ : Finset (Fin r)).sum _
  induction (Finset.univ : Finset (Fin r)) using Finset.induction with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private theorem count_fin_sum {α : Type*} [DecidableEq α] {r : ℕ} (f : Fin r → Multiset α)
    (x : α) : (∑ i : Fin r, f i).count x = ∑ i : Fin r, (f i).count x := by
  rw [fin_sum_eq_bind, Multiset.count_bind]; rfl

private theorem filter_fin_sum {α : Type*} {r : ℕ} (f : Fin r → Multiset α)
    (P : α → Prop) [DecidablePred P] :
    (∑ i : Fin r, f i).filter P = ∑ i : Fin r, (f i).filter P := by
  classical
  change ((Finset.univ : Finset (Fin r)).sum f).filter P = (Finset.univ : Finset (Fin r)).sum _
  induction (Finset.univ : Finset (Fin r)) using Finset.induction with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, Multiset.filter_add, ih]

@[simp] theorem card_alphaMultiset {r : ℕ} (p : Fin r → ℕ) :
    (alphaMultiset p).card = ∑ i : Fin r, p i := by rw [alphaMultiset, card_fin_sum]; simp

@[simp] theorem card_betaMultiset {s : ℕ} (q : Fin s → ℕ) :
    (betaMultiset q).card = ∑ j : Fin s, q j := by rw [betaMultiset, card_fin_sum]; simp

/-- Cardinality of a filtered `alphaMultiset p` decomposes as a sum over `i : Fin r`. -/
theorem card_alphaMultiset_filter {r : ℕ} (p : Fin r → ℕ) (P : ℚ → Prop) [DecidablePred P] :
    ((alphaMultiset p).filter P).card = ∑ i : Fin r, ((unitFractions (p i)).filter P).card := by
  rw [alphaMultiset, filter_fin_sum, card_fin_sum]

/-- Cardinality of a filtered `betaMultiset q` decomposes as a sum over `j : Fin s`. -/
theorem card_betaMultiset_filter {s : ℕ} (q : Fin s → ℕ) (P : ℚ → Prop) [DecidablePred P] :
    ((betaMultiset q).filter P).card = ∑ j : Fin s, ((unitFractions (q j)).filter P).card := by
  rw [betaMultiset, filter_fin_sum, card_fin_sum]

@[simp] theorem mem_alphaMultiset {r : ℕ} {p : Fin r → ℕ} {x : ℚ} :
    x ∈ alphaMultiset p ↔ ∃ i : Fin r, x ∈ unitFractions (p i) := by
  simp [alphaMultiset, fin_sum_eq_bind]

@[simp] theorem mem_betaMultiset {s : ℕ} {q : Fin s → ℕ} {x : ℚ} :
    x ∈ betaMultiset q ↔ ∃ j : Fin s, x ∈ unitFractions (q j) := by
  simp [betaMultiset, fin_sum_eq_bind]

theorem mem_Ioc_of_mem_alphaMultiset {r : ℕ} {p : Fin r → ℕ} {x : ℚ}
    (hx : x ∈ alphaMultiset p) : x ∈ Set.Ioc (0 : ℚ) 1 :=
  let ⟨_, hi⟩ := mem_alphaMultiset.1 hx; mem_Ioc_of_mem_unitFractions hi

theorem mem_Ioc_of_mem_betaMultiset {s : ℕ} {q : Fin s → ℕ} {x : ℚ}
    (hx : x ∈ betaMultiset q) : x ∈ Set.Ioc (0 : ℚ) 1 :=
  let ⟨_, hj⟩ := mem_betaMultiset.1 hx; mem_Ioc_of_mem_unitFractions hj

private theorem count_sum_unitFractions_of_Ioc {k : ℕ} {f : Fin k → ℕ} (hf : ∀ i, 0 < f i)
    {x : ℚ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (∑ i : Fin k, unitFractions (f i)).count x =
      (Finset.univ.filter fun i : Fin k ↦ x * (f i : ℚ) = (⌊x * (f i : ℚ)⌋ : ℚ)).card := by
  rw [count_fin_sum, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [count_unitFractions_eq_ite]; simp_rw [mem_unitFractions_iff_eq_floor (hf i) hx0 hx1]

private theorem count_sum_unitFractions_one {k : ℕ} {f : Fin k → ℕ} (hf : ∀ i, 0 < f i) :
    (∑ i : Fin k, unitFractions (f i)).count 1 = k := by
  rw [count_sum_unitFractions_of_Ioc hf zero_lt_one le_rfl]
  have hfilt : (Finset.univ.filter fun i : Fin k ↦
      (1 : ℚ) * (f i : ℚ) = (⌊(1 : ℚ) * (f i : ℚ)⌋ : ℚ)) = Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, one_mul, iff_true]
    exact_mod_cast (Int.floor_natCast (f i)).symm
  rw [hfilt, Finset.card_univ, Fintype.card_fin]

/-- Multiplicity formula for `b ∈ (0, 1]` in `betaMultiset q`. -/
theorem count_betaMultiset_of_Ioc {s : ℕ} {q : Fin s → ℕ} (hq : ∀ j, 0 < q j)
    {b : ℚ} (hb0 : 0 < b) (hb1 : b ≤ 1) :
    (betaMultiset q).count b =
      (Finset.univ.filter fun k : Fin s ↦ b * (q k : ℚ) = (⌊b * (q k : ℚ)⌋ : ℚ)).card := by
  exact count_sum_unitFractions_of_Ioc hq hb0 hb1

/-- Multiplicity formula for `b ∈ (0, 1)` in `betaMultiset q`. -/
theorem count_betaMultiset_of_lt_one {s : ℕ} {q : Fin s → ℕ} (hq : ∀ j, 0 < q j)
    {b : ℚ} (hb0 : 0 < b) (hb1 : b < 1) :
    (betaMultiset q).count b =
      (Finset.univ.filter fun k : Fin s ↦ b * (q k : ℚ) = (⌊b * (q k : ℚ)⌋ : ℚ)).card :=
  count_betaMultiset_of_Ioc hq hb0 hb1.le

/-- Multiplicity formula for `b ∈ (0, 1]` in `betaMultiset q` using integer existence. -/
theorem count_betaMultiset_eq_filter_exists_int {s : ℕ} {q : Fin s → ℕ} (hq : ∀ j, 0 < q j)
    {b : ℚ} (hb0 : 0 < b) (hb1 : b ≤ 1)
    [DecidablePred fun k : Fin s ↦ ∃ m : ℤ, b * (q k : ℚ) = m] :
    (betaMultiset q).count b =
      (Finset.univ.filter fun k : Fin s ↦ ∃ m : ℤ, b * (q k : ℚ) = m).card := by
  rw [count_betaMultiset_of_Ioc hq hb0 hb1]
  refine congrArg Finset.card (Finset.filter_congr fun k _ ↦ ?_)
  exact ⟨fun h ↦ ⟨⌊b * (q k : ℚ)⌋, h⟩, fun ⟨m, hm⟩ ↦ by rw [hm, Int.floor_intCast]⟩

/-- Multiplicity formula for any `b ∈ betaMultiset q`. -/
theorem count_betaMultiset_of_mem {s : ℕ} {q : Fin s → ℕ} (hq : ∀ j, 0 < q j)
    {b : ℚ} (hb : b ∈ betaMultiset q) :
    (betaMultiset q).count b =
      (Finset.univ.filter fun k : Fin s ↦ b * (q k : ℚ) = (⌊b * (q k : ℚ)⌋ : ℚ)).card :=
  let h := mem_Ioc_of_mem_betaMultiset hb; count_betaMultiset_of_Ioc hq h.1 h.2

@[simp] theorem count_betaMultiset_one {s : ℕ} {q : Fin s → ℕ} (hq : ∀ j, 0 < q j) :
    (betaMultiset q).count 1 = s := by exact count_sum_unitFractions_one hq

/-- Multiplicity formula for `a ∈ (0, 1]` in `alphaMultiset p`. -/
theorem count_alphaMultiset_of_Ioc {r : ℕ} {p : Fin r → ℕ} (hp : ∀ i, 0 < p i)
    {a : ℚ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    (alphaMultiset p).count a =
      (Finset.univ.filter fun i : Fin r ↦ a * (p i : ℚ) = (⌊a * (p i : ℚ)⌋ : ℚ)).card := by
  exact count_sum_unitFractions_of_Ioc hp ha0 ha1

@[simp] theorem count_alphaMultiset_one {r : ℕ} {p : Fin r → ℕ} (hp : ∀ i, 0 < p i) :
    (alphaMultiset p).count 1 = r := by exact count_sum_unitFractions_one hp

/-- Count of entries strictly below `t ∈ (0, 1]` in `unitFractions n`. -/
theorem count_filter_lt_unitFractions (n : ℕ) (hn : 0 < n) {t : ℚ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (((unitFractions n).filter (· < t)).card : ℤ) = -⌊-(n : ℚ) * t⌋ - 1 := by
  have hnpos : (0 : ℚ) < n := by exact_mod_cast hn
  have hfilt : ((unitFractions n).filter (· < t)).card =
      ((Finset.Icc 1 n).filter fun k : ℕ ↦ (k : ℚ) / n < t).card := by
    rw [unitFractions, Multiset.filter_map, Multiset.card_map]; rfl
  set N : ℤ := ⌈(n : ℚ) * t⌉
  have hN1 : 1 ≤ N := Int.lt_ceil.2 (by exact_mod_cast mul_pos hnpos ht0)
  have hNn : N ≤ n := Int.ceil_le.2 (by simpa using mul_le_of_le_one_right hnpos.le ht1)
  have hset : (Finset.Icc 1 n).filter (fun k : ℕ ↦ (k : ℚ) / n < t) = Finset.Ico 1 N.toNat := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]; constructor
    · rintro ⟨⟨hk1, _⟩, hkt⟩
      have hk_int : (k : ℤ) < N := Int.lt_ceil.2 (by
        rw [Int.cast_natCast, mul_comm]; exact (div_lt_iff₀ hnpos).1 hkt)
      exact ⟨hk1, by omega⟩
    · rintro ⟨hk1, hkN⟩
      have hlt : ((k : ℤ) : ℚ) < (n : ℚ) * t := Int.lt_ceil.1 (by omega : (k : ℤ) < N)
      rw [Int.cast_natCast, mul_comm] at hlt
      exact ⟨⟨hk1, by omega⟩, (div_lt_iff₀ hnpos).2 hlt⟩
  have hceil : N = -⌊-(n : ℚ) * t⌋ := Int.ceil_eq_iff.2
    ⟨by have := Int.lt_floor_add_one (-(n : ℚ) * t); push_cast; linarith,
     by have := Int.floor_le (-(n : ℚ) * t); push_cast; linarith⟩
  rw [hfilt, hset, Nat.card_Ico]; omega

/-- Count of entries at most `t ∈ (0, 1]` in `unitFractions n`. -/
theorem count_filter_le_unitFractions (n : ℕ) (hn : 0 < n) {t : ℚ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (((unitFractions n).filter (· ≤ t)).card : ℤ) = ⌊(n : ℚ) * t⌋ := by
  have hnpos : (0 : ℚ) < n := by exact_mod_cast hn
  have hfilt : ((unitFractions n).filter (· ≤ t)).card =
      ((Finset.Icc 1 n).filter fun k : ℕ ↦ (k : ℚ) / n ≤ t).card := by
    rw [unitFractions, Multiset.filter_map, Multiset.card_map]; rfl
  set M : ℤ := ⌊(n : ℚ) * t⌋
  have hM0 : 0 ≤ M := Int.floor_nonneg.2 (mul_nonneg hnpos.le ht0.le)
  have hMn : M ≤ n := by
    exact_mod_cast (Int.floor_le _).trans (mul_le_of_le_one_right hnpos.le ht1)
  have hset : (Finset.Icc 1 n).filter (fun k : ℕ ↦ (k : ℚ) / n ≤ t) = Finset.Icc 1 M.toNat := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; constructor
    · rintro ⟨⟨hk1, _⟩, hkt⟩
      have hk_int : (k : ℤ) ≤ M := Int.le_floor.2 (by
        rw [Int.cast_natCast, mul_comm]; exact (div_le_iff₀ hnpos).1 hkt)
      exact ⟨hk1, by omega⟩
    · rintro ⟨hk1, hkM⟩
      have hle : ((k : ℤ) : ℚ) ≤ (n : ℚ) * t := Int.le_floor.1 (by omega : (k : ℤ) ≤ M)
      rw [Int.cast_natCast, mul_comm] at hle
      exact ⟨⟨hk1, by omega⟩, (div_le_iff₀ hnpos).2 hle⟩
  rw [hfilt, hset, Nat.card_Icc]; omega

/-! ### 2. Tagged combined sorted list $\mu$ -/

/-- Tag distinguishing denominator entries (`β`, first on ties) from numerator entries (`α`). -/
inductive DatumKind : Type
  | beta
  | alpha
  deriving DecidableEq, Repr

/-- Boolean encoding of `DatumKind` placing `.beta` (`false`) before `.alpha` (`true`). -/
@[expose] def DatumKind.toBool : DatumKind → Bool
  | .beta => false
  | .alpha => true

/-- Definitional unfolding of `DatumKind.toBool`. -/
theorem DatumKind.toBool_def (k : DatumKind) :
    k.toBool = match k with | .beta => false | .alpha => true := rfl

@[simp] theorem DatumKind.toBool_beta : DatumKind.beta.toBool = false := rfl
@[simp] theorem DatumKind.toBool_alpha : DatumKind.alpha.toBool = true := rfl

/-- Linear order on `DatumKind` with `.beta < .alpha`. -/
instance instLinearOrderDatumKind : LinearOrder DatumKind where
  le a b := a.toBool ≤ b.toBool
  lt a b := a.toBool < b.toBool
  le_refl a := le_refl a.toBool
  le_trans _ _ _ := le_trans
  le_antisymm a b h1 h2 := by revert h1 h2; cases a <;> cases b <;> decide
  le_total a b := le_total a.toBool b.toBool
  lt_iff_le_not_ge a b := by cases a <;> cases b <;> decide
  toDecidableLE a b := inferInstanceAs (Decidable (a.toBool ≤ b.toBool))
  toDecidableEq := inferInstance
  toDecidableLT a b := inferInstanceAs (Decidable (a.toBool < b.toBool))

theorem DatumKind.beta_lt_alpha : DatumKind.beta < DatumKind.alpha := rfl
@[simp] theorem DatumKind.beta_le (k : DatumKind) : DatumKind.beta ≤ k := by cases k <;> decide
@[simp] theorem DatumKind.le_alpha (k : DatumKind) : k ≤ DatumKind.alpha := by cases k <;> decide
@[simp] theorem DatumKind.not_alpha_lt_beta : ¬ DatumKind.alpha < DatumKind.beta := by decide
@[simp] theorem DatumKind.not_alpha_le_beta : ¬ DatumKind.alpha ≤ DatumKind.beta := by decide

/-- Signed step size in the zig-zag walk: `+1` for `.alpha` and `-1` for `.beta`. -/
@[expose] def DatumKind.step : DatumKind → ℤ
  | .alpha => 1
  | .beta => -1

/-- Definitional unfolding of `DatumKind.step`. -/
theorem DatumKind.step_def (k : DatumKind) :
    k.step = match k with | .alpha => 1 | .beta => -1 := rfl

@[simp] theorem DatumKind.step_alpha : DatumKind.alpha.step = 1 := rfl
@[simp] theorem DatumKind.step_beta : DatumKind.beta.step = -1 := rfl

/-- A tagged entry of the combined hypergeometric multiset, carrying `val : ℚ` and `kind`. -/
@[ext]
structure DatumItem : Type where
  /-- Rational value in `(0, 1]`. -/
  val : ℚ
  /-- Origin tag (`.beta` precedes `.alpha` when values coincide). -/
  kind : DatumKind
  deriving DecidableEq, Repr

/-- Lexicographic linear order on `DatumItem` by value, then `.beta < .alpha`. -/
instance instLinearOrderDatumItem : LinearOrder DatumItem where
  le a b := a.val < b.val ∨ (a.val = b.val ∧ a.kind ≤ b.kind)
  lt a b := a.val < b.val ∨ (a.val = b.val ∧ a.kind < b.kind)
  le_refl a := Or.inr ⟨rfl, le_rfl⟩
  le_trans a b c hab hbc := by
    rcases hab with h1 | ⟨e1, k1⟩ <;> rcases hbc with h2 | ⟨e2, k2⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1 ▸ h2)
    · exact Or.inr ⟨e1.trans e2, le_trans k1 k2⟩
  le_antisymm a b hab hba := by
    rcases hab with h1 | ⟨e1, k1⟩ <;> rcases hba with h2 | ⟨e2, k2⟩
    · exact absurd (h1.trans h2) (lt_irrefl _)
    · exact absurd h1 (not_lt_of_ge e2.le)
    · exact absurd h2 (not_lt_of_ge e1.le)
    · exact DatumItem.ext e1 (le_antisymm k1 k2)
  le_total a b := by
    rcases lt_trichotomy a.val b.val with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total a.kind b.kind with hk | hk
      · exact Or.inl (Or.inr ⟨h, hk⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hk⟩)
    · exact Or.inr (Or.inl h)
  lt_iff_le_not_ge a b := by
    constructor
    · rintro (h | ⟨hv, h⟩)
      · refine ⟨Or.inl h, fun hba ↦ ?_⟩
        rcases hba with h2 | ⟨h2, _⟩
        · exact absurd (h.trans h2) (lt_irrefl _)
        · exact absurd h (by rw [h2]; exact lt_irrefl _)
      · refine ⟨Or.inr ⟨hv, h.le⟩, fun hba ↦ ?_⟩
        rcases hba with h2 | ⟨_, h2⟩
        · exact absurd h2 (by rw [hv]; exact lt_irrefl _)
        · exact absurd h (not_lt_of_ge h2)
    · rintro ⟨hab, hnba⟩
      rcases hab with h | ⟨hv, hk⟩
      · exact Or.inl h
      · exact Or.inr ⟨hv, lt_of_le_not_ge hk fun h2 ↦ hnba (Or.inr ⟨hv.symm, h2⟩)⟩
  toDecidableLE a b :=
    inferInstanceAs (Decidable (a.val < b.val ∨ (a.val = b.val ∧ a.kind ≤ b.kind)))
  toDecidableEq := inferInstance
  toDecidableLT a b :=
    inferInstanceAs (Decidable (a.val < b.val ∨ (a.val = b.val ∧ a.kind < b.kind)))

theorem DatumItem.le_iff (a b : DatumItem) :
    a ≤ b ↔ a.val < b.val ∨ (a.val = b.val ∧ a.kind ≤ b.kind) := Iff.rfl

theorem DatumItem.lt_iff (a b : DatumItem) :
    a < b ↔ a.val < b.val ∨ (a.val = b.val ∧ a.kind < b.kind) := Iff.rfl

@[simp] theorem DatumItem.beta_lt_alpha (q : ℚ) : (⟨q, .beta⟩ : DatumItem) < ⟨q, .alpha⟩ :=
  Or.inr ⟨rfl, DatumKind.beta_lt_alpha⟩

@[simp] theorem DatumItem.beta_le_alpha (q : ℚ) : (⟨q, .beta⟩ : DatumItem) ≤ ⟨q, .alpha⟩ :=
  (DatumItem.beta_lt_alpha q).le

/-- Combined tagged multiset built from rational multisets `α` and `β`. -/
def taggedMultiset (α β : Multiset ℚ) : Multiset DatumItem :=
  (α.map fun a ↦ ⟨a, .alpha⟩) + (β.map fun b ↦ ⟨b, .beta⟩)

/-- Definitional unfolding of `taggedMultiset`. -/
theorem taggedMultiset_def (α β : Multiset ℚ) :
    taggedMultiset α β = (α.map fun a ↦ ⟨a, .alpha⟩) + (β.map fun b ↦ ⟨b, .beta⟩) := by rfl

@[simp] theorem card_taggedMultiset (α β : Multiset ℚ) :
    (taggedMultiset α β).card = α.card + β.card := by simp [taggedMultiset]

@[simp] theorem mem_taggedMultiset_iff {α β : Multiset ℚ} {x : DatumItem} :
    x ∈ taggedMultiset α β ↔
      (x.kind = .alpha ∧ x.val ∈ α) ∨ (x.kind = .beta ∧ x.val ∈ β) := by
  rcases x with ⟨v, k⟩; cases k <;> simp [taggedMultiset]

@[simp] theorem count_taggedMultiset_alpha (α β : Multiset ℚ) (q : ℚ) :
    (taggedMultiset α β).count ⟨q, .alpha⟩ = α.count q := by
  have hβ : (β.map fun b ↦ (⟨b, .beta⟩ : DatumItem)).count ⟨q, .alpha⟩ = 0 := by
    rw [Multiset.count_eq_zero, Multiset.mem_map]; rintro ⟨_, _, h⟩; cases h
  rw [taggedMultiset, Multiset.count_add, hβ, add_zero]
  exact Multiset.count_map_eq_count' _ _ (fun _ _ h ↦ by cases h; rfl) _

@[simp] theorem count_taggedMultiset_beta (α β : Multiset ℚ) (q : ℚ) :
    (taggedMultiset α β).count ⟨q, .beta⟩ = β.count q := by
  have hα : (α.map fun a ↦ (⟨a, .alpha⟩ : DatumItem)).count ⟨q, .beta⟩ = 0 := by
    rw [Multiset.count_eq_zero, Multiset.mem_map]; rintro ⟨_, _, h⟩; cases h
  rw [taggedMultiset, Multiset.count_add, hα, zero_add]
  exact Multiset.count_map_eq_count' _ _ (fun _ _ h ↦ by cases h; rfl) _

/-- Canonical sorted combined list of tagged entries from `α` and `β`. -/
def zigZagList (α β : Multiset ℚ) : List DatumItem := (taggedMultiset α β).sort (· ≤ ·)

/-- Definitional unfolding of `zigZagList`. -/
theorem zigZagList_def (α β : Multiset ℚ) :
    zigZagList α β = (taggedMultiset α β).sort (· ≤ ·) := by rfl

@[simp] theorem coe_zigZagList (α β : Multiset ℚ) :
    (zigZagList α β : Multiset DatumItem) = taggedMultiset α β := by simp [zigZagList]
@[simp] theorem length_zigZagList (α β : Multiset ℚ) :
    (zigZagList α β).length = α.card + β.card := by simp [zigZagList]
@[simp] theorem mem_zigZagList {α β : Multiset ℚ} {x : DatumItem} :
    x ∈ zigZagList α β ↔ x ∈ taggedMultiset α β := by simp [zigZagList]
theorem zigZagList_pairwise_le (α β : Multiset ℚ) :
    (zigZagList α β).Pairwise (· ≤ ·) := by simp [zigZagList]

/-- Count of entries of a given `DatumKind` satisfying a boolean predicate `P` in `zigZagList`. -/
theorem zigZagList_countP_kind_and (α β : Multiset ℚ) (k : DatumKind) (P : ℚ → Bool) :
    (zigZagList α β).countP (fun x ↦ x.kind == k && P x.val) =
      match k with
      | .alpha => (α.filter fun a ↦ P a = true).card
      | .beta => (β.filter fun b ↦ P b = true).card := by
  have hcoe : (zigZagList α β).countP (fun x ↦ x.kind == k && P x.val) =
      ((zigZagList α β : Multiset DatumItem).filter
        fun x ↦ (x.kind == k && P x.val) = true).card := by
    rw [Multiset.filter_coe, Multiset.coe_card, List.countP_eq_length_filter]
    congr 1
  rw [hcoe, coe_zigZagList, taggedMultiset, Multiset.filter_add]
  cases k
  · have hf1 : ((α.map fun a ↦ (⟨a, .alpha⟩ : DatumItem)).filter
        fun x ↦ (x.kind == .beta && P x.val) = true) = 0 :=
      Multiset.filter_eq_nil.2 fun x hx ↦ by rcases Multiset.mem_map.1 hx with ⟨_, _, rfl⟩; simp
    have hf2 : ((β.map fun b ↦ (⟨b, .beta⟩ : DatumItem)).filter
        fun x ↦ (x.kind == .beta && P x.val) = true) =
        (β.filter fun b ↦ P b = true).map fun b ↦ ⟨b, .beta⟩ := by
      simp [Multiset.filter_map]
    rw [hf1, hf2, zero_add, Multiset.card_map]
  · have hf1 : ((α.map fun a ↦ (⟨a, .alpha⟩ : DatumItem)).filter
        fun x ↦ (x.kind == .alpha && P x.val) = true) =
        (α.filter fun a ↦ P a = true).map fun a ↦ ⟨a, .alpha⟩ := by
      simp [Multiset.filter_map]
    have hf2 : ((β.map fun b ↦ (⟨b, .beta⟩ : DatumItem)).filter
        fun x ↦ (x.kind == .alpha && P x.val) = true) = 0 :=
      Multiset.filter_eq_nil.2 fun x hx ↦ by rcases Multiset.mem_map.1 hx with ⟨_, _, rfl⟩; simp
    rw [hf1, hf2, add_zero, Multiset.card_map]

theorem zigZagList_countP_alpha (α β : Multiset ℚ) :
    (zigZagList α β).countP (·.kind == .alpha) = α.card := by
  simpa using zigZagList_countP_kind_and α β .alpha (fun _ ↦ true)

theorem zigZagList_countP_beta (α β : Multiset ℚ) :
    (zigZagList α β).countP (·.kind == .beta) = β.card := by
  simpa using zigZagList_countP_kind_and α β .beta (fun _ ↦ true)

/-- Canonical sorted combined list `μ_1 ≤ μ_2 ≤ ... ≤ μ_{2L}` for `(p, q)`. -/
def combinedList {r s : ℕ} (p : Fin r → ℕ) (q : Fin s → ℕ) : List DatumItem :=
  zigZagList (alphaMultiset p) (betaMultiset q)

/-- Definitional unfolding of `combinedList`. -/
theorem combinedList_def {r s : ℕ} (p : Fin r → ℕ) (q : Fin s → ℕ) :
    combinedList p q = zigZagList (alphaMultiset p) (betaMultiset q) := by rfl

@[simp] theorem length_combinedList {r s : ℕ} (p : Fin r → ℕ) (q : Fin s → ℕ) :
    (combinedList p q).length = ∑ i : Fin r, p i + ∑ j : Fin s, q j := by simp [combinedList]

theorem length_combinedList_eq_two_mul {r s : ℕ} {p : Fin r → ℕ} {q : Fin s → ℕ}
    (h_sum : ∑ i : Fin r, p i = ∑ j : Fin s, q j) :
    (combinedList p q).length = 2 * ∑ i : Fin r, p i := by
  rw [length_combinedList, ← h_sum, two_mul]

@[simp] theorem mem_combinedList {r s : ℕ} {p : Fin r → ℕ} {q : Fin s → ℕ} {x : DatumItem} :
    x ∈ combinedList p q ↔
      (x.kind = .alpha ∧ x.val ∈ alphaMultiset p) ∨
        (x.kind = .beta ∧ x.val ∈ betaMultiset q) := by simp [combinedList]

theorem combinedList_pairwise_le {r s : ℕ} (p : Fin r → ℕ) (q : Fin s → ℕ) :
    (combinedList p q).Pairwise (· ≤ ·) := by exact zigZagList_pairwise_le _ _

theorem combinedList_val_monotone {r s : ℕ} (p : Fin r → ℕ) (q : Fin s → ℕ)
    {i j : ℕ} (hi : i < (combinedList p q).length) (hj : j < (combinedList p q).length)
    (hij : i ≤ j) : (combinedList p q)[i].val ≤ (combinedList p q)[j].val := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · rcases List.pairwise_iff_getElem.1 (combinedList_pairwise_le p q) i j hi hj hlt with
      h | ⟨h, _⟩ <;> exact h.le

theorem combinedList_tie_le {r s : ℕ} (p : Fin r → ℕ) (q : Fin s → ℕ)
    {i j : ℕ} (hij : i < j) (hj : j < (combinedList p q).length)
    (hval : (combinedList p q)[i].val = (combinedList p q)[j].val) :
    (combinedList p q)[i].kind ≤ (combinedList p q)[j].kind := by
  have hle := List.pairwise_iff_getElem.1 (combinedList_pairwise_le p q) i j (hij.trans hj) hj hij
  rw [DatumItem.le_iff, hval, lt_self_iff_false, false_or] at hle; exact hle.2

theorem combinedList_tie_beta_of_right {r s : ℕ} (p : Fin r → ℕ) (q : Fin s → ℕ)
    {i j : ℕ} (hij : i < j) (hj : j < (combinedList p q).length)
    (hval : (combinedList p q)[i].val = (combinedList p q)[j].val)
    (hkind : (combinedList p q)[j].kind = .beta) : (combinedList p q)[i].kind = .beta := by
  have hle := combinedList_tie_le p q hij hj hval; rw [hkind] at hle
  cases hki : (combinedList p q)[i].kind with
  | beta => rfl
  | alpha => rw [hki] at hle; exact absurd hle DatumKind.not_alpha_le_beta

theorem combinedList_mem_Ioc {r s : ℕ} {p : Fin r → ℕ} {q : Fin s → ℕ}
    {x : DatumItem} (hx : x ∈ combinedList p q) : x.val ∈ Set.Ioc (0 : ℚ) 1 := by
  rcases mem_combinedList.1 hx with ⟨_, ha⟩ | ⟨_, hb⟩
  · exact mem_Ioc_of_mem_alphaMultiset ha
  · exact mem_Ioc_of_mem_betaMultiset hb

theorem combinedList_ne_nil_of_pos_left {r s : ℕ} {p : Fin r → ℕ} {q : Fin s → ℕ}
    (hr : 0 < r) (hp : ∀ i, 0 < p i) : combinedList p q ≠ [] := by
  intro hnil
  have h1 : 0 < p ⟨0, hr⟩ := hp ⟨0, hr⟩
  have h2 := Finset.single_le_sum (f := p) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨0, hr⟩)
  have hlen := length_combinedList p q; rw [hnil, List.length_nil] at hlen; omega

theorem combinedList_ne_nil_of_pos_right {r s : ℕ} {p : Fin r → ℕ} {q : Fin s → ℕ}
    (hs : 0 < s) (hq : ∀ j, 0 < q j) : combinedList p q ≠ [] := by
  intro hnil
  have h1 : 0 < q ⟨0, hs⟩ := hq ⟨0, hs⟩
  have h2 := Finset.single_le_sum (f := q) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨0, hs⟩)
  have hlen := length_combinedList p q; rw [hnil, List.length_nil] at hlen; omega

theorem combinedList_getLast_val {r s : ℕ} {p : Fin r → ℕ} {q : Fin s → ℕ}
    (hr : 0 < r) (hp : ∀ i, 0 < p i) (hne : combinedList p q ≠ []) :
    ((combinedList p q).getLast hne).val = 1 := by
  have hmem : (⟨1, .alpha⟩ : DatumItem) ∈ combinedList p q :=
    mem_combinedList.2 (Or.inl ⟨rfl, mem_alphaMultiset.2 ⟨⟨0, hr⟩,
      one_mem_unitFractions_iff.2 (hp ⟨0, hr⟩)⟩⟩)
  rcases List.mem_iff_getElem.1 hmem with ⟨k, hk, hget⟩
  have hlen : 0 < (combinedList p q).length := List.length_pos_of_ne_nil hne
  have hval_ge : 1 ≤ ((combinedList p q).getLast hne).val := by
    rw [List.getLast_eq_getElem hne]
    have hmono := combinedList_val_monotone p q hk (Nat.sub_lt hlen zero_lt_one)
      (Nat.le_pred_of_lt hk)
    rwa [hget] at hmono
  exact le_antisymm (combinedList_mem_Ioc (List.getLast_mem hne)).2 hval_ge

/-- 1-based value sequence `μ_i` with `μ_0 = 0` and `μ_{k+1} = (combinedList p q)[k].val`. -/
def muVal {r s : ℕ} (p : Fin r → ℕ) (q : Fin s → ℕ) : ℕ → ℚ
  | 0 => 0
  | k + 1 => ((combinedList p q)[k]?.map DatumItem.val).getD 0

/-- Definitional unfolding of `muVal`. -/
theorem muVal_def {r s : ℕ} (p : Fin r → ℕ) (q : Fin s → ℕ) (i : ℕ) :
    muVal p q i = match i with
      | 0 => 0
      | k + 1 => ((combinedList p q)[k]?.map DatumItem.val).getD 0 := by rfl

@[simp] theorem muVal_zero {r s : ℕ} (p : Fin r → ℕ) (q : Fin s → ℕ) :
    muVal p q 0 = 0 := by rfl

theorem muVal_succ_eq {r s : ℕ} (p : Fin r → ℕ) (q : Fin s → ℕ) {k : ℕ}
    (hk : k < (combinedList p q).length) : muVal p q (k + 1) = (combinedList p q)[k].val := by
  simp [muVal, List.getElem?_eq_getElem hk]

theorem muVal_mem_Ioc {r s : ℕ} (p : Fin r → ℕ) (q : Fin s → ℕ) {i : ℕ}
    (hi0 : 0 < i) (hi : i ≤ (combinedList p q).length) : muVal p q i ∈ Set.Ioc (0 : ℚ) 1 := by
  rcases Nat.exists_eq_succ_of_ne_zero hi0.ne' with ⟨k, rfl⟩
  rw [muVal_succ_eq p q (Nat.lt_of_succ_le hi)]; exact combinedList_mem_Ioc (List.getElem_mem _)

theorem muVal_monotoneOn {r s : ℕ} (p : Fin r → ℕ) (q : Fin s → ℕ) :
    MonotoneOn (muVal p q) (Set.Iic (combinedList p q).length) := by
  intro i hi j hj hij
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact le_rfl
    · rw [muVal_zero]; exact (muVal_mem_Ioc p q hj0 hj).1.le
  · have hj0 : 0 < j := hi0.trans_le hij
    rcases Nat.exists_eq_succ_of_ne_zero hi0.ne' with ⟨i', rfl⟩
    rcases Nat.exists_eq_succ_of_ne_zero hj0.ne' with ⟨j', rfl⟩
    rw [muVal_succ_eq p q hi, muVal_succ_eq p q hj]
    exact combinedList_val_monotone p q hi hj (by omega)

theorem muVal_last {r s : ℕ} {p : Fin r → ℕ} {q : Fin s → ℕ}
    (hr : 0 < r) (hp : ∀ i, 0 < p i) (h_sum : ∑ i : Fin r, p i = ∑ j : Fin s, q j) :
    muVal p q (2 * ∑ i : Fin r, p i) = 1 := by
  have hne := combinedList_ne_nil_of_pos_left hr hp (q := q)
  have hlen := length_combinedList_eq_two_mul h_sum
  have hpos : 0 < (combinedList p q).length := List.length_pos_of_ne_nil hne
  rw [show 2 * ∑ i : Fin r, p i = ((combinedList p q).length - 1) + 1 by omega,
    muVal_succ_eq p q (Nat.sub_lt hpos zero_lt_one), ← List.getLast_eq_getElem hne]
  exact combinedList_getLast_val hr hp hne

/-! ### 3. Zig-zag height function $\Phi$ and Hodge-Tate multiset -/

/-- Recursive zig-zag height function `Φ(i)` starting at `init` along `xs : List DatumItem`. -/
def zigZagHeight (init : ℤ) (xs : List DatumItem) (k : ℕ) : ℤ :=
  match k, xs with
  | 0, _ => init
  | _ + 1, [] => init
  | k' + 1, x :: xs' => zigZagHeight (init + x.kind.step) xs' k'

@[simp] theorem zigZagHeight_zero (init : ℤ) (xs : List DatumItem) :
    zigZagHeight init xs 0 = init := by cases xs <;> rfl
@[simp] theorem zigZagHeight_nil (init : ℤ) (k : ℕ) : zigZagHeight init [] k = init := by
  cases k <;> rfl
theorem zigZagHeight_cons_succ (init : ℤ) (x : DatumItem) (xs : List DatumItem) (k : ℕ) :
    zigZagHeight init (x :: xs) (k + 1) = zigZagHeight (init + x.kind.step) xs k := by rfl

theorem zigZagHeight_succ (init : ℤ) (xs : List DatumItem) {k : ℕ} (hk : k < xs.length) :
    zigZagHeight init xs (k + 1) = zigZagHeight init xs k + xs[k].kind.step := by
  induction xs generalizing init k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => simp [zigZagHeight_cons_succ]
    | succ k' => simpa [zigZagHeight_cons_succ] using ih (init + x.kind.step) (by simpa using hk)

theorem zigZagHeight_eq_init_add_sum (init : ℤ) (xs : List DatumItem) (k : ℕ) :
    zigZagHeight init xs k = init + ((xs.take k).map fun x ↦ x.kind.step).sum := by
  induction xs generalizing init k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k' =>
      rw [zigZagHeight_cons_succ, ih, List.take_succ_cons, List.map_cons, List.sum_cons]; omega

theorem zigZagHeight_eq_init_add_count_sub (init : ℤ) (xs : List DatumItem) (k : ℕ) :
    zigZagHeight init xs k =
      init + ((xs.take k).countP (·.kind == .alpha) : ℤ) -
        ((xs.take k).countP (·.kind == .beta) : ℤ) := by
  rw [zigZagHeight_eq_init_add_sum]
  suffices h : ∀ l : List DatumItem, (l.map fun x ↦ x.kind.step).sum =
      (l.countP (·.kind == .alpha) : ℤ) - (l.countP (·.kind == .beta) : ℤ) by rw [h]; omega
  intro l; induction l with
  | nil => simp
  | cons y l ih => cases hk : y.kind <;> simp [hk] <;> omega

theorem zigZagHeight_shift (init c : ℤ) (xs : List DatumItem) (k : ℕ) :
    zigZagHeight (init + c) xs k = zigZagHeight init xs k + c := by
  rw [zigZagHeight_eq_init_add_sum, zigZagHeight_eq_init_add_sum]; omega

theorem zigZagHeight_append_left (init : ℤ) (xs ys : List DatumItem) {k : ℕ}
    (hk : k ≤ xs.length) : zigZagHeight init (xs ++ ys) k = zigZagHeight init xs k := by
  rw [zigZagHeight_eq_init_add_sum, zigZagHeight_eq_init_add_sum,
    List.take_append_of_le_length hk]

theorem zigZagHeight_append_right (init : ℤ) (xs ys : List DatumItem) (k : ℕ) :
    zigZagHeight init (xs ++ ys) (xs.length + k) =
      zigZagHeight (zigZagHeight init xs xs.length) ys k := by
  rw [zigZagHeight_eq_init_add_sum, zigZagHeight_eq_init_add_sum, zigZagHeight_eq_init_add_sum,
    List.take_add, List.take_of_length_le le_rfl, List.drop_left]
  simp [List.map_append, List.sum_append, add_assoc]

theorem zigZagHeight_end (init : ℤ) (xs : List DatumItem) :
    zigZagHeight init xs xs.length =
      init + (xs.countP (·.kind == .alpha) : ℤ) - (xs.countP (·.kind == .beta) : ℤ) := by
  rw [zigZagHeight_eq_init_add_count_sub, List.take_of_length_le le_rfl]

theorem zigZagHeight_combinedList_end {r s : ℕ} {p : Fin r → ℕ} {q : Fin s → ℕ}
    (h_sum : ∑ i : Fin r, p i = ∑ j : Fin s, q j) :
    zigZagHeight (r : ℤ) (combinedList p q) (combinedList p q).length = r := by
  rw [zigZagHeight_end, combinedList, zigZagList_countP_alpha, zigZagList_countP_beta,
    card_alphaMultiset, card_betaMultiset, h_sum]; omega

/-- List of heights `Φ(i + 1)` immediately following each `.beta` step in `xs`. -/
def zigZagBetaHeights (init : ℤ) : List DatumItem → List ℤ
  | [] => []
  | x :: xs =>
    let h' := init + x.kind.step
    match x.kind with
    | .beta => h' :: zigZagBetaHeights h' xs
    | .alpha => zigZagBetaHeights h' xs

@[simp] theorem zigZagBetaHeights_nil (init : ℤ) : zigZagBetaHeights init [] = [] := by rfl
@[simp] theorem zigZagBetaHeights_cons_beta (init : ℤ) (q : ℚ) (xs : List DatumItem) :
    zigZagBetaHeights init (⟨q, .beta⟩ :: xs) =
      (init - 1) :: zigZagBetaHeights (init - 1) xs := by rfl
@[simp] theorem zigZagBetaHeights_cons_alpha (init : ℤ) (q : ℚ) (xs : List DatumItem) :
    zigZagBetaHeights init (⟨q, .alpha⟩ :: xs) = zigZagBetaHeights (init + 1) xs := by rfl

theorem zigZagBetaHeights_append (init : ℤ) (xs ys : List DatumItem) :
    zigZagBetaHeights init (xs ++ ys) =
      zigZagBetaHeights init xs ++ zigZagBetaHeights (zigZagHeight init xs xs.length) ys := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨v, k⟩; cases k <;> simp [zigZagHeight_cons_succ, ih]; ring_nf

theorem zigZagBetaHeights_shift (init c : ℤ) (xs : List DatumItem) :
    zigZagBetaHeights (init + c) xs = (zigZagBetaHeights init xs).map (· + c) := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨v, k⟩; cases k
    · simp only [zigZagBetaHeights_cons_beta, List.map_cons]
      rw [show init + c - 1 = (init - 1) + c by omega, ih (init - 1)]
    · simp only [zigZagBetaHeights_cons_alpha]
      rw [show init + c + 1 = (init + 1) + c by omega, ih (init + 1)]

@[simp] theorem length_zigZagBetaHeights (init : ℤ) (xs : List DatumItem) :
    (zigZagBetaHeights init xs).length = xs.countP (·.kind == .beta) := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih => rcases x with ⟨v, k⟩; cases k <;> simp [ih]

theorem zigZagBetaHeights_eq_map_finRange (init : ℤ) (xs : List DatumItem) :
    zigZagBetaHeights init xs =
      ((List.finRange xs.length).filter fun i ↦ xs[i].kind == .beta).map
        fun i ↦ zigZagHeight init xs (i.1 + 1) := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨v, k⟩
    simp only [List.length_cons, List.finRange_succ, List.filter_cons]
    cases k
    · have h0 : (({ val := v, kind := DatumKind.beta } :: xs)[(0 : Fin (xs.length + 1))].kind ==
          .beta) = true := rfl
      simp only [zigZagBetaHeights_cons_beta, h0, ↓reduceIte, List.map_cons, Fin.val_zero,
        zigZagHeight_cons_succ, DatumKind.step_beta, zigZagHeight_zero, List.filter_map,
        List.map_map]
      rw [show init - 1 = init + (-1 : ℤ) by omega, ih]
      exact congrArg (_ :: ·) (List.map_congr_left fun i _ ↦ rfl)
    · have h0 : (({ val := v, kind := DatumKind.alpha } :: xs)[(0 : Fin (xs.length + 1))].kind ==
          .beta) = false := rfl
      simp only [zigZagBetaHeights_cons_alpha, h0, Bool.false_eq_true, ↓reduceIte, List.filter_map,
        List.map_map]
      rw [show init + 1 = init + DatumKind.alpha.step from rfl, ih]
      exact List.map_congr_left fun i _ ↦ rfl

/-- List of heights `Φ(i)` immediately preceding each `.alpha` step in `xs`. -/
def zigZagAlphaStartHeights (init : ℤ) : List DatumItem → List ℤ
  | [] => []
  | x :: xs =>
    let h' := init + x.kind.step
    match x.kind with
    | .alpha => init :: zigZagAlphaStartHeights h' xs
    | .beta => zigZagAlphaStartHeights h' xs

@[simp] theorem zigZagAlphaStartHeights_nil (init : ℤ) :
    zigZagAlphaStartHeights init [] = [] := by rfl
@[simp] theorem zigZagAlphaStartHeights_cons_alpha (init : ℤ) (q : ℚ) (xs : List DatumItem) :
    zigZagAlphaStartHeights init (⟨q, .alpha⟩ :: xs) =
      init :: zigZagAlphaStartHeights (init + 1) xs := by rfl
@[simp] theorem zigZagAlphaStartHeights_cons_beta (init : ℤ) (q : ℚ) (xs : List DatumItem) :
    zigZagAlphaStartHeights init (⟨q, .beta⟩ :: xs) =
      zigZagAlphaStartHeights (init - 1) xs := by rfl

theorem zigZagAlphaStartHeights_append (init : ℤ) (xs ys : List DatumItem) :
    zigZagAlphaStartHeights init (xs ++ ys) =
      zigZagAlphaStartHeights init xs ++
        zigZagAlphaStartHeights (zigZagHeight init xs xs.length) ys := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨v, k⟩; cases k <;> simp [zigZagHeight_cons_succ, ih]; ring_nf

theorem zigZagAlphaStartHeights_shift (init c : ℤ) (xs : List DatumItem) :
    zigZagAlphaStartHeights (init + c) xs = (zigZagAlphaStartHeights init xs).map (· + c) := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨v, k⟩; cases k
    · simp only [zigZagAlphaStartHeights_cons_beta]
      rw [show init + c - 1 = (init - 1) + c by omega, ih (init - 1)]
    · simp only [zigZagAlphaStartHeights_cons_alpha, List.map_cons]
      rw [show init + c + 1 = (init + 1) + c by omega, ih (init + 1)]

@[simp] theorem length_zigZagAlphaStartHeights (init : ℤ) (xs : List DatumItem) :
    (zigZagAlphaStartHeights init xs).length = xs.countP (·.kind == .alpha) := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih => rcases x with ⟨v, k⟩; cases k <;> simp [ih]

theorem zigZagAlphaStartHeights_eq_map_finRange (init : ℤ) (xs : List DatumItem) :
    zigZagAlphaStartHeights init xs =
      ((List.finRange xs.length).filter fun i ↦ xs[i].kind == .alpha).map
        fun i ↦ zigZagHeight init xs i.1 := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨v, k⟩
    simp only [List.length_cons, List.finRange_succ, List.filter_cons]
    cases k
    · have h0 : (({ val := v, kind := DatumKind.beta } :: xs)[(0 : Fin (xs.length + 1))].kind ==
          .alpha) = false := rfl
      simp only [zigZagAlphaStartHeights_cons_beta, h0, Bool.false_eq_true, ↓reduceIte,
        List.filter_map, List.map_map]
      rw [show init - 1 = init + DatumKind.beta.step by simp [sub_eq_add_neg], ih]
      exact List.map_congr_left fun i _ ↦ rfl
    · have h0 : (({ val := v, kind := DatumKind.alpha } :: xs)[(0 : Fin (xs.length + 1))].kind ==
          .alpha) = true := rfl
      simp only [zigZagAlphaStartHeights_cons_alpha, h0, ↓reduceIte, List.map_cons, Fin.val_zero,
        zigZagHeight_zero, List.filter_map, List.map_map]
      rw [show init + 1 = init + DatumKind.alpha.step from rfl, ih]
      exact congrArg (_ :: ·) (List.map_congr_left fun i _ ↦ rfl)

private theorem count_alpha_sub_count_beta_telescoping (init : ℤ) (xs : List DatumItem) (k : ℤ) :
    ((zigZagAlphaStartHeights init xs).count k : ℤ) -
        ((zigZagBetaHeights init xs).count k : ℤ) =
      (if k < zigZagHeight init xs xs.length then 1 else 0) - (if k < init then 1 else 0) := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨v, kind⟩; cases kind
    · have hstep : init + (-1 : ℤ) = init - 1 := by omega
      have hih := ih (init - 1)
      simp only [zigZagAlphaStartHeights_cons_beta, zigZagBetaHeights_cons_beta,
        List.count_cons, List.length_cons, zigZagHeight_cons_succ, DatumKind.step_beta, hstep,
        beq_iff_eq]
      split_ifs at hih ⊢ <;> omega
    · have hih := ih (init + 1)
      simp only [zigZagAlphaStartHeights_cons_alpha, zigZagBetaHeights_cons_alpha,
        List.count_cons, List.length_cons, zigZagHeight_cons_succ, DatumKind.step_alpha,
        beq_iff_eq]
      split_ifs at hih ⊢ <;> omega

/-- Closed-walk duality: when a zig-zag walk ends at its starting height, the multiset of
`.alpha` start heights equals the multiset of `.beta` end heights. -/
theorem zigZagAlphaStartHeights_toMultiset_eq_zigZagBetaHeights {init : ℤ}
    {xs : List DatumItem} (hclosed : zigZagHeight init xs xs.length = init) :
    (zigZagAlphaStartHeights init xs : Multiset ℤ) =
      (zigZagBetaHeights init xs : Multiset ℤ) := by
  ext k; simp only [Multiset.coe_count]
  have htel := count_alpha_sub_count_beta_telescoping init xs k
  rw [hclosed, sub_self] at htel; omega

/-- Hodge-Tate multiset `HT(HD)` of `(p, q)`, given by `{Φ(i) | μ_i ∈ β}`. -/
def zigZagHodgeMultiset {r s : ℕ} (p : Fin r → ℕ) (q : Fin s → ℕ) : Multiset ℤ :=
  (zigZagBetaHeights (r : ℤ) (combinedList p q) : Multiset ℤ)

/-- Definitional unfolding of `zigZagHodgeMultiset`. -/
theorem zigZagHodgeMultiset_def {r s : ℕ} (p : Fin r → ℕ) (q : Fin s → ℕ) :
    zigZagHodgeMultiset p q =
      (zigZagBetaHeights (r : ℤ) (combinedList p q) : Multiset ℤ) := by rfl

/-- Multiplicity of `k : ℤ` in the zig-zag Hodge-Tate multiset `HT(HD)`. -/
def zigZagHodgeCount {r s : ℕ} (p : Fin r → ℕ) (q : Fin s → ℕ) (k : ℤ) : ℕ :=
  (zigZagHodgeMultiset p q).count k

/-- Definitional unfolding of `zigZagHodgeCount`. -/
theorem zigZagHodgeCount_def {r s : ℕ} (p : Fin r → ℕ) (q : Fin s → ℕ) (k : ℤ) :
    zigZagHodgeCount p q k = (zigZagHodgeMultiset p q).count k := by rfl

@[simp] theorem card_zigZagHodgeMultiset {r s : ℕ} (p : Fin r → ℕ) (q : Fin s → ℕ) :
    (zigZagHodgeMultiset p q).card = ∑ j : Fin s, q j := by
  simp [zigZagHodgeMultiset, combinedList, zigZagList_countP_beta]

theorem card_zigZagHodgeMultiset_of_sum_eq {r s : ℕ} {p : Fin r → ℕ} {q : Fin s → ℕ}
    (h_sum : ∑ i : Fin r, p i = ∑ j : Fin s, q j) :
    (zigZagHodgeMultiset p q).card = ∑ i : Fin r, p i := by
  rw [card_zigZagHodgeMultiset, h_sum]

theorem zigZagHodgeMultiset_eq_alphaStartHeights {r s : ℕ} {p : Fin r → ℕ} {q : Fin s → ℕ}
    (h_sum : ∑ i : Fin r, p i = ∑ j : Fin s, q j) :
    zigZagHodgeMultiset p q =
      (zigZagAlphaStartHeights (r : ℤ) (combinedList p q) : Multiset ℤ) := by
  rw [zigZagHodgeMultiset_def]
  exact (zigZagAlphaStartHeights_toMultiset_eq_zigZagBetaHeights
    (zigZagHeight_combinedList_end h_sum)).symm

end Papers.arxiv_2404_02834
