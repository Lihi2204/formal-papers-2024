module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew D. Laws, Jocelyn Bliven, Kit
   Conklin, Elyes Laalai, Samuel McCauley, Zach S. Sturdevant, "SPIDER: Improved Succinct Rank
   and Select Performance", arXiv:2405.05214, https://arxiv.org/abs/2405.05214, DOI:
   https://doi.org/10.4230/LIPIcs.SEA.2024.22. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.Block
public import CslibFrontier.Foundations.Data.BitString.Positions
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import CslibFrontier.Foundations.Data.Fin.Prod
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.NormNum

/-!
# Bit-Vector Rank, Select, Bidirectional Block Scan, and Sampling Thresholds

This module formalizes the core mathematical specification of bit-vector `Rank` and `Select`
queries on `Cslib.BitString n`, the generic bidirectional linear scan over a monotone rank-boundary
array, and power-of-two sampling thresholds from Sections 1, 2.2, and 2.3 of Laws et al.,
*SPIDER: Improved Succinct Rank and Select Performance* (`arXiv:2405.05214`,
`main.tex:117-119, 339, 392-412, 561`).

## Main definitions

* `Papers.arxiv_2405_05214.rankBefore`, `Papers.arxiv_2405_05214.rank`,
  `Papers.arxiv_2405_05214.rankRange`: exclusive prefix rank (`Rank(k - 1)`), inclusive rank
  (`Rank(i)`), and half-open interval popcount on `Cslib.BitString n`.
* `Papers.arxiv_2405_05214.select`: 1-indexed `Select(j)` returning the unique smallest index in
  `Fin n` with `rank V i = j`, built on `Cslib.BitString.positions`.
* `Papers.arxiv_2405_05214.blockScan`: bidirectional linear scan over a monotone rank array.
* `Papers.arxiv_2405_05214.samplingThreshold`: smallest integer power of two `≥ num / den`.

## Main results

* `Papers.arxiv_2405_05214.select_lt_iff_le_rankBefore`,
  `Papers.arxiv_2405_05214.select_div_eq_iff`: Galois equivalences linking `select` and `rank`.
* `Papers.arxiv_2405_05214.select_block_eq`: localization of `select` inside a fixed-width block.
* `Papers.arxiv_2405_05214.blockScan_eq_select_div`: correctness of bidirectional linear scan.
* `Papers.arxiv_2405_05214.samplingThreshold_le_two_pow_iff`,
  `Papers.arxiv_2405_05214.samplingThreshold_eq_two_pow_ceil_logb`: exact minimality and
  agreement with `2 ^ ⌈log₂(num / den)⌉₊`.
-/

public section

namespace Papers.arxiv_2405_05214

open Cslib

/-! ### 1. Bit-Vector Rank and Select Specification (`main.tex:117-119, 339`) -/

section RankSelectSpec

/-- Exclusive prefix rank: the number of `1`-bits in `V` strictly before slot `k`.
Corresponds to `Rank(k - 1)` for `k ≥ 1` and `0` for `k = 0` (`main.tex:339`, fn. 2). -/
def rankBefore {n : ℕ} (V : BitString n) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun t : Fin n ↦ (t : ℕ) < k ∧ V t = true).card

/-- Inclusive prefix rank `Rank(i)`: the number of `1`-bits in slots `0, …, i` (`main.tex:117`). -/
def rank {n : ℕ} (V : BitString n) (i : ℕ) : ℕ :=
  rankBefore V (i + 1)

/-- Number of `1`-bits in `V` within the half-open slot range `[a, b)`. -/
def rankRange {n : ℕ} (V : BitString n) (a b : ℕ) : ℕ :=
  (Finset.univ.filter fun t : Fin n ↦ a ≤ (t : ℕ) ∧ (t : ℕ) < b ∧ V t = true).card

/-- Characterization of `rankBefore V k` as the cardinality of
`{t : Fin n | t < k ∧ V t = true}`. -/
theorem rankBefore_eq_card_filter {n : ℕ} (V : BitString n) (k : ℕ) :
    rankBefore V k = (Finset.univ.filter fun t : Fin n ↦ (t : ℕ) < k ∧ V t = true).card := by
  unfold rankBefore
  rfl

/-- Inclusive rank `rank V i` equals exclusive rank `rankBefore V (i + 1)`. -/
theorem rank_eq_rankBefore_succ {n : ℕ} (V : BitString n) (i : ℕ) :
    rank V i = rankBefore V (i + 1) := by
  unfold rank
  rfl

/-- Characterization of `rank V i` as the cardinality of `{t : Fin n | t ≤ i ∧ V t = true}`. -/
theorem rank_eq_card_filter {n : ℕ} (V : BitString n) (i : ℕ) :
    rank V i = (Finset.univ.filter fun t : Fin n ↦ (t : ℕ) ≤ i ∧ V t = true).card := by
  unfold rank rankBefore
  congr 1

/-- Exclusive prefix rank before slot `0` is `0` (`main.tex:339`, fn. 2). -/
@[simp] theorem rankBefore_zero {n : ℕ} (V : BitString n) : rankBefore V 0 = 0 := by
  simp [rankBefore]

/-- Exclusive prefix rank at or past `n` equals the total number of `1`-bits `n₁ = weight V`. -/
theorem rankBefore_of_le {n : ℕ} (V : BitString n) {k : ℕ} (hk : n ≤ k) :
    rankBefore V k = BitString.weight V := by
  unfold rankBefore BitString.weight
  congr 1
  ext t
  simp [Nat.lt_of_lt_of_le t.isLt hk]

/-- Exclusive prefix rank at `n` equals `BitString.weight V`. -/
@[simp] theorem rankBefore_self {n : ℕ} (V : BitString n) :
    rankBefore V n = BitString.weight V :=
  rankBefore_of_le V le_rfl

/-- Inclusive rank at the last slot `n - 1` equals `n₁ = weight V` (`main.tex:423`). -/
theorem rank_last_eq_weight {n : ℕ} (V : BitString n) (hn : 0 < n) :
    rank V (n - 1) = BitString.weight V := by
  unfold rank
  rw [Nat.sub_add_cancel hn, rankBefore_self]

/-- Exclusive prefix rank is monotone in the cutoff index. -/
theorem rankBefore_mono {n : ℕ} (V : BitString n) : Monotone (rankBefore V) := by
  intro a b hab
  apply Finset.card_le_card
  intro t ht
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  exact ⟨Nat.lt_of_lt_of_le ht.1 hab, ht.2⟩

/-- Inclusive rank is monotone in the query index. -/
theorem rank_mono {n : ℕ} (V : BitString n) : Monotone (rank V) :=
  fun _ _ hab ↦ rankBefore_mono V (Nat.add_le_add_right hab 1)

/-- Exclusive prefix rank is bounded above by the cutoff index. -/
theorem rankBefore_le {n : ℕ} (V : BitString n) (k : ℕ) : rankBefore V k ≤ k := by
  unfold rankBefore
  calc (Finset.univ.filter fun t : Fin n ↦ (t : ℕ) < k ∧ V t = true).card
      ≤ ((Finset.univ.filter fun t : Fin n ↦ (t : ℕ) < k).image Fin.val).card := by
        rw [Finset.card_image_of_injective _ Fin.val_injective]
        apply Finset.card_le_card
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        exact ht.1
    _ ≤ (Finset.range k).card := by
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        obtain ⟨t, ht, rfl⟩ := hx
        exact Finset.mem_range.mpr ht
    _ = k := Finset.card_range k

/-- Exclusive prefix rank never exceeds `BitString.weight V`. -/
theorem rankBefore_le_weight {n : ℕ} (V : BitString n) (k : ℕ) :
    rankBefore V k ≤ BitString.weight V := by
  unfold rankBefore BitString.weight
  apply Finset.card_le_card
  intro t ht
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  exact ht.2

/-- Inclusive rank never exceeds `BitString.weight V`. -/
theorem rank_le_weight {n : ℕ} (V : BitString n) (i : ℕ) :
    rank V i ≤ BitString.weight V :=
  rankBefore_le_weight V (i + 1)

/-- One-step recurrence for `rankBefore`: advancing past slot `i` adds `(V i).toNat`. -/
theorem rankBefore_succ {n : ℕ} (V : BitString n) {i : ℕ} (hi : i < n) :
    rankBefore V (i + 1) = rankBefore V i + (V ⟨i, hi⟩).toNat := by
  unfold rankBefore
  let S := Finset.univ.filter fun t : Fin n ↦ (t : ℕ) < i ∧ V t = true
  let T := Finset.univ.filter fun t : Fin n ↦ (t : ℕ) < i + 1 ∧ V t = true
  change T.card = S.card + (V ⟨i, hi⟩).toNat
  cases hVi : V ⟨i, hi⟩ with
  | false =>
    simp only [Bool.toNat_false, Nat.add_zero]
    congr 1
    ext t
    simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hlt, hVt⟩
      refine ⟨?_, hVt⟩
      by_contra hge
      have heq : t = ⟨i, hi⟩ := Fin.ext (show (t : ℕ) = i by omega)
      rw [heq, hVi] at hVt
      cases hVt
    · rintro ⟨hlt, hVt⟩
      exact ⟨Nat.lt_succ_of_lt hlt, hVt⟩
  | true =>
    simp only [Bool.toNat_true]
    have hnot : (⟨i, hi⟩ : Fin n) ∉ S := by
      simp [S]
    have hT : T = insert ⟨i, hi⟩ S := by
      ext t
      simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]
      constructor
      · rintro ⟨hlt, hVt⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | ht
        · exact Or.inr ⟨hlt', hVt⟩
        · exact Or.inl ht
      · rintro (ht | ⟨hlt, hVt⟩)
        · have heq : t = ⟨i, hi⟩ := Fin.ext ht
          subst heq
          exact ⟨Nat.lt_succ_self _, hVi⟩
        · exact ⟨Nat.lt_succ_of_lt hlt, hVt⟩
    rw [hT, Finset.card_insert_of_notMem hnot]

/-- Inclusive rank equals exclusive rank plus the current bit. -/
theorem rank_eq_rankBefore_add {n : ℕ} (V : BitString n) {i : ℕ} (hi : i < n) :
    rank V i = rankBefore V i + (V ⟨i, hi⟩).toNat :=
  rankBefore_succ V hi

/-- Exclusive rank at `k ≥ 1` equals inclusive rank at `k - 1` (`main.tex:339`, fn. 2). -/
theorem rankBefore_eq_rank_sub_one {n : ℕ} (V : BitString n) {k : ℕ} (hk : 1 ≤ k) :
    rankBefore V k = rank V (k - 1) := by
  unfold rank
  rw [Nat.sub_add_cancel hk]

/-- Additivity of exclusive prefix rank and interval rank. -/
theorem rankBefore_add_rankRange {n : ℕ} (V : BitString n) {a b : ℕ} (hab : a ≤ b) :
    rankBefore V a + rankRange V a b = rankBefore V b := by
  unfold rankBefore rankRange
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext t
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨_, h1, h2⟩)
      · exact ⟨Nat.lt_of_lt_of_le h1 hab, h2⟩
      · exact ⟨h1, h2⟩
    · rintro ⟨hlt, hVt⟩
      by_cases ha : (t : ℕ) < a
      · exact Or.inl ⟨ha, hVt⟩
      · exact Or.inr ⟨Nat.le_of_not_lt ha, hlt, hVt⟩
  · rw [Finset.disjoint_filter]
    intro t _ h1 h2
    omega

/-- Interval rank equals the difference of exclusive prefix ranks. -/
theorem rankRange_eq_sub {n : ℕ} (V : BitString n) {a b : ℕ} (hab : a ≤ b) :
    rankRange V a b = rankBefore V b - rankBefore V a := by
  have h := rankBefore_add_rankRange V hab
  omega

/-- Interval rank is bounded by the interval width `b - a`. -/
theorem rankRange_le_sub {n : ℕ} (V : BitString n) {a b : ℕ} (hab : a ≤ b) :
    rankRange V a b ≤ b - a := by
  unfold rankRange
  let f : Fin n → ℕ := fun t ↦ (t : ℕ) - a
  let S := Finset.univ.filter fun t : Fin n ↦ a ≤ (t : ℕ) ∧ (t : ℕ) < b ∧ V t = true
  have hinj : Set.InjOn f S := by
    intro x hx y hy hxy
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    apply Fin.ext
    dsimp only [f] at hxy
    omega
  calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (b - a)).card := by
        apply Finset.card_le_card
        intro k hk
        simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        obtain ⟨t, ⟨ha, hb, _⟩, rfl⟩ := hk
        exact Finset.mem_range.mpr (by dsimp only [f]; omega)
    _ = b - a := Finset.card_range (b - a)

/-- Difference of exclusive prefix ranks is bounded by the slot gap `b - a`. -/
theorem rankBefore_sub_le {n : ℕ} (V : BitString n) {a b : ℕ} (hab : a ≤ b) :
    rankBefore V b - rankBefore V a ≤ b - a := by
  rw [← rankRange_eq_sub V hab]
  exact rankRange_le_sub V hab

/-- Reindexing a bit string along a length equality preserves `rankBefore`. -/
theorem rankBefore_comp_finCast {n m : ℕ} (h : n = m) (V : BitString m) (k : ℕ) :
    rankBefore (V ∘ Fin.cast h) k = rankBefore V k := by
  subst h
  rfl

/-- Reindexing a bit string along a length equality preserves `rank`. -/
theorem rank_comp_finCast {n m : ℕ} (h : n = m) (V : BitString m) (i : ℕ) :
    rank (V ∘ Fin.cast h) i = rank V i :=
  rankBefore_comp_finCast h V (i + 1)

/-- Reindexing a bit string along a length equality preserves `BitString.weight`. -/
theorem weight_comp_finCast {n m : ℕ} (h : n = m) (V : BitString m) :
    BitString.weight (V ∘ Fin.cast h) = BitString.weight V := by
  subst h
  rfl

/-- Row-major value of `finProdFinEquiv (b, r)`. -/
theorem finProdFinEquiv_val_eq {m B : ℕ} (b : Fin m) (r : Fin B) :
    (finProdFinEquiv (b, r) : ℕ) = B * b.val + r.val := by
  have h1 : (finProdFinEquiv (b, r) : ℕ) / B = b.val := finProdFinEquiv_val_div (b, r)
  have h2 : (finProdFinEquiv (b, r) : ℕ) % B = r.val := finProdFinEquiv_val_mod (b, r)
  rw [← h1, ← h2]
  exact (Nat.div_add_mod (finProdFinEquiv (b, r) : ℕ) B).symm

/-- Exclusive rank within a blocked bit string splits as block-start rank plus in-block rank. -/
theorem rankBefore_block_add {m B : ℕ} (V : BitString (m * B)) (b : Fin m) {j : ℕ} (hj : j ≤ B) :
    rankBefore V (B * b.val + j) =
      rankBefore V (B * b.val) + rankBefore (BitString.block V b) j := by
  rw [← rankBefore_add_rankRange V (Nat.le_add_right (B * b.val) j)]
  congr 1
  unfold rankRange rankBefore
  let emb : Fin B ↪ Fin (m * B) :=
    ⟨fun r ↦ finProdFinEquiv (b, r), fun r₁ r₂ h ↦ by
      have h' := finProdFinEquiv.injective h
      exact congrArg Prod.snd h'⟩
  have hmap :
      (Finset.univ.filter fun t : Fin (m * B) ↦
        B * b.val ≤ (t : ℕ) ∧ (t : ℕ) < B * b.val + j ∧ V t = true) =
      (Finset.univ.filter fun r : Fin B ↦
        (r : ℕ) < j ∧ BitString.block V b r = true).map emb := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
    constructor
    · rintro ⟨hle, hlt, hVt⟩
      have hrem : (t : ℕ) - B * b.val < B := by omega
      refine ⟨⟨(t : ℕ) - B * b.val, hrem⟩, ?_, ?_⟩
      · refine ⟨show (t : ℕ) - B * b.val < j by omega, ?_⟩
        rw [BitString.block_apply]
        have heq : finProdFinEquiv (b, ⟨(t : ℕ) - B * b.val, hrem⟩) = t := by
          apply Fin.ext
          rw [finProdFinEquiv_val_eq]
          exact Nat.add_sub_of_le hle
        rw [heq]
        exact hVt
      · apply Fin.ext
        change (finProdFinEquiv (b, ⟨(t : ℕ) - B * b.val, hrem⟩) : ℕ) = (t : ℕ)
        rw [finProdFinEquiv_val_eq]
        exact Nat.add_sub_of_le hle
    · rintro ⟨r, ⟨hr, hbr⟩, rfl⟩
      rw [BitString.block_apply] at hbr
      change B * b.val ≤ (finProdFinEquiv (b, r) : ℕ) ∧
        (finProdFinEquiv (b, r) : ℕ) < B * b.val + j ∧ V (finProdFinEquiv (b, r)) = true
      rw [finProdFinEquiv_val_eq]
      exact ⟨by omega, by omega, hbr⟩
  rw [hmap, Finset.card_map]

/-- Inclusive rank within a blocked bit string splits as block-start rank plus in-block rank. -/
theorem rank_block_add {m B : ℕ} (V : BitString (m * B)) (b : Fin m) (j : Fin B) :
    rank V (B * b.val + j.val) =
      rankBefore V (B * b.val) + rank (BitString.block V b) j.val := by
  unfold rank
  rw [Nat.add_assoc, rankBefore_block_add V b (Nat.succ_le_of_lt j.isLt)]

/-- Exclusive rank at the end of block `b` equals block-start rank plus block weight. -/
theorem rankBefore_mul_succ {m B : ℕ} (V : BitString (m * B)) (b : Fin m) :
    rankBefore V (B * (b.val + 1)) =
      rankBefore V (B * b.val) + BitString.weight (BitString.block V b) := by
  have h := rankBefore_block_add V b le_rfl
  rw [rankBefore_self] at h
  simpa only [Nat.mul_add, Nat.mul_one] using h

/-- `rankBefore V k` equals the count of entries `< k` in `BitString.positions V`. -/
theorem rankBefore_eq_length_filter_positions {n : ℕ} (V : BitString n) (k : ℕ) :
    rankBefore V k = ((BitString.positions V).filter fun t : Fin n ↦ (t : ℕ) < k).length := by
  rw [← List.toFinset_card_of_nodup ((BitString.nodup_positions V).filter _)]
  unfold rankBefore
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_filter,
    BitString.mem_positions, decide_eq_true_eq, and_comm]

/-- Helper: in a strictly increasing list, the number of elements strictly less than `l[m]`
is `m`. -/
private theorem length_filter_lt_of_pairwise {α : Type*} [LinearOrder α] {l : List α}
    (hl : l.Pairwise (· < ·)) {m : ℕ} (hm : m < l.length) :
    (l.filter fun x ↦ decide (x < l[m])).length = m := by
  induction l generalizing m with
  | nil => simp at hm
  | cons a as ih =>
    obtain ⟨ha, has⟩ := List.pairwise_cons.mp hl
    cases m with
    | zero =>
      simp only [List.getElem_cons_zero, List.filter_cons, lt_self_iff_false, decide_false,
        Bool.false_eq_true, ↓reduceIte]
      have hnil : as.filter (fun x ↦ decide (x < a)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        simp [(ha y hy).le]
      simp [hnil]
    | succ m =>
      have hm' : m < as.length := by simpa using hm
      have hmem : as[m] ∈ as := List.getElem_mem hm'
      simp only [List.getElem_cons_succ, List.filter_cons, ha _ hmem, decide_true, ↓reduceIte,
        List.length_cons]
      rw [ih has hm']

/-- 1-indexed `Select(j)` on a bit string `V`: returns the location of the `j`-th `1`-bit
(for `1 ≤ j ≤ BitString.weight V`, `main.tex:117-119`). -/
def select {n : ℕ} (V : BitString n) (j : ℕ) (h1 : 1 ≤ j) (hj : j ≤ BitString.weight V) :
    Fin n :=
  (BitString.positions V)[j - 1]'(by rw [BitString.length_positions]; omega)

/-- `select V j` equals the `(j - 1)`-th entry of `BitString.positions V`. -/
theorem select_eq_getElem_positions {n : ℕ} (V : BitString n) {j : ℕ}
    (h1 : 1 ≤ j) (hj : j ≤ BitString.weight V) :
    select V j h1 hj =
      (BitString.positions V)[j - 1]'(by rw [BitString.length_positions]; omega) := by
  unfold select
  rfl

/-- Congruence for `select` across equal bit strings and equal indices. -/
theorem select_congr {n : ℕ} {V₁ V₂ : BitString n} {j₁ j₂ : ℕ}
    (hV : V₁ = V₂) (hj_eq : j₁ = j₂)
    (h1₁ : 1 ≤ j₁) (hj₁ : j₁ ≤ BitString.weight V₁)
    (h1₂ : 1 ≤ j₂) (hj₂ : j₂ ≤ BitString.weight V₂) :
    select V₁ j₁ h1₁ hj₁ = select V₂ j₂ h1₂ hj₂ := by
  subst hV
  subst hj_eq
  rfl

/-- `Select(j)` always points to a `1`-bit in `V`. -/
theorem select_apply_eq_true {n : ℕ} (V : BitString n) {j : ℕ}
    (h1 : 1 ≤ j) (hj : j ≤ BitString.weight V) :
    V (select V j h1 hj) = true := by
  rw [← BitString.mem_positions]
  exact List.getElem_mem _

/-- There are exactly `j - 1` ones strictly before `Select(j)`. -/
theorem rankBefore_select {n : ℕ} (V : BitString n) {j : ℕ}
    (h1 : 1 ≤ j) (hj : j ≤ BitString.weight V) :
    rankBefore V (select V j h1 hj).val = j - 1 := by
  rw [rankBefore_eq_length_filter_positions]
  have h := length_filter_lt_of_pairwise (BitString.pairwise_positions V)
    (m := j - 1) (by rw [BitString.length_positions]; omega)
  rw [← h]
  congr 1

/-- `Rank(Select(j)) = j` (`main.tex:117`). -/
theorem rank_select {n : ℕ} (V : BitString n) {j : ℕ}
    (h1 : 1 ≤ j) (hj : j ≤ BitString.weight V) :
    rank V (select V j h1 hj).val = j := by
  rw [rank_eq_rankBefore_add V (select V j h1 hj).isLt, rankBefore_select V h1 hj,
    select_apply_eq_true V h1 hj, Bool.toNat_true]
  omega

/-- Galois equivalence for exclusive rank: `Select(j) < k ↔ j ≤ rankBefore V k`. -/
theorem select_lt_iff_le_rankBefore {n : ℕ} (V : BitString n) {j k : ℕ}
    (h1 : 1 ≤ j) (hj : j ≤ BitString.weight V) :
    (select V j h1 hj).val < k ↔ j ≤ rankBefore V k := by
  constructor
  · intro hlt
    have hsucc : (select V j h1 hj).val + 1 ≤ k := hlt
    have hmono := rankBefore_mono V hsucc
    have hrank : rankBefore V ((select V j h1 hj).val + 1) = j := rank_select V h1 hj
    omega
  · intro hle
    by_contra hge
    have hk : k ≤ (select V j h1 hj).val := Nat.le_of_not_lt hge
    have hmono := rankBefore_mono V hk
    rw [rankBefore_select V h1 hj] at hmono
    omega

/-- Galois equivalence for inclusive rank: `Select(j) ≤ i ↔ j ≤ Rank(i)`. -/
theorem select_le_iff_le_rank {n : ℕ} (V : BitString n) {j i : ℕ}
    (h1 : 1 ≤ j) (hj : j ≤ BitString.weight V) :
    (select V j h1 hj).val ≤ i ↔ j ≤ rank V i := by
  rw [← Nat.lt_succ_iff, select_lt_iff_le_rankBefore V h1 hj]
  rfl

/-- `Select(j)` is the smallest slot `i` such that `Rank(i) = j` (`main.tex:117`). -/
theorem select_le_of_rank_eq {n : ℕ} (V : BitString n) {j : ℕ}
    (h1 : 1 ≤ j) (hj : j ≤ BitString.weight V) {i : Fin n} (hi : rank V i.val = j) :
    select V j h1 hj ≤ i := by
  change (select V j h1 hj).val ≤ i.val
  exact (select_le_iff_le_rank V h1 hj).mpr hi.ge

/-- Interval characterization: `Select(j) ∈ [a, b)` iff `rankBefore V a < j ≤ rankBefore V b`. -/
theorem select_mem_interval_iff {n : ℕ} (V : BitString n) {j a b : ℕ}
    (h1 : 1 ≤ j) (hj : j ≤ BitString.weight V) :
    (a ≤ (select V j h1 hj).val ∧ (select V j h1 hj).val < b) ↔
      (rankBefore V a < j ∧ j ≤ rankBefore V b) := by
  rw [select_lt_iff_le_rankBefore V h1 hj]
  have hnot := not_iff_not.mpr (select_lt_iff_le_rankBefore V h1 hj (k := a))
  push Not at hnot
  rw [hnot]

/-- Block characterization: `Select(j)` lies in block `b` of size `B > 0` iff
`rankBefore V (B * b) < j ≤ rankBefore V (B * (b + 1))`. -/
theorem select_div_eq_iff {n : ℕ} (V : BitString n) {j B b : ℕ}
    (hB : 0 < B) (h1 : 1 ≤ j) (hj : j ≤ BitString.weight V) :
    (select V j h1 hj).val / B = b ↔
      (rankBefore V (B * b) < j ∧ j ≤ rankBefore V (B * (b + 1))) := by
  rw [← select_mem_interval_iff V h1 hj]
  constructor
  · intro hdiv
    refine ⟨?_, ?_⟩
    · have := Nat.div_add_mod (select V j h1 hj).val B
      rw [hdiv] at this
      omega
    · have := Nat.div_add_mod (select V j h1 hj).val B
      have hmod := Nat.mod_lt (select V j h1 hj).val hB
      rw [hdiv] at this
      rw [Nat.mul_add, Nat.mul_one]
      omega
  · rintro ⟨hle, hlt⟩
    rw [Nat.mul_add, Nat.mul_one] at hlt
    have h1' : b ≤ (select V j h1 hj).val / B :=
      (Nat.le_div_iff_mul_le hB).mpr (by rw [Nat.mul_comm]; exact hle)
    have h2' : (select V j h1 hj).val / B < b + 1 :=
      (Nat.div_lt_iff_lt_mul hB).mpr (by rw [Nat.mul_comm]; omega)
    omega

/-- `Select` is strictly increasing in its 1-indexed query rank. -/
theorem select_strictMono {n : ℕ} (V : BitString n) {j₁ j₂ : ℕ}
    (h1₁ : 1 ≤ j₁) (hj₁ : j₁ ≤ BitString.weight V)
    (h1₂ : 1 ≤ j₂) (hj₂ : j₂ ≤ BitString.weight V) (hlt : j₁ < j₂) :
    select V j₁ h1₁ hj₁ < select V j₂ h1₂ hj₂ := by
  have hp := List.pairwise_iff_getElem.mp (BitString.pairwise_positions V)
  exact hp (j₁ - 1) (j₂ - 1) (by rw [BitString.length_positions]; omega)
    (by rw [BitString.length_positions]; omega) (by omega)

/-- `Select` is monotone in its 1-indexed query rank. -/
theorem select_mono {n : ℕ} (V : BitString n) {j₁ j₂ : ℕ}
    (h1₁ : 1 ≤ j₁) (hj₁ : j₁ ≤ BitString.weight V)
    (h1₂ : 1 ≤ j₂) (hj₂ : j₂ ≤ BitString.weight V) (hle : j₁ ≤ j₂) :
    select V j₁ h1₁ hj₁ ≤ select V j₂ h1₂ hj₂ := by
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (select_strictMono V h1₁ hj₁ h1₂ hj₂ hlt).le

/-- Between `Select(j₁)` and `Select(j₂)` there are at least `j₂ - j₁` slots. -/
theorem select_sub_ge_sub {n : ℕ} (V : BitString n) {j₁ j₂ : ℕ}
    (h1₁ : 1 ≤ j₁) (hj₁ : j₁ ≤ BitString.weight V)
    (h1₂ : 1 ≤ j₂) (hj₂ : j₂ ≤ BitString.weight V) (hle : j₁ ≤ j₂) :
    j₂ - j₁ ≤ (select V j₂ h1₂ hj₂).val - (select V j₁ h1₁ hj₁).val := by
  have hmono := select_mono V h1₁ hj₁ h1₂ hj₂ hle
  have hsub := rankBefore_sub_le V hmono
  rw [rankBefore_select V h1₂ hj₂, rankBefore_select V h1₁ hj₁] at hsub
  omega

/-- Reindexing along a length equality preserves `(select V j).val`. -/
theorem select_comp_finCast_val {n m : ℕ} (h : n = m) (V : BitString m) {j : ℕ}
    (h1 : 1 ≤ j) (hj : j ≤ BitString.weight V) :
    (select (V ∘ Fin.cast h) j h1 (by rw [weight_comp_finCast]; exact hj)).val =
      (select V j h1 hj).val := by
  subst h
  rfl

/-- Localizing `Select(j)` to block `b` of size `B`: once `b = Select(j) / B`, the within-block
offset equals `Select(j - rankBefore V (B * b))` inside block `b`. -/
theorem select_block_eq {m B : ℕ} (V : BitString (m * B)) (b : Fin m) {j : ℕ}
    (h1 : 1 ≤ j) (hj : j ≤ BitString.weight V)
    (hlo : rankBefore V (B * b.val) < j) (hhi : j ≤ rankBefore V (B * (b.val + 1))) :
    (select V j h1 hj).val =
      B * b.val +
        (select (BitString.block V b) (j - rankBefore V (B * b.val)) (by omega)
          (by rw [rankBefore_mul_succ] at hhi; omega)).val := by
  set r := j - rankBefore V (B * b.val)
  have hr1 : 1 ≤ r := by omega
  have hrw : r ≤ BitString.weight (BitString.block V b) := by
    rw [rankBefore_mul_succ] at hhi; omega
  set off := select (BitString.block V b) r hr1 hrw
  have hBpos : 0 < B := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 off)
  have hdiv : (select V j h1 hj).val / B = b.val :=
    (select_div_eq_iff V hBpos h1 hj).mpr ⟨hlo, hhi⟩
  have hle_glob : (select V j h1 hj).val ≤ B * b.val + off.val := by
    rw [select_le_iff_le_rank V h1 hj, rank_block_add V b off, rank_select _ hr1 hrw]
    omega
  have hge_glob : B * b.val + off.val ≤ (select V j h1 hj).val := by
    by_contra hlt
    push Not at hlt
    have hlt_lt : (select V j h1 hj).val - B * b.val < off.val := by
      have := Nat.div_add_mod (select V j h1 hj).val B
      rw [hdiv] at this
      omega
    have hnot :
        ¬ (r ≤ rankBefore (BitString.block V b) ((select V j h1 hj).val - B * b.val + 1)) := by
      intro hle'
      have := (select_lt_iff_le_rankBefore (BitString.block V b) hr1 hrw).mpr hle'
      omega
    apply hnot
    have hmod_le : (select V j h1 hj).val - B * b.val + 1 ≤ B := by
      have := Nat.div_add_mod (select V j h1 hj).val B
      have hmod := Nat.mod_lt (select V j h1 hj).val hBpos
      rw [hdiv] at this
      omega
    have hsplit := rankBefore_block_add V b hmod_le
    have heq : B * b.val + ((select V j h1 hj).val - B * b.val + 1) =
        (select V j h1 hj).val + 1 := by
      have := Nat.div_add_mod (select V j h1 hj).val B
      rw [hdiv] at this
      omega
    rw [heq] at hsplit
    have hrank : rankBefore V ((select V j h1 hj).val + 1) = j := rank_select V h1 hj
    omega
  omega

end RankSelectSpec

/-! ### 2. Generic Bidirectional Linear Scan Over a Monotone Rank Array -/

section BlockScan

/-- Downward phase of linear scan: decrement `b` while `i ≤ R b`. -/
@[expose] def scanDown (R : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | b + 1 => if i ≤ R (b + 1) then scanDown R i b else b + 1

/-- Fuel-bounded upward helper: increment `b` while `R (b + 1) < i`. -/
@[expose] def scanUpGo (R : ℕ → ℕ) (i : ℕ) : ℕ → ℕ → ℕ
  | 0, b => b
  | fuel + 1, b => if R (b + 1) < i then scanUpGo R i fuel (b + 1) else b

/-- Upward phase of linear scan from `b ≤ M`: increment `b` while `R (b + 1) < i`. -/
@[expose] def scanUp (R : ℕ → ℕ) (M i b : ℕ) : ℕ :=
  scanUpGo R i (M - b) b

/-- Bidirectional linear scan over a monotone rank-boundary array `R` starting at guess `b₀`:
first scans downward while `i ≤ R b`, then scans upward while `R (b + 1) < i`. -/
@[expose] def blockScan (R : ℕ → ℕ) (M i b₀ : ℕ) : ℕ :=
  scanUp R M i (scanDown R i b₀)

/-- `scanDown` never increases the starting index. -/
theorem scanDown_le (R : ℕ → ℕ) (i b : ℕ) : scanDown R i b ≤ b := by
  induction b with
  | zero => exact le_rfl
  | succ b ih =>
    simp only [scanDown]
    split_ifs
    · exact ih.trans (Nat.le_succ b)
    · exact le_rfl

/-- `scanDown` terminates at an index `b'` with `R b' < i`. -/
theorem lt_of_scanDown {R : ℕ → ℕ} {i b : ℕ} (hR0 : R 0 = 0) (h1 : 1 ≤ i) :
    R (scanDown R i b) < i := by
  induction b with
  | zero =>
    simp only [scanDown, hR0]
    omega
  | succ b ih =>
    simp only [scanDown]
    split_ifs with h
    · exact ih
    · omega

/-- Helper invariant for `scanUpGo`. -/
private theorem scanUpGo_spec {R : ℕ → ℕ} {M i : ℕ}
    (hi : i ≤ R M) :
    ∀ (fuel b : ℕ), b + fuel = M → R b < i →
      scanUpGo R i fuel b < M ∧
      R (scanUpGo R i fuel b) < i ∧
      i ≤ R (scanUpGo R i fuel b + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro b hsum hlt
    have hbm : b = M := by omega
    subst hbm
    omega
  | succ fuel ih =>
    intro b hsum hlt
    simp only [scanUpGo]
    split_ifs with hnext
    · exact ih (b + 1) (by omega) hnext
    · exact ⟨by omega, hlt, Nat.le_of_not_lt hnext⟩

/-- From any initial guess `b₀ ≤ M`, `blockScan` finds the unique index `b < M` satisfying
`R b < i ≤ R (b + 1)`. -/
theorem blockScan_spec {R : ℕ → ℕ} {M i b₀ : ℕ}
    (hR0 : R 0 = 0) (h1 : 1 ≤ i) (hi : i ≤ R M) (hb₀ : b₀ ≤ M) :
    let b := blockScan R M i b₀
    b < M ∧ R b < i ∧ i ≤ R (b + 1) := by
  dsimp only [blockScan, scanUp]
  have hle : scanDown R i b₀ ≤ M := (scanDown_le R i b₀).trans hb₀
  have hlt : R (scanDown R i b₀) < i := lt_of_scanDown hR0 h1
  exact scanUpGo_spec hi (M - scanDown R i b₀) (scanDown R i b₀) (by omega) hlt

/-- For any bit string `V` partitioned into `M` blocks of size `B > 0`, `blockScan` on any
boundary function matching `rankBefore V (B * k)` for `k ≤ M` returns `Select(i) / B`. -/
theorem blockScan_eq_select_div {M B : ℕ} (V : BitString (M * B)) {R : ℕ → ℕ}
    (hR : ∀ k ≤ M, R k = rankBefore V (B * k))
    (hB : 0 < B) {i b₀ : ℕ} (h1 : 1 ≤ i) (hi : i ≤ BitString.weight V) (hb₀ : b₀ ≤ M) :
    blockScan R M i b₀ = (select V i h1 hi).val / B := by
  have hR0 : R 0 = 0 := by rw [hR 0 (Nat.zero_le M), Nat.mul_zero, rankBefore_zero]
  have hRM : R M = BitString.weight V := by
    rw [hR M le_rfl]
    exact rankBefore_of_le V (by rw [Nat.mul_comm])
  have hspec := blockScan_spec hR0 h1 (by rw [hRM]; exact hi) hb₀
  rcases hspec with ⟨hbM, hlo, hhi⟩
  rw [hR _ hbM.le] at hlo
  rw [hR _ (Nat.succ_le_of_lt hbM)] at hhi
  exact ((select_div_eq_iff V hB h1 hi).mpr ⟨hlo, hhi⟩).symm

end BlockScan

/-! ### 3. Power-of-Two Sampling Thresholds (`main.tex:392-393, 410-412, 561`) -/

section SamplingThreshold

/-- Smallest positive integer power of two at least `num / den`:
`2 ^ Nat.clog 2 ((num + den - 1) / den)`. Matches `2 ^ ⌈log₂(num / den)⌉₊` for all
`num > 0, den > 0`. -/
@[expose] def samplingThreshold (num den : ℕ) : ℕ :=
  2 ^ Nat.clog 2 ((num + den - 1) / den)

/-- `samplingThreshold` is always positive. -/
theorem samplingThreshold_pos (num den : ℕ) : 0 < samplingThreshold num den :=
  Nat.pow_pos (by omega)

/-- `samplingThreshold` is always a power of two (`main.tex:393`, fn. 3). -/
theorem samplingThreshold_isPow2 (num den : ℕ) :
    ∃ k : ℕ, samplingThreshold num den = 2 ^ k :=
  ⟨Nat.clog 2 ((num + den - 1) / den), rfl⟩

/-- Ceiling-division characterization: `(num + den - 1) / den ≤ q ↔ num ≤ den * q` for `den > 0`. -/
private theorem ceilDiv_le_iff {num den q : ℕ} (hden : 0 < den) :
    (num + den - 1) / den ≤ q ↔ num ≤ den * q := by
  constructor
  · intro h
    have hlt : num + den - 1 < den * (q + 1) := by
      have := (Nat.div_lt_iff_lt_mul hden).mp (Nat.lt_succ_of_le h)
      rw [Nat.mul_comm] at this
      exact this
    rw [Nat.mul_add, Nat.mul_one] at hlt
    omega
  · intro h
    have hlt : num + den - 1 < den * (q + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hden).mpr (by rw [Nat.mul_comm]; exact hlt))

/-- Exact universal property of `samplingThreshold`: for `den > 0`, a power of two `2 ^ k`
satisfies `num ≤ den * 2 ^ k` iff `samplingThreshold num den ≤ 2 ^ k`
(`main.tex:393, 412, 561`). -/
theorem samplingThreshold_le_two_pow_iff {num den k : ℕ} (hden : 0 < den) :
    samplingThreshold num den ≤ 2 ^ k ↔ num ≤ den * 2 ^ k := by
  unfold samplingThreshold
  rw [Nat.pow_le_pow_iff_right (by omega : 1 < 2), Nat.clog_le_iff_le_pow (by omega : 1 < 2),
    ceilDiv_le_iff hden]

/-- `samplingThreshold` satisfies the target ratio inequality `num ≤ den * σ`. -/
theorem le_mul_samplingThreshold {num den : ℕ} (hden : 0 < den) :
    num ≤ den * samplingThreshold num den :=
  (samplingThreshold_le_two_pow_iff hden).mp le_rfl

/-- Minimality: no strictly smaller power of two satisfies `num ≤ den * 2 ^ k`. -/
theorem lt_of_two_pow_lt_samplingThreshold {num den k : ℕ} (hden : 0 < den)
    (hlt : 2 ^ k < samplingThreshold num den) :
    den * 2 ^ k < num := by
  by_contra hle
  have h := (samplingThreshold_le_two_pow_iff hden).mpr (Nat.le_of_not_lt hle)
  omega

/-- Exact agreement with the paper's `2 ^ ⌈log₂(num / den)⌉₊` formula over `ℝ`
(`main.tex:392, 410, 561`). -/
theorem samplingThreshold_eq_two_pow_ceil_logb {num den : ℕ} (hnum : 0 < num) (hden : 0 < den) :
    samplingThreshold num den = 2 ^ Nat.ceil (Real.logb 2 ((num : ℝ) / den)) := by
  unfold samplingThreshold
  congr 1
  have hiff : ∀ k : ℕ,
      Nat.clog 2 ((num + den - 1) / den) ≤ k ↔
        Nat.ceil (Real.logb 2 ((num : ℝ) / den)) ≤ k := by
    intro k
    have h1 : Nat.clog 2 ((num + den - 1) / den) ≤ k ↔ num ≤ den * 2 ^ k := by
      rw [Nat.clog_le_iff_le_pow (by omega : 1 < 2), ceilDiv_le_iff hden]
    have hpos_num : (0 : ℝ) < (num : ℝ) := Nat.cast_pos.mpr hnum
    have hpos_den : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
    have hpos_div : (0 : ℝ) < (num : ℝ) / den := div_pos hpos_num hpos_den
    have h2 : Nat.ceil (Real.logb 2 ((num : ℝ) / den)) ≤ k ↔ num ≤ den * 2 ^ k := by
      rw [Nat.ceil_le, Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hpos_div,
        Real.rpow_natCast, div_le_iff₀ hpos_den, mul_comm ((2 : ℝ) ^ k)]
      exact_mod_cast Iff.rfl
    exact h1.trans h2.symm
  exact le_antisymm ((hiff _).mpr le_rfl) ((hiff _).mp le_rfl)

end SamplingThreshold

end Papers.arxiv_2405_05214
