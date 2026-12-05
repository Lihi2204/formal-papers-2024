module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyun Koo, "An Optimal MPC Algorithm for
   Subunit-Monge Matrix Multiplication, with Applications to LIS", arXiv:2404.13486,
   https://arxiv.org/abs/2404.13486, DOI: https://doi.org/10.1145/3626183.3659974. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13486.BatchedSubPermMath
public import Papers.arxiv_2404_13486.SubPermExtBuild

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2404_13486.UnitMongeStepEnumCols

/-!
# Segmented Bit-Scan, Distributed Scan/Fill Lemmas, and Block Rank Algebra

This module provides reusable deterministic `O(L)`-round MPC primitives over partitioned
`distArray b` arrays (`BlockPartition n`), together with the pure rank identities linking
segmented 0/1 prefix sums to `compactLeftEmb`, `compactRightEmb`, and `freePrefixRank`.

## Main definitions

- `globPref`, `segExclRank`, `segTotal`: global and per-block exclusive prefix sums and block totals
  for a function `f : Fin n → ℕ` over a `BlockPartition n`.
- `segBitScanRounds`, `segBitScanSpace`, `segBitScanProto`: `(4 * L + 19)`-round deterministic MPC
  protocol computing `(segExclRank P bit x, segTotal P bit (P.blockOf x))` for every `x : Fin n`.

## Main results

- `compactLeftEmb_rank_eq`, `compactRightEmb_rank_eq`: exact alignment between segmented occupancy
  ranks and `compactLeftEmb` / `compactRightEmb`.
- `distArray_scanExclNat_eq`: general exclusive prefix-sum alignment on `distArray b`.
- `distArray_segmentedFill_eq`: general segmented-fill alignment on `BlockPartition n`.
- `segBitScan_correct_and_space`: exact correctness and local space bound for `segBitScanProto`.
-/

public section

namespace Papers.arxiv_2404_13486

section WVecGetters

/-- Coordinate `0` of `wvec3 a b c` via `getD`. -/
theorem wvec3_getD_0 {w : ℕ} (a b c d : Fin (2 ^ w)) : (wvec3 a b c).toList.getD 0 d = a := by
  rw [wvec3_toList]; rfl

/-- Coordinate `1` of `wvec3 a b c` via `getD`. -/
theorem wvec3_getD_1 {w : ℕ} (a b c d : Fin (2 ^ w)) : (wvec3 a b c).toList.getD 1 d = b := by
  rw [wvec3_toList]; rfl

/-- Coordinate `2` of `wvec3 a b c` via `getD`. -/
theorem wvec3_getD_2 {w : ℕ} (a b c d : Fin (2 ^ w)) : (wvec3 a b c).toList.getD 2 d = c := by
  rw [wvec3_toList]; rfl

/-- Coordinate `0` of `wvec4 a b c d` via `getD`. -/
theorem wvec4_getD_0 {w : ℕ} (a b c d z : Fin (2 ^ w)) : (wvec4 a b c d).toList.getD 0 z = a := by
  rw [wvec4_toList]; rfl

/-- Coordinate `1` of `wvec4 a b c d` via `getD`. -/
theorem wvec4_getD_1 {w : ℕ} (a b c d z : Fin (2 ^ w)) : (wvec4 a b c d).toList.getD 1 z = b := by
  rw [wvec4_toList]; rfl

/-- Coordinate `2` of `wvec4 a b c d` via `getD`. -/
theorem wvec4_getD_2 {w : ℕ} (a b c d z : Fin (2 ^ w)) : (wvec4 a b c d).toList.getD 2 z = c := by
  rw [wvec4_toList]; rfl

/-- Coordinate `3` of `wvec4 a b c d` via `getD`. -/
theorem wvec4_getD_3 {w : ℕ} (a b c d z : Fin (2 ^ w)) : (wvec4 a b c d).toList.getD 3 z = d := by
  rw [wvec4_toList]; rfl

end WVecGetters

section SegmentedRankAlgebra

/-- Global exclusive prefix sum `∑_{y < k} f y` for `f : Fin n → ℕ`. -/
def globPref {n : ℕ} (f : Fin n → ℕ) (k : ℕ) : ℕ :=
  (((List.finRange n).take k).map f).sum

/-- Exclusive prefix sum of `f` strictly before `x` inside `x`'s block in `P : BlockPartition n`. -/
noncomputable def segExclRank {n : ℕ} (P : BlockPartition n) (f : Fin n → ℕ) (x : Fin n) : ℕ :=
  (((List.finRange P.sizes[(P.blockOf x).val]).take (P.localIdx x).val).map
    fun r' ↦ f (P.globalIdx (P.blockOf x) r')).sum

/-- Total sum of `f` across block `t` in `P : BlockPartition n`. -/
def segTotal {n : ℕ} (P : BlockPartition n) (f : Fin n → ℕ) (t : Fin P.sizes.length) : ℕ :=
  ((List.finRange P.sizes[t.val]).map fun r' ↦ f (P.globalIdx t r')).sum

/-- `globPref f k` is bounded by the total sum of `f` over `Fin n`. -/
theorem globPref_le_sum {n : ℕ} (f : Fin n → ℕ) (k : ℕ) :
    globPref f k ≤ ((List.finRange n).map f).sum := by
  unfold globPref
  have hsp : (List.finRange n).take k ++ (List.finRange n).drop k = List.finRange n :=
    List.take_append_drop k (List.finRange n)
  conv_rhs => rw [← hsp, List.map_append, List.sum_append]
  omega

/-- Additive splitting of `globPref f` on `[k₁, k₂)`. -/
theorem globPref_add_of_le {n : ℕ} (f : Fin n → ℕ) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    globPref f k₂ = globPref f k₁ + ((((List.finRange n).drop k₁).take (k₂ - k₁)).map f).sum := by
  unfold globPref
  have hsp : (List.finRange n).take k₂ =
      (List.finRange n).take k₁ ++ ((List.finRange n).drop k₁).take (k₂ - k₁) := by
    have h1 := List.take_add (l := List.finRange n) (i := k₁) (j := k₂ - k₁)
    rw [Nat.add_sub_of_le hle] at h1
    exact h1
  rw [hsp, List.map_append, List.sum_append]

/-- One-step recurrence for `globPref f (x.val + 1)`. -/
theorem globPref_succ {n : ℕ} (f : Fin n → ℕ) (x : Fin n) :
    globPref f (x.val + 1) = globPref f x.val + f x := by
  rw [globPref_add_of_le f (Nat.le_succ x.val)]
  have hsub : x.val + 1 - x.val = 1 := by omega
  rw [hsub]
  have hdt : ((List.finRange n).drop x.val).take 1 = [x] := by
    refine List.ext_getElem (by simp; omega) fun i h1 h2 ↦ ?_
    simp only [List.length_singleton] at h2
    have hi : i = 0 := by omega
    subst hi; simp
  rw [hdt, List.map_singleton, List.sum_singleton]

private lemma drop_take_finRange_block {n : ℕ} (P : BlockPartition n) (t : Fin P.sizes.length)
    (k : ℕ) (hk : k ≤ P.sizes[t.val]) :
    ((List.finRange n).drop (P.blockStart t)).take k =
      ((List.finRange P.sizes[t.val]).take k).map (P.globalIdx t) := by
  have hle : P.blockStart t + P.sizes[t.val] ≤ n := P.blockStart_add_size_le t
  refine List.ext_getElem (by simp; omega) fun i h1 h2 ↦ ?_
  simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_finRange]
  exact Fin.ext (by simp [BlockPartition.globalIdx_val])

/-- For `x = P.globalIdx t r`, `globPref f x.val = globPref f (P.blockStart t) + segExclRank P f x`.
-/
theorem globPref_block_eq {n : ℕ} (P : BlockPartition n) (f : Fin n → ℕ) (x : Fin n) :
    globPref f x.val = globPref f (P.blockStart (P.blockOf x)) + segExclRank P f x := by
  have hsp := P.blockOf_spec x
  rw [globPref_add_of_le f hsp.1]
  congr 1
  have hsub : x.val - P.blockStart (P.blockOf x) = (P.localIdx x).val := by
    have hv := congrArg Fin.val hsp.2.2
    rw [BlockPartition.globalIdx_val] at hv; omega
  rw [hsub, drop_take_finRange_block P (P.blockOf x) (P.localIdx x).val
      (le_of_lt (P.localIdx x).isLt), List.map_map]
  rfl

/-- At the end of block `t`, `globPref f (blockStart t + sizes[t]) = globPref f (blockStart t) +
segTotal P f t`. -/
theorem globPref_blockEnd_eq {n : ℕ} (P : BlockPartition n) (f : Fin n → ℕ)
    (t : Fin P.sizes.length) :
    globPref f (P.blockStart t + P.sizes[t.val]) =
      globPref f (P.blockStart t) + segTotal P f t := by
  rw [globPref_add_of_le f (Nat.le_add_right ..), Nat.add_sub_cancel_left,
    drop_take_finRange_block P t P.sizes[t.val] le_rfl,
    List.take_of_length_le (by simp), List.map_map]
  rfl

/-- Evaluation of `segExclRank P f` at a block-local index `P.globalIdx t r`. -/
theorem segExclRank_globalIdx {n : ℕ} (P : BlockPartition n) (f : Fin n → ℕ)
    (t : Fin P.sizes.length) (r : Fin P.sizes[t.val]) :
    segExclRank P f (P.globalIdx t r) =
      (((List.finRange P.sizes[t.val]).take r.val).map fun r' ↦ f (P.globalIdx t r')).sum := by
  unfold segExclRank
  have hblk : P.blockOf (P.globalIdx t r) = t := P.blockOf_globalIdx t r
  have hinj := P.globalIdx_inj (P.blockOf_spec (P.globalIdx t r)).2.2
  have hcast : ∀ (t' : Fin P.sizes.length) (ht : t' = t) (u : Fin P.sizes[t'.val]),
      u.val = r.val →
      (((List.finRange P.sizes[t'.val]).take u.val).map fun r' ↦ f (P.globalIdx t' r')).sum =
      (((List.finRange P.sizes[t.val]).take r.val).map fun r' ↦ f (P.globalIdx t r')).sum := by
    intro t' ht u hu; subst ht; rw [hu]
  exact hcast _ hblk _ hinj.2

/-- Explicit finite-range sum formula for `segTotal P f t`. -/
theorem segTotal_eq_sum_finRange {n : ℕ} (P : BlockPartition n) (f : Fin n → ℕ)
    (t : Fin P.sizes.length) :
    segTotal P f t = ((List.finRange P.sizes[t.val]).map fun r ↦ f (P.globalIdx t r)).sum := by
  unfold segTotal; rfl

/-- `segExclRank P f x + f x ≤ segTotal P f (P.blockOf x)`. -/
theorem segExclRank_add_le_segTotal {n : ℕ} (P : BlockPartition n) (f : Fin n → ℕ) (x : Fin n) :
    segExclRank P f x + f x ≤ segTotal P f (P.blockOf x) := by
  have h1 := globPref_block_eq P f x
  have h2 := globPref_succ f x
  have h3 := globPref_blockEnd_eq P f (P.blockOf x)
  have hsp := P.blockOf_spec x
  have hle : globPref f (x.val + 1) ≤ globPref f (P.blockStart (P.blockOf x) +
      P.sizes[(P.blockOf x).val]) := by
    rw [globPref_add_of_le f (show x.val + 1 ≤ P.blockStart (P.blockOf x) +
      P.sizes[(P.blockOf x).val] by omega)]
    exact Nat.le_add_right ..
  omega

/-- If `∀ x, f x ≤ 1`, then `segTotal P f t ≤ P.sizes[t.val]`. -/
theorem segTotal_le_size {n : ℕ} (P : BlockPartition n) (f : Fin n → ℕ)
    (hf : ∀ x, f x ≤ 1) (t : Fin P.sizes.length) :
    segTotal P f t ≤ P.sizes[t.val] := by
  unfold segTotal
  have hsum : ∀ (l : List (Fin P.sizes[t.val])),
      (l.map fun r' ↦ f (P.globalIdx t r')).sum ≤ l.length := fun l ↦ by
    induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have := hf (P.globalIdx t a); omega
  simpa using hsum (List.finRange P.sizes[t.val])

/-- If `∀ x, f x ≤ 1`, then `((List.finRange n).map f).sum ≤ n`. -/
theorem sum_finRange_le_of_le_one {n : ℕ} (f : Fin n → ℕ) (hf : ∀ x, f x ≤ 1) :
    ((List.finRange n).map f).sum ≤ n := by
  have hsum : ∀ (l : List (Fin n)), (l.map f).sum ≤ l.length := fun l ↦ by
    induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have := hf a; omega
  simpa using hsum (List.finRange n)

/-- Indicator sum over `(List.finRange s).take k` equals the filtered Finset cardinality. -/
theorem sum_take_finRange_ite {s : ℕ} (p : Fin s → Prop) [DecidablePred p] (k : ℕ) (hk : k ≤ s) :
    (((List.finRange s).take k).map fun r : Fin s ↦ if p r then (1 : ℕ) else 0).sum =
      (Finset.univ.filter fun r : Fin s ↦ r.val < k ∧ p r).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    have htake : (List.finRange s).take (k + 1) = (List.finRange s).take k ++ [⟨k, by omega⟩] := by
      refine List.ext_getElem (by simp; omega) fun i h1 h2 ↦ ?_
      by_cases hik : i < k
      · rw [List.getElem_append_left (by simp; omega)]
        simp
      · have hi : i = k := by simp at h1; omega
        rw [List.getElem_append_right (by simp; omega)]
        have hsub : i - ((List.finRange s).take k).length = 0 := by simp; omega
        simp [hi]
    rw [htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih (by omega)]
    have hsplit : (Finset.univ.filter fun r : Fin s ↦ r.val < k + 1 ∧ p r) =
        (Finset.univ.filter fun r : Fin s ↦ r.val < k ∧ p r) ∪
          (if p ⟨k, by omega⟩ then {(⟨k, by omega⟩ : Fin s)} else ∅) := by
      ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with hp
      · simp only [Finset.mem_singleton, Fin.ext_iff]
        constructor
        · rintro ⟨hlt, hr⟩
          by_cases h : r.val < k
          · exact Or.inl ⟨h, hr⟩
          · exact Or.inr (by omega)
        · rintro (⟨h, hr⟩ | h)
          · exact ⟨by omega, hr⟩
          · exact ⟨by omega, by have : r = ⟨k, by omega⟩ := Fin.ext h; rwa [this]⟩
      · simp only [Finset.notMem_empty, or_false]
        constructor
        · rintro ⟨hlt, hr⟩
          refine ⟨?_, hr⟩
          by_contra hge
          have heq : r = ⟨k, by omega⟩ := Fin.ext (by dsimp only [Fin.val_mk]; omega)
          exact hp (heq ▸ hr)
        · rintro ⟨h, hr⟩; exact ⟨by omega, hr⟩
    rw [hsplit, Finset.card_union_of_disjoint]
    · split_ifs <;> simp
    · rw [Finset.disjoint_left]
      intro r hr1 hr2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr1
      split_ifs at hr2 with hp
      · simp only [Finset.mem_singleton] at hr2
        rw [hr2] at hr1; dsimp only [Fin.val_mk] at hr1; omega
      · simp at hr2

/-- Indicator sum over `List.finRange s` equals the filtered Finset cardinality. -/
theorem sum_finRange_ite {s : ℕ} (p : Fin s → Prop) [DecidablePred p] :
    ((List.finRange s).map fun r : Fin s ↦ if p r then (1 : ℕ) else 0).sum =
      (Finset.univ.filter p).card := by
  have h := sum_take_finRange_ite p s le_rfl
  rw [List.take_of_length_le (by simp)] at h
  rw [h]; congr 1; ext r; simp

/-- Exact alignment between row-occupancy count/prefix-rank and `compactLeftEmb F`. -/
theorem compactLeftEmb_rank_eq {s : ℕ} (F : Fin s ≃. Fin s) :
    (Finset.univ.filter fun r : Fin s ↦ (F r).isSome).card = (subPermNonzeros F).length ∧
    ∀ i : Fin (subPermNonzeros F).length,
      (Finset.univ.filter fun r' : Fin s ↦
        r'.val < (compactLeftEmb F i).val ∧ (F r').isSome).card = i.val := by
  have hspec := compactLeft_spec F
  have hmem_iff : ∀ r : Fin s, r ∈ Set.range (compactLeftEmb F) ↔ (F r).isSome := fun r ↦ by
    constructor
    · rintro ⟨i, rfl⟩
      have hi : F (compactLeftEmb F i) = some ((subPermNonzeros F)[i.val]).2 :=
        (hspec.2.1 i _).mpr (hspec.2.2 i)
      simp [hi]
    · intro h
      by_contra hnot
      rw [hspec.1 r hnot] at h; simp at h
  constructor
  · symm
    have hcard : (Finset.univ : Finset (Fin (subPermNonzeros F).length)).card =
        (Finset.univ.filter fun r : Fin s ↦ (F r).isSome).card :=
      Finset.card_bij (fun i _ ↦ compactLeftEmb F i)
        (fun i _ ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact (hmem_iff _).mp ⟨i, rfl⟩)
        (fun _ _ _ _ h ↦ (compactLeftEmb F).injective h)
        (fun r hr ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          rcases (hmem_iff r).mpr hr with ⟨i, hi⟩
          exact ⟨i, Finset.mem_univ i, hi⟩)
    simpa using hcard
  · intro i
    have hcard :
        (Finset.univ.filter fun i' : Fin (subPermNonzeros F).length ↦ i'.val < i.val).card =
        (Finset.univ.filter fun r' : Fin s ↦
          r'.val < (compactLeftEmb F i).val ∧ (F r').isSome).card :=
      Finset.card_bij (fun i' _ ↦ compactLeftEmb F i')
        (fun i' hi' ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
          exact ⟨(compactLeftEmb F).strictMono hi', (hmem_iff _).mp ⟨i', rfl⟩⟩)
        (fun _ _ _ _ h ↦ (compactLeftEmb F).injective h)
        (fun r' hr' ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr'
          rcases (hmem_iff r').mpr hr'.2 with ⟨i', hi'⟩
          refine ⟨i', ?_, hi'⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hi'] at hr'
          exact (compactLeftEmb F).lt_iff_lt.mp hr'.1)
    rw [← hcard]
    have hrange :
        (Finset.univ.filter fun i' : Fin (subPermNonzeros F).length ↦ i'.val < i.val).card =
        (Finset.range i.val).card :=
      Finset.card_bij (fun i' _ ↦ i'.val)
        (fun i' hi' ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi').2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, lt_trans (Finset.mem_range.mp hk) i.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
    rw [hrange, Finset.card_range]

/-- Exact alignment between column-occupancy count/prefix-rank and `compactRightEmb F`. -/
theorem compactRightEmb_rank_eq {s : ℕ} (F : Fin s ≃. Fin s) :
    (Finset.univ.filter fun c : Fin s ↦ (F.symm c).isSome).card = (subPermNonzerosCol F).length ∧
    ∀ j : Fin (subPermNonzerosCol F).length,
      (Finset.univ.filter fun c' : Fin s ↦
        c'.val < (compactRightEmb F j).val ∧ (F.symm c').isSome).card = j.val := by
  have hspec := compactRight_spec F
  have hmem_iff : ∀ c : Fin s, c ∈ Set.range (compactRightEmb F) ↔ (F.symm c).isSome := fun c ↦ by
    constructor
    · rintro ⟨j, rfl⟩
      have hj : F ((subPermNonzerosCol F)[j.val]).2 = some (compactRightEmb F j) :=
        (hspec.2.1 _ j).mpr (hspec.2.2 j)
      have hj' : F.symm (compactRightEmb F j) = some ((subPermNonzerosCol F)[j.val]).2 :=
        F.eq_some_iff.mpr hj
      simp [hj']
    · intro h
      by_contra hnot
      rw [hspec.1 c hnot] at h; simp at h
  constructor
  · symm
    have hcard : (Finset.univ : Finset (Fin (subPermNonzerosCol F).length)).card =
        (Finset.univ.filter fun c : Fin s ↦ (F.symm c).isSome).card :=
      Finset.card_bij (fun j _ ↦ compactRightEmb F j)
        (fun j _ ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact (hmem_iff _).mp ⟨j, rfl⟩)
        (fun _ _ _ _ h ↦ (compactRightEmb F).injective h)
        (fun c hc ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
          rcases (hmem_iff c).mpr hc with ⟨j, hj⟩
          exact ⟨j, Finset.mem_univ j, hj⟩)
    simpa using hcard
  · intro j
    have hcard :
        (Finset.univ.filter fun j' : Fin (subPermNonzerosCol F).length ↦ j'.val < j.val).card =
        (Finset.univ.filter fun c' : Fin s ↦
          c'.val < (compactRightEmb F j).val ∧ (F.symm c').isSome).card :=
      Finset.card_bij (fun j' _ ↦ compactRightEmb F j')
        (fun j' hj' ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj' ⊢
          exact ⟨(compactRightEmb F).strictMono hj', (hmem_iff _).mp ⟨j', rfl⟩⟩)
        (fun _ _ _ _ h ↦ (compactRightEmb F).injective h)
        (fun c' hc' ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc'
          rcases (hmem_iff c').mpr hc'.2 with ⟨j', hj'⟩
          refine ⟨j', ?_, hj'⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hj'] at hc'
          exact (compactRightEmb F).lt_iff_lt.mp hc'.1)
    rw [← hcard]
    have hrange :
        (Finset.univ.filter fun j' : Fin (subPermNonzerosCol F).length ↦ j'.val < j.val).card =
        (Finset.range j.val).card :=
      Finset.card_bij (fun j' _ ↦ j'.val)
        (fun j' hj' ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj').2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, lt_trans (Finset.mem_range.mp hk) j.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
    rw [hrange, Finset.card_range]

end SegmentedRankAlgebra

section DistArrayScanAndFill

private lemma scanListExcl_add_getElem_gen (acc : ℕ) (l : List ℕ) (i : ℕ) (hi : i < l.length) :
    (scanListExcl (· + ·) acc l)[i]'(by rw [scanListExcl_length]; exact hi) =
      (l[i], acc + (l.take i).sum) := by
  induction l generalizing acc i with
  | nil => simp at hi
  | cons x t ih =>
    cases i with
    | zero => simp [scanListExcl_cons]
    | succ j =>
      simp only [scanListExcl_cons, List.getElem_cons_succ, List.take_succ_cons, List.sum_cons]
      rw [ih (acc + x) j (by simpa using hi)]
      exact Prod.ext rfl (by omega)

/-- General distributed exclusive prefix-sum alignment on `distArray b f`: machine `u`'s scan output
equals `(f x, globPref f x.val)` for every slot `x = u * b + off < n`. -/
theorem distArray_scanExclNat_eq {m b n : ℕ} (hb : 0 < b) (_hn : n ≤ m * b)
    (f : Fin n → ℕ) (u : Fin m) :
    scanListExcl (· + ·)
      (rangeProd (· + ·) 0 (fun v : Fin m ↦ (distArray b f v).sum) 0 u.val)
      (distArray b f u) =
      (List.finRange (min b (n - u.val * b))).map fun off ↦
        let x : Fin n := ⟨u.val * b + off.val, by omega⟩
        (f x, globPref f x.val) := by
  let xs : Fin m → List ℕ := fun v ↦ distArray b f v
  have hflat_take :
      ∀ k ≤ m, ((List.finRange m).take k).flatMap xs = (List.ofFn f).take (k * b) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have htk : (List.finRange m).take (k + 1) =
          (List.finRange m).take k ++ [⟨k, by omega⟩] := by
        refine List.ext_getElem (by simp; omega) fun i h1 h2 ↦ ?_
        by_cases hik : i < k
        · rw [List.getElem_append_left (by simp; omega)]; simp
        · have hi : i = k := by simp at h1; omega
          rw [List.getElem_append_right (by simp; omega)]
          simp [hi]
      rw [htk, List.flatMap_append, List.flatMap_singleton, ih (by omega)]
      dsimp only [xs]
      rw [distArray_eq_drop_take hb, Nat.succ_mul]
      exact (List.take_add (l := List.ofFn f) (i := k * b) (j := b)).symm
  have hbase : rangeProd (· + ·) 0 (fun v : Fin m ↦ (xs v).sum) 0 u.val =
      globPref f (u.val * b) := by
    have hfun : (fun v : Fin m ↦ (xs v).sum) = fun v ↦ (xs v).foldl (· + ·) 0 := funext fun v ↦ by
      have hfold : ∀ (a : ℕ) (l : List ℕ), l.foldl (· + ·) a = a + l.sum := fun a l ↦ by
        induction l generalizing a with
        | nil => simp
        | cons x t ih => simp only [List.foldl_cons, List.sum_cons, ih]; omega
      rw [hfold, Nat.zero_add]
    have hfold : ∀ (a : ℕ) (l : List ℕ), l.foldl (· + ·) a = a + l.sum := fun a l ↦ by
      induction l generalizing a with
      | nil => simp
      | cons x t ih => simp only [List.foldl_cons, List.sum_cons, ih]; omega
    rw [hfun, rangeProd_eq_foldl_take (· + ·) 0 Nat.add_assoc Nat.zero_add Nat.add_zero xs
      u.val (le_of_lt u.isLt), hfold, Nat.zero_add, hflat_take u.val (le_of_lt u.isLt),
      List.ofFn_eq_map, ← List.map_take]
    rfl
  have hlen : (xs u).length = min b (n - u.val * b) := distArray_length_min hb f u
  refine List.ext_getElem
    (by rw [scanListExcl_length, List.length_map, List.length_finRange]; exact hlen)
    fun i h1 h2 ↦ ?_
  have hi_min : i < min b (n - u.val * b) := by simpa using h2
  have hi_len : i < (xs u).length := hlen ▸ hi_min
  rw [scanListExcl_add_getElem_gen _ _ i hi_len, List.getElem_map, List.getElem_finRange]
  have hget : (xs u)[i]'hi_len = f ⟨u.val * b + i, by omega⟩ := by
    dsimp only [xs]
    simp only [distArray_eq_drop_take hb, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
  have htake_sum : ((xs u).take i).sum =
      ((((List.finRange n).drop (u.val * b)).take i).map f).sum := by
    dsimp only [xs]
    rw [distArray_eq_drop_take hb, List.take_take, Nat.min_eq_left (by omega),
      List.ofFn_eq_map, ← List.map_drop, ← List.map_take]
  refine Prod.ext hget ?_
  rw [hbase, htake_sum]
  have hadd := globPref_add_of_le f (k₁ := u.val * b) (k₂ := u.val * b + i) (Nat.le_add_right ..)
  rw [Nat.add_sub_cancel_left] at hadd
  exact hadd.symm

/-- Total sum across machines of `distArray b f` equals `((List.finRange n).map f).sum`. -/
theorem distArray_sum_total {m b n : ℕ} (hb : 0 < b) (hn : n ≤ m * b) (f : Fin n → ℕ) :
    ((List.finRange m).map fun u ↦ (distArray b f u).sum).sum = ((List.finRange n).map f).sum := by
  have hflat : ∀ (l : List (Fin m)),
      (l.map fun u ↦ (distArray b f u).sum).sum = (l.flatMap (distArray b f)).sum := fun l ↦ by
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.sum_append, ih]
  rw [hflat, distArray_flatMap_eq hb hn, List.ofFn_eq_map]

private lemma scanListIncl_getElem_snd {X : Type*} (op : X → X → X) (acc : X) (l : List X)
    (i : ℕ) (hi : i < l.length) :
    ((scanListIncl op acc l)[i]'(by rw [scanListIncl_length]; exact hi)).2 =
      (l.take (i + 1)).foldl op acc := by
  induction l generalizing acc i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => simp [scanListIncl_cons]
    | succ j =>
      simp only [scanListIncl_cons, List.getElem_cons_succ, List.take_succ_cons, List.foldl_cons]
      exact ih (op acc a) j (by simpa using hi)

private lemma foldl_lastSomeOp_eq_some {X : Type*} (acc : Option X) (l : List (Option X))
    (j : ℕ) (hj : j < l.length) (val : X) (hval : l[j] = some val)
    (hnone : ∀ j', j < j' → (h' : j' < l.length) → l[j'] = none) :
    l.foldl lastSomeOp acc = some val := by
  induction l generalizing acc j with
  | nil => simp at hj
  | cons a t ih =>
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero] at hval; subst hval
      rw [List.foldl_cons, lastSomeOp_some_right]
      have hall : ∀ x ∈ t, x = none := fun x hx ↦ by
        rw [List.mem_iff_getElem] at hx
        rcases hx with ⟨k, hk, rfl⟩
        exact hnone (k + 1) (Nat.zero_lt_succ k) (Nat.succ_lt_succ hk)
      have hfold_none : ∀ (s : List (Option X)), (∀ x ∈ s, x = none) →
          s.foldl lastSomeOp (some val) = some val := by
        intro s hs
        induction s with
        | nil => rfl
        | cons b tb iht =>
          have hb : b = none := hs b List.mem_cons_self
          subst hb
          rw [List.foldl_cons, lastSomeOp_none_right]
          exact iht fun x hx ↦ hs x (List.mem_cons_of_mem _ hx)
      exact hfold_none t hall
    | succ j' =>
      simp only [List.getElem_cons_succ] at hval
      rw [List.foldl_cons]
      exact ih (lastSomeOp acc a) j' (by simpa using hj) hval fun k hk hk' ↦
        hnone (k + 1) (Nat.succ_lt_succ hk) (Nat.succ_lt_succ hk')

/-- General distributed segmented-fill alignment on `BlockPartition n`: placing `some (valAtStart)`
at every block start `P.blockStart t` and `none` elsewhere causes `fwSegmentedFillWVec`'s
`lastSomeOp` scan to fill every slot `x : Fin n` with `some (valAtStart (P.blockOf x))`. -/
theorem distArray_segmentedFill_eq {m b n w k : ℕ} (hb : 0 < b) (_hn : n ≤ m * b)
    (P : BlockPartition n) (valAtStart : Fin P.sizes.length → WVec w k) (u : Fin m) :
    let f : Fin n → Option (WVec w k) := fun x ↦
      if x.val = P.blockStart (P.blockOf x) then some (valAtStart (P.blockOf x)) else none
    let xs : Fin m → List (Option (WVec w k)) := fun v ↦ distArray b f v
    (scanListIncl lastSomeOp
      (rangeProd lastSomeOp none (fun v ↦ (xs v).foldl lastSomeOp none) 0 u.val)
      (xs u)).map Prod.snd =
    distArray b (fun x : Fin n ↦ some (valAtStart (P.blockOf x))) u := by
  intro f xs
  have hflat_take :
      ∀ q ≤ m, ((List.finRange m).take q).flatMap xs = (List.ofFn f).take (q * b) := by
    intro q hq
    induction q with
    | zero => simp
    | succ q ih =>
      have htk : (List.finRange m).take (q + 1) =
          (List.finRange m).take q ++ [⟨q, by omega⟩] := by
        refine List.ext_getElem (by simp; omega) fun i h1 h2 ↦ ?_
        by_cases hik : i < q
        · rw [List.getElem_append_left (by simp; omega)]; simp
        · have hi : i = q := by simp at h1; omega
          rw [List.getElem_append_right (by simp; omega)]
          simp [hi]
      rw [htk, List.flatMap_append, List.flatMap_singleton, ih (by omega)]
      dsimp only [xs]
      rw [distArray_eq_drop_take hb, Nat.succ_mul]
      exact (List.take_add (l := List.ofFn f) (i := q * b) (j := b)).symm
  have hbase : rangeProd lastSomeOp none (fun v ↦ (xs v).foldl lastSomeOp none) 0 u.val =
      ((List.ofFn f).take (u.val * b)).foldl lastSomeOp none := by
    rw [rangeProd_eq_foldl_take lastSomeOp none lastSomeOp_assoc lastSomeOp_none_left
      lastSomeOp_none_right xs u.val (le_of_lt u.isLt), hflat_take u.val (le_of_lt u.isLt)]
  have hlen1 : (xs u).length = min b (n - u.val * b) := distArray_length_min hb f u
  have hlen2 : (distArray b (fun x : Fin n ↦ some (valAtStart (P.blockOf x))) u).length =
      min b (n - u.val * b) := distArray_length_min hb _ u
  refine List.ext_getElem (by rw [List.length_map, scanListIncl_length, hlen1, hlen2])
    fun i h1 h2 ↦ ?_
  have hi_min : i < min b (n - u.val * b) := by simpa [hlen2] using h2
  have hi_len : i < (xs u).length := hlen1 ▸ hi_min
  rw [List.getElem_map, scanListIncl_getElem_snd _ _ _ i hi_len, hbase]
  have hcomb : ((xs u).take (i + 1)).foldl lastSomeOp
      (((List.ofFn f).take (u.val * b)).foldl lastSomeOp none) =
      ((List.ofFn f).take (u.val * b + (i + 1))).foldl lastSomeOp none := by
    rw [← List.foldl_append]
    congr 1
    dsimp only [xs]
    rw [distArray_eq_drop_take hb, List.take_take, Nat.min_eq_left (by omega)]
    exact (List.take_add (l := List.ofFn f) (i := u.val * b) (j := i + 1)).symm
  rw [hcomb]
  have hdt : (distArray b (fun x : Fin n ↦ some (valAtStart (P.blockOf x))) u)[i]'h2 =
      some (valAtStart (P.blockOf ⟨u.val * b + i, by omega⟩)) := by
    simp only [distArray_eq_drop_take hb, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
  rw [hdt]
  let x : Fin n := ⟨u.val * b + i, by omega⟩
  let t := P.blockOf x
  have hsp := P.blockOf_spec x
  have hsp1 : P.blockStart t ≤ u.val * b + i := hsp.1
  have hsp2 : u.val * b + i < P.blockStart t + P.sizes[t.val] := hsp.2.1
  have hlen_tk : ((List.ofFn f).take (u.val * b + (i + 1))).length = u.val * b + (i + 1) := by
    simp; omega
  have hj_lt : P.blockStart t < ((List.ofFn f).take (u.val * b + (i + 1))).length := by
    rw [hlen_tk]; omega
  refine foldl_lastSomeOp_eq_some none _ (P.blockStart t) hj_lt (valAtStart t) ?_ ?_
  · simp only [List.getElem_take, List.getElem_ofFn, f]
    have hblk : P.blockOf ⟨P.blockStart t, by omega⟩ = t := by
      have h0 : 0 < P.sizes[t.val] := by omega
      have hEq : (⟨P.blockStart t, by omega⟩ : Fin n) = P.globalIdx t ⟨0, h0⟩ :=
        Fin.ext (by simp [BlockPartition.globalIdx_val])
      rw [hEq, P.blockOf_globalIdx]
    rw [hblk]; simp
  · intro j' hj' hlt'
    simp only [List.getElem_take, List.getElem_ofFn, f]
    have hj'_lt : j' < u.val * b + (i + 1) := by omega
    have hblk : P.blockOf ⟨j', by omega⟩ = t := by
      have hloc : j' - P.blockStart t < P.sizes[t.val] := by omega
      have hEq : (⟨j', by omega⟩ : Fin n) = P.globalIdx t ⟨j' - P.blockStart t, hloc⟩ :=
        Fin.ext (by simp only [BlockPartition.globalIdx_val]; omega)
      rw [hEq, P.blockOf_globalIdx]
    rw [hblk]
    have hne : j' ≠ P.blockStart t := by omega
    simp [hne]

end DistArrayScanAndFill

section SegBitScanProto

/-- Round count of `segBitScanProto` for tree depth `L`. -/
@[expose] def segBitScanRounds (L : ℕ) : ℕ :=
  4 * L + 19

/-- Local per-machine space bound of `segBitScanProto`. -/
@[expose] def segBitScanSpace (B L b : ℕ) : ℕ :=
  24 * ((L + 1) * B + 2 * b + 3)

/-- Equational formula for `segBitScanSpace`. -/
theorem segBitScanSpace_eq (B L b : ℕ) :
    segBitScanSpace B L b = 24 * ((L + 1) * B + 2 * b + 3) := by rfl

/-- `(4 * L + 19)`-round deterministic MPC protocol computing segmented exclusive prefix ranks and
block totals `(segExclRank P bit x, segTotal P bit (P.blockOf x))` for a 0/1 array `bit : Fin n → ℕ`
on `distArray b` given `wvec3 off size bit_x` at each slot `x : Fin n`. -/
def segBitScanProto (m b B L w : ℕ) : MPCProtocol m (Fin (2 ^ w)) :=
  let z := encodeNatWord w 0
  let p0 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let vecs := decodeStream 3 (by decide) (WVec.ofList? 3) mem
    let bits := vecs.map fun v ↦ v.toList.getD 2 z
    packPair w bits mem
  let p1 : MPCProtocol m (Fin (2 ^ w)) := (fwPrefixScanExclNat m B L w).withSaved (2 * L + 4)
  let p2 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (scanW, origW) := unpackPair mem
    let orig := decodeStream 3 (by decide) (WVec.ofList? 3) origW
    let pairs := decodeStream 2 (by decide) (WVec.ofList? 2) scanW
    let comb := (orig.zip pairs).map fun q ↦
      wvec4 (q.1.toList.getD 0 z) (q.1.toList.getD 1 z)
        (q.2.toList.getD 1 z) (q.1.toList.getD 2 z)
    let combW := comb.flatMap WVec.toList
    packPair w combW combW
  let emitEnd : Fin m → List (Fin (2 ^ w)) → List (Fin m × WVec w 2) := fun u mem ↦
    let vecs := decodeStream 4 (by decide) (WVec.ofList? 4) mem
    vecs.zipIdx.filterMap fun p ↦
      let idx := u.val * b + p.2
      let off := (p.1.toList.getD 0 z).val
      let sz := (p.1.toList.getD 1 z).val
      let pref := (p.1.toList.getD 2 z).val
      let bit := (p.1.toList.getD 3 z).val
      if h : idx + 1 = off + sz ∧ off / b < m then
        some (⟨off / b, h.2⟩, wvec2 (encodeNatWord w off) (encodeNatWord w (pref + bit)))
      else none
  let p3 : MPCProtocol m (Fin (2 ^ w)) := (routeWVecMap emitEnd).withSaved 1
  let p4 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let (endW, combW) := unpackPair mem
    let endMsgs := decodeStream 2 (by decide) (WVec.ofList? 2) endW
    let comb := decodeStream 4 (by decide) (WVec.ofList? 4) combW
    let opts := comb.zipIdx.map fun p ↦
      let idx := u.val * b + p.2
      let off := (p.1.toList.getD 0 z).val
      let pref := (p.1.toList.getD 2 z).val
      if idx = off then
        let endPref := match endMsgs.find? fun msg ↦ decide ((msg.toList.getD 0 z).val = off) with
          | some msg => (msg.toList.getD 1 z).val
          | none => pref
        some (wvec2 (encodeNatWord w pref) (encodeNatWord w (endPref - pref)))
      else none
    packPair w (opts.flatMap (optWVecEnc w 2)) combW
  let p5 : MPCProtocol m (Fin (2 ^ w)) := (fwSegmentedFillWVec 2 m B L w).withSaved (2 * L + 4)
  let p6 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (fillW, combW) := unpackPair mem
    let filled := decodeStream 3 (by decide) (optWVecDec w 2) fillW
    let comb := decodeStream 4 (by decide) (WVec.ofList? 4) combW
    ((comb.zip filled).map fun q ↦
      let pref := (q.1.toList.getD 2 z).val
      match q.2 with
      | some v =>
          let prefOff := (v.toList.getD 0 z).val
          let tot := (v.toList.getD 1 z).val
          wvec2 (encodeNatWord w (pref - prefOff)) (encodeNatWord w tot)
      | none => WVec.zero w 2).flatMap WVec.toList
  p0.seq 1 (p1.seq (2 * L + 6) (p2.seq 1 (p3.seq 3 (p4.seq 1 (p5.seq (2 * L + 6) p6)))))

/-- Exact correctness and space bound for `segBitScanProto`. -/
theorem segBitScan_correct_and_space {n m b B L w : ℕ}
    (hb : 0 < b) (hB : 0 < B) (hL : 1 ≤ L) (hmL : m ≤ B ^ L) (hn : n ≤ m * b)
    (h2 : 2 < 2 ^ w) (hL_w : L < 2 ^ w) (hB_w : B < 2 ^ w)
    (hS_w : segBitScanSpace B L b < 2 ^ w) (hn_w : n + 1 < 2 ^ w)
    (P : BlockPartition n) (bit : Fin n → ℕ) (hbit : ∀ x, bit x ≤ 1) :
    let inVec : Fin n → WVec w 3 := fun x ↦
      wvec3 (encodeNatWord w (P.blockStart (P.blockOf x)))
        (encodeNatWord w P.sizes[(P.blockOf x).val])
        (encodeNatWord w (bit x))
    let init : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray b inVec u).flatMap WVec.toList
    let outVec : Fin n → WVec w 2 := fun x ↦
      wvec2 (encodeNatWord w (segExclRank P bit x))
        (encodeNatWord w (segTotal P bit (P.blockOf x)))
    (∀ u : Fin m, (segBitScanProto m b B L w).run init (segBitScanRounds L) u =
      (distArray b outVec u).flatMap WVec.toList) ∧
    (segBitScanProto m b B L w).RespectsSpace init (segBitScanRounds L)
      (segBitScanSpace B L b) := by
  intro inVec init outVec
  let z := encodeNatWord w 0
  let S := segBitScanSpace B L b
  have h1 : 1 < 2 ^ w := by omega
  have hLB : 1 ≤ (L + 1) * B := Nat.mul_pos (by omega) hB
  have hbit_sum_lt : ((List.finRange m).flatMap fun u ↦ distArray b bit u).sum < 2 ^ w := by
    rw [distArray_flatMap_eq hb hn, List.ofFn_eq_map]
    exact lt_of_le_of_lt (sum_finRange_le_of_le_one bit hbit) (by omega)
  have hglob_lt : ∀ k, globPref bit k < 2 ^ w := fun k ↦
    lt_of_le_of_lt (le_trans (globPref_le_sum bit k) (sum_finRange_le_of_le_one bit hbit))
      (by omega)
  let p0 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let vecs := decodeStream 3 (by decide) (WVec.ofList? 3) mem
    let bits := vecs.map fun v ↦ v.toList.getD 2 z
    packPair w bits mem
  let p1 : MPCProtocol m (Fin (2 ^ w)) := (fwPrefixScanExclNat m B L w).withSaved (2 * L + 4)
  let p2 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (scanW, origW) := unpackPair mem
    let orig := decodeStream 3 (by decide) (WVec.ofList? 3) origW
    let pairs := decodeStream 2 (by decide) (WVec.ofList? 2) scanW
    let comb := (orig.zip pairs).map fun q ↦
      wvec4 (q.1.toList.getD 0 z) (q.1.toList.getD 1 z)
        (q.2.toList.getD 1 z) (q.1.toList.getD 2 z)
    let combW := comb.flatMap WVec.toList
    packPair w combW combW
  let emitEnd : Fin m → List (Fin (2 ^ w)) → List (Fin m × WVec w 2) := fun u mem ↦
    let vecs := decodeStream 4 (by decide) (WVec.ofList? 4) mem
    vecs.zipIdx.filterMap fun p ↦
      let idx := u.val * b + p.2
      let off := (p.1.toList.getD 0 z).val
      let sz := (p.1.toList.getD 1 z).val
      let pref := (p.1.toList.getD 2 z).val
      let b' := (p.1.toList.getD 3 z).val
      if h : idx + 1 = off + sz ∧ off / b < m then
        some (⟨off / b, h.2⟩, wvec2 (encodeNatWord w off) (encodeNatWord w (pref + b')))
      else none
  let p3 : MPCProtocol m (Fin (2 ^ w)) := (routeWVecMap emitEnd).withSaved 1
  let p4 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let (endW, combW) := unpackPair mem
    let endMsgs := decodeStream 2 (by decide) (WVec.ofList? 2) endW
    let comb := decodeStream 4 (by decide) (WVec.ofList? 4) combW
    let opts := comb.zipIdx.map fun p ↦
      let idx := u.val * b + p.2
      let off := (p.1.toList.getD 0 z).val
      let pref := (p.1.toList.getD 2 z).val
      if idx = off then
        let endPref := match endMsgs.find? fun msg ↦ decide ((msg.toList.getD 0 z).val = off) with
          | some msg => (msg.toList.getD 1 z).val
          | none => pref
        some (wvec2 (encodeNatWord w pref) (encodeNatWord w (endPref - pref)))
      else none
    packPair w (opts.flatMap (optWVecEnc w 2)) combW
  let p5 : MPCProtocol m (Fin (2 ^ w)) := (fwSegmentedFillWVec 2 m B L w).withSaved (2 * L + 4)
  let p6 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (fillW, combW) := unpackPair mem
    let filled := decodeStream 3 (by decide) (optWVecDec w 2) fillW
    let comb := decodeStream 4 (by decide) (WVec.ofList? 4) combW
    ((comb.zip filled).map fun q ↦
      let pref := (q.1.toList.getD 2 z).val
      match q.2 with
      | some v =>
          let prefOff := (v.toList.getD 0 z).val
          let tot := (v.toList.getD 1 z).val
          wvec2 (encodeNatWord w (pref - prefOff)) (encodeNatWord w tot)
      | none => WVec.zero w 2).flatMap WVec.toList
  have hinit_len : ∀ u, (init u).length ≤ 3 * b := fun u ↦ by
    dsimp only [init]; rw [length_flatMap_wvec]; have := distArray_length_le hb inVec u; omega
  -- Step 0: extract bits and pack with `init`.
  let st0 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w ((distArray b bit u).map (encodeNatWord w)) (init u)
  have hp0_run : p0.run init 1 = st0 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]; dsimp only [init, st0]
    rw [decodeStream_wvec (by decide)]
    congr 1
    rw [distArray_eq_drop_take hb, distArray_eq_drop_take hb, List.ofFn_eq_map, List.ofFn_eq_map,
      ← List.map_drop, ← List.map_drop, ← List.map_take, ← List.map_take, List.map_map,
      List.map_map]
    refine List.map_congr_left fun x _ ↦ ?_
    simp only [Function.comp_apply, inVec, wvec3_getD_2]
  have hp0_sp : p0.RespectsSpace init 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by have := hinit_len u; dsimp only [S, segBitScanSpace]; omega)
      (fun u ↦ by
        have h' := congrFun hp0_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st0, S, segBitScanSpace]; rw [packPair_length, List.length_map]
        have := distArray_length_le hb bit u; have := hinit_len u; omega)
  -- Step 1: global exclusive prefix scan of `bit`.
  have hscan := fwPrefixScanExclNat_correct_and_space hB hL hmL h2 hL_w hB_w
    (fun u ↦ distArray b bit u) (fun u ↦ distArray_length_le hb bit u) hbit_sum_lt
  let sScan := 4 * ((L + 1) * B + 1 + b)
  have hp1_res := MPCProtocol.withSaved_run_and_space h1
    (by dsimp only [sScan, S, segBitScanSpace] at hS_w ⊢; omega) hscan.2 hinit_len
  let scanVec : Fin n → WVec w 2 := fun x ↦
    wvec2 (encodeNatWord w (bit x)) (encodeNatWord w (globPref bit x.val))
  have hscan_eq : ∀ u,
      (fwPrefixScanExclNat m B L w).run (fun v ↦ (distArray b bit v).map (encodeNatWord w))
        (2 * L + 4) u = (distArray b scanVec u).flatMap WVec.toList := fun u ↦ by
    rw [hscan.1 u, distArray_scanExclNat_eq hb hn bit u]
    have hdt : distArray b scanVec u =
        (List.finRange (min b (n - u.val * b))).map fun off ↦
          scanVec ⟨u.val * b + off.val, by have := off.isLt; omega⟩ := by
      refine List.ext_getElem
        (by rw [distArray_length_min hb, List.length_map, List.length_finRange])
        fun i h1' h2' ↦ ?_
      simp only [distArray_eq_drop_take hb, List.getElem_take, List.getElem_drop,
        List.getElem_ofFn, List.getElem_map, List.getElem_finRange]
      rfl
    rw [hdt, List.flatMap_map, List.flatMap_map]
    refine List.flatMap_congr fun off _ ↦ ?_
    simp only [scanVec, wvec2_toList]
  let st1 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w ((distArray b scanVec u).flatMap WVec.toList) (init u)
  have hp1_run : p1.run st0 (2 * L + 6) = st1 := funext fun u ↦ by
    have h := hp1_res.1 u; rw [hscan_eq u] at h; exact h
  have hp1_sp : p1.RespectsSpace st0 (2 * L + 6) S :=
    MPCProtocol.respectsSpace_mono hp1_res.2 (by dsimp only [sScan, S, segBitScanSpace]; omega)
  -- Step 2: combine into `combVec : Fin n → WVec w 4`.
  let combVec : Fin n → WVec w 4 := fun x ↦
    wvec4 (encodeNatWord w (P.blockStart (P.blockOf x)))
      (encodeNatWord w P.sizes[(P.blockOf x).val])
      (encodeNatWord w (globPref bit x.val))
      (encodeNatWord w (bit x))
  let combW : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray b combVec u).flatMap WVec.toList
  have hcombW_len : ∀ u, (combW u).length ≤ 4 * b := fun u ↦ by
    dsimp only [combW]; rw [length_flatMap_wvec]; have := distArray_length_le hb combVec u; omega
  let st2 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (combW u) (combW u)
  have hp2_run : p2.run st1 1 = st2 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]; dsimp only [st1, st2, init]
    have hlen_sc : ((distArray b scanVec u).flatMap WVec.toList).length < 2 ^ w := by
      rw [length_flatMap_wvec]; have := distArray_length_le hb scanVec u
      dsimp only [S, segBitScanSpace] at hS_w; omega
    rw [unpackPair_packPair hlen_sc, decodeStream_wvec (by decide), decodeStream_wvec (by decide)]
    have hzip : ((distArray b inVec u).zip (distArray b scanVec u)).map (fun q ↦
        wvec4 (q.1.toList.getD 0 z) (q.1.toList.getD 1 z)
          (q.2.toList.getD 1 z) (q.1.toList.getD 2 z)) = distArray b combVec u := by
      refine List.ext_getElem (by
          rw [List.length_map, List.length_zip, distArray_length_min hb, distArray_length_min hb,
            distArray_length_min hb, min_self]) fun i h1' h2' ↦ ?_
      simp only [List.getElem_map, List.getElem_zip, distArray_eq_drop_take hb, List.getElem_take,
        List.getElem_drop, List.getElem_ofFn, inVec, scanVec, combVec, wvec3_getD_0, wvec3_getD_1,
        wvec3_getD_2, wvec2_getD_1]
    rw [hzip]
  have hp2_sp : p2.RespectsSpace st1 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [st1, S, segBitScanSpace]; rw [packPair_length, length_flatMap_wvec]
        have := distArray_length_le hb scanVec u; have := hinit_len u; omega)
      (fun u ↦ by
        have h' := congrFun hp2_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st2, S, segBitScanSpace]; rw [packPair_length]
        have := hcombW_len u; omega)
  -- Step 3: scatter block-end prefix sums to block start `off`.
  have hdiv_b : ∀ x : ℕ, x < n → x / b < m := fun x hx ↦
    Nat.div_lt_of_lt_mul (mul_comm m b ▸ lt_of_lt_of_le hx hn)
  have hemitEnd : ∀ u : Fin m,
      emitEnd u (combW u) = (distArray b (fun x : Fin n ↦
        let t := P.blockOf x
        let off := P.blockStart t
        let sz := P.sizes[t.val]
        if x.val + 1 = off + sz then
          some ((⟨off / b, hdiv_b off (lt_of_le_of_lt (P.blockOf_spec x).1 x.isLt)⟩ : Fin m),
            wvec2 (encodeNatWord w off) (encodeNatWord w (globPref bit (off + sz))))
        else none) u).filterMap id := fun u ↦ by
    dsimp only [emitEnd, combW]
    rw [decodeStream_wvec (by decide), distArray_zipIdx hb combVec u, distArray_eq_filterMap,
      List.filterMap_filterMap, List.filterMap_filterMap]
    refine List.filterMap_congr fun x _ ↦ ?_
    by_cases hd : x.val / b = u.val
    · have hx_eq : u.val * b + x.val % b = x.val := by
        rw [← hd, mul_comm]; exact Nat.div_add_mod x.val b
      have hsp := P.blockOf_spec x
      have hoff_lt : P.blockStart (P.blockOf x) < n := lt_of_le_of_lt hsp.1 x.isLt
      have hsz_le : P.sizes[(P.blockOf x).val] ≤ n := by
        have := P.blockStart_add_size_le (P.blockOf x); omega
      have hoff_w : P.blockStart (P.blockOf x) < 2 ^ w := lt_trans hoff_lt (by omega)
      have hsz_w : P.sizes[(P.blockOf x).val] < 2 ^ w := lt_of_le_of_lt hsz_le (by omega)
      have hbit_w : bit x < 2 ^ w := lt_of_le_of_lt (hbit x) (by omega)
      simp only [hd, ↓reduceIte, Option.bind_some, hx_eq, combVec, wvec4_getD_0, wvec4_getD_1,
        wvec4_getD_2, wvec4_getD_3, encodeNatWord_val hoff_w, encodeNatWord_val hsz_w,
        encodeNatWord_val (hglob_lt x.val), encodeNatWord_val hbit_w, id_eq]
      by_cases hend : x.val + 1 = P.blockStart (P.blockOf x) + P.sizes[(P.blockOf x).val]
      · have hdiv : P.blockStart (P.blockOf x) / b < m := hdiv_b _ hoff_lt
        have hgl : globPref bit x.val + bit x =
            globPref bit (P.blockStart (P.blockOf x) + P.sizes[(P.blockOf x).val]) := by
          rw [← hend]; exact (globPref_succ bit x).symm
        simp only [hend, hdiv, and_self, ↓reduceDIte, ↓reduceIte, hgl]
      · simp only [hend, false_and, ↓reduceDIte, ↓reduceIte]
    · simp [hd]
  let endRecv : Fin m → List (WVec w 2) := fun v ↦
    (List.finRange n).filterMap fun x : Fin n ↦
      let t := P.blockOf x
      let off := P.blockStart t
      let sz := P.sizes[t.val]
      if x.val + 1 = off + sz ∧ off / b = v.val then
        some (wvec2 (encodeNatWord w off) (encodeNatWord w (globPref bit (off + sz))))
      else none
  have hendRecv_eq : ∀ v : Fin m,
      ((List.finRange m).flatMap fun u ↦
        (emitEnd u (combW u)).filterMap fun p ↦ if p.1 = v then some p.2 else none) =
      endRecv v := fun v ↦ by
    simp_rw [hemitEnd]
    rw [← List.filterMap_flatMap]
    have hflat : ((List.finRange m).flatMap fun u ↦
        (distArray b (fun x : Fin n ↦
          let t := P.blockOf x
          let off := P.blockStart t
          let sz := P.sizes[t.val]
          if x.val + 1 = off + sz then
            some ((⟨off / b, hdiv_b off (lt_of_le_of_lt (P.blockOf_spec x).1 x.isLt)⟩ : Fin m),
              wvec2 (encodeNatWord w off) (encodeNatWord w (globPref bit (off + sz))))
          else none) u).filterMap id) =
        (List.finRange n).filterMap fun x : Fin n ↦
          let t := P.blockOf x
          let off := P.blockStart t
          let sz := P.sizes[t.val]
          if x.val + 1 = off + sz then
            some ((⟨off / b, hdiv_b off (lt_of_le_of_lt (P.blockOf_spec x).1 x.isLt)⟩ : Fin m),
              wvec2 (encodeNatWord w off) (encodeNatWord w (globPref bit (off + sz))))
          else none := by
      rw [← List.filterMap_flatMap, distArray_flatMap_eq hb hn, List.ofFn_eq_map,
        List.filterMap_map]
      rfl
    rw [hflat, List.filterMap_filterMap]
    refine List.filterMap_congr fun x _ ↦ ?_
    by_cases hend : x.val + 1 = P.blockStart (P.blockOf x) + P.sizes[(P.blockOf x).val]
    · by_cases hdv : P.blockStart (P.blockOf x) / b = v.val
      · simp [hend, hdv, Fin.ext_iff]
      · simp [hend, hdv, Fin.ext_iff]
    · simp [hend]
  have hendRecv_len : ∀ v : Fin m, (endRecv v).length ≤ b := fun v ↦ by
    dsimp only [endRecv]
    have hkey_eq : ((List.finRange n).filterMap fun x : Fin n ↦
        let t := P.blockOf x
        let off := P.blockStart t
        let sz := P.sizes[t.val]
        if x.val + 1 = off + sz ∧ off / b = v.val then
          some (wvec2 (encodeNatWord w off) (encodeNatWord w (globPref bit (off + sz))))
        else none).length =
      ((List.finRange n).filterMap fun x : Fin n ↦
        let t := P.blockOf x
        let off := P.blockStart t
        let sz := P.sizes[t.val]
        if x.val + 1 = off + sz ∧ off / b = v.val then
          some (⟨off % b, Nat.mod_lt _ hb⟩ : Fin b)
        else none).length := by
      generalize List.finRange n = l
      induction l with
      | nil => rfl
      | cons x tl ih =>
        by_cases hc : x.val + 1 = P.blockStart (P.blockOf x) + P.sizes[(P.blockOf x).val] ∧
            P.blockStart (P.blockOf x) / b = v.val
        · simp only [List.filterMap_cons, hc, and_self, ↓reduceIte, List.length_cons, ih]
        · simp only [List.filterMap_cons, hc, ↓reduceIte, ih]
    rw [hkey_eq]
    have hle := filterMap_flatMap_length_le_card (List.finRange n)
      (fun x : Fin n ↦
        let t := P.blockOf x
        let off := P.blockStart t
        let sz := P.sizes[t.val]
        if x.val + 1 = off + sz ∧ off / b = v.val then
          some (⟨off % b, Nat.mod_lt _ hb⟩ : Fin b)
        else none)
      (fun x₁ _ x₂ _ hEq hsome ↦ by
        by_cases hc1 : x₁.val + 1 = P.blockStart (P.blockOf x₁) + P.sizes[(P.blockOf x₁).val] ∧
            P.blockStart (P.blockOf x₁) / b = v.val
        · by_cases hc2 : x₂.val + 1 = P.blockStart (P.blockOf x₂) + P.sizes[(P.blockOf x₂).val] ∧
              P.blockStart (P.blockOf x₂) / b = v.val
          · simp only [hc1, hc2, and_self, ↓reduceIte, Option.some.injEq, Fin.ext_iff] at hEq
            have hoff_eq : P.blockStart (P.blockOf x₁) = P.blockStart (P.blockOf x₂) := by
              rw [← Nat.div_add_mod (P.blockStart (P.blockOf x₁)) b,
                ← Nat.div_add_mod (P.blockStart (P.blockOf x₂)) b, hc1.2, hc2.2, hEq]
            have ht_eq : P.blockOf x₁ = P.blockOf x₂ := by
              have h1_lt : P.blockStart (P.blockOf x₁) <
                  P.blockStart (P.blockOf x₁) + P.sizes[(P.blockOf x₁).val] := by
                have := P.blockOf_spec x₁; omega
              have h2_lt : P.blockStart (P.blockOf x₂) <
                  P.blockStart (P.blockOf x₂) + P.sizes[(P.blockOf x₂).val] := by
                have := P.blockOf_spec x₂; omega
              let sPt : Fin n :=
                ⟨P.blockStart (P.blockOf x₁), lt_of_le_of_lt (P.blockOf_spec x₁).1 x₁.isLt⟩
              exact (P.existsUnique_block sPt).unique
                ⟨le_rfl, h1_lt⟩ ⟨by dsimp only [sPt]; omega, by dsimp only [sPt]; omega⟩
            exact Fin.ext (by
              have h1' := hc1.1; have h2' := hc2.1; simp only [ht_eq] at h1'; omega)
          · simp only [hc1, hc2, and_self, ↓reduceIte, reduceCtorEq] at hEq
        · simp only [hc1, ↓reduceIte, Option.isSome_none, Bool.false_eq_true] at hsome)
      (List.nodup_finRange n)
    simpa using hle
  have hroute_sp : (routeWVecMap emitEnd).RespectsSpace combW 1 (4 * b) :=
    routeWVecMap_respectsSpace emitEnd combW (4 * b) hcombW_len
      (fun u ↦ by
        rw [hemitEnd u]
        have hle : ((distArray b (fun x : Fin n ↦
          let t := P.blockOf x
          let off := P.blockStart t
          let sz := P.sizes[t.val]
          if x.val + 1 = off + sz then
            some ((⟨off / b, hdiv_b off (lt_of_le_of_lt (P.blockOf_spec x).1 x.isLt)⟩ : Fin m),
              wvec2 (encodeNatWord w off) (encodeNatWord w (globPref bit (off + sz))))
          else none) u).filterMap id).length ≤ b :=
          le_trans (List.length_filterMap_le ..) (distArray_length_le hb _ u)
        omega)
      (fun v ↦ by rw [hendRecv_eq v]; have := hendRecv_len v; omega)
  have hp3_res := MPCProtocol.withSaved_run_and_space h1
    (by dsimp only [S, segBitScanSpace] at hS_w; omega) hroute_sp hcombW_len
  let st3 : Fin m → List (Fin (2 ^ w)) := fun v ↦
    packPair w ((endRecv v).flatMap WVec.toList) (combW v)
  have hp3_run : p3.run st2 3 = st3 := funext fun v ↦ by
    have h := hp3_res.1 v
    rw [routeWVecMap_run, hendRecv_eq v] at h
    exact h
  have hp3_sp : p3.RespectsSpace st2 3 S :=
    MPCProtocol.respectsSpace_mono hp3_res.2 (by dsimp only [S, segBitScanSpace]; omega)
  -- Step 4: at every block start `x = blockStart t`, emit `some (wvec2 pref[off] tot[t])`.
  let valAtStart : Fin P.sizes.length → WVec w 2 := fun t ↦
    wvec2 (encodeNatWord w (globPref bit (P.blockStart t)))
      (encodeNatWord w (segTotal P bit t))
  let optFn : Fin n → Option (WVec w 2) := fun x ↦
    if x.val = P.blockStart (P.blockOf x) then some (valAtStart (P.blockOf x)) else none
  let st4 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w ((distArray b optFn u).flatMap (optWVecEnc w 2)) (combW u)
  have hendRecv_find : ∀ (u : Fin m) (x : Fin n), x.val / b = u.val →
      x.val = P.blockStart (P.blockOf x) →
      (endRecv u).find? (fun msg ↦ decide ((msg.toList.getD 0 z).val = x.val)) =
        some (wvec2 (encodeNatWord w x.val)
          (encodeNatWord w (globPref bit (P.blockStart (P.blockOf x) +
            P.sizes[(P.blockOf x).val])))) := by
    intro u x hdiv hx_start
    let t := P.blockOf x
    have hsp := P.blockOf_spec x
    have hsz_pos : 0 < P.sizes[t.val] := by dsimp only [t] at *; omega
    let xEnd : Fin n := P.globalIdx t ⟨P.sizes[t.val] - 1, by omega⟩
    have hxEnd_blk : P.blockOf xEnd = t := P.blockOf_globalIdx t _
    have hxEnd_val : xEnd.val + 1 = P.blockStart t + P.sizes[t.val] := by
      dsimp only [xEnd]; rw [BlockPartition.globalIdx_val]; dsimp only [Fin.val_mk]; omega
    cases hf : (endRecv u).find? (fun msg ↦ decide ((msg.toList.getD 0 z).val = x.val)) with
    | none =>
      have hmem : wvec2 (encodeNatWord w x.val)
          (encodeNatWord w (globPref bit (P.blockStart t + P.sizes[t.val]))) ∈ endRecv u := by
        dsimp only [endRecv]; rw [List.mem_filterMap]
        refine ⟨xEnd, List.mem_finRange xEnd, ?_⟩
        simp only [hxEnd_blk]
        have hc : xEnd.val + 1 = P.blockStart t + P.sizes[t.val] ∧ P.blockStart t / b = u.val :=
          ⟨hxEnd_val, by rw [← hx_start]; exact hdiv⟩
        simp only [hc, and_self, ↓reduceIte]
        rw [← hx_start]
      have hfalse := List.find?_eq_none.mp hf _ hmem
      rw [wvec2_getD_0, encodeNatWord_val (lt_trans x.isLt (by omega))] at hfalse
      simp at hfalse
    | some msg =>
      have hmem := List.mem_of_find?_eq_some hf
      have hkey : (msg.toList.getD 0 z).val = x.val := by
        have := List.find?_some hf; simpa using this
      dsimp only [endRecv] at hmem; rw [List.mem_filterMap] at hmem
      rcases hmem with ⟨y, _, hy⟩
      split_ifs at hy with hc
      cases hy
      have hy_off_lt : P.blockStart (P.blockOf y) < n := lt_of_le_of_lt (P.blockOf_spec y).1 y.isLt
      rw [wvec2_getD_0, encodeNatWord_val (lt_trans hy_off_lt (by omega))] at hkey
      have ht_eq : P.blockOf y = t := by
        have hsy := P.blockOf_spec y
        exact (P.existsUnique_block x).unique
          ⟨by omega, by omega⟩ ⟨hsp.1, hsp.2.1⟩
      simp only [ht_eq]; rw [← hx_start]
  have hp4_run : p4.run st3 1 = st4 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]; dsimp only [st3, st4, combW]
    have hlen_end : ((endRecv u).flatMap WVec.toList).length < 2 ^ w := by
      rw [length_flatMap_wvec]; have := hendRecv_len u
      dsimp only [S, segBitScanSpace] at hS_w; omega
    rw [unpackPair_packPair hlen_end, decodeStream_wvec (by decide), decodeStream_wvec (by decide)]
    congr 1; congr 1
    rw [distArray_zipIdx hb combVec u, distArray_eq_filterMap, List.map_filterMap]
    refine List.filterMap_congr fun x _ ↦ ?_
    by_cases hd : x.val / b = u.val
    · have hx_eq : u.val * b + x.val % b = x.val := by
        rw [← hd, mul_comm]; exact Nat.div_add_mod x.val b
      have hsp := P.blockOf_spec x
      have hoff_lt : P.blockStart (P.blockOf x) < n := lt_of_le_of_lt hsp.1 x.isLt
      have hoff_w : P.blockStart (P.blockOf x) < 2 ^ w := lt_trans hoff_lt (by omega)
      simp only [hd, ↓reduceIte, Option.map_some, hx_eq, combVec, wvec4_getD_0, wvec4_getD_2,
        encodeNatWord_val hoff_w, encodeNatWord_val (hglob_lt x.val), optFn]
      by_cases hst : x.val = P.blockStart (P.blockOf x)
      · have hf := hendRecv_find u x hd hst
        rw [hst] at hf
        simp only [hst, ↓reduceIte, hf]
        rw [wvec2_getD_1, encodeNatWord_val (hglob_lt _), globPref_blockEnd_eq P bit (P.blockOf x),
          Nat.add_sub_cancel_left]
      · simp only [hst, ↓reduceIte]
    · simp [hd]
  have hopt_len : ∀ u : Fin m,
      ((distArray b optFn u).flatMap (optWVecEnc w 2)).length ≤ 3 * b := fun u ↦ by
    have hlen_enc : ∀ l : List (Option (WVec w 2)),
        (l.flatMap (optWVecEnc w 2)).length = 3 * l.length := fun l ↦ by
      induction l with | nil => simp | cons o tl ih => simp [optWVecEnc_length, ih]; ring
    rw [hlen_enc]; have := distArray_length_le hb optFn u; omega
  have hp4_sp : p4.RespectsSpace st3 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [st3, S, segBitScanSpace]; rw [packPair_length, length_flatMap_wvec]
        have := hendRecv_len u; have := hcombW_len u; omega)
      (fun u ↦ by
        have h' := congrFun hp4_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st4, S, segBitScanSpace]; rw [packPair_length]
        have := hopt_len u; have := hcombW_len u; omega)
  -- Step 5: `fwSegmentedFillWVec 2` broadcasts `(pref[off], tot[t])` across each block.
  have hfill := fwSegmentedFillWVec_correct_and_space (k := 2) hB hL hmL h2 hL_w hB_w
    (fun u ↦ distArray b optFn u) (fun u ↦ distArray_length_le hb optFn u)
  let sFill := 9 * ((L + 1) * B + 1 + b)
  have hp5_res := MPCProtocol.withSaved_run_and_space h1
    (by dsimp only [sFill, S, segBitScanSpace] at hS_w ⊢; omega) hfill.2 hcombW_len
  let fillOpt : Fin n → Option (WVec w 2) := fun x ↦ some (valAtStart (P.blockOf x))
  let st5 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w ((distArray b fillOpt u).flatMap (optWVecEnc w 2)) (combW u)
  have hfill_eq : ∀ u : Fin m,
      (fwSegmentedFillWVec 2 m B L w).run
        (fun v ↦ (distArray b optFn v).flatMap (optWVecEnc w 2)) (2 * L + 4) u =
      (distArray b fillOpt u).flatMap (optWVecEnc w 2) := fun u ↦ by
    rw [hfill.1 u]
    have hmap := distArray_segmentedFill_eq hb hn P valAtStart u
    have hfm : ((scanListIncl lastSomeOp
        (rangeProd lastSomeOp none
          (fun v : Fin m ↦ (distArray b optFn v).foldl lastSomeOp none) 0 u.val)
        (distArray b optFn u)).flatMap fun p ↦ optWVecEnc w 2 p.2) =
        ((scanListIncl lastSomeOp
          (rangeProd lastSomeOp none
            (fun v : Fin m ↦ (distArray b optFn v).foldl lastSomeOp none) 0 u.val)
          (distArray b optFn u)).map Prod.snd).flatMap (optWVecEnc w 2) := by
      rw [List.flatMap_map]
    rw [hfm, hmap]
  have hp5_run : p5.run st4 (2 * L + 6) = st5 := funext fun u ↦ by
    have h := hp5_res.1 u; rw [hfill_eq u] at h; exact h
  have hp5_sp : p5.RespectsSpace st4 (2 * L + 6) S :=
    MPCProtocol.respectsSpace_mono hp5_res.2 (by dsimp only [sFill, S, segBitScanSpace]; omega)
  -- Step 6: subtract `prefOff` locally to recover `(segExclRank, segTotal)`.
  have hfill_len :
      ∀ u : Fin m, ((distArray b fillOpt u).flatMap (optWVecEnc w 2)).length ≤ 3 * b := fun u ↦ by
    have hlen_enc : ∀ l : List (Option (WVec w 2)),
        (l.flatMap (optWVecEnc w 2)).length = 3 * l.length := fun l ↦ by
      induction l with | nil => simp | cons o tl ih => simp [optWVecEnc_length, ih]; ring
    rw [hlen_enc]; have := distArray_length_le hb fillOpt u; omega
  have hp6_run :
      p6.run st5 1 = fun u ↦ (distArray b outVec u).flatMap WVec.toList := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]; dsimp only [st5, combW]
    have hlen_f : ((distArray b fillOpt u).flatMap (optWVecEnc w 2)).length < 2 ^ w := by
      have := hfill_len u; dsimp only [S, segBitScanSpace] at hS_w; omega
    rw [unpackPair_packPair hlen_f, decodeStream_wvec (by decide)]
    have hdec_f : decodeStream 3 (by decide) (optWVecDec w 2)
        ((distArray b fillOpt u).flatMap (optWVecEnc w 2)) = distArray b fillOpt u :=
      decodeStream_flatMap_enc_of_good 3 (by decide) (fun _ ↦ True)
        (optWVecEnc w 2) (optWVecDec w 2) (optWVecEnc_length w 2)
        (fun o _ ↦ optWVecDec_optWVecEnc h1 o) _ (fun _ _ ↦ trivial)
    rw [hdec_f]; congr 1
    refine List.ext_getElem (by
        rw [List.length_map, List.length_zip, distArray_length_min hb, distArray_length_min hb,
          distArray_length_min hb, min_self]) fun i h1' h2' ↦ ?_
    simp only [List.getElem_map, List.getElem_zip, distArray_eq_drop_take hb, List.getElem_take,
      List.getElem_drop, List.getElem_ofFn, combVec, fillOpt, valAtStart, outVec, wvec4_getD_2,
      wvec2_getD_0, wvec2_getD_1]
    let x : Fin n := ⟨u.val * b + i, by
      have hi : i < min b (n - u.val * b) := by
        simpa [distArray_length_min hb] using h2'
      omega⟩
    have htot_lt : segTotal P bit (P.blockOf x) < 2 ^ w := by
      have h1' := segTotal_le_size P bit hbit (P.blockOf x)
      have h2' := P.blockStart_add_size_le (P.blockOf x)
      omega
    rw [encodeNatWord_val (hglob_lt x.val),
      encodeNatWord_val (hglob_lt (P.blockStart (P.blockOf x))),
      encodeNatWord_val htot_lt, globPref_block_eq P bit x, Nat.add_sub_cancel_left]
  have hp6_sp : p6.RespectsSpace st5 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [st5, S, segBitScanSpace]; rw [packPair_length]
        have := hfill_len u; have := hcombW_len u; omega)
      (fun u ↦ by
        have h' := congrFun hp6_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        rw [length_flatMap_wvec]; have := distArray_length_le hb outVec u
        dsimp only [S, segBitScanSpace]; omega)
  have hR : segBitScanRounds L = 1 + ((2 * L + 6) + (1 + (3 + (1 + ((2 * L + 6) + 1))))) := by
    dsimp only [segBitScanRounds]; omega
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [hR]; unfold segBitScanProto
    change (p0.seq 1 (p1.seq (2 * L + 6)
      (p2.seq 1 (p3.seq 3 (p4.seq 1 (p5.seq (2 * L + 6) p6)))))).run init _ u = _
    rw [MPCProtocol.run_seq, hp0_run, MPCProtocol.run_seq, hp1_run, MPCProtocol.run_seq, hp2_run,
      MPCProtocol.run_seq, hp3_run, MPCProtocol.run_seq, hp4_run, MPCProtocol.run_seq, hp5_run,
      hp6_run]
  · rw [hR]; unfold segBitScanProto
    change (p0.seq 1 (p1.seq (2 * L + 6)
      (p2.seq 1 (p3.seq 3 (p4.seq 1 (p5.seq (2 * L + 6) p6)))))).RespectsSpace init _ S
    refine MPCProtocol.respectsSpace_seq hp0_sp ?_
    rw [hp0_run]; refine MPCProtocol.respectsSpace_seq hp1_sp ?_
    rw [hp1_run]; refine MPCProtocol.respectsSpace_seq hp2_sp ?_
    rw [hp2_run]; refine MPCProtocol.respectsSpace_seq hp3_sp ?_
    rw [hp3_run]; refine MPCProtocol.respectsSpace_seq hp4_sp ?_
    rw [hp4_run]; refine MPCProtocol.respectsSpace_seq hp5_sp ?_
    rw [hp5_run]; exact hp6_sp

end SegBitScanProto

end Papers.arxiv_2404_13486
