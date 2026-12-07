module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Dawes, "Selective algorithm processing
   of subset sum distributions", arXiv:2409.11076, https://arxiv.org/abs/2409.11076. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Finset.Max
import Mathlib.Data.Multiset.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Selective Algorithm Processing of Subset Sum Distributions

This module formalizes the core problem setting, bin partition layout, array-backed doubly linked
list of uncomputed sums, per-bin summary records, and selective system state from Sections 1–3 of
Nick Dawes, *"Selective Algorithm Processing of Subset Sum Distributions"* (`arXiv:2409.11076`).

## Main definitions

- `HasSubsetSum`: exact subset-sum decision predicate over Mathlib's canonical `Multiset ℕ`
  (`main.tex:15,28`).
- `achievableSums`: computable set of achievable nonempty subset sums in `1..T`, proved equivalent
  to `HasSubsetSum (v : Multiset ℕ) x`.
- `BinConfig`: partition of `1..T` into `g` contiguous nonempty bins of width `l` (with the last
  bin capped at `T`, `main.tex:52-65`).
- `UncomputedList`: array-backed doubly linked list of uncomputed sums with `O(1)` removal and
  bidirectional traversal (`main.tex:45,87,108,110,150`).
- `BinSummary` and `SelectiveState`: per-bin metadata and full dynamic-programming state
  (`main.tex:33,58-65,77-88`).

## Main results

- `hasSubsetSum_coe_iff_sublist`: equivalence between sub-multiset sums and list sublists.
- `mem_achievableSums_iff` and `achievableSums_perm`: exact characterization and permutation
  invariance justifying sorting the input multiset (`main.tex:45`).
- `BinConfig.sdp_bin_span_le_one`: any shifted bin range `[a1, a2]` spans at most two adjacent
  bins (`b2 ≤ b1 + 1`), justifying Section 3.1.5 (`main.tex:102-110`).
- `UncomputedList.consistent_remove`, `walkDown_nodup_and_mem`, `walkUp_nodup_and_mem`: `O(1)`
  deletion and exact range-traversal correctness of the uncomputed doubly linked list.
-/

public section

namespace Papers.arxiv_2409_11076

open scoped List

/-! ### Subset sum problem & achievable sums -/

/-- Exact decision predicate for the multiset subset sum problem (`main.tex:15,28`): there exists
a sub-multiset `s ≤ m` whose elements sum to `T`. -/
@[expose] def HasSubsetSum (m : Multiset ℕ) (T : ℕ) : Prop :=
  ∃ s ≤ m, s.sum = T

/-- Sub-multiset subset sum on a list `v` is equivalent to finding a sublist `s <+ v` summing to
`T`. -/
theorem hasSubsetSum_coe_iff_sublist {v : List ℕ} {T : ℕ} :
    HasSubsetSum (v : Multiset ℕ) T ↔ ∃ s, s <+ v ∧ s.sum = T := by
  unfold HasSubsetSum
  constructor
  · rintro ⟨s, hs, hsum⟩
    induction s using Quot.inductionOn with
    | _ l =>
      have hsubp : l <+~ v := Multiset.coe_le.1 hs
      obtain ⟨l', hl'perm, hl'sub⟩ := hsubp
      refine ⟨l', hl'sub, ?_⟩
      have hpermSum : l'.sum = l.sum := hl'perm.sum_eq
      simpa using hpermSum.trans hsum
  · rintro ⟨s, hs, hsum⟩
    exact ⟨(s : Multiset ℕ), Multiset.coe_le.2 hs.subperm, by simpa using hsum⟩

/-- Single-item subset-sum transition on achievable sums in `1..T`. -/
@[expose] def stepSums (T : ℕ) (S : Finset ℕ) (a : ℕ) : Finset ℕ :=
  (S ∪ insert a (S.image (· + a))).filter (fun x => 1 ≤ x ∧ x ≤ T)

/-- Computable finite set of all achievable nonempty subset sums in `1..T` for input list `v`. -/
@[expose] def achievableSums (v : List ℕ) (T : ℕ) : Finset ℕ :=
  v.foldl (stepSums T) ∅

theorem mem_stepSums_iff {T a x : ℕ} {S : Finset ℕ} :
    x ∈ stepSums T S a ↔
      1 ≤ x ∧ x ≤ T ∧ (x ∈ S ∨ x = a ∨ ∃ y ∈ S, y + a = x) := by
  simp only [stepSums, Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_image]
  tauto

@[simp] theorem achievableSums_nil (T : ℕ) : achievableSums [] T = ∅ := rfl

theorem achievableSums_append_singleton (v : List ℕ) (a T : ℕ) :
    achievableSums (v ++ [a]) T = stepSums T (achievableSums v T) a := by
  simp [achievableSums]

theorem achievableSums_subset_Icc (v : List ℕ) (T : ℕ) :
    achievableSums v T ⊆ Finset.Icc 1 T := by
  induction v using List.reverseRecOn with
  | nil => simp [achievableSums]
  | append_singleton v a _ =>
    intro x hx
    rw [achievableSums_append_singleton, mem_stepSums_iff] at hx
    exact Finset.mem_Icc.2 ⟨hx.1, hx.2.1⟩

theorem card_achievableSums_le (v : List ℕ) (T : ℕ) :
    (achievableSums v T).card ≤ T := by
  calc (achievableSums v T).card
      ≤ (Finset.Icc 1 T).card := Finset.card_le_card (achievableSums_subset_Icc v T)
    _ = T := by simp

/-- Exact semantic characterization of `achievableSums v T` in terms of `HasSubsetSum`. -/
theorem mem_achievableSums_iff {v : List ℕ} {T x : ℕ} :
    x ∈ achievableSums v T ↔
      1 ≤ x ∧ x ≤ T ∧ HasSubsetSum (v : Multiset ℕ) x := by
  induction v using List.reverseRecOn generalizing x with
  | nil =>
    rw [achievableSums_nil, hasSubsetSum_coe_iff_sublist]
    constructor
    · intro hx; exact (Finset.notMem_empty _ hx).elim
    · rintro ⟨hx1, _, s, hs, hsum⟩
      rw [List.sublist_nil.1 hs] at hsum
      simp at hsum
      omega
  | append_singleton v a ih =>
    rw [achievableSums_append_singleton, mem_stepSums_iff, hasSubsetSum_coe_iff_sublist]
    constructor
    · rintro ⟨hx1, hxT, h | hEq | ⟨y, hy, rfl⟩⟩
      · obtain ⟨_, _, hmem⟩ := ih.1 h
        obtain ⟨s, hs, hsum⟩ := hasSubsetSum_coe_iff_sublist.1 hmem
        exact ⟨hx1, hxT, s, hs.trans (List.sublist_append_left v [a]), hsum⟩
      · subst hEq
        exact ⟨hx1, hxT, [x], List.sublist_append_right v [x], by simp⟩
      · obtain ⟨_, _, hmem⟩ := ih.1 hy
        obtain ⟨s, hs, hsum⟩ := hasSubsetSum_coe_iff_sublist.1 hmem
        exact ⟨hx1, hxT, s ++ [a], hs.append (List.Sublist.refl [a]), by simp [hsum]⟩
    · rintro ⟨hx1, hxT, s, hs, hsum⟩
      refine ⟨hx1, hxT, ?_⟩
      obtain ⟨s₁, s₂, rfl, hs₁, hs₂⟩ := List.sublist_append_iff.1 hs
      rcases List.sublist_singleton.1 hs₂ with rfl | rfl
      · left
        rw [List.append_nil] at hsum
        exact ih.2 ⟨hx1, hxT, hasSubsetSum_coe_iff_sublist.2 ⟨s₁, hs₁, hsum⟩⟩
      · simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero] at hsum
        by_cases h0 : s₁.sum = 0
        · right; left; omega
        · right; right
          refine ⟨s₁.sum, ih.2 ⟨by omega, by omega,
            hasSubsetSum_coe_iff_sublist.2 ⟨s₁, hs₁, rfl⟩⟩, hsum⟩

/-- Target membership equivalence: for `T > 0`, `T` is in `achievableSums v T` iff
`HasSubsetSum (v : Multiset ℕ) T`. -/
theorem target_mem_achievableSums_iff {v : List ℕ} {T : ℕ} (hT : 0 < T) :
    T ∈ achievableSums v T ↔ HasSubsetSum (v : Multiset ℕ) T := by
  rw [mem_achievableSums_iff]
  exact ⟨fun h => h.2.2, fun h => ⟨hT, le_rfl, h⟩⟩

/-- Permutation invariance of achievable subset sums, justifying sorting the input multiset
low-to-high at initialization (`main.tex:45`). -/
theorem achievableSums_perm {v w : List ℕ} (h : v.Perm w) (T : ℕ) :
    achievableSums v T = achievableSums w T := by
  ext x
  simp only [mem_achievableSums_iff]
  have hcoe : (v : Multiset ℕ) = (w : Multiset ℕ) := Quot.sound h
  rw [hcoe]

theorem achievableSums_take_succ {v : List ℕ} {T k : ℕ} (hk : k < v.length) :
    achievableSums (v.take (k + 1)) T = stepSums T (achievableSums (v.take k) T) v[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    achievableSums_append_singleton]

theorem achievableSums_take_mono {v : List ℕ} {T k m : ℕ} (hkm : k ≤ m) :
    achievableSums (v.take k) T ⊆ achievableSums (v.take m) T := by
  intro x hx
  rw [mem_achievableSums_iff, hasSubsetSum_coe_iff_sublist] at hx ⊢
  obtain ⟨hx1, hxT, s, hs, hsum⟩ := hx
  have htake : v.take k <+ v.take m := by
    have : v.take k = (v.take m).take k := by simp [List.take_take, Nat.min_eq_left hkm]
    rw [this]
    exact List.take_sublist k (v.take m)
  exact ⟨hx1, hxT, s, hs.trans htake, hsum⟩

theorem hasSubsetSum_perm_iff {v w : List ℕ} (h : v.Perm w) (T : ℕ) :
    HasSubsetSum (v : Multiset ℕ) T ↔ HasSubsetSum (w : Multiset ℕ) T := by
  have hcoe : (v : Multiset ℕ) = (w : Multiset ℕ) := Quot.sound h
  rw [hcoe]

/-! ### Bin configuration and two-bin span theorem (§3.1.1, §3.1.5) -/

/-- Configuration partitioning `1..target` into `numBins` contiguous nonempty bins of width
`binSize`, with the last bin covering `((numBins - 1) * binSize + 1) .. target`
(`main.tex:52-65`). -/
@[ext]
structure BinConfig where
  /-- Target sum `T`. -/
  target : ℕ
  /-- Number of bins `g`. -/
  numBins : ℕ
  /-- Nominal bin width `l`. -/
  binSize : ℕ
  /-- Positivity of the target sum `T`. -/
  target_pos : 0 < target
  /-- Positivity of the bin count `g`. -/
  numBins_pos : 0 < numBins
  /-- Positivity of the nominal bin width `l`. -/
  binSize_pos : 0 < binSize
  /-- The last bin starts strictly below or at `target`. -/
  last_nonempty : (numBins - 1) * binSize < target

namespace BinConfig

/-- Standard bin configuration with `l = T / g` for `1 ≤ g ≤ T` (`main.tex:54`). -/
@[expose] def mkStandard (T g : ℕ) (hT : 0 < T) (hg : 0 < g) (hgT : g ≤ T) : BinConfig where
  target := T
  numBins := g
  binSize := T / g
  target_pos := hT
  numBins_pos := hg
  binSize_pos := Nat.div_pos hgT hg
  last_nonempty := by
    have hmul : g * (T / g) ≤ T := Nat.mul_div_le T g
    have hpos : 0 < T / g := Nat.div_pos hgT hg
    have hsub : (g - 1) * (T / g) + (T / g) = g * (T / g) := by
      cases g with
      | zero => omega
      | succ m => simp [Nat.succ_mul]
    omega

/-- Paper-parameterized bin configuration (`main.tex:45,54`): targets `g = k * n` bins while
respecting a minimum nominal bin width `minLen` (`l = 500` in testing) and clamping `1 ≤ g ≤ T`. -/
@[expose] def mkPaper (T n k minLen : ℕ) (hT : 0 < T) : BinConfig :=
  let gCap := max 1 (T / max 1 minLen)
  let g := max 1 (min (k * n) gCap)
  have hg : 0 < g := by omega
  have hgT : g ≤ T := by
    have hdiv : T / max 1 minLen ≤ T := Nat.div_le_self T _
    omega
  mkStandard T g hT hg hgT

/-- Lower endpoint `(j) * l + 1` of 0-indexed bin `j` (`main.tex:55`). -/
@[expose] def lo (cfg : BinConfig) (j : Fin cfg.numBins) : ℕ :=
  j.val * cfg.binSize + 1

/-- Upper endpoint of 0-indexed bin `j`: `(j + 1) * l` for non-last bins and `T` for the last
bin (`main.tex:55`). -/
@[expose] def hi (cfg : BinConfig) (j : Fin cfg.numBins) : ℕ :=
  if j.val + 1 < cfg.numBins then (j.val + 1) * cfg.binSize else cfg.target

/-- Contiguous interval of sums owned by bin `j` (`main.tex:55`). -/
@[expose] def binRange (cfg : BinConfig) (j : Fin cfg.numBins) : Finset ℕ :=
  Finset.Icc (cfg.lo j) (cfg.hi j)

/-- Bin index owning sum `x ∈ 1..T` (`main.tex:83,106`). -/
@[expose] def binOf (cfg : BinConfig) (x : ℕ) : Fin cfg.numBins :=
  ⟨min ((x - 1) / cfg.binSize) (cfg.numBins - 1), by
    have h := cfg.numBins_pos
    omega⟩

theorem lo_pos (cfg : BinConfig) (j : Fin cfg.numBins) : 1 ≤ cfg.lo j := by
  rw [lo]
  exact Nat.succ_pos (j.val * cfg.binSize)

theorem hi_le_target (cfg : BinConfig) (j : Fin cfg.numBins) : cfg.hi j ≤ cfg.target := by
  unfold hi
  split_ifs with h
  · have hle : j.val + 1 ≤ cfg.numBins - 1 := by omega
    have hmul : (j.val + 1) * cfg.binSize ≤ (cfg.numBins - 1) * cfg.binSize :=
      Nat.mul_le_mul_right cfg.binSize hle
    have := cfg.last_nonempty
    omega
  · exact le_rfl

theorem lo_le_hi (cfg : BinConfig) (j : Fin cfg.numBins) : cfg.lo j ≤ cfg.hi j := by
  unfold lo hi
  split_ifs with h
  · have := cfg.binSize_pos
    nlinarith
  · have hEq : j.val = cfg.numBins - 1 := by omega
    rw [hEq]
    have := cfg.last_nonempty
    omega

theorem binRange_nonempty (cfg : BinConfig) (j : Fin cfg.numBins) :
    (cfg.binRange j).Nonempty :=
  ⟨cfg.lo j, Finset.mem_Icc.2 ⟨le_rfl, cfg.lo_le_hi j⟩⟩

theorem binRange_subset_Icc (cfg : BinConfig) (j : Fin cfg.numBins) :
    cfg.binRange j ⊆ Finset.Icc 1 cfg.target := by
  intro x hx
  rw [binRange, Finset.mem_Icc] at hx
  exact Finset.mem_Icc.2 ⟨le_trans (cfg.lo_pos j) hx.1, le_trans hx.2 (cfg.hi_le_target j)⟩

/-- Membership characterization for `binRange j` via its endpoints `lo j` and `hi j`. -/
theorem mem_binRange_iff {cfg : BinConfig} {j : Fin cfg.numBins} {x : ℕ} :
    x ∈ cfg.binRange j ↔ cfg.lo j ≤ x ∧ x ≤ cfg.hi j :=
  Finset.mem_Icc

/-- Strictly earlier bins have upper endpoint strictly below strictly later bins' lower endpoint. -/
theorem hi_lt_lo_of_lt {cfg : BinConfig} {b₁ b₂ : Fin cfg.numBins} (h : b₁.val < b₂.val) :
    cfg.hi b₁ < cfg.lo b₂ := by
  unfold hi lo
  have hb₁_lt : b₁.val + 1 < cfg.numBins := by omega
  simp only [hb₁_lt, ↓reduceIte]
  have hmul : (b₁.val + 1) * cfg.binSize ≤ b₂.val * cfg.binSize :=
    Nat.mul_le_mul_right cfg.binSize (by omega)
  omega

/-- Every non-last bin has cardinality equal to the nominal width `cfg.binSize`. -/
theorem card_binRange_of_lt {cfg : BinConfig} {j : Fin cfg.numBins} (hj : j.val + 1 < cfg.numBins) :
    (cfg.binRange j).card = cfg.binSize := by
  rw [binRange, Nat.card_Icc]
  unfold lo hi
  simp only [hj, ↓reduceIte]
  have hmul : (j.val + 1) * cfg.binSize = j.val * cfg.binSize + cfg.binSize := by ring
  omega

/-- Offsetting the lower endpoint of a non-last bin by `t < binSize` stays inside `binRange j`. -/
theorem lo_add_mem_binRange_of_lt {cfg : BinConfig} {j : Fin cfg.numBins}
    (hj : j.val + 1 < cfg.numBins) {t : ℕ} (ht : t < cfg.binSize) :
    cfg.lo j + t ∈ cfg.binRange j := by
  rw [binRange, Finset.mem_Icc]
  unfold lo hi
  simp only [hj, ↓reduceIte]
  have hmul : (j.val + 1) * cfg.binSize = j.val * cfg.binSize + cfg.binSize := by ring
  omega

/-- When `cfg.binSize` is even, every bin's lower endpoint `j * l + 1` is odd. -/
theorem lo_mod_two_of_even {cfg : BinConfig} (heven : 2 ∣ cfg.binSize) (j : Fin cfg.numBins) :
    cfg.lo j % 2 = 1 := by
  obtain ⟨m, hm⟩ := heven
  unfold lo
  rw [hm]
  have hmul : j.val * (2 * m) = 2 * (j.val * m) := by ring
  omega

theorem mem_binRange_iff_binOf {cfg : BinConfig} {x : ℕ} (hx1 : 1 ≤ x) (hxT : x ≤ cfg.target)
    (j : Fin cfg.numBins) :
    x ∈ cfg.binRange j ↔ j = cfg.binOf x := by
  rw [binRange, Finset.mem_Icc, Fin.ext_iff]
  unfold lo hi binOf
  have hl := cfg.binSize_pos
  have hg := cfg.numBins_pos
  have hlast := cfg.last_nonempty
  constructor
  · rintro ⟨hlo, hhi⟩
    split_ifs at hhi with hj
    · have hdiv : (x - 1) / cfg.binSize = j.val := by
        have hge : j.val ≤ (x - 1) / cfg.binSize := by
          rw [Nat.le_div_iff_mul_le hl]; omega
        have hlt : (x - 1) / cfg.binSize < j.val + 1 := by
          rw [Nat.div_lt_iff_lt_mul hl]
          have : (j.val + 1) * cfg.binSize = j.val * cfg.binSize + cfg.binSize := by ring
          omega
        omega
      have : j.val ≤ cfg.numBins - 1 := by omega
      simp [hdiv, Nat.min_eq_left this]
    · have hjEq : j.val = cfg.numBins - 1 := by omega
      rw [hjEq] at hlo
      have hge : cfg.numBins - 1 ≤ (x - 1) / cfg.binSize := by
        rw [Nat.le_div_iff_mul_le hl]
        omega
      simp [hjEq, Nat.min_eq_right hge]
  · intro hjEq
    simp only at hjEq
    split_ifs with hj
    · have hlt : (x - 1) / cfg.binSize < cfg.numBins - 1 := by omega
      have hdiv : (x - 1) / cfg.binSize = j.val := by
        rw [Nat.min_eq_left (le_of_lt hlt)] at hjEq
        exact hjEq.symm
      have hle1 : j.val * cfg.binSize ≤ x - 1 := by
        rw [← hdiv, Nat.mul_comm]
        exact Nat.mul_div_le (x - 1) cfg.binSize
      have hlt2 : x - 1 < (j.val + 1) * cfg.binSize := by
        have hlt' : (x - 1) / cfg.binSize < j.val + 1 := by omega
        exact (Nat.div_lt_iff_lt_mul hl).1 hlt'
      omega
    · have hjEq' : j.val = cfg.numBins - 1 := by omega
      have hge : cfg.numBins - 1 ≤ (x - 1) / cfg.binSize := by omega
      have hmul : (cfg.numBins - 1) * cfg.binSize ≤ x - 1 := (Nat.le_div_iff_mul_le hl).1 hge
      rw [hjEq']
      omega

theorem mem_binRange_binOf {cfg : BinConfig} {x : ℕ} (hx1 : 1 ≤ x) (hxT : x ≤ cfg.target) :
    x ∈ cfg.binRange (cfg.binOf x) :=
  (cfg.mem_binRange_iff_binOf hx1 hxT (cfg.binOf x)).2 rfl

theorem binRange_pairwise_disjoint (cfg : BinConfig) :
    Pairwise (fun j₁ j₂ : Fin cfg.numBins => Disjoint (cfg.binRange j₁) (cfg.binRange j₂)) := by
  intro j₁ j₂ hne
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  have hIcc := cfg.binRange_subset_Icc j₁ hx₁
  rw [Finset.mem_Icc] at hIcc
  have h1 := (cfg.mem_binRange_iff_binOf hIcc.1 hIcc.2 j₁).1 hx₁
  have h2 := (cfg.mem_binRange_iff_binOf hIcc.1 hIcc.2 j₂).1 hx₂
  exact hne (h1.trans h2.symm)

theorem biUnion_binRange (cfg : BinConfig) :
    Finset.univ.biUnion cfg.binRange = Finset.Icc 1 cfg.target := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Icc]
  constructor
  · rintro ⟨j, hj⟩
    exact Finset.mem_Icc.1 (cfg.binRange_subset_Icc j hj)
  · rintro ⟨hx1, hxT⟩
    exact ⟨cfg.binOf x, cfg.mem_binRange_binOf hx1 hxT⟩

/-- Summing computed-set sizes across all bins recovers the exact total number of computed sums
(used for the `O(max(T, n))` space bound, `main.tex:41`). -/
theorem sum_card_inter_binRange (cfg : BinConfig) {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 cfg.target) :
    ∑ j : Fin cfg.numBins, (S ∩ cfg.binRange j).card = S.card := by
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin cfg.numBins))
      (fun j => S ∩ cfg.binRange j) := by
    intro j₁ _ j₂ _ hne
    exact (cfg.binRange_pairwise_disjoint hne).mono Finset.inter_subset_right
      Finset.inter_subset_right
  rw [← Finset.card_biUnion hdisj]
  congr 1
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
  constructor
  · rintro ⟨_, hxS, _⟩; exact hxS
  · intro hxS
    have hIcc := Finset.mem_Icc.1 (hS hxS)
    exact ⟨cfg.binOf x, hxS, cfg.mem_binRange_binOf hIcc.1 hIcc.2⟩

/-- Convexity of each bin range: any integer between two elements of bin `j` lies in bin `j`. -/
theorem mem_binRange_of_between {cfg : BinConfig} {j : Fin cfg.numBins} {c₁ c₂ x : ℕ}
    (h₁ : c₁ ∈ cfg.binRange j) (h₂ : c₂ ∈ cfg.binRange j) (hle₁ : c₁ ≤ x) (hle₂ : x ≤ c₂) :
    x ∈ cfg.binRange j := by
  rw [binRange, Finset.mem_Icc] at h₁ h₂ ⊢
  exact ⟨le_trans h₁.1 hle₁, le_trans hle₂ h₂.2⟩

theorem binOf_mono {cfg : BinConfig} {x y : ℕ} (hxy : x ≤ y) :
    (cfg.binOf x).val ≤ (cfg.binOf y).val := by
  unfold binOf
  simp only
  exact min_le_min_right _ (Nat.div_le_div_right (Nat.sub_le_sub_right hxy 1))

/-- **Two-bin span theorem** (`main.tex:102-110`): shifting any interval `[c₁, c₂]` inside a single
bin `j` by `v > 0` and clamping at `T` always lands in at most two adjacent bins (`b2 ≤ b1 + 1`).
This holds even for the last bin (where `b1 = b2 = numBins - 1`). -/
theorem sdp_bin_span_le_one {cfg : BinConfig} {j : Fin cfg.numBins} {c₁ c₂ v : ℕ}
    (h₁ : c₁ ∈ cfg.binRange j) (h₂ : c₂ ∈ cfg.binRange j) (hc : c₁ ≤ c₂)
    (ha₁ : c₁ + v ≤ cfg.target) :
    (cfg.binOf (c₁ + v)).val ≤ (cfg.binOf (min (c₂ + v) cfg.target)).val ∧
      (cfg.binOf (min (c₂ + v) cfg.target)).val ≤ (cfg.binOf (c₁ + v)).val + 1 := by
  have ha₁_le : c₁ + v ≤ min (c₂ + v) cfg.target := Nat.le_min.2 ⟨Nat.add_le_add_right hc v, ha₁⟩
  refine ⟨cfg.binOf_mono ha₁_le, ?_⟩
  rw [binRange, Finset.mem_Icc] at h₁ h₂
  unfold lo hi at h₁ h₂
  have hl := cfg.binSize_pos
  by_cases hj : j.val + 1 < cfg.numBins
  · simp only [hj, ↓reduceIte] at h₁ h₂
    have hdiff : c₂ - c₁ ≤ cfg.binSize - 1 := by
      have : (j.val + 1) * cfg.binSize = j.val * cfg.binSize + cfg.binSize := by ring
      omega
    have hgap : (min (c₂ + v) cfg.target - 1) ≤ (c₁ + v - 1) + (cfg.binSize - 1) := by omega
    have hdiv : (min (c₂ + v) cfg.target - 1) / cfg.binSize ≤
        (c₁ + v - 1) / cfg.binSize + 1 := by
      have h1 : (min (c₂ + v) cfg.target - 1) / cfg.binSize ≤
          ((c₁ + v - 1) + cfg.binSize) / cfg.binSize :=
        Nat.div_le_div_right (by omega)
      rw [Nat.add_div_right _ hl] at h1
      exact h1
    unfold binOf
    simp only
    omega
  · have hjEq : j.val = cfg.numBins - 1 := by omega
    have hge : cfg.numBins - 1 ≤ (c₁ + v - 1) / cfg.binSize := by
      rw [Nat.le_div_iff_mul_le hl]
      rw [hjEq] at h₁
      omega
    unfold binOf
    simp only
    omega

/-- If `x ∈ [a₁, a₂]` with `a₁ ≤ a₂ ≤ T` and `b₁ = binOf a₁`, `b₂ = binOf a₂` satisfy
`b₂ ≤ b₁ + 1`, then `x` lies in `binRange b₁ ∪ binRange b₂`. -/
theorem mem_binRange_b1_or_b2 {cfg : BinConfig} {a₁ a₂ x : ℕ}
    (ha₁ : 1 ≤ a₁) (ha₂ : a₂ ≤ cfg.target) (hx₁ : a₁ ≤ x) (hx₂ : x ≤ a₂)
    (hspan : (cfg.binOf a₂).val ≤ (cfg.binOf a₁).val + 1) :
    x ∈ cfg.binRange (cfg.binOf a₁) ∨ x ∈ cfg.binRange (cfg.binOf a₂) := by
  have hx1 : 1 ≤ x := le_trans ha₁ hx₁
  have hxT : x ≤ cfg.target := le_trans hx₂ ha₂
  have hb1 : (cfg.binOf a₁).val ≤ (cfg.binOf x).val := cfg.binOf_mono hx₁
  have hb2 : (cfg.binOf x).val ≤ (cfg.binOf a₂).val := cfg.binOf_mono hx₂
  have hor : cfg.binOf x = cfg.binOf a₁ ∨ cfg.binOf x = cfg.binOf a₂ := by
    by_cases h : (cfg.binOf x).val = (cfg.binOf a₁).val
    · left; exact Fin.ext h
    · right; exact Fin.ext (by omega)
  rcases hor with heq | heq
  · left; rw [← heq]; exact cfg.mem_binRange_binOf hx1 hxT
  · right; rw [← heq]; exact cfg.mem_binRange_binOf hx1 hxT

end BinConfig

/-! ### Array-backed doubly linked list of uncomputed sums (§3.1, §4.1) -/

/-- Array-backed doubly linked list over `1..T` storing currently uncomputed sums
(`main.tex:45,87`). Sentinel `0` indicates absence of a predecessor or successor. -/
@[ext]
structure UncomputedList (T : ℕ) where
  /-- Membership indicator for uncomputed sums. -/
  active : ℕ → Bool
  /-- Immediate smaller active sum (`0` if none). -/
  prev : ℕ → ℕ
  /-- Immediate larger active sum (`0` if none). -/
  next : ℕ → ℕ

namespace UncomputedList

/-- Structural invariant asserting that `L` faithfully encodes the sorted doubly linked list of
the finite subset `U ⊆ 1..T`. -/
structure Consistent {T : ℕ} (U : Finset ℕ) (L : UncomputedList T) : Prop where
  /-- Every active sum lies in `1..T`. -/
  subset_Icc : U ⊆ Finset.Icc 1 T
  /-- `active` matches membership in `U`. -/
  active_iff : ∀ x, L.active x = true ↔ x ∈ U
  /-- `prev x` is `0` iff `x` is minimal in `U`, and otherwise is the immediate predecessor. -/
  prev_spec : ∀ x ∈ U,
    (L.prev x = 0 ∧ ∀ y ∈ U, ¬ y < x) ∨
      (L.prev x ∈ U ∧ L.prev x < x ∧ ∀ y ∈ U, L.prev x < y → x ≤ y)
  /-- `next x` is `0` iff `x` is maximal in `U`, and otherwise is the immediate successor. -/
  next_spec : ∀ x ∈ U,
    (L.next x = 0 ∧ ∀ y ∈ U, ¬ x < y) ∨
      (L.next x ∈ U ∧ x < L.next x ∧ ∀ y ∈ U, y < L.next x → y ≤ x)

/-- Initialize the doubly linked list with all sums `1..T` (`main.tex:45`). -/
@[expose] def initAll (T : ℕ) : UncomputedList T where
  active x := decide (1 ≤ x ∧ x ≤ T)
  prev x := if 1 < x ∧ x ≤ T then x - 1 else 0
  next x := if 1 ≤ x ∧ x < T then x + 1 else 0

theorem consistent_initAll (T : ℕ) : Consistent (Finset.Icc 1 T) (initAll T) where
  subset_Icc := Finset.Subset.refl _
  active_iff x := by simp [initAll]
  prev_spec x hx := by
    rw [Finset.mem_Icc] at hx
    unfold initAll
    dsimp only
    split_ifs with h
    · right
      refine ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega, ?_⟩
      intro y hy hlt
      rw [Finset.mem_Icc] at hy
      omega
    · left
      refine ⟨rfl, ?_⟩
      intro y hy
      rw [Finset.mem_Icc] at hy
      omega
  next_spec x hx := by
    rw [Finset.mem_Icc] at hx
    unfold initAll
    dsimp only
    split_ifs with h
    · right
      refine ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega, ?_⟩
      intro y hy hlt
      rw [Finset.mem_Icc] at hy
      omega
    · left
      refine ⟨rfl, ?_⟩
      intro y hy
      rw [Finset.mem_Icc] at hy
      omega

/-- Initialize the doubly linked list stepping through `1..T` by divisor `d > 0`
(`main.tex:150,154`), retaining only multiples of `d`. -/
@[expose] def initStride (T d : ℕ) : UncomputedList T where
  active x := decide (1 ≤ x ∧ x ≤ T ∧ d ∣ x)
  prev x := if 1 ≤ x ∧ x ≤ T ∧ d ∣ x ∧ d < x then x - d else 0
  next x := if 1 ≤ x ∧ x ≤ T ∧ d ∣ x ∧ x + d ≤ T then x + d else 0

theorem consistent_initStride (T d : ℕ) (hd : 0 < d) :
    Consistent ((Finset.Icc 1 T).filter (d ∣ ·)) (initStride T d) where
  subset_Icc := Finset.filter_subset _ _
  active_iff x := by simp [initStride, and_assoc]
  prev_spec x hx := by
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx
    obtain ⟨⟨hx1, hxT⟩, k, rfl⟩ := hx
    have hk : 1 ≤ k := by
      cases k with
      | zero => simp at hx1
      | succ _ => omega
    unfold initStride
    dsimp only
    split_ifs with h
    · right
      have hk2 : 2 ≤ k := by nlinarith
      have hsubEq : d * k - d = d * (k - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
      have hge1 : 1 ≤ d * k - d := by
        rw [hsubEq]
        have : 1 ≤ k - 1 := by omega
        nlinarith
      refine ⟨?_, by omega, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hge1, by omega⟩, k - 1, hsubEq⟩
      · intro y hy hlt
        simp only [Finset.mem_filter, Finset.mem_Icc] at hy
        obtain ⟨_, m, rfl⟩ := hy
        have hlt' : d * (k - 1) < d * m := by
          rw [Nat.mul_sub_left_distrib, mul_one]
          exact hlt
        have hm : k - 1 < m := Nat.lt_of_mul_lt_mul_left hlt'
        exact Nat.mul_le_mul_left d (by omega)
    · left
      have hkd : d * k ≤ d := by
        by_contra hgt
        push Not at hgt
        exact h ⟨hx1, hxT, dvd_mul_right d k, hgt⟩
      have hk1 : k = 1 := by nlinarith
      refine ⟨rfl, ?_⟩
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_Icc] at hy
      obtain ⟨⟨hy1, _⟩, m, rfl⟩ := hy
      have hm1 : 1 ≤ m := by
        cases m with
        | zero => simp at hy1
        | succ _ => omega
      subst hk1
      nlinarith
  next_spec x hx := by
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx
    obtain ⟨⟨hx1, hxT⟩, k, rfl⟩ := hx
    unfold initStride
    dsimp only
    split_ifs with h
    · right
      refine ⟨?_, by omega, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, h.2.2.2⟩, k + 1, by ring⟩
      · intro y hy hlt
        simp only [Finset.mem_filter, Finset.mem_Icc] at hy
        obtain ⟨_, m, rfl⟩ := hy
        have hlt' : d * m < d * (k + 1) := by linarith
        have hm : m < k + 1 := Nat.lt_of_mul_lt_mul_left hlt'
        exact Nat.mul_le_mul_left d (by omega)
    · left
      have hgt : T < d * k + d := by
        by_contra hle
        push Not at hle
        exact h ⟨hx1, hxT, dvd_mul_right d k, hle⟩
      refine ⟨rfl, ?_⟩
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_Icc] at hy
      obtain ⟨⟨_, hyT⟩, m, rfl⟩ := hy
      intro hlt
      have hm : k < m := Nat.lt_of_mul_lt_mul_left hlt
      have : d * (k + 1) ≤ d * m := Nat.mul_le_mul_left d hm
      nlinarith

/-- `O(1)` removal of a newly computed sum `x` from the doubly linked list (`main.tex:87`). -/
@[expose] def remove {T : ℕ} (L : UncomputedList T) (x : ℕ) : UncomputedList T :=
  if L.active x then
    let p := L.prev x
    let n := L.next x
    { active := fun y => if y = x then false else L.active y
      prev := fun y => if y = x then 0 else if n ≠ 0 ∧ y = n then p else L.prev y
      next := fun y => if y = x then 0 else if p ≠ 0 ∧ y = p then n else L.next y }
  else L

private theorem prev_eq_of_next_eq {T : ℕ} {U : Finset ℕ} {L : UncomputedList T}
    (hL : Consistent U L) {x y : ℕ} (hx : x ∈ U) (hy : y ∈ U) (hxy : L.next x = y) :
    L.prev y = x := by
  have hy_pos : y ≠ 0 := by
    have := (Finset.mem_Icc.1 (hL.subset_Icc hy)).1; omega
  have hnx : x < y ∧ ∀ z ∈ U, z < y → z ≤ x := by
    rcases hL.next_spec x hx with ⟨h0, _⟩ | ⟨_, hlt, hmax⟩
    · rw [hxy] at h0; exact (hy_pos h0).elim
    · rw [hxy] at hlt hmax; exact ⟨hlt, hmax⟩
  rcases hL.prev_spec y hy with ⟨_, hmin⟩ | ⟨hpU, hplt, hpmax⟩
  · exact (hmin x hx hnx.1).elim
  · have h1 : L.prev y ≤ x := hnx.2 (L.prev y) hpU hplt
    have h2 : ¬ L.prev y < x := fun hlt => by
      have := hpmax x hx hlt
      omega
    omega

private theorem next_eq_of_prev_eq {T : ℕ} {U : Finset ℕ} {L : UncomputedList T}
    (hL : Consistent U L) {x y : ℕ} (hx : x ∈ U) (hy : y ∈ U) (hxy : L.prev y = x) :
    L.next x = y := by
  have hx_pos : x ≠ 0 := by
    have := (Finset.mem_Icc.1 (hL.subset_Icc hx)).1; omega
  have hpy : x < y ∧ ∀ z ∈ U, x < z → y ≤ z := by
    rcases hL.prev_spec y hy with ⟨h0, _⟩ | ⟨_, hlt, hmin⟩
    · rw [hxy] at h0; exact (hx_pos h0).elim
    · rw [hxy] at hlt hmin; exact ⟨hlt, hmin⟩
  rcases hL.next_spec x hx with ⟨_, hmax⟩ | ⟨hnU, hnlt, hnmax⟩
  · exact (hmax y hy hpy.1).elim
  · have h1 : y ≤ L.next x := hpy.2 (L.next x) hnU hnlt
    have h2 : ¬ y < L.next x := fun hlt => by
      have := hnmax y hy hlt
      omega
    omega

/-- Removing `x` from `L` preserves the doubly linked list invariant on `U.erase x`. -/
theorem consistent_remove {T : ℕ} {U : Finset ℕ} {L : UncomputedList T}
    (hL : Consistent U L) (x : ℕ) :
    Consistent (U.erase x) (L.remove x) := by
  by_cases hxU : x ∈ U
  · have hxAct : L.active x = true := (hL.active_iff x).2 hxU
    have hxPos : x ≠ 0 := by
      have := (Finset.mem_Icc.1 (hL.subset_Icc hxU)).1; omega
    refine
      { subset_Icc := Finset.Subset.trans (Finset.erase_subset x U) hL.subset_Icc
        active_iff := fun y => ?_
        prev_spec := fun y hy => ?_
        next_spec := fun y hy => ?_ }
    · simp only [remove, hxAct, ↓reduceIte]
      split_ifs with hyx
      · subst hyx; simp
      · simp [hL.active_iff, hyx]
    · simp only [Finset.mem_erase] at hy
      obtain ⟨hyx, hyU⟩ := hy
      simp only [remove, hxAct, ↓reduceIte, hyx]
      by_cases hyn : L.next x ≠ 0 ∧ y = L.next x
      · split_ifs
        have hpy : L.prev y = x := prev_eq_of_next_eq hL hxU hyU hyn.2.symm
        have hxy : x < y := by
          rcases hL.prev_spec y hyU with ⟨h0, _⟩ | ⟨_, hlt, _⟩
          · rw [hpy] at h0; exact (hxPos h0).elim
          · rw [hpy] at hlt; exact hlt
        rcases hL.prev_spec x hxU with ⟨hp0, hpmin⟩ | ⟨hpU, hplt, hpmax⟩
        · left
          refine ⟨hp0, ?_⟩
          intro z hz hzy
          simp only [Finset.mem_erase] at hz
          have hzx : z ≤ x := by
            rcases hL.next_spec x hxU with ⟨h0, _⟩ | ⟨_, _, hmax⟩
            · exact (hyn.1 h0).elim
            · rw [← hyn.2] at hmax
              exact hmax z hz.2 hzy
          have hlt : z < x := lt_of_le_of_ne hzx hz.1
          exact hpmin z hz.2 hlt
        · right
          have hpne : L.prev x ≠ x := ne_of_lt hplt
          refine ⟨Finset.mem_erase.2 ⟨hpne, hpU⟩, lt_trans hplt hxy, ?_⟩
          intro z hz hlt
          simp only [Finset.mem_erase] at hz
          have hxz : x ≤ z := hpmax z hz.2 hlt
          have hxlt : x < z := lt_of_le_of_ne hxz (Ne.symm hz.1)
          rcases hL.prev_spec y hyU with ⟨h0, _⟩ | ⟨_, _, hmin⟩
          · rw [hpy] at h0; exact (hxPos h0).elim
          · rw [hpy] at hmin; exact hmin z hz.2 hxlt
      · simp only [hyn, ↓reduceIte]
        have hpy_ne : L.prev y ≠ x := by
          intro hEq
          have hnx : L.next x = y := next_eq_of_prev_eq hL hxU hyU hEq
          have hyPos : y ≠ 0 := by
            have := (Finset.mem_Icc.1 (hL.subset_Icc hyU)).1; omega
          exact hyn ⟨by rw [hnx]; exact hyPos, hnx.symm⟩
        rcases hL.prev_spec y hyU with ⟨hp0, hpmin⟩ | ⟨hpU, hplt, hpmax⟩
        · left
          exact ⟨hp0, fun z hz => hpmin z (Finset.mem_of_mem_erase hz)⟩
        · right
          exact ⟨Finset.mem_erase.2 ⟨hpy_ne, hpU⟩, hplt,
            fun z hz => hpmax z (Finset.mem_of_mem_erase hz)⟩
    · simp only [Finset.mem_erase] at hy
      obtain ⟨hyx, hyU⟩ := hy
      simp only [remove, hxAct, ↓reduceIte, hyx]
      by_cases hyp : L.prev x ≠ 0 ∧ y = L.prev x
      · split_ifs
        have hny : L.next y = x := next_eq_of_prev_eq hL hyU hxU hyp.2.symm
        have hyx_lt : y < x := by
          rcases hL.next_spec y hyU with ⟨h0, _⟩ | ⟨_, hlt, _⟩
          · rw [hny] at h0; exact (hxPos h0).elim
          · rw [hny] at hlt; exact hlt
        rcases hL.next_spec x hxU with ⟨hn0, hnmax⟩ | ⟨hnU, hnlt, hnmax⟩
        · left
          refine ⟨hn0, ?_⟩
          intro z hz hyz
          simp only [Finset.mem_erase] at hz
          have hxz : x ≤ z := by
            rcases hL.prev_spec x hxU with ⟨h0, _⟩ | ⟨_, _, hmin⟩
            · exact (hyp.1 h0).elim
            · rw [← hyp.2] at hmin
              exact hmin z hz.2 hyz
          have hlt : x < z := lt_of_le_of_ne hxz (Ne.symm hz.1)
          exact hnmax z hz.2 hlt
        · right
          have hnne : L.next x ≠ x := ne_of_gt hnlt
          refine ⟨Finset.mem_erase.2 ⟨hnne, hnU⟩, lt_trans hyx_lt hnlt, ?_⟩
          intro z hz hlt
          simp only [Finset.mem_erase] at hz
          have hzx : z ≤ x := hnmax z hz.2 hlt
          have hzlt : z < x := lt_of_le_of_ne hzx hz.1
          rcases hL.next_spec y hyU with ⟨h0, _⟩ | ⟨_, _, hmax⟩
          · rw [hny] at h0; exact (hxPos h0).elim
          · rw [hny] at hmax; exact hmax z hz.2 hzlt
      · simp only [hyp, ↓reduceIte]
        have hny_ne : L.next y ≠ x := by
          intro hEq
          have hpx : L.prev x = y := prev_eq_of_next_eq hL hyU hxU hEq
          have hyPos : y ≠ 0 := by
            have := (Finset.mem_Icc.1 (hL.subset_Icc hyU)).1; omega
          exact hyp ⟨by rw [hpx]; exact hyPos, hpx.symm⟩
        rcases hL.next_spec y hyU with ⟨hn0, hnmax⟩ | ⟨hnU, hnlt, hnmax⟩
        · left
          exact ⟨hn0, fun z hz => hnmax z (Finset.mem_of_mem_erase hz)⟩
        · right
          exact ⟨Finset.mem_erase.2 ⟨hny_ne, hnU⟩, hnlt,
            fun z hz => hnmax z (Finset.mem_of_mem_erase hz)⟩
  · have hxAct : L.active x = false := by
      cases h : L.active x
      · rfl
      · exact (hxU ((hL.active_iff x).1 h)).elim
    rw [remove, hxAct, Finset.erase_eq_of_notMem hxU]
    exact hL

/-- Step downward through the doubly linked list from `cur` down to `lo` with structural fuel
(`main.tex:108`). -/
@[expose] def walkDownAux {T : ℕ} (L : UncomputedList T) (lo : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, cur =>
    if cur = 0 ∨ cur < lo then []
    else cur :: walkDownAux L lo fuel (L.prev cur)

/-- Step downward from `start` through all active uncomputed sums `≥ lo` (`main.tex:108`). -/
@[expose] def walkDown {T : ℕ} (L : UncomputedList T) (start lo : ℕ) : List ℕ :=
  walkDownAux L lo start start

/-- Step upward through the doubly linked list from `cur` up to `hi` with structural fuel
(`main.tex:110`). -/
@[expose] def walkUpAux {T : ℕ} (L : UncomputedList T) (hi : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, cur =>
    if cur = 0 ∨ hi < cur then []
    else cur :: walkUpAux L hi fuel (L.next cur)

/-- Step upward from `start` through all active uncomputed sums `≤ hi` (`main.tex:110`). -/
@[expose] def walkUp {T : ℕ} (L : UncomputedList T) (start hi : ℕ) : List ℕ :=
  walkUpAux L hi (hi + 1 - start) start

private theorem walkDownAux_spec {T : ℕ} {U : Finset ℕ} {L : UncomputedList T}
    (hL : Consistent U L) (lo : ℕ) :
    ∀ fuel cur, cur ∈ U → cur ≤ fuel →
      (walkDownAux L lo fuel cur).Nodup ∧
      (∀ y, y ∈ walkDownAux L lo fuel cur ↔ y ∈ U ∧ lo ≤ y ∧ y ≤ cur) := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur hcur hle
    have hpos := (Finset.mem_Icc.1 (hL.subset_Icc hcur)).1
    omega
  | succ fuel ih =>
    intro cur hcur hle
    have hpos : cur ≠ 0 := by
      have := (Finset.mem_Icc.1 (hL.subset_Icc hcur)).1; omega
    unfold walkDownAux
    by_cases hlt : cur < lo
    · simp only [hpos, hlt, or_true, ↓reduceIte, List.nodup_nil, List.not_mem_nil, false_iff]
      refine ⟨trivial, fun y hy => by omega⟩
    · simp only [hpos, hlt, or_self, ↓reduceIte]
      rcases hL.prev_spec cur hcur with ⟨hp0, hpmin⟩ | ⟨hpU, hplt, hpmax⟩
      · have hnil : walkDownAux L lo fuel (L.prev cur) = [] := by
          rw [hp0]; cases fuel <;> simp [walkDownAux]
        rw [hnil]
        refine ⟨by simp, fun y => ?_⟩
        simp only [List.mem_singleton]
        constructor
        · rintro rfl; exact ⟨hcur, by omega, le_rfl⟩
        · rintro ⟨hyU, _, hycur⟩
          have hnotlt := hpmin y hyU
          omega
      · obtain ⟨hnodup, hmem⟩ := ih (L.prev cur) hpU (by omega)
        refine ⟨List.nodup_cons.2 ⟨?_, hnodup⟩, fun y => ?_⟩
        · intro hmem_cur
          have := (hmem cur).1 hmem_cur
          omega
        · rw [List.mem_cons, hmem]
          constructor
          · rintro (rfl | ⟨hyU, hylo, hyprev⟩)
            · exact ⟨hcur, by omega, le_rfl⟩
            · exact ⟨hyU, hylo, le_of_lt (lt_of_le_of_lt hyprev hplt)⟩
          · rintro ⟨hyU, hylo, hycur⟩
            by_cases heq : y = cur
            · left; exact heq
            · right
              refine ⟨hyU, hylo, ?_⟩
              by_contra hgt
              push Not at hgt
              have := hpmax y hyU hgt
              omega

/-- Exactness of downward linked-list traversal (`main.tex:108`): starting at `start ∈ U`
enumerates without duplicates every element `y ∈ U` with `lo ≤ y ≤ start`. -/
theorem walkDown_nodup_and_mem {T : ℕ} {U : Finset ℕ} {L : UncomputedList T}
    (hL : Consistent U L) {start lo : ℕ} (hstart : start ∈ U) :
    (L.walkDown start lo).Nodup ∧
      (∀ y, y ∈ L.walkDown start lo ↔ y ∈ U ∧ lo ≤ y ∧ y ≤ start) :=
  walkDownAux_spec hL lo start start hstart le_rfl

private theorem walkUpAux_spec {T : ℕ} {U : Finset ℕ} {L : UncomputedList T}
    (hL : Consistent U L) (hi : ℕ) :
    ∀ fuel cur, cur ∈ U → hi + 1 - cur ≤ fuel →
      (walkUpAux L hi fuel cur).Nodup ∧
      (∀ y, y ∈ walkUpAux L hi fuel cur ↔ y ∈ U ∧ cur ≤ y ∧ y ≤ hi) := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur _ hle
    have hgt : hi < cur := by omega
    simp only [walkUpAux, List.nodup_nil, List.not_mem_nil, false_iff]
    refine ⟨trivial, fun y hy => by omega⟩
  | succ fuel ih =>
    intro cur hcur hle
    have hpos : cur ≠ 0 := by
      have := (Finset.mem_Icc.1 (hL.subset_Icc hcur)).1; omega
    unfold walkUpAux
    by_cases hgt : hi < cur
    · simp only [hpos, hgt, or_true, ↓reduceIte, List.nodup_nil, List.not_mem_nil, false_iff]
      refine ⟨trivial, fun y hy => by omega⟩
    · simp only [hpos, hgt, or_self, ↓reduceIte]
      rcases hL.next_spec cur hcur with ⟨hn0, hnmax⟩ | ⟨hnU, hnlt, hnmax⟩
      · have hnil : walkUpAux L hi fuel (L.next cur) = [] := by
          rw [hn0]; cases fuel <;> simp [walkUpAux]
        rw [hnil]
        refine ⟨by simp, fun y => ?_⟩
        simp only [List.mem_singleton]
        constructor
        · rintro rfl; exact ⟨hcur, le_rfl, by omega⟩
        · rintro ⟨hyU, hcury, _⟩
          have hnotlt := hnmax y hyU
          omega
      · obtain ⟨hnodup, hmem⟩ := ih (L.next cur) hnU (by omega)
        refine ⟨List.nodup_cons.2 ⟨?_, hnodup⟩, fun y => ?_⟩
        · intro hmem_cur
          have := (hmem cur).1 hmem_cur
          omega
        · rw [List.mem_cons, hmem]
          constructor
          · rintro (rfl | ⟨hyU, hny, hyhi⟩)
            · exact ⟨hcur, le_rfl, by omega⟩
            · exact ⟨hyU, le_of_lt (lt_of_lt_of_le hnlt hny), hyhi⟩
          · rintro ⟨hyU, hcury, hyhi⟩
            by_cases heq : y = cur
            · left; exact heq
            · right
              refine ⟨hyU, ?_, hyhi⟩
              by_contra hlt
              push Not at hlt
              have := hnmax y hyU hlt
              omega

/-- Exactness of upward linked-list traversal (`main.tex:110`): starting at `start ∈ U`
enumerates without duplicates every element `y ∈ U` with `start ≤ y ≤ hi`. -/
theorem walkUp_nodup_and_mem {T : ℕ} {U : Finset ℕ} {L : UncomputedList T}
    (hL : Consistent U L) {start hi : ℕ} (hstart : start ∈ U) :
    (L.walkUp start hi).Nodup ∧
      (∀ y, y ∈ L.walkUp start hi ↔ y ∈ U ∧ start ≤ y ∧ y ≤ hi) :=
  walkUpAux_spec hL hi (hi + 1 - start) start hstart le_rfl

/-- Length bound for downward traversal (`main.tex:130`): every visited element lies in
`lo .. start`, so at most `start - lo + 1` elements are checked when `lo ≤ start`. -/
theorem length_walkDown_le {T : ℕ} {U : Finset ℕ} {L : UncomputedList T}
    (hL : Consistent U L) {start lo : ℕ} (hstart : start ∈ U) :
    (L.walkDown start lo).length ≤ if lo ≤ start then start - lo + 1 else 0 := by
  obtain ⟨hnodup, hmem⟩ := walkDown_nodup_and_mem hL hstart
  have hsub : (L.walkDown start lo).toFinset ⊆ Finset.Icc lo start := by
    intro y hy
    rw [List.mem_toFinset, hmem] at hy
    exact Finset.mem_Icc.2 ⟨hy.2.1, hy.2.2⟩
  have hcard : (L.walkDown start lo).length = (L.walkDown start lo).toFinset.card :=
    (List.toFinset_card_of_nodup hnodup).symm
  rw [hcard]
  split_ifs with h
  · calc (L.walkDown start lo).toFinset.card
        ≤ (Finset.Icc lo start).card := Finset.card_le_card hsub
      _ = start + 1 - lo := Nat.card_Icc lo start
      _ = start - lo + 1 := by omega
  · have hempty : (L.walkDown start lo).toFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro y hy
      have := Finset.mem_Icc.1 (hsub hy)
      omega
    simp [hempty]

/-- Length bound for upward traversal (`main.tex:132`): every visited element lies in
`start .. hi`, so at most `hi - start + 1` elements are checked when `start ≤ hi`. -/
theorem length_walkUp_le {T : ℕ} {U : Finset ℕ} {L : UncomputedList T}
    (hL : Consistent U L) {start hi : ℕ} (hstart : start ∈ U) :
    (L.walkUp start hi).length ≤ if start ≤ hi then hi - start + 1 else 0 := by
  obtain ⟨hnodup, hmem⟩ := walkUp_nodup_and_mem hL hstart
  have hsub : (L.walkUp start hi).toFinset ⊆ Finset.Icc start hi := by
    intro y hy
    rw [List.mem_toFinset, hmem] at hy
    exact Finset.mem_Icc.2 ⟨hy.2.1, hy.2.2⟩
  have hcard : (L.walkUp start hi).length = (L.walkUp start hi).toFinset.card :=
    (List.toFinset_card_of_nodup hnodup).symm
  rw [hcard]
  split_ifs with h
  · calc (L.walkUp start hi).toFinset.card
        ≤ (Finset.Icc start hi).card := Finset.card_le_card hsub
      _ = hi + 1 - start := Nat.card_Icc start hi
      _ = hi - start + 1 := by omega
  · have hempty : (L.walkUp start hi).toFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro y hy
      have := Finset.mem_Icc.1 (hsub hy)
      omega
    simp [hempty]

end UncomputedList

/-! ### Per-bin summary data & selective system state (§3.1.1, §3.1.3) -/

/-- Exact characterization of an optional minimum of a finite set of natural numbers. -/
@[expose] def IsOptionMin (A : Finset ℕ) (m : Option ℕ) : Prop :=
  match m with
  | none => A = ∅
  | some x => x ∈ A ∧ ∀ y ∈ A, x ≤ y

/-- If `IsOptionMin A none`, then `A` is empty. -/
theorem IsOptionMin.eq_empty {A : Finset ℕ} (h : IsOptionMin A none) : A = ∅ := h

/-- Empty sets have `none` as their optional minimum. -/
theorem isOptionMin_none_of_empty {A : Finset ℕ} (h : A = ∅) : IsOptionMin A none := h

/-- Constructor for `IsOptionMin A (some x)`. -/
theorem isOptionMin_some {A : Finset ℕ} {x : ℕ} (hx : x ∈ A) (hle : ∀ y ∈ A, x ≤ y) :
    IsOptionMin A (some x) := ⟨hx, hle⟩

/-- Exact characterization of an optional maximum of a finite set of natural numbers. -/
@[expose] def IsOptionMax (A : Finset ℕ) (m : Option ℕ) : Prop :=
  match m with
  | none => A = ∅
  | some x => x ∈ A ∧ ∀ y ∈ A, y ≤ x

/-- If `IsOptionMax A none`, then `A` is empty. -/
theorem IsOptionMax.eq_empty {A : Finset ℕ} (h : IsOptionMax A none) : A = ∅ := h

/-- Empty sets have `none` as their optional maximum. -/
theorem isOptionMax_none_of_empty {A : Finset ℕ} (h : A = ∅) : IsOptionMax A none := h

/-- Constructor for `IsOptionMax A (some x)`. -/
theorem isOptionMax_some {A : Finset ℕ} {x : ℕ} (hx : x ∈ A) (hge : ∀ y ∈ A, y ≤ x) :
    IsOptionMax A (some x) := ⟨hx, hge⟩

/-- Per-bin data structure matching Section 3.1.1 (`main.tex:58-64`): computed-sum array, count,
and lowest/highest computed and uncomputed sums in the bin's range. -/
@[ext]
structure BinSummary where
  /-- Appended-to array of computed sums in this bin's range (used by DP). -/
  computed : List ℕ
  /-- Number of computed sums in `computed` (used by DP and selector). -/
  count : ℕ
  /-- Lowest computed sum in this bin's range (used by SDP). -/
  minComputed : Option ℕ
  /-- Highest computed sum in this bin's range (used by SDP). -/
  maxComputed : Option ℕ
  /-- Lowest uncomputed sum in this bin's range (used by SDP and selector). -/
  minUncomputed : Option ℕ
  /-- Highest uncomputed sum in this bin's range (used by SDP and selector). -/
  maxUncomputed : Option ℕ

namespace BinSummary

/-- Invariant asserting that `b` accurately summarizes computed sums `S` and active uncomputed
sums `U` within bin `j`. -/
structure Consistent (cfg : BinConfig) (j : Fin cfg.numBins) (S U : Finset ℕ)
    (b : BinSummary) : Prop where
  /-- No duplicate entries in the computed array. -/
  computed_nodup : b.computed.Nodup
  /-- The computed array contains exactly `S ∩ binRange j`. -/
  computed_mem : ∀ x, x ∈ b.computed ↔ x ∈ S ∩ cfg.binRange j
  /-- `count` equals the length of `computed`. -/
  count_eq : b.count = b.computed.length
  /-- `minComputed` is the exact minimum of `S ∩ binRange j`. -/
  minComputed_spec : IsOptionMin (S ∩ cfg.binRange j) b.minComputed
  /-- `maxComputed` is the exact maximum of `S ∩ binRange j`. -/
  maxComputed_spec : IsOptionMax (S ∩ cfg.binRange j) b.maxComputed
  /-- `minUncomputed` is the exact minimum of `U ∩ binRange j`. -/
  minUncomputed_spec : IsOptionMin (U ∩ cfg.binRange j) b.minUncomputed
  /-- `maxUncomputed` is the exact maximum of `U ∩ binRange j`. -/
  maxUncomputed_spec : IsOptionMax (U ∩ cfg.binRange j) b.maxUncomputed

theorem count_eq_card {cfg : BinConfig} {j : Fin cfg.numBins} {S U : Finset ℕ} {b : BinSummary}
    (hb : Consistent cfg j S U b) :
    b.count = (S ∩ cfg.binRange j).card := by
  rw [hb.count_eq, ← List.toFinset_card_of_nodup hb.computed_nodup]
  congr 1
  ext x
  rw [List.mem_toFinset, hb.computed_mem]

/-- Initial bin summary for bin `j` when all sums in `1..T` are uncomputed (`main.tex:45`). -/
@[expose] def initAll (cfg : BinConfig) (j : Fin cfg.numBins) : BinSummary where
  computed := []
  count := 0
  minComputed := none
  maxComputed := none
  minUncomputed := some (cfg.lo j)
  maxUncomputed := some (cfg.hi j)

theorem consistent_initAll (cfg : BinConfig) (j : Fin cfg.numBins) :
    Consistent cfg j ∅ (Finset.Icc 1 cfg.target) (initAll cfg j) where
  computed_nodup := List.nodup_nil
  computed_mem x := by simp [initAll]
  count_eq := rfl
  minComputed_spec := by simp [IsOptionMin, initAll]
  maxComputed_spec := by simp [IsOptionMax, initAll]
  minUncomputed_spec := by
    have hEq : Finset.Icc 1 cfg.target ∩ cfg.binRange j = cfg.binRange j :=
      Finset.inter_eq_right.2 (cfg.binRange_subset_Icc j)
    rw [hEq]
    refine ⟨Finset.mem_Icc.2 ⟨le_rfl, cfg.lo_le_hi j⟩, fun y hy => (Finset.mem_Icc.1 hy).1⟩
  maxUncomputed_spec := by
    have hEq : Finset.Icc 1 cfg.target ∩ cfg.binRange j = cfg.binRange j :=
      Finset.inter_eq_right.2 (cfg.binRange_subset_Icc j)
    rw [hEq]
    refine ⟨Finset.mem_Icc.2 ⟨cfg.lo_le_hi j, le_rfl⟩, fun y hy => (Finset.mem_Icc.1 hy).2⟩

/-- `O(1)` bin update when a newly computed sum `x` belonging to bin `j` is inserted, using the
pre-removal doubly linked list `L` to advance `minUncomputed`/`maxUncomputed` (`main.tex:83`). -/
@[expose] def insertNew (cfg : BinConfig) (j : Fin cfg.numBins) (L : UncomputedList cfg.target)
    (b : BinSummary) (x : ℕ) : BinSummary where
  computed := b.computed ++ [x]
  count := b.count + 1
  minComputed := match b.minComputed with
    | none => some x
    | some m => some (min m x)
  maxComputed := match b.maxComputed with
    | none => some x
    | some m => some (max m x)
  minUncomputed :=
    if b.minUncomputed = some x then
      let nxt := L.next x
      if nxt ≠ 0 ∧ nxt ≤ cfg.hi j then some nxt else none
    else b.minUncomputed
  maxUncomputed :=
    if b.maxUncomputed = some x then
      let prv := L.prev x
      if prv ≠ 0 ∧ cfg.lo j ≤ prv then some prv else none
    else b.maxUncomputed

/-- Insertion of `x ∈ U ∩ binRange j` (with `x ∉ S`) preserves `BinSummary.Consistent`. -/
theorem consistent_insertNew {cfg : BinConfig} {j : Fin cfg.numBins} {S U : Finset ℕ}
    {L : UncomputedList cfg.target} {b : BinSummary} {x : ℕ}
    (hb : Consistent cfg j S U b) (hL : UncomputedList.Consistent U L)
    (hxU : x ∈ U) (hxS : x ∉ S) (hxB : x ∈ cfg.binRange j) :
    Consistent cfg j (insert x S) (U.erase x) (b.insertNew cfg j L x) := by
  have hS_ins : insert x S ∩ cfg.binRange j = insert x (S ∩ cfg.binRange j) := by
    ext y; simp only [Finset.mem_inter, Finset.mem_insert]; aesop
  have hU_er : U.erase x ∩ cfg.binRange j = (U ∩ cfg.binRange j).erase x := by
    ext y; simp only [Finset.mem_inter, Finset.mem_erase]; tauto
  have hxNotComp : x ∉ b.computed := by
    intro h; exact hxS (Finset.mem_inter.1 ((hb.computed_mem x).1 h)).1
  refine
    { computed_nodup := by
        simp only [insertNew, List.nodup_append, hb.computed_nodup, List.nodup_singleton,
          List.mem_singleton, ne_eq, true_and]
        intro a ha b hbEq
        subst hbEq
        exact fun hEq => hxNotComp (hEq ▸ ha)
      computed_mem := fun y => by
        rw [hS_ins]
        simp only [insertNew, List.mem_append, List.mem_singleton, Finset.mem_insert,
          hb.computed_mem]
        tauto
      count_eq := by simp [insertNew, hb.count_eq]
      minComputed_spec := ?_
      maxComputed_spec := ?_
      minUncomputed_spec := ?_
      maxUncomputed_spec := ?_ }
  · rw [hS_ins]
    have hm := hb.minComputed_spec
    unfold insertNew
    cases hmin : b.minComputed with
    | none =>
      rw [hmin] at hm
      simp only [IsOptionMin] at hm ⊢
      rw [hm]
      simp
    | some m =>
      rw [hmin] at hm
      simp only [IsOptionMin] at hm ⊢
      refine ⟨?_, ?_⟩
      · rcases min_cases m x with ⟨heq, _⟩ | ⟨heq, _⟩
        · rw [heq]; exact Finset.mem_insert_of_mem hm.1
        · rw [heq]; exact Finset.mem_insert_self x _
      · intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hy'
        · exact min_le_right m y
        · exact le_trans (min_le_left m x) (hm.2 y hy')
  · rw [hS_ins]
    have hm := hb.maxComputed_spec
    unfold insertNew
    cases hmax : b.maxComputed with
    | none =>
      rw [hmax] at hm
      simp only [IsOptionMax] at hm ⊢
      rw [hm]
      simp
    | some m =>
      rw [hmax] at hm
      simp only [IsOptionMax] at hm ⊢
      refine ⟨?_, ?_⟩
      · rcases max_cases m x with ⟨heq, _⟩ | ⟨heq, _⟩
        · rw [heq]; exact Finset.mem_insert_of_mem hm.1
        · rw [heq]; exact Finset.mem_insert_self x _
      · intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hy'
        · exact le_max_right m y
        · exact le_trans (hm.2 y hy') (le_max_left m x)
  · rw [hU_er]
    have hm := hb.minUncomputed_spec
    unfold insertNew
    dsimp only
    split_ifs with heq hnxt
    · rw [heq] at hm
      simp only [IsOptionMin] at hm ⊢
      rcases hL.next_spec x hxU with ⟨h0, _⟩ | ⟨hnU, hnlt, hnmax⟩
      · exact (hnxt.1 h0).elim
      · have hnLo : cfg.lo j ≤ L.next x :=
          le_trans (Finset.mem_Icc.1 hxB).1 (le_of_lt hnlt)
        have hnB : L.next x ∈ cfg.binRange j := Finset.mem_Icc.2 ⟨hnLo, hnxt.2⟩
        refine ⟨Finset.mem_erase.2 ⟨ne_of_gt hnlt, Finset.mem_inter.2 ⟨hnU, hnB⟩⟩, ?_⟩
        intro y hy
        obtain ⟨hyne, hyUB⟩ := Finset.mem_erase.1 hy
        have hxy : x < y := lt_of_le_of_ne (hm.2 y hyUB) (Ne.symm hyne)
        by_contra hlt
        push Not at hlt
        have := hnmax y (Finset.mem_inter.1 hyUB).1 hlt
        omega
    · rw [heq] at hm
      simp only [IsOptionMin] at hm ⊢
      rw [Finset.eq_empty_iff_forall_notMem]
      intro y hy
      obtain ⟨hyne, hyUB⟩ := Finset.mem_erase.1 hy
      obtain ⟨hyU, hyB⟩ := Finset.mem_inter.1 hyUB
      have hxy : x < y := lt_of_le_of_ne (hm.2 y hyUB) (Ne.symm hyne)
      rcases hL.next_spec x hxU with ⟨_, hno⟩ | ⟨hnU, hnlt, hnmax⟩
      · exact hno y hyU hxy
      · have hnPos : L.next x ≠ 0 := by
          have := (Finset.mem_Icc.1 (hL.subset_Icc hnU)).1; omega
        have hnGt : cfg.hi j < L.next x := by
          by_contra hle; push Not at hle; exact hnxt ⟨hnPos, hle⟩
        have hyLe : y ≤ cfg.hi j := (Finset.mem_Icc.1 hyB).2
        have := hnmax y hyU (lt_of_le_of_lt hyLe hnGt)
        omega
    · cases hmin : b.minUncomputed with
      | none =>
        rw [hmin] at hm
        simp only [IsOptionMin] at hm ⊢
        rw [hm]; simp
      | some m =>
        rw [hmin] at hm
        simp only [IsOptionMin] at hm ⊢
        have hmx : m ≠ x := by
          intro hEq; subst hEq; exact heq hmin
        exact ⟨Finset.mem_erase.2 ⟨hmx, hm.1⟩, fun y hy => hm.2 y (Finset.mem_of_mem_erase hy)⟩
  · rw [hU_er]
    have hm := hb.maxUncomputed_spec
    unfold insertNew
    dsimp only
    split_ifs with heq hprv
    · rw [heq] at hm
      simp only [IsOptionMax] at hm ⊢
      rcases hL.prev_spec x hxU with ⟨h0, _⟩ | ⟨hpU, hplt, hpmax⟩
      · exact (hprv.1 h0).elim
      · have hpHi : L.prev x ≤ cfg.hi j :=
          le_trans (le_of_lt hplt) (Finset.mem_Icc.1 hxB).2
        have hpB : L.prev x ∈ cfg.binRange j := Finset.mem_Icc.2 ⟨hprv.2, hpHi⟩
        refine ⟨Finset.mem_erase.2 ⟨ne_of_lt hplt, Finset.mem_inter.2 ⟨hpU, hpB⟩⟩, ?_⟩
        intro y hy
        obtain ⟨hyne, hyUB⟩ := Finset.mem_erase.1 hy
        have hyx : y < x := lt_of_le_of_ne (hm.2 y hyUB) hyne
        by_contra hlt
        push Not at hlt
        have := hpmax y (Finset.mem_inter.1 hyUB).1 hlt
        omega
    · rw [heq] at hm
      simp only [IsOptionMax] at hm ⊢
      rw [Finset.eq_empty_iff_forall_notMem]
      intro y hy
      obtain ⟨hyne, hyUB⟩ := Finset.mem_erase.1 hy
      obtain ⟨hyU, hyB⟩ := Finset.mem_inter.1 hyUB
      have hyx : y < x := lt_of_le_of_ne (hm.2 y hyUB) hyne
      rcases hL.prev_spec x hxU with ⟨_, hno⟩ | ⟨hpU, hplt, hpmax⟩
      · exact hno y hyU hyx
      · have hpPos : L.prev x ≠ 0 := by
          have := (Finset.mem_Icc.1 (hL.subset_Icc hpU)).1; omega
        have hpLt : L.prev x < cfg.lo j := by
          by_contra hge; push Not at hge; exact hprv ⟨hpPos, hge⟩
        have hyGe : cfg.lo j ≤ y := (Finset.mem_Icc.1 hyB).1
        have := hpmax y hyU (lt_of_lt_of_le hpLt hyGe)
        omega
    · cases hmax : b.maxUncomputed with
      | none =>
        rw [hmax] at hm
        simp only [IsOptionMax] at hm ⊢
        rw [hm]; simp
      | some m =>
        rw [hmax] at hm
        simp only [IsOptionMax] at hm ⊢
        have hmx : m ≠ x := by
          intro hEq; subst hEq; exact heq hmax
        exact ⟨Finset.mem_erase.2 ⟨hmx, hm.1⟩, fun y hy => hm.2 y (Finset.mem_of_mem_erase hy)⟩

/-- Insertion into a different bin `d ≠ j` leaves bin `j`'s consistency invariant untouched. -/
theorem consistent_other_bin {cfg : BinConfig} {j : Fin cfg.numBins} {S U : Finset ℕ}
    {b : BinSummary} {x : ℕ} (hb : Consistent cfg j S U b) (hxNotB : x ∉ cfg.binRange j) :
    Consistent cfg j (insert x S) (U.erase x) b := by
  have hS : insert x S ∩ cfg.binRange j = S ∩ cfg.binRange j := by
    ext y; simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hyS, hyB⟩
      · exact (hxNotB hyB).elim
      · exact ⟨hyS, hyB⟩
    · rintro ⟨hyS, hyB⟩; exact ⟨Or.inr hyS, hyB⟩
  have hU : U.erase x ∩ cfg.binRange j = U ∩ cfg.binRange j := by
    ext y; simp only [Finset.mem_inter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, hyU⟩, hyB⟩; exact ⟨hyU, hyB⟩
    · rintro ⟨hyU, hyB⟩
      refine ⟨⟨?_, hyU⟩, hyB⟩
      rintro rfl; exact hxNotB hyB
  exact
    { computed_nodup := hb.computed_nodup
      computed_mem := fun y => by rw [hS]; exact hb.computed_mem y
      count_eq := hb.count_eq
      minComputed_spec := by rw [hS]; exact hb.minComputed_spec
      maxComputed_spec := by rw [hS]; exact hb.maxComputed_spec
      minUncomputed_spec := by rw [hU]; exact hb.minUncomputed_spec
      maxUncomputed_spec := by rw [hU]; exact hb.maxUncomputed_spec }

end BinSummary

/-- Complete state of the selective algorithm system (`main.tex:33,45-88`). -/
@[ext]
structure SelectiveState (cfg : BinConfig) where
  /-- First-index array `s`: `s x = i ∈ 1..k` if `x` was first computed at 1-based step `i`,
  and `0` if uncomputed (`main.tex:33`). -/
  firstIdx : ℕ → ℕ
  /-- Per-bin distribution summaries (`main.tex:58-64`). -/
  bins : Fin cfg.numBins → BinSummary
  /-- Doubly linked list of currently uncomputed sums (`main.tex:45,87`). -/
  uncomp : UncomputedList cfg.target
  /-- List `h` of sums newly computed at the most recent step, used by RVDP (`main.tex:85,115`). -/
  recent : List ℕ
  /-- Number of input values processed so far. -/
  stepsProcessed : ℕ
  /-- Cumulative number `z` of candidate sums considered (`main.tex:16,35`). -/
  totalConsidered : ℕ
  /-- Cumulative number of bin inspections performed (`main.tex:41`). -/
  binOps : ℕ

namespace SelectiveState

/-- Initial empty state before any input value is processed (`main.tex:45`). -/
@[expose] def init (cfg : BinConfig) : SelectiveState cfg where
  firstIdx _ := 0
  bins := BinSummary.initAll cfg
  uncomp := UncomputedList.initAll cfg.target
  recent := []
  stepsProcessed := 0
  totalConsidered := 0
  binOps := 0

@[simp]
theorem init_binOps (cfg : BinConfig) : (init cfg).binOps = 0 := rfl

/-- Backtracking invariant for the first-index array `s` (`main.tex:33`): every nonzero entry
`s x = i` (with `1 ≤ i ≤ k`) witnesses either `x = v[i-1]` or `x - v[i-1]` previously computed
at a strictly earlier step `< i`. -/
@[expose] def BacktrackValid (v : List ℕ) (T k : ℕ) (firstIdx : ℕ → ℕ) : Prop :=
  ∀ x i, firstIdx x = i → 0 < i →
    i ≤ k ∧ i ≤ v.length ∧ 1 ≤ x ∧ x ≤ T ∧
      let vi := v.getD (i - 1) 0
      0 < vi ∧
        (x = vi ∨ (vi < x ∧ 0 < firstIdx (x - vi) ∧ firstIdx (x - vi) < i))

/-- Master invariant of `SelectiveState` after processing the first `k` elements of `v`, with
active trackable universe `U_active ⊆ 1..T` (equal to `Finset.Icc 1 T` in standard mode, or
multiples of `d` during an IPSCD phase). -/
structure Valid {cfg : BinConfig} (v : List ℕ) (k : ℕ) (activeUniv : Finset ℕ)
    (st : SelectiveState cfg) : Prop where
  /-- Active universe lies inside `1..T`. -/
  univ_subset : activeUniv ⊆ Finset.Icc 1 cfg.target
  /-- All achieved sums lie inside the active universe. -/
  achieved_subset_univ : achievableSums (v.take k) cfg.target ⊆ activeUniv
  /-- Step counter equals `k`. -/
  steps_eq : st.stepsProcessed = k
  /-- `firstIdx x > 0` iff `x` is an achievable nonempty subset sum of `v.take k` in `1..T`. -/
  firstIdx_pos_iff : ∀ x, 0 < st.firstIdx x ↔ x ∈ achievableSums (v.take k) cfg.target
  /-- `firstIdx` satisfies the strict-index-descent backtracking invariant. -/
  backtrack : BacktrackValid v cfg.target k st.firstIdx
  /-- Every bin summary matches `S = achievableSums (v.take k) T` and `U = activeUniv \ S`. -/
  bins_consistent : ∀ j,
    BinSummary.Consistent cfg j (achievableSums (v.take k) cfg.target)
      (activeUniv \ achievableSums (v.take k) cfg.target) (st.bins j)
  /-- Uncomputed doubly linked list matches `activeUniv \ achievableSums (v.take k) T`. -/
  uncomp_consistent :
    UncomputedList.Consistent (activeUniv \ achievableSums (v.take k) cfg.target) st.uncomp
  /-- `recent` (`h`) has no duplicates. -/
  recent_nodup : st.recent.Nodup
  /-- `recent` (`h`) contains the exact sums newly created at step `k` (or `∅` for `k = 0`). -/
  recent_mem : ∀ x, x ∈ st.recent ↔
    k ≠ 0 ∧ x ∈ achievableSums (v.take k) cfg.target \ achievableSums (v.take (k - 1)) cfg.target

theorem valid_init (cfg : BinConfig) (v : List ℕ) :
    Valid v 0 (Finset.Icc 1 cfg.target) (init cfg) where
  univ_subset := Finset.Subset.refl _
  achieved_subset_univ := by simp
  steps_eq := rfl
  firstIdx_pos_iff x := by simp [init]
  backtrack x i h hpos := by simp [init] at h; omega
  bins_consistent j := by
    simp only [List.take_zero, achievableSums_nil, Finset.sdiff_empty]
    exact BinSummary.consistent_initAll cfg j
  uncomp_consistent := by
    simp only [List.take_zero, achievableSums_nil, Finset.sdiff_empty]
    exact UncomputedList.consistent_initAll cfg.target
  recent_nodup := List.nodup_nil
  recent_mem x := by simp [init]

end SelectiveState

end Papers.arxiv_2409_11076
