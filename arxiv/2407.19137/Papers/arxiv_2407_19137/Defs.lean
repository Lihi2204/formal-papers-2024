module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew J. Young, "Completely greedy coin
   sets", arXiv:2407.19137, https://arxiv.org/abs/2407.19137v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Coin Sets, Representations, Optimal and Greedy Costs

This module formalizes the foundational definitions and basic lemmas for coin sets, change-making
representations, minimal and greedy coin counts, increasing coin enumerations, prefix coin sets,
and complete greediness and uniqueness from Section 1 and Sections 3–4 of Andrew J. Young,
*"Completely greedy coin sets"* (`arXiv:2407.19137`).

## Main declarations

* `Papers.arxiv_2407_19137.IsCoinSet`: a subset of positive integers containing `1`.
* `Papers.arxiv_2407_19137.IsSubCoinSet`: a subset of a coin set containing `1`.
* `Papers.arxiv_2407_19137.IsRep`: a finitely supported multiplicity map `α : ℕ →₀ ℕ` supported
  in a coin set `C` whose weighted sum `∑ c, α c * c` equals `n`.
* `Papers.arxiv_2407_19137.repCost`: the total number of coins `∑ c, α c` in a representation.
* `Papers.arxiv_2407_19137.optCost`: the minimum number of coins `opt(n ; C)` needed to
  represent `n` using `C`.
* `Papers.arxiv_2407_19137.greatestCoin`, `Papers.arxiv_2407_19137.greedyRep`,
  `Papers.arxiv_2407_19137.grdCost`: the greatest lower bounding coin `≤ n` in `C`, the greedy
  representation obtained by repeatedly choosing `greatestCoin C n`, and its coin count
  `grd(n ; C)`.
* `Papers.arxiv_2407_19137.IsGreedy`, `Papers.arxiv_2407_19137.IsUnique`: greediness and
  uniqueness of minimal representations for a coin set.
* `Papers.arxiv_2407_19137.coin`, `Papers.arxiv_2407_19137.prefixCoinSet`,
  `Papers.arxiv_2407_19137.coinCount`: the 1-indexed increasing enumeration `c₁ < c₂ < ⋯` of a
  coin set, its `k`-element prefixes `{c₁, …, cₖ}`, and the counting function
  `n(N) = #{c ∈ C | c ≤ N}`.
* `Papers.arxiv_2407_19137.IsTotallyGreedy`, `Papers.arxiv_2407_19137.IsCompletelyGreedy`,
  `Papers.arxiv_2407_19137.IsTotallyUnique`, `Papers.arxiv_2407_19137.IsCompletelyUnique`:
  total and complete greediness and uniqueness, together with equivalence between the sub-coin-set
  and finite-prefix formulations for infinite coin sets.
* `Papers.arxiv_2407_19137.binaryCoinSet`: the infinite binary coin set `{2 ^ k | k : ℕ}`.

## Source correspondence

* Section 1: `IsCoinSet`, `IsSubCoinSet`, `IsRep`, `repCost`, `optCost`, `greatestCoin`,
  `greedyRep`, `grdCost`, `IsGreedy`, `IsTotallyGreedy`, `IsCompletelyGreedy`, `binaryCoinSet`.
* Section 3: `IsUnique`, `IsTotallyUnique`, `IsCompletelyUnique`, `coin`, `coinCount`.
* Section 4: `prefixCoinSet`, `isCompletelyGreedy_iff_forall_prefix`,
  `isCompletelyUnique_iff_forall_prefix`, `coinCount_binaryCoinSet`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2407_19137

open Finset

/-! ### Coin sets and sub-coin sets -/

/-- A coin set is a set of positive integers containing `1`. -/
def IsCoinSet (C : Set ℕ) : Prop :=
  1 ∈ C ∧ ∀ c ∈ C, 0 < c

/-- Definitional unfolding lemma for `IsCoinSet`. -/
theorem isCoinSet_def (C : Set ℕ) :
    IsCoinSet C ↔ 1 ∈ C ∧ ∀ c ∈ C, 0 < c :=
  Iff.rfl

/-- Characterization of `IsCoinSet`. -/
@[simp, grind =]
theorem isCoinSet_iff (C : Set ℕ) :
    IsCoinSet C ↔ 1 ∈ C ∧ ∀ c ∈ C, 0 < c :=
  Iff.rfl

/-- `1` belongs to every coin set. -/
theorem IsCoinSet.one_mem {C : Set ℕ} (hC : IsCoinSet C) : 1 ∈ C :=
  hC.1

/-- Every element of a coin set is positive. -/
theorem IsCoinSet.pos_of_mem {C : Set ℕ} (hC : IsCoinSet C) {c : ℕ} (hc : c ∈ C) : 0 < c :=
  hC.2 c hc

/-- Every element of a coin set is at least `1`. -/
theorem IsCoinSet.one_le_of_mem {C : Set ℕ} (hC : IsCoinSet C) {c : ℕ} (hc : c ∈ C) : 1 ≤ c :=
  hC.pos_of_mem hc

/-- Inserting a positive integer into a coin set yields a coin set. -/
theorem isCoinSet_insert {C : Set ℕ} (hC : IsCoinSet C) {a : ℕ} (ha : 0 < a) :
    IsCoinSet (insert a C) :=
  ⟨Set.mem_insert_of_mem a hC.1, fun c hc ↦ hc.elim (fun h ↦ h ▸ ha) (hC.2 c)⟩

/-- The singleton `{1}` is a coin set. -/
theorem isCoinSet_singleton_one : IsCoinSet ({1} : Set ℕ) :=
  ⟨Set.mem_singleton 1, fun _ hc ↦ hc ▸ Nat.one_pos⟩

/-- Any pair `{1, a}` with `a > 0` is a coin set. -/
theorem isCoinSet_pair {a : ℕ} (ha : 0 < a) : IsCoinSet ({1, a} : Set ℕ) := by
  rw [Set.pair_comm]
  exact isCoinSet_insert isCoinSet_singleton_one ha

/-- A sub-coin set of `C` is a subset of `C` that is itself a coin set (i.e. contains `1`). -/
def IsSubCoinSet (S C : Set ℕ) : Prop :=
  S ⊆ C ∧ 1 ∈ S

/-- Definitional unfolding lemma for `IsSubCoinSet`. -/
theorem isSubCoinSet_def (S C : Set ℕ) :
    IsSubCoinSet S C ↔ S ⊆ C ∧ 1 ∈ S :=
  Iff.rfl

/-- Characterization of `IsSubCoinSet`. -/
@[simp, grind =]
theorem isSubCoinSet_iff (S C : Set ℕ) :
    IsSubCoinSet S C ↔ S ⊆ C ∧ 1 ∈ S :=
  Iff.rfl

/-- A sub-coin set of a coin set is a coin set. -/
theorem IsSubCoinSet.isCoinSet {S C : Set ℕ} (hC : IsCoinSet C) (hSC : IsSubCoinSet S C) :
    IsCoinSet S :=
  ⟨hSC.2, fun _ hc ↦ hC.pos_of_mem (hSC.1 hc)⟩

/-- Reflexivity of `IsSubCoinSet` on coin sets. -/
theorem IsSubCoinSet.refl {C : Set ℕ} (hC : IsCoinSet C) : IsSubCoinSet C C :=
  ⟨Set.Subset.rfl, hC.1⟩

/-- Transitivity of `IsSubCoinSet`. -/
theorem IsSubCoinSet.trans {S T C : Set ℕ} (hST : IsSubCoinSet S T) (hTC : IsSubCoinSet T C) :
    IsSubCoinSet S C :=
  ⟨hST.1.trans hTC.1, hST.2⟩

/-! ### Representations and optimal cost -/

/-- A representation of `n` in `C` is a finitely supported multiplicity map `α : ℕ →₀ ℕ` supported
in `C` such that `∑ c, α c * c = n`. -/
def IsRep (C : Set ℕ) (n : ℕ) (α : ℕ →₀ ℕ) : Prop :=
  (↑α.support : Set ℕ) ⊆ C ∧ α.sum (fun c k ↦ k * c) = n

/-- Definitional unfolding lemma for `IsRep`. -/
theorem isRep_def (C : Set ℕ) (n : ℕ) (α : ℕ →₀ ℕ) :
    IsRep C n α ↔ (↑α.support : Set ℕ) ⊆ C ∧ α.sum (fun c k ↦ k * c) = n :=
  Iff.rfl

/-- Characterization of `IsRep`. -/
@[simp, grind =]
theorem isRep_iff (C : Set ℕ) (n : ℕ) (α : ℕ →₀ ℕ) :
    IsRep C n α ↔ (↑α.support : Set ℕ) ⊆ C ∧ α.sum (fun c k ↦ k * c) = n :=
  Iff.rfl

/-- The total number of coins used by a representation `α`. -/
def repCost (α : ℕ →₀ ℕ) : ℕ :=
  α.sum (fun _ k ↦ k)

/-- Definitional unfolding lemma for `repCost`. -/
theorem repCost_def (α : ℕ →₀ ℕ) :
    repCost α = α.sum (fun _ k ↦ k) :=
  rfl

/-- Cost of the empty representation. -/
@[simp]
theorem repCost_zero : repCost 0 = 0 :=
  Finsupp.sum_zero_index

/-- Cost of a single-denomination representation. -/
@[simp]
theorem repCost_single (c k : ℕ) : repCost (Finsupp.single c k) = k := by
  simp [repCost]

/-- Additivity of `repCost`. -/
@[simp]
theorem repCost_add (α β : ℕ →₀ ℕ) : repCost (α + β) = repCost α + repCost β :=
  Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- Every coin in the support of a representation is at most the target value `n`. -/
theorem IsRep.le_of_mem_support {C : Set ℕ} {n : ℕ} {α : ℕ →₀ ℕ}
    (hα : IsRep C n α) {c : ℕ} (hc : c ∈ α.support) : c ≤ n := by
  have hk : 1 ≤ α c := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hc)
  have hle : α c * c ≤ α.sum (fun x k ↦ k * x) :=
    Finset.single_le_sum (fun x _ ↦ Nat.zero_le (α x * x)) hc
  nlinarith [hα.2]

/-- No coin strictly greater than `n` can appear with nonzero multiplicity in a representation
of `n`. -/
theorem IsRep.eq_zero_of_lt {C : Set ℕ} {n : ℕ} {α : ℕ →₀ ℕ}
    (hα : IsRep C n α) {c : ℕ} (hc : n < c) : α c = 0 := by
  by_contra hne
  exact absurd (hα.le_of_mem_support (Finsupp.mem_support_iff.mpr hne)) (Nat.not_le_of_gt hc)

/-- If `repCost α = 0`, then `α = 0`. -/
theorem eq_zero_of_repCost_eq_zero {α : ℕ →₀ ℕ} (h : repCost α = 0) : α = 0 := by
  ext c
  by_contra hne
  have hmem : c ∈ α.support := Finsupp.mem_support_iff.mpr hne
  have hle : α c ≤ α.sum (fun _ k ↦ k) :=
    Finset.single_le_sum (fun x _ ↦ Nat.zero_le (α x)) hmem
  rw [← repCost_def, h] at hle
  exact hne (Nat.le_zero.mp hle)

/-- The zero map represents `0` in any set `C`. -/
theorem IsRep.zero (C : Set ℕ) : IsRep C 0 0 := by
  simp [IsRep]

/-- `n` copies of `1` represent `n` in any coin set `C`. -/
theorem IsRep.single_one {C : Set ℕ} (hC : IsCoinSet C) (n : ℕ) :
    IsRep C n (Finsupp.single 1 n) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases Finset.mem_singleton.mp (Finsupp.support_single_subset hx) with rfl
    exact hC.1
  · simp

/-- Sum of representations represents the sum of targets. -/
theorem IsRep.add {C : Set ℕ} {m n : ℕ} {α β : ℕ →₀ ℕ}
    (hα : IsRep C m α) (hβ : IsRep C n β) : IsRep C (m + n) (α + β) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp (Finsupp.support_add hx) with h | h
    · exact hα.1 h
    · exact hβ.1 h
  · rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring), hα.2, hβ.2]

/-- Representations transfer along subset inclusions. -/
theorem IsRep.mono {S C : Set ℕ} (hSC : S ⊆ C) {n : ℕ} {α : ℕ →₀ ℕ}
    (hα : IsRep S n α) : IsRep C n α :=
  ⟨hα.1.trans hSC, hα.2⟩

/-- Subtracting one copy of a coin `c` with `α c ≥ 1` yields a representation of `n - c`. -/
theorem IsRep.sub_single {C : Set ℕ} {n c : ℕ} {α : ℕ →₀ ℕ}
    (hα : IsRep C n α) (hc : 1 ≤ α c) :
    IsRep C (n - c) (Finsupp.update α c (α c - 1)) := by
  have hmem : c ∈ α.support := Finsupp.mem_support_iff.mpr (by omega)
  have hcn : c ≤ n := hα.le_of_mem_support hmem
  have hdecomp : Finsupp.update α c (α c - 1) + Finsupp.single c 1 = α := by
    ext x
    by_cases hx : x = c
    · subst hx
      simp
      omega
    · simp [hx]
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.update_apply] at hx
    split_ifs at hx with hxc
    · subst hxc
      exact hα.1 hmem
    · exact hα.1 (Finsupp.mem_support_iff.mpr hx)
  · have hsum := congrArg (fun β : ℕ →₀ ℕ ↦ β.sum fun y k ↦ k * y) hdecomp
    rw [hα.2, Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)] at hsum
    simp only [Finsupp.sum_single_index, zero_mul, one_mul] at hsum
    omega

/-- Cost after subtracting one copy of `c` with `α c ≥ 1`. -/
theorem repCost_update_sub_one {α : ℕ →₀ ℕ} {c : ℕ} (hc : 1 ≤ α c) :
    repCost (Finsupp.update α c (α c - 1)) + 1 = repCost α := by
  have hdecomp : Finsupp.update α c (α c - 1) + Finsupp.single c 1 = α := by
    ext x
    by_cases hx : x = c
    · subst hx
      simp
      omega
    · simp [hx]
  have hcost := congrArg repCost hdecomp
  simpa [repCost_add, repCost_single] using hcost

/-- Adding one copy of `c ∈ C` to a representation of `n` yields a representation of `n + c`. -/
theorem IsRep.add_single {C : Set ℕ} {n c : ℕ} (hc : c ∈ C) {α : ℕ →₀ ℕ}
    (hα : IsRep C n α) : IsRep C (n + c) (α + Finsupp.single c 1) := by
  simpa using hα.add ⟨by simp [hc], by simp⟩

/-- A representation of `n` in `C` is automatically supported on `{c ∈ C | c ≤ n}`. -/
theorem IsRep.restrict_le {C : Set ℕ} {n : ℕ} {α : ℕ →₀ ℕ} (hα : IsRep C n α) :
    IsRep {c ∈ C | c ≤ n} n α :=
  ⟨fun _ hc ↦ ⟨hα.1 hc, hα.le_of_mem_support hc⟩, hα.2⟩

/-- Two sets with the same elements `≤ n` have the exact same representations of `n`. -/
theorem isRep_congr_le {C D : Set ℕ} {n : ℕ} (hCD : ∀ x ≤ n, x ∈ C ↔ x ∈ D) (α : ℕ →₀ ℕ) :
    IsRep C n α ↔ IsRep D n α := by
  constructor <;> intro hα
  · exact ⟨fun c hc ↦ (hCD c (hα.le_of_mem_support hc)).mp (hα.1 hc), hα.2⟩
  · exact ⟨fun c hc ↦ (hCD c (hα.le_of_mem_support hc)).mpr (hα.1 hc), hα.2⟩

/-- The optimal (minimum) number of coins `opt(n ; C)` needed to represent `n` using `C`. -/
noncomputable def optCost (C : Set ℕ) (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ α, IsRep C n α ∧ repCost α = m}

/-- Definitional unfolding lemma for `optCost`. -/
theorem optCost_def (C : Set ℕ) (n : ℕ) :
    optCost C n = sInf {m : ℕ | ∃ α, IsRep C n α ∧ repCost α = m} :=
  rfl

/-- Every `n : ℕ` admits a minimal representation in a coin set `C`. -/
theorem exists_minimal_rep {C : Set ℕ} (hC : IsCoinSet C) (n : ℕ) :
    ∃ α, IsRep C n α ∧ repCost α = optCost C n :=
  Nat.sInf_mem (s := {m : ℕ | ∃ α, IsRep C n α ∧ repCost α = m})
    ⟨n, Finsupp.single 1 n, IsRep.single_one hC n, repCost_single 1 n⟩

/-- Any representation of `n` in `C` has cost at least `optCost C n`. -/
theorem optCost_le {C : Set ℕ} {n : ℕ} {α : ℕ →₀ ℕ} (hα : IsRep C n α) :
    optCost C n ≤ repCost α :=
  Nat.sInf_le ⟨α, hα, rfl⟩

/-- Lower bound criterion for `optCost C n`. -/
theorem le_optCost {C : Set ℕ} (hC : IsCoinSet C) {n m : ℕ}
    (hm : ∀ α, IsRep C n α → m ≤ repCost α) : m ≤ optCost C n := by
  obtain ⟨α, hα, hcost⟩ := exists_minimal_rep hC n
  exact hcost ▸ hm α hα

/-- Optimal cost of `0` is `0`. -/
@[simp]
theorem optCost_zero (C : Set ℕ) : optCost C 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact optCost_le (IsRep.zero C)

/-- Optimal cost of `n` is at most `n` (using all `1`s). -/
theorem optCost_le_self {C : Set ℕ} (hC : IsCoinSet C) (n : ℕ) : optCost C n ≤ n := by
  simpa using optCost_le (IsRep.single_one hC n)

/-- Optimal cost of a positive integer is positive. -/
theorem optCost_pos {C : Set ℕ} (hC : IsCoinSet C) {n : ℕ} (hn : 0 < n) : 0 < optCost C n := by
  obtain ⟨α, hα, hcost⟩ := exists_minimal_rep hC n
  rw [← hcost]
  by_contra h0
  have hzero := eq_zero_of_repCost_eq_zero (Nat.le_zero.mp (Nat.not_lt.mp h0))
  have hsum := hα.2
  rw [hzero, Finsupp.sum_zero_index] at hsum
  omega

/-- Any coin in `C` has optimal cost `1`. -/
theorem optCost_eq_one_of_mem {C : Set ℕ} (hC : IsCoinSet C) {c : ℕ} (hc : c ∈ C) :
    optCost C c = 1 := by
  apply Nat.le_antisymm
  · simpa using optCost_le (C := C) (n := c) (α := Finsupp.single c 1)
      ⟨by simp [hc], by simp⟩
  · exact optCost_pos hC (hC.pos_of_mem hc)

/-- Enlarging the coin set does not increase optimal cost. -/
theorem optCost_mono_set {S C : Set ℕ} (hSC : S ⊆ C) (hS : IsCoinSet S) (n : ℕ) :
    optCost C n ≤ optCost S n := by
  obtain ⟨α, hα, hcost⟩ := exists_minimal_rep hS n
  exact hcost ▸ optCost_le (hα.mono hSC)

/-- `optCost C n` depends only on elements of `C` that are `≤ n`. -/
theorem optCost_eq_of_le {C D : Set ℕ} (n : ℕ) (hCD : ∀ x ≤ n, x ∈ C ↔ x ∈ D) :
    optCost C n = optCost D n := by
  simp only [optCost_def, isRep_congr_le hCD]

/-- `optCost` is subadditive: `optCost C (m + n) ≤ optCost C m + optCost C n`. -/
theorem optCost_add_le {C : Set ℕ} (hC : IsCoinSet C) (m n : ℕ) :
    optCost C (m + n) ≤ optCost C m + optCost C n := by
  obtain ⟨α, hα, hca⟩ := exists_minimal_rep hC m
  obtain ⟨β, hβ, hcb⟩ := exists_minimal_rep hC n
  calc
    optCost C (m + n) ≤ repCost (α + β) := optCost_le (hα.add hβ)
    _ = optCost C m + optCost C n := by rw [repCost_add, hca, hcb]

/-! ### Greatest lower bounding coin and greedy representations -/

/-- The greatest coin in `C` that is `≤ n` (or `0` when no such coin exists). -/
noncomputable def greatestCoin (C : Set ℕ) (n : ℕ) : ℕ :=
  let _ := Classical.propDecidable
  if h : ((Finset.Icc 1 n).filter (· ∈ C)).Nonempty then
    ((Finset.Icc 1 n).filter (· ∈ C)).max' h
  else 0

/-- Membership of `greatestCoin C n` in `C` when `1 ∈ C` and `0 < n`. -/
theorem greatestCoin_mem {C : Set ℕ} (h1 : 1 ∈ C) {n : ℕ} (hn : 0 < n) :
    greatestCoin C n ∈ C := by
  let _ := Classical.propDecidable
  have hne : ((Finset.Icc 1 n).filter (· ∈ C)).Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, h1⟩⟩
  rw [greatestCoin, dite_eq_left hne]
  exact (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2

/-- `greatestCoin C n` is at least `1` when `1 ∈ C` and `0 < n`. -/
theorem one_le_greatestCoin {C : Set ℕ} (h1 : 1 ∈ C) {n : ℕ} (hn : 0 < n) :
    1 ≤ greatestCoin C n := by
  let _ := Classical.propDecidable
  have hne : ((Finset.Icc 1 n).filter (· ∈ C)).Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, h1⟩⟩
  rw [greatestCoin, dite_eq_left hne]
  exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.max'_mem _ hne)).1).1

/-- `greatestCoin C n` is always at most `n`. -/
theorem greatestCoin_le (C : Set ℕ) (n : ℕ) : greatestCoin C n ≤ n := by
  let _ := Classical.propDecidable
  by_cases hne : ((Finset.Icc 1 n).filter (· ∈ C)).Nonempty
  · rw [greatestCoin, dite_eq_left hne]
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.max'_mem _ hne)).1).2
  · rw [greatestCoin, dite_eq_right hne]
    exact Nat.zero_le n

/-- Any positive coin `c ∈ C` with `c ≤ n` satisfies `c ≤ greatestCoin C n`. -/
theorem le_greatestCoin {C : Set ℕ} (hC : IsCoinSet C) {n c : ℕ} (hc : c ∈ C) (hcn : c ≤ n) :
    c ≤ greatestCoin C n := by
  let _ := Classical.propDecidable
  have hmem : c ∈ (Finset.Icc 1 n).filter (· ∈ C) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hC.pos_of_mem hc, hcn⟩, hc⟩
  have hne : ((Finset.Icc 1 n).filter (· ∈ C)).Nonempty := ⟨c, hmem⟩
  rw [greatestCoin, dite_eq_left hne]
  exact Finset.le_max' _ c hmem

/-- Exact characterization of `greatestCoin C n = c` for `n > 0`. -/
theorem greatestCoin_eq_iff {C : Set ℕ} (hC : IsCoinSet C) {n c : ℕ} (hn : 0 < n) :
    greatestCoin C n = c ↔ c ∈ C ∧ c ≤ n ∧ ∀ x ∈ C, x ≤ n → x ≤ c := by
  constructor
  · rintro rfl
    exact ⟨greatestCoin_mem hC.1 hn, greatestCoin_le C n, fun x hx hxn ↦ le_greatestCoin hC hx hxn⟩
  · rintro ⟨hc, hcn, hmax⟩
    exact Nat.le_antisymm (hmax _ (greatestCoin_mem hC.1 hn) (greatestCoin_le C n))
      (le_greatestCoin hC hc hcn)

/-- If `c ∈ C`, then `greatestCoin C c = c`. -/
theorem greatestCoin_eq_self {C : Set ℕ} (hC : IsCoinSet C) {c : ℕ} (hc : c ∈ C) :
    greatestCoin C c = c :=
  (greatestCoin_eq_iff hC (hC.pos_of_mem hc)).mpr ⟨hc, le_rfl, fun _ _ h ↦ h⟩

/-- If `m` is the maximum element of `C` and `m ≤ n`, then `greatestCoin C n = m`. -/
theorem greatestCoin_eq_max {C : Set ℕ} (hC : IsCoinSet C) {m n : ℕ}
    (hm : m ∈ C) (hmax : ∀ c ∈ C, c ≤ m) (hmn : m ≤ n) : greatestCoin C n = m :=
  (greatestCoin_eq_iff hC (lt_of_lt_of_le (hC.pos_of_mem hm) hmn)).mpr
    ⟨hm, hmn, fun x hx _ ↦ hmax x hx⟩

/-- `greatestCoin C n` depends only on elements of `C` that are `≤ n`. -/
theorem greatestCoin_eq_of_le {C D : Set ℕ} (n : ℕ) (hCD : ∀ x ≤ n, x ∈ C ↔ x ∈ D) :
    greatestCoin C n = greatestCoin D n := by
  let _ := Classical.propDecidable
  have hfilt : (Finset.Icc 1 n).filter (· ∈ C) = (Finset.Icc 1 n).filter (· ∈ D) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact and_congr_right fun hx ↦ hCD x hx.2
  simp only [greatestCoin, hfilt]

/-- The greedy representation of `n` in `C`, obtained by repeatedly selecting `greatestCoin C n`. -/
noncomputable def greedyRep (C : Set ℕ) (n : ℕ) : ℕ →₀ ℕ :=
  let _ := Classical.propDecidable
  if h : 0 < n ∧ 1 ∈ C then
    Finsupp.single (greatestCoin C n) 1 + greedyRep C (n - greatestCoin C n)
  else 0
termination_by n
decreasing_by exact Nat.sub_lt h.1 (one_le_greatestCoin h.2 h.1)

/-- The greedy cost `grd(n ; C)`: number of coins used by the greedy representation of `n`. -/
noncomputable def grdCost (C : Set ℕ) (n : ℕ) : ℕ :=
  repCost (greedyRep C n)

/-- Definitional unfolding lemma for `grdCost`. -/
theorem grdCost_def (C : Set ℕ) (n : ℕ) :
    grdCost C n = repCost (greedyRep C n) :=
  rfl

/-- Greedy representation of `0` is `0`. -/
@[simp]
theorem greedyRep_zero (C : Set ℕ) : greedyRep C 0 = 0 := by
  rw [greedyRep]
  simp

/-- Greedy cost of `0` is `0`. -/
@[simp]
theorem grdCost_zero (C : Set ℕ) : grdCost C 0 = 0 := by
  simp [grdCost]

/-- One-step recurrence for `greedyRep` when `0 < n` and `1 ∈ C`. -/
theorem greedyRep_of_pos {C : Set ℕ} (h1 : 1 ∈ C) {n : ℕ} (hn : 0 < n) :
    greedyRep C n = Finsupp.single (greatestCoin C n) 1 + greedyRep C (n - greatestCoin C n) := by
  let _ := Classical.propDecidable
  rw [greedyRep]
  exact dite_eq_left ⟨hn, h1⟩

/-- One-step recurrence for `grdCost` when `0 < n` and `1 ∈ C`. -/
theorem grdCost_of_pos {C : Set ℕ} (h1 : 1 ∈ C) {n : ℕ} (hn : 0 < n) :
    grdCost C n = 1 + grdCost C (n - greatestCoin C n) := by
  rw [grdCost, greedyRep_of_pos h1 hn, repCost_add, repCost_single, ← grdCost]

/-- The greedy representation is a valid representation of `n` in `C`. -/
theorem isRep_greedyRep {C : Set ℕ} (hC : IsCoinSet C) (n : ℕ) :
    IsRep C n (greedyRep C n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [greedyRep_zero]
      exact IsRep.zero C
    · rw [greedyRep_of_pos hC.1 hn]
      have hlt : n - greatestCoin C n < n := Nat.sub_lt hn (one_le_greatestCoin hC.1 hn)
      have hsub : n - greatestCoin C n + greatestCoin C n = n :=
        Nat.sub_add_cancel (greatestCoin_le C n)
      have hstep := (ih (n - greatestCoin C n) hlt).add_single (greatestCoin_mem hC.1 hn)
      rw [add_comm]
      rwa [hsub] at hstep

/-- Optimal cost never exceeds greedy cost. -/
theorem optCost_le_grdCost {C : Set ℕ} (hC : IsCoinSet C) (n : ℕ) :
    optCost C n ≤ grdCost C n :=
  optCost_le (isRep_greedyRep hC n)

/-- Greedy cost of `n` is at most `n`. -/
theorem grdCost_le_self {C : Set ℕ} (h1 : 1 ∈ C) (n : ℕ) : grdCost C n ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [grdCost_of_pos h1 hn]
      have hpos := one_le_greatestCoin h1 hn
      have hle := ih (n - greatestCoin C n) (Nat.sub_lt hn hpos)
      omega

/-- Greedy cost of a coin `c ∈ C` is `1`. -/
theorem grdCost_eq_one_of_mem {C : Set ℕ} (hC : IsCoinSet C) {c : ℕ} (hc : c ∈ C) :
    grdCost C c = 1 := by
  rw [grdCost_of_pos hC.1 (hC.pos_of_mem hc), greatestCoin_eq_self hC hc,
    Nat.sub_self, grdCost_zero]

/-- `greedyRep C n` depends only on elements of `C` that are `≤ n`. -/
theorem greedyRep_eq_of_le {C D : Set ℕ} (n : ℕ) (hCD : ∀ x ≤ n, x ∈ C ↔ x ∈ D) :
    greedyRep C n = greedyRep D n := by
  let _ := Classical.propDecidable
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h1 : 1 ∈ C ↔ 1 ∈ D := hCD 1 hn
      by_cases h1C : 1 ∈ C
      · have h1D : 1 ∈ D := h1.mp h1C
        have hgc : greatestCoin C n = greatestCoin D n := greatestCoin_eq_of_le n hCD
        have hsub : n - greatestCoin C n < n := Nat.sub_lt hn (one_le_greatestCoin h1C hn)
        have hCD' : ∀ x ≤ n - greatestCoin C n, x ∈ C ↔ x ∈ D :=
          fun x hx ↦ hCD x (le_trans hx (Nat.sub_le n _))
        rw [greedyRep_of_pos h1C hn, greedyRep_of_pos h1D hn, ← hgc, ih _ hsub hCD']
      · have h1D : 1 ∉ D := fun h ↦ h1C (h1.mpr h)
        have hnC : ¬ (0 < n ∧ 1 ∈ C) := fun h ↦ h1C h.2
        have hnD : ¬ (0 < n ∧ 1 ∈ D) := fun h ↦ h1D h.2
        rw [greedyRep, dite_eq_right hnC, greedyRep, dite_eq_right hnD]

/-- `grdCost C n` depends only on elements of `C` that are `≤ n`. -/
theorem grdCost_eq_of_le {C D : Set ℕ} (n : ℕ) (hCD : ∀ x ≤ n, x ∈ C ↔ x ∈ D) :
    grdCost C n = grdCost D n := by
  simp only [grdCost, greedyRep_eq_of_le n hCD]

/-- If `m` is the maximum element of `C`, then `grdCost C (q * m + r) = q + grdCost C r`. -/
theorem grdCost_add_max {C : Set ℕ} (hC : IsCoinSet C) {m : ℕ}
    (hm : m ∈ C) (hmax : ∀ c ∈ C, c ≤ m) (q r : ℕ) :
    grdCost C (q * m + r) = q + grdCost C r := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hmpos : 0 < m := hC.pos_of_mem hm
    have hmn : m ≤ (q + 1) * m + r := by nlinarith
    have hpos : 0 < (q + 1) * m + r := lt_of_lt_of_le hmpos hmn
    rw [grdCost_of_pos hC.1 hpos, greatestCoin_eq_max hC hm hmax hmn]
    have hsub : (q + 1) * m + r - m = q * m + r := by
      rw [Nat.add_mul, one_mul, Nat.add_right_comm, Nat.add_sub_cancel]
    rw [hsub, ih]
    omega

/-! ### Greedy and unique coin sets -/

/-- A coin set `C` is greedy if `grdCost C n = optCost C n` for every positive integer `n`. -/
def IsGreedy (C : Set ℕ) : Prop :=
  ∀ n ≥ 1, grdCost C n = optCost C n

/-- Definitional unfolding lemma for `IsGreedy`. -/
theorem isGreedy_def (C : Set ℕ) :
    IsGreedy C ↔ ∀ n ≥ 1, grdCost C n = optCost C n :=
  Iff.rfl

/-- Characterization of `IsGreedy`. -/
@[simp, grind =]
theorem isGreedy_iff (C : Set ℕ) :
    IsGreedy C ↔ ∀ n ≥ 1, grdCost C n = optCost C n :=
  Iff.rfl

/-- For a greedy coin set, `grdCost C n = optCost C n` holds for all `n : ℕ` (including `0`). -/
theorem IsGreedy.grdCost_eq_optCost {C : Set ℕ} (h : IsGreedy C) (n : ℕ) :
    grdCost C n = optCost C n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact h n hn

/-- A coin set is greedy iff `grdCost C n ≤ optCost C n` for all `n ≥ 1`. -/
theorem isGreedy_iff_forall_le {C : Set ℕ} (hC : IsCoinSet C) :
    IsGreedy C ↔ ∀ n ≥ 1, grdCost C n ≤ optCost C n := by
  refine ⟨fun h n hn ↦ (h n hn).le, fun h n hn ↦ ?_⟩
  exact Nat.le_antisymm (h n hn) (optCost_le_grdCost hC n)

/-- Every singleton coin set `{1}` is greedy. -/
theorem isGreedy_singleton_one : IsGreedy ({1} : Set ℕ) := by
  rw [isGreedy_iff_forall_le isCoinSet_singleton_one]
  intro n _
  have hopt : optCost ({1} : Set ℕ) n = n := by
    apply Nat.le_antisymm (optCost_le_self isCoinSet_singleton_one n)
    refine le_optCost isCoinSet_singleton_one fun α hα ↦ ?_
    have hsupp : α.support ⊆ {1} := fun _ hx ↦ Finset.mem_singleton.mpr (hα.1 hx)
    have hsum := hα.2
    rw [Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ ↦ by simp),
      Finset.sum_singleton, mul_one] at hsum
    have hcost : repCost α = α 1 := by
      rw [repCost, Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ ↦ rfl),
        Finset.sum_singleton]
    omega
  rw [hopt]
  exact grdCost_le_self (Set.mem_singleton 1) n

/-- Every coin set `{1, a}` of cardinality at most `2` is greedy. -/
theorem isGreedy_pair {a : ℕ} (ha : 0 < a) : IsGreedy ({1, a} : Set ℕ) := by
  rcases eq_or_ne a 1 with rfl | ha1
  · simpa using isGreedy_singleton_one
  · have ha2 : 2 ≤ a := by omega
    have hC := isCoinSet_pair ha
    rw [isGreedy_iff_forall_le hC]
    intro n _
    have hmax : ∀ c ∈ ({1, a} : Set ℕ), c ≤ a := by
      rintro c (rfl | rfl) <;> omega
    have hmem_a : a ∈ ({1, a} : Set ℕ) := Set.mem_insert_of_mem 1 (Set.mem_singleton a)
    set q := n / a
    set r := n % a
    have hqr : q * a + r = n := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod n a
    have hr_lt : r < a := Nat.mod_lt n ha
    have hgrd_r : grdCost {1, a} r ≤ r := grdCost_le_self hC.1 r
    have hgrd_n : grdCost {1, a} n ≤ q + r := by
      rw [← hqr, grdCost_add_max hC hmem_a hmax q r]
      omega
    refine le_trans hgrd_n (le_optCost hC fun α hα ↦ ?_)
    have hsupp : α.support ⊆ {1, a} := by
      intro x hx
      rcases hα.1 hx with rfl | rfl <;> simp
    have hsum := hα.2
    rw [Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ ↦ by simp),
      Finset.sum_pair (by omega), mul_one] at hsum
    have hcost : repCost α = α 1 + α a := by
      rw [repCost, Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ ↦ rfl),
        Finset.sum_pair (by omega)]
    rw [hcost]
    have hqa : α a ≤ q := by
      rw [Nat.le_div_iff_mul_le ha]
      omega
    have hqa_mul : α a * a ≤ q * a := Nat.mul_le_mul_right a hqa
    have hmul : (q - α a) * a = q * a - α a * a := Nat.sub_mul q (α a) a
    have h1_ge' : q - α a ≤ (q - α a) * a := Nat.le_mul_of_pos_right _ ha
    omega

/-- A coin set `C` is unique if every positive integer has a unique minimal representation in
`C`. -/
def IsUnique (C : Set ℕ) : Prop :=
  ∀ n ≥ 1, ∃! α, IsRep C n α ∧ repCost α = optCost C n

/-- Definitional unfolding lemma for `IsUnique`. -/
theorem isUnique_def (C : Set ℕ) :
    IsUnique C ↔ ∀ n ≥ 1, ∃! α, IsRep C n α ∧ repCost α = optCost C n :=
  Iff.rfl

/-- Characterization of `IsUnique`. -/
@[simp, grind =]
theorem isUnique_iff (C : Set ℕ) :
    IsUnique C ↔ ∀ n ≥ 1, ∃! α, IsRep C n α ∧ repCost α = optCost C n :=
  Iff.rfl

/-! ### Increasing enumeration, prefixes, and counting function -/

/-- The 1-indexed `k`-th smallest element of a coin set `C` (with `coin C 0 = 0`, and `coin C k = 0`
when `C` is finite with fewer than `k` elements). -/
noncomputable def coin (C : Set ℕ) (k : ℕ) : ℕ :=
  if k = 0 then 0 else Nat.nth (· ∈ C) (k - 1)

/-- `coin C 0 = 0`. -/
@[simp]
theorem coin_zero (C : Set ℕ) : coin C 0 = 0 := by
  simp [coin]

/-- Formula for `coin C k` when `k ≥ 1`. -/
theorem coin_of_pos (C : Set ℕ) {k : ℕ} (hk : 1 ≤ k) :
    coin C k = Nat.nth (· ∈ C) (k - 1) := by
  rw [coin]
  exact ite_eq_right (by omega)

/-- The first coin of any coin set is `1`. -/
theorem coin_one {C : Set ℕ} (hC : IsCoinSet C) : coin C 1 = 1 := by
  rw [coin_of_pos C le_rfl, Nat.sub_self, Nat.nth_zero]
  exact csInf_eq_of_forall_ge_of_forall_gt_exists_lt (s := {x | x ∈ C})
    ⟨1, hC.1⟩ (fun _ hx ↦ hC.one_le_of_mem hx) (fun _ hw ↦ ⟨1, hC.1, hw⟩)

/-- Membership of `coin C k` in `C` when `k ≥ 1` (and `k ≤ C.ncard` if `C` is finite). -/
theorem coin_mem {C : Set ℕ} {k : ℕ} (hk : 1 ≤ k)
    (hcard : ∀ hf : C.Finite, k ≤ hf.toFinset.card) : coin C k ∈ C := by
  rw [coin_of_pos C hk]
  exact Nat.nth_mem (k - 1) fun hf ↦ by
    have := hcard hf
    omega

/-- Membership of `coin C k` in `C` for an infinite coin set. -/
theorem coin_mem_of_infinite {C : Set ℕ} (hinf : C.Infinite) {k : ℕ} (hk : 1 ≤ k) :
    coin C k ∈ C :=
  coin_mem hk fun hf ↦ absurd hf hinf

/-- Every coin `coin C k` is positive when `k ≥ 1` and within cardinality bounds. -/
theorem coin_pos {C : Set ℕ} (hC : IsCoinSet C) {k : ℕ} (hk : 1 ≤ k)
    (hcard : ∀ hf : C.Finite, k ≤ hf.toFinset.card) : 0 < coin C k :=
  hC.pos_of_mem (coin_mem hk hcard)

/-- Strict monotonicity of `coin C` on `1 ≤ j < k` (within cardinality bounds). -/
theorem coin_lt_coin {C : Set ℕ} {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k)
    (hcard : ∀ hf : C.Finite, k ≤ hf.toFinset.card) : coin C j < coin C k := by
  rw [coin_of_pos C hj, coin_of_pos C (by omega)]
  exact Nat.nth_lt_nth' (by omega) fun hf ↦ by
    have := hcard hf
    omega

/-- Monotonicity of `coin C` on `1 ≤ j ≤ k` (within cardinality bounds). -/
theorem coin_le_coin {C : Set ℕ} {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k)
    (hcard : ∀ hf : C.Finite, k ≤ hf.toFinset.card) : coin C j ≤ coin C k := by
  rcases eq_or_lt_of_le hjk with rfl | hlt
  · exact le_rfl
  · exact (coin_lt_coin hj hlt hcard).le

/-- Strict monotonicity of `coin C` on `1 ≤ j < k` for an infinite coin set. -/
theorem coin_lt_coin_of_infinite {C : Set ℕ} (hinf : C.Infinite) {j k : ℕ}
    (hj : 1 ≤ j) (hjk : j < k) : coin C j < coin C k :=
  coin_lt_coin hj hjk fun hf ↦ absurd hf hinf

/-- Monotonicity of `coin C` on `1 ≤ j ≤ k` for an infinite coin set. -/
theorem coin_le_coin_of_infinite {C : Set ℕ} (hinf : C.Infinite) {j k : ℕ}
    (hj : 1 ≤ j) (hjk : j ≤ k) : coin C j ≤ coin C k :=
  coin_le_coin hj hjk fun hf ↦ absurd hf hinf

/-- Every element `c ∈ C` equals `coin C k` for some `k ≥ 1` within cardinality bounds. -/
theorem exists_coin_eq {C : Set ℕ} {c : ℕ} (hc : c ∈ C) :
    ∃ k, 1 ≤ k ∧ (∀ hf : C.Finite, k ≤ hf.toFinset.card) ∧ coin C k = c := by
  obtain ⟨m, hm, hnth⟩ := Nat.exists_lt_card_nth_eq hc
  refine ⟨m + 1, by omega, fun hf ↦ by have := hm hf; omega, ?_⟩
  rw [coin_of_pos C (by omega), Nat.add_sub_cancel, hnth]

/-- For an infinite coin set, `coin C k ≥ k` for all `k : ℕ`. -/
theorem le_coin_of_infinite {C : Set ℕ} (hC : IsCoinSet C) (hinf : C.Infinite) (k : ℕ) :
    k ≤ coin C k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp [coin_one hC]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      have hlt : coin C k < coin C (k + 1) := coin_lt_coin_of_infinite hinf hk1 (by omega)
      omega

/-- The prefix of `C` consisting of its first `k` elements `{c₁, …, cₖ}` (for `k = 0`, empty). -/
noncomputable def prefixCoinSet (C : Set ℕ) (k : ℕ) : Set ℕ :=
  {c ∈ C | ∃ j, 1 ≤ j ∧ j ≤ k ∧ c = coin C j}

/-- Membership in `prefixCoinSet C k`. -/
@[simp, grind =]
theorem mem_prefixCoinSet {C : Set ℕ} {k c : ℕ} :
    c ∈ prefixCoinSet C k ↔ c ∈ C ∧ ∃ j, 1 ≤ j ∧ j ≤ k ∧ c = coin C j :=
  Iff.rfl

/-- `prefixCoinSet C k` is a subset of `C`. -/
theorem prefixCoinSet_subset (C : Set ℕ) (k : ℕ) : prefixCoinSet C k ⊆ C :=
  fun _ h ↦ h.1

/-- `prefixCoinSet C 0 = ∅`. -/
@[simp]
theorem prefixCoinSet_zero (C : Set ℕ) : prefixCoinSet C 0 = ∅ := by
  ext c
  simp only [mem_prefixCoinSet, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
  intro _ j hj1 hj0
  omega

/-- For `k ≥ 1`, `prefixCoinSet C k` is a sub-coin set of `C`. -/
theorem isSubCoinSet_prefixCoinSet {C : Set ℕ} (hC : IsCoinSet C) {k : ℕ} (hk : 1 ≤ k) :
    IsSubCoinSet (prefixCoinSet C k) C :=
  ⟨prefixCoinSet_subset C k, hC.1, 1, le_rfl, hk, (coin_one hC).symm⟩

/-- For `k ≥ 1`, `prefixCoinSet C k` is a coin set. -/
theorem isCoinSet_prefixCoinSet {C : Set ℕ} (hC : IsCoinSet C) {k : ℕ} (hk : 1 ≤ k) :
    IsCoinSet (prefixCoinSet C k) :=
  (isSubCoinSet_prefixCoinSet hC hk).isCoinSet hC

/-- `prefixCoinSet` is monotone in `k`. -/
theorem prefixCoinSet_mono (C : Set ℕ) {j k : ℕ} (hjk : j ≤ k) :
    prefixCoinSet C j ⊆ prefixCoinSet C k := by
  rintro c ⟨hc, i, hi1, hij, rfl⟩
  exact ⟨hc, i, hi1, hij.trans hjk, rfl⟩

/-- `prefixCoinSet C (k + 1) = insert (coin C (k + 1)) (prefixCoinSet C k)` when `k + 1` is
within cardinality bounds. -/
theorem prefixCoinSet_succ {C : Set ℕ} (k : ℕ)
    (hcard : ∀ hf : C.Finite, k + 1 ≤ hf.toFinset.card) :
    prefixCoinSet C (k + 1) = insert (coin C (k + 1)) (prefixCoinSet C k) := by
  ext c
  simp only [mem_prefixCoinSet, Set.mem_insert_iff]
  constructor
  · rintro ⟨hc, j, hj1, hjk, rfl⟩
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr ⟨hc, j, hj1, by omega, rfl⟩
  · rintro (rfl | ⟨hc, j, hj1, hjk, rfl⟩)
    · exact ⟨coin_mem (by omega) hcard, k + 1, by omega, le_rfl, rfl⟩
    · exact ⟨hc, j, hj1, by omega, rfl⟩

/-- `coin C k` is the maximum element of `prefixCoinSet C k` when `k ≥ 1` and within bounds. -/
theorem le_coin_of_mem_prefixCoinSet {C : Set ℕ} {k : ℕ}
    (hcard : ∀ hf : C.Finite, k ≤ hf.toFinset.card) {c : ℕ} (hc : c ∈ prefixCoinSet C k) :
    c ≤ coin C k := by
  rcases hc with ⟨_, j, hj1, hjk, rfl⟩
  exact coin_le_coin hj1 hjk hcard

/-- If `k ≥ 1` and within bounds, `coin C (k + 1)` is strictly greater than every element of
`prefixCoinSet C k`. -/
theorem mem_prefixCoinSet_lt_succ {C : Set ℕ} {k : ℕ}
    (hcard : ∀ hf : C.Finite, k + 1 ≤ hf.toFinset.card) {c : ℕ} (hc : c ∈ prefixCoinSet C k) :
    c < coin C (k + 1) := by
  rcases hc with ⟨_, j, hj1, hjk, rfl⟩
  exact coin_lt_coin hj1 (by omega) hcard

/-- For a finite coin set `C` with `n = C.ncard`, `prefixCoinSet C n = C`. -/
theorem prefixCoinSet_ncard {C : Set ℕ} (hf : C.Finite) :
    prefixCoinSet C C.ncard = C := by
  ext c
  simp only [mem_prefixCoinSet, and_iff_left_iff_imp]
  intro hc
  obtain ⟨k, hk1, hkc, rfl⟩ := exists_coin_eq hc
  refine ⟨k, hk1, ?_, rfl⟩
  rw [Set.ncard_eq_toFinset_card C hf]
  exact hkc hf

/-- Every prefix `prefixCoinSet C k` is finite. -/
theorem finite_prefixCoinSet (C : Set ℕ) (k : ℕ) : (prefixCoinSet C k).Finite := by
  have hsub : prefixCoinSet C k ⊆ ↑((Finset.Icc 1 k).image (coin C)) := by
    rintro c ⟨_, j, hj1, hjk, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hj1, hjk⟩))
  exact (Finset.finite_toSet _).subset hsub

/-- The counting function `n(N) = #{c ∈ C | c ≤ N}` of coins in `C` at most `N`. -/
noncomputable def coinCount (C : Set ℕ) (N : ℕ) : ℕ :=
  let _ := Classical.propDecidable
  ((Finset.Icc 1 N).filter (· ∈ C)).card

/-- `coinCount C N` equals the cardinality of `(Finset.Icc 1 N).filter (· ∈ C)` for any
decidable predicate instance. -/
theorem coinCount_eq_card (C : Set ℕ) (N : ℕ) [DecidablePred (· ∈ C)] :
    coinCount C N = ((Finset.Icc 1 N).filter (· ∈ C)).card := by
  let _ := Classical.propDecidable
  rw [coinCount]
  congr 1
  ext x
  simp

/-- `coinCount C 0 = 0`. -/
@[simp]
theorem coinCount_zero (C : Set ℕ) : coinCount C 0 = 0 := by
  classical
  rw [coinCount_eq_card]
  simp

/-- `coinCount C` is monotone in `N`. -/
theorem coinCount_mono (C : Set ℕ) {M N : ℕ} (hMN : M ≤ N) :
    coinCount C M ≤ coinCount C N := by
  classical
  rw [coinCount_eq_card, coinCount_eq_card]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hMN))

/-- For an infinite coin set, `coinCount C N = n` iff `coin C n ≤ N < coin C (n + 1)` (for `n ≥ 1`,
and `coinCount C N = 0` iff `N = 0`). -/
theorem coinCount_eq_iff_of_infinite {C : Set ℕ} (hC : IsCoinSet C) (hinf : C.Infinite)
    {N n : ℕ} (hn : 1 ≤ n) :
    coinCount C N = n ↔ coin C n ≤ N ∧ N < coin C (n + 1) := by
  classical
  set S := (Finset.Icc 1 N).filter (· ∈ C)
  have hS_eq : S = (Finset.Icc 1 n).image (coin C) ↔
      coin C n ≤ N ∧ N < coin C (n + 1) := by
    constructor
    · intro h
      have hcn_mem : coin C n ∈ S := by
        rw [h]
        exact Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)
      have hcn_le : coin C n ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hcn_mem).1).2
      refine ⟨hcn_le, ?_⟩
      by_contra hnot
      have hle' : coin C (n + 1) ≤ N := Nat.not_lt.mp hnot
      have hcnp1_mem : coin C (n + 1) ∈ S :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨coin_pos hC (Nat.succ_pos n) fun hf ↦ absurd hf hinf, hle'⟩,
           coin_mem_of_infinite hinf (Nat.succ_pos n)⟩
      rw [h, Finset.mem_image] at hcnp1_mem
      rcases hcnp1_mem with ⟨j, hj, hj_eq⟩
      rw [Finset.mem_Icc] at hj
      exact absurd hj_eq (coin_lt_coin_of_infinite hinf hj.1 (Nat.lt_succ_of_le hj.2)).ne
    · rintro ⟨hcn_le, hlt_np1⟩
      ext x
      simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨_, hxN⟩, hxC⟩
        obtain ⟨k, hk1, _, rfl⟩ := exists_coin_eq hxC
        refine ⟨k, ⟨hk1, ?_⟩, rfl⟩
        by_contra hkgt
        have hle1 : n + 1 ≤ k := Nat.not_le.mp hkgt
        have hle2 : coin C (n + 1) ≤ coin C k :=
          coin_le_coin_of_infinite hinf (Nat.succ_pos n) hle1
        omega
      · rintro ⟨k, ⟨hk1, hkn⟩, rfl⟩
        exact ⟨⟨coin_pos hC hk1 fun hf ↦ absurd hf hinf,
          (coin_le_coin_of_infinite hinf hk1 hkn).trans hcn_le⟩,
          coin_mem_of_infinite hinf hk1⟩
  have hinj : Set.InjOn (coin C) (Finset.Icc 1 n : Set ℕ) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
    rcases lt_trichotomy a b with h | rfl | h
    · exact absurd hab (coin_lt_coin_of_infinite hinf ha.1 h).ne
    · rfl
    · exact absurd hab.symm (coin_lt_coin_of_infinite hinf hb.1 h).ne
  constructor
  · intro hcard
    rw [coinCount_eq_card] at hcard
    have hScard : S.card = n := hcard
    have hsub : (Finset.Icc 1 n).image (coin C) ⊆ S ∨ ¬ coin C n ≤ N := by
      by_cases hcn : coin C n ≤ N
      · left
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
        rw [Finset.mem_Icc] at hk
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨coin_pos hC hk.1 fun hf ↦ absurd hf hinf,
            (coin_le_coin_of_infinite hinf hk.1 hk.2).trans hcn⟩,
           coin_mem_of_infinite hinf hk.1⟩
      · exact Or.inr hcn
    rcases hsub with hsub | hnot
    · have himg_card : ((Finset.Icc 1 n).image (coin C)).card = n := by
        rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
        omega
      have heq : (Finset.Icc 1 n).image (coin C) = S :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      exact hS_eq.mp heq.symm
    · exfalso
      have hsub2 : S ⊆ (Finset.Icc 1 (n - 1)).image (coin C) := by
        intro x hx
        obtain ⟨hxIcc, hxC⟩ := Finset.mem_filter.mp hx
        obtain ⟨_, hxN⟩ := Finset.mem_Icc.mp hxIcc
        obtain ⟨k, hk1, _, rfl⟩ := exists_coin_eq hxC
        refine Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hk1, ?_⟩)
        by_contra hkn
        have hnk : n ≤ k := by
          have hlt := Nat.not_le.mp hkn
          omega
        exact hnot ((coin_le_coin_of_infinite hinf hn hnk).trans hxN)
      have hcard2 := Finset.card_le_card hsub2
      have hcard_img2 : ((Finset.Icc 1 (n - 1)).image (coin C)).card ≤ n - 1 := by
        calc
          ((Finset.Icc 1 (n - 1)).image (coin C)).card ≤ (Finset.Icc 1 (n - 1)).card :=
            Finset.card_image_le
          _ = n - 1 := by simp
      omega
  · intro h
    have hS : S = (Finset.Icc 1 n).image (coin C) := hS_eq.mpr h
    rw [coinCount_eq_card]
    change S.card = n
    rw [hS, Finset.card_image_of_injOn hinj]
    simp

/-- For an infinite coin set and `N ≥ 1`, `coinCount C N ≥ 1`. -/
theorem one_le_coinCount_of_pos {C : Set ℕ} (hC : IsCoinSet C) {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ coinCount C N := by
  classical
  rw [coinCount_eq_card]
  have h1 : 1 ∈ (Finset.Icc 1 N).filter (· ∈ C) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hN⟩, hC.1⟩
  exact Finset.card_pos.mpr ⟨1, h1⟩

/-- For an infinite coin set, `coinCount C N → ∞` as `N → ∞`. -/
theorem tendsto_coinCount_atTop_of_infinite {C : Set ℕ} (hC : IsCoinSet C) (hinf : C.Infinite) :
    Filter.Tendsto (coinCount C) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  rcases eq_or_ne b 0 with rfl | hb
  · exact ⟨0, fun _ _ ↦ Nat.zero_le _⟩
  · refine ⟨coin C b, fun N hN ↦ ?_⟩
    have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb
    have hN1 : 1 ≤ N := le_trans (coin_pos hC hb1 fun hf ↦ absurd hf hinf) hN
    set n := coinCount C N
    have hn1 : 1 ≤ n := one_le_coinCount_of_pos hC hN1
    have hlt := ((coinCount_eq_iff_of_infinite hC hinf hn1).mp rfl).2
    by_contra hbn
    have hn_lt : n < b := Nat.not_le.mp hbn
    have hle : coin C (n + 1) ≤ coin C b := coin_le_coin_of_infinite hinf (by omega) (by omega)
    omega

/-- A coin set `C` is infinite iff `coinCount C N → ∞` as `N → ∞`. -/
theorem infinite_iff_tendsto_coinCount_atTop {C : Set ℕ} (hC : IsCoinSet C) :
    C.Infinite ↔ Filter.Tendsto (coinCount C) Filter.atTop Filter.atTop := by
  refine ⟨tendsto_coinCount_atTop_of_infinite hC, fun htend hfin ↦ ?_⟩
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp htend (hfin.toFinset.card + 1)
  have hle : coinCount C N ≤ hfin.toFinset.card := by
    classical
    rw [coinCount_eq_card]
    exact Finset.card_le_card fun x hx ↦ hfin.mem_toFinset.mpr (Finset.mem_filter.mp hx).2
  have hge := hN N le_rfl
  omega

/-- For `N ≥ 1` and an infinite coin set `C`, `coin C (coinCount C N) ≤ N`. -/
theorem coin_coinCount_le {C : Set ℕ} (hC : IsCoinSet C) (hinf : C.Infinite)
    {N : ℕ} (hN : 1 ≤ N) : coin C (coinCount C N) ≤ N :=
  ((coinCount_eq_iff_of_infinite hC hinf (one_le_coinCount_of_pos hC hN)).mp rfl).1

/-- For `N ≥ 1` and an infinite coin set `C`, `N < coin C (coinCount C N + 1)`. -/
theorem lt_coin_coinCount_succ {C : Set ℕ} (hC : IsCoinSet C) (hinf : C.Infinite)
    {N : ℕ} (hN : 1 ≤ N) : N < coin C (coinCount C N + 1) :=
  ((coinCount_eq_iff_of_infinite hC hinf (one_le_coinCount_of_pos hC hN)).mp rfl).2

/-- For `N ≥ 1` and an infinite coin set `C`, `prefixCoinSet C (coinCount C N)` agrees with `C`
on `{x | x ≤ N}`. -/
theorem prefixCoinSet_coinCount_eq_of_le {C : Set ℕ} (hC : IsCoinSet C) (hinf : C.Infinite)
    {N : ℕ} (hN : 1 ≤ N) :
    ∀ x ≤ N, x ∈ prefixCoinSet C (coinCount C N) ↔ x ∈ C := by
  intro x hxN
  refine ⟨fun h ↦ h.1, fun hxC ↦ ⟨hxC, ?_⟩⟩
  obtain ⟨k, hk1, _, rfl⟩ := exists_coin_eq hxC
  refine ⟨k, hk1, ?_, rfl⟩
  have hlt := lt_coin_coinCount_succ hC hinf hN
  by_contra hkgt
  have hle : coin C (coinCount C N + 1) ≤ coin C k :=
    coin_le_coin_of_infinite hinf (by omega) (Nat.not_le.mp hkgt)
  omega

/-- If `m` is the maximum element of `C`, then
`greedyRep C (q * m + r) = Finsupp.single m q + greedyRep C r`. -/
theorem greedyRep_add_max {C : Set ℕ} (hC : IsCoinSet C) {m : ℕ}
    (hm : m ∈ C) (hmax : ∀ c ∈ C, c ≤ m) (q r : ℕ) :
    greedyRep C (q * m + r) = Finsupp.single m q + greedyRep C r := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hmpos : 0 < m := hC.pos_of_mem hm
    have hmn : m ≤ (q + 1) * m + r := by nlinarith
    have hpos : 0 < (q + 1) * m + r := lt_of_lt_of_le hmpos hmn
    rw [greedyRep_of_pos hC.1 hpos, greatestCoin_eq_max hC hm hmax hmn]
    have hsub : (q + 1) * m + r - m = q * m + r := by
      rw [Nat.add_mul, one_mul, Nat.add_right_comm, Nat.add_sub_cancel]
    rw [hsub, ih, Finsupp.single_add, add_comm (Finsupp.single m q) (Finsupp.single m 1),
      add_assoc]

/-- For `N ≥ 1` and an infinite coin set `C`, `greatestCoin C N = coin C (coinCount C N)`. -/
theorem greatestCoin_eq_coin_coinCount {C : Set ℕ} (hC : IsCoinSet C) (hinf : C.Infinite)
    {N : ℕ} (hN : 1 ≤ N) : greatestCoin C N = coin C (coinCount C N) := by
  have hn1 : 1 ≤ coinCount C N := one_le_coinCount_of_pos hC hN
  refine (greatestCoin_eq_iff hC hN).mpr ⟨coin_mem_of_infinite hinf hn1,
    coin_coinCount_le hC hinf hN, fun x hx hxN ↦ ?_⟩
  obtain ⟨j, hj1, _, rfl⟩ := exists_coin_eq hx
  have hlt : coin C j < coin C (coinCount C N + 1) :=
    lt_of_le_of_lt hxN (lt_coin_coinCount_succ hC hinf hN)
  by_contra hjgt
  have hj_lt : coinCount C N < j := by
    by_contra hj_le
    exact hjgt (coin_le_coin_of_infinite hinf hj1 (Nat.not_lt.mp hj_le))
  have hle := coin_le_coin_of_infinite hinf (by omega : 1 ≤ coinCount C N + 1) hj_lt
  omega

/-- For an infinite coin set `C` and `k ≥ 1`, `coinCount C (coin C k) = k`. -/
theorem coinCount_coin_of_infinite {C : Set ℕ} (hC : IsCoinSet C) (hinf : C.Infinite)
    {k : ℕ} (hk : 1 ≤ k) : coinCount C (coin C k) = k :=
  (coinCount_eq_iff_of_infinite hC hinf hk).mpr
    ⟨le_rfl, coin_lt_coin_of_infinite hinf hk (Nat.lt_succ_self k)⟩

/-- For `k ≥ 1` within cardinality bounds, `c ∈ prefixCoinSet C k ↔ c ∈ C ∧ c ≤ coin C k`. -/
theorem mem_prefixCoinSet_iff_le_coin {C : Set ℕ} {k c : ℕ} (hk : 1 ≤ k)
    (hcard : ∀ hf : C.Finite, k ≤ hf.toFinset.card) :
    c ∈ prefixCoinSet C k ↔ c ∈ C ∧ c ≤ coin C k := by
  refine ⟨fun h ↦ ⟨h.1, le_coin_of_mem_prefixCoinSet hcard h⟩, fun ⟨hc, hle⟩ ↦ ⟨hc, ?_⟩⟩
  obtain ⟨j, hj1, hjc, rfl⟩ := exists_coin_eq hc
  refine ⟨j, hj1, ?_, rfl⟩
  by_contra hjk
  have hlt := coin_lt_coin hk (Nat.not_le.mp hjk) hjc
  omega

/-- For `k` within cardinality bounds, `(prefixCoinSet C k).ncard = k`. -/
theorem ncard_prefixCoinSet {C : Set ℕ} {k : ℕ}
    (hcard : ∀ hf : C.Finite, k ≤ hf.toFinset.card) :
    (prefixCoinSet C k).ncard = k := by
  classical
  have hf := finite_prefixCoinSet C k
  rw [Set.ncard_eq_toFinset_card _ hf]
  have heq : hf.toFinset = (Finset.Icc 1 k).image (coin C) := by
    ext c
    simp only [Set.Finite.mem_toFinset, mem_prefixCoinSet, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨_, j, hj1, hjk, rfl⟩
      exact ⟨j, ⟨hj1, hjk⟩, rfl⟩
    · rintro ⟨j, ⟨hj1, hjk⟩, rfl⟩
      exact ⟨coin_mem hj1 fun hf' ↦ le_trans hjk (hcard hf'), j, hj1, hjk, rfl⟩
  have hinj : Set.InjOn (coin C) (Finset.Icc 1 k : Set ℕ) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
    rcases lt_trichotomy a b with h | rfl | h
    · exact absurd hab (coin_lt_coin ha.1 h fun hf' ↦ le_trans hb.2 (hcard hf')).ne
    · rfl
    · exact absurd hab.symm (coin_lt_coin hb.1 h fun hf' ↦ le_trans ha.2 (hcard hf')).ne
  rw [heq, Finset.card_image_of_injOn hinj]
  simp

/-- If `1 ≤ k` is within bounds and `q * coin C k < coin C (k + 1)` (when `k + 1` is within
bounds), then `greedyRep C (q * coin C k) = Finsupp.single (coin C k) q`. -/
theorem greedyRep_mul_coin_of_lt {C : Set ℕ} (hC : IsCoinSet C) {k q : ℕ} (hk : 1 ≤ k)
    (hcard : ∀ hf : C.Finite, k ≤ hf.toFinset.card)
    (hlt : ∀ hf : C.Finite, k + 1 ≤ hf.toFinset.card → q * coin C k < coin C (k + 1))
    (hlt_inf : C.Infinite → q * coin C k < coin C (k + 1)) :
    greedyRep C (q * coin C k) = Finsupp.single (coin C k) q := by
  have hagree : ∀ x ≤ q * coin C k, x ∈ prefixCoinSet C k ↔ x ∈ C := by
    intro x hx
    refine ⟨fun h ↦ h.1, fun hxC ↦ ⟨hxC, ?_⟩⟩
    obtain ⟨j, hj1, hjc, rfl⟩ := exists_coin_eq hxC
    refine ⟨j, hj1, ?_, rfl⟩
    by_contra hjk
    have hk1_le_j : k + 1 ≤ j := Nat.not_le.mp hjk
    have hk1_card : ∀ hf : C.Finite, k + 1 ≤ hf.toFinset.card :=
      fun hf ↦ le_trans hk1_le_j (hjc hf)
    have hlt_ck1 : q * coin C k < coin C (k + 1) := by
      by_cases hf : C.Finite
      · exact hlt hf (hk1_card hf)
      · exact hlt_inf hf
    have hle_ck1_cj : coin C (k + 1) ≤ coin C j := coin_le_coin (Nat.succ_pos k) hk1_le_j hjc
    omega
  rw [← greedyRep_eq_of_le (q * coin C k) hagree]
  have hpk := isCoinSet_prefixCoinSet hC hk
  have hmem : coin C k ∈ prefixCoinSet C k := ⟨coin_mem hk hcard, k, hk, le_rfl, rfl⟩
  have hmax : ∀ c ∈ prefixCoinSet C k, c ≤ coin C k :=
    fun c hc ↦ le_coin_of_mem_prefixCoinSet hcard hc
  simpa using greedyRep_add_max hpk hmem hmax q 0

/-! ### Total and complete greediness and uniqueness -/

/-- A coin set `C` is totally greedy if every nonempty prefix `prefixCoinSet C k` is greedy. -/
def IsTotallyGreedy (C : Set ℕ) : Prop :=
  ∀ k ≥ 1, (∀ hf : C.Finite, k ≤ hf.toFinset.card) → IsGreedy (prefixCoinSet C k)

/-- Definitional unfolding lemma for `IsTotallyGreedy`. -/
theorem isTotallyGreedy_def (C : Set ℕ) :
    IsTotallyGreedy C ↔
      ∀ k ≥ 1, (∀ hf : C.Finite, k ≤ hf.toFinset.card) → IsGreedy (prefixCoinSet C k) :=
  Iff.rfl

/-- Characterization of `IsTotallyGreedy`. -/
@[simp, grind =]
theorem isTotallyGreedy_iff (C : Set ℕ) :
    IsTotallyGreedy C ↔
      ∀ k ≥ 1, (∀ hf : C.Finite, k ≤ hf.toFinset.card) → IsGreedy (prefixCoinSet C k) :=
  Iff.rfl

/-- A coin set `C` is completely greedy if every sub-coin set of `C` is greedy. -/
def IsCompletelyGreedy (C : Set ℕ) : Prop :=
  ∀ S, IsSubCoinSet S C → IsGreedy S

/-- Definitional unfolding lemma for `IsCompletelyGreedy`. -/
theorem isCompletelyGreedy_def (C : Set ℕ) :
    IsCompletelyGreedy C ↔ ∀ S, IsSubCoinSet S C → IsGreedy S :=
  Iff.rfl

/-- Characterization of `IsCompletelyGreedy`. -/
@[simp, grind =]
theorem isCompletelyGreedy_iff (C : Set ℕ) :
    IsCompletelyGreedy C ↔ ∀ S, IsSubCoinSet S C → IsGreedy S :=
  Iff.rfl

/-- Every completely greedy coin set is totally greedy. -/
theorem IsCompletelyGreedy.isTotallyGreedy {C : Set ℕ} (hC : IsCoinSet C)
    (hcg : IsCompletelyGreedy C) : IsTotallyGreedy C :=
  fun _ hk _ ↦ hcg _ (isSubCoinSet_prefixCoinSet hC hk)

/-- Every completely greedy coin set is greedy. -/
theorem IsCompletelyGreedy.isGreedy {C : Set ℕ} (hC : IsCoinSet C)
    (hcg : IsCompletelyGreedy C) : IsGreedy C :=
  hcg C (IsSubCoinSet.refl hC)

/-- A sub-coin set of a completely greedy coin set is completely greedy. -/
theorem IsCompletelyGreedy.subCoinSet {S C : Set ℕ} (hcg : IsCompletelyGreedy C)
    (hSC : IsSubCoinSet S C) : IsCompletelyGreedy S :=
  fun T hTS ↦ hcg T (hTS.trans hSC)

/-- A coin set `C` is totally unique if every nonempty prefix `prefixCoinSet C k` is unique. -/
def IsTotallyUnique (C : Set ℕ) : Prop :=
  ∀ k ≥ 1, (∀ hf : C.Finite, k ≤ hf.toFinset.card) → IsUnique (prefixCoinSet C k)

/-- Definitional unfolding lemma for `IsTotallyUnique`. -/
theorem isTotallyUnique_def (C : Set ℕ) :
    IsTotallyUnique C ↔
      ∀ k ≥ 1, (∀ hf : C.Finite, k ≤ hf.toFinset.card) → IsUnique (prefixCoinSet C k) :=
  Iff.rfl

/-- Characterization of `IsTotallyUnique`. -/
@[simp, grind =]
theorem isTotallyUnique_iff (C : Set ℕ) :
    IsTotallyUnique C ↔
      ∀ k ≥ 1, (∀ hf : C.Finite, k ≤ hf.toFinset.card) → IsUnique (prefixCoinSet C k) :=
  Iff.rfl

/-- A coin set `C` is completely unique if every sub-coin set of `C` is unique. -/
def IsCompletelyUnique (C : Set ℕ) : Prop :=
  ∀ S, IsSubCoinSet S C → IsUnique S

/-- Definitional unfolding lemma for `IsCompletelyUnique`. -/
theorem isCompletelyUnique_def (C : Set ℕ) :
    IsCompletelyUnique C ↔ ∀ S, IsSubCoinSet S C → IsUnique S :=
  Iff.rfl

/-- Characterization of `IsCompletelyUnique`. -/
@[simp, grind =]
theorem isCompletelyUnique_iff (C : Set ℕ) :
    IsCompletelyUnique C ↔ ∀ S, IsSubCoinSet S C → IsUnique S :=
  Iff.rfl

/-- Every completely unique coin set is totally unique. -/
theorem IsCompletelyUnique.isTotallyUnique {C : Set ℕ} (hC : IsCoinSet C)
    (hcu : IsCompletelyUnique C) : IsTotallyUnique C :=
  fun _ hk _ ↦ hcu _ (isSubCoinSet_prefixCoinSet hC hk)

/-- Every completely unique coin set is unique. -/
theorem IsCompletelyUnique.isUnique {C : Set ℕ} (hC : IsCoinSet C)
    (hcu : IsCompletelyUnique C) : IsUnique C :=
  hcu C (IsSubCoinSet.refl hC)

/-- A sub-coin set of a completely unique coin set is completely unique. -/
theorem IsCompletelyUnique.subCoinSet {S C : Set ℕ} (hcu : IsCompletelyUnique C)
    (hSC : IsSubCoinSet S C) : IsCompletelyUnique S :=
  fun T hTS ↦ hcu T (hTS.trans hSC)

/-- An infinite totally greedy coin set is greedy. -/
theorem IsTotallyGreedy.isGreedy_of_infinite {C : Set ℕ} (hC : IsCoinSet C) (hinf : C.Infinite)
    (htg : IsTotallyGreedy C) : IsGreedy C := by
  intro m hm
  set n := coinCount C m
  have hn : 1 ≤ n := one_le_coinCount_of_pos hC hm
  have hagree : ∀ x ≤ m, x ∈ prefixCoinSet C n ↔ x ∈ C :=
    prefixCoinSet_coinCount_eq_of_le hC hinf hm
  rw [← grdCost_eq_of_le m hagree, ← optCost_eq_of_le m hagree]
  exact htg n hn (fun hf ↦ absurd hf hinf) m hm

/-- An infinite totally unique coin set is unique. -/
theorem IsTotallyUnique.isUnique_of_infinite {C : Set ℕ} (hC : IsCoinSet C) (hinf : C.Infinite)
    (htu : IsTotallyUnique C) : IsUnique C := by
  intro m hm
  set n := coinCount C m
  have hn : 1 ≤ n := one_le_coinCount_of_pos hC hm
  have hagree : ∀ x ≤ m, x ∈ prefixCoinSet C n ↔ x ∈ C :=
    prefixCoinSet_coinCount_eq_of_le hC hinf hm
  have hopt : optCost (prefixCoinSet C n) m = optCost C m := optCost_eq_of_le m hagree
  obtain ⟨α, ⟨hα_rep, hα_cost⟩, huniq⟩ := htu n hn (fun hf ↦ absurd hf hinf) m hm
  refine ⟨α, ⟨(isRep_congr_le hagree α).mp hα_rep, hopt ▸ hα_cost⟩, fun β ⟨hβ_rep, hβ_cost⟩ ↦ ?_⟩
  exact huniq β ⟨(isRep_congr_le hagree β).mpr hβ_rep, hopt.symm ▸ hβ_cost⟩

/-- An infinite coin set is completely greedy iff all of its finite prefixes are completely
greedy. -/
theorem isCompletelyGreedy_iff_forall_prefix {C : Set ℕ} (hC : IsCoinSet C) (hinf : C.Infinite) :
    IsCompletelyGreedy C ↔ ∀ n ≥ 1, IsCompletelyGreedy (prefixCoinSet C n) := by
  refine ⟨fun hcg n hn ↦ hcg.subCoinSet (isSubCoinSet_prefixCoinSet hC hn), fun hcg S hSC m hm ↦ ?_⟩
  set n := coinCount C m
  have hn : 1 ≤ n := one_le_coinCount_of_pos hC hm
  have hS_coin : IsCoinSet S := hSC.isCoinSet hC
  have hsub : IsSubCoinSet (S ∩ prefixCoinSet C n) (prefixCoinSet C n) :=
    ⟨Set.inter_subset_right, hS_coin.1, (isSubCoinSet_prefixCoinSet hC hn).2⟩
  have hagree : ∀ x ≤ m, x ∈ S ∩ prefixCoinSet C n ↔ x ∈ S := by
    intro x hxm
    simp only [Set.mem_inter_iff, and_iff_left_iff_imp]
    intro hxS
    exact (prefixCoinSet_coinCount_eq_of_le hC hinf hm x hxm).mpr (hSC.1 hxS)
  rw [← grdCost_eq_of_le m hagree, ← optCost_eq_of_le m hagree]
  exact hcg n hn (S ∩ prefixCoinSet C n) hsub m hm

/-- An infinite coin set is completely unique iff all of its finite prefixes are completely
unique. -/
theorem isCompletelyUnique_iff_forall_prefix {C : Set ℕ} (hC : IsCoinSet C) (hinf : C.Infinite) :
    IsCompletelyUnique C ↔ ∀ n ≥ 1, IsCompletelyUnique (prefixCoinSet C n) := by
  refine ⟨fun hcu n hn ↦ hcu.subCoinSet (isSubCoinSet_prefixCoinSet hC hn), fun hcu S hSC m hm ↦ ?_⟩
  set n := coinCount C m
  have hn : 1 ≤ n := one_le_coinCount_of_pos hC hm
  have hS_coin : IsCoinSet S := hSC.isCoinSet hC
  have hsub : IsSubCoinSet (S ∩ prefixCoinSet C n) (prefixCoinSet C n) :=
    ⟨Set.inter_subset_right, hS_coin.1, (isSubCoinSet_prefixCoinSet hC hn).2⟩
  have hagree : ∀ x ≤ m, x ∈ S ∩ prefixCoinSet C n ↔ x ∈ S := by
    intro x hxm
    simp only [Set.mem_inter_iff, and_iff_left_iff_imp]
    intro hxS
    exact (prefixCoinSet_coinCount_eq_of_le hC hinf hm x hxm).mpr (hSC.1 hxS)
  have hopt : optCost (S ∩ prefixCoinSet C n) m = optCost S m := optCost_eq_of_le m hagree
  obtain ⟨α, ⟨hα_rep, hα_cost⟩, huniq⟩ := hcu n hn (S ∩ prefixCoinSet C n) hsub m hm
  refine ⟨α, ⟨(isRep_congr_le hagree α).mp hα_rep, hopt ▸ hα_cost⟩, fun β ⟨hβ_rep, hβ_cost⟩ ↦ ?_⟩
  exact huniq β ⟨(isRep_congr_le hagree β).mpr hβ_rep, hopt.symm ▸ hβ_cost⟩

/-! ### The infinite binary coin set -/

/-- The infinite binary coin set `B = {1, 2, 4, …, 2^k, …}`. -/
def binaryCoinSet : Set ℕ :=
  Set.range (2 ^ ·)

/-- Membership in `binaryCoinSet`. -/
@[simp, grind =]
theorem mem_binaryCoinSet {c : ℕ} : c ∈ binaryCoinSet ↔ ∃ k : ℕ, 2 ^ k = c :=
  Iff.rfl

/-- `binaryCoinSet` is a coin set. -/
theorem isCoinSet_binaryCoinSet : IsCoinSet binaryCoinSet := by
  refine ⟨⟨0, pow_zero 2⟩, ?_⟩
  rintro c ⟨k, rfl⟩
  exact pow_pos (by decide) k

/-- `binaryCoinSet` is infinite. -/
theorem binaryCoinSet_infinite : binaryCoinSet.Infinite := by
  refine Set.infinite_range_of_injective fun a b hab ↦ ?_
  exact Nat.pow_right_injective (by decide) hab

/-- The `k`-th element (1-indexed) of `binaryCoinSet` is `2 ^ (k - 1)`. -/
theorem coin_binaryCoinSet {k : ℕ} (hk : 1 ≤ k) :
    coin binaryCoinSet k = 2 ^ (k - 1) := by
  have hmono : StrictMono (fun m : ℕ ↦ 2 ^ m) :=
    fun a b hab ↦ Nat.pow_lt_pow_right (by decide) hab
  have hmem : 2 ^ (k - 1) ∈ binaryCoinSet := ⟨k - 1, rfl⟩
  obtain ⟨j, hj1, _, hj_eq⟩ := exists_coin_eq hmem
  have hj_le : j ≤ k := by
    have hinj : ∀ i ∈ Finset.Icc 1 j, ∃ e < k, coin binaryCoinSet i = 2 ^ e := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      rcases coin_mem_of_infinite binaryCoinSet_infinite hi.1 with ⟨e, he⟩
      refine ⟨e, ?_, he.symm⟩
      have hle : coin binaryCoinSet i ≤ coin binaryCoinSet j :=
        coin_le_coin_of_infinite binaryCoinSet_infinite hi.1 hi.2
      rw [← he, hj_eq] at hle
      by_contra hnot
      have hlt : 2 ^ (k - 1) < 2 ^ e := hmono (by omega)
      exact absurd (lt_of_lt_of_le hlt hle) (lt_irrefl _)
    choose e he_lt he_eq using hinj
    have he_inj : Set.InjOn (fun i ↦ if h : i ∈ Finset.Icc 1 j then e i h else 0)
        (Finset.Icc 1 j : Set ℕ) := by
      intro a ha b hb hab
      rw [Finset.mem_coe] at ha hb
      dsimp only at hab
      rw [dite_eq_left ha, dite_eq_left hb] at hab
      rcases lt_trichotomy a b with h | rfl | h
      · have hlt := coin_lt_coin_of_infinite binaryCoinSet_infinite
          (Finset.mem_Icc.mp ha).1 h
        rw [he_eq a ha, he_eq b hb, hab] at hlt
        exact absurd rfl hlt.ne
      · rfl
      · have hlt := coin_lt_coin_of_infinite binaryCoinSet_infinite
          (Finset.mem_Icc.mp hb).1 h
        rw [he_eq a ha, he_eq b hb, hab] at hlt
        exact absurd rfl hlt.ne
    have hsub :
        (Finset.Icc 1 j).image (fun i ↦ if h : i ∈ Finset.Icc 1 j then e i h else 0) ⊆
          Finset.range k := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rw [dite_eq_left hi, Finset.mem_range]
      exact he_lt i hi
    have hcard := (Finset.card_le_card hsub).trans_eq (Finset.card_range k)
    rw [Finset.card_image_of_injOn he_inj] at hcard
    simp only [Nat.card_Icc] at hcard
    omega
  have hk_le : k ≤ j := by
    have hinj : ∀ e ∈ Finset.range k, ∃ i ∈ Finset.Icc 1 j, coin binaryCoinSet i = 2 ^ e := by
      intro e he
      rw [Finset.mem_range] at he
      have he_mem : 2 ^ e ∈ binaryCoinSet := ⟨e, rfl⟩
      obtain ⟨i, hi1, _, hi_eq⟩ := exists_coin_eq he_mem
      refine ⟨i, Finset.mem_Icc.mpr ⟨hi1, ?_⟩, hi_eq⟩
      by_contra hij
      have hlt := coin_lt_coin_of_infinite binaryCoinSet_infinite hj1 (Nat.not_le.mp hij)
      rw [hj_eq, hi_eq] at hlt
      have hle : 2 ^ e ≤ 2 ^ (k - 1) := hmono.monotone (by omega)
      exact absurd (lt_of_lt_of_le hlt hle) (lt_irrefl _)
    choose i hi_mem hi_eq using hinj
    have hi_inj : Set.InjOn (fun e ↦ if h : e ∈ Finset.range k then i e h else 0)
        (Finset.range k : Set ℕ) := by
      intro a ha b hb hab
      rw [Finset.mem_coe] at ha hb
      dsimp only at hab
      rw [dite_eq_left ha, dite_eq_left hb] at hab
      have hpow : (2 ^ a : ℕ) = 2 ^ b := by
        rw [← hi_eq a ha, ← hi_eq b hb, hab]
      exact hmono.injective hpow
    have hsub :
        (Finset.range k).image (fun e ↦ if h : e ∈ Finset.range k then i e h else 0) ⊆
          Finset.Icc 1 j := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
      rw [dite_eq_left he]
      exact hi_mem e he
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hi_inj, Finset.card_range] at hcard
    simp only [Nat.card_Icc] at hcard
    omega
  obtain rfl : j = k := le_antisymm hj_le hk_le
  exact hj_eq

/-- For every `N : ℕ`, `coinCount binaryCoinSet N = Nat.clog 2 (N + 1)`. -/
@[simp]
theorem coinCount_binaryCoinSet (N : ℕ) :
    coinCount binaryCoinSet N = Nat.clog 2 (N + 1) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · set c := Nat.clog 2 (N + 1)
    have hc1 : 1 ≤ c := Nat.clog_pos (by decide) (by omega)
    rw [coinCount_eq_iff_of_infinite isCoinSet_binaryCoinSet binaryCoinSet_infinite hc1,
      coin_binaryCoinSet hc1, coin_binaryCoinSet (by omega), Nat.add_sub_cancel]
    have hlt : 2 ^ (c - 1) < N + 1 := (Nat.lt_clog_iff_pow_lt (by decide)).mp (by omega)
    have hle : N + 1 ≤ 2 ^ c := (Nat.clog_le_iff_le_pow (by decide)).mp le_rfl
    omega

end Papers.arxiv_2407_19137
