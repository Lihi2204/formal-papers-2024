module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jugal Garg, Xin Huang, Erel Segal-Halevi,
   "Improved Maximin Share Approximations for Chores by Bin Packing", arXiv:2411.04391,
   https://arxiv.org/abs/2411.04391. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.FairDivision.Indivisible.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions, Lexicographic Order, Swaps, and IDO Reduction (`arXiv:2411.04391`)

This module establishes the foundational definitions and Section 2 preliminaries of
Jugal Garg, Xin Huang, and Erel Segal-Halevi, *Improved Maximin Share Approximations for
Chores by Bin Packing* (`arXiv:2411.04391`), built on the upstream `BundleAllocation` and
`AdditiveValuation` carriers from `CslibFrontier.GameTheory.FairDivision.Indivisible.Basic`.

## Main definitions

* `Papers.arxiv_2411_04391.bundleCost`: additive cost `∑ c ∈ S, v c` of a bundle `S`.
* `Papers.arxiv_2411_04391.mms`: the `1`-out-of-`d` maximin share value
  `min_{P ∈ Π_d(M)} max_{j} v(P_j)` for a cost function `v` and `0 < d`.
* `Papers.arxiv_2411_04391.IsIDO`, `IsFactored`, `IsBivalued`, `IsPersonalizedBivalued`:
  instance classes studied in the paper.
* `Papers.arxiv_2411_04391.lexEq`, `lexLe`, `lexLt`: lexicographic bundle order (Section 2.1).
* `Papers.arxiv_2411_04391.IsLexMax`, `IsBenchmarkBundle`, `IsFirstFitValid`: benchmark bundles
  and First-Fit-Valid (FFV) tuples (`def-first-fit-valid`, `main.tex:244-247`).
* `Papers.arxiv_2411_04391.swap`: bundle swapping operation (`main.tex:416-418`).

## Main results

* `Papers.arxiv_2411_04391.exists_alloc_of_ido`: IDO reduction for chores (Huang–Lu 2021,
  `main.tex:178`).
* `Papers.arxiv_2411_04391.exists_mem_sdiff_eq_nthCost_of_lexLt`: key counting lemma underlying
  Propositions `prop-lexiffd` and `prop-HFFD-first-fit`.
-/

public section

namespace Papers.arxiv_2411_04391

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Cost functions, instance classes, and Maximin Share (MMS) -/

/-- Additive cost `∑ c ∈ S, v c` of a bundle `S : Finset (Fin m)` under cost function `v`. -/
def bundleCost {m : ℕ} (v : Fin m → ℝ) (S : Finset (Fin m)) : ℝ :=
  ∑ c ∈ S, v c

theorem bundleCost_eq_sum {m : ℕ} (v : Fin m → ℝ) (S : Finset (Fin m)) :
    bundleCost v S = ∑ c ∈ S, v c := by
  rfl

@[simp]
theorem bundleCost_empty {m : ℕ} (v : Fin m → ℝ) : bundleCost v ∅ = 0 :=
  Finset.sum_empty

@[simp]
theorem bundleCost_singleton {m : ℕ} (v : Fin m → ℝ) (c : Fin m) :
    bundleCost v {c} = v c :=
  Finset.sum_singleton _ _

theorem bundleCost_insert {m : ℕ} (v : Fin m → ℝ) {c : Fin m} {S : Finset (Fin m)}
    (hc : c ∉ S) : bundleCost v (insert c S) = v c + bundleCost v S :=
  Finset.sum_insert hc

theorem bundleCost_union {m : ℕ} (v : Fin m → ℝ) {S T : Finset (Fin m)} (h : Disjoint S T) :
    bundleCost v (S ∪ T) = bundleCost v S + bundleCost v T :=
  Finset.sum_union h

theorem bundleCost_sdiff_add {m : ℕ} (v : Fin m → ℝ) {S T : Finset (Fin m)} (h : T ⊆ S) :
    bundleCost v (S \ T) + bundleCost v T = bundleCost v S :=
  Finset.sum_sdiff h

theorem bundleCost_erase_add {m : ℕ} (v : Fin m → ℝ) {S : Finset (Fin m)} {c : Fin m}
    (hc : c ∈ S) : bundleCost v (S.erase c) + v c = bundleCost v S :=
  Finset.sum_erase_add S v hc

theorem bundleCost_nonneg {m : ℕ} {v : Fin m → ℝ} (hv : ∀ c, 0 ≤ v c) (S : Finset (Fin m)) :
    0 ≤ bundleCost v S :=
  Finset.sum_nonneg fun c _ ↦ hv c

theorem bundleCost_mono {m : ℕ} {v : Fin m → ℝ} (hv : ∀ c, 0 ≤ v c)
    {S T : Finset (Fin m)} (hST : S ⊆ T) : bundleCost v S ≤ bundleCost v T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun c _ _ ↦ hv c

theorem bundleCost_strictMono_insert {m : ℕ} {v : Fin m → ℝ} (hv : ∀ c, 0 < v c)
    {c : Fin m} {S : Finset (Fin m)} (hc : c ∉ S) :
    bundleCost v S < bundleCost v (insert c S) := by
  rw [bundleCost_insert v hc]
  linarith [hv c]

theorem bundleCost_eq_additive {n m : ℕ} (W : AdditiveValuation n m ℝ) (i : Fin n)
    (S : Finset (Fin m)) : bundleCost (W.weight i) S = W.bundleVal i S := by
  rfl

/-- All chores have strictly positive cost (`main.tex:176`). -/
def IsPositiveCost {m : ℕ} (v : Fin m → ℝ) : Prop :=
  ∀ c : Fin m, 0 < v c

theorem isPositiveCost_iff {m : ℕ} {v : Fin m → ℝ} :
    IsPositiveCost v ↔ ∀ c : Fin m, 0 < v c :=
  Iff.rfl

theorem IsPositiveCost.pos {m : ℕ} {v : Fin m → ℝ} (h : IsPositiveCost v) (c : Fin m) :
    0 < v c :=
  h c

theorem IsPositiveCost.nonneg {m : ℕ} {v : Fin m → ℝ} (h : IsPositiveCost v) (c : Fin m) :
    0 ≤ v c :=
  (h c).le

/-- All agents assign strictly positive cost to every chore (`main.tex:176`). -/
def IsPositiveProfile {n m : ℕ} (W : AdditiveValuation n m ℝ) : Prop :=
  ∀ i : Fin n, IsPositiveCost (W.weight i)

theorem isPositiveProfile_iff {n m : ℕ} {W : AdditiveValuation n m ℝ} :
    IsPositiveProfile W ↔ ∀ i : Fin n, IsPositiveCost (W.weight i) :=
  Iff.rfl

theorem IsPositiveProfile.agent {n m : ℕ} {W : AdditiveValuation n m ℝ}
    (h : IsPositiveProfile W) (i : Fin n) : IsPositiveCost (W.weight i) :=
  h i

/-- Identical-order (IDO) profile: all agents agree on the universal descending chore ordering
`0, 1, …, m - 1` (`main.tex:178`). -/
def IsIDO {n m : ℕ} (W : AdditiveValuation n m ℝ) : Prop :=
  ∀ i : Fin n, Antitone (W.weight i)

theorem isIDO_iff {n m : ℕ} {W : AdditiveValuation n m ℝ} :
    IsIDO W ↔ ∀ i : Fin n, Antitone (W.weight i) :=
  Iff.rfl

theorem IsIDO.antitone {n m : ℕ} {W : AdditiveValuation n m ℝ} (h : IsIDO W) (i : Fin n) :
    Antitone (W.weight i) :=
  h i

/-- A single cost function `v` is *factored* (divisible item sizes) if all costs are positive and
whenever `v c₁ ≤ v c₂`, `v c₂` is a positive integer multiple of `v c₁` (`main.tex:153, 461`). -/
def IsFactored {m : ℕ} (v : Fin m → ℝ) : Prop :=
  IsPositiveCost v ∧ ∀ c₁ c₂ : Fin m, v c₁ ≤ v c₂ → ∃ q : ℕ, 0 < q ∧ v c₂ = (q : ℝ) * v c₁

theorem isFactored_iff {m : ℕ} {v : Fin m → ℝ} :
    IsFactored v ↔
      IsPositiveCost v ∧ ∀ c₁ c₂ : Fin m, v c₁ ≤ v c₂ → ∃ q : ℕ, 0 < q ∧ v c₂ = (q : ℝ) * v c₁ :=
  Iff.rfl

theorem IsFactored.isPositiveCost {m : ℕ} {v : Fin m → ℝ} (h : IsFactored v) :
    IsPositiveCost v :=
  h.1

theorem IsFactored.dvd {m : ℕ} {v : Fin m → ℝ} (h : IsFactored v) {c₁ c₂ : Fin m}
    (hle : v c₁ ≤ v c₂) : ∃ q : ℕ, 0 < q ∧ v c₂ = (q : ℝ) * v c₁ :=
  h.2 c₁ c₂ hle

/-- A multi-agent profile is *factored* if every agent's cost function is factored. -/
def IsFactoredProfile {n m : ℕ} (W : AdditiveValuation n m ℝ) : Prop :=
  ∀ i : Fin n, IsFactored (W.weight i)

theorem isFactoredProfile_iff {n m : ℕ} {W : AdditiveValuation n m ℝ} :
    IsFactoredProfile W ↔ ∀ i : Fin n, IsFactored (W.weight i) :=
  Iff.rfl

theorem IsFactoredProfile.agent {n m : ℕ} {W : AdditiveValuation n m ℝ}
    (h : IsFactoredProfile W) (i : Fin n) : IsFactored (W.weight i) :=
  h i

/-- A single cost function `v` is *bivalued* with values `0 < s ≤ l` if every chore has cost
`s` or `l` (`main.tex:154, 643`). -/
def IsBivaluedWith {m : ℕ} (v : Fin m → ℝ) (s l : ℝ) : Prop :=
  0 < s ∧ s ≤ l ∧ ∀ c : Fin m, v c = s ∨ v c = l

theorem isBivaluedWith_iff {m : ℕ} {v : Fin m → ℝ} {s l : ℝ} :
    IsBivaluedWith v s l ↔ 0 < s ∧ s ≤ l ∧ ∀ c : Fin m, v c = s ∨ v c = l :=
  Iff.rfl

theorem IsBivaluedWith.s_pos {m : ℕ} {v : Fin m → ℝ} {s l : ℝ} (h : IsBivaluedWith v s l) :
    0 < s :=
  h.1

theorem IsBivaluedWith.s_le_l {m : ℕ} {v : Fin m → ℝ} {s l : ℝ} (h : IsBivaluedWith v s l) :
    s ≤ l :=
  h.2.1

theorem IsBivaluedWith.mem {m : ℕ} {v : Fin m → ℝ} {s l : ℝ} (h : IsBivaluedWith v s l)
    (c : Fin m) : v c = s ∨ v c = l :=
  h.2.2 c

/-- A single cost function `v` is *bivalued* if there exist `0 < s ≤ l` with `IsBivaluedWith`. -/
def IsBivalued {m : ℕ} (v : Fin m → ℝ) : Prop :=
  ∃ s l : ℝ, IsBivaluedWith v s l

theorem isBivalued_iff {m : ℕ} {v : Fin m → ℝ} :
    IsBivalued v ↔ ∃ s l : ℝ, IsBivaluedWith v s l :=
  Iff.rfl

/-- A multi-agent profile is *personalized bivalued* if each agent `i` has their own bivalued
cost function with positive values `s_i ≤ l_i` (`main.tex:154-155`). -/
def IsPersonalizedBivalued {n m : ℕ} (W : AdditiveValuation n m ℝ) : Prop :=
  ∀ i : Fin n, IsBivalued (W.weight i)

theorem isPersonalizedBivalued_iff {n m : ℕ} {W : AdditiveValuation n m ℝ} :
    IsPersonalizedBivalued W ↔ ∀ i : Fin n, IsBivalued (W.weight i) :=
  Iff.rfl

theorem IsPersonalizedBivalued.agent {n m : ℕ} {W : AdditiveValuation n m ℝ}
    (h : IsPersonalizedBivalued W) (i : Fin n) : IsBivalued (W.weight i) :=
  h i

theorem IsBivaluedWith.isPositiveCost {m : ℕ} {v : Fin m → ℝ} {s l : ℝ}
    (h : IsBivaluedWith v s l) : IsPositiveCost v := by
  intro c
  rcases h.2.2 c with hc | hc <;> linarith [h.1, h.2.1]

theorem IsBivalued.isPositiveCost {m : ℕ} {v : Fin m → ℝ} (h : IsBivalued v) :
    IsPositiveCost v := by
  obtain ⟨_, _, hbv⟩ := h
  exact hbv.isPositiveCost

/-- Maximum bundle cost in a `d`-bundle allocation `P` (`0 < d`). -/
noncomputable def maxBundleCost {d m : ℕ} (hd : 0 < d) (v : Fin m → ℝ)
    (P : BundleAllocation d m) : ℝ :=
  (Finset.univ.image fun j : Fin d ↦ bundleCost v (P.bundle j)).max'
    ((Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩).image _)

theorem bundleCost_le_maxBundleCost {d m : ℕ} (hd : 0 < d) (v : Fin m → ℝ)
    (P : BundleAllocation d m) (j : Fin d) :
    bundleCost v (P.bundle j) ≤ maxBundleCost hd v P := by
  classical
  unfold maxBundleCost
  exact Finset.le_max' _ _
    (Finset.mem_image_of_mem (fun k : Fin d ↦ bundleCost v (P.bundle k)) (Finset.mem_univ j))

theorem maxBundleCost_le_iff {d m : ℕ} (hd : 0 < d) (v : Fin m → ℝ)
    (P : BundleAllocation d m) (t : ℝ) :
    maxBundleCost hd v P ≤ t ↔ ∀ j : Fin d, bundleCost v (P.bundle j) ≤ t := by
  rw [maxBundleCost, Finset.max'_le_iff]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
    forall_apply_eq_imp_iff]

theorem completeAllocations_nonempty {d m : ℕ} (hd : 0 < d) :
    (BundleAllocation.completeAllocations d m).Nonempty :=
  ⟨BundleAllocation.ofAssignment (fun _ ↦ ⟨0, hd⟩),
    BundleAllocation.mem_completeAllocations_iff.mpr (BundleAllocation.isComplete_ofAssignment _)⟩

/-- The `1`-out-of-`d` maximin share value `MMS^d(M)` for cost function `v` and `0 < d`
(`main.tex:141`). -/
noncomputable def mms {m : ℕ} (d : ℕ) (hd : 0 < d) (v : Fin m → ℝ) : ℝ :=
  ((BundleAllocation.completeAllocations d m).image (maxBundleCost hd v)).min'
    ((completeAllocations_nonempty hd).image _)

theorem mms_le_maxBundleCost {d m : ℕ} (hd : 0 < d) (v : Fin m → ℝ)
    {P : BundleAllocation d m} (hP : P.IsComplete) :
    mms d hd v ≤ maxBundleCost hd v P := by
  exact Finset.min'_le _ _
    (Finset.mem_image_of_mem _ (BundleAllocation.mem_completeAllocations_iff.mpr hP))

theorem exists_mms_partition {d m : ℕ} (hd : 0 < d) (v : Fin m → ℝ) :
    ∃ P : BundleAllocation d m, P.IsComplete ∧ maxBundleCost hd v P = mms d hd v := by
  have hmem := Finset.min'_mem
    ((BundleAllocation.completeAllocations d m).image (maxBundleCost hd v))
    ((completeAllocations_nonempty hd).image _)
  obtain ⟨P, hP, hEq⟩ := Finset.mem_image.mp hmem
  exact ⟨P, BundleAllocation.mem_completeAllocations_iff.mp hP, hEq⟩

theorem mms_le_iff {d m : ℕ} (hd : 0 < d) (v : Fin m → ℝ) (t : ℝ) :
    mms d hd v ≤ t ↔
      ∃ P : BundleAllocation d m, P.IsComplete ∧ ∀ j : Fin d, bundleCost v (P.bundle j) ≤ t := by
  constructor
  · intro h
    obtain ⟨P, hP, hEq⟩ := exists_mms_partition hd v
    exact ⟨P, hP, (maxBundleCost_le_iff hd v P t).mp (hEq.le.trans h)⟩
  · rintro ⟨P, hP, hle⟩
    exact (mms_le_maxBundleCost hd v hP).trans ((maxBundleCost_le_iff hd v P t).mpr hle)

theorem cost_le_mms {d m : ℕ} (hd : 0 < d) {v : Fin m → ℝ} (hv : ∀ c, 0 ≤ v c) (c : Fin m) :
    v c ≤ mms d hd v := by
  obtain ⟨P, hP, hEq⟩ := exists_mms_partition hd v
  obtain ⟨j, hj⟩ := hP c
  calc v c = bundleCost v {c} := (bundleCost_singleton v c).symm
    _ ≤ bundleCost v (P.bundle j) := bundleCost_mono hv (Finset.singleton_subset_iff.mpr hj)
    _ ≤ maxBundleCost hd v P := bundleCost_le_maxBundleCost hd v P j
    _ = mms d hd v := hEq

theorem totalCost_le_mul_mms {d m : ℕ} (hd : 0 < d) (v : Fin m → ℝ) :
    bundleCost v Finset.univ ≤ (d : ℝ) * mms d hd v := by
  obtain ⟨P, hP, hEq⟩ := exists_mms_partition hd v
  have hpart : Finset.univ = Finset.univ.biUnion P.bundle :=
    (BundleAllocation.isComplete_iff_allocatedGoods_eq_univ.mp hP).symm
  have hsum : bundleCost v Finset.univ = ∑ j : Fin d, bundleCost v (P.bundle j) := by
    rw [bundleCost, hpart, Finset.sum_biUnion]
    · rfl
    · intro x _ y _ hxy
      exact P.pairwiseDisjoint hxy
  rw [hsum]
  calc ∑ j : Fin d, bundleCost v (P.bundle j)
      ≤ ∑ _j : Fin d, mms d hd v := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [← hEq]
        exact bundleCost_le_maxBundleCost hd v P j
    _ = (d : ℝ) * mms d hd v := by simp

theorem mms_nonneg {d m : ℕ} (hd : 0 < d) {v : Fin m → ℝ} (hv : ∀ c, 0 ≤ v c) :
    0 ≤ mms d hd v := by
  obtain ⟨P, _, hEq⟩ := exists_mms_partition hd v
  rw [← hEq]
  exact (bundleCost_nonneg hv _).trans (bundleCost_le_maxBundleCost hd v P ⟨0, hd⟩)

theorem mms_comp_equiv {d m : ℕ} (hd : 0 < d) (v : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    mms d hd (v ∘ σ) = mms d hd v := by
  apply le_antisymm
  · rw [mms_le_iff]
    obtain ⟨P, hP, hEq⟩ := exists_mms_partition hd v
    refine ⟨⟨fun j ↦ (P.bundle j).map σ.symm.toEmbedding, fun x y hxy ↦ ?_⟩, ?_, ?_⟩
    · exact (Finset.disjoint_map _).mpr (P.pairwiseDisjoint hxy)
    · intro c
      obtain ⟨j, hj⟩ := hP (σ c)
      exact ⟨j, Finset.mem_map.mpr ⟨σ c, hj, by simp⟩⟩
    · intro j
      have hsum : bundleCost (v ∘ σ) ((P.bundle j).map σ.symm.toEmbedding) =
          bundleCost v (P.bundle j) := by
        simp [bundleCost, Finset.sum_map]
      rw [hsum, ← hEq]
      exact bundleCost_le_maxBundleCost hd v P j
  · rw [mms_le_iff]
    obtain ⟨P, hP, hEq⟩ := exists_mms_partition hd (v ∘ σ)
    refine ⟨⟨fun j ↦ (P.bundle j).map σ.toEmbedding, fun x y hxy ↦ ?_⟩, ?_, ?_⟩
    · exact (Finset.disjoint_map _).mpr (P.pairwiseDisjoint hxy)
    · intro c
      obtain ⟨j, hj⟩ := hP (σ.symm c)
      exact ⟨j, Finset.mem_map.mpr ⟨σ.symm c, hj, by simp⟩⟩
    · intro j
      have hsum : bundleCost v ((P.bundle j).map σ.toEmbedding) =
          bundleCost (v ∘ σ) (P.bundle j) := by
        simp [bundleCost, Finset.sum_map]
      rw [hsum, ← hEq]
      exact bundleCost_le_maxBundleCost hd (v ∘ σ) P j

/-! ### Chore ordering, sorted bundles, and lexicographic order (`main.tex:192-209`) -/

/-- Universal descending-cost order on chores `Fin m`: larger cost first, ties broken by smaller
index (`main.tex:192`). When `Antitone v`, this agrees with `≤` on `Fin m`. -/
def choreOrd {m : ℕ} (v : Fin m → ℝ) (c₁ c₂ : Fin m) : Prop :=
  v c₂ < v c₁ ∨ (v c₁ = v c₂ ∧ c₁ ≤ c₂)

theorem choreOrd_iff {m : ℕ} (v : Fin m → ℝ) (c₁ c₂ : Fin m) :
    choreOrd v c₁ c₂ ↔ v c₂ < v c₁ ∨ (v c₁ = v c₂ ∧ c₁ ≤ c₂) :=
  Iff.rfl

theorem choreOrd_refl {m : ℕ} (v : Fin m → ℝ) (c : Fin m) : choreOrd v c c :=
  Or.inr ⟨rfl, le_rfl⟩

theorem choreOrd_trans {m : ℕ} (v : Fin m → ℝ) {a b c : Fin m}
    (hab : choreOrd v a b) (hbc : choreOrd v b c) : choreOrd v a c := by
  rcases hab with h₁ | ⟨he₁, hl₁⟩ <;> rcases hbc with h₂ | ⟨he₂, hl₂⟩
  · exact Or.inl (h₂.trans h₁)
  · exact Or.inl (he₂ ▸ h₁)
  · exact Or.inl (he₁.symm ▸ h₂)
  · exact Or.inr ⟨he₁.trans he₂, hl₁.trans hl₂⟩

theorem choreOrd_antisymm {m : ℕ} (v : Fin m → ℝ) {a b : Fin m}
    (hab : choreOrd v a b) (hba : choreOrd v b a) : a = b := by
  rcases hab with h₁ | ⟨he₁, hl₁⟩ <;> rcases hba with h₂ | ⟨he₂, hl₂⟩
  · exact (lt_asymm h₁ h₂).elim
  · exact (lt_irrefl (v a) (he₂ ▸ h₁)).elim
  · exact (lt_irrefl (v b) (he₁ ▸ h₂)).elim
  · exact le_antisymm hl₁ hl₂

theorem choreOrd_total {m : ℕ} (v : Fin m → ℝ) (a b : Fin m) :
    choreOrd v a b ∨ choreOrd v b a := by
  rcases lt_trichotomy (v a) (v b) with h | h | h
  · exact Or.inr (Or.inl h)
  · rcases le_total a b with hab | hba
    · exact Or.inl (Or.inr ⟨h, hab⟩)
    · exact Or.inr (Or.inr ⟨h.symm, hba⟩)
  · exact Or.inl (Or.inl h)

theorem choreOrd_iff_le_of_antitone {m : ℕ} {v : Fin m → ℝ} (hv : Antitone v) {a b : Fin m} :
    choreOrd v a b ↔ a ≤ b := by
  constructor
  · rintro (h | ⟨_, hle⟩)
    · by_contra hba
      exact not_lt.mpr (hv (le_of_not_ge hba)) h
    · exact hle
  · intro hab
    rcases lt_or_eq_of_le (hv hab) with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq.symm, hab⟩

theorem cost_ge_of_choreOrd {m : ℕ} {v : Fin m → ℝ} {a b : Fin m} (h : choreOrd v a b) :
    v b ≤ v a := by
  rcases h with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.ge

/-- Bundle `B` sorted in descending `v`-cost order, breaking ties by universal index
(`main.tex:192`). -/
noncomputable def sortedBundle {m : ℕ} (v : Fin m → ℝ) (B : Finset (Fin m)) : List (Fin m) := by
  classical
  have : Std.Total (choreOrd v) := ⟨choreOrd_total v⟩
  have : IsTrans (Fin m) (choreOrd v) := ⟨fun _ _ _ ↦ choreOrd_trans v⟩
  have : Std.Antisymm (choreOrd v) := ⟨fun _ _ ↦ choreOrd_antisymm v⟩
  exact B.sort (choreOrd v)

theorem mem_sortedBundle {m : ℕ} (v : Fin m → ℝ) (B : Finset (Fin m)) (c : Fin m) :
    c ∈ sortedBundle v B ↔ c ∈ B := by
  classical
  have : Std.Total (choreOrd v) := ⟨choreOrd_total v⟩
  have : IsTrans (Fin m) (choreOrd v) := ⟨fun _ _ _ ↦ choreOrd_trans v⟩
  have : Std.Antisymm (choreOrd v) := ⟨fun _ _ ↦ choreOrd_antisymm v⟩
  simp [sortedBundle]

theorem length_sortedBundle {m : ℕ} (v : Fin m → ℝ) (B : Finset (Fin m)) :
    (sortedBundle v B).length = B.card := by
  classical
  have : Std.Total (choreOrd v) := ⟨choreOrd_total v⟩
  have : IsTrans (Fin m) (choreOrd v) := ⟨fun _ _ _ ↦ choreOrd_trans v⟩
  have : Std.Antisymm (choreOrd v) := ⟨fun _ _ ↦ choreOrd_antisymm v⟩
  simp [sortedBundle]

theorem nodup_sortedBundle {m : ℕ} (v : Fin m → ℝ) (B : Finset (Fin m)) :
    (sortedBundle v B).Nodup := by
  classical
  have : Std.Total (choreOrd v) := ⟨choreOrd_total v⟩
  have : IsTrans (Fin m) (choreOrd v) := ⟨fun _ _ _ ↦ choreOrd_trans v⟩
  have : Std.Antisymm (choreOrd v) := ⟨fun _ _ ↦ choreOrd_antisymm v⟩
  exact B.sort_nodup (choreOrd v)

theorem pairwise_sortedBundle {m : ℕ} (v : Fin m → ℝ) (B : Finset (Fin m)) :
    (sortedBundle v B).Pairwise (choreOrd v) := by
  classical
  have : Std.Total (choreOrd v) := ⟨choreOrd_total v⟩
  have : IsTrans (Fin m) (choreOrd v) := ⟨fun _ _ _ ↦ choreOrd_trans v⟩
  have : Std.Antisymm (choreOrd v) := ⟨fun _ _ ↦ choreOrd_antisymm v⟩
  exact B.pairwise_sort (choreOrd v)

theorem pairwise_cost_sortedBundle {m : ℕ} (v : Fin m → ℝ) (B : Finset (Fin m)) :
    ((sortedBundle v B).map v).Pairwise (· ≥ ·) := by
  rw [List.pairwise_map]
  exact (pairwise_sortedBundle v B).imp fun h ↦ cost_ge_of_choreOrd h

theorem sum_map_sortedBundle {m : ℕ} (v : Fin m → ℝ) (B : Finset (Fin m)) :
    ((sortedBundle v B).map v).sum = bundleCost v B := by
  classical
  have haux : ∀ l : List (Fin m), l.Nodup → (l.map v).sum = ∑ c ∈ l.toFinset, v c := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a cs ih =>
        intro hnd
        obtain ⟨ha, hcs⟩ := List.nodup_cons.mp hnd
        rw [List.map_cons, List.sum_cons, List.toFinset_cons,
          Finset.sum_insert (by simpa using ha), ih hcs]
  rw [haux _ (nodup_sortedBundle v B), bundleCost]
  congr 1
  ext c
  simp [mem_sortedBundle]

/-- Cost `v(B[p])` of the `p`-th largest chore in `B` (0-indexed), extended by `0` for `p ≥ |B|`
(`main.tex:192`). -/
noncomputable def nthCost {m : ℕ} (v : Fin m → ℝ) (B : Finset (Fin m)) (p : ℕ) : ℝ :=
  if h : p < (sortedBundle v B).length then v ((sortedBundle v B)[p]) else 0

theorem nthCost_eq_getElem {m : ℕ} (v : Fin m → ℝ) (B : Finset (Fin m)) {p : ℕ}
    (hp : p < (sortedBundle v B).length) :
    nthCost v B p = v (sortedBundle v B)[p] := by
  simp [nthCost, hp]

theorem nthCost_eq_zero_of_ge {m : ℕ} (v : Fin m → ℝ) (B : Finset (Fin m)) {p : ℕ}
    (hp : B.card ≤ p) : nthCost v B p = 0 := by
  rw [nthCost]
  split_ifs with h
  · rw [length_sortedBundle] at h
    omega
  · rfl

theorem nthCost_pos_of_lt {m : ℕ} {v : Fin m → ℝ} (hv : IsPositiveCost v)
    (B : Finset (Fin m)) {p : ℕ} (hp : p < B.card) : 0 < nthCost v B p := by
  rw [nthCost]
  split_ifs with h
  · exact hv _
  · rw [length_sortedBundle] at h
    omega

theorem nthCost_nonneg {m : ℕ} {v : Fin m → ℝ} (hv : ∀ c, 0 ≤ v c)
    (B : Finset (Fin m)) (p : ℕ) : 0 ≤ nthCost v B p := by
  rw [nthCost]
  split_ifs
  · exact hv _
  · exact le_rfl

theorem nthCost_antitone {m : ℕ} {v : Fin m → ℝ} (hv : ∀ c, 0 ≤ v c) (B : Finset (Fin m)) :
    Antitone (nthCost v B) := by
  intro i j hij
  rw [nthCost, nthCost]
  split_ifs with hj hi hi
  · rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact cost_ge_of_choreOrd
        (List.pairwise_iff_getElem.mp (pairwise_sortedBundle v B) i j hi hj hlt)
  · omega
  · exact hv _
  · exact le_rfl

theorem sum_nthCost_eq_bundleCost {m : ℕ} (v : Fin m → ℝ) (B : Finset (Fin m)) :
    ∑ p ∈ Finset.range B.card, nthCost v B p = bundleCost v B := by
  rw [← sum_map_sortedBundle, ← length_sortedBundle v B]
  have h : ∀ l : List (Fin m),
      ∑ p ∈ Finset.range l.length, (if h : p < l.length then v l[p] else 0) = (l.map v).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a cs ih =>
        change (∑ p ∈ Finset.range (cs.length + 1),
          if h : p < (a :: cs).length then v (a :: cs)[p] else 0) = (List.map v (a :: cs)).sum
        rw [Finset.sum_range_succ', List.map_cons, List.sum_cons, add_comm]
        congr 1
        rw [← ih]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hpl : p < cs.length := Finset.mem_range.mp hp
        simp [hpl]
  simpa [nthCost] using h (sortedBundle v B)

theorem sum_nthCost_prefix_le {m : ℕ} {v : Fin m → ℝ} (hv : ∀ c, 0 ≤ v c)
    (B : Finset (Fin m)) (k : ℕ) :
    ∑ p ∈ Finset.range k, nthCost v B p ≤ bundleCost v B := by
  rw [← sum_nthCost_eq_bundleCost]
  rcases le_total k B.card with hle | hge
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle)
      fun p _ _ ↦ nthCost_nonneg hv B p
  · have hEq : ∑ p ∈ Finset.range k, nthCost v B p =
        ∑ p ∈ Finset.range B.card, nthCost v B p := by
      refine (Finset.sum_subset (Finset.range_mono hge) fun p _ hp ↦ ?_).symm
      exact nthCost_eq_zero_of_ge v B (by simpa [Finset.mem_range] using hp)
    exact hEq.le

/-- Lexicographic equality `B₁ =_lex B₂` (`main.tex:195`). -/
def lexEq {m : ℕ} (v : Fin m → ℝ) (B₁ B₂ : Finset (Fin m)) : Prop :=
  ∀ p : ℕ, nthCost v B₁ p = nthCost v B₂ p

theorem lexEq_iff {m : ℕ} {v : Fin m → ℝ} {B₁ B₂ : Finset (Fin m)} :
    lexEq v B₁ B₂ ↔ ∀ p : ℕ, nthCost v B₁ p = nthCost v B₂ p :=
  Iff.rfl

theorem lexEq.nthCost_eq {m : ℕ} {v : Fin m → ℝ} {B₁ B₂ : Finset (Fin m)}
    (h : lexEq v B₁ B₂) (p : ℕ) : nthCost v B₁ p = nthCost v B₂ p :=
  h p

/-- Strict lexicographic order `B₁ <_lex B₂` (`main.tex:195, 199`). -/
def lexLt {m : ℕ} (v : Fin m → ℝ) (B₁ B₂ : Finset (Fin m)) : Prop :=
  ∃ q : ℕ, (∀ p < q, nthCost v B₁ p = nthCost v B₂ p) ∧ nthCost v B₁ q < nthCost v B₂ q

theorem lexLt_iff {m : ℕ} {v : Fin m → ℝ} {B₁ B₂ : Finset (Fin m)} :
    lexLt v B₁ B₂ ↔
      ∃ q : ℕ, (∀ p < q, nthCost v B₁ p = nthCost v B₂ p) ∧ nthCost v B₁ q < nthCost v B₂ q :=
  Iff.rfl

/-- Weak lexicographic order `B₁ ≤_lex B₂` (`main.tex:195`). -/
def lexLe {m : ℕ} (v : Fin m → ℝ) (B₁ B₂ : Finset (Fin m)) : Prop :=
  lexEq v B₁ B₂ ∨ lexLt v B₁ B₂

theorem lexLe_iff {m : ℕ} {v : Fin m → ℝ} {B₁ B₂ : Finset (Fin m)} :
    lexLe v B₁ B₂ ↔ lexEq v B₁ B₂ ∨ lexLt v B₁ B₂ :=
  Iff.rfl

theorem lexLe_of_lexEq {m : ℕ} {v : Fin m → ℝ} {B₁ B₂ : Finset (Fin m)}
    (h : lexEq v B₁ B₂) : lexLe v B₁ B₂ :=
  Or.inl h

theorem lexLe_of_lexLt {m : ℕ} {v : Fin m → ℝ} {B₁ B₂ : Finset (Fin m)}
    (h : lexLt v B₁ B₂) : lexLe v B₁ B₂ :=
  Or.inr h

theorem lexEq_refl {m : ℕ} (v : Fin m → ℝ) (B : Finset (Fin m)) : lexEq v B B :=
  fun _ ↦ rfl

theorem lexEq_symm {m : ℕ} {v : Fin m → ℝ} {B₁ B₂ : Finset (Fin m)} (h : lexEq v B₁ B₂) :
    lexEq v B₂ B₁ :=
  fun p ↦ (h p).symm

theorem lexEq_trans {m : ℕ} {v : Fin m → ℝ} {B₁ B₂ B₃ : Finset (Fin m)}
    (h₁ : lexEq v B₁ B₂) (h₂ : lexEq v B₂ B₃) : lexEq v B₁ B₃ :=
  fun p ↦ (h₁ p).trans (h₂ p)

theorem lexLe_refl {m : ℕ} (v : Fin m → ℝ) (B : Finset (Fin m)) : lexLe v B B :=
  Or.inl (lexEq_refl v B)

theorem lexLt_irrefl {m : ℕ} (v : Fin m → ℝ) (B : Finset (Fin m)) : ¬ lexLt v B B := by
  rintro ⟨q, _, hlt⟩
  exact lt_irrefl _ hlt

theorem lexLt_asymm {m : ℕ} {v : Fin m → ℝ} {B₁ B₂ : Finset (Fin m)}
    (h : lexLt v B₁ B₂) : ¬ lexLt v B₂ B₁ := by
  rintro ⟨q₂, heq₂, hlt₂⟩
  obtain ⟨q₁, heq₁, hlt₁⟩ := h
  rcases lt_trichotomy q₁ q₂ with hlt | rfl | hgt
  · exact lt_irrefl _ (heq₂ q₁ hlt ▸ hlt₁)
  · exact lt_asymm hlt₁ hlt₂
  · exact lt_irrefl _ (heq₁ q₂ hgt ▸ hlt₂)

theorem lexLt_trans {m : ℕ} {v : Fin m → ℝ} {B₁ B₂ B₃ : Finset (Fin m)}
    (h₁ : lexLt v B₁ B₂) (h₂ : lexLt v B₂ B₃) : lexLt v B₁ B₃ := by
  obtain ⟨q₁, heq₁, hlt₁⟩ := h₁
  obtain ⟨q₂, heq₂, hlt₂⟩ := h₂
  rcases lt_trichotomy q₁ q₂ with hlt | rfl | hgt
  · refine ⟨q₁, fun p hp ↦ (heq₁ p hp).trans (heq₂ p (hp.trans hlt)), ?_⟩
    rwa [← heq₂ q₁ hlt]
  · exact ⟨q₁, fun p hp ↦ (heq₁ p hp).trans (heq₂ p hp), hlt₁.trans hlt₂⟩
  · refine ⟨q₂, fun p hp ↦ (heq₁ p (hp.trans hgt)).trans (heq₂ p hp), ?_⟩
    rwa [heq₁ q₂ hgt]

theorem lexLe_trans {m : ℕ} {v : Fin m → ℝ} {B₁ B₂ B₃ : Finset (Fin m)}
    (h₁ : lexLe v B₁ B₂) (h₂ : lexLe v B₂ B₃) : lexLe v B₁ B₃ := by
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact Or.inl (lexEq_trans h₁ h₂)
  · obtain ⟨q, heq, hlt⟩ := h₂
    exact Or.inr ⟨q, fun p hp ↦ (h₁ p).trans (heq p hp), by rwa [h₁ q]⟩
  · obtain ⟨q, heq, hlt⟩ := h₁
    exact Or.inr ⟨q, fun p hp ↦ (heq p hp).trans (h₂ p), by rwa [← h₂ q]⟩
  · exact Or.inr (lexLt_trans h₁ h₂)

theorem lex_trichotomy {m : ℕ} (v : Fin m → ℝ) (B₁ B₂ : Finset (Fin m)) :
    lexLt v B₁ B₂ ∨ lexEq v B₁ B₂ ∨ lexLt v B₂ B₁ := by
  classical
  by_cases heq : lexEq v B₁ B₂
  · exact Or.inr (Or.inl heq)
  · have hex : ∃ p, nthCost v B₁ p ≠ nthCost v B₂ p := by
      simpa [lexEq] using heq
    let q := Nat.find hex
    have hq_ne : nthCost v B₁ q ≠ nthCost v B₂ q := Nat.find_spec hex
    have hq_min : ∀ p < q, nthCost v B₁ p = nthCost v B₂ p := fun p hp ↦
      by_contra fun hne ↦ Nat.find_min hex hp hne
    rcases lt_or_gt_of_ne hq_ne with hlt | hgt
    · exact Or.inl ⟨q, hq_min, hlt⟩
    · exact Or.inr (Or.inr ⟨q, fun p hp ↦ (hq_min p hp).symm, hgt⟩)

theorem lexLe_total {m : ℕ} (v : Fin m → ℝ) (B₁ B₂ : Finset (Fin m)) :
    lexLe v B₁ B₂ ∨ lexLe v B₂ B₁ := by
  rcases lex_trichotomy v B₁ B₂ with h | h | h
  · exact Or.inl (Or.inr h)
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem not_lexLt_iff_lexLe {m : ℕ} (v : Fin m → ℝ) (B₁ B₂ : Finset (Fin m)) :
    ¬ lexLt v B₂ B₁ ↔ lexLe v B₁ B₂ := by
  constructor
  · intro h
    rcases lex_trichotomy v B₁ B₂ with hlt | heq | hgt
    · exact Or.inr hlt
    · exact Or.inl heq
    · exact (h hgt).elim
  · rintro (heq | hlt) hgt
    · obtain ⟨q, _, hq⟩ := hgt
      exact lt_irrefl _ (heq q ▸ hq)
    · exact lexLt_asymm hlt hgt

theorem lexEq_iff_card_and_costs {m : ℕ} {v : Fin m → ℝ} (hv : IsPositiveCost v)
    {B₁ B₂ : Finset (Fin m)} :
    lexEq v B₁ B₂ ↔ (sortedBundle v B₁).map v = (sortedBundle v B₂).map v := by
  constructor
  · intro h
    have hcard : B₁.card = B₂.card := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h0 := nthCost_eq_zero_of_ge v B₁ (le_refl B₁.card)
        have hp := nthCost_pos_of_lt hv B₂ hlt
        linarith [h B₁.card]
      · have h0 := nthCost_eq_zero_of_ge v B₂ (le_refl B₂.card)
        have hp := nthCost_pos_of_lt hv B₁ hgt
        linarith [h B₂.card]
    refine List.ext_getElem (by simp [length_sortedBundle, hcard]) fun i hi₁ hi₂ ↦ ?_
    have hlen₁ : i < (sortedBundle v B₁).length := by simpa using hi₁
    have hlen₂ : i < (sortedBundle v B₂).length := by simpa using hi₂
    have hi := h i
    simp only [nthCost, hlen₁, hlen₂, ↓reduceDIte] at hi
    simpa using hi
  · intro h p
    have hlen : (sortedBundle v B₁).length = (sortedBundle v B₂).length := by
      have := congrArg List.length h
      simpa using this
    rw [nthCost, nthCost]
    split_ifs with h₁ h₂ h₂
    · have := congrArg (fun l ↦ l[p]?) h
      simpa [h₁, h₂] using this
    · omega
    · omega
    · rfl

theorem lexEq_card {m : ℕ} {v : Fin m → ℝ} (hv : IsPositiveCost v)
    {B₁ B₂ : Finset (Fin m)} (h : lexEq v B₁ B₂) : B₁.card = B₂.card := by
  have hmap := (lexEq_iff_card_and_costs hv).mp h
  have := congrArg List.length hmap
  simpa [length_sortedBundle] using this

theorem lexEq_bundleCost {m : ℕ} {v : Fin m → ℝ} (hv : IsPositiveCost v)
    {B₁ B₂ : Finset (Fin m)} (h : lexEq v B₁ B₂) : bundleCost v B₁ = bundleCost v B₂ := by
  rw [← sum_map_sortedBundle, ← sum_map_sortedBundle, (lexEq_iff_card_and_costs hv).mp h]

theorem count_sortedBundle_map {m : ℕ} (v : Fin m → ℝ) (B : Finset (Fin m)) (w : ℝ) :
    ((sortedBundle v B).map v).count w = (B.filter fun c ↦ v c = w).card := by
  classical
  have haux : ∀ l : List (Fin m), l.Nodup →
      (l.map v).count w = (l.toFinset.filter fun c ↦ v c = w).card := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a cs ih =>
        intro hnd
        obtain ⟨ha, hcs⟩ := List.nodup_cons.mp hnd
        rw [List.map_cons, List.count_cons, List.toFinset_cons, Finset.filter_insert]
        by_cases hva : v a = w
        · have ha_not : a ∉ cs.toFinset.filter (fun c ↦ v c = w) := by
            simp [ha]
          simp only [hva, ↓reduceIte]
          rw [Finset.card_insert_of_notMem ha_not, ih hcs]
          simp
        · simp only [hva, ↓reduceIte]
          rw [ih hcs]
          simp only [beq_iff_eq, ite_eq_right_iff, Nat.add_eq_left, one_ne_zero, imp_false]
          exact hva
  rw [haux _ (nodup_sortedBundle v B)]
  congr 1
  ext c
  simp [mem_sortedBundle]

theorem lexEq_iff_count_cost {m : ℕ} {v : Fin m → ℝ} (hv : IsPositiveCost v)
    {B₁ B₂ : Finset (Fin m)} :
    lexEq v B₁ B₂ ↔ ∀ w : ℝ, (B₁.filter fun c ↦ v c = w).card =
      (B₂.filter fun c ↦ v c = w).card := by
  classical
  rw [lexEq_iff_card_and_costs hv]
  constructor
  · intro h w
    rw [← count_sortedBundle_map v B₁ w, ← count_sortedBundle_map v B₂ w, h]
  · intro h
    have hperm : ((sortedBundle v B₁).map v).Perm ((sortedBundle v B₂).map v) := by
      rw [List.perm_iff_count]
      intro w
      rw [count_sortedBundle_map, count_sortedBundle_map, h w]
    exact hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₂ h₁)
      (pairwise_cost_sortedBundle v B₁) (pairwise_cost_sortedBundle v B₂)

theorem lexEq_count_cost {m : ℕ} {v : Fin m → ℝ} (hv : IsPositiveCost v)
    {B₁ B₂ : Finset (Fin m)} (h : lexEq v B₁ B₂) (w : ℝ) :
    (B₁.filter fun c ↦ v c = w).card = (B₂.filter fun c ↦ v c = w).card :=
  (lexEq_iff_count_cost hv).mp h w

/-- Key counting lemma behind Propositions `prop-lexiffd` and `prop-HFFD-first-fit`:
if `B₁ <_lex B₂` with first differing index `q` (so `nthCost v B₁ q < nthCost v B₂ q`), then
letting `x = nthCost v B₂ q`, there exists a chore `c ∈ B₂ \ B₁` with `v c = x`, and every chore
in `B₁` of cost `≥ x` lies among the first `q` entries of `sortedBundle v B₁`. -/
theorem exists_mem_sdiff_eq_nthCost_of_lexLt {m : ℕ} {v : Fin m → ℝ} (hv : IsPositiveCost v)
    {B₁ B₂ : Finset (Fin m)} {q : ℕ}
    (heq : ∀ p < q, nthCost v B₁ p = nthCost v B₂ p)
    (hlt : nthCost v B₁ q < nthCost v B₂ q) :
    ∃ c ∈ B₂ \ B₁,
      v c = nthCost v B₂ q ∧
      bundleCost v (B₁.filter fun d ↦ v c ≤ v d) ≤ ∑ p ∈ Finset.range q, nthCost v B₁ p ∧
      ∑ p ∈ Finset.range q, nthCost v B₁ p + v c ≤ bundleCost v B₂ := by
  classical
  have hq₂ : q < B₂.card := by
    by_contra hge
    have h0 := nthCost_eq_zero_of_ge v B₂ (le_of_not_gt hge)
    linarith [nthCost_nonneg (fun c ↦ (hv c).le) B₁ q]
  set x := nthCost v B₂ q
  have hx_pos : 0 < x := nthCost_pos_of_lt hv B₂ hq₂
  have hcnt : ∀ B : Finset (Fin m),
      (B.filter fun c ↦ v c = x).card =
        ((Finset.range B.card).filter fun p ↦ nthCost v B p = x).card := by
    intro B
    refine Finset.card_bij (fun c _ ↦ (sortedBundle v B).idxOf c) ?_ ?_ ?_
    · intro c hc
      obtain ⟨hcB, hvc⟩ := Finset.mem_filter.mp hc
      have hmem : c ∈ sortedBundle v B := (mem_sortedBundle v B c).mpr hcB
      have hidx : (sortedBundle v B).idxOf c < (sortedBundle v B).length :=
        List.idxOf_lt_length_iff.mpr hmem
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rwa [← length_sortedBundle v B]), ?_⟩
      simp only [nthCost, hidx, ↓reduceDIte, List.getElem_idxOf]
      exact hvc
    · intro c₁ hc₁ c₂ hc₂ hEq
      have hm₁ := (mem_sortedBundle v B c₁).mpr (Finset.mem_filter.mp hc₁).1
      have hm₂ := (mem_sortedBundle v B c₂).mpr (Finset.mem_filter.mp hc₂).1
      have hi₁ := List.idxOf_lt_length_iff.mpr hm₁
      have hi₂ := List.idxOf_lt_length_iff.mpr hm₂
      have := congrArg (fun k ↦ (sortedBundle v B)[k]?) hEq
      simpa [hi₁, hi₂] using this
    · intro p hp
      obtain ⟨hpR, hnp⟩ := Finset.mem_filter.mp hp
      have hlen : p < (sortedBundle v B).length := by
        rw [length_sortedBundle]
        exact Finset.mem_range.mp hpR
      refine ⟨(sortedBundle v B)[p], Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
      · exact (mem_sortedBundle v B _).mp (List.getElem_mem hlen)
      · simpa only [nthCost, hlen, ↓reduceDIte] using hnp
      · exact List.Nodup.idxOf_getElem (nodup_sortedBundle v B) p hlen
  have hsub₁ : ((Finset.range B₁.card).filter fun p ↦ nthCost v B₁ p = x) ⊆
      ((Finset.range q).filter fun p ↦ nthCost v B₂ p = x) := by
    intro p hp
    obtain ⟨_, hnp⟩ := Finset.mem_filter.mp hp
    have hpq : p < q := by
      by_contra hge
      have hle := nthCost_antitone (fun c ↦ (hv c).le) B₁ (le_of_not_gt hge)
      linarith
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpq, (heq p hpq).symm.trans hnp⟩
  have hsub₂ : ((Finset.range q).filter fun p ↦ nthCost v B₂ p = x) ⊂
      ((Finset.range B₂.card).filter fun p ↦ nthCost v B₂ p = x) := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq₂, rfl⟩,
        fun h ↦ lt_irrefl q (Finset.mem_range.mp (Finset.mem_filter.mp h).1)⟩
    · intro p hp
      obtain ⟨hpq, hnp⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hpq).trans hq₂), hnp⟩
  have hcard_lt : (B₁.filter fun c ↦ v c = x).card < (B₂.filter fun c ↦ v c = x).card := by
    rw [hcnt B₁, hcnt B₂]
    exact lt_of_le_of_lt (Finset.card_le_card hsub₁) (Finset.card_lt_card hsub₂)
  have hne : ((B₂.filter fun c ↦ v c = x) \ (B₁.filter fun c ↦ v c = x)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hsub : (B₂.filter fun c ↦ v c = x) ⊆ (B₁.filter fun c ↦ v c = x) :=
      Finset.sdiff_eq_empty_iff_subset.mp hempty
    exact not_le_of_gt hcard_lt (Finset.card_le_card hsub)
  obtain ⟨c, hc⟩ := hne
  obtain ⟨hc₂, hc₁⟩ := Finset.mem_sdiff.mp hc
  obtain ⟨hcB₂, hvc⟩ := Finset.mem_filter.mp hc₂
  have hcnotB₁ : c ∉ B₁ := fun h ↦ hc₁ (Finset.mem_filter.mpr ⟨h, hvc⟩)
  refine ⟨c, Finset.mem_sdiff.mpr ⟨hcB₂, hcnotB₁⟩, hvc, ?_, ?_⟩
  · have hmap : ∀ d ∈ B₁.filter (fun d ↦ v c ≤ v d),
        (sortedBundle v B₁).idxOf d < q ∧
        nthCost v B₁ ((sortedBundle v B₁).idxOf d) = v d := by
      intro d hd
      obtain ⟨hdB, hvd⟩ := Finset.mem_filter.mp hd
      have hidx : (sortedBundle v B₁).idxOf d < (sortedBundle v B₁).length :=
        List.idxOf_lt_length_iff.mpr ((mem_sortedBundle v B₁ d).mpr hdB)
      have hnth : nthCost v B₁ ((sortedBundle v B₁).idxOf d) = v d := by
        simp only [nthCost, hidx, ↓reduceDIte, List.getElem_idxOf]
      refine ⟨?_, hnth⟩
      by_contra hge
      have hle := nthCost_antitone (fun a ↦ (hv a).le) B₁ (le_of_not_gt hge)
      linarith
    have hsum_eq : bundleCost v (B₁.filter fun d ↦ v c ≤ v d) =
        ∑ p ∈ (B₁.filter fun d ↦ v c ≤ v d).image (sortedBundle v B₁).idxOf, nthCost v B₁ p := by
      rw [bundleCost, Finset.sum_image]
      · refine Finset.sum_congr rfl fun d hd ↦ (hmap d hd).2.symm
      · intro d₁ hd₁ d₂ hd₂ hEq
        have hm₁ := (mem_sortedBundle v B₁ d₁).mpr (Finset.mem_filter.mp hd₁).1
        have hm₂ := (mem_sortedBundle v B₁ d₂).mpr (Finset.mem_filter.mp hd₂).1
        have hi₁ := List.idxOf_lt_length_iff.mpr hm₁
        have hi₂ := List.idxOf_lt_length_iff.mpr hm₂
        have := congrArg (fun k ↦ (sortedBundle v B₁)[k]?) hEq
        simpa [hi₁, hi₂] using this
    rw [hsum_eq]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun p _ _ ↦ nthCost_nonneg (fun a ↦ (hv a).le) B₁ p)
    intro p hp
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_range.mpr (hmap d hd).1
  · have hsum_eq : ∑ p ∈ Finset.range q, nthCost v B₁ p + v c =
        ∑ p ∈ Finset.range (q + 1), nthCost v B₂ p := by
      rw [Finset.sum_range_succ, hvc]
      congr 1
      exact Finset.sum_congr rfl fun p hp ↦ heq p (Finset.mem_range.mp hp)
    rw [hsum_eq]
    exact sum_nthCost_prefix_le (fun a ↦ (hv a).le) B₂ (q + 1)

/-- Adding a positive-cost chore strictly increases a bundle in lexicographic order. -/
theorem lexLt_insert_of_notMem {m : ℕ} {v : Fin m → ℝ} (hv : IsPositiveCost v)
    {B : Finset (Fin m)} {c : Fin m} (hc : c ∉ B) :
    lexLt v B (insert c B) := by
  by_contra hnot
  have hle : lexLe v (insert c B) B := (not_lexLt_iff_lexLe v (insert c B) B).mp hnot
  rcases hle with heq | hlt
  · have hcard := lexEq_card hv heq
    rw [Finset.card_insert_of_notMem hc] at hcard
    omega
  · obtain ⟨q, heq, hq⟩ := hlt
    obtain ⟨d, hd, _, _, _⟩ := exists_mem_sdiff_eq_nthCost_of_lexLt hv heq hq
    obtain ⟨hdB, hdnot⟩ := Finset.mem_sdiff.mp hd
    exact hdnot (Finset.mem_insert_of_mem hdB)

/-! ### Lexicographically maximal subsets, benchmark bundles, and FFV (`main.tex:206-247`) -/

/-- `B` is a lexicographically maximal subset of `S` with respect to cost function `v` and
threshold `τ` (`main.tex:206-209`). -/
def IsLexMax {m : ℕ} (v : Fin m → ℝ) (τ : ℝ) (S B : Finset (Fin m)) : Prop :=
  B ⊆ S ∧ bundleCost v B ≤ τ ∧ ∀ B' ⊆ S, bundleCost v B' ≤ τ → lexLe v B' B

theorem isLexMax_iff {m : ℕ} {v : Fin m → ℝ} {τ : ℝ} {S B : Finset (Fin m)} :
    IsLexMax v τ S B ↔ B ⊆ S ∧ bundleCost v B ≤ τ ∧ ∀ B' ⊆ S, bundleCost v B' ≤ τ → lexLe v B' B :=
  Iff.rfl

theorem IsLexMax.subset {m : ℕ} {v : Fin m → ℝ} {τ : ℝ} {S B : Finset (Fin m)}
    (h : IsLexMax v τ S B) : B ⊆ S :=
  h.1

theorem IsLexMax.cost_le {m : ℕ} {v : Fin m → ℝ} {τ : ℝ} {S B : Finset (Fin m)}
    (h : IsLexMax v τ S B) : bundleCost v B ≤ τ :=
  h.2.1

theorem IsLexMax.lexLe {m : ℕ} {v : Fin m → ℝ} {τ : ℝ} {S B : Finset (Fin m)}
    (h : IsLexMax v τ S B) {B' : Finset (Fin m)} (hsub : B' ⊆ S) (hcost : bundleCost v B' ≤ τ) :
    lexLe v B' B :=
  h.2.2 B' hsub hcost

/-- Remaining chores outside bundles `0, …, k - 1` of allocation `A`. -/
def remainingBefore {n m : ℕ} (A : BundleAllocation n m) (k : Fin n) : Finset (Fin m) :=
  Finset.univ \ (Finset.univ.filter fun j : Fin n ↦ j < k).biUnion A.bundle

theorem mem_remainingBefore {n m : ℕ} {A : BundleAllocation n m} {k : Fin n} {c : Fin m} :
    c ∈ remainingBefore A k ↔ ∀ j : Fin n, j < k → c ∉ A.bundle j := by
  simp [remainingBefore]

theorem bundle_subset_remainingBefore {n m : ℕ} (A : BundleAllocation n m) (k : Fin n) :
    A.bundle k ⊆ remainingBefore A k := by
  intro c hc
  rw [mem_remainingBefore]
  intro j hjk hcj
  exact (ne_of_lt hjk) (A.eq_of_mem_bundle hcj hc)

/-- `B` is a `k`-th benchmark bundle of `A` with respect to `v` and `τ` (`main.tex:213-215`). -/
def IsBenchmarkBundle {n m : ℕ} (A : BundleAllocation n m) (v : Fin m → ℝ) (τ : ℝ)
    (k : Fin n) (B : Finset (Fin m)) : Prop :=
  IsLexMax v τ (remainingBefore A k) B

theorem isBenchmarkBundle_iff {n m : ℕ} {A : BundleAllocation n m} {v : Fin m → ℝ} {τ : ℝ}
    {k : Fin n} {B : Finset (Fin m)} :
    IsBenchmarkBundle A v τ k B ↔ IsLexMax v τ (remainingBefore A k) B :=
  Iff.rfl

/-- First Fit Valid (FFV): for every `k : Fin n`, `A.bundle k` is lexicographically at least the
`k`-th benchmark bundle (`def-first-fit-valid`, `main.tex:244-247`). -/
def IsFirstFitValid {n m : ℕ} (A : BundleAllocation n m) (v : Fin m → ℝ) (τ : ℝ) : Prop :=
  ∀ k : Fin n, ∀ B : Finset (Fin m), IsBenchmarkBundle A v τ k B → lexLe v B (A.bundle k)

theorem isFirstFitValid_of_forall {n m : ℕ} {A : BundleAllocation n m} {v : Fin m → ℝ} {τ : ℝ}
    (h : ∀ k : Fin n, ∀ B : Finset (Fin m), IsBenchmarkBundle A v τ k B → lexLe v B (A.bundle k)) :
    IsFirstFitValid A v τ :=
  h

theorem IsFirstFitValid.lexLe_benchmark {n m : ℕ} {A : BundleAllocation n m} {v : Fin m → ℝ}
    {τ : ℝ} (h : IsFirstFitValid A v τ) (k : Fin n) {B : Finset (Fin m)}
    (hB : IsBenchmarkBundle A v τ k B) : lexLe v B (A.bundle k) :=
  h k B hB

/-- If two allocations `P` and `Q` have lexicographically equal prefixes `i < k`, then for every
cost value `w`, `remainingBefore Q k` contains at least as many chores of cost `w` as
`P.bundle k`, so there exists a bundle `B' ⊆ remainingBefore Q k` with `lexEq v (P.bundle k) B'`.
-/
theorem exists_subset_remainingBefore_lexEq {n m : ℕ} {v : Fin m → ℝ} (hv : IsPositiveCost v)
    {P Q : BundleAllocation n m} {k : Fin n}
    (hpref : ∀ i : Fin n, i < k → lexEq v (P.bundle i) (Q.bundle i)) :
    ∃ B' ⊆ remainingBefore Q k, lexEq v (P.bundle k) B' := by
  classical
  have hcount_le : ∀ w : ℝ,
      ((P.bundle k).filter fun c ↦ v c = w).card ≤
        ((remainingBefore Q k).filter fun c ↦ v c = w).card := by
    intro w
    set pref : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i < k
    have hdisjQ : ((pref.biUnion Q.bundle).filter fun c ↦ v c = w).card =
        ∑ i ∈ pref, ((Q.bundle i).filter fun c ↦ v c = w).card := by
      rw [Finset.filter_biUnion, Finset.card_biUnion]
      intro x _ y _ hxy
      exact (Q.pairwiseDisjoint hxy).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hdisjP : ((pref.biUnion P.bundle).filter fun c ↦ v c = w).card =
        ∑ i ∈ pref, ((P.bundle i).filter fun c ↦ v c = w).card := by
      rw [Finset.filter_biUnion, Finset.card_biUnion]
      intro x _ y _ hxy
      exact (P.pairwiseDisjoint hxy).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hpref_eq : ((pref.biUnion P.bundle).filter fun c ↦ v c = w).card =
        ((pref.biUnion Q.bundle).filter fun c ↦ v c = w).card := by
      rw [hdisjP, hdisjQ]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      exact lexEq_count_cost hv (hpref i (Finset.mem_filter.mp hi).2) w
    have hdisj_Pk : Disjoint ((pref.biUnion P.bundle).filter fun c ↦ v c = w)
        ((P.bundle k).filter fun c ↦ v c = w) := by
      refine Finset.disjoint_left.mpr fun c hc₁ hc₂ ↦ ?_
      obtain ⟨i, hi, hci⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hc₁).1
      exact (ne_of_lt (Finset.mem_filter.mp hi).2)
        (P.eq_of_mem_bundle hci (Finset.mem_filter.mp hc₂).1)
    have hsub_u : ((pref.biUnion P.bundle).filter fun c ↦ v c = w) ∪
        ((P.bundle k).filter fun c ↦ v c = w) ⊆ Finset.univ.filter fun c ↦ v c = w := by
      intro c hc
      rcases Finset.mem_union.mp hc with h | h
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, (Finset.mem_filter.mp h).2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, (Finset.mem_filter.mp h).2⟩
    have hcard_u := Finset.card_le_card hsub_u
    rw [Finset.card_union_of_disjoint hdisj_Pk, hpref_eq] at hcard_u
    have hrem_split : (Finset.univ.filter fun c ↦ v c = w).card =
        ((pref.biUnion Q.bundle).filter fun c ↦ v c = w).card +
          ((remainingBefore Q k).filter fun c ↦ v c = w).card := by
      have hdisj_r : Disjoint ((pref.biUnion Q.bundle).filter fun c ↦ v c = w)
          ((remainingBefore Q k).filter fun c ↦ v c = w) := by
        refine Finset.disjoint_left.mpr fun c hc₁ hc₂ ↦ ?_
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hc₂).1).2 (Finset.mem_filter.mp hc₁).1
      rw [← Finset.card_union_of_disjoint hdisj_r]
      congr 1
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        remainingBefore, Finset.mem_sdiff, pref]
      tauto
    omega
  have hpick : ∀ w : ℝ, ∃ S ⊆ (remainingBefore Q k).filter (fun c ↦ v c = w),
      S.card = ((P.bundle k).filter fun c ↦ v c = w).card := fun w ↦
    Finset.exists_subset_card_eq (hcount_le w)
  let pick : ℝ → Finset (Fin m) := fun w ↦ (hpick w).choose
  have hpick_sub : ∀ w, pick w ⊆ (remainingBefore Q k).filter (fun c ↦ v c = w) :=
    fun w ↦ (hpick w).choose_spec.1
  have hpick_card : ∀ w, (pick w).card = ((P.bundle k).filter fun c ↦ v c = w).card :=
    fun w ↦ (hpick w).choose_spec.2
  refine ⟨((P.bundle k).image v).biUnion pick, ?_, ?_⟩
  · intro c hc
    obtain ⟨w, _, hcw⟩ := Finset.mem_biUnion.mp hc
    exact (Finset.mem_filter.mp (hpick_sub w hcw)).1
  · rw [lexEq_iff_count_cost hv]
    intro w
    by_cases hw : w ∈ (P.bundle k).image v
    · have hEq : ((((P.bundle k).image v).biUnion pick).filter fun c ↦ v c = w) = pick w := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨⟨w', _, hcw'⟩, hvc⟩
          have hww' : w' = w := ((Finset.mem_filter.mp (hpick_sub w' hcw')).2).symm.trans hvc
          rwa [hww'] at hcw'
        · intro hcw
          exact ⟨⟨w, hw, hcw⟩, (Finset.mem_filter.mp (hpick_sub w hcw)).2⟩
      rw [hEq, hpick_card w]
    · have hL : ((P.bundle k).filter fun c ↦ v c = w) = ∅ := by
        ext c
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hc hvc
        exact hw (Finset.mem_image.mpr ⟨c, hc, hvc⟩)
      have hR : ((((P.bundle k).image v).biUnion pick).filter fun c ↦ v c = w) = ∅ := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.notMem_empty, iff_false, not_and]
        rintro ⟨w', hw', hcw'⟩ hvc
        have hww' : v c = w' := (Finset.mem_filter.mp (hpick_sub w' hcw')).2
        exact hw (hvc ▸ hww'.symm ▸ hw')
      rw [hL, hR]

/-! ### Swapping operation (`main.tex:416-418`) -/

/-- Swap subsets `T_i ⊆ A.bundle i` and `T_j ⊆ A.bundle j` between distinct bundles `i ≠ j`
(`main.tex:416-418`). -/
def swap {n m : ℕ} (A : BundleAllocation n m) {i j : Fin n} (hij : i ≠ j)
    (Tᵢ Tⱼ : Finset (Fin m)) (hTᵢ : Tᵢ ⊆ A.bundle i) (hTⱼ : Tⱼ ⊆ A.bundle j) :
    BundleAllocation n m where
  bundle k :=
    if k = i then (A.bundle i \ Tᵢ) ∪ Tⱼ
    else if k = j then (A.bundle j \ Tⱼ) ∪ Tᵢ
    else A.bundle k
  pairwiseDisjoint x y hxy := by
    dsimp only
    have hd_ij := A.pairwiseDisjoint hij
    have hTᵢ_disj : ∀ z, z ≠ i → Disjoint Tᵢ (A.bundle z) := fun z hz ↦
      (A.pairwiseDisjoint hz.symm).mono_left hTᵢ
    have hTⱼ_disj : ∀ z, z ≠ j → Disjoint Tⱼ (A.bundle z) := fun z hz ↦
      (A.pairwiseDisjoint hz.symm).mono_left hTⱼ
    by_cases hxi : x = i <;> by_cases hyi : y = i
    · exact absurd (hxi.trans hyi.symm) hxy
    · subst hxi
      simp only [↓reduceIte, hyi]
      by_cases hyj : y = j
      · subst hyj
        simp only [↓reduceIte]
        refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ?_,
          Finset.disjoint_union_right.mpr ?_⟩
        · exact ⟨hd_ij.mono Finset.sdiff_subset Finset.sdiff_subset, Finset.sdiff_disjoint⟩
        · exact ⟨Finset.disjoint_sdiff, hd_ij.symm.mono hTⱼ hTᵢ⟩
      · simp only [hyj, ↓reduceIte]
        exact Finset.disjoint_union_left.mpr
          ⟨(A.pairwiseDisjoint hxy).mono_left Finset.sdiff_subset, hTⱼ_disj y hyj⟩
    · subst hyi
      simp only [hxi, ↓reduceIte]
      by_cases hxj : x = j
      · subst hxj
        simp only [↓reduceIte]
        refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ?_,
          Finset.disjoint_union_right.mpr ?_⟩
        · exact ⟨hd_ij.symm.mono Finset.sdiff_subset Finset.sdiff_subset, Finset.sdiff_disjoint⟩
        · exact ⟨Finset.disjoint_sdiff, hd_ij.mono hTᵢ hTⱼ⟩
      · simp only [hxj, ↓reduceIte]
        exact Finset.disjoint_union_right.mpr
          ⟨(A.pairwiseDisjoint hxy).mono_right Finset.sdiff_subset, (hTⱼ_disj x hxj).symm⟩
    · simp only [hxi, hyi, ↓reduceIte]
      by_cases hxj : x = j <;> by_cases hyj : y = j
      · exact absurd (hxj.trans hyj.symm) hxy
      · subst hxj
        simp only [↓reduceIte, hyj]
        exact Finset.disjoint_union_left.mpr
          ⟨(A.pairwiseDisjoint hxy).mono_left Finset.sdiff_subset, hTᵢ_disj y hyi⟩
      · subst hyj
        simp only [hxj, ↓reduceIte]
        exact Finset.disjoint_union_right.mpr
          ⟨(A.pairwiseDisjoint hxy).mono_right Finset.sdiff_subset, (hTᵢ_disj x hxi).symm⟩
      · simp only [hxj, hyj, ↓reduceIte]
        exact A.pairwiseDisjoint hxy

@[simp]
theorem swap_bundle_left {n m : ℕ} (A : BundleAllocation n m) {i j : Fin n} (hij : i ≠ j)
    (Tᵢ Tⱼ : Finset (Fin m)) (hTᵢ : Tᵢ ⊆ A.bundle i) (hTⱼ : Tⱼ ⊆ A.bundle j) :
    (swap A hij Tᵢ Tⱼ hTᵢ hTⱼ).bundle i = (A.bundle i \ Tᵢ) ∪ Tⱼ := by
  simp [swap]

@[simp]
theorem swap_bundle_right {n m : ℕ} (A : BundleAllocation n m) {i j : Fin n} (hij : i ≠ j)
    (Tᵢ Tⱼ : Finset (Fin m)) (hTᵢ : Tᵢ ⊆ A.bundle i) (hTⱼ : Tⱼ ⊆ A.bundle j) :
    (swap A hij Tᵢ Tⱼ hTᵢ hTⱼ).bundle j = (A.bundle j \ Tⱼ) ∪ Tᵢ := by
  simp [swap, hij.symm]

theorem swap_bundle_other {n m : ℕ} (A : BundleAllocation n m) {i j k : Fin n} (hij : i ≠ j)
    (Tᵢ Tⱼ : Finset (Fin m)) (hTᵢ : Tᵢ ⊆ A.bundle i) (hTⱼ : Tⱼ ⊆ A.bundle j)
    (hki : k ≠ i) (hkj : k ≠ j) :
    (swap A hij Tᵢ Tⱼ hTᵢ hTⱼ).bundle k = A.bundle k := by
  simp [swap, hki, hkj]

theorem swap_isComplete {n m : ℕ} {A : BundleAllocation n m} {i j : Fin n} (hij : i ≠ j)
    (Tᵢ Tⱼ : Finset (Fin m)) (hTᵢ : Tᵢ ⊆ A.bundle i) (hTⱼ : Tⱼ ⊆ A.bundle j)
    (hA : A.IsComplete) : (swap A hij Tᵢ Tⱼ hTᵢ hTⱼ).IsComplete := by
  intro c
  obtain ⟨k, hck⟩ := hA c
  by_cases hki : k = i
  · subst hki
    by_cases hcT : c ∈ Tᵢ
    · exact ⟨j, by simp [hcT]⟩
    · exact ⟨k, by simp [hck, hcT]⟩
  · by_cases hkj : k = j
    · subst hkj
      by_cases hcT : c ∈ Tⱼ
      · exact ⟨i, by simp [hcT]⟩
      · exact ⟨k, by simp [hck, hcT]⟩
    · exact ⟨k, by rw [swap_bundle_other A hij Tᵢ Tⱼ hTᵢ hTⱼ hki hkj]; exact hck⟩

theorem bundleCost_swap_left {n m : ℕ} (A : BundleAllocation n m) {i j : Fin n} (hij : i ≠ j)
    (Tᵢ Tⱼ : Finset (Fin m)) (hTᵢ : Tᵢ ⊆ A.bundle i) (hTⱼ : Tⱼ ⊆ A.bundle j) (v : Fin m → ℝ) :
    bundleCost v ((swap A hij Tᵢ Tⱼ hTᵢ hTⱼ).bundle i) =
      bundleCost v (A.bundle i) - bundleCost v Tᵢ + bundleCost v Tⱼ := by
  rw [swap_bundle_left, bundleCost_union v
    ((A.pairwiseDisjoint hij).mono Finset.sdiff_subset hTⱼ)]
  linarith [bundleCost_sdiff_add v hTᵢ]

theorem bundleCost_swap_right {n m : ℕ} (A : BundleAllocation n m) {i j : Fin n} (hij : i ≠ j)
    (Tᵢ Tⱼ : Finset (Fin m)) (hTᵢ : Tᵢ ⊆ A.bundle i) (hTⱼ : Tⱼ ⊆ A.bundle j) (v : Fin m → ℝ) :
    bundleCost v ((swap A hij Tᵢ Tⱼ hTᵢ hTⱼ).bundle j) =
      bundleCost v (A.bundle j) - bundleCost v Tⱼ + bundleCost v Tᵢ := by
  rw [swap_bundle_right, bundleCost_union v
    ((A.pairwiseDisjoint hij.symm).mono Finset.sdiff_subset hTᵢ)]
  linarith [bundleCost_sdiff_add v hTⱼ]

/-! ### IDO reduction for chores ([Huang and Lu 2021], `main.tex:178`) -/

/-- Canonical IDO sorting permutation for a single cost function `v`: `v ∘ sortPerm v` is
antitone (`v (sortPerm v 0) ≥ v (sortPerm v 1) ≥ … ≥ v (sortPerm v (m - 1))`). -/
noncomputable def sortPerm {m : ℕ} (v : Fin m → ℝ) : Equiv.Perm (Fin m) := by
  classical
  have hlen : (sortedBundle v Finset.univ).length = m := by
    rw [length_sortedBundle, Finset.card_univ, Fintype.card_fin]
  refine Equiv.ofBijective (fun k : Fin m ↦ (sortedBundle v Finset.univ)[k.val]'(by omega)) ?_
  refine Finite.injective_iff_bijective.mp fun a b hEq ↦ ?_
  have hnd := nodup_sortedBundle v Finset.univ
  have := (List.Nodup.getElem_inj_iff hnd).mp hEq
  exact Fin.ext this

theorem antitone_comp_sortPerm {m : ℕ} (v : Fin m → ℝ) : Antitone (v ∘ sortPerm v) := by
  intro a b hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · change v ((sortedBundle v Finset.univ)[b.val]'_) ≤
      v ((sortedBundle v Finset.univ)[a.val]'_)
    exact cost_ge_of_choreOrd
      (List.pairwise_iff_getElem.mp (pairwise_sortedBundle v Finset.univ) a.val b.val _ _ hlt)

/-- Associated IDO valuation profile obtained by sorting each agent's costs in descending order
(`main.tex:178`). -/
noncomputable def toIDO {n m : ℕ} (W : AdditiveValuation n m ℝ) : AdditiveValuation n m ℝ where
  weight i c := W.weight i (sortPerm (W.weight i) c)
  weight_nonneg i _ := W.weight_nonneg i _

theorem toIDO_weight {n m : ℕ} (W : AdditiveValuation n m ℝ) (i : Fin n) (c : Fin m) :
    (toIDO W).weight i c = W.weight i (sortPerm (W.weight i) c) := by
  rfl

theorem isIDO_toIDO {n m : ℕ} (W : AdditiveValuation n m ℝ) : IsIDO (toIDO W) :=
  fun i ↦ antitone_comp_sortPerm (W.weight i)

theorem isPositiveProfile_toIDO {n m : ℕ} {W : AdditiveValuation n m ℝ}
    (h : IsPositiveProfile W) : IsPositiveProfile (toIDO W) :=
  fun i _ ↦ h i _

theorem mms_toIDO {n m d : ℕ} (hd : 0 < d) (W : AdditiveValuation n m ℝ) (i : Fin n) :
    mms d hd ((toIDO W).weight i) = mms d hd (W.weight i) :=
  mms_comp_equiv hd (W.weight i) (sortPerm (W.weight i))

theorem isFactoredProfile_toIDO {n m : ℕ} {W : AdditiveValuation n m ℝ}
    (h : IsFactoredProfile W) : IsFactoredProfile (toIDO W) :=
  fun i ↦ ⟨fun _ ↦ (h i).1 _, fun _ _ hle ↦ (h i).2 _ _ hle⟩

theorem isPersonalizedBivalued_toIDO {n m : ℕ} {W : AdditiveValuation n m ℝ}
    (h : IsPersonalizedBivalued W) : IsPersonalizedBivalued (toIDO W) := by
  intro i
  obtain ⟨s, l, hs, hsl, hval⟩ := h i
  exact ⟨s, l, hs, hsl, fun _ ↦ hval _⟩

/-- **IDO reduction for chores** ([Huang and Lu 2021], `main.tex:178`):
If the IDO instance `toIDO W` admits a complete allocation in which every agent `i` has bundle
cost at most `τ i`, then the original (non-IDO) instance `W` also admits a complete allocation
in which every agent `i` has bundle cost at most `τ i`. -/
theorem exists_alloc_of_ido {n m : ℕ} (W : AdditiveValuation n m ℝ) (τ : Fin n → ℝ)
    (A' : BundleAllocation n m) (hA' : A'.IsComplete)
    (hbound : ∀ i : Fin n, bundleCost ((toIDO W).weight i) (A'.bundle i) ≤ τ i) :
    ∃ A : BundleAllocation n m,
      A.IsComplete ∧ ∀ i : Fin n, bundleCost (W.weight i) (A.bundle i) ≤ τ i := by
  classical
  have howner : ∀ k : Fin m, ∃ i : Fin n, k ∈ A'.bundle i := hA'
  let owner : Fin m → Fin n := fun k ↦ (howner k).choose
  have howner_mem : ∀ k : Fin m, k ∈ A'.bundle (owner k) := fun k ↦ (howner k).choose_spec
  have hpick : ∀ r ≤ m,
      ∃ (picked : Finset (Fin m)) (φ : {k : Fin m // m - r ≤ k.val} → Fin m),
        picked.card = r ∧
        (∀ x, φ x ∈ picked) ∧
        Function.Injective φ ∧
        (∀ x, W.weight (owner x.val) (φ x) ≤ (toIDO W).weight (owner x.val) x.val) := by
    intro r
    induction r with
    | zero =>
        intro _
        refine ⟨∅, fun x ↦ (by omega : False).elim, rfl, fun x ↦ (by omega : False).elim,
          fun x ↦ (by omega : False).elim, fun x ↦ (by omega : False).elim⟩
    | succ r ih =>
        intro hr
        obtain ⟨picked, φ, hcard, hmem, hinj, hle⟩ := ih (Nat.le_of_succ_le hr)
        set k : Fin m := ⟨m - (r + 1), by omega⟩
        have hk_val : k.val = m - (r + 1) := rfl
        set i := owner k
        set rem : Finset (Fin m) := Finset.univ \ picked
        have hrem_card : rem.card = m - r := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, hcard]
        set highRank : Finset (Fin m) :=
          (Finset.univ.filter fun j : Fin m ↦ j < k).image (sortPerm (W.weight i))
        have hhigh_card : highRank.card ≤ k.val := by
          calc highRank.card
              ≤ (Finset.univ.filter fun j : Fin m ↦ j < k).card := Finset.card_image_le
            _ = k.val := by
                have hbij : (Finset.univ.filter fun j : Fin m ↦ j < k).card =
                    (Finset.range k.val).card := by
                  refine Finset.card_bij (fun j _ ↦ j.val) ?_ ?_ ?_
                  · intro j hj
                    exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
                  · intro j₁ _ j₂ _ hEq; exact Fin.ext hEq
                  · intro t ht
                    have ht' := Finset.mem_range.mp ht
                    exact ⟨⟨t, ht'.trans k.isLt⟩,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'⟩, rfl⟩
                rw [hbij, Finset.card_range]
        have hrem_sub_high : (rem \ highRank).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hempty
          have hsub : rem ⊆ highRank := Finset.sdiff_eq_empty_iff_subset.mp hempty
          have := Finset.card_le_card hsub
          omega
        obtain ⟨c, hc⟩ := hrem_sub_high
        obtain ⟨hc_rem, hc_not_high⟩ := Finset.mem_sdiff.mp hc
        have hc_not_picked : c ∉ picked := (Finset.mem_sdiff.mp hc_rem).2
        have hcost_c : W.weight i c ≤ (toIDO W).weight i k := by
          set j := (sortPerm (W.weight i)).symm c
          have hj_ge : k ≤ j := by
            by_contra hlt
            have hmem_h : c ∈ highRank :=
              Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_of_not_ge hlt⟩,
                by simp [j]⟩
            exact hc_not_high hmem_h
          have hanti := antitone_comp_sortPerm (W.weight i) hj_ge
          simpa [toIDO, j] using hanti
        refine ⟨insert c picked,
          fun x ↦ if hx : x.val = k then c else
            φ ⟨x.val, by
              have hx1 := x.property
              have hx2 : x.val.val ≠ k.val := fun h ↦ hx (Fin.ext h)
              omega⟩,
          by rw [Finset.card_insert_of_notMem hc_not_picked, hcard], ?_, ?_, ?_⟩
        · intro x
          dsimp only
          split_ifs
          · exact Finset.mem_insert_self c picked
          · exact Finset.mem_insert_of_mem (hmem _)
        · intro x y hEq
          dsimp only at hEq
          split_ifs at hEq with hx hy hy
          · exact Subtype.ext (hx.trans hy.symm)
          · exact (hc_not_picked (hEq ▸ hmem _)).elim
          · exact (hc_not_picked (hEq.symm ▸ hmem _)).elim
          · have := hinj hEq
            exact Subtype.ext (congrArg (fun z : { k : Fin m // m - r ≤ k.val } ↦ z.val) this)
        · intro x
          dsimp only
          split_ifs with hx
          · have hx_val : x.val = k := hx
            simpa [hx_val, i] using hcost_c
          · exact hle ⟨x.val, by
              have hx1 := x.property
              have hx2 : x.val.val ≠ k.val := fun h ↦ hx (Fin.ext h)
              omega⟩
  obtain ⟨picked, φ, _, _, hinj, hle⟩ := hpick m le_rfl
  let f : Fin m → Fin m := fun k ↦ φ ⟨k, by omega⟩
  have hf_inj : Function.Injective f := fun a b hEq ↦
    congrArg Subtype.val (hinj hEq)
  have hf_bij : Function.Bijective f := Finite.injective_iff_bijective.mp hf_inj
  refine ⟨⟨fun i ↦ (A'.bundle i).image f, fun i j hij ↦ ?_⟩, ?_, ?_⟩
  · refine Finset.disjoint_left.mpr fun c hci hcj ↦ ?_
    obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hci
    obtain ⟨k₂, hk₂, hEq⟩ := Finset.mem_image.mp hcj
    have hkEq : k₂ = k₁ := hf_inj hEq
    subst hkEq
    exact hij (A'.eq_of_mem_bundle hk₁ hk₂)
  · intro c
    obtain ⟨k, rfl⟩ := hf_bij.2 c
    exact ⟨owner k, Finset.mem_image_of_mem f (howner_mem k)⟩
  · intro i
    rw [bundleCost, Finset.sum_image (fun _ _ _ _ h ↦ hf_inj h)]
    calc ∑ k ∈ A'.bundle i, W.weight i (f k)
        ≤ ∑ k ∈ A'.bundle i, (toIDO W).weight i k := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hown : owner k = i := A'.eq_of_mem_bundle (howner_mem k) hk
          simpa [f, hown] using hle ⟨k, by omega⟩
      _ = bundleCost ((toIDO W).weight i) (A'.bundle i) := rfl
      _ ≤ τ i := hbound i

end Papers.arxiv_2411_04391
