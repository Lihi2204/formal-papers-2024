module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yair Zadok, Nadav Voloch, Noa Voloch-Bloch,
   Maor Meir Hajaj, "Multiple Subset Problem as an encryption scheme for communication",
   arXiv:2401.09221, https://arxiv.org/abs/2401.09221. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.SubsetSum
public import Mathlib.Combinatorics.Additive.SubsetSum
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.List.Pairwise
public import Mathlib.Data.Multiset.AddSub

import Mathlib.Data.List.Sublists
import Mathlib.Data.Multiset.Sum

/-!
# Multiple Integrated Subset Problem (MISSP): Core Definitions and Verified Solver

This module formalizes the foundational definitions of Zadok, Voloch, Voloch-Bloch, and Hajaj,
*"Multiple Subset Problem as an encryption scheme for communication"* (`arXiv:2401.09221`):

- Upstream recall of the classic Subset Sum Problem (`SSPInstance`, `SSP`, `ssp_npComplete`) from
  `CslibFrontier.Computability.Complexity.Problems.SubsetSum` (§1).
- The Equal Subset Sum Problem (`IsEqualSubsetSum`, `IsEqualSubsetSumFinset`) and its partition
  bridge to two-set MISSP (§1).
- The Multiple Integrated Subset Problem (`MISSPInstance`, `IsNonemptySubsetSum`,
  `IsCommonSubsetSum`, `MISSP`), its equal-size positive cryptographic specialization
  (`IsEqualSizePositive`, `EqualSizePositiveMISSP`), and the uniqueness/singularity condition
  (`IsSingular`) required for decryption (§2–§3).
- A verified range-pruned sorted-list solver (`solveMISSP`, `commonSubsetSums`) implementing the
  paper's strategy of discarding non-relevant candidate sums above the minimum set sum, together
  with complete soundness, completeness, and uniqueness characterizations.
- A verified Horowitz–Sahni meet-in-the-middle subset-sum decision procedure (`sortedSums`,
  `twoPointerSum`, `twoPointerSum_sortedSums_iff`, `isSingular_of_mitm`), matching §1 [4].

## Main definitions

- `Papers.arxiv_2401_09221.SSPInstance`, `Papers.arxiv_2401_09221.SSP`
- `Papers.arxiv_2401_09221.IsEqualSubsetSum`, `Papers.arxiv_2401_09221.IsEqualSubsetSumFinset`
- `Papers.arxiv_2401_09221.MISSPInstance`, `Papers.arxiv_2401_09221.IsSubsetSum`,
  `Papers.arxiv_2401_09221.IsNonemptySubsetSum`, `Papers.arxiv_2401_09221.IsCommonSubsetSum`,
  `Papers.arxiv_2401_09221.MISSP`, `Papers.arxiv_2401_09221.IsEqualSizePositive`,
  `Papers.arxiv_2401_09221.EqualSizePositiveMISSP`, `Papers.arxiv_2401_09221.IsSingular`
- `Papers.arxiv_2401_09221.solveMISSP`, `Papers.arxiv_2401_09221.commonSubsetSums`
- `Papers.arxiv_2401_09221.sortedSums`, `Papers.arxiv_2401_09221.twoPointerSum`,
  `Papers.arxiv_2401_09221.mitmUniqueCheck`

## Main results

- `Papers.arxiv_2401_09221.ssp_npComplete`: NP-completeness of classic SSP recalled from
  `CslibFrontier`.
- `Papers.arxiv_2401_09221.isEqualSubsetSum_iff_exists_split_missp`: equivalence between Equal
  Subset Sum and two-set MISSP over a partition of the input multiset.
- `Papers.arxiv_2401_09221.mem_solveMISSP_iff`: exact soundness and completeness of the pruned
  sorted-list MISSP solver.
- `Papers.arxiv_2401_09221.isSingular_iff_solveMISSP_eq_singleton`: singularity characterization
  via singleton output of `solveMISSP`.
- `Papers.arxiv_2401_09221.twoPointerSum_sortedSums_iff`,
  `Papers.arxiv_2401_09221.isSingular_of_mitm`: soundness and completeness of the Horowitz–Sahni
  meet-in-the-middle solver and uniqueness certificate (§1 [4]).
-/

public section

namespace Papers.arxiv_2401_09221

/-! ### Classic Subset Sum Problem (§1) -/

/-- An instance of the classic Subset Sum Problem (SSP), recalled from `CslibFrontier`. -/
public abbrev SSPInstance := Cslib.Complexity.SubsetSumInstance

/-- The classic Subset Sum decision problem (SSP), recalled from `CslibFrontier`. -/
public abbrev SSP : Set SSPInstance := Cslib.Complexity.SubsetSum

/-- Classic Subset Sum is NP-complete (`arXiv:2401.09221`, §1), recalled 1:1 from
`CslibFrontier`. -/
public theorem ssp_npComplete :
    Cslib.Complexity.NPComplete Cslib.Complexity.encSubsetSum SSP :=
  Cslib.Complexity.SubsetSum_npComplete

/-! ### Core MISSP Definitions (§2) -/

/-- An instance of the Multiple Integrated Subset Problem (MISSP): a list of finite multisets
(represented as lists) of natural numbers `A = [A₁, ..., Aₙ]`. Using lists/multisets faithfully
preserves element multiplicities required by the paper's cryptographic examples (such as Table 2,
where `3931` appears twice in `A₃` and both occurrences are summed). -/
@[ext]
structure MISSPInstance where
  /-- The family of sets `A₁, ..., Aₙ`, each represented as a list of natural numbers. -/
  sets : List (List ℕ)
  deriving DecidableEq, Repr

/-- `s` is a nonempty subset sum of `A` if some nonempty sub-multiset of `A` sums to `s`. -/
def IsNonemptySubsetSum (A : List ℕ) (s : ℕ) : Prop :=
  ∃ B ≤ (A : Multiset ℕ), B ≠ 0 ∧ B.sum = s

/-- `s` is a common nonempty subset sum of a MISSP instance `x` if `x.sets` is nonempty and every
member set `A ∈ x.sets` has a nonempty subset summing to `s`. -/
def IsCommonSubsetSum (x : MISSPInstance) (s : ℕ) : Prop :=
  x.sets ≠ [] ∧ ∀ A ∈ x.sets, IsNonemptySubsetSum A s

/-- The decision version of the Multiple Integrated Subset Problem (MISSP): does there exist an
integer `s` that is a nonempty subset sum of every set in the family `x.sets`? -/
def MISSP : Set MISSPInstance :=
  {x | ∃ s, IsCommonSubsetSum x s}

/-- A MISSP instance is equal-size positive if it has at least one set, all sets share a common
positive length `m`, and every item in every set is strictly positive (§2–§3 cryptographic
setting). -/
def IsEqualSizePositive (x : MISSPInstance) : Prop :=
  x.sets ≠ [] ∧ (∃ m, 0 < m ∧ ∀ A ∈ x.sets, A.length = m) ∧ ∀ A ∈ x.sets, ∀ a ∈ A, 0 < a

/-- The equal-size positive restriction of MISSP corresponding to the paper's cryptographic
application (§2–§3). -/
def EqualSizePositiveMISSP : Set MISSPInstance :=
  {x | IsEqualSizePositive x ∧ x ∈ MISSP}

/-- The singularity constraint (§3): `s` is the unique common nonempty subset sum of `x`. -/
def IsSingular (x : MISSPInstance) (s : ℕ) : Prop :=
  IsCommonSubsetSum x s ∧ ∀ t, IsCommonSubsetSum x t → t = s

/-! ### Equal Subset Sum (§1) and Bridge to MISSP -/

/-- The Equal Subset Sum (ESS) relation on multisets (§1): there exist two disjoint nonempty
sub-multisets `B₁, B₂` of `A` each summing to `s`. -/
def IsEqualSubsetSum (A : List ℕ) (s : ℕ) : Prop :=
  ∃ B₁ B₂ : Multiset ℕ, B₁ ≠ 0 ∧ B₂ ≠ 0 ∧ B₁ + B₂ ≤ (A : Multiset ℕ) ∧
    B₁.sum = s ∧ B₂.sum = s

/-- The Equal Subset Sum (ESS) relation on finite sets (§1): there exist two disjoint nonempty
subsets `A₁, A₂ ⊆ A` each summing to `s`. -/
def IsEqualSubsetSumFinset (A : Finset ℕ) (s : ℕ) : Prop :=
  ∃ A₁ A₂ : Finset ℕ, A₁ ⊆ A ∧ A₂ ⊆ A ∧ Disjoint A₁ A₂ ∧
    A₁.Nonempty ∧ A₂.Nonempty ∧ ∑ a ∈ A₁, a = s ∧ ∑ a ∈ A₂, a = s

/-- Characterization of `IsEqualSubsetSum`. -/
theorem isEqualSubsetSum_iff {A : List ℕ} {s : ℕ} :
    IsEqualSubsetSum A s ↔
      ∃ B₁ B₂ : Multiset ℕ, B₁ ≠ 0 ∧ B₂ ≠ 0 ∧ B₁ + B₂ ≤ (A : Multiset ℕ) ∧
        B₁.sum = s ∧ B₂.sum = s :=
  Iff.rfl

/-- Characterization of `IsEqualSubsetSumFinset`. -/
theorem isEqualSubsetSumFinset_iff {A : Finset ℕ} {s : ℕ} :
    IsEqualSubsetSumFinset A s ↔
      ∃ A₁ A₂ : Finset ℕ, A₁ ⊆ A ∧ A₂ ⊆ A ∧ Disjoint A₁ A₂ ∧
        A₁.Nonempty ∧ A₂.Nonempty ∧ ∑ a ∈ A₁, a = s ∧ ∑ a ∈ A₂, a = s :=
  Iff.rfl

/-! ### Semantic API for `IsNonemptySubsetSum` and `IsCommonSubsetSum` -/

/-- Characterization of `IsNonemptySubsetSum` via sub-multisets. -/
theorem isNonemptySubsetSum_iff {A : List ℕ} {s : ℕ} :
    IsNonemptySubsetSum A s ↔ ∃ B ≤ (A : Multiset ℕ), B ≠ 0 ∧ B.sum = s :=
  Iff.rfl

/-- Characterization of `IsSingular`. -/
theorem isSingular_iff {x : MISSPInstance} {s : ℕ} :
    IsSingular x s ↔ IsCommonSubsetSum x s ∧ ∀ t, IsCommonSubsetSum x t → t = s :=
  Iff.rfl

/-- Characterization of `IsNonemptySubsetSum` via sublists of `A`. -/
theorem isNonemptySubsetSum_iff_sublist {A : List ℕ} {s : ℕ} :
    IsNonemptySubsetSum A s ↔ ∃ B, B.Sublist A ∧ B ≠ [] ∧ B.sum = s := by
  unfold IsNonemptySubsetSum
  rw [Cslib.Complexity.exists_le_coe_iff_exists_sublist (fun B ↦ B ≠ 0 ∧ B.sum = s)]
  refine exists_congr fun B ↦ and_congr_right fun _ ↦ ?_
  simp only [ne_eq, Multiset.coe_eq_zero, Multiset.sum_coe]

/-- Construct `IsNonemptySubsetSum` from an explicit nonempty sublist. -/
theorem isNonemptySubsetSum_of_sublist {A B : List ℕ} {s : ℕ} (hB : B.Sublist A) (hne : B ≠ [])
    (hsum : B.sum = s) : IsNonemptySubsetSum A s :=
  isNonemptySubsetSum_iff_sublist.mpr ⟨B, hB, hne, hsum⟩

/-- Any element of `A` is a nonempty subset sum of `A`. -/
theorem isNonemptySubsetSum_of_mem {A : List ℕ} {a : ℕ} (ha : a ∈ A) :
    IsNonemptySubsetSum A a := by
  refine isNonemptySubsetSum_of_sublist (List.singleton_sublist.mpr ha) (by simp) (by simp)

/-- Nonempty subset sums are monotone with respect to sublists. -/
theorem isNonemptySubsetSum_mono {A A' : List ℕ} {s : ℕ} (hsub : A.Sublist A')
    (hs : IsNonemptySubsetSum A s) : IsNonemptySubsetSum A' s := by
  obtain ⟨B, hB, hne, hsum⟩ := isNonemptySubsetSum_iff_sublist.mp hs
  exact isNonemptySubsetSum_of_sublist (hB.trans hsub) hne hsum

/-- An empty list has no nonempty subset sums. -/
@[simp]
theorem isNonemptySubsetSum_nil_iff {s : ℕ} : ¬ IsNonemptySubsetSum [] s := by
  rw [isNonemptySubsetSum_iff_sublist]
  rintro ⟨B, hB, hne, -⟩
  exact hne (List.sublist_nil.mp hB)

/-- The only nonempty subset sum of a singleton `[a]` is `a`. -/
@[simp]
theorem isNonemptySubsetSum_singleton_iff {a s : ℕ} :
    IsNonemptySubsetSum [a] s ↔ s = a := by
  rw [isNonemptySubsetSum_iff_sublist]
  constructor
  · rintro ⟨B, hB, hne, rfl⟩
    rcases List.sublist_singleton.mp hB with rfl | rfl
    · exact (hne rfl).elim
    · simp
  · rintro rfl
    exact ⟨[s], List.Sublist.refl _, by simp, by simp⟩

/-- Recursion characterization of `IsNonemptySubsetSum` on `a :: A`. -/
theorem isNonemptySubsetSum_cons_iff {a : ℕ} {A : List ℕ} {s : ℕ} :
    IsNonemptySubsetSum (a :: A) s ↔
      IsNonemptySubsetSum A s ∨ s = a ∨ ∃ t, IsNonemptySubsetSum A t ∧ a + t = s := by
  rw [isNonemptySubsetSum_iff_sublist]
  constructor
  · rintro ⟨B, hB, hne, rfl⟩
    cases hB with
    | cons _ hB' =>
      exact Or.inl (isNonemptySubsetSum_of_sublist hB' hne rfl)
    | cons_cons _ hB' =>
      rename_i B'
      cases B' with
      | nil => exact Or.inr (Or.inl (by simp))
      | cons b rest =>
        refine Or.inr (Or.inr ⟨(b :: rest).sum,
          isNonemptySubsetSum_of_sublist hB' (by simp) rfl, by simp⟩)
  · rintro (h | rfl | ⟨t, ht, rfl⟩)
    · obtain ⟨B, hB, hne, rfl⟩ := isNonemptySubsetSum_iff_sublist.mp h
      exact ⟨B, List.Sublist.cons a hB, hne, rfl⟩
    · exact ⟨[s], List.Sublist.cons_cons s (List.nil_sublist A), by simp, by simp⟩
    · obtain ⟨B, hB, -, rfl⟩ := isNonemptySubsetSum_iff_sublist.mp ht
      exact ⟨a :: B, List.Sublist.cons_cons a hB, by simp, by simp⟩

/-- Every nonempty subset sum of `A` is bounded above by `A.sum`. -/
theorem le_sum_of_isNonemptySubsetSum {A : List ℕ} {s : ℕ} (hs : IsNonemptySubsetSum A s) :
    s ≤ A.sum := by
  obtain ⟨B, hB, -, rfl⟩ := isNonemptySubsetSum_iff_sublist.mp hs
  have hsub : ∀ {L₁ L₂ : List ℕ}, L₁.Sublist L₂ → L₁.sum ≤ L₂.sum := by
    intro L₁ L₂ h
    induction h with
    | slnil => exact le_rfl
    | cons a _ ih =>
      simp only [List.sum_cons]
      omega
    | cons_cons a _ ih =>
      simp only [List.sum_cons]
      omega
  exact hsub hB

/-- If every element of `A` is at least `m`, then every nonempty subset sum of `A` is at least
`m`. -/
theorem le_of_forall_le_of_isNonemptySubsetSum {A : List ℕ} {s m : ℕ}
    (hs : IsNonemptySubsetSum A s) (hm : ∀ a ∈ A, m ≤ a) : m ≤ s := by
  obtain ⟨B, hB, hne, rfl⟩ := isNonemptySubsetSum_iff_sublist.mp hs
  cases B with
  | nil => exact (hne rfl).elim
  | cons b rest =>
    have hb : b ∈ A := hB.subset (by simp)
    have hmb : m ≤ b := hm b hb
    simp only [List.sum_cons]
    omega

/-- If every element of `A` is positive, then every nonempty subset sum of `A` is positive. -/
theorem pos_of_isNonemptySubsetSum {A : List ℕ} {s : ℕ}
    (hpos : ∀ a ∈ A, 0 < a) (hs : IsNonemptySubsetSum A s) : 0 < s :=
  le_of_forall_le_of_isNonemptySubsetSum hs (fun a ha ↦ hpos a ha)

/-- Bridge to Mathlib's `Finset.subsetSum` on duplicate-free positive lists. -/
theorem isNonemptySubsetSum_iff_mem_finset_subsetSum {A : List ℕ} (hnd : A.Nodup)
    (hpos : ∀ a ∈ A, 0 < a) {s : ℕ} :
    IsNonemptySubsetSum A s ↔ s ∈ A.toFinset.subsetSum ∧ s ≠ 0 := by
  classical
  rw [Finset.mem_subsetSum_iff, isNonemptySubsetSum_iff_sublist]
  constructor
  · rintro ⟨B, hB, hne, rfl⟩
    refine ⟨⟨B.toFinset, ?_, ?_⟩, ?_⟩
    · intro x hx
      exact List.mem_toFinset.mpr (hB.subset (List.mem_toFinset.mp hx))
    · simpa only [List.map_id_fun, id_eq] using List.sum_toFinset id (hnd.sublist hB)
    · have := pos_of_isNonemptySubsetSum hpos (isNonemptySubsetSum_of_sublist hB hne rfl)
      omega
  · rintro ⟨⟨F, hF, rfl⟩, hne0⟩
    refine ⟨A.filter (· ∈ F), List.filter_sublist, ?_, ?_⟩
    · intro hnil
      have hFempty : F = ∅ := by
        ext x
        simp only [Finset.notMem_empty, iff_false]
        intro hx
        have hxA : x ∈ A := List.mem_toFinset.mp (hF hx)
        have : x ∈ A.filter (· ∈ F) := List.mem_filter.mpr ⟨hxA, by simpa using hx⟩
        simp [hnil] at this
      subst hFempty
      exact hne0 (by simp)
    · have hsum := List.sum_toFinset id (hnd.filter (· ∈ F))
      simp only [List.map_id_fun, id_eq] at hsum
      rw [← hsum]
      refine congrArg (fun S : Finset ℕ ↦ ∑ x ∈ S, x) (Finset.ext fun x ↦ ?_)
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h ↦ h.2, fun hx ↦ ⟨List.mem_toFinset.mp (hF hx), hx⟩⟩

/-- Filtering zeros from `A` preserves all positive nonempty subset sums. -/
theorem isNonemptySubsetSum_filter_ne_zero {A : List ℕ} {s : ℕ} (hs : 0 < s) :
    IsNonemptySubsetSum (A.filter (· != 0)) s ↔ IsNonemptySubsetSum A s := by
  constructor
  · exact isNonemptySubsetSum_mono List.filter_sublist
  · intro h
    obtain ⟨B, hB, -, rfl⟩ := isNonemptySubsetSum_iff_sublist.mp h
    refine isNonemptySubsetSum_of_sublist (hB.filter (· != 0)) ?_ ?_
    · intro hnil
      have hall0 : ∀ b ∈ B, b = 0 := by
        intro b hb
        by_contra hb0
        have : b ∈ B.filter (· != 0) := List.mem_filter.mpr ⟨hb, by simpa using hb0⟩
        simp [hnil] at this
      have hsum0 : B.sum = 0 := List.sum_eq_zero_iff.mpr hall0
      omega
    · clear h hB hs
      induction B with
      | nil => rfl
      | cons b bs ih =>
        cases b with
        | zero =>
          simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
            List.sum_cons, zero_add]
          exact ih
        | succ k =>
          simp only [List.filter_cons, bne_iff_ne, ne_eq, Nat.add_eq_zero_iff, one_ne_zero,
            and_false, not_false_eq_true, ↓reduceIte, List.sum_cons]
          omega

/-- Characterization of `IsCommonSubsetSum`: nonempty family whose every set admits `s` as a
nonempty subset sum. -/
theorem isCommonSubsetSum_iff {x : MISSPInstance} {s : ℕ} :
    IsCommonSubsetSum x s ↔ x.sets ≠ [] ∧ ∀ A ∈ x.sets, IsNonemptySubsetSum A s :=
  Iff.rfl

/-- Characterization of membership in `MISSP`. -/
theorem mem_MISSP_iff {x : MISSPInstance} :
    x ∈ MISSP ↔ ∃ s, IsCommonSubsetSum x s :=
  Iff.rfl

/-- Characterization of `IsEqualSizePositive`. -/
theorem isEqualSizePositive_iff {x : MISSPInstance} :
    IsEqualSizePositive x ↔
      x.sets ≠ [] ∧ (∃ m, 0 < m ∧ ∀ A ∈ x.sets, A.length = m) ∧
        ∀ A ∈ x.sets, ∀ a ∈ A, 0 < a :=
  Iff.rfl

/-- Characterization of membership in `EqualSizePositiveMISSP`. -/
theorem mem_equalSizePositiveMISSP_iff {x : MISSPInstance} :
    x ∈ EqualSizePositiveMISSP ↔ IsEqualSizePositive x ∧ x ∈ MISSP :=
  Iff.rfl

/-- An empty family has no common subset sum. -/
@[simp]
theorem isCommonSubsetSum_nil_iff {s : ℕ} : ¬ IsCommonSubsetSum ⟨[]⟩ s :=
  fun h ↦ h.1 rfl

/-- For a singleton family `[A]`, common subset sums coincide with nonempty subset sums of `A`. -/
@[simp]
theorem isCommonSubsetSum_singleton_iff {A : List ℕ} {s : ℕ} :
    IsCommonSubsetSum ⟨[A]⟩ s ↔ IsNonemptySubsetSum A s := by
  simp [IsCommonSubsetSum]

/-- Adding a set `A` to a nonempty family `As` intersects its nonempty subset sums with those of
`As`. -/
theorem isCommonSubsetSum_cons_iff {A : List ℕ} {As : List (List ℕ)} (hAs : As ≠ []) {s : ℕ} :
    IsCommonSubsetSum ⟨A :: As⟩ s ↔ IsNonemptySubsetSum A s ∧ IsCommonSubsetSum ⟨As⟩ s := by
  constructor
  · rintro ⟨-, hall⟩
    exact ⟨hall A (by simp), hAs, fun B hB ↦ hall B (by simp [hB])⟩
  · rintro ⟨hA, -, hall⟩
    refine ⟨by simp, fun B hB ↦ ?_⟩
    rcases List.mem_cons.mp hB with rfl | hB'
    · exact hA
    · exact hall B hB'

/-- Monotonicity under adding a set (§2): if `s` is a common sum of `A :: As` with `As ≠ []`,
then `s` is a common sum of `As`. -/
theorem isCommonSubsetSum_of_cons {A : List ℕ} {As : List (List ℕ)} (hAs : As ≠ []) {s : ℕ}
    (h : IsCommonSubsetSum ⟨A :: As⟩ s) : IsCommonSubsetSum ⟨As⟩ s :=
  ((isCommonSubsetSum_cons_iff hAs).mp h).2

/-- Monotonicity under extending every set by a new item (§2): prepending a column `col` to a
family `As` of matching length preserves every common subset sum. -/
theorem isCommonSubsetSum_zipWith_cons {col : List ℕ} {As : List (List ℕ)}
    (hlen : col.length = As.length) {s : ℕ} (h : IsCommonSubsetSum ⟨As⟩ s) :
    IsCommonSubsetSum ⟨List.zipWith List.cons col As⟩ s := by
  rcases h with ⟨hne, hall⟩
  refine ⟨?_, ?_⟩
  · intro hnil
    have hnil' : List.zipWith List.cons col As = [] := hnil
    have hlen' : (List.zipWith List.cons col As).length = 0 := congrArg List.length hnil'
    rw [List.length_zipWith, hlen, min_self] at hlen'
    exact hne (List.eq_nil_of_length_eq_zero hlen')
  · intro B hB
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hB
    rw [List.length_zipWith, hlen, min_self] at hi
    rw [List.getElem_zipWith]
    exact isNonemptySubsetSum_mono (List.sublist_cons_self _ _) (hall _ (List.getElem_mem hi))

/-- Any common nonempty subset sum is bounded above by the sum of every set in the family. -/
theorem le_sum_of_isCommonSubsetSum {x : MISSPInstance} {s : ℕ}
    (h : IsCommonSubsetSum x s) {A : List ℕ} (hA : A ∈ x.sets) : s ≤ A.sum :=
  le_sum_of_isNonemptySubsetSum (h.2 A hA)

/-- Any common nonempty subset sum is at least any uniform lower bound on the elements of some set
in the family. -/
theorem le_of_forall_le_of_isCommonSubsetSum {x : MISSPInstance} {s m : ℕ}
    (h : IsCommonSubsetSum x s) {A : List ℕ} (hA : A ∈ x.sets) (hm : ∀ a ∈ A, m ≤ a) : m ≤ s :=
  le_of_forall_le_of_isNonemptySubsetSum (h.2 A hA) hm

/-- Uniqueness of the plaintext under the singularity constraint (§3). -/
theorem isSingular_unique {x : MISSPInstance} {s₁ s₂ : ℕ}
    (h₁ : IsSingular x s₁) (h₂ : IsSingular x s₂) : s₁ = s₂ :=
  (h₁.2 s₂ h₂.1).symm

/-- Equivalence between `IsEqualSubsetSum` and two-set MISSP over a partition of `A` (§1–§2). -/
theorem isEqualSubsetSum_iff_exists_split_missp {A : List ℕ} {s : ℕ} :
    IsEqualSubsetSum A s ↔
      ∃ P Q : List ℕ, (P : Multiset ℕ) + (Q : Multiset ℕ) = (A : Multiset ℕ) ∧
        IsCommonSubsetSum ⟨[P, Q]⟩ s := by
  constructor
  · rintro ⟨B₁, B₂, hne₁, hne₂, hle, hsum₁, hsum₂⟩
    obtain ⟨R, hR⟩ := Multiset.le_iff_exists_add.mp hle
    obtain ⟨P, hP⟩ := Quotient.exists_rep B₁
    obtain ⟨Q, hQ⟩ := Quotient.exists_rep (B₂ + R)
    have hP' : (P : Multiset ℕ) = B₁ := hP
    have hQ' : (Q : Multiset ℕ) = B₂ + R := hQ
    refine ⟨P, Q, ?_, by simp, ?_⟩
    · rw [hP', hQ', ← add_assoc]
      exact hR.symm
    · intro X hX
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl
      · exact ⟨B₁, hP'.symm.le, hne₁, hsum₁⟩
      · exact ⟨B₂, by rw [hQ']; exact le_self_add, hne₂, hsum₂⟩
  · rintro ⟨P, Q, hPQ, -, hall⟩
    obtain ⟨B₁, hB₁, hne₁, hsum₁⟩ := hall P (by simp)
    obtain ⟨B₂, hB₂, hne₂, hsum₂⟩ := hall Q (by simp)
    exact ⟨B₁, B₂, hne₁, hne₂, (add_le_add hB₁ hB₂).trans_eq hPQ, hsum₁, hsum₂⟩

/-- Bridge between the `Finset` and `List`/`Multiset` formulations of Equal Subset Sum on
duplicate-free lists (§1). -/
theorem isEqualSubsetSumFinset_iff_isEqualSubsetSum {A : List ℕ} (hnd : A.Nodup) {s : ℕ} :
    IsEqualSubsetSumFinset A.toFinset s ↔ IsEqualSubsetSum A s := by
  have hval_sum : ∀ S : Finset ℕ, (∑ a ∈ S, a) = S.val.sum := fun S ↦ by
    change (S.val.map fun a ↦ a).sum = S.val.sum
    rw [Multiset.map_id']
  constructor
  · rintro ⟨A₁, A₂, h₁, h₂, hdisj, hne₁, hne₂, hsum₁, hsum₂⟩
    have hsum₁' : A₁.val.sum = s := (hval_sum A₁).symm.trans hsum₁
    have hsum₂' : A₂.val.sum = s := (hval_sum A₂).symm.trans hsum₂
    refine ⟨A₁.val, A₂.val, Finset.val_eq_zero.not.mpr hne₁.ne_empty,
      Finset.val_eq_zero.not.mpr hne₂.ne_empty, ?_, hsum₁', hsum₂'⟩
    have hval : A₁.val + A₂.val = (A₁ ∪ A₂).val := by
      rw [← Finset.disjUnion_eq_union A₁ A₂ hdisj]
      rfl
    rw [hval]
    have hsub : (A₁ ∪ A₂) ⊆ A.toFinset := Finset.union_subset h₁ h₂
    have hle : (A₁ ∪ A₂).val ≤ A.toFinset.val := Finset.val_le_iff.mpr hsub
    simpa [List.toFinset_val, hnd.dedup] using hle
  · rintro ⟨B₁, B₂, hne₁, hne₂, hle, hsum₁, hsum₂⟩
    have hndA : (A : Multiset ℕ).Nodup := by simpa using hnd
    have hndSum : (B₁ + B₂).Nodup := Multiset.nodup_of_le hle hndA
    have hnd₁ : B₁.Nodup := (Multiset.nodup_add.mp hndSum).1
    have hnd₂ : B₂.Nodup := (Multiset.nodup_add.mp hndSum).2.1
    have hdisj : Disjoint B₁ B₂ := (Multiset.nodup_add.mp hndSum).2.2
    refine ⟨⟨B₁, hnd₁⟩, ⟨B₂, hnd₂⟩, ?_, ?_, Finset.disjoint_val.mp hdisj, ?_, ?_,
      (hval_sum ⟨B₁, hnd₁⟩).trans hsum₁, (hval_sum ⟨B₂, hnd₂⟩).trans hsum₂⟩
    · intro x hx
      exact List.mem_toFinset.mpr (Multiset.mem_coe.mp
        (Multiset.subset_of_le (le_self_add.trans hle) hx))
    · intro x hx
      exact List.mem_toFinset.mpr (Multiset.mem_coe.mp
        (Multiset.subset_of_le (le_add_self.trans hle) hx))
    · obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne₁
      exact ⟨x, hx⟩
    · obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne₂
      exact ⟨x, hx⟩

/-! ### Verified Range-Pruned Sorted-List Solver (Abstract & §2) -/

/-- Structural helper merging `x :: xs` (with recursive merger `recMerge` for `xs`) against a
strictly increasing list `ys`. Uses primitive `Nat.blt` for fast kernel evaluation. -/
@[expose] def mergeSortedCons (x : ℕ) (xs : List ℕ) (recMerge : List ℕ → List ℕ) :
    List ℕ → List ℕ
  | [] => x :: xs
  | y :: ys =>
    if Nat.blt x y then x :: recMerge (y :: ys)
    else if Nat.blt y x then y :: mergeSortedCons x xs recMerge ys
    else x :: recMerge ys

/-- Merge two strictly increasing lists of natural numbers into a strictly increasing union without
duplicates. -/
@[expose] def mergeSorted : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | x :: xs, ys => mergeSortedCons x xs (mergeSorted xs) ys

/-- Structural helper intersecting `x :: xs` (with recursive intersector `recInter` for `xs`)
against a strictly increasing list `ys`. Uses primitive `Nat.blt` for fast kernel evaluation. -/
@[expose] def intersectSortedCons (x : ℕ) (recInter : List ℕ → List ℕ) : List ℕ → List ℕ
  | [] => []
  | y :: ys =>
    if Nat.blt x y then recInter (y :: ys)
    else if Nat.blt y x then intersectSortedCons x recInter ys
    else x :: recInter ys

/-- Intersect two strictly increasing lists of natural numbers into a strictly increasing list. -/
@[expose] def intersectSorted : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | x :: xs, ys => intersectSortedCons x (intersectSorted xs) ys

/-- Compute the strictly increasing list of all nonempty subset sums of `A` bounded above by `hi`,
pruning sums above `hi` at every step (dispensing non-relevant candidate sums, Abstract & §2). -/
@[expose] def sortedNonemptySumsBounded (hi : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: as =>
    let prev := sortedNonemptySumsBounded hi as
    let shifted := (prev.map (· + a)).filter (· ≤ hi)
    let withA := if a ≤ hi then mergeSorted [a] shifted else shifted
    mergeSorted prev withA

/-- Upper bound for any common subset sum of `sets`: the minimum row sum (or `0` if empty). -/
@[expose] def minRowSum : List (List ℕ) → ℕ
  | [] => 0
  | A :: As => As.foldl (fun acc B ↦ min acc B.sum) A.sum

/-- Compute the strictly increasing list of all common nonempty subset sums of `sets`, discarding
candidate sums exceeding `minRowSum sets`. -/
@[expose] def solveMISSP : List (List ℕ) → List ℕ
  | [] => []
  | A :: As =>
    let hi := minRowSum (A :: As)
    As.foldl (fun acc B ↦ if acc.isEmpty then [] else
      intersectSorted acc (sortedNonemptySumsBounded hi B))
      (sortedNonemptySumsBounded hi A)

/-- The finite set of all common nonempty subset sums of a MISSP instance `x`. -/
def commonSubsetSums (x : MISSPInstance) : Finset ℕ :=
  (solveMISSP x.sets).toFinset

private theorem mem_mergeSorted_iff (xs ys : List ℕ) (z : ℕ) :
    z ∈ mergeSorted xs ys ↔ z ∈ xs ∨ z ∈ ys := by
  induction xs generalizing ys with
  | nil => simp [mergeSorted]
  | cons x xs ihx =>
    induction ys with
    | nil => simp [mergeSorted, mergeSortedCons]
    | cons y ys ihy =>
      change z ∈ (if Nat.blt x y then x :: mergeSorted xs (y :: ys)
        else if Nat.blt y x then y :: mergeSorted (x :: xs) ys
        else x :: mergeSorted xs ys) ↔ _
      split_ifs with hxy hyx
      · simp only [List.mem_cons, ihx]
        tauto
      · simp only [List.mem_cons, ihy]
        tauto
      · simp only [Nat.blt_eq] at hxy hyx
        have hEq : x = y := by omega
        subst hEq
        simp only [List.mem_cons, ihx]
        tauto

private theorem pairwise_lt_mergeSorted {xs ys : List ℕ}
    (hxs : xs.Pairwise (· < ·)) (hys : ys.Pairwise (· < ·)) :
    (mergeSorted xs ys).Pairwise (· < ·) := by
  induction xs generalizing ys with
  | nil => simpa [mergeSorted] using hys
  | cons x xs ihx =>
    induction ys with
    | nil => simpa [mergeSorted, mergeSortedCons] using hxs
    | cons y ys ihy =>
      change (if Nat.blt x y then x :: mergeSorted xs (y :: ys)
        else if Nat.blt y x then y :: mergeSorted (x :: xs) ys
        else x :: mergeSorted xs ys).Pairwise (· < ·)
      have hx_rel := (List.pairwise_cons.mp hxs).1
      have hxs' := (List.pairwise_cons.mp hxs).2
      have hy_rel := (List.pairwise_cons.mp hys).1
      have hys' := (List.pairwise_cons.mp hys).2
      split_ifs with hxy hyx
      · rw [Nat.blt_eq] at hxy
        refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, ihx hxs' hys⟩
        rcases (mem_mergeSorted_iff xs (y :: ys) z).mp hz with h1 | h2
        · exact hx_rel z h1
        · rcases List.mem_cons.mp h2 with rfl | h2'
          · exact hxy
          · exact lt_trans hxy (hy_rel z h2')
      · rw [Nat.blt_eq] at hyx
        refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, ihy hys'⟩
        rcases (mem_mergeSorted_iff (x :: xs) ys z).mp hz with h1 | h2
        · rcases List.mem_cons.mp h1 with rfl | h1'
          · exact hyx
          · exact lt_trans hyx (hx_rel z h1')
        · exact hy_rel z h2
      · simp only [Nat.blt_eq] at hxy hyx
        have hEq : x = y := by omega
        subst hEq
        refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, ihx hxs' hys'⟩
        rcases (mem_mergeSorted_iff xs ys z).mp hz with h1 | h2
        · exact hx_rel z h1
        · exact hy_rel z h2

private theorem mem_intersectSorted_iff {xs ys : List ℕ}
    (hxs : xs.Pairwise (· < ·)) (hys : ys.Pairwise (· < ·)) (z : ℕ) :
    z ∈ intersectSorted xs ys ↔ z ∈ xs ∧ z ∈ ys := by
  induction xs generalizing ys with
  | nil => simp [intersectSorted]
  | cons x xs ihx =>
    induction ys with
    | nil => simp [intersectSorted, intersectSortedCons]
    | cons y ys ihy =>
      change z ∈ (if Nat.blt x y then intersectSorted xs (y :: ys)
        else if Nat.blt y x then intersectSorted (x :: xs) ys
        else x :: intersectSorted xs ys) ↔ _
      have hx_rel := (List.pairwise_cons.mp hxs).1
      have hxs' := (List.pairwise_cons.mp hxs).2
      have hy_rel := (List.pairwise_cons.mp hys).1
      have hys' := (List.pairwise_cons.mp hys).2
      split_ifs with hxy hyx
      · rw [Nat.blt_eq] at hxy
        rw [ihx hxs' hys]
        constructor
        · rintro ⟨hz1, hz2⟩
          exact ⟨List.mem_cons_of_mem x hz1, hz2⟩
        · rintro ⟨hz1, hz2⟩
          rcases List.mem_cons.mp hz1 with hzx | hz1'
          · rcases List.mem_cons.mp hz2 with hzy | hz2'
            · omega
            · have := hy_rel z hz2'
              omega
          · exact ⟨hz1', hz2⟩
      · rw [Nat.blt_eq] at hyx
        rw [ihy hys']
        constructor
        · rintro ⟨hz1, hz2⟩
          exact ⟨hz1, List.mem_cons_of_mem y hz2⟩
        · rintro ⟨hz1, hz2⟩
          rcases List.mem_cons.mp hz2 with hzy | hz2'
          · rcases List.mem_cons.mp hz1 with hzx | hz1'
            · omega
            · have := hx_rel z hz1'
              omega
          · exact ⟨hz1, hz2'⟩
      · simp only [Nat.blt_eq] at hxy hyx
        have hEq : x = y := by omega
        subst hEq
        simp only [List.mem_cons, ihx hxs' hys']
        constructor
        · rintro (hzx | ⟨h1, h2⟩)
          · exact ⟨Or.inl hzx, Or.inl hzx⟩
          · exact ⟨Or.inr h1, Or.inr h2⟩
        · rintro ⟨hzx | h1, hzx' | h2⟩
          · exact Or.inl hzx
          · exact Or.inl hzx
          · exact Or.inl hzx'
          · exact Or.inr ⟨h1, h2⟩

private theorem pairwise_lt_intersectSorted {xs ys : List ℕ}
    (hxs : xs.Pairwise (· < ·)) (hys : ys.Pairwise (· < ·)) :
    (intersectSorted xs ys).Pairwise (· < ·) := by
  induction xs generalizing ys with
  | nil => simp [intersectSorted]
  | cons x xs ihx =>
    induction ys with
    | nil => simp [intersectSorted, intersectSortedCons]
    | cons y ys ihy =>
      change (if Nat.blt x y then intersectSorted xs (y :: ys)
        else if Nat.blt y x then intersectSorted (x :: xs) ys
        else x :: intersectSorted xs ys).Pairwise (· < ·)
      have hx_rel := (List.pairwise_cons.mp hxs).1
      have hxs' := (List.pairwise_cons.mp hxs).2
      have hys' := (List.pairwise_cons.mp hys).2
      split_ifs with hxy hyx
      · exact ihx hxs' hys
      · exact ihy hys'
      · refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, ihx hxs' hys'⟩
        exact hx_rel z ((mem_intersectSorted_iff hxs' hys' z).mp hz).1

private theorem pairwise_lt_sortedNonemptySumsBounded (hi : ℕ) (A : List ℕ) :
    (sortedNonemptySumsBounded hi A).Pairwise (· < ·) := by
  induction A with
  | nil => simp [sortedNonemptySumsBounded]
  | cons a as ih =>
    simp only [sortedNonemptySumsBounded]
    have hmap : ((sortedNonemptySumsBounded hi as).map (· + a)).Pairwise (· < ·) :=
      List.pairwise_map.mpr (ih.imp fun h ↦ by omega)
    have hfilt : (((sortedNonemptySumsBounded hi as).map (· + a)).filter (· ≤ hi)).Pairwise
        (· < ·) :=
      hmap.filter _
    refine pairwise_lt_mergeSorted ih ?_
    split_ifs
    · exact pairwise_lt_mergeSorted (by simp) hfilt
    · exact hfilt

private theorem mem_sortedNonemptySumsBounded_iff (hi : ℕ) (A : List ℕ) (s : ℕ) :
    s ∈ sortedNonemptySumsBounded hi A ↔ s ≤ hi ∧ IsNonemptySubsetSum A s := by
  induction A generalizing s with
  | nil => simp [sortedNonemptySumsBounded]
  | cons a as ih =>
    simp only [sortedNonemptySumsBounded, mem_mergeSorted_iff, ih,
      isNonemptySubsetSum_cons_iff]
    constructor
    · rintro (⟨hle, hsub⟩ | hright)
      · exact ⟨hle, Or.inl hsub⟩
      · split_ifs at hright with ha
        · rw [mem_mergeSorted_iff] at hright
          rcases hright with hEq | hsh
          · simp only [List.mem_singleton] at hEq
            subst hEq
            exact ⟨ha, Or.inr (Or.inl rfl)⟩
          · simp only [List.mem_filter, List.mem_map, decide_eq_true_eq] at hsh
            rcases hsh with ⟨⟨t, ht, rfl⟩, hle⟩
            have ht' := (ih t).mp ht
            exact ⟨hle, Or.inr (Or.inr ⟨t, ht'.2, by omega⟩)⟩
        · simp only [List.mem_filter, List.mem_map, decide_eq_true_eq] at hright
          rcases hright with ⟨⟨t, ht, rfl⟩, hle⟩
          have ht' := (ih t).mp ht
          exact ⟨hle, Or.inr (Or.inr ⟨t, ht'.2, by omega⟩)⟩
    · rintro ⟨hle, hsub | rfl | ⟨t, ht, rfl⟩⟩
      · exact Or.inl ⟨hle, hsub⟩
      · refine Or.inr ?_
        simp only [hle, ↓reduceIte, mem_mergeSorted_iff, List.mem_singleton, true_or]
      · refine Or.inr ?_
        have ht_le : t ≤ hi := by omega
        have hmem : a + t ∈
            ((sortedNonemptySumsBounded hi as).map (· + a)).filter (· ≤ hi) := by
          simp only [List.mem_filter, List.mem_map, decide_eq_true_eq]
          exact ⟨⟨t, (ih t).mpr ⟨ht_le, ht⟩, by omega⟩, hle⟩
        split_ifs
        · rw [mem_mergeSorted_iff]
          exact Or.inr hmem
        · exact hmem

private theorem le_foldl_min (Bs : List (List ℕ)) (init s : ℕ)
    (hinit : s ≤ init) (hBs : ∀ C ∈ Bs, s ≤ C.sum) :
    s ≤ Bs.foldl (fun acc D ↦ min acc D.sum) init := by
  induction Bs generalizing init with
  | nil => simpa using hinit
  | cons C Cs ih =>
    simp only [List.foldl_cons]
    exact ih (min init C.sum) (le_min hinit (hBs C (by simp)))
      (fun D hD ↦ hBs D (by simp [hD]))

private theorem le_minRowSum_of_forall_le {As : List (List ℕ)} (hne : As ≠ []) {s : ℕ}
    (hs : ∀ A ∈ As, s ≤ A.sum) : s ≤ minRowSum As := by
  cases As with
  | nil => exact (hne rfl).elim
  | cons B Bs =>
    exact le_foldl_min Bs B.sum s (hs B (by simp)) (fun C hC ↦ hs C (by simp [hC]))

private theorem pairwise_lt_solveMISSP_foldl (hi : ℕ) (Bs : List (List ℕ)) (acc : List ℕ)
    (hacc : acc.Pairwise (· < ·)) :
    (Bs.foldl (fun acc B ↦ if acc.isEmpty then [] else
      intersectSorted acc (sortedNonemptySumsBounded hi B)) acc).Pairwise (· < ·) := by
  induction Bs generalizing acc with
  | nil => exact hacc
  | cons B Bs ih =>
    simp only [List.foldl_cons]
    refine ih _ ?_
    split_ifs
    · simp
    · exact pairwise_lt_intersectSorted hacc (pairwise_lt_sortedNonemptySumsBounded hi B)

/-- The output of `solveMISSP` is strictly increasing (and hence duplicate-free). -/
theorem solveMISSP_pairwise_lt (sets : List (List ℕ)) : (solveMISSP sets).Pairwise (· < ·) := by
  cases sets with
  | nil => simp [solveMISSP]
  | cons A As =>
    exact pairwise_lt_solveMISSP_foldl _ As _ (pairwise_lt_sortedNonemptySumsBounded _ A)

private theorem mem_solveMISSP_foldl_iff (hi s : ℕ) (Bs : List (List ℕ)) (acc : List ℕ)
    (hacc : acc.Pairwise (· < ·)) :
    s ∈ Bs.foldl (fun acc B ↦ if acc.isEmpty then [] else
      intersectSorted acc (sortedNonemptySumsBounded hi B)) acc ↔
      s ∈ acc ∧ ∀ B ∈ Bs, s ≤ hi ∧ IsNonemptySubsetSum B s := by
  induction Bs generalizing acc with
  | nil => simp
  | cons B Bs ih =>
    simp only [List.foldl_cons]
    cases acc with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte, ih [] (by simp), List.not_mem_nil, false_and]
    | cons a as =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      rw [ih _ (pairwise_lt_intersectSorted hacc (pairwise_lt_sortedNonemptySumsBounded hi B)),
        mem_intersectSorted_iff hacc (pairwise_lt_sortedNonemptySumsBounded hi B),
        mem_sortedNonemptySumsBounded_iff]
      simp only [List.mem_cons, forall_eq_or_imp]
      tauto

/-- **Soundness and completeness of the pruned MISSP solver**: `s ∈ solveMISSP sets` if and only
if `s` is a common nonempty subset sum of `⟨sets⟩`. -/
theorem mem_solveMISSP_iff (sets : List (List ℕ)) (s : ℕ) :
    s ∈ solveMISSP sets ↔ IsCommonSubsetSum ⟨sets⟩ s := by
  cases sets with
  | nil => simp [solveMISSP]
  | cons A As =>
    simp only [solveMISSP]
    set hi := minRowSum (A :: As)
    rw [mem_solveMISSP_foldl_iff hi s As _ (pairwise_lt_sortedNonemptySumsBounded hi A),
      mem_sortedNonemptySumsBounded_iff]
    constructor
    · rintro ⟨⟨-, hA⟩, hAs⟩
      refine ⟨by simp, fun B hB ↦ ?_⟩
      rcases List.mem_cons.mp hB with rfl | hB'
      · exact hA
      · exact (hAs B hB').2
    · rintro ⟨hne, hall⟩
      have hs_hi : s ≤ hi :=
        le_minRowSum_of_forall_le hne (fun B hB ↦ le_sum_of_isNonemptySubsetSum (hall B hB))
      exact ⟨⟨hs_hi, hall A (by simp)⟩, fun B hB ↦ ⟨hs_hi, hall B (by simp [hB])⟩⟩

/-- Membership in `commonSubsetSums x` is equivalent to `IsCommonSubsetSum x`. -/
theorem mem_commonSubsetSums_iff {x : MISSPInstance} {s : ℕ} :
    s ∈ commonSubsetSums x ↔ IsCommonSubsetSum x s := by
  simp only [commonSubsetSums, List.mem_toFinset, mem_solveMISSP_iff]

/-- `x ∈ MISSP` if and only if `commonSubsetSums x` is nonempty. -/
theorem mem_MISSP_iff_commonSubsetSums_nonempty {x : MISSPInstance} :
    x ∈ MISSP ↔ (commonSubsetSums x).Nonempty := by
  simp [MISSP, Finset.Nonempty, mem_commonSubsetSums_iff]

/-- `commonSubsetSums x` is empty if and only if `solveMISSP x.sets = []`. -/
theorem commonSubsetSums_eq_empty_iff {x : MISSPInstance} :
    commonSubsetSums x = ∅ ↔ solveMISSP x.sets = [] := by
  simp [commonSubsetSums]

/-- `IsSingular x s` holds if and only if `commonSubsetSums x = {s}`. -/
theorem isSingular_iff_commonSubsetSums_eq_singleton {x : MISSPInstance} {s : ℕ} :
    IsSingular x s ↔ commonSubsetSums x = {s} := by
  rw [Finset.ext_iff]
  simp only [IsSingular, mem_commonSubsetSums_iff, Finset.mem_singleton]
  exact ⟨fun ⟨hs, hu⟩ t ↦ ⟨hu t, fun h ↦ h ▸ hs⟩,
    fun h ↦ ⟨(h s).mpr rfl, fun t ht ↦ (h t).mp ht⟩⟩

/-- `IsSingular x s` holds if and only if `solveMISSP x.sets = [s]`. -/
theorem isSingular_iff_solveMISSP_eq_singleton {x : MISSPInstance} {s : ℕ} :
    IsSingular x s ↔ solveMISSP x.sets = [s] := by
  have hnd : (solveMISSP x.sets).Nodup := (solveMISSP_pairwise_lt x.sets).imp ne_of_lt
  constructor
  · intro h
    cases hl : solveMISSP x.sets with
    | nil =>
      have := (mem_solveMISSP_iff x.sets s).mpr h.1
      simp [hl] at this
    | cons a rest =>
      have ha : a = s := h.2 a ((mem_solveMISSP_iff x.sets a).mp (by simp [hl]))
      subst ha
      cases rest with
      | nil => rfl
      | cons b rest' =>
        have hb : b = a := h.2 b ((mem_solveMISSP_iff x.sets b).mp (by simp [hl]))
        subst hb
        rw [hl] at hnd
        simp at hnd
  · intro h
    refine ⟨(mem_solveMISSP_iff x.sets s).mp (by simp [h]), fun t ht ↦ ?_⟩
    have := (mem_solveMISSP_iff x.sets t).mpr ht
    simpa [h] using this

/-! ### Verified Horowitz–Sahni Meet-in-the-Middle Solver (§1 [4]) -/

/-- `IsSubsetSum A s` holds when some sub-multiset `B ≤ A` (possibly empty) sums to `s`. -/
def IsSubsetSum (A : List ℕ) (s : ℕ) : Prop :=
  ∃ B : Multiset ℕ, B ≤ (A : Multiset ℕ) ∧ B.sum = s

/-- Specification of `IsSubsetSum`. -/
theorem isSubsetSum_iff {A : List ℕ} {s : ℕ} :
    IsSubsetSum A s ↔ ∃ B : Multiset ℕ, B ≤ (A : Multiset ℕ) ∧ B.sum = s := Iff.rfl

/-- Every nonempty subset sum is a subset sum. -/
theorem isSubsetSum_of_isNonemptySubsetSum {A : List ℕ} {s : ℕ}
    (h : IsNonemptySubsetSum A s) : IsSubsetSum A s := by
  obtain ⟨B, hB, -, hsum⟩ := h
  exact ⟨B, hB, hsum⟩

/-- On a list of strictly positive integers, nonempty subset sums are positive subset sums. -/
theorem isNonemptySubsetSum_iff_pos_and_isSubsetSum {A : List ℕ} (hpos : ∀ a ∈ A, 0 < a) {s : ℕ} :
    IsNonemptySubsetSum A s ↔ 0 < s ∧ IsSubsetSum A s := by
  constructor
  · rintro ⟨B, hB, hne, rfl⟩
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
    have hxA : x ∈ A := Multiset.mem_coe.mp (Multiset.subset_of_le hB hx)
    have hxpos : 0 < x := hpos x hxA
    have hsum_pos : 0 < B.sum := by
      rw [← Multiset.cons_erase hx, Multiset.sum_cons]
      omega
    exact ⟨hsum_pos, B, hB, rfl⟩
  · rintro ⟨hs, B, hB, hsum⟩
    refine ⟨B, hB, ?_, hsum⟩
    rintro rfl
    simp at hsum
    omega

/-- `IsSubsetSum A s` is equivalent to the existence of a sublist `B <+ A` summing to `s`. -/
theorem isSubsetSum_iff_sublist {A : List ℕ} {s : ℕ} :
    IsSubsetSum A s ↔ ∃ B : List ℕ, B.Sublist A ∧ B.sum = s := by
  unfold IsSubsetSum
  rw [Cslib.Complexity.exists_le_coe_iff_exists_sublist (fun B ↦ B.sum = s)]
  refine exists_congr fun B ↦ and_congr_right fun _ ↦ ?_
  simp only [Multiset.sum_coe]

/-- The only subset sum of the empty list is `0`. -/
@[simp]
theorem isSubsetSum_nil_iff {s : ℕ} : IsSubsetSum [] s ↔ s = 0 := by
  rw [isSubsetSum_iff_sublist]
  constructor
  · rintro ⟨B, hB, rfl⟩
    simp [List.sublist_nil.mp hB]
  · rintro rfl
    exact ⟨[], List.Sublist.slnil, rfl⟩

/-- Recursion characterization of `IsSubsetSum` on `a :: A`. -/
theorem isSubsetSum_cons_iff {a : ℕ} {A : List ℕ} {s : ℕ} :
    IsSubsetSum (a :: A) s ↔ IsSubsetSum A s ∨ ∃ t, IsSubsetSum A t ∧ t + a = s := by
  rw [isSubsetSum_iff_sublist]
  constructor
  · rintro ⟨B, hB, rfl⟩
    cases hB with
    | cons _ hB' =>
      exact Or.inl (isSubsetSum_iff_sublist.mpr ⟨B, hB', rfl⟩)
    | cons_cons _ hB' =>
      rename_i B'
      refine Or.inr ⟨B'.sum, isSubsetSum_iff_sublist.mpr ⟨B', hB', rfl⟩, ?_⟩
      simp [Nat.add_comm]
  · rintro (h | ⟨t, ht, rfl⟩)
    · obtain ⟨B, hB, rfl⟩ := isSubsetSum_iff_sublist.mp h
      exact ⟨B, List.Sublist.cons a hB, rfl⟩
    · obtain ⟨B, hB, rfl⟩ := isSubsetSum_iff_sublist.mp ht
      exact ⟨a :: B, List.Sublist.cons_cons a hB, by simp [Nat.add_comm]⟩

/-- Splitting characterization of `IsSubsetSum` over `L ++ R` (Horowitz–Sahni [4]). -/
theorem isSubsetSum_append_iff {L R : List ℕ} {s : ℕ} :
    IsSubsetSum (L ++ R) s ↔ ∃ a b, IsSubsetSum L a ∧ IsSubsetSum R b ∧ a + b = s := by
  induction L generalizing s with
  | nil =>
    simp only [List.nil_append, isSubsetSum_nil_iff]
    constructor
    · intro h
      exact ⟨0, s, rfl, h, by omega⟩
    · rintro ⟨a, b, rfl, hb, rfl⟩
      simpa using hb
  | cons x xs ih =>
    simp only [List.cons_append, isSubsetSum_cons_iff, ih]
    constructor
    · rintro (⟨a, b, ha, hb, rfl⟩ | ⟨t, ⟨a, b, ha, hb, rfl⟩, rfl⟩)
      · exact ⟨a, b, Or.inl ha, hb, rfl⟩
      · exact ⟨a + x, b, Or.inr ⟨a, ha, rfl⟩, hb, by omega⟩
    · rintro ⟨a, b, (ha | ⟨u, hu, rfl⟩), hb, rfl⟩
      · exact Or.inl ⟨a, b, ha, hb, rfl⟩
      · exact Or.inr ⟨u + b, ⟨u, b, hu, hb, rfl⟩, by omega⟩

/-- Compute the strictly increasing list of all subset sums of `A` (including `0` for the empty
subset), used by the Horowitz–Sahni meet-in-the-middle solver (§1 [4]). -/
@[expose] def sortedSums : List ℕ → List ℕ
  | [] => [0]
  | a :: as =>
    let prev := sortedSums as
    mergeSorted prev (prev.map (· + a))

/-- `sortedSums A` is strictly increasing. -/
theorem pairwise_lt_sortedSums (A : List ℕ) : (sortedSums A).Pairwise (· < ·) := by
  induction A with
  | nil => simp [sortedSums]
  | cons a as ih =>
    simp only [sortedSums]
    have hmap : ((sortedSums as).map (· + a)).Pairwise (· < ·) :=
      List.pairwise_map.mpr (ih.imp fun h ↦ by omega)
    exact pairwise_lt_mergeSorted ih hmap

/-- Membership in `sortedSums A` is equivalent to `IsSubsetSum A`. -/
theorem mem_sortedSums_iff (A : List ℕ) (s : ℕ) : s ∈ sortedSums A ↔ IsSubsetSum A s := by
  induction A generalizing s with
  | nil => simp [sortedSums]
  | cons a as ih =>
    simp only [sortedSums, mem_mergeSorted_iff, List.mem_map, ih, isSubsetSum_cons_iff]

/-- Structural helper for two-pointer meet-in-the-middle sum search. -/
@[expose] def twoPointerSumCons (target a : ℕ) (recStep : List ℕ → Bool) : List ℕ → Bool
  | [] => false
  | b :: bs =>
    if a + b == target then true
    else if a + b < target then recStep (b :: bs)
    else twoPointerSumCons target a recStep bs

/-- Two-pointer meet-in-the-middle search: given an ascending list `asc` and a descending list
`desc`, decides whether there exist `a ∈ asc` and `b ∈ desc` with `a + b = target` in
`O(|asc| + |desc|)` steps (Horowitz–Sahni [4]). -/
@[expose] def twoPointerSum (target : ℕ) : List ℕ → List ℕ → Bool
  | [], _ => false
  | a :: as, desc => twoPointerSumCons target a (twoPointerSum target as) desc

/-- Exactness of `twoPointerSum` on strictly increasing `asc` and strictly decreasing `desc`. -/
theorem twoPointerSum_eq_true_iff {target : ℕ} {asc desc : List ℕ}
    (hasc : asc.Pairwise (· < ·)) (hdesc : desc.Pairwise (· > ·)) :
    twoPointerSum target asc desc = true ↔ ∃ a ∈ asc, ∃ b ∈ desc, a + b = target := by
  induction asc generalizing desc with
  | nil => simp [twoPointerSum]
  | cons a as iha =>
    induction desc with
    | nil => simp [twoPointerSum, twoPointerSumCons]
    | cons b bs ihb =>
      change (if a + b == target then true
        else if a + b < target then twoPointerSum target as (b :: bs)
        else twoPointerSum target (a :: as) bs) = true ↔ _
      have ha_rel := (List.pairwise_cons.mp hasc).1
      have has' := (List.pairwise_cons.mp hasc).2
      have hb_rel := (List.pairwise_cons.mp hdesc).1
      have hbs' := (List.pairwise_cons.mp hdesc).2
      split_ifs with heq hlt
      · simp only [beq_iff_eq] at heq
        exact ⟨fun _ ↦ ⟨a, by simp, b, by simp, heq⟩, fun _ ↦ rfl⟩
      · simp only [beq_iff_eq] at heq
        rw [iha has' hdesc]
        constructor
        · rintro ⟨a', ha', b', hb', hsum⟩
          exact ⟨a', List.mem_cons_of_mem a ha', b', hb', hsum⟩
        · rintro ⟨a', ha', b', hb', hsum⟩
          rcases List.mem_cons.mp ha' with rfl | ha''
          · rcases List.mem_cons.mp hb' with rfl | hb''
            · omega
            · have := hb_rel b' hb''
              omega
          · exact ⟨a', ha'', b', hb', hsum⟩
      · simp only [beq_iff_eq] at heq
        rw [ihb hbs']
        constructor
        · rintro ⟨a', ha', b', hb', hsum⟩
          exact ⟨a', ha', b', List.mem_cons_of_mem b hb', hsum⟩
        · rintro ⟨a', ha', b', hb', hsum⟩
          rcases List.mem_cons.mp hb' with rfl | hb''
          · rcases List.mem_cons.mp ha' with rfl | ha''
            · omega
            · have := ha_rel a' ha''
              omega
          · exact ⟨a', ha', b', hb'', hsum⟩

/-- **Horowitz–Sahni Meet-in-the-Middle Decision Correctness** (`arXiv:2401.09221`, §1 [4]):
`twoPointerSum s (sortedSums L) (sortedSums R).reverse = true` if and only if
`IsSubsetSum (L ++ R) s`. -/
theorem twoPointerSum_sortedSums_iff (L R : List ℕ) (s : ℕ) :
    twoPointerSum s (sortedSums L) (sortedSums R).reverse = true ↔ IsSubsetSum (L ++ R) s := by
  have hrev : ((sortedSums R).reverse).Pairwise (· > ·) :=
    List.pairwise_reverse.mpr (pairwise_lt_sortedSums R)
  rw [twoPointerSum_eq_true_iff (pairwise_lt_sortedSums L) hrev, isSubsetSum_append_iff]
  constructor
  · rintro ⟨a, ha, b, hb, hsum⟩
    rw [List.mem_reverse] at hb
    exact ⟨a, b, (mem_sortedSums_iff L a).mp ha, (mem_sortedSums_iff R b).mp hb, hsum⟩
  · rintro ⟨a, b, ha, hb, hsum⟩
    exact ⟨a, (mem_sortedSums_iff L a).mpr ha, b,
      List.mem_reverse.mpr ((mem_sortedSums_iff R b).mpr hb), hsum⟩

/-- Check whether `s` is a subset sum of every split row in `otherHalves`, where each entry stores
`(sortedSums L, (sortedSums R).reverse)`. -/
@[expose] def mitmOtherRowCheck (s : ℕ) (otherHalves : List (List ℕ × List ℕ)) : Bool :=
  otherHalves.all fun p ↦ twoPointerSum s p.1 p.2

/-- Meet-in-the-middle uniqueness checker: verifies that every positive sum `a + b` from
`sL₁ × sR₁` other than `target` fails to be a subset sum of at least one remaining row. -/
@[expose] def mitmUniqueCheck (target : ℕ) (sL₁ sR₁ : List ℕ)
    (otherHalves : List (List ℕ × List ℕ)) : Bool :=
  sL₁.all fun a ↦ sR₁.all fun b ↦
    let s := a + b
    s == 0 || s == target || !mitmOtherRowCheck s otherHalves

/-- **Meet-in-the-Middle Uniqueness Certificate** (`arXiv:2401.09221`, §1 [4]):
for a MISSP grid whose first row `L₁ ++ R₁` has strictly positive entries, if `target` is a common
nonempty subset sum and `mitmUniqueCheck` rejects every other positive sum from `L₁ ++ R₁`, then
`target` is the unique common nonempty subset sum (`IsSingular`). -/
theorem isSingular_of_mitm {L₁ R₁ : List ℕ} {others : List (List ℕ × List ℕ)} {target : ℕ}
    (hpos₁ : ∀ a ∈ L₁ ++ R₁, 0 < a)
    (hcomm : IsCommonSubsetSum ⟨(L₁ ++ R₁) :: others.map (fun p ↦ p.1 ++ p.2)⟩ target)
    (hcheck : mitmUniqueCheck target (sortedSums L₁) (sortedSums R₁)
      (others.map fun p ↦ (sortedSums p.1, (sortedSums p.2).reverse)) = true) :
    IsSingular ⟨(L₁ ++ R₁) :: others.map (fun p ↦ p.1 ++ p.2)⟩ target := by
  refine ⟨hcomm, fun s hs ↦ ?_⟩
  have hs₁ : IsNonemptySubsetSum (L₁ ++ R₁) s := hs.2 (L₁ ++ R₁) (by simp)
  obtain ⟨hs_pos, hs_sub⟩ := (isNonemptySubsetSum_iff_pos_and_isSubsetSum hpos₁).mp hs₁
  obtain ⟨a, b, ha, hb, hab⟩ := isSubsetSum_append_iff.mp hs_sub
  have ha' : a ∈ sortedSums L₁ := (mem_sortedSums_iff L₁ a).mpr ha
  have hb' : b ∈ sortedSums R₁ := (mem_sortedSums_iff R₁ b).mpr hb
  unfold mitmUniqueCheck at hcheck
  have h1 := (List.all_eq_true.mp hcheck) a ha'
  have h2 := (List.all_eq_true.mp h1) b hb'
  simp only [hab, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at h2
  rcases h2 with (h0 | hEq) | hfail
  · omega
  · exact hEq
  · exfalso
    have htrue : mitmOtherRowCheck s
        (others.map fun p ↦ (sortedSums p.1, (sortedSums p.2).reverse)) = true := by
      unfold mitmOtherRowCheck
      rw [List.all_eq_true]
      intro q hq
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      have hsp : IsNonemptySubsetSum (p.1 ++ p.2) s :=
        hs.2 (p.1 ++ p.2) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
      exact (twoPointerSum_sortedSums_iff p.1 p.2 s).mpr (isSubsetSum_of_isNonemptySubsetSum hsp)
    rw [htrue] at hfail
    cases hfail

/-! ### Verified Radix-2 Bucketed Trie Solver for Large Grids -/

/-- Radix-2 trie storing finite sets of natural numbers in sorted leaves (partitioning values by
low-order binary digits), enabling linear-time subset-sum intersection at low recursion depth. -/
inductive NatTrie where
  /-- Leaf holding a strictly increasing list of quotient values. -/
  | leaf (xs : List ℕ)
  /-- Internal node splitting elements into even (`2 * x`) and odd (`2 * x + 1`) branches. -/
  | node (even odd : NatTrie)
  deriving DecidableEq

/-- Semantic membership in a `NatTrie`. -/
def NatTrie.mem : NatTrie → ℕ → Prop
  | .leaf xs, s => s ∈ xs
  | .node e o, s => if s % 2 = 0 then e.mem (s / 2) else o.mem (s / 2)

/-- Uniform depth invariant for a `NatTrie`. -/
def NatTrie.HasDepth : ℕ → NatTrie → Prop
  | 0, .leaf _ => True
  | d + 1, .node e o => HasDepth d e ∧ HasDepth d o
  | _, _ => False

/-- Strict-sortedness invariant on every leaf of a `NatTrie`. -/
def NatTrie.Sorted : NatTrie → Prop
  | .leaf xs => xs.Pairwise (· < ·)
  | .node e o => Sorted e ∧ Sorted o

/-- Empty `NatTrie` of uniform depth `d`. -/
@[expose] def NatTrie.empty : ℕ → NatTrie
  | 0 => .leaf []
  | d + 1 => .node (empty d) (empty d)

/-- Singleton `{0}` `NatTrie` of uniform depth `d`. -/
@[expose] def NatTrie.singletonZero : ℕ → NatTrie
  | 0 => .leaf [0]
  | d + 1 => .node (singletonZero d) (empty d)

/-- Shift every element in `t` by `+ a`, preserving uniform depth and leaf sortedness without
re-bucketing. -/
@[expose] def NatTrie.shift : NatTrie → ℕ → NatTrie
  | .leaf xs, a => .leaf (xs.map (· + a))
  | .node e o, a =>
    if Nat.beq (a % 2) 0 then .node (e.shift (a / 2)) (o.shift (a / 2))
    else .node (o.shift (a / 2 + 1)) (e.shift (a / 2))

/-- Leaf-wise sorted union of two `NatTrie`s of identical depth. -/
@[expose] def NatTrie.union : NatTrie → NatTrie → NatTrie
  | .leaf xs, .leaf ys => .leaf (mergeSorted xs ys)
  | .node e₁ o₁, .node e₂ o₂ => .node (e₁.union e₂) (o₁.union o₂)
  | t, _ => t

/-- Leaf-wise sorted intersection of two `NatTrie`s of identical depth. -/
@[expose] def NatTrie.inter : NatTrie → NatTrie → NatTrie
  | .leaf xs, .leaf ys => .leaf (intersectSorted xs ys)
  | .node e₁ o₁, .node e₂ o₂ => .node (e₁.inter e₂) (o₁.inter o₂)
  | _, _ => .leaf []

/-- Extract all elements represented by a `NatTrie` into a `List ℕ`. -/
@[expose] def NatTrie.toList : NatTrie → List ℕ
  | .leaf xs => xs
  | .node e o => e.toList.map (2 * ·) ++ o.toList.map (fun x ↦ 2 * x + 1)

/-- Build the depth-`d` `NatTrie` of all subset sums of `A` (including `0`). -/
@[expose] def NatTrie.subsetSums (d : ℕ) : List ℕ → NatTrie
  | [] => NatTrie.singletonZero d
  | a :: as =>
    let prev := NatTrie.subsetSums d as
    prev.union (prev.shift a)

/-- Compute the list of all common subset sums (including `0`) of `sets` using depth-`d`
radix-2 trie intersection. -/
@[expose] def NatTrie.commonSubsetSumsList (d : ℕ) : List (List ℕ) → List ℕ
  | [] => []
  | A :: As =>
    (As.foldl (fun acc B ↦ acc.inter (NatTrie.subsetSums d B))
      (NatTrie.subsetSums d A)).toList

private theorem natTrie_empty_hasDepth (d : ℕ) : (NatTrie.empty d).HasDepth d := by
  induction d with
  | zero => trivial
  | succ d ih => exact ⟨ih, ih⟩

private theorem natTrie_empty_sorted (d : ℕ) : (NatTrie.empty d).Sorted := by
  induction d with
  | zero => simp [NatTrie.empty, NatTrie.Sorted]
  | succ d ih => exact ⟨ih, ih⟩

private theorem natTrie_empty_not_mem (d s : ℕ) : ¬ (NatTrie.empty d).mem s := by
  induction d generalizing s with
  | zero => simp [NatTrie.empty, NatTrie.mem]
  | succ d ih =>
    simp only [NatTrie.empty, NatTrie.mem]
    split_ifs <;> exact ih (s / 2)

private theorem natTrie_singletonZero_hasDepth (d : ℕ) : (NatTrie.singletonZero d).HasDepth d := by
  induction d with
  | zero => trivial
  | succ d ih => exact ⟨ih, natTrie_empty_hasDepth d⟩

private theorem natTrie_singletonZero_sorted (d : ℕ) : (NatTrie.singletonZero d).Sorted := by
  induction d with
  | zero => simp [NatTrie.singletonZero, NatTrie.Sorted]
  | succ d ih => exact ⟨ih, natTrie_empty_sorted d⟩

private theorem natTrie_singletonZero_mem_iff (d s : ℕ) :
    (NatTrie.singletonZero d).mem s ↔ s = 0 := by
  induction d generalizing s with
  | zero => simp [NatTrie.singletonZero, NatTrie.mem]
  | succ d ih =>
    simp only [NatTrie.singletonZero, NatTrie.mem]
    split_ifs with h
    · rw [ih (s / 2)]
      omega
    · refine iff_of_false (natTrie_empty_not_mem d (s / 2)) ?_
      omega

private theorem natTrie_shift_hasDepth {d : ℕ} {t : NatTrie} (hd : t.HasDepth d) (a : ℕ) :
    (t.shift a).HasDepth d := by
  induction d generalizing t a with
  | zero =>
    cases t with
    | leaf xs => trivial
    | node _ _ => cases hd
  | succ d ih =>
    cases t with
    | leaf _ => cases hd
    | node e o =>
      simp only [NatTrie.shift]
      split_ifs
      · exact ⟨ih hd.1 _, ih hd.2 _⟩
      · exact ⟨ih hd.2 _, ih hd.1 _⟩

private theorem natTrie_shift_sorted {t : NatTrie} (hs : t.Sorted) (a : ℕ) :
    (t.shift a).Sorted := by
  induction t generalizing a with
  | leaf xs =>
    simp only [NatTrie.shift, NatTrie.Sorted]
    exact List.pairwise_map.mpr (hs.imp fun h ↦ by omega)
  | node e o ihe iho =>
    simp only [NatTrie.shift]
    split_ifs
    · exact ⟨ihe hs.1 _, iho hs.2 _⟩
    · exact ⟨iho hs.2 _, ihe hs.1 _⟩

private theorem natTrie_shift_mem_iff (t : NatTrie) (a s : ℕ) :
    (t.shift a).mem s ↔ ∃ u, t.mem u ∧ u + a = s := by
  induction t generalizing a s with
  | leaf xs =>
    simp only [NatTrie.shift, NatTrie.mem, List.mem_map]
  | node e o ihe iho =>
    simp only [NatTrie.shift]
    by_cases ha : a % 2 = 0
    · have ha' : Nat.beq (a % 2) 0 = true := by simp [ha]
      simp only [ha', ↓reduceIte, NatTrie.mem]
      split_ifs with hs
      · rw [ihe]
        constructor
        · rintro ⟨v, hv, hsum⟩
          exact ⟨2 * v, by simp [hv], by omega⟩
        · rintro ⟨u, hu, hsum⟩
          have hu0 : u % 2 = 0 := by omega
          simp only [hu0, ↓reduceIte] at hu
          exact ⟨u / 2, hu, by omega⟩
      · rw [iho]
        constructor
        · rintro ⟨v, hv, hsum⟩
          exact ⟨2 * v + 1, by
            have h2 : (2 * v + 1) / 2 = v := by omega
            simp [h2, hv], by omega⟩
        · rintro ⟨u, hu, hsum⟩
          have hu1 : u % 2 ≠ 0 := by omega
          simp only [hu1, ↓reduceIte] at hu
          exact ⟨u / 2, hu, by omega⟩
    · have ha' : Nat.beq (a % 2) 0 = false :=
        Bool.eq_false_iff.mpr (by simpa [Nat.beq_eq] using ha)
      simp only [ha', Bool.false_eq_true, ↓reduceIte, NatTrie.mem]
      split_ifs with hs
      · rw [iho]
        constructor
        · rintro ⟨v, hv, hsum⟩
          exact ⟨2 * v + 1, by
            have h2 : (2 * v + 1) / 2 = v := by omega
            simp [h2, hv], by omega⟩
        · rintro ⟨u, hu, hsum⟩
          have hu1 : u % 2 ≠ 0 := by omega
          simp only [hu1, ↓reduceIte] at hu
          exact ⟨u / 2, hu, by omega⟩
      · rw [ihe]
        constructor
        · rintro ⟨v, hv, hsum⟩
          exact ⟨2 * v, by simp [hv], by omega⟩
        · rintro ⟨u, hu, hsum⟩
          have hu0 : u % 2 = 0 := by omega
          simp only [hu0, ↓reduceIte] at hu
          exact ⟨u / 2, hu, by omega⟩

private theorem natTrie_union_hasDepth {d : ℕ} {t₁ t₂ : NatTrie}
    (h₁ : t₁.HasDepth d) (h₂ : t₂.HasDepth d) : (t₁.union t₂).HasDepth d := by
  induction d generalizing t₁ t₂ with
  | zero =>
    cases t₁ <;> cases t₂ <;> first | exact False.elim h₁ | exact False.elim h₂ | trivial
  | succ d ih =>
    cases t₁ <;> cases t₂ <;>
      first | exact False.elim h₁ | exact False.elim h₂ | exact ⟨ih h₁.1 h₂.1, ih h₁.2 h₂.2⟩

private theorem natTrie_union_sorted {d : ℕ} {t₁ t₂ : NatTrie}
    (hd₁ : t₁.HasDepth d) (hd₂ : t₂.HasDepth d) (hs₁ : t₁.Sorted) (hs₂ : t₂.Sorted) :
    (t₁.union t₂).Sorted := by
  induction d generalizing t₁ t₂ with
  | zero =>
    cases t₁ <;> cases t₂ <;>
      first | exact False.elim hd₁ | exact False.elim hd₂ | exact pairwise_lt_mergeSorted hs₁ hs₂
  | succ d ih =>
    cases t₁ <;> cases t₂ <;> first | exact False.elim hd₁ | exact False.elim hd₂ |
      exact ⟨ih hd₁.1 hd₂.1 hs₁.1 hs₂.1, ih hd₁.2 hd₂.2 hs₁.2 hs₂.2⟩

private theorem natTrie_union_mem_iff {d : ℕ} {t₁ t₂ : NatTrie}
    (hd₁ : t₁.HasDepth d) (hd₂ : t₂.HasDepth d) (s : ℕ) :
    (t₁.union t₂).mem s ↔ t₁.mem s ∨ t₂.mem s := by
  induction d generalizing t₁ t₂ s with
  | zero =>
    cases t₁ <;> cases t₂ <;> first | exact False.elim hd₁ | exact False.elim hd₂ |
      exact mem_mergeSorted_iff _ _ s
  | succ d ih =>
    cases t₁ <;> cases t₂ <;> first | exact False.elim hd₁ | exact False.elim hd₂ |
      · simp only [NatTrie.union, NatTrie.mem]
        split_ifs
        · exact ih hd₁.1 hd₂.1 (s / 2)
        · exact ih hd₁.2 hd₂.2 (s / 2)

private theorem natTrie_inter_hasDepth {d : ℕ} {t₁ t₂ : NatTrie}
    (h₁ : t₁.HasDepth d) (h₂ : t₂.HasDepth d) : (t₁.inter t₂).HasDepth d := by
  induction d generalizing t₁ t₂ with
  | zero =>
    cases t₁ <;> cases t₂ <;> first | exact False.elim h₁ | exact False.elim h₂ | trivial
  | succ d ih =>
    cases t₁ <;> cases t₂ <;>
      first | exact False.elim h₁ | exact False.elim h₂ | exact ⟨ih h₁.1 h₂.1, ih h₁.2 h₂.2⟩

private theorem natTrie_inter_sorted {d : ℕ} {t₁ t₂ : NatTrie}
    (hd₁ : t₁.HasDepth d) (hd₂ : t₂.HasDepth d) (hs₁ : t₁.Sorted) (hs₂ : t₂.Sorted) :
    (t₁.inter t₂).Sorted := by
  induction d generalizing t₁ t₂ with
  | zero =>
    cases t₁ <;> cases t₂ <;> first | exact False.elim hd₁ | exact False.elim hd₂ |
      exact pairwise_lt_intersectSorted hs₁ hs₂
  | succ d ih =>
    cases t₁ <;> cases t₂ <;> first | exact False.elim hd₁ | exact False.elim hd₂ |
      exact ⟨ih hd₁.1 hd₂.1 hs₁.1 hs₂.1, ih hd₁.2 hd₂.2 hs₁.2 hs₂.2⟩

private theorem natTrie_inter_mem_iff {d : ℕ} {t₁ t₂ : NatTrie}
    (hd₁ : t₁.HasDepth d) (hd₂ : t₂.HasDepth d) (hs₁ : t₁.Sorted) (hs₂ : t₂.Sorted) (s : ℕ) :
    (t₁.inter t₂).mem s ↔ t₁.mem s ∧ t₂.mem s := by
  induction d generalizing t₁ t₂ s with
  | zero =>
    cases t₁ <;> cases t₂ <;> first | exact False.elim hd₁ | exact False.elim hd₂ |
      exact mem_intersectSorted_iff hs₁ hs₂ s
  | succ d ih =>
    cases t₁ <;> cases t₂ <;> first | exact False.elim hd₁ | exact False.elim hd₂ |
      · simp only [NatTrie.inter, NatTrie.mem]
        split_ifs
        · exact ih hd₁.1 hd₂.1 hs₁.1 hs₂.1 (s / 2)
        · exact ih hd₁.2 hd₂.2 hs₁.2 hs₂.2 (s / 2)

private theorem natTrie_subsetSums_hasDepth (d : ℕ) (A : List ℕ) :
    (NatTrie.subsetSums d A).HasDepth d := by
  induction A with
  | nil => exact natTrie_singletonZero_hasDepth d
  | cons a as ih => exact natTrie_union_hasDepth ih (natTrie_shift_hasDepth ih a)

private theorem natTrie_subsetSums_sorted (d : ℕ) (A : List ℕ) :
    (NatTrie.subsetSums d A).Sorted := by
  induction A with
  | nil => exact natTrie_singletonZero_sorted d
  | cons a as ih =>
    exact natTrie_union_sorted (natTrie_subsetSums_hasDepth d as)
      (natTrie_shift_hasDepth (natTrie_subsetSums_hasDepth d as) a) ih (natTrie_shift_sorted ih a)

private theorem natTrie_subsetSums_mem_iff (d : ℕ) (A : List ℕ) (s : ℕ) :
    (NatTrie.subsetSums d A).mem s ↔ IsSubsetSum A s := by
  induction A generalizing s with
  | nil =>
    rw [NatTrie.subsetSums, natTrie_singletonZero_mem_iff, isSubsetSum_nil_iff]
  | cons a as ih =>
    simp only [NatTrie.subsetSums]
    rw [natTrie_union_mem_iff (natTrie_subsetSums_hasDepth d as)
      (natTrie_shift_hasDepth (natTrie_subsetSums_hasDepth d as) a),
      natTrie_shift_mem_iff, isSubsetSum_cons_iff]
    simp only [ih]

private theorem natTrie_mem_toList_iff (t : NatTrie) (s : ℕ) : s ∈ t.toList ↔ t.mem s := by
  induction t generalizing s with
  | leaf xs => rfl
  | node e o ihe iho =>
    simp only [NatTrie.toList, List.mem_append, List.mem_map, ihe, iho, NatTrie.mem]
    split_ifs with hs
    · constructor
      · rintro (⟨x, hx, rfl⟩ | ⟨x, -, hEq⟩)
        · simpa using hx
        · omega
      · intro h
        exact Or.inl ⟨s / 2, h, by omega⟩
    · constructor
      · rintro (⟨x, -, hEq⟩ | ⟨x, hx, rfl⟩)
        · omega
        · have hdiv : (2 * x + 1) / 2 = x := by omega
          simpa [hdiv] using hx
      · intro h
        exact Or.inr ⟨s / 2, h, by omega⟩

private theorem natTrie_foldl_inter_mem_iff (d s : ℕ) (As : List (List ℕ)) (acc : NatTrie)
    (hd : acc.HasDepth d) (hs : acc.Sorted) :
    (As.foldl (fun acc B ↦ acc.inter (NatTrie.subsetSums d B)) acc).mem s ↔
      acc.mem s ∧ ∀ B ∈ As, IsSubsetSum B s := by
  induction As generalizing acc with
  | nil => simp
  | cons B Bs ih =>
    simp only [List.foldl_cons]
    have hdB := natTrie_subsetSums_hasDepth d B
    have hsB := natTrie_subsetSums_sorted d B
    rw [ih _ (natTrie_inter_hasDepth hd hdB) (natTrie_inter_sorted hd hdB hs hsB),
      natTrie_inter_mem_iff hd hdB hs hsB, natTrie_subsetSums_mem_iff]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

/-- Soundness and completeness of `NatTrie.commonSubsetSumsList`: `s` appears in the output if
and only if `s` is a subset sum (possibly empty) of every row in `A :: As`. -/
theorem mem_natTrie_commonSubsetSumsList_iff (d : ℕ) (A : List ℕ) (As : List (List ℕ)) (s : ℕ) :
    s ∈ NatTrie.commonSubsetSumsList d (A :: As) ↔ ∀ B ∈ A :: As, IsSubsetSum B s := by
  simp only [NatTrie.commonSubsetSumsList, natTrie_mem_toList_iff]
  rw [natTrie_foldl_inter_mem_iff d s As _ (natTrie_subsetSums_hasDepth d A)
    (natTrie_subsetSums_sorted d A), natTrie_subsetSums_mem_iff]
  simp only [List.mem_cons, forall_eq_or_imp]

/-- **Radix-2 Trie Uniqueness Certificate**: for any grid `A :: As` whose first row `A` has
strictly positive entries, if `target` is a common nonempty subset sum and every entry of
`NatTrie.commonSubsetSumsList d (A :: As)` is `0` or `target`, then `IsSingular ⟨A :: As⟩ target`.
-/
theorem isSingular_of_natTrie (d : ℕ) {A : List ℕ} {As : List (List ℕ)} {target : ℕ}
    (hpos : ∀ a ∈ A, 0 < a) (hcomm : IsCommonSubsetSum ⟨A :: As⟩ target)
    (hlist : (NatTrie.commonSubsetSumsList d (A :: As)).all
      (fun s ↦ Nat.beq s 0 || Nat.beq s target) = true) :
    IsSingular ⟨A :: As⟩ target := by
  refine ⟨hcomm, fun s hs ↦ ?_⟩
  have hsA : IsNonemptySubsetSum A s := hs.2 A (by simp)
  have hspos : 0 < s := ((isNonemptySubsetSum_iff_pos_and_isSubsetSum hpos).mp hsA).1
  have hmem : s ∈ NatTrie.commonSubsetSumsList d (A :: As) :=
    (mem_natTrie_commonSubsetSumsList_iff d A As s).mpr fun B hB ↦
      isSubsetSum_of_isNonemptySubsetSum (hs.2 B hB)
  have hcond := (List.all_eq_true.mp hlist) s hmem
  simp only [Bool.or_eq_true, Nat.beq_eq] at hcond
  rcases hcond with h0 | hEq
  · omega
  · exact hEq

end Papers.arxiv_2401_09221
