module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Bender, Aum Desai, Jialin He, Oliver
   Thompson, Pramithas Upreti, "Dynamic Pricing Algorithms for Online Set Cover",
   arXiv:2409.15094, https://arxiv.org/abs/2409.15094. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Dynamic Pricing Algorithms for Online Set Cover

This module formalizes the foundational objects from Sections 1.1, 1.3, and 3 of
*Dynamic Pricing Algorithms for Online Set Cover* (`arXiv:2409.15094`):

* Online Set Cover (OSC) instances (`OSCInstance`), covering sets, element frequencies,
  instance frequency `f = max_η |𝒮_η|`, feasible covers, and offline optimal cost `optCost`.
* Deterministic online algorithms (`OnlineAlgorithm`), their execution on request sequences,
  and competitive ratio bounds (`IsCompetitive`).
* Assignment schemes (`AssignmentScheme`), preference graphs (`preferenceGraph`, represented as a
  Mathlib `Digraph`), and monotonicity (`AssignmentScheme.IsMonotone`, `OnlineAlgorithm.IsMonotone`,
  via Cslib's `Relation.Acyclic`).
* Dynamic pricing algorithms (`DynamicPricingAlgorithm`), greedy client execution, mimicking
  (`Mimics`, `DynamicPricingAlgorithm.MimicsAlg`), and priceability (`OnlineAlgorithm.IsPriceable`).
-/

public section

namespace Papers.arxiv_2409_15094

universe u v

/-- An instance of the Online Set Cover (OSC) problem: a universe `X`, a finite family of sets
indexed by `ι` with nonnegative real costs `cost`, such that every element of `X` is covered by at
least one set in the family. -/
@[ext]
structure OSCInstance (X : Type u) (ι : Type v) [Fintype ι] where
  /-- The family of subsets of the universe `X`. -/
  sets : ι → Set X
  /-- The nonnegative cost `c_S` of purchasing each set `S`. -/
  cost : ι → ℝ
  /-- Every set has nonnegative cost. -/
  cost_nonneg : ∀ i : ι, 0 ≤ cost i
  /-- Every element in the universe can be covered by at least one set. -/
  coverable : ∀ η : X, ∃ i : ι, η ∈ sets i

namespace OSCInstance

variable {X : Type u} {ι : Type v} [Fintype ι] (I : OSCInstance X ι)

/-- The set of indices of sets in `I` that cover element `η`, denoted `𝒮_η` in Section 1.1. -/
def coveringSets (η : X) : Set ι :=
  {i : ι | η ∈ I.sets i}

/-- Membership characterization for `coveringSets`. -/
@[simp]
theorem mem_coveringSets_iff (η : X) (i : ι) :
    i ∈ I.coveringSets η ↔ η ∈ I.sets i := by
  rfl

/-- Every element has a nonempty collection of covering sets. -/
theorem coveringSets_nonempty (η : X) : (I.coveringSets η).Nonempty :=
  I.coverable η

/-- The number of sets in `I` covering a given element `η`, i.e., `|𝒮_η|`. -/
noncomputable def elemFrequency (η : X) : ℕ :=
  Nat.card {i : ι // η ∈ I.sets i}

/-- Characterization of `elemFrequency` as the cardinality of the filtered covering finset. -/
theorem elemFrequency_eq_card_filter (η : X) [DecidablePred (fun i : ι ↦ η ∈ I.sets i)] :
    I.elemFrequency η = (Finset.univ.filter (fun i : ι ↦ η ∈ I.sets i)).card := by
  rw [elemFrequency, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Each element's frequency is bounded above by the total number of sets. -/
theorem elemFrequency_le_card (η : X) : I.elemFrequency η ≤ Fintype.card ι := by
  classical
  rw [elemFrequency, Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_le _

/-- Each element's frequency is at least `1` by coverability. -/
theorem one_le_elemFrequency (η : X) : 1 ≤ I.elemFrequency η := by
  classical
  rw [elemFrequency, Nat.card_eq_fintype_card]
  obtain ⟨i, hi⟩ := I.coverable η
  have : Nonempty {j : ι // η ∈ I.sets j} := ⟨⟨i, hi⟩⟩
  exact Fintype.card_pos

/-- The frequency parameter `f = max_{η ∈ X} |𝒮_η|` of an OSC instance (Section 1.3).
Defined via `sSup` over `ℕ`; since `elemFrequency η ≤ Fintype.card ι`, the range is always
bounded above, and equals the maximum over all elements whenever `X` is nonempty. -/
noncomputable def frequency : ℕ :=
  sSup (Set.range I.elemFrequency)

/-- Every element's frequency is at most the instance frequency. -/
theorem elemFrequency_le_frequency (η : X) : I.elemFrequency η ≤ I.frequency := by
  apply le_csSup
  · refine ⟨Fintype.card ι, ?_⟩
    rintro _ ⟨η', rfl⟩
    exact I.elemFrequency_le_card η'
  · exact Set.mem_range_self η

/-- Upper bound criterion for the instance frequency. -/
theorem frequency_le_iff {k : ℕ} :
    I.frequency ≤ k ↔ ∀ η : X, I.elemFrequency η ≤ k := by
  constructor
  · intro h η
    exact (I.elemFrequency_le_frequency η).trans h
  · intro h
    by_cases hX : Nonempty X
    · exact csSup_le (Set.range_nonempty I.elemFrequency) (by rintro _ ⟨η, rfl⟩; exact h η)
    · have hemp : Set.range I.elemFrequency = ∅ := by
        ext n
        simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
        intro η
        exact (hX ⟨η⟩).elim
      rw [frequency, hemp, csSup_empty]
      exact Nat.zero_le k

/-- Whenever the universe is nonempty, some element attains the instance frequency. -/
theorem exists_elemFrequency_eq_frequency [Nonempty X] :
    ∃ η : X, I.elemFrequency η = I.frequency := by
  have hne : (Set.range I.elemFrequency).Nonempty := Set.range_nonempty I.elemFrequency
  have hbdd : BddAbove (Set.range I.elemFrequency) := by
    refine ⟨Fintype.card ι, ?_⟩
    rintro _ ⟨η, rfl⟩
    exact I.elemFrequency_le_card η
  exact Nat.sSup_mem hne hbdd

/-- The instance frequency is at least `1` whenever the universe is nonempty. -/
theorem one_le_frequency [Nonempty X] : 1 ≤ I.frequency := by
  obtain ⟨η⟩ := ‹Nonempty X›
  exact (I.one_le_elemFrequency η).trans (I.elemFrequency_le_frequency η)

/-- The maximum cost `C_max = max_{S ∈ 𝒮} c_S` over all sets in `I` (0 if `ι` is empty). -/
noncomputable def maxCost : ℝ :=
  if h : (Finset.univ : Finset ι).Nonempty then
    Finset.univ.sup' h I.cost
  else
    0

/-- `maxCost` is nonnegative. -/
theorem maxCost_nonneg : 0 ≤ I.maxCost := by
  unfold maxCost
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact (I.cost_nonneg i).trans (Finset.le_sup' I.cost hi)
  · exact le_rfl

/-- Every set's cost is bounded above by `maxCost`. -/
theorem cost_le_maxCost (i : ι) : I.cost i ≤ I.maxCost := by
  unfold maxCost
  have hne : (Finset.univ : Finset ι).Nonempty := ⟨i, Finset.mem_univ i⟩
  rw [dite_eq_left hne]
  exact Finset.le_sup' I.cost (Finset.mem_univ i)

/-- The total cost of a finite collection `C` of sets. -/
def coverCost (C : Finset ι) : ℝ :=
  ∑ i ∈ C, I.cost i

/-- Sum formula for `coverCost`. -/
theorem coverCost_eq_sum (C : Finset ι) : I.coverCost C = ∑ i ∈ C, I.cost i := by
  rfl

/-- `coverCost` of the empty collection is zero. -/
@[simp]
theorem coverCost_empty : I.coverCost ∅ = 0 := by
  simp [coverCost]

/-- `coverCost` is nonnegative for every collection of sets. -/
theorem coverCost_nonneg (C : Finset ι) : 0 ≤ I.coverCost C :=
  Finset.sum_nonneg (fun i _ ↦ I.cost_nonneg i)

/-- `coverCost` is monotone under subset inclusion. -/
@[gcongr]
theorem coverCost_mono {C₁ C₂ : Finset ι} (h : C₁ ⊆ C₂) :
    I.coverCost C₁ ≤ I.coverCost C₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ ↦ I.cost_nonneg i)

/-- `coverCost` of a singleton collection. -/
@[simp]
theorem coverCost_singleton (i : ι) : I.coverCost {i} = I.cost i := by
  simp [coverCost]

/-- A finite collection of sets `C` is a valid cover of a request sequence `reqs` if every
requested element belongs to at least one set in `C`. -/
def IsCover (reqs : List X) (C : Finset ι) : Prop :=
  ∀ η ∈ reqs, ∃ i ∈ C, η ∈ I.sets i

/-- Characterization of `IsCover`. -/
theorem isCover_iff (reqs : List X) (C : Finset ι) :
    I.IsCover reqs C ↔ ∀ η ∈ reqs, ∃ i ∈ C, η ∈ I.sets i := by
  rfl

/-- The full collection `Finset.univ` always covers any request sequence. -/
theorem isCover_univ (reqs : List X) : I.IsCover reqs Finset.univ := by
  intro η _
  obtain ⟨i, hi⟩ := I.coverable η
  exact ⟨i, Finset.mem_univ i, hi⟩

/-- The empty collection covers the empty request sequence. -/
theorem isCover_nil (C : Finset ι) : I.IsCover [] C := by
  intro η hη
  simp at hη

/-- The nonempty finset of all feasible covers of `reqs`. -/
private noncomputable def feasibleCovers (reqs : List X) : Finset (Finset ι) := by
  classical
  exact Finset.univ.filter (fun C : Finset ι ↦ I.IsCover reqs C)

private theorem feasibleCovers_nonempty (reqs : List X) :
    (I.feasibleCovers reqs).Nonempty := by
  classical
  refine ⟨Finset.univ, ?_⟩
  simp [feasibleCovers, I.isCover_univ reqs]

/-- The offline optimal cost `Opt[reqs]` of covering all elements in `reqs`. -/
noncomputable def optCost (reqs : List X) : ℝ :=
  (I.feasibleCovers reqs).inf' (I.feasibleCovers_nonempty reqs) I.coverCost

/-- `optCost` is bounded above by the cost of any feasible cover. -/
theorem optCost_le_coverCost {reqs : List X} {C : Finset ι} (hC : I.IsCover reqs C) :
    I.optCost reqs ≤ I.coverCost C := by
  classical
  apply Finset.inf'_le I.coverCost
  simp [feasibleCovers, hC]

/-- There exists a feasible cover attaining `optCost`. -/
theorem exists_isCover_optCost (reqs : List X) :
    ∃ C : Finset ι, I.IsCover reqs C ∧ I.coverCost C = I.optCost reqs := by
  classical
  obtain ⟨C, hCmem, hCeq⟩ :=
    Finset.exists_mem_eq_inf' (I.feasibleCovers_nonempty reqs) I.coverCost
  refine ⟨C, ?_, hCeq.symm⟩
  simpa [feasibleCovers] using hCmem

/-- `optCost` is nonnegative. -/
theorem optCost_nonneg (reqs : List X) : 0 ≤ I.optCost reqs := by
  obtain ⟨C, _, hC⟩ := I.exists_isCover_optCost reqs
  rw [← hC]
  exact I.coverCost_nonneg C

/-- Lower bound characterization for `optCost`. -/
theorem le_optCost_iff {reqs : List X} {r : ℝ} :
    r ≤ I.optCost reqs ↔ ∀ C : Finset ι, I.IsCover reqs C → r ≤ I.coverCost C := by
  constructor
  · intro hr C hC
    exact hr.trans (I.optCost_le_coverCost hC)
  · intro h
    obtain ⟨C, hC, hEq⟩ := I.exists_isCover_optCost reqs
    rw [← hEq]
    exact h C hC

/-- Upper bound characterization for `optCost`. -/
theorem optCost_le_iff {reqs : List X} {r : ℝ} :
    I.optCost reqs ≤ r ↔ ∃ C : Finset ι, I.IsCover reqs C ∧ I.coverCost C ≤ r := by
  constructor
  · intro hr
    obtain ⟨C, hC, hEq⟩ := I.exists_isCover_optCost reqs
    exact ⟨C, hC, hEq.le.trans hr⟩
  · rintro ⟨C, hC, hle⟩
    exact (I.optCost_le_coverCost hC).trans hle

/-- Whether an element `η` is covered by a collection `P` of purchased sets. -/
def CoveredBy (P : Finset ι) (η : X) : Prop :=
  ∃ i ∈ P, η ∈ I.sets i

/-- Membership characterization for `CoveredBy`. -/
theorem coveredBy_iff (P : Finset ι) (η : X) :
    I.CoveredBy P η ↔ ∃ i ∈ P, η ∈ I.sets i := by
  rfl

/-- An element covered by a smaller set collection remains covered by a larger one. -/
theorem CoveredBy.mono {P₁ P₂ : Finset ι} (h : P₁ ⊆ P₂) {η : X} (hη : I.CoveredBy P₁ η) :
    I.CoveredBy P₂ η := by
  obtain ⟨i, hi, hmem⟩ := hη
  exact ⟨i, h hi, hmem⟩

end OSCInstance

/-- An assignment scheme `𝒜` on a subset `active ⊆ X` of elements (typically the currently
uncovered elements prior to the next request, or the full universe `Set.univ`), mapping each
element `η ∈ active` to the set `𝒜(η) ∈ 𝒮_η` that would be purchased to cover `η` (Section 3). -/
@[ext]
structure AssignmentScheme {X : Type u} {ι : Type v} [Fintype ι]
    (I : OSCInstance X ι) (active : Set X) where
  /-- The set assigned to each element. -/
  assign : X → ι
  /-- Every active element is covered by its assigned set. -/
  assign_mem : ∀ η ∈ active, η ∈ I.sets (assign η)

/-- **Preference Graph** (Section 3, Definition 1): given an assignment scheme `𝒜` on `active`,
the directed graph on vertex set `ι` with an edge `S → T` whenever `S ≠ T` and there exists
`η ∈ active` with `η ∈ S ∩ T` and `𝒜(η) = T`. -/
def preferenceGraph {X : Type u} {ι : Type v} [Fintype ι]
    {I : OSCInstance X ι} {active : Set X} (A : AssignmentScheme I active) : Digraph ι where
  Adj S T := S ≠ T ∧ ∃ η ∈ active, η ∈ I.sets S ∧ η ∈ I.sets T ∧ A.assign η = T

/-- Adjacency characterization for `preferenceGraph`. -/
theorem preferenceGraph_adj_iff {X : Type u} {ι : Type v} [Fintype ι]
    {I : OSCInstance X ι} {active : Set X} (A : AssignmentScheme I active) (S T : ι) :
    (preferenceGraph A).Adj S T ↔
      S ≠ T ∧ ∃ η ∈ active, η ∈ I.sets S ∧ η ∈ I.sets T ∧ A.assign η = T := by
  rfl

/-- **Monotone Assignment Scheme** (Section 3, Definition 2): an assignment scheme is monotone if
its preference graph is acyclic (`Relation.Acyclic`, i.e., its transitive closure is irreflexive,
equivalently it contains no directed cycles). -/
def AssignmentScheme.IsMonotone {X : Type u} {ι : Type v} [Fintype ι]
    {I : OSCInstance X ι} {active : Set X} (A : AssignmentScheme I active) : Prop :=
  Relation.Acyclic (preferenceGraph A).Adj

/-- Characterization of `AssignmentScheme.IsMonotone`. -/
theorem AssignmentScheme.isMonotone_iff {X : Type u} {ι : Type v} [Fintype ι]
    {I : OSCInstance X ι} {active : Set X} (A : AssignmentScheme I active) :
    A.IsMonotone ↔ Relation.Acyclic (preferenceGraph A).Adj := by
  rfl

/-- A real-valued pricing function `π : ι → ℝ` **mimics** (unambiguously induces) an assignment
scheme `A` on `active` if for every active element `η`, `A.assign η` is the strict unique
minimizer of `π` over all sets covering `η`. Thus every greedy client responding to `π` must
select `A.assign η`. -/
def Mimics {X : Type u} {ι : Type v} [Fintype ι]
    {I : OSCInstance X ι} {active : Set X} (π : ι → ℝ) (A : AssignmentScheme I active) : Prop :=
  ∀ η ∈ active, ∀ i : ι, η ∈ I.sets i → i ≠ A.assign η → π (A.assign η) < π i

/-- Characterization of `Mimics`. -/
theorem mimics_iff {X : Type u} {ι : Type v} [Fintype ι]
    {I : OSCInstance X ι} {active : Set X} (π : ι → ℝ) (A : AssignmentScheme I active) :
    Mimics π A ↔ ∀ η ∈ active, ∀ i : ι, η ∈ I.sets i → i ≠ A.assign η → π (A.assign η) < π i := by
  rfl

/-- A deterministic online algorithm for an OSC instance `I` (Section 1.1).
Given the history `hist` of previously requested elements and a newly arriving element `η`,
`choose hist η` specifies the covering set that the algorithm purchases if `η` is currently
uncovered. -/
@[ext]
structure OnlineAlgorithm {X : Type u} {ι : Type v} [Fintype ι] (I : OSCInstance X ι) where
  /-- The covering set selected for an arriving element `η` given past request history `hist`. -/
  choose : List X → X → ι
  /-- The chosen set always covers `η`. -/
  choose_mem : ∀ (hist : List X) (η : X), η ∈ I.sets (choose hist η)

namespace OnlineAlgorithm

variable {X : Type u} {ι : Type v} [Fintype ι] {I : OSCInstance X ι}

/-- Single-step purchase update when `η` arrives after history `hist` with purchased sets
`purchased`. -/
private noncomputable def stepPurchased (alg : OnlineAlgorithm I) (hist : List X)
    (purchased : Finset ι) (η : X) : Finset ι := by
  classical
  exact if I.CoveredBy purchased η then purchased else insert (alg.choose hist η) purchased

/-- Execute `alg` starting from past history `hist` and already-purchased sets `purchased` over
a remaining request sequence `rest`, returning the final set of purchased sets. -/
noncomputable def runPurchasedFrom (alg : OnlineAlgorithm I) (hist : List X)
    (purchased : Finset ι) : List X → Finset ι
  | [] => purchased
  | η :: rest =>
      alg.runPurchasedFrom (hist ++ [η]) (alg.stepPurchased hist purchased η) rest

variable (alg : OnlineAlgorithm I)

/-- The set of sets purchased by `alg` on request sequence `reqs`. -/
noncomputable def runPurchased (reqs : List X) : Finset ι :=
  alg.runPurchasedFrom [] ∅ reqs

/-- `runPurchasedFrom` on an empty remaining sequence returns the current purchased sets. -/
@[simp]
theorem runPurchasedFrom_nil (hist : List X) (purchased : Finset ι) :
    alg.runPurchasedFrom hist purchased [] = purchased := by
  rfl

/-- `runPurchased` on the empty request sequence purchases no sets. -/
@[simp]
theorem runPurchased_nil : alg.runPurchased [] = ∅ := by
  rfl

/-- `runPurchasedFrom` never drops previously purchased sets. -/
theorem subset_runPurchasedFrom (hist : List X) (purchased : Finset ι) (rest : List X) :
    purchased ⊆ alg.runPurchasedFrom hist purchased rest := by
  induction rest generalizing hist purchased with
  | nil => exact Finset.Subset.rfl
  | cons η rest ih =>
    have hstep : purchased ⊆ alg.stepPurchased hist purchased η := by
      classical
      unfold stepPurchased
      split_ifs
      · exact Finset.Subset.rfl
      · exact Finset.subset_insert _ _
    exact hstep.trans (ih _ _)

/-- Appending request sequences composes `runPurchasedFrom`. -/
theorem runPurchasedFrom_append (hist : List X) (purchased : Finset ι) (r₁ r₂ : List X) :
    alg.runPurchasedFrom hist purchased (r₁ ++ r₂) =
      alg.runPurchasedFrom (hist ++ r₁) (alg.runPurchasedFrom hist purchased r₁) r₂ := by
  induction r₁ generalizing hist purchased with
  | nil => simp [runPurchasedFrom]
  | cons η r₁ ih =>
    simp only [List.cons_append, runPurchasedFrom]
    rw [ih]
    simp [List.append_assoc]

/-- Stepping `runPurchased` by a covered element leaves purchased sets unchanged. -/
theorem runPurchased_append_singleton_of_covered (hist : List X) (η : X)
    (hcov : I.CoveredBy (alg.runPurchased hist) η) :
    alg.runPurchased (hist ++ [η]) = alg.runPurchased hist := by
  classical
  unfold runPurchased
  rw [alg.runPurchasedFrom_append]
  change alg.stepPurchased hist (alg.runPurchased hist) η = alg.runPurchased hist
  unfold stepPurchased
  simp [hcov]

/-- Stepping `runPurchased` by an uncovered element inserts `alg.choose hist η`. -/
theorem runPurchased_append_singleton_of_not_covered [DecidableEq ι] (hist : List X) (η : X)
    (hcov : ¬ I.CoveredBy (alg.runPurchased hist) η) :
    alg.runPurchased (hist ++ [η]) = insert (alg.choose hist η) (alg.runPurchased hist) := by
  unfold runPurchased
  rw [alg.runPurchasedFrom_append]
  change alg.stepPurchased hist (alg.runPurchased hist) η =
    insert (alg.choose hist η) (alg.runPurchased hist)
  unfold stepPurchased
  ext i
  classical
  simp [hcov]

/-- Membership characterization for stepping `runPurchased` by a single request `η`. -/
theorem mem_runPurchased_append_singleton_iff (hist : List X) (η : X) (i : ι) :
    i ∈ alg.runPurchased (hist ++ [η]) ↔
      i ∈ alg.runPurchased hist ∨
        (¬ I.CoveredBy (alg.runPurchased hist) η ∧ i = alg.choose hist η) := by
  classical
  by_cases hcov : I.CoveredBy (alg.runPurchased hist) η
  · rw [alg.runPurchased_append_singleton_of_covered hist η hcov]
    simp [hcov]
  · rw [alg.runPurchased_append_singleton_of_not_covered hist η hcov, Finset.mem_insert]
    tauto

/-- `runPurchased` is monotone under taking prefixes of the request sequence. -/
theorem runPurchased_prefix_subset (r₁ r₂ : List X) :
    alg.runPurchased r₁ ⊆ alg.runPurchased (r₁ ++ r₂) := by
  unfold runPurchased
  rw [alg.runPurchasedFrom_append]
  exact alg.subset_runPurchasedFrom _ _ _

/-- `runPurchased` always produces a valid cover of `reqs`. -/
theorem isCover_runPurchased (reqs : List X) : I.IsCover reqs (alg.runPurchased reqs) := by
  induction reqs using List.reverseRecOn with
  | nil => exact I.isCover_nil _
  | append_singleton hist η ih =>
    intro x hx
    rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · obtain ⟨i, hi, hmem⟩ := ih x hx
      exact ⟨i, alg.runPurchased_prefix_subset hist [η] hi, hmem⟩
    · by_cases hcov : I.CoveredBy (alg.runPurchased hist) x
      · rw [alg.runPurchased_append_singleton_of_covered hist x hcov]
        exact hcov
      · refine ⟨alg.choose hist x, ?_, alg.choose_mem hist x⟩
        rw [alg.mem_runPurchased_append_singleton_iff]
        exact Or.inr ⟨hcov, rfl⟩

/-- The total cost incurred by `alg` on request sequence `reqs`. -/
noncomputable def algCost (reqs : List X) : ℝ :=
  I.coverCost (alg.runPurchased reqs)

/-- Formula for `algCost` in terms of `coverCost` and `runPurchased`. -/
theorem algCost_eq_coverCost (reqs : List X) :
    alg.algCost reqs = I.coverCost (alg.runPurchased reqs) := by
  rfl

/-- `algCost` is nonnegative. -/
theorem algCost_nonneg (reqs : List X) : 0 ≤ alg.algCost reqs :=
  I.coverCost_nonneg _

/-- `algCost` is always at least `optCost`. -/
theorem optCost_le_algCost (reqs : List X) : I.optCost reqs ≤ alg.algCost reqs :=
  I.optCost_le_coverCost (alg.isCover_runPurchased reqs)

/-- An online algorithm `alg` is `c`-competitive on `I` if for every request sequence `reqs`,
`alg.algCost reqs ≤ c * I.optCost reqs` (which implies `alg.algCost reqs / I.optCost reqs ≤ c`
whenever `0 < I.optCost reqs`). -/
def IsCompetitive (c : ℝ) : Prop :=
  ∀ reqs : List X, alg.algCost reqs ≤ c * I.optCost reqs

/-- Characterization of `OnlineAlgorithm.IsCompetitive`. -/
theorem isCompetitive_iff (c : ℝ) :
    alg.IsCompetitive c ↔ ∀ reqs : List X, alg.algCost reqs ≤ c * I.optCost reqs := by
  rfl

/-- Competitive ratio in division form when the optimal cost is strictly positive. -/
theorem IsCompetitive.div_le {c : ℝ} (h : alg.IsCompetitive c) {reqs : List X}
    (hopt : 0 < I.optCost reqs) : alg.algCost reqs / I.optCost reqs ≤ c :=
  (div_le_iff₀ hopt).2 (h reqs)

/-- The set of universe elements not yet covered after `alg` processes history `hist`. -/
def uncovered (hist : List X) : Set X :=
  {η : X | ¬ I.CoveredBy (alg.runPurchased hist) η}

/-- Membership characterization for `uncovered`. -/
@[simp]
theorem mem_uncovered_iff (hist : List X) (η : X) :
    η ∈ alg.uncovered hist ↔ ¬ I.CoveredBy (alg.runPurchased hist) η := by
  rfl

/-- The assignment scheme determined by `alg` on uncovered elements after history `hist`. -/
def assignmentSchemeAt (hist : List X) : AssignmentScheme I (alg.uncovered hist) where
  assign := alg.choose hist
  assign_mem η _ := alg.choose_mem hist η

/-- Evaluation of `assignmentSchemeAt`. -/
@[simp]
theorem assignmentSchemeAt_assign (hist : List X) (η : X) :
    (alg.assignmentSchemeAt hist).assign η = alg.choose hist η := by
  rfl

/-- **Monotonicity of an Online Algorithm** (Section 3, Definition 2): `alg` is monotone if
for every history `hist`, the assignment scheme it induces on uncovered elements has an acyclic
preference graph. -/
def IsMonotone : Prop :=
  ∀ hist : List X, (alg.assignmentSchemeAt hist).IsMonotone

/-- Characterization of `OnlineAlgorithm.IsMonotone`. -/
theorem isMonotone_iff :
    alg.IsMonotone ↔ ∀ hist : List X, (alg.assignmentSchemeAt hist).IsMonotone := by
  rfl

end OnlineAlgorithm

/-- A dynamic pricing algorithm for the Dynamic Pricing Set Cover (DPSC) problem (Section 1.1).
Prior to the arrival of the next element after history `hist`, it chooses a nonnegative surcharge
`surcharge hist S ≥ 0` on every set `S ∈ 𝒮`, yielding total price `π(S) = c_S + ρ(S)`. -/
@[ext]
structure DynamicPricingAlgorithm {X : Type u} {ι : Type v} [Fintype ι] (I : OSCInstance X ι) where
  /-- The surcharge function `ρ : 𝒮 → ℝ_{\ge 0}` posted after request history `hist`. -/
  surcharge : List X → ι → ℝ
  /-- All posted surcharges are nonnegative. -/
  surcharge_nonneg : ∀ (hist : List X) (i : ι), 0 ≤ surcharge hist i

namespace DynamicPricingAlgorithm

variable {X : Type u} {ι : Type v} [Fintype ι] {I : OSCInstance X ι}
  (dp : DynamicPricingAlgorithm I)

/-- The combined price `π(S) = c_S + ρ(S)` posted after history `hist`. -/
def totalPrice (hist : List X) (i : ι) : ℝ :=
  I.cost i + dp.surcharge hist i

/-- Formula for `totalPrice`. -/
theorem totalPrice_eq (hist : List X) (i : ι) :
    dp.totalPrice hist i = I.cost i + dp.surcharge hist i := by
  rfl

/-- The combined price is at least the base cost. -/
theorem cost_le_totalPrice (hist : List X) (i : ι) :
    I.cost i ≤ dp.totalPrice hist i :=
  le_add_of_nonneg_right (dp.surcharge_nonneg hist i)

/-- The combined price is nonnegative. -/
theorem totalPrice_nonneg (hist : List X) (i : ι) :
    0 ≤ dp.totalPrice hist i :=
  add_nonneg (I.cost_nonneg i) (dp.surcharge_nonneg hist i)

/-- A deterministic online algorithm `client` is a valid **greedy client response** to `dp` if
whenever an uncovered element `η` arrives after history `hist`, `client` chooses a set in `𝒮_η`
minimizing the posted price `dp.totalPrice hist`. -/
def IsGreedyClient (client : OnlineAlgorithm I) : Prop :=
  ∀ (hist : List X) (η : X), η ∈ client.uncovered hist →
    ∀ i : ι, η ∈ I.sets i → dp.totalPrice hist (client.choose hist η) ≤ dp.totalPrice hist i

/-- Characterization of `IsGreedyClient`. -/
theorem isGreedyClient_iff (client : OnlineAlgorithm I) :
    dp.IsGreedyClient client ↔
      ∀ (hist : List X) (η : X), η ∈ client.uncovered hist →
        ∀ i : ι, η ∈ I.sets i → dp.totalPrice hist (client.choose hist η) ≤ dp.totalPrice hist i :=
  by rfl

/-- `dp` **mimics** an online algorithm `alg` if at every history `hist`, the posted prices
`dp.totalPrice hist` strictly mimic `alg`'s assignment scheme on uncovered elements. -/
def MimicsAlg (alg : OnlineAlgorithm I) : Prop :=
  ∀ hist : List X, Mimics (dp.totalPrice hist) (alg.assignmentSchemeAt hist)

/-- Characterization of `MimicsAlg`. -/
theorem mimicsAlg_iff (alg : OnlineAlgorithm I) :
    dp.MimicsAlg alg ↔ ∀ hist : List X, Mimics (dp.totalPrice hist) (alg.assignmentSchemeAt hist) :=
  by rfl

/-- If `dp` mimics `alg`, then `alg` itself is a valid greedy client response to `dp`. -/
theorem isGreedyClient_of_mimicsAlg {alg : OnlineAlgorithm I} (hm : dp.MimicsAlg alg) :
    dp.IsGreedyClient alg := by
  intro hist η hη i hi
  by_cases hEq : i = alg.choose hist η
  · subst hEq; exact le_rfl
  · exact (hm hist η hη i hi hEq).le

/-- If `dp` mimics `alg`, then **every** greedy client responding to `dp` purchases the exact same
sets as `alg` on every request sequence `reqs`. -/
theorem runPurchased_eq_of_mimicsAlg {alg client : OnlineAlgorithm I}
    (hm : dp.MimicsAlg alg) (hc : dp.IsGreedyClient client) (reqs : List X) :
    client.runPurchased reqs = alg.runPurchased reqs := by
  induction reqs using List.reverseRecOn with
  | nil => simp
  | append_singleton hist η ih =>
    classical
    by_cases hcov : I.CoveredBy (alg.runPurchased hist) η
    · have hcov_cli : I.CoveredBy (client.runPurchased hist) η := by
        rw [ih]
        exact hcov
      rw [client.runPurchased_append_singleton_of_covered hist η hcov_cli,
        alg.runPurchased_append_singleton_of_covered hist η hcov, ih]
    · have hcov_cli : ¬ I.CoveredBy (client.runPurchased hist) η := by
        rw [ih]
        exact hcov
      have hEq : client.choose hist η = alg.choose hist η := by
        by_contra hne
        have hlt := hm hist η hcov (client.choose hist η) (client.choose_mem hist η) hne
        have hle := hc hist η hcov_cli (alg.choose hist η) (alg.choose_mem hist η)
        have hassign : (alg.assignmentSchemeAt hist).assign η = alg.choose hist η := rfl
        rw [hassign] at hlt
        linarith
      rw [client.runPurchased_append_singleton_of_not_covered hist η hcov_cli,
        alg.runPurchased_append_singleton_of_not_covered hist η hcov, ih, hEq]

/-- If `dp` mimics `alg`, then every greedy client responding to `dp` incurs the exact same cost
as `alg` on every request sequence `reqs`. -/
theorem algCost_eq_of_mimicsAlg {alg client : OnlineAlgorithm I}
    (hm : dp.MimicsAlg alg) (hc : dp.IsGreedyClient client) (reqs : List X) :
    client.algCost reqs = alg.algCost reqs := by
  simp only [OnlineAlgorithm.algCost, dp.runPurchased_eq_of_mimicsAlg hm hc reqs]

/-- A dynamic pricing algorithm `dp` is `c`-competitive if every greedy client responding to `dp`
is `c`-competitive. -/
def IsCompetitive (c : ℝ) : Prop :=
  ∀ client : OnlineAlgorithm I, dp.IsGreedyClient client → client.IsCompetitive c

/-- If `dp` mimics a `c`-competitive online algorithm `alg`, then `dp` is `c`-competitive. -/
theorem isCompetitive_of_mimicsAlg {alg : OnlineAlgorithm I} {c : ℝ}
    (hm : dp.MimicsAlg alg) (hcomp : alg.IsCompetitive c) : dp.IsCompetitive c := by
  intro client hc reqs
  rw [dp.algCost_eq_of_mimicsAlg hm hc reqs]
  exact hcomp reqs

end DynamicPricingAlgorithm

/-- **Priceability** (Section 3, Theorem 2): an online algorithm `alg` is priceable if there exists
a dynamic pricing algorithm `dp` (with nonnegative surcharges) that mimics `alg`. -/
def OnlineAlgorithm.IsPriceable {X : Type u} {ι : Type v} [Fintype ι]
    {I : OSCInstance X ι} (alg : OnlineAlgorithm I) : Prop :=
  ∃ dp : DynamicPricingAlgorithm I, dp.MimicsAlg alg

/-- Characterization of `OnlineAlgorithm.IsPriceable`. -/
theorem OnlineAlgorithm.isPriceable_iff {X : Type u} {ι : Type v} [Fintype ι]
    {I : OSCInstance X ι} (alg : OnlineAlgorithm I) :
    alg.IsPriceable ↔ ∃ dp : DynamicPricingAlgorithm I, dp.MimicsAlg alg := by
  rfl

/-- Characterization of `DynamicPricingAlgorithm.IsCompetitive`. -/
theorem DynamicPricingAlgorithm.isCompetitive_iff {X : Type u} {ι : Type v} [Fintype ι]
    {I : OSCInstance X ι} (dp : DynamicPricingAlgorithm I) (c : ℝ) :
    dp.IsCompetitive c ↔
      ∀ client : OnlineAlgorithm I, dp.IsGreedyClient client → client.IsCompetitive c := by
  rfl

end Papers.arxiv_2409_15094
