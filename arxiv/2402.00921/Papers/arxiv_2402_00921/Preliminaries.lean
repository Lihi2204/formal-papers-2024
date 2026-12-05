module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Chiarelli, Clément Dallard, Andreas
   Darmann, Stefan Lendl, Martin Milanič, Peter Muršič, Ulrich Pferschy, "Allocation of
   Indivisible Items with a Common Preference Graph: Minimizing Total Dissatisfaction",
   arXiv:2402.00921, https://arxiv.org/abs/2402.00921. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Sigma
public import Papers.arxiv_2402_00921.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Preliminaries, Lower Bound, Good Allocations, and Two-Agent Optimality

Formalizes the structural lemmas and general results of Sections 2 and 3 of `arXiv:2402.00921`:

## Main definitions

* `Papers.arxiv_2402_00921.disjointUnion`, `combineAllocations`, `restrictAllocation`:
  disjoint union of pairwise vertex-disjoint preference graphs and allocation decomposition.
* `Papers.arxiv_2402_00921.lowerBound`: the universal dissatisfaction lower bound
  `∑ v, max (k - |pred[v]|) 0`.
* `Papers.arxiv_2402_00921.IsGoodOn`, `IsGood`: `S`-good and good allocations (Definition 5).
* `Papers.arxiv_2402_00921.twoAgentAllocation`: explicit optimal allocation for `k = 2` agents.

## Main results

* `Papers.arxiv_2402_00921.canonical_optimal_of_card_le` (Lemma `th:kgreatern`): for `k ≥ |V|`,
  any injective assignment of vertices to agents is optimal independently of the arc set.
* `Papers.arxiv_2402_00921.isOptimal_combineAllocations`,
  `optDissatisfaction_disjointUnion` (Observation `obs:disconnected`): optimality decomposes
  additively over pairwise vertex-disjoint components.
* `Papers.arxiv_2402_00921.exists_optimal_nonempty_antichains` (Lemma
  `structure-of-optimal-solutions`): for `k < |V|`, an optimal allocation exists whose agent
  bundles are all nonempty antichains.
* `Papers.arxiv_2402_00921.lowerBound_le_totalDissatisfaction`,
  `lowerBound_int_le_totalDissatisfaction` (Lemma `lem:boundSum`):
  `∑ i, δ_π(i) ≥ ∑ v, max(k - |pred[v]|, 0)`.
* `Papers.arxiv_2402_00921.totalDissatisfaction_eq_lowerBound_iff_isGood` (Lemma
  `good allocation result`): equality holds iff `π` is good.
* `Papers.arxiv_2402_00921.IsGood.isOptimal` (Corollary `good-implies-optimal`): every good
  allocation is optimal.
* `Papers.arxiv_2402_00921.twoAgentAllocation_isGood`, `twoAgentAllocation_isOptimal`,
  `twoAgent_optDissatisfaction_eq_card_sources` (Theorem `th:2agents`, combinatorial core).

## References

* N. Chiarelli, C. Dallard, A. Darmann, S. Lendl, M. Milanič, P. Muršič, U. Pferschy,
  *Allocation of Indivisible Items with a Common Preference Graph: Minimizing Total
  Dissatisfaction*, arXiv:2402.00921.
-/

public section

namespace Papers.arxiv_2402_00921

open Relation

/-! ### Lower bound and good allocations (Lemma `lem:boundSum`, Definition `def:good`,
    Lemma `good allocation result`, Corollary `good-implies-optimal`) -/

section LowerBoundAndGood

variable {V K : Type*} [Fintype V]

/-- Universal lower bound `∑ v ∈ V, max(k - |pred[v]|, 0)` on total dissatisfaction (in `ℕ`,
truncated subtraction `k - m` equals `max(k - m, 0)`). -/
noncomputable def lowerBound (G : Digraph V) (K : Type*) [Fintype K] : ℕ :=
  ∑ v : V, (Fintype.card K - (predClosed G v).card)

theorem lowerBound_eq_sum (G : Digraph V) (K : Type*) [Fintype K] :
    lowerBound G K = ∑ v : V, (Fintype.card K - (predClosed G v).card) := by rfl

/-- For every vertex `v`, the number of agents dominating `v` is at most `|pred[v]|`. -/
theorem card_dominatingAgents_le_card_predClosed [Fintype K] (G : Digraph V) (π : Allocation V K)
    (v : V) : (dominatingAgents G π v).card ≤ (predClosed G v).card := by
  classical
  have hsub : (dominatingAgents G π v).image some ⊆ (predClosed G v).image π.toLabeling := by
    intro x hx
    rw [Finset.mem_image] at hx ⊢
    obtain ⟨i, hi, rfl⟩ := hx
    rw [mem_dominatingAgents, agentDominates_iff_predClosed] at hi
    obtain ⟨u, hu, hlu⟩ := hi
    exact ⟨u, hu, hlu⟩
  calc
    (dominatingAgents G π v).card
        = ((dominatingAgents G π v).image some).card :=
          (Finset.card_image_of_injective _ (Option.some_injective K)).symm
    _ ≤ ((predClosed G v).image π.toLabeling).card := Finset.card_le_card hsub
    _ ≤ (predClosed G v).card := Finset.card_image_le

/-- **Lemma `lem:boundSum` (Eq. `inequality-lower-bound`)**: for any preference graph `G`, agent
set `K`, and allocation `π`, total dissatisfaction is at least `∑ v, max(k - |pred[v]|, 0)`. -/
theorem lowerBound_le_totalDissatisfaction [Fintype K] (G : Digraph V) (π : Allocation V K) :
    lowerBound G K ≤ totalDissatisfaction G π := by
  rw [lowerBound, totalDissatisfaction_eq_sum_vertices]
  refine Finset.sum_le_sum fun v _ => ?_
  exact Nat.sub_le_sub_left (card_dominatingAgents_le_card_predClosed G π v) _

/-- Integer-valued `max` form of **Lemma `lem:boundSum`**:
`∑ v, max (|K| - |pred[v]|, 0) ≤ ∑ i, δ_π(i)`. -/
theorem lowerBound_int_le_totalDissatisfaction [Fintype K] (G : Digraph V) (π : Allocation V K) :
    (∑ v : V, max ((Fintype.card K : ℤ) - (predClosed G v).card) 0) ≤
      (totalDissatisfaction G π : ℤ) := by
  have hnat := lowerBound_le_totalDissatisfaction G π
  have hcast : (lowerBound G K : ℤ) =
      ∑ v : V, max ((Fintype.card K : ℤ) - (predClosed G v).card) 0 := by
    rw [lowerBound, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : (predClosed G v).card ≤ Fintype.card K
    · rw [Nat.cast_sub h, max_eq_left (by omega)]
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero, max_eq_right (by omega)]
  rw [← hcast]
  exact_mod_cast hnat

/-- **Definition `def:good`**: an allocation `π` is `S`-good if for every `v ∈ S`, either every
agent in `K` dominates `v`, or the labels `λ_π(u)` for `u ∈ pred[v]` are non-`none` and pairwise
distinct. -/
def IsGoodOn (G : Digraph V) (π : Allocation V K) (S : Set V) : Prop :=
  ∀ v ∈ S,
    (∀ i : K, agentDominates G π i v) ∨
      ((∀ u ∈ predClosed G v, π.toLabeling u ≠ none) ∧
        Set.InjOn π.toLabeling (predClosed G v : Set V))

/-- An allocation `π` is *good* if it is `V`-good. -/
def IsGood (G : Digraph V) (π : Allocation V K) : Prop :=
  IsGoodOn G π Set.univ

theorem isGood_iff {G : Digraph V} {π : Allocation V K} :
    IsGood G π ↔ ∀ v : V,
      (∀ i : K, agentDominates G π i v) ∨
        ((∀ u ∈ predClosed G v, π.toLabeling u ≠ none) ∧
          Set.InjOn π.toLabeling (predClosed G v : Set V)) := by
  simp [IsGood, IsGoodOn]

/-- Characterization of when the number of agents dominating `v` equals `|pred[v]|`. -/
theorem card_dominatingAgents_eq_card_predClosed_iff [Fintype K] (G : Digraph V)
    (π : Allocation V K) (v : V) :
    (dominatingAgents G π v).card = (predClosed G v).card ↔
      (∀ u ∈ predClosed G v, π.toLabeling u ≠ none) ∧
        Set.InjOn π.toLabeling (predClosed G v : Set V) := by
  classical
  have hsub : (dominatingAgents G π v).image some ⊆ (predClosed G v).image π.toLabeling := by
    intro x hx
    rw [Finset.mem_image] at hx ⊢
    obtain ⟨i, hi, rfl⟩ := hx
    rw [mem_dominatingAgents, agentDominates_iff_predClosed] at hi
    obtain ⟨u, hu, hlu⟩ := hi
    exact ⟨u, hu, hlu⟩
  have hcard_dom : ((dominatingAgents G π v).image some).card = (dominatingAgents G π v).card :=
    Finset.card_image_of_injective _ (Option.some_injective K)
  constructor
  · intro hcard
    have hle1 : (dominatingAgents G π v).card ≤ ((predClosed G v).image π.toLabeling).card :=
      hcard_dom ▸ Finset.card_le_card hsub
    have hle2 : ((predClosed G v).image π.toLabeling).card ≤ (predClosed G v).card :=
      Finset.card_image_le
    have himg_card : ((predClosed G v).image π.toLabeling).card = (predClosed G v).card := by omega
    have hinj : Set.InjOn π.toLabeling (predClosed G v : Set V) :=
      Finset.card_image_iff.mp himg_card
    have heq_img : (dominatingAgents G π v).image some = (predClosed G v).image π.toLabeling :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    refine ⟨fun u hu hnone => ?_, hinj⟩
    have hmem : (none : Option K) ∈ (predClosed G v).image π.toLabeling :=
      Finset.mem_image.mpr ⟨u, hu, hnone⟩
    rw [← heq_img, Finset.mem_image] at hmem
    obtain ⟨_, _, hcontra⟩ := hmem
    cases hcontra
  · rintro ⟨hnonnone, hinj⟩
    have himg : (predClosed G v).image π.toLabeling = (dominatingAgents G π v).image some := by
      ext x
      simp only [Finset.mem_image, mem_dominatingAgents, agentDominates_iff_predClosed]
      constructor
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp (hnonnone u hu)
        exact ⟨i, ⟨u, hu, hi⟩, hi.symm⟩
      · rintro ⟨i, ⟨u, hu, hlu⟩, rfl⟩
        exact ⟨u, hu, hlu⟩
    have hc1 : ((predClosed G v).image π.toLabeling).card = (predClosed G v).card :=
      Finset.card_image_of_injOn hinj
    rw [himg, hcard_dom] at hc1
    exact hc1

/-- **Lemma `good allocation result`**: an allocation `π` achieves the lower bound of Lemma
`lem:boundSum` if and only if `π` is a good allocation. -/
theorem totalDissatisfaction_eq_lowerBound_iff_isGood [Fintype K] (G : Digraph V)
    (π : Allocation V K) :
    totalDissatisfaction G π = lowerBound G K ↔ IsGood G π := by
  classical
  rw [totalDissatisfaction_eq_sum_vertices, lowerBound, isGood_iff]
  have hle : ∀ v ∈ (Finset.univ : Finset V),
      Fintype.card K - (predClosed G v).card ≤ Fintype.card K - (dominatingAgents G π v).card :=
    fun v _ => Nat.sub_le_sub_left (card_dominatingAgents_le_card_predClosed G π v) _
  rw [eq_comm, Finset.sum_eq_sum_iff_of_le hle]
  refine forall_congr' fun v => ?_
  simp only [Finset.mem_univ, true_implies]
  have hdom_le_K : (dominatingAgents G π v).card ≤ Fintype.card K := by
    simpa [Finset.card_univ] using Finset.card_le_univ (dominatingAgents G π v)
  have hdom_le_pred := card_dominatingAgents_le_card_predClosed G π v
  rw [← card_dominatingAgents_eq_card_predClosed_iff]
  have hall_iff : (∀ i : K, agentDominates G π i v) ↔
      (dominatingAgents G π v).card = Fintype.card K := by
    rw [Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
    simp only [mem_dominatingAgents]
  rw [hall_iff]
  omega

/-- **Corollary `good-implies-optimal`**: any good allocation is optimal for
`CG Min-Sum Dissatisfaction`. -/
theorem IsGood.isOptimal [Fintype K] {G : Digraph V} {π : Allocation V K} (h : IsGood G π) :
    IsOptimal G π := by
  rw [isOptimal_iff]
  intro π'
  rw [(totalDissatisfaction_eq_lowerBound_iff_isGood G π).mpr h]
  exact lowerBound_le_totalDissatisfaction G π'

/-- When a good allocation exists, the optimal total dissatisfaction equals `lowerBound G K`. -/
theorem IsGood.optDissatisfaction_eq_lowerBound [Fintype K] {G : Digraph V}
    {π : Allocation V K} (h : IsGood G π) : optDissatisfaction K G = lowerBound G K := by
  rw [← h.isOptimal.totalDissatisfaction_eq]
  exact (totalDissatisfaction_eq_lowerBound_iff_isGood G π).mpr h

end LowerBoundAndGood

/-! ### Lemma `th:kgreatern`: canonical optimal solution when `k ≥ n` -/

section CanonicalLargeK

variable {V K : Type*} [Fintype V]

/-- Reassigning a single vertex `v ∈ π.assign i` to an agent `j` whose current bundle is empty
does not increase total dissatisfaction (the exchange step in the proofs of Lemmas
`th:kgreatern` and `structure-of-optimal-solutions`). -/
theorem totalDissatisfaction_reassign_le [Fintype K] [DecidableEq V] [DecidableEq K]
    (G : Digraph V) (π : Allocation V K) {i j : K} (hij : i ≠ j) {v : V} (hv : v ∈ π.assign i)
    (hj : π.assign j = ∅) :
    let π' : Allocation V K :=
      { assign := fun a =>
          if a = i then (π.assign i).erase v
          else if a = j then {v}
          else π.assign a
        disjoint := by
          intro a b hab
          by_cases hai : a = i <;> by_cases hbi : b = i
          · exact (hab (hai.trans hbi.symm)).elim
          · by_cases hbj : b = j
            · subst hai; subst hbj
              simp [hbi]
            · subst hai
              simp only [↓reduceIte, hbi, hbj]
              exact (π.disjoint hab).mono_left (Finset.erase_subset v _)
          · by_cases haj : a = j
            · subst hbi; subst haj
              simp [hai]
            · subst hbi
              simp only [hai, ↓reduceIte, haj]
              exact (π.disjoint hab).mono_right (Finset.erase_subset v _)
          · by_cases haj : a = j <;> by_cases hbj : b = j
            · exact (hab (haj.trans hbj.symm)).elim
            · subst haj
              simp only [hai, ↓reduceIte, hbi, hbj]
              exact Finset.disjoint_singleton_left.mpr fun hvb =>
                Finset.disjoint_left.mp (π.disjoint (Ne.symm hbi)) hv hvb
            · subst hbj
              simp only [hai, haj, ↓reduceIte, hbi]
              exact Finset.disjoint_singleton_right.mpr fun hva =>
                Finset.disjoint_left.mp (π.disjoint (Ne.symm hai)) hv hva
            · simp only [hai, haj, hbi, hbj, ↓reduceIte]
              exact π.disjoint hab }
    totalDissatisfaction G π' ≤ totalDissatisfaction G π := by
  classical
  intro π'
  have hother : ∀ a : K, a ≠ i → a ≠ j → dissatisfaction G π' a = dissatisfaction G π a := by
    intro a hai haj
    refine dissatisfaction_congr fun w => ?_
    simp [agentDominates_iff, π', hai, haj]
  have hj_sat : satisfaction G π' j = (succClosed G v).card := by
    rw [satisfaction_eq_card_biUnion_succClosed]
    have hassign : π'.assign j = {v} := by simp [π', hij.symm]
    rw [hassign, Finset.singleton_biUnion]
  have hi_sat : satisfaction G π i ≤ satisfaction G π' i + (succClosed G v).card := by
    rw [satisfaction_eq_card_biUnion_succClosed, satisfaction_eq_card_biUnion_succClosed]
    have hassign : π'.assign i = (π.assign i).erase v := by simp [π']
    rw [hassign]
    have hunion : (π.assign i).biUnion (succClosed G) =
        ((π.assign i).erase v).biUnion (succClosed G) ∪ succClosed G v := by
      ext w
      simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_erase]
      constructor
      · rintro ⟨u, hu, hwu⟩
        by_cases huv : u = v
        · exact Or.inr (huv ▸ hwu)
        · exact Or.inl ⟨u, ⟨huv, hu⟩, hwu⟩
      · rintro (⟨u, ⟨-, hu⟩, hwu⟩ | hvw)
        · exact ⟨u, hu, hwu⟩
        · exact ⟨v, hv, hvw⟩
    rw [hunion]
    exact Finset.card_union_le _ _
  have hj_old : dissatisfaction G π j = Fintype.card V := dissatisfaction_empty G π hj
  have hj_new := satisfaction_add_dissatisfaction G π' j
  have hi_old := satisfaction_add_dissatisfaction G π i
  have hi_new := satisfaction_add_dissatisfaction G π' i
  have hpair : dissatisfaction G π' i + dissatisfaction G π' j ≤
      dissatisfaction G π i + dissatisfaction G π j := by
    omega
  rw [totalDissatisfaction_eq_sum, totalDissatisfaction_eq_sum]
  have hsplit : ∀ f : K → ℕ,
      ∑ a : K, f a = f i + f j + ∑ a ∈ (Finset.univ.erase j).erase i, f a := by
    intro f
    have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ j)
    have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
    have h2 := Finset.add_sum_erase (Finset.univ.erase j) f hi_mem
    omega
  rw [hsplit (dissatisfaction G π'), hsplit (dissatisfaction G π)]
  have hrest : ∑ a ∈ (Finset.univ.erase j).erase i, dissatisfaction G π' a =
      ∑ a ∈ (Finset.univ.erase j).erase i, dissatisfaction G π a := by
    refine Finset.sum_congr rfl fun a ha => ?_
    simp only [Finset.mem_erase] at ha
    exact hother a ha.1 ha.2.1
  omega

/-- **Lemma `th:kgreatern`**: when `|K| ≥ |V|`, assigning each vertex of `G` to a distinct agent
(via any embedding `f : V ↪ K`) yields a good — and hence optimal — allocation independently of
the arc set of `G`. -/
theorem canonical_isGood_of_embedding (G : Digraph V) (f : V ↪ K) :
    IsGood G (Allocation.ofEmbedding f) := by
  rw [isGood_iff]
  intro v
  refine Or.inr ⟨fun u _ => by simp [Allocation.ofEmbedding_toLabeling], ?_⟩
  intro u₁ _ u₂ _ heq
  rw [Allocation.ofEmbedding_toLabeling, Allocation.ofEmbedding_toLabeling] at heq
  exact f.injective (Option.some.inj heq)

/-- **Lemma `th:kgreatern`** (optimality statement): any injective assignment `f : V ↪ K` is an
optimal allocation for `CG Min-Sum Dissatisfaction` on `G`, independent of `G.Adj`. -/
theorem canonical_optimal_of_embedding [Fintype K] (G : Digraph V) (f : V ↪ K) :
    IsOptimal G (Allocation.ofEmbedding f) :=
  (canonical_isGood_of_embedding G f).isOptimal

/-- **Lemma `th:kgreatern`** (cardinality form): whenever `|V| ≤ |K|`, there exists an injective
assignment of all items to distinct agents, and every such assignment is optimal. -/
theorem canonical_optimal_of_card_le [Fintype K] (G : Digraph V)
    (hcard : Fintype.card V ≤ Fintype.card K) :
    ∃ f : V ↪ K, IsOptimal G (Allocation.ofEmbedding f) := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  exact ⟨f, canonical_optimal_of_embedding G f⟩

end CanonicalLargeK

/-! ### Observation `obs:disconnected`: disjoint union of preference graphs -/

section DisjointUnion

variable {ι : Type*} {V : ι → Type*} {K : Type*}

/-- Disjoint union of a family of pairwise vertex-disjoint digraphs `G_j` on `Σ j, V j`. -/
def disjointUnion (G : ∀ j : ι, Digraph (V j)) : Digraph (Σ j : ι, V j) where
  Adj u v := ∃ h : u.1 = v.1, (G v.1).Adj (h ▸ u.2) v.2

theorem isDAG_disjointUnion {G : ∀ j : ι, Digraph (V j)} (hG : ∀ j, IsDAG (G j)) :
    IsDAG (disjointUnion G) := by
  rw [isDAG_iff]
  intro ⟨j, v⟩ hv
  have hlift : ∀ {a b : Σ i, V i}, TransGen (disjointUnion G).Adj a b →
      ∃ h : a.1 = b.1, TransGen (G b.1).Adj (h ▸ a.2) b.2 := by
    intro a b hab
    induction hab with
    | single h =>
      obtain ⟨h1, h2⟩ := h
      exact ⟨h1, TransGen.single h2⟩
    | @tail b c _ h ih =>
      obtain ⟨h1, h2⟩ := ih
      obtain ⟨h3, h4⟩ := h
      cases a; cases b; cases c; dsimp only at h1 h3
      subst h1; subst h3
      exact ⟨rfl, TransGen.tail h2 h4⟩
  obtain ⟨_, hcyc⟩ := hlift hv
  exact (isDAG_iff.mp (hG j)) v hcyc

theorem reflTransGen_disjointUnion_iff {G : ∀ j : ι, Digraph (V j)} {u v : Σ j, V j} :
    ReflTransGen (disjointUnion G).Adj u v ↔
      ∃ h : u.1 = v.1, ReflTransGen (G v.1).Adj (h ▸ u.2) v.2 := by
  constructor
  · intro huv
    induction huv with
    | refl => exact ⟨rfl, ReflTransGen.refl⟩
    | @tail b c _ h ih =>
      obtain ⟨h1, h2⟩ := ih
      obtain ⟨h3, h4⟩ := h
      cases u; cases b; cases c; dsimp only at h1 h3
      subst h1; subst h3
      exact ⟨rfl, ReflTransGen.tail h2 h4⟩
  · rintro ⟨h1, h2⟩
    cases u with | mk j₁ u₁ =>
    cases v with | mk j₂ v₂ =>
    dsimp only at h1
    subst h1
    dsimp only at h2
    induction h2 with
    | refl => exact ReflTransGen.refl
    | tail _ h ih => exact ReflTransGen.tail ih ⟨rfl, h⟩

/-- Combine allocations `π_j` on each component `G_j` into an allocation on `⋃_j G_j`. -/
def combineAllocations [Fintype ι] (π : ∀ j : ι, Allocation (V j) K) :
    Allocation (Σ j : ι, V j) K where
  assign i := Finset.univ.sigma fun j => (π j).assign i
  disjoint a b hab := by
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro ⟨j, v⟩ ha hb
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and] at ha hb
    exact Finset.disjoint_left.mp ((π j).disjoint hab) ha hb

/-- Restrict an allocation `π` on `⋃_j G_j` to component `j`. -/
noncomputable def restrictAllocation {j : ι} [Fintype (V j)]
    (π : Allocation (Σ i : ι, V i) K) : Allocation (V j) K where
  assign i := by classical exact Finset.univ.filter fun v => (⟨j, v⟩ : Σ i, V i) ∈ π.assign i
  disjoint a b hab := by
    classical
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro v ha hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact Finset.disjoint_left.mp (π.disjoint hab) ha hb

theorem dissatisfaction_combineAllocations [Fintype ι] [∀ j, Fintype (V j)]
    (G : ∀ j : ι, Digraph (V j)) (π : ∀ j : ι, Allocation (V j) K) (i : K) :
    dissatisfaction (disjointUnion G) (combineAllocations π) i =
      ∑ j : ι, dissatisfaction (G j) (π j) i := by
  classical
  rw [dissatisfaction_eq_card_filter]
  have heq : (Finset.univ.filter fun x : Σ j, V j =>
        ¬ agentDominates (disjointUnion G) (combineAllocations π) i x) =
      Finset.univ.sigma fun j : ι =>
        Finset.univ.filter fun v : V j => ¬ agentDominates (G j) (π j) i v := by
    ext ⟨j, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma,
      agentDominates_iff, combineAllocations, reflTransGen_disjointUnion_iff]
    constructor
    · intro h ⟨u, hu, huv⟩
      exact h ⟨⟨j, u⟩, by simpa using hu, ⟨rfl, huv⟩⟩
    · intro h ⟨⟨j', u⟩, hu, ⟨hjj', huv⟩⟩
      dsimp only at hjj'
      subst hjj'
      exact h ⟨u, by simpa using hu, huv⟩
  rw [heq, Finset.card_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dissatisfaction_eq_card_filter]

theorem totalDissatisfaction_combineAllocations [Fintype ι]
    [∀ j, Fintype (V j)] [Fintype K]
    (G : ∀ j : ι, Digraph (V j)) (π : ∀ j : ι, Allocation (V j) K) :
    totalDissatisfaction (disjointUnion G) (combineAllocations π) =
      ∑ j : ι, totalDissatisfaction (G j) (π j) := by
  rw [totalDissatisfaction_eq_sum]
  simp_rw [dissatisfaction_combineAllocations, totalDissatisfaction_eq_sum]
  exact Finset.sum_comm

theorem combine_restrictAllocation [Fintype ι] [∀ j, Fintype (V j)]
    (π : Allocation (Σ j : ι, V j) K) :
    combineAllocations (fun j => restrictAllocation (j := j) π) = π := by
  classical
  ext i ⟨j, v⟩
  simp [combineAllocations, restrictAllocation]

/-- **Observation `obs:disconnected`**: combining optimal allocations on pairwise vertex-disjoint
graphs `G_1, …, G_m` produces an optimal allocation on their disjoint union `G = ⋃_j G_j`. -/
theorem isOptimal_combineAllocations [Fintype ι]
    [∀ j, Fintype (V j)] [Fintype K]
    (G : ∀ j : ι, Digraph (V j)) (π : ∀ j : ι, Allocation (V j) K)
    (hopt : ∀ j, IsOptimal (G j) (π j)) :
    IsOptimal (disjointUnion G) (combineAllocations π) := by
  rw [isOptimal_iff]
  intro π'
  rw [← combine_restrictAllocation π', totalDissatisfaction_combineAllocations,
    totalDissatisfaction_combineAllocations]
  exact Finset.sum_le_sum fun j _ => (isOptimal_iff.mp (hopt j)) (restrictAllocation π')

/-- Optimal total dissatisfaction is additive across pairwise vertex-disjoint components. -/
theorem optDissatisfaction_disjointUnion [Fintype ι]
    [∀ j, Fintype (V j)] [Fintype K] (G : ∀ j : ι, Digraph (V j)) :
    optDissatisfaction K (disjointUnion G) = ∑ j : ι, optDissatisfaction K (G j) := by
  classical
  have hex : ∀ j : ι, ∃ πj : Allocation (V j) K, IsOptimal (G j) πj :=
    fun j => exists_isOptimal (G j)
  choose π hπ using hex
  have hcomb := isOptimal_combineAllocations G π hπ
  rw [← hcomb.totalDissatisfaction_eq, totalDissatisfaction_combineAllocations]
  exact Finset.sum_congr rfl fun j _ => (hπ j).totalDissatisfaction_eq

end DisjointUnion

/-! ### Lemma `structure-of-optimal-solutions`: nonempty antichain optimal allocations -/

section StructureOfOptimalSolutions

variable {V K : Type*} [Fintype V] [Fintype K]

/-- Replacing each agent's bundle with its set of maximal elements (with respect to dominance)
preserves every agent's dissatisfaction and produces an allocation of antichains. -/
theorem exists_le_antichains (G : Digraph V) (hG : IsDAG G) (π : Allocation V K) :
    ∃ π' : Allocation V K,
      totalDissatisfaction G π' = totalDissatisfaction G π ∧
      ∀ i : K, IsAntichain G (π'.assign i) := by
  classical
  let A : K → Finset V := fun i =>
    (π.assign i).filter fun v => ∀ u ∈ π.assign i, ReflTransGen G.Adj u v → u = v
  let π' : Allocation V K :=
    { assign := A
      disjoint := fun i j hij =>
        (π.disjoint hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) }
  have hdom : ∀ i v, agentDominates G π' i v ↔ agentDominates G π i v := by
    intro i v
    rw [agentDominates_iff, agentDominates_iff]
    constructor
    · rintro ⟨u, hu, huv⟩
      exact ⟨u, (Finset.mem_filter.mp hu).1, huv⟩
    · rintro ⟨u, hu, huv⟩
      have hne : ({w : V | w ∈ π.assign i ∧ ReflTransGen G.Adj w v}).Nonempty :=
        ⟨u, hu, huv⟩
      obtain ⟨m, ⟨hm_mem, hmv⟩, hm_min⟩ := hG.wellFounded_transGen.has_min _ hne
      refine ⟨m, Finset.mem_filter.mpr ⟨hm_mem, fun w hw hwm => ?_⟩, hmv⟩
      by_contra hne'
      have hlt : TransGen G.Adj w m :=
        (hG.transGen_iff_reflTransGen_and_ne).mpr ⟨hwm, hne'⟩
      exact hm_min w ⟨hw, ReflTransGen.trans hwm hmv⟩ hlt
  refine ⟨π', ?_, ?_⟩
  · rw [totalDissatisfaction_eq_sum, totalDissatisfaction_eq_sum]
    exact Finset.sum_congr rfl fun i _ => dissatisfaction_congr fun v => hdom i v
  · intro i
    rw [isAntichain_iff]
    intro u hu v hv huv hreach
    exact huv ((Finset.mem_filter.mp hv).2 u (Finset.mem_filter.mp hu).1 hreach)

/-- Step 2 of Lemma `structure-of-optimal-solutions`: given an allocation of antichains on `k < n`
agents, we can eliminate all empty bundles without increasing total dissatisfaction. -/
theorem exists_le_nonempty_antichains (G : Digraph V) (hG : IsDAG G)
    (hk : Fintype.card K < Fintype.card V) (π₀ : Allocation V K) :
    ∃ π : Allocation V K,
      totalDissatisfaction G π ≤ totalDissatisfaction G π₀ ∧
      ∀ i : K, (π.assign i).Nonempty ∧ IsAntichain G (π.assign i) := by
  classical
  obtain ⟨π₁, heq₁, hanti₁⟩ := exists_le_antichains G hG π₀
  suffices hmain : ∀ m : ℕ, ∀ π : Allocation V K,
      (∀ i : K, IsAntichain G (π.assign i)) →
      (Finset.univ.filter fun i : K => π.assign i = ∅).card = m →
      ∃ π' : Allocation V K,
        totalDissatisfaction G π' ≤ totalDissatisfaction G π ∧
        ∀ i : K, (π'.assign i).Nonempty ∧ IsAntichain G (π'.assign i) by
    obtain ⟨π', hle', hprop⟩ := hmain _ π₁ hanti₁ rfl
    exact ⟨π', hle'.trans (le_of_eq heq₁), hprop⟩
  intro m
  induction m with
  | zero =>
    intro π hanti hm
    refine ⟨π, le_rfl, fun i => ⟨?_, hanti i⟩⟩
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hm
    exact Finset.nonempty_iff_ne_empty.mpr (hm (Finset.mem_univ i))
  | succ m ih =>
    intro π hanti hm
    have hex_empty : ∃ j : K, π.assign j = ∅ := by
      have hpos : 0 < (Finset.univ.filter fun i : K => π.assign i = ∅).card := by omega
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
      exact ⟨j, (Finset.mem_filter.mp hj).2⟩
    obtain ⟨j, hj⟩ := hex_empty
    by_cases hall : ∀ v : V, ∃ i : K, v ∈ π.assign i
    · -- All vertices are allocated; since `k - 1 < n`, some `i ≠ j` has `|π(i)| ≥ 2`.
      have hsum_card : ∑ i : K, (π.assign i).card = Fintype.card V := by
        rw [← Finset.card_biUnion (fun a _ b _ hab => π.disjoint hab)]
        have huniv : Finset.univ.biUnion π.assign = Finset.univ := by
          ext v; simp [hall v]
        rw [huniv, Finset.card_univ]
      have hex_ge2 : ∃ i : K, i ≠ j ∧ 2 ≤ (π.assign i).card := by
        by_contra hno
        push Not at hno
        have hle_sum : ∑ i : K, (π.assign i).card ≤ Fintype.card K - 1 := by
          have h1 := Finset.add_sum_erase Finset.univ (fun i => (π.assign i).card)
            (Finset.mem_univ j)
          rw [hj, Finset.card_empty, zero_add] at h1
          rw [← h1]
          calc
            ∑ i ∈ Finset.univ.erase j, (π.assign i).card
                ≤ ∑ _i ∈ Finset.univ.erase j, 1 := by
                  refine Finset.sum_le_sum fun i hi => ?_
                  have hij : i ≠ j := (Finset.mem_erase.mp hi).1
                  have := hno i hij
                  omega
            _ = (Finset.univ.erase j).card := by simp
            _ = Fintype.card K - 1 := by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ]
        omega
      obtain ⟨i, hij, hcard_i⟩ := hex_ge2
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (π.assign i).card)
      let π' : Allocation V K :=
        { assign := fun a =>
            if a = i then (π.assign i).erase v
            else if a = j then {v}
            else π.assign a
          disjoint := by
            intro a b hab
            by_cases hai : a = i <;> by_cases hbi : b = i
            · exact (hab (hai.trans hbi.symm)).elim
            · by_cases hbj : b = j
              · subst hai; subst hbj; simp [hbi]
              · subst hai; simp only [↓reduceIte, hbi, hbj]
                exact (π.disjoint hab).mono_left (Finset.erase_subset v _)
            · by_cases haj : a = j
              · subst hbi; subst haj; simp [hai]
              · subst hbi; simp only [hai, ↓reduceIte, haj]
                exact (π.disjoint hab).mono_right (Finset.erase_subset v _)
            · by_cases haj : a = j <;> by_cases hbj : b = j
              · exact (hab (haj.trans hbj.symm)).elim
              · subst haj; simp only [hai, ↓reduceIte, hbi, hbj]
                exact Finset.disjoint_singleton_left.mpr fun hvb =>
                  Finset.disjoint_left.mp (π.disjoint (Ne.symm hbi)) hv hvb
              · subst hbj; simp only [hai, haj, ↓reduceIte, hbi]
                exact Finset.disjoint_singleton_right.mpr fun hva =>
                  Finset.disjoint_left.mp (π.disjoint (Ne.symm hai)) hv hva
              · simp only [hai, haj, hbi, hbj, ↓reduceIte]
                exact π.disjoint hab }
      have hle_diss : totalDissatisfaction G π' ≤ totalDissatisfaction G π :=
        totalDissatisfaction_reassign_le G π hij hv hj
      have hanti' : ∀ a : K, IsAntichain G (π'.assign a) := by
        intro a
        by_cases hai : a = i
        · subst hai; simp only [π', ↓reduceIte]
          exact (hanti a).subset (Finset.erase_subset v _)
        · by_cases haj : a = j
          · subst haj; simp only [π', hai, ↓reduceIte]; exact isAntichain_singleton G v
          · simp only [π', hai, haj, ↓reduceIte]; exact hanti a
      have hne_i : (π.assign i).erase v ≠ ∅ :=
        Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp
          (by rw [Finset.card_erase_of_mem hv]; omega))
      have hfilt : (Finset.univ.filter fun a : K => π'.assign a = ∅) =
          (Finset.univ.filter fun a : K => π.assign a = ∅).erase j := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases haj : a = j
        · subst haj; simp [π', hij.symm]
        · by_cases hai : a = i
          · subst hai
            have hne_old : π.assign a ≠ ∅ :=
              Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega))
            simp [π', hne_i, hne_old, hij]
          · simp [π', hai, haj]
      have hm' : (Finset.univ.filter fun a : K => π'.assign a = ∅).card = m := by
        rw [hfilt, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩), hm]
        simp
      obtain ⟨π'', hle'', hprop⟩ := ih π' hanti' hm'
      exact ⟨π'', hle''.trans hle_diss, hprop⟩
    · -- Some vertex `v` is not yet allocated: assign `{v}` to empty agent `j`.
      push Not at hall
      obtain ⟨v, hv_unalloc⟩ := hall
      let π' : Allocation V K :=
        { assign := fun a => if a = j then {v} else π.assign a
          disjoint := by
            intro a b hab
            by_cases haj : a = j <;> by_cases hbj : b = j
            · exact (hab (haj.trans hbj.symm)).elim
            · subst haj; simp only [↓reduceIte, hbj]
              exact Finset.disjoint_singleton_left.mpr (hv_unalloc b)
            · subst hbj; simp only [haj, ↓reduceIte]
              exact Finset.disjoint_singleton_right.mpr (hv_unalloc a)
            · simp only [haj, hbj, ↓reduceIte]; exact π.disjoint hab }
      have hle_diss : totalDissatisfaction G π' ≤ totalDissatisfaction G π := by
        rw [totalDissatisfaction_eq_sum, totalDissatisfaction_eq_sum]
        refine Finset.sum_le_sum fun a _ => ?_
        by_cases haj : a = j
        · subst haj
          rw [dissatisfaction_empty G π hj]
          have := satisfaction_add_dissatisfaction G π' a
          omega
        · exact le_of_eq (dissatisfaction_congr fun w => by simp [agentDominates_iff, π', haj])
      have hanti' : ∀ a : K, IsAntichain G (π'.assign a) := by
        intro a
        by_cases haj : a = j
        · subst haj; simp only [π', ↓reduceIte]; exact isAntichain_singleton G v
        · simp only [π', haj, ↓reduceIte]; exact hanti a
      have hfilt : (Finset.univ.filter fun a : K => π'.assign a = ∅) =
          (Finset.univ.filter fun a : K => π.assign a = ∅).erase j := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases haj : a = j
        · subst haj; simp [π']
        · simp [π', haj]
      have hm' : (Finset.univ.filter fun a : K => π'.assign a = ∅).card = m := by
        rw [hfilt, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩), hm]
        simp
      obtain ⟨π'', hle'', hprop⟩ := ih π' hanti' hm'
      exact ⟨π'', hle''.trans hle_diss, hprop⟩

/-- **Lemma `structure-of-optimal-solutions`**: when `|K| < |V|`, there exists an optimal
allocation `π` for `CG Min-Sum Dissatisfaction` in which every agent receives a nonempty
antichain in `G`. -/
theorem exists_optimal_nonempty_antichains (G : Digraph V) (hG : IsDAG G)
    (hk : Fintype.card K < Fintype.card V) :
    ∃ π : Allocation V K,
      IsOptimal G π ∧ ∀ i : K, (π.assign i).Nonempty ∧ IsAntichain G (π.assign i) := by
  obtain ⟨π₀, hopt₀⟩ := exists_isOptimal (K := K) G
  obtain ⟨π, hle, hprop⟩ := exists_le_nonempty_antichains G hG hk π₀
  exact ⟨π, isOptimal_iff.mpr fun π' => hle.trans (isOptimal_iff.mp hopt₀ π'), hprop⟩

end StructureOfOptimalSolutions

/-! ### Theorem `th:2agents`: optimal allocation for `k = 2` agents -/

section TwoAgents

variable {V : Type*} [Fintype V]

/-- The set of second-layer sources `S'`: non-source vertices whose incoming arcs all originate
from `sources G` (equivalently, sources of `G - S`). -/
noncomputable def secondLayerSources (G : Digraph V) : Finset V := by
  classical
  exact Finset.univ.filter fun v => ¬ IsSource G v ∧ ∀ u : V, G.Adj u v → IsSource G u

@[simp]
theorem mem_secondLayerSources {G : Digraph V} {v : V} :
    v ∈ secondLayerSources G ↔ ¬ IsSource G v ∧ ∀ u : V, G.Adj u v → IsSource G u := by
  classical simp [secondLayerSources]

/-- The two-agent allocation of Theorem `th:2agents`: assigns `S = sources G` to agent `0` and
`S' = secondLayerSources G` (sources of `G - S`) to agent `1`. -/
noncomputable def twoAgentAllocation (G : Digraph V) : Allocation V (Fin 2) :=
  Allocation.ofLabeling fun v =>
    by classical exact
      if IsSource G v then some 0
      else if ∀ u : V, G.Adj u v → IsSource G u then some 1
      else none

/-- Every non-source vertex of a finite DAG is dominated by some vertex in `secondLayerSources G`
and by some vertex in `sources G`. -/
theorem exists_secondLayerSource_reaching (G : Digraph V) (hG : IsDAG G) {v : V}
    (hv : ¬ IsSource G v) :
    ∃ w : V, w ∈ secondLayerSources G ∧ ReflTransGen G.Adj w v := by
  induction v using hG.wellFounded_transGen.induction with
  | h v ih =>
    by_cases h2 : ∀ u : V, G.Adj u v → IsSource G u
    · exact ⟨v, mem_secondLayerSources.mpr ⟨hv, h2⟩, ReflTransGen.refl⟩
    · push Not at h2
      obtain ⟨u, huv, hu_ns⟩ := h2
      obtain ⟨w, hw, hwu⟩ := ih u (TransGen.single huv) hu_ns
      exact ⟨w, hw, ReflTransGen.tail hwu huv⟩

/-- **Theorem `th:2agents` (goodness)**: for `k = 2` and any preference graph `G`, assigning
`S = sources G` to agent `0` and `S' = sources (G - S)` to agent `1` yields a good allocation. -/
theorem twoAgentAllocation_isGood (G : Digraph V) (hG : IsDAG G) :
    IsGood G (twoAgentAllocation G) := by
  classical
  rw [isGood_iff]
  intro v
  by_cases hs : IsSource G v
  · refine Or.inr ⟨?_, ?_⟩
    · intro u hu
      rw [predClosed_eq_singleton_of_isSource G hs, Finset.mem_singleton] at hu
      subst hu
      simp [twoAgentAllocation, hs]
    · intro u₁ hu₁ u₂ hu₂ _
      rw [Finset.mem_coe, predClosed_eq_singleton_of_isSource G hs, Finset.mem_singleton] at hu₁ hu₂
      exact hu₁.trans hu₂.symm
  · left
    intro i
    obtain ⟨w, hw, hwv⟩ := exists_secondLayerSource_reaching G hG hs
    obtain ⟨hw_ns, hw_in⟩ := mem_secondLayerSources.mp hw
    fin_cases i
    · have hex : ∃ u, G.Adj u w := by
        by_contra hno
        push Not at hno
        exact hw_ns (isSource_iff.mpr hno)
      obtain ⟨u, huw⟩ := hex
      have hu_s : IsSource G u := hw_in u huw
      rw [agentDominates_iff]
      refine ⟨u, ?_, ReflTransGen.head huw hwv⟩
      simp [twoAgentAllocation, hu_s]
    · rw [agentDominates_iff]
      refine ⟨w, ?_, hwv⟩
      simp only [twoAgentAllocation, Allocation.mem_ofLabeling_assign, hw_ns, ↓reduceIte]
      split_ifs
      rfl

/-- **Theorem `th:2agents` (optimality)**: `twoAgentAllocation G` is optimal for
`CG Min-Sum Dissatisfaction` with `k = 2` agents. -/
theorem twoAgentAllocation_isOptimal (G : Digraph V) (hG : IsDAG G) :
    IsOptimal G (twoAgentAllocation G) :=
  (twoAgentAllocation_isGood G hG).isOptimal

/-- Closed form for the optimal two-agent total dissatisfaction: `opt(G, 2) = |sources G|`. -/
theorem twoAgent_lowerBound_eq_card_sources (G : Digraph V) (hG : IsDAG G) :
    lowerBound G (Fin 2) = (sources G).card := by
  classical
  rw [lowerBound]
  have hterm : ∀ v : V, Fintype.card (Fin 2) - (predClosed G v).card =
      if IsSource G v then 1 else 0 := by
    intro v
    simp only [Fintype.card_fin]
    by_cases hs : IsSource G v
    · simp only [hs, ↓reduceIte, predClosed_eq_singleton_of_isSource G hs, Finset.card_singleton]
    · simp only [hs, ↓reduceIte]
      have hex : ∃ u, G.Adj u v := by
        by_contra hno
        push Not at hno
        exact hs (isSource_iff.mpr hno)
      obtain ⟨u, huv⟩ := hex
      have hne : u ≠ v := hG.ne_of_adj huv
      have hsub : ({u, v} : Finset V) ⊆ predClosed G v := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact (mem_predClosed G).mpr (ReflTransGen.single huv)
        · rw [Finset.mem_singleton.mp hx']; exact self_mem_predClosed G v
      have hcard : 2 ≤ (predClosed G v).card := by
        calc
          2 = ({u, v} : Finset V).card := (Finset.card_pair hne).symm
          _ ≤ (predClosed G v).card := Finset.card_le_card hsub
      omega
  simp_rw [hterm]
  exact (card_sources_eq_sum G).symm

/-- For `k = 2` agents on any finite DAG `G`, the minimum total dissatisfaction equals the number
of source vertices of `G`. -/
theorem twoAgent_optDissatisfaction_eq_card_sources (G : Digraph V) (hG : IsDAG G) :
    optDissatisfaction (Fin 2) G = (sources G).card := by
  rw [(twoAgentAllocation_isGood G hG).optDissatisfaction_eq_lowerBound,
    twoAgent_lowerBound_eq_card_sources G hG]

end TwoAgents

end Papers.arxiv_2402_00921
