module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernestine Großmann, Kenneth Langedal,
   Christian Schulz, "Accelerating Reductions Using Graph Neural Networks and a New Concurrent
   Local Search for the Maximum Weight Independent Set Problem", arXiv:2412.14198 (v2),
   https://arxiv.org/abs/2412.14198v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14198.Defs

/-!
# Heavy Set, Critical Set, and Extended Unconfined Reductions (`arXiv:2412.14198v2`)

Formalization of heavy-set, critical-weight independent-set, and extended unconfined data
reduction rules for MWIS from Section 4 of Großmann, Langedal, and Schulz (`arXiv:2412.14198v2`)
on canonical `SimpleGraph` carriers under standard Lean axioms.

## Main declarations

- **Heavy sets & CWIS**: `IsHeavySet`, `heavySetExchange`, `vertexWeight_le_heavySetExchange`,
  `maxIndepWeight_eq_of_isHeavySet`, `IsHeavyPair`, `maxIndepWeight_eq_of_isHeavySet_pair`,
  `maxIndepWeight_eq_of_isHeavySet_triple`, `IsCriticalWeightIndepSet`,
  `IsCriticalWeightIndepSet.isHeavySet`, `maxIndepWeight_eq_of_isCriticalWeightIndepSet`.
- **Extended Unconfined**: `adjSubset`, `IsUnconfinedChild`, `unconfinedResidualSet`,
  `IsSatelliteFrom`, `IsExtendingChild`, `IsUnconfinedContradiction`, `UnconfinedReachable`,
  `mem_of_isMaxWeightIndepSet_of_isSatelliteFrom`, `IsExtendedUnconfined`,
  `maxIndepWeight_eq_deleteVertex_of_isExtendedUnconfined`,
  `isMaxWeightIndepSet_liftDeleteVertex_of_isExtendedUnconfined`,
  `maxIndepWeight_unconfinedResidualSet_of_isIndepSet`.
- **Case 2 boundary witness & strict repair**: `unconfinedCounterexampleGraph`,
  `unconfined_case2_confining_counterexample`, `StrictIsSatelliteFrom`,
  `StrictUnconfinedReachable`, `subset_of_strictUnconfinedReachable`.
- **Positive non-vacuity witnesses**: `heavyWitnessGraph`, `heavyWitnessWeights`,
  `heavyWitness_joint_verification`, `path3_unconfined_positive_witness`.

## Source correspondence & formalization notes

- `41_reduction_rules.tex` (`29–33`, `166–209`) and `43_learn_and_reduce.tex` (`88`).
- In `41_reduction_rules.tex` (lines 198–200, Case 2 of ), the prose
  states that when no further satellites exist, every MWIS containing `v` also contains `S`. Under
  non-strict $\omega(x) \ge \omega(S \cap N(x)) + \omega(\tilde{I}_y)$, Lemma
   and Case 1 deletion hold unconditionally, whereas on the 5-vertex
  positive-weight tree `unconfinedCounterexampleGraph`, `{0, 2}` terminates in Case 2 while
  `{0, 3, 4}` is an MWIS containing `0` with `{0, 2} ⊈ {0, 3, 4}`. Strict satellite inequality
  (`StrictUnconfinedReachable`) repairs Case 2 unconditionally.
-/

public section

namespace Papers.arxiv_2412_14198

open SimpleGraph

variable {V : Type*}

/-! ### 1. General Heavy Set Theory and Exchange Lifting -/

/-- `S` is a **heavy set** in `(G, ω)` if `S` is independent and `ω(C) ≤ ω(N(C) ∩ S)` for all
independent `C ⊆ N(S)`. -/
def IsHeavySet [Fintype V] (G : SimpleGraph V) (ω : V → ℝ) (S : Finset V) : Prop :=
  G.IsIndepSet (S : Set V) ∧ ∀ C : Finset V, C ⊆ G.externalNeighborFinset S →
    G.IsIndepSet (C : Set V) → vertexSetWeight ω C ≤
      vertexSetWeight ω (@Finset.filter V (· ∈ G.externalNeighborFinset C) (Classical.decPred _) S)
lemma isHeavySet_def [Fintype V] (G : SimpleGraph V) (ω : V → ℝ) (S : Finset V) :
    IsHeavySet G ω S = (G.IsIndepSet (S : Set V) ∧ ∀ C : Finset V,
      C ⊆ G.externalNeighborFinset S → G.IsIndepSet (C : Set V) → vertexSetWeight ω C ≤
        vertexSetWeight ω (@Finset.filter V (· ∈ G.externalNeighborFinset C)
          (Classical.decPred _) S)) := by rfl
@[simp, grind =]
lemma isHeavySet_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) (ω : V → ℝ) (S : Finset V) :
    IsHeavySet G ω S ↔ G.IsIndepSet (S : Set V) ∧ ∀ C : Finset V,
      C ⊆ G.externalNeighborFinset S → G.IsIndepSet (C : Set V) →
        vertexSetWeight ω C ≤ vertexSetWeight ω (G.externalNeighborFinset C ∩ S) := by
  rw [isHeavySet_def]
  refine and_congr_right fun _ ↦ forall_congr' fun C ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ ?_
  have heq : @Finset.filter V (· ∈ G.externalNeighborFinset C) (Classical.decPred _) S =
      G.externalNeighborFinset C ∩ S := by ext x; simp [and_comm]
  rw [heq]

/-- Every heavy set is an independent set in `G`. -/
theorem IsHeavySet.isIndepSet [Fintype V] {G : SimpleGraph V} {ω : V → ℝ} {S : Finset V}
    (hS : IsHeavySet G ω S) : G.IsIndepSet (S : Set V) := (isHeavySet_def G ω S ▸ hS).1

/-- The heavy-set exchange operator mapping a candidate finset `J` to `(J \ N(S)) ∪ S`. -/
noncomputable def heavySetExchange [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S J : Finset V) : Finset V := (J \ G.externalNeighborFinset S) ∪ S
lemma heavySetExchange_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S J : Finset V) :
    heavySetExchange G S J = (J \ G.externalNeighborFinset S) ∪ S := by rfl
@[simp, grind =]
lemma mem_heavySetExchange [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S J : Finset V}
    {x : V} : x ∈ heavySetExchange G S J ↔
      (x ∈ J ∧ x ∉ G.externalNeighborFinset S) ∨ x ∈ S := by simp [heavySetExchange_def]

/-- `heavySetExchange G S J` always contains `S`. -/
theorem subset_heavySetExchange [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S J : Finset V) : S ⊆ heavySetExchange G S J :=
  heavySetExchange_def G S J ▸ Finset.subset_union_right

/-- If `S` and `J` are independent in `G`, then `heavySetExchange G S J` is independent in `G`. -/
theorem isIndepSet_heavySetExchange [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {S J : Finset V} (hS : G.IsIndepSet (S : Set V)) (hJ : G.IsIndepSet (J : Set V)) :
    G.IsIndepSet (heavySetExchange G S J : Set V) := by
  rw [heavySetExchange_def, Finset.coe_union, Finset.coe_sdiff]; intro a ha b hb hab hadj
  rcases ha with ⟨haJ, haN⟩ | haS <;> rcases hb with ⟨hbJ, hbN⟩ | hbS
  · exact hJ haJ hbJ hab hadj
  · exact if haS : a ∈ (S : Set V) then hS haS hbS hab hadj else
      haN (G.coe_externalNeighborFinset S ▸
        G.mem_externalNeighborSet_iff.mpr ⟨haS, b, hbS, hadj.symm⟩)
  · exact if hbS : b ∈ (S : Set V) then hS haS hbS hab hadj else
      hbN (G.coe_externalNeighborFinset S ▸
        G.mem_externalNeighborSet_iff.mpr ⟨hbS, a, haS, hadj⟩)
  · exact hS haS hbS hab hadj

/-- Heavy-set exchange inequality: replacing `J ∩ N(S)` by `S` never decreases weight. -/
theorem vertexWeight_le_heavySetExchange [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {ω : V → ℝ} {S J : Finset V} (hS : IsHeavySet G ω S) (hω : ∀ v, 0 ≤ ω v)
    (hJ : G.IsIndepSet (J : Set V)) :
    vertexSetWeight ω J ≤ vertexSetWeight ω (heavySetExchange G S J) := by
  rw [isHeavySet_iff] at hS
  let C : Finset V := J ∩ G.externalNeighborFinset S
  have hCJ : C ⊆ J := Finset.inter_subset_left
  have hNC_sub : G.externalNeighborFinset C ∩ S ⊆ S \ J := fun s hs ↦ by
    obtain ⟨hsN, hsS⟩ := Finset.mem_inter.mp hs
    obtain ⟨_, c, hcC, hadj⟩ := G.mem_externalNeighborFinset_iff.mp hsN
    exact Finset.mem_sdiff.mpr ⟨hsS, fun hsJ ↦ hJ (hCJ hcC) hsJ (G.ne_of_adj hadj) hadj⟩
  have hC_le_SJ : vertexSetWeight ω C ≤ vertexSetWeight ω (S \ J) :=
    (hS.2 C Finset.inter_subset_right (hJ.mono (Finset.coe_subset.mpr hCJ))).trans
      (vertexSetWeight_mono hω hNC_sub)
  have hex_eq : heavySetExchange G S J = (J \ C) ∪ (S \ J) := by
    ext x; simp only [mem_heavySetExchange, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_inter, C]
    exact ⟨fun h ↦ h.elim (fun ⟨hxJ, hxN⟩ ↦ Or.inl ⟨hxJ, fun ⟨_, h'⟩ ↦ hxN h'⟩) (fun hxS ↦
      if hxJ : x ∈ J then Or.inl ⟨hxJ, fun ⟨_, hxN⟩ ↦
        (G.mem_externalNeighborFinset_iff.mp hxN).1 hxS⟩ else Or.inr ⟨hxS, hxJ⟩),
      fun h ↦ h.elim (fun ⟨hxJ, hnot⟩ ↦ Or.inl ⟨hxJ, fun hxN ↦ hnot ⟨hxJ, hxN⟩⟩)
        (fun ⟨hxS, _⟩ ↦ Or.inr hxS)⟩
  have hex_disj : Disjoint (J \ C) (S \ J) := Finset.disjoint_left.mpr fun _ hxJC hxSJ ↦
    (Finset.mem_sdiff.mp hxSJ).2 (Finset.mem_sdiff.mp hxJC).1
  have hJ_wt : vertexSetWeight ω J = vertexSetWeight ω (J \ C) + vertexSetWeight ω C := by
    conv_lhs => rw [← Finset.sdiff_union_of_subset hCJ]
    exact vertexSetWeight_union_disjoint ω Finset.sdiff_disjoint
  rw [hJ_wt, hex_eq, vertexSetWeight_union_disjoint ω hex_disj]; linarith

/-- Every heavy set under nonnegative vertex weights is contained in at least one MWIS of `G`. -/
theorem exists_isMaxWeightIndepSet_subset_of_isHeavySet [Fintype V] {G : SimpleGraph V}
    {ω : V → ℝ} {S : Finset V} (hS : IsHeavySet G ω S) (hω : ∀ v, 0 ≤ ω v) :
    ∃ I : Finset V, G.IsMaxWeightIndepSet ω I ∧ S ⊆ I := by
  classical
  obtain ⟨J, hJ, _⟩ := G.exists_isMaxWeightIndepSet ω
  exact ⟨heavySetExchange G S J, ⟨isIndepSet_heavySetExchange hS.isIndepSet hJ.isIndepSet,
    fun K hK ↦ (hJ.maximum K hK).trans (vertexWeight_le_heavySetExchange hS hω hJ.isIndepSet)⟩,
    subset_heavySetExchange G S J⟩

/-- Including a heavy set `S` and deleting `N[S]` preserves `maxIndepWeight` up to `ω(S)`. -/
theorem maxIndepWeight_eq_of_isHeavySet [Fintype V] {G : SimpleGraph V} {ω : V → ℝ}
    {S : Finset V} [Fintype {x : V // x ∉ G.setClosedNeighborSet (S : Set V)}]
    (hS : IsHeavySet G ω S) (hω : ∀ v, 0 ≤ ω v) :
    G.maxIndepWeight ω = (G.induceCompl (G.setClosedNeighborSet (S : Set V))).maxIndepWeight
      (ω ∘ Subtype.val) + vertexSetWeight ω S :=
  maxIndepWeight_eq_deleteSetClosedNeighborhood_add_of_exists_subset hS.isIndepSet
    (exists_isMaxWeightIndepSet_subset_of_isHeavySet hS hω)

/-- Every MWIS of `G - N[S]` reconstructs via `reconstructIncludeFinset S` to an MWIS of `G`. -/
theorem isMaxWeightIndepSet_reconstructIncludeFinset_of_isHeavySet [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {ω : V → ℝ} {S : Finset V} (hS : IsHeavySet G ω S) (hω : ∀ v, 0 ≤ ω v)
    {I' : Finset {x : V // x ∉ G.setClosedNeighborSet (S : Set V)}}
    (hI' : (G.induceCompl (G.setClosedNeighborSet (S : Set V))).IsMaxWeightIndepSet
      (ω ∘ Subtype.val) I') : G.IsMaxWeightIndepSet ω (reconstructIncludeFinset S I') :=
  isMaxWeightIndepSet_reconstructIncludeFinset_of_exists_subset hS.isIndepSet
    (exists_isMaxWeightIndepSet_subset_of_isHeavySet hS hω) hI'

/-! ### 2. Heavy Set of Size 2, Heavy Set 3, and Critical Weight Independent Set -/

private lemma isIndepSet_pair_iff [DecidableEq V] {G : SimpleGraph V} {u v : V} (huv : u ≠ v) :
    G.IsIndepSet (({u, v} : Finset V) : Set V) ↔ ¬ G.Adj u v := by
  refine ⟨fun h hadj ↦ h (by simp) (by simp) huv hadj, fun hnadj a ha b hb hab hadj ↦ ?_⟩
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    (first | exact hab rfl | exact hnadj hadj | exact hnadj hadj.symm)
/-- Size-2 Heavy Set applicability: distinct `u, v` with a common neighbor and heavy `{u, v}`. -/
def IsHeavyPair [Fintype V] (G : SimpleGraph V) (ω : V → ℝ) (u v : V) : Prop :=
  u ≠ v ∧ (∃ x : V, G.Adj u x ∧ G.Adj v x) ∧
    IsHeavySet G ω (@Insert.insert V (Finset V) (@Finset.instInsert V (Classical.decEq V)) u {v})
lemma isHeavyPair_def [Fintype V] (G : SimpleGraph V) (ω : V → ℝ) (u v : V) :
    IsHeavyPair G ω u v = (u ≠ v ∧ (∃ x : V, G.Adj u x ∧ G.Adj v x) ∧ IsHeavySet G ω
      (@Insert.insert V (Finset V) (@Finset.instInsert V (Classical.decEq V)) u {v})) := by rfl
@[simp, grind =]
lemma isHeavyPair_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) (ω : V → ℝ) (u v : V) :
    IsHeavyPair G ω u v ↔ u ≠ v ∧ ¬ G.Adj u v ∧ (∃ x : V, G.Adj u x ∧ G.Adj v x) ∧
      ∀ C : Finset V, C ⊆ G.externalNeighborFinset {u, v} → G.IsIndepSet (C : Set V) →
        vertexSetWeight ω C ≤ vertexSetWeight ω (G.externalNeighborFinset C ∩ {u, v}) := by
  rw [isHeavyPair_def]
  have hpair : @Insert.insert V (Finset V) (@Finset.instInsert V (Classical.decEq V)) u {v} =
      {u, v} := by cases Subsingleton.elim (Classical.decEq V) ‹DecidableEq V›; rfl
  rw [hpair, isHeavySet_iff]
  exact and_congr_right fun huv ↦ by rw [isIndepSet_pair_iff huv]; tauto
private lemma IsHeavyPair.isHeavySet [Fintype V] [DecidableEq V] {G : SimpleGraph V} {ω : V → ℝ}
    {u v : V} (h : IsHeavyPair G ω u v) : IsHeavySet G ω {u, v} :=
  let h' := (isHeavyPair_iff G ω u v).mp h
  (isHeavySet_iff G ω {u, v}).mpr ⟨(isIndepSet_pair_iff h'.1).mpr h'.2.1, h'.2.2.2⟩
/-- Exact offset formula `α_ω(G) = α_ω(G - N[{u, v}]) + ω(u) + ω(v)` for a size-2 heavy set. -/
theorem maxIndepWeight_eq_of_isHeavySet_pair [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {ω : V → ℝ} {u v : V}
    [Fintype {x : V // x ∉ G.setClosedNeighborSet (({u, v} : Finset V) : Set V)}]
    (huv : u ≠ v) (hS : IsHeavySet G ω {u, v}) (hω : ∀ z, 0 ≤ ω z) :
    G.maxIndepWeight ω = (G.induceCompl (G.setClosedNeighborSet
      (({u, v} : Finset V) : Set V))).maxIndepWeight (ω ∘ Subtype.val) + ω u + ω v := by
  rw [maxIndepWeight_eq_of_isHeavySet hS hω,
    vertexSetWeight_insert ω (Finset.notMem_singleton.mpr huv), vertexSetWeight_singleton,
      add_assoc]
/-- Exact MWIS reconstruction `I' ∪ {u, v}` for a size-2 heavy set `{u, v}`. -/
theorem isMaxWeightIndepSet_reconstruct_of_isHeavySet_pair [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {ω : V → ℝ} {u v : V} (hS : IsHeavySet G ω {u, v}) (hω : ∀ z, 0 ≤ ω z)
    {I' : Finset {x : V // x ∉ G.setClosedNeighborSet (({u, v} : Finset V) : Set V)}}
    (hI' : (G.induceCompl (G.setClosedNeighborSet
      (({u, v} : Finset V) : Set V))).IsMaxWeightIndepSet (ω ∘ Subtype.val) I') :
    G.IsMaxWeightIndepSet ω (reconstructIncludeFinset {u, v} I') :=
  isMaxWeightIndepSet_reconstructIncludeFinset_of_isHeavySet hS hω hI'
/-- Exact offset formula under the `IsHeavyPair` applicability predicate. -/
theorem maxIndepWeight_eq_of_isHeavyPair [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {ω : V → ℝ} {u v : V}
    [Fintype {x : V // x ∉ G.setClosedNeighborSet (({u, v} : Finset V) : Set V)}]
    (h : IsHeavyPair G ω u v) (hω : ∀ z, 0 ≤ ω z) :
    G.maxIndepWeight ω = (G.induceCompl (G.setClosedNeighborSet
      (({u, v} : Finset V) : Set V))).maxIndepWeight (ω ∘ Subtype.val) + ω u + ω v :=
  maxIndepWeight_eq_of_isHeavySet_pair ((isHeavyPair_iff G ω u v).mp h).1 h.isHeavySet hω
/-- Exact MWIS reconstruction `I' ∪ {u, v}` under `IsHeavyPair`. -/
theorem isMaxWeightIndepSet_reconstruct_of_isHeavyPair [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {ω : V → ℝ} {u v : V} (h : IsHeavyPair G ω u v) (hω : ∀ z, 0 ≤ ω z)
    {I' : Finset {x : V // x ∉ G.setClosedNeighborSet (({u, v} : Finset V) : Set V)}}
    (hI' : (G.induceCompl (G.setClosedNeighborSet
      (({u, v} : Finset V) : Set V))).IsMaxWeightIndepSet (ω ∘ Subtype.val) I') :
    G.IsMaxWeightIndepSet ω (reconstructIncludeFinset {u, v} I') :=
  isMaxWeightIndepSet_reconstruct_of_isHeavySet_pair h.isHeavySet hω hI'
/-- Exact offset formula `α_ω(G) = α_ω(G - N[{u, v, w}]) + ω(u) + ω(v) + ω(w)` for Heavy Set 3. -/
theorem maxIndepWeight_eq_of_isHeavySet_triple [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {ω : V → ℝ} {u v w : V}
    [Fintype {x : V // x ∉ G.setClosedNeighborSet (({u, v, w} : Finset V) : Set V)}]
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hS : IsHeavySet G ω {u, v, w})
    (hω : ∀ z, 0 ≤ ω z) :
    G.maxIndepWeight ω = (G.induceCompl (G.setClosedNeighborSet
      (({u, v, w} : Finset V) : Set V))).maxIndepWeight (ω ∘ Subtype.val) + ω u + ω v + ω w := by
  rw [maxIndepWeight_eq_of_isHeavySet hS hω,
    vertexSetWeight_insert ω (by simp [huv, huw] : u ∉ ({v, w} : Finset V)),
    vertexSetWeight_insert ω (Finset.notMem_singleton.mpr hvw), vertexSetWeight_singleton]; ring
/-- Exact MWIS reconstruction `I' ∪ {u, v, w}` for Heavy Set 3. -/
theorem isMaxWeightIndepSet_reconstruct_of_isHeavySet_triple [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {ω : V → ℝ} {u v w : V} (hS : IsHeavySet G ω {u, v, w})
    (hω : ∀ z, 0 ≤ ω z) {I' : Finset {x : V //
      x ∉ G.setClosedNeighborSet (({u, v, w} : Finset V) : Set V)}}
    (hI' : (G.induceCompl (G.setClosedNeighborSet
      (({u, v, w} : Finset V) : Set V))).IsMaxWeightIndepSet (ω ∘ Subtype.val) I') :
    G.IsMaxWeightIndepSet ω (reconstructIncludeFinset {u, v, w} I') :=
  isMaxWeightIndepSet_reconstructIncludeFinset_of_isHeavySet hS hω hI'

/-- `Ic` is a **critical weight independent set** if it maximizes `ω(I) - ω(N(I))` over all
independent finsets `I` of `G`. -/
def IsCriticalWeightIndepSet [Fintype V] (G : SimpleGraph V) (ω : V → ℝ) (Ic : Finset V) : Prop :=
  G.IsIndepSet (Ic : Set V) ∧ ∀ I : Finset V, G.IsIndepSet (I : Set V) →
    vertexSetWeight ω I - vertexSetWeight ω (G.externalNeighborFinset I) ≤
      vertexSetWeight ω Ic - vertexSetWeight ω (G.externalNeighborFinset Ic)
lemma isCriticalWeightIndepSet_def [Fintype V] (G : SimpleGraph V) (ω : V → ℝ) (Ic : Finset V) :
    IsCriticalWeightIndepSet G ω Ic = (G.IsIndepSet (Ic : Set V) ∧ ∀ I : Finset V,
      G.IsIndepSet (I : Set V) →
        vertexSetWeight ω I - vertexSetWeight ω (G.externalNeighborFinset I) ≤
        vertexSetWeight ω Ic - vertexSetWeight ω (G.externalNeighborFinset Ic)) := by rfl
@[simp, grind =]
lemma isCriticalWeightIndepSet_iff [Fintype V] (G : SimpleGraph V) (ω : V → ℝ) (Ic : Finset V) :
    IsCriticalWeightIndepSet G ω Ic ↔ G.IsIndepSet (Ic : Set V) ∧ ∀ I : Finset V,
      G.IsIndepSet (I : Set V) →
        vertexSetWeight ω I - vertexSetWeight ω (G.externalNeighborFinset I) ≤
        vertexSetWeight ω Ic - vertexSetWeight ω (G.externalNeighborFinset Ic) := by rfl
/-- Every finite weighted graph admits a critical weight independent set. -/
theorem exists_isCriticalWeightIndepSet [Fintype V] (G : SimpleGraph V) (ω : V → ℝ) :
    ∃ Ic : Finset V, IsCriticalWeightIndepSet G ω Ic := by
  obtain ⟨Ic, hIc, hmax⟩ := G.indepFinsets.exists_max_image
    (fun I ↦ vertexSetWeight ω I - vertexSetWeight ω (G.externalNeighborFinset I))
    ⟨∅, G.empty_mem_indepFinsets⟩
  exact ⟨Ic, (G.mem_indepFinsets Ic).mp hIc, fun I hI ↦ hmax I ((G.mem_indepFinsets I).mpr hI)⟩
/-- Every critical weight independent set under nonnegative weights is a heavy set. -/
theorem IsCriticalWeightIndepSet.isHeavySet [Fintype V] {G : SimpleGraph V} {ω : V → ℝ}
    {Ic : Finset V} (hIc : IsCriticalWeightIndepSet G ω Ic) (hω : ∀ v, 0 ≤ ω v) :
    IsHeavySet G ω Ic := by
  classical
  rw [isHeavySet_iff]; refine ⟨hIc.1, fun C hC_sub _ ↦ ?_⟩
  let A : Finset V := G.externalNeighborFinset C ∩ Ic
  let I' : Finset V := Ic \ A
  have hsurplus := hIc.2 I' (hIc.1.mono (by rw [Finset.coe_sdiff]; exact Set.sdiff_subset))
  have hI'_wt : vertexSetWeight ω I' = vertexSetWeight ω Ic - vertexSetWeight ω A :=
    vertexSetWeight_sdiff ω Finset.inter_subset_right
  have hN_sub : G.externalNeighborFinset I' ⊆ G.externalNeighborFinset Ic \ C := fun z hz ↦ by
    obtain ⟨_, u, huI', hadj⟩ := G.mem_externalNeighborFinset_iff.mp hz
    obtain ⟨huIc, hunotA⟩ := Finset.mem_sdiff.mp huI'
    have hz_notIc : z ∉ Ic := fun hzIc ↦ hIc.1 huIc hzIc (G.ne_of_adj hadj) hadj
    refine Finset.mem_sdiff.mpr
      ⟨G.mem_externalNeighborFinset_iff.mpr ⟨hz_notIc, u, huIc, hadj⟩, fun hzC ↦ hunotA ?_⟩
    have hu_notC : u ∉ C := fun huC ↦ (G.mem_externalNeighborFinset_iff.mp (hC_sub huC)).1 huIc
    exact Finset.mem_inter.mpr
      ⟨G.mem_externalNeighborFinset_iff.mpr ⟨hu_notC, z, hzC, hadj.symm⟩, huIc⟩
  have hN_wt := (vertexSetWeight_mono hω hN_sub).trans_eq (vertexSetWeight_sdiff ω hC_sub)
  linarith
/-- Exact offset formula for including a critical weight independent set `Ic`. -/
theorem maxIndepWeight_eq_of_isCriticalWeightIndepSet [Fintype V] {G : SimpleGraph V}
    {ω : V → ℝ} {Ic : Finset V} [Fintype {x : V // x ∉ G.setClosedNeighborSet (Ic : Set V)}]
    (hIc : IsCriticalWeightIndepSet G ω Ic) (hω : ∀ v, 0 ≤ ω v) :
    G.maxIndepWeight ω = (G.induceCompl (G.setClosedNeighborSet (Ic : Set V))).maxIndepWeight
      (ω ∘ Subtype.val) + vertexSetWeight ω Ic :=
  maxIndepWeight_eq_of_isHeavySet (hIc.isHeavySet hω) hω
/-- Exact MWIS reconstruction `I' ∪ Ic` for a critical weight independent set `Ic`. -/
theorem isMaxWeightIndepSet_reconstruct_of_isCriticalWeightIndepSet [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {ω : V → ℝ} {Ic : Finset V}
    (hIc : IsCriticalWeightIndepSet G ω Ic) (hω : ∀ v, 0 ≤ ω v)
    {I' : Finset {x : V // x ∉ G.setClosedNeighborSet (Ic : Set V)}}
    (hI' : (G.induceCompl (G.setClosedNeighborSet (Ic : Set V))).IsMaxWeightIndepSet
      (ω ∘ Subtype.val) I') : G.IsMaxWeightIndepSet ω (reconstructIncludeFinset Ic I') :=
  isMaxWeightIndepSet_reconstructIncludeFinset_of_isHeavySet (hIc.isHeavySet hω) hω hI'

/-! ### 3. Extended Unconfined Vertices and Satellite Lemma -/

/-- Subset `S ∩ N(x)` of vertices in `S` adjacent to `x`. -/
noncomputable def adjSubset (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V :=
  @Finset.filter V (G.Adj x) (Classical.decPred _) S
lemma adjSubset_def (G : SimpleGraph V) (S : Finset V) (x : V) :
    adjSubset G S x = @Finset.filter V (G.Adj x) (Classical.decPred _) S := by rfl
@[simp, grind =]
lemma mem_adjSubset {G : SimpleGraph V} {S : Finset V} {x z : V} :
    z ∈ adjSubset G S x ↔ z ∈ S ∧ G.Adj x z := by simp [adjSubset_def]
/-- `x` is a **child** of `S` in `(G, ω)` if `x ∈ N(S)` and `ω(S ∩ N(x)) ≤ ω(x)`. -/
def IsUnconfinedChild (G : SimpleGraph V) (ω : V → ℝ) (S : Finset V) (x : V) : Prop :=
  x ∈ G.externalNeighborSet (S : Set V) ∧ vertexSetWeight ω (adjSubset G S x) ≤ ω x
lemma isUnconfinedChild_def (G : SimpleGraph V) (ω : V → ℝ) (S : Finset V) (x : V) :
    IsUnconfinedChild G ω S x =
      (x ∈ G.externalNeighborSet (S : Set V) ∧ vertexSetWeight ω (adjSubset G S x) ≤ ω x) := by rfl
/-- Residual neighborhood `(N(x) \ {y}) \ N[S]` outside `S` and `y`. -/
def unconfinedResidualSet (G : SimpleGraph V) (S : Finset V) (x y : V) : Set V :=
  (G.neighborSet x \ {y}) \ G.setClosedNeighborSet (S : Set V)
lemma unconfinedResidualSet_def (G : SimpleGraph V) (S : Finset V) (x y : V) :
    unconfinedResidualSet G S x y =
      (G.neighborSet x \ {y}) \ G.setClosedNeighborSet (S : Set V) := by rfl
@[simp, grind =]
lemma mem_unconfinedResidualSet {G : SimpleGraph V} {S : Finset V} {x y z : V} :
    z ∈ unconfinedResidualSet G S x y ↔
      G.Adj x z ∧ z ≠ y ∧ z ∉ G.setClosedNeighborSet (S : Set V) := by
  simp [unconfinedResidualSet_def, and_assoc]
/-- `y` is a **satellite** of `S` from child `x` if `x ∈ N(S)`, `y ∈ N(x) \ N[S]`, and
`ω(S ∩ N(x)) + α_ω(G[(N(x) \ {y}) \ N[S]]) ≤ ω(x)`. -/
def IsSatelliteFrom [Fintype V] (G : SimpleGraph V) (ω : V → ℝ) (S : Finset V) (x y : V) : Prop :=
  let _ : Fintype (unconfinedResidualSet G S x y) := Fintype.ofFinite _
  x ∈ G.externalNeighborSet (S : Set V) ∧
    y ∈ G.neighborSet x \ G.setClosedNeighborSet (S : Set V) ∧
    vertexSetWeight ω (adjSubset G S x) +
      (G.induce (unconfinedResidualSet G S x y)).maxIndepWeight (ω ∘ Subtype.val) ≤ ω x
lemma isSatelliteFrom_def [Fintype V] (G : SimpleGraph V) (ω : V → ℝ) (S : Finset V) (x y : V) :
    IsSatelliteFrom G ω S x y =
      (let _ : Fintype (unconfinedResidualSet G S x y) := Fintype.ofFinite _
       x ∈ G.externalNeighborSet (S : Set V) ∧
         y ∈ G.neighborSet x \ G.setClosedNeighborSet (S : Set V) ∧
         vertexSetWeight ω (adjSubset G S x) +
           (G.induce (unconfinedResidualSet G S x y)).maxIndepWeight
             (ω ∘ Subtype.val) ≤ ω x) := by rfl
/-- Every vertex `x` admitting a satellite of `S` is an unconfined child of `S`. -/
theorem IsSatelliteFrom.isUnconfinedChild [Fintype V] {G : SimpleGraph V} {ω : V → ℝ}
    {S : Finset V} {x y : V} (hsat : IsSatelliteFrom G ω S x y) :
    IsUnconfinedChild G ω S x := by
  let _ : Fintype (unconfinedResidualSet G S x y) := Fintype.ofFinite _
  rw [isSatelliteFrom_def] at hsat; rw [isUnconfinedChild_def]
  have hnn := (G.induce (unconfinedResidualSet G S x y)).nonneg_maxIndepWeight (ω ∘ Subtype.val)
  exact ⟨hsat.1, by linarith [hsat.2.2]⟩
/-- `x` is an **extending child** of `S` if `S` admits at least one satellite via `x`. -/
def IsExtendingChild [Fintype V] (G : SimpleGraph V) (ω : V → ℝ) (S : Finset V) (x : V) : Prop :=
  ∃ y : V, IsSatelliteFrom G ω S x y
lemma isExtendingChild_def [Fintype V] (G : SimpleGraph V) (ω : V → ℝ) (S : Finset V) (x : V) :
    IsExtendingChild G ω S x = ∃ y : V, IsSatelliteFrom G ω S x y := by rfl
/-- Unconfined Case 1 condition: `∃ x ∈ N(S), ω(S ∩ N(x)) + α_ω(G[N(x) \ N[S]]) ≤ ω(x)`. -/
def IsUnconfinedContradiction [Fintype V] (G : SimpleGraph V) (ω : V → ℝ) (S : Finset V) : Prop :=
  ∃ x ∈ G.externalNeighborSet (S : Set V),
    let _ : Fintype (G.neighborSet x \ G.setClosedNeighborSet (S : Set V) : Set V) :=
      Fintype.ofFinite _
    vertexSetWeight ω (adjSubset G S x) +
      (G.induce (G.neighborSet x \ G.setClosedNeighborSet (S : Set V))).maxIndepWeight
        (ω ∘ Subtype.val) ≤ ω x
lemma isUnconfinedContradiction_def [Fintype V] (G : SimpleGraph V) (ω : V → ℝ) (S : Finset V) :
    IsUnconfinedContradiction G ω S = (∃ x ∈ G.externalNeighborSet (S : Set V),
      let _ : Fintype (G.neighborSet x \ G.setClosedNeighborSet (S : Set V) : Set V) :=
        Fintype.ofFinite _
      vertexSetWeight ω (adjSubset G S x) +
        (G.induce (G.neighborSet x \ G.setClosedNeighborSet (S : Set V))).maxIndepWeight
          (ω ∘ Subtype.val) ≤ ω x) := by rfl
private lemma unconfined_child_exchange {G : SimpleGraph V} (ω : V → ℝ) {S I : Finset V} {x : V}
    {U : Set V} [Fintype U] (hI : G.IsIndepSet (I : Set V)) (hSI : S ⊆ I)
    (hx : x ∈ G.externalNeighborSet (S : Set V)) (hU : ∀ z ∈ I, G.Adj x z → z ∉ S → z ∈ U) :
    ∃ I' : Finset V, G.IsIndepSet (I' : Set V) ∧ ¬ (S ⊆ I') ∧
      vertexSetWeight ω I - vertexSetWeight ω I' ≤ vertexSetWeight ω (adjSubset G S x) +
        (G.induce U).maxIndepWeight (ω ∘ Subtype.val) - ω x := by
  classical
  let NxI : Finset V := adjSubset G I x
  let I' : Finset V := insert x (I \ NxI)
  obtain ⟨_, s₀, hs₀S, hadj_sx⟩ := G.mem_externalNeighborSet_iff.mp hx
  have hx_notDiff : x ∉ I \ NxI := fun h ↦
    hI (hSI hs₀S) (Finset.mem_sdiff.mp h).1 (G.ne_of_adj hadj_sx) hadj_sx
  have hI'_ind : G.IsIndepSet (I' : Set V) := by
    rw [Finset.coe_insert, Finset.coe_sdiff]; intro a ha b hb hab hadj
    rcases Set.mem_insert_iff.mp ha with rfl | ⟨haI, haNx⟩ <;>
      rcases Set.mem_insert_iff.mp hb with rfl | ⟨hbI, hbNx⟩
    · exact hab rfl
    · exact hbNx (mem_adjSubset.mpr ⟨hbI, hadj⟩)
    · exact haNx (mem_adjSubset.mpr ⟨haI, hadj.symm⟩)
    · exact hI haI hbI hab hadj
  have hnot_sub : ¬ (S ⊆ I') := fun hsub ↦
    (Finset.mem_insert.mp (hsub hs₀S)).elim (fun h ↦ G.loopless.irrefl s₀ (h ▸ hadj_sx))
      fun h ↦ (Finset.mem_sdiff.mp h).2 (mem_adjSubset.mpr ⟨hSI hs₀S, hadj_sx.symm⟩)
  have hsub_Nx : adjSubset G S x ⊆ NxI := fun z hz ↦
    mem_adjSubset.mpr ⟨hSI (mem_adjSubset.mp hz).1, (mem_adjSubset.mp hz).2⟩
  let R : Finset V := NxI \ adjSubset G S x
  have hNxI_wt : vertexSetWeight ω NxI =
    vertexSetWeight ω (adjSubset G S x) + vertexSetWeight ω R := by
    rw [← Finset.sdiff_union_of_subset hsub_Nx,
      vertexSetWeight_union_disjoint ω Finset.sdiff_disjoint, add_comm]
  let R' : Finset U := Finset.univ.filter fun u : U ↦ u.1 ∈ R
  have hR'_ind : (G.induce U).IsIndepSet (R' : Set U) := fun a ha b hb hab hadj ↦
    hI (mem_adjSubset.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).2).1).1
      (mem_adjSubset.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb).2).1).1
      (fun h ↦ hab (Subtype.ext h)) hadj
  have hR'_map : R'.map ⟨Subtype.val, Subtype.val_injective⟩ = R := by
    ext z; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, R']
    refine ⟨fun ⟨_, hu, hval⟩ ↦ hval ▸ hu, fun hzR ↦ ?_⟩
    obtain ⟨hzNx, hzNotSNx⟩ := Finset.mem_sdiff.mp hzR
    obtain ⟨hzI, hzAdj⟩ := mem_adjSubset.mp hzNx
    exact ⟨⟨z, hU z hzI hzAdj (fun hzS ↦ hzNotSNx (mem_adjSubset.mpr ⟨hzS, hzAdj⟩))⟩, hzR, rfl⟩
  have hR_le : vertexSetWeight ω R ≤ (G.induce U).maxIndepWeight (ω ∘ Subtype.val) := by
    rw [← hR'_map, vertexSetWeight_map]; exact vertexSetWeight_le_maxIndepWeight hR'_ind
  have hI'_wt : vertexSetWeight ω I' = ω x + (vertexSetWeight ω I - vertexSetWeight ω NxI) := by
    rw [vertexSetWeight_insert ω hx_notDiff,
      vertexSetWeight_sdiff ω fun _ hz ↦ (mem_adjSubset.mp hz).1]
  exact ⟨I', hI'_ind, hnot_sub, by linarith⟩

/-- Satellite lemma: if `S` lies in every MWIS of `(G, ω)`, so does any satellite `y` of `S`. -/
theorem mem_of_isMaxWeightIndepSet_of_isSatelliteFrom [Fintype V] {G : SimpleGraph V}
    {ω : V → ℝ} {S : Finset V} {x y : V}
    (hall : ∀ J : Finset V, G.IsMaxWeightIndepSet ω J → S ⊆ J) (hsat : IsSatelliteFrom G ω S x y)
    {I : Finset V} (hI : G.IsMaxWeightIndepSet ω I) : y ∈ I := by
  let _ : Fintype (unconfinedResidualSet G S x y) := Fintype.ofFinite _
  rw [isSatelliteFrom_def] at hsat; by_contra hyI
  have hSI : S ⊆ I := hall I hI
  have hU : ∀ z ∈ I, G.Adj x z → z ∉ S → z ∈ unconfinedResidualSet G S x y := fun z hzI hadj hS ↦
    mem_unconfinedResidualSet.mpr ⟨hadj, fun hzy ↦ hyI (hzy ▸ hzI), fun hzCl ↦
      ((G.mem_setClosedNeighborSet (S : Set V) z).mp hzCl).elim hS fun ⟨s, hsS, hadj_sz⟩ ↦
        hI.isIndepSet (hSI hsS) hzI (G.ne_of_adj hadj_sz) hadj_sz⟩
  obtain ⟨I', hI'_ind, hnot_sub, hdiff⟩ := unconfined_child_exchange ω hI.isIndepSet hSI hsat.1 hU
  exact hnot_sub (hall I' ⟨hI'_ind, fun K hK ↦ (hI.maximum K hK).trans (by linarith [hsat.2.2])⟩)

/-- Under the Case 1 contradiction condition on `S`, `S` cannot lie in every MWIS of `(G, ω)`. -/
theorem not_forall_isMaxWeightIndepSet_subset_of_isUnconfinedContradiction [Fintype V]
    {G : SimpleGraph V} {ω : V → ℝ} {S : Finset V} (hcontra : IsUnconfinedContradiction G ω S) :
    ¬ (∀ I : Finset V, G.IsMaxWeightIndepSet ω I → S ⊆ I) := by
  rw [isUnconfinedContradiction_def] at hcontra; obtain ⟨x, hx, hineq⟩ := hcontra
  let _ : Fintype (G.neighborSet x \ G.setClosedNeighborSet (S : Set V) : Set V) :=
    Fintype.ofFinite _
  intro hall; obtain ⟨I, hI, _⟩ := G.exists_isMaxWeightIndepSet ω
  have hSI : S ⊆ I := hall I hI
  have hU : ∀ z ∈ I, G.Adj x z → z ∉ S →
      z ∈ G.neighborSet x \ G.setClosedNeighborSet (S : Set V) := fun z hzI hadj hzNotS ↦
    ⟨hadj, fun hzCl ↦ ((G.mem_setClosedNeighborSet (S : Set V) z).mp hzCl).elim hzNotS
      fun ⟨s, hsS, hadj_sz⟩ ↦ hI.isIndepSet (hSI hsS) hzI (G.ne_of_adj hadj_sz) hadj_sz⟩
  obtain ⟨I', hI'_ind, hnot_sub, hdiff⟩ := unconfined_child_exchange ω hI.isIndepSet hSI hx hU
  exact hnot_sub (hall I' ⟨hI'_ind, fun K hK ↦ (hI.maximum K hK).trans (by linarith)⟩)

/-- Inductive reachability of candidate confining sets `S` from `{v}` via satellite extensions. -/
inductive UnconfinedReachable [Fintype V] (G : SimpleGraph V) (ω : V → ℝ) (v : V) :
    Finset V → Prop
  | base : UnconfinedReachable G ω v {v}
  | step {S Y S' : Finset V} {x : V} : UnconfinedReachable G ω v S → Y.Nonempty →
      (∀ y ∈ Y, IsSatelliteFrom G ω S x y) → (S' : Set V) = (S : Set V) ∪ (Y : Set V) →
      UnconfinedReachable G ω v S'

/-- Convenience constructor for `UnconfinedReachable.step` on `S ∪ Y`. -/
theorem UnconfinedReachable.step_union [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {ω : V → ℝ} {v x : V} {S Y : Finset V} (hS : UnconfinedReachable G ω v S)
    (hY : Y.Nonempty) (hsat : ∀ y ∈ Y, IsSatelliteFrom G ω S x y) :
    UnconfinedReachable G ω v (S ∪ Y) :=
  UnconfinedReachable.step hS hY hsat (Finset.coe_union S Y)

/-- If `v` belongs to every MWIS, every `UnconfinedReachable` set `S` is independent and in every
MWIS of `(G, ω)`. -/
theorem forall_subset_and_isIndepSet_of_unconfinedReachable [Fintype V] {G : SimpleGraph V}
    {ω : V → ℝ} {v : V} {S : Finset V} (hreach : UnconfinedReachable G ω v S)
    (hv : ∀ I : Finset V, G.IsMaxWeightIndepSet ω I → v ∈ I) :
    (∀ I : Finset V, G.IsMaxWeightIndepSet ω I → S ⊆ I) ∧ G.IsIndepSet (S : Set V) := by
  induction hreach with
  | base => exact ⟨fun I hI ↦ Finset.singleton_subset_iff.mpr (hv I hI), by simp [IsIndepSet]⟩
  | @step S₁ Y S' x _ _ hsat hS' ih =>
    have hall : ∀ I : Finset V, G.IsMaxWeightIndepSet ω I → S' ⊆ I := fun I hI z hz ↦
      (hS' ▸ Finset.mem_coe.mpr hz).elim (fun hzS ↦ ih.1 I hI hzS)
        fun hzY ↦ mem_of_isMaxWeightIndepSet_of_isSatelliteFrom ih.1 (hsat z hzY) hI
    obtain ⟨I₀, hI₀, _⟩ := G.exists_isMaxWeightIndepSet ω
    exact ⟨hall, hI₀.isIndepSet.mono (Finset.coe_subset.mpr (hall I₀ hI₀))⟩

/-- `v` is **extended unconfined** if some reachable `S` fails independence or triggers Case 1. -/
def IsExtendedUnconfined [Fintype V] (G : SimpleGraph V) (ω : V → ℝ) (v : V) : Prop :=
  ∃ S : Finset V, UnconfinedReachable G ω v S ∧
    (¬ G.IsIndepSet (S : Set V) ∨ IsUnconfinedContradiction G ω S)
lemma isExtendedUnconfined_def [Fintype V] (G : SimpleGraph V) (ω : V → ℝ) (v : V) :
    IsExtendedUnconfined G ω v = (∃ S : Finset V, UnconfinedReachable G ω v S ∧
      (¬ G.IsIndepSet (S : Set V) ∨ IsUnconfinedContradiction G ω S)) := by rfl

/-- Every extended unconfined vertex `v` can be omitted from at least one MWIS of `(G, ω)`. -/
theorem exists_isMaxWeightIndepSet_notMem_of_isExtendedUnconfined [Fintype V]
    {G : SimpleGraph V} {ω : V → ℝ} {v : V} (hunconf : IsExtendedUnconfined G ω v) :
    ∃ I : Finset V, G.IsMaxWeightIndepSet ω I ∧ v ∉ I := by
  by_contra! hall; obtain ⟨S, hreach, hnind | hcase1⟩ := hunconf
  · exact hnind (forall_subset_and_isIndepSet_of_unconfinedReachable hreach hall).2
  · exact not_forall_isMaxWeightIndepSet_subset_of_isUnconfinedContradiction hcase1
      (forall_subset_and_isIndepSet_of_unconfinedReachable hreach hall).1

/-- Extended Unconfined reduction offset: `α_ω(G) = α_ω(G - v)`. -/
theorem maxIndepWeight_eq_deleteVertex_of_isExtendedUnconfined [Fintype V]
    {G : SimpleGraph V} {ω : V → ℝ} {v : V} [Fintype {x : V // x ≠ v}]
    (hunconf : IsExtendedUnconfined G ω v) :
    G.maxIndepWeight ω = (G.deleteVertex v).maxIndepWeight (ω ∘ Subtype.val) :=
  maxIndepWeight_eq_deleteVertex_of_exists_notMem
    (exists_isMaxWeightIndepSet_notMem_of_isExtendedUnconfined hunconf)

/-- Extended Unconfined reconstruction: every MWIS of `G - v` lifts to an MWIS of `G`. -/
theorem isMaxWeightIndepSet_liftDeleteVertex_of_isExtendedUnconfined [Fintype V]
    {G : SimpleGraph V} {ω : V → ℝ} {v : V} (hunconf : IsExtendedUnconfined G ω v)
    {I' : Finset {x : V // x ≠ v}}
    (hI' : (G.deleteVertex v).IsMaxWeightIndepSet (ω ∘ Subtype.val) I') :
    G.IsMaxWeightIndepSet ω (liftDeleteVertex I') :=
  isMaxWeightIndepSet_liftDeleteVertex_of_exists_notMem
    (exists_isMaxWeightIndepSet_notMem_of_isExtendedUnconfined hunconf) hI'

/-- When `N(x) \ N[S]` is an independent finset `F` and `0 ≤ ω`, the residual MWIS weight on
`(N(x) \ {y}) \ N[S]` for `y ∈ F` equals `ω(F) - ω(y)`. -/
theorem maxIndepWeight_unconfinedResidualSet_of_isIndepSet [Finite V] {G : SimpleGraph V}
    {ω : V → ℝ} {S F : Finset V} {x y : V}
    (hF : (F : Set V) = G.neighborSet x \ G.setClosedNeighborSet (S : Set V)) (hy : y ∈ F)
    (hind : G.IsIndepSet (G.neighborSet x \ G.setClosedNeighborSet (S : Set V)))
    (hω : ∀ z, 0 ≤ ω z) :
    let _ : Fintype (unconfinedResidualSet G S x y) := Fintype.ofFinite _
    (G.induce (unconfinedResidualSet G S x y)).maxIndepWeight (ω ∘ Subtype.val) =
      vertexSetWeight ω F - ω y := by
  dsimp only
  let _ : Fintype (unconfinedResidualSet G S x y) := Fintype.ofFinite _
  classical
  let U := unconfinedResidualSet G S x y
  have huniv_mwis : (G.induce U).IsMaxWeightIndepSet (ω ∘ Subtype.val) Finset.univ :=
    ⟨fun a _ b _ hab hadj ↦
      hind ⟨(mem_unconfinedResidualSet.mp a.2).1, (mem_unconfinedResidualSet.mp a.2).2.2⟩
        ⟨(mem_unconfinedResidualSet.mp b.2).1, (mem_unconfinedResidualSet.mp b.2).2.2⟩
        (fun h ↦ hab (Subtype.ext h)) hadj,
      fun J _ ↦ vertexSetWeight_mono (ω := ω ∘ Subtype.val) (fun u ↦ hω u.1) (Finset.subset_univ J)⟩
  have hmap : (Finset.univ : Finset U).map ⟨Subtype.val, Subtype.val_injective⟩ = F.erase y := by
    ext z; simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk,
      Finset.mem_erase, U]
    have hzF : z ∈ F ↔ G.Adj x z ∧ z ∉ G.setClosedNeighborSet (S : Set V) := by
      rw [← Finset.mem_coe, hF, Set.mem_sdiff, mem_neighborSet]
    exact ⟨fun ⟨⟨_, hw⟩, rfl⟩ ↦ ⟨(mem_unconfinedResidualSet.mp hw).2.1,
      hzF.mpr ⟨(mem_unconfinedResidualSet.mp hw).1, (mem_unconfinedResidualSet.mp hw).2.2⟩⟩,
      fun ⟨hzy, hz_mem⟩ ↦ ⟨⟨z, mem_unconfinedResidualSet.mpr
        ⟨(hzF.mp hz_mem).1, hzy, (hzF.mp hz_mem).2⟩⟩, rfl⟩⟩
  rw [← huniv_mwis.vertexSetWeight_eq_maxIndepWeight, ← vertexSetWeight_erase ω hy, ← hmap,
    vertexSetWeight_map]; rfl

/-! ### 4. Case 2 Confining Boundary Witness and Sharp Strict Repair -/

/-- Edge finset `{s(0, 1), s(1, 2), s(2, 3), s(2, 4)}` of the 5-vertex Case 2 counterexample. -/
def unconfinedCounterexampleEdges : Finset (Sym2 (Fin 5)) := {s(0, 1), s(1, 2), s(2, 3), s(2, 4)}
lemma unconfinedCounterexampleEdges_def :
    unconfinedCounterexampleEdges = {s(0, 1), s(1, 2), s(2, 3), s(2, 4)} := by rfl

/-- Concrete 5-vertex tree on `Fin 5` witnessing the Case 2 non-strict confining boundary. -/
def unconfinedCounterexampleGraph : SimpleGraph (Fin 5) :=
  SimpleGraph.fromEdgeSet (unconfinedCounterexampleEdges : Set (Sym2 (Fin 5)))
lemma unconfinedCounterexampleGraph_def : unconfinedCounterexampleGraph =
    SimpleGraph.fromEdgeSet (unconfinedCounterexampleEdges : Set (Sym2 (Fin 5))) := by rfl

/-- Decidability of adjacency on `unconfinedCounterexampleGraph`. -/
instance instDecidableRelUnconfinedCounterexampleAdj :
    DecidableRel unconfinedCounterexampleGraph.Adj := fun u v ↦
  decidable_of_iff (s(u, v) ∈ unconfinedCounterexampleEdges ∧ u ≠ v) (by
    rw [unconfinedCounterexampleGraph_def, fromEdgeSet_adj, Finset.mem_coe])

/-- Strictly positive vertex weights `![5, 5, 3, 2, 2]` on `Fin 5`. -/
def unconfinedCounterexampleWeights : Fin 5 → ℝ := ![5, 5, 3, 2, 2]
lemma unconfinedCounterexampleWeights_def :
    unconfinedCounterexampleWeights = ![5, 5, 3, 2, 2] := by rfl

private lemma maxIndepWeight_eq_zero_of_isEmpty {W : Type*} [Fintype W] [IsEmpty W]
    (H : SimpleGraph W) (ω' : W → ℝ) : H.maxIndepWeight ω' = 0 := by
  obtain ⟨I, _, hmax⟩ := H.exists_isMaxWeightIndepSet ω'
  rw [← hmax, Finset.eq_empty_of_isEmpty I, vertexSetWeight_empty]

private lemma vertexWeight_counterexample_le_nine (J : Finset (Fin 5))
    (hJ : unconfinedCounterexampleGraph.IsIndepSet (J : Set (Fin 5))) :
    vertexSetWeight unconfinedCounterexampleWeights J ≤ 9 := by
  have hnn : ∀ v : Fin 5, 0 ≤ unconfinedCounterexampleWeights v :=
    fun v ↦ by fin_cases v <;> norm_num [unconfinedCounterexampleWeights_def]
  by_cases h1 : (1 : Fin 5) ∈ J
  · have hsub : J ⊆ {1, 3, 4} := fun x hx ↦ by
      fin_cases x
      · exact absurd (by decide : unconfinedCounterexampleGraph.Adj 0 1) (hJ hx h1 (by decide))
      · simp
      · exact absurd (by decide : unconfinedCounterexampleGraph.Adj 1 2) (hJ h1 hx (by decide))
      · simp
      · simp
    refine (vertexSetWeight_mono hnn hsub).trans ?_; rw [vertexSetWeight_insert _ (by decide),
      vertexSetWeight_insert _ (by decide), vertexSetWeight_singleton]
    norm_num [unconfinedCounterexampleWeights_def]
  · by_cases h2 : (2 : Fin 5) ∈ J
    · have hsub : J ⊆ {0, 2} := fun x hx ↦ by
        fin_cases x
        · simp
        · exact absurd hx h1
        · simp
        · exact absurd (by decide : unconfinedCounterexampleGraph.Adj 2 3) (hJ h2 hx (by decide))
        · exact absurd (by decide : unconfinedCounterexampleGraph.Adj 2 4) (hJ h2 hx (by decide))
      refine (vertexSetWeight_mono hnn hsub).trans ?_; rw [vertexSetWeight_insert _ (by decide),
        vertexSetWeight_singleton]; norm_num [unconfinedCounterexampleWeights_def]
    · have hsub : J ⊆ {0, 3, 4} := fun x hx ↦ by fin_cases x <;> simp_all
      refine (vertexSetWeight_mono hnn hsub).trans ?_; rw [vertexSetWeight_insert _ (by decide),
        vertexSetWeight_insert _ (by decide), vertexSetWeight_singleton]
      norm_num [unconfinedCounterexampleWeights_def]

/-- Case-2 boundary counterexample on `Fin 5`: `{0, 2}` terminates in Case 2, yet `{0, 3, 4}` is
an MWIS containing `0` and omitting `2`. -/
theorem unconfined_case2_confining_counterexample :
    let G := unconfinedCounterexampleGraph; let ω := unconfinedCounterexampleWeights
    HasPositiveWeights ω ∧ IsSatelliteFrom G ω {0} 1 2 ∧ UnconfinedReachable G ω 0 {0, 2} ∧
      G.IsIndepSet (({0, 2} : Finset (Fin 5)) : Set (Fin 5)) ∧
      ¬ IsUnconfinedContradiction G ω {0, 2} ∧ (∀ x y : Fin 5, ¬ IsSatelliteFrom G ω {0, 2} x y) ∧
      G.IsMaxWeightIndepSet ω {0, 3, 4} ∧ (0 : Fin 5) ∈ ({0, 3, 4} : Finset (Fin 5)) ∧
      ¬ (({0, 2} : Finset (Fin 5)) ⊆ {0, 3, 4}) := by
  classical
  let G := unconfinedCounterexampleGraph; let ω := unconfinedCounterexampleWeights
  have hpos : HasPositiveWeights ω := (hasPositiveWeights_iff ω).mpr fun v ↦ by
    fin_cases v <;> norm_num [ω, unconfinedCounterexampleWeights_def]
  have hsat02 : IsSatelliteFrom G ω {0} 1 2 := by
    rw [isSatelliteFrom_def]
    refine ⟨G.mem_externalNeighborSet_iff.mpr ⟨by decide, 0, by simp, by decide⟩,
      ⟨by decide, ?_⟩, ?_⟩
    · rw [G.mem_setClosedNeighborSet]; push Not; exact ⟨by decide, fun u hu ↦ by
        rw [Finset.mem_coe, Finset.mem_singleton] at hu; subst hu; decide⟩
    · have hempty : IsEmpty (unconfinedResidualSet G {0} 1 2) := ⟨fun ⟨z, hz⟩ ↦ by
        rw [mem_unconfinedResidualSet, G.mem_setClosedNeighborSet] at hz; fin_cases z
        · exact hz.2.2 (Or.inl (by simp))
        · exact G.loopless.irrefl 1 hz.1
        · exact hz.2.1 rfl
        · exact absurd hz.1 (by decide)
        · exact absurd hz.1 (by decide)⟩
      have hf0 : adjSubset G {0} 1 = {0} := by ext z; rw [mem_adjSubset]; fin_cases z <;> decide
      have h0 := @maxIndepWeight_eq_zero_of_isEmpty _ (Fintype.ofFinite _) hempty
        (G.induce (unconfinedResidualSet G {0} 1 2)) (ω ∘ Subtype.val)
      rw [h0, hf0, vertexSetWeight_singleton]; norm_num [ω, unconfinedCounterexampleWeights_def]
  have hreach : UnconfinedReachable G ω 0 {0, 2} := by
    simpa using UnconfinedReachable.step_union
      (UnconfinedReachable.base (G := G) (ω := ω) (v := 0)) (Finset.singleton_nonempty 2)
      (x := 1) (fun y hy ↦ (Finset.mem_singleton.mp hy) ▸ hsat02)
  have hno_child : ∀ x : Fin 5, ¬ IsUnconfinedChild G ω {0, 2} x := fun x hch ↦ by
    rw [isUnconfinedChild_def] at hch
    have hx_not := (G.mem_externalNeighborSet_iff.mp hch.1).1; have hx_wt := hch.2
    have hf1 : adjSubset G {0, 2} 1 = {0, 2} := by
      ext z; rw [mem_adjSubset]; fin_cases z <;> decide
    have hf3 : adjSubset G {0, 2} 3 = {2} := by ext z; rw [mem_adjSubset]; fin_cases z <;> decide
    have hf4 : adjSubset G {0, 2} 4 = {2} := by ext z; rw [mem_adjSubset]; fin_cases z <;> decide
    have hw02 : vertexSetWeight ω {0, 2} = 8 := by
      rw [vertexSetWeight_insert _ (by decide), vertexSetWeight_singleton]
      norm_num [ω, unconfinedCounterexampleWeights_def]
    rcases (by fin_cases x <;> simp : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) with
      rfl | rfl | rfl | rfl | rfl
    · exact hx_not (by simp)
    · rw [hf1, hw02] at hx_wt; norm_num [ω, unconfinedCounterexampleWeights_def] at hx_wt
    · exact hx_not (by simp)
    · rw [hf3, vertexSetWeight_singleton] at hx_wt
      norm_num [ω, unconfinedCounterexampleWeights_def] at hx_wt
    · rw [hf4, vertexSetWeight_singleton] at hx_wt
      norm_num [ω, unconfinedCounterexampleWeights_def] at hx_wt
  have hno_contra : ¬ IsUnconfinedContradiction G ω {0, 2} := by
    rw [isUnconfinedContradiction_def]; rintro ⟨x, hx_ext, hx_ineq⟩
    let U : Set (Fin 5) := G.neighborSet x \
      G.setClosedNeighborSet (({0, 2} : Finset (Fin 5)) : Set (Fin 5))
    have hnn := @SimpleGraph.nonneg_maxIndepWeight _ ℝ (Fintype.ofFinite _) _ _
      (G.induce U) (ω ∘ Subtype.val)
    exact hno_child x ((isUnconfinedChild_def G ω {0, 2} x).symm ▸ ⟨hx_ext, by linarith⟩)
  have hmwis034 : G.IsMaxWeightIndepSet ω {0, 3, 4} := by
    refine ⟨fun a ha b hb hab hadj ↦ ?_, fun J hJ ↦ ?_⟩
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        (first | exact hab rfl | exact absurd hadj (by decide))
    · have hle := vertexWeight_counterexample_le_nine J hJ
      rw [vertexSetWeight_insert _ (by decide), vertexSetWeight_insert _ (by decide),
        vertexSetWeight_singleton]; norm_num [ω, unconfinedCounterexampleWeights_def]; exact hle
  refine ⟨hpos, hsat02, hreach, (isIndepSet_pair_iff (by decide)).mpr (by decide), hno_contra,
    fun x _ hsat ↦ hno_child x hsat.isUnconfinedChild, hmwis034, by simp, fun hsub ↦ ?_⟩
  have h2 : (2 : Fin 5) ∈ ({0, 3, 4} : Finset (Fin 5)) := hsub (by simp); simp at h2

/-- Strict satellite relation with `< ω x` in place of `≤ ω x` for unconditional Case 2. -/
def StrictIsSatelliteFrom [Fintype V] (G : SimpleGraph V) (ω : V → ℝ) (S : Finset V)
    (x y : V) : Prop :=
  let _ : Fintype (unconfinedResidualSet G S x y) := Fintype.ofFinite _
  x ∈ G.externalNeighborSet (S : Set V) ∧
    y ∈ G.neighborSet x \ G.setClosedNeighborSet (S : Set V) ∧
    vertexSetWeight ω (adjSubset G S x) +
      (G.induce (unconfinedResidualSet G S x y)).maxIndepWeight (ω ∘ Subtype.val) < ω x
lemma strictIsSatelliteFrom_def [Fintype V] (G : SimpleGraph V) (ω : V → ℝ) (S : Finset V)
    (x y : V) : StrictIsSatelliteFrom G ω S x y =
      (let _ : Fintype (unconfinedResidualSet G S x y) := Fintype.ofFinite _
       x ∈ G.externalNeighborSet (S : Set V) ∧
         y ∈ G.neighborSet x \ G.setClosedNeighborSet (S : Set V) ∧
         vertexSetWeight ω (adjSubset G S x) +
           (G.induce (unconfinedResidualSet G S x y)).maxIndepWeight
             (ω ∘ Subtype.val) < ω x) := by rfl

/-- If `I` is an MWIS with `S ⊆ I`, any strict satellite `y` of `S` satisfies `y ∈ I`. -/
theorem mem_of_isMaxWeightIndepSet_of_strictIsSatelliteFrom [Fintype V] {G : SimpleGraph V}
    {ω : V → ℝ} {S I : Finset V} {x y : V}
    (hI : G.IsMaxWeightIndepSet ω I) (hSI : S ⊆ I) (hsat : StrictIsSatelliteFrom G ω S x y) :
    y ∈ I := by
  let _ : Fintype (unconfinedResidualSet G S x y) := Fintype.ofFinite _
  rw [strictIsSatelliteFrom_def] at hsat; by_contra hyI
  have hU : ∀ z ∈ I, G.Adj x z → z ∉ S → z ∈ unconfinedResidualSet G S x y := fun z hzI hadj hS ↦
    mem_unconfinedResidualSet.mpr ⟨hadj, fun hzy ↦ hyI (hzy ▸ hzI), fun hzCl ↦
      ((G.mem_setClosedNeighborSet (S : Set V) z).mp hzCl).elim hS fun ⟨s, hsS, hadj_sz⟩ ↦
        hI.isIndepSet (hSI hsS) hzI (G.ne_of_adj hadj_sz) hadj_sz⟩
  obtain ⟨I', hI'_ind, _, hdiff⟩ := unconfined_child_exchange ω hI.isIndepSet hSI hsat.1 hU
  exact (by linarith [hsat.2.2] : vertexSetWeight ω I < vertexSetWeight ω I').not_ge
    (hI.maximum I' hI'_ind)

/-- Inductive satellite reachability under the strict inequality `StrictIsSatelliteFrom`. -/
inductive StrictUnconfinedReachable [Fintype V] (G : SimpleGraph V) (ω : V → ℝ) (v : V) :
    Finset V → Prop
  | base : StrictUnconfinedReachable G ω v {v}
  | step {S Y S' : Finset V} {x : V} : StrictUnconfinedReachable G ω v S → Y.Nonempty →
      (∀ y ∈ Y, StrictIsSatelliteFrom G ω S x y) → (S' : Set V) = (S : Set V) ∪ (Y : Set V) →
      StrictUnconfinedReachable G ω v S'

/-- Sharp Case 2 repair: if `S` is strictly reachable from `{v}`, every MWIS with `v` has `S`. -/
theorem subset_of_strictUnconfinedReachable [Fintype V] {G : SimpleGraph V} {ω : V → ℝ}
    {v : V} {S I : Finset V} (hreach : StrictUnconfinedReachable G ω v S)
    (hI : G.IsMaxWeightIndepSet ω I) (hvI : v ∈ I) : S ⊆ I := by
  induction hreach with
  | base => exact Finset.singleton_subset_iff.mpr hvI
  | @step S₁ Y S' x _ _ hsat hS' ih =>
    exact fun z hz ↦ (hS' ▸ Finset.mem_coe.mpr hz).elim (fun hzS ↦ ih hzS)
      fun hzY ↦ mem_of_isMaxWeightIndepSet_of_strictIsSatelliteFrom hI ih (hsat z hzY)

/-! ### 5. Positive Non-Vacuity Witnesses for Heavy Sets, CWIS, and Unconfined -/

/-- Complete bipartite graph $K_{3,2}$ between `{0, 1, 2}` and `{3, 4}` on `Fin 5`. -/
def heavyWitnessGraph : SimpleGraph (Fin 5) :=
  SimpleGraph.fromEdgeSet
    ({s(0, 3), s(0, 4), s(1, 3), s(1, 4), s(2, 3), s(2, 4)} : Set (Sym2 (Fin 5)))
lemma heavyWitnessGraph_def : heavyWitnessGraph = SimpleGraph.fromEdgeSet
    ({s(0, 3), s(0, 4), s(1, 3), s(1, 4), s(2, 3), s(2, 4)} : Set (Sym2 (Fin 5))) := by rfl

/-- Decidability of adjacency in `heavyWitnessGraph`. -/
instance instDecidableRelHeavyWitnessAdj : DecidableRel heavyWitnessGraph.Adj := fun u v ↦
  decidable_of_iff (s(u, v) ∈ ({s(0, 3), s(0, 4), s(1, 3), s(1, 4), s(2, 3), s(2, 4)} :
    Finset (Sym2 (Fin 5))) ∧ u ≠ v) (by rw [heavyWitnessGraph_def, fromEdgeSet_adj]; simp)

/-- Strictly positive weights `![3, 3, 3, 2, 2]` on `heavyWitnessGraph`. -/
def heavyWitnessWeights : Fin 5 → ℝ := ![3, 3, 3, 2, 2]
lemma heavyWitnessWeights_def : heavyWitnessWeights = ![3, 3, 3, 2, 2] := by rfl

/-- Joint non-vacuity witness for `HasPositiveWeights`, `IsHeavyPair` (`{0, 1}`), size-3
`IsHeavySet` (`{0, 1, 2}`), nonempty `IsCriticalWeightIndepSet` (`{0, 1, 2}`), and exact
`maxIndepWeight = 9` on $K_{3,2}$. -/
theorem heavyWitness_joint_verification :
    HasPositiveWeights heavyWitnessWeights ∧
      IsHeavyPair heavyWitnessGraph heavyWitnessWeights 0 1 ∧
      IsHeavySet heavyWitnessGraph heavyWitnessWeights {0, 1, 2} ∧
      IsCriticalWeightIndepSet heavyWitnessGraph heavyWitnessWeights {0, 1, 2} ∧
      heavyWitnessGraph.maxIndepWeight heavyWitnessWeights = 9 := by
  classical
  let G := heavyWitnessGraph; let ω := heavyWitnessWeights
  have hpos : HasPositiveWeights ω := (hasPositiveWeights_iff ω).mpr fun v ↦ by
    fin_cases v <;> norm_num [ω, heavyWitnessWeights_def]
  have hcwis : IsCriticalWeightIndepSet G ω {0, 1, 2} := by
    rw [isCriticalWeightIndepSet_iff]
    refine ⟨fun a ha b hb hab hadj ↦ ?_, fun I hI ↦ ?_⟩
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        (first | exact hab rfl | exact absurd hadj (by decide))
    · have hN012 : G.externalNeighborFinset {0, 1, 2} = {3, 4} := by
        ext x; rw [mem_externalNeighborFinset_iff]; fin_cases x <;> decide
      have hw012 : vertexSetWeight ω {0, 1, 2} -
          vertexSetWeight ω (G.externalNeighborFinset {0, 1, 2}) = 5 := by
        rw [hN012, vertexSetWeight_insert _ (by decide), vertexSetWeight_insert _ (by decide),
          vertexSetWeight_singleton, vertexSetWeight_insert _ (by decide),
            vertexSetWeight_singleton]
        norm_num [ω, heavyWitnessWeights_def]
      rw [hw012]
      by_cases h34 : (3 : Fin 5) ∈ I ∨ (4 : Fin 5) ∈ I
      · have hsub : I ⊆ {3, 4} := fun x hx ↦ by
          rcases h34 with h3 | h4 <;> fin_cases x <;> dsimp
          · exact absurd (by decide : G.Adj 3 0) (hI h3 hx (by decide))
          · exact absurd (by decide : G.Adj 3 1) (hI h3 hx (by decide))
          · exact absurd (by decide : G.Adj 3 2) (hI h3 hx (by decide))
          · simp
          · simp
          · exact absurd (by decide : G.Adj 4 0) (hI h4 hx (by decide))
          · exact absurd (by decide : G.Adj 4 1) (hI h4 hx (by decide))
          · exact absurd (by decide : G.Adj 4 2) (hI h4 hx (by decide))
          · simp
          · simp
        have hle : vertexSetWeight ω I ≤ 4 := (vertexSetWeight_mono hpos.nonneg hsub).trans_eq <| by
          rw [vertexSetWeight_insert _ (by decide), vertexSetWeight_singleton]
          norm_num [ω, heavyWitnessWeights_def]
        have hnn : 0 ≤ vertexSetWeight ω (G.externalNeighborFinset I) := by
          rw [vertexSetWeight_def]; exact Finset.sum_nonneg fun x _ ↦ hpos.nonneg x
        linarith
      · have hsub : I ⊆ {0, 1, 2} := fun x hx ↦ by fin_cases x <;> simp_all
        rcases I.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
        · simp [vertexSetWeight_empty]
        · have hv₀sub : v₀ = 0 ∨ v₀ = 1 ∨ v₀ = 2 := by simpa using hsub hv₀
          have hN_sub : ({3, 4} : Finset (Fin 5)) ⊆ G.externalNeighborFinset I := by
            intro z hz
            refine G.mem_externalNeighborFinset_iff.mpr ⟨fun hzI ↦ ?_, v₀, hv₀, ?_⟩
            · have hz012 : z = 0 ∨ z = 1 ∨ z = 2 := by simpa using hsub hzI
              rcases hz012 with rfl | rfl | rfl <;> simp at hz
            · rcases Finset.mem_insert.mp hz with rfl | hz4
              · rcases hv₀sub with rfl | rfl | rfl <;> decide
              · rw [Finset.mem_singleton.mp hz4]
                rcases hv₀sub with rfl | rfl | rfl <;> decide
          have hleI : vertexSetWeight ω I ≤ 9 :=
            (vertexSetWeight_mono hpos.nonneg hsub).trans_eq <| by
            rw [vertexSetWeight_insert _ (by decide), vertexSetWeight_insert _ (by decide),
              vertexSetWeight_singleton]
            norm_num [ω, heavyWitnessWeights_def]
          have hgeN : 4 ≤ vertexSetWeight ω (G.externalNeighborFinset I) :=
            le_of_eq_of_le (by
              rw [vertexSetWeight_insert _ (by decide), vertexSetWeight_singleton]
              norm_num [ω, heavyWitnessWeights_def]) (vertexSetWeight_mono hpos.nonneg hN_sub)
          linarith
  have hheavy3 : IsHeavySet G ω {0, 1, 2} := hcwis.isHeavySet hpos.nonneg
  have hheavy2 : IsHeavyPair G ω 0 1 := by
    rw [isHeavyPair_iff]
    refine ⟨by decide, by decide, ⟨3, by decide, by decide⟩, fun C hC _ ↦ ?_⟩
    have hN01 : G.externalNeighborFinset {0, 1} = {3, 4} := by
      ext x; rw [mem_externalNeighborFinset_iff]; fin_cases x <;> decide
    rcases C.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
    · simp only [vertexSetWeight_def]
      exact Finset.sum_nonneg fun x _ ↦ hpos.nonneg x
    · have hc34 : c = 3 ∨ c = 4 := by
        have hcN := hN01 ▸ hC hc; simpa using hcN
      have h01sub : ({0, 1} : Finset (Fin 5)) ⊆ G.externalNeighborFinset C ∩ {0, 1} :=
        fun z hz ↦ Finset.mem_inter.mpr ⟨G.mem_externalNeighborFinset_iff.mpr
          ⟨fun hzC ↦ by
            have hz34 : z ∈ ({3, 4} : Finset (Fin 5)) := hN01 ▸ hC hzC
            fin_cases z <;> simp at hz hz34,
            c, hc, by
              have hz01 : z = 0 ∨ z = 1 := by simpa using hz
              rcases hc34 with rfl | rfl <;> rcases hz01 with rfl | rfl <;> decide⟩, hz⟩
      have hleC : vertexSetWeight ω C ≤ 4 :=
        (vertexSetWeight_mono hpos.nonneg (hN01 ▸ hC)).trans_eq <| by
          rw [vertexSetWeight_insert _ (by decide), vertexSetWeight_singleton]
          norm_num [ω, heavyWitnessWeights_def]
      have hge01 : 6 ≤ vertexSetWeight ω (G.externalNeighborFinset C ∩ {0, 1}) :=
        le_of_eq_of_le (by
          rw [vertexSetWeight_insert _ (by decide), vertexSetWeight_singleton]
          norm_num [ω, heavyWitnessWeights_def]) (vertexSetWeight_mono hpos.nonneg h01sub)
      linarith
  have hmax : G.maxIndepWeight ω = 9 := by
    let S : Finset (Fin 5) := {0, 1, 2}
    have heq := maxIndepWeight_eq_of_isCriticalWeightIndepSet (Ic := S) hcwis hpos.nonneg
    have : IsEmpty {x : Fin 5 // x ∉ G.setClosedNeighborSet (S : Set (Fin 5))} :=
      ⟨fun ⟨x, hx⟩ ↦ hx ((G.mem_setClosedNeighborSet _ _).mpr <| by
        fin_cases x <;> dsimp [S]
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
        · exact Or.inr ⟨0, by simp, by decide⟩
        · exact Or.inr ⟨0, by simp, by decide⟩)⟩
    have h0 := maxIndepWeight_eq_zero_of_isEmpty
      (G.induceCompl (G.setClosedNeighborSet (S : Set (Fin 5)))) (ω ∘ Subtype.val)
    rw [heq, h0, zero_add]
    dsimp only [S]
    rw [vertexSetWeight_insert _ (by decide), vertexSetWeight_insert _ (by decide),
      vertexSetWeight_singleton]
    norm_num [ω, heavyWitnessWeights_def]
  exact ⟨hpos, hheavy2, hheavy3, hcwis, hmax⟩

/-- Positive non-vacuity witness on `pathGraph 3`: with `![1, 3, 1]`, vertex `0` reaches `{0, 2}`
under `StrictUnconfinedReachable` and satisfies `IsExtendedUnconfined`; with `![2, 3, 2]`,
`{0, 2}` is strictly reachable and satisfies Case 2 (`{0, 2} ⊆ I` for the MWIS `I = {0, 2}`). -/
theorem path3_unconfined_positive_witness :
    HasPositiveWeights (![1, 3, 1] : Fin 3 → ℝ) ∧
      IsExtendedUnconfined (pathGraph 3) ![1, 3, 1] 0 ∧
      (pathGraph 3).maxIndepWeight (![1, 3, 1] : Fin 3 → ℝ) = 3 ∧
      HasPositiveWeights (![2, 3, 2] : Fin 3 → ℝ) ∧
      StrictUnconfinedReachable (pathGraph 3) ![2, 3, 2] 0 {0, 2} ∧
      (pathGraph 3).IsMaxWeightIndepSet (![2, 3, 2] : Fin 3 → ℝ) {0, 2} := by
  classical
  let G := pathGraph 3; let ω₁ : Fin 3 → ℝ := ![1, 3, 1]; let ω₂ : Fin 3 → ℝ := ![2, 3, 2]
  have hpos1 : HasPositiveWeights ω₁ := (hasPositiveWeights_iff ω₁).mpr fun v ↦ by
    fin_cases v <;> norm_num [ω₁]
  have hpos2 : HasPositiveWeights ω₂ := (hasPositiveWeights_iff ω₂).mpr fun v ↦ by
    fin_cases v <;> norm_num [ω₂]
  have hsat_step : ∀ (ω : Fin 3 → ℝ), ω 0 ≤ ω 1 → (ω 0 < ω 1 → StrictIsSatelliteFrom G ω {0} 1 2) ∧
      IsSatelliteFrom G ω {0} 1 2 := by
    intro ω hle
    have hemp : IsEmpty (unconfinedResidualSet G {0} 1 2) := ⟨fun ⟨z, hz⟩ ↦ by
      rw [mem_unconfinedResidualSet, G.mem_setClosedNeighborSet] at hz; fin_cases z
      · exact hz.2.2 (Or.inl (by simp))
      · exact G.loopless.irrefl 1 hz.1
      · exact hz.2.1 rfl⟩
    have hf : adjSubset G {0} 1 = {0} := by ext z; rw [mem_adjSubset]; fin_cases z <;> decide
    have h0 := @maxIndepWeight_eq_zero_of_isEmpty _ (Fintype.ofFinite _) hemp
      (G.induce (unconfinedResidualSet G {0} 1 2)) (ω ∘ Subtype.val)
    have hex1 : (1 : Fin 3) ∈ G.externalNeighborSet (({0} : Finset (Fin 3)) : Set (Fin 3)) :=
      G.mem_externalNeighborSet_iff.mpr ⟨by decide, 0, by simp, by decide⟩
    have h2mem : (2 : Fin 3) ∈
        G.neighborSet 1 \ G.setClosedNeighborSet (({0} : Finset (Fin 3)) : Set (Fin 3)) :=
      ⟨by decide, fun hcl ↦ ((G.mem_setClosedNeighborSet _ _).mp hcl).elim (by decide)
        fun ⟨s, hs, hadj⟩ ↦ by
          have hs0 : s = 0 := by simpa using hs
          subst hs0; exact absurd hadj (by decide)⟩
    refine ⟨fun hlt ↦ ?_, ?_⟩
    · rw [strictIsSatelliteFrom_def]; refine ⟨hex1, h2mem, ?_⟩
      rw [h0, hf, vertexSetWeight_singleton, add_zero]; exact hlt
    · rw [isSatelliteFrom_def]; refine ⟨hex1, h2mem, ?_⟩
      rw [h0, hf, vertexSetWeight_singleton, add_zero]; exact hle
  have hreach1 : UnconfinedReachable G ω₁ 0 {0, 2} := by
    simpa using UnconfinedReachable.step_union
      (UnconfinedReachable.base (G := G) (ω := ω₁) (v := 0)) (Finset.singleton_nonempty 2)
      (x := 1) fun y hy ↦ (Finset.mem_singleton.mp hy) ▸ (hsat_step ω₁ (by norm_num [ω₁])).2
  have hcontra1 : IsUnconfinedContradiction G ω₁ {0, 2} := by
    rw [isUnconfinedContradiction_def]
    refine ⟨1, G.mem_externalNeighborSet_iff.mpr ⟨by decide, 0, by simp, by decide⟩, ?_⟩
    have hemp : IsEmpty (G.neighborSet 1 \ G.setClosedNeighborSet
        (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) : Set (Fin 3)) := ⟨fun ⟨z, hz⟩ ↦ by
      rw [Set.mem_sdiff, mem_neighborSet, G.mem_setClosedNeighborSet] at hz
      fin_cases z
      · exact hz.2 (Or.inl (by simp))
      · exact G.loopless.irrefl 1 hz.1
      · exact hz.2 (Or.inl (by simp))⟩
    have h0 := @maxIndepWeight_eq_zero_of_isEmpty _ (Fintype.ofFinite _) hemp
      (G.induce (G.neighborSet 1 \ G.setClosedNeighborSet
        (({0, 2} : Finset (Fin 3)) : Set (Fin 3)))) (ω₁ ∘ Subtype.val)
    have hf : adjSubset G {0, 2} 1 = {0, 2} := by
      ext z; rw [mem_adjSubset]; fin_cases z <;> decide
    dsimp only; rw [h0, hf, vertexSetWeight_insert _ (by decide), vertexSetWeight_singleton,
      add_zero]
    norm_num [ω₁]
  have hunconf1 : IsExtendedUnconfined G ω₁ 0 := ⟨{0, 2}, hreach1, Or.inr hcontra1⟩
  have hmax1 : G.maxIndepWeight ω₁ = 3 := by
    have h1_mwis : G.IsMaxWeightIndepSet ω₁ {1} := by
      refine ⟨by simp [IsIndepSet], fun J hJ ↦ ?_⟩
      rw [vertexSetWeight_singleton]
      by_cases h1J : (1 : Fin 3) ∈ J
      · have hsub : J ⊆ {1} := fun z hz ↦ by
          fin_cases z <;> dsimp
          · exact absurd (by decide : G.Adj 1 0) (hJ h1J hz (by decide))
          · simp
          · exact absurd (by decide : G.Adj 1 2) (hJ h1J hz (by decide))
        exact (vertexSetWeight_mono hpos1.nonneg hsub).trans_eq (vertexSetWeight_singleton ω₁ 1)
      · have hsub : J ⊆ {0, 2} := fun z hz ↦ by fin_cases z <;> simp_all
        have hle := vertexSetWeight_mono hpos1.nonneg hsub
        rw [vertexSetWeight_insert _ (by decide), vertexSetWeight_singleton] at hle
        norm_num [ω₁] at hle ⊢; linarith
    simpa [ω₁] using h1_mwis.vertexSetWeight_eq_maxIndepWeight.symm
  have hreach2 : StrictUnconfinedReachable G ω₂ 0 {0, 2} := by
    simpa using StrictUnconfinedReachable.step
      (StrictUnconfinedReachable.base (G := G) (ω := ω₂) (v := 0)) (Finset.singleton_nonempty 2)
      (x := 1) (fun y hy ↦ (Finset.mem_singleton.mp hy) ▸ (hsat_step ω₂ (by norm_num [ω₂])).1
        (by norm_num [ω₂])) (Finset.coe_union {0} {2})
  have hmwis2 : G.IsMaxWeightIndepSet ω₂ {0, 2} := by
    refine ⟨fun a ha b hb hab hadj ↦ ?_, fun J hJ ↦ ?_⟩
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        (first | exact hab rfl | exact absurd hadj (by decide))
    · rw [vertexSetWeight_insert _ (by decide), vertexSetWeight_singleton]
      by_cases h1J : (1 : Fin 3) ∈ J
      · have hsub : J ⊆ {1} := fun z hz ↦ by
          fin_cases z <;> dsimp
          · exact absurd (by decide : G.Adj 1 0) (hJ h1J hz (by decide))
          · simp
          · exact absurd (by decide : G.Adj 1 2) (hJ h1J hz (by decide))
        have hle :=
          (vertexSetWeight_mono hpos2.nonneg hsub).trans_eq (vertexSetWeight_singleton ω₂ 1)
        norm_num [ω₂] at hle ⊢; linarith
      · have hsub : J ⊆ {0, 2} := fun z hz ↦ by fin_cases z <;> simp_all
        have hle := vertexSetWeight_mono hpos2.nonneg hsub
        rw [vertexSetWeight_insert _ (by decide), vertexSetWeight_singleton] at hle
        norm_num [ω₂] at hle ⊢; linarith
  exact ⟨hpos1, hunconf1, hmax1, hpos2, hreach2, hmwis2⟩

end Papers.arxiv_2412_14198
