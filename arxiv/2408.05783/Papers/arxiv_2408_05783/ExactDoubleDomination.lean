module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Behtoei, Rozhin Zarifian, "Exact double
   domination in subdivision, Mycielskian and middle graphs", arXiv:2408.05783,
   https://arxiv.org/abs/2408.05783v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Behtoei and Rozhin Zarifian,
"Exact double domination in subdivision, Mycielskian and middle graphs",
arXiv:2408.05783 (v1), https://arxiv.org/abs/2408.05783v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2408_05783/README.md.
-/

public import Papers.arxiv_2408_05783.DominationHierarchy

/-!
# Exact Double Domination, Induced Matchings, Paths, and Cycles

Core predicate, structural properties, induced-matching and equal-cardinality theorems, and exact
double domination characterizations for stars, paths, and cycles, formalizing the remainder of
Section 1 of Ali Behtoei and Rozhin Zarifian, *Exact double domination in subdivision, Mycielskian
and middle graphs* (arXiv:2408.05783v1).

## Main declarations

- **Exact double domination**:
  - Core predicate and characterizations: `Papers.arxiv_2408_05783.IsExactDoubleDominatingSet`,
    `Papers.arxiv_2408_05783.isExactDoubleDominatingSet_iff_ncard`,
    `Papers.arxiv_2408_05783.isExactDoubleDominatingSet_coe_iff`,
    `Papers.arxiv_2408_05783.isExactDoubleDominatingSet_iff_mem_and_notMem`,
    `Papers.arxiv_2408_05783.isExactDoubleDominatingSet_iso_image_iff`,
    `Papers.arxiv_2408_05783.isExactDoubleDominatingSet_iso_preimage_iff`,
    `Papers.arxiv_2408_05783.exists_isExactDoubleDominatingSet_iso_iff`.
  - Universal/isolated pair constructors, obstruction lemmas, and clique bound:
    `Papers.arxiv_2408_05783.isExactDoubleDominatingSet_pair_of_isUniversal`,
    `Papers.arxiv_2408_05783.isExactDoubleDominatingSet_compl_pair_of_isIsolated`,
    `Papers.arxiv_2408_05783.IsExactDoubleDominatingSet.not_isIsolated`,
    `Papers.arxiv_2408_05783.not_exists_isExactDoubleDominatingSet_of_isIsolated`,
    `Papers.arxiv_2408_05783.not_exists_isExactDoubleDominatingSet_compl_of_isUniversal`,
    `Papers.arxiv_2408_05783.IsExactDoubleDominatingSet.ncard_inter_le_two_of_isClique`.
- **Induced matchings and equal cardinality**:
  - `Papers.arxiv_2408_05783.IsExactDoubleDominatingSet.existsUnique_adj_mem`,
    `Papers.arxiv_2408_05783.IsExactDoubleDominatingSet.isMatching_induce`,
    `Papers.arxiv_2408_05783.IsExactDoubleDominatingSet.isPairedDominatingSet`,
    `Papers.arxiv_2408_05783.IsExactDoubleDominatingSet.even_ncard`,
    `Papers.arxiv_2408_05783.ncard_eq_of_isExactDoubleDominatingSet`,
    `Papers.arxiv_2408_05783.card_eq_of_isExactDoubleDominatingSet_coe`.
- **Stars, paths, and cycles**:
  - `Papers.arxiv_2408_05783.not_exists_isExactDoubleDominatingSet_cycleGraph_four`,
    `Papers.arxiv_2408_05783.not_exists_isExactDoubleDominatingSet_completeBipartiteGraph_unit`,
    `Papers.arxiv_2408_05783.exists_isExactDoubleDominatingSet_pathGraph_iff`,
    `Papers.arxiv_2408_05783.ncard_of_isExactDoubleDominatingSet_pathGraph`,
    `Papers.arxiv_2408_05783.exists_isExactDoubleDominatingSet_cycleGraph_iff`,
    `Papers.arxiv_2408_05783.ncard_of_isExactDoubleDominatingSet_cycleGraph`.

## Source correspondence

- Section 1 exact double domination definition and examples (`main.tex`, lines 98–101):
  `IsExactDoubleDominatingSet`, `not_exists_isExactDoubleDominatingSet_cycleGraph_four`,
  `not_exists_isExactDoubleDominatingSet_completeBipartiteGraph_unit`.
- `\label{Matching}` (`main.tex`, lines 106–109):
  `IsExactDoubleDominatingSet.isMatching_induce`, `ncard_eq_of_isExactDoubleDominatingSet`.
- `\label{PnCn}` (`main.tex`, lines 111–116):
  `exists_isExactDoubleDominatingSet_pathGraph_iff`,
  `ncard_of_isExactDoubleDominatingSet_pathGraph`,
  `exists_isExactDoubleDominatingSet_cycleGraph_iff`,
  `ncard_of_isExactDoubleDominatingSet_cycleGraph`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_05783

open SimpleGraph

/-! ### 1. Neighborhood Helpers -/

section Helpers

variable {V W : Type*}

private lemma closedNeighborSet_inter_of_notMem' (G : SimpleGraph V) {v : V} {D : Set V}
    (hv : v ∉ D) : G.closedNeighborSet v ∩ D = G.neighborSet v ∩ D := by
  ext w
  simp only [Set.mem_inter_iff, mem_closedNeighborSet, mem_neighborSet]
  exact ⟨fun ⟨hw, hwD⟩ ↦ ⟨hw.resolve_left fun h ↦ hv (h ▸ hwD), hwD⟩,
    fun ⟨hadj, hwD⟩ ↦ ⟨Or.inr hadj, hwD⟩⟩

private lemma closedNeighborSet_inter_of_mem' (G : SimpleGraph V) {v : V} {D : Set V}
    (hv : v ∈ D) : G.closedNeighborSet v ∩ D = insert v (G.neighborSet v ∩ D) := by
  ext w
  simp only [Set.mem_inter_iff, mem_closedNeighborSet, Set.mem_insert_iff, mem_neighborSet]
  exact ⟨fun ⟨hw, hwD⟩ ↦ hw.elim Or.inl fun hadj ↦ Or.inr ⟨hadj, hwD⟩,
    fun hw ↦ hw.elim (fun h ↦ ⟨Or.inl h, h ▸ hv⟩) fun ⟨hadj, hwD⟩ ↦ ⟨Or.inr hadj, hwD⟩⟩

private lemma mem_closedNeighborFinset_comm [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (u v : V) : v ∈ G.closedNeighborFinset u ↔ u ∈ G.closedNeighborFinset v := by
  simp only [mem_closedNeighborFinset, eq_comm, adj_comm]

private lemma iso_encard_closedNeighborSet_inter' {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) (D : Set V) :
    (H.closedNeighborSet (e v) ∩ e '' D).encard = (G.closedNeighborSet v ∩ D).encard := by
  rw [← e.image_closedNeighborSet, ← Set.image_inter e.injective, e.injective.encard_image]

private lemma encard_closedNeighborSet_inter_coe' [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (v : V) (D : Finset V) :
    (G.closedNeighborSet v ∩ (D : Set V)).encard = ((G.closedNeighborFinset v ∩ D).card : ℕ∞) := by
  rw [← coe_closedNeighborFinset, ← Finset.coe_inter, Set.encard_coe_eq_coe_finsetCard]

end Helpers

/-! ### 2. Exact Double Domination and Structural API -/

section ExactDoubleDomination

variable {V W : Type*}

/-- A vertex subset `D` is an **exact doubly dominating set** (also called an **efficient doubly
dominating set**) of `G` if every vertex `v` of `G` is dominated by exactly two vertices of `D`,
that is, $|N_G[v] \cap D| = 2$. -/
def IsExactDoubleDominatingSet (G : SimpleGraph V) (D : Set V) : Prop :=
  ∀ v : V, (G.closedNeighborSet v ∩ D).encard = 2

lemma isExactDoubleDominatingSet_def (G : SimpleGraph V) (D : Set V) :
    IsExactDoubleDominatingSet G D = ∀ v : V, (G.closedNeighborSet v ∩ D).encard = 2 := rfl

-- `@[simp]` omitted so `isExactDoubleDominatingSet_empty_iff` stays in `simpNF`.
@[grind =]
lemma isExactDoubleDominatingSet_iff (G : SimpleGraph V) (D : Set V) :
    IsExactDoubleDominatingSet G D ↔ ∀ v : V, (G.closedNeighborSet v ∩ D).encard = 2 := Iff.rfl

lemma isExactDoubleDominatingSet_iff_exists_pair (G : SimpleGraph V) (D : Set V) :
    IsExactDoubleDominatingSet G D ↔
      ∀ v : V, ∃ u w, u ≠ w ∧ G.closedNeighborSet v ∩ D = {u, w} := by
  simp only [isExactDoubleDominatingSet_iff, Set.encard_eq_two]

lemma IsExactDoubleDominatingSet.isDoubleDominatingSet {G : SimpleGraph V} {D : Set V}
    (h : IsExactDoubleDominatingSet G D) : IsDoubleDominatingSet G D :=
  fun v ↦ (h v).ge

lemma IsExactDoubleDominatingSet.isKDominatingSet_two {G : SimpleGraph V} {D : Set V}
    (h : IsExactDoubleDominatingSet G D) : IsKDominatingSet G 2 D :=
  h.isDoubleDominatingSet.isKDominatingSet_two

lemma IsExactDoubleDominatingSet.isDominatingSet {G : SimpleGraph V} {D : Set V}
    (h : IsExactDoubleDominatingSet G D) : G.IsDominatingSet D :=
  h.isDoubleDominatingSet.isDominatingSet

lemma IsExactDoubleDominatingSet.isPerfectKDominatingSet_two {G : SimpleGraph V} {D : Set V}
    (h : IsExactDoubleDominatingSet G D) : IsPerfectKDominatingSet G 2 D :=
  fun v hv ↦ by simpa [closedNeighborSet_inter_of_notMem' G hv] using h v

@[simp]
lemma isExactDoubleDominatingSet_empty_iff (G : SimpleGraph V) :
    IsExactDoubleDominatingSet G ∅ ↔ IsEmpty V := by
  refine ⟨fun h ↦ ⟨fun v ↦ ?_⟩, fun _ v ↦ isEmptyElim v⟩
  have hv := h v
  simp at hv

lemma not_isExactDoubleDominatingSet_empty [Nonempty V] (G : SimpleGraph V) :
    ¬ IsExactDoubleDominatingSet G ∅ := by
  simp

lemma isExactDoubleDominatingSet_iff_ncard [Finite V] (G : SimpleGraph V) (D : Set V) :
    IsExactDoubleDominatingSet G D ↔ ∀ v : V, (G.closedNeighborSet v ∩ D).ncard = 2 := by
  simp only [isExactDoubleDominatingSet_iff]
  refine forall_congr' fun v ↦ ?_
  rw [← (Set.toFinite _).cast_ncard_eq, ← Nat.cast_ofNat, Nat.cast_inj]

lemma IsExactDoubleDominatingSet.ncard_closedNeighborSet_inter [Finite V] {G : SimpleGraph V}
    {D : Set V} (h : IsExactDoubleDominatingSet G D) (v : V) :
    (G.closedNeighborSet v ∩ D).ncard = 2 :=
  (isExactDoubleDominatingSet_iff_ncard G D).mp h v

lemma IsExactDoubleDominatingSet.two_le_ncard [Finite V] [Nonempty V] {G : SimpleGraph V}
    {D : Set V} (h : IsExactDoubleDominatingSet G D) : 2 ≤ D.ncard := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact (h.ncard_closedNeighborSet_inter v).symm.trans_le
    (Set.ncard_le_ncard Set.inter_subset_right)

lemma isExactDoubleDominatingSet_coe_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (D : Finset V) :
    IsExactDoubleDominatingSet G (D : Set V) ↔
      ∀ v : V, (G.closedNeighborFinset v ∩ D).card = 2 := by
  rw [isExactDoubleDominatingSet_iff]
  exact forall_congr' fun v ↦ by rw [encard_closedNeighborSet_inter_coe']; norm_cast

lemma isExactDoubleDominatingSet_iso_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (D : Set V) :
    IsExactDoubleDominatingSet H (e '' D) ↔ IsExactDoubleDominatingSet G D := by
  simp only [isExactDoubleDominatingSet_iff]
  refine ⟨fun h v ↦ by simpa [iso_encard_closedNeighborSet_inter' e] using h (e v),
    fun h w ↦ ?_⟩
  obtain ⟨v, rfl⟩ := e.surjective w
  simpa [iso_encard_closedNeighborSet_inter' e] using h v

lemma isExactDoubleDominatingSet_iso_preimage_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (D : Set W) :
    IsExactDoubleDominatingSet G (e ⁻¹' D) ↔ IsExactDoubleDominatingSet H D := by
  rw [← isExactDoubleDominatingSet_iso_image_iff e (e ⁻¹' D), e.surjective.image_preimage]

lemma exists_isExactDoubleDominatingSet_iso_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    (∃ D, IsExactDoubleDominatingSet G D) ↔ ∃ D, IsExactDoubleDominatingSet H D :=
  ⟨fun ⟨D, hD⟩ ↦ ⟨e '' D, (isExactDoubleDominatingSet_iso_image_iff e D).mpr hD⟩,
    fun ⟨D, hD⟩ ↦ ⟨e ⁻¹' D, (isExactDoubleDominatingSet_iso_preimage_iff e D).mpr hD⟩⟩

/-- Any two distinct universal vertices of `G` form an exact doubly dominating set of `G`. -/
theorem isExactDoubleDominatingSet_pair_of_isUniversal {G : SimpleGraph V} {u v : V}
    (huv : u ≠ v) (hu : G.IsUniversal u) (hv : G.IsUniversal v) :
    IsExactDoubleDominatingSet G {u, v} := by
  intro w
  have hsub : ({u, v} : Set V) ⊆ G.closedNeighborSet w := by
    intro x hx
    by_cases hxw : x = w
    · exact hxw ▸ self_mem_closedNeighborSet G x
    · rcases Set.mem_insert_iff.mp hx with rfl | hxv
      · exact Or.inr (hu hxw).symm
      · rw [Set.mem_singleton_iff.mp hxv] at hxw ⊢
        exact Or.inr (hv hxw).symm
  rw [Set.inter_eq_right.mpr hsub, Set.encard_pair huv]

/-- Any two distinct isolated vertices of `G` form an exact doubly dominating set in the
complement graph `Gᶜ`. -/
theorem isExactDoubleDominatingSet_compl_pair_of_isIsolated {G : SimpleGraph V} {u v : V}
    (huv : u ≠ v) (hu : G.IsIsolated u) (hv : G.IsIsolated v) :
    IsExactDoubleDominatingSet Gᶜ {u, v} :=
  isExactDoubleDominatingSet_pair_of_isUniversal huv
    (isUniversal_compl_iff_isIsolated.mpr hu) (isUniversal_compl_iff_isIsolated.mpr hv)

/-- A graph admitting an exact doubly dominating set has no isolated vertices. -/
theorem IsExactDoubleDominatingSet.not_isIsolated {G : SimpleGraph V} {D : Set V}
    (hD : IsExactDoubleDominatingSet G D) (v : V) : ¬ G.IsIsolated v := by
  intro hv
  have hsub : G.closedNeighborSet v ∩ D ⊆ {v} := by
    rintro w ⟨hw, _⟩
    exact hw.elim id fun hadj ↦ absurd hadj (hv w)
  have hle := (hD v).symm.trans_le ((Set.encard_le_encard hsub).trans_eq (Set.encard_singleton v))
  norm_num at hle

/-- If `G` has an isolated vertex, then `G` admits no exact doubly dominating set. -/
theorem not_exists_isExactDoubleDominatingSet_of_isIsolated {G : SimpleGraph V} {v : V}
    (hv : G.IsIsolated v) : ¬ ∃ D, IsExactDoubleDominatingSet G D :=
  fun ⟨_, hD⟩ ↦ hD.not_isIsolated v hv

/-- If `G` has a universal vertex, then its complement `Gᶜ` admits no exact doubly dominating
set. -/
theorem not_exists_isExactDoubleDominatingSet_compl_of_isUniversal {G : SimpleGraph V} {v : V}
    (hv : G.IsUniversal v) : ¬ ∃ D, IsExactDoubleDominatingSet Gᶜ D :=
  not_exists_isExactDoubleDominatingSet_of_isIsolated (isIsolated_compl_iff_isUniversal.mpr hv)

/-- Every clique of `G` contains at most two vertices of any exact doubly dominating set of `G`. -/
theorem IsExactDoubleDominatingSet.encard_inter_le_two_of_isClique {G : SimpleGraph V}
    {D C : Set V} (hD : IsExactDoubleDominatingSet G D) (hC : G.IsClique C) :
    (D ∩ C).encard ≤ 2 := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · simp
  · have hsub : D ∩ C ⊆ G.closedNeighborSet v ∩ D := by
      rintro w ⟨hwD, hwC⟩
      refine ⟨?_, hwD⟩
      by_cases hwv : w = v
      · exact Or.inl hwv
      · exact Or.inr (hC hv hwC (Ne.symm hwv))
    exact (Set.encard_le_encard hsub).trans_eq (hD v)

/-- In a finite graph, every clique contains at most two vertices of any exact doubly dominating
set. -/
theorem IsExactDoubleDominatingSet.ncard_inter_le_two_of_isClique [Finite V] {G : SimpleGraph V}
    {D C : Set V} (hD : IsExactDoubleDominatingSet G D) (hC : G.IsClique C) :
    (D ∩ C).ncard ≤ 2 := by
  have h := hD.encard_inter_le_two_of_isClique hC
  rw [← (Set.toFinite _).cast_ncard_eq, ← Nat.cast_ofNat, Nat.cast_le] at h
  exact h

end ExactDoubleDomination

/-! ### 3. Induced Matchings and Equal Cardinality -/

section MatchingAndCardinality

variable {V : Type*}

/-- Every vertex in an exact doubly dominating set `D` has a unique neighbor in `D`. -/
theorem IsExactDoubleDominatingSet.existsUnique_adj_mem {G : SimpleGraph V} {D : Set V}
    (hD : IsExactDoubleDominatingSet G D) {u : V} (hu : u ∈ D) :
    ∃! w, w ∈ D ∧ G.Adj u w := by
  obtain ⟨a, b, hab, hset⟩ := Set.encard_eq_two.mp (hD u)
  have hu_mem : u ∈ ({a, b} : Set V) := hset ▸ ⟨self_mem_closedNeighborSet G u, hu⟩
  rcases hu_mem with rfl | rfl
  · have hb : b ∈ G.closedNeighborSet u ∩ D := hset.symm ▸ Set.mem_insert_of_mem u rfl
    refine ⟨b, ⟨hb.2, hb.1.resolve_left hab.symm⟩, fun w ⟨hwD, hadj⟩ ↦ ?_⟩
    have hw : w ∈ ({u, b} : Set V) := hset ▸ ⟨Or.inr hadj, hwD⟩
    exact hw.resolve_left (G.ne_of_adj hadj).symm
  · have ha : a ∈ G.closedNeighborSet u ∩ D := hset.symm ▸ Set.mem_insert a {u}
    refine ⟨a, ⟨ha.2, ha.1.resolve_left hab⟩, fun w ⟨hwD, hadj⟩ ↦ ?_⟩
    have hw : w ∈ ({a, u} : Set V) := hset ▸ ⟨Or.inr hadj, hwD⟩
    rcases hw with rfl | rfl
    · rfl
    · exact absurd hadj (G.irrefl)

lemma IsExactDoubleDominatingSet.encard_neighborSet_inter_of_mem {G : SimpleGraph V} {D : Set V}
    (hD : IsExactDoubleDominatingSet G D) {u : V} (hu : u ∈ D) :
    (G.neighborSet u ∩ D).encard = 1 := by
  obtain ⟨w, ⟨hwD, hadj⟩, huniq⟩ := hD.existsUnique_adj_mem hu
  have heq : G.neighborSet u ∩ D = {w} := by
    ext z
    simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_singleton_iff]
    exact ⟨fun ⟨hz, hzD⟩ ↦ huniq z ⟨hzD, hz⟩, fun h ↦ h ▸ ⟨hadj, hwD⟩⟩
  rw [heq, Set.encard_singleton]

lemma IsExactDoubleDominatingSet.encard_neighborSet_inter_of_notMem {G : SimpleGraph V}
    {D : Set V} (hD : IsExactDoubleDominatingSet G D) {v : V} (hv : v ∉ D) :
    (G.neighborSet v ∩ D).encard = 2 :=
  hD.isPerfectKDominatingSet_two v hv

lemma IsExactDoubleDominatingSet.ncard_neighborSet_inter_of_mem [Finite V] {G : SimpleGraph V}
    {D : Set V} (hD : IsExactDoubleDominatingSet G D) {u : V} (hu : u ∈ D) :
    (G.neighborSet u ∩ D).ncard = 1 := by
  have h := hD.encard_neighborSet_inter_of_mem hu
  rw [← (Set.toFinite _).cast_ncard_eq, ← Nat.cast_one, Nat.cast_inj] at h
  exact h

lemma IsExactDoubleDominatingSet.ncard_neighborSet_inter_of_notMem [Finite V] {G : SimpleGraph V}
    {D : Set V} (hD : IsExactDoubleDominatingSet G D) {v : V} (hv : v ∉ D) :
    (G.neighborSet v ∩ D).ncard = 2 := by
  have h := hD.encard_neighborSet_inter_of_notMem hv
  rw [← (Set.toFinite _).cast_ncard_eq, ← Nat.cast_ofNat, Nat.cast_inj] at h
  exact h

lemma IsExactDoubleDominatingSet.exists_adj_of_notMem {G : SimpleGraph V} {D : Set V}
    (hD : IsExactDoubleDominatingSet G D) {v : V} (hv : v ∉ D) :
    ∃ u w, u ≠ w ∧ G.neighborSet v ∩ D = {u, w} :=
  Set.encard_eq_two.mp (hD.encard_neighborSet_inter_of_notMem hv)

/-- Open-neighborhood characterization of exact double domination: every vertex in `D` has a
unique neighbor in `D`, and every vertex outside `D` has exactly two neighbors in `D`. -/
theorem isExactDoubleDominatingSet_iff_mem_and_notMem (G : SimpleGraph V) (D : Set V) :
    IsExactDoubleDominatingSet G D ↔
      (∀ u ∈ D, ∃! w, w ∈ D ∧ G.Adj u w) ∧ ∀ v ∉ D, (G.neighborSet v ∩ D).encard = 2 := by
  refine ⟨fun hD ↦ ⟨fun u hu ↦ hD.existsUnique_adj_mem hu, hD.isPerfectKDominatingSet_two⟩,
    fun ⟨hmem, hnot⟩ v ↦ ?_⟩
  by_cases hv : v ∈ D
  · obtain ⟨w, ⟨hwD, hadj⟩, huniq⟩ := hmem v hv
    have heq : G.neighborSet v ∩ D = {w} := by
      ext z
      simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_singleton_iff]
      exact ⟨fun ⟨hz, hzD⟩ ↦ huniq z ⟨hzD, hz⟩, fun h ↦ h ▸ ⟨hadj, hwD⟩⟩
    rw [closedNeighborSet_inter_of_mem' G hv, heq, Set.encard_pair (G.ne_of_adj hadj)]
  · rw [closedNeighborSet_inter_of_notMem' G hv]
    exact hnot v hv

/-- The vertex set of every exact doubly dominating set induces a matching in `G`. -/
theorem IsExactDoubleDominatingSet.isMatching_induce {G : SimpleGraph V} {D : Set V}
    (hD : IsExactDoubleDominatingSet G D) : ((⊤ : G.Subgraph).induce D).IsMatching := by
  intro v hv
  obtain ⟨w, ⟨hwD, hadj⟩, huniq⟩ := hD.existsUnique_adj_mem hv
  exact ⟨w, ⟨hv, hwD, hadj⟩, fun y ⟨_, hyD, hy⟩ ↦ huniq y ⟨hyD, hy⟩⟩

/-- The induced graph `G.induce D` of an exact doubly dominating set `D` has its top subgraph as a
perfect matching. -/
theorem IsExactDoubleDominatingSet.isPerfectMatching_top_induce {G : SimpleGraph V} {D : Set V}
    (hD : IsExactDoubleDominatingSet G D) : (⊤ : (G.induce D).Subgraph).IsPerfectMatching :=
  (isMatching_induce_top_iff_isPerfectMatching_top G D).mp hD.isMatching_induce

/-- Every exact doubly dominating set is a paired-dominating set. -/
theorem IsExactDoubleDominatingSet.isPairedDominatingSet {G : SimpleGraph V} {D : Set V}
    (hD : IsExactDoubleDominatingSet G D) : IsPairedDominatingSet G D :=
  ⟨hD.isDominatingSet, ⊤, hD.isPerfectMatching_top_induce⟩

/-- Every exact doubly dominating set in a finite graph has even cardinality. -/
theorem IsExactDoubleDominatingSet.even_ncard [Finite V] {G : SimpleGraph V} {D : Set V}
    (hD : IsExactDoubleDominatingSet G D) : Even D.ncard := by
  classical
  have : Fintype V := Fintype.ofFinite V
  simpa [Set.ncard_eq_toFinset_card'] using hD.isMatching_induce.even_card

lemma IsExactDoubleDominatingSet.ncard_ne_one [Finite V] {G : SimpleGraph V} {D : Set V}
    (hD : IsExactDoubleDominatingSet G D) : D.ncard ≠ 1 := by
  obtain ⟨k, hk⟩ := hD.even_ncard; omega

lemma IsExactDoubleDominatingSet.ncard_ne_three [Finite V] {G : SimpleGraph V} {D : Set V}
    (hD : IsExactDoubleDominatingSet G D) : D.ncard ≠ 3 := by
  obtain ⟨k, hk⟩ := hD.even_ncard; omega

/-- Double-counting closed neighborhoods against an exact doubly dominating finset `D` yields
$\sum_{u \in D} |N_G[u]| = 2 |V(G)|$. -/
theorem IsExactDoubleDominatingSet.sum_card_closedNeighborFinset [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {D : Finset V} (hD : IsExactDoubleDominatingSet G (D : Set V)) :
    ∑ u ∈ D, (G.closedNeighborFinset u).card = 2 * Fintype.card V := by
  have hcard := (isExactDoubleDominatingSet_coe_iff G D).mp hD
  have h1 : ∑ u ∈ D, (G.closedNeighborFinset u).card =
      ∑ u ∈ D, ∑ v : V, if v ∈ G.closedNeighborFinset u then 1 else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h2 : (∑ u ∈ D, ∑ v : V, if v ∈ G.closedNeighborFinset u then 1 else 0) =
      ∑ v : V, (G.closedNeighborFinset v ∩ D).card := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp_rw [mem_closedNeighborFinset_comm G _ v]
    rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.inter_comm]
  rw [h1, h2]
  simp [hcard, mul_comm]

/-- All exact doubly dominating sets of a finite graph have the same cardinality. -/
theorem ncard_eq_of_isExactDoubleDominatingSet [Finite V] {G : SimpleGraph V} {D₁ D₂ : Set V}
    (h₁ : IsExactDoubleDominatingSet G D₁) (h₂ : IsExactDoubleDominatingSet G D₂) :
    D₁.ncard = D₂.ncard := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let S₁ : Finset V := D₁.toFinset
  let S₂ : Finset V := D₂.toFinset
  have hS₁ : IsExactDoubleDominatingSet G (S₁ : Set V) := by simpa [S₁] using h₁
  have hS₂ : IsExactDoubleDominatingSet G (S₂ : Set V) := by simpa [S₂] using h₂
  have hc₁ := (isExactDoubleDominatingSet_coe_iff G S₁).mp hS₁
  have hc₂ := (isExactDoubleDominatingSet_coe_iff G S₂).mp hS₂
  have hsum₁ : (∑ u ∈ S₁, ∑ v ∈ S₂, if v ∈ G.closedNeighborFinset u then 1 else 0) =
      2 * S₁.card := by
    have : ∀ u ∈ S₁, (∑ v ∈ S₂, if v ∈ G.closedNeighborFinset u then 1 else 0) = 2 := fun u _ ↦ by
      rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.inter_comm]
      exact hc₂ u
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum₂ : (∑ u ∈ S₁, ∑ v ∈ S₂, if v ∈ G.closedNeighborFinset u then 1 else 0) =
      2 * S₂.card := by
    rw [Finset.sum_comm]
    have : ∀ v ∈ S₂, (∑ u ∈ S₁, if v ∈ G.closedNeighborFinset u then 1 else 0) = 2 := fun v _ ↦ by
      simp_rw [mem_closedNeighborFinset_comm G _ v]
      rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.inter_comm]
      exact hc₁ v
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcard : S₁.card = S₂.card := by omega
  simpa [S₁, S₂, Set.ncard_eq_toFinset_card'] using hcard

/-- Finset version of equal cardinality for exact doubly dominating sets of a finite graph. -/
theorem card_eq_of_isExactDoubleDominatingSet_coe [Finite V] {G : SimpleGraph V}
    {D₁ D₂ : Finset V} (h₁ : IsExactDoubleDominatingSet G (D₁ : Set V))
    (h₂ : IsExactDoubleDominatingSet G (D₂ : Set V)) : D₁.card = D₂.card := by
  simpa [Set.ncard_coe_finset] using ncard_eq_of_isExactDoubleDominatingSet h₁ h₂

end MatchingAndCardinality

/-! ### 4. Stars, Paths, and Cycles -/

section PathsAndCycles

/-- The star graph $K_{1, t}$ (`completeBipartiteGraph Unit (Fin t)`) with $t \ge 2$ admits no
exact doubly dominating set. -/
theorem not_exists_isExactDoubleDominatingSet_completeBipartiteGraph_unit {t : ℕ} (ht : 2 ≤ t) :
    ¬ ∃ D, IsExactDoubleDominatingSet (completeBipartiteGraph Unit (Fin t)) D := by
  rintro ⟨D, hD⟩
  have hleaf_sub : ∀ i : Fin t,
      ({Sum.inl (), Sum.inr i} : Set (Unit ⊕ Fin t)) ⊆ D := fun i ↦ by
    have hcard := hD.ncard_closedNeighborSet_inter (Sum.inr i)
    have hN : (completeBipartiteGraph Unit (Fin t)).closedNeighborSet (Sum.inr i) =
        {Sum.inl (), Sum.inr i} := by
      ext x; rcases x with ⟨⟩ | j <;> simp [eq_comm]
    rw [hN] at hcard
    have heq : ({Sum.inl (), Sum.inr i} : Set (Unit ⊕ Fin t)) ∩ D = {Sum.inl (), Sum.inr i} :=
      Set.eq_of_subset_of_ncard_le Set.inter_subset_left
        (by rw [hcard, Set.ncard_pair (by simp)])
    rw [← heq]
    exact Set.inter_subset_right
  let i₀ : Fin t := ⟨0, by omega⟩
  let i₁ : Fin t := ⟨1, by omega⟩
  have hc : Sum.inl () ∈ D := hleaf_sub i₀ (Set.mem_insert _ _)
  have hi₀ : Sum.inr i₀ ∈ D := hleaf_sub i₀ (Set.mem_insert_of_mem _ rfl)
  have hi₁ : Sum.inr i₁ ∈ D := hleaf_sub i₁ (Set.mem_insert_of_mem _ rfl)
  obtain ⟨w, _, huniq⟩ := hD.existsUnique_adj_mem hc
  have h0 : Sum.inr i₀ = w := huniq (Sum.inr i₀) ⟨hi₀, by simp⟩
  have h1 : Sum.inr i₁ = w := huniq (Sum.inr i₁) ⟨hi₁, by simp⟩
  have hne : (Sum.inr i₀ : Unit ⊕ Fin t) ≠ Sum.inr i₁ := by simp [i₀, i₁]
  exact hne (h0.trans h1.symm)

private def modThreeDomSet (n : ℕ) : Set (Fin n) := {i : Fin n | i.val % 3 ≠ 2}

private lemma isExactDoubleDominatingSet_pathGraph_modThreeDomSet {n : ℕ} (hn : n % 3 = 2) :
    IsExactDoubleDominatingSet (pathGraph n) (modThreeDomSet n) := by
  rw [isExactDoubleDominatingSet_iff_exists_pair]
  intro v
  have hvlt : v.val < n := v.isLt
  have hmod : v.val % 3 = 0 ∨ v.val % 3 = 1 ∨ v.val % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · let w : Fin n := ⟨v.val + 1, by omega⟩
    refine ⟨v, w, ?_, ?_⟩
    · intro h; have := congrArg Fin.val h; dsimp [w] at this; omega
    · ext z
      simp only [Set.mem_inter_iff, mem_closedNeighborSet, pathGraph_adj, modThreeDomSet,
        Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff, w]
      omega
  · let u : Fin n := ⟨v.val - 1, by omega⟩
    refine ⟨u, v, ?_, ?_⟩
    · intro h; have := congrArg Fin.val h; dsimp [u] at this; omega
    · ext z
      simp only [Set.mem_inter_iff, mem_closedNeighborSet, pathGraph_adj, modThreeDomSet,
        Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff, u]
      omega
  · let u : Fin n := ⟨v.val - 1, by omega⟩
    let w : Fin n := ⟨v.val + 1, by omega⟩
    refine ⟨u, w, ?_, ?_⟩
    · intro h; have := congrArg Fin.val h; dsimp [u, w] at this; omega
    · ext z
      simp only [Set.mem_inter_iff, mem_closedNeighborSet, pathGraph_adj, modThreeDomSet,
        Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff, u, w]
      omega

private lemma card_closedNeighborFinset_pathGraph_zero {n : ℕ} (hn : 2 ≤ n) :
    ((pathGraph n).closedNeighborFinset ⟨0, by omega⟩).card = 2 := by
  let u₀ : Fin n := ⟨0, by omega⟩
  let u₁ : Fin n := ⟨1, by omega⟩
  have heq : (pathGraph n).closedNeighborFinset u₀ = {u₀, u₁} := by
    ext x
    simp only [mem_closedNeighborFinset, pathGraph_adj, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff, u₀, u₁]
    omega
  rw [heq, Finset.card_pair]
  intro h; have := congrArg Fin.val h; simp [u₀, u₁] at this

private lemma card_closedNeighborFinset_pathGraph_last {n : ℕ} (hn : 2 ≤ n) :
    ((pathGraph n).closedNeighborFinset ⟨n - 1, by omega⟩).card = 2 := by
  let u₀ : Fin n := ⟨n - 2, by omega⟩
  let u₁ : Fin n := ⟨n - 1, by omega⟩
  have heq : (pathGraph n).closedNeighborFinset u₁ = {u₀, u₁} := by
    ext x
    simp only [mem_closedNeighborFinset, pathGraph_adj, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff, u₀, u₁]
    omega
  rw [heq, Finset.card_pair]
  intro h; have := congrArg Fin.val h; dsimp [u₀, u₁] at this; omega

private lemma card_closedNeighborFinset_pathGraph_interior {n : ℕ} {u : Fin n}
    (hu0 : 0 < u.val) (hun : u.val + 1 < n) :
    ((pathGraph n).closedNeighborFinset u).card = 3 := by
  let a : Fin n := ⟨u.val - 1, by omega⟩
  let c : Fin n := ⟨u.val + 1, by omega⟩
  have heq : (pathGraph n).closedNeighborFinset u = {a, u, c} := by
    ext x
    simp only [mem_closedNeighborFinset, pathGraph_adj, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff, a, c]
    omega
  have hau : a ≠ u := by intro h; have := congrArg Fin.val h; dsimp [a] at this; omega
  have hac : a ≠ c := by intro h; have := congrArg Fin.val h; dsimp [a, c] at this; omega
  have huc : u ≠ c := by intro h; have := congrArg Fin.val h; dsimp [c] at this; omega
  rw [heq, Finset.card_insert_of_notMem (by simp [hau, hac]), Finset.card_pair huc]

/-- Every exact doubly dominating set `D` of the path graph $P_n$ ($n \ge 1$) satisfies
$3 |D| = 2 (n + 1)$. -/
theorem three_mul_ncard_of_isExactDoubleDominatingSet_pathGraph {n : ℕ} {D : Set (Fin n)}
    (hn : 1 ≤ n) (hD : IsExactDoubleDominatingSet (pathGraph n) D) :
    3 * D.ncard = 2 * (n + 1) := by
  classical
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have h := hD.ncard_closedNeighborSet_inter 0
    have hle : ((pathGraph 1).closedNeighborSet 0 ∩ D).ncard ≤ 1 :=
      (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq (by simp)
    omega
  · let S : Finset (Fin n) := D.toFinset
    have hS : IsExactDoubleDominatingSet (pathGraph n) (S : Set (Fin n)) := by simpa [S] using hD
    have hsum := hS.sum_card_closedNeighborFinset
    rw [Fintype.card_fin] at hsum
    let u₀ : Fin n := ⟨0, by omega⟩
    let u₁ : Fin n := ⟨n - 1, by omega⟩
    have hu_ne : u₀ ≠ u₁ := by intro h; have := congrArg Fin.val h; dsimp [u₀, u₁] at this; omega
    have hu₀_mem : u₀ ∈ S := by
      have hc := (isExactDoubleDominatingSet_coe_iff (pathGraph n) S).mp hS u₀
      have heq : (pathGraph n).closedNeighborFinset u₀ ∩ S =
          (pathGraph n).closedNeighborFinset u₀ :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left
          (by rw [hc, card_closedNeighborFinset_pathGraph_zero hn2])
      exact Finset.inter_subset_right (heq ▸ self_mem_closedNeighborFinset _ u₀)
    have hu₁_mem : u₁ ∈ S := by
      have hc := (isExactDoubleDominatingSet_coe_iff (pathGraph n) S).mp hS u₁
      have heq : (pathGraph n).closedNeighborFinset u₁ ∩ S =
          (pathGraph n).closedNeighborFinset u₁ :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left
          (by rw [hc, card_closedNeighborFinset_pathGraph_last hn2])
      exact Finset.inter_subset_right (heq ▸ self_mem_closedNeighborFinset _ u₁)
    have hpt : ∀ u : Fin n,
        ((pathGraph n).closedNeighborFinset u).card + (if u = u₀ ∨ u = u₁ then 1 else 0) = 3 := by
      intro u
      by_cases h0 : u = u₀
      · subst h0; simp [u₀, card_closedNeighborFinset_pathGraph_zero hn2]
      · by_cases h1 : u = u₁
        · subst h1; simp [u₁, card_closedNeighborFinset_pathGraph_last hn2]
        · have hu0' : 0 < u.val := by
            have : u.val ≠ 0 := fun hv ↦ h0 (Fin.ext hv); omega
          have hun' : u.val + 1 < n := by
            have : u.val ≠ n - 1 := fun hv ↦ h1 (Fin.ext hv); omega
          simp [h0, h1, card_closedNeighborFinset_pathGraph_interior hu0' hun']
    have htot : ∑ u ∈ S, (((pathGraph n).closedNeighborFinset u).card +
        (if u = u₀ ∨ u = u₁ then 1 else 0)) = 3 * S.card := by
      rw [Finset.sum_congr rfl fun u _ ↦ hpt u, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [Finset.sum_add_distrib, hsum] at htot
    have hends : (∑ u ∈ S, if u = u₀ ∨ u = u₁ then 1 else 0) = 2 := by
      rw [Finset.sum_boole, Nat.cast_id]
      have hfilt : S.filter (fun u ↦ u = u₀ ∨ u = u₁) = {u₀, u₁} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.elim (· ▸ hu₀_mem) (· ▸ hu₁_mem), h⟩⟩
      rw [hfilt, Finset.card_pair hu_ne]
    rw [hends, ← Set.ncard_eq_toFinset_card' D] at htot
    omega

/-- Any exact doubly dominating set of the path graph $P_n$ ($n \ge 1$) has cardinality
$2 (n + 1) / 3$. -/
theorem ncard_of_isExactDoubleDominatingSet_pathGraph {n : ℕ} {D : Set (Fin n)} (hn : 1 ≤ n)
    (hD : IsExactDoubleDominatingSet (pathGraph n) D) :
    D.ncard = 2 * (n + 1) / 3 := by
  have := three_mul_ncard_of_isExactDoubleDominatingSet_pathGraph hn hD
  omega

/-- The path graph $P_n$ ($n \ge 1$) admits an exact doubly dominating set if and only if
$n \equiv 2 \pmod{3}$. -/
theorem exists_isExactDoubleDominatingSet_pathGraph_iff {n : ℕ} (hn : 1 ≤ n) :
    (∃ D, IsExactDoubleDominatingSet (pathGraph n) D) ↔ n % 3 = 2 := by
  refine ⟨fun ⟨D, hD⟩ ↦ ?_, fun hmod ↦ ⟨modThreeDomSet n,
    isExactDoubleDominatingSet_pathGraph_modThreeDomSet hmod⟩⟩
  have h := three_mul_ncard_of_isExactDoubleDominatingSet_pathGraph hn hD
  omega

private lemma isExactDoubleDominatingSet_cycleGraph_modThreeDomSet {n : ℕ} (hn : 3 ≤ n)
    (hmod : n % 3 = 0) :
    IsExactDoubleDominatingSet (cycleGraph n) (modThreeDomSet n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hdvd : 3 ∣ m + 3 := Nat.dvd_of_mod_eq_zero hmod
  have hval_add : ∀ x : Fin (m + 3), (x + 1).val % 3 = (x.val + 1) % 3 := fun x ↦ by
    have h1 : (1 : Fin (m + 3)).val = 1 := rfl
    rw [Fin.val_add, h1, Nat.mod_mod_of_dvd _ hdvd]
  have hval_sub : ∀ x : Fin (m + 3), x.val % 3 = ((x - 1).val + 1) % 3 := fun x ↦ by
    have h := hval_add (x - 1)
    rwa [sub_add_cancel] at h
  have hne_self_add : ∀ x : Fin (m + 3), x ≠ x + 1 := fun x h ↦ by
    have := hval_add x; rw [← h] at this; omega
  have hne_sub_self : ∀ x : Fin (m + 3), x - 1 ≠ x := fun x h ↦ by
    have := hne_self_add (x - 1); rw [sub_add_cancel] at this; exact this h
  have hne_sub_add : ∀ x : Fin (m + 3), x - 1 ≠ x + 1 := fun x h ↦ by
    have h1 := hval_sub x; have h2 := hval_add x; rw [h] at h1; omega
  rw [isExactDoubleDominatingSet_iff_exists_pair]
  intro v
  have hN : (cycleGraph (m + 3)).closedNeighborSet v = {v, v - 1, v + 1} := by
    rw [closedNeighborSet_def, cycleGraph_neighborSet]
  have hv_cases : v.val % 3 = 0 ∨ v.val % 3 = 1 ∨ v.val % 3 = 2 := by omega
  have ha := hval_add v
  have hs := hval_sub v
  rcases hv_cases with h0 | h1 | h2
  · refine ⟨v, v + 1, hne_self_add v, ?_⟩
    rw [hN]; ext z
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, modThreeDomSet]
    refine ⟨fun ⟨hz, hzm⟩ ↦ ?_, fun hz ↦ ?_⟩
    · rcases hz with rfl | rfl | rfl
      · exact Or.inl rfl
      · exfalso; dsimp at hzm; omega
      · exact Or.inr rfl
    · rcases hz with rfl | rfl <;> refine ⟨by simp, ?_⟩ <;> dsimp <;> omega
  · refine ⟨v - 1, v, hne_sub_self v, ?_⟩
    rw [hN]; ext z
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, modThreeDomSet]
    refine ⟨fun ⟨hz, hzm⟩ ↦ ?_, fun hz ↦ ?_⟩
    · rcases hz with rfl | rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exfalso; dsimp at hzm; omega
    · rcases hz with rfl | rfl <;> refine ⟨by simp, ?_⟩ <;> dsimp <;> omega
  · refine ⟨v - 1, v + 1, hne_sub_add v, ?_⟩
    rw [hN]; ext z
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, modThreeDomSet]
    refine ⟨fun ⟨hz, hzm⟩ ↦ ?_, fun hz ↦ ?_⟩
    · rcases hz with rfl | rfl | rfl
      · exfalso; dsimp at hzm; omega
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rcases hz with rfl | rfl <;> refine ⟨by simp, ?_⟩ <;> dsimp <;> omega

private lemma card_closedNeighborFinset_cycleGraph {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    ((cycleGraph n).closedNeighborFinset v).card = 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [closedNeighborFinset_def, Finset.card_insert_of_notMem (notMem_neighborFinset_self _ _)]
  exact congrArg (· + 1) cycleGraph_degree_three_le

/-- Every exact doubly dominating set `D` of the cycle graph $C_n$ ($n \ge 3$) satisfies
$3 |D| = 2 n$. -/
theorem three_mul_ncard_of_isExactDoubleDominatingSet_cycleGraph {n : ℕ} {D : Set (Fin n)}
    (hn : 3 ≤ n) (hD : IsExactDoubleDominatingSet (cycleGraph n) D) :
    3 * D.ncard = 2 * n := by
  classical
  let S : Finset (Fin n) := D.toFinset
  have hS : IsExactDoubleDominatingSet (cycleGraph n) (S : Set (Fin n)) := by simpa [S] using hD
  have hsum := hS.sum_card_closedNeighborFinset
  rw [Fintype.card_fin, Finset.sum_congr rfl fun u _ ↦ card_closedNeighborFinset_cycleGraph hn u,
    Finset.sum_const, smul_eq_mul, mul_comm, ← Set.ncard_eq_toFinset_card' D] at hsum
  exact hsum

/-- Any exact doubly dominating set of the cycle graph $C_n$ ($n \ge 3$) has cardinality
$2 n / 3$. -/
theorem ncard_of_isExactDoubleDominatingSet_cycleGraph {n : ℕ} {D : Set (Fin n)} (hn : 3 ≤ n)
    (hD : IsExactDoubleDominatingSet (cycleGraph n) D) :
    D.ncard = 2 * n / 3 := by
  have := three_mul_ncard_of_isExactDoubleDominatingSet_cycleGraph hn hD
  omega

/-- The cycle graph $C_n$ ($n \ge 3$) admits an exact doubly dominating set if and only if
$n \equiv 0 \pmod{3}$. -/
theorem exists_isExactDoubleDominatingSet_cycleGraph_iff {n : ℕ} (hn : 3 ≤ n) :
    (∃ D, IsExactDoubleDominatingSet (cycleGraph n) D) ↔ n % 3 = 0 := by
  refine ⟨fun ⟨D, hD⟩ ↦ ?_, fun hmod ↦ ⟨modThreeDomSet n,
    isExactDoubleDominatingSet_cycleGraph_modThreeDomSet hn hmod⟩⟩
  have h := three_mul_ncard_of_isExactDoubleDominatingSet_cycleGraph hn hD
  omega

/-- The $4$-cycle $C_4$ (`cycleGraph 4`) admits no exact doubly dominating set. -/
theorem not_exists_isExactDoubleDominatingSet_cycleGraph_four :
    ¬ ∃ D, IsExactDoubleDominatingSet (cycleGraph 4) D := by
  rw [exists_isExactDoubleDominatingSet_cycleGraph_iff (by decide)]
  decide

end PathsAndCycles

end Papers.arxiv_2408_05783
