module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnab Char, T. Karthick, "An optimal
   chromatic bound for ($P_2+P_3$, gem)-free graphs", arXiv:2405.17819,
   https://arxiv.org/abs/2405.17819v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2405_17819.SpecialGraphs

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# `C₅` Neighborhood Partition and Adjacency Properties

Set-level completeness and anticompleteness helpers, the 26-part vertex partition
`C ∪ A ∪ B ∪ X ∪ Y ∪ Z ∪ T` around an induced `C₅` in a `(P₂ + P₃, gem)`-free graph, dihedral
symmetry transport under `cycleFiveRotate` and `cycleFiveReflect`, and the adjacency, stability,
emptiness, and big-component lemmas `(𝕆1)`–`(𝕆4)` and `(𝕄1)`–`(𝕄8)` from Arnab Char and
T. Karthick, *An optimal chromatic bound for ($P_2+P_3$, gem)-free graphs* (`arXiv:2405.17819v1`,
Section 1 and Section 3).

## Main declarations

- **Completeness & anticompleteness API**: `AreComplete`, `AreAnticomplete`,
  `chromaticNumber_le_one_of_isIndepSet`, clique-union and `cliqueNum` additive lower bounds, and
  `Colorable` / `chromaticNumber` subadditivity and anticomplete-maximum lemmas.
- **`C₅` neighborhood partition**: `setA`, `setB`, `setX`, `setY`, `setZ`, `setT`, `unionA`,
  `unionB`, `unionX`, `unionY`, `unionZ`, exact `neighborSet ∩ Set.range c` characterizations,
  pairwise disjointness, and rotation/reflection transport.
- **Partition bound**: `ncard_neighborSet_inter_range_le_three`,
  `univ_eq_cycleFive_partition`, `mem_cycleFive_partition`.
- **Properties `(𝕆1)`–`(𝕆4)`**: `ato_O1_of_p2PlusP3_free`, `ato_O1`, `ato_O2`,
  `ato_O3`, `ato_O4`.
- **Properties `(𝕄1)`–`(𝕄8)`**: `bigVerts`, `mem_bigVerts_iff_exists_component`,
  `lem_YZ_M1`–`lem_YZ_M8` (in both `ConnectedComponent` and `bigVerts` forms).

## Source correspondence

- **Section 1, lines 179–186**: `AreComplete`, `AreAnticomplete`, `bigVerts`.
- **Section 3, Lemma 1 (lines 234–251)**: `ncard_neighborSet_inter_range_le_three`,
  `setA`–`setT`, `univ_eq_cycleFive_partition`.
- **Section 3, Lemma 2 (lines 255–280)**: `ato_O1`–`ato_O4`.
- **Section 3, Lemma 3 (lines 283–326)**: `lem_YZ_M1`–`lem_YZ_M8`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_17819

open SimpleGraph Function

/-! ### 1. Set-Level Completeness, Anticompleteness, Clique, and Coloring Helpers -/

section CompleteAnticomplete

variable {V : Type*} {G : SimpleGraph V}

/-- Subset `S` is **complete** to `T` in `G` if every vertex of `S` is adjacent to every vertex of
`T`. -/
@[expose] def AreComplete (G : SimpleGraph V) (S T : Set V) : Prop :=
  ∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ T → G.Adj u v

lemma areComplete_def (G : SimpleGraph V) (S T : Set V) :
    AreComplete G S T = (∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ T → G.Adj u v) := rfl

@[grind =]
theorem areComplete_iff {S T : Set V} :
    AreComplete G S T ↔ ∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ T → G.Adj u v := Iff.rfl

/-- Subset `S` is **anticomplete** to `T` in `G` if no edge of `G` has one endpoint in `S` and the
other in `T`. -/
@[expose] def AreAnticomplete (G : SimpleGraph V) (S T : Set V) : Prop :=
  ∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ T → ¬ G.Adj u v

lemma areAnticomplete_def (G : SimpleGraph V) (S T : Set V) :
    AreAnticomplete G S T = (∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ T → ¬ G.Adj u v) := rfl

@[grind =]
theorem areAnticomplete_iff {S T : Set V} :
    AreAnticomplete G S T ↔ ∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ T → ¬ G.Adj u v := Iff.rfl

theorem AreComplete.symm {S T : Set V} (h : AreComplete G S T) : AreComplete G T S :=
  fun _ hu _ hv ↦ (h hv hu).symm
theorem areComplete_comm {S T : Set V} : AreComplete G S T ↔ AreComplete G T S :=
  ⟨AreComplete.symm, AreComplete.symm⟩
theorem AreComplete.mono {S₁ S₂ T₁ T₂ : Set V} (h : AreComplete G S₂ T₂)
    (hS : S₁ ⊆ S₂) (hT : T₁ ⊆ T₂) : AreComplete G S₁ T₁ :=
  fun _ hu _ hv ↦ h (hS hu) (hT hv)
theorem AreComplete.mono_left {S₁ S₂ T : Set V} (h : AreComplete G S₂ T) (hS : S₁ ⊆ S₂) :
    AreComplete G S₁ T := h.mono hS Set.Subset.rfl
theorem AreComplete.mono_right {S T₁ T₂ : Set V} (h : AreComplete G S T₂) (hT : T₁ ⊆ T₂) :
    AreComplete G S T₁ := h.mono Set.Subset.rfl hT

@[simp] theorem areComplete_empty_left (T : Set V) : AreComplete G ∅ T := fun _ h ↦ h.elim
@[simp] theorem areComplete_empty_right (S : Set V) : AreComplete G S ∅ := fun _ _ _ h ↦ h.elim

@[simp] theorem areComplete_union_left {S₁ S₂ T : Set V} :
    AreComplete G (S₁ ∪ S₂) T ↔ AreComplete G S₁ T ∧ AreComplete G S₂ T :=
  ⟨fun h ↦ ⟨h.mono_left Set.subset_union_left, h.mono_left Set.subset_union_right⟩,
    fun ⟨h1, h2⟩ _ hu _ hv ↦ hu.elim (fun h ↦ h1 h hv) (fun h ↦ h2 h hv)⟩

@[simp] theorem areComplete_union_right {S T₁ T₂ : Set V} :
    AreComplete G S (T₁ ∪ T₂) ↔ AreComplete G S T₁ ∧ AreComplete G S T₂ :=
  ⟨fun h ↦ ⟨h.mono_right Set.subset_union_left, h.mono_right Set.subset_union_right⟩,
    fun ⟨h1, h2⟩ _ hu _ hv ↦ hv.elim (fun h ↦ h1 hu h) (fun h ↦ h2 hu h)⟩

@[simp] theorem areComplete_singleton_left {u : V} {T : Set V} :
    AreComplete G {u} T ↔ ∀ v ∈ T, G.Adj u v :=
  ⟨fun h v hv ↦ h rfl hv, fun h x hx y hy ↦ by rw [Set.mem_singleton_iff.mp hx]; exact h y hy⟩

@[simp] theorem areComplete_singleton_right {S : Set V} {v : V} :
    AreComplete G S {v} ↔ ∀ u ∈ S, G.Adj u v :=
  ⟨fun h u hu ↦ h hu rfl, fun h x hx y hy ↦ by rw [Set.mem_singleton_iff.mp hy]; exact h x hx⟩

/-- Complete sets are automatically disjoint since `G` is loopless. -/
theorem AreComplete.disjoint {S T : Set V} (h : AreComplete G S T) : Disjoint S T :=
  Set.disjoint_left.mpr fun _ hu hv ↦ G.irrefl (h hu hv)

theorem AreAnticomplete.symm {S T : Set V} (h : AreAnticomplete G S T) : AreAnticomplete G T S :=
  fun _ hu _ hv hadj ↦ h hv hu hadj.symm
theorem areAnticomplete_comm {S T : Set V} : AreAnticomplete G S T ↔ AreAnticomplete G T S :=
  ⟨AreAnticomplete.symm, AreAnticomplete.symm⟩
theorem AreAnticomplete.mono {S₁ S₂ T₁ T₂ : Set V} (h : AreAnticomplete G S₂ T₂)
    (hS : S₁ ⊆ S₂) (hT : T₁ ⊆ T₂) : AreAnticomplete G S₁ T₁ :=
  fun _ hu _ hv ↦ h (hS hu) (hT hv)
theorem AreAnticomplete.mono_left {S₁ S₂ T : Set V} (h : AreAnticomplete G S₂ T) (hS : S₁ ⊆ S₂) :
    AreAnticomplete G S₁ T := h.mono hS Set.Subset.rfl
theorem AreAnticomplete.mono_right {S T₁ T₂ : Set V} (h : AreAnticomplete G S T₂) (hT : T₁ ⊆ T₂) :
    AreAnticomplete G S T₁ := h.mono Set.Subset.rfl hT

@[simp] theorem areAnticomplete_empty_left (T : Set V) : AreAnticomplete G ∅ T := fun _ h ↦ h.elim
@[simp] theorem areAnticomplete_empty_right (S : Set V) : AreAnticomplete G S ∅ :=
  fun _ _ _ h ↦ h.elim

@[simp] theorem areAnticomplete_union_left {S₁ S₂ T : Set V} :
    AreAnticomplete G (S₁ ∪ S₂) T ↔ AreAnticomplete G S₁ T ∧ AreAnticomplete G S₂ T :=
  ⟨fun h ↦ ⟨h.mono_left Set.subset_union_left, h.mono_left Set.subset_union_right⟩,
    fun ⟨h1, h2⟩ _ hu _ hv ↦ hu.elim (fun h ↦ h1 h hv) (fun h ↦ h2 h hv)⟩

@[simp] theorem areAnticomplete_union_right {S T₁ T₂ : Set V} :
    AreAnticomplete G S (T₁ ∪ T₂) ↔ AreAnticomplete G S T₁ ∧ AreAnticomplete G S T₂ :=
  ⟨fun h ↦ ⟨h.mono_right Set.subset_union_left, h.mono_right Set.subset_union_right⟩,
    fun ⟨h1, h2⟩ _ hu _ hv ↦ hv.elim (fun h ↦ h1 hu h) (fun h ↦ h2 hu h)⟩

@[simp] theorem areAnticomplete_singleton_left {u : V} {T : Set V} :
    AreAnticomplete G {u} T ↔ ∀ v ∈ T, ¬ G.Adj u v :=
  ⟨fun h v hv ↦ h rfl hv, fun h x hx y hy ↦ by rw [Set.mem_singleton_iff.mp hx]; exact h y hy⟩

@[simp] theorem areAnticomplete_singleton_right {S : Set V} {v : V} :
    AreAnticomplete G S {v} ↔ ∀ u ∈ S, ¬ G.Adj u v :=
  ⟨fun h u hu ↦ h hu rfl, fun h x hx y hy ↦ by rw [Set.mem_singleton_iff.mp hy]; exact h x hx⟩

/-- Union of two cliques with `AreComplete G S T` is a clique. -/
theorem isClique_union_of_areComplete {S T : Set V} (hS : G.IsClique S) (hT : G.IsClique T)
    (hST : AreComplete G S T) : G.IsClique (S ∪ T) := by
  rintro u (hu | hu) v (hv | hv) hne
  exacts [hS hu hv hne, hST hu hv, (hST hv hu).symm, hT hu hv hne]

/-- Union of two independent sets with `AreAnticomplete G S T` is an independent set. -/
theorem isIndepSet_union_of_areAnticomplete {S T : Set V} (hS : G.IsIndepSet S)
    (hT : G.IsIndepSet T) (hST : AreAnticomplete G S T) : G.IsIndepSet (S ∪ T) := by
  rintro u (hu | hu) v (hv | hv) hne
  exacts [hS hu hv hne, hST hu hv, hST.symm hu hv, hT hu hv hne]

theorem isIndepSet_singleton (v : V) : G.IsIndepSet ({v} : Set V) :=
  fun _ hu _ hv hne ↦ absurd (hu.trans hv.symm) hne
theorem isClique_singleton (v : V) : G.IsClique ({v} : Set V) :=
  fun _ hu _ hv hne ↦ absurd (hu.trans hv.symm) hne

/-- Additive clique-number lower bound across complete subsets `S, T`:
`(G.induce S).cliqueNum + (G.induce T).cliqueNum ≤ (G.induce (S ∪ T)).cliqueNum`. -/
theorem cliqueNum_induce_add_le_of_areComplete [Finite V] {S T : Set V}
    (hST : AreComplete G S T) :
    (G.induce S).cliqueNum + (G.induce T).cliqueNum ≤ (G.induce (S ∪ T)).cliqueNum := by
  classical
  obtain ⟨s, hs⟩ := (G.induce S).exists_isNClique_cliqueNum
  obtain ⟨t, ht⟩ := (G.induce T).exists_isNClique_cliqueNum
  let fS : S ↪ (S ∪ T : Set V) :=
    ⟨fun x ↦ ⟨x.1, Set.mem_union_left T x.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  let fT : T ↪ (S ∪ T : Set V) :=
    ⟨fun x ↦ ⟨x.1, Set.mem_union_right S x.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have hdisj : Disjoint (s.map fS) (t.map fT) := by
    rw [Finset.disjoint_left]
    intro x hxS hxT
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hxS
    obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hxT
    have hab : b.1 = a.1 := congrArg Subtype.val hb
    exact Set.disjoint_left.mp hST.disjoint a.2 (hab ▸ b.2)
  have hcl : (G.induce (S ∪ T)).IsClique ((s.map fS ∪ t.map fT : Finset (S ∪ T : Set V)) :
      Set (S ∪ T : Set V)) := by
    intro x hx y hy hne
    simp only [Finset.coe_union, Finset.coe_map, Set.mem_union, Set.mem_image] at hx hy
    rcases hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;> rcases hy with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
    · exact hs.isClique ha hb fun h ↦ hne (congrArg fS h)
    · exact hST a.2 b.2
    · exact (hST b.2 a.2).symm
    · exact ht.isClique ha hb fun h ↦ hne (congrArg fT h)
  have hle := hcl.card_le_cliqueNum
  rwa [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
    hs.card_eq, ht.card_eq] at hle

/-- Global clique-number lower bound across complete subsets `S, T`. -/
theorem cliqueNum_induce_add_le_cliqueNum [Finite V] {S T : Set V}
    (hST : AreComplete G S T) :
    (G.induce S).cliqueNum + (G.induce T).cliqueNum ≤ G.cliqueNum :=
  (cliqueNum_induce_add_le_of_areComplete hST).trans (G.cliqueNum_induce_le (S ∪ T))

/-- On a clique `S`, `(G.induce S).cliqueNum = S.ncard`. -/
theorem cliqueNum_induce_eq_ncard_of_isClique {S : Set V} (hS : G.IsClique S) :
    (G.induce S).cliqueNum = S.ncard := by
  have htop : G.induce S = ⊤ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [comap_adj, Function.Embedding.coe_subtype, top_adj, ne_eq, Subtype.ext_iff]
    exact ⟨G.ne_of_adj, hS hu hv⟩
  rw [htop, cliqueNum_top, Nat.card_coe_set_eq]

/-- On an independent set `S`, `G.induce S` is `1`-colorable. -/
theorem colorable_one_of_isIndepSet {S : Set V} (hS : G.IsIndepSet S) :
    (G.induce S).Colorable 1 :=
  ⟨Coloring.mk (fun _ ↦ 0) fun {u v} hadj _ ↦ hS u.2 v.2 (Subtype.coe_ne_coe.mpr hadj.ne) hadj⟩

theorem chromaticNumber_le_one_of_isIndepSet {S : Set V} (hS : G.IsIndepSet S) :
    (G.induce S).chromaticNumber ≤ 1 := by
  simpa using (colorable_one_of_isIndepSet hS).chromaticNumber_le

/-- Coloring a union `S ∪ T` with `k₁ + k₂` colors when `G.induce S` is `k₁`-colorable and
`G.induce T` is `k₂`-colorable. -/
theorem colorable_induce_union_add {S T : Set V} {k₁ k₂ : ℕ}
    (hS : (G.induce S).Colorable k₁) (hT : (G.induce T).Colorable k₂) :
    (G.induce (S ∪ T)).Colorable (k₁ + k₂) := by
  classical
  obtain ⟨cS⟩ := hS
  obtain ⟨cT⟩ := hT
  refine ⟨Coloring.mk (fun x ↦
    if hx : x.1 ∈ S then finSumFinEquiv (.inl (cS ⟨x.1, hx⟩))
    else finSumFinEquiv (.inr (cT ⟨x.1, x.2.resolve_left hx⟩))) ?_⟩
  intro x y hadj heq
  split_ifs at heq with hx hy hy'
  · exact cS.valid (show (G.induce S).Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ from hadj)
      (Sum.inl.inj (finSumFinEquiv.injective heq))
  · exact Sum.inl_ne_inr (finSumFinEquiv.injective heq)
  · exact Sum.inr_ne_inl (finSumFinEquiv.injective heq)
  · exact cT.valid
      (show (G.induce T).Adj ⟨x.1, x.2.resolve_left hx⟩ ⟨y.1, y.2.resolve_left hy'⟩ from hadj)
      (Sum.inr.inj (finSumFinEquiv.injective heq))

/-- Subadditivity of `chromaticNumber` across any induced union `S ∪ T`. -/
theorem chromaticNumber_induce_union_le {S T : Set V} :
    (G.induce (S ∪ T)).chromaticNumber ≤
      (G.induce S).chromaticNumber + (G.induce T).chromaticNumber := by
  by_cases hS : (G.induce S).chromaticNumber = ⊤
  · simp [hS]
  · by_cases hT : (G.induce T).chromaticNumber = ⊤
    · simp [hT]
    · have hcS := colorable_of_chromaticNumber_ne_top hS
      have hcT := colorable_of_chromaticNumber_ne_top hT
      have hle := (colorable_induce_union_add hcS hcT).chromaticNumber_le
      rwa [Nat.cast_add, ENat.natCast_toNat hS, ENat.natCast_toNat hT] at hle

/-- Covering `Set.univ` by `S ∪ T` bounds `G.chromaticNumber` by the sum of induced chromatic
numbers. -/
theorem chromaticNumber_le_add_of_univ_subset {S T : Set V} (hcov : (Set.univ : Set V) ⊆ S ∪ T) :
    G.chromaticNumber ≤ (G.induce S).chromaticNumber + (G.induce T).chromaticNumber := by
  have huniv : S ∪ T = Set.univ := Set.eq_univ_of_univ_subset hcov
  have hiso : G ≃g G.induce (S ∪ T) :=
    { toFun := fun v ↦ ⟨v, huniv ▸ Set.mem_univ v⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_rel_iff' := Iff.rfl }
  rw [chromaticNumber_congr hiso]
  exact chromaticNumber_induce_union_le

/-- Coloring an anticomplete union `S ∪ T` with `max k₁ k₂` colors. -/
theorem colorable_induce_union_max_of_areAnticomplete {S T : Set V} {k₁ k₂ : ℕ}
    (hST : AreAnticomplete G S T)
    (hS : (G.induce S).Colorable k₁) (hT : (G.induce T).Colorable k₂) :
    (G.induce (S ∪ T)).Colorable (max k₁ k₂) := by
  classical
  obtain ⟨cS⟩ := hS.mono (le_max_left k₁ k₂)
  obtain ⟨cT⟩ := hT.mono (le_max_right k₁ k₂)
  refine ⟨Coloring.mk (fun x ↦
    if hx : x.1 ∈ S then cS ⟨x.1, hx⟩
    else cT ⟨x.1, x.2.resolve_left hx⟩) ?_⟩
  intro x y hadj heq
  split_ifs at heq with hx hy hy'
  · exact cS.valid (show (G.induce S).Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ from hadj) heq
  · exact hST hx (y.2.resolve_left hy) hadj
  · exact hST hy' (x.2.resolve_left hx) hadj.symm
  · exact cT.valid
      (show (G.induce T).Adj ⟨x.1, x.2.resolve_left hx⟩ ⟨y.1, y.2.resolve_left hy'⟩ from hadj) heq

/-- Chromatic number of an anticomplete union `S ∪ T` is at most `max(χ(G[S]), χ(G[T]))`. -/
theorem chromaticNumber_induce_union_le_max_of_areAnticomplete {S T : Set V}
    (hST : AreAnticomplete G S T) :
    (G.induce (S ∪ T)).chromaticNumber ≤
      max (G.induce S).chromaticNumber (G.induce T).chromaticNumber := by
  by_cases hS : (G.induce S).chromaticNumber = ⊤
  · simp [hS]
  · by_cases hT : (G.induce T).chromaticNumber = ⊤
    · simp [hT]
    · have hcS := colorable_of_chromaticNumber_ne_top hS
      have hcT := colorable_of_chromaticNumber_ne_top hT
      have hle := (colorable_induce_union_max_of_areAnticomplete hST hcS hcT).chromaticNumber_le
      rcases le_total (G.induce S).chromaticNumber.toNat (G.induce T).chromaticNumber.toNat with
          hab | hba
      · rw [max_eq_right hab, ENat.natCast_toNat hT] at hle
        exact hle.trans (le_max_right _ _)
      · rw [max_eq_left hba, ENat.natCast_toNat hS] at hle
        exact hle.trans (le_max_left _ _)

end CompleteAnticomplete

/-! ### 2. `C₅` Neighborhood Partition, Characterizations, Disjointness, and Symmetries -/

section PartitionDefs

variable {V : Type*} {G : SimpleGraph V}

/-- `A_i` around an induced 5-cycle `c`: vertices outside `c` whose unique neighbor on `c` is
`c i`. -/
@[expose] def setA (c : cycleGraph 5 ↪g G) (i : Fin 5) : Set V :=
  {u : V | u ∉ Set.range c ∧ ∀ j : Fin 5, G.Adj u (c j) ↔ j = i}

/-- `B_i` around an induced 5-cycle `c`: vertices outside `c` whose neighbors on `c` are `c i` and
`c (i + 1)`. -/
@[expose] def setB (c : cycleGraph 5 ↪g G) (i : Fin 5) : Set V :=
  {u : V | u ∉ Set.range c ∧ ∀ j : Fin 5, G.Adj u (c j) ↔ j = i ∨ j = i + 1}

/-- `X_i` around an induced 5-cycle `c`: vertices outside `c` whose neighbors on `c` are
`c (i - 1)` and `c (i + 1)`. -/
@[expose] def setX (c : cycleGraph 5 ↪g G) (i : Fin 5) : Set V :=
  {u : V | u ∉ Set.range c ∧ ∀ j : Fin 5, G.Adj u (c j) ↔ j = i - 1 ∨ j = i + 1}

/-- `Y_i` around an induced 5-cycle `c`: vertices outside `c` whose neighbors on `c` are
`c (i - 1)`, `c i`, and `c (i + 1)`. -/
@[expose] def setY (c : cycleGraph 5 ↪g G) (i : Fin 5) : Set V :=
  {u : V | u ∉ Set.range c ∧ ∀ j : Fin 5, G.Adj u (c j) ↔ j = i - 1 ∨ j = i ∨ j = i + 1}

/-- `Z_i` around an induced 5-cycle `c`: vertices outside `c` whose neighbors on `c` are
`c (i - 2)`, `c i`, and `c (i + 2)`. -/
@[expose] def setZ (c : cycleGraph 5 ↪g G) (i : Fin 5) : Set V :=
  {u : V | u ∉ Set.range c ∧ ∀ j : Fin 5, G.Adj u (c j) ↔ j = i - 2 ∨ j = i ∨ j = i + 2}

/-- `T` around an induced 5-cycle `c`: vertices outside `c` with no neighbors on `c`. -/
@[expose] def setT (c : cycleGraph 5 ↪g G) : Set V :=
  {u : V | u ∉ Set.range c ∧ ∀ j : Fin 5, ¬ G.Adj u (c j)}

/-- `A = ⋃ i, A_i`. -/
@[expose] def unionA (c : cycleGraph 5 ↪g G) : Set V := ⋃ i : Fin 5, setA c i
/-- `B = ⋃ i, B_i`. -/
@[expose] def unionB (c : cycleGraph 5 ↪g G) : Set V := ⋃ i : Fin 5, setB c i
/-- `X = ⋃ i, X_i`. -/
@[expose] def unionX (c : cycleGraph 5 ↪g G) : Set V := ⋃ i : Fin 5, setX c i
/-- `Y = ⋃ i, Y_i`. -/
@[expose] def unionY (c : cycleGraph 5 ↪g G) : Set V := ⋃ i : Fin 5, setY c i
/-- `Z = ⋃ i, Z_i`. -/
@[expose] def unionZ (c : cycleGraph 5 ↪g G) : Set V := ⋃ i : Fin 5, setZ c i

lemma setA_def (c : cycleGraph 5 ↪g G) (i : Fin 5) :
    setA c i = {u : V | u ∉ Set.range c ∧ ∀ j : Fin 5, G.Adj u (c j) ↔ j = i} := rfl
lemma setB_def (c : cycleGraph 5 ↪g G) (i : Fin 5) :
    setB c i = {u : V | u ∉ Set.range c ∧ ∀ j : Fin 5, G.Adj u (c j) ↔ j = i ∨ j = i + 1} := rfl
lemma setX_def (c : cycleGraph 5 ↪g G) (i : Fin 5) :
    setX c i = {u : V | u ∉ Set.range c ∧ ∀ j : Fin 5, G.Adj u (c j) ↔ j = i - 1 ∨ j = i + 1} := rfl
lemma setY_def (c : cycleGraph 5 ↪g G) (i : Fin 5) :
    setY c i =
      {u : V | u ∉ Set.range c ∧ ∀ j : Fin 5, G.Adj u (c j) ↔ j = i - 1 ∨ j = i ∨ j = i + 1} := rfl
lemma setZ_def (c : cycleGraph 5 ↪g G) (i : Fin 5) :
    setZ c i =
      {u : V | u ∉ Set.range c ∧ ∀ j : Fin 5, G.Adj u (c j) ↔ j = i - 2 ∨ j = i ∨ j = i + 2} := rfl
lemma setT_def (c : cycleGraph 5 ↪g G) :
    setT c = {u : V | u ∉ Set.range c ∧ ∀ j : Fin 5, ¬ G.Adj u (c j)} := rfl

@[simp, grind =] lemma mem_setA {c : cycleGraph 5 ↪g G} {i : Fin 5} {u : V} :
    u ∈ setA c i ↔ u ∉ Set.range c ∧ ∀ j : Fin 5, G.Adj u (c j) ↔ j = i := Iff.rfl
@[simp, grind =] lemma mem_setB {c : cycleGraph 5 ↪g G} {i : Fin 5} {u : V} :
    u ∈ setB c i ↔ u ∉ Set.range c ∧ ∀ j : Fin 5, G.Adj u (c j) ↔ j = i ∨ j = i + 1 := Iff.rfl
@[simp, grind =] lemma mem_setX {c : cycleGraph 5 ↪g G} {i : Fin 5} {u : V} :
    u ∈ setX c i ↔ u ∉ Set.range c ∧ ∀ j : Fin 5, G.Adj u (c j) ↔ j = i - 1 ∨ j = i + 1 := Iff.rfl
@[simp, grind =] lemma mem_setY {c : cycleGraph 5 ↪g G} {i : Fin 5} {u : V} :
    u ∈ setY c i ↔
      u ∉ Set.range c ∧ ∀ j : Fin 5, G.Adj u (c j) ↔ j = i - 1 ∨ j = i ∨ j = i + 1 := Iff.rfl
@[simp, grind =] lemma mem_setZ {c : cycleGraph 5 ↪g G} {i : Fin 5} {u : V} :
    u ∈ setZ c i ↔
      u ∉ Set.range c ∧ ∀ j : Fin 5, G.Adj u (c j) ↔ j = i - 2 ∨ j = i ∨ j = i + 2 := Iff.rfl
@[simp, grind =] lemma mem_setT {c : cycleGraph 5 ↪g G} {u : V} :
    u ∈ setT c ↔ u ∉ Set.range c ∧ ∀ j : Fin 5, ¬ G.Adj u (c j) := Iff.rfl

@[simp, grind =] lemma mem_unionA {c : cycleGraph 5 ↪g G} {u : V} :
    u ∈ unionA c ↔ ∃ i : Fin 5, u ∈ setA c i := Set.mem_iUnion
@[simp, grind =] lemma mem_unionB {c : cycleGraph 5 ↪g G} {u : V} :
    u ∈ unionB c ↔ ∃ i : Fin 5, u ∈ setB c i := Set.mem_iUnion
@[simp, grind =] lemma mem_unionX {c : cycleGraph 5 ↪g G} {u : V} :
    u ∈ unionX c ↔ ∃ i : Fin 5, u ∈ setX c i := Set.mem_iUnion
@[simp, grind =] lemma mem_unionY {c : cycleGraph 5 ↪g G} {u : V} :
    u ∈ unionY c ↔ ∃ i : Fin 5, u ∈ setY c i := Set.mem_iUnion
@[simp, grind =] lemma mem_unionZ {c : cycleGraph 5 ↪g G} {u : V} :
    u ∈ unionZ c ↔ ∃ i : Fin 5, u ∈ setZ c i := Set.mem_iUnion

lemma subset_unionA (c : cycleGraph 5 ↪g G) (i : Fin 5) : setA c i ⊆ unionA c :=
  Set.subset_iUnion (setA c) i
lemma subset_unionB (c : cycleGraph 5 ↪g G) (i : Fin 5) : setB c i ⊆ unionB c :=
  Set.subset_iUnion (setB c) i
lemma subset_unionX (c : cycleGraph 5 ↪g G) (i : Fin 5) : setX c i ⊆ unionX c :=
  Set.subset_iUnion (setX c) i
lemma subset_unionY (c : cycleGraph 5 ↪g G) (i : Fin 5) : setY c i ⊆ unionY c :=
  Set.subset_iUnion (setY c) i
lemma subset_unionZ (c : cycleGraph 5 ↪g G) (i : Fin 5) : setZ c i ⊆ unionZ c :=
  Set.subset_iUnion (setZ c) i

/-- Exact `N(u) ∩ C = {v_i}` characterization of `setA c i`. -/
theorem mem_setA_iff_neighborSet_inter {c : cycleGraph 5 ↪g G} {i : Fin 5} {u : V} :
    u ∈ setA c i ↔ u ∉ Set.range c ∧ G.neighborSet u ∩ Set.range c = {c i} := by
  refine and_congr_right fun _ ↦ ⟨fun h ↦ Set.ext fun v ↦ ?_, fun h j ↦ ?_⟩
  · exact ⟨fun ⟨hadj, j, hj⟩ ↦ by subst hj; exact congrArg c ((h j).mp hadj),
      fun hv ↦ hv.symm ▸ ⟨(h i).mpr rfl, i, rfl⟩⟩
  · simpa [Set.mem_inter_iff, mem_neighborSet, c.injective.eq_iff] using Set.ext_iff.mp h (c j)

/-- Exact `N(u) ∩ C = {v_i, v_{i+1}}` characterization of `setB c i`. -/
theorem mem_setB_iff_neighborSet_inter {c : cycleGraph 5 ↪g G} {i : Fin 5} {u : V} :
    u ∈ setB c i ↔ u ∉ Set.range c ∧ G.neighborSet u ∩ Set.range c = {c i, c (i + 1)} := by
  refine and_congr_right fun _ ↦ ⟨fun h ↦ Set.ext fun v ↦ ?_, fun h j ↦ ?_⟩
  · refine ⟨fun ⟨hadj, j, hj⟩ ↦ by subst hj; exact ((h j).mp hadj).imp (congrArg c) (congrArg c),
      ?_⟩
    rintro (rfl | rfl)
    · exact ⟨(h i).mpr (.inl rfl), i, rfl⟩
    · exact ⟨(h (i + 1)).mpr (.inr rfl), i + 1, rfl⟩
  · simpa [Set.mem_inter_iff, mem_neighborSet, c.injective.eq_iff] using Set.ext_iff.mp h (c j)

/-- Exact `N(u) ∩ C = {v_{i-1}, v_{i+1}}` characterization of `setX c i`. -/
theorem mem_setX_iff_neighborSet_inter {c : cycleGraph 5 ↪g G} {i : Fin 5} {u : V} :
    u ∈ setX c i ↔ u ∉ Set.range c ∧ G.neighborSet u ∩ Set.range c = {c (i - 1), c (i + 1)} := by
  refine and_congr_right fun _ ↦ ⟨fun h ↦ Set.ext fun v ↦ ?_, fun h j ↦ ?_⟩
  · refine ⟨fun ⟨hadj, j, hj⟩ ↦ by subst hj; exact ((h j).mp hadj).imp (congrArg c) (congrArg c),
      ?_⟩
    rintro (rfl | rfl)
    · exact ⟨(h (i - 1)).mpr (.inl rfl), i - 1, rfl⟩
    · exact ⟨(h (i + 1)).mpr (.inr rfl), i + 1, rfl⟩
  · simpa [Set.mem_inter_iff, mem_neighborSet, c.injective.eq_iff] using Set.ext_iff.mp h (c j)

/-- Exact `N(u) ∩ C = {v_{i-1}, v_i, v_{i+1}}` characterization of `setY c i`. -/
theorem mem_setY_iff_neighborSet_inter {c : cycleGraph 5 ↪g G} {i : Fin 5} {u : V} :
    u ∈ setY c i ↔
      u ∉ Set.range c ∧ G.neighborSet u ∩ Set.range c = {c (i - 1), c i, c (i + 1)} := by
  refine and_congr_right fun _ ↦ ⟨fun h ↦ Set.ext fun v ↦ ?_, fun h j ↦ ?_⟩
  · refine ⟨fun ⟨hadj, j, hj⟩ ↦ by subst hj; rcases (h j).mp hadj with rfl | rfl | rfl <;> simp,
      ?_⟩
    rintro (rfl | rfl | rfl)
    · exact ⟨(h (i - 1)).mpr (.inl rfl), i - 1, rfl⟩
    · exact ⟨(h i).mpr (.inr (.inl rfl)), i, rfl⟩
    · exact ⟨(h (i + 1)).mpr (.inr (.inr rfl)), i + 1, rfl⟩
  · simpa [Set.mem_inter_iff, mem_neighborSet, c.injective.eq_iff] using Set.ext_iff.mp h (c j)

/-- Exact `N(u) ∩ C = {v_{i-2}, v_i, v_{i+2}}` characterization of `setZ c i`. -/
theorem mem_setZ_iff_neighborSet_inter {c : cycleGraph 5 ↪g G} {i : Fin 5} {u : V} :
    u ∈ setZ c i ↔
      u ∉ Set.range c ∧ G.neighborSet u ∩ Set.range c = {c (i - 2), c i, c (i + 2)} := by
  refine and_congr_right fun _ ↦ ⟨fun h ↦ Set.ext fun v ↦ ?_, fun h j ↦ ?_⟩
  · refine ⟨fun ⟨hadj, j, hj⟩ ↦ by subst hj; rcases (h j).mp hadj with rfl | rfl | rfl <;> simp,
      ?_⟩
    rintro (rfl | rfl | rfl)
    · exact ⟨(h (i - 2)).mpr (.inl rfl), i - 2, rfl⟩
    · exact ⟨(h i).mpr (.inr (.inl rfl)), i, rfl⟩
    · exact ⟨(h (i + 2)).mpr (.inr (.inr rfl)), i + 2, rfl⟩
  · simpa [Set.mem_inter_iff, mem_neighborSet, c.injective.eq_iff] using Set.ext_iff.mp h (c j)

/-- Exact `N(u) ∩ C = ∅` characterization of `setT c`. -/
theorem mem_setT_iff_neighborSet_inter {c : cycleGraph 5 ↪g G} {u : V} :
    u ∈ setT c ↔ u ∉ Set.range c ∧ G.neighborSet u ∩ Set.range c = ∅ := by
  refine and_congr_right fun _ ↦ ⟨fun h ↦ Set.eq_empty_iff_forall_notMem.mpr ?_, fun h j hadj ↦ ?_⟩
  · rintro _ ⟨hadj, j, rfl⟩; exact h j hadj
  · exact Set.eq_empty_iff_forall_notMem.mp h (c j) ⟨hadj, j, rfl⟩

/-- Index type for the 26 parts of the `C₅` vertex partition. -/
inductive CycleFivePart : Type
  | cycle | partA (i : Fin 5) | partB (i : Fin 5) | partX (i : Fin 5)
  | partY (i : Fin 5) | partZ (i : Fin 5) | partT
  deriving DecidableEq

/-- Set assigned to each of the 26 `CycleFivePart` indices. -/
@[expose] def cycleFivePartSet (c : cycleGraph 5 ↪g G) : CycleFivePart → Set V
  | .cycle => Set.range c | .partA i => setA c i | .partB i => setB c i | .partX i => setX c i
  | .partY i => setY c i | .partZ i => setZ c i | .partT => setT c

private def cycleFivePartPattern : CycleFivePart → Option (Finset (Fin 5))
  | .cycle => none | .partA i => some {i} | .partB i => some {i, i + 1}
  | .partX i => some {i - 1, i + 1} | .partY i => some {i - 1, i, i + 1}
  | .partZ i => some {i - 2, i, i + 2} | .partT => some ∅

private lemma cycleFivePartPattern_injective : Injective cycleFivePartPattern := by
  intro p q h; cases p <;> cases q <;> revert h <;> decide +revert

private noncomputable def vertexPattern (c : cycleGraph 5 ↪g G) (u : V) :
    Option (Finset (Fin 5)) := by
  classical
  exact if u ∈ Set.range c then none else some (Finset.univ.filter (fun j ↦ G.Adj u (c j)))

private lemma vertexPattern_eq_of_mem {c : cycleGraph 5 ↪g G} {p : CycleFivePart} {u : V}
    (hu : u ∈ cycleFivePartSet c p) : vertexPattern c u = cycleFivePartPattern p := by
  classical
  cases p
  · simp [vertexPattern, cycleFivePartPattern, show u ∈ Set.range c from hu]
  all_goals
    simp only [vertexPattern, hu.1, ↓reduceIte, cycleFivePartPattern, Option.some.injEq]
    ext j; simp [hu.2 j]

/-- All 26 parts (`Set.range c`, `setA c i`, `setB c i`, `setX c i`, `setY c i`, `setZ c i`,
`setT c`) are pairwise disjoint. -/
theorem pairwise_disjoint_cycleFivePartSet (c : cycleGraph 5 ↪g G) :
    Pairwise (Disjoint on cycleFivePartSet c) := by
  intro p q hpq; rw [Function.onFun, Set.disjoint_left]; intro u hup huq
  exact hpq (cycleFivePartPattern_injective
    ((vertexPattern_eq_of_mem hup).symm.trans (vertexPattern_eq_of_mem huq)))

theorem disjoint_setA {c : cycleGraph 5 ↪g G} {i j : Fin 5} (hij : i ≠ j) :
    Disjoint (setA c i) (setA c j) :=
  pairwise_disjoint_cycleFivePartSet c (fun h ↦ hij (CycleFivePart.partA.inj h))

theorem disjoint_setZ {c : cycleGraph 5 ↪g G} {i j : Fin 5} (hij : i ≠ j) :
    Disjoint (setZ c i) (setZ c j) :=
  pairwise_disjoint_cycleFivePartSet c (fun h ↦ hij (CycleFivePart.partZ.inj h))

/-! #### Dihedral Symmetry Transport (`cycleFiveRotate`, `cycleFiveReflect`) -/

theorem range_comp_cycleFiveRotate (c : cycleGraph 5 ↪g G) (k : Fin 5) :
    Set.range (c.comp (cycleFiveRotate k).toEmbedding) = Set.range c := by
  ext v; simp only [Set.mem_range]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨j + k, hj⟩, fun ⟨j, hj⟩ ↦ ⟨j - k, by simpa using hj⟩⟩

theorem range_comp_cycleFiveReflect (c : cycleGraph 5 ↪g G) :
    Set.range (c.comp cycleFiveReflect.toEmbedding) = Set.range c := by
  ext v; simp only [Set.mem_range]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨-j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨-j, by simpa using hj⟩⟩

private lemma rotate_set_eq (c : cycleGraph 5 ↪g G) (k : Fin 5) (P Q : Fin 5 → Prop)
    (hrel : ∀ j : Fin 5, P j ↔ Q (j + k)) :
    {u : V | u ∉ Set.range (c.comp (cycleFiveRotate k).toEmbedding) ∧
      ∀ j, G.Adj u ((c.comp (cycleFiveRotate k).toEmbedding) j) ↔ P j} =
      {u : V | u ∉ Set.range c ∧ ∀ j, G.Adj u (c j) ↔ Q j} := by
  ext u; simp only [Set.mem_ofPred_eq, range_comp_cycleFiveRotate]
  exact and_congr_right fun _ ↦
    ⟨fun h j ↦ by simpa using (h (j - k)).trans (hrel (j - k)),
     fun h j ↦ (h (j + k)).trans (hrel j).symm⟩

private lemma reflect_set_eq (c : cycleGraph 5 ↪g G) (P Q : Fin 5 → Prop)
    (hrel : ∀ j : Fin 5, P j ↔ Q (-j)) :
    {u : V | u ∉ Set.range (c.comp cycleFiveReflect.toEmbedding) ∧
      ∀ j, G.Adj u ((c.comp cycleFiveReflect.toEmbedding) j) ↔ P j} =
      {u : V | u ∉ Set.range c ∧ ∀ j, G.Adj u (c j) ↔ Q j} := by
  ext u; simp only [Set.mem_ofPred_eq, range_comp_cycleFiveReflect]
  exact and_congr_right fun _ ↦
    ⟨fun h j ↦ by simpa using (h (-j)).trans (hrel (-j)),
     fun h j ↦ (h (-j)).trans (hrel j).symm⟩

@[simp] theorem setA_comp_cycleFiveRotate (c : cycleGraph 5 ↪g G) (k i : Fin 5) :
    setA (c.comp (cycleFiveRotate k).toEmbedding) i = setA c (i + k) :=
  rotate_set_eq c k _ _ (by fin_cases i <;> fin_cases k <;> decide)

@[simp] theorem setB_comp_cycleFiveRotate (c : cycleGraph 5 ↪g G) (k i : Fin 5) :
    setB (c.comp (cycleFiveRotate k).toEmbedding) i = setB c (i + k) :=
  rotate_set_eq c k _ _ (by fin_cases i <;> fin_cases k <;> decide)

@[simp] theorem setX_comp_cycleFiveRotate (c : cycleGraph 5 ↪g G) (k i : Fin 5) :
    setX (c.comp (cycleFiveRotate k).toEmbedding) i = setX c (i + k) :=
  rotate_set_eq c k _ _ (by fin_cases i <;> fin_cases k <;> decide)

@[simp] theorem setY_comp_cycleFiveRotate (c : cycleGraph 5 ↪g G) (k i : Fin 5) :
    setY (c.comp (cycleFiveRotate k).toEmbedding) i = setY c (i + k) :=
  rotate_set_eq c k _ _ (by fin_cases i <;> fin_cases k <;> decide)

@[simp] theorem setZ_comp_cycleFiveRotate (c : cycleGraph 5 ↪g G) (k i : Fin 5) :
    setZ (c.comp (cycleFiveRotate k).toEmbedding) i = setZ c (i + k) :=
  rotate_set_eq c k _ _ (by fin_cases i <;> fin_cases k <;> decide)

@[simp] theorem setT_comp_cycleFiveRotate (c : cycleGraph 5 ↪g G) (k : Fin 5) :
    setT (c.comp (cycleFiveRotate k).toEmbedding) = setT c := by
  ext u; simp only [mem_setT, range_comp_cycleFiveRotate]
  exact and_congr_right fun _ ↦ ⟨fun h j ↦ by simpa using h (j - k), fun h j ↦ h (j + k)⟩

@[simp] theorem setA_comp_cycleFiveReflect (c : cycleGraph 5 ↪g G) (i : Fin 5) :
    setA (c.comp cycleFiveReflect.toEmbedding) i = setA c (-i) :=
  reflect_set_eq c _ _ (by fin_cases i <;> decide)

@[simp] theorem setB_comp_cycleFiveReflect (c : cycleGraph 5 ↪g G) (i : Fin 5) :
    setB (c.comp cycleFiveReflect.toEmbedding) i = setB c (-i - 1) :=
  reflect_set_eq c _ _ (by fin_cases i <;> decide)

@[simp] theorem setX_comp_cycleFiveReflect (c : cycleGraph 5 ↪g G) (i : Fin 5) :
    setX (c.comp cycleFiveReflect.toEmbedding) i = setX c (-i) :=
  reflect_set_eq c _ _ (by fin_cases i <;> decide)

@[simp] theorem setY_comp_cycleFiveReflect (c : cycleGraph 5 ↪g G) (i : Fin 5) :
    setY (c.comp cycleFiveReflect.toEmbedding) i = setY c (-i) :=
  reflect_set_eq c _ _ (by fin_cases i <;> decide)

@[simp] theorem setZ_comp_cycleFiveReflect (c : cycleGraph 5 ↪g G) (i : Fin 5) :
    setZ (c.comp cycleFiveReflect.toEmbedding) i = setZ c (-i) :=
  reflect_set_eq c _ _ (by fin_cases i <;> decide)

@[simp] theorem setT_comp_cycleFiveReflect (c : cycleGraph 5 ↪g G) :
    setT (c.comp cycleFiveReflect.toEmbedding) = setT c := by
  ext u; simp only [mem_setT, range_comp_cycleFiveReflect]
  exact and_congr_right fun _ ↦ ⟨fun h j ↦ by simpa using h (-j), fun h j ↦ h (-j)⟩

@[simp] theorem unionA_comp_cycleFiveRotate (c : cycleGraph 5 ↪g G) (k : Fin 5) :
    unionA (c.comp (cycleFiveRotate k).toEmbedding) = unionA c := by
  ext u; simp only [mem_unionA, setA_comp_cycleFiveRotate]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i + k, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i - k, by simpa using hi⟩⟩
@[simp] theorem unionB_comp_cycleFiveRotate (c : cycleGraph 5 ↪g G) (k : Fin 5) :
    unionB (c.comp (cycleFiveRotate k).toEmbedding) = unionB c := by
  ext u; simp only [mem_unionB, setB_comp_cycleFiveRotate]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i + k, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i - k, by simpa using hi⟩⟩
@[simp] theorem unionX_comp_cycleFiveRotate (c : cycleGraph 5 ↪g G) (k : Fin 5) :
    unionX (c.comp (cycleFiveRotate k).toEmbedding) = unionX c := by
  ext u; simp only [mem_unionX, setX_comp_cycleFiveRotate]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i + k, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i - k, by simpa using hi⟩⟩
@[simp] theorem unionY_comp_cycleFiveRotate (c : cycleGraph 5 ↪g G) (k : Fin 5) :
    unionY (c.comp (cycleFiveRotate k).toEmbedding) = unionY c := by
  ext u; simp only [mem_unionY, setY_comp_cycleFiveRotate]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i + k, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i - k, by simpa using hi⟩⟩
@[simp] theorem unionZ_comp_cycleFiveRotate (c : cycleGraph 5 ↪g G) (k : Fin 5) :
    unionZ (c.comp (cycleFiveRotate k).toEmbedding) = unionZ c := by
  ext u; simp only [mem_unionZ, setZ_comp_cycleFiveRotate]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i + k, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i - k, by simpa using hi⟩⟩
@[simp] theorem unionA_comp_cycleFiveReflect (c : cycleGraph 5 ↪g G) :
    unionA (c.comp cycleFiveReflect.toEmbedding) = unionA c := by
  ext u; simp only [mem_unionA, setA_comp_cycleFiveReflect]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨-i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨-i, by simpa using hi⟩⟩
@[simp] theorem unionB_comp_cycleFiveReflect (c : cycleGraph 5 ↪g G) :
    unionB (c.comp cycleFiveReflect.toEmbedding) = unionB c := by
  ext u; simp only [mem_unionB, setB_comp_cycleFiveReflect]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨-i - 1, hi⟩, fun ⟨i, hi⟩ ↦ ⟨-i - 1, ?_⟩⟩
  have hneg : -(-i - 1) - 1 = i := by fin_cases i <;> decide
  rwa [hneg]
@[simp] theorem unionX_comp_cycleFiveReflect (c : cycleGraph 5 ↪g G) :
    unionX (c.comp cycleFiveReflect.toEmbedding) = unionX c := by
  ext u; simp only [mem_unionX, setX_comp_cycleFiveReflect]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨-i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨-i, by simpa using hi⟩⟩
@[simp] theorem unionY_comp_cycleFiveReflect (c : cycleGraph 5 ↪g G) :
    unionY (c.comp cycleFiveReflect.toEmbedding) = unionY c := by
  ext u; simp only [mem_unionY, setY_comp_cycleFiveReflect]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨-i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨-i, by simpa using hi⟩⟩
@[simp] theorem unionZ_comp_cycleFiveReflect (c : cycleGraph 5 ↪g G) :
    unionZ (c.comp cycleFiveReflect.toEmbedding) = unionZ c := by
  ext u; simp only [mem_unionZ, setZ_comp_cycleFiveReflect]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨-i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨-i, by simpa using hi⟩⟩

end PartitionDefs

/-! ### 3. Neighborhood Cardinality Bound and Full Partition -/

section PartitionTheorem

variable {V : Type*} {G : SimpleGraph V}

lemma cycleFive_adj_add_one (c : cycleGraph 5 ↪g G) (i : Fin 5) : G.Adj (c i) (c (i + 1)) :=
  c.map_adj_iff.mpr (by fin_cases i <;> decide)
lemma cycleFive_adj_sub_one (c : cycleGraph 5 ↪g G) (i : Fin 5) : G.Adj (c i) (c (i - 1)) :=
  c.map_adj_iff.mpr (by fin_cases i <;> decide)
lemma not_cycleFive_adj_add_two (c : cycleGraph 5 ↪g G) (i : Fin 5) : ¬ G.Adj (c i) (c (i + 2)) :=
  mt c.map_adj_iff.mp (by fin_cases i <;> decide)
lemma not_cycleFive_adj_sub_two (c : cycleGraph 5 ↪g G) (i : Fin 5) : ¬ G.Adj (c i) (c (i - 2)) :=
  mt c.map_adj_iff.mp (by fin_cases i <;> decide)
lemma cycleFive_ne (c : cycleGraph 5 ↪g G) {i j : Fin 5} (hij : i ≠ j) : c i ≠ c j :=
  c.injective.ne hij

private lemma not_four_adj_of_gem_free (hgem : G.IsInducedSubgraphFree gemGraph)
    (c : cycleGraph 5 ↪g G) {u : V} (i : Fin 5)
    (h0 : G.Adj u (c i)) (h1 : G.Adj u (c (i + 1)))
    (h2 : G.Adj u (c (i + 2))) (h3 : G.Adj u (c (i + 3))) : False :=
  ((isInducedSubgraphFree_iff G gemGraph).mp hgem).false
    (gemEmbeddingOfVertices u (c i) (c (i + 1)) (c (i + 2)) (c (i + 3))
      (c.injective.ne (by fin_cases i <;> decide))
      (c.injective.ne (by fin_cases i <;> decide))
      (c.injective.ne (by fin_cases i <;> decide))
      h0 h1 h2 h3
      (c.map_adj_iff.mpr (by fin_cases i <;> decide))
      (c.map_adj_iff.mpr (by fin_cases i <;> decide))
      (c.map_adj_iff.mpr (by fin_cases i <;> decide))
      (mt c.map_adj_iff.mp (by fin_cases i <;> decide))
      (mt c.map_adj_iff.mp (by fin_cases i <;> decide))
      (mt c.map_adj_iff.mp (by fin_cases i <;> decide)))

private lemma fin_five_subset_classification :
    ∀ s : Finset (Fin 5), (∀ i : Fin 5, ¬ ({i, i + 1, i + 2, i + 3} ⊆ s)) →
      (∀ j, j ∉ s) ∨
        (∃ i, ∀ j, j ∈ s ↔ j = i) ∨
        (∃ i, ∀ j, j ∈ s ↔ j = i ∨ j = i + 1) ∨
        (∃ i, ∀ j, j ∈ s ↔ j = i - 1 ∨ j = i + 1) ∨
        (∃ i, ∀ j, j ∈ s ↔ j = i - 1 ∨ j = i ∨ j = i + 1) ∨
        (∃ i, ∀ j, j ∈ s ↔ j = i - 2 ∨ j = i ∨ j = i + 2) := by decide

/-- Every vertex of a gem-free graph containing `c : cycleGraph 5 ↪g G` belongs to `Set.range c`,
`unionA c`, `unionB c`, `unionX c`, `unionY c`, `unionZ c`, or `setT c`. -/
theorem mem_cycleFive_partition_of_gem_free (hgem : G.IsInducedSubgraphFree gemGraph)
    (c : cycleGraph 5 ↪g G) (u : V) :
    u ∈ Set.range c ∨ u ∈ unionA c ∨ u ∈ unionB c ∨ u ∈ unionX c ∨
      u ∈ unionY c ∨ u ∈ unionZ c ∨ u ∈ setT c := by
  classical
  by_cases hu : u ∈ Set.range c
  · exact .inl hu
  · right
    let s : Finset (Fin 5) := Finset.univ.filter (fun j ↦ G.Adj u (c j))
    have hs_mem : ∀ j : Fin 5, j ∈ s ↔ G.Adj u (c j) := fun j ↦ by simp [s]
    have hno4 : ∀ i : Fin 5, ¬ ({i, i + 1, i + 2, i + 3} ⊆ s) := fun i hsub ↦ by
      have hm : ∀ k ∈ ({i, i + 1, i + 2, i + 3} : Finset (Fin 5)), G.Adj u (c k) :=
        fun k hk ↦ (hs_mem k).mp (hsub hk)
      exact not_four_adj_of_gem_free hgem c i
        (hm i (by simp)) (hm (i + 1) (by simp)) (hm (i + 2) (by simp)) (hm (i + 3) (by simp))
    rcases fin_five_subset_classification s hno4 with
        hT | ⟨i, hA⟩ | ⟨i, hB⟩ | ⟨i, hX⟩ | ⟨i, hY⟩ | ⟨i, hZ⟩
    · exact .inr (.inr (.inr (.inr (.inr ⟨hu, fun j ↦ (hs_mem j).not.mp (hT j)⟩))))
    · exact .inl (mem_unionA.mpr ⟨i, hu, fun j ↦ (hs_mem j).symm.trans (hA j)⟩)
    · exact .inr (.inl (mem_unionB.mpr ⟨i, hu, fun j ↦ (hs_mem j).symm.trans (hB j)⟩))
    · exact .inr (.inr (.inl (mem_unionX.mpr ⟨i, hu, fun j ↦ (hs_mem j).symm.trans (hX j)⟩)))
    · exact .inr (.inr (.inr (.inl (mem_unionY.mpr ⟨i, hu, fun j ↦ (hs_mem j).symm.trans (hY j)⟩))))
    · exact .inr (.inr (.inr (.inr (.inl
        (mem_unionZ.mpr ⟨i, hu, fun j ↦ (hs_mem j).symm.trans (hZ j)⟩)))))

/-- Membership case-split across `C ∪ A ∪ B ∪ X ∪ Y ∪ Z ∪ T` for `(P₂ + P₃, gem)`-free graphs. -/
theorem mem_cycleFive_partition (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G) (u : V) :
    u ∈ Set.range c ∨ u ∈ unionA c ∨ u ∈ unionB c ∨ u ∈ unionX c ∨
      u ∈ unionY c ∨ u ∈ unionZ c ∨ u ∈ setT c :=
  mem_cycleFive_partition_of_gem_free hG.2 c u

/-- Every vertex `u` outside an induced `C₅` in a gem-free graph satisfies `|N(u) ∩ C| ≤ 3`. -/
theorem ncard_neighborSet_inter_range_le_three_of_gem_free
    (hgem : G.IsInducedSubgraphFree gemGraph) (c : cycleGraph 5 ↪g G) {u : V}
    (hu : u ∉ Set.range c) :
    (G.neighborSet u ∩ Set.range c).ncard ≤ 3 := by
  have ncard_pair (a b : V) : ({a, b} : Set V).ncard ≤ 3 :=
    (Set.ncard_insert_le a {b}).trans (by simp)
  have ncard_triple (a b d : V) : ({a, b, d} : Set V).ncard ≤ 3 :=
    (Set.ncard_insert_le a {b, d}).trans (Nat.add_le_add_right (Set.ncard_insert_le b {d}) 1
      |>.trans (by simp))
  rcases (mem_cycleFive_partition_of_gem_free hgem c u).resolve_left hu with
      hA | hB | hX | hY | hZ | hi
  · obtain ⟨i, hi⟩ := mem_unionA.mp hA; rw [(mem_setA_iff_neighborSet_inter.mp hi).2]; simp
  · obtain ⟨i, hi⟩ := mem_unionB.mp hB; rw [(mem_setB_iff_neighborSet_inter.mp hi).2]
    exact ncard_pair _ _
  · obtain ⟨i, hi⟩ := mem_unionX.mp hX; rw [(mem_setX_iff_neighborSet_inter.mp hi).2]
    exact ncard_pair _ _
  · obtain ⟨i, hi⟩ := mem_unionY.mp hY; rw [(mem_setY_iff_neighborSet_inter.mp hi).2]
    exact ncard_triple _ _ _
  · obtain ⟨i, hi⟩ := mem_unionZ.mp hZ; rw [(mem_setZ_iff_neighborSet_inter.mp hi).2]
    exact ncard_triple _ _ _
  · rw [(mem_setT_iff_neighborSet_inter.mp hi).2]; simp

/-- For any `(P₂ + P₃, gem)`-free graph `G` and `u ∉ C`, `|N(u) ∩ C| ≤ 3`. -/
theorem ncard_neighborSet_inter_range_le_three (hG : IsP2P3GemFree G)
    (c : cycleGraph 5 ↪g G) {u : V} (hu : u ∉ Set.range c) :
    (G.neighborSet u ∩ Set.range c).ncard ≤ 3 :=
  ncard_neighborSet_inter_range_le_three_of_gem_free hG.2 c hu

/-- Full vertex-set decomposition `V(G) = C ∪ A ∪ B ∪ X ∪ Y ∪ Z ∪ T` around any induced `C₅`. -/
theorem univ_eq_cycleFive_partition (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G) :
    (Set.univ : Set V) =
      Set.range c ∪ unionA c ∪ unionB c ∪ unionX c ∪ unionY c ∪ unionZ c ∪ setT c := by
  ext u
  simp only [Set.mem_univ, Set.mem_union, true_iff]
  rcases mem_cycleFive_partition hG c u with h | h | h | h | h | h | h
  · exact .inl (.inl (.inl (.inl (.inl (.inl h)))))
  · exact .inl (.inl (.inl (.inl (.inl (.inr h)))))
  · exact .inl (.inl (.inl (.inl (.inr h))))
  · exact .inl (.inl (.inl (.inr h)))
  · exact .inl (.inl (.inr h))
  · exact .inl (.inr h)
  · exact .inr h

end PartitionTheorem

/-! ### 4. Structural Properties `(𝕆1)`–`(𝕆4)` -/

section LemmaAtoAndYZ

variable {V : Type*} {G : SimpleGraph V}

private lemma not_p2p3_free (hp : G.IsInducedSubgraphFree p2PlusP3Graph)
    (u₁ u₂ w₁ w₂ w₃ : V) (hw₁₃ : w₁ ≠ w₃) (hu₁₂ : G.Adj u₁ u₂)
    (hw₁₂ : G.Adj w₁ w₂) (hw₂₃ : G.Adj w₂ w₃) (hnw₁₃ : ¬ G.Adj w₁ w₃)
    (h11 : ¬ G.Adj u₁ w₁) (h12 : ¬ G.Adj u₁ w₂) (h13 : ¬ G.Adj u₁ w₃)
    (h21 : ¬ G.Adj u₂ w₁) (h22 : ¬ G.Adj u₂ w₂) (h23 : ¬ G.Adj u₂ w₃) : False :=
  ((isInducedSubgraphFree_iff G p2PlusP3Graph).mp hp).false
    (p2PlusP3EmbeddingOfVertices u₁ u₂ w₁ w₂ w₃ hw₁₃ hu₁₂ hw₁₂ hw₂₃ hnw₁₃
      h11 h12 h13 h21 h22 h23)

private lemma not_gem_free (hG : IsP2P3GemFree G) (z a b c d : V)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d)
    (hza : G.Adj z a) (hzb : G.Adj z b) (hzc : G.Adj z c) (hzd : G.Adj z d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hnac : ¬ G.Adj a c) (hnad : ¬ G.Adj a d) (hnbd : ¬ G.Adj b d) : False :=
  ((isInducedSubgraphFree_iff G gemGraph).mp hG.2).false
    (gemEmbeddingOfVertices z a b c d hac had hbd hza hzb hzc hzd hab hbc hcd hnac hnad hnbd)

private lemma fin5_zero_add (i : Fin 5) : (0 : Fin 5) + i = i := zero_add i
private lemma fin5_one_add (i : Fin 5) : (1 : Fin 5) + i = i + 1 := add_comm 1 i
private lemma fin5_two_add (i : Fin 5) : (2 : Fin 5) + i = i + 2 := add_comm 2 i
private lemma fin5_three_add (i : Fin 5) : (3 : Fin 5) + i = i - 2 := by fin_cases i <;> decide
private lemma fin5_four_add (i : Fin 5) : (4 : Fin 5) + i = i - 1 := by fin_cases i <;> decide

/-- `(𝕆1)` under `(P₂ + P₃)`-freeness alone: `A_{i+1} ∪ A_{i-1} ∪ X_i` is anticomplete to
`A_i ∪ B_i ∪ B_{i-1} ∪ Y_i`. -/
theorem ato_O1_of_p2PlusP3_free (hp : G.IsInducedSubgraphFree p2PlusP3Graph)
    (c : cycleGraph 5 ↪g G) (i : Fin 5) :
    AreAnticomplete G (setA c (i + 1) ∪ setA c (i - 1) ∪ setX c i)
      (setA c i ∪ setB c i ∪ setB c (i - 1) ∪ setY c i) := by
  suffices h0 : ∀ c' : cycleGraph 5 ↪g G,
      AreAnticomplete G (setA c' 1 ∪ setA c' 4 ∪ setX c' 0)
        (setA c' 0 ∪ setB c' 0 ∪ setB c' 4 ∪ setY c' 0) by
    simpa only [setA_comp_cycleFiveRotate, setB_comp_cycleFiveRotate,
      setX_comp_cycleFiveRotate, setY_comp_cycleFiveRotate,
      fin5_zero_add, fin5_one_add, fin5_four_add] using
        h0 (c.comp (cycleFiveRotate i).toEmbedding)
  intro c' a ha a' ha' hadj
  have ha_out : a ∉ Set.range c' := by rcases ha with (h | h) | h <;> exact h.1
  have ha0 : ¬ G.Adj a (c' 0) := by
    rcases ha with (h | h) | h <;> exact mt (h.2 0).mp (by decide)
  have ha2 : ¬ G.Adj a (c' 2) := by
    rcases ha with (h | h) | h <;> exact mt (h.2 2).mp (by decide)
  have ha3 : ¬ G.Adj a (c' 3) := by
    rcases ha with (h | h) | h <;> exact mt (h.2 3).mp (by decide)
  have ha'0 : G.Adj a' (c' 0) := by
    rcases ha' with ((h | h) | h) | h
    · exact (h.2 0).mpr rfl
    · exact (h.2 0).mpr (.inl rfl)
    · exact (h.2 0).mpr (.inr rfl)
    · exact (h.2 0).mpr (.inr (.inl rfl))
  have ha'2 : ¬ G.Adj a' (c' 2) := by
    rcases ha' with ((h | h) | h) | h <;> exact mt (h.2 2).mp (by decide)
  have ha'3 : ¬ G.Adj a' (c' 3) := by
    rcases ha' with ((h | h) | h) | h <;> exact mt (h.2 3).mp (by decide)
  exact not_p2p3_free hp (c' 2) (c' 3) a a' (c' 0)
    (fun h ↦ ha_out ⟨0, h.symm⟩)
    (c'.map_adj_iff.mpr (by decide)) hadj ha'0 ha0
    (fun h ↦ ha2 h.symm) (fun h ↦ ha'2 h.symm) (mt c'.map_adj_iff.mp (by decide))
    (fun h ↦ ha3 h.symm) (fun h ↦ ha'3 h.symm) (mt c'.map_adj_iff.mp (by decide))

/-- `(𝕆1)`: `A_{i+1} ∪ A_{i-1} ∪ X_i` is anticomplete to `A_i ∪ B_i ∪ B_{i-1} ∪ Y_i`. -/
theorem ato_O1 (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G) (i : Fin 5) :
    AreAnticomplete G (setA c (i + 1) ∪ setA c (i - 1) ∪ setX c i)
      (setA c i ∪ setB c i ∪ setB c (i - 1) ∪ setY c i) :=
  ato_O1_of_p2PlusP3_free hG.1 c i

/-- `(𝕆2)` under `(P₂ + P₃)`-freeness alone: `A_{i+2} ∪ A_{i-2}` is complete to
`A_i ∪ B_{i-1} ∪ B_i ∪ Y_i`. -/
theorem ato_O2_of_p2PlusP3_free (hp : G.IsInducedSubgraphFree p2PlusP3Graph)
    (c : cycleGraph 5 ↪g G) (i : Fin 5) :
    AreComplete G (setA c (i + 2) ∪ setA c (i - 2))
      (setA c i ∪ setB c (i - 1) ∪ setB c i ∪ setY c i) := by
  suffices h0 : ∀ c' : cycleGraph 5 ↪g G,
      AreComplete G (setA c' 2 ∪ setA c' 3)
        (setA c' 0 ∪ setB c' 4 ∪ setB c' 0 ∪ setY c' 0) by
    simpa only [setA_comp_cycleFiveRotate, setB_comp_cycleFiveRotate,
      setY_comp_cycleFiveRotate, fin5_zero_add, fin5_two_add, fin5_three_add, fin5_four_add]
      using h0 (c.comp (cycleFiveRotate i).toEmbedding)
  intro c' p hp_mem q hq_mem
  by_contra hnad
  have hq0 : G.Adj q (c' 0) := by
    rcases hq_mem with ((h | h) | h) | h
    · exact (h.2 0).mpr rfl
    · exact (h.2 0).mpr (.inr rfl)
    · exact (h.2 0).mpr (.inl rfl)
    · exact (h.2 0).mpr (.inr (.inl rfl))
  have hq2 : ¬ G.Adj q (c' 2) := by
    rcases hq_mem with ((h | h) | h) | h <;> exact mt (h.2 2).mp (by decide)
  have hq3 : ¬ G.Adj q (c' 3) := by
    rcases hq_mem with ((h | h) | h) | h <;> exact mt (h.2 3).mp (by decide)
  rcases hp_mem with hp2 | hp3
  · exact not_p2p3_free hp q (c' 0) p (c' 2) (c' 3)
      (fun h ↦ hp2.1 ⟨3, h.symm⟩) hq0
      ((hp2.2 2).mpr rfl) (c'.map_adj_iff.mpr (by decide)) (mt (hp2.2 3).mp (by decide))
      (fun h ↦ hnad h.symm) hq2 hq3
      (fun h ↦ mt (hp2.2 0).mp (by decide) h.symm)
      (mt c'.map_adj_iff.mp (by decide)) (mt c'.map_adj_iff.mp (by decide))
  · exact not_p2p3_free hp q (c' 0) p (c' 3) (c' 2)
      (fun h ↦ hp3.1 ⟨2, h.symm⟩) hq0
      ((hp3.2 3).mpr rfl) (c'.map_adj_iff.mpr (by decide)) (mt (hp3.2 2).mp (by decide))
      (fun h ↦ hnad h.symm) hq3 hq2
      (fun h ↦ mt (hp3.2 0).mp (by decide) h.symm)
      (mt c'.map_adj_iff.mp (by decide)) (mt c'.map_adj_iff.mp (by decide))

/-- `(𝕆2)`: `A_{i+2} ∪ A_{i-2}` is complete to `A_i ∪ B_{i-1} ∪ B_i ∪ Y_i`. -/
theorem ato_O2 (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G) (i : Fin 5) :
    AreComplete G (setA c (i + 2) ∪ setA c (i - 2))
      (setA c i ∪ setB c (i - 1) ∪ setB c i ∪ setY c i) :=
  ato_O2_of_p2PlusP3_free hG.1 c i

/-- `(𝕆3)` under `(P₂ + P₃)`-freeness alone: `A_i ∪ A_{i+1} ∪ B_i ∪ T` is a stable set. -/
theorem ato_O3_of_p2PlusP3_free (hp : G.IsInducedSubgraphFree p2PlusP3Graph)
    (c : cycleGraph 5 ↪g G) (i : Fin 5) :
    G.IsIndepSet (setA c i ∪ setA c (i + 1) ∪ setB c i ∪ setT c) := by
  suffices h0 : ∀ c' : cycleGraph 5 ↪g G,
      G.IsIndepSet (setA c' 0 ∪ setA c' 1 ∪ setB c' 0 ∪ setT c') by
    simpa only [setA_comp_cycleFiveRotate, setB_comp_cycleFiveRotate,
      setT_comp_cycleFiveRotate, fin5_zero_add, fin5_one_add]
      using h0 (c.comp (cycleFiveRotate i).toEmbedding)
  intro c' u hu v hv _ hadj
  have hno : ∀ w ∈ setA c' 0 ∪ setA c' 1 ∪ setB c' 0 ∪ setT c',
      ¬ G.Adj w (c' 2) ∧ ¬ G.Adj w (c' 3) ∧ ¬ G.Adj w (c' 4) := by
    rintro w (((h | h) | h) | h)
    · exact ⟨mt (h.2 2).mp (by decide), mt (h.2 3).mp (by decide), mt (h.2 4).mp (by decide)⟩
    · exact ⟨mt (h.2 2).mp (by decide), mt (h.2 3).mp (by decide), mt (h.2 4).mp (by decide)⟩
    · exact ⟨mt (h.2 2).mp (by decide), mt (h.2 3).mp (by decide), mt (h.2 4).mp (by decide)⟩
    · exact ⟨h.2 2, h.2 3, h.2 4⟩
  obtain ⟨hu2, hu3, hu4⟩ := hno u hu
  obtain ⟨hv2, hv3, hv4⟩ := hno v hv
  exact not_p2p3_free hp u v (c' 2) (c' 3) (c' 4)
    (c'.injective.ne (by decide)) hadj
    (c'.map_adj_iff.mpr (by decide)) (c'.map_adj_iff.mpr (by decide))
    (mt c'.map_adj_iff.mp (by decide))
    hu2 hu3 hu4 hv2 hv3 hv4

/-- `(𝕆3)`: `A_i ∪ A_{i+1} ∪ B_i ∪ T` is a stable set. -/
theorem ato_O3 (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G) (i : Fin 5) :
    G.IsIndepSet (setA c i ∪ setA c (i + 1) ∪ setB c i ∪ setT c) :=
  ato_O3_of_p2PlusP3_free hG.1 c i

/-- `(𝕆4)`: at least one of `B_i` and `(A \ A_{i-2}) ∪ B_{i+1} ∪ B_{i-1}` is empty. -/
theorem ato_O4 (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G) (i : Fin 5) :
    setB c i = ∅ ∨ ((unionA c \ setA c (i - 2)) ∪ setB c (i + 1) ∪ setB c (i - 1)) = ∅ := by
  suffices h0 : ∀ c' : cycleGraph 5 ↪g G,
      setB c' 0 = ∅ ∨ ((unionA c' \ setA c' 3) ∪ setB c' 1 ∪ setB c' 4) = ∅ by
    simpa only [setA_comp_cycleFiveRotate, setB_comp_cycleFiveRotate,
      unionA_comp_cycleFiveRotate, fin5_zero_add, fin5_one_add, fin5_three_add, fin5_four_add]
      using h0 (c.comp (cycleFiveRotate i).toEmbedding)
  have half : ∀ c' : cycleGraph 5 ↪g G, ∀ b ∈ setB c' 0,
      ∀ a ∈ setA c' 0 ∪ setA c' 2 ∪ setB c' 1, False := by
    intro c' b hb a ha
    have hb0 : G.Adj b (c' 0) := (hb.2 0).mpr (.inl rfl)
    have hb1 : G.Adj b (c' 1) := (hb.2 1).mpr (.inr rfl)
    have hnb2 : ¬ G.Adj b (c' 2) := mt (hb.2 2).mp (by decide)
    have hnb3 : ¬ G.Adj b (c' 3) := mt (hb.2 3).mp (by decide)
    have hnb4 : ¬ G.Adj b (c' 4) := mt (hb.2 4).mp (by decide)
    rcases ha with (ha0 | ha2) | hb1'
    · have hab : a ≠ b := fun h ↦ mt (ha0.2 1).mp (by decide) (h ▸ hb1)
      have hnab : ¬ G.Adj a b := ato_O3 hG c' 0 (.inl (.inl (.inl ha0))) (.inl (.inr hb)) hab
      exact not_p2p3_free hG.1 (c' 2) (c' 3) a (c' 0) b hab
        (c'.map_adj_iff.mpr (by decide)) ((ha0.2 0).mpr rfl) hb0.symm hnab
        (fun h ↦ mt (ha0.2 2).mp (by decide) h.symm) (mt c'.map_adj_iff.mp (by decide))
        (fun h ↦ hnb2 h.symm)
        (fun h ↦ mt (ha0.2 3).mp (by decide) h.symm) (mt c'.map_adj_iff.mp (by decide))
        (fun h ↦ hnb3 h.symm)
    · by_cases hab : G.Adj a b
      · exact not_p2p3_free hG.1 (c' 4) (c' 3) a b (c' 1)
          (fun h ↦ ha2.1 ⟨1, h.symm⟩) (c'.map_adj_iff.mpr (by decide))
          hab hb1 (mt (ha2.2 1).mp (by decide))
          (fun h ↦ mt (ha2.2 4).mp (by decide) h.symm) (fun h ↦ hnb4 h.symm)
          (mt c'.map_adj_iff.mp (by decide))
          (fun h ↦ mt (ha2.2 3).mp (by decide) h.symm) (fun h ↦ hnb3 h.symm)
          (mt c'.map_adj_iff.mp (by decide))
      · exact not_p2p3_free hG.1 a (c' 2) b (c' 0) (c' 4)
          (fun h ↦ hb.1 ⟨4, h.symm⟩) ((ha2.2 2).mpr rfl)
          hb0 (c'.map_adj_iff.mpr (by decide)) hnb4
          hab (mt (ha2.2 0).mp (by decide)) (mt (ha2.2 4).mp (by decide))
          (fun h ↦ hnb2 h.symm) (mt c'.map_adj_iff.mp (by decide))
          (mt c'.map_adj_iff.mp (by decide))
    · have ha1 : G.Adj a (c' 1) := (hb1'.2 1).mpr (.inl rfl)
      have ha2 : G.Adj a (c' 2) := (hb1'.2 2).mpr (.inr rfl)
      have hna0 : ¬ G.Adj a (c' 0) := mt (hb1'.2 0).mp (by decide)
      have hna3 : ¬ G.Adj a (c' 3) := mt (hb1'.2 3).mp (by decide)
      have hna4 : ¬ G.Adj a (c' 4) := mt (hb1'.2 4).mp (by decide)
      by_cases hab : G.Adj a b
      · exact not_gem_free hG (c' 1) (c' 0) b a (c' 2)
          (fun h ↦ hb1'.1 ⟨0, h⟩) (c'.injective.ne (by decide)) (fun h ↦ hb.1 ⟨2, h.symm⟩)
          (c'.map_adj_iff.mpr (by decide)) hb1.symm ha1.symm (c'.map_adj_iff.mpr (by decide))
          hb0.symm hab.symm ha2
          (fun h ↦ hna0 h.symm) (mt c'.map_adj_iff.mp (by decide)) hnb2
      · exact not_p2p3_free hG.1 (c' 3) (c' 4) a (c' 1) b (fun h ↦ hnb2 (h ▸ ha2))
          (c'.map_adj_iff.mpr (by decide)) ha1 hb1.symm hab
          (fun h ↦ hna3 h.symm) (mt c'.map_adj_iff.mp (by decide)) (fun h ↦ hnb3 h.symm)
          (fun h ↦ hna4 h.symm) (mt c'.map_adj_iff.mp (by decide)) (fun h ↦ hnb4 h.symm)
  intro c'; by_contra hne; push Not at hne
  obtain ⟨⟨b, hb⟩, ⟨a, ha⟩⟩ := hne
  let cR := (c'.comp (cycleFiveRotate 1).toEmbedding).comp cycleFiveReflect.toEmbedding
  have hbR : b ∈ setB cR 0 := by
    rw [setB_comp_cycleFiveReflect, setB_comp_cycleFiveRotate]; exact hb
  rcases ha with (⟨hAu, hnot3⟩ | hb1') | hb4'
  · obtain ⟨j, hj⟩ := mem_unionA.mp hAu
    fin_cases j
    · exact half c' b hb a (.inl (.inl hj))
    · exact half cR b hbR a (.inl (.inl (by
        rw [setA_comp_cycleFiveReflect, setA_comp_cycleFiveRotate]; exact hj)))
    · exact half c' b hb a (.inl (.inr hj))
    · exact hnot3 hj
    · exact half cR b hbR a (.inl (.inr (by
        rw [setA_comp_cycleFiveReflect, setA_comp_cycleFiveRotate]; exact hj)))
  · exact half c' b hb a (.inr hb1')
  · exact half cR b hbR a (.inr (by
      rw [setB_comp_cycleFiveReflect, setB_comp_cycleFiveRotate]; exact hb4'))

/-! ### 5. Big Components and Properties `(𝕄1)`–`(𝕄8)` -/

/-- Vertices of `S` having at least one neighbor in `S` (equivalently, vertices belonging to a big
component of `G.induce S`). -/
@[expose] def bigVerts (G : SimpleGraph V) (S : Set V) : Set V := {u ∈ S | ∃ v ∈ S, G.Adj u v}
lemma bigVerts_def (G : SimpleGraph V) (S : Set V) :
    bigVerts G S = {u ∈ S | ∃ v ∈ S, G.Adj u v} := rfl
@[simp, grind =] lemma mem_bigVerts {S : Set V} {u : V} :
    u ∈ bigVerts G S ↔ u ∈ S ∧ ∃ v ∈ S, G.Adj u v := Iff.rfl
lemma bigVerts_subset (G : SimpleGraph V) (S : Set V) : bigVerts G S ⊆ S := fun _ h ↦ h.1
lemma isIndepSet_diff_bigVerts (G : SimpleGraph V) (S : Set V) :
    G.IsIndepSet (S \ bigVerts G S) := fun _ hu v hv _ hadj ↦ hu.2 ⟨hu.1, v, hv.1, hadj⟩
lemma areAnticomplete_bigVerts_diff (G : SimpleGraph V) (S : Set V) :
    AreAnticomplete G (bigVerts G S) (S \ bigVerts G S) :=
  fun u hu _ hv hadj ↦ hv.2 ⟨hv.1, u, hu.1, hadj.symm⟩

/-- Every connected component `C` of `G.induce S` with `2 ≤ C.supp.ncard` projects into
`bigVerts G S`. -/
theorem image_supp_subset_bigVerts {S : Set V} {C : (G.induce S).ConnectedComponent}
    (hC : 2 ≤ C.supp.ncard) : (Subtype.val '' (C.supp : Set S)) ⊆ bigVerts G S := by
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨w, hw, hwu⟩ := Set.exists_ne_of_one_lt_ncard (by omega : 1 < C.supp.ncard) u
  obtain ⟨p⟩ := ConnectedComponent.exact (hu.trans hw.symm)
  exact ⟨u.2, p.snd.1, p.snd.2, p.adj_snd (Walk.not_nil_of_ne hwu.symm)⟩

/-- Equivalence between `bigVerts G S` and the union of big connected components
(`2 ≤ C.supp.ncard`) of `G.induce S` on finite vertex types. -/
theorem mem_bigVerts_iff_exists_component [Finite V] {S : Set V} {u : V} :
    u ∈ bigVerts G S ↔
      ∃ C : (G.induce S).ConnectedComponent,
        2 ≤ C.supp.ncard ∧ u ∈ Subtype.val '' (C.supp : Set S) := by
  refine ⟨fun ⟨hu, v, hv, hadj⟩ ↦ ?_, fun ⟨C, hC, hu⟩ ↦ image_supp_subset_bigVerts hC hu⟩
  let x : S := ⟨u, hu⟩
  let y : S := ⟨v, hv⟩
  let C := (G.induce S).connectedComponentMk x
  have hx : x ∈ C.supp := rfl
  have hy : y ∈ C.supp :=
    (ConnectedComponent.mem_supp_congr_adj C (show (G.induce S).Adj x y from hadj)).mp hx
  have hsub : ({x, y} : Set S) ⊆ C.supp := by rintro z (rfl | rfl) <;> assumption
  have hcard : 2 ≤ C.supp.ncard := by
    have h2 : ({x, y} : Set S).ncard = 2 := Set.ncard_pair (Subtype.coe_ne_coe.mp hadj.ne)
    exact h2 ▸ Set.ncard_le_ncard hsub
  exact ⟨C, hcard, x, hx, rfl⟩

/-- `(𝕄1)`: at least one of `Y_i` and `B_{i+1} ∪ B_{i-2} ∪ X_{i+2} ∪ X_{i-2}` is empty. -/
theorem lem_YZ_M1 (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G) (i : Fin 5) :
    setY c i = ∅ ∨ (setB c (i + 1) ∪ setB c (i - 2) ∪ setX c (i + 2) ∪ setX c (i - 2)) = ∅ := by
  suffices h0 : ∀ c' : cycleGraph 5 ↪g G,
      setY c' 0 = ∅ ∨ (setB c' 1 ∪ setB c' 3 ∪ setX c' 2 ∪ setX c' 3) = ∅ by
    simpa only [setB_comp_cycleFiveRotate, setX_comp_cycleFiveRotate, setY_comp_cycleFiveRotate,
      fin5_zero_add, fin5_one_add, fin5_two_add, fin5_three_add]
      using h0 (c.comp (cycleFiveRotate i).toEmbedding)
  have half : ∀ c' : cycleGraph 5 ↪g G, ∀ y ∈ setY c' 0,
      ∀ u ∈ setB c' 1 ∪ setX c' 2, False := by
    intro c' y hy u hu
    have hy4 : G.Adj y (c' 4) := (hy.2 4).mpr (.inl rfl)
    have hy0 : G.Adj y (c' 0) := (hy.2 0).mpr (.inr (.inl rfl))
    have hy1 : G.Adj y (c' 1) := (hy.2 1).mpr (.inr (.inr rfl))
    have hny2 : ¬ G.Adj y (c' 2) := mt (hy.2 2).mp (by decide)
    have hny3 : ¬ G.Adj y (c' 3) := mt (hy.2 3).mp (by decide)
    by_cases huy : G.Adj y u
    · have hu_out : u ∉ Set.range c' := hu.elim And.left And.left
      have hu1 : G.Adj u (c' 1) :=
        hu.elim (fun h ↦ (h.2 1).mpr (.inl rfl)) (fun h ↦ (h.2 1).mpr (.inl rfl))
      have hnu0 : ¬ G.Adj u (c' 0) :=
        hu.elim (fun h ↦ mt (h.2 0).mp (by decide)) (fun h ↦ mt (h.2 0).mp (by decide))
      have hnu4 : ¬ G.Adj u (c' 4) :=
        hu.elim (fun h ↦ mt (h.2 4).mp (by decide)) (fun h ↦ mt (h.2 4).mp (by decide))
      exact not_gem_free hG y (c' 4) (c' 0) (c' 1) u
        (c'.injective.ne (by decide)) (fun h ↦ hu_out ⟨4, h⟩) (fun h ↦ hu_out ⟨0, h⟩)
        hy4 hy0 hy1 huy
        (c'.map_adj_iff.mpr (by decide)) (c'.map_adj_iff.mpr (by decide)) hu1.symm
        (mt c'.map_adj_iff.mp (by decide)) (fun h ↦ hnu4 h.symm) (fun h ↦ hnu0 h.symm)
    · rcases hu with hB | hX
      · exact not_p2p3_free hG.1 y (c' 0) u (c' 2) (c' 3)
          (fun h ↦ hB.1 ⟨3, h.symm⟩) hy0
          ((hB.2 2).mpr (.inr rfl)) (c'.map_adj_iff.mpr (by decide)) (mt (hB.2 3).mp (by decide))
          huy hny2 hny3
          (fun h ↦ mt (hB.2 0).mp (by decide) h.symm)
          (mt c'.map_adj_iff.mp (by decide)) (mt c'.map_adj_iff.mp (by decide))
      · exact not_p2p3_free hG.1 y (c' 0) u (c' 3) (c' 2)
          (fun h ↦ hX.1 ⟨2, h.symm⟩) hy0
          ((hX.2 3).mpr (.inr rfl)) (c'.map_adj_iff.mpr (by decide)) (mt (hX.2 2).mp (by decide))
          huy hny3 hny2
          (fun h ↦ mt (hX.2 0).mp (by decide) h.symm)
          (mt c'.map_adj_iff.mp (by decide)) (mt c'.map_adj_iff.mp (by decide))
  intro c'
  by_contra hne
  push Not at hne
  obtain ⟨⟨y, hy⟩, ⟨u, ((hu | hu) | hu) | hu⟩⟩ := hne
  · exact half c' y hy u (.inl hu)
  · exact half (c'.comp cycleFiveReflect.toEmbedding) y
      (by rw [setY_comp_cycleFiveReflect]; exact hy) u
      (.inl (by rw [setB_comp_cycleFiveReflect]; exact hu))
  · exact half c' y hy u (.inr hu)
  · exact half (c'.comp cycleFiveReflect.toEmbedding) y
      (by rw [setY_comp_cycleFiveReflect]; exact hy) u
      (.inr (by rw [setX_comp_cycleFiveReflect]; exact hu))

/-- `(𝕄2)`: at least one of `Z_i` and `B_{i+1} ∪ B_{i-2} ∪ Y_{i+1} ∪ Y_{i-1}` is empty. -/
theorem lem_YZ_M2 (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G) (i : Fin 5) :
    setZ c i = ∅ ∨ (setB c (i + 1) ∪ setB c (i - 2) ∪ setY c (i + 1) ∪ setY c (i - 1)) = ∅ := by
  suffices h0 : ∀ c' : cycleGraph 5 ↪g G,
      setZ c' 0 = ∅ ∨ (setB c' 1 ∪ setB c' 3 ∪ setY c' 1 ∪ setY c' 4) = ∅ by
    simpa only [setB_comp_cycleFiveRotate, setY_comp_cycleFiveRotate, setZ_comp_cycleFiveRotate,
      fin5_zero_add, fin5_one_add, fin5_three_add, fin5_four_add]
      using h0 (c.comp (cycleFiveRotate i).toEmbedding)
  have half : ∀ c' : cycleGraph 5 ↪g G, ∀ z ∈ setZ c' 0,
      ∀ u ∈ setB c' 1 ∪ setY c' 1, False := by
    intro c' z hz u hu
    have hz2 : G.Adj z (c' 2) := (hz.2 2).mpr (.inr (.inr rfl))
    have hz3 : G.Adj z (c' 3) := (hz.2 3).mpr (.inl rfl)
    have hnz1 : ¬ G.Adj z (c' 1) := mt (hz.2 1).mp (by decide)
    have hnz4 : ¬ G.Adj z (c' 4) := mt (hz.2 4).mp (by decide)
    have hu1 : G.Adj u (c' 1) :=
      hu.elim (fun h ↦ (h.2 1).mpr (.inl rfl)) (fun h ↦ (h.2 1).mpr (.inr (.inl rfl)))
    have hu2 : G.Adj u (c' 2) :=
      hu.elim (fun h ↦ (h.2 2).mpr (.inr rfl)) (fun h ↦ (h.2 2).mpr (.inr (.inr rfl)))
    have hnu3 : ¬ G.Adj u (c' 3) :=
      hu.elim (fun h ↦ mt (h.2 3).mp (by decide)) (fun h ↦ mt (h.2 3).mp (by decide))
    have hnu4 : ¬ G.Adj u (c' 4) :=
      hu.elim (fun h ↦ mt (h.2 4).mp (by decide)) (fun h ↦ mt (h.2 4).mp (by decide))
    by_cases huz : G.Adj u z
    · exact not_gem_free hG (c' 2) (c' 1) u z (c' 3)
        (fun h ↦ hz.1 ⟨1, h⟩) (c'.injective.ne (by decide))
        (fun h ↦ (hu.elim And.left And.left) ⟨3, h.symm⟩)
        (c'.map_adj_iff.mpr (by decide)) hu2.symm hz2.symm (c'.map_adj_iff.mpr (by decide))
        hu1.symm huz hz3
        (fun h ↦ hnz1 h.symm) (mt c'.map_adj_iff.mp (by decide)) hnu3
    · exact not_p2p3_free hG.1 u (c' 1) z (c' 3) (c' 4)
        (fun h ↦ hz.1 ⟨4, h.symm⟩) hu1
        hz3 (c'.map_adj_iff.mpr (by decide)) hnz4
        huz hnu3 hnu4
        (fun h ↦ hnz1 h.symm) (mt c'.map_adj_iff.mp (by decide))
        (mt c'.map_adj_iff.mp (by decide))
  intro c'
  by_contra hne
  push Not at hne
  obtain ⟨⟨z, hz⟩, ⟨u, ((hu | hu) | hu) | hu⟩⟩ := hne
  · exact half c' z hz u (.inl hu)
  · exact half (c'.comp cycleFiveReflect.toEmbedding) z
      (by rw [setZ_comp_cycleFiveReflect]; exact hz) u
      (.inl (by rw [setB_comp_cycleFiveReflect]; exact hu))
  · exact half c' z hz u (.inr hu)
  · exact half (c'.comp cycleFiveReflect.toEmbedding) z
      (by rw [setZ_comp_cycleFiveReflect]; exact hz) u
      (.inr (by rw [setY_comp_cycleFiveReflect]; exact hu))

/-- `(𝕄3)`: `Y_i` is a clique and complete to
`Y_{i+1} ∪ A_i ∪ B_i ∪ B_{i-1} ∪ Z_{i+2} ∪ Z_{i-2}`. -/
theorem lem_YZ_M3 (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G) (i : Fin 5) :
    G.IsClique (setY c i) ∧
      AreComplete G (setY c i)
        (setY c (i + 1) ∪ setA c i ∪ setB c i ∪ setB c (i - 1) ∪
          setZ c (i + 2) ∪ setZ c (i - 2)) := by
  suffices h0 : ∀ c' : cycleGraph 5 ↪g G,
      G.IsClique (setY c' 0) ∧
        AreComplete G (setY c' 0)
          (setY c' 1 ∪ setA c' 0 ∪ setB c' 0 ∪ setB c' 4 ∪ setZ c' 2 ∪ setZ c' 3) by
    simpa only [setA_comp_cycleFiveRotate, setB_comp_cycleFiveRotate,
      setY_comp_cycleFiveRotate, setZ_comp_cycleFiveRotate,
      fin5_zero_add, fin5_one_add, fin5_two_add, fin5_three_add, fin5_four_add]
      using h0 (c.comp (cycleFiveRotate i).toEmbedding)
  have adj_same : ∀ c' : cycleGraph 5 ↪g G, ∀ u ∈ setY c' 0, ∀ w,
      w ≠ u → G.Adj w (c' 0) → ¬ G.Adj w (c' 2) → ¬ G.Adj w (c' 3) → G.Adj u w := by
    intro c' u hu w hne hw0 hnw2 hnw3
    by_contra hnuw
    exact not_p2p3_free hG.1 (c' 2) (c' 3) u (c' 0) w hne.symm
      (c'.map_adj_iff.mpr (by decide))
      ((hu.2 0).mpr (.inr (.inl rfl))) hw0.symm hnuw
      (fun h ↦ mt (hu.2 2).mp (by decide) h.symm)
      (mt c'.map_adj_iff.mp (by decide)) (fun h ↦ hnw2 h.symm)
      (fun h ↦ mt (hu.2 3).mp (by decide) h.symm)
      (mt c'.map_adj_iff.mp (by decide)) (fun h ↦ hnw3 h.symm)
  have adj_gem : ∀ c' : cycleGraph 5 ↪g G, ∀ u ∈ setY c' 0, ∀ w ∈ setY c' 1 ∪ setZ c' 3,
      G.Adj u w := by
    intro c' u hu w hw
    by_contra hnuw
    have hw_out : w ∉ Set.range c' := hw.elim And.left And.left
    have hw0 : G.Adj w (c' 0) :=
      hw.elim (fun h ↦ (h.2 0).mpr (.inl rfl)) (fun h ↦ (h.2 0).mpr (.inr (.inr rfl)))
    have hw1 : G.Adj w (c' 1) :=
      hw.elim (fun h ↦ (h.2 1).mpr (.inr (.inl rfl))) (fun h ↦ (h.2 1).mpr (.inl rfl))
    have hnw4 : ¬ G.Adj w (c' 4) :=
      hw.elim (fun h ↦ mt (h.2 4).mp (by decide)) (fun h ↦ mt (h.2 4).mp (by decide))
    have hu4 : G.Adj u (c' 4) := (hu.2 4).mpr (.inl rfl)
    have hu0 : G.Adj u (c' 0) := (hu.2 0).mpr (.inr (.inl rfl))
    have hu1 : G.Adj u (c' 1) := (hu.2 1).mpr (.inr (.inr rfl))
    exact not_gem_free hG (c' 0) (c' 4) u (c' 1) w
      (c'.injective.ne (by decide)) (fun h ↦ hw_out ⟨4, h⟩) (fun h ↦ hnw4 (h ▸ hu4))
      (c'.map_adj_iff.mpr (by decide)) hu0.symm (c'.map_adj_iff.mpr (by decide)) hw0.symm
      hu4.symm hu1 hw1.symm
      (mt c'.map_adj_iff.mp (by decide)) (fun h ↦ hnw4 h.symm) hnuw
  intro c'
  refine ⟨fun u hu w hw hne ↦ adj_same c' u hu w hne.symm
      ((hw.2 0).mpr (.inr (.inl rfl))) (mt (hw.2 2).mp (by decide)) (mt (hw.2 3).mp (by decide)),
    fun u hu w hw ↦ ?_⟩
  rcases hw with ((((hw | hw) | hw) | hw) | hw) | hw
  · exact adj_gem c' u hu w (.inl hw)
  · exact adj_same c' u hu w
      (fun h ↦ mt (hw.2 1).mp (by decide) (h.symm ▸ (hu.2 1).mpr (.inr (.inr rfl))))
      ((hw.2 0).mpr rfl) (mt (hw.2 2).mp (by decide)) (mt (hw.2 3).mp (by decide))
  · exact adj_same c' u hu w
      (fun h ↦ mt (hw.2 4).mp (by decide) (h.symm ▸ (hu.2 4).mpr (.inl rfl)))
      ((hw.2 0).mpr (.inl rfl)) (mt (hw.2 2).mp (by decide)) (mt (hw.2 3).mp (by decide))
  · exact adj_same c' u hu w
      (fun h ↦ mt (hw.2 1).mp (by decide) (h.symm ▸ (hu.2 1).mpr (.inr (.inr rfl))))
      ((hw.2 0).mpr (.inr rfl)) (mt (hw.2 2).mp (by decide)) (mt (hw.2 3).mp (by decide))
  · exact adj_gem (c'.comp cycleFiveReflect.toEmbedding) u
      (by rw [setY_comp_cycleFiveReflect]; exact hu) w
      (.inr (by rw [setZ_comp_cycleFiveReflect]; exact hw))
  · exact adj_gem c' u hu w (.inr hw)

theorem isClique_setY (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G) (i : Fin 5) :
    G.IsClique (setY c i) := (lem_YZ_M3 hG c i).1

/-- `(𝕄4)`: `Y_i` is anticomplete to `Y_{i+2} ∪ Y_{i-2} ∪ T`. -/
theorem lem_YZ_M4 (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G) (i : Fin 5) :
    AreAnticomplete G (setY c i) (setY c (i + 2) ∪ setY c (i - 2) ∪ setT c) := by
  suffices h0 : ∀ c' : cycleGraph 5 ↪g G,
      AreAnticomplete G (setY c' 0) (setY c' 2 ∪ setY c' 3 ∪ setT c') by
    simpa only [setY_comp_cycleFiveRotate, setT_comp_cycleFiveRotate,
      fin5_zero_add, fin5_two_add, fin5_three_add]
      using h0 (c.comp (cycleFiveRotate i).toEmbedding)
  have half : ∀ c' : cycleGraph 5 ↪g G, ∀ u ∈ setY c' 0, ∀ w ∈ setY c' 2, ¬ G.Adj u w := by
    intro c' u hu w hw hadj
    exact not_gem_free hG (c' 1) (c' 0) u w (c' 2)
      (fun h ↦ hw.1 ⟨0, h⟩) (c'.injective.ne (by decide)) (fun h ↦ hu.1 ⟨2, h.symm⟩)
      (c'.map_adj_iff.mpr (by decide)) ((hu.2 1).mpr (.inr (.inr rfl))).symm
      ((hw.2 1).mpr (.inl rfl)).symm (c'.map_adj_iff.mpr (by decide))
      ((hu.2 0).mpr (.inr (.inl rfl))).symm hadj ((hw.2 2).mpr (.inr (.inl rfl)))
      (fun h ↦ mt (hw.2 0).mp (by decide) h.symm)
      (mt c'.map_adj_iff.mp (by decide)) (mt (hu.2 2).mp (by decide))
  intro c' u hu w hw hadj
  rcases hw with (hw | hw) | hw
  · exact half c' u hu w hw hadj
  · exact half (c'.comp cycleFiveReflect.toEmbedding) u
      (by rw [setY_comp_cycleFiveReflect]; exact hu) w
      (by rw [setY_comp_cycleFiveReflect]; exact hw) hadj
  · exact not_p2p3_free hG.1 (c' 2) (c' 3) w u (c' 0) (fun h ↦ hw.1 ⟨0, h.symm⟩)
      (c'.map_adj_iff.mpr (by decide))
      hadj.symm ((hu.2 0).mpr (.inr (.inl rfl))) (hw.2 0)
      (fun h ↦ hw.2 2 h.symm) (fun h ↦ mt (hu.2 2).mp (by decide) h.symm)
      (mt c'.map_adj_iff.mp (by decide))
      (fun h ↦ hw.2 3 h.symm) (fun h ↦ mt (hu.2 3).mp (by decide) h.symm)
      (mt c'.map_adj_iff.mp (by decide))

/-- `(𝕄5)`: if `Y_i` and `Y_{i+1}` are nonempty, then `A_{i-2} = ∅`. -/
theorem lem_YZ_M5 (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G) (i : Fin 5)
    (hYi : (setY c i).Nonempty) (hYi1 : (setY c (i + 1)).Nonempty) :
    setA c (i - 2) = ∅ := by
  suffices h0 : ∀ c' : cycleGraph 5 ↪g G,
      (setY c' 0).Nonempty → (setY c' 1).Nonempty → setA c' 3 = ∅ by
    simpa only [setA_comp_cycleFiveRotate, setY_comp_cycleFiveRotate,
      fin5_zero_add, fin5_one_add, fin5_three_add]
      using h0 (c.comp (cycleFiveRotate i).toEmbedding)
        (by simpa [fin5_zero_add] using hYi) (by simpa [fin5_one_add] using hYi1)
  rintro c' ⟨y, hy⟩ ⟨y', hy'⟩
  rw [Set.eq_empty_iff_forall_notMem]
  intro a ha
  have hay : G.Adj a y := ato_O2 hG c' 0 (.inr ha) (.inr hy)
  have hay' : G.Adj a y' := ato_O2 hG c' 1 (.inl ha) (.inr hy')
  have hyy' : G.Adj y y' := (lem_YZ_M3 hG c' 0).2 hy (.inl (.inl (.inl (.inl (.inl hy')))))
  exact not_gem_free hG y (c' 4) (c' 0) y' a
    (fun h ↦ hy'.1 ⟨4, h⟩) (fun h ↦ ha.1 ⟨4, h⟩) (fun h ↦ ha.1 ⟨0, h⟩)
    ((hy.2 4).mpr (.inl rfl)) ((hy.2 0).mpr (.inr (.inl rfl))) hyy' hay.symm
    (c'.map_adj_iff.mpr (by decide)) ((hy'.2 0).mpr (.inl rfl)).symm hay'.symm
    (fun h ↦ mt (hy'.2 4).mp (by decide) h.symm)
    (fun h ↦ mt (ha.2 4).mp (by decide) h.symm)
    (fun h ↦ mt (ha.2 0).mp (by decide) h.symm)

/-- `(𝕄6)` first assertion: `Z_i` is anticomplete to `(Z \ Z_i) ∪ X_{i+1} ∪ X_{i-1}`. -/
theorem lem_YZ_M6_anticomplete (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G) (i : Fin 5) :
    AreAnticomplete G (setZ c i) ((unionZ c \ setZ c i) ∪ setX c (i + 1) ∪ setX c (i - 1)) := by
  suffices h0 : ∀ c' : cycleGraph 5 ↪g G,
      AreAnticomplete G (setZ c' 0) ((unionZ c' \ setZ c' 0) ∪ setX c' 1 ∪ setX c' 4) by
    simpa only [setX_comp_cycleFiveRotate, setZ_comp_cycleFiveRotate,
      unionZ_comp_cycleFiveRotate, fin5_zero_add, fin5_one_add, fin5_four_add]
      using h0 (c.comp (cycleFiveRotate i).toEmbedding)
  have half : ∀ c' : cycleGraph 5 ↪g G, ∀ z ∈ setZ c' 0,
      ∀ u ∈ setZ c' 1 ∪ setZ c' 2 ∪ setX c' 1, ¬ G.Adj z u := by
    intro c' z hz u hu hadj
    have hz0 : G.Adj z (c' 0) := (hz.2 0).mpr (.inr (.inl rfl))
    have hz2 : G.Adj z (c' 2) := (hz.2 2).mpr (.inr (.inr rfl))
    have hz3 : G.Adj z (c' 3) := (hz.2 3).mpr (.inl rfl)
    have hnz4 : ¬ G.Adj z (c' 4) := mt (hz.2 4).mp (by decide)
    rcases hu with (hu1 | hu2) | huX
    · exact not_gem_free hG (c' 3) (c' 4) u z (c' 2)
        (fun h ↦ hz.1 ⟨4, h⟩) (c'.injective.ne (by decide)) (fun h ↦ hu1.1 ⟨2, h.symm⟩)
        (c'.map_adj_iff.mpr (by decide)) ((hu1.2 3).mpr (.inr (.inr rfl))).symm hz3.symm
        (c'.map_adj_iff.mpr (by decide)) ((hu1.2 4).mpr (.inl rfl)).symm hadj.symm hz2
        (fun h ↦ hnz4 h.symm) (mt c'.map_adj_iff.mp (by decide)) (mt (hu1.2 2).mp (by decide))
    · exact not_gem_free hG z (c' 0) u (c' 2) (c' 3)
        (c'.injective.ne (by decide)) (c'.injective.ne (by decide)) (fun h ↦ hu2.1 ⟨3, h.symm⟩)
        hz0 hadj hz2 hz3
        ((hu2.2 0).mpr (.inl rfl)).symm ((hu2.2 2).mpr (.inr (.inl rfl)))
        (c'.map_adj_iff.mpr (by decide))
        (mt c'.map_adj_iff.mp (by decide)) (mt c'.map_adj_iff.mp (by decide))
        (mt (hu2.2 3).mp (by decide))
    · exact not_gem_free hG z (c' 0) u (c' 2) (c' 3)
        (c'.injective.ne (by decide)) (c'.injective.ne (by decide)) (fun h ↦ huX.1 ⟨3, h.symm⟩)
        hz0 hadj hz2 hz3
        ((huX.2 0).mpr (.inl rfl)).symm ((huX.2 2).mpr (.inr rfl))
        (c'.map_adj_iff.mpr (by decide))
        (mt c'.map_adj_iff.mp (by decide)) (mt c'.map_adj_iff.mp (by decide))
        (mt (huX.2 3).mp (by decide))
  intro c' z hz u hu hadj
  rcases hu with (⟨hZu, hnot0⟩ | huX1) | huX4
  · obtain ⟨j, hj⟩ := mem_unionZ.mp hZu
    fin_cases j
    · exact hnot0 hj
    · exact half c' z hz u (.inl (.inl hj)) hadj
    · exact half c' z hz u (.inl (.inr hj)) hadj
    · exact half (c'.comp cycleFiveReflect.toEmbedding) z
        (by rw [setZ_comp_cycleFiveReflect]; exact hz) u
        (.inl (.inr (by rw [setZ_comp_cycleFiveReflect]; exact hj))) hadj
    · exact half (c'.comp cycleFiveReflect.toEmbedding) z
        (by rw [setZ_comp_cycleFiveReflect]; exact hz) u
        (.inl (.inl (by rw [setZ_comp_cycleFiveReflect]; exact hj))) hadj
  · exact half c' z hz u (.inr huX1) hadj
  · exact half (c'.comp cycleFiveReflect.toEmbedding) z
      (by rw [setZ_comp_cycleFiveReflect]; exact hz) u
      (.inr (by rw [setX_comp_cycleFiveReflect]; exact huX4)) hadj

/-- `(𝕄6)` second assertion (`i + 1`): if `Z_i` and `Z_{i+1}` are nonempty, then `Z_i ∪ Z_{i+1}` is
a stable set. -/
theorem lem_YZ_M6_add_one (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G) (i : Fin 5)
    (hZi : (setZ c i).Nonempty) (hZi1 : (setZ c (i + 1)).Nonempty) :
    G.IsIndepSet (setZ c i ∪ setZ c (i + 1)) := by
  suffices h0 : ∀ c' : cycleGraph 5 ↪g G,
      (setZ c' 0).Nonempty → (setZ c' 1).Nonempty → G.IsIndepSet (setZ c' 0 ∪ setZ c' 1) by
    simpa only [setZ_comp_cycleFiveRotate, fin5_zero_add, fin5_one_add]
      using h0 (c.comp (cycleFiveRotate i).toEmbedding)
        (by simpa [fin5_zero_add] using hZi) (by simpa [fin5_one_add] using hZi1)
  have hZ0_indep : ∀ c' : cycleGraph 5 ↪g G, (setZ c' 1).Nonempty → G.IsIndepSet (setZ c' 0) := by
    rintro c' ⟨w, hw⟩ u hu v hv _ hadj
    have hnot_uw : ¬ G.Adj u w := lem_YZ_M6_anticomplete hG c' 0 hu
      (.inl (.inl ⟨mem_unionZ.mpr ⟨1, hw⟩,
        Set.disjoint_left.mp (disjoint_setZ (by decide : (1 : Fin 5) ≠ 0)) hw⟩))
    have hnot_vw : ¬ G.Adj v w := lem_YZ_M6_anticomplete hG c' 0 hv
      (.inl (.inl ⟨mem_unionZ.mpr ⟨1, hw⟩,
        Set.disjoint_left.mp (disjoint_setZ (by decide : (1 : Fin 5) ≠ 0)) hw⟩))
    exact not_p2p3_free hG.1 u v (c' 1) w (c' 4)
      (c'.injective.ne (by decide)) hadj
      ((hw.2 1).mpr (.inr (.inl rfl))).symm ((hw.2 4).mpr (.inl rfl))
      (mt c'.map_adj_iff.mp (by decide))
      (mt (hu.2 1).mp (by decide)) hnot_uw (mt (hu.2 4).mp (by decide))
      (mt (hv.2 1).mp (by decide)) hnot_vw (mt (hv.2 4).mp (by decide))
  intro c' ⟨z0, hz0⟩ ⟨z1, hz1⟩
  have hind0 : G.IsIndepSet (setZ c' 0) := hZ0_indep c' ⟨z1, hz1⟩
  have hind1 : G.IsIndepSet (setZ c' 1) := by
    let c'' := (c'.comp (cycleFiveRotate 1).toEmbedding).comp cycleFiveReflect.toEmbedding
    have h1'' : z0 ∈ setZ c'' 1 := by
      rw [setZ_comp_cycleFiveReflect, setZ_comp_cycleFiveRotate]; exact hz0
    have hind := hZ0_indep c'' ⟨z0, h1''⟩
    rwa [setZ_comp_cycleFiveReflect, setZ_comp_cycleFiveRotate] at hind
  exact isIndepSet_union_of_areAnticomplete hind0 hind1 (fun u hu v hv ↦
    lem_YZ_M6_anticomplete hG c' 0 hu (.inl (.inl ⟨mem_unionZ.mpr ⟨1, hv⟩,
      Set.disjoint_left.mp (disjoint_setZ (by decide : (1 : Fin 5) ≠ 0)) hv⟩)))

/-- `(𝕄6)` third assertion (`i - 1`): if `Z_i` and `Z_{i-1}` are nonempty, then `Z_i ∪ Z_{i-1}` is
a stable set. -/
theorem lem_YZ_M6_sub_one (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G) (i : Fin 5)
    (hZi : (setZ c i).Nonempty) (hZi1 : (setZ c (i - 1)).Nonempty) :
    G.IsIndepSet (setZ c i ∪ setZ c (i - 1)) := by
  have h := lem_YZ_M6_add_one hG c (i - 1) hZi1 (by rwa [sub_add_cancel])
  rwa [sub_add_cancel, Set.union_comm] at h

/-- Combined `(𝕄6)` anticompleteness and stability bundle for `Z_i`. -/
theorem lem_YZ_M6 (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G) (i : Fin 5) :
    AreAnticomplete G (setZ c i) ((unionZ c \ setZ c i) ∪ setX c (i + 1) ∪ setX c (i - 1)) ∧
      ((setZ c i).Nonempty → (setZ c (i + 1)).Nonempty →
        G.IsIndepSet (setZ c i ∪ setZ c (i + 1))) ∧
      ((setZ c i).Nonempty → (setZ c (i - 1)).Nonempty →
        G.IsIndepSet (setZ c i ∪ setZ c (i - 1))) :=
  ⟨lem_YZ_M6_anticomplete hG c i, lem_YZ_M6_add_one hG c i, lem_YZ_M6_sub_one hG c i⟩

private lemma bigVerts_complete_setY_zero (hG : IsP2P3GemFree G) (c' : cycleGraph 5 ↪g G)
    {S : Set V}
    (hS : ∀ u ∈ S, u ∉ Set.range c' ∧ G.Adj u (c' 0) ∧ ¬ G.Adj u (c' 1) ∧ ¬ G.Adj u (c' 4)) :
    AreComplete G (bigVerts G S) (setY c' 0) := by
  rintro p ⟨hp, q, hq, hpq⟩ r hr
  by_contra hnpr
  obtain ⟨hp_out, hp0, hnp1, hnp4⟩ := hS p hp
  obtain ⟨hq_out, hq0, hnq1, hnq4⟩ := hS q hq
  have hr4 : G.Adj r (c' 4) := (hr.2 4).mpr (.inl rfl)
  have hr0 : G.Adj r (c' 0) := (hr.2 0).mpr (.inr (.inl rfl))
  have hr1 : G.Adj r (c' 1) := (hr.2 1).mpr (.inr (.inr rfl))
  by_cases hqr : G.Adj q r
  · exact not_gem_free hG (c' 0) p q r (c' 1)
      (fun h ↦ hnp1 (h.symm ▸ hr1)) (fun h ↦ hp_out ⟨1, h.symm⟩) (fun h ↦ hq_out ⟨1, h.symm⟩)
      hp0.symm hq0.symm hr0.symm (c'.map_adj_iff.mpr (by decide))
      hpq hqr hr1 hnpr hnp1 hnq1
  · exact not_p2p3_free hG.1 p q (c' 4) r (c' 1)
      (c'.injective.ne (by decide)) hpq
      hr4.symm hr1 (mt c'.map_adj_iff.mp (by decide))
      hnp4 hnpr hnp1 hnq4 hqr hnq1

/-- `(𝕄7)` (`bigVerts` form): `bigVerts G (Z_i)`, `bigVerts G (X_{i+1})`, and `bigVerts G (X_{i-1})`
are each complete to `Y_i`. -/
theorem lem_YZ_M7_bigVerts (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G) (i : Fin 5) :
    AreComplete G (bigVerts G (setZ c i)) (setY c i) ∧
      AreComplete G (bigVerts G (setX c (i + 1))) (setY c i) ∧
      AreComplete G (bigVerts G (setX c (i - 1))) (setY c i) := by
  suffices h0 : ∀ c' : cycleGraph 5 ↪g G,
      AreComplete G (bigVerts G (setZ c' 0)) (setY c' 0) ∧
        AreComplete G (bigVerts G (setX c' 1)) (setY c' 0) ∧
        AreComplete G (bigVerts G (setX c' 4)) (setY c' 0) by
    simpa only [setX_comp_cycleFiveRotate, setY_comp_cycleFiveRotate, setZ_comp_cycleFiveRotate,
      fin5_zero_add, fin5_one_add, fin5_four_add]
      using h0 (c.comp (cycleFiveRotate i).toEmbedding)
  intro c'
  refine ⟨bigVerts_complete_setY_zero hG c' fun u hu ↦
      ⟨hu.1, (hu.2 0).mpr (.inr (.inl rfl)), mt (hu.2 1).mp (by decide),
        mt (hu.2 4).mp (by decide)⟩,
    bigVerts_complete_setY_zero hG c' fun u hu ↦
      ⟨hu.1, (hu.2 0).mpr (.inl rfl), mt (hu.2 1).mp (by decide),
        mt (hu.2 4).mp (by decide)⟩,
    bigVerts_complete_setY_zero hG c' fun u hu ↦
      ⟨hu.1, (hu.2 0).mpr (.inr rfl), mt (hu.2 1).mp (by decide),
        mt (hu.2 4).mp (by decide)⟩⟩

/-- `(𝕄7)` (`ConnectedComponent` form): the vertex-set of any big component (`2 ≤ C.supp.ncard`) of
`G[Z_i]`, `G[X_{i+1}]`, or `G[X_{i-1}]` is complete to `Y_i`. -/
theorem lem_YZ_M7 (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G) (i : Fin 5) :
    (∀ C : (G.induce (setZ c i)).ConnectedComponent, 2 ≤ C.supp.ncard →
      AreComplete G (Subtype.val '' (C.supp : Set (setZ c i))) (setY c i)) ∧
    (∀ C : (G.induce (setX c (i + 1))).ConnectedComponent, 2 ≤ C.supp.ncard →
      AreComplete G (Subtype.val '' (C.supp : Set (setX c (i + 1)))) (setY c i)) ∧
    (∀ C : (G.induce (setX c (i - 1))).ConnectedComponent, 2 ≤ C.supp.ncard →
      AreComplete G (Subtype.val '' (C.supp : Set (setX c (i - 1)))) (setY c i)) := by
  obtain ⟨hZ, hX1, hX4⟩ := lem_YZ_M7_bigVerts hG c i
  exact ⟨fun _ hC ↦ hZ.mono_left (image_supp_subset_bigVerts hC),
    fun _ hC ↦ hX1.mono_left (image_supp_subset_bigVerts hC),
    fun _ hC ↦ hX4.mono_left (image_supp_subset_bigVerts hC)⟩

/-- `(𝕄8)` (`bigVerts` form): `bigVerts G (X_i)` is complete to `Z_{i+2} ∪ Z_{i-2}`. -/
theorem lem_YZ_M8_bigVerts (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G) (i : Fin 5) :
    AreComplete G (bigVerts G (setX c i)) (setZ c (i + 2) ∪ setZ c (i - 2)) := by
  suffices h0 : ∀ c' : cycleGraph 5 ↪g G,
      AreComplete G (bigVerts G (setX c' 0)) (setZ c' 2 ∪ setZ c' 3) by
    simpa only [setX_comp_cycleFiveRotate, setZ_comp_cycleFiveRotate,
      fin5_zero_add, fin5_two_add, fin5_three_add]
      using h0 (c.comp (cycleFiveRotate i).toEmbedding)
  have half : ∀ c' : cycleGraph 5 ↪g G, AreComplete G (bigVerts G (setX c' 0)) (setZ c' 2) := by
    rintro c' p ⟨hp, q, hq, hpq⟩ r hr
    by_contra hnpr
    have hp4 : G.Adj p (c' 4) := (hp.2 4).mpr (.inl rfl)
    have hp1 : G.Adj p (c' 1) := (hp.2 1).mpr (.inr rfl)
    have hq4 : G.Adj q (c' 4) := (hq.2 4).mpr (.inl rfl)
    have hq1 : G.Adj q (c' 1) := (hq.2 1).mpr (.inr rfl)
    have hr2 : G.Adj r (c' 2) := (hr.2 2).mpr (.inr (.inl rfl))
    have hr4 : G.Adj r (c' 4) := (hr.2 4).mpr (.inr (.inr rfl))
    have hnr1 : ¬ G.Adj r (c' 1) := mt (hr.2 1).mp (by decide)
    have hnr3 : ¬ G.Adj r (c' 3) := mt (hr.2 3).mp (by decide)
    by_cases hqr : G.Adj q r
    · exact not_gem_free hG q r (c' 4) p (c' 1)
        (fun h ↦ hnr1 (h.symm ▸ hp1)) (fun h ↦ hr.1 ⟨1, h.symm⟩) (c'.injective.ne (by decide))
        hqr hq4 hpq.symm hq1
        hr4 hp4.symm hp1
        (fun h ↦ hnpr h.symm) hnr1 (mt c'.map_adj_iff.mp (by decide))
    · exact not_p2p3_free hG.1 p q (c' 3) (c' 2) r (fun h ↦ hr.1 ⟨3, h⟩) hpq
        (c'.map_adj_iff.mpr (by decide)) hr2.symm (fun h ↦ hnr3 h.symm)
        (mt (hp.2 3).mp (by decide)) (mt (hp.2 2).mp (by decide)) hnpr
        (mt (hq.2 3).mp (by decide)) (mt (hq.2 2).mp (by decide)) hqr
  intro c' p hp r hr
  rcases hr with hr2 | hr3
  · exact half c' hp hr2
  · exact half (c'.comp cycleFiveReflect.toEmbedding)
      (by rw [bigVerts_def, setX_comp_cycleFiveReflect]; exact hp)
      (by rw [setZ_comp_cycleFiveReflect]; exact hr3)

/-- `(𝕄8)` (`ConnectedComponent` form): the vertex-set of any big component (`2 ≤ C.supp.ncard`) of
`G[X_i]` is complete to `Z_{i+2} ∪ Z_{i-2}`. -/
theorem lem_YZ_M8 (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G) (i : Fin 5) :
    ∀ C : (G.induce (setX c i)).ConnectedComponent, 2 ≤ C.supp.ncard →
      AreComplete G (Subtype.val '' (C.supp : Set (setX c i)))
        (setZ c (i + 2) ∪ setZ c (i - 2)) :=
  fun _ hC ↦ (lem_YZ_M8_bigVerts hG c i).mono_left (image_supp_subset_bigVerts hC)

end LemmaAtoAndYZ

end Papers.arxiv_2405_17819

