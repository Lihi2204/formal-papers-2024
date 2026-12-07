module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Daniel Neuen, "Counting
   Small Induced Subgraphs: Hardness via Fourier Analysis", arXiv:2407.07051v3,
   https://arxiv.org/abs/2407.07051. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07051.ExcludedGrid.GridTree
import Papers.arxiv_2407_07051.ExcludedGrid.GridDegeneracy

/-!
# Excluded Grid Theorem Helper: `GridAbsorb`

Internal graph-minor stage supporting the Excluded Grid Theorem for `Papers.arxiv_2407_07051`
under standard Lean axioms.
-/

open scoped Finset

namespace Papers.arxiv_2407_07051.ExcludedGrid

open SimpleGraph

public section GridAbsorb

/-! ### Cluster-partition edge algebra -/

section PartitionAlgebra

variable {V : Type*}

/-- Boundary degree of a single cluster `C` in `H`. -/
@[expose] def degM [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (C : Finset V) : ℕ :=
  #(edgeCut H C)

/-- Number of `H`-edges between the unions of two cluster families `A, B`. -/
@[expose] def wtBetween [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (A B : Finset (Finset V)) : ℕ :=
  #(edgeBetween H (A.biUnion id) (B.biUnion id))

theorem wtBetween_def [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (A B : Finset (Finset V)) :
    wtBetween H A B = #(edgeBetween H (A.biUnion id) (B.biUnion id)) := rfl

/-- Number of `H`-edges crossing the boundary of `A.biUnion id`. -/
@[expose] def cutM [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (A : Finset (Finset V)) : ℕ :=
  #(edgeCut H (A.biUnion id))

@[simp]
theorem wtBetween_empty_left [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (B : Finset (Finset V)) : wtBetween H ∅ B = 0 := by
  simp [wtBetween, edgeBetween_empty_left]

@[simp]
theorem wtBetween_empty_right [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (A : Finset (Finset V)) : wtBetween H A ∅ = 0 := by
  simp [wtBetween, edgeBetween_empty_right]

@[simp]
theorem wtBetween_singleton_singleton [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (C D : Finset V) :
    wtBetween H {C} {D} = #(edgeBetween H C D) := by
  simp [wtBetween]

@[simp]
theorem cutM_singleton [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (C : Finset V) : cutM H {C} = degM H C := by
  simp [cutM, degM]

theorem wtBetween_symm [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (A B : Finset (Finset V)) :
    wtBetween H A B = wtBetween H B A := by
  simp [wtBetween, edgeBetween_comm]

theorem edgeBetween_biUnion_left [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (A : Finset (Finset V)) (X : Finset V) :
    edgeBetween H (A.biUnion id) X = A.biUnion fun C ↦ edgeBetween H C X := by
  ext e
  rcases e with ⟨u, v⟩
  simp only [mem_edgeBetween, Finset.mem_biUnion, id_eq]
  constructor
  · rintro ⟨hadj, ⟨⟨C, hCA, huC⟩, hvX⟩ | ⟨huX, ⟨C, hCA, hvC⟩⟩⟩
    · exact ⟨C, hCA, hadj, Or.inl ⟨huC, hvX⟩⟩
    · exact ⟨C, hCA, hadj, Or.inr ⟨huX, hvC⟩⟩
  · rintro ⟨C, hCA, hadj, ⟨huC, hvX⟩ | ⟨huX, hvC⟩⟩
    · exact ⟨hadj, Or.inl ⟨⟨C, hCA, huC⟩, hvX⟩⟩
    · exact ⟨hadj, Or.inr ⟨huX, ⟨C, hCA, hvC⟩⟩⟩

theorem card_edgeBetween_biUnion_left [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {A : Finset (Finset V)} {X : Finset V}
    (hAdisj : (A : Set (Finset V)).PairwiseDisjoint id)
    (hAX : ∀ C ∈ A, Disjoint C X) :
    #(edgeBetween H (A.biUnion id) X) = ∑ C ∈ A, #(edgeBetween H C X) := by
  rw [edgeBetween_biUnion_left, Finset.card_biUnion]
  intro C₁ hC₁ C₂ hC₂ hne
  exact disjoint_edgeBetween_of_disjoint_left (hAdisj hC₁ hC₂ hne)
    (hAX C₁ (Finset.mem_coe.mp hC₁)) (hAX C₂ (Finset.mem_coe.mp hC₂))

theorem wtBetween_eq_sum [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {π A B : Finset (Finset V)} (hpart : IsClusterPartition π)
    (hA : A ⊆ π) (hB : B ⊆ π) (hAB : Disjoint A B) :
    wtBetween H A B = ∑ C ∈ A, ∑ D ∈ B, #(edgeBetween H C D) := by
  have hAdisj : (A : Set (Finset V)).PairwiseDisjoint id :=
    hpart.2.1.subset (by exact_mod_cast hA)
  have hBdisj : (B : Set (Finset V)).PairwiseDisjoint id :=
    hpart.2.1.subset (by exact_mod_cast hB)
  have hdisj_CD : ∀ C ∈ A, ∀ D ∈ B, Disjoint C D := by
    intro C hCA D hDB
    have hne : C ≠ D := fun h ↦ Finset.disjoint_left.mp hAB hCA (h ▸ hDB)
    exact hpart.2.1 (hA hCA) (hB hDB) hne
  have hAX : ∀ C ∈ A, Disjoint C (B.biUnion id) := by
    intro C hCA
    refine Finset.disjoint_right.mpr fun v hvB hvC ↦ ?_
    rcases Finset.mem_biUnion.mp hvB with ⟨D, hDB, hvD⟩
    exact Finset.disjoint_left.mp (hdisj_CD C hCA D hDB) hvC hvD
  unfold wtBetween
  rw [card_edgeBetween_biUnion_left H hAdisj hAX]
  refine Finset.sum_congr rfl fun C hCA ↦ ?_
  rw [edgeBetween_comm, card_edgeBetween_biUnion_left H hBdisj
    (fun D hDB ↦ (hdisj_CD C hCA D hDB).symm)]
  exact Finset.sum_congr rfl fun D _ ↦ by rw [edgeBetween_comm]

theorem wtBetween_singleton_left [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {π B : Finset (Finset V)} (hpart : IsClusterPartition π)
    {C : Finset V} (hC : C ∈ π) (hB : B ⊆ π) (hCB : C ∉ B) :
    wtBetween H {C} B = ∑ D ∈ B, #(edgeBetween H C D) := by
  rw [wtBetween_eq_sum H hpart (Finset.singleton_subset_iff.mpr hC) hB
    (Finset.disjoint_singleton_left.mpr hCB), Finset.sum_singleton]

theorem wtBetween_singleton_right [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {π A : Finset (Finset V)} (hpart : IsClusterPartition π)
    {D : Finset V} (hD : D ∈ π) (hA : A ⊆ π) (hDA : D ∉ A) :
    wtBetween H A {D} = ∑ C ∈ A, #(edgeBetween H C D) := by
  rw [wtBetween_symm, wtBetween_singleton_left H hpart hD hA hDA]
  exact Finset.sum_congr rfl fun C _ ↦ by rw [edgeBetween_comm]

theorem biUnion_sdiff_eq_compl [Fintype V] [DecidableEq V] {π A : Finset (Finset V)}
    (hpart : IsClusterPartition π) (hA : A ⊆ π) :
    (π \ A).biUnion id = (A.biUnion id)ᶜ := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_compl, id_eq]
  constructor
  · rintro ⟨C, ⟨hCπ, hCnA⟩, hvC⟩ ⟨D, hDA, hvD⟩
    have hne : C ≠ D := fun h ↦ hCnA (h ▸ hDA)
    exact Finset.disjoint_left.mp (hpart.2.1 hCπ (hA hDA) hne) hvC hvD
  · intro hv
    have hvU : v ∈ π.biUnion id := by rw [hpart.2.2]; exact Finset.mem_univ v
    rcases Finset.mem_biUnion.mp hvU with ⟨C, hCπ, hvC⟩
    exact ⟨C, ⟨hCπ, fun hCA ↦ hv ⟨C, hCA, hvC⟩⟩, hvC⟩

theorem cutM_eq_wtBetween_sdiff [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {π A : Finset (Finset V)} (hpart : IsClusterPartition π)
    (hA : A ⊆ π) : cutM H A = wtBetween H A (π \ A) := by
  unfold cutM wtBetween
  rw [biUnion_sdiff_eq_compl hpart hA, edgeBetween_compl_eq_edgeCut]

theorem cutM_sdiff [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {π A : Finset (Finset V)} (hpart : IsClusterPartition π)
    (hA : A ⊆ π) : cutM H (π \ A) = cutM H A := by
  rw [cutM_eq_wtBetween_sdiff H hpart Finset.sdiff_subset,
    Finset.sdiff_sdiff_eq_self hA, wtBetween_symm, ← cutM_eq_wtBetween_sdiff H hpart hA]

theorem degM_eq_sum_sdiff [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {π : Finset (Finset V)} (hpart : IsClusterPartition π)
    {C : Finset V} (hC : C ∈ π) :
    degM H C = ∑ D ∈ π.erase C, #(edgeBetween H C D) := by
  rw [← cutM_singleton H C, cutM_eq_wtBetween_sdiff H hpart (Finset.singleton_subset_iff.mpr hC),
    Finset.sdiff_singleton_eq_erase,
    wtBetween_singleton_left H hpart hC (Finset.erase_subset C π) (Finset.notMem_erase C π)]

theorem cutM_union_add [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {π A B : Finset (Finset V)} (hpart : IsClusterPartition π)
    (hA : A ⊆ π) (hB : B ⊆ π) (hAB : Disjoint A B) :
    cutM H (A ∪ B) + 2 * wtBetween H A B = cutM H A + cutM H B := by
  have h1 : cutM H (A ∪ B) = wtBetween H A (π \ (A ∪ B)) + wtBetween H B (π \ (A ∪ B)) := by
    rw [cutM_eq_wtBetween_sdiff H hpart (Finset.union_subset hA hB),
      wtBetween_eq_sum H hpart (Finset.union_subset hA hB) Finset.sdiff_subset
        Finset.disjoint_sdiff,
      Finset.sum_union hAB,
      ← wtBetween_eq_sum H hpart hA Finset.sdiff_subset
        (Finset.disjoint_sdiff.mono_left Finset.subset_union_left),
      ← wtBetween_eq_sum H hpart hB Finset.sdiff_subset
        (Finset.disjoint_sdiff.mono_left Finset.subset_union_right)]
  have hA_split : π \ A = B ∪ (π \ (A ∪ B)) := by
    ext C
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hCπ, hCnA⟩
      by_cases hCB : C ∈ B
      · exact Or.inl hCB
      · exact Or.inr ⟨hCπ, fun h ↦ h.elim hCnA hCB⟩
    · rintro (hCB | ⟨hCπ, hCnAB⟩)
      · exact ⟨hB hCB, Finset.disjoint_right.mp hAB hCB⟩
      · exact ⟨hCπ, fun hCA ↦ hCnAB (Or.inl hCA)⟩
  have hB_split : π \ B = A ∪ (π \ (A ∪ B)) := by
    ext C
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hCπ, hCnB⟩
      by_cases hCA : C ∈ A
      · exact Or.inl hCA
      · exact Or.inr ⟨hCπ, fun h ↦ h.elim hCA hCnB⟩
    · rintro (hCA | ⟨hCπ, hCnAB⟩)
      · exact ⟨hA hCA, Finset.disjoint_left.mp hAB hCA⟩
      · exact ⟨hCπ, fun hCB ↦ hCnAB (Or.inr hCB)⟩
  have hcutA : cutM H A = wtBetween H A B + wtBetween H A (π \ (A ∪ B)) := by
    rw [cutM_eq_wtBetween_sdiff H hpart hA, wtBetween_eq_sum H hpart hA Finset.sdiff_subset
      Finset.disjoint_sdiff, hA_split,
      Finset.sum_congr rfl fun C _ ↦ Finset.sum_union
        (Finset.disjoint_sdiff.mono_left Finset.subset_union_right),
      Finset.sum_add_distrib,
      ← wtBetween_eq_sum H hpart hA hB hAB,
      ← wtBetween_eq_sum H hpart hA Finset.sdiff_subset
        (Finset.disjoint_sdiff.mono_left Finset.subset_union_left)]
  have hcutB : cutM H B = wtBetween H B A + wtBetween H B (π \ (A ∪ B)) := by
    rw [cutM_eq_wtBetween_sdiff H hpart hB, wtBetween_eq_sum H hpart hB Finset.sdiff_subset
      Finset.disjoint_sdiff, hB_split,
      Finset.sum_congr rfl fun C _ ↦ Finset.sum_union
        (Finset.disjoint_sdiff.mono_left Finset.subset_union_left),
      Finset.sum_add_distrib,
      ← wtBetween_eq_sum H hpart hB hA hAB.symm,
      ← wtBetween_eq_sum H hpart hB Finset.sdiff_subset
        (Finset.disjoint_sdiff.mono_left Finset.subset_union_right)]
  rw [wtBetween_symm H B A] at hcutB
  omega

theorem cutM_insert_add [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {π A : Finset (Finset V)} {z : Finset V}
    (hpart : IsClusterPartition π) (hA : A ⊆ π) (hz : z ∈ π) (hznA : z ∉ A) :
    cutM H (insert z A) + 2 * wtBetween H {z} A = cutM H A + degM H z := by
  have h := cutM_union_add H hpart (Finset.singleton_subset_iff.mpr hz) hA
    (Finset.disjoint_singleton_left.mpr hznA)
  rw [Finset.singleton_union, cutM_singleton] at h
  omega

theorem cutM_union_le [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {π A B : Finset (Finset V)} (hpart : IsClusterPartition π)
    (hA : A ⊆ π) (hB : B ⊆ π) (hAB : Disjoint A B) :
    cutM H (A ∪ B) ≤ cutM H A + cutM H B := by
  have h := cutM_union_add H hpart hA hB hAB
  omega

theorem card_inter_biUnion_eq_sum [DecidableEq V] {A : Finset (Finset V)} (T : Finset V)
    (hdisj : (A : Set (Finset V)).PairwiseDisjoint id) :
    #(T ∩ A.biUnion id) = ∑ C ∈ A, #(T ∩ C) := by
  have hbi : T ∩ A.biUnion id = A.biUnion fun C ↦ T ∩ C := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_biUnion, id_eq]
    exact ⟨fun ⟨h1, C, h2, h3⟩ ↦ ⟨C, h2, h1, h3⟩,
      fun ⟨C, h2, h1, h3⟩ ↦ ⟨h1, C, h2, h3⟩⟩
  rw [hbi, Finset.card_biUnion]
  intro C₁ hC₁ C₂ hC₂ hne
  exact (hdisj hC₁ hC₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right

/-- Connectedness of the induced subgraph on `S.biUnion id` from a star `S` of connected clusters
centered at `y`. -/
theorem connected_induce_biUnion_of_star_pub [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {S : Finset (Finset V)} {y : Finset V} (hyS : y ∈ S)
    (hne : ∀ C ∈ S, C.Nonempty)
    (hconn : ∀ C ∈ S, (H.induce (C : Set V)).Connected)
    (hstar : ∀ C ∈ S, C ≠ y → (edgeBetween H C y).Nonempty) :
    (H.induce (S.biUnion id : Set V)).Connected := by
  obtain ⟨v₀, hv₀y⟩ := hne y hyS
  let U : Finset V := S.biUnion id
  have hv₀U : v₀ ∈ U := Finset.mem_biUnion.mpr ⟨y, hyS, hv₀y⟩
  have hreach_in (C : Finset V) (hCS : C ∈ S) {a b : V} (ha : a ∈ C) (hb : b ∈ C) :
      (H.induce (U : Set V)).Reachable ⟨a, Finset.mem_biUnion.mpr ⟨C, hCS, ha⟩⟩
        ⟨b, Finset.mem_biUnion.mpr ⟨C, hCS, hb⟩⟩ := by
    obtain ⟨w⟩ := hconn C hCS ⟨a, ha⟩ ⟨b, hb⟩
    let f : H.induce (C : Set V) →g H.induce (U : Set V) :=
      ⟨fun x ↦ ⟨x.1, Finset.mem_biUnion.mpr ⟨C, hCS, x.2⟩⟩, fun h ↦ h⟩
    exact ⟨w.map f⟩
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨v₀, hv₀U⟩, fun ⟨v, hvU⟩ ↦ ?_⟩
  rcases Finset.mem_biUnion.mp hvU with ⟨C, hCS, hvC⟩
  by_cases hCy : C = y
  · subst hCy; exact hreach_in C hCS hv₀y hvC
  · obtain ⟨e, he⟩ := hstar C hCS hCy
    rcases e with ⟨a, b⟩
    rw [mem_edgeBetween] at he
    rcases he.2 with ⟨haC, hby⟩ | ⟨hay, hbC⟩
    · exact (hreach_in y hyS hv₀y hby).trans
        ((Adj.reachable (show (H.induce (U : Set V)).Adj
          ⟨b, Finset.mem_biUnion.mpr ⟨y, hyS, hby⟩⟩
          ⟨a, Finset.mem_biUnion.mpr ⟨C, hCS, haC⟩⟩ from he.1.symm)).trans
        (hreach_in C hCS haC hvC))
    · exact (hreach_in y hyS hv₀y hay).trans
        ((Adj.reachable (show (H.induce (U : Set V)).Adj
          ⟨a, Finset.mem_biUnion.mpr ⟨y, hyS, hay⟩⟩
          ⟨b, Finset.mem_biUnion.mpr ⟨C, hCS, hbC⟩⟩ from he.1)).trans
        (hreach_in C hCS hbC hvC))

/-- Ordered-adjacency count bound for a `K_t`-minor-free graph: at most `2 * 2^t * |ι|` ordered
adjacent pairs. -/
theorem card_ordered_adj_le_of_not_isMinor_completeGraph {ι : Type*} [Fintype ι]
    {G : SimpleGraph ι} [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t)
    (hfree : ¬ IsMinor (completeGraph (Fin t)) G) :
    #((Finset.univ ×ˢ Finset.univ).filter fun p : ι × ι ↦ G.Adj p.1 p.2) ≤
      2 * 2 ^ t * Fintype.card ι := by
  classical
  have hedge := card_edgeFinset_le_of_not_isMinor_completeGraph ht hfree
  have hhand := G.sum_degrees_eq_twice_card_edges
  have hbi : ((Finset.univ ×ˢ Finset.univ).filter fun p : ι × ι ↦ G.Adj p.1 p.2) =
      Finset.univ.biUnion fun u : ι ↦ (G.neighborFinset u).image fun v ↦ (u, v) := by
    ext ⟨u, v⟩
    simp [mem_neighborFinset]
  have hcard_eq :
      #((Finset.univ ×ˢ Finset.univ).filter fun p : ι × ι ↦ G.Adj p.1 p.2) =
        ∑ u : ι, G.degree u := by
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
        card_neighborFinset_eq_degree]
    · intro u _ w _ huw
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨v₁, -, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨v₂, -, heq⟩
      exact huw (Prod.mk.inj heq).1.symm
  calc #((Finset.univ ×ˢ Finset.univ).filter fun p : ι × ι ↦ G.Adj p.1 p.2)
      = 2 * #G.edgeFinset := by rw [hcard_eq, hhand]
    _ ≤ 2 * (2 ^ t * Fintype.card ι) := Nat.mul_le_mul_left 2 hedge
    _ = 2 * 2 ^ t * Fintype.card ι := by ring

end PartitionAlgebra

/-! ### Exponential hop-weight, endpoint loads, and flow pairing -/

section FlowPairing

variable {α : Type*}

/-- Exponential hop-length weight `∑ (p, w) ∈ F, 3^(|p| - 1) * w`. -/
@[expose] def flowExpWeight (F : ClusterFlow α) : ℝ :=
  (F.map fun pw ↦ (3 : ℝ) ^ (pw.1.length - 1) * pw.2).sum

@[simp]
theorem flowExpWeight_nil : flowExpWeight ([] : ClusterFlow α) = 0 := rfl

@[simp]
theorem flowExpWeight_cons (e : List α × ℝ) (F : ClusterFlow α) :
    flowExpWeight (e :: F) = (3 : ℝ) ^ (e.1.length - 1) * e.2 + flowExpWeight F := rfl

@[simp]
theorem flowExpWeight_append (F₁ F₂ : ClusterFlow α) :
    flowExpWeight (F₁ ++ F₂) = flowExpWeight F₁ + flowExpWeight F₂ := by
  simp [flowExpWeight]

@[simp]
theorem flowExpWeight_scale (c : ℝ) (F : ClusterFlow α) :
    flowExpWeight (flowScale c F) = c * flowExpWeight F := by
  induction F with
  | nil => simp
  | cons hd tl ih =>
      simp only [flowScale_cons, flowExpWeight_cons] at ih ⊢
      rw [ih]; ring

theorem flowExpWeight_extend {F : ClusterFlow α} (hne : ∀ pw ∈ F, pw.1 ≠ []) (z : α) :
    flowExpWeight (flowExtend F z) = 3 * flowExpWeight F := by
  induction F with
  | nil => simp
  | cons hd tl ih =>
      have hhd : 1 ≤ hd.1.length := List.length_pos_iff.mpr (hne hd (List.mem_cons_self ..))
      have htl := ih fun pw hpw ↦ hne pw (List.mem_cons_of_mem _ hpw)
      simp only [flowExtend_cons, flowExpWeight_cons] at htl ⊢
      have hlen : (hd.1 ++ [z]).length - 1 = (hd.1.length - 1) + 1 := by
        simp only [List.length_append, List.length_singleton]; omega
      rw [hlen, pow_succ, htl]
      ring

theorem three_pow_mul_flowValue_filter_le_flowExpWeight {F : ClusterFlow α} (hnn : IsNonnegFlow F)
    (k : ℕ) :
    (3 : ℝ) ^ k * flowValue (F.filter fun pw ↦ decide (k ≤ pw.1.length - 1)) ≤
      flowExpWeight F := by
  induction F with
  | nil => simp
  | cons hd tl ih =>
      have hhd_nn : 0 ≤ hd.2 := hnn hd (List.mem_cons_self ..)
      have htl := ih fun pw hpw ↦ hnn pw (List.mem_cons_of_mem _ hpw)
      rw [List.filter_cons, flowExpWeight_cons]
      by_cases hk : k ≤ hd.1.length - 1
      · simp only [hk, decide_true, ↓reduceIte, flowValue_cons]
        have hpow : (3 : ℝ) ^ k ≤ (3 : ℝ) ^ (hd.1.length - 1) :=
          pow_le_pow_right₀ (by norm_num) hk
        nlinarith
      · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hterm : 0 ≤ (3 : ℝ) ^ (hd.1.length - 1) * hd.2 :=
          mul_nonneg (pow_nonneg (by norm_num) _) hhd_nn
        linarith

/-- Total weight of walks in `F` starting at vertex `u`. -/
@[expose] def flowStartLoad [DecidableEq α] (F : ClusterFlow α) (u : α) : ℝ :=
  (F.map fun pw ↦ if pw.1.head? = some u then pw.2 else 0).sum

@[simp]
theorem flowStartLoad_nil [DecidableEq α] (u : α) :
    flowStartLoad ([] : ClusterFlow α) u = 0 := rfl

@[simp]
theorem flowStartLoad_cons [DecidableEq α] (e : List α × ℝ) (F : ClusterFlow α) (u : α) :
    flowStartLoad (e :: F) u = (if e.1.head? = some u then e.2 else 0) + flowStartLoad F u := rfl

@[simp]
theorem flowStartLoad_append [DecidableEq α] (F₁ F₂ : ClusterFlow α) (u : α) :
    flowStartLoad (F₁ ++ F₂) u = flowStartLoad F₁ u + flowStartLoad F₂ u := by
  simp [flowStartLoad]

@[simp]
theorem flowStartLoad_scale [DecidableEq α] (c : ℝ) (F : ClusterFlow α) (u : α) :
    flowStartLoad (flowScale c F) u = c * flowStartLoad F u := by
  induction F with
  | nil => simp
  | cons hd tl ih =>
      simp only [flowScale_cons, flowStartLoad_cons] at ih ⊢
      rw [ih]; split_ifs <;> ring

theorem flowStartLoad_extend [DecidableEq α] {F : ClusterFlow α}
    (hne : ∀ pw ∈ F, pw.1 ≠ []) (z u : α) :
    flowStartLoad (flowExtend F z) u = flowStartLoad F u := by
  induction F with
  | nil => rfl
  | cons hd tl ih =>
      have hhd := hne hd (List.mem_cons_self ..)
      have htl := ih fun pw hpw ↦ hne pw (List.mem_cons_of_mem _ hpw)
      simp only [flowExtend_cons, flowStartLoad_cons,
        List.head?_append_of_ne_nil _ hhd] at htl ⊢
      rw [htl]

theorem sum_flowStartLoad_eq_flowValue [DecidableEq α] {F : ClusterFlow α} {S : Finset α}
    (hhead : ∀ pw ∈ F, ∃ u ∈ S, pw.1.head? = some u) :
    ∑ u ∈ S, flowStartLoad F u = flowValue F := by
  induction F with
  | nil => simp
  | cons hd tl ih =>
      obtain ⟨u₀, hu₀S, hhd⟩ := hhead hd (List.mem_cons_self ..)
      have htl := ih fun pw hpw ↦ hhead pw (List.mem_cons_of_mem _ hpw)
      simp only [flowStartLoad_cons, flowValue_cons, Finset.sum_add_distrib, htl]
      congr 1
      rw [Finset.sum_eq_single u₀]
      · simp [hhd]
      · intro u _ hne
        simp [hhd, Ne.symm hne]
      · intro hnot; exact (hnot hu₀S).elim

/-- Total weight of walks in `F` starting at `u` and ending at `v`. -/
@[expose] def flowPairLoad [DecidableEq α] (F : ClusterFlow α) (u v : α) : ℝ :=
  (F.map fun pw ↦ if pw.1.head? = some u ∧ pw.1.getLast? = some v then pw.2 else 0).sum

@[simp]
theorem flowPairLoad_nil [DecidableEq α] (u v : α) :
    flowPairLoad ([] : ClusterFlow α) u v = 0 := rfl

@[simp]
theorem flowPairLoad_cons [DecidableEq α] (e : List α × ℝ) (F : ClusterFlow α) (u v : α) :
    flowPairLoad (e :: F) u v =
      (if e.1.head? = some u ∧ e.1.getLast? = some v then e.2 else 0) + flowPairLoad F u v := rfl

theorem sum_flowPairLoad_eq_flowStartLoad [DecidableEq α] {F : ClusterFlow α} {S : Finset α}
    (hlast : ∀ pw ∈ F, ∃ v ∈ S, pw.1.getLast? = some v) (u : α) :
    ∑ v ∈ S, flowPairLoad F u v = flowStartLoad F u := by
  induction F with
  | nil => simp
  | cons hd tl ih =>
      obtain ⟨v₀, hv₀S, hhd⟩ := hlast hd (List.mem_cons_self ..)
      have htl := ih fun pw hpw ↦ hlast pw (List.mem_cons_of_mem _ hpw)
      simp only [flowPairLoad_cons, flowStartLoad_cons, Finset.sum_add_distrib, htl]
      congr 1
      rw [Finset.sum_eq_single v₀]
      · simp [hhd]
      · intro v _ hne
        simp [hhd, Ne.symm hne]
      · intro hnot; exact (hnot hv₀S).elim

/-- Product pairing of two flows `F₁` and `F₂` (`p ++ q.reverse`) normalized by `E`. -/
@[expose] noncomputable def flowPair (E : ℝ) (F₁ F₂ : ClusterFlow α) : ClusterFlow α :=
  F₁.flatMap fun p ↦ F₂.map fun q ↦ (p.1 ++ q.1.reverse, p.2 * q.2 / E)

@[simp]
theorem flowPair_nil (E : ℝ) (F₂ : ClusterFlow α) :
    flowPair E ([] : ClusterFlow α) F₂ = [] := rfl

@[simp]
theorem flowPair_cons (E : ℝ) (p : List α × ℝ) (tl F₂ : ClusterFlow α) :
    flowPair E (p :: tl) F₂ =
      (F₂.map fun q ↦ (p.1 ++ q.1.reverse, p.2 * q.2 / E)) ++ flowPair E tl F₂ := rfl

theorem mem_flowPair {E : ℝ} {F₁ F₂ : ClusterFlow α} {pw : List α × ℝ} :
    pw ∈ flowPair E F₁ F₂ ↔
      ∃ p ∈ F₁, ∃ q ∈ F₂, pw = (p.1 ++ q.1.reverse, p.2 * q.2 / E) := by
  simp [flowPair, List.mem_flatMap, eq_comm]

/-- Product pairing of two flows `F₁` and `F₂` via a middle bridge vertex `x`. -/
@[expose] noncomputable def flowPairVia (x : α) (E : ℝ) (F₁ F₂ : ClusterFlow α) : ClusterFlow α :=
  F₁.flatMap fun p ↦ F₂.map fun q ↦ (p.1 ++ x :: q.1.reverse, p.2 * q.2 / E)

@[simp]
theorem flowPairVia_nil (x : α) (E : ℝ) (F₂ : ClusterFlow α) :
    flowPairVia x E ([] : ClusterFlow α) F₂ = [] := rfl

@[simp]
theorem flowPairVia_cons (x : α) (E : ℝ) (p : List α × ℝ) (tl F₂ : ClusterFlow α) :
    flowPairVia x E (p :: tl) F₂ =
      (F₂.map fun q ↦ (p.1 ++ x :: q.1.reverse, p.2 * q.2 / E)) ++
        flowPairVia x E tl F₂ := rfl

theorem mem_flowPairVia {x : α} {E : ℝ} {F₁ F₂ : ClusterFlow α} {pw : List α × ℝ} :
    pw ∈ flowPairVia x E F₁ F₂ ↔
      ∃ p ∈ F₁, ∃ q ∈ F₂, pw = (p.1 ++ x :: q.1.reverse, p.2 * q.2 / E) := by
  simp [flowPairVia, List.mem_flatMap, eq_comm]

theorem isNonnegFlow_flowPair {E : ℝ} (hE : 0 < E) {F₁ F₂ : ClusterFlow α}
    (h1 : IsNonnegFlow F₁) (h2 : IsNonnegFlow F₂) : IsNonnegFlow (flowPair E F₁ F₂) := by
  intro e he
  rcases List.mem_flatMap.mp he with ⟨p, hp, hm⟩
  rcases List.mem_map.mp hm with ⟨q, hq, rfl⟩
  exact div_nonneg (mul_nonneg (h1 p hp) (h2 q hq)) hE.le

theorem isNonnegFlow_flowPairVia (x : α) {E : ℝ} (hE : 0 < E) {F₁ F₂ : ClusterFlow α}
    (h1 : IsNonnegFlow F₁) (h2 : IsNonnegFlow F₂) :
    IsNonnegFlow (flowPairVia x E F₁ F₂) := by
  intro e he
  rcases List.mem_flatMap.mp he with ⟨p, hp, hm⟩
  rcases List.mem_map.mp hm with ⟨q, hq, rfl⟩
  exact div_nonneg (mul_nonneg (h1 p hp) (h2 q hq)) hE.le

private lemma map_sum_mul_div (a E : ℝ) (F₂ : ClusterFlow α) :
    (F₂.map fun q ↦ a * q.2 / E).sum = a * flowValue F₂ / E := by
  induction F₂ with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, flowValue_cons, ih]
      ring

theorem flowValue_flowPair (E : ℝ) (F₁ F₂ : ClusterFlow α) :
    flowValue (flowPair E F₁ F₂) = flowValue F₁ * flowValue F₂ / E := by
  induction F₁ with
  | nil => simp [flowPair]
  | cons p tl ih =>
      simp only [flowPair, List.flatMap_cons, flowValue_append, flowValue_cons] at ih ⊢
      rw [ih]
      have hmap : flowValue (F₂.map fun q ↦ (p.1 ++ q.1.reverse, p.2 * q.2 / E)) =
          p.2 * flowValue F₂ / E := by
        change ((F₂.map fun q ↦ (p.1 ++ q.1.reverse, p.2 * q.2 / E)).map Prod.snd).sum = _
        simpa [List.map_map, Function.comp_def] using map_sum_mul_div p.2 E F₂
      rw [hmap]; ring

theorem flowValue_flowPairVia (x : α) (E : ℝ) (F₁ F₂ : ClusterFlow α) :
    flowValue (flowPairVia x E F₁ F₂) = flowValue F₁ * flowValue F₂ / E := by
  induction F₁ with
  | nil => simp [flowPairVia]
  | cons p tl ih =>
      simp only [flowPairVia, List.flatMap_cons, flowValue_append, flowValue_cons] at ih ⊢
      rw [ih]
      have hmap : flowValue (F₂.map fun q ↦ (p.1 ++ x :: q.1.reverse, p.2 * q.2 / E)) =
          p.2 * flowValue F₂ / E := by
        change ((F₂.map fun q ↦ (p.1 ++ x :: q.1.reverse, p.2 * q.2 / E)).map Prod.snd).sum = _
        simpa [List.map_map, Function.comp_def] using map_sum_mul_div p.2 E F₂
      rw [hmap]; ring

theorem flowStartLoad_flowPair [DecidableEq α] (E : ℝ) {F₁ F₂ : ClusterFlow α}
    (hne1 : ∀ p ∈ F₁, p.1 ≠ []) (u : α) :
    flowStartLoad (flowPair E F₁ F₂) u = flowStartLoad F₁ u * flowValue F₂ / E := by
  induction F₁ with
  | nil => simp [flowPair, flowStartLoad]
  | cons p tl ih =>
      have hp := hne1 p (List.mem_cons_self ..)
      have htl := ih fun q hq ↦ hne1 q (List.mem_cons_of_mem _ hq)
      simp only [flowPair, List.flatMap_cons, flowStartLoad_append, flowStartLoad_cons] at htl ⊢
      rw [htl]
      have hmap : flowStartLoad (F₂.map fun q ↦ (p.1 ++ q.1.reverse, p.2 * q.2 / E)) u =
          (if p.1.head? = some u then p.2 else 0) * flowValue F₂ / E := by
        unfold flowStartLoad
        rw [List.map_map]
        have heq : ((fun pw : List α × ℝ ↦ if pw.1.head? = some u then pw.2 else 0) ∘
            fun q : List α × ℝ ↦ (p.1 ++ q.1.reverse, p.2 * q.2 / E)) =
            fun q ↦ (if p.1.head? = some u then p.2 else 0) * q.2 / E := by
          ext q
          simp only [Function.comp_def, List.head?_append_of_ne_nil _ hp]
          split_ifs <;> ring
        rw [heq, map_sum_mul_div]
      rw [hmap]; ring

theorem flowStartLoad_flowPairVia [DecidableEq α] (x : α) (E : ℝ) {F₁ F₂ : ClusterFlow α}
    (hne1 : ∀ p ∈ F₁, p.1 ≠ []) (u : α) :
    flowStartLoad (flowPairVia x E F₁ F₂) u = flowStartLoad F₁ u * flowValue F₂ / E := by
  induction F₁ with
  | nil => simp [flowPairVia, flowStartLoad]
  | cons p tl ih =>
      have hp := hne1 p (List.mem_cons_self ..)
      have htl := ih fun q hq ↦ hne1 q (List.mem_cons_of_mem _ hq)
      simp only [flowPairVia, List.flatMap_cons, flowStartLoad_append,
        flowStartLoad_cons] at htl ⊢
      rw [htl]
      have hmap : flowStartLoad (F₂.map fun q ↦ (p.1 ++ x :: q.1.reverse, p.2 * q.2 / E)) u =
          (if p.1.head? = some u then p.2 else 0) * flowValue F₂ / E := by
        unfold flowStartLoad
        rw [List.map_map]
        have heq : ((fun pw : List α × ℝ ↦ if pw.1.head? = some u then pw.2 else 0) ∘
            fun q : List α × ℝ ↦ (p.1 ++ x :: q.1.reverse, p.2 * q.2 / E)) =
            fun q ↦ (if p.1.head? = some u then p.2 else 0) * q.2 / E := by
          ext q
          simp only [Function.comp_def, List.head?_append_of_ne_nil _ hp]
          split_ifs <;> ring
        rw [heq, map_sum_mul_div]
      rw [hmap]; ring

private lemma pathEdgeCount_append_rev [DecidableEq α] {p q : List α} {c₁ c₂ : α}
    (hp : p.getLast? = some c₁) (hq : q.getLast? = some c₂) (e : Sym2 α) :
    pathEdgeCount (p ++ q.reverse) e =
      pathEdgeCount p e + pathEdgeCount q e + if s(c₁, c₂) = e then 1 else 0 := by
  have hq' : q.reverse.head? = some c₂ := by rwa [List.head?_reverse]
  have hrev := pathEdgeCount_reverse q e
  rw [pathEdgeCount_def, pathEdgeCount_def] at hrev ⊢
  rw [pathEdgeCount_def, BuildTree.pathEdges_append hp hq', List.countP_append,
    List.countP_cons, hrev]
  by_cases h : s(c₁, c₂) = e
  · simp [h]; omega
  · simp [h]

private lemma pathEdgeCount_append_via_rev [DecidableEq α] {p q : List α} {c₁ c₂ x : α}
    (hp : p.getLast? = some c₁) (hq : q.getLast? = some c₂) (e : Sym2 α) :
    pathEdgeCount (p ++ x :: q.reverse) e =
      pathEdgeCount p e + pathEdgeCount q e +
        (if s(c₁, x) = e then 1 else 0) + (if s(x, c₂) = e then 1 else 0) := by
  have hp' : (p ++ [x]).getLast? = some x := by simp
  have h1 : p ++ x :: q.reverse = (p ++ [x]) ++ q.reverse := by simp
  rw [h1]
  have heq := pathEdgeCount_append_rev (p := p ++ [x]) (q := q) hp' hq e
  rw [pathEdgeCount_append_singleton hp] at heq
  omega

theorem flowEdgeLoad_flowPair [DecidableEq α] {E : ℝ} {F₁ F₂ : ClusterFlow α}
    {c₁ c₂ : α} (h1 : ∀ p ∈ F₁, p.1.getLast? = some c₁)
    (h2 : ∀ q ∈ F₂, q.1.getLast? = some c₂) (e : Sym2 α) :
    flowEdgeLoad (flowPair E F₁ F₂) e =
      (flowEdgeLoad F₁ e * flowValue F₂ + flowValue F₁ * flowEdgeLoad F₂ e +
        (if s(c₁, c₂) = e then flowValue F₁ * flowValue F₂ else 0)) / E := by
  induction F₁ with
  | nil => simp [flowPair]
  | cons p tl ih =>
      have hp := h1 p (List.mem_cons_self ..)
      have htl := ih fun r hr ↦ h1 r (List.mem_cons_of_mem _ hr)
      simp only [flowPair, List.flatMap_cons, flowEdgeLoad_append, flowValue_cons] at htl ⊢
      rw [flowEdgeLoad_cons, htl]
      have hinner :
          flowEdgeLoad (F₂.map fun q ↦ (p.1 ++ q.1.reverse, p.2 * q.2 / E)) e =
            ((pathEdgeCount p.1 e : ℝ) * p.2 * flowValue F₂ + p.2 * flowEdgeLoad F₂ e +
              (if s(c₁, c₂) = e then p.2 * flowValue F₂ else 0)) / E := by
        clear htl h1 ih tl
        induction F₂ with
        | nil => simp
        | cons q qt ihq =>
            have hq := h2 q (List.mem_cons_self ..)
            have hqt := ihq fun r hr ↦ h2 r (List.mem_cons_of_mem _ hr)
            simp only [List.map_cons, flowEdgeLoad_cons, flowValue_cons] at hqt ⊢
            rw [pathEdgeCount_append_rev hp hq, hqt]
            split_ifs <;> push_cast <;> ring
      rw [hinner]
      split_ifs <;> ring

theorem flowEdgeLoad_flowPairVia [DecidableEq α] {x : α} {E : ℝ} {F₁ F₂ : ClusterFlow α}
    {c₁ c₂ : α} (h1 : ∀ p ∈ F₁, p.1.getLast? = some c₁)
    (h2 : ∀ q ∈ F₂, q.1.getLast? = some c₂) (e : Sym2 α) :
    flowEdgeLoad (flowPairVia x E F₁ F₂) e =
      (flowEdgeLoad F₁ e * flowValue F₂ + flowValue F₁ * flowEdgeLoad F₂ e +
        (if s(c₁, x) = e then flowValue F₁ * flowValue F₂ else 0) +
        (if s(x, c₂) = e then flowValue F₁ * flowValue F₂ else 0)) / E := by
  induction F₁ with
  | nil => simp [flowPairVia]
  | cons p tl ih =>
      have hp := h1 p (List.mem_cons_self ..)
      have htl := ih fun r hr ↦ h1 r (List.mem_cons_of_mem _ hr)
      simp only [flowPairVia, List.flatMap_cons, flowEdgeLoad_append, flowValue_cons] at htl ⊢
      rw [flowEdgeLoad_cons, htl]
      have hinner :
          flowEdgeLoad (F₂.map fun q ↦ (p.1 ++ x :: q.1.reverse, p.2 * q.2 / E)) e =
            ((pathEdgeCount p.1 e : ℝ) * p.2 * flowValue F₂ + p.2 * flowEdgeLoad F₂ e +
              (if s(c₁, x) = e then p.2 * flowValue F₂ else 0) +
              (if s(x, c₂) = e then p.2 * flowValue F₂ else 0)) / E := by
        clear htl h1 ih tl
        induction F₂ with
        | nil => simp
        | cons q qt ihq =>
            have hq := h2 q (List.mem_cons_self ..)
            have hqt := ihq fun r hr ↦ h2 r (List.mem_cons_of_mem _ hr)
            simp only [List.map_cons, flowEdgeLoad_cons, flowValue_cons] at hqt ⊢
            rw [pathEdgeCount_append_via_rev hp hq, hqt]
            split_ifs <;> push_cast <;> ring
      rw [hinner]
      split_ifs <;> ring

theorem isNonnegFlow_filter {F : ClusterFlow α} (hnn : IsNonnegFlow F)
    (P : List α × ℝ → Bool) : IsNonnegFlow (F.filter P) :=
  fun e he ↦ hnn e (List.mem_of_mem_filter he)

theorem flowValue_filter_le_of_imp {F : ClusterFlow α} (hnn : IsNonnegFlow F)
    {P Q : List α × ℝ → Bool} (himp : ∀ e ∈ F, P e = true → Q e = true) :
    flowValue (F.filter P) ≤ flowValue (F.filter Q) := by
  induction F with
  | nil => simp
  | cons hd tl ih =>
      have hhd_nn : 0 ≤ hd.2 := hnn hd (List.mem_cons_self ..)
      have htl := ih (fun e he ↦ hnn e (List.mem_cons_of_mem _ he))
        (fun e he ↦ himp e (List.mem_cons_of_mem _ he))
      rw [List.filter_cons, List.filter_cons]
      cases hP : P hd <;> cases hQ : Q hd
      · exact htl
      · simp only [Bool.false_eq_true, ↓reduceIte, flowValue_cons]; linarith
      · exact absurd (himp hd (List.mem_cons_self ..) hP) (by simp [hQ])
      · simp only [↓reduceIte, flowValue_cons]; linarith

private lemma flowValue_filter_long_pair_aux (comb : List α → List α → List α)
    {E : ℝ} (hE : 0 < E) {F₁ F₂ : ClusterFlow α}
    (h1 : IsNonnegFlow F₁) (h2 : IsNonnegFlow F₂)
    {k : ℕ} (hlen : ∀ p ∈ F₁, ∀ q ∈ F₂, 2 * k + 2 ≤ (comb p.1 q.1).length - 1 →
      k ≤ p.1.length - 1 ∨ k ≤ q.1.length - 1) :
    flowValue ((F₁.flatMap fun p ↦ F₂.map fun q ↦ (comb p.1 q.1, p.2 * q.2 / E)).filter
      fun pw ↦ decide (2 * k + 2 ≤ pw.1.length - 1)) ≤
      (flowValue (F₁.filter fun pw ↦ decide (k ≤ pw.1.length - 1)) * flowValue F₂ +
        flowValue F₁ *
          flowValue (F₂.filter fun pw ↦ decide (k ≤ pw.1.length - 1))) / E := by
  induction F₁ with
  | nil => simp
  | cons p tl ih =>
      have hp_nn : 0 ≤ p.2 := h1 p (List.mem_cons_self ..)
      have htl := ih (fun r hr ↦ h1 r (List.mem_cons_of_mem _ hr))
        (fun r hr q hq ↦ hlen r (List.mem_cons_of_mem _ hr) q hq)
      simp only [List.flatMap_cons, List.filter_append, flowValue_append, List.filter_cons,
        flowValue_cons] at htl ⊢
      have hstep :
          flowValue ((F₂.map fun q ↦ (comb p.1 q.1, p.2 * q.2 / E)).filter
            fun pw ↦ decide (2 * k + 2 ≤ pw.1.length - 1)) ≤
            ((if k ≤ p.1.length - 1 then p.2 else 0) * flowValue F₂ +
              p.2 * flowValue (F₂.filter fun pw ↦ decide (k ≤ pw.1.length - 1))) / E := by
        by_cases hpk : k ≤ p.1.length - 1
        · simp only [hpk, ↓reduceIte]
          have hle1 : flowValue ((F₂.map fun q ↦ (comb p.1 q.1, p.2 * q.2 / E)).filter
              fun pw ↦ decide (2 * k + 2 ≤ pw.1.length - 1)) ≤
              flowValue (F₂.map fun q ↦ (comb p.1 q.1, p.2 * q.2 / E)) := by
            have hnn_map : IsNonnegFlow (F₂.map fun q ↦ (comb p.1 q.1, p.2 * q.2 / E)) := by
              intro e he
              rcases List.mem_map.mp he with ⟨q, hq, rfl⟩
              exact div_nonneg (mul_nonneg hp_nn (h2 q hq)) hE.le
            have htr := flowValue_filter_le_of_imp hnn_map
              (P := fun pw ↦ decide (2 * k + 2 ≤ pw.1.length - 1))
              (Q := fun _ ↦ true) (fun _ _ _ ↦ rfl)
            simpa [List.filter_true] using htr
          have hmap : flowValue (F₂.map fun q ↦ (comb p.1 q.1, p.2 * q.2 / E)) =
              p.2 * flowValue F₂ / E := by
            change ((F₂.map fun q ↦ (comb p.1 q.1, p.2 * q.2 / E)).map Prod.snd).sum = _
            simpa [List.map_map, Function.comp_def] using map_sum_mul_div p.2 E F₂
          have hnn2 :
              0 ≤ p.2 * flowValue (F₂.filter fun pw ↦ decide (k ≤ pw.1.length - 1)) / E :=
            div_nonneg (mul_nonneg hp_nn (flowValue_nonneg (isNonnegFlow_filter h2 _))) hE.le
          rw [hmap] at hle1
          linarith [show (p.2 * flowValue F₂ + p.2 * flowValue (F₂.filter fun pw ↦
            decide (k ≤ pw.1.length - 1))) / E = p.2 * flowValue F₂ / E +
            p.2 * flowValue (F₂.filter fun pw ↦ decide (k ≤ pw.1.length - 1)) / E by ring]
        · simp only [hpk, ↓reduceIte, zero_mul, zero_add]
          have hlen_p : ∀ q ∈ F₂, 2 * k + 2 ≤ (comb p.1 q.1).length - 1 →
              k ≤ q.1.length - 1 := fun q hq h ↦
            (hlen p (List.mem_cons_self ..) q hq h).resolve_left hpk
          clear htl h1 ih tl hlen hpk
          induction F₂ with
          | nil => simp
          | cons q qt ihq =>
              have hq_nn : 0 ≤ q.2 := h2 q (List.mem_cons_self ..)
              have hqt := ihq (fun r hr ↦ h2 r (List.mem_cons_of_mem _ hr))
                (fun r hr ↦ hlen_p r (List.mem_cons_of_mem _ hr))
              simp only [List.map_cons, List.filter_cons]
              by_cases hl : 2 * k + 2 ≤ (comb p.1 q.1).length - 1
              · have hqk := hlen_p q (List.mem_cons_self ..) hl
                simp only [hl, hqk, decide_true, ↓reduceIte, flowValue_cons]
                linarith [show p.2 * (q.2 + flowValue (qt.filter fun pw ↦
                  decide (k ≤ pw.1.length - 1))) / E = p.2 * q.2 / E +
                  p.2 * flowValue (qt.filter fun pw ↦ decide (k ≤ pw.1.length - 1)) / E by ring]
              · simp only [hl, decide_false, Bool.false_eq_true, ↓reduceIte]
                by_cases hqk : k ≤ q.1.length - 1
                · simp only [hqk, decide_true, ↓reduceIte, flowValue_cons]
                  have hnn' : 0 ≤ p.2 * q.2 / E := div_nonneg (mul_nonneg hp_nn hq_nn) hE.le
                  linarith [show p.2 * (q.2 + flowValue (qt.filter fun pw ↦
                    decide (k ≤ pw.1.length - 1))) / E = p.2 * q.2 / E +
                    p.2 * flowValue (qt.filter fun pw ↦
                      decide (k ≤ pw.1.length - 1)) / E by ring]
                · simp only [hqk, decide_false, Bool.false_eq_true, ↓reduceIte]
                  exact hqt
      by_cases hpk : k ≤ p.1.length - 1
      · simp only [hpk, decide_true, ↓reduceIte, flowValue_cons] at hstep ⊢
        linarith [show ((p.2 + flowValue (tl.filter fun pw ↦ decide (k ≤ pw.1.length - 1))) *
          flowValue F₂ + (p.2 + flowValue tl) * flowValue (F₂.filter fun pw ↦
          decide (k ≤ pw.1.length - 1))) / E =
          (p.2 * flowValue F₂ + p.2 * flowValue (F₂.filter fun pw ↦
          decide (k ≤ pw.1.length - 1))) / E +
          (flowValue (tl.filter fun pw ↦ decide (k ≤ pw.1.length - 1)) * flowValue F₂ +
          flowValue tl * flowValue (F₂.filter fun pw ↦
            decide (k ≤ pw.1.length - 1))) / E by ring]
      · simp only [hpk, decide_false, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
        linarith [show (flowValue (tl.filter fun pw ↦ decide (k ≤ pw.1.length - 1)) *
          flowValue F₂ + (p.2 + flowValue tl) * flowValue (F₂.filter fun pw ↦
          decide (k ≤ pw.1.length - 1))) / E =
          (0 * flowValue F₂ + p.2 * flowValue (F₂.filter fun pw ↦
          decide (k ≤ pw.1.length - 1))) / E +
          (flowValue (tl.filter fun pw ↦ decide (k ≤ pw.1.length - 1)) * flowValue F₂ +
          flowValue tl * flowValue (F₂.filter fun pw ↦
            decide (k ≤ pw.1.length - 1))) / E by ring]

theorem flowValue_filter_long_flowPair_le {E : ℝ} (hE : 0 < E) {F₁ F₂ : ClusterFlow α}
    (h1 : IsNonnegFlow F₁) (h2 : IsNonnegFlow F₂)
    (hne1 : ∀ p ∈ F₁, p.1 ≠ []) (hne2 : ∀ q ∈ F₂, q.1 ≠ []) (k : ℕ) :
    flowValue ((flowPair E F₁ F₂).filter fun pw ↦ decide (2 * k + 2 ≤ pw.1.length - 1)) ≤
      (flowValue (F₁.filter fun pw ↦ decide (k ≤ pw.1.length - 1)) * flowValue F₂ +
        flowValue F₁ *
          flowValue (F₂.filter fun pw ↦ decide (k ≤ pw.1.length - 1))) / E := by
  refine flowValue_filter_long_pair_aux (fun p q ↦ p ++ q.reverse) hE h1 h2
    fun p hp q hq hl ↦ ?_
  have hp1 : 1 ≤ p.1.length := List.length_pos_iff.mpr (hne1 p hp)
  have hq1 : 1 ≤ q.1.length := List.length_pos_iff.mpr (hne2 q hq)
  simp only [List.length_append, List.length_reverse] at hl
  omega

theorem flowValue_filter_long_flowPairVia_le (x : α) {E : ℝ} (hE : 0 < E)
    {F₁ F₂ : ClusterFlow α} (h1 : IsNonnegFlow F₁) (h2 : IsNonnegFlow F₂)
    (hne1 : ∀ p ∈ F₁, p.1 ≠ []) (hne2 : ∀ q ∈ F₂, q.1 ≠ []) (k : ℕ) :
    flowValue ((flowPairVia x E F₁ F₂).filter
        fun pw ↦ decide (2 * k + 2 ≤ pw.1.length - 1)) ≤
      (flowValue (F₁.filter fun pw ↦ decide (k ≤ pw.1.length - 1)) * flowValue F₂ +
        flowValue F₁ *
          flowValue (F₂.filter fun pw ↦ decide (k ≤ pw.1.length - 1))) / E := by
  refine flowValue_filter_long_pair_aux (fun p q ↦ p ++ x :: q.reverse) hE h1 h2
    fun p hp q hq hl ↦ ?_
  have hp1 : 1 ≤ p.1.length := List.length_pos_iff.mpr (hne1 p hp)
  have hq1 : 1 ≤ q.1.length := List.length_pos_iff.mpr (hne2 q hq)
  simp only [List.length_append, List.length_cons, List.length_reverse] at hl
  omega

end FlowPairing

/-! ### Connected components of a cluster subset -/

section ClusterComps

variable {V : Type*}

/-- Connected components of `D ⊆ π` in `clusterGraph H D`, represented as subsets of `D`. -/
@[expose] noncomputable def clusterComps [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (D : Finset (Finset V)) : Finset (Finset (Finset V)) := by
  classical
  let G := clusterGraph H D
  exact D.attach.image fun x ↦ (D.attach.filter fun y ↦ G.Reachable x y).image Subtype.val

theorem clusterComps_props [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {π D : Finset (Finset V)} (hpart : IsClusterPartition π) (hD : D ⊆ π)
    (hC_conn : ∀ C ∈ π, (H.induce (C : Set V)).Connected) :
    (∀ K ∈ clusterComps H D, K.Nonempty ∧ K ⊆ D) ∧
    (clusterComps H D : Set (Finset (Finset V))).PairwiseDisjoint id ∧
    (clusterComps H D).biUnion id = D ∧
    (∀ K₁ ∈ clusterComps H D, ∀ K₂ ∈ clusterComps H D,
      K₁ ≠ K₂ → wtBetween H K₁ K₂ = 0) ∧
    (∀ K ∈ clusterComps H D, (H.induce (K.biUnion id : Set V)).Connected) ∧
    cutM H D = ∑ K ∈ clusterComps H D, cutM H K := by
  classical
  let G := clusterGraph H D
  let compOf : D → Finset (Finset V) := fun x ↦
    (D.attach.filter fun y ↦ G.Reachable x y).image Subtype.val
  have hcomp_def : clusterComps H D = D.attach.image compOf := by
    unfold clusterComps; rfl
  have hmem_comp (x : D) (C : Finset V) :
      C ∈ compOf x ↔ ∃ hC : C ∈ D, G.Reachable x ⟨C, hC⟩ := by
    simp [compOf]
  have hcomp_eq (x₁ x₂ : D) (hr : G.Reachable x₁ x₂) : compOf x₁ = compOf x₂ := by
    ext C
    simp only [hmem_comp]
    exact ⟨fun ⟨hC, h1⟩ ↦ ⟨hC, hr.symm.trans h1⟩,
      fun ⟨hC, h2⟩ ↦ ⟨hC, hr.trans h2⟩⟩
  have hne_sub : ∀ K ∈ clusterComps H D, K.Nonempty ∧ K ⊆ D := by
    intro K hK
    rw [hcomp_def] at hK
    rcases Finset.mem_image.mp hK with ⟨x, -, rfl⟩
    exact ⟨⟨x.1, (hmem_comp x x.1).mpr ⟨x.2, Reachable.refl x⟩⟩,
      fun C hC ↦ ((hmem_comp x C).mp hC).1⟩
  have hdisj : (clusterComps H D : Set (Finset (Finset V))).PairwiseDisjoint id := by
    intro K₁ hK₁ K₂ hK₂ hne
    have hK₁' : K₁ ∈ D.attach.image compOf := hcomp_def ▸ Finset.mem_coe.mp hK₁
    have hK₂' : K₂ ∈ D.attach.image compOf := hcomp_def ▸ Finset.mem_coe.mp hK₂
    rcases Finset.mem_image.mp hK₁' with ⟨x₁, -, rfl⟩
    rcases Finset.mem_image.mp hK₂' with ⟨x₂, -, rfl⟩
    dsimp only [Function.onFun, id_eq]
    rw [Finset.disjoint_left]
    intro C h1 h2
    obtain ⟨hCD, hr1⟩ := (hmem_comp x₁ C).mp h1
    obtain ⟨_, hr2⟩ := (hmem_comp x₂ C).mp h2
    exact hne (hcomp_eq x₁ x₂ (hr1.trans hr2.symm))
  have hbi : (clusterComps H D).biUnion id = D := by
    ext C
    simp only [Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨K, hK, hCK⟩
      exact (hne_sub K hK).2 hCK
    · intro hCD
      refine ⟨compOf ⟨C, hCD⟩, ?_, (hmem_comp _ _).mpr ⟨hCD, Reachable.refl _⟩⟩
      rw [hcomp_def]
      exact Finset.mem_image.mpr ⟨⟨C, hCD⟩, Finset.mem_attach _ _, rfl⟩
  have hno_edge : ∀ K₁ ∈ clusterComps H D, ∀ K₂ ∈ clusterComps H D,
      K₁ ≠ K₂ → wtBetween H K₁ K₂ = 0 := by
    intro K₁ hK₁ K₂ hK₂ hne
    have hK₁sub := (hne_sub K₁ hK₁).2.trans hD
    have hK₂sub := (hne_sub K₂ hK₂).2.trans hD
    rw [wtBetween_eq_sum H hpart hK₁sub hK₂sub (hdisj hK₁ hK₂ hne)]
    refine Finset.sum_eq_zero fun C₁ hC₁ ↦ Finset.sum_eq_zero fun C₂ hC₂ ↦ ?_
    have hK₁' : K₁ ∈ D.attach.image compOf := hcomp_def ▸ hK₁
    have hK₂' : K₂ ∈ D.attach.image compOf := hcomp_def ▸ hK₂
    rcases Finset.mem_image.mp hK₁' with ⟨x₁, -, rfl⟩
    rcases Finset.mem_image.mp hK₂' with ⟨x₂, -, rfl⟩
    obtain ⟨hC₁D, hr1⟩ := (hmem_comp x₁ C₁).mp hC₁
    obtain ⟨hC₂D, hr2⟩ := (hmem_comp x₂ C₂).mp hC₂
    have hCne : C₁ ≠ C₂ := fun h ↦ by
      subst h; exact hne (hcomp_eq x₁ x₂ (hr1.trans hr2.symm))
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    have hadj : G.Adj ⟨C₁, hC₁D⟩ ⟨C₂, hC₂D⟩ :=
      ⟨fun h ↦ hCne (congrArg Subtype.val h), ⟨e, he⟩⟩
    exact hne (hcomp_eq x₁ x₂ ((hr1.trans hadj.reachable).trans hr2.symm))
  have hconn : ∀ K ∈ clusterComps H D, (H.induce (K.biUnion id : Set V)).Connected := by
    intro K hK
    have hK' : K ∈ D.attach.image compOf := hcomp_def ▸ hK
    rcases Finset.mem_image.mp hK' with ⟨x₀, -, rfl⟩
    obtain ⟨v₀, hv₀⟩ := hpart.1 x₀.1 (hD x₀.2)
    let U : Finset V := (compOf x₀).biUnion id
    have hv₀U : v₀ ∈ U := Finset.mem_biUnion.mpr
      ⟨x₀.1, (hmem_comp x₀ x₀.1).mpr ⟨x₀.2, Reachable.refl x₀⟩, hv₀⟩
    have hreach_in (C : Finset V) (hCK : C ∈ compOf x₀)
        {a b : V} (ha : a ∈ C) (hb : b ∈ C) :
        (H.induce (U : Set V)).Reachable ⟨a, Finset.mem_biUnion.mpr ⟨C, hCK, ha⟩⟩
          ⟨b, Finset.mem_biUnion.mpr ⟨C, hCK, hb⟩⟩ := by
      have hCπ : C ∈ π := hD ((hmem_comp x₀ C).mp hCK).1
      obtain ⟨w⟩ := hC_conn C hCπ ⟨a, ha⟩ ⟨b, hb⟩
      let f : H.induce (C : Set V) →g H.induce (U : Set V) :=
        ⟨fun z ↦ ⟨z.1, Finset.mem_biUnion.mpr ⟨C, hCK, z.2⟩⟩, fun h ↦ h⟩
      exact ⟨w.map f⟩
    have hreach_walk : ∀ (x y : D) (w : G.Walk x y) (hx : G.Reachable x₀ x)
        (a : V) (ha : a ∈ x.1) (b : V) (hb : b ∈ y.1),
        (H.induce (U : Set V)).Reachable
          ⟨a, Finset.mem_biUnion.mpr ⟨x.1, (hmem_comp x₀ x.1).mpr ⟨x.2, hx⟩, ha⟩⟩
          ⟨b, Finset.mem_biUnion.mpr
            ⟨y.1, (hmem_comp x₀ y.1).mpr ⟨y.2, hx.trans w.reachable⟩, hb⟩⟩ := by
      intro x y w
      induction w with
      | nil =>
          intro hx a ha b hb
          exact hreach_in _ ((hmem_comp x₀ _).mpr ⟨_, hx⟩) ha hb
      | @cons x y z hadj w ih =>
          intro hx a ha b hb
          have hy : G.Reachable x₀ y := hx.trans hadj.reachable
          obtain ⟨e, he⟩ := hadj.2
          rcases e with ⟨p, q⟩
          rw [mem_edgeBetween] at he
          rcases he.2 with ⟨hp, hq⟩ | ⟨hp, hq⟩
          · have hpU : p ∈ U :=
              Finset.mem_biUnion.mpr ⟨x.1, (hmem_comp x₀ x.1).mpr ⟨x.2, hx⟩, hp⟩
            have hqU : q ∈ U :=
              Finset.mem_biUnion.mpr ⟨y.1, (hmem_comp x₀ y.1).mpr ⟨y.2, hy⟩, hq⟩
            exact (hreach_in x.1 ((hmem_comp x₀ x.1).mpr ⟨x.2, hx⟩) ha hp).trans
              ((Adj.reachable (show (H.induce (U : Set V)).Adj ⟨p, hpU⟩ ⟨q, hqU⟩ from
                he.1)).trans (ih hy q hq b hb))
          · have hqU : q ∈ U :=
              Finset.mem_biUnion.mpr ⟨x.1, (hmem_comp x₀ x.1).mpr ⟨x.2, hx⟩, hq⟩
            have hpU : p ∈ U :=
              Finset.mem_biUnion.mpr ⟨y.1, (hmem_comp x₀ y.1).mpr ⟨y.2, hy⟩, hp⟩
            exact (hreach_in x.1 ((hmem_comp x₀ x.1).mpr ⟨x.2, hx⟩) ha hq).trans
              ((Adj.reachable (show (H.induce (U : Set V)).Adj ⟨q, hqU⟩ ⟨p, hpU⟩ from
                he.1.symm)).trans (ih hy p hp b hb))
    rw [connected_iff_exists_forall_reachable]
    refine ⟨⟨v₀, hv₀U⟩, fun ⟨v, hvU⟩ ↦ ?_⟩
    rcases Finset.mem_biUnion.mp hvU with ⟨C, hCK, hvC⟩
    obtain ⟨hCD, hr⟩ := (hmem_comp x₀ C).mp hCK
    obtain ⟨w⟩ := hr
    exact hreach_walk x₀ ⟨C, hCD⟩ w (Reachable.refl x₀) v₀ hv₀ v hvC
  have hcut_eq : cutM H D = ∑ K ∈ clusterComps H D, cutM H K := by
    rw [cutM_eq_wtBetween_sdiff H hpart hD, wtBetween_eq_sum H hpart hD Finset.sdiff_subset
      Finset.disjoint_sdiff]
    have hsplit_sum :
        ∑ C ∈ D, ∑ E ∈ π \ D, #(edgeBetween H C E) =
          ∑ K ∈ clusterComps H D, ∑ C ∈ K, ∑ E ∈ π \ D, #(edgeBetween H C E) := by
      have := Finset.sum_biUnion (s := clusterComps H D) (t := id) hdisj
        (f := fun C ↦ ∑ E ∈ π \ D, #(edgeBetween H C E))
      rw [hbi] at this
      simpa only [id_eq] using this
    rw [hsplit_sum]
    refine Finset.sum_congr rfl fun K hK ↦ ?_
    have hKsub : K ⊆ D := (hne_sub K hK).2
    have hKπ : K ⊆ π := hKsub.trans hD
    rw [cutM_eq_wtBetween_sdiff H hpart hKπ,
      wtBetween_eq_sum H hpart hKπ Finset.sdiff_subset Finset.disjoint_sdiff]
    have hsdiff_split : π \ K = (D \ K) ∪ (π \ D) := by
      ext C
      simp only [Finset.mem_sdiff, Finset.mem_union]
      by_cases hCD : C ∈ D
      · simp [hCD, hD hCD]
      · have hCK : C ∉ K := fun h ↦ hCD (hKsub h)
        simp [hCD, hCK]
    have hdisj_sd : Disjoint (D \ K) (π \ D) :=
      Finset.disjoint_left.mpr fun C h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
    rw [hsdiff_split, Finset.sum_congr rfl fun C _ ↦ Finset.sum_union hdisj_sd,
      Finset.sum_add_distrib]
    have hzero : ∑ C ∈ K, ∑ E ∈ D \ K, #(edgeBetween H C E) = 0 := by
      have hDK : D \ K = ((clusterComps H D).erase K).biUnion id := by
        ext C
        simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_erase, id_eq]
        constructor
        · rintro ⟨hCD, hCnK⟩
          have hCU : C ∈ (clusterComps H D).biUnion id := hbi.symm ▸ hCD
          rcases Finset.mem_biUnion.mp hCU with ⟨K', hK', hCK'⟩
          exact ⟨K', ⟨fun heq ↦ hCnK (heq ▸ hCK'), hK'⟩, hCK'⟩
        · rintro ⟨K', ⟨hne, hK'⟩, hCK'⟩
          exact ⟨(hne_sub K' hK').2 hCK', Finset.disjoint_right.mp (hdisj hK hK' hne.symm) hCK'⟩
      rw [hDK, Finset.sum_congr rfl fun C _ ↦
        Finset.sum_biUnion (hdisj.subset (by exact_mod_cast Finset.erase_subset K _)),
        Finset.sum_comm]
      simp only [id_eq]
      refine Finset.sum_eq_zero fun K' hK' ↦ ?_
      rcases Finset.mem_erase.mp hK' with ⟨hne, hK'mem⟩
      rw [← wtBetween_eq_sum H hpart hKπ ((hne_sub K' hK'mem).2.trans hD)
        (hdisj hK hK'mem hne.symm)]
      exact hno_edge K hK K' hK'mem hne.symm
    omega
  exact ⟨hne_sub, hdisj, hbi, hno_edge, hconn, hcut_eq⟩

end ClusterComps

end GridAbsorb

end Papers.arxiv_2407_07051.ExcludedGrid
