module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Daniel Neuen, "Counting
   Small Induced Subgraphs: Hardness via Fourier Analysis", arXiv:2407.07051,
   https://arxiv.org/abs/2407.07051. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07051.ExcludedGrid.GridDegeneracy
public import Papers.arxiv_2407_07051.ExcludedGrid.GridSparsifier
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Excluded Grid Theorem Helper: `GridCluster`

Internal graph-minor stage supporting the Excluded Grid Theorem for `Papers.arxiv_2407_07051`
under standard Lean axioms.
-/

open scoped Finset

namespace Papers.arxiv_2407_07051.ExcludedGrid

open SimpleGraph

public section Cluster

variable {V : Type*}

/-! ### Edge-between, internal cut edges, and cut algebra -/

/-- The finite set of edges of `H` having one endpoint in `A` and the other endpoint in `B`. -/
@[expose] def edgeBetween [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (A B : Finset V) : Finset (Sym2 V) :=
  H.edgeFinset.filter fun e ↦
    Sym2.lift
      ⟨fun u v ↦
          (decide (u ∈ A) && decide (v ∈ B)) || (decide (u ∈ B) && decide (v ∈ A)),
        fun u v ↦ by
          dsimp only
          rw [Bool.or_comm, Bool.and_comm (decide (u ∈ B)), Bool.and_comm (decide (u ∈ A))]⟩
      e = true

@[simp]
theorem mem_edgeBetween [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {A B : Finset V} {u v : V} :
    s(u, v) ∈ edgeBetween H A B ↔
      H.Adj u v ∧ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) := by
  simp [edgeBetween]

theorem edgeBetween_comm [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (A B : Finset V) :
    edgeBetween H A B = edgeBetween H B A := by
  ext e
  rcases e with ⟨u, v⟩
  simp only [mem_edgeBetween]
  tauto

theorem edgeBetween_empty_left [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (B : Finset V) :
    edgeBetween H ∅ B = ∅ := by
  ext e; rcases e with ⟨u, v⟩; simp

theorem edgeBetween_empty_right [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (A : Finset V) :
    edgeBetween H A ∅ = ∅ := by
  ext e; rcases e with ⟨u, v⟩; simp

theorem edgeBetween_compl_eq_edgeCut [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (A : Finset V) :
    edgeBetween H A Aᶜ = edgeCut H A := by
  ext e
  rcases e with ⟨u, v⟩
  simp only [mem_edgeBetween, mem_edgeCut, Finset.mem_compl]
  tauto

theorem edgeBetween_mono [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {A₁ A₂ B₁ B₂ : Finset V} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    edgeBetween H A₁ B₁ ⊆ edgeBetween H A₂ B₂ := by
  intro e he
  rcases e with ⟨u, v⟩
  rw [mem_edgeBetween] at he ⊢
  refine ⟨he.1, ?_⟩
  rcases he.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact Or.inl ⟨hA hu, hB hv⟩
  · exact Or.inr ⟨hB hu, hA hv⟩

theorem edgeBetween_union_left [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (A₁ A₂ B : Finset V) :
    edgeBetween H (A₁ ∪ A₂) B = edgeBetween H A₁ B ∪ edgeBetween H A₂ B := by
  ext e
  rcases e with ⟨u, v⟩
  simp only [mem_edgeBetween, Finset.mem_union]
  tauto

theorem disjoint_edgeBetween_of_disjoint_left [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {A₁ A₂ B : Finset V}
    (h12 : Disjoint A₁ A₂) (h1B : Disjoint A₁ B) (h2B : Disjoint A₂ B) :
    Disjoint (edgeBetween H A₁ B) (edgeBetween H A₂ B) := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  rcases e with ⟨u, v⟩
  rw [mem_edgeBetween] at he₁ he₂
  rcases he₁.2 with ⟨hu₁, hvB⟩ | ⟨huB, hv₁⟩
  · rcases he₂.2 with ⟨hu₂, -⟩ | ⟨huB, -⟩
    · exact Finset.disjoint_left.mp h12 hu₁ hu₂
    · exact Finset.disjoint_left.mp h1B hu₁ huB
  · rcases he₂.2 with ⟨hu₂, -⟩ | ⟨-, hv₂⟩
    · exact Finset.disjoint_left.mp h2B hu₂ huB
    · exact Finset.disjoint_left.mp h12 hv₁ hv₂

theorem card_edgeBetween_sdiff_add [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {A C : Finset V} (hAC : A ⊆ C) :
    #(edgeBetween H A Cᶜ) + #(edgeBetween H (C \ A) Cᶜ) = #(edgeCut H C) := by
  have hunion : A ∪ (C \ A) = C := Finset.union_sdiff_of_subset hAC
  have hdisj1 : Disjoint A (C \ A) := disjoint_sdiff_self_right
  have hdisj2 : Disjoint A Cᶜ := Finset.disjoint_left.mpr fun x hx hxc ↦
    Finset.mem_compl.mp hxc (hAC hx)
  have hdisj3 : Disjoint (C \ A) Cᶜ := Finset.disjoint_left.mpr fun x hx hxc ↦
    Finset.mem_compl.mp hxc (Finset.mem_sdiff.mp hx).1
  have hsplit : edgeCut H C = edgeBetween H A Cᶜ ∪ edgeBetween H (C \ A) Cᶜ := by
    rw [← edgeBetween_compl_eq_edgeCut, ← edgeBetween_union_left, hunion]
  rw [hsplit, Finset.card_union_of_disjoint
    (disjoint_edgeBetween_of_disjoint_left hdisj1 hdisj2 hdisj3)]

theorem card_edgeCut_eq_add_of_subset [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {A C : Finset V} (hAC : A ⊆ C) :
    #(edgeCut H A) = #(edgeBetween H A Cᶜ) + #(edgeBetween H A (C \ A)) := by
  have hcompl : Aᶜ = Cᶜ ∪ (C \ A) := by
    ext x
    simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]
    by_cases hxC : x ∈ C <;> tauto
  have hdisj : Disjoint (edgeBetween H A Cᶜ) (edgeBetween H A (C \ A)) := by
    rw [edgeBetween_comm H A Cᶜ, edgeBetween_comm H A (C \ A)]
    refine disjoint_edgeBetween_of_disjoint_left ?_ ?_ ?_
    · exact Finset.disjoint_left.mpr fun x hxc hxs ↦
        Finset.mem_compl.mp hxc (Finset.mem_sdiff.mp hxs).1
    · exact Finset.disjoint_left.mpr fun x hxc hxA ↦
        Finset.mem_compl.mp hxc (hAC hxA)
    · exact disjoint_sdiff_self_left
  rw [← edgeBetween_compl_eq_edgeCut, hcompl, edgeBetween_comm H A (Cᶜ ∪ (C \ A)),
    edgeBetween_union_left, edgeBetween_comm H Cᶜ A, edgeBetween_comm H (C \ A) A,
    Finset.card_union_of_disjoint hdisj]

theorem edgeCut_nonempty_of_connected [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hconn : H.Connected) {A : Finset V}
    (hne : A.Nonempty) (hproper : A ≠ Finset.univ) :
    (edgeCut H A).Nonempty := by
  obtain ⟨u, huA⟩ := hne
  have hex : ∃ v : V, v ∉ A := by
    by_contra hall
    push Not at hall
    exact hproper (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨v, hvA⟩ := hex
  obtain ⟨p⟩ := hconn u v
  obtain ⟨e, -, he_cut⟩ := exists_mem_edges_mem_edgeCut huA hvA p
  exact ⟨e, he_cut⟩

/-- The finite set of edges of `H` crossing between two distinct clusters of `S`. -/
@[expose] def internalCutEdges [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (S : Finset (Finset V)) : Finset (Sym2 V) :=
  H.edgeFinset.filter fun e ↦
    ∃ C ∈ S, e ∈ edgeBetween H C (S.biUnion id \ C)

theorem mem_internalCutEdges_iff [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {S : Finset (Finset V)} (hdisj : (S : Set (Finset V)).PairwiseDisjoint id)
    {u v : V} :
    s(u, v) ∈ internalCutEdges H S ↔
      H.Adj u v ∧
        ∃ C₁ ∈ S, ∃ C₂ ∈ S, C₁ ≠ C₂ ∧ u ∈ C₁ ∧ v ∈ C₂ := by
  constructor
  · intro h
    simp only [internalCutEdges, Finset.mem_filter, mem_edgeFinset, mem_edgeBetween,
      Finset.mem_sdiff, Finset.mem_biUnion, id_eq] at h
    obtain ⟨hadj, C, hCS, -,
      ⟨huC, ⟨C', hC'S, hvC'⟩, hvC⟩ | ⟨⟨⟨C', hC'S, huC'⟩, huC⟩, hvC⟩⟩ := h
    · exact ⟨hadj, C, hCS, C', hC'S, fun heq ↦ hvC (heq ▸ hvC'), huC, hvC'⟩
    · exact ⟨hadj, C', hC'S, C, hCS, fun heq ↦ huC (heq ▸ huC'), huC', hvC⟩
  · rintro ⟨hadj, C₁, hC₁S, C₂, hC₂S, hne, huC₁, hvC₂⟩
    simp only [internalCutEdges, Finset.mem_filter, mem_edgeFinset]
    refine ⟨hadj, C₁, hC₁S, mem_edgeBetween.mpr ⟨hadj, Or.inl ⟨huC₁,
      Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨C₂, hC₂S, hvC₂⟩, fun hvC₁ ↦
        Finset.disjoint_left.mp (hdisj hC₁S hC₂S hne) hvC₁ hvC₂⟩⟩⟩⟩

theorem internalCutEdges_singleton [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (C : Finset V) :
    internalCutEdges H {C} = ∅ := by
  ext e
  rcases e with ⟨u, v⟩
  rw [mem_internalCutEdges_iff (by simp)]
  simp

/-- Handshaking identity for any pairwise disjoint cluster family `S`:
the sum of cluster boundaries equals twice the internal cross-cluster edges plus the outer boundary
of `S.biUnion id`. -/
theorem sum_card_edgeCut_eq [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {S : Finset (Finset V)} (hdisj : (S : Set (Finset V)).PairwiseDisjoint id) :
    ∑ C ∈ S, #(edgeCut H C) =
      2 * #(internalCutEdges H S) + #(edgeCut H (S.biUnion id)) := by
  let U : Finset V := S.biUnion id
  have hsplit : ∀ C ∈ S,
      #(edgeCut H C) = #(edgeBetween H C Uᶜ) + #(edgeBetween H C (U \ C)) := fun C hCS ↦
    card_edgeCut_eq_add_of_subset H (Finset.subset_biUnion_of_mem id hCS)
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, add_comm (2 * #(internalCutEdges H S))]
  congr 1
  · have hsum_out :
        ∑ C ∈ S, #(edgeBetween H C Uᶜ) =
          ∑ e ∈ edgeCut H U, #(S.filter fun C ↦ e ∈ edgeBetween H C Uᶜ) := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun C hCS ↦ ?_
      rw [← Finset.sum_filter]
      have hsub : edgeBetween H C Uᶜ ⊆ edgeCut H U := by
        intro e he
        rcases e with ⟨u, v⟩
        rw [mem_edgeBetween] at he
        rw [mem_edgeCut]
        have hCU : C ⊆ U := Finset.subset_biUnion_of_mem id hCS
        rcases he.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact ⟨he.1, Or.inl ⟨hCU hu, Finset.mem_compl.mp hv⟩⟩
        · exact ⟨he.1, Or.inr ⟨hCU hv, Finset.mem_compl.mp hu⟩⟩
      have hfilt : (edgeCut H U).filter (fun e ↦ e ∈ edgeBetween H C Uᶜ) =
          edgeBetween H C Uᶜ := by
        ext e; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h ↦ hsub h
      rw [hfilt]
    rw [hsum_out]
    have hcard1 : ∀ e ∈ edgeCut H U, #(S.filter fun C ↦ e ∈ edgeBetween H C Uᶜ) = 1 := by
      intro e he
      rcases e with ⟨u, v⟩
      rw [mem_edgeCut] at he
      rcases he.2 with ⟨huU, hvU⟩ | ⟨hvU, huU⟩
      · rcases Finset.mem_biUnion.mp huU with ⟨C₀, hC₀S, huC₀⟩
        have hfilt : (S.filter fun C ↦ s(u, v) ∈ edgeBetween H C Uᶜ) = {C₀} := by
          ext C
          simp only [Finset.mem_filter, mem_edgeBetween, Finset.mem_compl, Finset.mem_singleton]
          constructor
          · rintro ⟨hCS, -, ⟨huC, -⟩ | ⟨huU', -⟩⟩
            · by_contra hne
              exact Finset.disjoint_left.mp (hdisj hCS hC₀S hne) huC huC₀
            · exact (huU' huU).elim
          · rintro rfl; exact ⟨hC₀S, he.1, Or.inl ⟨huC₀, hvU⟩⟩
        rw [hfilt, Finset.card_singleton]
      · rcases Finset.mem_biUnion.mp hvU with ⟨C₀, hC₀S, hvC₀⟩
        have hfilt : (S.filter fun C ↦ s(u, v) ∈ edgeBetween H C Uᶜ) = {C₀} := by
          ext C
          simp only [Finset.mem_filter, mem_edgeBetween, Finset.mem_compl, Finset.mem_singleton]
          constructor
          · rintro ⟨hCS, -, ⟨-, hvU'⟩ | ⟨-, hvC⟩⟩
            · exact (hvU' hvU).elim
            · by_contra hne
              exact Finset.disjoint_left.mp (hdisj hCS hC₀S hne) hvC hvC₀
          · rintro rfl; exact ⟨hC₀S, he.1, Or.inr ⟨huU, hvC₀⟩⟩
        rw [hfilt, Finset.card_singleton]
    rw [Finset.sum_congr rfl hcard1, Finset.sum_const, smul_eq_mul, mul_one]
  · have hsum_in :
        ∑ C ∈ S, #(edgeBetween H C (U \ C)) =
          ∑ e ∈ internalCutEdges H S, #(S.filter fun C ↦ e ∈ edgeBetween H C (U \ C)) := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun C hCS ↦ ?_
      rw [← Finset.sum_filter]
      have hsub : edgeBetween H C (U \ C) ⊆ internalCutEdges H S := by
        intro e he
        rcases e with ⟨u, v⟩
        rw [mem_edgeBetween] at he
        simp only [internalCutEdges, Finset.mem_filter, mem_edgeFinset]
        exact ⟨he.1, C, hCS, mem_edgeBetween.mpr he⟩
      have hfilt : (internalCutEdges H S).filter (fun e ↦ e ∈ edgeBetween H C (U \ C)) =
          edgeBetween H C (U \ C) := by
        ext e; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h ↦ hsub h
      rw [hfilt]
    rw [hsum_in]
    have hcard2 : ∀ e ∈ internalCutEdges H S,
        #(S.filter fun C ↦ e ∈ edgeBetween H C (U \ C)) = 2 := by
      intro e he
      rcases e with ⟨u, v⟩
      rw [mem_internalCutEdges_iff hdisj] at he
      obtain ⟨hadj, C₁, hC₁S, C₂, hC₂S, hne, huC₁, hvC₂⟩ := he
      have hfilt : (S.filter fun C ↦ s(u, v) ∈ edgeBetween H C (U \ C)) = {C₁, C₂} := by
        ext C
        simp only [Finset.mem_filter, mem_edgeBetween, Finset.mem_sdiff, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hCS, -, ⟨huC, -⟩ | ⟨-, hvC⟩⟩
          · left
            by_contra h1
            exact Finset.disjoint_left.mp (hdisj hCS hC₁S h1) huC huC₁
          · right
            by_contra h2
            exact Finset.disjoint_left.mp (hdisj hCS hC₂S h2) hvC hvC₂
        · rintro (rfl | rfl)
          · refine ⟨hC₁S, hadj, Or.inl ⟨huC₁,
              Finset.mem_biUnion.mpr ⟨C₂, hC₂S, hvC₂⟩,
              fun hvC₁ ↦ Finset.disjoint_left.mp (hdisj hC₁S hC₂S hne) hvC₁ hvC₂⟩⟩
          · refine ⟨hC₂S, hadj, Or.inr ⟨⟨Finset.mem_biUnion.mpr ⟨C₁, hC₁S, huC₁⟩,
              fun huC₂ ↦
                Finset.disjoint_left.mp (hdisj hC₁S hC₂S hne) huC₁ huC₂⟩, hvC₂⟩⟩
      rw [hfilt, Finset.card_pair hne]
    rw [Finset.sum_congr rfl hcard2, Finset.sum_const, smul_eq_mul, mul_comm]

/-- A partition `π` of `Finset.univ` into nonempty pairwise disjoint vertex clusters. -/
@[expose] def IsClusterPartition [Fintype V] [DecidableEq V] (π : Finset (Finset V)) : Prop :=
  (∀ C ∈ π, C.Nonempty) ∧
    (π : Set (Finset V)).PairwiseDisjoint id ∧ π.biUnion id = Finset.univ

/-- Replacing a subfamily `S ⊆ π` with a finer partition `P` of `S.biUnion id` preserves
`IsClusterPartition` and shifts `#(internalCutEdges H π)` by
`#(internalCutEdges H P) - #(internalCutEdges H S)`. -/
theorem replace_clusterPartition [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {π S P : Finset (Finset V)}
    (hπ : IsClusterPartition π) (hS : S ⊆ π)
    (hPne : ∀ D ∈ P, D.Nonempty) (hPdisj : (P : Set (Finset V)).PairwiseDisjoint id)
    (hPun : P.biUnion id = S.biUnion id) :
    IsClusterPartition ((π \ S) ∪ P) ∧
      #(internalCutEdges H ((π \ S) ∪ P)) + #(internalCutEdges H S) =
        #(internalCutEdges H π) + #(internalCutEdges H P) := by
  have hdisj_rest_P : Disjoint (π \ S) P := by
    rw [Finset.disjoint_left]
    intro C hC hCP
    obtain ⟨v, hvC⟩ := hPne C hCP
    have hvS : v ∈ S.biUnion id := hPun ▸ Finset.mem_biUnion.mpr ⟨C, hCP, hvC⟩
    rcases Finset.mem_biUnion.mp hvS with ⟨C', hC'S, hvC'⟩
    have hCπ : C ∈ π := (Finset.mem_sdiff.mp hC).1
    have hCnotS : C ∉ S := (Finset.mem_sdiff.mp hC).2
    have hne : C ≠ C' := fun heq ↦ hCnotS (heq ▸ hC'S)
    exact Finset.disjoint_left.mp (hπ.2.1 hCπ (hS hC'S) hne) hvC hvC'
  have hdisj_new : (((π \ S) ∪ P : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id := by
    intro A hA B hB hne
    simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_sdiff] at hA hB
    rcases hA with ⟨hAπ, hAnS⟩ | hAP <;> rcases hB with ⟨hBπ, hBnS⟩ | hBP
    · exact hπ.2.1 hAπ hBπ hne
    · refine Finset.disjoint_left.mpr fun v hvA hvB ↦ ?_
      have hvS : v ∈ S.biUnion id := hPun ▸ Finset.mem_biUnion.mpr ⟨B, hBP, hvB⟩
      rcases Finset.mem_biUnion.mp hvS with ⟨C', hC'S, hvC'⟩
      exact Finset.disjoint_left.mp (hπ.2.1 hAπ (hS hC'S) (fun h ↦ hAnS (h ▸ hC'S))) hvA hvC'
    · refine Finset.disjoint_left.mpr fun v hvA hvB ↦ ?_
      have hvS : v ∈ S.biUnion id := hPun ▸ Finset.mem_biUnion.mpr ⟨A, hAP, hvA⟩
      rcases Finset.mem_biUnion.mp hvS with ⟨C', hC'S, hvC'⟩
      exact Finset.disjoint_left.mp (hπ.2.1 hBπ (hS hC'S) (fun h ↦ hBnS (h ▸ hC'S))) hvB hvC'
    · exact hPdisj hAP hBP hne
  have hunion_new : ((π \ S) ∪ P).biUnion id = Finset.univ := by
    rw [Finset.union_biUnion, hPun, ← Finset.union_biUnion,
      Finset.sdiff_union_of_subset hS, hπ.2.2]
  have hpart : IsClusterPartition ((π \ S) ∪ P) := by
    refine ⟨?_, hdisj_new, hunion_new⟩
    intro C hC
    rcases Finset.mem_union.mp hC with hC1 | hC2
    · exact hπ.1 C (Finset.mem_sdiff.mp hC1).1
    · exact hPne C hC2
  refine ⟨hpart, ?_⟩
  have h1 := sum_card_edgeCut_eq H hπ.2.1
  have h2 := sum_card_edgeCut_eq H hdisj_new
  have h3 := sum_card_edgeCut_eq H (hπ.2.1.subset (by exact_mod_cast hS))
  have h4 := sum_card_edgeCut_eq H hPdisj
  have hcut_univ : edgeCut H (Finset.univ : Finset V) = ∅ := by
    ext e; rcases e with ⟨u, v⟩; simp [mem_edgeCut]
  rw [hπ.2.2, hcut_univ, Finset.card_empty, add_zero] at h1
  rw [hunion_new, hcut_univ, Finset.card_empty, add_zero] at h2
  rw [hPun] at h4
  have hsum_split1 : ∑ C ∈ π, #(edgeCut H C) =
      ∑ C ∈ π \ S, #(edgeCut H C) + ∑ C ∈ S, #(edgeCut H C) := by
    rw [← Finset.sum_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset hS]
  have hsum_split2 : ∑ C ∈ (π \ S) ∪ P, #(edgeCut H C) =
      ∑ C ∈ π \ S, #(edgeCut H C) + ∑ C ∈ P, #(edgeCut H C) :=
    Finset.sum_union hdisj_rest_P
  omega

/-- For any pairwise disjoint `S` and `C ∈ S`, every edge in `edgeCut H C` either lies in
`edgeCut H (S.biUnion id)` or in `internalCutEdges H S`. -/
theorem card_edgeCut_le_add_internalCutEdges [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {S : Finset (Finset V)}
    (hdisj : (S : Set (Finset V)).PairwiseDisjoint id) {C : Finset V} (hCS : C ∈ S) :
    #(edgeCut H C) ≤ #(edgeCut H (S.biUnion id)) + #(internalCutEdges H S) := by
  have hsub : edgeCut H C ⊆ edgeCut H (S.biUnion id) ∪ internalCutEdges H S := by
    intro e he
    rcases e with ⟨u, v⟩
    rw [mem_edgeCut] at he
    rw [Finset.mem_union]
    have hCU : C ⊆ S.biUnion id := Finset.subset_biUnion_of_mem id hCS
    rcases he.2 with ⟨huC, hvC⟩ | ⟨hvC, huC⟩
    · by_cases hvU : v ∈ S.biUnion id
      · right
        rcases Finset.mem_biUnion.mp hvU with ⟨C', hC'S, hvC'⟩
        rw [mem_internalCutEdges_iff hdisj]
        exact ⟨he.1, C, hCS, C', hC'S, fun h ↦ hvC (h ▸ hvC'), huC, hvC'⟩
      · left; exact mem_edgeCut.mpr ⟨he.1, Or.inl ⟨hCU huC, hvU⟩⟩
    · by_cases huU : u ∈ S.biUnion id
      · right
        rcases Finset.mem_biUnion.mp huU with ⟨C', hC'S, huC'⟩
        rw [mem_internalCutEdges_iff hdisj]
        exact ⟨he.1, C', hC'S, C, hCS, fun h ↦ huC (h ▸ huC'), huC', hvC⟩
      · left; exact mem_edgeCut.mpr ⟨he.1, Or.inr ⟨hCU hvC, huU⟩⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-! ### Edge-well-linkedness and CKS decomposition -/

/-- A vertex cluster `C` is `α`-edge-well-linked in `H` if every bipartition `(A, C \ A)` of `C`
has at least `α * min(bdy(A, C), bdy(C \ A, C))` crossing edges inside `C`. -/
@[expose] def IsEdgeWellLinked [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (C : Finset V) (α : ℝ) : Prop :=
  ∀ A : Finset V, A ⊆ C →
    α * ((min #(edgeBetween H A Cᶜ) #(edgeBetween H (C \ A) Cᶜ) : ℕ) : ℝ) ≤
      (#(edgeBetween H A (C \ A)) : ℝ)

theorem isEdgeWellLinked_singleton [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (v : V) (α : ℝ) :
    IsEdgeWellLinked H {v} α := by
  intro A hA
  rcases Finset.subset_singleton_iff.mp hA with rfl | rfl
  · rw [edgeBetween_empty_left, edgeBetween_empty_left]; simp
  · rw [Finset.sdiff_self, edgeBetween_empty_left, edgeBetween_empty_right]; simp

/-- Every nonempty proper `α`-edge-well-linked cluster (`0 < α`) in a connected graph induces a
connected subgraph. -/
theorem connected_induce_of_isEdgeWellLinked [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hconn : H.Connected) {C : Finset V} {α : ℝ} (hα : 0 < α)
    (hne : C.Nonempty) (hproper : C ≠ Finset.univ) (hwl : IsEdgeWellLinked H C α) :
    (H.induce (C : Set V)).Connected := by
  classical
  obtain ⟨u₀, hu₀C⟩ := hne
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨u₀, hu₀C⟩, ?_⟩
  let A : Finset V := C.filter fun v ↦
    if hv : v ∈ C then (H.induce (C : Set V)).Reachable ⟨u₀, hu₀C⟩ ⟨v, hv⟩ else False
  have hAC : A ⊆ C := Finset.filter_subset _ _
  have hu₀A : u₀ ∈ A := by
    simp only [A, Finset.mem_filter, hu₀C, true_and, ↓reduceDIte]
    exact Reachable.refl _
  have hno_cross : edgeBetween H A (C \ A) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    rcases e with ⟨u, v⟩
    rw [mem_edgeBetween] at he
    have hstep (a b : V) (hadj : H.Adj a b) (haA : a ∈ A) (hbCA : b ∈ C \ A) : False := by
      have haC : a ∈ C := hAC haA
      have hbC : b ∈ C := (Finset.mem_sdiff.mp hbCA).1
      have hbnA : b ∉ A := (Finset.mem_sdiff.mp hbCA).2
      have hreach_a : (H.induce (C : Set V)).Reachable ⟨u₀, hu₀C⟩ ⟨a, haC⟩ := by
        simpa only [A, Finset.mem_filter, haC, true_and, ↓reduceDIte] using haA
      have hreach_b : (H.induce (C : Set V)).Reachable ⟨u₀, hu₀C⟩ ⟨b, hbC⟩ :=
        hreach_a.trans (Adj.reachable
          (show (H.induce (C : Set V)).Adj ⟨a, haC⟩ ⟨b, hbC⟩ from hadj))
      exact hbnA (by simp only [A, Finset.mem_filter, hbC, true_and, ↓reduceDIte]; exact hreach_b)
    rcases he.2 with ⟨huA, hvCA⟩ | ⟨huCA, hvA⟩
    · exact hstep u v he.1 huA hvCA
    · exact hstep v u he.1.symm hvA huCA
  have hCA_empty : C \ A = ∅ := by
    by_contra hneCA
    have hCApos : (C \ A).Nonempty := Finset.nonempty_iff_ne_empty.mpr hneCA
    have hA_ne_univ : A ≠ Finset.univ := fun h ↦
      hproper (Finset.eq_univ_iff_forall.mpr fun x ↦ hAC (h ▸ Finset.mem_univ x))
    have hCA_ne_univ : C \ A ≠ Finset.univ := fun h ↦
      hproper (Finset.eq_univ_iff_forall.mpr fun x ↦
        Finset.sdiff_subset (h ▸ Finset.mem_univ x))
    have h1 := card_edgeCut_eq_add_of_subset H hAC
    have hcutA_pos : 0 < #(edgeCut H A) :=
      Finset.card_pos.mpr (edgeCut_nonempty_of_connected hconn ⟨u₀, hu₀A⟩ hA_ne_univ)
    rw [hno_cross, Finset.card_empty, add_zero] at h1
    have h2 := card_edgeCut_eq_add_of_subset H (show C \ A ⊆ C from Finset.sdiff_subset)
    have hcutCA_pos : 0 < #(edgeCut H (C \ A)) :=
      Finset.card_pos.mpr (edgeCut_nonempty_of_connected hconn hCApos hCA_ne_univ)
    have hsdiff_eq : C \ (C \ A) = A := Finset.sdiff_sdiff_eq_self hAC
    rw [hsdiff_eq, edgeBetween_comm H (C \ A) A, hno_cross, Finset.card_empty, add_zero] at h2
    have hmin_pos : 0 < min #(edgeBetween H A Cᶜ) #(edgeBetween H (C \ A) Cᶜ) := by omega
    have hbound := hwl A hAC
    rw [hno_cross, Finset.card_empty, Nat.cast_zero] at hbound
    have hmin_real :
        (0 : ℝ) < ((min #(edgeBetween H A Cᶜ) #(edgeBetween H (C \ A) Cᶜ) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr hmin_pos
    have hprod_pos :
        0 < α * ((min #(edgeBetween H A Cᶜ) #(edgeBetween H (C \ A) Cᶜ) : ℕ) : ℝ) :=
      mul_pos hα hmin_real
    linarith
  intro ⟨v, hvC⟩
  have hvA : v ∈ A := by
    by_contra hvnA
    have : v ∈ C \ A := Finset.mem_sdiff.mpr ⟨hvC, hvnA⟩
    rw [hCA_empty] at this
    exact Finset.notMem_empty v this
  have hmem := (Finset.mem_filter.mp hvA).2
  split_ifs at hmem
  exact hmem

/-- Elementary logarithmic step inequality for the CKS potential `g(x) = x * log x / (M * L_B)`. -/
private lemma cks_log_step {a b e M Bmax : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hM : 2 ≤ M)
    (hBmax : 2 ≤ Bmax) (hs : a + b ≤ Bmax)
    (he : (e : ℝ) < (1 / (6 * (M : ℝ) * Real.log (2 * (Bmax : ℝ)))) * (a : ℝ)) :
    ((a + e : ℕ) : ℝ) * Real.log ((a + e : ℕ) : ℝ) /
        ((M : ℝ) * Real.log (2 * (Bmax : ℝ))) +
      ((b + e : ℕ) : ℝ) * Real.log ((b + e : ℕ) : ℝ) /
        ((M : ℝ) * Real.log (2 * (Bmax : ℝ))) +
      (e : ℝ) ≤
      ((a + b : ℕ) : ℝ) * Real.log ((a + b : ℕ) : ℝ) /
        ((M : ℝ) * Real.log (2 * (Bmax : ℝ))) := by
  let L : ℝ := Real.log (2 * (Bmax : ℝ))
  have hB4 : (4 : ℝ) ≤ 2 * (Bmax : ℝ) := by
    have : (2 : ℝ) ≤ Bmax := by exact_mod_cast hBmax
    linarith
  have hL_ge_1 : (1 : ℝ) ≤ L := by
    have hlog12 : Real.log (1 / 2 : ℝ) ≤ -1 / 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
      linarith
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have hinv : Real.log (2 : ℝ) = -Real.log (1 / 2 : ℝ) := by
        rw [← Real.log_inv]; norm_num
      linarith
    have h1 : (1 : ℝ) ≤ Real.log 4 := by
      have h4eq : Real.log (4 : ℝ) = (2 : ℕ) * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num at h4eq
      linarith
    have h2 : Real.log 4 ≤ L := Real.log_le_log (by positivity) hB4
    linarith
  have hL_pos : 0 < L := by linarith
  have hM_pos : (0 : ℝ) < M := by positivity
  have hML_pos : 0 < (M : ℝ) * L := mul_pos hM_pos hL_pos
  have ha_pos : (0 : ℝ) < a := by positivity
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hab_r : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hs_r : (a : ℝ) + b ≤ Bmax := by exact_mod_cast hs
  have he_nn : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have he_le_a4 : (e : ℝ) ≤ (a : ℝ) / 4 := by
    have h6ML : (12 : ℝ) ≤ 6 * (M : ℝ) * L := by
      have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
      nlinarith
    have hinv : 1 / (6 * (M : ℝ) * L) ≤ 1 / 4 := by
      rw [one_div_le_one_div (by positivity) (by positivity)]
      linarith
    have := mul_le_mul_of_nonneg_right hinv ha_pos.le
    linarith
  have hae_pos : (0 : ℝ) < a + e := by linarith
  have hbe_pos : (0 : ℝ) < b + e := by linarith
  have hab_pos : (0 : ℝ) < a + b := by linarith
  have hlog85 : (1 / 3 : ℝ) ≤ Real.log (8 / 5 : ℝ) := by
    have hlog58 : Real.log (5 / 8 : ℝ) ≤ -3 / 8 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 8)
      linarith
    have hinv : Real.log (8 / 5 : ℝ) = -Real.log (5 / 8 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    linarith
  have hterm1 : (1 / 3 : ℝ) * a ≤ (a : ℝ) * Real.log (((a : ℝ) + b) / (a + e)) := by
    have hfrac : (8 / 5 : ℝ) ≤ ((a : ℝ) + b) / (a + e) := by
      rw [le_div_iff₀ hae_pos]
      linarith
    have hlog : (1 / 3 : ℝ) ≤ Real.log (((a : ℝ) + b) / (a + e)) :=
      hlog85.trans (Real.log_le_log (by positivity) hfrac)
    linarith [mul_le_mul_of_nonneg_left hlog ha_pos.le]
  have hterm2 : (0 : ℝ) ≤ (b : ℝ) * Real.log (((a : ℝ) + b) / (b + e)) := by
    have hfrac : (1 : ℝ) ≤ ((a : ℝ) + b) / (b + e) := by
      rw [one_le_div hbe_pos]; linarith
    exact mul_nonneg hb_pos.le (Real.log_nonneg hfrac)
  have hlog_ae : Real.log ((a : ℝ) + e) ≤ L :=
    Real.log_le_log hae_pos (by linarith)
  have hlog_be : Real.log ((b : ℝ) + e) ≤ L :=
    Real.log_le_log hbe_pos (by linarith)
  have heML : ((M : ℝ) + 2) * L * e ≤ (1 / 3 : ℝ) * a := by
    have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
    have h1 : (e : ℝ) * (6 * (M : ℝ) * L) < a := by
      have := mul_lt_mul_of_pos_right he (by positivity : 0 < 6 * (M : ℝ) * L)
      have hcancel :
          1 / (6 * (M : ℝ) * L) * (a : ℝ) * (6 * (M : ℝ) * L) = (a : ℝ) := by
        field_simp [hML_pos.ne']
      linarith
    have h2 : 3 * (((M : ℝ) + 2) * L) ≤ 6 * (M : ℝ) * L := by nlinarith
    nlinarith
  have hnum :
      ((a : ℝ) + e) * Real.log ((a : ℝ) + e) + ((b : ℝ) + e) * Real.log ((b : ℝ) + e) +
        ((M : ℝ) * L) * e ≤ ((a : ℝ) + b) * Real.log ((a : ℝ) + b) := by
    have hdiv1 : Real.log (((a : ℝ) + b) / (a + e)) =
        Real.log ((a : ℝ) + b) - Real.log ((a : ℝ) + e) :=
      Real.log_div hab_pos.ne' hae_pos.ne'
    have hdiv2 : Real.log (((a : ℝ) + b) / (b + e)) =
        Real.log ((a : ℝ) + b) - Real.log ((b : ℝ) + e) :=
      Real.log_div hab_pos.ne' hbe_pos.ne'
    rw [hdiv1] at hterm1
    rw [hdiv2] at hterm2
    nlinarith
  have hcast_ae : ((a + e : ℕ) : ℝ) = (a : ℝ) + e := by push_cast; rfl
  have hcast_be : ((b + e : ℕ) : ℝ) = (b : ℝ) + e := by push_cast; rfl
  have hcast_ab : ((a + b : ℕ) : ℝ) = (a : ℝ) + b := by push_cast; rfl
  rw [hcast_ae, hcast_be, hcast_ab]
  have hdiv := div_le_div_of_nonneg_right hnum hML_pos.le
  have hlhs :
      (((a : ℝ) + e) * Real.log ((a : ℝ) + e) + ((b : ℝ) + e) * Real.log ((b : ℝ) + e) +
        (M : ℝ) * L * e) / ((M : ℝ) * L) =
      ((a : ℝ) + e) * Real.log ((a : ℝ) + e) / ((M : ℝ) * L) +
      ((b : ℝ) + e) * Real.log ((b : ℝ) + e) / ((M : ℝ) * L) + e := by
    field_simp [hML_pos.ne']
  linarith

/-- **CKS Edge-Well-Linked Decomposition**: any nonempty cluster `C` with `#(edgeCut H C) ≤ B_max`
(`2 ≤ M`, `2 ≤ B_max`) can be partitioned into `α₀`-edge-well-linked nonempty clusters
(`α₀ = 1 / (6 * M * log (2 * B_max))`) such that every piece `D ∈ P` satisfies
`#(edgeCut H D) ≤ #(edgeCut H C)` and `M * #(internalCutEdges H P) ≤ #(edgeCut H C)`. -/
theorem exists_cks_decomposition [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {M Bmax : ℕ} (hM : 2 ≤ M) (hBmax : 2 ≤ Bmax)
    {C : Finset V} (hCne : C.Nonempty) (hCbd : #(edgeCut H C) ≤ Bmax) :
    let α₀ : ℝ := 1 / (6 * (M : ℝ) * Real.log (2 * (Bmax : ℝ)))
    ∃ P : Finset (Finset V),
      (∀ D ∈ P, D.Nonempty) ∧
      (P : Set (Finset V)).PairwiseDisjoint id ∧
      P.biUnion id = C ∧
      (∀ D ∈ P, IsEdgeWellLinked H D α₀) ∧
      (∀ D ∈ P, #(edgeCut H D) ≤ #(edgeCut H C)) ∧
      M * #(internalCutEdges H P) ≤ #(edgeCut H C) := by
  intro α₀
  let L : ℝ := Real.log (2 * (Bmax : ℝ))
  have hB4 : (4 : ℝ) ≤ 2 * (Bmax : ℝ) := by
    have : (2 : ℝ) ≤ Bmax := by exact_mod_cast hBmax
    linarith
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  have hM_pos : (0 : ℝ) < M := by positivity
  have hML_pos : 0 < (M : ℝ) * L := mul_pos hM_pos hL_pos
  let g (n : ℕ) : ℝ := if n = 0 then 0 else (n : ℝ) * Real.log (n : ℝ) / ((M : ℝ) * L)
  have hg_nn (n : ℕ) : 0 ≤ g n := by
    dsimp only [g]
    split_ifs with h0
    · exact le_rfl
    · have hn1 : (1 : ℝ) ≤ n := by
        have : 1 ≤ n := Nat.pos_of_ne_zero h0
        exact_mod_cast this
      exact div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg hn1)) hML_pos.le
  have hg_le (n : ℕ) (hn : n ≤ Bmax) : g n ≤ (n : ℝ) / (M : ℝ) := by
    dsimp only [g]
    split_ifs with h0
    · positivity
    · have hlog : Real.log (n : ℝ) ≤ L := by
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
        have hn_le : (n : ℝ) ≤ 2 * (Bmax : ℝ) := by
          have : (n : ℝ) ≤ Bmax := by exact_mod_cast hn
          linarith
        exact Real.log_le_log hn_pos hn_le
      have hmul := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n)
      have hdiv := div_le_div_of_nonneg_right hmul hML_pos.le
      have hrhs : (n : ℝ) * L / ((M : ℝ) * L) = (n : ℝ) / (M : ℝ) := by
        field_simp [hML_pos.ne', hL_pos.ne']
      linarith
  have hmain : ∀ (k : ℕ) (X : Finset V), #X ≤ k → X.Nonempty → #(edgeCut H X) ≤ Bmax →
      ∃ P : Finset (Finset V),
        (∀ D ∈ P, D.Nonempty) ∧
        (P : Set (Finset V)).PairwiseDisjoint id ∧
        P.biUnion id = X ∧
        (∀ D ∈ P, IsEdgeWellLinked H D α₀) ∧
        (∀ D ∈ P, #(edgeCut H D) ≤ #(edgeCut H X)) ∧
        ∑ D ∈ P, g #(edgeCut H D) + (#(internalCutEdges H P) : ℝ) ≤ g #(edgeCut H X) := by
    intro k
    induction k with
    | zero =>
      intro X hXk hXne
      have := Finset.card_pos.mpr hXne
      omega
    | succ k ih =>
      intro X hXk hXne hXbd
      by_cases hwl : IsEdgeWellLinked H X α₀
      · refine ⟨{X}, by simp [hXne], by simp, by simp, by simp [hwl], by simp, ?_⟩
        rw [internalCutEdges_singleton, Finset.card_empty, Finset.sum_singleton]
        simp
      · simp only [IsEdgeWellLinked, not_forall, not_le] at hwl
        obtain ⟨A₀, hA₀X, hbad₀⟩ := hwl
        have hsplit_pair : ∃ A : Finset V, A ⊆ X ∧
            #(edgeBetween H A Xᶜ) ≤ #(edgeBetween H (X \ A) Xᶜ) ∧
            (#(edgeBetween H A (X \ A)) : ℝ) < α₀ * (#(edgeBetween H A Xᶜ) : ℝ) := by
          rcases le_total #(edgeBetween H A₀ Xᶜ) #(edgeBetween H (X \ A₀) Xᶜ) with hle | hle
          · rw [min_eq_left hle] at hbad₀
            exact ⟨A₀, hA₀X, hle, hbad₀⟩
          · rw [min_eq_right hle] at hbad₀
            refine ⟨X \ A₀, Finset.sdiff_subset, ?_, ?_⟩
            · rw [Finset.sdiff_sdiff_eq_self hA₀X]; exact hle
            · rw [Finset.sdiff_sdiff_eq_self hA₀X, edgeBetween_comm H (X \ A₀) A₀]
              exact hbad₀
        obtain ⟨A, hAX, hab, hlt⟩ := hsplit_pair
        let B : Finset V := X \ A
        let a : ℕ := #(edgeBetween H A Xᶜ)
        let b : ℕ := #(edgeBetween H B Xᶜ)
        let e : ℕ := #(edgeBetween H A B)
        have hab' : a ≤ b := hab
        have hsum_ab : a + b = #(edgeCut H X) := card_edgeBetween_sdiff_add H hAX
        have hcutA : #(edgeCut H A) = a + e := card_edgeCut_eq_add_of_subset H hAX
        have hcutB : #(edgeCut H B) = b + e := by
          have h := card_edgeCut_eq_add_of_subset H (show B ⊆ X from Finset.sdiff_subset)
          rw [show X \ B = A from Finset.sdiff_sdiff_eq_self hAX, edgeBetween_comm H B A] at h
          exact h
        have ha_pos : 1 ≤ a := by
          by_contra ha0
          have ha_eq : a = 0 := by omega
          have h0 : (e : ℝ) < 0 := by simpa [a, ha_eq] using hlt
          linarith [Nat.cast_nonneg (α := ℝ) e]
        have hAne : A.Nonempty := by
          by_contra hAe
          rw [Finset.not_nonempty_iff_eq_empty] at hAe
          have : a = 0 := by simp [a, hAe, edgeBetween_empty_left]
          omega
        have hBne : B.Nonempty := by
          by_contra hBe
          rw [Finset.not_nonempty_iff_eq_empty] at hBe
          have : b = 0 := by simp [b, hBe, edgeBetween_empty_left]
          omega
        have hcardAB : #B + #A = #X := Finset.card_sdiff_add_card_eq_card hAX
        have hAcard : #A ≤ k := by
          have := Finset.card_pos.mpr hBne; omega
        have hBcard : #B ≤ k := by
          have := Finset.card_pos.mpr hAne; omega
        have he_lt_a : e < a := by
          have h1 : (1 : ℝ) ≤ L := by
            have hlog12 : Real.log (1 / 2 : ℝ) ≤ -1 / 2 := by
              have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
              linarith
            have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
              have hinv : Real.log (2 : ℝ) = -Real.log (1 / 2 : ℝ) := by
                rw [← Real.log_inv]; norm_num
              linarith
            have h1' : (1 : ℝ) ≤ Real.log 4 := by
              have h4eq : Real.log (4 : ℝ) = (2 : ℕ) * Real.log 2 := by
                rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
              norm_num at h4eq
              linarith
            have h2 : Real.log 4 ≤ L := Real.log_le_log (by positivity) hB4
            linarith
          have h6ML : (1 : ℝ) ≤ 6 * (M : ℝ) * L := by
            have : (2 : ℝ) ≤ M := by exact_mod_cast hM
            nlinarith
          have hαle : α₀ ≤ 1 := by
            dsimp only [α₀]
            rw [one_div_le (by positivity) (by positivity)]
            linarith
          have he_lt_r : (e : ℝ) < (a : ℝ) :=
            lt_of_lt_of_le hlt (by nlinarith [Nat.cast_nonneg (α := ℝ) a])
          exact_mod_cast he_lt_r
        have hAbd : #(edgeCut H A) ≤ #(edgeCut H X) := by omega
        have hBbd : #(edgeCut H B) ≤ #(edgeCut H X) := by omega
        obtain ⟨PA, hPAne, hPAdisj, hPAun, hPAwl, hPAbd, hPAg⟩ :=
          ih A hAcard hAne (hAbd.trans hXbd)
        obtain ⟨PB, hPBne, hPBdisj, hPBun, hPBwl, hPBbd, hPBg⟩ :=
          ih B hBcard hBne (hBbd.trans hXbd)
        have hdisjAB : Disjoint A B := disjoint_sdiff_self_right
        have hdisjPAPB : Disjoint PA PB := by
          rw [Finset.disjoint_left]
          intro D hDA hDB
          obtain ⟨v, hvD⟩ := hPAne D hDA
          have hvA : v ∈ A := hPAun ▸ Finset.mem_biUnion.mpr ⟨D, hDA, hvD⟩
          have hvB : v ∈ B := hPBun ▸ Finset.mem_biUnion.mpr ⟨D, hDB, hvD⟩
          exact Finset.disjoint_left.mp hdisjAB hvA hvB
        have hPdisj : ((PA ∪ PB : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id := by
          intro D₁ hD₁ D₂ hD₂ hne
          simp only [Finset.mem_coe, Finset.mem_union] at hD₁ hD₂
          rcases hD₁ with h1 | h1 <;> rcases hD₂ with h2 | h2
          · exact hPAdisj h1 h2 hne
          · exact Finset.disjoint_left.mpr fun v hv1 hv2 ↦
              Finset.disjoint_left.mp hdisjAB
                (hPAun ▸ Finset.mem_biUnion.mpr ⟨D₁, h1, hv1⟩)
                (hPBun ▸ Finset.mem_biUnion.mpr ⟨D₂, h2, hv2⟩)
          · exact Finset.disjoint_left.mpr fun v hv1 hv2 ↦
              Finset.disjoint_left.mp hdisjAB
                (hPAun ▸ Finset.mem_biUnion.mpr ⟨D₂, h2, hv2⟩)
                (hPBun ▸ Finset.mem_biUnion.mpr ⟨D₁, h1, hv1⟩)
          · exact hPBdisj h1 h2 hne
        have hPun : (PA ∪ PB).biUnion id = X := by
          rw [Finset.union_biUnion, hPAun, hPBun, Finset.union_sdiff_of_subset hAX]
        have hint_eq :
            #(internalCutEdges H (PA ∪ PB)) =
              #(internalCutEdges H PA) + #(internalCutEdges H PB) + e := by
          have hsP := sum_card_edgeCut_eq H hPdisj
          have hsA := sum_card_edgeCut_eq H hPAdisj
          have hsB := sum_card_edgeCut_eq H hPBdisj
          rw [Finset.sum_union hdisjPAPB, hPun] at hsP
          rw [hPAun] at hsA
          rw [hPBun] at hsB
          omega
        refine ⟨PA ∪ PB, ?_, hPdisj, hPun, ?_, ?_, ?_⟩
        · intro D hD
          rcases Finset.mem_union.mp hD with h | h
          · exact hPAne D h
          · exact hPBne D h
        · intro D hD
          rcases Finset.mem_union.mp hD with h | h
          · exact hPAwl D h
          · exact hPBwl D h
        · intro D hD
          rcases Finset.mem_union.mp hD with h | h
          · exact (hPAbd D h).trans hAbd
          · exact (hPBbd D h).trans hBbd
        · rw [Finset.sum_union hdisjPAPB, hint_eq]
          push_cast
          have hstep := cks_log_step ha_pos hab' hM hBmax (hsum_ab.le.trans hXbd) hlt
          have hgae : g #(edgeCut H A) =
              ((a + e : ℕ) : ℝ) * Real.log ((a + e : ℕ) : ℝ) / ((M : ℝ) * L) := by
            rw [hcutA]; dsimp only [g]
            split_ifs with h0
            · omega
            · rfl
          have hgbe : g #(edgeCut H B) =
              ((b + e : ℕ) : ℝ) * Real.log ((b + e : ℕ) : ℝ) / ((M : ℝ) * L) := by
            rw [hcutB]; dsimp only [g]
            split_ifs with h0
            · omega
            · rfl
          have hgab : g #(edgeCut H X) =
              ((a + b : ℕ) : ℝ) * Real.log ((a + b : ℕ) : ℝ) / ((M : ℝ) * L) := by
            rw [← hsum_ab]; dsimp only [g]
            split_ifs with h0
            · omega
            · rfl
          linarith
  obtain ⟨P, hPne, hPdisj, hPun, hPwl, hPbd, hPg⟩ := hmain #C C le_rfl hCne hCbd
  refine ⟨P, hPne, hPdisj, hPun, hPwl, hPbd, ?_⟩
  have hsum_nn : 0 ≤ ∑ D ∈ P, g #(edgeCut H D) := Finset.sum_nonneg fun D _ ↦ hg_nn _
  have hint_le : (#(internalCutEdges H P) : ℝ) ≤ (#(edgeCut H C) : ℝ) / (M : ℝ) :=
    (le_add_of_nonneg_left hsum_nn).trans (hPg.trans (hg_le _ hCbd))
  have hmul : (M : ℝ) * (#(internalCutEdges H P) : ℝ) ≤ (#(edgeCut H C) : ℝ) := by
    have := mul_le_mul_of_nonneg_left hint_le hM_pos.le
    rwa [mul_div_cancel₀ _ hM_pos.ne'] at this
  exact_mod_cast hmul

/-! ### Cluster minor graph -/

/-- The simple minor graph obtained by contracting each cluster in `S` to a single vertex. -/
@[expose] def clusterGraph [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (S : Finset (Finset V)) : SimpleGraph S where
  Adj A B := A ≠ B ∧ (edgeBetween H A.1 B.1).Nonempty
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [edgeBetween_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance instDecidableRelClusterGraphAdj [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (S : Finset (Finset V)) : DecidableRel (clusterGraph H S).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

@[simp]
theorem clusterGraph_adj [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {S : Finset (Finset V)} {A B : S} :
    (clusterGraph H S).Adj A B ↔ A ≠ B ∧ (edgeBetween H A.1 B.1).Nonempty :=
  Iff.rfl

/-- Contracting pairwise disjoint connected vertex clusters produces a minor of `H`. -/
theorem isMinor_clusterGraph [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {S : Finset (Finset V)} (hdisj : (S : Set (Finset V)).PairwiseDisjoint id)
    (hne : ∀ C ∈ S, C.Nonempty)
    (hconn : ∀ C ∈ S, (H.induce (C : Set V)).Connected) :
    IsMinor (clusterGraph H S) H := by
  refine ⟨fun C ↦ (C.1 : Set V), ⟨?_, ?_, ?_, ?_⟩⟩
  · intro C; exact Finset.coe_nonempty.mpr (hne C.1 C.2)
  · intro C; exact hconn C.1 C.2
  · intro A B hneAB
    rw [Set.disjoint_iff]
    intro v ⟨hvA, hvB⟩
    exact Finset.disjoint_left.mp (hdisj A.2 B.2 (fun h ↦ hneAB (Subtype.ext h))) hvA hvB
  · intro A B hadj
    obtain ⟨e, he⟩ := hadj.2
    rcases e with ⟨u, v⟩
    rw [mem_edgeBetween] at he
    rcases he.2 with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
    · exact ⟨u, huA, v, hvB, he.1⟩
    · exact ⟨v, hvA, u, huB, he.1.symm⟩

/-- Every edge of `internalCutEdges H S` lies in `edgeBetween H C₁ C₂` for some adjacent pair
`C₁, C₂` in `clusterGraph H S`. -/
private lemma card_internalCutEdges_eq_sum_lt [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {S : Finset (Finset V)}
    (hdisj : (S : Set (Finset V)).PairwiseDisjoint id) (ord : S → ℕ)
    (hinj : Function.Injective ord) :
    #(internalCutEdges H S) =
      ∑ A : S,
        ∑ B ∈ Finset.univ.filter (fun B : S ↦ (clusterGraph H S).Adj A B ∧ ord A < ord B),
          #(edgeBetween H A.1 B.1) := by
  let pairs : Finset (S × S) :=
    Finset.univ.filter fun p : S × S ↦ (clusterGraph H S).Adj p.1 p.2 ∧ ord p.1 < ord p.2
  have hsum_pairs :
      ∑ A : S,
          ∑ B ∈ Finset.univ.filter
              (fun B : S ↦ (clusterGraph H S).Adj A B ∧ ord A < ord B),
            #(edgeBetween H A.1 B.1) =
        ∑ p ∈ pairs, #(edgeBetween H p.1.1 p.2.1) := by
    have hsig :
        ∑ A : S,
            ∑ B ∈ Finset.univ.filter
                (fun B : S ↦ (clusterGraph H S).Adj A B ∧ ord A < ord B),
              #(edgeBetween H A.1 B.1) =
          ∑ x ∈ (Finset.univ : Finset S).sigma
              (fun A ↦ Finset.univ.filter (fun B : S ↦
                (clusterGraph H S).Adj A B ∧ ord A < ord B)),
            #(edgeBetween H x.1.1 x.2.1) :=
      Finset.sum_sigma' _ _ _
    rw [hsig]
    refine Finset.sum_bij (fun x _ ↦ (x.1, x.2)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    · intro x₁ _ x₂ _ h
      have h1 : x₁.1 = x₂.1 := congrArg Prod.fst h
      have h2 : x₁.2 = x₂.2 := congrArg Prod.snd h
      cases x₁; cases x₂; dsimp only at h1 h2; subst h1; subst h2; rfl
    · intro p hp
      simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨⟨p.1, p.2⟩, Finset.mem_sigma.mpr ?_, rfl⟩
      exact ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
  rw [hsum_pairs]
  have hbi : internalCutEdges H S = pairs.biUnion (fun p ↦ edgeBetween H p.1.1 p.2.1) := by
    ext e
    rcases e with ⟨u, v⟩
    rw [mem_internalCutEdges_iff hdisj, Finset.mem_biUnion]
    constructor
    · rintro ⟨hadj, C₁, hC₁S, C₂, hC₂S, hne, huC₁, hvC₂⟩
      let A : S := ⟨C₁, hC₁S⟩
      let B : S := ⟨C₂, hC₂S⟩
      have hABne : A ≠ B := fun h ↦ hne (congrArg Subtype.val h)
      have heAB : s(u, v) ∈ edgeBetween H A.1 B.1 :=
        mem_edgeBetween.mpr ⟨hadj, Or.inl ⟨huC₁, hvC₂⟩⟩
      rcases lt_or_gt_of_ne (hinj.ne hABne) with hlt | hgt
      · refine ⟨(A, B), Finset.mem_filter.mpr ?_, heAB⟩
        exact ⟨Finset.mem_univ _, ⟨hABne, ⟨s(u, v), heAB⟩⟩, hlt⟩
      · have heBA : s(u, v) ∈ edgeBetween H B.1 A.1 := by
          rw [edgeBetween_comm]; exact heAB
        refine ⟨(B, A), Finset.mem_filter.mpr ?_, heBA⟩
        exact ⟨Finset.mem_univ _, ⟨hABne.symm, ⟨s(u, v), heBA⟩⟩, hgt⟩
    · rintro ⟨⟨A, B⟩, hp, he⟩
      simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [mem_edgeBetween] at he
      have hne : A.1 ≠ B.1 := fun h ↦ hp.1.1 (Subtype.ext h)
      rcases he.2 with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
      · exact ⟨he.1, A.1, A.2, B.1, B.2, hne, huA, hvB⟩
      · exact ⟨he.1, B.1, B.2, A.1, A.2, hne.symm, huB, hvA⟩
  have hpw : (pairs : Set (S × S)).PairwiseDisjoint (fun p ↦ edgeBetween H p.1.1 p.2.1) := by
    intro p₁ hp₁ p₂ hp₂ hne
    simp only [Finset.mem_coe, pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    rw [Function.onFun, Finset.disjoint_left]
    intro e he₁ he₂
    rcases e with ⟨u, v⟩
    rw [mem_edgeBetween] at he₁ he₂
    have huniq (x : V) (C₁ C₂ : S) (hx₁ : x ∈ C₁.1) (hx₂ : x ∈ C₂.1) :
        C₁ = C₂ := by
      by_contra h
      exact Finset.disjoint_left.mp
        (hdisj C₁.2 C₂.2 (fun heq ↦ h (Subtype.ext heq))) hx₁ hx₂
    rcases he₁.2 with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;>
      rcases he₂.2 with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩
    · exact hne (Prod.ext (huniq u p₁.1 p₂.1 hu1 hu2) (huniq v p₁.2 p₂.2 hv1 hv2))
    · have h1 := huniq u p₁.1 p₂.2 hu1 hu2
      have h2 := huniq v p₁.2 p₂.1 hv1 hv2
      have ho1 : ord p₁.1 < ord p₁.2 := hp₁.2
      have ho2 : ord p₂.1 < ord p₂.2 := hp₂.2
      rw [h1, h2] at ho1
      omega
    · have h1 := huniq u p₁.2 p₂.1 hu1 hu2
      have h2 := huniq v p₁.1 p₂.2 hv1 hv2
      have ho1 : ord p₁.1 < ord p₁.2 := hp₁.2
      have ho2 : ord p₂.1 < ord p₂.2 := hp₂.2
      rw [h1, h2] at ho1
      omega
    · exact hne (Prod.ext (huniq v p₁.1 p₂.1 hv1 hv2) (huniq u p₁.2 p₂.2 hu1 hu2))
  rw [hbi, Finset.card_biUnion hpw]

/-- Connectedness of the induced subgraph on `S.biUnion id` from a star `S` of connected clusters
centered at `y`. -/
private lemma connected_induce_biUnion_of_star [Fintype V] [DecidableEq V] {H : SimpleGraph V}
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

/-! ### Stage 1 main theorem: good-cluster partition -/

/-- **Stage 1 Good-Cluster Partition**: given a connected `K_t`-minor-free graph `H` (`1 ≤ t`,
`d = 2 ^ t`, `C₀ = 1200 * d`) with terminal set `T` (`#T = 2 * k`, `1 ≤ k`) satisfying the cut
bound `3 * min #(T ∩ X) #(T \ X) ≤ Δ_cut * #(edgeCut H X)` and low singleton degrees `< w`,
with `2 ≤ w` and `Δ_cut * C₀ * w ≤ 3 * k`, there is a cluster partition `π` into connected
`α₀`-edge-well-linked clusters (`α₀ = 1 / (12 * C₀ * log (2 * C₀ * w))`) such that:
1. Every `C ∈ π` has `#(edgeCut H C) ≤ C₀ * w`, `#(T ∩ C) ≤ k`, and `C ≠ Finset.univ`.
2. `π_good := π.filter (fun C ↦ w ≤ #(edgeCut H C))` is nonempty.
3. Every `U ⊆ π_small` satisfies `100 * #(internalCutEdges H U) ≤ #(edgeCut H (U.biUnion id))`.
4. Every connected `S ⊆ π` with `(S ∩ π_good).Nonempty` and `#(T ∩ S.biUnion id) ≤ k` has
   `w / 2 ≤ #(edgeCut H (S.biUnion id))`. -/
theorem exists_goodClusterPartition [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {t w Δ_cut k : ℕ} (ht : 1 ≤ t) (hw : 2 ≤ w) (hk : 1 ≤ k)
    (hconn : H.Connected) (hfree : ¬ IsMinor (completeGraph (Fin t)) H)
    {T : Finset V} (hTcard : #T = 2 * k)
    (hdeg : ∀ v : V, #(edgeCut H {v}) < w)
    (hTcut : ∀ X : Finset V, 3 * min #(T ∩ X) #(T \ X) ≤ Δ_cut * #(edgeCut H X))
    (hk_large : Δ_cut * (1200 * 2 ^ t) * w ≤ 3 * k) :
    let d : ℕ := 2 ^ t
    let C₀ : ℕ := 1200 * d
    let α₀ : ℝ := 1 / (12 * (C₀ : ℝ) * Real.log (2 * ((C₀ * w : ℕ) : ℝ)))
    ∃ π : Finset (Finset V),
      IsClusterPartition π ∧
      (∀ C ∈ π, (H.induce (C : Set V)).Connected ∧ IsEdgeWellLinked H C α₀ ∧
        #(edgeCut H C) ≤ C₀ * w ∧ #(T ∩ C) ≤ k ∧ C ≠ Finset.univ) ∧
      (π.filter fun C ↦ w ≤ #(edgeCut H C)).Nonempty ∧
      (∀ U ⊆ π.filter fun C ↦ #(edgeCut H C) < w,
        100 * #(internalCutEdges H U) ≤ #(edgeCut H (U.biUnion id))) ∧
      (∀ S ⊆ π, S.Nonempty → (H.induce (S.biUnion id : Set V)).Connected →
        (S ∩ π.filter fun C ↦ w ≤ #(edgeCut H C)).Nonempty →
        #(T ∩ S.biUnion id) ≤ k → w / 2 ≤ #(edgeCut H (S.biUnion id))) := by
  classical
  intro d C₀ α₀
  have hd2 : 2 ≤ d := by
    have : 2 ^ 1 ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht
    simpa [d] using this
  have hC₀_ge : 2400 ≤ C₀ := by dsimp only [C₀]; omega
  have hBmax_ge : 2 ≤ C₀ * w := by nlinarith
  have hM_ge : 2 ≤ 2 * C₀ := by omega
  have hα₀_eq :
      α₀ = 1 / (6 * ((2 * C₀ : ℕ) : ℝ) * Real.log (2 * ((C₀ * w : ℕ) : ℝ))) := by
    dsimp only [α₀]; push_cast; ring
  have hα₀_pos : 0 < α₀ := by
    dsimp only [α₀]
    have h4 : (4 : ℝ) ≤ 2 * ((C₀ * w : ℕ) : ℝ) := by
      have : (2 : ℝ) ≤ ((C₀ * w : ℕ) : ℝ) := by exact_mod_cast hBmax_ge
      linarith
    have hlog : 0 < Real.log (2 * ((C₀ * w : ℕ) : ℝ)) := Real.log_pos (by linarith)
    positivity
  let GoodInv (π : Finset (Finset V)) : Prop :=
    IsClusterPartition π ∧
    ∀ C ∈ π, (H.induce (C : Set V)).Connected ∧ IsEdgeWellLinked H C α₀ ∧
      #(edgeCut H C) ≤ C₀ * w ∧ #(T ∩ C) ≤ k ∧ C ≠ Finset.univ
  have hinit_part : IsClusterPartition (Finset.univ.image fun v : V ↦ ({v} : Finset V)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro C hC
      rcases Finset.mem_image.mp hC with ⟨v, -, rfl⟩
      exact Finset.singleton_nonempty v
    · intro A hA B hB hne
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hA) with ⟨a, -, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hB) with ⟨b, -, rfl⟩
      exact Finset.disjoint_singleton.mpr fun hab ↦ hne (hab ▸ rfl)
    · ext v
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq, iff_true]
      exact ⟨{v}, ⟨v, rfl⟩, Finset.mem_singleton_self v⟩
  have hinit : GoodInv (Finset.univ.image fun v : V ↦ ({v} : Finset V)) := by
    refine ⟨hinit_part, ?_⟩
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨v, -, rfl⟩
    have hcardT_le : #(T ∩ {v}) ≤ k := by
      have : #(T ∩ {v}) ≤ #({v} : Finset V) := Finset.card_le_card Finset.inter_subset_right
      simp only [Finset.card_singleton] at this
      omega
    have hne_univ : ({v} : Finset V) ≠ Finset.univ := by
      intro h
      have hcardV : #(Finset.univ : Finset V) = 1 := by rw [← h, Finset.card_singleton]
      have hTle : #T ≤ #(Finset.univ : Finset V) := Finset.card_le_univ T
      omega
    have hconn_s : (H.induce (({v} : Finset V) : Set V)).Connected := by
      rw [connected_iff_exists_forall_reachable]
      refine ⟨⟨v, by simp⟩, fun ⟨u, hu⟩ ↦ ?_⟩
      have : u = v := by simpa using hu
      subst this; exact Reachable.refl _
    refine ⟨hconn_s, isEdgeWellLinked_singleton H v α₀, ?_, hcardT_le, hne_univ⟩
    have := hdeg v
    nlinarith
  have hterm : ∀ (m : ℕ) (π : Finset (Finset V)),
      #(internalCutEdges H π) ≤ m → GoodInv π →
      ∃ π' : Finset (Finset V), GoodInv π' ∧
        (∀ S ⊆ π'.filter fun C ↦ #(edgeCut H C) < w,
          2 ≤ #S → (H.induce (S.biUnion id : Set V)).Connected →
          #(edgeCut H (S.biUnion id)) ≤ C₀ * w → #(T ∩ S.biUnion id) ≤ k →
          C₀ * #(internalCutEdges H S) ≤ #(edgeCut H (S.biUnion id))) ∧
        (∀ S ⊆ π', 2 ≤ #S → (H.induce (S.biUnion id : Set V)).Connected →
          (S ∩ π'.filter fun C ↦ w ≤ #(edgeCut H C)).Nonempty →
          #(T ∩ S.biUnion id) ≤ k → w / 2 ≤ #(edgeCut H (S.biUnion id))) := by
    intro m
    induction m with
    | zero =>
      intro π hm hπ
      have h0 : #(internalCutEdges H π) = 0 := by omega
      have hsub_zero (S : Finset (Finset V)) (hS : S ⊆ π) : #(internalCutEdges H S) = 0 := by
        have hsub : internalCutEdges H S ⊆ internalCutEdges H π := by
          intro e he
          rcases e with ⟨u, v⟩
          rw [mem_internalCutEdges_iff (hπ.1.2.1.subset (by exact_mod_cast hS))] at he
          rw [mem_internalCutEdges_iff hπ.1.2.1]
          obtain ⟨hadj, C₁, hC₁, C₂, hC₂, hne, hu, hv⟩ := he
          exact ⟨hadj, C₁, hS hC₁, C₂, hS hC₂, hne, hu, hv⟩
        have := Finset.card_le_card hsub
        omega
      refine ⟨π, hπ, ?_, ?_⟩
      · intro S hS _ _ _ _
        rw [hsub_zero S (hS.trans (Finset.filter_subset _ _)), mul_zero]
        exact Nat.zero_le _
      · intro S hS _ _ ⟨C₀', hC₀'⟩ _
        rcases Finset.mem_inter.mp hC₀' with ⟨hC₀'S, hC₀'g⟩
        have hgw : w ≤ #(edgeCut H C₀') := (Finset.mem_filter.mp hC₀'g).2
        have hle := card_edgeCut_le_add_internalCutEdges H
          (hπ.1.2.1.subset (by exact_mod_cast hS)) hC₀'S
        rw [hsub_zero S hS, add_zero] at hle
        omega
    | succ m ih =>
      intro π hm hπ
      let πsmall := π.filter fun C ↦ #(edgeCut H C) < w
      let πgood := π.filter fun C ↦ w ≤ #(edgeCut H C)
      by_cases hR1 : ∃ S ⊆ πsmall, 2 ≤ #S ∧ (H.induce (S.biUnion id : Set V)).Connected ∧
          #(edgeCut H (S.biUnion id)) ≤ C₀ * w ∧ #(T ∩ S.biUnion id) ≤ k ∧
          #(edgeCut H (S.biUnion id)) < C₀ * #(internalCutEdges H S)
      · obtain ⟨S, hSsub, hS2, _, hSbd, hST, hSlt⟩ := hR1
        have hSπ : S ⊆ π := hSsub.trans (Finset.filter_subset _ _)
        obtain ⟨C₁, hC₁S⟩ := Finset.card_pos.mp (by omega : 0 < #S)
        obtain ⟨v₁, hv₁⟩ := hπ.1.1 C₁ (hSπ hC₁S)
        have hUne : (S.biUnion id).Nonempty :=
          ⟨v₁, Finset.mem_biUnion.mpr ⟨C₁, hC₁S, hv₁⟩⟩
        obtain ⟨P, hPne, hPdisj, hPun, hPwl, hPbd, hPint⟩ :=
          exists_cks_decomposition H hM_ge hBmax_ge hUne hSbd
        rw [← hα₀_eq] at hPwl
        obtain ⟨hpart', hcut_eq⟩ := replace_clusterPartition H hπ.1 hSπ hPne hPdisj hPun
        have hgood' : GoodInv ((π \ S) ∪ P) := by
          refine ⟨hpart', fun D hD ↦ ?_⟩
          rcases Finset.mem_union.mp hD with hD1 | hD2
          · exact hπ.2 D (Finset.mem_sdiff.mp hD1).1
          · have hDU : D ⊆ S.biUnion id := hPun ▸ Finset.subset_biUnion_of_mem id hD2
            have hDT : #(T ∩ D) ≤ k :=
              (Finset.card_le_card (Finset.inter_subset_inter_left hDU)).trans hST
            have hDne_univ : D ≠ Finset.univ := by
              intro h; rw [h, Finset.inter_univ] at hDT; omega
            exact ⟨connected_induce_of_isEdgeWellLinked hconn hα₀_pos (hPne D hD2) hDne_univ
              (hPwl D hD2), hPwl D hD2, (hPbd D hD2).trans hSbd, hDT, hDne_univ⟩
        have hPint_lt : #(internalCutEdges H P) < #(internalCutEdges H S) := by
          have : 2 * C₀ * #(internalCutEdges H P) < C₀ * #(internalCutEdges H S) :=
            lt_of_le_of_lt hPint hSlt
          nlinarith
        exact ih ((π \ S) ∪ P) (by omega) hgood'
      · by_cases hR2 : ∃ S ⊆ π, 2 ≤ #S ∧ (H.induce (S.biUnion id : Set V)).Connected ∧
            (S ∩ πgood).Nonempty ∧ #(T ∩ S.biUnion id) ≤ k ∧
            #(edgeCut H (S.biUnion id)) < w / 2
        · obtain ⟨S, hSπ, hS2, _, ⟨C₁, hC₁⟩, hST, hSlt⟩ := hR2
          rcases Finset.mem_inter.mp hC₁ with ⟨hC₁S, hC₁g⟩
          have hgw : w ≤ #(edgeCut H C₁) := (Finset.mem_filter.mp hC₁g).2
          obtain ⟨v₁, hv₁⟩ := hπ.1.1 C₁ (hSπ hC₁S)
          have hUne : (S.biUnion id).Nonempty :=
            ⟨v₁, Finset.mem_biUnion.mpr ⟨C₁, hC₁S, hv₁⟩⟩
          have hSbd : #(edgeCut H (S.biUnion id)) ≤ C₀ * w := by
            have : w / 2 ≤ w := Nat.div_le_self w 2
            nlinarith
          have hle_int := card_edgeCut_le_add_internalCutEdges H
            (hπ.1.2.1.subset (by exact_mod_cast hSπ)) hC₁S
          have hcut_lt_int : #(edgeCut H (S.biUnion id)) < #(internalCutEdges H S) := by omega
          obtain ⟨P, hPne, hPdisj, hPun, hPwl, hPbd, hPint⟩ :=
            exists_cks_decomposition H hM_ge hBmax_ge hUne hSbd
          rw [← hα₀_eq] at hPwl
          obtain ⟨hpart', hcut_eq⟩ := replace_clusterPartition H hπ.1 hSπ hPne hPdisj hPun
          have hgood' : GoodInv ((π \ S) ∪ P) := by
            refine ⟨hpart', fun D hD ↦ ?_⟩
            rcases Finset.mem_union.mp hD with hD1 | hD2
            · exact hπ.2 D (Finset.mem_sdiff.mp hD1).1
            · have hDU : D ⊆ S.biUnion id := hPun ▸ Finset.subset_biUnion_of_mem id hD2
              have hDT : #(T ∩ D) ≤ k :=
                (Finset.card_le_card (Finset.inter_subset_inter_left hDU)).trans hST
              have hDne_univ : D ≠ Finset.univ := by
                intro h; rw [h, Finset.inter_univ] at hDT; omega
              exact ⟨connected_induce_of_isEdgeWellLinked hconn hα₀_pos (hPne D hD2) hDne_univ
                (hPwl D hD2), hPwl D hD2, (hPbd D hD2).trans hSbd, hDT, hDne_univ⟩
          have hPint_lt : #(internalCutEdges H P) < #(internalCutEdges H S) := by
            have : 2 * C₀ * #(internalCutEdges H P) < #(internalCutEdges H S) :=
              lt_of_le_of_lt hPint hcut_lt_int
            nlinarith
          exact ih ((π \ S) ∪ P) (by omega) hgood'
        · push Not at hR1 hR2
          exact ⟨π, hπ, hR1, hR2⟩
  obtain ⟨π, hπ, hnoR1, hnoR2⟩ :=
    hterm #(internalCutEdges H (Finset.univ.image fun v : V ↦ ({v} : Finset V)))
      (Finset.univ.image fun v : V ↦ ({v} : Finset V)) le_rfl hinit
  have hsmall_sparse : ∀ U ⊆ π.filter fun C ↦ #(edgeCut H C) < w,
      100 * #(internalCutEdges H U) ≤ #(edgeCut H (U.biUnion id)) := by
    intro U hU
    have hUπ : U ⊆ π := hU.trans (Finset.filter_subset _ _)
    have hUdisj : (U : Set (Finset V)).PairwiseDisjoint id :=
      hπ.1.2.1.subset (by exact_mod_cast hUπ)
    have hUfree : ¬ IsMinor (completeGraph (Fin t)) (clusterGraph H U) := fun hmin ↦
      hfree (hmin.trans (isMinor_clusterGraph hUdisj
        (fun C hC ↦ hπ.1.1 C (hUπ hC)) (fun C hC ↦ (hπ.2 C (hUπ hC)).1)))
    have hdeg_U : ∀ S : Finset U, S.Nonempty →
        ∃ v ∈ S, #(S.filter fun u ↦ (clusterGraph H U).Adj v u) < 2 * d := fun S hSne ↦
      exists_low_degree_in_finset_of_not_isMinor_completeGraph ht hUfree hSne
    obtain ⟨ord, hinj, hout⟩ := exists_acyclic_order_outDegree_lt hdeg_U
    have hdecomp := card_internalCutEdges_eq_sum_lt H hUdisj ord hinj
    let F_light (A : U) : Finset U := Finset.univ.filter fun B : U ↦
      (clusterGraph H U).Adj A B ∧ ord A < ord B ∧
        800 * d * #(edgeBetween H A.1 B.1) ≤ #(edgeCut H A.1)
    let F_heavy (A : U) : Finset U := Finset.univ.filter fun B : U ↦
      (clusterGraph H U).Adj A B ∧ ord A < ord B ∧
        #(edgeCut H A.1) < 800 * d * #(edgeBetween H A.1 B.1)
    have hsplit_sum :
        #(internalCutEdges H U) =
          ∑ A : U, ∑ B ∈ F_light A, #(edgeBetween H A.1 B.1) +
          ∑ A : U, ∑ B ∈ F_heavy A, #(edgeBetween H A.1 B.1) := by
      rw [hdecomp, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [← Finset.sum_union]
      · congr 1; ext B
        simp only [F_light, F_heavy, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · rintro ⟨hadj, hlt⟩
          by_cases hle : 800 * d * #(edgeBetween H A.1 B.1) ≤ #(edgeCut H A.1)
          · exact Or.inl ⟨hadj, hlt, hle⟩
          · exact Or.inr ⟨hadj, hlt, by omega⟩
        · rintro (⟨hadj, hlt, -⟩ | ⟨hadj, hlt, -⟩) <;> exact ⟨hadj, hlt⟩
      · rw [Finset.disjoint_left]
        intro B h1 h2
        simp only [F_light, F_heavy, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        omega
    have hlight_bound :
        400 * (∑ A : U, ∑ B ∈ F_light A, #(edgeBetween H A.1 B.1)) ≤
          ∑ A : U, #(edgeCut H A.1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun A _ ↦ ?_
      have hcard_lt : #(F_light A) ≤ 2 * d := by
        have hsub : F_light A ⊆ Finset.univ.filter fun B : U ↦
            (clusterGraph H U).Adj A B ∧ ord A < ord B := fun B hB ↦ by
          simp only [F_light, Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
          exact ⟨hB.1, hB.2.1⟩
        exact ((Finset.card_le_card hsub).trans_lt (hout A)).le
      have h1 : 800 * d * (∑ B ∈ F_light A, #(edgeBetween H A.1 B.1)) ≤
          ∑ _B ∈ F_light A, #(edgeCut H A.1) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun B hB ↦ (Finset.mem_filter.mp hB).2.2.2
      rw [Finset.sum_const, smul_eq_mul] at h1
      have h2 : #(F_light A) * #(edgeCut H A.1) ≤ 2 * d * #(edgeCut H A.1) :=
        Nat.mul_le_mul_right _ hcard_lt
      have h3 : 800 * d * (∑ B ∈ F_light A, #(edgeBetween H A.1 B.1)) ≤
          2 * d * #(edgeCut H A.1) := h1.trans h2
      have h4 : (2 * d) * (400 * (∑ B ∈ F_light A, #(edgeBetween H A.1 B.1))) ≤
          (2 * d) * #(edgeCut H A.1) := by
        have : (2 * d) * (400 * (∑ B ∈ F_light A, #(edgeBetween H A.1 B.1))) =
            800 * d * (∑ B ∈ F_light A, #(edgeBetween H A.1 B.1)) := by ring
        omega
      exact Nat.le_of_mul_le_mul_left h4 (by omega)
    have hheavy_swap :
        ∑ A : U, ∑ B ∈ F_heavy A, #(edgeBetween H A.1 B.1) =
          ∑ B : U, ∑ A ∈ Finset.univ.filter (fun A : U ↦ B ∈ F_heavy A),
            #(edgeBetween H A.1 B.1) := by
      have hlhs :
          ∑ A : U, ∑ B ∈ F_heavy A, #(edgeBetween H A.1 B.1) =
            ∑ A : U, ∑ B : U, if B ∈ F_heavy A then #(edgeBetween H A.1 B.1) else 0 := by
        refine Finset.sum_congr rfl fun A _ ↦ ?_
        rw [← Finset.sum_filter]
        congr 1; ext B; simp
      rw [hlhs, Finset.sum_comm]
      refine Finset.sum_congr rfl fun B _ ↦ ?_
      rw [Finset.sum_filter]
    have hheavy_bound :
        400 * (∑ A : U, ∑ B ∈ F_heavy A, #(edgeBetween H A.1 B.1)) ≤
          ∑ B : U, #(edgeCut H B.1) := by
      rw [hheavy_swap, Finset.mul_sum]
      refine Finset.sum_le_sum fun B _ ↦ ?_
      let NB : Finset U := Finset.univ.filter fun A : U ↦ B ∈ F_heavy A
      by_cases hNBne : NB.Nonempty
      · let S : Finset (Finset V) := insert B.1 (NB.image Subtype.val)
        have hSU : S ⊆ U := by
          intro C hC
          rcases Finset.mem_insert.mp hC with rfl | hCimg
          · exact B.2
          · rcases Finset.mem_image.mp hCimg with ⟨A, -, rfl⟩; exact A.2
        have hBnot_img : B.1 ∉ NB.image Subtype.val := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨A, hANB, hAB⟩
          have hAe : A = B := Subtype.ext hAB
          subst hAe
          have hord := (Finset.mem_filter.mp (Finset.mem_filter.mp hANB).2).2.2.1
          omega
        have hS2 : 2 ≤ #S := by
          rw [Finset.card_insert_of_notMem hBnot_img]
          have : 1 ≤ #(NB.image Subtype.val) :=
            Finset.card_pos.mpr (hNBne.image Subtype.val)
          omega
        have hSconn : (H.induce (S.biUnion id : Set V)).Connected := by
          refine connected_induce_biUnion_of_star (Finset.mem_insert_self _ _)
            (fun C hC ↦ hπ.1.1 C (hUπ (hSU hC)))
            (fun C hC ↦ (hπ.2 C (hUπ (hSU hC))).1) ?_
          intro C hCS hCne
          rcases Finset.mem_insert.mp hCS with rfl | hCimg
          · exact (hCne rfl).elim
          · rcases Finset.mem_image.mp hCimg with ⟨A, hANB, rfl⟩
            exact (Finset.mem_filter.mp (Finset.mem_filter.mp hANB).2).2.1.2
        let EH : ℕ := ∑ A ∈ NB, #(edgeBetween H A.1 B.1)
        have hdisj_eb : (NB : Set U).PairwiseDisjoint (fun A ↦ edgeBetween H A.1 B.1) := by
          intro A₁ hA₁ A₂ hA₂ hne
          have hA₁B : A₁ ≠ B := fun h ↦ by
            subst h
            have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hA₁)).2
            have := (Finset.mem_filter.mp h1).2.2.1
            omega
          have hA₂B : A₂ ≠ B := fun h ↦ by
            subst h
            have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hA₂)).2
            have := (Finset.mem_filter.mp h2).2.2.1
            omega
          exact disjoint_edgeBetween_of_disjoint_left
            (hUdisj A₁.2 A₂.2 (fun h ↦ hne (Subtype.ext h)))
            (hUdisj A₁.2 B.2 (fun h ↦ hA₁B (Subtype.ext h)))
            (hUdisj A₂.2 B.2 (fun h ↦ hA₂B (Subtype.ext h)))
        have hEH_le_cutB : EH ≤ #(edgeCut H B.1) := by
          rw [show EH = #(NB.biUnion fun A ↦ edgeBetween H A.1 B.1) from
            (Finset.card_biUnion hdisj_eb).symm]
          refine Finset.card_le_card fun e he ↦ ?_
          rcases Finset.mem_biUnion.mp he with ⟨A, hANB, heAB⟩
          have hABne : A ≠ B := fun h ↦ by
            subst h
            have := (Finset.mem_filter.mp (Finset.mem_filter.mp hANB).2).2.2.1
            omega
          rcases e with ⟨u, v⟩
          rw [mem_edgeBetween] at heAB
          rw [mem_edgeCut]
          have hdisjAB := hUdisj A.2 B.2 (fun h ↦ hABne (Subtype.ext h))
          rcases heAB.2 with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
          · exact ⟨heAB.1, Or.inr
              ⟨hvB, fun huB ↦ Finset.disjoint_left.mp hdisjAB huA huB⟩⟩
          · exact ⟨heAB.1, Or.inl
              ⟨huB, fun hvB ↦ Finset.disjoint_left.mp hdisjAB hvA hvB⟩⟩
        have hEH_le_int : EH ≤ #(internalCutEdges H S) := by
          rw [show EH = #(NB.biUnion fun A ↦ edgeBetween H A.1 B.1) from
            (Finset.card_biUnion hdisj_eb).symm]
          refine Finset.card_le_card fun e he ↦ ?_
          rcases Finset.mem_biUnion.mp he with ⟨A, hANB, heAB⟩
          have hABne : A.1 ≠ B.1 := fun h ↦ by
            have hAe : A = B := Subtype.ext h
            subst hAe
            have := (Finset.mem_filter.mp (Finset.mem_filter.mp hANB).2).2.2.1
            omega
          rcases e with ⟨u, v⟩
          rw [mem_edgeBetween] at heAB
          rw [mem_internalCutEdges_iff (hUdisj.subset (by exact_mod_cast hSU))]
          have hAS : A.1 ∈ S := Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨A, hANB, rfl⟩)
          have hBS : B.1 ∈ S := Finset.mem_insert_self _ _
          rcases heAB.2 with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
          · exact ⟨heAB.1, A.1, hAS, B.1, hBS, hABne, huA, hvB⟩
          · exact ⟨heAB.1, B.1, hBS, A.1, hAS, hABne.symm, huB, hvA⟩
        have hsum_cutS : ∑ C ∈ S, #(edgeCut H C) ≤ #(edgeCut H B.1) + 800 * d * EH := by
          rw [Finset.sum_insert hBnot_img, Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
          have hNB_le : ∑ A ∈ NB, #(edgeCut H A.1) ≤ 800 * d * EH := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun A hANB ↦
              ((Finset.mem_filter.mp (Finset.mem_filter.mp hANB).2).2.2.2).le
          omega
        have hSdisj : (S : Set (Finset V)).PairwiseDisjoint id :=
          hUdisj.subset (by exact_mod_cast hSU)
        have hhandS := sum_card_edgeCut_eq H hSdisj
        have hcutB_lt_w : #(edgeCut H B.1) < w := (Finset.mem_filter.mp (hU B.2)).2
        have hSbd : #(edgeCut H (S.biUnion id)) ≤ C₀ * w := by
          have : #(edgeCut H (S.biUnion id)) ≤ ∑ C ∈ S, #(edgeCut H C) := by omega
          have : #(edgeCut H B.1) + 800 * d * EH ≤ (800 * d + 1) * #(edgeCut H B.1) := by
            have := Nat.mul_le_mul_left (800 * d) hEH_le_cutB
            linarith
          have : (800 * d + 1) * #(edgeCut H B.1) ≤ C₀ * w := by
            have h1 : 800 * d + 1 ≤ C₀ := by dsimp only [C₀]; omega
            exact Nat.mul_le_mul h1 hcutB_lt_w.le
          omega
        have hST : #(T ∩ S.biUnion id) ≤ k := by
          have hT_bi : #(T ∩ S.biUnion id) = ∑ C ∈ S, #(T ∩ C) := by
            have hbi : T ∩ S.biUnion id = S.biUnion (fun C ↦ T ∩ C) := by
              ext x
              simp only [Finset.mem_inter, Finset.mem_biUnion, id_eq]
              exact ⟨fun ⟨h1, a, h2, h3⟩ ↦ ⟨a, h2, h1, h3⟩,
                fun ⟨a, h2, h1, h3⟩ ↦ ⟨h1, a, h2, h3⟩⟩
            rw [hbi, Finset.card_biUnion]
            intro C₁ hC₁ C₂ hC₂ hne
            exact (hSdisj hC₁ hC₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
          have h3T : 3 * #(T ∩ S.biUnion id) ≤ Δ_cut * ∑ C ∈ S, #(edgeCut H C) := by
            rw [hT_bi, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_le_sum fun C hCS ↦ ?_
            have hCT : #(T ∩ C) ≤ k := (hπ.2 C (hUπ (hSU hCS))).2.2.2.1
            have hmin : min #(T ∩ C) #(T \ C) = #(T ∩ C) := by
              have hcard_split : #(T ∩ C) + #(T \ C) = #T := Finset.card_inter_add_card_sdiff T C
              exact min_eq_left (by omega)
            have hcut := hTcut C
            rw [hmin] at hcut
            exact hcut
          have hsum_le_Cw : ∑ C ∈ S, #(edgeCut H C) ≤ C₀ * w := by
            have h1 : #(edgeCut H B.1) + 800 * d * EH ≤ (800 * d + 1) * #(edgeCut H B.1) := by
              have := Nat.mul_le_mul_left (800 * d) hEH_le_cutB; linarith
            have h2 : 800 * d + 1 ≤ C₀ := by dsimp only [C₀]; omega
            have h3 : (800 * d + 1) * #(edgeCut H B.1) ≤ C₀ * w :=
              Nat.mul_le_mul h2 hcutB_lt_w.le
            omega
          have h4 : Δ_cut * ∑ C ∈ S, #(edgeCut H C) ≤ Δ_cut * (C₀ * w) :=
            Nat.mul_le_mul_left Δ_cut hsum_le_Cw
          have h5 : Δ_cut * (C₀ * w) ≤ 3 * k := by
            simpa only [C₀, d, Nat.mul_assoc] using hk_large
          omega
        have hno1 := hnoR1 S (hSU.trans hU) hS2 hSconn hSbd hST
        have h400d : 400 * d * EH ≤ #(edgeCut H B.1) := by
          have h1 : C₀ * EH ≤ C₀ * #(internalCutEdges H S) :=
            Nat.mul_le_mul_left C₀ hEH_le_int
          have h2 : #(edgeCut H (S.biUnion id)) ≤ ∑ C ∈ S, #(edgeCut H C) := by omega
          have h3 : C₀ * EH ≤ #(edgeCut H B.1) + 800 * d * EH := by omega
          have h4 : C₀ * EH = 400 * d * EH + 800 * d * EH := by dsimp only [C₀]; ring
          omega
        have h400 : 400 * EH ≤ 400 * d * EH := by
          have : 400 * EH * 1 ≤ 400 * EH * d := Nat.mul_le_mul_left _ (by omega)
          linarith
        exact h400.trans h400d
      · rw [Finset.not_nonempty_iff_eq_empty] at hNBne
        change 400 * ∑ A ∈ NB, #(edgeBetween H A.1 B.1) ≤ #(edgeCut H B.1)
        rw [hNBne]
        simp
    have hsum_U : ∑ A : U, #(edgeCut H A.1) = ∑ C ∈ U, #(edgeCut H C) :=
      Finset.sum_attach U (fun C ↦ #(edgeCut H C))
    have hhandU := sum_card_edgeCut_eq H hUdisj
    omega
  have hgood_ne : (π.filter fun C ↦ w ≤ #(edgeCut H C)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall_small : π ⊆ π.filter fun C ↦ #(edgeCut H C) < w := by
      intro C hC
      refine Finset.mem_filter.mpr ⟨hC, ?_⟩
      by_contra hge
      push Not at hge
      have : C ∈ π.filter fun C ↦ w ≤ #(edgeCut H C) := Finset.mem_filter.mpr ⟨hC, hge⟩
      rw [hemp] at this
      exact Finset.notMem_empty C this
    have hsp := hsmall_sparse π hall_small
    have hcut_univ : edgeCut H (Finset.univ : Finset V) = ∅ := by
      ext e; rcases e with ⟨u, v⟩; simp [mem_edgeCut]
    rw [hπ.1.2.2, hcut_univ, Finset.card_empty] at hsp
    have hint0 : #(internalCutEdges H π) = 0 := by omega
    have hhandπ := sum_card_edgeCut_eq H hπ.1.2.1
    rw [hπ.1.2.2, hcut_univ, Finset.card_empty, hint0] at hhandπ
    obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp (by omega : 0 < #T)
    have ht₀U : t₀ ∈ π.biUnion id := by rw [hπ.1.2.2]; exact Finset.mem_univ t₀
    rcases Finset.mem_biUnion.mp ht₀U with ⟨C₀', hC₀'π, -⟩
    have hcut_pos : 0 < #(edgeCut H C₀') := Finset.card_pos.mpr
      (edgeCut_nonempty_of_connected hconn (hπ.1.1 C₀' hC₀'π) (hπ.2 C₀' hC₀'π).2.2.2.2)
    have hle_sum : #(edgeCut H C₀') ≤ ∑ C ∈ π, #(edgeCut H C) :=
      Finset.single_le_sum (f := fun C ↦ #(edgeCut H C)) (fun _ _ ↦ Nat.zero_le _) hC₀'π
    omega
  refine ⟨π, hπ.1, hπ.2, hgood_ne, hsmall_sparse, ?_⟩
  intro S hSπ hSne hSconn hSgood hST
  by_cases hS1 : #S = 1
  · rcases Finset.card_eq_one.mp hS1 with ⟨C, rfl⟩
    obtain ⟨C', hC'⟩ := hSgood
    rcases Finset.mem_inter.mp hC' with ⟨hC'S, hC'g⟩
    have hCeq : C' = C := Finset.mem_singleton.mp hC'S
    subst hCeq
    have hgw : w ≤ #(edgeCut H C') := (Finset.mem_filter.mp hC'g).2
    simpa only [Finset.singleton_biUnion, id_eq] using (Nat.div_le_self w 2).trans hgw
  · have hS2 : 2 ≤ #S := by
      have := Finset.card_pos.mpr hSne; omega
    exact hnoR2 S hSπ hS2 hSconn hSgood hST

end Cluster

end Papers.arxiv_2407_07051.ExcludedGrid
