module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Vishnupriya, R. Rajkumar, "New matrices
   for spectral hypergraph theory, I", arXiv:2411.07214, https://arxiv.org/abs/2411.07214.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SachsGirth
public import Papers.arxiv_2411_07214.ExactWalks

/-!
# Subhypergraphs and Elementary $q$-Subhypergraphs (Definition 6.1)

Formalizes the foundational subhypergraph and elementary $q$-subhypergraph definitions from
Section 6 of R. Vishnupriya and R. Rajkumar, "New matrices for spectral hypergraph theory, I"
(`arXiv:2411.07214v1`), over `MultiHypergraph V E`:

- **Subhypergraphs and edge restrictions**: `IsSubhypergraph`, `subhypergraphIndexEmb`,
  `edgeRestrict`, and `IsExactCycleSet`.
- **Elementary $q$-subhypergraphs (`Def 6.1`)**: `ElementarySubhypergraph`,
  `IsElementarySubhypergraphLiteral` (the literal transcription of Definition 6.1(i)--(iii)),
  the sharp edge-minimal predicate `IsElementarySubhypergraph`, and `elementarySubhypergraphs`.

All results are proved under standard Lean axioms.

## Source correspondence

- `Part1.tex` (`arXiv:2411.07214v1`):
  - Section 2 (line 77) and Section 6 (`\label{sec6}`, lines 438--458).
-/

public section

open scoped Finset BigOperators

namespace Papers.arxiv_2411_07214

/-! ### 1. Subhypergraphs and Elementary $q$-Subhypergraphs (Definition 6.1) -/

section SubhypergraphsAndElementary

variable {V E : Type*}

/-- Subhypergraph relation on `MultiHypergraph V E`: `H'` is a subhypergraph of `H` when
`H'.verts ⊆ H.verts`, `H'.edges ⊆ H.edges`, and `H'.inc` agrees with `H.inc` on `H'.edges`. -/
def IsSubhypergraph (H' H : MultiHypergraph V E) : Prop := H'.IsSubhypergraph H

lemma isSubhypergraph_def (H' H : MultiHypergraph V E) :
    IsSubhypergraph H' H = (H'.verts ⊆ H.verts ∧ H'.edges ⊆ H.edges ∧
      ∀ ⦃e⦄, e ∈ H'.edges → H'.inc e = H.inc e) := by rfl

@[simp, grind =]
lemma isSubhypergraph_iff {H' H : MultiHypergraph V E} :
    IsSubhypergraph H' H ↔
      H'.verts ⊆ H.verts ∧ H'.edges ⊆ H.edges ∧ ∀ e ∈ H'.edges, H'.inc e = H.inc e := by
  exact Iff.rfl

lemma isSubhypergraph_iff_multiHypergraph {H' H : MultiHypergraph V E} :
    IsSubhypergraph H' H ↔ H'.IsSubhypergraph H := by exact Iff.rfl

lemma IsSubhypergraph.refl (H : MultiHypergraph V E) : IsSubhypergraph H H :=
  MultiHypergraph.IsSubhypergraph.refl H

lemma IsSubhypergraph.trans {H₁ H₂ H₃ : MultiHypergraph V E}
    (h₁₂ : IsSubhypergraph H₁ H₂) (h₂₃ : IsSubhypergraph H₂ H₃) :
    IsSubhypergraph H₁ H₃ := MultiHypergraph.IsSubhypergraph.trans h₁₂ h₂₃

lemma IsSubhypergraph.antisymm {H₁ H₂ : MultiHypergraph V E}
    (h₁₂ : IsSubhypergraph H₁ H₂) (h₂₁ : IsSubhypergraph H₂ H₁) : H₁ = H₂ :=
  MultiHypergraph.IsSubhypergraph.antisymm h₁₂ h₂₁

lemma IsSimple.of_isSubhypergraph {H' H : MultiHypergraph V E}
    (hsub : IsSubhypergraph H' H) (hH : IsSimple H) : IsSimple H' :=
  ⟨fun _ he ↦ (hsub.2.2 he).symm ▸ hH.1 (hsub.2.1 he), fun _ he₁ _ he₂ heq ↦
    hH.2 (hsub.2.1 he₁) (hsub.2.1 he₂) (by rw [← hsub.2.2 he₁, ← hsub.2.2 he₂, heq])⟩

lemma unifiedIndex_subset_of_isSubhypergraph {H' H : MultiHypergraph V E}
    (hsub : IsSubhypergraph H' H) : unifiedIndex H' ⊆ unifiedIndex H := fun _ hS ↦ by
  rcases mem_unifiedIndex_iff.mp hS with ⟨v, hv, rfl⟩ | ⟨e, he, hSne, hSsub⟩
  · exact singleton_mem_unifiedIndex_iff.mpr (hsub.1 hv)
  · exact mem_unifiedIndex_iff.mpr (Or.inr ⟨e, hsub.2.1 he, hSne, hsub.2.2 he ▸ hSsub⟩)

/-- Canonical embedding `unifiedIndex H' ↪ unifiedIndex H` induced by `IsSubhypergraph H' H`. -/
def subhypergraphIndexEmb {H' H : MultiHypergraph V E} (hsub : IsSubhypergraph H' H) :
    unifiedIndex H' ↪ unifiedIndex H where
  toFun S := ⟨S.1, unifiedIndex_subset_of_isSubhypergraph hsub S.2⟩
  inj' _ _ h := Subtype.ext (congrArg (Subtype.val : unifiedIndex H → Finset V) h)

@[simp, grind =]
lemma coe_subhypergraphIndexEmb {H' H : MultiHypergraph V E} (hsub : IsSubhypergraph H' H)
    (S : unifiedIndex H') : (subhypergraphIndexEmb hsub S : Finset V) = S.1 := by rfl

/-- The subhypergraph of `H` spanned by an edge subset `E' ⊆ H.edges`: its vertex set is the
union of `H.inc e` over `e ∈ E'`, its edge set is `E'`, and `inc` agrees with `H.inc` on `E'`. -/
noncomputable def edgeRestrict (H : MultiHypergraph V E) (E' : Finset E) :
    MultiHypergraph V E where
  verts := @Finset.biUnion E V (Classical.decEq _)
    (@Finset.filter E (· ∈ H.edges) (Classical.decPred _) E') H.inc
  edges := @Finset.filter E (· ∈ H.edges) (Classical.decPred _) E'
  inc e := @ite _ (e ∈ E' ∧ e ∈ H.edges) (Classical.dec _) (H.inc e) ∅
  inc_subset_verts e he := by
    classical
    rw [Subsingleton.elim (Classical.decPred _) inferInstance, Finset.mem_filter] at he
    rw [Subsingleton.elim (Classical.dec _) inferInstance, ite_eq_left_iff.mpr fun h ↦ (h he).elim,
      Subsingleton.elim (Classical.decEq V) inferInstance,
      Subsingleton.elim (Classical.decPred _) inferInstance]
    exact fun _ hv ↦ Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr he, hv⟩
  inc_eq_empty_of_notMem e he := by
    classical
    rw [Subsingleton.elim (Classical.decPred _) inferInstance, Finset.mem_filter] at he
    rw [Subsingleton.elim (Classical.dec _) inferInstance]
    exact ite_eq_right_iff.mpr fun h ↦ (he h).elim

lemma edgeRestrict_verts (H : MultiHypergraph V E) (E' : Finset E) :
    (edgeRestrict H E').verts = @Finset.biUnion E V (Classical.decEq _)
      (@Finset.filter E (· ∈ H.edges) (Classical.decPred _) E') H.inc := by rfl

lemma edgeRestrict_edges (H : MultiHypergraph V E) (E' : Finset E) :
    (edgeRestrict H E').edges =
      @Finset.filter E (· ∈ H.edges) (Classical.decPred _) E' := by rfl

@[simp, grind =]
lemma mem_edgeRestrict_edges_iff {H : MultiHypergraph V E} {E' : Finset E} {e : E} :
    e ∈ (edgeRestrict H E').edges ↔ e ∈ E' ∧ e ∈ H.edges := by
  classical
  rw [edgeRestrict_edges, Subsingleton.elim (Classical.decPred _) inferInstance, Finset.mem_filter]

@[simp, grind =]
lemma edgeRestrict_inc_of_mem {H : MultiHypergraph V E} {E' : Finset E} {e : E}
    (he : e ∈ (edgeRestrict H E').edges) : (edgeRestrict H E').inc e = H.inc e := by
  classical
  change @ite _ (e ∈ E' ∧ e ∈ H.edges) (Classical.dec _) (H.inc e) ∅ = H.inc e
  rw [Subsingleton.elim (Classical.dec _) inferInstance]
  exact ite_eq_left_iff.mpr fun h ↦ (h (mem_edgeRestrict_edges_iff.mp he)).elim

lemma isSubhypergraph_edgeRestrict (H : MultiHypergraph V E) (E' : Finset E) :
    IsSubhypergraph (edgeRestrict H E') H := by
  classical
  refine ⟨fun _ hv ↦ ?_, fun _ he ↦ (mem_edgeRestrict_edges_iff.mp he).2,
    fun _ he ↦ edgeRestrict_inc_of_mem he⟩
  rw [edgeRestrict_verts, Subsingleton.elim (Classical.decEq V) inferInstance,
    Subsingleton.elim (Classical.decPred _) inferInstance, Finset.mem_biUnion] at hv
  rcases hv with ⟨e, he, hve⟩; exact H.inc_subset_verts (Finset.mem_filter.mp he).2 hve

lemma edgeRestrict_verts_eq_biUnion_inc (H : MultiHypergraph V E) (E' : Finset E) :
    (edgeRestrict H E').verts = @Finset.biUnion E V (Classical.decEq _)
      (edgeRestrict H E').edges (edgeRestrict H E').inc := by
  classical
  rw [edgeRestrict_verts, edgeRestrict_edges, Subsingleton.elim (Classical.decEq V) inferInstance,
    Subsingleton.elim (Classical.decPred _) inferInstance]
  exact Finset.biUnion_congr rfl fun _ he ↦
    (edgeRestrict_inc_of_mem (mem_edgeRestrict_edges_iff.mpr (Finset.mem_filter.mp he))).symm

private lemma biUnion_toFinset_image_sym2_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (c : Finset (Sym2 α)) :
    (c.image (Sym2.map f)).biUnion Sym2.toFinset = (c.biUnion Sym2.toFinset).image f := by
  ext b; simp only [Finset.mem_biUnion, Finset.mem_image, Sym2.mem_toFinset]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, hbp⟩
    induction p using Sym2.ind with | _ x y =>
      simp only [Sym2.map_mk, Sym2.mem_iff] at hbp
      exact hbp.elim (fun h ↦ ⟨x, ⟨s(x, y), hp, Sym2.mem_mk_left x y⟩, h.symm⟩)
        (fun h ↦ ⟨y, ⟨s(x, y), hp, Sym2.mem_mk_right x y⟩, h.symm⟩)
  · rintro ⟨a, ⟨p, hp, hap⟩, rfl⟩
    refine ⟨Sym2.map f p, ⟨p, hp, rfl⟩, ?_⟩
    induction p using Sym2.ind with | _ x y =>
      simp only [Sym2.mem_iff] at hap; rcases hap with rfl | rfl <;> simp

/-- `C : Finset (Sym2 (Finset V))` is the lifted edge-pair set of an unoriented exact cycle in
`H`. -/
def IsExactCycleSet (H : MultiHypergraph V E) (C : Finset (Sym2 (Finset V))) : Prop :=
  ∃ γ : ExactCycle H,
    C = @Finset.image (Sym2 (unifiedIndex H)) (Sym2 (Finset V)) (Classical.decEq _)
      (Sym2.map Subtype.val) γ.partPairSet

lemma isExactCycleSet_def (H : MultiHypergraph V E) (C : Finset (Sym2 (Finset V))) :
    IsExactCycleSet H C = ∃ γ : ExactCycle H,
      C = @Finset.image (Sym2 (unifiedIndex H)) (Sym2 (Finset V)) (Classical.decEq _)
        (Sym2.map Subtype.val) γ.partPairSet := by rfl

lemma isExactCycleSet_iff_exists_simpleCycle (H : MultiHypergraph V E)
    (C : Finset (Sym2 (Finset V))) :
    IsExactCycleSet H C ↔ ∃ c : Finset (Sym2 (unifiedIndex H)),
      (assocGraph H).IsSimpleCycleEdgeSet c ∧
        C = @Finset.image (Sym2 (unifiedIndex H)) (Sym2 (Finset V)) (Classical.decEq _)
          (Sym2.map Subtype.val) c := by
  classical
  exact ⟨fun ⟨γ, hC⟩ ↦ ⟨γ.partPairSet, isExactCyclePartPairSet_iff_isSimpleCycleEdgeSet.mp γ.2,
    hC⟩, fun ⟨c, hc, hC⟩ ↦ ⟨⟨c, isExactCyclePartPairSet_iff_isSimpleCycleEdgeSet.mpr hc⟩, hC⟩⟩

lemma IsExactCycleSet.three_le_card {H : MultiHypergraph V E} {C : Finset (Sym2 (Finset V))}
    (hC : IsExactCycleSet H C) : 3 ≤ #C := by
  classical
  obtain ⟨c, hc, rfl⟩ := (isExactCycleSet_iff_exists_simpleCycle H C).mp hC
  rw [Subsingleton.elim (Classical.decEq (Sym2 (Finset V))) inferInstance,
    Finset.card_image_of_injective _ (Sym2.map.injective Subtype.coe_injective)]
  exact hc.three_le_card

lemma IsExactCycleSet.card_biUnion_toFinset [DecidableEq (Finset V)]
    {H : MultiHypergraph V E} {C : Finset (Sym2 (Finset V))} (hC : IsExactCycleSet H C) :
    #(C.biUnion Sym2.toFinset) = #C := by
  classical
  obtain ⟨c, hc, rfl⟩ := (isExactCycleSet_iff_exists_simpleCycle H C).mp hC
  rw [Subsingleton.elim (Classical.decEq (Sym2 (Finset V))) inferInstance,
    Finset.card_image_of_injective _ (Sym2.map.injective Subtype.coe_injective),
    biUnion_toFinset_image_sym2_map, Finset.card_image_of_injective _ Subtype.coe_injective]
  exact hc.card_biUnion_toFinset

lemma IsExactCycleSet.of_isSubhypergraph {H' H : MultiHypergraph V E}
    (hsub : IsSubhypergraph H' H) {C : Finset (Sym2 (Finset V))}
    (hC : IsExactCycleSet H' C) : IsExactCycleSet H C := by
  classical
  obtain ⟨c', hc', rfl⟩ := (isExactCycleSet_iff_exists_simpleCycle H' C).mp hC
  obtain ⟨S₀, w', hw', hmem⟩ := hc'
  let emb := subhypergraphIndexEmb hsub
  let hom : assocGraph H' →g assocGraph H :=
    { toFun := emb
      map_rel' := fun {A B} hadj ↦ by
        rw [assocGraph_adj_iff, partAdj_iff,
          Subsingleton.elim (Classical.decEq V) inferInstance] at hadj ⊢
        obtain ⟨e, he, hinc⟩ := mem_distinctEdges_iff.mp
          (mem_distinctEdges_iff_edgeMult_pos.mpr hadj.2.2.2)
        exact ⟨(emb A).2, (emb B).2, hadj.2.2.1, Nat.succ_le_of_lt
          (mem_distinctEdges_iff_edgeMult_pos.mp (mem_distinctEdges_iff.mpr
            ⟨e, hsub.2.1 he, by rw [← hsub.2.2 he, hinc]; rfl⟩))⟩ }
  refine (isExactCycleSet_iff_exists_simpleCycle H _).mpr ⟨c'.image (Sym2.map emb),
    ⟨emb S₀, w'.map hom, hw'.map emb.injective, fun p ↦ by
      rw [Finset.mem_image, SimpleGraph.Walk.edges_map, List.mem_map]
      exact ⟨fun ⟨q, hq, hE⟩ ↦ ⟨q, (hmem q).mp hq, hE⟩,
        fun ⟨q, hq, hE⟩ ↦ ⟨q, (hmem q).mpr hq, hE⟩⟩⟩, ?_⟩
  rw [Subsingleton.elim (Classical.decEq (Sym2 (Finset V))) inferInstance, Finset.image_image]
  exact Finset.image_congr fun q _ ↦ by rw [Function.comp_apply, Sym2.map_map]; rfl

/-- Canonical carrier for an elementary subhypergraph `(H', 𝒞(H'), ℰ(H'))`: a subhypergraph
`sub : MultiHypergraph V E`, a finset `cycles` of unoriented exact cycles represented by their
lifted `Sym2 (Finset V)` edge sets, and a finset `edgeParts` of unordered $2$-partitions of
active edges. -/
@[ext]
structure ElementarySubhypergraph (V E : Type*) where
  /-- The underlying subhypergraph `H'`. -/
  sub : MultiHypergraph V E
  /-- The set `\mathcal{C}(H')` of disjoint exact cycles in `H'`. -/
  cycles : Finset (Finset (Sym2 (Finset V)))
  /-- The set `\mathcal{E}(H')` of disjoint unordered $2$-partitions of hyperedges in `H'`. -/
  edgeParts : Finset (Finset (Finset V))

namespace ElementarySubhypergraph

variable {V E : Type*}

/-- The number `c(H') = |\mathcal{C}(H')|` of exact cycle components. -/
def cycleCount (X : ElementarySubhypergraph V E) : ℕ := #X.cycles

lemma cycleCount_def (X : ElementarySubhypergraph V E) : X.cycleCount = #X.cycles := by rfl

/-- The number `e(H') = |\mathcal{E}(H')|` of $2$-partition edge components. -/
def edgeCount (X : ElementarySubhypergraph V E) : ℕ := #X.edgeParts

lemma edgeCount_def (X : ElementarySubhypergraph V E) : X.edgeCount = #X.edgeParts := by rfl

/-- The union `\mathcal{C}^*(H')` of all parts occurring in exact cycles of `X.cycles`. -/
noncomputable def cycleCoverUnion (X : ElementarySubhypergraph V E) : Finset (Finset V) :=
  let _ := Classical.decEq (Finset V)
  X.cycles.biUnion fun C ↦ C.biUnion (@Sym2.toFinset (Finset V) (Classical.decEq _))

lemma cycleCoverUnion_def (X : ElementarySubhypergraph V E) :
    X.cycleCoverUnion =
      let _ := Classical.decEq (Finset V)
      X.cycles.biUnion fun C ↦ C.biUnion (@Sym2.toFinset (Finset V) (Classical.decEq _)) := by
  rfl

@[simp, grind =]
lemma mem_cycleCoverUnion_iff {X : ElementarySubhypergraph V E} {S : Finset V} :
    S ∈ X.cycleCoverUnion ↔ ∃ C ∈ X.cycles, ∃ p ∈ C, S ∈ p := by
  classical
  rw [cycleCoverUnion_def, Subsingleton.elim (Classical.decEq (Finset V)) inferInstance]
  simp only [Finset.mem_biUnion, Sym2.mem_toFinset]

@[simp, grind =]
lemma cycleCoverUnion_empty {sub : MultiHypergraph V E} {E' : Finset (Finset (Finset V))} :
    (⟨sub, ∅, E'⟩ : ElementarySubhypergraph V E).cycleCoverUnion = ∅ := by ext S; simp

end ElementarySubhypergraph

/-- Exact literal transcription of Definition 6.1(i)--(iii) (`Part1.tex:441--448`) for a triplet
`X = (H', \mathcal{C}(H'), \mathcal{E}(H'))_q`. -/
def IsElementarySubhypergraphLiteral (H : MultiHypergraph V E) (q : ℕ)
    (X : ElementarySubhypergraph V E) : Prop :=
  let _ := Classical.decEq (Finset V)
  IsSubhypergraph X.sub H ∧ (∀ C ∈ X.cycles, IsExactCycleSet X.sub C) ∧
    (∀ ⦃C₁⦄, C₁ ∈ X.cycles → ∀ ⦃C₂⦄, C₂ ∈ X.cycles → C₁ ≠ C₂ →
      Disjoint (C₁.biUnion Sym2.toFinset) (C₂.biUnion Sym2.toFinset)) ∧
    (∀ T ∈ X.edgeParts, ∃ e ∈ X.sub.edges, T ∈ twoPartitions (X.sub.inc e)) ∧
    (∑ C ∈ X.cycles, #C) + 2 * #X.edgeParts = q ∧
    (∀ T ∈ X.edgeParts, Disjoint X.cycleCoverUnion T) ∧
    (∀ ⦃T₁⦄, T₁ ∈ X.edgeParts → ∀ ⦃T₂⦄, T₂ ∈ X.edgeParts → T₁ ≠ T₂ → Disjoint T₁ T₂)

lemma isElementarySubhypergraphLiteral_def (H : MultiHypergraph V E) (q : ℕ)
    (X : ElementarySubhypergraph V E) :
    IsElementarySubhypergraphLiteral H q X =
      (let _ := Classical.decEq (Finset V)
      IsSubhypergraph X.sub H ∧ (∀ C ∈ X.cycles, IsExactCycleSet X.sub C) ∧
        (∀ ⦃C₁⦄, C₁ ∈ X.cycles → ∀ ⦃C₂⦄, C₂ ∈ X.cycles → C₁ ≠ C₂ →
          Disjoint (C₁.biUnion Sym2.toFinset) (C₂.biUnion Sym2.toFinset)) ∧
        (∀ T ∈ X.edgeParts, ∃ e ∈ X.sub.edges, T ∈ twoPartitions (X.sub.inc e)) ∧
        (∑ C ∈ X.cycles, #C) + 2 * #X.edgeParts = q ∧
        (∀ T ∈ X.edgeParts, Disjoint X.cycleCoverUnion T) ∧
        (∀ ⦃T₁⦄, T₁ ∈ X.edgeParts → ∀ ⦃T₂⦄, T₂ ∈ X.edgeParts → T₁ ≠ T₂ → Disjoint T₁ T₂)) := by
  rfl

lemma isElementarySubhypergraphLiteral_iff [DecidableEq (Finset V)]
    {H : MultiHypergraph V E} {q : ℕ} {X : ElementarySubhypergraph V E} :
    IsElementarySubhypergraphLiteral H q X ↔
      IsSubhypergraph X.sub H ∧ (∀ C ∈ X.cycles, IsExactCycleSet X.sub C) ∧
        (∀ ⦃C₁⦄, C₁ ∈ X.cycles → ∀ ⦃C₂⦄, C₂ ∈ X.cycles → C₁ ≠ C₂ →
          Disjoint (C₁.biUnion Sym2.toFinset) (C₂.biUnion Sym2.toFinset)) ∧
        (∀ T ∈ X.edgeParts, ∃ e ∈ X.sub.edges, T ∈ twoPartitions (X.sub.inc e)) ∧
        (∑ C ∈ X.cycles, #C) + 2 * #X.edgeParts = q ∧
        (∀ T ∈ X.edgeParts, Disjoint X.cycleCoverUnion T) ∧
        (∀ ⦃T₁⦄, T₁ ∈ X.edgeParts → ∀ ⦃T₂⦄, T₂ ∈ X.edgeParts → T₁ ≠ T₂ → Disjoint T₁ T₂) := by
  classical
  rw [isElementarySubhypergraphLiteral_def,
    Subsingleton.elim (Classical.decEq (Finset V)) inferInstance]

/-- Disjointness condition (iii) in Definition 6.1 is equivalent to the literal "either in
`\mathcal{C}^*(H')` or in a unique set of `\mathcal{E}(H')`" formulation. -/
theorem disjoint_cycleCoverUnion_and_edgeParts_iff [DecidableEq (Finset V)]
    (X : ElementarySubhypergraph V E) :
    ((∀ T ∈ X.edgeParts, Disjoint X.cycleCoverUnion T) ∧
      (∀ ⦃T₁⦄, T₁ ∈ X.edgeParts → ∀ ⦃T₂⦄, T₂ ∈ X.edgeParts → T₁ ≠ T₂ → Disjoint T₁ T₂)) ↔
      ∀ S ∈ X.cycleCoverUnion ∪ X.edgeParts.biUnion id,
        (S ∈ X.cycleCoverUnion ∧ ∀ T ∈ X.edgeParts, S ∉ T) ∨
          (S ∉ X.cycleCoverUnion ∧ ∃! T, T ∈ X.edgeParts ∧ S ∈ T) := by
  refine ⟨fun ⟨hce, hee⟩ S hS ↦ ?_, fun h ↦
      ⟨fun T hT ↦ Finset.disjoint_left.mpr fun S hSc hST ↦ ?_,
       fun T₁ hT₁ T₂ hT₂ hne ↦ Finset.disjoint_left.mpr fun S hS₁ hS₂ ↦ ?_⟩⟩
  · rcases Finset.mem_union.mp hS with hSc | hSe
    · exact Or.inl ⟨hSc, fun T hT hST ↦ Finset.disjoint_left.mp (hce T hT) hSc hST⟩
    · rcases Finset.mem_biUnion.mp hSe with ⟨T, hT, hST⟩
      exact Or.inr ⟨fun hSc ↦ Finset.disjoint_left.mp (hce T hT) hSc hST,
        ⟨T, ⟨hT, hST⟩, fun T' ⟨hT', hST'⟩ ↦ by_contra fun hne ↦
          Finset.disjoint_left.mp (hee hT' hT hne) hST' hST⟩⟩
  · rcases h S (Finset.mem_union_left _ hSc) with ⟨_, hno⟩ | ⟨hnot, _⟩
    · exact hno T hT hST
    · exact hnot hSc
  · rcases h S (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨T₁, hT₁, hS₁⟩)) with
        ⟨_, hno⟩ | ⟨_, _, _, huniq⟩
    · exact hno T₁ hT₁ hS₁
    · exact hne ((huniq T₁ ⟨hT₁, hS₁⟩).trans (huniq T₂ ⟨hT₂, hS₂⟩).symm)

/-- Sharp repaired definition of an elementary $q$-subhypergraph of `H`: Definition 6.1(i)--(iii)
together with the edge-induced minimality condition used in Lemma 6.1 and Example 6.3, namely
`X.sub.edges` consists solely of edges realizing `X.cycles` or `X.edgeParts`, and `X.sub.verts`
is the union of those active edges. -/
def IsElementarySubhypergraph (H : MultiHypergraph V E) (q : ℕ)
    (X : ElementarySubhypergraph V E) : Prop :=
  let _ := Classical.decEq V; let _ := Classical.decEq (Finset V)
  IsElementarySubhypergraphLiteral H q X ∧
    (∀ e ∈ X.sub.edges,
      (∃ C ∈ X.cycles, ∃ p ∈ C, p.toFinset.biUnion id = X.sub.inc e) ∨
        (∃ T ∈ X.edgeParts, T ∈ twoPartitions (X.sub.inc e))) ∧
    X.sub.verts = X.sub.edges.biUnion X.sub.inc

lemma isElementarySubhypergraph_def (H : MultiHypergraph V E) (q : ℕ)
    (X : ElementarySubhypergraph V E) :
    IsElementarySubhypergraph H q X =
      (let _ := Classical.decEq V; let _ := Classical.decEq (Finset V)
      IsElementarySubhypergraphLiteral H q X ∧
        (∀ e ∈ X.sub.edges,
          (∃ C ∈ X.cycles, ∃ p ∈ C, p.toFinset.biUnion id = X.sub.inc e) ∨
            (∃ T ∈ X.edgeParts, T ∈ twoPartitions (X.sub.inc e))) ∧
        X.sub.verts = X.sub.edges.biUnion X.sub.inc) := by rfl

lemma isElementarySubhypergraph_iff [DecidableEq V] [DecidableEq (Finset V)]
    {H : MultiHypergraph V E} {q : ℕ} {X : ElementarySubhypergraph V E} :
    IsElementarySubhypergraph H q X ↔
      IsElementarySubhypergraphLiteral H q X ∧
        (∀ e ∈ X.sub.edges,
          (∃ C ∈ X.cycles, ∃ p ∈ C, p.toFinset.biUnion id = X.sub.inc e) ∨
            (∃ T ∈ X.edgeParts, T ∈ twoPartitions (X.sub.inc e))) ∧
        X.sub.verts = X.sub.edges.biUnion X.sub.inc := by
  classical
  rw [isElementarySubhypergraph_def, Subsingleton.elim (Classical.decEq V) inferInstance,
    Subsingleton.elim (Classical.decEq (Finset V)) inferInstance]

lemma IsElementarySubhypergraph.toLiteral {H : MultiHypergraph V E} {q : ℕ}
    {X : ElementarySubhypergraph V E} (hX : IsElementarySubhypergraph H q X) :
    IsElementarySubhypergraphLiteral H q X := hX.1

lemma IsElementarySubhypergraph.sub_eq_of_cycles_eq_of_edgeParts_eq
    {H : MultiHypergraph V E} (hH : IsSimple H) {q₁ q₂ : ℕ}
    {X₁ X₂ : ElementarySubhypergraph V E}
    (hX₁ : IsElementarySubhypergraph H q₁ X₁) (hX₂ : IsElementarySubhypergraph H q₂ X₂)
    (hc : X₁.cycles = X₂.cycles) (he : X₁.edgeParts = X₂.edgeParts) : X₁ = X₂ := by
  classical
  have hsub_of : ∀ {p₁ p₂ : ℕ} {A B : ElementarySubhypergraph V E},
      IsElementarySubhypergraph H p₁ A → IsElementarySubhypergraph H p₂ B →
      A.cycles = B.cycles → A.edgeParts = B.edgeParts → IsSubhypergraph A.sub B.sub := by
    intro p₁ p₂ A B hA hB hcyc hed
    rw [isElementarySubhypergraph_iff] at hA hB
    have hlA := isElementarySubhypergraphLiteral_iff.mp hA.1
    have hlB := isElementarySubhypergraphLiteral_iff.mp hB.1
    have hedges : A.sub.edges ⊆ B.sub.edges := fun e heA ↦ by
      rcases hA.2.1 e heA with ⟨C, hCA, p, hpC, hpinc⟩ | ⟨T, hTA, hTp⟩
      · obtain ⟨c', hc', hc'Eq⟩ :=
          (isExactCycleSet_iff_exists_simpleCycle B.sub C).mp (hlB.2.1 C (hcyc ▸ hCA))
        rw [hc'Eq, Subsingleton.elim (Classical.decEq (Sym2 (Finset V))) inferInstance,
          Finset.mem_image] at hpC
        rcases hpC with ⟨q, hq, rfl⟩
        induction q using Sym2.ind with | _ S₁ S₂ =>
          have hadj : (assocGraph B.sub).Adj S₁ S₂ := hc'.edges_subset_edgeSet hq
          rw [assocGraph_adj_iff, partAdj_iff,
            Subsingleton.elim (Classical.decEq V) inferInstance] at hadj
          obtain ⟨e', he', hinc'⟩ := mem_distinctEdges_iff.mp
            (mem_distinctEdges_iff_edgeMult_pos.mpr hadj.2.2.2)
          exact (hH.2 (hlA.1.2.1 heA) (hlB.1.2.1 he') (by
            rw [← hlA.1.2.2 heA, ← hpinc, ← hlB.1.2.2 he', hinc']
            ext x; simp [Sym2.map_mk, Sym2.mem_iff])) ▸ he'
      · obtain ⟨e', he'B, hTp'⟩ := hlB.2.2.2.1 T (hed ▸ hTA)
        rcases mem_twoPartitions_iff.mp hTp with ⟨A₁, B₁, _, _, _, hu₁, rfl⟩
        rcases mem_twoPartitions_iff.mp hTp' with ⟨A₂, B₂, _, _, _, hu₂, hT_eq⟩
        rw [Subsingleton.elim (Classical.decEq V) inferInstance] at hu₁ hu₂
        rw [Subsingleton.elim (Classical.decEq (Finset V)) inferInstance] at hT_eq
        have hbi : A₁ ∪ B₁ = A₂ ∪ B₂ := by
          simpa [Finset.biUnion_insert, Finset.biUnion_singleton] using
            congrArg (fun S : Finset (Finset V) ↦ S.biUnion id) hT_eq
        exact (hH.2 (hlA.1.2.1 heA) (hlB.1.2.1 he'B)
          (by rw [← hlA.1.2.2 heA, ← hu₁, hbi, hu₂, hlB.1.2.2 he'B])) ▸ he'B
    refine ⟨?_, hedges, fun e heA ↦ by rw [hlA.1.2.2 heA, hlB.1.2.2 (hedges heA)]⟩
    rw [hA.2.2, hB.2.2]; intro v hv; rcases Finset.mem_biUnion.mp hv with ⟨e, heA, hve⟩
    exact Finset.mem_biUnion.mpr
      ⟨e, hedges heA, by rwa [hlB.1.2.2 (hedges heA), ← hlA.1.2.2 heA]⟩
  exact ElementarySubhypergraph.ext
    (IsSubhypergraph.antisymm (hsub_of hX₁ hX₂ hc he) (hsub_of hX₂ hX₁ hc.symm he.symm)) hc he

@[simp]
lemma isElementarySubhypergraph_zero_iff {H : MultiHypergraph V E}
    {X : ElementarySubhypergraph V E} :
    IsElementarySubhypergraph H 0 X ↔ X = ⟨MultiHypergraph.empty, ∅, ∅⟩ := by
  classical
  refine ⟨fun hX ↦ ?_, fun h ↦ ?_⟩
  · rw [isElementarySubhypergraph_iff] at hX
    have hl := isElementarySubhypergraphLiteral_iff.mp hX.1
    have hsum := hl.2.2.2.2.1
    have hc0 : X.cycles = ∅ := by
      by_contra hne; obtain ⟨C, hC⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have := (hl.2.1 C hC).three_le_card
      have := Finset.single_le_sum (f := fun C' ↦ #C') (fun _ _ ↦ Nat.zero_le _) hC; omega
    have he0 : X.edgeParts = ∅ := Finset.card_eq_zero.mp (by omega)
    have hedges0 : X.sub.edges = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      rcases hX.2.1 e he with ⟨C, hC, _⟩ | ⟨T, hT, _⟩ <;> simp [hc0, he0] at *
    have hverts0 : X.sub.verts = ∅ := by rw [hX.2.2, hedges0, Finset.biUnion_empty]
    exact ElementarySubhypergraph.ext (MultiHypergraph.ext hverts0 hedges0 (funext fun e ↦ by
      rw [MultiHypergraph.empty_inc]
      exact X.sub.inc_eq_empty_of_notMem (hedges0 ▸ Finset.notMem_empty e))) hc0 he0
  · subst h; rw [isElementarySubhypergraph_iff, isElementarySubhypergraphLiteral_iff]
    refine ⟨⟨⟨Finset.empty_subset _, Finset.empty_subset _, by simp⟩, by simp, by simp, by simp,
      by simp, by simp, by simp⟩, by simp, by simp⟩

lemma not_isElementarySubhypergraph_one {H : MultiHypergraph V E}
    {X : ElementarySubhypergraph V E} : ¬ IsElementarySubhypergraph H 1 X := by
  classical
  intro hX; rw [isElementarySubhypergraph_iff] at hX
  have hl := isElementarySubhypergraphLiteral_iff.mp hX.1; have hsum := hl.2.2.2.2.1
  by_cases hc : X.cycles = ∅
  · rw [hc, Finset.sum_empty, zero_add] at hsum; omega
  · obtain ⟨C, hC⟩ := Finset.nonempty_iff_ne_empty.mpr hc
    have := (hl.2.1 C hC).three_le_card
    have := Finset.single_le_sum (f := fun C' ↦ #C') (fun _ _ ↦ Nat.zero_le _) hC; omega

/-- The finite set of all sharp elementary $q$-subhypergraphs of `H`. -/
noncomputable def elementarySubhypergraphs (H : MultiHypergraph V E) (q : ℕ) :
    Finset (ElementarySubhypergraph V E) :=
  let _ := Classical.decEq E; let _ := Classical.decEq (Finset V)
  let _ := Classical.decEq (Sym2 (Finset V))
  let _ := Classical.decEq (Finset (Sym2 (Finset V)))
  let _ := Classical.decEq (Finset (Finset V))
  let _ := Classical.decEq (ElementarySubhypergraph V E)
  let cyclePool := (allExactCycles H).image fun γ ↦ γ.partPairSet.image (Sym2.map Subtype.val)
  let partPool := H.edges.biUnion fun e ↦ twoPartitions (H.inc e)
  @Finset.filter _ (IsElementarySubhypergraph H q) (Classical.decPred _)
    ((H.edges.powerset ×ˢ (cyclePool.powerset ×ˢ partPool.powerset)).image fun t ↦
      ⟨edgeRestrict H t.1, t.2.1, t.2.2⟩)

lemma elementarySubhypergraphs_def (H : MultiHypergraph V E) (q : ℕ) :
    elementarySubhypergraphs H q =
      let _ := Classical.decEq E; let _ := Classical.decEq (Finset V)
      let _ := Classical.decEq (Sym2 (Finset V))
      let _ := Classical.decEq (Finset (Sym2 (Finset V)))
      let _ := Classical.decEq (Finset (Finset V))
      let _ := Classical.decEq (ElementarySubhypergraph V E)
      let cyclePool := (allExactCycles H).image fun γ ↦ γ.partPairSet.image (Sym2.map Subtype.val)
      let partPool := H.edges.biUnion fun e ↦ twoPartitions (H.inc e)
      @Finset.filter _ (IsElementarySubhypergraph H q) (Classical.decPred _)
        ((H.edges.powerset ×ˢ (cyclePool.powerset ×ˢ partPool.powerset)).image fun t ↦
          ⟨edgeRestrict H t.1, t.2.1, t.2.2⟩) := by rfl

@[simp, grind =]
lemma mem_elementarySubhypergraphs_iff {H : MultiHypergraph V E} {q : ℕ}
    {X : ElementarySubhypergraph V E} :
    X ∈ elementarySubhypergraphs H q ↔ IsElementarySubhypergraph H q X := by
  classical
  rw [elementarySubhypergraphs_def, Subsingleton.elim (Classical.decPred _) inferInstance,
    Subsingleton.elim (Classical.decEq E) inferInstance,
    Subsingleton.elim (Classical.decEq (Finset V)) inferInstance,
    Subsingleton.elim (Classical.decEq (Sym2 (Finset V))) inferInstance,
    Subsingleton.elim (Classical.decEq (Finset (Sym2 (Finset V)))) inferInstance,
    Subsingleton.elim (Classical.decEq (Finset (Finset V))) inferInstance,
    Subsingleton.elim (Classical.decEq (ElementarySubhypergraph V E)) inferInstance,
    Finset.mem_filter]
  refine ⟨And.right, fun hX ↦ ⟨?_, hX⟩⟩
  rw [isElementarySubhypergraph_iff] at hX
  have hl := isElementarySubhypergraphLiteral_iff.mp hX.1
  rw [Finset.mem_image]
  refine ⟨(X.sub.edges, X.cycles, X.edgeParts), Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr
    hl.1.2.1, Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr fun C hC ↦ ?_,
      Finset.mem_powerset.mpr fun T hT ↦ ?_⟩⟩, ?_⟩
  · obtain ⟨γ, hγ⟩ := IsExactCycleSet.of_isSubhypergraph hl.1 (hl.2.1 C hC)
    refine Finset.mem_image.mpr ⟨γ, Finset.mem_univ _, ?_⟩
    rw [hγ, Subsingleton.elim (Classical.decEq (Sym2 (Finset V))) inferInstance]
  · obtain ⟨e, he, hTp⟩ := hl.2.2.2.1 T hT
    exact Finset.mem_biUnion.mpr ⟨e, hl.1.2.1 he, (hl.1.2.2 he) ▸ hTp⟩
  · have hedges : (edgeRestrict H X.sub.edges).edges = X.sub.edges := by
      ext e; simp only [mem_edgeRestrict_edges_iff, and_iff_left_iff_imp]; exact fun h ↦ hl.1.2.1 h
    refine ElementarySubhypergraph.ext (MultiHypergraph.ext ?_ hedges (funext fun e ↦ ?_)) rfl rfl
    · rw [edgeRestrict_verts_eq_biUnion_inc, hedges, hX.2.2,
        Subsingleton.elim (Classical.decEq V) inferInstance]
      exact Finset.biUnion_congr rfl fun e he ↦ by
        rw [edgeRestrict_inc_of_mem (mem_edgeRestrict_edges_iff.mpr ⟨he, hl.1.2.1 he⟩),
          hl.1.2.2 he]
    · by_cases he : e ∈ X.sub.edges
      · rw [edgeRestrict_inc_of_mem (mem_edgeRestrict_edges_iff.mpr ⟨he, hl.1.2.1 he⟩),
          hl.1.2.2 he]
      · exact ((edgeRestrict H X.sub.edges).inc_eq_empty_of_notMem fun h ↦
          he (mem_edgeRestrict_edges_iff.mp h).1).trans (X.sub.inc_eq_empty_of_notMem he).symm

@[simp]
lemma elementarySubhypergraphs_zero (H : MultiHypergraph V E) :
    elementarySubhypergraphs H 0 = {⟨MultiHypergraph.empty, ∅, ∅⟩} := by
  ext X; simp [mem_elementarySubhypergraphs_iff, isElementarySubhypergraph_zero_iff]

@[simp]
lemma elementarySubhypergraphs_one (H : MultiHypergraph V E) :
    elementarySubhypergraphs H 1 = ∅ := by
  ext X; simp [mem_elementarySubhypergraphs_iff, not_isElementarySubhypergraph_one]

end SubhypergraphsAndElementary

end Papers.arxiv_2411_07214
