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

public import Papers.arxiv_2411_07214.Operations

import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum

/-!
# `g`-Vertices and Pendant-Edge Addition (Section 8, Theorem 8.1)

Formalizes `g`-vertices, vertex deletion correspondence, and Theorem 8.1 (pendant-edge addition)
of Section 8 of R. Vishnupriya and R. Rajkumar, "New matrices for spectral hypergraph theory, I"
(`arXiv:2411.07214v1`):

- `IsGVertex`: predicate asserting that no active edge containing `v` has cardinality `> 2`.
- `unifiedCharpoly_deleteVert_of_isGVertex`: when `u` is a `g`-vertex,
  `unifiedCharpoly R (deleteVert H u) = unifiedCharpolyDelete R H {singletonIndex H u hu}`.
- `addPendantEdge`, `isSimple_addPendantEdge`, `unifiedCharpoly_addPendantEdge`, and
  `unifiedCharpoly_addPendantEdge_of_isGVertex` (Theorem 8.1).

All results are proved under standard Lean axioms.

## Main declarations

- `IsGVertex`, `unifiedCharpoly_deleteVert_of_isGVertex`, `addPendantEdge`,
  `isSimple_addPendantEdge`, `unifiedCharpoly_addPendantEdge`,
  `unifiedCharpoly_addPendantEdge_of_isGVertex`.

## Source correspondence

- `Part1.tex` (`arXiv:2411.07214v1`), Section 8 (`\label{sec8}`,
  lines 760--774): `IsGVertex`, `addPendantEdge`, `unifiedCharpoly_addPendantEdge`,
  `unifiedCharpoly_addPendantEdge_of_isGVertex`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset Polynomial BigOperators Matrix

namespace Papers.arxiv_2411_07214

section Section8Extensions

/-! ### 1. `g`-Vertices and Pendant-Edge Addition (Theorem 8.1) -/

section PendantAndGVertex

variable {V E : Type*}

/-- A vertex `v` in `H : MultiHypergraph V E` is a *$g$-vertex* if no active hyperedge
`e ∈ H.edges` containing `v` has cardinality strictly greater than `2`. -/
def IsGVertex (H : MultiHypergraph V E) (v : V) : Prop :=
  ∀ ⦃e⦄, e ∈ H.edges → v ∈ H.inc e → #(H.inc e) ≤ 2

/-- Characterization of `IsGVertex`. -/
@[simp, grind =]
lemma isGVertex_iff {H : MultiHypergraph V E} {v : V} :
    IsGVertex H v ↔ ∀ ⦃e⦄, e ∈ H.edges → v ∈ H.inc e → #(H.inc e) ≤ 2 := Iff.rfl

/-- If `u` is a `g`-vertex of `H`, then deleting `u` from `H` removes precisely
`{u}` from `unifiedIndex H`. -/
lemma unifiedIndex_deleteVert_of_isGVertex {H : MultiHypergraph V E} {u : V}
    (hg : IsGVertex H u) :
    unifiedIndex (deleteVert H u) =
      @Finset.erase (Finset V) (Classical.decEq _) (unifiedIndex H) {u} := by
  classical
  rw [Subsingleton.elim (Classical.decEq (Finset V)) inferInstance]
  ext S
  rw [Finset.mem_erase, mem_unifiedIndex_iff, mem_unifiedIndex_iff]
  constructor
  · rintro (⟨v, hv, rfl⟩ | ⟨e, he, hSne, hSsub⟩)
    · rw [deleteVert_verts, Subsingleton.elim (Classical.decEq V) inferInstance,
        Finset.mem_erase] at hv
      refine ⟨fun h ↦ hv.1 (Finset.singleton_injective h), Or.inl ⟨v, hv.2, rfl⟩⟩
    · have he' := he
      rw [deleteVert_edges, Subsingleton.elim (Classical.decPred _) inferInstance,
        Finset.mem_filter] at he'
      rw [deleteVert_inc_of_mem he] at hSsub
      refine ⟨fun h ↦ ?_, Or.inr ⟨e, he'.1, hSne, hSsub⟩⟩
      exact he'.2 (hSsub.subset (h ▸ Finset.mem_singleton_self u))
  · rintro ⟨hSu, ⟨v, hv, rfl⟩ | ⟨e, he, hSne, hSsub⟩⟩
    · left
      refine ⟨v, ?_, rfl⟩
      rw [deleteVert_verts, Subsingleton.elim (Classical.decEq V) inferInstance, Finset.mem_erase]
      exact ⟨fun h ↦ hSu (congrArg (fun x ↦ ({x} : Finset V)) h), hv⟩
    · by_cases hS1 : #S = 1
      · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hS1
        have hwu : w ≠ u := fun h ↦ hSu (h ▸ rfl)
        have hwV : w ∈ H.verts := H.inc_subset_verts he (hSsub.subset (Finset.mem_singleton_self w))
        left
        refine ⟨w, ?_, rfl⟩
        rw [deleteVert_verts, Subsingleton.elim (Classical.decEq V) inferInstance, Finset.mem_erase]
        exact ⟨hwu, hwV⟩
      · right
        have hpos : 0 < #S := Finset.card_pos.mpr hSne
        have hS2 : 2 ≤ #S := by omega
        have hu_not_inc : u ∉ H.inc e := fun hu_inc ↦ by
          have hc2 := hg he hu_inc
          have hlt : #S < #(H.inc e) := Finset.card_lt_card hSsub
          omega
        have he' : e ∈ (deleteVert H u).edges := by
          rw [deleteVert_edges, Subsingleton.elim (Classical.decPred _) inferInstance,
            Finset.mem_filter]
          exact ⟨he, hu_not_inc⟩
        refine ⟨e, he', hSne, ?_⟩
        rwa [deleteVert_inc_of_mem he']

/-- For a `g`-vertex `u ∈ H.verts`, deleting `u` from `H` yields the same characteristic
polynomial as deleting `{u}` from `unifiedMatrix R H`:
`unifiedCharpoly R (deleteVert H u) = unifiedCharpolyDelete R H {singletonIndex H u hu}`. -/
theorem unifiedCharpoly_deleteVert_of_isGVertex (R : Type*) [CommRing R]
    {H : MultiHypergraph V E} {u : V} (hu : u ∈ H.verts) (hg : IsGVertex H u) :
    unifiedCharpoly R (deleteVert H u) =
      unifiedCharpolyDelete R H {singletonIndex H u hu} := by
  classical
  let a : unifiedIndex H := singletonIndex H u hu
  have hI : unifiedIndex (deleteVert H u) =
      @Finset.erase (Finset V) (Classical.decEq _) (unifiedIndex H) {u} :=
    unifiedIndex_deleteVert_of_isGVertex hg
  have hmem_erase : ∀ {S : Finset V},
      S ∈ unifiedIndex (deleteVert H u) → S ≠ {u} ∧ S ∈ unifiedIndex H := fun {S} hS ↦ by
    rw [hI, Subsingleton.elim (Classical.decEq (Finset V)) inferInstance, Finset.mem_erase] at hS
    exact hS
  let e : unifiedIndex (deleteVert H u) ≃ {S : unifiedIndex H // S ∉ ({a} : Finset _)} :=
    { toFun := fun S ↦ ⟨⟨S.1, (hmem_erase S.2).2⟩, by
        rw [Finset.mem_singleton]
        intro hEq
        exact (hmem_erase S.2).1 (congrArg Subtype.val hEq)⟩
      invFun := fun S ↦ ⟨S.1.1, by
        rw [hI, Subsingleton.elim (Classical.decEq (Finset V)) inferInstance, Finset.mem_erase]
        refine ⟨fun hEq ↦ ?_, S.1.2⟩
        have hS := S.2
        rw [Finset.mem_singleton] at hS
        exact hS (Subtype.ext hEq)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hmult : ∀ {S : Finset V}, S.Nonempty → u ∉ S →
      edgeMult (deleteVert H u) S = edgeMult H S := by
    intro S _ huS
    rw [edgeMult_def, edgeMult_def, Subsingleton.elim (Classical.decPred _) inferInstance,
      Subsingleton.elim (Classical.decPred _) inferInstance]
    refine Finset.card_bij (fun edge _ ↦ edge) (fun edge hedge ↦ ?_) (fun _ _ _ _ h ↦ h)
      (fun edge hedge ↦ ?_)
    · rcases Finset.mem_filter.mp hedge with ⟨heD, hincD⟩
      rw [deleteVert_inc_of_mem heD] at hincD
      have heD' := heD
      rw [deleteVert_edges, Subsingleton.elim (Classical.decPred _) inferInstance,
        Finset.mem_filter] at heD'
      exact Finset.mem_filter.mpr ⟨heD'.1, hincD⟩
    · rcases Finset.mem_filter.mp hedge with ⟨heH, hincH⟩
      have hu_not : u ∉ H.inc edge := fun h ↦ huS (hincH ▸ h)
      have heD : edge ∈ (deleteVert H u).edges := by
        rw [deleteVert_edges, Subsingleton.elim (Classical.decPred _) inferInstance,
          Finset.mem_filter]
        exact ⟨heH, hu_not⟩
      refine ⟨edge, Finset.mem_filter.mpr ⟨heD, ?_⟩, rfl⟩
      rwa [deleteVert_inc_of_mem heD]
  have hmat :
      (unifiedMatrix R (deleteVert H u)).reindex e e =
        unifiedMatrixDelete R H {a} := by
    ext S S'
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, unifiedMatrixDelete_apply]
    have he1 : (e.symm S).1 = S.1.1 := rfl
    have he2 : (e.symm S').1 = S'.1.1 := rfl
    have hnot_u : ∀ T : {S : unifiedIndex H // S ∉ ({a} : Finset _)}, u ∉ T.1.1 := by
      intro T hmem
      have hthis : T.1.1 ∈ unifiedIndex (deleteVert H u) := (e.symm T).2
      rcases mem_unifiedIndex_iff.mp hthis with ⟨v, hv, hv'⟩ | ⟨e', he', _, hsub'⟩
      · rw [deleteVert_verts, Subsingleton.elim (Classical.decEq V) inferInstance,
          Finset.mem_erase] at hv
        rw [hv', Finset.mem_singleton] at hmem
        exact hv.1 hmem.symm
      · have he'' := he'
        rw [deleteVert_edges, Subsingleton.elim (Classical.decPred _) inferInstance,
          Finset.mem_filter] at he''
        rw [deleteVert_inc_of_mem he'] at hsub'
        exact he''.2 (hsub'.subset hmem)
    have huS : u ∉ S.1.1 := hnot_u S
    rw [unifiedMatrix_apply, unifiedMatrix_apply,
      Subsingleton.elim (Classical.decEq (unifiedIndex (deleteVert H u))) inferInstance,
      Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance,
      Subsingleton.elim (Classical.decEq V) inferInstance]
    by_cases hSS' : S = S'
    · subst hSS'
      rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
        ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, he1]
      by_cases h1 : #S.1.1 = 1
      · rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim,
          ite_eq_left_iff.mpr fun h ↦ (h h1).elim,
          hmult (nonempty_of_mem_unifiedIndex S.1.2) huS]
      · rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
          ite_eq_right_iff.mpr fun h ↦ (h1 h).elim]
    · have hne : e.symm S ≠ e.symm S' := fun h ↦ hSS' (e.symm.injective h)
      have hne1 : S.1 ≠ S'.1 := fun h ↦ hSS' (Subtype.ext h)
      rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hne1 h).elim, he1, he2,
        Subsingleton.elim (Classical.dec (Disjoint S.1.1 S'.1.1)) inferInstance]
      by_cases hd : Disjoint S.1.1 S'.1.1
      · have huS' : u ∉ S'.1.1 := hnot_u S'
        rw [ite_eq_left_iff.mpr fun h ↦ (h hd).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hd).elim,
          hmult ((nonempty_of_mem_unifiedIndex S.1.2).mono Finset.subset_union_left)
            fun h ↦ (Finset.mem_union.mp h).elim huS huS']
      · rw [ite_eq_right_iff.mpr fun h ↦ (hd h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hd h).elim]
  rw [unifiedCharpoly_def, unifiedCharpolyDelete_def,
    Subsingleton.elim (Classical.decEq (unifiedIndex (deleteVert H u))) inferInstance,
    Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance]
  let _ : Fintype {S : unifiedIndex H // S ∉ ({a} : Finset _)} :=
    Subtype.fintype (fun S : unifiedIndex H ↦ S ∉ ({a} : Finset _))
  rw [← hmat, Matrix.charpoly_reindex e]

/-- Attaching a new pendant vertex `Unit` joined by a single new `2`-edge `{Sum.inl u, Sum.inr ()}`
to vertex `u` of `H : MultiHypergraph V E`, giving $H_{uv}$. -/
noncomputable def addPendantEdge {V E : Type*} (H : MultiHypergraph V E)
    (u : V) (hu : u ∈ H.verts) :
    MultiHypergraph (V ⊕ Unit) (E ⊕ Unit) :=
  let _ := Classical.decEq V
  let _ := Classical.decEq E
  { verts := insert (Sum.inr () : V ⊕ Unit) (H.verts.map ⟨Sum.inl, Sum.inl_injective⟩)
    edges := insert (Sum.inr () : E ⊕ Unit) (H.edges.map ⟨Sum.inl, Sum.inl_injective⟩)
    inc
      | .inl e => (H.inc e).map ⟨Sum.inl, Sum.inl_injective⟩
      | .inr () => {Sum.inl u, Sum.inr ()}
    inc_subset_verts := by
      rintro (e | ⟨⟩) he x hx
      · rw [Finset.mem_map] at hx
        rcases hx with ⟨v, hv, rfl⟩
        have heH : e ∈ H.edges := by
          rw [Finset.mem_insert] at he
          rcases he with h | h
          · exact absurd h (by simp)
          · exact (Finset.mem_map' _).mp h
        exact Finset.mem_insert_of_mem
          (Finset.mem_map.mpr ⟨v, H.inc_subset_verts heH hv, rfl⟩)
      · rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨u, hu, rfl⟩)
        · exact Finset.mem_insert_self _ _
    inc_eq_empty_of_notMem := by
      rintro (e | ⟨⟩) he
      · have heH : e ∉ H.edges := fun h ↦
          he (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨e, h, rfl⟩))
        dsimp only
        rw [H.inc_eq_empty_of_notMem heH, Finset.map_empty]
      · exact absurd (Finset.mem_insert_self _ _) he }

/-- Definitional unfolding of `addPendantEdge`. -/
lemma addPendantEdge_def (H : MultiHypergraph V E) (u : V) (hu : u ∈ H.verts) :
    (addPendantEdge H u hu).verts =
        (let _ := Classical.decEq V
        insert (Sum.inr () : V ⊕ Unit) (H.verts.map ⟨Sum.inl, Sum.inl_injective⟩)) ∧
      (addPendantEdge H u hu).edges =
        (let _ := Classical.decEq E
        insert (Sum.inr () : E ⊕ Unit) (H.edges.map ⟨Sum.inl, Sum.inl_injective⟩)) ∧
      (∀ e : E, (addPendantEdge H u hu).inc (.inl e) =
        (H.inc e).map ⟨Sum.inl, Sum.inl_injective⟩) ∧
      (addPendantEdge H u hu).inc (.inr ()) =
        (let _ := Classical.decEq V
        ({Sum.inl u, Sum.inr ()} : Finset (V ⊕ Unit))) :=
  ⟨rfl, rfl, fun _ ↦ rfl, rfl⟩

@[simp, grind =]
lemma addPendantEdge_verts (H : MultiHypergraph V E) (u : V) (hu : u ∈ H.verts) :
    (addPendantEdge H u hu).verts =
      let _ := Classical.decEq V
      insert (Sum.inr () : V ⊕ Unit) (H.verts.map ⟨Sum.inl, Sum.inl_injective⟩) := rfl

@[simp, grind =]
lemma addPendantEdge_edges (H : MultiHypergraph V E) (u : V) (hu : u ∈ H.verts) :
    (addPendantEdge H u hu).edges =
      let _ := Classical.decEq E
      insert (Sum.inr () : E ⊕ Unit) (H.edges.map ⟨Sum.inl, Sum.inl_injective⟩) := rfl

@[simp, grind =]
lemma addPendantEdge_inc_inl (H : MultiHypergraph V E) (u : V) (hu : u ∈ H.verts) (e : E) :
    (addPendantEdge H u hu).inc (.inl e) = (H.inc e).map ⟨Sum.inl, Sum.inl_injective⟩ := rfl

@[simp, grind =]
lemma addPendantEdge_inc_inr (H : MultiHypergraph V E) (u : V) (hu : u ∈ H.verts) :
    (addPendantEdge H u hu).inc (.inr ()) =
      let _ := Classical.decEq V
      ({Sum.inl u, Sum.inr ()} : Finset (V ⊕ Unit)) := rfl

/-- Adding a pendant edge preserves simplicity. -/
theorem isSimple_addPendantEdge {H : MultiHypergraph V E} (hH : IsSimple H) (u : V)
    (hu : u ∈ H.verts) : IsSimple (addPendantEdge H u hu) := by
  classical
  refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ heq ↦ ?_⟩
  · rcases e with e | ⟨⟩
    · have heH : e ∈ H.edges := by
        rw [addPendantEdge_edges, Subsingleton.elim (Classical.decEq E) inferInstance,
          Finset.mem_insert] at he
        rcases he with h | h
        · exact absurd h (by simp)
        · exact (Finset.mem_map' _).mp h
      rw [addPendantEdge_inc_inl, Finset.card_map]
      exact hH.1 heH
    · rw [addPendantEdge_inc_inr, Subsingleton.elim (Classical.decEq V) inferInstance,
        Finset.card_pair (by simp)]
  · rcases e₁ with e₁ | ⟨⟩ <;> rcases e₂ with e₂ | ⟨⟩
    · have he₁H : e₁ ∈ H.edges := by
        rw [addPendantEdge_edges] at he₁
        change Sum.inl e₁ ∈ @insert (E ⊕ Unit) _ _ (Sum.inr () : E ⊕ Unit)
          (H.edges.map ⟨Sum.inl, Sum.inl_injective⟩) at he₁
        rw [Subsingleton.elim (Classical.decEq E) inferInstance, Finset.mem_insert] at he₁
        rcases he₁ with h | h
        · exact absurd h (by simp)
        · exact (Finset.mem_map' _).mp h
      have he₂H : e₂ ∈ H.edges := by
        rw [addPendantEdge_edges] at he₂
        change Sum.inl e₂ ∈ @insert (E ⊕ Unit) _ _ (Sum.inr () : E ⊕ Unit)
          (H.edges.map ⟨Sum.inl, Sum.inl_injective⟩) at he₂
        rw [Subsingleton.elim (Classical.decEq E) inferInstance, Finset.mem_insert] at he₂
        rcases he₂ with h | h
        · exact absurd h (by simp)
        · exact (Finset.mem_map' _).mp h
      rw [addPendantEdge_inc_inl, addPendantEdge_inc_inl] at heq
      exact congrArg Sum.inl
        (hH.2 he₁H he₂H ((Finset.map_inj (f := ⟨Sum.inl, Sum.inl_injective⟩)).mp heq))
    · exfalso
      have hmem : (Sum.inr () : V ⊕ Unit) ∈ (addPendantEdge H u hu).inc (.inl e₁) := by
        rw [heq, addPendantEdge_inc_inr, Subsingleton.elim (Classical.decEq V) inferInstance]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rw [addPendantEdge_inc_inl, Finset.mem_map] at hmem
      rcases hmem with ⟨_, _, hcon⟩
      exact Sum.inl_ne_inr hcon
    · exfalso
      have hmem : (Sum.inr () : V ⊕ Unit) ∈ (addPendantEdge H u hu).inc (.inl e₂) := by
        rw [← heq, addPendantEdge_inc_inr, Subsingleton.elim (Classical.decEq V) inferInstance]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rw [addPendantEdge_inc_inl, Finset.mem_map] at hmem
      rcases hmem with ⟨_, _, hcon⟩
      exact Sum.inl_ne_inr hcon
    · rfl

private lemma mem_unifiedIndex_addPendantEdge_inl {H : MultiHypergraph V E} (u : V)
    (hu : u ∈ H.verts) {S : Finset V} (hS : S ∈ unifiedIndex H) :
    S.map ⟨Sum.inl, Sum.inl_injective⟩ ∈ unifiedIndex (addPendantEdge H u hu) := by
  classical
  rw [mem_unifiedIndex_iff] at hS ⊢
  rcases hS with ⟨v, hv, rfl⟩ | ⟨e, he, hSne, hSsub⟩
  · left
    refine ⟨Sum.inl v, ?_, Finset.map_singleton ⟨Sum.inl, Sum.inl_injective⟩ v⟩
    rw [addPendantEdge_verts, Subsingleton.elim (Classical.decEq V) inferInstance]
    exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨v, hv, rfl⟩)
  · right
    refine ⟨Sum.inl e, ?_,
      let ⟨v, hv⟩ := hSne
      ⟨Sum.inl v, Finset.mem_map.mpr ⟨v, hv, rfl⟩⟩, ?_⟩
    · rw [addPendantEdge_edges, Subsingleton.elim (Classical.decEq E) inferInstance]
      exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨e, he, rfl⟩)
    · rw [addPendantEdge_inc_inl, Finset.map_ssubset_map]
      exact hSsub

private lemma mem_unifiedIndex_addPendantEdge_inr {H : MultiHypergraph V E} (u : V)
    (hu : u ∈ H.verts) :
    ({Sum.inr ()} : Finset (V ⊕ Unit)) ∈ unifiedIndex (addPendantEdge H u hu) := by
  classical
  rw [singleton_mem_unifiedIndex_iff, addPendantEdge_verts,
    Subsingleton.elim (Classical.decEq V) inferInstance]
  exact Finset.mem_insert_self (Sum.inr () : V ⊕ Unit) _

private lemma unifiedIndex_addPendantEdge_cases {H : MultiHypergraph V E} {u : V}
    {hu : u ∈ H.verts} {T : unifiedIndex (addPendantEdge H u hu)} :
    (T.1 = {Sum.inr ()}) ∨ (∃ S ∈ unifiedIndex H, T.1 = S.map ⟨Sum.inl, Sum.inl_injective⟩) := by
  classical
  rcases mem_unifiedIndex_iff.mp T.2 with ⟨x, hx, hT⟩ | ⟨e, he, hTne, hTsub⟩
  · rcases x with v | ⟨⟩
    · right
      have hv : v ∈ H.verts := by
        rw [addPendantEdge_verts, Subsingleton.elim (Classical.decEq V) inferInstance,
          Finset.mem_insert] at hx
        rcases hx with h | h
        · exact absurd h (by simp)
        · exact (Finset.mem_map' _).mp h
      refine ⟨{v}, singleton_mem_unifiedIndex_iff.mpr hv, ?_⟩
      rw [hT, Finset.map_singleton]
      rfl
    · left; exact hT
  · rcases e with e | ⟨⟩
    · right
      have heH : e ∈ H.edges := by
        rw [addPendantEdge_edges, Subsingleton.elim (Classical.decEq E) inferInstance,
          Finset.mem_insert] at he
        rcases he with h | h
        · exact absurd h (by simp)
        · exact (Finset.mem_map' _).mp h
      rw [addPendantEdge_inc_inl] at hTsub
      let S : Finset V := T.1.toLeft
      have hS_map : T.1 = S.map ⟨Sum.inl, Sum.inl_injective⟩ := by
        ext x
        rcases x with v | ⟨⟩
        · simp [S]
        · rw [Finset.mem_map]
          refine ⟨fun hw ↦ ?_, fun ⟨_, _, h⟩ ↦ absurd h Sum.inl_ne_inr⟩
          have hw' := hTsub.subset hw
          rw [Finset.mem_map] at hw'
          rcases hw' with ⟨_, _, hcon⟩
          exact absurd hcon Sum.inl_ne_inr
      refine ⟨S, mem_unifiedIndex_iff.mpr (Or.inr ⟨e, heH, ?_, ?_⟩), hS_map⟩
      · obtain ⟨x, hx⟩ := hTne
        rw [hS_map, Finset.mem_map] at hx
        rcases hx with ⟨v, hv, _⟩
        exact ⟨v, hv⟩
      · rwa [← Finset.map_ssubset_map (f := ⟨Sum.inl, Sum.inl_injective⟩), ← hS_map]
    · rw [addPendantEdge_inc_inr, Subsingleton.elim (Classical.decEq V) inferInstance] at hTsub
      have hsub := hTsub.subset
      have hcard : #T.1 < 2 := by
        have hlt := Finset.card_lt_card hTsub
        rwa [Finset.card_pair (by simp)] at hlt
      have hpos : 0 < #T.1 := Finset.card_pos.mpr hTne
      have h1 : #T.1 = 1 := by omega
      obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp h1
      have hx_in : x ∈ ({Sum.inl u, Sum.inr ()} : Finset (V ⊕ Unit)) :=
        hsub (hx_eq ▸ Finset.mem_singleton_self x)
      rcases Finset.mem_insert.mp hx_in with rfl | hx_in
      · right
        refine ⟨{u}, singleton_mem_unifiedIndex_iff.mpr hu, ?_⟩
        rw [hx_eq, Finset.map_singleton]
        rfl
      · left
        rw [Finset.mem_singleton.mp hx_in] at hx_eq
        exact hx_eq

private noncomputable def unifiedIndexAddPendantEquiv {H : MultiHypergraph V E} (u : V)
    (hu : u ∈ H.verts) :
    unifiedIndex H ⊕ Unit ≃ unifiedIndex (addPendantEdge H u hu) where
  toFun
    | .inl S => ⟨S.1.map ⟨Sum.inl, Sum.inl_injective⟩,
        mem_unifiedIndex_addPendantEdge_inl u hu S.2⟩
    | .inr () => ⟨{Sum.inr ()}, mem_unifiedIndex_addPendantEdge_inr u hu⟩
  invFun T := by
    classical
    exact if h : T.1 = {Sum.inr ()} then .inr ()
    else .inl ⟨T.1.toLeft, by
      rcases unifiedIndex_addPendantEdge_cases (T := T) with hEq | ⟨S, hS, hT⟩
      · exact (h hEq).elim
      · have : T.1.toLeft = S := by
          ext v
          rw [Finset.mem_toLeft, hT, Finset.mem_map]
          exact ⟨fun ⟨_, hw, hwv⟩ ↦ Sum.inl.inj hwv ▸ hw, fun hv ↦ ⟨v, hv, rfl⟩⟩
        rwa [this]⟩
  left_inv x := by
    classical
    rcases x with S | ⟨⟩
    · have hne : S.1.map ⟨Sum.inl, Sum.inl_injective⟩ ≠ ({Sum.inr ()} : Finset (V ⊕ Unit)) := by
        intro heq
        obtain ⟨v, hv⟩ := nonempty_of_mem_unifiedIndex S.2
        have hv' : Sum.inl v ∈ ({Sum.inr ()} : Finset (V ⊕ Unit)) :=
          heq ▸ Finset.mem_map.mpr ⟨v, hv, rfl⟩
        rw [Finset.mem_singleton] at hv'
        exact Sum.inl_ne_inr hv'
      simp only [dite_eq_right hne]
      congr 1
      ext v
      simp
    · simp
  right_inv T := by
    classical
    by_cases h : T.1 = {Sum.inr ()}
    · simp only [dite_eq_left h]
      exact Subtype.ext h.symm
    · simp only [dite_eq_right h]
      rcases unifiedIndex_addPendantEdge_cases (T := T) with hEq | ⟨S, _, hT⟩
      · exact (h hEq).elim
      · apply Subtype.ext
        have htoleft : T.1.toLeft = S := by
          ext v
          rw [Finset.mem_toLeft, hT, Finset.mem_map]
          exact ⟨fun ⟨_, hw, hwv⟩ ↦ Sum.inl.inj hwv ▸ hw, fun hv ↦ ⟨v, hv, rfl⟩⟩
        change T.1.toLeft.map ⟨Sum.inl, Sum.inl_injective⟩ = T.1
        rw [htoleft, hT]

private noncomputable def assocGraph_addPendantEdge_iso {H : MultiHypergraph V E} (u : V)
    (hu : u ∈ H.verts) :
    assocGraph (addPendantEdge H u hu) ≃g
      SimpleGraph.bridgeJoin (assocGraph H) (⊥ : SimpleGraph Unit) (singletonIndex H u hu) () where
  toEquiv := (unifiedIndexAddPendantEquiv u hu).symm
  map_rel_iff' {T₁ T₂} := by
    classical
    let e := unifiedIndexAddPendantEquiv u hu
    change (SimpleGraph.bridgeJoin (assocGraph H) (⊥ : SimpleGraph Unit)
        (singletonIndex H u hu) ()).Adj (e.symm T₁) (e.symm T₂) ↔
      (assocGraph (addPendantEdge H u hu)).Adj T₁ T₂
    have he1 : T₁ = e (e.symm T₁) := (e.apply_symm_apply T₁).symm
    have he2 : T₂ = e (e.symm T₂) := (e.apply_symm_apply T₂).symm
    conv_rhs => rw [he1, he2]
    rcases e.symm T₁ with S₁ | ⟨⟩ <;> rcases e.symm T₂ with S₂ | ⟨⟩
    · simp only [SimpleGraph.bridgeJoin_adj_inl_inl, assocGraph_adj_iff, partAdj_iff]
      have hdj : Disjoint (e (.inl S₁)).1 (e (.inl S₂)).1 ↔ Disjoint S₁.1 S₂.1 :=
        Finset.disjoint_map _
      have hun : (let _ := Classical.decEq (V ⊕ Unit); (e (.inl S₁)).1 ∪ (e (.inl S₂)).1) =
          (let _ := Classical.decEq V; S₁.1 ∪ S₂.1).map ⟨Sum.inl, Sum.inl_injective⟩ := by
        rw [Subsingleton.elim (Classical.decEq (V ⊕ Unit)) inferInstance,
          Subsingleton.elim (Classical.decEq V) inferInstance]
        change S₁.1.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
            S₂.1.map ⟨Sum.inl, Sum.inl_injective⟩ = _
        rw [Finset.map_union]
      have hmult :
          edgeMult (addPendantEdge H u hu)
              ((let _ := Classical.decEq V; S₁.1 ∪ S₂.1).map ⟨Sum.inl, Sum.inl_injective⟩) =
            edgeMult H (let _ := Classical.decEq V; S₁.1 ∪ S₂.1) := by
        rw [edgeMult_def, edgeMult_def, Subsingleton.elim (Classical.decPred _) inferInstance,
          Subsingleton.elim (Classical.decPred _) inferInstance]
        have hinr_not : ∀ {A : Finset V},
            (Sum.inr () : V ⊕ Unit) ∉ A.map ⟨Sum.inl, Sum.inl_injective⟩ := by
          intro A hmem
          rw [Finset.mem_map] at hmem
          rcases hmem with ⟨_, _, hcon⟩
          exact Sum.inl_ne_inr hcon
        refine Finset.card_bij (fun edge hedge ↦ by
            rcases Finset.mem_filter.mp hedge with ⟨_, hinc⟩
            rcases edge with edge | ⟨⟩
            · exact edge
            · exfalso
              rw [addPendantEdge_inc_inr, Subsingleton.elim (Classical.decEq V) inferInstance]
                at hinc
              exact hinr_not (hinc ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          (fun edge hedge ↦ ?_) (fun e₁ he₁ e₂ he₂ h ↦ ?_) (fun edge hedge ↦ ?_)
        · rcases Finset.mem_filter.mp hedge with ⟨heE, hinc⟩
          rcases edge with edge | ⟨⟩
          · rw [addPendantEdge_edges, Subsingleton.elim (Classical.decEq E) inferInstance,
              Finset.mem_insert] at heE
            have heH : edge ∈ H.edges := by
              rcases heE with h | h
              · exact absurd h (by simp)
              · exact (Finset.mem_map' _).mp h
            rw [addPendantEdge_inc_inl] at hinc
            exact Finset.mem_filter.mpr
              ⟨heH, (Finset.map_inj (f := ⟨Sum.inl, Sum.inl_injective⟩)).mp hinc⟩
          · exfalso
            rw [addPendantEdge_inc_inr, Subsingleton.elim (Classical.decEq V) inferInstance]
              at hinc
            exact hinr_not (hinc ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        · rcases Finset.mem_filter.mp he₁ with ⟨_, hinc₁⟩
          rcases Finset.mem_filter.mp he₂ with ⟨_, hinc₂⟩
          rcases e₁ with a₁ | ⟨⟩ <;> rcases e₂ with a₂ | ⟨⟩
          · exact congrArg Sum.inl h
          · exfalso
            rw [addPendantEdge_inc_inr, Subsingleton.elim (Classical.decEq V) inferInstance]
              at hinc₂
            exact hinr_not (hinc₂ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          · exfalso
            rw [addPendantEdge_inc_inr, Subsingleton.elim (Classical.decEq V) inferInstance]
              at hinc₁
            exact hinr_not (hinc₁ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          · rfl
        · rcases Finset.mem_filter.mp hedge with ⟨heH, hincH⟩
          refine ⟨Sum.inl edge, Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
          · rw [addPendantEdge_edges, Subsingleton.elim (Classical.decEq E) inferInstance]
            exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨edge, heH, rfl⟩)
          · rw [addPendantEdge_inc_inl, hincH]
      have hgoal :
          (S₁.1 ∈ unifiedIndex H ∧ S₂.1 ∈ unifiedIndex H ∧ Disjoint S₁.1 S₂.1 ∧
              1 ≤ edgeMult H (let _ := Classical.decEq V; S₁.1 ∪ S₂.1)) ↔
            ((e (.inl S₁)).1 ∈ unifiedIndex (addPendantEdge H u hu) ∧
              (e (.inl S₂)).1 ∈ unifiedIndex (addPendantEdge H u hu) ∧
              Disjoint (e (.inl S₁)).1 (e (.inl S₂)).1 ∧
              1 ≤ edgeMult (addPendantEdge H u hu)
                (let _ := Classical.decEq (V ⊕ Unit); (e (.inl S₁)).1 ∪ (e (.inl S₂)).1)) := by
        rw [hun, hmult, hdj]
        exact ⟨fun ⟨_, _, h3, h4⟩ ↦ ⟨(e (.inl S₁)).2, (e (.inl S₂)).2, h3, h4⟩,
          fun ⟨_, _, h3, h4⟩ ↦ ⟨S₁.2, S₂.2, h3, h4⟩⟩
      exact hgoal
    · simp only [SimpleGraph.bridgeJoin_adj_inl_inr, and_true, assocGraph_adj_iff, partAdj_iff]
      constructor
      · rintro rfl
        refine ⟨(e (.inl (singletonIndex H u hu))).2, (e (.inr ())).2, ?_, ?_⟩
        · change Disjoint (({u} : Finset V).map ⟨Sum.inl, Sum.inl_injective⟩) {Sum.inr ()}
          simp
        · rw [Subsingleton.elim (Classical.decEq (V ⊕ Unit)) inferInstance]
          apply Nat.succ_le_of_lt
          rw [← mem_distinctEdges_iff_edgeMult_pos, mem_distinctEdges_iff]
          refine ⟨Sum.inr (), ?_, ?_⟩
          · rw [addPendantEdge_edges, Subsingleton.elim (Classical.decEq E) inferInstance]
            exact Finset.mem_insert_self (Sum.inr () : E ⊕ Unit) _
          · rw [addPendantEdge_inc_inr, Subsingleton.elim (Classical.decEq V) inferInstance]
            change ({Sum.inl u, Sum.inr ()} : Finset (V ⊕ Unit)) =
              (({u} : Finset V).map ⟨Sum.inl, Sum.inl_injective⟩) ∪ {Sum.inr ()}
            rw [Finset.map_singleton]
            ext x; simp
      · rintro ⟨_, _, _, hm⟩
        have hmpos : 0 < edgeMult (addPendantEdge H u hu)
            (let _ := Classical.decEq (V ⊕ Unit); (e (.inl S₁)).1 ∪ (e (.inr ())).1) := hm
        obtain ⟨edge, _, hinc⟩ :=
          mem_distinctEdges_iff.mp (mem_distinctEdges_iff_edgeMult_pos.mpr hmpos)
        rw [Subsingleton.elim (Classical.decEq (V ⊕ Unit)) inferInstance] at hinc
        rcases edge with edge | ⟨⟩
        · exfalso
          have hmem : (Sum.inr () : V ⊕ Unit) ∈ (addPendantEdge H u hu).inc (.inl edge) := by
            rw [hinc]
            exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
          rw [addPendantEdge_inc_inl, Finset.mem_map] at hmem
          rcases hmem with ⟨_, _, hcon⟩
          exact Sum.inl_ne_inr hcon
        · rw [addPendantEdge_inc_inr, Subsingleton.elim (Classical.decEq V) inferInstance] at hinc
          apply Subtype.ext
          change S₁.1 = {u}
          have hsub : S₁.1.map ⟨Sum.inl, Sum.inl_injective⟩ ⊆ {Sum.inl u, Sum.inr ()} :=
            hinc ▸ Finset.subset_union_left
          have h1 : S₁.1 ⊆ {u} := by
            intro v hv
            have hv' := hsub (Finset.mem_map.mpr ⟨v, hv, rfl⟩)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
            rcases hv' with h | h
            · exact Finset.mem_singleton.mpr (Sum.inl.inj h)
            · exact absurd h Sum.inl_ne_inr
          exact (Finset.subset_singleton_iff.mp h1).resolve_left
            (nonempty_of_mem_unifiedIndex S₁.2).ne_empty
    · simp only [SimpleGraph.bridgeJoin_adj_inr_inl, and_true, assocGraph_adj_iff, partAdj_iff]
      constructor
      · rintro rfl
        refine ⟨(e (.inr ())).2, (e (.inl (singletonIndex H u hu))).2, ?_, ?_⟩
        · change Disjoint ({Sum.inr ()} : Finset (V ⊕ Unit))
            (({u} : Finset V).map ⟨Sum.inl, Sum.inl_injective⟩)
          simp
        · rw [Subsingleton.elim (Classical.decEq (V ⊕ Unit)) inferInstance]
          apply Nat.succ_le_of_lt
          rw [← mem_distinctEdges_iff_edgeMult_pos, mem_distinctEdges_iff]
          refine ⟨Sum.inr (), ?_, ?_⟩
          · rw [addPendantEdge_edges, Subsingleton.elim (Classical.decEq E) inferInstance]
            exact Finset.mem_insert_self (Sum.inr () : E ⊕ Unit) _
          · rw [addPendantEdge_inc_inr, Subsingleton.elim (Classical.decEq V) inferInstance]
            change ({Sum.inl u, Sum.inr ()} : Finset (V ⊕ Unit)) =
              {Sum.inr ()} ∪ (({u} : Finset V).map ⟨Sum.inl, Sum.inl_injective⟩)
            rw [Finset.map_singleton]
            ext x; simp [or_comm]
      · rintro ⟨_, _, _, hm⟩
        have hmpos : 0 < edgeMult (addPendantEdge H u hu)
            (let _ := Classical.decEq (V ⊕ Unit); (e (.inr ())).1 ∪ (e (.inl S₂)).1) := hm
        obtain ⟨edge, _, hinc⟩ :=
          mem_distinctEdges_iff.mp (mem_distinctEdges_iff_edgeMult_pos.mpr hmpos)
        rw [Subsingleton.elim (Classical.decEq (V ⊕ Unit)) inferInstance] at hinc
        rcases edge with edge | ⟨⟩
        · exfalso
          have hmem : (Sum.inr () : V ⊕ Unit) ∈ (addPendantEdge H u hu).inc (.inl edge) := by
            rw [hinc]
            exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
          rw [addPendantEdge_inc_inl, Finset.mem_map] at hmem
          rcases hmem with ⟨_, _, hcon⟩
          exact Sum.inl_ne_inr hcon
        · rw [addPendantEdge_inc_inr, Subsingleton.elim (Classical.decEq V) inferInstance] at hinc
          apply Subtype.ext
          change S₂.1 = {u}
          have hsub : S₂.1.map ⟨Sum.inl, Sum.inl_injective⟩ ⊆ {Sum.inl u, Sum.inr ()} :=
            hinc ▸ Finset.subset_union_right
          have h1 : S₂.1 ⊆ {u} := by
            intro v hv
            have hv' := hsub (Finset.mem_map.mpr ⟨v, hv, rfl⟩)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
            rcases hv' with h | h
            · exact Finset.mem_singleton.mpr (Sum.inl.inj h)
            · exact absurd h Sum.inl_ne_inr
          exact (Finset.subset_singleton_iff.mp h1).resolve_left
            (nonempty_of_mem_unifiedIndex S₂.2).ne_empty
    · simp only [SimpleGraph.bridgeJoin_adj_inr_inr, SimpleGraph.bot_adj, false_iff]
      intro h
      exact not_partAdj_self h

private lemma charpoly_induce_adjMatrix_eq_of_inst {α R : Type*} [CommRing R]
    (G : SimpleGraph α) {s : Set α}
    (f₁ f₂ : Fintype s) (d₁ d₂ : DecidableEq s) (r₁ r₂ : DecidableRel (G.induce s).Adj) :
    (@Matrix.charpoly R _ s d₁ f₁ (@SimpleGraph.adjMatrix R s (G.induce s) r₁ _ _)) =
      (@Matrix.charpoly R _ s d₂ f₂ (@SimpleGraph.adjMatrix R s (G.induce s) r₂ _ _)) := by
  cases Subsingleton.elim f₁ f₂
  cases Subsingleton.elim d₁ d₂
  cases Subsingleton.elim r₁ r₂
  rfl

/-- **Theorem 8.1 (`Part1.tex`, lines 763--774), first part**: attaching a pendant edge at `u`
to a simple hypergraph `H` satisfies
`unifiedCharpoly R (addPendantEdge H u hu) = Polynomial.X * unifiedCharpoly R H -
  unifiedCharpolyDelete R H {singletonIndex H u hu}`. -/
theorem unifiedCharpoly_addPendantEdge (R : Type*) [CommRing R] {H : MultiHypergraph V E}
    (hH : IsSimple H) (u : V) (hu : u ∈ H.verts) :
    unifiedCharpoly R (addPendantEdge H u hu) =
      Polynomial.X * unifiedCharpoly R H - unifiedCharpolyDelete R H {singletonIndex H u hu} := by
  classical
  have hS : IsSimple (addPendantEdge H u hu) := isSimple_addPendantEdge hH u hu
  let _ := Classical.decRel (assocGraph (addPendantEdge H u hu)).Adj
  let _ := Classical.decRel (assocGraph H).Adj
  let _ : Fintype ↑({v : unifiedIndex H | v ≠ singletonIndex H u hu} : Set (unifiedIndex H)) :=
    Subtype.fintype _
  let _ : DecidableRel
      ((assocGraph H).induce {v : unifiedIndex H | v ≠ singletonIndex H u hu}).Adj :=
    Classical.decRel _
  let _ : Fintype ↑({w : Unit | w ≠ ()} : Set Unit) := Subtype.fintype _
  let _ : DecidableRel ((⊥ : SimpleGraph Unit).induce {w : Unit | w ≠ ()}).Adj :=
    Classical.decRel _
  have hL : ((assocGraph (addPendantEdge H u hu)).adjMatrix R).charpoly =
      unifiedCharpoly R (addPendantEdge H u hu) := by
    have h := charpoly_assocGraph_eq_unifiedCharpoly R hS
    rwa [Subsingleton.elim (Classical.decEq (unifiedIndex (addPendantEdge H u hu))) inferInstance]
      at h
  let iso := assocGraph_addPendantEdge_iso u hu
  have hbridge := SimpleGraph.charpoly_adjMatrix_bridgeJoin (R := R)
    (assocGraph H) (⊥ : SimpleGraph Unit) (singletonIndex H u hu) ()
  have hG : ((assocGraph H).adjMatrix R).charpoly = unifiedCharpoly R H := by
    have h := charpoly_assocGraph_eq_unifiedCharpoly R hH
    rwa [Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance] at h
  have hUnit : ((⊥ : SimpleGraph Unit).adjMatrix R).charpoly = Polynomial.X :=
    SimpleGraph.charpoly_adjMatrix_of_unique (⊥ : SimpleGraph Unit) R
  have hUnitDel :
      (((⊥ : SimpleGraph Unit).induce {w : Unit | w ≠ ()}).adjMatrix R).charpoly = 1 := by
    have hEmpty : IsEmpty ↑({w : Unit | w ≠ ()} : Set Unit) :=
      ⟨fun ⟨w, hw⟩ ↦ hw (Subsingleton.elim w ())⟩
    let G0 := (⊥ : SimpleGraph Unit).induce {w : Unit | w ≠ ()}
    change (G0.adjMatrix R).charpoly = 1
    exact SimpleGraph.charpoly_adjMatrix_of_isEmpty G0 R
  have hGdel := charpoly_induce_ne_assocGraph_eq_unifiedCharpolyDelete R hH (singletonIndex H u hu)
  have hiso := iso.charpoly_adjMatrix_eq R
  rw [hL, hbridge, hG, hUnit] at hiso
  rw [(charpoly_induce_adjMatrix_eq_of_inst (assocGraph H) _ _ _ _ _ _).trans hGdel,
    (charpoly_induce_adjMatrix_eq_of_inst (⊥ : SimpleGraph Unit) _ _ _ _ _ _).trans hUnitDel]
    at hiso
  rw [hiso]
  ring

/-- **Theorem 8.1 (`Part1.tex`, lines 766--767), `g`-vertex specialization**: if `u` is a
`g`-vertex of the simple hypergraph `H`, then
`unifiedCharpoly R (addPendantEdge H u hu) = Polynomial.X * unifiedCharpoly R H -
  unifiedCharpoly R (deleteVert H u)`. -/
theorem unifiedCharpoly_addPendantEdge_of_isGVertex (R : Type*) [CommRing R]
    {H : MultiHypergraph V E} (hH : IsSimple H) {u : V} (hu : u ∈ H.verts)
    (hg : IsGVertex H u) :
    unifiedCharpoly R (addPendantEdge H u hu) =
      Polynomial.X * unifiedCharpoly R H - unifiedCharpoly R (deleteVert H u) := by
  rw [unifiedCharpoly_addPendantEdge R hH u hu, unifiedCharpoly_deleteVert_of_isGVertex R hu hg]

end PendantAndGVertex

end Section8Extensions

end Papers.arxiv_2411_07214
