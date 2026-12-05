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

public import Papers.arxiv_2411_07214.OperationsAttachDefs

import PaperLib.Combinatorics.SimpleGraph.DistinctEigenvalues

/-!
# Unified Index Decomposition and Part Adjacency for Edge Attachment (Section 8)

Develops the disjoint-$K_2$ graph spectrum, subset-complement combinatorics on `X = S ∪ {u, v}`,
unified-index classification, and `PartAdj` characterizations for `attachEdge H u v S`, used in
the proof of Section 8 Theorem 8.3 of R. Vishnupriya and R. Rajkumar, "New matrices for spectral
hypergraph theory, I" (`arXiv:2411.07214v1`).

All results are proved under standard Lean axioms.

## Main declarations

- `disjointK2Graph`, `charpoly_disjointK2Graph`.
- `attachX`, `attachCompl`, `attachErase`, `attachP₃`, `attachK2Set`, `attachK1Set`,
  `card_attachK2Set`, `card_attachK1Set`.
- `mem_unifiedIndex_attachEdge_inl`, `mem_unifiedIndex_attachEdge_of_ssubset`,
  `unifiedIndex_attachEdge_mem_cases`, `partAdj_attachEdge_inl_inl`,
  `partAdj_attachEdge_of_not_old`, `attachK2_not_mem_inl_of_notMem`.

## Source correspondence

- `Part1.tex` (`arXiv:2411.07214v1`), Section 8 (`\label{sec8}`,
  lines 799--864): subsets of `X = S ∪ {u, v}` and `K_2` components in `G_{H'}`.

## Formalization Notes

None in the index decomposition; Theorem 8.3(i)--(ii) errata are proved in `OperationsAttach.lean`.
-/

public section

open scoped Finset Polynomial BigOperators Matrix

namespace Papers.arxiv_2411_07214

section Section8AttachIdx

/-! ### 1. Disjoint `K₂` Graph and Subset-Complement Combinatorics on `X = S ∪ {u, v}` -/

/-- Disjoint union of `Fintype.card ι` copies of `K₂` on `ι × Fin 2`. -/
def disjointK2Graph (ι : Type*) : SimpleGraph (ι × Fin 2) where
  Adj p q := p.1 = q.1 ∧ p.2 ≠ q.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

/-- Definitional unfolding of `disjointK2Graph`. -/
lemma disjointK2Graph_def (ι : Type*) :
    disjointK2Graph ι =
      { Adj := fun p q ↦ p.1 = q.1 ∧ p.2 ≠ q.2
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.2 rfl⟩ } := by rfl

/-- Characterization of adjacency in `disjointK2Graph ι`. -/
@[simp, grind =]
lemma disjointK2Graph_adj_iff {ι : Type*} (p q : ι × Fin 2) :
    (disjointK2Graph ι).Adj p q ↔ p.1 = q.1 ∧ p.2 ≠ q.2 := Iff.rfl

/-- Decidable adjacency instance for `disjointK2Graph ι`. -/
instance instDecidableRelDisjointK2GraphAdj {ι : Type*} [DecidableEq ι] :
    DecidableRel (disjointK2Graph ι).Adj :=
  fun p q ↦ decidable_of_iff (p.1 = q.1 ∧ p.2 ≠ q.2) (disjointK2Graph_adj_iff p q).symm

/-- Characteristic polynomial of `disjointK2Graph ι` is `(X ^ 2 - 1) ^ Fintype.card ι`. -/
theorem charpoly_disjointK2Graph {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [DecidableRel (disjointK2Graph ι).Adj] :
    ((disjointK2Graph ι).adjMatrix R).charpoly = (Polynomial.X ^ 2 - 1) ^ Fintype.card ι := by
  let e : (Σ _ : ι, Fin 2) ≃ ι × Fin 2 := Equiv.sigmaEquivProd ι (Fin 2)
  have hmat : ((disjointK2Graph ι).adjMatrix R).reindex e.symm e.symm =
      Matrix.blockDiagonal' (fun (_ : ι) ↦ (SimpleGraph.pathGraph 2).adjMatrix R) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    change ((disjointK2Graph ι).adjMatrix R) (i, a) (j, b) = _
    rw [SimpleGraph.adjMatrix_apply]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.blockDiagonal'_apply_eq]
      fin_cases a <;> fin_cases b <;>
        simp [disjointK2Graph_adj_iff, SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj]
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hij]
      simp [disjointK2Graph_adj_iff, hij]
  rw [← Matrix.charpoly_reindex e.symm, hmat, Matrix.charpoly_blockDiagonal',
    SimpleGraph.charpoly_adjMatrix_pathGraph_two]
  simp

/-- The attached hyperedge vertex set `X = {u, v} ∪ S` inside `V ⊕ W`. -/
noncomputable def attachX {V W : Type*} (u v : V) (S : Finset W) : Finset (V ⊕ W) :=
  let _ := Classical.decEq V
  let _ := Classical.decEq W
  ({u, v} : Finset V).map (attachInl V W) ∪ S.map (attachInr V W)

/-- Definitional unfolding of `attachX`. -/
lemma attachX_def {V W : Type*} (u v : V) (S : Finset W) :
    attachX u v S =
      (let _ := Classical.decEq V
      let _ := Classical.decEq W
      ({u, v} : Finset V).map (attachInl V W) ∪ S.map (attachInr V W)) := by rfl

/-- The new hyperedge `.inr ()` in `attachEdge H u v S` has incidence `attachX u v S`. -/
lemma attachEdge_inc_inr_eq_attachX {V E W : Type*} (H : MultiHypergraph V E)
    (u v : V) (S : Finset W) : (attachEdge H u v S).inc (.inr ()) = attachX u v S := by
  rw [attachEdge_inc_inr, attachX_def]

/-- Complement `X \ T` within `attachX u v S`. -/
noncomputable def attachCompl {V W : Type*} (u v : V) (S : Finset W)
    (T : Finset (V ⊕ W)) : Finset (V ⊕ W) :=
  @SDiff.sdiff (Finset (V ⊕ W)) (@Finset.instSDiff _ (Classical.decEq _)) (attachX u v S) T

/-- Expression of `attachCompl` via `[DecidableEq (V ⊕ W)]`. -/
lemma attachCompl_eq {V W : Type*} [DecidableEq (V ⊕ W)] (u v : V) (S : Finset W)
    (T : Finset (V ⊕ W)) : attachCompl u v S T = attachX u v S \ T := by
  dsimp only [attachCompl]
  rw [Subsingleton.elim (Classical.decEq (V ⊕ W)) inferInstance]

/-- Involution `attachCompl u v S (attachCompl u v S T) = T` for subsets `T ⊆ attachX u v S`. -/
lemma attachCompl_attachCompl {V W : Type*} {u v : V} {S : Finset W}
    {T : Finset (V ⊕ W)} (hT : T ⊆ attachX u v S) :
    attachCompl u v S (attachCompl u v S T) = T := by
  classical
  rw [attachCompl_eq, attachCompl_eq, Finset.sdiff_sdiff_eq_self hT]

/-- Removing `.inl x` from `attachX u v S`. -/
noncomputable def attachErase {V W : Type*} (u v : V) (S : Finset W) (x : V) :
    Finset (V ⊕ W) :=
  @Finset.erase (V ⊕ W) (Classical.decEq _) (attachX u v S) (.inl x)

/-- Definitional unfolding of `attachErase`. -/
lemma attachErase_def {V W : Type*} (u v : V) (S : Finset W) (x : V) :
    attachErase u v S x =
      @Finset.erase (V ⊕ W) (Classical.decEq _) (attachX u v S) (.inl x) := by rfl

/-- The embedded new vertex set `S` inside `V ⊕ W`. -/
def attachP₃ (V : Type*) {W : Type*} (S : Finset W) : Finset (V ⊕ W) :=
  S.map (attachInr V W)

/-- Definitional unfolding of `attachP₃`. -/
lemma attachP₃_def (V : Type*) {W : Type*} (S : Finset W) :
    attachP₃ V S = S.map (attachInr V W) := by rfl

/-- Membership characterization for `attachX u v S`. -/
lemma mem_attachX_iff {V W : Type*} {u v : V} {S : Finset W} {z : V ⊕ W} :
    z ∈ attachX u v S ↔ z = .inl u ∨ z = .inl v ∨ ∃ w ∈ S, z = .inr w := by
  classical
  dsimp only [attachX]
  rw [Subsingleton.elim (Classical.decEq V) inferInstance,
    Subsingleton.elim (Classical.decEq W) inferInstance]
  simp only [Finset.mem_union, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton,
    attachInl_apply, attachInr_apply]
  constructor
  · rintro (⟨x, rfl | rfl, rfl⟩ | ⟨w, hw, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨w, hw, rfl⟩)
  · rintro (rfl | rfl | ⟨w, hw, rfl⟩)
    · exact Or.inl ⟨u, Or.inl rfl, rfl⟩
    · exact Or.inl ⟨v, Or.inr rfl, rfl⟩
    · exact Or.inr ⟨w, hw, rfl⟩

/-- `.inl u` belongs to `attachX u v S`. -/
lemma inl_u_mem_attachX {V W : Type*} (u v : V) (S : Finset W) :
    (.inl u : V ⊕ W) ∈ attachX u v S := mem_attachX_iff.mpr (Or.inl rfl)

/-- `.inl v` belongs to `attachX u v S`. -/
lemma inl_v_mem_attachX {V W : Type*} (u v : V) (S : Finset W) :
    (.inl v : V ⊕ W) ∈ attachX u v S := mem_attachX_iff.mpr (Or.inr (Or.inl rfl))

/-- `.inr w` belongs to `attachX u v S` whenever `w ∈ S`. -/
lemma inr_mem_attachX {V W : Type*} (u v : V) {S : Finset W} {w : W} (hw : w ∈ S) :
    (.inr w : V ⊕ W) ∈ attachX u v S := mem_attachX_iff.mpr (Or.inr (Or.inr ⟨w, hw, rfl⟩))

/-- Membership characterization for `attachErase u v S x`. -/
lemma mem_attachErase_iff {V W : Type*} {u v : V} {S : Finset W} {x : V} {z : V ⊕ W} :
    z ∈ attachErase u v S x ↔ z ≠ .inl x ∧ z ∈ attachX u v S := by
  classical
  dsimp only [attachErase]
  rw [Subsingleton.elim (Classical.decEq (V ⊕ W)) inferInstance, Finset.mem_erase]

/-- Membership characterization for `attachP₃ V S`. -/
lemma mem_attachP₃_iff {V W : Type*} {S : Finset W} {z : V ⊕ W} :
    z ∈ attachP₃ V S ↔ ∃ w ∈ S, z = .inr w := by
  simp only [attachP₃, Finset.mem_map, attachInr_apply]
  exact ⟨fun ⟨w, hw, h⟩ ↦ ⟨w, hw, h.symm⟩, fun ⟨w, hw, h⟩ ↦ ⟨w, hw, h.symm⟩⟩

/-- `attachErase u v S x` is a proper subset of `attachX u v S` when `.inl x ∈ attachX u v S`. -/
lemma attachErase_ssubset {V W : Type*} {u v : V} {S : Finset W} {x : V}
    (hx : (.inl x : V ⊕ W) ∈ attachX u v S) : attachErase u v S x ⊂ attachX u v S := by
  classical
  rw [Finset.ssubset_iff_subset_ne]
  exact ⟨fun _ hz ↦ (mem_attachErase_iff.mp hz).2,
    fun h ↦ (mem_attachErase_iff.mp (h ▸ hx)).1 rfl⟩

/-- `attachP₃ V S` is a proper subset of `attachX u v S`. -/
lemma attachP₃_ssubset {V W : Type*} (u v : V) (S : Finset W) :
    attachP₃ V S ⊂ attachX u v S := by
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun _ hz ↦ ?_, fun h ↦ ?_⟩
  · rcases mem_attachP₃_iff.mp hz with ⟨w, hw, rfl⟩
    exact inr_mem_attachX u v hw
  · rcases mem_attachP₃_iff.mp (h ▸ inl_u_mem_attachX u v S) with ⟨_, _, hcon⟩
    exact Sum.inl_ne_inr hcon

/-- Distinct `x ≠ y` with `.inl y ∈ attachX u v S` give distinct `attachErase` sets. -/
lemma attachErase_ne_of_ne {V W : Type*} {u v : V} {S : Finset W} {x y : V}
    (hxy : x ≠ y) (hy : (.inl y : V ⊕ W) ∈ attachX u v S) :
    attachErase u v S x ≠ attachErase u v S y := fun h ↦
  (mem_attachErase_iff.mp (h ▸ mem_attachErase_iff.mpr
    ⟨fun hcon ↦ hxy (Sum.inl.inj hcon).symm, hy⟩)).1 rfl

/-- `attachErase u v S x` is distinct from `attachP₃ V S` when `.inl y ∈ attachX u v S` for
`x ≠ y`. -/
lemma attachErase_ne_attachP₃ {V W : Type*} {u v : V} {S : Finset W} {x y : V}
    (hxy : x ≠ y) (hy : (.inl y : V ⊕ W) ∈ attachX u v S) :
    attachErase u v S x ≠ attachP₃ V S := fun h ↦ by
  rcases mem_attachP₃_iff.mp (h ▸ mem_attachErase_iff.mpr
    ⟨fun hcon ↦ hxy (Sum.inl.inj hcon).symm, hy⟩) with ⟨_, _, hcon⟩
  exact Sum.inl_ne_inr hcon

/-- Complement of `attachErase u v S x` in `attachX u v S` is `{.inl x}`. -/
lemma attachCompl_attachErase {V W : Type*} {u v : V} {S : Finset W} {x : V}
    (hx : (.inl x : V ⊕ W) ∈ attachX u v S) :
    attachCompl u v S (attachErase u v S x) = {.inl x} := by
  classical
  rw [attachCompl_eq]
  ext z
  rw [Finset.mem_sdiff, mem_attachErase_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hz, h⟩ ↦ by_contra fun hne ↦ h ⟨hne, hz⟩, ?_⟩
  rintro rfl
  exact ⟨hx, fun h1 ↦ h1.1 rfl⟩

/-- Complement of `attachErase u v S x` in `attachX u v S` expressed as `({x} : Finset V).map`. -/
lemma attachCompl_attachErase_eq_map {V W : Type*} {u v : V} {S : Finset W} {x : V}
    (hx : (.inl x : V ⊕ W) ∈ attachX u v S) :
    attachCompl u v S (attachErase u v S x) = ({x} : Finset V).map (attachInl V W) := by
  rw [attachCompl_attachErase hx, Finset.map_singleton, attachInl_apply]

/-- Complement of `attachP₃ V S` in `attachX u v S` is `({u, v} : Finset V).map (attachInl V W)`.
-/
lemma attachCompl_attachP₃ {V W : Type*} (u v : V) (S : Finset W) :
    attachCompl u v S (attachP₃ V S) =
      let _ := Classical.decEq V
      ({u, v} : Finset V).map (attachInl V W) := by
  classical
  rw [attachCompl_eq, Subsingleton.elim (Classical.decEq V) inferInstance]
  ext z
  rw [Finset.mem_sdiff, mem_attachX_iff, mem_attachP₃_iff, Finset.mem_map]
  simp only [Finset.mem_insert, Finset.mem_singleton, attachInl_apply]
  constructor
  · rintro ⟨rfl | rfl | ⟨w, hw, rfl⟩, hnot⟩
    · exact ⟨u, Or.inl rfl, rfl⟩
    · exact ⟨v, Or.inr rfl, rfl⟩
    · exact absurd ⟨w, hw, rfl⟩ hnot
  · rintro ⟨x, rfl | rfl, rfl⟩
    · exact ⟨Or.inl rfl, fun ⟨_, _, h⟩ ↦ Sum.inl_ne_inr h⟩
    · exact ⟨Or.inr (Or.inl rfl), fun ⟨_, _, h⟩ ↦ Sum.inl_ne_inr h⟩

private lemma card_attachX {V W : Type*} {u v : V} (huv : u ≠ v) (S : Finset W) :
    #(attachX u v S) = #S + 2 := by
  classical
  dsimp only [attachX]
  rw [Subsingleton.elim (Classical.decEq V) inferInstance,
    Subsingleton.elim (Classical.decEq W) inferInstance]
  have hdisj : Disjoint (({u, v} : Finset V).map (attachInl V W)) (S.map (attachInr V W)) := by
    rw [Finset.disjoint_left]
    rintro _ h1 h2
    rcases Finset.mem_map.mp h1 with ⟨_, _, h1e⟩
    rcases Finset.mem_map.mp h2 with ⟨_, _, h2e⟩
    rw [attachInl_apply] at h1e
    rw [attachInr_apply] at h2e
    exact Sum.inl_ne_inr (h1e.trans h2e.symm)
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, Finset.card_pair huv]
  omega

private noncomputable def attachK2Base {V W : Type*} (u v : V) (S : Finset W) (w₀ : W) :
    Finset (Finset (V ⊕ W)) :=
  let _ := Classical.decPred (fun T : Finset (V ⊕ W) ↦ (.inr w₀ : V ⊕ W) ∈ T)
  (attachX u v S).powerset.filter fun T ↦ (.inr w₀ : V ⊕ W) ∈ T

/-- Subsets `T ⊂ attachX u v S` containing `.inr w₀` and distinct from `attachErase ... u`,
`attachErase ... v` (indexing the `K₂` components in case (ii)). -/
noncomputable def attachK2Set {V W : Type*} (u v : V) (S : Finset W) (w₀ : W) :
    Finset (Finset (V ⊕ W)) :=
  let _ := Classical.decEq (Finset (V ⊕ W))
  (((attachK2Base u v S w₀).erase (attachX u v S)).erase (attachErase u v S u)).erase
    (attachErase u v S v)

/-- Subsets `T ∈ attachK2Set u v S w₀` distinct from `attachP₃ V S` (indexing the `K₂`
components in case (i)). -/
noncomputable def attachK1Set {V W : Type*} (u v : V) (S : Finset W) (w₀ : W) :
    Finset (Finset (V ⊕ W)) :=
  @Finset.erase (Finset (V ⊕ W)) (Classical.decEq _) (attachK2Set u v S w₀) (attachP₃ V S)

/-- Membership characterization of `attachK2Set u v S w₀`. -/
lemma mem_attachK2Set_iff {V W : Type*} {u v : V} {S : Finset W} {w₀ : W}
    {T : Finset (V ⊕ W)} :
    T ∈ attachK2Set u v S w₀ ↔
      T ⊂ attachX u v S ∧ (.inr w₀ : V ⊕ W) ∈ T ∧
        T ≠ attachErase u v S u ∧ T ≠ attachErase u v S v := by
  classical
  dsimp only [attachK2Set, attachK2Base]
  rw [Subsingleton.elim (Classical.decEq (Finset (V ⊕ W))) inferInstance,
    Subsingleton.elim (Classical.decPred _) inferInstance]
  simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_powerset, Finset.ssubset_iff_subset_ne]
  tauto

/-- Membership characterization of `attachK1Set u v S w₀`. -/
lemma mem_attachK1Set_iff {V W : Type*} {u v : V} {S : Finset W} {w₀ : W}
    {T : Finset (V ⊕ W)} :
    T ∈ attachK1Set u v S w₀ ↔
      T ⊂ attachX u v S ∧ (.inr w₀ : V ⊕ W) ∈ T ∧
        T ≠ attachErase u v S u ∧ T ≠ attachErase u v S v ∧ T ≠ attachP₃ V S := by
  classical
  dsimp only [attachK1Set]
  rw [Subsingleton.elim (Classical.decEq (Finset (V ⊕ W))) inferInstance, Finset.mem_erase,
    mem_attachK2Set_iff]
  tauto

/-- Characterization of `attachK1Set` via `attachK2Set` and inequality to `attachP₃ V S`. -/
lemma mem_attachK1Set_iff_ne_and_mem_attachK2Set {V W : Type*} {u v : V} {S : Finset W}
    {w₀ : W} {T : Finset (V ⊕ W)} :
    T ∈ attachK1Set u v S w₀ ↔ T ≠ attachP₃ V S ∧ T ∈ attachK2Set u v S w₀ := by
  classical
  dsimp only [attachK1Set]
  rw [Subsingleton.elim (Classical.decEq (Finset (V ⊕ W))) inferInstance, Finset.mem_erase]

/-- Every element of `attachK1Set u v S w₀` belongs to `attachK2Set u v S w₀`. -/
lemma mem_attachK2Set_of_mem_attachK1Set {V W : Type*} {u v : V} {S : Finset W} {w₀ : W}
    {T : Finset (V ⊕ W)} (hT : T ∈ attachK1Set u v S w₀) : T ∈ attachK2Set u v S w₀ :=
  (mem_attachK1Set_iff_ne_and_mem_attachK2Set.mp hT).2

/-- Exact cardinality `#(attachK2Set u v S w₀) = 2 ^ (#S + 1) - 3` for `u ≠ v` and `w₀ ∈ S`. -/
lemma card_attachK2Set {V W : Type*} {u v : V} (huv : u ≠ v) {S : Finset W}
    {w₀ : W} (hw₀ : w₀ ∈ S) : #(attachK2Set u v S w₀) = 2 ^ (#S + 1) - 3 := by
  classical
  have hbase : #(attachK2Base u v S w₀) = 2 ^ (#S + 1) := by
    dsimp only [attachK2Base]
    rw [Subsingleton.elim (Classical.decPred _) inferInstance]
    have hbij : #((attachX u v S).powerset.filter fun T ↦ (.inr w₀ : V ⊕ W) ∈ T) =
        #(((attachX u v S).erase (.inr w₀)).powerset) := by
      refine Finset.card_bij (fun T _ ↦ T.erase (.inr w₀))
        (fun T hT ↦ Finset.mem_powerset.mpr
          (Finset.erase_subset_erase _ (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)))
        (fun T₁ hT₁ T₂ hT₂ h ↦ by
          have h1 := congrArg (insert (.inr w₀ : V ⊕ W)) h
          rwa [Finset.insert_erase (Finset.mem_filter.mp hT₁).2,
            Finset.insert_erase (Finset.mem_filter.mp hT₂).2] at h1)
        (fun A hA ↦ by
          rw [Finset.mem_powerset, Finset.subset_erase] at hA
          exact ⟨insert (.inr w₀) A, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
            (Finset.insert_subset_iff.mpr ⟨inr_mem_attachX u v hw₀, hA.1⟩),
            Finset.mem_insert_self _ _⟩, Finset.erase_insert hA.2⟩)
    rw [hbij, Finset.card_powerset, Finset.card_erase_of_mem (inr_mem_attachX u v hw₀),
      card_attachX huv S]
    simp
  have hmX : attachX u v S ∈ attachK2Base u v S w₀ := by
    dsimp only [attachK2Base]
    rw [Subsingleton.elim (Classical.decPred _) inferInstance, Finset.mem_filter]
    exact ⟨Finset.mem_powerset_self _, inr_mem_attachX u v hw₀⟩
  have hm1 : attachErase u v S u ∈ (attachK2Base u v S w₀).erase (attachX u v S) := by
    dsimp only [attachK2Base]
    rw [Subsingleton.elim (Classical.decPred _) inferInstance, Finset.mem_erase, Finset.mem_filter,
      Finset.mem_powerset]
    exact ⟨(attachErase_ssubset (inl_u_mem_attachX u v S)).ne,
      (attachErase_ssubset (inl_u_mem_attachX u v S)).subset,
      mem_attachErase_iff.mpr ⟨Sum.inr_ne_inl, inr_mem_attachX u v hw₀⟩⟩
  have hm2 : attachErase u v S v ∈
      ((attachK2Base u v S w₀).erase (attachX u v S)).erase (attachErase u v S u) := by
    dsimp only [attachK2Base]
    rw [Subsingleton.elim (Classical.decPred _) inferInstance, Finset.mem_erase, Finset.mem_erase,
      Finset.mem_filter, Finset.mem_powerset]
    exact ⟨(attachErase_ne_of_ne huv (inl_v_mem_attachX u v S)).symm,
      (attachErase_ssubset (inl_v_mem_attachX u v S)).ne,
      (attachErase_ssubset (inl_v_mem_attachX u v S)).subset,
      mem_attachErase_iff.mpr ⟨Sum.inr_ne_inl, inr_mem_attachX u v hw₀⟩⟩
  dsimp only [attachK2Set]
  rw [Subsingleton.elim (Classical.decEq (Finset (V ⊕ W))) inferInstance,
    Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem hm1, Finset.card_erase_of_mem hmX, hbase]
  omega

/-- `attachP₃ V S` belongs to `attachK2Set u v S w₀` for `u ≠ v` and `w₀ ∈ S`. -/
lemma attachP₃_mem_attachK2Set {V W : Type*} {u v : V} (huv : u ≠ v) {S : Finset W}
    {w₀ : W} (hw₀ : w₀ ∈ S) : attachP₃ V S ∈ attachK2Set u v S w₀ :=
  mem_attachK2Set_iff.mpr ⟨attachP₃_ssubset u v S, mem_attachP₃_iff.mpr ⟨w₀, hw₀, rfl⟩,
    (attachErase_ne_attachP₃ huv (inl_v_mem_attachX u v S)).symm,
    (attachErase_ne_attachP₃ huv.symm (inl_u_mem_attachX u v S)).symm⟩

/-- Exact cardinality `#(attachK1Set u v S w₀) = 2 ^ (#S + 1) - 4` for `u ≠ v` and `w₀ ∈ S`. -/
lemma card_attachK1Set {V W : Type*} {u v : V} (huv : u ≠ v) {S : Finset W}
    {w₀ : W} (hw₀ : w₀ ∈ S) : #(attachK1Set u v S w₀) = 2 ^ (#S + 1) - 4 := by
  classical
  dsimp only [attachK1Set]
  rw [Subsingleton.elim (Classical.decEq (Finset (V ⊕ W))) inferInstance,
    Finset.card_erase_of_mem (attachP₃_mem_attachK2Set huv hw₀), card_attachK2Set huv hw₀]
  omega

/-- Complement properties for `T ∈ attachK2Set u v S w₀`. -/
lemma attachCompl_of_mem_k2 {V W : Type*} {u v : V} {S : Finset W} {w₀ : W}
    {T : Finset (V ⊕ W)} (hT : T ∈ attachK2Set u v S w₀) :
    (attachCompl u v S T).Nonempty ∧ attachCompl u v S T ⊂ attachX u v S ∧
      (.inr w₀ : V ⊕ W) ∉ attachCompl u v S T := by
  classical
  obtain ⟨hTsub, hw₀, _⟩ := mem_attachK2Set_iff.mp hT
  rw [attachCompl_eq]
  refine ⟨Finset.sdiff_nonempty.mpr hTsub.not_subset, Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.sdiff_subset, fun heq ↦ (Finset.mem_sdiff.mp (heq ▸ hTsub.subset hw₀)).2 hw₀⟩,
    fun h ↦ (Finset.mem_sdiff.mp h).2 hw₀⟩

/-- For `T ∈ attachK1Set u v S w₀`, `attachCompl u v S T` still contains some `.inr w` with
`w ∈ S`. -/
lemma exists_inr_attachCompl_of_mem_k1 {V W : Type*} {u v : V} {S : Finset W} {w₀ : W}
    {T : Finset (V ⊕ W)} (hT : T ∈ attachK1Set u v S w₀) :
    ∃ w ∈ S, (.inr w : V ⊕ W) ∈ attachCompl u v S T := by
  classical
  obtain ⟨hTsub, _, hP₁, hP₂, hP₃⟩ := mem_attachK1Set_iff.mp hT
  by_contra hno
  push Not at hno
  rw [attachCompl_eq] at hno
  have hinr : ∀ w ∈ S, (.inr w : V ⊕ W) ∈ T := fun w hw ↦
    by_contra fun hnot ↦ hno w hw (Finset.mem_sdiff.mpr ⟨inr_mem_attachX u v hw, hnot⟩)
  by_cases huT : (.inl u : V ⊕ W) ∈ T <;> by_cases hvT : (.inl v : V ⊕ W) ∈ T
  · exact hTsub.ne (Finset.Subset.antisymm hTsub.subset fun z hz ↦ by
      rcases mem_attachX_iff.mp hz with rfl | rfl | ⟨w, hw, rfl⟩
      · exact huT
      · exact hvT
      · exact hinr w hw)
  · apply hP₂
    ext z
    rw [mem_attachErase_iff]
    refine ⟨fun hz ↦ ⟨fun heq ↦ hvT (heq ▸ hz), hTsub.subset hz⟩, fun ⟨hne, hz⟩ ↦ ?_⟩
    rcases mem_attachX_iff.mp hz with rfl | rfl | ⟨w, hw, rfl⟩
    · exact huT
    · exact absurd rfl hne
    · exact hinr w hw
  · apply hP₁
    ext z
    rw [mem_attachErase_iff]
    refine ⟨fun hz ↦ ⟨fun heq ↦ huT (heq ▸ hz), hTsub.subset hz⟩, fun ⟨hne, hz⟩ ↦ ?_⟩
    rcases mem_attachX_iff.mp hz with rfl | rfl | ⟨w, hw, rfl⟩
    · exact absurd rfl hne
    · exact hvT
    · exact hinr w hw
  · apply hP₃
    ext z
    rw [mem_attachP₃_iff]
    refine ⟨fun hz ↦ ?_, fun ⟨w, hw, heq⟩ ↦ heq ▸ hinr w hw⟩
    rcases mem_attachX_iff.mp (hTsub.subset hz) with rfl | rfl | ⟨w, hw, rfl⟩
    · exact absurd hz huT
    · exact absurd hz hvT
    · exact ⟨w, hw, rfl⟩

/-! ### 2. Unified Index Classification and Part Adjacency in `attachEdge H u v S` -/

/-- Images of `unifiedIndex H` under `attachInl V W` belong to `unifiedIndex (attachEdge H u v S)`.
-/
lemma mem_unifiedIndex_attachEdge_inl {V E W : Type*} (H : MultiHypergraph V E)
    (u v : V) (S : Finset W) {A : Finset V} (hA : A ∈ unifiedIndex H) :
    A.map (attachInl V W) ∈ unifiedIndex (attachEdge H u v S) := by
  classical
  rw [mem_unifiedIndex_iff] at hA ⊢
  rcases hA with ⟨x, hx, rfl⟩ | ⟨e, he, hAne, hAsub⟩
  · left
    refine ⟨.inl x, ?_, by rw [Finset.map_singleton, attachInl_apply]⟩
    rw [attachEdge_verts, Subsingleton.elim (Classical.decEq V) inferInstance,
      Subsingleton.elim (Classical.decEq W) inferInstance]
    exact Finset.mem_union_left _ (Finset.mem_map.mpr
      ⟨x, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx), attachInl_apply V W x⟩)
  · right
    refine ⟨.inl e, ?_, Finset.Nonempty.map hAne, ?_⟩
    · rw [attachEdge_edges, Subsingleton.elim (Classical.decEq E) inferInstance]
      exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨e, he, rfl⟩)
    · rw [attachEdge_inc_inl, Finset.map_ssubset_map]
      exact hAsub

/-- Nonempty proper subsets of `attachX u v S` belong to `unifiedIndex (attachEdge H u v S)`. -/
lemma mem_unifiedIndex_attachEdge_of_ssubset {V E W : Type*} (H : MultiHypergraph V E)
    (u v : V) (S : Finset W) {Z : Finset (V ⊕ W)} (hZne : Z.Nonempty)
    (hZsub : Z ⊂ attachX u v S) : Z ∈ unifiedIndex (attachEdge H u v S) := by
  classical
  rw [mem_unifiedIndex_iff]
  refine Or.inr ⟨.inr (), ?_, hZne, ?_⟩
  · rw [attachEdge_edges, Subsingleton.elim (Classical.decEq E) inferInstance]
    exact Finset.mem_insert_self _ _
  · rwa [attachEdge_inc_inr_eq_attachX]

/-- Classification of elements of `unifiedIndex (attachEdge H u v S)`. -/
lemma unifiedIndex_attachEdge_mem_cases {V E W : Type*} {H : MultiHypergraph V E}
    {u v : V} (hu : u ∈ H.verts) (hv : v ∈ H.verts) {S : Finset W}
    {Z : Finset (V ⊕ W)} (hZ : Z ∈ unifiedIndex (attachEdge H u v S)) :
    (∃ A ∈ unifiedIndex H, Z = A.map (attachInl V W)) ∨
      (let _ := Classical.decEq V; Z = ({u, v} : Finset V).map (attachInl V W)) ∨
      ((∃ w ∈ S, (.inr w : V ⊕ W) ∈ Z) ∧ Z ⊂ attachX u v S) := by
  classical
  rcases mem_unifiedIndex_iff.mp hZ with ⟨z, hz, rfl⟩ | ⟨e, he, hZne, hZsub⟩
  · rw [attachEdge_verts_of_mem H hu hv S, Subsingleton.elim (Classical.decEq V) inferInstance,
      Subsingleton.elim (Classical.decEq W) inferInstance, Finset.mem_union] at hz
    rcases hz with hz1 | hz2
    · rcases Finset.mem_map.mp hz1 with ⟨x, hx, rfl⟩
      exact Or.inl ⟨{x}, singleton_mem_unifiedIndex_iff.mpr hx, (Finset.map_singleton _ _).symm⟩
    · rcases Finset.mem_map.mp hz2 with ⟨w, hw, hwz⟩
      rw [attachInr_apply] at hwz
      subst hwz
      exact Or.inr (Or.inr ⟨⟨w, hw, Finset.mem_singleton_self _⟩,
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr (inr_mem_attachX u v hw),
          fun h ↦ Sum.inl_ne_inr (Finset.mem_singleton.mp (h ▸ inl_u_mem_attachX u v S))⟩⟩)
  · rcases e with e₀ | ⟨⟩
    · rw [attachEdge_edges, Subsingleton.elim (Classical.decEq E) inferInstance,
        Finset.mem_insert] at he
      have he₀ : e₀ ∈ H.edges := he.elim (fun h ↦ absurd h (by simp)) (Finset.mem_map' _).mp
      rw [attachEdge_inc_inl] at hZsub
      have hZ_inl : ∀ z ∈ Z, ∃ x, z = .inl x := fun z hz ↦ by
        rcases Finset.mem_map.mp (hZsub.subset hz) with ⟨x, _, hxz⟩
        rw [attachInl_apply] at hxz
        exact ⟨x, hxz.symm⟩
      have hZ_map : Z = Z.toLeft.map (attachInl V W) := by
        ext (x | w)
        · simp [Finset.mem_toLeft]
        · exact iff_of_false (fun hw ↦ let ⟨_, h⟩ := hZ_inl _ hw; Sum.inr_ne_inl h) (by simp)
      obtain ⟨z, hz⟩ := hZne
      obtain ⟨x, rfl⟩ := hZ_inl z hz
      exact Or.inl ⟨Z.toLeft, mem_unifiedIndex_iff.mpr (Or.inr ⟨e₀, he₀,
        ⟨x, Finset.mem_toLeft.mpr hz⟩,
        by rwa [← Finset.map_ssubset_map (f := attachInl V W), ← hZ_map]⟩), hZ_map⟩
    · rw [attachEdge_inc_inr_eq_attachX] at hZsub
      by_cases hex : ∃ w ∈ S, (.inr w : V ⊕ W) ∈ Z
      · exact Or.inr (Or.inr ⟨hex, hZsub⟩)
      · have hZ_inl : ∀ z ∈ Z, z = .inl u ∨ z = .inl v := fun z hz ↦ by
          rcases mem_attachX_iff.mp (hZsub.subset hz) with rfl | rfl | ⟨w, hw, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd ⟨w, hw, hz⟩ hex
        have hZ_map : Z = Z.toLeft.map (attachInl V W) := by
          ext (x | w)
          · simp [Finset.mem_toLeft]
          · exact iff_of_false (fun hw ↦
              (hZ_inl _ hw).elim Sum.inr_ne_inl Sum.inr_ne_inl) (by simp)
        have hL_sub : Z.toLeft ⊆ ({u, v} : Finset V) := fun x hx ↦
          (hZ_inl (.inl x) (Finset.mem_toLeft.mp hx)).elim
            (fun h ↦ Finset.mem_insert.mpr (Or.inl (Sum.inl.inj h)))
            (fun h ↦ Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Sum.inl.inj h)))
        by_cases huL : u ∈ Z.toLeft <;> by_cases hvL : v ∈ Z.toLeft
        · right
          left
          rw [Subsingleton.elim (Classical.decEq V) inferInstance, hZ_map]
          congr 1
          ext x
          exact ⟨fun hx ↦ hL_sub hx, fun hx ↦ (Finset.mem_insert.mp hx).elim (· ▸ huL)
            (fun h ↦ (Finset.mem_singleton.mp h) ▸ hvL)⟩
        · left
          refine ⟨{u}, singleton_mem_unifiedIndex_iff.mpr hu, ?_⟩
          rw [hZ_map]
          congr 1
          ext x
          rw [Finset.mem_singleton]
          exact ⟨fun hx ↦ (Finset.mem_insert.mp (hL_sub hx)).elim id
            (fun h ↦ absurd ((Finset.mem_singleton.mp h) ▸ hx) hvL), (· ▸ huL)⟩
        · left
          refine ⟨{v}, singleton_mem_unifiedIndex_iff.mpr hv, ?_⟩
          rw [hZ_map]
          congr 1
          ext x
          rw [Finset.mem_singleton]
          exact ⟨fun hx ↦ (Finset.mem_insert.mp (hL_sub hx)).elim
            (fun h ↦ absurd (h ▸ hx) huL) Finset.mem_singleton.mp, (· ▸ hvL)⟩
        · exfalso
          obtain ⟨z, hz⟩ := hZne
          exact (hZ_inl z hz).elim (fun h ↦ huL (Finset.mem_toLeft.mpr (h ▸ hz)))
            (fun h ↦ hvL (Finset.mem_toLeft.mpr (h ▸ hz)))

private lemma edgeMult_attachEdge_inl {V E W : Type*} (H : MultiHypergraph V E)
    (u v : V) {S : Finset W} (hS : S.Nonempty) {A : Finset V} :
    edgeMult (attachEdge H u v S) (A.map (attachInl V W)) = edgeMult H A := by
  classical
  obtain ⟨w₀, hw₀⟩ := hS
  rw [edgeMult_def, edgeMult_def, Subsingleton.elim (Classical.decPred _) inferInstance,
    Subsingleton.elim (Classical.decPred _) inferInstance]
  have hno : attachX u v S ≠ A.map (attachInl V W) := fun h ↦ by
    rcases Finset.mem_map.mp (h ▸ inr_mem_attachX u v hw₀) with ⟨_, _, hcon⟩
    rw [attachInl_apply] at hcon
    exact Sum.inl_ne_inr hcon
  refine Finset.card_bij (fun e he ↦ match e with
      | .inl e₀ => e₀
      | .inr () => absurd ((attachEdge_inc_inr_eq_attachX H u v S).symm.trans
          (Finset.mem_filter.mp he).2) hno)
    (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ h ↦ ?_) (fun e₀ he₀ ↦ ?_)
  · rcases Finset.mem_filter.mp he with ⟨heE, hinc⟩
    rcases e with e₀ | ⟨⟩
    · have he₀ : e₀ ∈ H.edges := by
        rw [attachEdge_edges, Subsingleton.elim (Classical.decEq E) inferInstance,
          Finset.mem_insert] at heE
        exact heE.elim (fun h ↦ absurd h (by simp)) (Finset.mem_map' _).mp
      rw [attachEdge_inc_inl] at hinc
      exact Finset.mem_filter.mpr ⟨he₀, (Finset.map_inj (f := attachInl V W)).mp hinc⟩
    · exact absurd ((attachEdge_inc_inr_eq_attachX H u v S).symm.trans hinc) hno
  · rcases Finset.mem_filter.mp he₁ with ⟨_, hinc₁⟩
    rcases Finset.mem_filter.mp he₂ with ⟨_, hinc₂⟩
    rcases e₁ with a₁ | ⟨⟩ <;> rcases e₂ with a₂ | ⟨⟩
    · exact congrArg Sum.inl h
    · exact absurd ((attachEdge_inc_inr_eq_attachX H u v S).symm.trans hinc₂) hno
    · exact absurd ((attachEdge_inc_inr_eq_attachX H u v S).symm.trans hinc₁) hno
    · exact absurd ((attachEdge_inc_inr_eq_attachX H u v S).symm.trans hinc₁) hno
  · rcases Finset.mem_filter.mp he₀ with ⟨heH, hinc⟩
    refine ⟨.inl e₀, Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
    · rw [attachEdge_edges, Subsingleton.elim (Classical.decEq E) inferInstance]
      exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨e₀, heH, rfl⟩)
    · rw [attachEdge_inc_inl, hinc]

/-- `PartAdj` in `attachEdge H u v S` between old parts `A.map (attachInl V W)` and
`B.map (attachInl V W)` agrees with `PartAdj H A.1 B.1`. -/
lemma partAdj_attachEdge_inl_inl {V E W : Type*} {H : MultiHypergraph V E}
    (u v : V) {S : Finset W} (hS : S.Nonempty) {A B : unifiedIndex H} :
    PartAdj (attachEdge H u v S) (A.1.map (attachInl V W)) (B.1.map (attachInl V W)) ↔
      PartAdj H A.1 B.1 := by
  classical
  rw [partAdj_iff, partAdj_iff, Subsingleton.elim (Classical.decEq (V ⊕ W)) inferInstance,
    Subsingleton.elim (Classical.decEq V) inferInstance]
  dsimp only
  rw [← Finset.map_union, Finset.disjoint_map, edgeMult_attachEdge_inl H u v hS]
  exact ⟨fun ⟨_, _, hd, hm⟩ ↦ ⟨A.2, B.2, hd, hm⟩,
    fun ⟨_, _, hd, hm⟩ ↦ ⟨mem_unifiedIndex_attachEdge_inl H u v S A.2,
      mem_unifiedIndex_attachEdge_inl H u v S B.2, hd, hm⟩⟩

/-- For a non-old proper subset `Y ⊆ attachX u v S`, `PartAdj (attachEdge H u v S) Y Z` holds iff
`Z = attachCompl u v S Y`. -/
lemma partAdj_attachEdge_of_not_old {V E W : Type*} {H : MultiHypergraph V E}
    (u v : V) {S : Finset W} {Y Z : Finset (V ⊕ W)}
    (hY : Y ∈ unifiedIndex (attachEdge H u v S))
    (hZ : Z ∈ unifiedIndex (attachEdge H u v S))
    (hYsub : Y ⊆ attachX u v S)
    (hnot : (∃ w : W, (.inr w : V ⊕ W) ∈ Y) ∨
      (let _ := Classical.decEq V
       Y = ({u, v} : Finset V).map (attachInl V W) ∧ ({u, v} : Finset V) ∉ unifiedIndex H)) :
    PartAdj (attachEdge H u v S) Y Z ↔ Z = attachCompl u v S Y := by
  classical
  rw [partAdj_iff, Subsingleton.elim (Classical.decEq (V ⊕ W)) inferInstance, attachCompl_eq]
  constructor
  · rintro ⟨_, _, hdisj, hm⟩
    obtain ⟨edge, _, hinc⟩ := mem_distinctEdges_iff.mp (mem_distinctEdges_iff_edgeMult_pos.mpr hm)
    rcases edge with e₀ | ⟨⟩
    · exfalso
      have he₀ : e₀ ∈ H.edges := by
        obtain ⟨y₀, hy₀⟩ := nonempty_of_mem_unifiedIndex hY
        by_contra hnot_e
        have hemp := (attachEdge H u v S).inc_eq_empty_of_notMem (e := Sum.inl e₀) fun hm' ↦ by
          rw [attachEdge_edges, Subsingleton.elim (Classical.decEq E) inferInstance,
            Finset.mem_insert] at hm'
          exact hnot_e (hm'.elim (fun h ↦ absurd h (by simp)) (Finset.mem_map' _).mp)
        exact Finset.notMem_empty y₀ (hemp ▸ hinc ▸ Finset.mem_union_left _ hy₀)
      rw [attachEdge_inc_inl] at hinc
      rcases hnot with ⟨w, hwY⟩ | ⟨hYpair, hnp⟩
      · rcases Finset.mem_map.mp (hinc ▸ Finset.mem_union_left _ hwY) with ⟨_, _, hcon⟩
        rw [attachInl_apply] at hcon
        exact Sum.inl_ne_inr hcon
      · rw [Subsingleton.elim (Classical.decEq V) inferInstance] at hYpair hnp
        obtain ⟨z₀, hz₀⟩ := nonempty_of_mem_unifiedIndex hZ
        rcases Finset.mem_map.mp (hinc ▸ Finset.mem_union_right _ hz₀) with ⟨x₀, hx₀, rfl⟩
        have hx₀_not : x₀ ∉ ({u, v} : Finset V) := fun hm ↦
          Finset.disjoint_right.mp hdisj hz₀ (hYpair ▸ Finset.mem_map.mpr ⟨x₀, hm, rfl⟩)
        exact hnp (mem_unifiedIndex_iff.mpr (Or.inr ⟨e₀, he₀, ⟨u, Finset.mem_insert_self _ _⟩,
          Finset.ssubset_iff_subset_ne.mpr ⟨fun y hy ↦ (Finset.mem_map' _).mp
            (hinc ▸ Finset.mem_union_left _ (hYpair ▸ Finset.mem_map.mpr ⟨y, hy, rfl⟩)),
            fun heq ↦ hx₀_not (heq ▸ hx₀)⟩⟩))
    · rw [attachEdge_inc_inr_eq_attachX] at hinc
      rw [hinc, Finset.union_sdiff_cancel_left hdisj]
  · rintro rfl
    refine ⟨hY, hZ, Finset.disjoint_sdiff, ?_⟩
    rw [Finset.union_sdiff_of_subset hYsub]
    apply Nat.succ_le_of_lt
    rw [← mem_distinctEdges_iff_edgeMult_pos, mem_distinctEdges_iff]
    refine ⟨.inr (), ?_, attachEdge_inc_inr_eq_attachX H u v S⟩
    rw [attachEdge_edges, Subsingleton.elim (Classical.decEq E) inferInstance]
    exact Finset.mem_insert_self _ _

/-- When `{u, v} ∉ unifiedIndex H`, complements of `T ∈ attachK2Set u v S w₀` never collide with
old parts `A.1.map (attachInl V W)`. -/
lemma attachK2_not_mem_inl_of_notMem {V E W : Type*} {H : MultiHypergraph V E}
    {u v : V} (S : Finset W) {w₀ : W}
    (hnp : let _ := Classical.decEq V; ({u, v} : Finset V) ∉ unifiedIndex H)
    {T : Finset (V ⊕ W)} (hT : T ∈ attachK2Set u v S w₀) (A : unifiedIndex H) :
    attachCompl u v S T ≠ A.1.map (attachInl V W) := by
  classical
  intro heq
  have hnow : ¬ ∃ w ∈ S, (.inr w : V ⊕ W) ∈ attachCompl u v S T := fun ⟨w, _, hw⟩ ↦ by
    rcases Finset.mem_map.mp (heq ▸ hw) with ⟨_, _, hcon⟩
    rw [attachInl_apply] at hcon
    exact Sum.inl_ne_inr hcon
  have hT_ne : T ≠ attachP₃ V S := fun hT3 ↦ by
    rw [hT3, attachCompl_attachP₃] at heq
    have hA : A.1 = let _ := Classical.decEq V; ({u, v} : Finset V) :=
      (Finset.map_inj (f := attachInl V W)).mp
        (by rw [Subsingleton.elim (Classical.decEq V) inferInstance]; exact heq.symm)
    rw [Subsingleton.elim (Classical.decEq V) inferInstance] at hnp
    exact hnp (hA ▸ A.2)
  have hT1 : T ∈ attachK1Set u v S w₀ :=
    mem_attachK1Set_iff_ne_and_mem_attachK2Set.mpr ⟨hT_ne, hT⟩
  exact hnow (exists_inr_attachCompl_of_mem_k1 hT1)

end Section8AttachIdx

end Papers.arxiv_2411_07214
