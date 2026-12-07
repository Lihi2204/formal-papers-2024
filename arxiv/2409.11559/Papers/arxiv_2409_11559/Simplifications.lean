module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierrette Cassou-Noguès, Daniel Daigle,
   "Decorated trees", arXiv:2409.11559v1, https://arxiv.org/abs/2409.11559. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
public import Papers.arxiv_2409_11559.Basic
public import Papers.arxiv_2409_11559.Defs
public import Papers.arxiv_2409_11559.Isos

import Mathlib.Data.Fintype.Card
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring

/-!
# Decorated Trees: Leaf-Deletion Simplification Operations

This module formalizes finite incident edge sets, invariance transfer lemmas along injective
`0`-cell maps, and the dead-end and pending-vertex deletion operations on decorated trees, proving
invariance of cell multiplicities $N_w$, global multiplicity $M(\mathcal{T})$, and $F(\mathcal{T})$
under standard Lean axioms, following Cassou-Noguès and Daigle (`arXiv:2409.11559v3`).

## Main declarations

* `Papers.arxiv_2409_11559.DecoratedTree.incidentEdges`: the finite set of edges incident to a
  `0`-cell.
* `Papers.arxiv_2409_11559.DecoratedTree.pathBigQ_eq_prod_neighbors`,
  `Papers.arxiv_2409_11559.DecoratedTree.xVal_eq_f_mul_prod_support`,
  `Papers.arxiv_2409_11559.DecoratedTree.F_eq_of_bij`,
  `Papers.arxiv_2409_11559.DecoratedTree.mult_eq_of_xVal_eq`: product and bijection transfer
  identities for $Q(\gamma, u)$, $x_{x, \alpha}$, $N_x$, and $F(\mathcal{T})$.
* `Papers.arxiv_2409_11559.DecoratedTree.deleteDeadEnd`,
  `Papers.arxiv_2409_11559.DecoratedTree.deletePendingVertex`,
  `Papers.arxiv_2409_11559.DecoratedTree.deleteDeadEndGeneral`,
  `Papers.arxiv_2409_11559.DecoratedTree.deletePendingVertexGeneral`: leaf-deletion operations on
  decorated trees.
* `Papers.arxiv_2409_11559.DecoratedTree.M_deleteDeadEnd`,
  `Papers.arxiv_2409_11559.DecoratedTree.F_deleteDeadEnd`,
  `Papers.arxiv_2409_11559.DecoratedTree.M_deletePendingVertex`,
  `Papers.arxiv_2409_11559.DecoratedTree.F_deletePendingVertex`: invariance of $M$ and $F$ under
  deleting a dead end or pending vertex decorated by $1$.

## Source correspondence

* Deleting a dead end decorated by $1$ or a pending vertex decorated by $1$ —
  `DecoratedTree.deleteDeadEnd`, `DecoratedTree.deletePendingVertex`,
  `DecoratedTree.deleteDeadEndGeneral`, `DecoratedTree.deletePendingVertexGeneral`
* Invariance of $N_w$, $M$, and $F$ under leaf deletion —
  `DecoratedTree.mult_deleteDeadEnd`, `DecoratedTree.M_deleteDeadEnd`,
  `DecoratedTree.F_deleteDeadEnd`, `DecoratedTree.mult_deletePendingVertex`,
  `DecoratedTree.M_deletePendingVertex`, `DecoratedTree.F_deletePendingVertex`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_11559

universe u

namespace DecoratedTree

private theorem sym2_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro a b h
  induction a with | h a₁ a₂ =>
  induction b with | h b₁ b₂ =>
  simp only [Sym2.map_mk, Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hf h1, hf h2]
  · rw [hf h1, hf h2, Sym2.eq_swap]

private theorem walk_map_injective {X Y : Type*} {G : SimpleGraph X} {H : SimpleGraph Y}
    (φ : G →g H) (hφ : Function.Injective φ) {x y : X} :
    Function.Injective (SimpleGraph.Walk.map φ : G.Walk x y → H.Walk (φ x) (φ y)) := by
  intro p q hpq
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | cons _ _ => simp at hpq
  | @cons a b c hp p' ih =>
    cases q with
    | nil => simp at hpq
    | @cons _ b' _ hq q' =>
      simp only [SimpleGraph.Walk.map_cons] at hpq
      obtain ⟨hb, hpq'⟩ := SimpleGraph.Walk.cons.inj hpq
      have hbb' : b = b' := hφ hb
      subst hbb'
      exact congrArg (SimpleGraph.Walk.cons hp) (ih (eq_of_heq hpq'))

section Helpers

variable {V A : Type u} [Fintype V] [Fintype A]

/-- The finite set of edges of `T` incident to a `0`-cell `x`. -/
noncomputable def incidentEdges (T : DecoratedTree V A) (x : V ⊕ A) :
    Finset (Sym2 (V ⊕ A)) :=
  (Set.toFinite (T.graph.incidenceSet x)).toFinset

@[simp, grind =]
theorem mem_incidentEdges {T : DecoratedTree V A} {x : V ⊕ A} {e : Sym2 (V ⊕ A)} :
    e ∈ T.incidentEdges x ↔ e ∈ T.graph.edgeSet ∧ x ∈ e := by
  simp [incidentEdges, SimpleGraph.incidenceSet]

theorem valency_eq_card_incidentEdges (T : DecoratedTree V A) (x : V ⊕ A) :
    T.valency x = (T.incidentEdges x).card := by
  rw [valency_def, incidentEdges, ← Set.ncard_coe_finset,
    Set.Finite.coe_toFinset]

private theorem valency_eq_one_iff {T : DecoratedTree V A} {x : V ⊕ A} :
    T.valency x = 1 ↔ ∃! y : V ⊕ A, T.graph.Adj x y := by
  rw [T.valency_eq_ncard_neighborSet, Set.ncard_eq_one]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y, ?_, fun z hz ↦ ?_⟩,
    fun ⟨y, hy, huniq⟩ ↦ ⟨y, Set.ext fun z ↦ by
      simp only [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
      exact ⟨huniq z, fun h ↦ h ▸ hy⟩⟩⟩
  · have hmem : y ∈ ({y} : Set (V ⊕ A)) := Set.mem_singleton y
    rwa [← hy, SimpleGraph.mem_neighborSet] at hmem
  · have hmem : z ∈ T.graph.neighborSet x := hz
    rwa [hy, Set.mem_singleton_iff] at hmem

private theorem unique_neighbor_of_valency_one {T : DecoratedTree V A} {x y z : V ⊕ A}
    (hx : T.valency x = 1) (hy : T.graph.Adj x y) (hz : T.graph.Adj x z) : y = z := by
  obtain ⟨w, _, huniq⟩ := T.valency_eq_one_iff.mp hx
  exact (huniq y hy).trans (huniq z hz).symm

/-- Neighbor-indexed product expansion of $Q(p, u)$ along a walk `p`. -/
theorem pathBigQ_eq_prod_neighbors (T : DecoratedTree V A) {x y : V ⊕ A}
    (p : T.graph.Walk x y) (u : V ⊕ A) :
    T.pathBigQ p u =
      ∏ z ∈ (Set.toFinite { z : { z : V ⊕ A // T.graph.Adj u z } |
        s(u, z.1) ∉ p.edges }).toFinset, T.adjDec z.2 := by
  rw [T.pathBigQ_def]
  refine Finset.prod_bij
    (fun (ε : { ε : Sym2 (V ⊕ A) // ε ∈ T.graph.edgeSet ∧ u ∈ ε }) _ ↦
      (⟨Sym2.Mem.other ε.2.2, T.graph.mem_edgeSet.mp ((Sym2.other_spec ε.2.2).symm ▸ ε.2.1)⟩ :
        { z : V ⊕ A // T.graph.Adj u z }))
    (fun ε hε ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hε ⊢; rwa [Sym2.other_spec ε.2.2])
    (fun ε₁ _ ε₂ _ heq ↦ Subtype.ext <| by
      have hval : Sym2.Mem.other ε₁.2.2 = Sym2.Mem.other ε₂.2.2 := congrArg Subtype.val heq
      rw [← Sym2.other_spec ε₁.2.2, ← Sym2.other_spec ε₂.2.2, hval])
    (fun z hz ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz
      refine ⟨⟨s(u, z.1), T.graph.mem_edgeSet.mpr z.2, Sym2.mem_mk_left u z.1⟩,
        by rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; exact hz, Subtype.ext ?_⟩
      rcases Sym2.eq_iff.mp (Sym2.other_spec (Sym2.mem_mk_left u z.1)) with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · exact h2.trans h1)
    (fun ε _ ↦ T.incDec_eq_adjDec_other ε.2.1 ε.2.2)

/-- Support-indexed product expansion $x_{x, \alpha} = f(\alpha) \prod_{u \in \gamma_{x, \alpha}}
Q(\gamma_{x, \alpha}, u)$. -/
theorem xVal_eq_f_mul_prod_support (T : DecoratedTree V A) (x : V ⊕ A) (α : A)
    (hne : x ≠ .inr α) :
    T.xVal x α hne =
      T.f α * ∏ u ∈ (Set.toFinite { u : V ⊕ A |
        u ∈ (T.uniquePath x (.inr α)).support }).toFinset,
        T.pathBigQ (T.uniquePath x (.inr α)) u := by
  classical
  let p := T.uniquePath x (.inr α)
  have hp : p.IsPath := T.uniquePath_isPath x (.inr α)
  have hnil : ¬p.Nil := SimpleGraph.Walk.not_nil_of_ne hne
  have hrend : T.pathBigQ p (.inr α) = 1 := by
    rw [T.pathBigQ_end_eq_adjBigQ hp hnil, T.adjBigQ_inr]
  let S := (Set.toFinite { u : V ⊕ A | u ∈ p.support }).toFinset
  have hx_mem : x ∈ S := by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; exact p.start_mem_support
  rw [T.xVal_eq_adjBigQ_mul_xHatVal, ← T.pathBigQ_start_eq_adjBigQ hp hnil,
    T.xHatVal_eq_f_mul_pathQStar, T.pathQStar_def, mul_left_comm (T.pathBigQ p x),
    ← Finset.mul_prod_erase S (fun u ↦ T.pathBigQ p u) hx_mem]
  congr 2
  have hinj_get : ∀ {i j : ℕ}, i ≤ p.length → j ≤ p.length → p.getVert i = p.getVert j → i = j :=
    fun {i j} hi hj h ↦ by
      have hinj := @List.Nodup.getElem_inj_iff _ _ hp.support_nodup
        i (by rw [SimpleGraph.Walk.length_support]; omega)
        j (by rw [SimpleGraph.Walk.length_support]; omega)
      rw [SimpleGraph.Walk.support_getElem_eq_getVert,
        SimpleGraph.Walk.support_getElem_eq_getVert] at hinj
      exact hinj.mp h
  have hsub : Finset.image p.getVert (Finset.Ioo 0 p.length) ⊆ S.erase x := fun u hu ↦ by
    rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
    rw [Finset.mem_Ioo] at hi
    rw [Finset.mem_erase, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun h0 ↦ hi.1.ne' (hinj_get hi.2.le (Nat.zero_le _) (by simpa using h0)),
      p.getVert_mem_support i⟩
  rw [← Finset.prod_image (fun i hi j hj h ↦ by
    rw [Finset.mem_coe, Finset.mem_Ioo] at hi hj; exact hinj_get hi.2.le hj.2.le h)]
  refine Finset.prod_subset hsub (fun u hu hnot ↦ ?_)
  rw [Finset.mem_erase, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hu
  obtain ⟨i, hi_len, hi_eq⟩ := List.mem_iff_getElem.mp hu.2
  rw [SimpleGraph.Walk.support_getElem_eq_getVert] at hi_eq
  rw [SimpleGraph.Walk.length_support] at hi_len
  have hi0 : i ≠ 0 := fun h0 ↦ hu.1 (by simpa [h0] using hi_eq.symm)
  have hp_len : (T.uniquePath x (.inr α)).length = p.length := rfl
  have hil : i = p.length := by
    by_contra hne_l
    exact hnot (Finset.mem_image.mpr ⟨i, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, hi_eq⟩)
  subst hil; rw [p.getVert_length] at hi_eq; rw [← hi_eq, hrend]

private theorem xHatVal_inr_eq_xVal (T : DecoratedTree V A) {α β : A}
    (hne : (Sum.inr α : V ⊕ A) ≠ .inr β) :
    T.xHatVal (.inr α) β hne = T.xVal (.inr α) β hne := by
  rw [T.xVal_eq_adjBigQ_mul_xHatVal, T.adjBigQ_inr, one_mul]

private noncomputable def nonZeroArrowsNe (T : DecoratedTree V A) (α : A) : Finset A :=
  (Set.toFinite { β : A | β ∈ T.nonZeroArrows ∧ β ≠ α }).toFinset

private theorem mem_nonZeroArrowsNe {T : DecoratedTree V A} {α β : A} :
    β ∈ T.nonZeroArrowsNe α ↔ β ∈ T.nonZeroArrows ∧ β ≠ α := by
  rw [nonZeroArrowsNe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

private theorem arrowDir_arrowEdge_eq (T : DecoratedTree V A) (α : A) :
    T.arrowDir (.inr α) (T.arrowEdge α) = T.nonZeroArrowsNe α := by
  ext β; rw [mem_arrowDir, mem_nonZeroArrowsNe]
  refine ⟨fun ⟨hβ, hedge⟩ ↦ ⟨hβ, fun h ↦ by subst h; simp at hedge⟩, fun ⟨hβ, hne⟩ ↦ ⟨hβ, ?_⟩⟩
  have hnil : ¬(T.uniquePath (.inr α) (.inr β)).Nil :=
    SimpleGraph.Walk.not_nil_of_ne (fun h ↦ hne (Sum.inr.inj h).symm)
  have heq : (T.uniquePath (.inr α) (.inr β)).snd = T.arrowNeighbor α :=
    T.adj_inr_iff.mp ((T.uniquePath (.inr α) (.inr β)).adj_snd hnil)
  have hmem : s(.inr α, (T.uniquePath (.inr α) (.inr β)).snd) ∈
      (T.uniquePath (.inr α) (.inr β)).edges :=
    (T.uniquePath (.inr α) (.inr β)).edge_firstDart hnil ▸
      List.mem_map_of_mem (f := SimpleGraph.Dart.edge)
        ((T.uniquePath (.inr α) (.inr β)).firstDart_mem_darts hnil)
  rwa [heq, ← T.arrowEdge_def] at hmem

private theorem pVal_arrowEdge_eq (T : DecoratedTree V A) (α : A) :
    T.pVal (.inr α) (T.arrowEdge α) =
      ∑ β ∈ (T.nonZeroArrowsNe α).attach,
        T.xVal (.inr α) β.1 (fun h ↦ (mem_nonZeroArrowsNe.mp β.2).2 (Sum.inr.inj h).symm) := by
  rw [T.pVal_def]
  have hgen : ∀ (S₁ S₂ : Finset A) (h1 : ∀ β ∈ S₁, Sum.inr α ≠ .inr β)
      (h2 : ∀ β ∈ S₂, Sum.inr α ≠ .inr β), S₁ = S₂ →
      (∑ β ∈ S₁.attach, T.xHatVal (.inr α) β.1 (h1 β.1 β.2)) =
        ∑ β ∈ S₂.attach, T.xHatVal (.inr α) β.1 (h2 β.1 β.2) := by rintro S _ _ _ rfl; rfl
  rw [hgen _ _ _ (fun _ hβ h ↦ (mem_nonZeroArrowsNe.mp hβ).2 (Sum.inr.inj h).symm)
    (T.arrowDir_arrowEdge_eq α)]
  exact Finset.sum_congr rfl fun β _ ↦ T.xHatVal_inr_eq_xVal _

/-- Bijection transfer identity for $F(\mathcal{T})$ along an injective arrow map covering all
nonzero arrows and preserving `f` and arrow-to-arrow `xVal`. -/
theorem F_eq_of_bij {V' A' : Type u} [Fintype V'] [Fintype A']
    (T' : DecoratedTree V' A') (T : DecoratedTree V A)
    (ιA : A' → A) (hιA : Function.Injective ιA)
    (hf : ∀ α', T'.f α' = T.f (ιA α'))
    (hzero : ∀ α ∈ T.nonZeroArrows, ∃ α', ιA α' = α)
    (hxVal : ∀ α' β' (h' : Sum.inr α' ≠ .inr β') (h : Sum.inr (ιA α') ≠ .inr (ιA β')),
      T'.xVal (.inr α') β' h' = T.xVal (.inr (ιA α')) (ιA β') h) :
    T'.F = T.F := by
  classical
  rw [T'.F_def, T.F_def]
  refine Finset.sum_bij (fun α' _ ↦ ιA α')
    (fun α' hα' ↦ by rw [mem_nonZeroArrows] at hα' ⊢; rwa [← hf α'])
    (fun _ _ _ _ h ↦ hιA h)
    (fun α hα ↦ by
      obtain ⟨α', rfl⟩ := hzero α hα
      exact ⟨α', by rw [mem_nonZeroArrows] at hα ⊢; rwa [hf α'], rfl⟩)
    (fun α' _ ↦ ?_)
  congr 1
  rw [T'.arrowF_def, T.arrowF_def, hf α', T'.pVal_arrowEdge_eq α', T.pVal_arrowEdge_eq (ιA α')]
  congr 1
  refine Finset.sum_bij (fun β' _ ↦
      ⟨ιA β'.1, mem_nonZeroArrowsNe.mpr ⟨mem_nonZeroArrows.mpr (by
        rw [← hf]; exact mem_nonZeroArrows.mp (mem_nonZeroArrowsNe.mp β'.2).1),
        fun h ↦ (mem_nonZeroArrowsNe.mp β'.2).2 (hιA h)⟩⟩)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ h ↦ Subtype.ext (hιA (congrArg Subtype.val h)))
    (fun β _ ↦ by
      have hβmem := mem_nonZeroArrowsNe.mp β.2
      obtain ⟨β', hβ'⟩ := hzero β.1 hβmem.1
      exact ⟨⟨β', mem_nonZeroArrowsNe.mpr ⟨mem_nonZeroArrows.mpr (by
        rw [hf, hβ']; exact mem_nonZeroArrows.mp hβmem.1),
        fun h ↦ hβmem.2 (h ▸ hβ'.symm)⟩⟩, Finset.mem_attach _ _, Subtype.ext hβ'⟩)
    (fun β' _ ↦ hxVal α' β'.1 _ _)

/-- Bijection transfer identity for cell multiplicity $N_x$ along an injective arrow map
covering all nonzero arrows and preserving `xVal`. -/
theorem mult_eq_of_xVal_eq {V' A' : Type u} [Fintype V'] [Fintype A']
    (T' : DecoratedTree V' A') (T : DecoratedTree V A)
    (ιA : A' → A) (hιA : Function.Injective ιA) (hf : ∀ α', T'.f α' = T.f (ιA α'))
    (hzero : ∀ α ∈ T.nonZeroArrows, ∃ α', ιA α' = α) (x' : V' ⊕ A') (x : V ⊕ A)
    (hne_iff : ∀ α', x' ≠ .inr α' ↔ x ≠ .inr (ιA α'))
    (hxVal : ∀ α' (h' : x' ≠ .inr α') (h : x ≠ .inr (ιA α')),
      T'.xVal x' α' h' = T.xVal x (ιA α') h) :
    T'.mult x' = T.mult x := by
  classical
  rw [T'.mult_def, T.mult_def]
  refine Finset.sum_bij (fun (a : { a : A' // x' ≠ .inr a }) _ ↦
      (⟨ιA a.1, (hne_iff a.1).mp a.2⟩ : { b : A // x ≠ .inr b }))
    (fun a ha ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, mem_nonZeroArrows] at ha ⊢; rwa [← hf a.1])
    (fun _ _ _ _ heq ↦ Subtype.ext (hιA (congrArg Subtype.val heq)))
    (fun b hb ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hb
      obtain ⟨a', ha'⟩ := hzero b.1 hb
      exact ⟨⟨a', (hne_iff a').mpr (ha'.symm ▸ b.2)⟩, by
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, mem_nonZeroArrows, hf a', ha']
        exact mem_nonZeroArrows.mp hb, Subtype.ext ha'⟩)
    (fun a _ ↦ hxVal a.1 a.2 _)

end Helpers

/-! ### Deleting a dead end decorated by `1` or a pending vertex decorated by `1` -/

section LeafDeletion

variable {V A : Type u} [Fintype V] [Fintype A]

private theorem deleteLeaf_is_tree (T : DecoratedTree V A) {V' A' : Type u}
    (ιV : V' → V) (hιV : Function.Injective ιV) (ιA : A' → A) (hιA : Function.Injective ιA)
    {t : V ⊕ A} (ht : T.valency t = 1) (hne : ∀ x', Sum.map ιV ιA x' ≠ t)
    (hsurj : ∀ x, x ≠ t → ∃ x', Sum.map ιV ιA x' = x) :
    ∀ x y : V' ⊕ A', ∃! p : (T.graph.comap (Sum.map ιV ιA)).Walk x y, p.IsPath := by
  classical
  let ι := Sum.map ιV ιA
  have hι : Function.Injective ι := hιV.sumMap hιA
  intro x y
  have hnot_supp : t ∉ (T.uniquePath (ι x) (ι y)).support := by
    intro hmem
    obtain ⟨p₁, p₂, _, _, heq⟩ :=
      (T.uniquePath_isPath (ι x) (ι y)).mem_support_iff_exists_append.mp hmem
    have hnil₁ : ¬p₁.Nil := SimpleGraph.Walk.not_nil_of_ne (hne x)
    have hnil₂ : ¬p₂.Nil := SimpleGraph.Walk.not_nil_of_ne (hne y).symm
    have heq_nb : p₁.penultimate = p₂.snd := T.unique_neighbor_of_valency_one ht
      (p₁.adj_penultimate hnil₁).symm (p₂.adj_snd hnil₂)
    have hnd := (T.uniquePath_isPath (ι x) (ι y)).support_nodup
    rw [heq, SimpleGraph.Walk.support_append] at hnd
    have hmem₁ : p₁.penultimate ∈ p₁.support := p₁.getVert_mem_support (p₁.length - 1)
    exact (List.disjoint_of_nodup_append hnd) hmem₁ (heq_nb ▸ p₂.snd_mem_tail_support hnil₂)
  have hlift : ∀ (a b : V ⊕ A) (q : T.graph.Walk a b),
      t ∉ q.support → ∀ a' b', ι a' = a → ι b' = b → Nonempty ((T.graph.comap ι).Walk a' b') := by
    intro a b q
    induction q with
    | nil =>
      intro _ a' b' ha hb
      exact hι (ha.trans hb.symm) ▸ ⟨.nil⟩
    | @cons u w z hadj q ih =>
      intro hq a' b' ha hb
      subst ha hb
      rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hq
      obtain ⟨w', hw'⟩ := hsurj w (fun h ↦ hq.2 (h ▸ q.start_mem_support))
      obtain ⟨q'⟩ := ih hq.2 w' b' hw' rfl
      have hadj' : (T.graph.comap ι).Adj a' w' := by
        change T.graph.Adj (ι a') (ι w'); dsimp only [ι]; rwa [hw']
      exact ⟨.cons hadj' q'⟩
  obtain ⟨w'⟩ := hlift (ι x) (ι y) (T.uniquePath (ι x) (ι y)) hnot_supp x y rfl rfl
  refine ⟨w'.toPath.1, w'.toPath.2, fun q hq ↦ ?_⟩
  let emb := SimpleGraph.Embedding.comap ⟨ι, hι⟩ T.graph
  apply walk_map_injective emb.toHom hι
  exact (T.uniquePath_eq_of_isPath (hq.map (f := emb.toHom) hι)).symm.trans
    (T.uniquePath_eq_of_isPath (w'.toPath.2.map (f := emb.toHom) hι))

private theorem deleteLeaf_arrow_valency_one (T : DecoratedTree V A) {V' A' : Type u}
    (ιV : V' → V) (hιV : Function.Injective ιV) (ιA : A' → A) (hιA : Function.Injective ιA)
    {v₀ : V} {t : V ⊕ A} (ht : T.valency t = 1) (hv₀ : T.graph.Adj (.inl v₀) t)
    (hsurj : ∀ x, x ≠ t → ∃ x', Sum.map ιV ιA x' = x) (α' : A') :
    Set.ncard ((T.graph.comap (Sum.map ιV ιA)).incidenceSet (.inr α')) = 1 := by
  let ι := Sum.map ιV ιA
  have hι : Function.Injective ι := hιV.sumMap hιA
  have hnb_ne : T.arrowNeighbor (ιA α') ≠ t := fun h ↦ by
    have heq := T.unique_neighbor_of_valency_one ht
      ((h ▸ T.arrowNeighbor_adj (ιA α')).symm) hv₀.symm
    cases heq
  obtain ⟨y', hy'⟩ := hsurj (T.arrowNeighbor (ιA α')) hnb_ne
  rw [Set.ncard_eq_one]
  refine ⟨s(.inr α', y'), ?_⟩
  ext e
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨he, hα⟩
    have hadj : (T.graph.comap ι).Adj (.inr α') (Sym2.Mem.other hα) :=
      (T.graph.comap ι).mem_edgeSet.mp ((Sym2.other_spec hα).symm ▸ he)
    have hadjT : T.graph.Adj (.inr (ιA α')) (ι (Sym2.Mem.other hα)) := hadj
    rw [← Sym2.other_spec hα, hι ((T.adj_inr_iff.mp hadjT).trans hy'.symm)]
  · rintro rfl
    refine ⟨(T.graph.comap ι).mem_edgeSet.mpr ?_, Sym2.mem_mk_left _ _⟩
    change T.graph.Adj (.inr (ιA α')) (ι y')
    dsimp only [ι]; rw [hy']; exact T.arrowNeighbor_adj (ιA α')

private theorem deleteLeaf_valency_v (T : DecoratedTree V A)
    {V' A' : Type u} [Fintype V'] [Fintype A'] (T' : DecoratedTree V' A')
    (ιV : V' → V) (hιV : Function.Injective ιV) (ιA : A' → A) (hιA : Function.Injective ιA)
    (hgraph : T'.graph = T.graph.comap (Sum.map ιV ιA)) {v : V} {v' : V'} (hv' : ιV v' = v)
    {t : V ⊕ A} (hv₀ : T.graph.Adj (.inl v) t) (hne : ∀ x', Sum.map ιV ιA x' ≠ t)
    (hsurj : ∀ x, x ≠ t → ∃ x', Sum.map ιV ιA x' = x) :
    T.valency (.inl v) = T'.valency (.inl v') + 1 := by
  let ι := Sum.map ιV ιA
  have hι : Function.Injective ι := hιV.sumMap hιA
  rw [T.valency_eq_ncard_neighborSet, T'.valency_eq_ncard_neighborSet]
  have heq : T.graph.neighborSet (.inl v) = insert t (ι '' (T'.graph.neighborSet (.inl v'))) := by
    ext z
    simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_image, hgraph,
      SimpleGraph.comap_adj, Sum.map_inl, hv']
    refine ⟨fun hz ↦ ?_, by rintro (rfl | ⟨z', hz', rfl⟩) <;> [exact hv₀; exact hz']⟩
    by_cases hzt : z = t
    · exact Or.inl hzt
    · obtain ⟨z', rfl⟩ := hsurj z hzt; exact Or.inr ⟨z', hz, rfl⟩
  have hnot_mem : t ∉ ι '' (T'.graph.neighborSet (.inl v')) := fun ⟨z', _, hz'⟩ ↦ hne z' hz'
  rw [heq, Set.ncard_insert_of_notMem hnot_mem (Set.toFinite _),
    Set.ncard_image_of_injective _ hι]

private theorem deleteLeaf_valency_of_ne (T : DecoratedTree V A)
    {V' A' : Type u} [Fintype V'] [Fintype A'] (T' : DecoratedTree V' A')
    (ιV : V' → V) (hιV : Function.Injective ιV) (ιA : A' → A) (hιA : Function.Injective ιA)
    (hgraph : T'.graph = T.graph.comap (Sum.map ιV ιA)) {v : V} {t : V ⊕ A}
    (ht : T.valency t = 1) (hv₀ : T.graph.Adj (.inl v) t)
    (hsurj : ∀ x, x ≠ t → ∃ x', Sum.map ιV ιA x' = x)
    {x' : V' ⊕ A'} (hx' : Sum.map ιV ιA x' ≠ .inl v) :
    T'.valency x' = T.valency (Sum.map ιV ιA x') := by
  let ι := Sum.map ιV ιA
  have hι : Function.Injective ι := hιV.sumMap hιA
  rw [T.valency_eq_ncard_neighborSet, T'.valency_eq_ncard_neighborSet]
  have heq : T.graph.neighborSet (ι x') = ι '' (T'.graph.neighborSet x') := by
    ext z
    simp only [SimpleGraph.mem_neighborSet, Set.mem_image, hgraph, SimpleGraph.comap_adj]
    refine ⟨fun hz ↦ ?_, fun ⟨z', hz', heq'⟩ ↦ heq' ▸ hz'⟩
    obtain ⟨z', rfl⟩ := hsurj z (fun h ↦
      hx' (T.unique_neighbor_of_valency_one ht (h ▸ hz).symm hv₀.symm))
    exact ⟨z', hz, rfl⟩
  rw [heq, Set.ncard_image_of_injective _ hι]

private theorem deleteLeaf_invariance (T : DecoratedTree V A)
    {V' A' : Type u} [Fintype V'] [Fintype A'] (T' : DecoratedTree V' A')
    (ιV : V' → V) (hιV : Function.Injective ιV) (ιA : A' → A) (hιA : Function.Injective ιA)
    (hadj_iff : ∀ x y : V' ⊕ A',
      T'.graph.Adj x y ↔ T.graph.Adj (Sum.map ιV ιA x) (Sum.map ιV ιA y))
    (hf : ∀ α', T'.f α' = T.f (ιA α'))
    (hdec : ∀ (x y : V' ⊕ A') (h' : T'.graph.Adj x y)
      (h : T.graph.Adj (Sum.map ιV ιA x) (Sum.map ιV ιA y)), T'.adjDec h' = T.adjDec h)
    {v : V} {v' : V'} (hv' : ιV v' = v) {t : V ⊕ A} (ht : T.valency t = 1)
    (hv₀ : T.graph.Adj (.inl v) t) (ht_zero : T.IsZeroCell t) (hq : T.adjDec hv₀ = 1)
    (hne : ∀ x', Sum.map ιV ιA x' ≠ t) (hsurj : ∀ x, x ≠ t → ∃ x', Sum.map ιV ιA x' = x) :
    (∀ x' : V' ⊕ A', T'.mult x' = T.mult (Sum.map ιV ιA x')) ∧ T'.M = T.M ∧ T'.F = T.F := by
  classical
  have hι : Function.Injective (Sum.map ιV ιA) := hιV.sumMap hιA
  have hgraph : T'.graph = T.graph.comap (Sum.map ιV ιA) := by ext x y; exact hadj_iff x y
  let φ : T'.graph →g T.graph := ⟨Sum.map ιV ιA, fun {x y} h ↦ (hadj_iff x y).mp h⟩
  have hzero_surj : ∀ α ∈ T.nonZeroArrows, ∃ α', ιA α' = α := fun α hα ↦ by
    obtain ⟨x', hx'⟩ := hsurj (.inr α)
      (fun h ↦ (T.ne_inr_of_isZeroCell_of_mem_nonZeroArrows ht_zero hα) h.symm)
    rcases x' with w' | α' <;> [simp at hx'; exact ⟨α', Sum.inr.inj hx'⟩]
  have hpath_eq : ∀ x' y' : V' ⊕ A',
      T.uniquePath (Sum.map ιV ιA x') (Sum.map ιV ιA y') = (T'.uniquePath x' y').map φ :=
    fun x' y' ↦ T.uniquePath_eq_of_isPath ((T'.uniquePath_isPath x' y').map (f := φ) hι)
  have hpathBigQ_eq : ∀ (x' y' u' : V' ⊕ A'),
      T'.pathBigQ (T'.uniquePath x' y') u' =
        T.pathBigQ (T.uniquePath (Sum.map ιV ιA x') (Sum.map ιV ιA y')) (Sum.map ιV ιA u') := by
    intro x' y' u'
    let p' := T'.uniquePath x' y'
    let p := T.uniquePath (Sum.map ιV ιA x') (Sum.map ιV ιA y')
    have hp_edges : p.edges = p'.edges.map (Sym2.map (Sum.map ιV ιA)) := by
      change (T.uniquePath (Sum.map ιV ιA x') (Sum.map ιV ιA y')).edges = _
      rw [hpath_eq x' y', SimpleGraph.Walk.edges_map]; rfl
    rw [T'.pathBigQ_eq_prod_neighbors, T.pathBigQ_eq_prod_neighbors]
    let S' := (Set.toFinite { z : { z : V' ⊕ A' // T'.graph.Adj u' z } |
      s(u', z.1) ∉ p'.edges }).toFinset
    let S := (Set.toFinite { z : { z : V ⊕ A // T.graph.Adj (Sum.map ιV ιA u') z } |
      s(Sum.map ιV ιA u', z.1) ∉ p.edges }).toFinset
    have hbij : ∏ z' ∈ S', T'.adjDec z'.2 = ∏ z ∈ S.filter (fun z ↦ z.1 ≠ t), T.adjDec z.2 :=
      Finset.prod_bij (fun z' _ ↦ ⟨Sum.map ιV ιA z'.1, (hadj_iff u' z'.1).mp z'.2⟩)
        (fun z' hz' ↦ by
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz'
          rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
          refine ⟨?_, hne z'.1⟩
          dsimp only; rw [hp_edges, List.mem_map]
          rintro ⟨e0, he0, heq⟩
          have heq' : Sym2.map (Sum.map ιV ιA) e0 =
              Sym2.map (Sum.map ιV ιA) s(u', z'.1) := heq
          exact hz' ((sym2_map_injective hι heq') ▸ he0))
        (fun _ _ _ _ heq ↦ Subtype.ext (hι (congrArg Subtype.val heq)))
        (fun z hz ↦ by
          rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz
          obtain ⟨z', hz'_eq⟩ := hsurj z.1 hz.2
          refine ⟨⟨z', (hadj_iff u' z').mpr (hz'_eq ▸ z.2)⟩, ?_, Subtype.ext hz'_eq⟩
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
          exact fun hm ↦ hz.1 (hp_edges ▸ List.mem_map.mpr ⟨s(u', z'), hm, by simp [hz'_eq]⟩))
        (fun z' _ ↦ hdec u' z'.1 z'.2 _)
    rw [hbij]
    refine Finset.prod_subset (Finset.filter_subset _ S) (fun z _ hnot ↦ ?_)
    have hzt : z.1 = t := by rw [Finset.mem_filter] at hnot; tauto
    have hu_eq : Sum.map ιV ιA u' = .inl v :=
      T.unique_neighbor_of_valency_one ht (hzt ▸ z.2).symm hv₀.symm
    exact (adjDec_congr T hu_eq hzt z.2 hv₀).trans hq
  have hxVal_eq : ∀ (x' : V' ⊕ A') (α' : A')
      (h' : x' ≠ .inr α') (h : Sum.map ιV ιA x' ≠ .inr (ιA α')),
      T'.xVal x' α' h' = T.xVal (Sum.map ιV ιA x') (ιA α') h := by
    intro x' α' h' h
    rw [T'.xVal_eq_f_mul_prod_support, T.xVal_eq_f_mul_prod_support, hf α']
    congr 1
    have hsupp : (Set.toFinite { u : V ⊕ A |
        u ∈ (T.uniquePath (Sum.map ιV ιA x') (.inr (ιA α'))).support }).toFinset =
        ((Set.toFinite { u' : V' ⊕ A' |
          u' ∈ (T'.uniquePath x' (.inr α')).support }).toFinset).image (Sum.map ιV ιA) := by
      ext u
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_image]
      change u ∈ (T.uniquePath (Sum.map ιV ιA x') (Sum.map ιV ιA (.inr α'))).support ↔ _
      rw [hpath_eq x' (.inr α'), SimpleGraph.Walk.support_map]
      exact List.mem_map
    rw [hsupp, Finset.prod_image (fun _ _ _ _ heq ↦ hι heq)]
    exact Finset.prod_congr rfl fun u' _ ↦ hpathBigQ_eq x' (.inr α') u'
  have hmult_eq : ∀ x' : V' ⊕ A', T'.mult x' = T.mult (Sum.map ιV ιA x') := fun x' ↦
    mult_eq_of_xVal_eq T' T ιA hιA hf hzero_surj x' (Sum.map ιV ιA x')
      (fun α' ↦ ⟨fun h' heq ↦ h' (hι heq), fun h heq ↦ h (congrArg (Sum.map ιV ιA) heq)⟩)
      (hxVal_eq x')
  have hmult_t : T.mult t = T.mult (.inl v) := by
    rw [T.mult_eq_sum_nonZeroArrows ht_zero, T.mult_eq_sum_nonZeroArrows (T.isZeroCell_inl v)]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hne_tβ : t ≠ .inr β.1 := T.ne_inr_of_isZeroCell_of_mem_nonZeroArrows ht_zero β.2
    have hnil_t : ¬(T.uniquePath t (.inr β.1)).Nil := SimpleGraph.Walk.not_nil_of_ne hne_tβ
    have hsnd_t : (T.uniquePath t (.inr β.1)).snd = .inl v :=
      T.unique_neighbor_of_valency_one ht ((T.uniquePath t (.inr β.1)).adj_snd hnil_t) hv₀.symm
    have hmem_t : s(.inl v, t) ∈ (T.uniquePath t (.inr β.1)).edges := by
      rw [Sym2.eq_swap, ← hsnd_t]
      exact (T.uniquePath t (.inr β.1)).edge_firstDart hnil_t ▸
        List.mem_map_of_mem ((T.uniquePath t (.inr β.1)).firstDart_mem_darts hnil_t)
    have hnot_v : s(.inl v, t) ∉ (T.uniquePath (.inl v) (.inr β.1)).edges := by
      rcases T.adj_uniquePath_dichotomy hv₀ (.inr β.1) with ⟨_, _, _, h2⟩ | ⟨_, _, h1, _⟩
      · exact (h2 hmem_t).elim
      · exact h1
    rw [T.xVal_eq_adjDec_mul_xHatVal_of_not_mem_edges hv₀ Sum.inl_ne_inr hne_tβ hnot_v, hq,
      one_mul, T.xVal_eq_adjBigQ_mul_xHatVal t β.1 hne_tβ]
    have hQ1 : T.adjBigQ ((T.uniquePath t (.inr β.1)).adj_snd hnil_t) = 1 := by
      rw [← T.bigQ_mk]; exact T.bigQ_eq_one_of_valency_eq_one _ _ ht
    rw [hQ1, one_mul]
  refine ⟨hmult_eq, ?_,
    F_eq_of_bij T' T ιA hιA hf hzero_surj (fun α' β' h' h ↦ hxVal_eq (.inr α') β' h' h)⟩
  rw [T'.M_def, T.M_def]
  congr 1
  have ht_mem : t ∈ T.zeroCells := T.mem_zeroCells.mpr ht_zero
  have hv_mem : (.inl v : V ⊕ A) ∈ T.zeroCells.erase t :=
    Finset.mem_erase.mpr ⟨hv₀.ne, T.mem_zeroCells.mpr (T.isZeroCell_inl v)⟩
  have hv'_mem : (.inl v' : V' ⊕ A') ∈ T'.zeroCells := T'.mem_zeroCells.mpr (T'.isZeroCell_inl v')
  rw [← Finset.add_sum_erase _ _ ht_mem, ← Finset.add_sum_erase _ _ hv_mem,
    ← Finset.add_sum_erase _ _ hv'_mem]
  have hrest : ∑ x' ∈ T'.zeroCells.erase (.inl v'), T'.mult x' * ((T'.valency x' : ℤ) - 2) =
      ∑ x ∈ (T.zeroCells.erase t).erase (.inl v), T.mult x * ((T.valency x : ℤ) - 2) :=
    Finset.sum_bij (fun x' _ ↦ Sum.map ιV ιA x')
      (fun x' hx' ↦ by
        rw [Finset.mem_erase, T'.mem_zeroCells] at hx'
        rw [Finset.mem_erase, Finset.mem_erase, T.mem_zeroCells]
        refine ⟨fun heq ↦ hx'.1 ?_, hne x', ?_⟩
        · rcases x' with w' | α'
          · exact congrArg Sum.inl (hιV ((Sum.inl.inj heq).trans hv'.symm))
          · cases heq
        · rcases x' with w' | α'
          · exact T.isZeroCell_inl _
          · simp only [Sum.map_inr, isZeroCell_inr, mem_zeroArrows]
            exact (hf α').symm.trans (T'.mem_zeroArrows.mp (T'.isZeroCell_inr.mp hx'.2)))
      (fun _ _ _ _ heq ↦ hι heq)
      (fun x hx ↦ by
        rw [Finset.mem_erase, Finset.mem_erase, T.mem_zeroCells] at hx
        obtain ⟨x', rfl⟩ := hsurj x hx.2.1
        refine ⟨x', Finset.mem_erase.mpr ⟨fun h0 ↦ hx.1 (by simp [h0, hv']), ?_⟩, rfl⟩
        rw [T'.mem_zeroCells]
        rcases x' with w' | α'
        · exact T'.isZeroCell_inl w'
        · simp only [isZeroCell_inr, mem_zeroArrows, hf α']
          exact T.mem_zeroArrows.mp (T.isZeroCell_inr.mp hx.2.2))
      (fun x' hx' ↦ by
        have hne_v : Sum.map ιV ιA x' ≠ .inl v := fun heq ↦ (Finset.mem_erase.mp hx').1 (by
          rcases x' with w' | α'
          · exact congrArg Sum.inl (hιV ((Sum.inl.inj heq).trans hv'.symm))
          · cases heq)
        rw [hmult_eq x', deleteLeaf_valency_of_ne T T' ιV hιV ιA hιA hgraph ht hv₀ hsurj hne_v])
  rw [hrest, (by simpa [hv'] using hmult_eq (.inl v') : T'.mult (.inl v') = T.mult (.inl v)),
    hmult_t, deleteLeaf_valency_v T T' ιV hιV ιA hιA hgraph hv' hv₀ hne hsurj, ht]
  push_cast; ring

/-- Lift a `0`-cell distinct from arrow `α` into `V ⊕ { β : A // β ≠ α }`. -/
@[expose] def liftNeArrow {α : A} : ∀ x : V ⊕ A, x ≠ .inr α → V ⊕ { β : A // β ≠ α }
  | .inl w, _ => .inl w
  | .inr β, hx => .inr ⟨β, fun h ↦ hx (h ▸ rfl)⟩

omit [Fintype V] [Fintype A] in
@[simp] theorem liftNeArrow_inl {α : A} (w : V) (hx : (.inl w : V ⊕ A) ≠ .inr α) :
    liftNeArrow (.inl w) hx = .inl w := rfl

omit [Fintype V] [Fintype A] in
@[simp] theorem liftNeArrow_inr {α : A} (β : A) (hx : (.inr β : V ⊕ A) ≠ .inr α) :
    liftNeArrow (.inr β) hx = .inr ⟨β, fun h ↦ hx (h ▸ rfl)⟩ := rfl

omit [Fintype V] [Fintype A] in
@[simp] theorem liftNeArrow_spec {α : A} (x : V ⊕ A) (hx : x ≠ .inr α) :
    Sum.map id Subtype.val (liftNeArrow x hx) = x := by cases x <;> rfl

omit [Fintype V] [Fintype A] in
theorem deadEnd_ne {α : A} (x' : V ⊕ { β : A // β ≠ α }) :
    Sum.map id Subtype.val x' ≠ .inr α := by
  rcases x' with w | ⟨β, hβ⟩
  · simp
  · simp [hβ]

/-- Lift a `0`-cell distinct from vertex `t` into `{ w : V // w ≠ t } ⊕ A`. -/
@[expose] def liftNeVert {t : V} : ∀ x : V ⊕ A, x ≠ .inl t → { w : V // w ≠ t } ⊕ A
  | .inl w, hx => .inl ⟨w, fun h ↦ hx (h ▸ rfl)⟩
  | .inr α, _ => .inr α

omit [Fintype V] [Fintype A] in
@[simp] theorem liftNeVert_inl {t : V} (w : V) (hx : (.inl w : V ⊕ A) ≠ .inl t) :
    liftNeVert (.inl w) hx = .inl ⟨w, fun h ↦ hx (h ▸ rfl)⟩ := rfl

omit [Fintype V] [Fintype A] in
@[simp] theorem liftNeVert_inr {t : V} (α : A) (hx : (.inr α : V ⊕ A) ≠ .inl t) :
    liftNeVert (.inr α) hx = .inr α := rfl

omit [Fintype V] [Fintype A] in
@[simp] theorem liftNeVert_spec {t : V} (x : V ⊕ A) (hx : x ≠ .inl t) :
    Sum.map Subtype.val id (liftNeVert x hx) = x := by cases x <;> rfl

omit [Fintype V] [Fintype A] in
theorem pendingVert_ne {t : V} (x' : { w : V // w ≠ t } ⊕ A) :
    Sum.map Subtype.val id x' ≠ .inl t := by
  rcases x' with ⟨w, hw⟩ | α
  · simp [hw]
  · simp

/-- Deleting an arrow `α` adjacent to `v` without requiring $f(\alpha) = 0$ or $q(e, v) = 1$. -/
noncomputable def deleteDeadEndGeneral [DecidableEq A] (T : DecoratedTree V A) {v : V} {α : A}
    (hadj : T.graph.Adj (.inl v) (.inr α)) : DecoratedTree V { β : A // β ≠ α } :=
  DecoratedTree.ofAdjDec (T.graph.comap (Sum.map id Subtype.val))
    (deleteLeaf_is_tree T id Function.injective_id Subtype.val Subtype.val_injective
      (T.valency_inr α) deadEnd_ne (fun x hx ↦ ⟨liftNeArrow x hx, liftNeArrow_spec x hx⟩))
    (deleteLeaf_arrow_valency_one T id Function.injective_id Subtype.val Subtype.val_injective
      (T.valency_inr α) hadj (fun x hx ↦ ⟨liftNeArrow x hx, liftNeArrow_spec x hx⟩))
    (fun α' ↦ T.f α'.1) (fun _ _ h ↦ T.adjDec h) (fun _ _ h ↦ T.adjDec_inr h)
    (fun _ _ _ hy hz hyz ↦ T.gcd_adjDec_eq_one hy hz
      (fun h ↦ hyz ((Function.injective_id.sumMap Subtype.val_injective) h)))

@[simp, grind =]
theorem deleteDeadEndGeneral_adj_iff [DecidableEq A] (T : DecoratedTree V A) {v : V} {α : A}
    (hadj : T.graph.Adj (.inl v) (.inr α)) (x y : V ⊕ { β : A // β ≠ α }) :
    (T.deleteDeadEndGeneral hadj).graph.Adj x y ↔
      T.graph.Adj (Sum.map id Subtype.val x) (Sum.map id Subtype.val y) := by rfl

@[simp, grind =]
theorem deleteDeadEndGeneral_f_apply [DecidableEq A] (T : DecoratedTree V A) {v : V} {α : A}
    (hadj : T.graph.Adj (.inl v) (.inr α)) (β : { β : A // β ≠ α }) :
    (T.deleteDeadEndGeneral hadj).f β = T.f β.1 := by rfl

@[simp, grind =]
theorem deleteDeadEndGeneral_adjDec [DecidableEq A] (T : DecoratedTree V A) {v : V} {α : A}
    (hadj : T.graph.Adj (.inl v) (.inr α)) {x y : V ⊕ { β : A // β ≠ α }}
    (h : (T.deleteDeadEndGeneral hadj).graph.Adj x y) :
    (T.deleteDeadEndGeneral hadj).adjDec h =
      T.adjDec ((T.deleteDeadEndGeneral_adj_iff hadj x y).mp h) :=
  ofAdjDec_adjDec _ _ _ _ _ _ _ h

theorem valency_deleteDeadEndGeneral_v [DecidableEq A] (T : DecoratedTree V A) {v : V} {α : A}
    (hadj : T.graph.Adj (.inl v) (.inr α)) :
    T.valency (.inl v) = (T.deleteDeadEndGeneral hadj).valency (.inl v) + 1 :=
  deleteLeaf_valency_v T (T.deleteDeadEndGeneral hadj) id Function.injective_id
    Subtype.val Subtype.val_injective rfl rfl hadj deadEnd_ne
    (fun x hx ↦ ⟨liftNeArrow x hx, liftNeArrow_spec x hx⟩)

theorem valency_deleteDeadEndGeneral_of_ne [DecidableEq A] (T : DecoratedTree V A) {v : V} {α : A}
    (hadj : T.graph.Adj (.inl v) (.inr α)) {x' : V ⊕ { β : A // β ≠ α }} (hx' : x' ≠ .inl v) :
    (T.deleteDeadEndGeneral hadj).valency x' = T.valency (Sum.map id Subtype.val x') :=
  deleteLeaf_valency_of_ne T (T.deleteDeadEndGeneral hadj) id Function.injective_id
    Subtype.val Subtype.val_injective rfl (T.valency_inr α) hadj
    (fun x hx ↦ ⟨liftNeArrow x hx, liftNeArrow_spec x hx⟩)
    (fun h ↦ hx' (by rcases x' with w | β <;> simp_all))

/-- Deleting a dead end $\{v, \alpha\}$ decorated by `1`, where $\alpha \in \mathcal{A}_0$ and
$q(\{v, \alpha\}, v) = 1$. -/
noncomputable def deleteDeadEnd [DecidableEq A] (T : DecoratedTree V A) {v : V} {α : A}
    (_hα : α ∈ T.zeroArrows) (hadj : T.graph.Adj (.inl v) (.inr α)) (_hq : T.adjDec hadj = 1) :
    DecoratedTree V { β : A // β ≠ α } :=
  T.deleteDeadEndGeneral hadj

theorem deleteDeadEnd_def [DecidableEq A] (T : DecoratedTree V A) {v : V} {α : A}
    (hα : α ∈ T.zeroArrows) (hadj : T.graph.Adj (.inl v) (.inr α)) (hq : T.adjDec hadj = 1) :
    T.deleteDeadEnd hα hadj hq = T.deleteDeadEndGeneral hadj := by rfl

@[simp, grind =]
theorem deleteDeadEnd_adj_iff [DecidableEq A] (T : DecoratedTree V A) {v : V} {α : A}
    (hα : α ∈ T.zeroArrows) (hadj : T.graph.Adj (.inl v) (.inr α)) (hq : T.adjDec hadj = 1)
    (x y : V ⊕ { β : A // β ≠ α }) :
    (T.deleteDeadEnd hα hadj hq).graph.Adj x y ↔
      T.graph.Adj (Sum.map id Subtype.val x) (Sum.map id Subtype.val y) := by rfl

@[simp, grind =]
theorem deleteDeadEnd_f_apply [DecidableEq A] (T : DecoratedTree V A) {v : V} {α : A}
    (hα : α ∈ T.zeroArrows) (hadj : T.graph.Adj (.inl v) (.inr α)) (hq : T.adjDec hadj = 1)
    (β : { β : A // β ≠ α }) :
    (T.deleteDeadEnd hα hadj hq).f β = T.f β.1 := by rfl

@[simp, grind =]
theorem deleteDeadEnd_adjDec [DecidableEq A] (T : DecoratedTree V A) {v : V} {α : A}
    (hα : α ∈ T.zeroArrows) (hadj : T.graph.Adj (.inl v) (.inr α)) (hq : T.adjDec hadj = 1)
    {x y : V ⊕ { β : A // β ≠ α }} (h : (T.deleteDeadEnd hα hadj hq).graph.Adj x y) :
    (T.deleteDeadEnd hα hadj hq).adjDec h =
      T.adjDec ((T.deleteDeadEnd_adj_iff hα hadj hq x y).mp h) :=
  T.deleteDeadEndGeneral_adjDec hadj h

private theorem deleteDeadEnd_invariance [DecidableEq A] (T : DecoratedTree V A) {v : V} {α : A}
    (hα : α ∈ T.zeroArrows) (hadj : T.graph.Adj (.inl v) (.inr α)) (hq : T.adjDec hadj = 1) :
    (∀ x : V ⊕ { β : A // β ≠ α },
      (T.deleteDeadEnd hα hadj hq).mult x = T.mult (Sum.map id Subtype.val x)) ∧
      (T.deleteDeadEnd hα hadj hq).M = T.M ∧ (T.deleteDeadEnd hα hadj hq).F = T.F :=
  deleteLeaf_invariance T (T.deleteDeadEnd hα hadj hq) id Function.injective_id
    Subtype.val Subtype.val_injective (T.deleteDeadEnd_adj_iff hα hadj hq) (fun _ ↦ rfl)
    (fun _ _ h' _ ↦ T.deleteDeadEnd_adjDec hα hadj hq h') rfl
    (T.valency_inr α) hadj (T.isZeroCell_inr.mpr hα) hq deadEnd_ne
    (fun y hy ↦ ⟨liftNeArrow y hy, liftNeArrow_spec y hy⟩)

/-- Deleting a dead end decorated by `1` preserves cell multiplicities $N_w$. -/
theorem mult_deleteDeadEnd [DecidableEq A] (T : DecoratedTree V A) {v : V} {α : A}
    (hα : α ∈ T.zeroArrows) (hadj : T.graph.Adj (.inl v) (.inr α)) (hq : T.adjDec hadj = 1)
    (x : V ⊕ { β : A // β ≠ α }) :
    (T.deleteDeadEnd hα hadj hq).mult x = T.mult (Sum.map id Subtype.val x) :=
  (T.deleteDeadEnd_invariance hα hadj hq).1 x

/-- Deleting a dead end decorated by `1` preserves $M(\mathcal{T})$. -/
theorem M_deleteDeadEnd [DecidableEq A] (T : DecoratedTree V A) {v : V} {α : A}
    (hα : α ∈ T.zeroArrows) (hadj : T.graph.Adj (.inl v) (.inr α)) (hq : T.adjDec hadj = 1) :
    (T.deleteDeadEnd hα hadj hq).M = T.M :=
  (T.deleteDeadEnd_invariance hα hadj hq).2.1

/-- Deleting a dead end decorated by `1` preserves $F(\mathcal{T})$. -/
theorem F_deleteDeadEnd [DecidableEq A] (T : DecoratedTree V A) {v : V} {α : A}
    (hα : α ∈ T.zeroArrows) (hadj : T.graph.Adj (.inl v) (.inr α)) (hq : T.adjDec hadj = 1) :
    (T.deleteDeadEnd hα hadj hq).F = T.F :=
  (T.deleteDeadEnd_invariance hα hadj hq).2.2

/-- Deleting a pending vertex `t` of valency `1` adjacent to `v` without requiring
$q(e, v) = 1$. -/
noncomputable def deletePendingVertexGeneral [DecidableEq V] (T : DecoratedTree V A) {v t : V}
    (hadj : T.graph.Adj (.inl v) (.inl t)) (ht : T.valency (.inl t) = 1) :
    DecoratedTree { w : V // w ≠ t } A :=
  DecoratedTree.ofAdjDec (T.graph.comap (Sum.map Subtype.val id))
    (deleteLeaf_is_tree T Subtype.val Subtype.val_injective id Function.injective_id
      ht pendingVert_ne (fun x hx ↦ ⟨liftNeVert x hx, liftNeVert_spec x hx⟩))
    (deleteLeaf_arrow_valency_one T Subtype.val Subtype.val_injective id Function.injective_id
      ht hadj (fun x hx ↦ ⟨liftNeVert x hx, liftNeVert_spec x hx⟩))
    T.f (fun _ _ h ↦ T.adjDec h) (fun _ _ h ↦ T.adjDec_inr h)
    (fun _ _ _ hy hz hyz ↦ T.gcd_adjDec_eq_one hy hz
      (fun h ↦ hyz ((Subtype.val_injective.sumMap Function.injective_id) h)))

@[simp, grind =]
theorem deletePendingVertexGeneral_adj_iff [DecidableEq V] (T : DecoratedTree V A) {v t : V}
    (hadj : T.graph.Adj (.inl v) (.inl t)) (ht : T.valency (.inl t) = 1)
    (x y : { w : V // w ≠ t } ⊕ A) :
    (T.deletePendingVertexGeneral hadj ht).graph.Adj x y ↔
      T.graph.Adj (Sum.map Subtype.val id x) (Sum.map Subtype.val id y) := by rfl

@[simp, grind =]
theorem deletePendingVertexGeneral_f_apply [DecidableEq V] (T : DecoratedTree V A) {v t : V}
    (hadj : T.graph.Adj (.inl v) (.inl t)) (ht : T.valency (.inl t) = 1) (α : A) :
    (T.deletePendingVertexGeneral hadj ht).f α = T.f α := by rfl

@[simp, grind =]
theorem deletePendingVertexGeneral_adjDec [DecidableEq V] (T : DecoratedTree V A) {v t : V}
    (hadj : T.graph.Adj (.inl v) (.inl t)) (ht : T.valency (.inl t) = 1)
    {x y : { w : V // w ≠ t } ⊕ A} (h : (T.deletePendingVertexGeneral hadj ht).graph.Adj x y) :
    (T.deletePendingVertexGeneral hadj ht).adjDec h =
      T.adjDec ((T.deletePendingVertexGeneral_adj_iff hadj ht x y).mp h) :=
  ofAdjDec_adjDec _ _ _ _ _ _ _ h

theorem valency_deletePendingVertexGeneral_v [DecidableEq V] (T : DecoratedTree V A) {v t : V}
    (hadj : T.graph.Adj (.inl v) (.inl t)) (ht : T.valency (.inl t) = 1) :
    T.valency (.inl v) =
      (T.deletePendingVertexGeneral hadj ht).valency
        (.inl ⟨v, fun h ↦ hadj.ne (congrArg Sum.inl h)⟩) + 1 :=
  deleteLeaf_valency_v T (T.deletePendingVertexGeneral hadj ht)
    Subtype.val Subtype.val_injective id Function.injective_id rfl rfl hadj pendingVert_ne
    (fun x hx ↦ ⟨liftNeVert x hx, liftNeVert_spec x hx⟩)

theorem valency_deletePendingVertexGeneral_of_ne [DecidableEq V] (T : DecoratedTree V A) {v t : V}
    (hadj : T.graph.Adj (.inl v) (.inl t)) (ht : T.valency (.inl t) = 1)
    {x' : { w : V // w ≠ t } ⊕ A} (hx' : Sum.map Subtype.val id x' ≠ .inl v) :
    (T.deletePendingVertexGeneral hadj ht).valency x' = T.valency (Sum.map Subtype.val id x') :=
  deleteLeaf_valency_of_ne T (T.deletePendingVertexGeneral hadj ht)
    Subtype.val Subtype.val_injective id Function.injective_id rfl ht hadj
    (fun x hx ↦ ⟨liftNeVert x hx, liftNeVert_spec x hx⟩) hx'

/-- Deleting a pending vertex `t` decorated by `1`, where $v, t \in \mathcal{V}$, $\delta_t = 1$,
and $q(\{v, t\}, v) = 1$. -/
noncomputable def deletePendingVertex [DecidableEq V] (T : DecoratedTree V A) {v t : V}
    (hadj : T.graph.Adj (.inl v) (.inl t)) (ht : T.valency (.inl t) = 1)
    (_hq : T.adjDec hadj = 1) : DecoratedTree { w : V // w ≠ t } A :=
  T.deletePendingVertexGeneral hadj ht

theorem deletePendingVertex_def [DecidableEq V] (T : DecoratedTree V A) {v t : V}
    (hadj : T.graph.Adj (.inl v) (.inl t)) (ht : T.valency (.inl t) = 1)
    (hq : T.adjDec hadj = 1) :
    T.deletePendingVertex hadj ht hq = T.deletePendingVertexGeneral hadj ht := by rfl

@[simp, grind =]
theorem deletePendingVertex_adj_iff [DecidableEq V] (T : DecoratedTree V A) {v t : V}
    (hadj : T.graph.Adj (.inl v) (.inl t)) (ht : T.valency (.inl t) = 1)
    (hq : T.adjDec hadj = 1) (x y : { w : V // w ≠ t } ⊕ A) :
    (T.deletePendingVertex hadj ht hq).graph.Adj x y ↔
      T.graph.Adj (Sum.map Subtype.val id x) (Sum.map Subtype.val id y) := by rfl

@[simp, grind =]
theorem deletePendingVertex_f_apply [DecidableEq V] (T : DecoratedTree V A) {v t : V}
    (hadj : T.graph.Adj (.inl v) (.inl t)) (ht : T.valency (.inl t) = 1)
    (hq : T.adjDec hadj = 1) (α : A) :
    (T.deletePendingVertex hadj ht hq).f α = T.f α := by rfl

@[simp, grind =]
theorem deletePendingVertex_adjDec [DecidableEq V] (T : DecoratedTree V A) {v t : V}
    (hadj : T.graph.Adj (.inl v) (.inl t)) (ht : T.valency (.inl t) = 1)
    (hq : T.adjDec hadj = 1) {x y : { w : V // w ≠ t } ⊕ A}
    (h : (T.deletePendingVertex hadj ht hq).graph.Adj x y) :
    (T.deletePendingVertex hadj ht hq).adjDec h =
      T.adjDec ((T.deletePendingVertex_adj_iff hadj ht hq x y).mp h) :=
  T.deletePendingVertexGeneral_adjDec hadj ht h

private theorem deletePendingVertex_invariance [DecidableEq V] (T : DecoratedTree V A) {v t : V}
    (hadj : T.graph.Adj (.inl v) (.inl t)) (ht : T.valency (.inl t) = 1)
    (hq : T.adjDec hadj = 1) :
    (∀ x : { w : V // w ≠ t } ⊕ A,
      (T.deletePendingVertex hadj ht hq).mult x = T.mult (Sum.map Subtype.val id x)) ∧
      (T.deletePendingVertex hadj ht hq).M = T.M ∧ (T.deletePendingVertex hadj ht hq).F = T.F :=
  deleteLeaf_invariance T (T.deletePendingVertex hadj ht hq) Subtype.val Subtype.val_injective
    id Function.injective_id (T.deletePendingVertex_adj_iff hadj ht hq) (fun _ ↦ rfl)
    (fun _ _ h' _ ↦ T.deletePendingVertex_adjDec hadj ht hq h')
    (v' := ⟨v, fun h ↦ hadj.ne (congrArg Sum.inl h)⟩) rfl
    ht hadj (T.isZeroCell_inl t) hq pendingVert_ne
    (fun y hy ↦ ⟨liftNeVert y hy, liftNeVert_spec y hy⟩)

/-- Deleting a pending vertex decorated by `1` preserves cell multiplicities $N_w$. -/
theorem mult_deletePendingVertex [DecidableEq V] (T : DecoratedTree V A) {v t : V}
    (hadj : T.graph.Adj (.inl v) (.inl t)) (ht : T.valency (.inl t) = 1)
    (hq : T.adjDec hadj = 1) (x : { w : V // w ≠ t } ⊕ A) :
    (T.deletePendingVertex hadj ht hq).mult x = T.mult (Sum.map Subtype.val id x) :=
  (T.deletePendingVertex_invariance hadj ht hq).1 x

/-- Deleting a pending vertex decorated by `1` preserves $M(\mathcal{T})$. -/
theorem M_deletePendingVertex [DecidableEq V] (T : DecoratedTree V A) {v t : V}
    (hadj : T.graph.Adj (.inl v) (.inl t)) (ht : T.valency (.inl t) = 1)
    (hq : T.adjDec hadj = 1) :
    (T.deletePendingVertex hadj ht hq).M = T.M :=
  (T.deletePendingVertex_invariance hadj ht hq).2.1

/-- Deleting a pending vertex decorated by `1` preserves $F(\mathcal{T})$. -/
theorem F_deletePendingVertex [DecidableEq V] (T : DecoratedTree V A) {v t : V}
    (hadj : T.graph.Adj (.inl v) (.inl t)) (ht : T.valency (.inl t) = 1)
    (hq : T.adjDec hadj = 1) :
    (T.deletePendingVertex hadj ht hq).F = T.F :=
  (T.deletePendingVertex_invariance hadj ht hq).2.2

end LeafDeletion


end DecoratedTree

end Papers.arxiv_2409_11559
