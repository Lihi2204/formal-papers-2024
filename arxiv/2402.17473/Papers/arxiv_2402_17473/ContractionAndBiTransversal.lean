module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Ebrahimi, "A new class of
   bi-transversal matroids", arXiv:2402.17473, https://arxiv.org/abs/2402.17473. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_17473.IdenticallySelfDual

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Contraction and Bi-Transversality (`arXiv:2402.17473`, Lemma 2.1 & Theorem 1.1(b))

Formalizes Lemma 2.1 (`\label{contract}`), Theorem 1.1(b) (`\label{main}` part b), and the
corollary that every graphical transversal matroid is bi-transversal from Mahdi Ebrahimi,
*A new class of bi-transversal matroids* (`a-new-class.tex`,
`arXiv:2402.17473`).

## Main declarations

- `TM_rk_perfectSet`: `(TM G).rk (perfectSet G W) = (E(G) \ E(G.deleteVerts W)).ncard`.
- `TM_contract_perfectSet_rank`: `(TM G ／ perfectSet G W).rank = E(G.deleteVerts W).ncard`.
- `TM_contract_perfectSet`: `TM G ／ perfectSet G W` is presented by `restrictedEdgeFamily G W`
  on ground set `groundSet G \ perfectSet G W`.
- `TMDelete_isBiTransversal`, `TMDelete_isBiTransversal'`: `TM G ＼ X` is bi-transversal for
  every perfect subset `X = perfectSet G W`, and `TMDelete G W` is bi-transversal.
- `TMDelete_isGraphicalTransversal`, `TMDelete_dual_isGraphicalTransversal`: `TMDelete G W`
  and its dual are graphical transversal matroids.
- `IsGraphicalTransversal.isBiTransversalMatroid`: every graphical transversal matroid is
  bi-transversal.

## Source correspondence

- Section 1 & Section 2 (`a-new-class.tex`, lines 84, 91, 136–163):
  - Theorem 1.1(b) (`\label{main}` part b) and Lemma 2.1 (`\label{contract}`).
  - Graphical transversal matroids are bi-transversal (line 91 + Theorem 1.1(b)).
-/

public section

open Set Function
open scoped Graph Matroid

namespace Papers.arxiv_2402_17473

section Contraction

variable {α : Type*} {β : Type*}

/-- The edge set of `G.deleteVerts W` is finite whenever `E(G)` is finite. -/
lemma finite_edgeSet_deleteVerts (G : Graph α β) [Finite E(G)] (W : Set α) :
    Finite E(G.deleteVerts W) :=
  ((Set.toFinite E(G)).subset (G.deleteVerts_le (X := W)).edgeSet_mono).to_subtype

private lemma degree_mono_of_le {H G : Graph α β} [Finite E(G)] (hle : H ≤ G) (v : α) :
    H.degree v ≤ G.degree v := by
  have hfinH : (H.incidenceSet v).Finite :=
    (G.finite_incidenceSet v).subset fun _ h ↦ h.mono hle
  rw [H.degree_eq_ncard_add_ncard hfinH, G.degree_eq_ncard_add_ncard (G.finite_incidenceSet v)]
  refine add_le_add ?_ ?_
  · exact Set.ncard_le_ncard (fun _ h ↦ h.mono hle) (G.finite_incidenceSet v)
  · exact Set.ncard_le_ncard (fun _ h ↦ h.mono hle)
      ((G.finite_incidenceSet v).subset (G.loopSet_subset_incidenceSet v))

/-- Construct an orientation of `G` extending a prescribed tail assignment `tail₁` on
`E(G.deleteVerts W)` and placing the tail of every edge outside `E(G.deleteVerts W)` in `W`. -/
private lemma exists_orientation_extending (G : Graph α β) (W : Set α)
    (tail₁ : E(G.deleteVerts W) → V(G.deleteVerts W))
    (htail₁ : ∀ e, (G.deleteVerts W).Inc e.1 (tail₁ e).1) :
    ∃ o : G.Orientation,
      (∀ e : E(G), ∀ h : e.1 ∈ E(G.deleteVerts W),
        (o.tail e).1 = (tail₁ ⟨e.1, h⟩).1) ∧
      (∀ e : E(G), e.1 ∉ E(G.deleteVerts W) → (o.tail e).1 ∈ W) := by
  classical
  let tailFn : E(G) → V(G) := fun e ↦
    if h : e.1 ∈ E(G.deleteVerts W) then
      ⟨(tail₁ ⟨e.1, h⟩).1, (G.deleteVerts_le (X := W)).vertexSet_mono (tail₁ ⟨e.1, h⟩).2⟩
    else
      let hlk := G.exists_isLink_of_mem_edgeSet e.2
      if hlk.choose ∈ W then ⟨hlk.choose, hlk.choose_spec.choose_spec.left_mem⟩
      else ⟨hlk.choose_spec.choose, hlk.choose_spec.choose_spec.right_mem⟩
  have hinc : ∀ e : E(G), G.Inc e.1 (tailFn e).1 := fun e ↦ by
    dsimp only [tailFn]
    split_ifs with h1 h2
    · exact (htail₁ ⟨e.1, h1⟩).mono (G.deleteVerts_le (X := W))
    · exact (G.exists_isLink_of_mem_edgeSet e.2).choose_spec.choose_spec.inc_left
    · exact (G.exists_isLink_of_mem_edgeSet e.2).choose_spec.choose_spec.inc_right
  refine ⟨(Graph.Orientation.ofHead tailFn hinc).reverse, fun e he ↦ ?_, fun e he ↦ ?_⟩
  · rw [Graph.Orientation.reverse_tail, Graph.Orientation.ofHead_head]
    dsimp only [tailFn]
    split_ifs
    rfl
  · rw [Graph.Orientation.reverse_tail, Graph.Orientation.ofHead_head]
    dsimp only [tailFn]
    split_ifs with h2
    · exact h2
    · by_contra hnot
      have hlink := (G.exists_isLink_of_mem_edgeSet e.2).choose_spec.choose_spec
      exact he ((G.deleteVerts_isLink W).mpr ⟨hlink, h2, hnot⟩).edge_mem

private lemma tail_notMem_of_mem_deleteVerts {G : Graph α β} {W : Set α}
    (o : G.Orientation) {e : E(G)} (he : e.1 ∈ E(G.deleteVerts W)) :
    (o.tail e).1 ∉ W := by
  obtain ⟨x, y, hxy⟩ := (G.deleteVerts W).exists_isLink_of_mem_edgeSet he
  have hxy' := (G.deleteVerts_isLink W).mp hxy
  rcases (o.tail_inc e).eq_or_eq_of_isLink hxy'.1 with h | h
  · exact h ▸ hxy'.2.1
  · exact h ▸ hxy'.2.2

/-- Rank of a perfect subset `perfectSet G W` in `TM G` equals
`(E(G) \ E(G.deleteVerts W)).ncard`. -/
theorem TM_rk_perfectSet (G : Graph α β) [Finite E(G)] (W : Set α) :
    (TM G).rk (perfectSet G W) = (E(G) \ E(G.deleteVerts W)).ncard := by
  classical
  have hle : (TM G).rk (perfectSet G W) ≤ (E(G) \ E(G.deleteVerts W)).ncard := by
    rw [TM_rk_eq_maxLabelingHeight (perfectSet_subset_groundSet G W)]
    obtain ⟨φ, hφ, hht⟩ := exists_isLabeling_height_eq_maxLabelingHeight G (perfectSet G W)
    rw [← hht, labelingHeight_def]
    have hφ_inc : ∀ e v, φ e = some v → G.Inc e.1 v :=
      (isLabeling_def G (alphaVec (perfectSet G W)) φ).mp hφ |>.1
    have hφ_card := (isLabeling_iff_ncard.mp hφ).2
    have hsub : {e : E(G) | (φ e).isSome} ⊆ {e : E(G) | e.1 ∉ E(G.deleteVerts W)} := by
      intro e he he1
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp he
      obtain ⟨x, y, hxy⟩ := (G.deleteVerts W).exists_isLink_of_mem_edgeSet he1
      have hxy' := (G.deleteVerts_isLink W).mp hxy
      have hv_notW : v ∉ W := by
        rcases (hφ_inc e v hv).eq_or_eq_of_isLink hxy'.1 with h | h
        · exact h ▸ hxy'.2.1
        · exact h ▸ hxy'.2.2
      have hle0 := hφ_card v (hφ_inc e v hv).vertex_mem
      rw [alphaVec_perfectSet_of_notMem (fun h ↦ hv_notW h.2)] at hle0
      have hne : ({e' : E(G) | φ e' = some v} : Set E(G)).Nonempty := ⟨e, hv⟩
      have hpos : 0 < {e' : E(G) | φ e' = some v}.ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr hne
      omega
    have hnc : {e : E(G) | e.1 ∉ E(G.deleteVerts W)}.ncard =
        (E(G) \ E(G.deleteVerts W)).ncard := by
      refine Set.ncard_congr (fun e _ ↦ e.1) (fun e he ↦ ⟨e.2, he⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun e ⟨heG, he1⟩ ↦ ⟨⟨e, heG⟩, he1, rfl⟩)
    calc
      {e : E(G) | (φ e).isSome}.ncard ≤ {e : E(G) | e.1 ∉ E(G.deleteVerts W)}.ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = (E(G) \ E(G.deleteVerts W)).ncard := hnc
  have hge : (E(G) \ E(G.deleteVerts W)).ncard ≤ (TM G).rk (perfectSet G W) := by
    let o₁ := Graph.Orientation.ofEdgeEnds (G.deleteVerts W)
    obtain ⟨o, -, ho₂⟩ := exists_orientation_extending G W o₁.tail o₁.tail_inc
    let φ : E(G) → Option α := fun e ↦
      if e.1 ∈ E(G.deleteVerts W) then none else some (o.tail e).1
    have hφ : IsLabeling G (alphaVec (perfectSet G W)) φ := by
      rw [isLabeling_iff_ncard]
      refine ⟨fun e v hv ↦ ?_, fun v hv ↦ ?_⟩
      · dsimp only [φ] at hv
        split_ifs at hv with h1
        obtain rfl := Option.some.inj hv
        exact o.tail_inc e
      · by_cases hw : v ∈ W
        · rw [alphaVec_perfectSet_of_mem hv hw]
          have hsub : {e : E(G) | φ e = some v} ⊆ {e : E(G) | o.tail e = ⟨v, hv⟩} := by
            intro e he
            dsimp only [φ, Set.mem_ofPred_eq] at he
            split_ifs at he
            exact Subtype.ext (Option.some.inj he)
          calc
            {e : E(G) | φ e = some v}.ncard ≤ {e : E(G) | o.tail e = ⟨v, hv⟩}.ncard :=
              Set.ncard_le_ncard hsub (Set.toFinite _)
            _ = orientationOutdeg o ⟨v, hv⟩ := (orientationOutdeg_def o ⟨v, hv⟩).symm
            _ ≤ G.degree v := orientationOutdeg_le_degree o ⟨v, hv⟩
        · rw [alphaVec_perfectSet_of_notMem (fun h ↦ hw h.2)]
          have hempty : {e : E(G) | φ e = some v} = ∅ := by
            ext e
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, φ]
            split_ifs with h1
            · simp
            · intro hsome
              have htailW := ho₂ e h1
              rw [Option.some.inj hsome] at htailW
              exact hw htailW
          rw [hempty, Set.ncard_empty]
    have hht : labelingHeight G φ = (E(G) \ E(G.deleteVerts W)).ncard := by
      rw [labelingHeight_def]
      refine Set.ncard_congr (fun e _ ↦ e.1) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun e ⟨heG, he1⟩ ↦ ⟨⟨e, heG⟩, ?_, rfl⟩)
      · dsimp only [φ, Set.mem_ofPred_eq] at he
        split_ifs at he with h1
        · simp at he
        · exact ⟨e.2, h1⟩
      · dsimp only [φ, Set.mem_ofPred_eq]
        split_ifs
        rfl
    rw [TM_rk_eq_maxLabelingHeight (perfectSet_subset_groundSet G W), ← hht]
    exact labelingHeight_le_maxLabelingHeight (perfectSet G W) hφ
  exact le_antisymm hle hge

/-- Rank of `TM G ／ perfectSet G W` equals `E(G.deleteVerts W).ncard`. -/
@[simp]
theorem TM_contract_perfectSet_rank (G : Graph α β) [Finite E(G)] (W : Set α) :
    (TM G ／ perfectSet G W).rank = E(G.deleteVerts W).ncard := by
  have hsum := Matroid.contract_rk_add_rk_eq (TM G) (perfectSet G W) (groundSet G \ perfectSet G W)
  rw [sdiff_union_of_subset (perfectSet_subset_groundSet G W), ← TM_ground G,
    ← Matroid.contract_ground, Matroid.rk_ground, Matroid.rk_ground,
    TM_rank, TM_rk_perfectSet] at hsum
  have hesum := Set.ncard_sdiff_add_ncard_of_subset
    (G.deleteVerts_le (X := W)).edgeSet_mono (Set.toFinite E(G))
  omega

/-- Rank of the transversal matroid presented by `restrictedEdgeFamily G W` on
`groundSet G \ perfectSet G W` equals `E(G.deleteVerts W).ncard`. -/
private lemma rank_transversalMatroid_restrictedEdgeFamily (G : Graph α β) [Finite E(G)]
    (W : Set α) :
    (@Matroid.transversalMatroid _ _ (finite_edgeSet_deleteVerts G W)
      (groundSet G \ perfectSet G W) (restrictedEdgeFamily G W)).rank =
      E(G.deleteVerts W).ncard := by
  classical
  have : Finite E(G.deleteVerts W) := finite_edgeSet_deleteVerts G W
  cases nonempty_fintype E(G.deleteVerts W)
  let N := @Matroid.transversalMatroid _ _ this
    (groundSet G \ perfectSet G W) (restrictedEdgeFamily G W)
  have hle : N.rank ≤ E(G.deleteVerts W).ncard := by
    simpa only [Nat.card_coe_set_eq] using
      Matroid.transversalMatroid_rank_le (groundSet G \ perfectSet G W) (restrictedEdgeFamily G W)
  have hge : E(G.deleteVerts W).ncard ≤ N.rank := by
    let o := Graph.Orientation.ofEdgeEnds (G.deleteVerts W)
    let B : Set (α × ℕ) :=
      {p : α × ℕ | ∃ hv : p.1 ∈ V(G.deleteVerts W), 1 ≤ p.2 ∧ p.2 ≤ o.outdegree ⟨p.1, hv⟩}
    have hB_sub : B ⊆ groundSet G \ perfectSet G W := by
      rintro ⟨v, i⟩ ⟨hv, h1, h2⟩
      have hvG : v ∈ V(G) := (G.deleteVerts_le (X := W)).vertexSet_mono hv
      have hvW : v ∉ W := by
        rw [Graph.vertexSet_deleteVerts] at hv
        exact hv.2
      have hdeg1 : o.outdegree ⟨v, hv⟩ ≤ (G.deleteVerts W).degree v := by
        rw [← o.indegree_add_outdegree_eq_degree ⟨v, hv⟩]
        exact Nat.le_add_left _ _
      have hdeg2 : (G.deleteVerts W).degree v ≤ G.degree v :=
        degree_mono_of_le (G.deleteVerts_le (X := W)) v
      refine ⟨(mem_groundSet _ _).mpr ⟨hvG, h1, h2.trans (hdeg1.trans hdeg2)⟩, fun hp ↦ ?_⟩
      exact hvW ((mem_perfectSet _ _ _).mp hp).2.1
    have hB_ind : N.Indep B := by
      rw [Matroid.transversalMatroid_indep_iff, and_iff_right hB_sub,
        Matroid.isPartialTransversal_def]
      let E_v : V(G.deleteVerts W) → Set E(G.deleteVerts W) :=
        fun v ↦ {e : E(G.deleteVerts W) | o.tail e = v}
      let e_v : ∀ v : V(G.deleteVerts W), E_v v ≃ Fin (Nat.card (E_v v)) := fun v ↦
        @Finite.equivFin (E_v v) (Set.toFinite _).to_subtype
      have hcard_v : ∀ v : V(G.deleteVerts W), Nat.card (E_v v) = o.outdegree v := fun v ↦ by
        rw [Nat.card_coe_set_eq, ← orientationOutdeg_def, orientationOutdeg_eq_outdegree]
      let g : B → E(G.deleteVerts W) := fun p ↦
        have hv : p.1.1 ∈ V(G.deleteVerts W) := p.2.choose
        have hbounds : 1 ≤ p.1.2 ∧ p.1.2 ≤ o.outdegree ⟨p.1.1, hv⟩ := p.2.choose_spec
        have hlt : p.1.2 - 1 < Nat.card (E_v ⟨p.1.1, hv⟩) := by
          rw [hcard_v]
          omega
        ((e_v ⟨p.1.1, hv⟩).symm ⟨p.1.2 - 1, hlt⟩).1
      refine ⟨g, fun p₁ p₂ hp ↦ ?_, fun p ↦ ?_⟩
      · have hv₁ : p₁.1.1 ∈ V(G.deleteVerts W) := p₁.2.choose
        have hv₂ : p₂.1.1 ∈ V(G.deleteVerts W) := p₂.2.choose
        have ht₁ : o.tail (g p₁) = ⟨p₁.1.1, hv₁⟩ :=
          ((e_v ⟨p₁.1.1, hv₁⟩).symm _).2
        have ht₂ : o.tail (g p₂) = ⟨p₂.1.1, hv₂⟩ :=
          ((e_v ⟨p₂.1.1, hv₂⟩).symm _).2
        have hv_eq : p₁.1.1 = p₂.1.1 := by
          have hts : (o.tail (g p₁)).1 = (o.tail (g p₂)).1 := by rw [hp]
          simpa only [ht₁, ht₂] using hts
        have hf_eq : ∀ {u₁ u₂ : V(G.deleteVerts W)} (hu : u₁ = u₂)
            {k₁ : Nat.card (E_v u₁) > 0 → ℕ} {i₁ i₂ : ℕ}
            {h₁ : i₁ < Nat.card (E_v u₁)} {h₂ : i₂ < Nat.card (E_v u₂)},
            ((e_v u₁).symm ⟨i₁, h₁⟩).1 = ((e_v u₂).symm ⟨i₂, h₂⟩).1 → i₁ = i₂ := by
          intro u₁ u₂ hu _ _ _ _ _ hval
          subst hu
          exact Fin.mk.inj ((e_v u₁).symm.injective (Subtype.ext hval))
        have hi_eq := hf_eq (Subtype.ext hv_eq) (k₁ := fun _ ↦ 0) hp
        have h1 : 1 ≤ p₁.1.2 := p₁.2.choose_spec.1
        have h2 : 1 ≤ p₂.1.2 := p₂.2.choose_spec.1
        exact Subtype.ext (Prod.ext hv_eq (by omega))
      · rw [mem_restrictedEdgeFamily]
        refine ⟨hB_sub p.2 |>.1, ?_⟩
        have hv : p.1.1 ∈ V(G.deleteVerts W) := p.2.choose
        have ht : o.tail (g p) = ⟨p.1.1, hv⟩ := ((e_v ⟨p.1.1, hv⟩).symm _).2
        have hinc := o.tail_inc (g p)
        simpa only [ht] using hinc
    have hB_card : B.ncard = E(G.deleteVerts W).ncard := by
      let f : E(G.deleteVerts W) → α × ℕ := fun e ↦
        let v := o.tail e
        let S_e := {e' : E(G.deleteVerts W) | o.tail e' = v}
        let e_v := @Finite.equivFin S_e (Set.toFinite _).to_subtype
        (v.1, (e_v ⟨e, rfl⟩).1 + 1)
      have hf_inj : Injective f := by
        intro e₁ e₂ heq
        have hv : o.tail e₁ = o.tail e₂ := Subtype.ext (congrArg Prod.fst heq)
        have hsub_eq : ∀ {u₁ u₂ : V(G.deleteVerts W)} (hu : u₁ = u₂)
            {a₁ : {e' | o.tail e' = u₁}} {a₂ : {e' | o.tail e' = u₂}},
            (@Finite.equivFin _ (Set.toFinite _).to_subtype a₁).1 + 1 =
            (@Finite.equivFin _ (Set.toFinite _).to_subtype a₂).1 + 1 →
            a₁.1 = a₂.1 := by
          intro u₁ u₂ hu a₁ a₂ hval
          subst hu
          have hfin : @Finite.equivFin {e' | o.tail e' = u₁} (Set.toFinite _).to_subtype a₁ =
              @Finite.equivFin {e' | o.tail e' = u₁} (Set.toFinite _).to_subtype a₂ :=
            Fin.ext (by omega)
          exact congrArg Subtype.val
            ((@Finite.equivFin _ (Set.toFinite _).to_subtype).injective hfin)
        exact hsub_eq hv (congrArg Prod.snd heq)
      have hrange : Set.range f = B := by
        ext ⟨v, i⟩
        simp only [Set.mem_range, B, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨e, heq⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          let S_v := {e' : E(G.deleteVerts W) | o.tail e' = o.tail e}
          let e_v := @Finite.equivFin S_v (Set.toFinite _).to_subtype
          have hlt : (e_v ⟨e, rfl⟩).1 < o.outdegree (o.tail e) :=
            lt_of_lt_of_eq (e_v ⟨e, rfl⟩).2
              (by rw [Nat.card_coe_set_eq, ← orientationOutdeg_def, orientationOutdeg_eq_outdegree])
          exact ⟨(o.tail e).2, Nat.succ_pos _, hlt⟩
        · rintro ⟨hv, h1, h2⟩
          let S_v := {e' : E(G.deleteVerts W) | o.tail e' = ⟨v, hv⟩}
          let e_v := @Finite.equivFin S_v (Set.toFinite _).to_subtype
          have hlt : i - 1 < Nat.card S_v := by
            rw [Nat.card_coe_set_eq, ← orientationOutdeg_def, orientationOutdeg_eq_outdegree]
            omega
          let e' := e_v.symm ⟨i - 1, hlt⟩
          refine ⟨e'.1, ?_⟩
          dsimp only [f]
          have ht : o.tail e'.1 = ⟨v, hv⟩ := e'.2
          have h_aux : ∀ {u₁ : V(G.deleteVerts W)} (hu : u₁ = ⟨v, hv⟩)
              {a : {e'' | o.tail e'' = u₁}} (ha : a.1 = e'.1),
              (@Finite.equivFin _ (Set.toFinite _).to_subtype a).1 + 1 = i := by
            intro u₁ hu a ha
            subst hu
            have ha' : a = e' := Subtype.ext ha
            subst ha'
            change (e_v e').1 + 1 = i
            rw [Equiv.apply_symm_apply, Fin.val_mk]
            omega
          exact Prod.ext (congrArg Subtype.val ht) (h_aux ht rfl)
      rw [← hrange, Set.ncard_range_of_injective hf_inj, Nat.card_coe_set_eq]
    rw [← hB_card, ← hB_ind.rk_eq_ncard]
    exact Matroid.rk_le_rank N B
  exact le_antisymm hle hge

/-- Contracting the perfect subset `perfectSet G W` from `TM G` yields the transversal matroid
on `groundSet G \ perfectSet G W` presented by `restrictedEdgeFamily G W`. -/
theorem TM_contract_perfectSet (G : Graph α β) [Finite E(G)] (W : Set α) :
    TM G ／ perfectSet G W =
      @Matroid.transversalMatroid _ _ (finite_edgeSet_deleteVerts G W)
        (groundSet G \ perfectSet G W) (restrictedEdgeFamily G W) := by
  classical
  have hfinE1 : Finite E(G.deleteVerts W) := finite_edgeSet_deleteVerts G W
  cases nonempty_fintype E(G)
  cases nonempty_fintype E(G.deleteVerts W)
  let N := @Matroid.transversalMatroid _ _ hfinE1
    (groundSet G \ perfectSet G W) (restrictedEdgeFamily G W)
  have hE : (TM G ／ perfectSet G W).E = N.E := by
    rw [Matroid.contract_ground, TM_ground, Matroid.transversalMatroid_ground]
  have hrkN : N.rank = E(G.deleteVerts W).ncard :=
    rank_transversalMatroid_restrictedEdgeFamily G W
  refine Matroid.ext_isBase hE fun B hB ↦ ?_
  have hB_sub : B ⊆ groundSet G \ perfectSet G W := by
    simpa only [Matroid.contract_ground, TM_ground] using hB
  constructor
  · intro hBc
    obtain ⟨B_X, hB_X⟩ := (TM G).exists_isBasis (perfectSet G W)
      (by rw [TM_ground]; exact perfectSet_subset_groundSet G W)
    have hBX_ind : (TM G).Indep (B ∪ B_X) ∧ Disjoint (perfectSet G W) B := by
      have hc := hBc.indep
      rwa [hB_X.contract_indep_iff] at hc
    have hdisj : Disjoint B B_X := (hBX_ind.2.mono_left hB_X.subset).symm
    have hB_fin : B.Finite := hBc.indep.finite
    have hBX_fin : B_X.Finite := hB_X.indep.finite
    have hB_card : B.ncard = E(G.deleteVerts W).ncard := by
      rw [hBc.ncard_eq_rank, TM_contract_perfectSet_rank]
    have hBX_card : B_X.ncard = (E(G) \ E(G.deleteVerts W)).ncard := by
      rw [← hB_X.rk_eq_ncard, TM_rk_perfectSet]
    obtain ⟨_, g, hg_inj, hg_mem⟩ := (TM_indep_iff G).mp hBX_ind.1
    have hBX_notE1 : ∀ x : B_X, (g ⟨x.1, Or.inr x.2⟩).1 ∉ E(G.deleteVerts W) := by
      intro x hx1
      have hmx := (mem_edgeFamily _ _ _).mp (hg_mem ⟨x.1, Or.inr x.2⟩)
      have hxW : x.1.1 ∈ W := ((mem_perfectSet _ _ _).mp (hB_X.subset x.2)).2.1
      obtain ⟨u, v, huv⟩ := (G.deleteVerts W).exists_isLink_of_mem_edgeSet hx1
      have huv' := (G.deleteVerts_isLink W).mp huv
      rcases hmx.2.eq_or_eq_of_isLink huv'.1 with h | h
      · exact huv'.2.1 (h ▸ hxW)
      · exact huv'.2.2 (h ▸ hxW)
    let gX : B_X → (E(G) \ E(G.deleteVerts W) : Set β) := fun x ↦
      ⟨(g ⟨x.1, Or.inr x.2⟩).1, ⟨(g ⟨x.1, Or.inr x.2⟩).2, hBX_notE1 x⟩⟩
    have hgX_inj : Injective gX := fun x₁ x₂ h ↦ by
      have hv : (gX x₁).1 = (gX x₂).1 := congrArg (fun e : ↥(E(G) \ E(G.deleteVerts W)) ↦ e.1) h
      have h1 : g ⟨x₁.1, Or.inr x₁.2⟩ = g ⟨x₂.1, Or.inr x₂.2⟩ := Subtype.ext hv
      have h2 : (⟨x₁.1, Or.inr x₁.2⟩ : ↥(B ∪ B_X)) = ⟨x₂.1, Or.inr x₂.2⟩ := hg_inj h1
      exact Subtype.ext (congrArg (fun p : ↥(B ∪ B_X) ↦ p.1) h2)
    have : Finite B_X := hBX_fin.to_subtype
    have : Finite (E(G) \ E(G.deleteVerts W) : Set β) := ((Set.toFinite E(G)).sdiff).to_subtype
    cases nonempty_fintype B_X
    cases nonempty_fintype (E(G) \ E(G.deleteVerts W) : Set β)
    have hgX_bij : Bijective gX := (Fintype.bijective_iff_injective_and_card gX).mpr
      ⟨hgX_inj, by rw [Set.fintypeCard_eq_ncard, Set.fintypeCard_eq_ncard, hBX_card]⟩
    have hB_in_E1 : ∀ b : B, (g ⟨b.1, Or.inl b.2⟩).1 ∈ E(G.deleteVerts W) := by
      intro b
      by_contra hnot
      obtain ⟨x, hx⟩ := hgX_bij.surjective ⟨(g ⟨b.1, Or.inl b.2⟩).1, ⟨(g _).2, hnot⟩⟩
      have hv : (gX x).1 = (g ⟨b.1, Or.inl b.2⟩).1 :=
        congrArg (fun e : ↥(E(G) \ E(G.deleteVerts W)) ↦ e.1) hx
      have heq_g : g ⟨x.1, Or.inr x.2⟩ = g ⟨b.1, Or.inl b.2⟩ := Subtype.ext hv
      have hsub : (⟨x.1, Or.inr x.2⟩ : ↥(B ∪ B_X)) = ⟨b.1, Or.inl b.2⟩ := hg_inj heq_g
      have hbx : x.1 = b.1 := congrArg (fun p : ↥(B ∪ B_X) ↦ p.1) hsub
      exact Set.disjoint_left.mp hdisj b.2 (hbx ▸ x.2)
    have hN_ind : N.Indep B := by
      rw [Matroid.transversalMatroid_indep_iff, and_iff_right hB_sub,
        Matroid.isPartialTransversal_def]
      refine ⟨fun b ↦ ⟨(g ⟨b.1, Or.inl b.2⟩).1, hB_in_E1 b⟩, fun b₁ b₂ hb ↦ ?_, fun b ↦ ?_⟩
      · have hv : (g ⟨b₁.1, Or.inl b₁.2⟩).1 = (g ⟨b₂.1, Or.inl b₂.2⟩).1 :=
          congrArg (fun e : E(G.deleteVerts W) ↦ e.1) hb
        have heq_g : g ⟨b₁.1, Or.inl b₁.2⟩ = g ⟨b₂.1, Or.inl b₂.2⟩ := Subtype.ext hv
        have h2 : (⟨b₁.1, Or.inl b₁.2⟩ : ↥(B ∪ B_X)) = ⟨b₂.1, Or.inl b₂.2⟩ := hg_inj heq_g
        exact Subtype.ext (congrArg (fun p : ↥(B ∪ B_X) ↦ p.1) h2)
      · have hm := (mem_edgeFamily _ _ _).mp (hg_mem ⟨b.1, Or.inl b.2⟩)
        obtain ⟨u, v, huv⟩ := (G.deleteVerts W).exists_isLink_of_mem_edgeSet (hB_in_E1 b)
        have huv' := (G.deleteVerts_isLink W).mp huv
        obtain ⟨y, hby⟩ := hm.2
        rcases hby.eq_and_eq_or_eq_and_eq huv'.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (mem_restrictedEdgeFamily _ _ _ _).mpr ⟨hm.1, huv.inc_left⟩
        · exact (mem_restrictedEdgeFamily _ _ _ _).mpr ⟨hm.1, huv.inc_right⟩
    obtain ⟨B₀, hB₀, hBB₀⟩ := hN_ind.exists_isBase_superset
    have hB₀_fin : B₀.Finite := hB₀.indep.finite
    have hB₀_card : B₀.ncard ≤ B.ncard := by
      rw [hB₀.ncard_eq_rank, hrkN, hB_card]
    exact (Set.eq_of_subset_of_ncard_le hBB₀ hB₀_card hB₀_fin) ▸ hB₀
  · intro hBN
    have hBN_ind : N.Indep B := hBN.indep
    have hB_card : B.ncard = E(G.deleteVerts W).ncard := by
      rw [hBN.ncard_eq_rank, hrkN]
    obtain ⟨_, g', hg'_inj, hg'_mem⟩ :=
      Matroid.transversalMatroid_indep_iff.mp hBN_ind
    have hB_fin : B.Finite := hBN_ind.finite
    have : Finite B := hB_fin.to_subtype
    cases nonempty_fintype B
    have hg'_bij : Bijective g' := (Fintype.bijective_iff_injective_and_card g').mpr
      ⟨hg'_inj, by rw [Set.fintypeCard_eq_ncard, Set.fintypeCard_eq_ncard, hB_card]⟩
    let τ' : E(G.deleteVerts W) ≃ B := (Equiv.ofBijective g' hg'_bij).symm
    have hτ'_mem : ∀ e : E(G.deleteVerts W),
        (τ' e).1 ∈ groundSet G ∧ (G.deleteVerts W).Inc e.1 (τ' e).1.1 := fun e ↦ by
      have hge : g' (τ' e) = e := (Equiv.ofBijective g' hg'_bij).apply_symm_apply e
      have hm := hg'_mem (τ' e)
      rw [hge, mem_restrictedEdgeFamily] at hm
      exact hm
    have hτ'_ver : ∀ e : E(G.deleteVerts W), (τ' e).1.1 ∈ V(G.deleteVerts W) := fun e ↦
      (hτ'_mem e).2.vertex_mem
    obtain ⟨o, -, ho₂⟩ := exists_orientation_extending G W
      (fun e ↦ ⟨(τ' e).1.1, hτ'_ver e⟩) (fun e ↦ (hτ'_mem e).2)
    let E₂ : Set E(G) := {e : E(G) | e.1 ∉ E(G.deleteVerts W)}
    let I_W : Set (α × ℕ) :=
      {p : α × ℕ | ∃ hv : p.1 ∈ V(G), p.1 ∈ W ∧ 1 ≤ p.2 ∧ p.2 ≤ o.outdegree ⟨p.1, hv⟩}
    have hIW_sub : I_W ⊆ perfectSet G W := by
      rintro ⟨v, i⟩ ⟨hv, hw, h1, h2⟩
      have hle : o.outdegree ⟨v, hv⟩ ≤ G.degree v := by
        rw [← o.indegree_add_outdegree_eq_degree ⟨v, hv⟩]
        exact Nat.le_add_left _ _
      exact (mem_perfectSet _ _ _).mpr ⟨hv, hw, h1, h2.trans hle⟩
    have hdisj : Disjoint B I_W := by
      rw [Set.disjoint_left]
      intro p hpB hpIW
      exact (hB_sub hpB).2 (hIW_sub hpIW)
    let S_v : V(G) → Set E(G) := fun v ↦ {e : E(G) | o.tail e = v}
    let e_v : ∀ v : V(G), S_v v ≃ Fin (Nat.card (S_v v)) := fun v ↦
      @Finite.equivFin (S_v v) (Set.toFinite _).to_subtype
    have hcard_S : ∀ v : V(G), Nat.card (S_v v) = o.outdegree v := fun v ↦ by
      rw [Nat.card_coe_set_eq, ← orientationOutdeg_def, orientationOutdeg_eq_outdegree]
    have hIW_card : I_W.ncard = (E(G) \ E(G.deleteVerts W)).ncard := by
      let f : E₂ → α × ℕ := fun e ↦
        let v := o.tail e.1
        (v.1, (e_v v ⟨e.1, rfl⟩).1 + 1)
      have hf_inj : Injective f := by
        intro e₁ e₂ heq
        have hv : o.tail e₁.1 = o.tail e₂.1 := Subtype.ext (congrArg Prod.fst heq)
        have hsub_eq : ∀ {u₁ u₂ : V(G)} (hu : u₁ = u₂)
            {a₁ : {e' | o.tail e' = u₁}} {a₂ : {e' | o.tail e' = u₂}},
            (@Finite.equivFin _ (Set.toFinite _).to_subtype a₁).1 + 1 =
            (@Finite.equivFin _ (Set.toFinite _).to_subtype a₂).1 + 1 →
            a₁.1 = a₂.1 := by
          intro u₁ u₂ hu a₁ a₂ hval
          subst hu
          have hfin : @Finite.equivFin {e' | o.tail e' = u₁} (Set.toFinite _).to_subtype a₁ =
              @Finite.equivFin {e' | o.tail e' = u₁} (Set.toFinite _).to_subtype a₂ :=
            Fin.ext (by omega)
          exact congrArg Subtype.val
            ((@Finite.equivFin _ (Set.toFinite _).to_subtype).injective hfin)
        exact Subtype.ext (hsub_eq hv (congrArg Prod.snd heq))
      have hrange : Set.range f = I_W := by
        ext ⟨v, i⟩
        simp only [Set.mem_range, I_W, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨e, heq⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          have hw : (o.tail e.1).1 ∈ W := ho₂ e.1 e.2
          have hlt : (e_v (o.tail e.1) ⟨e.1, rfl⟩).1 < o.outdegree (o.tail e.1) :=
            lt_of_lt_of_eq (e_v (o.tail e.1) ⟨e.1, rfl⟩).2 (hcard_S (o.tail e.1))
          exact ⟨(o.tail e.1).2, hw, Nat.succ_pos _, hlt⟩
        · rintro ⟨hv, hw, h1, h2⟩
          have hlt : i - 1 < Nat.card (S_v ⟨v, hv⟩) := by
            rw [hcard_S]
            omega
          let e' := (e_v ⟨v, hv⟩).symm ⟨i - 1, hlt⟩
          have he2 : e'.1.1 ∉ E(G.deleteVerts W) := fun hmem ↦
            tail_notMem_of_mem_deleteVerts o hmem (by rw [congrArg Subtype.val e'.2]; exact hw)
          refine ⟨⟨e'.1, he2⟩, ?_⟩
          dsimp only [f]
          have ht : o.tail e'.1 = ⟨v, hv⟩ := e'.2
          have h_aux : ∀ {u₁ : V(G)} (hu : u₁ = ⟨v, hv⟩)
              {a : {e'' | o.tail e'' = u₁}} (ha : a.1 = e'.1),
              (@Finite.equivFin _ (Set.toFinite _).to_subtype a).1 + 1 = i := by
            intro u₁ hu a ha
            subst hu
            have ha' : a = e' := Subtype.ext ha
            subst ha'
            change (e_v ⟨v, hv⟩ e').1 + 1 = i
            rw [Equiv.apply_symm_apply, Fin.val_mk]
            omega
          exact Prod.ext (congrArg Subtype.val ht) (h_aux ht rfl)
      have hE2_card : Nat.card E₂ = (E(G) \ E(G.deleteVerts W)).ncard := by
        rw [Nat.card_coe_set_eq]
        exact Set.ncard_congr (fun e _ ↦ e.1) (fun e he ↦ ⟨e.2, he⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h) (fun e ⟨heG, he1⟩ ↦ ⟨⟨e, heG⟩, he1, rfl⟩)
      rw [← hrange, Set.ncard_range_of_injective hf_inj, hE2_card]
    have hUnion_ind : (TM G).Indep (B ∪ I_W) := by
      rw [TM_indep_iff]
      refine ⟨union_subset (hB_sub.trans sdiff_subset)
        (hIW_sub.trans (perfectSet_subset_groundSet G W)),
        (Matroid.isPartialTransversal_def _ _).mpr ?_⟩
      let mapB : B → E(G) := fun b ↦
        ⟨(g' b).1, (G.deleteVerts_le (X := W)).edgeSet_mono (g' b).2⟩
      let mapW : I_W → E(G) := fun p ↦
        have hv : p.1.1 ∈ V(G) := p.2.choose
        have hbounds := p.2.choose_spec
        have hlt : p.1.2 - 1 < Nat.card (S_v ⟨p.1.1, hv⟩) := by
          rw [hcard_S]
          omega
        ((e_v ⟨p.1.1, hv⟩).symm ⟨p.1.2 - 1, hlt⟩).1
      let g_tot : ↥(B ∪ I_W) → E(G) := fun x ↦
        if hx : x.1 ∈ B then mapB ⟨x.1, hx⟩
        else mapW ⟨x.1, Or.resolve_left x.2 hx⟩
      have hg_tot_inj : Injective g_tot := by
        intro x₁ x₂ heq
        dsimp only [g_tot] at heq
        by_cases hx₁ : x₁.1 ∈ B <;> by_cases hx₂ : x₂.1 ∈ B
        · simp only [hx₁, hx₂, ↓reduceDIte] at heq
          have hv : (mapB ⟨x₁.1, hx₁⟩).1 = (mapB ⟨x₂.1, hx₂⟩).1 :=
            congrArg (fun e : E(G) ↦ e.1) heq
          have heq' : g' ⟨x₁.1, hx₁⟩ = g' ⟨x₂.1, hx₂⟩ := Subtype.ext hv
          have h2 : (⟨x₁.1, hx₁⟩ : B) = ⟨x₂.1, hx₂⟩ := hg'_inj heq'
          exact Subtype.ext (congrArg (fun p : B ↦ p.1) h2)
        · exfalso
          simp only [hx₁, hx₂, ↓reduceDIte] at heq
          have hmemE1 : (mapB ⟨x₁.1, hx₁⟩).1 ∈ E(G.deleteVerts W) := (g' ⟨x₁.1, hx₁⟩).2
          have hx₂W : x₂.1 ∈ I_W := Or.resolve_left x₂.2 hx₂
          have ht₂ : (o.tail (mapW ⟨x₂.1, hx₂W⟩)).1 = x₂.1.1 := by
            dsimp only [mapW]
            exact congrArg Subtype.val ((e_v _).symm _).2
          have hnotW := tail_notMem_of_mem_deleteVerts o (e := mapB ⟨x₁.1, hx₁⟩) hmemE1
          rw [heq, ht₂] at hnotW
          exact hnotW hx₂W.choose_spec.1
        · exfalso
          simp only [hx₁, hx₂, ↓reduceDIte] at heq
          have hmemE1 : (mapB ⟨x₂.1, hx₂⟩).1 ∈ E(G.deleteVerts W) := (g' ⟨x₂.1, hx₂⟩).2
          have hx₁W : x₁.1 ∈ I_W := Or.resolve_left x₁.2 hx₁
          have ht₁ : (o.tail (mapW ⟨x₁.1, hx₁W⟩)).1 = x₁.1.1 := by
            dsimp only [mapW]
            exact congrArg Subtype.val ((e_v _).symm _).2
          have hnotW := tail_notMem_of_mem_deleteVerts o (e := mapB ⟨x₂.1, hx₂⟩) hmemE1
          rw [← heq, ht₁] at hnotW
          exact hnotW hx₁W.choose_spec.1
        · simp only [hx₁, hx₂, ↓reduceDIte] at heq
          have hx₁W : x₁.1 ∈ I_W := Or.resolve_left x₁.2 hx₁
          have hx₂W : x₂.1 ∈ I_W := Or.resolve_left x₂.2 hx₂
          have ht₁ : (o.tail (mapW ⟨x₁.1, hx₁W⟩)).1 = x₁.1.1 := by
            dsimp only [mapW]
            exact congrArg Subtype.val ((e_v _).symm _).2
          have ht₂ : (o.tail (mapW ⟨x₂.1, hx₂W⟩)).1 = x₂.1.1 := by
            dsimp only [mapW]
            exact congrArg Subtype.val ((e_v _).symm _).2
          have hv_eq : x₁.1.1 = x₂.1.1 := by
            have h := congrArg (fun e ↦ (o.tail e).1) heq
            rwa [ht₁, ht₂] at h
          have hf_eq : ∀ {u₁ u₂ : V(G)} (hu : u₁ = u₂) {i₁ i₂ : ℕ}
              {h₁ : i₁ < Nat.card (S_v u₁)} {h₂ : i₂ < Nat.card (S_v u₂)},
              ((e_v u₁).symm ⟨i₁, h₁⟩).1 = ((e_v u₂).symm ⟨i₂, h₂⟩).1 → i₁ = i₂ := by
            intro u₁ u₂ hu i₁ i₂ h₁ h₂ hval
            subst hu
            exact Fin.mk.inj ((e_v u₁).symm.injective (Subtype.ext hval))
          have hi_eq := hf_eq (Subtype.ext hv_eq) heq
          dsimp only at hi_eq
          have h1 : 1 ≤ x₁.1.2 := hx₁W.choose_spec.2.1
          have h2 : 1 ≤ x₂.1.2 := hx₂W.choose_spec.2.1
          exact Subtype.ext (Prod.ext hv_eq (by omega))
      refine ⟨g_tot, hg_tot_inj, fun x ↦ ?_⟩
      dsimp only [g_tot]
      split_ifs with hx
      · have hm := hg'_mem ⟨x.1, hx⟩
        rw [mem_restrictedEdgeFamily] at hm
        exact (mem_edgeFamily _ _ _).mpr ⟨hm.1, hm.2.mono (G.deleteVerts_le (X := W))⟩
      · have hxW := Or.resolve_left x.2 hx
        rw [mem_edgeFamily]
        refine ⟨perfectSet_subset_groundSet G W (hIW_sub hxW), ?_⟩
        have ht : o.tail (mapW ⟨x.1, hxW⟩) = ⟨x.1.1, hxW.choose⟩ := by
          dsimp only [mapW]
          exact ((e_v _).symm _).2
        have hinc := o.tail_inc (mapW ⟨x.1, hxW⟩)
        simpa only [ht] using hinc
    have hIW_ind : (TM G).Indep I_W := hUnion_ind.subset subset_union_right
    have hIW_basis : (TM G).IsBasis I_W (perfectSet G W) := by
      obtain ⟨B_X, hB_X, hI_BX⟩ := hIW_ind.subset_isBasis_of_subset hIW_sub
        (by rw [TM_ground]; exact perfectSet_subset_groundSet G W)
      have hBX_fin : B_X.Finite := hB_X.indep.finite
      have hBX_card : B_X.ncard ≤ I_W.ncard := by
        rw [← hB_X.rk_eq_ncard, TM_rk_perfectSet, hIW_card]
      exact (Set.eq_of_subset_of_ncard_le hI_BX hBX_card hBX_fin) ▸ hB_X
    have hc_ind : (TM G ／ perfectSet G W).Indep B := by
      rw [hIW_basis.contract_indep_iff]
      exact ⟨hUnion_ind, Set.disjoint_left.mpr fun p hpX hpB ↦ (hB_sub hpB).2 hpX⟩
    obtain ⟨B₀, hB₀, hBB₀⟩ := hc_ind.exists_isBase_superset
    have hB₀_fin : B₀.Finite := hB₀.indep.finite
    have hB₀_card : B₀.ncard ≤ B.ncard := by
      rw [hB₀.ncard_eq_rank, TM_contract_perfectSet_rank, hB_card]
    exact (Set.eq_of_subset_of_ncard_le hBB₀ hB₀_card hB₀_fin) ▸ hB₀

end Contraction

section BiTransversal

variable {α : Type*} {β : Type*}

/-- Deleting any perfect subset `X` from `TM G` yields a bi-transversal matroid. -/
theorem TMDelete_isBiTransversal {G : Graph α β} [Finite V(G)] [Finite E(G)]
    {X : Set (α × ℕ)} (hX : IsPerfectSubset G X) :
    IsBiTransversalMatroid (TM G ＼ X) := by
  obtain ⟨W, _, rfl⟩ := (isPerfectSubset_def G X).mp hX
  have h1 : IsTransversalMatroid (TM G ＼ perfectSet G W) :=
    (TM_isTransversalMatroid G).delete (perfectSet G W)
  have h2 : IsTransversalMatroid (TM G ＼ perfectSet G W)✶ := by
    rw [Matroid.dual_delete, TM_dual_eq_self G, TM_contract_perfectSet G W]
    have : Finite E(G.deleteVerts W) := finite_edgeSet_deleteVerts G W
    exact IsTransversalMatroid.of_family (restrictedEdgeFamily G W)
      (by rw [Matroid.transversalMatroid_ground])
  exact (isBiTransversalMatroid_iff _).mpr ⟨h1, h2⟩

/-- `TMDelete G W` is a bi-transversal matroid for every `W : Set α`. -/
theorem TMDelete_isBiTransversal' (G : Graph α β) [Finite V(G)] [Finite E(G)] (W : Set α) :
    IsBiTransversalMatroid (TMDelete G W) := by
  rw [TMDelete_def]
  exact TMDelete_isBiTransversal (isPerfectSubset_perfectSet G W)

private lemma exists_fin_iso_TMDelete (G : Graph α β) [Finite V(G)] [Finite E(G)] (W : Set α) :
    ∃ (n m : ℕ) (G₀ : Graph (Fin n) (Fin m)) (_ : Finite V(G₀)) (_ : Finite E(G₀))
      (W₀ : Set (Fin n)), W₀ ⊆ V(G₀) ∧ (TMDelete G W).IsIso (TMDelete G₀ W₀) := by
  classical
  let n := Nat.card V(G)
  let m := Nat.card E(G)
  let eV : V(G) ≃ Fin n := Finite.equivFin V(G)
  let eE : E(G) ≃ Fin m := Finite.equivFin E(G)
  let G₀ : Graph (Fin n) (Fin m) :=
    { vertexSet := Set.univ
      IsLink := fun k i j ↦ G.IsLink (eE.symm k).1 (eV.symm i).1 (eV.symm j).1
      edgeSet := Set.univ
      isLink_symm := fun k _ ↦ ⟨fun _ _ h ↦ h.symm⟩
      eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ h₁ h₂ ↦ by
        rcases G.eq_or_eq_of_isLink_of_isLink h₁ h₂ with h | h
        · exact Or.inl (eV.symm.injective (Subtype.ext h))
        · exact Or.inr (eV.symm.injective (Subtype.ext h))
      edge_mem_iff_exists_isLink := fun k ↦ by
        simp only [Set.mem_univ, true_iff]
        obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet (eE.symm k).2
        exact ⟨eV ⟨x, hxy.left_mem⟩, eV ⟨y, hxy.right_mem⟩, by simpa using hxy⟩
      left_mem_of_isLink := fun _ _ _ _ ↦ Set.mem_univ _ }
  have hInc : ∀ (k : Fin m) (i : Fin n),
      G₀.Inc k i ↔ G.Inc (eE.symm k).1 (eV.symm i).1 := fun k i ↦ by
    refine ⟨fun ⟨j, hj⟩ ↦ ⟨(eV.symm j).1, hj⟩, fun ⟨y, hy⟩ ↦ ?_⟩
    exact ⟨eV ⟨y, hy.right_mem⟩, show G.IsLink (eE.symm k).1 (eV.symm i).1
      (eV.symm (eV ⟨y, hy.right_mem⟩)).1 by simpa using hy⟩
  have hLoop : ∀ (k : Fin m) (i : Fin n),
      G₀.IsLoopAt k i ↔ G.IsLoopAt (eE.symm k).1 (eV.symm i).1 := fun k i ↦ by
    rw [← Graph.isLink_self_iff, ← Graph.isLink_self_iff]
  have hDeg : ∀ i : Fin n, G₀.degree i = G.degree (eV.symm i).1 := fun i ↦ by
    rw [G₀.degree_eq_ncard_add_ncard_of_finite i,
      G.degree_eq_ncard_add_ncard_of_finite (eV.symm i).1]
    congr 1
    · refine Set.ncard_congr (fun k _ ↦ (eE.symm k).1)
        (fun k hk ↦ (hInc k i).mp hk)
        (fun k₁ k₂ _ _ h ↦ eE.symm.injective (Subtype.ext h))
        (fun e he ↦ ⟨eE ⟨e, he.edge_mem⟩, by simpa [hInc] using he, by simp⟩)
    · refine Set.ncard_congr (fun k _ ↦ (eE.symm k).1)
        (fun k hk ↦ (hLoop k i).mp hk)
        (fun k₁ k₂ _ _ h ↦ eE.symm.injective (Subtype.ext h))
        (fun e he ↦ ⟨eE ⟨e, he.edge_mem⟩, by simpa [hLoop] using he, by simp⟩)
  let W₀ : Set (Fin n) := {i : Fin n | (eV.symm i).1 ∈ W}
  have hW₀ : W₀ ⊆ V(G₀) := Set.subset_univ _
  have mem_ground_iff : ∀ {p : α × ℕ},
      p ∈ (TMDelete G W).E ↔
        ∃ hv : p.1 ∈ V(G), p.1 ∉ W ∧ 1 ≤ p.2 ∧ p.2 ≤ G.degree p.1 := by
    intro p
    rw [TMDelete_ground, groundSet_sdiff_perfectSet, mem_perfectSet]
    exact ⟨fun ⟨hv, hw, h1, h2⟩ ↦ ⟨hv, hw.2, h1, h2⟩,
      fun ⟨hv, hw, h1, h2⟩ ↦ ⟨hv, ⟨hv, hw⟩, h1, h2⟩⟩
  have mem_ground₀_iff : ∀ {q : Fin n × ℕ},
      q ∈ (TMDelete G₀ W₀).E ↔ q.1 ∉ W₀ ∧ 1 ≤ q.2 ∧ q.2 ≤ G₀.degree q.1 := by
    intro q
    rw [TMDelete_ground, groundSet_sdiff_perfectSet, mem_perfectSet]
    refine ⟨fun ⟨_, hw, h1, h2⟩ ↦ ⟨hw.2, h1, h2⟩,
      fun ⟨hw, h1, h2⟩ ↦ ⟨trivial, ⟨trivial, hw⟩, h1, h2⟩⟩
  let eqE : (TMDelete G W).E ≃ (TMDelete G₀ W₀).E :=
    { toFun := fun p ↦
        have hp := mem_ground_iff.mp p.2
        ⟨(eV ⟨p.1.1, hp.1⟩, p.1.2), mem_ground₀_iff.mpr ⟨by simpa [W₀] using hp.2.1,
          hp.2.2.1, by simpa [hDeg] using hp.2.2.2⟩⟩
      invFun := fun q ↦
        have hq := mem_ground₀_iff.mp q.2
        ⟨((eV.symm q.1.1).1, q.1.2), mem_ground_iff.mpr ⟨(eV.symm q.1.1).2, hq.1, hq.2.1,
          by simpa [hDeg] using hq.2.2⟩⟩
      left_inv := fun p ↦ by
        have hp := mem_ground_iff.mp p.2
        apply Subtype.ext
        exact Prod.ext (congrArg Subtype.val (eV.symm_apply_apply ⟨p.1.1, hp.1⟩)) rfl
      right_inv := fun q ↦ by
        apply Subtype.ext
        exact Prod.ext (by simp) rfl }
  have hiso : (TMDelete G W).Iso (TMDelete G₀ W₀) := by
    refine Matroid.Iso.ofForallIndep eqE fun I ↦ ?_
    let J : Set (α × ℕ) := (↑) '' I
    let J₀ : Set (Fin n × ℕ) := (↑) '' (eqE '' I)
    change (TMDelete G W).Indep J ↔ (TMDelete G₀ W₀).Indep J₀
    have hI_sub : J ⊆ (TMDelete G W).E :=
      Subtype.coe_image_subset (TMDelete G W).E I
    have hfI_sub : J₀ ⊆ (TMDelete G₀ W₀).E :=
      Subtype.coe_image_subset (TMDelete G₀ W₀).E (eqE '' I)
    have hI_sub' : J ⊆ groundSet G \ perfectSet G W := by
      simpa only [TMDelete_ground] using hI_sub
    have hfI_sub' : J₀ ⊆ groundSet G₀ \ perfectSet G₀ W₀ := by
      simpa only [TMDelete_ground] using hfI_sub
    rw [TMDelete_def, Matroid.delete_indep_iff, TM_indep_iff,
      TMDelete_def, Matroid.delete_indep_iff, TM_indep_iff]
    have h1 : Disjoint J (perfectSet G W) :=
      disjoint_sdiff_left.mono_left hI_sub'
    have h2 : Disjoint J₀ (perfectSet G₀ W₀) :=
      disjoint_sdiff_left.mono_left hfI_sub'
    simp only [h1, h2, and_true, hI_sub'.trans sdiff_subset, hfI_sub'.trans sdiff_subset, true_and,
      Matroid.isPartialTransversal_def]
    constructor
    · rintro ⟨g, hg_inj, hg_mem⟩
      refine ⟨fun q ↦ ⟨eE (g ⟨eqE.symm ⟨q.1, hfI_sub q.2⟩, by
        rcases q.2 with ⟨x, ⟨y, hy, rfl⟩, hxy⟩
        have hxy' : (⟨q.1, hfI_sub q.2⟩ : (TMDelete G₀ W₀).E) = eqE y := Subtype.ext hxy.symm
        rw [hxy', eqE.symm_apply_apply]
        exact ⟨y, hy, rfl⟩⟩), Set.mem_univ _⟩, fun q₁ q₂ hq ↦ ?_, fun q ↦ ?_⟩
      · have hq' : eE (g _) = eE (g _) := congrArg Subtype.val hq
        have hsub := hg_inj (eE.injective hq')
        have hval := congrArg (fun x : J ↦ x.1) hsub
        have heq1 : eqE.symm ⟨q₁.1, hfI_sub q₁.2⟩ = eqE.symm ⟨q₂.1, hfI_sub q₂.2⟩ :=
          Subtype.ext hval
        exact Subtype.ext (congrArg (fun x : (TMDelete G₀ W₀).E ↦ x.1) (eqE.symm.injective heq1))
      · rcases q.2 with ⟨_, ⟨y, hy, rfl⟩, hxy⟩
        have hy' : (⟨q.1, hfI_sub q.2⟩ : (TMDelete G₀ W₀).E) = eqE y := Subtype.ext hxy.symm
        have hmem := (mem_edgeFamily _ _ _).mp (hg_mem ⟨y.1, ⟨y, hy, rfl⟩⟩)
        rw [mem_edgeFamily]
        refine ⟨(hfI_sub' q.2).1, ?_⟩
        have hp := mem_ground_iff.mp y.2
        have heq_sub : (eqE.symm ⟨q.1, hfI_sub q.2⟩ : (TMDelete G W).E) = y := by
          rw [hy', eqE.symm_apply_apply]
        have hq_fst : q.1.1 = eV ⟨y.1.1, hp.1⟩ := by
          have := congrArg (fun z : (TMDelete G₀ W₀).E ↦ z.1.1) hy'
          exact this
        rw [hq_fst, hInc]
        simpa [heq_sub] using hmem.2
    · rintro ⟨g, hg_inj, hg_mem⟩
      refine ⟨fun p ↦ eE.symm (g ⟨(eqE ⟨p.1, hI_sub p.2⟩).1, ⟨eqE ⟨p.1, hI_sub p.2⟩,
        ⟨⟨p.1, hI_sub p.2⟩, by
          rcases p.2 with ⟨y, hy, hxy⟩
          have hy' : (⟨p.1, hI_sub p.2⟩ : (TMDelete G W).E) = y := Subtype.ext hxy.symm
          exact hy' ▸ hy, rfl⟩, rfl⟩⟩).1, fun p₁ p₂ hp ↦ ?_, fun p ↦ ?_⟩
      · have hsub := hg_inj (Subtype.ext (eE.symm.injective hp))
        have hval := congrArg (fun x : J₀ ↦ x.1) hsub
        have heq1 : eqE ⟨p₁.1, hI_sub p₁.2⟩ = eqE ⟨p₂.1, hI_sub p₂.2⟩ := Subtype.ext hval
        exact Subtype.ext (congrArg (fun x : (TMDelete G W).E ↦ x.1) (eqE.injective heq1))
      · have hmem := (mem_edgeFamily _ _ _).mp (hg_mem ⟨(eqE ⟨p.1, hI_sub p.2⟩).1,
          ⟨eqE ⟨p.1, hI_sub p.2⟩, ⟨⟨p.1, hI_sub p.2⟩, by
            rcases p.2 with ⟨y, hy, hxy⟩
            have hy' : (⟨p.1, hI_sub p.2⟩ : (TMDelete G W).E) = y := Subtype.ext hxy.symm
            exact hy' ▸ hy, rfl⟩, rfl⟩⟩)
        rw [mem_edgeFamily]
        refine ⟨(hI_sub' p.2).1, ?_⟩
        have hinc₀ := hmem.2
        rw [hInc] at hinc₀
        simpa [eqE] using hinc₀
  exact ⟨n, m, G₀, inferInstance, inferInstance, W₀, hW₀, ⟨hiso⟩⟩

/-- `TMDelete G W` is a graphical transversal matroid for every finite multigraph `G` and
vertex subset `W`. -/
theorem TMDelete_isGraphicalTransversal (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (W : Set α) : IsGraphicalTransversal (TMDelete G W) := by
  obtain ⟨n, m, G₀, hV₀, hE₀, W₀, hW₀, hiso⟩ := exists_fin_iso_TMDelete G W
  exact (isGraphicalTransversal_def _).mpr ⟨Fin n, Fin m, G₀, hV₀, hE₀, W₀, hW₀, Or.inl hiso⟩

/-- The dual `(TMDelete G W)✶` is a graphical transversal matroid for every finite multigraph `G`
and vertex subset `W`. -/
theorem TMDelete_dual_isGraphicalTransversal (G : Graph α β)
    [Finite V(G)] [Finite E(G)] (W : Set α) : IsGraphicalTransversal (TMDelete G W)✶ := by
  obtain ⟨n, m, G₀, hV₀, hE₀, W₀, hW₀, ⟨e⟩⟩ := exists_fin_iso_TMDelete G W
  exact (isGraphicalTransversal_def _).mpr
    ⟨Fin n, Fin m, G₀, hV₀, hE₀, W₀, hW₀, Or.inr ⟨e.dual⟩⟩

/-- Every graphical transversal matroid is bi-transversal. -/
theorem IsGraphicalTransversal.isBiTransversalMatroid {γ : Type*} {M : Matroid γ}
    (hM : IsGraphicalTransversal M) :
    IsBiTransversalMatroid M := by
  obtain ⟨α, β, G, hV, hE, W, -, hiso | hiso⟩ := (isGraphicalTransversal_def M).mp hM
  · obtain ⟨e⟩ := hiso
    exact (TMDelete_isBiTransversal' G W).of_iso e.symm
  · obtain ⟨e⟩ := hiso
    exact (TMDelete_isBiTransversal' G W).dual.of_iso e.symm

end BiTransversal

end Papers.arxiv_2402_17473
