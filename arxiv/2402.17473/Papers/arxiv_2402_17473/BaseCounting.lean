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

public import Papers.arxiv_2402_17473.ContractionAndBiTransversal

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Base Counting for Graphical Transversal Matroids (`arXiv:2402.17473`, Theorem 1.3)

Formalizes Theorem 1.3 (`\label{graphical}`) and its proof from Mahdi Ebrahimi,
*A new class of bi-transversal matroids* (`a-new-class.tex`,
`arXiv:2402.17473`), giving an explicit binomial-sum formula over orientation outdegree classes
`D^+(G[V \ W])` for the number of bases of `TM(G, W)` and `TM(G, W)✶`.

## Main declarations

- `finite_setOf_isBase`: the set of bases of a finite matroid is finite.
- `dual_ncard_isBase_eq`: duality preserves the number of bases of a matroid.
- `ncard_isBase_eq_of_iso`, `ncard_isBase_eq_of_isIso`: isomorphic matroids have equal base counts.
- `deleteVerts_eq_induce`: identification of `G.deleteVerts W` with `G.induce (V(G) \ W)`.
- `isBase_TMDelete_dual_iff_exists_orientation`: characterization of bases of `(TMDelete G W)✶`
  via orientations of `G.deleteVerts W` (`O`-bases).
- `TMDelete_ncard_bases_eq_outdegreeClass`: base count of `TMDelete G W` summed over
  `OutdegreeClass (G.deleteVerts W)`.
- `TMDelete_ncard_bases_eq`, `TMDelete_ncard_bases_eq_induce`: explicit base-counting formula over
  `outdegreeTuples (G.deleteVerts W) enum` (and `G.induce (V(G) \ W)`).
- `TM_ncard_bases_eq`, `TMDelete_dual_ncard_bases_eq`: specializations to `TM G` (`W = ∅`) and
  `(TMDelete G W)✶`.

## Source correspondence

- Section 1 & Section 2 (`a-new-class.tex`, lines 93–100, 164–180):
  - Orientation classes `D^+(G[V \ W])`, Theorem 1.3 (`\label{graphical}`), and its proof via
    duality, `O`-bases of `(TM(G, W))✶ = M[A']`, and counting per outdegree class.
-/

public section

open Set Function
open scoped Graph Matroid BigOperators

namespace Papers.arxiv_2402_17473

section MatroidBaseCount

/-- The set of all bases of a finite matroid is finite. -/
lemma finite_setOf_isBase {γ : Type*} (M : Matroid γ) [M.Finite] :
    {B : Set γ | M.IsBase B}.Finite :=
  M.ground_finite.powerset.subset fun _ hB ↦ hB.subset_ground

/-- A matroid and its dual have the same number of bases. -/
theorem dual_ncard_isBase_eq {γ : Type*} (M : Matroid γ) :
    {B : Set γ | M✶.IsBase B}.ncard = {B : Set γ | M.IsBase B}.ncard := by
  refine Set.ncard_congr (fun B _ ↦ M.E \ B) ?_ ?_ ?_
  · intro B (hB : M✶.IsBase B)
    exact (Matroid.dual_isBase_iff (M := M) hB.subset_ground).mp hB
  · intro B₁ B₂ (hB₁ : M✶.IsBase B₁) (hB₂ : M✶.IsBase B₂) heq
    have h1 : B₁ ⊆ M.E := hB₁.subset_ground
    have h2 : B₂ ⊆ M.E := hB₂.subset_ground
    rw [← sdiff_sdiff_cancel_left h1, heq, sdiff_sdiff_cancel_left h2]
  · intro B (hB : M.IsBase B)
    have hBM : B ⊆ M.E := hB.subset_ground
    refine ⟨M.E \ B, ?_, sdiff_sdiff_cancel_left hBM⟩
    change M✶.IsBase (M.E \ B)
    rw [Matroid.dual_isBase_iff (sdiff_subset : M.E \ B ⊆ M.E), sdiff_sdiff_cancel_left hBM]
    exact hB

/-- Matroid isomorphisms preserve the number of bases. -/
theorem ncard_isBase_eq_of_iso {γ δ : Type*} {M : Matroid γ} {N : Matroid δ} (e : M.Iso N) :
    {B : Set γ | M.IsBase B}.ncard = {B : Set δ | N.IsBase B}.ncard := by
  refine Set.ncard_congr (fun B _ ↦ e.image B) ?_ ?_ ?_
  · intro B (hB : M.IsBase B)
    exact (e.isBase_image_iff hB.subset_ground).mpr hB
  · intro B₁ B₂ (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂) heq
    have h := congrArg e.symm.image heq
    rwa [e.symm_image_image hB₁.subset_ground, e.symm_image_image hB₂.subset_ground] at h
  · intro B' (hB' : N.IsBase B')
    refine ⟨e.symm.image B', ?_, e.image_symm_image hB'.subset_ground⟩
    exact (e.symm.isBase_image_iff hB'.subset_ground).mpr hB'

/-- Isomorphic matroids have the same number of bases. -/
theorem ncard_isBase_eq_of_isIso {γ δ : Type*} {M : Matroid γ} {N : Matroid δ}
    (h : M.IsIso N) :
    {B : Set γ | M.IsBase B}.ncard = {B : Set δ | N.IsBase B}.ncard := by
  obtain ⟨e⟩ := h
  exact ncard_isBase_eq_of_iso e

end MatroidBaseCount

section GraphicalBaseCounting

variable {α : Type*} {β : Type*}

/-- Vertex deletion `G.deleteVerts W` coincides with the induced subgraph `G.induce (V(G) \ W)`. -/
lemma deleteVerts_eq_induce (G : Graph α β) (W : Set α) :
    G.deleteVerts W = G.induce (V(G) \ W) := by
  refine (Graph.Compatible.of_le_le G.deleteVerts_le (G.induce_le sdiff_subset)).ext ?_ ?_
  · rw [Graph.vertexSet_deleteVerts]
    rfl
  · ext e
    simp only [Graph.edgeSet_deleteVerts, Graph.edgeSet_induce, Set.mem_ofPred_eq, Set.mem_sdiff]
    exact ⟨fun ⟨x, y, hxy, hx, hy⟩ ↦ ⟨x, y, hxy, ⟨hxy.left_mem, hx⟩, ⟨hxy.right_mem, hy⟩⟩,
      fun ⟨x, y, hxy, ⟨_, hx⟩, ⟨_, hy⟩⟩ ↦ ⟨x, y, hxy, hx, hy⟩⟩

/-- The vertex set of `G.deleteVerts W` is finite whenever `V(G)` is finite. -/
lemma finite_vertexSet_deleteVerts (G : Graph α β) [Finite V(G)] (W : Set α) :
    Finite V(G.deleteVerts W) :=
  ((Set.toFinite V(G)).subset (G.deleteVerts_le (X := W)).vertexSet_mono).to_subtype

/-- The vertex set of `G.induce (V(G) \ W)` is finite whenever `V(G)` is finite. -/
lemma finite_vertexSet_induce (G : Graph α β) [Finite V(G)] (W : Set α) :
    Finite V(G.induce (V(G) \ W)) :=
  ((Set.toFinite V(G)).subset
    (G.induce_le (sdiff_subset : V(G) \ W ⊆ V(G))).vertexSet_mono).to_subtype

/-- The edge set of `G.induce (V(G) \ W)` is finite whenever `E(G)` is finite. -/
lemma finite_edgeSet_induce (G : Graph α β) [Finite E(G)] (W : Set α) :
    Finite E(G.induce (V(G) \ W)) :=
  ((Set.toFinite E(G)).subset
    (G.induce_le (sdiff_subset : V(G) \ W ⊆ V(G))).edgeSet_mono).to_subtype

private lemma TMDelete_dual_eq (G : Graph α β) [Finite V(G)] [Finite E(G)] (W : Set α) :
    (TMDelete G W)✶ =
      @Matroid.transversalMatroid _ _ (finite_edgeSet_deleteVerts G W)
        (groundSet G \ perfectSet G W) (restrictedEdgeFamily G W) := by
  rw [TMDelete_def, Matroid.dual_delete, TM_dual_eq_self, TM_contract_perfectSet]

private lemma TMDelete_dual_rank (G : Graph α β) [Finite V(G)] [Finite E(G)] (W : Set α) :
    (TMDelete G W)✶.rank = E(G.deleteVerts W).ncard := by
  rw [TMDelete_def, Matroid.dual_delete, TM_dual_eq_self, TM_contract_perfectSet_rank]

/-- Characterization of bases of `(TMDelete G W)✶` (`O`-bases): `B` is a base of `(TMDelete G W)✶`
iff `B ⊆ S_G \ S_G(W)` and there is an orientation `o` of `G.deleteVerts W` whose outdegree equals
`alphaVec B` at every vertex of `G.deleteVerts W`. -/
theorem isBase_TMDelete_dual_iff_exists_orientation (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (W : Set α) (B : Set (α × ℕ)) :
    (TMDelete G W)✶.IsBase B ↔
      B ⊆ groundSet G \ perfectSet G W ∧
        ∃ o : (G.deleteVerts W).Orientation,
          ∀ v : V(G.deleteVerts W), alphaVec B v.1 = orientationOutdeg o v := by
  classical
  have hfinE1 : Finite E(G.deleteVerts W) := finite_edgeSet_deleteVerts G W
  cases nonempty_fintype E(G.deleteVerts W)
  let N := @Matroid.transversalMatroid _ _ hfinE1
    (groundSet G \ perfectSet G W) (restrictedEdgeFamily G W)
  have hdual : (TMDelete G W)✶ = N := TMDelete_dual_eq G W
  have hrkN : N.rank = E(G.deleteVerts W).ncard := by
    rw [← hdual, TMDelete_dual_rank]
  rw [hdual]
  constructor
  · intro hBN
    have hB_sub : B ⊆ groundSet G \ perfectSet G W := by
      have hsub := hBN.subset_ground
      rwa [Matroid.transversalMatroid_ground] at hsub
    refine ⟨hB_sub, ?_⟩
    have hB_card : B.ncard = E(G.deleteVerts W).ncard := by
      rw [hBN.ncard_eq_rank, hrkN]
    obtain ⟨_, g, hg_inj, hg_mem⟩ := Matroid.transversalMatroid_indep_iff.mp hBN.indep
    have hB_fin : B.Finite := hBN.indep.finite
    have : Finite B := hB_fin.to_subtype
    cases nonempty_fintype B
    have hg_bij : Bijective g := (Fintype.bijective_iff_injective_and_card g).mpr
      ⟨hg_inj, by rw [Set.fintypeCard_eq_ncard, Set.fintypeCard_eq_ncard, hB_card]⟩
    let τ : E(G.deleteVerts W) ≃ B := (Equiv.ofBijective g hg_bij).symm
    have hτ_mem : ∀ e : E(G.deleteVerts W),
        (τ e).1 ∈ groundSet G ∧ (G.deleteVerts W).Inc e.1 (τ e).1.1 := fun e ↦ by
      have hge : g (τ e) = e := (Equiv.ofBijective g hg_bij).apply_symm_apply e
      have hm := hg_mem (τ e)
      rwa [hge, mem_restrictedEdgeFamily] at hm
    let o : (G.deleteVerts W).Orientation :=
      (Graph.Orientation.ofHead
        (fun e ↦ ⟨(τ e).1.1, (hτ_mem e).2.vertex_mem⟩)
        (fun e ↦ (hτ_mem e).2)).reverse
    refine ⟨o, fun v ↦ ?_⟩
    have ho_tail : ∀ e : E(G.deleteVerts W),
        o.tail e = ⟨(τ e).1.1, (hτ_mem e).2.vertex_mem⟩ := fun e ↦ by
      rw [Graph.Orientation.reverse_tail, Graph.Orientation.ofHead_head]
    rw [alphaVec_def, orientationOutdeg_def]
    symm
    refine Set.ncard_congr (fun e _ ↦ (τ e).1.2) ?_ ?_ ?_
    · intro e he
      have htail : (o.tail e).1 = v.1 := congrArg Subtype.val he
      rw [ho_tail e] at htail
      have hp : (v.1, (τ e).1.2) = (τ e).1 := Prod.ext htail.symm rfl
      exact hp ▸ (τ e).2
    · intro e₁ e₂ he₁ he₂ hsnd
      have h1 : (o.tail e₁).1 = v.1 := congrArg Subtype.val he₁
      have h2 : (o.tail e₂).1 = v.1 := congrArg Subtype.val he₂
      rw [ho_tail e₁] at h1
      rw [ho_tail e₂] at h2
      exact τ.injective (Subtype.ext (Prod.ext (h1.trans h2.symm) hsnd))
    · intro i hi
      refine ⟨τ.symm ⟨(v.1, i), hi⟩, ?_, ?_⟩
      · apply Subtype.ext
        rw [ho_tail]
        exact congrArg (fun x : B ↦ x.1.1) (τ.apply_symm_apply ⟨(v.1, i), hi⟩)
      · exact congrArg (fun x : B ↦ x.1.2) (τ.apply_symm_apply ⟨(v.1, i), hi⟩)
  · rintro ⟨hB_sub, o, ho⟩
    have hBG : B ⊆ groundSet G := hB_sub.trans sdiff_subset
    have hB_fin : B.Finite := (groundSet_finite G).subset hBG
    have hB_vert : ∀ p ∈ B, p.1 ∈ V(G.deleteVerts W) := fun p hp ↦ by
      have hp' := hB_sub hp
      rw [groundSet_sdiff_perfectSet, mem_perfectSet] at hp'
      rw [Graph.vertexSet_deleteVerts]
      exact hp'.2.1
    let B_v : V(G.deleteVerts W) → Set ℕ := fun v ↦ {i : ℕ | (v.1, i) ∈ B}
    let E_v : V(G.deleteVerts W) → Set E(G.deleteVerts W) :=
      fun v ↦ {e : E(G.deleteVerts W) | o.tail e = v}
    have hBv_fin : ∀ v, (B_v v).Finite := fun v ↦ finite_fiber_of_subset_groundSet hBG v.1
    have hEv_fin : ∀ v, (E_v v).Finite := fun _ ↦ Set.toFinite _
    have hcard_v : ∀ v : V(G.deleteVerts W), Nat.card (B_v v) = Nat.card (E_v v) := fun v ↦ by
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, ← alphaVec_def, ← orientationOutdeg_def]
      exact ho v
    let eB : ∀ v, B_v v ≃ Fin (Nat.card (B_v v)) := fun v ↦
      @Finite.equivFin (B_v v) (hBv_fin v).to_subtype
    let eE : ∀ v, E_v v ≃ Fin (Nat.card (E_v v)) := fun v ↦
      @Finite.equivFin (E_v v) (hEv_fin v).to_subtype
    let eq_v : ∀ v, B_v v ≃ E_v v := fun v ↦
      (eB v).trans ((finCongr (hcard_v v)).trans (eE v).symm)
    let g : B → E(G.deleteVerts W) := fun p ↦
      (eq_v ⟨p.1.1, hB_vert p.1 p.2⟩ ⟨p.1.2, p.2⟩).1
    have hg_bij : Bijective g := by
      refine ⟨fun p₁ p₂ hp ↦ ?_, fun e ↦ ?_⟩
      · have hv₁ : o.tail (g p₁) = ⟨p₁.1.1, hB_vert p₁.1 p₁.2⟩ :=
          (eq_v ⟨p₁.1.1, hB_vert p₁.1 p₁.2⟩ ⟨p₁.1.2, p₁.2⟩).2
        have hv₂ : o.tail (g p₂) = ⟨p₂.1.1, hB_vert p₂.1 p₂.2⟩ :=
          (eq_v ⟨p₂.1.1, hB_vert p₂.1 p₂.2⟩ ⟨p₂.1.2, p₂.2⟩).2
        have hveq : (⟨p₁.1.1, hB_vert p₁.1 p₁.2⟩ : V(G.deleteVerts W)) =
            ⟨p₂.1.1, hB_vert p₂.1 p₂.2⟩ := by
          rw [← hv₁, ← hv₂, hp]
        have hp_fst : p₁.1.1 = p₂.1.1 := congrArg Subtype.val hveq
        have h_aux : ∀ {u₁ u₂ : V(G.deleteVerts W)} (hu : u₁ = u₂)
            {a₁ : B_v u₁} {a₂ : B_v u₂},
            (eq_v u₁ a₁).1 = (eq_v u₂ a₂).1 → a₁.1 = a₂.1 := by
          intro u₁ u₂ hu a₁ a₂ hval
          subst hu
          exact congrArg Subtype.val ((eq_v u₁).injective (Subtype.ext hval))
        have hp_snd : p₁.1.2 = p₂.1.2 := h_aux hveq hp
        exact Subtype.ext (Prod.ext hp_fst hp_snd)
      · let v := o.tail e
        let i := (eq_v v).symm ⟨e, rfl⟩
        refine ⟨⟨(v.1, i.1), i.2⟩, ?_⟩
        dsimp only [g]
        have happly : eq_v v i = ⟨e, rfl⟩ := (eq_v v).apply_symm_apply ⟨e, rfl⟩
        exact congrArg Subtype.val happly
    have hN_ind : N.Indep B := by
      rw [Matroid.transversalMatroid_indep_iff, and_iff_right hB_sub,
        Matroid.isPartialTransversal_def]
      refine ⟨g, hg_bij.injective, fun p ↦ ?_⟩
      rw [mem_restrictedEdgeFamily]
      refine ⟨hBG p.2, ?_⟩
      have hv : o.tail (g p) = ⟨p.1.1, hB_vert p.1 p.2⟩ :=
        (eq_v ⟨p.1.1, hB_vert p.1 p.2⟩ ⟨p.1.2, p.2⟩).2
      have hinc := o.tail_inc (g p)
      simpa only [hv] using hinc
    have : Finite B := hB_fin.to_subtype
    have hB_card : B.ncard = E(G.deleteVerts W).ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact Nat.card_eq_of_bijective g hg_bij
    obtain ⟨B₀, hB₀, hBB₀⟩ := hN_ind.exists_isBase_superset
    have hB₀_fin : B₀.Finite := hB₀.indep.finite
    have hB₀_card : B₀.ncard ≤ B.ncard := by
      rw [hB₀.ncard_eq_rank, hrkN, hB_card]
    exact (Set.eq_of_subset_of_ncard_le hBB₀ hB₀_card hB₀_fin) ▸ hB₀

private def basesOfOutdegreeClass (G : Graph α β) (W : Set α)
    (q : OutdegreeClass (G.deleteVerts W)) : Set (Set (α × ℕ)) :=
  {B : Set (α × ℕ) | B ⊆ groundSet G \ perfectSet G W ∧
    ∀ v : V(G.deleteVerts W), alphaVec B v.1 = q.outdegree v}

private lemma iUnion_basesOfOutdegreeClass (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (W : Set α) :
    (⋃ q : OutdegreeClass (G.deleteVerts W), basesOfOutdegreeClass G W q) =
      {B : Set (α × ℕ) | (TMDelete G W)✶.IsBase B} := by
  ext B
  simp only [Set.mem_iUnion, basesOfOutdegreeClass, Set.mem_ofPred_eq,
    isBase_TMDelete_dual_iff_exists_orientation]
  constructor
  · rintro ⟨q, hB, hq⟩
    refine ⟨hB, ?_⟩
    obtain ⟨o, rfl⟩ := Quotient.exists_rep q
    simp only [OutdegreeClass.outdegree_mk] at hq
    exact ⟨o, hq⟩
  · rintro ⟨hB, o, ho⟩
    refine ⟨Quotient.mk (outdegreeRel (G.deleteVerts W)) o, hB, ?_⟩
    simp only [OutdegreeClass.outdegree_mk]
    exact ho

private lemma pairwise_disjoint_basesOfOutdegreeClass (G : Graph α β) (W : Set α) :
    Pairwise (Disjoint on basesOfOutdegreeClass G W) := by
  intro q₁ q₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro B hB₁ hB₂
  apply hne
  obtain ⟨o₁, rfl⟩ := Quotient.exists_rep q₁
  obtain ⟨o₂, rfl⟩ := Quotient.exists_rep q₂
  refine Quotient.sound ((outdegreeRel_iff o₁ o₂).mpr fun v ↦ ?_)
  have h1 := hB₁.2 v
  have h2 := hB₂.2 v
  simp only [OutdegreeClass.outdegree_mk] at h1 h2
  exact h1.symm.trans h2

private lemma finite_basesOfOutdegreeClass (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (W : Set α) (q : OutdegreeClass (G.deleteVerts W)) :
    (basesOfOutdegreeClass G W q).Finite := by
  have hsub : basesOfOutdegreeClass G W q ⊆ {B : Set (α × ℕ) | (TMDelete G W)✶.IsBase B} := by
    rw [← iUnion_basesOfOutdegreeClass]
    exact Set.subset_iUnion _ q
  exact (finite_setOf_isBase (TMDelete G W)✶).subset hsub

private noncomputable def basesOfOutdegreeClassEquivPi (G : Graph α β) (W : Set α)
    (q : OutdegreeClass (G.deleteVerts W)) :
    basesOfOutdegreeClass G W q ≃
      ((v : V(G.deleteVerts W)) →
        ↥((Finset.Icc 1 (G.degree v.1)).powersetCard (q.outdegree v))) where
  toFun B := fun v ↦
    let S_v : Set ℕ := {i : ℕ | (v.1, i) ∈ B.1}
    have hfin : S_v.Finite := finite_fiber_of_subset_groundSet (B.2.1.trans sdiff_subset) v.1
    ⟨hfin.toFinset, Finset.mem_powersetCard.mpr ⟨fun i hi ↦ by
      rw [Set.Finite.mem_toFinset] at hi
      have hp := (B.2.1 hi).1
      rw [mem_groundSet] at hp
      exact Finset.mem_Icc.mpr hp.2, by
      rw [← Set.ncard_eq_toFinset_card _ hfin, ← alphaVec_def]
      exact B.2.2 v⟩⟩
  invFun f :=
    ⟨{p : α × ℕ | ∃ hv : p.1 ∈ V(G.deleteVerts W), p.2 ∈ (f ⟨p.1, hv⟩).1}, by
      refine ⟨?_, ?_⟩
      · rintro ⟨v, i⟩ ⟨hv, hi⟩
        have hmem := Finset.mem_powersetCard.mp (f ⟨v, hv⟩).2
        have hIcc := Finset.mem_Icc.mp (hmem.1 hi)
        rw [Graph.vertexSet_deleteVerts] at hv
        rw [groundSet_sdiff_perfectSet, mem_perfectSet]
        exact ⟨hv.1, hv, hIcc⟩
      · intro v
        rw [alphaVec_def]
        have hfib : {i : ℕ | (v.1, i) ∈ {p : α × ℕ | ∃ hv : p.1 ∈ V(G.deleteVerts W),
            p.2 ∈ (f ⟨p.1, hv⟩).1}} = ((f v).1 : Set ℕ) := by
          ext i
          simp only [Set.mem_ofPred_eq, Finset.mem_coe]
          exact ⟨fun ⟨_, hi⟩ ↦ hi, fun hi ↦ ⟨v.2, hi⟩⟩
        rw [hfib, Set.ncard_coe_finset]
        exact (Finset.mem_powersetCard.mp (f v).2).2⟩
  left_inv B := by
    apply Subtype.ext
    ext ⟨v, i⟩
    simp only [Set.mem_ofPred_eq, Set.Finite.mem_toFinset]
    refine ⟨fun ⟨_, hi⟩ ↦ hi, fun hi ↦ ⟨?_, hi⟩⟩
    have hp := B.2.1 hi
    rw [groundSet_sdiff_perfectSet, mem_perfectSet] at hp
    rw [Graph.vertexSet_deleteVerts]
    exact hp.2.1
  right_inv f := by
    ext v i
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, hi⟩ ↦ hi, fun hi ↦ ⟨v.2, hi⟩⟩

private lemma ncard_basesOfOutdegreeClass (G : Graph α β) (W : Set α)
    [Fintype V(G.deleteVerts W)] (q : OutdegreeClass (G.deleteVerts W)) :
    (basesOfOutdegreeClass G W q).ncard =
      ∏ v : V(G.deleteVerts W), Nat.choose (G.degree v.1) (q.outdegree v) := by
  classical
  rw [← Nat.card_coe_set_eq, Nat.card_congr (basesOfOutdegreeClassEquivPi G W q),
    Nat.card_eq_fintype_card, Fintype.card_pi]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [Fintype.card_coe, Finset.card_powersetCard, Nat.card_Icc, add_tsub_cancel_right]

/-- Base-counting formula for `TMDelete G W` expressed as a sum over `OutdegreeClass`. -/
theorem TMDelete_ncard_bases_eq_outdegreeClass (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (W : Set α) [Fintype V(G.deleteVerts W)] [Fintype (OutdegreeClass (G.deleteVerts W))] :
    {B : Set (α × ℕ) | (TMDelete G W).IsBase B}.ncard =
      ∑ q : OutdegreeClass (G.deleteVerts W),
        ∏ v : V(G.deleteVerts W), Nat.choose (G.degree v.1) (q.outdegree v) := by
  have hfinE1 : Finite E(G.deleteVerts W) := finite_edgeSet_deleteVerts G W
  have hfinV1 : Finite V(G.deleteVerts W) := finite_vertexSet_deleteVerts G W
  have hfinQ : Finite (OutdegreeClass (G.deleteVerts W)) := finite_outdegreeClass _
  rw [← dual_ncard_isBase_eq, ← iUnion_basesOfOutdegreeClass,
    Set.ncard_iUnion_of_finite (finite_basesOfOutdegreeClass G W)
      (pairwise_disjoint_basesOfOutdegreeClass G W),
    finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  exact ncard_basesOfOutdegreeClass G W q

/-- Explicit base-counting formula for `TM(G, W)`: the number of bases of `TMDelete G W` equals
`∑ a ∈ outdegreeTuples (G.deleteVerts W) enum, ∏ i, Nat.choose (G.degree (enum i).1) (a i)`. -/
theorem TMDelete_ncard_bases_eq {n : ℕ} (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (W : Set α) (enum : Fin n ≃ V(G.deleteVerts W)) :
    {B : Set (α × ℕ) | (TMDelete G W).IsBase B}.ncard =
      ∑ a ∈ @outdegreeTuples _ _ _ (G.deleteVerts W) (finite_vertexSet_deleteVerts G W)
          (finite_edgeSet_deleteVerts G W) enum,
        ∏ i : Fin n, Nat.choose (G.degree (enum i).1) (a i) := by
  have hfinV1 : Finite V(G.deleteVerts W) := finite_vertexSet_deleteVerts G W
  have hfinE1 : Finite E(G.deleteVerts W) := finite_edgeSet_deleteVerts G W
  have hfinQ : Finite (OutdegreeClass (G.deleteVerts W)) := finite_outdegreeClass _
  cases nonempty_fintype V(G.deleteVerts W)
  cases nonempty_fintype (OutdegreeClass (G.deleteVerts W))
  rw [TMDelete_ncard_bases_eq_outdegreeClass G W]
  refine Finset.sum_bij (fun q _ i ↦ q.outdegree (enum i)) (fun q _ ↦ ?_)
    (fun q₁ _ q₂ _ h ↦ ?_) (fun a ha ↦ ?_) (fun q _ ↦ ?_)
  · rw [mem_outdegreeTuples]
    obtain ⟨o, rfl⟩ := Quotient.exists_rep q
    exact ⟨o, fun i ↦ OutdegreeClass.outdegree_mk o (enum i)⟩
  · obtain ⟨o₁, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨o₂, rfl⟩ := Quotient.exists_rep q₂
    refine Quotient.sound ((outdegreeRel_iff o₁ o₂).mpr fun v ↦ ?_)
    have hv := congr_fun h (enum.symm v)
    simpa only [Equiv.apply_symm_apply, OutdegreeClass.outdegree_mk] using hv
  · rw [mem_outdegreeTuples] at ha
    obtain ⟨o, ho⟩ := ha
    refine ⟨Quotient.mk (outdegreeRel (G.deleteVerts W)) o, Finset.mem_univ _, ?_⟩
    ext i
    rw [OutdegreeClass.outdegree_mk, ho i]
  · exact (Fintype.prod_equiv enum _ _ fun _ ↦ rfl).symm

private lemma outdegreeTuples_eq_of_eq {n : ℕ} {G₁ G₂ : Graph α β}
    [Finite V(G₁)] [Finite E(G₁)] [Finite V(G₂)] [Finite E(G₂)]
    (hG : G₁ = G₂) (enum₁ : Fin n ≃ V(G₁)) (enum₂ : Fin n ≃ V(G₂))
    (henum : ∀ i, (enum₁ i).1 = (enum₂ i).1) :
    outdegreeTuples G₁ enum₁ = outdegreeTuples G₂ enum₂ := by
  subst hG
  have h : enum₁ = enum₂ := Equiv.ext fun i ↦ Subtype.ext (henum i)
  subst h
  ext a
  simp only [mem_outdegreeTuples]

/-- Induced-subgraph version of the base-counting formula for `TM(G, W)` over
`G.induce (V(G) \ W)`. -/
theorem TMDelete_ncard_bases_eq_induce {n : ℕ} (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (W : Set α) (enum : Fin n ≃ V(G.induce (V(G) \ W))) :
    {B : Set (α × ℕ) | (TMDelete G W).IsBase B}.ncard =
      ∑ a ∈ @outdegreeTuples _ _ _ (G.induce (V(G) \ W)) (finite_vertexSet_induce G W)
          (finite_edgeSet_induce G W) enum,
        ∏ i : Fin n, Nat.choose (G.degree (enum i).1) (a i) := by
  have hV : V(G.induce (V(G) \ W)) = V(G.deleteVerts W) :=
    congrArg Graph.vertexSet (deleteVerts_eq_induce G W).symm
  let equivV : V(G.induce (V(G) \ W)) ≃ V(G.deleteVerts W) :=
    { toFun := fun x ↦ ⟨x.1, hV ▸ x.2⟩
      invFun := fun x ↦ ⟨x.1, hV.symm ▸ x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let enum' : Fin n ≃ V(G.deleteVerts W) := enum.trans equivV
  have henum : ∀ i, (enum' i).1 = (enum i).1 := fun _ ↦ rfl
  rw [TMDelete_ncard_bases_eq G W enum']
  rw [@outdegreeTuples_eq_of_eq _ _ _ (G.deleteVerts W) (G.induce (V(G) \ W))
    (finite_vertexSet_deleteVerts G W) (finite_edgeSet_deleteVerts G W)
    (finite_vertexSet_induce G W) (finite_edgeSet_induce G W)
    (deleteVerts_eq_induce G W) enum' enum henum]
  rfl

/-- Explicit base-counting formula for `TM(G)` (`W = ∅`). -/
theorem TM_ncard_bases_eq {n : ℕ} (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (enum : Fin n ≃ V(G)) :
    {B : Set (α × ℕ) | (TM G).IsBase B}.ncard =
      ∑ a ∈ outdegreeTuples G enum,
        ∏ i : Fin n, Nat.choose (G.degree (enum i).1) (a i) := by
  have hV : V(G) = V(G.deleteVerts ∅) := congrArg Graph.vertexSet G.deleteVerts_empty.symm
  let equivV : V(G) ≃ V(G.deleteVerts ∅) :=
    { toFun := fun x ↦ ⟨x.1, hV ▸ x.2⟩
      invFun := fun x ↦ ⟨x.1, hV.symm ▸ x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let enum' : Fin n ≃ V(G.deleteVerts ∅) := enum.trans equivV
  have henum : ∀ i, (enum' i).1 = (enum i).1 := fun _ ↦ rfl
  rw [← TMDelete_empty G, TMDelete_ncard_bases_eq G ∅ enum']
  rw [@outdegreeTuples_eq_of_eq _ _ _ (G.deleteVerts ∅) G
    (finite_vertexSet_deleteVerts G ∅) (finite_edgeSet_deleteVerts G ∅) _ _
    G.deleteVerts_empty enum' enum henum]
  rfl

/-- Explicit base-counting formula for `(TMDelete G W)✶`. -/
theorem TMDelete_dual_ncard_bases_eq {n : ℕ} (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (W : Set α) (enum : Fin n ≃ V(G.deleteVerts W)) :
    {B : Set (α × ℕ) | (TMDelete G W)✶.IsBase B}.ncard =
      ∑ a ∈ @outdegreeTuples _ _ _ (G.deleteVerts W) (finite_vertexSet_deleteVerts G W)
          (finite_edgeSet_deleteVerts G W) enum,
        ∏ i : Fin n, Nat.choose (G.degree (enum i).1) (a i) := by
  rw [dual_ncard_isBase_eq, TMDelete_ncard_bases_eq G W enum]

end GraphicalBaseCounting

end Papers.arxiv_2402_17473
