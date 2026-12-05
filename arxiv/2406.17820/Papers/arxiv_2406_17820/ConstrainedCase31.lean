module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Spectral conditions
   implying the existence of doubly chorded cycles without or with constraints",
   arXiv:2406.17820, https://arxiv.org/abs/2406.17820. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17820.ConstrainedCase31Claims

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 4 Case 3.1: `partX0 G X = ∅`

Formalization of Case 3.1 (`partX0 G (G.neighborFinset u) = ∅`, lines 893–1008) of Theorem 1.2
in Xu and Zhou (`arXiv:2406.17820`, under standard Lean axioms):

* Rayleigh edge-rotation contradictions eliminating `Y₁ ∪ Y₂` on `K₂` and `K₁,₂` components of
  `G[X]`, forcing `Y = ∅`.
* Component merging on `G[X₁ ∪ X₂]` via `SimpleGraph.rotateEdges`, forcing `G[X₁ ∪ X₂]` to have
  at most one component.
* **Main Case 3.1 theorem** (`case31_partX0_empty`): eliminating `K₁ ∨ r K₃`,
  `K₁ ∨ (K₂ ∪ r K₃)`, and `K₁ ∨ (K₁,ₜ ∪ r K₃)` (`r ≥ 1`), leaving `6 ≤ n ≤ 9` and
  `G ≃g graphK11 n`.
-/

public section

namespace Papers.arxiv_2406_17820

open SimpleGraph
open scoped Matrix

/-! ### 1. Edge-Modification and Rayleigh Strictness Helpers -/

section RotationHelpers

private def modifyEdges {V : Type*} (G : SimpleGraph V)
    (Edel Eadd : Finset (Sym2 V)) : SimpleGraph V where
  Adj a b := a ≠ b ∧ ((G.Adj a b ∧ s(a, b) ∉ Edel) ∨ s(a, b) ∈ Eadd)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa only [Sym2.eq_swap, G.adj_comm] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma modifyEdges_adj {V : Type*} (G : SimpleGraph V)
    {Edel Eadd : Finset (Sym2 V)} (hnd : ∀ e ∈ Eadd, ¬ e.IsDiag) {a b : V} :
    (modifyEdges G Edel Eadd).Adj a b ↔ (G.Adj a b ∧ s(a, b) ∉ Edel) ∨ s(a, b) ∈ Eadd := by
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  rcases h with ⟨hadj, _⟩ | hadd
  · exact hadj.ne
  · intro hab; exact hnd s(a, b) hadd (Sym2.mk_isDiag_iff.mpr hab)

private lemma modifyEdges_sdiff_left {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Edel Eadd : Finset (Sym2 V)}
    [DecidableRel (modifyEdges G Edel Eadd).Adj]
    (hnd : ∀ e ∈ Eadd, ¬ e.IsDiag) (hdisj : Disjoint Eadd G.edgeFinset) :
    (modifyEdges G Edel Eadd).edgeFinset \ G.edgeFinset = Eadd := by
  ext e
  induction e using Sym2.ind with | _ a b
  simp only [Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet, modifyEdges_adj G hnd]
  refine ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun h ↦ absurd h.1 h2) id,
    fun h ↦ ⟨Or.inr h, fun hadj ↦ Finset.disjoint_left.mp hdisj h (mem_edgeFinset.mpr hadj)⟩⟩

private lemma modifyEdges_sdiff_right {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Edel Eadd : Finset (Sym2 V)}
    [DecidableRel (modifyEdges G Edel Eadd).Adj]
    (hnd : ∀ e ∈ Eadd, ¬ e.IsDiag) (hdel : Edel ⊆ G.edgeFinset)
    (hdisj : Disjoint Eadd G.edgeFinset) :
    G.edgeFinset \ (modifyEdges G Edel Eadd).edgeFinset = Edel := by
  ext e
  induction e using Sym2.ind with | _ a b
  simp only [Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet, modifyEdges_adj G hnd, not_or,
    not_and, not_not]
  refine ⟨fun ⟨hadj, h1, _⟩ ↦ h1 hadj, fun h ↦ ?_⟩
  have hadj : G.Adj a b := mem_edgeFinset.mp (hdel h)
  exact ⟨hadj, fun _ ↦ h, fun hadd ↦ Finset.disjoint_left.mp hdisj hadd (hdel h)⟩

private lemma modifyEdges_quad_sub {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Edel Eadd : Finset (Sym2 V)}
    [DecidableRel (modifyEdges G Edel Eadd).Adj]
    (hnd : ∀ e ∈ Eadd, ¬ e.IsDiag) (hdel : Edel ⊆ G.edgeFinset)
    (hdisj : Disjoint Eadd G.edgeFinset) (x : V → ℝ) :
    x ⬝ᵥ (((modifyEdges G Edel Eadd).adjMatrix ℝ - G.adjMatrix ℝ) *ᵥ x) =
      2 * ((∑ e ∈ Eadd, Sym2.lift ⟨fun a b ↦ x a * x b, fun _ _ ↦ mul_comm _ _⟩ e) -
        ∑ e ∈ Edel, Sym2.lift ⟨fun a b ↦ x a * x b, fun _ _ ↦ mul_comm _ _⟩ e) := by
  classical
  rw [SimpleGraph.dotProduct_adjMatrix_sub_mulVec_self_eq_two_mul_sum_sdiff_edgeFinset,
    modifyEdges_sdiff_left G hnd hdisj, modifyEdges_sdiff_right G hnd hdel hdisj]

private lemma adjSpectralRadius_lt_of_quad_sub_nonneg_of_row_lt {V : Type*} [Fintype V]
    [Nonempty V] {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj] {x : V → ℝ}
    (hx_pos : ∀ i, 0 < x i) (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hnn : 0 ≤ x ⬝ᵥ ((G'.adjMatrix ℝ - G.adjMatrix ℝ) *ᵥ x))
    {v : V} (hrow_lt : (G'.adjMatrix ℝ *ᵥ x) v < (G.adjMatrix ℝ *ᵥ x) v) :
    G.adjSpectralRadius < G'.adjSpectralRadius := by
  obtain ⟨c, hc_pos, hc_unit⟩ := exists_unit_norm_of_pos hx_pos
  have hle_quad : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ≤ x ⬝ᵥ (G'.adjMatrix ℝ *ᵥ x) := by
    rw [Matrix.sub_mulVec, dotProduct_sub] at hnn; linarith
  have hray : G.adjSpectralRadius ≤ (c • x) ⬝ᵥ (G'.adjMatrix ℝ *ᵥ (c • x)) := by
    have h1 : (c • x) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (c • x)) = G.adjSpectralRadius := by
      rw [Matrix.mulVec_smul, hx_eig, smul_comm, dotProduct_smul, smul_eq_mul, hc_unit, mul_one]
    have h2 : (c • x) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (c • x)) ≤ (c • x) ⬝ᵥ (G'.adjMatrix ℝ *ᵥ (c • x)) := by
      simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle_quad hc_pos.le) hc_pos.le
    linarith
  refine adjSpectralRadius_lt_of_rayleigh_ge_ne G' hc_unit hray fun heq ↦ ?_
  have hv := congrFun heq v
  simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at hv
  have hGv := congrFun hx_eig v
  simp only [Pi.smul_apply, smul_eq_mul] at hGv
  nlinarith

private lemma row_lt_of_neighbor_sub_strict {V : Type*} [Fintype V] {G G' : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] {x : V → ℝ} (hx_pos : ∀ i, 0 < x i) {v z : V}
    (hsub : ∀ w, G'.Adj v w → G.Adj v w) (hG : G.Adj v z) (hG' : ¬ G'.Adj v z) :
    (G'.adjMatrix ℝ *ᵥ x) v < (G.adjMatrix ℝ *ᵥ x) v := by
  classical
  rw [SimpleGraph.adjMatrix_mulVec_apply, SimpleGraph.adjMatrix_mulVec_apply]
  have hs : G'.neighborFinset v ⊆ G.neighborFinset v := fun w hw ↦
    (G.mem_neighborFinset v w).mpr (hsub w ((G'.mem_neighborFinset v w).mp hw))
  have hzG : z ∈ G.neighborFinset v := (G.mem_neighborFinset v z).mpr hG
  have hzG' : z ∉ G'.neighborFinset v := fun h ↦ hG' ((G'.mem_neighborFinset v z).mp h)
  rw [← Finset.sum_sdiff hs]
  have hpos : 0 < ∑ w ∈ G.neighborFinset v \ G'.neighborFinset v, x w :=
    Finset.sum_pos (fun w _ ↦ hx_pos w) ⟨z, Finset.mem_sdiff.mpr ⟨hzG, hzG'⟩⟩
  linarith

private lemma disjoint_image_sym2_pair {V : Type*} [DecidableEq V] {a b : V} {S T : Finset V}
    (hab : a ≠ b) (haT : a ∉ T) :
    Disjoint (S.image fun z ↦ s(a, z)) (T.image fun z ↦ s(b, z)) :=
  Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨z₂, hz₂, hEq⟩ := Finset.mem_image.mp h2
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
    rcases hEq with ⟨h, _⟩ | ⟨h, h'⟩
    · exact hab h.symm
    · exact haT (h' ▸ hz₂)

private lemma disjoint_image_sym2_induce {V : Type*} [DecidableEq V] {a : V} {S T : Finset V}
    {E : Finset (Sym2 V)} [DecidablePred fun e : Sym2 V ↦ ∀ c ∈ e, c ∈ T] (haT : a ∉ T) :
    Disjoint (S.image fun z ↦ s(a, z)) (E.filter fun e ↦ ∀ c ∈ e, c ∈ T) :=
  Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp h1
    exact haT ((Finset.mem_filter.mp h2).2 a (Sym2.mem_mk_left a z))

private lemma edgeFinset_filter_YH_eq_U12 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v₁ v₂ : V} (hv12 : v₁ ≠ v₂)
    (hv₁X : v₁ ∈ G.neighborFinset u) (hv₂X : v₂ ∈ G.neighborFinset u)
    (hdeg : ∀ z ∈ (Finset.univ \ insert u (G.neighborFinset u)).filter (G.Adj v₁) ∪
        (Finset.univ \ insert u (G.neighborFinset u)).filter (G.Adj v₂), G.degree z = 2) :
    let X := G.neighborFinset u
    let Y := Finset.univ \ insert u X
    let N₁ := Y.filter (G.Adj v₁)
    let N₂ := Y.filter (G.Adj v₂)
    let YH := N₁ ∪ N₂
    let U₀ := N₁ ∩ N₂
    let U₁₂ := (N₁ \ U₀) ∪ (N₂ \ U₀)
    G.edgeFinset.filter (fun e ↦ ∀ a ∈ e, a ∈ YH) =
      G.edgeFinset.filter (fun e ↦ ∀ a ∈ e, a ∈ U₁₂) := by
  intro X Y N₁ N₂ YH U₀ U₁₂
  have hU₀_noY : ∀ a ∈ U₀, ∀ b ∈ YH, ¬ G.Adj a b := fun a ha b hb hab ↦ by
    obtain ⟨ha1, ha2⟩ := Finset.mem_inter.mp ha
    have hda : G.degree a = 2 := hdeg a (Finset.mem_union_left _ ha1)
    have hsub : ({v₁, v₂} : Finset V) ⊆ G.neighborFinset a := fun w hw ↦ by
      rcases Finset.mem_insert.mp hw with hw1 | h2
      · rw [hw1]; exact (G.mem_neighborFinset a v₁).mpr (Finset.mem_filter.mp ha1).2.symm
      · rw [Finset.mem_singleton.mp h2]
        exact (G.mem_neighborFinset a v₂).mpr (Finset.mem_filter.mp ha2).2.symm
    have heq : ({v₁, v₂} : Finset V) = G.neighborFinset a := Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_pair hv12, G.card_neighborFinset_eq_degree, hda])
    have hb_in : b ∈ ({v₁, v₂} : Finset V) := heq ▸ (G.mem_neighborFinset a b).mpr hab
    have hbY : b ∈ Y := (Finset.mem_union.mp hb).elim
      (fun h ↦ (Finset.mem_filter.mp h).1) (fun h ↦ (Finset.mem_filter.mp h).1)
    rcases Finset.mem_insert.mp hb_in with hb1 | h2
    · rw [hb1] at hbY; exact (Finset.mem_sdiff.mp hbY).2 (Finset.mem_insert_of_mem hv₁X)
    · rw [Finset.mem_singleton.mp h2] at hbY
      exact (Finset.mem_sdiff.mp hbY).2 (Finset.mem_insert_of_mem hv₂X)
  ext e
  induction e using Sym2.ind with | _ a b
  simp only [Finset.mem_filter, mem_edgeFinset, mem_edgeSet]
  refine ⟨fun ⟨hab, hYH⟩ ↦ ⟨hab, fun c hc ↦ ?_⟩, fun ⟨hab, hU12⟩ ↦ ⟨hab, fun c hc ↦ ?_⟩⟩
  · have hcYH : c ∈ YH := hYH c hc
    by_cases hcU₀ : c ∈ U₀
    · rcases Sym2.mem_iff.mp hc with hca | hcb
      · rw [hca] at hcU₀
        exact False.elim (hU₀_noY a hcU₀ b (hYH b (Sym2.mem_mk_right a b)) hab)
      · rw [hcb] at hcU₀
        exact False.elim (hU₀_noY b hcU₀ a (hYH a (Sym2.mem_mk_left a b)) hab.symm)
    · rcases Finset.mem_union.mp hcYH with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h1, hcU₀⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h2, hcU₀⟩)
  · rcases Finset.mem_union.mp (hU12 c hc) with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mp h1).1
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mp h2).1

private lemma sum_edgeFinset_induce_le_sum_mul {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (x : V → ℝ) (u : V) (hxu : 0 < x u)
    (hx_pos : ∀ z ∈ S, 0 < x z) (hx_lt : ∀ z ∈ S, x z < x u)
    (hdeg : ∀ z ∈ S, degIn G S z ≤ 1) :
    ∑ e ∈ G.edgeFinset.filter (fun e ↦ ∀ a ∈ e, a ∈ S),
        Sym2.lift ⟨fun a b ↦ x a * x b, fun _ _ ↦ mul_comm _ _⟩ e ≤
      ∑ z ∈ S, x u * x z := by
  by_cases hne : S.Nonempty
  · exact (two_mul_sum_edgeFinset_induce_lt_sum_mul G hne x u hxu hx_pos hx_lt hdeg).le
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    have hf : G.edgeFinset.filter (fun e ↦ ∀ a ∈ e, a ∈ (∅ : Finset V)) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
        induction e using Sym2.ind with | _ a b
        exact Finset.notMem_empty a ((Finset.mem_filter.mp he).2 a (Sym2.mem_mk_left a b))
    rw [hf, Finset.sum_empty, Finset.sum_empty]

end RotationHelpers

/-! ### 2. Eliminating `Y₁ ∪ Y₂` via Rayleigh Rotations and Deducing `Y = ∅` -/

section EliminateY

private lemma false_of_K2_pairY_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h5 : 5 ≤ Fintype.card V)
    (hDCC1 : ¬ HasDCC1 G) (hconn : G.Connected)
    (hmax : ∀ (H : SimpleGraph V) (dH : DecidableRel H.Adj),
      ¬ HasDCC1 H → @SimpleGraph.adjSpectralRadius V _ H dH ≤ G.adjSpectralRadius)
    (hspec : dcc1SpectralBound (Fintype.card V) ≤ G.adjSpectralRadius) {x : V → ℝ} {u v₁ v₂ : V}
    (hx_pos : ∀ i, 0 < x i) (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hx_max : ∀ v, x v ≤ x u) (hcut : ∀ v ≠ u, ¬ IsCutVertex G v)
    (hX0 : partX0 G (G.neighborFinset u) = ∅) (hv₁1 : v₁ ∈ partX1 G (G.neighborFinset u))
    (hv₂1 : v₂ ∈ partX1 G (G.neighborFinset u)) (hv12 : v₁ ≠ v₂) (h12 : G.Adj v₁ v₂)
    (hx21 : x v₂ ≤ x v₁)
    (hYH_ne : ((Finset.univ \ insert u (G.neighborFinset u)).filter (G.Adj v₁) ∪
      (Finset.univ \ insert u (G.neighborFinset u)).filter (G.Adj v₂)).Nonempty) : False := by
  classical
  have : Nonempty V := hconn.nonempty
  set X := G.neighborFinset u
  set Y := Finset.univ \ insert u X
  set N₁ := Y.filter (G.Adj v₁)
  set N₂ := Y.filter (G.Adj v₂)
  set YH := N₁ ∪ N₂
  set U₀ := N₁ ∩ N₂
  set U₁ := N₁ \ U₀
  set U₂ := N₂ \ U₀
  set U₁₂ := U₁ ∪ U₂
  have hv₁X : v₁ ∈ X := (mem_partX1_iff.mp hv₁1).1
  have hv₂X : v₂ ∈ X := (mem_partX1_iff.mp hv₂1).1
  have huv₁ : G.Adj u v₁ := (G.mem_neighborFinset u v₁).mp hv₁X
  have huv₂ : G.Adj u v₂ := (G.mem_neighborFinset u v₂).mp hv₂X
  have hcomp : compX G X v₁ = {v₁, v₂} := compX_eq_pair_of_mem_partX1 hv₁1 hv₂X h12
  have hclaim := degree_eq_two_of_mem_pairY h5 hDCC1 hconn hspec hx_eig (hx_pos u) hx_max hcut hX0
    (Or.inl hv₁1) hv12 (Or.inl ⟨hv₁1, hv₂1, h12, hcomp⟩)
  change ∀ z ∈ YH, G.degree z = 2 ∧ degIn G YH z ≤ 1 ∧
    Y.filter (G.Adj z) ⊆ YH ∧ X.filter (G.Adj z) ⊆ {v₁, v₂} at hclaim
  have hYH_sub_Y : YH ⊆ Y := Finset.union_subset (Finset.filter_subset _ _)
    (Finset.filter_subset _ _)
  have hu_not_YH : u ∉ YH := fun h ↦
    (Finset.mem_sdiff.mp (hYH_sub_Y h)).2 (Finset.mem_insert_self u X)
  have hv₁_not_YH : v₁ ∉ YH := fun h ↦
    (Finset.mem_sdiff.mp (hYH_sub_Y h)).2 (Finset.mem_insert_of_mem hv₁X)
  have hv₂_not_YH : v₂ ∉ YH := fun h ↦
    (Finset.mem_sdiff.mp (hYH_sub_Y h)).2 (Finset.mem_insert_of_mem hv₂X)
  let E_YH := G.edgeFinset.filter (fun e ↦ ∀ a ∈ e, a ∈ YH)
  let Edel := N₂.image (fun z ↦ s(v₂, z)) ∪ E_YH
  let Eadd := YH.image (fun z ↦ s(u, z)) ∪ U₂.image (fun z ↦ s(v₁, z))
  let G' := modifyEdges G Edel Eadd
  have hnd : ∀ e ∈ Eadd, ¬ e.IsDiag := fun e he ↦ by
    rcases Finset.mem_union.mp he with h1 | h2
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h1
      exact Sym2.mk_isDiag_iff.not.mpr fun h ↦ hu_not_YH (h ▸ hz)
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h2
      have hzYH : z ∈ YH := Finset.mem_union_right _ (Finset.mem_sdiff.mp hz).1
      exact Sym2.mk_isDiag_iff.not.mpr fun h ↦ hv₁_not_YH (h ▸ hzYH)
  have hdel : Edel ⊆ G.edgeFinset := Finset.union_subset
    (fun e he ↦ by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp he
      exact mem_edgeFinset.mpr (Finset.mem_filter.mp hz).2)
    (Finset.filter_subset _ _)
  have hdisj_add : Disjoint Eadd G.edgeFinset := Finset.disjoint_left.mpr fun e he hG ↦ by
    rcases Finset.mem_union.mp he with h1 | h2
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h1
      exact (Finset.mem_sdiff.mp (hYH_sub_Y hz)).2
        (Finset.mem_insert_of_mem ((G.mem_neighborFinset u z).mpr (mem_edgeFinset.mp hG)))
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h2
      obtain ⟨hz2, hz0⟩ := Finset.mem_sdiff.mp hz
      exact hz0 (Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz2).1, mem_edgeFinset.mp hG⟩, hz2⟩)
  have hEadd_disj : Disjoint (YH.image fun z ↦ s(u, z)) (U₂.image fun z ↦ s(v₁, z)) :=
    disjoint_image_sym2_pair huv₁.ne
      (fun h ↦ hu_not_YH (Finset.mem_union_right _ (Finset.mem_sdiff.mp h).1))
  have hEdel_disj : Disjoint (N₂.image fun z ↦ s(v₂, z)) E_YH :=
    disjoint_image_sym2_induce hv₂_not_YH
  have hG'_notDCC1 : ¬ HasDCC1 G' := by
    let B : Finset V := insert u ({v₁, v₂} ∪ YH)
    have hEadd_mem : ∀ {a b : V}, s(a, b) ∈ Eadd → (a = u ∨ a = v₁ ∨ b = u ∨ b = v₁) ∧
        a ∈ B ∧ b ∈ B := by
      intro a b h
      rcases Finset.mem_union.mp h with h1 | h2
      · obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp h1
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Or.inl rfl, Finset.mem_insert_self _ _,
            Finset.mem_insert_of_mem (Finset.mem_union_right _ hz)⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)),
            Finset.mem_insert_of_mem (Finset.mem_union_right _ hz), Finset.mem_insert_self _ _⟩
      · obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp h2
        have hzYH : z ∈ YH := Finset.mem_union_right _ (Finset.mem_sdiff.mp hz).1
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Or.inr (Or.inl rfl),
            Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_insert_self _ _)),
            Finset.mem_insert_of_mem (Finset.mem_union_right _ hzYH)⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)),
            Finset.mem_insert_of_mem (Finset.mem_union_right _ hzYH),
            Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_insert_self _ _))⟩
    have hEdel_touch : ∀ {a b : V}, s(a, b) ∈ Edel → a ∈ YH ∨ b ∈ YH := fun h ↦ by
      rcases Finset.mem_union.mp h with h1 | h2
      · obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp h1
        have hzYH : z ∈ YH := Finset.mem_union_right _ hz
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inr hzYH; exact Or.inl hzYH]
      · exact Or.inl ((Finset.mem_filter.mp h2).2 _ (Sym2.mem_mk_left _ _))
    have hEadd_touch : ∀ {a b : V}, s(a, b) ∈ Eadd → a ∈ YH ∨ b ∈ YH := fun h ↦ by
      rcases Finset.mem_union.mp h with h1 | h2
      · obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp h1
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inr hz; exact Or.inl hz]
      · obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp h2
        have hzYH : z ∈ YH := Finset.mem_union_right _ (Finset.mem_sdiff.mp hz).1
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inr hzYH; exact Or.inl hzYH]
    refine not_hasDCC1_of_split_bipartite_like hDCC1 (B := B) (u := u) (a₀ := v₁)
      (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_insert_self _ _)))
      huv₁.ne ?_ ?_ ?_
    · intro a b ha hb
      rw [modifyEdges_adj G hnd]
      have ha_notYH : a ∉ YH := fun h ↦ ha.elim (fun e ↦ hu_not_YH (e ▸ h))
        (fun hB ↦ hB (Finset.mem_insert_of_mem (Finset.mem_union_right _ h)))
      have hb_notYH : b ∉ YH := fun h ↦ hb.elim (fun e ↦ hu_not_YH (e ▸ h))
        (fun hB ↦ hB (Finset.mem_insert_of_mem (Finset.mem_union_right _ h)))
      have hndel : s(a, b) ∉ Edel := fun h ↦ (hEdel_touch h).elim ha_notYH hb_notYH
      have hnadd : s(a, b) ∉ Eadd := fun h ↦ (hEadd_touch h).elim ha_notYH hb_notYH
      simp [hndel, hnadd]
    · intro a b hadj haB hau
      rw [modifyEdges_adj G hnd] at hadj
      rcases hadj with ⟨hGab, _⟩ | hadd
      · have ha' : a = v₁ ∨ a = v₂ ∨ a ∈ YH := by
          have := (Finset.mem_insert.mp haB).resolve_left hau
          rcases Finset.mem_union.mp this with h12' | haYH
          · rcases Finset.mem_insert.mp h12' with rfl | h2
            · exact Or.inl rfl
            · exact Or.inr (Or.inl (Finset.mem_singleton.mp h2))
          · exact Or.inr (Or.inr haYH)
        by_cases hbu : b = u
        · exact hbu ▸ Finset.mem_insert_self _ _
        · by_cases hbX : b ∈ X
          · rcases ha' with rfl | rfl | haYH
            · obtain ⟨_, hfv₁, _⟩ := mem_partX1_of_mem_partX1_adj hv₁1 hv₂X h12
              have hb2 : b = v₂ := Finset.mem_singleton.mp
                (hfv₁ ▸ Finset.mem_filter.mpr ⟨hbX, hGab⟩)
              exact hb2 ▸ Finset.mem_insert_of_mem (Finset.mem_union_left _
                (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
            · obtain ⟨_, _, hfv₂⟩ := mem_partX1_of_mem_partX1_adj hv₁1 hv₂X h12
              have hb1 : b = v₁ := Finset.mem_singleton.mp
                (hfv₂ ▸ Finset.mem_filter.mpr ⟨hbX, hGab⟩)
              exact hb1 ▸ Finset.mem_insert_of_mem (Finset.mem_union_left _
                (Finset.mem_insert_self _ _))
            · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
                ((hclaim a haYH).2.2.2 (Finset.mem_filter.mpr ⟨hbX, hGab⟩)))
          · have hbY : b ∈ Y := Finset.mem_sdiff.mpr
              ⟨Finset.mem_univ b, fun h ↦ (Finset.mem_insert.mp h).elim hbu hbX⟩
            rcases ha' with rfl | rfl | haYH
            · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
                (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbY, hGab⟩)))
            · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
                (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hbY, hGab⟩)))
            · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
                ((hclaim a haYH).2.2.1 (Finset.mem_filter.mpr ⟨hbY, hGab⟩)))
      · exact (hEadd_mem hadd).2.2
    · intro a b haB hbB hadj
      rw [modifyEdges_adj G hnd] at hadj
      rcases hadj with ⟨hGab, hndel⟩ | hadd
      · by_contra hno
        push Not at hno
        obtain ⟨hau, hav₁, hbu, hbv₁⟩ := hno
        have hmem_rest : ∀ c ∈ B, c ≠ u → c ≠ v₁ → c = v₂ ∨ c ∈ YH := fun c hc hcu hcv₁ ↦ by
          rcases Finset.mem_union.mp ((Finset.mem_insert.mp hc).resolve_left hcu) with h12' | hcYH
          · exact Or.inl (Finset.mem_singleton.mp ((Finset.mem_insert.mp h12').resolve_left hcv₁))
          · exact Or.inr hcYH
        rcases hmem_rest a haB hau hav₁ with rfl | haYH <;>
          rcases hmem_rest b hbB hbu hbv₁ with rfl | hbYH
        · exact G.loopless.irrefl _ hGab
        · exact hndel (Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨b, Finset.mem_filter.mpr ⟨hYH_sub_Y hbYH, hGab⟩, rfl⟩))
        · exact hndel (Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨a, Finset.mem_filter.mpr ⟨hYH_sub_Y haYH, hGab.symm⟩, Sym2.eq_swap⟩))
        · exact hndel (Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨mem_edgeFinset.mpr hGab, fun c hc ↦
              (Sym2.mem_iff.mp hc).elim (· ▸ haYH) (· ▸ hbYH)⟩))
      · exact (hEadd_mem hadd).1
  have hE_YH_eq : E_YH = G.edgeFinset.filter (fun e ↦ ∀ a ∈ e, a ∈ U₁₂) :=
    edgeFinset_filter_YH_eq_U12 hv12 hv₁X hv₂X fun z hz ↦ (hclaim z hz).1
  have hU₀_disj_U₁₂ : Disjoint U₀ U₁₂ := Finset.disjoint_union_right.mpr
    ⟨Finset.disjoint_sdiff, Finset.disjoint_sdiff⟩
  have hYH_eq : U₀ ∪ U₁₂ = YH := by
    ext z; simp only [U₀, U₁₂, U₁, U₂, YH, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hN₂_eq : U₀ ∪ U₂ = N₂ := by
    ext z; simp only [U₀, U₂, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hU₀_disj_U₂ : Disjoint U₀ U₂ := Finset.disjoint_sdiff
  have hquad : x ⬝ᵥ ((G'.adjMatrix ℝ - G.adjMatrix ℝ) *ᵥ x) =
      2 * ((∑ z ∈ U₀, (x u - x v₂) * x z) + (∑ z ∈ U₂, (x v₁ - x v₂) * x z) +
        ((∑ z ∈ U₁₂, x u * x z) -
          ∑ e ∈ G.edgeFinset.filter (fun e ↦ ∀ a ∈ e, a ∈ U₁₂),
            Sym2.lift ⟨fun a b ↦ x a * x b, fun _ _ ↦ mul_comm _ _⟩ e)) := by
    rw [modifyEdges_quad_sub G hnd hdel hdisj_add x, Finset.sum_union hEadd_disj,
      Finset.sum_union hEdel_disj, sum_sym2_edge_image u YH hu_not_YH x,
      sum_sym2_edge_image v₁ U₂ (fun h ↦ hv₁_not_YH (Finset.mem_union_right _
        (Finset.mem_sdiff.mp h).1)) x,
      sum_sym2_edge_image v₂ N₂ (fun h ↦ hv₂_not_YH (Finset.mem_union_right _ h)) x,
      hE_YH_eq, ← hYH_eq, Finset.sum_union hU₀_disj_U₁₂, ← hN₂_eq, Finset.sum_union hU₀_disj_U₂]
    have h1 : (∑ z ∈ U₀, x u * x z) - (∑ z ∈ U₀, x v₂ * x z) =
        ∑ z ∈ U₀, (x u - x v₂) * x z := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2 : (∑ z ∈ U₂, x v₁ * x z) - (∑ z ∈ U₂, x v₂ * x z) =
        ∑ z ∈ U₂, (x v₁ - x v₂) * x z := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hterm0 : 0 ≤ ∑ z ∈ U₀, (x u - x v₂) * x z :=
    Finset.sum_nonneg fun z _ ↦ mul_nonneg (sub_nonneg.mpr (hx_max v₂)) (hx_pos z).le
  have hterm2 : 0 ≤ ∑ z ∈ U₂, (x v₁ - x v₂) * x z :=
    Finset.sum_nonneg fun z _ ↦ mul_nonneg (sub_nonneg.mpr hx21) (hx_pos z).le
  have hU₁₂_sub : U₁₂ ⊆ YH := hYH_eq ▸ Finset.subset_union_right
  have hlt : G.adjSpectralRadius < G'.adjSpectralRadius := by
    by_cases hU₁₂_ne : U₁₂.Nonempty
    · have hterm3 : ∑ e ∈ G.edgeFinset.filter (fun e ↦ ∀ a ∈ e, a ∈ U₁₂),
            Sym2.lift ⟨fun a b ↦ x a * x b, fun _ _ ↦ mul_comm _ _⟩ e <
          ∑ z ∈ U₁₂, x u * x z :=
        two_mul_sum_edgeFinset_induce_lt_sum_mul G hU₁₂_ne x u (hx_pos u)
          (fun z _ ↦ hx_pos z)
          (fun z hz ↦ weight_lt_max_of_degree_eq_two h5 hspec hx_pos hx_eig hx_max
            (hclaim z (hU₁₂_sub hz)).1)
          (fun z hz ↦ (degIn_mono G hU₁₂_sub z).trans (hclaim z (hU₁₂_sub hz)).2.1)
      have hx_ne : x ≠ 0 := fun h ↦ (hx_pos u).ne' (congrFun h u)
      exact SimpleGraph.adjSpectralRadius_lt_of_quad_sub_pos hx_ne hx_eig (by linarith)
    · have hU₁₂_e : U₁₂ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU₁₂_ne
      have hU₀_ne : U₀.Nonempty := by
        have := hYH_ne; rw [← hYH_eq, hU₁₂_e, Finset.union_empty] at this; exact this
      obtain ⟨z₀, hz₀⟩ := hU₀_ne
      have hterm3 : 0 ≤ (∑ z ∈ U₁₂, x u * x z) -
          ∑ e ∈ G.edgeFinset.filter (fun e ↦ ∀ a ∈ e, a ∈ U₁₂),
            Sym2.lift ⟨fun a b ↦ x a * x b, fun _ _ ↦ mul_comm _ _⟩ e := by
        have hle := sum_edgeFinset_induce_le_sum_mul G x u (hx_pos u)
          (fun z _ ↦ hx_pos z)
          (fun z hz ↦ weight_lt_max_of_degree_eq_two h5 hspec hx_pos hx_eig hx_max
            (hclaim z (hU₁₂_sub hz)).1)
          (fun z hz ↦ (degIn_mono G hU₁₂_sub z).trans (hclaim z (hU₁₂_sub hz)).2.1)
        linarith
      have hrow : (G'.adjMatrix ℝ *ᵥ x) v₂ < (G.adjMatrix ℝ *ᵥ x) v₂ := by
        refine row_lt_of_neighbor_sub_strict hx_pos (v := v₂) (z := z₀) (fun w hw ↦ ?_)
          (Finset.mem_filter.mp (Finset.mem_inter.mp hz₀).2).2 ?_
        · rw [modifyEdges_adj G hnd] at hw
          rcases hw with ⟨hGw, _⟩ | hadd
          · exact hGw
          · exfalso
            rcases Finset.mem_union.mp hadd with h1 | h2
            · obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp h1
              simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
              rcases heq with ⟨h, _⟩ | ⟨_, h⟩
              · exact huv₂.ne h
              · exact hv₂_not_YH (h ▸ hz)
            · obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp h2
              have hzYH : z ∈ YH := Finset.mem_union_right _ (Finset.mem_sdiff.mp hz).1
              simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
              rcases heq with ⟨h, _⟩ | ⟨_, h⟩
              · exact hv12 h
              · exact hv₂_not_YH (h ▸ hzYH)
        · rw [modifyEdges_adj G hnd]; push Not
          refine ⟨fun _ ↦ Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨z₀, (Finset.mem_inter.mp hz₀).2, rfl⟩), fun hadd ↦ ?_⟩
          rcases Finset.mem_union.mp hadd with h1 | h2
          · obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp h1
            simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
            rcases heq with ⟨h, _⟩ | ⟨_, h⟩
            · exact huv₂.ne h
            · exact hv₂_not_YH (h ▸ hz)
          · obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp h2
            have hzYH : z ∈ YH := Finset.mem_union_right _ (Finset.mem_sdiff.mp hz).1
            simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
            rcases heq with ⟨h, _⟩ | ⟨_, h⟩
            · exact hv12 h
            · exact hv₂_not_YH (h ▸ hzYH)
      exact adjSpectralRadius_lt_of_quad_sub_nonneg_of_row_lt hx_pos hx_eig (by linarith) hrow
  exact not_le_of_gt hlt (hmax G' inferInstance hG'_notDCC1)

private lemma false_of_K12_pairY_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h5 : 5 ≤ Fintype.card V)
    (hDCC1 : ¬ HasDCC1 G) (hconn : G.Connected)
    (hmax : ∀ (H : SimpleGraph V) (dH : DecidableRel H.Adj),
      ¬ HasDCC1 H → @SimpleGraph.adjSpectralRadius V _ H dH ≤ G.adjSpectralRadius)
    (hspec : dcc1SpectralBound (Fintype.card V) ≤ G.adjSpectralRadius) {x : V → ℝ}
    {u v₀ v₁ v₂ : V} (hx_pos : ∀ i, 0 < x i)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hx_max : ∀ v, x v ≤ x u) (hcut : ∀ v ≠ u, ¬ IsCutVertex G v)
    (hX0 : partX0 G (G.neighborFinset u) = ∅)
    (hv₀C : v₀ ∈ partX2Center G (G.neighborFinset u))
    (hv₁P : v₁ ∈ partX2PendantTwo G (G.neighborFinset u))
    (hv₂P : v₂ ∈ partX2PendantTwo G (G.neighborFinset u))
    (hv12 : v₁ ≠ v₂) (hv01 : v₀ ≠ v₁) (hv02 : v₀ ≠ v₂)
    (h01 : G.Adj v₀ v₁) (h02 : G.Adj v₀ v₂)
    (hfv₀ : (G.neighborFinset u).filter (G.Adj v₀) = {v₁, v₂})
    (hx21 : x v₂ ≤ x v₁)
    (hYH_ne : ((Finset.univ \ insert u (G.neighborFinset u)).filter (G.Adj v₁) ∪
      (Finset.univ \ insert u (G.neighborFinset u)).filter (G.Adj v₂)).Nonempty) : False := by
  classical
  have : Nonempty V := hconn.nonempty
  set X := G.neighborFinset u
  set Y := Finset.univ \ insert u X
  set N₁ := Y.filter (G.Adj v₁)
  set N₂ := Y.filter (G.Adj v₂)
  set YH := N₁ ∪ N₂
  set U₀ := N₁ ∩ N₂
  set U₁ := N₁ \ U₀
  set U₂ := N₂ \ U₀
  set U₁₂ := U₁ ∪ U₂
  have hP4 := isP4FreeOn_neighborFinset_of_not_hasDCC1 hDCC1 u
  have hY2p : partY2Prime G X Y = ∅ := partY2Prime_eq_empty_of_partX0_empty hDCC1 hconn hcut hX0
  have hv₀X : v₀ ∈ X := (mem_partX2_iff.mp (mem_partX2Center_iff.mp hv₀C).1).1
  have hv₁X : v₁ ∈ X := (mem_partX2_iff.mp (mem_partX2PendantTwo_iff.mp hv₁P).1).1
  have hv₂X : v₂ ∈ X := (mem_partX2_iff.mp (mem_partX2PendantTwo_iff.mp hv₂P).1).1
  have huv₀ : G.Adj u v₀ := (G.mem_neighborFinset u v₀).mp hv₀X
  have huv₁ : G.Adj u v₁ := (G.mem_neighborFinset u v₁).mp hv₁X
  have huv₂ : G.Adj u v₂ := (G.mem_neighborFinset u v₂).mp hv₂X
  have hcomp : compX G X v₁ = {v₀, v₁, v₂} :=
    compX_eq_triple_of_mem_partX2PendantTwo hP4 hv₀C hv₁X h01 hfv₀
  have hclaim := degree_eq_two_of_mem_pairY h5 hDCC1 hconn hspec hx_eig (hx_pos u) hx_max hcut hX0
    (Or.inr hv₁P) hv12 (Or.inr ⟨v₀, hv₀C, hv₁P, hv₂P, hv01, hv02, h01, h02, hfv₀, hcomp⟩)
  change ∀ z ∈ YH, G.degree z = 2 ∧ degIn G YH z ≤ 1 ∧
    Y.filter (G.Adj z) ⊆ YH ∧ X.filter (G.Adj z) ⊆ {v₁, v₂} at hclaim
  have hYH_sub_Y : YH ⊆ Y := Finset.union_subset (Finset.filter_subset _ _)
    (Finset.filter_subset _ _)
  have hu_not_YH : u ∉ YH := fun h ↦
    (Finset.mem_sdiff.mp (hYH_sub_Y h)).2 (Finset.mem_insert_self u X)
  have hv₀_not_YH : v₀ ∉ YH := fun h ↦
    (Finset.mem_sdiff.mp (hYH_sub_Y h)).2 (Finset.mem_insert_of_mem hv₀X)
  have hv₁_not_YH : v₁ ∉ YH := fun h ↦
    (Finset.mem_sdiff.mp (hYH_sub_Y h)).2 (Finset.mem_insert_of_mem hv₁X)
  have hv₂_not_YH : v₂ ∉ YH := fun h ↦
    (Finset.mem_sdiff.mp (hYH_sub_Y h)).2 (Finset.mem_insert_of_mem hv₂X)
  have hfv₁ : X.filter (G.Adj v₁) = {v₀} := by
    have hs := mem_sdiff_partX2Center_of_mem_partX2Center_adj hP4 hv₀C hv₁X h01
    obtain ⟨hd1, _⟩ := degIn_eq_one_and_existsUnique_center_of_mem_partX2_sdiff hP4 hs
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (degIn_apply G X v₁ ▸ hd1)
    have h0in : v₀ ∈ ({c} : Finset V) := hc ▸ Finset.mem_filter.mpr ⟨hv₀X, h01.symm⟩
    exact hc.trans (congrArg singleton (Finset.mem_singleton.mp h0in).symm)
  have hfv₂ : X.filter (G.Adj v₂) = {v₀} := by
    have hs := mem_sdiff_partX2Center_of_mem_partX2Center_adj hP4 hv₀C hv₂X h02
    obtain ⟨hd1, _⟩ := degIn_eq_one_and_existsUnique_center_of_mem_partX2_sdiff hP4 hs
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (degIn_apply G X v₂ ▸ hd1)
    have h0in : v₀ ∈ ({c} : Finset V) := hc ▸ Finset.mem_filter.mpr ⟨hv₀X, h02.symm⟩
    exact hc.trans (congrArg singleton (Finset.mem_singleton.mp h0in).symm)
  have hnot12 : ¬ G.Adj v₁ v₂ := fun h ↦
    hv02 (Finset.mem_singleton.mp (hfv₁ ▸ Finset.mem_filter.mpr ⟨hv₂X, h⟩)).symm
  have hnot0Y : ∀ z ∈ Y, ¬ G.Adj v₀ z := fun z hz h0z ↦
    (hY2p ▸ Finset.notMem_empty z) (mem_partY2Prime_iff.mpr ⟨hz, v₀, hv₀C, h0z⟩)
  let B : Finset V := insert u ({v₀, v₁, v₂} ∪ YH)
  have hG_noCross : ∀ {a b : V}, G.Adj a b → a ∈ B → a ≠ u → b ∈ B := by
    intro a b hGab haB hau
    by_cases hbu : b = u
    · exact hbu ▸ Finset.mem_insert_self _ _
    · have ha' : a = v₀ ∨ a = v₁ ∨ a = v₂ ∨ a ∈ YH := by
        rcases Finset.mem_union.mp ((Finset.mem_insert.mp haB).resolve_left hau) with h3 | haYH
        · rcases Finset.mem_insert.mp h3 with rfl | h12'
          · exact Or.inl rfl
          · rcases Finset.mem_insert.mp h12' with rfl | h2
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl (Finset.mem_singleton.mp h2)))
        · exact Or.inr (Or.inr (Or.inr haYH))
      by_cases hbX : b ∈ X
      · rcases ha' with rfl | rfl | rfl | haYH
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_insert_of_mem (hfv₀ ▸ Finset.mem_filter.mpr ⟨hbX, hGab⟩)))
        · have hb0 : b = v₀ := Finset.mem_singleton.mp (hfv₁ ▸ Finset.mem_filter.mpr ⟨hbX, hGab⟩)
          exact hb0 ▸ Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_insert_self _ _))
        · have hb0 : b = v₀ := Finset.mem_singleton.mp (hfv₂ ▸ Finset.mem_filter.mpr ⟨hbX, hGab⟩)
          exact hb0 ▸ Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_insert_self _ _))
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_insert_of_mem
            ((hclaim a haYH).2.2.2 (Finset.mem_filter.mpr ⟨hbX, hGab⟩))))
      · have hbY : b ∈ Y := Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ b, fun h ↦ (Finset.mem_insert.mp h).elim hbu hbX⟩
        rcases ha' with rfl | rfl | rfl | haYH
        · exact False.elim (hnot0Y b hbY hGab)
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbY, hGab⟩)))
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hbY, hGab⟩)))
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
            ((hclaim a haYH).2.2.1 (Finset.mem_filter.mpr ⟨hbY, hGab⟩)))
  let E_YH := G.edgeFinset.filter (fun e ↦ ∀ a ∈ e, a ∈ YH)
  have hE_YH_eq : E_YH = G.edgeFinset.filter (fun e ↦ ∀ a ∈ e, a ∈ U₁₂) :=
    edgeFinset_filter_YH_eq_U12 hv12 hv₁X hv₂X fun z hz ↦ (hclaim z hz).1
  have hU₀_disj_U₁₂ : Disjoint U₀ U₁₂ := Finset.disjoint_union_right.mpr
    ⟨Finset.disjoint_sdiff, Finset.disjoint_sdiff⟩
  have hU₁_disj_U₂ : Disjoint U₁ U₂ := Finset.disjoint_left.mpr fun z h1 h2 ↦
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mpr
      ⟨(Finset.mem_sdiff.mp h1).1, (Finset.mem_sdiff.mp h2).1⟩)
  have hYH_eq : U₀ ∪ U₁₂ = YH := by
    ext z; simp only [U₀, U₁₂, U₁, U₂, YH, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hN₁_eq : U₀ ∪ U₁ = N₁ := by
    ext z; simp only [U₀, U₁, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hN₂_eq : U₀ ∪ U₂ = N₂ := by
    ext z; simp only [U₀, U₂, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hU₁₂_sub : U₁₂ ⊆ YH := hYH_eq ▸ Finset.subset_union_right
  by_cases hx10 : x v₁ ≤ x v₀
  · let Edel := (N₁.image (fun z ↦ s(v₁, z)) ∪ N₂.image (fun z ↦ s(v₂, z))) ∪ E_YH
    let Eadd := YH.image (fun z ↦ s(u, z)) ∪ YH.image (fun z ↦ s(v₀, z))
    let G' := modifyEdges G Edel Eadd
    have hnd : ∀ e ∈ Eadd, ¬ e.IsDiag := fun e he ↦ by
      rcases Finset.mem_union.mp he with h1 | h2
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h1
        exact Sym2.mk_isDiag_iff.not.mpr fun h ↦ hu_not_YH (h ▸ hz)
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h2
        exact Sym2.mk_isDiag_iff.not.mpr fun h ↦ hv₀_not_YH (h ▸ hz)
    have hdel : Edel ⊆ G.edgeFinset := Finset.union_subset
      (Finset.union_subset
        (fun e he ↦ by obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp he
                       exact mem_edgeFinset.mpr (Finset.mem_filter.mp hz).2)
        (fun e he ↦ by obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp he
                       exact mem_edgeFinset.mpr (Finset.mem_filter.mp hz).2))
      (Finset.filter_subset _ _)
    have hdisj_add : Disjoint Eadd G.edgeFinset := Finset.disjoint_left.mpr fun e he hG ↦ by
      rcases Finset.mem_union.mp he with h1 | h2
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h1
        exact (Finset.mem_sdiff.mp (hYH_sub_Y hz)).2
          (Finset.mem_insert_of_mem ((G.mem_neighborFinset u z).mpr (mem_edgeFinset.mp hG)))
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h2
        exact hnot0Y z (hYH_sub_Y hz) (mem_edgeFinset.mp hG)
    have hG'_notDCC1 : ¬ HasDCC1 G' := by
      have hEadd_mem : ∀ {a b : V}, s(a, b) ∈ Eadd → (a = u ∨ a = v₀ ∨ b = u ∨ b = v₀) ∧
          a ∈ B ∧ b ∈ B ∧ (a ∈ YH ∨ b ∈ YH) := by
        intro a b h
        rcases Finset.mem_union.mp h with h1 | h2
        · obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp h1
          simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨Or.inl rfl, Finset.mem_insert_self _ _,
              Finset.mem_insert_of_mem (Finset.mem_union_right _ hz), Or.inr hz⟩
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)),
              Finset.mem_insert_of_mem (Finset.mem_union_right _ hz), Finset.mem_insert_self _ _,
              Or.inl hz⟩
        · obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp h2
          simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨Or.inr (Or.inl rfl),
              Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_insert_self _ _)),
              Finset.mem_insert_of_mem (Finset.mem_union_right _ hz), Or.inr hz⟩
          · exact ⟨Or.inr (Or.inr (Or.inr rfl)),
              Finset.mem_insert_of_mem (Finset.mem_union_right _ hz),
              Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_insert_self _ _)),
              Or.inl hz⟩
      have hEdel_touch : ∀ {a b : V}, s(a, b) ∈ Edel → a ∈ YH ∨ b ∈ YH := fun h ↦ by
        rcases Finset.mem_union.mp h with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp h1
            have hzYH : z ∈ YH := Finset.mem_union_left _ hz
            simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inr hzYH; exact Or.inl hzYH]
          · obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp h2
            have hzYH : z ∈ YH := Finset.mem_union_right _ hz
            simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inr hzYH; exact Or.inl hzYH]
        · exact Or.inl ((Finset.mem_filter.mp h3).2 _ (Sym2.mem_mk_left _ _))
      refine not_hasDCC1_of_split_bipartite_like hDCC1 (B := B) (u := u) (a₀ := v₀)
        (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_insert_self _ _)))
        huv₀.ne ?_ ?_ ?_
      · intro a b ha hb
        rw [modifyEdges_adj G hnd]
        have ha_notYH : a ∉ YH := fun h ↦ ha.elim (fun e ↦ hu_not_YH (e ▸ h))
          (fun hB ↦ hB (Finset.mem_insert_of_mem (Finset.mem_union_right _ h)))
        have hb_notYH : b ∉ YH := fun h ↦ hb.elim (fun e ↦ hu_not_YH (e ▸ h))
          (fun hB ↦ hB (Finset.mem_insert_of_mem (Finset.mem_union_right _ h)))
        have hndel : s(a, b) ∉ Edel := fun h ↦ (hEdel_touch h).elim ha_notYH hb_notYH
        have hnadd : s(a, b) ∉ Eadd := fun h ↦ (hEadd_mem h).2.2.2.elim ha_notYH hb_notYH
        simp [hndel, hnadd]
      · intro a b hadj haB hau
        rw [modifyEdges_adj G hnd] at hadj
        rcases hadj with ⟨hGab, _⟩ | hadd
        · exact hG_noCross hGab haB hau
        · exact (hEadd_mem hadd).2.2.1
      · intro a b haB hbB hadj
        rw [modifyEdges_adj G hnd] at hadj
        rcases hadj with ⟨hGab, hndel⟩ | hadd
        · by_contra hno; push Not at hno
          obtain ⟨hau, hav₀, hbu, hbv₀⟩ := hno
          have hrest : ∀ c ∈ B, c ≠ u → c ≠ v₀ → c = v₁ ∨ c = v₂ ∨ c ∈ YH :=
            fun c hc hcu hcv₀ ↦ by
            rcases Finset.mem_union.mp ((Finset.mem_insert.mp hc).resolve_left hcu) with h3 | hcYH
            · have h12' := (Finset.mem_insert.mp h3).resolve_left hcv₀
              rcases Finset.mem_insert.mp h12' with h1 | h2
              · exact Or.inl h1
              · exact Or.inr (Or.inl (Finset.mem_singleton.mp h2))
            · exact Or.inr (Or.inr hcYH)
          rcases hrest a haB hau hav₀ with rfl | rfl | haYH <;>
            rcases hrest b hbB hbu hbv₀ with rfl | rfl | hbYH
          · exact G.loopless.irrefl _ hGab
          · exact hnot12 hGab
          · exact hndel (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨b, Finset.mem_filter.mpr ⟨hYH_sub_Y hbYH, hGab⟩, rfl⟩)))
          · exact hnot12 hGab.symm
          · exact G.loopless.irrefl _ hGab
          · exact hndel (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨b, Finset.mem_filter.mpr ⟨hYH_sub_Y hbYH, hGab⟩, rfl⟩)))
          · exact hndel (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨a, Finset.mem_filter.mpr ⟨hYH_sub_Y haYH, hGab.symm⟩, Sym2.eq_swap⟩)))
          · exact hndel (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨a, Finset.mem_filter.mpr ⟨hYH_sub_Y haYH, hGab.symm⟩, Sym2.eq_swap⟩)))
          · exact hndel (Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨mem_edgeFinset.mpr hGab, fun c hc ↦
                (Sym2.mem_iff.mp hc).elim (· ▸ haYH) (· ▸ hbYH)⟩))
        · exact (hEadd_mem hadd).1
    have hEadd_disj : Disjoint (YH.image fun z ↦ s(u, z)) (YH.image fun z ↦ s(v₀, z)) :=
      disjoint_image_sym2_pair huv₀.ne hu_not_YH
    have hN12_disj : Disjoint (N₁.image fun z ↦ s(v₁, z)) (N₂.image fun z ↦ s(v₂, z)) :=
      disjoint_image_sym2_pair hv12
        (fun h ↦ hv₁_not_YH (Finset.mem_union_right _ h))
    have hEdel_disj : Disjoint (N₁.image (fun z ↦ s(v₁, z)) ∪ N₂.image (fun z ↦ s(v₂, z))) E_YH :=
      Finset.disjoint_union_left.mpr
        ⟨disjoint_image_sym2_induce hv₁_not_YH, disjoint_image_sym2_induce hv₂_not_YH⟩
    have hquad : x ⬝ᵥ ((G'.adjMatrix ℝ - G.adjMatrix ℝ) *ᵥ x) =
        2 * ((∑ z ∈ U₀, (x u + x v₀ - x v₁ - x v₂) * x z) +
          (∑ z ∈ U₁, (x v₀ - x v₁) * x z) + (∑ z ∈ U₂, (x v₀ - x v₂) * x z) +
          ((∑ z ∈ U₁₂, x u * x z) -
            ∑ e ∈ G.edgeFinset.filter (fun e ↦ ∀ a ∈ e, a ∈ U₁₂),
              Sym2.lift ⟨fun a b ↦ x a * x b, fun _ _ ↦ mul_comm _ _⟩ e)) := by
      have hv0_split : (∑ z ∈ U₁₂, x v₀ * x z) =
          (∑ z ∈ U₁, x v₀ * x z) + ∑ z ∈ U₂, x v₀ * x z :=
        Finset.sum_union hU₁_disj_U₂
      have hv1_split : (∑ z ∈ N₁, x v₁ * x z) =
          (∑ z ∈ U₀, x v₁ * x z) + ∑ z ∈ U₁, x v₁ * x z := by
        rw [← hN₁_eq]; exact Finset.sum_union Finset.disjoint_sdiff
      have hv2_split : (∑ z ∈ N₂, x v₂ * x z) =
          (∑ z ∈ U₀, x v₂ * x z) + ∑ z ∈ U₂, x v₂ * x z := by
        rw [← hN₂_eq]; exact Finset.sum_union Finset.disjoint_sdiff
      rw [modifyEdges_quad_sub G hnd hdel hdisj_add x, Finset.sum_union hEadd_disj,
        Finset.sum_union hEdel_disj, Finset.sum_union hN12_disj,
        sum_sym2_edge_image u YH hu_not_YH x, sum_sym2_edge_image v₀ YH hv₀_not_YH x,
        sum_sym2_edge_image v₁ N₁ (fun h ↦ hv₁_not_YH (Finset.mem_union_left _ h)) x,
        sum_sym2_edge_image v₂ N₂ (fun h ↦ hv₂_not_YH (Finset.mem_union_right _ h)) x,
        hE_YH_eq, ← hYH_eq, Finset.sum_union hU₀_disj_U₁₂, Finset.sum_union hU₀_disj_U₁₂,
        hv0_split, hv1_split, hv2_split]
      have h0 : (∑ z ∈ U₀, x u * x z) + (∑ z ∈ U₀, x v₀ * x z) - (∑ z ∈ U₀, x v₁ * x z) -
          (∑ z ∈ U₀, x v₂ * x z) = ∑ z ∈ U₀, (x u + x v₀ - x v₁ - x v₂) * x z := by
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have h1 : (∑ z ∈ U₁, x v₀ * x z) - (∑ z ∈ U₁, x v₁ * x z) =
          ∑ z ∈ U₁, (x v₀ - x v₁) * x z := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have h2 : (∑ z ∈ U₂, x v₀ * x z) - (∑ z ∈ U₂, x v₂ * x z) =
          ∑ z ∈ U₂, (x v₀ - x v₂) * x z := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith
    have hterm0 : 0 ≤ ∑ z ∈ U₀, (x u + x v₀ - x v₁ - x v₂) * x z :=
      Finset.sum_nonneg fun z _ ↦ mul_nonneg (by linarith [hx_max v₂]) (hx_pos z).le
    have hterm1 : 0 ≤ ∑ z ∈ U₁, (x v₀ - x v₁) * x z :=
      Finset.sum_nonneg fun z _ ↦ mul_nonneg (by linarith) (hx_pos z).le
    have hterm2 : 0 ≤ ∑ z ∈ U₂, (x v₀ - x v₂) * x z :=
      Finset.sum_nonneg fun z _ ↦ mul_nonneg (by linarith) (hx_pos z).le
    have hlt : G.adjSpectralRadius < G'.adjSpectralRadius := by
      by_cases hU₁₂_ne : U₁₂.Nonempty
      · have hterm3 := two_mul_sum_edgeFinset_induce_lt_sum_mul G hU₁₂_ne x u (hx_pos u)
          (fun z _ ↦ hx_pos z)
          (fun z hz ↦ weight_lt_max_of_degree_eq_two h5 hspec hx_pos hx_eig hx_max
            (hclaim z (hU₁₂_sub hz)).1)
          (fun z hz ↦ (degIn_mono G hU₁₂_sub z).trans (hclaim z (hU₁₂_sub hz)).2.1)
        exact SimpleGraph.adjSpectralRadius_lt_of_quad_sub_pos
          (fun h ↦ (hx_pos u).ne' (congrFun h u)) hx_eig (by linarith)
      · have hU₁₂_e : U₁₂ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU₁₂_ne
        have hU₀_ne : U₀.Nonempty := by
          have := hYH_ne; rw [← hYH_eq, hU₁₂_e, Finset.union_empty] at this; exact this
        obtain ⟨z₀, hz₀⟩ := hU₀_ne
        have hterm3 := sum_edgeFinset_induce_le_sum_mul G x u (hx_pos u)
          (fun z _ ↦ hx_pos z)
          (fun z hz ↦ weight_lt_max_of_degree_eq_two h5 hspec hx_pos hx_eig hx_max
            (hclaim z (hU₁₂_sub hz)).1)
          (fun z hz ↦ (degIn_mono G hU₁₂_sub z).trans (hclaim z (hU₁₂_sub hz)).2.1)
        have hno_add_v₂ : ∀ w, s(v₂, w) ∉ Eadd := fun w hadd ↦ by
          rcases Finset.mem_union.mp hadd with h1 | h2
          · obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp h1
            simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
            rcases heq with ⟨h, _⟩ | ⟨_, h⟩
            · exact huv₂.ne h
            · exact hv₂_not_YH (h ▸ hz)
          · obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp h2
            simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
            rcases heq with ⟨h, _⟩ | ⟨_, h⟩
            · exact hv02 h
            · exact hv₂_not_YH (h ▸ hz)
        have hrow : (G'.adjMatrix ℝ *ᵥ x) v₂ < (G.adjMatrix ℝ *ᵥ x) v₂ :=
          row_lt_of_neighbor_sub_strict hx_pos (v := v₂) (z := z₀)
            (fun w hw ↦ ((modifyEdges_adj G hnd).mp hw).elim And.left
              (fun h ↦ False.elim (hno_add_v₂ w h)))
            (Finset.mem_filter.mp (Finset.mem_inter.mp hz₀).2).2
            (by rw [modifyEdges_adj G hnd]; push Not
                exact ⟨fun _ ↦ Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_image.mpr ⟨z₀, (Finset.mem_inter.mp hz₀).2, rfl⟩)), hno_add_v₂ z₀⟩)
        exact adjSpectralRadius_lt_of_quad_sub_nonneg_of_row_lt hx_pos hx_eig (by linarith) hrow
    exact not_le_of_gt hlt (hmax G' inferInstance hG'_notDCC1)
  · push Not at hx10
    let Edel := ({s(v₀, v₂)} ∪ N₂.image (fun z ↦ s(v₂, z))) ∪ E_YH
    let Eadd := ({s(v₁, v₂)} ∪ YH.image (fun z ↦ s(u, z))) ∪ U₂.image (fun z ↦ s(v₁, z))
    let G' := modifyEdges G Edel Eadd
    have hnd : ∀ e ∈ Eadd, ¬ e.IsDiag := fun e he ↦ by
      rcases Finset.mem_union.mp he with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · rw [Finset.mem_singleton.mp h1]; exact Sym2.mk_isDiag_iff.not.mpr hv12
        · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h2
          exact Sym2.mk_isDiag_iff.not.mpr fun h ↦ hu_not_YH (h ▸ hz)
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h3
        have hzYH : z ∈ YH := Finset.mem_union_right _ (Finset.mem_sdiff.mp hz).1
        exact Sym2.mk_isDiag_iff.not.mpr fun h ↦ hv₁_not_YH (h ▸ hzYH)
    have hdel : Edel ⊆ G.edgeFinset := Finset.union_subset
      (Finset.union_subset
        (Finset.singleton_subset_iff.mpr (mem_edgeFinset.mpr h02))
        (fun e he ↦ by obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp he
                       exact mem_edgeFinset.mpr (Finset.mem_filter.mp hz).2))
      (Finset.filter_subset _ _)
    have hdisj_add : Disjoint Eadd G.edgeFinset := Finset.disjoint_left.mpr fun e he hG ↦ by
      rcases Finset.mem_union.mp he with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · rw [Finset.mem_singleton.mp h1] at hG; exact hnot12 (mem_edgeFinset.mp hG)
        · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h2
          exact (Finset.mem_sdiff.mp (hYH_sub_Y hz)).2
            (Finset.mem_insert_of_mem ((G.mem_neighborFinset u z).mpr (mem_edgeFinset.mp hG)))
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h3
        obtain ⟨hz2, hz0⟩ := Finset.mem_sdiff.mp hz
        exact hz0 (Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz2).1, mem_edgeFinset.mp hG⟩, hz2⟩)
    have hG'_notDCC1 : ¬ HasDCC1 G' := by
      have hEadd_mem : ∀ {a b : V}, s(a, b) ∈ Eadd → (a = u ∨ a = v₁ ∨ b = u ∨ b = v₁) ∧
          a ∈ B ∧ b ∈ B ∧ ((a ∈ B ∧ a ≠ u) ∨ (b ∈ B ∧ b ≠ u)) := by
        intro a b h
        rcases Finset.mem_union.mp h with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · have heq := Finset.mem_singleton.mp h1
            simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
            have hv₁B : v₁ ∈ B := Finset.mem_insert_of_mem (Finset.mem_union_left _
              (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
            have hv₂B : v₂ ∈ B := Finset.mem_insert_of_mem (Finset.mem_union_left _
              (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨Or.inr (Or.inl rfl), hv₁B, hv₂B, Or.inl ⟨hv₁B, huv₁.ne.symm⟩⟩
            · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hv₂B, hv₁B, Or.inl ⟨hv₂B, huv₂.ne.symm⟩⟩
          · obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp h2
            simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨Or.inl rfl, Finset.mem_insert_self _ _,
                Finset.mem_insert_of_mem (Finset.mem_union_right _ hz),
                Or.inr ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ hz),
                  fun h ↦ hu_not_YH (h ▸ hz)⟩⟩
            · exact ⟨Or.inr (Or.inr (Or.inl rfl)),
                Finset.mem_insert_of_mem (Finset.mem_union_right _ hz),
                Finset.mem_insert_self _ _,
                Or.inl ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ hz),
                  fun h ↦ hu_not_YH (h ▸ hz)⟩⟩
        · obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp h3
          have hzYH : z ∈ YH := Finset.mem_union_right _ (Finset.mem_sdiff.mp hz).1
          simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨Or.inr (Or.inl rfl),
              Finset.mem_insert_of_mem (Finset.mem_union_left _
                (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))),
              Finset.mem_insert_of_mem (Finset.mem_union_right _ hzYH),
              Or.inr ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ hzYH),
                fun h ↦ hu_not_YH (h ▸ hzYH)⟩⟩
          · exact ⟨Or.inr (Or.inr (Or.inr rfl)),
              Finset.mem_insert_of_mem (Finset.mem_union_right _ hzYH),
              Finset.mem_insert_of_mem (Finset.mem_union_left _
                (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))),
              Or.inl ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ hzYH),
                fun h ↦ hu_not_YH (h ▸ hzYH)⟩⟩
      have hEdel_touch : ∀ {a b : V}, s(a, b) ∈ Edel →
          (a ∈ B ∧ a ≠ u) ∨ (b ∈ B ∧ b ≠ u) := fun h ↦ by
        rcases Finset.mem_union.mp h with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · have heq := Finset.mem_singleton.mp h1
            simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _
                (Finset.mem_insert_self _ _)), huv₀.ne.symm⟩
            · exact Or.inr ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _
                (Finset.mem_insert_self _ _)), huv₀.ne.symm⟩
          · obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp h2
            have hzYH : z ∈ YH := Finset.mem_union_right _ hz
            simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ hzYH),
                fun h ↦ hu_not_YH (h ▸ hzYH)⟩
            · exact Or.inl ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ hzYH),
                fun h ↦ hu_not_YH (h ▸ hzYH)⟩
        · have haYH := (Finset.mem_filter.mp h3).2 _ (Sym2.mem_mk_left _ _)
          exact Or.inl ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ haYH),
            fun h ↦ hu_not_YH (h ▸ haYH)⟩
      refine not_hasDCC1_of_split_bipartite_like hDCC1 (B := B) (u := u) (a₀ := v₁)
        (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
        huv₁.ne ?_ ?_ ?_
      · intro a b ha hb
        rw [modifyEdges_adj G hnd]
        have ha_no : ¬ (a ∈ B ∧ a ≠ u) := fun ⟨hB, hu⟩ ↦ ha.elim hu (· hB)
        have hb_no : ¬ (b ∈ B ∧ b ≠ u) := fun ⟨hB, hu⟩ ↦ hb.elim hu (· hB)
        have hndel : s(a, b) ∉ Edel := fun h ↦ (hEdel_touch h).elim ha_no hb_no
        have hnadd : s(a, b) ∉ Eadd := fun h ↦ (hEadd_mem h).2.2.2.elim ha_no hb_no
        simp [hndel, hnadd]
      · intro a b hadj haB hau
        rw [modifyEdges_adj G hnd] at hadj
        rcases hadj with ⟨hGab, _⟩ | hadd
        · exact hG_noCross hGab haB hau
        · exact (hEadd_mem hadd).2.2.1
      · intro a b haB hbB hadj
        rw [modifyEdges_adj G hnd] at hadj
        rcases hadj with ⟨hGab, hndel⟩ | hadd
        · by_contra hno; push Not at hno
          obtain ⟨hau, hav₁, hbu, hbv₁⟩ := hno
          have hrest : ∀ c ∈ B, c ≠ u → c ≠ v₁ → c = v₀ ∨ c = v₂ ∨ c ∈ YH :=
            fun c hc hcu hcv₁ ↦ by
            rcases Finset.mem_union.mp ((Finset.mem_insert.mp hc).resolve_left hcu) with h3 | hcYH
            · rcases Finset.mem_insert.mp h3 with h0 | h12'
              · exact Or.inl h0
              · exact Or.inr (Or.inl (Finset.mem_singleton.mp
                  ((Finset.mem_insert.mp h12').resolve_left hcv₁)))
            · exact Or.inr (Or.inr hcYH)
          rcases hrest a haB hau hav₁ with rfl | rfl | haYH <;>
            rcases hrest b hbB hbu hbv₁ with rfl | rfl | hbYH
          · exact G.loopless.irrefl _ hGab
          · exact hndel (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_singleton_self _)))
          · exact hnot0Y b (hYH_sub_Y hbYH) hGab
          · exact hndel (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_singleton.mpr Sym2.eq_swap)))
          · exact G.loopless.irrefl _ hGab
          · exact hndel (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨b, Finset.mem_filter.mpr ⟨hYH_sub_Y hbYH, hGab⟩, rfl⟩)))
          · exact hnot0Y a (hYH_sub_Y haYH) hGab.symm
          · exact hndel (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨a, Finset.mem_filter.mpr ⟨hYH_sub_Y haYH, hGab.symm⟩, Sym2.eq_swap⟩)))
          · exact hndel (Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨mem_edgeFinset.mpr hGab, fun c hc ↦
                (Sym2.mem_iff.mp hc).elim (· ▸ haYH) (· ▸ hbYH)⟩))
        · exact (hEadd_mem hadd).1
    have hdisj_add1 : Disjoint ({s(v₁, v₂)} : Finset (Sym2 V)) (YH.image fun z ↦ s(u, z)) :=
      Finset.disjoint_singleton_left.mpr fun h ↦ by
        obtain ⟨z, _, heq⟩ := Finset.mem_image.mp h
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact huv₁.ne h1
        · exact huv₂.ne h1
    have hdisj_add2 : Disjoint ({s(v₁, v₂)} ∪ YH.image fun z ↦ s(u, z))
        (U₂.image fun z ↦ s(v₁, z)) :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_singleton_left.mpr fun h ↦ by
          obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp h
          have hzYH : z ∈ YH := Finset.mem_union_right _ (Finset.mem_sdiff.mp hz).1
          simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact hv₂_not_YH (h2 ▸ hzYH)
          · exact hv₁_not_YH (h2 ▸ hzYH),
         disjoint_image_sym2_pair huv₁.ne
           (fun h ↦ hu_not_YH (Finset.mem_union_right _ (Finset.mem_sdiff.mp h).1))⟩
    have hdisj_del1 : Disjoint ({s(v₀, v₂)} : Finset (Sym2 V)) (N₂.image fun z ↦ s(v₂, z)) :=
      Finset.disjoint_singleton_left.mpr fun h ↦ by
        obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp h
        have hzYH : z ∈ YH := Finset.mem_union_right _ hz
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨h1, _⟩ | ⟨_, h1⟩
        · exact hv02 h1.symm
        · exact hv₀_not_YH (h1 ▸ hzYH)
    have hdisj_del2 : Disjoint ({s(v₀, v₂)} ∪ N₂.image fun z ↦ s(v₂, z)) E_YH :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_singleton_left.mpr fun h ↦
          hv₀_not_YH ((Finset.mem_filter.mp h).2 v₀ (Sym2.mem_mk_left v₀ v₂)),
         disjoint_image_sym2_induce hv₂_not_YH⟩
    have hquad : x ⬝ᵥ ((G'.adjMatrix ℝ - G.adjMatrix ℝ) *ᵥ x) =
        2 * ((x v₁ - x v₀) * x v₂ + (∑ z ∈ U₀, (x u - x v₂) * x z) +
          (∑ z ∈ U₂, (x v₁ - x v₂) * x z) +
          ((∑ z ∈ U₁₂, x u * x z) -
            ∑ e ∈ G.edgeFinset.filter (fun e ↦ ∀ a ∈ e, a ∈ U₁₂),
              Sym2.lift ⟨fun a b ↦ x a * x b, fun _ _ ↦ mul_comm _ _⟩ e)) := by
      rw [modifyEdges_quad_sub G hnd hdel hdisj_add x, Finset.sum_union hdisj_add2,
        Finset.sum_union hdisj_add1, Finset.sum_singleton, Sym2.lift_mk,
        Finset.sum_union hdisj_del2, Finset.sum_union hdisj_del1, Finset.sum_singleton,
        Sym2.lift_mk, sum_sym2_edge_image u YH hu_not_YH x,
        sum_sym2_edge_image v₁ U₂
          (fun h ↦ hv₁_not_YH (Finset.mem_union_right _ (Finset.mem_sdiff.mp h).1)) x,
        sum_sym2_edge_image v₂ N₂ (fun h ↦ hv₂_not_YH (Finset.mem_union_right _ h)) x,
        hE_YH_eq, ← hYH_eq, Finset.sum_union hU₀_disj_U₁₂, ← hN₂_eq,
        Finset.sum_union Finset.disjoint_sdiff]
      have h0 : (∑ z ∈ U₀, x u * x z) - (∑ z ∈ U₀, x v₂ * x z) =
          ∑ z ∈ U₀, (x u - x v₂) * x z := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have h2 : (∑ z ∈ U₂, x v₁ * x z) - (∑ z ∈ U₂, x v₂ * x z) =
          ∑ z ∈ U₂, (x v₁ - x v₂) * x z := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith
    have hpos1 : 0 < (x v₁ - x v₀) * x v₂ := mul_pos (sub_pos.mpr hx10) (hx_pos v₂)
    have hterm0 : 0 ≤ ∑ z ∈ U₀, (x u - x v₂) * x z :=
      Finset.sum_nonneg fun z _ ↦ mul_nonneg (sub_nonneg.mpr (hx_max v₂)) (hx_pos z).le
    have hterm2 : 0 ≤ ∑ z ∈ U₂, (x v₁ - x v₂) * x z :=
      Finset.sum_nonneg fun z _ ↦ mul_nonneg (sub_nonneg.mpr hx21) (hx_pos z).le
    have hterm3 := sum_edgeFinset_induce_le_sum_mul G x u (hx_pos u) (fun z _ ↦ hx_pos z)
      (fun z hz ↦ weight_lt_max_of_degree_eq_two h5 hspec hx_pos hx_eig hx_max
        (hclaim z (hU₁₂_sub hz)).1)
      (fun z hz ↦ (degIn_mono G hU₁₂_sub z).trans (hclaim z (hU₁₂_sub hz)).2.1)
    have hlt := SimpleGraph.adjSpectralRadius_lt_of_quad_sub_pos
      (fun h ↦ (hx_pos u).ne' (congrFun h u)) hx_eig (by linarith)
    exact not_le_of_gt hlt (hmax G' inferInstance hG'_notDCC1)

private lemma partY_eq_empty_of_partX0_empty {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h5 : 5 ≤ Fintype.card V)
    (hDCC1 : ¬ HasDCC1 G) (hconn : G.Connected)
    (hmax : ∀ (H : SimpleGraph V) (dH : DecidableRel H.Adj),
      ¬ HasDCC1 H → @SimpleGraph.adjSpectralRadius V _ H dH ≤ G.adjSpectralRadius)
    (hspec : dcc1SpectralBound (Fintype.card V) ≤ G.adjSpectralRadius) {x : V → ℝ} {u : V}
    (hx_pos : ∀ i, 0 < x i) (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hx_max : ∀ v, x v ≤ x u) (hcut : ∀ v ≠ u, ¬ IsCutVertex G v)
    (hX0 : partX0 G (G.neighborFinset u) = ∅) :
    Finset.univ \ insert u (G.neighborFinset u) = ∅ := by
  set X := G.neighborFinset u
  set Y := Finset.univ \ insert u X
  have hP4 := isP4FreeOn_neighborFinset_of_not_hasDCC1 hDCC1 u
  obtain ⟨hY2p, hY0p, _, _, _, _⟩ :=
    part_ineq_of_partX0_empty h5 hDCC1 hconn hspec hx_eig (hx_pos u) hx_max hcut hX0
  have hS_empty : partY1 G X Y ∪ partY2 G X Y = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro w hw
    have hex : ∃ v₁, (v₁ ∈ partX1 G X ∨ v₁ ∈ partX2PendantTwo G X) ∧ G.Adj v₁ w ∧ w ∈ Y := by
      rcases Finset.mem_union.mp hw with h1 | h2
      · obtain ⟨hwY, v₁, hv₁, hvw⟩ := mem_partY1_iff.mp h1
        exact ⟨v₁, Or.inl hv₁, hvw, hwY⟩
      · obtain ⟨hwY, v₁, hv₁, hvw⟩ := mem_partY2_iff.mp h2
        exact ⟨v₁, Or.inr hv₁, hvw, hwY⟩
    obtain ⟨v₁, hv₁, hv₁w, hwY⟩ := hex
    rcases exists_component_of_mem_partX1_or_partX2PendantTwo hP4 hv₁ with
      ⟨hv₁1, v₂, hv₂1, hv12, h12, _⟩ |
      ⟨hv₁P, v₀, hv₀C, v₂, hv₂P, hv12, hv01, hv02, h01, h02, hfv₀, _⟩
    · rcases le_total (x v₂) (x v₁) with hle | hle
      · exact false_of_K2_pairY_nonempty h5 hDCC1 hconn hmax hspec hx_pos hx_eig hx_max hcut hX0
          hv₁1 hv₂1 hv12 h12 hle
          ⟨w, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwY, hv₁w⟩)⟩
      · exact false_of_K2_pairY_nonempty h5 hDCC1 hconn hmax hspec hx_pos hx_eig hx_max hcut hX0
          hv₂1 hv₁1 hv12.symm h12.symm hle
          ⟨w, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwY, hv₁w⟩)⟩
    · rcases le_total (x v₂) (x v₁) with hle | hle
      · exact false_of_K12_pairY_nonempty h5 hDCC1 hconn hmax hspec hx_pos hx_eig hx_max hcut hX0
          hv₀C hv₁P hv₂P hv12 hv01 hv02 h01 h02 hfv₀ hle
          ⟨w, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwY, hv₁w⟩)⟩
      · exact false_of_K12_pairY_nonempty h5 hDCC1 hconn hmax hspec hx_pos hx_eig hx_max hcut hX0
          hv₀C hv₂P hv₁P hv12.symm hv02 hv01 h02 h01 (by rw [hfv₀, Finset.pair_comm]) hle
          ⟨w, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwY, hv₁w⟩)⟩
  have hY1_e : partY1 G X Y = ∅ := (Finset.union_eq_empty.mp hS_empty).1
  have hY2_e : partY2 G X Y = ∅ := (Finset.union_eq_empty.mp hS_empty).2
  have hY_no_X : ∀ w ∈ Y, ∀ v ∈ X, ¬ G.Adj v w := fun w hw v hvX hvw ↦ by
    have hvmem := partX_union_eq G X ▸ hvX
    simp only [Finset.mem_union] at hvmem
    rcases hvmem with ((hv0 | hv1) | hv2) | hv3
    · exact (hX0 ▸ Finset.notMem_empty v) hv0
    · exact (hY1_e ▸ Finset.notMem_empty w) (mem_partY1_iff.mpr ⟨hw, v, hv1, hvw⟩)
    · by_cases hvC : v ∈ partX2Center G X
      · exact (hY2p ▸ Finset.notMem_empty w) (mem_partY2Prime_iff.mpr ⟨hw, v, hvC, hvw⟩)
      · by_cases hvP2 : v ∈ partX2PendantTwo G X
        · exact (hY2_e ▸ Finset.notMem_empty w) (mem_partY2_iff.mpr ⟨hw, v, hvP2, hvw⟩)
        · exact degIn_eq_zero_iff.mp (degIn_partY_eq_zero_of_mem_partX2_sdiff hDCC1 hconn hcut
            (Finset.mem_sdiff.mpr ⟨hv2, Finset.mem_union.not.mpr (not_or.mpr ⟨hvC, hvP2⟩)⟩))
            w hw hvw
    · exact degIn_eq_zero_iff.mp (degIn_partY_eq_zero_of_mem_partX3 hDCC1 hconn hcut hv3) w hw hvw
  have hY_closed : ∀ {a b : V}, a ∈ Y → G.Adj a b → b ∈ Y := fun {a b} ha hab ↦ by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, fun hb ↦ ?_⟩
    rcases Finset.mem_insert.mp hb with hbu | hbX
    · rw [hbu] at hab
      exact (Finset.mem_sdiff.mp ha).2
        (Finset.mem_insert_of_mem ((G.mem_neighborFinset u a).mpr hab.symm))
    · exact hY_no_X a ha b hbX hab.symm
  rw [Finset.eq_empty_iff_forall_notMem]
  intro w hw
  obtain ⟨p⟩ := hconn w u
  suffices ∀ {a b : V}, a ∈ Y → G.Walk a b → b ∈ Y from
    (Finset.mem_sdiff.mp (this hw p)).2 (Finset.mem_insert_self u X)
  intro a b ha q
  induction q with
  | nil => exact ha
  | @cons c d _ hcd _ ih => exact ih (hY_closed ha hcd)

end EliminateY

/-! ### 3. Merging Components of `G[X₁ ∪ X₂]` When `Y = ∅` -/

section MergeComponents

private lemma not_adj_of_compX_ne_center {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X : Finset V} (hP4 : IsP4FreeOn G X) {v a b : V}
    (hv : v ∈ partX1 G X ∨ v ∈ partX2Center G X) (ha : a ∈ compX G X v) (hb : b ∈ compX G X v)
    (hav : a ≠ v) (hbv : b ≠ v) : ¬ G.Adj a b := fun hab ↦ by
  rcases hv with hv1 | hvC
  · obtain ⟨w, ⟨hwX, hvw⟩, _⟩ := existsUnique_adj_of_mem_partX1 hv1
    have hc := compX_eq_pair_of_mem_partX1 hv1 hwX hvw
    have ha_eq : a = w :=
      Finset.mem_singleton.mp ((Finset.mem_insert.mp (hc ▸ ha)).resolve_left hav)
    have hb_eq : b = w :=
      Finset.mem_singleton.mp ((Finset.mem_insert.mp (hc ▸ hb)).resolve_left hbv)
    rw [ha_eq, hb_eq] at hab
    exact G.loopless.irrefl w hab
  · have hc := compX_eq_insert_of_mem_partX2Center hP4 hvC
    have ha' := (Finset.mem_insert.mp (hc ▸ ha)).resolve_left hav
    have hb' := (Finset.mem_insert.mp (hc ▸ hb)).resolve_left hbv
    obtain ⟨haX, hva⟩ := Finset.mem_filter.mp ha'
    obtain ⟨hbX, _⟩ := Finset.mem_filter.mp hb'
    have hasd := mem_sdiff_partX2Center_of_mem_partX2Center_adj hP4 hvC haX hva
    obtain ⟨hd1, _⟩ := degIn_eq_one_and_existsUnique_center_of_mem_partX2_sdiff hP4 hasd
    have hvX := (mem_partX2_iff.mp (mem_partX2Center_iff.mp hvC).1).1
    have hle1 : (X.filter (G.Adj a)).card ≤ 1 := (degIn_apply G X a ▸ hd1).le
    exact hbv (Finset.card_le_one.mp hle1 b (Finset.mem_filter.mpr ⟨hbX, hab⟩) v
      (Finset.mem_filter.mpr ⟨hvX, hva.symm⟩))

private lemma false_of_two_comp_X1_X2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hDCC1 : ¬ HasDCC1 G)
    (hmax : ∀ (H : SimpleGraph V) (dH : DecidableRel H.Adj),
      ¬ HasDCC1 H → @SimpleGraph.adjSpectralRadius V _ H dH ≤ G.adjSpectralRadius)
    {x : V → ℝ} {u v₁ v₂ : V} (hx_pos : ∀ i, 0 < x i)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hY : Finset.univ \ insert u (G.neighborFinset u) = ∅)
    (hv₁ : v₁ ∈ partX1 G (G.neighborFinset u) ∨ v₁ ∈ partX2Center G (G.neighborFinset u))
    (hv₂ : v₂ ∈ partX1 G (G.neighborFinset u) ∨ v₂ ∈ partX2Center G (G.neighborFinset u))
    (hdiff : v₂ ∉ compX G (G.neighborFinset u) v₁) (hx21 : x v₂ ≤ x v₁) : False := by
  classical
  set X := G.neighborFinset u
  have hP4 := isP4FreeOn_neighborFinset_of_not_hasDCC1 hDCC1 u
  have hv₁X : v₁ ∈ X := hv₁.elim (fun h ↦ (mem_partX1_iff.mp h).1)
    (fun h ↦ (mem_partX2_iff.mp (mem_partX2Center_iff.mp h).1).1)
  have hv₂X : v₂ ∈ X := hv₂.elim (fun h ↦ (mem_partX1_iff.mp h).1)
    (fun h ↦ (mem_partX2_iff.mp (mem_partX2Center_iff.mp h).1).1)
  have huv₁ : G.Adj u v₁ := (G.mem_neighborFinset u v₁).mp hv₁X
  have huv₂ : G.Adj u v₂ := (G.mem_neighborFinset u v₂).mp hv₂X
  have hcomp_disj : Disjoint (compX G X v₁) (compX G X v₂) :=
    Finset.disjoint_left.mpr fun z h1 h2 ↦ by
      obtain ⟨_, _, _, hr1⟩ := mem_compX_iff.mp h1
      obtain ⟨_, _, _, hr2⟩ := mem_compX_iff.mp h2
      exact hdiff (mem_compX_iff.mpr ⟨hv₂X, hv₁X, hv₂X, hr1.trans hr2.symm⟩)
  let N : Finset V := X.filter (G.Adj v₂)
  have hN_ne : N.Nonempty := by
    have hpos : 0 < degIn G X v₂ := hv₂.elim
      (fun h ↦ by have := (mem_partX1_iff.mp h).2.1; omega)
      (fun h ↦ by have := (mem_partX2Center_iff.mp h).2; omega)
    rw [degIn_apply] at hpos; exact Finset.card_pos.mp hpos
  have hN_sub_c2 : N ⊆ compX G X v₂ := fun z hz ↦
    mem_compX_of_adj (mem_compX_self hv₂X) (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz).2
  have hN_sub : N ⊆ G.neighborFinset v₂ \ insert v₁ (G.neighborFinset v₁) := fun z hz ↦ by
    obtain ⟨hzX, hv₂z⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset v₂ z).mpr hv₂z, fun h ↦ ?_⟩
    have hz_c2 : z ∈ compX G X v₂ := hN_sub_c2 hz
    rcases Finset.mem_insert.mp h with rfl | h1z
    · exact Finset.disjoint_left.mp hcomp_disj (mem_compX_self hv₁X) hz_c2
    · exact Finset.disjoint_left.mp hcomp_disj
        (mem_compX_of_adj (mem_compX_self hv₁X) hzX ((G.mem_neighborFinset v₁ z).mp h1z)) hz_c2
  let G' := G.rotateEdges v₁ v₂ (N : Set V)
  have hlt : G.adjSpectralRadius < G'.adjSpectralRadius :=
    adjSpectralRadius_lt_rotateEdges_finset hx_pos hx_eig hN_sub hN_ne hx21
  have hN_prop : ∀ z ∈ N, G.Adj v₂ z ∧ z ≠ v₁ ∧ ¬ G.Adj v₁ z := fun z hz ↦ by
    have hm := hN_sub hz
    rw [Finset.mem_sdiff, G.mem_neighborFinset, Finset.mem_insert, G.mem_neighborFinset,
      not_or] at hm
    exact ⟨hm.1, hm.2.1, hm.2.2⟩
  have hG'_notDCC1 : ¬ HasDCC1 G' := by
    let B : Finset V := insert u (compX G X v₁ ∪ compX G X v₂)
    have hV_eq : ∀ z : V, z = u ∨ z ∈ X := fun z ↦ by
      by_contra h; push Not at h
      exact (hY ▸ Finset.notMem_empty z)
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, by simp [h.1, h.2]⟩)
    have hu_not_c12 : u ∉ compX G X v₁ ∪ compX G X v₂ := fun h ↦
      G.notMem_neighborFinset_self u ((Finset.mem_union.mp h).elim
        (fun h1 ↦ (mem_compX_iff.mp h1).1) (fun h2 ↦ (mem_compX_iff.mp h2).1))
    refine not_hasDCC1_of_split_bipartite_like hDCC1 (B := B) (u := u) (a₀ := v₁)
      (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_union_left _ (mem_compX_self hv₁X)))
      huv₁.ne ?_ ?_ ?_
    · intro a b ha hb
      rw [SimpleGraph.rotateEdges_adj]
      have ha_ne1 : a ≠ v₁ := fun h ↦ ha.elim (h ▸ huv₁.ne.symm)
        (· (h ▸ Finset.mem_insert_of_mem (Finset.mem_union_left _ (mem_compX_self hv₁X))))
      have hb_ne1 : b ≠ v₁ := fun h ↦ hb.elim (h ▸ huv₁.ne.symm)
        (· (h ▸ Finset.mem_insert_of_mem (Finset.mem_union_left _ (mem_compX_self hv₁X))))
      have ha_ne2 : a ≠ v₂ := fun h ↦ ha.elim (h ▸ huv₂.ne.symm)
        (· (h ▸ Finset.mem_insert_of_mem (Finset.mem_union_right _ (mem_compX_self hv₂X))))
      have hb_ne2 : b ≠ v₂ := fun h ↦ hb.elim (h ▸ huv₂.ne.symm)
        (· (h ▸ Finset.mem_insert_of_mem (Finset.mem_union_right _ (mem_compX_self hv₂X))))
      simp [ha_ne1, hb_ne1, ha_ne2, hb_ne2]
    · intro a b hadj haB hau
      rw [SimpleGraph.rotateEdges_adj] at hadj
      rcases hadj with ⟨hGab, _⟩ | ⟨rfl, hbN, _⟩ | ⟨rfl, _, _⟩
      · rcases hV_eq b with rfl | hbX
        · exact Finset.mem_insert_self _ _
        · have ha12 := (Finset.mem_insert.mp haB).resolve_left hau
          exact Finset.mem_insert_of_mem ((Finset.mem_union.mp ha12).elim
            (fun h1 ↦ Finset.mem_union_left _ (mem_compX_of_adj h1 hbX hGab))
            (fun h2 ↦ Finset.mem_union_right _ (mem_compX_of_adj h2 hbX hGab)))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (hN_sub_c2 hbN))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (mem_compX_self hv₁X))
    · intro a b haB hbB hadj
      rw [SimpleGraph.rotateEdges_adj] at hadj
      by_contra hno; push Not at hno
      obtain ⟨hau, hav₁, hbu, hbv₁⟩ := hno
      have ha12 := (Finset.mem_insert.mp haB).resolve_left hau
      have hb12 := (Finset.mem_insert.mp hbB).resolve_left hbu
      rcases hadj with ⟨hGab, hndel⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · rcases Finset.mem_union.mp ha12 with ha1 | ha2
        · have hb1 : b ∈ compX G X v₁ :=
            mem_compX_of_adj ha1 ((Finset.mem_union.mp hb12).elim
              (fun h ↦ (mem_compX_iff.mp h).1) (fun h ↦ (mem_compX_iff.mp h).1)) hGab
          exact not_adj_of_compX_ne_center hP4 hv₁ ha1 hb1 hav₁ hbv₁ hGab
        · have hb2 : b ∈ compX G X v₂ :=
            mem_compX_of_adj ha2 ((Finset.mem_union.mp hb12).elim
              (fun h ↦ (mem_compX_iff.mp h).1) (fun h ↦ (mem_compX_iff.mp h).1)) hGab
          by_cases hav₂ : a = v₂
          · subst hav₂
            have hbN : b ∈ N := Finset.mem_filter.mpr ⟨(mem_compX_iff.mp hb2).1, hGab⟩
            obtain ⟨h2b, hb1, hn1b⟩ := hN_prop b hbN
            exact hndel (Or.inl ⟨rfl, hbN, h2b, hb1, hn1b⟩)
          · by_cases hbv₂ : b = v₂
            · subst hbv₂
              have haN : a ∈ N := Finset.mem_filter.mpr ⟨(mem_compX_iff.mp ha2).1, hGab.symm⟩
              obtain ⟨h2a, ha1, hn1a⟩ := hN_prop a haN
              exact hndel (Or.inr ⟨rfl, haN, h2a, ha1, hn1a⟩)
            · exact not_adj_of_compX_ne_center hP4 hv₂ ha2 hb2 hav₂ hbv₂ hGab
      · exact hav₁ h1
      · exact hbv₁ h1
  exact not_le_of_gt hlt (hmax G' inferInstance hG'_notDCC1)

end MergeComponents

/-! ### 4. Main Case 3.1 Theorem (`partX0 G X = ∅`) -/

section Case31Main

private lemma adjSpectralRadius_graphK3_le_dcc1SpectralBound {n : ℕ} (hn : 6 ≤ n) :
    (graphK3 n).adjSpectralRadius ≤ dcc1SpectralBound n := by
  by_cases h9 : n ≤ 9
  · rw [dcc1SpectralBound_of_six_le_le_nine hn h9, ← dccSpectralBound_def,
      ← adjSpectralRadius_graphK11 (by omega)]
    exact not_lt.mp ((adjSpectralRadius_graphK11_lt_graphK3_iff (by omega)).not.mpr (by omega))
  · rw [dcc1SpectralBound_of_ten_le (by omega), adjSpectralRadius_graphK3_of_three_le (by omega)]

private lemma adjSpectralRadius_graphK11_le_dcc1SpectralBound {n : ℕ} (hn : 6 ≤ n) :
    (graphK11 n).adjSpectralRadius ≤ dcc1SpectralBound n := by
  by_cases h9 : n ≤ 9
  · rw [dcc1SpectralBound_of_six_le_le_nine hn h9, ← dccSpectralBound_def,
      ← adjSpectralRadius_graphK11 (by omega)]
  · rw [dcc1SpectralBound_of_ten_le (by omega),
      ← adjSpectralRadius_graphK3_of_three_le (by omega)]
    exact ((adjSpectralRadius_graphK11_lt_graphK3_iff (by omega)).mpr (by omega)).le

/-- **Section 4, Case 3.1**: when `partX0 G (G.neighborFinset u) = ∅` in a
`DCC₁`-free spectral-radius maximizer on `5 ≤ |V|` vertices, `6 ≤ |V| ≤ 9` and
`G ≃g graphK11 (Fintype.card V)`. -/
theorem case31_partX0_empty {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h5 : 5 ≤ Fintype.card V)
    (hDCC1 : ¬ HasDCC1 G) (hconn : G.Connected)
    (hmax : ∀ (H : SimpleGraph V) (dH : DecidableRel H.Adj),
      ¬ HasDCC1 H → @SimpleGraph.adjSpectralRadius V _ H dH ≤ G.adjSpectralRadius)
    (hspec : dcc1SpectralBound (Fintype.card V) ≤ G.adjSpectralRadius) {x : V → ℝ} {u : V}
    (hx_pos : ∀ i, 0 < x i) (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hx_max : ∀ v, x v ≤ x u) (hcut : ∀ v ≠ u, ¬ IsCutVertex G v)
    (hX0 : partX0 G (G.neighborFinset u) = ∅) :
    6 ≤ Fintype.card V ∧ Fintype.card V ≤ 9 ∧ Nonempty (G ≃g graphK11 (Fintype.card V)) := by
  classical
  set X := G.neighborFinset u
  set Y := Finset.univ \ insert u X
  have hP4 := isP4FreeOn_neighborFinset_of_not_hasDCC1 hDCC1 u
  have hY : Y = ∅ := partY_eq_empty_of_partX0_empty h5 hDCC1 hconn hmax hspec hx_pos hx_eig
    hx_max hcut hX0
  have hno_two : ∀ v₁ v₂, (v₁ ∈ partX1 G X ∨ v₁ ∈ partX2Center G X) →
      (v₂ ∈ partX1 G X ∨ v₂ ∈ partX2Center G X) → v₂ ∈ compX G X v₁ := fun v₁ v₂ h1 h2 ↦ by
    by_contra hdiff
    rcases le_total (x v₂) (x v₁) with hle | hle
    · exact false_of_two_comp_X1_X2 hDCC1 hmax hx_pos hx_eig hY h1 h2 hdiff hle
    · have hdiff' : v₁ ∉ compX G X v₂ := fun hm ↦ by
        obtain ⟨hv₁X, _, _, hr⟩ := mem_compX_iff.mp hm
        have hv₂X : v₂ ∈ X := h2.elim (fun h ↦ (mem_partX1_iff.mp h).1)
          (fun h ↦ (mem_partX2_iff.mp (mem_partX2Center_iff.mp h).1).1)
        exact hdiff (mem_compX_iff.mpr ⟨hv₂X, hv₁X, hv₂X, hr.symm⟩)
      exact false_of_two_comp_X1_X2 hDCC1 hmax hx_pos hx_eig hY h2 h1 hdiff' hle
  by_cases hX1 : (partX1 G X).Nonempty
  · obtain ⟨v₁, hv₁1⟩ := hX1
    obtain ⟨v₂, ⟨hv₂X, h12⟩, _⟩ := existsUnique_adj_of_mem_partX1 hv₁1
    obtain ⟨hv₂1, _, _⟩ := mem_partX1_of_mem_partX1_adj hv₁1 hv₂X h12
    have hv₁X : v₁ ∈ X := (mem_partX1_iff.mp hv₁1).1
    have hcomp1 : compX G X v₁ = {v₁, v₂} := compX_eq_pair_of_mem_partX1 hv₁1 hv₂X h12
    have hX2C_e : partX2Center G X = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun c hc ↦ by
      have hm : c ∈ ({v₁, v₂} : Finset V) := hcomp1 ▸ hno_two v₁ c (Or.inl hv₁1) (Or.inr hc)
      rcases Finset.mem_insert.mp hm with rfl | h2
      · exact (mem_partX2_iff.mp (mem_partX2Center_iff.mp hc).1).2.2.1 hv₁1
      · rw [Finset.mem_singleton.mp h2] at hc
        exact (mem_partX2_iff.mp (mem_partX2Center_iff.mp hc).1).2.2.1 hv₂1
    have hX2_e : partX2 G X = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv2 ↦ by
      by_cases hvC : v ∈ partX2Center G X
      · exact (hX2C_e ▸ Finset.notMem_empty v) hvC
      · obtain ⟨_, c, ⟨hcC, _⟩, _⟩ := degIn_eq_one_and_existsUnique_center_of_mem_partX2_sdiff hP4
          (Finset.mem_sdiff.mpr ⟨hv2, hvC⟩)
        exact (hX2C_e ▸ Finset.notMem_empty c) hcC
    have hv₁_not3 : v₁ ∉ partX3 G X := fun h ↦ by
      have h1 := (mem_partX1_iff.mp hv₁1).2.1
      have h3 := (mem_partX3_iff.mp h).2.1
      omega
    have hv₂_not3 : v₂ ∉ partX3 G X := fun h ↦ by
      have h1 := (mem_partX1_iff.mp hv₂1).2.1
      have h3 := (mem_partX3_iff.mp h).2.1
      omega
    have hX_split : ∀ v ∈ X, v = v₁ ∨ v = v₂ ∨ v ∈ partX3 G X := fun v hvX ↦ by
      have hvmem := partX_union_eq G X ▸ hvX
      simp only [Finset.mem_union] at hvmem
      rcases hvmem with ((hv0 | hv1) | hv2) | hv3
      · exact False.elim ((hX0 ▸ Finset.notMem_empty v) hv0)
      · have hm : v ∈ ({v₁, v₂} : Finset V) := hcomp1 ▸ hno_two v₁ v (Or.inl hv₁1) (Or.inl hv1)
        rcases Finset.mem_insert.mp hm with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp h2))
      · exact False.elim ((hX2_e ▸ Finset.notMem_empty v) hv2)
      · exact Or.inr (Or.inr hv3)
    obtain ⟨iso⟩ := nonempty_iso_windmillPlusK2Graph_of_parts hDCC1 h12.ne hv₁X hv₂X h12
      hv₁_not3 hv₂_not3 hX_split hY
    set r := (partX3 G X).card / 3
    have hn : Fintype.card V = 3 * r + 3 := by
      have hc := Fintype.card_congr iso.toEquiv
      rw [card_windmillPlusK2Graph_vertex] at hc; omega
    have hr1 : 1 ≤ r := by omega
    have hspec' : dcc1SpectralBound (3 * r + 3) ≤ (windmillPlusK2Graph r).adjSpectralRadius := by
      rw [← hn, ← iso.adjSpectralRadius_eq]; exact hspec
    rcases eq_or_lt_of_le hr1 with hr1_eq | hr2
    · rw [← hr1_eq] at hspec'
      have hlt := adjSpectralRadius_windmillPlusK2Graph_lt_dccSpectralBound_six
      rw [dcc1SpectralBound_of_six_le_le_nine (by omega) (by omega),
        ← dccSpectralBound_def] at hspec'
      exact absurd hspec' (not_le_of_gt hlt)
    · have hlt := (adjSpectralRadius_windmillPlusK2Graph_lt_graphK3 (by omega : 2 ≤ r)).trans_le
        (adjSpectralRadius_graphK3_le_dcc1SpectralBound (by omega))
      exact absurd hspec' (not_le_of_gt hlt)
  · have hX1_e : partX1 G X = ∅ := Finset.not_nonempty_iff_eq_empty.mp hX1
    by_cases hX2 : (partX2 G X).Nonempty
    · have hX2C_ne : (partX2Center G X).Nonempty := by
        obtain ⟨v, hv2⟩ := hX2
        by_cases hvC : v ∈ partX2Center G X
        · exact ⟨v, hvC⟩
        · obtain ⟨_, c, ⟨hcC, _⟩, _⟩ :=
            degIn_eq_one_and_existsUnique_center_of_mem_partX2_sdiff hP4
              (Finset.mem_sdiff.mpr ⟨hv2, hvC⟩)
          exact ⟨c, hcC⟩
      obtain ⟨c, hcC⟩ := hX2C_ne
      have hcX : c ∈ X := (mem_partX2_iff.mp (mem_partX2Center_iff.mp hcC).1).1
      let S : Finset V := X.filter (G.Adj c)
      have hS_ge2 : 2 ≤ S.card := by
        have := (mem_partX2Center_iff.mp hcC).2; rwa [degIn_apply] at this
      have hc_uniq : ∀ c' ∈ partX2Center G X, c' = c := fun c' hc' ↦ by
        have hm := hno_two c c' (Or.inr hcC) (Or.inr hc')
        rw [compX_eq_insert_of_mem_partX2Center hP4 hcC] at hm
        rcases Finset.mem_insert.mp hm with hEq | hS
        · exact hEq
        · exact False.elim (not_adj_of_mem_partX2Center hP4 hcC hc' (Finset.mem_filter.mp hS).2)
      have hc_not3 : c ∉ partX3 G X := (mem_partX2_iff.mp (mem_partX2Center_iff.mp hcC).1).2.2.2
      have hcS : c ∉ S := fun h ↦ G.loopless.irrefl c (Finset.mem_filter.mp h).2
      have hSX : ∀ v ∈ S, v ∈ X := fun v hv ↦ (Finset.mem_filter.mp hv).1
      have hS_sd : ∀ v ∈ S, v ∈ partX2 G X \ partX2Center G X := fun v hv ↦
        mem_sdiff_partX2Center_of_mem_partX2Center_adj hP4 hcC
          (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2
      have hS_not3 : ∀ v ∈ S, v ∉ partX3 G X := fun v hv ↦
        (mem_partX2_iff.mp (Finset.mem_sdiff.mp (hS_sd v hv)).1).2.2.2
      have hadj_cS : ∀ v ∈ S, G.Adj c v := fun v hv ↦ (Finset.mem_filter.mp hv).2
      have hnot_SS : ∀ v₁ ∈ S, ∀ v₂ ∈ S, ¬ G.Adj v₁ v₂ := fun v₁ hv₁ v₂ hv₂ h12 ↦ by
        obtain ⟨hd1, _⟩ := degIn_eq_one_and_existsUnique_center_of_mem_partX2_sdiff hP4
          (hS_sd v₁ hv₁)
        have hle1 : (X.filter (G.Adj v₁)).card ≤ 1 := (degIn_apply G X v₁ ▸ hd1).le
        have hv₂c : v₂ = c := Finset.card_le_one.mp hle1 v₂
          (Finset.mem_filter.mpr ⟨hSX v₂ hv₂, h12⟩) c
          (Finset.mem_filter.mpr ⟨hcX, (hadj_cS v₁ hv₁).symm⟩)
        exact hcS (hv₂c ▸ hv₂)
      have hX_split : ∀ v ∈ X, v = c ∨ v ∈ S ∨ v ∈ partX3 G X := fun v hvX ↦ by
        have hvmem := partX_union_eq G X ▸ hvX
        simp only [Finset.mem_union] at hvmem
        rcases hvmem with ((hv0 | hv1) | hv2) | hv3
        · exact False.elim ((hX0 ▸ Finset.notMem_empty v) hv0)
        · exact False.elim ((hX1_e ▸ Finset.notMem_empty v) hv1)
        · by_cases hvC : v ∈ partX2Center G X
          · exact Or.inl (hc_uniq v hvC)
          · obtain ⟨_, c', ⟨hc'C, hvc'⟩, _⟩ :=
              degIn_eq_one_and_existsUnique_center_of_mem_partX2_sdiff hP4
                (Finset.mem_sdiff.mpr ⟨hv2, hvC⟩)
            rw [hc_uniq c' hc'C] at hvc'
            exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hvX, hvc'.symm⟩))
        · exact Or.inr (Or.inr hv3)
      obtain ⟨iso⟩ := nonempty_iso_windmillPlusStarGraph_of_parts hDCC1 hcX hc_not3 hcS hSX
        hS_not3 hX_split hY hadj_cS hnot_SS
      set r := (partX3 G X).card / 3
      have hn : Fintype.card V = 2 + S.card + 3 * r := by
        have hc := Fintype.card_congr iso.toEquiv
        rw [card_windmillPlusStarGraph_vertex] at hc; omega
      by_cases hr0 : r = 0
      · have hn_eq : S.card + 2 = Fintype.card V := by omega
        obtain ⟨iso0⟩ := windmillPlusStarGraph_zero_iso_graphK11 S.card
        have iso_zero : G ≃g windmillPlusStarGraph S.card 0 := by rw [← hr0]; exact iso
        have hisoK11 : Nonempty (G ≃g graphK11 (Fintype.card V)) := by
          rw [← hn_eq]; exact ⟨iso_zero.trans iso0⟩
        obtain ⟨isoK⟩ := hisoK11
        have h6 : 6 ≤ Fintype.card V := by
          by_contra! hlt6
          have hn5 : Fintype.card V = 5 := by omega
          have hspec5 : dcc1SpectralBound 5 ≤ (graphK11 5).adjSpectralRadius := by
            rw [← hn5, ← isoK.adjSpectralRadius_eq]; exact hspec
          exact absurd hspec5
            (not_le_of_gt adjSpectralRadius_graphK11_five_lt_dcc1SpectralBound_five)
        have h9 : Fintype.card V ≤ 9 := by
          by_contra! hgt9
          have hlt := (adjSpectralRadius_graphK11_lt_graphK3_iff (n := Fintype.card V)
            (by omega)).mpr (by omega)
          rw [adjSpectralRadius_graphK3_of_three_le (by omega),
            ← dcc1SpectralBound_of_ten_le (by omega), ← isoK.adjSpectralRadius_eq] at hlt
          exact absurd hspec (not_le_of_gt hlt)
        exact ⟨h6, h9, ⟨isoK⟩⟩
      · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
        have hlt := (adjSpectralRadius_windmillPlusStarGraph_lt_graphK11 hS_ge2 hr1).trans_le
          (adjSpectralRadius_graphK11_le_dcc1SpectralBound (by omega))
        rw [← hn, ← iso.adjSpectralRadius_eq] at hlt
        exact absurd hspec (not_le_of_gt hlt)
    · have hX2_e : partX2 G X = ∅ := Finset.not_nonempty_iff_eq_empty.mp hX2
      have hX_sub3 : ∀ v ∈ X, v ∈ partX3 G X := fun v hvX ↦ by
        have hvmem := partX_union_eq G X ▸ hvX
        simp only [Finset.mem_union] at hvmem
        rcases hvmem with ((hv0 | hv1) | hv2) | hv3
        · exact False.elim ((hX0 ▸ Finset.notMem_empty v) hv0)
        · exact False.elim ((hX1_e ▸ Finset.notMem_empty v) hv1)
        · exact False.elim ((hX2_e ▸ Finset.notMem_empty v) hv2)
        · exact hv3
      obtain ⟨iso⟩ := nonempty_iso_windmillGraph_of_parts hDCC1 hX_sub3 hY
      set r := (partX3 G X).card / 3
      have hn : Fintype.card V = 3 * r + 1 := by
        have hc := Fintype.card_congr iso.toEquiv
        rw [card_windmillGraph_vertex] at hc; omega
      have hr2 : 2 ≤ r := by omega
      rcases eq_or_lt_of_le hr2 with hr2_eq | hr3
      · have hlt := windmillGraph_two_adjSpectralRadius_lt_dcc1SpectralBound_seven
        rw [show (7 : ℕ) = Fintype.card V by omega, hr2_eq, ← iso.adjSpectralRadius_eq] at hlt
        exact absurd hspec (not_le_of_gt hlt)
      · have h10 : 10 ≤ Fintype.card V := by omega
        have hmod : Fintype.card V % 3 = 1 := by omega
        have hlt := adjSpectralRadius_windmillGraph_lt_graphK3 h10 hmod
        rw [show (Fintype.card V - 1) / 3 = r by omega, ← iso.adjSpectralRadius_eq,
          adjSpectralRadius_graphK3_of_three_le (by omega),
          ← dcc1SpectralBound_of_ten_le h10] at hlt
        exact absurd hspec (not_le_of_gt hlt)

end Case31Main

end Papers.arxiv_2406_17820

end
