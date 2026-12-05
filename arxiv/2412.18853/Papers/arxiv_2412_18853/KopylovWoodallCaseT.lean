module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiamiao Zhao, Mei Lu, "Generalized Turán
   problems for a matching and long cycles", arXiv:2412.18853 (v1),
   https://arxiv.org/abs/2412.18853.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_18853.KopylovWoodallCommon

import PaperLib.Combinatorics.ExtremalGraphTheory.AlphaCoreDisintegration
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kopylov–Woodall Equality Characterization: Subcase `a = t`

This module formalizes the extremal equality subcase `a = t` (`t ≥ 3`, `k = 2 * t + 2`) of the
Kopylov–Woodall theorem from `arXiv:2412.18853v1`: any `2`-connected `C_{≥ 2*t+2}`-free
edge-maximal graph whose `t`-core is a clique of size `t + 2` and whose edge count equals
`extremalCliqueCount n (2 * t + 2) t 2` is isomorphic to `extremalSplitGraph n (2 * t + 2) t`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2412_18853

open SimpleGraph Finset

private lemma extremalCliqueCount_two_t (n t : ℕ) :
    extremalCliqueCount n (2 * t + 2) t 2 = (t + 2).choose 2 + (n - (t + 2)) * t := by
  rw [extremalCliqueCount_two]
  have h : 2 * t + 2 - t = t + 2 := by omega
  rw [h]

private lemma case_t_base {t : ℕ} (ht : 3 ≤ t) {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = 2 * t + 2)
    (h2 : G.IsVertexConnected 2) (hcyc : G.IsLongCycleFree (2 * t + 2))
    (hcl : G.IsClique (G.alphaCore t : Set V)) (hHcard : (G.alphaCore t).card = t + 2)
    (heq : G.edgeFinset.card = extremalCliqueCount (Fintype.card V) (2 * t + 2) t 2)
    (hmax : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      ∃ p : G.Walk u v, p.IsPath ∧ 2 * t + 1 ≤ p.length) :
    Nonempty (G ≃g extremalSplitGraph (Fintype.card V) (2 * t + 2) t) := by
  classical
  set H := G.alphaCore t
  have heq_t : G.edgeFinset.card = (t + 2).choose 2 + t * t := by
    rw [heq, extremalCliqueCount_two_t, hcard, show 2 * t + 2 - (t + 2) = t by omega]
  have hdeg_sum : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → G.degree u + G.degree v ≤ 2 * t + 1 :=
    fun _ _ huv hadj ↦ degree_add_degree_le_of_not_adj (by omega) hcard h2 hcyc hmax huv hadj
  have hdeg_out : ∀ v, v ∉ H → t ≤ G.degree v := fun v hv ↦ by
    have hsub : ∀ x ∈ H, x ∈ ({v}ᶜ : Set V) := fun x hx hxv ↦ hv (Set.mem_singleton_iff.mp hxv ▸ hx)
    have hle := card_edgeFinset_induce_le_of_alphaCore_subset G ({v}ᶜ : Set V) hsub
    rw [card_compl_singleton, hcard, hHcard, show 2 * t + 2 - 1 - (t + 2) = t - 1 by omega] at hle
    have hcomp := card_edgeFinset_induce_compl G v
    have hmul : t * t = (t - 1) * t + t := by
      have ht1 : t = (t - 1) + 1 := by omega
      calc t * t = ((t - 1) + 1) * t := by nth_rw 1 [ht1]
        _ = (t - 1) * t + t := by ring
    omega
  have hdeg_in : ∀ x ∈ H, t + 1 ≤ G.degree x := fun x hx ↦ by
    have hsub : H.erase x ⊆ G.neighborFinset x := fun y hy ↦
      (mem_neighborFinset G x y).mpr
        (hcl hx (Finset.mem_erase.mp hy).2 (Finset.ne_of_mem_erase hy).symm)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hx, hHcard, card_neighborFinset_eq_degree] at hle
    omega
  let A : Finset V := H.filter fun x ↦ t + 2 ≤ G.degree x
  let C : Finset V := H \ A
  have hAH : A ⊆ H := Finset.filter_subset _ _
  have hAC_disj : Disjoint A C := disjoint_sdiff_self_right
  have hA_adj_out : ∀ x ∈ A, ∀ v, v ∉ H → G.Adj x v := fun x hx v hv ↦ by
    by_contra hadj
    have hxv : x ≠ v := fun h ↦ hv (h ▸ hAH hx)
    have hsum := hdeg_sum hxv hadj
    have hxdeg : t + 2 ≤ G.degree x := (Finset.mem_filter.mp hx).2
    have hvdeg := hdeg_out v hv
    omega
  have hC_no_out : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ H := fun x hx y hxy ↦ by
    have hxH : x ∈ H := (Finset.mem_sdiff.mp hx).1
    have hx_notA : x ∉ A := (Finset.mem_sdiff.mp hx).2
    have hx_lt : G.degree x < t + 2 :=
      Nat.lt_of_not_ge fun hge ↦ hx_notA (Finset.mem_filter.mpr ⟨hxH, hge⟩)
    have hsub : H.erase x ⊆ G.neighborFinset x := fun z hz ↦
      (mem_neighborFinset G x z).mpr
        (hcl hxH (Finset.mem_erase.mp hz).2 (Finset.ne_of_mem_erase hz).symm)
    have hEq : H.erase x = G.neighborFinset x := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_erase_of_mem hxH, hHcard, card_neighborFinset_eq_degree]; omega)
    have hyN : y ∈ G.neighborFinset x := (mem_neighborFinset G x y).mpr hxy
    rw [← hEq] at hyN
    exact Finset.mem_of_mem_erase hyN
  let B : Finset V := Finset.univ \ H
  have hB_card : B.card = t := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard, hHcard]; omega
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
  have heq_peel : G.edgeFinset.card = H.card.choose 2 + (Fintype.card V - H.card) * t := by
    rw [heq, extremalCliqueCount_two_t, hHcard]
  obtain ⟨v₀, hv₀B, hv₀_card⟩ := exists_peel_neighbor_eq_alphaCore (G := G) (t :=
    t) rfl hB_ne heq_peel
  have hv₀H : v₀ ∉ H := (Finset.mem_sdiff.mp hv₀B).2
  have hN_sub_A : G.neighborFinset v₀ ∩ H ⊆ A := fun x hx ↦ by
    rw [Finset.mem_inter, mem_neighborFinset] at hx
    refine Finset.mem_filter.mpr ⟨hx.2, ?_⟩
    have hsub : insert v₀ (H.erase x) ⊆ G.neighborFinset x := by
      intro z hz
      rw [Finset.mem_insert] at hz
      rcases hz with rfl | hz'
      · exact (mem_neighborFinset G x z).mpr hx.1.symm
      · exact (mem_neighborFinset G x z).mpr
          (hcl hx.2 (Finset.mem_erase.mp hz').2 (Finset.ne_of_mem_erase hz').symm)
    have hv₀_not : v₀ ∉ H.erase x := fun h ↦ hv₀H (Finset.mem_of_mem_erase h)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hv₀_not, Finset.card_erase_of_mem hx.2, hHcard,
      card_neighborFinset_eq_degree] at hle
    omega
  have ht_le_A : t ≤ A.card := by
    have hle := Finset.card_le_card hN_sub_A
    dsimp only [H] at hle
    rwa [hv₀_card] at hle
  let E₁ := G.edgeFinset.filter fun e ↦ ∀ z ∈ e, z ∈ (H : Set V)
  let E₂ := G.edgeFinset.filter fun e ↦ ∀ z ∈ e, z ∈ (B : Set V)
  let E₃ := G.edgeFinset.filter fun e ↦ (∃ x ∈ A, x ∈ e) ∧ (∃ y ∈ B, y ∈ e)
  have hsplit : G.edgeFinset = E₁ ∪ E₂ ∪ E₃ := by
    ext e
    simp only [Finset.mem_union, Finset.mem_filter, E₁, E₂, E₃]
    refine ⟨fun he ↦ ?_, ?_⟩
    · induction e using Sym2.ind with | _ u v =>
      rw [mem_edgeFinset] at he
      by_cases hu : u ∈ H <;> by_cases hv : v ∈ H
      · left; left; refine ⟨mem_edgeFinset.mpr he, fun z hz ↦ ?_⟩
        rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
      · right; refine ⟨mem_edgeFinset.mpr he, ⟨u, ?_, Sym2.mem_mk_left _ _⟩,
          ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩, Sym2.mem_mk_right _ _⟩⟩
        by_contra huA
        exact hv (hC_no_out u (Finset.mem_sdiff.mpr ⟨hu, huA⟩) v he)
      · right; refine ⟨mem_edgeFinset.mpr he, ⟨v, ?_, Sym2.mem_mk_right _ _⟩,
          ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩, Sym2.mem_mk_left _ _⟩⟩
        by_contra hvA
        exact hu (hC_no_out v (Finset.mem_sdiff.mpr ⟨hv, hvA⟩) u he.symm)
      · left; right; refine ⟨mem_edgeFinset.mpr he, fun z hz ↦ ?_⟩
        rcases Sym2.mem_iff.mp hz with rfl | rfl <;>
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ‹_›⟩
    · rintro ((h | h) | h) <;> exact h.1
  have hE12_disj : Disjoint E₁ E₂ := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    induction e using Sym2.ind with | _ u _ =>
    have huH := (Finset.mem_filter.mp h1).2 u (Sym2.mem_mk_left _ _)
    have huB := (Finset.mem_filter.mp h2).2 u (Sym2.mem_mk_left _ _)
    exact (Finset.mem_sdiff.mp huB).2 huH
  have hE12_E3_disj : Disjoint (E₁ ∪ E₂) E₃ := Finset.disjoint_left.mpr fun e h12 h3 ↦ by
    obtain ⟨⟨x, hxA, hxe⟩, ⟨y, hyB, hye⟩⟩ := (Finset.mem_filter.mp h3).2
    rcases Finset.mem_union.mp h12 with h1 | h2
    · exact (Finset.mem_sdiff.mp hyB).2 ((Finset.mem_filter.mp h1).2 y hye)
    · exact (Finset.mem_sdiff.mp ((Finset.mem_filter.mp h2).2 x hxe)).2 (hAH hxA)
  have hE1_card : E₁.card = H.card.choose 2 := by
    rw [← card_edgeFinset_induce_eq_card_filter, card_edgeFinset_induce_of_isClique hcl]
  have hE3_card : E₃.card = A.card * B.card := by
    rw [← Finset.card_product]
    refine (Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_).symm
    · rintro ⟨x, y⟩ hp
      rw [Finset.mem_product] at hp
      have hadj : G.Adj x y := hA_adj_out x hp.1 y (Finset.mem_sdiff.mp hp.2).2
      exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hadj,
        ⟨x, hp.1, Sym2.mem_mk_left _ _⟩, ⟨y, hp.2, Sym2.mem_mk_right _ _⟩⟩
    · rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ h
      rw [Finset.mem_product] at hp₁ hp₂
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd (hAH hp₁.1) (Finset.mem_sdiff.mp hp₂.2).2
    · intro e he
      rw [Finset.mem_filter] at he
      obtain ⟨_, ⟨x, hxA, hxe⟩, ⟨y, hyB, hye⟩⟩ := he
      induction e using Sym2.ind with | _ u v =>
      rcases Sym2.mem_iff.mp hxe with rfl | rfl <;> rcases Sym2.mem_iff.mp hye with rfl | rfl
      · exact absurd (hAH hxA) (Finset.mem_sdiff.mp hyB).2
      · exact ⟨(x, y), Finset.mem_product.mpr ⟨hxA, hyB⟩, rfl⟩
      · exact ⟨(x, y), Finset.mem_product.mpr ⟨hxA, hyB⟩, Sym2.eq_swap⟩
      · exact absurd (hAH hxA) (Finset.mem_sdiff.mp hyB).2
  have hsum_card : G.edgeFinset.card = H.card.choose 2 + E₂.card + A.card * t := by
    rw [hsplit, Finset.card_union_of_disjoint hE12_E3_disj, Finset.card_union_of_disjoint hE12_disj,
      hE1_card, hE3_card, hB_card]
  have hAt_le : t * t ≤ A.card * t := Nat.mul_le_mul_right t ht_le_A
  have hE2_zero : E₂.card = 0 := by rw [heq_t, hHcard] at hsum_card; omega
  have hA_mul : A.card * t = t * t := by rw [heq_t, hHcard, hE2_zero] at hsum_card; omega
  have hA_card : A.card = t := Nat.eq_of_mul_eq_mul_right (by omega) hA_mul
  have hC_card : C.card = 2 * t + 2 - 2 * t := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAH, hHcard, hA_card]; omega
  have hE2_empty : E₂ = ∅ := Finset.card_eq_zero.mp hE2_zero
  have hadj_split : ∀ u v, G.Adj u v → u ∈ A ∨ v ∈ A ∨ (u ∈ C ∧ v ∈ C) := by
    intro u v huv
    by_cases hu : u ∈ H <;> by_cases hv : v ∈ H
    · by_cases huA : u ∈ A
      · exact Or.inl huA
      · by_cases hvA : v ∈ A
        · exact Or.inr (Or.inl hvA)
        · exact Or.inr (Or.inr ⟨Finset.mem_sdiff.mpr ⟨hu, huA⟩, Finset.mem_sdiff.mpr ⟨hv, hvA⟩⟩)
    · by_cases huA : u ∈ A
      · exact Or.inl huA
      · exact absurd (hC_no_out u (Finset.mem_sdiff.mpr ⟨hu, huA⟩) v huv) hv
    · by_cases hvA : v ∈ A
      · exact Or.inr (Or.inl hvA)
      · exact absurd (hC_no_out v (Finset.mem_sdiff.mpr ⟨hv, hvA⟩) u huv.symm) hu
    · have hmem : s(u, v) ∈ E₂ := Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr huv, fun z hz ↦ by
        rcases Sym2.mem_iff.mp hz with rfl | rfl <;>
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ‹_›⟩⟩
      rw [hE2_empty] at hmem
      simp at hmem
  exact exists_iso_extremalSplitGraph_of_edge_eq (by omega) (by omega) hAC_disj hA_card hC_card
    hadj_split heq

private lemma cut_partition_absurd {W : Type*} [Fintype W] [DecidableEq W]
    {G' : SimpleGraph W} [DecidableRel G'.Adj] {t : ℕ} (ht : 3 ≤ t)
    {H' A₁ A₂ : Finset W} {c : W}
    (hcore' : G'.alphaCore t = H') (hH' : H'.card = t + 2)
    (heq' : G'.edgeFinset.card = (t + 2).choose 2 + (Fintype.card W - (t + 2)) * t)
    (huni : A₁ ∪ A₂ = Finset.univ) (hint : A₁ ∩ A₂ = {c})
    (hA2 : 2 ≤ A₂.card)
    (hsplit : G'.edgeFinset.card =
      (G'.induce (A₁ : Set W)).edgeFinset.card + (G'.induce (A₂ : Set W)).edgeFinset.card)
    (hsub1 : H' ⊆ A₁) : False := by
  have hb1 : (G'.induce (A₁ : Set W)).edgeFinset.card ≤
      (t + 2).choose 2 + (A₁.card - (t + 2)) * t := by
    have h := card_edgeFinset_induce_le_of_alphaCore_subset G' (A₁ : Set W)
      (fun x hx ↦ hsub1 (hcore' ▸ hx))
    have hcA1 : Fintype.card (A₁ : Set W) = A₁.card := Fintype.card_coe A₁
    rw [hcore', hH', hcA1] at h
    exact h
  have hempty : (G'.induce (A₂ : Set W)).alphaCore t = ∅ := by
    by_contra hne
    obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    set K := (G'.induce (A₂ : Set W)).alphaCore t
    have hlt := forall_lt_degree_alphaCore (G'.induce (A₂ : Set W)) t z hz
    have hsubN : (G'.induce (A₂ : Set W)).neighborFinset z ∩ K ⊆ K.erase z := fun w hw ↦ by
      rw [Finset.mem_inter, mem_neighborFinset] at hw
      exact Finset.mem_erase.mpr ⟨hw.1.ne', hw.2⟩
    have hKcard : t + 2 ≤ K.card := by
      have hcardN := Finset.card_le_card hsubN
      rw [Finset.card_erase_of_mem hz] at hcardN
      dsimp only [K] at hcardN hlt ⊢
      omega
    have hK_sub : K.image Subtype.val ⊆ {c} := fun w hw ↦ by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
      have hyH : y.1 ∈ H' := hcore' ▸ alphaCore_induce_subset G' (A₂ : Set W) t y hy
      rw [← hint, Finset.mem_inter]
      exact ⟨hsub1 hyH, y.2⟩
    have hle := Finset.card_le_card hK_sub
    rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_singleton] at hle
    omega
  have hb2 : (G'.induce (A₂ : Set W)).edgeFinset.card + 2 ≤ (A₂.card - 1) * t := by
    have h := empty_core_edge_bound_induce (G := G') (by omega : 2 ≤ t) A₂ hA2 hempty
    simpa [ht] using h
  have hsum_card : A₁.card + A₂.card = Fintype.card W + 1 := by
    have h := Finset.card_union_add_card_inter A₁ A₂
    rw [huni, hint, Finset.card_univ, Finset.card_singleton] at h
    exact h.symm
  have hH'_le_A1 : t + 2 ≤ A₁.card := hH' ▸ Finset.card_le_card hsub1
  have hdiff_eq : (A₁.card - (t + 2)) + (A₂.card - 1) = Fintype.card W - (t + 2) := by omega
  have hmul : (A₁.card - (t + 2)) * t + (A₂.card - 1) * t = (Fintype.card W - (t + 2)) * t := by
    rw [← Nat.add_mul, hdiff_eq]
  omega

private lemma case_t_induce_isVertexConnected_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 3 ≤ t)
    (h2 : G.IsVertexConnected 2) {v : V}
    (hcard' : 2 * t + 2 ≤ Fintype.card ({v}ᶜ : Set V))
    (hH' : ((G.induce ({v}ᶜ : Set V)).alphaCore t).card = t + 2)
    (hcl' : (G.induce ({v}ᶜ : Set V)).IsClique ((G.induce ({v}ᶜ : Set V)).alphaCore t : Set _))
    (heq' : (G.induce ({v}ᶜ : Set V)).edgeFinset.card =
      (t + 2).choose 2 + (Fintype.card ({v}ᶜ : Set V) - (t + 2)) * t) :
    (G.induce ({v}ᶜ : Set V)).IsVertexConnected 2 := by
  let V' := ({v}ᶜ : Set V)
  let G' := G.induce V'
  let H' := G'.alphaCore t
  have hcard'V : 2 * t + 2 ≤ Fintype.card V' := hcard'
  have hcard3 : 3 ≤ ENat.card V' := by
    rw [ENat.card_eq_coe_fintype_card]
    exact_mod_cast (by omega : 3 ≤ Fintype.card V')
  have hpre : G'.Preconnected := (isVertexConnected_iff.mp h2).2 (by simp)
  have hne : Nonempty V' := Fintype.card_pos_iff.mp (by omega)
  have hconn : G'.Connected := ⟨hpre⟩
  refine isVertexConnected_two_iff.mpr ⟨hcard3, hconn, fun c hc ↦ ?_⟩
  obtain ⟨A₁, A₂, huni, hint, hA1, hA2, hsplit, hno⟩ := exists_cut_partition_of_isCutVertex hc
  have hH'_sub : H' ⊆ A₁ ∨ H' ⊆ A₂ := by
    by_contra hnot
    push Not at hnot
    obtain ⟨x, hxH, hxA1⟩ := Finset.not_subset.mp hnot.1
    obtain ⟨y, hyH, hyA2⟩ := Finset.not_subset.mp hnot.2
    have hxA2 : x ∈ A₂ := (Finset.mem_union.mp (huni ▸ Finset.mem_univ x)).resolve_left hxA1
    have hyA1 : y ∈ A₁ := (Finset.mem_union.mp (huni ▸ Finset.mem_univ y)).resolve_right hyA2
    have hxc : x ≠ c :=
      fun h ↦ hxA1 (h ▸ (Finset.mem_inter.mp (hint ▸ Finset.mem_singleton_self c)).1)
    have hyc : y ≠ c :=
      fun h ↦ hyA2 (h ▸ (Finset.mem_inter.mp (hint ▸ Finset.mem_singleton_self c)).2)
    have hxy : x ≠ y := fun h ↦ hxA1 (h ▸ hyA1)
    exact hno y hyA1 x hxA2 hyc hxc (hcl' hyH hxH hxy.symm)
  rcases hH'_sub with hsub1 | hsub2
  · exact cut_partition_absurd ht rfl hH' heq' huni hint hA2 hsplit hsub1
  · exact cut_partition_absurd ht rfl hH' heq'
      (by rw [Finset.union_comm, huni]) (by rw [Finset.inter_comm, hint]) hA1
      (by rw [hsplit, add_comm]) hsub2

private lemma case_t_induce_maximal {W : Type*} [Fintype W] [DecidableEq W]
    {G' : SimpleGraph W} [DecidableRel G'.Adj] {t : ℕ} (ht : 3 ≤ t)
    (hn' : 2 * t + 2 ≤ Fintype.card W)
    (h2' : G'.IsVertexConnected 2) (hcyc' : G'.IsLongCycleFree (2 * t + 2))
    (hH'card : (G'.alphaCore t).card = t + 2)
    (heq' : G'.edgeFinset.card = (t + 2).choose 2 + (Fintype.card W - (t + 2)) * t) :
    ∀ ⦃u v : W⦄, u ≠ v → ¬ G'.Adj u v →
      ∃ p : G'.Walk u v, p.IsPath ∧ 2 * t + 1 ≤ p.length := by
  obtain ⟨G'', hdec'', hG'G'', hcyc'', hmax''⟩ := exists_maximal_isLongCycleFree G' hcyc'
  have : DecidableRel G''.Adj := hdec''
  let H' := G'.alphaCore t
  let H'' := G''.alphaCore t
  have hsubH : H' ⊆ H'' := subset_alphaCore_of_forall_lt fun u hu ↦
    (forall_lt_degree_alphaCore G' t u hu).trans_le (Finset.card_le_card fun w hw ↦ by
      rw [Finset.mem_inter, mem_neighborFinset] at hw ⊢
      exact ⟨hG'G'' hw.1, hw.2⟩)
  have hH''ne : H''.Nonempty := Finset.card_pos.mp (by
    have hle : H'.card ≤ H''.card := Finset.card_le_card hsubH
    dsimp only [H'] at hle
    omega)
  have h2'' : G''.IsVertexConnected 2 := h2'.mono hG'G''
  have ht_eq : (2 * t + 2 - 1) / 2 = t := by omega
  have hcl'' : G''.IsClique (H'' : Set W) := by
    have h := isClique_alphaCore_of_maximal (by omega : 5 ≤ 2 * t + 2) h2'' hcyc'' hmax''
    rwa [ht_eq] at h
  have hbounds'' : t + 2 ≤ H''.card ∧ H''.card ≤ 2 * t := by
    have h := card_alphaCore_le_sub_two_of_maximal (by omega : 5 ≤ 2 * t + 2) hn' h2'' hcyc''
      hmax'' (by rwa [ht_eq])
    rw [ht_eq, show 2 * t + 2 - 2 = 2 * t by omega] at h
    exact h
  have hsub_core'' : G''.alphaCore (2 * t + 2 - H''.card) = H'' := by
    have h := alphaCore_sub_eq_of_maximal (by omega : 5 ≤ 2 * t + 2) hn' h2'' hcyc'' hmax''
      (by rwa [ht_eq])
    rwa [ht_eq] at h
  by_cases hδ0 : H''.card = t + 2
  · have hcore_eq : G''.alphaCore t = H'' := rfl
    have hG''_le : G''.edgeFinset.card ≤ G'.edgeFinset.card := by
      have hpeel := card_cliqueFinset_le_of_alphaCore G'' (α := t) (r := 2) (by omega)
      have hcl_le := card_cliqueFinsetOn_le G'' (G''.alphaCore t) 2
      rw [← card_edgeFinset_eq_card_cliqueFinset_two] at hpeel
      have hs : (2 - 1 : ℕ) = 1 := rfl
      simp only [hs, Nat.choose_one_right, hcore_eq, hδ0] at hpeel hcl_le
      omega
    have hEqFin : G'.edgeFinset = G''.edgeFinset := Finset.eq_of_subset_of_card_le
      (fun s hs ↦ by
        induction s using Sym2.ind with | _ u v =>
        rw [mem_edgeFinset] at hs ⊢
        exact hG'G'' hs)
      hG''_le
    have hEq : G' = G'' := by
      ext u v
      by_cases huv : u = v
      · subst huv; simp
      · have hmem : s(u, v) ∈ G'.edgeFinset ↔ s(u, v) ∈ G''.edgeFinset := by rw [hEqFin]
        simpa [mem_edgeFinset] using hmem
    subst hEq
    exact hmax''
  · exfalso
    set δ := H''.card - (t + 2)
    have hδ_pos : 1 ≤ δ := by omega
    have hH''_eq : H''.card = t + 2 + δ := by omega
    have hG'_H'' : (G'.induce (H'' : Set W)).edgeFinset.card ≤ (t + 2).choose 2 + δ * t := by
      have h := card_edgeFinset_induce_le_of_alphaCore_subset G' (H'' : Set W)
        (fun x hx ↦ hsubH hx)
      have hcH'' : Fintype.card (H'' : Set W) = H''.card := Fintype.card_coe H''
      rw [hcH'', hH'card, hH''_eq, show t + 2 + δ - (t + 2) = δ by omega] at h
      exact h
    have hG''_H'' : (G''.induce (H'' : Set W)).edgeFinset.card = H''.card.choose 2 :=
      card_edgeFinset_induce_of_isClique hcl''
    have hdiff := card_edgeFinset_induce_diff_le hG'G'' H''
    have hG''_le : G''.edgeFinset.card ≤
      H''.card.choose 2 + (Fintype.card W - H''.card) * (t - δ) := by
      have hpeel := card_cliqueFinset_le_of_alphaCore G'' (α := 2 * t + 2 - H''.card) (r :=
        2) (by omega)
      have hcl_le := card_cliqueFinsetOn_le G'' (G''.alphaCore (2 * t + 2 - H''.card)) 2
      rw [← card_edgeFinset_eq_card_cliqueFinset_two] at hpeel
      have hs : (2 - 1 : ℕ) = 1 := rfl
      simp only [hs, Nat.choose_one_right, hsub_core''] at hpeel hcl_le
      have ha_eq : 2 * t + 2 - H''.card = t - δ := by omega
      rw [ha_eq] at hpeel
      omega
    set m := Fintype.card W - H''.card
    have hm_pos : 0 < m := by omega
    have hW_sub : Fintype.card W - (t + 2) = m + δ := by omega
    have hmul_le : m * t ≤ m * (t - δ) := by
      have h1 : (m + δ) * t = m * t + δ * t := Nat.add_mul m δ t
      rw [heq', hG''_H'', hW_sub, h1] at hdiff
      omega
    have hlt : m * (t - δ) < m * t := Nat.mul_lt_mul_of_pos_left (by omega) hm_pos
    omega

private lemma isPath_append_disjoint {V : Type*} {G : SimpleGraph V} {a b c : V}
    {p : G.Walk a b} {q : G.Walk b c} (hp : p.IsPath) (hq : q.IsPath)
    (hdisj : ∀ z, z ∈ p.support → z ∈ q.support → z = b) : (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
  refine ⟨hp.support_nodup, hq.support_nodup.tail, fun x hxp y hyq hxy ↦ ?_⟩
  subst hxy
  have hxb : x = b := hdisj x hxp (List.mem_of_mem_tail hyq)
  subst hxb
  exact hq.start_notMem_tail_support hyq

private lemma neighbor_adj_C_cycle_absurd {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {t : ℕ} (ht : 3 ≤ t)
    (hcyc : G.IsLongCycleFree (2 * t + 2)) {v : V}
    {A C B SB : Finset V} (hA : A.card = t) (hSB_B : SB ⊆ B) (hSB_card : SB.card = t - 1)
    (hAC_disj : Disjoint A C) (hAB_disj : Disjoint A B) (hCB_disj : Disjoint C B)
    (hvA : v ∉ A) (hvC : v ∉ C) (hvB : v ∉ B)
    (hC_cl : G.IsClique (C : Set V)) (hA_adj : ∀ a ∈ A, ∀ u ∈ C ∪ B, G.Adj a u)
    {c_in c_out a₁ a₂ : V} (hc_in : c_in ∈ C) (hc_out : c_out ∈ C) (hc_ne : c_in ≠ c_out)
    (hvc_in : G.Adj v c_in) (ha₁A : a₁ ∈ A) (ha₂A : a₂ ∈ A) (ha₂₁ : a₂ ≠ a₁)
    {R : G.Walk v a₁} (hR : R.IsPath) (hRlen : 1 ≤ R.length)
    (hRsupp : ∀ z ∈ R.support, z = v ∨ z = a₁ ∨ (z ∈ B ∧ z ∉ SB)) : False := by
  have hadj_AB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b :=
    fun a ha b hb ↦ hA_adj a ha b (Finset.mem_union_right _ hb)
  have hadj_AC : ∀ a ∈ A, ∀ c ∈ C, G.Adj a c :=
    fun a ha c hc ↦ hA_adj a ha c (Finset.mem_union_left _ hc)
  have hAC_ne : ∀ a ∈ A, ∀ c ∈ C, a ≠ c :=
    fun a ha c hc h ↦ Finset.disjoint_left.mp hAC_disj ha (h ▸ hc)
  have hAB_ne : ∀ a ∈ A, ∀ b ∈ B, a ≠ b :=
    fun a ha b hb h ↦ Finset.disjoint_left.mp hAB_disj ha (h ▸ hb)
  have hCB_ne : ∀ c ∈ C, ∀ b ∈ B, c ≠ b :=
    fun c hc b hb h ↦ Finset.disjoint_left.mp hCB_disj hc (h ▸ hb)
  have ha₁v : a₁ ≠ v := fun h ↦ hvA (h ▸ ha₁A)
  obtain ⟨P, hP, hPlen, hPsupp⟩ := exists_alternating_path_finset hAB_disj hadj_AB
    Finset.Subset.rfl hSB_B (by rw [hA, hSB_card]; omega) ha₂A ha₁A ha₂₁
  let Q₀ : G.Walk a₂ v := Walk.cons (hadj_AC a₂ ha₂A c_out hc_out)
    (Walk.cons (hC_cl hc_out hc_in hc_ne.symm) (Walk.cons hvc_in.symm .nil))
  have hQ₀ : Q₀.IsPath := by
    rw [Walk.isPath_def]
    simp only [Q₀, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, List.nodup_nil, not_or, not_false_eq_true, and_true]
    exact ⟨⟨hAC_ne _ ha₂A _ hc_out, hAC_ne _ ha₂A _ hc_in, fun h ↦ hvA (h ▸ ha₂A)⟩,
      ⟨hc_ne.symm, fun h ↦ hvC (h ▸ hc_out)⟩, fun h ↦ hvC (h ▸ hc_in)⟩
  have hQ : (Q₀.append R).IsPath := isPath_append_disjoint hQ₀ hR fun z hzQ₀ hzR ↦ by
    simp only [Q₀, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hzQ₀
    rcases hRsupp z hzR with rfl | hz | ⟨hzB, _⟩
    · rfl
    · rcases hzQ₀ with h | h | h | h
      · exact absurd (hz ▸ h) ha₂₁.symm
      · exact absurd (hz ▸ h) (hAC_ne _ ha₁A _ hc_out)
      · exact absurd (hz ▸ h) (hAC_ne _ ha₁A _ hc_in)
      · exact absurd (hz ▸ h) ha₁v
    · rcases hzQ₀ with rfl | rfl | rfl | rfl
      · exact absurd hzB (fun h ↦ hAB_ne _ ha₂A _ h rfl)
      · exact absurd hzB (fun h ↦ hCB_ne _ hc_out _ h rfl)
      · exact absurd hzB (fun h ↦ hCB_ne _ hc_in _ h rfl)
      · exact absurd hzB hvB
  refine isLongCycle_of_alt_path hcyc ha₂₁ hP hQ hPsupp (fun z hzQ hzAB ↦ ?_)
    (by rw [Walk.length_append, hPlen]; have : Q₀.length = 3 := rfl; omega) (by omega)
  rw [Walk.support_append, List.mem_append] at hzQ
  rcases hzQ with hz0 | hz1
  · simp only [Q₀, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hz0
    rcases hz0 with rfl | hz | hz | hz
    · exact Or.inl rfl
    · exact absurd (hz ▸ hzAB) (by
        rintro (h | h)
        · exact hAC_ne _ h _ hc_out rfl
        · exact hCB_ne _ hc_out _ (hSB_B h) rfl)
    · exact absurd (hz ▸ hzAB) (by
        rintro (h | h)
        · exact hAC_ne _ h _ hc_in rfl
        · exact hCB_ne _ hc_in _ (hSB_B h) rfl)
    · exact absurd (hz ▸ hzAB) (Or.elim · hvA (hvB ∘ (hSB_B ·)))
  · rcases hRsupp z (List.mem_of_mem_tail hz1) with hz | rfl | ⟨hzB, hzSB⟩
    · exact absurd (hz ▸ hzAB) (Or.elim · hvA (hvB ∘ (hSB_B ·)))
    · exact Or.inr rfl
    · exact absurd hzAB (Or.elim · (fun h ↦ hAB_ne _ h _ hzB rfl) hzSB)

private lemma neighbor_adj_C_absurd {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 3 ≤ t)
    (hcyc : G.IsLongCycleFree (2 * t + 2)) {v : V} (hdeg : G.degree v = t)
    {A C B : Finset V} (hA : A.card = t) (hC : C.card = 2) (hBt : t ≤ B.card)
    (hAC_disj : Disjoint A C) (hAB_disj : Disjoint A B) (hCB_disj : Disjoint C B)
    (hvA : v ∉ A) (hvC : v ∉ C) (hvB : v ∉ B)
    (hC_cl : G.IsClique (C : Set V)) (hA_adj : ∀ a ∈ A, ∀ u ∈ C ∪ B, G.Adj a u)
    (huni : A ∪ C ∪ B = Finset.univ.erase v)
    {c : V} (hcC : c ∈ C) (hvc : G.Adj v c) : False := by
  have hadj_AB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b :=
    fun a ha b hb ↦ hA_adj a ha b (Finset.mem_union_right _ hb)
  have hAB_ne : ∀ a ∈ A, ∀ b ∈ B, a ≠ b :=
    fun a ha b hb h ↦ Finset.disjoint_left.mp hAB_disj ha (h ▸ hb)
  obtain ⟨c₁, c₂, hc₁₂, hCeq⟩ := Finset.card_eq_two.mp hC
  have hc₁C : c₁ ∈ C := hCeq ▸ Finset.mem_insert_self c₁ {c₂}
  have hc₂C : c₂ ∈ C := hCeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c₂)
  have hCin : ∃ c_in ∈ C, ∃ c_out ∈ C, c_in ≠ c_out ∧ G.Adj v c_in := by
    rw [hCeq, Finset.mem_insert, Finset.mem_singleton] at hcC
    rcases hcC with rfl | rfl
    · exact ⟨c, hc₁C, c₂, hc₂C, hc₁₂, hvc⟩
    · exact ⟨c, hc₂C, c₁, hc₁C, hc₁₂.symm, hvc⟩
  obtain ⟨c_in, hc_in, c_out, hc_out, hc_ne, hvc_in⟩ := hCin
  by_cases hB_nb : ∃ w ∈ B, G.Adj v w
  · obtain ⟨w, hwB, hvw⟩ := hB_nb
    have hBew : t - 1 ≤ (B.erase w).card := by rw [Finset.card_erase_of_mem hwB]; omega
    obtain ⟨SB, hSB_sub, hSB_card⟩ := Finset.exists_subset_card_eq hBew
    obtain ⟨a₁, ha₁A⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    obtain ⟨a₂, ha₂'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha₁A, hA]; omega)
    let R : G.Walk v a₁ := Walk.cons hvw (Walk.cons (hadj_AB a₁ ha₁A w hwB).symm .nil)
    have hR : R.IsPath := by
      rw [Walk.isPath_def]
      simp only [R, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, List.nodup_nil, not_or, not_false_eq_true, and_true]
      exact ⟨⟨fun h ↦ hvB (h ▸ hwB), fun h ↦ hvA (h ▸ ha₁A)⟩, (hAB_ne a₁ ha₁A w hwB).symm⟩
    refine neighbor_adj_C_cycle_absurd ht hcyc hA (hSB_sub.trans (Finset.erase_subset w B))
      hSB_card hAC_disj hAB_disj hCB_disj hvA hvC hvB hC_cl hA_adj hc_in hc_out hc_ne hvc_in
      ha₁A (Finset.mem_of_mem_erase ha₂') (Finset.ne_of_mem_erase ha₂') hR (by simp [R])
      fun z hz ↦ ?_
    simp only [R, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hz
    rcases hz with rfl | hz | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨hz ▸ hwB, fun h ↦ Finset.notMem_erase w B (hSB_sub (hz ▸ h))⟩)
    · exact Or.inr (Or.inl rfl)
  · push Not at hB_nb
    have hsub : G.neighborFinset v \ C ⊆ A := fun x hx ↦ by
      rw [Finset.mem_sdiff, mem_neighborFinset] at hx
      have hmem : x ∈ Finset.univ.erase v :=
        Finset.mem_erase.mpr ⟨hx.1.ne', Finset.mem_univ _⟩
      rw [← huni, Finset.mem_union, Finset.mem_union] at hmem
      rcases hmem with (hxA | hxC) | hxB
      · exact hxA
      · exact absurd hxC hx.2
      · exact absurd hx.1 (hB_nb x hxB)
    have hpos : 0 < (G.neighborFinset v \ C).card := by
      have := Finset.card_sdiff_add_card_inter (G.neighborFinset v) C
      have hle : (G.neighborFinset v ∩ C).card ≤ C.card :=
        Finset.card_le_card Finset.inter_subset_right
      rw [card_neighborFinset_eq_degree, hdeg] at this
      rw [hC] at hle
      omega
    obtain ⟨a₁, ha₁_diff⟩ := Finset.card_pos.mp hpos
    have ha₁A : a₁ ∈ A := hsub ha₁_diff
    have hva₁ : G.Adj v a₁ := (mem_neighborFinset G v a₁).mp (Finset.mem_sdiff.mp ha₁_diff).1
    obtain ⟨SB, hSB_sub, hSB_card⟩ := Finset.exists_subset_card_eq (by omega : t - 1 ≤ B.card)
    obtain ⟨a₂, ha₂'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha₁A, hA]; omega)
    let R : G.Walk v a₁ := Walk.cons hva₁ .nil
    have hR : R.IsPath := by
      rw [Walk.isPath_def]
      simp only [R, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, List.nodup_nil, not_false_eq_true, and_true]
      exact fun h ↦ hvA (h ▸ ha₁A)
    refine neighbor_adj_C_cycle_absurd ht hcyc hA hSB_sub hSB_card hAC_disj hAB_disj hCB_disj
      hvA hvC hvB hC_cl hA_adj hc_in hc_out hc_ne hvc_in ha₁A (Finset.mem_of_mem_erase ha₂')
      (Finset.ne_of_mem_erase ha₂') hR (by simp [R]) fun z hz ↦ ?_
    simp only [R, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hz
    rcases hz with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl)]

private lemma neighbor_not_C_cycle_absurd {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {t : ℕ} (ht : 3 ≤ t)
    (hcyc : G.IsLongCycleFree (2 * t + 2)) {v w₀ : V}
    {A C B SB : Finset V} (hA : A.card = t) (hSB_B0 : SB ⊆ B.erase w₀) (hSB_card : SB.card = t - 2)
    (hAC_disj : Disjoint A C) (hAB_disj : Disjoint A B) (hCB_disj : Disjoint C B)
    (hvA : v ∉ A) (hvC : v ∉ C) (hvB : v ∉ B)
    (hC_cl : G.IsClique (C : Set V)) (hA_adj : ∀ a ∈ A, ∀ u ∈ C ∪ B, G.Adj a u)
    {c₁ c₂ a₁ a₂ a_t : V} (hc₁C : c₁ ∈ C) (hc₂C : c₂ ∈ C) (hc₁₂ : c₁ ≠ c₂)
    (hw₀B : w₀ ∈ B) (hvw₀ : G.Adj v w₀)
    (ha₁A : a₁ ∈ A) (ha₂SA : a₂ ∈ A.erase a₁) (ha_tSA : a_t ∈ A.erase a₁) (ha₂t : a₂ ≠ a_t)
    {R : G.Walk v a_t} (hR : R.IsPath) (hRlen : 1 ≤ R.length)
    (hRsupp : ∀ z ∈ R.support, z = v ∨ z = a_t ∨ (z ∈ B ∧ z ∉ SB ∧ z ≠ w₀)) : False := by
  have hadj_AB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b :=
    fun a ha b hb ↦ hA_adj a ha b (Finset.mem_union_right _ hb)
  have hadj_AC : ∀ a ∈ A, ∀ c ∈ C, G.Adj a c :=
    fun a ha c hc ↦ hA_adj a ha c (Finset.mem_union_left _ hc)
  have hAC_ne : ∀ a ∈ A, ∀ c ∈ C, a ≠ c :=
    fun a ha c hc h ↦ Finset.disjoint_left.mp hAC_disj ha (h ▸ hc)
  have hAB_ne : ∀ a ∈ A, ∀ b ∈ B, a ≠ b :=
    fun a ha b hb h ↦ Finset.disjoint_left.mp hAB_disj ha (h ▸ hb)
  have hCB_ne : ∀ c ∈ C, ∀ b ∈ B, c ≠ b :=
    fun c hc b hb h ↦ Finset.disjoint_left.mp hCB_disj hc (h ▸ hb)
  have hSB_B : SB ⊆ B := hSB_B0.trans (Finset.erase_subset w₀ B)
  have ha₂A : a₂ ∈ A := Finset.erase_subset a₁ A ha₂SA
  have ha_tA : a_t ∈ A := Finset.erase_subset a₁ A ha_tSA
  have ha₂₁ : a₂ ≠ a₁ := Finset.ne_of_mem_erase ha₂SA
  have ha_t₁ : a_t ≠ a₁ := Finset.ne_of_mem_erase ha_tSA
  have ha_tv : a_t ≠ v := fun h ↦ hvA (h ▸ ha_tA)
  obtain ⟨P, hP, hPlen, hPsupp⟩ := exists_alternating_path_finset hAB_disj hadj_AB
    (Finset.erase_subset a₁ A) hSB_B (by
      rw [Finset.card_erase_of_mem ha₁A, hA, hSB_card]; omega) ha₂SA ha_tSA ha₂t
  let Q₀ : G.Walk a₂ v :=
    Walk.cons (hadj_AC a₂ ha₂A c₂ hc₂C)
      (Walk.cons (hC_cl hc₂C hc₁C hc₁₂.symm)
        (Walk.cons (hadj_AC a₁ ha₁A c₁ hc₁C).symm
          (Walk.cons (hadj_AB a₁ ha₁A w₀ hw₀B) (Walk.cons hvw₀.symm .nil))))
  have hQ₀ : Q₀.IsPath := by
    rw [Walk.isPath_def]
    simp only [Q₀, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, List.nodup_nil, not_or, not_false_eq_true, and_true]
    exact ⟨⟨hAC_ne _ ha₂A _ hc₂C, hAC_ne _ ha₂A _ hc₁C, ha₂₁,
        hAB_ne _ ha₂A _ hw₀B, fun h ↦ hvA (h ▸ ha₂A)⟩,
      ⟨hc₁₂.symm, (hAC_ne _ ha₁A _ hc₂C).symm, hCB_ne _ hc₂C _ hw₀B, fun h ↦ hvC (h ▸ hc₂C)⟩,
      ⟨(hAC_ne _ ha₁A _ hc₁C).symm, hCB_ne _ hc₁C _ hw₀B, fun h ↦ hvC (h ▸ hc₁C)⟩,
      ⟨hAB_ne _ ha₁A _ hw₀B, fun h ↦ hvA (h ▸ ha₁A)⟩, fun h ↦ hvB (h ▸ hw₀B)⟩
  have hQ : (Q₀.append R).IsPath := isPath_append_disjoint hQ₀ hR fun z hzQ₀ hzR ↦ by
    simp only [Q₀, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hzQ₀
    rcases hRsupp z hzR with rfl | hz | ⟨hzB, _, hzw₀⟩
    · rfl
    · rcases hzQ₀ with h | h | h | h | h | h
      · exact absurd (hz ▸ h) ha₂t.symm
      · exact absurd (hz ▸ h) (hAC_ne _ ha_tA _ hc₂C)
      · exact absurd (hz ▸ h) (hAC_ne _ ha_tA _ hc₁C)
      · exact absurd (hz ▸ h) ha_t₁
      · exact absurd (hz ▸ h) (hAB_ne _ ha_tA _ hw₀B)
      · exact absurd (hz ▸ h) ha_tv
    · rcases hzQ₀ with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hzB (fun h ↦ hAB_ne _ ha₂A _ h rfl)
      · exact absurd hzB (fun h ↦ hCB_ne _ hc₂C _ h rfl)
      · exact absurd hzB (fun h ↦ hCB_ne _ hc₁C _ h rfl)
      · exact absurd hzB (fun h ↦ hAB_ne _ ha₁A _ h rfl)
      · exact absurd rfl hzw₀
      · exact absurd hzB hvB
  refine isLongCycle_of_alt_path hcyc ha₂t hP hQ hPsupp (fun z hzQ hzAB ↦ ?_)
    (by rw [Walk.length_append, hPlen]; have : Q₀.length = 5 := rfl; omega) (by omega)
  rw [Walk.support_append, List.mem_append] at hzQ
  rcases hzQ with hz0 | hz1
  · simp only [Q₀, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hz0
    rcases hz0 with rfl | hz | hz | hz | hz | hz
    · exact Or.inl rfl
    · exact absurd (hz ▸ hzAB) (by
        rintro (h | h)
        · exact hAC_ne _ (Finset.erase_subset _ _ h) _ hc₂C rfl
        · exact hCB_ne _ hc₂C _ (hSB_B h) rfl)
    · exact absurd (hz ▸ hzAB) (by
        rintro (h | h)
        · exact hAC_ne _ (Finset.erase_subset _ _ h) _ hc₁C rfl
        · exact hCB_ne _ hc₁C _ (hSB_B h) rfl)
    · exact absurd (hz ▸ hzAB) (by
        rintro (h | h)
        · exact Finset.notMem_erase a₁ A h
        · exact hAB_ne _ ha₁A _ (hSB_B h) rfl)
    · exact absurd (hz ▸ hzAB) (by
        rintro (h | h)
        · exact hAB_ne _ (Finset.erase_subset _ _ h) _ hw₀B rfl
        · exact Finset.notMem_erase w₀ B (hSB_B0 h))
    · exact absurd (hz ▸ hzAB) (by
        rintro (h | h)
        · exact hvA (Finset.erase_subset _ _ h)
        · exact hvB (hSB_B h))
  · rcases hRsupp z (List.mem_of_mem_tail hz1) with hz | rfl | ⟨hzB, hzSB, _⟩
    · exact absurd (hz ▸ hzAB) (by
        rintro (h | h)
        · exact hvA (Finset.erase_subset _ _ h)
        · exact hvB (hSB_B h))
    · exact Or.inr rfl
    · exact absurd hzAB (by
        rintro (h | h)
        · exact hAB_ne _ (Finset.erase_subset _ _ h) _ hzB rfl
        · exact hzSB h)

private lemma neighbor_not_C_absurd {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 3 ≤ t)
    (hcyc : G.IsLongCycleFree (2 * t + 2)) {v : V} (hdeg : G.degree v = t)
    {A C B : Finset V} (hA : A.card = t) (hC : C.card = 2) (hBt : t ≤ B.card)
    (hAC_disj : Disjoint A C) (hAB_disj : Disjoint A B) (hCB_disj : Disjoint C B)
    (hvA : v ∉ A) (hvC : v ∉ C) (hvB : v ∉ B)
    (hC_cl : G.IsClique (C : Set V)) (hA_adj : ∀ a ∈ A, ∀ u ∈ C ∪ B, G.Adj a u)
    (huni : A ∪ C ∪ B = Finset.univ.erase v)
    (hC_nb : ∀ c ∈ C, ¬ G.Adj v c) {w₀ : V} (hw₀B : w₀ ∈ B) (hvw₀ : G.Adj v w₀) : False := by
  have hadj_AB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b :=
    fun a ha b hb ↦ hA_adj a ha b (Finset.mem_union_right _ hb)
  have hAB_ne : ∀ a ∈ A, ∀ b ∈ B, a ≠ b :=
    fun a ha b hb h ↦ Finset.disjoint_left.mp hAB_disj ha (h ▸ hb)
  obtain ⟨c₁, c₂, hc₁₂, hCeq⟩ := Finset.card_eq_two.mp hC
  have hc₁C : c₁ ∈ C := hCeq ▸ Finset.mem_insert_self c₁ {c₂}
  have hc₂C : c₂ ∈ C := hCeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c₂)
  by_cases hA_nb : ∃ a_t ∈ A, G.Adj v a_t
  · obtain ⟨a_t, ha_tA, hva_t⟩ := hA_nb
    obtain ⟨SB, hSB_sub, hSB_card⟩ := Finset.exists_subset_card_eq
      (by rw [Finset.card_erase_of_mem hw₀B]; omega : t - 2 ≤ (B.erase w₀).card)
    obtain ⟨a₁, ha₁'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha_tA, hA]; omega)
    have ha₁A : a₁ ∈ A := Finset.mem_of_mem_erase ha₁'
    have ha_tSA : a_t ∈ A.erase a₁ :=
      Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase ha₁').symm, ha_tA⟩
    obtain ⟨a₂, ha₂'⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem ha_tSA, Finset.card_erase_of_mem ha₁A, hA]; omega)
    let R : G.Walk v a_t := Walk.cons hva_t .nil
    have hR : R.IsPath := by
      rw [Walk.isPath_def]
      simp only [R, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, List.nodup_nil, not_false_eq_true, and_true]
      exact fun h ↦ hvA (h ▸ ha_tA)
    refine neighbor_not_C_cycle_absurd ht hcyc hA hSB_sub hSB_card hAC_disj hAB_disj hCB_disj
      hvA hvC hvB hC_cl hA_adj hc₁C hc₂C hc₁₂ hw₀B hvw₀ ha₁A (Finset.mem_of_mem_erase ha₂')
      ha_tSA (Finset.ne_of_mem_erase ha₂') hR (by simp [R]) fun z hz ↦ ?_
    simp only [R, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hz
    rcases hz with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl)]
  · push Not at hA_nb
    have hN_sub_B : G.neighborFinset v ⊆ B := fun u hu ↦ by
      rw [mem_neighborFinset] at hu
      have hmem : u ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hu.ne', Finset.mem_univ _⟩
      rw [← huni, Finset.mem_union, Finset.mem_union] at hmem
      rcases hmem with (huA | huC) | huB
      · exact absurd hu (hA_nb u huA)
      · exact absurd hu (hC_nb u huC)
      · exact huB
    obtain ⟨w₂, hw₂'⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem ((mem_neighborFinset G v w₀).mpr hvw₀),
        card_neighborFinset_eq_degree, hdeg]; omega)
    have hw₂B : w₂ ∈ B := hN_sub_B (Finset.mem_of_mem_erase hw₂')
    have hw₂₀ : w₂ ≠ w₀ := Finset.ne_of_mem_erase hw₂'
    have hvw₂ : G.Adj v w₂ := (mem_neighborFinset G v w₂).mp (Finset.mem_of_mem_erase hw₂')
    have hBew2 : t - 2 ≤ ((B.erase w₀).erase w₂).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw₂₀, hw₂B⟩),
        Finset.card_erase_of_mem hw₀B]
      omega
    obtain ⟨SB, hSB_sub, hSB_card⟩ := Finset.exists_subset_card_eq hBew2
    obtain ⟨a₁, ha₁A⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    obtain ⟨a₂, ha₂SA⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha₁A, hA]; omega)
    obtain ⟨a_t, ha_t'⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem ha₂SA, Finset.card_erase_of_mem ha₁A, hA]; omega)
    have ha_tSA : a_t ∈ A.erase a₁ := Finset.mem_of_mem_erase ha_t'
    have ha_tA : a_t ∈ A := Finset.erase_subset a₁ A ha_tSA
    let R : G.Walk v a_t := Walk.cons hvw₂ (Walk.cons (hadj_AB a_t ha_tA w₂ hw₂B).symm .nil)
    have hR : R.IsPath := by
      rw [Walk.isPath_def]
      simp only [R, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, List.nodup_nil, not_or, not_false_eq_true, and_true]
      exact ⟨⟨fun h ↦ hvB (h ▸ hw₂B), fun h ↦ hvA (h ▸ ha_tA)⟩,
        (hAB_ne a_t ha_tA w₂ hw₂B).symm⟩
    refine neighbor_not_C_cycle_absurd ht hcyc hA (hSB_sub.trans (Finset.erase_subset w₂ _))
      hSB_card hAC_disj hAB_disj hCB_disj hvA hvC hvB hC_cl hA_adj hc₁C hc₂C hc₁₂ hw₀B hvw₀
      ha₁A ha₂SA ha_tSA (Finset.ne_of_mem_erase ha_t').symm hR (by simp [R]) fun z hz ↦ ?_
    simp only [R, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hz
    rcases hz with rfl | hz | rfl
    · exact Or.inl rfl
    · exact Or.inr
        (Or.inr ⟨hz ▸ hw₂B, fun h ↦ Finset.notMem_erase w₂ _ (hSB_sub (hz ▸ h)), hz ▸ hw₂₀⟩)
    · exact Or.inr (Or.inl rfl)

private lemma case_t_neighbor_eq_A {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 3 ≤ t)
    (hcyc : G.IsLongCycleFree (2 * t + 2)) {v : V} (hdeg : G.degree v = t)
    {A C B : Finset V} (hA : A.card = t) (hC : C.card = 2) (hBt : t ≤ B.card)
    (hAC_disj : Disjoint A C) (hAB_disj : Disjoint A B) (hCB_disj : Disjoint C B)
    (hvA : v ∉ A) (hvC : v ∉ C) (hvB : v ∉ B)
    (hC_cl : G.IsClique (C : Set V))
    (hA_adj : ∀ a ∈ A, ∀ u ∈ C ∪ B, G.Adj a u)
    (huni : A ∪ C ∪ B = Finset.univ.erase v) :
    G.neighborFinset v = A := by
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [card_neighborFinset_eq_degree, hdeg, hA])
  intro w₀ hw₀
  by_contra hw₀A
  by_cases hC_nb : ∃ c ∈ C, G.Adj v c
  · obtain ⟨c, hcC, hvc⟩ := hC_nb
    exact False.elim (neighbor_adj_C_absurd ht hcyc hdeg hA hC hBt hAC_disj hAB_disj hCB_disj
      hvA hvC hvB hC_cl hA_adj huni hcC hvc)
  · push Not at hC_nb
    have hvw₀ : G.Adj v w₀ := (mem_neighborFinset G v w₀).mp hw₀
    have hw₀B : w₀ ∈ B := by
      have hmem : w₀ ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hvw₀.ne', Finset.mem_univ _⟩
      rw [← huni, Finset.mem_union, Finset.mem_union] at hmem
      rcases hmem with (h | h) | h
      · exact absurd h hw₀A
      · exact absurd hvw₀ (hC_nb w₀ h)
      · exact h
    exact False.elim (neighbor_not_C_absurd ht hcyc hdeg hA hC hBt hAC_disj hAB_disj hCB_disj
      hvA hvC hvB hC_cl hA_adj huni hC_nb hw₀B hvw₀)

/-- Subcase `a = t` (`t ≥ 3`, `k = 2 * t + 2`): if `G` is `2`-connected, `C_{≥ 2*t+2}`-free,
edge-maximal, with `(G.alphaCore t).card = t + 2` and `G.edgeFinset.card =
extremalCliqueCount (Fintype.card V) (2 * t + 2) t 2`, then
`G ≃g extremalSplitGraph (Fintype.card V) (2 * t + 2) t`. -/
theorem kopylov_woodall_eq_subcase_t {t : ℕ} (ht : 3 ≤ t) :
    ∀ (d : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} [DecidableRel G.Adj],
      Fintype.card V = 2 * t + 2 + d →
      G.IsVertexConnected 2 →
      G.IsLongCycleFree (2 * t + 2) →
      G.IsClique (G.alphaCore t : Set V) →
      (G.alphaCore t).card = t + 2 →
      G.edgeFinset.card = extremalCliqueCount (Fintype.card V) (2 * t + 2) t 2 →
      (∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
        ∃ p : G.Walk u v, p.IsPath ∧ 2 * t + 1 ≤ p.length) →
      Nonempty (G ≃g extremalSplitGraph (Fintype.card V) (2 * t + 2) t) := by
  intro d
  induction d with
  | zero =>
    intro V _ _ G _ hcard h2 hcyc hcl hHcard heq hmax
    exact case_t_base ht hcard h2 hcyc hcl hHcard heq hmax
  | succ d ih =>
    intro V _ _ G _ hcard h2 hcyc hcl hHcard heq hmax
    set H := G.alphaCore t
    have hne_univ : Finset.univ ≠ H := fun h ↦ by
      have := congrArg Finset.card h
      rw [Finset.card_univ, hcard, hHcard] at this
      omega
    obtain ⟨v, _, hvH, hdeg_le⟩ := exists_peel_of_alphaCore (Finset.subset_univ H) hne_univ
    rw [Finset.inter_univ, card_neighborFinset_eq_degree] at hdeg_le
    let V' := ({v}ᶜ : Set V)
    let G' := G.induce V'
    have hcard' : Fintype.card V' = 2 * t + 2 + d := by rw [card_compl_singleton, hcard]; omega
    have hsubH : ∀ x ∈ H, x ∈ V' := fun x hx hxv ↦ hvH (Set.mem_singleton_iff.mp hxv ▸ hx)
    have hle' : G'.edgeFinset.card ≤
        H.card.choose 2 + (Fintype.card V' - H.card) * t :=
      card_edgeFinset_induce_le_of_alphaCore_subset G V' hsubH
    rw [hHcard, hcard', show 2 * t + 2 + d - (t + 2) = t + d by omega] at hle'
    have hcomp' : G.edgeFinset.card = G'.edgeFinset.card + G.degree v :=
      card_edgeFinset_induce_compl G v
    have heq_sum : G.edgeFinset.card = (t + 2).choose 2 + (t + d) * t + t := by
      rw [heq, extremalCliqueCount_two_t, hcard, show 2 * t + 2 + (d + 1) - (t + 2) =
        (t + d) + 1 by omega]
      ring
    have hdeg_eq : G.degree v = t := by omega
    have heq'_num : G'.edgeFinset.card = (t + 2).choose 2 + (t + d) * t := by omega
    have heq' : G'.edgeFinset.card = extremalCliqueCount (Fintype.card V') (2 * t + 2) t 2 := by
      rw [extremalCliqueCount_two_t, hcard', show 2 * t + 2 + d - (t + 2) = t + d by omega]
      exact heq'_num
    have himg : (G'.alphaCore t).image Subtype.val = H := alphaCore_induce_eq_of_subset G V' hsubH
    have hH'card : (G'.alphaCore t).card = t + 2 := by
      rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg, hHcard]
    have hcl' : G'.IsClique (G'.alphaCore t : Set V') := fun x hx y hy hxy ↦ by
      have hxH : x.1 ∈ H := himg ▸ Finset.mem_image_of_mem _ hx
      have hyH : y.1 ∈ H := himg ▸ Finset.mem_image_of_mem _ hy
      exact hcl hxH hyH (Subtype.val_injective.ne hxy)
    have hcyc' : G'.IsLongCycleFree (2 * t + 2) := hcyc.induce V'
    have hcard_coe : 2 * t + 2 ≤ Fintype.card ({v}ᶜ : Set V) := by
      change 2 * t + 2 ≤ Fintype.card V'
      omega
    have heq_coe : (G.induce ({v}ᶜ : Set V)).edgeFinset.card =
        (t + 2).choose 2 + (Fintype.card ({v}ᶜ : Set V) - (t + 2)) * t := by
      change G'.edgeFinset.card = (t + 2).choose 2 + (Fintype.card V' - (t + 2)) * t
      rw [hcard', show 2 * t + 2 + d - (t + 2) = t + d by omega]
      exact heq'_num
    have h2' : G'.IsVertexConnected 2 :=
      case_t_induce_isVertexConnected_two ht h2 hcard_coe hH'card hcl' heq_coe
    have hmax' := case_t_induce_maximal ht (by omega) h2' hcyc' hH'card
      (by rw [hcard', show 2 * t + 2 + d - (t + 2) = t + d by omega]; exact heq'_num)
    obtain ⟨e'⟩ := ih hcard' h2' hcyc' hcl' hH'card heq' hmax'
    obtain ⟨A, C, B, hA, hC, hB, hAC_disj, hACB_disj, hCB_disj, hvA, hvC, hvB,
        hAC_cl, hA_adj, hG'_adj, huni⟩ :=
      pullback_extremalSplitGraph (by omega : 2 * t ≤ 2 * t + 2) (by rw [hcard']; omega) e'
    have hAB_disj : Disjoint A B := (Finset.disjoint_union_right.mp hACB_disj).2
    have hC_cl : G.IsClique (C : Set V) := fun x hx y hy hxy ↦
      hAC_cl (Set.mem_union_right (A : Set V) hx) (Set.mem_union_right (A : Set V) hy) hxy
    have hBt : t ≤ B.card := by rw [hB, hcard']; omega
    have hN_eq : G.neighborFinset v = A := case_t_neighbor_eq_A ht hcyc hdeg_eq hA
      (by omega : C.card = 2) hBt hAC_disj hAB_disj hCB_disj hvA hvC hvB hC_cl hA_adj huni
    have hadj_all : ∀ x y, G.Adj x y → x ∈ A ∨ y ∈ A ∨ (x ∈ C ∧ y ∈ C) := fun x y hxy ↦ by
      by_cases hxv : x = v
      · subst hxv; exact Or.inr (Or.inl (hN_eq ▸ (mem_neighborFinset G x y).mpr hxy))
      · by_cases hyv : y = v
        · subst hyv; exact Or.inl (hN_eq ▸ (mem_neighborFinset G y x).mpr hxy.symm)
        · exact hG'_adj x y hxv hyv hxy
    exact exists_iso_extremalSplitGraph_of_edge_eq (by omega) (by omega) hAC_disj hA hC hadj_all heq

end Papers.arxiv_2412_18853
