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
# Kopylov–Woodall Equality Characterization: Subcase `H = ∅`

This module formalizes the extremal equality subcase `H = ∅` (`t ≥ 2`, `k = 2 * t + 1`) of the
Kopylov–Woodall theorem from `arXiv:2412.18853v1`: any `2`-connected `C_{≥ 2*t+1}`-free
edge-maximal graph whose `t`-core is empty and whose edge count equals
`extremalCliqueCount n (2 * t + 1) t 2` is isomorphic to `extremalSplitGraph n (2 * t + 1) t`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2412_18853

open SimpleGraph Finset

private lemma extremalCliqueCount_odd_t {n t : ℕ} (hn : t + 1 ≤ n) :
    extremalCliqueCount n (2 * t + 1) t 2 + t.choose 2 = (n - 1) * t := by
  rw [extremalCliqueCount_two, show 2 * t + 1 - t = t + 1 by omega]
  have h1 := two_mul_choose_two (t + 1)
  have h2 := two_mul_choose_two t
  have hc : (t + 1).choose 2 + t.choose 2 = t * t := by
    have hmul : (t + 1) * (t + 1 - 1) + t * (t - 1) = 2 * (t * t) := by
      rcases t with _ | t
      · simp
      · have hs : t + 1 - 1 = t := Nat.add_sub_cancel t 1
        have hs1 : t + 1 + 1 - 1 = t + 1 := Nat.add_sub_cancel (t + 1) 1
        rw [hs, hs1]; ring
    omega
  have hsum : t * t + (n - (t + 1)) * t = (n - 1) * t := by
    calc t * t + (n - (t + 1)) * t
        = (t + (n - (t + 1))) * t := by rw [Nat.add_mul]
      _ = (n - 1) * t := by rw [show t + (n - (t + 1)) = n - 1 by omega]
  omega

private lemma min_degree_ge_t_of_empty_alphaCore {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t)
    (hn : 2 * t + 1 ≤ Fintype.card V) (hempty : G.alphaCore t = ∅)
    (heq : G.edgeFinset.card = extremalCliqueCount (Fintype.card V) (2 * t + 1) t 2) :
    ∀ w : V, t ≤ G.degree w := by
  intro w
  let V' := ({w}ᶜ : Set V)
  let Gw := G.induce V'
  have hempty' : Gw.alphaCore t = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    have hxG := alphaCore_induce_subset G V' t x hx
    rw [hempty] at hxG
    exact Finset.notMem_empty _ hxG
  have hcV' : Fintype.card V' = Fintype.card V - 1 := card_compl_singleton w
  have hle_peel := card_cliqueFinset_le_of_alphaCore_eq_empty Gw (α := t) (r := 2) (by omega)
    hempty' (by rw [hcV']; omega)
  rw [← card_edgeFinset_eq_card_cliqueFinset_two, hcV',
    show (2 - 1 : ℕ) = 1 by rfl, Nat.choose_one_right] at hle_peel
  have hodd := extremalCliqueCount_odd_t (n := Fintype.card V) (t := t) (by omega)
  rw [← heq] at hodd
  have h2c := two_mul_choose_two t
  have hmul : t * (t - 1) + (Fintype.card V - 1 - t) * t + t = (Fintype.card V - 1) * t := by
    have h1 : t * (t - 1) = (t - 1) * t := Nat.mul_comm _ _
    have h2 : (t - 1) + (Fintype.card V - 1 - t) + 1 = Fintype.card V - 1 := by omega
    calc t * (t - 1) + (Fintype.card V - 1 - t) * t + t
        = (t - 1) * t + (Fintype.card V - 1 - t) * t + 1 * t := by rw [h1, one_mul]
      _ = ((t - 1) + (Fintype.card V - 1 - t) + 1) * t := by rw [Nat.add_mul, Nat.add_mul]
      _ = (Fintype.card V - 1) * t := by rw [h2]
  have hcomp := card_edgeFinset_induce_compl G w
  change G.edgeFinset.card = Gw.edgeFinset.card + G.degree w at hcomp
  omega

private lemma case_empty_base {t : ℕ} (ht : 2 ≤ t) {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = 2 * t + 1)
    (h2 : G.IsVertexConnected 2) (hcyc : G.IsLongCycleFree (2 * t + 1))
    (hempty : G.alphaCore t = ∅)
    (heq : G.edgeFinset.card = extremalCliqueCount (Fintype.card V) (2 * t + 1) t 2)
    (hmax : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      ∃ p : G.Walk u v, p.IsPath ∧ 2 * t ≤ p.length) :
    Nonempty (G ≃g extremalSplitGraph (Fintype.card V) (2 * t + 1) t) := by
  have hdeg_ge : ∀ w : V, t ≤ G.degree w :=
    min_degree_ge_t_of_empty_alphaCore ht (by omega) hempty heq
  have hdeg_sum : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → G.degree u + G.degree v ≤ 2 * t :=
    fun _ _ huv hadj ↦ degree_add_degree_le_of_not_adj (by omega) hcard h2 hcyc hmax huv hadj
  let A : Finset V := Finset.univ.filter fun x : V ↦ t + 1 ≤ G.degree x
  have hA_adj_all : ∀ x ∈ A, ∀ y : V, x ≠ y → G.Adj x y := fun x hx y hxy ↦ by
    by_contra hadj
    have hsum := hdeg_sum hxy hadj
    have hxdeg : t + 1 ≤ G.degree x := (Finset.mem_filter.mp hx).2
    have hydeg := hdeg_ge y
    omega
  have hA_deg : ∀ x ∈ A, G.degree x = 2 * t := fun x hx ↦ by
    have hEq : G.neighborFinset x = Finset.univ.erase x := by
      ext y; simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h ↦ h.ne', fun h ↦ hA_adj_all x hx y h.symm⟩
    rw [← card_neighborFinset_eq_degree, hEq, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ, hcard]
    omega
  have hnotA_deg : ∀ v, v ∉ A → G.degree v = t := fun v hv ↦ by
    have hv_lt : G.degree v < t + 1 :=
      Nat.lt_of_not_ge fun hge ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
    have hge := hdeg_ge v
    omega
  have hsum_deg : 2 * G.edgeFinset.card = (2 * t + 1 + A.card) * t := by
    rw [two_mul_card_edgeFinset_eq_sum_degree, ← Finset.sum_sdiff (Finset.subset_univ A)]
    have hs1 : ∑ v ∈ Finset.univ \ A, G.degree v = (Finset.univ \ A).card * t := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun v hv ↦ hnotA_deg v (Finset.mem_sdiff.mp hv).2
    have hs2 : ∑ v ∈ A, G.degree v = A.card * (2 * t) := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun x hx ↦ hA_deg x hx
    have hc_diff : (Finset.univ \ A).card = 2 * t + 1 - A.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard]
    have hA_le : A.card ≤ 2 * t + 1 := by
      simpa [hcard] using Finset.card_le_univ A
    rw [hs1, hs2, hc_diff]
    calc (2 * t + 1 - A.card) * t + A.card * (2 * t)
        = (2 * t + 1 - A.card) * t + (2 * A.card) * t := by ring
      _ = (2 * t + 1 - A.card + 2 * A.card) * t := by rw [Nat.add_mul]
      _ = (2 * t + 1 + A.card) * t := by rw [show 2 * t + 1 - A.card + 2 * A.card =
          2 * t + 1 + A.card by omega]
  have h2e : 2 * G.edgeFinset.card = (3 * t + 1) * t := by
    have hodd := extremalCliqueCount_odd_t (n := Fintype.card V) (t := t) (by omega)
    rw [← heq, hcard] at hodd
    have h2c := two_mul_choose_two t
    have hmul : t * (t - 1) + (3 * t + 1) * t = 2 * ((2 * t + 1 - 1) * t) := by
      calc t * (t - 1) + (3 * t + 1) * t
          = (t - 1) * t + (3 * t + 1) * t := by rw [Nat.mul_comm]
        _ = (t - 1 + 3 * t + 1) * t := by ring
        _ = 4 * t * t := by rw [show t - 1 + 3 * t + 1 = 4 * t by omega]
        _ = 2 * ((2 * t + 1 - 1) * t) := by
          rw [show 2 * t + 1 - 1 = 2 * t by omega]; ring
    omega
  have hA_card : A.card = t := by
    have hmul_eq : (2 * t + 1 + A.card) * t = (3 * t + 1) * t := by omega
    have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < t) hmul_eq
    omega
  have hrest_pos : 0 < (Finset.univ \ A).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard, hA_card]
    omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hrest_pos
  have hcA : c ∉ A := (Finset.mem_sdiff.mp hc).2
  let C : Finset V := {c}
  have hAC_disj : Disjoint A C := Finset.disjoint_singleton_right.mpr hcA
  have hC_card : C.card = 2 * t + 1 - 2 * t := by simp [C]
  have hnotA_nbr : ∀ v, v ∉ A → G.neighborFinset v = A := fun v hv ↦ by
    refine (Finset.eq_of_subset_of_card_le (fun a ha ↦ ?_) ?_).symm
    · exact (mem_neighborFinset G v a).mpr (hA_adj_all a ha v (fun h ↦ hv (h ▸ ha))).symm
    · rw [card_neighborFinset_eq_degree, hnotA_deg v hv, hA_card]
  have hadj_split : ∀ u v, G.Adj u v → u ∈ A ∨ v ∈ A ∨ (u ∈ C ∧ v ∈ C) := fun u v huv ↦ by
    by_cases huA : u ∈ A
    · exact Or.inl huA
    · have hvN : v ∈ G.neighborFinset u := (mem_neighborFinset G u v).mpr huv
      rw [hnotA_nbr u huA] at hvN
      exact Or.inr (Or.inl hvN)
  exact exists_iso_extremalSplitGraph_of_edge_eq (by omega) (by omega) hAC_disj hA_card hC_card
    hadj_split heq

private lemma empty_core_cut_bound {W : Type*} [DecidableEq W]
    {G' : SimpleGraph W} [DecidableRel G'.Adj] {t : ℕ} (ht : 2 ≤ t)
    (S : Finset W) (hSt : t ≤ S.card) (hempty : (G'.induce (S : Set W)).alphaCore t = ∅) :
    (G'.induce (S : Set W)).edgeFinset.card + t.choose 2 ≤ (S.card - 1) * t := by
  have hcS : Fintype.card (S : Set W) = S.card := Fintype.card_coe S
  have hle : (G'.induce (S : Set W)).edgeFinset.card ≤ t.choose 2 + (S.card - t) * t := by
    rw [card_edgeFinset_eq_card_cliqueFinset_two]
    have h := card_cliqueFinset_le_of_alphaCore_eq_empty (G'.induce (S : Set W))
      (α := t) (r := 2) (by omega) hempty (by rw [hcS]; exact hSt)
    rw [hcS, show (2 - 1 : ℕ) = 1 by rfl, Nat.choose_one_right] at h
    exact h
  have h2c := two_mul_choose_two t
  have hmul : t * (t - 1) + (S.card - t) * t = (S.card - 1) * t := by
    have h1 : t * (t - 1) = (t - 1) * t := Nat.mul_comm _ _
    rw [h1, ← Nat.add_mul, show t - 1 + (S.card - t) = S.card - 1 by omega]
  omega

private lemma empty_cut_partition_absurd {W : Type*} [Fintype W] [DecidableEq W]
    {G' : SimpleGraph W} [DecidableRel G'.Adj] {t : ℕ} (ht : 2 ≤ t)
    (hempty' : G'.alphaCore t = ∅)
    (heq_sum : G'.edgeFinset.card + t.choose 2 = (Fintype.card W - 1) * t)
    {A₁ A₂ : Finset W}
    (hsum_card : A₁.card + A₂.card = Fintype.card W + 1)
    (hA2 : 2 ≤ A₂.card) (htA1 : t < A₁.card)
    (hsplit : G'.edgeFinset.card =
      (G'.induce (A₁ : Set W)).edgeFinset.card + (G'.induce (A₂ : Set W)).edgeFinset.card) :
    False := by
  have hempty1 : (G'.induce (A₁ : Set W)).alphaCore t = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      have hxG := alphaCore_induce_subset G' (A₁ : Set W) t x hx
      rw [hempty'] at hxG; exact Finset.notMem_empty _ hxG
  have hempty2 : (G'.induce (A₂ : Set W)).alphaCore t = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      have hxG := alphaCore_induce_subset G' (A₂ : Set W) t x hx
      rw [hempty'] at hxG; exact Finset.notMem_empty _ hxG
  have hb1 := empty_core_cut_bound ht A₁ (by omega) hempty1
  have hb2 := empty_core_edge_bound_induce ht A₂ hA2 hempty2
  have hpos : 1 ≤ if 3 ≤ t then 2 else 1 := by split_ifs <;> omega
  have hmul : (A₁.card - 1) * t + (A₂.card - 1) * t = (Fintype.card W - 1) * t := by
    rw [← Nat.add_mul, show A₁.card - 1 + (A₂.card - 1) = Fintype.card W - 1 by omega]
  omega

private lemma case_empty_induce_isVertexConnected_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t)
    (h2 : G.IsVertexConnected 2) {v : V}
    (hcard' : 2 * t + 1 ≤ Fintype.card ({v}ᶜ : Set V))
    (hempty' : (G.induce ({v}ᶜ : Set V)).alphaCore t = ∅)
    (heq' : (G.induce ({v}ᶜ : Set V)).edgeFinset.card + t.choose 2 =
      (Fintype.card ({v}ᶜ : Set V) - 1) * t) :
    (G.induce ({v}ᶜ : Set V)).IsVertexConnected 2 := by
  let V' := ({v}ᶜ : Set V)
  let G' := G.induce V'
  have hcard'V : 2 * t + 1 ≤ Fintype.card V' := hcard'
  have hcard3 : 3 ≤ ENat.card V' := by
    rw [ENat.card_eq_coe_fintype_card]
    exact_mod_cast (by omega : 3 ≤ Fintype.card V')
  have hpre : G'.Preconnected := (isVertexConnected_iff.mp h2).2 (by simp)
  have hne : Nonempty V' := Fintype.card_pos_iff.mp (by omega)
  have hconn : G'.Connected := ⟨hpre⟩
  refine isVertexConnected_two_iff.mpr ⟨hcard3, hconn, fun c hc ↦ ?_⟩
  obtain ⟨A₁, A₂, huni, hint, hA1, hA2, hsplit, _⟩ := exists_cut_partition_of_isCutVertex hc
  have hsum_card : A₁.card + A₂.card = Fintype.card V' + 1 := by
    have h := Finset.card_union_add_card_inter A₁ A₂
    rw [huni, hint, Finset.card_univ, Finset.card_singleton] at h
    exact h.symm
  by_cases h1 : t < A₁.card
  · exact empty_cut_partition_absurd ht hempty' heq' hsum_card hA2 h1 hsplit
  · by_cases h2' : t < A₂.card
    · exact empty_cut_partition_absurd ht hempty' heq'
        (by rw [add_comm, hsum_card]) hA1 h2' (by rw [hsplit, add_comm])
    · have hsmall : ∀ S : Finset V', S.card ≤ t →
          2 * (G'.induce (S : Set V')).edgeFinset.card ≤ (S.card - 1) * t := fun S hSt ↦ by
        have hcS : Fintype.card (S : Set V') = S.card := Fintype.card_coe S
        have hle : ((G'.induce (S : Set V')).cliqueFinset 2).card ≤ S.card.choose 2 := by
          have hcl := card_cliqueFinsetOn_le (G'.induce (S : Set V')) Finset.univ 2
          rwa [card_cliqueFinsetOn_univ, Finset.card_univ, hcS] at hcl
        rw [← card_edgeFinset_eq_card_cliqueFinset_two] at hle
        have h2c := two_mul_choose_two S.card
        have hmul : S.card * (S.card - 1) ≤ (S.card - 1) * t := by
          rw [Nat.mul_comm S.card (S.card - 1)]
          exact Nat.mul_le_mul_left _ hSt
        omega
      have hb1 := hsmall A₁ (by omega)
      have hb2 := hsmall A₂ (by omega)
      have hmul : (A₁.card - 1) * t + (A₂.card - 1) * t = (Fintype.card V' - 1) * t := by
        rw [← Nat.add_mul, show A₁.card - 1 + (A₂.card - 1) = Fintype.card V' - 1 by omega]
      have h2c := two_mul_choose_two t
      have hlt : t * (t - 1) < (Fintype.card V' - 1) * t := by
        rw [Nat.mul_comm t (t - 1)]
        exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      omega

private lemma case_empty_induce_maximal {W : Type*} [Fintype W] [DecidableEq W]
    {G' : SimpleGraph W} [DecidableRel G'.Adj] {t : ℕ} (ht : 2 ≤ t)
    (hn' : 2 * t + 1 ≤ Fintype.card W)
    (h2' : G'.IsVertexConnected 2) (hcyc' : G'.IsLongCycleFree (2 * t + 1))
    (hempty' : G'.alphaCore t = ∅)
    (heq' : G'.edgeFinset.card + t.choose 2 = (Fintype.card W - 1) * t) :
    ∀ ⦃u v : W⦄, u ≠ v → ¬ G'.Adj u v →
      ∃ p : G'.Walk u v, p.IsPath ∧ 2 * t ≤ p.length := by
  obtain ⟨G'', hdec'', hG'G'', hcyc'', hmax''⟩ := exists_maximal_isLongCycleFree G' hcyc'
  have : DecidableRel G''.Adj := hdec''
  have h2'' : G''.IsVertexConnected 2 := h2'.mono hG'G''
  by_cases hH'' : G''.alphaCore t = ∅
  · have hG''_le : G''.edgeFinset.card ≤ G'.edgeFinset.card := by
      have hpeel := card_cliqueFinset_le_of_alphaCore_eq_empty G'' (α := t) (r := 2) (by omega)
        hH'' (by omega)
      rw [← card_edgeFinset_eq_card_cliqueFinset_two, show (2 - 1 : ℕ) = 1 by rfl,
        Nat.choose_one_right] at hpeel
      have h2c := two_mul_choose_two t
      have hmul : t * (t - 1) + (Fintype.card W - t) * t = (Fintype.card W - 1) * t := by
        have h1 : t * (t - 1) = (t - 1) * t := Nat.mul_comm _ _
        rw [h1, ← Nat.add_mul, show t - 1 + (Fintype.card W - t) = Fintype.card W - 1 by omega]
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
    intro u v huv hadj
    simpa [show 2 * t + 1 - 1 = 2 * t by omega] using hmax'' huv hadj
  · exfalso
    have hne'' : (G''.alphaCore t).Nonempty := Finset.nonempty_iff_ne_empty.mpr hH''
    set H'' := G''.alphaCore t
    have ht_eq : (2 * t + 1 - 1) / 2 = t := by omega
    have hcl'' : G''.IsClique (H'' : Set W) := by
      have h := isClique_alphaCore_of_maximal (by omega : 5 ≤ 2 * t + 1) h2'' hcyc'' hmax''
      rwa [ht_eq] at h
    have hbounds'' : t + 2 ≤ H''.card ∧ H''.card ≤ 2 * t - 1 := by
      have h := card_alphaCore_le_sub_two_of_maximal (by omega : 5 ≤ 2 * t + 1) hn' h2'' hcyc''
        hmax'' (by rwa [ht_eq])
      rw [ht_eq, show 2 * t + 1 - 2 = 2 * t - 1 by omega] at h
      exact h
    have hsub_core'' : G''.alphaCore (2 * t + 1 - H''.card) = H'' := by
      have h := alphaCore_sub_eq_of_maximal (by omega : 5 ≤ 2 * t + 1) hn' h2'' hcyc'' hmax''
        (by rwa [ht_eq])
      rwa [ht_eq] at h
    set δ := H''.card - (t + 1)
    have hδ_pos : 1 ≤ δ := by omega
    have hδ_le : δ ≤ t - 2 := by omega
    have hH''_eq : H''.card = t + 1 + δ := by omega
    have hG'_H'' : (G'.induce (H'' : Set W)).edgeFinset.card ≤ t.choose 2 + (δ + 1) * t := by
      have hempty_H : (G'.induce (H'' : Set W)).alphaCore t = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
          have hxG := alphaCore_induce_subset G' (H'' : Set W) t x hx
          rw [hempty'] at hxG; exact Finset.notMem_empty _ hxG
      have hcH'' : Fintype.card (H'' : Set W) = H''.card := Fintype.card_coe H''
      have hpeel := card_cliqueFinset_le_of_alphaCore_eq_empty (G'.induce (H'' : Set W))
        (α := t) (r := 2) (by omega) hempty_H (by rw [hcH'']; omega)
      rw [← card_edgeFinset_eq_card_cliqueFinset_two, hcH'',
        show (2 - 1 : ℕ) = 1 by rfl, Nat.choose_one_right,
        show H''.card - t = δ + 1 by omega] at hpeel
      exact hpeel
    have hG''_H'' : (G''.induce (H'' : Set W)).edgeFinset.card = H''.card.choose 2 :=
      card_edgeFinset_induce_of_isClique hcl''
    have hdiff := card_edgeFinset_induce_diff_le hG'G'' H''
    have hG''_le : G''.edgeFinset.card ≤
        H''.card.choose 2 + (Fintype.card W - H''.card) * (t - δ) := by
      have hpeel := card_cliqueFinset_le_of_alphaCore G'' (α := 2 * t + 1 - H''.card) (r := 2)
        (by omega)
      have hcl_le := card_cliqueFinsetOn_le G'' (G''.alphaCore (2 * t + 1 - H''.card)) 2
      rw [← card_edgeFinset_eq_card_cliqueFinset_two] at hpeel
      simp only [show (2 - 1 : ℕ) = 1 by rfl, Nat.choose_one_right, hsub_core''] at hpeel hcl_le
      have ha_eq : 2 * t + 1 - H''.card = t - δ := by omega
      rw [ha_eq] at hpeel
      omega
    set m := Fintype.card W - H''.card
    have hm_pos : 0 < m := by omega
    have hW_sub : Fintype.card W - 1 = m + t + δ := by omega
    have h2c := two_mul_choose_two t
    have hmul_lhs : (Fintype.card W - 1) * t = m * t + t * t + δ * t := by
      rw [hW_sub]; ring
    have hmul_rhs : t * (t - 1) + (δ + 1) * t = t * t + δ * t := by
      have ht1 : t = (t - 1) + 1 := by omega
      calc t * (t - 1) + (δ + 1) * t
          = t * (t - 1) + δ * t + t := by ring
        _ = t * (t - 1) + t + δ * t := by ring
        _ = ((t - 1) + 1) * t + δ * t := by rw [Nat.mul_comm t (t - 1), Nat.add_mul, one_mul]
        _ = t * t + δ * t := by rw [← ht1]
    have hmul_le : m * t ≤ m * (t - δ) := by
      rw [hG''_H''] at hdiff
      omega
    have hlt : m * (t - δ) < m * t := Nat.mul_lt_mul_of_pos_left (by omega) hm_pos
    omega

private lemma case_empty_neighbor_eq_A {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t)
    (hcyc : G.IsLongCycleFree (2 * t + 1)) {v : V} (hdeg : G.degree v = t)
    {A C B : Finset V} (hA : A.card = t) (hCB_card : t + 1 ≤ (C ∪ B).card)
    (hACB_disj : Disjoint A (C ∪ B)) (hvA : v ∉ A) (hvC : v ∉ C) (hvB : v ∉ B)
    (hA_adj : ∀ a ∈ A, ∀ u ∈ C ∪ B, G.Adj a u)
    (huni : A ∪ C ∪ B = Finset.univ.erase v) :
    G.neighborFinset v = A := by
  have hvCB : v ∉ C ∪ B := fun h ↦ (Finset.mem_union.mp h).elim hvC hvB
  have hdisj_ne : ∀ a ∈ A, ∀ u ∈ C ∪ B, a ≠ u :=
    fun a ha u hu h ↦ Finset.disjoint_left.mp hACB_disj ha (h ▸ hu)
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [card_neighborFinset_eq_degree, hdeg, hA])
  intro w₀ hw₀
  by_contra hw₀A
  have hvw₀ : G.Adj v w₀ := (mem_neighborFinset G v w₀).mp hw₀
  have hw₀CB : w₀ ∈ C ∪ B := by
    have hmem : w₀ ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hvw₀.ne', Finset.mem_univ _⟩
    rw [← huni, Finset.union_assoc, Finset.mem_union] at hmem
    exact hmem.resolve_left hw₀A
  by_cases hA_nb : ∃ a_t ∈ A, G.Adj v a_t
  · obtain ⟨a_t, ha_tA, hva_t⟩ := hA_nb
    obtain ⟨a₁, ha₁'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha_tA, hA]; omega)
    have ha₁A : a₁ ∈ A := Finset.mem_of_mem_erase ha₁'
    have ha₁t : a₁ ≠ a_t := Finset.ne_of_mem_erase ha₁'
    have hCB_er : t - 1 ≤ ((C ∪ B).erase w₀).card := by
      rw [Finset.card_erase_of_mem hw₀CB]; omega
    obtain ⟨SB, hSB_sub, hSB_card⟩ := Finset.exists_subset_card_eq hCB_er
    obtain ⟨P, hP, hPlen, hPsupp⟩ := exists_alternating_path_finset hACB_disj hA_adj
      Finset.Subset.rfl (hSB_sub.trans (Finset.erase_subset _ _))
      (by rw [hA, hSB_card]; omega) ha₁A ha_tA ha₁t
    let Q : G.Walk a₁ a_t :=
      Walk.cons (hA_adj a₁ ha₁A w₀ hw₀CB)
        (Walk.cons hvw₀.symm (Walk.cons hva_t .nil))
    have hQ : Q.IsPath := by
      rw [Walk.isPath_def]
      simp only [Q, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, List.nodup_nil, not_or, not_false_eq_true, and_true]
      exact ⟨⟨hdisj_ne _ ha₁A _ hw₀CB, fun h ↦ hvA (h ▸ ha₁A), ha₁t⟩,
        ⟨hvw₀.ne', hdisj_ne _ ha_tA _ hw₀CB |>.symm⟩, fun h ↦ hvA (h ▸ ha_tA)⟩
    have hw₀SB : w₀ ∉ SB := fun h ↦ Finset.notMem_erase w₀ (C ∪ B) (hSB_sub h)
    refine isLongCycle_of_alt_path hcyc ha₁t hP hQ hPsupp (fun z hzQ hzAB ↦ ?_)
      (by rw [hPlen]; have : Q.length = 3 := rfl; omega) (by omega)
    simp only [Q, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hzQ
    rcases hzQ with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hzAB (Or.elim · (fun h ↦ hdisj_ne _ h _ hw₀CB rfl) hw₀SB)
    · exact absurd hzAB (Or.elim · hvA fun h ↦ hvCB (Finset.erase_subset _ _ (hSB_sub h)))
    · exact Or.inr rfl
  · push Not at hA_nb
    have hN_sub : G.neighborFinset v ⊆ C ∪ B := fun u hu ↦ by
      rw [mem_neighborFinset] at hu
      have hmem : u ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hu.ne', Finset.mem_univ _⟩
      rw [← huni, Finset.union_assoc, Finset.mem_union] at hmem
      exact hmem.resolve_left fun huA ↦ hA_nb u huA hu
    obtain ⟨w₁, hw₁'⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem ((mem_neighborFinset G v w₀).mpr hvw₀),
        card_neighborFinset_eq_degree, hdeg]; omega)
    have hw₁CB : w₁ ∈ C ∪ B := hN_sub (Finset.mem_of_mem_erase hw₁')
    have hw₁₀ : w₁ ≠ w₀ := Finset.ne_of_mem_erase hw₁'
    have hvw₁ : G.Adj v w₁ := (mem_neighborFinset G v w₁).mp (Finset.mem_of_mem_erase hw₁')
    have hCB_er2 : t - 1 ≤ (((C ∪ B).erase w₀).erase w₁).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw₁₀, hw₁CB⟩),
        Finset.card_erase_of_mem hw₀CB]
      omega
    obtain ⟨SB, hSB_sub, hSB_card⟩ := Finset.exists_subset_card_eq hCB_er2
    obtain ⟨a₁, ha₁A⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    obtain ⟨a₂, ha₂'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha₁A, hA]; omega)
    have ha₂A : a₂ ∈ A := Finset.mem_of_mem_erase ha₂'
    have ha₁₂ : a₁ ≠ a₂ := (Finset.ne_of_mem_erase ha₂').symm
    obtain ⟨P, hP, hPlen, hPsupp⟩ := exists_alternating_path_finset hACB_disj hA_adj
      Finset.Subset.rfl (hSB_sub.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))
      (by rw [hA, hSB_card]; omega) ha₁A ha₂A ha₁₂
    let Q : G.Walk a₁ a₂ :=
      Walk.cons (hA_adj a₁ ha₁A w₀ hw₀CB)
        (Walk.cons hvw₀.symm (Walk.cons hvw₁ (Walk.cons (hA_adj a₂ ha₂A w₁ hw₁CB).symm .nil)))
    have hQ : Q.IsPath := by
      rw [Walk.isPath_def]
      simp only [Q, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, List.nodup_nil, not_or, not_false_eq_true, and_true]
      exact ⟨⟨hdisj_ne _ ha₁A _ hw₀CB, fun h ↦ hvA (h ▸ ha₁A),
          hdisj_ne _ ha₁A _ hw₁CB, ha₁₂⟩,
        ⟨hvw₀.ne', hw₁₀.symm, (hdisj_ne _ ha₂A _ hw₀CB).symm⟩,
        ⟨hvw₁.ne, fun h ↦ hvA (h ▸ ha₂A)⟩, (hdisj_ne _ ha₂A _ hw₁CB).symm⟩
    have hw₀SB : w₀ ∉ SB := fun h ↦
      Finset.notMem_erase w₀ (C ∪ B) (Finset.erase_subset w₁ _ (hSB_sub h))
    have hw₁SB : w₁ ∉ SB := fun h ↦ Finset.notMem_erase w₁ ((C ∪ B).erase w₀) (hSB_sub h)
    refine isLongCycle_of_alt_path hcyc ha₁₂ hP hQ hPsupp (fun z hzQ hzAB ↦ ?_)
      (by rw [hPlen]; have : Q.length = 4 := rfl; omega) (by omega)
    simp only [Q, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hzQ
    rcases hzQ with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hzAB (Or.elim · (fun h ↦ hdisj_ne _ h _ hw₀CB rfl) hw₀SB)
    · exact absurd hzAB (Or.elim · hvA fun h ↦
        hvCB (Finset.erase_subset _ _ (Finset.erase_subset _ _ (hSB_sub h))))
    · exact absurd hzAB (Or.elim · (fun h ↦ hdisj_ne _ h _ hw₁CB rfl) hw₁SB)
    · exact Or.inr rfl

/-- Subcase `H = ∅` (`t ≥ 2`, `k = 2 * t + 1`): if `G` is `2`-connected, `C_{≥ 2*t+1}`-free,
edge-maximal, with `G.alphaCore t = ∅` and `G.edgeFinset.card =
extremalCliqueCount (Fintype.card V) (2 * t + 1) t 2`, then
`G ≃g extremalSplitGraph (Fintype.card V) (2 * t + 1) t`. -/
theorem kopylov_woodall_eq_subcase_empty {t : ℕ} (ht : 2 ≤ t) :
    ∀ (d : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} [DecidableRel G.Adj],
      Fintype.card V = 2 * t + 1 + d →
      G.IsVertexConnected 2 →
      G.IsLongCycleFree (2 * t + 1) →
      G.alphaCore t = ∅ →
      G.edgeFinset.card = extremalCliqueCount (Fintype.card V) (2 * t + 1) t 2 →
      (∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
        ∃ p : G.Walk u v, p.IsPath ∧ 2 * t ≤ p.length) →
      Nonempty (G ≃g extremalSplitGraph (Fintype.card V) (2 * t + 1) t) := by
  intro d
  induction d with
  | zero =>
    intro V _ _ G _ hcard h2 hcyc hempty heq hmax
    exact case_empty_base ht hcard h2 hcyc hempty heq hmax
  | succ d ih =>
    intro V _ _ G _ hcard h2 hcyc hempty heq hmax
    have hdeg_ge := min_degree_ge_t_of_empty_alphaCore ht (by omega) hempty heq
    have hne_univ : Finset.univ ≠ G.alphaCore t := fun h ↦ by
      have := congrArg Finset.card h
      rw [hempty, Finset.card_univ, Finset.card_empty, hcard] at this
      omega
    obtain ⟨v, _, _, hdeg_le⟩ := exists_peel_of_alphaCore (Finset.subset_univ _) hne_univ
    rw [Finset.inter_univ, card_neighborFinset_eq_degree] at hdeg_le
    have hdeg_eq : G.degree v = t := Nat.le_antisymm hdeg_le (hdeg_ge v)
    let V' := ({v}ᶜ : Set V)
    let G' := G.induce V'
    have hcard' : Fintype.card V' = 2 * t + 1 + d := by rw [card_compl_singleton, hcard]; omega
    have hempty' : G'.alphaCore t = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      have hxG := alphaCore_induce_subset G V' t x hx
      rw [hempty] at hxG; exact Finset.notMem_empty _ hxG
    have hcyc' : G'.IsLongCycleFree (2 * t + 1) := hcyc.induce V'
    have hcomp' : G.edgeFinset.card = G'.edgeFinset.card + G.degree v :=
      card_edgeFinset_induce_compl G v
    have heq'_sum : G'.edgeFinset.card + t.choose 2 = (Fintype.card V' - 1) * t := by
      have hodd := extremalCliqueCount_odd_t (n := Fintype.card V) (t := t) (by omega)
      rw [← heq] at hodd
      have hmul : (Fintype.card V - 1) * t = (Fintype.card V' - 1) * t + t := by
        rw [show Fintype.card V - 1 = (Fintype.card V' - 1) + 1 by omega, Nat.add_mul, one_mul]
      omega
    have heq' : G'.edgeFinset.card = extremalCliqueCount (Fintype.card V') (2 * t + 1) t 2 := by
      have hodd' := extremalCliqueCount_odd_t (n := Fintype.card V') (t := t) (by omega)
      omega
    have hcard_coe : 2 * t + 1 ≤ Fintype.card ({v}ᶜ : Set V) := by
      change 2 * t + 1 ≤ Fintype.card V'; omega
    have h2' : G'.IsVertexConnected 2 :=
      case_empty_induce_isVertexConnected_two ht h2 hcard_coe hempty' heq'_sum
    have hmax' := case_empty_induce_maximal ht (by omega) h2' hcyc' hempty' heq'_sum
    obtain ⟨e'⟩ := ih hcard' h2' hcyc' hempty' heq' hmax'
    obtain ⟨A, C, B, hA, hC, hB, hAC_disj, hACB_disj, hCB_disj, hvA, hvC, hvB,
        _, hA_adj, hG'_adj, huni⟩ :=
      pullback_extremalSplitGraph (by omega : 2 * t ≤ 2 * t + 1) (by rw [hcard']; omega) e'
    have hCB_card : t + 1 ≤ (C ∪ B).card := by
      rw [Finset.card_union_of_disjoint hCB_disj, hC, hB, hcard']
      omega
    have hN_eq : G.neighborFinset v = A := case_empty_neighbor_eq_A ht hcyc hdeg_eq hA
      hCB_card hACB_disj hvA hvC hvB hA_adj huni
    have hadj_all : ∀ x y, G.Adj x y → x ∈ A ∨ y ∈ A ∨ (x ∈ C ∧ y ∈ C) := fun x y hxy ↦ by
      by_cases hxv : x = v
      · subst hxv; exact Or.inr (Or.inl (hN_eq ▸ (mem_neighborFinset G x y).mpr hxy))
      · by_cases hyv : y = v
        · subst hyv; exact Or.inl (hN_eq ▸ (mem_neighborFinset G y x).mpr hxy.symm)
        · exact hG'_adj x y hxv hyv hxy
    exact exists_iso_extremalSplitGraph_of_edge_eq (by omega) (by omega) hAC_disj hA hC hadj_all heq

end Papers.arxiv_2412_18853
