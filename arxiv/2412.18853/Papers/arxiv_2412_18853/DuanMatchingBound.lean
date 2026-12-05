module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiamiao Zhao, Mei Lu, "Generalized Tur\'an
   problems for a matching and long cycles", arXiv:2412.18853, https://arxiv.org/abs/2412.18853.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2412_18853.Defs
public import Papers.arxiv_2412_18853.TutteBerge
public import Papers.arxiv_2412_18853.StarConstructions

import PaperLib.Combinatorics.ExtremalGraphTheory.ExtremalSplitConnectivity
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matching-Number Extremal Bounds (Duan et al. and `s = k - 1` Boundary)

Formalizes the cycle-to-matching bound, the asymptotic uniqueness theorem for `ν(G) ≤ k - 1`
(`exists_card_cliqueFinset_le_of_matchingNumber_le`), and the exact `s = k - 1` case of
Theorem 1.10 (`exists_genTuranNum_even_two_of_s_eq_pred`), for Xiamiao Zhao and Mei Lu,
*Generalized Turán problems for a matching and long cycles* (`arXiv:2412.18853`).
All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2412_18853

open SimpleGraph Finset

/-! ### Private Combinatorial Helpers -/

private lemma le_matchingNumber_of_disjoint_pairs {V ι : Type*} [Finite V] [Fintype ι]
    (G : SimpleGraph V) (u v : ι → V) (hadj : ∀ i, G.Adj (u i) (v i))
    (hinj : Function.Injective (Sum.elim u v)) : Fintype.card ι ≤ G.matchingNumber := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let m : V → Option V := fun x ↦ if h1 : ∃ i, u i = x then some (v h1.choose)
    else if h2 : ∃ i, v i = x then some (u h2.choose) else none
  have hm_u : ∀ i, m (u i) = some (v i) := fun i ↦ by
    have h1 : ∃ j, u j = u i := ⟨i, rfl⟩
    simp only [m, h1, dite_true, Sum.inl.inj (hinj h1.choose_spec)]
  have hm_v : ∀ i, m (v i) = some (u i) := fun i ↦ by
    have h1 : ¬ ∃ j, u j = v i := fun ⟨j, hj⟩ ↦ by
      cases hinj (show Sum.elim u v (Sum.inl j) = Sum.elim u v (Sum.inr i) from hj)
    have h2 : ∃ j, v j = v i := ⟨i, rfl⟩
    simp only [m, h1, dite_false, h2, dite_true, Sum.inr.inj (hinj h2.choose_spec)]
  have hm : G.IsMatchOn Finset.univ m := by
    rw [SimpleGraph.isMatchOn_def]; refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
    · simp only [m] at hxy; split_ifs at hxy with h1 h2 <;> (injection hxy with hy; subst hy)
      · generalize hi : h1.choose = i
        exact ⟨Finset.mem_univ _, Finset.mem_univ _, (hi ▸ h1.choose_spec) ▸ hadj i⟩
      · generalize hi : h2.choose = i
        exact ⟨Finset.mem_univ _, Finset.mem_univ _, (hi ▸ h2.choose_spec) ▸ (hadj i).symm⟩
    · simp only [m] at hxy; split_ifs at hxy with h1 h2 <;> (injection hxy with hy; subst hy)
      · rw [hm_v, h1.choose_spec]
      · rw [hm_u, h2.choose_spec]
  have h2card : 2 * Fintype.card ι ≤ matchedOn Finset.univ m := by
    rw [SimpleGraph.matchedOn_def, ← show (Finset.univ : Finset (ι ⊕ ι)).card = 2 * Fintype.card ι
      by rw [Finset.card_univ, Fintype.card_sum]; omega]
    exact Finset.card_le_card_of_injOn (Sum.elim u v)
      (fun s _ ↦ by cases s with | inl i => simp [hm_u i] | inr i => simp [hm_v i])
      (fun _ _ _ _ h ↦ hinj h)
  have := SimpleGraph.matchedOn_le_maxMatchedOn hm
  rw [← two_mul_matchingNumber_eq_maxMatchedOn G] at this; omega

/-- Every cycle of length `L` in a finite graph yields a matching of size `L / 2`. -/
theorem length_div_two_le_matchingNumber_of_isCycle {V : Type*} [Finite V] {G : SimpleGraph V}
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) : c.length / 2 ≤ G.matchingNumber := by
  let k := c.length / 2
  have hlen : c.support.tail.length = c.length := by
    have := c.length_support
    cases hs : c.support with | nil => exact (Walk.support_ne_nil c hs).elim | cons _ _ =>
      simp [hs] at this ⊢; omega
  let f : Fin (2 * k) → V := fun j ↦ c.getVert (j.1 + 1)
  have hf_inj : Function.Injective f := fun i j hij ↦ Fin.ext ((List.Nodup.getElem_inj_iff
    hc.support_nodup).mp (show c.support.tail[i.1]'(by rw [hlen]; omega) =
      c.support.tail[j.1]'(by rw [hlen]; omega) by
      rw [List.getElem_tail, List.getElem_tail, ← c.getVert_eq_support_getElem (by omega),
        ← c.getVert_eq_support_getElem (by omega)]; exact hij))
  simpa [k] using le_matchingNumber_of_disjoint_pairs G (fun i : Fin k ↦ f ⟨2 * i.1, by omega⟩)
    (fun i : Fin k ↦ f ⟨2 * i.1 + 1, by omega⟩)
    (fun i ↦ c.adj_getVert_succ (i := 2 * i.1 + 1) (by omega)) (fun a b hab ↦ by
      rcases a with i | i <;> rcases b with j | j <;> simp only [Sum.elim_inl, Sum.elim_inr] at hab
        <;> have h := congrArg Fin.val (hf_inj hab) <;> dsimp at h
      · exact congrArg Sum.inl (Fin.ext (by omega))
      · omega
      · omega
      · exact congrArg Sum.inr (Fin.ext (by omega)))

/-- A finite graph with matching number at most `k - 1` has no cycle of length at least `2 * k`. -/
theorem isLongCycleFree_of_matchingNumber_le {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : G.matchingNumber ≤ k - 1) : G.IsLongCycleFree (2 * k) := by
  rw [SimpleGraph.isLongCycleFree_def]; intro u c hc
  have := length_div_two_le_matchingNumber_of_isCycle hc; have := hc.three_le_length; omega

private lemma sum_card_connectedComponent_supp {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [∀ C : G.ConnectedComponent, Fintype C.supp] :
    ∑ C : G.ConnectedComponent, Fintype.card C.supp = Fintype.card V := by
  classical
  have hbi : (Finset.univ : Finset V) = Finset.univ.biUnion fun C : G.ConnectedComponent ↦
      Finset.univ.filter fun v : V ↦ G.connectedComponentMk v = C := by ext v; simp
  rw [← Finset.card_univ, hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun C _ ↦ ?_
    rw [Fintype.card_subtype]; congr 1; ext v; simp [SimpleGraph.ConnectedComponent.mem_supp_iff]
  · intro C₁ _ C₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro v h₁ h₂; exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)

private lemma two_le_natCard_supp_of_adj {V : Type*} [Finite V] {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) : 2 ≤ Nat.card (G.connectedComponentMk u).supp := by
  classical
  have : Fintype V := Fintype.ofFinite V; let C := G.connectedComponentMk u
  have huC : u ∈ C.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl
  have hvC : v ∈ C.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
    (SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable huv).symm)
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact (Finset.card_pair (fun h ↦ huv.ne (congrArg Subtype.val h))).symm.trans_le
    (Finset.card_le_univ ({(⟨u, huC⟩ : C.supp), ⟨v, hvC⟩} : Finset C.supp))

private noncomputable def inducedCompFin {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X : Finset V) (C : (G.induce (X : Set V)ᶜ).ConnectedComponent) :
    Finset V := by
  classical exact Finset.univ.filter fun v ↦
    ∃ hv : v ∈ (X : Set V)ᶜ, (G.induce (X : Set V)ᶜ).connectedComponentMk ⟨v, hv⟩ = C

private lemma mem_inducedCompFin_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} {X : Finset V} {C : (G.induce (X : Set V)ᶜ).ConnectedComponent} {v : V} :
    v ∈ inducedCompFin G X C ↔
      ∃ hv : v ∈ (X : Set V)ᶜ, (G.induce (X : Set V)ᶜ).connectedComponentMk ⟨v, hv⟩ = C := by
  classical simp [inducedCompFin]

private lemma card_inducedCompFin {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X : Finset V) (C : (G.induce (X : Set V)ᶜ).ConnectedComponent) :
    (inducedCompFin G X C).card = Nat.card C.supp := by
  classical
  have : Fintype C.supp := Fintype.ofFinite _; rw [Nat.card_eq_fintype_card]
  exact Finset.card_bij (fun v hv ↦ ⟨⟨v, (mem_inducedCompFin_iff.mp hv).choose⟩,
      (mem_inducedCompFin_iff.mp hv).choose_spec⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ heq ↦ congrArg (fun x : C.supp ↦ x.1.1) heq)
    (fun ⟨⟨v, hv⟩, hC⟩ _ ↦ ⟨v, mem_inducedCompFin_iff.mpr ⟨hv, hC⟩, rfl⟩)

private lemma sum_connectedComponent_split {V : Type*} [Finite V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] (f : G.ConnectedComponent → ℕ) :
    ∑ C : G.ConnectedComponent, f C =
      ∑ C ∈ Finset.univ.filter (fun C : G.ConnectedComponent ↦ 2 ≤ Nat.card C.supp), f C +
      ∑ C ∈ Finset.univ.filter (fun C : G.ConnectedComponent ↦ Nat.card C.supp = 1), f C := by
  classical
  have hun : (Finset.univ : Finset G.ConnectedComponent) =
      (Finset.univ.filter fun C ↦ 2 ≤ Nat.card C.supp) ∪
        (Finset.univ.filter fun C ↦ Nat.card C.supp = 1) := by
    ext C; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    obtain ⟨v₀, hv₀⟩ := C.nonempty_supp; have : Fintype C.supp := Fintype.ofFinite _
    have : 1 ≤ Nat.card C.supp := by
      rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos_iff.mpr ⟨⟨v₀, hv₀⟩⟩
    omega
  rw [← Finset.sum_union (Finset.disjoint_left.mpr fun C h1 h2 ↦ by
    simp only [Finset.mem_filter] at h1 h2; omega), ← hun]

/-! ### Section 1: Large-`n` Duan et al. Bound from Tutte–Berge & `s = k - 1` Case -/

private lemma extremalSplitGraph_two_mul_sub_one_adj {n k : ℕ} (hk : 1 ≤ k) {u v : Fin n} :
    (extremalSplitGraph n (2 * k - 1) (k - 1)).Adj u v ↔
      u ≠ v ∧ (u.1 < k - 1 ∨ v.1 < k - 1) := by
  rw [SimpleGraph.extremalSplitGraph_adj, show 2 * k - 1 - (k - 1) = k by omega]
  refine ⟨fun ⟨hne, h⟩ ↦ ⟨hne, ?_⟩, fun ⟨hne, h⟩ ↦ ⟨hne, h.imp id Or.inl⟩⟩
  rcases h with hu | hv | ⟨hu, hv⟩
  · exact Or.inl hu
  · exact Or.inr hv
  · by_cases hu' : u.1 < k - 1; · exact Or.inl hu'
    by_cases hv' : v.1 < k - 1; · exact Or.inr hv'
    exact (hne (Fin.ext (by omega))).elim

private lemma exists_iso_le_extremalSplitGraph_of_indep {V : Type*} [Fintype V]
    (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) {X : Finset V} (hXcard : X.card = k - 1)
    (hindep : ∀ u v, u ∉ X → v ∉ X → ¬ G.Adj u v) :
    ∃ (G' : SimpleGraph (Fin (Fintype.card V))) (_ : DecidableRel G'.Adj),
      Nonempty (G' ≃g G) ∧ G' ≤ extremalSplitGraph (Fintype.card V) (2 * k - 1) (k - 1) := by
  classical
  let n := Fintype.card V; let A : Finset (Fin n) := extremalSplitGraphPartA n (k - 1)
  have hAcard : A.card = X.card := by
    rw [SimpleGraph.card_extremalSplitGraphPartA (hXcard ▸ Finset.card_le_univ X), hXcard]
  have eA : {i : Fin n // i ∈ A} ≃ {v : V // v ∈ X} :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hAcard])
  have eAc : {i : Fin n // ¬ i ∈ A} ≃ {v : V // ¬ v ∈ X} := Fintype.equivOfCardEq (by
    simp only [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hAcard, n])
  let e : Fin n ≃ V :=
    (Equiv.sumCompl (· ∈ A)).symm.trans ((Equiv.sumCongr eA eAc).trans (Equiv.sumCompl (· ∈ X)))
  have he_notMem : ∀ u : Fin n, u ∉ A → e u ∉ X := fun u huA ↦ by
    have hsymm : (Equiv.sumCompl (· ∈ A)).symm u = Sum.inr ⟨u, huA⟩ :=
      (Equiv.sumCompl (· ∈ A)).symm_apply_eq.mpr rfl
    simp only [e, Equiv.trans_apply, hsymm, Equiv.sumCongr_apply, Sum.map_inr,
      Equiv.sumCompl_apply_inr]; exact (eAc ⟨u, huA⟩).2
  refine ⟨SimpleGraph.comap e G, inferInstance, ⟨{ toEquiv := e, map_rel_iff' := Iff.rfl }⟩,
    fun u v huv ↦ (extremalSplitGraph_two_mul_sub_one_adj hk).mpr
      ⟨fun heq ↦ G.loopless.irrefl (e u) (heq ▸ huv), by
        by_contra hnot; push Not at hnot
        exact hindep (e u) (e v)
          (he_notMem u (by rw [SimpleGraph.mem_extremalSplitGraphPartA]; omega))
          (he_notMem v (by rw [SimpleGraph.mem_extremalSplitGraphPartA]; omega)) huv⟩⟩

private lemma eq_extremalSplitGraph_of_le_of_cliqueFinset_eq {n k r : ℕ}
    (hk : 2 ≤ k) (hr2 : 2 ≤ r) (hr : r ≤ k) (hn : k ≤ n)
    {G' : SimpleGraph (Fin n)} [DecidableRel G'.Adj]
    (hle : G' ≤ extremalSplitGraph n (2 * k - 1) (k - 1))
    (heq : (G'.cliqueFinset r).card =
      ((extremalSplitGraph n (2 * k - 1) (k - 1)).cliqueFinset r).card) :
    G' = extremalSplitGraph n (2 * k - 1) (k - 1) := by
  let H := extremalSplitGraph n (2 * k - 1) (k - 1)
  have hclq_eq : G'.cliqueFinset r = H.cliqueFinset r :=
    Finset.eq_of_subset_of_card_le (fun T hT ↦ by
      rw [SimpleGraph.mem_cliqueFinset_iff] at hT ⊢
      exact ⟨fun x hx y hy hxy ↦ hle (hT.1 hx hy hxy), hT.2⟩) (le_of_eq heq.symm)
  ext u v; refine ⟨fun h ↦ hle h, fun huv ↦ ?_⟩
  have huv' := (extremalSplitGraph_two_mul_sub_one_adj (by omega)).mp huv
  let A := extremalSplitGraphPartA n (k - 1)
  have hAcard : A.card = k - 1 := SimpleGraph.card_extremalSplitGraphPartA (by omega)
  obtain ⟨w, hwA, huK, hvK⟩ : ∃ w : Fin n, w ∉ A ∧ u ∈ insert w A ∧ v ∈ insert w A := by
    by_cases huA : u ∈ A
    · by_cases hvA : v ∈ A
      · exact ⟨⟨k - 1, by omega⟩, by rw [SimpleGraph.mem_extremalSplitGraphPartA]; dsimp; omega,
          Finset.mem_insert_of_mem huA, Finset.mem_insert_of_mem hvA⟩
      · exact ⟨v, hvA, Finset.mem_insert_of_mem huA, Finset.mem_insert_self v A⟩
    · exact ⟨u, huA, Finset.mem_insert_self u A, Finset.mem_insert_of_mem
        (by rw [SimpleGraph.mem_extremalSplitGraphPartA] at huA ⊢; omega)⟩
  have hKclq : H.IsClique ((insert w A : Finset (Fin n)) : Set (Fin n)) := fun x hx y hy hxy ↦
    (extremalSplitGraph_two_mul_sub_one_adj (by omega)).mpr ⟨hxy, by
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, A,
        SimpleGraph.mem_extremalSplitGraphPartA] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy <;>
        first | exact (hxy rfl).elim | exact Or.inl hx | exact Or.inr hy⟩
  obtain ⟨W, hWsub, hWcard⟩ := Finset.exists_subset_card_eq (s := insert w A \ {u, v}) (n := r - 2)
    (by rw [Finset.card_sdiff_of_subset (by simp [Finset.insert_subset_iff, huK, hvK]),
      Finset.card_pair huv'.1, Finset.card_insert_of_notMem hwA, hAcard]; omega)
  have huW : u ∉ W := fun h ↦ by have := hWsub h; simp at this
  have hvW : v ∉ W := fun h ↦ by have := hWsub h; simp at this
  have hTmem : insert u (insert v W) ∈ G'.cliqueFinset r := by
    rw [hclq_eq, SimpleGraph.mem_cliqueFinset_iff]
    refine ⟨hKclq.subset (Finset.coe_subset.mpr (Finset.insert_subset huK
      (Finset.insert_subset hvK fun z hz ↦ (Finset.mem_sdiff.mp (hWsub hz)).1))),
      by rw [Finset.card_insert_of_notMem (by simp [huv'.1, huW]),
        Finset.card_insert_of_notMem hvW, hWcard]; omega⟩
  exact (SimpleGraph.mem_cliqueFinset_iff.mp hTmem).1 (by simp) (by simp) huv'.1

/-- Large-`n` clique bound for graphs with `ν(G) ≤ k - 1` (Duan et al. asymptotic regime from
Tutte–Berge), with exact uniqueness characterization by `extremalSplitGraph n (2 * k - 1) (k - 1)`.
-/
theorem exists_card_cliqueFinset_le_of_matchingNumber_le
    {k r : ℕ} (hk : 2 ≤ k) (hr2 : 2 ≤ r) (hr : r ≤ k) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → G.matchingNumber ≤ k - 1 →
      (G.cliqueFinset r).card ≤ extremalCliqueCount (Fintype.card V) (2 * k - 1) (k - 1) r ∧
      ((G.cliqueFinset r).card = extremalCliqueCount (Fintype.card V) (2 * k - 1) (k - 1) r ↔
        Nonempty (G ≃g extremalSplitGraph (Fintype.card V) (2 * k - 1) (k - 1))) := by
  refine ⟨(3 * (k - 1)).choose r + k * (k - 1).choose (r - 1) + k +
    1, fun {V} _ _ G _ hn hmatch ↦ ?_⟩
  classical
  let n := Fintype.card V; have hn_k : k ≤ n := (by omega)
  have hHcard : ((extremalSplitGraph n (2 * k - 1) (k - 1)).cliqueFinset r).card =
      extremalCliqueCount n (2 * k - 1) (k - 1) r :=
    SimpleGraph.card_cliqueFinset_extremalSplitGraph (by omega) (by omega) (by omega)
  obtain ⟨X, hXsum⟩ := (tutte_berge_le_iff G).mp hmatch
  let H' := G.induce (X : Set V)ᶜ; have : Fintype H'.ConnectedComponent := Fintype.ofFinite _
  rw [tutteBergeSum_def] at hXsum
  change X.card + ∑ C : H'.ConnectedComponent, Nat.card C.supp / 2 ≤ k - 1 at hXsum
  by_cases hXlt : X.card < k - 1
  · let I : Finset V := Finset.univ.filter fun v ↦ v ∉ X ∧ ∀ w, w ∉ X → ¬ G.Adj v w
    have hI_indep : G.IsIndepSet (I : Set V) := fun u hu v hv _ huv ↦ by
      rw [Finset.mem_coe, Finset.mem_filter] at hu hv; exact hu.2.2 v hv.2.1 huv
    have hI_nbr : ∀ y ∈ I, ∀ u, G.Adj y u → u ∈ X := fun y hy u hyu ↦ by
      by_contra huX; exact (Finset.mem_filter.mp hy).2.2 u huX hyu
    have hdecomp := card_cliqueFinset_eq_add_sum_cliqueDeg G (r := r) (by omega) hI_indep hI_nbr
    have hnonI_card : (Finset.univ \ I).card ≤ 3 * (k - 1) := by
      let bigComps : Finset H'.ConnectedComponent := Finset.univ.filter fun C ↦ 2 ≤ Nat.card C.supp
      have hsub : Finset.univ \ I ⊆ X ∪ bigComps.biUnion (inducedCompFin G X) := fun v hv ↦ by
        by_cases hvX : v ∈ X; · exact Finset.mem_union_left _ hvX
        · obtain ⟨w, hwX, hvw⟩ : ∃ w, w ∉ X ∧ G.Adj v w := by
            by_contra hno; push Not at hno
            exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvX, hno⟩)
          have hv' : v ∈ (X : Set V)ᶜ := by simpa using hvX
          have hw' : w ∈ (X : Set V)ᶜ := by simpa using hwX
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨H'.connectedComponentMk ⟨v, hv'⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              two_le_natCard_supp_of_adj (G := H') (u := ⟨v, hv'⟩) (v := ⟨w, hw'⟩) hvw⟩,
            mem_inducedCompFin_iff.mpr ⟨hv', rfl⟩⟩)
      have hbig : ∑ C ∈ bigComps, (inducedCompFin G X C).card ≤
          3 * ∑ C : H'.ConnectedComponent, Nat.card C.supp / 2 := by
        rw [Finset.mul_sum]
        refine ((Finset.sum_congr rfl fun C _ ↦ card_inducedCompFin G X C).trans_le
          (Finset.sum_le_sum fun C hC ↦ by have := (Finset.mem_filter.mp hC).2; omega)).trans
          (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
      have := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left Finset.card_biUnion_le _)); omega
    have hpart1 := (SimpleGraph.card_cliqueFinsetOn_le G (Finset.univ \ I) r).trans
      (Nat.choose_le_choose r hnonI_card)
    have hpart2 : ∑ y ∈ I, cliqueDeg G X r y ≤ n * (k - 2).choose (r - 1) :=
      (Finset.sum_le_sum fun y _ ↦ (cliqueDeg_le_choose G X r y).trans (Nat.choose_le_choose (r - 1)
        ((Finset.card_le_card Finset.inter_subset_right).trans
          (show X.card ≤ k - 2 by omega)))).trans
        (by rw [Finset.sum_const,
          smul_eq_mul]; exact Nat.mul_le_mul_right _ (Finset.card_le_univ I))
    have hchoose_lt : (k - 2).choose (r - 1) + 1 ≤ (k - 1).choose (r - 1) := by
      have hpas := Nat.choose_succ_succ (k - 2) (r - 2); simp only [Nat.succ_eq_add_one] at hpas
      rw [show k - 2 + 1 = k - 1 by omega, show r - 2 + 1 = r - 1 by omega] at hpas
      have := Nat.choose_pos (show r - 2 ≤ k - 2 by omega); omega
    have hstrict : (G.cliqueFinset r).card < extremalCliqueCount n (2 * k - 1) (k - 1) r := by
      rw [SimpleGraph.extremalCliqueCount_def, show 2 * k - 1 - (k - 1) = k by omega]
      have := Nat.mul_le_mul_left (n - k) hchoose_lt
      have : (n - k) * ((k - 2).choose (r - 1) + 1) + k * (k - 2).choose (r - 1) =
          n * (k - 2).choose (r - 1) + (n - k) := by zify [hn_k]; ring
      have := Nat.mul_le_mul_left k (Nat.choose_le_choose (r - 1) (show k - 2 ≤ k - 1 by omega))
      omega
    exact ⟨le_of_lt hstrict, ⟨fun heq ↦ (ne_of_lt hstrict heq).elim, fun ⟨e⟩ ↦
      (ne_of_lt hstrict ((Iso.card_cliqueFinset_eq e r).trans hHcard)).elim⟩⟩
  · have hsum0 : ∑ C : H'.ConnectedComponent, Nat.card C.supp / 2 = 0 := by omega
    have hindep : ∀ u v, u ∉ X → v ∉ X → ¬ G.Adj u v := fun u v hu hv huv ↦ by
      have hu' : u ∈ (X : Set V)ᶜ := by simpa using hu
      have hv' : v ∈ (X : Set V)ᶜ := by simpa using hv
      have := two_le_natCard_supp_of_adj (G := H') (u := ⟨u, hu'⟩) (v := ⟨v, hv'⟩) huv
      have := (Finset.sum_eq_zero_iff.mp hsum0) (H'.connectedComponentMk ⟨u, hu'⟩)
        (Finset.mem_univ _); omega
    obtain ⟨G', _, ⟨iso⟩, hle⟩ :=
      exists_iso_le_extremalSplitGraph_of_indep G (k := k) (by omega) (by omega) hindep
    have hclq_iso := Iso.card_cliqueFinset_eq iso.symm r
    have hclq_le : (G'.cliqueFinset r).card ≤
        ((extremalSplitGraph n (2 * k - 1) (k - 1)).cliqueFinset r).card :=
      Finset.card_le_card fun T hT ↦ by
        rw [SimpleGraph.mem_cliqueFinset_iff] at hT ⊢
        exact ⟨fun x hx y hy hxy ↦ hle (hT.1 hx hy hxy), hT.2⟩
    refine ⟨by rw [hclq_iso, ← hHcard]; exact hclq_le,
      ⟨fun heq ↦ ⟨iso.symm.trans (eq_extremalSplitGraph_of_le_of_cliqueFinset_eq hk hr2 hr hn_k hle
        (by rw [← hclq_iso, heq, hHcard]) ▸ SimpleGraph.Iso.refl)⟩,
       fun ⟨e⟩ ↦ (Iso.card_cliqueFinset_eq e r).trans hHcard⟩⟩

/-- Exact `s = k - 1` boundary case of Theorem 1.10 (`k ≥ 2`, `r = 2`): for sufficiently large `n`,
`genTuranNum n 2 (2 * k) (k - 1) = (k - 1) * n - k.choose 2` and `st1Graph n k 1` is extremal. -/
theorem exists_genTuranNum_even_two_of_s_eq_pred {k : ℕ} (hk : 2 ≤ k) :
    ∃ N : ℕ, ∀ n, N ≤ n →
      genTuranNum n 2 (2 * k) (k - 1) = (k - 1) * n - k.choose 2 ∧
      IsExtremalGraph (st1Graph n k 1) 2 (2 * k) (k - 1) := by
  obtain ⟨N₀, hN₀⟩ :=
    exists_card_cliqueFinset_le_of_matchingNumber_le (k := k) (r := 2) hk le_rfl hk
  refine ⟨max N₀ (2 * k), fun n hn ↦ ?_⟩
  have hc2 : 2 * k.choose 2 = k * (k - 1) := by
    rw [Nat.choose_two_right]; obtain ⟨t, ht⟩ := Nat.even_mul_pred_self k; omega
  have h1k : 1 ≤ k := (by omega); have hkn : k ≤ n := (by omega)
  have hle_ch : k.choose 2 ≤ (k - 1) * n := by
    have : k * (k - 1) ≤ (k - 1) * n := (by nlinarith); omega
  have hst_card : ((st1Graph n k 1).cliqueFinset 2).card = (k - 1) * n - k.choose 2 := by
    have hz := card_cliqueFinset_st1Graph_two (n := n) (k := k) (q := 1) hk (by omega)
    simp only [Nat.sub_self, Nat.cast_zero, mul_zero, add_zero] at hz
    zify [hle_ch, h1k] at hz ⊢; linarith
  have hst_free : IsCycleMatchingFree (st1Graph n k 1) (2 * k) (k - 1) :=
    isCycleMatchingFree_iff.mpr ⟨isLongCycleFree_st1Graph hk,
      by rw [matchingNumber_st1Graph hk le_rfl (by omega), one_mul]⟩
  have hst_verts : Fintype.card
      (Fin (n - (1 - 1) * (2 * k - 2)) ⊕ (Σ _ : Fin (1 - 1), Fin (2 * k - 1 - 1))) = n :=
    card_stGraph_verts (by omega)
  have heq : genTuranNum n 2 (2 * k) (k - 1) = (k - 1) * n - k.choose 2 := le_antisymm
    (genTuranNum_le_iff.mpr fun G _ hG ↦ by
      have hle := (hN₀ G (by simpa using le_trans (le_max_left N₀ (2 * k)) hn)
        (isCycleMatchingFree_iff.mp hG).2).1
      rw [Fintype.card_fin, SimpleGraph.extremalCliqueCount_two,
        show 2 * k - 1 - (k - 1) = k by omega] at hle
      have : k.choose 2 + (n - k) * (k - 1) = (k - 1) * n - k.choose 2 := by
        zify [hkn, h1k, hle_ch] at hc2 ⊢; nlinarith
      omega)
    (by have h := card_cliqueFinset_le_genTuranNum (r := 2) (st1Graph n k 1) hst_free
        rwa [hst_verts, hst_card] at h)
  exact ⟨heq, isExtremalGraph_iff.mpr ⟨hst_free, by rw [hst_verts, hst_card, heq]⟩⟩

/-! ### Section 2: Full Theorem 1.6 (Duan et al. 2020) -/

private lemma choose_add_choose_pred (m r : ℕ) (hr : 1 ≤ r) :
    (m + 1).choose r = m.choose r + m.choose (r - 1) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hr)
  rw [Nat.choose_succ_succ, Nat.add_comm]; rfl

private lemma choose_add_le_choose_add_convex {a b k r : ℕ} (hab : a ≤ b) :
    (a + k).choose r + b.choose r ≤ a.choose r + (b + k).choose r := by
  induction k generalizing a b with | zero => simp | succ k ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt; · rw [Nat.add_comm]
    by_cases hr0 : r = 0; · subst hr0; simp
    have hr1 := Nat.pos_of_ne_zero hr0; have := ih (a := a + 1) (b := b) hlt
    have : (a + 1 + k).choose r = (a + k).choose r + (a + k).choose (r - 1) := by
      rw [show a + 1 + k = (a + k) + 1 by omega, choose_add_choose_pred _ r hr1]
    have : (b + (k + 1)).choose r = (b + k).choose r + (b + k).choose (r - 1) := by
      rw [show b + (k + 1) = (b + k) + 1 by omega, choose_add_choose_pred _ r hr1]
    have := choose_add_choose_pred a r hr1
    have : a.choose (r - 1) ≤ (b + k).choose (r - 1) := Nat.choose_le_choose _ (by omega)
    rw [show a + (k + 1) = a + 1 + k by omega]; linarith

private lemma choose_add_mul_le_choose_of_le {x a b r : ℕ}
    (hr : 1 ≤ r) (hxa : x ≤ a) (hab : a ≤ b) :
    a.choose r + (b - a) * x.choose (r - 1) ≤ b.choose r := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction t with | zero => simp | succ t ih =>
    have : (a + (t + 1)).choose r = (a + t).choose r + (a + t).choose (r - 1) := by
      rw [← add_assoc]; exact choose_add_choose_pred (a + t) r hr
    have : x.choose (r - 1) ≤ (a + t).choose (r - 1) := Nat.choose_le_choose _ (by omega)
    rw [show a + (t + 1) - a = (a + t - a) + 1 by omega, Nat.add_one_mul]; omega

private lemma choose_merge_le_all_odd {x cmin cmax r : ℕ} (hcmin : 3 ≤ cmin) (hminmax : cmin ≤ cmax)
    (hr : 2 ≤ r) : (x + cmin).choose r + (x + cmax).choose r ≤
      (x + (cmin + cmax - 2)).choose r + x.choose r + 2 * x.choose (r - 1) := by
  have hshift := choose_add_le_choose_add_convex (a := x + 3) (b := x + cmax) (k := cmin - 3)
    (r := r) (by omega)
  rw [show x + 3 + (cmin - 3) = x + cmin by omega,
    show x + cmax + (cmin - 3) = x + (cmin + cmax - 3) by omega] at hshift
  set M := x + (cmin + cmax - 3); rw [show x + (cmin + cmax - 2) = M + 1 by dsimp [M]; omega]
  have := choose_add_choose_pred M r (by omega); have := choose_add_choose_pred x r (by omega)
  have : (x + 3).choose r = (x + 2).choose r + (x + 2).choose (r - 1) :=
    choose_add_choose_pred (x + 2) r (by omega)
  have : (x + 2).choose r = (x + 1).choose r + (x + 1).choose (r - 1) :=
    choose_add_choose_pred (x + 1) r (by omega)
  have : (x + 3).choose (r - 1) ≤ M.choose (r - 1) := Nat.choose_le_choose _ (by dsimp [M]; omega)
  have : (x + 3).choose (r - 1) = (x + 2).choose (r - 1) + (x + 2).choose (r - 2) := by
    simpa [Nat.sub_sub] using choose_add_choose_pred (x + 2) (r - 1) (by omega)
  have : (x + 1).choose (r - 1) = x.choose (r - 1) + x.choose (r - 2) := by
    simpa [Nat.sub_sub] using choose_add_choose_pred x (r - 1) (by omega)
  have : x.choose (r - 2) ≤ (x + 2).choose (r - 2) := Nat.choose_le_choose _ (by omega); omega

private lemma duan_convex_step {n k r a : ℕ} (hr : 2 ≤ r) (ha : a + 2 ≤ k) (hn : k ≤ n) :
    2 * extremalCliqueCount n k (a + 1) r ≤
      extremalCliqueCount n k a r + extremalCliqueCount n k (a + 2) r := by
  have : (k - a).choose r = (k - (a + 1)).choose r + (k - (a + 1)).choose (r - 1) := by
    rw [show k - a = (k - (a + 1)) + 1 by omega, choose_add_choose_pred _ r (by omega)]
  have : (k - (a + 1)).choose r = (k - (a + 2)).choose r + (k - (a + 2)).choose (r - 1) := by
    rw [show k - (a + 1) = (k - (a + 2)) + 1 by omega, choose_add_choose_pred _ r (by omega)]
  have : (a + 1).choose (r - 1) = a.choose (r - 1) + a.choose (r - 2) := by
    simpa [Nat.sub_sub] using choose_add_choose_pred a (r - 1) (by omega)
  have : (a + 2).choose (r - 1) = (a + 1).choose (r - 1) + (a + 1).choose (r - 2) := by
    simpa [Nat.sub_sub] using choose_add_choose_pred (a + 1) (r - 1) (by omega)
  have : (k - (a + 2)).choose (r - 1) ≤ (k - (a + 1)).choose (r - 1) :=
    Nat.choose_le_choose _ (by omega)
  have : a.choose (r - 2) ≤ (a + 1).choose (r - 2) := Nat.choose_le_choose _ (by omega)
  have : (a + 1).choose (r - 1) ≤ (a + 2).choose (r - 1) := Nat.choose_le_choose _ (by omega)
  rw [SimpleGraph.extremalCliqueCount_eq_of_le (by omega) hn,
    SimpleGraph.extremalCliqueCount_eq_of_le (by omega) hn,
    SimpleGraph.extremalCliqueCount_eq_of_le (by omega) hn,
    show n - k + (a + 1) = (n - k + a) + 1 by omega,
    show n - k + (a + 2) = (n - k + a) + 2 by omega]; nlinarith

private lemma extremalCliqueCount_le_max_of_le_of_le {n k d x s r : ℕ} (hdx : d ≤ x) (hxs : x ≤ s)
    (hsk : s ≤ k) (hkn : k ≤ n) (hr : 2 ≤ r) : extremalCliqueCount n k x r ≤
      max (extremalCliqueCount n k d r) (extremalCliqueCount n k s r) := by
  let I := Finset.Icc d s
  obtain ⟨m, hmI, hmmax⟩ := Finset.exists_max_image I (fun a ↦ extremalCliqueCount n k a r)
    ⟨d, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  let Mset := I.filter fun a ↦ extremalCliqueCount n k a r = extremalCliqueCount n k m r
  have hMne : Mset.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨hmI, rfl⟩⟩
  let a₀ := Mset.min' hMne; have ha₀ := Finset.min'_mem Mset hMne
  rw [Finset.mem_filter, Finset.mem_Icc] at ha₀
  have hle : extremalCliqueCount n k x r ≤ extremalCliqueCount n k a₀ r :=
    ha₀.2 ▸ hmmax x (Finset.mem_Icc.mpr ⟨hdx, hxs⟩)
  by_cases h1 : a₀ = d; · exact (h1 ▸ hle).trans (le_max_left _ _)
  by_cases h2 : a₀ = s; · exact (h2 ▸ hle).trans (le_max_right _ _)
  have hconv := duan_convex_step (n := n) (k := k) (r := r) (a := a₀ - 1) hr (by omega) hkn
  rw [show a₀ - 1 + 1 = a₀ by omega, show a₀ - 1 + 2 = a₀ + 1 by omega] at hconv
  have : extremalCliqueCount n k (a₀ - 1) r < extremalCliqueCount n k a₀ r :=
    lt_of_le_of_ne (ha₀.2 ▸ hmmax (a₀ - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) fun heq ↦ by
      have := Finset.min'_le Mset (a₀ - 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, heq.trans ha₀.2⟩); omega
  have : extremalCliqueCount n k (a₀ + 1) r ≤ extremalCliqueCount n k a₀ r :=
    ha₀.2 ▸ hmmax (a₀ + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩); omega

private def compSum (x r : ℕ) (cs : List ℕ) : ℕ :=
  (cs.map fun c ↦ (x + c).choose r - x.choose r).sum
private lemma compSum_perm {x r : ℕ} {cs₁ cs₂ : List ℕ} (h : cs₁.Perm cs₂) :
    compSum x r cs₁ = compSum x r cs₂ := (h.map _).sum_nat

private lemma single_comp_bound_le {x c iso n s r : ℕ} (hmatch : x + c / 2 ≤ s)
    (hsum : x + c + iso = n) (hn : 2 * s + 2 ≤ n) (hr : 2 ≤ r) :
    (x + c).choose r + iso * x.choose (r - 1) ≤ extremalCliqueCount n (2 * s + 1) x r := by
  rw [SimpleGraph.extremalCliqueCount_eq_of_le (by omega) (by omega)]
  have := choose_add_mul_le_choose_of_le (x := x) (a := x + c) (b := 2 * s + 1 - x) (r := r)
    (by omega) (by omega) (by omega)
  have : iso * x.choose (r - 1) = (2 * s + 1 - x - (x + c)) * x.choose (r - 1) +
      (n - (2 * s + 1) + x) * x.choose (r - 1) := by
    rw [show iso = (2 * s + 1 - x - (x + c)) + (n - (2 * s + 1) + x) by omega, Nat.add_mul]
  omega

private lemma choose_add_sub_le_mul {x c δ r : ℕ} (hr : 1 ≤ r) (hxd : x + c ≤ δ + 1) :
    (x + c).choose r - x.choose r ≤ c * δ.choose (r - 1) := by
  induction c with | zero => simp | succ c ih =>
    have : (x + (c + 1)).choose r = (x + c).choose r + (x + c).choose (r - 1) := by
      rw [← add_assoc]; exact choose_add_choose_pred (x + c) r hr
    have : (x + c).choose (r - 1) ≤ δ.choose (r - 1) := Nat.choose_le_choose _ (by omega)
    have := ih (by omega); rw [Nat.add_one_mul]; omega

private lemma list_mod_two_mul_le_two_mul_div (l : List ℕ) (d : ℕ) (hge : ∀ y ∈ l, d + 1 ≤ y) :
    (l.map (· % 2)).sum * d ≤ 2 * (l.map (· / 2)).sum := by
  induction l with | nil => simp | cons a t ih =>
    have := ih fun y hy ↦ hge y (List.mem_cons_of_mem _ hy); have := hge a List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]
    by_cases h0 : a % 2 = 0; · rw [h0, zero_add]; omega
    · rw [show a % 2 = 1 by omega, Nat.add_mul, one_mul]; omega

private lemma two_mul_sum_div_of_range {l : List ℕ} {d : ℕ} (hd : d % 2 = 1)
    (hl : ∀ y ∈ l, d + 1 ≤ y ∧ y ≤ d + 2) : 2 * (l.map (· / 2)).sum = l.length * (d + 1) := by
  induction l with | nil => simp | cons a t ih =>
    have := ih fun y hy ↦ hl y (List.mem_cons_of_mem _ hy); have := hl a List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_one_mul]; omega

private lemma duan_iso_zero_upper {cs : List ℕ} {x n s δ : ℕ} (hxd : x < δ)
    (hmatch : x + (cs.map (· / 2)).sum ≤ s) (hsum : x + cs.sum = n) (hn : 2 * s + 2 ≤ n)
    (hδb : ∀ c ∈ cs, δ ≤ x + c - 1) : (∀ c ∈ cs, x + c ≤ 2 * s + 1 - δ) ∧ δ ≤ s := by
  have hdiv_all : ∀ l : List ℕ, 2 * (l.map (· / 2)).sum + (l.map (· % 2)).sum = l.sum := fun l ↦ by
    induction l with | nil => simp | cons _ _ _ => simp only [List.map_cons, List.sum_cons]; omega
  have hc_le : ∀ c ∈ cs, x + c ≤ 2 * s + 1 - δ := fun c hc ↦ by
    let tail := cs.erase c; have hperm : cs.Perm (c :: tail) := List.perm_cons_erase hc
    have : x + c + tail.sum = n := by rw [← hsum, hperm.sum_nat, List.sum_cons, add_assoc]
    have : x + c / 2 + (tail.map (· / 2)).sum ≤ s := by
      have hm := (hperm.map (· / 2)).sum_nat; rw [List.map_cons, List.sum_cons] at hm; omega
    have := hdiv_all tail; have := Nat.div_add_mod c 2
    have := list_mod_two_mul_le_two_mul_div tail (δ - x) fun y hy ↦ by
      have := hδb y (hperm.mem_iff.mpr (List.mem_cons_of_mem _ hy)); omega
    have : c % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt c (by decide : 0 < 2))
    have := le_trans (show δ ≤ (x + 1) * (δ - x) by zify [le_of_lt hxd]; nlinarith)
      (Nat.mul_le_mul_right _ (show x + 1 ≤ (tail.map (· % 2)).sum by omega)); omega
  refine ⟨hc_le, ?_⟩
  rcases cs with _ | ⟨c₀, _⟩
  · simp only [List.sum_nil, add_zero] at hsum; omega
  · have := hc_le c₀ List.mem_cons_self; have := hδb c₀ List.mem_cons_self; omega

private lemma compSum_le_sum_mul_add {cs : List ℕ} {x δ r : ℕ} (hr : 2 ≤ r) (hxd : x < δ)
    (hcs : ∀ c ∈ cs, x + c ≤ δ + 2) :
    compSum x r cs ≤ cs.sum * δ.choose (r - 1) + cs.count (δ - x + 2) * δ.choose (r - 2) := by
  induction cs with | nil => simp [compSum] | cons a t ih =>
    have ht := ih fun y hy ↦ hcs y (List.mem_cons_of_mem _ hy); have := hcs a List.mem_cons_self
    simp only [compSum, List.map_cons, List.sum_cons] at ht ⊢
    by_cases heq : a = δ - x + 2
    · have := choose_add_choose_pred (δ + 1) r (by omega)
      have : (δ + 1).choose (r - 1) = δ.choose (r - 1) + δ.choose (r - 2) := by
        simpa [Nat.sub_sub] using choose_add_choose_pred δ (r - 1) (by omega)
      have hm := choose_add_sub_le_mul (x := x) (c := δ + 1 - x) (δ := δ) (r := r) (by omega)
        (by omega)
      rw [show x + (δ + 1 - x) = δ + 1 by omega] at hm
      have : x.choose r ≤ (δ + 1).choose r := Nat.choose_le_choose _ (by omega)
      have hcnt : (a :: t).count (δ - x + 2) = t.count (δ - x + 2) + 1 := by simp [heq]
      rw [show x + a = (δ + 1) + 1 by omega, hcnt, Nat.add_mul, Nat.add_one_mul,
        show a = (δ + 1 - x) + 1 by omega, Nat.add_one_mul]; omega
    · have := choose_add_sub_le_mul (x := x) (c := a) (δ := δ) (r := r) (by omega) (by omega)
      rw [show (a :: t).count (δ - x + 2) = t.count (δ - x + 2) by simp [heq], Nat.add_mul]; omega

private lemma compSum_shift {cs : List ℕ} {x r cmax c₁ : ℕ} {rest : List ℕ}
    (hperm : cs.Perm (cmax :: c₁ :: rest)) (k : ℕ) (hc₁ : k ≤ c₁) (hcm : c₁ ≤ cmax) :
    compSum x r cs ≤ compSum x r ((cmax + k) :: (c₁ - k) :: rest) := by
  have hconv := choose_add_le_choose_add_convex (a := x + (c₁ - k)) (b := x + cmax) (k := k)
    (r := r) (by omega)
  rw [show x + (c₁ - k) + k = x + c₁ by omega,
    show x + cmax + k = x + (cmax + k) by omega] at hconv
  rw [compSum_perm hperm]; simp only [compSum, List.map_cons, List.sum_cons]
  have := Nat.choose_le_choose r (show x ≤ x + cmax by omega)
  have := Nat.choose_le_choose r (show x ≤ x + c₁ by omega)
  have := Nat.choose_le_choose r (show x ≤ x + (cmax + k) by omega)
  have := Nat.choose_le_choose r (show x ≤ x + (c₁ - k) by omega); omega

private lemma duan_numerical_bound_iso_zero_aux (K : ℕ) :
    ∀ (cs : List ℕ) (x n s δ r cmax : ℕ),
      cs.length ≥ 1 → (∀ c ∈ cs, δ - x + 1 ≤ c) → x + (cs.map (· / 2)).sum ≤ s →
      x + cs.sum = n → 2 * s + 2 ≤ n → 2 ≤ r → x < δ →
      cmax ∈ cs → (∀ c ∈ cs, c ≤ cmax) → (2 * s + 1 - δ - x) - cmax = K →
      x.choose r + compSum x r cs ≤ extremalCliqueCount n (2 * s + 1) δ r := by
  induction K using Nat.strong_induction_on with
  | ind K ih =>
    intro cs x n s δ r cmax hlen hge hmatch hsum hn hr hxd hcmax_mem hcmax_max hK
    have hup := duan_iso_zero_upper hxd hmatch hsum hn (fun c hc ↦ by have := hge c hc; omega)
    let tail := cs.erase cmax; have hperm : cs.Perm (cmax :: tail) := List.perm_cons_erase hcmax_mem
    have hcmax_ge := hge cmax hcmax_mem; have hcmax_up := hup.1 cmax hcmax_mem
    have step : ∀ (c₁ : ℕ), c₁ ∈ tail → ∀ (k : ℕ), δ - x + 1 + k ≤ c₁ →
        (k = 1 ∧ (cmax % 2 = 0 ∨ c₁ % 2 = 0) ∨ k = 2 ∧ cmax % 2 = 1 ∧ c₁ % 2 = 1) →
        x.choose r + compSum x r cs ≤ extremalCliqueCount n (2 * s + 1) δ r :=
      fun c₁ hc₁_mem k hc₁_ge hpar ↦ by
        let rest := tail.erase c₁
        have hperm' : cs.Perm (cmax :: c₁ :: rest) :=
          hperm.trans (List.Perm.cons cmax (List.perm_cons_erase hc₁_mem))
        have hrm : ∀ c ∈ rest, c ∈ cs := fun c hc ↦
          hperm'.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))
        have hc₁_le := hcmax_max c₁ (hperm.mem_iff.mpr (List.mem_cons_of_mem _ hc₁_mem))
        have hm := (hperm'.map (· / 2)).sum_nat; have hs := hperm'.sum_nat
        simp only [List.map_cons, List.sum_cons] at hm hs
        have : x + cmax / 2 + c₁ / 2 + (rest.map (· / 2)).sum ≤ s := by rw [hm] at hmatch; omega
        have : x + cmax + c₁ + rest.sum = n := by rw [hs] at hsum; omega
        let csNew := (cmax + k) :: (c₁ - k) :: rest
        have hih := ih ((2 * s + 1 - δ - x) - (cmax + k)) (by omega) csNew x n s δ r (cmax + k)
          (by simp [csNew]) (fun c hc ↦ by
            rcases List.mem_cons.mp hc with rfl | hc <;> [omega;
              rcases List.mem_cons.mp hc with rfl | hc <;> [omega; exact hge c (hrm c hc)]])
          (by simp only [csNew, List.map_cons, List.sum_cons]; omega)
          (by simp only [csNew, List.sum_cons]; omega) hn hr hxd List.mem_cons_self
          (fun c hc ↦ by
            rcases List.mem_cons.mp hc with rfl | hc <;> [omega;
              rcases List.mem_cons.mp hc with rfl | hc <;> [omega;
                · have := hcmax_max c (hrm c hc); omega]]) rfl
        exact (Nat.add_le_add_left (compSum_shift hperm' k (by omega) hc₁_le) _).trans hih
    by_cases hex1 : ∃ c₁ ∈ tail, δ - x + 2 ≤ c₁ ∧ (cmax % 2 = 0 ∨ c₁ % 2 = 0)
    · obtain ⟨c₁, h1, h2, h3⟩ := hex1; exact step c₁ h1 1 h2 (Or.inl ⟨rfl, h3⟩)
    · by_cases hex2 : ∃ c₁ ∈ tail, δ - x + 3 ≤ c₁
      · obtain ⟨c₁, h1, h2⟩ := hex2
        have : ¬ (cmax % 2 = 0 ∨ c₁ % 2 = 0) := fun hp ↦ hex1 ⟨c₁, h1, by omega, hp⟩
        exact step c₁ h1 2 h2 (Or.inr ⟨rfl, by omega, by omega⟩)
      · push Not at hex1 hex2
        have htail_clq := compSum_le_sum_mul_add hr hxd fun c hc ↦ by have := hex2 c hc; omega
        have := Nat.choose_le_choose r (show x ≤ x + cmax by omega)
        have hsum_tail : x + cmax + tail.sum = n := by
          rw [← hsum, hperm.sum_nat, List.sum_cons, add_assoc]
        have hδ2s : δ ≤ 2 * s + 1 := (by omega)
        have h2sn : 2 * s + 1 ≤ n := (by omega)
        have htail_eq : tail.sum = (2 * s + 1 - δ - (x + cmax)) + (n - (2 * s + 1) + δ) := by
          zify [hδ2s, hcmax_up, h2sn]; linarith
        rw [SimpleGraph.extremalCliqueCount_eq_of_le hδ2s h2sn, compSum_perm hperm]
        change x.choose r + (((x + cmax).choose r - x.choose r) + compSum x r tail) ≤ _
        set k := tail.count (δ - x + 2)
        by_cases hk0 : k = 0
        · have := choose_add_mul_le_choose_of_le (x := δ) (a := x + cmax) (b := 2 * s + 1 - δ)
            (r := r) (by omega) (by omega) hcmax_up
          rw [hk0, zero_mul, add_zero, htail_eq, Nat.add_mul] at htail_clq; omega
        · have hy_mem : δ - x + 2 ∈ tail := List.count_pos_iff.mp (Nat.pos_of_ne_zero hk0)
          have : cmax % 2 = 1 ∧ (δ - x + 2) % 2 = 1 := by
            have := hex1 (δ - x + 2) hy_mem (by omega); omega
          have hm := (hperm.map (· / 2)).sum_nat; rw [List.map_cons, List.sum_cons] at hm
          have := two_mul_sum_div_of_range (l := tail) (d := δ - x) (by omega) fun z hz ↦
            ⟨by have := hge z (hperm.mem_iff.mpr (List.mem_cons_of_mem _ hz)); omega,
              by have := hex2 z hz; omega⟩
          have hk_le_gap : k ≤ 2 * s + 1 - δ - (x + cmax) := by
            have : 1 ≤ k := Nat.pos_of_ne_zero hk0
            have hk_len : k ≤ tail.length := List.count_le_length
            have := Nat.mul_le_mul_right (δ - x + 1) hk_len
            have : k + (δ - x) ≤ k * (δ - x + 1) := by nlinarith
            omega
          have hmul := choose_add_mul_le_choose_of_le (x := δ + 1) (a := x + cmax)
            (b := 2 * s + 1 - δ) (r := r) (by omega) (by omega) hcmax_up
          have hp : (δ + 1).choose (r - 1) = δ.choose (r - 1) + δ.choose (r - 2) := by
            simpa [Nat.sub_sub] using choose_add_choose_pred δ (r - 1) (by omega)
          rw [hp, Nat.mul_add] at hmul; have := Nat.mul_le_mul_right (δ.choose (r - 2)) hk_le_gap
          rw [htail_eq, Nat.add_mul] at htail_clq; omega

private lemma duan_numerical_bound_iso_pos (m : ℕ) :
    ∀ (cs : List ℕ) (x iso n s δ r : ℕ),
      cs.length = m → (∀ c ∈ cs, 2 ≤ c) → x + (cs.map (· / 2)).sum ≤ s →
      x + cs.sum + iso = n → 2 * s + 2 ≤ n → 2 ≤ r → δ ≤ x →
      δ ≤ s ∧ x.choose r + compSum x r cs + iso * x.choose (r - 1) ≤
        max (extremalCliqueCount n (2 * s + 1) δ r) (extremalCliqueCount n (2 * s + 1) s r) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro cs x iso n s δ r hlen hge2 hmatch hsum hn hr hdx
    rcases cs with _ | ⟨c₀, cs'⟩
    · simp only [List.sum_nil, List.map_nil, add_zero, compSum] at hmatch hsum ⊢
      have hle1 := single_comp_bound_le (x := x) (c := 0) (iso := iso) (n := n) (s := s) (r := r)
        (by omega) (by omega) hn hr; simp only [add_zero] at hle1
      exact ⟨by omega,
        hle1.trans (extremalCliqueCount_le_max_of_le_of_le hdx hmatch (by omega) (by omega) hr)⟩
    · rcases cs' with _ | ⟨c₁, cs''⟩
      · simp only [List.sum_cons, List.sum_nil, List.map_cons, List.map_nil, add_zero,
          compSum] at hmatch hsum ⊢
        have := Nat.choose_le_choose r (show x ≤ x + c₀ by omega)
        have := single_comp_bound_le (x := x) (c := c₀) (iso := iso) (n := n) (s := s) (r := r)
          hmatch hsum hn hr
        exact ⟨by omega, (show x.choose r + ((x + c₀).choose r - x.choose r) +
          iso * x.choose (r - 1) ≤ extremalCliqueCount n (2 * s + 1) x r by omega).trans
          (extremalCliqueCount_le_max_of_le_of_le hdx (by omega) (by omega) (by omega) hr)⟩
      · obtain ⟨cmin, hcmin⟩ := Option.isSome_iff_exists.mp (by
          rw [Option.isSome_iff_ne_none, ne_eq, List.min?_eq_none_iff (xs := c₀ :: c₁ :: cs'')]
          simp)
        obtain ⟨hcmin_mem, hcmin_le⟩ := List.min?_eq_some_iff.mp hcmin
        have hperm1 := List.perm_cons_erase hcmin_mem
        rcases hrest : (c₀ :: c₁ :: cs'').erase cmin with _ | ⟨cmax, tail⟩
        · exfalso; have := hperm1.length_eq; rw [hrest] at this; simp at this
        · have hperm : (c₀ :: c₁ :: cs'').Perm (cmin :: cmax :: tail) := hrest ▸ hperm1
          have hcmin2 := hge2 cmin hcmin_mem
          have hcmax_mem : cmax ∈ c₀ :: c₁ :: cs'' :=
            hperm.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self)
          have hcmax2 := hge2 cmax hcmax_mem; have hcmin_le_cmax := hcmin_le cmax hcmax_mem
          have htail2 : ∀ c ∈ tail, 2 ≤ c := fun c hc ↦
            hge2 c (hperm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc)))
          have : x + cmin + cmax + tail.sum + iso = n := by
            rw [hperm.sum_nat, List.sum_cons, List.sum_cons] at hsum; omega
          have : x + cmin / 2 + cmax / 2 + (tail.map (· / 2)).sum ≤ s := by
            rw [(hperm.map (· / 2)).sum_nat, List.map_cons, List.map_cons,
              List.sum_cons, List.sum_cons] at hmatch; omega
          have hclq_eq : compSum x r (c₀ :: c₁ :: cs'') = ((x + cmin).choose r - x.choose r) +
              ((x + cmax).choose r - x.choose r) + compSum x r tail := by
            rw [compSum_perm hperm, compSum, List.map_cons, List.map_cons,
              List.sum_cons, List.sum_cons, add_assoc]; rfl
          have := Nat.choose_le_choose r (show x ≤ x + cmin by omega)
          have := Nat.choose_le_choose r (show x ≤ x + cmax by omega)
          have : tail.length + 2 = m := by
            have hlp := hperm.length_eq; rw [hlen] at hlp
            simp only [List.length_cons] at hlp; omega
          let k := if cmin % 2 = 0 ∨ cmax % 2 = 0 then 1 else 2
          have hk_merge : (x + cmin).choose r + (x + cmax).choose r ≤
              (x + (cmin + cmax - k)).choose r + x.choose r + k * x.choose (r - 1) := by
            dsimp only [k]; split_ifs
            · have h1 := choose_add_le_choose_add_convex (a := x + 1) (b := x + cmin)
                (k := cmax - 1) (r := r) (by omega)
              rw [show x + 1 + (cmax - 1) = x + cmax by omega,
                show x + cmin + (cmax - 1) = x + (cmin + cmax - 1) by omega] at h1
              have := choose_add_choose_pred x r (by omega); omega
            · exact choose_merge_le_all_odd (by omega) hcmin_le_cmax hr
          have hk_div : (cmin + cmax - k) / 2 ≤ cmin / 2 + cmax / 2 ∧
              1 ≤ k ∧ k ≤ 2 ∧ 2 ≤ cmin + cmax - k := by dsimp only [k]; split_ifs <;> omega
          let csNew := (cmin + cmax - k) :: tail
          have hih := ih csNew.length (by simp [csNew]; omega) csNew x (iso + k) n s δ r rfl
            (fun c hc ↦ by
              rcases List.mem_cons.mp hc with rfl | hc <;> [omega; exact htail2 c hc])
            (by simp only [csNew, List.map_cons, List.sum_cons]; omega)
            (by simp only [csNew, List.sum_cons]; omega) hn hr hdx
          have := Nat.choose_le_choose r (show x ≤ x + (cmin + cmax - k) by omega)
          have hcsNew : compSum x r csNew =
              ((x + (cmin + cmax - k)).choose r - x.choose r) + compSum x r tail := rfl
          exact ⟨hih.1, (show x.choose r + compSum x r (c₀ :: c₁ :: cs'') + iso * x.choose (r - 1) ≤
            x.choose r + compSum x r csNew + (iso + k) * x.choose (r - 1) by
            rw [hclq_eq, hcsNew, Nat.add_mul]; omega).trans hih.2⟩

private lemma degree_le_add_card_supp_sub_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V)
    (C : (G.induce (X : Set V)ᶜ).ConnectedComponent) :
    ∃ v : V, G.degree v ≤ X.card + Nat.card C.supp - 1 := by
  classical
  obtain ⟨⟨v, hv⟩, hvC⟩ := C.nonempty_supp; let H' := G.induce (X : Set V)ᶜ
  have hCeq : H'.connectedComponentMk ⟨v, hv⟩ = C :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hvC
  have hsub : G.neighborFinset v ⊆ X ∪ inducedCompFin G X C := fun w hw ↦ by
    rw [SimpleGraph.mem_neighborFinset] at hw
    by_cases hwX : w ∈ X; · exact Finset.mem_union_left _ hwX
    have hw' : w ∈ (X : Set V)ᶜ := by simpa using hwX
    refine Finset.mem_union_right _ (mem_inducedCompFin_iff.mpr ⟨hw', ?_⟩)
    rw [← hCeq]; exact SimpleGraph.ConnectedComponent.eq.mpr
      (SimpleGraph.Adj.reachable (show H'.Adj ⟨v, hv⟩ ⟨w, hw'⟩ from hw)).symm
  have := Finset.card_lt_card ⟨hsub, fun h ↦ G.notMem_neighborFinset_self v
    (h (Finset.mem_union_right _ (mem_inducedCompFin_iff.mpr ⟨hv, hCeq⟩)))⟩
  have := (Finset.card_union_le X (inducedCompFin G X C)).trans_eq
    (by rw [card_inducedCompFin G X C])
  have := SimpleGraph.card_neighborFinset_eq_degree (G := G) (v := v); exact ⟨v, by omega⟩

private lemma card_cliqueFinset_le_tutteBerge_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V)
    [Fintype (G.induce (X : Set V)ᶜ).ConnectedComponent] (r : ℕ) :
    (G.cliqueFinset r).card ≤ X.card.choose r +
      ∑ C : (G.induce (X : Set V)ᶜ).ConnectedComponent,
        ((X.card + Nat.card C.supp).choose r - X.card.choose r) := by
  classical
  let H' := G.induce (X : Set V)ᶜ
  have hclq_sub : G.cliqueFinset r ⊆
      X.powersetCard r ∪ Finset.univ.biUnion fun C : H'.ConnectedComponent ↦
        ((X ∪ inducedCompFin G X C).powersetCard r).filter fun T ↦ ¬ T ⊆ X := fun T hT ↦ by
    rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff] at hT
    by_cases hTX : T ⊆ X
    · exact Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨hTX, hT.2⟩)
    · obtain ⟨v₀, hv₀T, hv₀X⟩ := Finset.not_subset.mp hTX
      have hv₀' : v₀ ∈ (X : Set V)ᶜ := by simpa using hv₀X
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨H'.connectedComponentMk ⟨v₀, hv₀'⟩,
        Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun v hvT ↦ ?_,
          hT.2⟩, fun hsub ↦ hv₀X (hsub hv₀T)⟩⟩)
      by_cases hvX : v ∈ X; · exact Finset.mem_union_left _ hvX
      have hv' : v ∈ (X : Set V)ᶜ := by simpa using hvX
      refine Finset.mem_union_right _ (mem_inducedCompFin_iff.mpr ⟨hv', ?_⟩)
      by_cases hvv₀ : v = v₀; · subst hvv₀; rfl
      exact SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable
        (show H'.Adj ⟨v₀, hv₀'⟩ ⟨v, hv'⟩ from hT.1 hv₀T hvT (Ne.symm hvv₀))).symm
  have hcomp_bound : ∀ C : H'.ConnectedComponent,
      (((X ∪ inducedCompFin G X C).powersetCard r).filter fun T ↦ ¬ T ⊆ X).card ≤
        (X.card + Nat.card C.supp).choose r - X.card.choose r := fun C ↦ by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (X ∪ inducedCompFin G X C).powersetCard r) (p := fun T ↦ T ⊆ X)
    have hsubX : ((X ∪ inducedCompFin G X C).powersetCard r).filter (fun T ↦ T ⊆ X) =
        X.powersetCard r := by
      ext T; simp only [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨fun ⟨⟨_, hc⟩, hx⟩ ↦ ⟨hx, hc⟩,
        fun ⟨hx, hc⟩ ↦ ⟨⟨hx.trans Finset.subset_union_left, hc⟩, hx⟩⟩
    have hdisj : Disjoint X (inducedCompFin G X C) :=
      Finset.disjoint_left.mpr fun v hvX hvC ↦ (mem_inducedCompFin_iff.mp hvC).choose hvX
    rw [hsubX, Finset.card_powersetCard, Finset.card_powersetCard,
      Finset.card_union_of_disjoint hdisj, card_inducedCompFin G X C] at hsplit; omega
  have h1 := (Finset.card_le_card hclq_sub).trans (Finset.card_union_le _ _)
  rw [Finset.card_powersetCard] at h1; exact h1.trans (Nat.add_le_add_left
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun C _ ↦ hcomp_bound C)) _)

/-- **Theorem 1.6 (Duan, Ning, Peng, Wang, and Yang 2020)**: for any finite graph `G` with
`2 * s + 2 ≤ Fintype.card V`, minimum degree at least `δ`, and `G.matchingNumber ≤ s`, we have
`δ ≤ s` and `(G.cliqueFinset r).card ≤ max (f_r(n, 2s+1, δ)) (f_r(n, 2s+1, s))` for all `r ≥ 2`. -/
theorem duan_et_al_clique_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {s δ r : ℕ}
    (hn : 2 * s + 2 ≤ Fintype.card V) (hδ : ∀ v : V, δ ≤ G.degree v)
    (hmatch : G.matchingNumber ≤ s) (hr : 2 ≤ r) :
    δ ≤ s ∧ (G.cliqueFinset r).card ≤
      max (extremalCliqueCount (Fintype.card V) (2 * s + 1) δ r)
        (extremalCliqueCount (Fintype.card V) (2 * s + 1) s r) := by
  classical
  obtain ⟨X, hXsum⟩ := (tutte_berge_le_iff G).mp hmatch
  let H' := G.induce (X : Set V)ᶜ; have : Fintype H'.ConnectedComponent := Fintype.ofFinite _
  rw [tutteBergeSum_def] at hXsum
  change X.card + ∑ C : H'.ConnectedComponent, Nat.card C.supp / 2 ≤ s at hXsum
  let big : Finset H'.ConnectedComponent := Finset.univ.filter fun C ↦ 2 ≤ Nat.card C.supp
  let small : Finset H'.ConnectedComponent := Finset.univ.filter fun C ↦ Nat.card C.supp = 1
  let cs : List ℕ := big.toList.map fun C ↦ Nat.card C.supp
  have hcs_ge2 : ∀ c ∈ cs, 2 ≤ c := fun c hc ↦ by
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hc
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp hC)).2
  have hcs_div : (cs.map (· / 2)).sum ≤ ∑ C : H'.ConnectedComponent, Nat.card C.supp / 2 := by
    rw [show (cs.map (· / 2)).sum = ∑ C ∈ big, Nat.card C.supp / 2 by
      simp only [cs, List.map_map, Function.comp_def]; exact Finset.sum_map_toList big _]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hsum_V : X.card + cs.sum + small.card = Fintype.card V := by
    have hcard_compl : Fintype.card (↥(X : Set V)ᶜ) = Fintype.card V - X.card := by
      rw [Fintype.card_compl_set]; exact congrArg (Fintype.card V - ·) (Fintype.card_coe X)
    have hsum_all : ∑ C : H'.ConnectedComponent, Nat.card C.supp = Fintype.card V - X.card := by
      rw [← hcard_compl, ← sum_card_connectedComponent_supp H']
      exact Finset.sum_congr rfl fun C _ ↦ Nat.card_eq_fintype_card
    have hsum_cs : cs.sum = ∑ C ∈ big, Nat.card C.supp := by
      simpa only [cs] using Finset.sum_map_toList big (fun C ↦ Nat.card C.supp)
    have hsum_small : small.card = ∑ C ∈ small, Nat.card C.supp := by
      rw [Finset.sum_congr rfl fun C hC ↦ (Finset.mem_filter.mp hC).2, Finset.sum_const,
        smul_eq_mul, mul_one]
    have := Finset.card_le_univ X
    rw [sum_connectedComponent_split H', ← hsum_cs, ← hsum_small] at hsum_all; omega
  have hclq_tb : (G.cliqueFinset r).card ≤
      X.card.choose r + compSum X.card r cs + small.card * X.card.choose (r - 1) := by
    have h := card_cliqueFinset_le_tutteBerge_bound G X r
    have hcs : compSum X.card r cs =
        ∑ C ∈ big, ((X.card + Nat.card C.supp).choose r - X.card.choose r) := by
      simpa only [compSum, cs, List.map_map, Function.comp_def] using
        Finset.sum_map_toList big (fun C ↦ (X.card + Nat.card C.supp).choose r - X.card.choose r)
    have hsm : ∑ C ∈ small, ((X.card + Nat.card C.supp).choose r - X.card.choose r) =
        small.card * X.card.choose (r - 1) := by
      rw [Finset.sum_congr rfl fun C hC ↦ show (X.card + Nat.card C.supp).choose r -
        X.card.choose r = X.card.choose (r - 1) by
        rw [(Finset.mem_filter.mp hC).2, choose_add_choose_pred X.card r (by omega)]; omega,
        Finset.sum_const, smul_eq_mul]
    rw [sum_connectedComponent_split H', ← add_assoc, ← hcs, hsm] at h; exact h
  by_cases hdx : δ ≤ X.card
  · obtain ⟨hδs, hnum⟩ := duan_numerical_bound_iso_pos cs.length cs X.card small.card
      (Fintype.card V) s δ r rfl hcs_ge2 (by omega) hsum_V hn hr hdx
    exact ⟨hδs, hclq_tb.trans hnum⟩
  · have hsm0 : small.card = 0 := Nat.eq_zero_of_not_pos fun hpos ↦ by
      obtain ⟨C, hC⟩ := Finset.card_pos.mp hpos
      obtain ⟨v, _⟩ := degree_le_add_card_supp_sub_one G X C
      have := (Finset.mem_filter.mp hC).2; have := hδ v; omega
    rw [hsm0, add_zero] at hsum_V; rw [hsm0, zero_mul, add_zero] at hclq_tb
    have hne : cs ≠ [] := fun h ↦ by rw [h] at hsum_V; simp at hsum_V; omega
    obtain ⟨cm, hcm⟩ := Option.isSome_iff_exists.mp (by
      rw [Option.isSome_iff_ne_none, ne_eq, List.max?_eq_none_iff (xs := cs)]; exact hne)
    obtain ⟨hcm_mem, hcm_max⟩ := List.max?_eq_some_iff.mp hcm
    have hiso0 : ∀ c ∈ cs, δ ≤ X.card + c - 1 := fun c hc ↦ by
      obtain ⟨C, _, rfl⟩ := List.mem_map.mp hc
      obtain ⟨v, _⟩ := degree_le_add_card_supp_sub_one G X C; have := hδ v; omega
    exact ⟨(duan_iso_zero_upper (by omega) (by omega) hsum_V hn hiso0).2, hclq_tb.trans
      ((duan_numerical_bound_iso_zero_aux ((2 * s + 1 - δ - X.card) - cm) cs X.card
        (Fintype.card V) s δ r cm (List.length_pos_of_ne_nil hne)
        (fun c hc ↦ by have := hiso0 c hc; omega) (by omega) hsum_V hn hr (by omega)
        hcm_mem hcm_max rfl).trans (le_max_left _ _))⟩

private lemma min_degree_ge_of_extremalSplitGraph {n s a : ℕ} (ha : a ≤ s) (hn : 2 * s + 2 ≤ n)
    (v : Fin n) : a ≤ (extremalSplitGraph n (2 * s + 1) a).degree v := by
  let G := extremalSplitGraph n (2 * s + 1) a
  by_cases hva : v.1 < a
  · have hc := Finset.card_le_card (s := Finset.univ.erase v) (t := G.neighborFinset v)
      fun w hw ↦ by
        simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw ⊢
        exact SimpleGraph.extremalSplitGraph_adj.mpr ⟨hw.1.symm, Or.inl hva⟩
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin,
      SimpleGraph.card_neighborFinset_eq_degree] at hc; change a ≤ G.degree v; omega
  · have hc := Finset.card_le_card (s := extremalSplitGraphPartA n a) (t := G.neighborFinset v)
      fun w hw ↦ by
        simp only [SimpleGraph.mem_extremalSplitGraphPartA, SimpleGraph.mem_neighborFinset] at hw ⊢
        exact SimpleGraph.extremalSplitGraph_adj.mpr ⟨fun h ↦ hva (h ▸ hw), Or.inr (Or.inl hw)⟩
    rwa [SimpleGraph.card_extremalSplitGraphPartA (by omega),
      SimpleGraph.card_neighborFinset_eq_degree] at hc

/-- **Extremal witnesses for Theorem 1.6 (Duan et al. 2020)**: for `δ ≤ s` and `2 * s + 2 ≤ n`,
both `extremalSplitGraph n (2 * s + 1) δ` and `extremalSplitGraph n (2 * s + 1) s` have minimum
degree at least `δ`, matching number `s`, and exact `r`-clique count `extremalCliqueCount`. -/
theorem duan_et_al_extremal_witness {n s δ r : ℕ} (hδ : δ ≤ s) (hn : 2 * s + 2 ≤ n) (hr : 2 ≤ r) :
    ((∀ v : Fin n, δ ≤ (extremalSplitGraph n (2 * s + 1) δ).degree v) ∧
      (extremalSplitGraph n (2 * s + 1) δ).matchingNumber = s ∧
      ((extremalSplitGraph n (2 * s + 1) δ).cliqueFinset r).card =
        extremalCliqueCount n (2 * s + 1) δ r) ∧
    ((∀ v : Fin n, δ ≤ (extremalSplitGraph n (2 * s + 1) s).degree v) ∧
      (extremalSplitGraph n (2 * s + 1) s).matchingNumber = s ∧
      ((extremalSplitGraph n (2 * s + 1) s).cliqueFinset r).card =
        extremalCliqueCount n (2 * s + 1) s r) :=
  ⟨⟨fun v ↦ min_degree_ge_of_extremalSplitGraph hδ hn v,
    by rw [SimpleGraph.matchingNumber_extremalSplitGraph (by omega) (by omega)]; omega,
    SimpleGraph.card_cliqueFinset_extremalSplitGraph (by omega) (by omega) (by omega)⟩,
   ⟨fun v ↦ le_trans hδ (min_degree_ge_of_extremalSplitGraph le_rfl hn v),
    by rw [SimpleGraph.matchingNumber_extremalSplitGraph (by omega) (by omega)]; omega,
    SimpleGraph.card_cliqueFinset_extremalSplitGraph (by omega) (by omega) (by omega)⟩⟩

end Papers.arxiv_2412_18853
