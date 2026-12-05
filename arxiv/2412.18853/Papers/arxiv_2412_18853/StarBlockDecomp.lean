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
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Forest

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Star-Block Decomposition Properties and the Block-Cut Tree Star Graph

This module formalizes the `StarBlockData` structural lemmas, the block-cut tree star graph
construction `St(H, B₁, u₁)` (`exists_starGraph_of_connected`), Lemma 2.1, and the exact
matching-number decomposition of a star-block graph whose hub is covered by every maximum matching
of its first block, for Xiamiao Zhao and Mei Lu, *Generalized Turán problems for a matching and
long cycles* (`arXiv:2412.18853`). All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2412_18853

open SimpleGraph Finset

/-! ### Section 1: `StarBlockData` Properties -/

theorem StarBlockData.eq_of_mem_of_ne {V : Type*} [DecidableEq V] {G : SimpleGraph V} {s₁ : V}
    (d : StarBlockData G s₁) {i j : Fin d.h} {v : V}
    (hi : v ∈ d.blocks i) (hj : v ∈ d.blocks j) (hv : v ≠ s₁) : i = j := by
  by_contra hne
  have hmem : v ∈ d.blocks i ∩ d.blocks j := Finset.mem_inter.mpr ⟨hi, hj⟩
  rw [d.pairwise_inter i j hne, Finset.mem_singleton] at hmem
  exact hv hmem

/-- Every block of cardinality at least `3` in a `StarBlockData` is `2`-vertex-connected. -/
theorem StarBlockData.isVertexConnected_two_of_three_le {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {s₁ : V} (d : StarBlockData G s₁) {i : Fin d.h}
    (h3 : 3 ≤ (d.blocks i).card) :
    (G.induce (d.blocks i : Set V)).IsVertexConnected 2 := by
  refine (d.isBlock i).isVertexConnected_two ?_
  rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast h3

private lemma starBlockData_walk_stay_in_block {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {s₁ : V} (d : StarBlockData G s₁) {i : Fin d.h} :
    ∀ {u v : V} (q : G.Walk u v), u ∈ d.blocks i → (∀ z ∈ q.support, z ≠ s₁) →
      ∀ z ∈ q.support, z ∈ d.blocks i
  | u, _, .nil, hu, _, z, hz => by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hu
  | u, _, .cons hadj q', hu, hne, z, hz => by
    have hu_ne : u ≠ s₁ := hne u (by simp)
    obtain ⟨j, huj, hnextj⟩ := d.adj_iff _ _ hadj
    have hij : j = i := d.eq_of_mem_of_ne huj hu hu_ne
    subst hij
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact hu
    · exact starBlockData_walk_stay_in_block d q' hnextj (fun w hw ↦ hne w (by simp [hw])) z hz'

private lemma liftWalk_induce {V : Type*} {G : SimpleGraph V} {S : Set V} :
    ∀ {u v : V} (q : G.Walk u v) (hu : u ∈ S) (hv : v ∈ S), (∀ z ∈ q.support, z ∈ S) →
      ∃ q' : (G.induce S).Walk ⟨u, hu⟩ ⟨v, hv⟩,
        q'.length = q.length ∧ q'.support.map Subtype.val = q.support ∧
        q'.edges.map (Sym2.map Subtype.val) = q.edges
  | _, _, .nil, _, _, _ => ⟨.nil, rfl, rfl, rfl⟩
  | _, _, .cons hadj q', hu, hv, hS => by
    have hnext : _ ∈ S := hS _ (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support q'))
    obtain ⟨q'', hlen, hsupp, hedges⟩ :=
      liftWalk_induce q' hnext hv (fun z hz ↦ hS z (by simp [hz]))
    exact ⟨.cons (show (G.induce S).Adj ⟨_, hu⟩ ⟨_, hnext⟩ from hadj) q'',
      by simp [hlen], by simp [hsupp], by simp [hedges]⟩

/-- A graph with a `StarBlockData` is `C_{≥ a}`-free if and only if each induced block is. -/
theorem StarBlockData.isLongCycleFree_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V} {s₁ : V}
    (d : StarBlockData G s₁) (a : ℕ) :
    G.IsLongCycleFree a ↔ ∀ i : Fin d.h, (G.induce (d.blocks i : Set V)).IsLongCycleFree a := by
  refine ⟨fun hG i ↦ hG.induce _, fun hblocks ↦ ?_⟩
  rw [SimpleGraph.isLongCycleFree_def]; intro u c hc
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  have hex_blk : ∃ i : Fin d.h, ∀ z ∈ c.support, z ∈ d.blocks i := by
    by_cases hs₁ : s₁ ∈ c.support
    · obtain ⟨_, p, hp, _, hp_supp⟩ := hc.exists_isPath_from_mem_support hs₁
      cases p with
      | nil =>
        have hmem1 : c.getVert 1 ∈ c.support := SimpleGraph.Walk.getVert_mem_support c 1
        have hmem0 : c.getVert 0 ∈ c.support := SimpleGraph.Walk.getVert_mem_support c 0
        have hadj01 := c.adj_getVert_succ (i := 0) (by omega)
        have h0 := (hp_supp (c.getVert 0)).mpr hmem0
        have h1 := (hp_supp (c.getVert 1)).mpr hmem1
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at h0 h1
        rw [h0, h1] at hadj01; exact (G.loopless.irrefl s₁ hadj01).elim
      | @cons _ y _ _ q =>
        have hq_ne : ∀ z ∈ q.support, z ≠ s₁ := fun z hz hzs ↦
          (List.nodup_cons.mp hp.support_nodup).1 (hzs ▸ hz)
        obtain ⟨i, hyi⟩ := d.cover y
        refine ⟨i, fun z hz ↦ ?_⟩
        rcases List.mem_cons.mp ((hp_supp z).mpr hz) with rfl | hzq
        · exact d.s₁_mem i
        · exact starBlockData_walk_stay_in_block d q hyi hq_ne z hzq
    · obtain ⟨i, hui⟩ := d.cover u
      exact ⟨i, starBlockData_walk_stay_in_block d c hui (fun z hz hzs ↦ hs₁ (hzs ▸ hz))⟩
  obtain ⟨i, hci⟩ := hex_blk
  have huB : u ∈ (d.blocks i : Set V) := hci u (SimpleGraph.Walk.start_mem_support c)
  obtain ⟨c', hlen, hsupp, hedges⟩ := liftWalk_induce c huB huB hci
  have hc' : c'.IsCycle := by
    refine ⟨⟨⟨by have hnd := hc.edges_nodup; rw [← hedges] at hnd
                 exact List.Nodup.of_map _ hnd⟩,
      fun hnil ↦ by rw [hnil] at hlen; simp at hlen; omega⟩, ?_⟩
    have hnd := hc.support_nodup
    rw [← show c'.support.tail.map Subtype.val = c.support.tail by rw [List.map_tail, hsupp]] at hnd
    exact List.Nodup.of_map _ hnd
  have hlt := (SimpleGraph.isLongCycleFree_def _ _).mp (hblocks i) c' hc'
  omega

/-- For `r ≥ 2`, the `r`-cliques of a graph with a `StarBlockData` are partitioned by its blocks. -/
theorem StarBlockData.card_cliqueFinset_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s₁ : V} (d : StarBlockData G s₁)
    {r : ℕ} (hr : 2 ≤ r) :
    (G.cliqueFinset r).card = ∑ i : Fin d.h, (G.cliqueFinsetOn (d.blocks i) r).card := by
  have hpart : G.cliqueFinset r =
      Finset.univ.biUnion fun i : Fin d.h ↦ G.cliqueFinsetOn (d.blocks i) r := by
    ext T
    simp only [SimpleGraph.mem_cliqueFinset_iff, Finset.mem_biUnion, Finset.mem_univ, true_and,
      SimpleGraph.mem_cliqueFinsetOn_iff]
    refine ⟨fun hT ↦ ?_, fun ⟨_, _, hT⟩ ↦ hT⟩
    have hex_ne : ∃ v ∈ T, v ≠ s₁ := by
      by_contra hall; push Not at hall
      have hsub : T ⊆ {s₁} := fun v hv ↦ Finset.mem_singleton.mpr (hall v hv)
      have := Finset.card_le_card hsub; rw [hT.2, Finset.card_singleton] at this; omega
    obtain ⟨v, hvT, hvne⟩ := hex_ne
    obtain ⟨i, hvi⟩ := d.cover v
    refine ⟨i, fun w hwT ↦ ?_, hT⟩
    by_cases hwv : w = v
    · exact hwv ▸ hvi
    · by_cases hws : w = s₁
      · exact hws ▸ d.s₁_mem i
      · obtain ⟨j, hvj, hwj⟩ := d.adj_iff v w (hT.1 hvT hwT (Ne.symm hwv))
        exact (d.eq_of_mem_of_ne hvj hvi hvne) ▸ hwj
  rw [hpart, Finset.card_biUnion]
  intro i _ j _ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
  intro T hTi hTj
  rw [SimpleGraph.mem_cliqueFinsetOn_iff] at hTi hTj
  have hsub : T ⊆ {s₁} := by
    rw [← d.pairwise_inter i j hij]; exact Finset.subset_inter hTi.1 hTj.1
  have := Finset.card_le_card hsub; rw [hTi.2.2, Finset.card_singleton] at this; omega

private lemma maxMatchedOn_induce_eq {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    (G.induce (S : Set V)).maxMatchedOn Finset.univ = G.maxMatchedOn S := by
  classical
  let s : Set V := S
  apply le_antisymm
  · obtain ⟨m, hm, hmax⟩ := (G.induce s).exists_isMatchOn_maxMatchedOn Finset.univ
    rw [← hmax]
    let m' : V → Option V := fun v ↦
      if hv : v ∈ S then (m ⟨v, hv⟩).map Subtype.val else none
    have hm_def := (SimpleGraph.isMatchOn_def (G.induce s) Finset.univ m).mp hm
    have hm' : G.IsMatchOn S m' := by
      rw [SimpleGraph.isMatchOn_def]; refine ⟨fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
      · simp only [m'] at huv; split_ifs at huv with hu
        rcases hmu : m ⟨u, hu⟩ with _ | ⟨w, hw⟩
        · simp [hmu] at huv
        · simp only [hmu, Option.map_some, Option.some.injEq] at huv; subst huv
          exact ⟨hu, hw, (hm_def.1 ⟨u, hu⟩ ⟨w, hw⟩ hmu).2.2⟩
      · simp only [m'] at huv ⊢; split_ifs at huv with hu
        rcases hmu : m ⟨u, hu⟩ with _ | ⟨w, hw⟩
        · simp [hmu] at huv
        · simp only [hmu, Option.map_some, Option.some.injEq] at huv; subst huv
          have hwS : w ∈ S := hw
          simp [hwS, hm_def.2 ⟨u, hu⟩ ⟨w, hw⟩ hmu]
    have hcard : matchedOn (Finset.univ : Finset s) m = matchedOn S m' := by
      rw [SimpleGraph.matchedOn_def, SimpleGraph.matchedOn_def]
      refine Finset.card_bij (fun x _ ↦ x.1) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun v hv ↦ ?_)
      · rw [Finset.mem_filter] at hx ⊢
        have hxS : x.1 ∈ S := x.2
        refine ⟨hxS, ?_⟩
        simp only [m', hxS, dite_true, Option.isSome_map]
        exact hx.2
      · rw [Finset.mem_filter] at hv
        refine ⟨⟨v, hv.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        simpa [m', hv.1] using hv.2
    rw [hcard]; exact SimpleGraph.matchedOn_le_maxMatchedOn hm'
  · obtain ⟨m, hm, hmax⟩ := G.exists_isMatchOn_maxMatchedOn S
    rw [← hmax]
    have hm_def := (SimpleGraph.isMatchOn_def G S m).mp hm
    let m' : s → Option s := fun x ↦
      if h : ∃ y, m x.1 = some y then
        some ⟨h.choose, (hm_def.1 x.1 h.choose h.choose_spec).2.1⟩
      else none
    have hm' : (G.induce s).IsMatchOn Finset.univ m' := by
      rw [SimpleGraph.isMatchOn_def]; refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
      · simp only [m'] at hxy; split_ifs at hxy with hx
        injection hxy with hy; subst hy
        exact ⟨Finset.mem_univ _, Finset.mem_univ _, (hm_def.1 x.1 hx.choose hx.choose_spec).2.2⟩
      · simp only [m'] at hxy ⊢; split_ifs at hxy with hx
        injection hxy with hy; subst hy
        have hback : m hx.choose = some x.1 := hm_def.2 x.1 hx.choose hx.choose_spec
        have h2 : ∃ z, m hx.choose = some z := ⟨x.1, hback⟩
        simp only [h2, dite_true]
        exact congrArg some (Subtype.ext (Option.some.inj (h2.choose_spec.symm.trans hback)))
    have hcard : matchedOn S m = matchedOn (Finset.univ : Finset s) m' := by
      rw [SimpleGraph.matchedOn_def, SimpleGraph.matchedOn_def]
      refine Finset.card_bij (fun v hv ↦ ⟨v, (Finset.mem_filter.mp hv).1⟩) (fun v hv ↦ ?_)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun x hx ↦ ?_)
      · rw [Finset.mem_filter] at hv ⊢
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hv.2
        have h1 : ∃ y, m v = some y := ⟨w, hw⟩
        exact ⟨Finset.mem_univ _, by simp [m', h1]⟩
      · rw [Finset.mem_filter] at hx
        refine ⟨x.1, Finset.mem_filter.mpr ⟨x.2, ?_⟩, rfl⟩
        simp only [m'] at hx; split_ifs at hx with h
        · obtain ⟨y, hy⟩ := h; simp [hy]
        · simp at hx
    rw [hcard]; exact SimpleGraph.matchedOn_le_maxMatchedOn hm'

/-- Exact matching-number decomposition of a star-block graph whose hub `s₁` is covered by every
maximum matching of the first block `B₁ = d.blocks ⟨0, d.h_pos⟩`. -/
theorem StarBlockData.matchingNumber_eq_of_covered {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {s₁ : V} (d : StarBlockData G s₁)
    (hcov : ((G.induce (d.blocks ⟨0, d.h_pos⟩ : Set V)).induce
      ({⟨s₁, d.s₁_mem ⟨0, d.h_pos⟩⟩}ᶜ : Set (d.blocks ⟨0, d.h_pos⟩ : Set V))).matchingNumber + 1 =
        (G.induce (d.blocks ⟨0, d.h_pos⟩ : Set V)).matchingNumber) :
    G.matchingNumber =
      (G.induce (d.blocks ⟨0, d.h_pos⟩ : Set V)).matchingNumber +
        ∑ i : {i : Fin d.h // i.1 ≠ 0},
          (G.induce ((d.blocks i.1).erase s₁ : Set V)).matchingNumber := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let i0 : Fin d.h := ⟨0, d.h_pos⟩
  let B0 : Finset V := d.blocks i0
  let B' (i : {i : Fin d.h // i.1 ≠ 0}) : Finset V := (d.blocks i.1).erase s₁
  have hB0_eq : 2 * (G.induce (B0 : Set V)).matchingNumber = G.maxMatchedOn B0 := by
    rw [two_mul_matchingNumber_eq_maxMatchedOn, maxMatchedOn_induce_eq]
  have hB'_eq : ∀ i : {i : Fin d.h // i.1 ≠ 0},
      2 * (G.induce (B' i : Set V)).matchingNumber = G.maxMatchedOn (B' i) := fun i ↦ by
    rw [two_mul_matchingNumber_eq_maxMatchedOn, maxMatchedOn_induce_eq]
  have hB0del_eq :
      2 * ((G.induce (B0 : Set V)).induce
        ({⟨s₁, d.s₁_mem i0⟩}ᶜ : Set (B0 : Set V))).matchingNumber =
        G.maxMatchedOn (B0.erase s₁) := by
    let e : (({⟨s₁, d.s₁_mem i0⟩}ᶜ : Set (B0 : Set V)) : Type _) ≃
        ((B0.erase s₁ : Finset V) : Set V) :=
      { toFun := fun x ↦ ⟨x.1.1, Finset.mem_erase.mpr ⟨fun h ↦ x.2 (Subtype.ext h), x.1.2⟩⟩
        invFun := fun y ↦ ⟨⟨y.1, (Finset.mem_erase.mp y.2).2⟩,
          fun h ↦ (Finset.mem_erase.mp y.2).1 (congrArg Subtype.val h)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let iso : (G.induce (B0 : Set V)).induce ({⟨s₁, d.s₁_mem i0⟩}ᶜ : Set (B0 : Set V)) ≃g
        G.induce ((B0.erase s₁ : Finset V) : Set V) :=
      { toEquiv := e, map_rel_iff' := Iff.rfl }
    rw [iso.matchingNumber_eq, two_mul_matchingNumber_eq_maxMatchedOn, maxMatchedOn_induce_eq]
  have hdisj_0 : ∀ i : {i : Fin d.h // i.1 ≠ 0}, Disjoint B0 (B' i) := fun i ↦
    Finset.disjoint_left.mpr fun v hv0 hvi ↦ by
      have hv := Finset.mem_erase.mp hvi
      exact i.2 (congrArg Fin.val (d.eq_of_mem_of_ne hv.2 hv0 hv.1))
  have hdisj_pair : ∀ i j : {i : Fin d.h // i.1 ≠ 0}, i ≠ j → Disjoint (B' i) (B' j) :=
    fun i j hij ↦ Finset.disjoint_left.mpr fun v hvi hvj ↦ by
      have h1 := Finset.mem_erase.mp hvi; have h2 := Finset.mem_erase.mp hvj
      exact hij (Subtype.ext (d.eq_of_mem_of_ne h1.2 h2.2 h1.1))
  have hpart : ∀ v : V, (v ∈ B0) ∨ ∃ i : {i : Fin d.h // i.1 ≠ 0}, v ∈ B' i := fun v ↦ by
    by_cases hv : v ∈ B0
    · exact Or.inl hv
    · obtain ⟨i, hvi⟩ := d.cover v
      have hi0 : i.1 ≠ 0 := fun h ↦ hv (by rwa [show i = i0 from Fin.ext h] at hvi)
      have hvs : v ≠ s₁ := fun h ↦ hv (h ▸ d.s₁_mem i0)
      exact Or.inr ⟨⟨i, hi0⟩, Finset.mem_erase.mpr ⟨hvs, hvi⟩⟩
  apply le_antisymm
  · suffices h2 : G.maxMatchedOn Finset.univ ≤
        G.maxMatchedOn B0 + ∑ i : {i : Fin d.h // i.1 ≠ 0}, G.maxMatchedOn (B' i) by
      have hm := two_mul_matchingNumber_eq_maxMatchedOn G
      rw [← hB0_eq] at h2; simp_rw [← hB'_eq] at h2; rw [← Finset.mul_sum] at h2
      change G.matchingNumber ≤ (G.induce (B0 : Set V)).matchingNumber +
        ∑ i : {i : Fin d.h // i.1 ≠ 0}, (G.induce (B' i : Set V)).matchingNumber
      omega
    obtain ⟨m, hm, hmax⟩ := G.exists_isMatchOn_maxMatchedOn Finset.univ
    rw [← hmax]; have hm_def := (SimpleGraph.isMatchOn_def G Finset.univ m).mp hm
    let mB' (i : {i : Fin d.h // i.1 ≠ 0}) : V → Option V := fun v ↦
      if v ∈ B' i ∧ ∃ w ∈ B' i, m v = some w then m v else none
    have hmB' : ∀ i, G.IsMatchOn (B' i) (mB' i) := fun i ↦ by
      rw [SimpleGraph.isMatchOn_def]; refine ⟨fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
      · simp only [mB'] at huv; split_ifs at huv with hu
        exact ⟨hu.1, by obtain ⟨w, hw, hmw⟩ := hu.2; rw [hmw] at huv
                        injection huv with h; exact h ▸ hw, (hm_def.1 u v huv).2.2⟩
      · simp only [mB'] at huv ⊢; split_ifs at huv with hu
        obtain ⟨w, hw, hmw⟩ := hu.2; rw [hmw] at huv; injection huv with h; subst h
        have hback := hm_def.2 u w hmw
        simp [hw, hu.1, hback]
    have hleB' : ∀ i, matchedOn (B' i) (mB' i) ≤ G.maxMatchedOn (B' i) := fun i ↦
      SimpleGraph.matchedOn_le_maxMatchedOn (hmB' i)
    by_cases hs₁_out : ∃ w, w ∉ B0 ∧ m s₁ = some w
    · obtain ⟨w₀, hw₀_notB0, hms₁⟩ := hs₁_out
      let m0 : V → Option V :=
        fun v ↦ if v ∈ B0.erase s₁ ∧ ∃ w ∈ B0.erase s₁, m v = some w then m v else none
      have hmB0del : G.IsMatchOn (B0.erase s₁) m0 := by
        rw [SimpleGraph.isMatchOn_def]; refine ⟨fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
        · simp only [m0] at huv; split_ifs at huv with hu
          obtain ⟨w, hw, hmw⟩ := hu.2; rw [hmw] at huv; injection huv with h; subst h
          exact ⟨hu.1, hw, (hm_def.1 u w hmw).2.2⟩
        · simp only [m0] at huv ⊢; split_ifs at huv with hu
          obtain ⟨w, hw, hmw⟩ := hu.2; rw [hmw] at huv; injection huv with h; subst h
          have hback := hm_def.2 u w hmw
          have hcond : w ∈ B0.erase s₁ ∧ ∃ z ∈ B0.erase s₁, m w = some z :=
            ⟨hw, u, hu.1, hback⟩
          rw [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim, hback]
      have hcard_split : matchedOn Finset.univ m ≤
          2 + matchedOn (B0.erase s₁) m0 +
            ∑ i : {i : Fin d.h // i.1 ≠ 0}, matchedOn (B' i) (mB' i) := by
        rw [SimpleGraph.matchedOn_def, SimpleGraph.matchedOn_def]
        simp_rw [SimpleGraph.matchedOn_def]
        set S_all := Finset.univ.filter fun v : V ↦ (m v).isSome
        set S_0 := (B0.erase s₁).filter fun v ↦ (m0 v).isSome
        let S_i (i : {i : Fin d.h // i.1 ≠ 0}) := (B' i).filter fun v ↦ (mB' i v).isSome
        have hsub : S_all ⊆ ({s₁, w₀} : Finset V) ∪ (S_0 ∪ Finset.univ.biUnion S_i) := by
          intro v hv
          obtain ⟨w, hmw⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hv).2
          by_cases hvs : v = s₁
          · subst hvs; exact Finset.mem_union_left _ (by simp)
          · by_cases hvw : v = w₀
            · subst hvw; exact Finset.mem_union_left _ (by simp)
            · have hws : w ≠ s₁ := fun h ↦
                hvw (Option.some.inj ((h ▸ hm_def.2 v w hmw).symm.trans hms₁))
              have hadj := (hm_def.1 v w hmw).2.2
              obtain ⟨j, hvj, hwj⟩ := d.adj_iff v w hadj
              by_cases hj0 : j.1 = 0
              · have hjeq : j = i0 := Fin.ext hj0; subst hjeq
                have hv' : v ∈ B0.erase s₁ := Finset.mem_erase.mpr ⟨hvs, hvj⟩
                have hw' : w ∈ B0.erase s₁ := Finset.mem_erase.mpr ⟨hws, hwj⟩
                refine Finset.mem_union_right _ (Finset.mem_union_left _
                  (Finset.mem_filter.mpr ⟨hv', ?_⟩))
                have hcond : v ∈ B0.erase s₁ ∧ ∃ z ∈ B0.erase s₁, m v = some z :=
                  ⟨hv', w, hw', hmw⟩
                dsimp only [m0]
                rw [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim, hmw]; rfl
              · let j' : {i : Fin d.h // i.1 ≠ 0} := ⟨j, hj0⟩
                have hv' : v ∈ B' j' := Finset.mem_erase.mpr ⟨hvs, hvj⟩
                have hw' : w ∈ B' j' := Finset.mem_erase.mpr ⟨hws, hwj⟩
                refine Finset.mem_union_right _ (Finset.mem_union_right _
                  (Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ _,
                    Finset.mem_filter.mpr ⟨hv', ?_⟩⟩))
                have hcond : v ∈ B' j' ∧ ∃ z ∈ B' j', m v = some z := ⟨hv', w, hw', hmw⟩
                dsimp only [mB']
                rw [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim, hmw]; rfl
        calc S_all.card ≤ (({s₁, w₀} : Finset V) ∪ (S_0 ∪ Finset.univ.biUnion S_i)).card :=
              Finset.card_le_card hsub
          _ ≤ ({s₁, w₀} : Finset V).card + (S_0 ∪ Finset.univ.biUnion S_i).card :=
              Finset.card_union_le _ _
          _ ≤ 2 + (S_0.card + (Finset.univ.biUnion S_i).card) := by
              have hpair : ({s₁, w₀} : Finset V).card ≤ 2 := Finset.card_le_two
              have hu := Finset.card_union_le S_0 (Finset.univ.biUnion S_i); omega
          _ ≤ 2 + S_0.card + ∑ i, (S_i i).card := by
              have hbi := Finset.card_biUnion_le (s := Finset.univ) (t := S_i); omega
      have h0le := SimpleGraph.matchedOn_le_maxMatchedOn hmB0del
      have hsumle := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hleB' i
      change ((G.induce (B0 : Set V)).induce
        ({⟨s₁, d.s₁_mem i0⟩}ᶜ : Set (B0 : Set V))).matchingNumber + 1 =
          (G.induce (B0 : Set V)).matchingNumber at hcov
      have hcov2 : G.maxMatchedOn (B0.erase s₁) + 2 = G.maxMatchedOn B0 := by omega
      omega
    · push Not at hs₁_out
      let m0 : V → Option V := fun v ↦ if v ∈ B0 ∧ ∃ w ∈ B0, m v = some w then m v else none
      have hm0 : G.IsMatchOn B0 m0 := by
        rw [SimpleGraph.isMatchOn_def]; refine ⟨fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
        · simp only [m0] at huv; split_ifs at huv with hu
          obtain ⟨w, hw, hmw⟩ := hu.2; rw [hmw] at huv; injection huv with h; subst h
          exact ⟨hu.1, hw, (hm_def.1 u w hmw).2.2⟩
        · simp only [m0] at huv ⊢; split_ifs at huv with hu
          obtain ⟨w, hw, hmw⟩ := hu.2; rw [hmw] at huv; injection huv with h; subst h
          have hback := hm_def.2 u w hmw
          have hcond : w ∈ B0 ∧ ∃ z ∈ B0, m w = some z := ⟨hw, u, hu.1, hback⟩
          rw [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim, hback]
      have hcard_split : matchedOn Finset.univ m ≤
          matchedOn B0 m0 + ∑ i : {i : Fin d.h // i.1 ≠ 0}, matchedOn (B' i) (mB' i) := by
        rw [SimpleGraph.matchedOn_def, SimpleGraph.matchedOn_def]
        simp_rw [SimpleGraph.matchedOn_def]
        set S_all := Finset.univ.filter fun v : V ↦ (m v).isSome
        set S_0 := B0.filter fun v ↦ (m0 v).isSome
        let S_i (i : {i : Fin d.h // i.1 ≠ 0}) := (B' i).filter fun v ↦ (mB' i v).isSome
        have hsub : S_all ⊆ S_0 ∪ Finset.univ.biUnion S_i := by
          intro v hv
          obtain ⟨w, hmw⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hv).2
          by_cases hvs : v = s₁
          · have hvB0 : v ∈ B0 := hvs ▸ d.s₁_mem i0
            have hwB0 : w ∈ B0 := by by_contra hnot; exact hs₁_out w hnot (hvs ▸ hmw)
            have hcond : v ∈ B0 ∧ ∃ z ∈ B0, m v = some z := ⟨hvB0, w, hwB0, hmw⟩
            refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvB0, ?_⟩)
            dsimp only [m0]; rw [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim, hmw]; rfl
          · by_cases hws : w = s₁
            · have hwB0 : w ∈ B0 := hws ▸ d.s₁_mem i0
              have hvB0 : v ∈ B0 := by
                by_contra hnot; exact hs₁_out v hnot (hws ▸ hm_def.2 v w hmw)
              have hcond : v ∈ B0 ∧ ∃ z ∈ B0, m v = some z := ⟨hvB0, w, hwB0, hmw⟩
              refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvB0, ?_⟩)
              dsimp only [m0]; rw [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim, hmw]; rfl
            · obtain ⟨j, hvj, hwj⟩ := d.adj_iff v w (hm_def.1 v w hmw).2.2
              by_cases hj0 : j.1 = 0
              · have hjeq : j = i0 := Fin.ext hj0; subst hjeq
                have hcond : v ∈ B0 ∧ ∃ z ∈ B0, m v = some z := ⟨hvj, w, hwj, hmw⟩
                refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvj, ?_⟩)
                dsimp only [m0]; rw [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim, hmw]; rfl
              · let j' : {i : Fin d.h // i.1 ≠ 0} := ⟨j, hj0⟩
                have hv' : v ∈ B' j' := Finset.mem_erase.mpr ⟨hvs, hvj⟩
                have hw' : w ∈ B' j' := Finset.mem_erase.mpr ⟨hws, hwj⟩
                have hcond : v ∈ B' j' ∧ ∃ z ∈ B' j', m v = some z := ⟨hv', w, hw', hmw⟩
                refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                  ⟨j', Finset.mem_univ _, Finset.mem_filter.mpr ⟨hv', ?_⟩⟩)
                dsimp only [mB']; rw [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim, hmw]; rfl
        calc S_all.card ≤ (S_0 ∪ Finset.univ.biUnion S_i).card := Finset.card_le_card hsub
          _ ≤ S_0.card + (Finset.univ.biUnion S_i).card := Finset.card_union_le _ _
          _ ≤ S_0.card + ∑ i, (S_i i).card :=
              Nat.add_le_add_left (Finset.card_biUnion_le (s := Finset.univ) (t := S_i)) _
      have h0le := SimpleGraph.matchedOn_le_maxMatchedOn hm0
      have hsumle := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hleB' i
      omega
  · suffices h2 : G.maxMatchedOn B0 + ∑ i : {i : Fin d.h // i.1 ≠ 0}, G.maxMatchedOn (B' i) ≤
        G.maxMatchedOn Finset.univ by
      have hm := two_mul_matchingNumber_eq_maxMatchedOn G
      rw [← hB0_eq] at h2; simp_rw [← hB'_eq] at h2; rw [← Finset.mul_sum] at h2
      change (G.induce (B0 : Set V)).matchingNumber +
        ∑ i : {i : Fin d.h // i.1 ≠ 0}, (G.induce (B' i : Set V)).matchingNumber ≤
        G.matchingNumber
      omega
    obtain ⟨m0, hm0, hmax0⟩ := G.exists_isMatchOn_maxMatchedOn B0
    have hex_i : ∀ i : {i : Fin d.h // i.1 ≠ 0},
        ∃ m, G.IsMatchOn (B' i) m ∧ matchedOn (B' i) m = G.maxMatchedOn (B' i) :=
      fun i ↦ G.exists_isMatchOn_maxMatchedOn (B' i)
    choose mi hmi hmaxi using hex_i
    let m : V → Option V := fun v ↦
      if v ∈ B0 then m0 v
      else if h : ∃ i : {i : Fin d.h // i.1 ≠ 0}, v ∈ B' i then mi h.choose v
      else none
    have hm_B0 : ∀ v ∈ B0, m v = m0 v := fun v hv ↦ by simp [m, hv]
    have hm_Bi : ∀ (i : {i : Fin d.h // i.1 ≠ 0}), ∀ v ∈ B' i, m v = mi i v := fun i v hv ↦ by
      have hv0 : v ∉ B0 := Finset.disjoint_right.mp (hdisj_0 i) hv
      have hex : ∃ j : {i : Fin d.h // i.1 ≠ 0}, v ∈ B' j := ⟨i, hv⟩
      have heq : hex.choose = i := by
        by_contra hne; exact Finset.disjoint_left.mp (hdisj_pair _ _ hne) hex.choose_spec hv
      simp only [m, hv0, ite_false, hex, dite_true, heq]
    have hm : G.IsMatchOn Finset.univ m := by
      rw [SimpleGraph.isMatchOn_def]; refine ⟨fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
      · rcases hpart u with hu0 | ⟨i, hui⟩
        · rw [hm_B0 u hu0] at huv
          exact ⟨Finset.mem_univ _, Finset.mem_univ _,
            ((SimpleGraph.isMatchOn_def G B0 m0).mp hm0).1 u v huv |>.2.2⟩
        · rw [hm_Bi i u hui] at huv
          exact ⟨Finset.mem_univ _, Finset.mem_univ _,
            ((SimpleGraph.isMatchOn_def G (B' i) (mi i)).mp (hmi i)).1 u v huv |>.2.2⟩
      · rcases hpart u with hu0 | ⟨i, hui⟩
        · rw [hm_B0 u hu0] at huv
          have h1 := ((SimpleGraph.isMatchOn_def G B0 m0).mp hm0).1 u v huv
          rw [hm_B0 v h1.2.1]; exact ((SimpleGraph.isMatchOn_def G B0 m0).mp hm0).2 u v huv
        · rw [hm_Bi i u hui] at huv
          have h1 := ((SimpleGraph.isMatchOn_def G (B' i) (mi i)).mp (hmi i)).1 u v huv
          rw [hm_Bi i v h1.2.1]
          exact ((SimpleGraph.isMatchOn_def G (B' i) (mi i)).mp (hmi i)).2 u v huv
    have hmatched : matchedOn B0 m0 + ∑ i : {i : Fin d.h // i.1 ≠ 0}, matchedOn (B' i) (mi i) =
        matchedOn Finset.univ m := by
      rw [SimpleGraph.matchedOn_def, SimpleGraph.matchedOn_def]
      simp_rw [SimpleGraph.matchedOn_def]
      set S0 := B0.filter fun v ↦ (m0 v).isSome
      let Si (i : {i : Fin d.h // i.1 ≠ 0}) := (B' i).filter fun v ↦ (mi i v).isSome
      have hdisj_S0 : Disjoint S0 (Finset.univ.biUnion Si) :=
        Finset.disjoint_left.mpr fun v hv0 hvi ↦ by
          obtain ⟨i, _, hvi'⟩ := Finset.mem_biUnion.mp hvi
          exact Finset.disjoint_left.mp (hdisj_0 i) (Finset.mem_filter.mp hv0).1
            (Finset.mem_filter.mp hvi').1
      have hdisj_Si : ((Finset.univ : Finset {i : Fin d.h // i.1 ≠ 0}) :
          Set {i : Fin d.h // i.1 ≠ 0}).PairwiseDisjoint Si := fun i _ j _ hij ↦ by
        dsimp only [Function.onFun]
        exact Finset.disjoint_left.mpr fun v hvi hvj ↦
          Finset.disjoint_left.mp (hdisj_pair i j hij)
            (Finset.mem_filter.mp hvi).1 (Finset.mem_filter.mp hvj).1
      rw [← Finset.card_biUnion hdisj_Si, ← Finset.card_union_of_disjoint hdisj_S0]
      congr 1; ext v
      simp only [S0, Si, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_filter]
      rcases hpart v with hv0 | ⟨i, hvi⟩
      · rw [hm_B0 v hv0]
        refine ⟨fun h ↦ h.elim (fun h' ↦ h'.2) fun ⟨j, hj⟩ ↦
            (Finset.disjoint_left.mp (hdisj_0 j) hv0 hj.1).elim,
          fun h ↦ Or.inl ⟨hv0, h⟩⟩
      · rw [hm_Bi i v hvi]
        refine ⟨fun h ↦ h.elim (fun h' ↦ (Finset.disjoint_left.mp (hdisj_0 i) h'.1 hvi).elim)
            fun ⟨j, hj⟩ ↦ by
              have hij : j = i := by
                by_contra hne; exact Finset.disjoint_left.mp (hdisj_pair j i hne) hj.1 hvi
              exact hij ▸ hj.2,
          fun h ↦ Or.inr ⟨i, hvi, h⟩⟩
    rw [← hmax0]; simp_rw [← hmaxi]; rw [hmatched]
    exact SimpleGraph.matchedOn_le_maxMatchedOn hm

/-! ### Section 4: Block-Cut Tree Star Graph Construction and Lemma 2.1 -/

private lemma iso_connected_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.Connected ↔ H.Connected := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have : Nonempty W := ⟨e h.nonempty.some⟩
    exact ⟨fun u v ↦ by
      obtain ⟨p⟩ := h (e.symm u) (e.symm v)
      exact ⟨(p.map e.toHom).copy (e.apply_symm_apply u) (e.apply_symm_apply v)⟩⟩
  · have : Nonempty V := ⟨e.symm h.nonempty.some⟩
    exact ⟨fun u v ↦ by
      obtain ⟨p⟩ := h (e u) (e v)
      exact ⟨(p.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v)⟩⟩

private lemma iso_isCutVertex_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) : G.IsCutVertex v ↔ H.IsCutVertex (e v) := by
  rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support,
    SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
  refine ⟨fun ⟨u, w, huv, hwv, ⟨p⟩, hall⟩ ↦
      ⟨e u, e w, e.injective.ne huv, e.injective.ne hwv, ⟨p.map e.toHom⟩, fun q ↦ ?_⟩,
    fun ⟨u, w, huv, hwv, ⟨p⟩, hall⟩ ↦
      ⟨e.symm u, e.symm w,
        fun h ↦ huv (by simpa using congrArg e h),
        fun h ↦ hwv (by simpa using congrArg e h),
        ⟨(p.map e.symm.toHom).copy rfl rfl⟩, fun q ↦ ?_⟩⟩
  · have hmem := hall ((q.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply w))
    rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map] at hmem
    obtain ⟨z, hz, hzv⟩ := List.mem_map.mp hmem
    exact (by rw [← hzv]; exact (e.apply_symm_apply z).symm : z = e v) ▸ hz
  · have hmem := hall ((q.map e.toHom).copy (e.apply_symm_apply u) (e.apply_symm_apply w))
    rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map] at hmem
    obtain ⟨z, hz, hzv⟩ := List.mem_map.mp hmem
    exact (e.injective hzv) ▸ hz

private lemma card_cliqueFinset_eq_sum_blocks {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] [Fintype H.BlockVertex]
    (blk : H.BlockVertex → Finset V) (hblk : ∀ B, (blk B : Set V) = (B : Set V))
    {r : ℕ} (hr : 2 ≤ r) :
    (H.cliqueFinset r).card =
      ∑ B : H.BlockVertex, (H.cliqueFinsetOn (blk B) r).card := by
  have hpart : H.cliqueFinset r =
      Finset.univ.biUnion fun B : H.BlockVertex ↦ H.cliqueFinsetOn (blk B) r := by
    ext T
    simp only [SimpleGraph.mem_cliqueFinset_iff, Finset.mem_biUnion, Finset.mem_univ, true_and,
      SimpleGraph.mem_cliqueFinsetOn_iff]
    refine ⟨fun hT ↦ ?_, fun ⟨_, _, hT⟩ ↦ hT⟩
    have hTconn : (H.induce (T : Set V)).Connected := by
      have hne : T.Nonempty := Finset.card_pos.mp (by rw [hT.2]; omega)
      have : Nonempty (T : Set V) := ⟨⟨hne.choose, hne.choose_spec⟩⟩
      refine ⟨fun x y ↦ ?_⟩
      by_cases hxy : x = y
      · rw [hxy]
      · exact SimpleGraph.Adj.reachable (hT.1 x.2 y.2 (fun h ↦ hxy (Subtype.ext h)))
    have hTnocut : ∀ x : (T : Set V), ¬ (H.induce (T : Set V)).IsCutVertex x := fun x ↦ by
      rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
      rintro ⟨u, w, hux, hwx, _, hall⟩
      rcases ne_or_eq u w with hne | rfl
      · have hadj : (H.induce (T : Set V)).Adj u w := hT.1 u.2 w.2 (fun h ↦ hne (Subtype.ext h))
        have hmem := hall (SimpleGraph.Walk.cons hadj .nil)
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · exact hux rfl
        · exact hwx rfl
      · have hmem := hall SimpleGraph.Walk.nil
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hmem
        exact hux hmem.symm
    obtain ⟨B, hB, hTB⟩ := SimpleGraph.exists_isBlock_superset hTconn hTnocut
    refine ⟨⟨B, hB⟩, fun v hv ↦ ?_, hT⟩
    have hmem : v ∈ (blk ⟨B, hB⟩ : Set V) := (hblk ⟨B, hB⟩).symm ▸ hTB hv
    exact Finset.mem_coe.mp hmem
  rw [hpart, Finset.card_biUnion]
  intro B _ C _ hBC; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
  intro T hTB hTC
  rw [SimpleGraph.mem_cliqueFinsetOn_iff] at hTB hTC
  have hsub : (T : Set V) ⊆ (B : Set V) ∩ (C : Set V) := fun v hv ↦
    ⟨(hblk B) ▸ (Finset.mem_coe.mpr (hTB.1 hv)), (hblk C) ▸ (Finset.mem_coe.mpr (hTC.1 hv))⟩
  have hss := B.2.inter_subsingleton C.2 (fun h ↦ hBC (Subtype.ext h))
  have hTss : (T : Set V).Subsingleton := hss.anti hsub
  have := Finset.card_le_one.mpr fun x hx y hy ↦ hTss hx hy
  rw [hTB.2.2] at this; omega

/-- **Star Graph Construction and Lemma 2.1**: given any finite connected graph `H` on at least `2`
vertices, any block `B₁` of `H`, and any vertex `u₁ ∈ B₁`, there exists the star graph
`S = St(H, B₁, u₁)` with a `StarBlockData S u₁` having the exact same number of blocks, identical
first block `B₁`, block-by-block induced isomorphisms preserving vertices outside the parent
cut-vertex, Lemma 2.1's matching bound for matchings not covering `u₁` outside `B₁`, preservation of
`IsLongCycleFree a`, and preservation of the number of `r`-cliques for all `r ≥ 2`. -/
theorem exists_starGraph_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hcard : 2 ≤ Fintype.card V) (hconn : H.Connected)
    (B₁ : Set V) (hB₁ : H.IsBlock B₁) (u₁ : V) (hu₁ : u₁ ∈ B₁) :
    ∃ (S : SimpleGraph V) (_ : DecidableRel S.Adj) (d : StarBlockData S u₁),
      (d.blocks ⟨0, d.h_pos⟩ : Set V) = B₁ ∧
      S.induce B₁ = H.induce B₁ ∧
      d.h = Nat.card H.BlockVertex ∧
      (∀ i : Fin d.h, ∃ (B' : H.BlockVertex) (u' : V) (hu' : u' ∈ (B' : Set V)),
        (d.blocks i : Set V) \ {u₁} = (B' : Set V) \ {u'} ∧
        ∃ e : S.induce (d.blocks i : Set V) ≃g H.induce (B' : Set V),
          e ⟨u₁, d.s₁_mem i⟩ = ⟨u', hu'⟩) ∧
      (∀ M : S.Subgraph, M.IsMatching →
        (u₁ ∉ M.verts ∨ ∃ v ∈ B₁, M.Adj u₁ v) → M.coe.edgeSet.ncard ≤ H.matchingNumber) ∧
      (∀ a, H.IsLongCycleFree a → S.IsLongCycleFree a) ∧
      (∀ r, 2 ≤ r → (S.cliqueFinset r).card = (H.cliqueFinset r).card) := by
  classical
  have htree : H.blockCutGraph.IsTree := H.blockCutGraph_isTree_iff.mpr hconn
  let b₁ : H.BlockVertex := ⟨B₁, hB₁⟩
  let uPath (x y : H.BlockCutVertex) : H.blockCutGraph.Walk x y :=
    (htree.existsUnique_path x y).choose
  have uPath_isPath : ∀ x y, (uPath x y).IsPath := fun x y ↦
    (htree.existsUnique_path x y).choose_spec.1
  have uPath_uniq : ∀ {x y} (p : H.blockCutGraph.Walk x y), p.IsPath → p = uPath x y :=
    fun p hp ↦ (htree.existsUnique_path _ _).choose_spec.2 p hp
  have hex_parent : ∀ (B : H.BlockVertex), B ≠ b₁ →
      ∃ c : H.CutVertex, ∃ hc : (c : V) ∈ (B : Set V),
        ∃ q : H.blockCutGraph.Walk (.inr c) (.inl b₁),
          uPath (.inl B) (.inl b₁) =
            .cons ((H.blockCutGraph_adj_block_cutVertex B c).mpr hc) q := by
    intro B hB
    generalize hp : uPath (.inl B) (.inl b₁) = p
    cases p with
    | nil => exact (hB rfl).elim
    | @cons _ y _ hadj q =>
      cases y with
      | inl C => exact (H.not_blockCutGraph_adj_block_block B C hadj).elim
      | inr c =>
        have hcB : (c : V) ∈ (B : Set V) := (H.blockCutGraph_adj_block_cutVertex B c).mp hadj
        exact ⟨c, hcB, q, rfl⟩
  let parentCut (B : H.BlockVertex) (hB : B ≠ b₁) : H.CutVertex := (hex_parent B hB).choose
  have parentCut_mem : ∀ (B : H.BlockVertex) (hB : B ≠ b₁),
      (parentCut B hB : V) ∈ (B : Set V) := fun B hB ↦ (hex_parent B hB).choose_spec.1
  have parentCut_spec : ∀ (B : H.BlockVertex) (hB : B ≠ b₁),
      ∃ q : H.blockCutGraph.Walk (.inr (parentCut B hB)) (.inl b₁),
        uPath (.inl B) (.inl b₁) =
          .cons ((H.blockCutGraph_adj_block_cutVertex B (parentCut B hB)).mpr
            (parentCut_mem B hB)) q := fun B hB ↦ (hex_parent B hB).choose_spec.2
  have parentCut_iff : ∀ (B : H.BlockVertex) (hB : B ≠ b₁) (c : H.CutVertex),
      (c : V) ∈ (B : Set V) →
      (c = parentCut B hB ↔ (.inl B : H.BlockCutVertex) ∉ (uPath (.inr c) (.inl b₁)).support) := by
    intro B hB c hcB
    constructor
    · rintro rfl
      obtain ⟨q, hq⟩ := parentCut_spec B hB
      have hp := uPath_isPath (.inl B) (.inl b₁)
      rw [hq] at hp
      have hq_path : q.IsPath := hp.of_cons
      have hq_eq : q = uPath (.inr (parentCut B hB)) (.inl b₁) := uPath_uniq q hq_path
      rw [← hq_eq]
      exact (List.nodup_cons.mp hp.support_nodup).1
    · intro hnot
      have hadj : H.blockCutGraph.Adj (.inl B) (.inr c) :=
        (H.blockCutGraph_adj_block_cutVertex B c).mpr hcB
      have hcons_path : (SimpleGraph.Walk.cons hadj (uPath (.inr c) (.inl b₁))).IsPath :=
        SimpleGraph.Walk.IsPath.cons (uPath_isPath (.inr c) (.inl b₁)) hnot
      have heq := uPath_uniq _ hcons_path
      obtain ⟨q, hq⟩ := parentCut_spec B hB
      rw [hq] at heq
      have h2 := congrArg (fun w ↦ w.getVert 1) heq
      simp only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero] at h2
      exact Sum.inr.inj h2
  let owned (B : H.BlockVertex) : Set V :=
    if hB : B = b₁ then B₁ else (B : Set V) \ {(parentCut B hB : V)}
  have howned_sub : ∀ B : H.BlockVertex, owned B ⊆ (B : Set V) := fun B ↦ by
    dsimp only [owned]; split_ifs with hB
    · subst hB; exact Set.Subset.rfl
    · exact Set.sdiff_subset
  have howned_disj : ∀ B C : H.BlockVertex, B ≠ C → Disjoint (owned B) (owned C) := by
    intro B C hBC
    rw [Set.disjoint_left]; intro v hvB hvC
    have hvB' : v ∈ (B : Set V) := howned_sub B hvB
    have hvC' : v ∈ (C : Set V) := howned_sub C hvC
    have hcut : H.IsCutVertex v := B.2.isCutVertex_of_ne C.2 (fun h ↦ hBC (Subtype.ext h)) hvB' hvC'
    let c : H.CutVertex := ⟨v, hcut⟩
    by_cases hBb₁ : B = b₁
    · have hCb₁ : C ≠ b₁ := fun h ↦ hBC (hBb₁.trans h.symm)
      have hadj : H.blockCutGraph.Adj (.inr c) (.inl b₁) :=
        (H.blockCutGraph_adj_cutVertex_block c b₁).mpr (hBb₁ ▸ hvB')
      have h1 : uPath (.inr c) (.inl b₁) = .cons hadj .nil :=
        (uPath_uniq (.cons hadj .nil) (SimpleGraph.Walk.IsPath.cons .nil (by simp))).symm
      have hnotC : (.inl C : H.BlockCutVertex) ∉ (uPath (.inr c) (.inl b₁)).support := by
        rw [h1]; simp [hCb₁]
      have hceq : c = parentCut C hCb₁ := (parentCut_iff C hCb₁ c hvC').mpr hnotC
      simp only [owned, hCb₁, dite_false, Set.mem_sdiff, Set.mem_singleton_iff] at hvC
      exact hvC.2 (congrArg Subtype.val hceq)
    · by_cases hCb₁ : C = b₁
      · have hadj : H.blockCutGraph.Adj (.inr c) (.inl b₁) :=
          (H.blockCutGraph_adj_cutVertex_block c b₁).mpr (hCb₁ ▸ hvC')
        have h1 : uPath (.inr c) (.inl b₁) = .cons hadj .nil :=
          (uPath_uniq (.cons hadj .nil) (SimpleGraph.Walk.IsPath.cons .nil (by simp))).symm
        have hnotB : (.inl B : H.BlockCutVertex) ∉ (uPath (.inr c) (.inl b₁)).support := by
          rw [h1]; simp [hBb₁]
        have hceq : c = parentCut B hBb₁ := (parentCut_iff B hBb₁ c hvB').mpr hnotB
        simp only [owned, hBb₁, dite_false, Set.mem_sdiff, Set.mem_singleton_iff] at hvB
        exact hvB.2 (congrArg Subtype.val hceq)
      · have hB_in : (.inl B : H.BlockCutVertex) ∈ (uPath (.inr c) (.inl b₁)).support := by
          by_contra hnot
          have hceq := (parentCut_iff B hBb₁ c hvB').mpr hnot
          simp only [owned, hBb₁, dite_false, Set.mem_sdiff, Set.mem_singleton_iff] at hvB
          exact hvB.2 (congrArg Subtype.val hceq)
        have hC_in : (.inl C : H.BlockCutVertex) ∈ (uPath (.inr c) (.inl b₁)).support := by
          by_contra hnot
          have hceq := (parentCut_iff C hCb₁ c hvC').mpr hnot
          simp only [owned, hCb₁, dite_false, Set.mem_sdiff, Set.mem_singleton_iff] at hvC
          exact hvC.2 (congrArg Subtype.val hceq)
        have hsecond : ∀ (D : H.BlockVertex), (c : V) ∈ (D : Set V) →
            (.inl D : H.BlockCutVertex) ∈ (uPath (.inr c) (.inl b₁)).support →
            (uPath (.inr c) (.inl b₁)).getVert 1 = .inl D := fun D hD hDin ↦ by
          have hadjD : H.blockCutGraph.Adj (.inr c) (.inl D) :=
            (H.blockCutGraph_adj_cutVertex_block c D).mpr hD
          have htake := (uPath_isPath (.inr c) (.inl b₁)).takeUntil hDin
          have heq1 : (uPath (.inr c) (.inl b₁)).takeUntil (.inl D) hDin = .cons hadjD .nil :=
            (uPath_uniq _ htake).trans
              (uPath_uniq _ (SimpleGraph.Walk.IsPath.cons .nil (by simp))).symm
          have hlen1 : ((uPath (.inr c) (.inl b₁)).takeUntil (.inl D) hDin).length = 1 := by
            rw [heq1]; rfl
          have hget : ((uPath (.inr c) (.inl b₁)).takeUntil (.inl D) hDin).getVert 1 = .inl D := by
            rw [heq1]; rfl
          have hgv := SimpleGraph.Walk.getVert_takeUntil (p := uPath (.inr c) (.inl b₁))
            (hw := hDin) (n := 1) (hn := by omega)
          exact hgv.symm.trans hget
        have heqB := hsecond B hvB' hB_in
        have heqC := hsecond C hvC' hC_in
        exact hBC (Sum.inl.inj (heqB.symm.trans heqC))
  have howned_cover : ∀ v : V, ∃ B : H.BlockVertex, v ∈ owned B := fun v ↦ by
    by_cases hv1 : v ∈ B₁
    · exact ⟨b₁, by simp [owned, hv1]⟩
    · by_cases hcut : H.IsCutVertex v
      · let c : H.CutVertex := ⟨v, hcut⟩
        generalize hr : uPath (.inr c) (.inl b₁) = r
        cases r with
        | @cons _ y _ hadj r' =>
          cases y with
          | inr c' => exact (H.not_blockCutGraph_adj_cutVertex_cutVertex c c' hadj).elim
          | inl B =>
            have hvB : v ∈ (B : Set V) := (H.blockCutGraph_adj_cutVertex_block c B).mp hadj
            have hBb₁ : B ≠ b₁ := fun h ↦
              hv1 (by have heq : (B : Set V) = B₁ := congrArg Subtype.val h; exact heq ▸ hvB)
            have hBin : (.inl B : H.BlockCutVertex) ∈ (uPath (.inr c) (.inl b₁)).support := by
              rw [hr]; exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support r')
            have hne : c ≠ parentCut B hBb₁ := fun h ↦
              (parentCut_iff B hBb₁ c hvB).mp h hBin
            refine ⟨B, ?_⟩
            simp only [owned, hBb₁, dite_false, Set.mem_sdiff, Set.mem_singleton_iff]
            exact ⟨hvB, fun h ↦ hne (Subtype.ext h)⟩
      · obtain ⟨B, hB, hvB⟩ := H.exists_isBlock_mem v
        have hBb₁ : (⟨B, hB⟩ : H.BlockVertex) ≠ b₁ := fun h ↦
          hv1 (by have heq : B = B₁ := congrArg Subtype.val h; exact heq ▸ hvB)
        refine ⟨⟨B, hB⟩, ?_⟩
        simp only [owned, hBb₁, dite_false, Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨hvB, fun h ↦ hcut (h ▸ (parentCut ⟨B, hB⟩ hBb₁).2)⟩
  have hu₁_not_owned : ∀ (B : H.BlockVertex), B ≠ b₁ → u₁ ∉ owned B := fun B hB hu ↦
    Set.disjoint_left.mp (howned_disj b₁ B (Ne.symm hB)) (by simp [owned, hu₁]) hu
  let starBlock (B : H.BlockVertex) : Set V :=
    if B = b₁ then B₁ else insert u₁ (owned B)
  have hu₁_mem_star : ∀ B : H.BlockVertex, u₁ ∈ starBlock B := fun B ↦ by
    dsimp only [starBlock]; split_ifs
    · exact hu₁
    · exact Set.mem_insert _ _
  let S : SimpleGraph V :=
    { Adj := fun x y ↦
        (x ∈ B₁ ∧ y ∈ B₁ ∧ H.Adj x y) ∨
        ∃ (B : H.BlockVertex) (hB : B ≠ b₁),
          (x ∈ owned B ∧ y ∈ owned B ∧ H.Adj x y) ∨
          (x = u₁ ∧ y ∈ owned B ∧ H.Adj (parentCut B hB : V) y) ∨
          (y = u₁ ∧ x ∈ owned B ∧ H.Adj x (parentCut B hB : V))
      symm := ⟨fun x y h ↦ by
        rcases h with ⟨hx, hy, hadj⟩ | ⟨B, hB, ⟨hx, hy, hadj⟩ | ⟨hx, hy, hadj⟩ | ⟨hy, hx, hadj⟩⟩
        · exact Or.inl ⟨hy, hx, hadj.symm⟩
        · exact Or.inr ⟨B, hB, Or.inl ⟨hy, hx, hadj.symm⟩⟩
        · exact Or.inr ⟨B, hB, Or.inr (Or.inr ⟨hx, hy, hadj.symm⟩)⟩
        · exact Or.inr ⟨B, hB, Or.inr (Or.inl ⟨hy, hx, hadj.symm⟩)⟩⟩
      loopless := ⟨fun x h ↦ by
        rcases h with ⟨_, _, hadj⟩ | ⟨B, hB, ⟨_, _, hadj⟩ | ⟨hx, hx2, _⟩ | ⟨hx, hx2, _⟩⟩
        · exact H.loopless.irrefl x hadj
        · exact H.loopless.irrefl x hadj
        · exact hu₁_not_owned B hB (hx ▸ hx2)
        · exact hu₁_not_owned B hB (hx ▸ hx2)⟩ }
  have hS_induce_B₁ : S.induce B₁ = H.induce B₁ := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    simp only [SimpleGraph.induce_adj, S]
    refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨hx, hy, h⟩⟩
    rcases h with ⟨_, _, hadj⟩ | ⟨B, hB, ⟨hxB, _, _⟩ | ⟨_, hyB, _⟩ | ⟨_, hxB, _⟩⟩
    · exact hadj
    · exact (Set.disjoint_left.mp (howned_disj b₁ B (Ne.symm hB)) (by simp [owned, hx]) hxB).elim
    · exact (Set.disjoint_left.mp (howned_disj b₁ B (Ne.symm hB)) (by simp [owned, hy]) hyB).elim
    · exact (Set.disjoint_left.mp (howned_disj b₁ B (Ne.symm hB)) (by simp [owned, hx]) hxB).elim
  have hS_edge_sub : ∀ x y : V, S.Adj x y →
      ((x ≠ u₁ ∧ y ≠ u₁) ∨ (x ∈ B₁ ∧ y ∈ B₁)) → H.Adj x y := by
    intro x y hxy hcond
    rcases hxy with ⟨_, _, hadj⟩ | ⟨B, hB, ⟨_, _, hadj⟩ | ⟨hx, hy, _⟩ | ⟨hy, hx, _⟩⟩
    · exact hadj
    · exact hadj
    · rcases hcond with ⟨hxne, _⟩ | ⟨_, hyB₁⟩
      · exact (hxne hx).elim
      · exact (Set.disjoint_left.mp (howned_disj b₁ B (Ne.symm hB))
          (by simp [owned, hyB₁]) hy).elim
    · rcases hcond with ⟨_, hyne⟩ | ⟨hxB₁, _⟩
      · exact (hyne hy).elim
      · exact (Set.disjoint_left.mp (howned_disj b₁ B (Ne.symm hB))
          (by simp [owned, hxB₁]) hx).elim
  have hS_iso_block : ∀ B : H.BlockVertex,
      ∃ (u' : V) (hu' : u' ∈ (B : Set V)),
        starBlock B \ {u₁} = (B : Set V) \ {u'} ∧
        ∃ e : S.induce (starBlock B) ≃g H.induce (B : Set V),
          e ⟨u₁, hu₁_mem_star B⟩ = ⟨u', hu'⟩ := by
    intro B
    by_cases hB : B = b₁
    · subst hB
      have hstar1 : starBlock b₁ = B₁ := by simp [starBlock]
      let e1 : S.induce (starBlock b₁) ≃g H.induce (b₁ : Set V) :=
        { toFun := fun x ↦ ⟨x.1, by simpa [starBlock] using x.2⟩
          invFun := fun x ↦ ⟨x.1, by simp [starBlock]⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := fun {x y} ↦ by
            have hx : x.1 ∈ B₁ := by simpa [starBlock] using x.2
            have hy : y.1 ∈ B₁ := by simpa [starBlock] using y.2
            have h := congrFun (congrFun (congrArg SimpleGraph.Adj hS_induce_B₁)
              ⟨x.1, hx⟩) ⟨y.1, hy⟩
            exact (iff_of_eq h).symm }
      exact ⟨u₁, hu₁, by rw [hstar1], e1, rfl⟩
    · refine ⟨(parentCut B hB : V), parentCut_mem B hB, ?_, ?_⟩
      · simp only [starBlock, hB, ite_false, owned, dite_false]
        ext v; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨hv, hvu₁⟩ ↦ hv.resolve_left hvu₁, fun ⟨hvB, hvp⟩ ↦
          ⟨Or.inr ⟨hvB, hvp⟩, fun h ↦ hu₁_not_owned B hB (by simp [owned, hB, h ▸ hvB, h ▸ hvp])⟩⟩
      · let f : ↥(starBlock B) → ↥(B : Set V) := fun x ↦
          if hx : x.1 = u₁ then ⟨(parentCut B hB : V), parentCut_mem B hB⟩
          else ⟨x.1, howned_sub B (by
            have hx' := x.2; simp only [starBlock, hB, ite_false, Set.mem_insert_iff] at hx'
            exact hx'.resolve_left hx)⟩
        let g : ↥(B : Set V) → ↥(starBlock B) := fun y ↦
          if hy : y.1 = (parentCut B hB : V) then ⟨u₁, hu₁_mem_star B⟩
          else ⟨y.1, by simp only [starBlock, hB, ite_false, owned, dite_false, Set.mem_insert_iff,
            Set.mem_sdiff, Set.mem_singleton_iff]; exact Or.inr ⟨y.2, hy⟩⟩
        have hfg : Function.LeftInverse g f := fun x ↦ by
          dsimp only [f, g]; by_cases hx : x.1 = u₁
          · simp only [hx, dite_true]; exact Subtype.ext hx.symm
          · have hx_ne : x.1 ≠ (parentCut B hB : V) := by
              have hx' := x.2
              simp only [starBlock, hB, ite_false, owned, dite_false,
                Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff] at hx'
              exact (hx'.resolve_left hx).2
            simp only [hx, dite_false, hx_ne]
        have hgf : Function.RightInverse g f := fun y ↦ by
          dsimp only [f, g]; by_cases hy : y.1 = (parentCut B hB : V)
          · simp only [hy, dite_true]; exact Subtype.ext hy.symm
          · have hy_ne : y.1 ≠ u₁ := fun h ↦
              hu₁_not_owned B hB (by simp [owned, hB, h ▸ y.2, h ▸ hy])
            simp only [hy, dite_false, hy_ne]
        refine ⟨{ toEquiv := ⟨f, g, hfg, hgf⟩, map_rel_iff' := ?_ }, by simp [f]⟩
        intro x y
        have hx_mem : x.1 = u₁ ∨ x.1 ∈ owned B := by
          have := x.2; simpa [starBlock, hB] using this
        have hy_mem : y.1 = u₁ ∨ y.1 ∈ owned B := by
          have := y.2; simpa [starBlock, hB] using this
        change H.Adj (f x).1 (f y).1 ↔ S.Adj x.1 y.1
        rcases hx_mem with hxu | hxB <;> rcases hy_mem with hyu | hyB
        · simp only [f, hxu, hyu, dite_true, SimpleGraph.irrefl]
        · have hyne : y.1 ≠ u₁ := fun h ↦ hu₁_not_owned B hB (h ▸ hyB)
          simp only [f, hxu, hyne, dite_true, dite_false]
          refine ⟨fun hadj ↦ Or.inr ⟨B, hB, Or.inr (Or.inl ⟨rfl, hyB, hadj⟩)⟩, fun hS ↦ ?_⟩
          rcases hS with ⟨_, hy1, _⟩ | ⟨C, hC, ⟨hxC, _, _⟩ | ⟨_, hyC, hadj⟩ | ⟨hyu', _, _⟩⟩
          · exact (Set.disjoint_left.mp (howned_disj b₁ B (Ne.symm hB))
              (by simp [owned, hy1]) hyB).elim
          · exact (hu₁_not_owned C hC hxC).elim
          · have hCB : C = B := by
              by_contra hne; exact Set.disjoint_left.mp (howned_disj C B hne) hyC hyB
            subst hCB; exact hadj
          · exact (hyne hyu').elim
        · have hxne : x.1 ≠ u₁ := fun h ↦ hu₁_not_owned B hB (h ▸ hxB)
          simp only [f, hxne, hyu, dite_false, dite_true]
          refine ⟨fun hadj ↦ Or.inr ⟨B, hB, Or.inr (Or.inr ⟨rfl, hxB, hadj⟩)⟩, fun hS ↦ ?_⟩
          rcases hS with ⟨hx1, _, _⟩ | ⟨C, hC, ⟨_, hyC, _⟩ | ⟨hxu', _, _⟩ | ⟨_, hxC, hadj⟩⟩
          · exact (Set.disjoint_left.mp (howned_disj b₁ B (Ne.symm hB))
              (by simp [owned, hx1]) hxB).elim
          · exact (hu₁_not_owned C hC hyC).elim
          · exact (hxne hxu').elim
          · have hCB : C = B := by
              by_contra hne; exact Set.disjoint_left.mp (howned_disj C B hne) hxC hxB
            subst hCB; exact hadj
        · have hxne : x.1 ≠ u₁ := fun h ↦ hu₁_not_owned B hB (h ▸ hxB)
          have hyne : y.1 ≠ u₁ := fun h ↦ hu₁_not_owned B hB (h ▸ hyB)
          simp only [f, hxne, hyne, dite_false]
          refine ⟨fun hadj ↦ Or.inr ⟨B, hB, Or.inl ⟨hxB, hyB, hadj⟩⟩, fun hS ↦ ?_⟩
          exact hS_edge_sub x.1 y.1 hS (Or.inl ⟨hxne, hyne⟩)
  have hS_isBlock : ∀ B : H.BlockVertex, S.IsBlock (starBlock B) := by
    intro B
    obtain ⟨_, _, _, e, _⟩ := hS_iso_block B
    rw [SimpleGraph.isBlock_iff]
    have hconnB : (S.induce (starBlock B)).Connected := (iso_connected_iff e).mpr B.2.connected
    have hnocutB : ∀ v, ¬ (S.induce (starBlock B)).IsCutVertex v := fun v hv ↦
      B.2.not_isCutVertex (e v) ((iso_isCutVertex_iff e v).mp hv)
    refine ⟨hconnB, hnocutB, fun D hDconn hDnocut hsub ↦ Set.Subset.antisymm hsub fun w hwD ↦ ?_⟩
    by_contra hw_not
    have hB_nontriv : (B : Set V).Nontrivial := by
      obtain ⟨v₀, hv₀⟩ := B.2.nonempty
      refine B.2.nontrivial_of_not_isIsolated hv₀ fun hiso ↦ ?_
      have : ∃ v₁ : V, v₁ ≠ v₀ := by
        by_contra hall; push Not at hall
        have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun a b ↦
          (hall a).trans (hall b).symm
        omega
      obtain ⟨v₁, hv₁⟩ := this
      obtain ⟨p⟩ := hconn v₀ v₁
      cases p with
      | nil => exact hv₁ rfl
      | cons hadj _ => exact hiso _ hadj
    have hstar_nontriv : (starBlock B).Nontrivial := by
      obtain ⟨a, ha, b, hb, hab⟩ := hB_nontriv
      exact ⟨(e.symm ⟨a, ha⟩).1, (e.symm ⟨a, ha⟩).2, (e.symm ⟨b, hb⟩).1, (e.symm ⟨b, hb⟩).2,
        fun h ↦ hab (congrArg Subtype.val (e.symm.injective (Subtype.ext h)))⟩
    obtain ⟨a, ha_star, ha_ne⟩ := hstar_nontriv.exists_ne u₁
    have hw_ne : w ≠ u₁ := fun h ↦ hw_not (h ▸ hu₁_mem_star B)
    have hreach : (S.induce D).Reachable ⟨a, hsub ha_star⟩ ⟨w, hwD⟩ := hDconn _ _
    obtain ⟨q, hq_no⟩ := hreach.exists_walk_notMem_support_of_not_isCutVertex
      (hDnocut ⟨u₁, hsub (hu₁_mem_star B)⟩)
      (fun h ↦ ha_ne (congrArg Subtype.val h))
      (fun h ↦ hw_ne (congrArg Subtype.val h))
    have hstay : ∀ {x y : D} (r : (S.induce D).Walk x y),
        x.1 ∈ owned B → (∀ z ∈ r.support, z.1 ≠ u₁) → y.1 ∈ owned B := by
      intro x y r; induction r with
      | nil => intro hx _; exact hx
      | @cons x y z hxy r' ih =>
        intro hx hne; apply ih _ (fun w' hw' ↦ hne w' (by simp [hw']))
        have hx_ne : x.1 ≠ u₁ := hne x (by simp)
        have hy_ne : y.1 ≠ u₁ :=
          hne y (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support r'))
        rcases hxy with ⟨hx1, hy1, _⟩ | ⟨C, _, ⟨hxC, hyC, _⟩ | ⟨hxu, _, _⟩ | ⟨hyu, _, _⟩⟩
        · simp only [Function.Embedding.subtype_apply] at hx1 hy1
          have hBb₁ : B = b₁ := by
            by_contra hne'
            exact Set.disjoint_left.mp (howned_disj B b₁ hne') hx (by simp [owned, hx1])
          subst hBb₁; simp [owned, hy1]
        · simp only [Function.Embedding.subtype_apply] at hxC hyC
          have hBC : B = C := by
            by_contra hne'; exact Set.disjoint_left.mp (howned_disj B C hne') hx hxC
          exact hBC ▸ hyC
        · exact (hx_ne hxu).elim
        · exact (hy_ne hyu).elim
    have ha_owned : a ∈ owned B := by
      dsimp only [starBlock] at ha_star; split_ifs at ha_star with hB
      · simp [owned, hB, ha_star]
      · exact (Set.mem_insert_iff.mp ha_star).resolve_left ha_ne
    have hw_owned : w ∈ owned B := hstay q ha_owned fun z hz hzu ↦
      hq_no ((show z = ⟨u₁, hsub (hu₁_mem_star B)⟩ from Subtype.ext hzu) ▸ hz)
    exact hw_not (by dsimp only [starBlock]; split_ifs with hB
                     · simp only [owned, hB, dite_true] at hw_owned; exact hw_owned
                     · exact Set.mem_insert_of_mem _ hw_owned)
  have hpos_bv : 1 ≤ Nat.card H.BlockVertex := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos_iff.mpr ⟨b₁⟩
  let e0 : Fin (Nat.card H.BlockVertex) ≃ H.BlockVertex :=
    (Finite.equivFin H.BlockVertex).symm
  let eBlk : Fin (Nat.card H.BlockVertex) ≃ H.BlockVertex :=
    (Equiv.swap ⟨0, hpos_bv⟩ (e0.symm b₁)).trans e0
  have heBlk_zero : eBlk ⟨0, hpos_bv⟩ = b₁ := by simp [eBlk]
  have hcard_star_ge2 : ∀ B : H.BlockVertex, 2 ≤ (starBlock B).toFinset.card := fun B ↦ by
    obtain ⟨_, _, _, e, _⟩ := hS_iso_block B
    have hB_nontriv : (B : Set V).Nontrivial := by
      obtain ⟨v₀, hv₀⟩ := B.2.nonempty
      refine B.2.nontrivial_of_not_isIsolated hv₀ fun hiso ↦ ?_
      have : ∃ v₁ : V, v₁ ≠ v₀ := by
        by_contra hall; push Not at hall
        have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun a b ↦
          (hall a).trans (hall b).symm
        omega
      obtain ⟨v₁, hv₁⟩ := this; obtain ⟨p⟩ := hconn v₀ v₁
      cases p with | nil => exact hv₁ rfl | cons hadj _ => exact hiso _ hadj
    obtain ⟨a, ha, b, hb, hab⟩ := hB_nontriv
    exact Finset.one_lt_card.mpr ⟨(e.symm ⟨a, ha⟩).1, Set.mem_toFinset.mpr (e.symm ⟨a, ha⟩).2,
      (e.symm ⟨b, hb⟩).1, Set.mem_toFinset.mpr (e.symm ⟨b, hb⟩).2,
      fun h ↦ hab (congrArg Subtype.val (e.symm.injective (Subtype.ext h)))⟩
  let d : StarBlockData S u₁ :=
    { h := Nat.card H.BlockVertex
      h_pos := hpos_bv
      blocks := fun i ↦ (starBlock (eBlk i)).toFinset
      s₁_mem := fun i ↦ Set.mem_toFinset.mpr (hu₁_mem_star (eBlk i))
      card_ge_two := fun i ↦ hcard_star_ge2 (eBlk i)
      pairwise_inter := fun i j hij ↦ by
        ext v; simp only [Finset.mem_inter, Set.mem_toFinset, Finset.mem_singleton]
        refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ h ▸ ⟨hu₁_mem_star _, hu₁_mem_star _⟩⟩
        by_contra hne
        have hv1 : v ∈ owned (eBlk i) := by
          dsimp only [starBlock] at h1; split_ifs at h1 with hi
          · simp [owned, hi, h1]
          · exact (Set.mem_insert_iff.mp h1).resolve_left hne
        have hv2 : v ∈ owned (eBlk j) := by
          dsimp only [starBlock] at h2; split_ifs at h2 with hj
          · simp [owned, hj, h2]
          · exact (Set.mem_insert_iff.mp h2).resolve_left hne
        exact Set.disjoint_left.mp (howned_disj _ _ (eBlk.injective.ne hij)) hv1 hv2
      cover := fun v ↦ by
        obtain ⟨B, hvB⟩ := howned_cover v
        refine ⟨eBlk.symm B, Set.mem_toFinset.mpr ?_⟩
        simp only [Equiv.apply_symm_apply, starBlock]
        split_ifs with hB
        · simp only [owned, hB, dite_true] at hvB; exact hvB
        · exact Set.mem_insert_of_mem _ hvB
      adj_iff := fun x y hxy ↦ by
        rcases hxy with ⟨hx, hy, _⟩ | ⟨B, hB, ⟨hx, hy, _⟩ | ⟨hx, hy, _⟩ | ⟨hy, hx, _⟩⟩
        · exact ⟨⟨0, hpos_bv⟩, Set.mem_toFinset.mpr (by simp [heBlk_zero, starBlock, hx]),
            Set.mem_toFinset.mpr (by simp [heBlk_zero, starBlock, hy])⟩
        · exact ⟨eBlk.symm B,
            Set.mem_toFinset.mpr (by simp [starBlock, hB, hx]),
            Set.mem_toFinset.mpr (by simp [starBlock, hB, hy])⟩
        · exact ⟨eBlk.symm B,
            Set.mem_toFinset.mpr (by simp [starBlock, hB, hx]),
            Set.mem_toFinset.mpr (by simp [starBlock, hB, hy])⟩
        · exact ⟨eBlk.symm B,
            Set.mem_toFinset.mpr (by simp [starBlock, hB, hx]),
            Set.mem_toFinset.mpr (by simp [starBlock, hB, hy])⟩
      isBlock := fun i ↦ by simpa only [Set.coe_toFinset] using hS_isBlock (eBlk i) }
  refine ⟨S, inferInstance, d, ?_, hS_induce_B₁, rfl, ?_, ?_, ?_, ?_⟩
  · simp [d, heBlk_zero, starBlock]
  · intro i
    obtain ⟨u', hu', hdiff, e, he⟩ := hS_iso_block (eBlk i)
    have hcoe : (d.blocks i : Set V) = starBlock (eBlk i) := by simp [d]
    refine ⟨eBlk i, u', hu', hcoe ▸ hdiff, ?_⟩
    let eqv : S.induce (d.blocks i : Set V) ≃g S.induce (starBlock (eBlk i)) :=
      { toFun := fun x ↦ ⟨x.1, hcoe ▸ x.2⟩
        invFun := fun x ↦ ⟨x.1, hcoe.symm ▸ x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact ⟨eqv.trans e, by simpa [eqv] using he⟩
  · intro M hM hcond
    let M' : H.Subgraph :=
      { verts := M.verts
        Adj := M.Adj
        adj_sub := fun {x y} hxy ↦ by
          refine hS_edge_sub x y (M.adj_sub hxy) ?_
          rcases hcond with hnot | ⟨v, hvB₁, hMv⟩
          · exact Or.inl ⟨fun h ↦ hnot (h ▸ M.edge_vert hxy),
              fun h ↦ hnot (h ▸ M.edge_vert hxy.symm)⟩
          · by_cases hxu : x = u₁
            · subst hxu
              have hy : y = v := (hM (M.edge_vert hxy)).unique hxy hMv
              exact Or.inr ⟨hu₁, hy ▸ hvB₁⟩
            · by_cases hyu : y = u₁
              · subst hyu
                have hx : x = v := (hM (M.edge_vert hxy.symm)).unique hxy.symm hMv
                exact Or.inr ⟨hx ▸ hvB₁, hu₁⟩
              · exact Or.inl ⟨hxu, hyu⟩
        edge_vert := M.edge_vert
        symm := M.symm }
    have hM' : M'.IsMatching := hM
    exact hM'.ncard_coe_edgeSet_le_matchingNumber
  · intro a hH
    rw [d.isLongCycleFree_iff]
    intro i
    obtain ⟨_, _, _, e, _⟩ := hS_iso_block (eBlk i)
    have hcoe : (d.blocks i : Set V) = starBlock (eBlk i) := by simp [d]
    let eqv : S.induce (d.blocks i : Set V) ≃g H.induce (eBlk i : Set V) :=
      ({ toFun := fun x ↦ ⟨x.1, hcoe ▸ x.2⟩
         invFun := fun x ↦ ⟨x.1, hcoe.symm ▸ x.2⟩
         left_inv := fun _ ↦ rfl
         right_inv := fun _ ↦ rfl
         map_rel_iff' := Iff.rfl } :
        S.induce (d.blocks i : Set V) ≃g S.induce (starBlock (eBlk i))).trans e
    rw [SimpleGraph.isLongCycleFree_def]
    intro u c hc
    have hH' := hH.induce (eBlk i : Set V)
    simpa [SimpleGraph.Walk.length_map] using
      (SimpleGraph.isLongCycleFree_def _ _).mp hH' (c.map eqv.toHom) (hc.map eqv.injective)
  · intro r hr
    let blkH : H.BlockVertex → Finset V := fun B ↦ Finset.univ.filter fun v ↦ v ∈ (B : Set V)
    have hblkH : ∀ B : H.BlockVertex, (blkH B : Set V) = (B : Set V) := fun B ↦ by
      ext v; simp [blkH]
    rw [d.card_cliqueFinset_eq_sum hr, card_cliqueFinset_eq_sum_blocks H blkH hblkH hr]
    refine Fintype.sum_equiv eBlk _ _ fun i ↦ ?_
    obtain ⟨_, _, _, e, _⟩ := hS_iso_block (eBlk i)
    have hcoe : (d.blocks i : Set V) = starBlock (eBlk i) := by simp [d]
    let eqv : S.induce (d.blocks i : Set V) ≃g H.induce (blkH (eBlk i) : Set V) :=
      ({ toFun := fun x ↦ ⟨x.1, hcoe ▸ x.2⟩
         invFun := fun x ↦ ⟨x.1, hcoe.symm ▸ x.2⟩
         left_inv := fun _ ↦ rfl
         right_inv := fun _ ↦ rfl
         map_rel_iff' := Iff.rfl } :
        S.induce (d.blocks i : Set V) ≃g S.induce (starBlock (eBlk i))).trans
        (e.trans { toFun := fun x ↦ ⟨x.1, (hblkH (eBlk i)).symm ▸ x.2⟩
                   invFun := fun x ↦ ⟨x.1, hblkH (eBlk i) ▸ x.2⟩
                   left_inv := fun _ ↦ rfl
                   right_inv := fun _ ↦ rfl
                   map_rel_iff' := Iff.rfl })
    rw [← SimpleGraph.card_cliqueFinset_induce_eq_card_cliqueFinsetOn,
      ← SimpleGraph.card_cliqueFinset_induce_eq_card_cliqueFinsetOn]
    exact Iso.card_cliqueFinset_eq eqv r

end Papers.arxiv_2412_18853
