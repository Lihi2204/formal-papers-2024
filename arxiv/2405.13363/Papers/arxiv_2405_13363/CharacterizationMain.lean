module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Myungho Choi, Hojin Chu, Suh-Ryung Kim,
   "Competition-common enemy graphs of degree-bounded digraphs", arXiv:2405.13363,
   https://arxiv.org/abs/2405.13363. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Competition
public import PaperLib.Combinatorics.SimpleGraph.IntervalGraph.Basic
public import Papers.arxiv_2405_13363.Defs

import Papers.arxiv_2405_13363.CharacterizationPaths
import Papers.arxiv_2405_13363.Preliminaries
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Main Characterization of `⟨2, 2⟩`-CCE Graphs (`arXiv:2405.13363v1`)

Main results of Sections 1 and 3:
- `thm:sumup` (`isBoundedCCEGraph_two_two_iff`): a finite graph `G` is a `⟨2, 2⟩`-CCE graph if and
  only if every component is a path or a cycle and, whenever `G` has a unique path component,
  that path component is trivial (`K₁`);
- `cor:interval` (`isIntervalGraph_and_isBoundedCCEGraph_iff`): a finite graph `G` is an interval
  `⟨2, 2⟩`-CCE graph if and only if every component is a path or a triangle (`C₃`) and, whenever
  `G` has a unique path component, that path component is trivial;
- `(⋆)` (`pathOrCycleComponents_of_isAcyclicCCEGraph`): every acyclic `⟨2, 2⟩`-CCE graph has only
  path and cycle components.

All declarations live in `namespace Papers.arxiv_2405_13363` under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2405_13363
open SimpleGraph PaperLib.Combinatorics.IntervalGraph

section HelperIso

private noncomputable def splitConnectedComponentIso {V : Type*} (G : SimpleGraph V)
    (c : G.ConnectedComponent) :
    c.toSimpleGraph ⊕g G.induce {v : V | v ∉ c} ≃g G where
  toEquiv :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun v := by
        classical
        exact if h : v ∈ c then .inl ⟨v, h⟩ else .inr ⟨v, h⟩
      left_inv := by
        rintro (⟨v, hv⟩ | ⟨v, hv⟩)
        · simp [hv]
        · change v ∉ c at hv; simp [hv]
      right_inv v := by by_cases h : v ∈ c <;> simp [h] }
  map_rel_iff' := by
    rintro (⟨u, hu⟩ | ⟨u, hu⟩) (⟨v, hv⟩ | ⟨v, hv⟩) <;> simp only [SimpleGraph.sum_adj]
    · rfl
    · refine ⟨fun hadj ↦ hv (c.mem_supp_of_adj_mem_supp hu hadj), False.elim⟩
    · refine ⟨fun hadj ↦ hu (c.mem_supp_of_adj_mem_supp hv hadj.symm), False.elim⟩
    · rfl

private lemma componentCount_toSimpleGraph_eq_one {V : Type*} {G : SimpleGraph V}
    (c : G.ConnectedComponent) : componentCount c.toSimpleGraph = 1 := by
  rw [componentCount_def, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b ↦ a.ind fun x ↦ b.ind fun y ↦
    ConnectedComponent.sound (c.connected_toSimpleGraph.preconnected x y)⟩,
    ⟨c.toSimpleGraph.connectedComponentMk ⟨Quot.out c, Quot.out_eq c⟩⟩⟩

private lemma pathCompCount_toSimpleGraph_eq_zero_of_isCycleComp {V : Type*} {G : SimpleGraph V}
    {c : G.ConnectedComponent} (hc : IsCycleComp c) : pathCompCount c.toSimpleGraph = 0 := by
  rw [pathCompCount_def, Nat.card_eq_zero]
  left
  refine ⟨fun ⟨d, hd⟩ ↦ ?_⟩
  have hsub : Subsingleton c.toSimpleGraph.ConnectedComponent :=
    ⟨fun a b ↦ a.ind fun x ↦ b.ind fun y ↦
      ConnectedComponent.sound (c.connected_toSimpleGraph.preconnected x y)⟩
  have hmem : ∀ x : c, x ∈ d := fun x ↦ by
    rw [← @Subsingleton.elim _ hsub (c.toSimpleGraph.connectedComponentMk x) d]
    exact ConnectedComponent.connectedComponentMk_mem
  let φ : d.toSimpleGraph ≃g c.toSimpleGraph :=
    { toEquiv :=
        { toFun x := x.1
          invFun x := ⟨x, hmem x⟩
          left_inv _ := rfl
          right_inv _ := rfl }
      map_rel_iff' := Iff.rfl }
  exact hc.not_isAcyclic ((SimpleGraph.Iso.isAcyclic_iff φ).mp hd.isAcyclic)

end HelperIso

section BackwardDirection

private lemma isBoundedCCEGraph_of_validTwoTwoCCECondition {V : Type*} [Finite V]
    {G : SimpleGraph V} (h : ValidTwoTwoCCECondition G) : G.IsBoundedCCEGraph 2 2 := by
  have hind : ∀ k : ℕ, ∀ {W : Type _} [Finite W] (H : SimpleGraph W),
      componentCount H = k → ValidTwoTwoCCECondition H → H.IsBoundedCCEGraph 2 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro W _ H hk hH
      obtain ⟨hPOC, htriv⟩ := validTwoTwoCCECondition_iff.mp hH
      classical
      by_cases hex : ∃ c : H.ConnectedComponent, IsCycleComp c
      · obtain ⟨c, hc⟩ := hex
        let H₁ := H.induce {v : W | v ∉ c}
        let φ := splitConnectedComponentIso H c
        have hk₁ : componentCount H₁ = k - 1 := by
          have hcnt := Iso.componentCount_eq φ
          rw [componentCount_sum, componentCount_toSimpleGraph_eq_one, hk] at hcnt
          dsimp only [H₁]; omega
        have hsum_cond : ValidTwoTwoCCECondition (c.toSimpleGraph ⊕g H₁) :=
          (Iso.validTwoTwoCCECondition_iff φ).mpr hH
        obtain ⟨hsum_poc, hsum_triv⟩ := validTwoTwoCCECondition_iff.mp hsum_cond
        have hH₁_poc : PathOrCycleComponents H₁ := (pathOrCycleComponents_sum_iff.mp hsum_poc).2
        have hpc : pathCompCount H₁ = pathCompCount (c.toSimpleGraph ⊕g H₁) := by
          rw [pathCompCount_sum, pathCompCount_toSimpleGraph_eq_zero_of_isCycleComp hc, zero_add]
        have hH₁_cond : ValidTwoTwoCCECondition H₁ :=
          validTwoTwoCCECondition_iff.mpr ⟨hH₁_poc, fun hp1 d hd ↦ by
            have hd' := hsum_triv (hpc ▸ hp1) ((sumConnectedComponentEquiv _ _).symm (.inr d))
              (by rw [sumConnectedComponentEquiv_symm_inr, isPathComp_map_sumInr]; exact hd)
            rw [sumConnectedComponentEquiv_symm_inr, isTrivialComp_map_sumInr] at hd'
            exact hd'⟩
        have hk_pos : 1 ≤ k := by
          rw [← hk, componentCount_def]
          exact @Nat.card_pos _ ⟨c⟩ _
        have hH₁_cce : H₁.IsBoundedCCEGraph 2 2 :=
          ih (k - 1) (by omega) H₁ hk₁ hH₁_cond
        obtain ⟨m, hm3, ⟨ψ⟩⟩ := isCycleComp_iff.mp hc
        have hc_cce : c.toSimpleGraph.IsBoundedCCEGraph 2 2 :=
          (SimpleGraph.Iso.isBoundedCCEGraph_iff ψ).mpr (isBoundedCCEGraph_cycleGraph hm3)
        exact (SimpleGraph.Iso.isBoundedCCEGraph_iff φ).mp (hc_cce.sum hH₁_cce)
      · push Not at hex
        have hall : ∀ c : H.ConnectedComponent, IsPathComp c := fun c ↦
          (pathOrCycleComponents_iff.mp hPOC c).resolve_right (hex c)
        exact (isBoundedCCEGraph_iff_of_forall_isPathComp hall).mpr
          fun hp1 c ↦ htriv hp1 c (hall c)
  exact hind (componentCount G) G rfl h

end BackwardDirection

section CycleHelpers

private lemma cycleGraph_adj_iff {m : ℕ} [NeZero m] (hm : 3 ≤ m) {a b : Fin m} :
    (cycleGraph m).Adj a b ↔ b = a + 1 ∨ a = b + 1 :=
  ⟨TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj, fun h ↦
    h.elim (fun hb ↦ hb ▸ TauCeti.cycleGraph_adj_add_one hm a)
      (fun ha ↦ (ha ▸ TauCeti.cycleGraph_adj_add_one hm b).symm)⟩

private def cycleShiftIso (m : ℕ) [NeZero m] (hm : 3 ≤ m) (k : Fin m) :
    cycleGraph m ≃g cycleGraph m where
  toEquiv :=
    { toFun j := j + k
      invFun j := j - k
      left_inv j := add_sub_cancel_right j k
      right_inv j := sub_add_cancel j k }
  map_rel_iff' := by
    intro a b
    simp only [Equiv.coe_fn_mk, cycleGraph_adj_iff hm]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ .inl (add_right_cancel (h1.trans (by abel))))
      (fun h2 ↦ .inr (add_right_cancel (h2.trans (by abel)))),
      fun h ↦ h.elim (fun h1 ↦ .inl (by rw [h1]; abel))
        (fun h2 ↦ .inr (by rw [h2]; abel))⟩

private def cycleReflIso (m : ℕ) [NeZero m] (hm : 3 ≤ m) (k : Fin m) :
    cycleGraph m ≃g cycleGraph m where
  toEquiv :=
    { toFun j := k - j
      invFun j := k - j
      left_inv j := sub_sub_cancel k j
      right_inv j := sub_sub_cancel k j }
  map_rel_iff' := by
    intro a b
    simp only [Equiv.coe_fn_mk, cycleGraph_adj_iff hm]
    have key : ∀ x y : Fin m, k - x = k - y + 1 ↔ y = x + 1 := fun x y ↦ by
      constructor <;> intro h
      · have h' : k - y + 1 + (x + y) = k - x + (x + y) := congrArg (· + (x + y)) h.symm
        have hy : k - y + y = k := sub_add_cancel k y
        have hx : k - x + x = k := sub_add_cancel k x
        have h1 : k + (x + 1) = k + y := by
          calc k + (x + 1) = (k - y + y) + (x + 1) := by rw [hy]
            _ = (k - y + 1) + (x + y) := by abel
            _ = (k - x) + (x + y) := h'
            _ = (k - x + x) + y := by abel
            _ = k + y := by rw [hx]
        exact (add_left_cancel h1).symm
      · rw [h]
        have h' : k - (x + 1) + (x + 1) = k := sub_add_cancel k (x + 1)
        have h'' : k - x + x = k := sub_add_cancel k x
        have heq : k - x + (x + 1) = (k - (x + 1) + 1) + (x + 1) := by
          calc k - x + (x + 1) = (k - x + x) + 1 := by abel
            _ = k + 1 := by rw [h'']
            _ = (k - (x + 1) + (x + 1)) + 1 := by rw [h']
            _ = (k - (x + 1) + 1) + (x + 1) := by abel
        exact add_right_cancel heq
    exact ⟨fun h ↦ h.elim (fun h1 ↦ .inr (key b a |>.mp h1)) (fun h2 ↦ .inl (key a b |>.mp h2)),
      fun h ↦ h.elim (fun h1 ↦ .inr (key a b |>.mpr h1)) (fun h2 ↦ .inl (key b a |>.mpr h2))⟩

private def pathToCycleHom (m : ℕ) [NeZero m] (hm : 3 ≤ m) :
    pathGraph m →g cycleGraph m where
  toFun := id
  map_rel' := by
    intro a b hab
    rw [pathGraph_adj] at hab
    have h1 : (1 : Fin m).val = 1 := by change 1 % m = 1; exact Nat.mod_eq_of_lt (by omega)
    rcases hab with h | h
    · have hlt : a.val + (1 : Fin m).val < m := by rw [h1]; have := b.isLt; omega
      have hb : b = a + 1 := Fin.ext (by rw [Fin.val_add, Nat.mod_eq_of_lt hlt, h1]; exact h.symm)
      exact hb ▸ TauCeti.cycleGraph_adj_add_one hm a
    · have hlt : b.val + (1 : Fin m).val < m := by rw [h1]; have := a.isLt; omega
      have ha : a = b + 1 := Fin.ext (by rw [Fin.val_add, Nat.mod_eq_of_lt hlt, h1]; exact h.symm)
      exact (ha ▸ TauCeti.cycleGraph_adj_add_one hm b).symm

private lemma fin_zero_sub_one_val {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    ((0 : Fin m) - 1).val = m - 1 := by
  have h1 : (1 : Fin m).val = 1 := by change 1 % m = 1; exact Nat.mod_eq_of_lt (by omega)
  have h10 : (1 : Fin m) ≠ 0 := fun h ↦ by
    have hv := congrArg Fin.val h; rw [h1, Fin.val_zero] at hv; omega
  rw [zero_sub, Fin.val_neg, h1, ite_eq_right_iff.mpr (fun h ↦ absurd h h10)]

end CycleHelpers

section ForwardDirection

private lemma external_pred_imp {V : Type*} {G : SimpleGraph V}
    (hPOC : PathOrCycleComponents G) (hp1 : pathCompCount G = 1)
    {c_u : G.ConnectedComponent} (hc_u : IsPathComp c_u)
    {l : ℕ} (hl2 : 2 ≤ l) (e_u : c_u.toSimpleGraph ≃g pathGraph l)
    {E : Digraph V} (hE : E.IsDegreeBounded 2 2) (hEG : E.cceGraph = G)
    (hex : ∃ i : ℕ, ∃ hi : i + 1 < l, ∃ w : V, w ∉ c_u ∧
      E.Adj w (e_u.symm ⟨i, by omega⟩).1 ∧ E.Adj w (e_u.symm ⟨i + 1, hi⟩).1) :
    3 ≤ l ∧
      (∃ y : V, E.Adj y (e_u.symm ⟨0, by omega⟩).1 ∧
        E.Adj y (e_u.symm ⟨l - 1, by omega⟩).1) ∧
      (∀ j : Fin l, ∀ y : V, E.Adj y (e_u.symm j).1 → y ∉ c_u) := by
  classical
  let u : Copy (pathGraph l) E.cceGraph :=
    { toHom :=
        ⟨fun a ↦ (e_u.symm a).1,
          fun {a b} hab ↦ by rw [hEG]; exact e_u.symm.map_rel_iff.mpr hab⟩
      injective' := Subtype.val_injective.comp e_u.symm.injective }
  have hu_mem : ∀ a : Fin l, u a ∈ c_u := fun a ↦ (e_u.symm a).2
  have hcomp_ne : ∀ w : V, w ∉ c_u → G.connectedComponentMk w ≠ c_u := fun w hwn h ↦
    hwn (h ▸ ConnectedComponent.connectedComponentMk_mem)
  have hcomp_cycle : ∀ w : V, w ∉ c_u → IsCycleComp (G.connectedComponentMk w) := by
    intro w hwn
    refine (pathOrCycleComponents_iff.mp hPOC (G.connectedComponentMk w)).resolve_left ?_
    intro hpw
    rw [pathCompCount_def, Nat.card_eq_one_iff_unique] at hp1
    have hsub := hp1.1
    have heq : (⟨G.connectedComponentMk w, hpw⟩ : {c : G.ConnectedComponent // IsPathComp c}) =
        ⟨c_u, hc_u⟩ := @Subsingleton.elim _ hsub _ _
    exact hcomp_ne w hwn (congrArg Subtype.val heq)
  let P : ℕ → Prop := fun i ↦ ∃ hi : i + 1 < l, ∃ w : V, w ∉ c_u ∧
    E.Adj w (u ⟨i, by omega⟩) ∧ E.Adj w (u ⟨i + 1, hi⟩)
  let i₀ : ℕ := Nat.find hex
  obtain ⟨hi₀, w₀, hw₀_not, hw₀_0, hw₀_1⟩ := Nat.find_spec hex
  have hi₀_min : ∀ j < i₀, ¬ P j := fun j hj ↦ Nat.find_min hex hj
  let c_w := G.connectedComponentMk w₀
  have hcw_ne : c_w ≠ c_u := hcomp_ne w₀ hw₀_not
  have hc_w : IsCycleComp c_w := hcomp_cycle w₀ hw₀_not
  obtain ⟨m, hm3, ⟨e_w⟩⟩ := isCycleComp_iff.mp hc_w
  have : NeZero m := ⟨by omega⟩
  have h1_val : (1 : Fin m).val = 1 := by change 1 % m = 1; exact Nat.mod_eq_of_lt (by omega)
  have h2_val : (2 : Fin m).val = 2 := by change 2 % m = 2; exact Nat.mod_eq_of_lt (by omega)
  have h01 : (0 : Fin m) ≠ 1 := fun h ↦ by
    have := congrArg Fin.val h; rw [Fin.val_zero, h1_val] at this; omega
  have h12 : (1 : Fin m) + 1 = 2 := by
    ext; rw [Fin.val_add, h1_val, h2_val, Nat.mod_eq_of_lt (by omega)]
  have hm1_ne0 : (0 : Fin m) - 1 ≠ 0 := fun h ↦ by
    have := congrArg Fin.val h; rw [fin_zero_sub_one_val (by omega), Fin.val_zero] at this; omega
  have hm1_ne1 : (0 : Fin m) - 1 ≠ 1 := fun h ↦ by
    have := congrArg Fin.val h; rw [fin_zero_sub_one_val (by omega), h1_val] at this; omega
  let k₀ : Fin m := e_w ⟨w₀, ConnectedComponent.connectedComponentMk_mem⟩
  let e_w' : c_w.toSimpleGraph ≃g cycleGraph m := e_w.trans (cycleShiftIso m hm3 (1 - k₀))
  have he_w'1 : e_w'.symm 1 = ⟨w₀, ConnectedComponent.connectedComponentMk_mem⟩ :=
    (RelIso.symm_apply_eq e_w').mpr (by
      change (1 : Fin m) = k₀ + (1 - k₀)
      abel)
  let v₀ : Copy (cycleGraph m) E.cceGraph :=
    { toHom :=
        ⟨fun j ↦ (e_w'.symm j).1,
          fun {a b} hab ↦ by rw [hEG]; exact e_w'.symm.map_rel_iff.mpr hab⟩
      injective' := Subtype.val_injective.comp e_w'.symm.injective }
  have hv₀_1 : v₀ 1 = w₀ := congrArg Subtype.val he_w'1
  have hv₀_deg : 2 ≤ (E.cceGraph.neighborSet (v₀ 1)).ncard :=
    two_le_ncard_cceGraph_neighborSet_cycleGraph hE hm3 v₀ 1
  have hout_v₀ : E.outNeighborSet (v₀ 1) = {u ⟨i₀, by omega⟩, u ⟨i₀ + 1, hi₀⟩} :=
    outNeighborSet_eq_pair_of_adj hE (by rw [hv₀_1]; exact hw₀_0) (by rw [hv₀_1]; exact hw₀_1)
      (u.injective.ne (by rw [ne_eq, Fin.ext_iff]; dsimp; omega))
  have hout_cyc := outNeighborSet_cycleGraph hE hm3 v₀ 1
  rw [sub_self, h12, hout_v₀] at hout_cyc
  have ha_mem : uniqueCommonPrey E (v₀ 0) (v₀ 1) ∈ ({u ⟨i₀, by omega⟩, u ⟨i₀ + 1, hi₀⟩} : Set V) :=
    hout_cyc ▸ Set.mem_insert _ _
  have hb_mem : uniqueCommonPrey E (v₀ 1) (v₀ 2) ∈ ({u ⟨i₀, by omega⟩, u ⟨i₀ + 1, hi₀⟩} : Set V) :=
    hout_cyc ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have hab_ne : uniqueCommonPrey E (v₀ 0) (v₀ 1) ≠ uniqueCommonPrey E (v₀ 1) (v₀ 2) := by
    have h := uniqueCommonPrey_ne_of_cycleGraph hE hm3 v₀ h01
    rwa [zero_add, h12] at h
  have hv_exists : ∃ v : Copy (cycleGraph m) E.cceGraph,
      (∀ j : Fin m, v j ∈ c_w) ∧ v 1 = w₀ ∧
      uniqueCommonPrey E (v 0) (v 1) = u ⟨i₀, by omega⟩ ∧
      uniqueCommonPrey E (v 1) (v 2) = u ⟨i₀ + 1, hi₀⟩ := by
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at ha_mem hb_mem
    rcases ha_mem with ha0 | ha1
    · refine ⟨v₀, fun j ↦ (e_w'.symm j).2, hv₀_1, ha0, ?_⟩
      rcases hb_mem with hb0 | hb1
      · exact False.elim (hab_ne (ha0.trans hb0.symm))
      · exact hb1
    · rcases hb_mem with hb0 | hb1
      · let φ := cycleReflIso m hm3 2
        let v : Copy (cycleGraph m) E.cceGraph :=
          { toHom := v₀.toHom.comp φ.toHom
            injective' := v₀.injective.comp φ.injective }
        have hφ0 : φ 0 = 2 := sub_zero 2
        have hφ1 : φ 1 = 1 := by
          change (2 : Fin m) - 1 = 1
          exact sub_eq_iff_eq_add.mpr h12.symm
        have hφ2 : φ 2 = 0 := sub_self 2
        have hv0 : v 0 = v₀ 2 := congrArg v₀ hφ0
        have hv1 : v 1 = v₀ 1 := congrArg v₀ hφ1
        have hv2 : v 2 = v₀ 0 := congrArg v₀ hφ2
        have hadj_a := adj_uniqueCommonPrey_of_cceGraph_adj (cceGraph_adj_cycleGraph_succ hm3 v₀ 0)
        rw [zero_add, ha1] at hadj_a
        have hadj_b := adj_uniqueCommonPrey_of_cceGraph_adj (cceGraph_adj_cycleGraph_succ hm3 v₀ 1)
        rw [h12, hb0] at hadj_b
        refine ⟨v, fun j ↦ (e_w'.symm (φ j)).2, hv1.trans hv₀_1, ?_, ?_⟩
        · exact uniqueCommonPrey_eq (by simpa [zero_add] using
            existsUnique_commonPrey_of_cycleGraph hE hm3 v 0)
            ⟨hv0 ▸ hadj_b.2, hv1 ▸ hadj_b.1⟩
        · exact uniqueCommonPrey_eq (by simpa [h12] using
            existsUnique_commonPrey_of_cycleGraph hE hm3 v 1)
            ⟨hv1 ▸ hadj_a.2, hv2 ▸ hadj_a.1⟩
      · exact False.elim (hab_ne (ha1.trans hb1.symm))
  obtain ⟨v, hv_mem, hv1_eq, hprey0_i, hprey1_i⟩ := hv_exists
  have hv_adj0_i : E.Adj (v 0) (u ⟨i₀, by omega⟩) ∧ E.Adj (v 1) (u ⟨i₀, by omega⟩) := by
    have h := adj_uniqueCommonPrey_of_cceGraph_adj (cceGraph_adj_cycleGraph_succ hm3 v 0)
    rwa [zero_add, hprey0_i] at h
  have hv_adj1_i : E.Adj (v 1) (u ⟨i₀ + 1, hi₀⟩) ∧ E.Adj (v 2) (u ⟨i₀ + 1, hi₀⟩) := by
    have h := adj_uniqueCommonPrey_of_cceGraph_adj (cceGraph_adj_cycleGraph_succ hm3 v 1)
    rwa [h12, hprey1_i] at h
  have hcw_not_cu : ∀ w : V, w ∈ c_w → w ∉ c_u := fun w hw hwu ↦
    hcw_ne (((c_w.mem_supp_iff w).mp hw).symm.trans ((c_u.mem_supp_iff w).mp hwu))
  have hi₀_zero : i₀ = 0 := by
    by_contra hi₀_pos
    have hi₀_pos' : 0 < i₀ := Nat.pos_of_ne_zero hi₀_pos
    have hl3 : 3 ≤ l := by omega
    have hin_u := inNeighborSet_pathGraph_interior hE u hi₀_pos' hi₀
    have hv0_in : v 0 ∈ E.inNeighborSet (u ⟨i₀, by omega⟩) :=
      (Digraph.mem_inNeighborSet_iff).mpr hv_adj0_i.1
    have hpred_eq : uniqueCommonPred E (u ⟨i₀, by omega⟩) (u ⟨i₀ + 1, hi₀⟩) = v 1 :=
      uniqueCommonPred_eq (existsUnique_commonPred_of_pathGraph hE u hl3 (i := i₀) hi₀)
        ⟨hv_adj0_i.2, hv_adj1_i.1⟩
    rw [hin_u, hpred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hv0_in
    have hv01_ne : v 0 ≠ v 1 := v.injective.ne h01
    have hv0_pred : v 0 = uniqueCommonPred E (u ⟨i₀ - 1, by omega⟩) (u ⟨i₀, by omega⟩) :=
      hv0_in.resolve_right hv01_ne
    have hadj_prev := adj_uniqueCommonPred_of_cceGraph_adj
      (cceGraph_adj_pathGraph_succ u (i := i₀ - 1) (by omega))
    have hfin_i₀ : (⟨i₀ - 1 + 1, by omega⟩ : Fin l) = ⟨i₀, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hfin_i₀, ← hv0_pred] at hadj_prev
    exact hi₀_min (i₀ - 1) (by omega)
      ⟨by omega, v 0, hcw_not_cu (v 0) (hv_mem 0), hadj_prev.1, hfin_i₀ ▸ hadj_prev.2⟩
  have hfin_0 : (⟨i₀, by omega⟩ : Fin l) = ⟨0, by omega⟩ := Fin.ext hi₀_zero
  have hfin_1 : (⟨i₀ + 1, hi₀⟩ : Fin l) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
  have hprey0 : uniqueCommonPrey E (v 0) (v 1) = u ⟨0, by omega⟩ :=
    hprey0_i.trans (congrArg u hfin_0)
  have hprey1 : uniqueCommonPrey E (v 1) (v 2) = u ⟨1, by omega⟩ :=
    hprey1_i.trans (congrArg u hfin_1)
  have hv_adj0 : E.Adj (v 0) (u ⟨0, by omega⟩) ∧ E.Adj (v 1) (u ⟨0, by omega⟩) :=
    ⟨hfin_0 ▸ hv_adj0_i.1, hfin_0 ▸ hv_adj0_i.2⟩
  have hv_adj1 : E.Adj (v 1) (u ⟨1, by omega⟩) ∧ E.Adj (v 2) (u ⟨1, by omega⟩) :=
    ⟨hfin_1 ▸ hv_adj1_i.1, hfin_1 ▸ hv_adj1_i.2⟩
  have hz_def : ∀ z, z = uniqueCommonPrey E (v (0 - 1)) (v 0) →
      E.Adj (v (0 - 1)) z ∧ E.Adj (v 0) z ∧ z = u ⟨l - 1, by omega⟩ ∧ 3 ≤ l := by
    intro z hz
    have hadj_z := adj_uniqueCommonPrey_of_cceGraph_adj
      (cceGraph_adj_cycleGraph_succ hm3 v (0 - 1))
    rw [sub_add_cancel, ← hz] at hadj_z
    have hz_ne0 : z ≠ u ⟨0, by omega⟩ := by
      rw [hz, ← hprey0]
      simpa [sub_add_cancel, zero_add] using uniqueCommonPrey_ne_of_cycleGraph hE hm3 v hm1_ne0
    have hz_ne1 : z ≠ u ⟨1, by omega⟩ := by
      rw [hz, ← hprey1]
      simpa [sub_add_cancel, h12] using uniqueCommonPrey_ne_of_cycleGraph hE hm3 v hm1_ne1
    have hz_nadj0 : ¬ E.cceGraph.Adj (u ⟨0, by omega⟩) z := by
      intro hadj
      have hadj' : E.cceGraph.Adj (e_u.symm ⟨0, by omega⟩).1 z := hadj
      have hadjG : G.Adj (e_u.symm ⟨0, by omega⟩).1 z := hEG ▸ hadj'
      have hmem_z : z ∈ c_u := c_u.mem_supp_of_adj_mem_supp (hu_mem ⟨0, by omega⟩) hadjG
      let b : Fin l := e_u ⟨z, hmem_z⟩
      have hadj_p : (pathGraph l).Adj ⟨0, by omega⟩ b := by
        have h1 : c_u.toSimpleGraph.Adj (e_u.symm ⟨0, by omega⟩) ⟨z, hmem_z⟩ := hadjG
        have h2 := e_u.map_rel_iff.mpr h1
        simpa only [RelIso.apply_symm_apply, b] using h2
      rw [pathGraph_adj] at hadj_p
      have hb1 : b = ⟨1, by omega⟩ := Fin.ext (by
        rcases hadj_p with h | h <;> dsimp at h ⊢ <;> omega)
      have hzu1 : z = u ⟨1, by omega⟩ := by
        have hsub : (⟨z, hmem_z⟩ : c_u) = e_u.symm ⟨1, by omega⟩ := by
          apply e_u.injective; simpa only [b, RelIso.apply_symm_apply] using hb1
        exact congrArg Subtype.val hsub
      exact hz_ne1 hzu1
    have hz_le1 := (ncard_cceGraph_neighborSet_le_one_of_commonPred_not_adj hE hv_adj0.1
      hadj_z.2 hz_ne0.symm hz_nadj0).2
    have hz_cu : z ∈ c_u := by
      by_contra hzn
      have hz_cyc := hcomp_cycle z hzn
      obtain ⟨mz, hmz3, ⟨ez⟩⟩ := isCycleComp_iff.mp hz_cyc
      have : NeZero mz := ⟨by omega⟩
      let vz : Copy (cycleGraph mz) E.cceGraph :=
        { toHom :=
            ⟨fun j ↦ (ez.symm j).1,
              fun hab ↦ by rw [hEG]; exact ez.symm.map_rel_iff.mpr hab⟩
          injective' := Subtype.val_injective.comp ez.symm.injective }
      let kz := ez ⟨z, ConnectedComponent.connectedComponentMk_mem⟩
      have hzk : vz kz = z := congrArg Subtype.val (ez.symm_apply_apply _)
      have hz_ge2 := two_le_ncard_cceGraph_neighborSet_cycleGraph hE hmz3 vz kz
      rw [hzk] at hz_ge2
      omega
    let kz : Fin l := e_u ⟨z, hz_cu⟩
    have hzk : u kz = z := congrArg Subtype.val (e_u.symm_apply_apply _)
    have hkz_last : kz.val = l - 1 := by
      by_contra hne_last
      have hkz0 : kz.val ≠ 0 := fun h ↦ hz_ne0 (hzk.symm.trans (congrArg u (Fin.ext h)))
      have hk_lt := kz.isLt
      have hz_ge2 := two_le_ncard_cceGraph_neighborSet_pathGraph_interior hE u
        (i := kz.val) (by omega) (by omega)
      have hfin_eq : (⟨kz.val, by omega⟩ : Fin l) = kz := Fin.ext rfl
      rw [hfin_eq, hzk] at hz_ge2
      omega
    have hz_last : z = u ⟨l - 1, by omega⟩ := hzk.symm.trans (congrArg u (Fin.ext hkz_last))
    have hl3 : 3 ≤ l := by
      by_contra hlt3
      have hl2' : l = 2 := by omega
      apply hz_ne1
      rw [hz_last]
      exact congrArg u (Fin.ext (by dsimp; omega))
    exact ⟨hadj_z.1, hadj_z.2, hz_last, hl3⟩
  obtain ⟨hz_m1, hz_0, hz_last, hl3⟩ := hz_def (uniqueCommonPrey E (v (0 - 1)) (v 0)) rfl
  let vPath : Copy (pathGraph m) E.cceGraph :=
    { toHom := v.toHom.comp (pathToCycleHom m hm3)
      injective' := v.injective }
  have hvPath_eq : ∀ i : ℕ, (hi : i < m) → vPath ⟨i, hi⟩ = v ⟨i, hi⟩ := fun _ _ ↦ rfl
  have h1_fin : (⟨1, by omega⟩ : Fin m) = 1 := Fin.ext h1_val.symm
  have h2_fin : (⟨2, by omega⟩ : Fin m) = 2 := Fin.ext h2_val.symm
  have hprop := uniqueCommonPred_eq_of_pathGraph_start hE u vPath hl3 (t := 1) (by omega)
    (by rw [hvPath_eq, h1_fin]; exact hv_adj0.2)
    (by rw [hvPath_eq, h1_fin]; exact hv_adj1.1)
    (by rw [hvPath_eq, h2_fin]; exact hv_adj1.2)
  have hlm : l ≤ m := by
    by_contra hml
    have hm_lt_l : m < l := by omega
    obtain ⟨_, _, _, _, hm2_adj, hm1_adj⟩ := hprop (m - 2) (by omega)
    have hfin_m1 : (⟨1 + (m - 2), by omega⟩ : Fin m) = 0 - 1 := by
      ext; rw [fin_zero_sub_one_val (by omega)]; dsimp; omega
    have hfin_m1_eq : (⟨m - 2 + 1, by omega⟩ : Fin l) = ⟨m - 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hvm1_adj2 : E.Adj (v (0 - 1)) (u ⟨m - 2, by omega⟩) := by
      rw [← hfin_m1, ← hvPath_eq]; exact hm2_adj
    have hvm1_adj1 : E.Adj (v (0 - 1)) (u ⟨m - 1, by omega⟩) := by
      rw [← hfin_m1_eq, ← hfin_m1, ← hvPath_eq]; exact hm1_adj
    have hvm1_adj_z : E.Adj (v (0 - 1)) (u ⟨l - 1, by omega⟩) := by
      rw [← hz_last]; exact hz_m1
    let S := E.outNeighborSet (v (0 - 1))
    have hSfin : S.Finite := hE.outNeighborSet_finite (v (0 - 1))
    have hSle : S.ncard ≤ 2 := hE.ncard_outNeighborSet_le (v (0 - 1))
    have hne12 : u ⟨m - 2, by omega⟩ ≠ u ⟨m - 1, by omega⟩ :=
      u.injective.ne (by rw [ne_eq, Fin.ext_iff]; dsimp; omega)
    have hne13 : u ⟨m - 2, by omega⟩ ≠ u ⟨l - 1, by omega⟩ :=
      u.injective.ne (by rw [ne_eq, Fin.ext_iff]; dsimp; omega)
    have hne23 : u ⟨m - 1, by omega⟩ ≠ u ⟨l - 1, by omega⟩ :=
      u.injective.ne (by rw [ne_eq, Fin.ext_iff]; dsimp; omega)
    have h1 := Set.ncard_sdiff_singleton_add_one
      ((Digraph.mem_outNeighborSet_iff).mpr hvm1_adj2) hSfin
    have h2 := Set.ncard_sdiff_singleton_add_one (a := u ⟨m - 1, by omega⟩)
      (s := S \ {u ⟨m - 2, by omega⟩})
      ⟨(Digraph.mem_outNeighborSet_iff).mpr hvm1_adj1, hne12.symm⟩ (hSfin.subset Set.sdiff_subset)
    have h3 : 0 < ((S \ {u ⟨m - 2, by omega⟩}) \ {u ⟨m - 1, by omega⟩}).ncard :=
      (Set.ncard_pos (hSfin.subset (Set.sdiff_subset.trans Set.sdiff_subset))).mpr
        ⟨u ⟨l - 1, by omega⟩, ⟨(Digraph.mem_outNeighborSet_iff).mpr hvm1_adj_z, hne13.symm⟩,
          hne23.symm⟩
    dsimp only [S] at *
    omega
  refine ⟨hl3, ⟨v 0, hv_adj0.1, by
    change E.Adj (v 0) (u ⟨l - 1, by omega⟩); rw [← hz_last]; exact hz_0⟩,
    fun j y hyj ↦ ?_⟩
  have hin_cw : y ∈ c_w := by
    by_cases hj0 : j.val = 0
    · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hj_eq] at hyj
      have h0_eq : E.inNeighborSet (u ⟨0, by omega⟩) = {v 0, v 1} :=
        inNeighborSet_eq_pair_of_adj hE hv_adj0.1 hv_adj0.2 (v.injective.ne h01)
      have hy_mem : y ∈ E.inNeighborSet (u ⟨0, by omega⟩) := (Digraph.mem_inNeighborSet_iff).mpr hyj
      rw [h0_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hy_mem
      rcases hy_mem with rfl | rfl <;> exact hv_mem _
    · by_cases hj_last : j.val = l - 1
      · have hj_eq : j = ⟨l - 1, by omega⟩ := Fin.ext hj_last
        rw [hj_eq] at hyj
        obtain ⟨_, _, _, _, _, hl1_adj⟩ := hprop (l - 2) (by omega)
        have hl1_adj' : E.Adj (v ⟨l - 1, by omega⟩) (u ⟨l - 1, by omega⟩) := by
          have hfin_v : (⟨1 + (l - 2), by omega⟩ : Fin m) = ⟨l - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hfin_u : (⟨l - 2 + 1, by omega⟩ : Fin l) = ⟨l - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hvPath_eq, hfin_v, hfin_u] at hl1_adj
          exact hl1_adj
        have hne_v : v 0 ≠ v ⟨l - 1, by omega⟩ :=
          v.injective.ne (by rw [ne_eq, Fin.ext_iff, Fin.val_zero]; dsimp; omega)
        have hlast_eq : E.inNeighborSet (u ⟨l - 1, by omega⟩) = {v 0, v ⟨l - 1, by omega⟩} :=
          inNeighborSet_eq_pair_of_adj hE (hz_last ▸ hz_0) hl1_adj' hne_v
        have hy_mem : y ∈ E.inNeighborSet (u ⟨l - 1, by omega⟩) :=
          (Digraph.mem_inNeighborSet_iff).mpr hyj
        rw [hlast_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hy_mem
        rcases hy_mem with rfl | rfl <;> exact hv_mem _
      · have hj_lt := j.isLt
        obtain ⟨_, _, _, _, _, hk_adj1⟩ := hprop (j.val - 1) (by omega)
        have hk_adj1' : E.Adj (v ⟨j.val, by omega⟩) (u j) := by
          have hfin_v : (⟨1 + (j.val - 1), by omega⟩ : Fin m) = ⟨j.val, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hfin_u : (⟨j.val - 1 + 1, by omega⟩ : Fin l) = j := Fin.ext (by dsimp; omega)
          rw [hvPath_eq, hfin_v, hfin_u] at hk_adj1
          exact hk_adj1
        obtain ⟨_, _, _, _, hk_adj3, _⟩ := hprop j.val (by omega)
        have hk_adj3' : E.Adj (v ⟨j.val + 1, by omega⟩) (u j) := by
          have hfin_v : (⟨1 + j.val, by omega⟩ : Fin m) = ⟨j.val + 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hfin_u : (⟨j.val, by omega⟩ : Fin l) = j := Fin.ext rfl
          rw [hvPath_eq, hfin_v, hfin_u] at hk_adj3
          exact hk_adj3
        have hne_v : v ⟨j.val, by omega⟩ ≠ v ⟨j.val + 1, by omega⟩ :=
          v.injective.ne (by rw [ne_eq, Fin.ext_iff]; dsimp; omega)
        have hj_eq : E.inNeighborSet (u j) = {v ⟨j.val, by omega⟩, v ⟨j.val + 1, by omega⟩} :=
          inNeighborSet_eq_pair_of_adj hE hk_adj1' hk_adj3' hne_v
        have hy_mem : y ∈ E.inNeighborSet (u j) := (Digraph.mem_inNeighborSet_iff).mpr hyj
        rw [hj_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hy_mem
        rcases hy_mem with rfl | rfl <;> exact hv_mem _
  exact hcw_not_cu y hin_cw

private lemma isTrivialComp_of_isBoundedCCEGraph_of_pathCompCount_eq_one {V : Type*}
    {G : SimpleGraph V} (hCCE : G.IsBoundedCCEGraph 2 2) (hPOC : PathOrCycleComponents G)
    (hp1 : pathCompCount G = 1) {c_u : G.ConnectedComponent} (hc_u : IsPathComp c_u) :
    IsTrivialComp c_u := by
  by_contra hntriv
  obtain ⟨D, hD, hG⟩ := isBoundedCCEGraph_iff.mp hCCE
  obtain ⟨l, hl1, ⟨e_u⟩⟩ := isPathComp_iff.mp hc_u
  have hl2 : 2 ≤ l := by
    by_contra hlt2
    have hl_eq1 : l = 1 := by omega
    subst hl_eq1
    exact hntriv (isTrivialComp_iff_iso_pathGraph_one.mpr ⟨e_u⟩)
  have hex_ext : ∃ i : ℕ, ∃ hi : i + 1 < l,
      uniqueCommonPrey D (e_u.symm ⟨i, by omega⟩).1 (e_u.symm ⟨i + 1, hi⟩).1 ∉ c_u ∨
      uniqueCommonPred D (e_u.symm ⟨i, by omega⟩).1 (e_u.symm ⟨i + 1, hi⟩).1 ∉ c_u := by
    by_contra hall_in
    push Not at hall_in
    let Du := D.induce c_u.supp
    have hDu_bound : Du.IsDegreeBounded 2 2 := hD.induce c_u.supp
    have hDu_cce : Du.cceGraph = c_u.toSimpleGraph := by
      refine le_antisymm ?_ ?_
      · intro a b hab
        exact hG ▸ Digraph.cceGraph_induce_le D c_u.supp hab
      · intro a b hab
        have hab_p := e_u.map_rel_iff.mpr hab
        rw [pathGraph_adj] at hab_p
        have hstep : ∀ p q : c_u, (e_u p).val + 1 = (e_u q).val → Du.cceGraph.Adj p q := by
          intro p q hpq
          let i := (e_u p).val
          have hi : i + 1 < l := by have := (e_u q).isLt; omega
          have hp_eq : p = e_u.symm ⟨i, by omega⟩ := by
            apply e_u.injective; simp only [RelIso.apply_symm_apply]; ext; rfl
          have hq_eq : q = e_u.symm ⟨i + 1, hi⟩ := by
            apply e_u.injective; simp only [RelIso.apply_symm_apply]; ext; exact hpq.symm
          have hadj_D : D.cceGraph.Adj p.1 q.1 := by
            rw [hG]; exact e_u.map_rel_iff.mp (pathGraph_adj.mpr (.inl hpq))
          have hadj_D' : D.cceGraph.Adj (e_u.symm ⟨i, by omega⟩).1
              (e_u.symm ⟨i + 1, hi⟩).1 := hp_eq ▸ hq_eq ▸ hadj_D
          have hx := adj_uniqueCommonPrey_of_cceGraph_adj hadj_D'
          have hy := adj_uniqueCommonPred_of_cceGraph_adj hadj_D'
          obtain ⟨hx_in, hy_in⟩ := hall_in i hi
          refine (Digraph.cceGraph_adj Du p q).mpr
            ⟨fun h ↦ hadj_D.ne (congrArg Subtype.val h), ?_, ?_⟩
          · refine ⟨⟨uniqueCommonPrey D (e_u.symm ⟨i, by omega⟩).1
                (e_u.symm ⟨i + 1, hi⟩).1, hx_in⟩, ?_, ?_⟩
            · exact Digraph.induce_adj.mpr (by rw [congrArg Subtype.val hp_eq]; exact hx.1)
            · exact Digraph.induce_adj.mpr (by rw [congrArg Subtype.val hq_eq]; exact hx.2)
          · refine ⟨⟨uniqueCommonPred D (e_u.symm ⟨i, by omega⟩).1
                (e_u.symm ⟨i + 1, hi⟩).1, hy_in⟩, ?_, ?_⟩
            · exact Digraph.induce_adj.mpr (by rw [congrArg Subtype.val hp_eq]; exact hy.1)
            · exact Digraph.induce_adj.mpr (by rw [congrArg Subtype.val hq_eq]; exact hy.2)
        rcases hab_p with hpq | hqp
        · exact hstep a b hpq
        · exact (hstep b a hqp).symm
    have hpath_cce : (pathGraph l).IsBoundedCCEGraph 2 2 :=
      isBoundedCCEGraph_of_iso hDu_bound (hDu_cce.symm ▸ e_u)
    exact not_isBoundedCCEGraph_pathGraph hl2 hpath_cce
  obtain ⟨i, hi, hor⟩ := hex_ext
  have hadj_i : D.cceGraph.Adj (e_u.symm ⟨i, by omega⟩).1 (e_u.symm ⟨i + 1, hi⟩).1 := by
    rw [hG]; exact e_u.symm.map_rel_iff.mpr (pathGraph_adj.mpr (.inl rfl))
  have hrev : ∀ E : Digraph V, E.IsDegreeBounded 2 2 → E.cceGraph = G →
      (∃ i' : ℕ, ∃ hi' : i' + 1 < l, ∃ w : V, w ∉ c_u ∧
        E.Adj w (e_u.symm ⟨i', by omega⟩).1 ∧ E.Adj w (e_u.symm ⟨i' + 1, hi'⟩).1) → False := by
    intro E hE hEG hexE
    obtain ⟨hl3, ⟨y, hy0, hyl⟩, hno_in⟩ := external_pred_imp hPOC hp1 hc_u hl2 e_u hE hEG hexE
    have hadj01 : E.cceGraph.Adj (e_u.symm ⟨0, by omega⟩).1 (e_u.symm ⟨1, by omega⟩).1 := by
      rw [hEG]; exact e_u.symm.map_rel_iff.mpr (pathGraph_adj.mpr (.inl rfl))
    have hx_adj := adj_uniqueCommonPrey_of_cceGraph_adj hadj01
    let x := uniqueCommonPrey E (e_u.symm ⟨0, by omega⟩).1 (e_u.symm ⟨1, by omega⟩).1
    have hx_not : x ∉ c_u := by
      intro hxc
      let j : Fin l := e_u ⟨x, hxc⟩
      have hj_eq : (e_u.symm j).1 = x := congrArg Subtype.val (e_u.symm_apply_apply _)
      exact hno_in j (e_u.symm ⟨0, by omega⟩).1 (by rw [hj_eq]; exact hx_adj.1)
        (e_u.symm ⟨0, by omega⟩).2
    have hex_rev : ∃ i' : ℕ, ∃ hi' : i' + 1 < l, ∃ w : V, w ∉ c_u ∧
        E.reverse.Adj w (e_u.symm ⟨i', by omega⟩).1 ∧
        E.reverse.Adj w (e_u.symm ⟨i' + 1, hi'⟩).1 :=
      ⟨0, by omega, x, hx_not, hx_adj.1, hx_adj.2⟩
    obtain ⟨_, ⟨x', hx0, hxl⟩, _⟩ :=
      external_pred_imp hPOC hp1 hc_u hl2 e_u hE.reverse
        (by simpa [Digraph.cceGraph_reverse] using hEG) hex_rev
    have h0_ne_last : (e_u.symm ⟨0, by omega⟩).1 ≠ (e_u.symm ⟨l - 1, by omega⟩).1 :=
      (Subtype.val_injective.comp e_u.symm.injective).ne
        (by rw [ne_eq, Fin.ext_iff]; dsimp; omega)
    have hcce_0_last : E.cceGraph.Adj (e_u.symm ⟨0, by omega⟩).1
        (e_u.symm ⟨l - 1, by omega⟩).1 :=
      (Digraph.cceGraph_adj E _ _).mpr ⟨h0_ne_last, ⟨x', hx0, hxl⟩, ⟨y, hy0, hyl⟩⟩
    rw [hEG] at hcce_0_last
    have hadj_path : (pathGraph l).Adj ⟨0, by omega⟩ ⟨l - 1, by omega⟩ := by
      have h1 : c_u.toSimpleGraph.Adj (e_u.symm ⟨0, by omega⟩) (e_u.symm ⟨l - 1, by omega⟩) :=
        hcce_0_last
      simpa only [RelIso.apply_symm_apply] using e_u.map_rel_iff.mpr h1
    rw [pathGraph_adj] at hadj_path
    dsimp at hadj_path
    omega
  rcases hor with hprey | hpred
  · exact hrev D.reverse hD.reverse (by simpa [Digraph.cceGraph_reverse] using hG)
      ⟨i, hi, _, hprey, adj_uniqueCommonPrey_of_cceGraph_adj hadj_i⟩
  · exact hrev D hD hG ⟨i, hi, _, hpred, adj_uniqueCommonPred_of_cceGraph_adj hadj_i⟩

end ForwardDirection

section MainTheorems

/-- **Theorem `thm:sumup`**: a finite simple graph `G` is a `⟨2, 2⟩`-CCE graph if and only if
every connected component of `G` is a path or a cycle and, whenever `G` has a unique path
component, that path component is trivial (`K₁`). -/
theorem isBoundedCCEGraph_two_two_iff {V : Type*} [Finite V] {G : SimpleGraph V} :
    G.IsBoundedCCEGraph 2 2 ↔ ValidTwoTwoCCECondition G := by
  refine ⟨fun hCCE ↦ ?_, isBoundedCCEGraph_of_validTwoTwoCCECondition⟩
  have hPOC : PathOrCycleComponents G := pathOrCycleComponents_of_isBoundedCCEGraph hCCE
  exact validTwoTwoCCECondition_iff.mpr ⟨hPOC, fun hp1 c hc ↦
    isTrivialComp_of_isBoundedCCEGraph_of_pathCompCount_eq_one hCCE hPOC hp1 hc⟩

/-- **Corollary `cor:interval`**: a finite simple graph `G` is simultaneously an interval graph and
a `⟨2, 2⟩`-CCE graph if and only if every connected component of `G` is a path or a triangle (`C₃`)
and, whenever `G` has a unique path component, that path component is trivial (`K₁`). -/
theorem isIntervalGraph_and_isBoundedCCEGraph_iff {V : Type*} [Finite V] {G : SimpleGraph V} :
    (IsIntervalGraph G ∧ G.IsBoundedCCEGraph 2 2) ↔ ValidTwoTwoIntervalCCECondition G := by
  constructor
  · rintro ⟨hint, hCCE⟩
    obtain ⟨hPOC, htriv⟩ := validTwoTwoCCECondition_iff.mp (isBoundedCCEGraph_two_two_iff.mp hCCE)
    have hint_c := isIntervalGraph_iff_forall_connectedComponent.mp hint
    refine validTwoTwoIntervalCCECondition_iff.mpr
      ⟨pathOrTriangleComponents_iff.mpr fun c ↦ ?_, htriv⟩
    rcases pathOrCycleComponents_iff.mp hPOC c with hc | hc
    · exact .inl hc
    · exact .inr (isCycleComp_and_isIntervalGraph_iff_isTriangleComp.mp ⟨hc, hint_c c⟩)
  · intro h
    exact ⟨h.isIntervalGraph, isBoundedCCEGraph_two_two_iff.mpr h.validTwoTwoCCECondition⟩

/-- **Corollary `(⋆)`**: every finite acyclic `⟨2, 2⟩`-CCE graph has only path and cycle connected
components. -/
theorem pathOrCycleComponents_of_isAcyclicCCEGraph {V : Type*} [Finite V] {G : SimpleGraph V}
    (h : G.IsAcyclicCCEGraph 2 2) : PathOrCycleComponents G :=
  pathOrCycleComponents_of_isBoundedCCEGraph h.isBoundedCCEGraph

end MainTheorems

end Papers.arxiv_2405_13363
