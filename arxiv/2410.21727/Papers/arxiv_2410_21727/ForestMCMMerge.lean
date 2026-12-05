module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianle Jiang, Yuhao Zhang, "Edge Arrival
   Online Matching: The Power of Free Disposal on Acyclic Graphs", arXiv:2410.21727,
   https://arxiv.org/abs/2410.21727. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_21727.ForestMCMMergeCore

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Online MCM on Forests: Non-Trivial Merging (Repaired Algorithm 4)

Proves invariant preservation, approximate dual feasibility, and the `lem:rounding2` non-trivial
merge condition for repaired Algorithm 4 (`stepNonTrivialMerge`, `main.tex:674-765`) of
Jiang–Zhang (`arXiv:2410.21727`), covering:
* the no-matching merge lemma (`main.tex:680-687`) and **Lemma `lem:mergenomatch`**
  (`main.tex:689-695`),
* the positive-matching merge lemma (`main.tex:744-757`) and **Lemma `lem:merging_adf`**
  (`main.tex:759-765`), and
* the rounding merge bound `x(u, v) ≤ (1 - x_after(u)) (1 - x_after(v))` (`main.tex:881-915`).

## Main results

* `Papers.arxiv_2410_21727.stepNonTrivialMerge_preserves`: full invariant preservation,
  monotonicity (free disposal), and rounding merge bound for repaired Algorithm 4.
-/

open scoped BigOperators

public section

namespace Papers.arxiv_2410_21727

section ForestMCMMerge

variable {V : Type*}

/-! ### Preservation of `stepNonTrivialMerge` (Repaired Algorithm 4) -/

/-- Preservation, monotonicity (free disposal), and rounding merge bound for repaired Algorithm 4
(`stepNonTrivialMerge`, `main.tex:674-765`). Covers:
* no-matching merges (`main.tex:680-687`, Lemma `lem:mergenomatch`),
* positive-matching merges (`main.tex:744-757`, Lemma `lem:merging_adf`), and
* the `lem:rounding2` non-trivial merge bound `x(u, v) ≤ (1 - x_after(u)) (1 - x_after(v))`. -/
theorem stepNonTrivialMerge_preserves [DecidableEq V] {L : List (Sym2 V)} {u v : V}
    (hL : IsForestArrival (L ++ [s(u, v)])) {st : ForestMCMState V} (hinv : ForestMCMInv L st)
    (hu_act : u ∈ activeVerts L) (hv_act : v ∈ activeVerts L)
    (hu_ni : st.vtype u ≠ .isolated) (hv_ni : st.vtype v ≠ .isolated) :
    ForestMCMInv (L ++ [s(u, v)]) (st.stepNonTrivialMerge u v) ∧
    (∀ e ∈ L, (st.stepNonTrivialMerge u v).x e ≤ st.x e) ∧
    (st.stepNonTrivialMerge u v).x s(u, v) ≤
      (1 - incidentSum L (st.stepNonTrivialMerge u v).x u) *
      (1 - incidentSum L (st.stepNonTrivialMerge u v).x v) := by
  classical
  have hnr := hL.not_reachable_of_append_singleton
  have huv : u ≠ v := hnr.1
  have he_notL : s(u, v) ∉ L := hnr.2.1
  have hnot_reach : ¬ (graphOfEdges L).Reachable u v := hnr.2.2
  -- Phase 1: safe disposal on `u` if `u` is a leaf
  set st₁ := if st.vtype u = .leaf then st.disposeLeafEdge u else st
  set S₁ : Finset V := if st.vtype u = .leaf then {u} else ∅
  have hphase1 : ForestMCMInvExcept S₁ L st₁ ∧
      st₁.edges = L ∧ st₁.vtype = st.vtype ∧ st₁.parent = st.parent ∧
      st₁.isRoot = st.isRoot ∧ st₁.isGrowing = st.isGrowing ∧ st₁.nonTrivReps = st.nonTrivReps ∧
      (∀ e, st₁.x e ≤ st.x e) ∧
      (∀ w ∈ S₁, w = u ∧ st.vtype w = .leaf) ∧
      (st.vtype u = .leaf → u ∈ S₁ ∧ incidentSum L st₁.x u ≤ 3 / 8) ∧
      (∀ w, st.vtype w = .leaf → w ≠ u → ∀ e, w ∈ e → st₁.x e = st.x e) := by
    by_cases hul : st.vtype u = .leaf
    · obtain ⟨_, _, p_u, hpu, hpeL, _, _⟩ := hinv.leaf_props u hul
      have hdisp := disposeLeafEdge_spec hinv.toExceptEmpty hul hpu (Finset.notMem_empty u)
        (fun _ h ↦ absurd h (Finset.notMem_empty _))
      simp only [st₁, S₁, ite_eq_left hul]
      obtain ⟨hi1, hed1, _, hvt1, hpar1, hrt1, hgr1, hrep1, hx3, hle, hne, _, _⟩ := hdisp
      have hinc : incidentSum L (st.disposeLeafEdge u).x u ≤ 3 / 8 := by
        rw [hi1.incidentSum_leaf_eq (by rw [hvt1, hul]) (by rw [hpar1, hpu])]; exact hx3
      refine ⟨by simpa using hi1, hed1, hvt1, hpar1, hrt1, hgr1, hrep1, hle,
        fun w hw ↦ ⟨Finset.mem_singleton.mp hw, (Finset.mem_singleton.mp hw) ▸ hul⟩,
        fun _ ↦ ⟨Finset.mem_singleton_self u, hinc⟩, fun w hwl hwu e hwe ↦ ?_⟩
      have he_ne : e ≠ s(p_u, u) := fun h ↦ by
        rw [h, Sym2.mem_iff] at hwe
        rcases hwe with rfl | rfl
        · have hp_nl := (hinv.parent_spec u w hpu).2.2.2.1
          rcases hp_nl with h4 | h4 <;> rw [hwl] at h4 <;> simp at h4
        · exact hwu rfl
      exact hne e he_ne
    · dsimp only [st₁, S₁]; rw [ite_eq_right hul, ite_eq_right hul]
      exact ⟨hinv.toExceptEmpty, hinv.edges_eq, rfl, rfl, rfl, rfl, rfl, fun _ ↦ le_rfl,
        fun _ h ↦ absurd h (Finset.notMem_empty _), fun h ↦ absurd h hul, fun _ _ _ _ _ ↦ rfl⟩
  obtain ⟨hinv1, hed1, hvt1, hpar1, hrt1, hgr1, hrep1, hx1_le, hS1_spec, hleaf1_u, hx1_other⟩ :=
    hphase1
  -- Phase 2: safe disposal on `v` if `v` is a leaf
  set st₂ := if st₁.vtype v = .leaf then st₁.disposeLeafEdge v else st₁
  set S₂ : Finset V := if st₁.vtype v = .leaf then insert v S₁ else S₁
  have hphase2 : ForestMCMInvExcept S₂ L st₂ ∧
      st₂.edges = L ∧ st₂.vtype = st.vtype ∧ st₂.parent = st.parent ∧
      st₂.isRoot = st.isRoot ∧ st₂.isGrowing = st.isGrowing ∧ st₂.nonTrivReps = st.nonTrivReps ∧
      (∀ e, st₂.x e ≤ st.x e) ∧
      (∀ w ∈ S₂, w = u ∨ w = v) ∧
      (∀ w ∈ S₂, st₂.vtype w = .leaf) ∧
      (st₂.vtype u = .leaf → u ∈ S₂ ∧ incidentSum L st₂.x u ≤ 3 / 8) ∧
      (st₂.vtype v = .leaf → v ∈ S₂ ∧ incidentSum L st₂.x v ≤ 3 / 8) := by
    by_cases hvl : st₁.vtype v = .leaf
    · have hvl0 : st.vtype v = .leaf := by rwa [hvt1] at hvl
      obtain ⟨_, _, p_v, hpv, hpeL, _, _⟩ := hinv.leaf_props v hvl0
      have hpv1 : st₁.parent v = some p_v := by rw [hpar1, hpv]
      have hv_notS1 : v ∉ S₁ := fun hm ↦ huv.symm (hS1_spec v hm).1
      have hnoS1 : ∀ w ∈ S₁, st₁.parent w ≠ some p_v := fun w hw hwp ↦ by
        obtain ⟨rfl, _⟩ := hS1_spec w hw
        rw [hpar1] at hwp
        have hu_pv : (graphOfEdges L).Reachable w p_v :=
          (graphOfEdges_adj.mpr ⟨(hinv.parent_spec w p_v hwp).1,
            by simpa [Sym2.eq_swap] using (hinv.parent_spec w p_v hwp).2.1⟩).reachable
        have hv_pv : (graphOfEdges L).Reachable v p_v :=
          (graphOfEdges_adj.mpr ⟨(hinv.parent_spec v p_v hpv).1,
            by simpa [Sym2.eq_swap] using (hinv.parent_spec v p_v hpv).2.1⟩).reachable
        exact hnot_reach (hu_pv.trans hv_pv.symm)
      have hdisp := disposeLeafEdge_spec hinv1 hvl hpv1 hv_notS1 hnoS1
      simp only [st₂, S₂, ite_eq_left hvl]
      obtain ⟨hi2, hed2, _, hvt2, hpar2, hrt2, hgr2, hrep2, hx3, hle2, _, _, _⟩ := hdisp
      have hinc_v : incidentSum L (st₁.disposeLeafEdge v).x v ≤ 3 / 8 := by
        rw [hi2.incidentSum_leaf_eq (by rw [hvt2, hvl]) (by rw [hpar2, hpv1])]; exact hx3
      refine ⟨hi2, hed2, hvt2.trans hvt1, hpar2.trans hpar1, hrt2.trans hrt1, hgr2.trans hgr1,
        hrep2.trans hrep1, fun e ↦ (hle2 e).trans (hx1_le e),
        fun w hw ↦ (Finset.mem_insert.mp hw).imp_right (fun h ↦ (hS1_spec w h).1) |>.symm,
        fun w hw ↦ by
          rw [hvt2, hvt1]
          rcases Finset.mem_insert.mp hw with rfl | hw1
          · exact hvl0
          · exact (hS1_spec w hw1).2,
        fun hul2 ↦ by
          have hul0 : st.vtype u = .leaf := by rwa [hvt2, hvt1] at hul2
          obtain ⟨huS1, hinc1⟩ := hleaf1_u hul0
          refine ⟨Finset.mem_insert_of_mem huS1, ?_⟩
          have hle_inc : incidentSum L (st₁.disposeLeafEdge v).x u ≤ incidentSum L st₁.x u := by
            rw [incidentSum_eq_sum, incidentSum_eq_sum]
            exact Finset.sum_le_sum fun e _ ↦ hle2 e
          linarith,
        fun _ ↦ ⟨Finset.mem_insert_self v S₁, hinc_v⟩⟩
    · simp only [st₂, S₂, ite_eq_right hvl]
      refine ⟨hinv1, hed1, hvt1, hpar1, hrt1, hgr1, hrep1, hx1_le,
        fun w hw ↦ Or.inl (hS1_spec w hw).1,
        fun w hw ↦ by rw [hvt1]; exact (hS1_spec w hw).2,
        fun hul1 ↦ hleaf1_u (by rwa [hvt1] at hul1),
        fun hvl1 ↦ absurd hvl1 hvl⟩
  obtain ⟨hinv2, hed2, hvt2, hpar2, hrt2, hgr2, hrep2, hx2_le, hS2_sub, hS2_leaf, hleaf2_u,
    hleaf2_v⟩ := hphase2
  have hu_ni2 : st₂.vtype u ≠ .isolated := by rw [hvt2]; exact hu_ni
  have hv_ni2 : st₂.vtype v ≠ .isolated := by rw [hvt2]; exact hv_ni
  have hu_nina2 : st₂.vtype u ≠ .inactive := fun h ↦ (hinv2.vtype_inactive u).mp h hu_act
  have hv_nina2 : st₂.vtype v ≠ .inactive := fun h ↦ (hinv2.vtype_inactive v).mp h hv_act
  -- Existence of the representative `r_v` for `v`'s component
  have hrv_ex : ∃ r ∈ st₂.nonTrivReps, (graphOfEdges st.edges).Reachable v r := by
    rw [hinv.edges_eq]; exact hinv2.reps_cover v hv_act hv_ni2
  set r_v := hrv_ex.choose
  have hrv_mem : r_v ∈ st₂.nonTrivReps := hrv_ex.choose_spec.1
  have hrv_reach : (graphOfEdges L).Reachable v r_v := by
    rw [← hinv.edges_eq]; exact hrv_ex.choose_spec.2
  have hinc_L_update : ∀ (x0 : Sym2 V → ℝ) (val : ℝ) (w : V),
      incidentSum L (Function.update x0 s(u, v) val) w = incidentSum L x0 w := fun x0 val w ↦ by
    rw [incidentSum_eq_sum, incidentSum_eq_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hne : e ≠ s(u, v) := fun h ↦
      he_notL (h ▸ List.mem_toFinset.mp (Finset.mem_filter.mp he).1)
    exact Function.update_of_ne hne val x0
  rw [ForestMCMState.stepNonTrivialMerge_eq]
  change let reps' := if h : ∃ r ∈ st₂.nonTrivReps, (graphOfEdges st.edges).Reachable v r then
        st₂.nonTrivReps.erase h.choose else st₂.nonTrivReps
      _
  dsimp only
  rw [dite_eq_left hrv_ex]
  -- Now branch on the 4 cases of repaired Algorithm 4
  by_cases hsum38 : 3 / 8 ≤ st₂.α u + st₂.α v
  · -- Branch 1: No-matching merge (`x(u, v) = 0`, `lem:mergenomatch`)
    rw [ite_eq_left hsum38]
    set αu := if st₂.vtype u = .leaf then (2 / 8 : ℝ)
              else if st₂.vtype u = .typeB ∧ st₂.α u = 2 / 8 then 3 / 8 else st₂.α u
    set αv := if st₂.vtype v = .leaf then (2 / 8 : ℝ)
              else if st₂.vtype v = .typeB ∧ st₂.α v = 2 / 8 then 3 / 8 else st₂.α v
    set tu := if st₂.vtype u = .leaf then ForestVType.typeB else st₂.vtype u
    set tv := if st₂.vtype v = .leaf then ForestVType.typeB else st₂.vtype v
    have hαu_ge : st₂.α u ≤ αu := by
      dsimp only [αu]; split_ifs with h1 h2
      · rw [(hinv2.leaf_props u h1).1]; norm_num
      · linarith [h2.2]
      · exact le_rfl
    have hαv_ge : st₂.α v ≤ αv := by
      dsimp only [αv]; split_ifs with h1 h2
      · rw [(hinv2.leaf_props v h1).1]; norm_num
      · linarith [h2.2]
      · exact le_rfl
    have hαu_grid : IsEighthGrid αu := by
      dsimp only [αu]; split_ifs
      · exact isEighthGrid_nat_div 2
      · exact isEighthGrid_nat_div 3
      · exact hinv2.α_grid u
    have hαv_grid : IsEighthGrid αv := by
      dsimp only [αv]; split_ifs
      · exact isEighthGrid_nat_div 2
      · exact isEighthGrid_nat_div 3
      · exact hinv2.α_grid v
    have hnonleaf_38 : ∀ w, st₂.vtype w ≠ .inactive → st₂.vtype w ≠ .isolated →
        st₂.vtype w ≠ .leaf →
        3 / 8 ≤ (if st₂.vtype w = .typeB ∧ st₂.α w = 2 / 8 then (3 / 8 : ℝ) else st₂.α w) := by
      intro w hni1 hni2 hnl
      cases htw : st₂.vtype w with
      | inactive => exact absurd htw hni1
      | isolated => exact absurd htw hni2
      | leaf => exact absurd htw hnl
      | typeA => rw [ite_eq_right (by simp)]; exact (hinv2.typeA_inv w htw).1
      | typeB =>
        by_cases h28 : st₂.α w = 2 / 8
        · rw [ite_eq_left ⟨rfl, h28⟩]
        · rw [ite_eq_right (fun h ↦ h28 h.2)]
          by_contra hlt
          exact h28 (isEighthGrid_eq_two_eighths (hinv2.α_grid w) (hinv2.typeB_inv w htw).1
            (lt_of_not_ge hlt))
    have hdual_uv : 5 / 8 ≤ αu + αv + 0 := by
      dsimp only [αu, αv]
      by_cases hul : st₂.vtype u = .leaf
      · have hαu0 : st₂.α u = 0 := (hinv2.leaf_props u hul).1
        have hvl : st₂.vtype v ≠ .leaf := fun h ↦ by
          have := (hinv2.leaf_props v h).1; linarith
        rw [ite_eq_left hul, ite_eq_right hvl]
        linarith [hnonleaf_38 v hv_nina2 hv_ni2 hvl]
      · rw [ite_eq_right hul]
        by_cases hvl : st₂.vtype v = .leaf
        · rw [ite_eq_left hvl]
          linarith [hnonleaf_38 u hu_nina2 hu_ni2 hul]
        · rw [ite_eq_right hvl]
          linarith [hnonleaf_38 u hu_nina2 hu_ni2 hul, hnonleaf_38 v hv_nina2 hv_ni2 hvl]
    have hsurp : (αu - st₂.α u) + (αv - st₂.α v) + 0 ≤ 0 + 2 / 8 := by
      dsimp only [αu, αv]
      by_cases hul : st₂.vtype u = .leaf
      · have hαu0 : st₂.α u = 0 := (hinv2.leaf_props u hul).1
        have hvl : st₂.vtype v ≠ .leaf := fun h ↦ by
          have := (hinv2.leaf_props v h).1; linarith
        have hne28 : ¬ (st₂.vtype v = .typeB ∧ st₂.α v = 2 / 8) := fun h ↦ by linarith [h.2]
        rw [ite_eq_left hul, ite_eq_right hvl, ite_eq_right hne28]; linarith
      · by_cases hvl : st₂.vtype v = .leaf
        · have hαv0 : st₂.α v = 0 := (hinv2.leaf_props v hvl).1
          have hne28 : ¬ (st₂.vtype u = .typeB ∧ st₂.α u = 2 / 8) := fun h ↦ by linarith [h.2]
          rw [ite_eq_right hul, ite_eq_right hne28, ite_eq_left hvl]; linarith
        · rw [ite_eq_right hul, ite_eq_right hvl]
          have hdu : (if st₂.vtype u = .typeB ∧ st₂.α u = 2 / 8 then (3 / 8 : ℝ) else st₂.α u) -
              st₂.α u ≤ 1 / 8 := by
            by_cases h1 : st₂.vtype u = .typeB ∧ st₂.α u = 2 / 8
            · rw [ite_eq_left h1]; linarith [h1.2]
            · rw [ite_eq_right h1]; linarith
          have hdv : (if st₂.vtype v = .typeB ∧ st₂.α v = 2 / 8 then (3 / 8 : ℝ) else st₂.α v) -
              st₂.α v ≤ 1 / 8 := by
            by_cases h2 : st₂.vtype v = .typeB ∧ st₂.α v = 2 / 8
            · rw [ite_eq_left h2]; linarith [h2.2]
            · rw [ite_eq_right h2]; linarith
          linarith
    have hunsafe_b1 : ∀ w (hwl : st₂.vtype w = .leaf → incidentSum L st₂.x w ≤ 3 / 8),
        (if st₂.vtype w = .leaf then ForestVType.typeB else st₂.vtype w) = .typeB →
        5 / 8 ≤ (if st₂.vtype w = .leaf then (2 / 8 : ℝ)
          else if st₂.vtype w = .typeB ∧ st₂.α w = 2 / 8 then 3 / 8 else st₂.α w) + 1 -
          (incidentSum L st₂.x w + 0) := by
      intro w hwl htb
      by_cases hl : st₂.vtype w = .leaf
      · rw [ite_eq_left hl]; linarith [hwl hl]
      · rw [ite_eq_right hl] at htb ⊢
        rcases hinv2.unsafe_spec w htb with hs | ⟨hαw, hincw, _⟩
        · split_ifs with h28
          · linarith [h28.2]
          · linarith
        · rw [ite_eq_left ⟨htb, hαw⟩]; linarith
    have hcore := nonTrivialMerge_core hL (MergeBaseSpec.refl hinv2) hu_act hv_act hu_ni2 hv_ni2
      hS2_sub hS2_leaf hleaf2_u hleaf2_v hrv_mem hrv_reach
      (le_refl 0) isEighthGrid_zero
      (by linarith [hinv2.feasible.incident_le_one u])
      (by linarith [hinv2.feasible.incident_le_one v])
      hαu_grid hαv_grid hαu_ge hαv_ge rfl rfl (fun h ↦ by linarith)
      (fun hA ↦ by dsimp only [αu]; simp [hA])
      (fun hA ↦ by dsimp only [αv]; simp [hA])
      (fun hB ↦ by
        dsimp only [αu, tu] at hB ⊢
        by_cases hl : st₂.vtype u = .leaf
        · rw [ite_eq_left hl]
        · rw [ite_eq_right hl] at hB ⊢
          split_ifs with h28
          · norm_num
          · exact (hinv2.typeB_inv u hB).1)
      (fun hB ↦ by
        dsimp only [αv, tv] at hB ⊢
        by_cases hl : st₂.vtype v = .leaf
        · rw [ite_eq_left hl]
        · rw [ite_eq_right hl] at hB ⊢
          split_ifs with h28
          · norm_num
          · exact (hinv2.typeB_inv v hB).1)
      (Or.inl rfl)
      (fun hB ↦ Or.inl (hunsafe_b1 u (fun h ↦ (hleaf2_u h).2) hB))
      (fun hB ↦ Or.inl (hunsafe_b1 v (fun h ↦ (hleaf2_v h).2) hB))
      hsurp hdual_uv
      (fun e heL hniL x y heq hxS hyS ↦ by
        have hge : ∀ w, st₂.α w ≤ Function.update (Function.update st₂.α u αu) v αv w := fun w ↦ by
          by_cases hwv : w = v
          · rw [hwv, Function.update_self]; exact hαv_ge
          · rw [Function.update_of_ne hwv]
            by_cases hwu : w = u
            · rw [hwu, Function.update_self]; exact hαu_ge
            · rw [Function.update_of_ne hwu]
        linarith [hinv2.dual_feas e heL hniL x y heq hxS hyS, hge x, hge y])
    have hβ_upd : Function.update st₂.β s(u, v) 0 = st₂.β := by
      ext e; by_cases h : e = s(u, v)
      · rw [h, Function.update_self, hinv2.β_zero_notMem s(u, v) he_notL]
      · rw [Function.update_of_ne h]
    dsimp only at hcore
    rw [hβ_upd] at hcore
    have hst_eq :
        ({ st₂ with
          edges := st.edges ++ [s(u, v)]
          x := Function.update st₂.x s(u, v) 0
          α := Function.update (Function.update st₂.α u αu) v αv
          vtype := Function.update (Function.update st₂.vtype u tu) v tv
          isGrowing := Function.update st₂.isGrowing s(u, v) false
          nonTrivReps := st₂.nonTrivReps.erase r_v } : ForestMCMState V) =
        { st₂ with
          edges := L ++ [s(u, v)]
          x := Function.update st₂.x s(u, v) 0
          α := Function.update (Function.update st₂.α u αu) v αv
          vtype := Function.update (Function.update st₂.vtype u tu) v tv
          isGrowing := Function.update st₂.isGrowing s(u, v) false
          nonTrivReps := st₂.nonTrivReps.erase r_v } := by
      congr 1; rw [hinv.edges_eq]
    rw [hst_eq]
    refine ⟨hcore.1, fun e heL ↦ (hcore.2 e heL).trans (hx2_le e), ?_⟩
    dsimp only
    rw [Function.update_self, hinc_L_update, hinc_L_update]
    exact mul_nonneg (by linarith [hinv2.feasible.incident_le_one u])
      (by linarith [hinv2.feasible.incident_le_one v])
  · rw [ite_eq_right hsum38]
    by_cases hboth : st₂.vtype u = .leaf ∧ st₂.vtype v = .leaf
    · -- Branch 2: Both leaves (`x(u, v) = 3/8, α = 2/8, β = 1/8`, `lem:merging_adf`)
      rw [ite_eq_left hboth]
      have hαu0 : st₂.α u = 0 := (hinv2.leaf_props u hboth.1).1
      have hαv0 : st₂.α v = 0 := (hinv2.leaf_props v hboth.2).1
      have hinc_u3 : incidentSum L st₂.x u ≤ 3 / 8 := (hleaf2_u hboth.1).2
      have hinc_v3 : incidentSum L st₂.x v ≤ 3 / 8 := (hleaf2_v hboth.2).2
      have hunsafe_leaf : ∀ w, incidentSum L st₂.x w ≤ 3 / 8 →
          5 / 8 ≤ (2 / 8 : ℝ) + 1 - (incidentSum L st₂.x w + 3 / 8) ∨
          ((2 / 8 : ℝ) = 2 / 8 ∧ incidentSum L st₂.x w + 3 / 8 = 6 / 8 ∧ (1 / 8 : ℝ) = 1 / 8) := by
        intro w h3
        by_cases heq3 : incidentSum L st₂.x w = 3 / 8
        · right; exact ⟨rfl, by linarith, rfl⟩
        · left
          have hg : IsEighthGrid (incidentSum L st₂.x w) := by
            rw [incidentSum_eq_sum]; exact isEighthGrid_sum _ _ fun e _ ↦ hinv2.x_grid e
          obtain ⟨k, hk⟩ := isEighthGrid_iff.mp hg
          have hk3 : k < 3 := by
            have hle3 : (k : ℝ) ≤ 3 := by linarith
            have hne3 : (k : ℝ) ≠ 3 := fun h ↦ heq3 (by rw [hk, h])
            have hlt3 : (k : ℝ) < 3 := lt_of_le_of_ne hle3 hne3
            exact_mod_cast hlt3
          have hk2 : (k : ℝ) ≤ 2 := by exact_mod_cast (show k ≤ 2 by omega)
          linarith
      have hcore := nonTrivialMerge_core (x_uv := 3 / 8) (β_uv := 1 / 8)
        (αu := 2 / 8) (αv := 2 / 8) hL (MergeBaseSpec.refl hinv2) hu_act hv_act hu_ni2 hv_ni2
        hS2_sub hS2_leaf hleaf2_u hleaf2_v hrv_mem hrv_reach
        (by norm_num) (by simpa using isEighthGrid_nat_div 3)
        (by linarith) (by linarith)
        (by simpa using isEighthGrid_nat_div 2) (by simpa using isEighthGrid_nat_div 2)
        (by linarith) (by linarith)
        (by rw [ite_eq_left hboth.1]) (by rw [ite_eq_left hboth.2])
        (fun _ ↦ ⟨rfl, rfl⟩)
        (fun hA ↦ by rw [hboth.1] at hA; simp at hA)
        (fun hA ↦ by rw [hboth.2] at hA; simp at hA)
        (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
        (Or.inr ⟨rfl, rfl, rfl, rfl, hboth.1, hboth.2⟩)
        (fun _ ↦ hunsafe_leaf u hinc_u3)
        (fun _ ↦ hunsafe_leaf v hinc_v3)
        (by linarith) (by norm_num)
        (fun e heL hniL x y heq hxS hyS ↦ by
          have hge : ∀ w, st₂.α w ≤ Function.update (Function.update st₂.α u (2 / 8)) v (2 / 8) w :=
            fun w ↦ by
              by_cases hwv : w = v
              · rw [hwv, Function.update_self]; linarith
              · rw [Function.update_of_ne hwv]
                by_cases hwu : w = u
                · rw [hwu, Function.update_self]; linarith
                · rw [Function.update_of_ne hwu]
          linarith [hinv2.dual_feas e heL hniL x y heq hxS hyS, hge x, hge y])
      dsimp only at hcore
      have hst_eq :
          ({ st₂ with
            edges := st.edges ++ [s(u, v)]
            x := Function.update st₂.x s(u, v) (3 / 8)
            α := Function.update (Function.update st₂.α u (2 / 8)) v (2 / 8)
            β := Function.update st₂.β s(u, v) (1 / 8)
            vtype := Function.update (Function.update st₂.vtype u .typeB) v .typeB
            isGrowing := Function.update st₂.isGrowing s(u, v) false
            nonTrivReps := st₂.nonTrivReps.erase r_v } : ForestMCMState V) =
          { st₂ with
            edges := L ++ [s(u, v)]
            x := Function.update st₂.x s(u, v) (3 / 8)
            α := Function.update (Function.update st₂.α u (2 / 8)) v (2 / 8)
            β := Function.update st₂.β s(u, v) (1 / 8)
            vtype := Function.update (Function.update st₂.vtype u .typeB) v .typeB
            isGrowing := Function.update st₂.isGrowing s(u, v) false
            nonTrivReps := st₂.nonTrivReps.erase r_v } := by
        congr 1; rw [hinv.edges_eq]
      rw [hst_eq]
      refine ⟨hcore.1, fun e heL ↦ (hcore.2 e heL).trans (hx2_le e), ?_⟩
      dsimp only
      rw [Function.update_self, hinc_L_update, hinc_L_update]
      nlinarith
    · rw [ite_eq_right hboth]
      by_cases hul : st₂.vtype u = .leaf
      · -- Branch 3: `u` is leaf, `v` is Type B with `α(v) = 2/8`
        rw [ite_eq_left hul]
        have hvl_ne : st₂.vtype v ≠ .leaf := fun h ↦ hboth ⟨hul, h⟩
        have hαu0 : st₂.α u = 0 := (hinv2.leaf_props u hul).1
        have hvB : st₂.vtype v = .typeB := by
          cases h : st₂.vtype v with
          | inactive => exact absurd h hv_nina2
          | isolated => exact absurd h hv_ni2
          | leaf => exact absurd h hvl_ne
          | typeA => exfalso; linarith [(hinv2.typeA_inv v h).1]
          | typeB => rfl
        have hαv28 : st₂.α v = 2 / 8 :=
          isEighthGrid_eq_two_eighths (hinv2.α_grid v) (hinv2.typeB_inv v hvB).1 (by linarith)
        set st₃ := st₂.makeSafeIfUnsafe v
        have hms : MakeSafeSpec S₂ v L st₂ st₃ := makeSafeIfUnsafe_spec hinv2 hvB
        have hbase : MergeBaseSpec S₂ L st₂ st₃ := hms.toMergeBase hinv2
        have hαu3 : st₃.α u = 0 := by rw [hms.α_eq, hαu0]
        have hαv3 : st₃.α v = 2 / 8 := by rw [hms.α_eq, hαv28]
        have hinc_u3 : incidentSum L st₃.x u ≤ 3 / 8 := by
          have hle : incidentSum L st₃.x u ≤ incidentSum L st₂.x u := by
            rw [incidentSum_eq_sum, incidentSum_eq_sum]
            exact Finset.sum_le_sum fun e _ ↦ hms.x_le e
          linarith [(hleaf2_u hul).2]
        have hinc_v5 : incidentSum L st₃.x v ≤ 5 / 8 := by linarith [hms.safe_u]
        have hcore := nonTrivialMerge_core (x_uv := 1 / 8) (β_uv := 0)
          (αu := 2 / 8) (αv := 3 / 8) hL hbase hu_act hv_act hu_ni2 hv_ni2
          hS2_sub hS2_leaf (fun _ ↦ ⟨(hleaf2_u hul).1, hinc_u3⟩)
          (fun h ↦ absurd h hvl_ne) hrv_mem hrv_reach
          (by norm_num) (by simpa using isEighthGrid_nat_div 1)
          (by linarith) (by linarith)
          (by simpa using isEighthGrid_nat_div 2) (by simpa using isEighthGrid_nat_div 3)
          (by linarith) (by linarith)
          (by rw [ite_eq_left hul]) (by rw [ite_eq_right hvl_ne, hvB])
          (fun _ ↦ ⟨rfl, rfl⟩)
          (fun hA ↦ by rw [hul] at hA; simp at hA)
          (fun hA ↦ by rw [hvB] at hA; simp at hA)
          (fun _ ↦ le_rfl) (fun _ ↦ by norm_num)
          (Or.inl rfl)
          (fun _ ↦ Or.inl (by linarith))
          (fun _ ↦ Or.inl (by linarith))
          (by linarith) (by norm_num)
          (fun e heL hniL x y heq hxS hyS ↦ by
            have hcred := hms.dual_feas_credit e heL hniL x y heq hxS hyS
            have hge : ∀ w, st₃.α w ≤
                Function.update (Function.update st₃.α u (2 / 8)) v (3 / 8) w := fun w ↦ by
              by_cases hwv : w = v
              · rw [hwv, Function.update_self]; linarith
              · rw [Function.update_of_ne hwv]
                by_cases hwu : w = u
                · rw [hwu, Function.update_self]; linarith
                · rw [Function.update_of_ne hwu]
            by_cases huns : v ∈ e ∧ st₂.IsUnsafe v
            · rw [ite_eq_left huns] at hcred
              have hxy : x = v ∨ y = v := by
                rw [heq, Sym2.mem_iff] at huns
                exact huns.1.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr h.symm)
              rcases hxy with rfl | rfl
              · rw [Function.update_self]; linarith [hge y]
              · rw [Function.update_self]; linarith [hge x]
            · rw [ite_eq_right huns] at hcred; linarith [hge x, hge y])
        have hβ_upd : Function.update st₃.β s(u, v) 0 = st₃.β := by
          ext e; by_cases h : e = s(u, v)
          · rw [h, Function.update_self, hms.β_zero_notMem s(u, v) he_notL]
          · rw [Function.update_of_ne h]
        have hvt_upd : Function.update (Function.update st₃.vtype u .typeB) v .typeB =
            Function.update st₃.vtype u .typeB := by
          ext w; by_cases hwv : w = v
          · subst hwv; rw [Function.update_self, Function.update_of_ne huv.symm, hms.vtype_eq, hvB]
          · rw [Function.update_of_ne hwv]
        have hrep_upd : st₃.nonTrivReps.erase r_v = st₂.nonTrivReps.erase r_v := by
          rw [hms.reps_eq]
        dsimp only at hcore
        rw [hβ_upd, hvt_upd, hrep_upd] at hcore
        have hst_eq :
            ({ st₃ with
              edges := st.edges ++ [s(u, v)]
              x := Function.update st₃.x s(u, v) (1 / 8)
              α := Function.update (Function.update st₃.α u (2 / 8)) v (3 / 8)
              vtype := Function.update st₃.vtype u .typeB
              isGrowing := Function.update st₃.isGrowing s(u, v) false
              nonTrivReps := st₂.nonTrivReps.erase r_v } : ForestMCMState V) =
            { st₃ with
              edges := L ++ [s(u, v)]
              x := Function.update st₃.x s(u, v) (1 / 8)
              α := Function.update (Function.update st₃.α u (2 / 8)) v (3 / 8)
              vtype := Function.update st₃.vtype u .typeB
              isGrowing := Function.update st₃.isGrowing s(u, v) false
              nonTrivReps := st₂.nonTrivReps.erase r_v } := by
          congr 1; rw [hinv.edges_eq]
        rw [hst_eq]
        refine ⟨hcore.1, fun e heL ↦ (hcore.2 e heL).trans ((hms.x_le e).trans (hx2_le e)), ?_⟩
        dsimp only
        rw [Function.update_self, hinc_L_update, hinc_L_update]
        nlinarith
      · -- Branch 4: Symmetric case (`v` is leaf, `u` is Type B with `α(u) = 2/8`)
        rw [ite_eq_right hul]
        have huB : st₂.vtype u = .typeB := by
          cases h : st₂.vtype u with
          | inactive => exact absurd h hu_nina2
          | isolated => exact absurd h hu_ni2
          | leaf => exact absurd h hul
          | typeA =>
            exfalso
            have : 0 ≤ st₂.α v := isEighthGrid_nonneg (hinv2.α_grid v)
            linarith [(hinv2.typeA_inv u h).1]
          | typeB => rfl
        have hvl : st₂.vtype v = .leaf := by
          cases h : st₂.vtype v with
          | inactive => exact absurd h hv_nina2
          | isolated => exact absurd h hv_ni2
          | leaf => rfl
          | typeA => exfalso; linarith [(hinv2.typeB_inv u huB).1, (hinv2.typeA_inv v h).1]
          | typeB => exfalso; linarith [(hinv2.typeB_inv u huB).1, (hinv2.typeB_inv v h).1]
        have hαv0 : st₂.α v = 0 := (hinv2.leaf_props v hvl).1
        have hαu28 : st₂.α u = 2 / 8 :=
          isEighthGrid_eq_two_eighths (hinv2.α_grid u) (hinv2.typeB_inv u huB).1 (by linarith)
        set st₃ := st₂.makeSafeIfUnsafe u
        have hms : MakeSafeSpec S₂ u L st₂ st₃ := makeSafeIfUnsafe_spec hinv2 huB
        have hbase : MergeBaseSpec S₂ L st₂ st₃ := hms.toMergeBase hinv2
        have hαv3 : st₃.α v = 0 := by rw [hms.α_eq, hαv0]
        have hαu3 : st₃.α u = 2 / 8 := by rw [hms.α_eq, hαu28]
        have hinc_v3 : incidentSum L st₃.x v ≤ 3 / 8 := by
          have hle : incidentSum L st₃.x v ≤ incidentSum L st₂.x v := by
            rw [incidentSum_eq_sum, incidentSum_eq_sum]
            exact Finset.sum_le_sum fun e _ ↦ hms.x_le e
          linarith [(hleaf2_v hvl).2]
        have hinc_u5 : incidentSum L st₃.x u ≤ 5 / 8 := by linarith [hms.safe_u]
        have hcore := nonTrivialMerge_core (x_uv := 1 / 8) (β_uv := 0)
          (αu := 3 / 8) (αv := 2 / 8) hL hbase hu_act hv_act hu_ni2 hv_ni2
          hS2_sub hS2_leaf (fun h ↦ absurd h hul) (fun _ ↦ ⟨(hleaf2_v hvl).1, hinc_v3⟩)
          hrv_mem hrv_reach
          (by norm_num) (by simpa using isEighthGrid_nat_div 1)
          (by linarith) (by linarith)
          (by simpa using isEighthGrid_nat_div 3) (by simpa using isEighthGrid_nat_div 2)
          (by linarith) (by linarith)
          (by rw [ite_eq_right hul, huB]) (by rw [ite_eq_left hvl])
          (fun _ ↦ ⟨rfl, rfl⟩)
          (fun hA ↦ by rw [huB] at hA; simp at hA)
          (fun hA ↦ by rw [hvl] at hA; simp at hA)
          (fun _ ↦ by norm_num) (fun _ ↦ le_rfl)
          (Or.inl rfl)
          (fun _ ↦ Or.inl (by linarith))
          (fun _ ↦ Or.inl (by linarith))
          (by linarith) (by norm_num)
          (fun e heL hniL x y heq hxS hyS ↦ by
            have hcred := hms.dual_feas_credit e heL hniL x y heq hxS hyS
            have hge : ∀ w, st₃.α w ≤
                Function.update (Function.update st₃.α u (3 / 8)) v (2 / 8) w := fun w ↦ by
              by_cases hwv : w = v
              · rw [hwv, Function.update_self]; linarith
              · rw [Function.update_of_ne hwv]
                by_cases hwu : w = u
                · rw [hwu, Function.update_self]; linarith
                · rw [Function.update_of_ne hwu]
            by_cases huns : u ∈ e ∧ st₂.IsUnsafe u
            · rw [ite_eq_left huns] at hcred
              have hxy : x = u ∨ y = u := by
                rw [heq, Sym2.mem_iff] at huns
                exact huns.1.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr h.symm)
              rcases hxy with rfl | rfl
              · rw [Function.update_of_ne huv, Function.update_self]; linarith [hge y]
              · rw [Function.update_of_ne huv, Function.update_self]; linarith [hge x]
            · rw [ite_eq_right huns] at hcred; linarith [hge x, hge y])
        have hβ_upd : Function.update st₃.β s(u, v) 0 = st₃.β := by
          ext e; by_cases h : e = s(u, v)
          · rw [h, Function.update_self, hms.β_zero_notMem s(u, v) he_notL]
          · rw [Function.update_of_ne h]
        have hvt_upd : Function.update (Function.update st₃.vtype u .typeB) v .typeB =
            Function.update st₃.vtype v .typeB := by
          ext w; by_cases hwv : w = v
          · subst hwv; rw [Function.update_self, Function.update_self]
          · rw [Function.update_of_ne hwv, Function.update_of_ne hwv]
            by_cases hwu : w = u
            · subst hwu; rw [Function.update_self, hms.vtype_eq, huB]
            · rw [Function.update_of_ne hwu]
        have hα_swap : Function.update (Function.update st₃.α u (3 / 8)) v (2 / 8) =
            Function.update (Function.update st₃.α v (2 / 8)) u (3 / 8) :=
          Function.update_comm huv (3 / 8) (2 / 8) st₃.α
        have hrep_upd : st₃.nonTrivReps.erase r_v = st₂.nonTrivReps.erase r_v := by
          rw [hms.reps_eq]
        dsimp only at hcore
        rw [hβ_upd, hvt_upd, hα_swap, hrep_upd] at hcore
        have hst_eq :
            ({ st₃ with
              edges := st.edges ++ [s(u, v)]
              x := Function.update st₃.x s(u, v) (1 / 8)
              α := Function.update (Function.update st₃.α v (2 / 8)) u (3 / 8)
              vtype := Function.update st₃.vtype v .typeB
              isGrowing := Function.update st₃.isGrowing s(u, v) false
              nonTrivReps := st₂.nonTrivReps.erase r_v } : ForestMCMState V) =
            { st₃ with
              edges := L ++ [s(u, v)]
              x := Function.update st₃.x s(u, v) (1 / 8)
              α := Function.update (Function.update st₃.α v (2 / 8)) u (3 / 8)
              vtype := Function.update st₃.vtype v .typeB
              isGrowing := Function.update st₃.isGrowing s(u, v) false
              nonTrivReps := st₂.nonTrivReps.erase r_v } := by
          congr 1; rw [hinv.edges_eq]
        rw [hst_eq]
        refine ⟨hcore.1, fun e heL ↦ (hcore.2 e heL).trans ((hms.x_le e).trans (hx2_le e)), ?_⟩
        dsimp only
        rw [Function.update_self, hinc_L_update, hinc_L_update]
        nlinarith

end ForestMCMMerge

end Papers.arxiv_2410_21727

end

