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

public import Papers.arxiv_2410_21727.ForestMCMHelpers

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Online MCM on Forests: 2-Edge Tree Creation

Preservation of `stepGrowFromIsolated` (Algorithm 2 Case 2) of Jiang–Zhang (`arXiv:2410.21727`).

## Main results

* `Papers.arxiv_2410_21727.stepGrowFromIsolated_preserves`: Algorithm 2 Case 2 preservation.
-/

open scoped BigOperators

public section

namespace Papers.arxiv_2410_21727

section ForestMCMGrowA

variable {V : Type*}

/-! ### Preservation of `stepGrowFromIsolated` (Algorithm 2 Case 2) -/

theorem stepGrowFromIsolated_preserves [DecidableEq V] {L : List (Sym2 V)} {u v : V}
    (hL : IsForestArrival (L ++ [s(u, v)])) {st : ForestMCMState V} (hinv : ForestMCMInv L st)
    {a : V} (hau : a ≠ u) (hiso : IsIsolatedEdge L s(a, u)) (hv : v ∉ activeVerts L) :
    ForestMCMInv (L ++ [s(u, v)]) (st.stepGrowFromIsolated u v a) ∧
    ∀ e ∈ L, (st.stepGrowFromIsolated u v a).x e ≤ st.x e := by
  classical
  have huv : u ≠ v := hL.not_reachable_of_append_singleton.1
  have he_notL : s(u, v) ∉ L := hL.not_reachable_of_append_singleton.2.1
  have hav : a ≠ v := fun h ↦ hv (h ▸ mem_activeVerts_iff.mpr ⟨s(a, u), hiso.mem, by simp⟩)
  have he_ne_au : s(u, v) ≠ s(a, u) := fun h ↦ he_notL (h ▸ hiso.mem)
  have hvt_a : st.vtype a = .isolated := (hinv.vtype_isolated a).mpr ⟨s(a, u), by simp, hiso⟩
  have hvt_u : st.vtype u = .isolated := (hinv.vtype_isolated u).mpr ⟨s(a, u), by simp, hiso⟩
  have hvt_v : st.vtype v = .inactive := (hinv.vtype_inactive v).mpr hv
  have hact_new : ∀ w, w ∈ activeVerts (L ++ [s(u, v)]) ↔ w ∈ activeVerts L ∨ w = v := by
    intro w; simp only [mem_activeVerts_iff]
    constructor
    · rintro ⟨e, he, hwe⟩
      rcases List.mem_append.mp he with heL | heS
      · exact Or.inl ⟨e, heL, hwe⟩
      · rw [List.mem_singleton.mp heS, Sym2.mem_iff] at hwe
        rcases hwe with rfl | rfl
        · exact Or.inl ⟨s(a, w), hiso.mem, by simp⟩
        · exact Or.inr rfl
    · rintro (⟨e, heL, hwe⟩ | rfl)
      · exact ⟨e, List.mem_append_left _ heL, hwe⟩
      · exact ⟨s(u, w), by simp, by simp⟩
  have hpar_v : st.parent v = none := by
    cases h : st.parent v with
    | none => rfl
    | some p => exact absurd hvt_v (hinv.parent_spec v p h).2.2.2.2.1
  have hroot_v : st.isRoot v = false := by
    cases h : st.isRoot v with
    | false => rfl
    | true => have := (hinv.root_props v h).1; rw [hvt_v] at this; simp at this
  have htoF : (L ++ [s(u, v)]).toFinset = insert s(u, v) L.toFinset := by
    ext e; simp [or_comm]
  have hinc_new : ∀ w,
      incidentSum (L ++ [s(u, v)])
        (Function.update (Function.update st.x s(a, u) (4 / 8)) s(u, v) (4 / 8)) w =
      if w = u then 1 else if w = a ∨ w = v then 4 / 8 else incidentSum L st.x w := by
    intro w
    set x' := Function.update (Function.update st.x s(a, u) (4 / 8)) s(u, v) (4 / 8)
    rw [incidentSum_eq_sum, htoF, Finset.filter_insert]
    by_cases hwu : w = u
    · subst hwu
      have hfilt : L.toFinset.filter (w ∈ ·) = {s(a, w)} := by
        ext e; simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_singleton]
        constructor
        · rintro ⟨heL, hwe⟩
          by_contra hne
          exact hiso.disjoint_other e heL hne w (by simp) hwe
        · rintro rfl; exact ⟨hiso.mem, by simp⟩
      simp only [Sym2.mem_iff, true_or, ↓reduceIte, hfilt]
      rw [Finset.sum_insert (by simp [he_ne_au]), Finset.sum_singleton]
      dsimp only [x']
      rw [Function.update_self, Function.update_of_ne he_ne_au.symm, Function.update_self]
      norm_num
    · rw [ite_eq_right hwu]
      by_cases hwv : w = v
      · subst hwv
        have hfilt : L.toFinset.filter (w ∈ ·) = ∅ := by
          ext e; simp only [Finset.mem_filter, List.mem_toFinset, Finset.notMem_empty, iff_false]
          rintro ⟨heL, hwe⟩; exact hv (mem_activeVerts_iff.mpr ⟨e, heL, hwe⟩)
        simp only [Sym2.mem_iff, or_true, ↓reduceIte, hfilt,
          Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
        dsimp only [x']; rw [Function.update_self]
      · have hnot_uv : w ∉ s(u, v) := by simp [Sym2.mem_iff, hwu, hwv]
        rw [ite_eq_right hnot_uv]
        by_cases hwa : w = a
        · subst hwa
          have hfilt : L.toFinset.filter (w ∈ ·) = {s(w, u)} := by
            ext e; simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_singleton]
            constructor
            · rintro ⟨heL, hwe⟩
              by_contra hne
              exact hiso.disjoint_other e heL hne w (by simp) hwe
            · rintro rfl; exact ⟨hiso.mem, by simp⟩
          simp only [true_or, ↓reduceIte, hfilt, Finset.sum_singleton]
          dsimp only [x']
          rw [Function.update_of_ne he_ne_au.symm, Function.update_self]
        · have hnot_av : ¬ (w = a ∨ w = v) := by push Not; exact ⟨hwa, hwv⟩
          rw [ite_eq_right hnot_av, incidentSum_eq_sum]
          refine Finset.sum_congr rfl fun e he ↦ ?_
          have hwe := (Finset.mem_filter.mp he).2
          have hne1 : e ≠ s(u, v) := fun h ↦ by
            rw [h, Sym2.mem_iff] at hwe; exact hwe.elim hwu hwv
          have hne2 : e ≠ s(a, u) := fun h ↦ by
            rw [h, Sym2.mem_iff] at hwe; exact hwe.elim hwa hwu
          dsimp only [x']; rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
  have hcs_u : (st.stepGrowFromIsolated u v a).childSum u = 1 := by
    rw [ForestMCMState.childSum_eq, ForestMCMState.stepGrowFromIsolated_eq, hinv.edges_eq]
    dsimp only
    have hfilt : (activeVertsFinset (L ++ [s(u, v)])).filter
        (fun c ↦ Function.update (Function.update st.parent a (some u)) v (some u) c = some u) =
        {a, v} := by
      ext c; simp only [Finset.mem_filter, mem_activeVertsFinset_iff, hact_new,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hc, hcp⟩
        by_cases hcv : c = v
        · exact Or.inr hcv
        · rw [Function.update_of_ne hcv] at hcp
          by_cases hca : c = a
          · exact Or.inl hca
          · rw [Function.update_of_ne hca] at hcp
            exfalso
            have hps := hinv.parent_spec c u hcp
            rcases hps.2.2.2.1 with h4 | h4 <;> rw [hvt_u] at h4 <;> simp at h4
      · rintro (rfl | rfl)
        · exact ⟨Or.inl (mem_activeVerts_iff.mpr ⟨s(c, u), hiso.mem, by simp⟩),
            by rw [Function.update_of_ne hav, Function.update_self]⟩
        · exact ⟨Or.inr rfl, by rw [Function.update_self]⟩
    rw [hfilt, Finset.sum_pair hav]
    have hswap : s(u, a) = s(a, u) := Sym2.eq_swap
    rw [hswap, Function.update_of_ne he_ne_au.symm, Function.update_self, Function.update_self]
    norm_num
  have hcs_other : ∀ w, w ≠ u → w ≠ a → w ≠ v →
      (st.stepGrowFromIsolated u v a).childSum w = st.childSum w := by
    intro w hwu hwa hwv
    rw [ForestMCMState.childSum_eq, ForestMCMState.childSum_eq,
      ForestMCMState.stepGrowFromIsolated_eq, hinv.edges_eq]
    dsimp only
    refine Finset.sum_congr ?_ fun c _ ↦ ?_
    · ext c
      change c ∈ (activeVertsFinset (L ++ [s(u, v)])).filter
          (fun c ↦ Function.update (Function.update st.parent a (some u)) v (some u) c = some w) ↔
        c ∈ (activeVertsFinset L).filter (fun c ↦ st.parent c = some w)
      simp only [Finset.mem_filter, mem_activeVertsFinset_iff, hact_new]
      constructor
      · rintro ⟨hc, hcp⟩
        by_cases hcv : c = v
        · subst hcv; rw [Function.update_self] at hcp
          injection hcp with h; exact absurd h.symm hwu
        · rw [Function.update_of_ne hcv] at hcp
          by_cases hca : c = a
          · subst hca; rw [Function.update_self] at hcp
            injection hcp with h; exact absurd h.symm hwu
          · rw [Function.update_of_ne hca] at hcp
            exact ⟨hc.resolve_right hcv, hcp⟩
      · rintro ⟨hcL, hcp⟩
        have hcv : c ≠ v := fun h ↦ hv (h ▸ hcL)
        have hca : c ≠ a := fun h ↦ by
          subst h; rw [(hinv.iso_vert_props c hvt_a).2.1] at hcp; simp at hcp
        exact ⟨Or.inl hcL, by rw [Function.update_of_ne hcv, Function.update_of_ne hca]; exact hcp⟩
    · have hne1 : s(w, c) ≠ s(u, v) := fun h ↦ by
        have hw : w ∈ s(u, v) := h ▸ by simp
        rw [Sym2.mem_iff] at hw; exact hw.elim hwu hwv
      have hne2 : s(w, c) ≠ s(a, u) := fun h ↦ by
        have hw : w ∈ s(a, u) := h ▸ by simp
        rw [Sym2.mem_iff] at hw; exact hw.elim hwa hwu
      rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
  have hreach_old : ∀ x y, x ≠ u → x ≠ a → x ≠ v →
      ((graphOfEdges (L ++ [s(u, v)])).Reachable x y ↔ (graphOfEdges L).Reachable x y) := by
    intro x y hxu hxa hxv
    constructor
    · intro hr; obtain ⟨p⟩ := hr
      have hwalk : ∀ {p0 q0 : V} (w : (graphOfEdges (L ++ [s(u, v)])).Walk p0 q0),
          p0 ≠ u → p0 ≠ a → p0 ≠ v → (graphOfEdges L).Reachable p0 q0 := by
        intro p0 q0 w
        induction w with
        | nil => intro _ _ _; exact SimpleGraph.Reachable.refl _
        | @cons p0 z q0 hadj rest ih =>
          intro hpu hpa hpv
          rw [graphOfEdges_adj] at hadj
          have hne1 : s(p0, z) ≠ s(u, v) := fun h ↦ by
            have hp : p0 ∈ s(u, v) := h ▸ by simp
            rw [Sym2.mem_iff] at hp; exact hp.elim hpu hpv
          have hpzL : s(p0, z) ∈ L :=
            (List.mem_append.mp hadj.2).resolve_right (by simpa using hne1)
          have hne2 : s(p0, z) ≠ s(a, u) := fun h ↦ by
            have hp : p0 ∈ s(a, u) := h ▸ by simp
            rw [Sym2.mem_iff] at hp; exact hp.elim hpa hpu
          have hzu : z ≠ u := fun h ↦
            hiso.disjoint_other s(p0, z) hpzL hne2 u (by simp) (by rw [h]; simp)
          have hza : z ≠ a := fun h ↦
            hiso.disjoint_other s(p0, z) hpzL hne2 a (by simp) (by rw [h]; simp)
          have hzv : z ≠ v := fun h ↦ hv (mem_activeVerts_iff.mpr ⟨s(p0, z), hpzL, by rw [h]; simp⟩)
          exact (graphOfEdges_adj.mpr ⟨hadj.1, hpzL⟩).reachable.trans (ih hzu hza hzv)
      exact hwalk p hxu hxa hxv
    · exact SimpleGraph.Reachable.mono (graphOfEdges_mono fun e he ↦ List.mem_append_left _ he)
  refine ⟨?_, fun e he ↦ ?_⟩
  · rw [ForestMCMState.stepGrowFromIsolated_eq]
    refine ⟨by simp [hinv.edges_eq], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      <;> dsimp only
    · -- feasible
      refine ⟨fun e ↦ ?_, fun e he ↦ ?_, fun w ↦ ?_⟩
      · by_cases h1 : e = s(u, v)
        · rw [h1, Function.update_self]; norm_num
        · rw [Function.update_of_ne h1]
          by_cases h2 : e = s(a, u)
          · rw [h2, Function.update_self]; norm_num
          · rw [Function.update_of_ne h2]; exact hinv.feasible.nonneg e
      · have h1 : e ≠ s(u, v) := fun h ↦ he (by simp [h])
        have h2 : e ≠ s(a, u) := fun h ↦ he (List.mem_append_left _ (h ▸ hiso.mem))
        rw [Function.update_of_ne h1, Function.update_of_ne h2]
        exact hinv.feasible.zero_of_notMem e fun hm ↦ he (List.mem_append_left _ hm)
      · rw [hinc_new w]; split_ifs
        · exact le_rfl
        · norm_num
        · exact hinv.feasible.incident_le_one w
    · -- x_grid
      intro e
      by_cases h1 : e = s(u, v)
      · rw [h1, Function.update_self]; exact isEighthGrid_nat_div 4
      · rw [Function.update_of_ne h1]
        by_cases h2 : e = s(a, u)
        · rw [h2, Function.update_self]; exact isEighthGrid_nat_div 4
        · rw [Function.update_of_ne h2]; exact hinv.x_grid e
    · -- α_grid
      intro w
      by_cases hwu : w = u
      · rw [hwu, Function.update_self]; exact isEighthGrid_nat_div 6
      · rw [Function.update_of_ne hwu]; exact hinv.α_grid w
    · -- α_zero_inactive
      intro w hw
      have hwu : w ≠ u := fun h ↦ hw ((hact_new w).mpr (Or.inl
        (h ▸ mem_activeVerts_iff.mpr ⟨s(a, u), hiso.mem, by simp⟩)))
      rw [Function.update_of_ne hwu]
      exact hinv.α_zero_inactive w fun hm ↦ hw ((hact_new w).mpr (Or.inl hm))
    · -- β_zero_notMem
      intro e he; exact hinv.β_zero_notMem e fun hm ↦ he (List.mem_append_left _ hm)
    · -- vtype_inactive
      intro w
      by_cases hwv : w = v
      · subst hwv; simp [hact_new]
      · rw [Function.update_of_ne hwv]
        by_cases hwa : w = a
        · subst hwa; simp only [Function.update_self, reduceCtorEq, false_iff, not_not]
          exact (hact_new w).mpr (Or.inl (mem_activeVerts_iff.mpr ⟨s(w, u), hiso.mem, by simp⟩))
        · rw [Function.update_of_ne hwa]
          by_cases hwu : w = u
          · subst hwu; simp only [Function.update_self, reduceCtorEq, false_iff, not_not]
            exact (hact_new w).mpr (Or.inl (mem_activeVerts_iff.mpr ⟨s(a, w), hiso.mem, by simp⟩))
          · rw [Function.update_of_ne hwu, hinv.vtype_inactive w, hact_new w]; simp [hwv]
    · -- vtype_isolated
      intro w
      by_cases hwv : w = v
      · subst hwv; simp only [Function.update_self, reduceCtorEq, false_iff]
        rintro ⟨e, hwe, hi⟩
        obtain ⟨hiL, _⟩ := (isIsolatedEdge_append_grow_from_iso hv hiso e).mp hi
        exact hv (mem_activeVerts_iff.mpr ⟨e, hiL.mem, hwe⟩)
      · rw [Function.update_of_ne hwv]
        by_cases hwa : w = a
        · subst hwa; simp only [Function.update_self, reduceCtorEq, false_iff]
          rintro ⟨e, hwe, hi⟩
          obtain ⟨hiL, hne⟩ := (isIsolatedEdge_append_grow_from_iso hv hiso e).mp hi
          exact hiso.disjoint_other e hiL.mem hne w (by simp) hwe
        · rw [Function.update_of_ne hwa]
          by_cases hwu : w = u
          · subst hwu; simp only [Function.update_self, reduceCtorEq, false_iff]
            rintro ⟨e, hwe, hi⟩
            obtain ⟨hiL, hne⟩ := (isIsolatedEdge_append_grow_from_iso hv hiso e).mp hi
            exact hiso.disjoint_other e hiL.mem hne w (by simp) hwe
          · rw [Function.update_of_ne hwu, hinv.vtype_isolated w]
            constructor
            · rintro ⟨e, hwe, hiL⟩
              have hne : e ≠ s(a, u) := fun h ↦ by
                rw [h, Sym2.mem_iff] at hwe; exact hwe.elim hwa hwu
              exact ⟨e, hwe, (isIsolatedEdge_append_grow_from_iso hv hiso e).mpr ⟨hiL, hne⟩⟩
            · rintro ⟨e, hwe, hi⟩
              exact ⟨e, hwe, ((isIsolatedEdge_append_grow_from_iso hv hiso e).mp hi).1⟩
    · -- iso_edge_x
      intro e hi
      obtain ⟨hiL, hne_au⟩ := (isIsolatedEdge_append_grow_from_iso hv hiso e).mp hi
      have hne_uv : e ≠ s(u, v) := fun h ↦ he_notL (h ▸ hiL.mem)
      rw [Function.update_of_ne hne_uv, Function.update_of_ne hne_au,
        Function.update_of_ne hne_uv, Function.update_of_ne hne_au]
      exact hinv.iso_edge_x e hiL
    · -- iso_vert_props
      intro w hw
      have hwv : w ≠ v := fun h ↦ by subst h; simp at hw
      have hwa : w ≠ a := fun h ↦ by
        subst h; rw [Function.update_of_ne hav, Function.update_self] at hw; simp at hw
      have hwu : w ≠ u := fun h ↦ by
        subst h
        rw [Function.update_of_ne huv, Function.update_of_ne hau.symm, Function.update_self] at hw
        simp at hw
      rw [Function.update_of_ne hwv, Function.update_of_ne hwa, Function.update_of_ne hwu] at hw
      rw [Function.update_of_ne hwu, Function.update_of_ne hwv, Function.update_of_ne hwa,
        Function.update_of_ne hwu]
      exact hinv.iso_vert_props w hw
    · -- leaf_props
      intro w hw
      by_cases hwv : w = v
      · subst hwv
        refine ⟨by rw [Function.update_of_ne huv.symm]; exact hinv.α_zero_inactive w hv,
          by rw [Function.update_of_ne huv.symm]; exact hroot_v,
          u, by rw [Function.update_self], by simp, by rw [Function.update_self], fun e he hwe ↦ ?_⟩
        rcases List.mem_append.mp he with heL | heS
        · exact absurd (mem_activeVerts_iff.mpr ⟨e, heL, hwe⟩) hv
        · exact List.mem_singleton.mp heS
      · rw [Function.update_of_ne hwv] at hw
        by_cases hwa : w = a
        · subst hwa
          have hswap : s(u, w) = s(w, u) := Sym2.eq_swap
          refine ⟨by rw [Function.update_of_ne hau]; exact (hinv.iso_vert_props w hvt_a).1,
            by rw [Function.update_of_ne hau]; exact (hinv.iso_vert_props w hvt_a).2.2,
            u, by rw [Function.update_of_ne hwv, Function.update_self],
            List.mem_append_left _ (hswap ▸ hiso.mem),
            by rw [hswap, Function.update_of_ne he_ne_au.symm, Function.update_self],
            fun e he hwe ↦ ?_⟩
          rcases List.mem_append.mp he with heL | heS
          · rw [hswap]; by_contra hne
            exact hiso.disjoint_other e heL hne w (by simp) hwe
          · rw [List.mem_singleton.mp heS, Sym2.mem_iff] at hwe
            exact absurd hwe (by push Not; exact ⟨hau, hwv⟩)
        · rw [Function.update_of_ne hwa] at hw
          have hwu : w ≠ u := fun h ↦ by subst h; simp at hw
          rw [Function.update_of_ne hwu] at hw
          obtain ⟨h1, h2, p, hp1, hp2, hp3, hp4⟩ := hinv.leaf_props w hw
          have hne1 : s(p, w) ≠ s(u, v) := fun h ↦ he_notL (h ▸ hp2)
          have hne2 : s(p, w) ≠ s(a, u) := fun h ↦ by
            have hw' : w ∈ s(a, u) := h ▸ by simp
            rw [Sym2.mem_iff] at hw'; exact hw'.elim hwa hwu
          refine ⟨by rw [Function.update_of_ne hwu]; exact h1,
            by rw [Function.update_of_ne hwu]; exact h2,
            p, by rw [Function.update_of_ne hwv, Function.update_of_ne hwa]; exact hp1,
            List.mem_append_left _ hp2,
            by rw [Function.update_of_ne hne1, Function.update_of_ne hne2]; exact hp3,
            fun e he hwe ↦ ?_⟩
          rcases List.mem_append.mp he with heL | heS
          · exact hp4 e heL hwe
          · rw [List.mem_singleton.mp heS, Sym2.mem_iff] at hwe
            exact absurd hwe (by push Not; exact ⟨hwu, hwv⟩)
    · -- root_props
      intro r hr
      by_cases hru : r = u
      · subst hru
        refine ⟨?_, ?_⟩
        · rw [Function.update_of_ne huv, Function.update_of_ne hau.symm, Function.update_self]
        · rw [Function.update_of_ne huv, Function.update_of_ne hau.symm]
          exact (hinv.iso_vert_props r hvt_u).2.1
      · rw [Function.update_of_ne hru] at hr
        obtain ⟨h1, h2⟩ := hinv.root_props r hr
        have hrv : r ≠ v := fun h ↦ by subst h; rw [hvt_v] at h1; simp at h1
        have hra : r ≠ a := fun h ↦ by subst h; rw [hvt_a] at h1; simp at h1
        rw [Function.update_of_ne hrv, Function.update_of_ne hra, Function.update_of_ne hru,
          Function.update_of_ne hrv, Function.update_of_ne hra]
        exact ⟨h1, h2⟩
    · -- parent_spec
      intro c p hcp
      by_cases hcv : c = v
      · subst hcv; rw [Function.update_self] at hcp; injection hcp with h; subst h
        refine ⟨huv.symm, by simp, by rw [Function.update_self],
          Or.inl (by rw [Function.update_of_ne huv, Function.update_of_ne hau.symm,
            Function.update_self]),
          by rw [Function.update_self]; simp, by rw [Function.update_self]; simp⟩
      · rw [Function.update_of_ne hcv] at hcp
        by_cases hca : c = a
        · subst hca; rw [Function.update_self] at hcp; injection hcp with h; subst h
          have hswap : s(u, c) = s(c, u) := Sym2.eq_swap
          refine ⟨hau, List.mem_append_left _ (hswap ▸ hiso.mem),
            by rw [hswap, Function.update_of_ne he_ne_au.symm, Function.update_self],
            Or.inl (by rw [Function.update_of_ne huv, Function.update_of_ne hau.symm,
              Function.update_self]),
            by rw [Function.update_of_ne hcv, Function.update_self]; simp,
            by rw [Function.update_of_ne hcv, Function.update_self]; simp⟩
        · rw [Function.update_of_ne hca] at hcp
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hinv.parent_spec c p hcp
          have hcu : c ≠ u := fun h ↦ by subst h; exact h6 hvt_u
          have hpv : p ≠ v := fun h ↦ by
            subst h; rcases h4 with h4 | h4 <;> rw [hvt_v] at h4 <;> simp at h4
          have hpa : p ≠ a := fun h ↦ by
            subst h; rcases h4 with h4 | h4 <;> rw [hvt_a] at h4 <;> simp at h4
          have hpu : p ≠ u := fun h ↦ by
            subst h; rcases h4 with h4 | h4 <;> rw [hvt_u] at h4 <;> simp at h4
          have hne1 : s(p, c) ≠ s(u, v) := fun h ↦ he_notL (h ▸ h2)
          have hne2 : s(p, c) ≠ s(a, u) := fun h ↦ by
            have hc : c ∈ s(a, u) := h ▸ by simp
            rw [Sym2.mem_iff] at hc; exact hc.elim hca hcu
          rw [Function.update_of_ne hne1, Function.update_of_ne hne2,
            Function.update_of_ne hpv, Function.update_of_ne hpa, Function.update_of_ne hpu,
            Function.update_of_ne hcv, Function.update_of_ne hca, Function.update_of_ne hcu]
          exact ⟨h1, List.mem_append_left _ h2, h3, h4, h5, h6⟩
    · -- parent_asymm
      intro x y hxy hyx
      by_cases hxv : x = v
      · subst hxv; rw [Function.update_self] at hxy; injection hxy with h; subst h
        rw [Function.update_of_ne huv, Function.update_of_ne hau.symm,
          (hinv.iso_vert_props u hvt_u).2.1] at hyx; simp at hyx
      · rw [Function.update_of_ne hxv] at hxy
        by_cases hxa : x = a
        · subst hxa; rw [Function.update_self] at hxy; injection hxy with h; subst h
          rw [Function.update_of_ne huv, Function.update_of_ne hau.symm,
            (hinv.iso_vert_props u hvt_u).2.1] at hyx; simp at hyx
        · rw [Function.update_of_ne hxa] at hxy
          have hyv : y ≠ v := fun h ↦ by
            subst h; rcases (hinv.parent_spec x y hxy).2.2.2.1 with h4 | h4 <;>
              rw [hvt_v] at h4 <;> simp at h4
          have hya : y ≠ a := fun h ↦ by
            subst h; rcases (hinv.parent_spec x y hxy).2.2.2.1 with h4 | h4 <;>
              rw [hvt_a] at h4 <;> simp at h4
          rw [Function.update_of_ne hyv, Function.update_of_ne hya] at hyx
          exact hinv.parent_asymm x y hxy hyx
    · -- growing_edge_oriented
      intro e he hg
      by_cases h1 : e = s(u, v)
      · exact ⟨u, v, h1, by rw [Function.update_self]⟩
      · rw [Function.update_of_ne h1] at hg
        by_cases h2 : e = s(a, u)
        · exact ⟨u, a, h2.trans Sym2.eq_swap,
            by rw [Function.update_of_ne hav, Function.update_self]⟩
        · rw [Function.update_of_ne h2] at hg
          have heL : e ∈ L := (List.mem_append.mp he).resolve_right (by simpa using h1)
          obtain ⟨par, ch, rfl, hpc⟩ := hinv.growing_edge_oriented e heL hg
          have hcv : ch ≠ v := fun h ↦ by
            subst h; exact (hinv.parent_spec ch par hpc).2.2.2.2.1 hvt_v
          have hca : ch ≠ a := fun h ↦ by
            subst h; exact (hinv.parent_spec ch par hpc).2.2.2.2.2 hvt_a
          exact ⟨par, ch, rfl,
            by rw [Function.update_of_ne hcv, Function.update_of_ne hca]; exact hpc⟩
    · -- merging_edge_props
      intro e he hg hni
      have h1 : e ≠ s(u, v) := fun h ↦ by rw [h, Function.update_self] at hg; simp at hg
      rw [Function.update_of_ne h1] at hg
      have h2 : e ≠ s(a, u) := fun h ↦ by rw [h, Function.update_self] at hg; simp at hg
      rw [Function.update_of_ne h2] at hg
      have heL : e ∈ L := (List.mem_append.mp he).resolve_right (by simpa using h1)
      have hniL : ¬ IsIsolatedEdge L e := fun hi ↦
        hni ((isIsolatedEdge_append_grow_from_iso hv hiso e).mpr ⟨hi, h2⟩)
      obtain ⟨x, y, rfl, hx, hy, hpos⟩ := hinv.merging_edge_props e heL hg hniL
      have hxv : x ≠ v := fun h ↦ by
        subst h; rcases hx with hx | hx <;> rw [hvt_v] at hx <;> simp at hx
      have hxa : x ≠ a := fun h ↦ by
        subst h; rcases hx with hx | hx <;> rw [hvt_a] at hx <;> simp at hx
      have hxu : x ≠ u := fun h ↦ by
        subst h; rcases hx with hx | hx <;> rw [hvt_u] at hx <;> simp at hx
      have hyv : y ≠ v := fun h ↦ by
        subst h; rcases hy with hy | hy <;> rw [hvt_v] at hy <;> simp at hy
      have hya : y ≠ a := fun h ↦ by
        subst h; rcases hy with hy | hy <;> rw [hvt_a] at hy <;> simp at hy
      have hyu : y ≠ u := fun h ↦ by
        subst h; rcases hy with hy | hy <;> rw [hvt_u] at hy <;> simp at hy
      refine ⟨x, y, rfl, ?_, ?_, ?_⟩
      · rw [Function.update_of_ne hxv, Function.update_of_ne hxa, Function.update_of_ne hxu]
        exact hx
      · rw [Function.update_of_ne hyv, Function.update_of_ne hya, Function.update_of_ne hyu]
        exact hy
      · rw [Function.update_of_ne h1, Function.update_of_ne h2,
          Function.update_of_ne hxv, Function.update_of_ne hxa, Function.update_of_ne hxu,
          Function.update_of_ne hyv, Function.update_of_ne hya, Function.update_of_ne hyu]
        exact hpos
    · -- nonroot_typeA_has_parent
      intro w hw hnr
      have hwv : w ≠ v := fun h ↦ by subst h; simp at hw
      have hwa : w ≠ a := fun h ↦ by
        subst h; rw [Function.update_of_ne hav, Function.update_self] at hw; simp at hw
      have hwu : w ≠ u := fun h ↦ by subst h; rw [Function.update_self] at hnr; simp at hnr
      rw [Function.update_of_ne hwv, Function.update_of_ne hwa, Function.update_of_ne hwu] at hw
      rw [Function.update_of_ne hwu] at hnr
      rw [Function.update_of_ne hwv, Function.update_of_ne hwa]
      exact hinv.nonroot_typeA_has_parent w hw hnr
    · -- typeA_no_pos_merging
      intro w hw e he hwe hg
      have h1 : e ≠ s(u, v) := fun h ↦ by rw [h, Function.update_self] at hg; simp at hg
      rw [Function.update_of_ne h1] at hg
      have h2 : e ≠ s(a, u) := fun h ↦ by rw [h, Function.update_self] at hg; simp at hg
      rw [Function.update_of_ne h2] at hg
      have heL : e ∈ L := (List.mem_append.mp he).resolve_right (by simpa using h1)
      have hwv : w ≠ v := fun h ↦ by subst h; simp at hw
      have hwa : w ≠ a := fun h ↦ by
        subst h; rw [Function.update_of_ne hav, Function.update_self] at hw; simp at hw
      by_cases hwu : w = u
      · subst hwu; exfalso; exact hiso.disjoint_other e heL h2 w (by simp) hwe
      · rw [Function.update_of_ne hwv, Function.update_of_ne hwa, Function.update_of_ne hwu] at hw
        rw [Function.update_of_ne h1, Function.update_of_ne h2]
        exact hinv.typeA_no_pos_merging w hw e heL hwe hg
    · -- typeA_parent_only
      intro w hw
      have hwv : w ≠ v := fun h ↦ by subst h; simp at hw
      have hwa : w ≠ a := fun h ↦ by
        subst h; rw [Function.update_of_ne hav, Function.update_self] at hw; simp at hw
      by_cases hwu : w = u
      · subst hwu
        simp only [Function.update_self, ↓reduceIte]
        rw [ForestMCMState.stepGrowFromIsolated_eq] at hcs_u
        rw [hcs_u]; norm_num
      · rw [Function.update_of_ne hwv, Function.update_of_ne hwa, Function.update_of_ne hwu] at hw
        simp only [Function.update_of_ne hwu]
        have hcs := hcs_other w hwu hwa hwv
        rw [ForestMCMState.stepGrowFromIsolated_eq] at hcs
        rw [hcs]; exact hinv.typeA_parent_only w hw
    · -- typeA_inv
      intro w hw
      have hwv : w ≠ v := fun h ↦ by subst h; simp at hw
      have hwa : w ≠ a := fun h ↦ by
        subst h; rw [Function.update_of_ne hav, Function.update_self] at hw; simp at hw
      by_cases hwu : w = u
      · subst hwu; rw [Function.update_self]; exact ⟨by norm_num, fun _ ↦ by norm_num⟩
      · rw [Function.update_of_ne hwv, Function.update_of_ne hwa, Function.update_of_ne hwu] at hw
        rw [Function.update_of_ne hwu]
        obtain ⟨h1, h2⟩ := hinv.typeA_inv w hw
        refine ⟨h1, fun ⟨c, hcw, hcl⟩ ↦ ?_⟩
        have hcv : c ≠ v := fun h ↦ by
          subst h; rw [Function.update_self] at hcw; injection hcw with h; exact hwu h.symm
        have hca : c ≠ a := fun h ↦ by
          subst h; rw [Function.update_of_ne hav, Function.update_self] at hcw
          injection hcw with h; exact hwu h.symm
        have hcu : c ≠ u := fun h ↦ by
          subst h; rw [Function.update_of_ne huv, Function.update_of_ne hau.symm,
            Function.update_self] at hcl; simp at hcl
        rw [Function.update_of_ne hcv, Function.update_of_ne hca] at hcw
        rw [Function.update_of_ne hcv, Function.update_of_ne hca, Function.update_of_ne hcu] at hcl
        exact h2 ⟨c, hcw, hcl⟩
    · -- unstable_spec
      intro c p hcp hx
      by_cases hcv : c = v
      · subst hcv; rw [Function.update_self] at hcp; injection hcp with h; subst h
        have hswap : s(u, a) = s(a, u) := Sym2.eq_swap
        refine ⟨by rw [Function.update_self],
          by rw [Function.update_of_ne huv, Function.update_of_ne hau.symm, Function.update_self],
          Or.inl ⟨by rw [Function.update_self], by rw [Function.update_self], a, hav,
            by rw [Function.update_of_ne hav, Function.update_self], fun d hdp ↦ ?_,
            Or.inl ⟨by rw [Function.update_of_ne hav, Function.update_self],
              by rw [hswap, Function.update_of_ne he_ne_au.symm, Function.update_self]⟩⟩⟩
        by_cases hdv : d = c
        · exact Or.inl hdv
        · rw [Function.update_of_ne hdv] at hdp
          by_cases hda : d = a
          · exact Or.inr hda
          · rw [Function.update_of_ne hda] at hdp
            exfalso
            rcases (hinv.parent_spec d u hdp).2.2.2.1 with h4 | h4 <;>
              rw [hvt_u] at h4 <;> simp at h4
      · rw [Function.update_of_ne hcv] at hcp
        by_cases hca : c = a
        · subst hca; rw [Function.update_self] at hcp; injection hcp with h; subst h
          have hswap : s(u, c) = s(c, u) := Sym2.eq_swap
          refine ⟨by rw [Function.update_of_ne hcv, Function.update_self],
            by rw [Function.update_of_ne huv, Function.update_of_ne hau.symm, Function.update_self],
            Or.inl ⟨by rw [Function.update_self],
              by rw [hswap, Function.update_of_ne he_ne_au.symm, Function.update_self], v, hav.symm,
              by rw [Function.update_self], fun d hdp ↦ ?_,
              Or.inl ⟨by rw [Function.update_self], by rw [Function.update_self]⟩⟩⟩
          by_cases hdv : d = v
          · exact Or.inr hdv
          · rw [Function.update_of_ne hdv] at hdp
            by_cases hdc : d = c
            · exact Or.inl hdc
            · rw [Function.update_of_ne hdc] at hdp
              exfalso
              rcases (hinv.parent_spec d u hdp).2.2.2.1 with h4 | h4 <;>
                rw [hvt_u] at h4 <;> simp at h4
        · rw [Function.update_of_ne hca] at hcp
          have hps := hinv.parent_spec c p hcp
          have hcu : c ≠ u := fun h ↦ by subst h; exact hps.2.2.2.2.2 hvt_u
          have hpv : p ≠ v := fun h ↦ by
            subst h; rcases hps.2.2.2.1 with h4 | h4 <;> rw [hvt_v] at h4 <;> simp at h4
          have hpa : p ≠ a := fun h ↦ by
            subst h; rcases hps.2.2.2.1 with h4 | h4 <;> rw [hvt_a] at h4 <;> simp at h4
          have hpu : p ≠ u := fun h ↦ by
            subst h; rcases hps.2.2.2.1 with h4 | h4 <;> rw [hvt_u] at h4 <;> simp at h4
          have hne1 : s(p, c) ≠ s(u, v) := fun h ↦ he_notL (h ▸ hps.2.1)
          have hne2 : s(p, c) ≠ s(a, u) := fun h ↦ by
            have hc : c ∈ s(a, u) := h ▸ by simp
            rw [Sym2.mem_iff] at hc; exact hc.elim hca hcu
          rw [Function.update_of_ne hne1, Function.update_of_ne hne2] at hx
          obtain ⟨hc_l, hp_A, hdisj⟩ := hinv.unstable_spec c p hcp hx
          have hc_l' : Function.update (Function.update (Function.update st.vtype u .typeA)
              a .leaf) v .leaf c = .leaf := by
            rw [Function.update_of_ne hcv, Function.update_of_ne hca, Function.update_of_ne hcu]
            exact hc_l
          have hp_A' : Function.update (Function.update (Function.update st.vtype u .typeA)
              a .leaf) v .leaf p = .typeA := by
            rw [Function.update_of_ne hpv, Function.update_of_ne hpa, Function.update_of_ne hpu]
            exact hp_A
          refine ⟨hc_l', hp_A', ?_⟩
          rcases hdisj with ⟨hr, hx4, c', hne', hc'p, hall, hc'case⟩ | ⟨hnr, hcase⟩
          · left
            have hps' := hinv.parent_spec c' p hc'p
            have hc'v : c' ≠ v := fun h ↦ by subst h; exact hps'.2.2.2.2.1 hvt_v
            have hc'a : c' ≠ a := fun h ↦ by subst h; exact hps'.2.2.2.2.2 hvt_a
            have hc'u : c' ≠ u := fun h ↦ by subst h; exact hps'.2.2.2.2.2 hvt_u
            have hne1' : s(p, c') ≠ s(u, v) := fun h ↦ he_notL (h ▸ hps'.2.1)
            have hne2' : s(p, c') ≠ s(a, u) := fun h ↦ by
              have hc' : c' ∈ s(a, u) := h ▸ by simp
              rw [Sym2.mem_iff] at hc'; exact hc'.elim hc'a hc'u
            refine ⟨by rw [Function.update_of_ne hpu]; exact hr,
              by rw [Function.update_of_ne hne1, Function.update_of_ne hne2]; exact hx4,
              c', hne',
              by rw [Function.update_of_ne hc'v, Function.update_of_ne hc'a]; exact hc'p,
              fun d hdp ↦ ?_, ?_⟩
            · have hdv : d ≠ v := fun h ↦ by
                subst h; rw [Function.update_self] at hdp; injection hdp with h; exact hpu h.symm
              have hda : d ≠ a := fun h ↦ by
                subst h; rw [Function.update_of_ne hav, Function.update_self] at hdp
                injection hdp with h; exact hpu h.symm
              rw [Function.update_of_ne hdv, Function.update_of_ne hda] at hdp
              exact hall d hdp
            · rw [Function.update_of_ne hc'v, Function.update_of_ne hc'a,
                Function.update_of_ne hc'u, Function.update_of_ne hne1',
                Function.update_of_ne hne2']
              exact hc'case
          · right
            have hcs := hcs_other p hpu hpa hpv
            rw [ForestMCMState.stepGrowFromIsolated_eq] at hcs
            rw [Function.update_of_ne hpu, hcs, Function.update_of_ne hne1,
              Function.update_of_ne hne2]
            refine ⟨hnr, hcase.imp (fun hall d hdp ↦ ?_) id⟩
            have hdv : d ≠ v := fun h ↦ by
              subst h; rw [Function.update_self] at hdp; injection hdp with h; exact hpu h.symm
            have hda : d ≠ a := fun h ↦ by
              subst h; rw [Function.update_of_ne hav, Function.update_self] at hdp
              injection hdp with h; exact hpu h.symm
            rw [Function.update_of_ne hdv, Function.update_of_ne hda] at hdp
            exact hall d hdp
    · -- typeB_inv
      intro w hw
      have hwv : w ≠ v := fun h ↦ by subst h; simp at hw
      have hwa : w ≠ a := fun h ↦ by
        subst h; rw [Function.update_of_ne hav, Function.update_self] at hw; simp at hw
      have hwu : w ≠ u := fun h ↦ by
        subst h
        rw [Function.update_of_ne huv, Function.update_of_ne hau.symm, Function.update_self] at hw
        simp at hw
      rw [Function.update_of_ne hwv, Function.update_of_ne hwa, Function.update_of_ne hwu] at hw
      rw [Function.update_of_ne hwu]
      obtain ⟨h1, h2, h3⟩ := hinv.typeB_inv w hw
      refine ⟨h1, fun e he hwe hg ↦ ?_, fun ⟨c, hcw⟩ ↦ ?_⟩
      · have hne1 : e ≠ s(u, v) := fun h ↦ by
          rw [h, Sym2.mem_iff] at hwe; exact hwe.elim hwu hwv
        have hne2 : e ≠ s(a, u) := fun h ↦ by
          rw [h, Sym2.mem_iff] at hwe; exact hwe.elim hwa hwu
        have heL : e ∈ L := (List.mem_append.mp he).resolve_right (by simpa using hne1)
        rw [Function.update_of_ne hne1, Function.update_of_ne hne2] at hg ⊢
        exact h2 e heL hwe hg
      · have hcv : c ≠ v := fun h ↦ by
          subst h; rw [Function.update_self] at hcw; injection hcw with h; exact hwu h.symm
        have hca : c ≠ a := fun h ↦ by
          subst h; rw [Function.update_of_ne hav, Function.update_self] at hcw
          injection hcw with h; exact hwu h.symm
        rw [Function.update_of_ne hcv, Function.update_of_ne hca] at hcw
        exact h3 ⟨c, hcw⟩
    · -- β_spec
      intro e he
      rcases List.mem_append.mp he with heL | heS
      · rcases hinv.β_spec e heL with h0 | ⟨hb, hg, hni, hx, x, y, rfl, hxB, hyB⟩
        · exact Or.inl h0
        · right
          have hne1 : s(x, y) ≠ s(u, v) := fun h ↦ he_notL (h ▸ heL)
          have hne2 : s(x, y) ≠ s(a, u) := fun h ↦ hni (h ▸ hiso)
          have hxv : x ≠ v := fun h ↦ by subst h; rw [hvt_v] at hxB; simp at hxB
          have hxa : x ≠ a := fun h ↦ by subst h; rw [hvt_a] at hxB; simp at hxB
          have hxu : x ≠ u := fun h ↦ by subst h; rw [hvt_u] at hxB; simp at hxB
          have hyv : y ≠ v := fun h ↦ by subst h; rw [hvt_v] at hyB; simp at hyB
          have hya : y ≠ a := fun h ↦ by subst h; rw [hvt_a] at hyB; simp at hyB
          have hyu : y ≠ u := fun h ↦ by subst h; rw [hvt_u] at hyB; simp at hyB
          rw [Function.update_of_ne hne1, Function.update_of_ne hne2,
            Function.update_of_ne hne1, Function.update_of_ne hne2]
          refine ⟨hb, hg, fun hi ↦ hni ((isIsolatedEdge_append_grow_from_iso hv hiso _).mp hi).1,
            hx, x, y, rfl, ?_, ?_⟩
          · rw [Function.update_of_ne hxv, Function.update_of_ne hxa, Function.update_of_ne hxu]
            exact hxB
          · rw [Function.update_of_ne hyv, Function.update_of_ne hya, Function.update_of_ne hyu]
            exact hyB
      · rw [List.mem_singleton.mp heS]; exact Or.inl (hinv.β_zero_notMem s(u, v) he_notL)
    · -- β_disjoint
      intro e₁ h1 e₂ h2 hne hb1 hb2
      have h1L : e₁ ∈ L := (List.mem_append.mp h1).resolve_right fun h ↦ by
        rw [List.mem_singleton.mp h, hinv.β_zero_notMem s(u, v) he_notL] at hb1; norm_num at hb1
      have h2L : e₂ ∈ L := (List.mem_append.mp h2).resolve_right fun h ↦ by
        rw [List.mem_singleton.mp h, hinv.β_zero_notMem s(u, v) he_notL] at hb2; norm_num at hb2
      exact hinv.β_disjoint e₁ h1L e₂ h2L hne hb1 hb2
    · -- unsafe_spec
      intro w hw
      have hwv : w ≠ v := fun h ↦ by subst h; simp at hw
      have hwa : w ≠ a := fun h ↦ by
        subst h; rw [Function.update_of_ne hav, Function.update_self] at hw; simp at hw
      have hwu : w ≠ u := fun h ↦ by
        subst h
        rw [Function.update_of_ne huv, Function.update_of_ne hau.symm, Function.update_self] at hw
        simp at hw
      rw [Function.update_of_ne hwv, Function.update_of_ne hwa, Function.update_of_ne hwu] at hw
      rw [Function.update_of_ne hwu, hinc_new w, ite_eq_right hwu,
        ite_eq_right (by push Not; exact ⟨hwa, hwv⟩)]
      rcases hinv.unsafe_spec w hw with hs | ⟨hα, hinc, e, heL, hwe, hb⟩
      · exact Or.inl hs
      · exact Or.inr ⟨hα, hinc, e, List.mem_append_left _ heL, hwe, hb⟩
    · -- reps_valid
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hrOld
      · exact ⟨(hact_new r).mpr (Or.inl (mem_activeVerts_iff.mpr ⟨s(a, r), hiso.mem, by simp⟩)),
          by rw [Function.update_of_ne huv, Function.update_of_ne hau.symm,
            Function.update_self]; simp⟩
      · obtain ⟨hrA, hrNI⟩ := hinv.reps_valid r hrOld
        have hrv : r ≠ v := fun h ↦ hv (h ▸ hrA)
        have hra : r ≠ a := fun h ↦ hrNI (h ▸ hvt_a)
        have hru : r ≠ u := fun h ↦ hrNI (h ▸ hvt_u)
        rw [Function.update_of_ne hrv, Function.update_of_ne hra, Function.update_of_ne hru]
        exact ⟨(hact_new r).mpr (Or.inl hrA), hrNI⟩
    · -- reps_disj
      have hno_reach : ∀ w, w ≠ u → w ≠ a → ¬ (graphOfEdges L).Reachable w u := by
        intro w hwu hwa ⟨p⟩
        have haux : ∀ {x y : V} (q : (graphOfEdges L).Walk x y),
            x ≠ u → x ≠ a → y ≠ u ∧ y ≠ a := by
          intro x y q
          induction q with
          | nil => exact fun h1 h2 ↦ ⟨h1, h2⟩
          | @cons x z y hadj rest ih =>
            intro hxu hxa
            rw [graphOfEdges_adj] at hadj
            have hne : s(x, z) ≠ s(a, u) := fun h ↦ by
              have hx : x ∈ s(a, u) := h ▸ by simp
              rw [Sym2.mem_iff] at hx; exact hx.elim hxa hxu
            have hzu : z ≠ u := fun h ↦
              hiso.disjoint_other s(x, z) hadj.2 hne u (by simp) (by rw [h]; simp)
            have hza : z ≠ a := fun h ↦
              hiso.disjoint_other s(x, z) hadj.2 hne a (by simp) (by rw [h]; simp)
            exact ih hzu hza
        exact (haux p hwu hwa).1 rfl
      intro r₁ h1 r₂ h2 hne
      rcases Finset.mem_insert.mp h1 with rfl | h1Old
      · rcases Finset.mem_insert.mp h2 with rfl | h2Old
        · exact absurd rfl hne
        · obtain ⟨h2A, h2NI⟩ := hinv.reps_valid r₂ h2Old
          have h2v : r₂ ≠ v := fun h ↦ hv (h ▸ h2A)
          have h2a : r₂ ≠ a := fun h ↦ h2NI (h ▸ hvt_a)
          have h2u : r₂ ≠ r₁ := fun h ↦ h2NI (h ▸ hvt_u)
          intro hr
          exact hno_reach r₂ h2u h2a ((hreach_old r₂ r₁ h2u h2a h2v).mp hr.symm)
      · rcases Finset.mem_insert.mp h2 with rfl | h2Old
        · obtain ⟨h1A, h1NI⟩ := hinv.reps_valid r₁ h1Old
          have h1v : r₁ ≠ v := fun h ↦ hv (h ▸ h1A)
          have h1a : r₁ ≠ a := fun h ↦ h1NI (h ▸ hvt_a)
          have h1u : r₁ ≠ r₂ := fun h ↦ h1NI (h ▸ hvt_u)
          intro hr
          exact hno_reach r₁ h1u h1a ((hreach_old r₁ r₂ h1u h1a h1v).mp hr)
        · obtain ⟨h1A, h1NI⟩ := hinv.reps_valid r₁ h1Old
          have h1v : r₁ ≠ v := fun h ↦ hv (h ▸ h1A)
          have h1a : r₁ ≠ a := fun h ↦ h1NI (h ▸ hvt_a)
          have h1u : r₁ ≠ u := fun h ↦ h1NI (h ▸ hvt_u)
          rw [hreach_old r₁ r₂ h1u h1a h1v]
          exact hinv.reps_disj r₁ h1Old r₂ h2Old hne
    · -- reps_cover
      intro w hw hni
      by_cases hwv : w = v
      · subst hwv
        exact ⟨u, Finset.mem_insert_self _ _,
          (graphOfEdges_adj.mpr ⟨huv.symm, by simp [Sym2.eq_swap]⟩).reachable⟩
      · by_cases hwa : w = a
        · subst hwa
          exact ⟨u, Finset.mem_insert_self _ _,
            (graphOfEdges_adj.mpr ⟨hau, List.mem_append_left _ hiso.mem⟩).reachable⟩
        · by_cases hwu : w = u
          · subst hwu; exact ⟨w, Finset.mem_insert_self _ _, SimpleGraph.Reachable.refl _⟩
          · rw [Function.update_of_ne hwv, Function.update_of_ne hwa,
              Function.update_of_ne hwu] at hni
            have hwL : w ∈ activeVerts L := ((hact_new w).mp hw).resolve_right hwv
            obtain ⟨r, hr, hreach⟩ := hinv.reps_cover w hwL hni
            exact ⟨r, Finset.mem_insert_of_mem hr, (hreach_old w r hwu hwa hwv).mpr hreach⟩
    · -- surplus
      have hactF : activeVertsFinset (L ++ [s(u, v)]) = insert v (activeVertsFinset L) := by
        ext w; simp [mem_activeVertsFinset_iff, hact_new, or_comm]
      have hisoF : isolatedEdgesFinset (L ++ [s(u, v)]) =
          (isolatedEdgesFinset L).erase s(a, u) := by
        ext e
        simp [mem_isolatedEdgesFinset, Finset.mem_erase,
          isIsolatedEdge_append_grow_from_iso hv hiso, and_comm]
      have hu_in_act : u ∈ activeVertsFinset L :=
        mem_activeVertsFinset_iff.mpr (mem_activeVerts_iff.mpr ⟨s(a, u), hiso.mem, by simp⟩)
      have hsum_α : ∑ w ∈ activeVertsFinset (L ++ [s(u, v)]), Function.update st.α u (6 / 8) w =
          (∑ w ∈ activeVertsFinset L, st.α w) + 6 / 8 := by
        rw [hactF, Finset.sum_insert (by simp [mem_activeVertsFinset_iff, hv]),
          Function.update_of_ne huv.symm, hinv.α_zero_inactive v hv, zero_add]
        rw [← Finset.add_sum_erase _ _ hu_in_act, Function.update_self,
          ← Finset.add_sum_erase _ st.α hu_in_act, (hinv.iso_vert_props u hvt_u).1, zero_add]
        have hcongr : ∑ w ∈ (activeVertsFinset L).erase u, Function.update st.α u (6 / 8) w =
            ∑ w ∈ (activeVertsFinset L).erase u, st.α w :=
          Finset.sum_congr rfl fun w hw ↦ Function.update_of_ne (Finset.mem_erase.mp hw).1 _ _
        rw [hcongr]; ring
      have hsum_β : ∑ e ∈ (L ++ [s(u, v)]).toFinset, st.β e = ∑ e ∈ L.toFinset, st.β e := by
        rw [htoF, Finset.sum_insert (by simp [he_notL]), hinv.β_zero_notMem s(u, v) he_notL]
        ring
      have hiso_mem : s(a, u) ∈ isolatedEdgesFinset L := mem_isolatedEdgesFinset.mpr hiso
      have hiso_card : ((isolatedEdgesFinset (L ++ [s(u, v)])).card : ℝ) =
          ((isolatedEdgesFinset L).card : ℝ) - 1 := by
        rw [hisoF, Finset.card_erase_of_mem hiso_mem]
        have hpos : 1 ≤ (isolatedEdgesFinset L).card := Finset.card_pos.mpr ⟨s(a, u), hiso_mem⟩
        rw [Nat.cast_sub hpos, Nat.cast_one]
      have hu_not_rep : u ∉ st.nonTrivReps := fun hm ↦ (hinv.reps_valid u hm).2 hvt_u
      have hrep_card : ((insert u st.nonTrivReps).card : ℝ) = (st.nonTrivReps.card : ℝ) + 1 := by
        rw [Finset.card_insert_of_notMem hu_not_rep]; push_cast; ring
      have hfc : fracCard (L ++ [s(u, v)])
          (Function.update (Function.update st.x s(a, u) (4 / 8)) s(u, v) (4 / 8)) =
          fracCard L st.x := by
        rw [fracCard_eq_sum, fracCard_eq_sum, htoF, Finset.sum_insert (by simp [he_notL]),
          Function.update_self]
        rw [← Finset.add_sum_erase _ _ (List.mem_toFinset.mpr hiso.mem),
          Function.update_of_ne he_ne_au.symm, Function.update_self,
          ← Finset.add_sum_erase _ st.x (List.mem_toFinset.mpr hiso.mem),
          (hinv.iso_edge_x s(a, u) hiso).1]
        have hcongr : ∑ e ∈ L.toFinset.erase s(a, u),
            Function.update (Function.update st.x s(a, u) (4 / 8)) s(u, v) (4 / 8) e =
            ∑ e ∈ L.toFinset.erase s(a, u), st.x e :=
          Finset.sum_congr rfl fun e he ↦ by
            have hne1 : e ≠ s(u, v) := fun h ↦
              he_notL (by rw [← h]; exact List.mem_toFinset.mp (Finset.mem_of_mem_erase he))
            have hne2 : e ≠ s(a, u) := (Finset.mem_erase.mp he).1
            rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
        rw [hcongr]; ring
      rw [hsum_α, hsum_β, hiso_card, hrep_card, hfc]; linarith [hinv.surplus]
    · -- dual_feas
      intro e he hni x y heq
      by_cases h1 : e = s(u, v)
      · have hsym : s(x, y) = s(u, v) := heq.symm.trans h1
        rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [Function.update_self, Function.update_of_ne huv.symm,
            hinv.α_zero_inactive y hv, hinv.β_zero_notMem e (h1 ▸ he_notL)]; norm_num
        · rw [Function.update_self, Function.update_of_ne huv.symm,
            hinv.α_zero_inactive x hv, hinv.β_zero_notMem e (h1 ▸ he_notL)]; norm_num
      · by_cases h2 : e = s(a, u)
        · have hsym : s(x, y) = s(a, u) := heq.symm.trans h2
          rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [Function.update_self, Function.update_of_ne hau,
              (hinv.iso_vert_props x hvt_a).1, h2, (hinv.iso_edge_x _ hiso).2.1]; norm_num
          · rw [Function.update_self, Function.update_of_ne hau,
              (hinv.iso_vert_props y hvt_a).1, h2, (hinv.iso_edge_x _ hiso).2.1]; norm_num
        · have heL : e ∈ L := (List.mem_append.mp he).resolve_right (by simpa using h1)
          have hniL : ¬ IsIsolatedEdge L e := fun hi ↦
            hni ((isIsolatedEdge_append_grow_from_iso hv hiso e).mpr ⟨hi, h2⟩)
          have hxu : x ≠ u := fun h ↦
            hiso.disjoint_other e heL h2 u (by simp) (by rw [heq, h]; simp)
          have hyu : y ≠ u := fun h ↦
            hiso.disjoint_other e heL h2 u (by simp) (by rw [heq, h]; simp)
          rw [Function.update_of_ne hxu, Function.update_of_ne hyu]
          exact hinv.dual_feas e heL hniL x y heq
  · have hne : e ≠ s(u, v) := fun h ↦ he_notL (h ▸ he)
    rw [ForestMCMState.stepGrowFromIsolated_eq]; dsimp only
    rw [Function.update_of_ne hne]
    by_cases h2 : e = s(a, u)
    · rw [h2, Function.update_self, (hinv.iso_edge_x s(a, u) hiso).1]; norm_num
    · rw [Function.update_of_ne h2]

end ForestMCMGrowA

end Papers.arxiv_2410_21727

end
