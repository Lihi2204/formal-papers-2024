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

public import Papers.arxiv_2410_21727.ForestMCMGrowA
public import Papers.arxiv_2410_21727.ForestMCMSafe

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Online MCM on Forests: Type A/B Growing Edges & Trivial Merges

Proves invariant preservation for:
* `stepGrowTypeA` (Algorithm 2 when parent is Type A, completing the lemma at `main.tex:571-580`),
* `stepGrowTypeB` (Algorithm 3 `alg:FracMCMgotoB`, proving Proposition `prop:typeBstable`, the
  preservation lemma at `main.tex:649-656`, and Lemma `lem:growB_5/8` at `main.tex:659-665`),
* `stepGrowing` (unified growing-edge transition), and
* `stepTrivialMerge1` and `stepTrivialMerge2` (trivial merges via virtual growing-edge order,
  `main.tex:582`) of Jiang–Zhang (`arXiv:2410.21727`).

## Main results

* `Papers.arxiv_2410_21727.stepGrowTypeA_preserves`: Algorithm 2 preservation for Type A parent.
* `Papers.arxiv_2410_21727.stepGrowTypeB_preserves`: Algorithm 3 preservation (`prop:typeBstable`,
  `lem:growB_5/8`).
* `Papers.arxiv_2410_21727.stepGrowing_preserves`: unified growing-edge preservation.
* `Papers.arxiv_2410_21727.stepTrivialMerge1_preserves` and
  `Papers.arxiv_2410_21727.stepTrivialMerge2_preserves`: trivial merge preservation.
-/

open scoped BigOperators

public section

namespace Papers.arxiv_2410_21727

section ForestMCMGrowB

variable {V : Type*}

/-! ### Preservation of `stepGrowTypeA` (Algorithm 2, Type A Parent) -/

theorem stepGrowTypeA_preserves [DecidableEq V] {L : List (Sym2 V)} {u v : V}
    (hL : IsForestArrival (L ++ [s(u, v)])) {st : ForestMCMState V} (hinv : ForestMCMInv L st)
    (hu : st.vtype u = .typeA) (hv : v ∉ activeVerts L) :
    ForestMCMInv (L ++ [s(u, v)]) (st.stepGrowTypeA u v) ∧
    (st.stepGrowTypeA u v).vtype v = .leaf ∧
    ∀ e ∈ L, (st.stepGrowTypeA u v).x e ≤ st.x e := by
  classical
  have huv : u ≠ v := hL.not_reachable_of_append_singleton.1
  have he_notL : s(u, v) ∉ L := hL.not_reachable_of_append_singleton.2.1
  have hu_act : u ∈ activeVerts L := by
    by_contra hna; have := (hinv.vtype_inactive u).mpr hna; rw [hu] at this; simp at this
  have hu_ni : ¬ ∃ e₀, u ∈ e₀ ∧ IsIsolatedEdge L e₀ := fun ⟨e₀, hue₀, hi₀⟩ ↦ by
    have := (hinv.vtype_isolated u).mpr ⟨e₀, hue₀, hi₀⟩; rw [hu] at this; simp at this
  have hvt_v : st.vtype v = .inactive := (hinv.vtype_inactive v).mpr hv
  have hpar_v : st.parent v = none := by
    cases h : st.parent v with
    | none => rfl
    | some q => exact absurd hvt_v (hinv.parent_spec v q h).2.2.2.2.1
  have hroot_v : st.isRoot v = false := by
    cases h : st.isRoot v with
    | false => rfl
    | true => have := (hinv.root_props v h).1; rw [hvt_v] at this; simp at this
  set U := L.toFinset.filter (fun e' ↦ st.isGrowing e' = true ∧ u ∈ e' ∧ 4 / 8 ≤ st.x e')
  set x_disp : Sym2 V → ℝ := fun e' ↦ if e' ∈ U then 3 / 8 else st.x e'
  set Δ : ℝ := ∑ e' ∈ U, (st.x e' - 3 / 8)
  set x_uv : ℝ := 1 - incidentSum L x_disp u
  set st_new : ForestMCMState V :=
    { st with
      edges := L ++ [s(u, v)]
      x := Function.update x_disp s(u, v) x_uv
      α := Function.update st.α u (st.α u - Δ + x_uv)
      vtype := Function.update st.vtype v .leaf
      parent := Function.update st.parent v (some u)
      isGrowing := Function.update st.isGrowing s(u, v) true }
  have hstep_eq : st.stepGrowTypeA u v = st_new := by
    rw [ForestMCMState.stepGrowTypeA_eq, hinv.edges_eq]
  have hU_child : ∀ e' ∈ U, ∃ c, e' = s(u, c) ∧ st.parent c = some u ∧ st.vtype c = .leaf := by
    intro e' he'
    obtain ⟨he'F, hg', hue', hx4'⟩ := Finset.mem_filter.mp he'
    have he'L : e' ∈ L := List.mem_toFinset.mp he'F
    obtain ⟨p, c, rfl, hcp⟩ := hinv.growing_edge_oriented e' he'L hg'
    obtain ⟨hcl, hpA, _⟩ := hinv.unstable_spec c p hcp hx4'
    rcases Sym2.mem_iff.mp hue' with rfl | rfl
    · exact ⟨c, rfl, hcp, hcl⟩
    · rw [hu] at hcl; simp at hcl
  have hU_nonneg : ∀ e' ∈ U, 0 ≤ st.x e' - 3 / 8 := fun e' he' ↦ by
    have := (Finset.mem_filter.mp he').2.2.2; linarith
  have hΔ_nonneg : 0 ≤ Δ := Finset.sum_nonneg hU_nonneg
  have hΔ_grid : IsEighthGrid Δ := isEighthGrid_sum U _ fun e' he' ↦
    isEighthGrid_sub (hinv.x_grid e') (isEighthGrid_nat_div 3) (by linarith [hU_nonneg e' he'])
  have hxdisp_le : ∀ e, x_disp e ≤ st.x e := fun e ↦ by
    dsimp only [x_disp]; split_ifs with h
    · linarith [(Finset.mem_filter.mp h).2.2.2]
    · exact le_rfl
  have hxdisp_nn : ∀ e, 0 ≤ x_disp e := fun e ↦ by
    dsimp only [x_disp]; split_ifs
    · norm_num
    · exact hinv.feasible.nonneg e
  have hxdisp_grid : ∀ e, IsEighthGrid (x_disp e) := fun e ↦ by
    dsimp only [x_disp]; split_ifs
    · exact isEighthGrid_nat_div 3
    · exact hinv.x_grid e
  have hU_sub_inc : U ⊆ L.toFinset.filter (u ∈ ·) := fun e' he' ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he').1, (Finset.mem_filter.mp he').2.2.1⟩
  have hinc_disp_u : incidentSum L x_disp u = incidentSum L st.x u - Δ := by
    rw [incidentSum_eq_sum, incidentSum_eq_sum]
    have hsplit : ∑ e' ∈ L.toFinset.filter (u ∈ ·), x_disp e' =
        (∑ e' ∈ L.toFinset.filter (u ∈ ·), st.x e') -
        ∑ e' ∈ L.toFinset.filter (u ∈ ·), (if e' ∈ U then st.x e' - 3 / 8 else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e' _ ↦ ?_
      dsimp only [x_disp]; split_ifs <;> ring
    rw [hsplit]
    have hsumU : ∑ e' ∈ L.toFinset.filter (u ∈ ·), (if e' ∈ U then st.x e' - 3 / 8 else 0) = Δ := by
      rw [← Finset.sum_filter]
      have hf : (L.toFinset.filter (u ∈ ·)).filter (· ∈ U) = U := by
        ext e'; simp only [Finset.mem_filter]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_filter.mp (hU_sub_inc h), h⟩⟩
      rw [hf]
    rw [hsumU]
  have hfc_disp : fracCard L x_disp = fracCard L st.x - Δ := by
    rw [fracCard_eq_sum, fracCard_eq_sum]
    have hsplit : ∑ e' ∈ L.toFinset, x_disp e' =
        (∑ e' ∈ L.toFinset, st.x e') -
          ∑ e' ∈ L.toFinset, (if e' ∈ U then st.x e' - 3 / 8 else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e' _ ↦ ?_
      dsimp only [x_disp]; split_ifs <;> ring
    rw [hsplit]
    have hsumU : ∑ e' ∈ L.toFinset, (if e' ∈ U then st.x e' - 3 / 8 else 0) = Δ := by
      rw [← Finset.sum_filter]
      have hf : L.toFinset.filter (· ∈ U) = U := by
        ext e'; simp only [Finset.mem_filter]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨(Finset.mem_filter.mp h).1, h⟩⟩
      rw [hf]
    rw [hsumU]
  have hinc_disp_le : ∀ w, incidentSum L x_disp w ≤ incidentSum L st.x w := fun w ↦ by
    rw [incidentSum_eq_sum, incidentSum_eq_sum]
    exact Finset.sum_le_sum fun e _ ↦ hxdisp_le e
  have hinc_disp_typeB : ∀ w, st.vtype w = .typeB →
      incidentSum L x_disp w = incidentSum L st.x w := by
    intro w hw
    rw [incidentSum_eq_sum, incidentSum_eq_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hwe := (Finset.mem_filter.mp he).2
    have hnotU : e ∉ U := fun hm ↦ by
      obtain ⟨c, rfl, _, hcl⟩ := hU_child e hm
      rcases Sym2.mem_iff.mp hwe with rfl | rfl
      · rw [hu] at hw; simp at hw
      · rw [hcl] at hw; simp at hw
    dsimp only [x_disp]; rw [ite_eq_right hnotU]
  have hxuv_nn : 0 ≤ x_uv := by linarith [hinc_disp_le u, hinv.feasible.incident_le_one u]
  have hxuv_le1 : x_uv ≤ 1 := by
    have : 0 ≤ incidentSum L x_disp u := by
      rw [incidentSum_eq_sum]; exact Finset.sum_nonneg fun e _ ↦ hxdisp_nn e
    linarith
  have hxuv_ge_Δ : Δ ≤ x_uv := by
    have : x_uv = 1 - incidentSum L st.x u + Δ := by linarith [hinc_disp_u]
    linarith [hinv.feasible.incident_le_one u]
  have hxuv_grid : IsEighthGrid x_uv := by
    have hinc_g : IsEighthGrid (incidentSum L x_disp u) := by
      rw [incidentSum_eq_sum]; exact isEighthGrid_sum _ _ fun e _ ↦ hxdisp_grid e
    exact isEighthGrid_sub (isEighthGrid_iff.mpr ⟨8, by norm_num⟩) hinc_g (by linarith)
  have hαu_new_lb : 5 / 8 ≤ st.α u - Δ + x_uv := by
    have hpo := hinv.typeA_parent_only u hu
    have hinc_dec := incidentSum_typeA_eq hinv hu
    cases hrt : st.isRoot u with
    | true =>
      have hpnone := (hinv.root_props u hrt).2
      rw [hpnone] at hinc_dec
      simp only [hrt, ↓reduceIte] at hpo
      linarith
    | false =>
      obtain ⟨p, hpu⟩ := hinv.nonroot_typeA_has_parent u hu hrt
      rw [hpu] at hinc_dec
      simp only [hrt, Bool.false_eq_true, ↓reduceIte, sub_zero] at hpo
      have hxpu_lt : st.x s(p, u) < 4 / 8 := by
        by_contra hge
        have h1 := (hinv.unstable_spec u p hpu (le_of_not_gt hge)).1
        rw [hu] at h1; simp at h1
      have hxpu3 : st.x s(p, u) ≤ 3 / 8 :=
        isEighthGrid_le_three_eighths_of_lt_four (hinv.x_grid s(p, u)) hxpu_lt
      linarith
  have hαu_grid : IsEighthGrid (st.α u - Δ + x_uv) := by
    have heq : st.α u - Δ + x_uv = st.α u + (x_uv - Δ) := by ring
    rw [heq]
    exact isEighthGrid_add (hinv.α_grid u) (isEighthGrid_sub hxuv_grid hΔ_grid hxuv_ge_Δ)
  have hact_new : ∀ w, w ∈ activeVerts (L ++ [s(u, v)]) ↔ w ∈ activeVerts L ∨ w = v := by
    intro w; simp only [mem_activeVerts_iff]
    constructor
    · rintro ⟨e, he, hwe⟩
      rcases List.mem_append.mp he with heL | heS
      · exact Or.inl ⟨e, heL, hwe⟩
      · rw [List.mem_singleton.mp heS, Sym2.mem_iff] at hwe
        rcases hwe with rfl | rfl
        · exact Or.inl (mem_activeVerts_iff.mp hu_act)
        · exact Or.inr rfl
    · rintro (⟨e, heL, hwe⟩ | rfl)
      · exact ⟨e, List.mem_append_left _ heL, hwe⟩
      · exact ⟨s(u, w), by simp, by simp⟩
  have htoF : (L ++ [s(u, v)]).toFinset = insert s(u, v) L.toFinset := by
    ext e; simp [or_comm]
  have hinc_new : ∀ w, incidentSum (L ++ [s(u, v)]) (Function.update x_disp s(u, v) x_uv) w =
      if w = u then 1 else if w = v then x_uv else incidentSum L x_disp w := by
    intro w
    rw [incidentSum_eq_sum, htoF, Finset.filter_insert]
    have hnot : s(u, v) ∉ L.toFinset.filter (w ∈ ·) := fun hm ↦
      he_notL (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hwu : w = u
    · subst hwu
      rw [ite_eq_left (by simp), ite_eq_left rfl, Finset.sum_insert hnot, Function.update_self]
      have hcongr : ∑ e ∈ L.toFinset.filter (w ∈ ·), Function.update x_disp s(w, v) x_uv e =
          incidentSum L x_disp w := by
        rw [incidentSum_eq_sum]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have hne : e ≠ s(w, v) := fun h ↦
          he_notL (h ▸ List.mem_toFinset.mp (Finset.mem_filter.mp he).1)
        exact Function.update_of_ne hne x_uv x_disp
      rw [hcongr]; linarith
    · rw [ite_eq_right hwu]
      by_cases hwv : w = v
      · subst hwv
        rw [ite_eq_left (by simp), ite_eq_left rfl, Finset.sum_insert hnot, Function.update_self]
        have hzero :
            ∑ e ∈ L.toFinset.filter (w ∈ ·), Function.update x_disp s(u, w) x_uv e = 0 := by
          refine Finset.sum_eq_zero fun e he ↦ ?_
          exfalso; exact hv (mem_activeVerts_iff.mpr
            ⟨e, List.mem_toFinset.mp (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩)
        rw [hzero, add_zero]
      · have hnot_uv : w ∉ s(u, v) := by simp [Sym2.mem_iff, hwu, hwv]
        rw [ite_eq_right hnot_uv, ite_eq_right hwv, incidentSum_eq_sum]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have hne : e ≠ s(u, v) := fun h ↦
          he_notL (h ▸ List.mem_toFinset.mp (Finset.mem_filter.mp he).1)
        exact Function.update_of_ne hne x_uv x_disp
  have hcs_disp_u : ∑ c ∈ (activeVertsFinset L).filter (fun c ↦ st.parent c = some u),
      x_disp s(u, c) = st.childSum u - Δ := by
    set C := (activeVertsFinset L).filter (fun c ↦ st.parent c = some u)
    have hcs : st.childSum u = ∑ c ∈ C, st.x s(u, c) := by
      rw [ForestMCMState.childSum_eq, hinv.edges_eq]
    rw [hcs]
    have hsplit : ∑ c ∈ C, x_disp s(u, c) =
        (∑ c ∈ C, st.x s(u, c)) - ∑ c ∈ C, (if s(u, c) ∈ U then st.x s(u, c) - 3 / 8 else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      dsimp only [x_disp]; split_ifs <;> ring
    rw [hsplit]
    have hinj : Set.InjOn (fun c : V ↦ s(u, c)) (C : Set V) := by
      intro c₁ h1 c₂ h2 heq
      have hne1 : c₁ ≠ u := (hinv.parent_spec c₁ u (Finset.mem_filter.mp h1).2).1
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exact absurd h hne1
    have hsumU : ∑ c ∈ C, (if s(u, c) ∈ U then st.x s(u, c) - 3 / 8 else 0) = Δ := by
      rw [← Finset.sum_filter]
      have himg : (C.filter (fun c ↦ s(u, c) ∈ U)).image (fun c ↦ s(u, c)) = U := by
        ext e; simp only [Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨c, ⟨_, heU⟩, rfl⟩; exact heU
        · intro heU
          obtain ⟨c, rfl, hcu, _⟩ := hU_child e heU
          refine ⟨c, ⟨Finset.mem_filter.mpr ⟨mem_activeVertsFinset_iff.mpr
            (mem_activeVerts_iff.mpr ⟨s(u, c), (hinv.parent_spec c u hcu).2.1, by simp⟩), hcu⟩,
            heU⟩, rfl⟩
      have hΔ_eq : ∑ c ∈ C.filter (fun c ↦ s(u, c) ∈ U), (st.x s(u, c) - 3 / 8) = Δ := by
        rw [← Finset.sum_image (f := fun e' ↦ st.x e' - 3 / 8) (g := fun c ↦ s(u, c))
          (fun c₁ h1 c₂ h2 heq ↦
            hinj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 heq), himg]
      exact hΔ_eq
    rw [hsumU]
  have hcs_new : ∀ w, st_new.childSum w =
      if w = u then st.childSum u - Δ + x_uv else st.childSum w := by
    intro w
    rw [ForestMCMState.childSum_eq]
    dsimp only [st_new]
    by_cases hwu : w = u
    · subst hwu
      rw [ite_eq_left rfl]
      have hfilt : (activeVertsFinset (L ++ [s(w, v)])).filter
          (fun c ↦ Function.update st.parent v (some w) c = some w) =
          insert v ((activeVertsFinset L).filter (fun c ↦ st.parent c = some w)) := by
        ext c; simp only [Finset.mem_filter, mem_activeVertsFinset_iff, hact_new, Finset.mem_insert]
        constructor
        · rintro ⟨hc, hcw⟩
          by_cases hcv : c = v
          · exact Or.inl hcv
          · rw [Function.update_of_ne hcv] at hcw
            exact Or.inr ⟨hc.resolve_right hcv, hcw⟩
        · rintro (rfl | ⟨hcL, hcw⟩)
          · exact ⟨Or.inr rfl, by rw [Function.update_self]⟩
          · have hcv : c ≠ v := fun h ↦ hv (h ▸ hcL)
            exact ⟨Or.inl hcL, by rw [Function.update_of_ne hcv]; exact hcw⟩
      have hv_not : v ∉ (activeVertsFinset L).filter (fun c ↦ st.parent c = some w) := fun hm ↦
        hv (mem_activeVertsFinset_iff.mp (Finset.mem_filter.mp hm).1)
      rw [hfilt, Finset.sum_insert hv_not, Function.update_self]
      have hcongr : ∑ c ∈ (activeVertsFinset L).filter (fun c ↦ st.parent c = some w),
          Function.update x_disp s(w, v) x_uv s(w, c) =
          ∑ c ∈ (activeVertsFinset L).filter (fun c ↦ st.parent c = some w), x_disp s(w, c) := by
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        have hcv : c ≠ v := fun h ↦
          hv (h ▸ mem_activeVertsFinset_iff.mp (Finset.mem_filter.mp hc).1)
        have hne : s(w, c) ≠ s(w, v) := fun h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hcv h2
          · exact huv h1
        exact Function.update_of_ne hne x_uv x_disp
      rw [hcongr, hcs_disp_u]; ring
    · rw [ite_eq_right hwu, ForestMCMState.childSum_eq, hinv.edges_eq]
      refine Finset.sum_congr ?_ fun c hc ↦ ?_
      · ext c; simp only [Finset.mem_filter, mem_activeVertsFinset_iff, hact_new]
        constructor
        · rintro ⟨hc, hcw⟩
          have hcv : c ≠ v := fun h ↦ by
            subst h; rw [Function.update_self] at hcw; injection hcw with h; exact hwu h.symm
          rw [Function.update_of_ne hcv] at hcw
          exact ⟨hc.resolve_right hcv, hcw⟩
        · rintro ⟨hcL, hcw⟩
          have hcv : c ≠ v := fun h ↦ hv (h ▸ hcL)
          exact ⟨Or.inl hcL, by rw [Function.update_of_ne hcv]; exact hcw⟩
      · have hcw : st.parent c = some w := (Finset.mem_filter.mp hc).2
        have hwv : w ≠ v := fun h ↦ by
          subst h; rcases (hinv.parent_spec c w hcw).2.2.2.1 with h4 | h4 <;>
            rw [hvt_v] at h4 <;> simp at h4
        have hne_uv : s(w, c) ≠ s(u, v) := fun h ↦ by
          have hw : w ∈ s(u, v) := h ▸ by simp
          rw [Sym2.mem_iff] at hw; exact hw.elim hwu hwv
        rw [Function.update_of_ne hne_uv]
        have hnotU : s(w, c) ∉ U := fun hm ↦ by
          obtain ⟨c', heq, hc'u, _⟩ := hU_child s(w, c) hm
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact hwu h1
          · subst h1; subst h2; exact hinv.parent_asymm _ _ hc'u hcw
        dsimp only [x_disp]; rw [ite_eq_right hnotU]
  rw [hstep_eq]
  refine ⟨?_, by dsimp only [st_new]; rw [Function.update_self], fun e he ↦ ?_⟩
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      <;> dsimp only [st_new]
    · -- feasible
      refine ⟨fun e ↦ ?_, fun e he ↦ ?_, fun w ↦ ?_⟩
      · by_cases h : e = s(u, v)
        · rw [h, Function.update_self]; exact hxuv_nn
        · rw [Function.update_of_ne h]; exact hxdisp_nn e
      · have hne : e ≠ s(u, v) := fun h ↦ he (by simp [h])
        have hnotU : e ∉ U := fun hm ↦
          he (List.mem_append_left _ (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1))
        rw [Function.update_of_ne hne]; dsimp only [x_disp]; rw [ite_eq_right hnotU]
        exact hinv.feasible.zero_of_notMem e fun hm ↦ he (List.mem_append_left _ hm)
      · rw [hinc_new w]; split_ifs
        · exact le_rfl
        · exact hxuv_le1
        · exact (hinc_disp_le w).trans (hinv.feasible.incident_le_one w)
    · -- x_grid
      intro e; by_cases h : e = s(u, v)
      · rw [h, Function.update_self]; exact hxuv_grid
      · rw [Function.update_of_ne h]; exact hxdisp_grid e
    · -- α_grid
      intro w; by_cases h : w = u
      · rw [h, Function.update_self]; exact hαu_grid
      · rw [Function.update_of_ne h]; exact hinv.α_grid w
    · -- α_zero_inactive
      intro w hw
      have hwu : w ≠ u := fun h ↦ hw ((hact_new w).mpr (Or.inl (h ▸ hu_act)))
      rw [Function.update_of_ne hwu]
      exact hinv.α_zero_inactive w fun hm ↦ hw ((hact_new w).mpr (Or.inl hm))
    · -- β_zero_notMem
      intro e he; exact hinv.β_zero_notMem e fun hm ↦ he (List.mem_append_left _ hm)
    · -- vtype_inactive
      intro w; by_cases hwv : w = v
      · subst hwv; simp [hact_new]
      · rw [Function.update_of_ne hwv, hinv.vtype_inactive w, hact_new w]; simp [hwv]
    · -- vtype_isolated
      intro w; by_cases hwv : w = v
      · subst hwv; simp only [Function.update_self, reduceCtorEq, false_iff]
        rintro ⟨e, hwe, hi⟩
        have hiL := (isIsolatedEdge_append_grow_noniso hu_act hu_ni hv e).mp hi
        exact hv (mem_activeVerts_iff.mpr ⟨e, hiL.mem, hwe⟩)
      · rw [Function.update_of_ne hwv, hinv.vtype_isolated w]
        exact ⟨fun ⟨e, hwe, hiL⟩ ↦
            ⟨e, hwe, (isIsolatedEdge_append_grow_noniso hu_act hu_ni hv e).mpr hiL⟩,
          fun ⟨e, hwe, hi⟩ ↦ ⟨e, hwe, (isIsolatedEdge_append_grow_noniso hu_act hu_ni hv e).mp hi⟩⟩
    · -- iso_edge_x
      intro e hi
      have hiL := (isIsolatedEdge_append_grow_noniso hu_act hu_ni hv e).mp hi
      have hne : e ≠ s(u, v) := fun h ↦ he_notL (h ▸ hiL.mem)
      have hnotU : e ∉ U := fun hm ↦ by
        have h1 := (Finset.mem_filter.mp hm).2.1
        rw [(hinv.iso_edge_x e hiL).2.2] at h1; simp at h1
      rw [Function.update_of_ne hne, Function.update_of_ne hne]
      dsimp only [x_disp]; rw [ite_eq_right hnotU]
      exact hinv.iso_edge_x e hiL
    · -- iso_vert_props
      intro w hw
      have hwv : w ≠ v := fun h ↦ by subst h; simp at hw
      rw [Function.update_of_ne hwv] at hw
      have hwu : w ≠ u := fun h ↦ by rw [h, hu] at hw; simp at hw
      rw [Function.update_of_ne hwu, Function.update_of_ne hwv]
      exact hinv.iso_vert_props w hw
    · -- leaf_props
      intro w hw
      by_cases hwv : w = v
      · subst hwv
        refine ⟨by rw [Function.update_of_ne huv.symm]; exact hinv.α_zero_inactive w hv,
          hroot_v, u, by rw [Function.update_self], by simp, by rw [Function.update_self],
          fun e he hwe ↦ ?_⟩
        rcases List.mem_append.mp he with heL | heS
        · exact absurd (mem_activeVerts_iff.mpr ⟨e, heL, hwe⟩) hv
        · exact List.mem_singleton.mp heS
      · rw [Function.update_of_ne hwv] at hw
        have hwu : w ≠ u := fun h ↦ by rw [h, hu] at hw; simp at hw
        obtain ⟨h1, h2, q, hq1, hq2, hq3, hq4⟩ := hinv.leaf_props w hw
        have hne : s(q, w) ≠ s(u, v) := fun h ↦ he_notL (h ▸ hq2)
        refine ⟨by rw [Function.update_of_ne hwu]; exact h1, h2, q,
          by rw [Function.update_of_ne hwv]; exact hq1, List.mem_append_left _ hq2,
          by rw [Function.update_of_ne hne]; exact hq3, fun e he hwe ↦ ?_⟩
        rcases List.mem_append.mp he with heL | heS
        · exact hq4 e heL hwe
        · rw [List.mem_singleton.mp heS, Sym2.mem_iff] at hwe
          exact absurd hwe (by push Not; exact ⟨hwu, hwv⟩)
    · -- root_props
      intro r hr
      obtain ⟨h1, h2⟩ := hinv.root_props r hr
      have hrv : r ≠ v := fun h ↦ by subst h; rw [hvt_v] at h1; simp at h1
      rw [Function.update_of_ne hrv, Function.update_of_ne hrv]; exact ⟨h1, h2⟩
    · -- parent_spec
      intro c q hcq
      by_cases hcv : c = v
      · subst hcv; rw [Function.update_self] at hcq; injection hcq with h; subst h
        refine ⟨huv.symm, by simp, by rw [Function.update_self],
          Or.inl (by rw [Function.update_of_ne huv]; exact hu),
          by rw [Function.update_self]; simp, by rw [Function.update_self]; simp⟩
      · rw [Function.update_of_ne hcv] at hcq
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hinv.parent_spec c q hcq
        have hqv : q ≠ v := fun h ↦ by
          subst h; rcases h4 with h4 | h4 <;> rw [hvt_v] at h4 <;> simp at h4
        have hne : s(q, c) ≠ s(u, v) := fun h ↦ he_notL (h ▸ h2)
        rw [Function.update_of_ne hne, Function.update_of_ne hqv, Function.update_of_ne hcv]
        exact ⟨h1, List.mem_append_left _ h2, h3, h4, h5, h6⟩
    · -- parent_asymm
      intro x y hxy hyx
      by_cases hxv : x = v
      · subst hxv; rw [Function.update_self] at hxy; injection hxy with h; subst h
        rw [Function.update_of_ne huv] at hyx
        exact hv (mem_activeVerts_iff.mpr ⟨s(x, u), (hinv.parent_spec u x hyx).2.1, by simp⟩)
      · rw [Function.update_of_ne hxv] at hxy
        have hyv : y ≠ v := fun h ↦ by
          subst h; rcases (hinv.parent_spec x y hxy).2.2.2.1 with h4 | h4 <;>
            rw [hvt_v] at h4 <;> simp at h4
        rw [Function.update_of_ne hyv] at hyx
        exact hinv.parent_asymm x y hxy hyx
    · -- growing_edge_oriented
      intro e he hg
      by_cases h : e = s(u, v)
      · exact ⟨u, v, h, by rw [Function.update_self]⟩
      · rw [Function.update_of_ne h] at hg
        have heL : e ∈ L := (List.mem_append.mp he).resolve_right (by simpa using h)
        obtain ⟨par, ch, rfl, hpc⟩ := hinv.growing_edge_oriented e heL hg
        have hcv : ch ≠ v := fun h' ↦ by
          subst h'; exact (hinv.parent_spec ch par hpc).2.2.2.2.1 hvt_v
        exact ⟨par, ch, rfl, by rw [Function.update_of_ne hcv]; exact hpc⟩
    · -- merging_edge_props
      intro e he hg hni
      have hne : e ≠ s(u, v) := fun h ↦ by rw [h, Function.update_self] at hg; simp at hg
      rw [Function.update_of_ne hne] at hg
      have heL : e ∈ L := (List.mem_append.mp he).resolve_right (by simpa using hne)
      have hniL : ¬ IsIsolatedEdge L e := fun hi ↦
        hni ((isIsolatedEdge_append_grow_noniso hu_act hu_ni hv e).mpr hi)
      obtain ⟨x, y, rfl, hx, hy, hpos⟩ := hinv.merging_edge_props e heL hg hniL
      have hxv : x ≠ v := fun h ↦ by
        subst h; rcases hx with hx | hx <;> rw [hvt_v] at hx <;> simp at hx
      have hyv : y ≠ v := fun h ↦ by
        subst h; rcases hy with hy | hy <;> rw [hvt_v] at hy <;> simp at hy
      have hnotU : s(x, y) ∉ U := fun hm ↦ by
        have := (Finset.mem_filter.mp hm).2.1; rw [hg] at this; simp at this
      rw [Function.update_of_ne hne]; dsimp only [x_disp]; rw [ite_eq_right hnotU]
      exact ⟨x, y, rfl, by rw [Function.update_of_ne hxv]; exact hx,
        by rw [Function.update_of_ne hyv]; exact hy,
        fun hp ↦ by rw [Function.update_of_ne hxv, Function.update_of_ne hyv]; exact hpos hp⟩
    · -- nonroot_typeA_has_parent
      intro w hw hnr
      have hwv : w ≠ v := fun h ↦ by subst h; simp at hw
      rw [Function.update_of_ne hwv] at hw
      rw [Function.update_of_ne hwv]
      exact hinv.nonroot_typeA_has_parent w hw hnr
    · -- typeA_no_pos_merging
      intro w hw e he hwe hg
      have hne : e ≠ s(u, v) := fun h ↦ by rw [h, Function.update_self] at hg; simp at hg
      rw [Function.update_of_ne hne] at hg ⊢
      have heL : e ∈ L := (List.mem_append.mp he).resolve_right (by simpa using hne)
      have hwv : w ≠ v := fun h ↦ by subst h; simp at hw
      rw [Function.update_of_ne hwv] at hw
      have hnotU : e ∉ U := fun hm ↦ by
        have := (Finset.mem_filter.mp hm).2.1; rw [hg] at this; simp at this
      dsimp only [x_disp]; rw [ite_eq_right hnotU]
      exact hinv.typeA_no_pos_merging w hw e heL hwe hg
    · -- typeA_parent_only
      intro w hw
      have hwv : w ≠ v := fun h ↦ by subst h; simp at hw
      rw [Function.update_of_ne hwv] at hw
      have hcs := hcs_new w; dsimp only [st_new] at hcs
      by_cases hwu : w = u
      · subst hwu
        rw [Function.update_self, hcs, ite_eq_left rfl, hinv.typeA_parent_only w hw]; ring
      · rw [Function.update_of_ne hwu, hcs, ite_eq_right hwu]; exact hinv.typeA_parent_only w hw
    · -- typeA_inv
      intro w hw
      have hwv : w ≠ v := fun h ↦ by subst h; simp at hw
      rw [Function.update_of_ne hwv] at hw
      by_cases hwu : w = u
      · subst hwu; rw [Function.update_self]; exact ⟨by linarith, fun _ ↦ hαu_new_lb⟩
      · rw [Function.update_of_ne hwu]
        refine ⟨(hinv.typeA_inv w hw).1, fun ⟨c, hcw, hcl⟩ ↦ ?_⟩
        have hcv : c ≠ v := fun h ↦ by
          subst h; rw [Function.update_self] at hcw; injection hcw with h; exact hwu h.symm
        rw [Function.update_of_ne hcv] at hcw hcl
        exact (hinv.typeA_inv w hw).2 ⟨c, hcw, hcl⟩
    · -- unstable_spec
      intro c q hcq hxc
      by_cases hcv : c = v
      · subst hcv; rw [Function.update_self] at hcq; injection hcq with h; subst h
        rw [Function.update_self] at hxc
        refine ⟨by rw [Function.update_self], by rw [Function.update_of_ne huv]; exact hu, ?_⟩
        cases hrt : st.isRoot u with
        | true =>
          exfalso
          have hpnone := (hinv.root_props u hrt).2
          have hinc_u := incidentSum_typeA_eq hinv hu
          rw [hpnone] at hinc_u
          by_cases hUe : U = ∅
          · have hΔ0 : Δ = 0 := by simp [Δ, hUe]
            have hpo := hinv.typeA_parent_only u hu
            simp only [hrt, ↓reduceIte] at hpo
            have hαlb := (hinv.typeA_inv u hu).1
            linarith [hinc_disp_u]
          · obtain ⟨e', he'U⟩ := Finset.nonempty_iff_ne_empty.mpr hUe
            obtain ⟨c1, rfl, hc1u, _⟩ := hU_child e' he'U
            have hc1_4 : 4 / 8 ≤ st.x s(u, c1) := (Finset.mem_filter.mp he'U).2.2.2
            obtain ⟨_, _, hdisj⟩ := hinv.unstable_spec c1 u hc1u hc1_4
            rcases hdisj with ⟨_, hx4_1, c2, hne2, hc2u, hall, hc2case⟩ | ⟨hnr, _⟩
            · have hsub : ({c1, c2} : Finset V) ⊆
                  (activeVertsFinset L).filter (fun d ↦ st.parent d = some u) := by
                intro d hd
                rcases Finset.mem_insert.mp hd with rfl | hd'
                · exact Finset.mem_filter.mpr ⟨mem_activeVertsFinset_iff.mpr
                    (mem_activeVerts_iff.mpr ⟨s(u, d), (hinv.parent_spec d u hc1u).2.1,
                      by simp⟩), hc1u⟩
                · rw [Finset.mem_singleton.mp hd']
                  exact Finset.mem_filter.mpr ⟨mem_activeVertsFinset_iff.mpr
                    (mem_activeVerts_iff.mpr ⟨s(u, c2), (hinv.parent_spec c2 u hc2u).2.1,
                      by simp⟩), hc2u⟩
              have hpair : x_disp s(u, c1) + x_disp s(u, c2) ≤ st.childSum u - Δ := by
                rw [← hcs_disp_u]
                have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ ↦ hxdisp_nn s(u, d)
                rwa [Finset.sum_pair hne2.symm] at hle
              have hx1_3 : x_disp s(u, c1) = 3 / 8 := by dsimp only [x_disp]; rw [ite_eq_left he'U]
              have hx2_3 : x_disp s(u, c2) = 3 / 8 := by
                dsimp only [x_disp]
                split_ifs with hm2
                · rfl
                · rcases hc2case with ⟨_, h4⟩ | ⟨_, h3⟩
                  · exfalso; exact hm2 (Finset.mem_filter.mpr
                      ⟨List.mem_toFinset.mpr (hinv.parent_spec c2 u hc2u).2.1,
                       (hinv.parent_spec c2 u hc2u).2.2.1, by simp, by linarith⟩)
                  · exact h3
              linarith [hinc_disp_u]
            · rw [hrt] at hnr; simp at hnr
        | false =>
          right
          refine ⟨rfl, Or.inr ?_⟩
          have hcs := hcs_new u; dsimp only [st_new] at hcs
          rw [hcs, ite_eq_left rfl, Function.update_self]
          have hge38 : 3 / 8 ≤ st.childSum u - Δ := by
            by_cases hUe : U = ∅
            · have hΔ0 : Δ = 0 := by simp [Δ, hUe]
              have hpo := hinv.typeA_parent_only u hu
              simp only [hrt, Bool.false_eq_true, ↓reduceIte, sub_zero] at hpo
              linarith [(hinv.typeA_inv u hu).1]
            · obtain ⟨e', he'U⟩ := Finset.nonempty_iff_ne_empty.mpr hUe
              obtain ⟨c1, rfl, hc1u, _⟩ := hU_child e' he'U
              have hc1_mem : c1 ∈ (activeVertsFinset L).filter (fun d ↦ st.parent d = some u) :=
                Finset.mem_filter.mpr ⟨mem_activeVertsFinset_iff.mpr
                  (mem_activeVerts_iff.mpr ⟨s(u, c1), (hinv.parent_spec c1 u hc1u).2.1, by simp⟩),
                  hc1u⟩
              rw [← hcs_disp_u]
              have h1 := Finset.single_le_sum (f := fun d ↦ x_disp s(u, d))
                (fun d _ ↦ hxdisp_nn s(u, d)) hc1_mem
              have hx1_3 : x_disp s(u, c1) = 3 / 8 := by dsimp only [x_disp]; rw [ite_eq_left he'U]
              linarith
          linarith
      · rw [Function.update_of_ne hcv] at hcq
        have hne : s(q, c) ≠ s(u, v) := fun h ↦ he_notL (h ▸ (hinv.parent_spec c q hcq).2.1)
        rw [Function.update_of_ne hne] at hxc
        have hnotU : s(q, c) ∉ U := fun hm ↦ by
          dsimp only [x_disp] at hxc; rw [ite_eq_left hm] at hxc; linarith
        dsimp only [x_disp] at hxc; rw [ite_eq_right hnotU] at hxc
        have hqu : q ≠ u := fun h ↦ by
          subst h; exact hnotU (Finset.mem_filter.mpr
            ⟨List.mem_toFinset.mpr (hinv.parent_spec c q hcq).2.1,
             (hinv.parent_spec c q hcq).2.2.1, by simp, hxc⟩)
        have hqv : q ≠ v := fun h ↦ by
          subst h; rcases (hinv.parent_spec c q hcq).2.2.2.1 with h4 | h4 <;>
            rw [hvt_v] at h4 <;> simp at h4
        obtain ⟨hcl, hqA, hdisj⟩ := hinv.unstable_spec c q hcq hxc
        refine ⟨by rw [Function.update_of_ne hcv]; exact hcl,
          by rw [Function.update_of_ne hqv]; exact hqA, ?_⟩
        rcases hdisj with ⟨hr, hx4, c', hne', hc'q, hall, hc'case⟩ | ⟨hnr, hcase⟩
        · left
          have hc'v : c' ≠ v := fun h ↦ by
            subst h; exact (hinv.parent_spec c' q hc'q).2.2.2.2.1 hvt_v
          have hne'e : s(q, c') ≠ s(u, v) := fun h ↦
            he_notL (h ▸ (hinv.parent_spec c' q hc'q).2.1)
          have hnotU' : s(q, c') ∉ U := fun hm ↦ by
            obtain ⟨d, heq, hdu, _⟩ := hU_child s(q, c') hm
            rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
            · exact hqu h1
            · subst h1; subst h2; exact hinv.parent_asymm _ _ hdu hc'q
          refine ⟨hr,
            by rw [Function.update_of_ne hne]; dsimp only [x_disp]
               rw [ite_eq_right hnotU]; exact hx4,
            c', hne', by rw [Function.update_of_ne hc'v]; exact hc'q, fun d hdq ↦ ?_, ?_⟩
          · have hdv : d ≠ v := fun h ↦ by
              subst h; rw [Function.update_self] at hdq; injection hdq with h; exact hqu h.symm
            rw [Function.update_of_ne hdv] at hdq; exact hall d hdq
          · rw [Function.update_of_ne hc'v, Function.update_of_ne hne'e]
            dsimp only [x_disp]; rw [ite_eq_right hnotU']; exact hc'case
        · right
          have hcs := hcs_new q; dsimp only [st_new] at hcs
          rw [hcs, ite_eq_right hqu, Function.update_of_ne hne]
          dsimp only [x_disp]; rw [ite_eq_right hnotU]
          refine ⟨hnr, hcase.imp (fun hall d hdq ↦ ?_) id⟩
          have hdv : d ≠ v := fun h ↦ by
            subst h; rw [Function.update_self] at hdq; injection hdq with h; exact hqu h.symm
          rw [Function.update_of_ne hdv] at hdq; exact hall d hdq
    · -- typeB_inv
      intro w hw
      have hwv : w ≠ v := fun h ↦ by subst h; simp at hw
      rw [Function.update_of_ne hwv] at hw
      have hwu : w ≠ u := fun h ↦ by rw [h, hu] at hw; simp at hw
      rw [Function.update_of_ne hwu]
      obtain ⟨h1, h2, h3⟩ := hinv.typeB_inv w hw
      refine ⟨h1, fun e he hwe hg ↦ ?_, fun ⟨c, hcw⟩ ↦ ?_⟩
      · have hne : e ≠ s(u, v) := fun h ↦ by
          rw [h, Sym2.mem_iff] at hwe; exact hwe.elim hwu hwv
        have heL : e ∈ L := (List.mem_append.mp he).resolve_right (by simpa using hne)
        rw [Function.update_of_ne hne] at hg ⊢
        exact (hxdisp_le e).trans (h2 e heL hwe hg)
      · have hcv : c ≠ v := fun h ↦ by
          subst h; rw [Function.update_self] at hcw; injection hcw with h; exact hwu h.symm
        rw [Function.update_of_ne hcv] at hcw; exact h3 ⟨c, hcw⟩
    · -- β_spec
      intro e he
      rcases List.mem_append.mp he with heL | heS
      · rcases hinv.β_spec e heL with h0 | ⟨hb, hg, hni, hx, x, y, rfl, hxB, hyB⟩
        · exact Or.inl h0
        · right
          have hne : s(x, y) ≠ s(u, v) := fun h ↦ he_notL (h ▸ heL)
          have hnotU : s(x, y) ∉ U := fun hm ↦ by
            have := (Finset.mem_filter.mp hm).2.1; rw [hg] at this; simp at this
          have hxv : x ≠ v := fun h ↦ by subst h; rw [hvt_v] at hxB; simp at hxB
          have hyv : y ≠ v := fun h ↦ by subst h; rw [hvt_v] at hyB; simp at hyB
          rw [Function.update_of_ne hne, Function.update_of_ne hne]
          dsimp only [x_disp]; rw [ite_eq_right hnotU]
          refine ⟨hb, hg,
            fun hi ↦ hni ((isIsolatedEdge_append_grow_noniso hu_act hu_ni hv _).mp hi),
            hx, x, y, rfl,
            by rw [Function.update_of_ne hxv]; exact hxB,
            by rw [Function.update_of_ne hyv]; exact hyB⟩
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
      rw [Function.update_of_ne hwv] at hw
      have hwu : w ≠ u := fun h ↦ by rw [h, hu] at hw; simp at hw
      rw [Function.update_of_ne hwu, hinc_new w, ite_eq_right hwu, ite_eq_right hwv,
        hinc_disp_typeB w hw]
      rcases hinv.unsafe_spec w hw with hs | ⟨hα, hinc, e, heL, hwe, hb⟩
      · exact Or.inl hs
      · exact Or.inr ⟨hα, hinc, e, List.mem_append_left _ heL, hwe, hb⟩
    · -- reps_valid
      intro r hr
      obtain ⟨hrA, hrNI⟩ := hinv.reps_valid r hr
      have hrv : r ≠ v := fun h ↦ hv (h ▸ hrA)
      rw [Function.update_of_ne hrv]; exact ⟨(hact_new r).mpr (Or.inl hrA), hrNI⟩
    · -- reps_disj
      intro r₁ h1 r₂ h2 hne
      have h1v : r₁ ≠ v := fun h ↦ hv (h ▸ (hinv.reps_valid r₁ h1).1)
      have h2v : r₂ ≠ v := fun h ↦ hv (h ▸ (hinv.reps_valid r₂ h2).1)
      rw [reachable_append_new_leaf hv h1v h2v]; exact hinv.reps_disj r₁ h1 r₂ h2 hne
    · -- reps_cover
      intro w hw hni
      by_cases hwv : w = v
      · subst hwv
        obtain ⟨r, hr, hreach⟩ := hinv.reps_cover u hu_act (by rw [hu]; simp)
        have hrv : r ≠ w := fun h ↦ hv (h ▸ (hinv.reps_valid r hr).1)
        exact ⟨r, hr, (graphOfEdges_adj.mpr ⟨huv.symm, by simp [Sym2.eq_swap]⟩).reachable.trans
          ((reachable_append_new_leaf hv huv hrv).mpr hreach)⟩
      · have hwL : w ∈ activeVerts L := ((hact_new w).mp hw).resolve_right hwv
        rw [Function.update_of_ne hwv] at hni
        obtain ⟨r, hr, hreach⟩ := hinv.reps_cover w hwL hni
        have hrv : r ≠ v := fun h ↦ hv (h ▸ (hinv.reps_valid r hr).1)
        exact ⟨r, hr, (reachable_append_new_leaf hv hwv hrv).mpr hreach⟩
    · -- surplus
      have hactF : activeVertsFinset (L ++ [s(u, v)]) = insert v (activeVertsFinset L) := by
        ext w; simp [mem_activeVertsFinset_iff, hact_new, or_comm]
      have hisoF : isolatedEdgesFinset (L ++ [s(u, v)]) = isolatedEdgesFinset L := by
        ext e; simp [mem_isolatedEdgesFinset, isIsolatedEdge_append_grow_noniso hu_act hu_ni hv]
      have hu_in_act : u ∈ activeVertsFinset L := mem_activeVertsFinset_iff.mpr hu_act
      have hsum_α : ∑ w ∈ activeVertsFinset (L ++ [s(u, v)]),
          Function.update st.α u (st.α u - Δ + x_uv) w =
          (∑ w ∈ activeVertsFinset L, st.α w) - Δ + x_uv := by
        rw [hactF, Finset.sum_insert (by simp [mem_activeVertsFinset_iff, hv]),
          Function.update_of_ne huv.symm, hinv.α_zero_inactive v hv, zero_add]
        rw [← Finset.add_sum_erase _ _ hu_in_act, Function.update_self,
          ← Finset.add_sum_erase _ st.α hu_in_act]
        have hcongr : ∑ w ∈ (activeVertsFinset L).erase u,
            Function.update st.α u (st.α u - Δ + x_uv) w =
            ∑ w ∈ (activeVertsFinset L).erase u, st.α w :=
          Finset.sum_congr rfl fun w hw ↦ Function.update_of_ne (Finset.mem_erase.mp hw).1 _ _
        rw [hcongr]; ring
      have hsum_β : ∑ e ∈ (L ++ [s(u, v)]).toFinset, st.β e = ∑ e ∈ L.toFinset, st.β e := by
        rw [htoF, Finset.sum_insert (by simp [he_notL]), hinv.β_zero_notMem s(u, v) he_notL]
        ring
      have hfc : fracCard (L ++ [s(u, v)]) (Function.update x_disp s(u, v) x_uv) =
          fracCard L st.x - Δ + x_uv := by
        rw [fracCard_eq_sum, htoF, Finset.sum_insert (by simp [he_notL]), Function.update_self]
        have hcongr : ∑ e ∈ L.toFinset, Function.update x_disp s(u, v) x_uv e =
            fracCard L x_disp := by
          rw [fracCard_eq_sum]
          refine Finset.sum_congr rfl fun e he ↦
            Function.update_of_ne
              (fun h ↦ he_notL (by rw [← h]; exact List.mem_toFinset.mp he)) _ _
        rw [hcongr, hfc_disp]; ring
      rw [hsum_α, hsum_β, hisoF, hfc]; linarith [hinv.surplus]
    · -- dual_feas
      intro e he hni x y heq
      have hα_ge : ∀ w, st.α w ≤ Function.update st.α u (st.α u - Δ + x_uv) w := fun w ↦ by
        by_cases h : w = u
        · rw [h, Function.update_self]; linarith
        · rw [Function.update_of_ne h]
      by_cases h1 : e = s(u, v)
      · have hsym : s(x, y) = s(u, v) := heq.symm.trans h1
        have hβ0 : st.β e = 0 := hinv.β_zero_notMem e (h1 ▸ he_notL)
        rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [Function.update_self, Function.update_of_ne huv.symm, hinv.α_zero_inactive y hv, hβ0]
          linarith
        · rw [Function.update_self, Function.update_of_ne huv.symm, hinv.α_zero_inactive x hv, hβ0]
          linarith
      · have heL : e ∈ L := (List.mem_append.mp he).resolve_right (by simpa using h1)
        have hniL : ¬ IsIsolatedEdge L e := fun hi ↦
          hni ((isIsolatedEdge_append_grow_noniso hu_act hu_ni hv e).mpr hi)
        linarith [hinv.dual_feas e heL hniL x y heq, hα_ge x, hα_ge y]
  · have hne : e ≠ s(u, v) := fun h ↦ he_notL (h ▸ he)
    dsimp only [st_new]; rw [Function.update_of_ne hne]; exact hxdisp_le e

/-! ### Preservation of `stepGrowTypeB` (Algorithm 3: `prop:typeBstable`, `lem:growB_5/8`) -/

/-- Preservation of Algorithm 3 (`alg:FracMCMgotoB`, `main.tex:625-665`): proves Proposition
`prop:typeBstable` (`x(u, v) ≤ 3/8`), the preservation lemma at `main.tex:649-656`, and Lemma
`lem:growB_5/8` (`α(u) ≥ 5/8`). -/
theorem stepGrowTypeB_preserves [DecidableEq V] {L : List (Sym2 V)} {u v : V}
    (hL : IsForestArrival (L ++ [s(u, v)])) {st : ForestMCMState V} (hinv : ForestMCMInv L st)
    (hu : st.vtype u = .typeB) (hv : v ∉ activeVerts L) :
    ForestMCMInv (L ++ [s(u, v)]) (st.stepGrowTypeB u v) ∧
    (st.stepGrowTypeB u v).x s(u, v) ≤ 3 / 8 ∧
    5 / 8 ≤ (st.stepGrowTypeB u v).α u ∧
    (st.stepGrowTypeB u v).vtype v = .leaf ∧
    ∀ e ∈ L, (st.stepGrowTypeB u v).x e ≤ st.x e := by
  classical
  have huv : u ≠ v := hL.not_reachable_of_append_singleton.1
  have he_notL : s(u, v) ∉ L := hL.not_reachable_of_append_singleton.2.1
  have hu_act : u ∈ activeVerts L := by
    by_contra hna; have := (hinv.vtype_inactive u).mpr hna; rw [hu] at this; simp at this
  have hu_ni : ¬ ∃ e₀, u ∈ e₀ ∧ IsIsolatedEdge L e₀ := fun ⟨e₀, hue₀, hi₀⟩ ↦ by
    have := (hinv.vtype_isolated u).mpr ⟨e₀, hue₀, hi₀⟩; rw [hu] at this; simp at this
  have hvt_v : st.vtype v = .inactive := (hinv.vtype_inactive v).mpr hv
  have hroot_v : st.isRoot v = false := by
    cases h : st.isRoot v with
    | false => rfl
    | true => have := (hinv.root_props v h).1; rw [hvt_v] at this; simp at this
  set st₁ := st.makeSafeIfUnsafe u
  have hms : MakeSafeSpec ∅ u L st st₁ := makeSafeIfUnsafe_spec hinv.toExceptEmpty hu
  have hu1 : st₁.vtype u = .typeB := by rw [hms.vtype_eq, hu]
  have hαu_lb : 2 / 8 ≤ st₁.α u := (hms.typeB_inv u hu1).1
  set x_uv : ℝ := max (5 / 8 - st₁.α u) 0
  set st_new : ForestMCMState V :=
    { st₁ with
      edges := L ++ [s(u, v)]
      x := Function.update st₁.x s(u, v) x_uv
      α := Function.update st₁.α u (st₁.α u + x_uv)
      vtype := Function.update st₁.vtype v .leaf
      parent := Function.update st₁.parent v (some u)
      isGrowing := Function.update st₁.isGrowing s(u, v) true }
  have hstep_eq : st.stepGrowTypeB u v = st_new := by
    rw [ForestMCMState.stepGrowTypeB_eq]
    change { st₁ with
      edges := st₁.edges ++ [s(u, v)]
      x := Function.update st₁.x s(u, v) x_uv
      α := Function.update st₁.α u (st₁.α u + x_uv)
      vtype := Function.update st₁.vtype v .leaf
      parent := Function.update st₁.parent v (some u)
      isGrowing := Function.update st₁.isGrowing s(u, v) true } = st_new
    rw [hms.edges_eq]
  have hxuv_nn : 0 ≤ x_uv := le_max_right _ _
  have hxuv_le38 : x_uv ≤ 3 / 8 := max_le (by linarith) (by norm_num)
  have hαu_new_lb : 5 / 8 ≤ st₁.α u + x_uv := by
    have : 5 / 8 - st₁.α u ≤ x_uv := le_max_left _ _
    linarith
  have hxuv_grid : IsEighthGrid x_uv := by
    by_cases hle : st₁.α u ≤ 5 / 8
    · have : x_uv = 5 / 8 - st₁.α u := max_eq_left (by linarith)
      rw [this]
      exact isEighthGrid_sub (isEighthGrid_nat_div 5) (by rw [hms.α_eq]; exact hinv.α_grid u) hle
    · have : x_uv = 0 := max_eq_right (by linarith)
      rw [this]; exact isEighthGrid_zero
  have hinc_u_new : incidentSum L st₁.x u + x_uv ≤ 1 := by
    by_cases hle : st₁.α u ≤ 5 / 8
    · have : x_uv = 5 / 8 - st₁.α u := max_eq_left (by linarith)
      linarith [hms.safe_u]
    · have : x_uv = 0 := max_eq_right (by linarith)
      linarith [hms.feasible.incident_le_one u]
  have hact_new : ∀ w, w ∈ activeVerts (L ++ [s(u, v)]) ↔ w ∈ activeVerts L ∨ w = v := by
    intro w; simp only [mem_activeVerts_iff]
    constructor
    · rintro ⟨e, he, hwe⟩
      rcases List.mem_append.mp he with heL | heS
      · exact Or.inl ⟨e, heL, hwe⟩
      · rw [List.mem_singleton.mp heS, Sym2.mem_iff] at hwe
        rcases hwe with rfl | rfl
        · exact Or.inl (mem_activeVerts_iff.mp hu_act)
        · exact Or.inr rfl
    · rintro (⟨e, heL, hwe⟩ | rfl)
      · exact ⟨e, List.mem_append_left _ heL, hwe⟩
      · exact ⟨s(u, w), by simp, by simp⟩
  have htoF : (L ++ [s(u, v)]).toFinset = insert s(u, v) L.toFinset := by
    ext e; simp [or_comm]
  have hinc_new : ∀ w, incidentSum (L ++ [s(u, v)]) (Function.update st₁.x s(u, v) x_uv) w =
      if w = u then incidentSum L st₁.x u + x_uv
      else if w = v then x_uv else incidentSum L st₁.x w := by
    intro w
    rw [incidentSum_eq_sum, htoF, Finset.filter_insert]
    have hnot : s(u, v) ∉ L.toFinset.filter (w ∈ ·) := fun hm ↦
      he_notL (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hwu : w = u
    · subst hwu
      rw [ite_eq_left (by simp), ite_eq_left rfl, Finset.sum_insert hnot, Function.update_self]
      have hcongr : ∑ e ∈ L.toFinset.filter (w ∈ ·), Function.update st₁.x s(w, v) x_uv e =
          incidentSum L st₁.x w := by
        rw [incidentSum_eq_sum]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have hne : e ≠ s(w, v) := fun h ↦
          he_notL (h ▸ List.mem_toFinset.mp (Finset.mem_filter.mp he).1)
        exact Function.update_of_ne hne x_uv st₁.x
      rw [hcongr]; ring
    · rw [ite_eq_right hwu]
      by_cases hwv : w = v
      · subst hwv
        rw [ite_eq_left (by simp), ite_eq_left rfl, Finset.sum_insert hnot, Function.update_self]
        have hzero : ∑ e ∈ L.toFinset.filter (w ∈ ·), Function.update st₁.x s(u, w) x_uv e = 0 := by
          refine Finset.sum_eq_zero fun e he ↦ ?_
          exfalso; exact hv (mem_activeVerts_iff.mpr
            ⟨e, List.mem_toFinset.mp (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩)
        rw [hzero, add_zero]
      · have hnot_uv : w ∉ s(u, v) := by simp [Sym2.mem_iff, hwu, hwv]
        rw [ite_eq_right hnot_uv, ite_eq_right hwv, incidentSum_eq_sum]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have hne : e ≠ s(u, v) := fun h ↦
          he_notL (h ▸ List.mem_toFinset.mp (Finset.mem_filter.mp he).1)
        exact Function.update_of_ne hne x_uv st₁.x
  have hcs_other : ∀ w, w ≠ u → st_new.childSum w = st₁.childSum w := by
    intro w hwu
    rw [ForestMCMState.childSum_eq, ForestMCMState.childSum_eq]
    dsimp only [st_new]
    rw [hms.edges_eq]
    refine Finset.sum_congr ?_ fun c hc ↦ ?_
    · ext c; simp only [Finset.mem_filter, mem_activeVertsFinset_iff, hact_new]
      constructor
      · rintro ⟨hc, hcw⟩
        have hcv : c ≠ v := fun h ↦ by
          subst h; rw [Function.update_self] at hcw; injection hcw with h; exact hwu h.symm
        rw [Function.update_of_ne hcv] at hcw
        exact ⟨hc.resolve_right hcv, hcw⟩
      · rintro ⟨hcL, hcw⟩
        have hcv : c ≠ v := fun h ↦ hv (h ▸ hcL)
        exact ⟨Or.inl hcL, by rw [Function.update_of_ne hcv]; exact hcw⟩
    · have hcw : st₁.parent c = some w := (Finset.mem_filter.mp hc).2
      rw [hms.parent_eq] at hcw
      have hwv : w ≠ v := fun h ↦ by
        subst h; rcases (hinv.parent_spec c w hcw).2.2.2.1 with h4 | h4 <;>
          rw [hvt_v] at h4 <;> simp at h4
      have hne : s(w, c) ≠ s(u, v) := fun h ↦ by
        have hw : w ∈ s(u, v) := h ▸ by simp
        rw [Sym2.mem_iff] at hw; exact hw.elim hwu hwv
      exact Function.update_of_ne hne x_uv st₁.x
  rw [hstep_eq]
  refine ⟨?_, by dsimp only [st_new]; rw [Function.update_self]; exact hxuv_le38,
    by dsimp only [st_new]; rw [Function.update_self]; exact hαu_new_lb,
    by dsimp only [st_new]; rw [Function.update_self], fun e he ↦ ?_⟩
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      <;> dsimp only [st_new]
    · -- feasible
      refine ⟨fun e ↦ ?_, fun e he ↦ ?_, fun w ↦ ?_⟩
      · by_cases h : e = s(u, v)
        · rw [h, Function.update_self]; exact hxuv_nn
        · rw [Function.update_of_ne h]; exact hms.feasible.nonneg e
      · have hne : e ≠ s(u, v) := fun h ↦ he (by simp [h])
        rw [Function.update_of_ne hne]
        exact hms.feasible.zero_of_notMem e fun hm ↦ he (List.mem_append_left _ hm)
      · rw [hinc_new w]; split_ifs
        · exact hinc_u_new
        · linarith
        · exact hms.feasible.incident_le_one w
    · -- x_grid
      intro e; by_cases h : e = s(u, v)
      · rw [h, Function.update_self]; exact hxuv_grid
      · rw [Function.update_of_ne h]; exact hms.x_grid e
    · -- α_grid
      intro w; by_cases h : w = u
      · rw [h, Function.update_self]
        exact isEighthGrid_add (by rw [hms.α_eq]; exact hinv.α_grid u) hxuv_grid
      · rw [Function.update_of_ne h, hms.α_eq]; exact hinv.α_grid w
    · -- α_zero_inactive
      intro w hw
      have hwu : w ≠ u := fun h ↦ hw ((hact_new w).mpr (Or.inl (h ▸ hu_act)))
      rw [Function.update_of_ne hwu, hms.α_eq]
      exact hinv.α_zero_inactive w fun hm ↦ hw ((hact_new w).mpr (Or.inl hm))
    · -- β_zero_notMem
      intro e he; exact hms.β_zero_notMem e fun hm ↦ he (List.mem_append_left _ hm)
    · -- vtype_inactive
      intro w; by_cases hwv : w = v
      · subst hwv; simp [hact_new]
      · rw [Function.update_of_ne hwv, hms.vtype_eq, hinv.vtype_inactive w, hact_new w]; simp [hwv]
    · -- vtype_isolated
      intro w; by_cases hwv : w = v
      · subst hwv; simp only [Function.update_self, reduceCtorEq, false_iff]
        rintro ⟨e, hwe, hi⟩
        have hiL := (isIsolatedEdge_append_grow_noniso hu_act hu_ni hv e).mp hi
        exact hv (mem_activeVerts_iff.mpr ⟨e, hiL.mem, hwe⟩)
      · rw [Function.update_of_ne hwv, hms.vtype_eq, hinv.vtype_isolated w]
        exact ⟨fun ⟨e, hwe, hiL⟩ ↦
            ⟨e, hwe, (isIsolatedEdge_append_grow_noniso hu_act hu_ni hv e).mpr hiL⟩,
          fun ⟨e, hwe, hi⟩ ↦ ⟨e, hwe, (isIsolatedEdge_append_grow_noniso hu_act hu_ni hv e).mp hi⟩⟩
    · -- iso_edge_x
      intro e hi
      have hiL := (isIsolatedEdge_append_grow_noniso hu_act hu_ni hv e).mp hi
      have hne : e ≠ s(u, v) := fun h ↦ he_notL (h ▸ hiL.mem)
      rw [Function.update_of_ne hne, Function.update_of_ne hne]; exact hms.iso_edge_x e hiL
    · -- iso_vert_props
      intro w hw
      have hwv : w ≠ v := fun h ↦ by subst h; simp at hw
      rw [Function.update_of_ne hwv, hms.vtype_eq] at hw
      have hwu : w ≠ u := fun h ↦ by rw [h, hu] at hw; simp at hw
      rw [Function.update_of_ne hwu, Function.update_of_ne hwv, hms.α_eq, hms.parent_eq,
        hms.isRoot_eq]
      exact hinv.iso_vert_props w hw
    · -- leaf_props
      intro w hw
      by_cases hwv : w = v
      · subst hwv
        refine ⟨by rw [Function.update_of_ne huv.symm, hms.α_eq]; exact hinv.α_zero_inactive w hv,
          by rw [hms.isRoot_eq]; exact hroot_v, u, by rw [Function.update_self], by simp,
          by rw [Function.update_self], fun e he hwe ↦ ?_⟩
        rcases List.mem_append.mp he with heL | heS
        · exact absurd (mem_activeVerts_iff.mpr ⟨e, heL, hwe⟩) hv
        · exact List.mem_singleton.mp heS
      · rw [Function.update_of_ne hwv, hms.vtype_eq] at hw
        have hwu : w ≠ u := fun h ↦ by rw [h, hu] at hw; simp at hw
        obtain ⟨h1, h2, q, hq1, hq2, hq3, hq4⟩ := hinv.leaf_props w hw
        have hne : s(q, w) ≠ s(u, v) := fun h ↦ he_notL (h ▸ hq2)
        refine ⟨by rw [Function.update_of_ne hwu, hms.α_eq]; exact h1,
          by rw [hms.isRoot_eq]; exact h2, q,
          by rw [Function.update_of_ne hwv, hms.parent_eq]; exact hq1,
          List.mem_append_left _ hq2,
          by rw [Function.update_of_ne hne, hms.isGrowing_eq]; exact hq3, fun e he hwe ↦ ?_⟩
        rcases List.mem_append.mp he with heL | heS
        · exact hq4 e heL hwe
        · rw [List.mem_singleton.mp heS, Sym2.mem_iff] at hwe
          exact absurd hwe (by push Not; exact ⟨hwu, hwv⟩)
    · -- root_props
      intro r hr; rw [hms.isRoot_eq] at hr
      obtain ⟨h1, h2⟩ := hinv.root_props r hr
      have hrv : r ≠ v := fun h ↦ by subst h; rw [hvt_v] at h1; simp at h1
      rw [Function.update_of_ne hrv, Function.update_of_ne hrv, hms.vtype_eq, hms.parent_eq]
      exact ⟨h1, h2⟩
    · -- parent_spec
      intro c q hcq
      by_cases hcv : c = v
      · subst hcv; rw [Function.update_self] at hcq; injection hcq with h; subst h
        refine ⟨huv.symm, by simp, by rw [Function.update_self],
          Or.inr (by rw [Function.update_of_ne huv]; exact hu1),
          by rw [Function.update_self]; simp, by rw [Function.update_self]; simp⟩
      · rw [Function.update_of_ne hcv, hms.parent_eq] at hcq
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hinv.parent_spec c q hcq
        have hqv : q ≠ v := fun h ↦ by
          subst h; rcases h4 with h4 | h4 <;> rw [hvt_v] at h4 <;> simp at h4
        have hne : s(q, c) ≠ s(u, v) := fun h ↦ he_notL (h ▸ h2)
        rw [Function.update_of_ne hne, Function.update_of_ne hqv, Function.update_of_ne hcv,
          hms.isGrowing_eq, hms.vtype_eq]
        exact ⟨h1, List.mem_append_left _ h2, h3, h4, h5, h6⟩
    · -- parent_asymm
      intro x y hxy hyx
      by_cases hxv : x = v
      · subst hxv; rw [Function.update_self] at hxy; injection hxy with h; subst h
        rw [Function.update_of_ne huv, hms.parent_eq] at hyx
        exact hv (mem_activeVerts_iff.mpr ⟨s(x, u), (hinv.parent_spec u x hyx).2.1, by simp⟩)
      · rw [Function.update_of_ne hxv, hms.parent_eq] at hxy
        have hyv : y ≠ v := fun h ↦ by
          subst h; rcases (hinv.parent_spec x y hxy).2.2.2.1 with h4 | h4 <;>
            rw [hvt_v] at h4 <;> simp at h4
        rw [Function.update_of_ne hyv, hms.parent_eq] at hyx
        exact hinv.parent_asymm x y hxy hyx
    · -- growing_edge_oriented
      intro e he hg
      by_cases h : e = s(u, v)
      · exact ⟨u, v, h, by rw [Function.update_self]⟩
      · rw [Function.update_of_ne h, hms.isGrowing_eq] at hg
        have heL : e ∈ L := (List.mem_append.mp he).resolve_right (by simpa using h)
        obtain ⟨par, ch, rfl, hpc⟩ := hinv.growing_edge_oriented e heL hg
        have hcv : ch ≠ v := fun h' ↦ by
          subst h'; exact (hinv.parent_spec ch par hpc).2.2.2.2.1 hvt_v
        exact ⟨par, ch, rfl, by rw [Function.update_of_ne hcv, hms.parent_eq]; exact hpc⟩
    · -- merging_edge_props
      intro e he hg hni
      have hne : e ≠ s(u, v) := fun h ↦ by rw [h, Function.update_self] at hg; simp at hg
      rw [Function.update_of_ne hne] at hg
      have heL : e ∈ L := (List.mem_append.mp he).resolve_right (by simpa using hne)
      have hniL : ¬ IsIsolatedEdge L e := fun hi ↦
        hni ((isIsolatedEdge_append_grow_noniso hu_act hu_ni hv e).mpr hi)
      obtain ⟨x, y, rfl, hx, hy, hpos⟩ := hms.merging_edge_props e heL hg hniL
      have hxv : x ≠ v := fun h ↦ by
        subst h; rcases hx with hx | hx <;> rw [hms.vtype_eq, hvt_v] at hx <;> simp at hx
      have hyv : y ≠ v := fun h ↦ by
        subst h; rcases hy with hy | hy <;> rw [hms.vtype_eq, hvt_v] at hy <;> simp at hy
      rw [Function.update_of_ne hne]
      exact ⟨x, y, rfl, by rw [Function.update_of_ne hxv]; exact hx,
        by rw [Function.update_of_ne hyv]; exact hy,
        fun hp ↦ by rw [Function.update_of_ne hxv, Function.update_of_ne hyv]; exact hpos hp⟩
    · -- nonroot_typeA_has_parent
      intro w hw hnr
      have hwv : w ≠ v := fun h ↦ by subst h; simp at hw
      rw [Function.update_of_ne hwv, hms.vtype_eq] at hw
      rw [hms.isRoot_eq] at hnr
      rw [Function.update_of_ne hwv, hms.parent_eq]
      exact hinv.nonroot_typeA_has_parent w hw hnr
    · -- typeA_no_pos_merging
      intro w hw e he hwe hg
      have hne : e ≠ s(u, v) := fun h ↦ by rw [h, Function.update_self] at hg; simp at hg
      rw [Function.update_of_ne hne] at hg ⊢
      have heL : e ∈ L := (List.mem_append.mp he).resolve_right (by simpa using hne)
      have hwv : w ≠ v := fun h ↦ by subst h; simp at hw
      rw [Function.update_of_ne hwv] at hw
      exact hms.typeA_no_pos_merging w hw e heL hwe hg
    · -- typeA_parent_only
      intro w hw
      have hwv : w ≠ v := fun h ↦ by subst h; simp at hw
      rw [Function.update_of_ne hwv, hms.vtype_eq] at hw
      have hwu : w ≠ u := fun h ↦ by rw [h, hu] at hw; simp at hw
      have hcs := hcs_other w hwu; dsimp only [st_new] at hcs
      rw [hcs, Function.update_of_ne hwu, hms.α_eq, hms.childSum_eq w, hms.isRoot_eq]
      exact hinv.typeA_parent_only w hw
    · -- typeA_inv
      intro w hw
      have hwv : w ≠ v := fun h ↦ by subst h; simp at hw
      rw [Function.update_of_ne hwv, hms.vtype_eq] at hw
      have hwu : w ≠ u := fun h ↦ by rw [h, hu] at hw; simp at hw
      rw [Function.update_of_ne hwu, hms.α_eq]
      refine ⟨(hinv.typeA_inv w hw).1, fun ⟨c, hcw, hcl⟩ ↦ ?_⟩
      have hcv : c ≠ v := fun h ↦ by
        subst h; rw [Function.update_self] at hcw; injection hcw with h; exact hwu h.symm
      rw [Function.update_of_ne hcv, hms.parent_eq] at hcw
      rw [Function.update_of_ne hcv, hms.vtype_eq] at hcl
      exact (hinv.typeA_inv w hw).2 ⟨c, hcw, hcl⟩
    · -- unstable_spec
      intro c q hcq hxc
      by_cases hcv : c = v
      · subst hcv; rw [Function.update_self] at hcq; injection hcq with h; subst h
        rw [Function.update_self] at hxc; linarith
      · rw [Function.update_of_ne hcv] at hcq
        have hps := hinv.parent_spec c q (by rwa [← hms.parent_eq])
        have hne : s(q, c) ≠ s(u, v) := fun h ↦ he_notL (h ▸ hps.2.1)
        rw [Function.update_of_ne hne] at hxc
        obtain ⟨hcl, hqA, hdisj⟩ := hms.unstable_spec c q hcq hxc
        have hqv : q ≠ v := fun h ↦ by subst h; rw [hms.vtype_eq, hvt_v] at hqA; simp at hqA
        have hqu : q ≠ u := fun h ↦ by subst h; rw [hu1] at hqA; simp at hqA
        refine ⟨by rw [Function.update_of_ne hcv]; exact hcl,
          by rw [Function.update_of_ne hqv]; exact hqA, ?_⟩
        rcases hdisj with ⟨hr, hx4, c', hne', hc'q, hall, hc'case⟩ | ⟨hnr, hcase⟩
        · left
          have hps' := hinv.parent_spec c' q (by rwa [← hms.parent_eq])
          have hc'v : c' ≠ v := fun h ↦ by subst h; exact hps'.2.2.2.2.1 hvt_v
          have hne'e : s(q, c') ≠ s(u, v) := fun h ↦ he_notL (h ▸ hps'.2.1)
          refine ⟨hr, by rw [Function.update_of_ne hne]; exact hx4, c', hne',
            by rw [Function.update_of_ne hc'v]; exact hc'q, fun d hdq ↦ ?_, ?_⟩
          · have hdv : d ≠ v := fun h ↦ by
              subst h; rw [Function.update_self] at hdq; injection hdq with h; exact hqu h.symm
            rw [Function.update_of_ne hdv] at hdq; exact hall d hdq
          · rw [Function.update_of_ne hc'v, Function.update_of_ne hne'e]
            exact hc'case.imp id (fun ⟨hnl, hx3⟩ ↦ ⟨hnl.resolve_right (Finset.notMem_empty _), hx3⟩)
        · right
          have hcs := hcs_other q hqu; dsimp only [st_new] at hcs
          rw [hcs, Function.update_of_ne hne]
          refine ⟨hnr, hcase.imp (fun hall d hdq ↦ ?_) id⟩
          have hdv : d ≠ v := fun h ↦ by
            subst h; rw [Function.update_self] at hdq; injection hdq with h; exact hqu h.symm
          rw [Function.update_of_ne hdv] at hdq; exact hall d hdq
    · -- typeB_inv
      intro w hw
      have hwv : w ≠ v := fun h ↦ by subst h; simp at hw
      rw [Function.update_of_ne hwv] at hw
      by_cases hwu : w = u
      · subst hwu; rw [Function.update_self]
        refine ⟨by linarith, fun e he hwe hg ↦ ?_, fun _ ↦ hαu_new_lb⟩
        by_cases h : e = s(w, v)
        · rw [h, Function.update_self]; exact hxuv_le38
        · rw [Function.update_of_ne h] at hg ⊢
          have heL : e ∈ L := (List.mem_append.mp he).resolve_right (by simpa using h)
          exact (hms.typeB_inv w hw).2.1 e heL hwe hg
      · rw [Function.update_of_ne hwu]
        obtain ⟨h1, h2, h3⟩ := hms.typeB_inv w hw
        refine ⟨h1, fun e he hwe hg ↦ ?_, fun ⟨c, hcw⟩ ↦ ?_⟩
        · have hne : e ≠ s(u, v) := fun h ↦ by
            rw [h, Sym2.mem_iff] at hwe; exact hwe.elim hwu hwv
          have heL : e ∈ L := (List.mem_append.mp he).resolve_right (by simpa using hne)
          rw [Function.update_of_ne hne] at hg ⊢; exact h2 e heL hwe hg
        · have hcv : c ≠ v := fun h ↦ by
            subst h; rw [Function.update_self] at hcw; injection hcw with h; exact hwu h.symm
          rw [Function.update_of_ne hcv] at hcw; exact h3 ⟨c, hcw⟩
    · -- β_spec
      intro e he
      rcases List.mem_append.mp he with heL | heS
      · rcases hms.β_spec e heL with h0 | ⟨hb, hg, hni, hx, x, y, rfl, hxB, hyB⟩
        · exact Or.inl h0
        · right
          have hne : s(x, y) ≠ s(u, v) := fun h ↦ he_notL (h ▸ heL)
          have hxv : x ≠ v := fun h ↦ by subst h; rw [hms.vtype_eq, hvt_v] at hxB; simp at hxB
          have hyv : y ≠ v := fun h ↦ by subst h; rw [hms.vtype_eq, hvt_v] at hyB; simp at hyB
          rw [Function.update_of_ne hne, Function.update_of_ne hne]
          refine ⟨hb, hg,
            fun hi ↦ hni ((isIsolatedEdge_append_grow_noniso hu_act hu_ni hv _).mp hi),
            hx, x, y, rfl,
            by rw [Function.update_of_ne hxv]; exact hxB,
            by rw [Function.update_of_ne hyv]; exact hyB⟩
      · rw [List.mem_singleton.mp heS]; exact Or.inl (hms.β_zero_notMem s(u, v) he_notL)
    · -- β_disjoint
      intro e₁ h1 e₂ h2 hne hb1 hb2
      have h1L : e₁ ∈ L := (List.mem_append.mp h1).resolve_right fun h ↦ by
        rw [List.mem_singleton.mp h, hms.β_zero_notMem s(u, v) he_notL] at hb1; norm_num at hb1
      have h2L : e₂ ∈ L := (List.mem_append.mp h2).resolve_right fun h ↦ by
        rw [List.mem_singleton.mp h, hms.β_zero_notMem s(u, v) he_notL] at hb2; norm_num at hb2
      exact hms.β_disjoint e₁ h1L e₂ h2L hne hb1 hb2
    · -- unsafe_spec
      intro w hw
      have hwv : w ≠ v := fun h ↦ by subst h; simp at hw
      rw [Function.update_of_ne hwv] at hw
      by_cases hwu : w = u
      · subst hwu; rw [Function.update_self, hinc_new w, ite_eq_left rfl]
        left; linarith [hms.safe_u]
      · rw [Function.update_of_ne hwu, hinc_new w, ite_eq_right hwu, ite_eq_right hwv]
        rcases hms.unsafe_spec w hw with hs | ⟨hα, hinc, e, heL, hwe, hb⟩
        · exact Or.inl hs
        · exact Or.inr ⟨hα, hinc, e, List.mem_append_left _ heL, hwe, hb⟩
    · -- reps_valid
      intro r hr; rw [hms.reps_eq] at hr
      obtain ⟨hrA, hrNI⟩ := hinv.reps_valid r hr
      have hrv : r ≠ v := fun h ↦ hv (h ▸ hrA)
      rw [Function.update_of_ne hrv, hms.vtype_eq]; exact ⟨(hact_new r).mpr (Or.inl hrA), hrNI⟩
    · -- reps_disj
      intro r₁ h1 r₂ h2 hne; rw [hms.reps_eq] at h1 h2
      have h1v : r₁ ≠ v := fun h ↦ hv (h ▸ (hinv.reps_valid r₁ h1).1)
      have h2v : r₂ ≠ v := fun h ↦ hv (h ▸ (hinv.reps_valid r₂ h2).1)
      rw [reachable_append_new_leaf hv h1v h2v]; exact hinv.reps_disj r₁ h1 r₂ h2 hne
    · -- reps_cover
      intro w hw hni
      by_cases hwv : w = v
      · subst hwv
        obtain ⟨r, hr, hreach⟩ := hinv.reps_cover u hu_act (by rw [hu]; simp)
        have hrv : r ≠ w := fun h ↦ hv (h ▸ (hinv.reps_valid r hr).1)
        exact ⟨r, by rw [hms.reps_eq]; exact hr,
          (graphOfEdges_adj.mpr ⟨huv.symm, by simp [Sym2.eq_swap]⟩).reachable.trans
            ((reachable_append_new_leaf hv huv hrv).mpr hreach)⟩
      · have hwL : w ∈ activeVerts L := ((hact_new w).mp hw).resolve_right hwv
        rw [Function.update_of_ne hwv, hms.vtype_eq] at hni
        obtain ⟨r, hr, hreach⟩ := hinv.reps_cover w hwL hni
        have hrv : r ≠ v := fun h ↦ hv (h ▸ (hinv.reps_valid r hr).1)
        exact ⟨r, by rw [hms.reps_eq]; exact hr, (reachable_append_new_leaf hv hwv hrv).mpr hreach⟩
    · -- surplus
      have hactF : activeVertsFinset (L ++ [s(u, v)]) = insert v (activeVertsFinset L) := by
        ext w; simp [mem_activeVertsFinset_iff, hact_new, or_comm]
      have hisoF : isolatedEdgesFinset (L ++ [s(u, v)]) = isolatedEdgesFinset L := by
        ext e; simp [mem_isolatedEdgesFinset, isIsolatedEdge_append_grow_noniso hu_act hu_ni hv]
      have hu_in_act : u ∈ activeVertsFinset L := mem_activeVertsFinset_iff.mpr hu_act
      have hαv0 : st₁.α v = 0 := by rw [hms.α_eq]; exact hinv.α_zero_inactive v hv
      have hsum_α : ∑ w ∈ activeVertsFinset (L ++ [s(u, v)]),
          Function.update st₁.α u (st₁.α u + x_uv) w =
          (∑ w ∈ activeVertsFinset L, st₁.α w) + x_uv := by
        rw [hactF, Finset.sum_insert (by simp [mem_activeVertsFinset_iff, hv]),
          Function.update_of_ne huv.symm, hαv0, zero_add]
        rw [← Finset.add_sum_erase _ _ hu_in_act, Function.update_self,
          ← Finset.add_sum_erase _ st₁.α hu_in_act]
        have hcongr : ∑ w ∈ (activeVertsFinset L).erase u,
            Function.update st₁.α u (st₁.α u + x_uv) w =
            ∑ w ∈ (activeVertsFinset L).erase u, st₁.α w :=
          Finset.sum_congr rfl fun w hw ↦ Function.update_of_ne (Finset.mem_erase.mp hw).1 _ _
        rw [hcongr]; ring
      have hsum_β : ∑ e ∈ (L ++ [s(u, v)]).toFinset, st₁.β e = ∑ e ∈ L.toFinset, st₁.β e := by
        rw [htoF, Finset.sum_insert (by simp [he_notL]), hms.β_zero_notMem s(u, v) he_notL]
        ring
      have hfc : fracCard (L ++ [s(u, v)]) (Function.update st₁.x s(u, v) x_uv) =
          fracCard L st₁.x + x_uv := by
        rw [fracCard_eq_sum, fracCard_eq_sum, htoF, Finset.sum_insert (by simp [he_notL]),
          Function.update_self]
        have hcongr : ∑ e ∈ L.toFinset, Function.update st₁.x s(u, v) x_uv e =
            ∑ e ∈ L.toFinset, st₁.x e :=
          Finset.sum_congr rfl fun e he ↦
            Function.update_of_ne
              (fun h ↦ he_notL (by rw [← h]; exact List.mem_toFinset.mp he)) _ _
        rw [hcongr]; ring
      rw [hsum_α, hsum_β, hisoF, hfc]; linarith [hms.surplus]
    · -- dual_feas
      intro e he hni x y heq
      by_cases h1 : e = s(u, v)
      · have hsym : s(x, y) = s(u, v) := heq.symm.trans h1
        have hβ0 : st₁.β e = 0 := hms.β_zero_notMem e (h1 ▸ he_notL)
        have hαv0 : st₁.α v = 0 := by rw [hms.α_eq]; exact hinv.α_zero_inactive v hv
        rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [Function.update_self, Function.update_of_ne huv.symm, hαv0, hβ0]; linarith
        · rw [Function.update_self, Function.update_of_ne huv.symm, hαv0, hβ0]; linarith
      · have heL : e ∈ L := (List.mem_append.mp he).resolve_right (by simpa using h1)
        have hniL : ¬ IsIsolatedEdge L e := fun hi ↦
          hni ((isIsolatedEdge_append_grow_noniso hu_act hu_ni hv e).mpr hi)
        have hcred := hms.dual_feas_credit e heL hniL x y heq
          (Finset.notMem_empty x) (Finset.notMem_empty y)
        have hα_ge : ∀ w, st₁.α w ≤ Function.update st₁.α u (st₁.α u + x_uv) w := fun w ↦ by
          by_cases h : w = u
          · rw [h, Function.update_self]; linarith
          · rw [Function.update_of_ne h]
        by_cases huns : u ∈ e ∧ st.IsUnsafe u
        · rw [ite_eq_left huns] at hcred
          have hαu2 : st₁.α u = 2 / 8 := (hms.if_unsafe huns.2).1
          have hx38 : x_uv = 3 / 8 := by
            have : x_uv = 5 / 8 - st₁.α u := max_eq_left (by linarith)
            linarith
          have hxy : x = u ∨ y = u := by
            rw [heq, Sym2.mem_iff] at huns
            exact huns.1.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr h.symm)
          rcases hxy with rfl | rfl
          · rw [Function.update_self]; linarith [hα_ge y]
          · rw [Function.update_self]; linarith [hα_ge x]
        · rw [ite_eq_right huns] at hcred
          linarith [hα_ge x, hα_ge y]
  · have hne : e ≠ s(u, v) := fun h ↦ he_notL (h ▸ he)
    dsimp only [st_new]; rw [Function.update_of_ne hne]; exact hms.x_le e

/-! ### Unified Growing-Edge Preservation & Trivial Merges -/

theorem stepGrowing_preserves [DecidableEq V] {L : List (Sym2 V)} {u v : V}
    (hL : IsForestArrival (L ++ [s(u, v)])) {st : ForestMCMState V} (hinv : ForestMCMInv L st)
    (hu : u ∈ activeVerts L) (hv : v ∉ activeVerts L) :
    ForestMCMInv (L ++ [s(u, v)]) (st.stepGrowing u v) ∧
    (st.stepGrowing u v).vtype v = .leaf ∧
    ∀ e ∈ L, (st.stepGrowing u v).x e ≤ st.x e := by
  classical
  rw [ForestMCMState.stepGrowing_eq]
  cases htu : st.vtype u with
  | inactive => exact absurd hu ((hinv.vtype_inactive u).mp htu)
  | isolated =>
    obtain ⟨a, hau, haL, hiso, huniq⟩ := isolated_unique_neighbor hL.of_append_singleton hinv htu
    have hex : ∃ a', a' ≠ u ∧ s(a', u) ∈ st.edges := ⟨a, hau, hinv.edges_eq ▸ haL⟩
    rw [dite_eq_left hex]
    have hch_ne : hex.choose ≠ u := hex.choose_spec.1
    have hch_mem : s(hex.choose, u) ∈ L := hinv.edges_eq ▸ hex.choose_spec.2
    have hch_eq : hex.choose = a := huniq hex.choose hch_ne hch_mem
    rw [hch_eq]
    obtain ⟨h1, h2⟩ := stepGrowFromIsolated_preserves hL hinv hau hiso hv
    refine ⟨h1, ?_, h2⟩
    rw [ForestMCMState.stepGrowFromIsolated_eq]; dsimp only; rw [Function.update_self]
  | leaf =>
    obtain ⟨h1, h2⟩ := stepGrowLeaf_preserves hL hinv htu hv
    refine ⟨h1, ?_, h2⟩
    rw [ForestMCMState.stepGrowLeaf_eq]; dsimp only; rw [Function.update_self]
  | typeA => exact stepGrowTypeA_preserves hL hinv htu hv
  | typeB =>
    obtain ⟨h1, _, _, h4, h5⟩ := stepGrowTypeB_preserves hL hinv htu hv
    exact ⟨h1, h4, h5⟩

private theorem isForestArrival_of_perm {L₁ L₂ : List (Sym2 V)}
    (hL₂ : IsForestArrival L₂) (hp : L₁.Perm L₂) : IsForestArrival L₁ :=
  ⟨⟨hp.nodup_iff.mpr hL₂.simple.nodup, fun e he ↦ hL₂.simple.not_isDiag e (hp.subset he)⟩,
   hL₂.acyclic.anti (graphOfEdges_mono hp.subset)⟩

/-- Trivial merge (`main.tex:582`) of an isolated edge `s(a, u)` with a non-trivial tree at `v`. -/
theorem stepTrivialMerge1_preserves [DecidableEq V] {L : List (Sym2 V)} {u v a : V}
    (hL : IsForestArrival (L ++ [s(u, v)])) {st : ForestMCMState V} (hinv : ForestMCMInv L st)
    (hau : a ≠ u) (hiso : IsIsolatedEdge L s(a, u))
    (hv_act : v ∈ activeVerts L) (hv_ni : st.vtype v ≠ .isolated) :
    ForestMCMInv (L ++ [s(u, v)]) (st.stepTrivialMerge1 u v a) ∧
    ∀ e ∈ L, (st.stepTrivialMerge1 u v a).x e ≤ st.x e := by
  classical
  have hL_prev : IsForestArrival L := hL.of_append_singleton
  have hnd : L.Nodup := hL_prev.simple.nodup
  set L0 := L.erase s(a, u)
  have hperm_L : L.Perm (L0 ++ [s(a, u)]) :=
    (List.perm_cons_erase hiso.mem).trans (List.perm_append_singleton _ _).symm
  have hperm_2 : ((L0 ++ [s(v, u)]) ++ [s(u, a)]).Perm (L ++ [s(u, v)]) := by
    have h1 : ((L0 ++ [s(v, u)]) ++ [s(u, a)]).Perm ((L0 ++ [s(u, a)]) ++ [s(v, u)]) := by
      rw [List.append_assoc, List.append_assoc]
      exact List.Perm.append_left L0 (List.Perm.swap _ _ [])
    have h2 : (L0 ++ [s(u, a)]) ++ [s(v, u)] = (L0 ++ [s(a, u)]) ++ [s(u, v)] := by
      rw [Sym2.eq_swap (a := u) (b := a), Sym2.eq_swap (a := v) (b := u)]
    rw [h2] at h1
    exact h1.trans (hperm_L.symm.append_right _)
  have hL2 : IsForestArrival ((L0 ++ [s(v, u)]) ++ [s(u, a)]) :=
    isForestArrival_of_perm hL hperm_2
  have hL1 : IsForestArrival (L0 ++ [s(v, u)]) := hL2.of_append_singleton
  obtain ⟨_, hinv0, ha_not0, hu_not0⟩ := forestMCMInv_eraseIsolated hL_prev hinv hau hiso
  have hvu : v ≠ u := fun h ↦ hv_ni (h ▸ (hinv.vtype_isolated u).mpr ⟨s(a, u), by simp, hiso⟩)
  have hva : v ≠ a := fun h ↦ hv_ni (h ▸ (hinv.vtype_isolated a).mpr ⟨s(a, u), by simp, hiso⟩)
  have hv_act0 : v ∈ activeVerts L0 := by
    obtain ⟨e, heL, hve⟩ := mem_activeVerts_iff.mp hv_act
    have hne : e ≠ s(a, u) := fun h ↦ by
      rw [h, Sym2.mem_iff] at hve; exact hve.elim hva hvu
    exact mem_activeVerts_iff.mpr ⟨e, (List.mem_erase_of_ne hne).mpr heL, hve⟩
  have ha_not1 : a ∉ activeVerts (L0 ++ [s(v, u)]) := fun hm ↦ by
    obtain ⟨e, he1, hae⟩ := mem_activeVerts_iff.mp hm
    rcases List.mem_append.mp he1 with he0 | heS
    · exact ha_not0 (mem_activeVerts_iff.mpr ⟨e, he0, hae⟩)
    · rw [List.mem_singleton.mp heS, Sym2.mem_iff] at hae
      exact hae.elim hva.symm hau
  obtain ⟨hinv1, hvt1_u, hx1_le⟩ :=
    stepGrowing_preserves hL1 hinv0 hv_act0 hu_not0
  obtain ⟨hinv2, hx2_le⟩ := stepGrowLeaf_preserves hL2 hinv1 hvt1_u ha_not1
  have hinv_final : ForestMCMInv (L ++ [s(u, v)])
      { ((st.eraseIsolated a u).stepGrowing v u).stepGrowLeaf u a with edges := L ++ [s(u, v)] } :=
    forestMCMInv_perm hperm_2 hinv2
  rw [ForestMCMState.stepTrivialMerge1_eq, hinv.edges_eq]
  refine ⟨hinv_final, fun e heL ↦ ?_⟩
  dsimp only
  by_cases heau : e = s(a, u)
  · subst heau
    have h1 := (hinv.iso_edge_x s(a, u) hiso).1
    have hle1 : (((st.eraseIsolated a u).stepGrowing v u).stepGrowLeaf u a).x s(a, u) ≤ 1 := by
      have hinc := hinv_final.feasible.incident_le_one u
      rw [incidentSum_eq_sum] at hinc
      have hm : s(a, u) ∈ (L ++ [s(u, v)]).toFinset.filter (u ∈ ·) :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_append_left _ heL), by simp⟩
      have hsingle := Finset.single_le_sum
        (f := fun e' ↦ (((st.eraseIsolated a u).stepGrowing v u).stepGrowLeaf u a).x e')
        (fun e' _ ↦ hinv_final.feasible.nonneg e') hm
      linarith
    linarith
  · have he0 : e ∈ L0 := (List.mem_erase_of_ne heau).mpr heL
    have h2 := hx2_le e (List.mem_append_left _ he0)
    have h1 := hx1_le e he0
    have h0 : (st.eraseIsolated a u).x e = st.x e := by
      rw [ForestMCMState.eraseIsolated_eq]; dsimp only; exact Function.update_of_ne heau 0 st.x
    linarith

/-- Trivial merge (`main.tex:582`) of two isolated edges `s(a, u)` and `s(v, b)`. -/
theorem stepTrivialMerge2_preserves [DecidableEq V] {L : List (Sym2 V)} {u v a b : V}
    (hL : IsForestArrival (L ++ [s(u, v)])) {st : ForestMCMState V} (hinv : ForestMCMInv L st)
    (hau : a ≠ u) (hiso_u : IsIsolatedEdge L s(a, u))
    (hvb : v ≠ b) (hiso_v : IsIsolatedEdge L s(v, b)) :
    ForestMCMInv (L ++ [s(u, v)]) (st.stepTrivialMerge2 u v a b) ∧
    ∀ e ∈ L, (st.stepTrivialMerge2 u v a b).x e ≤ st.x e := by
  classical
  have hL_prev : IsForestArrival L := hL.of_append_singleton
  have hnd : L.Nodup := hL_prev.simple.nodup
  have hnr := hL.not_reachable_of_append_singleton
  have huv : u ≠ v := hnr.1
  have hne_iso : s(a, u) ≠ s(v, b) := fun h ↦ by
    have hreach : (graphOfEdges L).Reachable u v :=
      (graphOfEdges_adj.mpr ⟨huv, by
        have hv_in : v ∈ s(a, u) := h ▸ by simp
        rcases Sym2.mem_iff.mp hv_in with rfl | rfl
        · simpa [Sym2.eq_swap] using hiso_u.mem
        · exact absurd rfl huv⟩).reachable
    exact hnr.2.2 hreach
  set L0 := L.erase s(v, b)
  have hperm_L : L.Perm (L0 ++ [s(v, b)]) :=
    (List.perm_cons_erase hiso_v.mem).trans (List.perm_append_singleton _ _).symm
  have hperm_2 : ((L0 ++ [s(u, v)]) ++ [s(v, b)]).Perm (L ++ [s(u, v)]) := by
    have h1 : ((L0 ++ [s(u, v)]) ++ [s(v, b)]).Perm ((L0 ++ [s(v, b)]) ++ [s(u, v)]) := by
      rw [List.append_assoc, List.append_assoc]
      exact List.Perm.append_left L0 (List.Perm.swap _ _ [])
    exact h1.trans (hperm_L.symm.append_right _)
  have hL2 : IsForestArrival ((L0 ++ [s(u, v)]) ++ [s(v, b)]) :=
    isForestArrival_of_perm hL hperm_2
  have hL1 : IsForestArrival (L0 ++ [s(u, v)]) := hL2.of_append_singleton
  obtain ⟨_, hinv0, hv_not0, hb_not0⟩ := forestMCMInv_eraseIsolated hL_prev hinv hvb hiso_v
  have hbu : b ≠ u := fun h ↦ hiso_v.disjoint_other s(a, u) hiso_u.mem hne_iso b
    (by simp) (by rw [h]; simp)
  have hb_not1 : b ∉ activeVerts (L0 ++ [s(u, v)]) := fun hm ↦ by
    obtain ⟨e, he1, hbe⟩ := mem_activeVerts_iff.mp hm
    rcases List.mem_append.mp he1 with he0 | heS
    · exact hb_not0 (mem_activeVerts_iff.mpr ⟨e, he0, hbe⟩)
    · rw [List.mem_singleton.mp heS, Sym2.mem_iff] at hbe
      exact hbe.elim hbu hvb.symm
  have hiso_u0 : IsIsolatedEdge L0 s(a, u) :=
    ⟨(List.mem_erase_of_ne hne_iso).mpr hiso_u.mem,
     fun e' he' hne w hwe hwe' ↦
       hiso_u.disjoint_other e' (List.mem_of_mem_erase he') hne w hwe hwe'⟩
  obtain ⟨hinv1, hx1_le⟩ := stepGrowFromIsolated_preserves hL1 hinv0 hau hiso_u0 hv_not0
  have hvt1_v : ((st.eraseIsolated v b).stepGrowFromIsolated u v a).vtype v = .leaf := by
    rw [ForestMCMState.stepGrowFromIsolated_eq]; dsimp only; rw [Function.update_self]
  obtain ⟨hinv2, hx2_le⟩ := stepGrowLeaf_preserves hL2 hinv1 hvt1_v hb_not1
  have hinv_final : ForestMCMInv (L ++ [s(u, v)])
      { ((st.eraseIsolated v b).stepGrowFromIsolated u v a).stepGrowLeaf v b with
        edges := L ++ [s(u, v)] } :=
    forestMCMInv_perm hperm_2 hinv2
  rw [ForestMCMState.stepTrivialMerge2_eq, hinv.edges_eq]
  refine ⟨hinv_final, fun e heL ↦ ?_⟩
  dsimp only
  by_cases hevb : e = s(v, b)
  · subst hevb
    have h1 := (hinv.iso_edge_x s(v, b) hiso_v).1
    have hle1 :
        (((st.eraseIsolated v b).stepGrowFromIsolated u v a).stepGrowLeaf v b).x s(v, b) ≤ 1 := by
      have hinc := hinv_final.feasible.incident_le_one v
      rw [incidentSum_eq_sum] at hinc
      have hm : s(v, b) ∈ (L ++ [s(u, v)]).toFinset.filter (v ∈ ·) :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_append_left _ heL), by simp⟩
      have hsingle := Finset.single_le_sum
        (f := fun e' ↦ (((st.eraseIsolated v b).stepGrowFromIsolated u v a).stepGrowLeaf v b).x e')
        (fun e' _ ↦ hinv_final.feasible.nonneg e') hm
      linarith
    linarith
  · have he0 : e ∈ L0 := (List.mem_erase_of_ne hevb).mpr heL
    have h2 := hx2_le e (List.mem_append_left _ he0)
    have h1 := hx1_le e he0
    have h0 : (st.eraseIsolated v b).x e = st.x e := by
      rw [ForestMCMState.eraseIsolated_eq]; dsimp only; exact Function.update_of_ne hevb 0 st.x
    linarith

end ForestMCMGrowB

end Papers.arxiv_2410_21727

end
