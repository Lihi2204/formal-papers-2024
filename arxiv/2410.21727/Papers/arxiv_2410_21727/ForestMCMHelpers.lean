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

public import Papers.arxiv_2410_21727.ForestMCMDefs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Online MCM on Forests: Structural Helpers & Isolated-Edge Arrival

Helper lemmas for `ForestMCMInv` and preservation for isolated-edge arrival (`stepIsolated`,
Algorithm 2 Case 1) of Jiang–Zhang (`arXiv:2410.21727`).

## Main results

* `Papers.arxiv_2410_21727.incidentSum_leaf_eq` and
  `Papers.arxiv_2410_21727.incidentSum_typeA_eq`: exact vertex-load decompositions.
* `Papers.arxiv_2410_21727.isolated_unique_neighbor` and
  `Papers.arxiv_2410_21727.reachable_append_new_leaf`: graph-structural helpers for forest steps.
* `Papers.arxiv_2410_21727.stepIsolated_preserves`: Algorithm 2 Case 1 preservation.
-/

open scoped BigOperators

public section

namespace Papers.arxiv_2410_21727

section ForestMCMHelpers

variable {V : Type*}

/-! ### Structural and Summation Helpers -/

theorem incidentSum_leaf_eq [DecidableEq V] {L : List (Sym2 V)} {st : ForestMCMState V}
    (hinv : ForestMCMInv L st) {u p : V} (hu : st.vtype u = .leaf) (hpu : st.parent u = some p) :
    incidentSum L st.x u = st.x s(p, u) := by
  obtain ⟨_, _, p', hp', hmem, _, huniq⟩ := hinv.leaf_props u hu
  rw [hpu] at hp'; injection hp' with hEq; subst hEq
  rw [incidentSum_eq_sum]
  have hfilt : L.toFinset.filter (u ∈ ·) = {s(p, u)} := by
    ext e; simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_singleton]
    exact ⟨fun ⟨he, hue⟩ ↦ huniq e he hue, fun h ↦ by subst h; exact ⟨hmem, by simp⟩⟩
  rw [hfilt, Finset.sum_singleton]

theorem incidentSum_typeA_eq [DecidableEq V] {L : List (Sym2 V)} {st : ForestMCMState V}
    (hinv : ForestMCMInv L st) {u : V} (hu : st.vtype u = .typeA) :
    incidentSum L st.x u =
      st.childSum u + match st.parent u with | some p => st.x s(p, u) | none => 0 := by
  classical
  set C := (activeVertsFinset L).filter (fun c ↦ st.parent c = some u)
  have hcs : st.childSum u = ∑ c ∈ C, st.x s(u, c) := by
    rw [ForestMCMState.childSum_eq, hinv.edges_eq]
  have hinj : Set.InjOn (fun c : V ↦ s(u, c)) (C : Set V) := by
    intro c₁ h1 c₂ h2 heq
    have hp1 : st.parent c₁ = some u := (Finset.mem_filter.mp h1).2
    have hne1 : c₁ ≠ u := (hinv.parent_spec c₁ u hp1).1
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h2'⟩
    · exact h
    · exact absurd h2' hne1
  have hsubC : C.image (fun c ↦ s(u, c)) ⊆ L.toFinset.filter (u ∈ ·) := by
    intro e he
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp he
    have hpc : st.parent c = some u := (Finset.mem_filter.mp hc).2
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hinv.parent_spec c u hpc).2.1, by simp⟩
  have hchild_sum : ∑ e ∈ C.image (fun c ↦ s(u, c)), st.x e = st.childSum u := by
    rw [Finset.sum_image hinj, hcs]
  rw [incidentSum_eq_sum]
  cases hpu : st.parent u with
  | none =>
    rw [add_zero, ← hchild_sum]
    symm
    refine Finset.sum_subset hsubC fun e he hnot ↦ ?_
    have heL : e ∈ L := List.mem_toFinset.mp (Finset.mem_filter.mp he).1
    have hue : u ∈ e := (Finset.mem_filter.mp he).2
    cases hg : st.isGrowing e with
    | false => exact hinv.typeA_no_pos_merging u hu e heL hue hg
    | true =>
      obtain ⟨par, ch, rfl, hpc⟩ := hinv.growing_edge_oriented e heL hg
      rcases Sym2.mem_iff.mp hue with rfl | rfl
      · exfalso
        have hchC : ch ∈ C := Finset.mem_filter.mpr
          ⟨mem_activeVertsFinset_iff.mpr (mem_activeVerts_iff.mpr ⟨s(u, ch), heL, by simp⟩), hpc⟩
        exact hnot (Finset.mem_image.mpr ⟨ch, hchC, rfl⟩)
      · rw [hpu] at hpc; simp at hpc
  | some p =>
    have hpeL : s(p, u) ∈ L := (hinv.parent_spec u p hpu).2.1
    have hp_notC : s(p, u) ∉ C.image (fun c ↦ s(u, c)) := by
      intro hm
      obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp hm
      have hpc : st.parent c = some u := (Finset.mem_filter.mp hc).2
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact (hinv.parent_spec u p hpu).1 h1
      · subst h2; exact hinv.parent_asymm u c hpu hpc
    have hsubP : insert s(p, u) (C.image (fun c ↦ s(u, c))) ⊆ L.toFinset.filter (u ∈ ·) :=
      Finset.insert_subset_iff.mpr
        ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hpeL, by simp⟩, hsubC⟩
    have hsumP : ∑ e ∈ insert s(p, u) (C.image (fun c ↦ s(u, c))), st.x e =
        st.childSum u + st.x s(p, u) := by
      rw [Finset.sum_insert hp_notC, hchild_sum, add_comm]
    rw [← hsumP]
    symm
    refine Finset.sum_subset hsubP fun e he hnot ↦ ?_
    have heL : e ∈ L := List.mem_toFinset.mp (Finset.mem_filter.mp he).1
    have hue : u ∈ e := (Finset.mem_filter.mp he).2
    cases hg : st.isGrowing e with
    | false => exact hinv.typeA_no_pos_merging u hu e heL hue hg
    | true =>
      obtain ⟨par, ch, rfl, hpc⟩ := hinv.growing_edge_oriented e heL hg
      rcases Sym2.mem_iff.mp hue with rfl | rfl
      · exfalso
        have hchC : ch ∈ C := Finset.mem_filter.mpr
          ⟨mem_activeVertsFinset_iff.mpr (mem_activeVerts_iff.mpr ⟨s(u, ch), heL, by simp⟩), hpc⟩
        exact hnot (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨ch, hchC, rfl⟩))
      · exfalso
        rw [hpu] at hpc; injection hpc with hEq; subst hEq
        exact hnot (Finset.mem_insert_self _ _)

theorem isolated_unique_neighbor [DecidableEq V] {L : List (Sym2 V)}
    (hL : IsForestArrival L) {st : ForestMCMState V} (hinv : ForestMCMInv L st)
    {u : V} (hu : st.vtype u = .isolated) :
    ∃ a, a ≠ u ∧ s(a, u) ∈ L ∧ IsIsolatedEdge L s(a, u) ∧
      ∀ b, b ≠ u → s(b, u) ∈ L → b = a := by
  obtain ⟨e, hue, hiso⟩ := (hinv.vtype_isolated u).mp hu
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : x ≠ y := by simpa [Sym2.mk_isDiag_iff] using hL.simple.not_isDiag s(x, y) hiso.mem
    rcases Sym2.mem_iff.mp hue with rfl | rfl
    · refine ⟨y, hxy.symm, by simpa [Sym2.eq_swap] using hiso.mem,
        by simpa [Sym2.eq_swap] using hiso, fun b _ hbu ↦ ?_⟩
      by_contra hne
      have hene : s(b, u) ≠ s(u, y) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hxy h2
        · exact hne h1
      exact hiso.disjoint_other s(b, u) hbu hene u (by simp) (by simp)
    · refine ⟨x, hxy, hiso.mem, hiso, fun b _ hbu ↦ ?_⟩
      by_contra hne
      have hene : s(b, u) ≠ s(x, u) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hne h1
        · exact hxy h2.symm
      exact hiso.disjoint_other s(b, u) hbu hene u (by simp) (by simp)

theorem isIsolatedEdge_append_isolated {L : List (Sym2 V)} {u v : V}
    (hu : u ∉ activeVerts L) (hv : v ∉ activeVerts L) (e : Sym2 V) :
    IsIsolatedEdge (L ++ [s(u, v)]) e ↔ e = s(u, v) ∨ IsIsolatedEdge L e := by
  constructor
  · intro hi
    rcases List.mem_append.mp hi.mem with heL | heS
    · right
      exact ⟨heL, fun e' he' hne w hwe ↦
        hi.disjoint_other e' (List.mem_append_left _ he') hne w hwe⟩
    · exact Or.inl (List.mem_singleton.mp heS)
  · rintro (rfl | hi)
    · refine ⟨by simp, fun e' he' hne w hwe hwe' ↦ ?_⟩
      rcases List.mem_append.mp he' with he'L | he'S
      · rcases Sym2.mem_iff.mp hwe with rfl | rfl
        · exact hu (mem_activeVerts_iff.mpr ⟨e', he'L, hwe'⟩)
        · exact hv (mem_activeVerts_iff.mpr ⟨e', he'L, hwe'⟩)
      · exact hne (List.mem_singleton.mp he'S)
    · refine ⟨List.mem_append_left _ hi.mem, fun e' he' hne w hwe hwe' ↦ ?_⟩
      rcases List.mem_append.mp he' with he'L | he'S
      · exact hi.disjoint_other e' he'L hne w hwe hwe'
      · rw [List.mem_singleton.mp he'S, Sym2.mem_iff] at hwe'
        rcases hwe' with rfl | rfl
        · exact hu (mem_activeVerts_iff.mpr ⟨e, hi.mem, hwe⟩)
        · exact hv (mem_activeVerts_iff.mpr ⟨e, hi.mem, hwe⟩)

theorem isIsolatedEdge_append_grow_from_iso {L : List (Sym2 V)} {u v a : V}
    (hv : v ∉ activeVerts L) (hiso : IsIsolatedEdge L s(a, u)) (e : Sym2 V) :
    IsIsolatedEdge (L ++ [s(u, v)]) e ↔ IsIsolatedEdge L e ∧ e ≠ s(a, u) := by
  have he_ne : s(u, v) ≠ s(a, u) := fun h ↦
    hv (mem_activeVerts_iff.mpr ⟨s(a, u), hiso.mem, by rw [← h]; simp⟩)
  constructor
  · intro hi
    rcases List.mem_append.mp hi.mem with heL | heS
    · have hne : e ≠ s(a, u) := fun h ↦ by
        subst h
        exact hi.disjoint_other s(u, v) (by simp) he_ne u (by simp) (by simp)
      exact ⟨⟨heL, fun e' he' hne' w hwe ↦
        hi.disjoint_other e' (List.mem_append_left _ he') hne' w hwe⟩, hne⟩
    · exfalso
      rw [List.mem_singleton.mp heS] at hi
      exact hi.disjoint_other s(a, u) (List.mem_append_left _ hiso.mem) he_ne.symm u
        (by simp) (by simp)
  · rintro ⟨hi, hne⟩
    refine ⟨List.mem_append_left _ hi.mem, fun e' he' hne' w hwe hwe' ↦ ?_⟩
    rcases List.mem_append.mp he' with he'L | he'S
    · exact hi.disjoint_other e' he'L hne' w hwe hwe'
    · rw [List.mem_singleton.mp he'S, Sym2.mem_iff] at hwe'
      rcases hwe' with rfl | rfl
      · exact hiso.disjoint_other e hi.mem hne w (by simp) hwe
      · exact hv (mem_activeVerts_iff.mpr ⟨e, hi.mem, hwe⟩)

theorem isIsolatedEdge_append_grow_noniso {L : List (Sym2 V)} {u v : V}
    (hu_act : u ∈ activeVerts L) (hu_ni : ¬ ∃ e₀, u ∈ e₀ ∧ IsIsolatedEdge L e₀)
    (hv : v ∉ activeVerts L) (e : Sym2 V) :
    IsIsolatedEdge (L ++ [s(u, v)]) e ↔ IsIsolatedEdge L e := by
  constructor
  · intro hi
    rcases List.mem_append.mp hi.mem with heL | heS
    · exact ⟨heL, fun e' he' hne w hwe ↦
        hi.disjoint_other e' (List.mem_append_left _ he') hne w hwe⟩
    · exfalso
      rw [List.mem_singleton.mp heS] at hi
      obtain ⟨e₀, he₀, hue₀⟩ := mem_activeVerts_iff.mp hu_act
      have hne : e₀ ≠ s(u, v) := fun h ↦
        hv (mem_activeVerts_iff.mpr ⟨e₀, he₀, by rw [h]; simp⟩)
      exact hi.disjoint_other e₀ (List.mem_append_left _ he₀) hne u (by simp) hue₀
  · intro hi
    have hu_not : u ∉ e := fun hue ↦ hu_ni ⟨e, hue, hi⟩
    refine ⟨List.mem_append_left _ hi.mem, fun e' he' hne w hwe hwe' ↦ ?_⟩
    rcases List.mem_append.mp he' with he'L | he'S
    · exact hi.disjoint_other e' he'L hne w hwe hwe'
    · rw [List.mem_singleton.mp he'S, Sym2.mem_iff] at hwe'
      rcases hwe' with rfl | rfl
      · exact hu_not hwe
      · exact hv (mem_activeVerts_iff.mpr ⟨e, hi.mem, hwe⟩)

theorem reachable_append_new_leaf {L : List (Sym2 V)} {u v : V}
    (hv : v ∉ activeVerts L) {x y : V} (hx : x ≠ v) (hy : y ≠ v) :
    (graphOfEdges (L ++ [s(u, v)])).Reachable x y ↔ (graphOfEdges L).Reachable x y := by
  classical
  constructor
  · intro hr
    obtain ⟨p⟩ := hr
    have hsimple := p.toPath
    have hnotv : ∀ w ∈ hsimple.1.support, w ≠ v := by
      intro w hw hEq
      subst hEq
      have haux : ∀ {a b : V} (q : (graphOfEdges (L ++ [s(u, w)])).Walk a b),
          q.IsPath → a ≠ w → b ≠ w → w ∉ q.support := by
        intro a b q hq
        induction q with
        | nil => intro ha _ hm; simp at hm; exact ha hm.symm
        | @cons a c b hadj rest ih =>
          intro ha hb hm
          have hnd := hq.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd hm
          rcases hm with rfl | hm'
          · exact ha rfl
          · by_cases hcw : c = w
            · subst hcw
              cases rest with
              | nil => exact hb rfl
              | @cons _ d _ hadj2 rest2 =>
                have hadj_v : ∀ z, (graphOfEdges (L ++ [s(u, c)])).Adj c z → z = u := by
                  intro z hz; rw [graphOfEdges_adj] at hz
                  rcases List.mem_append.mp hz.2 with hzL | hzS
                  · exact absurd (mem_activeVerts_iff.mpr ⟨s(c, z), hzL, by simp⟩) hv
                  · have hsym := List.mem_singleton.mp hzS
                    rcases Sym2.eq_iff.mp hsym with ⟨_, h2⟩ | ⟨_, h2⟩
                    · exact absurd h2.symm hz.1
                    · exact h2
                have ha_u : a = u := hadj_v a hadj.symm
                have hd_u : d = u := hadj_v d hadj2
                have ha_mem : a ∈ (SimpleGraph.Walk.cons hadj2 rest2).support := by
                  rw [ha_u.trans hd_u.symm]; simp
                exact hnd.1 ha_mem
            · exact ih hq.of_cons hcw hb hm'
      exact haux hsimple.1 hsimple.2 hx hy hw
    have hlift : ∀ {a b : V} (q : (graphOfEdges (L ++ [s(u, v)])).Walk a b),
        (∀ w ∈ q.support, w ≠ v) → (graphOfEdges L).Reachable a b := by
      intro a b q
      induction q with
      | nil => intro _; exact SimpleGraph.Reachable.refl _
      | @cons a c b hadj rest ih =>
        intro hnv
        have ha : a ≠ v := hnv a (by simp)
        have hc : c ≠ v := hnv c (by simp)
        have hadjL : (graphOfEdges L).Adj a c := by
          rw [graphOfEdges_adj] at hadj ⊢
          refine ⟨hadj.1, ?_⟩
          rcases List.mem_append.mp hadj.2 with h | h
          · exact h
          · exfalso
            have hv_in : v ∈ s(a, c) := (List.mem_singleton.mp h) ▸ by simp
            rw [Sym2.mem_iff] at hv_in; exact hv_in.elim ha.symm hc.symm
        exact hadjL.reachable.trans (ih fun w hw ↦ hnv w (by simp [hw]))
    exact hlift hsimple.1 hnotv
  · exact SimpleGraph.Reachable.mono (graphOfEdges_mono fun e he ↦ List.mem_append_left _ he)

/-! ### Preservation of `stepIsolated` (Algorithm 2 Case 1) -/

theorem stepIsolated_preserves [DecidableEq V] {L : List (Sym2 V)} {u v : V}
    (hL : IsForestArrival (L ++ [s(u, v)])) {st : ForestMCMState V} (hinv : ForestMCMInv L st)
    (hu : u ∉ activeVerts L) (hv : v ∉ activeVerts L) :
    ForestMCMInv (L ++ [s(u, v)]) (st.stepIsolated u v) ∧
    ∀ e ∈ L, (st.stepIsolated u v).x e ≤ st.x e := by
  classical
  have huv : u ≠ v := hL.not_reachable_of_append_singleton.1
  have he_notL : s(u, v) ∉ L := hL.not_reachable_of_append_singleton.2.1
  have hact_new : ∀ w, w ∈ activeVerts (L ++ [s(u, v)]) ↔ w ∈ activeVerts L ∨ w = u ∨ w = v := by
    intro w
    simp [mem_activeVerts_iff, Sym2.mem_iff]
  have hvt_u : st.vtype u = .inactive := (hinv.vtype_inactive u).mpr hu
  have hvt_v : st.vtype v = .inactive := (hinv.vtype_inactive v).mpr hv
  have htoF : (L ++ [s(u, v)]).toFinset = insert s(u, v) L.toFinset := by
    ext e; simp [or_comm]
  have hinc_new : ∀ w, incidentSum (L ++ [s(u, v)]) (Function.update st.x s(u, v) 1) w =
      if w = u ∨ w = v then 1 else incidentSum L st.x w := by
    intro w
    rw [incidentSum_eq_sum, htoF, Finset.filter_insert]
    by_cases hw : w ∈ s(u, v)
    · have hwu : w = u ∨ w = v := Sym2.mem_iff.mp hw
      rw [ite_eq_left hw, ite_eq_left hwu]
      have hnot : s(u, v) ∉ L.toFinset.filter (w ∈ ·) := fun hm ↦
        he_notL (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
      rw [Finset.sum_insert hnot, Function.update_self]
      have hzero : ∑ e ∈ L.toFinset.filter (w ∈ ·), Function.update st.x s(u, v) 1 e = 0 := by
        refine Finset.sum_eq_zero fun e he ↦ ?_
        exfalso
        have heL := List.mem_toFinset.mp (Finset.mem_filter.mp he).1
        have hwe := (Finset.mem_filter.mp he).2
        rcases hwu with rfl | rfl
        · exact hu (mem_activeVerts_iff.mpr ⟨e, heL, hwe⟩)
        · exact hv (mem_activeVerts_iff.mpr ⟨e, heL, hwe⟩)
      rw [hzero, add_zero]
    · have hwu : ¬ (w = u ∨ w = v) := fun h ↦ hw (Sym2.mem_iff.mpr h)
      rw [ite_eq_right hw, ite_eq_right hwu, incidentSum_eq_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hne : e ≠ s(u, v) := fun h ↦
        he_notL (h ▸ List.mem_toFinset.mp (Finset.mem_filter.mp he).1)
      exact Function.update_of_ne hne 1 st.x
  have hpar_none : st.parent u = none ∧ st.parent v = none := by
    constructor
    · cases h : st.parent u with
      | none => rfl
      | some p => exact absurd hvt_u (hinv.parent_spec u p h).2.2.2.2.1
    · cases h : st.parent v with
      | none => rfl
      | some p => exact absurd hvt_v (hinv.parent_spec v p h).2.2.2.2.1
  have hcs_eq : ∀ w, w ≠ u → w ≠ v → (st.stepIsolated u v).childSum w = st.childSum w := by
    intro w hwu hwv
    rw [ForestMCMState.childSum_eq, ForestMCMState.childSum_eq, ForestMCMState.stepIsolated_eq,
      hinv.edges_eq]
    dsimp only
    refine Finset.sum_congr ?_ fun c _ ↦ ?_
    · ext c
      change c ∈ (activeVertsFinset (L ++ [s(u, v)])).filter (fun c ↦ st.parent c = some w) ↔
        c ∈ (activeVertsFinset L).filter (fun c ↦ st.parent c = some w)
      simp only [Finset.mem_filter, mem_activeVertsFinset_iff, hact_new]
      constructor
      · rintro ⟨hcL | rfl | rfl, hcw⟩
        · exact ⟨hcL, hcw⟩
        · rw [hpar_none.1] at hcw; simp at hcw
        · rw [hpar_none.2] at hcw; simp at hcw
      · rintro ⟨hcL, hcw⟩; exact ⟨Or.inl hcL, hcw⟩
    · have hne : s(w, c) ≠ s(u, v) := fun h ↦ by
        have hw : w ∈ s(u, v) := h ▸ by simp
        rw [Sym2.mem_iff] at hw; exact hw.elim hwu hwv
      exact Function.update_of_ne hne 1 st.x
  have hreach_old : ∀ x y, x ≠ u → x ≠ v →
      ((graphOfEdges (L ++ [s(u, v)])).Reachable x y ↔ (graphOfEdges L).Reachable x y) := by
    intro x y hxu hxv
    constructor
    · intro hr; obtain ⟨p⟩ := hr
      have hwalk : ∀ {a b : V} (q : (graphOfEdges (L ++ [s(u, v)])).Walk a b),
          a ≠ u → a ≠ v → (graphOfEdges L).Reachable a b := by
        intro a b q
        induction q with
        | nil => intro _ _; exact SimpleGraph.Reachable.refl _
        | @cons a c b hadj rest ih =>
          intro hau hav
          rw [graphOfEdges_adj] at hadj
          have hne : s(a, c) ≠ s(u, v) := fun h ↦ by
            have ha : a ∈ s(u, v) := h ▸ by simp
            rw [Sym2.mem_iff] at ha; exact ha.elim hau hav
          have hacL : s(a, c) ∈ L := (List.mem_append.mp hadj.2).resolve_right (by simpa using hne)
          have hcu : c ≠ u := fun h ↦ hu (mem_activeVerts_iff.mpr ⟨s(a, c), hacL, by rw [h]; simp⟩)
          have hcv : c ≠ v := fun h ↦ hv (mem_activeVerts_iff.mpr ⟨s(a, c), hacL, by rw [h]; simp⟩)
          exact (graphOfEdges_adj.mpr ⟨hadj.1, hacL⟩).reachable.trans (ih hcu hcv)
      exact hwalk p hxu hxv
    · exact SimpleGraph.Reachable.mono (graphOfEdges_mono fun e he ↦ List.mem_append_left _ he)
  refine ⟨?_, fun e he ↦ ?_⟩
  · rw [ForestMCMState.stepIsolated_eq]
    refine ⟨by simp [hinv.edges_eq], ?_, ?_, hinv.α_grid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hinv.parent_asymm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      <;> dsimp only
    · refine ⟨fun e ↦ ?_, fun e he ↦ ?_, fun w ↦ ?_⟩
      · by_cases h : e = s(u, v)
        · rw [h, Function.update_self]; norm_num
        · rw [Function.update_of_ne h]; exact hinv.feasible.nonneg e
      · have hne : e ≠ s(u, v) := fun h ↦ he (by simp [h])
        rw [Function.update_of_ne hne]
        exact hinv.feasible.zero_of_notMem e fun hm ↦ he (List.mem_append_left _ hm)
      · rw [hinc_new w]; split_ifs
        · exact le_rfl
        · exact hinv.feasible.incident_le_one w
    · intro e
      by_cases h : e = s(u, v)
      · rw [h, Function.update_self]; exact isEighthGrid_iff.mpr ⟨8, by norm_num⟩
      · rw [Function.update_of_ne h]; exact hinv.x_grid e
    · intro w hw; exact hinv.α_zero_inactive w fun hm ↦ hw ((hact_new w).mpr (Or.inl hm))
    · intro e he; exact hinv.β_zero_notMem e fun hm ↦ he (List.mem_append_left _ hm)
    · intro w
      by_cases hwv : w = v
      · subst hwv; simp [hact_new]
      · rw [Function.update_of_ne hwv]
        by_cases hwu : w = u
        · subst hwu; simp [hact_new]
        · rw [Function.update_of_ne hwu, hinv.vtype_inactive w, hact_new w]
          simp [hwu, hwv]
    · intro w
      by_cases hwv : w = v
      · subst hwv; simp only [Function.update_self, true_iff]
        exact ⟨s(u, w), by simp, (isIsolatedEdge_append_isolated hu hv _).mpr (Or.inl rfl)⟩
      · rw [Function.update_of_ne hwv]
        by_cases hwu : w = u
        · subst hwu; simp only [Function.update_self, true_iff]
          exact ⟨s(w, v), by simp, (isIsolatedEdge_append_isolated hu hv _).mpr (Or.inl rfl)⟩
        · rw [Function.update_of_ne hwu, hinv.vtype_isolated w]
          constructor
          · rintro ⟨e, hwe, hi⟩
            exact ⟨e, hwe, (isIsolatedEdge_append_isolated hu hv e).mpr (Or.inr hi)⟩
          · rintro ⟨e, hwe, hi⟩
            rcases (isIsolatedEdge_append_isolated hu hv e).mp hi with rfl | hiL
            · rw [Sym2.mem_iff] at hwe; exact absurd hwe (by push Not; exact ⟨hwu, hwv⟩)
            · exact ⟨e, hwe, hiL⟩
    · intro e hi
      rcases (isIsolatedEdge_append_isolated hu hv e).mp hi with rfl | hiL
      · rw [Function.update_self, Function.update_self]
        exact ⟨rfl, hinv.β_zero_notMem s(u, v) he_notL, rfl⟩
      · have hne : e ≠ s(u, v) := fun h ↦ he_notL (h ▸ hiL.mem)
        rw [Function.update_of_ne hne, Function.update_of_ne hne]; exact hinv.iso_edge_x e hiL
    · intro w hw
      by_cases hwv : w = v
      · subst hwv
        refine ⟨hinv.α_zero_inactive w hv, hpar_none.2, ?_⟩
        cases hr : st.isRoot w
        · rfl
        · have := (hinv.root_props w hr).1; rw [hvt_v] at this; simp at this
      · rw [Function.update_of_ne hwv] at hw
        by_cases hwu : w = u
        · subst hwu
          refine ⟨hinv.α_zero_inactive w hu, hpar_none.1, ?_⟩
          cases hr : st.isRoot w
          · rfl
          · have := (hinv.root_props w hr).1; rw [hvt_u] at this; simp at this
        · rw [Function.update_of_ne hwu] at hw; exact hinv.iso_vert_props w hw
    · intro w hw
      have hwv : w ≠ v := fun h ↦ by subst h; simp at hw
      have hwu : w ≠ u := fun h ↦ by
        subst h; rw [Function.update_of_ne huv, Function.update_self] at hw; simp at hw
      rw [Function.update_of_ne hwv, Function.update_of_ne hwu] at hw
      obtain ⟨h1, h2, p, hp1, hp2, hp3, hp4⟩ := hinv.leaf_props w hw
      have hne : s(p, w) ≠ s(u, v) := fun h ↦ he_notL (h ▸ hp2)
      refine ⟨h1, h2, p, hp1, List.mem_append_left _ hp2,
        by rw [Function.update_of_ne hne]; exact hp3,
        fun e he hwe ↦ ?_⟩
      rcases List.mem_append.mp he with heL | heS
      · exact hp4 e heL hwe
      · rw [List.mem_singleton.mp heS, Sym2.mem_iff] at hwe
        exact absurd hwe (by push Not; exact ⟨hwu, hwv⟩)
    · intro r hr
      obtain ⟨h1, h2⟩ := hinv.root_props r hr
      have hrv : r ≠ v := fun h ↦ by subst h; rw [hvt_v] at h1; simp at h1
      have hru : r ≠ u := fun h ↦ by subst h; rw [hvt_u] at h1; simp at h1
      rw [Function.update_of_ne hrv, Function.update_of_ne hru]; exact ⟨h1, h2⟩
    · intro c p hcp
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hinv.parent_spec c p hcp
      have hcv : c ≠ v := fun h ↦ by subst h; exact h5 hvt_v
      have hcu : c ≠ u := fun h ↦ by subst h; exact h5 hvt_u
      have hpv : p ≠ v := fun h ↦ by
        subst h; rcases h4 with h4 | h4 <;> rw [hvt_v] at h4 <;> simp at h4
      have hpu : p ≠ u := fun h ↦ by
        subst h; rcases h4 with h4 | h4 <;> rw [hvt_u] at h4 <;> simp at h4
      have hne : s(p, c) ≠ s(u, v) := fun h ↦ he_notL (h ▸ h2)
      rw [Function.update_of_ne hpv, Function.update_of_ne hpu,
        Function.update_of_ne hcv, Function.update_of_ne hcu, Function.update_of_ne hne]
      exact ⟨h1, List.mem_append_left _ h2, h3, h4, h5, h6⟩
    · intro e he hg
      rcases List.mem_append.mp he with heL | heS
      · have hne : e ≠ s(u, v) := fun h ↦ he_notL (h ▸ heL)
        rw [Function.update_of_ne hne] at hg
        exact hinv.growing_edge_oriented e heL hg
      · rw [List.mem_singleton.mp heS, Function.update_self] at hg; simp at hg
    · intro e he hg hni
      rcases List.mem_append.mp he with heL | heS
      · have hne : e ≠ s(u, v) := fun h ↦ he_notL (h ▸ heL)
        rw [Function.update_of_ne hne] at hg
        have hniL : ¬ IsIsolatedEdge L e := fun hi ↦
          hni ((isIsolatedEdge_append_isolated hu hv e).mpr (Or.inr hi))
        obtain ⟨x, y, rfl, hx, hy, hpos⟩ := hinv.merging_edge_props e heL hg hniL
        have hxv : x ≠ v := fun h ↦ by
          subst h; rcases hx with hx | hx <;> rw [hvt_v] at hx <;> simp at hx
        have hxu : x ≠ u := fun h ↦ by
          subst h; rcases hx with hx | hx <;> rw [hvt_u] at hx <;> simp at hx
        have hyv : y ≠ v := fun h ↦ by
          subst h; rcases hy with hy | hy <;> rw [hvt_v] at hy <;> simp at hy
        have hyu : y ≠ u := fun h ↦ by
          subst h; rcases hy with hy | hy <;> rw [hvt_u] at hy <;> simp at hy
        refine ⟨x, y, rfl, ?_, ?_, ?_⟩
        · rw [Function.update_of_ne hxv, Function.update_of_ne hxu]; exact hx
        · rw [Function.update_of_ne hyv, Function.update_of_ne hyu]; exact hy
        · rw [Function.update_of_ne hne, Function.update_of_ne hxv, Function.update_of_ne hxu,
            Function.update_of_ne hyv, Function.update_of_ne hyu]; exact hpos
      · exfalso
        rw [List.mem_singleton.mp heS] at hni
        exact hni ((isIsolatedEdge_append_isolated hu hv _).mpr (Or.inl rfl))
    · intro w hw hnr
      have hwv : w ≠ v := fun h ↦ by subst h; simp at hw
      have hwu : w ≠ u := fun h ↦ by
        subst h; rw [Function.update_of_ne huv, Function.update_self] at hw; simp at hw
      rw [Function.update_of_ne hwv, Function.update_of_ne hwu] at hw
      exact hinv.nonroot_typeA_has_parent w hw hnr
    · intro w hw e he hwe hg
      have hwv : w ≠ v := fun h ↦ by subst h; simp at hw
      have hwu : w ≠ u := fun h ↦ by
        subst h; rw [Function.update_of_ne huv, Function.update_self] at hw; simp at hw
      rw [Function.update_of_ne hwv, Function.update_of_ne hwu] at hw
      rcases List.mem_append.mp he with heL | heS
      · have hne : e ≠ s(u, v) := fun h ↦ he_notL (h ▸ heL)
        rw [Function.update_of_ne hne] at hg ⊢
        exact hinv.typeA_no_pos_merging w hw e heL hwe hg
      · rw [List.mem_singleton.mp heS, Sym2.mem_iff] at hwe
        exact absurd hwe (by push Not; exact ⟨hwu, hwv⟩)
    · intro w hw
      have hwv : w ≠ v := fun h ↦ by subst h; simp at hw
      have hwu : w ≠ u := fun h ↦ by
        subst h; rw [Function.update_of_ne huv, Function.update_self] at hw; simp at hw
      rw [Function.update_of_ne hwv, Function.update_of_ne hwu] at hw
      have hcs := hcs_eq w hwu hwv
      rw [ForestMCMState.stepIsolated_eq] at hcs
      rw [hcs]; exact hinv.typeA_parent_only w hw
    · intro w hw
      have hwv : w ≠ v := fun h ↦ by subst h; simp at hw
      have hwu : w ≠ u := fun h ↦ by
        subst h; rw [Function.update_of_ne huv, Function.update_self] at hw; simp at hw
      rw [Function.update_of_ne hwv, Function.update_of_ne hwu] at hw
      obtain ⟨h1, h2⟩ := hinv.typeA_inv w hw
      refine ⟨h1, fun ⟨c, hcw, hcl⟩ ↦ h2 ⟨c, hcw, ?_⟩⟩
      have hcv : c ≠ v := fun h ↦ by subst h; simp at hcl
      have hcu : c ≠ u := fun h ↦ by
        subst h; rw [Function.update_of_ne huv, Function.update_self] at hcl; simp at hcl
      rwa [Function.update_of_ne hcv, Function.update_of_ne hcu] at hcl
    · intro c p hcp hx
      have hps := hinv.parent_spec c p hcp
      have hcv : c ≠ v := fun h ↦ by subst h; exact hps.2.2.2.2.1 hvt_v
      have hcu : c ≠ u := fun h ↦ by subst h; exact hps.2.2.2.2.1 hvt_u
      have hpv : p ≠ v := fun h ↦ by
        subst h; rcases hps.2.2.2.1 with h4 | h4 <;> rw [hvt_v] at h4 <;> simp at h4
      have hpu : p ≠ u := fun h ↦ by
        subst h; rcases hps.2.2.2.1 with h4 | h4 <;> rw [hvt_u] at h4 <;> simp at h4
      have hne : s(p, c) ≠ s(u, v) := fun h ↦ by
        have hc : c ∈ s(u, v) := h ▸ by simp
        rw [Sym2.mem_iff] at hc; exact hc.elim hcu hcv
      rw [Function.update_of_ne hne] at hx
      obtain ⟨hc_l, hp_A, hdisj⟩ := hinv.unstable_spec c p hcp hx
      refine ⟨by rw [Function.update_of_ne hcv, Function.update_of_ne hcu]; exact hc_l,
        by rw [Function.update_of_ne hpv, Function.update_of_ne hpu]; exact hp_A, ?_⟩
      rcases hdisj with ⟨hr, hx4, c', hne', hc'p, hall, hc'case⟩ | ⟨hnr, hcase⟩
      · left
        have hps' := hinv.parent_spec c' p hc'p
        have hc'v : c' ≠ v := fun h ↦ by subst h; exact hps'.2.2.2.2.1 hvt_v
        have hc'u : c' ≠ u := fun h ↦ by subst h; exact hps'.2.2.2.2.1 hvt_u
        have hne'e : s(p, c') ≠ s(u, v) := fun h ↦ by
          have hc' : c' ∈ s(u, v) := h ▸ by simp
          rw [Sym2.mem_iff] at hc'; exact hc'.elim hc'u hc'v
        refine ⟨hr, by rw [Function.update_of_ne hne]; exact hx4, c', hne', hc'p, hall, ?_⟩
        rw [Function.update_of_ne hc'v, Function.update_of_ne hc'u, Function.update_of_ne hne'e]
        exact hc'case
      · right
        have hcs := hcs_eq p hpu hpv
        rw [ForestMCMState.stepIsolated_eq] at hcs
        rw [hcs, Function.update_of_ne hne]; exact ⟨hnr, hcase⟩
    · intro w hw
      have hwv : w ≠ v := fun h ↦ by subst h; simp at hw
      have hwu : w ≠ u := fun h ↦ by
        subst h; rw [Function.update_of_ne huv, Function.update_self] at hw; simp at hw
      rw [Function.update_of_ne hwv, Function.update_of_ne hwu] at hw
      obtain ⟨h1, h2, h3⟩ := hinv.typeB_inv w hw
      refine ⟨h1, fun e he hwe hg ↦ ?_, h3⟩
      rcases List.mem_append.mp he with heL | heS
      · have hne : e ≠ s(u, v) := fun h ↦ he_notL (h ▸ heL)
        rw [Function.update_of_ne hne] at hg ⊢; exact h2 e heL hwe hg
      · rw [List.mem_singleton.mp heS, Sym2.mem_iff] at hwe
        exact absurd hwe (by push Not; exact ⟨hwu, hwv⟩)
    · intro e he
      rcases List.mem_append.mp he with heL | heS
      · rcases hinv.β_spec e heL with h0 | ⟨hb, hg, hni, hx, x, y, rfl, hxB, hyB⟩
        · exact Or.inl h0
        · right
          have hne : s(x, y) ≠ s(u, v) := fun h ↦ he_notL (h ▸ heL)
          have hxv : x ≠ v := fun h ↦ by subst h; rw [hvt_v] at hxB; simp at hxB
          have hxu : x ≠ u := fun h ↦ by subst h; rw [hvt_u] at hxB; simp at hxB
          have hyv : y ≠ v := fun h ↦ by subst h; rw [hvt_v] at hyB; simp at hyB
          have hyu : y ≠ u := fun h ↦ by subst h; rw [hvt_u] at hyB; simp at hyB
          rw [Function.update_of_ne hne, Function.update_of_ne hne]
          refine ⟨hb, hg, fun hi ↦ ?_, hx, x, y, rfl, ?_, ?_⟩
          · rcases (isIsolatedEdge_append_isolated hu hv _).mp hi with h | h
            · exact hne h
            · exact hni h
          · rw [Function.update_of_ne hxv, Function.update_of_ne hxu]; exact hxB
          · rw [Function.update_of_ne hyv, Function.update_of_ne hyu]; exact hyB
      · rw [List.mem_singleton.mp heS]; exact Or.inl (hinv.β_zero_notMem s(u, v) he_notL)
    · intro e₁ h1 e₂ h2 hne hb1 hb2
      have h1L : e₁ ∈ L := (List.mem_append.mp h1).resolve_right fun h ↦ by
        rw [List.mem_singleton.mp h, hinv.β_zero_notMem s(u, v) he_notL] at hb1; norm_num at hb1
      have h2L : e₂ ∈ L := (List.mem_append.mp h2).resolve_right fun h ↦ by
        rw [List.mem_singleton.mp h, hinv.β_zero_notMem s(u, v) he_notL] at hb2; norm_num at hb2
      exact hinv.β_disjoint e₁ h1L e₂ h2L hne hb1 hb2
    · intro w hw
      have hwv : w ≠ v := fun h ↦ by subst h; simp at hw
      have hwu : w ≠ u := fun h ↦ by
        subst h; rw [Function.update_of_ne huv, Function.update_self] at hw; simp at hw
      rw [Function.update_of_ne hwv, Function.update_of_ne hwu] at hw
      rw [hinc_new w, ite_eq_right (by push Not; exact ⟨hwu, hwv⟩)]
      rcases hinv.unsafe_spec w hw with hs | ⟨hα, hinc, e, heL, hwe, hb⟩
      · exact Or.inl hs
      · exact Or.inr ⟨hα, hinc, e, List.mem_append_left _ heL, hwe, hb⟩
    · intro r hr; obtain ⟨hrA, hrNI⟩ := hinv.reps_valid r hr
      have hrv : r ≠ v := fun h ↦ hv (h ▸ hrA)
      have hru : r ≠ u := fun h ↦ hu (h ▸ hrA)
      rw [Function.update_of_ne hrv, Function.update_of_ne hru]
      exact ⟨(hact_new r).mpr (Or.inl hrA), hrNI⟩
    · intro r₁ h1 r₂ h2 hne
      have hr1 := (hinv.reps_valid r₁ h1).1
      rw [hreach_old r₁ r₂ (fun h ↦ hu (h ▸ hr1)) (fun h ↦ hv (h ▸ hr1))]
      exact hinv.reps_disj r₁ h1 r₂ h2 hne
    · intro w hw hni
      have hwv : w ≠ v := fun h ↦ hni (by subst h; simp)
      have hwu : w ≠ u := fun h ↦
        hni (by subst h; rw [Function.update_of_ne huv, Function.update_self])
      rw [Function.update_of_ne hwv, Function.update_of_ne hwu] at hni
      have hwL : w ∈ activeVerts L := by
        rcases (hact_new w).mp hw with h | rfl | rfl
        · exact h
        · exact absurd rfl hwu
        · exact absurd rfl hwv
      obtain ⟨r, hr, hreach⟩ := hinv.reps_cover w hwL hni
      exact ⟨r, hr, (hreach_old w r hwu hwv).mpr hreach⟩
    · -- surplus
      have hactF : activeVertsFinset (L ++ [s(u, v)]) =
          insert u (insert v (activeVertsFinset L)) := by
        ext w; simp only [mem_activeVertsFinset_iff, hact_new, Finset.mem_insert]; tauto
      have hisoF : isolatedEdgesFinset (L ++ [s(u, v)]) =
          insert s(u, v) (isolatedEdgesFinset L) := by
        ext e; simp [mem_isolatedEdgesFinset, isIsolatedEdge_append_isolated hu hv]
      have hsum_α : ∑ w ∈ activeVertsFinset (L ++ [s(u, v)]), st.α w =
          ∑ w ∈ activeVertsFinset L, st.α w := by
        rw [hactF, Finset.sum_insert (by simp [huv, mem_activeVertsFinset_iff, hu]),
          Finset.sum_insert (by simp [mem_activeVertsFinset_iff, hv]),
          hinv.α_zero_inactive u hu, hinv.α_zero_inactive v hv]
        ring
      have hsum_β : ∑ e ∈ (L ++ [s(u, v)]).toFinset, st.β e = ∑ e ∈ L.toFinset, st.β e := by
        rw [htoF, Finset.sum_insert (by simp [he_notL]), hinv.β_zero_notMem s(u, v) he_notL]
        ring
      have hiso_not : s(u, v) ∉ isolatedEdgesFinset L := fun hm ↦
        he_notL (mem_isolatedEdgesFinset.mp hm).mem
      have hiso_card : ((isolatedEdgesFinset (L ++ [s(u, v)])).card : ℝ) =
          ((isolatedEdgesFinset L).card : ℝ) + 1 := by
        rw [hisoF, Finset.card_insert_of_notMem hiso_not]; push_cast; ring
      have hfc : fracCard (L ++ [s(u, v)]) (Function.update st.x s(u, v) 1) =
          fracCard L st.x + 1 := by
        rw [fracCard_eq_sum, fracCard_eq_sum, htoF, Finset.sum_insert (by simp [he_notL]),
          Function.update_self]
        have hcongr : ∑ e ∈ L.toFinset, Function.update st.x s(u, v) 1 e =
            ∑ e ∈ L.toFinset, st.x e :=
          Finset.sum_congr rfl fun e he ↦
            Function.update_of_ne
              (fun h ↦ he_notL (by rw [← h]; exact List.mem_toFinset.mp he)) 1 st.x
        rw [hcongr]; ring
      rw [hsum_α, hsum_β, hiso_card, hfc]; linarith [hinv.surplus]
    · intro e he hni x y heq
      rcases List.mem_append.mp he with heL | heS
      · exact hinv.dual_feas e heL
          (fun hi ↦ hni ((isIsolatedEdge_append_isolated hu hv e).mpr (Or.inr hi))) x y heq
      · exfalso; rw [List.mem_singleton.mp heS] at hni
        exact hni ((isIsolatedEdge_append_isolated hu hv _).mpr (Or.inl rfl))
  · have hne : e ≠ s(u, v) := fun h ↦ he_notL (h ▸ he)
    rw [ForestMCMState.stepIsolated_eq]; dsimp only; rw [Function.update_of_ne hne]

end ForestMCMHelpers

end Papers.arxiv_2410_21727

end
