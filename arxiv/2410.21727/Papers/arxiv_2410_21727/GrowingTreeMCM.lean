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

public import Papers.arxiv_2410_21727.Rounding

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Online Maximum Cardinality Matching on Growing Trees

Formalization of Section 4 (`sec:unweighted`, `main.tex:332-462`) of Jiang–Zhang
(`arXiv:2410.21727`):

* Section 4.1: Algorithm 1 (`alg:FracMCM`), parent-only dual assignment (`prop:parentonly`),
  Lemmas `lem:nonleaf_1/3`, `lem:nonleaf_2/3`, `mcm_frac_2/3`, and **Theorem 1**
  (`thm:grwoingtreealg`, `2/3`-competitive randomized algorithm via Lemma `lem:rounding1`).
* Section 4.2: Adaptive hard-instance family `T_n` and **Theorem 2** (`thm:growingtreehard`,
  no fractional or randomized algorithm achieves competitive ratio better than `2/3`), proved
  unconditionally without any "reasonable algorithm" restriction.

## Main definitions

* `Papers.arxiv_2410_21727.GrowingTreeMCMState`: state of Algorithm 1 (`alg:FracMCM`).
* `Papers.arxiv_2410_21727.growingTreeMCMFracAlg`: fractional algorithm `alg:FracMCM`.
* `Papers.arxiv_2410_21727.parentOnlyDual`: parent-only dual assignment (`prop:parentonly`).
* `Papers.arxiv_2410_21727.hardTreePrefix`: adaptive hard-instance sequence `T_n`.

## Main results

* `Papers.arxiv_2410_21727.nonleaf_dual_ge_one_third`: Lemma `lem:nonleaf_1/3`.
* `Papers.arxiv_2410_21727.nonleaf_adj_leaf_dual_ge_two_thirds`: Lemma `lem:nonleaf_2/3`.
* `Papers.arxiv_2410_21727.growingTreeMCMFracAlg_isCompetitive`: Lemma `mcm_frac_2/3`.
* `Papers.arxiv_2410_21727.thm_growingTree_mcm_alg`: Theorem 1 (`thm:grwoingtreealg`).
* `Papers.arxiv_2410_21727.thm_growingTree_mcm_hard_frac`,
  `Papers.arxiv_2410_21727.thm_growingTree_mcm_hard_rand`,
  `Papers.arxiv_2410_21727.thm_growingTree_mcm_hard_distDet`: Theorem 2 (`thm:growingtreehard`).
-/

open scoped BigOperators

public section

namespace Papers.arxiv_2410_21727

/-! ### Section 4.1: A `2/3`-Competitive Algorithm for MCM on Growing Trees -/

section GrowingTreeAlg

variable {V : Type*}

/-- Internal state of Algorithm 1 (`alg:FracMCM`): arrived edges, current fractional matching `x`,
and parent pointer `parent` orienting each arrived edge from parent to child. -/
structure GrowingTreeMCMState (V : Type*) where
  /-- Edges arrived so far. -/
  edges : List (Sym2 V)
  /-- Current fractional matching values. -/
  x : Sym2 V → ℝ
  /-- Parent of each non-root active vertex (`none` for the root and inactive vertices). -/
  parent : V → Option V

/-- Initial state before any edge arrives. -/
def GrowingTreeMCMState.empty (V : Type*) : GrowingTreeMCMState V where
  edges := []
  x := fun _ ↦ 0
  parent := fun _ ↦ none

/-- One step of Algorithm 1 (`alg:FracMCM`, `main.tex:345-353`) when edge `e = s(u, v)` arrives
attaching new leaf `v` to parent `u` (or starting the tree when `st.edges = []`). -/
noncomputable def GrowingTreeMCMState.stepWith [DecidableEq V]
    (st : GrowingTreeMCMState V) (e : Sym2 V) (u v : V) : GrowingTreeMCMState V := by
  classical
  exact
    let xDisp : Sym2 V → ℝ := fun a ↦
      if a ∈ st.edges ∧ u ∈ a ∧ (2 / 3 : ℝ) ≤ st.x a then (1 / 3 : ℝ) else st.x a
    let val : ℝ := 1 - incidentSum st.edges xDisp u
    { edges := st.edges ++ [e]
      x := fun a ↦ if a = e then val else xDisp a
      parent := fun w ↦ if w = v then some u else st.parent w }

/-- Online execution of Algorithm 1 (`alg:FracMCM`) on prefix `L`, processing edges in arrival
order. -/
noncomputable def growingTreeMCMRun [DecidableEq V] (L : List (Sym2 V)) :
    GrowingTreeMCMState V := by
  classical
  exact L.foldl (fun st e ↦
    if h : ∃ u v, e = s(u, v) ∧ u ≠ v ∧ v ∉ activeVerts st.edges ∧
        (st.edges = [] ∨ u ∈ activeVerts st.edges) then
      st.stepWith e h.choose h.choose_spec.choose
    else
      { st with edges := st.edges ++ [e] }) (GrowingTreeMCMState.empty V)

theorem growingTreeMCMRun_nil [DecidableEq V] :
    growingTreeMCMRun ([] : List (Sym2 V)) = GrowingTreeMCMState.empty V := by
  rfl

theorem growingTreeMCMRun_edges [DecidableEq V] (L : List (Sym2 V)) :
    (growingTreeMCMRun L).edges = L := by
  classical
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L e ih =>
    have hstep : growingTreeMCMRun (L ++ [e]) =
        (if h : ∃ u v, e = s(u, v) ∧ u ≠ v ∧ v ∉ activeVerts (growingTreeMCMRun L).edges ∧
            ((growingTreeMCMRun L).edges = [] ∨ u ∈ activeVerts (growingTreeMCMRun L).edges) then
          (growingTreeMCMRun L).stepWith e h.choose h.choose_spec.choose
        else
          { growingTreeMCMRun L with edges := (growingTreeMCMRun L).edges ++ [e] }) := by
      unfold growingTreeMCMRun; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hstep]; split_ifs <;> simp [GrowingTreeMCMState.stepWith, ih]

/-- Vertex `w` is a non-leaf in state `st` if it has at least one child in `st.parent`. -/
def GrowingTreeMCMState.IsNonLeaf (st : GrowingTreeMCMState V) (w : V) : Prop :=
  ∃ c, st.parent c = some w

/-- Vertex `w` is a leaf in state `st` if it is active in `st.edges` and has no children. -/
def GrowingTreeMCMState.IsLeaf (st : GrowingTreeMCMState V) (w : V) : Prop :=
  w ∈ activeVerts st.edges ∧ ¬ st.IsNonLeaf w

/-- Proposition `prop:parentonly` (`main.tex:357-360`): Parent-only dual assignment rule. Each
vertex `u` receives the sum of `x(u, c)` over all its children `c`. -/
noncomputable def parentOnlyDual [DecidableEq V] (st : GrowingTreeMCMState V) (u : V) : ℝ := by
  classical
  exact ∑ e ∈ st.edges.toFinset.filter (fun e ↦ ∃ c, st.parent c = some u ∧ e = s(u, c)), st.x e

private theorem incidentSum_append_notMem [DecidableEq V] {L : List (Sym2 V)} {e : Sym2 V}
    (x : Sym2 V → ℝ) {w : V} (hw : w ∉ e) :
    incidentSum (L ++ [e]) x w = incidentSum L x w := by
  rw [incidentSum_eq_sum, incidentSum_eq_sum]
  congr 1; ext a
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨ha | rfl, hwa⟩
    · exact ⟨ha, hwa⟩
    · exact absurd hwa hw
  · rintro ⟨ha, hwa⟩; exact ⟨Or.inl ha, hwa⟩

private structure GrowingTreeMCMInv [DecidableEq V] (L : List (Sym2 V))
    (st : GrowingTreeMCMState V) : Prop where
  edges_eq : st.edges = L
  feasible : IsFractionalMatching L st.x
  grid : ∀ e, st.x e = 0 ∨ st.x e = 1 / 3 ∨ st.x e = 2 / 3 ∨ st.x e = 1
  parent_edge : ∀ c p, st.parent c = some p → c ≠ p ∧ s(p, c) ∈ L
  parent_asymm : ∀ a b, st.parent a = some b → st.parent b ≠ some a
  parent_inactive : ∀ w, w ∉ activeVerts L → st.parent w = none
  edge_oriented : ∀ e ∈ L, ∃ p c, e = s(p, c) ∧ st.parent c = some p
  parent_unique_edge : ∀ w p, st.parent w = some p →
    ∀ e ∈ L, w ∈ e → e = s(p, w) ∨ ∃ c, e = s(w, c) ∧ st.parent c = some w
  parent_stable : ∀ w p, st.parent w = some p → st.IsNonLeaf w → st.x s(p, w) ≤ 1 / 3
  nonleaf_ge_one_third : ∀ w, st.IsNonLeaf w →
    ∃ c, st.parent c = some w ∧ (1 / 3 : ℝ) ≤ st.x s(w, c)
  single_leaf_ge_two_thirds : ∀ w c, st.parent c = some w → st.IsLeaf c →
    (∀ c', st.parent c' = some w → c' = c) → (2 / 3 : ℝ) ≤ st.x s(w, c)
  two_children_ge : ∀ w c₁ c₂, c₁ ≠ c₂ → st.parent c₁ = some w → st.parent c₂ = some w →
    ∃ d₁ d₂, d₁ ≠ d₂ ∧ st.parent d₁ = some w ∧ st.parent d₂ = some w ∧
      (1 / 3 : ℝ) ≤ st.x s(w, d₁) ∧ (1 / 3 : ℝ) ≤ st.x s(w, d₂)

private theorem exists_grow_step_endpoints {L : List (Sym2 V)} {e : Sym2 V}
    (hLe : IsGrowingTreeArrival (L ++ [e])) :
    ∃ u v, e = s(u, v) ∧ u ≠ v ∧ v ∉ activeVerts L ∧ (L = [] ∨ u ∈ activeVerts L) := by
  by_cases hnil : L = []
  · subst hnil
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by
        have := hLe.simple.not_isDiag s(u, v) (by simp)
        simpa [Sym2.mk_isDiag_iff] using this
      exact ⟨u, v, rfl, huv, by simp, Or.inl rfl⟩
  · have hpos : 0 < L.length := List.length_pos_iff.mpr hnil
    obtain ⟨u, v, heq, hu, hv⟩ := hLe.grow L.length hpos (by simp)
    simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton] at heq
    rw [List.take_left] at hu hv
    exact ⟨u, v, heq, fun h ↦ hv (h ▸ hu), hv, Or.inr hu⟩

private theorem grid_le_one_third_of_lt {r : ℝ}
    (hg : r = 0 ∨ r = 1 / 3 ∨ r = 2 / 3 ∨ r = 1) (hlt : ¬ (2 / 3 : ℝ) ≤ r) :
    r ≤ 1 / 3 := by
  rcases hg with rfl | rfl | rfl | rfl <;> linarith

private theorem grid_sum_thirds {α : Type*} (S : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ S, f a = 0 ∨ f a = 1 / 3) :
    ∃ k : ℕ, ∑ a ∈ S, f a = (k : ℝ) / 3 := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨k, hk⟩ := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    rw [Finset.sum_insert ha, hk]
    rcases hf a (Finset.mem_insert_self a s) with h0 | h1
    · exact ⟨k, by rw [h0]; ring⟩
    · exact ⟨k + 1, by rw [h1]; push_cast; ring⟩

private theorem stepWith_preserves_inv [DecidableEq V]
    {L : List (Sym2 V)} {e : Sym2 V} {u v : V}
    (hLe : IsGrowingTreeArrival (L ++ [e]))
    (heq : e = s(u, v)) (huv : u ≠ v) (hv : v ∉ activeVerts L)
    (hu_or : L = [] ∨ u ∈ activeVerts L)
    {st : GrowingTreeMCMState V} (hinv : GrowingTreeMCMInv L st) :
    GrowingTreeMCMInv (L ++ [e]) (st.stepWith e u v) ∧
    ∀ a ∈ L, (st.stepWith e u v).x a ≤ st.x a := by
  classical
  subst heq
  have hL : IsGrowingTreeArrival L := hLe.of_append_singleton
  have he_notL : s(u, v) ∉ L := fun hm ↦ hv (mem_activeVerts_iff.mpr ⟨s(u, v), hm, by simp⟩)
  set xDisp : Sym2 V → ℝ := fun a ↦
    if a ∈ st.edges ∧ u ∈ a ∧ (2 / 3 : ℝ) ≤ st.x a then (1 / 3 : ℝ) else st.x a
  set val : ℝ := 1 - incidentSum L xDisp u
  have hxDisp_le : ∀ a, xDisp a ≤ st.x a := fun a ↦ by
    dsimp only [xDisp]; split_ifs with h
    · linarith [h.2.2]
    · exact le_rfl
  have hxDisp_nn : ∀ a, 0 ≤ xDisp a := fun a ↦ by
    dsimp only [xDisp]; split_ifs
    · norm_num
    · exact hinv.feasible.nonneg a
  have hxDisp_grid : ∀ a, xDisp a = 0 ∨ xDisp a = 1 / 3 ∨ xDisp a = 2 / 3 ∨ xDisp a = 1 :=
    fun a ↦ by
      dsimp only [xDisp]; split_ifs
      · exact Or.inr (Or.inl rfl)
      · exact hinv.grid a
  have hxDisp_u_le : ∀ a ∈ L, u ∈ a → xDisp a = 0 ∨ xDisp a = 1 / 3 := fun a ha hua ↦ by
    dsimp only [xDisp]
    rw [hinv.edges_eq]
    by_cases h23 : (2 / 3 : ℝ) ≤ st.x a
    · simp [ha, hua, h23]
    · simp only [ha, hua, h23, and_false, ↓reduceIte]
      rcases hinv.grid a with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · linarith
      · linarith
  have hxDisp_ge_third : ∀ a, (1 / 3 : ℝ) ≤ st.x a → (1 / 3 : ℝ) ≤ xDisp a := fun a ha ↦ by
    dsimp only [xDisp]; split_ifs
    · exact le_rfl
    · exact ha
  have hsum_le_old : ∀ w, incidentSum L xDisp w ≤ incidentSum L st.x w := fun w ↦ by
    rw [incidentSum_eq_sum, incidentSum_eq_sum]
    exact Finset.sum_le_sum fun a _ ↦ hxDisp_le a
  have hsum_u_le : incidentSum L xDisp u ≤ 1 :=
    (hsum_le_old u).trans (hinv.feasible.incident_le_one u)
  have hval_nn : 0 ≤ val := by dsimp only [val]; linarith
  have hval_grid : val = 0 ∨ val = 1 / 3 ∨ val = 2 / 3 ∨ val = 1 := by
    have hsum_thirds : ∃ k : ℕ, incidentSum L xDisp u = (k : ℝ) / 3 := by
      rw [incidentSum_eq_sum]
      exact grid_sum_thirds _ _ fun a ha ↦
        hxDisp_u_le a (List.mem_toFinset.mp (Finset.mem_filter.mp ha).1) (Finset.mem_filter.mp ha).2
    obtain ⟨k, hk⟩ := hsum_thirds
    have hk3 : k ≤ 3 := by
      have : (k : ℝ) ≤ 3 := by linarith
      exact_mod_cast this
    dsimp only [val]; rw [hk]
    interval_cases k
    · right; right; right; norm_num
    · right; right; left; norm_num
    · right; left; norm_num
    · left; norm_num
  have hst_x : ∀ a, (st.stepWith s(u, v) u v).x a = if a = s(u, v) then val else xDisp a := by
    intro a; simp [GrowingTreeMCMState.stepWith, hinv.edges_eq, xDisp, val]
  have hst_par : ∀ w, (st.stepWith s(u, v) u v).parent w =
      if w = v then some u else st.parent w := fun _ ↦ rfl
  have hdisp_out : ∀ a ∈ L, (st.stepWith s(u, v) u v).x a ≤ st.x a := fun a ha ↦ by
    rw [hst_x]
    have hne : a ≠ s(u, v) := fun h ↦ he_notL (h ▸ ha)
    simp only [hne, ↓reduceIte]
    exact hxDisp_le a
  refine ⟨?_, hdisp_out⟩
  have hfeas_new : IsFractionalMatching (L ++ [s(u, v)]) (st.stepWith s(u, v) u v).x := by
    refine ⟨fun a ↦ ?_, fun a ha ↦ ?_, fun w ↦ ?_⟩
    · rw [hst_x]; split_ifs
      · exact hval_nn
      · exact hxDisp_nn a
    · rw [hst_x]
      have hne : a ≠ s(u, v) := fun h ↦ ha (by simp [h])
      have hnotL : a ∉ L := fun hm ↦ ha (List.mem_append_left _ hm)
      simp only [hne, ↓reduceIte, xDisp, hinv.edges_eq, hnotL, false_and, ↓reduceIte]
      exact hinv.feasible.zero_of_notMem a hnotL
    · by_cases hw : w ∈ s(u, v)
      · rw [incidentSum_append_singleton he_notL _ hw]
        have hsum_eq : incidentSum L (st.stepWith s(u, v) u v).x w = incidentSum L xDisp w :=
          incidentSum_congr fun a ha _ ↦ by
            rw [hst_x]; simp [show a ≠ s(u, v) from fun h ↦ he_notL (h ▸ ha)]
        rw [hsum_eq, hst_x, ite_eq_left rfl]
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · dsimp only [val]; linarith
        · have hv0 : incidentSum L xDisp w = 0 := by
            rw [incidentSum_eq_sum]
            refine Finset.sum_eq_zero fun a ha ↦ ?_
            exfalso; exact hv (mem_activeVerts_iff.mpr
              ⟨a, List.mem_toFinset.mp (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩)
          have hval_le1 : val ≤ 1 := by
            have : 0 ≤ incidentSum L xDisp u := by
              rw [incidentSum_eq_sum]; exact Finset.sum_nonneg fun a _ ↦ hxDisp_nn a
            dsimp only [val]; linarith
          linarith
      · rw [incidentSum_append_notMem _ hw]
        have hsum_eq : incidentSum L (st.stepWith s(u, v) u v).x w = incidentSum L xDisp w :=
          incidentSum_congr fun a ha _ ↦ by
            rw [hst_x]; simp [show a ≠ s(u, v) from fun h ↦ he_notL (h ▸ ha)]
        rw [hsum_eq]
        exact (hsum_le_old w).trans (hinv.feasible.incident_le_one w)
  have hnonleaf_iff : ∀ w, (st.stepWith s(u, v) u v).IsNonLeaf w ↔ st.IsNonLeaf w ∨ w = u := by
    intro w
    constructor
    · rintro ⟨c, hc⟩
      rw [hst_par] at hc
      by_cases hcv : c = v
      · simp only [hcv, ↓reduceIte, Option.some.injEq] at hc
        exact Or.inr hc.symm
      · simp only [hcv, ↓reduceIte] at hc
        exact Or.inl ⟨c, hc⟩
    · rintro (⟨c, hc⟩ | rfl)
      · have hcv : c ≠ v := fun h ↦ by
          subst h; rw [hinv.parent_inactive c hv] at hc; simp at hc
        exact ⟨c, by rw [hst_par, ite_eq_right hcv]; exact hc⟩
      · exact ⟨v, by rw [hst_par, ite_eq_left rfl]⟩
  have hpar_stable : ∀ w p, (st.stepWith s(u, v) u v).parent w = some p →
      (st.stepWith s(u, v) u v).IsNonLeaf w → (st.stepWith s(u, v) u v).x s(p, w) ≤ 1 / 3 := by
    intro w p hpw hwnl
    rw [hst_par] at hpw
    by_cases hwv : w = v
    · subst hwv
      rcases (hnonleaf_iff w).mp hwnl with ⟨c, hc⟩ | hwu
      · exact absurd (hinv.parent_edge c w hc).2 (fun hm ↦
          hv (mem_activeVerts_iff.mpr ⟨s(w, c), hm, by simp⟩))
      · exact absurd hwu.symm huv
    · simp only [hwv, ↓reduceIte] at hpw
      have heL : s(p, w) ∈ L := (hinv.parent_edge w p hpw).2
      have hne : s(p, w) ≠ s(u, v) := fun h ↦ he_notL (h ▸ heL)
      rw [hst_x, ite_eq_right hne]
      rcases (hnonleaf_iff w).mp hwnl with hnl_old | rfl
      · exact (hxDisp_le _).trans (hinv.parent_stable w p hpw hnl_old)
      · rcases hxDisp_u_le s(p, w) heL (by simp) with h0 | h1 <;> linarith
  have hleaf_u_val : ¬ st.IsNonLeaf u → (2 / 3 : ℝ) ≤ val := by
    intro hnotnl
    have hsum_u_le_third : incidentSum L xDisp u ≤ 1 / 3 := by
      rcases hu_or with rfl | huA
      · rw [incidentSum_eq_sum]; norm_num
      · cases hpu : st.parent u with
        | none =>
          -- Every edge incident to `u` must have `u` as parent or child; since `parent u = none`
          -- and `¬ st.IsNonLeaf u`, no edge in `L` is incident to `u`, contradicting `huA`.
          obtain ⟨a, haL, hua⟩ := mem_activeVerts_iff.mp huA
          obtain ⟨p, c, rfl, hpc⟩ := hinv.edge_oriented a haL
          rcases Sym2.mem_iff.mp hua with rfl | rfl
          · exact absurd ⟨c, hpc⟩ hnotnl
          · rw [hpu] at hpc; simp at hpc
        | some p =>
          rw [incidentSum_eq_sum]
          have hsub : L.toFinset.filter (u ∈ ·) ⊆ {s(p, u)} := by
            intro a ha
            have haL := List.mem_toFinset.mp (Finset.mem_filter.mp ha).1
            have hua := (Finset.mem_filter.mp ha).2
            rcases hinv.parent_unique_edge u p hpu a haL hua with rfl | ⟨c, _, hcu⟩
            · simp
            · exact absurd ⟨c, hcu⟩ hnotnl
          calc ∑ a ∈ L.toFinset.filter (u ∈ ·), xDisp a
              ≤ ∑ a ∈ ({s(p, u)} : Finset (Sym2 V)), xDisp a :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ ↦ hxDisp_nn a
            _ = xDisp s(p, u) := by simp
            _ ≤ 1 / 3 := by
                rcases hxDisp_u_le s(p, u) (hinv.parent_edge u p hpu).2 (by simp) with h0 | h1 <;>
                  linarith
    dsimp only [val]; linarith
  have h1child_u_val : ∀ c, st.parent c = some u →
      (∀ c', st.parent c' = some u → c' = c) → (1 / 3 : ℝ) ≤ val := by
    intro c hcu hunique
    have hsum_u_le_two_thirds : incidentSum L xDisp u ≤ 2 / 3 := by
      rw [incidentSum_eq_sum]
      cases hpu : st.parent u with
      | none =>
        have hsub : L.toFinset.filter (u ∈ ·) ⊆ {s(u, c)} := by
          intro a ha
          have haL := List.mem_toFinset.mp (Finset.mem_filter.mp ha).1
          have hua := (Finset.mem_filter.mp ha).2
          obtain ⟨p, d, rfl, hdp⟩ := hinv.edge_oriented a haL
          rcases Sym2.mem_iff.mp hua with rfl | rfl
          · rw [hunique d hdp]; simp
          · rw [hpu] at hdp; simp at hdp
        calc ∑ a ∈ L.toFinset.filter (u ∈ ·), xDisp a
            ≤ ∑ a ∈ ({s(u, c)} : Finset (Sym2 V)), xDisp a :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ ↦ hxDisp_nn a
          _ = xDisp s(u, c) := by simp
          _ ≤ 2 / 3 := by
              rcases hxDisp_u_le s(u, c) (hinv.parent_edge c u hcu).2 (by simp) with h0 | h1 <;>
                linarith
      | some p =>
        have hsub : L.toFinset.filter (u ∈ ·) ⊆ {s(p, u), s(u, c)} := by
          intro a ha
          have haL := List.mem_toFinset.mp (Finset.mem_filter.mp ha).1
          have hua := (Finset.mem_filter.mp ha).2
          rcases hinv.parent_unique_edge u p hpu a haL hua with rfl | ⟨d, rfl, hdu⟩
          · simp
          · rw [hunique d hdu]; simp
        have hle_p : xDisp s(p, u) ≤ 1 / 3 := by
          rcases hxDisp_u_le s(p, u) (hinv.parent_edge u p hpu).2 (by simp) with h0 | h1 <;>
            linarith
        have hle_c : xDisp s(u, c) ≤ 1 / 3 := by
          rcases hxDisp_u_le s(u, c) (hinv.parent_edge c u hcu).2 (by simp) with h0 | h1 <;>
            linarith
        calc ∑ a ∈ L.toFinset.filter (u ∈ ·), xDisp a
            ≤ ∑ a ∈ ({s(p, u), s(u, c)} : Finset (Sym2 V)), xDisp a :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ ↦ hxDisp_nn a
          _ ≤ xDisp s(p, u) + xDisp s(u, c) := by
              by_cases hpc : s(p, u) = s(u, c)
              · rw [hpc, Finset.pair_eq_singleton, Finset.sum_singleton]
                linarith [hxDisp_nn s(u, c)]
              · rw [Finset.sum_pair hpc]
          _ ≤ 2 / 3 := by linarith
    dsimp only [val]; linarith
  refine ⟨by simp [GrowingTreeMCMState.stepWith, hinv.edges_eq], hfeas_new, ?_, ?_, ?_, ?_, ?_,
    ?_, hpar_stable, ?_, ?_, ?_⟩
  · intro a; rw [hst_x]; split_ifs
    · exact hval_grid
    · exact hxDisp_grid a
  · intro c p hcp
    rw [hst_par] at hcp
    by_cases hcv : c = v
    · simp only [hcv, ↓reduceIte, Option.some.injEq] at hcp
      subst hcv; subst hcp
      exact ⟨huv.symm, by simp⟩
    · simp only [hcv, ↓reduceIte] at hcp
      obtain ⟨hne, hmem⟩ := hinv.parent_edge c p hcp
      exact ⟨hne, List.mem_append_left _ hmem⟩
  · intro a b hab hba
    rw [hst_par] at hab hba
    by_cases hav : a = v
    · subst hav
      simp only [↓reduceIte, Option.some.injEq] at hab
      rw [← hab] at hba
      have hne : u ≠ a := huv
      simp only [hne, ↓reduceIte] at hba
      exact hv (mem_activeVerts_iff.mpr ⟨s(a, u), (hinv.parent_edge u a hba).2, by simp⟩)
    · simp only [hav, ↓reduceIte] at hab
      by_cases hbv : b = v
      · subst hbv
        exact hv (mem_activeVerts_iff.mpr ⟨s(b, a), (hinv.parent_edge a b hab).2, by simp⟩)
      · simp only [hbv, ↓reduceIte] at hba
        exact hinv.parent_asymm a b hab hba
  · intro w hw
    have hwv : w ≠ v := fun h ↦ hw (mem_activeVerts_iff.mpr ⟨s(u, v), by simp, by simp [h]⟩)
    have hwL : w ∉ activeVerts L := fun h ↦ by
      obtain ⟨a, ha, hwa⟩ := mem_activeVerts_iff.mp h
      exact hw (mem_activeVerts_iff.mpr ⟨a, List.mem_append_left _ ha, hwa⟩)
    rw [hst_par, ite_eq_right hwv]
    exact hinv.parent_inactive w hwL
  · intro a ha
    rcases List.mem_append.mp ha with haL | haS
    · obtain ⟨p, c, rfl, hcp⟩ := hinv.edge_oriented a haL
      have hcv : c ≠ v := fun h ↦ by
        subst h; rw [hinv.parent_inactive c hv] at hcp; simp at hcp
      exact ⟨p, c, rfl, by rw [hst_par, ite_eq_right hcv]; exact hcp⟩
    · rw [List.mem_singleton] at haS; subst haS
      exact ⟨u, v, rfl, by rw [hst_par, ite_eq_left rfl]⟩
  · intro w p hwp a ha hwa
    rw [hst_par] at hwp
    rcases List.mem_append.mp ha with haL | haS
    · by_cases hwv : w = v
      · subst hwv; exact absurd (mem_activeVerts_iff.mpr ⟨a, haL, hwa⟩) hv
      · simp only [hwv, ↓reduceIte] at hwp
        rcases hinv.parent_unique_edge w p hwp a haL hwa with rfl | ⟨c, rfl, hcw⟩
        · exact Or.inl rfl
        · have hcv : c ≠ v := fun h ↦ by
            subst h; rw [hinv.parent_inactive c hv] at hcw; simp at hcw
          exact Or.inr ⟨c, rfl, by rw [hst_par, ite_eq_right hcv]; exact hcw⟩
    · rw [List.mem_singleton] at haS; subst haS
      rcases Sym2.mem_iff.mp hwa with rfl | rfl
      · exact Or.inr ⟨v, rfl, by rw [hst_par, ite_eq_left rfl]⟩
      · simp only [↓reduceIte, Option.some.injEq] at hwp; subst hwp
        exact Or.inl rfl
  · intro w hwnl
    rcases (hnonleaf_iff w).mp hwnl with hnl_old | rfl
    · obtain ⟨c, hcw, hge⟩ := hinv.nonleaf_ge_one_third w hnl_old
      have hcv : c ≠ v := fun h ↦ by
        subst h; rw [hinv.parent_inactive c hv] at hcw; simp at hcw
      have hne : s(w, c) ≠ s(u, v) := fun h ↦ he_notL (h ▸ (hinv.parent_edge c w hcw).2)
      refine ⟨c, by rw [hst_par, ite_eq_right hcv]; exact hcw, ?_⟩
      rw [hst_x, ite_eq_right hne]
      exact hxDisp_ge_third _ hge
    · by_cases hnl_w : st.IsNonLeaf w
      · obtain ⟨c, hcw, hge⟩ := hinv.nonleaf_ge_one_third w hnl_w
        have hcv : c ≠ v := fun h ↦ by
          subst h; rw [hinv.parent_inactive c hv] at hcw; simp at hcw
        have hne : s(w, c) ≠ s(w, v) := fun h ↦ he_notL (h ▸ (hinv.parent_edge c w hcw).2)
        refine ⟨c, by rw [hst_par, ite_eq_right hcv]; exact hcw, ?_⟩
        rw [hst_x, ite_eq_right hne]
        exact hxDisp_ge_third _ hge
      · refine ⟨v, by rw [hst_par, ite_eq_left rfl], ?_⟩
        rw [hst_x, ite_eq_left rfl]; linarith [hleaf_u_val hnl_w]
  · intro w c hcw hc_leaf hunique
    rw [hst_par] at hcw
    by_cases hcv : c = v
    · subst hcv
      simp only [↓reduceIte, Option.some.injEq] at hcw
      have hnotnl : ¬ st.IsNonLeaf u := by
        rintro ⟨d, hdu⟩
        have hdv : d ≠ c := fun h ↦ by
          subst h; rw [hinv.parent_inactive d hv] at hdu; simp at hdu
        have hd_eq := hunique d (by rw [hst_par, ite_eq_right hdv, ← hcw]; exact hdu)
        exact hdv hd_eq
      rw [← hcw, hst_x, ite_eq_left rfl]
      exact hleaf_u_val hnotnl
    · simp only [hcv, ↓reduceIte] at hcw
      have hcu_ne : c ≠ u := fun h ↦ by
        subst h; exact hc_leaf.2 ((hnonleaf_iff c).mpr (Or.inr rfl))
      have hwu_ne : w ≠ u := fun h ↦ by
        subst h
        have hv_eq := hunique v (by rw [hst_par, ite_eq_left rfl])
        exact hcv hv_eq.symm
      have heL : s(w, c) ∈ L := (hinv.parent_edge c w hcw).2
      have hne : s(w, c) ≠ s(u, v) := fun h ↦ he_notL (h ▸ heL)
      have hu_not_in : u ∉ s(w, c) := by
        rw [Sym2.mem_iff]; push Not; exact ⟨hwu_ne.symm, hcu_ne.symm⟩
      rw [hst_x, ite_eq_right hne]
      dsimp only [xDisp]
      simp only [hu_not_in, false_and, and_false, ↓reduceIte]
      have hc_old_leaf : st.IsLeaf c :=
        ⟨mem_activeVerts_iff.mpr ⟨s(w, c), hinv.edges_eq.symm ▸ heL, by simp⟩,
          fun h ↦ hc_leaf.2 ((hnonleaf_iff c).mpr (Or.inl h))⟩
      have hunique_old : ∀ d, st.parent d = some w → d = c := fun d hdw ↦ by
        have hdv : d ≠ v := fun h ↦ by
          subst h; rw [hinv.parent_inactive d hv] at hdw; simp at hdw
        exact hunique d (by rw [hst_par, ite_eq_right hdv]; exact hdw)
      exact hinv.single_leaf_ge_two_thirds w c hcw hc_old_leaf hunique_old
  · intro w c₁ c₂ hcne h1 h2
    rw [hst_par] at h1 h2
    by_cases hwu : w = u
    · subst hwu
      by_cases h2old : ∃ d₁ d₂, d₁ ≠ d₂ ∧ st.parent d₁ = some w ∧ st.parent d₂ = some w
      · obtain ⟨d₁, d₂, hdne, hd1, hd2⟩ := h2old
        obtain ⟨e₁, e₂, hene, he1, he2, hge1, hge2⟩ := hinv.two_children_ge w d₁ d₂ hdne hd1 hd2
        have h1v : e₁ ≠ v := fun h ↦ by
          subst h; rw [hinv.parent_inactive e₁ hv] at he1; simp at he1
        have h2v : e₂ ≠ v := fun h ↦ by
          subst h; rw [hinv.parent_inactive e₂ hv] at he2; simp at he2
        refine ⟨e₁, e₂, hene, by rw [hst_par, ite_eq_right h1v]; exact he1,
          by rw [hst_par, ite_eq_right h2v]; exact he2, ?_, ?_⟩
        · have hne1 : s(w, e₁) ≠ s(w, v) := fun h ↦ he_notL (h ▸ (hinv.parent_edge e₁ w he1).2)
          rw [hst_x, ite_eq_right hne1]; exact hxDisp_ge_third _ hge1
        · have hne2 : s(w, e₂) ≠ s(w, v) := fun h ↦ he_notL (h ▸ (hinv.parent_edge e₂ w he2).2)
          rw [hst_x, ite_eq_right hne2]; exact hxDisp_ge_third _ hge2
      · -- `w = u` previously had at most 1 child; since `c₁ ≠ c₂` are now children, one is not `v`
        have hex_old : ∃ c, st.parent c = some w := by
          by_cases h1v : c₁ = v
          · have h2v : c₂ ≠ v := fun h ↦ hcne (h1v.trans h.symm)
            simp only [h2v, ↓reduceIte] at h2; exact ⟨c₂, h2⟩
          · simp only [h1v, ↓reduceIte] at h1; exact ⟨c₁, h1⟩
        obtain ⟨c, hcw⟩ := hex_old
        have hunique : ∀ c', st.parent c' = some w → c' = c := fun c' hc' ↦ by
          by_contra hne; exact h2old ⟨c', c, hne, hc', hcw⟩
        have hge_c : (1 / 3 : ℝ) ≤ st.x s(w, c) := by
          obtain ⟨d, hdw, hge⟩ := hinv.nonleaf_ge_one_third w ⟨c, hcw⟩
          rwa [hunique d hdw] at hge
        have hcv : c ≠ v := fun h ↦ by
          subst h; rw [hinv.parent_inactive c hv] at hcw; simp at hcw
        have hne_c : s(w, c) ≠ s(w, v) := fun h ↦ he_notL (h ▸ (hinv.parent_edge c w hcw).2)
        refine ⟨c, v, hcv, by rw [hst_par, ite_eq_right hcv]; exact hcw,
          by rw [hst_par, ite_eq_left rfl], ?_, ?_⟩
        · rw [hst_x, ite_eq_right hne_c]; exact hxDisp_ge_third _ hge_c
        · rw [hst_x, ite_eq_left rfl]; exact h1child_u_val c hcw hunique
    · have h1v : c₁ ≠ v := fun h ↦ by
        simp only [h, ↓reduceIte, Option.some.injEq] at h1; exact hwu h1.symm
      have h2v : c₂ ≠ v := fun h ↦ by
        simp only [h, ↓reduceIte, Option.some.injEq] at h2; exact hwu h2.symm
      simp only [h1v, ↓reduceIte] at h1
      simp only [h2v, ↓reduceIte] at h2
      obtain ⟨d₁, d₂, hdne, hd1, hd2, hge1, hge2⟩ := hinv.two_children_ge w c₁ c₂ hcne h1 h2
      have hd1v : d₁ ≠ v := fun h ↦ by
        subst h; rw [hinv.parent_inactive d₁ hv] at hd1; simp at hd1
      have hd2v : d₂ ≠ v := fun h ↦ by
        subst h; rw [hinv.parent_inactive d₂ hv] at hd2; simp at hd2
      refine ⟨d₁, d₂, hdne, by rw [hst_par, ite_eq_right hd1v]; exact hd1,
        by rw [hst_par, ite_eq_right hd2v]; exact hd2, ?_, ?_⟩
      · have hne1 : s(w, d₁) ≠ s(u, v) := fun h ↦ he_notL (h ▸ (hinv.parent_edge d₁ w hd1).2)
        rw [hst_x, ite_eq_right hne1]; exact hxDisp_ge_third _ hge1
      · have hne2 : s(w, d₂) ≠ s(u, v) := fun h ↦ he_notL (h ▸ (hinv.parent_edge d₂ w hd2).2)
        rw [hst_x, ite_eq_right hne2]; exact hxDisp_ge_third _ hge2

private theorem growingTreeMCMRun_append_step [DecidableEq V]
    {L : List (Sym2 V)} {e : Sym2 V} (hLe : IsGrowingTreeArrival (L ++ [e])) :
    ∃ u v, e = s(u, v) ∧ u ≠ v ∧ v ∉ activeVerts L ∧ (L = [] ∨ u ∈ activeVerts L) ∧
      growingTreeMCMRun (L ++ [e]) = (growingTreeMCMRun L).stepWith e u v := by
  have heq_edges : (growingTreeMCMRun L).edges = L := growingTreeMCMRun_edges L
  have hex : ∃ u v, e = s(u, v) ∧ u ≠ v ∧ v ∉ activeVerts (growingTreeMCMRun L).edges ∧
      ((growingTreeMCMRun L).edges = [] ∨ u ∈ activeVerts (growingTreeMCMRun L).edges) := by
    rw [heq_edges]; exact exists_grow_step_endpoints hLe
  have hrun_eq : growingTreeMCMRun (L ++ [e]) =
      (growingTreeMCMRun L).stepWith e hex.choose hex.choose_spec.choose := by
    classical
    have hfold : growingTreeMCMRun (L ++ [e]) =
        (if h : ∃ u v, e = s(u, v) ∧ u ≠ v ∧ v ∉ activeVerts (growingTreeMCMRun L).edges ∧
            ((growingTreeMCMRun L).edges = [] ∨ u ∈ activeVerts (growingTreeMCMRun L).edges) then
          (growingTreeMCMRun L).stepWith e h.choose h.choose_spec.choose
        else
          { growingTreeMCMRun L with edges := (growingTreeMCMRun L).edges ++ [e] }) := by
      unfold growingTreeMCMRun; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hfold, dite_eq_left hex]
  have h1 : e = s(hex.choose, hex.choose_spec.choose) := hex.choose_spec.choose_spec.1
  have h2 : hex.choose ≠ hex.choose_spec.choose := hex.choose_spec.choose_spec.2.1
  have h3 : hex.choose_spec.choose ∉ activeVerts L := by
    simpa [heq_edges] using hex.choose_spec.choose_spec.2.2.1
  have h4 : L = [] ∨ hex.choose ∈ activeVerts L := by
    simpa [heq_edges] using hex.choose_spec.choose_spec.2.2.2
  exact ⟨hex.choose, hex.choose_spec.choose, h1, h2, h3, h4, hrun_eq⟩

private theorem growingTreeMCMRun_inv [DecidableEq V] :
    ∀ L : List (Sym2 V), IsGrowingTreeArrival L → GrowingTreeMCMInv L (growingTreeMCMRun L) := by
  intro L
  induction L using List.reverseRecOn with
  | nil =>
    intro hnil
    rw [growingTreeMCMRun_nil]
    refine ⟨rfl, ⟨fun _ ↦ le_refl 0, fun _ _ ↦ rfl, fun _ ↦ by rw [incidentSum_eq_sum]; simp⟩,
      fun _ ↦ Or.inl rfl, fun _ _ h ↦ by simp [GrowingTreeMCMState.empty] at h,
      fun _ _ h ↦ by simp [GrowingTreeMCMState.empty] at h,
      fun _ _ ↦ rfl, fun _ h ↦ by simp at h,
      fun _ _ h ↦ by simp [GrowingTreeMCMState.empty] at h,
      fun _ _ h ↦ by simp [GrowingTreeMCMState.empty] at h,
      fun _ ⟨_, h⟩ ↦ by simp [GrowingTreeMCMState.empty] at h,
      fun _ _ h ↦ by simp [GrowingTreeMCMState.empty] at h,
      fun _ _ _ _ h ↦ by simp [GrowingTreeMCMState.empty] at h⟩
  | append_singleton L e ih =>
    intro hLe
    have hinv := ih hLe.of_append_singleton
    obtain ⟨u, v, heq, huv, hv, hu_or, hrun_eq⟩ := growingTreeMCMRun_append_step hLe
    rw [hrun_eq]
    exact (stepWith_preserves_inv hLe heq huv hv hu_or hinv).1

/-- Algorithm 1 (`alg:FracMCM`, `main.tex:345-353`) packaged as a valid `FracOnlineAlg` on
Growing Trees. -/
noncomputable def growingTreeMCMFracAlg [DecidableEq V] :
    FracOnlineAlg V IsGrowingTreeArrival where
  frac L := (growingTreeMCMRun L).x
  feasible L hL := (growingTreeMCMRun_inv L hL).feasible
  disposal L e hLe := by
    have hinv := growingTreeMCMRun_inv L hLe.of_append_singleton
    obtain ⟨u, v, heq, huv, hv, hu_or, hrun_eq⟩ := growingTreeMCMRun_append_step hLe
    rw [hrun_eq]
    exact (stepWith_preserves_inv hLe heq huv hv hu_or hinv).2

/-- Lemma `lem:nonleaf_1/3` (`main.tex:362-368`): For every non-leaf vertex `u` in Algorithm 1,
`α(u) ≥ 1/3`. -/
theorem nonleaf_dual_ge_one_third [DecidableEq V] {L : List (Sym2 V)}
    (hL : IsGrowingTreeArrival L) {u : V} (hnl : (growingTreeMCMRun L).IsNonLeaf u) :
    (1 / 3 : ℝ) ≤ parentOnlyDual (growingTreeMCMRun L) u := by
  classical
  have hinv := growingTreeMCMRun_inv L hL
  obtain ⟨c, hcu, hge⟩ := hinv.nonleaf_ge_one_third u hnl
  have hmem : s(u, c) ∈ (growingTreeMCMRun L).edges.toFinset.filter
      (fun e ↦ ∃ d, (growingTreeMCMRun L).parent d = some u ∧ e = s(u, d)) := by
    rw [Finset.mem_filter, List.mem_toFinset, hinv.edges_eq]
    exact ⟨(hinv.parent_edge c u hcu).2, c, hcu, rfl⟩
  unfold parentOnlyDual
  calc (1 / 3 : ℝ) ≤ (growingTreeMCMRun L).x s(u, c) := hge
    _ ≤ ∑ e ∈ (growingTreeMCMRun L).edges.toFinset.filter
          (fun e ↦ ∃ d, (growingTreeMCMRun L).parent d = some u ∧ e = s(u, d)),
          (growingTreeMCMRun L).x e :=
        Finset.single_le_sum (fun a _ ↦ hinv.feasible.nonneg a) hmem

/-- Lemma `lem:nonleaf_2/3` (`main.tex:370-378`): For every non-leaf vertex `u` adjacent to at
least one leaf `c` (with `u` as parent of `c`), `α(u) ≥ 2/3`. -/
theorem nonleaf_adj_leaf_dual_ge_two_thirds [DecidableEq V] {L : List (Sym2 V)}
    (hL : IsGrowingTreeArrival L) {u c : V}
    (hcu : (growingTreeMCMRun L).parent c = some u)
    (hc_leaf : (growingTreeMCMRun L).IsLeaf c) :
    (2 / 3 : ℝ) ≤ parentOnlyDual (growingTreeMCMRun L) u := by
  classical
  have hinv := growingTreeMCMRun_inv L hL
  unfold parentOnlyDual
  by_cases hother : ∃ c', c' ≠ c ∧ (growingTreeMCMRun L).parent c' = some u
  · obtain ⟨c', hc'ne, hc'u⟩ := hother
    obtain ⟨d₁, d₂, hdne, hd1, hd2, hge1, hge2⟩ := hinv.two_children_ge u c' c hc'ne hc'u hcu
    have hmem1 : s(u, d₁) ∈ (growingTreeMCMRun L).edges.toFinset.filter
        (fun e ↦ ∃ d, (growingTreeMCMRun L).parent d = some u ∧ e = s(u, d)) := by
      rw [Finset.mem_filter, List.mem_toFinset, hinv.edges_eq]
      exact ⟨(hinv.parent_edge d₁ u hd1).2, d₁, hd1, rfl⟩
    have hmem2 : s(u, d₂) ∈ (growingTreeMCMRun L).edges.toFinset.filter
        (fun e ↦ ∃ d, (growingTreeMCMRun L).parent d = some u ∧ e = s(u, d)) := by
      rw [Finset.mem_filter, List.mem_toFinset, hinv.edges_eq]
      exact ⟨(hinv.parent_edge d₂ u hd2).2, d₂, hd2, rfl⟩
    have hene : s(u, d₁) ≠ s(u, d₂) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨h1, _⟩
      · exact hdne rfl
      · exact (hinv.parent_edge d₂ u hd2).1 h1.symm
    have hsub : {s(u, d₁), s(u, d₂)} ⊆ (growingTreeMCMRun L).edges.toFinset.filter
        (fun e ↦ ∃ d, (growingTreeMCMRun L).parent d = some u ∧ e = s(u, d)) := by
      intro a ha; rcases Finset.mem_insert.mp ha with rfl | h2
      · exact hmem1
      · rw [Finset.mem_singleton.mp h2]; exact hmem2
    calc (2 / 3 : ℝ) ≤ (growingTreeMCMRun L).x s(u, d₁) + (growingTreeMCMRun L).x s(u, d₂) := by
          linarith
      _ = ∑ e ∈ ({s(u, d₁), s(u, d₂)} : Finset (Sym2 V)), (growingTreeMCMRun L).x e := by
          rw [Finset.sum_pair hene]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ ↦ hinv.feasible.nonneg a
  · push Not at hother
    have hge := hinv.single_leaf_ge_two_thirds u c hcu hc_leaf fun c' hc' ↦ by
      by_contra hne; exact hother c' hne hc'
    have hmem : s(u, c) ∈ (growingTreeMCMRun L).edges.toFinset.filter
        (fun e ↦ ∃ d, (growingTreeMCMRun L).parent d = some u ∧ e = s(u, d)) := by
      rw [Finset.mem_filter, List.mem_toFinset, hinv.edges_eq]
      exact ⟨(hinv.parent_edge c u hcu).2, c, hcu, rfl⟩
    calc (2 / 3 : ℝ) ≤ (growingTreeMCMRun L).x s(u, c) := hge
      _ ≤ _ := Finset.single_le_sum (fun a _ ↦ hinv.feasible.nonneg a) hmem

/-- Reverse weak duality for `prop:parentonly`: `∑_{u ∈ V} α(u) = ∑_{e ∈ E} x(e)`. -/
theorem parentOnlyDual_sum_eq_fracCard [DecidableEq V] {L : List (Sym2 V)}
    (hL : IsGrowingTreeArrival L) :
    ∑ u ∈ activeVertsFinset L, parentOnlyDual (growingTreeMCMRun L) u =
      fracCard L (growingTreeMCMRun L).x := by
  classical
  have hinv := growingTreeMCMRun_inv L hL
  rw [fracCard_eq_sum]
  unfold parentOnlyDual
  simp only [hinv.edges_eq]
  -- Swap sums: each edge `e ∈ L` has a unique parent `u ∈ activeVertsFinset L` with
  -- `∃ c, parent c = some u ∧ e = s(u, c)`.
  have hrew : ∀ u ∈ activeVertsFinset L,
      ∑ e ∈ L.toFinset.filter (fun e ↦ ∃ c, (growingTreeMCMRun L).parent c = some u ∧ e = s(u, c)),
          (growingTreeMCMRun L).x e =
        ∑ e ∈ L.toFinset,
          if ∃ c, (growingTreeMCMRun L).parent c = some u ∧ e = s(u, c)
          then (growingTreeMCMRun L).x e else 0 := fun u _ ↦ by
    rw [Finset.sum_filter]
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have heL : e ∈ L := List.mem_toFinset.mp he
  obtain ⟨p, c, rfl, hcp⟩ := hinv.edge_oriented e heL
  have hpA : p ∈ activeVertsFinset L :=
    mem_activeVertsFinset_iff.mpr (mem_activeVerts_iff.mpr ⟨s(p, c), heL, by simp⟩)
  rw [Finset.sum_eq_single p]
  · have hex : ∃ d, (growingTreeMCMRun L).parent d = some p ∧ s(p, c) = s(p, d) := ⟨c, hcp, rfl⟩
    rw [ite_eq_left hex]
  · intro u _ hup
    have hnot : ¬ ∃ d, (growingTreeMCMRun L).parent d = some u ∧ s(p, c) = s(u, d) := by
      rintro ⟨d, hdu, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
      · exact hup rfl
      · exact hinv.parent_asymm c p hcp hdu
    rw [ite_eq_right hnot]
  · intro habs; exact absurd hpA habs

theorem parentOnlyDual_nonneg [DecidableEq V] {L : List (Sym2 V)}
    (hL : IsGrowingTreeArrival L) (u : V) :
    0 ≤ parentOnlyDual (growingTreeMCMRun L) u := by
  have hinv := growingTreeMCMRun_inv L hL
  unfold parentOnlyDual
  exact Finset.sum_nonneg fun e _ ↦ hinv.feasible.nonneg e

theorem parentOnlyDual_approx_feasible [DecidableEq V] {L : List (Sym2 V)}
    (hL : IsGrowingTreeArrival L) {u v : V} (he : s(u, v) ∈ L) :
    (2 / 3 : ℝ) ≤ parentOnlyDual (growingTreeMCMRun L) u +
      parentOnlyDual (growingTreeMCMRun L) v := by
  have hinv := growingTreeMCMRun_inv L hL
  obtain ⟨p, c, heq, hcp⟩ := hinv.edge_oriented s(u, v) he
  have hpc : (2 / 3 : ℝ) ≤ parentOnlyDual (growingTreeMCMRun L) p +
      parentOnlyDual (growingTreeMCMRun L) c := by
    by_cases hcnl : (growingTreeMCMRun L).IsNonLeaf c
    · have hp_ge := nonleaf_dual_ge_one_third hL ⟨c, hcp⟩
      have hc_ge := nonleaf_dual_ge_one_third hL hcnl
      linarith
    · have hc_leaf : (growingTreeMCMRun L).IsLeaf c := by
        refine ⟨?_, hcnl⟩
        rw [hinv.edges_eq]
        exact mem_activeVerts_iff.mpr ⟨s(p, c), (hinv.parent_edge c p hcp).2, by simp⟩
      have hp_ge := nonleaf_adj_leaf_dual_ge_two_thirds hL hcp hc_leaf
      have hc_nn := parentOnlyDual_nonneg hL c
      linarith
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hpc
  · linarith

/-- Lemma `mcm_frac_2/3` (`main.tex:380-392`): Algorithm 1 (`alg:FracMCM`) is `2/3`-competitive
for online MCM with free disposal on Growing Trees. -/
theorem growingTreeMCMFracAlg_isCompetitive [DecidableEq V] :
    (growingTreeMCMFracAlg (V := V)).IsCompetitive (2 / 3) := by
  rw [FracOnlineAlg.isCompetitive_iff]
  intro L hL M hM
  have hsum := parentOnlyDual_sum_eq_fracCard hL
  exact primalDual_unweighted hL.simple hM (parentOnlyDual_nonneg hL) (le_of_eq hsum)
    (fun e he u v heq ↦ parentOnlyDual_approx_feasible hL (heq ▸ he))

/-- Theorem 1 (`thm:grwoingtreealg`, `main.tex:103-105`, `394-397`): There exists a
`2/3`-competitive randomized algorithm for online MCM with free disposal on Growing Trees. -/
theorem thm_growingTree_mcm_alg [DecidableEq V] :
    ∃ R : RandOnlineAlg V IsGrowingTreeArrival, R.IsCompetitive (2 / 3) :=
  rounding_growingTree growingTreeMCMFracAlg growingTreeMCMFracAlg_isCompetitive

end GrowingTreeAlg

/-! ### Section 4.2: Hardness of `2/3` for MCM on Growing Trees (`thm:growingtreehard`) -/

section GrowingTreeHard

variable {V : Type*}

/-- Adaptive adversary state after `k` rounds of the hard growing-tree construction `T_n`
(`main.tex:403-462`): `edges` is the prefix of length `2k`, `curr` is the current frontier
vertex `u_{k+1}`, and `spine`/`leaf` record the spine and leaf edges chosen in rounds `0..k-1`. -/
structure HardTreeState (V : Type*) where
  /-- Arrival prefix built so far. -/
  edges : List (Sym2 V)
  /-- Current frontier vertex `u_{k+1}` from which the next two children grow. -/
  curr : V
  /-- Spine edges `(u_i, u_{i+1})` for completed rounds `i < k`. -/
  spine : List (Sym2 V)
  /-- Leaf edges `(u_i, v_i)` for completed rounds `i < k`. -/
  leaf : List (Sym2 V)

/-- Run `k` adaptive rounds of the hard instance `T_n` against fractional algorithm `A` using
distinct vertices `vert 0, vert 1, ...` (`vert : ℕ ↪ V`). -/
noncomputable def hardTreeRun [DecidableEq V] (A : FracOnlineAlg V IsGrowingTreeArrival)
    (vert : ℕ ↪ V) : ℕ → HardTreeState V
  | 0 => { edges := [], curr := vert 0, spine := [], leaf := [] }
  | k + 1 => by
    classical
    exact
      let prev := hardTreeRun A vert k
      let a := vert (2 * k + 1)
      let b := vert (2 * k + 2)
      let eA := s(prev.curr, a)
      let eB := s(prev.curr, b)
      let edges' := prev.edges ++ [eA, eB]
      if A.frac edges' eB ≤ A.frac edges' eA then
        { edges := edges', curr := a, spine := prev.spine ++ [eA], leaf := prev.leaf ++ [eB] }
      else
        { edges := edges', curr := b, spine := prev.spine ++ [eB], leaf := prev.leaf ++ [eA] }

private theorem hardTreeRun_lengths [DecidableEq V] (A : FracOnlineAlg V IsGrowingTreeArrival)
    (vert : ℕ ↪ V) (k : ℕ) :
    (hardTreeRun A vert k).edges.length = 2 * k ∧
    (hardTreeRun A vert k).spine.length = k ∧
    (hardTreeRun A vert k).leaf.length = k := by
  induction k with
  | zero => simp [hardTreeRun]
  | succ k ih =>
    unfold hardTreeRun; dsimp only
    split_ifs <;> simp [ih.1, ih.2.1, ih.2.2] <;> omega

private theorem hardTreeRun_succ [DecidableEq V] (A : FracOnlineAlg V IsGrowingTreeArrival)
    (vert : ℕ ↪ V) (k : ℕ) :
    hardTreeRun A vert (k + 1) = by
      classical
      exact
        let prev := hardTreeRun A vert k
        let a := vert (2 * k + 1)
        let b := vert (2 * k + 2)
        let eA := s(prev.curr, a)
        let eB := s(prev.curr, b)
        let edges' := prev.edges ++ [eA, eB]
        if A.frac edges' eB ≤ A.frac edges' eA then
          { edges := edges', curr := a, spine := prev.spine ++ [eA], leaf := prev.leaf ++ [eB] }
        else
          { edges := edges', curr := b, spine := prev.spine ++ [eB], leaf := prev.leaf ++ [eA] } :=
  rfl

private theorem hardTreeRun_prefix [DecidableEq V] (A : FracOnlineAlg V IsGrowingTreeArrival)
    (vert : ℕ ↪ V) :
    ∀ {k m : ℕ}, k ≤ m →
      (hardTreeRun A vert k).edges <+: (hardTreeRun A vert m).edges ∧
      (hardTreeRun A vert k).spine <+: (hardTreeRun A vert m).spine ∧
      (hardTreeRun A vert k).leaf <+: (hardTreeRun A vert m).leaf := by
  intro k m hkm
  induction hkm with
  | refl => exact ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl⟩
  | @step m _ ih =>
    rw [hardTreeRun_succ]; dsimp only
    split_ifs <;> refine ⟨ih.1.trans ⟨_, rfl⟩, ih.2.1.trans ⟨_, rfl⟩, ih.2.2.trans ⟨_, rfl⟩⟩

private theorem hardTreeRun_curr_idx [DecidableEq V] (A : FracOnlineAlg V IsGrowingTreeArrival)
    (vert : ℕ ↪ V) (k : ℕ) :
    ∃ idx ≤ 2 * k, (hardTreeRun A vert k).curr = vert idx ∧
      (k = 0 ∨ (hardTreeRun A vert k).curr ∈ activeVerts (hardTreeRun A vert k).edges) := by
  induction k with
  | zero => exact ⟨0, le_rfl, rfl, Or.inl rfl⟩
  | succ k _ =>
    unfold hardTreeRun; dsimp only
    split_ifs
    · exact ⟨2 * k + 1, by omega, rfl, Or.inr (mem_activeVerts_iff.mpr
        ⟨s((hardTreeRun A vert k).curr, vert (2 * k + 1)), by simp, by simp⟩)⟩
    · exact ⟨2 * k + 2, by omega, rfl, Or.inr (mem_activeVerts_iff.mpr
        ⟨s((hardTreeRun A vert k).curr, vert (2 * k + 2)), by simp, by simp⟩)⟩

private theorem hardTreeRun_active_bound [DecidableEq V] (A : FracOnlineAlg V IsGrowingTreeArrival)
    (vert : ℕ ↪ V) (k : ℕ) :
    ∀ w ∈ activeVerts (hardTreeRun A vert k).edges, ∃ idx ≤ 2 * k, w = vert idx := by
  induction k with
  | zero => intro w hw; simp [hardTreeRun] at hw
  | succ k ih =>
    intro w hw
    obtain ⟨idx, hidx, hcurr, _⟩ := hardTreeRun_curr_idx A vert k
    unfold hardTreeRun at hw; dsimp only at hw
    have hrew : ∀ (c : Prop) [Decidable c] (s₁ s₂ : HardTreeState V),
        s₁.edges = (hardTreeRun A vert k).edges ++
          [s((hardTreeRun A vert k).curr, vert (2 * k + 1)),
           s((hardTreeRun A vert k).curr, vert (2 * k + 2))] →
        s₂.edges = (hardTreeRun A vert k).edges ++
          [s((hardTreeRun A vert k).curr, vert (2 * k + 1)),
           s((hardTreeRun A vert k).curr, vert (2 * k + 2))] →
        (if c then s₁ else s₂).edges = (hardTreeRun A vert k).edges ++
          [s((hardTreeRun A vert k).curr, vert (2 * k + 1)),
           s((hardTreeRun A vert k).curr, vert (2 * k + 2))] := by
      intro c _ s₁ s₂ h1 h2; split_ifs <;> assumption
    rw [hrew _ _ _ rfl rfl] at hw
    obtain ⟨e, he, hwe⟩ := mem_activeVerts_iff.mp hw
    rcases List.mem_append.mp he with he_old | he_new
    · obtain ⟨j, hj, rfl⟩ := ih w (mem_activeVerts_iff.mpr ⟨e, he_old, hwe⟩)
      exact ⟨j, by omega, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he_new
      rcases he_new with rfl | rfl
      · rcases Sym2.mem_iff.mp hwe with rfl | rfl
        · exact ⟨idx, by omega, hcurr⟩
        · exact ⟨2 * k + 1, by omega, rfl⟩
      · rcases Sym2.mem_iff.mp hwe with rfl | rfl
        · exact ⟨idx, by omega, hcurr⟩
        · exact ⟨2 * k + 2, by omega, rfl⟩

private theorem isGrowingTreeArrival_append_pair {L : List (Sym2 V)} {c a b : V}
    (hL : IsGrowingTreeArrival L) (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b)
    (ha : a ∉ activeVerts L) (hb : b ∉ activeVerts L)
    (hc : L = [] ∨ c ∈ activeVerts L) :
    IsGrowingTreeArrival (L ++ [s(c, a), s(c, b)]) := by
  have h1 : IsGrowingTreeArrival (L ++ [s(c, a)]) := by
    have ha_notL : s(c, a) ∉ L := fun hm ↦ ha (mem_activeVerts_iff.mpr ⟨s(c, a), hm, by simp⟩)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact List.nodup_append.mpr ⟨hL.simple.nodup, List.nodup_singleton _,
        fun x hx y hy hxy ↦ ha_notL (by rw [← List.mem_singleton.mp hy, ← hxy]; exact hx)⟩
    · intro e he; rcases List.mem_append.mp he with h | h
      · exact hL.simple.not_isDiag e h
      · rw [List.mem_singleton.mp h]; simpa [Sym2.mk_isDiag_iff] using hca
    · intro i hi hlt
      by_cases hltL : i < L.length
      · obtain ⟨u, v, heq, hu, hv⟩ := hL.grow i hi hltL
        refine ⟨u, v, ?_, ?_, ?_⟩
        · rwa [List.getElem_append_left hltL]
        · rwa [List.take_append_of_le_length (le_of_lt hltL)]
        · rwa [List.take_append_of_le_length (le_of_lt hltL)]
      · have hi_eq : i = L.length := by simp at hlt; omega
        subst hi_eq
        rcases hc with hnil | hcA
        · simp [hnil] at hi
        · refine ⟨c, a, by simp, ?_, ?_⟩
          · rwa [List.take_left]
          · rwa [List.take_left]
  have h2 : IsGrowingTreeArrival ((L ++ [s(c, a)]) ++ [s(c, b)]) := by
    have hb_not1 : b ∉ activeVerts (L ++ [s(c, a)]) := by
      intro hm; obtain ⟨e, he, hbe⟩ := mem_activeVerts_iff.mp hm
      rcases List.mem_append.mp he with heL | heS
      · exact hb (mem_activeVerts_iff.mpr ⟨e, heL, hbe⟩)
      · rw [List.mem_singleton.mp heS, Sym2.mem_iff] at hbe
        rcases hbe with rfl | rfl
        · exact hcb rfl
        · exact hab rfl
    have hcb_not1 : s(c, b) ∉ L ++ [s(c, a)] := fun hm ↦
      hb_not1 (mem_activeVerts_iff.mpr ⟨s(c, b), hm, by simp⟩)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact List.nodup_append.mpr ⟨h1.simple.nodup, List.nodup_singleton _,
        fun x hx y hy hxy ↦ hcb_not1 (by rw [← List.mem_singleton.mp hy, ← hxy]; exact hx)⟩
    · intro e he; rcases List.mem_append.mp he with h | h
      · exact h1.simple.not_isDiag e h
      · rw [List.mem_singleton.mp h]; simpa [Sym2.mk_isDiag_iff] using hcb
    · intro i hi hlt
      by_cases hlt1 : i < (L ++ [s(c, a)]).length
      · obtain ⟨u, v, heq, hu, hv⟩ := h1.grow i hi hlt1
        refine ⟨u, v, ?_, ?_, ?_⟩
        · rwa [List.getElem_append_left hlt1]
        · rwa [List.take_append_of_le_length (le_of_lt hlt1)]
        · rwa [List.take_append_of_le_length (le_of_lt hlt1)]
      · have hi_eq : i = (L ++ [s(c, a)]).length := by simp at hlt hlt1 ⊢; omega
        subst hi_eq
        refine ⟨c, b, by simp, ?_, ?_⟩
        · rw [List.take_left]
          exact mem_activeVerts_iff.mpr ⟨s(c, a), by simp, by simp⟩
        · rwa [List.take_left]
  simpa [List.append_assoc] using h2

theorem hardTreeRun_isGrowingTreeArrival [DecidableEq V]
    (A : FracOnlineAlg V IsGrowingTreeArrival) (vert : ℕ ↪ V) (k : ℕ) :
    IsGrowingTreeArrival (hardTreeRun A vert k).edges := by
  induction k with
  | zero =>
    unfold hardTreeRun; dsimp only
    refine ⟨⟨List.nodup_nil, fun _ h ↦ by simp at h⟩, fun _ _ h ↦ by simp at h⟩
  | succ k ih =>
    obtain ⟨idx, hidx, hcurr, hcur_act⟩ := hardTreeRun_curr_idx A vert k
    have hca : (hardTreeRun A vert k).curr ≠ vert (2 * k + 1) := by
      rw [hcurr]; exact fun h ↦ by have := vert.injective h; omega
    have hcb : (hardTreeRun A vert k).curr ≠ vert (2 * k + 2) := by
      rw [hcurr]; exact fun h ↦ by have := vert.injective h; omega
    have hab : vert (2 * k + 1) ≠ vert (2 * k + 2) := fun h ↦ by
      have := vert.injective h; omega
    have ha : vert (2 * k + 1) ∉ activeVerts (hardTreeRun A vert k).edges := fun hm ↦ by
      obtain ⟨j, hj, heq⟩ := hardTreeRun_active_bound A vert k _ hm
      have := vert.injective heq; omega
    have hb : vert (2 * k + 2) ∉ activeVerts (hardTreeRun A vert k).edges := fun hm ↦ by
      obtain ⟨j, hj, heq⟩ := hardTreeRun_active_bound A vert k _ hm
      have := vert.injective heq; omega
    have hc : (hardTreeRun A vert k).edges = [] ∨
        (hardTreeRun A vert k).curr ∈ activeVerts (hardTreeRun A vert k).edges := by
      rcases hcur_act with rfl | hact
      · exact Or.inl rfl
      · exact Or.inr hact
    have hpair := isGrowingTreeArrival_append_pair ih hca hcb hab ha hb hc
    unfold hardTreeRun; dsimp only; split_ifs <;> exact hpair

private theorem frac_monotone_of_prefix [DecidableEq V] (A : FracOnlineAlg V IsGrowingTreeArrival)
    {L₁ L₂ : List (Sym2 V)} (hpre : L₁ <+: L₂) (hL₂ : IsGrowingTreeArrival L₂)
    {e : Sym2 V} (he : e ∈ L₁) :
    A.frac L₂ e ≤ A.frac L₁ e := by
  obtain ⟨t, rfl⟩ := hpre
  induction t using List.reverseRecOn with
  | nil => simp
  | append_singleton t a ih =>
    rw [← List.append_assoc] at hL₂ ⊢
    have h1 := A.disposal (L₁ ++ t) a hL₂ e (List.mem_append_left _ he)
    have h2 := ih hL₂.of_append_singleton
    linarith

private theorem hardTreeRun_round_spec [DecidableEq V] (A : FracOnlineAlg V IsGrowingTreeArrival)
    (vert : ℕ ↪ V) (n : ℕ) (i : ℕ) (hi : i < n) :
    ((hardTreeRun A vert n).spine[i]'(by rw [(hardTreeRun_lengths A vert n).2.1]; exact hi)) ≠
      ((hardTreeRun A vert n).leaf[i]'(by rw [(hardTreeRun_lengths A vert n).2.2]; exact hi)) ∧
    ((hardTreeRun A vert n).spine[i]'(by rw [(hardTreeRun_lengths A vert n).2.1]; exact hi)) =
      s((hardTreeRun A vert i).curr, (hardTreeRun A vert (i + 1)).curr) ∧
    (hardTreeRun A vert i).curr ∈
      ((hardTreeRun A vert n).leaf[i]'(by rw [(hardTreeRun_lengths A vert n).2.2]; exact hi)) ∧
    (∃ v, ((hardTreeRun A vert n).leaf[i]'(by rw [(hardTreeRun_lengths A vert n).2.2]; exact hi)) =
        s((hardTreeRun A vert i).curr, v) ∧
      (v = vert (2 * i + 1) ∨ v = vert (2 * i + 2)) ∧ v ≠ (hardTreeRun A vert (i + 1)).curr) ∧
    (hardTreeRun A vert (i + 1)).edges = (hardTreeRun A vert i).edges ++
      [s((hardTreeRun A vert i).curr, vert (2 * i + 1)),
       s((hardTreeRun A vert i).curr, vert (2 * i + 2))] ∧
    ((hardTreeRun A vert (i + 1)).edges = (hardTreeRun A vert i).edges ++
        [((hardTreeRun A vert n).spine[i]'(by rw [(hardTreeRun_lengths A vert n).2.1]; exact hi)),
         ((hardTreeRun A vert n).leaf[i]'(by rw [(hardTreeRun_lengths A vert n).2.2]; exact hi))] ∨
      (hardTreeRun A vert (i + 1)).edges = (hardTreeRun A vert i).edges ++
        [((hardTreeRun A vert n).leaf[i]'(by rw [(hardTreeRun_lengths A vert n).2.2]; exact hi)),
         ((hardTreeRun A vert n).spine[i]'(by
           rw [(hardTreeRun_lengths A vert n).2.1]; exact hi))]) ∧
    A.frac (hardTreeRun A vert (i + 1)).edges
      ((hardTreeRun A vert n).leaf[i]'(by rw [(hardTreeRun_lengths A vert n).2.2]; exact hi)) ≤
      A.frac (hardTreeRun A vert (i + 1)).edges
        ((hardTreeRun A vert n).spine[i]'(by
          rw [(hardTreeRun_lengths A vert n).2.1]; exact hi)) := by
  have hpre := hardTreeRun_prefix A vert (Nat.succ_le_of_lt hi)
  have hsp_len : (hardTreeRun A vert i).spine.length = i := (hardTreeRun_lengths A vert i).2.1
  have hlf_len : (hardTreeRun A vert i).leaf.length = i := (hardTreeRun_lengths A vert i).2.2
  have hex_eq : ((hardTreeRun A vert n).spine[i]'(by
      rw [(hardTreeRun_lengths A vert n).2.1]; exact hi)) =
      (hardTreeRun A vert (i + 1)).spine[i]'(by
        rw [(hardTreeRun_lengths A vert (i + 1)).2.1]; omega) := by
    have hlen : i < (hardTreeRun A vert (i + 1)).spine.length := by
      rw [(hardTreeRun_lengths A vert (i + 1)).2.1]; omega
    exact (hpre.2.1.getElem hlen).symm
  have hey_eq : ((hardTreeRun A vert n).leaf[i]'(by
      rw [(hardTreeRun_lengths A vert n).2.2]; exact hi)) =
      (hardTreeRun A vert (i + 1)).leaf[i]'(by
        rw [(hardTreeRun_lengths A vert (i + 1)).2.2]; omega) := by
    have hlen : i < (hardTreeRun A vert (i + 1)).leaf.length := by
      rw [(hardTreeRun_lengths A vert (i + 1)).2.2]; omega
    exact (hpre.2.2.getElem hlen).symm
  obtain ⟨idx, hidx, hcurr, _⟩ := hardTreeRun_curr_idx A vert i
  have hca : (hardTreeRun A vert i).curr ≠ vert (2 * i + 1) := by
    rw [hcurr]; exact fun h ↦ by have := vert.injective h; omega
  have hcb : (hardTreeRun A vert i).curr ≠ vert (2 * i + 2) := by
    rw [hcurr]; exact fun h ↦ by have := vert.injective h; omega
  have hab : vert (2 * i + 1) ≠ vert (2 * i + 2) := fun h ↦ by
    have := vert.injective h; omega
  have hene : s((hardTreeRun A vert i).curr, vert (2 * i + 1)) ≠
      s((hardTreeRun A vert i).curr, vert (2 * i + 2)) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hab h2
    · exact hcb h1
  rw [hex_eq, hey_eq]
  have hstep : ∀ (x : Sym2 V) (y : Sym2 V),
      (((hardTreeRun A vert i).spine ++ [x])[i]'(by simp [hsp_len])) = x ∧
      (((hardTreeRun A vert i).leaf ++ [y])[i]'(by simp [hlf_len])) = y := fun x y ↦ by
    constructor
    · rw [List.getElem_append_right (le_of_eq hsp_len)]; simp [hsp_len]
    · rw [List.getElem_append_right (le_of_eq hlf_len)]; simp [hlf_len]
  set ea := s((hardTreeRun A vert i).curr, vert (2 * i + 1))
  set eb := s((hardTreeRun A vert i).curr, vert (2 * i + 2))
  set Lnext := (hardTreeRun A vert i).edges ++ [ea, eb]
  by_cases hle : A.frac Lnext eb ≤ A.frac Lnext ea
  · have hsp_eq : (hardTreeRun A vert (i + 1)).spine[i]'(by
        rw [(hardTreeRun_lengths A vert (i + 1)).2.1]; omega) = ea := by
      have h1 : (hardTreeRun A vert (i + 1)).spine = (hardTreeRun A vert i).spine ++ [ea] := by
        rw [hardTreeRun_succ]; dsimp only; rw [ite_eq_left hle]
      simp only [h1]; exact (hstep ea eb).1
    have hlf_eq : (hardTreeRun A vert (i + 1)).leaf[i]'(by
        rw [(hardTreeRun_lengths A vert (i + 1)).2.2]; omega) = eb := by
      have h2 : (hardTreeRun A vert (i + 1)).leaf = (hardTreeRun A vert i).leaf ++ [eb] := by
        rw [hardTreeRun_succ]; dsimp only; rw [ite_eq_left hle]
      simp only [h2]; exact (hstep ea eb).2
    have hcurr_eq : (hardTreeRun A vert (i + 1)).curr = vert (2 * i + 1) := by
      rw [hardTreeRun_succ]; dsimp only; rw [ite_eq_left hle]
    have hedg_eq : (hardTreeRun A vert (i + 1)).edges = Lnext := by
      rw [hardTreeRun_succ]; dsimp only; rw [ite_eq_left hle]
    rw [hsp_eq, hlf_eq, hcurr_eq, hedg_eq]
    exact ⟨hene, rfl, by simp [eb], ⟨vert (2 * i + 2), rfl, Or.inr rfl, hab.symm⟩, rfl,
      Or.inl rfl, hle⟩
  · have hsp_eq : (hardTreeRun A vert (i + 1)).spine[i]'(by
        rw [(hardTreeRun_lengths A vert (i + 1)).2.1]; omega) = eb := by
      have h1 : (hardTreeRun A vert (i + 1)).spine = (hardTreeRun A vert i).spine ++ [eb] := by
        rw [hardTreeRun_succ]; dsimp only; rw [ite_eq_right hle]
      simp only [h1]; exact (hstep eb ea).1
    have hlf_eq : (hardTreeRun A vert (i + 1)).leaf[i]'(by
        rw [(hardTreeRun_lengths A vert (i + 1)).2.2]; omega) = ea := by
      have h2 : (hardTreeRun A vert (i + 1)).leaf = (hardTreeRun A vert i).leaf ++ [ea] := by
        rw [hardTreeRun_succ]; dsimp only; rw [ite_eq_right hle]
      simp only [h2]; exact (hstep eb ea).2
    have hcurr_eq : (hardTreeRun A vert (i + 1)).curr = vert (2 * i + 2) := by
      rw [hardTreeRun_succ]; dsimp only; rw [ite_eq_right hle]
    have hedg_eq : (hardTreeRun A vert (i + 1)).edges = Lnext := by
      rw [hardTreeRun_succ]; dsimp only; rw [ite_eq_right hle]
    rw [hsp_eq, hlf_eq, hcurr_eq, hedg_eq]
    exact ⟨hene.symm, rfl, by simp [ea], ⟨vert (2 * i + 1), rfl, Or.inl rfl, hab⟩, rfl,
      Or.inr rfl, le_of_lt (not_le.mp hle)⟩

private theorem hardTreeRun_edges_sum [DecidableEq V]
    (A : FracOnlineAlg V IsGrowingTreeArrival) (vert : ℕ ↪ V) (n : ℕ) :
    ∀ k (hkn : k ≤ n),
      ∑ e ∈ (hardTreeRun A vert k).edges.toFinset, A.frac (hardTreeRun A vert n).edges e =
        ∑ i : Fin k,
          (A.frac (hardTreeRun A vert n).edges
            ((hardTreeRun A vert n).spine[i.1]'(by
              rw [(hardTreeRun_lengths A vert n).2.1]; have := i.2; omega)) +
           A.frac (hardTreeRun A vert n).edges
            ((hardTreeRun A vert n).leaf[i.1]'(by
              rw [(hardTreeRun_lengths A vert n).2.2]; have := i.2; omega))) := by
  intro k hkn
  induction k with
  | zero => simp [hardTreeRun]
  | succ k ih =>
    have hspec := hardTreeRun_round_spec A vert n k hkn
    set st_k := hardTreeRun A vert k
    set st_k1 := hardTreeRun A vert (k + 1)
    set st_n := hardTreeRun A vert n
    set ex := st_n.spine[k]'(by rw [(hardTreeRun_lengths A vert n).2.1]; exact hkn)
    set ey := st_n.leaf[k]'(by rw [(hardTreeRun_lengths A vert n).2.2]; exact hkn)
    have hgt_k1 := hardTreeRun_isGrowingTreeArrival A vert (k + 1)
    have hnd := hgt_k1.simple.nodup
    have hset : st_k1.edges.toFinset = insert ex (insert ey st_k.edges.toFinset) := by
      ext a
      rcases hspec.2.2.2.2.2.1 with heq | heq <;>
        simp [st_k1, st_k, ex, ey, heq, or_left_comm]
    have hnot_old : ex ∉ st_k.edges ∧ ey ∉ st_k.edges := by
      rcases hspec.2.2.2.2.2.1 with heq | heq <;> rw [heq] at hnd
      · rw [List.nodup_append] at hnd
        exact ⟨fun hm ↦ hnd.2.2 ex hm ex (by simp) rfl, fun hm ↦ hnd.2.2 ey hm ey (by simp) rfl⟩
      · rw [List.nodup_append] at hnd
        exact ⟨fun hm ↦ hnd.2.2 ex hm ex (by simp) rfl, fun hm ↦ hnd.2.2 ey hm ey (by simp) rfl⟩
    rw [hset, Finset.sum_insert (by simp [hspec.1, hnot_old.1]),
      Finset.sum_insert (by simp [hnot_old.2]), ih (Nat.le_of_succ_le hkn),
      Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    dsimp only [ex, ey, st_n]
    ring

/-- Quantitative finite-`n` hardness bound for Section 4.2 (`main.tex:441-460`): for every
fractional algorithm `A` on Growing Trees and every `n ≥ 1`, the adaptive instance `T_n` has
an integral matching of size `n` while `A` achieves fractional size at most `(2/3) n + 2/3`. -/
theorem hardTreeRun_bound [DecidableEq V] (A : FracOnlineAlg V IsGrowingTreeArrival)
    (vert : ℕ ↪ V) {n : ℕ} (hn : 1 ≤ n) :
    ∃ M : Finset (Sym2 V),
      IsEdgeMatching (hardTreeRun A vert n).edges M ∧
      M.card = n ∧
      fracCard (hardTreeRun A vert n).edges (A.frac (hardTreeRun A vert n).edges) ≤
        (2 / 3 : ℝ) * n + 2 / 3 := by
  set st_n := hardTreeRun A vert n
  have hgt_n : IsGrowingTreeArrival st_n.edges := hardTreeRun_isGrowingTreeArrival A vert n
  -- Construct the optimal matching `M = { ey i | i < n }` of size `n`.
  let eyFn : Fin n → Sym2 V := fun i ↦
    st_n.leaf[i.1]'(by rw [(hardTreeRun_lengths A vert n).2.2]; exact i.2)
  let exFn : Fin n → Sym2 V := fun i ↦
    st_n.spine[i.1]'(by rw [(hardTreeRun_lengths A vert n).2.1]; exact i.2)
  have hey_mem : ∀ i : Fin n, eyFn i ∈ st_n.edges := fun i ↦ by
    have hsp := hardTreeRun_round_spec A vert n i.1 i.2
    have hpre := (hardTreeRun_prefix A vert (Nat.succ_le_of_lt i.2)).1
    dsimp only [eyFn, st_n]
    rcases hsp.2.2.2.2.2.1 with heq | heq
    · exact hpre.subset (by rw [heq]; simp)
    · exact hpre.subset (by rw [heq]; simp)
  have hey_disj : ∀ i j : Fin n, i ≠ j → ∀ w, w ∈ eyFn i → w ∉ eyFn j := by
    have hlt_disj : ∀ i j : Fin n, i.1 < j.1 → ∀ w, w ∈ eyFn i → w ∉ eyFn j := by
      intro i j hij w hwi hwj
      dsimp only [eyFn, st_n] at hwi hwj
      have hspi := hardTreeRun_round_spec A vert n i.1 i.2
      have hspj := hardTreeRun_round_spec A vert n j.1 j.2
      obtain ⟨vi, hvi_eq, hvi_idx, hvi_ne⟩ := hspi.2.2.2.1
      obtain ⟨vj, hvj_eq, hvj_idx, _⟩ := hspj.2.2.2.1
      have hcurr_pos : ∀ m, 1 ≤ m →
          (hardTreeRun A vert m).curr = vert (2 * (m - 1) + 1) ∨
          (hardTreeRun A vert m).curr = vert (2 * (m - 1) + 2) := by
        intro m hm
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        simp only [Nat.succ_sub_one]
        rw [hardTreeRun_succ]; dsimp only; split_ifs
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hcurr_j_idx := hcurr_pos j.1 (by omega)
      obtain ⟨idxi, hidxi, hcurri, _⟩ := hardTreeRun_curr_idx A vert i.1
      rw [hvi_eq, Sym2.mem_iff] at hwi
      rw [hvj_eq, Sym2.mem_iff] at hwj
      rcases hwi with rfl | rfl <;> rcases hwj with h | h
      · rw [hcurri] at h
        rcases hcurr_j_idx with hc | hc <;> rw [hc] at h <;>
          have := vert.injective h <;> omega
      · rw [hcurri] at h
        rcases hvj_idx with hv | hv <;> rw [hv] at h <;>
          have := vert.injective h <;> omega
      · by_cases hji : j.1 = i.1 + 1
        · rw [hji] at h; exact hvi_ne h
        · rcases hvi_idx with h1 | h1 <;> rcases hcurr_j_idx with h2 | h2 <;>
            rw [h1, h2] at h <;> have := vert.injective h <;> omega
      · rcases hvi_idx with h1 | h1 <;> rcases hvj_idx with h2 | h2 <;>
          rw [h1, h2] at h <;> have := vert.injective h <;> omega
    intro i j hij w hwi hwj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact hlt_disj i j hlt w hwi hwj
    · exact hlt_disj j i hgt w hwj hwi
  have hey_inj : Function.Injective eyFn := by
    intro i j heq
    by_contra hne
    have hspi := hardTreeRun_round_spec A vert n i.1 i.2
    exact hey_disj i j hne (hardTreeRun A vert i.1).curr hspi.2.2.1 (heq ▸ hspi.2.2.1)
  refine ⟨Finset.univ.image eyFn, ?_, ?_, ?_⟩
  · refine ⟨fun e he ↦ ?_, fun e he ↦ ?_, fun e₁ h1 e₂ h2 hne w hw1 hw2 ↦ ?_⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he; exact hey_mem i
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
      exact hgt_n.simple.not_isDiag _ (hey_mem i)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h2
      exact hey_disj i j (fun hij ↦ hne (congrArg eyFn hij)) w hw1 hw2
  · rw [Finset.card_image_of_injective _ hey_inj, Finset.card_univ, Fintype.card_fin]
  · let xFin : Fin n → ℝ := fun i ↦ A.frac st_n.edges (exFn i)
    let yFin : Fin n → ℝ := fun i ↦ A.frac st_n.edges (eyFn i)
    let xMid : Fin n → ℝ := fun i ↦ A.frac (hardTreeRun A vert (i.1 + 1)).edges (exFn i)
    let yMid : Fin n → ℝ := fun i ↦ A.frac (hardTreeRun A vert (i.1 + 1)).edges (eyFn i)
    have hcard_eq : fracCard st_n.edges (A.frac st_n.edges) =
        ∑ i : Fin n, (xFin i + yFin i) := by
      rw [fracCard_eq_sum]
      exact hardTreeRun_edges_sum A vert n n le_rfl
    have hpoint : ∀ i : Fin n,
        (3 / 2 : ℝ) * (xFin i + yFin i) ≤ xFin i + xMid i + yMid i := fun i ↦ by
      have hspi := hardTreeRun_round_spec A vert n i.1 i.2
      have hpre := (hardTreeRun_prefix A vert (Nat.succ_le_of_lt i.2)).1
      have hex_in : exFn i ∈ (hardTreeRun A vert (i.1 + 1)).edges := by
        dsimp only [exFn, st_n]; rcases hspi.2.2.2.2.2.1 with h | h <;> rw [h] <;> simp
      have hey_in : eyFn i ∈ (hardTreeRun A vert (i.1 + 1)).edges := by
        dsimp only [eyFn, st_n]; rcases hspi.2.2.2.2.2.1 with h | h <;> rw [h] <;> simp
      have hx_le : xFin i ≤ xMid i := frac_monotone_of_prefix A hpre hgt_n hex_in
      have hy_le : yFin i ≤ yMid i := frac_monotone_of_prefix A hpre hgt_n hey_in
      have hyx : yMid i ≤ xMid i := hspi.2.2.2.2.2.2
      linarith
    have htri : ∀ i : Fin n, (hi0 : 0 < i.1) →
        xFin ⟨i.1 - 1, by omega⟩ + xMid i + yMid i ≤ 1 := by
      intro i hi0
      have hgt_i1 := hardTreeRun_isGrowingTreeArrival A vert (i.1 + 1)
      have hspi := hardTreeRun_round_spec A vert n i.1 i.2
      have hsp_prev := hardTreeRun_round_spec A vert n (i.1 - 1) (by omega)
      have hi_eq : (i.1 - 1) + 1 = i.1 := by omega
      have hpre_prev : (hardTreeRun A vert i.1).edges <+:
          (hardTreeRun A vert (i.1 + 1)).edges :=
        (hardTreeRun_prefix A vert (Nat.le_succ i.1)).1
      have hex_prev_in_i : exFn ⟨i.1 - 1, by omega⟩ ∈ (hardTreeRun A vert i.1).edges := by
        dsimp only [exFn, st_n]
        rcases hsp_prev.2.2.2.2.2.1 with h | h <;> rw [hi_eq] at h <;> rw [h] <;> simp
      have hex_prev_in_i1 : exFn ⟨i.1 - 1, by omega⟩ ∈ (hardTreeRun A vert (i.1 + 1)).edges :=
        hpre_prev.subset hex_prev_in_i
      have hpre_i1n := (hardTreeRun_prefix A vert (Nat.succ_le_of_lt i.2)).1
      have hmono : xFin ⟨i.1 - 1, by omega⟩ ≤
          A.frac (hardTreeRun A vert (i.1 + 1)).edges (exFn ⟨i.1 - 1, by omega⟩) :=
        frac_monotone_of_prefix A hpre_i1n hgt_n hex_prev_in_i1
      set u := (hardTreeRun A vert i.1).curr
      have hmem_prev : u ∈ exFn ⟨i.1 - 1, by omega⟩ := by
        dsimp only [exFn, st_n]; have hEq := hsp_prev.2.1; rw [hi_eq] at hEq; rw [hEq]; simp [u]
      have hmem_ex : u ∈ exFn i := by dsimp only [exFn, st_n]; rw [hspi.2.1]; simp [u]
      have hmem_ey : u ∈ eyFn i := hspi.2.2.1
      have hnd_i1 := hgt_i1.simple.nodup
      have hne_px : exFn ⟨i.1 - 1, by omega⟩ ≠ exFn i := by
        dsimp only [exFn, st_n]
        rcases hspi.2.2.2.2.2.1 with h | h <;> rw [h, List.nodup_append] at hnd_i1 <;>
          exact fun heq ↦ hnd_i1.2.2 _ hex_prev_in_i _ (by simp) heq
      have hne_py : exFn ⟨i.1 - 1, by omega⟩ ≠ eyFn i := by
        dsimp only [exFn, eyFn, st_n]
        rcases hspi.2.2.2.2.2.1 with h | h <;> rw [h, List.nodup_append] at hnd_i1 <;>
          exact fun heq ↦ hnd_i1.2.2 _ hex_prev_in_i _ (by simp) heq
      have hne_xy : exFn i ≠ eyFn i := hspi.1
      have hex_in_i1 : exFn i ∈ (hardTreeRun A vert (i.1 + 1)).edges := by
        dsimp only [exFn, st_n]; rcases hspi.2.2.2.2.2.1 with h | h <;> rw [h] <;> simp
      have hey_in_i1 : eyFn i ∈ (hardTreeRun A vert (i.1 + 1)).edges := by
        dsimp only [eyFn, st_n]; rcases hspi.2.2.2.2.2.1 with h | h <;> rw [h] <;> simp
      have hsub : {exFn ⟨i.1 - 1, by omega⟩, exFn i, eyFn i} ⊆
          (hardTreeRun A vert (i.1 + 1)).edges.toFinset.filter (u ∈ ·) := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rw [Finset.mem_filter, List.mem_toFinset]
        rcases he with rfl | rfl | rfl
        · exact ⟨hex_prev_in_i1, hmem_prev⟩
        · exact ⟨hex_in_i1, hmem_ex⟩
        · exact ⟨hey_in_i1, hmem_ey⟩
      have hsum3 :
          A.frac (hardTreeRun A vert (i.1 + 1)).edges (exFn ⟨i.1 - 1, by omega⟩) +
            xMid i + yMid i ≤ 1 := by
        have hle1 := (A.feasible _ hgt_i1).incident_le_one u
        rw [incidentSum_eq_sum] at hle1
        have h3 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ ↦
          (A.feasible _ hgt_i1).nonneg a
        rw [Finset.sum_insert (by simp [hne_px, hne_py]),
          Finset.sum_insert (by simp [hne_xy]), Finset.sum_singleton] at h3
        linarith
      linarith
    have hbase0 : xMid ⟨0, by omega⟩ + yMid ⟨0, by omega⟩ ≤ 1 := by
      have hgt_1 := hardTreeRun_isGrowingTreeArrival A vert 1
      have hsp0 := hardTreeRun_round_spec A vert n 0 (by omega)
      set u0 := (hardTreeRun A vert 0).curr
      have hex_in : exFn ⟨0, by omega⟩ ∈ (hardTreeRun A vert 1).edges := by
        dsimp only [exFn, st_n]; rcases hsp0.2.2.2.2.2.1 with h | h <;> rw [h] <;> simp
      have hey_in : eyFn ⟨0, by omega⟩ ∈ (hardTreeRun A vert 1).edges := by
        dsimp only [eyFn, st_n]; rcases hsp0.2.2.2.2.2.1 with h | h <;> rw [h] <;> simp
      have hsub : {exFn ⟨0, by omega⟩, eyFn ⟨0, by omega⟩} ⊆
          (hardTreeRun A vert 1).edges.toFinset.filter (u0 ∈ ·) := by
        intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rw [Finset.mem_filter, List.mem_toFinset]
        rcases he with rfl | rfl
        · exact ⟨hex_in, by dsimp only [exFn, st_n]; rw [hsp0.2.1]; simp [u0]⟩
        · exact ⟨hey_in, hsp0.2.2.1⟩
      have hle1 := (A.feasible _ hgt_1).incident_le_one u0
      rw [incidentSum_eq_sum] at hle1
      have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ ↦
        (A.feasible _ hgt_1).nonneg a
      rw [Finset.sum_pair hsp0.1] at h2
      linarith
    have hlast : xFin ⟨n - 1, by omega⟩ ≤ 1 := by
      have hspL := hardTreeRun_round_spec A vert n (n - 1) (by omega)
      have hle1 := (A.feasible _ hgt_n).incident_le_one (hardTreeRun A vert (n - 1)).curr
      rw [incidentSum_eq_sum] at hle1
      have hex_in : exFn ⟨n - 1, by omega⟩ ∈ st_n.edges := by
        have hpre := (hardTreeRun_prefix A vert (by omega : (n - 1) + 1 ≤ n)).1
        dsimp only [exFn, st_n]
        rcases hspL.2.2.2.2.2.1 with h | h <;> exact hpre.subset (by rw [h]; simp)
      have hmem : exFn ⟨n - 1, by omega⟩ ∈ st_n.edges.toFinset.filter
          ((hardTreeRun A vert (n - 1)).curr ∈ ·) :=
        Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr hex_in, by dsimp only [exFn, st_n]; rw [hspL.2.1]; simp⟩
      exact (Finset.single_le_sum (fun a _ ↦ (A.feasible _ hgt_n).nonneg a) hmem).trans hle1
    -- Sum `hpoint` over `Fin n` and regroup via `Fin.sum_univ_succ` / `castSucc`.
    have hsum_all : (3 / 2 : ℝ) * ∑ i : Fin n, (xFin i + yFin i) ≤ (n : ℝ) + 1 := by
      rw [Finset.mul_sum]
      calc ∑ i : Fin n, (3 / 2 : ℝ) * (xFin i + yFin i)
          ≤ ∑ i : Fin n, (xFin i + xMid i + yMid i) := Finset.sum_le_sum fun i _ ↦ hpoint i
        _ = (∑ i : Fin n, xFin i) + ∑ i : Fin n, (xMid i + yMid i) := by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ ≤ (n : ℝ) + 1 := by
            obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
            rw [Fin.sum_univ_castSucc (f := xFin), Fin.sum_univ_succ (f := fun i ↦ xMid i + yMid i)]
            have hmid : ∑ j : Fin m, (xFin j.castSucc + (xMid j.succ + yMid j.succ)) ≤ m := by
              calc ∑ j : Fin m, (xFin j.castSucc + (xMid j.succ + yMid j.succ))
                  ≤ ∑ _j : Fin m, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
                    have h := htri j.succ (Nat.succ_pos j.1)
                    have heq : (⟨j.succ.1 - 1, by omega⟩ : Fin (m + 1)) = j.castSucc :=
                      Fin.ext (by simp [Fin.castSucc])
                    rw [heq] at h; linarith
                _ = (m : ℝ) := by simp
            rw [Finset.sum_add_distrib] at hmid
            have hlast' : xFin (Fin.last m) ≤ 1 := by
              simpa [Fin.last] using hlast
            have hbase0' : xMid 0 + yMid 0 ≤ 1 := hbase0
            push_cast; linarith
    rw [hcard_eq]; linarith

/-- Theorem 2 (`thm:growingtreehard`, `main.tex:107-110`, `403-462`), fractional version: no
fractional online matching algorithm with free disposal on Growing Trees can achieve a competitive
ratio strictly better than `2/3` (unconditional, no "reasonable algorithm" assumption). -/
theorem thm_growingTree_mcm_hard_frac [DecidableEq V] [Infinite V] {c : ℝ}
    (A : FracOnlineAlg V IsGrowingTreeArrival) (hA : A.IsCompetitive c) :
    c ≤ 2 / 3 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 / 3 : ℝ) / (c - 2 / 3))
  have hn1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
  obtain ⟨M, hM, hcard, hbound⟩ :=
    hardTreeRun_bound A (Infinite.natEmbedding V) hn1
  have hcomp := (FracOnlineAlg.isCompetitive_iff.mp hA) _
    (hardTreeRun_isGrowingTreeArrival A (Infinite.natEmbedding V) (n + 1)) M hM
  rw [hcard] at hcomp
  have hdiff : 0 < c - 2 / 3 := by linarith
  have hmul : (2 / 3 : ℝ) < (c - 2 / 3) * (n : ℝ) := by
    have := (div_lt_iff₀ hdiff).mp hn
    linarith
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [hcast] at hcomp hbound
  nlinarith

private theorem growingTree_notMem_of_append {L : List (Sym2 V)} {e : Sym2 V}
    (h : IsGrowingTreeArrival (L ++ [e])) : e ∉ L := fun hm ↦
  (List.nodup_append.mp h.simple.nodup).2.2 e hm e (by simp) rfl

/-- Theorem 2 (`thm:growingtreehard`), stepwise randomized model: no randomized online matching
algorithm with free disposal on Growing Trees beats competitive ratio `2/3`. -/
theorem thm_growingTree_mcm_hard_rand [DecidableEq V] [Infinite V] {c : ℝ}
    (R : RandOnlineAlg V IsGrowingTreeArrival) (hR : R.IsCompetitive c) :
    c ≤ 2 / 3 :=
  thm_growingTree_mcm_hard_frac
    (R.toFracOnlineAlg (fun _ _ h ↦ h.of_append_singleton)
      (fun _ _ h ↦ growingTree_notMem_of_append h))
    (R.toFracOnlineAlg_isCompetitive (fun _ _ h ↦ h.of_append_singleton)
      (fun _ _ h ↦ growingTree_notMem_of_append h) hR)

/-- Theorem 2 (`thm:growingtreehard`), general distribution-over-deterministic-algorithms model:
no arbitrary-memory randomized algorithm with free disposal on Growing Trees beats `2/3`. -/
theorem thm_growingTree_mcm_hard_distDet [DecidableEq V] [Infinite V] {c : ℝ}
    (D : DistDetOnlineAlg V IsGrowingTreeArrival) (hD : D.IsCompetitive c) :
    c ≤ 2 / 3 :=
  thm_growingTree_mcm_hard_frac
    (D.toFracOnlineAlg fun _ _ h ↦ growingTree_notMem_of_append h)
    (D.toFracOnlineAlg_isCompetitive (fun _ _ h ↦ growingTree_notMem_of_append h) hD)

end GrowingTreeHard

end Papers.arxiv_2410_21727

end
