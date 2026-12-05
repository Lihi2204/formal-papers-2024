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
# Online MCM on Forests: Safe Disposal, Unsafe Clearing & Growing From a Leaf

Formalizes **Lemma `lem:safedisposal`** (`disposeLeafEdge_spec`, `main.tex:553-569`), the
unsafe-vertex clearing step (`makeSafeIfUnsafe_spec`, shared by Algorithms 3 and 4,
`main.tex:629-633, 732-736`), and preservation of `stepGrowLeaf` (Algorithm 2 Case 3 when the
parent is a leaf, `main.tex:514-521`) of Jiang–Zhang (`arXiv:2410.21727`).

## Main definitions

* `Papers.arxiv_2410_21727.ForestMCMInvExcept`: intermediate invariant permitting a finite set
  `S` of leaves whose parent edges have just been disposed and whose types/duals are about to be
  updated.
* `Papers.arxiv_2410_21727.MakeSafeSpec`: complete post-condition bundle of `makeSafeIfUnsafe`.

## Main results

* `Papers.arxiv_2410_21727.disposeLeafEdge_spec`: Lemma `lem:safedisposal`.
* `Papers.arxiv_2410_21727.makeSafeIfUnsafe_spec`: clearing an unsafe Type B vertex preserves
  all invariants up to a `1/8` dual credit on edges incident to `u`.
* `Papers.arxiv_2410_21727.stepGrowLeaf_preserves`: Algorithm 2 preservation for a leaf parent.
-/

open scoped BigOperators

public section

namespace Papers.arxiv_2410_21727

section ForestMCMSafe

variable {V : Type*}

/-! ### Intermediate Invariant `ForestMCMInvExcept` -/

/-- Relaxation of `ForestMCMInv` parameterized by a finite set `S` of leaves whose parent edges
have been disposed to `≤ 3/8` immediately prior to converting every `w ∈ S` into a non-leaf with
dual `≥ 2/8`. When `S = ∅`, this coincides with `ForestMCMInv`. -/
structure ForestMCMInvExcept [DecidableEq V] (S : Finset V) (L : List (Sym2 V))
    (st : ForestMCMState V) : Prop where
  edges_eq : st.edges = L
  feasible : IsFractionalMatching L st.x
  x_grid : ∀ e, IsEighthGrid (st.x e)
  α_grid : ∀ v, IsEighthGrid (st.α v)
  α_zero_inactive : ∀ v, v ∉ activeVerts L → st.α v = 0
  β_zero_notMem : ∀ e, e ∉ L → st.β e = 0
  vtype_inactive : ∀ v, st.vtype v = .inactive ↔ v ∉ activeVerts L
  vtype_isolated : ∀ v, st.vtype v = .isolated ↔ ∃ e, v ∈ e ∧ IsIsolatedEdge L e
  iso_edge_x : ∀ e, IsIsolatedEdge L e → st.x e = 1 ∧ st.β e = 0 ∧ st.isGrowing e = false
  iso_vert_props : ∀ v, st.vtype v = .isolated →
    st.α v = 0 ∧ st.parent v = none ∧ st.isRoot v = false
  leaf_props : ∀ v, st.vtype v = .leaf →
    st.α v = 0 ∧ st.isRoot v = false ∧
    ∃ p, st.parent v = some p ∧ s(p, v) ∈ L ∧ st.isGrowing s(p, v) = true ∧
      ∀ e ∈ L, v ∈ e → e = s(p, v)
  root_props : ∀ r, st.isRoot r = true → st.vtype r = .typeA ∧ st.parent r = none
  parent_spec : ∀ c p, st.parent c = some p →
    c ≠ p ∧ s(p, c) ∈ L ∧ st.isGrowing s(p, c) = true ∧
    (st.vtype p = .typeA ∨ st.vtype p = .typeB) ∧
    st.vtype c ≠ .inactive ∧ st.vtype c ≠ .isolated
  parent_asymm : ∀ a b, st.parent a = some b → st.parent b ≠ some a
  growing_edge_oriented : ∀ e ∈ L, st.isGrowing e = true →
    ∃ p c, e = s(p, c) ∧ st.parent c = some p
  merging_edge_props : ∀ e ∈ L, st.isGrowing e = false → ¬ IsIsolatedEdge L e →
    ∃ u v, e = s(u, v) ∧
      (st.vtype u = .typeA ∨ st.vtype u = .typeB) ∧
      (st.vtype v = .typeA ∨ st.vtype v = .typeB) ∧
      (0 < st.x e → st.vtype u = .typeB ∧ st.vtype v = .typeB)
  nonroot_typeA_has_parent : ∀ u, st.vtype u = .typeA → st.isRoot u = false →
    ∃ p, st.parent u = some p
  typeA_no_pos_merging : ∀ u, st.vtype u = .typeA →
    ∀ e ∈ L, u ∈ e → st.isGrowing e = false → st.x e = 0
  typeA_parent_only : ∀ u, st.vtype u = .typeA →
    st.α u = st.childSum u - (if st.isRoot u then 2 / 8 else 0)
  typeA_inv : ∀ u, st.vtype u = .typeA →
    3 / 8 ≤ st.α u ∧ ((∃ c, c ∉ S ∧ st.parent c = some u ∧ st.vtype c = .leaf) → 5 / 8 ≤ st.α u)
  unstable_spec : ∀ c p, st.parent c = some p → 4 / 8 ≤ st.x s(p, c) →
    st.vtype c = .leaf ∧ st.vtype p = .typeA ∧
    ((st.isRoot p = true ∧ st.x s(p, c) = 4 / 8 ∧
        ∃ c', c' ≠ c ∧ st.parent c' = some p ∧
          (∀ d, st.parent d = some p → d = c ∨ d = c') ∧
          ((st.vtype c' = .leaf ∧ st.x s(p, c') = 4 / 8) ∨
           ((st.vtype c' ≠ .leaf ∨ c' ∈ S) ∧ st.x s(p, c') = 3 / 8))) ∨
     (st.isRoot p = false ∧
        ((∀ d, st.parent d = some p → d = c) ∨
         3 / 8 ≤ st.childSum p - st.x s(p, c))))
  typeB_inv : ∀ u, st.vtype u = .typeB →
    2 / 8 ≤ st.α u ∧
    (∀ e ∈ L, u ∈ e → st.isGrowing e = true → st.x e ≤ 3 / 8) ∧
    ((∃ c, st.parent c = some u) → 5 / 8 ≤ st.α u)
  β_spec : ∀ e ∈ L, st.β e = 0 ∨
    (st.β e = 1 / 8 ∧ st.isGrowing e = false ∧ ¬ IsIsolatedEdge L e ∧ st.x e = 3 / 8 ∧
      ∃ u v, e = s(u, v) ∧ st.vtype u = .typeB ∧ st.vtype v = .typeB)
  β_disjoint : ∀ e₁ ∈ L, ∀ e₂ ∈ L, e₁ ≠ e₂ → st.β e₁ = 1 / 8 → st.β e₂ = 1 / 8 →
    ∀ w, w ∈ e₁ → w ∉ e₂
  unsafe_spec : ∀ u, st.vtype u = .typeB →
    5 / 8 ≤ st.α u + 1 - incidentSum L st.x u ∨
    (st.α u = 2 / 8 ∧ incidentSum L st.x u = 6 / 8 ∧ ∃ e ∈ L, u ∈ e ∧ st.β e = 1 / 8)
  reps_valid : ∀ r ∈ st.nonTrivReps, r ∈ activeVerts L ∧ st.vtype r ≠ .isolated
  reps_disj : ∀ r₁ ∈ st.nonTrivReps, ∀ r₂ ∈ st.nonTrivReps, r₁ ≠ r₂ →
    ¬ (graphOfEdges L).Reachable r₁ r₂
  reps_cover : ∀ w ∈ activeVerts L, st.vtype w ≠ .isolated →
    ∃ r ∈ st.nonTrivReps, (graphOfEdges L).Reachable w r
  surplus : (∑ v ∈ activeVertsFinset L, st.α v) + (∑ e ∈ L.toFinset, st.β e) +
      ((isolatedEdgesFinset L).card : ℝ) + (2 / 8 : ℝ) * (st.nonTrivReps.card : ℝ) ≤
      fracCard L st.x
  dual_feas : ∀ e ∈ L, ¬ IsIsolatedEdge L e → ∀ x y, e = s(x, y) → x ∉ S → y ∉ S →
    5 / 8 ≤ st.α x + st.α y + st.β e

theorem ForestMCMInv.toExceptEmpty [DecidableEq V] {L : List (Sym2 V)} {st : ForestMCMState V}
    (hinv : ForestMCMInv L st) : ForestMCMInvExcept ∅ L st where
  edges_eq := hinv.edges_eq
  feasible := hinv.feasible
  x_grid := hinv.x_grid
  α_grid := hinv.α_grid
  α_zero_inactive := hinv.α_zero_inactive
  β_zero_notMem := hinv.β_zero_notMem
  vtype_inactive := hinv.vtype_inactive
  vtype_isolated := hinv.vtype_isolated
  iso_edge_x := hinv.iso_edge_x
  iso_vert_props := hinv.iso_vert_props
  leaf_props := hinv.leaf_props
  root_props := hinv.root_props
  parent_spec := hinv.parent_spec
  parent_asymm := hinv.parent_asymm
  growing_edge_oriented := hinv.growing_edge_oriented
  merging_edge_props := hinv.merging_edge_props
  nonroot_typeA_has_parent := hinv.nonroot_typeA_has_parent
  typeA_no_pos_merging := hinv.typeA_no_pos_merging
  typeA_parent_only := hinv.typeA_parent_only
  typeA_inv := fun u hu ↦ ⟨(hinv.typeA_inv u hu).1, fun ⟨c, _, hc1, hc2⟩ ↦
    (hinv.typeA_inv u hu).2 ⟨c, hc1, hc2⟩⟩
  unstable_spec := fun c p hcp hx ↦ by
    obtain ⟨h1, h2, hdisj⟩ := hinv.unstable_spec c p hcp hx
    refine ⟨h1, h2, hdisj.imp (fun ⟨hr, hx4, c', hne, hc'p, hall, hc'case⟩ ↦
      ⟨hr, hx4, c', hne, hc'p, hall, hc'case.imp id (fun ⟨hl, hx3⟩ ↦ ⟨Or.inl hl, hx3⟩)⟩) id⟩
  typeB_inv := hinv.typeB_inv
  β_spec := hinv.β_spec
  β_disjoint := hinv.β_disjoint
  unsafe_spec := hinv.unsafe_spec
  reps_valid := hinv.reps_valid
  reps_disj := hinv.reps_disj
  reps_cover := hinv.reps_cover
  surplus := hinv.surplus
  dual_feas := fun e he hni x y heq _ _ ↦ hinv.dual_feas e he hni x y heq

theorem ForestMCMInvExcept.incidentSum_leaf_eq [DecidableEq V] {S : Finset V} {L : List (Sym2 V)}
    {st : ForestMCMState V} (hinv : ForestMCMInvExcept S L st) {u p : V}
    (hu : st.vtype u = .leaf) (hpu : st.parent u = some p) :
    incidentSum L st.x u = st.x s(p, u) := by
  obtain ⟨_, _, p', hp', hmem, _, huniq⟩ := hinv.leaf_props u hu
  rw [hpu] at hp'; injection hp' with hEq; subst hEq
  rw [incidentSum_eq_sum]
  have hfilt : L.toFinset.filter (u ∈ ·) = {s(p, u)} := by
    ext e; simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_singleton]
    exact ⟨fun ⟨he, hue⟩ ↦ huniq e he hue, fun h ↦ by subst h; exact ⟨hmem, by simp⟩⟩
  rw [hfilt, Finset.sum_singleton]

theorem ForestMCMInvExcept.childSum_update_parent_edge [DecidableEq V] {S : Finset V}
    {L : List (Sym2 V)} {st : ForestMCMState V} (hinv : ForestMCMInvExcept S L st)
    {u p : V} (hpu : st.parent u = some p) (r : ℝ) (w : V) :
    ({ st with x := Function.update st.x s(p, u) r } : ForestMCMState V).childSum w =
      if w = p then st.childSum p - st.x s(p, u) + r else st.childSum w := by
  classical
  have hps := hinv.parent_spec u p hpu
  have hup : u ≠ p := hps.1
  have hu_act : u ∈ activeVertsFinset L :=
    mem_activeVertsFinset_iff.mpr (mem_activeVerts_iff.mpr ⟨s(p, u), hps.2.1, by simp⟩)
  rw [ForestMCMState.childSum_eq, ForestMCMState.childSum_eq, hinv.edges_eq]
  dsimp only
  by_cases hwp : w = p
  · subst hwp
    rw [ite_eq_left rfl]
    have hu_mem : u ∈ (activeVertsFinset L).filter (fun c ↦ st.parent c = some w) :=
      Finset.mem_filter.mpr ⟨hu_act, hpu⟩
    rw [← Finset.add_sum_erase _ _ hu_mem, Function.update_self,
      ← Finset.add_sum_erase _ (fun c ↦ st.x s(w, c)) hu_mem]
    have hcongr : ∑ c ∈ ((activeVertsFinset L).filter (fun c ↦ st.parent c = some w)).erase u,
        Function.update st.x s(w, u) r s(w, c) =
        ∑ c ∈ ((activeVertsFinset L).filter (fun c ↦ st.parent c = some w)).erase u,
          st.x s(w, c) := by
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hcu : c ≠ u := (Finset.mem_erase.mp hc).1
      have hne : s(w, c) ≠ s(w, u) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hcu h2
        · exact hup h1.symm
      exact Function.update_of_ne hne r st.x
    rw [hcongr]; ring
  · rw [ite_eq_right hwp, ForestMCMState.childSum_eq, hinv.edges_eq]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hcw : st.parent c = some w := (Finset.mem_filter.mp hc).2
    have hne : s(w, c) ≠ s(p, u) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact hwp h1
      · subst h1; subst h2; exact hinv.parent_asymm w c hpu hcw
    exact Function.update_of_ne hne r st.x

theorem incidentSum_update_edge_eq [DecidableEq V] {L : List (Sym2 V)}
    (x : Sym2 V → ℝ) {e₀ : Sym2 V} (he₀ : e₀ ∈ L) (r : ℝ) (w : V) :
    incidentSum L (Function.update x e₀ r) w =
      if w ∈ e₀ then incidentSum L x w - x e₀ + r else incidentSum L x w := by
  classical
  rw [incidentSum_eq_sum, incidentSum_eq_sum]
  by_cases hw : w ∈ e₀
  · rw [ite_eq_left hw]
    have hm : e₀ ∈ L.toFinset.filter (w ∈ ·) :=
      Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he₀, hw⟩
    rw [← Finset.add_sum_erase _ _ hm, Function.update_self, ← Finset.add_sum_erase _ x hm]
    have hcongr : ∑ e ∈ (L.toFinset.filter (w ∈ ·)).erase e₀, Function.update x e₀ r e =
        ∑ e ∈ (L.toFinset.filter (w ∈ ·)).erase e₀, x e :=
      Finset.sum_congr rfl fun e he ↦ Function.update_of_ne (Finset.mem_erase.mp he).1 r x
    rw [hcongr]; ring
  · rw [ite_eq_right hw]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hne : e ≠ e₀ := fun h ↦ hw (h ▸ (Finset.mem_filter.mp he).2)
    exact Function.update_of_ne hne r x

theorem fracCard_update_edge_eq [DecidableEq V] {L : List (Sym2 V)}
    (x : Sym2 V → ℝ) {e₀ : Sym2 V} (he₀ : e₀ ∈ L) (r : ℝ) :
    fracCard L (Function.update x e₀ r) = fracCard L x - x e₀ + r := by
  classical
  rw [fracCard_eq_sum, fracCard_eq_sum]
  have hm : e₀ ∈ L.toFinset := List.mem_toFinset.mpr he₀
  rw [← Finset.add_sum_erase _ _ hm, Function.update_self, ← Finset.add_sum_erase _ x hm]
  have hcongr : ∑ e ∈ L.toFinset.erase e₀, Function.update x e₀ r e =
      ∑ e ∈ L.toFinset.erase e₀, x e :=
    Finset.sum_congr rfl fun e he ↦ Function.update_of_ne (Finset.mem_erase.mp he).1 r x
  rw [hcongr]; ring

/-! ### Lemma `lem:safedisposal` (`disposeLeafEdge_spec`) -/

/-- **Lemma `lem:safedisposal`** (`main.tex:553-569`): safely disposing an unstable parent edge of
a leaf `u` to `3/8` lowers `α(p)` by `x(p, u) - 3/8` while preserving `ForestMCMInvExcept` with
`u` added to the exception set `S` (to be cleared immediately when `u` changes type). -/
theorem disposeLeafEdge_spec [DecidableEq V] {S : Finset V} {L : List (Sym2 V)}
    {st : ForestMCMState V} (hinv : ForestMCMInvExcept S L st)
    {u p : V} (hu : st.vtype u = .leaf) (hpu : st.parent u = some p)
    (huS : u ∉ S) (hnoS : ∀ w ∈ S, st.parent w ≠ some p) :
    let st₁ := st.disposeLeafEdge u
    ForestMCMInvExcept (insert u S) L st₁ ∧
    st₁.edges = L ∧ st₁.β = st.β ∧ st₁.vtype = st.vtype ∧ st₁.parent = st.parent ∧
    st₁.isRoot = st.isRoot ∧ st₁.isGrowing = st.isGrowing ∧ st₁.nonTrivReps = st.nonTrivReps ∧
    st₁.x s(p, u) ≤ 3 / 8 ∧
    (∀ e, st₁.x e ≤ st.x e) ∧
    (∀ e, e ≠ s(p, u) → st₁.x e = st.x e) ∧
    (∀ w, w ≠ p → st₁.α w = st.α w) ∧
    st₁.α p ≤ st.α p := by
  classical
  have hps := hinv.parent_spec u p hpu
  have hup : u ≠ p := hps.1
  have hpeL : s(p, u) ∈ L := hps.2.1
  rw [ForestMCMState.disposeLeafEdge_eq, hpu]
  dsimp only
  by_cases hx4 : 4 / 8 ≤ st.x s(p, u)
  · rw [ite_eq_left hx4]
    have huns := hinv.unstable_spec u p hpu hx4
    have hpA : st.vtype p = .typeA := huns.2.1
    have hα_po := hinv.typeA_parent_only p hpA
    have hp_act : p ∈ activeVertsFinset L :=
      mem_activeVertsFinset_iff.mpr (mem_activeVerts_iff.mpr ⟨s(p, u), hpeL, by simp⟩)
    have hu_act : u ∈ activeVertsFinset L :=
      mem_activeVertsFinset_iff.mpr (mem_activeVerts_iff.mpr ⟨s(p, u), hpeL, by simp⟩)
    set st₁ : ForestMCMState V :=
      { st with
        x := Function.update st.x s(p, u) (3 / 8)
        α := Function.update st.α p (st.α p - (st.x s(p, u) - 3 / 8)) }
    have hcs_st1 : ∀ w, st₁.childSum w =
        if w = p then st.childSum p - st.x s(p, u) + 3 / 8 else st.childSum w := by
      intro w
      have h1 := hinv.childSum_update_parent_edge hpu (3 / 8) w
      simpa [ForestMCMState.childSum_eq, st₁] using h1
    have hαp_lb : 3 / 8 ≤ st.α p - (st.x s(p, u) - 3 / 8) := by
      rcases huns.2.2 with ⟨hr, hx4eq, c', hne', hc'p, hall, hc'case⟩ | ⟨hnr, hcase⟩
      · have hfilt : (activeVertsFinset L).filter (fun c ↦ st.parent c = some p) = {u, c'} := by
          ext d; simp only [Finset.mem_filter, mem_activeVertsFinset_iff,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hdp⟩; exact hall d hdp
          · rintro (rfl | rfl)
            · exact ⟨mem_activeVertsFinset_iff.mp hu_act, hpu⟩
            · exact ⟨mem_activeVerts_iff.mpr ⟨s(p, d), (hinv.parent_spec d p hc'p).2.1,
                by simp⟩, hc'p⟩
        have hcs_p : st.childSum p = st.x s(p, u) + st.x s(p, c') := by
          rw [ForestMCMState.childSum_eq, hinv.edges_eq, hfilt, Finset.sum_pair hne'.symm]
        rw [hα_po, hr, ite_eq_left rfl, hcs_p]
        rcases hc'case with ⟨_, hc'4⟩ | ⟨_, hc'3⟩ <;> linarith
      · simp only [hα_po, hnr, Bool.false_eq_true, ↓reduceIte, sub_zero]
        rcases hcase with hall | hdiff
        · have hfilt : (activeVertsFinset L).filter (fun c ↦ st.parent c = some p) = {u} := by
            ext d; simp only [Finset.mem_filter, mem_activeVertsFinset_iff, Finset.mem_singleton]
            exact ⟨fun ⟨_, hdp⟩ ↦ hall d hdp, fun h ↦ by
              subst h; exact ⟨mem_activeVertsFinset_iff.mp hu_act, hpu⟩⟩
          have hcs_p : st.childSum p = st.x s(p, u) := by
            rw [ForestMCMState.childSum_eq, hinv.edges_eq, hfilt, Finset.sum_singleton]
          linarith
        · linarith
    have hαp_leaf : (∃ c, c ∉ insert u S ∧ st.parent c = some p ∧ st.vtype c = .leaf) →
        5 / 8 ≤ st.α p - (st.x s(p, u) - 3 / 8) := by
      rintro ⟨c, hcnot, hcp, hcl⟩
      have hcu : c ≠ u := fun h ↦ hcnot (h ▸ Finset.mem_insert_self u S)
      rcases huns.2.2 with ⟨hr, hx4eq, c', hne', hc'p, hall, hc'case⟩ | ⟨hnr, hcase⟩
      · have hfilt : (activeVertsFinset L).filter (fun d ↦ st.parent d = some p) = {u, c'} := by
          ext d; simp only [Finset.mem_filter, mem_activeVertsFinset_iff,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hdp⟩; exact hall d hdp
          · rintro (rfl | rfl)
            · exact ⟨mem_activeVertsFinset_iff.mp hu_act, hpu⟩
            · exact ⟨mem_activeVerts_iff.mpr ⟨s(p, d), (hinv.parent_spec d p hc'p).2.1,
                by simp⟩, hc'p⟩
        have hcs_p : st.childSum p = st.x s(p, u) + st.x s(p, c') := by
          rw [ForestMCMState.childSum_eq, hinv.edges_eq, hfilt, Finset.sum_pair hne'.symm]
        have hcc' : c = c' := (hall c hcp).resolve_left hcu
        subst hcc'
        rw [hα_po, hr, ite_eq_left rfl, hcs_p]
        rcases hc'case with ⟨_, hc'4⟩ | ⟨hnl, _⟩
        · linarith
        · rcases hnl with hnl | hcS
          · exact absurd hcl hnl
          · exact absurd hcp (hnoS c hcS)
      · simp only [hα_po, hnr, Bool.false_eq_true, ↓reduceIte, sub_zero]
        rcases hcase with hall | hdiff
        · exact absurd (hall c hcp) hcu
        · linarith
    have hαp_grid : IsEighthGrid (st.α p - (st.x s(p, u) - 3 / 8)) := by
      have hdiff_grid : IsEighthGrid (st.x s(p, u) - 3 / 8) :=
        isEighthGrid_sub (hinv.x_grid s(p, u)) (isEighthGrid_nat_div 3) (by linarith)
      exact isEighthGrid_sub (hinv.α_grid p) hdiff_grid (by linarith)
    have hinv_new : ForestMCMInvExcept (insert u S) L st₁ := by
      refine ⟨hinv.edges_eq, ?_, ?_, ?_, ?_, hinv.β_zero_notMem, hinv.vtype_inactive,
        hinv.vtype_isolated, ?_, ?_, ?_, hinv.root_props, hinv.parent_spec,
        hinv.parent_asymm, hinv.growing_edge_oriented, ?_, hinv.nonroot_typeA_has_parent, ?_, ?_,
        ?_, ?_, ?_, ?_, hinv.β_disjoint, ?_, hinv.reps_valid, hinv.reps_disj, hinv.reps_cover,
        ?_, ?_⟩
        <;> dsimp only [st₁]
      · -- feasible
        refine ⟨fun e ↦ ?_, fun e he ↦ ?_, fun w ↦ ?_⟩
        · by_cases h : e = s(p, u)
          · rw [h, Function.update_self]; norm_num
          · rw [Function.update_of_ne h]; exact hinv.feasible.nonneg e
        · have hne : e ≠ s(p, u) := fun h ↦ he (h ▸ hpeL)
          rw [Function.update_of_ne hne]; exact hinv.feasible.zero_of_notMem e he
        · rw [incidentSum_update_edge_eq st.x hpeL (3 / 8) w]
          split_ifs
          · linarith [hinv.feasible.incident_le_one w]
          · exact hinv.feasible.incident_le_one w
      · -- x_grid
        intro e; by_cases h : e = s(p, u)
        · rw [h, Function.update_self]; exact isEighthGrid_nat_div 3
        · rw [Function.update_of_ne h]; exact hinv.x_grid e
      · -- α_grid
        intro w; by_cases h : w = p
        · rw [h, Function.update_self]; exact hαp_grid
        · rw [Function.update_of_ne h]; exact hinv.α_grid w
      · -- α_zero_inactive
        intro w hw
        have hwp : w ≠ p := fun h ↦ hw (h ▸ mem_activeVertsFinset_iff.mp hp_act)
        rw [Function.update_of_ne hwp]; exact hinv.α_zero_inactive w hw
      · -- iso_edge_x
        intro e hi
        have hne : e ≠ s(p, u) := fun h ↦ by
          have := (hinv.iso_edge_x e hi).2.2; rw [h, hps.2.2.1] at this; simp at this
        rw [Function.update_of_ne hne]; exact hinv.iso_edge_x e hi
      · -- iso_vert_props
        intro w hw
        have hwp : w ≠ p := fun h ↦ by rw [h, hpA] at hw; simp at hw
        rw [Function.update_of_ne hwp]; exact hinv.iso_vert_props w hw
      · -- leaf_props
        intro w hw
        have hwp : w ≠ p := fun h ↦ by rw [h, hpA] at hw; simp at hw
        rw [Function.update_of_ne hwp]; exact hinv.leaf_props w hw
      · -- merging_edge_props
        intro e he hg hni
        have hne : e ≠ s(p, u) := fun h ↦ by rw [h, hps.2.2.1] at hg; simp at hg
        rw [Function.update_of_ne hne]; exact hinv.merging_edge_props e he hg hni
      · -- typeA_no_pos_merging
        intro w hw e he hwe hg
        have hne : e ≠ s(p, u) := fun h ↦ by rw [h, hps.2.2.1] at hg; simp at hg
        rw [Function.update_of_ne hne]; exact hinv.typeA_no_pos_merging w hw e he hwe hg
      · -- typeA_parent_only
        intro w hw
        have hcs := hcs_st1 w; dsimp only [st₁] at hcs
        rw [hcs]
        by_cases hwp : w = p
        · subst hwp; rw [Function.update_self, ite_eq_left rfl, hα_po]; ring
        · rw [Function.update_of_ne hwp, ite_eq_right hwp]; exact hinv.typeA_parent_only w hw
      · -- typeA_inv
        intro w hw
        by_cases hwp : w = p
        · subst hwp; rw [Function.update_self]; exact ⟨hαp_lb, hαp_leaf⟩
        · rw [Function.update_of_ne hwp]
          exact ⟨(hinv.typeA_inv w hw).1, fun ⟨c, hcnot, hcw, hcl⟩ ↦
            (hinv.typeA_inv w hw).2 ⟨c, fun hcS ↦ hcnot (Finset.mem_insert_of_mem hcS), hcw, hcl⟩⟩
      · -- unstable_spec
        intro c q hcq hxc
        have hne : s(q, c) ≠ s(p, u) := fun h ↦ by
          rw [h, Function.update_self] at hxc; linarith
        rw [Function.update_of_ne hne] at hxc
        obtain ⟨hcl, hqA, hdisj⟩ := hinv.unstable_spec c q hcq hxc
        refine ⟨hcl, hqA, ?_⟩
        by_cases hqp : q = p
        · subst hqp
          have hcu : c ≠ u := fun h ↦ hne (by rw [h])
          rcases huns.2.2 with ⟨hr, hx4eq, c', hne', hc'p, hall, hc'case⟩ | ⟨hnr, _⟩
          · left
            have hcc' : c = c' := (hall c hcq).resolve_left hcu
            subst hcc'
            have hc4 : st.x s(q, c) = 4 / 8 := by
              rcases hc'case with ⟨_, h⟩ | ⟨_, h⟩
              · exact h
              · linarith
            refine ⟨hr, by rw [Function.update_of_ne hne]; exact hc4, u, hcu.symm, hpu,
              fun d hdp ↦ (hall d hdp).symm, Or.inr ⟨Or.inr (Finset.mem_insert_self u S),
                by rw [Function.update_self]⟩⟩
          · right
            refine ⟨hnr, Or.inr ?_⟩
            have hcs := hcs_st1 q; dsimp only [st₁] at hcs
            rw [hcs, ite_eq_left rfl, Function.update_of_ne hne]
            have hc_mem : c ∈ (activeVertsFinset L).filter (fun d ↦ st.parent d = some q) :=
              Finset.mem_filter.mpr ⟨mem_activeVertsFinset_iff.mpr
                (mem_activeVerts_iff.mpr ⟨s(q, c), (hinv.parent_spec c q hcq).2.1, by simp⟩), hcq⟩
            have hu_mem : u ∈ (activeVertsFinset L).filter (fun d ↦ st.parent d = some q) :=
              Finset.mem_filter.mpr ⟨hu_act, hpu⟩
            have hpair : st.x s(q, c) + st.x s(q, u) ≤ st.childSum q := by
              rw [ForestMCMState.childSum_eq, hinv.edges_eq]
              have hsub : ({c, u} : Finset V) ⊆
                  (activeVertsFinset L).filter (fun d ↦ st.parent d = some q) := by
                intro d hd
                rcases Finset.mem_insert.mp hd with rfl | hd'
                · exact hc_mem
                · rw [Finset.mem_singleton.mp hd']; exact hu_mem
              have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ ↦
                hinv.feasible.nonneg s(q, d)
              rwa [Finset.sum_pair hcu] at hle
            linarith
        · rcases hdisj with ⟨hr, hc4, c', hne', hc'q, hall, hc'case⟩ | ⟨hnr, hcase⟩
          · left
            have hne'e : s(q, c') ≠ s(p, u) := fun h ↦ by
              rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
              · exact hqp h1
              · subst h1; subst h2; exact hinv.parent_asymm q c' hpu hc'q
            refine ⟨hr, by rw [Function.update_of_ne hne]; exact hc4, c', hne', hc'q, hall, ?_⟩
            rw [Function.update_of_ne hne'e]
            exact hc'case.imp id (fun ⟨h1, h2⟩ ↦ ⟨h1.imp id (Finset.mem_insert_of_mem), h2⟩)
          · right
            have hcs := hcs_st1 q; dsimp only [st₁] at hcs
            rw [hcs, ite_eq_right hqp, Function.update_of_ne hne]
            exact ⟨hnr, hcase⟩
      · -- typeB_inv
        intro w hw
        have hwp : w ≠ p := fun h ↦ by rw [h, hpA] at hw; simp at hw
        rw [Function.update_of_ne hwp]
        refine ⟨(hinv.typeB_inv w hw).1, fun e he hwe hg ↦ ?_, (hinv.typeB_inv w hw).2.2⟩
        by_cases h : e = s(p, u)
        · rw [h, Function.update_self]
        · rw [Function.update_of_ne h]; exact (hinv.typeB_inv w hw).2.1 e he hwe hg
      · -- β_spec
        intro e he
        rcases hinv.β_spec e he with h0 | ⟨hb, hg, hni, hx, x, y, rfl, hxB, hyB⟩
        · exact Or.inl h0
        · right
          have hne : s(x, y) ≠ s(p, u) := fun h ↦ by rw [h, hps.2.2.1] at hg; simp at hg
          rw [Function.update_of_ne hne]
          exact ⟨hb, hg, hni, hx, x, y, rfl, hxB, hyB⟩
      · -- unsafe_spec
        intro w hw
        have hwp : w ≠ p := fun h ↦ by rw [h, hpA] at hw; simp at hw
        have hwu : w ≠ u := fun h ↦ by rw [h, hu] at hw; simp at hw
        have hw_not : w ∉ s(p, u) := by simp [Sym2.mem_iff, hwp, hwu]
        rw [Function.update_of_ne hwp, incidentSum_update_edge_eq st.x hpeL (3 / 8) w,
          ite_eq_right hw_not]
        exact hinv.unsafe_spec w hw
      · -- surplus
        have hsum_α : ∑ v ∈ activeVertsFinset L,
            Function.update st.α p (st.α p - (st.x s(p, u) - 3 / 8)) v =
            (∑ v ∈ activeVertsFinset L, st.α v) - (st.x s(p, u) - 3 / 8) := by
          rw [← Finset.add_sum_erase _ _ hp_act, Function.update_self,
            ← Finset.add_sum_erase _ st.α hp_act]
          have hcongr : ∑ v ∈ (activeVertsFinset L).erase p,
              Function.update st.α p (st.α p - (st.x s(p, u) - 3 / 8)) v =
              ∑ v ∈ (activeVertsFinset L).erase p, st.α v :=
            Finset.sum_congr rfl fun v hv ↦ Function.update_of_ne (Finset.mem_erase.mp hv).1 _ _
          rw [hcongr]; ring
        rw [hsum_α, fracCard_update_edge_eq st.x hpeL (3 / 8)]
        linarith [hinv.surplus]
      · -- dual_feas
        intro e he hni x y heq hxnot hynot
        have hβnn : 0 ≤ st.β e := by
          rcases hinv.β_spec e he with h | h
          · linarith
          · linarith [h.1]
        have handle_other : ∀ z, s(p, z) ∈ L → z ∉ insert u S →
            5 / 8 ≤ (st.α p - (st.x s(p, u) - 3 / 8)) +
              Function.update st.α p (st.α p - (st.x s(p, u) - 3 / 8)) z := by
          intro z hpzL hznot
          by_cases hzp : z = p
          · subst hzp; rw [Function.update_self]; linarith
          · rw [Function.update_of_ne hzp]
            cases htz : st.vtype z with
            | inactive =>
              exfalso
              exact (hinv.vtype_inactive z).mp htz
                (mem_activeVerts_iff.mpr ⟨s(p, z), hpzL, by simp⟩)
            | isolated =>
              exfalso
              obtain ⟨e₀, hze₀, hi₀⟩ := (hinv.vtype_isolated z).mp htz
              have hne₀ : s(p, z) ≠ e₀ := fun h ↦ by
                have hp_iso : st.vtype p = .isolated :=
                  (hinv.vtype_isolated p).mpr ⟨e₀, h ▸ by simp, hi₀⟩
                rw [hpA] at hp_iso; simp at hp_iso
              exact hi₀.disjoint_other s(p, z) hpzL hne₀ z hze₀ (by simp)
            | typeA => linarith [(hinv.typeA_inv z htz).1]
            | typeB => linarith [(hinv.typeB_inv z htz).1]
            | leaf =>
              obtain ⟨hαz, _, q, hzq, _, _, huniq⟩ := hinv.leaf_props z htz
              have heqz : s(p, z) = s(q, z) := huniq s(p, z) hpzL (by simp)
              have hpq : p = q := by
                rcases Sym2.eq_iff.mp heqz with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact h1
                · exact absurd h1.symm hzp
              subst hpq
              have h58 := hαp_leaf ⟨z, hznot, hzq, htz⟩
              linarith
        by_cases hxp : x = p
        · subst hxp; rw [Function.update_self]
          linarith [handle_other y (heq ▸ he) hynot]
        · by_cases hyp : y = p
          · subst hyp; rw [Function.update_self, Function.update_of_ne hxp]
            have h1 := handle_other x (by rw [Sym2.eq_swap, ← heq]; exact he) hxnot
            rw [Function.update_of_ne hxp] at h1; linarith
          · rw [Function.update_of_ne hxp, Function.update_of_ne hyp]
            exact hinv.dual_feas e he hni x y heq
              (fun h ↦ hxnot (Finset.mem_insert_of_mem h))
              (fun h ↦ hynot (Finset.mem_insert_of_mem h))
    refine ⟨hinv_new, hinv.edges_eq, rfl, rfl, rfl, rfl, rfl, rfl,
      by dsimp only [st₁]; rw [Function.update_self], fun e ↦ ?_, fun e he ↦ ?_, fun w hw ↦ ?_,
      by dsimp only [st₁]; rw [Function.update_self]; linarith⟩
    · dsimp only [st₁]
      by_cases h : e = s(p, u)
      · rw [h, Function.update_self]; linarith
      · rw [Function.update_of_ne h]
    · dsimp only [st₁]; rw [Function.update_of_ne he]
    · dsimp only [st₁]; rw [Function.update_of_ne hw]
  · rw [ite_eq_right hx4]
    have hx3 : st.x s(p, u) ≤ 3 / 8 :=
      isEighthGrid_le_three_eighths_of_lt_four (hinv.x_grid s(p, u)) (lt_of_not_ge hx4)
    have hinv_new : ForestMCMInvExcept (insert u S) L st :=
      { hinv with
        typeA_inv := fun w hw ↦ ⟨(hinv.typeA_inv w hw).1, fun ⟨c, hcnot, hcw, hcl⟩ ↦
          (hinv.typeA_inv w hw).2 ⟨c, fun h ↦ hcnot (Finset.mem_insert_of_mem h), hcw, hcl⟩⟩
        unstable_spec := fun c q hcq hxc ↦ by
          obtain ⟨h1, h2, hdisj⟩ := hinv.unstable_spec c q hcq hxc
          refine ⟨h1, h2, hdisj.imp (fun ⟨hr, hc4, c', hne', hc'q, hall, hc'case⟩ ↦
            ⟨hr, hc4, c', hne', hc'q, hall,
              hc'case.imp id (fun ⟨hnl, h3⟩ ↦ ⟨hnl.imp id Finset.mem_insert_of_mem, h3⟩)⟩) id⟩
        dual_feas := fun e he hni x y heq hxnot hynot ↦
          hinv.dual_feas e he hni x y heq
            (fun h ↦ hxnot (Finset.mem_insert_of_mem h))
            (fun h ↦ hynot (Finset.mem_insert_of_mem h)) }
    exact ⟨hinv_new, hinv.edges_eq, rfl, rfl, rfl, rfl, rfl, rfl, hx3,
      fun _ ↦ le_rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, le_rfl⟩

/-! ### Unsafe Clearing Helper (`makeSafeIfUnsafe_spec`) -/

/-- Post-condition bundle for `st.makeSafeIfUnsafe u` on a Type B vertex `u`. Everything in
`ForestMCMInvExcept S L` is preserved verbatim except for a `1/8` dual credit on edges incident
to `u` whenever `u` was unsafe (immediately repaid by increasing `α(u)` by `≥ 1/8` in Algorithms
3 and 4). -/
structure MakeSafeSpec [DecidableEq V] (S : Finset V) (u : V) (L : List (Sym2 V))
    (st st₁ : ForestMCMState V) : Prop where
  edges_eq : st₁.edges = L
  α_eq : st₁.α = st.α
  vtype_eq : st₁.vtype = st.vtype
  parent_eq : st₁.parent = st.parent
  isRoot_eq : st₁.isRoot = st.isRoot
  isGrowing_eq : st₁.isGrowing = st.isGrowing
  reps_eq : st₁.nonTrivReps = st.nonTrivReps
  x_le : ∀ e, st₁.x e ≤ st.x e
  β_le : ∀ e, st₁.β e ≤ st.β e
  safe_u : 5 / 8 ≤ st₁.α u + 1 - incidentSum L st₁.x u
  feasible : IsFractionalMatching L st₁.x
  x_grid : ∀ e, IsEighthGrid (st₁.x e)
  β_zero_notMem : ∀ e, e ∉ L → st₁.β e = 0
  iso_edge_x : ∀ e, IsIsolatedEdge L e → st₁.x e = 1 ∧ st₁.β e = 0 ∧ st₁.isGrowing e = false
  merging_edge_props : ∀ e ∈ L, st₁.isGrowing e = false → ¬ IsIsolatedEdge L e →
    ∃ x y, e = s(x, y) ∧
      (st₁.vtype x = .typeA ∨ st₁.vtype x = .typeB) ∧
      (st₁.vtype y = .typeA ∨ st₁.vtype y = .typeB) ∧
      (0 < st₁.x e → st₁.vtype x = .typeB ∧ st₁.vtype y = .typeB)
  typeA_no_pos_merging : ∀ w, st₁.vtype w = .typeA →
    ∀ e ∈ L, w ∈ e → st₁.isGrowing e = false → st₁.x e = 0
  childSum_eq : ∀ w, st₁.childSum w = st.childSum w
  unstable_spec : ∀ c p, st₁.parent c = some p → 4 / 8 ≤ st₁.x s(p, c) →
    st₁.vtype c = .leaf ∧ st₁.vtype p = .typeA ∧
    ((st₁.isRoot p = true ∧ st₁.x s(p, c) = 4 / 8 ∧
        ∃ c', c' ≠ c ∧ st₁.parent c' = some p ∧
          (∀ d, st₁.parent d = some p → d = c ∨ d = c') ∧
          ((st₁.vtype c' = .leaf ∧ st₁.x s(p, c') = 4 / 8) ∨
           ((st₁.vtype c' ≠ .leaf ∨ c' ∈ S) ∧ st₁.x s(p, c') = 3 / 8))) ∨
     (st₁.isRoot p = false ∧
        ((∀ d, st₁.parent d = some p → d = c) ∨
         3 / 8 ≤ st₁.childSum p - st₁.x s(p, c))))
  typeB_inv : ∀ w, st₁.vtype w = .typeB →
    2 / 8 ≤ st₁.α w ∧
    (∀ e ∈ L, w ∈ e → st₁.isGrowing e = true → st₁.x e ≤ 3 / 8) ∧
    ((∃ c, st₁.parent c = some w) → 5 / 8 ≤ st₁.α w)
  β_spec : ∀ e ∈ L, st₁.β e = 0 ∨
    (st₁.β e = 1 / 8 ∧ st₁.isGrowing e = false ∧ ¬ IsIsolatedEdge L e ∧ st₁.x e = 3 / 8 ∧
      ∃ x y, e = s(x, y) ∧ st₁.vtype x = .typeB ∧ st₁.vtype y = .typeB)
  β_disjoint : ∀ e₁ ∈ L, ∀ e₂ ∈ L, e₁ ≠ e₂ → st₁.β e₁ = 1 / 8 → st₁.β e₂ = 1 / 8 →
    ∀ w, w ∈ e₁ → w ∉ e₂
  unsafe_spec : ∀ w, st₁.vtype w = .typeB →
    5 / 8 ≤ st₁.α w + 1 - incidentSum L st₁.x w ∨
    (st₁.α w = 2 / 8 ∧ incidentSum L st₁.x w = 6 / 8 ∧ ∃ e ∈ L, w ∈ e ∧ st₁.β e = 1 / 8)
  surplus : (∑ v ∈ activeVertsFinset L, st₁.α v) + (∑ e ∈ L.toFinset, st₁.β e) +
      ((isolatedEdgesFinset L).card : ℝ) + (2 / 8 : ℝ) * (st₁.nonTrivReps.card : ℝ) ≤
      fracCard L st₁.x
  dual_feas_credit : ∀ e ∈ L, ¬ IsIsolatedEdge L e → ∀ x y, e = s(x, y) → x ∉ S → y ∉ S →
    5 / 8 ≤ st₁.α x + st₁.α y + st₁.β e +
      (by
        classical
        exact if u ∈ e ∧ st.IsUnsafe u then 1 / 8 else 0)
  if_unsafe : st.IsUnsafe u → st₁.α u = 2 / 8 ∧ incidentSum L st₁.x u = 5 / 8
  if_safe : ¬ st.IsUnsafe u → st₁ = st

theorem makeSafeIfUnsafe_spec [DecidableEq V] {S : Finset V} {L : List (Sym2 V)}
    {st : ForestMCMState V} (hinv : ForestMCMInvExcept S L st)
    {u : V} (hu : st.vtype u = .typeB) :
    MakeSafeSpec S u L st (st.makeSafeIfUnsafe u) := by
  classical
  rw [ForestMCMState.makeSafeIfUnsafe_eq]
  by_cases huns : st.IsUnsafe u
  · have hspec := hinv.unsafe_spec u hu
    have hlt : st.α u + 1 - incidentSum L st.x u < 5 / 8 := by
      have := (ForestMCMState.isUnsafe_iff.mp huns).2; rwa [hinv.edges_eq] at this
    rcases hspec with hsafe | ⟨hαu, hincu, hex⟩
    · exact absurd hlt (not_lt.mpr hsafe)
    · have hcond : st.IsUnsafe u ∧ ∃ e ∈ st.edges, u ∈ e ∧ st.β e = 1 / 8 :=
        ⟨huns, by rwa [hinv.edges_eq]⟩
      rw [dite_eq_left hcond]
      set e₀ := hcond.2.choose
      have he₀L : e₀ ∈ L := by rw [← hinv.edges_eq]; exact hcond.2.choose_spec.1
      have hue₀ : u ∈ e₀ := hcond.2.choose_spec.2.1
      have hβe₀ : st.β e₀ = 1 / 8 := hcond.2.choose_spec.2.2
      have hβs := (hinv.β_spec e₀ he₀L).resolve_left (by rw [hβe₀]; norm_num)
      obtain ⟨_, hg0, hni0, hx0, a, b, he0ab, haB, hbB⟩ := hβs
      have hgrow_ne : ∀ e, st.isGrowing e = true → e ≠ e₀ := fun e hg h ↦ by
        rw [h, hg0] at hg; simp at hg
      have hcs_eq : ∀ w, ({ st with
          x := Function.update st.x e₀ (st.x e₀ - 1 / 8)
          β := Function.update st.β e₀ 0 } : ForestMCMState V).childSum w = st.childSum w := by
        intro w
        rw [ForestMCMState.childSum_eq, ForestMCMState.childSum_eq, hinv.edges_eq]
        dsimp only
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        have hcw : st.parent c = some w := (Finset.mem_filter.mp hc).2
        have hne : s(w, c) ≠ e₀ := hgrow_ne s(w, c) (hinv.parent_spec c w hcw).2.2.1
        exact Function.update_of_ne hne _ st.x
      refine ⟨hinv.edges_eq, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        hcs_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun hns ↦ absurd huns hns⟩
        <;> dsimp only
      · intro e; by_cases h : e = e₀
        · rw [h, Function.update_self]; linarith
        · rw [Function.update_of_ne h]
      · intro e; by_cases h : e = e₀
        · rw [h, Function.update_self, hβe₀]; norm_num
        · rw [Function.update_of_ne h]
      · rw [incidentSum_update_edge_eq st.x he₀L _ u, ite_eq_left hue₀]; linarith
      · refine ⟨fun e ↦ ?_, fun e he ↦ ?_, fun w ↦ ?_⟩
        · by_cases h : e = e₀
          · rw [h, Function.update_self, hx0]; norm_num
          · rw [Function.update_of_ne h]; exact hinv.feasible.nonneg e
        · have hne : e ≠ e₀ := fun h ↦ he (h ▸ he₀L)
          rw [Function.update_of_ne hne]; exact hinv.feasible.zero_of_notMem e he
        · rw [incidentSum_update_edge_eq st.x he₀L _ w]
          split_ifs <;> linarith [hinv.feasible.incident_le_one w]
      · intro e; by_cases h : e = e₀
        · rw [h, Function.update_self, hx0]
          have : (3 / 8 - 1 / 8 : ℝ) = (2 : ℕ) / 8 := by norm_num
          rw [this]; exact isEighthGrid_nat_div 2
        · rw [Function.update_of_ne h]; exact hinv.x_grid e
      · intro e he
        have hne : e ≠ e₀ := fun h ↦ he (h ▸ he₀L)
        rw [Function.update_of_ne hne]; exact hinv.β_zero_notMem e he
      · intro e hi
        have hne : e ≠ e₀ := fun h ↦ hni0 (h ▸ hi)
        rw [Function.update_of_ne hne, Function.update_of_ne hne]; exact hinv.iso_edge_x e hi
      · intro e he hg hni
        obtain ⟨x, y, rfl, hx, hy, hpos⟩ := hinv.merging_edge_props e he hg hni
        refine ⟨x, y, rfl, hx, hy, fun hp ↦ hpos ?_⟩
        by_cases h : s(x, y) = e₀
        · rw [h, hx0]; norm_num
        · rwa [Function.update_of_ne h] at hp
      · intro w hw e he hwe hg
        by_cases h : e = e₀
        · subst h; exfalso
          rw [he0ab, Sym2.mem_iff] at hwe
          rcases hwe with rfl | rfl <;> simp [haB, hbB] at hw
        · rw [Function.update_of_ne h]; exact hinv.typeA_no_pos_merging w hw e he hwe hg
      · intro c p hcp hxc
        have hne : s(p, c) ≠ e₀ := hgrow_ne s(p, c) (hinv.parent_spec c p hcp).2.2.1
        rw [Function.update_of_ne hne] at hxc
        obtain ⟨hcl, hpA, hdisj⟩ := hinv.unstable_spec c p hcp hxc
        refine ⟨hcl, hpA, ?_⟩
        rcases hdisj with ⟨hr, hc4, c', hne', hc'p, hall, hc'case⟩ | ⟨hnr, hcase⟩
        · left
          have hne'e : s(p, c') ≠ e₀ := hgrow_ne s(p, c') (hinv.parent_spec c' p hc'p).2.2.1
          refine ⟨hr, by rw [Function.update_of_ne hne]; exact hc4, c', hne', hc'p, hall, ?_⟩
          rw [Function.update_of_ne hne'e]
          exact hc'case
        · right
          rw [hcs_eq p, Function.update_of_ne hne]
          exact ⟨hnr, hcase⟩
      · intro w hw
        refine ⟨(hinv.typeB_inv w hw).1, fun e he hwe hg ↦ ?_, (hinv.typeB_inv w hw).2.2⟩
        rw [Function.update_of_ne (hgrow_ne e hg)]; exact (hinv.typeB_inv w hw).2.1 e he hwe hg
      · intro e he
        by_cases h : e = e₀
        · rw [h, Function.update_self]; exact Or.inl rfl
        · rw [Function.update_of_ne h, Function.update_of_ne h]; exact hinv.β_spec e he
      · intro e₁ h1 e₂ h2 hne hb1 hb2
        have h1ne : e₁ ≠ e₀ := fun h ↦ by rw [h, Function.update_self] at hb1; norm_num at hb1
        have h2ne : e₂ ≠ e₀ := fun h ↦ by rw [h, Function.update_self] at hb2; norm_num at hb2
        rw [Function.update_of_ne h1ne] at hb1
        rw [Function.update_of_ne h2ne] at hb2
        exact hinv.β_disjoint e₁ h1 e₂ h2 hne hb1 hb2
      · intro w hw
        rw [incidentSum_update_edge_eq st.x he₀L _ w]
        by_cases hwe : w ∈ e₀
        · rw [ite_eq_left hwe]
          rcases hinv.unsafe_spec w hw with hs | ⟨hαw, hincw, _⟩
          · left; linarith
          · left; linarith
        · rw [ite_eq_right hwe]
          rcases hinv.unsafe_spec w hw with hs | ⟨hαw, hincw, e, heL, hwe', hb⟩
          · exact Or.inl hs
          · right
            have hne : e ≠ e₀ := fun h ↦ hwe (h ▸ hwe')
            exact ⟨hαw, hincw, e, heL, hwe', by rw [Function.update_of_ne hne]; exact hb⟩
      · have hsum_β : ∑ e ∈ L.toFinset, Function.update st.β e₀ 0 e =
            (∑ e ∈ L.toFinset, st.β e) - 1 / 8 := by
          have hm : e₀ ∈ L.toFinset := List.mem_toFinset.mpr he₀L
          rw [← Finset.add_sum_erase _ _ hm, Function.update_self,
            ← Finset.add_sum_erase _ st.β hm, hβe₀]
          have hcongr : ∑ e ∈ L.toFinset.erase e₀, Function.update st.β e₀ 0 e =
              ∑ e ∈ L.toFinset.erase e₀, st.β e :=
            Finset.sum_congr rfl fun e he ↦ Function.update_of_ne (Finset.mem_erase.mp he).1 0 st.β
          rw [hcongr]; ring
        rw [hsum_β, fracCard_update_edge_eq st.x he₀L (st.x e₀ - 1 / 8)]
        linarith [hinv.surplus]
      · intro e he hni x y heq hxS hyS
        have hdf := hinv.dual_feas e he hni x y heq hxS hyS
        by_cases h : e = e₀
        · subst h
          rw [Function.update_self, ite_eq_left ⟨hue₀, huns⟩]
          rw [hβe₀] at hdf; linarith
        · rw [Function.update_of_ne h]
          split_ifs <;> linarith
      · intro _
        refine ⟨hαu, ?_⟩
        rw [incidentSum_update_edge_eq st.x he₀L _ u, ite_eq_left hue₀]; linarith
  · have hnot : ¬ (st.IsUnsafe u ∧ ∃ e ∈ st.edges, u ∈ e ∧ st.β e = 1 / 8) := fun h ↦ huns h.1
    rw [dite_eq_right hnot]
    have hsafe : 5 / 8 ≤ st.α u + 1 - incidentSum L st.x u := by
      by_contra hlt
      exact huns (ForestMCMState.isUnsafe_iff.mpr ⟨hu, by rw [hinv.edges_eq]; linarith⟩)
    refine ⟨hinv.edges_eq, rfl, rfl, rfl, rfl, rfl, rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, hsafe,
      hinv.feasible, hinv.x_grid, hinv.β_zero_notMem, hinv.iso_edge_x, hinv.merging_edge_props,
      hinv.typeA_no_pos_merging, fun _ ↦ rfl, hinv.unstable_spec, hinv.typeB_inv, hinv.β_spec,
      hinv.β_disjoint, hinv.unsafe_spec, hinv.surplus, fun e he hni x y heq hxS hyS ↦ ?_,
      fun h ↦ absurd h huns, fun _ ↦ rfl⟩
    rw [ite_eq_right (fun h ↦ huns h.2), add_zero]
    exact hinv.dual_feas e he hni x y heq hxS hyS

/-! ### Preservation of `stepGrowLeaf` (Algorithm 2 Case 3, Leaf Parent) -/

theorem stepGrowLeaf_preserves [DecidableEq V] {L : List (Sym2 V)} {u v : V}
    (hL : IsForestArrival (L ++ [s(u, v)])) {st : ForestMCMState V} (hinv : ForestMCMInv L st)
    (hu : st.vtype u = .leaf) (hv : v ∉ activeVerts L) :
    ForestMCMInv (L ++ [s(u, v)]) (st.stepGrowLeaf u v) ∧
    ∀ e ∈ L, (st.stepGrowLeaf u v).x e ≤ st.x e := by
  classical
  have huv : u ≠ v := hL.not_reachable_of_append_singleton.1
  have he_notL : s(u, v) ∉ L := hL.not_reachable_of_append_singleton.2.1
  obtain ⟨_, hroot_u, p, hpu, hpeL, hpgrow, huniq_u⟩ := hinv.leaf_props u hu
  have hup : u ≠ p := (hinv.parent_spec u p hpu).1
  have hvt_v : st.vtype v = .inactive := (hinv.vtype_inactive v).mpr hv
  have hpar_v : st.parent v = none := by
    cases h : st.parent v with
    | none => rfl
    | some q => exact absurd hvt_v (hinv.parent_spec v q h).2.2.2.2.1
  have hroot_v : st.isRoot v = false := by
    cases h : st.isRoot v with
    | false => rfl
    | true => have := (hinv.root_props v h).1; rw [hvt_v] at this; simp at this
  have hdisp := disposeLeafEdge_spec hinv.toExceptEmpty hu hpu (Finset.notMem_empty u)
    (fun _ h ↦ absurd h (Finset.notMem_empty _))
  set st₁ := st.disposeLeafEdge u
  obtain ⟨hinv1, hed1, hβ1, hvt1, hpar1, hrt1, hgr1, hrep1, hxpu3, hx1_le, hx1_ne, hα1_ne, _⟩ :=
    hdisp
  have hu1 : st₁.vtype u = .leaf := by rw [hvt1, hu]
  have hpu1 : st₁.parent u = some p := by rw [hpar1, hpu]
  have hinc_u1 : incidentSum L st₁.x u = st₁.x s(p, u) := hinv1.incidentSum_leaf_eq hu1 hpu1
  set x_uv : ℝ := 1 - incidentSum st₁.edges st₁.x u
  have hxuv_eq : x_uv = 1 - st₁.x s(p, u) := by simp only [x_uv, hed1, hinc_u1]
  have hxuv_lb : 5 / 8 ≤ x_uv := by linarith
  have hxuv_le1 : x_uv ≤ 1 := by linarith [hinv1.feasible.nonneg s(p, u)]
  have hxuv_grid : IsEighthGrid x_uv := by
    rw [hxuv_eq]
    exact isEighthGrid_sub (isEighthGrid_iff.mpr ⟨8, by norm_num⟩) (hinv1.x_grid s(p, u))
      (by linarith)
  have hu_act : u ∈ activeVerts L := mem_activeVerts_iff.mpr ⟨s(p, u), hpeL, by simp⟩
  have hu_ni : ¬ ∃ e₀, u ∈ e₀ ∧ IsIsolatedEdge L e₀ := fun ⟨e₀, hue₀, hi₀⟩ ↦ by
    have := (hinv.vtype_isolated u).mpr ⟨e₀, hue₀, hi₀⟩; rw [hu] at this; simp at this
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
      if w = u then 1 else if w = v then x_uv else incidentSum L st₁.x w := by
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
      rw [hcongr, hinc_u1, hxuv_eq]; ring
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
  set st_new : ForestMCMState V :=
    { st₁ with
      edges := st₁.edges ++ [s(u, v)]
      x := Function.update st₁.x s(u, v) x_uv
      α := Function.update st₁.α u x_uv
      vtype := Function.update (Function.update st₁.vtype u .typeA) v .leaf
      parent := Function.update st₁.parent v (some u)
      isGrowing := Function.update st₁.isGrowing s(u, v) true }
  have hstep_eq : st.stepGrowLeaf u v = st_new := by rw [ForestMCMState.stepGrowLeaf_eq]
  have hcs_new : ∀ w, st_new.childSum w =
      if w = u then x_uv else st₁.childSum w := by
    intro w
    rw [ForestMCMState.childSum_eq, ForestMCMState.childSum_eq]
    dsimp only [st_new]
    rw [hed1]
    by_cases hwu : w = u
    · subst hwu
      rw [ite_eq_left rfl]
      have hfilt : (activeVertsFinset (L ++ [s(w, v)])).filter
          (fun c ↦ Function.update st₁.parent v (some w) c = some w) = {v} := by
        ext c; simp only [Finset.mem_filter, mem_activeVertsFinset_iff, hact_new,
          Finset.mem_singleton]
        constructor
        · rintro ⟨_, hcw⟩
          by_cases hcv : c = v
          · exact hcv
          · rw [Function.update_of_ne hcv] at hcw
            exfalso
            rcases (hinv1.parent_spec c w hcw).2.2.2.1 with h4 | h4 <;> rw [hu1] at h4 <;>
              simp at h4
        · rintro rfl; exact ⟨Or.inr rfl, by rw [Function.update_self]⟩
      rw [hfilt, Finset.sum_singleton, Function.update_self]
    · rw [ite_eq_right hwu]
      refine Finset.sum_congr ?_ fun c hc ↦ ?_
      · ext c
        simp only [Finset.mem_filter, mem_activeVertsFinset_iff, hact_new]
        constructor
        · rintro ⟨hc, hcw⟩
          have hcv : c ≠ v := fun h ↦ by
            subst h; rw [Function.update_self] at hcw; injection hcw with h; exact hwu h.symm
          rw [Function.update_of_ne hcv] at hcw
          exact ⟨hc.resolve_right hcv, hcw⟩
        · rintro ⟨hcL, hcw⟩
          have hcv : c ≠ v := fun h ↦ hv (h ▸ hcL)
          exact ⟨Or.inl hcL, by rw [Function.update_of_ne hcv]; exact hcw⟩
      · have hcw' : st₁.parent c = some w := (Finset.mem_filter.mp hc).2
        have hwv : w ≠ v := fun h ↦ by
          subst h
          rcases (hinv1.parent_spec c w hcw').2.2.2.1 with h4 | h4 <;>
            rw [hvt1, hvt_v] at h4 <;> simp at h4
        have hne : s(w, c) ≠ s(u, v) := fun h ↦ by
          have hw : w ∈ s(u, v) := h ▸ by simp
          rw [Sym2.mem_iff] at hw; exact hw.elim hwu hwv
        exact Function.update_of_ne hne x_uv st₁.x
  have hvt_v1 : st₁.vtype v = .inactive := by rw [hvt1, hvt_v]
  have hpar_v1 : st₁.parent v = none := by rw [hpar1, hpar_v]
  have hroot_v1 : st₁.isRoot v = false := by rw [hrt1, hroot_v]
  have hroot_u1 : st₁.isRoot u = false := by rw [hrt1, hroot_u]
  rw [hstep_eq]
  refine ⟨?_, fun e he ↦ ?_⟩
  · refine ⟨by dsimp only [st_new]; simp [hed1], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      <;> dsimp only [st_new]
    · -- feasible
      refine ⟨fun e ↦ ?_, fun e he ↦ ?_, fun w ↦ ?_⟩
      · by_cases h : e = s(u, v)
        · rw [h, Function.update_self]; linarith
        · rw [Function.update_of_ne h]; exact hinv1.feasible.nonneg e
      · have hne : e ≠ s(u, v) := fun h ↦ he (by simp [h])
        rw [Function.update_of_ne hne]
        exact hinv1.feasible.zero_of_notMem e fun hm ↦ he (List.mem_append_left _ hm)
      · rw [hinc_new w]; split_ifs
        · exact le_rfl
        · exact hxuv_le1
        · exact hinv1.feasible.incident_le_one w
    · -- x_grid
      intro e; by_cases h : e = s(u, v)
      · rw [h, Function.update_self]; exact hxuv_grid
      · rw [Function.update_of_ne h]; exact hinv1.x_grid e
    · -- α_grid
      intro w; by_cases h : w = u
      · rw [h, Function.update_self]; exact hxuv_grid
      · rw [Function.update_of_ne h]; exact hinv1.α_grid w
    · -- α_zero_inactive
      intro w hw
      have hwu : w ≠ u := fun h ↦ hw ((hact_new w).mpr (Or.inl (h ▸ hu_act)))
      rw [Function.update_of_ne hwu]
      exact hinv1.α_zero_inactive w fun hm ↦ hw ((hact_new w).mpr (Or.inl hm))
    · -- β_zero_notMem
      intro e he; exact hinv1.β_zero_notMem e fun hm ↦ he (List.mem_append_left _ hm)
    · -- vtype_inactive
      intro w; by_cases hwv : w = v
      · subst hwv; simp [hact_new]
      · rw [Function.update_of_ne hwv]
        by_cases hwu : w = u
        · subst hwu; simp only [Function.update_self, reduceCtorEq, false_iff, not_not]
          exact (hact_new w).mpr (Or.inl hu_act)
        · rw [Function.update_of_ne hwu, hinv1.vtype_inactive w, hact_new w]; simp [hwv]
    · -- vtype_isolated
      intro w; by_cases hwv : w = v
      · subst hwv; simp only [Function.update_self, reduceCtorEq, false_iff]
        rintro ⟨e, hwe, hi⟩
        have hiL := (isIsolatedEdge_append_grow_noniso hu_act hu_ni hv e).mp hi
        exact hv (mem_activeVerts_iff.mpr ⟨e, hiL.mem, hwe⟩)
      · rw [Function.update_of_ne hwv]
        by_cases hwu : w = u
        · subst hwu; simp only [Function.update_self, reduceCtorEq, false_iff]
          rintro ⟨e, hwe, hi⟩
          exact hu_ni ⟨e, hwe, (isIsolatedEdge_append_grow_noniso hu_act hu_ni hv e).mp hi⟩
        · rw [Function.update_of_ne hwu, hinv1.vtype_isolated w]
          constructor
          · rintro ⟨e, hwe, hiL⟩
            exact ⟨e, hwe, (isIsolatedEdge_append_grow_noniso hu_act hu_ni hv e).mpr hiL⟩
          · rintro ⟨e, hwe, hi⟩
            exact ⟨e, hwe, (isIsolatedEdge_append_grow_noniso hu_act hu_ni hv e).mp hi⟩
    · -- iso_edge_x
      intro e hi
      have hiL := (isIsolatedEdge_append_grow_noniso hu_act hu_ni hv e).mp hi
      have hne : e ≠ s(u, v) := fun h ↦ he_notL (h ▸ hiL.mem)
      rw [Function.update_of_ne hne, Function.update_of_ne hne]; exact hinv1.iso_edge_x e hiL
    · -- iso_vert_props
      intro w hw
      have hwv : w ≠ v := fun h ↦ by subst h; simp at hw
      have hwu : w ≠ u := fun h ↦ by
        subst h; rw [Function.update_of_ne huv, Function.update_self] at hw; simp at hw
      rw [Function.update_of_ne hwv, Function.update_of_ne hwu] at hw
      rw [Function.update_of_ne hwu, Function.update_of_ne hwv]
      exact hinv1.iso_vert_props w hw
    · -- leaf_props
      intro w hw
      by_cases hwv : w = v
      · subst hwv
        refine ⟨by rw [Function.update_of_ne huv.symm]; exact hinv1.α_zero_inactive w hv,
          hroot_v1, u, by rw [Function.update_self], by simp, by rw [Function.update_self],
          fun e he hwe ↦ ?_⟩
        rcases List.mem_append.mp he with heL | heS
        · exact absurd (mem_activeVerts_iff.mpr ⟨e, heL, hwe⟩) hv
        · exact List.mem_singleton.mp heS
      · rw [Function.update_of_ne hwv] at hw
        have hwu : w ≠ u := fun h ↦ by subst h; rw [Function.update_self] at hw; simp at hw
        rw [Function.update_of_ne hwu] at hw
        obtain ⟨h1, h2, q, hq1, hq2, hq3, hq4⟩ := hinv1.leaf_props w hw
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
      obtain ⟨h1, h2⟩ := hinv1.root_props r hr
      have hrv : r ≠ v := fun h ↦ by subst h; rw [hvt_v1] at h1; simp at h1
      have hru : r ≠ u := fun h ↦ by subst h; rw [hu1] at h1; simp at h1
      rw [Function.update_of_ne hrv, Function.update_of_ne hru, Function.update_of_ne hrv]
      exact ⟨h1, h2⟩
    · -- parent_spec
      intro c q hcq
      by_cases hcv : c = v
      · subst hcv; rw [Function.update_self] at hcq; injection hcq with h; subst h
        refine ⟨huv.symm, by simp, by rw [Function.update_self],
          Or.inl (by rw [Function.update_of_ne huv, Function.update_self]),
          by rw [Function.update_self]; simp, by rw [Function.update_self]; simp⟩
      · rw [Function.update_of_ne hcv] at hcq
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hinv1.parent_spec c q hcq
        have hqv : q ≠ v := fun h ↦ by
          subst h; rcases h4 with h4 | h4 <;> rw [hvt_v1] at h4 <;> simp at h4
        have hqu : q ≠ u := fun h ↦ by
          subst h; rcases h4 with h4 | h4 <;> rw [hu1] at h4 <;> simp at h4
        have hne : s(q, c) ≠ s(u, v) := fun h ↦ he_notL (h ▸ h2)
        rw [Function.update_of_ne hne, Function.update_of_ne hqv, Function.update_of_ne hqu]
        refine ⟨h1, List.mem_append_left _ h2, h3, h4, ?_, ?_⟩
        · by_cases hcu : c = u
          · subst hcu; rw [Function.update_of_ne huv, Function.update_self]; simp
          · rw [Function.update_of_ne hcv, Function.update_of_ne hcu]; exact h5
        · by_cases hcu : c = u
          · subst hcu; rw [Function.update_of_ne huv, Function.update_self]; simp
          · rw [Function.update_of_ne hcv, Function.update_of_ne hcu]; exact h6
    · -- parent_asymm
      intro x y hxy hyx
      by_cases hxv : x = v
      · subst hxv; rw [Function.update_self] at hxy; injection hxy with h; subst h
        rw [Function.update_of_ne huv, hpu1] at hyx
        injection hyx with hpv; exact hv (hpv ▸ mem_activeVerts_iff.mpr ⟨s(p, u), hpeL, by simp⟩)
      · rw [Function.update_of_ne hxv] at hxy
        have hyv : y ≠ v := fun h ↦ by
          subst h; rcases (hinv1.parent_spec x y hxy).2.2.2.1 with h4 | h4 <;>
            rw [hvt_v1] at h4 <;> simp at h4
        rw [Function.update_of_ne hyv] at hyx
        exact hinv1.parent_asymm x y hxy hyx
    · -- growing_edge_oriented
      intro e he hg
      by_cases h : e = s(u, v)
      · exact ⟨u, v, h, by rw [Function.update_self]⟩
      · rw [Function.update_of_ne h] at hg
        have heL : e ∈ L := (List.mem_append.mp he).resolve_right (by simpa using h)
        obtain ⟨par, ch, rfl, hpc⟩ := hinv1.growing_edge_oriented e heL hg
        have hcv : ch ≠ v := fun h' ↦ by
          subst h'; exact (hinv1.parent_spec ch par hpc).2.2.2.2.1 hvt_v1
        exact ⟨par, ch, rfl, by rw [Function.update_of_ne hcv]; exact hpc⟩
    · -- merging_edge_props
      intro e he hg hni
      have hne : e ≠ s(u, v) := fun h ↦ by rw [h, Function.update_self] at hg; simp at hg
      rw [Function.update_of_ne hne] at hg
      have heL : e ∈ L := (List.mem_append.mp he).resolve_right (by simpa using hne)
      have hniL : ¬ IsIsolatedEdge L e := fun hi ↦
        hni ((isIsolatedEdge_append_grow_noniso hu_act hu_ni hv e).mpr hi)
      obtain ⟨x, y, rfl, hx, hy, hpos⟩ := hinv1.merging_edge_props e heL hg hniL
      have hxv : x ≠ v := fun h ↦ by
        subst h; rcases hx with hx | hx <;> rw [hvt_v1] at hx <;> simp at hx
      have hxu : x ≠ u := fun h ↦ by
        subst h; rcases hx with hx | hx <;> rw [hu1] at hx <;> simp at hx
      have hyv : y ≠ v := fun h ↦ by
        subst h; rcases hy with hy | hy <;> rw [hvt_v1] at hy <;> simp at hy
      have hyu : y ≠ u := fun h ↦ by
        subst h; rcases hy with hy | hy <;> rw [hu1] at hy <;> simp at hy
      rw [Function.update_of_ne hne]
      refine ⟨x, y, rfl,
        by rw [Function.update_of_ne hxv, Function.update_of_ne hxu]; exact hx,
        by rw [Function.update_of_ne hyv, Function.update_of_ne hyu]; exact hy,
        fun hp ↦ by
          rw [Function.update_of_ne hxv, Function.update_of_ne hxu,
            Function.update_of_ne hyv, Function.update_of_ne hyu]
          exact hpos hp⟩
    · -- nonroot_typeA_has_parent
      intro w hw hnr
      have hwv : w ≠ v := fun h ↦ by subst h; simp at hw
      rw [Function.update_of_ne hwv] at hw
      by_cases hwu : w = u
      · subst hwu; exact ⟨p, by rw [Function.update_of_ne huv]; exact hpu1⟩
      · rw [Function.update_of_ne hwu] at hw
        rw [Function.update_of_ne hwv]
        exact hinv1.nonroot_typeA_has_parent w hw hnr
    · -- typeA_no_pos_merging
      intro w hw e he hwe hg
      have hne : e ≠ s(u, v) := fun h ↦ by rw [h, Function.update_self] at hg; simp at hg
      rw [Function.update_of_ne hne] at hg ⊢
      have heL : e ∈ L := (List.mem_append.mp he).resolve_right (by simpa using hne)
      have hwv : w ≠ v := fun h ↦ by subst h; simp at hw
      rw [Function.update_of_ne hwv] at hw
      by_cases hwu : w = u
      · subst hwu
        exfalso
        have heq := huniq_u e heL hwe
        rw [heq, hgr1, hpgrow] at hg; simp at hg
      · rw [Function.update_of_ne hwu] at hw
        exact hinv1.typeA_no_pos_merging w hw e heL hwe hg
    · -- typeA_parent_only
      intro w hw
      have hwv : w ≠ v := fun h ↦ by subst h; simp at hw
      rw [Function.update_of_ne hwv] at hw
      have hcs := hcs_new w; dsimp only [st_new] at hcs
      by_cases hwu : w = u
      · subst hwu
        simp only [Function.update_self, hcs, ↓reduceIte, hroot_u1, Bool.false_eq_true, sub_zero]
      · rw [Function.update_of_ne hwu] at hw
        simp only [Function.update_of_ne hwu, hcs, ite_eq_right hwu]
        exact hinv1.typeA_parent_only w hw
    · -- typeA_inv
      intro w hw
      have hwv : w ≠ v := fun h ↦ by subst h; simp at hw
      rw [Function.update_of_ne hwv] at hw
      by_cases hwu : w = u
      · subst hwu; rw [Function.update_self]
        exact ⟨by linarith, fun _ ↦ hxuv_lb⟩
      · rw [Function.update_of_ne hwu] at hw
        rw [Function.update_of_ne hwu]
        refine ⟨(hinv1.typeA_inv w hw).1, fun ⟨c, hcw, hcl⟩ ↦ ?_⟩
        have hcv : c ≠ v := fun h ↦ by
          subst h; rw [Function.update_self] at hcw; injection hcw with h; exact hwu h.symm
        have hcu : c ≠ u := fun h ↦ by
          subst h; rw [Function.update_of_ne huv, Function.update_self] at hcl; simp at hcl
        rw [Function.update_of_ne hcv] at hcw
        rw [Function.update_of_ne hcv, Function.update_of_ne hcu] at hcl
        have hcnot : c ∉ ({u} : Finset V) := by simpa using hcu
        exact (hinv1.typeA_inv w hw).2 ⟨c, hcnot, hcw, hcl⟩
    · -- unstable_spec
      intro c q hcq hxc
      by_cases hcv : c = v
      · subst hcv; rw [Function.update_self] at hcq; injection hcq with h; subst h
        refine ⟨by rw [Function.update_self],
          by rw [Function.update_of_ne huv, Function.update_self],
          Or.inr ⟨hroot_u1, Or.inl fun d hdu ↦ ?_⟩⟩
        by_cases hdv : d = c
        · exact hdv
        · rw [Function.update_of_ne hdv] at hdu
          exfalso
          rcases (hinv1.parent_spec d u hdu).2.2.2.1 with h4 | h4 <;> rw [hu1] at h4 <;> simp at h4
      · rw [Function.update_of_ne hcv] at hcq
        have hne : s(q, c) ≠ s(u, v) := fun h ↦ he_notL (h ▸ (hinv1.parent_spec c q hcq).2.1)
        rw [Function.update_of_ne hne] at hxc
        have hcu : c ≠ u := fun h ↦ by
          subst h; rw [hpu1] at hcq; injection hcq with hEq; subst hEq; linarith
        have hqu : q ≠ u := fun h ↦ by
          subst h
          rcases (hinv1.parent_spec c q hcq).2.2.2.1 with h4 | h4 <;> rw [hu1] at h4 <;> simp at h4
        have hqv : q ≠ v := fun h ↦ by
          subst h
          rcases (hinv1.parent_spec c q hcq).2.2.2.1 with h4 | h4 <;>
            rw [hvt_v1] at h4 <;> simp at h4
        obtain ⟨hcl, hqA, hdisj⟩ := hinv1.unstable_spec c q hcq hxc
        refine ⟨by rw [Function.update_of_ne hcv, Function.update_of_ne hcu]; exact hcl,
          by rw [Function.update_of_ne hqv, Function.update_of_ne hqu]; exact hqA, ?_⟩
        rcases hdisj with ⟨hr, hx4, c', hne', hc'q, hall, hc'case⟩ | ⟨hnr, hcase⟩
        · left
          have hc'v : c' ≠ v := fun h ↦ by
            subst h; exact (hinv1.parent_spec c' q hc'q).2.2.2.2.1 hvt_v1
          have hne'e : s(q, c') ≠ s(u, v) := fun h ↦
            he_notL (h ▸ (hinv1.parent_spec c' q hc'q).2.1)
          refine ⟨hr, by rw [Function.update_of_ne hne]; exact hx4, c', hne',
            by rw [Function.update_of_ne hc'v]; exact hc'q, fun d hdq ↦ ?_, ?_⟩
          · have hdv : d ≠ v := fun h ↦ by
              subst h; rw [Function.update_self] at hdq; injection hdq with h; exact hqu h.symm
            rw [Function.update_of_ne hdv] at hdq; exact hall d hdq
          · rw [Function.update_of_ne hne'e]
            rcases hc'case with ⟨hc'l, hc'4⟩ | ⟨hnl, hc'3⟩
            · have hc'u : c' ≠ u := fun h ↦ by
                subst h; rw [hpu1] at hc'q; injection hc'q with hEq; subst hEq; linarith
              left
              exact ⟨by rw [Function.update_of_ne hc'v, Function.update_of_ne hc'u]; exact hc'l,
                hc'4⟩
            · right
              refine ⟨?_, hc'3⟩
              rcases hnl with hnl | hc'in
              · by_cases hc'u : c' = u
                · subst hc'u; rw [Function.update_of_ne huv, Function.update_self]; simp
                · rw [Function.update_of_ne hc'v, Function.update_of_ne hc'u]; exact hnl
              · have hc'u : c' = u := by simpa using hc'in
                subst hc'u; rw [Function.update_of_ne huv, Function.update_self]; simp
        · right
          have hcs := hcs_new q; dsimp only [st_new] at hcs
          rw [hcs, ite_eq_right hqu, Function.update_of_ne hne]
          refine ⟨hnr, hcase.imp (fun hall d hdq ↦ ?_) id⟩
          have hdv : d ≠ v := fun h ↦ by
            subst h; rw [Function.update_self] at hdq; injection hdq with h; exact hqu h.symm
          rw [Function.update_of_ne hdv] at hdq; exact hall d hdq
    · -- typeB_inv
      intro w hw
      have hwv : w ≠ v := fun h ↦ by subst h; simp at hw
      have hwu : w ≠ u := fun h ↦ by
        subst h; rw [Function.update_of_ne huv, Function.update_self] at hw; simp at hw
      rw [Function.update_of_ne hwv, Function.update_of_ne hwu] at hw
      rw [Function.update_of_ne hwu]
      obtain ⟨h1, h2, h3⟩ := hinv1.typeB_inv w hw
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
      · rcases hinv1.β_spec e heL with h0 | ⟨hb, hg, hni, hx, x, y, rfl, hxB, hyB⟩
        · exact Or.inl h0
        · right
          have hne : s(x, y) ≠ s(u, v) := fun h ↦ he_notL (h ▸ heL)
          have hxv : x ≠ v := fun h ↦ by subst h; rw [hvt_v1] at hxB; simp at hxB
          have hxu : x ≠ u := fun h ↦ by subst h; rw [hu1] at hxB; simp at hxB
          have hyv : y ≠ v := fun h ↦ by subst h; rw [hvt_v1] at hyB; simp at hyB
          have hyu : y ≠ u := fun h ↦ by subst h; rw [hu1] at hyB; simp at hyB
          rw [Function.update_of_ne hne, Function.update_of_ne hne]
          refine ⟨hb, hg,
            fun hi ↦ hni ((isIsolatedEdge_append_grow_noniso hu_act hu_ni hv _).mp hi),
            hx, x, y, rfl,
            by rw [Function.update_of_ne hxv, Function.update_of_ne hxu]; exact hxB,
            by rw [Function.update_of_ne hyv, Function.update_of_ne hyu]; exact hyB⟩
      · rw [List.mem_singleton.mp heS]; exact Or.inl (hinv1.β_zero_notMem s(u, v) he_notL)
    · -- β_disjoint
      intro e₁ h1 e₂ h2 hne hb1 hb2
      have h1L : e₁ ∈ L := (List.mem_append.mp h1).resolve_right fun h ↦ by
        rw [List.mem_singleton.mp h, hinv1.β_zero_notMem s(u, v) he_notL] at hb1; norm_num at hb1
      have h2L : e₂ ∈ L := (List.mem_append.mp h2).resolve_right fun h ↦ by
        rw [List.mem_singleton.mp h, hinv1.β_zero_notMem s(u, v) he_notL] at hb2; norm_num at hb2
      exact hinv1.β_disjoint e₁ h1L e₂ h2L hne hb1 hb2
    · -- unsafe_spec
      intro w hw
      have hwv : w ≠ v := fun h ↦ by subst h; simp at hw
      have hwu : w ≠ u := fun h ↦ by
        subst h; rw [Function.update_of_ne huv, Function.update_self] at hw; simp at hw
      rw [Function.update_of_ne hwv, Function.update_of_ne hwu] at hw
      rw [Function.update_of_ne hwu, hinc_new w, ite_eq_right hwu, ite_eq_right hwv]
      rcases hinv1.unsafe_spec w hw with hs | ⟨hα, hinc, e, heL, hwe, hb⟩
      · exact Or.inl hs
      · exact Or.inr ⟨hα, hinc, e, List.mem_append_left _ heL, hwe, hb⟩
    · -- reps_valid
      intro r hr
      obtain ⟨hrA, hrNI⟩ := hinv1.reps_valid r hr
      have hrv : r ≠ v := fun h ↦ hv (h ▸ hrA)
      refine ⟨(hact_new r).mpr (Or.inl hrA), ?_⟩
      by_cases hru : r = u
      · subst hru; rw [Function.update_of_ne huv, Function.update_self]; simp
      · rw [Function.update_of_ne hrv, Function.update_of_ne hru]; exact hrNI
    · -- reps_disj
      intro r₁ h1 r₂ h2 hne
      have h1v : r₁ ≠ v := fun h ↦ hv (h ▸ (hinv1.reps_valid r₁ h1).1)
      have h2v : r₂ ≠ v := fun h ↦ hv (h ▸ (hinv1.reps_valid r₂ h2).1)
      rw [reachable_append_new_leaf hv h1v h2v]
      exact hinv1.reps_disj r₁ h1 r₂ h2 hne
    · -- reps_cover
      intro w hw hni
      by_cases hwv : w = v
      · subst hwv
        obtain ⟨r, hr, hreach⟩ := hinv1.reps_cover u hu_act (by rw [hu1]; simp)
        have hrv : r ≠ w := fun h ↦ hv (h ▸ (hinv1.reps_valid r hr).1)
        exact ⟨r, hr, (graphOfEdges_adj.mpr ⟨huv.symm, by simp [Sym2.eq_swap]⟩).reachable.trans
          ((reachable_append_new_leaf hv huv hrv).mpr hreach)⟩
      · have hwL : w ∈ activeVerts L := ((hact_new w).mp hw).resolve_right hwv
        have hni1 : st₁.vtype w ≠ .isolated := by
          by_cases hwu : w = u
          · subst hwu; rw [hu1]; simp
          · rwa [Function.update_of_ne hwv, Function.update_of_ne hwu] at hni
        obtain ⟨r, hr, hreach⟩ := hinv1.reps_cover w hwL hni1
        have hrv : r ≠ v := fun h ↦ hv (h ▸ (hinv1.reps_valid r hr).1)
        exact ⟨r, hr, (reachable_append_new_leaf hv hwv hrv).mpr hreach⟩
    · -- surplus
      have hactF : activeVertsFinset (L ++ [s(u, v)]) = insert v (activeVertsFinset L) := by
        ext w; simp [mem_activeVertsFinset_iff, hact_new, or_comm]
      have hisoF : isolatedEdgesFinset (L ++ [s(u, v)]) = isolatedEdgesFinset L := by
        ext e; simp [mem_isolatedEdgesFinset, isIsolatedEdge_append_grow_noniso hu_act hu_ni hv]
      have hu_in_act : u ∈ activeVertsFinset L := mem_activeVertsFinset_iff.mpr hu_act
      have hαu1 : st₁.α u = 0 := (hinv1.leaf_props u hu1).1
      have hsum_α : ∑ w ∈ activeVertsFinset (L ++ [s(u, v)]), Function.update st₁.α u x_uv w =
          (∑ w ∈ activeVertsFinset L, st₁.α w) + x_uv := by
        rw [hactF, Finset.sum_insert (by simp [mem_activeVertsFinset_iff, hv]),
          Function.update_of_ne huv.symm, hinv1.α_zero_inactive v hv, zero_add]
        rw [← Finset.add_sum_erase _ _ hu_in_act, Function.update_self,
          ← Finset.add_sum_erase _ st₁.α hu_in_act, hαu1, zero_add]
        have hcongr : ∑ w ∈ (activeVertsFinset L).erase u, Function.update st₁.α u x_uv w =
            ∑ w ∈ (activeVertsFinset L).erase u, st₁.α w :=
          Finset.sum_congr rfl fun w hw ↦ Function.update_of_ne (Finset.mem_erase.mp hw).1 _ _
        rw [hcongr]; ring
      have hsum_β : ∑ e ∈ (L ++ [s(u, v)]).toFinset, st₁.β e = ∑ e ∈ L.toFinset, st₁.β e := by
        rw [htoF, Finset.sum_insert (by simp [he_notL]), hinv1.β_zero_notMem s(u, v) he_notL]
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
      rw [hsum_α, hsum_β, hisoF, hfc]; linarith [hinv1.surplus]
    · -- dual_feas
      intro e he hni x y heq
      by_cases h1 : e = s(u, v)
      · have hsym : s(x, y) = s(u, v) := heq.symm.trans h1
        have hβ0 : st₁.β e = 0 := hinv1.β_zero_notMem e (h1 ▸ he_notL)
        rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [Function.update_self, Function.update_of_ne huv.symm, hinv1.α_zero_inactive y hv, hβ0]
          linarith
        · rw [Function.update_self, Function.update_of_ne huv.symm, hinv1.α_zero_inactive x hv, hβ0]
          linarith
      · have heL : e ∈ L := (List.mem_append.mp he).resolve_right (by simpa using h1)
        have hniL : ¬ IsIsolatedEdge L e := fun hi ↦
          hni ((isIsolatedEdge_append_grow_noniso hu_act hu_ni hv e).mpr hi)
        have hβnn : 0 ≤ st₁.β e := by
          rcases hinv1.β_spec e heL with h | h
          · linarith
          · linarith [h.1]
        by_cases hxu : x = u
        · subst hxu; rw [Function.update_self]
          have heqpu : e = s(p, x) := huniq_u e heL (heq ▸ by simp)
          have hyp : y = p := by
            rcases Sym2.eq_iff.mp (heq.symm.trans heqpu) with ⟨h, _⟩ | ⟨_, h⟩
            · exact absurd h hup
            · exact h
          subst hyp; rw [Function.update_of_ne hup.symm]
          have hαp : 0 ≤ st₁.α y := isEighthGrid_nonneg (hinv1.α_grid y)
          linarith
        · by_cases hyu : y = u
          · subst hyu; rw [Function.update_self, Function.update_of_ne hxu]
            have hαx : 0 ≤ st₁.α x := isEighthGrid_nonneg (hinv1.α_grid x)
            linarith
          · rw [Function.update_of_ne hxu, Function.update_of_ne hyu]
            exact hinv1.dual_feas e heL hniL x y heq (by simpa using hxu) (by simpa using hyu)
  · have hne : e ≠ s(u, v) := fun h ↦ he_notL (h ▸ he)
    dsimp only [st_new]
    rw [Function.update_of_ne hne]
    exact hx1_le e

end ForestMCMSafe

end Papers.arxiv_2410_21727

end
