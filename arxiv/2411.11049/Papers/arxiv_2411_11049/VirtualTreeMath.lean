module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Petruschka, "Fault-Equivalent Lowest
   Common Ancestors", arXiv:2411.11049, https://arxiv.org/abs/2411.11049. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11049.LinearDP
public import Papers.arxiv_2411_11049.EulerTour
import Mathlib.Tactic.Linarith

/-!
# Virtual Tree (Auxiliary Tree) and Monotone-Stack Construction for `FLCA(M, f)`

Pure mathematical foundation for the uniform `O(|M|)`-time FLCA query algorithm (independent of `f`
and `n`) on a preprocessed tree, repairing Claim 7 (`cl:runtime`, `main.tex:374–419`) and Theorem
1(3) (`thm:FLCA`, `main.tex:196`) for DFS-preorder-sorted marked sets `M`.

## Main definitions

* `Papers.arxiv_2411_11049.virtualVerts`: the compressed virtual tree vertex set
  `{ v | dpHasM v ∧ (v ∈ M ∨ 2 ≤ dpActiveCnt v) }` (closure of `M` under `lca₂`).
* `Papers.arxiv_2411_11049.IsVtParent`: the parent relation in the virtual tree (lowest strict
  ancestor belonging to `virtualVerts`).
* `Papers.arxiv_2411_11049.vtStackPop`, `Papers.arxiv_2411_11049.vtStackStep`,
  `Papers.arxiv_2411_11049.vtBuild`: functional specification of the monotone-stack virtual-tree
  algorithm matching the Word-RAM query implementation.

## Main results

* `Papers.arxiv_2411_11049.lca_mem_virtualVerts`,
  `Papers.arxiv_2411_11049.isAncestor_lca_of_mem_virtualVerts`: `lca M` is the virtual-tree root.
* `Papers.arxiv_2411_11049.virtualVerts_closed_lca₂`: `virtualVerts` is closed under `lca₂`.
* `Papers.arxiv_2411_11049.card_vtChildren_eq_dpActiveCnt`: for every `v ∈ virtualVerts`, the
  number of virtual-tree children of `v` equals `dpActiveCnt v` in `T`.
* `Papers.arxiv_2411_11049.dpBudget_lca_eq`,
  `Papers.arxiv_2411_11049.dpBudget_eq_dpPass_of_isVtParent`: top-down budgets pass unchanged
  across compressed unary chains, so the virtual-tree 2-pass DP computes `algFLCA` for all `f ≥ 1`.
* `Papers.arxiv_2411_11049.vtBuild_spec`: on any nonempty list `M` strictly sorted by
  `inst.firstIdx`, `vtBuild` produces a duplicate-free post-order list `post` of length
  `≤ 2 * M.length - 1` spanning `virtualVerts`, ending at `lca M`, with exact `IsVtParent` pointers
  and at most `2 * M.length - 1` pop-loop iterations.
-/

namespace Papers.arxiv_2411_11049

open SimpleGraph

private lemma isAncestor_total (inst : TreeInstance) {a b z : Fin inst.n}
    (haz : inst.hT.IsAncestor inst.s a z) (hbz : inst.hT.IsAncestor inst.s b z) :
    inst.hT.IsAncestor inst.s a b ∨ inst.hT.IsAncestor inst.s b a := by
  have ha := (inst.isAncestor_iff_firstIdx_between).mp haz
  have hb := (inst.isAncestor_iff_firstIdx_between).mp hbz
  by_cases hab : inst.firstIdx a ≤ inst.firstIdx b
  · exact Or.inl ((inst.isAncestor_iff_firstIdx_between).mpr ⟨hab, by omega⟩)
  · exact Or.inr ((inst.isAncestor_iff_firstIdx_between).mpr ⟨by omega, by omega⟩)

public section

/-! ### Virtual Tree Vertex Set and Parent Relation -/

/-- The virtual (compressed/auxiliary) tree vertex set for marked set `M`: vertices whose subtree
intersects `M` and that are either marked or branch into at least two active subtrees. -/
noncomputable def virtualVerts (inst : TreeInstance) (M : Finset (Fin inst.n)) :
    Finset (Fin inst.n) := by
  classical
  exact Finset.univ.filter fun v ↦
    dpHasM inst.hT inst.s M v ∧ (v ∈ M ∨ 2 ≤ dpActiveCnt inst.hT inst.s M v)

theorem mem_virtualVerts_iff (inst : TreeInstance) {M : Finset (Fin inst.n)} {v : Fin inst.n} :
    v ∈ virtualVerts inst M ↔
      dpHasM inst.hT inst.s M v ∧ (v ∈ M ∨ 2 ≤ dpActiveCnt inst.hT inst.s M v) := by
  classical
  simp [virtualVerts]

theorem subset_virtualVerts (inst : TreeInstance) (M : Finset (Fin inst.n)) :
    M ⊆ virtualVerts inst M := by
  intro v hv
  rw [mem_virtualVerts_iff]
  exact ⟨(dpHasM_iff_exists_mem inst.hT inst.s M v).mpr ⟨v, hv, inst.hT.isAncestor_refl inst.s v⟩,
    Or.inl hv⟩

theorem lca_mem_virtualVerts (inst : TreeInstance) {M : Finset (Fin inst.n)} (hM : M.Nonempty) :
    lca inst.hT inst.s M hM ∈ virtualVerts inst M := by
  set r := lca inst.hT inst.s M hM
  have ⟨m₀, hm₀⟩ := hM
  have hr_has : dpHasM inst.hT inst.s M r :=
    (dpHasM_iff_exists_mem inst.hT inst.s M r).mpr ⟨m₀, hm₀, lca_isAncestor inst.hT inst.s hM hm₀⟩
  rw [mem_virtualVerts_iff]
  refine ⟨hr_has, ?_⟩
  by_cases hrM : r ∈ M
  · exact Or.inl hrM
  · right
    rw [← card_activeChildren]
    exact two_le_card_activeChildren_of_lca_not_mem inst.hT inst.s hM hrM

theorem isAncestor_lca_of_mem_virtualVerts (inst : TreeInstance) {M : Finset (Fin inst.n)}
    (hM : M.Nonempty) {v : Fin inst.n} (hv : v ∈ virtualVerts inst M) :
    inst.hT.IsAncestor inst.s (lca inst.hT inst.s M hM) v := by
  set r := lca inst.hT inst.s M hM
  obtain ⟨hhas, hbranch⟩ := (mem_virtualVerts_iff inst).mp hv
  obtain ⟨m, hmM, hvm⟩ := (dpHasM_iff_exists_mem inst.hT inst.s M v).mp hhas
  have hrm : inst.hT.IsAncestor inst.s r m := lca_isAncestor inst.hT inst.s hM hmM
  rcases isAncestor_total inst hrm hvm with hrv | hvr
  · exact hrv
  · by_cases hEq : v = r
    · rw [hEq]; exact inst.hT.isAncestor_refl inst.s r
    · exfalso
      have hsp := childToward_spec inst.hT hvr (Ne.symm hEq)
      set c := childToward inst.hT inst.s v r
      rcases hbranch with hvM | h2
      · exact hEq (inst.hT.isAncestor_antisymm hvr (lca_isAncestor inst.hT inst.s hM hvM))
      · have hsub : activeChildren inst.hT inst.s M v ⊆ {c} := by
          intro c' hc'
          rw [Finset.mem_singleton]
          obtain ⟨hvc', hc'_has⟩ := (mem_activeChildren_iff_dpHasM inst.hT inst.s).mp hc'
          obtain ⟨m', hm'M, hc'm'⟩ := (dpHasM_iff_exists_mem inst.hT inst.s M c').mp hc'_has
          have hcm' : inst.hT.IsAncestor inst.s c m' :=
            inst.hT.isAncestor_trans hsp.2 (lca_isAncestor inst.hT inst.s hM hm'M)
          by_contra hne
          exact Set.disjoint_left.mp (inst.hT.disjoint_sector_of_isChild_ne hvc' hsp.1 hne)
            ((inst.hT.mem_sector_iff (o := inst.s)).mpr hc'm')
            ((inst.hT.mem_sector_iff (o := inst.s)).mpr hcm')
        have hle : dpActiveCnt inst.hT inst.s M v ≤ 1 := by
          rw [← card_activeChildren]
          exact (Finset.card_le_card hsub).trans (by simp)
        omega

theorem virtualVerts_closed_lca₂ (inst : TreeInstance) {M : Finset (Fin inst.n)}
    {u v : Fin inst.n} (hu : u ∈ virtualVerts inst M) (hv : v ∈ virtualVerts inst M) :
    lca₂ inst.hT inst.s u v ∈ virtualVerts inst M := by
  set w := lca₂ inst.hT inst.s u v
  by_cases hwu : w = u
  · rwa [hwu]
  · by_cases hwv : w = v
    · rwa [hwv]
    · obtain ⟨hu_has, -⟩ := (mem_virtualVerts_iff inst).mp hu
      obtain ⟨hv_has, -⟩ := (mem_virtualVerts_iff inst).mp hv
      have hwu_anc : inst.hT.IsAncestor inst.s w u := lca₂_isAncestor_left inst.hT inst.s u v
      have hwv_anc : inst.hT.IsAncestor inst.s w v := lca₂_isAncestor_right inst.hT inst.s u v
      have hspu := childToward_spec inst.hT hwu_anc (Ne.symm hwu)
      have hspv := childToward_spec inst.hT hwv_anc (Ne.symm hwv)
      set cu := childToward inst.hT inst.s w u
      set cv := childToward inst.hT inst.s w v
      have hcu_ne_cv : cu ≠ cv := by
        intro heq
        have hcu_anc_v : inst.hT.IsAncestor inst.s cu v := heq ▸ hspv.2
        have hcu_anc_w : inst.hT.IsAncestor inst.s cu w :=
          (isAncestor_lca₂_iff inst.hT inst.s cu u v).mpr ⟨hspu.2, hcu_anc_v⟩
        exact hspu.1.ne (inst.hT.isAncestor_antisymm hspu.1.isAncestor hcu_anc_w)
      have hcu_has : dpHasM inst.hT inst.s M cu := by
        obtain ⟨m, hm, hum⟩ := (dpHasM_iff_exists_mem inst.hT inst.s M u).mp hu_has
        exact (dpHasM_iff_exists_mem inst.hT inst.s M cu).mpr
          ⟨m, hm, inst.hT.isAncestor_trans hspu.2 hum⟩
      have hcv_has : dpHasM inst.hT inst.s M cv := by
        obtain ⟨m, hm, hvm⟩ := (dpHasM_iff_exists_mem inst.hT inst.s M v).mp hv_has
        exact (dpHasM_iff_exists_mem inst.hT inst.s M cv).mpr
          ⟨m, hm, inst.hT.isAncestor_trans hspv.2 hvm⟩
      have hw_has : dpHasM inst.hT inst.s M w := by
        obtain ⟨m, hm, hum⟩ := (dpHasM_iff_exists_mem inst.hT inst.s M u).mp hu_has
        exact (dpHasM_iff_exists_mem inst.hT inst.s M w).mpr
          ⟨m, hm, inst.hT.isAncestor_trans hwu_anc hum⟩
      rw [mem_virtualVerts_iff]
      refine ⟨hw_has, Or.inr ?_⟩
      rw [← card_activeChildren]
      have hpair : ({cu, cv} : Finset (Fin inst.n)) ⊆ activeChildren inst.hT inst.s M w := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact (mem_activeChildren_iff_dpHasM inst.hT inst.s).mpr ⟨hspu.1, hcu_has⟩
        · exact (mem_activeChildren_iff_dpHasM inst.hT inst.s).mpr ⟨hspv.1, hcv_has⟩
      have hcard : ({cu, cv} : Finset (Fin inst.n)).card = 2 := Finset.card_pair hcu_ne_cv
      have := Finset.card_le_card hpair
      omega

/-- `v` is the virtual-tree parent of `u` iff `u, v ∈ virtualVerts`, `v` is a strict ancestor of
`u`, and no vertex of `virtualVerts` lies strictly between `v` and `u`. -/
def IsVtParent (inst : TreeInstance) (M : Finset (Fin inst.n)) (u v : Fin inst.n) : Prop :=
  u ∈ virtualVerts inst M ∧ v ∈ virtualVerts inst M ∧
    inst.hT.IsAncestor inst.s v u ∧ v ≠ u ∧
    ∀ x ∈ virtualVerts inst M, inst.hT.IsAncestor inst.s v x →
      inst.hT.IsAncestor inst.s x u → x = v ∨ x = u

theorem IsVtParent.child_mem {inst : TreeInstance} {M : Finset (Fin inst.n)} {u v : Fin inst.n}
    (h : IsVtParent inst M u v) : u ∈ virtualVerts inst M := h.1

theorem IsVtParent.parent_mem {inst : TreeInstance} {M : Finset (Fin inst.n)} {u v : Fin inst.n}
    (h : IsVtParent inst M u v) : v ∈ virtualVerts inst M := h.2.1

theorem IsVtParent.isAncestor {inst : TreeInstance} {M : Finset (Fin inst.n)} {u v : Fin inst.n}
    (h : IsVtParent inst M u v) : inst.hT.IsAncestor inst.s v u := h.2.2.1

theorem IsVtParent.ne {inst : TreeInstance} {M : Finset (Fin inst.n)} {u v : Fin inst.n}
    (h : IsVtParent inst M u v) : v ≠ u := h.2.2.2.1

theorem isVtParent_unique (inst : TreeInstance) {M : Finset (Fin inst.n)} {u v₁ v₂ : Fin inst.n}
    (h₁ : IsVtParent inst M u v₁) (h₂ : IsVtParent inst M u v₂) : v₁ = v₂ := by
  rcases isAncestor_total inst h₁.2.2.1 h₂.2.2.1 with h12 | h21
  · rcases h₁.2.2.2.2 v₂ h₂.2.1 h12 h₂.2.2.1 with rfl | hEq
    · rfl
    · exact (h₂.2.2.2.1 hEq).elim
  · rcases h₂.2.2.2.2 v₁ h₁.2.1 h21 h₁.2.2.1 with rfl | hEq
    · rfl
    · exact (h₁.2.2.2.1 hEq).elim

theorem exists_isVtParent (inst : TreeInstance) {M : Finset (Fin inst.n)} (hM : M.Nonempty)
    {u : Fin inst.n} (hu : u ∈ virtualVerts inst M) (hne : u ≠ lca inst.hT inst.s M hM) :
    ∃ v : Fin inst.n, IsVtParent inst M u v := by
  classical
  set S := (virtualVerts inst M).filter fun a ↦ inst.hT.IsAncestor inst.s a u ∧ a ≠ u
  have hS : S.Nonempty := by
    refine ⟨lca inst.hT inst.s M hM, Finset.mem_filter.mpr ⟨lca_mem_virtualVerts inst hM, ?_, ?_⟩⟩
    · exact isAncestor_lca_of_mem_virtualVerts inst hM hu
    · exact Ne.symm hne
  obtain ⟨v, hvS, hv_max⟩ := Finset.exists_max_image S (fun a ↦ inst.T.vertexLength inst.s a) hS
  obtain ⟨hvV, hvu, hv_ne⟩ := Finset.mem_filter.mp hvS
  refine ⟨v, hu, hvV, hvu, hv_ne, fun x hxV hvx hxu ↦ ?_⟩
  by_cases hxu_eq : x = u
  · exact Or.inr hxu_eq
  · left
    by_contra hxv_ne
    have hxS : x ∈ S := Finset.mem_filter.mpr ⟨hxV, hxu, hxu_eq⟩
    have hle := hv_max x hxS
    have hlt := inst.hT.vertexLength_lt_of_isAncestor_ne hvx (Ne.symm hxv_ne)
    omega

/-- Virtual-tree children of `v` in `virtualVerts inst M`. -/
noncomputable def vtChildren (inst : TreeInstance) (M : Finset (Fin inst.n)) (v : Fin inst.n) :
    Finset (Fin inst.n) := by
  classical
  exact (virtualVerts inst M).filter fun u ↦ IsVtParent inst M u v

theorem mem_vtChildren_iff (inst : TreeInstance) {M : Finset (Fin inst.n)} {v u : Fin inst.n} :
    u ∈ vtChildren inst M v ↔ IsVtParent inst M u v := by
  classical
  simp only [vtChildren, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- **Exact Active-Child Bijection**: for every `v ∈ virtualVerts`, the number of virtual-tree
children of `v` equals `dpActiveCnt v` in the full tree `T`. -/
theorem card_vtChildren_eq_dpActiveCnt (inst : TreeInstance) {M : Finset (Fin inst.n)}
    {v : Fin inst.n} (hv : v ∈ virtualVerts inst M) :
    (vtChildren inst M v).card = dpActiveCnt inst.hT inst.s M v := by
  classical
  rw [← card_activeChildren]
  refine Finset.card_bij (fun u _ ↦ childToward inst.hT inst.s v u) ?_ ?_ ?_
  · intro u hu
    have hp := (mem_vtChildren_iff inst).mp hu
    have hsp := childToward_spec inst.hT hp.2.2.1 (Ne.symm hp.2.2.2.1)
    obtain ⟨hu_has, -⟩ := (mem_virtualVerts_iff inst).mp hp.1
    obtain ⟨m, hm, hum⟩ := (dpHasM_iff_exists_mem inst.hT inst.s M u).mp hu_has
    exact (mem_activeChildren_iff_dpHasM inst.hT inst.s).mpr
      ⟨hsp.1, (dpHasM_iff_exists_mem inst.hT inst.s M _).mpr
        ⟨m, hm, inst.hT.isAncestor_trans hsp.2 hum⟩⟩
  · intro u₁ hu₁ u₂ hu₂ heq
    have hp₁ := (mem_vtChildren_iff inst).mp hu₁
    have hp₂ := (mem_vtChildren_iff inst).mp hu₂
    have hsp₁ := childToward_spec inst.hT hp₁.2.2.1 (Ne.symm hp₁.2.2.2.1)
    have hsp₂ := childToward_spec inst.hT hp₂.2.2.1 (Ne.symm hp₂.2.2.2.1)
    set c := childToward inst.hT inst.s v u₁
    have hc_u₁ : inst.hT.IsAncestor inst.s c u₁ := hsp₁.2
    have hc_u₂ : inst.hT.IsAncestor inst.s c u₂ := heq ▸ hsp₂.2
    set w := lca₂ inst.hT inst.s u₁ u₂
    have hwV : w ∈ virtualVerts inst M := virtualVerts_closed_lca₂ inst hp₁.1 hp₂.1
    have hcw : inst.hT.IsAncestor inst.s c w :=
      (isAncestor_lca₂_iff inst.hT inst.s c u₁ u₂).mpr ⟨hc_u₁, hc_u₂⟩
    have hvw : inst.hT.IsAncestor inst.s v w := inst.hT.isAncestor_trans hsp₁.1.isAncestor hcw
    have hw_ne_v : w ≠ v := by
      intro h; subst h
      exact hsp₁.1.ne (inst.hT.isAncestor_antisymm hsp₁.1.isAncestor hcw)
    have hwu₁ : w = u₁ :=
      (hp₁.2.2.2.2 w hwV hvw (lca₂_isAncestor_left inst.hT inst.s u₁ u₂)).resolve_left hw_ne_v
    have hwu₂ : w = u₂ :=
      (hp₂.2.2.2.2 w hwV hvw (lca₂_isAncestor_right inst.hT inst.s u₁ u₂)).resolve_left hw_ne_v
    exact hwu₁.symm.trans hwu₂
  · intro c hc
    obtain ⟨hvc, hc_has⟩ := (mem_activeChildren_iff_dpHasM inst.hT inst.s).mp hc
    set S := (virtualVerts inst M).filter fun x ↦ inst.hT.IsAncestor inst.s c x
    have hS : S.Nonempty := by
      obtain ⟨m, hm, hcm⟩ := (dpHasM_iff_exists_mem inst.hT inst.s M c).mp hc_has
      exact ⟨m, Finset.mem_filter.mpr ⟨subset_virtualVerts inst M hm, hcm⟩⟩
    obtain ⟨u, huS, hu_min⟩ := Finset.exists_min_image S (fun x ↦ inst.T.vertexLength inst.s x) hS
    obtain ⟨huV, hcu⟩ := Finset.mem_filter.mp huS
    have hvu : inst.hT.IsAncestor inst.s v u := inst.hT.isAncestor_trans hvc.isAncestor hcu
    have hv_ne_u : v ≠ u := by
      intro h; subst h
      exact hvc.ne (inst.hT.isAncestor_antisymm hvc.isAncestor hcu)
    have hct : childToward inst.hT inst.s v u = c := by
      have hsp := childToward_spec inst.hT hvu (Ne.symm hv_ne_u)
      by_contra hne
      exact Set.disjoint_left.mp (inst.hT.disjoint_sector_of_isChild_ne hsp.1 hvc hne)
        ((inst.hT.mem_sector_iff (o := inst.s)).mpr hsp.2)
        ((inst.hT.mem_sector_iff (o := inst.s)).mpr hcu)
    refine ⟨u, (mem_vtChildren_iff inst).mpr ⟨huV, hv, hvu, hv_ne_u, fun x hxV hvx hxu ↦ ?_⟩, hct⟩
    by_cases hxv : x = v
    · exact Or.inl hxv
    · right
      have hspx := childToward_spec inst.hT hvx hxv
      have hcx : inst.hT.IsAncestor inst.s c x := by
        have hcx_eq : childToward inst.hT inst.s v x = c := by
          by_contra hne
          exact Set.disjoint_left.mp (inst.hT.disjoint_sector_of_isChild_ne hspx.1 hvc hne)
            ((inst.hT.mem_sector_iff (o := inst.s)).mpr (inst.hT.isAncestor_trans hspx.2 hxu))
            ((inst.hT.mem_sector_iff (o := inst.s)).mpr hcu)
        exact hcx_eq ▸ hspx.2
      have hxS : x ∈ S := Finset.mem_filter.mpr ⟨hxV, hcx⟩
      have hle := hu_min x hxS
      by_contra hne
      have hlt := inst.hT.vertexLength_lt_of_isAncestor_ne hxu hne
      omega

/-! ### Budget Propagation Across Unary Chains and Virtual-Tree DP Equivalence -/

private theorem dpBudget_eq_dpPass_along_chain (inst : TreeInstance) (M : Finset (Fin inst.n))
    (f : ℕ) :
    ∀ (d : ℕ) (v u : Fin inst.n),
      inst.T.vertexLength inst.s u - inst.T.vertexLength inst.s v = d →
      inst.hT.IsAncestor inst.s v u → v ≠ u → dpHasM inst.hT inst.s M u →
      (∀ x, inst.hT.IsAncestor inst.s v x → inst.hT.IsAncestor inst.s x u →
        x ≠ v → x ≠ u → x ∉ virtualVerts inst M) →
      dpBudget inst.hT inst.s M f u = dpPass inst.hT inst.s M f v := by
  intro d
  induction d with
  | zero =>
    intro v u hdiff hvu hne _ _
    have hlt := inst.hT.vertexLength_lt_of_isAncestor_ne hvu hne
    omega
  | succ k ih =>
    intro v u hdiff hvu hne hu_has hno
    have hu_ne_s : u ≠ inst.s := by
      intro h; subst h
      exact hne ((inst.hT.isAncestor_root_iff (o := inst.s)).mp hvu)
    set p := inst.hT.treeParent inst.s u
    have hpu_child : inst.hT.IsChild inst.s p u := inst.hT.isChild_treeParent hu_ne_s
    have hvp : inst.hT.IsAncestor inst.s v p :=
      ((inst.hT.isAncestor_iff_eq_or_isAncestor_treeParent hu_ne_s).mp hvu).resolve_left hne
    rw [dpBudget_of_isChild_of_hasM inst.hT inst.s M f hpu_child hu_has]
    by_cases hpv : p = v
    · rw [hpv]
    · have hp_has : dpHasM inst.hT inst.s M p := by
        obtain ⟨m, hm, hum⟩ := (dpHasM_iff_exists_mem inst.hT inst.s M u).mp hu_has
        exact (dpHasM_iff_exists_mem inst.hT inst.s M p).mpr
          ⟨m, hm, inst.hT.isAncestor_trans hpu_child.isAncestor hum⟩
      have hp_not_V : p ∉ virtualVerts inst M :=
        hno p hvp hpu_child.isAncestor hpv hpu_child.ne
      have hp_not_M : p ∉ M := fun hm ↦ hp_not_V (subset_virtualVerts inst M hm)
      have hp_cnt_lt : dpActiveCnt inst.hT inst.s M p < 2 := by
        by_contra hge
        exact hp_not_V ((mem_virtualVerts_iff inst).mpr ⟨hp_has, Or.inr (by omega)⟩)
      have hp_cnt_pos : 0 < dpActiveCnt inst.hT inst.s M p :=
        ((dpHasM_iff inst.hT inst.s M p).mp hp_has).resolve_left hp_not_M
      have hp_cnt1 : dpActiveCnt inst.hT inst.s M p = 1 := by omega
      rw [dpPass_eq_budget_of_activeCnt_one inst.hT inst.s M f hp_not_M hp_cnt1]
      have hlen_u := hpu_child.vertexLength_eq
      have hlen_vp := inst.hT.vertexLength_lt_of_isAncestor_ne hvp (Ne.symm hpv)
      refine ih v p (by omega) hvp (Ne.symm hpv) hp_has fun x hvx hxp hxv hxp_ne ↦ ?_
      exact hno x hvx (inst.hT.isAncestor_trans hxp hpu_child.isAncestor) hxv (fun hxu ↦ by
        subst hxu; exact hpu_child.ne (inst.hT.isAncestor_antisymm hpu_child.isAncestor hxp))

/-- Budget reaching the virtual-tree root `lca M` is always `f`. -/
theorem dpBudget_lca_eq (inst : TreeInstance) {M : Finset (Fin inst.n)} (hM : M.Nonempty) (f : ℕ) :
    dpBudget inst.hT inst.s M f (lca inst.hT inst.s M hM) = f := by
  set r := lca inst.hT inst.s M hM
  by_cases hrs : r = inst.s
  · rw [hrs, dpBudget_root]
  · have hr_has : dpHasM inst.hT inst.s M r :=
      ((mem_virtualVerts_iff inst).mp (lca_mem_virtualVerts inst hM)).1
    have hno : ∀ x, inst.hT.IsAncestor inst.s inst.s x → inst.hT.IsAncestor inst.s x r →
        x ≠ inst.s → x ≠ r → x ∉ virtualVerts inst M := by
      intro x _ hxr _ hxr_ne hxV
      have hrx := isAncestor_lca_of_mem_virtualVerts inst hM hxV
      exact hxr_ne (inst.hT.isAncestor_antisymm hxr hrx)
    have hpass := dpBudget_eq_dpPass_along_chain inst M f
      (inst.T.vertexLength inst.s r - inst.T.vertexLength inst.s inst.s) inst.s r rfl
      (inst.hT.isAncestor_root inst.s r) (Ne.symm hrs) hr_has hno
    rw [hpass]
    have hs_not_V : inst.s ∉ virtualVerts inst M := by
      intro hsV
      exact hrs (inst.hT.isAncestor_antisymm (inst.hT.isAncestor_root inst.s r)
        (isAncestor_lca_of_mem_virtualVerts inst hM hsV)).symm
    have hs_not_M : inst.s ∉ M := fun hm ↦ hs_not_V (subset_virtualVerts inst M hm)
    have hs_has : dpHasM inst.hT inst.s M inst.s := by
      obtain ⟨m, hm⟩ := hM
      exact (dpHasM_iff_exists_mem inst.hT inst.s M inst.s).mpr
        ⟨m, hm, inst.hT.isAncestor_root inst.s m⟩
    have hs_cnt_lt : dpActiveCnt inst.hT inst.s M inst.s < 2 := by
      by_contra hge
      exact hs_not_V ((mem_virtualVerts_iff inst).mpr ⟨hs_has, Or.inr (by omega)⟩)
    have hs_cnt_pos : 0 < dpActiveCnt inst.hT inst.s M inst.s :=
      ((dpHasM_iff inst.hT inst.s M inst.s).mp hs_has).resolve_left hs_not_M
    have hs_cnt1 : dpActiveCnt inst.hT inst.s M inst.s = 1 := by omega
    rw [dpPass_eq_budget_of_activeCnt_one inst.hT inst.s M f hs_not_M hs_cnt1, dpBudget_root]

/-- Budget reaching any non-root virtual-tree vertex `u` equals `dpPass` at its virtual-tree parent
`v`. -/
theorem dpBudget_eq_dpPass_of_isVtParent (inst : TreeInstance) {M : Finset (Fin inst.n)} (f : ℕ)
    {u v : Fin inst.n} (hp : IsVtParent inst M u v) :
    dpBudget inst.hT inst.s M f u = dpPass inst.hT inst.s M f v := by
  have hu_has : dpHasM inst.hT inst.s M u := ((mem_virtualVerts_iff inst).mp hp.1).1
  refine dpBudget_eq_dpPass_along_chain inst M f
    (inst.T.vertexLength inst.s u - inst.T.vertexLength inst.s v) v u rfl
    hp.2.2.1 hp.2.2.2.1 hu_has fun x hvx hxu hxv hxu_ne hxV ↦ ?_
  rcases hp.2.2.2.2 x hxV hvx hxu with rfl | rfl
  · exact hxv rfl
  · exact hxu_ne rfl

/-- Every vertex emitted by `dpEmits` lies in `virtualVerts`. -/
theorem mem_virtualVerts_of_dpEmits (inst : TreeInstance) {M : Finset (Fin inst.n)} {f : ℕ}
    {v : Fin inst.n} (hem : dpEmits inst.hT inst.s M f v) :
    v ∈ virtualVerts inst M := by
  rw [dpEmits_iff] at hem
  rcases hem.2 with hvM | ⟨hne1, hlt⟩
  · exact subset_virtualVerts inst M hvM
  · have h2 : 2 ≤ dpActiveCnt inst.hT inst.s M v := by omega
    have hhas : dpHasM inst.hT inst.s M v :=
      (dpHasM_iff inst.hT inst.s M v).mpr (Or.inr (by omega))
    exact (mem_virtualVerts_iff inst).mpr ⟨hhas, Or.inr h2⟩

theorem algFLCA_subset_virtualVerts (inst : TreeInstance) {M : Finset (Fin inst.n)}
    (hM : M.Nonempty) {f : ℕ} (hf : 1 ≤ f) :
    algFLCA inst.hT inst.s M hM f ⊆ virtualVerts inst M := fun v hv ↦
  mem_virtualVerts_of_dpEmits inst ((dpEmits_iff_mem_algFLCA inst.hT inst.s hM hf v).mpr hv)

/-! ### Euler-Tour Interval Helpers and Monotone-Stack Virtual Tree -/

/-- If `a` is an ancestor of both `x` and `y`, and `firstIdx x ≤ firstIdx z ≤ firstIdx y`, then
`a` is an ancestor of `z`. -/
theorem isAncestor_of_firstIdx_between (inst : TreeInstance) {a x y z : Fin inst.n}
    (hax : inst.hT.IsAncestor inst.s a x) (hay : inst.hT.IsAncestor inst.s a y)
    (h1 : inst.firstIdx x ≤ inst.firstIdx z) (h2 : inst.firstIdx z ≤ inst.firstIdx y) :
    inst.hT.IsAncestor inst.s a z := by
  have hx := (inst.isAncestor_iff_firstIdx_between).mp hax
  have hy := (inst.isAncestor_iff_firstIdx_between).mp hay
  exact (inst.isAncestor_iff_firstIdx_between).mpr ⟨by omega, by omega⟩

/-- If `a` is an ancestor of `x`, `firstIdx x < firstIdx y`, and `¬ IsAncestor a y`, then
`lastIdx a < firstIdx y`. -/
theorem lastIdx_lt_of_not_isAncestor (inst : TreeInstance) {a x y : Fin inst.n}
    (hax : inst.hT.IsAncestor inst.s a x) (hxy : inst.firstIdx x < inst.firstIdx y)
    (hnot : ¬ inst.hT.IsAncestor inst.s a y) :
    inst.lastIdx a < inst.firstIdx y := by
  have hx := (inst.isAncestor_iff_firstIdx_between).mp hax
  by_contra hge
  exact hnot ((inst.isAncestor_iff_firstIdx_between).mpr ⟨by omega, by omega⟩)

/-- Adding a new vertex `v` strictly after all vertices of a nonempty prefix `P` (with maximum
`firstIdx` element `lastP`) adds only `{v, lca₂ lastP v}` to `virtualVerts`. -/
theorem virtualVerts_insert_sorted (inst : TreeInstance) {P : Finset (Fin inst.n)}
    {lastP v : Fin inst.n} (hlast : lastP ∈ P)
    (hmax : ∀ x ∈ P, inst.firstIdx x ≤ inst.firstIdx lastP)
    (hlt : inst.firstIdx lastP < inst.firstIdx v) :
    virtualVerts inst (insert v P) =
      insert v (insert (lca₂ inst.hT inst.s lastP v) (virtualVerts inst P)) := by
  set w := lca₂ inst.hT inst.s lastP v
  ext x
  simp only [Finset.mem_insert]
  constructor
  · intro hx
    by_cases hxv : x = v
    · exact Or.inl hxv
    · by_cases hxw : x = w
      · exact Or.inr (Or.inl hxw)
      · right; right
        obtain ⟨hx_has, hx_br⟩ := (mem_virtualVerts_iff inst).mp hx
        by_cases hxv_anc : inst.hT.IsAncestor inst.s x v
        · by_cases hxP : dpHasM inst.hT inst.s P x
          · obtain ⟨p, hpP, hxp⟩ := (dpHasM_iff_exists_mem inst.hT inst.s P x).mp hxP
            have hx_last : inst.hT.IsAncestor inst.s x lastP :=
              isAncestor_of_firstIdx_between inst hxp hxv_anc (hmax p hpP) (le_of_lt hlt)
            have hxw_anc : inst.hT.IsAncestor inst.s x w :=
              (isAncestor_lca₂_iff inst.hT inst.s x lastP v).mpr ⟨hx_last, hxv_anc⟩
            have hspw := childToward_spec inst.hT hxw_anc (Ne.symm hxw)
            set cw := childToward inst.hT inst.s x w
            have hcw_last : inst.hT.IsAncestor inst.s cw lastP :=
              inst.hT.isAncestor_trans hspw.2 (lca₂_isAncestor_left inst.hT inst.s lastP v)
            have hcw_v : inst.hT.IsAncestor inst.s cw v :=
              inst.hT.isAncestor_trans hspw.2 (lca₂_isAncestor_right inst.hT inst.s lastP v)
            have hact_eq : activeChildren inst.hT inst.s (insert v P) x =
                activeChildren inst.hT inst.s P x := by
              ext c
              simp only [mem_activeChildren_iff_dpHasM, dpHasM_iff_exists_mem, Finset.mem_insert]
              constructor
              · rintro ⟨hxc, m, rfl | hmP, hcm⟩
                · refine ⟨hxc, lastP, hlast, ?_⟩
                  have hccw : c = cw := by
                    by_contra hne
                    exact Set.disjoint_left.mp
                      (inst.hT.disjoint_sector_of_isChild_ne hxc hspw.1 hne)
                      ((inst.hT.mem_sector_iff (o := inst.s)).mpr hcm)
                      ((inst.hT.mem_sector_iff (o := inst.s)).mpr hcw_v)
                  exact hccw ▸ hcw_last
                · exact ⟨hxc, m, hmP, hcm⟩
              · rintro ⟨hxc, m, hmP, hcm⟩
                exact ⟨hxc, m, Or.inr hmP, hcm⟩
            rw [mem_virtualVerts_iff]
            refine ⟨hxP, ?_⟩
            rcases hx_br with hxM | h2
            · exact Or.inl ((Finset.mem_insert.mp hxM).resolve_left hxv)
            · right
              rw [← card_activeChildren, ← hact_eq, card_activeChildren]
              exact h2
          · exfalso
            rcases hx_br with hxM | h2
            · have hxP' : x ∈ P := (Finset.mem_insert.mp hxM).resolve_left hxv
              exact hxP ((dpHasM_iff_exists_mem inst.hT inst.s P x).mpr
                ⟨x, hxP', inst.hT.isAncestor_refl inst.s x⟩)
            · have hspv := childToward_spec inst.hT hxv_anc (Ne.symm hxv)
              have hsub : activeChildren inst.hT inst.s (insert v P) x ⊆
                  {childToward inst.hT inst.s x v} := by
                intro c hc
                rw [Finset.mem_singleton]
                obtain ⟨hxc, hc_has⟩ := (mem_activeChildren_iff_dpHasM inst.hT inst.s).mp hc
                obtain ⟨m, hm, hcm⟩ := (dpHasM_iff_exists_mem inst.hT inst.s _ c).mp hc_has
                rcases Finset.mem_insert.mp hm with rfl | hmP
                · by_contra hne
                  exact Set.disjoint_left.mp (inst.hT.disjoint_sector_of_isChild_ne hxc hspv.1 hne)
                    ((inst.hT.mem_sector_iff (o := inst.s)).mpr hcm)
                    ((inst.hT.mem_sector_iff (o := inst.s)).mpr hspv.2)
                · exact (hxP ((dpHasM_iff_exists_mem inst.hT inst.s P x).mpr
                    ⟨m, hmP, inst.hT.isAncestor_trans hxc.isAncestor hcm⟩)).elim
              have hle : dpActiveCnt inst.hT inst.s (insert v P) x ≤ 1 := by
                rw [← card_activeChildren]
                exact (Finset.card_le_card hsub).trans (by simp)
              omega
        · have hxP : dpHasM inst.hT inst.s P x := by
            obtain ⟨m, hm, hxm⟩ := (dpHasM_iff_exists_mem inst.hT inst.s _ x).mp hx_has
            rcases Finset.mem_insert.mp hm with rfl | hmP
            · exact (hxv_anc hxm).elim
            · exact (dpHasM_iff_exists_mem inst.hT inst.s P x).mpr ⟨m, hmP, hxm⟩
          have hact_eq : activeChildren inst.hT inst.s (insert v P) x =
              activeChildren inst.hT inst.s P x := by
            ext c
            simp only [mem_activeChildren_iff_dpHasM, dpHasM_iff_exists_mem, Finset.mem_insert]
            constructor
            · rintro ⟨hxc, m, rfl | hmP, hcm⟩
              · exact (hxv_anc (inst.hT.isAncestor_trans hxc.isAncestor hcm)).elim
              · exact ⟨hxc, m, hmP, hcm⟩
            · rintro ⟨hxc, m, hmP, hcm⟩
              exact ⟨hxc, m, Or.inr hmP, hcm⟩
          rw [mem_virtualVerts_iff]
          refine ⟨hxP, ?_⟩
          rcases hx_br with hxM | h2
          · exact Or.inl ((Finset.mem_insert.mp hxM).resolve_left hxv)
          · right
            rw [← card_activeChildren, ← hact_eq, card_activeChildren]
            exact h2
  · rintro (hxv | hxw | hxP)
    · rw [hxv]; exact subset_virtualVerts inst (insert v P) (Finset.mem_insert_self v P)
    · rw [hxw]
      exact virtualVerts_closed_lca₂ inst
        (subset_virtualVerts inst (insert v P) (Finset.mem_insert_of_mem hlast))
        (subset_virtualVerts inst (insert v P) (Finset.mem_insert_self v P))
    · obtain ⟨hhas, hbr⟩ := (mem_virtualVerts_iff inst).mp hxP
      rw [mem_virtualVerts_iff]
      refine ⟨?_, ?_⟩
      · obtain ⟨m, hm, hxm⟩ := (dpHasM_iff_exists_mem inst.hT inst.s P x).mp hhas
        exact (dpHasM_iff_exists_mem inst.hT inst.s _ x).mpr
          ⟨m, Finset.mem_insert_of_mem hm, hxm⟩
      · rcases hbr with hxM | h2
        · exact Or.inl (Finset.mem_insert_of_mem hxM)
        · right
          rw [← card_activeChildren] at h2 ⊢
          refine h2.trans (Finset.card_le_card fun c hc ↦ ?_)
          obtain ⟨hxc, hc_has⟩ := (mem_activeChildren_iff_dpHasM inst.hT inst.s).mp hc
          obtain ⟨m, hm, hcm⟩ := (dpHasM_iff_exists_mem inst.hT inst.s P c).mp hc_has
          exact (mem_activeChildren_iff_dpHasM inst.hT inst.s).mpr
            ⟨hxc, (dpHasM_iff_exists_mem inst.hT inst.s _ c).mpr
              ⟨m, Finset.mem_insert_of_mem hm, hcm⟩⟩

/-- State of the monotone-stack virtual-tree construction (`stk` is stored top-first). -/
structure VtStackState (inst : TreeInstance) where
  /-- Current right-spine stack (head = top, last = current root). -/
  stk : List (Fin inst.n)
  /-- Vertices already popped and finalized in post-order. -/
  post : List (Fin inst.n)
  /-- Virtual parent recorded whenever a vertex is popped. -/
  par : Fin inst.n → Fin inst.n
  /-- Cumulative pop-loop step counter. -/
  pops : ℕ

/-- Inner pop loop for `w = lca₂ top v`: pop while `stk` has at least two elements `u :: p :: _`
with `depth p ≥ depth w`. -/
@[expose] noncomputable def vtStackPop (inst : TreeInstance) (w : Fin inst.n) :
    VtStackState inst → VtStackState inst
  | ⟨u :: p :: tail, post, par, pops⟩ =>
    if inst.T.vertexLength inst.s w ≤ inst.T.vertexLength inst.s p then
      vtStackPop inst w ⟨p :: tail, post ++ [u], Function.update par u p, pops + 1⟩
    else
      ⟨u :: p :: tail, post, par, pops⟩
  | st => st
termination_by st => st.stk.length

/-- Single step of the monotone-stack construction adding the next vertex `v` in strictly
increasing `firstIdx` order. -/
@[expose] noncomputable def vtStackStep (inst : TreeInstance) (st : VtStackState inst)
    (v : Fin inst.n) : VtStackState inst :=
  match st.stk with
  | [] => ⟨[v], st.post, st.par, st.pops⟩
  | top :: _ =>
    let w := lca₂ inst.hT inst.s top v
    let st₁ := vtStackPop inst w st
    match st₁.stk with
    | [] => ⟨[v], st₁.post, st₁.par, st₁.pops⟩
    | top' :: tail =>
      if top' = w then
        ⟨v :: top' :: tail, st₁.post, st₁.par, st₁.pops⟩
      else
        ⟨v :: w :: tail, st₁.post ++ [top'], Function.update st₁.par top' w, st₁.pops⟩

/-- Flush the remaining right spine onto `post` at the end of the monotone-stack pass. -/
@[expose] def vtStackFlush (inst : TreeInstance) : VtStackState inst → VtStackState inst
  | ⟨[], post, par, pops⟩ => ⟨[], post, par, pops⟩
  | ⟨[r], post, par, pops⟩ => ⟨[], post ++ [r], par, pops⟩
  | ⟨u :: p :: tail, post, par, pops⟩ =>
    vtStackFlush inst ⟨p :: tail, post ++ [u], Function.update par u p, pops⟩
termination_by st => st.stk.length

/-- Full functional monotone-stack virtual-tree builder on a nonempty `firstIdx`-sorted list
`v₀ :: rest`. -/
@[expose] noncomputable def vtBuild (inst : TreeInstance) (v₀ : Fin inst.n)
    (rest : List (Fin inst.n)) : VtStackState inst :=
  vtStackFlush inst (rest.foldl (vtStackStep inst) ⟨[v₀], [], id, 0⟩)

theorem vtStackPop_singleton (inst : TreeInstance) (w u : Fin inst.n)
    (post : List (Fin inst.n)) (par : Fin inst.n → Fin inst.n) (pops : ℕ) :
    vtStackPop inst w ⟨[u], post, par, pops⟩ = ⟨[u], post, par, pops⟩ := by simp [vtStackPop]

theorem vtStackPop_cons_cons_le (inst : TreeInstance) (w u p : Fin inst.n)
    (tail post : List (Fin inst.n)) (par : Fin inst.n → Fin inst.n) (pops : ℕ)
    (hle : inst.T.vertexLength inst.s w ≤ inst.T.vertexLength inst.s p) :
    vtStackPop inst w ⟨u :: p :: tail, post, par, pops⟩ =
      vtStackPop inst w ⟨p :: tail, post ++ [u], Function.update par u p, pops + 1⟩ := by
  conv_lhs => unfold vtStackPop
  simp only [hle, ↓reduceIte]

theorem vtStackPop_cons_cons_gt (inst : TreeInstance) (w u p : Fin inst.n)
    (tail post : List (Fin inst.n)) (par : Fin inst.n → Fin inst.n) (pops : ℕ)
    (hgt : ¬ inst.T.vertexLength inst.s w ≤ inst.T.vertexLength inst.s p) :
    vtStackPop inst w ⟨u :: p :: tail, post, par, pops⟩ = ⟨u :: p :: tail, post, par, pops⟩ := by
  conv_lhs => unfold vtStackPop
  simp only [hgt, ↓reduceIte]

theorem vtStackStep_stk_length_pos (inst : TreeInstance) (st : VtStackState inst)
    (v : Fin inst.n) : 1 ≤ (vtStackStep inst st v).stk.length := by
  dsimp only [vtStackStep]; cases st.stk with
  | nil => simp
  | cons top _ =>
    dsimp only; cases (vtStackPop inst (lca₂ inst.hT inst.s top v) st).stk with
    | nil => simp
    | cons _ _ => dsimp only; split_ifs <;> simp

theorem vtStackStep_of_pop (inst : TreeInstance) (st st₁ : VtStackState inst)
    (top top' v : Fin inst.n) (tl tail : List (Fin inst.n))
    (hst : st.stk = top :: tl) (hpop : vtStackPop inst (lca₂ inst.hT inst.s top v) st = st₁)
    (hstk₁ : st₁.stk = top' :: tail) :
    vtStackStep inst st v =
      if top' = lca₂ inst.hT inst.s top v then ⟨v :: top' :: tail, st₁.post, st₁.par, st₁.pops⟩
      else ⟨v :: lca₂ inst.hT inst.s top v :: tail, st₁.post ++ [top'],
        Function.update st₁.par top' (lca₂ inst.hT inst.s top v), st₁.pops⟩ := by
  dsimp only [vtStackStep]; rw [hst]; dsimp only; rw [hpop, hstk₁]

theorem vtStackFlush_singleton (inst : TreeInstance) (r : Fin inst.n)
    (post : List (Fin inst.n)) (par : Fin inst.n → Fin inst.n) (pops : ℕ) :
    vtStackFlush inst ⟨[r], post, par, pops⟩ = ⟨[], post ++ [r], par, pops⟩ := by
  simp [vtStackFlush]

theorem vtStackFlush_cons_cons (inst : TreeInstance) (u p : Fin inst.n)
    (tail post : List (Fin inst.n)) (par : Fin inst.n → Fin inst.n) (pops : ℕ) :
    vtStackFlush inst ⟨u :: p :: tail, post, par, pops⟩ =
      vtStackFlush inst ⟨p :: tail, post ++ [u], Function.update par u p, pops⟩ := by
  rw [vtStackFlush]

theorem vtBuild_eq_flush (inst : TreeInstance) (v₀ : Fin inst.n) (rest : List (Fin inst.n)) :
    vtBuild inst v₀ rest = vtStackFlush inst (rest.foldl (vtStackStep inst) ⟨[v₀], [], id, 0⟩) :=
  rfl

/-- Stack-chain predicate: every consecutive pair `u :: p :: _` in `stk` satisfies `IsAncestor p u`
with `p ≠ u`. -/
def IsStrictAncChain (inst : TreeInstance) : List (Fin inst.n) → Prop
  | [] => True
  | [_] => True
  | u :: p :: tail =>
    inst.hT.IsAncestor inst.s p u ∧ p ≠ u ∧ IsStrictAncChain inst (p :: tail)

private lemma isStrictAncChain_mem_isAncestor (inst : TreeInstance) :
    ∀ {u : Fin inst.n} {tail : List (Fin inst.n)},
      IsStrictAncChain inst (u :: tail) → ∀ x ∈ tail,
        inst.hT.IsAncestor inst.s x u ∧ x ≠ u := by
  intro u tail
  induction tail generalizing u with
  | nil => intro _ _ h; simp at h
  | cons p rest ih =>
    intro ⟨hpu, hpne, hrest⟩ x hx
    rcases List.mem_cons.mp hx with rfl | hxr
    · exact ⟨hpu, hpne⟩
    · obtain ⟨hxp, hxne⟩ := ih hrest x hxr
      refine ⟨inst.hT.isAncestor_trans hxp hpu, ?_⟩
      intro hEq; subst hEq
      exact hpne (inst.hT.isAncestor_antisymm hpu hxp)

private lemma isStrictAncChain_nodup (inst : TreeInstance) :
    ∀ {L : List (Fin inst.n)}, IsStrictAncChain inst L → L.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | u :: p :: tail, h => by
    rw [List.nodup_cons]
    refine ⟨fun hu ↦ (isStrictAncChain_mem_isAncestor inst h u hu).2 rfl,
      isStrictAncChain_nodup inst h.2.2⟩

private lemma getLast_isAncestor_mem_chain (inst : TreeInstance) :
    ∀ (L : List (Fin inst.n)) (hL : L ≠ []), IsStrictAncChain inst L → ∀ x ∈ L,
      inst.hT.IsAncestor inst.s (L.getLast hL) x := by
  intro L
  induction L with
  | nil => intro h; exact (h rfl).elim
  | cons a t ihL =>
    cases t with
    | nil =>
      intro _ _ x hx
      simp only [List.mem_singleton] at hx
      rw [hx]
      exact inst.hT.isAncestor_refl inst.s a
    | cons b t' =>
      intro _ hchL x hx
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact inst.hT.isAncestor_trans (ihL (by simp) hchL.2.2 b (by simp)) hchL.1
      · exact ihL (by simp) hchL.2.2 x hxt

/-- Strict-gap invariant along a stack chain `L` relative to vertex set `S`: no vertex of `S`
lies strictly between two consecutive elements `u :: p :: _` of `L`. -/
def HasNoBetweenIn (inst : TreeInstance) (S : Finset (Fin inst.n)) : List (Fin inst.n) → Prop
  | [] => True
  | [_] => True
  | u :: p :: tail =>
    (∀ x ∈ S, inst.hT.IsAncestor inst.s p x → inst.hT.IsAncestor inst.s x u → x = p ∨ x = u) ∧
      HasNoBetweenIn inst S (p :: tail)

private lemma not_mem_chain_of_between_head_last (inst : TreeInstance) {S : Finset (Fin inst.n)}
    {x : Fin inst.n} (hxS : x ∈ S) :
    ∀ (L : List (Fin inst.n)) (hL : L ≠ []),
      IsStrictAncChain inst L → HasNoBetweenIn inst S L → x ∉ L →
      inst.hT.IsAncestor inst.s x (L.head hL) →
      inst.hT.IsAncestor inst.s (L.getLast hL) x → False := by
  intro L
  induction L with
  | nil => intro h; exact (h rfl).elim
  | cons a t ihL =>
    cases t with
    | nil =>
      intro _ _ _ hnot hax hlast_x
      have heq : a = x := inst.hT.isAncestor_antisymm hlast_x hax
      exact hnot (by simp [heq])
    | cons b t' =>
      intro _ hchL hnbL hnot hax hlast_x
      have hxa_ne : x ≠ a := fun h ↦ hnot (by simp [h])
      have hxb_ne : x ≠ b := fun h ↦ hnot (by simp [h])
      rcases isAncestor_total inst hchL.1 hax with hbx | hxb
      · rcases hnbL.1 x hxS hbx hax with h | h
        · exact hxb_ne h
        · exact hxa_ne h
      · exact ihL (by simp) hchL.2.2 hnbL.2 (fun hm ↦ hnot (List.mem_cons_of_mem a hm))
          hxb (by simpa using hlast_x)

/-- Monotone-stack loop invariant after processing a nonempty strictly `firstIdx`-sorted prefix
`P` ending at `lastP`. -/
structure VtInv (inst : TreeInstance) (P : Finset (Fin inst.n)) (lastP : Fin inst.n)
    (st : VtStackState inst) : Prop where
  stk_ne : st.stk ≠ []
  stk_head : st.stk.head stk_ne = lastP
  chain : IsStrictAncChain inst st.stk
  post_nodup : st.post.Nodup
  disj : ∀ x ∈ st.post, x ∉ st.stk
  cover : st.post.toFinset ∪ st.stk.toFinset = virtualVerts inst P
  post_done : ∀ x ∈ st.post, inst.lastIdx x < inst.firstIdx lastP
  post_par : ∀ x ∈ st.post, IsVtParent inst P x (st.par x)
  post_par_later : ∀ (i : ℕ) (hi : i < st.post.length),
    let u := st.post[i]'hi
    st.par u ∈ st.stk ∨ ∃ (j : ℕ) (hj : j < st.post.length), i < j ∧ st.post[j]'hj = st.par u
  no_between : HasNoBetweenIn inst (virtualVerts inst P) st.stk
  size_le : st.post.length + st.stk.length ≤ 2 * P.card - 1
  pops_le : st.pops ≤ st.post.length

private lemma vtStackPop_spec (inst : TreeInstance) {P : Finset (Fin inst.n)} {lastP v : Fin inst.n}
    (hlt : inst.firstIdx lastP < inst.firstIdx v) :
    ∀ (st : VtStackState inst),
      (hstk : st.stk ≠ []) →
      IsStrictAncChain inst st.stk →
      inst.hT.IsAncestor inst.s (st.stk.head hstk) lastP →
      st.post.Nodup →
      (∀ x ∈ st.post, x ∉ st.stk) →
      st.post.toFinset ∪ st.stk.toFinset = virtualVerts inst P →
      (∀ x ∈ st.post, inst.lastIdx x < inst.firstIdx v) →
      (∀ x ∈ st.post, IsVtParent inst P x (st.par x)) →
      (∀ (i : ℕ) (hi : i < st.post.length),
        let u := st.post[i]'hi
        st.par u ∈ st.stk ∨
          ∃ (j : ℕ) (hj : j < st.post.length), i < j ∧ st.post[j]'hj = st.par u) →
      HasNoBetweenIn inst (virtualVerts inst P) st.stk →
      st.pops ≤ st.post.length →
      let w := lca₂ inst.hT inst.s lastP v
      let st' := vtStackPop inst w st
      ∃ (hstk' : st'.stk ≠ []),
        IsStrictAncChain inst st'.stk ∧
        inst.hT.IsAncestor inst.s (st'.stk.head hstk') lastP ∧
        (∀ tail, st'.stk = st'.stk.head hstk' :: tail →
          ∀ p ∈ tail, inst.T.vertexLength inst.s p < inst.T.vertexLength inst.s w) ∧
        (inst.T.vertexLength inst.s (st.stk.head hstk) ≥ inst.T.vertexLength inst.s w →
          inst.T.vertexLength inst.s (st'.stk.head hstk') ≥ inst.T.vertexLength inst.s w) ∧
        st'.post.Nodup ∧
        (∀ x ∈ st'.post, x ∉ st'.stk) ∧
        st'.post.toFinset ∪ st'.stk.toFinset = virtualVerts inst P ∧
        (∀ x ∈ st'.post, inst.lastIdx x < inst.firstIdx v) ∧
        (∀ x ∈ st'.post, IsVtParent inst P x (st'.par x)) ∧
        (∀ (i : ℕ) (hi : i < st'.post.length),
          let u := st'.post[i]'hi
          st'.par u ∈ st'.stk ∨
            ∃ (j : ℕ) (hj : j < st'.post.length), i < j ∧ st'.post[j]'hj = st'.par u) ∧
        HasNoBetweenIn inst (virtualVerts inst P) st'.stk ∧
        st'.post.length + st'.stk.length = st.post.length + st.stk.length ∧
        st'.pops ≤ st'.post.length := by
  set w := lca₂ inst.hT inst.s lastP v
  intro st
  induction hlen : st.stk.length using Nat.strong_induction_on generalizing st with
  | ind k ih =>
    intro hstk hchain hhead_anc hnd hdisj hcov hdone hpar hlater hnob hpops
    rcases st with ⟨stk, post, par, pops⟩
    dsimp only at hlen hstk hchain hhead_anc hnd hdisj hcov hdone hpar hlater hnob hpops ⊢
    cases stk with
    | nil => exact (hstk rfl).elim
    | cons u rest =>
      cases rest with
      | nil =>
        have hpop0 : vtStackPop inst w ⟨[u], post, par, pops⟩ = ⟨[u], post, par, pops⟩ := by
          simp [vtStackPop]
        rw [hpop0]
        refine ⟨by simp, hchain, hhead_anc, fun _ htail p hp ↦ ?_, fun h ↦ h, hnd, hdisj,
          hcov, hdone, hpar, hlater, hnob, by simp [hlen], hpops⟩
        simp only [List.cons.injEq] at htail
        rw [← htail.2] at hp
        simp at hp
      | cons p tail =>
        by_cases hdep : inst.T.vertexLength inst.s w ≤ inst.T.vertexLength inst.s p
        · have hpop_eq : vtStackPop inst w ⟨u :: p :: tail, post, par, pops⟩ =
              vtStackPop inst w ⟨p :: tail, post ++ [u], Function.update par u p, pops + 1⟩ := by
            rw [vtStackPop]; simp only [hdep, ↓reduceIte]
          rw [hpop_eq]
          have hpu : inst.hT.IsAncestor inst.s p u := hchain.1
          have hpne : p ≠ u := hchain.2.1
          have hu_not_post : u ∉ post := fun h ↦ hdisj u h (by simp)
          have hu_not_pt : u ∉ p :: tail :=
            (List.nodup_cons.mp (isStrictAncChain_nodup inst hchain)).1
          have huV : u ∈ virtualVerts inst P := by rw [← hcov]; simp
          have hpV : p ∈ virtualVerts inst P := by rw [← hcov]; simp
          have hp_anc_last : inst.hT.IsAncestor inst.s p lastP :=
            inst.hT.isAncestor_trans hpu hhead_anc
          have hu_not_v : ¬ inst.hT.IsAncestor inst.s u v := by
            intro huv
            have huw : inst.hT.IsAncestor inst.s u w :=
              (isAncestor_lca₂_iff inst.hT inst.s u lastP v).mpr ⟨hhead_anc, huv⟩
            have hlt_pu := inst.hT.vertexLength_lt_of_isAncestor_ne hpu hpne
            have hle_uw := inst.hT.vertexLength_le_of_isAncestor huw
            omega
          have hu_done : inst.lastIdx u < inst.firstIdx v :=
            lastIdx_lt_of_not_isAncestor inst hhead_anc hlt hu_not_v
          have hpar_u : IsVtParent inst P u p := ⟨huV, hpV, hpu, hpne, hnob.1⟩
          have hrec := ih (p :: tail).length (by simp [← hlen])
            ⟨p :: tail, post ++ [u], Function.update par u p, pops + 1⟩ rfl
            (by simp) hchain.2.2 hp_anc_last
            (List.nodup_append.mpr ⟨hnd, List.nodup_singleton u, fun x hx y hy heq ↦ by
              simp only [List.mem_singleton] at hy; subst hy; subst heq; exact hu_not_post hx⟩)
            (fun x hx hmem ↦ by
              rcases List.mem_append.mp hx with hxp | hxu
              · exact hdisj x hxp (List.mem_cons_of_mem u hmem)
              · simp only [List.mem_singleton] at hxu; subst hxu; exact hu_not_pt hmem)
            (by
              rw [← hcov]
              ext x; simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
                Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false]
              tauto)
            (fun x hx ↦ by
              rcases List.mem_append.mp hx with hxp | hxu
              · exact hdone x hxp
              · simp only [List.mem_singleton] at hxu; subst hxu; exact hu_done)
            (fun x hx ↦ by
              dsimp only
              rcases List.mem_append.mp hx with hxp | hxu
              · rw [Function.update_of_ne (fun h ↦ by subst h; exact hu_not_post hxp)]
                exact hpar x hxp
              · simp only [List.mem_singleton] at hxu; subst hxu
                rw [Function.update_self]; exact hpar_u)
            (fun i hi ↦ by
              by_cases hilt : i < post.length
              · have hget : (post ++ [u])[i]'hi = post[i]'hilt := List.getElem_append_left hilt
                have hne_u : post[i]'hilt ≠ u := fun h ↦ hu_not_post (h ▸ List.getElem_mem hilt)
                dsimp only; rw [hget, Function.update_of_ne hne_u]
                rcases hlater i hilt with hmem_stk | ⟨j, hj, hij, hjeq⟩
                · rcases List.mem_cons.mp hmem_stk with heq | hmem_pt
                  · right
                    exact ⟨post.length, by simp, hilt, by simp [heq]⟩
                  · exact Or.inl hmem_pt
                · right
                  exact ⟨j, by simp; omega, hij, by rw [List.getElem_append_left hj]; exact hjeq⟩
              · have hi_eq : i = post.length := by simp at hi; omega
                have hget : (post ++ [u])[i]'hi = u := by simp [hi_eq]
                dsimp only; rw [hget, Function.update_self]
                exact Or.inl (by simp))
            hnob.2 (by simp; omega)
          obtain ⟨hstk', hch', hha', htail', hge', hnd', hdj', hcv', hdn', hpr', hlt', hnb',
            hsz', hpp'⟩ := hrec
          refine ⟨hstk', hch', hha', htail', fun _ ↦ hge' hdep, hnd', hdj', hcv', hdn', hpr',
            hlt', hnb', ?_, hpp'⟩
          simp only [List.length_append, List.length_cons, List.length_nil] at hsz' hlen ⊢
          omega
        · have hpop_eq : vtStackPop inst w ⟨u :: p :: tail, post, par, pops⟩ =
              ⟨u :: p :: tail, post, par, pops⟩ := by
            rw [vtStackPop]; simp only [hdep, ↓reduceIte]
          rw [hpop_eq]
          refine ⟨by simp, hchain, hhead_anc, fun t htail q hq ↦ ?_, fun h ↦ h, hnd, hdisj,
            hcov, hdone, hpar, hlater, hnob, by simp [hlen], hpops⟩
          simp only [List.cons.injEq] at htail
          rw [← htail.2] at hq
          rcases List.mem_cons.mp hq with rfl | hqt
          · omega
          · have hqp := isStrictAncChain_mem_isAncestor inst hchain.2.2 q hqt
            have hlt_qp := inst.hT.vertexLength_lt_of_isAncestor_ne hqp.1 hqp.2
            omega

private lemma isVtParent_insert_of_lastIdx_lt (inst : TreeInstance) {P : Finset (Fin inst.n)}
    {lastP v u p : Fin inst.n} (hlast : lastP ∈ P)
    (hmax : ∀ x ∈ P, inst.firstIdx x ≤ inst.firstIdx lastP)
    (hlt : inst.firstIdx lastP < inst.firstIdx v)
    (hdone : inst.lastIdx u < inst.firstIdx v)
    (hnot_w : lca₂ inst.hT inst.s lastP v ≠ u →
      ¬ (inst.hT.IsAncestor inst.s p (lca₂ inst.hT inst.s lastP v) ∧
         inst.hT.IsAncestor inst.s (lca₂ inst.hT inst.s lastP v) u ∧
         lca₂ inst.hT inst.s lastP v ≠ p))
    (hp : IsVtParent inst P u p) :
    IsVtParent inst (insert v P) u p := by
  set w := lca₂ inst.hT inst.s lastP v
  have hV_eq := virtualVerts_insert_sorted inst hlast hmax hlt
  refine ⟨by rw [hV_eq]; simp [hp.1], by rw [hV_eq]; simp [hp.2.1], hp.2.2.1, hp.2.2.2.1,
    fun x hxV hpx hxu ↦ ?_⟩
  rw [hV_eq] at hxV
  simp only [Finset.mem_insert] at hxV
  rcases hxV with rfl | rfl | hxP
  · exfalso
    have := (inst.isAncestor_iff_firstIdx_between).mp hxu
    have := inst.firstIdx_le_lastIdx u
    omega
  · by_cases hwu : w = u
    · exact Or.inr hwu
    · by_cases hwp : w = p
      · exact Or.inl hwp
      · exact (hnot_w hwu ⟨hpx, hxu, hwp⟩).elim
  · exact hp.2.2.2.2 x hxP hpx hxu

private lemma getLast_stk_eq_lca (inst : TreeInstance) {P : Finset (Fin inst.n)} (hP : P.Nonempty)
    {st : VtStackState inst} (hstk : st.stk ≠ []) (hch : IsStrictAncChain inst st.stk)
    (hcv : st.post.toFinset ∪ st.stk.toFinset = virtualVerts inst P)
    (hpr : ∀ x ∈ st.post, IsVtParent inst P x (st.par x)) :
    st.stk.getLast hstk = lca inst.hT inst.s P hP := by
  set rP := lca inst.hT inst.s P hP
  have hrP_V : rP ∈ virtualVerts inst P := lca_mem_virtualVerts inst hP
  have hrP_stk : rP ∈ st.stk := by
    have hmem : rP ∈ st.post.toFinset ∪ st.stk.toFinset := hcv.symm ▸ hrP_V
    rcases Finset.mem_union.mp hmem with h1 | h2
    · have hpr_r := hpr rP (List.mem_toFinset.mp h1)
      exact (hpr_r.2.2.2.1 (inst.hT.isAncestor_antisymm hpr_r.2.2.1
        (isAncestor_lca_of_mem_virtualVerts inst hP hpr_r.2.1))).elim
    · exact List.mem_toFinset.mp h2
  have hgl_V : st.stk.getLast hstk ∈ virtualVerts inst P := by
    rw [← hcv]; exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getLast_mem hstk))
  exact inst.hT.isAncestor_antisymm
    (getLast_isAncestor_mem_chain inst st.stk hstk hch rP hrP_stk)
    (isAncestor_lca_of_mem_virtualVerts inst hP hgl_V)

private lemma vtStackStep_inv (inst : TreeInstance) {P : Finset (Fin inst.n)} {lastP v : Fin inst.n}
    (hlast : lastP ∈ P) (hmax : ∀ x ∈ P, inst.firstIdx x ≤ inst.firstIdx lastP)
    (hlt : inst.firstIdx lastP < inst.firstIdx v) {st : VtStackState inst}
    (hinv : VtInv inst P lastP st) :
    VtInv inst (insert v P) v (vtStackStep inst st v) := by
  set w := lca₂ inst.hT inst.s lastP v
  have hPne : P.Nonempty := ⟨lastP, hlast⟩
  have hv_not_P : v ∉ P := fun hvP ↦ by have := hmax v hvP; omega
  have hw_anc_last : inst.hT.IsAncestor inst.s w lastP :=
    lca₂_isAncestor_left inst.hT inst.s lastP v
  have hw_anc_v : inst.hT.IsAncestor inst.s w v := lca₂_isAncestor_right inst.hT inst.s lastP v
  have hw_ne_v : w ≠ v := by
    intro h
    rw [h] at hw_anc_last
    have := (inst.isAncestor_iff_firstIdx_between).mp hw_anc_last
    omega
  have hV_eq := virtualVerts_insert_sorted inst hlast hmax hlt
  have hv_not_VP : v ∉ virtualVerts inst P := by
    intro hvV
    obtain ⟨hhas, -⟩ := (mem_virtualVerts_iff inst).mp hvV
    obtain ⟨m, hmP, hvm⟩ := (dpHasM_iff_exists_mem inst.hT inst.s P v).mp hhas
    have := (inst.isAncestor_iff_firstIdx_between).mp hvm
    have := hmax m hmP
    omega
  have hst_stk : ∃ tail₀, st.stk = lastP :: tail₀ := by
    cases h : st.stk with
    | nil => exact (hinv.stk_ne h).elim
    | cons a t =>
      have ha : a = lastP := by simpa [h] using hinv.stk_head
      exact ⟨t, by rw [ha]⟩
  obtain ⟨tail₀, hstk₀⟩ := hst_stk
  have hpop := vtStackPop_spec inst hlt st hinv.stk_ne hinv.chain
    (by rw [hinv.stk_head]; exact inst.hT.isAncestor_refl inst.s lastP)
    hinv.post_nodup hinv.disj hinv.cover
    (fun x hx ↦ (hinv.post_done x hx).trans hlt)
    hinv.post_par hinv.post_par_later hinv.no_between hinv.pops_le
  dsimp only at hpop
  set st₁ := vtStackPop inst (lca₂ inst.hT inst.s lastP v) st
  obtain ⟨hstk₁, hch₁, hha₁, htail₁, hge₁, hnd₁, hdj₁, hcv₁, hdn₁, hpr₁, hlt₁, hnb₁,
    hsz₁, hpp₁⟩ := hpop
  have hge_top' :
      inst.T.vertexLength inst.s w ≤ inst.T.vertexLength inst.s (st₁.stk.head hstk₁) :=
    hge₁ (by rw [hinv.stk_head]; exact inst.hT.vertexLength_le_of_isAncestor hw_anc_last)
  cases hstk₁_eq : st₁.stk with
  | nil => exact (hstk₁ hstk₁_eq).elim
  | cons top' tail =>
    have hhead₁ : st₁.stk.head hstk₁ = top' := by simp [hstk₁_eq]
    have hha₁' : inst.hT.IsAncestor inst.s top' lastP := hhead₁ ▸ hha₁
    have hge_top'' : inst.T.vertexLength inst.s w ≤ inst.T.vertexLength inst.s top' :=
      hhead₁ ▸ hge_top'
    have hch₁' : IsStrictAncChain inst (top' :: tail) := hstk₁_eq ▸ hch₁
    have hnb₁' : HasNoBetweenIn inst (virtualVerts inst P) (top' :: tail) := hstk₁_eq ▸ hnb₁
    have hgl₁ : (top' :: tail).getLast (by simp) = lca inst.hT inst.s P hPne := by
      have hgl_eq : (top' :: tail).getLast (by simp) = st₁.stk.getLast hstk₁ := by
        simp [hstk₁_eq]
      rw [hgl_eq]
      exact getLast_stk_eq_lca inst hPne hstk₁ hch₁ hcv₁ hpr₁
    have hw_anc_top' : inst.hT.IsAncestor inst.s w top' := by
      rcases isAncestor_total inst hw_anc_last hha₁' with h | h
      · exact h
      · have hle := inst.hT.vertexLength_le_of_isAncestor h
        have hEq : top' = w := by
          by_contra hne
          have := inst.hT.vertexLength_lt_of_isAncestor_ne h hne
          omega
        rw [hEq]; exact inst.hT.isAncestor_refl inst.s w
    have htail_lt_w : ∀ p ∈ tail, inst.T.vertexLength inst.s p < inst.T.vertexLength inst.s w :=
      htail₁ tail (by rw [hhead₁]; exact hstk₁_eq)
    have htail_anc_w : ∀ p ∈ tail, inst.hT.IsAncestor inst.s p w ∧ p ≠ w := by
      intro p hp
      have hp_anc_top' := isStrictAncChain_mem_isAncestor inst hch₁' p hp
      have hp_anc_last : inst.hT.IsAncestor inst.s p lastP :=
        inst.hT.isAncestor_trans hp_anc_top'.1 hha₁'
      have hp_lt_w := htail_lt_w p hp
      rcases isAncestor_total inst hp_anc_last hw_anc_last with h | h
      · exact ⟨h, fun hEq ↦ by subst hEq; omega⟩
      · have := inst.hT.vertexLength_le_of_isAncestor h; omega
    have hnot_w_between : ∀ u ∈ st₁.post,
        w ≠ u → ¬ (inst.hT.IsAncestor inst.s (st₁.par u) w ∧ inst.hT.IsAncestor inst.s w u ∧
          w ≠ st₁.par u) := by
      intro u hu hwu ⟨hpu_w, hwu_anc, hwp_ne⟩
      have hp := hpr₁ u hu
      by_cases hwP : w ∈ virtualVerts inst P
      · rcases hp.2.2.2.2 w hwP hpu_w hwu_anc with h | h
        · exact hwp_ne h
        · exact hwu h
      · set q := lca₂ inst.hT inst.s u lastP
        have hqV : q ∈ virtualVerts inst P :=
          virtualVerts_closed_lca₂ inst hp.1 (subset_virtualVerts inst P hlast)
        have hwq : inst.hT.IsAncestor inst.s w q :=
          (isAncestor_lca₂_iff inst.hT inst.s w u lastP).mpr ⟨hwu_anc, hw_anc_last⟩
        have hpq : inst.hT.IsAncestor inst.s (st₁.par u) q := inst.hT.isAncestor_trans hpu_w hwq
        have hqu : inst.hT.IsAncestor inst.s q u := lca₂_isAncestor_left inst.hT inst.s u lastP
        rcases hp.2.2.2.2 q hqV hpq hqu with hqp | hqu_eq
        · exact hwp_ne (inst.hT.isAncestor_antisymm (hqp ▸ hwq) hpu_w)
        · have hu_last : inst.hT.IsAncestor inst.s u lastP :=
            hqu_eq ▸ lca₂_isAncestor_right inst.hT inst.s u lastP
          rcases isAncestor_total inst hha₁' hu_last with htu | hut
          · have htopV : top' ∈ virtualVerts inst P := by rw [← hcv₁, hstk₁_eq]; simp
            have hpt : inst.hT.IsAncestor inst.s (st₁.par u) top' :=
              inst.hT.isAncestor_trans hpu_w hw_anc_top'
            have htop_ne_u : top' ≠ u := fun h ↦
              hdj₁ u hu (hstk₁_eq ▸ (h ▸ List.mem_cons_self))
            have htop_ne_p : top' ≠ st₁.par u := by
              intro h
              have htw' : w = top' :=
                inst.hT.isAncestor_antisymm hw_anc_top' (h ▸ hpu_w)
              exact hwp_ne (htw'.trans h)
            rcases hp.2.2.2.2 top' htopV hpt htu with h | h
            · exact htop_ne_p h
            · exact htop_ne_u h
          · exact not_mem_chain_of_between_head_last inst hp.1 (top' :: tail) (by simp)
              hch₁' hnb₁' (hstk₁_eq ▸ hdj₁ u hu) hut
              (hgl₁ ▸ isAncestor_lca_of_mem_virtualVerts inst hPne hp.1)
    have hno_bw_vw : ∀ x ∈ virtualVerts inst (insert v P),
        inst.hT.IsAncestor inst.s w x → inst.hT.IsAncestor inst.s x v → x = w ∨ x = v := by
      intro x hxV hwx hxv
      rw [hV_eq] at hxV; simp only [Finset.mem_insert] at hxV
      rcases hxV with rfl | rfl | hxP
      · exact Or.inr rfl
      · exact Or.inl rfl
      · obtain ⟨hx_has, -⟩ := (mem_virtualVerts_iff inst).mp hxP
        obtain ⟨m, hmP, hxm⟩ := (dpHasM_iff_exists_mem inst.hT inst.s P x).mp hx_has
        have hx_last := isAncestor_of_firstIdx_between inst hxm hxv (hmax m hmP) (le_of_lt hlt)
        have hxw := (isAncestor_lca₂_iff inst.hT inst.s x lastP v).mpr ⟨hx_last, hxv⟩
        exact Or.inl (inst.hT.isAncestor_antisymm hwx hxw).symm
    have hno_bw_tail : HasNoBetweenIn inst (virtualVerts inst (insert v P)) (w :: tail) := by
      cases tail with
      | nil => trivial
      | cons p tail' =>
        have hlift : ∀ L : List (Fin inst.n),
            (∀ a ∈ L, inst.hT.IsAncestor inst.s a w ∧ a ≠ w) →
            HasNoBetweenIn inst (virtualVerts inst P) L →
            HasNoBetweenIn inst (virtualVerts inst (insert v P)) L := by
          intro L
          induction L with
          | nil => intro _ _; trivial
          | cons a t ihL =>
            cases t with
            | nil => intro _ _; trivial
            | cons b t' =>
              intro hanc hnbL
              refine ⟨fun x hxV hbx hxa ↦ ?_,
                ihL (fun c hc ↦ hanc c (List.mem_cons_of_mem a hc)) hnbL.2⟩
              rw [hV_eq] at hxV; simp only [Finset.mem_insert] at hxV
              rcases hxV with rfl | rfl | hxP
              · exfalso
                exact (hanc a (by simp)).2 (inst.hT.isAncestor_antisymm (hanc a (by simp)).1
                  (inst.hT.isAncestor_trans hw_anc_v hxa))
              · exfalso
                exact (hanc a (by simp)).2 (inst.hT.isAncestor_antisymm (hanc a (by simp)).1 hxa)
              · exact hnbL.1 x hxP hbx hxa
        refine ⟨fun x hxV hpx hxw ↦ ?_, hlift (p :: tail') htail_anc_w hnb₁'.2⟩
        rw [hV_eq] at hxV; simp only [Finset.mem_insert] at hxV
        rcases hxV with rfl | rfl | hxP
        · exact (hw_ne_v (inst.hT.isAncestor_antisymm hw_anc_v hxw)).elim
        · exact Or.inr rfl
        · have hxt : inst.hT.IsAncestor inst.s x top' := inst.hT.isAncestor_trans hxw hw_anc_top'
          rcases hnb₁'.1 x hxP hpx hxt with rfl | hxt_eq
          · exact Or.inl rfl
          · exact Or.inr (hxt_eq.trans (inst.hT.isAncestor_antisymm (hxt_eq ▸ hxw) hw_anc_top'))
    have hstep_eq : vtStackStep inst st v =
        if top' = w then ⟨v :: top' :: tail, st₁.post, st₁.par, st₁.pops⟩
        else ⟨v :: w :: tail, st₁.post ++ [top'], Function.update st₁.par top' w, st₁.pops⟩ := by
      unfold vtStackStep
      rw [hstk₀]
      dsimp only
      change (match st₁.stk with
        | [] => (⟨[v], st₁.post, st₁.par, st₁.pops⟩ : VtStackState inst)
        | top' :: tail =>
          if top' = w then ⟨v :: top' :: tail, st₁.post, st₁.par, st₁.pops⟩
          else ⟨v :: w :: tail, st₁.post ++ [top'], Function.update st₁.par top' w, st₁.pops⟩) = _
      rw [hstk₁_eq]
    rw [hstep_eq]
    by_cases htw : top' = w
    · simp only [htw, ↓reduceIte]
      have hch_new : IsStrictAncChain inst (v :: w :: tail) :=
        ⟨hw_anc_v, hw_ne_v, htw ▸ hch₁'⟩
      refine
        { stk_ne := by simp
          stk_head := rfl
          chain := hch_new
          post_nodup := hnd₁
          disj := fun x hx hmem ↦ by
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · exact hv_not_VP (hcv₁ ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr hx))
            · exact hdj₁ x hx (by rw [hstk₁_eq, htw]; exact hmem')
          cover := by
            rw [hV_eq, ← hcv₁, hstk₁_eq, htw]
            ext x
            simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
            tauto
          post_done := hdn₁
          post_par := fun x hx ↦ isVtParent_insert_of_lastIdx_lt inst hlast hmax hlt
            (hdn₁ x hx) (hnot_w_between x hx) (hpr₁ x hx)
          post_par_later := fun i hi ↦ by
            rcases hlt₁ i hi with hmem | hlat
            · exact Or.inl (List.mem_cons_of_mem v (by rw [hstk₁_eq, htw] at hmem; exact hmem))
            · exact Or.inr hlat
          no_between := ⟨hno_bw_vw, hno_bw_tail⟩
          size_le := by
            change st₁.post.length + (v :: w :: tail).length ≤ 2 * (insert v P).card - 1
            have hP_pos : 1 ≤ P.card := Finset.card_pos.mpr hPne
            have hcard : (insert v P).card = P.card + 1 := Finset.card_insert_of_notMem hv_not_P
            rw [hcard]
            have hsz := hinv.size_le
            rw [hstk₁_eq] at hsz₁
            simp only [List.length_cons] at hsz₁ ⊢
            omega
          pops_le := hpp₁ }
    · simp only [htw, ↓reduceIte]
      have htop_not_post : top' ∉ st₁.post := fun h ↦
        hdj₁ top' h (hstk₁_eq ▸ List.mem_cons_self)
      have htop_not_tail : top' ∉ tail := (List.nodup_cons.mp (isStrictAncChain_nodup inst hch₁')).1
      have hw_not_post : w ∉ st₁.post := by
        intro hw_post
        have := hdn₁ w hw_post
        have := (inst.isAncestor_iff_firstIdx_between).mp hw_anc_v
        omega
      have htop_not_v : ¬ inst.hT.IsAncestor inst.s top' v := by
        intro htv
        have htw_anc : inst.hT.IsAncestor inst.s top' w :=
          (isAncestor_lca₂_iff inst.hT inst.s top' lastP v).mpr ⟨hha₁', htv⟩
        exact htw (inst.hT.isAncestor_antisymm htw_anc hw_anc_top')
      have htop_done : inst.lastIdx top' < inst.firstIdx v :=
        lastIdx_lt_of_not_isAncestor inst hha₁' hlt htop_not_v
      have htop_V_P : top' ∈ virtualVerts inst P := by rw [← hcv₁, hstk₁_eq]; simp
      have hpar_top' : IsVtParent inst (insert v P) top' w := by
        refine ⟨by rw [hV_eq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem htop_V_P),
          by rw [hV_eq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
          hw_anc_top', Ne.symm htw, fun x hxV hwx hxt ↦ ?_⟩
        rw [hV_eq] at hxV; simp only [Finset.mem_insert] at hxV
        rcases hxV with hxv | hxw | hxP
        · exfalso
          rw [hxv] at hxt
          have hvl : inst.hT.IsAncestor inst.s v lastP := inst.hT.isAncestor_trans hxt hha₁'
          have := (inst.isAncestor_iff_firstIdx_between).mp hvl
          omega
        · exact Or.inl hxw
        · by_cases hxt_eq : x = top'
          · exact Or.inr hxt_eq
          · exfalso
            have hx_not_tail : x ∉ tail := fun hxt' ↦ by
              have hlt_x := htail_lt_w x hxt'
              have hle_wx := inst.hT.vertexLength_le_of_isAncestor hwx
              omega
            have hx_not_stk : x ∉ top' :: tail := by simp [List.mem_cons, hxt_eq, hx_not_tail]
            exact not_mem_chain_of_between_head_last inst hxP (top' :: tail) (by simp)
              hch₁' hnb₁' hx_not_stk hxt (hgl₁ ▸ isAncestor_lca_of_mem_virtualVerts inst hPne hxP)
      have hch_new : IsStrictAncChain inst (v :: w :: tail) := by
        refine ⟨hw_anc_v, hw_ne_v, ?_⟩
        cases tail with
        | nil => trivial
        | cons p t' =>
          have hpw := htail_anc_w p (by simp)
          exact ⟨hpw.1, hpw.2, hch₁'.2.2⟩
      refine
        { stk_ne := by simp
          stk_head := rfl
          chain := hch_new
          post_nodup := List.nodup_append.mpr ⟨hnd₁, List.nodup_singleton top', fun x hx y hy h ↦ by
            simp only [List.mem_singleton] at hy; subst hy; subst h; exact htop_not_post hx⟩
          disj := fun x hx hmem ↦ by
            rcases List.mem_append.mp hx with hxp | hxt
            · rcases List.mem_cons.mp hmem with rfl | hmem'
              · exact hv_not_VP (hcv₁ ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr hxp))
              · rcases List.mem_cons.mp hmem' with rfl | hmem''
                · exact hw_not_post hxp
                · exact hdj₁ x hxp (by rw [hstk₁_eq]; exact List.mem_cons_of_mem top' hmem'')
            · simp only [List.mem_singleton] at hxt; subst hxt
              rcases List.mem_cons.mp hmem with htv | hmem'
              · exact hv_not_VP (htv ▸ htop_V_P)
              · rcases List.mem_cons.mp hmem' with htw' | hmem''
                · exact htw htw'
                · exact htop_not_tail hmem''
          cover := by
            rw [hV_eq, ← hcv₁, hstk₁_eq]
            ext x
            simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
              Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false]
            tauto
          post_done := fun x hx ↦ by
            rcases List.mem_append.mp hx with hxp | hxt
            · exact hdn₁ x hxp
            · simp only [List.mem_singleton] at hxt; subst hxt; exact htop_done
          post_par := fun x hx ↦ by
            dsimp only
            rcases List.mem_append.mp hx with hxp | hxt
            · have hne : x ≠ top' := fun h ↦ htop_not_post (h ▸ hxp)
              rw [Function.update_of_ne hne]
              exact isVtParent_insert_of_lastIdx_lt inst hlast hmax hlt
                (hdn₁ x hxp) (hnot_w_between x hxp) (hpr₁ x hxp)
            · simp only [List.mem_singleton] at hxt; subst hxt
              rw [Function.update_self]; exact hpar_top'
          post_par_later := fun i hi ↦ by
            change Function.update st₁.par top' w ((st₁.post ++ [top'])[i]'hi) ∈ v :: w :: tail ∨
              ∃ (j : ℕ) (hj : j < (st₁.post ++ [top']).length), i < j ∧
                (st₁.post ++ [top'])[j]'hj =
                  Function.update st₁.par top' w ((st₁.post ++ [top'])[i]'hi)
            by_cases hilt : i < st₁.post.length
            · have hget : (st₁.post ++ [top'])[i]'hi = st₁.post[i]'hilt :=
                List.getElem_append_left hilt
              have hne : st₁.post[i]'hilt ≠ top' :=
                fun h ↦ htop_not_post (h ▸ List.getElem_mem hilt)
              rw [hget, Function.update_of_ne hne]
              rcases hlt₁ i hilt with hmem | ⟨j, hj, hij, hjeq⟩
              · rw [hstk₁_eq] at hmem
                rcases List.mem_cons.mp hmem with heq | hmem_tail
                · right; refine ⟨st₁.post.length, by simp, hilt, ?_⟩
                  rw [List.getElem_append_right le_rfl]
                  simp only [Nat.sub_self, List.getElem_singleton]; exact heq.symm
                · exact Or.inl (List.mem_cons_of_mem v (List.mem_cons_of_mem w hmem_tail))
              · exact Or.inr ⟨j, by simp only [List.length_append, List.length_cons,
                  List.length_nil]; omega, hij, by rw [List.getElem_append_left hj]; exact hjeq⟩
            · have hi_eq : i = st₁.post.length := by
                simp only [List.length_append, List.length_cons, List.length_nil] at hi; omega
              have hget : (st₁.post ++ [top'])[i]'hi = top' := by
                rw [List.getElem_append_right (by omega)]; simp [hi_eq]
              rw [hget, Function.update_self]; exact Or.inl (by simp)
          no_between := ⟨hno_bw_vw, hno_bw_tail⟩
          size_le := by
            change (st₁.post ++ [top']).length + (v :: w :: tail).length ≤ 2 * (insert v P).card - 1
            have hP_pos : 1 ≤ P.card := Finset.card_pos.mpr hPne
            rw [Finset.card_insert_of_notMem hv_not_P]
            have hsz := hinv.size_le; rw [hstk₁_eq] at hsz₁
            simp only [List.length_append, List.length_cons, List.length_nil] at hsz₁ ⊢; omega
          pops_le := by
            change st₁.pops ≤ (st₁.post ++ [top']).length
            simp only [List.length_append, List.length_cons, List.length_nil]; omega }

private def VtFlushPost (inst : TreeInstance) (M : Finset (Fin inst.n)) (hM : M.Nonempty)
    (totLen pops : ℕ) (st' : VtStackState inst) : Prop :=
  st'.stk = [] ∧ st'.post.Nodup ∧ st'.post.toFinset = virtualVerts inst M ∧
  st'.post.length = totLen ∧ st'.pops = pops ∧
  ∃ (hne : st'.post ≠ []),
    st'.post.getLast hne = lca inst.hT inst.s M hM ∧
    ∀ (i : ℕ) (hi : i + 1 < st'.post.length),
      let u := st'.post[i]'(by omega)
      IsVtParent inst M u (st'.par u) ∧
      ∃ (j : ℕ) (hj : j < st'.post.length), i < j ∧ st'.post[j]'hj = st'.par u

private lemma vtStackFlush_spec (inst : TreeInstance) {M : Finset (Fin inst.n)} (hM : M.Nonempty) :
    ∀ (st : VtStackState inst),
      (hstk : st.stk ≠ []) →
      IsStrictAncChain inst st.stk →
      st.post.Nodup →
      (∀ x ∈ st.post, x ∉ st.stk) →
      st.post.toFinset ∪ st.stk.toFinset = virtualVerts inst M →
      (∀ x ∈ st.post, IsVtParent inst M x (st.par x)) →
      (∀ (i : ℕ) (hi : i < st.post.length),
        let u := st.post[i]'hi
        st.par u ∈ st.stk ∨
          ∃ (j : ℕ) (hj : j < st.post.length), i < j ∧ st.post[j]'hj = st.par u) →
      HasNoBetweenIn inst (virtualVerts inst M) st.stk →
      st.pops ≤ st.post.length →
      VtFlushPost inst M hM (st.post.length + st.stk.length) st.pops (vtStackFlush inst st) := by
  intro st
  induction hlen : st.stk.length using Nat.strong_induction_on generalizing st with
  | ind k ih =>
    intro hstk hch hnd hdj hcv hpr hlt hnb hpp
    rcases st with ⟨stk, post, par, pops⟩; dsimp only at hlen hstk hch hnd hdj hcv hpr hlt hnb hpp ⊢
    cases stk with
    | nil => exact (hstk rfl).elim
    | cons u rest =>
      cases rest with
      | nil =>
        have hu_not_post : u ∉ post := fun h ↦ hdj u h (by simp)
        have hpost_eq : (vtStackFlush inst ⟨[u], post, par, pops⟩).post = post ++ [u] := by
          simp [vtStackFlush]
        have hu_eq_lca : u = lca inst.hT inst.s M hM := by
          simpa using getLast_stk_eq_lca inst hM (st := ⟨[u], post, par, pops⟩) (by simp)
            hch hcv hpr
        refine ⟨by simp [vtStackFlush], ?_, ?_, by rw [hpost_eq]; simp [hlen],
          by simp [vtStackFlush], ?_⟩
        · rw [hpost_eq]
          exact List.nodup_append.mpr ⟨hnd, List.nodup_singleton u, fun x hx y hy h ↦ by
            simp only [List.mem_singleton] at hy; subst hy; subst h; exact hu_not_post hx⟩
        · rw [hpost_eq, ← hcv]; ext x
          simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
            Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false]
        · refine ⟨by rw [hpost_eq]; simp,
            by simp only [vtStackFlush, List.getLast_append_singleton, hu_eq_lca], fun i hi ↦ ?_⟩
          have hilt : i < post.length := by
            rw [hpost_eq, List.length_append] at hi; simp at hi; omega
          have hget : (vtStackFlush inst ⟨[u], post, par, pops⟩).post[i]'(by omega) =
              post[i]'hilt := by simp only [vtStackFlush]; exact List.getElem_append_left hilt
          have hpar_eq : (vtStackFlush inst ⟨[u], post, par, pops⟩).par = par := by
            simp [vtStackFlush]
          rw [hget, hpar_eq]; refine ⟨hpr _ (List.getElem_mem hilt), ?_⟩
          rcases hlt i hilt with hmem | ⟨j, hj, hij, hjeq⟩
          · simp only [List.mem_singleton] at hmem
            refine ⟨post.length, by rw [hpost_eq]; simp, hilt, ?_⟩
            simp only [vtStackFlush]; rw [List.getElem_append_right le_rfl]; simp [hmem]
          · exact ⟨j, by rw [hpost_eq]; simp; omega, hij,
              by simp only [vtStackFlush]; rw [List.getElem_append_left hj]; exact hjeq⟩
      | cons p tail =>
        have hfl_eq := vtStackFlush_cons_cons inst u p tail post par pops
        have hu_not_post : u ∉ post := fun h ↦ hdj u h (by simp)
        have hu_not_pt : u ∉ p :: tail := (List.nodup_cons.mp (isStrictAncChain_nodup inst hch)).1
        have huV : u ∈ virtualVerts inst M := by rw [← hcv]; simp
        have hpV : p ∈ virtualVerts inst M := by rw [← hcv]; simp
        have hpar_u : IsVtParent inst M u p := ⟨huV, hpV, hch.1, hch.2.1, hnb.1⟩
        have hrec := ih (p :: tail).length (by simp [← hlen])
          ⟨p :: tail, post ++ [u], Function.update par u p, pops⟩ rfl (by simp) hch.2.2
          (List.nodup_append.mpr ⟨hnd, List.nodup_singleton u, fun x hx y hy h ↦ by
            simp only [List.mem_singleton] at hy; subst hy; subst h; exact hu_not_post hx⟩)
          (fun x hx hmem ↦ (List.mem_append.mp hx).elim
            (fun hxp ↦ hdj x hxp (List.mem_cons_of_mem u hmem))
            (fun hxu ↦ by simp only [List.mem_singleton] at hxu; subst hxu; exact hu_not_pt hmem))
          (by
            rw [← hcv]; ext x
            simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
              Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false]; tauto)
          (fun x hx ↦ by
            dsimp only; rcases List.mem_append.mp hx with hxp | hxu
            · rw [Function.update_of_ne (fun h ↦ by subst h; exact hu_not_post hxp)]
              exact hpr x hxp
            · simp only [List.mem_singleton] at hxu; subst hxu
              rw [Function.update_self]; exact hpar_u)
          (fun i hi ↦ by
            by_cases hilt : i < post.length
            · have hget : (post ++ [u])[i]'hi = post[i]'hilt := List.getElem_append_left hilt
              have hne : post[i]'hilt ≠ u := fun h ↦ hu_not_post (h ▸ List.getElem_mem hilt)
              dsimp only; rw [hget, Function.update_of_ne hne]
              rcases hlt i hilt with hmem | ⟨j, hj, hij, hjeq⟩
              · rcases List.mem_cons.mp hmem with heq | hmem'
                · right; refine ⟨post.length, by simp, hilt, ?_⟩
                  rw [List.getElem_append_right le_rfl]; simp [heq]
                · exact Or.inl hmem'
              · exact Or.inr ⟨j, by simp only [List.length_append, List.length_cons,
                  List.length_nil]; omega, hij, by rw [List.getElem_append_left hj]; exact hjeq⟩
            · have hi_eq : i = post.length := by
                simp only [List.length_append, List.length_cons, List.length_nil] at hi; omega
              have hget : (post ++ [u])[i]'hi = u := by
                rw [List.getElem_append_right (by omega)]; simp [hi_eq]
              dsimp only; rw [hget, Function.update_self]; exact Or.inl (by simp))
          hnb.2 (by simp; omega)
        have hlen_eq : (post ++ [u]).length + (p :: tail).length = post.length + k := by
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
        rw [hfl_eq, ← hlen_eq]; exact hrec

/-- **Complete Correctness and Linear-Size/Linear-Pop Specification of `vtBuild`**:
given any nonempty list `M = v₀ :: rest` strictly sorted by `inst.firstIdx`, `vtBuild inst v₀ rest`
produces a duplicate-free post-order list `post` of length `≤ 2 * (v₀ :: rest).length - 1` whose
finset is `virtualVerts`, whose last vertex is `lca M`, whose parent map gives `IsVtParent` for
every non-root vertex with parents appearing strictly later in `post`, and whose total pop-loop
iterations satisfy `pops ≤ 2 * (v₀ :: rest).length - 1`. -/
theorem vtBuild_spec (inst : TreeInstance) (v₀ : Fin inst.n) (rest : List (Fin inst.n))
    (hsort : (v₀ :: rest).Pairwise (fun u v ↦ inst.firstIdx u < inst.firstIdx v)) :
    let M : Finset (Fin inst.n) := (v₀ :: rest).toFinset
    let hM : M.Nonempty := ⟨v₀, by simp [M]⟩
    let res := vtBuild inst v₀ rest
    res.stk = [] ∧
    res.post.Nodup ∧
    res.post.toFinset = virtualVerts inst M ∧
    res.post.length ≤ 2 * (v₀ :: rest).length - 1 ∧
    res.pops ≤ 2 * (v₀ :: rest).length - 1 ∧
    ∃ (hne : res.post ≠ []),
      res.post.getLast hne = lca inst.hT inst.s M hM ∧
      (∀ (i : ℕ) (hi : i + 1 < res.post.length),
        let u := res.post[i]'(by omega)
        IsVtParent inst M u (res.par u) ∧
        ∃ (j : ℕ) (hj : j < res.post.length), i < j ∧ res.post[j]'hj = res.par u) := by
  have hfold : ∀ (L : List (Fin inst.n)) (P : Finset (Fin inst.n)) (lastP : Fin inst.n)
      (st : VtStackState inst),
      lastP ∈ P → (∀ x ∈ P, inst.firstIdx x ≤ inst.firstIdx lastP) →
      (lastP :: L).Pairwise (fun u v ↦ inst.firstIdx u < inst.firstIdx v) →
      VtInv inst P lastP st →
      ∃ lastF, VtInv inst (P ∪ L.toFinset) lastF (L.foldl (vtStackStep inst) st) := by
    intro L; induction L with
    | nil => intro P lastP st _ _ _ hinv; exact ⟨lastP, by simpa using hinv⟩
    | cons v tl ih =>
      intro P lastP st hlast hmax hpw hinv
      obtain ⟨hv_gt, hpw_tl⟩ := List.pairwise_cons.mp hpw
      have hlt : inst.firstIdx lastP < inst.firstIdx v := hv_gt v (by simp)
      have hmax1 : ∀ x ∈ insert v P, inst.firstIdx x ≤ inst.firstIdx v := fun x hx ↦
        (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ le_rfl)
          (fun h ↦ le_of_lt ((hmax x h).trans_lt hlt))
      obtain ⟨lastF, hinvF⟩ := ih (insert v P) v (vtStackStep inst st v)
        (Finset.mem_insert_self v P) hmax1 hpw_tl (vtStackStep_inv inst hlast hmax hlt hinv)
      have hset : insert v P ∪ tl.toFinset = P ∪ (v :: tl).toFinset := by
        ext x; simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]; tauto
      rw [hset] at hinvF; exact ⟨lastF, hinvF⟩
  have hinit : VtInv inst {v₀} v₀ ⟨[v₀], [], id, 0⟩ := by
    have hV0 : virtualVerts inst {v₀} = {v₀} := by
      have hne0 : ({v₀} : Finset (Fin inst.n)).Nonempty := Finset.singleton_nonempty v₀
      have hlca0 : lca inst.hT inst.s {v₀} hne0 = v₀ := inst.hT.isAncestor_antisymm
        (lca_isAncestor inst.hT inst.s hne0 (Finset.mem_singleton_self v₀))
        ((isAncestor_lca_iff inst.hT inst.s hne0 v₀).mpr fun m hm ↦ by
          rw [Finset.mem_singleton.mp hm]; exact inst.hT.isAncestor_refl inst.s v₀)
      ext x; rw [Finset.mem_singleton]
      refine ⟨fun hx ↦ ?_,
        fun hx ↦ hx ▸ subset_virtualVerts inst {v₀} (Finset.mem_singleton_self _)⟩
      have h1 := hlca0 ▸ isAncestor_lca_of_mem_virtualVerts inst hne0 hx
      obtain ⟨m, hm, hxm⟩ :=
        (dpHasM_iff_exists_mem inst.hT inst.s {v₀} x).mp ((mem_virtualVerts_iff inst).mp hx).1
      rw [Finset.mem_singleton.mp hm] at hxm; exact inst.hT.isAncestor_antisymm hxm h1
    exact ⟨by simp, rfl, trivial, List.nodup_nil, fun _ h ↦ by simp at h, by simp [hV0],
      fun _ h ↦ by simp at h, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h, trivial,
      by simp, le_rfl⟩
  obtain ⟨lastF, hinvF⟩ := hfold rest {v₀} v₀ ⟨[v₀], [], id, 0⟩ (Finset.mem_singleton_self v₀)
    (fun x hx ↦ by rw [Finset.mem_singleton.mp hx]) hsort hinit
  have hM_eq : {v₀} ∪ rest.toFinset = (v₀ :: rest).toFinset := by ext x; simp [List.toFinset_cons]
  rw [hM_eq] at hinvF
  obtain ⟨hstk0, hnd, hcov, hlen, hpops, hrest⟩ :=
    vtStackFlush_spec inst ⟨v₀, by simp⟩ _ hinvF.stk_ne hinvF.chain hinvF.post_nodup hinvF.disj
      hinvF.cover hinvF.post_par hinvF.post_par_later hinvF.no_between hinvF.pops_le
  have hcard_le : (v₀ :: rest).toFinset.card ≤ (v₀ :: rest).length := List.toFinset_card_le _
  have hsz := hinvF.size_le; have hpp := hinvF.pops_le
  dsimp only [vtBuild]; refine ⟨hstk0, hnd, hcov, by omega, by omega, hrest⟩

end

end Papers.arxiv_2411_11049
