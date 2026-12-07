module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Yuan, Shengyu Zhang, "Full
   Characterization of the Depth Overhead for Quantum Circuit Compilation with Arbitrary Qubit
   Connectivity Constraint", arXiv:2402.02403, https://arxiv.org/abs/2402.02403, DOI:
   https://doi.org/10.22331/q-2025-05-28-1757. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import PaperLib.Combinatorics.SimpleGraph.TreeGluing
public import Papers.arxiv_2402_02403.RoutingBase

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Tree Centroids and 0-1 Tree-Bubbling Potential

This module develops the centroid decomposition and 0-1 tree-bubbling potential used in the
Alon–Chung–Graham (1994) linear tree routing bound (`rt(G) ≤ 3 * |V|`, Eq. `eq:rt-n` of
arXiv:2402.02403):

1. `exists_centroid_of_isTree`: every finite tree `T` on `n ≥ 2` vertices admits a centroid `r`
   whose branches `hT.splitSide u r` are induced trees (`isTree_induce_splitSide`) of size
   `sideCard hT r u ≤ n / 2`.
2. `treeBubbleStep` and `phi_step_ineq`: greedy `0`-`1` bubbling toward the branch root `u`
   satisfies `phi(val', cool') ≤ phi(val, cool)` with strict decrease on idle root rounds.
-/

public section

namespace Papers.arxiv_2402_02403

open SimpleGraph Finset

/-! ### Part 1: Centroids and Branch Subtrees of Finite Trees -/

section Centroid

/-- Induced subgraph on `hT.splitSide u r` is a tree when `T.Adj r u`. -/
theorem isTree_induce_splitSide {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u r : V} (hadj : T.Adj r u) :
    (T.induce (hT.splitSide u r)).IsTree := by
  refine ⟨(connected_iff _).mpr ⟨?_, ⟨⟨u, hT.self_mem_splitSide u r⟩⟩⟩, hT.isAcyclic.induce _⟩
  have hreach : ∀ x : hT.splitSide u r,
      (T.induce (hT.splitSide u r)).Reachable ⟨u, hT.self_mem_splitSide u r⟩ x := fun x ↦
    ⟨(hT.uniquePath u x.1).induce (hT.splitSide u r) fun z hz ↦ by
      have := hT.dist_add_dist_eq_of_mem_uniquePath_support
        (show z ∈ (hT.uniquePath r x.1).support by
          rw [← hT.uniquePath_append_of_mem_support x.2]
          exact (Walk.mem_support_append_iff _ _).mpr (Or.inr hz))
      have := hT.dist_add_dist_eq_of_mem_uniquePath_support hz
      have h3 : T.dist x.1 u < T.dist x.1 r := (hT.mem_splitSide_iff_dist_lt hadj.symm).mp x.2
      rw [T.dist_comm (u := x.1), T.dist_comm (u := x.1)] at h3
      rw [hT.mem_splitSide_iff_dist_lt hadj.symm, T.dist_comm (u := z), T.dist_comm (u := z)]
      omega⟩
  exact fun x y ↦ (hreach x).symm.trans (hreach y)

private theorem splitSide_ssubset_of_adj {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r u w : V} (hru : T.Adj r u) (huw : T.Adj u w) (hwr : w ≠ r) :
    hT.splitSide w u ⊂ hT.splitSide u r := by
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · by_contra hxnot
    have hxu : x ∈ hT.sector u w := hx
    have hxr : x ∈ hT.sector u r := by
      have hc : x ∈ (hT.splitSide u r)ᶜ := hxnot
      rwa [hT.compl_splitSide hru.symm] at hc
    have hw_snd : w = (hT.uniquePath u x).snd :=
      hT.isAcyclic.eq_snd_of_adj_start (hT.uniquePath_isPath u x) huw hxu
    have hr_snd : r = (hT.uniquePath u x).snd :=
      hT.isAcyclic.eq_snd_of_adj_start (hT.uniquePath_isPath u x) hru.symm hxr
    exact hwr (hw_snd.trans hr_snd.symm)
  · intro hsub
    exact hT.notMem_splitSide_of_adj huw.symm (hsub (hT.self_mem_splitSide u r))

/-- Number of vertices on the `u`-side of edge `(r, u)` in tree `T`. -/
noncomputable def sideCard {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r u : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun v ↦ v ∈ hT.splitSide u r).card

/-- `sideCard hT r u` equals `Fintype.card (hT.splitSide u r)`. -/
theorem sideCard_eq_card_subtype {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r u : V) [Fintype (hT.splitSide u r)] :
    sideCard hT r u = Fintype.card (hT.splitSide u r) := by
  classical
  unfold sideCard
  convert (Fintype.card_subtype (fun v ↦ v ∈ hT.splitSide u r)).symm

/-- `sideCard hT r u` equals `(Finset.univ.filter (· ∈ hT.splitSide u r)).card` under any
decidable predicate. -/
theorem sideCard_eq_filter_card {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r u : V) [DecidablePred (· ∈ hT.splitSide u r)] :
    sideCard hT r u = (Finset.univ.filter fun v ↦ v ∈ hT.splitSide u r).card := by
  classical
  unfold sideCard
  exact congrArg Finset.card (by ext v; simp)

private noncomputable def maxBranchCard {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) : ℕ := by
  classical
  exact (T.neighborFinset r).sup (sideCard hT r)

/-- Every finite tree on at least `2` vertices has a centroid `r` whose branches all have size at
most `|V| / 2`. -/
theorem exists_centroid_of_isTree {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) :
    ∃ r : V, ∀ u : V, T.Adj r u → sideCard hT r u ≤ Fintype.card V / 2 := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨r, _, hrmin⟩ := Finset.exists_min_image Finset.univ (maxBranchCard hT)
    ⟨Classical.arbitrary V, Finset.mem_univ _⟩
  refine ⟨r, fun u hru ↦ ?_⟩
  by_contra hgt
  have hlt : Fintype.card V / 2 < sideCard hT r u := lt_of_not_ge hgt
  have hru_mem : u ∈ T.neighborFinset r := (T.mem_neighborFinset r u).mpr hru
  have hle_max : sideCard hT r u ≤ maxBranchCard hT r := Finset.le_sup hru_mem
  have hur_lt : sideCard hT u r < sideCard hT r u := by
    have hcompl : Finset.univ.filter (fun v ↦ v ∈ hT.splitSide r u) =
        (Finset.univ.filter fun v ↦ v ∈ hT.splitSide u r)ᶜ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
      have hc := hT.compl_splitSide hru.symm
      constructor
      · intro hv hv'
        have : v ∈ (hT.splitSide u r)ᶜ := by rwa [hc]
        exact this hv'
      · intro hv
        rw [← hc]
        exact hv
    have hcard_sum : sideCard hT u r + sideCard hT r u = Fintype.card V := by
      unfold sideCard
      rw [hcompl, Finset.card_compl_add_card]
    omega
  have hmax_u : maxBranchCard hT u < maxBranchCard hT r := by
    have hpos : 0 < maxBranchCard hT r := by omega
    change (T.neighborFinset u).sup (sideCard hT u) < maxBranchCard hT r
    rw [Finset.sup_lt_iff hpos]
    intro w hw
    have huw : T.Adj u w := (T.mem_neighborFinset u w).mp hw
    by_cases hwr : w = r
    · subst hwr
      exact lt_of_lt_of_le hur_lt hle_max
    · have hss : hT.splitSide w u ⊂ hT.splitSide u r := splitSide_ssubset_of_adj hT hru huw hwr
      have hcard_lt : sideCard hT u w < sideCard hT r u := by
        unfold sideCard
        refine Finset.card_lt_card ⟨fun x hx ↦ ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact hss.1 hx
        · intro hsub
          apply hss.2
          intro x hx
          have hx_mem : x ∈ Finset.univ.filter (fun v ↦ v ∈ hT.splitSide u r) := by
            simp [hx]
          exact (Finset.mem_filter.mp (hsub hx_mem)).2
      exact lt_of_lt_of_le hcard_lt hle_max
  have := hrmin u (Finset.mem_univ u)
  omega

end Centroid

/-! ### Part 2: Single-Component 0-1 Tree-Bubbling Matching and Potential -/

section TreeBubble

private noncomputable def chosenChild? {C : Type*} {TC : SimpleGraph C} (hTC : TC.IsTree)
    (root : C) (val : C → Bool) (allowRoot : Bool) (p : C) : Option C := by
  classical
  exact if h : (p ≠ root ∨ allowRoot = true) ∧ val p = false ∧
      ∃ c : C, hTC.IsChild root p c ∧ val c = true then
    some (Classical.choose h.2.2)
  else none

private noncomputable def treeBubbleMate {C : Type*} {TC : SimpleGraph C} (hTC : TC.IsTree)
    (root : C) (val : C → Bool) (allowRoot : Bool) (x : C) : Option C := by
  classical
  exact if val x = false then chosenChild? hTC root val allowRoot x
  else if x = root then none
  else
    let p := hTC.treeParent root x
    if chosenChild? hTC root val allowRoot p = some x then some p else none

private theorem chosenChild?_spec {C : Type*} {TC : SimpleGraph C} (hTC : TC.IsTree)
    {root : C} {val : C → Bool} {allowRoot : Bool} {p c : C}
    (h : chosenChild? hTC root val allowRoot p = some c) :
    (p ≠ root ∨ allowRoot = true) ∧ val p = false ∧ hTC.IsChild root p c ∧ val c = true := by
  classical
  unfold chosenChild? at h
  split_ifs at h with hp
  cases h
  exact ⟨hp.1, hp.2.1, Classical.choose_spec hp.2.2⟩

private theorem chosenChild?_eq_none_iff {C : Type*} {TC : SimpleGraph C} (hTC : TC.IsTree)
    {root : C} {val : C → Bool} {allowRoot : Bool} {p : C} :
    chosenChild? hTC root val allowRoot p = none ↔
      ¬((p ≠ root ∨ allowRoot = true) ∧ val p = false ∧
        ∃ c : C, hTC.IsChild root p c ∧ val c = true) := by
  classical
  unfold chosenChild?
  split_ifs with hp <;> simp [hp]

private theorem treeBubbleMate_symm {C : Type*} {TC : SimpleGraph C} (hTC : TC.IsTree)
    {root : C} {val : C → Bool} {allowRoot : Bool} {x y : C}
    (h : treeBubbleMate hTC root val allowRoot x = some y) :
    treeBubbleMate hTC root val allowRoot y = some x ∧ TC.Adj x y := by
  classical
  unfold treeBubbleMate at h ⊢
  by_cases hx : val x = false
  · simp only [hx, ↓reduceIte] at h
    obtain ⟨_, _, hchild, hy⟩ := chosenChild?_spec hTC h
    have hy_ne : y ≠ root := hchild.ne_root
    have hpar : hTC.treeParent root y = x := hTC.isAncestor_treeParent_of_isChild hchild
    simp only [hy, Bool.true_eq_false, ↓reduceIte, hy_ne, hpar, h]
    exact ⟨trivial, hchild.adj⟩
  · simp only [hx] at h
    by_cases hxr : x = root
    · simp [hxr] at h
    · simp only [hxr, ↓reduceIte] at h
      by_cases hp : chosenChild? hTC root val allowRoot (hTC.treeParent root x) = some x
      · simp only [hp, ↓reduceIte] at h
        cases h
        obtain ⟨_, hvalp, _, _⟩ := chosenChild?_spec hTC hp
        refine ⟨?_, (hTC.adj_treeParent hxr).symm⟩
        simp [hvalp, hp]
      · simp [hp] at h

/-- One round of 0-1 tree-bubbling matching toward `root` in tree `TC`. -/
noncomputable def treeBubbleStep {C : Type*} {TC : SimpleGraph C} (hTC : TC.IsTree)
    (root : C) (val : C → Bool) (allowRoot : Bool) : MatchingStep TC where
  perm :=
    { toFun := fun x ↦ (treeBubbleMate hTC root val allowRoot x).getD x
      invFun := fun x ↦ (treeBubbleMate hTC root val allowRoot x).getD x
      left_inv := fun x ↦ by
        cases h : treeBubbleMate hTC root val allowRoot x with
        | none => simp [h]
        | some y =>
          have ⟨hy, _⟩ := treeBubbleMate_symm hTC h
          simp [h, hy]
      right_inv := fun x ↦ by
        cases h : treeBubbleMate hTC root val allowRoot x with
        | none => simp [h]
        | some y =>
          have ⟨hy, _⟩ := treeBubbleMate_symm hTC h
          simp [h, hy] }
  mul_self := by
    ext x
    simp only [Equiv.Perm.mul_apply, Equiv.coe_fn_mk]
    cases h : treeBubbleMate hTC root val allowRoot x with
    | none => simp [h]
    | some y =>
      have ⟨hy, _⟩ := treeBubbleMate_symm hTC h
      simp [hy]
  adj_of_ne := fun x hx ↦ by
    simp only [Equiv.coe_fn_mk] at hx ⊢
    cases h : treeBubbleMate hTC root val allowRoot x with
    | none => simp [h] at hx
    | some y =>
      have ⟨_, hadj⟩ := treeBubbleMate_symm hTC h
      simp [hadj]

/-- When `allowRoot = false`, `treeBubbleStep` fixes `root`. -/
theorem treeBubbleStep_apply_root_false {C : Type*} {TC : SimpleGraph C} (hTC : TC.IsTree)
    {root : C} {val : C → Bool} :
    (treeBubbleStep hTC root val false).perm root = root := by
  classical
  change (treeBubbleMate hTC root val false root).getD root = root
  unfold treeBubbleMate
  by_cases h0 : val root = false
  · have : chosenChild? hTC root val false root = none := by
      rw [chosenChild?_eq_none_iff]
      rintro ⟨h, _⟩
      rcases h with hne | htrue <;> simp_all
    simp [h0, this]
  · simp [h0]

private theorem treeBubbleStep_val_eq_false {C : Type*} {TC : SimpleGraph C} (hTC : TC.IsTree)
    {root : C} {val : C → Bool} {allowRoot : Bool} {x : C} (hx : val x = false) :
    (treeBubbleStep hTC root val allowRoot).perm x =
      (chosenChild? hTC root val allowRoot x).getD x := by
  change (treeBubbleMate hTC root val allowRoot x).getD x = _
  unfold treeBubbleMate
  simp [hx]

private theorem treeBubbleStep_val_eq_true {C : Type*} [DecidableEq C] {TC : SimpleGraph C}
    (hTC : TC.IsTree) {root : C} {val : C → Bool} {allowRoot : Bool} {x : C} (hx : val x = true) :
    (treeBubbleStep hTC root val allowRoot).perm x =
      if x = root then x
      else if chosenChild? hTC root val allowRoot (hTC.treeParent root x) = some x then
        hTC.treeParent root x
      else x := by
  classical
  change (treeBubbleMate hTC root val allowRoot x).getD x = _
  unfold treeBubbleMate
  simp only [hx, Bool.true_eq_false, ↓reduceIte]
  split_ifs <;> rfl

/-- When `val root = true`, `treeBubbleStep` fixes `root` regardless of `allowRoot`. -/
theorem treeBubbleStep_apply_root_true {C : Type*} {TC : SimpleGraph C} (hTC : TC.IsTree)
    {root : C} {val : C → Bool} {allowRoot : Bool} (hvr : val root = true) :
    (treeBubbleStep hTC root val allowRoot).perm root = root := by
  classical
  have h := treeBubbleStep_val_eq_true (root := root) (allowRoot := allowRoot) hTC hvr
  simpa using h

private noncomputable def zerosAbove {C : Type*} {TC : SimpleGraph C} (hTC : TC.IsTree)
    (root : C) (val : C → Bool) (x : C) : ℕ := by
  classical
  exact if hx : x = root then 0
  else zerosAbove hTC root val (hTC.treeParent root x) +
    if val (hTC.treeParent root x) = false then 1 else 0
termination_by TC.vertexLength root x
decreasing_by
  exact Nat.lt_of_succ_le (le_of_eq (hTC.vertexLength_treeParent_add_one hx))

private noncomputable def onesAbove {C : Type*} {TC : SimpleGraph C} (hTC : TC.IsTree)
    (root : C) (val : C → Bool) (x : C) : ℕ := by
  classical
  exact if hx : x = root then 0
  else onesAbove hTC root val (hTC.treeParent root x) +
    if val (hTC.treeParent root x) = true then 1 else 0
termination_by TC.vertexLength root x
decreasing_by
  exact Nat.lt_of_succ_le (le_of_eq (hTC.vertexLength_treeParent_add_one hx))

private theorem zerosAbove_root {C : Type*} {TC : SimpleGraph C} (hTC : TC.IsTree)
    (root : C) (val : C → Bool) :
    zerosAbove hTC root val root = 0 := by
  classical
  rw [zerosAbove]; simp

private theorem onesAbove_root {C : Type*} {TC : SimpleGraph C} (hTC : TC.IsTree)
    (root : C) (val : C → Bool) :
    onesAbove hTC root val root = 0 := by
  classical
  rw [onesAbove]; simp

private theorem zerosAbove_ne {C : Type*} {TC : SimpleGraph C} (hTC : TC.IsTree)
    {root x : C} (hx : x ≠ root) (val : C → Bool) :
    zerosAbove hTC root val x = zerosAbove hTC root val (hTC.treeParent root x) +
      if val (hTC.treeParent root x) = false then 1 else 0 := by
  classical
  conv_lhs => rw [zerosAbove]
  simp [hx]

private theorem onesAbove_ne {C : Type*} {TC : SimpleGraph C} (hTC : TC.IsTree)
    {root x : C} (hx : x ≠ root) (val : C → Bool) :
    onesAbove hTC root val x = onesAbove hTC root val (hTC.treeParent root x) +
      if val (hTC.treeParent root x) = true then 1 else 0 := by
  classical
  conv_lhs => rw [onesAbove]
  simp [hx]

private theorem zerosAbove_le_card {C : Type*} [Fintype C] {TC : SimpleGraph C}
    (hTC : TC.IsTree) (root : C) (val : C → Bool) (x : C) :
    zerosAbove hTC root val x ≤ (Finset.univ.filter fun y ↦ val y = false).card := by
  classical
  suffices h : zerosAbove hTC root val x =
      (Finset.univ.filter fun y ↦ hTC.IsAncestor root y x ∧ y ≠ x ∧ val y = false).card by
    rw [h]
    exact Finset.card_le_card fun y hy ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact hy.2.2
  induction hd : TC.vertexLength root x using Nat.strong_induction_on generalizing x with
  | ind d ih =>
    by_cases hx : x = root
    · subst hx
      rw [zerosAbove_root]
      symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y _ hy
      exact hy.2.1 (hTC.isAncestor_root_iff.mp hy.1)
    · rw [zerosAbove_ne hTC hx]
      set p := hTC.treeParent root x
      have hp_len : TC.vertexLength root p < d := by
        rw [← hd]
        exact Nat.lt_of_succ_le (le_of_eq (hTC.vertexLength_treeParent_add_one hx))
      rw [ih (TC.vertexLength root p) hp_len p rfl]
      have hset : Finset.univ.filter (fun y ↦ hTC.IsAncestor root y x ∧ y ≠ x ∧ val y = false) =
          (if val p = false then {p} else ∅) ∪
            Finset.univ.filter (fun y ↦ hTC.IsAncestor root y p ∧ y ≠ p ∧ val y = false) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        rw [hTC.isAncestor_iff_eq_or_isAncestor_treeParent hx]
        constructor
        · rintro ⟨hy_anc | hy_anc, hy_ne, hy_val⟩
          · exact absurd hy_anc hy_ne
          · by_cases hyp : y = p
            · subst hyp
              left
              simp [hy_val]
            · right
              exact ⟨hy_anc, hyp, hy_val⟩
        · rintro (hy | ⟨hy_anc, _, hy_val⟩)
          · split_ifs at hy with hvp
            · rw [Finset.mem_singleton] at hy
              subst hy
              refine ⟨Or.inr (hTC.isAncestor_refl root p), ?_, hvp⟩
              exact (hTC.isChild_treeParent hx).ne
            · simp at hy
          · refine ⟨Or.inr hy_anc, ?_, hy_val⟩
            intro hyx
            subst hyx
            have h1 := hTC.vertexLength_le_of_isAncestor hy_anc
            have h2 := hTC.vertexLength_treeParent_add_one hx
            omega
      rw [hset, Finset.card_union_of_disjoint]
      · split_ifs with hvp
        · simp [Nat.add_comm]
        · simp
      · split_ifs with hvp
        · rw [Finset.disjoint_singleton_left, Finset.mem_filter]
          rintro ⟨_, _, hne, _⟩
          exact hne rfl
        · exact Finset.disjoint_empty_left _

private noncomputable def psi {C : Type*} {TC : SimpleGraph C} (hTC : TC.IsTree)
    (root : C) (val : C → Bool) (x : C) : ℤ :=
  (zerosAbove hTC root val x : ℤ) - (onesAbove hTC root val x : ℤ)

/-- Depth potential `Φ(val, cool)` of a 0-1 configuration on a rooted tree. -/
noncomputable def phi {C : Type*} [Fintype C] {TC : SimpleGraph C} (hTC : TC.IsTree)
    (root : C) (val : C → Bool) (cool : Bool) : ℕ :=
  (Finset.univ.filter fun x ↦ val x = true).sup fun x ↦
    (psi hTC root val x - if cool then 1 else 0).toNat

/-- Initial bound: `Φ(val, false)` is at most the number of `false` vertices in `C`. -/
theorem phi_le_card_false {C : Type*} [Fintype C] {TC : SimpleGraph C} (hTC : TC.IsTree)
    (root : C) (val : C → Bool) :
    phi hTC root val false ≤ (Finset.univ.filter fun y ↦ val y = false).card := by
  unfold phi
  rw [Finset.sup_le_iff]
  intro x _
  simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, psi]
  have hz := zerosAbove_le_card hTC root val x
  omega

private theorem le_phi_of_mem {C : Type*} [Fintype C] {TC : SimpleGraph C} (hTC : TC.IsTree)
    {root : C} {val : C → Bool} {cool : Bool} {x : C} (hx : val x = true) :
    psi hTC root val x - (if cool then 1 else 0) ≤ (phi hTC root val cool : ℤ) := by
  have hmem : x ∈ Finset.univ.filter fun y ↦ val y = true :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
  have hle : (psi hTC root val x - if cool then 1 else 0).toNat ≤ phi hTC root val cool :=
    Finset.le_sup (f := fun y ↦ (psi hTC root val y - if cool then 1 else 0).toNat) hmem
  omega

private theorem phi_pos_of_root_false {C : Type*} [Fintype C] {TC : SimpleGraph C}
    (hTC : TC.IsTree) {root : C} {val : C → Bool}
    (hroot : val root = false) (hex : ∃ x : C, val x = true) :
    1 ≤ phi hTC root val false := by
  classical
  have hne : (Finset.univ.filter fun x ↦ val x = true).Nonempty := by
    obtain ⟨x, hx⟩ := hex
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  obtain ⟨x, hx_mem, hx_min⟩ := Finset.exists_min_image
    (Finset.univ.filter fun x ↦ val x = true) (fun x ↦ TC.vertexLength root x) hne
  have hx_true : val x = true := (Finset.mem_filter.mp hx_mem).2
  have hx_ne : x ≠ root := fun h ↦ by subst h; simp [hroot] at hx_true
  have hones_zero : onesAbove hTC root val x = 0 := by
    suffices ∀ y : C, (∀ z : C, hTC.IsAncestor root z y → z ≠ y → val z = false) →
        onesAbove hTC root val y = 0 by
      apply this x
      intro z hz_anc hz_ne
      by_contra hzt
      simp only [Bool.not_eq_false] at hzt
      have hz_mem : z ∈ Finset.univ.filter fun w ↦ val w = true :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzt⟩
      have hlen_lt := hTC.vertexLength_lt_of_isAncestor_ne hz_anc hz_ne
      have hmin := hx_min z hz_mem
      omega
    intro y hy
    induction hd : TC.vertexLength root y using Nat.strong_induction_on generalizing y with
    | ind d ih =>
      by_cases hyr : y = root
      · rw [hyr]; exact onesAbove_root hTC root val
      · rw [onesAbove_ne hTC hyr]
        set p := hTC.treeParent root y
        have hvp : val p = false :=
          hy p (hTC.treeParent_isAncestor hyr) (hTC.isChild_treeParent hyr).ne
        have hp_len : TC.vertexLength root p < d := by
          rw [← hd]
          exact Nat.lt_of_succ_le (le_of_eq (hTC.vertexLength_treeParent_add_one hyr))
        have ihp := ih (TC.vertexLength root p) hp_len p ?_ rfl
        · simp [ihp, hvp]
        · intro z hz_anc hz_ne
          refine hy z (hTC.isAncestor_trans hz_anc (hTC.treeParent_isAncestor hyr)) ?_
          intro hzy
          subst hzy
          have h1 := hTC.vertexLength_le_of_isAncestor hz_anc
          have h2 := hTC.vertexLength_treeParent_add_one hyr
          omega
  have hz_pos : 1 ≤ zerosAbove hTC root val x := by
    have hzeros_anc : ∀ y : C, y ≠ root → 1 ≤ zerosAbove hTC root val y := by
      intro y hyr
      induction hy_len : TC.vertexLength root y using Nat.strong_induction_on generalizing y with
      | ind d ih =>
        rw [zerosAbove_ne hTC hyr]
        by_cases hpr' : hTC.treeParent root y = root
        · rw [hpr', hroot]; simp
        · have hp_len : TC.vertexLength root (hTC.treeParent root y) < d := by
            rw [← hy_len]
            exact Nat.lt_of_succ_le (le_of_eq (hTC.vertexLength_treeParent_add_one hyr))
          have := ih _ hp_len (hTC.treeParent root y) hpr' rfl
          omega
    exact hzeros_anc x hx_ne
  have hpsi : (1 : ℤ) ≤ psi hTC root val x := by
    unfold psi
    omega
  have hle := le_phi_of_mem hTC (root := root) (cool := false) hx_true
  simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hle
  omega

private theorem psi_step_ineq {C : Type*} [DecidableEq C] {TC : SimpleGraph C} (hTC : TC.IsTree)
    {root : C} {val : C → Bool} {allowRoot extract : Bool}
    (hex_imp : extract = true → allowRoot = false ∧ val root = true) :
    let m := treeBubbleStep hTC root val allowRoot
    let val' : C → Bool := fun x ↦ if extract = true ∧ x = root then false else val (m.perm x)
    ∀ x : C,
      psi hTC root val' x +
          (if val x = true ∧ val' x = false ∧ ¬(extract = true ∧ x = root) then 2 else 0) ≤
        psi hTC root val x + (if extract = true ∧ x ≠ root then 2 else 0) := by
  intro m val' x
  induction hd : TC.vertexLength root x using Nat.strong_induction_on generalizing x with
  | ind d ih =>
    by_cases hx : x = root
    · rw [hx]
      unfold psi
      rw [zerosAbove_root, onesAbove_root, zerosAbove_root, onesAbove_root]
      simp only [Nat.cast_zero, sub_self, ne_eq, not_true_eq_false, and_false, ↓reduceIte,
        add_zero]
      by_cases hex : extract = true
      · simp [hex]
      · simp only [hex, and_true, val', m]
        by_cases hvr : val root = true
        · have hroot_fix : (treeBubbleStep hTC root val allowRoot).perm root = root := by
            by_cases hal : allowRoot = true
            · simp [treeBubbleStep_val_eq_true hTC hvr]
            · simp only [Bool.not_eq_true] at hal
              subst hal
              exact treeBubbleStep_apply_root_false hTC
          simp [hroot_fix, hvr]
        · simp [hvr]
    · obtain ⟨p, hp⟩ : ∃ p, p = hTC.treeParent root x := ⟨_, rfl⟩
      have hp_len : TC.vertexLength root p < d := by
        rw [hp, ← hd]
        exact Nat.lt_of_succ_le (le_of_eq (hTC.vertexLength_treeParent_add_one hx))
      have ihp := ih (TC.vertexLength root p) hp_len p rfl
      have hpsi_val : psi hTC root val x =
          psi hTC root val p + (if val p = false then 1 else -1) := by
        unfold psi
        rw [zerosAbove_ne hTC hx, onesAbove_ne hTC hx, ← hp]
        cases hvp_b : val p <;> simp [Nat.cast_add] <;> omega
      have hpsi_val' : psi hTC root val' x =
          psi hTC root val' p + (if val' p = false then 1 else -1) := by
        unfold psi
        rw [zerosAbove_ne hTC hx, onesAbove_ne hTC hx, ← hp]
        cases hvp_b : val' p <;> simp [Nat.cast_add] <;> omega
      have hne_root : ∀ z, val z = true → val' z = false → ¬(extract = true ∧ z = root) →
          z ≠ root ∧ val (hTC.treeParent root z) = false ∧ val' (hTC.treeParent root z) = true := by
        intro z hvt hvf hne_ex
        have hzr : z ≠ root := by
          intro h; rw [h] at hvf hne_ex
          have hex_f : extract = false := by
            cases he : extract
            · rfl
            · exfalso; exact hne_ex ⟨he, rfl⟩
          have hperm : m.perm root = root := by
            by_cases hal : allowRoot = true
            · have hst := treeBubbleStep_val_eq_true hTC (root := root) (val := val)
                (allowRoot := allowRoot) (h ▸ hvt)
              simp only [↓reduceIte] at hst
              exact hst
            · simp only [Bool.not_eq_true] at hal
              subst hal
              exact treeBubbleStep_apply_root_false hTC
          have hvf' : val (m.perm root) = false := by
            simp only [val', hex_f, Bool.false_eq_true, false_and, ↓reduceIte] at hvf
            exact hvf
          rw [hperm] at hvf'
          rw [h] at hvt
          exact absurd (hvt.symm.trans hvf') (by decide)
        refine ⟨hzr, ?_, ?_⟩
        · have hex_z : ¬(extract = true ∧ z = root) := fun h ↦ hzr h.2
          have hvf' : val (m.perm z) = false := by
            simp only [val', hex_z, ↓reduceIte] at hvf
            exact hvf
          have hm : m.perm z ≠ z := fun h ↦ by
            rw [h] at hvf'
            exact absurd (hvt.symm.trans hvf') (by decide)
          have hstep := treeBubbleStep_val_eq_true hTC (root := root) hvt (allowRoot := allowRoot)
          simp only [hzr, ↓reduceIte] at hstep
          split_ifs at hstep with hch
          · exact (chosenChild?_spec hTC hch).2.1
          · exact absurd hstep hm
        · have hex_z : ¬(extract = true ∧ z = root) := fun h ↦ hzr h.2
          have hvf' : val (m.perm z) = false := by
            simp only [val', hex_z, ↓reduceIte] at hvf
            exact hvf
          have hm : m.perm z ≠ z := fun h ↦ by
            rw [h] at hvf'
            exact absurd (hvt.symm.trans hvf') (by decide)
          have hstep := treeBubbleStep_val_eq_true hTC (root := root) hvt (allowRoot := allowRoot)
          simp only [hzr, ↓reduceIte] at hstep
          split_ifs at hstep with hch
          · have hpr : ¬(extract = true ∧ hTC.treeParent root z = root) := by
              rintro ⟨hex, hpr⟩
              obtain ⟨_, hvr⟩ := hex_imp hex
              have hvp := (chosenChild?_spec hTC hch).2.1
              rw [hpr, hvr] at hvp
              exact absurd hvp (by decide)
            have hp_perm : m.perm (hTC.treeParent root z) = z := by
              have hvp := (chosenChild?_spec hTC hch).2.1
              change (treeBubbleStep hTC root val allowRoot).perm (hTC.treeParent root z) = z
              rw [treeBubbleStep_val_eq_false hTC hvp, hch]
              rfl
            simp only [val', hpr, ↓reduceIte, m]
            rw [hp_perm]
            exact hvt
          · exact absurd hstep hm
      have hroot_le : (if extract = true ∧ p ≠ root then (2 : ℤ) else 0) ≤
          (if extract = true ∧ x ≠ root then 2 else 0) := by
        split_ifs <;> simp_all
      by_cases hvp : val p = false
      · by_cases hvp' : val' p = false
        · have hnot : ¬(val x = true ∧ val' x = false ∧ ¬(extract = true ∧ x = root)) := by
            rintro ⟨hxt, hxf, hne⟩
            have := (hne_root x hxt hxf hne).2.2
            rw [← hp, hvp'] at this
            exact absurd this (by decide)
          have hnotp : ¬(val p = true ∧ val' p = false ∧ ¬(extract = true ∧ p = root)) := by
            simp [hvp]
          simp only [hnot, ↓reduceIte, hpsi_val', hpsi_val, hvp, hvp']
          simp only [hnotp, ↓reduceIte] at ihp
          linarith
        · simp only [Bool.not_eq_false] at hvp'
          have hnotp : ¬(val p = true ∧ val' p = false ∧ ¬(extract = true ∧ p = root)) := by
            simp [hvp]
          simp only [hpsi_val', hpsi_val, hvp, hvp', Bool.true_eq_false, ↓reduceIte]
          simp only [hnotp, ↓reduceIte] at ihp
          have hcond_le : (if val x = true ∧ val' x = false ∧ ¬(extract = true ∧ x = root)
              then (2 : ℤ) else 0) ≤ 2 := by
            split_ifs <;> norm_num
          linarith
      · simp only [Bool.not_eq_false] at hvp
        have hnotx : ¬(val x = true ∧ val' x = false ∧ ¬(extract = true ∧ x = root)) := by
          rintro ⟨hxt, hxf, hne⟩
          have := (hne_root x hxt hxf hne).2.1
          rw [← hp, hvp] at this
          exact absurd this (by decide)
        simp only [hpsi_val', hpsi_val, hnotx, ↓reduceIte]
        by_cases hvp' : val' p = false
        · by_cases hpr : extract = true ∧ p = root
          · rcases hpr with ⟨hex_t, rfl⟩
            simp only [hvp', hvp, Bool.true_eq_false, ↓reduceIte, hex_t, ne_eq, not_true_eq_false,
              and_false, hx, not_false_eq_true, and_true] at ihp ⊢
            linarith
          · simp only [hvp', hvp, Bool.true_eq_false, ↓reduceIte]
            simp only [hvp, hvp', hpr, not_false_eq_true, and_self, ↓reduceIte] at ihp
            linarith
        · simp only [Bool.not_eq_false] at hvp'
          have hnotp : ¬(val p = true ∧ val' p = false ∧ ¬(extract = true ∧ p = root)) := by
            simp [hvp']
          simp only [hvp', hvp, Bool.true_eq_false, ↓reduceIte]
          simp only [hnotp, ↓reduceIte, add_zero] at ihp
          linarith

/-- Potential monotonicity (and strict decrease on idle root rounds) for one `treeBubbleStep`. -/
theorem phi_step_ineq {C : Type*} [Fintype C] [DecidableEq C] {TC : SimpleGraph C}
    (hTC : TC.IsTree) {root : C} {val : C → Bool} {allowRoot extract cool : Bool}
    (hex_imp : extract = true → allowRoot = false ∧ val root = true)
    (hal_imp : extract = false → allowRoot = true)
    (hcool_imp : cool = true → extract = false) :
    let m := treeBubbleStep hTC root val allowRoot
    let val' : C → Bool := fun x ↦ if extract = true ∧ x = root then false else val (m.perm x)
    let cool' : Bool := extract
    phi hTC root val' cool' ≤ phi hTC root val cool ∧
      (extract = false → cool = false → val root = false →
        (∃ x : C, val x = true) → phi hTC root val' false + 1 ≤ phi hTC root val false) := by
  classical
  intro m val' cool'
  have hpsi := psi_step_ineq hTC hex_imp
  have hmain : ∀ x : C, val' x = true →
      psi hTC root val' x - (if extract = true then 1 else 0) ≤
        (phi hTC root val cool : ℤ) -
          (if extract = false ∧ cool = false ∧ val root = false then 1 else 0) := by
    intro x hx'
    by_cases hxr : x = root
    · rw [hxr] at hx' ⊢
      have hex_f : extract = false := by
        cases he : extract
        · rfl
        · simp [val', he] at hx'
      change psi hTC root val' root - (if extract = true then 1 else 0) ≤ _
      rw [psi, zerosAbove_root, onesAbove_root]
      simp only [Nat.cast_zero, sub_self, hex_f, Bool.false_eq_true, ↓reduceIte]
      by_cases hvr : val root = false
      · have hne : (chosenChild? hTC root val allowRoot root).isSome := by
          by_contra hc
          have hnone : chosenChild? hTC root val allowRoot root = none := by
            cases hch : chosenChild? hTC root val allowRoot root <;> simp_all
          have hm : m.perm root = root := by
            change (treeBubbleStep hTC root val allowRoot).perm root = root
            rw [treeBubbleStep_val_eq_false hTC hvr, hnone]; rfl
          simp [val', hex_f, hm, hvr] at hx'
        obtain ⟨ch, hch⟩ := Option.isSome_iff_exists.mp hne
        obtain ⟨_, _, _, hch_val⟩ := chosenChild?_spec hTC hch
        cases hcool : cool
        · have h1 := phi_pos_of_root_false hTC hvr ⟨ch, hch_val⟩
          simp only [hvr, and_self, ↓reduceIte]
          omega
        · simp only [Bool.true_eq_false, false_and, and_false, ↓reduceIte, sub_zero]
          omega
      · simp only [Bool.not_eq_false] at hvr
        simp only [hvr, Bool.true_eq_false, and_false, ↓reduceIte, sub_zero]
        omega
    · have hex_node : ¬(extract = true ∧ x = root) := fun h ↦ hxr h.2
      simp only [val', hex_node, ↓reduceIte] at hx'
      by_cases hvx : val x = false
      · have hm_ne : m.perm x ≠ x := fun h ↦ by
          rw [h] at hx'; exact absurd (hvx.symm.trans hx') (by decide)
        have hstep := treeBubbleStep_val_eq_false hTC (root := root) hvx (allowRoot := allowRoot)
        cases hch : chosenChild? hTC root val allowRoot x with
        | none =>
          rw [hch] at hstep; simp only [Option.getD_none] at hstep; exact absurd hstep hm_ne
        | some ch =>
          have hspec := chosenChild?_spec hTC hch
          have hch_child : hTC.IsChild root x ch := hspec.2.2.1
          have hch_val : val ch = true := hspec.2.2.2
          have hch_ne : ch ≠ root := hch_child.ne_root
          have hch_par : hTC.treeParent root ch = x :=
            hTC.isAncestor_treeParent_of_isChild hch_child
          have hpsi_ch : psi hTC root val ch = psi hTC root val x + 1 := by
            unfold psi
            rw [zerosAbove_ne hTC hch_ne, onesAbove_ne hTC hch_ne, hch_par, hvx]
            simp; omega
          have hnot_x : ¬(val x = true ∧ val' x = false ∧ ¬(extract = true ∧ x = root)) := by
            simp [hvx]
          have hpsix : psi hTC root val' x ≤
              psi hTC root val x + if extract = true ∧ x ≠ root then 2 else 0 := by
            have hx_ineq := hpsi x
            dsimp only at hx_ineq
            change (psi hTC root val' x +
                if val x = true ∧ val' x = false ∧ ¬(extract = true ∧ x = root) then 2 else 0) ≤
              psi hTC root val x + if extract = true ∧ x ≠ root then 2 else 0 at hx_ineq
            simp only [hnot_x, ↓reduceIte, add_zero] at hx_ineq
            exact hx_ineq
          have hle_ch := le_phi_of_mem hTC (root := root) (cool := cool) hch_val
          by_cases hex : extract = true
          · simp only [hex, ↓reduceIte, hxr, ne_eq, not_false_eq_true, and_true] at hpsix ⊢
            have hcool_f : cool = false := by
              cases hc : cool
              · rfl
              · exact absurd (hcool_imp hc) (by simp [hex])
            subst hcool_f
            simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hle_ch
            simp only [Bool.true_eq_false, false_and, ↓reduceIte, sub_zero]
            omega
          · have hex_f : extract = false := by cases he : extract <;> simp_all
            simp only [hex_f, Bool.false_eq_true, false_and, ↓reduceIte, add_zero, sub_zero]
              at hpsix ⊢
            cases hc : cool
            · simp only [hc, Bool.false_eq_true, ↓reduceIte, sub_zero] at hle_ch
              by_cases hvr : val root = false
              · have h1 := phi_pos_of_root_false hTC hvr ⟨ch, hch_val⟩
                simp only [hvr, and_self, ↓reduceIte]
                omega
              · simp [hvr]
                omega
            · simp only [hc, ↓reduceIte] at hle_ch
              simp only [Bool.true_eq_false, and_false, false_and, ↓reduceIte, sub_zero]
              omega
      · simp only [Bool.not_eq_false] at hvx
        set p := hTC.treeParent root x
        by_cases hvp : val p = false
        · have hchild : hTC.IsChild root p x := hTC.isChild_treeParent hxr
          have hpel : p ≠ root ∨ allowRoot = true := by
            by_cases hpr : p = root
            · right
              have hex_f : extract = false := by
                cases he : extract
                · rfl
                · exfalso
                  have hvr := (hex_imp he).2
                  rw [hpr, hvr] at hvp
                  exact absurd hvp (by decide)
              exact hal_imp hex_f
            · exact Or.inl hpr
          have hsome : (chosenChild? hTC root val allowRoot p).isSome := by
            unfold chosenChild?
            have hcond : (p ≠ root ∨ allowRoot = true) ∧ val p = false ∧
                ∃ c, hTC.IsChild root p c ∧ val c = true := ⟨hpel, hvp, x, hchild, hvx⟩
            simp only [hcond]
            rfl
          obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp hsome
          have hc'_ne : c' ≠ x := by
            intro heq
            subst heq
            have hp_eq : hTC.treeParent root c' = p := hTC.isAncestor_treeParent_of_isChild hchild
            have hstep := treeBubbleStep_val_eq_true hTC (root := root) hvx (allowRoot := allowRoot)
            simp only [hxr, ↓reduceIte, hp_eq, hc'] at hstep
            have hm_eq : m.perm c' = p := hstep
            rw [hm_eq, hvp] at hx'
            exact absurd hx' (by decide)
          have hpr_not : ¬(extract = true ∧ p = root) := by
            rintro ⟨hex, hpr⟩
            have hvr := (hex_imp hex).2
            rw [hpr, hvr] at hvp
            exact absurd hvp (by decide)
          have hm_p : m.perm p = c' := by
            change (treeBubbleStep hTC root val allowRoot).perm p = c'
            rw [treeBubbleStep_val_eq_false hTC hvp, hc']
            rfl
          have hc'_val : val c' = true := (chosenChild?_spec hTC hc').2.2.2
          have hvp' : val' p = true := by
            simp only [val', hpr_not, ↓reduceIte, hm_p, hc'_val]
          have hnotp : ¬(val p = true ∧ val' p = false ∧ ¬(extract = true ∧ p = root)) := by
            simp [hvp]
          have hpsip : psi hTC root val' p ≤
              psi hTC root val p + if extract = true ∧ p ≠ root then 2 else 0 := by
            have hp_ineq := hpsi p
            dsimp only at hp_ineq
            change (psi hTC root val' p +
                if val p = true ∧ val' p = false ∧ ¬(extract = true ∧ p = root) then 2 else 0) ≤
              psi hTC root val p + if extract = true ∧ p ≠ root then 2 else 0 at hp_ineq
            simp only [hnotp, ↓reduceIte, add_zero] at hp_ineq
            exact hp_ineq
          have hpsi_val : psi hTC root val x = psi hTC root val p + 1 := by
            unfold psi
            rw [zerosAbove_ne hTC hxr, onesAbove_ne hTC hxr]
            change ((zerosAbove hTC root val p + if val p = false then 1 else 0 : ℕ) : ℤ) -
              ((onesAbove hTC root val p + if val p = true then 1 else 0 : ℕ) : ℤ) =
              psi hTC root val p + 1
            rw [hvp]; simp [psi]; omega
          have hpsi_val' : psi hTC root val' x = psi hTC root val' p - 1 := by
            unfold psi
            rw [zerosAbove_ne hTC hxr, onesAbove_ne hTC hxr]
            change ((zerosAbove hTC root val' p + if val' p = false then 1 else 0 : ℕ) : ℤ) -
              ((onesAbove hTC root val' p + if val' p = true then 1 else 0 : ℕ) : ℤ) =
              psi hTC root val' p - 1
            rw [hvp']; simp [psi]; omega
          have hle_x := le_phi_of_mem hTC (root := root) (cool := cool) hvx
          by_cases hex : extract = true
          · have hcool_f : cool = false := by
              cases hc : cool
              · rfl
              · exact absurd (hcool_imp hc) (by simp [hex])
            subst hcool_f
            have h1 : (if false = true then (1 : ℤ) else 0) = 0 := by simp
            have h2 : (if extract = true then (1 : ℤ) else 0) = 1 := by simp [hex]
            have h3 : (if extract = false ∧ false = false ∧ val root = false then (1 : ℤ) else 0) =
                0 := by simp [hex]
            have h4 : (if extract = true ∧ p ≠ root then (2 : ℤ) else 0) ≤ 2 := by
              split_ifs <;> norm_num
            rw [h1, sub_zero] at hle_x
            rw [h2, h3, sub_zero]
            omega
          · have hex_f : extract = false := by cases he : extract <;> simp_all
            have hp_if : (if extract = true ∧ p ≠ root then (2 : ℤ) else 0) = 0 := by simp [hex_f]
            have hg1 : (if extract = true then (1 : ℤ) else 0) = 0 := by simp [hex_f]
            rw [hp_if, add_zero] at hpsip
            rw [hg1, sub_zero]
            cases hc : cool
            · have hl : (if false = true then (1 : ℤ) else 0) = 0 := by simp
              rw [hc] at hle_x
              rw [hl, sub_zero] at hle_x
              by_cases hvr : val root = false
              · have h1 := phi_pos_of_root_false hTC hvr ⟨x, hvx⟩
                have hg2 : (if extract = false ∧ false = false ∧ val root = false
                    then (1 : ℤ) else 0) = 1 := by simp [hex_f, hvr]
                rw [hg2]
                omega
              · have hg2 : (if extract = false ∧ false = false ∧ val root = false
                    then (1 : ℤ) else 0) = 0 := by simp [hvr]
                rw [hg2, sub_zero]
                omega
            · have hg2 : (if extract = false ∧ true = false ∧ val root = false
                  then (1 : ℤ) else 0) = 0 := by simp
              rw [hc] at hle_x
              rw [hg2, sub_zero]
              omega
        · simp only [Bool.not_eq_false] at hvp
          have hchain : ∀ y : C, val y = true →
              (val root = true ∧ psi hTC root val y ≤ - (TC.vertexLength root y : ℤ)) ∨
              (∃ k : C, k ≠ root ∧ val k = true ∧ psi hTC root val y ≤ psi hTC root val k) := by
            intro y hy
            induction hdy : TC.vertexLength root y using Nat.strong_induction_on generalizing y with
            | ind d ihy =>
              by_cases hyr : y = root
              · subst hyr
                left
                refine ⟨hy, ?_⟩
                rw [psi, zerosAbove_root, onesAbove_root, ← hdy, vertexLength_self]
                simp
              · set py := hTC.treeParent root y
                have hpy_len : TC.vertexLength root py < d := by
                  rw [← hdy]
                  exact Nat.lt_of_succ_le (le_of_eq (hTC.vertexLength_treeParent_add_one hyr))
                by_cases hpyv : val py = false
                · right
                  exact ⟨y, hyr, hy, le_rfl⟩
                · simp only [Bool.not_eq_false] at hpyv
                  have hpsi_y : psi hTC root val y = psi hTC root val py - 1 := by
                    unfold psi
                    rw [zerosAbove_ne hTC hyr, onesAbove_ne hTC hyr]
                    change ((zerosAbove hTC root val py +
                        if val py = false then 1 else 0 : ℕ) : ℤ) -
                      ((onesAbove hTC root val py + if val py = true then 1 else 0 : ℕ) : ℤ) =
                      psi hTC root val py - 1
                    rw [hpyv]; simp [psi]; omega
                  rcases ihy (TC.vertexLength root py) hpy_len py hpyv rfl with
                    ⟨hvr, hle_py⟩ | ⟨k, hkr, hvk, hle_py⟩
                  · left
                    refine ⟨hvr, ?_⟩
                    have hlen_py := hTC.vertexLength_treeParent_add_one hyr
                    dsimp only [py] at hle_py hpsi_y ⊢
                    omega
                  · right
                    exact ⟨k, hkr, hvk, by omega⟩
          have hnotx : ¬(val x = true ∧ val' x = false ∧ ¬(extract = true ∧ x = root)) := by
            simp [val', hex_node, hx']
          have hpsix : psi hTC root val' x ≤
              psi hTC root val x + if extract = true ∧ x ≠ root then 2 else 0 := by
            have hx_ineq := hpsi x
            dsimp only at hx_ineq
            change (psi hTC root val' x +
                if val x = true ∧ val' x = false ∧ ¬(extract = true ∧ x = root) then 2 else 0) ≤
              psi hTC root val x + if extract = true ∧ x ≠ root then 2 else 0 at hx_ineq
            simp only [hnotx, ↓reduceIte, add_zero] at hx_ineq
            exact hx_ineq
          have hpsi_val : psi hTC root val x = psi hTC root val p - 1 := by
            unfold psi
            rw [zerosAbove_ne hTC hxr, onesAbove_ne hTC hxr]
            change ((zerosAbove hTC root val p + if val p = false then 1 else 0 : ℕ) : ℤ) -
              ((onesAbove hTC root val p + if val p = true then 1 else 0 : ℕ) : ℤ) =
              psi hTC root val p - 1
            rw [hvp]
            simp [psi]; omega
          rcases hchain p hvp with ⟨hvr, hle_p⟩ | ⟨k, _, hvk, hle_p⟩
          · have hlen_p : 0 ≤ (TC.vertexLength root p : ℤ) := Int.natCast_nonneg _
            dsimp only [m, p, val'] at hpsix hpsi_val hle_p hlen_p ⊢
            by_cases hex : extract = true
            · simp only [hex, hxr, ne_eq, not_false_eq_true, and_true, ↓reduceIte] at hpsix
              simp only [hex, Bool.true_eq_false, false_and, ↓reduceIte, sub_zero]
              omega
            · have hex_f : extract = false := by cases he : extract <;> simp_all
              simp only [hex_f, Bool.false_eq_true, false_and, ↓reduceIte, add_zero, sub_zero]
                at hpsix ⊢
              simp only [hvr, Bool.true_eq_false, and_false, ↓reduceIte, sub_zero]
              omega
          · have hle_k := le_phi_of_mem hTC (root := root) (cool := cool) hvk
            by_cases hex : extract = true
            · have hcool_f : cool = false := by
                cases hc : cool
                · rfl
                · exact absurd (hcool_imp hc) (by simp [hex])
              subst hcool_f
              have hl : (if false = true then (1 : ℤ) else 0) = 0 := by simp
              have h1 : (if extract = true ∧ x ≠ root then (2 : ℤ) else 0) = 2 := by simp [hex, hxr]
              have h2 : (if extract = true then (1 : ℤ) else 0) = 1 := by simp [hex]
              have h3 : (if extract = false ∧ false = false ∧ val root = false
                  then (1 : ℤ) else 0) = 0 := by simp [hex]
              rw [hl, sub_zero] at hle_k
              rw [h1] at hpsix
              rw [h2, h3, sub_zero]
              omega
            · have hex_f : extract = false := by cases he : extract <;> simp_all
              have hx_if : (if extract = true ∧ x ≠ root then (2 : ℤ) else 0) = 0 := by simp [hex_f]
              have hg1 : (if extract = true then (1 : ℤ) else 0) = 0 := by simp [hex_f]
              rw [hx_if, add_zero] at hpsix
              rw [hg1, sub_zero]
              cases hc : cool
              · have hl : (if false = true then (1 : ℤ) else 0) = 0 := by simp
                rw [hc] at hle_k
                rw [hl, sub_zero] at hle_k
                by_cases hvr : val root = false
                · have h1 := phi_pos_of_root_false hTC hvr ⟨k, hvk⟩
                  have hg2 : (if extract = false ∧ false = false ∧ val root = false
                      then (1 : ℤ) else 0) = 1 := by simp [hex_f, hvr]
                  rw [hg2]
                  omega
                · have hg2 : (if extract = false ∧ false = false ∧ val root = false
                      then (1 : ℤ) else 0) = 0 := by simp [hvr]
                  rw [hg2, sub_zero]
                  omega
              · have hg2 : (if extract = false ∧ true = false ∧ val root = false
                    then (1 : ℤ) else 0) = 0 := by simp
                rw [hc] at hle_k
                rw [hg2, sub_zero]
                omega
  constructor
  · unfold phi
    rw [Finset.sup_le_iff]
    intro x hx_mem
    have hx' : val' x = true := (Finset.mem_filter.mp hx_mem).2
    have hm := hmain x hx'
    change (psi hTC root val' x - if extract = true then 1 else 0).toNat ≤ phi hTC root val cool
    omega
  · intro hex_f hcool_f hvr ⟨x0, hx0⟩
    have hpos := phi_pos_of_root_false hTC hvr ⟨x0, hx0⟩
    have hsup : phi hTC root val' false ≤ phi hTC root val false - 1 := by
      unfold phi
      rw [Finset.sup_le_iff]
      intro x hx_mem
      have hx' : val' x = true := (Finset.mem_filter.mp hx_mem).2
      have hm := hmain x hx'
      simp only [hex_f, Bool.false_eq_true, ↓reduceIte, sub_zero, hcool_f, hvr, and_self] at hm
      change (psi hTC root val' x - if false = true then 1 else 0).toNat ≤
        phi hTC root val false - 1
      omega
    unfold phi at hpos hsup ⊢
    omega

end TreeBubble

end Papers.arxiv_2402_02403
