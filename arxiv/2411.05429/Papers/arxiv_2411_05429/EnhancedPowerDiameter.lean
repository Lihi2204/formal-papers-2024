module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Barbieri, Kamilla Rekvényi,
   "Elementary proofs of the diameter bounds for the power graphs", arXiv:2411.05429,
   https://arxiv.org/abs/2411.05429. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.PowerGraph.Clique

import Mathlib.GroupTheory.Perm.Fin

/-!
# Diameter Bound for the Complement of the Enhanced Power Graph

This module formalizes Section 2 (`Proof of \cref{thm:main}`) and Theorem 1
of Marco Barbieri and Kamilla Rekvényi, *Elementary proofs of the diameter bounds for the power
graphs* (`arXiv:2411.05429v1`, `main.tex`, lines 73–75 and 87–101),
showing that for every finite group `G`, the complement `(Group.enhancedPowerGraph G)ᶜ` restricted
to its non-isolated vertices (`Group.nonIsolatedEnhancedPowerGraphCompl G`) is preconnected (and
connected precisely when `G` is non-cyclic) with extended and finite diameter at most `3`.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Proof outline (`main.tex`, Section 2)

1. **Isometric bridge**: Walks between non-isolated vertices in `(Group.enhancedPowerGraph G)ᶜ`
   stay inside the non-isolated vertex subtype, giving exact equality of reachability and `edist`
   between `Group.nonIsolatedEnhancedPowerGraphCompl G` and `(Group.enhancedPowerGraph G)ᶜ`.
2. **Maximal-order element & maximum independent set (`main.tex:92`)**: Choose `g : G` of maximum
   order. By `Group.isMaximumIndepSet_enhancedPowerGraph_compl_zpowers_of_max_orderOf`, the cyclic
   subgroup `Subgroup.zpowers g` is a maximum independent set of `(Group.enhancedPowerGraph G)ᶜ`,
   so every element `h ∉ Subgroup.zpowers g` is adjacent to `g` in `(Group.enhancedPowerGraph G)ᶜ`
   and every isolated vertex of `(Group.enhancedPowerGraph G)ᶜ` lies in `Subgroup.zpowers g`.
3. **Maximal cyclic subgroup neighbors (`main.tex:94`)**: Every non-isolated power
   `u ∈ Subgroup.zpowers g` fails to lie in some maximal cyclic subgroup `Subgroup.zpowers h`,
   yielding a path `u ~ h ~ g` of length `2` in `(Group.enhancedPowerGraph G)ᶜ`.
4. **Preliminary diameter `≤ 4` (`main.tex:94–96`)**: Every non-isolated vertex has distance
   `≤ 2` to `g`, so `ediam ≤ 4`, and any pair at distance `> 3` consists of distinct powers
   of `g`.
5. **Ruling out distance `4` (`main.tex:96–101`)**: For two non-isolated powers `u, v` of `g` with
   maximal-cyclic-subgroup neighbors `h_a, h_b`, either `h_a ~ h_b` gives a path of length `3`, or
   `Subgroup.zpowers h_a = Subgroup.closure {h_a, h_b} = Subgroup.zpowers h_b`, so `u ~ h_b ~ v`
   has length `2`.
6. **Main theorem & non-vacuity (`main.tex:73–75`)**: Conclude `ediam ≤ 3`, `diam ≤ 3`,
   `Preconnected`, `Connected ↔ ¬ IsCyclic G`, and instantiate the theorem on
   `Equiv.Perm (Fin 3)`.

## Main declarations

- `Papers.arxiv_2411_05429.reachable_nonIsolatedEnhancedPowerGraphCompl_iff`
- `Papers.arxiv_2411_05429.edist_nonIsolatedEnhancedPowerGraphCompl_eq`
- `Papers.arxiv_2411_05429.exists_max_orderOf`
- `Papers.arxiv_2411_05429.enhancedPowerGraph_compl_adj_of_max_orderOf_of_notMem_zpowers`
- `Papers.arxiv_2411_05429.isMaximalCyclicSubgroup_zpowers_of_max_orderOf`
- `Papers.arxiv_2411_05429.isNonIsolatedInEnhancedPowerGraphCompl_of_max_orderOf`
- `Papers.arxiv_2411_05429.mem_zpowers_of_not_isNonIsolatedInEnhancedPowerGraphCompl`
- `Papers.arxiv_2411_05429.enhancedPowerGraph_compl_adj_of_isMaximalCyclicSubgroup_zpowers`
- `Papers.arxiv_2411_05429.exists_maximalCyclic_generator_adj_of_isNonIsolated`
- `Papers.arxiv_2411_05429.edist_le_two_enhancedPowerGraph_compl_max_orderOf`
- `Papers.arxiv_2411_05429.ediam_nonIsolatedEnhancedPowerGraphCompl_le_four`
- `Papers.arxiv_2411_05429.mem_zpowers_and_ne_of_three_lt_edist_enhancedPowerGraph_compl`
- `Papers.arxiv_2411_05429.zpowers_eq_of_isMaximalCyclicSubgroup_of_not_compl_adj`
- `Papers.arxiv_2411_05429.edist_le_three_of_mem_zpowers_enhancedPowerGraph_compl`
- `Papers.arxiv_2411_05429.ediam_nonIsolatedEnhancedPowerGraphCompl_le_three`
- `Papers.arxiv_2411_05429.diam_nonIsolatedEnhancedPowerGraphCompl_le_three`
- `Papers.arxiv_2411_05429.preconnected_nonIsolatedEnhancedPowerGraphCompl`
- `Papers.arxiv_2411_05429.connected_nonIsolatedEnhancedPowerGraphCompl`
- `Papers.arxiv_2411_05429.connected_nonIsolatedEnhancedPowerGraphCompl_iff`
- `Papers.arxiv_2411_05429.reachable_and_edist_le_three_enhancedPowerGraph_compl`
- `Papers.arxiv_2411_05429.connected_and_ediam_le_three_perm_fin_three`
-/

public section

namespace Papers.arxiv_2411_05429

/-! ### 1. Isometric Distance and Reachability Bridge -/

section IsometricBridge

private lemma nonIsolatedEnhancedPowerGraphCompl_adj_iff_compl_adj {G : Type*} [Group G]
    {x y : {g : G // Group.IsNonIsolatedInEnhancedPowerGraphCompl g}} :
    (Group.nonIsolatedEnhancedPowerGraphCompl G).Adj x y ↔
      ((Group.enhancedPowerGraph G)ᶜ).Adj x.1 y.1 := by
  rw [Group.nonIsolatedEnhancedPowerGraphCompl_adj, SimpleGraph.compl_adj,
    Group.enhancedPowerGraph_adj]
  exact and_congr_right fun hne ↦ by simp [hne]

private def nonIsolatedEnhancedPowerGraphComplToComplHom (G : Type*) [Group G] :
    Group.nonIsolatedEnhancedPowerGraphCompl G →g (Group.enhancedPowerGraph G)ᶜ where
  toFun := Subtype.val
  map_rel' := nonIsolatedEnhancedPowerGraphCompl_adj_iff_compl_adj.mp

private def liftWalkToNonIsolated {G : Type*} [Group G] :
    ∀ {u v : G}, ((Group.enhancedPowerGraph G)ᶜ).Walk u v →
      (hu : Group.IsNonIsolatedInEnhancedPowerGraphCompl u) →
      (hv : Group.IsNonIsolatedInEnhancedPowerGraphCompl v) →
      (Group.nonIsolatedEnhancedPowerGraphCompl G).Walk ⟨u, hu⟩ ⟨v, hv⟩
  | _, _, .nil, _, _ => .nil
  | _, _, .cons hadj q, _, hv =>
      have hw : Group.IsNonIsolatedInEnhancedPowerGraphCompl _ :=
        Group.isNonIsolatedInEnhancedPowerGraphCompl_def.mpr ⟨_, hadj.symm⟩
      .cons (nonIsolatedEnhancedPowerGraphCompl_adj_iff_compl_adj.mpr hadj)
        (liftWalkToNonIsolated q hw hv)

private lemma liftWalkToNonIsolated_length {G : Type*} [Group G] :
    ∀ {u v : G} (p : ((Group.enhancedPowerGraph G)ᶜ).Walk u v)
      (hu : Group.IsNonIsolatedInEnhancedPowerGraphCompl u)
      (hv : Group.IsNonIsolatedInEnhancedPowerGraphCompl v),
      (liftWalkToNonIsolated p hu hv).length = p.length
  | _, _, .nil, _, _ => rfl
  | _, _, .cons _ q, _, hv => congrArg Nat.succ (liftWalkToNonIsolated_length q _ hv)

/-- Two non-isolated vertices are reachable in `Group.nonIsolatedEnhancedPowerGraphCompl G` if and
only if their underlying elements are reachable in `(Group.enhancedPowerGraph G)ᶜ`. -/
theorem reachable_nonIsolatedEnhancedPowerGraphCompl_iff {G : Type*} [Group G]
    {x y : {g : G // Group.IsNonIsolatedInEnhancedPowerGraphCompl g}} :
    (Group.nonIsolatedEnhancedPowerGraphCompl G).Reachable x y ↔
      ((Group.enhancedPowerGraph G)ᶜ).Reachable x.1 y.1 := by
  refine ⟨fun h ↦ h.map (nonIsolatedEnhancedPowerGraphComplToComplHom G), fun h ↦ ?_⟩
  obtain ⟨p⟩ := h
  exact ⟨liftWalkToNonIsolated p x.2 y.2⟩

/-- The inclusion of `Group.nonIsolatedEnhancedPowerGraphCompl G` into
`(Group.enhancedPowerGraph G)ᶜ` is an isometry for extended graph distance `edist`. -/
theorem edist_nonIsolatedEnhancedPowerGraphCompl_eq {G : Type*} [Group G]
    {x y : {g : G // Group.IsNonIsolatedInEnhancedPowerGraphCompl g}} :
    (Group.nonIsolatedEnhancedPowerGraphCompl G).edist x y =
      ((Group.enhancedPowerGraph G)ᶜ).edist x.1 y.1 := by
  refine le_antisymm ?_ ((nonIsolatedEnhancedPowerGraphComplToComplHom G).edist_le x y)
  by_cases htop : ((Group.enhancedPowerGraph G)ᶜ).edist x.1 y.1 = ⊤
  · exact htop ▸ le_top
  · obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top htop
    have hle := SimpleGraph.edist_le (liftWalkToNonIsolated p x.2 y.2)
    rw [liftWalkToNonIsolated_length] at hle
    exact hle.trans_eq hp

end IsometricBridge

/-! ### 2. Maximal-Order Elements and Maximum Independent Sets -/

section MaximalOrder

/-- Every finite group admits an element of maximum order. -/
theorem exists_max_orderOf {G : Type*} [Group G] [Finite G] :
    ∃ g : G, ∀ x : G, orderOf x ≤ orderOf g := by
  let _ : Fintype G := Fintype.ofFinite G
  obtain ⟨g, -, hg⟩ :=
    Finset.exists_max_image (Finset.univ : Finset G) orderOf ⟨1, Finset.mem_univ 1⟩
  exact ⟨g, fun x ↦ hg x (Finset.mem_univ x)⟩

/-- If `g` has maximum order in a finite group `G`, then every element `h ∉ Subgroup.zpowers g` is
adjacent to `g` in `(Group.enhancedPowerGraph G)ᶜ`, because `Subgroup.zpowers g` is a maximum
independent set of `(Group.enhancedPowerGraph G)ᶜ`. -/
theorem enhancedPowerGraph_compl_adj_of_max_orderOf_of_notMem_zpowers {G : Type*} [Group G]
    [Finite G] {g h : G} (hg : ∀ x : G, orderOf x ≤ orderOf g) (hh : h ∉ Subgroup.zpowers g) :
    ((Group.enhancedPowerGraph G)ᶜ).Adj h g := by
  by_contra hnadj
  have hne : h ≠ g := fun hEq ↦ hh (hEq ▸ Subgroup.mem_zpowers g)
  have hadj_ep : (Group.enhancedPowerGraph G).Adj g h := by
    by_contra hnot
    exact hnadj (((Group.enhancedPowerGraph G).compl_adj h g).mpr ⟨hne, fun h' ↦ hnot h'.symm⟩)
  have hC_cyc : IsCyclic (Subgroup.closure ({g, h} : Set G)) :=
    (Group.enhancedPowerGraph_adj_iff_isCyclic_closure.mp hadj_ep).2
  let C : Subgroup G := Subgroup.closure ({g, h} : Set G)
  let s : Finset G := (Set.toFinite (Subgroup.zpowers g : Set G)).toFinset
  let t : Finset G := (Set.toFinite (C : Set G)).toFinset
  have ht_indep : ((Group.enhancedPowerGraph G)ᶜ).IsIndepSet (t : Set G) := by
    rw [Group.isIndepSet_enhancedPowerGraph_compl_iff_isCyclic_closure]
    have hcoe : (t : Set G) = (C : Set G) := (Set.toFinite (C : Set G)).coe_toFinset
    rw [hcoe, Subgroup.closure_eq]
    exact hC_cyc
  have hmax := Group.isMaximumIndepSet_enhancedPowerGraph_compl_zpowers_of_max_orderOf hg
  have hcard_le : t.card ≤ s.card := hmax.maximum t ht_indep
  have hg_mem_C : g ∈ C := Subgroup.subset_closure (by simp)
  have hh_mem_C : h ∈ C := Subgroup.subset_closure (by simp)
  have hsub : s ⊆ t := fun x hx ↦
    (Set.toFinite (C : Set G)).mem_toFinset.mpr
      ((Subgroup.zpowers_le.mpr hg_mem_C) ((Set.toFinite _).mem_toFinset.mp hx))
  have hh_mem_t : h ∈ t := (Set.toFinite (C : Set G)).mem_toFinset.mpr hh_mem_C
  have hh_notMem_s : h ∉ s := fun hs ↦ hh ((Set.toFinite _).mem_toFinset.mp hs)
  have hssub : s ⊂ t := Finset.ssubset_iff_subset_ne.mpr
    ⟨hsub, fun hEq ↦ hh_notMem_s (hEq ▸ hh_mem_t)⟩
  exact Nat.not_lt_of_ge hcard_le (Finset.card_lt_card hssub)

/-- In a finite group `G`, the cyclic subgroup generated by an element `g` of maximum order is a
maximal cyclic subgroup of `G`. -/
theorem isMaximalCyclicSubgroup_zpowers_of_max_orderOf {G : Type*} [Group G] [Finite G] {g : G}
    (hg : ∀ x : G, orderOf x ≤ orderOf g) :
    Group.IsMaximalCyclicSubgroup (Subgroup.zpowers g) := by
  refine Group.isMaximalCyclicSubgroup_iff.mpr
    ⟨Subgroup.isCyclic_zpowers g, fun K hK hle ↦ le_antisymm hle fun h hhK ↦ ?_⟩
  by_contra hh
  have hadj := enhancedPowerGraph_compl_adj_of_max_orderOf_of_notMem_zpowers hg hh
  have hcliq := Group.isClique_enhancedPowerGraph_of_isCyclic hK
  exact (((Group.enhancedPowerGraph G).compl_adj h g).mp hadj).2
    (hcliq hhK (hle (Subgroup.mem_zpowers g)) hadj.ne)

/-- In a non-cyclic finite group `G`, every element of maximum order is non-isolated in
`(Group.enhancedPowerGraph G)ᶜ`. -/
theorem isNonIsolatedInEnhancedPowerGraphCompl_of_max_orderOf {G : Type*} [Group G] [Finite G]
    {g : G} (hncyc : ¬ IsCyclic G) (hg : ∀ x : G, orderOf x ≤ orderOf g) :
    Group.IsNonIsolatedInEnhancedPowerGraphCompl g := by
  have hex : ∃ h : G, h ∉ Subgroup.zpowers g := by
    by_contra hall
    push Not at hall
    exact hncyc ⟨g, fun x ↦ Subgroup.mem_zpowers_iff.mp (hall x)⟩
  obtain ⟨h, hh⟩ := hex
  exact Group.isNonIsolatedInEnhancedPowerGraphCompl_def.mpr
    ⟨h, (enhancedPowerGraph_compl_adj_of_max_orderOf_of_notMem_zpowers hg hh).symm⟩

/-- In a finite group `G`, every isolated vertex of `(Group.enhancedPowerGraph G)ᶜ` belongs to
the cyclic subgroup generated by any element of maximum order. -/
theorem mem_zpowers_of_not_isNonIsolatedInEnhancedPowerGraphCompl {G : Type*} [Group G] [Finite G]
    {g u : G} (hg : ∀ x : G, orderOf x ≤ orderOf g)
    (hu : ¬ Group.IsNonIsolatedInEnhancedPowerGraphCompl u) :
    u ∈ Subgroup.zpowers g := by
  by_contra hu_notMem
  exact hu (Group.isNonIsolatedInEnhancedPowerGraphCompl_def.mpr
    ⟨g, enhancedPowerGraph_compl_adj_of_max_orderOf_of_notMem_zpowers hg hu_notMem⟩)

end MaximalOrder

/-! ### 3. Neighbors of Non-Isolated Powers via Maximal Cyclic Subgroups -/

section MaximalCyclicNeighbors

/-- If `Subgroup.zpowers c` is a maximal cyclic subgroup of `G` and `u ∉ Subgroup.zpowers c`, then
`u` and `c` are adjacent in `(Group.enhancedPowerGraph G)ᶜ`. -/
theorem enhancedPowerGraph_compl_adj_of_isMaximalCyclicSubgroup_zpowers {G : Type*} [Group G]
    {c u : G} (hc : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers c))
    (hu : u ∉ Subgroup.zpowers c) :
    ((Group.enhancedPowerGraph G)ᶜ).Adj u c :=
  ((Group.enhancedPowerGraph G).compl_adj u c).mpr
    ⟨fun hEq ↦ hu (hEq ▸ Subgroup.mem_zpowers c),
      fun hadj ↦ hu (Group.mem_zpowers_of_isMaximalCyclicSubgroup_of_enhancedPowerGraph_adj
        hc hadj.symm)⟩

/-- For an element `g` of maximum order in a finite group `G`, every non-isolated vertex
`u ∈ Subgroup.zpowers g` is adjacent in `(Group.enhancedPowerGraph G)ᶜ` to a generator `h` of a
maximal cyclic subgroup avoiding `u`, with `h ∉ Subgroup.zpowers g` and `h` adjacent to `g`. -/
theorem exists_maximalCyclic_generator_adj_of_isNonIsolated {G : Type*} [Group G] [Finite G]
    {g u : G} (hg : ∀ x : G, orderOf x ≤ orderOf g) (hu_pow : u ∈ Subgroup.zpowers g)
    (hu_ni : Group.IsNonIsolatedInEnhancedPowerGraphCompl u) :
    ∃ h : G, Group.IsMaximalCyclicSubgroup (Subgroup.zpowers h) ∧
      u ∉ Subgroup.zpowers h ∧ ((Group.enhancedPowerGraph G)ᶜ).Adj u h ∧
      h ∉ Subgroup.zpowers g ∧ ((Group.enhancedPowerGraph G)ᶜ).Adj h g := by
  have hu_notCyc : u ∉ Group.cyc G :=
    Group.isNonIsolatedInEnhancedPowerGraphCompl_iff_notMem_cyc.mp hu_ni
  rw [Group.mem_cyc_iff_forall_isMaximalCyclicSubgroup] at hu_notCyc
  push Not at hu_notCyc
  obtain ⟨C, hC_max, hu_notC⟩ := hu_notCyc
  obtain ⟨h, hh_eq⟩ := C.isCyclic_iff_exists_zpowers_eq.mp hC_max.isCyclic
  rw [← hh_eq] at hC_max hu_notC
  have hadj_uh : ((Group.enhancedPowerGraph G)ᶜ).Adj u h :=
    enhancedPowerGraph_compl_adj_of_isMaximalCyclicSubgroup_zpowers hC_max hu_notC
  have hh_notMem : h ∉ Subgroup.zpowers g := fun hhg ↦ by
    have hEq : Subgroup.zpowers h = Subgroup.zpowers g :=
      hC_max.eq_of_le (Subgroup.isCyclic_zpowers g) (Subgroup.zpowers_le.mpr hhg)
    exact hu_notC (hEq ▸ hu_pow)
  have hadj_hg : ((Group.enhancedPowerGraph G)ᶜ).Adj h g :=
    enhancedPowerGraph_compl_adj_of_max_orderOf_of_notMem_zpowers hg hh_notMem
  exact ⟨h, hC_max, hu_notC, hadj_uh, hh_notMem, hadj_hg⟩

end MaximalCyclicNeighbors

/-! ### 4. Preliminary Diameter Bound `≤ 4` and Distance `> 3` Characterization -/

section PreliminaryBound

/-- In a finite group `G`, every non-isolated vertex `u` of `(Group.enhancedPowerGraph G)ᶜ` lies
at extended distance at most `2` from any element `g` of maximum order. -/
theorem edist_le_two_enhancedPowerGraph_compl_max_orderOf {G : Type*} [Group G] [Finite G]
    {g u : G} (hg : ∀ x : G, orderOf x ≤ orderOf g)
    (hu : Group.IsNonIsolatedInEnhancedPowerGraphCompl u) :
    ((Group.enhancedPowerGraph G)ᶜ).edist u g ≤ 2 := by
  by_cases hu_pow : u ∈ Subgroup.zpowers g
  · obtain ⟨h, -, -, hadj_uh, -, hadj_hg⟩ :=
      exists_maximalCyclic_generator_adj_of_isNonIsolated hg hu_pow hu
    exact SimpleGraph.edist_le (.cons hadj_uh (.cons hadj_hg .nil))
  · have hadj : ((Group.enhancedPowerGraph G)ᶜ).Adj u g :=
      enhancedPowerGraph_compl_adj_of_max_orderOf_of_notMem_zpowers hg hu_pow
    exact (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le.trans (by decide)

/-- In a finite group `G`, the extended diameter of `Group.nonIsolatedEnhancedPowerGraphCompl G`
is at most `4`. -/
theorem ediam_nonIsolatedEnhancedPowerGraphCompl_le_four {G : Type*} [Group G] [Finite G] :
    (Group.nonIsolatedEnhancedPowerGraphCompl G).ediam ≤ 4 := by
  refine SimpleGraph.ediam_le_of_edist_le fun x y ↦ ?_
  rw [edist_nonIsolatedEnhancedPowerGraphCompl_eq]
  obtain ⟨g, hg⟩ := exists_max_orderOf (G := G)
  have hx : ((Group.enhancedPowerGraph G)ᶜ).edist x.1 g ≤ 2 :=
    edist_le_two_enhancedPowerGraph_compl_max_orderOf hg x.2
  have hy : ((Group.enhancedPowerGraph G)ᶜ).edist g y.1 ≤ 2 := by
    rw [SimpleGraph.edist_comm]
    exact edist_le_two_enhancedPowerGraph_compl_max_orderOf hg y.2
  exact SimpleGraph.edist_triangle.trans ((add_le_add hx hy).trans (by decide))

/-- In a finite group `G` with maximal-order element `g`, any two non-isolated vertices of
`(Group.enhancedPowerGraph G)ᶜ` at extended distance strictly greater than `3` are distinct
elements of `Subgroup.zpowers g`. -/
theorem mem_zpowers_and_ne_of_three_lt_edist_enhancedPowerGraph_compl {G : Type*} [Group G]
    [Finite G] {g u v : G} (hg : ∀ x : G, orderOf x ≤ orderOf g)
    (hu : Group.IsNonIsolatedInEnhancedPowerGraphCompl u)
    (hv : Group.IsNonIsolatedInEnhancedPowerGraphCompl v)
    (hdist : 3 < ((Group.enhancedPowerGraph G)ᶜ).edist u v) :
    u ≠ v ∧ u ∈ Subgroup.zpowers g ∧ v ∈ Subgroup.zpowers g := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    rw [SimpleGraph.edist_self] at hdist
    exact absurd hdist (by decide)
  · by_contra hu_notMem
    have hug : ((Group.enhancedPowerGraph G)ᶜ).edist u g = 1 :=
      SimpleGraph.edist_eq_one_iff_adj.mpr
        (enhancedPowerGraph_compl_adj_of_max_orderOf_of_notMem_zpowers hg hu_notMem)
    have hgv : ((Group.enhancedPowerGraph G)ᶜ).edist g v ≤ 2 := by
      rw [SimpleGraph.edist_comm]
      exact edist_le_two_enhancedPowerGraph_compl_max_orderOf hg hv
    have hle : ((Group.enhancedPowerGraph G)ᶜ).edist u v ≤ 3 :=
      SimpleGraph.edist_triangle.trans ((add_le_add hug.le hgv).trans (by decide))
    exact not_lt_of_ge hle hdist
  · by_contra hv_notMem
    have hug : ((Group.enhancedPowerGraph G)ᶜ).edist u g ≤ 2 :=
      edist_le_two_enhancedPowerGraph_compl_max_orderOf hg hu
    have hgv : ((Group.enhancedPowerGraph G)ᶜ).edist g v = 1 := by
      rw [SimpleGraph.edist_comm]
      exact SimpleGraph.edist_eq_one_iff_adj.mpr
        (enhancedPowerGraph_compl_adj_of_max_orderOf_of_notMem_zpowers hg hv_notMem)
    have hle : ((Group.enhancedPowerGraph G)ᶜ).edist u v ≤ 3 :=
      SimpleGraph.edist_triangle.trans ((add_le_add hug hgv.le).trans (by decide))
    exact not_lt_of_ge hle hdist

end PreliminaryBound

/-! ### 5. Ruling Out Distance `4` Between Powers of a Maximal-Order Element -/

section DistanceFourElimination

/-- If `Subgroup.zpowers a` and `Subgroup.zpowers b` are maximal cyclic subgroups of `G` whose
generators `a` and `b` are non-adjacent in `(Group.enhancedPowerGraph G)ᶜ`, then both subgroups
coincide with `Subgroup.closure {a, b}`, and in particular
`Subgroup.zpowers a = Subgroup.zpowers b`. -/
theorem zpowers_eq_of_isMaximalCyclicSubgroup_of_not_compl_adj {G : Type*} [Group G] {a b : G}
    (ha : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers a))
    (hb : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers b))
    (hnadj : ¬ ((Group.enhancedPowerGraph G)ᶜ).Adj a b) :
    Subgroup.zpowers a = Subgroup.closure ({a, b} : Set G) ∧
      Subgroup.zpowers b = Subgroup.closure ({a, b} : Set G) := by
  have hcyc : IsCyclic (Subgroup.closure ({a, b} : Set G)) := by
    by_cases hEq : a = b
    · subst hEq
      have hpair : ({a, a} : Set G) = {a} := Set.pair_eq_singleton a
      rw [hpair, ← Subgroup.zpowers_eq_closure]
      exact Subgroup.isCyclic_zpowers a
    · have hadj_ep : (Group.enhancedPowerGraph G).Adj a b := by
        by_contra hnot
        exact hnadj (((Group.enhancedPowerGraph G).compl_adj a b).mpr ⟨hEq, hnot⟩)
      exact (Group.enhancedPowerGraph_adj_iff_isCyclic_closure.mp hadj_ep).2
  have ha_le : Subgroup.zpowers a ≤ Subgroup.closure ({a, b} : Set G) :=
    Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))
  have hb_le : Subgroup.zpowers b ≤ Subgroup.closure ({a, b} : Set G) :=
    Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))
  exact ⟨ha.eq_of_le hcyc ha_le, hb.eq_of_le hcyc hb_le⟩

/-- In a finite group `G` with maximal-order element `g`, any two non-isolated powers
`u, v ∈ Subgroup.zpowers g` lie at extended distance at most `3` in
`(Group.enhancedPowerGraph G)ᶜ`. -/
theorem edist_le_three_of_mem_zpowers_enhancedPowerGraph_compl {G : Type*} [Group G] [Finite G]
    {g u v : G} (hg : ∀ x : G, orderOf x ≤ orderOf g)
    (hu_pow : u ∈ Subgroup.zpowers g) (hv_pow : v ∈ Subgroup.zpowers g)
    (hu_ni : Group.IsNonIsolatedInEnhancedPowerGraphCompl u)
    (hv_ni : Group.IsNonIsolatedInEnhancedPowerGraphCompl v) :
    ((Group.enhancedPowerGraph G)ᶜ).edist u v ≤ 3 := by
  obtain ⟨ha, hha_max, hua_notMem, hadj_ua, -, -⟩ :=
    exists_maximalCyclic_generator_adj_of_isNonIsolated hg hu_pow hu_ni
  obtain ⟨hb, hhb_max, -, hadj_vb, -, -⟩ :=
    exists_maximalCyclic_generator_adj_of_isNonIsolated hg hv_pow hv_ni
  by_cases hab : ((Group.enhancedPowerGraph G)ᶜ).Adj ha hb
  · exact SimpleGraph.edist_le (.cons hadj_ua (.cons hab (.cons hadj_vb.symm .nil)))
  · obtain ⟨ha_eq, hb_eq⟩ :=
      zpowers_eq_of_isMaximalCyclicSubgroup_of_not_compl_adj hha_max hhb_max hab
    have hub_notMem : u ∉ Subgroup.zpowers hb := by
      rwa [hb_eq, ← ha_eq]
    have hadj_ub : ((Group.enhancedPowerGraph G)ᶜ).Adj u hb :=
      enhancedPowerGraph_compl_adj_of_isMaximalCyclicSubgroup_zpowers hhb_max hub_notMem
    have hle2 : ((Group.enhancedPowerGraph G)ᶜ).edist u v ≤ 2 :=
      SimpleGraph.edist_le (.cons hadj_ub (.cons hadj_vb.symm .nil))
    exact hle2.trans (by decide)

end DistanceFourElimination

/-! ### 6. Main Diameter Bound, Connectedness, and Non-Vacuity Witness -/

section MainTheorem

/-- For every finite group `G`, the complement of the enhanced power graph restricted to its
non-isolated vertices has extended diameter at most `3`. -/
theorem ediam_nonIsolatedEnhancedPowerGraphCompl_le_three {G : Type*} [Group G] [Finite G] :
    (Group.nonIsolatedEnhancedPowerGraphCompl G).ediam ≤ 3 := by
  refine SimpleGraph.ediam_le_of_edist_le fun x y ↦ ?_
  rw [edist_nonIsolatedEnhancedPowerGraphCompl_eq]
  obtain ⟨g, hg⟩ := exists_max_orderOf (G := G)
  by_contra hlt
  push Not at hlt
  obtain ⟨-, hx_pow, hy_pow⟩ :=
    mem_zpowers_and_ne_of_three_lt_edist_enhancedPowerGraph_compl hg x.2 y.2 hlt
  exact not_lt_of_ge
    (edist_le_three_of_mem_zpowers_enhancedPowerGraph_compl hg hx_pow hy_pow x.2 y.2) hlt

/-- For every finite group `G`, the complement of the enhanced power graph restricted to its
non-isolated vertices has finite diameter at most `3`. -/
theorem diam_nonIsolatedEnhancedPowerGraphCompl_le_three {G : Type*} [Group G] [Finite G] :
    (Group.nonIsolatedEnhancedPowerGraphCompl G).diam ≤ 3 := by
  have hediam : (Group.nonIsolatedEnhancedPowerGraphCompl G).ediam ≤ 3 :=
    ediam_nonIsolatedEnhancedPowerGraphCompl_le_three
  have hne_top : (Group.nonIsolatedEnhancedPowerGraphCompl G).ediam ≠ ⊤ :=
    ne_top_of_le_ne_top (by decide) hediam
  have hcast : ((Group.nonIsolatedEnhancedPowerGraphCompl G).diam : ℕ∞) =
      (Group.nonIsolatedEnhancedPowerGraphCompl G).ediam :=
    SimpleGraph.natCast_diam_eq_ediam_iff.mpr hne_top
  exact Nat.cast_le.mp (hcast.le.trans hediam)

/-- For every finite group `G`, `Group.nonIsolatedEnhancedPowerGraphCompl G` is preconnected. -/
theorem preconnected_nonIsolatedEnhancedPowerGraphCompl {G : Type*} [Group G] [Finite G] :
    (Group.nonIsolatedEnhancedPowerGraphCompl G).Preconnected :=
  SimpleGraph.preconnected_of_ediam_ne_top
    (ne_top_of_le_ne_top (by decide) (ediam_nonIsolatedEnhancedPowerGraphCompl_le_three (G := G)))

/-- For every non-cyclic finite group `G`, `Group.nonIsolatedEnhancedPowerGraphCompl G` is
connected. -/
theorem connected_nonIsolatedEnhancedPowerGraphCompl {G : Type*} [Group G] [Finite G]
    (hncyc : ¬ IsCyclic G) :
    (Group.nonIsolatedEnhancedPowerGraphCompl G).Connected := by
  have : Nonempty {g : G // Group.IsNonIsolatedInEnhancedPowerGraphCompl g} :=
    Group.nonempty_nonIsolatedEnhancedPowerGraphCompl_iff.mpr hncyc
  exact SimpleGraph.connected_of_ediam_ne_top
    (ne_top_of_le_ne_top (by decide) (ediam_nonIsolatedEnhancedPowerGraphCompl_le_three (G := G)))

/-- For a finite group `G`, `Group.nonIsolatedEnhancedPowerGraphCompl G` is connected if and only
if `G` is not cyclic. -/
theorem connected_nonIsolatedEnhancedPowerGraphCompl_iff {G : Type*} [Group G] [Finite G] :
    (Group.nonIsolatedEnhancedPowerGraphCompl G).Connected ↔ ¬ IsCyclic G :=
  ⟨fun hconn ↦ Group.nonempty_nonIsolatedEnhancedPowerGraphCompl_iff.mp hconn.nonempty,
    connected_nonIsolatedEnhancedPowerGraphCompl⟩

/-- Any two non-isolated vertices of `(Group.enhancedPowerGraph G)ᶜ` in a finite group `G` are
reachable from one another at extended distance at most `3`. -/
theorem reachable_and_edist_le_three_enhancedPowerGraph_compl {G : Type*} [Group G] [Finite G]
    {u v : G} (hu : Group.IsNonIsolatedInEnhancedPowerGraphCompl u)
    (hv : Group.IsNonIsolatedInEnhancedPowerGraphCompl v) :
    ((Group.enhancedPowerGraph G)ᶜ).Reachable u v ∧
      ((Group.enhancedPowerGraph G)ᶜ).edist u v ≤ 3 := by
  let x : {g : G // Group.IsNonIsolatedInEnhancedPowerGraphCompl g} := ⟨u, hu⟩
  let y : {g : G // Group.IsNonIsolatedInEnhancedPowerGraphCompl g} := ⟨v, hv⟩
  refine ⟨reachable_nonIsolatedEnhancedPowerGraphCompl_iff.mp
      (preconnected_nonIsolatedEnhancedPowerGraphCompl x y), ?_⟩
  rw [← edist_nonIsolatedEnhancedPowerGraphCompl_eq (x := x) (y := y)]
  exact SimpleGraph.edist_le_ediam.trans ediam_nonIsolatedEnhancedPowerGraphCompl_le_three

/-- Concrete non-vacuity witness on the symmetric group `Equiv.Perm (Fin 3)`: it is non-cyclic,
and `Group.nonIsolatedEnhancedPowerGraphCompl (Equiv.Perm (Fin 3))` is connected of extended
diameter at most `3`. -/
theorem connected_and_ediam_le_three_perm_fin_three :
    ¬ IsCyclic (Equiv.Perm (Fin 3)) ∧
      (Group.nonIsolatedEnhancedPowerGraphCompl (Equiv.Perm (Fin 3))).Connected ∧
      (Group.nonIsolatedEnhancedPowerGraphCompl (Equiv.Perm (Fin 3))).ediam ≤ 3 := by
  have hncyc : ¬ IsCyclic (Equiv.Perm (Fin 3)) := by
    intro hcyc
    obtain ⟨g, hg⟩ := hcyc.exists_generator
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    obtain ⟨a, ha⟩ := hg σ
    obtain ⟨b, hb⟩ := hg τ
    have hcomm : σ * τ = τ * σ := by
      rw [← ha, ← hb]
      exact Commute.zpow_zpow_self g a b
    have h0 : (σ * τ) 0 = (τ * σ) 0 := congrArg (fun f ↦ f 0) hcomm
    exact absurd h0 (by decide)
  exact ⟨hncyc, connected_nonIsolatedEnhancedPowerGraphCompl hncyc,
    ediam_nonIsolatedEnhancedPowerGraphCompl_le_three⟩

end MainTheorem

end Papers.arxiv_2411_05429
