module

/- Source paper attribution (adapted work):
Title: A novel splitting strategy to accelerate solving generalized eigenvalue problem from
  Kohn--Sham density functional theory
Authors: Yang Kuang, Guanghui Hu
Source: arXiv:2411.04661 (2024-11-07), https://arxiv.org/abs/2411.04661v1
Copyright: Copyright (c) 2024 Yang Kuang, Guanghui Hu
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2411_04661.Defs
public import PaperLib.NumericalAnalysis.FiniteElement.AdaptiveMarking
public import Mathlib.Topology.Continuous

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.OfFn
import Mathlib.Topology.Algebra.Order.Field

/-!
# Hierarchical Geometry Tree, Multi-Mesh Splitting Factor, and Conforming Closure Bases

This module formalizes the multi-mesh adaptive finite element data structures and conforming
closure spaces of Yang Kuang and Guanghui Hu (`arXiv:2411.04661v1`, Section 3.2 and Section 4):

1. **Hierarchical Geometry Tree (HGT) / Octree trichotomy**: addresses `OctreeNode := List (Fin 8)`
   from the root tetrahedron $\mathcal{T}_0$, ancestor/descendant order (`IsOctreeAncestor`,
   `IsStrictOctreeAncestor`), disjointness (`NoOctreeOverlap`), and the exact mutually exclusive
   trichotomy between equal, belonging-to, and no-overlap nodes.
2. **Adaptive leaf-cut meshes & refinement**: prefix-free complete leaf cuts (`IsPrefixFree`,
   `IsCompleteLeafCut`), the root mesh `{[]}`, the 8-element uniform refinement, local octree
   refinement replacing a leaf by its 8 children (with cardinality increment $+7$ and
   `FiniteElement.IsConformingRefinementStep`), exact octree volume conservation
   $\sum_{u \in \mathcal{T}} 8^{-|u|} = 1$, and lossless sub-element quadrature decomposition.
3. **Merged leaf-cut mesh & splitting factor**: pairwise and multi-group octree leaf-cut merging
   (`mergeTwoLeafCuts`, `mergedLeafCut`) and the splitting factor
   $\mathrm{sf} = \#\mathcal{T}_{\mathrm{KS},\mathrm{merged}} /
   \sum_k \#\mathcal{T}_{\mathrm{KS},k}$,
   proving $1/n_{\mathrm{grp}} \le \mathrm{sf} \le 1$ together with exact equality
   characterizations.
4. **Twin-tetrahedron & four-tetrahedron $C^0$ closure bases**: piecewise-affine nodal basis
   functions on the 5-node twin-tetrahedron (`twinTetBasis`) and 7-node four-tetrahedron
   (`fourTetBasis`), proving global continuity ($C^0$-conformity across internal hanging-node
   closure faces), Kronecker-delta interpolation, partition of unity, nonnegativity, and
   sub-tetrahedron support localization.

## Main declarations

* `OctreeNode`, `octreeRoot`, `octreeChild`, `IsOctreeAncestor`, `IsStrictOctreeAncestor`,
  `NoOctreeOverlap`, `octreeNode_trichotomy`, `octreeNode_trichotomy_exclusive`.
* `IsPrefixFree`, `IsCompleteLeafCut`, `isCompleteLeafCut_singleton_root`, `uniformChildCut`,
  `uniformLevelOneCut`, `isCompleteLeafCut_uniformLevelOneCut`, `localRefineLeaf`,
  `localRefineLeaf_card`, `isCompleteLeafCut_localRefineLeaf`,
  `isConformingRefinementStep_localRefineLeaf`.
* `descendantsIn`, `sum_descendantsIn_octree_volume`, `sum_octree_volume_eq_one`.
* `mergeTwoLeafCuts`, `isCompleteLeafCut_mergeTwoLeafCuts`, `mergedLeafCut`,
  `isCompleteLeafCut_mergedLeafCut`, `splittingFactor`, `one_div_le_splittingFactor`,
  `splittingFactor_le_one`, `splittingFactor_eq_one_iff`, `splittingFactor_eq_one_iff_noOverlap`,
  `splittingFactor_eq_one_div_iff`.
* `twinTetNode`, `twinTetBasis`, `continuous_twinTetBasis`, `twinTetBasis_node`,
  `sum_twinTetBasis`, `twinTetBasis_nonneg`, `twinTetBasis_two_eq_zero_of_le`,
  `twinTetBasis_one_eq_zero_of_le`.
* `fourTetNode`, `fourTetBasis`, `continuous_fourTetBasis`, `fourTetBasis_node`,
  `sum_fourTetBasis`, `fourTetBasis_nonneg`, and sub-tetrahedron support localization theorems.

## Source correspondence

* Section 3.2 (`fig:tet`, `fig:octree`): `OctreeNode`, `octreeRoot`, `octreeChild`,
  `IsPrefixFree`, `IsCompleteLeafCut`, `isCompleteLeafCut_singleton_root`, `uniformLevelOneCut`,
  `localRefineLeaf`, `isConformingRefinementStep_localRefineLeaf`.
* Section 3.2 (`fig:twin-tet`, lines 442--474): `twinTetNode`, `twinTetBasis`, `fourTetNode`,
  `fourTetBasis`, and their continuity, interpolation, partition-of-unity, and support theorems.
* Section 3.2 (line 476 & `eq:har-cal`): `octreeNode_trichotomy`,
  `octreeNode_trichotomy_exclusive`, `descendantsIn`, `sum_descendantsIn_octree_volume`,
  `sum_octree_volume_eq_one`.
* Section 4 (`eq:split-factor`, line 755): `mergeTwoLeafCuts`, `mergedLeafCut`,
  `splittingFactor`, `one_div_le_splittingFactor`, `splittingFactor_le_one`,
  `splittingFactor_eq_one_iff`, `splittingFactor_eq_one_div_iff`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2411_04661

/-! ### 1. Hierarchical Geometry Tree (HGT) / Octree Nodes and Trichotomy -/

/-- Octree address of a sub-tetrahedron obtained by repeated midpoint refinement from the root
tetrahedron $\mathcal{T}_0 = []$, where each step selects one of the 8 child sub-tetrahedra. -/
abbrev OctreeNode := List (Fin 8)

private lemma prefix_antisymm {u v : OctreeNode} (huv : u <+: v) (hvu : v <+: u) : u = v := by
  rcases huv with ⟨t₁, rfl⟩
  rcases hvu with ⟨t₂, ht₂⟩
  have ht1 : t₁ = [] := List.length_eq_zero_iff.mp (by
    have := congrArg List.length ht₂
    simp only [List.length_append] at this
    omega)
  simp [ht1]

private lemma prefix_of_append_eq_of_le_length {u₁ u₂ t₁ t₂ : OctreeNode}
    (heq : u₁ ++ t₁ = u₂ ++ t₂) (hle : u₁.length ≤ u₂.length) : u₁ <+: u₂ := by
  have htake : (u₁ ++ t₁).take u₁.length = (u₂ ++ t₂).take u₁.length :=
    congrArg (List.take u₁.length) heq
  rw [List.take_left, List.take_append_of_le_length hle] at htake
  refine ⟨u₂.drop u₁.length, ?_⟩
  nth_rw 1 [htake]
  exact List.take_append_drop u₁.length u₂

/-- Address of the root tetrahedron $\mathcal{T}_0$. -/
@[expose] def octreeRoot : OctreeNode := []

/-- Unfolding equation for `octreeRoot`. -/
theorem octreeRoot_def : octreeRoot = [] := rfl

/-- Address of the `c`-th midpoint-refined child sub-tetrahedron of `u`. -/
@[expose] def octreeChild (u : OctreeNode) (c : Fin 8) : OctreeNode := u ++ [c]

/-- Unfolding equation for `octreeChild`. -/
theorem octreeChild_def (u : OctreeNode) (c : Fin 8) : octreeChild u c = u ++ [c] := rfl

@[simp]
theorem octreeChild_length (u : OctreeNode) (c : Fin 8) :
    (octreeChild u c).length = u.length + 1 := by
  simp [octreeChild_def]

theorem octreeChild_injective {u₁ u₂ : OctreeNode} {c₁ c₂ : Fin 8}
    (h : octreeChild u₁ c₁ = octreeChild u₂ c₂) : u₁ = u₂ ∧ c₁ = c₂ := by
  simp only [octreeChild_def] at h
  have hlen : u₁.length = u₂.length := by
    have := congrArg List.length h
    simp at this
    omega
  obtain ⟨hu, hc⟩ := List.append_inj h hlen
  exact ⟨hu, (List.cons.inj hc).1⟩

/-- Weak ancestor ("belonging-to") relation on HGT octree nodes: `u` is a prefix of `v`. -/
@[expose] def IsOctreeAncestor (u v : OctreeNode) : Prop := u <+: v

@[simp]
theorem isOctreeAncestor_iff (u v : OctreeNode) : IsOctreeAncestor u v ↔ u <+: v := Iff.rfl

theorem isOctreeAncestor_refl (u : OctreeNode) : IsOctreeAncestor u u := List.prefix_refl u

theorem isOctreeAncestor_trans {u v w : OctreeNode}
    (huv : IsOctreeAncestor u v) (hvw : IsOctreeAncestor v w) : IsOctreeAncestor u w :=
  huv.trans hvw

theorem isOctreeAncestor_antisymm {u v : OctreeNode}
    (huv : IsOctreeAncestor u v) (hvu : IsOctreeAncestor v u) : u = v :=
  prefix_antisymm huv hvu

theorem isOctreeAncestor_octreeChild (u : OctreeNode) (c : Fin 8) :
    IsOctreeAncestor u (octreeChild u c) :=
  ⟨[c], rfl⟩

/-- Strict ancestor relation on HGT octree nodes: `u` is a proper prefix of `v`. -/
@[expose] def IsStrictOctreeAncestor (u v : OctreeNode) : Prop := u <+: v ∧ u ≠ v

@[simp]
theorem isStrictOctreeAncestor_iff (u v : OctreeNode) :
    IsStrictOctreeAncestor u v ↔ u <+: v ∧ u ≠ v := Iff.rfl

theorem isStrictOctreeAncestor_irrefl (u : OctreeNode) : ¬IsStrictOctreeAncestor u u :=
  fun h ↦ h.2 rfl

theorem isStrictOctreeAncestor_asymm {u v : OctreeNode}
    (h : IsStrictOctreeAncestor u v) : ¬IsStrictOctreeAncestor v u :=
  fun h' ↦ h.2 (prefix_antisymm h.1 h'.1)

theorem isStrictOctreeAncestor_trans {u v w : OctreeNode}
    (huv : IsStrictOctreeAncestor u v) (hvw : IsStrictOctreeAncestor v w) :
    IsStrictOctreeAncestor u w :=
  ⟨huv.1.trans hvw.1, fun h ↦ huv.2 (prefix_antisymm huv.1 (h ▸ hvw.1))⟩

theorem length_lt_of_isStrictOctreeAncestor {u v : OctreeNode}
    (h : IsStrictOctreeAncestor u v) : u.length < v.length := by
  rcases h with ⟨⟨t, rfl⟩, hne⟩
  have ht : t ≠ [] := fun ht0 ↦ hne (by simp [ht0])
  have hpos : 0 < t.length := List.length_pos_iff.mpr ht
  simp only [List.length_append]
  omega

/-- No-overlap relation on HGT octree nodes: neither node is an ancestor of the other. -/
@[expose] def NoOctreeOverlap (u v : OctreeNode) : Prop := ¬(u <+: v) ∧ ¬(v <+: u)

@[simp]
theorem noOctreeOverlap_iff (u v : OctreeNode) :
    NoOctreeOverlap u v ↔ ¬(u <+: v) ∧ ¬(v <+: u) := Iff.rfl

/-- Any strict ancestor `u` of `v` has a child `octreeChild u c` that is an ancestor of `v`. -/
theorem isOctreeAncestor_child_iff {u v : OctreeNode} (huv : IsStrictOctreeAncestor u v) :
    ∃ c : Fin 8, octreeChild u c <+: v := by
  rcases huv with ⟨⟨t, rfl⟩, hne⟩
  cases t with
  | nil => exact (hne (by simp)).elim
  | cons c t' =>
    refine ⟨c, ⟨t', ?_⟩⟩
    simp [octreeChild_def]

/-- Exact HGT node trichotomy: any two octree nodes are equal, strictly nested
(`IsStrictOctreeAncestor`), or non-overlapping (`NoOctreeOverlap`). -/
theorem octreeNode_trichotomy (u v : OctreeNode) :
    (u = v) ∨ (IsStrictOctreeAncestor u v ∨ IsStrictOctreeAncestor v u) ∨ NoOctreeOverlap u v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact Or.inl rfl
    | cons b v' =>
      exact Or.inr (Or.inl (Or.inl ⟨List.nil_prefix, by simp⟩))
  | cons a u' ih =>
    cases v with
    | nil =>
      exact Or.inr (Or.inl (Or.inr ⟨List.nil_prefix, by simp⟩))
    | cons b v' =>
      by_cases hab : a = b
      · subst hab
        rcases ih v' with rfl | (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inl ⟨List.cons_prefix_cons.mpr ⟨rfl, h1⟩,
            fun h ↦ h2 (List.cons.inj h).2⟩))
        · exact Or.inr (Or.inl (Or.inr ⟨List.cons_prefix_cons.mpr ⟨rfl, h1⟩,
            fun h ↦ h2 (List.cons.inj h).2⟩))
        · refine Or.inr (Or.inr ⟨?_, ?_⟩)
          · intro hp; exact h1 (List.cons_prefix_cons.mp hp).2
          · intro hp; exact h2 (List.cons_prefix_cons.mp hp).2
      · refine Or.inr (Or.inr ⟨?_, ?_⟩)
        · intro hp; exact hab (List.cons_prefix_cons.mp hp).1
        · intro hp; exact hab (List.cons_prefix_cons.mp hp).1.symm

/-- Pairwise mutual exclusivity of the three HGT node relations. -/
theorem octreeNode_trichotomy_exclusive (u v : OctreeNode) :
    ¬((u = v) ∧ (IsStrictOctreeAncestor u v ∨ IsStrictOctreeAncestor v u)) ∧
    ¬((u = v) ∧ NoOctreeOverlap u v) ∧
    ¬((IsStrictOctreeAncestor u v ∨ IsStrictOctreeAncestor v u) ∧ NoOctreeOverlap u v) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨rfl, h | h⟩ <;> exact h.2 rfl
  · rintro ⟨rfl, h⟩; exact h.1 (List.prefix_refl u)
  · rintro ⟨h | h, hno⟩
    · exact hno.1 h.1
    · exact hno.2 h.1

/-! ### 2. Valid Adaptive Leaf-Cut Meshes and Local Refinement -/

/-- A finite set of octree nodes is prefix-free when no element is an ancestor of another. -/
@[expose] def IsPrefixFree (T : Finset OctreeNode) : Prop :=
  ∀ u ∈ T, ∀ v ∈ T, u <+: v → u = v

/-- Unfolding equivalence for `IsPrefixFree`. -/
theorem isPrefixFree_iff (T : Finset OctreeNode) :
    IsPrefixFree T ↔ ∀ u ∈ T, ∀ v ∈ T, u <+: v → u = v := Iff.rfl

/-- Length-`d` prefix of an infinite octree descent path `ω : ℕ → Fin 8`. -/
@[expose] def branchPrefix (ω : ℕ → Fin 8) (d : ℕ) : OctreeNode :=
  List.ofFn (fun i : Fin d ↦ ω i.1)

/-- Unfolding equation for `branchPrefix`. -/
theorem branchPrefix_def (ω : ℕ → Fin 8) (d : ℕ) :
    branchPrefix ω d = List.ofFn (fun i : Fin d ↦ ω i.1) := rfl

@[simp]
theorem branchPrefix_zero (ω : ℕ → Fin 8) : branchPrefix ω 0 = [] := by
  simp [branchPrefix_def]

@[simp]
theorem branchPrefix_length (ω : ℕ → Fin 8) (d : ℕ) : (branchPrefix ω d).length = d := by
  simp [branchPrefix_def]

theorem branchPrefix_succ (ω : ℕ → Fin 8) (d : ℕ) :
    branchPrefix ω (d + 1) = octreeChild (branchPrefix ω d) (ω d) := by
  apply List.ext_getElem
  · simp only [branchPrefix_length, octreeChild_length]
  · intro i hi₁ hi₂
    have hlt_succ : i < d + 1 := by simp only [branchPrefix_length] at hi₁; exact hi₁
    simp only [branchPrefix_def, octreeChild_def, List.getElem_ofFn]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt_succ with hlt | rfl
    · rw [List.getElem_append_left (by simpa using hlt)]
      simp
    · rw [List.getElem_append_right (by simp)]
      simp

theorem branchPrefix_prefix_of_le (ω : ℕ → Fin 8) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    branchPrefix ω d₁ <+: branchPrefix ω d₂ := by
  induction d₂ with
  | zero =>
    have hd : d₁ = 0 := by omega
    subst hd
    exact List.prefix_refl _
  | succ d₂ ih =>
    rcases Nat.of_le_succ h with hle | rfl
    · exact (ih hle).trans ⟨[ω d₂], (branchPrefix_succ ω d₂).symm⟩
    · exact List.prefix_refl _

private def extendBranch (u : OctreeNode) (i : ℕ) : Fin 8 :=
  if h : i < u.length then u[i] else 0

private lemma branchPrefix_extendBranch_length (u : OctreeNode) :
    branchPrefix (extendBranch u) u.length = u := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    simp [branchPrefix_def, extendBranch]

private lemma branchPrefix_extendBranch_prefix_of_le (u : OctreeNode) {d : ℕ} (hd : d ≤ u.length) :
    branchPrefix (extendBranch u) d <+: u := by
  have h := branchPrefix_prefix_of_le (extendBranch u) hd
  rwa [branchPrefix_extendBranch_length] at h

private lemma prefix_branchPrefix_extendBranch_of_ge (u : OctreeNode) {d : ℕ} (hd : u.length ≤ d) :
    u <+: branchPrefix (extendBranch u) d := by
  have h := branchPrefix_prefix_of_le (extendBranch u) hd
  rwa [branchPrefix_extendBranch_length] at h

/-- A finite set `T` of octree nodes is a valid complete leaf-cut mesh when it is prefix-free and
every infinite octree path meets `T` at some finite depth. -/
@[expose] def IsCompleteLeafCut (T : Finset OctreeNode) : Prop :=
  IsPrefixFree T ∧ ∀ ω : ℕ → Fin 8, ∃ d : ℕ, List.ofFn (fun i : Fin d ↦ ω i.1) ∈ T

/-- Unfolding equivalence for `IsCompleteLeafCut`. -/
theorem isCompleteLeafCut_iff (T : Finset OctreeNode) :
    IsCompleteLeafCut T ↔
      IsPrefixFree T ∧ ∀ ω : ℕ → Fin 8, ∃ d : ℕ, List.ofFn (fun i : Fin d ↦ ω i.1) ∈ T :=
  Iff.rfl

/-- Every node `u` is either descended from a leaf of a complete leaf cut `T` or strictly coarser
than some leaf of `T`. -/
theorem exists_leaf_related {T : Finset OctreeNode} (hT : IsCompleteLeafCut T) (u : OctreeNode) :
    (∃ v ∈ T, v <+: u) ∨ (∃ v ∈ T, IsStrictOctreeAncestor u v) := by
  obtain ⟨d, hd⟩ := hT.2 (extendBranch u)
  rcases le_or_gt d u.length with hle | hgt
  · exact Or.inl ⟨branchPrefix (extendBranch u) d, hd,
      branchPrefix_extendBranch_prefix_of_le u hle⟩
  · refine Or.inr ⟨branchPrefix (extendBranch u) d, hd,
      prefix_branchPrefix_extendBranch_of_ge u hgt.le, ?_⟩
    intro heq
    have hlen : u.length = (branchPrefix (extendBranch u) d).length := congrArg List.length heq
    simp only [branchPrefix_length] at hlen
    omega

theorem isCompleteLeafCut_nonempty {T : Finset OctreeNode} (hT : IsCompleteLeafCut T) :
    T.Nonempty := by
  obtain ⟨d, hd⟩ := hT.2 (fun _ ↦ 0)
  exact ⟨_, hd⟩

/-- The root singleton `{[]}` forms a valid complete leaf-cut mesh (`fig:tet`, left). -/
theorem isCompleteLeafCut_singleton_root : IsCompleteLeafCut ({[]} : Finset OctreeNode) := by
  refine ⟨?_, fun ω ↦ ⟨0, by simp⟩⟩
  intro u hu v hv _
  simp only [Finset.mem_singleton] at hu hv
  rw [hu, hv]

/-- The 8-element set of direct octree children of `u`. -/
@[expose] def uniformChildCut (u : OctreeNode) : Finset OctreeNode :=
  Finset.univ.image (octreeChild u)

/-- Unfolding equation for `uniformChildCut`. -/
theorem uniformChildCut_def (u : OctreeNode) :
    uniformChildCut u = Finset.univ.image (octreeChild u) := rfl

@[simp]
theorem mem_uniformChildCut_iff (u w : OctreeNode) :
    w ∈ uniformChildCut u ↔ ∃ c : Fin 8, octreeChild u c = w := by
  simp [uniformChildCut_def]

@[simp]
theorem uniformChildCut_card (u : OctreeNode) : (uniformChildCut u).card = 8 := by
  rw [uniformChildCut_def, Finset.card_image_of_injective _ (fun c₁ c₂ h ↦
    (octreeChild_injective h).2)]
  simp

/-- The uniform 1-step octree refinement `{[0], ..., [7]}` (`fig:tet`, second column). -/
@[expose] def uniformLevelOneCut : Finset OctreeNode := uniformChildCut []

/-- Unfolding equation for `uniformLevelOneCut`. -/
theorem uniformLevelOneCut_def :
    uniformLevelOneCut = (Finset.univ : Finset (Fin 8)).image (fun c ↦ [c]) := rfl

@[simp]
theorem uniformLevelOneCut_card : uniformLevelOneCut.card = 8 := uniformChildCut_card []

/-- Local octree refinement replacing leaf `u ∈ T` by its 8 children `uniformChildCut u`. -/
@[expose] def localRefineLeaf (T : Finset OctreeNode) (u : OctreeNode) : Finset OctreeNode :=
  (T.erase u) ∪ uniformChildCut u

/-- Unfolding equation for `localRefineLeaf`. -/
theorem localRefineLeaf_def (T : Finset OctreeNode) (u : OctreeNode) :
    localRefineLeaf T u = (T.erase u) ∪ uniformChildCut u := rfl

theorem disjoint_erase_uniformChildCut {T : Finset OctreeNode} {u : OctreeNode}
    (hpf : IsPrefixFree T) (hu : u ∈ T) :
    Disjoint (T.erase u) (uniformChildCut u) := by
  rw [Finset.disjoint_left]
  intro w hwT hwC
  rw [Finset.mem_erase] at hwT
  rw [mem_uniformChildCut_iff] at hwC
  obtain ⟨c, rfl⟩ := hwC
  have heq : u = octreeChild u c := hpf u hu (octreeChild u c) hwT.2 ⟨[c], rfl⟩
  have hlen : u.length = (octreeChild u c).length := congrArg List.length heq
  simp only [octreeChild_length] at hlen
  omega

/-- Local refinement of a single leaf replaces 1 element by 8 children, increasing mesh size
by 7. -/
theorem localRefineLeaf_card {T : Finset OctreeNode} {u : OctreeNode}
    (hpf : IsPrefixFree T) (hu : u ∈ T) :
    (localRefineLeaf T u).card = T.card + 7 := by
  rw [localRefineLeaf_def, Finset.card_union_of_disjoint (disjoint_erase_uniformChildCut hpf hu),
    Finset.card_erase_of_mem hu, uniformChildCut_card]
  have hpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨u, hu⟩
  omega

/-- Local octree refinement preserves `IsCompleteLeafCut`. -/
theorem isCompleteLeafCut_localRefineLeaf {T : Finset OctreeNode} {u : OctreeNode}
    (hT : IsCompleteLeafCut T) (hu : u ∈ T) :
    IsCompleteLeafCut (localRefineLeaf T u) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    rw [localRefineLeaf_def, Finset.mem_union] at hx hy
    rcases hx with hxT | hxC <;> rcases hy with hyT | hyC
    · exact hT.1 x (Finset.mem_of_mem_erase hxT) y (Finset.mem_of_mem_erase hyT) hxy
    · rw [mem_uniformChildCut_iff] at hyC
      obtain ⟨c, rfl⟩ := hyC
      have hx_mem : x ∈ T := Finset.mem_of_mem_erase hxT
      have hx_ne : x ≠ u := (Finset.mem_erase.mp hxT).1
      rcases hxy with ⟨t, ht⟩
      have hlen : x.length ≤ u.length + 1 := by
        have := congrArg List.length ht
        simp only [octreeChild_def, List.length_append, List.length_singleton] at this
        omega
      rcases Nat.of_le_succ hlen with hle | heq_len
      · have hxu : x <+: u :=
          prefix_of_append_eq_of_le_length (ht.trans (octreeChild_def u c)) hle
        exact (hx_ne (hT.1 x hx_mem u hu hxu)).elim
      · have heq : x = octreeChild u c := by
          have ht0 : t = [] := by
            have := congrArg List.length ht
            simp only [octreeChild_def, List.length_append, List.length_singleton] at this
            exact List.length_eq_zero_iff.mp (by omega)
          simpa [ht0] using ht
        exact (Finset.disjoint_left.mp (disjoint_erase_uniformChildCut hT.1 hu) hxT
          (heq ▸ (mem_uniformChildCut_iff u (octreeChild u c)).mpr ⟨c, rfl⟩)).elim
    · rw [mem_uniformChildCut_iff] at hxC
      obtain ⟨c, rfl⟩ := hxC
      have hy_mem : y ∈ T := Finset.mem_of_mem_erase hyT
      have hy_ne : y ≠ u := (Finset.mem_erase.mp hyT).1
      have huy : u <+: y := (isOctreeAncestor_octreeChild u c).trans hxy
      exact (hy_ne (hT.1 u hu y hy_mem huy).symm).elim
    · rw [mem_uniformChildCut_iff] at hxC hyC
      obtain ⟨c₁, rfl⟩ := hxC
      obtain ⟨c₂, rfl⟩ := hyC
      rcases hxy with ⟨t, ht⟩
      have ht0 : t = [] := by
        have := congrArg List.length ht
        simp only [octreeChild_length, List.length_append] at this
        exact List.length_eq_zero_iff.mp (by omega)
      simpa [ht0] using ht
  · intro ω
    obtain ⟨d, hd⟩ := hT.2 ω
    by_cases hdu : branchPrefix ω d = u
    · refine ⟨d + 1, ?_⟩
      rw [← branchPrefix_def, branchPrefix_succ, hdu, localRefineLeaf_def, Finset.mem_union]
      exact Or.inr ((mem_uniformChildCut_iff u _).mpr ⟨ω d, rfl⟩)
    · refine ⟨d, ?_⟩
      rw [← branchPrefix_def, localRefineLeaf_def, Finset.mem_union]
      exact Or.inl (Finset.mem_erase.mpr ⟨hdu, hd⟩)

/-- The uniform 1-step refinement `{[0], ..., [7]}` forms a valid complete leaf-cut mesh. -/
theorem isCompleteLeafCut_uniformLevelOneCut : IsCompleteLeafCut uniformLevelOneCut := by
  have h := isCompleteLeafCut_localRefineLeaf isCompleteLeafCut_singleton_root
    (Finset.mem_singleton_self ([] : OctreeNode))
  simpa [localRefineLeaf_def, uniformLevelOneCut] using h

/-- Local octree refinement satisfies `FiniteElement.IsConformingRefinementStep`. -/
theorem isConformingRefinementStep_localRefineLeaf {T : Finset OctreeNode} {u : OctreeNode}
    (hpf : IsPrefixFree T) (hu : u ∈ T) :
    FiniteElement.IsConformingRefinementStep T (localRefineLeaf T u) {u} := by
  refine FiniteElement.isConformingRefinementStep_of_subdivision
    (newElems := uniformChildCut u)
    (Finset.Subset.refl _) (Finset.singleton_subset_iff.mpr hu) ?_ ?_ ?_ ?_
  · rw [Finset.disjoint_left]
    intro w hwT hwC
    rw [mem_uniformChildCut_iff] at hwC
    obtain ⟨c, rfl⟩ := hwC
    have heq : u = octreeChild u c := hpf u hu (octreeChild u c) hwT ⟨[c], rfl⟩
    have hlen : u.length = (octreeChild u c).length := congrArg List.length heq
    simp only [octreeChild_length] at hlen
    omega
  · rw [localRefineLeaf_def, Finset.erase_eq]
  · simp
  · intro _; simp

/-! ### 3. Octree Volume Conservation and Lossless Sub-Element Decomposition (`eq:har-cal`) -/

/-- The leaves of `T` contained in the sub-tetrahedron `u` (`u <+: v`). -/
@[expose] def descendantsIn (T : Finset OctreeNode) (u : OctreeNode) : Finset OctreeNode :=
  T.filter (fun v ↦ u <+: v)

/-- Unfolding equation for `descendantsIn`. -/
theorem descendantsIn_def (T : Finset OctreeNode) (u : OctreeNode) :
    descendantsIn T u = T.filter (fun v ↦ u <+: v) := rfl

@[simp]
theorem mem_descendantsIn_iff {T : Finset OctreeNode} {u v : OctreeNode} :
    v ∈ descendantsIn T u ↔ v ∈ T ∧ u <+: v := by
  simp [descendantsIn_def]

private lemma descendantsIn_eq_singleton_of_mem {T : Finset OctreeNode}
    (hpf : IsPrefixFree T) {u : OctreeNode} (hu : u ∈ T) :
    descendantsIn T u = {u} := by
  ext v
  simp only [mem_descendantsIn_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hv, huv⟩ ↦ (hpf u hu v hv huv).symm, fun h ↦ ?_⟩
  subst h
  exact ⟨hu, List.prefix_refl v⟩

private lemma descendantsIn_eq_biUnion_children {T : Finset OctreeNode}
    {u : OctreeNode} (hu_not : u ∉ T) :
    descendantsIn T u =
      Finset.univ.biUnion (fun c : Fin 8 ↦ descendantsIn T (octreeChild u c)) := by
  ext v
  simp only [mem_descendantsIn_iff, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hv, huv⟩
    have hne : u ≠ v := fun h ↦ hu_not (h ▸ hv)
    obtain ⟨c, hc⟩ := isOctreeAncestor_child_iff ⟨huv, hne⟩
    exact ⟨c, hv, hc⟩
  · rintro ⟨c, hv, hc⟩
    exact ⟨hv, (isOctreeAncestor_octreeChild u c).trans hc⟩

private lemma pairwiseDisjoint_descendantsIn_children (T : Finset OctreeNode) (u : OctreeNode) :
    ∀ c₁ ∈ (Finset.univ : Finset (Fin 8)), ∀ c₂ ∈ (Finset.univ : Finset (Fin 8)), c₁ ≠ c₂ →
      Disjoint (descendantsIn T (octreeChild u c₁)) (descendantsIn T (octreeChild u c₂)) := by
  intro c₁ _ c₂ _ hne
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  rw [mem_descendantsIn_iff] at hv₁ hv₂
  rcases hv₁.2 with ⟨t₁, ht₁⟩
  rcases hv₂.2 with ⟨t₂, ht₂⟩
  have h1 : (octreeChild u c₁ ++ t₁)[u.length]? = some c₁ := by
    simp [octreeChild_def]
  have h2 : (octreeChild u c₂ ++ t₂)[u.length]? = some c₂ := by
    simp [octreeChild_def]
  rw [ht₁] at h1
  rw [ht₂] at h2
  rw [h1] at h2
  exact hne (Option.some.inj h2)

/-- Lossless sub-element decomposition (`eq:har-cal`): for any complete leaf cut `T` and any node
`u` not strictly finer than `T`, the octree volumes of `descendantsIn T u` sum to
`(1 / 8) ^ u.length`. -/
theorem sum_descendantsIn_octree_volume {T : Finset OctreeNode} (hT : IsCompleteLeafCut T)
    (u : OctreeNode) (hu : ∀ v ∈ T, ¬IsStrictOctreeAncestor v u) :
    ∑ v ∈ descendantsIn T u, (1 / 8 : ℝ) ^ v.length = (1 / 8 : ℝ) ^ u.length := by
  let M := T.sup List.length
  have hM : ∀ v ∈ T, v.length ≤ M := fun v hv ↦ Finset.le_sup (f := List.length) hv
  suffices h : ∀ k : ℕ, ∀ w : OctreeNode,
      (∀ v ∈ T, ¬IsStrictOctreeAncestor v w) → M - w.length ≤ k →
      ∑ v ∈ descendantsIn T w, (1 / 8 : ℝ) ^ v.length = (1 / 8 : ℝ) ^ w.length from
    h (M - u.length) u hu le_rfl
  intro k
  induction k with
  | zero =>
    intro w hw hle
    rcases exists_leaf_related hT w with ⟨v, hv, hvw⟩ | ⟨v, hv, hwv⟩
    · have heq : v = w := by
        by_contra hne
        exact hw v hv ⟨hvw, hne⟩
      subst heq
      rw [descendantsIn_eq_singleton_of_mem hT.1 hv, Finset.sum_singleton]
    · have hlt := length_lt_of_isStrictOctreeAncestor hwv
      have hvM := hM v hv
      omega
  | succ k ih =>
    intro w hw hle
    rcases exists_leaf_related hT w with ⟨v, hv, hvw⟩ | ⟨v, hv, hwv⟩
    · have heq : v = w := by
        by_contra hne
        exact hw v hv ⟨hvw, hne⟩
      subst heq
      rw [descendantsIn_eq_singleton_of_mem hT.1 hv, Finset.sum_singleton]
    · have hw_not : w ∉ T := fun hwT ↦ hwv.2 (hT.1 w hwT v hv hwv.1)
      rw [descendantsIn_eq_biUnion_children hw_not,
        Finset.sum_biUnion (pairwiseDisjoint_descendantsIn_children T w)]
      have hchild : ∀ c : Fin 8,
          ∑ x ∈ descendantsIn T (octreeChild w c), (1 / 8 : ℝ) ^ x.length =
            (1 / 8 : ℝ) ^ (w.length + 1) := by
        intro c
        have hstep := ih (octreeChild w c) ?_ ?_
        · simpa [octreeChild_length] using hstep
        · intro z hz hzc
          rcases hzc with ⟨⟨t, ht⟩, hne⟩
          have hz_le : z.length ≤ w.length := by
            by_contra hgt
            have hlen_eq : z.length = w.length + 1 := by
              have h2 := congrArg List.length ht
              simp only [octreeChild_length, List.length_append] at h2
              omega
            have ht_nil : t = [] := by
              have h2 := congrArg List.length ht
              simp only [octreeChild_length, List.length_append] at h2
              exact List.length_eq_zero_iff.mp (by omega)
            exact hne (by simpa [ht_nil] using ht)
          have hzw : z <+: w :=
            prefix_of_append_eq_of_le_length (ht.trans (octreeChild_def w c)) hz_le
          by_cases hzw_eq : z = w
          · exact hw_not (hzw_eq ▸ hz)
          · exact hw z hz ⟨hzw, hzw_eq⟩
        · have hlt := length_lt_of_isStrictOctreeAncestor hwv
          have hvM := hM v hv
          simp only [octreeChild_length]
          omega
      simp only [hchild, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat, pow_succ]
      ring

/-- Exact octree volume conservation: the volumes `(1 / 8) ^ u.length` of all leaves in a complete
leaf-cut mesh sum to `1`. -/
theorem sum_octree_volume_eq_one {T : Finset OctreeNode} (hT : IsCompleteLeafCut T) :
    ∑ u ∈ T, (1 / 8 : ℝ) ^ u.length = 1 := by
  have hdesc : descendantsIn T [] = T := by
    ext v
    simp [mem_descendantsIn_iff]
  have h := sum_descendantsIn_octree_volume hT []
    (fun v _ hv ↦ hv.2 (List.eq_nil_of_prefix_nil hv.1))
  simpa [hdesc] using h

/-! ### 4. Merged Leaf-Cut Mesh and Splitting Factor (`eq:split-factor`) -/

/-- Decidability instance for strict octree ancestor relation `IsStrictOctreeAncestor`. -/
scoped instance instDecidableRelIsStrictOctreeAncestor : DecidableRel IsStrictOctreeAncestor :=
  fun u v ↦ inferInstanceAs (Decidable (u <+: v ∧ u ≠ v))

/-- Fine overlay of two octree leaf-cut meshes `T₁` and `T₂`, keeping every leaf of `T₁` not
strictly refined in `T₂` and every leaf of `T₂` not strictly refined in `T₁`. -/
@[expose] def mergeTwoLeafCuts (T₁ T₂ : Finset OctreeNode) : Finset OctreeNode :=
  T₁.filter (fun u ↦ ∀ v ∈ T₂, ¬IsStrictOctreeAncestor u v) ∪
    T₂.filter (fun v ↦ ∀ u ∈ T₁, ¬IsStrictOctreeAncestor v u)

/-- Unfolding equation for `mergeTwoLeafCuts`. -/
theorem mergeTwoLeafCuts_def (T₁ T₂ : Finset OctreeNode) :
    mergeTwoLeafCuts T₁ T₂ =
      T₁.filter (fun u ↦ ∀ v ∈ T₂, ¬IsStrictOctreeAncestor u v) ∪
        T₂.filter (fun v ↦ ∀ u ∈ T₁, ¬IsStrictOctreeAncestor v u) := rfl

theorem mergeTwoLeafCuts_comm (T₁ T₂ : Finset OctreeNode) :
    mergeTwoLeafCuts T₁ T₂ = mergeTwoLeafCuts T₂ T₁ := by
  rw [mergeTwoLeafCuts_def, mergeTwoLeafCuts_def, Finset.union_comm]

theorem mergeTwoLeafCuts_self {T : Finset OctreeNode} (hpf : IsPrefixFree T) :
    mergeTwoLeafCuts T T = T := by
  ext u
  simp only [mergeTwoLeafCuts_def, Finset.mem_union, Finset.mem_filter, or_self]
  exact ⟨fun h ↦ h.1, fun hu ↦ ⟨hu, fun v hv huv ↦ huv.2 (hpf u hu v hv huv.1)⟩⟩

theorem mergeTwoLeafCuts_subset_union (T₁ T₂ : Finset OctreeNode) :
    mergeTwoLeafCuts T₁ T₂ ⊆ T₁ ∪ T₂ := by
  intro w hw
  rw [mergeTwoLeafCuts_def, Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hw
  rw [Finset.mem_union]
  rcases hw with ⟨hw1, _⟩ | ⟨hw2, _⟩
  · exact Or.inl hw1
  · exact Or.inr hw2

/-- The merged overlay of two complete leaf-cut meshes is again a complete leaf-cut mesh. -/
theorem isCompleteLeafCut_mergeTwoLeafCuts {T₁ T₂ : Finset OctreeNode}
    (hT₁ : IsCompleteLeafCut T₁) (hT₂ : IsCompleteLeafCut T₂) :
    IsCompleteLeafCut (mergeTwoLeafCuts T₁ T₂) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    by_contra hne
    have hstrict : IsStrictOctreeAncestor x y := ⟨hxy, hne⟩
    rw [mergeTwoLeafCuts_def, Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hx hy
    rcases hx with ⟨hx1, hxno⟩ | ⟨hx2, hxno⟩ <;> rcases hy with ⟨hy1, _⟩ | ⟨hy2, _⟩
    · exact hne (hT₁.1 x hx1 y hy1 hxy)
    · exact hxno y hy2 hstrict
    · exact hxno y hy1 hstrict
    · exact hne (hT₂.1 x hx2 y hy2 hxy)
  · intro ω
    obtain ⟨d₁, hd₁⟩ := hT₁.2 ω
    obtain ⟨d₂, hd₂⟩ := hT₂.2 ω
    rcases lt_trichotomy d₁ d₂ with hlt | rfl | hgt
    · refine ⟨d₂, ?_⟩
      rw [← branchPrefix_def, mergeTwoLeafCuts_def, Finset.mem_union]
      refine Or.inr (Finset.mem_filter.mpr ⟨hd₂, fun u hu hvu ↦ ?_⟩)
      have h12 : branchPrefix ω d₁ <+: branchPrefix ω d₂ := branchPrefix_prefix_of_le ω hlt.le
      have hu1 : branchPrefix ω d₁ <+: u := h12.trans hvu.1
      have heq : branchPrefix ω d₁ = u := hT₁.1 _ hd₁ u hu hu1
      have hlen1 := length_lt_of_isStrictOctreeAncestor hvu
      have hlen2 : (branchPrefix ω d₁).length = u.length := congrArg List.length heq
      simp only [branchPrefix_length] at hlen1 hlen2
      omega
    · refine ⟨d₁, ?_⟩
      rw [← branchPrefix_def, mergeTwoLeafCuts_def, Finset.mem_union]
      refine Or.inl (Finset.mem_filter.mpr ⟨hd₁, fun v hv huv ↦ ?_⟩)
      exact huv.2 (hT₂.1 _ hd₂ v hv huv.1)
    · refine ⟨d₁, ?_⟩
      rw [← branchPrefix_def, mergeTwoLeafCuts_def, Finset.mem_union]
      refine Or.inl (Finset.mem_filter.mpr ⟨hd₁, fun v hv huv ↦ ?_⟩)
      have h21 : branchPrefix ω d₂ <+: branchPrefix ω d₁ := branchPrefix_prefix_of_le ω hgt.le
      have hv2 : branchPrefix ω d₂ <+: v := h21.trans huv.1
      have heq : branchPrefix ω d₂ = v := hT₂.1 _ hd₂ v hv hv2
      have hlen1 := length_lt_of_isStrictOctreeAncestor huv
      have hlen2 : (branchPrefix ω d₂).length = v.length := congrArg List.length heq
      simp only [branchPrefix_length] at hlen1 hlen2
      omega

private lemma exists_descendant_in_mergeTwoLeafCuts_left {T₁ T₂ : Finset OctreeNode}
    (hT₁ : IsPrefixFree T₁) (hT₂ : IsCompleteLeafCut T₂) {u : OctreeNode} (hu : u ∈ T₁) :
    ∃ w ∈ mergeTwoLeafCuts T₁ T₂, u <+: w := by
  by_cases hno : ∀ v ∈ T₂, ¬IsStrictOctreeAncestor u v
  · refine ⟨u, ?_, List.prefix_refl u⟩
    rw [mergeTwoLeafCuts_def, Finset.mem_union]
    exact Or.inl (Finset.mem_filter.mpr ⟨hu, hno⟩)
  · push Not at hno
    obtain ⟨v, hv2, huv⟩ := hno
    obtain ⟨d, hd⟩ := hT₂.2 (extendBranch v)
    rw [← branchPrefix_def] at hd
    have hd_ge : v.length ≤ d := by
      by_contra hlt
      have hd_lt : d < v.length := by omega
      have hpref : branchPrefix (extendBranch v) d <+: v :=
        branchPrefix_extendBranch_prefix_of_le v hd_lt.le
      have hne : branchPrefix (extendBranch v) d ≠ v := by
        intro heq
        have hlen := congrArg List.length heq
        simp only [branchPrefix_length] at hlen
        omega
      exact hne (hT₂.1 _ hd v hv2 hpref)
    have hvw : v <+: branchPrefix (extendBranch v) d :=
      prefix_branchPrefix_extendBranch_of_ge v hd_ge
    refine ⟨branchPrefix (extendBranch v) d, ?_, huv.1.trans hvw⟩
    rw [mergeTwoLeafCuts_def, Finset.mem_union]
    refine Or.inr (Finset.mem_filter.mpr ⟨hd, fun z hz hwz ↦ ?_⟩)
    have huz : u <+: z := huv.1.trans (hvw.trans hwz.1)
    have hlen1 := length_lt_of_isStrictOctreeAncestor huv
    have hlen2 := length_lt_of_isStrictOctreeAncestor hwz
    simp only [branchPrefix_length] at hlen2
    have hlen_eq : u.length = z.length := congrArg List.length (hT₁ u hu z hz huz)
    omega

private lemma injOn_of_prefixFree_descendant {A : Finset OctreeNode}
    (hA : IsPrefixFree A) {g : OctreeNode → OctreeNode} (hgu : ∀ u ∈ A, u <+: g u) :
    Set.InjOn g (A : Set OctreeNode) := by
  intro u₁ hu₁ u₂ hu₂ heq
  have h1 : u₁ <+: g u₁ := hgu u₁ hu₁
  have h2 : u₂ <+: g u₁ := heq ▸ hgu u₂ hu₂
  rcases octreeNode_trichotomy u₁ u₂ with rfl | (h12 | h21) | hno
  · rfl
  · exact hA u₁ hu₁ u₂ hu₂ h12.1
  · exact (hA u₂ hu₂ u₁ hu₁ h21.1).symm
  · rcases h1 with ⟨t₁, ht₁⟩
    rcases h2 with ⟨t₂, ht₂⟩
    rcases le_total u₁.length u₂.length with hle | hle
    · exact (hno.1 (prefix_of_append_eq_of_le_length (ht₁.trans ht₂.symm) hle)).elim
    · exact (hno.2 (prefix_of_append_eq_of_le_length (ht₂.trans ht₁.symm) hle)).elim

private lemma card_le_of_each_has_descendant {A M : Finset OctreeNode}
    (hA : IsPrefixFree A) (hdesc : ∀ u ∈ A, ∃ w ∈ M, u <+: w) :
    A.card ≤ M.card := by
  let g : OctreeNode → OctreeNode :=
    fun u ↦ if hu : u ∈ A then Classical.choose (hdesc u hu) else []
  have hgM : ∀ u ∈ A, g u ∈ M := fun u hu ↦ by
    dsimp [g]; split_ifs; exact (Classical.choose_spec (hdesc u hu)).1
  have hgu : ∀ u ∈ A, u <+: g u := fun u hu ↦ by
    dsimp [g]; split_ifs; exact (Classical.choose_spec (hdesc u hu)).2
  exact Finset.card_le_card_of_injOn g hgM (injOn_of_prefixFree_descendant hA hgu)

/-- The merged mesh `mergeTwoLeafCuts T₁ T₂` has at least as many elements as `T₁`. -/
theorem card_le_mergeTwoLeafCuts_left {T₁ T₂ : Finset OctreeNode}
    (hT₁ : IsCompleteLeafCut T₁) (hT₂ : IsCompleteLeafCut T₂) :
    T₁.card ≤ (mergeTwoLeafCuts T₁ T₂).card :=
  card_le_of_each_has_descendant hT₁.1 (fun _ hu ↦
    exists_descendant_in_mergeTwoLeafCuts_left hT₁.1 hT₂ hu)

/-- The merged mesh `mergeTwoLeafCuts T₁ T₂` has at least as many elements as `T₂`. -/
theorem card_le_mergeTwoLeafCuts_right {T₁ T₂ : Finset OctreeNode}
    (hT₁ : IsCompleteLeafCut T₁) (hT₂ : IsCompleteLeafCut T₂) :
    T₂.card ≤ (mergeTwoLeafCuts T₁ T₂).card := by
  rw [mergeTwoLeafCuts_comm]
  exact card_le_mergeTwoLeafCuts_left hT₂ hT₁

private def mergeList : List (Finset OctreeNode) → Finset OctreeNode
  | [] => ∅
  | [M] => M
  | M₁ :: M₂ :: Ms => mergeTwoLeafCuts M₁ (mergeList (M₂ :: Ms))

private lemma isCompleteLeafCut_mergeList :
    ∀ L : List (Finset OctreeNode), L ≠ [] → (∀ M ∈ L, IsCompleteLeafCut M) →
      IsCompleteLeafCut (mergeList L)
  | [], hne, _ => (hne rfl).elim
  | [M], _, hL => hL M (List.mem_singleton.mpr rfl)
  | M₁ :: M₂ :: Ms, _, hL =>
    isCompleteLeafCut_mergeTwoLeafCuts
      (hL M₁ (by simp))
      (isCompleteLeafCut_mergeList (M₂ :: Ms) (by simp)
        (fun M hM ↦ hL M (List.mem_cons_of_mem _ hM)))

private lemma mergeList_subset_biUnion :
    ∀ L : List (Finset OctreeNode), ∀ u ∈ mergeList L, ∃ M ∈ L, u ∈ M
  | [], u, hu => by simp [mergeList] at hu
  | [M], u, hu => ⟨M, List.mem_singleton.mpr rfl, hu⟩
  | M₁ :: M₂ :: Ms, u, hu => by
    have hsub := mergeTwoLeafCuts_subset_union M₁ (mergeList (M₂ :: Ms)) hu
    rw [Finset.mem_union] at hsub
    rcases hsub with h1 | h2
    · exact ⟨M₁, by simp, h1⟩
    · obtain ⟨M, hM, huM⟩ := mergeList_subset_biUnion (M₂ :: Ms) u h2
      exact ⟨M, List.mem_cons_of_mem _ hM, huM⟩

private lemma exists_descendant_in_mergeList :
    ∀ L : List (Finset OctreeNode), (∀ M ∈ L, IsCompleteLeafCut M) →
      ∀ M ∈ L, ∀ u ∈ M, ∃ w ∈ mergeList L, u <+: w
  | [], _, _, hM, _, _ => by simp at hM
  | [M₀], _, M, hM, u, hu => by
    rw [List.mem_singleton] at hM
    subst hM
    exact ⟨u, hu, List.prefix_refl u⟩
  | M₁ :: M₂ :: Ms, hL, M, hM, u, hu => by
    have hM₁ : IsCompleteLeafCut M₁ := hL M₁ (by simp)
    have hRest : IsCompleteLeafCut (mergeList (M₂ :: Ms)) :=
      isCompleteLeafCut_mergeList (M₂ :: Ms) (by simp)
        (fun N hN ↦ hL N (List.mem_cons_of_mem _ hN))
    rw [List.mem_cons] at hM
    rcases hM with rfl | hM_tail
    · exact exists_descendant_in_mergeTwoLeafCuts_left hM₁.1 hRest hu
    · obtain ⟨w', hw', huw'⟩ :=
        exists_descendant_in_mergeList (M₂ :: Ms)
          (fun N hN ↦ hL N (List.mem_cons_of_mem _ hN)) M hM_tail u hu
      obtain ⟨w, hw, hw'w⟩ :=
        exists_descendant_in_mergeTwoLeafCuts_left hRest.1 hM₁ hw'
      rw [mergeTwoLeafCuts_comm] at hw
      exact ⟨w, hw, huw'.trans hw'w⟩

private lemma mergeList_const_eq {M : Finset OctreeNode} (hpf : IsPrefixFree M) :
    ∀ n : ℕ, mergeList (List.replicate (n + 1) M) = M
  | 0 => rfl
  | n + 1 => by
    change mergeTwoLeafCuts M (mergeList (List.replicate (n + 1) M)) = M
    rw [mergeList_const_eq hpf n, mergeTwoLeafCuts_self hpf]

/-- Unified merged octree leaf-cut mesh across `nGrp ≥ 1` orbital-group meshes `T`. -/
def mergedLeafCut {nGrp : ℕ} (_hn : 1 ≤ nGrp) (T : Fin nGrp → Finset OctreeNode) :
    Finset OctreeNode :=
  mergeList (List.ofFn T)

private lemma mergedLeafCut_eq_mergeList {nGrp : ℕ} (hn : 1 ≤ nGrp)
    (T : Fin nGrp → Finset OctreeNode) :
    mergedLeafCut hn T = mergeList (List.ofFn T) := rfl

/-- Merging `nGrp ≥ 1` complete leaf-cut meshes produces a complete leaf-cut mesh. -/
theorem isCompleteLeafCut_mergedLeafCut {nGrp : ℕ} (hn : 1 ≤ nGrp)
    {T : Fin nGrp → Finset OctreeNode} (hT : ∀ k, IsCompleteLeafCut (T k)) :
    IsCompleteLeafCut (mergedLeafCut hn T) := by
  rw [mergedLeafCut_eq_mergeList]
  refine isCompleteLeafCut_mergeList _ (by simp; omega) ?_
  intro M hM
  rw [List.mem_ofFn] at hM
  obtain ⟨k, rfl⟩ := hM
  exact hT k

theorem mergedLeafCut_subset_biUnion {nGrp : ℕ} (hn : 1 ≤ nGrp)
    (T : Fin nGrp → Finset OctreeNode) :
    mergedLeafCut hn T ⊆ Finset.univ.biUnion T := by
  intro u hu
  rw [mergedLeafCut_eq_mergeList] at hu
  obtain ⟨M, hM, huM⟩ := mergeList_subset_biUnion (List.ofFn T) u hu
  rw [List.mem_ofFn] at hM
  obtain ⟨k, rfl⟩ := hM
  exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, huM⟩

theorem exists_descendant_in_mergedLeafCut {nGrp : ℕ} (hn : 1 ≤ nGrp)
    {T : Fin nGrp → Finset OctreeNode} (hT : ∀ k, IsCompleteLeafCut (T k))
    (k : Fin nGrp) {u : OctreeNode} (hu : u ∈ T k) :
    ∃ w ∈ mergedLeafCut hn T, u <+: w := by
  rw [mergedLeafCut_eq_mergeList]
  refine exists_descendant_in_mergeList (List.ofFn T) ?_ (T k) (List.mem_ofFn.mpr ⟨k, rfl⟩) u hu
  intro M hM
  rw [List.mem_ofFn] at hM
  obtain ⟨j, rfl⟩ := hM
  exact hT j

theorem card_le_mergedLeafCut {nGrp : ℕ} (hn : 1 ≤ nGrp)
    {T : Fin nGrp → Finset OctreeNode} (hT : ∀ k, IsCompleteLeafCut (T k)) (k : Fin nGrp) :
    (T k).card ≤ (mergedLeafCut hn T).card :=
  card_le_of_each_has_descendant (hT k).1 (fun _ hu ↦ exists_descendant_in_mergedLeafCut hn hT k hu)

/-- Splitting factor (`eq:split-factor`): ratio of the element count of the merged KS mesh to
the sum of element counts across the `nGrp` KS orbital-group meshes. -/
@[expose] def splittingFactor {nGrp : ℕ} (hn : 1 ≤ nGrp) (T : Fin nGrp → Finset OctreeNode) : ℝ :=
  ((mergedLeafCut hn T).card : ℝ) / ∑ k : Fin nGrp, ((T k).card : ℝ)

/-- Unfolding equation for `splittingFactor`. -/
theorem splittingFactor_def {nGrp : ℕ} (hn : 1 ≤ nGrp) (T : Fin nGrp → Finset OctreeNode) :
    splittingFactor hn T =
      ((mergedLeafCut hn T).card : ℝ) / ∑ k : Fin nGrp, ((T k).card : ℝ) := rfl

private lemma sum_card_pos_of_isCompleteLeafCut {nGrp : ℕ} (hn : 1 ≤ nGrp)
    {T : Fin nGrp → Finset OctreeNode} (hT : ∀ k, IsCompleteLeafCut (T k)) :
    0 < ∑ k : Fin nGrp, (T k).card := by
  have hk0 : Fin nGrp := ⟨0, hn⟩
  have hpos : 0 < (T hk0).card := Finset.card_pos.mpr (isCompleteLeafCut_nonempty (hT hk0))
  exact lt_of_lt_of_le hpos
    (Finset.single_le_sum (f := fun k ↦ (T k).card) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ hk0))

/-- Lower bound `1 / nGrp ≤ splittingFactor hn T` (`eq:split-factor`, line 755). -/
theorem one_div_le_splittingFactor {nGrp : ℕ} (hn : 1 ≤ nGrp)
    {T : Fin nGrp → Finset OctreeNode} (hT : ∀ k, IsCompleteLeafCut (T k)) :
    (1 : ℝ) / nGrp ≤ splittingFactor hn T := by
  rw [splittingFactor_def]
  have hn_pos : (0 : ℝ) < nGrp := Nat.cast_pos.mpr hn
  have hsum_pos_nat : 0 < ∑ k : Fin nGrp, (T k).card := sum_card_pos_of_isCompleteLeafCut hn hT
  have hsum_pos : (0 : ℝ) < ∑ k : Fin nGrp, ((T k).card : ℝ) := by
    exact_mod_cast hsum_pos_nat
  rw [div_le_div_iff₀ hn_pos hsum_pos, one_mul]
  have hle_nat : ∑ k : Fin nGrp, (T k).card ≤ (mergedLeafCut hn T).card * nGrp := by
    calc ∑ k : Fin nGrp, (T k).card
        ≤ ∑ _k : Fin nGrp, (mergedLeafCut hn T).card :=
          Finset.sum_le_sum fun k _ ↦ card_le_mergedLeafCut hn hT k
      _ = (mergedLeafCut hn T).card * nGrp := by simp [mul_comm]
  exact_mod_cast hle_nat

/-- Upper bound `splittingFactor hn T ≤ 1` (`eq:split-factor`, line 755). -/
theorem splittingFactor_le_one {nGrp : ℕ} (hn : 1 ≤ nGrp)
    {T : Fin nGrp → Finset OctreeNode} (hT : ∀ k, IsCompleteLeafCut (T k)) :
    splittingFactor hn T ≤ 1 := by
  rw [splittingFactor_def]
  have hsum_pos_nat : 0 < ∑ k : Fin nGrp, (T k).card := sum_card_pos_of_isCompleteLeafCut hn hT
  have hsum_pos : (0 : ℝ) < ∑ k : Fin nGrp, ((T k).card : ℝ) := by
    exact_mod_cast hsum_pos_nat
  rw [div_le_one hsum_pos]
  have hle_nat : (mergedLeafCut hn T).card ≤ ∑ k : Fin nGrp, (T k).card :=
    (Finset.card_le_card (mergedLeafCut_subset_biUnion hn T)).trans Finset.card_biUnion_le
  exact_mod_cast hle_nat

/-- Upper equality characterization: `splittingFactor hn T = 1` iff the merged mesh equals the
union of the group meshes and the group meshes are pairwise disjoint. -/
theorem splittingFactor_eq_one_iff {nGrp : ℕ} (hn : 1 ≤ nGrp)
    {T : Fin nGrp → Finset OctreeNode} (hT : ∀ k, IsCompleteLeafCut (T k)) :
    splittingFactor hn T = 1 ↔
      mergedLeafCut hn T = Finset.univ.biUnion T ∧
        ∀ k₁ k₂ : Fin nGrp, k₁ ≠ k₂ → Disjoint (T k₁) (T k₂) := by
  rw [splittingFactor_def]
  have hsum_pos_nat : 0 < ∑ k : Fin nGrp, (T k).card := sum_card_pos_of_isCompleteLeafCut hn hT
  have hsum_pos : (0 : ℝ) < ∑ k : Fin nGrp, ((T k).card : ℝ) := by
    exact_mod_cast hsum_pos_nat
  rw [div_eq_one_iff_eq hsum_pos.ne']
  have hsub := mergedLeafCut_subset_biUnion hn T
  have hcard1 : (mergedLeafCut hn T).card ≤ (Finset.univ.biUnion T).card := Finset.card_le_card hsub
  have hcard2 : (Finset.univ.biUnion T).card ≤ ∑ k : Fin nGrp, (T k).card :=
    Finset.card_biUnion_le
  constructor
  · intro heq
    have heq_nat : (mergedLeafCut hn T).card = ∑ k : Fin nGrp, (T k).card := by
      exact_mod_cast heq
    have hu_eq : (Finset.univ.biUnion T).card = ∑ k : Fin nGrp, (T k).card := by omega
    refine ⟨Finset.eq_of_subset_of_card_le hsub (by omega), ?_⟩
    intro k₁ k₂ hne
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    have hsplit : Finset.univ.biUnion T = (insert k₂ (Finset.univ.erase k₂)).biUnion T := by
      rw [Finset.insert_erase (Finset.mem_univ k₂)]
    rw [Finset.biUnion_insert, Finset.union_comm] at hsplit
    have hu_left : u ∈ (Finset.univ.erase k₂).biUnion T :=
      Finset.mem_biUnion.mpr ⟨k₁, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ k₁⟩, hu1⟩
    have hinter : (((Finset.univ.erase k₂).biUnion T) ∩ T k₂).Nonempty :=
      ⟨u, Finset.mem_inter.mpr ⟨hu_left, hu2⟩⟩
    have hcard_lt : (Finset.univ.biUnion T).card <
        ((Finset.univ.erase k₂).biUnion T).card + (T k₂).card := by
      rw [hsplit, ← Finset.card_union_add_card_inter]
      have hpos := Finset.card_pos.mpr hinter
      omega
    have hcard_le : ((Finset.univ.erase k₂).biUnion T).card + (T k₂).card ≤
        ∑ k : Fin nGrp, (T k).card := by
      calc ((Finset.univ.erase k₂).biUnion T).card + (T k₂).card
          ≤ (∑ k ∈ Finset.univ.erase k₂, (T k).card) + (T k₂).card :=
            Nat.add_le_add_right Finset.card_biUnion_le _
        _ = ∑ k : Fin nGrp, (T k).card :=
            Finset.sum_erase_add Finset.univ (fun k ↦ (T k).card) (Finset.mem_univ k₂)
    omega
  · rintro ⟨hm_eq, hdisj⟩
    have hu_eq : (Finset.univ.biUnion T).card = ∑ k : Fin nGrp, (T k).card :=
      Finset.card_biUnion (fun k₁ _ k₂ _ hne ↦ hdisj k₁ k₂ hne)
    have heq_nat : (mergedLeafCut hn T).card = ∑ k : Fin nGrp, (T k).card := by
      rw [hm_eq, hu_eq]
    exact_mod_cast heq_nat

/-- Equivalent geometric characterization of `splittingFactor hn T = 1`: elements from distinct
group meshes never overlap or refine one another (`NoOctreeOverlap`). -/
theorem splittingFactor_eq_one_iff_noOverlap {nGrp : ℕ} (hn : 1 ≤ nGrp)
    {T : Fin nGrp → Finset OctreeNode} (hT : ∀ k, IsCompleteLeafCut (T k)) :
    splittingFactor hn T = 1 ↔
      ∀ k₁ k₂ : Fin nGrp, k₁ ≠ k₂ → ∀ u ∈ T k₁, ∀ v ∈ T k₂, NoOctreeOverlap u v := by
  rw [splittingFactor_eq_one_iff hn hT]
  constructor
  · rintro ⟨hm_eq, hdisj⟩ k₁ k₂ hne u hu v hv
    have hm_pf : IsPrefixFree (mergedLeafCut hn T) := (isCompleteLeafCut_mergedLeafCut hn hT).1
    have hu_m : u ∈ mergedLeafCut hn T :=
      hm_eq ▸ Finset.mem_biUnion.mpr ⟨k₁, Finset.mem_univ k₁, hu⟩
    have hv_m : v ∈ mergedLeafCut hn T :=
      hm_eq ▸ Finset.mem_biUnion.mpr ⟨k₂, Finset.mem_univ k₂, hv⟩
    refine ⟨fun huv ↦ ?_, fun hvu ↦ ?_⟩
    · have heq := hm_pf u hu_m v hv_m huv
      exact Finset.disjoint_left.mp (hdisj k₁ k₂ hne) hu (heq ▸ hv)
    · have heq := hm_pf v hv_m u hu_m hvu
      exact Finset.disjoint_left.mp (hdisj k₁ k₂ hne) (heq ▸ hu) hv
  · intro hno
    have hdisj : ∀ k₁ k₂ : Fin nGrp, k₁ ≠ k₂ → Disjoint (T k₁) (T k₂) := by
      intro k₁ k₂ hne
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      exact (hno k₁ k₂ hne u hu1 u hu2).1 (List.prefix_refl u)
    refine ⟨Finset.eq_of_subset_of_card_le (mergedLeafCut_subset_biUnion hn T) ?_, hdisj⟩
    have hsub_rev : Finset.univ.biUnion T ⊆ mergedLeafCut hn T := by
      intro u hu
      obtain ⟨k₁, _, hu1⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨w, hw, huw⟩ := exists_descendant_in_mergedLeafCut hn hT k₁ hu1
      obtain ⟨k₂, _, hw2⟩ := Finset.mem_biUnion.mp (mergedLeafCut_subset_biUnion hn T hw)
      by_cases hne : k₁ = k₂
      · subst hne
        have heq := (hT k₁).1 u hu1 w hw2 huw
        exact heq ▸ hw
      · exact ((hno k₁ k₂ hne u hu1 w hw2).1 huw).elim
    exact Finset.card_le_card hsub_rev

/-- When `splittingFactor hn T = 1`, any two distinct orbital-group meshes are disjoint. -/
theorem disjoint_of_splittingFactor_eq_one {nGrp : ℕ} (hn : 1 ≤ nGrp)
    {T : Fin nGrp → Finset OctreeNode} (hT : ∀ k, IsCompleteLeafCut (T k))
    (hsf : splittingFactor hn T = 1) {k₁ k₂ : Fin nGrp} (hne : k₁ ≠ k₂) :
    Disjoint (T k₁) (T k₂) :=
  ((splittingFactor_eq_one_iff hn hT).mp hsf).2 k₁ k₂ hne

private lemma eq_of_refinement_and_card_eq {A M : Finset OctreeNode}
    (hA : IsCompleteLeafCut A) (hM : IsCompleteLeafCut M)
    (href : ∀ u ∈ A, ∃ w ∈ M, u <+: w) (hcard : A.card = M.card) :
    A = M := by
  let g : OctreeNode → OctreeNode :=
    fun u ↦ if hu : u ∈ A then Classical.choose (href u hu) else []
  have hgM : ∀ u ∈ A, g u ∈ M := fun u hu ↦ by
    dsimp [g]; split_ifs; exact (Classical.choose_spec (href u hu)).1
  have hgu : ∀ u ∈ A, u <+: g u := fun u hu ↦ by
    dsimp [g]; split_ifs; exact (Classical.choose_spec (href u hu)).2
  have himg_sub : A.image g ⊆ M := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    exact hgM u hu
  have himg_eq : A.image g = M :=
    Finset.eq_of_subset_of_card_le himg_sub
      (by rw [Finset.card_image_of_injOn (injOn_of_prefixFree_descendant hA.1 hgu), hcard])
  have hsub : A ⊆ M := by
    intro u hu
    have hgu_mem : g u ∈ M := hgM u hu
    by_contra huM
    have hne : u ≠ g u := fun h ↦ huM (h ▸ hgu_mem)
    have hstrict : IsStrictOctreeAncestor u (g u) := ⟨hgu u hu, hne⟩
    obtain ⟨c₀, hc₀⟩ := isOctreeAncestor_child_iff hstrict
    let c₁ : Fin 8 := if c₀ = 0 then 1 else 0
    have hc_ne : c₀ ≠ c₁ := by
      dsimp [c₁]
      split_ifs with h0
      · exact h0 ▸ (by decide : (0 : Fin 8) ≠ 1)
      · exact h0
    obtain ⟨d, hd⟩ := hM.2 (extendBranch (octreeChild u c₁))
    rw [← branchPrefix_def] at hd
    let w₁ := branchPrefix (extendBranch (octreeChild u c₁)) d
    have hd_ge : (octreeChild u c₁).length ≤ d := by
      by_contra hlt
      have hd_lt : d < (octreeChild u c₁).length := by omega
      have hw₁_pref : w₁ <+: octreeChild u c₁ :=
        branchPrefix_extendBranch_prefix_of_le (octreeChild u c₁) hd_lt.le
      have hw₁_le_u : w₁.length ≤ u.length := by
        simp only [w₁, branchPrefix_length, octreeChild_length] at *
        omega
      have hw₁_u : w₁ <+: u := by
        rcases hw₁_pref with ⟨t, ht⟩
        exact prefix_of_append_eq_of_le_length (ht.trans (octreeChild_def u c₁)) hw₁_le_u
      have hw₁_gu : w₁ <+: g u := hw₁_u.trans (hgu u hu)
      have hw₁_eq_gu := hM.1 w₁ hd (g u) hgu_mem hw₁_gu
      have hlen1 := length_lt_of_isStrictOctreeAncestor hstrict
      have hlen2 : w₁.length = (g u).length := congrArg List.length hw₁_eq_gu
      omega
    have hw₁_child : octreeChild u c₁ <+: w₁ :=
      prefix_branchPrefix_extendBranch_of_ge (octreeChild u c₁) hd_ge
    have hw₁_mem : w₁ ∈ M := hd
    rw [← himg_eq, Finset.mem_image] at hw₁_mem
    obtain ⟨u', hu', hgu'_eq⟩ := hw₁_mem
    have hu'_w₁ : u' <+: w₁ := hgu'_eq ▸ hgu u' hu'
    have hu_w₁ : u <+: w₁ := (isOctreeAncestor_octreeChild u c₁).trans hw₁_child
    have hu'_eq_u : u' = u := by
      rcases octreeNode_trichotomy u' u with rfl | (h1 | h2) | hno
      · rfl
      · exact hA.1 u' hu' u hu h1.1
      · exact (hA.1 u hu u' hu' h2.1).symm
      · rcases hu'_w₁ with ⟨t₁, ht₁⟩
        rcases hu_w₁ with ⟨t₂, ht₂⟩
        rcases le_total u'.length u.length with hle | hle
        · exact (hno.1 (prefix_of_append_eq_of_le_length (ht₁.trans ht₂.symm) hle)).elim
        · exact (hno.2 (prefix_of_append_eq_of_le_length (ht₂.trans ht₁.symm) hle)).elim
    have hgu_eq_w₁ : g u = w₁ := by rw [← hu'_eq_u, hgu'_eq]
    have hc₀_w₁ : octreeChild u c₀ <+: w₁ := hgu_eq_w₁ ▸ hc₀
    rcases hc₀_w₁ with ⟨t₀, ht₀⟩
    rcases hw₁_child with ⟨t₁, ht₁⟩
    have hidx0 : (octreeChild u c₀ ++ t₀)[u.length]? = some c₀ := by simp [octreeChild_def]
    have hidx1 : (octreeChild u c₁ ++ t₁)[u.length]? = some c₁ := by simp [octreeChild_def]
    rw [ht₀] at hidx0
    rw [ht₁] at hidx1
    rw [hidx0] at hidx1
    exact hc_ne (Option.some.inj hidx1)
  exact Finset.eq_of_subset_of_card_le hsub (by omega)

/-- Lower equality characterization (`eq:split-factor`, line 755): `splittingFactor hn T = 1 / nGrp`
iff all `nGrp` orbital-group meshes are identical. -/
theorem splittingFactor_eq_one_div_iff {nGrp : ℕ} (hn : 1 ≤ nGrp)
    {T : Fin nGrp → Finset OctreeNode} (hT : ∀ k, IsCompleteLeafCut (T k)) :
    splittingFactor hn T = (1 : ℝ) / nGrp ↔ ∀ k₁ k₂ : Fin nGrp, T k₁ = T k₂ := by
  rw [splittingFactor_def]
  have hn_pos : (0 : ℝ) < nGrp := Nat.cast_pos.mpr hn
  have hsum_pos_nat : 0 < ∑ k : Fin nGrp, (T k).card := sum_card_pos_of_isCompleteLeafCut hn hT
  have hsum_pos : (0 : ℝ) < ∑ k : Fin nGrp, ((T k).card : ℝ) := by
    exact_mod_cast hsum_pos_nat
  rw [div_eq_div_iff hsum_pos.ne' hn_pos.ne', one_mul]
  constructor
  · intro heq
    have heq_nat : (mergedLeafCut hn T).card * nGrp = ∑ k : Fin nGrp, (T k).card := by
      exact_mod_cast heq
    have hsum_eq : ∑ k : Fin nGrp, (T k).card = ∑ _k : Fin nGrp, (mergedLeafCut hn T).card := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm, heq_nat]
    have hcard_eq : ∀ k : Fin nGrp, (T k).card = (mergedLeafCut hn T).card := by
      have hall :=
        (Finset.sum_eq_sum_iff_of_le (fun k _ ↦ card_le_mergedLeafCut hn hT k)).mp hsum_eq
      exact fun k ↦ hall k (Finset.mem_univ k)
    have hTk_eq : ∀ k : Fin nGrp, T k = mergedLeafCut hn T := fun k ↦
      eq_of_refinement_and_card_eq (hT k) (isCompleteLeafCut_mergedLeafCut hn hT)
        (fun _ hu ↦ exists_descendant_in_mergedLeafCut hn hT k hu) (hcard_eq k)
    intro k₁ k₂
    rw [hTk_eq k₁, hTk_eq k₂]
  · intro hall
    have hk₀ : Fin nGrp := ⟨0, hn⟩
    have hlist : List.ofFn T = List.replicate nGrp (T hk₀) := by
      apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂
        simp [hall ⟨i, by simpa using hi₁⟩ hk₀]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : nGrp ≠ 0)
    have hm_eq : mergedLeafCut hn T = T hk₀ := by
      rw [mergedLeafCut_eq_mergeList, hlist]
      exact mergeList_const_eq (hT hk₀).1 m
    have hsum_eq : ∑ k : Fin (m + 1), (T k).card = (T hk₀).card * (m + 1) := by
      simp only [hall _ hk₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_comm]
    have heq_nat : (mergedLeafCut hn T).card * (m + 1) = ∑ k : Fin (m + 1), (T k).card := by
      rw [hm_eq, hsum_eq]
    exact_mod_cast heq_nat

/-! ### 5. Twin-Tetrahedron and Four-Tetrahedron $C^0$-Conforming Closure Bases (`fig:twin-tet`) -/

/-- Barycentric coordinates on tetrahedron $ABCD$ of the 5 interpolation nodes $A, B, C, D, E$
of the twin-tetrahedron (`fig:twin-tet`, left), where $E$ is the midpoint of edge $BC$. -/
@[expose] def twinTetNode : Fin 5 → Fin 4 → ℝ
  | 0 => ![1, 0, 0, 0]
  | 1 => ![0, 1, 0, 0]
  | 2 => ![0, 0, 1, 0]
  | 3 => ![0, 0, 0, 1]
  | 4 => ![0, 1 / 2, 1 / 2, 0]

/-- Unfolding equation for `twinTetNode`. -/
theorem twinTetNode_def :
    twinTetNode = fun
      | (0 : Fin 5) => ![1, 0, 0, 0]
      | (1 : Fin 5) => ![0, 1, 0, 0]
      | (2 : Fin 5) => ![0, 0, 1, 0]
      | (3 : Fin 5) => ![0, 0, 0, 1]
      | (4 : Fin 5) => ![0, 1 / 2, 1 / 2, 0] := rfl

/-- The 5 piecewise-affine $C^0$-conforming nodal basis functions on the twin-tetrahedron
$ABED \cup AECD$ (`fig:twin-tet`, left) in barycentric coordinates $\lambda = (\lambda_i)_i$. -/
@[expose] def twinTetBasis : Fin 5 → (Fin 4 → ℝ) → ℝ
  | 0 => fun lam ↦ lam 0
  | 1 => fun lam ↦ max (lam 1 - lam 2) 0
  | 2 => fun lam ↦ max (lam 2 - lam 1) 0
  | 3 => fun lam ↦ lam 3
  | 4 => fun lam ↦ 2 * min (lam 1) (lam 2)

/-- Unfolding equation for `twinTetBasis`. -/
theorem twinTetBasis_def :
    twinTetBasis = fun
      | (0 : Fin 5) => fun lam ↦ lam 0
      | (1 : Fin 5) => fun lam ↦ max (lam 1 - lam 2) 0
      | (2 : Fin 5) => fun lam ↦ max (lam 2 - lam 1) 0
      | (3 : Fin 5) => fun lam ↦ lam 3
      | (4 : Fin 5) => fun lam ↦ 2 * min (lam 1) (lam 2) := rfl

/-- Global continuity ($C^0$-conformity across the shared internal face $\lambda_1 = \lambda_2$)
of every twin-tetrahedron nodal basis function. -/
theorem continuous_twinTetBasis (p : Fin 5) : Continuous (twinTetBasis p) := by
  fin_cases p <;> dsimp [twinTetBasis] <;> fun_prop

/-- Kronecker-delta interpolation property of `twinTetBasis` at the 5 nodes $A, B, C, D, E$. -/
theorem twinTetBasis_node (p q : Fin 5) :
    twinTetBasis p (twinTetNode q) = if p = q then 1 else 0 := by
  fin_cases p <;> fin_cases q <;> norm_num [twinTetBasis, twinTetNode]

/-- Partition of unity for `twinTetBasis` on the affine hyperplane $\sum_{i=0}^3 \lambda_i = 1$. -/
theorem sum_twinTetBasis {lam : Fin 4 → ℝ} (hsum : ∑ i : Fin 4, lam i = 1) :
    ∑ p : Fin 5, twinTetBasis p lam = 1 := by
  rw [Fin.sum_univ_five]
  rw [Fin.sum_univ_four] at hsum
  dsimp [twinTetBasis]
  rcases le_total (lam 1) (lam 2) with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h), min_eq_left h]
    linarith
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), min_eq_right h]
    linarith

/-- Nonnegativity of `twinTetBasis` on the reference simplex $\lambda_i \ge 0$. -/
theorem twinTetBasis_nonneg {lam : Fin 4 → ℝ} (hnonneg : ∀ i : Fin 4, 0 ≤ lam i) (p : Fin 5) :
    0 ≤ twinTetBasis p lam := by
  fin_cases p <;> dsimp [twinTetBasis]
  · exact hnonneg 0
  · exact le_max_right _ _
  · exact le_max_right _ _
  · exact hnonneg 3
  · exact mul_nonneg (by norm_num) (le_min (hnonneg 1) (hnonneg 2))

/-- Support localization on sub-tetrahedron $ABED$ ($\lambda_2 \le \lambda_1$): $\phi_C = 0$. -/
theorem twinTetBasis_two_eq_zero_of_le {lam : Fin 4 → ℝ} (h : lam 2 ≤ lam 1) :
    twinTetBasis 2 lam = 0 := by
  dsimp [twinTetBasis]
  exact max_eq_right (sub_nonpos.mpr h)

/-- Support localization on sub-tetrahedron $AECD$ ($\lambda_1 \le \lambda_2$): $\phi_B = 0$. -/
theorem twinTetBasis_one_eq_zero_of_le {lam : Fin 4 → ℝ} (h : lam 1 ≤ lam 2) :
    twinTetBasis 1 lam = 0 := by
  dsimp [twinTetBasis]
  exact max_eq_right (sub_nonpos.mpr h)

/-- Barycentric coordinates on tetrahedron $ABCD$ of the 7 interpolation nodes
$A, B, C, D, E, F, G$ of the four-tetrahedron (`fig:twin-tet`, right), where $E, F, G$ bisect
edges $BC, CD, DB$. -/
@[expose] def fourTetNode : Fin 7 → Fin 4 → ℝ
  | 0 => ![1, 0, 0, 0]
  | 1 => ![0, 1, 0, 0]
  | 2 => ![0, 0, 1, 0]
  | 3 => ![0, 0, 0, 1]
  | 4 => ![0, 1 / 2, 1 / 2, 0]
  | 5 => ![0, 0, 1 / 2, 1 / 2]
  | 6 => ![0, 1 / 2, 0, 1 / 2]

/-- Unfolding equation for `fourTetNode`. -/
theorem fourTetNode_def :
    fourTetNode = fun
      | (0 : Fin 7) => ![1, 0, 0, 0]
      | (1 : Fin 7) => ![0, 1, 0, 0]
      | (2 : Fin 7) => ![0, 0, 1, 0]
      | (3 : Fin 7) => ![0, 0, 0, 1]
      | (4 : Fin 7) => ![0, 1 / 2, 1 / 2, 0]
      | (5 : Fin 7) => ![0, 0, 1 / 2, 1 / 2]
      | (6 : Fin 7) => ![0, 1 / 2, 0, 1 / 2] := rfl

/-- The 7 piecewise-affine $C^0$-conforming nodal basis functions on the four-tetrahedron
$ABGE \cup AECF \cup AGFD \cup AEFG$ (`fig:twin-tet`, right) in barycentric coordinates. -/
@[expose] def fourTetBasis : Fin 7 → (Fin 4 → ℝ) → ℝ
  | 0 => fun lam ↦ lam 0
  | 1 => fun lam ↦ max (lam 1 - lam 2 - lam 3) 0
  | 2 => fun lam ↦ max (lam 2 - lam 1 - lam 3) 0
  | 3 => fun lam ↦ max (lam 3 - lam 1 - lam 2) 0
  | 4 => fun lam ↦ lam 1 + lam 2 - lam 3 -
      max (lam 1 - lam 2 - lam 3) 0 - max (lam 2 - lam 1 - lam 3) 0 +
      max (lam 3 - lam 1 - lam 2) 0
  | 5 => fun lam ↦ lam 2 + lam 3 - lam 1 -
      max (lam 2 - lam 1 - lam 3) 0 - max (lam 3 - lam 1 - lam 2) 0 +
      max (lam 1 - lam 2 - lam 3) 0
  | 6 => fun lam ↦ lam 3 + lam 1 - lam 2 -
      max (lam 3 - lam 1 - lam 2) 0 - max (lam 1 - lam 2 - lam 3) 0 +
      max (lam 2 - lam 1 - lam 3) 0

/-- Unfolding equation for `fourTetBasis`. -/
theorem fourTetBasis_def :
    fourTetBasis = fun
      | (0 : Fin 7) => fun lam ↦ lam 0
      | (1 : Fin 7) => fun lam ↦ max (lam 1 - lam 2 - lam 3) 0
      | (2 : Fin 7) => fun lam ↦ max (lam 2 - lam 1 - lam 3) 0
      | (3 : Fin 7) => fun lam ↦ max (lam 3 - lam 1 - lam 2) 0
      | (4 : Fin 7) => fun lam ↦ lam 1 + lam 2 - lam 3 -
          max (lam 1 - lam 2 - lam 3) 0 - max (lam 2 - lam 1 - lam 3) 0 +
          max (lam 3 - lam 1 - lam 2) 0
      | (5 : Fin 7) => fun lam ↦ lam 2 + lam 3 - lam 1 -
          max (lam 2 - lam 1 - lam 3) 0 - max (lam 3 - lam 1 - lam 2) 0 +
          max (lam 1 - lam 2 - lam 3) 0
      | (6 : Fin 7) => fun lam ↦ lam 3 + lam 1 - lam 2 -
          max (lam 3 - lam 1 - lam 2) 0 - max (lam 1 - lam 2 - lam 3) 0 +
          max (lam 2 - lam 1 - lam 3) 0 := rfl

/-- Global continuity ($C^0$-conformity across all internal faces of the four-tetrahedron
closure) of every nodal basis function in `fourTetBasis`. -/
theorem continuous_fourTetBasis (p : Fin 7) : Continuous (fourTetBasis p) := by
  fin_cases p <;> dsimp [fourTetBasis] <;> fun_prop

/-- Kronecker-delta interpolation property of `fourTetBasis` at the 7 nodes
$A, B, C, D, E, F, G$. -/
theorem fourTetBasis_node (p q : Fin 7) :
    fourTetBasis p (fourTetNode q) = if p = q then 1 else 0 := by
  fin_cases p <;> fin_cases q <;> norm_num [fourTetBasis, fourTetNode]

/-- Partition of unity for `fourTetBasis` on the affine hyperplane $\sum_{i=0}^3 \lambda_i = 1$. -/
theorem sum_fourTetBasis {lam : Fin 4 → ℝ} (hsum : ∑ i : Fin 4, lam i = 1) :
    ∑ p : Fin 7, fourTetBasis p lam = 1 := by
  rw [Fin.sum_univ_seven]
  rw [Fin.sum_univ_four] at hsum
  dsimp [fourTetBasis]
  linarith

private lemma fourTet_midpoint_piece_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ a + b - c - max (a - b - c) 0 - max (b - a - c) 0 + max (c - a - b) 0 := by
  rcases le_total a (b + c) with h1 | h1 <;>
    rcases le_total b (a + c) with h2 | h2 <;>
    rcases le_total c (a + b) with h3 | h3
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
    linarith
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]
    linarith
  · rw [max_eq_right (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]
    linarith
  · rw [max_eq_right (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
    linarith
  · rw [max_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
    linarith
  · rw [max_eq_left (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]
    linarith
  · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]
    linarith
  · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
    linarith

/-- Nonnegativity of `fourTetBasis` on the reference simplex $\lambda_i \ge 0$. -/
theorem fourTetBasis_nonneg {lam : Fin 4 → ℝ} (hnonneg : ∀ i : Fin 4, 0 ≤ lam i) (p : Fin 7) :
    0 ≤ fourTetBasis p lam := by
  fin_cases p <;> dsimp [fourTetBasis]
  · exact hnonneg 0
  · exact le_max_right _ _
  · exact le_max_right _ _
  · exact le_max_right _ _
  · exact fourTet_midpoint_piece_nonneg (hnonneg 1) (hnonneg 2) (hnonneg 3)
  · have h := fourTet_midpoint_piece_nonneg (hnonneg 2) (hnonneg 3) (hnonneg 1)
    have heq : lam 2 - lam 3 - lam 1 = lam 2 - lam 1 - lam 3 := by ring
    have heq2 : lam 3 - lam 2 - lam 1 = lam 3 - lam 1 - lam 2 := by ring
    rwa [heq, heq2] at h
  · have h := fourTet_midpoint_piece_nonneg (hnonneg 3) (hnonneg 1) (hnonneg 2)
    have heq : lam 1 - lam 3 - lam 2 = lam 1 - lam 2 - lam 3 := by ring
    have heq2 : lam 2 - lam 3 - lam 1 = lam 2 - lam 1 - lam 3 := by ring
    rwa [heq, heq2] at h

private lemma fourTet_corner_support_aux {a b c : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (h : b + c ≤ a) :
    max (b - a - c) 0 = 0 ∧ max (c - b - a) 0 = 0 ∧
      max (a - b - c) 0 = a - b - c := by
  exact ⟨max_eq_right (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)⟩

/-- Support localization on sub-tetrahedron $ABGE$ ($\lambda_2 + \lambda_3 \le \lambda_1$,
$\lambda_i \ge 0$): $\phi_C = \phi_D = \phi_F = 0$. -/
theorem fourTetBasis_support_ABGE {lam : Fin 4 → ℝ}
    (hnonneg : ∀ i : Fin 4, 0 ≤ lam i) (h : lam 2 + lam 3 ≤ lam 1) :
    fourTetBasis 2 lam = 0 ∧ fourTetBasis 3 lam = 0 ∧ fourTetBasis 5 lam = 0 := by
  obtain ⟨h2, h3, h1⟩ := fourTet_corner_support_aux (hnonneg 2) (hnonneg 3) h
  have h3' : max (lam 3 - lam 1 - lam 2) 0 = 0 := by
    rwa [show lam 3 - lam 1 - lam 2 = lam 3 - lam 2 - lam 1 from by ring]
  dsimp [fourTetBasis]
  exact ⟨h2, h3', by rw [h2, h3', h1]; ring⟩

/-- Support localization on sub-tetrahedron $AECF$ ($\lambda_1 + \lambda_3 \le \lambda_2$,
$\lambda_i \ge 0$): $\phi_B = \phi_D = \phi_G = 0$. -/
theorem fourTetBasis_support_AECF {lam : Fin 4 → ℝ}
    (hnonneg : ∀ i : Fin 4, 0 ≤ lam i) (h : lam 1 + lam 3 ≤ lam 2) :
    fourTetBasis 1 lam = 0 ∧ fourTetBasis 3 lam = 0 ∧ fourTetBasis 6 lam = 0 := by
  obtain ⟨h1, h3, h2⟩ := fourTet_corner_support_aux (hnonneg 1) (hnonneg 3) h
  dsimp [fourTetBasis]
  exact ⟨h1, h3, by rw [h3, h1, h2]; ring⟩

/-- Support localization on sub-tetrahedron $AGFD$ ($\lambda_1 + \lambda_2 \le \lambda_3$,
$\lambda_i \ge 0$): $\phi_B = \phi_C = \phi_E = 0$. -/
theorem fourTetBasis_support_AGFD {lam : Fin 4 → ℝ}
    (hnonneg : ∀ i : Fin 4, 0 ≤ lam i) (h : lam 1 + lam 2 ≤ lam 3) :
    fourTetBasis 1 lam = 0 ∧ fourTetBasis 2 lam = 0 ∧ fourTetBasis 4 lam = 0 := by
  obtain ⟨h1, h2, h3⟩ := fourTet_corner_support_aux (hnonneg 1) (hnonneg 2) h
  have h1' : max (lam 1 - lam 2 - lam 3) 0 = 0 := by
    rwa [show lam 1 - lam 2 - lam 3 = lam 1 - lam 3 - lam 2 from by ring]
  dsimp [fourTetBasis]
  exact ⟨h1', h2, by rw [h1', h2, h3]; ring⟩

/-- Support localization on central sub-tetrahedron $AEFG$ ($\lambda_1 \le \lambda_2 + \lambda_3$,
$\lambda_2 \le \lambda_1 + \lambda_3$, $\lambda_3 \le \lambda_1 + \lambda_2$):
$\phi_B = \phi_C = \phi_D = 0$. -/
theorem fourTetBasis_support_AEFG {lam : Fin 4 → ℝ}
    (h1 : lam 1 ≤ lam 2 + lam 3) (h2 : lam 2 ≤ lam 1 + lam 3) (h3 : lam 3 ≤ lam 1 + lam 2) :
    fourTetBasis 1 lam = 0 ∧ fourTetBasis 2 lam = 0 ∧ fourTetBasis 3 lam = 0 := by
  dsimp [fourTetBasis]
  exact ⟨max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)⟩

end Papers.arxiv_2411_04661
