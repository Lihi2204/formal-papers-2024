module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. G. Bardakov, A. L. Iskra, "Orders of
   products of horizontal class transpositions", arXiv:2409.13341,
   https://arxiv.org/abs/2409.13341. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_13341.ComponentClassification
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Cycle.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Component-Restricted Permutations and Alternating Walk Transitions

This module formalizes the componentwise decomposition of $\tau_1 \cdot \tau_2$
(`s₁.toPerm * s₂.toPerm`) into pairwise disjoint-support permutations indexed by the connected
components of $\Gamma(\tau_1, \tau_2)$, together with the alternating-walk step formulas and
cyclic/linear orbit lemmas used in Section 4 (`\ref{t1}`) of V. G. Bardakov and A. L. Iskra,
*Orders of products of horizontal class transpositions* (`arXiv:2409.13341`), under standard Lean
axioms.

## Main declarations

- `componentZSet`, `componentZSet_disjoint`, `iUnion_componentZSet`,
  `mul_toPerm_bijOn_componentZSet`, `mul_toPerm_apply_of_notMem_range`: integer support slice
  $\mu(C)$ of a connected component `C` and its invariance under $\tau_1 \cdot \tau_2$.
- `componentPermInt`, `componentPermInt_disjoint_permSupport`, `componentPermInt_commute`,
  `mul_toPerm_apply_eq`, `trans_pow_eq_one_iff_forall_componentPermInt`,
  `componentPermInt_injOn`, `componentPermInt_swap`: component-restricted permutation on
  $\mathbb{Z}$, pairwise disjoint supports, pointwise product decomposition, and swap duality.
- `orbit_zpowers_perm_eq_range`, `walk_isLeft_nat`, `walk_even_mu_injOn_nat`,
  `walk_step_backward_four_nat`, `walk_step_forward_four_nat`, `component_swap_supp`,
  `fin_cycle_forward_props`, `fin_cycle_backward_props`, `int_line_forward_props`,
  `int_line_backward_props`: alternating-walk transitions and cyclic/linear orbit helpers.

## Source correspondence

- `main.tex`, Section 4 (`\label{t1}`): lines 433–517.
-/

@[expose] public section

namespace Papers.arxiv_2409_13341

open Equiv Function

/-! ### 1. Component integer support slices and restricted permutations -/

/-- The subset $\mu(C) \subseteq \mathbb{Z}$ covered by the vertices of a connected component `C`
of `ctGraph s₁ s₂`. -/
def componentZSet (s₁ s₂ : ClassTranspositionSpec)
    (C : (ctGraph s₁ s₂).ConnectedComponent) : Set ℤ :=
  ctVertexMu s₁ s₂ '' C.supp

theorem componentZSet_def (s₁ s₂ : ClassTranspositionSpec)
    (C : (ctGraph s₁ s₂).ConnectedComponent) :
    componentZSet s₁ s₂ C = ctVertexMu s₁ s₂ '' C.supp := rfl

theorem mem_componentZSet (s₁ s₂ : ClassTranspositionSpec)
    (C : (ctGraph s₁ s₂).ConnectedComponent) (z : ℤ) :
    z ∈ componentZSet s₁ s₂ C ↔ ∃ v ∈ C.supp, ctVertexMu s₁ s₂ v = z := Iff.rfl

theorem componentZSet_nonempty (s₁ s₂ : ClassTranspositionSpec)
    (C : (ctGraph s₁ s₂).ConnectedComponent) :
    (componentZSet s₁ s₂ C).Nonempty := by
  obtain ⟨v, hv⟩ := C.nonempty_supp
  exact ⟨ctVertexMu s₁ s₂ v, v, hv, rfl⟩

theorem mem_componentZSet_of_mem_supp {s₁ s₂ : ClassTranspositionSpec}
    {C : (ctGraph s₁ s₂).ConnectedComponent} {v : CTVertex} (hv : v ∈ C.supp) :
    ctVertexMu s₁ s₂ v ∈ componentZSet s₁ s₂ C :=
  ⟨v, hv, rfl⟩

/-- Distinct connected components of `ctGraph s₁ s₂` have disjoint $\mu$-images in $\mathbb{Z}$. -/
theorem componentZSet_disjoint (s₁ s₂ : ClassTranspositionSpec)
    {C₁ C₂ : (ctGraph s₁ s₂).ConnectedComponent} (hne : C₁ ≠ C₂) :
    Disjoint (componentZSet s₁ s₂ C₁) (componentZSet s₁ s₂ C₂) := by
  rw [Set.disjoint_left]
  rintro z ⟨v₁, hv₁, rfl⟩ ⟨v₂, hv₂, hmu⟩
  apply hne
  have hv₂_in_C₁ : v₂ ∈ C₁.supp := by
    rcases eq_or_ne v₁ v₂ with rfl | hne_v
    · exact hv₁
    · exact C₁.mem_supp_of_adj_mem_supp hv₁
        (Or.inl (ctType1Adj_of_ctVertexMu_eq hne_v hmu.symm))
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv₂ hv₂_in_C₁
  exact hv₂_in_C₁.symm.trans hv₂

/-- The union of `componentZSet s₁ s₂ C` over all connected components `C` equals
`Set.range (ctVertexMu s₁ s₂)`. -/
theorem iUnion_componentZSet (s₁ s₂ : ClassTranspositionSpec) :
    (⋃ C : (ctGraph s₁ s₂).ConnectedComponent, componentZSet s₁ s₂ C) =
      Set.range (ctVertexMu s₁ s₂) := by
  ext z
  simp only [Set.mem_iUnion, mem_componentZSet, Set.mem_range]
  constructor
  · rintro ⟨_, v, _, rfl⟩; exact ⟨v, rfl⟩
  · rintro ⟨v, rfl⟩
    exact ⟨(ctGraph s₁ s₂).connectedComponentMk v, v,
      by rw [SimpleGraph.ConnectedComponent.mem_supp_iff], rfl⟩

theorem toPerm_fst_mem_componentZSet (s₁ s₂ : ClassTranspositionSpec)
    (C : (ctGraph s₁ s₂).ConnectedComponent) {z : ℤ} (hz : z ∈ componentZSet s₁ s₂ C) :
    s₁.toPerm z ∈ componentZSet s₁ s₂ C := by
  obtain ⟨v, hv_supp, rfl⟩ := hz
  by_cases hv : v.isLeft = true
  · rw [← ctVertexMu_type2Neighbor_of_left s₁ s₂ hv]
    exact mem_componentZSet_of_mem_supp
      (C.mem_supp_of_adj_mem_supp hv_supp (ctGraph_adj_type2Neighbor s₁ s₂ v))
  · have hvF : v.isLeft = false := Bool.eq_false_iff.mpr hv
    cases ht1 : type1Neighbor? s₁ s₂ v with
    | none =>
      rw [toPerm_fst_ctVertexMu_of_type1Neighbor?_eq_none hvF ht1]
      exact mem_componentZSet_of_mem_supp hv_supp
    | some u =>
      have hu_supp : u ∈ C.supp :=
        C.mem_supp_of_adj_mem_supp hv_supp (ctGraph_adj_of_type1Neighbor? ht1)
      have huT : u.isLeft = true := by rw [type1Neighbor?_isLeft ht1, hvF]; rfl
      rw [type1Neighbor?_ctVertexMu ht1, ← ctVertexMu_type2Neighbor_of_left s₁ s₂ huT]
      exact mem_componentZSet_of_mem_supp
        (C.mem_supp_of_adj_mem_supp hu_supp (ctGraph_adj_type2Neighbor s₁ s₂ u))

theorem toPerm_snd_mem_componentZSet (s₁ s₂ : ClassTranspositionSpec)
    (C : (ctGraph s₁ s₂).ConnectedComponent) {z : ℤ} (hz : z ∈ componentZSet s₁ s₂ C) :
    s₂.toPerm z ∈ componentZSet s₁ s₂ C := by
  obtain ⟨v, hv_supp, rfl⟩ := hz
  by_cases hv : v.isLeft = false
  · rw [← ctVertexMu_type2Neighbor_of_right s₁ s₂ hv]
    exact mem_componentZSet_of_mem_supp
      (C.mem_supp_of_adj_mem_supp hv_supp (ctGraph_adj_type2Neighbor s₁ s₂ v))
  · have hvT : v.isLeft = true := Bool.eq_true_of_not_eq_false hv
    cases ht1 : type1Neighbor? s₁ s₂ v with
    | none =>
      rw [toPerm_snd_ctVertexMu_of_type1Neighbor?_eq_none hvT ht1]
      exact mem_componentZSet_of_mem_supp hv_supp
    | some u =>
      have hu_supp : u ∈ C.supp :=
        C.mem_supp_of_adj_mem_supp hv_supp (ctGraph_adj_of_type1Neighbor? ht1)
      have huF : u.isLeft = false := by rw [type1Neighbor?_isLeft ht1, hvT]; rfl
      rw [type1Neighbor?_ctVertexMu ht1, ← ctVertexMu_type2Neighbor_of_right s₁ s₂ huF]
      exact mem_componentZSet_of_mem_supp
        (C.mem_supp_of_adj_mem_supp hu_supp (ctGraph_adj_type2Neighbor s₁ s₂ u))

theorem mul_toPerm_mem_componentZSet (s₁ s₂ : ClassTranspositionSpec)
    (C : (ctGraph s₁ s₂).ConnectedComponent) {z : ℤ} (hz : z ∈ componentZSet s₁ s₂ C) :
    (s₁.toPerm * s₂.toPerm) z ∈ componentZSet s₁ s₂ C := by
  rw [Perm.mul_apply]
  exact toPerm_fst_mem_componentZSet s₁ s₂ C (toPerm_snd_mem_componentZSet s₁ s₂ C hz)

theorem mul_toPerm_symm_apply (s₁ s₂ : ClassTranspositionSpec) (z : ℤ) :
    (s₁.toPerm * s₂.toPerm).symm z = s₂.toPerm (s₁.toPerm z) := by
  apply (s₁.toPerm * s₂.toPerm).injective
  simp [Perm.mul_apply]

theorem mul_toPerm_symm_mem_componentZSet (s₁ s₂ : ClassTranspositionSpec)
    (C : (ctGraph s₁ s₂).ConnectedComponent) {z : ℤ} (hz : z ∈ componentZSet s₁ s₂ C) :
    (s₁.toPerm * s₂.toPerm).symm z ∈ componentZSet s₁ s₂ C := by
  rw [mul_toPerm_symm_apply]
  exact toPerm_snd_mem_componentZSet s₁ s₂ C (toPerm_fst_mem_componentZSet s₁ s₂ C hz)

/-- The product `s₁.toPerm * s₂.toPerm` maps each component slice `componentZSet s₁ s₂ C`
bijectively onto itself. -/
theorem mul_toPerm_bijOn_componentZSet (s₁ s₂ : ClassTranspositionSpec)
    (C : (ctGraph s₁ s₂).ConnectedComponent) :
    Set.BijOn (s₁.toPerm * s₂.toPerm) (componentZSet s₁ s₂ C) (componentZSet s₁ s₂ C) :=
  ⟨fun _ hz ↦ mul_toPerm_mem_componentZSet s₁ s₂ C hz,
   fun _ _ _ _ h ↦ (s₁.toPerm * s₂.toPerm).injective h,
   fun z hz ↦
     ⟨(s₁.toPerm * s₂.toPerm).symm z, mul_toPerm_symm_mem_componentZSet s₁ s₂ C hz, by simp⟩⟩

/-- Every integer outside `Set.range (ctVertexMu s₁ s₂)` is fixed by `s₁.toPerm * s₂.toPerm`. -/
theorem mul_toPerm_apply_of_notMem_range (s₁ s₂ : ClassTranspositionSpec) {z : ℤ}
    (hz : z ∉ Set.range (ctVertexMu s₁ s₂)) :
    (s₁.toPerm * s₂.toPerm) z = z := by
  rw [ctVertexMu_range, Set.mem_union, not_or] at hz
  rw [Perm.mul_apply, s₂.toPerm_apply_eq_self_of_notMem hz.2,
    s₁.toPerm_apply_eq_self_of_notMem hz.1]

/-- The permutation of $\mathbb{Z}$ obtained by restricting `s₁.toPerm * s₂.toPerm` to the
component slice `componentZSet s₁ s₂ C` and acting as the identity outside it. -/
noncomputable def componentPermInt (s₁ s₂ : ClassTranspositionSpec)
    (C : (ctGraph s₁ s₂).ConnectedComponent) : Perm ℤ := by
  classical
  exact
    { toFun := fun z ↦ if z ∈ componentZSet s₁ s₂ C then (s₁.toPerm * s₂.toPerm) z else z
      invFun := fun z ↦ if z ∈ componentZSet s₁ s₂ C then (s₁.toPerm * s₂.toPerm).symm z else z
      left_inv := fun z ↦ by
        dsimp only
        split_ifs with h1 h2
        · exact Equiv.symm_apply_apply _ _
        · exact False.elim (h2 (mul_toPerm_mem_componentZSet s₁ s₂ C h1))
        · rfl
      right_inv := fun z ↦ by
        dsimp only
        split_ifs with h1 h2
        · exact Equiv.apply_symm_apply _ _
        · exact False.elim (h2 (mul_toPerm_symm_mem_componentZSet s₁ s₂ C h1))
        · rfl }

@[simp] theorem componentPermInt_apply_of_mem (s₁ s₂ : ClassTranspositionSpec)
    (C : (ctGraph s₁ s₂).ConnectedComponent) {z : ℤ} (hz : z ∈ componentZSet s₁ s₂ C) :
    componentPermInt s₁ s₂ C z = (s₁.toPerm * s₂.toPerm) z := by
  classical
  change (if z ∈ componentZSet s₁ s₂ C then (s₁.toPerm * s₂.toPerm) z else z) = _
  rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hz))]

@[simp] theorem componentPermInt_apply_of_notMem (s₁ s₂ : ClassTranspositionSpec)
    (C : (ctGraph s₁ s₂).ConnectedComponent) {z : ℤ} (hz : z ∉ componentZSet s₁ s₂ C) :
    componentPermInt s₁ s₂ C z = z := by
  classical
  change (if z ∈ componentZSet s₁ s₂ C then (s₁.toPerm * s₂.toPerm) z else z) = _
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hz h))]

theorem componentPermInt_mem_iff (s₁ s₂ : ClassTranspositionSpec)
    (C : (ctGraph s₁ s₂).ConnectedComponent) (z : ℤ) :
    componentPermInt s₁ s₂ C z ∈ componentZSet s₁ s₂ C ↔ z ∈ componentZSet s₁ s₂ C := by
  by_cases hz : z ∈ componentZSet s₁ s₂ C
  · rw [componentPermInt_apply_of_mem s₁ s₂ C hz]
    exact ⟨fun _ ↦ hz, fun _ ↦ mul_toPerm_mem_componentZSet s₁ s₂ C hz⟩
  · rw [componentPermInt_apply_of_notMem s₁ s₂ C hz]

theorem componentPermInt_pow_apply_of_mem (s₁ s₂ : ClassTranspositionSpec)
    (C : (ctGraph s₁ s₂).ConnectedComponent) (k : ℕ) {z : ℤ}
    (hz : z ∈ componentZSet s₁ s₂ C) :
    ((componentPermInt s₁ s₂ C) ^ k) z = ((s₁.toPerm * s₂.toPerm) ^ k) z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Perm.mul_apply, pow_succ, Perm.mul_apply,
      componentPermInt_apply_of_mem s₁ s₂ C hz,
      ih (mul_toPerm_mem_componentZSet s₁ s₂ C hz)]

theorem componentPermInt_pow_apply_of_notMem (s₁ s₂ : ClassTranspositionSpec)
    (C : (ctGraph s₁ s₂).ConnectedComponent) (k : ℕ) {z : ℤ}
    (hz : z ∉ componentZSet s₁ s₂ C) :
    ((componentPermInt s₁ s₂ C) ^ k) z = z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Perm.mul_apply, componentPermInt_apply_of_notMem s₁ s₂ C hz, ih]

theorem componentPermInt_support_subset (s₁ s₂ : ClassTranspositionSpec)
    (C : (ctGraph s₁ s₂).ConnectedComponent) :
    permSupport (componentPermInt s₁ s₂ C) ⊆ componentZSet s₁ s₂ C := by
  intro z hz
  by_contra hnot
  exact hz (componentPermInt_apply_of_notMem s₁ s₂ C hnot)

/-- Distinct connected components induce permutations with disjoint `permSupport`. -/
theorem componentPermInt_disjoint_permSupport (s₁ s₂ : ClassTranspositionSpec)
    {C₁ C₂ : (ctGraph s₁ s₂).ConnectedComponent} (hne : C₁ ≠ C₂) :
    Disjoint (permSupport (componentPermInt s₁ s₂ C₁))
      (permSupport (componentPermInt s₁ s₂ C₂)) :=
  (componentZSet_disjoint s₁ s₂ hne).mono
    (componentPermInt_support_subset s₁ s₂ C₁) (componentPermInt_support_subset s₁ s₂ C₂)

/-- Component permutations for distinct connected components commute. -/
theorem componentPermInt_commute (s₁ s₂ : ClassTranspositionSpec)
    {C₁ C₂ : (ctGraph s₁ s₂).ConnectedComponent} (hne : C₁ ≠ C₂) :
    Commute (componentPermInt s₁ s₂ C₁) (componentPermInt s₁ s₂ C₂) := by
  have hdisj := Set.disjoint_left.mp (componentPermInt_disjoint_permSupport s₁ s₂ hne)
  ext z
  simp only [Perm.coe_mul, Function.comp_apply]
  by_cases h1 : componentPermInt s₁ s₂ C₁ z = z
  · rw [h1]
    by_cases h2 : componentPermInt s₁ s₂ C₂ z = z
    · rw [h2, h1]
    · have h2' : componentPermInt s₁ s₂ C₂ (componentPermInt s₁ s₂ C₂ z) ≠
          componentPermInt s₁ s₂ C₂ z := fun h ↦ h2 ((componentPermInt s₁ s₂ C₂).injective h)
      by_contra hne1
      exact hdisj hne1 h2'
  · have h2 : componentPermInt s₁ s₂ C₂ z = z := by
      by_contra hne2; exact hdisj h1 hne2
    have h1' : componentPermInt s₁ s₂ C₁ (componentPermInt s₁ s₂ C₁ z) ≠
        componentPermInt s₁ s₂ C₁ z := fun h ↦ h1 ((componentPermInt s₁ s₂ C₁).injective h)
    have h2' : componentPermInt s₁ s₂ C₂ (componentPermInt s₁ s₂ C₁ z) =
        componentPermInt s₁ s₂ C₁ z := by
      by_contra hne2; exact hdisj h1' hne2
    rw [h2, h2']

theorem mul_toPerm_apply_eq_componentPermInt (s₁ s₂ : ClassTranspositionSpec)
    {C : (ctGraph s₁ s₂).ConnectedComponent} {z : ℤ} (hz : z ∈ componentZSet s₁ s₂ C) :
    (s₁.toPerm * s₂.toPerm) z = componentPermInt s₁ s₂ C z :=
  (componentPermInt_apply_of_mem s₁ s₂ C hz).symm

/-- Pointwise decomposition of `s₁.toPerm * s₂.toPerm` across connected components of
`ctGraph s₁ s₂`. -/
theorem mul_toPerm_apply_eq (s₁ s₂ : ClassTranspositionSpec) (z : ℤ) :
    (s₁.toPerm * s₂.toPerm) z =
      @dite _ (z ∈ Set.range (ctVertexMu s₁ s₂)) (Classical.propDecidable _)
        (fun h ↦ componentPermInt s₁ s₂
          ((ctGraph s₁ s₂).connectedComponentMk (Set.mem_range.mp h).choose) z)
        (fun _ ↦ z) := by
  split_ifs with h
  · have hv : (Set.mem_range.mp h).choose ∈
        ((ctGraph s₁ s₂).connectedComponentMk (Set.mem_range.mp h).choose).supp := by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
    have hz : z ∈ componentZSet s₁ s₂
        ((ctGraph s₁ s₂).connectedComponentMk (Set.mem_range.mp h).choose) :=
      ⟨(Set.mem_range.mp h).choose, hv, (Set.mem_range.mp h).choose_spec⟩
    exact mul_toPerm_apply_eq_componentPermInt s₁ s₂ hz
  · exact mul_toPerm_apply_of_notMem_range s₁ s₂ h

/-- Power vanishing criterion: `(s₁.toPerm * s₂.toPerm) ^ k = 1` if and only if every component
permutation has `k`-th power equal to `1`. -/
theorem trans_pow_eq_one_iff_forall_componentPermInt (s₁ s₂ : ClassTranspositionSpec) (k : ℕ) :
    (s₁.toPerm * s₂.toPerm) ^ k = 1 ↔ ∀ C, (componentPermInt s₁ s₂ C) ^ k = 1 := by
  constructor
  · intro hpow C
    ext z
    rw [Perm.one_apply]
    by_cases hz : z ∈ componentZSet s₁ s₂ C
    · rw [componentPermInt_pow_apply_of_mem s₁ s₂ C k hz, hpow, Perm.one_apply]
    · exact componentPermInt_pow_apply_of_notMem s₁ s₂ C k hz
  · intro hall
    ext z
    rw [Perm.one_apply]
    by_cases hz : z ∈ Set.range (ctVertexMu s₁ s₂)
    · obtain ⟨v, rfl⟩ := hz
      let C := (ctGraph s₁ s₂).connectedComponentMk v
      have hvC : ctVertexMu s₁ s₂ v ∈ componentZSet s₁ s₂ C :=
        mem_componentZSet_of_mem_supp (by rw [SimpleGraph.ConnectedComponent.mem_supp_iff])
      rw [← componentPermInt_pow_apply_of_mem s₁ s₂ C k hvC, hall C, Perm.one_apply]
    · have hfix : ∀ m : ℕ, ((s₁.toPerm * s₂.toPerm) ^ m) z = z := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, Perm.mul_apply, mul_toPerm_apply_of_notMem_range s₁ s₂ hz, ih]
      exact hfix k

/-- Injectivity of `C ↦ componentPermInt s₁ s₂ C` on all nontrivial component permutations. -/
theorem componentPermInt_injOn (s₁ s₂ : ClassTranspositionSpec) :
    Set.InjOn (componentPermInt s₁ s₂) {C | componentPermInt s₁ s₂ C ≠ 1} := by
  intro C₁ hC₁ C₂ hC₂ heq
  by_contra hne
  have hex : ∃ z : ℤ, componentPermInt s₁ s₂ C₁ z ≠ z := by
    by_contra hall
    push Not at hall
    exact hC₁ (Perm.ext hall)
  obtain ⟨z, hz⟩ := hex
  have hz₁ : z ∈ componentZSet s₁ s₂ C₁ := by
    by_contra hnot
    exact hz (componentPermInt_apply_of_notMem s₁ s₂ C₁ hnot)
  have hz₂ : z ∉ componentZSet s₁ s₂ C₂ :=
    Set.disjoint_left.mp (componentZSet_disjoint s₁ s₂ hne) hz₁
  have hfix : componentPermInt s₁ s₂ C₂ z = z :=
    componentPermInt_apply_of_notMem s₁ s₂ C₂ hz₂
  exact hz (by rw [heq, hfix])

/-- Swapping `(s₁, s₂)` to `(s₂, s₁)` inverts the component permutation. -/
theorem componentPermInt_swap (s₁ s₂ : ClassTranspositionSpec)
    {C : (ctGraph s₁ s₂).ConnectedComponent} {C' : (ctGraph s₂ s₁).ConnectedComponent}
    (hC' : C'.supp = CTVertex.swap '' C.supp) :
    componentPermInt s₂ s₁ C' = (componentPermInt s₁ s₂ C)⁻¹ := by
  have hZ : componentZSet s₂ s₁ C' = componentZSet s₁ s₂ C := by
    rw [componentZSet_def, hC', ← Set.image_comp]
    ext z; simp [componentZSet_def]
  have hmul_inv : s₂.toPerm * s₁.toPerm = (s₁.toPerm * s₂.toPerm)⁻¹ := by
    rw [mul_inv_rev, ClassTranspositionSpec.toPerm_inv, ClassTranspositionSpec.toPerm_inv]
  ext z
  by_cases hz : z ∈ componentZSet s₁ s₂ C
  · have hz' : z ∈ componentZSet s₂ s₁ C' := hZ ▸ hz
    rw [componentPermInt_apply_of_mem s₂ s₁ C' hz', hmul_inv]
    apply (componentPermInt s₁ s₂ C).injective
    have hinv_mem : (s₁.toPerm * s₂.toPerm).symm z ∈ componentZSet s₁ s₂ C :=
      mul_toPerm_symm_mem_componentZSet s₁ s₂ C hz
    change (componentPermInt s₁ s₂ C) ((s₁.toPerm * s₂.toPerm).symm z) =
      (componentPermInt s₁ s₂ C) ((componentPermInt s₁ s₂ C).symm z)
    rw [componentPermInt_apply_of_mem s₁ s₂ C hinv_mem,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · have hz' : z ∉ componentZSet s₂ s₁ C' := hZ ▸ hz
    rw [componentPermInt_apply_of_notMem s₂ s₁ C' hz']
    apply (componentPermInt s₁ s₂ C).injective
    rw [Perm.inv_def, Equiv.apply_symm_apply, componentPermInt_apply_of_notMem s₁ s₂ C hz]

/-! ### 2. Alternating walk transitions and abstract orbit helpers -/

/-- The `Subgroup.zpowers σ`-orbit of `x` under a permutation `σ` equals
`Set.range (fun n : ℤ ↦ (σ ^ n) x)`. -/
theorem orbit_zpowers_perm_eq_range {α : Type*} (σ : Perm α) (x : α) :
    MulAction.orbit (Subgroup.zpowers σ) x = Set.range (fun n : ℤ ↦ (σ ^ n) x) := by
  ext y
  simp only [MulAction.mem_orbit_iff, Set.mem_range]
  constructor
  · rintro ⟨⟨g, n, rfl⟩, hy⟩
    exact ⟨n, hy⟩
  · rintro ⟨n, hn⟩
    exact ⟨⟨σ ^ n, Subgroup.mem_zpowers_iff.mpr ⟨n, rfl⟩⟩, hn⟩

/-- One step of `s₁.toPerm * s₂.toPerm` at a left vertex with no type-1 neighbor. -/
theorem mul_toPerm_ctVertexMu_of_left_of_t1_none (s₁ s₂ : ClassTranspositionSpec)
    {v : CTVertex} (hv : v.isLeft = true) (ht1 : type1Neighbor? s₁ s₂ v = none) :
    (s₁.toPerm * s₂.toPerm) (ctVertexMu s₁ s₂ v) = ctVertexMu s₁ s₂ (type2Neighbor v) := by
  rw [Perm.mul_apply, toPerm_snd_ctVertexMu_of_type1Neighbor?_eq_none hv ht1,
    ctVertexMu_type2Neighbor_of_left s₁ s₂ hv]

/-- One step of `s₁.toPerm * s₂.toPerm` along a two-edge alternating segment starting at a left
vertex. -/
theorem mul_toPerm_ctVertexMu_of_left_of_t1_some (s₁ s₂ : ClassTranspositionSpec)
    {v w u : CTVertex} (hv : v.isLeft = true)
    (hw : type1Neighbor? s₁ s₂ v = some w)
    (hu : type1Neighbor? s₁ s₂ (type2Neighbor w) = some u) :
    (s₁.toPerm * s₂.toPerm) (ctVertexMu s₁ s₂ v) = ctVertexMu s₁ s₂ (type2Neighbor u) := by
  have hwF : w.isLeft = false := by rw [type1Neighbor?_isLeft hw, hv]; rfl
  have huT : u.isLeft = true := by
    rw [type1Neighbor?_isLeft hu, isLeft_type2Neighbor, hwF]; rfl
  rw [Perm.mul_apply, type1Neighbor?_ctVertexMu hw,
    ← ctVertexMu_type2Neighbor_of_right s₁ s₂ hwF, type1Neighbor?_ctVertexMu hu,
    ctVertexMu_type2Neighbor_of_left s₁ s₂ huT]

/-- One step of `s₁.toPerm * s₂.toPerm` at a right vertex whose type-2 neighbor has no type-1
neighbor. -/
theorem mul_toPerm_ctVertexMu_of_right_of_t1_none (s₁ s₂ : ClassTranspositionSpec)
    {v : CTVertex} (hv : v.isLeft = false)
    (ht1 : type1Neighbor? s₁ s₂ (type2Neighbor v) = none) :
    (s₁.toPerm * s₂.toPerm) (ctVertexMu s₁ s₂ v) = ctVertexMu s₁ s₂ (type2Neighbor v) := by
  have hwF : (type2Neighbor v).isLeft = false := by rw [isLeft_type2Neighbor, hv]
  rw [Perm.mul_apply, ← ctVertexMu_type2Neighbor_of_right s₁ s₂ hv,
    toPerm_fst_ctVertexMu_of_type1Neighbor?_eq_none hwF ht1]

/-- One step of `s₁.toPerm * s₂.toPerm` along a two-edge alternating segment starting at a right
vertex. -/
theorem mul_toPerm_ctVertexMu_of_right_of_t1_some (s₁ s₂ : ClassTranspositionSpec)
    {v u : CTVertex} (hv : v.isLeft = false)
    (hu : type1Neighbor? s₁ s₂ (type2Neighbor v) = some u) :
    (s₁.toPerm * s₂.toPerm) (ctVertexMu s₁ s₂ v) = ctVertexMu s₁ s₂ (type2Neighbor u) := by
  have huT : u.isLeft = true := by
    rw [type1Neighbor?_isLeft hu, isLeft_type2Neighbor, hv]; rfl
  rw [Perm.mul_apply, ← ctVertexMu_type2Neighbor_of_right s₁ s₂ hv,
    type1Neighbor?_ctVertexMu hu, ctVertexMu_type2Neighbor_of_left s₁ s₂ huT]

/-- Bipartite side parity (`isLeft`) along an alternating walk starting on the left. -/
theorem walk_isLeft_nat {s₁ s₂ : ClassTranspositionSpec} {N : ℕ} (f : ℕ → CTVertex)
    (hf0 : (f 0).isLeft = true)
    (hstep : ∀ i < N, if Even i then f (i + 1) = type2Neighbor (f i)
      else type1Neighbor? s₁ s₂ (f i) = some (f (i + 1))) :
    ∀ i ≤ N, (f i).isLeft = decide (i % 4 < 2) := by
  intro i hi
  induction i with
  | zero => simpa using hf0
  | succ i ih =>
    have hs := hstep i (by omega)
    by_cases he : Even i
    · simp only [he, ↓reduceIte] at hs
      rw [hs, isLeft_type2Neighbor, ih (by omega)]
      obtain ⟨k, hk⟩ := he
      have : i % 4 = 0 ∨ i % 4 = 2 := by omega
      rcases this with hm | hm <;> simp [hm, show (i + 1) % 4 = i % 4 + 1 by omega]
    · simp only [he, ↓reduceIte] at hs
      rw [type1Neighbor?_isLeft hs, ih (by omega)]
      obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp he
      have : i % 4 = 1 ∨ i % 4 = 3 := by omega
      rcases this with hm | hm <;> simp [hm, show (i + 1) % 4 = (i % 4 + 1) % 4 by omega]

/-- Injectivity of `m ↦ ctVertexMu s₁ s₂ (f (2 * m))` along a non-backtracking alternating walk
starting at a degree-1 endpoint. -/
theorem walk_even_mu_injOn_nat {s₁ s₂ : ClassTranspositionSpec} {N : ℕ}
    (f : ℕ → CTVertex) (hinj : Set.InjOn f {k | k ≤ N})
    (h0 : type1Neighbor? s₁ s₂ (f 0) = none)
    (hstep : ∀ i < N, if Even i then f (i + 1) = type2Neighbor (f i)
      else type1Neighbor? s₁ s₂ (f i) = some (f (i + 1))) :
    Set.InjOn (fun m : ℕ ↦ ctVertexMu s₁ s₂ (f (2 * m))) {m | 2 * m ≤ N} := by
  intro m₁ hm₁ m₂ hm₂ heq
  simp only [Set.mem_ofPred_eq] at hm₁ hm₂
  by_contra hne
  have hne_v : f (2 * m₁) ≠ f (2 * m₂) := fun h ↦ hne (by have := hinj hm₁ hm₂ h; omega)
  have ht1 := type1Neighbor?_eq_some_of_ctVertexMu_eq hne_v heq
  rcases eq_or_ne m₁ 0 with rfl | hm0
  · rw [h0] at ht1; simp at ht1
  · have hodd : ¬Even (2 * m₁ - 1) := by intro ⟨q, hq⟩; omega
    have hs := hstep (2 * m₁ - 1) (by omega)
    simp only [hodd, ↓reduceIte, show 2 * m₁ - 1 + 1 = 2 * m₁ by omega] at hs
    rw [type1Neighbor?_symm, ht1, Option.some.injEq] at hs
    have := hinj hm₂ (by simp; omega) hs; omega

/-- Backward four-step transition of `s₁.toPerm * s₂.toPerm` on indices `4 * r`. -/
theorem walk_step_backward_four_nat {s₁ s₂ : ClassTranspositionSpec} {N : ℕ}
    (f : ℕ → CTVertex) (hisL : ∀ k ≤ N, (f k).isLeft = decide (k % 4 < 2))
    (hstep : ∀ i < N, if Even i then f (i + 1) = type2Neighbor (f i)
      else type1Neighbor? s₁ s₂ (f i) = some (f (i + 1)))
    {r : ℕ} (hr : 4 * (r + 1) ≤ N) :
    (s₁.toPerm * s₂.toPerm) (ctVertexMu s₁ s₂ (f (4 * (r + 1)))) =
      ctVertexMu s₁ s₂ (f (4 * r)) := by
  have hvL : (f (4 * (r + 1))).isLeft = true := by
    rw [hisL (4 * (r + 1)) hr]; simp [show (4 * (r + 1)) % 4 = 0 by omega]
  have ht1_1 : type1Neighbor? s₁ s₂ (f (4 * (r + 1))) = some (f (4 * r + 3)) := by
    have hodd : ¬Even (4 * r + 3) := by intro ⟨q, hq⟩; omega
    have hs := hstep (4 * r + 3) (by omega)
    simp only [hodd, ↓reduceIte, show 4 * r + 3 + 1 = 4 * (r + 1) by omega] at hs
    rw [type1Neighbor?_symm] at hs; exact hs
  have ht2_1 : type2Neighbor (f (4 * r + 3)) = f (4 * r + 2) := by
    have hev : Even (4 * r + 2) := ⟨2 * r + 1, by ring⟩
    have hs := hstep (4 * r + 2) (by omega)
    simp only [hev, ↓reduceIte, show 4 * r + 2 + 1 = 4 * r + 3 by omega] at hs
    rw [hs, type2Neighbor_type2Neighbor]
  have ht1_2 : type1Neighbor? s₁ s₂ (f (4 * r + 2)) = some (f (4 * r + 1)) := by
    have hodd : ¬Even (4 * r + 1) := by intro ⟨q, hq⟩; omega
    have hs := hstep (4 * r + 1) (by omega)
    simp only [hodd, ↓reduceIte, show 4 * r + 1 + 1 = 4 * r + 2 by omega] at hs
    rw [type1Neighbor?_symm] at hs; exact hs
  have ht2_2 : type2Neighbor (f (4 * r + 1)) = f (4 * r) := by
    have hev : Even (4 * r) := ⟨2 * r, by ring⟩
    have hs := hstep (4 * r) (by omega); simp only [hev, ↓reduceIte] at hs
    rw [hs, type2Neighbor_type2Neighbor]
  rw [mul_toPerm_ctVertexMu_of_left_of_t1_some s₁ s₂ hvL ht1_1 (ht2_1 ▸ ht1_2), ht2_2]

/-- Forward four-step transition of `s₁.toPerm * s₂.toPerm` on indices `4 * r + 2`. -/
theorem walk_step_forward_four_nat {s₁ s₂ : ClassTranspositionSpec} {N : ℕ}
    (f : ℕ → CTVertex) (hisL : ∀ k ≤ N, (f k).isLeft = decide (k % 4 < 2))
    (hstep : ∀ i < N, if Even i then f (i + 1) = type2Neighbor (f i)
      else type1Neighbor? s₁ s₂ (f i) = some (f (i + 1)))
    {r : ℕ} (hr : 4 * (r + 1) + 2 ≤ N) :
    (s₁.toPerm * s₂.toPerm) (ctVertexMu s₁ s₂ (f (4 * r + 2))) =
      ctVertexMu s₁ s₂ (f (4 * (r + 1) + 2)) := by
  have hvF : (f (4 * r + 2)).isLeft = false := by
    rw [hisL (4 * r + 2) (by omega)]; simp [show (4 * r + 2) % 4 = 2 by omega]
  have ht2_1 : type2Neighbor (f (4 * r + 2)) = f (4 * r + 3) := by
    have hev : Even (4 * r + 2) := ⟨2 * r + 1, by ring⟩
    have hs := hstep (4 * r + 2) (by omega)
    simp only [hev, ↓reduceIte, show 4 * r + 2 + 1 = 4 * r + 3 by omega] at hs
    exact hs.symm
  have ht1_1 : type1Neighbor? s₁ s₂ (f (4 * r + 3)) = some (f (4 * (r + 1))) := by
    have hodd : ¬Even (4 * r + 3) := by intro ⟨q, hq⟩; omega
    have hs := hstep (4 * r + 3) (by omega)
    simp only [hodd, ↓reduceIte, show 4 * r + 3 + 1 = 4 * (r + 1) by omega] at hs
    exact hs
  have ht2_2 : type2Neighbor (f (4 * (r + 1))) = f (4 * (r + 1) + 1) := by
    have hev : Even (4 * (r + 1)) := ⟨2 * (r + 1), by ring⟩
    have hs := hstep (4 * (r + 1)) (by omega); simp only [hev, ↓reduceIte] at hs
    exact hs.symm
  have ht1_2 : type1Neighbor? s₁ s₂ (f (4 * (r + 1) + 1)) = some (f (4 * (r + 1) + 2)) := by
    have hodd : ¬Even (4 * (r + 1) + 1) := by intro ⟨q, hq⟩; omega
    have hs := hstep (4 * (r + 1) + 1) (by omega)
    simp only [hodd, ↓reduceIte, show 4 * (r + 1) + 1 + 1 = 4 * (r + 1) + 2 by omega] at hs
    exact hs
  rw [mul_toPerm_ctVertexMu_of_right_of_t1_some s₁ s₂ hvF (ht2_1 ▸ ht1_1),
    ht2_2, type1Neighbor?_ctVertexMu ht1_2]

/-- Connected component support under swapping `(s₁, s₂)` to `(s₂, s₁)`. -/
theorem component_swap_supp {s₁ s₂ : ClassTranspositionSpec}
    {C : (ctGraph s₁ s₂).ConnectedComponent} {v : CTVertex} (hv : v ∈ C.supp) :
    ((ctGraph s₂ s₁).connectedComponentMk v.swap).supp = CTVertex.swap '' C.supp := by
  ext w
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
  constructor
  · intro hr
    refine ⟨w.swap, ?_, CTVertex.swap_swap w⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv ⊢
    have hr' : (ctGraph s₁ s₂).Reachable w.swap v := by
      simpa [CTVertex.swap_swap] using
        (ctGraphIsoSwap s₂ s₁).reachable_iff.mpr
          (SimpleGraph.ConnectedComponent.exact (G := ctGraph s₂ s₁) hr)
    exact (SimpleGraph.ConnectedComponent.sound hr').trans hv
  · rintro ⟨u, hu, rfl⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv hu
    have hr : (ctGraph s₁ s₂).Reachable v u :=
      SimpleGraph.ConnectedComponent.exact (G := ctGraph s₁ s₂) (hv.trans hu.symm)
    exact SimpleGraph.ConnectedComponent.sound
      ((ctGraphIsoSwap s₁ s₂).reachable_iff.mpr hr.symm)

/-- Orbit, period, and minimal-period properties of a forward finite cycle on `Fin m → ℤ`. -/
theorem fin_cycle_forward_props {m : ℕ} (hm : 0 < m) (σ : Perm ℤ) (e : Fin m → ℤ)
    (hinj : Function.Injective e)
    (hstep : ∀ j : Fin m, σ (e j) = e ⟨(j.1 + 1) % m, Nat.mod_lt _ hm⟩) :
    MulAction.orbit (Subgroup.zpowers σ) (e ⟨0, hm⟩) = Set.range e ∧
    (∀ z ∈ Set.range e, (σ ^ m) z = z) ∧
    (∀ k : ℕ, 0 < k → k < m → (σ ^ k) (e ⟨0, hm⟩) ≠ e ⟨0, hm⟩) := by
  have hpow : ∀ k : ℕ, (σ ^ k) (e ⟨0, hm⟩) = e ⟨k % m, Nat.mod_lt _ hm⟩ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply, ih, hstep]
      congr 1; ext; dsimp; simp [Nat.add_mod]
  have hperiod0 : (σ ^ m) (e ⟨0, hm⟩) = e ⟨0, hm⟩ := by
    rw [hpow m]; congr 1; ext; exact Nat.mod_self m
  have hperiod : ∀ z ∈ Set.range e, (σ ^ m) z = z := by
    rintro _ ⟨j, rfl⟩
    have hj : (σ ^ j.1) (e ⟨0, hm⟩) = e j := by
      rw [hpow j.1]; congr 1; ext; exact Nat.mod_eq_of_lt j.isLt
    rw [← hj, ← Perm.mul_apply, ← pow_add, Nat.add_comm m j.1, pow_add, Perm.mul_apply, hperiod0]
  have hzpow_period : ∀ q : ℤ, (σ ^ (q * (m : ℤ))) (e ⟨0, hm⟩) = e ⟨0, hm⟩ := by
    intro q
    induction q using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have heq : ((n : ℤ) + 1) * (m : ℤ) = (n : ℤ) * (m : ℤ) + (m : ℤ) := by ring
      rw [heq, zpow_add, Perm.mul_apply, zpow_natCast, hperiod0, ih]
    | pred n ih =>
      have heq : (-(n : ℤ) - 1) * (m : ℤ) = -(n : ℤ) * (m : ℤ) - (m : ℤ) := by ring
      have hinv0 : ((σ ^ m)⁻¹) (e ⟨0, hm⟩) = e ⟨0, hm⟩ := by
        apply (σ ^ m).injective
        rw [Perm.inv_def, Equiv.apply_symm_apply, hperiod0]
      rw [heq, zpow_sub, Perm.mul_apply, zpow_natCast, hinv0, ih]
  refine ⟨?_, hperiod, ?_⟩
  · rw [orbit_zpowers_perm_eq_range]
    ext z; simp only [Set.mem_range]
    constructor
    · rintro ⟨n, rfl⟩
      have hmZ : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
      let r := (n % (m : ℤ)).toNat
      have hr : (r : ℤ) = n % (m : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg n hmZ.ne')
      have hn_eq : n = (r : ℤ) + (n / (m : ℤ)) * (m : ℤ) := by
        rw [hr]; linarith [Int.mul_ediv_add_emod n (m : ℤ)]
      rw [hn_eq, zpow_add, Perm.mul_apply, hzpow_period, zpow_natCast, hpow r]
      exact ⟨⟨r % m, Nat.mod_lt _ hm⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      refine ⟨(j.1 : ℤ), ?_⟩
      rw [zpow_natCast, hpow j.1]; congr 1; ext; exact Nat.mod_eq_of_lt j.isLt
  · intro k hk0 hkm heq
    rw [hpow k] at heq
    have hfin := Fin.ext_iff.mp (hinj heq)
    dsimp at hfin
    rw [Nat.mod_eq_of_lt hkm] at hfin
    omega

/-- Orbit, period, and minimal-period properties of a backward finite cycle on `Fin m → ℤ`. -/
theorem fin_cycle_backward_props {m : ℕ} (hm : 0 < m) (σ : Perm ℤ) (e : Fin m → ℤ)
    (hinj : Function.Injective e)
    (hstep : ∀ j : Fin m, σ (e j) = e ⟨(j.1 + (m - 1)) % m, Nat.mod_lt _ hm⟩) :
    MulAction.orbit (Subgroup.zpowers σ) (e ⟨0, hm⟩) = Set.range e ∧
    (∀ z ∈ Set.range e, (σ ^ m) z = z) ∧
    (∀ k : ℕ, 0 < k → k < m → (σ ^ k) (e ⟨0, hm⟩) ≠ e ⟨0, hm⟩) := by
  have hinv_step : ∀ j : Fin m, σ⁻¹ (e j) = e ⟨(j.1 + 1) % m, Nat.mod_lt _ hm⟩ := by
    intro j
    apply σ.injective
    rw [Perm.inv_def, Equiv.apply_symm_apply, hstep]
    congr 1; ext; dsimp
    rw [Nat.mod_add_mod, show j.1 + 1 + (m - 1) = j.1 + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  obtain ⟨horb, hper, hmin⟩ := fin_cycle_forward_props hm σ⁻¹ e hinj hinv_step
  refine ⟨?_, ?_, ?_⟩
  · rwa [Subgroup.zpowers_inv] at horb
  · intro z hz
    have h1 := hper z hz
    rw [inv_pow] at h1
    have h2 := congrArg (σ ^ m) h1
    rw [Perm.inv_def, Equiv.apply_symm_apply] at h2
    exact h2.symm
  · intro k hk0 hkm heq
    apply hmin k hk0 hkm
    rw [inv_pow, Perm.inv_def, Equiv.symm_apply_eq]
    exact heq.symm

/-- Injectivity, orbit, and non-periodicity properties of a forward `ℤ`-translation line. -/
theorem int_line_forward_props (σ : Perm ℤ) (e : ℤ → ℤ) (hinj : Function.Injective e)
    (hstep : ∀ r : ℤ, σ (e r) = e (r + 1)) :
    Function.Injective (fun n : ℤ ↦ (σ ^ n) (e 0)) ∧
    MulAction.orbit (Subgroup.zpowers σ) (e 0) = Set.range e ∧
    (∀ k : ℕ, 0 < k → (σ ^ k) (e 0) ≠ e 0) := by
  have hnat : ∀ (k : ℕ) (r : ℤ), (σ ^ k) (e r) = e (r + (k : ℤ)) := by
    intro k
    induction k with
    | zero => intro r; simp
    | succ k ih =>
      intro r
      rw [pow_succ', Perm.mul_apply, ih, hstep]
      congr 1; push_cast; ring
  have hzpow : ∀ n : ℤ, (σ ^ n) (e 0) = e n := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ k _ =>
      rw [zpow_add, zpow_one, Perm.mul_apply, zpow_natCast, hstep, hnat]
      congr 1; ring
    | pred k _ =>
      have heq : -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [heq, zpow_neg, zpow_natCast, Perm.inv_def, Equiv.symm_apply_eq, hnat]
      congr 1; push_cast; ring
  refine ⟨fun n₁ n₂ h ↦ hinj (by dsimp only at h; rwa [hzpow, hzpow] at h), ?_, ?_⟩
  · rw [orbit_zpowers_perm_eq_range]
    ext z; simp only [Set.mem_range, hzpow]
  · intro k hk0 heq
    rw [hnat] at heq
    have := hinj heq
    omega

/-- Injectivity, orbit, and non-periodicity properties of a backward `ℤ`-translation line. -/
theorem int_line_backward_props (σ : Perm ℤ) (e : ℤ → ℤ) (hinj : Function.Injective e)
    (hstep : ∀ r : ℤ, σ (e r) = e (r - 1)) :
    Function.Injective (fun n : ℤ ↦ (σ ^ n) (e 0)) ∧
    MulAction.orbit (Subgroup.zpowers σ) (e 0) = Set.range e ∧
    (∀ k : ℕ, 0 < k → (σ ^ k) (e 0) ≠ e 0) := by
  have hinv_step : ∀ r : ℤ, σ⁻¹ (e r) = e (r + 1) := by
    intro r; apply σ.injective; rw [Perm.inv_def, Equiv.apply_symm_apply, hstep]; ring_nf
  obtain ⟨hinj_inv, horb_inv, hmin_inv⟩ := int_line_forward_props σ⁻¹ e hinj hinv_step
  have hzpow_inv : ∀ n : ℤ, (σ ^ n) (e 0) = (σ⁻¹ ^ (-n)) (e 0) := by
    intro n; rw [zpow_neg, inv_zpow, inv_inv]
  refine ⟨?_, ?_, ?_⟩
  · intro n₁ n₂ h
    dsimp only at h
    rw [hzpow_inv, hzpow_inv] at h
    exact neg_injective (hinj_inv h)
  · rwa [Subgroup.zpowers_inv] at horb_inv
  · intro k hk0 heq
    apply hmin_inv k hk0
    rw [inv_pow, Perm.inv_def, Equiv.symm_apply_eq]
    exact heq.symm

end Papers.arxiv_2409_13341
