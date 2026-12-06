module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théodore Cherrière, "Towards topology
   optimization of a hybrid-excited machine using recursive material interpolation",
   arXiv:2404.18625, https://arxiv.org/abs/2404.18625. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18625.RecursiveInterp

/-!
# Algorithm 1 Statement Discrepancy and Concrete Tree Witnesses (`arXiv:2404.18625`)

This module formalizes the analysis of Algorithm 1 (`Cherriere_SCEE24.tex`, lines 172–186)
and provides concrete depth-1 and depth-2 hierarchical interpolation witnesses:

1. **Printed Algorithm 1 node step (`printedAlgo1NodeStep`)**: formalizes the printed line 181
   assignment $k \sum_{i \in \mathcal{C}(l)} \tilde{\kappa}_l(a, \rho)\,
   \mathrm{d}\omega_i / \mathrm{d}\rho_l$ and proves `printedAlgo1NodeStep_eq_zero`, showing that
   it vanishes identically whenever the child shape functions $\omega_i$ partition unity locally.
2. **Concrete counterexample and depth-2 witness**: `erratum1_printedAlgo1Step_counterexample`
   exhibits a two-material depth-1 Neveu tree where `drhoK` yields the exact nonzero sensitivity
   $-1$ while `printedAlgo1NodeStep` gives $0$; `depthTwoTree_witness` verifies all structural,
   Ulam–Harris, convex-hull, sensitivity (`drhoK`), and discrepancy properties on a five-node
   depth-2 hierarchical tree.

## Main declarations

- `Papers.arxiv_2404_18625.printedAlgo1NodeStep`,
  `Papers.arxiv_2404_18625.printedAlgo1NodeStep_eq_zero`:
  formalization of the printed Algorithm 1 line 181 assignment and its vanishing under partition of
  unity.
- `Papers.arxiv_2404_18625.erratum1_printedAlgo1Step_counterexample`:
  concrete depth-1 counterexample separating `printedAlgo1NodeStep` from `drhoK`.
- `Papers.arxiv_2404_18625.depthTwoTree_witness`:
  concrete depth-2 hierarchical Neveu tree witness verifying interpolation, convex hull,
  Ulam–Harris embedding, and `drhoK` derivatives.

## Source correspondence

- Section 2 (`Cherriere_SCEE24.tex`, Algorithm 1, lines 172–186):
  comparison of the printed line 181 node assignment (`printedAlgo1NodeStep`) against the
  repaired sensitivity recursion (`drhoK`).
-/

public section

open scoped Topology InnerProductSpace

namespace Papers.arxiv_2404_18625

open Finset

/-! ### Algorithm 1 discrepancy (`line 181`) and concrete tree witnesses -/

section ErratumAndWitnesses

/-- The printed Algorithm 1 node assignment (`Cherriere_SCEE24.tex`, line 181):
$k \sum_{i \in \mathcal{C}(l)} \tilde{\kappa}_l(a, \rho)\, \mathrm{d}\omega_i / \mathrm{d}\rho_l$,
using the parent interpolation $\tilde{\kappa}_l(a, \rho)$ instead of the child interpolations
$\tilde{\kappa}_i(a, \rho)$. -/
@[expose]
def printedAlgo1NodeStep {A V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E : List ℕ+ → Type*} [∀ l, NormedAddCommGroup (E l)] [∀ l, NormedSpace ℝ (E l)]
    (T : Finset (List ℕ+)) (κ : List ℕ+ → A → V)
    (ω : ∀ l : List ℕ+, List ℕ+ → E l → ℝ) (Dω : ∀ l : List ℕ+, List ℕ+ → (E l →L[ℝ] ℝ))
    (a : A) (ρ : ∀ l : List ℕ+, E l) (k : ℝ) (l : List ℕ+) : E l →L[ℝ] V :=
  k • ∑ i ∈ neveuChildren T l, (Dω l i).smulRight (recursiveInterp T κ ω a ρ l)

/-- Definitional unfolding of `printedAlgo1NodeStep`. -/
theorem printedAlgo1NodeStep_def {A V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E : List ℕ+ → Type*} [∀ l, NormedAddCommGroup (E l)] [∀ l, NormedSpace ℝ (E l)]
    (T : Finset (List ℕ+)) (κ : List ℕ+ → A → V)
    (ω : ∀ l : List ℕ+, List ℕ+ → E l → ℝ) (Dω : ∀ l : List ℕ+, List ℕ+ → (E l →L[ℝ] ℝ))
    (a : A) (ρ : ∀ l : List ℕ+, E l) (k : ℝ) (l : List ℕ+) :
    printedAlgo1NodeStep T κ ω Dω a ρ k l =
      k • ∑ i ∈ neveuChildren T l, (Dω l i).smulRight (recursiveInterp T κ ω a ρ l) := rfl

@[simp, grind =]
theorem printedAlgo1NodeStep_apply {A V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E : List ℕ+ → Type*} [∀ l, NormedAddCommGroup (E l)] [∀ l, NormedSpace ℝ (E l)]
    (T : Finset (List ℕ+)) (κ : List ℕ+ → A → V)
    (ω : ∀ l : List ℕ+, List ℕ+ → E l → ℝ) (Dω : ∀ l : List ℕ+, List ℕ+ → (E l →L[ℝ] ℝ))
    (a : A) (ρ : ∀ l : List ℕ+, E l) (k : ℝ) (l : List ℕ+) (dx : E l) :
    printedAlgo1NodeStep T κ ω Dω a ρ k l dx =
      k • ∑ i ∈ neveuChildren T l, Dω l i dx • recursiveInterp T κ ω a ρ l := by
  simp [printedAlgo1NodeStep_def]

/-- Whenever the shape functions at node $l$ sum to $1$ on a neighborhood of $\rho_l$, the
printed Algorithm 1 node assignment `printedAlgo1NodeStep` vanishes identically. -/
theorem printedAlgo1NodeStep_eq_zero {A V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E : List ℕ+ → Type*} [∀ l, NormedAddCommGroup (E l)] [∀ l, NormedSpace ℝ (E l)]
    (T : Finset (List ℕ+)) (κ : List ℕ+ → A → V)
    (ω : ∀ l : List ℕ+, List ℕ+ → E l → ℝ) (Dω : ∀ l : List ℕ+, List ℕ+ → (E l →L[ℝ] ℝ))
    (a : A) (ρ : ∀ l : List ℕ+, E l) (k : ℝ) (l : List ℕ+)
    (hsum : ∀ᶠ x in 𝓝 (ρ l), ∑ i ∈ neveuChildren T l, ω l i x = 1)
    (hω : ∀ i ∈ neveuChildren T l, HasFDerivAt (ω l i) (Dω l i) (ρ l)) :
    printedAlgo1NodeStep T κ ω Dω a ρ k l = 0 := by
  have hsum_deriv : HasFDerivAt (fun x ↦ ∑ i ∈ neveuChildren T l, ω l i x)
      (∑ i ∈ neveuChildren T l, Dω l i) (ρ l) :=
    HasFDerivAt.fun_sum hω
  have hconst_deriv : HasFDerivAt (fun x ↦ ∑ i ∈ neveuChildren T l, ω l i x) 0 (ρ l) :=
    (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) (ρ l)).congr_of_eventuallyEq hsum
  have hDω_sum : ∑ i ∈ neveuChildren T l, Dω l i = 0 := hsum_deriv.unique hconst_deriv
  ext dx
  rw [printedAlgo1NodeStep_apply, ← Finset.sum_smul]
  have hdx : (∑ i ∈ neveuChildren T l, Dω l i dx) = 0 := by
    simpa only [sum_apply, zero_apply] using DFunLike.congr_fun hDω_sum dx
  rw [hdx, zero_smul, smul_zero, zero_apply]

/-- Concrete depth-1 counterexample witnessing the Algorithm 1 line 181 discrepancy: on the
two-leaf Neveu tree `T = {[], [1], [2]}` with linear barycentric weights `1 - x` and `x` and
state-dependent materials `a, 0` at `a = 1`, `x = 1 / 2`, the true derivative via `drhoK` maps
`1 ↦ -1 ≠ 0`, whereas `printedAlgo1NodeStep` returns `0`. -/
theorem erratum1_printedAlgo1Step_counterexample :
    let T : Finset (List ℕ+) := {[], [1], [2]}
    let κ : List ℕ+ → ℝ → ℝ := fun l a ↦ if l = [1] then a else 0
    let ω : List ℕ+ → List ℕ+ → ℝ → ℝ :=
      fun _ i x ↦ if i = [1] then 1 - x else if i = [2] then x else 0
    let Dω : List ℕ+ → List ℕ+ → (ℝ →L[ℝ] ℝ) :=
      fun _ i ↦ if i = [1] then -ContinuousLinearMap.id ℝ ℝ
        else if i = [2] then ContinuousLinearMap.id ℝ ℝ else 0
    let a : ℝ := 1
    let ρ : List ℕ+ → ℝ := fun _ ↦ (1 / 2 : ℝ)
    IsNeveuTree T ∧
      (∀ x : ℝ, ∑ i ∈ neveuChildren T [], ω [] i x = 1) ∧
      (∀ i ∈ neveuChildren T [], 0 ≤ ω [] i (ρ [])) ∧
      HasFDerivAt (fun x ↦ recursiveInterp T κ ω a (Function.update ρ [] x) [])
        (drhoK T κ ω Dω a ρ [] 1 []) (ρ []) ∧
      (drhoK T κ ω Dω a ρ [] 1 []) 1 = -1 ∧
      (drhoK T κ ω Dω a ρ [] 1 []) 1 ≠ 0 ∧
      printedAlgo1NodeStep T κ ω Dω a ρ 1 [] = 0 := by
  intro T κ ω Dω a ρ
  have hT : IsNeveuTree T := by
    refine ⟨by decide, fun u v huv hv ↦ ?_⟩
    fin_cases hv <;> rcases huv with ⟨w, hw⟩ <;>
      cases u <;> simp_all [T]
  have hchildren : neveuChildren T [] = {[1], [2]} := by decide
  have hleaf1 : neveuChildren T [1] = ∅ := by decide
  have hleaf2 : neveuChildren T [2] = ∅ := by decide
  have hsum_pou : ∀ x : ℝ, ∑ i ∈ neveuChildren T [], ω [] i x = 1 := fun x ↦ by
    rw [hchildren, Finset.sum_pair (by decide)]
    simp [ω]
  have hnonneg : ∀ i ∈ neveuChildren T [], 0 ≤ ω [] i (ρ []) := fun i hi ↦ by
    rw [hchildren, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> norm_num [ω, ρ]
  have hω_deriv : ∀ i ∈ neveuChildren T [], HasFDerivAt (ω [] i) (Dω [] i) (ρ []) := fun i hi ↦ by
    rw [hchildren, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · have hfn : ω [] [1] = fun x ↦ 1 - x := by funext x; simp [ω]
      rw [hfn]
      simpa [Dω] using (hasFDerivAt_id (ρ [])).const_sub (1 : ℝ)
    · have hfn : ω [] [2] = fun x ↦ x := by funext x; simp [ω]
      rw [hfn, show (fun x : ℝ ↦ x) = id from rfl]
      simpa [Dω] using hasFDerivAt_id (ρ [])
  have hfderiv := hasFDerivAt_recursiveInterp_node T κ ω Dω a ρ hω_deriv []
  have hval : (drhoK T κ ω Dω a ρ [] 1 []) 1 = -1 := by
    rw [drhoK_self, one_smul, sum_apply, hchildren, Finset.sum_pair (by decide),
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
      recursiveInterp_leaf T κ ω a ρ hleaf1, recursiveInterp_leaf T κ ω a ρ hleaf2]
    simp [Dω, κ, a]
  have hprinted : printedAlgo1NodeStep T κ ω Dω a ρ 1 [] = 0 :=
    printedAlgo1NodeStep_eq_zero T κ ω Dω a ρ 1 []
      (Filter.Eventually.of_forall hsum_pou) hω_deriv
  refine ⟨hT, hsum_pou, hnonneg, hfderiv, hval, ?_, hprinted⟩
  linarith

/-- Concrete depth-2 hierarchical Neveu tree witness on `T₂ = {[], [1], [2], [1, 1], [1, 2]}`:
verifies `IsNeveuTree`, leaf and internal-node partitions, Ulam–Harris subtree embeddings into
`Set.univ` and `ulamHarrisAliveSet (fun _ ↦ 2)`, leaf-sum expansion (`11 / 2`), convex-hull
containment, exact `drhoK` evaluations (`6` at `[]` and `3` at `[1]`), joint `PiLp 2`
differentiability, and vanishing of the printed Algorithm 1 step at both internal nodes. -/
theorem depthTwoTree_witness :
    let T₂ : Finset (List ℕ+) := {[], [1], [2], [1, 1], [1, 2]}
    let κ₂ : List ℕ+ → ℝ → ℝ := fun l a ↦
      if l = [1, 1] then 2 * a else if l = [1, 2] then 6 * a else if l = [2] then 10 * a else 0
    let ω₂ : List ℕ+ → List ℕ+ → ℝ → ℝ := fun l i x ↦
      if l = [] then (if i = [1] then 1 - x else if i = [2] then x else 0)
      else if l = [1] then (if i = [1, 1] then 1 - x else if i = [1, 2] then x else 0)
      else 0
    let Dω₂ : List ℕ+ → List ℕ+ → (ℝ →L[ℝ] ℝ) := fun l i ↦
      if l = [] then
        (if i = [1] then -ContinuousLinearMap.id ℝ ℝ
         else if i = [2] then ContinuousLinearMap.id ℝ ℝ else 0)
      else if l = [1] then
        (if i = [1, 1] then -ContinuousLinearMap.id ℝ ℝ
         else if i = [1, 2] then ContinuousLinearMap.id ℝ ℝ else 0)
      else 0
    let a₂ : ℝ := 1
    let ρ₂ : ∀ _ : List ℕ+, ℝ := fun l ↦ if l = [] then (1 / 4 : ℝ) else (1 / 2 : ℝ)
    let x₀ : PiLp 2 (fun _ : neveuInternalNodes T₂ ↦ ℝ) :=
      WithLp.toLp 2 (fun l : neveuInternalNodes T₂ ↦ ρ₂ l.1)
    IsNeveuTree T₂ ∧
      neveuLeaves T₂ = {[2], [1, 1], [1, 2]} ∧
      neveuInternalNodes T₂ = {[], [1]} ∧
      ProbabilityTheory.IsRootedUlamHarrisSubtree
        (↑(T₂.image toUlamHarrisList) : Set (List ℕ)) Set.univ ∧
      ProbabilityTheory.IsRootedUlamHarrisSubtree
        (↑(T₂.image toUlamHarrisList) : Set (List ℕ))
        (ProbabilityTheory.ulamHarrisAliveSet (fun _ ↦ 2)) ∧
      recursiveInterp T₂ κ₂ ω₂ a₂ ρ₂ [] = 11 / 2 ∧
      (∑ L ∈ neveuLeaves T₂, neveuPathWeight T₂ ω₂ ρ₂ [] L) = 1 ∧
      recursiveInterp T₂ κ₂ ω₂ a₂ ρ₂ [] ∈
        convexHull ℝ ((fun L ↦ κ₂ L a₂) '' (neveuLeaves T₂ : Set (List ℕ+))) ∧
      (drhoK T₂ κ₂ ω₂ Dω₂ a₂ ρ₂ [] 1 []) 1 = 6 ∧
      (drhoK T₂ κ₂ ω₂ Dω₂ a₂ ρ₂ [] 1 [1]) 1 = 3 ∧
      HasFDerivAt (fun x ↦ recursiveInterp T₂ κ₂ ω₂ a₂ (expandNeveuVars T₂ x) [])
        (∑ m : neveuInternalNodes T₂,
          (drhoK T₂ κ₂ ω₂ Dω₂ a₂ (expandNeveuVars T₂ x₀) [] 1 m.1).comp
            (PiLp.proj 2 (fun _ : neveuInternalNodes T₂ ↦ ℝ) m)) x₀ ∧
      printedAlgo1NodeStep T₂ κ₂ ω₂ Dω₂ a₂ ρ₂ 1 [] = 0 ∧
      printedAlgo1NodeStep T₂ κ₂ ω₂ Dω₂ a₂ ρ₂ 1 [1] = 0 := by
  intro T₂ κ₂ ω₂ Dω₂ a₂ ρ₂ x₀
  have hT : IsNeveuTree T₂ := by
    refine ⟨by decide, fun u v huv hv ↦ ?_⟩
    fin_cases hv <;> rcases huv with ⟨w, hw⟩ <;>
      rcases u with _ | ⟨a, _ | ⟨b, u'⟩⟩ <;> simp_all [T₂]
  have hsib : ∀ l ∈ T₂, ∀ n : ℕ+, l ++ [n] ∈ T₂ → ∀ m ≤ n, l ++ [m] ∈ T₂ := by
    intro l hl n hn m hm
    fin_cases hl
    · have hn_le : (n : ℕ) ≤ 2 := by
        simp only [List.nil_append, Finset.mem_insert, Finset.mem_singleton, T₂] at hn
        rcases hn with h | h | h | h | h
        · exact (List.cons_ne_nil _ _ h).elim
        · have := congrArg List.head? h
          simp only [List.head?_cons, Option.some.injEq] at this
          rw [this]; decide
        · have := congrArg List.head? h
          simp only [List.head?_cons, Option.some.injEq] at this
          rw [this]; decide
        · have := congrArg List.length h; simp at this
        · have := congrArg List.length h; simp at this
      have hm_cases : m = 1 ∨ m = 2 := by
        have hpos : 0 < (m : ℕ) := m.pos
        have hm_le : (m : ℕ) ≤ 2 := le_trans hm hn_le
        rcases (by omega : (m : ℕ) = 1 ∨ (m : ℕ) = 2) with h1 | h2
        · exact Or.inl (PNat.eq h1)
        · exact Or.inr (PNat.eq h2)
      rcases hm_cases with rfl | rfl <;> decide
    · have hn_le : (n : ℕ) ≤ 2 := by
        simp only [List.singleton_append, Finset.mem_insert, Finset.mem_singleton, T₂] at hn
        rcases hn with h | h | h | h | h
        · exact (List.cons_ne_nil _ _ h).elim
        · have := congrArg List.length h; simp at this
        · have := congrArg List.length h; simp at this
        · have := (List.cons.inj (List.cons.inj h).2).1; rw [this]; decide
        · have := (List.cons.inj (List.cons.inj h).2).1; rw [this]; decide
      have hm_cases : m = 1 ∨ m = 2 := by
        have hpos : 0 < (m : ℕ) := m.pos
        have hm_le : (m : ℕ) ≤ 2 := le_trans hm hn_le
        rcases (by omega : (m : ℕ) = 1 ∨ (m : ℕ) = 2) with h1 | h2
        · exact Or.inl (PNat.eq h1)
        · exact Or.inr (PNat.eq h2)
      rcases hm_cases with rfl | rfl <;> decide
    · simp [T₂] at hn
    · simp [T₂] at hn
    · simp [T₂] at hn
  have hleaves : neveuLeaves T₂ = {[2], [1, 1], [1, 2]} := by decide
  have hint : neveuInternalNodes T₂ = {[], [1]} := by decide
  have hc0 : neveuChildren T₂ [] = {[1], [2]} := by decide
  have hc1 : neveuChildren T₂ [1] = {[1, 1], [1, 2]} := by decide
  have hc2 : neveuChildren T₂ [2] = ∅ := by decide
  have hc11 : neveuChildren T₂ [1, 1] = ∅ := by decide
  have hc12 : neveuChildren T₂ [1, 2] = ∅ := by decide
  have huh_univ := isRootedUlamHarrisSubtree_image_toUlamHarrisList hT
  have huh_alive : ProbabilityTheory.IsRootedUlamHarrisSubtree
      (↑(T₂.image toUlamHarrisList) : Set (List ℕ))
      (ProbabilityTheory.ulamHarrisAliveSet (fun _ ↦ 2)) :=
    isRootedUlamHarrisSubtree_image_toUlamHarrisList_aliveSet hT hsib fun l hl ↦ by
      fin_cases hl <;> decide
  have hinterp1 : recursiveInterp T₂ κ₂ ω₂ a₂ ρ₂ [1] = 4 := by
    rw [recursiveInterp_internal T₂ κ₂ ω₂ a₂ ρ₂ (by rw [hc1]; exact Finset.insert_nonempty _ _),
      hc1, Finset.sum_pair (by decide),
      recursiveInterp_leaf T₂ κ₂ ω₂ a₂ ρ₂ hc11,
      recursiveInterp_leaf T₂ κ₂ ω₂ a₂ ρ₂ hc12]
    norm_num [ω₂, ρ₂, κ₂, a₂]
  have hinterp0 : recursiveInterp T₂ κ₂ ω₂ a₂ ρ₂ [] = 11 / 2 := by
    rw [recursiveInterp_internal T₂ κ₂ ω₂ a₂ ρ₂ (by rw [hc0]; exact Finset.insert_nonempty _ _),
      hc0, Finset.sum_pair (by decide), hinterp1,
      recursiveInterp_leaf T₂ κ₂ ω₂ a₂ ρ₂ hc2]
    norm_num [ω₂, ρ₂, κ₂, a₂]
  have hnonneg : ∀ m ∈ neveuInternalNodes T₂, ∀ i ∈ neveuChildren T₂ m, 0 ≤ ω₂ m i (ρ₂ m) := by
    intro m hm i hi
    rw [hint, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · rw [hc0, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> norm_num [ω₂, ρ₂]
    · rw [hc1, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> norm_num [ω₂, ρ₂]
  have hsum_int : ∀ m ∈ neveuInternalNodes T₂, ∑ i ∈ neveuChildren T₂ m, ω₂ m i (ρ₂ m) = 1 := by
    intro m hm
    rw [hint, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · rw [hc0, Finset.sum_pair (by decide)]; norm_num [ω₂]
    · rw [hc1, Finset.sum_pair (by decide)]; norm_num [ω₂]
  have hsum_pw := sum_neveuPathWeight_root_leaves hT ω₂ ρ₂ hsum_int
  have hconv := recursiveInterp_mem_convexHull hT κ₂ ω₂ a₂ ρ₂ hnonneg hsum_int
  have hdrho0 : (drhoK T₂ κ₂ ω₂ Dω₂ a₂ ρ₂ [] 1 []) 1 = 6 := by
    rw [drhoK_self, one_smul, sum_apply, hc0, Finset.sum_pair (by decide),
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
      hinterp1, recursiveInterp_leaf T₂ κ₂ ω₂ a₂ ρ₂ hc2]
    norm_num [Dω₂, κ₂, a₂]
  have hdrho1 : (drhoK T₂ κ₂ ω₂ Dω₂ a₂ ρ₂ [] 1 [1]) 1 = 3 := by
    rw [drhoK_ne T₂ κ₂ ω₂ Dω₂ a₂ ρ₂ 1 (by decide), hc0, Finset.sum_pair (by decide),
      add_apply, drhoK_self, drhoK_ne _ _ _ _ _ _ _ (by decide), hc2,
      Finset.sum_empty, zero_apply, add_zero, smul_apply,
      sum_apply, hc1, Finset.sum_pair (by decide),
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
      recursiveInterp_leaf T₂ κ₂ ω₂ a₂ ρ₂ hc11, recursiveInterp_leaf T₂ κ₂ ω₂ a₂ ρ₂ hc12]
    norm_num [ω₂, ρ₂, Dω₂, κ₂, a₂]
  have hω_deriv_0 : ∀ x, ∀ i ∈ neveuChildren T₂ [], HasFDerivAt (ω₂ [] i) (Dω₂ [] i) x := by
    intro x i hi
    rw [hc0, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · have hfn : ω₂ [] [1] = fun y ↦ 1 - y := by funext y; simp [ω₂]
      rw [hfn]; simpa [Dω₂] using (hasFDerivAt_id x).const_sub (1 : ℝ)
    · have hfn : ω₂ [] [2] = fun y ↦ y := by funext y; simp [ω₂]
      rw [hfn, show (fun y : ℝ ↦ y) = id from rfl]
      simpa [Dω₂] using hasFDerivAt_id x
  have hω_deriv_1 : ∀ x, ∀ i ∈ neveuChildren T₂ [1], HasFDerivAt (ω₂ [1] i) (Dω₂ [1] i) x := by
    intro x i hi
    rw [hc1, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · have hfn : ω₂ [1] [1, 1] = fun y ↦ 1 - y := by funext y; simp [ω₂]
      rw [hfn]; simpa [Dω₂] using (hasFDerivAt_id x).const_sub (1 : ℝ)
    · have hfn : ω₂ [1] [1, 2] = fun y ↦ y := by funext y; simp [ω₂]
      rw [hfn, show (fun y : ℝ ↦ y) = id from rfl]
      simpa [Dω₂] using hasFDerivAt_id x
  have hjoint : HasFDerivAt (fun x ↦ recursiveInterp T₂ κ₂ ω₂ a₂ (expandNeveuVars T₂ x) [])
      (∑ m : neveuInternalNodes T₂,
        (drhoK T₂ κ₂ ω₂ Dω₂ a₂ (expandNeveuVars T₂ x₀) [] 1 m.1).comp
          (PiLp.proj 2 (fun _ : neveuInternalNodes T₂ ↦ ℝ) m)) x₀ := by
    refine hasFDerivAt_recursiveInterp_joint hT κ₂ ω₂ Dω₂ a₂ x₀ ?_ []
    intro m i hi
    have hm : m.1 = [] ∨ m.1 = [1] := by simpa [hint] using m.2
    rcases hm with h0 | h1
    · rw [h0] at hi ⊢; exact hω_deriv_0 (x₀ m) i hi
    · rw [h1] at hi ⊢; exact hω_deriv_1 (x₀ m) i hi
  have hprinted0 : printedAlgo1NodeStep T₂ κ₂ ω₂ Dω₂ a₂ ρ₂ 1 [] = 0 :=
    printedAlgo1NodeStep_eq_zero T₂ κ₂ ω₂ Dω₂ a₂ ρ₂ 1 []
      (Filter.Eventually.of_forall fun x ↦ by
        rw [hc0, Finset.sum_pair (by decide)]; simp [ω₂])
      (hω_deriv_0 (ρ₂ []))
  have hprinted1 : printedAlgo1NodeStep T₂ κ₂ ω₂ Dω₂ a₂ ρ₂ 1 [1] = 0 :=
    printedAlgo1NodeStep_eq_zero T₂ κ₂ ω₂ Dω₂ a₂ ρ₂ 1 [1]
      (Filter.Eventually.of_forall fun x ↦ by
        rw [hc1, Finset.sum_pair (by decide)]; simp [ω₂])
      (hω_deriv_1 (ρ₂ [1]))
  exact ⟨hT, hleaves, hint, huh_univ, huh_alive, hinterp0, hsum_pw, hconv, hdrho0, hdrho1,
    hjoint, hprinted0, hprinted1⟩

end ErratumAndWitnesses

end Papers.arxiv_2404_18625
