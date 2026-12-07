module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuan He, Honglin Wen, Yufan Zhang, Yize
   Chen, Danny H. K. Tsang, "Efficient Unit Commitment Constraint Screening under Uncertainty",
   arXiv:2408.05185 (v1), https://arxiv.org/abs/2408.05185v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import TauCeti.Geometry.Convex.Cone.FiniteDuality
import TauCeti.Geometry.Convex.Cone.FiniteGeneration

/-!
# Multi-Parametric Linear Programming Theory

Provides right-hand-side multi-parametric linear program (MPLP) feasibility, optimal sets,
optimal value functions, active/inactive constraint partitions, critical regions, LP primal
attainment (via finite generation of polyhedral cones), strong duality (via Farkas separation),
convexity, critical-region affinity, finite max-affine representation, and continuity.
-/

public section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2408_05185

namespace Optimization

section MultiParametricLinear

/-- Feasible set `{y | A *ᵥ y ≤ b + F *ᵥ θ}` of a right-hand-side MPLP. -/
def mplpFeasible {m n p : ℕ} {K : Type*} [CommSemiring K] [PartialOrder K]
    (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) (F : Matrix (Fin m) (Fin p) K)
    (θ : Fin p → K) : Set (Fin n → K) :=
  {y | ∀ i, (A *ᵥ y) i ≤ (b + F *ᵥ θ) i}

/-- Definitional expansion of `Optimization.mplpFeasible`. -/
theorem mplpFeasible_def {m n p : ℕ} {K : Type*} [CommSemiring K] [PartialOrder K]
    (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) (F : Matrix (Fin m) (Fin p) K)
    (θ : Fin p → K) :
    mplpFeasible A b F θ = {y | ∀ i, (A *ᵥ y) i ≤ (b + F *ᵥ θ) i} := by rfl

/-- Membership characterization for `Optimization.mplpFeasible`. -/
theorem mem_mplpFeasible_iff {m n p : ℕ} {K : Type*} [CommSemiring K] [PartialOrder K]
    {A : Matrix (Fin m) (Fin n) K} {b : Fin m → K} {F : Matrix (Fin m) (Fin p) K}
    {θ : Fin p → K} {y : Fin n → K} :
    y ∈ mplpFeasible A b F θ ↔ ∀ i, (A *ᵥ y) i ≤ (b + F *ᵥ θ) i := by rfl

/-- Predicate characterizing optimal primal solutions minimizing `a ⬝ᵥ y` over
`mplpFeasible A b F θ`. -/
inductive IsMplpOptimal {m n p : ℕ} {K : Type*} [CommSemiring K] [PartialOrder K]
    (a : Fin n → K) (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (F : Matrix (Fin m) (Fin p) K) (θ : Fin p → K) (y : Fin n → K) : Prop
  | mk (mem_mplpFeasible : y ∈ mplpFeasible A b F θ)
       (dotProduct_le : ∀ z ∈ mplpFeasible A b F θ, a ⬝ᵥ y ≤ a ⬝ᵥ z)

/-- Set of optimal primal solutions minimizing `a ⬝ᵥ y` over `mplpFeasible A b F θ`. -/
@[expose] def mplpOptSet {m n p : ℕ} {K : Type*} [CommSemiring K] [PartialOrder K]
    (a : Fin n → K) (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (F : Matrix (Fin m) (Fin p) K) (θ : Fin p → K) : Set (Fin n → K) :=
  {y | IsMplpOptimal a A b F θ y}

/-- Optimal value `inf {a ⬝ᵥ y | y ∈ mplpFeasible A b F θ}` of a real MPLP. -/
noncomputable def mplpOptVal {m n p : ℕ} (a : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (F : Matrix (Fin m) (Fin p) ℝ) (θ : Fin p → ℝ) : ℝ :=
  sInf ((fun y ↦ a ⬝ᵥ y) '' mplpFeasible A b F θ)

/-- Definitional expansion of `Optimization.mplpOptVal`. -/
theorem mplpOptVal_def {m n p : ℕ} (a : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (F : Matrix (Fin m) (Fin p) ℝ) (θ : Fin p → ℝ) :
    mplpOptVal a A b F θ = sInf ((fun y ↦ a ⬝ᵥ y) '' mplpFeasible A b F θ) := by rfl

/-- Every optimal primal solution is primal feasible. -/
theorem IsMplpOptimal.mem_mplpFeasible {m n p : ℕ} {K : Type*} [CommSemiring K] [PartialOrder K]
    {a : Fin n → K} {A : Matrix (Fin m) (Fin n) K} {b : Fin m → K}
    {F : Matrix (Fin m) (Fin p) K} {θ : Fin p → K} {y : Fin n → K}
    (hy : IsMplpOptimal a A b F θ y) :
    y ∈ mplpFeasible A b F θ := by
  cases hy with | mk h _ => exact h

/-- An optimal primal solution achieves a value no larger than any feasible point. -/
theorem IsMplpOptimal.dotProduct_le {m n p : ℕ} {K : Type*} [CommSemiring K] [PartialOrder K]
    {a : Fin n → K} {A : Matrix (Fin m) (Fin n) K} {b : Fin m → K}
    {F : Matrix (Fin m) (Fin p) K} {θ : Fin p → K} {y z : Fin n → K}
    (hy : IsMplpOptimal a A b F θ y) (hz : z ∈ mplpFeasible A b F θ) :
    a ⬝ᵥ y ≤ a ⬝ᵥ z := by
  cases hy with | mk _ h => exact h z hz

/-- Every optimal primal solution evaluates to `mplpOptVal`. -/
theorem IsMplpOptimal.dotProduct_eq_mplpOptVal {m n p : ℕ}
    {a : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {F : Matrix (Fin m) (Fin p) ℝ} {θ : Fin p → ℝ} {y : Fin n → ℝ}
    (hy : IsMplpOptimal a A b F θ y) :
    a ⬝ᵥ y = mplpOptVal a A b F θ := by
  have hleast : IsLeast ((fun z ↦ a ⬝ᵥ z) '' mplpFeasible A b F θ) (a ⬝ᵥ y) := by
    refine ⟨⟨y, hy.mem_mplpFeasible, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hy.dotProduct_le hz
  exact hleast.csInf_eq.symm

/-- Optimal active constraint set: indices tight at every optimal primal solution. -/
noncomputable def mplpActiveSet {m n p : ℕ} {K : Type*} [CommSemiring K] [PartialOrder K]
    (a : Fin n → K) (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (F : Matrix (Fin m) (Fin p) K) (θ : Fin p → K) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i ↦ ∀ y ∈ mplpOptSet a A b F θ, (A *ᵥ y) i = (b + F *ᵥ θ) i

/-- Definitional expansion of `Optimization.mplpActiveSet`. -/
theorem mplpActiveSet_def {m n p : ℕ} {K : Type*} [CommSemiring K] [PartialOrder K]
    (a : Fin n → K) (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (F : Matrix (Fin m) (Fin p) K) (θ : Fin p → K)
    [DecidablePred fun i : Fin m ↦ ∀ y ∈ mplpOptSet a A b F θ, (A *ᵥ y) i = (b + F *ᵥ θ) i] :
    mplpActiveSet a A b F θ =
      Finset.univ.filter fun i ↦ ∀ y ∈ mplpOptSet a A b F θ, (A *ᵥ y) i = (b + F *ᵥ θ) i := by
  classical
  ext i
  simp [mplpActiveSet]

/-- Membership characterization for `Optimization.mplpActiveSet` (Definition 1, Eq. `(14a)`). -/
theorem mem_mplpActiveSet_iff {m n p : ℕ} {K : Type*} [CommSemiring K] [PartialOrder K]
    {a : Fin n → K} {A : Matrix (Fin m) (Fin n) K} {b : Fin m → K}
    {F : Matrix (Fin m) (Fin p) K} {θ : Fin p → K} {i : Fin m} :
    i ∈ mplpActiveSet a A b F θ ↔
      ∀ y ∈ mplpOptSet a A b F θ, (A *ᵥ y) i = (b + F *ᵥ θ) i := by
  classical
  simp [mplpActiveSet]

/-- Optimal inactive constraint set: complement of `mplpActiveSet`. -/
noncomputable def mplpInactiveSet {m n p : ℕ} {K : Type*} [CommSemiring K] [PartialOrder K]
    (a : Fin n → K) (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (F : Matrix (Fin m) (Fin p) K) (θ : Fin p → K) : Finset (Fin m) :=
  (mplpActiveSet a A b F θ)ᶜ

/-- Definitional expansion of `Optimization.mplpInactiveSet`. -/
theorem mplpInactiveSet_def {m n p : ℕ} {K : Type*} [CommSemiring K] [PartialOrder K]
    (a : Fin n → K) (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (F : Matrix (Fin m) (Fin p) K) (θ : Fin p → K) :
    mplpInactiveSet a A b F θ = (mplpActiveSet a A b F θ)ᶜ := by rfl

/-- Membership characterization for `Optimization.mplpInactiveSet` (Definition 1, Eq. `(14b)`):
an index `i` is inactive iff some optimal primal solution satisfies
`(A *ᵥ y) i < (b + F *ᵥ θ) i`. -/
theorem mem_mplpInactiveSet_iff {m n p : ℕ} {K : Type*} [CommSemiring K] [PartialOrder K]
    {a : Fin n → K} {A : Matrix (Fin m) (Fin n) K} {b : Fin m → K}
    {F : Matrix (Fin m) (Fin p) K} {θ : Fin p → K} {i : Fin m} :
    i ∈ mplpInactiveSet a A b F θ ↔
      ∃ y ∈ mplpOptSet a A b F θ, (A *ᵥ y) i < (b + F *ᵥ θ) i := by
  rw [mplpInactiveSet_def, Finset.mem_compl, mem_mplpActiveSet_iff]
  push Not
  refine ⟨fun ⟨y, hy, hne⟩ ↦ ⟨y, hy, lt_of_le_of_ne (hy.mem_mplpFeasible i) hne⟩,
    fun ⟨y, hy, hlt⟩ ↦ ⟨y, hy, ne_of_lt hlt⟩⟩

/-- `mplpActiveSet` and `mplpInactiveSet` are disjoint. -/
theorem mplpActiveSet_disjoint_inactiveSet {m n p : ℕ} {K : Type*} [CommSemiring K] [PartialOrder K]
    (a : Fin n → K) (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (F : Matrix (Fin m) (Fin p) K) (θ : Fin p → K) :
    Disjoint (mplpActiveSet a A b F θ) (mplpInactiveSet a A b F θ) :=
  disjoint_compl_right

/-- `mplpActiveSet` and `mplpInactiveSet` partition `Finset.univ`. -/
theorem mplpActiveSet_union_inactiveSet {m n p : ℕ} {K : Type*} [CommSemiring K] [PartialOrder K]
    (a : Fin n → K) (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (F : Matrix (Fin m) (Fin p) K) (θ : Fin p → K) :
    mplpActiveSet a A b F θ ∪ mplpInactiveSet a A b F θ = Finset.univ :=
  Finset.union_compl _

/-- Critical region of parameters `θ ∈ Θ` sharing optimal active set `s₀`. -/
def mplpCriticalRegion {m n p : ℕ} {K : Type*} [CommSemiring K] [PartialOrder K]
    (a : Fin n → K) (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (F : Matrix (Fin m) (Fin p) K) (Θ : Set (Fin p → K)) (s₀ : Finset (Fin m)) :
    Set (Fin p → K) :=
  {θ ∈ Θ | mplpActiveSet a A b F θ = s₀}

/-- Membership characterization for `Optimization.mplpCriticalRegion`. -/
theorem mem_mplpCriticalRegion_iff {m n p : ℕ} {K : Type*} [CommSemiring K] [PartialOrder K]
    {a : Fin n → K} {A : Matrix (Fin m) (Fin n) K} {b : Fin m → K}
    {F : Matrix (Fin m) (Fin p) K} {Θ : Set (Fin p → K)} {s₀ : Finset (Fin m)}
    {θ : Fin p → K} :
    θ ∈ mplpCriticalRegion a A b F Θ s₀ ↔ θ ∈ Θ ∧ mplpActiveSet a A b F θ = s₀ := by rfl

/-- Distinct active sets define pairwise disjoint critical regions. -/
theorem pairwise_disjoint_mplpCriticalRegion {m n p : ℕ} {K : Type*} [CommSemiring K]
    [PartialOrder K] (a : Fin n → K) (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (F : Matrix (Fin m) (Fin p) K) (Θ : Set (Fin p → K)) :
    Pairwise (Function.onFun Disjoint (mplpCriticalRegion a A b F Θ)) := by
  intro s₁ s₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro θ h1 h2
  exact hne (h1.2.symm.trans h2.2)

/-- Critical regions cover the parameter domain `Θ`. -/
theorem iUnion_mplpCriticalRegion_eq {m n p : ℕ} {K : Type*} [CommSemiring K] [PartialOrder K]
    (a : Fin n → K) (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (F : Matrix (Fin m) (Fin p) K) (Θ : Set (Fin p → K)) :
    (⋃ s₀ : Finset (Fin m), mplpCriticalRegion a A b F Θ s₀) = Θ := by
  ext θ
  simp only [Set.mem_iUnion, mem_mplpCriticalRegion_iff]
  exact ⟨fun ⟨_, hθ, _⟩ ↦ hθ, fun hθ ↦ ⟨mplpActiveSet a A b F θ, hθ, rfl⟩⟩

/-- Dual feasible set `{μ ≥ 0 | Aᵀ *ᵥ μ + a = 0}` for `min {a ⬝ᵥ y | A *ᵥ y ≤ b + F *ᵥ θ}`. -/
def mplpDualFeasible {m n : ℕ} (a : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    Set (Fin m → ℝ) :=
  {μ | (∀ j, 0 ≤ μ j) ∧ Aᵀ *ᵥ μ + a = 0}

/-- Definitional expansion of `Optimization.mplpDualFeasible`. -/
theorem mplpDualFeasible_def {m n : ℕ} (a : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    mplpDualFeasible a A = {μ | (∀ j, 0 ≤ μ j) ∧ Aᵀ *ᵥ μ + a = 0} := by rfl

/-- Membership characterization for `Optimization.mplpDualFeasible`. -/
theorem mem_mplpDualFeasible_iff {m n : ℕ} {a : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {μ : Fin m → ℝ} :
    μ ∈ mplpDualFeasible a A ↔ (∀ j, 0 ≤ μ j) ∧ Aᵀ *ᵥ μ + a = 0 := by rfl

private lemma dual_weak_duality {m n p : ℕ} {a : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {F : Matrix (Fin m) (Fin p) ℝ} {θ : Fin p → ℝ}
    {μ : Fin m → ℝ} {y : Fin n → ℝ}
    (hμ : μ ∈ mplpDualFeasible a A) (hy : y ∈ mplpFeasible A b F θ) :
    -(b + F *ᵥ θ) ⬝ᵥ μ ≤ a ⬝ᵥ y := by
  have h1 : μ ⬝ᵥ (A *ᵥ y) ≤ μ ⬝ᵥ (b + F *ᵥ θ) := by
    simp only [dotProduct]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hy j) (hμ.1 j)
  have h2 : μ ⬝ᵥ (A *ᵥ y) = -(a ⬝ᵥ y) := by
    have hAt : Aᵀ *ᵥ μ = -a := eq_neg_of_add_eq_zero_left hμ.2
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAt, neg_dotProduct]
  rw [h2, dotProduct_comm μ (b + F *ᵥ θ)] at h1
  rw [neg_dotProduct]
  linarith

private lemma dual_eq_iff_comp_slack {m n p : ℕ} {a : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {F : Matrix (Fin m) (Fin p) ℝ} {θ : Fin p → ℝ}
    {μ : Fin m → ℝ} {y : Fin n → ℝ}
    (hμ : μ ∈ mplpDualFeasible a A) (hy : y ∈ mplpFeasible A b F θ) :
    -(b + F *ᵥ θ) ⬝ᵥ μ = a ⬝ᵥ y ↔
      ∀ j, 0 < μ j → (A *ᵥ y) j = (b + F *ᵥ θ) j := by
  have hAt : Aᵀ *ᵥ μ = -a := eq_neg_of_add_eq_zero_left hμ.2
  have hdiff : a ⬝ᵥ y - (-(b + F *ᵥ θ) ⬝ᵥ μ) =
      ∑ j : Fin m, μ j * ((b + F *ᵥ θ) j - (A *ᵥ y) j) := by
    have hmul : μ ⬝ᵥ (A *ᵥ y) = -(a ⬝ᵥ y) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAt, neg_dotProduct]
    have hsum : ∑ j : Fin m, μ j * ((b + F *ᵥ θ) j - (A *ᵥ y) j) =
        μ ⬝ᵥ (b + F *ᵥ θ) - μ ⬝ᵥ (A *ᵥ y) := by
      simp only [dotProduct, mul_sub, Finset.sum_sub_distrib]
    rw [hsum, hmul, dotProduct_comm μ (b + F *ᵥ θ), neg_dotProduct]
    ring
  have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      0 ≤ μ j * ((b + F *ᵥ θ) j - (A *ᵥ y) j) :=
    fun j _ ↦ mul_nonneg (hμ.1 j) (sub_nonneg.mpr (hy j))
  constructor
  · intro heq j hμj
    have hsum0 : ∑ i ∈ (Finset.univ : Finset (Fin m)),
        μ i * ((b + F *ᵥ θ) i - (A *ᵥ y) i) = 0 := by linarith
    have hterm0 : μ j * ((b + F *ᵥ θ) j - (A *ᵥ y) j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 j (Finset.mem_univ j)
    rcases mul_eq_zero.mp hterm0 with h0 | hsub0
    · linarith
    · linarith
  · intro hcs
    have hsum0 : ∑ i : Fin m, μ i * ((b + F *ᵥ θ) i - (A *ᵥ y) i) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases h0 : μ j = 0
      · simp [h0]
      · have hpos : 0 < μ j := lt_of_le_of_ne (hμ.1 j) (Ne.symm h0)
        rw [hcs j hpos, sub_self, mul_zero]
    linarith

private lemma dual_support_subset_activeSet {m n p : ℕ} {a : Fin n → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {F : Matrix (Fin m) (Fin p) ℝ}
    {θ : Fin p → ℝ} {μ : Fin m → ℝ} (hμ : μ ∈ mplpDualFeasible a A)
    (heq : -(b + F *ᵥ θ) ⬝ᵥ μ = mplpOptVal a A b F θ) :
    ∀ j, 0 < μ j → j ∈ mplpActiveSet a A b F θ := by
  classical
  intro j hμj
  simp only [mplpActiveSet, Finset.mem_filter, Finset.mem_univ, true_and]
  intro y hy
  have hval : -(b + F *ᵥ θ) ⬝ᵥ μ = a ⬝ᵥ y := heq.trans hy.dotProduct_eq_mplpOptVal.symm
  exact (dual_eq_iff_comp_slack hμ hy.mem_mplpFeasible).mp hval j hμj

/-- Strong duality for real MPLPs: whenever a primal optimal solution `y₀` exists, there is a
dual feasible multiplier `μ ∈ mplpDualFeasible a A` achieving `-(b + F *ᵥ θ) ⬝ᵥ μ = a ⬝ᵥ y₀`. -/
theorem exists_dual_optimal {m n p : ℕ} {a : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {F : Matrix (Fin m) (Fin p) ℝ} {θ : Fin p → ℝ} {y₀ : Fin n → ℝ}
    (hy₀ : y₀ ∈ mplpOptSet a A b F θ) :
    ∃ μ ∈ mplpDualFeasible a A, -(b + F *ᵥ θ) ⬝ᵥ μ = a ⬝ᵥ y₀ := by
  classical
  let c : Fin m → ℝ := b + F *ᵥ θ
  let I : Finset (Fin m) := Finset.univ.filter fun i ↦ (A *ᵥ y₀) i = c i
  let rows : I → (Fin n → ℝ) := fun i j ↦ A i.1 j
  let C : PointedCone ℝ (Fin n → ℝ) := PointedCone.hull ℝ (Set.range rows)
  have hCFG : C.FG := by
    refine ⟨Finset.univ.image rows, ?_⟩
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rfl
  have hmem : -a ∈ C := by
    by_contra hnot
    obtain ⟨f, hfC, hfa⟩ := hCFG.exists_cone_dual_nonneg_and_lt_zero hnot
    let d : Fin n → ℝ := fun j ↦ -f (Pi.single j 1)
    have hf_dot : ∀ v : Fin n → ℝ, v ⬝ᵥ d = -f v := by
      intro v
      have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ℝ) := by
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hv, map_sum]
      simp only [dotProduct, d, map_smul, smul_eq_mul, mul_neg, Finset.sum_neg_distrib]
    have had : a ⬝ᵥ d < 0 := by
      rw [hf_dot a]
      have hpos : 0 < f a := by
        have := hfa
        rw [map_neg] at this
        linarith
      linarith
    have hAdI : ∀ i ∈ I, (A *ᵥ d) i ≤ 0 := by
      intro i hi
      have hrow : rows ⟨i, hi⟩ ∈ C :=
        PointedCone.subset_hull (Set.mem_range_self (⟨i, hi⟩ : I))
      have hfi : 0 ≤ f (rows ⟨i, hi⟩) := hfC _ hrow
      have heq : (A *ᵥ d) i = rows ⟨i, hi⟩ ⬝ᵥ d := rfl
      rw [heq, hf_dot]
      linarith
    let J : Finset (Fin m) := Finset.univ.filter fun i ↦ i ∉ I ∧ 0 < (A *ᵥ d) i
    let ε : ℝ :=
      if hJ : J.Nonempty then
        J.inf' hJ (fun i ↦ (c i - (A *ᵥ y₀) i) / (A *ᵥ d) i)
      else 1
    have hε_pos : 0 < ε := by
      by_cases hJ : J.Nonempty
      · simp only [ε, hJ, ↓reduceDIte, Finset.lt_inf'_iff]
        intro i hi
        have hiJ := (Finset.mem_filter.mp hi).2
        have hlt : (A *ᵥ y₀) i < c i := by
          have hle : (A *ᵥ y₀) i ≤ c i := hy₀.mem_mplpFeasible i
          have hne : (A *ᵥ y₀) i ≠ c i := by
            intro heq
            exact hiJ.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)
          exact lt_of_le_of_ne hle hne
        exact div_pos (sub_pos.mpr hlt) hiJ.2
      · simp [ε, hJ]
    have hfeas : y₀ + ε • d ∈ mplpFeasible A b F θ := by
      intro i
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hiI : i ∈ I
      · have heq : (A *ᵥ y₀) i = c i := (Finset.mem_filter.mp hiI).2
        have hle : (A *ᵥ d) i ≤ 0 := hAdI i hiI
        have hmul : ε * (A *ᵥ d) i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε_pos.le hle
        change (A *ᵥ y₀) i + ε * (A *ᵥ d) i ≤ c i
        linarith
      · by_cases hpos : 0 < (A *ᵥ d) i
        · have hiJ : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiI, hpos⟩
          have hJ : J.Nonempty := ⟨i, hiJ⟩
          have hle : ε ≤ (c i - (A *ᵥ y₀) i) / (A *ᵥ d) i := by
            simp only [ε, hJ, ↓reduceDIte]
            exact Finset.inf'_le _ hiJ
          have hmul : ε * (A *ᵥ d) i ≤ c i - (A *ᵥ y₀) i :=
            (le_div_iff₀ hpos).mp hle
          change (A *ᵥ y₀) i + ε * (A *ᵥ d) i ≤ c i
          linarith
        · have hle : (A *ᵥ d) i ≤ 0 := not_lt.mp hpos
          have hmul : ε * (A *ᵥ d) i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε_pos.le hle
          have h0 : (A *ᵥ y₀) i ≤ c i := hy₀.mem_mplpFeasible i
          change (A *ᵥ y₀) i + ε * (A *ᵥ d) i ≤ c i
          linarith
    have hopt := hy₀.dotProduct_le hfeas
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hopt
    have hneg : ε * (a ⬝ᵥ d) < 0 := mul_neg_of_pos_of_neg hε_pos had
    linarith
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun (Nonneg ℝ)).mp hmem
  let μ : Fin m → ℝ := fun i ↦ if hi : i ∈ I then (w ⟨i, hi⟩ : ℝ) else 0
  have hμ_nonneg : ∀ i, 0 ≤ μ i := by
    intro i
    by_cases hi : i ∈ I
    · simp only [μ, hi, ↓reduceDIte]
      exact (w ⟨i, hi⟩).property
    · simp [μ, hi]
  have hAt : Aᵀ *ᵥ μ + a = 0 := by
    have hsum : ∑ i : I, (w i : ℝ) • rows i = -a := by
      simpa only [Fintype.linearCombination_apply, Nonneg.coe_smul] using hw
    ext j
    have hj := congrFun hsum j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, rows] at hj
    have hAtj : (Aᵀ *ᵥ μ) j = ∑ i : I, (w i : ℝ) * A i.1 j := by
      rw [Matrix.mulVec, dotProduct]
      simp only [Matrix.transpose_apply]
      calc
        ∑ i : Fin m, A i j * μ i
            = ∑ i ∈ I, A i j * μ i := by
              symm
              refine Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ ?_
              simp [μ, hi]
        _ = ∑ i : I, (w i : ℝ) * A i.1 j := by
              rw [← Finset.sum_coe_sort I]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp only [μ, i.2, ↓reduceDIte]
              ring
    simp only [Pi.add_apply, Pi.zero_apply, hAtj, hj, neg_add_cancel]
  have hμ_feas : μ ∈ mplpDualFeasible a A := ⟨hμ_nonneg, hAt⟩
  refine ⟨μ, hμ_feas, (dual_eq_iff_comp_slack hμ_feas hy₀.mem_mplpFeasible).mpr fun j hμj ↦ ?_⟩
  by_cases hj : j ∈ I
  · exact (Finset.mem_filter.mp hj).2
  · simp [μ, hj] at hμj

/-- Primal attainment for real MPLPs: every nonempty feasible region with a bounded-below linear
objective attains its minimum. -/
theorem exists_mplpOptSet_nonempty_of_feasible_bddBelow {m n p : ℕ}
    {a : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {F : Matrix (Fin m) (Fin p) ℝ} {θ : Fin p → ℝ}
    (hfeas : (mplpFeasible A b F θ).Nonempty)
    (hbdd : BddBelow ((fun y ↦ a ⬝ᵥ y) '' mplpFeasible A b F θ)) :
    (mplpOptSet a A b F θ).Nonempty := by
  classical
  let c : Fin m → ℝ := b + F *ᵥ θ
  let f₀ : Module.Dual ℝ (ℝ × (Fin n → ℝ)) := LinearMap.fst ℝ ℝ (Fin n → ℝ)
  let fRow : Fin m → Module.Dual ℝ (ℝ × (Fin n → ℝ)) := fun i ↦
    { toFun := fun v ↦ v.1 * c i - (A *ᵥ v.2) i
      map_add' := fun u v ↦ by
        simp only [Prod.fst_add, Prod.snd_add, add_mul, Matrix.mulVec_add, Pi.add_apply]
        ring
      map_smul' := fun r v ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply,
          Matrix.mulVec_smul, Pi.smul_apply]
        ring }
  let S : Finset (Module.Dual ℝ (ℝ × (Fin n → ℝ))) := insert f₀ (Finset.univ.image fRow)
  let C : PointedCone ℝ (ℝ × (Fin n → ℝ)) :=
    PointedCone.dual
      (LinearMap.id : Module.Dual ℝ (ℝ × (Fin n → ℝ)) →ₗ[ℝ] (ℝ × (Fin n → ℝ)) →ₗ[ℝ] ℝ)
      (S : Set (Module.Dual ℝ (ℝ × (Fin n → ℝ))))
  have hC_mem : ∀ v : ℝ × (Fin n → ℝ),
      v ∈ C ↔ 0 ≤ v.1 ∧ ∀ i : Fin m, (A *ᵥ v.2) i ≤ v.1 * c i := by
    intro v
    simp only [C, S, PointedCone.mem_dual, LinearMap.id_apply, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro h
      refine ⟨h (Or.inl rfl), fun i ↦ ?_⟩
      have hi := h (Or.inr ⟨i, rfl⟩)
      simp only [fRow, LinearMap.coe_mk, AddHom.coe_mk, sub_nonneg] at hi
      exact hi
    · rintro ⟨ht, hrows⟩ g (rfl | ⟨i, rfl⟩)
      · exact ht
      · simp only [fRow, LinearMap.coe_mk, AddHom.coe_mk, sub_nonneg]
        exact hrows i
  have hCFG : C.FG := PointedCone.DualFG.fg (⟨S, rfl⟩ : C.DualFG LinearMap.id)
  obtain ⟨G, hG⟩ := hCFG
  have hG_mem : ∀ g ∈ G, 0 ≤ g.1 ∧ ∀ i : Fin m, (A *ᵥ g.2) i ≤ g.1 * c i := by
    intro g hg
    have hgC : g ∈ C := by
      rw [← hG]
      exact Submodule.subset_span hg
    exact (hC_mem g).mp hgC
  obtain ⟨y₀, hy₀⟩ := hfeas
  obtain ⟨L, hL⟩ := hbdd
  have hG1_ne : (G.filter fun g ↦ 0 < g.1).Nonempty := by
    have h1C : ((1 : ℝ), y₀) ∈ C :=
      (hC_mem (1, y₀)).mpr ⟨zero_le_one, fun i ↦ by simpa only [one_mul] using hy₀ i⟩
    rw [← hG] at h1C
    let gv : G → ℝ × (Fin n → ℝ) := fun g ↦ g.1
    have hrange : Set.range gv = (G : Set (ℝ × (Fin n → ℝ))) := by ext v; simp [gv]
    rw [← hrange] at h1C
    obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun (Nonneg ℝ)).mp h1C
    have hsum1 : ∑ g : G, (w g : ℝ) * g.1.1 = 1 := by
      have h1 := congrArg Prod.fst hw
      simpa only [Fintype.linearCombination_apply, Prod.fst_sum, Prod.smul_fst, ← Nonneg.coe_smul,
        smul_eq_mul, gv] using h1
    by_contra hempty
    have hall0 : ∀ g : G, g.1.1 = 0 := by
      intro g
      have hge := (hG_mem g.1 g.2).1
      by_contra hne
      exact hempty ⟨g.1, Finset.mem_filter.mpr ⟨g.2, lt_of_le_of_ne hge (Ne.symm hne)⟩⟩
    have h0 : (∑ g : G, (w g : ℝ) * g.1.1) = 0 :=
      Finset.sum_eq_zero fun g _ ↦ by rw [hall0 g, mul_zero]
    linarith
  let G1 : Finset (ℝ × (Fin n → ℝ)) := G.filter fun g ↦ 0 < g.1
  let vert : (ℝ × (Fin n → ℝ)) → (Fin n → ℝ) := fun g ↦ g.1⁻¹ • g.2
  have hvert_feas : ∀ g ∈ G1, vert g ∈ mplpFeasible A b F θ := by
    intro g hg i
    have hgG := (Finset.mem_filter.mp hg).1
    have hgpos : 0 < g.1 := (Finset.mem_filter.mp hg).2
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    have hrow := (hG_mem g hgG).2 i
    have hmul := mul_le_mul_of_nonneg_left hrow (inv_nonneg.mpr hgpos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hgpos.ne', one_mul] at hmul
  have hray_nonneg : ∀ g ∈ G, g.1 = 0 → 0 ≤ a ⬝ᵥ g.2 := by
    intro g hgG hg0
    by_contra hlt
    push Not at hlt
    let t : ℝ := max 0 ((L - 1 - a ⬝ᵥ y₀) / (a ⬝ᵥ g.2))
    have ht0 : 0 ≤ t := le_max_left _ _
    have hfeas_t : y₀ + t • g.2 ∈ mplpFeasible A b F θ := by
      intro i
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hrow : (A *ᵥ g.2) i ≤ 0 := by
        simpa only [hg0, zero_mul] using (hG_mem g hgG).2 i
      have hmul : t * (A *ᵥ g.2) i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 hrow
      have h0 : (A *ᵥ y₀) i ≤ c i := hy₀ i
      change (A *ᵥ y₀) i + t * (A *ᵥ g.2) i ≤ c i
      linarith
    have hgeL : L ≤ a ⬝ᵥ (y₀ + t • g.2) := hL ⟨y₀ + t • g.2, hfeas_t, rfl⟩
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hgeL
    have ht_ge : (L - 1 - a ⬝ᵥ y₀) / (a ⬝ᵥ g.2) ≤ t := le_max_right _ _
    have hmul : t * (a ⬝ᵥ g.2) ≤ L - 1 - a ⬝ᵥ y₀ := by
      have := mul_le_mul_of_nonpos_right ht_ge hlt.le
      rwa [div_mul_cancel₀ _ hlt.ne] at this
    linarith
  obtain ⟨gstar, hgstar, hgstarMin⟩ := Finset.exists_min_image G1 (fun g ↦ a ⬝ᵥ vert g) hG1_ne
  refine ⟨vert gstar, hvert_feas gstar hgstar, fun z hz ↦ ?_⟩
  have hzC : ((1 : ℝ), z) ∈ C :=
    (hC_mem (1, z)).mpr ⟨zero_le_one, fun i ↦ by simpa only [one_mul] using hz i⟩
  rw [← hG] at hzC
  let gv : G → ℝ × (Fin n → ℝ) := fun g ↦ g.1
  have hrange : Set.range gv = (G : Set (ℝ × (Fin n → ℝ))) := by ext v; simp [gv]
  rw [← hrange] at hzC
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun (Nonneg ℝ)).mp hzC
  have hsum1 : ∑ g : G, (w g : ℝ) * g.1.1 = 1 := by
    have h1 := congrArg Prod.fst hw
    simpa only [Fintype.linearCombination_apply, Prod.fst_sum, Prod.smul_fst, ← Nonneg.coe_smul,
      smul_eq_mul, gv] using h1
  have hsumz : ∑ g : G, (w g : ℝ) • g.1.2 = z := by
    have h2 := congrArg Prod.snd hw
    simpa only [Fintype.linearCombination_apply, Prod.snd_sum, Prod.smul_snd, ← Nonneg.coe_smul,
      gv] using h2
  have hdot : a ⬝ᵥ z = ∑ g : G, (w g : ℝ) * (a ⬝ᵥ g.1.2) := by
    rw [← hsumz, dotProduct_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul]
  rw [hdot]
  calc
    a ⬝ᵥ vert gstar = (∑ g : G, (w g : ℝ) * g.1.1) * (a ⬝ᵥ vert gstar) := by rw [hsum1, one_mul]
    _ = ∑ g : G, ((w g : ℝ) * g.1.1) * (a ⬝ᵥ vert gstar) := Finset.sum_mul _ _ _
    _ ≤ ∑ g : G, (w g : ℝ) * (a ⬝ᵥ g.1.2) := by
        refine Finset.sum_le_sum fun g _ ↦ ?_
        have hw0 : 0 ≤ (w g : ℝ) := (w g).property
        by_cases hpos : 0 < g.1.1
        · have hgG1 : g.1 ∈ G1 := Finset.mem_filter.mpr ⟨g.2, hpos⟩
          have hmin : a ⬝ᵥ vert gstar ≤ a ⬝ᵥ vert g.1 := hgstarMin g.1 hgG1
          have hscale : a ⬝ᵥ vert g.1 = g.1.1⁻¹ * (a ⬝ᵥ g.1.2) := by
            simp only [vert, dotProduct_smul, smul_eq_mul]
          have hmul := mul_le_mul_of_nonneg_left hmin (mul_nonneg hw0 hpos.le)
          rw [hscale] at hmul
          have hrhs : (w g : ℝ) * g.1.1 * (g.1.1⁻¹ * (a ⬝ᵥ g.1.2)) =
              (w g : ℝ) * (a ⬝ᵥ g.1.2) := by
            field_simp [hpos.ne']
          linarith
        · have hg0 : g.1.1 = 0 := le_antisymm (not_lt.mp hpos) (hG_mem g.1 g.2).1
          rw [hg0, mul_zero, zero_mul]
          exact mul_nonneg hw0 (hray_nonneg g.1 g.2 hg0)

/-- Convexity of the real MPLP optimal value function `mplpOptVal a A b F` on a convex set `Θ`. -/
theorem convexOn_mplpOptVal {m n p : ℕ} (a : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (F : Matrix (Fin m) (Fin p) ℝ) {Θ : Set (Fin p → ℝ)}
    (hΘ : Convex ℝ Θ) (hopt : ∀ θ ∈ Θ, (mplpOptSet a A b F θ).Nonempty) :
    ConvexOn ℝ Θ (mplpOptVal a A b F) := by
  refine ⟨hΘ, fun θ₁ hθ₁ θ₂ hθ₂ t₁ t₂ ht₁ ht₂ ht12 ↦ ?_⟩
  obtain ⟨y₁, hy₁⟩ := hopt θ₁ hθ₁
  obtain ⟨y₂, hy₂⟩ := hopt θ₂ hθ₂
  obtain ⟨y, hy⟩ := hopt (t₁ • θ₁ + t₂ • θ₂) (hΘ hθ₁ hθ₂ ht₁ ht₂ ht12)
  have hcomb : t₁ • y₁ + t₂ • y₂ ∈ mplpFeasible A b F (t₁ • θ₁ + t₂ • θ₂) := by
    intro i
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (hy₁.mem_mplpFeasible i) ht₁
    have h2 := mul_le_mul_of_nonneg_left (hy₂.mem_mplpFeasible i) ht₂
    rw [Pi.add_apply, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    simp only [Pi.add_apply] at h1 h2
    calc
      t₁ * (A *ᵥ y₁) i + t₂ * (A *ᵥ y₂) i
          ≤ t₁ * (b i + (F *ᵥ θ₁) i) + t₂ * (b i + (F *ᵥ θ₂) i) := add_le_add h1 h2
      _ = (t₁ + t₂) * b i + (t₁ * (F *ᵥ θ₁) i + t₂ * (F *ᵥ θ₂) i) := by ring
      _ = b i + (t₁ * (F *ᵥ θ₁) i + t₂ * (F *ᵥ θ₂) i) := by rw [ht12, one_mul]
  have hle := hy.dotProduct_le hcomb
  rw [hy.dotProduct_eq_mplpOptVal, dotProduct_add, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, hy₁.dotProduct_eq_mplpOptVal, hy₂.dotProduct_eq_mplpOptVal] at hle
  simpa only [smul_eq_mul] using hle

/-- Convexity of each MPLP critical region under primal attainment and strict complementarity. -/
theorem convex_mplpCriticalRegion_of_strictComp_real {m n p : ℕ}
    (a : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (F : Matrix (Fin m) (Fin p) ℝ) (Θ : Set (Fin p → ℝ)) (s₀ : Finset (Fin m))
    (hΘ : Convex ℝ Θ) (hopt : ∀ θ ∈ Θ, (mplpOptSet a A b F θ).Nonempty)
    (hsc : ∀ θ ∈ mplpCriticalRegion a A b F Θ s₀,
      ∃ μ ∈ mplpDualFeasible a A,
        -(b + F *ᵥ θ) ⬝ᵥ μ = mplpOptVal a A b F θ ∧ ∀ j ∈ s₀, 0 < μ j) :
    Convex ℝ (mplpCriticalRegion a A b F Θ s₀) := by
  classical
  intro θ₁ hθ₁ θ₂ hθ₂ t₁ t₂ ht₁ ht₂ ht12
  by_cases ht1_0 : t₁ = 0
  · have ht2_1 : t₂ = 1 := by linarith
    simpa [ht1_0, ht2_1] using hθ₂
  by_cases ht2_0 : t₂ = 0
  · have ht1_1 : t₁ = 1 := by linarith
    simpa [ht1_1, ht2_0] using hθ₁
  have ht1_pos : 0 < t₁ := lt_of_le_of_ne ht₁ (Ne.symm ht1_0)
  let θ : Fin p → ℝ := t₁ • θ₁ + t₂ • θ₂
  have hθΘ : θ ∈ Θ := hΘ hθ₁.1 hθ₂.1 ht₁ ht₂ ht12
  refine ⟨hθΘ, Finset.Subset.antisymm ?_ ?_⟩
  · obtain ⟨μ₁, hμ₁, hμ₁_eq1, _⟩ := hsc θ₁ hθ₁
    have hμ₁_supp : ∀ j, 0 < μ₁ j → j ∈ s₀ := by
      intro j hj
      rw [← hθ₁.2]
      exact dual_support_subset_activeSet hμ₁ hμ₁_eq1 j hj
    obtain ⟨y₂₀, hy₂₀⟩ := hopt θ₂ hθ₂.1
    have hμ₁_eq2 : -(b + F *ᵥ θ₂) ⬝ᵥ μ₁ = mplpOptVal a A b F θ₂ := by
      rw [← hy₂₀.dotProduct_eq_mplpOptVal]
      refine (dual_eq_iff_comp_slack hμ₁ hy₂₀.mem_mplpFeasible).mpr fun j hj ↦ ?_
      have hj2 : j ∈ mplpActiveSet a A b F θ₂ := by rw [hθ₂.2]; exact hμ₁_supp j hj
      exact (Finset.mem_filter.mp hj2).2 y₂₀ hy₂₀
    have hdual_comb :
        -(b + F *ᵥ θ) ⬝ᵥ μ₁ = t₁ * mplpOptVal a A b F θ₁ + t₂ * mplpOptVal a A b F θ₂ := by
      have hlin : b + F *ᵥ θ = t₁ • (b + F *ᵥ θ₁) + t₂ • (b + F *ᵥ θ₂) := by
        ext i
        simp only [θ, Pi.add_apply, Pi.smul_apply, Matrix.mulVec_add, Matrix.mulVec_smul,
          smul_eq_mul]
        calc
          b i + (t₁ * (F *ᵥ θ₁) i + t₂ * (F *ᵥ θ₂) i)
              = (t₁ + t₂) * b i + (t₁ * (F *ᵥ θ₁) i + t₂ * (F *ᵥ θ₂) i) := by rw [ht12, one_mul]
          _ = t₁ * (b i + (F *ᵥ θ₁) i) + t₂ * (b i + (F *ᵥ θ₂) i) := by ring
      rw [neg_dotProduct, hlin, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul,
        smul_eq_mul]
      rw [neg_dotProduct] at hμ₁_eq1 hμ₁_eq2
      rw [← hμ₁_eq1, ← hμ₁_eq2]
      ring
    obtain ⟨yθ, hyθ⟩ := hopt θ hθΘ
    have hweak : -(b + F *ᵥ θ) ⬝ᵥ μ₁ ≤ mplpOptVal a A b F θ := by
      rw [← hyθ.dotProduct_eq_mplpOptVal]
      exact dual_weak_duality hμ₁ hyθ.mem_mplpFeasible
    have hconv := (convexOn_mplpOptVal a A b F hΘ hopt).2 hθ₁.1 hθ₂.1 ht₁ ht₂ ht12
    simp only [smul_eq_mul] at hconv
    have hval_eq : mplpOptVal a A b F θ =
        t₁ * mplpOptVal a A b F θ₁ + t₂ * mplpOptVal a A b F θ₂ := by
      linarith
    intro j hj
    by_contra hnot
    have hj1 : j ∉ mplpActiveSet a A b F θ₁ := by rwa [hθ₁.2]
    simp only [mplpActiveSet, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hj1
    obtain ⟨y₁, hy₁, hne1⟩ := hj1
    have hlt1 : (A *ᵥ y₁) j < (b + F *ᵥ θ₁) j := lt_of_le_of_ne (hy₁.mem_mplpFeasible j) hne1
    let y : Fin n → ℝ := t₁ • y₁ + t₂ • y₂₀
    have hy_feas : y ∈ mplpFeasible A b F θ := by
      intro i
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left (hy₁.mem_mplpFeasible i) ht₁
      have h2 := mul_le_mul_of_nonneg_left (hy₂₀.mem_mplpFeasible i) ht₂
      simp only [θ, Pi.add_apply, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.smul_apply,
        smul_eq_mul] at h1 h2 ⊢
      calc
        t₁ * (A *ᵥ y₁) i + t₂ * (A *ᵥ y₂₀) i
            ≤ t₁ * (b i + (F *ᵥ θ₁) i) + t₂ * (b i + (F *ᵥ θ₂) i) := add_le_add h1 h2
        _ = (t₁ + t₂) * b i + (t₁ * (F *ᵥ θ₁) i + t₂ * (F *ᵥ θ₂) i) := by ring
        _ = b i + (t₁ * (F *ᵥ θ₁) i + t₂ * (F *ᵥ θ₂) i) := by rw [ht12, one_mul]
    have hy_opt : y ∈ mplpOptSet a A b F θ := by
      refine ⟨hy_feas, fun z hz ↦ ?_⟩
      have hdot : a ⬝ᵥ y = mplpOptVal a A b F θ := by
        rw [hval_eq, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          hy₁.dotProduct_eq_mplpOptVal, hy₂₀.dotProduct_eq_mplpOptVal]
      rw [hdot, ← hyθ.dotProduct_eq_mplpOptVal]
      exact hyθ.dotProduct_le hz
    have htight : (A *ᵥ y) j = (b + F *ᵥ θ) j := (Finset.mem_filter.mp hj).2 y hy_opt
    have hstrict : (A *ᵥ y) j < (b + F *ᵥ θ) j := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      have h1 : t₁ * (A *ᵥ y₁) j < t₁ * (b + F *ᵥ θ₁) j := mul_lt_mul_of_pos_left hlt1 ht1_pos
      have h2 : t₂ * (A *ᵥ y₂₀) j ≤ t₂ * (b + F *ᵥ θ₂) j :=
        mul_le_mul_of_nonneg_left (hy₂₀.mem_mplpFeasible j) ht₂
      simp only [θ, Pi.add_apply, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.smul_apply,
        smul_eq_mul] at h1 h2 ⊢
      have hb : t₁ * b j + t₂ * b j = b j := by rw [← add_mul, ht12, one_mul]
      linarith
    linarith
  · obtain ⟨μ₁, hμ₁, hμ₁_eq1, hμ₁_pos⟩ := hsc θ₁ hθ₁
    have hμ₁_supp : ∀ j, 0 < μ₁ j → j ∈ s₀ := by
      intro j hj
      rw [← hθ₁.2]
      exact dual_support_subset_activeSet hμ₁ hμ₁_eq1 j hj
    obtain ⟨y₂₀, hy₂₀⟩ := hopt θ₂ hθ₂.1
    have hμ₁_eq2 : -(b + F *ᵥ θ₂) ⬝ᵥ μ₁ = mplpOptVal a A b F θ₂ := by
      rw [← hy₂₀.dotProduct_eq_mplpOptVal]
      refine (dual_eq_iff_comp_slack hμ₁ hy₂₀.mem_mplpFeasible).mpr fun j hj ↦ ?_
      have hj2 : j ∈ mplpActiveSet a A b F θ₂ := by rw [hθ₂.2]; exact hμ₁_supp j hj
      exact (Finset.mem_filter.mp hj2).2 y₂₀ hy₂₀
    have hdual_comb :
        -(b + F *ᵥ θ) ⬝ᵥ μ₁ = t₁ * mplpOptVal a A b F θ₁ + t₂ * mplpOptVal a A b F θ₂ := by
      have hlin : b + F *ᵥ θ = t₁ • (b + F *ᵥ θ₁) + t₂ • (b + F *ᵥ θ₂) := by
        ext i
        simp only [θ, Pi.add_apply, Pi.smul_apply, Matrix.mulVec_add, Matrix.mulVec_smul,
          smul_eq_mul]
        calc
          b i + (t₁ * (F *ᵥ θ₁) i + t₂ * (F *ᵥ θ₂) i)
              = (t₁ + t₂) * b i + (t₁ * (F *ᵥ θ₁) i + t₂ * (F *ᵥ θ₂) i) := by rw [ht12, one_mul]
          _ = t₁ * (b i + (F *ᵥ θ₁) i) + t₂ * (b i + (F *ᵥ θ₂) i) := by ring
      rw [neg_dotProduct, hlin, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul,
        smul_eq_mul]
      rw [neg_dotProduct] at hμ₁_eq1 hμ₁_eq2
      rw [← hμ₁_eq1, ← hμ₁_eq2]
      ring
    obtain ⟨yθ, hyθ⟩ := hopt θ hθΘ
    have hweak : -(b + F *ᵥ θ) ⬝ᵥ μ₁ ≤ mplpOptVal a A b F θ := by
      rw [← hyθ.dotProduct_eq_mplpOptVal]
      exact dual_weak_duality hμ₁ hyθ.mem_mplpFeasible
    have hconv := (convexOn_mplpOptVal a A b F hΘ hopt).2 hθ₁.1 hθ₂.1 ht₁ ht₂ ht12
    simp only [smul_eq_mul] at hconv
    have hμ₁_eq : -(b + F *ᵥ θ) ⬝ᵥ μ₁ = mplpOptVal a A b F θ := by linarith
    intro j hj
    exact dual_support_subset_activeSet hμ₁ hμ₁_eq j (hμ₁_pos j hj)

private def dualAffineMap {m p : ℕ} (b : Fin m → ℝ) (F : Matrix (Fin m) (Fin p) ℝ)
    (μ : Fin m → ℝ) : (Fin p → ℝ) →ᵃ[ℝ] ℝ where
  toFun θ := -(b + F *ᵥ θ) ⬝ᵥ μ
  linear :=
    { toFun := fun v ↦ -(F *ᵥ v) ⬝ᵥ μ
      map_add' := fun u v ↦ by
        rw [Matrix.mulVec_add, neg_add, add_dotProduct]
      map_smul' := fun r v ↦ by
        rw [Matrix.mulVec_smul, neg_dotProduct, neg_dotProduct, smul_dotProduct, smul_eq_mul,
          RingHom.id_apply, smul_eq_mul]
        ring }
  map_vadd' p v := by
    simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Matrix.mulVec_add, add_comm (F *ᵥ v) (F *ᵥ p), ← add_assoc, neg_add, add_dotProduct,
      add_comm]

/-- On each critical region `mplpCriticalRegion a A b F Θ s₀`, the MPLP optimal value function
agrees with a global affine lower bound `φ` on `Θ`. -/
theorem exists_affineMap_eqOn_mplpCriticalRegion {m n p : ℕ}
    (a : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (F : Matrix (Fin m) (Fin p) ℝ) (Θ : Set (Fin p → ℝ))
    (hopt : ∀ θ ∈ Θ, (mplpOptSet a A b F θ).Nonempty) (s₀ : Finset (Fin m)) :
    ∃ φ : (Fin p → ℝ) →ᵃ[ℝ] ℝ,
      (∀ θ ∈ Θ, φ θ ≤ mplpOptVal a A b F θ) ∧
      ∀ θ ∈ mplpCriticalRegion a A b F Θ s₀, mplpOptVal a A b F θ = φ θ := by
  classical
  by_cases hcr : (mplpCriticalRegion a A b F Θ s₀).Nonempty
  · obtain ⟨θ₀, hθ₀⟩ := hcr
    obtain ⟨y₀, hy₀⟩ := hopt θ₀ hθ₀.1
    obtain ⟨μ, hμ, hμ_eq⟩ := exists_dual_optimal hy₀
    have hμ_opt : -(b + F *ᵥ θ₀) ⬝ᵥ μ = mplpOptVal a A b F θ₀ :=
      hμ_eq.trans hy₀.dotProduct_eq_mplpOptVal
    have hμ_supp : ∀ j, 0 < μ j → j ∈ s₀ := by
      intro j hj
      rw [← hθ₀.2]
      exact dual_support_subset_activeSet hμ hμ_opt j hj
    refine ⟨dualAffineMap b F μ, fun θ hθ ↦ ?_, fun θ hθ ↦ ?_⟩
    · obtain ⟨y, hy⟩ := hopt θ hθ
      rw [← hy.dotProduct_eq_mplpOptVal]
      exact dual_weak_duality hμ hy.mem_mplpFeasible
    · obtain ⟨y, hy⟩ := hopt θ hθ.1
      rw [← hy.dotProduct_eq_mplpOptVal]
      symm
      refine (dual_eq_iff_comp_slack hμ hy.mem_mplpFeasible).mpr fun j hj ↦ ?_
      have hj_act : j ∈ mplpActiveSet a A b F θ := by rw [hθ.2]; exact hμ_supp j hj
      exact (Finset.mem_filter.mp hj_act).2 y hy
  · by_cases hΘne : Θ.Nonempty
    · obtain ⟨θ₀, hθ₀⟩ := hΘne
      obtain ⟨y₀, hy₀⟩ := hopt θ₀ hθ₀
      obtain ⟨μ, hμ, _⟩ := exists_dual_optimal hy₀
      refine ⟨dualAffineMap b F μ, fun θ hθ ↦ ?_, fun θ hθ ↦ False.elim (hcr ⟨θ, hθ⟩)⟩
      obtain ⟨y, hy⟩ := hopt θ hθ
      rw [← hy.dotProduct_eq_mplpOptVal]
      exact dual_weak_duality hμ hy.mem_mplpFeasible
    · refine ⟨0, fun θ hθ ↦ False.elim (hΘne ⟨θ, hθ⟩),
        fun θ hθ ↦ False.elim (hcr ⟨θ, hθ⟩)⟩

/-- Over any nonempty domain `Θ` with primal attainment, `mplpOptVal a A b F` equals the pointwise
maximum of a nonempty finite family of affine maps. -/
theorem exists_finset_affineMap_sup'_eq_mplpOptVal {m n p : ℕ}
    (a : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (F : Matrix (Fin m) (Fin p) ℝ) {Θ : Set (Fin p → ℝ)}
    (_hΘne : Θ.Nonempty) (hopt : ∀ θ ∈ Θ, (mplpOptSet a A b F θ).Nonempty) :
    ∃ (ℱ : Finset ((Fin p → ℝ) →ᵃ[ℝ] ℝ)) (hℱ : ℱ.Nonempty),
      ∀ θ ∈ Θ, mplpOptVal a A b F θ = ℱ.sup' hℱ (fun φ ↦ φ θ) := by
  classical
  have hchoose : ∀ s₀ : Finset (Fin m), ∃ φ : (Fin p → ℝ) →ᵃ[ℝ] ℝ,
      (∀ θ ∈ Θ, φ θ ≤ mplpOptVal a A b F θ) ∧
      ∀ θ ∈ mplpCriticalRegion a A b F Θ s₀, mplpOptVal a A b F θ = φ θ :=
    fun s₀ ↦ exists_affineMap_eqOn_mplpCriticalRegion a A b F Θ hopt s₀
  choose φ hφ_le hφ_eq using hchoose
  let ℱ : Finset ((Fin p → ℝ) →ᵃ[ℝ] ℝ) := (Finset.univ : Finset (Finset (Fin m))).image φ
  have hℱ : ℱ.Nonempty := ⟨φ ∅, Finset.mem_image_of_mem φ (Finset.mem_univ ∅)⟩
  refine ⟨ℱ, hℱ, fun θ hθ ↦ le_antisymm ?_ ?_⟩
  · have hmem : φ (mplpActiveSet a A b F θ) ∈ ℱ :=
      Finset.mem_image_of_mem φ (Finset.mem_univ _)
    have heq : mplpOptVal a A b F θ = φ (mplpActiveSet a A b F θ) θ :=
      hφ_eq (mplpActiveSet a A b F θ) θ ⟨hθ, rfl⟩
    rw [heq]
    exact Finset.le_sup' (fun ψ : (Fin p → ℝ) →ᵃ[ℝ] ℝ ↦ ψ θ) hmem
  · refine Finset.sup'_le hℱ _ fun ψ hψ ↦ ?_
    obtain ⟨s₀, _, rfl⟩ := Finset.mem_image.mp hψ
    exact hφ_le s₀ θ hθ

private lemma continuous_affineMap_pi {p : ℕ} (ψ : (Fin p → ℝ) →ᵃ[ℝ] ℝ) : Continuous ψ := by
  have hfun : (ψ : (Fin p → ℝ) → ℝ) =
      fun θ ↦ (∑ i : Fin p, θ i * ψ.linear (Pi.single i 1)) + ψ 0 := by
    ext θ
    have hθ : θ = ∑ i : Fin p, θ i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hlin : ψ.linear θ = ∑ i : Fin p, θ i * ψ.linear (Pi.single i 1) := by
      conv_lhs => rw [hθ]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [LinearMap.map_smul, smul_eq_mul]
    rw [show ψ θ = ψ.linear θ + ψ 0 by simpa [vadd_eq_add] using ψ.map_vadd 0 θ, hlin]
  rw [hfun]
  have hsum : ∀ s : Finset (Fin p),
      Continuous fun θ : Fin p → ℝ ↦ ∑ i ∈ s, θ i * ψ.linear (Pi.single i 1) := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simpa using continuous_const
    | @insert i s hi ih =>
      have heq : (fun θ : Fin p → ℝ ↦ ∑ j ∈ insert i s, θ j * ψ.linear (Pi.single j 1)) =
          fun θ ↦ θ i * ψ.linear (Pi.single i 1) + ∑ j ∈ s, θ j * ψ.linear (Pi.single j 1) := by
        ext θ
        exact Finset.sum_insert hi
      rw [heq]
      exact ((continuous_apply i).mul continuous_const).add ih
  exact (hsum Finset.univ).add continuous_const

private lemma continuous_finset_sup'_affineMap {p : ℕ}
    (ℱ : Finset ((Fin p → ℝ) →ᵃ[ℝ] ℝ)) (hℱ : ℱ.Nonempty) :
    Continuous fun θ : Fin p → ℝ ↦ ℱ.sup' hℱ (fun φ ↦ φ θ) := by
  induction hℱ using Finset.Nonempty.cons_induction with
  | singleton φ =>
    simpa using continuous_affineMap_pi φ
  | cons φ s hφs hs ih =>
    have hfun :
        (fun θ : Fin p → ℝ ↦ (Finset.cons φ s hφs).sup' (Finset.cons_nonempty hφs) (fun ψ ↦ ψ θ)) =
        fun θ ↦ max (φ θ) (s.sup' hs (fun ψ ↦ ψ θ)) := by
      ext θ
      exact Finset.sup'_cons (f := fun ψ : (Fin p → ℝ) →ᵃ[ℝ] ℝ ↦ ψ θ) hs
    rw [hfun]
    exact (continuous_affineMap_pi φ).max ih

/-- Continuity of `mplpOptVal a A b F` on any parameter set `Θ` with primal attainment. -/
theorem continuousOn_mplpOptVal {m n p : ℕ} (a : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (F : Matrix (Fin m) (Fin p) ℝ) {Θ : Set (Fin p → ℝ)}
    (hopt : ∀ θ ∈ Θ, (mplpOptSet a A b F θ).Nonempty) :
    ContinuousOn (mplpOptVal a A b F) Θ := by
  by_cases hΘne : Θ.Nonempty
  · obtain ⟨ℱ, hℱ, hEq⟩ := exists_finset_affineMap_sup'_eq_mplpOptVal a A b F hΘne hopt
    exact (continuous_finset_sup'_affineMap ℱ hℱ).continuousOn.congr hEq
  · rw [Set.not_nonempty_iff_eq_empty.mp hΘne]
    exact continuousOn_empty _

end MultiParametricLinear

end Optimization

end Papers.arxiv_2408_05185
