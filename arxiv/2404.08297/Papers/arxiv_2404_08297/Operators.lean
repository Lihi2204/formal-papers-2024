module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brayan M. Shali, Henk J. van Waarde,
   "Towards a representer theorem for identification of passive systems", arXiv:2404.08297 (v1),
   https://arxiv.org/abs/2404.08297. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Nonnegative Operators, Block Operators, and Data Misfit

This module formalizes the Hilbert-space operator preliminaries and empirical data-misfit
functional for operator-valued identification of passive and nonnegative input-output systems
(`arXiv:2404.08297v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_08297.IsNonnegOp`: nonnegativity predicate `∀ u, 0 ≤ ⟪G u, u⟫_ℝ` for a
  (possibly nonlinear or non-self-adjoint) operator `G : U → U` on a real inner product space.
* `Papers.arxiv_2404_08297.nonnegCLMSet`: the closed convex cone `ℬ⁺(U)` of nonnegative
  bounded linear operators `G : U →L[ℝ] U`, together with closure under congruence and an
  explicit non-self-adjoint witness on `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2404_08297.vecToCLM` and `Papers.arxiv_2404_08297.outerCLM`: identification
  of a vector `w : W` with `α ↦ α • w` in `ℝ →L[ℝ] W` and the rank-one outer product `w₁ w₂*`
  on a real Hilbert space.
* `Papers.arxiv_2404_08297.SignalTuple`, `Papers.arxiv_2404_08297.tupleSingleCLM`,
  `Papers.arxiv_2404_08297.tupleProjCLM`: the `ℓ₂`-product Hilbert space `Uⁿ` and its
  coordinate injection and projection operators.
* `Papers.arxiv_2404_08297.blockCLM` and `Papers.arxiv_2404_08297.blockEntries`: mutual
  isomorphisms between `n × n` operator matrices `Matrix (Fin n) (Fin n) (U →L[ℝ] U)` and
  bounded linear operators on `Uⁿ`, preserving algebra operations and Hilbert adjoints.
* `Papers.arxiv_2404_08297.rowCLM` and `Papers.arxiv_2404_08297.colCLM`: horizontal row
  operators `Φ = [F₀ … F_{n-1}] : Uⁿ →L[ℝ] W` and vertical column operators `W →L[ℝ] Uⁿ`, their
  mutual adjointness, range characterization, and block-matrix expansions.
* `Papers.arxiv_2404_08297.dataMisfit`: the empirical squared-norm data misfit
  `L(G) = ∑ i, ‖G (u i) - y i‖ ^ 2`.

## Source correspondence

* Section II (`sec:notation`, `arXiv:2404.08297v1`, lines 143–162, equations (2)–(5) /
  `eq:block_operator`): `IsNonnegOp`, `nonnegCLMSet`, `vecToCLM`, `outerCLM`, `SignalTuple`,
  `inner_signalTuple`, `blockCLM`, `blockEntries`, `blockCLM_blockEntries`.
* Section III (`sec:problem`, lines 209–218, equations (11)–(12) / `eq:data`, `eq:misfit`):
  `dataMisfit`, `dataMisfit_nonneg`, `dataMisfit_eq_zero_iff`,
  `dataMisfit_eq_norm_signalTuple_sub_sq`.
* Section V (`sec:nonnegative`, lines 341–346, 391–394, 458–478): `IsNonnegOp.feature_conj`,
  `rowCLM`, `colCLM`, `adjoint_rowCLM`, `rowCLM_comp_blockCLM_comp_adjoint`,
  `adjoint_rowCLM_comp_rowCLM`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2404_08297

/-! ### Nonnegative operators and the cone `ℬ⁺(U)` -/

section NonnegOp

section Seminormed

variable {U : Type*} [SeminormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- An operator `G : U → U` on a real inner product space is nonnegative if `0 ≤ ⟪G u, u⟫_ℝ`
for every `u : U`. This applies equally to nonlinear maps and to non-self-adjoint linear maps. -/
def IsNonnegOp (G : U → U) : Prop :=
  ∀ u : U, 0 ≤ ⟪G u, u⟫_ℝ

theorem isNonnegOp_def (G : U → U) : IsNonnegOp G = ∀ u : U, 0 ≤ ⟪G u, u⟫_ℝ := by rfl

@[simp, grind =]
theorem isNonnegOp_iff {G : U → U} : IsNonnegOp G ↔ ∀ u : U, 0 ≤ ⟪G u, u⟫_ℝ := by rfl

theorem IsNonnegOp.inner_nonneg_left {G : U → U} (hG : IsNonnegOp G) (u : U) : 0 ≤ ⟪G u, u⟫_ℝ :=
  hG u

theorem IsNonnegOp.inner_nonneg_right {G : U → U} (hG : IsNonnegOp G) (u : U) : 0 ≤ ⟪u, G u⟫_ℝ := by
  rw [real_inner_comm]
  exact hG u

theorem isNonnegOp_zero : IsNonnegOp (0 : U → U) := fun u ↦ by simp

theorem isNonnegOp_id : IsNonnegOp (id : U → U) := fun u ↦ real_inner_self_nonneg (x := u)

theorem isNonnegOp_fun_id : IsNonnegOp (fun u : U ↦ u) := isNonnegOp_id

theorem IsNonnegOp.add {G₁ G₂ : U → U} (h₁ : IsNonnegOp G₁) (h₂ : IsNonnegOp G₂) :
    IsNonnegOp (G₁ + G₂) := fun u ↦ by
  simp only [Pi.add_apply, inner_add_left]
  exact add_nonneg (h₁ u) (h₂ u)

theorem IsNonnegOp.smul {G : U → U} {c : ℝ} (hc : 0 ≤ c) (hG : IsNonnegOp G) :
    IsNonnegOp (c • G) := fun u ↦ by
  simp only [Pi.smul_apply, real_inner_smul_left]
  exact mul_nonneg hc (hG u)

end Seminormed

section Normed

variable {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Conjugating a nonnegative operator `G : W → W` by a bounded linear map `A : U →L[ℝ] W` via
`u ↦ A.adjoint (G (A u))` preserves nonnegativity. -/
theorem IsNonnegOp.adjoint_conj_clm [CompleteSpace U] [CompleteSpace W]
    (A : U →L[ℝ] W) {G : W → W} (hG : IsNonnegOp G) :
    IsNonnegOp (fun u ↦ A.adjoint (G (A u))) := fun u ↦ by
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact hG (A u)

/-- Conjugating a nonnegative operator `G : U → U` by the adjoint of `B : U →L[ℝ] W` via
`w ↦ B (G (B.adjoint w))` preserves nonnegativity. -/
theorem IsNonnegOp.conj_adjoint_clm [CompleteSpace U] [CompleteSpace W]
    (B : U →L[ℝ] W) {G : U → U} (hG : IsNonnegOp G) :
    IsNonnegOp (fun w ↦ B (G (B.adjoint w))) := fun w ↦ by
  rw [← ContinuousLinearMap.adjoint_inner_right]
  exact hG (B.adjoint w)

/-- For any state-dependent feature map `φ : U → (U →L[ℝ] W)` and nonnegative operator
`G : W → W`, the induced nonlinear input-output operator `u ↦ (φ u).adjoint (G (φ u u))`
is nonnegative. -/
theorem IsNonnegOp.feature_conj [CompleteSpace U] [CompleteSpace W]
    (φ : U → (U →L[ℝ] W)) {G : W → W} (hG : IsNonnegOp G) :
    IsNonnegOp (fun u ↦ (φ u).adjoint (G (φ u u))) := fun u ↦ by
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact hG (φ u u)

/-- Conjugating a nonnegative operator `G : W → W` by a linear map `A : U →ₗ[ℝ] W` on
finite-dimensional spaces via `u ↦ A.adjoint (G (A u))` preserves nonnegativity. -/
theorem IsNonnegOp.adjoint_conj_linearMap [FiniteDimensional ℝ U] [FiniteDimensional ℝ W]
    (A : U →ₗ[ℝ] W) {G : W → W} (hG : IsNonnegOp G) :
    IsNonnegOp (fun u ↦ A.adjoint (G (A u))) := fun u ↦ by
  rw [LinearMap.adjoint_inner_left]
  exact hG (A u)

end Normed

/-- The subset `ℬ⁺(U)` of nonnegative bounded linear operators on a real inner product space `U`.
Unlike `ContinuousLinearMap.IsPositive`, membership in `nonnegCLMSet U` does not require
symmetry or self-adjointness. -/
def nonnegCLMSet (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U] :
    Set (U →L[ℝ] U) :=
  {G : U →L[ℝ] U | IsNonnegOp G}

theorem nonnegCLMSet_def (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U] :
    nonnegCLMSet U = {G : U →L[ℝ] U | IsNonnegOp G} := by rfl

section NormedCone

variable {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

@[simp, grind =]
theorem mem_nonnegCLMSet_iff {G : U →L[ℝ] U} : G ∈ nonnegCLMSet U ↔ IsNonnegOp G := by rfl

theorem zero_mem_nonnegCLMSet : (0 : U →L[ℝ] U) ∈ nonnegCLMSet U := fun u ↦ by simp

theorem id_mem_nonnegCLMSet : ContinuousLinearMap.id ℝ U ∈ nonnegCLMSet U := fun _ ↦
  real_inner_self_nonneg

theorem one_mem_nonnegCLMSet : (1 : U →L[ℝ] U) ∈ nonnegCLMSet U := id_mem_nonnegCLMSet

theorem add_mem_nonnegCLMSet {G₁ G₂ : U →L[ℝ] U}
    (h₁ : G₁ ∈ nonnegCLMSet U) (h₂ : G₂ ∈ nonnegCLMSet U) :
    G₁ + G₂ ∈ nonnegCLMSet U :=
  IsNonnegOp.add h₁ h₂

theorem smul_mem_nonnegCLMSet {c : ℝ} (hc : 0 ≤ c) {G : U →L[ℝ] U} (hG : G ∈ nonnegCLMSet U) :
    c • G ∈ nonnegCLMSet U :=
  IsNonnegOp.smul hc hG

theorem convex_nonnegCLMSet : Convex ℝ (nonnegCLMSet U) := fun _ h₁ _ h₂ _ _ ha hb _ ↦
  add_mem_nonnegCLMSet (smul_mem_nonnegCLMSet ha h₁) (smul_mem_nonnegCLMSet hb h₂)

theorem isClosed_nonnegCLMSet : IsClosed (nonnegCLMSet U) := by
  have hEq : nonnegCLMSet U = ⋂ u : U, {G : U →L[ℝ] U | 0 ≤ ⟪G u, u⟫_ℝ} := by
    ext G
    simp [nonnegCLMSet]
  rw [hEq]
  refine isClosed_iInter fun u ↦ isClosed_le continuous_const ?_
  exact Continuous.inner (ContinuousLinearMap.apply ℝ U u).continuous continuous_const

/-- Every symmetric positive bounded linear operator belongs to `nonnegCLMSet U`. -/
theorem ContinuousLinearMap.IsPositive.mem_nonnegCLMSet {G : U →L[ℝ] U}
    (hG : ContinuousLinearMap.IsPositive G) :
    G ∈ nonnegCLMSet U := fun u ↦ by
  simpa using hG.re_inner_nonneg_left u

/-- Alias of `ContinuousLinearMap.IsPositive.mem_nonnegCLMSet` with flat namespace naming. -/
theorem mem_nonnegCLMSet_of_isPositive {G : U →L[ℝ] U} (hG : ContinuousLinearMap.IsPositive G) :
    G ∈ nonnegCLMSet U :=
  ContinuousLinearMap.IsPositive.mem_nonnegCLMSet hG

/-- If `Q ∈ nonnegCLMSet W` and `A : U →L[ℝ] W`, then `A* Q A ∈ nonnegCLMSet U`. -/
theorem adjoint_conj_mem_nonnegCLMSet [CompleteSpace U] [CompleteSpace W]
    (A : U →L[ℝ] W) {Q : W →L[ℝ] W} (hQ : Q ∈ nonnegCLMSet W) :
    A.adjoint.comp (Q.comp A) ∈ nonnegCLMSet U :=
  IsNonnegOp.adjoint_conj_clm A hQ

/-- If `Q ∈ nonnegCLMSet U` and `B : U →L[ℝ] W`, then `B Q B* ∈ nonnegCLMSet W`. -/
theorem conj_adjoint_mem_nonnegCLMSet [CompleteSpace U] [CompleteSpace W]
    (B : U →L[ℝ] W) {Q : U →L[ℝ] U} (hQ : Q ∈ nonnegCLMSet U) :
    B.comp (Q.comp B.adjoint) ∈ nonnegCLMSet W :=
  IsNonnegOp.conj_adjoint_clm B hQ

end NormedCone

/-- The cone `nonnegCLMSet (EuclideanSpace ℝ (Fin 2))` strictly contains the self-adjoint
positive cone: the planar quarter-turn skew-symmetric operator `(u₀, u₁) ↦ (-u₁, u₀)` is
nonnegative (`⟪J u, u⟫_ℝ = 0` everywhere) yet not self-adjoint. -/
theorem exists_mem_nonnegCLMSet_not_isSelfAdjoint_finTwo :
    ∃ J : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      J ∈ nonnegCLMSet (EuclideanSpace ℝ (Fin 2)) ∧ ¬ IsSelfAdjoint J := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  let J : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    e.symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 ↦ if i = 0 then -p₁ else p₀)
  refine ⟨J, fun u ↦ ?_, fun hSA ↦ ?_⟩
  · rw [PiLp.inner_apply, Fin.sum_univ_two]
    have h0 : J u 0 = -u 1 := rfl
    have h1 : J u 1 = u 0 := rfl
    rw [h0, h1, Real.inner_apply, Real.inner_apply]
    linarith
  · have hAdj : J.adjoint = J := hSA
    let u₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let u₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have hInner := ContinuousLinearMap.adjoint_inner_right J u₀ u₁
    rw [hAdj] at hInner
    have hLHS : ⟪u₀, J u₁⟫_ℝ = -1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      have hJ0 : J u₁ 0 = -u₁ 1 := rfl
      have hJ1 : J u₁ 1 = u₁ 0 := rfl
      rw [hJ0, hJ1]
      simp [u₀, u₁]
    have hRHS : ⟪J u₀, u₁⟫_ℝ = 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      have hJ0 : J u₀ 0 = -u₀ 1 := rfl
      have hJ1 : J u₀ 1 = u₀ 0 := rfl
      rw [hJ0, hJ1]
      simp [u₀, u₁]
    linarith

end NonnegOp

/-! ### Vector-as-operator and rank-one outer products `w₁ w₂*` -/

section OuterCLM

variable {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Identification of a vector `w : W` with the bounded linear operator `α ↦ α • w` in
`ℝ →L[ℝ] W`. -/
def vecToCLM (w : W) : ℝ →L[ℝ] W :=
  ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) w

theorem vecToCLM_def (w : W) : vecToCLM w = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) w := by
  rfl

@[simp, grind =]
theorem vecToCLM_apply (w : W) (α : ℝ) : vecToCLM w α = α • w := by simp [vecToCLM]

theorem vecToCLM_eq_toSpanSingleton (w : W) :
    vecToCLM w = ContinuousLinearMap.toSpanSingleton ℝ w := by
  ext
  simp

theorem adjoint_vecToCLM [CompleteSpace W] (w : W) : (vecToCLM w).adjoint = innerSL ℝ w := by
  rw [vecToCLM_eq_toSpanSingleton, ContinuousLinearMap.adjoint_toSpanSingleton]

@[simp, grind =]
theorem adjoint_vecToCLM_apply [CompleteSpace W] (w z : W) : (vecToCLM w).adjoint z = ⟪w, z⟫_ℝ := by
  rw [adjoint_vecToCLM]
  rfl

/-- The rank-one outer-product operator `w₁ w₂* : W →L[ℝ] W` sending `z ↦ ⟪w₂, z⟫_ℝ • w₁`. -/
def outerCLM [CompleteSpace W] (w₁ w₂ : W) : W →L[ℝ] W :=
  (vecToCLM w₁).comp (vecToCLM w₂).adjoint

theorem outerCLM_def [CompleteSpace W] (w₁ w₂ : W) :
    outerCLM w₁ w₂ = (vecToCLM w₁).comp (vecToCLM w₂).adjoint := by rfl

@[simp, grind =]
theorem outerCLM_apply [CompleteSpace W] (w₁ w₂ z : W) : outerCLM w₁ w₂ z = ⟪w₂, z⟫_ℝ • w₁ := by
  simp [outerCLM]

theorem outerCLM_eq_rankOne [CompleteSpace W] (w₁ w₂ : W) :
    outerCLM w₁ w₂ = InnerProductSpace.rankOne ℝ w₁ w₂ := by
  ext z
  simp

@[simp, grind =]
theorem adjoint_outerCLM [CompleteSpace W] (w₁ w₂ : W) :
    (outerCLM w₁ w₂).adjoint = outerCLM w₂ w₁ := by
  simp [outerCLM_eq_rankOne]

theorem outerCLM_self_mem_nonnegCLMSet [CompleteSpace W] (w : W) :
    outerCLM w w ∈ nonnegCLMSet W := fun z ↦ by
  simp only [outerCLM_apply, real_inner_smul_left]
  exact mul_self_nonneg ⟪w, z⟫_ℝ

theorem isSelfAdjoint_outerCLM_self [CompleteSpace W] (w : W) : IsSelfAdjoint (outerCLM w w) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, adjoint_outerCLM]

/-- Pre- and post-composing a rank-one outer product `v₁ v₂*` with bounded linear maps
`A, B : U →L[ℝ] W` yields `(A v₁) (B v₂)*`. -/
theorem comp_outerCLM_comp_adjoint [CompleteSpace U] [CompleteSpace W]
    (A B : U →L[ℝ] W) (v₁ v₂ : U) :
    A.comp ((outerCLM v₁ v₂).comp B.adjoint) = outerCLM (A v₁) (B v₂) := by
  ext w
  simp [ContinuousLinearMap.adjoint_inner_right]

end OuterCLM

/-! ### Product Hilbert space `Uⁿ`, block operators, and row/column operators -/

section BlockAndRowOperators

/-- The `n`-fold `ℓ₂`-product Hilbert space `Uⁿ` of signal tuples `(u₀, …, u_{n-1})`. -/
abbrev SignalTuple (n : ℕ) (U : Type*) : Type _ :=
  PiLp 2 (fun _ : Fin n ↦ U)

theorem norm_signalTuple_sq {n : ℕ} {U : Type*} [SeminormedAddCommGroup U]
    (u : SignalTuple n U) :
    ‖u‖ ^ 2 = ∑ i : Fin n, ‖u i‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 (fun _ : Fin n ↦ U) u

/-- Coordinate projection `u ↦ u i` from `SignalTuple n U` onto `U` as a bounded linear map. -/
def tupleProjCLM (n : ℕ) (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (i : Fin n) : SignalTuple n U →L[ℝ] U :=
  PiLp.proj 2 (fun _ : Fin n ↦ U) i

theorem tupleProjCLM_def (n : ℕ) (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (i : Fin n) :
    tupleProjCLM n U i = PiLp.proj 2 (fun _ : Fin n ↦ U) i := by rfl

/-- Coordinate embedding placing `x : U` in slot `i : Fin n` of `SignalTuple n U` and `0`
elsewhere, as a bounded linear map. -/
def tupleSingleCLM (n : ℕ) (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (i : Fin n) : U →L[ℝ] SignalTuple n U :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ U)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin n ↦ U) i)

theorem tupleSingleCLM_def (n : ℕ) (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (i : Fin n) :
    tupleSingleCLM n U i =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ U)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin n ↦ U) i) := by rfl

section TupleOps

variable {n : ℕ} {U V W : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem inner_signalTuple (u v : SignalTuple n U) : ⟪u, v⟫_ℝ = ∑ i : Fin n, ⟪u i, v i⟫_ℝ :=
  PiLp.inner_apply u v

@[simp, grind =]
theorem tupleProjCLM_apply (i : Fin n) (u : SignalTuple n U) : tupleProjCLM n U i u = u i := by rfl

private theorem signalTuple_sum_apply (f : Fin n → SignalTuple n U) (j : Fin n) :
    (∑ i : Fin n, f i) j = ∑ i : Fin n, f i j :=
  map_sum (tupleProjCLM n U j) f Finset.univ

@[simp, grind =]
theorem tupleSingleCLM_apply (i : Fin n) (x : U) : tupleSingleCLM n U i x = PiLp.single 2 i x := by
  rfl

@[simp]
theorem tupleProjCLM_comp_tupleSingleCLM_same (i : Fin n) :
    (tupleProjCLM n U i).comp (tupleSingleCLM n U i) = ContinuousLinearMap.id ℝ U := by
  ext x
  simp

theorem tupleProjCLM_comp_tupleSingleCLM_of_ne {i j : Fin n} (hij : i ≠ j) :
    (tupleProjCLM n U i).comp (tupleSingleCLM n U j) = 0 := by
  ext x
  simp [hij]

theorem sum_tupleSingleCLM_apply (u : SignalTuple n U) :
    ∑ i : Fin n, tupleSingleCLM n U i (u i) = u := by
  ext j
  rw [signalTuple_sum_apply]
  simp [PiLp.single_apply]

theorem sum_tupleSingleCLM_comp_tupleProjCLM :
    ∑ i : Fin n, (tupleSingleCLM n U i).comp (tupleProjCLM n U i) = 1 := by
  ext u j
  rw [sum_apply, signalTuple_sum_apply]
  simp [PiLp.single_apply]

@[simp, grind =]
theorem adjoint_tupleSingleCLM [CompleteSpace U] (i : Fin n) :
    (tupleSingleCLM n U i).adjoint = tupleProjCLM n U i := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, tupleSingleCLM_apply, inner_signalTuple]
  simp [PiLp.single_apply, apply_ite]

@[simp, grind =]
theorem adjoint_tupleProjCLM [CompleteSpace U] (i : Fin n) :
    (tupleProjCLM n U i).adjoint = tupleSingleCLM n U i := by
  rw [← adjoint_tupleSingleCLM, ContinuousLinearMap.adjoint_adjoint]

/-- Block bounded linear operator on `SignalTuple n U` assembled from an `n × n` matrix `M` of
bounded linear endomorphisms of `U`, acting by `(blockCLM M u) i = ∑ j, M i j (u j)`. -/
def blockCLM (M : Matrix (Fin n) (Fin n) (U →L[ℝ] U)) : SignalTuple n U →L[ℝ] SignalTuple n U :=
  ∑ i : Fin n, ∑ j : Fin n, (tupleSingleCLM n U i).comp ((M i j).comp (tupleProjCLM n U j))

theorem blockCLM_def (M : Matrix (Fin n) (Fin n) (U →L[ℝ] U)) :
    blockCLM M =
      ∑ i : Fin n, ∑ j : Fin n, (tupleSingleCLM n U i).comp ((M i j).comp (tupleProjCLM n U j)) :=
  by rfl

@[simp, grind =]
theorem blockCLM_apply (M : Matrix (Fin n) (Fin n) (U →L[ℝ] U)) (u : SignalTuple n U)
    (i : Fin n) :
    blockCLM M u i = ∑ j : Fin n, M i j (u j) := by
  rw [blockCLM, sum_apply, signalTuple_sum_apply]
  simp_rw [sum_apply, signalTuple_sum_apply]
  simp [PiLp.single_apply]

/-- Extraction of the `(i, j)`-th operator block `M_{ij} ∈ U →L[ℝ] U` from any bounded linear
operator `T` on `SignalTuple n U`. -/
def blockEntries (T : SignalTuple n U →L[ℝ] SignalTuple n U) : Matrix (Fin n) (Fin n) (U →L[ℝ] U) :=
  Matrix.of fun i j ↦ (tupleProjCLM n U i).comp (T.comp (tupleSingleCLM n U j))

theorem blockEntries_def (T : SignalTuple n U →L[ℝ] SignalTuple n U) :
    blockEntries T =
      Matrix.of fun i j ↦ (tupleProjCLM n U i).comp (T.comp (tupleSingleCLM n U j)) := by rfl

@[simp, grind =]
theorem blockEntries_apply (T : SignalTuple n U →L[ℝ] SignalTuple n U) (i j : Fin n) :
    blockEntries T i j = (tupleProjCLM n U i).comp (T.comp (tupleSingleCLM n U j)) := by rfl

@[simp, grind =]
theorem blockEntries_blockCLM (M : Matrix (Fin n) (Fin n) (U →L[ℝ] U)) :
    blockEntries (blockCLM M) = M := by
  ext i j x
  simp [PiLp.single_apply, apply_ite]

@[simp, grind =]
theorem blockCLM_blockEntries (T : SignalTuple n U →L[ℝ] SignalTuple n U) :
    blockCLM (blockEntries T) = T := by
  ext u i
  rw [blockCLM_apply]
  simp only [blockEntries_apply, ContinuousLinearMap.comp_apply, tupleProjCLM_apply]
  rw [← signalTuple_sum_apply, ← map_sum, sum_tupleSingleCLM_apply]

@[simp]
theorem blockCLM_zero : blockCLM (0 : Matrix (Fin n) (Fin n) (U →L[ℝ] U)) = 0 := by
  ext u i
  simp

@[simp]
theorem blockCLM_one : blockCLM (1 : Matrix (Fin n) (Fin n) (U →L[ℝ] U)) = 1 := by
  ext u i
  rw [blockCLM_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji.symm]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

theorem blockCLM_add (M N : Matrix (Fin n) (Fin n) (U →L[ℝ] U)) :
    blockCLM (M + N) = blockCLM M + blockCLM N := by
  ext u i
  simp [Finset.sum_add_distrib]

theorem blockCLM_sub (M N : Matrix (Fin n) (Fin n) (U →L[ℝ] U)) :
    blockCLM (M - N) = blockCLM M - blockCLM N := by
  ext u i
  simp [Finset.sum_sub_distrib]

theorem blockCLM_smul (c : ℝ) (M : Matrix (Fin n) (Fin n) (U →L[ℝ] U)) :
    blockCLM (c • M) = c • blockCLM M := by
  ext u i
  simp [Finset.smul_sum]

theorem blockCLM_comp (M N : Matrix (Fin n) (Fin n) (U →L[ℝ] U)) :
    (blockCLM M).comp (blockCLM N) = blockCLM (M * N) := by
  ext u i
  simp only [ContinuousLinearMap.comp_apply, blockCLM_apply, Matrix.mul_apply, map_sum,
    sum_apply, ContinuousLinearMap.mul_def]
  exact Finset.sum_comm

theorem blockCLM_mul (M N : Matrix (Fin n) (Fin n) (U →L[ℝ] U)) :
    blockCLM M * blockCLM N = blockCLM (M * N) :=
  blockCLM_comp M N

theorem inner_blockCLM (M : Matrix (Fin n) (Fin n) (U →L[ℝ] U)) (u v : SignalTuple n U) :
    ⟪blockCLM M u, v⟫_ℝ = ∑ i : Fin n, ∑ j : Fin n, ⟪M i j (u j), v i⟫_ℝ := by
  rw [inner_signalTuple]
  simp [sum_inner]

theorem mem_nonnegCLMSet_blockCLM_iff {M : Matrix (Fin n) (Fin n) (U →L[ℝ] U)} :
    blockCLM M ∈ nonnegCLMSet (SignalTuple n U) ↔
      ∀ u : SignalTuple n U, 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ⟪M i j (u j), u i⟫_ℝ := by
  simp [inner_blockCLM]

theorem adjoint_blockCLM [CompleteSpace U] (M : Matrix (Fin n) (Fin n) (U →L[ℝ] U)) :
    (blockCLM M).adjoint = blockCLM (Matrix.of fun i j ↦ (M j i).adjoint) := by
  rw [blockCLM_def, map_sum]
  simp_rw [map_sum, ContinuousLinearMap.adjoint_comp, adjoint_tupleProjCLM, adjoint_tupleSingleCLM,
    ContinuousLinearMap.comp_assoc]
  rw [Finset.sum_comm]
  rfl

theorem blockEntries_adjoint [CompleteSpace U]
    (T : SignalTuple n U →L[ℝ] SignalTuple n U) (i j : Fin n) :
    blockEntries T.adjoint i j = (blockEntries T j i).adjoint := by
  nth_rw 1 [← blockCLM_blockEntries T]
  rw [adjoint_blockCLM, blockEntries_blockCLM, Matrix.of_apply]

theorem isSelfAdjoint_blockCLM_iff [CompleteSpace U] {M : Matrix (Fin n) (Fin n) (U →L[ℝ] U)} :
    IsSelfAdjoint (blockCLM M) ↔ ∀ i j : Fin n, (M i j).adjoint = M j i := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, adjoint_blockCLM]
  constructor
  · intro h i j
    have hMat := congr_arg blockEntries h
    rw [blockEntries_blockCLM, blockEntries_blockCLM] at hMat
    exact congr_fun (congr_fun hMat j) i
  · intro h
    exact congr_arg blockCLM (Matrix.ext fun i j ↦ h j i)

/-- Horizontal row operator `Φ = [F₀ … F_{n-1}] : SignalTuple n U →L[ℝ] W` acting by
`rowCLM F v = ∑ i, F i (v i)`. -/
def rowCLM (F : Fin n → (U →L[ℝ] W)) : SignalTuple n U →L[ℝ] W :=
  ∑ i : Fin n, (F i).comp (tupleProjCLM n U i)

theorem rowCLM_def (F : Fin n → (U →L[ℝ] W)) :
    rowCLM F = ∑ i : Fin n, (F i).comp (tupleProjCLM n U i) := by rfl

@[simp, grind =]
theorem rowCLM_apply (F : Fin n → (U →L[ℝ] W)) (v : SignalTuple n U) :
    rowCLM F v = ∑ i : Fin n, F i (v i) := by simp [rowCLM]

@[simp]
theorem rowCLM_comp_tupleSingleCLM (F : Fin n → (U →L[ℝ] W)) (i : Fin n) :
    (rowCLM F).comp (tupleSingleCLM n U i) = F i := by
  ext x
  simp [PiLp.single_apply, apply_ite]

/-- The range of `rowCLM F` equals the supremum (sum) of the ranges of its block columns `F i`. -/
theorem range_rowCLM (F : Fin n → (U →L[ℝ] W)) :
    LinearMap.range (rowCLM F : SignalTuple n U →ₗ[ℝ] W) =
      ⨆ i : Fin n, LinearMap.range (F i : U →ₗ[ℝ] W) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ ?_)
  · rintro w ⟨v, rfl⟩
    change rowCLM F v ∈ ⨆ i : Fin n, LinearMap.range (F i : U →ₗ[ℝ] W)
    rw [rowCLM_apply]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i ⟨v i, rfl⟩
  · rintro w ⟨x, rfl⟩
    exact ⟨tupleSingleCLM n U i x, by simp [PiLp.single_apply, apply_ite]⟩

/-- Vertical column operator `W →L[ℝ] SignalTuple n U` with coordinate blocks `G i : W →L[ℝ] U`,
acting by `(colCLM G w) i = G i w`. -/
def colCLM (G : Fin n → (W →L[ℝ] U)) : W →L[ℝ] SignalTuple n U :=
  ∑ i : Fin n, (tupleSingleCLM n U i).comp (G i)

theorem colCLM_def (G : Fin n → (W →L[ℝ] U)) :
    colCLM G = ∑ i : Fin n, (tupleSingleCLM n U i).comp (G i) := by rfl

@[simp, grind =]
theorem colCLM_apply (G : Fin n → (W →L[ℝ] U)) (w : W) (i : Fin n) :
    colCLM G w i = G i w := by
  rw [colCLM, sum_apply, signalTuple_sum_apply]
  simp [PiLp.single_apply]

@[simp]
theorem tupleProjCLM_comp_colCLM (G : Fin n → (W →L[ℝ] U)) (i : Fin n) :
    (tupleProjCLM n U i).comp (colCLM G) = G i := by
  ext w
  simp

theorem rowCLM_comp_colCLM (F : Fin n → (U →L[ℝ] W)) (G : Fin n → (V →L[ℝ] U)) :
    (rowCLM F).comp (colCLM G) = ∑ i : Fin n, (F i).comp (G i) := by
  ext v
  simp

theorem colCLM_comp_rowCLM (G : Fin n → (W →L[ℝ] U)) (F : Fin n → (U →L[ℝ] W)) :
    (colCLM G).comp (rowCLM F) = blockCLM (Matrix.of fun i j ↦ (G i).comp (F j)) := by
  ext u i
  simp [map_sum]

theorem adjoint_rowCLM [CompleteSpace U] [CompleteSpace W] (F : Fin n → (U →L[ℝ] W)) :
    (rowCLM F).adjoint = colCLM (fun i ↦ (F i).adjoint) := by
  rw [rowCLM, colCLM, map_sum]
  simp [ContinuousLinearMap.adjoint_comp]

theorem adjoint_colCLM [CompleteSpace U] [CompleteSpace W] (G : Fin n → (W →L[ℝ] U)) :
    (colCLM G).adjoint = rowCLM (fun i ↦ (G i).adjoint) := by
  rw [colCLM, rowCLM, map_sum]
  simp [ContinuousLinearMap.adjoint_comp]

@[simp, grind =]
theorem adjoint_rowCLM_apply [CompleteSpace U] [CompleteSpace W]
    (F : Fin n → (U →L[ℝ] W)) (w : W) (i : Fin n) :
    (rowCLM F).adjoint w i = (F i).adjoint w := by
  rw [adjoint_rowCLM, colCLM_apply]

theorem adjoint_rowCLM_comp [CompleteSpace U] [CompleteSpace W]
    (F : Fin n → (U →L[ℝ] W)) (B : V →L[ℝ] W) :
    (rowCLM F).adjoint.comp B = colCLM (fun i ↦ (F i).adjoint.comp B) := by
  ext v i
  simp

theorem rowCLM_comp_blockCLM_comp_adjoint [CompleteSpace U] [CompleteSpace W]
    (F : Fin n → (U →L[ℝ] W)) (T : SignalTuple n U →L[ℝ] SignalTuple n U) :
    (rowCLM F).comp (T.comp (rowCLM F).adjoint) =
      ∑ i : Fin n, ∑ j : Fin n, (F i).comp ((blockEntries T i j).comp (F j).adjoint) := by
  ext w
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, adjoint_rowCLM, rowCLM_apply]
  simp only [sum_apply, ContinuousLinearMap.comp_apply, blockEntries_apply, tupleProjCLM_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [colCLM_def, sum_apply, map_sum, signalTuple_sum_apply, map_sum]
  rfl

theorem rowCLM_comp_blockCLM_matrix_comp_adjoint [CompleteSpace U] [CompleteSpace W]
    (F : Fin n → (U →L[ℝ] W)) (M : Matrix (Fin n) (Fin n) (U →L[ℝ] U)) :
    (rowCLM F).comp ((blockCLM M).comp (rowCLM F).adjoint) =
      ∑ i : Fin n, ∑ j : Fin n, (F i).comp ((M i j).comp (F j).adjoint) := by
  rw [rowCLM_comp_blockCLM_comp_adjoint, blockEntries_blockCLM]

theorem adjoint_rowCLM_comp_rowCLM [CompleteSpace U] [CompleteSpace W]
    (F : Fin n → (U →L[ℝ] W)) :
    (rowCLM F).adjoint.comp (rowCLM F) =
      blockCLM (Matrix.of fun i j ↦ (F i).adjoint.comp (F j)) := by
  rw [adjoint_rowCLM, colCLM_comp_rowCLM]

end TupleOps

end BlockAndRowOperators

/-! ### Empirical data misfit functional `L(G)` -/

section DataMisfit

/-- Empirical squared-norm data misfit `L(G) = ∑ i, ‖G (u i) - y i‖ ^ 2` for `n` input-output
data pairs `(u i, y i)` in `U × U`. -/
def dataMisfit {n : ℕ} {U : Type*} [SeminormedAddCommGroup U]
    (u y : Fin n → U) (G : U → U) : ℝ :=
  ∑ i : Fin n, ‖G (u i) - y i‖ ^ 2

theorem dataMisfit_def {n : ℕ} {U : Type*} [SeminormedAddCommGroup U]
    (u y : Fin n → U) (G : U → U) :
    dataMisfit u y G = ∑ i : Fin n, ‖G (u i) - y i‖ ^ 2 := by rfl

@[simp, grind =]
theorem dataMisfit_apply {n : ℕ} {U : Type*} [SeminormedAddCommGroup U]
    (u y : Fin n → U) (G : U → U) :
    dataMisfit u y G = ∑ i : Fin n, ‖G (u i) - y i‖ ^ 2 := by rfl

theorem dataMisfit_congr {n : ℕ} {U : Type*} [SeminormedAddCommGroup U]
    {u y : Fin n → U} {G₁ G₂ : U → U} (h : ∀ i : Fin n, G₁ (u i) = G₂ (u i)) :
    dataMisfit u y G₁ = dataMisfit u y G₂ :=
  Finset.sum_congr rfl fun i _ ↦ by rw [h i]

theorem dataMisfit_nonneg {n : ℕ} {U : Type*} [SeminormedAddCommGroup U]
    (u y : Fin n → U) (G : U → U) :
    0 ≤ dataMisfit u y G :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem dataMisfit_eq_zero_iff {n : ℕ} {U : Type*} [NormedAddCommGroup U]
    (u y : Fin n → U) (G : U → U) :
    dataMisfit u y G = 0 ↔ ∀ i : Fin n, G (u i) = y i := by
  rw [dataMisfit_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [sub_eq_zero]

theorem dataMisfit_eq_norm_signalTuple_sub_sq {n : ℕ} {U : Type*} [SeminormedAddCommGroup U]
    (u y : Fin n → U) (G : U → U) :
    dataMisfit u y G = ‖(WithLp.toLp 2 fun i ↦ G (u i)) - WithLp.toLp 2 y‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  rfl

end DataMisfit

end Papers.arxiv_2404_08297
