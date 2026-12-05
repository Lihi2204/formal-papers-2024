module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony M. Bloch, Peter E. Crouch, Tudor S.
   Ratiu, "Symmetric Discrete Optimal Control and Deep Learning", arXiv:2404.06556,
   https://arxiv.org/abs/2404.06556v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2404_06556.Defs
public import Papers.arxiv_2404_06556.LocalEquivalence

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Discrete Symmetric Rigid Body Optimal Control (§2.1)

Formalization of Section 2.1 of Anthony M. Bloch, Peter E. Crouch, and Tudor S. Ratiu,
*Symmetric Discrete Optimal Control and Deep Learning* (`arXiv:2404.06556`,
`OptDeep_2024m2.tex`, lines 409–662); Section 2.2 (classical
Moser–Veselov equations) is formalized in `Papers.arxiv_2404_06556.MoserVeselov`.

## Main declarations

- **Skew-symmetric subspace and linear extrema on `SO(n)` (L487–L503)**:
  `soSubspace`, `mem_soSubspace_iff`, `eq_transpose_of_forall_skew_trace_eq_zero`,
  `trace_mul_symm_of_isLocalMinOn_SO`, `exists_symm_lagrange_multiplier_SO`.
- **Moser–Veselov functional identity (L477–L485, eq. `mvl` L725)**:
  `moserVeselovAction`, `matrixRollout_mem_SO`, `discreteRigidBodyCost_eq_moserVeselov`.
- **Theorem 1 (`discrbopteqns`, `Ukdef`, L444–L536)**:
  `discrete_rigid_body_extremal` (costates in `gl(n)`), `discrete_rigid_body_extremal_SO`
  (costates in `SO(n)` under `‖J_D(U₀)‖_op < 2`), `discrbopteqns_counterexample_not_SO`, and
  `discrete_rigid_body_extremal_SO_witness`.
- **Derivative and local invertibility of `J_D` (L553–L565)**:
  `discreteInertiaOpExp`, `inertiaOpSoCLM`, `hasStrictFDerivAt_discreteInertiaOp_comp_exp`,
  `hasFDerivAt_discreteInertiaOp_comp_exp`, `inertiaOpSoEquiv`,
  `exists_local_inverse_discreteInertiaOp`.
- **Theorem 2 (`discrbopteqnsm`, `Ukdef2`, L589–L662)**:
  `discrete_ml_rigid_body_extremal`, `mvoptprobm1_counterexample_lower_index`, and
  `discrete_ml_rigid_body_witness`.

## Source notes

Two statement discrepancies in Section 2.1 are documented under `## Formalization Notes` in
`Papers/arxiv_2404_06556/README.md` and witnessed here:
1. Theorem 1 (`\label{discrbopteqns}`, L452), `discrbopteqns_counterexample_not_SO`:
   the optimal costates `P_k` lie in `gl(n)` in general and cannot be taken in `SO(n)` whenever
   `‖U₀ Λ - Λ U₀ᵀ‖_op > 2` (while `P_k ∈ SO(n)` holds under `‖U₀ Λ - Λ U₀ᵀ‖_op < 2`).
2. Definition `mvoptprobm1` (L596, L605), `mvoptprobm1_counterexample_lower_index`:
   starting the running-cost sum at `k = 1` instead of `k = 0` omits `U₀` from the objective and
   invalidates `Ukdef2` at `k = 0` for minimizers.
-/

public section

noncomputable section

open Filter Set
open scoped BigOperators InnerProductSpace Matrix Topology ContDiff RightActions

namespace Papers.arxiv_2404_06556

/-! ### 0. Skew-Symmetric Subspace and Private Helpers -/

section SkewSubspace

/-- The real vector subspace `so(n) ⊂ gl(n)` of skew-symmetric `n × n` matrices, represented via
Mathlib's canonical `skewAdjointMatricesSubmodule 1`. -/
abbrev soSubspace (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  skewAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Membership in `soSubspace n` is equivalent to skew-symmetry `Aᵀ = -A`. -/
theorem mem_soSubspace_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    A ∈ soSubspace n ↔ IsSkewMatrix A := by
  simp only [soSubspace, mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint,
    Matrix.IsAdjointPair, Matrix.mul_one, Matrix.one_mul, isSkewMatrix_iff]

private lemma mul_transpose_eq_one_of_mem_SO {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) : Q * Qᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ.1

private lemma transpose_mul_eq_one_of_mem_SO {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) : Qᵀ * Q = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ.1

private lemma transpose_mem_SO {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    Qᵀ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  exact ⟨(Matrix.mem_orthogonalGroup_iff _ _).mpr
    (by rw [Matrix.transpose_transpose]; exact transpose_mul_eq_one_of_mem_SO hQ),
    by rw [Matrix.det_transpose]; exact (Matrix.mem_specialOrthogonalGroup_iff.mp hQ).2⟩

private lemma isSkewMatrix_smul {n : ℕ} (c : ℝ) {Ω : Matrix (Fin n) (Fin n) ℝ}
    (hΩ : IsSkewMatrix Ω) : IsSkewMatrix (c • Ω) := by
  rw [isSkewMatrix_iff] at hΩ ⊢; rw [Matrix.transpose_smul, hΩ, smul_neg]

private lemma isSkewMatrix_conj {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    {Ω : Matrix (Fin n) (Fin n) ℝ} (hΩ : IsSkewMatrix Ω) :
    IsSkewMatrix (R * Ω * Rᵀ) := by
  rw [isSkewMatrix_iff] at hΩ ⊢
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hΩ]
  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

private def elemSkew {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.single i j (1 : ℝ) - Matrix.single j i (1 : ℝ)

private lemma isSkewMatrix_elemSkew {n : ℕ} (i j : Fin n) : IsSkewMatrix (elemSkew i j) := by
  rw [isSkewMatrix_iff]; ext a b
  simp only [elemSkew, Matrix.transpose_apply, Matrix.neg_apply, Matrix.sub_apply,
    Matrix.single_apply, eq_comm (a := i), eq_comm (a := j), and_comm]
  ring

private lemma trace_mul_single_one {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) :
    (B * Matrix.single a b (1 : ℝ)).trace = B b a := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · simp
    · intro c _ hca; simp [hca.symm]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  · intro k _ hkb; exact Finset.sum_eq_zero fun l _ ↦ by simp [hkb.symm]
  · intro hb; exact (hb (Finset.mem_univ b)).elim

/-- If `trace (B * Ω) = 0` for every skew-symmetric matrix `Ω ∈ so(n)`, then `B` is symmetric
(`B = Bᵀ`). -/
theorem eq_transpose_of_forall_skew_trace_eq_zero {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ Ω : Matrix (Fin n) (Fin n) ℝ, IsSkewMatrix Ω → (B * Ω).trace = 0) :
    B = Bᵀ := by
  ext i j
  have htr := hB (elemSkew i j) (isSkewMatrix_elemSkew i j)
  rw [elemSkew, Matrix.mul_sub, Matrix.trace_sub, trace_mul_single_one, trace_mul_single_one] at htr
  simp only [Matrix.transpose_apply]; linarith

private lemma sum_mul_ite_pair {n : ℕ} (f : Fin n → Fin n → ℝ) (a b : Fin n) :
    (∑ i : Fin n, ∑ j : Fin n, f i j * if i = a ∧ j = b then (1 : ℝ) else 0) = f a b := by
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hjb; simp [hjb]
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  · intro i _ hia; exact Finset.sum_eq_zero fun j _ ↦ by simp [hia]
  · intro ha; exact (ha (Finset.mem_univ a)).elim

private lemma exists_skew_trace_rep_of_dual {n : ℕ} (L : Module.Dual ℝ (soSubspace n)) :
    ∃ μ : Matrix (Fin n) (Fin n) ℝ, IsSkewMatrix μ ∧
      ∀ η : soSubspace n, L η = -(μ * (η : Matrix (Fin n) (Fin n) ℝ)).trace := by
  let e : Fin n → Fin n → soSubspace n :=
    fun i j ↦ ⟨elemSkew i j, mem_soSubspace_iff.mpr (isSkewMatrix_elemSkew i j)⟩
  have he_swap : ∀ i j : Fin n, e j i = -e i j := fun i j ↦ by
    ext a b
    simp only [e, elemSkew, Submodule.coe_neg, Matrix.neg_apply, Matrix.sub_apply]
    ring
  let μ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ (1 / 2 : ℝ) * L (e i j)
  have hμ_skew : IsSkewMatrix μ := by
    rw [isSkewMatrix_iff]; ext i j
    rw [Matrix.transpose_apply, Matrix.neg_apply]
    dsimp only [μ, Matrix.of_apply]
    rw [he_swap i j, map_neg]; ring
  refine ⟨μ, hμ_skew, fun η ↦ ?_⟩
  let A : Matrix (Fin n) (Fin n) ℝ := η
  have hη_skew : ∀ a b : Fin n, A b a = -A a b := fun a b ↦ by
    simpa [A, Matrix.transpose_apply] using
      congrFun (congrFun ((isSkewMatrix_iff _).mp (mem_soSubspace_iff.mp η.2)) a) b
  have hdecomp : η = (1 / 2 : ℝ) • ∑ i : Fin n, ∑ j : Fin n, A i j • e i j := by
    ext a b
    simp only [Submodule.coe_smul_of_tower, Submodule.coe_sum, Matrix.smul_apply,
      Matrix.sum_apply, smul_eq_mul, e, elemSkew, Matrix.sub_apply, Matrix.single_apply,
      mul_sub, Finset.sum_sub_distrib]
    have h1 : (∑ i : Fin n, ∑ j : Fin n,
        A i j * if i = a ∧ j = b then (1 : ℝ) else 0) = A a b :=
      sum_mul_ite_pair (fun i j ↦ A i j) a b
    have h2 : (∑ i : Fin n, ∑ j : Fin n,
        A i j * if j = a ∧ i = b then (1 : ℝ) else 0) = A b a := by
      simpa only [and_comm] using sum_mul_ite_pair (fun i j ↦ A i j) b a
    change A a b = (1 / 2 : ℝ) * _ - (1 / 2 : ℝ) * _
    rw [h1, h2, hη_skew a b]; ring
  calc
    L η = (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, A i j * L (e i j) := by
          conv_lhs => rw [hdecomp]; simp only [map_smul, map_sum, smul_eq_mul]
    _ = ∑ i : Fin n, ∑ j : Fin n, μ i j * A i j := by
          simp only [Finset.mul_sum, μ, Matrix.of_apply]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = -(μ * A).trace := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [hη_skew i j]; ring

private lemma discreteInertiaOp_eq_conj_orth {n : ℕ} (lam : Fin n → ℝ)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U * Uᵀ = 1) :
    discreteInertiaOp lam U =
      U * (Matrix.diagonal lam * U - Uᵀ * Matrix.diagonal lam) * Uᵀ := by
  rw [discreteInertiaOp_apply,
    show U * Matrix.diagonal lam - Matrix.diagonal lam * Uᵀ =
      U * Matrix.diagonal lam * (U * Uᵀ) - (U * Uᵀ) * Matrix.diagonal lam * Uᵀ by
      rw [hU, Matrix.mul_one, Matrix.one_mul]]
  noncomm_ring

end SkewSubspace

section PrivateFrobeniusCalculus

open scoped Matrix.Norms.Frobenius

private def traceCLM (n : ℕ) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.trace, map_add' := Matrix.trace_add,
      map_smul' := fun c A ↦ Matrix.trace_smul c A }

private def transposeCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.transpose, map_add' := Matrix.transpose_add,
      map_smul' := fun c A ↦ Matrix.transpose_smul c A }

private def mulLeftCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ A * X, map_add' := Matrix.mul_add A,
      map_smul' := fun c X ↦ Matrix.mul_smul A c X }

private def mulRightCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ X * A, map_add' := fun X Y ↦ Matrix.add_mul X Y A,
      map_smul' := fun c X ↦ Matrix.smul_mul c X A }

private def skewPartCLM (n : ℕ) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] soSubspace n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ ⟨(1 / 2 : ℝ) • (A - Aᵀ), by
        rw [mem_soSubspace_iff, isSkewMatrix_iff, Matrix.transpose_smul, Matrix.transpose_sub,
          Matrix.transpose_transpose, ← neg_sub, smul_neg]⟩
      map_add' := fun A B ↦ by ext i j; simp [smul_eq_mul]; ring
      map_smul' := fun c A ↦ by ext i j; simp [smul_eq_mul]; ring }

private def discreteInertiaCLM {n : ℕ} (lam : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] soSubspace n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun U ↦ ⟨discreteInertiaOp lam U,
        mem_soSubspace_iff.mpr (isSkewMatrix_discreteInertiaOp lam U)⟩
      map_add' := fun U V ↦ by
        ext i j; simp only [Submodule.coe_add, discreteInertiaOp_apply, Matrix.add_mul,
          Matrix.mul_add, Matrix.transpose_add, Matrix.add_apply, Matrix.sub_apply]; ring
      map_smul' := fun c U ↦ by
        ext i j; simp only [Submodule.coe_smul_of_tower, discreteInertiaOp_apply, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.transpose_smul, Matrix.smul_apply, Matrix.sub_apply,
          smul_eq_mul, RingHom.id_apply]; ring }

private def coordCLM {n N : ℕ} (k : Fin N) :
    (Fin N → soSubspace n) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  (soSubspace n).subtypeL.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ soSubspace n) k)

private lemma hasDerivAt_exp_smul_zero {n : ℕ} (Ω : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • Ω)) Ω 0 := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) Ω (0 : ℝ)
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h
  exact h

private lemma hasDerivAt_exp_smul_transpose_zero {n : ℕ} (Ω : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ ↦ (NormedSpace.exp (t • Ω))ᵀ) Ωᵀ 0 :=
  (transposeCLM n).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_exp_smul_zero Ω)

private lemma hasStrictFDerivAt_exp_zero {n : ℕ} :
    HasStrictFDerivAt (NormedSpace.exp : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
      (ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℝ)) 0 := by
  have h := TauCeti.hasStrictFDerivAt_exp (𝕂 := ℝ) (0 : Matrix (Fin n) (Fin n) ℝ)
  rw [TauCeti.expFDeriv_zero] at h
  exact h

private lemma hasStrictFDerivAt_exp_coord {n N : ℕ} (k : Fin N) :
    HasStrictFDerivAt
      (fun Ω : Fin N → soSubspace n ↦ NormedSpace.exp (Ω k : Matrix (Fin n) (Fin n) ℝ))
      (coordCLM k) 0 :=
  (hasStrictFDerivAt_exp_zero.comp (0 : Fin N → soSubspace n)
    (coordCLM k).hasStrictFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)

private lemma eq_one_of_orth_of_symm_of_norm_lt_two {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (horth : Xᵀ * X = 1) (hsymm : Xᵀ = X) (hnorm : ‖X - 1‖ < 2) : X = 1 := by
  have hsq : (X - 1) * (X - 1) = -((2 : ℝ) • (X - 1)) := by
    have hXX : X * X = 1 := by rwa [hsymm] at horth
    calc
      (X - 1) * (X - 1) = X * X - X - X + 1 := by noncomm_ring
      _ = 1 - X - X + 1 := by rw [hXX]
      _ = -((2 : ℝ) • (X - 1)) := by rw [two_smul]; abel
  have hle : 2 * ‖X - 1‖ ≤ ‖X - 1‖ * ‖X - 1‖ := by
    calc
      2 * ‖X - 1‖ = ‖-((2 : ℝ) • (X - 1))‖ := by
        rw [norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ = ‖(X - 1) * (X - 1)‖ := by rw [← hsq]
      _ ≤ ‖X - 1‖ * ‖X - 1‖ := Matrix.frobenius_norm_mul (X - 1) (X - 1)
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (X - 1)]))

private lemma frobenius_toModule_eq {n : ℕ} :
    (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (m := Fin n) (n := Fin n) (E := ℝ)).toModule =
      Matrix.module := by
  apply Module.ext; funext r A; apply ext_inner_right ℝ; intro B
  exact (@inner_smul_left ℝ (Matrix (Fin n) (Fin n) ℝ) _ _
    Matrix.frobeniusInnerProductSpace A B r).trans
    (Matrix.frobenius_inner_smul_left (𝕜 := ℝ) r A B).symm

private lemma hasDerivAt_comp_frobenius_gradient {n : ℕ}
    {f : Matrix (Fin n) (Fin n) ℝ → ℝ} {g : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {g' x : Matrix (Fin n) (Fin n) ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : HasDerivAt g g' 0) (hg0 : g 0 = x) :
    HasDerivAt (fun t ↦ f (g t)) ⟪gradient f x, g'⟫_ℝ 0 := by
  have hcomp : HasDerivAt (f ∘ g) (fderiv ℝ f x g') 0 :=
    hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hg hg0.symm
  refine hcomp.congr_deriv ?_
  have h := congrArg (fun L ↦ L g') (toDual_gradient (𝕜 := ℝ) (f := f) (x := x))
  simp only [InnerProductSpace.toDual_apply_apply] at h
  rw [h]
  have hmod := frobenius_toModule_eq (n := n)
  generalize
    (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (m := Fin n) (n := Fin n) (E := ℝ)).toModule = M
    at hmod ⊢
  cases hmod
  rfl

end PrivateFrobeniusCalculus

/-! ### 1. Linear Functional Extrema on `SO(n)` (L487–L503) -/

section LinearFunctionalSO

/-- **Linear functional extremum on `SO(n)` (L487–L503)**: If `U ∈ SO(n)` is a local extremum of
`V ↦ trace (A * V)` on `SO(n)`, then `A * U` is symmetric (`A * U = Uᵀ * Aᵀ`). -/
theorem trace_mul_symm_of_isLocalMinOn_SO {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hextr : IsLocalExtrOn (fun V ↦ (A * V).trace)
      (Matrix.specialOrthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) U) :
    A * U = Uᵀ * Aᵀ := by
  open scoped Matrix.Norms.Frobenius in
  have hsymm : A * U = (A * U)ᵀ := by
    refine eq_transpose_of_forall_skew_trace_eq_zero fun Ω hΩ ↦ ?_
    let γ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ U * NormedSpace.exp (t • Ω)
    have hγ0 : γ 0 = U := by simp [γ]
    have hγ_mem : ∀ t : ℝ, γ t ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := fun t ↦
      mul_mem hU (exp_mem_SO_of_skew (isSkewMatrix_smul t hΩ))
    have hγ_deriv : HasDerivAt γ (U * Ω) 0 :=
      (mulLeftCLM U).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_exp_smul_zero Ω)
    have hf_deriv : HasDerivAt (fun t : ℝ ↦ (A * γ t).trace) ((A * U * Ω).trace) 0 :=
      (((traceCLM n).comp (mulLeftCLM A)).hasFDerivAt.comp_hasDerivAt 0 hγ_deriv).congr_deriv
        (by change (A * (U * Ω)).trace = (A * U * Ω).trace; rw [Matrix.mul_assoc])
    have htend : Tendsto γ (𝓝 0)
        (𝓝[(Matrix.specialOrthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ))] (γ 0)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hγ_deriv.continuousAt.tendsto, Eventually.of_forall hγ_mem⟩
    have hextr0 : IsLocalExtr (fun t : ℝ ↦ (A * γ t).trace) 0 :=
      (hγ0 ▸ hextr).comp_of_tendsto htend
    exact hextr0.hasDerivAt_eq_zero hf_deriv
  simpa [Matrix.transpose_mul] using hsymm

/-- **Symmetric Lagrange multiplier form on `SO(n)` (L493–L503)**: At a local extremum `U ∈ SO(n)`
of `V ↦ trace (A * V)` on `SO(n)`, there exists a symmetric multiplier `S = Sᵀ` (explicitly
`S = -A * U`) satisfying `A + S * Uᵀ = 0`. -/
theorem exists_symm_lagrange_multiplier_SO {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hextr : IsLocalExtrOn (fun V ↦ (A * V).trace)
      (Matrix.specialOrthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) U) :
    ∃ S : Matrix (Fin n) (Fin n) ℝ, Sᵀ = S ∧ A + S * Uᵀ = 0 := by
  have hsymm := trace_mul_symm_of_isLocalMinOn_SO A hU hextr
  refine ⟨-(A * U), by rw [Matrix.transpose_neg, Matrix.transpose_mul, ← hsymm], ?_⟩
  rw [Matrix.neg_mul, Matrix.mul_assoc, mul_transpose_eq_one_of_mem_SO hU, Matrix.mul_one,
    add_neg_cancel]

end LinearFunctionalSO

/-! ### 2. Moser–Veselov Functional Identity (L477–L485, eq. `mvl` L725) -/

section MoserVeselovFunctional

/-- Discrete Moser–Veselov action functional
`Ŝ(Q) = ∑_{k=0}^{N-1} trace (Q_k * Λ * Q_{k+1}ᵀ)` (eq. `\label{mvl}`, L725). -/
def moserVeselovAction {n : ℕ} (lam : Fin n → ℝ) (N : ℕ)
    (Q : ℕ → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ k : Fin N, (Q k.1 * Matrix.diagonal lam * (Q (k.1 + 1))ᵀ).trace

/-- Definitional unfolding of `moserVeselovAction`. -/
lemma moserVeselovAction_def {n : ℕ} (lam : Fin n → ℝ) (N : ℕ) :
    moserVeselovAction lam N =
      fun Q ↦ ∑ k : Fin N, (Q k.1 * Matrix.diagonal lam * (Q (k.1 + 1))ᵀ).trace := by rfl

/-- Pointwise evaluation of `moserVeselovAction`. -/
@[simp]
lemma moserVeselovAction_apply {n : ℕ} (lam : Fin n → ℝ) (N : ℕ)
    (Q : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    moserVeselovAction lam N Q =
      ∑ k : Fin N, (Q k.1 * Matrix.diagonal lam * (Q (k.1 + 1))ᵀ).trace := by rfl

/-- Right-multiplicative rollout `Q_{k+1} = Q_k U_k` preserves membership in `SO(n)`. -/
theorem matrixRollout_mem_SO {n N : ℕ} {Q₀ : Matrix (Fin n) (Fin n) ℝ}
    (hQ₀ : Q₀ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {U : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hU : ∀ k : Fin N, U k ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    ∀ k : ℕ, matrixRollout Q₀ U k ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  intro k
  induction k with
  | zero => simpa [matrixRollout_zero] using hQ₀
  | succ k ih =>
    by_cases hk : k < N
    · rw [matrixRollout_succ_of_lt Q₀ U hk]; exact mul_mem ih (hU ⟨k, hk⟩)
    · have hstep : matrixRollout Q₀ U (k + 1) = matrixRollout Q₀ U k * 1 := by
        rw [matrixRollout_def]; simp [PaperLib.Dynamics.stateRollout_succ, hk]
      simpa [hstep] using ih

/-- **Moser–Veselov functional identity (L477–L485)**: Along `Q_{k+1} = Q_k U_k` with
`Q₀, U_k ∈ SO(n)`, the discrete rigid body cost equals both `∑_k trace(U_kᵀ Λ)` and the
Moser–Veselov functional `∑_k trace(Q_k Λ Q_{k+1}ᵀ)`. -/
theorem discreteRigidBodyCost_eq_moserVeselov {n N : ℕ} (lam : Fin n → ℝ)
    {Q₀ : Matrix (Fin n) (Fin n) ℝ} (hQ₀ : Q₀ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {U : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hU : ∀ k : Fin N, U k ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    discreteRigidBodyCost lam U = ∑ k : Fin N, ((U k)ᵀ * Matrix.diagonal lam).trace ∧
    discreteRigidBodyCost lam U = moserVeselovAction lam N (matrixRollout Q₀ U) := by
  have h1 : discreteRigidBodyCost lam U = ∑ k : Fin N, ((U k)ᵀ * Matrix.diagonal lam).trace := by
    rw [discreteRigidBodyCost_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.diagonal_transpose]
  refine ⟨h1, ?_⟩
  rw [h1, moserVeselovAction_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let Qk := matrixRollout Q₀ U k.1
  rw [matrixRollout_succ_of_lt Q₀ U k.2, Matrix.transpose_mul, Matrix.trace_mul_comm,
    ← Matrix.one_mul (Matrix.diagonal lam * (U k)ᵀ),
    ← transpose_mul_eq_one_of_mem_SO (matrixRollout_mem_SO hQ₀ hU k.1),
    Matrix.mul_assoc Qkᵀ, Matrix.trace_mul_comm Qkᵀ]
  simp only [Qk, Matrix.mul_assoc]

end MoserVeselovFunctional

/-! ### 3. Theorem 1: Discrete Symmetric Rigid Body Optimal Control (L444–L536) -/

section DiscreteRigidBodyTheorem1

section RolloutDerivHelpers

open scoped Matrix.Norms.Frobenius

private lemma hasStrictFDerivAt_pertRollout {n N : ℕ}
    {Q₀ : Matrix (Fin n) (Fin n) ℝ} (hQ₀ : Q₀ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {U : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hU : ∀ k : Fin N, U k ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    ∀ m ≤ N,
      HasStrictFDerivAt
        (fun Ω : Fin N → soSubspace n ↦
          matrixRollout Q₀ (fun k ↦ U k * NormedSpace.exp (Ω k : Matrix (Fin n) (Fin n) ℝ)) m)
        (∑ k : Fin N,
          if k.1 < m then
            ((mulRightCLM ((matrixRollout Q₀ U (k.1 + 1))ᵀ * matrixRollout Q₀ U m)).comp
              (mulLeftCLM (matrixRollout Q₀ U (k.1 + 1)))).comp (coordCLM k)
          else 0)
        0 := by
  intro m hm
  let Q := matrixRollout Q₀ U
  let pertV : (Fin N → soSubspace n) → Fin N → Matrix (Fin n) (Fin n) ℝ :=
    fun Ω k ↦ U k * NormedSpace.exp (Ω k : Matrix (Fin n) (Fin n) ℝ)
  have hpert0 : pertV 0 = U := by funext k; simp [pertV]
  induction m with
  | zero =>
    have hconst : (fun Ω : Fin N → soSubspace n ↦ matrixRollout Q₀ (pertV Ω) 0) = fun _ ↦ Q₀ :=
      funext fun Ω ↦ matrixRollout_zero Q₀ (pertV Ω)
    rw [hconst]; simpa using hasStrictFDerivAt_const Q₀ (0 : Fin N → soSubspace n)
  | succ m ih =>
    have hm_lt : m < N := Nat.lt_of_succ_le hm
    let mf : Fin N := ⟨m, hm_lt⟩
    have hstep_eq : (fun Ω : Fin N → soSubspace n ↦ matrixRollout Q₀ (pertV Ω) (m + 1)) =
        fun Ω ↦ matrixRollout Q₀ (pertV Ω) m * pertV Ω mf :=
      funext fun Ω ↦ matrixRollout_succ_of_lt Q₀ (pertV Ω) hm_lt
    rw [hstep_eq]
    have hpert_m := (mulLeftCLM (U mf)).hasStrictFDerivAt.comp (0 : Fin N → soSubspace n)
      (hasStrictFDerivAt_exp_coord (n := n) (N := N) mf)
    refine ((ih (Nat.le_of_lt hm_lt)).fun_mul' hpert_m).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro δ
    have hQm1 : Q (m + 1) = Q m * U mf := matrixRollout_succ_of_lt Q₀ U hm_lt
    have hQm1_SO := matrixRollout_mem_SO hQ₀ hU (m + 1)
    let term : ℕ → Fin N → Matrix (Fin n) (Fin n) ℝ := fun r k ↦
      if k.1 < r then Q (k.1 + 1) * (δ k : Matrix (Fin n) (Fin n) ℝ) * ((Q (k.1 + 1))ᵀ * Q r)
      else 0
    let dPrev : (Fin N → soSubspace n) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
      ∑ k : Fin N, if k.1 < m then
        ((mulRightCLM ((Q (k.1 + 1))ᵀ * Q m)).comp (mulLeftCLM (Q (k.1 + 1)))).comp (coordCLM k)
      else 0
    let dCurr : (Fin N → soSubspace n) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
      ∑ k : Fin N, if k.1 < m + 1 then
        ((mulRightCLM ((Q (k.1 + 1))ᵀ * Q (m + 1))).comp
          (mulLeftCLM (Q (k.1 + 1)))).comp (coordCLM k)
      else 0
    have hLHS :
        matrixRollout Q₀ (pertV 0) m * (((mulLeftCLM (U mf)).comp (coordCLM mf)) δ) +
          (dPrev δ) * pertV 0 mf =
        Q m * (U mf * (δ mf : Matrix (Fin n) (Fin n) ℝ)) + (∑ k : Fin N, term m k) * U mf := by
      rw [hpert0]; congr 1
      rw [FunLike.coe_sum, Finset.sum_apply]; congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp only [term]; split_ifs <;> rfl
    have hRHS : dCurr δ = ∑ k : Fin N, term (m + 1) k := by
      rw [FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp only [term]; split_ifs <;> rfl
    change matrixRollout Q₀ (pertV 0) m * (((mulLeftCLM (U mf)).comp (coordCLM mf)) δ) +
      (dPrev δ) * pertV 0 mf = dCurr δ
    have hdiag : Q m * (U mf * (δ mf : Matrix (Fin n) (Fin n) ℝ)) = term (m + 1) mf := by
      simp only [term, mf, Nat.lt_succ_self, ↓reduceIte]
      rw [transpose_mul_eq_one_of_mem_SO hQm1_SO, Matrix.mul_one, hQm1, Matrix.mul_assoc]
    rw [hLHS, hRHS, Finset.sum_mul, hdiag,
      ← Finset.add_sum_erase Finset.univ (fun k ↦ term m k * U mf) (Finset.mem_univ mf),
      ← Finset.add_sum_erase Finset.univ (term (m + 1)) (Finset.mem_univ mf)]
    simp only [term, mf, lt_irrefl, ↓reduceIte, Matrix.zero_mul, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkne : k.1 ≠ m := fun heq ↦ (Finset.mem_erase.mp hk).1 (Fin.ext heq)
    have hlt_iff : k.1 < m ↔ k.1 < m + 1 := by omega
    by_cases hkm : k.1 < m
    · simp only [hkm, hlt_iff.mp hkm, ↓reduceIte, hQm1, mf, Matrix.mul_assoc]
    · simp only [hkm, mt hlt_iff.mpr hkm, ↓reduceIte, Matrix.zero_mul]

private lemma hasDerivAt_singleUpdate_rollout {n N : ℕ}
    {Q₀ : Matrix (Fin n) (Fin n) ℝ} (hQ₀ : Q₀ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {U : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hU : ∀ k : Fin N, U k ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (k : Fin N) {ξ : Matrix (Fin n) (Fin n) ℝ} (hξ : IsSkewMatrix ξ) :
    HasDerivAt
      (fun t : ℝ ↦ matrixRollout Q₀ (Function.update U k (U k * NormedSpace.exp (t • ξ))) N)
      (matrixRollout Q₀ U (k.1 + 1) * ξ *
        ((matrixRollout Q₀ U (k.1 + 1))ᵀ * matrixRollout Q₀ U N)) 0 := by
  let ξs : soSubspace n := ⟨ξ, mem_soSubspace_iff.mpr hξ⟩
  let dir : Fin N → soSubspace n := Pi.single k ξs
  let path : ℝ → Fin N → soSubspace n := fun t ↦ t • dir
  have hpath0 : (0 : Fin N → soSubspace n) = path 0 := by simp [path]
  have hpath_deriv : HasDerivAt path dir 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).smul_const dir; rw [one_smul] at h; exact h
  have hfun_eq :
      (fun t : ℝ ↦ matrixRollout Q₀ (Function.update U k (U k * NormedSpace.exp (t • ξ))) N) =
      fun t : ℝ ↦
        matrixRollout Q₀
          (fun j ↦ U j * NormedSpace.exp ((path t j : Matrix (Fin n) (Fin n) ℝ))) N := by
    funext t; congr 1; funext j
    by_cases hjk : j = k
    · subst hjk; simp [path, dir, ξs]
    · simp [path, dir, hjk]
  rw [hfun_eq]
  have hcomp := (hasStrictFDerivAt_pertRollout hQ₀ hU N le_rfl).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hpath_deriv hpath0
  let dRoll : (Fin N → soSubspace n) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    ∑ j : Fin N, if j.1 < N then
      ((mulRightCLM ((matrixRollout Q₀ U (j.1 + 1))ᵀ * matrixRollout Q₀ U N)).comp
        (mulLeftCLM (matrixRollout Q₀ U (j.1 + 1)))).comp (coordCLM j)
    else 0
  refine hcomp.congr_deriv ?_
  change dRoll dir = _
  rw [FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single k]
  · simp [k.2, mulRightCLM, mulLeftCLM, coordCLM, dir, ξs]
  · intro j _ hjk; split_ifs <;> simp [mulRightCLM, mulLeftCLM, coordCLM, dir, hjk]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

end RolloutDerivHelpers

/-- **Theorem 1 (`discrbopteqns`, `Ukdef`, L444–L536)** — Discrete Symmetric Rigid Body Optimal
Control: Any feasible local minimizer `U` of `discreteRigidBodyCost P.lam` on `SO(n)^N` with
fixed endpoints `Q₀, Q_N` admits costates `Pmat : ℕ → gl(n)` satisfying the symmetric discrete
rigid body equations `Q_{k+1} = Q_k U_k`, `P_{k+1} = P_k U_k`, and
`J_D(U_k) = Q_kᵀ P_k - P_kᵀ Q_k` for all `k < P.horizon`. -/
theorem discrete_rigid_body_extremal {n : ℕ} (P : DiscreteRigidBodyProblem n)
    {U : Fin P.horizon → Matrix (Fin n) (Fin n) ℝ}
    (hU_SO : ∀ k : Fin P.horizon, U k ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hU_end : matrixRollout P.Q₀ U P.horizon = P.QN)
    (hmin : IsLocalMinOn (discreteRigidBodyCost P.lam)
      {V | (∀ k : Fin P.horizon, V k ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) ∧
        matrixRollout P.Q₀ V P.horizon = P.QN} U) :
    ∃ Pmat : ℕ → Matrix (Fin n) (Fin n) ℝ,
      IsSymDiscreteRigidBodySol P.lam P.horizon (matrixRollout P.Q₀ U) Pmat
        (fun t ↦ if h : t < P.horizon then U ⟨t, h⟩ else 1) := by
  open scoped Matrix.Norms.Frobenius in
  have : CompleteSpace (soSubspace n) :=
    (soSubspace n).isComplete_of_finiteDimensional.completeSpace_coe
  let N := P.horizon
  let Q : ℕ → Matrix (Fin n) (Fin n) ℝ := matrixRollout P.Q₀ U
  let pertV : (Fin N → soSubspace n) → Fin N → Matrix (Fin n) (Fin n) ℝ :=
    fun Ω k ↦ U k * NormedSpace.exp (Ω k : Matrix (Fin n) (Fin n) ℝ)
  let W : (Fin N → soSubspace n) → Matrix (Fin n) (Fin n) ℝ :=
    fun Ω ↦ P.QNᵀ * matrixRollout P.Q₀ (pertV Ω) N
  let G : (Fin N → soSubspace n) → soSubspace n := fun Ω ↦ skewPartCLM n (W Ω)
  let φ : (Fin N → soSubspace n) → ℝ := fun Ω ↦ discreteRigidBodyCost P.lam (pertV Ω)
  have hpert0 : pertV 0 = U := by funext k; simp [pertV]
  have hpert_SO : ∀ Ω k, pertV Ω k ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := fun Ω k ↦
    mul_mem (hU_SO k) (exp_mem_SO_of_skew (mem_soSubspace_iff.mp (Ω k).2))
  have hW_SO : ∀ Ω, W Ω ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := fun Ω ↦
    mul_mem (transpose_mem_SO P.QN_mem) (matrixRollout_mem_SO P.Q₀_mem (hpert_SO Ω) N)
  have hW0 : W 0 = 1 := by
    dsimp only [W, N]; rw [hpert0, hU_end, transpose_mul_eq_one_of_mem_SO P.QN_mem]
  have hG0 : G 0 = 0 := by ext i j; simp [G, hW0, skewPartCLM]
  -- Strict Fréchet derivatives of `G` and `φ` at `0`.
  let dRoll := ∑ k : Fin N,
    if k.1 < N then
      ((mulRightCLM ((Q (k.1 + 1))ᵀ * Q N)).comp (mulLeftCLM (Q (k.1 + 1)))).comp (coordCLM k)
    else 0
  have hW_deriv : HasStrictFDerivAt W ((mulLeftCLM P.QNᵀ).comp dRoll) 0 :=
    (mulLeftCLM P.QNᵀ).hasStrictFDerivAt.comp 0
      (hasStrictFDerivAt_pertRollout P.Q₀_mem hU_SO N le_rfl)
  let dG : (Fin N → soSubspace n) →L[ℝ] soSubspace n :=
    (skewPartCLM n).comp ((mulLeftCLM P.QNᵀ).comp dRoll)
  have hG_deriv : HasStrictFDerivAt G dG 0 := (skewPartCLM n).hasStrictFDerivAt.comp 0 hW_deriv
  have hdG_apply : ∀ δ : Fin N → soSubspace n,
      (dG δ : Matrix (Fin n) (Fin n) ℝ) =
        ∑ k : Fin N,
          (P.QNᵀ * Q (k.1 + 1)) * (δ k : Matrix (Fin n) (Fin n) ℝ) * (P.QNᵀ * Q (k.1 + 1))ᵀ := by
    intro δ
    have hQN_eq : Q N = P.QN := hU_end
    have hdW : ((mulLeftCLM P.QNᵀ).comp dRoll) δ =
        ∑ k : Fin N,
          (P.QNᵀ * Q (k.1 + 1)) * (δ k : Matrix (Fin n) (Fin n) ℝ) * (P.QNᵀ * Q (k.1 + 1))ᵀ := by
      change P.QNᵀ * (dRoll δ) = _
      rw [FunLike.coe_sum, Finset.sum_apply, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [k.2, ↓reduceIte, ContinuousLinearMap.comp_apply, mulLeftCLM, mulRightCLM,
        coordCLM, ContinuousLinearMap.proj_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, hQN_eq,
        Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have hdW_skew : IsSkewMatrix (((mulLeftCLM P.QNᵀ).comp dRoll) δ) := by
      rw [hdW, isSkewMatrix_iff, Matrix.transpose_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦
        (isSkewMatrix_iff _).mp
          (isSkewMatrix_conj (P.QNᵀ * Q (k.1 + 1)) (mem_soSubspace_iff.mp (δ k).2))
    change (1 / 2 : ℝ) • (((mulLeftCLM P.QNᵀ).comp dRoll) δ -
      (((mulLeftCLM P.QNᵀ).comp dRoll) δ)ᵀ) = _
    rw [(isSkewMatrix_iff _).mp hdW_skew, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
    norm_num [hdW]
  let dφ : (Fin N → soSubspace n) →L[ℝ] ℝ :=
    ∑ k : Fin N, ((traceCLM n).comp (mulLeftCLM (Matrix.diagonal P.lam * U k))).comp (coordCLM k)
  have hφ_deriv : HasStrictFDerivAt φ dφ 0 := by
    have hterm : ∀ k : Fin N,
        HasStrictFDerivAt
          (fun Ω : Fin N → soSubspace n ↦
            (Matrix.diagonal P.lam *
              (U k * NormedSpace.exp (Ω k : Matrix (Fin n) (Fin n) ℝ))).trace)
          (((traceCLM n).comp
            (mulLeftCLM (Matrix.diagonal P.lam * U k))).comp (coordCLM k)) 0 := by
      intro k
      have hc := ((traceCLM n).comp
        (mulLeftCLM (Matrix.diagonal P.lam * U k))).hasStrictFDerivAt.comp
        (0 : Fin N → soSubspace n) (hasStrictFDerivAt_exp_coord (n := n) (N := N) k)
      refine hc.congr_of_eventuallyEq (Eventually.of_forall fun Ω ↦ ?_)
      change (Matrix.diagonal P.lam * U k *
        NormedSpace.exp (Ω k : Matrix (Fin n) (Fin n) ℝ)).trace =
        (Matrix.diagonal P.lam *
          (U k * NormedSpace.exp (Ω k : Matrix (Fin n) (Fin n) ℝ))).trace
      rw [Matrix.mul_assoc]
    exact (HasStrictFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ hterm k).congr_of_eventuallyEq
      (Eventually.of_forall fun Ω ↦ (discreteRigidBodyCost_apply _ _).symm)
  -- Local equivalence `G Ω = 0 ↔ W Ω = 1` near `0`, giving `IsLocalExtrOn φ {Ω | G Ω = G 0} 0`.
  have hpert_cont : Continuous pertV :=
    continuous_pi fun k ↦
      continuous_const.mul
        (NormedSpace.exp_continuous.comp (continuous_subtype_val.comp (continuous_apply k)))
  have hball_nhds : ∀ᶠ Ω in 𝓝 (0 : Fin N → soSubspace n), ‖W Ω - 1‖ < 2 :=
    ((hW_deriv.continuousAt.sub continuousAt_const).norm).eventually (gt_mem_nhds (by simp [hW0]))
  have htend_feas : Tendsto pertV (𝓝[{Ω | G Ω = G 0}] 0)
      (𝓝[{V | (∀ k : Fin P.horizon, V k ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) ∧
        matrixRollout P.Q₀ V P.horizon = P.QN}] (pertV 0)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨hpert_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [nhdsWithin_le_nhds hball_nhds, self_mem_nhdsWithin] with Ω hlt hGeq
    refine ⟨hpert_SO Ω, ?_⟩
    have hsymm : (W Ω)ᵀ = W Ω := by
      have h0 : (1 / 2 : ℝ) • (W Ω - (W Ω)ᵀ) = 0 := congrArg Subtype.val (hG0 ▸ hGeq)
      exact (sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left (by norm_num))).symm
    have hW1 := eq_one_of_orth_of_symm_of_norm_lt_two
      (transpose_mul_eq_one_of_mem_SO (hW_SO Ω)) hsymm hlt
    calc
      matrixRollout P.Q₀ (pertV Ω) N = (P.QN * P.QNᵀ) * matrixRollout P.Q₀ (pertV Ω) N := by
        rw [mul_transpose_eq_one_of_mem_SO P.QN_mem, Matrix.one_mul]
      _ = P.QN * W Ω := by simp [W, Matrix.mul_assoc]
      _ = P.QN := by rw [hW1, Matrix.mul_one]
  have hmin0 : IsLocalMinOn φ {Ω | G Ω = G 0} 0 := (hpert0 ▸ hmin).comp_of_tendsto htend_feas
  -- Lagrange multipliers + surjectivity of `dG` + explicit dual trace representation on `so(n)`.
  obtain ⟨Λ_dual, Λ₀, hne, hlag⟩ :=
    IsLocalExtrOn.exists_linear_map_of_hasStrictFDerivAt (Or.inl hmin0) hG_deriv hφ_deriv
  have hlag' : ∀ x : Fin N → soSubspace n, Λ_dual (dG x) + Λ₀ • dφ x = 0 := hlag
  have hdG_surj : Function.Surjective dG := by
    intro ξ
    let kLast : Fin N := ⟨N - 1, Nat.sub_lt P.horizon_pos Nat.one_pos⟩
    refine ⟨Pi.single kLast ξ, Subtype.ext ?_⟩
    rw [hdG_apply, Finset.sum_eq_single kLast]
    · have hR : P.QNᵀ * Q (kLast.1 + 1) = 1 := by
        rw [Nat.sub_add_cancel P.horizon_pos]
        simpa [Q, hU_end] using transpose_mul_eq_one_of_mem_SO P.QN_mem
      simp [hR]
    · intro j _ hjk; simp [hjk]
    · intro hk; exact (hk (Finset.mem_univ kLast)).elim
  have hΛ₀_ne : Λ₀ ≠ 0 := by
    intro h0; apply hne
    refine Prod.ext (LinearMap.ext fun ξ ↦ ?_) h0
    obtain ⟨δ, rfl⟩ := hdG_surj ξ; simpa [h0] using hlag' δ
  obtain ⟨μ, hμ_skew, hΛ_dual_eq⟩ := exists_skew_trace_rep_of_dual Λ_dual
  let MN : Matrix (Fin n) (Fin n) ℝ := Λ₀⁻¹ • μ
  have hMN_skew : IsSkewMatrix MN := isSkewMatrix_smul Λ₀⁻¹ hμ_skew
  let C : Matrix (Fin n) (Fin n) ℝ := P.QN * MN * P.QNᵀ
  have hC_skew : IsSkewMatrix C := isSkewMatrix_conj P.QN hMN_skew
  -- Costates `Pmat k = C * Q k` satisfy `IsSymDiscreteRigidBodySol`.
  refine ⟨fun k ↦ C * Q k, ?_⟩
  rw [isSymDiscreteRigidBodySol_iff]
  intro k hk
  let kf : Fin N := ⟨k, hk⟩
  have hQsucc : Q (k + 1) = Q k * U kf := matrixRollout_succ_of_lt P.Q₀ U hk
  refine ⟨matrixRollout_mem_SO P.Q₀_mem hU_SO k, by simp only [hk, ↓reduceDIte]; exact hU_SO kf,
    by simp only [hk, ↓reduceDIte]; exact hQsucc,
    by simp only [hk, ↓reduceDIte, hQsucc]; exact (Matrix.mul_assoc C (Q k) (U kf)).symm, ?_⟩
  simp only [hk, ↓reduceDIte]
  let Rk : Matrix (Fin n) (Fin n) ℝ := P.QNᵀ * Q (k + 1)
  have htrace_zero : ∀ ξ : Matrix (Fin n) (Fin n) ℝ, IsSkewMatrix ξ →
      ((Matrix.diagonal P.lam * U kf - Rkᵀ * MN * Rk) * ξ).trace = 0 := by
    intro ξ hξ
    let ξs : soSubspace n := ⟨ξ, mem_soSubspace_iff.mpr hξ⟩
    have hlag_k := hlag' (Pi.single kf ξs)
    have hdG_k : (dG (Pi.single kf ξs) : Matrix (Fin n) (Fin n) ℝ) = Rk * ξ * Rkᵀ := by
      rw [hdG_apply, Finset.sum_eq_single kf]
      · simp [Rk, ξs, kf]
      · intro j _ hjk; simp [hjk]
      · intro hmem; exact (hmem (Finset.mem_univ kf)).elim
    have hdφ_k : dφ (Pi.single kf ξs) = (Matrix.diagonal P.lam * U kf * ξ).trace := by
      rw [FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single kf]
      · simp [traceCLM, mulLeftCLM, coordCLM, ξs]
      · intro j _ hjk; simp [traceCLM, mulLeftCLM, coordCLM, hjk]
      · intro hmem; exact (hmem (Finset.mem_univ kf)).elim
    rw [hΛ_dual_eq, hdG_k, hdφ_k, smul_eq_mul] at hlag_k
    have hdiv : -(MN * (Rk * ξ * Rkᵀ)).trace + (Matrix.diagonal P.lam * U kf * ξ).trace = 0 := by
      have hscale := congrArg (fun x : ℝ ↦ Λ₀⁻¹ * x) hlag_k
      simp only [mul_zero, mul_add, mul_neg] at hscale
      rw [← mul_assoc Λ₀⁻¹ Λ₀, inv_mul_cancel₀ hΛ₀_ne, one_mul] at hscale
      have htr : Λ₀⁻¹ * (μ * (Rk * ξ * Rkᵀ)).trace = (MN * (Rk * ξ * Rkᵀ)).trace := by
        simp [MN, Matrix.trace_smul]
      rwa [htr] at hscale
    have hcyc : (MN * (Rk * ξ * Rkᵀ)).trace = (Rkᵀ * MN * Rk * ξ).trace := by
      rw [show MN * (Rk * ξ * Rkᵀ) = (MN * Rk * ξ) * Rkᵀ by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    rw [Matrix.sub_mul, Matrix.trace_sub, ← hcyc]; linarith
  have hBsymm := eq_transpose_of_forall_skew_trace_eq_zero htrace_zero
  have hMN_conj_skew : (Rkᵀ * MN * Rk)ᵀ = -(Rkᵀ * MN * Rk) := by
    simpa [Matrix.transpose_transpose] using
      (isSkewMatrix_iff _).mp (isSkewMatrix_conj Rkᵀ hMN_skew)
  rw [Matrix.transpose_sub, Matrix.transpose_mul (Matrix.diagonal P.lam), Matrix.diagonal_transpose,
    hMN_conj_skew, sub_neg_eq_add] at hBsymm
  have hdiff : Matrix.diagonal P.lam * U kf - (U kf)ᵀ * Matrix.diagonal P.lam =
      Rkᵀ * MN * Rk + Rkᵀ * MN * Rk := by
    have h := congrArg (fun X ↦ X - (U kf)ᵀ * Matrix.diagonal P.lam + Rkᵀ * MN * Rk) hBsymm
    abel_nf at h ⊢; exact h
  have hUk_orth : U kf * (U kf)ᵀ = 1 := mul_transpose_eq_one_of_mem_SO (hU_SO kf)
  have hRk_mul : Rk * (U kf)ᵀ = P.QNᵀ * Q k := by
    rw [show Rk * (U kf)ᵀ = P.QNᵀ * Q k * (U kf * (U kf)ᵀ) by
      simp only [Rk, hQsucc, Matrix.mul_assoc], hUk_orth, Matrix.mul_one]
  have hUk_RkT : U kf * Rkᵀ = (Q k)ᵀ * P.QN := by
    simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using congrArg Matrix.transpose hRk_mul
  rw [discreteInertiaOp_eq_conj_orth P.lam hUk_orth, hdiff]
  calc
    U kf * (Rkᵀ * MN * Rk + Rkᵀ * MN * Rk) * (U kf)ᵀ
        = (U kf * Rkᵀ) * MN * (Rk * (U kf)ᵀ) + (U kf * Rkᵀ) * MN * (Rk * (U kf)ᵀ) := by
          noncomm_ring
    _ = (Q k)ᵀ * C * Q k + (Q k)ᵀ * C * Q k := by
          rw [hUk_RkT, hRk_mul]; simp only [C, Matrix.mul_assoc]
    _ = (Q k)ᵀ * (C * Q k) - (C * Q k)ᵀ * Q k := by
          rw [Matrix.transpose_mul, (isSkewMatrix_iff C).mp hC_skew]
          simp only [Matrix.neg_mul, Matrix.mul_neg, sub_neg_eq_add, Matrix.mul_assoc]

/-- **Subcritical `SO(n)` costate refinement of Theorem 1**: Under the additional subcriticality
hypothesis `‖J_D(U₀)‖_op < 2`, the costates in `discrete_rigid_body_extremal` can be chosen in
`SO(n)` for all `k ≤ P.horizon`. -/
theorem discrete_rigid_body_extremal_SO {n : ℕ} (P : DiscreteRigidBodyProblem n)
    {U : Fin P.horizon → Matrix (Fin n) (Fin n) ℝ}
    (hU_SO : ∀ k : Fin P.horizon, U k ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hU_end : matrixRollout P.Q₀ U P.horizon = P.QN)
    (hmin : IsLocalMinOn (discreteRigidBodyCost P.lam)
      {V | (∀ k : Fin P.horizon, V k ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) ∧
        matrixRollout P.Q₀ V P.horizon = P.QN} U)
    (hsub : matOpNorm (discreteInertiaOp P.lam (U ⟨0, P.horizon_pos⟩)) < 2) :
    ∃ Pmat : ℕ → Matrix (Fin n) (Fin n) ℝ,
      (∀ k ≤ P.horizon, Pmat k ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) ∧
      IsSymDiscreteRigidBodySol P.lam P.horizon (matrixRollout P.Q₀ U) Pmat
        (fun t ↦ if h : t < P.horizon then U ⟨t, h⟩ else 1) := by
  obtain ⟨Pgl, hPgl⟩ := discrete_rigid_body_extremal P hU_SO hU_end hmin
  let Q := matrixRollout P.Q₀ U
  let UExt : ℕ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ if h : t < P.horizon then U ⟨t, h⟩ else 1
  let M₀ := discreteInertiaOp P.lam (U ⟨0, P.horizon_pos⟩)
  obtain ⟨hP₀_SO, hM₀_eq, _⟩ :=
    exists_sym_lift_of_opNorm_lt_two P.Q₀_mem (isSkewMatrix_discreteInertiaOp P.lam _) hsub
  let P₀ := P.Q₀ * NormedSpace.exp (matArsinh ((1 / 2 : ℝ) • M₀))
  let Pmat : ℕ → Matrix (Fin n) (Fin n) ℝ := matrixRollout P₀ U
  refine ⟨Pmat, fun k _ ↦ matrixRollout_mem_SO hP₀_SO hU_SO k, ?_⟩
  have hmom_eq : ∀ k ≤ P.horizon,
      (Q k)ᵀ * Pmat k - (Pmat k)ᵀ * Q k = (Q k)ᵀ * Pgl k - (Pgl k)ᵀ * Q k := by
    intro k hk
    induction k with
    | zero =>
      have h0 := (isSymDiscreteRigidBodySol_iff _ _ _ _ _).mp hPgl 0 P.horizon_pos
      have h0eq : M₀ = P.Q₀ᵀ * Pgl 0 - (Pgl 0)ᵀ * P.Q₀ := by
        simpa [M₀, P.horizon_pos, matrixRollout_zero] using h0.2.2.2.2
      rw [show Q 0 = P.Q₀ from matrixRollout_zero P.Q₀ U,
        show Pmat 0 = P₀ from matrixRollout_zero P₀ U, ← hM₀_eq]
      exact h0eq
    | succ k ih =>
      have hk_lt : k < P.horizon := Nat.lt_of_succ_le hk
      have hglk := (isSymDiscreteRigidBodySol_iff _ _ _ _ _).mp hPgl k hk_lt
      have hQk1 : Q (k + 1) = Q k * UExt k := hglk.2.2.1
      have hPmatk1 : Pmat (k + 1) = Pmat k * UExt k := by
        simp [Pmat, UExt, hk_lt, matrixRollout_succ_of_lt P₀ U hk_lt]
      have hconj : ∀ A : Matrix (Fin n) (Fin n) ℝ,
          (Q k * UExt k)ᵀ * (A * UExt k) - (A * UExt k)ᵀ * (Q k * UExt k) =
            (UExt k)ᵀ * ((Q k)ᵀ * A - Aᵀ * Q k) * UExt k := fun A ↦ by
        simp only [Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      rw [hQk1, hPmatk1, hglk.2.2.2.1, hconj (Pmat k), hconj (Pgl k), ih (Nat.le_of_lt hk_lt)]
  rw [isSymDiscreteRigidBodySol_iff]
  intro k hk
  have hglk := (isSymDiscreteRigidBodySol_iff _ _ _ _ _).mp hPgl k hk
  exact ⟨hglk.1, hglk.2.1, hglk.2.2.1,
    by simp [Pmat, hk, matrixRollout_succ_of_lt P₀ U hk],
    by rw [hmom_eq k (Nat.le_of_lt hk)]; exact hglk.2.2.2.2⟩

/-- **Statement discrepancy counterexample for Theorem 1 (L452)**: For `n = 2`, `N = 1`,
`Λ = diag(1, 2)`, `Q₀ = I`, and `Q₁ = !![0, -1; 1, 0] ∈ SO(2)`, the unique feasible (hence globally
optimal) control `U₀ = Q₁` satisfies `‖J_D(U₀)‖_op > 2`, so no costate sequence `P_k ∈ SO(2)` can
satisfy `IsSymDiscreteRigidBodySol`. -/
theorem discrbopteqns_counterexample_not_SO :
    ∃ (P : DiscreteRigidBodyProblem 2)
      (U : Fin P.horizon → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ k, U k ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) ∧
      matrixRollout P.Q₀ U P.horizon = P.QN ∧
      IsMinOn (discreteRigidBodyCost P.lam)
        {V | (∀ k, V k ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) ∧
          matrixRollout P.Q₀ V P.horizon = P.QN} U ∧
      2 < matOpNorm (discreteInertiaOp P.lam (U ⟨0, P.horizon_pos⟩)) ∧
      ¬ ∃ Pmat : ℕ → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ k ≤ P.horizon, Pmat k ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) ∧
        IsSymDiscreteRigidBodySol P.lam P.horizon (matrixRollout P.Q₀ U) Pmat
          (fun t ↦ if h : t < P.horizon then U ⟨t, h⟩ else 1) := by
  let rot90 : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), -1; 1, 0]
  have hrot_SO : rot90 ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff]
    refine ⟨(Matrix.mem_orthogonalGroup_iff _ _).mpr ?_, by simp [rot90, Matrix.det_fin_two]⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [rot90, Matrix.mul_apply, Fin.sum_univ_two]
  let P : DiscreteRigidBodyProblem 2 :=
    { horizon := 1, horizon_pos := Nat.one_pos
      lam := ![1, 2], lam_pos := (isPosDefDiag_iff _).mpr fun i ↦ by fin_cases i <;> norm_num
      Q₀ := 1, Q₀_mem := one_mem _, QN := rot90, QN_mem := hrot_SO }
  let U : Fin P.horizon → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ rot90
  have hU_end : matrixRollout P.Q₀ U P.horizon = P.QN := by
    simpa [P, U, matrixRollout_zero] using matrixRollout_succ_of_lt P.Q₀ U Nat.one_pos
  have hmin : IsMinOn (discreteRigidBodyCost P.lam)
      {V | (∀ k, V k ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) ∧
        matrixRollout P.Q₀ V P.horizon = P.QN} U := fun V hV ↦ by
    have hVU : V = U := funext fun k ↦ by
      fin_cases k
      simpa [P, U, matrixRollout_zero, Matrix.one_mul] using
        (matrixRollout_succ_of_lt P.Q₀ V Nat.one_pos).symm.trans hV.2
    rw [hVU]; exact le_rfl
  have hnorm_gt : 2 < matOpNorm (discreteInertiaOp P.lam (U ⟨0, P.horizon_pos⟩)) := by
    have hJD_entry : discreteInertiaOp P.lam (U ⟨0, P.horizon_pos⟩) 1 0 = 3 := by
      simp only [discreteInertiaOp_apply, Matrix.sub_apply, Matrix.mul_diagonal,
        Matrix.diagonal_mul, Matrix.transpose_apply, P, U, rot90, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
    have hle : ‖discreteInertiaOp P.lam (U ⟨0, P.horizon_pos⟩) 1 0‖ ≤
        matOpNorm (discreteInertiaOp P.lam (U ⟨0, P.horizon_pos⟩)) := by
      open scoped Matrix.Norms.L2Operator in
      rw [matOpNorm_eq_norm]; exact Matrix.norm_apply_le_l2_opNorm _ 1 0
    rw [hJD_entry, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] at hle; linarith
  refine ⟨P, U, fun _ ↦ hrot_SO, hU_end, hmin, hnorm_gt, ?_⟩
  rintro ⟨Pmat, hPmat_SO, hsol⟩
  have h0 := (isSymDiscreteRigidBodySol_iff _ _ _ _ _).mp hsol 0 P.horizon_pos
  have hJD_eq : discreteInertiaOp P.lam (U ⟨0, P.horizon_pos⟩) =
      (matrixRollout P.Q₀ U 0)ᵀ * Pmat 0 - (Pmat 0)ᵀ * matrixRollout P.Q₀ U 0 := by
    simpa [P.horizon_pos] using h0.2.2.2.2
  linarith [hJD_eq ▸ matOpNorm_sub_le_two_of_mem_SO h0.1 (hPmat_SO 0 (Nat.zero_le _))]

/-- Non-vacuity witness for `discrete_rigid_body_extremal_SO`: a 2-step `SO(2)` problem with
`Λ = diag(1, 2)`, `Q₀ = Q₂ = I`, and global minimizer `U₀ = U₁ = -I ∈ SO(2)` satisfying the
subcriticality condition `‖J_D(U₀)‖_op < 2`. -/
theorem discrete_rigid_body_extremal_SO_witness :
    ∃ (P : DiscreteRigidBodyProblem 2)
      (U : Fin P.horizon → Matrix (Fin 2) (Fin 2) ℝ)
      (Pmat : ℕ → Matrix (Fin 2) (Fin 2) ℝ),
      P.horizon = 2 ∧
      U ⟨0, P.horizon_pos⟩ ≠ 1 ∧
      (∀ k, U k ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) ∧
      matrixRollout P.Q₀ U P.horizon = P.QN ∧
      IsMinOn (discreteRigidBodyCost P.lam)
        {V | (∀ k, V k ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) ∧
          matrixRollout P.Q₀ V P.horizon = P.QN} U ∧
      matOpNorm (discreteInertiaOp P.lam (U ⟨0, P.horizon_pos⟩)) < 2 ∧
      (∀ k ≤ P.horizon, Pmat k ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) ∧
      IsSymDiscreteRigidBodySol P.lam P.horizon (matrixRollout P.Q₀ U) Pmat
        (fun t ↦ if h : t < P.horizon then U ⟨t, h⟩ else 1) := by
  let negI : Matrix (Fin 2) (Fin 2) ℝ := -(1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hnegI_SO : negI ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
    Matrix.mem_specialOrthogonalGroup_iff.mpr
      ⟨(Matrix.mem_orthogonalGroup_iff _ _).mpr (by simp [negI]), by simp [negI, Matrix.det_neg]⟩
  let P : DiscreteRigidBodyProblem 2 :=
    { horizon := 2, horizon_pos := Nat.two_pos
      lam := ![1, 2], lam_pos := (isPosDefDiag_iff _).mpr fun i ↦ by fin_cases i <;> norm_num
      Q₀ := 1, Q₀_mem := one_mem _, QN := 1, QN_mem := one_mem _ }
  let U : Fin P.horizon → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ negI
  have hU_end : matrixRollout P.Q₀ U P.horizon = P.QN := by
    have h1 := matrixRollout_succ_of_lt P.Q₀ U (show 0 < P.horizon by decide)
    have h2 := matrixRollout_succ_of_lt P.Q₀ U (show 1 < P.horizon by decide)
    simp only [P, U, negI, matrixRollout_zero, Matrix.one_mul] at h1 h2 ⊢; rw [h2, h1]; simp
  have hmin : IsMinOn (discreteRigidBodyCost P.lam)
      {V | (∀ k, V k ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) ∧
        matrixRollout P.Q₀ V P.horizon = P.QN} U := fun V hV ↦ by
    simp only [discreteRigidBodyCost_apply]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hdiag : ∀ i : Fin 2, -1 ≤ V k i i := fun i ↦ by
      have h1 : ‖V k i i‖ ≤ matOpNorm (V k) := by
        open scoped Matrix.Norms.L2Operator in
        rw [matOpNorm_eq_norm]; exact Matrix.norm_apply_le_l2_opNorm (V k) i i
      have habs : |V k i i| ≤ 1 := by
        simpa [Real.norm_eq_abs] using h1.trans (matOpNorm_le_one_of_mem_SO (hV.1 k))
      linarith [(abs_le.mp habs).1]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Fin.sum_univ_two, P, U, negI,
      Matrix.neg_apply, Matrix.one_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linarith [hdiag 0, hdiag 1]
  have hsub : matOpNorm (discreteInertiaOp P.lam (U ⟨0, P.horizon_pos⟩)) < 2 := by
    rw [show discreteInertiaOp P.lam (U ⟨0, P.horizon_pos⟩) = 0 by
      simp [discreteInertiaOp_apply, U, negI]]
    open scoped Matrix.Norms.L2Operator in
    rw [matOpNorm_eq_norm, norm_zero]; norm_num
  obtain ⟨Pmat, hPmat_SO, hsol⟩ :=
    discrete_rigid_body_extremal_SO P (fun _ ↦ hnegI_SO) hU_end hmin.isLocalMinOn hsub
  have hU_ne : U ⟨0, P.horizon_pos⟩ ≠ 1 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    simp [U, negI] at h00; linarith
  exact ⟨P, U, Pmat, rfl, hU_ne, fun _ ↦ hnegI_SO, hU_end, hmin, hsub, hPmat_SO, hsol⟩

end DiscreteRigidBodyTheorem1

/-! ### 4. Derivative and Local Invertibility of `J_D` (L553–L565) -/

section DiscreteInertiaCalculus

open scoped Matrix.Norms.Frobenius

/-- Composition `Ω ↦ J_D(exp Ω)` restricted to `so(n) → so(n)` (L553–L565). -/
def discreteInertiaOpExp {n : ℕ} (lam : Fin n → ℝ) (Ω : soSubspace n) : soSubspace n :=
  ⟨discreteInertiaOp lam (NormedSpace.exp (Ω : Matrix (Fin n) (Fin n) ℝ)),
    mem_soSubspace_iff.mpr (isSkewMatrix_discreteInertiaOp lam _)⟩

/-- Definitional unfolding of `discreteInertiaOpExp`. -/
lemma discreteInertiaOpExp_def {n : ℕ} (lam : Fin n → ℝ) :
    discreteInertiaOpExp lam = fun Ω ↦
      ⟨discreteInertiaOp lam (NormedSpace.exp (Ω : Matrix (Fin n) (Fin n) ℝ)),
        mem_soSubspace_iff.mpr (isSkewMatrix_discreteInertiaOp lam _)⟩ := by rfl

/-- Underlying matrix of `discreteInertiaOpExp lam Ω`. -/
@[simp]
lemma discreteInertiaOpExp_coe {n : ℕ} (lam : Fin n → ℝ) (Ω : soSubspace n) :
    (discreteInertiaOpExp lam Ω : Matrix (Fin n) (Fin n) ℝ) =
      discreteInertiaOp lam (NormedSpace.exp (Ω : Matrix (Fin n) (Fin n) ℝ)) := by rfl

/-- At `Ω = 0`, `discreteInertiaOpExp lam 0 = 0`. -/
@[simp]
lemma discreteInertiaOpExp_zero {n : ℕ} (lam : Fin n → ℝ) :
    discreteInertiaOpExp lam 0 = 0 := by
  ext i j; simp [discreteInertiaOpExp_coe, discreteInertiaOp_apply]

/-- The classical inertia operator `J(Ω) = ΛΩ + ΩΛ` as a continuous linear endomorphism of
`so(n)`. -/
def inertiaOpSoCLM {n : ℕ} (lam : Fin n → ℝ) : soSubspace n →L[ℝ] soSubspace n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Ω ↦ ⟨inertiaOp lam (Ω : Matrix (Fin n) (Fin n) ℝ),
        mem_soSubspace_iff.mpr (isSkewMatrix_inertiaOp lam (mem_soSubspace_iff.mp Ω.2))⟩
      map_add' := fun Ω₁ Ω₂ ↦ by ext i j; simp [inertiaOp_entry]; ring
      map_smul' := fun c Ω ↦ by ext i j; simp [inertiaOp_entry]; ring }

/-- Underlying matrix of `inertiaOpSoCLM lam Ω`. -/
@[simp]
lemma inertiaOpSoCLM_coe {n : ℕ} (lam : Fin n → ℝ) (Ω : soSubspace n) :
    (inertiaOpSoCLM lam Ω : Matrix (Fin n) (Fin n) ℝ) =
      inertiaOp lam (Ω : Matrix (Fin n) (Fin n) ℝ) := by rfl

/-- **Strict Fréchet derivative of `J_D ∘ exp` at `0` (L559–L562)**: Under the Frobenius norm,
`Ω ↦ J_D(exp Ω)` on `so(n)` has strict Fréchet derivative `J(Ω) = ΛΩ + ΩΛ` at `Ω = 0`. -/
theorem hasStrictFDerivAt_discreteInertiaOp_comp_exp {n : ℕ} (lam : Fin n → ℝ) :
    HasStrictFDerivAt (discreteInertiaOpExp lam) (inertiaOpSoCLM lam) 0 := by
  have hexp : HasStrictFDerivAt
      (fun Ω : soSubspace n ↦ NormedSpace.exp (Ω : Matrix (Fin n) (Fin n) ℝ))
      (soSubspace n).subtypeL 0 :=
    (hasStrictFDerivAt_exp_zero.comp (0 : soSubspace n)
      (soSubspace n).subtypeL.hasStrictFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ rfl)
  refine ((discreteInertiaCLM lam).hasStrictFDerivAt.comp (0 : soSubspace n) hexp).congr_fderiv ?_
  ext Ω i j
  have hΩ : (Ω : Matrix (Fin n) (Fin n) ℝ)ᵀ = -(Ω : Matrix (Fin n) (Fin n) ℝ) :=
    (isSkewMatrix_iff _).mp (mem_soSubspace_iff.mp Ω.2)
  change (discreteInertiaOp lam (Ω : Matrix (Fin n) (Fin n) ℝ)) i j =
    (inertiaOp lam (Ω : Matrix (Fin n) (Fin n) ℝ)) i j
  rw [discreteInertiaOp_apply, inertiaOp_apply, hΩ, Matrix.mul_neg, sub_neg_eq_add, add_comm]

/-- **Fréchet derivative of `J_D ∘ exp` at `0` (L559–L562)**: `Ω ↦ J_D(exp Ω)` restricted to
`so(n)` has Fréchet derivative `inertiaOp lam` at `Ω = 0`. -/
theorem hasFDerivAt_discreteInertiaOp_comp_exp {n : ℕ} (lam : Fin n → ℝ) :
    HasFDerivAt (discreteInertiaOpExp lam) (inertiaOpSoCLM lam) 0 :=
  (hasStrictFDerivAt_discreteInertiaOp_comp_exp lam).hasFDerivAt

/-- Under `IsValidInertiaDiag lam`, the inertia operator `J : so(n) → so(n)` is a continuous linear
equivalence with explicit inverse `inertiaOpInv lam`. -/
def inertiaOpSoEquiv {n : ℕ} {lam : Fin n → ℝ} (hlam : IsValidInertiaDiag lam) :
    soSubspace n ≃L[ℝ] soSubspace n :=
  let invCLM : soSubspace n →L[ℝ] soSubspace n :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ ⟨inertiaOpInv lam (M : Matrix (Fin n) (Fin n) ℝ),
          mem_soSubspace_iff.mpr (isSkewMatrix_inertiaOpInv lam (mem_soSubspace_iff.mp M.2))⟩
        map_add' := fun M₁ M₂ ↦ by
          ext i j; simp only [Submodule.coe_add, Matrix.add_apply, inertiaOpInv_apply]
          split_ifs <;> ring
        map_smul' := fun c M ↦ by
          ext i j; simp only [Submodule.coe_smul_of_tower, Matrix.smul_apply, inertiaOpInv_apply,
            smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  ContinuousLinearEquiv.equivOfInverse (inertiaOpSoCLM lam) invCLM
    (fun Ω ↦ Subtype.ext (inertiaOpInv_inertiaOp hlam (mem_soSubspace_iff.mp Ω.2)))
    (fun M ↦ Subtype.ext (inertiaOp_inertiaOpInv hlam (mem_soSubspace_iff.mp M.2)))

/-- Forward action of `inertiaOpSoEquiv`. -/
@[simp]
lemma inertiaOpSoEquiv_coe {n : ℕ} {lam : Fin n → ℝ} (hlam : IsValidInertiaDiag lam)
    (Ω : soSubspace n) :
    ((inertiaOpSoEquiv hlam Ω : soSubspace n) : Matrix (Fin n) (Fin n) ℝ) =
      inertiaOp lam (Ω : Matrix (Fin n) (Fin n) ℝ) := by rfl

/-- Inverse action of `inertiaOpSoEquiv`. -/
@[simp]
lemma inertiaOpSoEquiv_symm_coe {n : ℕ} {lam : Fin n → ℝ} (hlam : IsValidInertiaDiag lam)
    (M : soSubspace n) :
    (((inertiaOpSoEquiv hlam).symm M : soSubspace n) : Matrix (Fin n) (Fin n) ℝ) =
      inertiaOpInv lam (M : Matrix (Fin n) (Fin n) ℝ) := by rfl

/-- **Local invertibility of `J_D` near the identity (L563–L565)**: For any diagonal inertia
matrix satisfying `IsValidInertiaDiag lam`, `Ω ↦ J_D(exp Ω)` is a smooth local diffeomorphism
from an open neighborhood of `0` in `so(n)` onto an open neighborhood of `0` in `so(n)`; in
particular, every sufficiently small `M ∈ so(n)` admits `U = exp (e.symm M) ∈ SO(n)` solving
`J_D(U) = M`. -/
theorem exists_local_inverse_discreteInertiaOp {n : ℕ} {lam : Fin n → ℝ}
    (hlam : IsValidInertiaDiag lam) :
    ∃ e : OpenPartialHomeomorph (soSubspace n) (soSubspace n),
      (e : soSubspace n → soSubspace n) = discreteInertiaOpExp lam ∧
      (0 : soSubspace n) ∈ e.source ∧
      (0 : soSubspace n) ∈ e.target ∧
      HasStrictFDerivAt e.symm
        ((inertiaOpSoEquiv hlam).symm : soSubspace n →L[ℝ] soSubspace n) 0 ∧
      ContDiffAt ℝ (⊤ : ℕ∞) e.symm 0 ∧
      ∀ M ∈ e.target,
        NormedSpace.exp (e.symm M : Matrix (Fin n) (Fin n) ℝ) ∈
          Matrix.specialOrthogonalGroup (Fin n) ℝ ∧
        discreteInertiaOp lam (NormedSpace.exp (e.symm M : Matrix (Fin n) (Fin n) ℝ)) =
          (M : Matrix (Fin n) (Fin n) ℝ) := by
  have : CompleteSpace (soSubspace n) :=
    (soSubspace n).isComplete_of_finiteDimensional.completeSpace_coe
  have hsmooth : ContDiffAt ℝ (⊤ : ℕ∞) (discreteInertiaOpExp lam) 0 := by
    have hexp_cd : ContDiffAt ℝ (⊤ : ℕ∞)
        (NormedSpace.exp : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) 0 :=
      (NormedSpace.exp_analytic (𝕂 := ℝ) (0 : Matrix (Fin n) (Fin n) ℝ)).contDiffAt.of_le le_top
    exact ((discreteInertiaCLM lam).contDiff.contDiffAt
      (x := NormedSpace.exp (0 : Matrix (Fin n) (Fin n) ℝ))).comp (0 : soSubspace n)
      (hexp_cd.comp (0 : soSubspace n) (soSubspace n).subtypeL.contDiff.contDiffAt)
  have hf' : HasFDerivAt (discreteInertiaOpExp lam)
      ((inertiaOpSoEquiv hlam : soSubspace n ≃L[ℝ] soSubspace n) : soSubspace n →L[ℝ] soSubspace n)
      0 := hasFDerivAt_discreteInertiaOp_comp_exp lam
  have hne : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by decide
  let e := hsmooth.toOpenPartialHomeomorph (discreteInertiaOpExp lam) hf' hne
  refine ⟨e, rfl, hsmooth.mem_toOpenPartialHomeomorph_source hf' hne, ?_, ?_, ?_, fun M hM ↦ ?_⟩
  · have h := hsmooth.image_mem_toOpenPartialHomeomorph_target hf' hne
    rwa [discreteInertiaOpExp_zero] at h
  · have h := (hsmooth.hasStrictFDerivAt hf' hne).to_localInverse
    rw [discreteInertiaOpExp_zero] at h; exact h
  · have h := hsmooth.to_localInverse hf' hne
    rw [discreteInertiaOpExp_zero] at h; exact h
  · exact ⟨exp_mem_SO_of_skew (mem_soSubspace_iff.mp (e.symm M).2),
      congrArg Subtype.val (e.right_inv hM)⟩

end DiscreteInertiaCalculus

/-! ### 5. Theorem 2: Machine-Learning Discrete Symmetric Rigid Body (L589–L662) -/

section DiscreteMLRigidBody

open scoped Matrix.Norms.Frobenius

/-- **Theorem 2 (`discrbopteqnsm`, `Ukdef2`, L589–L662)** — Machine-Learning Discrete Symmetric
Rigid Body: Let `U` be a local minimizer of `discreteMLRigidBodyCost P` over `SO(n)^N` with
terminal cost `P.terminalCost` differentiable at each terminal state `Q_Nᵃ`. Defining the forward
attitudes `Q_kᵃ = matrixRollout (P.Q₀ a) U k` and backward costates
`P_kᵃ = ∇φ(Q_Nᵃ) * (Q_Nᵃ)ᵀ * Q_kᵃ` (equivalently `P_Nᵃ = ∇φ(Q_Nᵃ)` and
`P_kᵃ = P_{k+1}ᵃ * U_kᵀ`), we have `Q_{k+1}ᵃ = Q_kᵃ U_k`, `P_{k+1}ᵃ = P_kᵃ U_k`,
`P_Nᵃ = gradient P.terminalCost (Q_Nᵃ)`, and
`J_D(U_k) = ∑_a ((Q_kᵃ)ᵀ P_kᵃ - (P_kᵃ)ᵀ Q_kᵃ)` for every `k < P.horizon`. -/
theorem discrete_ml_rigid_body_extremal {n M : ℕ} (P : DiscreteMLRigidBodyProblem n M)
    {U : Fin P.horizon → Matrix (Fin n) (Fin n) ℝ}
    (hU : ∀ k : Fin P.horizon, U k ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hφ : ∀ a : Fin M,
      DifferentiableAt ℝ P.terminalCost (matrixRollout (P.Q₀ a) U P.horizon))
    (hmin : IsLocalMinOn (discreteMLRigidBodyCost P)
      {V | ∀ k : Fin P.horizon, V k ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ} U) :
    let Q : Fin M → ℕ → Matrix (Fin n) (Fin n) ℝ := fun a ↦ matrixRollout (P.Q₀ a) U
    let Pmat : Fin M → ℕ → Matrix (Fin n) (Fin n) ℝ :=
      fun a k ↦ gradient P.terminalCost (Q a P.horizon) * (Q a P.horizon)ᵀ * Q a k
    (∀ a : Fin M, ∀ k : Fin P.horizon,
      Q a (k.1 + 1) = Q a k.1 * U k ∧ Pmat a (k.1 + 1) = Pmat a k.1 * U k) ∧
    (∀ a : Fin M, Pmat a P.horizon = gradient P.terminalCost (Q a P.horizon)) ∧
    (∀ k : Fin P.horizon,
      discreteInertiaOp P.lam (U k) =
        ∑ a : Fin M, ((Q a k.1)ᵀ * Pmat a k.1 - (Pmat a k.1)ᵀ * Q a k.1)) := by
  intro Q Pmat
  have hQ_SO : ∀ a : Fin M, ∀ m : ℕ, Q a m ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ :=
    fun a m ↦ matrixRollout_mem_SO (P.Q₀_mem a) hU m
  have hstep : ∀ a : Fin M, ∀ k : Fin P.horizon,
      Q a (k.1 + 1) = Q a k.1 * U k ∧ Pmat a (k.1 + 1) = Pmat a k.1 * U k := fun a k ↦ by
    have hQk : Q a (k.1 + 1) = Q a k.1 * U k := matrixRollout_succ_of_lt (P.Q₀ a) U k.2
    exact ⟨hQk, by simp only [Pmat, hQk, Matrix.mul_assoc]⟩
  have hterm : ∀ a : Fin M, Pmat a P.horizon = gradient P.terminalCost (Q a P.horizon) := fun a ↦ by
    simp only [Pmat, Matrix.mul_assoc, transpose_mul_eq_one_of_mem_SO (hQ_SO a P.horizon),
      Matrix.mul_one]
  refine ⟨hstep, hterm, fun k ↦ ?_⟩
  have htrace_zero : ∀ ξ : Matrix (Fin n) (Fin n) ℝ, IsSkewMatrix ξ →
      ((Matrix.diagonal P.lam * U k +
        ∑ a : Fin M, (Pmat a (k.1 + 1))ᵀ * Q a (k.1 + 1)) * ξ).trace = 0 := by
    intro ξ hξ
    let V : ℝ → Fin P.horizon → Matrix (Fin n) (Fin n) ℝ :=
      fun t ↦ Function.update U k (U k * NormedSpace.exp (t • ξ))
    have hV0 : V 0 = U := by funext j; by_cases hjk : j = k <;> simp [V, hjk]
    have hV_mem : ∀ t : ℝ, ∀ j : Fin P.horizon,
        V t j ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := fun t j ↦ by
      by_cases hjk : j = k
      · subst hjk; simpa [V] using mul_mem (hU j) (exp_mem_SO_of_skew (isSkewMatrix_smul t hξ))
      · simpa [V, hjk] using hU j
    have hV_cont : Continuous V := continuous_pi fun j ↦ by
      by_cases hjk : j = k
      · subst hjk
        rw [show (fun t : ℝ ↦ V t j) = fun t ↦ U j * NormedSpace.exp (t • ξ) from
          funext fun t ↦ by simp [V]]
        exact continuous_const.mul
          (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const))
      · rw [show (fun t : ℝ ↦ V t j) = fun _ ↦ U j from funext fun t ↦ by simp [V, hjk]]
        exact continuous_const
    have hrun_deriv : HasDerivAt (fun t : ℝ ↦ discreteRigidBodyCost P.lam (V t))
        ((Matrix.diagonal P.lam * U k * ξ).trace) 0 := by
      have hterm_d : ∀ j : Fin P.horizon,
          HasDerivAt (fun t : ℝ ↦ (Matrix.diagonal P.lam * V t j).trace)
            (if j = k then (Matrix.diagonal P.lam * U k * ξ).trace else 0) 0 := fun j ↦ by
        by_cases hjk : j = k
        · subst hjk
          have h := ((traceCLM n).comp (mulLeftCLM (Matrix.diagonal P.lam * U j))).hasFDerivAt
            |>.comp_hasDerivAt 0 (hasDerivAt_exp_smul_zero ξ)
          rw [show (fun t : ℝ ↦ (Matrix.diagonal P.lam * V t j).trace) =
            fun t ↦ ((traceCLM n).comp (mulLeftCLM (Matrix.diagonal P.lam * U j)))
              (NormedSpace.exp (t • ξ)) from
            funext fun t ↦ by simp [V, traceCLM, mulLeftCLM, Matrix.mul_assoc]]
          simp only [↓reduceIte]; exact h
        · rw [show (fun t : ℝ ↦ (Matrix.diagonal P.lam * V t j).trace) =
            fun _ ↦ (Matrix.diagonal P.lam * U j).trace from funext fun t ↦ by simp [V, hjk]]
          simp only [hjk, ↓reduceIte]; exact hasDerivAt_const (0 : ℝ) _
      simpa [discreteRigidBodyCost_apply] using
        HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hterm_d j
    have hterm_deriv : ∀ a : Fin M,
        HasDerivAt (fun t : ℝ ↦ P.terminalCost (matrixRollout (P.Q₀ a) (V t) P.horizon))
          (((Pmat a (k.1 + 1))ᵀ * Q a (k.1 + 1) * ξ).trace) 0 := fun a ↦ by
      refine (hasDerivAt_comp_frobenius_gradient (hφ a)
        (hasDerivAt_singleUpdate_rollout (P.Q₀_mem a) hU k hξ) (by simp)).congr_deriv ?_
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial,
        show (gradient P.terminalCost (Q a P.horizon))ᵀ *
            (Q a (k.1 + 1) * ξ * ((Q a (k.1 + 1))ᵀ * Q a P.horizon)) =
          ((gradient P.terminalCost (Q a P.horizon))ᵀ * Q a (k.1 + 1) * ξ) *
            ((Q a (k.1 + 1))ᵀ * Q a P.horizon) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]
      simp only [Pmat, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have htot_deriv : HasDerivAt (fun t : ℝ ↦ discreteMLRigidBodyCost P (V t))
        (((Matrix.diagonal P.lam * U k +
          ∑ a : Fin M, (Pmat a (k.1 + 1))ᵀ * Q a (k.1 + 1)) * ξ).trace) 0 := by
      have hfun : (fun t : ℝ ↦ discreteMLRigidBodyCost P (V t)) =
          fun t ↦ discreteRigidBodyCost P.lam (V t) +
            ∑ a : Fin M, P.terminalCost (matrixRollout (P.Q₀ a) (V t) P.horizon) :=
        funext fun t ↦ discreteMLRigidBodyCost_apply P (V t)
      rw [hfun]
      refine (hrun_deriv.fun_add
        (HasDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) ↦ hterm_deriv a)).congr_deriv ?_
      rw [Matrix.add_mul, Matrix.trace_add, Finset.sum_mul, Matrix.trace_sum]
    have htend : Tendsto V (𝓝 0)
        (𝓝[{W | ∀ j : Fin P.horizon, W j ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ}] (V 0)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hV_cont.continuousAt.tendsto, Eventually.of_forall hV_mem⟩
    have hmin0 : IsLocalMin (fun t : ℝ ↦ discreteMLRigidBodyCost P (V t)) 0 :=
      (hV0 ▸ hmin).comp_of_tendsto htend
    exact IsLocalExtr.hasDerivAt_eq_zero (Or.inl hmin0) htot_deriv
  have hBsymm := eq_transpose_of_forall_skew_trace_eq_zero htrace_zero
  rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.diagonal_transpose,
    Matrix.transpose_sum] at hBsymm
  have hBsymm' : Matrix.diagonal P.lam * U k - (U k)ᵀ * Matrix.diagonal P.lam =
      ∑ a : Fin M,
        ((Q a (k.1 + 1))ᵀ * Pmat a (k.1 + 1) - (Pmat a (k.1 + 1))ᵀ * Q a (k.1 + 1)) := by
    have hsum_tr : (∑ a : Fin M, ((Pmat a (k.1 + 1))ᵀ * Q a (k.1 + 1))ᵀ) =
        ∑ a : Fin M, (Q a (k.1 + 1))ᵀ * Pmat a (k.1 + 1) :=
      Finset.sum_congr rfl fun a _ ↦ by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [hsum_tr] at hBsymm; rw [Finset.sum_sub_distrib]
    have h := congrArg (fun X ↦
      X - (U k)ᵀ * Matrix.diagonal P.lam - ∑ a : Fin M, (Pmat a (k.1 + 1))ᵀ * Q a (k.1 + 1)) hBsymm
    abel_nf at h ⊢; exact h
  have hUk_orth : U k * (U k)ᵀ = 1 := mul_transpose_eq_one_of_mem_SO (hU k)
  rw [discreteInertiaOp_eq_conj_orth P.lam hUk_orth, hBsymm', Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  obtain ⟨hQa, hPa⟩ := hstep a k
  rw [hQa, hPa, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul]
  have hL :
      U k * ((U k)ᵀ * (Q a k.1)ᵀ * (Pmat a k.1 * U k)) * (U k)ᵀ = (Q a k.1)ᵀ * Pmat a k.1 := by
    rw [show U k * ((U k)ᵀ * (Q a k.1)ᵀ * (Pmat a k.1 * U k)) * (U k)ᵀ =
      (U k * (U k)ᵀ) * (Q a k.1)ᵀ * Pmat a k.1 * (U k * (U k)ᵀ) by simp only [Matrix.mul_assoc],
      hUk_orth, Matrix.one_mul, Matrix.mul_one]
  have hR :
      U k * ((U k)ᵀ * (Pmat a k.1)ᵀ * (Q a k.1 * U k)) * (U k)ᵀ = (Pmat a k.1)ᵀ * Q a k.1 := by
    rw [show U k * ((U k)ᵀ * (Pmat a k.1)ᵀ * (Q a k.1 * U k)) * (U k)ᵀ =
      (U k * (U k)ᵀ) * (Pmat a k.1)ᵀ * Q a k.1 * (U k * (U k)ᵀ) by simp only [Matrix.mul_assoc],
      hUk_orth, Matrix.one_mul, Matrix.mul_one]
  rw [hL, hR]

/-- **Statement discrepancy counterexample for Definition `mvoptprobm1` (lower summation index
`k = 1`, L596, L605)**: On `SO(2)` with `N = 2`, `M = 1`, `Λ = diag(1, 2)`, `Q₀⁰ = I`,
`R = !![0, -1; 1, 0]`, and smooth nonnegative terminal cost `φ(Q) = (1 / 2) ‖Q - R‖_F²`, if the
running cost starts at `k = 1` instead of `k = 0`, then `(U₀, U₁) = (-R, -I)` is a global
minimizer over `SO(2)²` with `Q₂⁰ = R` and `∇φ(Q₂⁰) = 0`, so any costate sequence satisfying
`P_{k+1} = P_k U_k` and `P₂ = ±∇φ(Q₂⁰)` vanishes at `k = 0` and violates `Ukdef2` because
`(J_D(-R)) 1 0 = -3 ≠ 0`. -/
theorem mvoptprobm1_counterexample_lower_index :
    let lam : Fin 2 → ℝ := ![1, 2]
    let R : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), -1; 1, 0]
    let φ : Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun Q ↦ (1 / 2 : ℝ) * ‖Q - R‖ ^ 2
    let litCost : (Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) → ℝ := fun V ↦
      (∑ k : Fin 2, if 1 ≤ k.1 then (Matrix.diagonal lam * V k).trace else 0) +
        φ (matrixRollout (1 : Matrix (Fin 2) (Fin 2) ℝ) V 2)
    let UStar : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![-R, -(1 : Matrix (Fin 2) (Fin 2) ℝ)]
    (∀ Q, 0 ≤ φ Q) ∧
    (∀ k : Fin 2, UStar k ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) ∧
    (∀ V : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ k : Fin 2, V k ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) →
      litCost UStar ≤ litCost V) ∧
    ¬ ∃ Pmat : Fin 1 → ℕ → Matrix (Fin 2) (Fin 2) ℝ,
      (Pmat 0 2 = gradient φ (matrixRollout (1 : Matrix (Fin 2) (Fin 2) ℝ) UStar 2) ∨
       Pmat 0 2 = -gradient φ (matrixRollout (1 : Matrix (Fin 2) (Fin 2) ℝ) UStar 2)) ∧
      (∀ k : Fin 2, Pmat 0 (k.1 + 1) = Pmat 0 k.1 * UStar k) ∧
      discreteInertiaOp lam (UStar 0) =
        (matrixRollout (1 : Matrix (Fin 2) (Fin 2) ℝ) UStar 0)ᵀ * Pmat 0 0 -
          (Pmat 0 0)ᵀ * matrixRollout (1 : Matrix (Fin 2) (Fin 2) ℝ) UStar 0 := by
  intro lam R φ litCost UStar
  have hnegR_SO : -R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
    rw [show -R = !![(0 : ℝ), 1; -1, 0] by
        ext i j; fin_cases i <;> fin_cases j <;> simp [R],
      Matrix.of_mem_specialOrthogonalGroup_fin_two_iff]
    norm_num
  have hnegI_SO : -(1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
    Matrix.mem_specialOrthogonalGroup_iff.mpr
      ⟨(Matrix.mem_orthogonalGroup_iff _ _).mpr (by simp), by simp [Matrix.det_neg]⟩
  have hU_SO : ∀ k : Fin 2, UStar k ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := fun k ↦ by
    fin_cases k <;> simpa [UStar] using ‹_›
  have hQ2 : matrixRollout (1 : Matrix (Fin 2) (Fin 2) ℝ) UStar 2 = R := by
    have h1 := matrixRollout_succ_of_lt (1 : Matrix (Fin 2) (Fin 2) ℝ) UStar (show 0 < 2 by decide)
    have h2 := matrixRollout_succ_of_lt (1 : Matrix (Fin 2) (Fin 2) ℝ) UStar (show 1 < 2 by decide)
    simp only [matrixRollout_zero, Matrix.one_mul] at h1 h2
    rw [h2, h1]; simp [UStar]
  refine ⟨fun Q ↦ by dsimp only [φ]; positivity, hU_SO, fun V hV ↦ ?_, ?_⟩
  · have hdiag : ∀ i : Fin 2, -1 ≤ V 1 i i := fun i ↦ by
      have h1 : ‖V 1 i i‖ ≤ matOpNorm (V 1) := by
        open scoped Matrix.Norms.L2Operator in
        rw [matOpNorm_eq_norm]; exact Matrix.norm_apply_le_l2_opNorm (V 1) i i
      have habs : |V 1 i i| ≤ 1 := by
        simpa [Real.norm_eq_abs] using h1.trans (matOpNorm_le_one_of_mem_SO (hV 1))
      linarith [(abs_le.mp habs).1]
    have hcost_star : litCost UStar = -3 := by
      simp only [litCost, hQ2, Fin.sum_univ_two, UStar, φ, sub_self, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, Matrix.trace,
        Matrix.diag_apply, Matrix.diagonal_mul, Matrix.neg_apply, Matrix.one_apply_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num [lam]
    have hφ_nn : 0 ≤ φ (matrixRollout (1 : Matrix (Fin 2) (Fin 2) ℝ) V 2) := by
      dsimp only [φ]; positivity
    have htr_ge : -3 ≤ (Matrix.diagonal lam * V 1).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Fin.sum_univ_two, lam,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith [hdiag 0, hdiag 1]
    rw [hcost_star]
    simp only [litCost, Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
    split_ifs <;> linarith
  · rintro ⟨Pmat, hP2, hPstep, hJD⟩
    have hgrad0 : gradient φ (matrixRollout (1 : Matrix (Fin 2) (Fin 2) ℝ) UStar 2) = 0 := by
      rw [hQ2]
      apply ext_inner_right ℝ; intro H
      rw [inner_zero_left]
      have h := congrArg (fun L ↦ L H) (toDual_gradient (𝕜 := ℝ) (f := φ) (x := R))
      simp only [InnerProductSpace.toDual_apply_apply] at h
      have hmin_φ : IsLocalMin φ R := Filter.Eventually.of_forall fun Q ↦ by
        dsimp only [φ]; rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]; positivity
      have hf0 := hmin_φ.fderiv_eq_zero
      rw [h]
      have hmod := frobenius_toModule_eq (n := 2)
      generalize
        (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (m := Fin 2) (n := Fin 2)
          (E := ℝ)).toModule = M at hmod ⊢
      cases hmod
      rw [hf0]; rfl
    have hP2_zero : Pmat 0 2 = 0 := by
      rcases hP2 with h | h <;> rw [hgrad0] at h
      · exact h
      · rwa [neg_zero] at h
    have hP1_zero : Pmat 0 1 = 0 := by
      have h1 := congrArg (fun M ↦ M * (UStar 1)ᵀ) (hPstep 1)
      simp only [Fin.val_one, Nat.reduceAdd] at h1
      rw [Matrix.mul_assoc, mul_transpose_eq_one_of_mem_SO (hU_SO 1), Matrix.mul_one,
        hP2_zero, Matrix.zero_mul] at h1
      exact h1.symm
    have hP0_zero : Pmat 0 0 = 0 := by
      have h0 := congrArg (fun M ↦ M * (UStar 0)ᵀ) (hPstep 0)
      simp only [Fin.val_zero, zero_add] at h0
      rw [Matrix.mul_assoc, mul_transpose_eq_one_of_mem_SO (hU_SO 0), Matrix.mul_one,
        hP1_zero, Matrix.zero_mul] at h0
      exact h0.symm
    have hLHS : discreteInertiaOp lam (UStar 0) 1 0 = -3 := by
      simp only [discreteInertiaOp_apply, Matrix.sub_apply, Matrix.mul_diagonal,
        Matrix.diagonal_mul, Matrix.transpose_apply, UStar, R, lam, Matrix.neg_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.of_apply,
        Matrix.cons_val']
      norm_num
    have hRHS := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) hJD
    rw [hLHS, hP0_zero] at hRHS
    simp at hRHS

private lemma gradient_neg_trace {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    DifferentiableAt ℝ (fun Q : Matrix (Fin n) (Fin n) ℝ ↦ -Q.trace) X ∧
      gradient (fun Q : Matrix (Fin n) (Fin n) ℝ ↦ -Q.trace) X =
        -(1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hg : HasGradientAt (fun Q : Matrix (Fin n) (Fin n) ℝ ↦ -Q.trace)
      (-(1 : Matrix (Fin n) (Fin n) ℝ)) X := by
    rw [hasGradientAt_iff_tendsto]
    refine tendsto_const_nhds.congr fun Q' ↦ ?_
    have hinner : ⟪-(1 : Matrix (Fin n) (Fin n) ℝ), Q' - X⟫_ℝ = -(Q' - X).trace := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_neg, Matrix.transpose_one,
        Matrix.neg_mul, Matrix.one_mul, Matrix.trace_neg]
    rw [hinner, Matrix.trace_sub,
      show -Q'.trace - -X.trace - -(Q'.trace - X.trace) = 0 by ring, norm_zero, mul_zero]
  exact ⟨(-(traceCLM n)).hasFDerivAt (x := X) |>.differentiableAt, hg.gradient⟩

/-- Concrete non-degenerate joint-hypothesis witness on `SO(2)` for
`discrete_ml_rigid_body_extremal`: with `n = 2`, `M = 2`, `N = 1`, `Λ = diag(3, 3)`, distinct
initial attitudes `Q₀⁰ = I`, `Q₀¹ = -I`, linear terminal cost `φ(Q) = -trace Q`, and constant
control `U₀ = -I ∈ SO(2)`, `U` globally minimizes `discreteMLRigidBodyCost P` over `SO(2)^1`
with non-vanishing terminal costates `P₁⁰ = P₁¹ = -I ≠ 0` satisfying all extremal equations. -/
theorem discrete_ml_rigid_body_witness :
    ∃ (P : DiscreteMLRigidBodyProblem 2 2)
      (U : Fin P.horizon → Matrix (Fin 2) (Fin 2) ℝ),
      P.horizon = 1 ∧
      U ⟨0, P.horizon_pos⟩ ≠ 1 ∧
      P.Q₀ 0 ≠ P.Q₀ 1 ∧
      (∀ k : Fin P.horizon, U k ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) ∧
      (∀ a : Fin 2, DifferentiableAt ℝ P.terminalCost (matrixRollout (P.Q₀ a) U P.horizon)) ∧
      IsMinOn (discreteMLRigidBodyCost P)
        {V | ∀ k : Fin P.horizon, V k ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ} U ∧
      let Q : Fin 2 → ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun a ↦ matrixRollout (P.Q₀ a) U
      let Pmat : Fin 2 → ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
        fun a k ↦ gradient P.terminalCost (Q a P.horizon) * (Q a P.horizon)ᵀ * Q a k
      Pmat 0 P.horizon ≠ 0 ∧
      Pmat 1 P.horizon ≠ 0 ∧
      (∀ a : Fin 2, ∀ k : Fin P.horizon,
        Q a (k.1 + 1) = Q a k.1 * U k ∧ Pmat a (k.1 + 1) = Pmat a k.1 * U k) ∧
      (∀ a : Fin 2, Pmat a P.horizon = gradient P.terminalCost (Q a P.horizon)) ∧
      (∀ k : Fin P.horizon,
        discreteInertiaOp P.lam (U k) =
          ∑ a : Fin 2, ((Q a k.1)ᵀ * Pmat a k.1 - (Pmat a k.1)ᵀ * Q a k.1)) := by
  let negI : Matrix (Fin 2) (Fin 2) ℝ := -(1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hnegI_SO : negI ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
    Matrix.mem_specialOrthogonalGroup_iff.mpr
      ⟨(Matrix.mem_orthogonalGroup_iff _ _).mpr (by simp [negI]), by simp [negI, Matrix.det_neg]⟩
  let P : DiscreteMLRigidBodyProblem 2 2 :=
    { horizon := 1, horizon_pos := Nat.one_pos
      lam := ![3, 3], lam_pos := (isPosDefDiag_iff _).mpr fun i ↦ by fin_cases i <;> norm_num
      Q₀ := ![1, negI],
      Q₀_mem := fun a ↦ by fin_cases a <;> simp [one_mem, hnegI_SO]
      terminalCost := fun Q ↦ -Q.trace }
  let U : Fin P.horizon → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ negI
  have hU_ne : U ⟨0, P.horizon_pos⟩ ≠ 1 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    simp [U, negI] at h00; linarith
  have hQ₀_ne : P.Q₀ 0 ≠ P.Q₀ 1 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    simp [P, negI] at h00; linarith
  have hφ : ∀ a : Fin 2,
      DifferentiableAt ℝ P.terminalCost (matrixRollout (P.Q₀ a) U P.horizon) :=
    fun a ↦ (gradient_neg_trace (matrixRollout (P.Q₀ a) U P.horizon)).1
  have hcost_eq : ∀ V : Fin P.horizon → Matrix (Fin 2) (Fin 2) ℝ,
      discreteMLRigidBodyCost P V =
        3 * V ⟨0, P.horizon_pos⟩ 0 0 + 3 * V ⟨0, P.horizon_pos⟩ 1 1 := fun V ↦ by
    have h0 : matrixRollout (P.Q₀ 0) V P.horizon = V ⟨0, P.horizon_pos⟩ := by
      simpa [P, matrixRollout_zero, Matrix.one_mul] using
        matrixRollout_succ_of_lt (P.Q₀ 0) V Nat.one_pos
    have h1 : matrixRollout (P.Q₀ 1) V P.horizon = -V ⟨0, P.horizon_pos⟩ := by
      simpa [P, negI, matrixRollout_zero, Matrix.neg_mul, Matrix.one_mul] using
        matrixRollout_succ_of_lt (P.Q₀ 1) V Nat.one_pos
    rw [discreteMLRigidBodyCost_apply, discreteRigidBodyCost_apply, Fin.sum_univ_two, h0, h1]
    simp only [Fin.sum_univ_one, P, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul,
      Fin.sum_univ_two, Matrix.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (0 : Fin P.horizon) = ⟨0, P.horizon_pos⟩ from rfl]
    ring
  have hmin : IsMinOn (discreteMLRigidBodyCost P)
      {V | ∀ k : Fin P.horizon, V k ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ} U :=
    fun V hV ↦ by
      change discreteMLRigidBodyCost P U ≤ discreteMLRigidBodyCost P V
      rw [hcost_eq U, hcost_eq V]
      have hdiag : ∀ i : Fin 2, -1 ≤ V ⟨0, P.horizon_pos⟩ i i := fun i ↦ by
        have h1 : ‖V ⟨0, P.horizon_pos⟩ i i‖ ≤ matOpNorm (V ⟨0, P.horizon_pos⟩) := by
          open scoped Matrix.Norms.L2Operator in
          rw [matOpNorm_eq_norm]; exact Matrix.norm_apply_le_l2_opNorm _ i i
        have habs : |V ⟨0, P.horizon_pos⟩ i i| ≤ 1 := by
          simpa [Real.norm_eq_abs] using
            h1.trans (matOpNorm_le_one_of_mem_SO (hV ⟨0, P.horizon_pos⟩))
        linarith [(abs_le.mp habs).1]
      simp only [U, negI, Matrix.neg_apply, Matrix.one_apply_eq]
      linarith [hdiag 0, hdiag 1]
  obtain ⟨hext1, hext2, hext3⟩ :=
    discrete_ml_rigid_body_extremal P (fun _ ↦ hnegI_SO) hφ hmin.isLocalMinOn
  refine ⟨P, U, rfl, hU_ne, hQ₀_ne, fun _ ↦ hnegI_SO, hφ, hmin, ?_⟩
  dsimp only
  have hP0 : gradient P.terminalCost (matrixRollout (P.Q₀ 0) U P.horizon) *
      (matrixRollout (P.Q₀ 0) U P.horizon)ᵀ * matrixRollout (P.Q₀ 0) U P.horizon ≠ 0 := by
    have h := hext2 0
    dsimp only at h
    rw [h, (gradient_neg_trace _).2]
    intro h0
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
    simp at h00
  have hP1 : gradient P.terminalCost (matrixRollout (P.Q₀ 1) U P.horizon) *
      (matrixRollout (P.Q₀ 1) U P.horizon)ᵀ * matrixRollout (P.Q₀ 1) U P.horizon ≠ 0 := by
    have h := hext2 1
    dsimp only at h
    rw [h, (gradient_neg_trace _).2]
    intro h0
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
    simp at h00
  exact ⟨hP0, hP1, hext1, hext2, hext3⟩

end DiscreteMLRigidBody

end Papers.arxiv_2404_06556
