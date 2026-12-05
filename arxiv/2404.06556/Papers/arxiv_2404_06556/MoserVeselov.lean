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

public import Papers.arxiv_2404_06556.Defs
public import Papers.arxiv_2404_06556.DiscreteRigidBody

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Classical Moser–Veselov Equations (§2.2)

Formalization of Section 2.2 (classical Moser–Veselov discrete rigid body equations
`\label{mv1}`–`\label{mv3}`, lines 664–747) of Anthony M. Bloch,
Peter E. Crouch, and Tudor S. Ratiu, *Symmetric Discrete Optimal Control and Deep Learning*
(`arXiv:2404.06556`, `OptDeep_2024m2.tex`).

## Main declarations

- `moser_veselov_of_sym_discrete_rigid_body`: embeds solutions `(Q, P, U)` of
  `IsSymDiscreteRigidBodySol` into solutions `(Q, Ω, M)` of `IsMoserVeselovSol` via
  `Ω_k = Q_kᵀ Q_{k-1}` and `M_k = Q_{k-1}ᵀ P_{k-1} - P_{k-1}ᵀ Q_{k-1}` (L737–L744).
- `moser_veselov_of_discrete_variational`: discrete variational derivation of `IsMoserVeselovSol`
  from stationarity of `moserVeselovAction` under interior `SO(n)` variations (L716–L731).
- `moser_veselov_witness_fin_two`: concrete non-degenerate `SO(2)` witness satisfying both
  `IsSymDiscreteRigidBodySol` and stationarity of `moserVeselovAction`.
-/

public section

noncomputable section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2404_06556

section MoserVeselovHelpers

open scoped Matrix.Norms.Frobenius

private lemma mv_mul_transpose_eq_one {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) : Q * Qᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ.1

private lemma mv_transpose_mul_eq_one {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) : Qᵀ * Q = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ.1

private lemma mv_transpose_mem_SO {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    Qᵀ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  exact ⟨(Matrix.mem_orthogonalGroup_iff _ _).mpr
    (by rw [Matrix.transpose_transpose]; exact mv_transpose_mul_eq_one hQ),
    by rw [Matrix.det_transpose]; exact (Matrix.mem_specialOrthogonalGroup_iff.mp hQ).2⟩

private def mvTraceCLM (n : ℕ) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.trace, map_add' := Matrix.trace_add,
      map_smul' := fun c A ↦ Matrix.trace_smul c A }

private def mvTransposeCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.transpose, map_add' := Matrix.transpose_add,
      map_smul' := fun c A ↦ Matrix.transpose_smul c A }

private def mvMulLeftCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ A * X, map_add' := Matrix.mul_add A,
      map_smul' := fun c X ↦ Matrix.mul_smul A c X }

private def mvMulRightCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ X * A, map_add' := fun X Y ↦ Matrix.add_mul X Y A,
      map_smul' := fun c X ↦ Matrix.smul_mul c X A }

private lemma mv_hasDerivAt_exp_smul_zero {n : ℕ} (Ω : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • Ω)) Ω 0 := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) Ω (0 : ℝ)
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h
  exact h

private lemma mv_hasDerivAt_exp_smul_transpose_zero {n : ℕ} (Ω : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ ↦ (NormedSpace.exp (t • Ω))ᵀ) Ωᵀ 0 :=
  (mvTransposeCLM n).hasFDerivAt.comp_hasDerivAt 0 (mv_hasDerivAt_exp_smul_zero Ω)

end MoserVeselovHelpers

/-! ### Classical Moser–Veselov Equations (§2.2, L664–L747) -/

section ClassicalMoserVeselov

/-- **Symmetric discrete rigid body yields Moser–Veselov (eq. `Mdef1`, L737–L744)**: Every solution
`(Q, P, U)` of `IsSymDiscreteRigidBodySol lam N Q P U` induces a solution `(Q, Ω, M)` of the
classical Moser–Veselov equations `IsMoserVeselovSol lam N Q Ω M` via `Ω_k = Q_kᵀ Q_{k-1}` and
`M_k = Q_{k-1}ᵀ P_{k-1} - P_{k-1}ᵀ Q_{k-1}`. -/
theorem moser_veselov_of_sym_discrete_rigid_body {n : ℕ} {lam : Fin n → ℝ} {N : ℕ}
    {Q P U : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hsol : IsSymDiscreteRigidBodySol lam N Q P U) :
    let Ω : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k ↦ (Q k)ᵀ * Q (k - 1)
    let M : ℕ → Matrix (Fin n) (Fin n) ℝ :=
      fun k ↦ (Q (k - 1))ᵀ * P (k - 1) - (P (k - 1))ᵀ * Q (k - 1)
    IsMoserVeselovSol lam N Q Ω M := by
  intro Ω M
  rw [isSymDiscreteRigidBodySol_iff] at hsol; rw [isMoserVeselovSol_iff]
  have hΩ_eq : ∀ k, 1 ≤ k → k ≤ N → Ω k = (U (k - 1))ᵀ := fun k hk1 hkN ↦ by
    have hstep := hsol (k - 1) (by omega)
    have hQk : Q k = Q (k - 1) * U (k - 1) := by simpa [Nat.sub_add_cancel hk1] using hstep.2.2.1
    rw [show Ω k = (Q (k - 1) * U (k - 1))ᵀ * Q (k - 1) by rw [← hQk], Matrix.transpose_mul,
      Matrix.mul_assoc, mv_transpose_mul_eq_one hstep.1, Matrix.mul_one]
  refine ⟨fun k hk1 hkN ↦ ?_, fun k hk1 hkN ↦ ?_⟩
  · have hstep := hsol (k - 1) (by omega)
    have hQk : Q k = Q (k - 1) * U (k - 1) := by simpa [Nat.sub_add_cancel hk1] using hstep.2.2.1
    have hΩk := hΩ_eq k hk1 hkN
    refine ⟨by rw [hQk]; exact mul_mem hstep.1 hstep.2.1,
      by rw [hΩk]; exact mv_transpose_mem_SO hstep.2.1, rfl, ?_⟩
    rw [hΩk, Matrix.transpose_transpose]
    simpa [M, discreteInertiaOp_apply] using hstep.2.2.2.2.symm
  · have hstep := hsol (k - 1) (by omega)
    have hQk : Q k = Q (k - 1) * U (k - 1) := by simpa [Nat.sub_add_cancel hk1] using hstep.2.2.1
    have hPk : P k = P (k - 1) * U (k - 1) := by simpa [Nat.sub_add_cancel hk1] using hstep.2.2.2.1
    rw [hΩ_eq k hk1 (Nat.le_of_lt hkN), Matrix.transpose_transpose]
    change (Q k)ᵀ * P k - (P k)ᵀ * Q k =
      (U (k - 1))ᵀ * ((Q (k - 1))ᵀ * P (k - 1) - (P (k - 1))ᵀ * Q (k - 1)) * U (k - 1)
    rw [hQk, hPk, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]

/-- **Discrete variational derivation of the Moser–Veselov equations (L716–L731)**: Any sequence
`Q_k ∈ SO(n)` (`k ≤ N`) that is stationary for the discrete Moser–Veselov action
`Ŝ(Q) = ∑_{j=0}^{N-1} trace(Q_j Λ Q_{j+1}ᵀ)` under all interior `SO(n)` variations
`Q_k ↦ Q_k exp(t ξ)` (`1 ≤ k < N`, `ξ ∈ so(n)`) satisfies `IsMoserVeselovSol lam N Q Ω M` with
`Ω_k = Q_kᵀ Q_{k-1}` and `M_k = Ω_kᵀ Λ - Λ Ω_k`. -/
theorem moser_veselov_of_discrete_variational {n : ℕ} {lam : Fin n → ℝ} {N : ℕ}
    {Q : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hQ : ∀ k ≤ N, Q k ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hstat : ∀ k, 1 ≤ k → k < N → ∀ ξ : Matrix (Fin n) (Fin n) ℝ, IsSkewMatrix ξ →
      HasDerivAt
        (fun t : ℝ ↦
          moserVeselovAction lam N (Function.update Q k (Q k * NormedSpace.exp (t • ξ))))
        0 0) :
    let Ω : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k ↦ (Q k)ᵀ * Q (k - 1)
    let M : ℕ → Matrix (Fin n) (Fin n) ℝ :=
      fun k ↦ (Ω k)ᵀ * Matrix.diagonal lam - Matrix.diagonal lam * Ω k
    IsMoserVeselovSol lam N Q Ω M := by
  open scoped Matrix.Norms.Frobenius in
  intro Ω M
  rw [isMoserVeselovSol_iff]
  have hΩ_SO : ∀ k, 1 ≤ k → k ≤ N → Ω k ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ :=
    fun k hk1 hkN ↦ mul_mem (mv_transpose_mem_SO (hQ k hkN)) (hQ (k - 1) (by omega))
  refine ⟨fun k hk1 hkN ↦ ⟨hQ k hkN, hΩ_SO k hk1 hkN, rfl, rfl⟩, fun k hk1 hkN ↦ ?_⟩
  let Λ : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal lam
  have htrace_zero : ∀ ξ : Matrix (Fin n) (Fin n) ℝ, IsSkewMatrix ξ →
      ((Λ * Ω (k + 1) - Ω k * Λ) * ξ).trace = 0 := by
    intro ξ hξ
    let Qp : ℝ → ℕ → Matrix (Fin n) (Fin n) ℝ :=
      fun t ↦ Function.update Q k (Q k * NormedSpace.exp (t • ξ))
    have hterm_d : ∀ j : Fin N,
        HasDerivAt (fun t : ℝ ↦ (Qp t j.1 * Λ * (Qp t (j.1 + 1))ᵀ).trace)
          (if j.1 = k - 1 then -(Ω k * Λ * ξ).trace
           else if j.1 = k then (Λ * Ω (k + 1) * ξ).trace
           else 0) 0 := fun j ↦ by
      by_cases hj1 : j.1 = k - 1
      · have hne1 : k - 1 ≠ k := by omega
        have heq2 : k - 1 + 1 = k := by omega
        have hfun : (fun t : ℝ ↦ (Qp t j.1 * Λ * (Qp t (j.1 + 1))ᵀ).trace) =
            fun t ↦ (Q (k - 1) * Λ * ((NormedSpace.exp (t • ξ))ᵀ * (Q k)ᵀ)).trace := by
          funext t; rw [hj1, heq2]
          simp only [Qp, Function.update_of_ne hne1, Function.update_self, Matrix.transpose_mul]
        rw [hfun]; simp only [hj1, ↓reduceIte]
        refine (((mvTraceCLM n).comp ((mvMulLeftCLM (Q (k - 1) * Λ)).comp
          (mvMulRightCLM (Q k)ᵀ))).hasFDerivAt.comp_hasDerivAt 0
          (mv_hasDerivAt_exp_smul_transpose_zero ξ)).congr_deriv ?_
        change (Q (k - 1) * Λ * (ξᵀ * (Q k)ᵀ)).trace = -(Ω k * Λ * ξ).trace
        rw [(isSkewMatrix_iff ξ).mp hξ, Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_neg]
        congr 1
        rw [show Q (k - 1) * Λ * (ξ * (Q k)ᵀ) = (Q (k - 1) * Λ * ξ) * (Q k)ᵀ by
          simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
        simp only [Ω, Matrix.mul_assoc]
      · by_cases hj2 : j.1 = k
        · have hne2 : k + 1 ≠ k := by omega
          have hkne : k ≠ k - 1 := by omega
          have hfun : (fun t : ℝ ↦ (Qp t j.1 * Λ * (Qp t (j.1 + 1))ᵀ).trace) =
              fun t ↦ (Q k * (NormedSpace.exp (t • ξ) * (Λ * (Q (k + 1))ᵀ))).trace := by
            funext t; rw [hj2]
            simp only [Qp, Function.update_self, Function.update_of_ne hne2, Matrix.mul_assoc]
          rw [hfun]; simp only [hj2, hkne, ↓reduceIte]
          refine (((mvTraceCLM n).comp ((mvMulLeftCLM (Q k)).comp
            (mvMulRightCLM (Λ * (Q (k + 1))ᵀ)))).hasFDerivAt.comp_hasDerivAt 0
            (mv_hasDerivAt_exp_smul_zero ξ)).congr_deriv ?_
          change (Q k * (ξ * (Λ * (Q (k + 1))ᵀ))).trace = (Λ * Ω (k + 1) * ξ).trace
          rw [show Q k * (ξ * (Λ * (Q (k + 1))ᵀ)) = (Q k * ξ) * (Λ * (Q (k + 1))ᵀ) by
            simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
          simp only [Ω, Nat.add_sub_cancel, Matrix.mul_assoc]
        · have hne2 : j.1 + 1 ≠ k := by omega
          have hfun : (fun t : ℝ ↦ (Qp t j.1 * Λ * (Qp t (j.1 + 1))ᵀ).trace) =
              fun _ ↦ (Q j.1 * Λ * (Q (j.1 + 1))ᵀ).trace := by
            funext t; simp only [Qp, Function.update_of_ne hj2, Function.update_of_ne hne2]
          rw [hfun]; simp only [hj1, hj2, ↓reduceIte]; exact hasDerivAt_const (0 : ℝ) _
    have hstat' := hstat k hk1 hkN ξ hξ
    simp only [moserVeselovAction_apply] at hstat'
    have hval := (HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm_d j).unique hstat'
    let jPrev : Fin N := ⟨k - 1, by omega⟩
    let jCurr : Fin N := ⟨k, hkN⟩
    have hj_ne : jCurr ≠ jPrev := fun h ↦ by
      have := congrArg Fin.val h; dsimp [jCurr, jPrev] at this; omega
    have hsum_eval :
        (∑ j : Fin N,
          if j.1 = k - 1 then -(Ω k * Λ * ξ).trace
          else if j.1 = k then (Λ * Ω (k + 1) * ξ).trace
          else 0) = ((Λ * Ω (k + 1) - Ω k * Λ) * ξ).trace := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jPrev),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ jCurr⟩)]
      have hrest :
          ∑ j ∈ (Finset.univ.erase jPrev).erase jCurr,
            (if j.1 = k - 1 then -(Ω k * Λ * ξ).trace
             else if j.1 = k then (Λ * Ω (k + 1) * ξ).trace
             else 0) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hne_curr : j.1 ≠ k := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
          have hne_prev : j.1 ≠ k - 1 := fun h ↦
            (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext h)
          simp [hne_prev, hne_curr]
      have hcurr_ne : jCurr.1 ≠ k - 1 := by dsimp [jCurr]; omega
      rw [hrest, add_zero]
      simp only [jPrev, jCurr, ↓reduceIte, hcurr_ne, Matrix.sub_mul, Matrix.trace_sub]; ring
    rwa [hsum_eval] at hval
  have hsymm : Λ * Ω (k + 1) - Ω k * Λ = (Ω (k + 1))ᵀ * Λ - Λ * (Ω k)ᵀ := by
    refine (eq_transpose_of_forall_skew_trace_eq_zero htrace_zero).trans ?_
    rw [Matrix.transpose_sub, Matrix.transpose_mul Λ, Matrix.transpose_mul (Ω k),
      show Λᵀ = Λ from Matrix.diagonal_transpose lam]
  have hΩk_orth : Ω k * (Ω k)ᵀ = 1 :=
    mv_mul_transpose_eq_one (hΩ_SO k hk1 (Nat.le_of_lt hkN))
  calc
    M (k + 1) = ((Ω (k + 1))ᵀ * Λ - Λ * (Ω k)ᵀ) - Λ * Ω (k + 1) + Λ * (Ω k)ᵀ := by
          change (Ω (k + 1))ᵀ * Λ - Λ * Ω (k + 1) = _; abel
    _ = Λ * (Ω k)ᵀ - Ω k * Λ := by rw [← hsymm]; abel
    _ = (Ω k * (Ω k)ᵀ) * Λ * (Ω k)ᵀ - Ω k * Λ * (Ω k * (Ω k)ᵀ) := by
          rw [hΩk_orth, Matrix.one_mul, Matrix.mul_one]
    _ = Ω k * M k * (Ω k)ᵀ := by change _ = Ω k * ((Ω k)ᵀ * Λ - Λ * Ω k) * (Ω k)ᵀ; noncomm_ring

/-- Concrete non-degenerate joint-hypothesis witness on `SO(2)` for
`moser_veselov_of_sym_discrete_rigid_body` and `moser_veselov_of_discrete_variational`:
with `n = 2`, `N = 2`, `lam = ![1, 2]`, `rot90 = !![0, -1; 1, 0] ∈ SO(2)`, `Q k = rot90 ^ k`,
`U _ = rot90`, and `P k = (1 / 2 : ℝ) • !![0, -3; 3, 0] * Q k`, `(Q, P, U)` solves
`IsSymDiscreteRigidBodySol lam 2 Q P U` and `Q` is stationary for `moserVeselovAction lam 2`,
yielding non-trivial `IsMoserVeselovSol` trajectories with `Ω₁ = rot90ᵀ ≠ 1` and
`M₁ = !![0, -3; 3, 0] ≠ 0`. -/
theorem moser_veselov_witness_fin_two :
    let lam : Fin 2 → ℝ := ![1, 2]
    let rot90 : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), -1; 1, 0]
    let Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ rot90 ^ k
    let U : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ rot90
    let P : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun k ↦ (1 / 2 : ℝ) • !![(0 : ℝ), -3; 3, 0] * Q k
    IsPosDefDiag lam ∧
    (∀ k ≤ 2, Q k ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) ∧
    (∀ k, 1 ≤ k → k < 2 → ∀ ξ : Matrix (Fin 2) (Fin 2) ℝ, IsSkewMatrix ξ →
      HasDerivAt
        (fun t : ℝ ↦
          moserVeselovAction lam 2 (Function.update Q k (Q k * NormedSpace.exp (t • ξ))))
        0 0) ∧
    IsSymDiscreteRigidBodySol lam 2 Q P U ∧
    IsMoserVeselovSol lam 2 Q (fun k ↦ (Q k)ᵀ * Q (k - 1))
      (fun k ↦ (Q (k - 1))ᵀ * P (k - 1) - (P (k - 1))ᵀ * Q (k - 1)) ∧
    IsMoserVeselovSol lam 2 Q (fun k ↦ (Q k)ᵀ * Q (k - 1))
      (fun k ↦ ((Q k)ᵀ * Q (k - 1))ᵀ * Matrix.diagonal lam -
        Matrix.diagonal lam * ((Q k)ᵀ * Q (k - 1))) ∧
    ((Q 1)ᵀ * Q 0) ≠ 1 ∧
    ((Q 0)ᵀ * P 0 - (P 0)ᵀ * Q 0) = !![(0 : ℝ), -3; 3, 0] ∧
    ((Q 0)ᵀ * P 0 - (P 0)ᵀ * Q 0) ≠ 0 ∧
    (((Q 1)ᵀ * Q 0)ᵀ * Matrix.diagonal lam - Matrix.diagonal lam * ((Q 1)ᵀ * Q 0)) =
      !![(0 : ℝ), -3; 3, 0] ∧
    (((Q 1)ᵀ * Q 0)ᵀ * Matrix.diagonal lam - Matrix.diagonal lam * ((Q 1)ᵀ * Q 0)) ≠ 0 := by
  intro lam rot90 Q U P
  let M₀ : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), -3; 3, 0]
  have hlam : IsPosDefDiag lam :=
    (isPosDefDiag_iff lam).mpr fun i ↦ by fin_cases i <;> norm_num [lam]
  have hrot90_SO : rot90 ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
    dsimp only [rot90]
    rw [Matrix.of_mem_specialOrthogonalGroup_fin_two_iff]
    norm_num
  have hQ_all : ∀ k : ℕ, Q k ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
    fun k ↦ pow_mem hrot90_SO k
  have hQ : ∀ k ≤ 2, Q k ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
    fun k _ ↦ hQ_all k
  have hM₀_eq : M₀ = (3 : ℝ) • rot90 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M₀, rot90]
  have hM₀_skew : M₀ᵀ = -M₀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M₀]
  have hcomm : ∀ k : ℕ, M₀ * Q k = Q k * M₀ := fun k ↦ by
    simp only [Q, hM₀_eq, Matrix.smul_mul, Matrix.mul_smul, ← pow_succ', ← pow_succ]
  have hQP_eq : ∀ k : ℕ, (Q k)ᵀ * P k - (P k)ᵀ * Q k = M₀ := fun k ↦ by
    have hQtQ : (Q k)ᵀ * Q k = 1 := mv_transpose_mul_eq_one (hQ_all k)
    calc (Q k)ᵀ * P k - (P k)ᵀ * Q k
        = (Q k)ᵀ * ((1 / 2 : ℝ) • M₀ * Q k) -
            ((Q k)ᵀ * ((1 / 2 : ℝ) • M₀)ᵀ) * Q k := by
          simp only [P, M₀, Matrix.transpose_mul]
      _ = (1 / 2 : ℝ) • ((Q k)ᵀ * (Q k * M₀)) +
            (1 / 2 : ℝ) • ((Q k)ᵀ * (Q k * M₀)) := by
          rw [Matrix.smul_mul, hcomm k, Matrix.transpose_smul, hM₀_skew, smul_neg,
            Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add, Matrix.mul_smul, Matrix.mul_smul,
            Matrix.smul_mul, Matrix.mul_assoc, hcomm k]
      _ = ((1 / 2 : ℝ) + (1 / 2 : ℝ)) • (((Q k)ᵀ * Q k) * M₀) := by
          rw [← add_smul, Matrix.mul_assoc]
      _ = M₀ := by rw [hQtQ, Matrix.one_mul]; norm_num
  have hJD : discreteInertiaOp lam rot90 = M₀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [discreteInertiaOp_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        lam, rot90, M₀] <;> norm_num
  have hsym_sol : IsSymDiscreteRigidBodySol lam 2 Q P U := by
    rw [isSymDiscreteRigidBodySol_iff]
    intro k _
    refine ⟨hQ_all k, hrot90_SO, pow_succ rot90 k, ?_, ?_⟩
    · dsimp only [P, U, Q]; rw [pow_succ rot90 k, Matrix.mul_assoc]
    · rw [hQP_eq k]; exact hJD
  have hstat : ∀ k, 1 ≤ k → k < 2 → ∀ ξ : Matrix (Fin 2) (Fin 2) ℝ, IsSkewMatrix ξ →
      HasDerivAt
        (fun t : ℝ ↦
          moserVeselovAction lam 2 (Function.update Q k (Q k * NormedSpace.exp (t • ξ))))
        0 0 := by
    open scoped Matrix.Norms.Frobenius in
    intro k hk1 hk2 ξ hξ
    have hk : k = 1 := by omega
    subst hk
    let Λ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal lam
    let Qp : ℝ → ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun t ↦ Function.update Q 1 (Q 1 * NormedSpace.exp (t • ξ))
    have hfun : (fun t : ℝ ↦ moserVeselovAction lam 2 (Qp t)) =
        fun t : ℝ ↦
          (Q 0 * Λ * ((NormedSpace.exp (t • ξ))ᵀ * (Q 1)ᵀ)).trace +
            (Q 1 * (NormedSpace.exp (t • ξ) * (Λ * (Q 2)ᵀ))).trace := by
      funext t
      rw [moserVeselovAction_apply, Fin.sum_univ_two]
      have h01 : (0 : ℕ) ≠ 1 := by decide
      have h21 : (2 : ℕ) ≠ 1 := by decide
      simp only [Qp, Λ, Fin.val_zero, Fin.val_one, zero_add, Nat.reduceAdd,
        Function.update_of_ne h01, Function.update_of_ne h21, Function.update_self,
        Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hfun]
    have hd0 : HasDerivAt
        (fun t : ℝ ↦ (Q 0 * Λ * ((NormedSpace.exp (t • ξ))ᵀ * (Q 1)ᵀ)).trace)
        ((Q 0 * Λ * (ξᵀ * (Q 1)ᵀ)).trace) 0 :=
      ((mvTraceCLM 2).comp ((mvMulLeftCLM (Q 0 * Λ)).comp
        (mvMulRightCLM (Q 1)ᵀ))).hasFDerivAt.comp_hasDerivAt 0
        (mv_hasDerivAt_exp_smul_transpose_zero ξ)
    have hd1 : HasDerivAt
        (fun t : ℝ ↦ (Q 1 * (NormedSpace.exp (t • ξ) * (Λ * (Q 2)ᵀ))).trace)
        ((Q 1 * (ξ * (Λ * (Q 2)ᵀ))).trace) 0 :=
      ((mvTraceCLM 2).comp ((mvMulLeftCLM (Q 1)).comp
        (mvMulRightCLM (Λ * (Q 2)ᵀ)))).hasFDerivAt.comp_hasDerivAt 0
        (mv_hasDerivAt_exp_smul_zero ξ)
    refine (hd0.fun_add hd1).congr_deriv ?_
    have hξ' : ξᵀ = -ξ := (isSkewMatrix_iff ξ).mp hξ
    have h00 : ξ 0 0 = 0 := by
      have := congr_fun (congr_fun hξ' 0) 0; simp at this; linarith
    have h11 : ξ 1 1 = 0 := by
      have := congr_fun (congr_fun hξ' 1) 1; simp at this; linarith
    have h01 : ξ 0 1 = -ξ 1 0 := by
      have := congr_fun (congr_fun hξ' 1) 0; simp at this; linarith
    have hQ2 : Q 2 = rot90 * rot90 := by simp [Q, sq]
    have hf01 : (0 : Fin 2) ≠ 1 := by decide
    have hf10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Q, Λ, pow_zero, pow_one, hQ2, Matrix.trace_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.transpose_apply, Matrix.one_apply, rot90, lam,
      Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, hf01, hf10, ↓reduceIte, h00, h11, h01]
    ring
  have hmv_rigid := moser_veselov_of_sym_discrete_rigid_body hsym_sol
  have hmv_var := moser_veselov_of_discrete_variational hQ hstat
  have hΩ1_ne : ((Q 1)ᵀ * Q 0) ≠ 1 := by
    intro h; have h01 := congr_fun (congr_fun h 0) 1; simp [Q, rot90] at h01
  have hM0_ne : M₀ ≠ 0 := by
    intro h; have h10 := congr_fun (congr_fun h 1) 0; simp [M₀] at h10
  have hM1_var_eq :
      (((Q 1)ᵀ * Q 0)ᵀ * Matrix.diagonal lam - Matrix.diagonal lam * ((Q 1)ᵀ * Q 0)) = M₀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
        Matrix.diagonal_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Q, pow_zero, pow_one, rot90, lam, M₀] <;> norm_num
  refine ⟨hlam, hQ, hstat, hsym_sol, hmv_rigid, hmv_var, hΩ1_ne, hQP_eq 0, ?_, hM1_var_eq, ?_⟩
  · rw [hQP_eq 0]; exact hM0_ne
  · rw [hM1_var_eq]; exact hM0_ne

end ClassicalMoserVeselov

end Papers.arxiv_2404_06556
