module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kasra Rajabzadeh Dizaji, Ariq Haqq, Alicia
   B. Magann, Christian Arenz, "Hamiltonian simulation in Zeno subspaces", arXiv:2405.13589,
   https://arxiv.org/abs/2405.13589. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bipartite
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2405_13589.Defs
public import Papers.arxiv_2405_13589.Identities

import CslibFrontier.Foundations.Quantum.DensityMatrix
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Tactic
import Papers.arxiv_2405_13589.FirstOrder
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Second-Order Zeno Sequence: Gate Error, Success Probability, and Quadratic Scaling

Formalizes the second-order Zeno sequence incorporating the ancilla reflection `R = 2 P - 1`
from Section 2 (Eq. `eq:secondorder`, lines 175–184) and Appendix C (lines 457–643) of
*Hamiltonian simulation in Zeno subspaces* (`arXiv:2405.13589`).

## Main definitions

* `Papers.arxiv_2405_13589.secondOrderUnitary`: `Ũ(Δt/2) R̃ Ũ(Δt/2)`.
* `Papers.arxiv_2405_13589.secondOrderZenoStep`:
  `P̃ Ũ(Δt/2) R̃ Ũ(Δt/2) P̃` (Eq. `eq:secondorder`).
* `Papers.arxiv_2405_13589.secondOrderStepSuccessProb`: single-step success probability
  (Appendix C.1, Eq. 461).
* `Papers.arxiv_2405_13589.secondOrderMk`, `Papers.arxiv_2405_13589.secondOrderJ0`,
  `Papers.arxiv_2405_13589.secondOrderJ1`, `Papers.arxiv_2405_13589.secondOrderJ2`,
  `Papers.arxiv_2405_13589.secondOrderJTail`: remainder operators `ℳ_k`, `𝕁₀`, `𝕁₁`, `𝕁₂`, `𝒥`
  from Appendix C.1.

## Main results

* `Papers.arxiv_2405_13589.norm_secondOrderMk_le`,
  `Papers.arxiv_2405_13589.norm_secondOrderJ0_le`,
  `Papers.arxiv_2405_13589.norm_secondOrderJ1_le`,
  `Papers.arxiv_2405_13589.norm_secondOrderJ2_le`,
  `Papers.arxiv_2405_13589.norm_secondOrderJTail_le`: spectral-norm bounds (Appendix C.1).
* `Papers.arxiv_2405_13589.secondOrderStepSuccessProb_ge_of_step`,
  `Papers.arxiv_2405_13589.secondOrder_successProb_pow_ge`,
  `Papers.arxiv_2405_13589.secondOrder_multiStepSuccessProb_ge`: single-step and `N`-step
  success probability bounds `1 - 4 λ^3 t^3 / (3 N^2)` (Appendix C.1, Eq. 576).
* `Papers.arxiv_2405_13589.secondOrderZenoStep_approx`: agreement through second order
  `O(Δt^3)` (Eq. `eq:secondorder`, Eqs. `0 order`–`2 order`).
* `Papers.arxiv_2405_13589.secondOrder_zeno_error_bound`: second-order gate error bound
  `λ^3 t^3 / (3 N^2)` (Appendix C.2, Eq. `2 g error`).
* `Papers.arxiv_2405_13589.secondOrder_stepCount_scaling`: quadratic step-count improvement
  `N ≥ (λ t)^{3/2} / √(3 ε)` (Introduction, line 113).
-/

public section

namespace Papers.arxiv_2405_13589

open scoped Matrix Matrix.Norms.L2Operator Kronecker

/-! ### Definitions for the Second-Order Zeno Sequence -/

/-- Unprojected second-order step unitary `Ũ(Δt/2) R̃ Ũ(Δt/2)`. -/
noncomputable def secondOrderUnitary {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (h : α → ℝ) (H : α → Matrix ι ι ℂ) (Δt : ℝ) :
    Matrix (ι × α) (ι × α) ℂ :=
  selectUnitary h H (Δt / 2) * extendedReflection h * selectUnitary h H (Δt / 2)

/-- Projected second-order Zeno step `P̃ Ũ(Δt/2) R̃ Ũ(Δt/2) P̃`
(Section 2, Eq. `eq:secondorder`; Appendix C.2, Eq. `eq:b38`). -/
noncomputable def secondOrderZenoStep {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (h : α → ℝ) (H : α → Matrix ι ι ℂ) (Δt : ℝ) :
    Matrix (ι × α) (ι × α) ℂ :=
  extendedProj h * secondOrderUnitary h H Δt * extendedProj h

/-- Single-step success probability for the second-order Zeno sequence
(Appendix C.1, Eq. 461–463). -/
noncomputable def secondOrderStepSuccessProb {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (h : α → ℝ) (H : α → Matrix ι ι ℂ) (Δt : ℝ)
    (ψ₀ : EuclideanSpace ℂ ι) : ℝ :=
  (inner ℂ (Cslib.Quantum.prodState ψ₀ (prepareState h))
    (Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ)
      ((secondOrderUnitary h H Δt)ᴴ * extendedProj h * secondOrderUnitary h H Δt)
      (Cslib.Quantum.prodState ψ₀ (prepareState h)))).re

/-- Order-`k` exponential Taylor remainder of `exp (s • adOp H) X`. -/
noncomputable def adRemainder {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) (s : ℝ) (k : ℕ) (X : Matrix n n ℂ) : Matrix n n ℂ :=
  NormedSpace.exp (s • adOp H) X -
    ∑ j ∈ Finset.range (k + 1), ((s ^ j / (j.factorial : ℝ)) • (adOp H ^ j) X)

/-- Reflected Taylor remainder `ℳ_k(P̃)` (Appendix C.1, Eq. 507). -/
noncomputable def secondOrderMk {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (h : α → ℝ) (H : α → Matrix ι ι ℂ) (Δt : ℝ) (k : ℕ) :
    Matrix (ι × α) (ι × α) ℂ :=
  extendedReflection h *
    adRemainder (extendedHamiltonian H) (totalWeight h * Δt / 2) k (extendedProj h) *
    extendedReflection h

/-- Remainder component `𝕁₀(P̃) = ℳ₂(P̃)` (Appendix C.1, Eq. 522). -/
noncomputable def secondOrderJ0 {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (h : α → ℝ) (H : α → Matrix ι ι ℂ) (Δt : ℝ) :
    Matrix (ι × α) (ι × α) ℂ :=
  secondOrderMk h H Δt 2

/-- Remainder component `𝕁₁(P̃) = (λ Δt / 2) ad_{H̃}(ℳ₁(P̃))` (Appendix C.1, Eq. 530). -/
noncomputable def secondOrderJ1 {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (h : α → ℝ) (H : α → Matrix ι ι ℂ) (Δt : ℝ) :
    Matrix (ι × α) (ι × α) ℂ :=
  (totalWeight h * Δt / 2) • adOp (extendedHamiltonian H) (secondOrderMk h H Δt 1)

/-- Remainder component `𝕁₂(P̃) = ((λ Δt)^2 / 8) ad_{H̃}^2(ℳ₀(P̃))` (Appendix C.1, Eq. 544). -/
noncomputable def secondOrderJ2 {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (h : α → ℝ) (H : α → Matrix ι ι ℂ) (Δt : ℝ) :
    Matrix (ι × α) (ι × α) ℂ :=
  ((totalWeight h * Δt / 2) ^ 2 / 2) •
    (adOp (extendedHamiltonian H) ^ 2) (secondOrderMk h H Δt 0)

/-- Tail remainder component `𝒥(P̃)` for `m ≥ 3` (Appendix C.1, Eq. 552). -/
noncomputable def secondOrderJTail {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (h : α → ℝ) (H : α → Matrix ι ι ℂ) (Δt : ℝ) :
    Matrix (ι × α) (ι × α) ℂ :=
  adRemainder (extendedHamiltonian H) (totalWeight h * Δt / 2) 2
    (extendedReflection h *
      NormedSpace.exp ((totalWeight h * Δt / 2) • adOp (extendedHamiltonian H)) (extendedProj h) *
      extendedReflection h)

/-! ### Helper: Rank-1 Compression of Any Operator Sandwiched by `P̃ = 1 ⊗ |φ⟩⟨φ|` -/

/-- Any composite operator sandwiched by `P̃ = 1 ⊗ |φ⟩⟨φ|` factors as `M ⊗ P` for a matrix `M`
on the target register. -/
private theorem extendedProj_mul_mul_extendedProj_eq_kronecker {ι α : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype α] (h : α → ℝ) (X : Matrix (ι × α) (ι × α) ℂ) :
    ∃ M : Matrix ι ι ℂ, extendedProj h * X * extendedProj h = M ⊗ₖ ancillaProj h := by
  let M : Matrix ι ι ℂ := Matrix.of fun i i' =>
    ∑ a : α, ∑ b : α, (Real.sqrt (prob h a) : ℂ) * X (i, a) (i', b) * (Real.sqrt (prob h b) : ℂ)
  refine ⟨M, ?_⟩
  ext ⟨i, c⟩ ⟨i', d⟩
  simp only [M, extendedProj_eq_kronecker, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, ancillaProj_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single i']
  · simp only [↓reduceIte, one_mul]
    calc ∑ b : α, (∑ x : ι, ∑ a : α,
              (if i = x then (1 : ℂ) else 0) *
                ((Real.sqrt (prob h c) : ℂ) * (Real.sqrt (prob h a) : ℂ)) * X (x, a) (i', b)) *
            ((Real.sqrt (prob h b) : ℂ) * (Real.sqrt (prob h d) : ℂ))
        = ∑ b : α, (∑ a : α,
              ((Real.sqrt (prob h c) : ℂ) * (Real.sqrt (prob h a) : ℂ)) * X (i, a) (i', b)) *
            ((Real.sqrt (prob h b) : ℂ) * (Real.sqrt (prob h d) : ℂ)) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          congr 1
          rw [Finset.sum_eq_single i]
          · simp
          · intro x _ hxi; simp [hxi.symm]
          · intro hi; exact absurd (Finset.mem_univ i) hi
      _ = ∑ b : α, ∑ a : α,
            ((Real.sqrt (prob h c) : ℂ) * (Real.sqrt (prob h a) : ℂ)) * X (i, a) (i', b) *
              ((Real.sqrt (prob h b) : ℂ) * (Real.sqrt (prob h d) : ℂ)) := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_mul _ _ _
      _ = ∑ a : α, ∑ b : α,
            ((Real.sqrt (prob h c) : ℂ) * (Real.sqrt (prob h a) : ℂ)) * X (i, a) (i', b) *
              ((Real.sqrt (prob h b) : ℂ) * (Real.sqrt (prob h d) : ℂ)) :=
          Finset.sum_comm
      _ = (∑ a : α, ∑ b : α,
              (Real.sqrt (prob h a) : ℂ) * X (i, a) (i', b) * (Real.sqrt (prob h b) : ℂ)) *
            ((Real.sqrt (prob h c) : ℂ) * (Real.sqrt (prob h d) : ℂ)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => by ring
  · intro x _ hxi'
    simp [hxi']
  · intro hi'; exact absurd (Finset.mem_univ i') hi'

/-! ### Appendix C.1: Second-Order Success Probability -/

/-- `secondOrderUnitary` is unitary. -/
theorem secondOrderUnitary_mem_unitaryGroup {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] {h : α → ℝ} (hh : ∀ j, 0 ≤ h j) (hlam : 0 < totalWeight h)
    {H : α → Matrix ι ι ℂ} (hH : ∀ j, (H j).IsHermitian) (Δt : ℝ) :
    secondOrderUnitary h H Δt ∈ Matrix.unitaryGroup (ι × α) ℂ := by
  have hU : selectUnitary h H (Δt / 2) ∈ Matrix.unitaryGroup (ι × α) ℂ :=
    selectUnitary_mem_unitaryGroup h hH (Δt / 2)
  have hR : extendedReflection (ι := ι) h ∈ Matrix.unitaryGroup (ι × α) ℂ :=
    extendedReflection_mem_unitaryGroup hh hlam
  exact (Matrix.unitaryGroup (ι × α) ℂ).mul_mem
    ((Matrix.unitaryGroup (ι × α) ℂ).mul_mem hU hR) hU

/-- `secondOrderStepSuccessProb` equals `‖P̃ Ũ(Δt/2) R̃ Ũ(Δt/2) P̃ (|ψ₀⟩ ⊗ |φ⟩)‖^2`. -/
theorem secondOrderStepSuccessProb_eq_norm_sq {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] {h : α → ℝ} (hh : ∀ j, 0 ≤ h j) (hlam : 0 < totalWeight h)
    (H : α → Matrix ι ι ℂ) (Δt : ℝ) (ψ₀ : EuclideanSpace ℂ ι) :
    secondOrderStepSuccessProb h H Δt ψ₀ =
      ‖Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) (secondOrderZenoStep h H Δt)
        (Cslib.Quantum.prodState ψ₀ (prepareState h))‖ ^ 2 := by
  have hP := isOrthogonalProj_extendedProj (ι := ι) hh hlam
  set v := Cslib.Quantum.prodState ψ₀ (prepareState h)
  have hPv : Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) (extendedProj h) v = v :=
    extendedProj_toEuclideanCLM_prodState hh hlam ψ₀
  have hAv : Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) (secondOrderZenoStep h H Δt) v =
      Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ)
        (extendedProj h * secondOrderUnitary h H Δt) v := by
    rw [secondOrderZenoStep, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      hPv]
  rw [hAv]
  have hnorm : (‖Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ)
      (extendedProj h * secondOrderUnitary h H Δt) v‖ ^ 2 : ℝ) =
      (inner ℂ (Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ)
          (extendedProj h * secondOrderUnitary h H Δt) v)
        (Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ)
          (extendedProj h * secondOrderUnitary h H Δt) v)).re :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  rw [hnorm]
  have hadj := ContinuousLinearMap.adjoint_inner_right
    (Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) (extendedProj h * secondOrderUnitary h H Δt)) v
    (Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) (extendedProj h * secondOrderUnitary h H Δt) v)
  have hmat : (extendedProj h * secondOrderUnitary h H Δt)ᴴ *
      (extendedProj h * secondOrderUnitary h H Δt) =
      (secondOrderUnitary h H Δt)ᴴ * extendedProj h * secondOrderUnitary h H Δt := by
    rw [Matrix.conjTranspose_mul, hP.isHermitian.eq, Matrix.mul_assoc (secondOrderUnitary h H Δt)ᴴ,
      ← Matrix.mul_assoc (extendedProj h) (extendedProj h), hP.mul_self, Matrix.mul_assoc]
  rw [← hadj, adjoint_toEuclideanCLM, secondOrderStepSuccessProb]
  congr 2
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul, hmat]

/-- `secondOrderStepSuccessProb` lies in `[0, 1]` for any unit target state `ψ₀`. -/
theorem secondOrderStepSuccessProb_mem_Icc {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] {h : α → ℝ} (hh : ∀ j, 0 ≤ h j) (hlam : 0 < totalWeight h)
    {H : α → Matrix ι ι ℂ} (hH : ∀ j, (H j).IsHermitian) (Δt : ℝ)
    {ψ₀ : EuclideanSpace ℂ ι} (hψ₀ : ‖ψ₀‖ = 1) :
    0 ≤ secondOrderStepSuccessProb h H Δt ψ₀ ∧ secondOrderStepSuccessProb h H Δt ψ₀ ≤ 1 := by
  rw [secondOrderStepSuccessProb_eq_norm_sq hh hlam H Δt ψ₀]
  refine ⟨sq_nonneg _, ?_⟩
  have hP := isOrthogonalProj_extendedProj (ι := ι) hh hlam
  have hW_norm : ‖secondOrderUnitary h H Δt‖ ≤ 1 :=
    norm_le_one_of_mem_unitaryGroup (secondOrderUnitary_mem_unitaryGroup hh hlam hH Δt)
  have hA_norm : ‖secondOrderZenoStep h H Δt‖ ≤ 1 := by
    rw [secondOrderZenoStep]
    calc ‖extendedProj h * secondOrderUnitary h H Δt * extendedProj h‖
        ≤ ‖extendedProj h * secondOrderUnitary h H Δt‖ * ‖extendedProj h‖ :=
          Matrix.l2_opNorm_mul _ _
      _ ≤ (‖extendedProj h‖ * ‖secondOrderUnitary h H Δt‖) * ‖extendedProj h‖ := by
          gcongr; exact Matrix.l2_opNorm_mul _ _
      _ ≤ (1 * 1) * 1 := by gcongr <;> exact hP.norm_le_one
      _ = 1 := by ring
  have hv_norm : ‖Cslib.Quantum.prodState ψ₀ (prepareState h)‖ = 1 := by
    rw [Cslib.Quantum.norm_prodState, hψ₀, norm_prepareState hh hlam, mul_one]
  have hle : ‖Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) (secondOrderZenoStep h H Δt)
      (Cslib.Quantum.prodState ψ₀ (prepareState h))‖ ≤ 1 := by
    calc _ ≤ ‖Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) (secondOrderZenoStep h H Δt)‖ *
          ‖Cslib.Quantum.prodState ψ₀ (prepareState h)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * 1 := by
          rw [Matrix.l2_opNorm_toEuclideanCLM, hv_norm]
          exact mul_le_mul_of_nonneg_right hA_norm zero_le_one
      _ = 1 := one_mul 1
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) (secondOrderZenoStep h H Δt)
    (Cslib.Quantum.prodState ψ₀ (prepareState h)))]

/-- Bound on `‖ℳ_k(P̃)‖ ≤ (λ |Δt|)^{k+1} / (k+1)!` (Appendix C.1, Eq. `eq:b117`). -/
theorem norm_secondOrderMk_le {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] {h : α → ℝ} (hh : ∀ j, 0 ≤ h j) (hlam : 0 < totalWeight h)
    {H : α → Matrix ι ι ℂ} (hH : ∀ j, (H j).IsHermitian) (hnorm : ∀ j, ‖H j‖ ≤ 1)
    (Δt : ℝ) (k : ℕ) :
    ‖secondOrderMk h H Δt k‖ ≤ (totalWeight h * |Δt|) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  have hR := extendedReflection_mem_unitaryGroup (ι := ι) hh hlam
  have hP := isOrthogonalProj_extendedProj (ι := ι) hh hlam
  have hHtilde_herm := extendedHamiltonian_isHermitian hH
  have hHtilde_norm := l2_opNorm_extendedHamiltonian_le hnorm
  rw [secondOrderMk, norm_mul_unitary_right hR, norm_mul_unitary_left hR, adRemainder]
  have hbd := norm_exp_smul_apply_sub_taylorSum_le
    (adOp (extendedHamiltonian H)) (extendedProj h) (totalWeight h * Δt / 2) k
    (M := (2 : ℝ) ^ (k + 1)) (fun s _ => by
      have hrho : ‖NormedSpace.exp (s • adOp (extendedHamiltonian H)) (extendedProj h)‖ ≤ 1 := by
        rw [exp_smul_adOp_apply,
          norm_mul_unitary_right (exp_neg_I_smul_mem_unitaryGroup hHtilde_herm s),
          norm_mul_unitary_left (exp_I_smul_mem_unitaryGroup hHtilde_herm s)]
        exact hP.norm_le_one
      calc ‖(adOp (extendedHamiltonian H) ^ (k + 1))
              (NormedSpace.exp (s • adOp (extendedHamiltonian H)) (extendedProj h))‖
          ≤ (2 * ‖extendedHamiltonian H‖) ^ (k + 1) *
              ‖NormedSpace.exp (s • adOp (extendedHamiltonian H)) (extendedProj h)‖ :=
            norm_adOp_pow_apply_le _ _ (k + 1)
        _ ≤ (2 * 1) ^ (k + 1) * 1 := by gcongr
        _ = (2 : ℝ) ^ (k + 1) := by ring)
  refine hbd.trans_eq ?_
  have habs : |totalWeight h * Δt / 2| = totalWeight h * |Δt| / 2 := by
    rw [abs_div, abs_mul, abs_of_pos hlam, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [habs, div_pow, div_mul_eq_mul_div, div_mul_cancel₀ _ (by positivity)]

/-- Bound `‖𝕁₀(P̃)‖ ≤ (λ |Δt|)^3 / 6` (Appendix C.1, Eq. 526). -/
theorem norm_secondOrderJ0_le {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] {h : α → ℝ} (hh : ∀ j, 0 ≤ h j) (hlam : 0 < totalWeight h)
    {H : α → Matrix ι ι ℂ} (hH : ∀ j, (H j).IsHermitian) (hnorm : ∀ j, ‖H j‖ ≤ 1) (Δt : ℝ) :
    ‖secondOrderJ0 h H Δt‖ ≤ (totalWeight h * |Δt|) ^ 3 / 6 := by
  simpa [secondOrderJ0, Nat.factorial] using norm_secondOrderMk_le hh hlam hH hnorm Δt 2

/-- Bound `‖𝕁₁(P̃)‖ ≤ (λ |Δt|)^3 / 2` (Appendix C.1, Eq. 540). -/
theorem norm_secondOrderJ1_le {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] {h : α → ℝ} (hh : ∀ j, 0 ≤ h j) (hlam : 0 < totalWeight h)
    {H : α → Matrix ι ι ℂ} (hH : ∀ j, (H j).IsHermitian) (hnorm : ∀ j, ‖H j‖ ≤ 1) (Δt : ℝ) :
    ‖secondOrderJ1 h H Δt‖ ≤ (totalWeight h * |Δt|) ^ 3 / 2 := by
  have hHtilde_norm := l2_opNorm_extendedHamiltonian_le hnorm
  have hM1 := norm_secondOrderMk_le hh hlam hH hnorm Δt 1
  simp only [Nat.factorial] at hM1
  rw [secondOrderJ1, norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hlam,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc totalWeight h * |Δt| / 2 * ‖adOp (extendedHamiltonian H) (secondOrderMk h H Δt 1)‖
      ≤ totalWeight h * |Δt| / 2 * (2 * ‖extendedHamiltonian H‖ * ‖secondOrderMk h H Δt 1‖) := by
        gcongr; exact norm_adOp_apply_le _ _
    _ ≤ totalWeight h * |Δt| / 2 * (2 * 1 * ((totalWeight h * |Δt|) ^ 2 / 2)) := by
        gcongr; simpa using hM1
    _ = (totalWeight h * |Δt|) ^ 3 / 2 := by ring

/-- Bound `‖𝕁₂(P̃)‖ ≤ (λ |Δt|)^3 / 2` (Appendix C.1, Eq. 548). -/
theorem norm_secondOrderJ2_le {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] {h : α → ℝ} (hh : ∀ j, 0 ≤ h j) (hlam : 0 < totalWeight h)
    {H : α → Matrix ι ι ℂ} (hH : ∀ j, (H j).IsHermitian) (hnorm : ∀ j, ‖H j‖ ≤ 1) (Δt : ℝ) :
    ‖secondOrderJ2 h H Δt‖ ≤ (totalWeight h * |Δt|) ^ 3 / 2 := by
  have hHtilde_norm := l2_opNorm_extendedHamiltonian_le hnorm
  have hM0 := norm_secondOrderMk_le hh hlam hH hnorm Δt 0
  simp only [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one] at hM0
  rw [secondOrderJ2, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (totalWeight h * Δt / 2) ^ 2 / 2)]
  calc (totalWeight h * Δt / 2) ^ 2 / 2 *
          ‖(adOp (extendedHamiltonian H) ^ 2) (secondOrderMk h H Δt 0)‖
      ≤ (totalWeight h * Δt / 2) ^ 2 / 2 *
          ((2 * ‖extendedHamiltonian H‖) ^ 2 * ‖secondOrderMk h H Δt 0‖) := by
        gcongr; exact norm_adOp_pow_apply_le _ _ 2
    _ ≤ (totalWeight h * |Δt| / 2) ^ 2 / 2 * ((2 * 1) ^ 2 * (totalWeight h * |Δt|)) := by
        have hsq : (totalWeight h * Δt / 2) ^ 2 = (totalWeight h * |Δt| / 2) ^ 2 := by
          rw [div_pow, div_pow, mul_pow, mul_pow, sq_abs]
        rw [hsq]
        gcongr
    _ = (totalWeight h * |Δt|) ^ 3 / 2 := by ring

/-- Bound `‖𝒥(P̃)‖ ≤ (λ |Δt|)^3 / 6` (Appendix C.1, Eq. 567). -/
theorem norm_secondOrderJTail_le {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] {h : α → ℝ} (hh : ∀ j, 0 ≤ h j) (hlam : 0 < totalWeight h)
    {H : α → Matrix ι ι ℂ} (hH : ∀ j, (H j).IsHermitian) (hnorm : ∀ j, ‖H j‖ ≤ 1) (Δt : ℝ) :
    ‖secondOrderJTail h H Δt‖ ≤ (totalWeight h * |Δt|) ^ 3 / 6 := by
  have hR := extendedReflection_mem_unitaryGroup (ι := ι) hh hlam
  have hP := isOrthogonalProj_extendedProj (ι := ι) hh hlam
  have hHtilde_herm := extendedHamiltonian_isHermitian hH
  have hHtilde_norm := l2_opNorm_extendedHamiltonian_le hnorm
  set ρtilde := extendedReflection h *
    NormedSpace.exp ((totalWeight h * Δt / 2) • adOp (extendedHamiltonian H)) (extendedProj h) *
    extendedReflection h
  have hrho_norm : ‖ρtilde‖ ≤ 1 := by
    rw [show ρtilde = extendedReflection h *
        NormedSpace.exp ((totalWeight h * Δt / 2) • adOp (extendedHamiltonian H)) (extendedProj h) *
        extendedReflection h from rfl,
      norm_mul_unitary_right hR, norm_mul_unitary_left hR, exp_smul_adOp_apply,
      norm_mul_unitary_right (exp_neg_I_smul_mem_unitaryGroup hHtilde_herm _),
      norm_mul_unitary_left (exp_I_smul_mem_unitaryGroup hHtilde_herm _)]
    exact hP.norm_le_one
  rw [secondOrderJTail, adRemainder]
  have hbd := norm_exp_smul_apply_sub_taylorSum_le
    (adOp (extendedHamiltonian H)) ρtilde (totalWeight h * Δt / 2) 2 (M := 8) (fun s _ => by
      have hs_norm : ‖NormedSpace.exp (s • adOp (extendedHamiltonian H)) ρtilde‖ ≤ 1 := by
        rw [exp_smul_adOp_apply,
          norm_mul_unitary_right (exp_neg_I_smul_mem_unitaryGroup hHtilde_herm s),
          norm_mul_unitary_left (exp_I_smul_mem_unitaryGroup hHtilde_herm s)]
        exact hrho_norm
      calc ‖(adOp (extendedHamiltonian H) ^ 3)
              (NormedSpace.exp (s • adOp (extendedHamiltonian H)) ρtilde)‖
          ≤ (2 * ‖extendedHamiltonian H‖) ^ 3 *
              ‖NormedSpace.exp (s • adOp (extendedHamiltonian H)) ρtilde‖ :=
            norm_adOp_pow_apply_le _ _ 3
        _ ≤ (2 * 1) ^ 3 * 1 := by gcongr
        _ = 8 := by norm_num)
  refine hbd.trans_eq ?_
  have habs : |totalWeight h * Δt / 2| = totalWeight h * |Δt| / 2 := by
    rw [abs_div, abs_mul, abs_of_pos hlam, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [habs]
  norm_num [Nat.factorial]
  ring

/-- Algebraic cancellation of orders 0, 1, and 2 in the second-order success probability expansion
(Appendix C.1, lines 468–483). -/
private theorem secondOrder_lowOrders_cancel {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] {h : α → ℝ} (hh : ∀ j, 0 ≤ h j) (hlam : 0 < totalWeight h)
    (H : α → Matrix ι ι ℂ) :
    let P := extendedProj (ι := ι) h
    let R := extendedReflection (ι := ι) h
    let D := adOp (extendedHamiltonian H)
    P * (R * P * R) * P = P ∧
      P * (D (R * P * R) + R * D P * R) * P = 0 ∧
      P * ((D ^ 2) (R * P * R) + (2 : ℝ) • D (R * D P * R) + R * (D ^ 2) P * R) * P = 0 := by
  intro P R D
  have hP2 : P * P = P := (isOrthogonalProj_extendedProj (ι := ι) hh hlam).mul_self
  have hPR : P * R = P := extendedProj_mul_extendedReflection hh hlam
  have hRP : R * P = P := extendedReflection_mul_extendedProj hh hlam
  have hR2P : R * P * R = P := by rw [hRP, hPR]
  have hR_def : R = (2 : ℂ) • P - 1 := extendedReflection_eq_two_mul_sub_one h
  set Ht := extendedHamiltonian H
  -- Order 0
  have hord0 : P * (R * P * R) * P = P := by rw [hR2P, hP2, hP2]
  -- Order 1
  have hord1 : P * (D (R * P * R) + R * D P * R) * P = 0 := by
    rw [hR2P, mul_add, add_mul]
    have hRDR : P * (R * D P * R) * P = P * D P * P := by
      calc P * (R * D P * R) * P = (P * R) * D P * (R * P) := by simp only [Matrix.mul_assoc]
        _ = P * D P * P := by rw [hPR, hRP]
    have hPDP : P * D P * P = 0 := by
      simp only [D, adOp_apply, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul,
        Matrix.mul_assoc, hP2, ← Matrix.mul_assoc P P, sub_self, smul_zero]
    rw [hRDR, hPDP, add_zero]
  -- Order 2
  have hord2 : P * ((D ^ 2) (R * P * R) + (2 : ℝ) • D (R * D P * R) + R * (D ^ 2) P * R) * P =
      0 := by
    rw [hR2P]
    have hD2_apply : ∀ X : Matrix (ι × α) (ι × α) ℂ,
        (D ^ 2) X = -(Ht * Ht * X - (2 : ℂ) • (Ht * X * Ht) + X * Ht * Ht) := by
      intro X
      rw [sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, adOp_apply, adOp_apply,
        Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul]
      congr 1
      simp only [mul_sub, sub_mul, Matrix.mul_assoc, two_smul]
      abel
    have hDRD : D (R * D P * R) =
        -(Ht * R * (Ht * P - P * Ht) * R - R * (Ht * P - P * Ht) * R * Ht) := by
      rw [adOp_apply, adOp_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, ← smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul]
      simp only [Matrix.mul_assoc]
      rfl
    have hP_D2P_P : P * (D ^ 2) P * P =
        -((2 : ℂ) • (P * Ht * Ht * P) - (2 : ℂ) • (P * Ht * P * Ht * P)) := by
      rw [hD2_apply P]
      simp only [Matrix.mul_neg, Matrix.neg_mul, mul_add, add_mul, mul_sub, sub_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hP2]
      have h2 : P * (P * (Ht * (Ht * P))) = P * (Ht * (Ht * P)) := by
        rw [← Matrix.mul_assoc P P, hP2]
      rw [h2]
      module
    have hP_DRD_P : P * D (R * D P * R) * P =
        -(2 : ℂ) • (P * Ht * P * Ht * P - P * Ht * Ht * P) := by
      rw [hDRD, Matrix.mul_neg, Matrix.neg_mul, mul_sub, sub_mul]
      have ht1 : P * (Ht * R * (Ht * P - P * Ht) * R) * P =
          P * Ht * P * Ht * P - P * Ht * Ht * P := by
        have hstep : P * (Ht * R * (Ht * P - P * Ht) * R) * P =
            P * Ht * R * (Ht * P - P * Ht) * (R * P) := by simp only [Matrix.mul_assoc]
        rw [hstep, hRP, hR_def]
        simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
          Matrix.mul_assoc, hP2]
        have h2 : P * (Ht * (P * (P * (Ht * P)))) = P * (Ht * (P * (Ht * P))) := by
          rw [← Matrix.mul_assoc P P, hP2]
        rw [h2]
        module
      have ht2 : P * (R * (Ht * P - P * Ht) * R * Ht) * P =
          P * Ht * Ht * P - P * Ht * P * Ht * P := by
        have hstep : P * (R * (Ht * P - P * Ht) * R * Ht) * P =
            (P * R) * (Ht * P - P * Ht) * R * (Ht * P) := by simp only [Matrix.mul_assoc]
        rw [hstep, hPR, hR_def]
        simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
          Matrix.mul_assoc]
        have h2a : P * (Ht * (P * (P * (Ht * P)))) = P * (Ht * (P * (Ht * P))) := by
          rw [← Matrix.mul_assoc P P, hP2]
        have h2b : P * (P * (Ht * (P * (Ht * P)))) = P * (Ht * (P * (Ht * P))) := by
          rw [← Matrix.mul_assoc P P, hP2]
        have h2c : P * (P * (Ht * (Ht * P))) = P * (Ht * (Ht * P)) := by
          rw [← Matrix.mul_assoc P P, hP2]
        rw [h2a, h2b, h2c]
        module
      rw [ht1, ht2]
      module
    have hP_RD2PR_P : P * (R * (D ^ 2) P * R) * P = P * (D ^ 2) P * P := by
      calc P * (R * (D ^ 2) P * R) * P = (P * R) * (D ^ 2) P * (R * P) := by
            simp only [Matrix.mul_assoc]
        _ = P * (D ^ 2) P * P := by rw [hPR, hRP]
    have hreal2 : (2 : ℝ) • D (R * D P * R) = (2 : ℂ) • D (R * D P * R) := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]; norm_num
    simp only [mul_add, add_mul, hP_RD2PR_P, hreal2, Matrix.mul_smul, Matrix.smul_mul,
      hP_D2P_P, hP_DRD_P]
    module
  exact ⟨hord0, hord1, hord2⟩

/-- Exact operator decomposition for the second-order success probability (Appendix C.1,
Eqs. 488–503): `P̃ (W₂† P̃ W₂) P̃ = P̃ + P̃ (𝕁₀ + 𝕁₁ + 𝕁₂ + 𝒥) P̃`. -/
private theorem secondOrder_conj_proj_decomp {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] {h : α → ℝ} (hh : ∀ j, 0 ≤ h j) (hlam : 0 < totalWeight h)
    {H : α → Matrix ι ι ℂ} (hH : ∀ j, (H j).IsHermitian) (Δt : ℝ) :
    extendedProj h * ((secondOrderUnitary h H Δt)ᴴ * extendedProj h * secondOrderUnitary h H Δt) *
        extendedProj h =
      extendedProj h +
        extendedProj h *
          (secondOrderJ0 h H Δt + secondOrderJ1 h H Δt + secondOrderJ2 h H Δt +
            secondOrderJTail h H Δt) *
          extendedProj h := by
  set P := extendedProj (ι := ι) h
  set R := extendedReflection (ι := ι) h
  set Ht := extendedHamiltonian H
  set D := adOp Ht
  set s : ℝ := totalWeight h * Δt / 2
  have hHt_herm := extendedHamiltonian_isHermitian hH
  have hR_herm := extendedReflection_isHermitian (ι := ι) hh hlam
  -- Rewrite `W₂† P̃ W₂ = exp (s • D) (R * exp (s • D) P * R)`.
  have hW_conj : (secondOrderUnitary h H Δt)ᴴ * P * secondOrderUnitary h H Δt =
      NormedSpace.exp (s • D) (R * NormedSpace.exp (s • D) P * R) := by
    have hs : totalWeight h * (Δt / 2) = s := by simp [s]; ring
    rw [secondOrderUnitary, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hR_herm.eq,
      selectUnitary_eq_exp, hs, conjTranspose_exp_neg_I_smul hHt_herm s]
    simp only [exp_smul_adOp_apply, D, Matrix.mul_assoc]
    rfl
  -- Exact algebraic expansion of `exp (s • D) (R * exp (s • D) P * R)`.
  let C : Matrix (ι × α) (ι × α) ℂ → Matrix (ι × α) (ι × α) ℂ := fun Y => R * Y * R
  have hC_add : ∀ X Y, C (X + Y) = C X + C Y := fun X Y => by simp [C, mul_add, add_mul]
  have hC_smul : ∀ (r : ℝ) X, C (r • X) = r • C X := fun r X => by simp [C]
  have hexp_split : ∀ (k : ℕ) (X : Matrix (ι × α) (ι × α) ℂ),
      NormedSpace.exp (s • D) X =
        ∑ j ∈ Finset.range (k + 1), ((s ^ j / (j.factorial : ℝ)) • (D ^ j) X) +
          adRemainder Ht s k X := fun k X => by
    simp [adRemainder, D]
  have hexp2 : NormedSpace.exp (s • D) (C (NormedSpace.exp (s • D) P)) =
      C P + s • (D (C P) + C (D P)) +
        (s ^ 2 / 2) • ((D ^ 2) (C P) + (2 : ℝ) • D (C (D P)) + C ((D ^ 2) P)) +
        (secondOrderJ0 h H Δt + secondOrderJ1 h H Δt + secondOrderJ2 h H Δt +
          secondOrderJTail h H Δt) := by
    rw [hexp_split 2 (C (NormedSpace.exp (s • D) P))]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
      div_one, one_smul, one_apply_eq_self]
    -- Expand each of the three low-order `m = 0, 1, 2` terms using `hexp_split (2 - m) P`.
    have hm0 : C (NormedSpace.exp (s • D) P) =
        C P + s • C (D P) + (s ^ 2 / 2) • C ((D ^ 2) P) + secondOrderJ0 h H Δt := by
      rw [hexp_split 2 P]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
        div_one, one_smul, one_apply_eq_self, hC_add, hC_smul]
      rfl
    have hm1 : s • D (C (NormedSpace.exp (s • D) P)) =
        s • D (C P) + (s ^ 2) • D (C (D P)) + secondOrderJ1 h H Δt := by
      rw [hexp_split 1 P]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, one_smul, one_apply_eq_self,
        hC_add, hC_smul, map_add, ContinuousLinearMap.map_smul_of_tower, smul_add, smul_smul]
      rw [← sq]
      rfl
    have hm2 : (s ^ 2 / 2) • (D ^ 2) (C (NormedSpace.exp (s • D) P)) =
        (s ^ 2 / 2) • (D ^ 2) (C P) + secondOrderJ2 h H Δt := by
      rw [hexp_split 0 P]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, one_smul, one_apply_eq_self,
        hC_add, map_add, smul_add]
      rfl
    have htail : adRemainder Ht s 2 (C (NormedSpace.exp (s • D) P)) = secondOrderJTail h H Δt :=
      rfl
    rw [htail, hm2, hm1, hm0]
    simp only [smul_add, smul_smul]
    have h2s : s ^ 2 / 2 * 2 = s ^ 2 := by ring
    rw [h2s]
    abel
  rw [hW_conj, show R * NormedSpace.exp (s • D) P * R = C (NormedSpace.exp (s • D) P) from rfl,
    hexp2]
  obtain ⟨hord0, hord1, hord2⟩ := secondOrder_lowOrders_cancel (ι := ι) hh hlam H
  rw [mul_add, add_mul, mul_add, add_mul, mul_add, add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    show P * C P * P = P from hord0,
    show P * (D (C P) + C (D P)) * P = 0 from hord1,
    show P * ((D ^ 2) (C P) + (2 : ℝ) • D (C (D P)) + C ((D ^ 2) P)) * P = 0 from hord2]
  simp only [smul_zero, add_zero]

/-- Second-order single-step success probability lower bound (Appendix C.1, Eq. 572):
`p_{succ,0}^{(2)}(Δt) ≥ 1 - (4/3) (λ |Δt|)^3`. -/
theorem secondOrderStepSuccessProb_ge_of_step {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] {h : α → ℝ} (hh : ∀ j, 0 ≤ h j) (hlam : 0 < totalWeight h)
    {H : α → Matrix ι ι ℂ} (hH : ∀ j, (H j).IsHermitian) (hnorm : ∀ j, ‖H j‖ ≤ 1)
    (Δt : ℝ) {ψ₀ : EuclideanSpace ℂ ι} (hψ₀ : ‖ψ₀‖ = 1) :
    1 - (4 / 3 : ℝ) * (totalWeight h * |Δt|) ^ 3 ≤ secondOrderStepSuccessProb h H Δt ψ₀ := by
  set v := Cslib.Quantum.prodState ψ₀ (prepareState h)
  have hv : ‖v‖ = 1 := by
    rw [Cslib.Quantum.norm_prodState, hψ₀, norm_prepareState hh hlam, mul_one]
  have hP := isOrthogonalProj_extendedProj (ι := ι) hh hlam
  have hPv : Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) (extendedProj h) v = v :=
    extendedProj_toEuclideanCLM_prodState hh hlam ψ₀
  have hP_adj : ContinuousLinearMap.adjoint
      (Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) (extendedProj h)) =
      Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) (extendedProj h) := by
    rw [adjoint_toEuclideanCLM, hP.isHermitian.eq]
  have hsand : ∀ A : Matrix (ι × α) (ι × α) ℂ,
      inner ℂ v (Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ)
        (extendedProj h * A * extendedProj h) v) =
      inner ℂ v (Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) A v) := by
    intro A
    simp only [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hPv]
    rw [← hP_adj, ContinuousLinearMap.adjoint_inner_right, hPv]
  set J := secondOrderJ0 h H Δt + secondOrderJ1 h H Δt + secondOrderJ2 h H Δt +
    secondOrderJTail h H Δt
  have hdiff : secondOrderStepSuccessProb h H Δt ψ₀ - 1 =
      (inner ℂ v (Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) J v)).re := by
    rw [secondOrderStepSuccessProb, ← hsand, secondOrder_conj_proj_decomp hh hlam hH Δt,
      map_add, add_apply, inner_add_right, hsand,
      hPv, inner_self_eq_norm_sq_to_K, hv]
    simp only [RCLike.ofReal_one, one_pow, Complex.add_re, Complex.one_re, add_sub_cancel_left]
    rfl
  have hJ_norm : ‖J‖ ≤ (4 / 3 : ℝ) * (totalWeight h * |Δt|) ^ 3 := by
    have h0 := norm_secondOrderJ0_le hh hlam hH hnorm Δt
    have h1 := norm_secondOrderJ1_le hh hlam hH hnorm Δt
    have h2 := norm_secondOrderJ2_le hh hlam hH hnorm Δt
    have h3 := norm_secondOrderJTail_le hh hlam hH hnorm Δt
    have htri : ‖J‖ ≤ ‖secondOrderJ0 h H Δt‖ + ‖secondOrderJ1 h H Δt‖ +
        ‖secondOrderJ2 h H Δt‖ + ‖secondOrderJTail h H Δt‖ := by
      calc ‖J‖ ≤ ‖secondOrderJ0 h H Δt + secondOrderJ1 h H Δt + secondOrderJ2 h H Δt‖ +
              ‖secondOrderJTail h H Δt‖ := norm_add_le _ _
        _ ≤ (‖secondOrderJ0 h H Δt + secondOrderJ1 h H Δt‖ + ‖secondOrderJ2 h H Δt‖) +
              ‖secondOrderJTail h H Δt‖ := by gcongr; exact norm_add_le _ _
        _ ≤ (‖secondOrderJ0 h H Δt‖ + ‖secondOrderJ1 h H Δt‖ + ‖secondOrderJ2 h H Δt‖) +
              ‖secondOrderJTail h H Δt‖ := by gcongr; exact norm_add_le _ _
    linarith
  have habs : |secondOrderStepSuccessProb h H Δt ψ₀ - 1| ≤
      (4 / 3 : ℝ) * (totalWeight h * |Δt|) ^ 3 := by
    rw [hdiff]
    exact (abs_re_inner_toEuclideanCLM_le J hv).trans hJ_norm
  linarith [(abs_le.mp habs).1]

/-- Total second-order success probability lower bound (Section 2, line 183; Appendix C.1, Eq. 576):
`p_{succ}^{(2)} = (p_{succ,0}^{(2)})^N ≥ 1 - 4 λ^3 t^3 / (3 N^2)` for `t ≥ 0` and `N ≥ 1`. -/
theorem secondOrder_successProb_pow_ge {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] {h : α → ℝ} (hh : ∀ j, 0 ≤ h j) (hlam : 0 < totalWeight h)
    {H : α → Matrix ι ι ℂ} (hH : ∀ j, (H j).IsHermitian) (hnorm : ∀ j, ‖H j‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) {N : ℕ} (hN : 0 < N) {ψ₀ : EuclideanSpace ℂ ι} (hψ₀ : ‖ψ₀‖ = 1) :
    1 - 4 * totalWeight h ^ 3 * t ^ 3 / (3 * (N : ℝ) ^ 2) ≤
      (secondOrderStepSuccessProb h H (t / (N : ℝ)) ψ₀) ^ N := by
  have hmem := secondOrderStepSuccessProb_mem_Icc hh hlam hH (t / (N : ℝ)) hψ₀
  have h0 := secondOrderStepSuccessProb_ge_of_step hh hlam hH hnorm (t / (N : ℝ)) hψ₀
  have hbern := one_sub_mul_le_pow hmem.1 hmem.2 N
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  rw [abs_of_nonneg (div_nonneg ht hNpos.le)] at h0
  have hfail : (N : ℝ) * (1 - secondOrderStepSuccessProb h H (t / (N : ℝ)) ψ₀) ≤
      4 * totalWeight h ^ 3 * t ^ 3 / (3 * (N : ℝ) ^ 2) := by
    calc (N : ℝ) * (1 - secondOrderStepSuccessProb h H (t / (N : ℝ)) ψ₀)
        ≤ (N : ℝ) * ((4 / 3 : ℝ) * (totalWeight h * (t / (N : ℝ))) ^ 3) := by gcongr; linarith
      _ = 4 * totalWeight h ^ 3 * t ^ 3 / (3 * (N : ℝ) ^ 2) := by field_simp [hNne]
  linarith

/-- Actual `N`-step projective survival probability lower bound for the second-order Zeno sequence:
`‖(P̃ Ũ(Δt/2) R̃ Ũ(Δt/2) P̃)^N (|ψ₀⟩ ⊗ |φ⟩)‖^2 ≥ 1 - 4 λ^3 t^3 / (3 N^2)`. -/
theorem secondOrder_multiStepSuccessProb_ge {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] {h : α → ℝ} (hh : ∀ j, 0 ≤ h j) (hlam : 0 < totalWeight h)
    {H : α → Matrix ι ι ℂ} (hH : ∀ j, (H j).IsHermitian) (hnorm : ∀ j, ‖H j‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) {N : ℕ} (hN : 0 < N) {ψ₀ : EuclideanSpace ℂ ι} (hψ₀ : ‖ψ₀‖ = 1) :
    1 - 4 * totalWeight h ^ 3 * t ^ 3 / (3 * (N : ℝ) ^ 2) ≤
      ‖Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ)
        ((secondOrderZenoStep h H (t / (N : ℝ))) ^ N)
        (Cslib.Quantum.prodState ψ₀ (prepareState h))‖ ^ 2 := by
  set Δt : ℝ := t / (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hΔt : 0 ≤ Δt := div_nonneg ht hNpos.le
  obtain ⟨M, hM⟩ := extendedProj_mul_mul_extendedProj_eq_kronecker h (secondOrderUnitary h H Δt)
  have hstep_eq : secondOrderZenoStep h H Δt = M ⊗ₖ ancillaProj h := hM
  have hstep_pow : ∀ k : ℕ, 0 < k →
      (secondOrderZenoStep h H Δt) ^ k = (M ^ k) ⊗ₖ ancillaProj h := by
    intro k hk
    cases k with
    | zero => omega
    | succ m =>
      clear hk
      induction m with
      | zero => simpa using hstep_eq
      | succ m ih =>
        rw [pow_succ, ih, hstep_eq, ← Matrix.mul_kronecker_mul,
          (isOrthogonalProj_ancillaProj hh hlam).mul_self, ← pow_succ]
  have hM_step : ∀ ψ : EuclideanSpace ℂ ι,
      (1 - (4 / 3 : ℝ) * (totalWeight h * Δt) ^ 3) * ‖ψ‖ ^ 2 ≤
        ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M ψ‖ ^ 2 := by
    intro ψ
    by_cases hψ : ψ = 0
    · simp [hψ]
    · have hnorm_pos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ
      let u : EuclideanSpace ℂ ι := ((‖ψ‖⁻¹ : ℝ) : ℂ) • ψ
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
          inv_mul_cancel₀ hnorm_pos.ne']
      have hsingle := secondOrderStepSuccessProb_ge_of_step hh hlam hH hnorm Δt hu
      rw [abs_of_nonneg hΔt, secondOrderStepSuccessProb_eq_norm_sq hh hlam H Δt u,
        hstep_eq] at hsingle
      have hvec : Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) (M ⊗ₖ ancillaProj h)
          (Cslib.Quantum.prodState u (prepareState h)) =
          Cslib.Quantum.prodState (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M u)
            (prepareState h) := by
        ext p
        rw [Matrix.ofLp_toEuclideanCLM, Cslib.Quantum.kronecker_mulVec_prodState,
          ancillaProj_mulVec_prepareState hh hlam, Cslib.Quantum.prodState_apply,
          Matrix.ofLp_toEuclideanCLM]
      rw [hvec, Cslib.Quantum.norm_prodState, norm_prepareState hh hlam, mul_one] at hsingle
      have hscale : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M u‖ ^ 2 =
          ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M ψ‖ ^ 2 / ‖ψ‖ ^ 2 := by
        simp only [u, map_smul, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le), mul_pow, inv_pow, div_eq_inv_mul]
      rw [hscale, le_div_iff₀ (sq_pos_of_pos hnorm_pos)] at hsingle
      exact hsingle
  set c : ℝ := max 0 (1 - (4 / 3 : ℝ) * (totalWeight h * Δt) ^ 3)
  have hc0 : 0 ≤ c := le_max_left _ _
  have hc1 : c ≤ 1 := max_le zero_le_one (by
    have : 0 ≤ (4 / 3 : ℝ) * (totalWeight h * Δt) ^ 3 := by positivity
    linarith)
  have hind : ∀ k : ℕ, c ^ k * ‖ψ₀‖ ^ 2 ≤
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (M ^ k) ψ₀‖ ^ 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' M k, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      have hstep_c : c * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (M ^ k) ψ₀‖ ^ 2 ≤
          ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M
            (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (M ^ k) ψ₀)‖ ^ 2 := by
        rcases le_or_gt (1 - (4 / 3 : ℝ) * (totalWeight h * Δt) ^ 3) 0 with hneg | hpos
        · rw [show c = 0 from max_eq_left hneg, zero_mul]; exact sq_nonneg _
        · rw [show c = 1 - (4 / 3 : ℝ) * (totalWeight h * Δt) ^ 3 from max_eq_right hpos.le]
          exact hM_step _
      calc c ^ (k + 1) * ‖ψ₀‖ ^ 2 = c * (c ^ k * ‖ψ₀‖ ^ 2) := by rw [pow_succ']; ring
        _ ≤ c * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (M ^ k) ψ₀‖ ^ 2 :=
            mul_le_mul_of_nonneg_left ih hc0
        _ ≤ _ := hstep_c
  rw [hstep_pow N hN]
  have hvecN : Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ) ((M ^ N) ⊗ₖ ancillaProj h)
      (Cslib.Quantum.prodState ψ₀ (prepareState h)) =
      Cslib.Quantum.prodState (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (M ^ N) ψ₀)
        (prepareState h) := by
    ext p
    rw [Matrix.ofLp_toEuclideanCLM, Cslib.Quantum.kronecker_mulVec_prodState,
      ancillaProj_mulVec_prepareState hh hlam, Cslib.Quantum.prodState_apply,
      Matrix.ofLp_toEuclideanCLM]
  rw [hvecN, Cslib.Quantum.norm_prodState, norm_prepareState hh hlam, mul_one]
  calc 1 - 4 * totalWeight h ^ 3 * t ^ 3 / (3 * (N : ℝ) ^ 2)
      = 1 - (N : ℝ) * ((4 / 3 : ℝ) * (totalWeight h * Δt) ^ 3) := by
        simp only [Δt]; field_simp [hNne]
    _ ≤ 1 - (N : ℝ) * (1 - c) := by
        have hle : 1 - c ≤ (4 / 3 : ℝ) * (totalWeight h * Δt) ^ 3 := by
          have : 1 - (4 / 3 : ℝ) * (totalWeight h * Δt) ^ 3 ≤ c := le_max_right _ _
          linarith
        nlinarith
    _ ≤ c ^ N := one_sub_mul_le_pow hc0 hc1 N
    _ = c ^ N * ‖ψ₀‖ ^ 2 := by rw [hψ₀, one_pow, mul_one]
    _ ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (M ^ N) ψ₀‖ ^ 2 := hind N

/-! ### Appendix C.2: Second-Order Gate Error Bound and Quadratic Scaling -/

/-- Zeroth, first, and second-order matching of `P̃ exp((λ Δt / 2) ac_{H̃})(R̃) P̃` with
`e^{-i H Δt} ⊗ P` (Appendix C.2, Eqs. `0 order`, `1 order`, `2 order`, lines 597–610). -/
theorem secondOrder_ac_taylor_terms {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] {h : α → ℝ} (hh : ∀ j, 0 ≤ h j) (hlam : 0 < totalWeight h)
    (H : α → Matrix ι ι ℂ) (Δt : ℝ) :
    let P := extendedProj (ι := ι) h
    let R := extendedReflection (ι := ι) h
    let Ht := extendedHamiltonian H
    let s : ℝ := totalWeight h * Δt / 2
    P * R * P = (1 : Matrix ι ι ℂ) ⊗ₖ ancillaProj h ∧
      s • (P * acOp Ht R * P) = (-Complex.I * (Δt : ℂ)) • (totalHamiltonian h H ⊗ₖ ancillaProj h) ∧
      (s ^ 2 / 2) • (P * (acOp Ht ^ 2) R * P) =
        (-((Δt ^ 2 / 2 : ℝ) : ℂ)) • ((totalHamiltonian h H ^ 2) ⊗ₖ ancillaProj h) := by
  intro P R Ht s
  have hP2 : P * P = P := (isOrthogonalProj_extendedProj (ι := ι) hh hlam).mul_self
  have hPR : P * R = P := extendedProj_mul_extendedReflection hh hlam
  have hRP : R * P = P := extendedReflection_mul_extendedProj hh hlam
  have hR_def : R = (2 : ℂ) • P - 1 := extendedReflection_eq_two_mul_sub_one h
  have hPHP := totalWeight_smul_extendedProj_mul_extendedHamiltonian_mul_extendedProj hh hlam H
  -- Order 0
  have h0 : P * R * P = (1 : Matrix ι ι ℂ) ⊗ₖ ancillaProj h := by
    rw [hPR, hP2]
    exact extendedProj_eq_kronecker h
  -- Order 1
  have h1 : s • (P * acOp Ht R * P) =
      (-Complex.I * (Δt : ℂ)) • (totalHamiltonian h H ⊗ₖ ancillaProj h) := by
    have hmid : P * acOp Ht R * P = (-Complex.I * (2 : ℂ)) • (P * Ht * P) := by
      rw [acOp_apply, Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul]
      have ht1 : P * (Ht * R) * P = P * Ht * P := by
        rw [Matrix.mul_assoc P (Ht * R), Matrix.mul_assoc Ht R P, hRP, ← Matrix.mul_assoc]
      have ht2 : P * (R * Ht) * P = P * Ht * P := by
        rw [← Matrix.mul_assoc P R Ht, hPR]
      rw [ht1, ht2, ← two_smul ℂ (P * Ht * P), smul_smul]
    rw [hmid, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, ← hPHP, smul_smul]
    congr 1
    simp only [s, RCLike.ofReal_eq_complex_ofReal]
    push_cast; ring
  -- Order 2
  have h2 : (s ^ 2 / 2) • (P * (acOp Ht ^ 2) R * P) =
      (-((Δt ^ 2 / 2 : ℝ) : ℂ)) • ((totalHamiltonian h H ^ 2) ⊗ₖ ancillaProj h) := by
    have hmid : P * (acOp Ht ^ 2) R * P = (-4 : ℂ) • (P * Ht * P * Ht * P) := by
      rw [sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, acOp_apply, acOp_apply]
      simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, smul_smul]
      have hI2 : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by
        rw [neg_mul_neg, Complex.I_mul_I]
      rw [hI2, neg_one_smul]
      have hinner : P * (Ht * (Ht * R + R * Ht) + (Ht * R + R * Ht) * Ht) * P =
          (4 : ℂ) • (P * Ht * P * Ht * P) := by
        simp only [mul_add, add_mul, Matrix.mul_assoc]
        have ht1 : P * (Ht * (Ht * (R * P))) = P * Ht * Ht * P := by
          rw [hRP, Matrix.mul_assoc, Matrix.mul_assoc]
        have ht2 : P * (Ht * (R * (Ht * P))) =
            (2 : ℂ) • (P * Ht * P * Ht * P) - P * Ht * Ht * P := by
          rw [hR_def]
          simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
            Matrix.mul_assoc]
        have ht3 : P * (R * (Ht * (Ht * P))) = P * Ht * Ht * P := by
          rw [← Matrix.mul_assoc P R, hPR, Matrix.mul_assoc, Matrix.mul_assoc]
        rw [ht1, ht2, ht3]
        simp only [Matrix.mul_assoc]
        module
      rw [hinner, ← neg_smul]
    have hsqH : (totalWeight h : ℂ) ^ 2 • (P * Ht * P * Ht * P) =
        (totalHamiltonian h H ^ 2) ⊗ₖ ancillaProj h := by
      have hmul : ((totalWeight h : ℂ) • (P * Ht * P)) * ((totalWeight h : ℂ) • (P * Ht * P)) =
          (totalHamiltonian h H ⊗ₖ ancillaProj h) * (totalHamiltonian h H ⊗ₖ ancillaProj h) := by
        rw [hPHP]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq (totalWeight h : ℂ),
        ← Matrix.mul_kronecker_mul, (isOrthogonalProj_ancillaProj hh hlam).mul_self,
        ← sq (totalHamiltonian h H)] at hmul
      have hprod : (P * Ht * P) * (P * Ht * P) = P * Ht * P * Ht * P := by
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc P P, hP2]
      rwa [hprod] at hmul
    rw [hmid, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, ← hsqH, smul_smul]
    congr 1
    simp only [s, RCLike.ofReal_eq_complex_ofReal]
    push_cast; ring
  exact ⟨h0, h1, h2⟩

/-- Second-order Zeno step agrees with `1 - i H Δt - (1/2) H^2 Δt^2` tensored with `P` up to
`λ^3 |Δt|^3 / 6` (Section 2, Eq. `eq:secondorder`, lines 178–180). -/
theorem secondOrderZenoStep_approx {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] {h : α → ℝ} (hh : ∀ j, 0 ≤ h j) (hlam : 0 < totalWeight h)
    {H : α → Matrix ι ι ℂ} (hH : ∀ j, (H j).IsHermitian) (hnorm : ∀ j, ‖H j‖ ≤ 1) (Δt : ℝ) :
    ‖secondOrderZenoStep h H Δt -
        ((1 : Matrix ι ι ℂ) - (Complex.I * (Δt : ℂ)) • totalHamiltonian h H -
          ((Δt ^ 2 / 2 : ℝ) : ℂ) • totalHamiltonian h H ^ 2) ⊗ₖ ancillaProj h‖ ≤
      totalWeight h ^ 3 * |Δt| ^ 3 / 6 := by
  set P := extendedProj (ι := ι) h
  set R := extendedReflection (ι := ι) h
  set Ht := extendedHamiltonian H
  set s : ℝ := totalWeight h * Δt / 2
  have hP := isOrthogonalProj_extendedProj (ι := ι) hh hlam
  have hR := extendedReflection_mem_unitaryGroup (ι := ι) hh hlam
  have hHt_herm := extendedHamiltonian_isHermitian hH
  have hHt_norm := l2_opNorm_extendedHamiltonian_le hnorm
  have hW_ac : secondOrderUnitary h H Δt = NormedSpace.exp (s • acOp Ht) R := by
    rw [exp_smul_acOp_apply, secondOrderUnitary, selectUnitary_eq_exp]
    have hs : totalWeight h * (Δt / 2) = s := by simp [s]; ring
    rw [hs]
  obtain ⟨h0, h1, h2⟩ := secondOrder_ac_taylor_terms (ι := ι) hh hlam H Δt
  have hdiff :
      secondOrderZenoStep h H Δt -
          ((1 : Matrix ι ι ℂ) - (Complex.I * (Δt : ℂ)) • totalHamiltonian h H -
            ((Δt ^ 2 / 2 : ℝ) : ℂ) • totalHamiltonian h H ^ 2) ⊗ₖ ancillaProj h =
        P * (NormedSpace.exp (s • acOp Ht) R -
          ∑ n ∈ Finset.range 3, ((s ^ n / (n.factorial : ℝ)) • (acOp Ht ^ n) R)) * P := by
    rw [secondOrderZenoStep, hW_ac]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
      div_one, one_smul, one_apply_eq_self]
    simp only [mul_sub, sub_mul, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [show P * R * P = (1 : Matrix ι ι ℂ) ⊗ₖ ancillaProj h from h0,
      show s • (P * acOp Ht R * P) =
        (-Complex.I * (Δt : ℂ)) • (totalHamiltonian h H ⊗ₖ ancillaProj h) from h1,
      show (s ^ 2 / 2) • (P * (acOp Ht ^ 2) R * P) =
        (-((Δt ^ 2 / 2 : ℝ) : ℂ)) • ((totalHamiltonian h H ^ 2) ⊗ₖ ancillaProj h) from h2]
    have hkron_sub : ∀ X Y : Matrix ι ι ℂ, (X - Y) ⊗ₖ ancillaProj h =
        X ⊗ₖ ancillaProj h - Y ⊗ₖ ancillaProj h := fun X Y => by
      ext ⟨i, a⟩ ⟨i', b⟩; simp [sub_mul]
    simp only [hkron_sub, Matrix.smul_kronecker, neg_mul, neg_smul]
    abel
  rw [hdiff]
  have hrem_bd :
      ‖NormedSpace.exp (s • acOp Ht) R -
          ∑ n ∈ Finset.range 3, ((s ^ n / (n.factorial : ℝ)) • (acOp Ht ^ n) R)‖ ≤
        totalWeight h ^ 3 * |Δt| ^ 3 / 6 := by
    have hbd := norm_exp_smul_apply_sub_taylorSum_le (acOp Ht) R s 2 (M := 8) (fun u _ => by
      have hu_norm : ‖NormedSpace.exp (u • acOp Ht) R‖ ≤ 1 := by
        rw [exp_smul_acOp_apply,
          norm_mul_unitary_right (exp_neg_I_smul_mem_unitaryGroup hHt_herm u),
          norm_mul_unitary_left (exp_neg_I_smul_mem_unitaryGroup hHt_herm u)]
        exact norm_le_one_of_mem_unitaryGroup hR
      calc ‖(acOp Ht ^ 3) (NormedSpace.exp (u • acOp Ht) R)‖
          ≤ (2 * ‖Ht‖) ^ 3 * ‖NormedSpace.exp (u • acOp Ht) R‖ := norm_acOp_pow_apply_le _ _ 3
        _ ≤ (2 * 1) ^ 3 * 1 := by gcongr
        _ = 8 := by norm_num)
    refine hbd.trans_eq ?_
    have habs : |s| = totalWeight h * |Δt| / 2 := by
      simp only [s]
      rw [abs_div, abs_mul, abs_of_pos hlam, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [habs]
    norm_num [Nat.factorial]
    ring
  calc ‖P * (NormedSpace.exp (s • acOp Ht) R -
          ∑ n ∈ Finset.range 3, ((s ^ n / (n.factorial : ℝ)) • (acOp Ht ^ n) R)) * P‖
      ≤ ‖P * (NormedSpace.exp (s • acOp Ht) R -
          ∑ n ∈ Finset.range 3, ((s ^ n / (n.factorial : ℝ)) • (acOp Ht ^ n) R))‖ * ‖P‖ :=
        Matrix.l2_opNorm_mul _ _
    _ ≤ (‖P‖ * ‖NormedSpace.exp (s • acOp Ht) R -
          ∑ n ∈ Finset.range 3, ((s ^ n / (n.factorial : ℝ)) • (acOp Ht ^ n) R)‖) * ‖P‖ := by
        gcongr; exact Matrix.l2_opNorm_mul _ _
    _ ≤ (1 * (totalWeight h ^ 3 * |Δt| ^ 3 / 6)) * 1 := by
        gcongr <;> exact hP.norm_le_one
    _ = totalWeight h ^ 3 * |Δt| ^ 3 / 6 := by ring

/-- Second-order Zeno gate error bound (Section 2, line 183; Appendix C.2, Eq. `2 g error`):
`‖(P̃ Ũ(Δt/2) R̃ Ũ(Δt/2) P̃)^N - e^{-i H t} ⊗ P‖ ≤ λ^3 t^3 / (3 N^2)` for `t ≥ 0` and `N ≥ 1`. -/
theorem secondOrder_zeno_error_bound {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] {h : α → ℝ} (hh : ∀ j, 0 ≤ h j) (hlam : 0 < totalWeight h)
    {H : α → Matrix ι ι ℂ} (hH : ∀ j, (H j).IsHermitian) (hnorm : ∀ j, ‖H j‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) {N : ℕ} (hN : 0 < N) :
    ‖(secondOrderZenoStep h H (t / (N : ℝ))) ^ N -
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • totalHamiltonian h H) ⊗ₖ ancillaProj h‖ ≤
      totalWeight h ^ 3 * t ^ 3 / (3 * (N : ℝ) ^ 2) := by
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  set Δt : ℝ := t / (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hΔt : 0 ≤ Δt := div_nonneg ht hNpos.le
  set A := secondOrderZenoStep h H Δt
  set B := NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • totalHamiltonian h H) ⊗ₖ ancillaProj h
  have hP := isOrthogonalProj_extendedProj (ι := ι) hh hlam
  have hPa := isOrthogonalProj_ancillaProj hh hlam
  have hH_herm := totalHamiltonian_isHermitian h hH
  have hH_norm := l2_opNorm_totalHamiltonian_le hh hnorm
  -- Check `B^N = exp(-i H t) ⊗ P`.
  have hBN : B ^ N =
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • totalHamiltonian h H) ⊗ₖ ancillaProj h := by
    cases N with
    | zero => omega
    | succ m =>
      have hpow : ∀ k : ℕ, B ^ (k + 1) =
          ((NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • totalHamiltonian h H)) ^ (k + 1)) ⊗ₖ
            ancillaProj h := by
        intro k
        induction k with
        | zero => simp [B]
        | succ k ih =>
          rw [pow_succ, ih, show B = NormedSpace.exp ((-Complex.I * (Δt : ℂ)) •
              totalHamiltonian h H) ⊗ₖ ancillaProj h from rfl,
            ← Matrix.mul_kronecker_mul, hPa.mul_self, ← pow_succ]
      rw [hpow m, ← matrix_exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      congr 2
      have hNne' : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      simp only [Δt]
      push_cast
      field_simp [hNne']
  have hA_norm : ‖A‖ ≤ 1 := by
    rw [show A = extendedProj h * secondOrderUnitary h H Δt * extendedProj h from rfl]
    calc ‖extendedProj h * secondOrderUnitary h H Δt * extendedProj h‖
        ≤ ‖extendedProj h * secondOrderUnitary h H Δt‖ * ‖extendedProj h‖ :=
          Matrix.l2_opNorm_mul _ _
      _ ≤ (‖extendedProj h‖ * ‖secondOrderUnitary h H Δt‖) * ‖extendedProj h‖ := by
          gcongr; exact Matrix.l2_opNorm_mul _ _
      _ ≤ (1 * 1) * 1 := by
          gcongr
          · exact hP.norm_le_one
          · exact norm_le_one_of_mem_unitaryGroup
              (secondOrderUnitary_mem_unitaryGroup hh hlam hH Δt)
          · exact hP.norm_le_one
      _ = 1 := by ring
  have hB_norm : ‖B‖ ≤ 1 := by
    calc ‖B‖ ≤ ‖NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • totalHamiltonian h H)‖ *
            ‖ancillaProj h‖ := l2_opNorm_kronecker_le _ _
      _ ≤ 1 * 1 := by
          gcongr
          · exact norm_exp_neg_I_smul_le_one hH_herm Δt
          · exact hPa.norm_le_one
      _ = 1 := by ring
  have htele := norm_pow_sub_pow_le_mul Matrix.l2_opNorm_one_le hA_norm hB_norm N
  -- Bound target Taylor remainder `‖e^{-i H Δt} - (1 - i H Δt - (1/2) H^2 Δt^2)‖ ≤ λ^3 Δt^3 / 6`.
  set T2 : Matrix ι ι ℂ := (1 : Matrix ι ι ℂ) - (Complex.I * (Δt : ℂ)) • totalHamiltonian h H -
    ((Δt ^ 2 / 2 : ℝ) : ℂ) • totalHamiltonian h H ^ 2
  have htarget_rem :
      ‖NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • totalHamiltonian h H) - T2‖ ≤
        totalWeight h ^ 3 * Δt ^ 3 / 6 := by
    have hsc : Δt • ((-Complex.I) • totalHamiltonian h H) =
        (-Complex.I * (Δt : ℂ)) • totalHamiltonian h H := by
      ext r c; simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]; ring
    have hT2_eq :
        ∑ n ∈ Finset.range 3, ((Δt ^ n / (n.factorial : ℝ)) •
          ((-Complex.I) • totalHamiltonian h H) ^ n) = T2 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
        div_one, one_smul, T2]
      have hsqI : ((-Complex.I) • totalHamiltonian h H) ^ 2 = -(totalHamiltonian h H ^ 2) := by
        rw [sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_mul_neg, Complex.I_mul_I,
          neg_one_smul, ← sq]
      rw [hsqI, hsc, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_neg, neg_mul, neg_smul]
      abel
    rw [← hsc, ← hT2_eq]
    have hbd := norm_exp_sub_taylorSum_le ((-Complex.I) • totalHamiltonian h H) Δt 2
      (M := totalWeight h ^ 3) (fun u _ => by
        have hscu : u • ((-Complex.I) • totalHamiltonian h H) =
            (-Complex.I * (u : ℂ)) • totalHamiltonian h H := by
          ext r c; simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]; ring
        rw [hscu]
        calc ‖((-Complex.I) • totalHamiltonian h H) ^ 3 *
                NormedSpace.exp ((-Complex.I * (u : ℂ)) • totalHamiltonian h H)‖
            ≤ ‖((-Complex.I) • totalHamiltonian h H) ^ 3‖ *
                ‖NormedSpace.exp ((-Complex.I * (u : ℂ)) • totalHamiltonian h H)‖ :=
              Matrix.l2_opNorm_mul _ _
          _ ≤ ‖(-Complex.I) • totalHamiltonian h H‖ ^ 3 * 1 := by
              gcongr
              · exact norm_pow_le' _ (by omega)
              · exact norm_exp_neg_I_smul_le_one hH_herm u
          _ ≤ totalWeight h ^ 3 * 1 := by
              rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
              gcongr
          _ = totalWeight h ^ 3 := mul_one _)
    refine hbd.trans_eq ?_
    rw [abs_of_nonneg hΔt]
    norm_num [Nat.factorial]
    ring
  have hstep1 := secondOrderZenoStep_approx hh hlam hH hnorm Δt
  rw [abs_of_nonneg hΔt] at hstep1
  have hAB : ‖A - B‖ ≤ totalWeight h ^ 3 * Δt ^ 3 / 3 := by
    have hsplit : A - B = (A - T2 ⊗ₖ ancillaProj h) -
        ((NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • totalHamiltonian h H) - T2) ⊗ₖ
          ancillaProj h) := by
      have hkron_sub : (NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • totalHamiltonian h H) - T2) ⊗ₖ
            ancillaProj h = B - T2 ⊗ₖ ancillaProj h := by
        ext ⟨i, a⟩ ⟨i', b⟩; simp [B, sub_mul]
      rw [hkron_sub]
      abel
    rw [hsplit]
    refine (norm_sub_le _ _).trans ?_
    have hstep2 : ‖(NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • totalHamiltonian h H) - T2) ⊗ₖ
        ancillaProj h‖ ≤ totalWeight h ^ 3 * Δt ^ 3 / 6 := by
      calc _ ≤ ‖NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • totalHamiltonian h H) - T2‖ *
              ‖ancillaProj h‖ := l2_opNorm_kronecker_le _ _
        _ ≤ (totalWeight h ^ 3 * Δt ^ 3 / 6) * 1 := by gcongr; exact hPa.norm_le_one
        _ = totalWeight h ^ 3 * Δt ^ 3 / 6 := mul_one _
    linarith
  rw [← hBN]
  calc ‖A ^ N - B ^ N‖ ≤ (N : ℝ) * ‖A - B‖ := htele
    _ ≤ (N : ℝ) * (totalWeight h ^ 3 * Δt ^ 3 / 3) := by gcongr
    _ = totalWeight h ^ 3 * t ^ 3 / (3 * (N : ℝ) ^ 2) := by
        simp only [Δt]; field_simp [hNne]

/-- Quadratic step-count scaling of the second-order Zeno sequence (Introduction, line 113):
choosing `N ≥ (λ t)^{3/2} / √(3 ε)` guarantees second-order gate error at most `ε`. -/
theorem secondOrder_stepCount_scaling {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] {h : α → ℝ} (hh : ∀ j, 0 ≤ h j) (hlam : 0 < totalWeight h)
    {H : α → Matrix ι ι ℂ} (hH : ∀ j, (H j).IsHermitian) (hnorm : ∀ j, ‖H j‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hN : 0 < N)
    (hN_ge : (totalWeight h * t) ^ (3 / 2 : ℝ) / Real.sqrt (3 * ε) ≤ (N : ℝ)) :
    ‖(secondOrderZenoStep h H (t / (N : ℝ))) ^ N -
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • totalHamiltonian h H) ⊗ₖ ancillaProj h‖ ≤
      ε := by
  refine (secondOrder_zeno_error_bound hh hlam hH hnorm ht hN).trans ?_
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h3ε : 0 < 3 * ε := by positivity
  have hlt : 0 ≤ totalWeight h * t := mul_nonneg hlam.le ht
  have hsq : ((totalWeight h * t) ^ (3 / 2 : ℝ) / Real.sqrt (3 * ε)) ^ 2 ≤ (N : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hN_ge 2
  have hlhs : ((totalWeight h * t) ^ (3 / 2 : ℝ) / Real.sqrt (3 * ε)) ^ 2 =
      totalWeight h ^ 3 * t ^ 3 / (3 * ε) := by
    rw [div_pow, Real.sq_sqrt h3ε.le, ← Real.rpow_natCast ((totalWeight h * t) ^ (3 / 2 : ℝ)) 2,
      ← Real.rpow_mul hlt]
    have h3 : (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    rw [h3, Real.rpow_natCast, mul_pow]
  rw [hlhs, div_le_iff₀ h3ε] at hsq
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 3 * (N : ℝ) ^ 2)]
  linarith

end Papers.arxiv_2405_13589
