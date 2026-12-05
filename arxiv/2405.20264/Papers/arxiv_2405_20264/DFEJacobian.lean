module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clotilde Djuikem, Julien Arino,
   "Transmission of multiple pathogens across species", arXiv:2405.20264 (v1),
   https://arxiv.org/abs/2405.20264, DOI: https://doi.org/10.1007/s11538-025-01469-3.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20264.NGMAnalysis
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import PaperLib.LinearAlgebra.Matrix.SmallGain

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# DFE Jacobian, Smoothness of the SLIR Vector Field, and Perron Weight Vectors

This module formalizes the DFE Jacobian `dfeJacobian p`, smoothness and Fréchet differentiability
of `slirVecField p`, and the positive right/left Perron-weighted sub-eigenvectors for `G - W`
when `R0 p < 1` for:

  Clotilde Djuikem & Julien Arino, "Transmission of multiple pathogens across species",
  `arXiv:2405.20264v1`, DOI `10.1007/s11538-025-01469-3`.

All declarations live in `namespace Papers.arxiv_2405_20264` under standard Lean axioms.
-/

noncomputable section

namespace Papers.arxiv_2405_20264

open scoped Matrix

public section

/-! ### 1. DFE Equilibrium, Smoothness, and Jacobian Matrix -/

section DFEJacobian

/-- Jacobian matrix of `slirVecField p` evaluated at the disease-free equilibrium `dfeState p`. -/
def dfeJacobian {σ ν : Type*} [DecidableEq σ] [DecidableEq ν] (p : ModelParams σ ν) :
    Matrix (CompIdx σ ν) (CompIdx σ ν) ℝ
  | CompIdx.S q, CompIdx.S r => if q = r then -p.d q else 0
  | CompIdx.S q, CompIdx.I r w => -(S0 p q * p.β q r w)
  | CompIdx.L q v, CompIdx.L r w => if (q, v) = (r, w) then -(p.ε q v + p.d q) else 0
  | CompIdx.L q v, CompIdx.I r w => if v = w then S0 p q * p.β q r v else 0
  | CompIdx.I q v, CompIdx.L r w => if (q, v) = (r, w) then p.ε q v else 0
  | CompIdx.I q v, CompIdx.I r w => if (q, v) = (r, w) then -(p.γ q v + p.d q) else 0
  | CompIdx.R q, CompIdx.I r w => if q = r then p.γ q w else 0
  | CompIdx.R q, CompIdx.R r => if q = r then -p.d q else 0
  | _, _ => 0

/-- Definitional expansion of `dfeJacobian`. -/
lemma dfeJacobian_def {σ ν : Type*} [DecidableEq σ] [DecidableEq ν] (p : ModelParams σ ν)
    (a b : CompIdx σ ν) :
    dfeJacobian p a b = match a, b with
      | CompIdx.S q, CompIdx.S r => if q = r then -p.d q else 0
      | CompIdx.S q, CompIdx.I r w => -(S0 p q * p.β q r w)
      | CompIdx.L q v, CompIdx.L r w => if (q, v) = (r, w) then -(p.ε q v + p.d q) else 0
      | CompIdx.L q v, CompIdx.I r w => if v = w then S0 p q * p.β q r v else 0
      | CompIdx.I q v, CompIdx.L r w => if (q, v) = (r, w) then p.ε q v else 0
      | CompIdx.I q v, CompIdx.I r w => if (q, v) = (r, w) then -(p.γ q v + p.d q) else 0
      | CompIdx.R q, CompIdx.I r w => if q = r then p.γ q w else 0
      | CompIdx.R q, CompIdx.R r => if q = r then -p.d q else 0
      | _, _ => 0 := by
  cases a <;> cases b <;> rfl

@[simp] lemma dfeJacobian_S_S {σ ν : Type*} [DecidableEq σ] [DecidableEq ν]
    (p : ModelParams σ ν) (q r : σ) :
    dfeJacobian p (CompIdx.S q) (CompIdx.S r) = if q = r then -p.d q else 0 := by rfl

@[simp] lemma dfeJacobian_S_L {σ ν : Type*} [DecidableEq σ] [DecidableEq ν]
    (p : ModelParams σ ν) (q r : σ) (w : ν) :
    dfeJacobian p (CompIdx.S q) (CompIdx.L r w) = 0 := by rfl

@[simp] lemma dfeJacobian_S_I {σ ν : Type*} [DecidableEq σ] [DecidableEq ν]
    (p : ModelParams σ ν) (q r : σ) (w : ν) :
    dfeJacobian p (CompIdx.S q) (CompIdx.I r w) = -(S0 p q * p.β q r w) := by rfl

@[simp] lemma dfeJacobian_S_R {σ ν : Type*} [DecidableEq σ] [DecidableEq ν]
    (p : ModelParams σ ν) (q r : σ) :
    dfeJacobian p (CompIdx.S q) (CompIdx.R r) = 0 := by rfl

@[simp] lemma dfeJacobian_L_S {σ ν : Type*} [DecidableEq σ] [DecidableEq ν]
    (p : ModelParams σ ν) (q r : σ) (v : ν) :
    dfeJacobian p (CompIdx.L q v) (CompIdx.S r) = 0 := by rfl

@[simp] lemma dfeJacobian_L_L {σ ν : Type*} [DecidableEq σ] [DecidableEq ν]
    (p : ModelParams σ ν) (q r : σ) (v w : ν) :
    dfeJacobian p (CompIdx.L q v) (CompIdx.L r w) =
      if (q, v) = (r, w) then -(p.ε q v + p.d q) else 0 := by rfl

@[simp] lemma dfeJacobian_L_I {σ ν : Type*} [DecidableEq σ] [DecidableEq ν]
    (p : ModelParams σ ν) (q r : σ) (v w : ν) :
    dfeJacobian p (CompIdx.L q v) (CompIdx.I r w) =
      if v = w then S0 p q * p.β q r v else 0 := by rfl

@[simp] lemma dfeJacobian_L_R {σ ν : Type*} [DecidableEq σ] [DecidableEq ν]
    (p : ModelParams σ ν) (q r : σ) (v : ν) :
    dfeJacobian p (CompIdx.L q v) (CompIdx.R r) = 0 := by rfl

@[simp] lemma dfeJacobian_I_S {σ ν : Type*} [DecidableEq σ] [DecidableEq ν]
    (p : ModelParams σ ν) (q r : σ) (v : ν) :
    dfeJacobian p (CompIdx.I q v) (CompIdx.S r) = 0 := by rfl

@[simp] lemma dfeJacobian_I_L {σ ν : Type*} [DecidableEq σ] [DecidableEq ν]
    (p : ModelParams σ ν) (q r : σ) (v w : ν) :
    dfeJacobian p (CompIdx.I q v) (CompIdx.L r w) =
      if (q, v) = (r, w) then p.ε q v else 0 := by rfl

@[simp] lemma dfeJacobian_I_I {σ ν : Type*} [DecidableEq σ] [DecidableEq ν]
    (p : ModelParams σ ν) (q r : σ) (v w : ν) :
    dfeJacobian p (CompIdx.I q v) (CompIdx.I r w) =
      if (q, v) = (r, w) then -(p.γ q v + p.d q) else 0 := by rfl

@[simp] lemma dfeJacobian_I_R {σ ν : Type*} [DecidableEq σ] [DecidableEq ν]
    (p : ModelParams σ ν) (q r : σ) (v : ν) :
    dfeJacobian p (CompIdx.I q v) (CompIdx.R r) = 0 := by rfl

@[simp] lemma dfeJacobian_R_S {σ ν : Type*} [DecidableEq σ] [DecidableEq ν]
    (p : ModelParams σ ν) (q r : σ) :
    dfeJacobian p (CompIdx.R q) (CompIdx.S r) = 0 := by rfl

@[simp] lemma dfeJacobian_R_L {σ ν : Type*} [DecidableEq σ] [DecidableEq ν]
    (p : ModelParams σ ν) (q r : σ) (w : ν) :
    dfeJacobian p (CompIdx.R q) (CompIdx.L r w) = 0 := by rfl

@[simp] lemma dfeJacobian_R_I {σ ν : Type*} [DecidableEq σ] [DecidableEq ν]
    (p : ModelParams σ ν) (q r : σ) (w : ν) :
    dfeJacobian p (CompIdx.R q) (CompIdx.I r w) = if q = r then p.γ q w else 0 := by rfl

@[simp] lemma dfeJacobian_R_R {σ ν : Type*} [DecidableEq σ] [DecidableEq ν]
    (p : ModelParams σ ν) (q r : σ) :
    dfeJacobian p (CompIdx.R q) (CompIdx.R r) = if q = r then -p.d q else 0 := by rfl

/-- The disease-free state `dfeState p` is an equilibrium of `slirVecField p`. -/
theorem slirVecField_dfeState {σ ν : Type*} [Fintype σ] [Fintype ν] (p : ModelParams σ ν) :
    slirVecField p (dfeState p) = 0 := by
  ext c
  cases c with
  | S q =>
      simp only [slirVecField_S, dfeState_I, mul_zero, Finset.sum_const_zero, zero_add,
        dfeState_S, S0_apply, Pi.zero_apply]
      have hd : p.d q ≠ 0 := (p.hd q).ne'
      field_simp [hd]
      ring
  | L q v => simp
  | I q v => simp
  | R q => simp

/-- The SLIR ODE vector field `slirVecField p` is `C¹` smooth on the entire state space. -/
theorem contDiff_slirVecField {σ ν : Type*} [Fintype σ] [Fintype ν] (p : ModelParams σ ν) :
    ContDiff ℝ 1 (slirVecField p) := by
  rw [contDiff_pi]
  intro c
  let pr : CompIdx σ ν → (CompIdx σ ν → ℝ) →L[ℝ] ℝ :=
    fun j ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : CompIdx σ ν ↦ ℝ) j
  cases c with
  | S q =>
      simp only [slirVecField_S]
      refine contDiff_const.sub (ContDiff.mul ?_ (pr (CompIdx.S q)).contDiff)
      refine ContDiff.add (ContDiff.sum fun r _ ↦ ContDiff.sum fun v _ ↦ ?_) contDiff_const
      exact contDiff_const.mul (pr (CompIdx.I r v)).contDiff
  | L q v =>
      simp only [slirVecField_L]
      refine ContDiff.sub (ContDiff.mul ?_ (pr (CompIdx.S q)).contDiff) ?_
      · exact ContDiff.sum fun r _ ↦ contDiff_const.mul (pr (CompIdx.I r v)).contDiff
      · exact contDiff_const.mul (pr (CompIdx.L q v)).contDiff
  | I q v =>
      simp only [slirVecField_I]
      exact (contDiff_const.mul (pr (CompIdx.L q v)).contDiff).sub
        (contDiff_const.mul (pr (CompIdx.I q v)).contDiff)
  | R q =>
      simp only [slirVecField_R]
      exact (ContDiff.sum fun v _ ↦ contDiff_const.mul (pr (CompIdx.I q v)).contDiff).sub
        (contDiff_const.mul (pr (CompIdx.R q)).contDiff)

/-- Fréchet derivative of `slirVecField p` at `dfeState p` equals `dfeJacobian p`. -/
theorem hasFDerivAt_slirVecField_dfe {σ ν : Type*} [Fintype σ] [Fintype ν]
    [DecidableEq σ] [DecidableEq ν] (p : ModelParams σ ν) :
    HasFDerivAt (slirVecField p)
      (LinearMap.toContinuousLinearMap (dfeJacobian p).mulVecLin) (dfeState p) := by
  let pr : CompIdx σ ν → (CompIdx σ ν → ℝ) →L[ℝ] ℝ :=
    fun j ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : CompIdx σ ν ↦ ℝ) j
  have hL_eq : LinearMap.toContinuousLinearMap (dfeJacobian p).mulVecLin =
      ContinuousLinearMap.pi fun c ↦
        (pr c).comp (LinearMap.toContinuousLinearMap (dfeJacobian p).mulVecLin) := by
    ext h c; rfl
  rw [hL_eq, hasFDerivAt_pi]
  intro c
  have hpr : ∀ j, HasFDerivAt (fun x : CompIdx σ ν → ℝ ↦ x j) (pr j) (dfeState p) :=
    fun j ↦ (pr j).hasFDerivAt
  cases c with
  | S q =>
      simp only [slirVecField_S]
      have hg : HasFDerivAt
          (fun x ↦ (∑ r : σ, ∑ v : ν, p.β q r v * x (CompIdx.I r v)) + p.d q)
          (∑ r : σ, ∑ v : ν, p.β q r v • pr (CompIdx.I r v)) (dfeState p) := by
        refine (HasFDerivAt.fun_sum fun r _ ↦ HasFDerivAt.fun_sum fun v _ ↦ ?_).add_const _
        exact (hpr (CompIdx.I r v)).const_mul (p.β q r v)
      have hprod := hg.mul (hpr (CompIdx.S q))
      have htot := hprod.const_sub (p.b q)
      convert htot using 1
      ext h
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        neg_apply, add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul,
        dfeState_I, mul_zero, Finset.sum_const_zero, zero_add, dfeState_S, pr]
      rw [sum_compIdx]
      simp only [dfeJacobian_S_S, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, dfeJacobian_S_L, Finset.sum_const_zero, dfeJacobian_S_I, dfeJacobian_S_R,
        add_zero]
      have hsum : (∑ r : σ, ∑ v : ν, -(S0 p q * p.β q r v) * h (CompIdx.I r v)) =
          -(S0 p q * ∑ r : σ, ∑ v : ν, p.β q r v * h (CompIdx.I r v)) := by
        simp only [← neg_mul, mul_assoc, ← Finset.mul_sum]
      rw [hsum]
      ring
  | L q v =>
      simp only [slirVecField_L]
      have hg : HasFDerivAt (fun x ↦ ∑ r : σ, p.β q r v * x (CompIdx.I r v))
          (∑ r : σ, p.β q r v • pr (CompIdx.I r v)) (dfeState p) :=
        HasFDerivAt.fun_sum fun r _ ↦ (hpr (CompIdx.I r v)).const_mul (p.β q r v)
      have htot := (hg.mul (hpr (CompIdx.S q))).sub
        ((hpr (CompIdx.L q v)).const_mul (p.ε q v + p.d q))
      convert htot using 1
      ext h
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        sub_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, dfeState_I,
        mul_zero, Finset.sum_const_zero, zero_smul, dfeState_S, zero_add, pr]
      rw [sum_compIdx]
      simp only [dfeJacobian_L_S, zero_mul, Finset.sum_const_zero, zero_add, dfeJacobian_L_L,
        Prod.mk.injEq, ite_mul, dfeJacobian_L_I, dfeJacobian_L_R, add_zero]
      have hL : (∑ r : σ, ∑ w : ν,
          if q = r ∧ v = w then -(p.ε q v + p.d q) * h (CompIdx.L r w) else 0) =
          -(p.ε q v + p.d q) * h (CompIdx.L q v) := by
        rw [Finset.sum_eq_single q]
        · rw [Finset.sum_eq_single v]
          · simp
          · intro w _ hvw; simp [Ne.symm hvw]
          · intro hv; exact absurd (Finset.mem_univ v) hv
        · intro r _ hqr
          refine Finset.sum_eq_zero fun w _ ↦ ?_
          simp [Ne.symm hqr]
        · intro hq; exact absurd (Finset.mem_univ q) hq
      have hI : (∑ r : σ, ∑ w : ν,
          if v = w then S0 p q * p.β q r v * h (CompIdx.I r w) else 0) =
          S0 p q * ∑ r : σ, p.β q r v * h (CompIdx.I r v) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_eq_single v]
        · simp [mul_assoc]
        · intro w _ hvw; simp [Ne.symm hvw]
        · intro hv; exact absurd (Finset.mem_univ v) hv
      rw [hL, hI]
      ring
  | I q v =>
      simp only [slirVecField_I]
      have htot := ((hpr (CompIdx.L q v)).const_mul (p.ε q v)).sub
        ((hpr (CompIdx.I q v)).const_mul (p.γ q v + p.d q))
      convert htot using 1
      ext h
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        sub_apply, smul_apply, smul_eq_mul, pr]
      rw [sum_compIdx]
      simp only [dfeJacobian_I_S, zero_mul, Finset.sum_const_zero, zero_add, dfeJacobian_I_L,
        Prod.mk.injEq, ite_mul, dfeJacobian_I_I, dfeJacobian_I_R, add_zero]
      have hL : (∑ r : σ, ∑ w : ν,
          if q = r ∧ v = w then p.ε q v * h (CompIdx.L r w) else 0) =
          p.ε q v * h (CompIdx.L q v) := by
        rw [Finset.sum_eq_single q]
        · rw [Finset.sum_eq_single v]
          · simp
          · intro w _ hvw; simp [Ne.symm hvw]
          · intro hv; exact absurd (Finset.mem_univ v) hv
        · intro r _ hqr; refine Finset.sum_eq_zero fun w _ ↦ by simp [Ne.symm hqr]
        · intro hq; exact absurd (Finset.mem_univ q) hq
      have hI : (∑ r : σ, ∑ w : ν,
          if q = r ∧ v = w then -(p.γ q v + p.d q) * h (CompIdx.I r w) else 0) =
          -(p.γ q v + p.d q) * h (CompIdx.I q v) := by
        rw [Finset.sum_eq_single q]
        · rw [Finset.sum_eq_single v]
          · simp
          · intro w _ hvw; simp [Ne.symm hvw]
          · intro hv; exact absurd (Finset.mem_univ v) hv
        · intro r _ hqr; refine Finset.sum_eq_zero fun w _ ↦ by simp [Ne.symm hqr]
        · intro hq; exact absurd (Finset.mem_univ q) hq
      rw [hL, hI]
      ring
  | R q =>
      simp only [slirVecField_R]
      have htot :=
        (HasFDerivAt.fun_sum (u := Finset.univ) fun v _ ↦
            (hpr (CompIdx.I q v)).const_mul (p.γ q v)).sub
          ((hpr (CompIdx.R q)).const_mul (p.d q))
      convert htot using 1
      ext h
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        sub_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, pr]
      rw [sum_compIdx]
      simp only [dfeJacobian_R_S, zero_mul, Finset.sum_const_zero, zero_add, dfeJacobian_R_L,
        dfeJacobian_R_I, ite_mul, dfeJacobian_R_R, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
      have hI : (∑ r : σ, ∑ v : ν, if q = r then p.γ q v * h (CompIdx.I r v) else 0) =
          ∑ v : ν, p.γ q v * h (CompIdx.I q v) := by
        rw [Finset.sum_eq_single q]
        · simp
        · intro r _ hqr; refine Finset.sum_eq_zero fun v _ ↦ by simp [Ne.symm hqr]
        · intro hq; exact absurd (Finset.mem_univ q) hq
      rw [hI]
      ring

end DFEJacobian

/-! ### 2. Positive Perron Weight Vectors for `G - W` when `R0 p < 1` -/

section PerronWeights

private lemma perronRoot_Bv_lt_one {σ ν : Type*} [Fintype σ] [Fintype ν]
    [DecidableEq σ] [DecidableEq ν] (p : ModelParams σ ν) (hR0 : R0 p < 1)
    [Nonempty σ] (v : ν) :
    Matrix.perronRoot (BvMatrix p v) < 1 := by
  rw [← R0v_def]
  exact (R0v_le_R0 p v).trans_lt hR0

/-- Positive right weight vector `posRightWeight p` satisfying `(G - W) *ᵥ w < 0`
when `R0 p < 1`. -/
def posRightWeight {σ ν : Type*} [Fintype σ]
    [DecidableEq σ] (p : ModelParams σ ν) : InfIdx σ ν → ℝ
  | Sum.inl (q, v) =>
      let u := Matrix.perronWeight (BvMatrix p v) 1
      ((BvMatrix p v *ᵥ u) q + u q) / (2 * (p.ε q v + p.d q))
  | Sum.inr (q, v) =>
      let u := Matrix.perronWeight (BvMatrix p v) 1
      p.ε q v * u q / ((p.ε q v + p.d q) * (p.γ q v + p.d q))

/-- Definitional expansion of `posRightWeight`. -/
lemma posRightWeight_def {σ ν : Type*} [Fintype σ]
    [DecidableEq σ] (p : ModelParams σ ν) (i : InfIdx σ ν) :
    posRightWeight p i = match i with
      | Sum.inl (q, v) =>
          let u := Matrix.perronWeight (BvMatrix p v) 1
          ((BvMatrix p v *ᵥ u) q + u q) / (2 * (p.ε q v + p.d q))
      | Sum.inr (q, v) =>
          let u := Matrix.perronWeight (BvMatrix p v) 1
          p.ε q v * u q / ((p.ε q v + p.d q) * (p.γ q v + p.d q)) := by
  rcases i with ⟨q, v⟩ | ⟨q, v⟩ <;> rfl

/-- Strict positivity of `posRightWeight p` when `R0 p < 1`. -/
lemma posRightWeight_pos {σ ν : Type*} [Fintype σ] [Fintype ν]
    [DecidableEq σ] [DecidableEq ν] (p : ModelParams σ ν) (hR0 : R0 p < 1) (i : InfIdx σ ν) :
    0 < posRightWeight p i := by
  rcases i with ⟨q, v⟩ | ⟨q, v⟩
  · have : Nonempty σ := ⟨q⟩
    have hRv := perronRoot_Bv_lt_one p hR0 v
    have hu_pos : ∀ r, 0 < Matrix.perronWeight (BvMatrix p v) 1 r :=
      Matrix.perronWeight_pos (BvMatrix_isEntrywiseNonneg p v) hRv
    have hBu_nonneg : 0 ≤ (BvMatrix p v *ᵥ Matrix.perronWeight (BvMatrix p v) 1) q :=
      (BvMatrix_isEntrywiseNonneg p v).mulVec_nonneg (fun r ↦ (hu_pos r).le) q
    have hnum : 0 < (BvMatrix p v *ᵥ Matrix.perronWeight (BvMatrix p v) 1) q +
        Matrix.perronWeight (BvMatrix p v) 1 q := by linarith [hu_pos q]
    have hden : 0 < 2 * (p.ε q v + p.d q) := by linarith [p.hε q v, p.hd q]
    rw [posRightWeight_def]
    exact div_pos hnum hden
  · have : Nonempty σ := ⟨q⟩
    have hRv := perronRoot_Bv_lt_one p hR0 v
    have hu_pos := Matrix.perronWeight_pos (BvMatrix_isEntrywiseNonneg p v) hRv q
    rw [posRightWeight_def]
    exact div_pos (mul_pos (p.hε q v) hu_pos)
      (mul_pos (add_pos (p.hε q v) (p.hd q)) (add_pos (p.hγ q v) (p.hd q)))

/-- Strict coordinatewise negativity `((G - W) *ᵥ posRightWeight p) i < 0` when `R0 p < 1`. -/
lemma G_sub_W_mulVec_posRightWeight_neg {σ ν : Type*} [Fintype σ] [Fintype ν]
    [DecidableEq σ] [DecidableEq ν] (p : ModelParams σ ν) (hR0 : R0 p < 1) (i : InfIdx σ ν) :
    ((GMatrix p - WMatrix p) *ᵥ posRightWeight p) i < 0 := by
  rcases i with ⟨q, v⟩ | ⟨q, v⟩
  · have : Nonempty σ := ⟨q⟩
    have hRv := perronRoot_Bv_lt_one p hR0 v
    have hlt := Matrix.mulVec_perronWeight_lt hRv q
    rw [one_mul] at hlt
    rw [Matrix.sub_mulVec, Pi.sub_apply]
    simp only [Matrix.mulVec, dotProduct]
    rw [sum_infIdx, sum_infIdx]
    simp only [GMatrix_inl_inl, zero_mul, Finset.sum_const_zero, zero_add, GMatrix_inl_inr,
      G12Matrix_apply, WMatrix_inl_inl, W11Matrix_apply, Prod.mk.injEq, WMatrix_inl_inr, add_zero]
    have hG : (∑ r : σ, ∑ w : ν, (if v = w then S0 p q * p.β q r v else 0) *
        posRightWeight p (Sum.inr (r, w))) =
        (BvMatrix p v *ᵥ Matrix.perronWeight (BvMatrix p v) 1) q := by
      simp only [Matrix.mulVec, dotProduct, BvMatrix_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_eq_single v]
      · simp only [↓reduceIte, posRightWeight_def]
        ring
      · intro w _ hvw; simp [Ne.symm hvw]
      · intro hv; exact absurd (Finset.mem_univ v) hv
    have hW : (∑ r : σ, ∑ w : ν, (if q = r ∧ v = w then p.ε q v + p.d q else 0) *
        posRightWeight p (Sum.inl (r, w))) =
        (p.ε q v + p.d q) * posRightWeight p (Sum.inl (q, v)) := by
      rw [Finset.sum_eq_single q]
      · rw [Finset.sum_eq_single v]
        · simp
        · intro w _ hvw; simp [Ne.symm hvw]
        · intro hv; exact absurd (Finset.mem_univ v) hv
      · intro r _ hqr; refine Finset.sum_eq_zero fun w _ ↦ by simp [Ne.symm hqr]
      · intro hq; exact absurd (Finset.mem_univ q) hq
    rw [hG, hW, posRightWeight_def]
    dsimp only
    have hε : p.ε q v + p.d q ≠ 0 := (add_pos (p.hε q v) (p.hd q)).ne'
    have heq : (BvMatrix p v *ᵥ Matrix.perronWeight (BvMatrix p v) 1) q -
        (p.ε q v + p.d q) *
          (((BvMatrix p v *ᵥ Matrix.perronWeight (BvMatrix p v) 1) q +
            Matrix.perronWeight (BvMatrix p v) 1 q) / (2 * (p.ε q v + p.d q))) =
        ((BvMatrix p v *ᵥ Matrix.perronWeight (BvMatrix p v) 1) q -
          Matrix.perronWeight (BvMatrix p v) 1 q) / 2 := by
      field_simp [hε]
      ring
    rw [heq]
    linarith
  · have : Nonempty σ := ⟨q⟩
    have hRv := perronRoot_Bv_lt_one p hR0 v
    have hlt := Matrix.mulVec_perronWeight_lt hRv q
    rw [one_mul] at hlt
    rw [Matrix.sub_mulVec, Pi.sub_apply]
    simp only [Matrix.mulVec, dotProduct]
    rw [sum_infIdx, sum_infIdx]
    simp only [GMatrix_inr_inl, zero_mul, Finset.sum_const_zero, GMatrix_inr_inr, add_zero,
      WMatrix_inr_inl, W21Matrix_apply, Prod.mk.injEq, neg_mul, WMatrix_inr_inr, W22Matrix_apply,
      zero_sub]
    have hL : (∑ r : σ, ∑ w : ν, -((if q = r ∧ v = w then p.ε q v else 0) *
        posRightWeight p (Sum.inl (r, w)))) =
        -(p.ε q v * posRightWeight p (Sum.inl (q, v))) := by
      rw [Finset.sum_eq_single q]
      · rw [Finset.sum_eq_single v]
        · simp
        · intro w _ hvw; simp [Ne.symm hvw]
        · intro hv; exact absurd (Finset.mem_univ v) hv
      · intro r _ hqr; refine Finset.sum_eq_zero fun w _ ↦ by simp [Ne.symm hqr]
      · intro hq; exact absurd (Finset.mem_univ q) hq
    have hI : (∑ r : σ, ∑ w : ν, (if q = r ∧ v = w then p.γ q v + p.d q else 0) *
        posRightWeight p (Sum.inr (r, w))) =
        (p.γ q v + p.d q) * posRightWeight p (Sum.inr (q, v)) := by
      rw [Finset.sum_eq_single q]
      · rw [Finset.sum_eq_single v]
        · simp
        · intro w _ hvw; simp [Ne.symm hvw]
        · intro hv; exact absurd (Finset.mem_univ v) hv
      · intro r _ hqr; refine Finset.sum_eq_zero fun w _ ↦ by simp [Ne.symm hqr]
      · intro hq; exact absurd (Finset.mem_univ q) hq
    rw [hL, hI, posRightWeight_def, posRightWeight_def]
    dsimp only
    have hε : p.ε q v + p.d q ≠ 0 := (add_pos (p.hε q v) (p.hd q)).ne'
    have hγ : p.γ q v + p.d q ≠ 0 := (add_pos (p.hγ q v) (p.hd q)).ne'
    have heq : -( -(p.ε q v *
          (((BvMatrix p v *ᵥ Matrix.perronWeight (BvMatrix p v) 1) q +
            Matrix.perronWeight (BvMatrix p v) 1 q) / (2 * (p.ε q v + p.d q)))) +
          (p.γ q v + p.d q) *
            (p.ε q v * Matrix.perronWeight (BvMatrix p v) 1 q /
              ((p.ε q v + p.d q) * (p.γ q v + p.d q)))) =
        p.ε q v * ((BvMatrix p v *ᵥ Matrix.perronWeight (BvMatrix p v) 1) q -
          Matrix.perronWeight (BvMatrix p v) 1 q) / (2 * (p.ε q v + p.d q)) := by
      field_simp [hε, hγ]
      ring
    rw [heq]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (p.hε q v) (by linarith)) (by linarith [p.hε q v, p.hd q])

/-- Positive left weight vector `posLeftWeight p` satisfying `(G - W)ᵀ *ᵥ ℓ < 0`
when `R0 p < 1`. -/
def posLeftWeight {σ ν : Type*} [Fintype σ]
    [DecidableEq σ] (p : ModelParams σ ν) : InfIdx σ ν → ℝ
  | Sum.inl (q, v) => Matrix.perronWeight (BvMatrix p v)ᵀ 1 q
  | Sum.inr (q, v) =>
      let z := Matrix.perronWeight (BvMatrix p v)ᵀ 1
      (p.ε q v + p.d q) / (2 * p.ε q v) * (z q + ((BvMatrix p v)ᵀ *ᵥ z) q)

/-- Definitional expansion of `posLeftWeight`. -/
lemma posLeftWeight_def {σ ν : Type*} [Fintype σ]
    [DecidableEq σ] (p : ModelParams σ ν) (i : InfIdx σ ν) :
    posLeftWeight p i = match i with
      | Sum.inl (q, v) => Matrix.perronWeight (BvMatrix p v)ᵀ 1 q
      | Sum.inr (q, v) =>
          let z := Matrix.perronWeight (BvMatrix p v)ᵀ 1
          (p.ε q v + p.d q) / (2 * p.ε q v) * (z q + ((BvMatrix p v)ᵀ *ᵥ z) q) := by
  rcases i with ⟨q, v⟩ | ⟨q, v⟩ <;> rfl

/-- Strict positivity of `posLeftWeight p` when `R0 p < 1`. -/
lemma posLeftWeight_pos {σ ν : Type*} [Fintype σ] [Fintype ν]
    [DecidableEq σ] [DecidableEq ν] (p : ModelParams σ ν) (hR0 : R0 p < 1) (i : InfIdx σ ν) :
    0 < posLeftWeight p i := by
  rcases i with ⟨q, v⟩ | ⟨q, v⟩
  · have : Nonempty σ := ⟨q⟩
    have hRvT : Matrix.perronRoot (BvMatrix p v)ᵀ < 1 := by
      rw [Matrix.perronRoot_transpose]
      exact perronRoot_Bv_lt_one p hR0 v
    rw [posLeftWeight_def]
    exact Matrix.perronWeight_pos (BvMatrix_isEntrywiseNonneg p v).transpose hRvT q
  · have : Nonempty σ := ⟨q⟩
    have hRvT : Matrix.perronRoot (BvMatrix p v)ᵀ < 1 := by
      rw [Matrix.perronRoot_transpose]
      exact perronRoot_Bv_lt_one p hR0 v
    have hz_pos := Matrix.perronWeight_pos (BvMatrix_isEntrywiseNonneg p v).transpose hRvT
    have hBz_nn :=
      (BvMatrix_isEntrywiseNonneg p v).transpose.mulVec_nonneg (fun r ↦ (hz_pos r).le) q
    have hfac : 0 < (p.ε q v + p.d q) / (2 * p.ε q v) := by
      have h1 := p.hε q v
      have h2 := p.hd q
      positivity
    rw [posLeftWeight_def]
    exact mul_pos hfac (by linarith [hz_pos q])

/-- Strict coordinatewise negativity `((G - W)ᵀ *ᵥ posLeftWeight p) i < 0` when `R0 p < 1`. -/
lemma G_sub_W_transpose_mulVec_posLeftWeight_neg {σ ν : Type*} [Fintype σ] [Fintype ν]
    [DecidableEq σ] [DecidableEq ν] (p : ModelParams σ ν) (hR0 : R0 p < 1) (i : InfIdx σ ν) :
    ((GMatrix p - WMatrix p)ᵀ *ᵥ posLeftWeight p) i < 0 := by
  rcases i with ⟨r, v⟩ | ⟨r, v⟩
  · have : Nonempty σ := ⟨r⟩
    have hRvT : Matrix.perronRoot (BvMatrix p v)ᵀ < 1 := by
      rw [Matrix.perronRoot_transpose]
      exact perronRoot_Bv_lt_one p hR0 v
    have hlt := Matrix.mulVec_perronWeight_lt hRvT r
    rw [one_mul] at hlt
    rw [Matrix.transpose_sub, Matrix.sub_mulVec, Pi.sub_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [sum_infIdx, sum_infIdx]
    simp only [GMatrix_inl_inl, zero_mul, Finset.sum_const_zero, GMatrix_inr_inl, add_zero,
      WMatrix_inl_inl, W11Matrix_apply, Prod.mk.injEq, WMatrix_inr_inl, W21Matrix_apply, neg_mul,
      zero_sub]
    have hL : (∑ q : σ, ∑ w : ν, (if q = r ∧ w = v then p.ε q w + p.d q else 0) *
        posLeftWeight p (Sum.inl (q, w))) =
        (p.ε r v + p.d r) * posLeftWeight p (Sum.inl (r, v)) := by
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single v]
        · simp
        · intro w _ hvw; simp [hvw]
        · intro hv; exact absurd (Finset.mem_univ v) hv
      · intro q _ hqr; refine Finset.sum_eq_zero fun w _ ↦ by simp [hqr]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    have hI : (∑ q : σ, ∑ w : ν, -((if q = r ∧ w = v then p.ε q w else 0) *
        posLeftWeight p (Sum.inr (q, w)))) =
        -(p.ε r v * posLeftWeight p (Sum.inr (r, v))) := by
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single v]
        · simp
        · intro w _ hvw; simp [hvw]
        · intro hv; exact absurd (Finset.mem_univ v) hv
      · intro q _ hqr; refine Finset.sum_eq_zero fun w _ ↦ by simp [hqr]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    rw [hL, hI, posLeftWeight_def, posLeftWeight_def]
    dsimp only
    have hε0 : p.ε r v ≠ 0 := (p.hε r v).ne'
    have heq : -((p.ε r v + p.d r) * Matrix.perronWeight (BvMatrix p v)ᵀ 1 r +
          -(p.ε r v * ((p.ε r v + p.d r) / (2 * p.ε r v) *
            (Matrix.perronWeight (BvMatrix p v)ᵀ 1 r +
              ((BvMatrix p v)ᵀ *ᵥ Matrix.perronWeight (BvMatrix p v)ᵀ 1) r)))) =
        ((p.ε r v + p.d r) / 2) *
          (((BvMatrix p v)ᵀ *ᵥ Matrix.perronWeight (BvMatrix p v)ᵀ 1) r -
            Matrix.perronWeight (BvMatrix p v)ᵀ 1 r) := by
      field_simp [hε0]
      ring
    rw [heq]
    exact mul_neg_of_pos_of_neg (by linarith [p.hε r v, p.hd r]) (by linarith)
  · have : Nonempty σ := ⟨r⟩
    have hRvT : Matrix.perronRoot (BvMatrix p v)ᵀ < 1 := by
      rw [Matrix.perronRoot_transpose]
      exact perronRoot_Bv_lt_one p hR0 v
    have hlt := Matrix.mulVec_perronWeight_lt hRvT r
    rw [one_mul] at hlt
    rw [Matrix.transpose_sub, Matrix.sub_mulVec, Pi.sub_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [sum_infIdx, sum_infIdx]
    simp only [GMatrix_inl_inr, G12Matrix_apply, GMatrix_inr_inr, zero_mul, Finset.sum_const_zero,
      add_zero, WMatrix_inl_inr, WMatrix_inr_inr, W22Matrix_apply, Prod.mk.injEq, zero_add]
    have hG : (∑ q : σ, ∑ w : ν, (if w = v then S0 p q * p.β q r w else 0) *
        posLeftWeight p (Sum.inl (q, w))) =
        ((p.ε r v + p.d r) * (p.γ r v + p.d r) / p.ε r v) *
          ((BvMatrix p v)ᵀ *ᵥ Matrix.perronWeight (BvMatrix p v)ᵀ 1) r := by
      have hε0 : p.ε r v ≠ 0 := (p.hε r v).ne'
      have hLHS : (∑ q : σ, ∑ w : ν, (if w = v then S0 p q * p.β q r w else 0) *
          posLeftWeight p (Sum.inl (q, w))) =
          ∑ q : σ, S0 p q * p.β q r v * Matrix.perronWeight (BvMatrix p v)ᵀ 1 q := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Finset.sum_eq_single v]
        · simp [posLeftWeight_def]
        · intro w _ hvw; simp [hvw]
        · intro hv; exact absurd (Finset.mem_univ v) hv
      rw [hLHS, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [Matrix.transpose_apply, BvMatrix_apply]
      field_simp [hε0, (add_pos (p.hε r v) (p.hd r)).ne', (add_pos (p.hγ r v) (p.hd r)).ne']
    have hW : (∑ q : σ, ∑ w : ν, (if q = r ∧ w = v then p.γ q w + p.d q else 0) *
        posLeftWeight p (Sum.inr (q, w))) =
        (p.γ r v + p.d r) * posLeftWeight p (Sum.inr (r, v)) := by
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single v]
        · simp
        · intro w _ hvw; simp [hvw]
        · intro hv; exact absurd (Finset.mem_univ v) hv
      · intro q _ hqr; refine Finset.sum_eq_zero fun w _ ↦ by simp [hqr]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    rw [hG, hW, posLeftWeight_def]
    dsimp only
    have hε0 : p.ε r v ≠ 0 := (p.hε r v).ne'
    have heq : (p.ε r v + p.d r) * (p.γ r v + p.d r) / p.ε r v *
          ((BvMatrix p v)ᵀ *ᵥ Matrix.perronWeight (BvMatrix p v)ᵀ 1) r -
          (p.γ r v + p.d r) * ((p.ε r v + p.d r) / (2 * p.ε r v) *
            (Matrix.perronWeight (BvMatrix p v)ᵀ 1 r +
              ((BvMatrix p v)ᵀ *ᵥ Matrix.perronWeight (BvMatrix p v)ᵀ 1) r)) =
        ((p.ε r v + p.d r) * (p.γ r v + p.d r) / (2 * p.ε r v)) *
          (((BvMatrix p v)ᵀ *ᵥ Matrix.perronWeight (BvMatrix p v)ᵀ 1) r -
            Matrix.perronWeight (BvMatrix p v)ᵀ 1 r) := by
      field_simp [hε0]
      ring
    rw [heq]
    exact mul_neg_of_pos_of_neg
      (div_pos (mul_pos (add_pos (p.hε r v) (p.hd r)) (add_pos (p.hγ r v) (p.hd r)))
        (by linarith [p.hε r v]))
      (by linarith)

end PerronWeights

end

end Papers.arxiv_2405_20264
