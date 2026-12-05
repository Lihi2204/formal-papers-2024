module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhanhao Zhang, Steen Hørsholt, John Bagterp
   Jørgensen, "Numerical Discretization Methods for the Discounted Linear Quadratic Control
   Problem", arXiv:2407.18769v1, https://arxiv.org/abs/2407.18769. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_18769.TimeDelay

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Exponential.Block
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Van Loan Matrix Exponential Method for Discounted LQ Discretization

Formalization of the matrix exponential discretization method (Section 3.3) of Zhanhao Zhang,
Steen Hørsholt, and John Bagterp Jørgensen, *Numerical Discretization Methods for the Discounted
Linear Quadratic Control Problem* (`arXiv:2407.18769v1`), proved under standard Lean axioms:
1. Upper block-triangular Van Loan generators `matExpGen1`, `matExpGen2` and matrix exponentials
   `matExpPhi1`, `matExpPhi2`, `matExpPhi3`.
2. Closed-form block evaluations of `matExpPhi1`, `matExpPhi2`, and `matExpPhi3` expressing the
   off-diagonal blocks as discounted matrix integrals and the diagonal blocks as shifted
   three-block transition matrices.
3. Extraction formulas `matExpGamma`, `matExpA`, `matExpBo`, `matExpM`, and `matExpQ` at sampling
   period `Ts`, exactness with respect to the analytic ODE solutions (`matExp_eq_td_solutions`),
   single-stage discounted cost equivalence (`matExp_model_stage_cost_eq`), and zero-delay
   reduction (`matExp_zero_delay_eq_noDelay`).

## Main declarations

- `matExpGen1`, `matExpPhi1`, `matExpGen2`, `matExpPhi2`, `matExpPhi3`: Van Loan block generators
  and associated matrix exponentials.
- `matExpPhi1_toBlocks₁₁`, `matExpPhi1_toBlocks₁₂`, `matExpPhi1_toBlocks₂₁`,
  `matExpPhi1_toBlocks₂₂`, `matExpPhi1_eq_fromBlocks`: closed-form block structure of `Φ₁(t)`.
- `matExpPhi2_toBlocks₁₁`, `matExpPhi2_toBlocks₁₂`, `matExpPhi2_toBlocks₂₁`,
  `matExpPhi2_toBlocks₂₂`, `matExpPhi2_eq_fromBlocks`: closed-form block structure of `Φ₂(t)`.
- `matExpPhi3_eq_tdH`, `matExpPhi3_eq_blockDiagonal`: block-diagonal identity for `Φ₃(t)`.
- `matExpGamma`, `matExpA`, `matExpBo`, `matExpM`, `matExpQ`: discrete-time state-space and
  discounted cost weight matrices extracted from `Φ₁(Ts)`, `Φ₂(Ts)`, and `Φ₃(Ts)`.
- `matExp_eq_td_solutions`: exactness of `(matExpGamma, matExpA, matExpBo, matExpM, matExpQ)`
  with respect to `(tdGamma, tdA, tdBo, tdM, tdQ)`.
- `matExp_zero_delay_eq_noDelay`: collapse to `(noDelayGamma, noDelayA, noDelayB, noDelayM,
  noDelayQ)` when `V = 0`.

## Source correspondence

- `tex/NumericalMethodsZHAZ.tex` (Section 3.3, lines 223–270):
  - Van Loan block matrix exponentials (`\label{eq:matrixExponentials}`, lines 226–256):
    `matExpGen1`, `matExpPhi1`, `matExpGen2`, `matExpPhi2`, `matExpPhi3`,
    `matExpPhi1_toBlocks₁₁`, `matExpPhi1_toBlocks₁₂`, `matExpPhi1_toBlocks₂₁`,
    `matExpPhi1_toBlocks₂₂`, `matExpPhi1_eq_fromBlocks`, `matExpPhi2_toBlocks₁₁`,
    `matExpPhi2_toBlocks₁₂`, `matExpPhi2_toBlocks₂₁`, `matExpPhi2_toBlocks₂₂`,
    `matExpPhi2_eq_fromBlocks`, `matExpPhi3_eq_tdH`, `matExpPhi3_eq_blockDiagonal`.
  - Discrete-time matrix extraction formulas (lines 259–270):
    `matExpGamma`, `matExpA`, `matExpBo`, `matExpM`, `matExpQ`, `matExpGamma_eq_tdGamma`,
    `matExpA_eq_tdA`, `matExpBo_eq_tdBo`, `matExpM_eq_tdM`, `matExpQ_eq_tdQ`,
    `matExp_eq_td_solutions`, `matExp_model_stage_cost_eq`, `matExp_zero_delay_eq_noDelay`.

## Formalization Notes

- `NumericalMethodsZHAZ.tex:252` writes `Φ_{2,12} = ∫₀ᵗ H_m(s) ds` without the transpose on
  `H_m(s)`. Because the lower-right generator block in `matExpGen2` is `H_{cm}'`, the upper-right
  block of `exp(t • matExpGen2)` is `∫₀ᵗ exp(s • H_{cm}') ds = ∫₀ᵗ H_m(s)' ds`
  (`matExpPhi2_toBlocks₁₂`).
- `NumericalMethodsZHAZ.tex:265` writes `M = E₂' Φ_{2,12} M̄_c`, omitting the factor `E₁'` needed
  to lift `M̄_c` from `ιx ⊕ ιu` to `(ιx ⊕ ιu) × Fin 3`. Including `E₁'` in `matExpM` gives
  `E₂' Φ_{2,12} E₁' M̄_c = ∫₀^{Ts} (E₁ H_m(s) E₂)' M̄_c ds = tdM` (`matExpM_eq_tdM`).
-/

public section

open MeasureTheory NormedSpace
open scoped Matrix

namespace Papers.arxiv_2407_18769

/-! ### 1. Van Loan block generators and matrix exponentials -/

section MatrixExponentialDefs

variable {ιx ιu ιz : Type*}

/-- Upper block-triangular Van Loan generator `[[ -H_{cq}', E₁' Q̄_c E₁ ], [ 0, H_{cq} ]]` for
computing the discounted quadratic cost integral. -/
noncomputable def matExpGen1 [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιz]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Do : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (μ : ℝ) :
    Matrix (((ιx ⊕ ιu) × Fin 3) ⊕ ((ιx ⊕ ιu) × Fin 3))
      (((ιx ⊕ ιu) × Fin 3) ⊕ ((ιx ⊕ ιu) × Fin 3)) ℝ :=
  Matrix.fromBlocks (-(tdHcq Ac V B1c B2c μ)ᵀ)
    ((tdE1 (ιx ⊕ ιu))ᵀ * tdBarQc Cc Do Qc * tdE1 (ιx ⊕ ιu))
    0 (tdHcq Ac V B1c B2c μ)

/-- Definitional unfolding of `matExpGen1`. -/
lemma matExpGen1_def [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu] [Fintype ιz]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Do : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (μ : ℝ) :
    matExpGen1 Ac V B1c B2c Cc Do Qc μ =
      Matrix.fromBlocks (-(tdHcq Ac V B1c B2c μ)ᵀ)
        ((tdE1 (ιx ⊕ ιu))ᵀ * tdBarQc Cc Do Qc * tdE1 (ιx ⊕ ιu))
        0 (tdHcq Ac V B1c B2c μ) := by rfl

/-- First Van Loan matrix exponential `Φ₁(t) = exp (t • matExpGen1)`. -/
noncomputable def matExpPhi1 [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιz]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Do : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (μ t : ℝ) :
    Matrix (((ιx ⊕ ιu) × Fin 3) ⊕ ((ιx ⊕ ιu) × Fin 3))
      (((ιx ⊕ ιu) × Fin 3) ⊕ ((ιx ⊕ ιu) × Fin 3)) ℝ :=
  exp (t • matExpGen1 Ac V B1c B2c Cc Do Qc μ)

/-- Definitional unfolding of `matExpPhi1`. -/
lemma matExpPhi1_def [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu] [Fintype ιz]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Do : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (μ t : ℝ) :
    matExpPhi1 Ac V B1c B2c Cc Do Qc μ t =
      exp (t • matExpGen1 Ac V B1c B2c Cc Do Qc μ) := by rfl

/-- Initial value `Φ₁(0) = I`. -/
@[simp]
lemma matExpPhi1_zero [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu] [Fintype ιz]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Do : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (μ : ℝ) :
    matExpPhi1 Ac V B1c B2c Cc Do Qc μ 0 = 1 := by
  open scoped Matrix.Norms.L2Operator in
  rw [matExpPhi1_def, zero_smul, exp_zero]

/-- Upper block-triangular Van Loan generator `[[ 0, I ], [ 0, H_{cm}' ]]` for computing the
discounted cross-term integral. -/
noncomputable def matExpGen2 [Fintype ιx] [DecidableEq ιx] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (μ : ℝ) :
    Matrix (((ιx ⊕ ιu) × Fin 3) ⊕ ((ιx ⊕ ιu) × Fin 3))
      (((ιx ⊕ ιu) × Fin 3) ⊕ ((ιx ⊕ ιu) × Fin 3)) ℝ :=
  Matrix.fromBlocks (0 : Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ) 1
    0 ((tdHcm Ac V B1c B2c μ)ᵀ)

/-- Definitional unfolding of `matExpGen2`. -/
lemma matExpGen2_def [Fintype ιx] [DecidableEq ιx] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (μ : ℝ) :
    matExpGen2 Ac V B1c B2c μ =
      Matrix.fromBlocks (0 : Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ) 1
        0 ((tdHcm Ac V B1c B2c μ)ᵀ) := by rfl

/-- Second Van Loan matrix exponential `Φ₂(t) = exp (t • matExpGen2)`. -/
noncomputable def matExpPhi2 [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (μ t : ℝ) :
    Matrix (((ιx ⊕ ιu) × Fin 3) ⊕ ((ιx ⊕ ιu) × Fin 3))
      (((ιx ⊕ ιu) × Fin 3) ⊕ ((ιx ⊕ ιu) × Fin 3)) ℝ :=
  exp (t • matExpGen2 Ac V B1c B2c μ)

/-- Definitional unfolding of `matExpPhi2`. -/
lemma matExpPhi2_def [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (μ t : ℝ) :
    matExpPhi2 Ac V B1c B2c μ t = exp (t • matExpGen2 Ac V B1c B2c μ) := by rfl

/-- Initial value `Φ₂(0) = I`. -/
@[simp]
lemma matExpPhi2_zero [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (μ : ℝ) :
    matExpPhi2 Ac V B1c B2c μ 0 = 1 := by
  open scoped Matrix.Norms.L2Operator in
  rw [matExpPhi2_def, zero_smul, exp_zero]

/-- Third matrix exponential `Φ₃(t) = exp (t • H_c)` for the three-block state-input generator. -/
noncomputable def matExpPhi3 [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (t : ℝ) :
    Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ :=
  exp (t • tdHc Ac V B1c B2c)

/-- Definitional unfolding of `matExpPhi3`. -/
lemma matExpPhi3_def [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (t : ℝ) :
    matExpPhi3 Ac V B1c B2c t = exp (t • tdHc Ac V B1c B2c) := by rfl

/-- Initial value `Φ₃(0) = I_h`. -/
@[simp]
lemma matExpPhi3_zero [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) :
    matExpPhi3 Ac V B1c B2c 0 = 1 := by
  open scoped Matrix.Norms.L2Operator in
  rw [matExpPhi3_def, zero_smul, exp_zero]

end MatrixExponentialDefs

/-! ### 2. Closed-form block evaluations of `Φ₁`, `Φ₂`, and `Φ₃` -/

section BlockEvaluations

variable {ιx ιu ιz : Type*}

private lemma continuous_mat_mul' {a b c : Type*} [Fintype b] {F : ℝ → Matrix a b ℝ}
    {G : ℝ → Matrix b c ℝ} (hF : Continuous F) (hG : Continuous G) :
    Continuous fun t ↦ F t * G t :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_finsetSum _ fun k _ ↦
    (hF.matrix_elem i k).mul (hG.matrix_elem k j)

private lemma continuous_mat_transpose' {a b : Type*} {F : ℝ → Matrix a b ℝ}
    (hF : Continuous F) : Continuous fun t ↦ (F t)ᵀ :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ hF.matrix_elem j i

private lemma continuous_exp_affine_mat {m : Type*} [Fintype m] [DecidableEq m]
    (K : Matrix m m ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Continuous fun t : ℝ ↦ exp (φ t • K) := by
  open scoped Matrix.Norms.L2Operator in
  exact continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_exp_smul_const K (φ t)).continuousAt.comp hφ.continuousAt

private lemma intervalIntegral_linfty_apply {a b : Type*} [Fintype a] [Fintype b]
    {f : ℝ → Matrix a b ℝ} (hf : Continuous f) (s t : ℝ) (i : a) (j : b) :
    (let _ : NormedAddCommGroup (Matrix a b ℝ) := Matrix.linftyOpNormedAddCommGroup
    let _ : NormedSpace ℝ (Matrix a b ℝ) := Matrix.linftyOpNormedSpace
    let _ : ENormedAddMonoid (Matrix a b ℝ) := NormedAddGroup.toENormedAddMonoid
    ∫ u in s..t, f u) i j = ∫ u in s..t, f u i j := by
  let _ : NormedAddCommGroup (Matrix a b ℝ) := Matrix.linftyOpNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix a b ℝ) := Matrix.linftyOpNormedSpace
  let _ : ENormedAddMonoid (Matrix a b ℝ) := NormedAddGroup.toENormedAddMonoid
  let ev : Matrix a b ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_id.matrix_elem i j }
  exact (ev.intervalIntegral_comp_comm (hf.intervalIntegrable s t)).symm

private lemma intervalIntegral_frobenius_apply {a b : Type*} [Fintype a] [Fintype b]
    {f : ℝ → Matrix a b ℝ} (hf : Continuous f) (s t : ℝ) (i : a) (j : b) :
    (let _ : NormedAddCommGroup (Matrix a b ℝ) := Matrix.frobeniusNormedAddCommGroup
    let _ : NormedSpace ℝ (Matrix a b ℝ) := Matrix.frobeniusNormedSpace
    ∫ u in s..t, f u) i j = ∫ u in s..t, f u i j := by
  let _ : NormedAddCommGroup (Matrix a b ℝ) := Matrix.frobeniusNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix a b ℝ) := Matrix.frobeniusNormedSpace
  let ev : Matrix a b ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_id.matrix_elem i j }
  exact (ev.intervalIntegral_comp_comm (hf.intervalIntegrable s t)).symm

private lemma continuous_tdHq [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (μ : ℝ) :
    Continuous (tdHq Ac V B1c B2c μ) := by
  have heq : tdHq Ac V B1c B2c μ = fun t : ℝ ↦ exp (t • tdHcq Ac V B1c B2c μ) :=
    funext (tdHq_def Ac V B1c B2c μ)
  rw [heq]
  exact continuous_exp_affine_mat (tdHcq Ac V B1c B2c μ) continuous_id

private lemma continuous_tdHm [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (μ : ℝ) :
    Continuous (tdHm Ac V B1c B2c μ) := by
  have heq : tdHm Ac V B1c B2c μ = fun t : ℝ ↦ exp (t • tdHcm Ac V B1c B2c μ) :=
    funext (tdHm_def Ac V B1c B2c μ)
  rw [heq]
  exact continuous_exp_affine_mat (tdHcm Ac V B1c B2c μ) continuous_id

private lemma mul_intervalIntegral_frobenius {a b c : Type*} [Fintype a] [Fintype b] [Fintype c]
    (L : Matrix a b ℝ) {f : ℝ → Matrix b c ℝ} (hf : Continuous f) (s t : ℝ) :
    L *
      (let _ : NormedAddCommGroup (Matrix b c ℝ) := Matrix.frobeniusNormedAddCommGroup
      let _ : NormedSpace ℝ (Matrix b c ℝ) := Matrix.frobeniusNormedSpace
      ∫ u in s..t, f u) =
      (let _ : NormedAddCommGroup (Matrix a c ℝ) := Matrix.frobeniusNormedAddCommGroup
      let _ : NormedSpace ℝ (Matrix a c ℝ) := Matrix.frobeniusNormedSpace
      ∫ u in s..t, L * f u) := by
  ext i j
  rw [intervalIntegral_frobenius_apply (continuous_mat_mul' continuous_const hf)]
  let _ : NormedAddCommGroup (Matrix b c ℝ) := Matrix.frobeniusNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix b c ℝ) := Matrix.frobeniusNormedSpace
  let ev : Matrix b c ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ (L * M) i j
      map_add' := fun M₁ M₂ ↦ by simp [Matrix.mul_add]
      map_smul' := fun r M ↦ by simp [Matrix.mul_smul]
      cont := continuous_finsetSum _ fun k _ ↦
        continuous_const.mul (continuous_id.matrix_elem k j) }
  exact (ev.intervalIntegral_comp_comm (hf.intervalIntegrable s t)).symm

private lemma intervalIntegral_frobenius_mul {a b c : Type*} [Fintype a] [Fintype b] [Fintype c]
    {f : ℝ → Matrix a b ℝ} (hf : Continuous f) (R : Matrix b c ℝ) (s t : ℝ) :
    (let _ : NormedAddCommGroup (Matrix a b ℝ) := Matrix.frobeniusNormedAddCommGroup
    let _ : NormedSpace ℝ (Matrix a b ℝ) := Matrix.frobeniusNormedSpace
    ∫ u in s..t, f u) * R =
      (let _ : NormedAddCommGroup (Matrix a c ℝ) := Matrix.frobeniusNormedAddCommGroup
      let _ : NormedSpace ℝ (Matrix a c ℝ) := Matrix.frobeniusNormedSpace
      ∫ u in s..t, f u * R) := by
  ext i j
  rw [intervalIntegral_frobenius_apply (continuous_mat_mul' hf continuous_const)]
  let _ : NormedAddCommGroup (Matrix a b ℝ) := Matrix.frobeniusNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix a b ℝ) := Matrix.frobeniusNormedSpace
  let ev : Matrix a b ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ (M * R) i j
      map_add' := fun M₁ M₂ ↦ by simp [Matrix.add_mul]
      map_smul' := fun r M ↦ by simp [Matrix.smul_mul]
      cont := continuous_finsetSum _ fun k _ ↦
        (continuous_id.matrix_elem i k).mul continuous_const }
  exact (ev.intervalIntegral_comp_comm (hf.intervalIntegrable s t)).symm

/-- Upper-left block identity `Φ_{1,11}(t) = H_q(-t)'` for the first Van Loan exponential. -/
theorem matExpPhi1_toBlocks₁₁ [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιz]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Do : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (μ t : ℝ) :
    (matExpPhi1 Ac V B1c B2c Cc Do Qc μ t).toBlocks₁₁ =
      (tdHq Ac V B1c B2c μ (-t))ᵀ := by
  rw [matExpPhi1_def, matExpGen1_def, Matrix.fromBlocks_smul, smul_zero,
    Matrix.toBlocks₁₁_exp_fromBlocks_zero₂₁]
  have htr : t • -(tdHcq Ac V B1c B2c μ)ᵀ = ((-t) • tdHcq Ac V B1c B2c μ)ᵀ := by
    ext i j
    simp
  rw [htr, Matrix.exp_transpose, tdHq_def]

/-- Lower-left zero block `Φ_{1,21}(t) = 0` for the first Van Loan exponential. -/
@[simp]
theorem matExpPhi1_toBlocks₂₁ [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιz]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Do : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (μ t : ℝ) :
    (matExpPhi1 Ac V B1c B2c Cc Do Qc μ t).toBlocks₂₁ = 0 := by
  rw [matExpPhi1_def, matExpGen1_def, Matrix.fromBlocks_smul, smul_zero,
    Matrix.toBlocks₂₁_exp_fromBlocks_zero₂₁]

/-- Lower-right block identity `Φ_{1,22}(t) = H_q(t)` for the first Van Loan exponential. -/
theorem matExpPhi1_toBlocks₂₂ [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιz]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Do : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (μ t : ℝ) :
    (matExpPhi1 Ac V B1c B2c Cc Do Qc μ t).toBlocks₂₂ =
      tdHq Ac V B1c B2c μ t := by
  rw [matExpPhi1_def, matExpGen1_def, Matrix.fromBlocks_smul, smul_zero,
    Matrix.toBlocks₂₂_exp_fromBlocks_zero₂₁, tdHq_def]

/-- Upper-right block identity `Φ_{1,12}(t) = H_q(-t)' * ∫₀ᵗ H_q(s)' E₁' Q̄_c E₁ H_q(s) ds`
for the first Van Loan exponential. -/
theorem matExpPhi1_toBlocks₁₂ [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιz]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Do : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (μ t : ℝ) :
    (matExpPhi1 Ac V B1c B2c Cc Do Qc μ t).toBlocks₁₂ =
      (tdHq Ac V B1c B2c μ (-t))ᵀ *
        (let _ : NormedAddCommGroup (Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ) :=
          Matrix.frobeniusNormedAddCommGroup
        let _ : NormedSpace ℝ (Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ) :=
          Matrix.frobeniusNormedSpace
        ∫ s in (0 : ℝ)..t,
          (tdHq Ac V B1c B2c μ s)ᵀ * (tdE1 (ιx ⊕ ιu))ᵀ * tdBarQc Cc Do Qc * tdE1 (ιx ⊕ ιu) *
            tdHq Ac V B1c B2c μ s) := by
  let K := tdHcq Ac V B1c B2c μ
  let W := (tdE1 (ιx ⊕ ιu))ᵀ * tdBarQc Cc Do Qc * tdE1 (ιx ⊕ ιu)
  rw [matExpPhi1_def, matExpGen1_def, Matrix.fromBlocks_smul, smul_zero,
    Matrix.toBlocks₁₂_exp_fromBlocks_zero₂₁]
  have hHq_cont : Continuous (tdHq Ac V B1c B2c μ) := continuous_tdHq Ac V B1c B2c μ
  have hint_cont : Continuous fun s : ℝ ↦
      (tdHq Ac V B1c B2c μ s)ᵀ * (tdE1 (ιx ⊕ ιu))ᵀ * tdBarQc Cc Do Qc * tdE1 (ιx ⊕ ιu) *
        tdHq Ac V B1c B2c μ s :=
    continuous_mat_mul' (continuous_mat_mul' (continuous_mat_mul' (continuous_mat_mul'
      (continuous_mat_transpose' hHq_cont) continuous_const) continuous_const) continuous_const)
      hHq_cont
  rw [mul_intervalIntegral_frobenius _ hint_cont]
  have hLHS_cont : Continuous fun u : ℝ ↦
      exp ((1 - u) • (t • -Kᵀ)) * (t • W) * exp (u • (t • K)) :=
    continuous_mat_mul' (continuous_mat_mul'
      (continuous_exp_affine_mat (t • -Kᵀ) (continuous_const.sub continuous_id))
      continuous_const) (continuous_exp_affine_mat (t • K) continuous_id)
  have hRHS_cont : Continuous fun s : ℝ ↦
      (tdHq Ac V B1c B2c μ (-t))ᵀ *
        ((tdHq Ac V B1c B2c μ s)ᵀ * (tdE1 (ιx ⊕ ιu))ᵀ * tdBarQc Cc Do Qc * tdE1 (ιx ⊕ ιu) *
          tdHq Ac V B1c B2c μ s) :=
    continuous_mat_mul' continuous_const hint_cont
  ext i j
  rw [intervalIntegral_linfty_apply hLHS_cont 0 1 i j,
    intervalIntegral_frobenius_apply hRHS_cont 0 t i j]
  by_cases ht0 : t = 0
  · subst ht0
    open scoped Matrix.Norms.L2Operator in
    simp
  · have hcombine : ∀ s : ℝ,
        (tdHq Ac V B1c B2c μ (-t))ᵀ *
          ((tdHq Ac V B1c B2c μ s)ᵀ * (tdE1 (ιx ⊕ ιu))ᵀ * tdBarQc Cc Do Qc * tdE1 (ιx ⊕ ιu) *
            tdHq Ac V B1c B2c μ s) =
          exp ((s - t) • Kᵀ) * W * exp (s • K) := fun s ↦ by
      have hexp_prod : (tdHq Ac V B1c B2c μ (-t))ᵀ * (tdHq Ac V B1c B2c μ s)ᵀ =
          exp ((s - t) • Kᵀ) := by
        open scoped Matrix.Norms.L2Operator in
        rw [tdHq_def, tdHq_def, ← Matrix.exp_transpose, ← Matrix.exp_transpose,
          Matrix.transpose_smul, Matrix.transpose_smul]
        have hcomm : Commute ((-t) • Kᵀ) (s • Kᵀ) :=
          Commute.smul_left (Commute.smul_right rfl s) (-t)
        rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul]
        congr 2
        ring
      dsimp only [K, W] at hexp_prod ⊢
      calc
        (tdHq Ac V B1c B2c μ (-t))ᵀ *
            ((tdHq Ac V B1c B2c μ s)ᵀ * (tdE1 (ιx ⊕ ιu))ᵀ * tdBarQc Cc Do Qc *
              tdE1 (ιx ⊕ ιu) * tdHq Ac V B1c B2c μ s) =
            ((tdHq Ac V B1c B2c μ (-t))ᵀ * (tdHq Ac V B1c B2c μ s)ᵀ) * W *
              tdHq Ac V B1c B2c μ s := by
          simp only [W, Matrix.mul_assoc]
        _ = exp ((s - t) • Kᵀ) * W * exp (s • K) := by
          rw [hexp_prod, tdHq_def]
    have hstep : ∀ u : ℝ,
        (exp ((1 - u) • (t • -Kᵀ)) * (t • W) * exp (u • (t • K))) i j =
          t * (exp ((u * t - t) • Kᵀ) * W * exp ((u * t) • K)) i j := fun u ↦ by
      have ha : (1 - u) • (t • -Kᵀ) = (u * t - t) • Kᵀ := by
        ext p q
        simp only [Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
        ring
      have hb : u • (t • K) = (u * t) • K := smul_smul u t K
      rw [ha, hb, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    simp_rw [hstep, hcombine, intervalIntegral.integral_const_mul]
    have hsub : (∫ u in (0 : ℝ)..1,
        (exp ((u * t - t) • Kᵀ) * W * exp ((u * t) • K)) i j) =
        t⁻¹ * ∫ s in (0 : ℝ)..t, (exp ((s - t) • Kᵀ) * W * exp (s • K)) i j := by
      simpa [zero_mul, one_mul, smul_eq_mul] using
        intervalIntegral.integral_comp_mul_right
          (fun s ↦ (exp ((s - t) • Kᵀ) * W * exp (s • K)) i j) ht0 (a := 0) (b := 1)
    rw [hsub, ← mul_assoc, mul_inv_cancel₀ ht0, one_mul]

/-- Full block-matrix decomposition of `Φ₁(t)` into
`[[Φ_{1,11}(t), Φ_{1,12}(t)], [0, H_q(t)]]`. -/
theorem matExpPhi1_eq_fromBlocks [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιz]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Do : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (μ t : ℝ) :
    matExpPhi1 Ac V B1c B2c Cc Do Qc μ t =
      Matrix.fromBlocks
        ((tdHq Ac V B1c B2c μ (-t))ᵀ)
        ((matExpPhi1 Ac V B1c B2c Cc Do Qc μ t).toBlocks₁₂)
        0
        (tdHq Ac V B1c B2c μ t) := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks (matExpPhi1 Ac V B1c B2c Cc Do Qc μ t)]
  rw [matExpPhi1_toBlocks₁₁, matExpPhi1_toBlocks₂₁, matExpPhi1_toBlocks₂₂]

/-- Upper-left identity block `Φ_{2,11}(t) = I` for the second Van Loan exponential. -/
@[simp]
theorem matExpPhi2_toBlocks₁₁ [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (μ t : ℝ) :
    (matExpPhi2 Ac V B1c B2c μ t).toBlocks₁₁ = 1 := by
  open scoped Matrix.Norms.L2Operator in
  rw [matExpPhi2_def, matExpGen2_def, Matrix.fromBlocks_smul, smul_zero,
    Matrix.toBlocks₁₁_exp_fromBlocks_zero₂₁, exp_zero]

/-- Lower-left zero block `Φ_{2,21}(t) = 0` for the second Van Loan exponential. -/
@[simp]
theorem matExpPhi2_toBlocks₂₁ [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (μ t : ℝ) :
    (matExpPhi2 Ac V B1c B2c μ t).toBlocks₂₁ = 0 := by
  rw [matExpPhi2_def, matExpGen2_def, Matrix.fromBlocks_smul, smul_zero,
    Matrix.toBlocks₂₁_exp_fromBlocks_zero₂₁]

/-- Lower-right block identity `Φ_{2,22}(t) = H_m(t)'` for the second Van Loan exponential. -/
theorem matExpPhi2_toBlocks₂₂ [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (μ t : ℝ) :
    (matExpPhi2 Ac V B1c B2c μ t).toBlocks₂₂ = (tdHm Ac V B1c B2c μ t)ᵀ := by
  rw [matExpPhi2_def, matExpGen2_def, Matrix.fromBlocks_smul, smul_zero,
    Matrix.toBlocks₂₂_exp_fromBlocks_zero₂₁, ← Matrix.transpose_smul, Matrix.exp_transpose,
    tdHm_def]

/-- Upper-right block identity `Φ_{2,12}(t) = ∫₀ᵗ H_m(s)' ds` for the second Van Loan
exponential. -/
theorem matExpPhi2_toBlocks₁₂ [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (μ t : ℝ) :
    (matExpPhi2 Ac V B1c B2c μ t).toBlocks₁₂ =
      (let _ : NormedAddCommGroup (Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ) :=
        Matrix.frobeniusNormedAddCommGroup
      let _ : NormedSpace ℝ (Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ) :=
        Matrix.frobeniusNormedSpace
      ∫ s in (0 : ℝ)..t, (tdHm Ac V B1c B2c μ s)ᵀ) := by
  let L := tdHcm Ac V B1c B2c μ
  rw [matExpPhi2_def, matExpGen2_def, Matrix.fromBlocks_smul, smul_zero,
    Matrix.toBlocks₁₂_exp_fromBlocks_zero₂₁]
  have hLHS_cont : Continuous fun u : ℝ ↦
      exp ((1 - u) • (0 : Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ)) *
        (t • (1 : Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ)) * exp (u • (t • Lᵀ)) :=
    continuous_mat_mul' (continuous_mat_mul'
      (continuous_exp_affine_mat 0 (continuous_const.sub continuous_id)) continuous_const)
      (continuous_exp_affine_mat (t • Lᵀ) continuous_id)
  have hRHS_cont : Continuous fun s : ℝ ↦ (tdHm Ac V B1c B2c μ s)ᵀ :=
    continuous_mat_transpose' (continuous_tdHm Ac V B1c B2c μ)
  ext i j
  rw [intervalIntegral_linfty_apply hLHS_cont 0 1 i j,
    intervalIntegral_frobenius_apply hRHS_cont 0 t i j]
  by_cases ht0 : t = 0
  · subst ht0
    open scoped Matrix.Norms.L2Operator in
    simp
  · have hstep : ∀ u : ℝ,
        (exp ((1 - u) • (0 : Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ)) *
          (t • (1 : Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ)) *
          exp (u • (t • Lᵀ))) i j =
          t * (tdHm Ac V B1c B2c μ (u * t))ᵀ i j := fun u ↦ by
      open scoped Matrix.Norms.L2Operator in
      rw [smul_zero, exp_zero, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul,
        ← Matrix.transpose_smul, Matrix.exp_transpose, ← tdHm_def, Matrix.smul_apply, smul_eq_mul]
    simp_rw [hstep, intervalIntegral.integral_const_mul]
    have hsub : (∫ u in (0 : ℝ)..1, (tdHm Ac V B1c B2c μ (u * t))ᵀ i j) =
        t⁻¹ * ∫ s in (0 : ℝ)..t, (tdHm Ac V B1c B2c μ s)ᵀ i j := by
      simpa [zero_mul, one_mul, smul_eq_mul] using
        intervalIntegral.integral_comp_mul_right
          (fun s ↦ (tdHm Ac V B1c B2c μ s)ᵀ i j) ht0 (a := 0) (b := 1)
    rw [hsub, ← mul_assoc, mul_inv_cancel₀ ht0, one_mul]

/-- Full block-matrix decomposition of `Φ₂(t)` into `[[I, ∫₀ᵗ H_m(s)' ds], [0, H_m(t)']]`. -/
theorem matExpPhi2_eq_fromBlocks [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (μ t : ℝ) :
    matExpPhi2 Ac V B1c B2c μ t =
      Matrix.fromBlocks 1
        ((matExpPhi2 Ac V B1c B2c μ t).toBlocks₁₂)
        0
        ((tdHm Ac V B1c B2c μ t)ᵀ) := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks (matExpPhi2 Ac V B1c B2c μ t)]
  rw [matExpPhi2_toBlocks₁₁, matExpPhi2_toBlocks₂₁, matExpPhi2_toBlocks₂₂]

/-- Agreement of the third matrix exponential `Φ₃(t)` with the three-block transition matrix
`H(t) = exp (t • H_c)`. -/
theorem matExpPhi3_eq_tdH [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (t : ℝ) :
    matExpPhi3 Ac V B1c B2c t = tdH Ac V B1c B2c t := by
  rw [matExpPhi3_def, tdH_def]

/-- Block-diagonal decomposition `Φ₃(t) = diag(H₁(t), H₂(t), H₃(t))` across the three generator
blocks. -/
theorem matExpPhi3_eq_blockDiagonal [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (t : ℝ) :
    matExpPhi3 Ac V B1c B2c t =
      Matrix.blockDiagonal (fun k ↦ exp (t • tdHcBlocks Ac V B1c B2c k)) := by
  rw [matExpPhi3_eq_tdH, tdH_eq_blockDiagonal]

end BlockEvaluations

/-! ### 3. Extraction of discrete-time state-space and discounted stage-cost matrices -/

section DiscreteExtraction

variable {ιx ιu ιz : Type*}

/-- State-input transition matrix `Γ(t) = E₁ Φ₃(t) E₂` extracted from the third matrix
exponential. -/
noncomputable def matExpGamma [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (t : ℝ) :
    Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ :=
  tdE1 (ιx ⊕ ιu) * matExpPhi3 Ac V B1c B2c t * tdE2 (ιx ⊕ ιu)

/-- Definitional unfolding of `matExpGamma`. -/
lemma matExpGamma_def [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (t : ℝ) :
    matExpGamma Ac V B1c B2c t =
      tdE1 (ιx ⊕ ιu) * matExpPhi3 Ac V B1c B2c t * tdE2 (ιx ⊕ ιu) := by rfl

/-- Discrete-time state-transition matrix `A = Γ(Ts)_{11}` extracted from the upper-left block of
`matExpGamma`. -/
noncomputable def matExpA [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (Ts : ℝ) :
    Matrix ιx ιx ℝ :=
  (matExpGamma Ac V B1c B2c Ts).toBlocks₁₁

/-- Definitional unfolding of `matExpA`. -/
lemma matExpA_def [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (Ts : ℝ) :
    matExpA Ac V B1c B2c Ts = (matExpGamma Ac V B1c B2c Ts).toBlocks₁₁ := by rfl

/-- Discrete-time combined input matrix `B_o = Γ(Ts)_{12}` extracted from the upper-right block of
`matExpGamma`. -/
noncomputable def matExpBo [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (Ts : ℝ) :
    Matrix ιx ιu ℝ :=
  (matExpGamma Ac V B1c B2c Ts).toBlocks₁₂

/-- Definitional unfolding of `matExpBo`. -/
lemma matExpBo_def [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (Ts : ℝ) :
    matExpBo Ac V B1c B2c Ts = (matExpGamma Ac V B1c B2c Ts).toBlocks₁₂ := by rfl

/-- Discrete-time discounted cross-weight matrix `M = E₂' Φ_{2,12}(Ts) E₁' M̄_c` extracted from
the second Van Loan matrix exponential. -/
noncomputable def matExpM [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιz]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Do : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (μ Ts : ℝ) :
    Matrix (ιx ⊕ ιu) ιz ℝ :=
  (tdE2 (ιx ⊕ ιu))ᵀ * (matExpPhi2 Ac V B1c B2c μ Ts).toBlocks₁₂ *
    (tdE1 (ιx ⊕ ιu))ᵀ * tdBarMc Cc Do Qc

/-- Definitional unfolding of `matExpM`. -/
lemma matExpM_def [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu] [Fintype ιz]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Do : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (μ Ts : ℝ) :
    matExpM Ac V B1c B2c Cc Do Qc μ Ts =
      (tdE2 (ιx ⊕ ιu))ᵀ * (matExpPhi2 Ac V B1c B2c μ Ts).toBlocks₁₂ *
        (tdE1 (ιx ⊕ ιu))ᵀ * tdBarMc Cc Do Qc := by rfl

/-- Discrete-time discounted quadratic weight matrix `Q = E₂' Φ_{1,22}(Ts)' Φ_{1,12}(Ts) E₂`
extracted from the first Van Loan matrix exponential. -/
noncomputable def matExpQ [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιz]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Do : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (μ Ts : ℝ) :
    Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ :=
  (tdE2 (ιx ⊕ ιu))ᵀ * ((matExpPhi1 Ac V B1c B2c Cc Do Qc μ Ts).toBlocks₂₂)ᵀ *
    (matExpPhi1 Ac V B1c B2c Cc Do Qc μ Ts).toBlocks₁₂ * tdE2 (ιx ⊕ ιu)

/-- Definitional unfolding of `matExpQ`. -/
lemma matExpQ_def [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu] [Fintype ιz]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Do : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (μ Ts : ℝ) :
    matExpQ Ac V B1c B2c Cc Do Qc μ Ts =
      (tdE2 (ιx ⊕ ιu))ᵀ * ((matExpPhi1 Ac V B1c B2c Cc Do Qc μ Ts).toBlocks₂₂)ᵀ *
        (matExpPhi1 Ac V B1c B2c Cc Do Qc μ Ts).toBlocks₁₂ * tdE2 (ιx ⊕ ιu) := by rfl

/-- Exactness of `matExpGamma` with respect to the analytic state-input transition matrix
`tdGamma`. -/
theorem matExpGamma_eq_tdGamma [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (Ts : ℝ) :
    matExpGamma Ac V B1c B2c Ts = tdGamma Ac V B1c B2c Ts := by
  rw [matExpGamma_def, matExpPhi3_eq_tdH, ← tdGamma_eq_E1_H_E2]

/-- Exactness of the extracted state matrix `matExpA` with respect to `tdA`. -/
theorem matExpA_eq_tdA [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (Ts : ℝ) :
    matExpA Ac V B1c B2c Ts = tdA Ac Ts := by
  rw [matExpA_def, matExpGamma_eq_tdGamma, tdGamma_def, Matrix.toBlocks_fromBlocks₁₁]

/-- Exactness of the extracted input matrix `matExpBo` with respect to `tdBo`. -/
theorem matExpBo_eq_tdBo [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) (Ts : ℝ) :
    matExpBo Ac V B1c B2c Ts = tdBo Ac V B1c B2c Ts := by
  rw [matExpBo_def, matExpGamma_eq_tdGamma, tdGamma_def, Matrix.toBlocks_fromBlocks₁₂]

/-- Exactness of the extracted cross-weight matrix `matExpM` with respect to `tdM`. -/
theorem matExpM_eq_tdM [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιz]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Do : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (μ Ts : ℝ) :
    matExpM Ac V B1c B2c Cc Do Qc μ Ts = tdM Ac V B1c B2c Cc Do Qc μ Ts := by
  have hHm_cont : Continuous fun s : ℝ ↦ (tdHm Ac V B1c B2c μ s)ᵀ :=
    continuous_mat_transpose' (continuous_tdHm Ac V B1c B2c μ)
  have hL_cont : Continuous fun s : ℝ ↦
      (tdE2 (ιx ⊕ ιu))ᵀ * (tdHm Ac V B1c B2c μ s)ᵀ :=
    continuous_mat_mul' continuous_const hHm_cont
  have hL2_cont : Continuous fun s : ℝ ↦
      (tdE2 (ιx ⊕ ιu))ᵀ * (tdHm Ac V B1c B2c μ s)ᵀ * (tdE1 (ιx ⊕ ιu))ᵀ :=
    continuous_mat_mul' hL_cont continuous_const
  rw [matExpM_def, matExpPhi2_toBlocks₁₂,
    mul_intervalIntegral_frobenius (tdE2 (ιx ⊕ ιu))ᵀ hHm_cont 0 Ts,
    intervalIntegral_frobenius_mul hL_cont (tdE1 (ιx ⊕ ιu))ᵀ 0 Ts,
    intervalIntegral_frobenius_mul hL2_cont (tdBarMc Cc Do Qc) 0 Ts, tdM_def]
  have hfun :
      (fun u : ℝ ↦
        (tdE2 (ιx ⊕ ιu))ᵀ * (tdHm Ac V B1c B2c μ u)ᵀ * (tdE1 (ιx ⊕ ιu))ᵀ * tdBarMc Cc Do Qc) =
        fun s : ℝ ↦ (tdGammam Ac V B1c B2c μ s)ᵀ * tdBarMc Cc Do Qc :=
    funext fun s ↦ by
      rw [tdGammam_def, Matrix.transpose_mul, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
  rw [hfun]

/-- Exactness of the extracted quadratic weight matrix `matExpQ` with respect to `tdQ`. -/
theorem matExpQ_eq_tdQ [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιz]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Do : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (μ Ts : ℝ) :
    matExpQ Ac V B1c B2c Cc Do Qc μ Ts = tdQ Ac V B1c B2c Cc Do Qc μ Ts := by
  rw [matExpQ_def, matExpPhi1_toBlocks₂₂, matExpPhi1_toBlocks₁₂]
  have hcancel : (tdHq Ac V B1c B2c μ Ts)ᵀ * (tdHq Ac V B1c B2c μ (-Ts))ᵀ = 1 := by
    open scoped Matrix.Norms.L2Operator in
    rw [← Matrix.transpose_mul, tdHq_def, tdHq_def, neg_smul, Matrix.exp_neg_mul_exp,
      Matrix.transpose_one]
  let J :=
    (let _ : NormedAddCommGroup (Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ) :=
      Matrix.frobeniusNormedAddCommGroup
    let _ : NormedSpace ℝ (Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ) :=
      Matrix.frobeniusNormedSpace
    ∫ s in (0 : ℝ)..Ts,
      (tdHq Ac V B1c B2c μ s)ᵀ * (tdE1 (ιx ⊕ ιu))ᵀ * tdBarQc Cc Do Qc * tdE1 (ιx ⊕ ιu) *
        tdHq Ac V B1c B2c μ s)
  have hassoc :
      (tdE2 (ιx ⊕ ιu))ᵀ * (tdHq Ac V B1c B2c μ Ts)ᵀ *
          ((tdHq Ac V B1c B2c μ (-Ts))ᵀ * J) * tdE2 (ιx ⊕ ιu) =
        (tdE2 (ιx ⊕ ιu))ᵀ * J * tdE2 (ιx ⊕ ιu) := by
    calc
      (tdE2 (ιx ⊕ ιu))ᵀ * (tdHq Ac V B1c B2c μ Ts)ᵀ *
          ((tdHq Ac V B1c B2c μ (-Ts))ᵀ * J) * tdE2 (ιx ⊕ ιu) =
          (tdE2 (ιx ⊕ ιu))ᵀ *
            (((tdHq Ac V B1c B2c μ Ts)ᵀ * (tdHq Ac V B1c B2c μ (-Ts))ᵀ) * J) *
            tdE2 (ιx ⊕ ιu) := by
        simp only [Matrix.mul_assoc]
      _ = (tdE2 (ιx ⊕ ιu))ᵀ * J * tdE2 (ιx ⊕ ιu) := by
        rw [hcancel, Matrix.one_mul]
  change (tdE2 (ιx ⊕ ιu))ᵀ * (tdHq Ac V B1c B2c μ Ts)ᵀ *
      ((tdHq Ac V B1c B2c μ (-Ts))ᵀ * J) * tdE2 (ιx ⊕ ιu) = _
  rw [hassoc]
  have hHq_cont : Continuous (tdHq Ac V B1c B2c μ) := continuous_tdHq Ac V B1c B2c μ
  have hint_cont : Continuous fun s : ℝ ↦
      (tdHq Ac V B1c B2c μ s)ᵀ * (tdE1 (ιx ⊕ ιu))ᵀ * tdBarQc Cc Do Qc * tdE1 (ιx ⊕ ιu) *
        tdHq Ac V B1c B2c μ s :=
    continuous_mat_mul' (continuous_mat_mul' (continuous_mat_mul' (continuous_mat_mul'
      (continuous_mat_transpose' hHq_cont) continuous_const) continuous_const) continuous_const)
      hHq_cont
  dsimp only [J]
  rw [mul_intervalIntegral_frobenius (tdE2 (ιx ⊕ ιu))ᵀ hint_cont 0 Ts,
    intervalIntegral_frobenius_mul (continuous_mat_mul' continuous_const hint_cont)
      (tdE2 (ιx ⊕ ιu)) 0 Ts, tdQ_def]
  have hfun :
      (fun u : ℝ ↦
        (tdE2 (ιx ⊕ ιu))ᵀ *
          ((tdHq Ac V B1c B2c μ u)ᵀ * (tdE1 (ιx ⊕ ιu))ᵀ * tdBarQc Cc Do Qc *
            tdE1 (ιx ⊕ ιu) * tdHq Ac V B1c B2c μ u) * tdE2 (ιx ⊕ ιu)) =
        fun s : ℝ ↦
          (tdGammaq Ac V B1c B2c μ s)ᵀ * tdBarQc Cc Do Qc * tdGammaq Ac V B1c B2c μ s :=
    funext fun s ↦ by
      rw [tdGammaq_def, Matrix.transpose_mul, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
  rw [hfun]

/-- Combined exactness theorem: the Van Loan matrix-exponential formulas reproduce all five
analytic time-delay discretization matrices `(tdGamma, tdA, tdBo, tdM, tdQ)` at sampling period
`Ts`. -/
theorem matExp_eq_td_solutions [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιz]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Do : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (μ Ts : ℝ) :
    matExpGamma Ac V B1c B2c Ts = tdGamma Ac V B1c B2c Ts ∧
      matExpA Ac V B1c B2c Ts = tdA Ac Ts ∧
      matExpBo Ac V B1c B2c Ts = tdBo Ac V B1c B2c Ts ∧
      matExpM Ac V B1c B2c Cc Do Qc μ Ts = tdM Ac V B1c B2c Cc Do Qc μ Ts ∧
      matExpQ Ac V B1c B2c Cc Do Qc μ Ts = tdQ Ac V B1c B2c Cc Do Qc μ Ts :=
  ⟨matExpGamma_eq_tdGamma Ac V B1c B2c Ts,
    matExpA_eq_tdA Ac V B1c B2c Ts,
    matExpBo_eq_tdBo Ac V B1c B2c Ts,
    matExpM_eq_tdM Ac V B1c B2c Cc Do Qc μ Ts,
    matExpQ_eq_tdQ Ac V B1c B2c Cc Do Qc μ Ts⟩

/-- Symmetry of the extracted quadratic cost matrix `matExpQ` whenever `Qc` is symmetric. -/
theorem matExpQ_transpose_eq [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιz]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Do : Matrix ιz ιu ℝ) {Qc : Matrix ιz ιz ℝ} (hQc : Qcᵀ = Qc)
    (μ Ts : ℝ) :
    (matExpQ Ac V B1c B2c Cc Do Qc μ Ts)ᵀ = matExpQ Ac V B1c B2c Cc Do Qc μ Ts := by
  rw [matExpQ_eq_tdQ, tdQ_def]
  have hGq_eq : tdGammaq Ac V B1c B2c μ =
      fun t ↦ tdE1 (ιx ⊕ ιu) * tdHq Ac V B1c B2c μ t * tdE2 (ιx ⊕ ιu) :=
    funext (tdGammaq_def Ac V B1c B2c μ)
  have hGq : Continuous (tdGammaq Ac V B1c B2c μ) := by
    rw [hGq_eq]
    exact continuous_mat_mul'
      (continuous_mat_mul' continuous_const (continuous_tdHq Ac V B1c B2c μ)) continuous_const
  have hint_cont : Continuous fun s : ℝ ↦
      (tdGammaq Ac V B1c B2c μ s)ᵀ * tdBarQc Cc Do Qc * tdGammaq Ac V B1c B2c μ s :=
    continuous_mat_mul' (continuous_mat_mul' (continuous_mat_transpose' hGq) continuous_const) hGq
  have hBarQc_symm : (tdBarQc Cc Do Qc)ᵀ = tdBarQc Cc Do Qc := by
    rw [tdBarQc_eq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hQc,
      Matrix.mul_assoc]
  ext i j
  rw [Matrix.transpose_apply, intervalIntegral_frobenius_apply hint_cont 0 Ts j i,
    intervalIntegral_frobenius_apply hint_cont 0 Ts i j]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hterm :
      ((tdGammaq Ac V B1c B2c μ s)ᵀ * tdBarQc Cc Do Qc * tdGammaq Ac V B1c B2c μ s)ᵀ =
        (tdGammaq Ac V B1c B2c μ s)ᵀ * tdBarQc Cc Do Qc * tdGammaq Ac V B1c B2c μ s := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hBarQc_symm,
      Matrix.mul_assoc]
  exact congr_fun (congr_fun hterm i) j

/-- Single-interval discounted stage-cost identity expressed directly in terms of the Van Loan
matrix-exponential outputs `matExpGamma`, `matExpQ`, and `matExpM`. -/
theorem matExp_model_stage_cost_eq [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιz]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Do : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (hQc : Qcᵀ = Qc)
    {μ : ℝ} (hμ : 0 < μ) (Ts t_k : ℝ)
    (x_k : ιx → ℝ) (uTilde_k : ιu → ℝ) (zBar_k : ιz → ℝ) :
    let xuk := Sum.elim x_k uTilde_k
    let zModel : ℝ → ιz → ℝ := fun s ↦ Matrix.fromCols Cc Do *ᵥ (matExpGamma Ac V B1c B2c s *ᵥ xuk)
    (∫ s in (0 : ℝ)..Ts, noDelayStageCost μ Qc (t_k + s) (zModel s - zBar_k)) =
      noDelayDiscreteStageCost μ Ts t_k
        (matExpQ Ac V B1c B2c Cc Do Qc μ Ts) (matExpM Ac V B1c B2c Cc Do Qc μ Ts)
        Qc x_k uTilde_k zBar_k := by
  intro xuk zModel
  have hz : zModel = fun s ↦ Matrix.fromCols Cc Do *ᵥ (tdGamma Ac V B1c B2c s *ᵥ xuk) := by
    funext s
    dsimp only [zModel]
    rw [matExpGamma_eq_tdGamma]
  rw [hz, matExpQ_eq_tdQ, matExpM_eq_tdM]
  exact prop2_model_stage_cost_eq Ac V B1c B2c Cc Do Qc hQc hμ Ts t_k x_k uTilde_k zBar_k

/-- Zero-delay collapse: when the fractional-delay diagonal matrix vanishes (`V = 0`), the
Van Loan matrix-exponential outputs `(matExpGamma, matExpA, matExpBo, matExpM, matExpQ)` coincide
with the delay-free discretization matrices
`(noDelayGamma, noDelayA, noDelayB, noDelayM, noDelayQ)`. -/
theorem matExp_zero_delay_eq_noDelay [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιz]
    (Ac : Matrix ιx ιx ℝ) (Bc B2c : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Dc : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (μ Ts : ℝ) :
    matExpGamma Ac 0 Bc B2c Ts = noDelayGamma Ac Bc Ts ∧
      matExpA Ac 0 Bc B2c Ts = noDelayA Ac Ts ∧
      matExpBo Ac 0 Bc B2c Ts = noDelayB Ac Bc Ts ∧
      matExpM Ac 0 Bc B2c Cc Dc Qc μ Ts = noDelayM Ac Bc Cc Dc Qc μ Ts ∧
      matExpQ Ac 0 Bc B2c Cc Dc Qc μ Ts = noDelayQ Ac Bc Cc Dc Qc μ Ts := by
  obtain ⟨_, _, hBo, hGamma, _, _, hQ, hM⟩ :=
    remark2_zero_delay_reduction Ac Bc B2c Cc Dc Qc μ Ts
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [matExpGamma_eq_tdGamma, hGamma]
  · rw [matExpA_eq_tdA, tdA_def, noDelayA_def]
  · rw [matExpBo_eq_tdBo, hBo]
  · rw [matExpM_eq_tdM, hM]
  · rw [matExpQ_eq_tdQ, hQ]

end DiscreteExtraction

end Papers.arxiv_2407_18769
