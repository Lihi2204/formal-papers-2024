module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Motta, Kevin J. Sung, James Shee,
   "Quantum algorithms for the variational optimization of correlated electronic states with
   stochastic reconfiguration and the linear method", arXiv:2408.01833,
   https://arxiv.org/abs/2408.01833. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Algebra.Involution
public import CslibFrontier.Foundations.Quantum.Pauli
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Papers.arxiv_2408_01833.PauliChannels
public import Papers.arxiv_2408_01833.VariationalOpt

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The LUCJ Ansatz, Elementary Gates, Jordan–Wigner Symmetries, and Binary Projectors

This module formalizes Section III (`main.tex`, lines 171–239,
Eqs. `eq:xxyy_gate`, `eq:p_gate`, `eq:nn_gate`, parameter and gate counts, and generator
decompositions in `main.tex:437–439`) and Section V.B (`main.tex`, lines 665–715, Eq. `eq:z2_proj`
binary symmetry projectors and Jordan–Wigner spin-parity / inversion generators) of Motta, Sung,
and Shee (`arXiv:2408.01833`).

## Main definitions

* `Papers.arxiv_2408_01833.pauliY`, `Papers.arxiv_2408_01833.twoQubitTensor`: Pauli `Y` and
  two-qubit tensor products on `Fin 2 → Bool`, complementing `Cslib.Quantum.pauliX` and
  `Cslib.Quantum.pauliZ`.
* `Papers.arxiv_2408_01833.gateP`, `Papers.arxiv_2408_01833.gateNN`,
  `Papers.arxiv_2408_01833.gateXXYY` (and generators `genP`, `genNN`, `genXXYY`): the three
  elementary unitary gates (`Gate 1`, `Gate 2`) of the LUCJ circuit.
* `Papers.arxiv_2408_01833.fermionCreate`, `Papers.arxiv_2408_01833.fermionDestroy`,
  `Papers.arxiv_2408_01833.numberOp`: Jordan–Wigner fermionic operators on `2N` spin-orbitals.
* `Papers.arxiv_2408_01833.lucjK`, `Papers.arxiv_2408_01833.lucjJ`,
  `Papers.arxiv_2408_01833.lucjUnitary`: the `L`-layer LUCJ unitary ansatz (`main.tex:175–182`).
* `Papers.arxiv_2408_01833.binarySymmetryProj`: binary symmetry projector
  `Π̂_s = ∏_{k=1}^g (I + s_k P_k) / 2` (Eq. `eq:z2_proj`, `main.tex:686`).
* `Papers.arxiv_2408_01833.spinParityOp`, `Papers.arxiv_2408_01833.inversionOp`: concrete
  Jordan–Wigner symmetry generators (`main.tex:693, 698`).

## Main results

* `Papers.arxiv_2408_01833.exp_genP_eq_gatePMat`,
  `Papers.arxiv_2408_01833.exp_genNN_eq_gateNNMat`,
  `Papers.arxiv_2408_01833.exp_genXXYY_eq_gateXXYYMat`: exact exponential identities
  `U_g(α) = exp (i α B_g)` and degree-1 trigonometric decompositions for all three LUCJ gates.
* `Papers.arxiv_2408_01833.source_xxyy_gate_counterexample`: counterexample to the literal
  matrix printed in Eq. `eq:xxyy_gate` (`main.tex:195–202`), showing it is singular (`det = 0`)
  and non-unitary at `α = π / 4`.
* `Papers.arxiv_2408_01833.fermion_car_anticommute`,
  `Papers.arxiv_2408_01833.lucjUnitary_mem_unitaryGroup`,
  `Papers.arxiv_2408_01833.lucjUnitary_commute_totalNumber`,
  `Papers.arxiv_2408_01833.lucjUnitary_commute_spinZ`: CAR verification, unitarity, and
  commutation of the LUCJ ansatz with `N̂` and `Ŝ_z` (`main.tex:670`).
* `Papers.arxiv_2408_01833.lucj_param_count_eq`, `Papers.arxiv_2408_01833.lucj_gate_count_eq`:
  exact parameter count `(L + 1) N² + L (|S| + |S'|)` and gate count
  `(L + 1) 2 N² + L (|S| + 2|S'|)` (`main.tex:184, 232`).
* `Papers.arxiv_2408_01833.binarySymmetryProj_mul_self`,
  `Papers.arxiv_2408_01833.binarySymmetryProj_eq_sum_subsets`,
  `Papers.arxiv_2408_01833.projectedEnergy_eq`: idempotence, completeness, `2^g`-term Pauli
  expansion, and projected variational energy identity (`main.tex:685–713`).
-/

public section

namespace Papers.arxiv_2408_01833

open Complex Matrix Finset
open Cslib.Quantum (Gate pauliX pauliZ pauliZPow signProj)
open Cslib.BitString (signVal)
open scoped Matrix.Norms.L2Operator

section ExponentialForms

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Closed-form matrix exponential for a tripotent generator `B` (`B * B * B = B`):
`exp ((I * α) • B) = (1 - B * B) + cos α • (B * B) + (I * sin α) • B`. -/
theorem exp_I_smul_tripotent {B : Matrix ι ι ℂ} (hB : B * B * B = B) (α : ℝ) :
    NormedSpace.exp ((I * (α : ℂ)) • B) =
      (1 - B * B) + (Complex.cos α) • (B * B) + (I * Complex.sin α) • B := by
  let A : Matrix ι ι ℂ := I • B
  let P : Matrix ι ι ℂ := B * B
  let g : ℝ → Matrix ι ι ℂ := fun t ↦
    (1 - P) + (Complex.cos t) • P + (Complex.sin t) • A
  let f : ℝ → Matrix ι ι ℂ := fun t ↦ NormedSpace.exp ((-t) • A) * g t
  have hA_one_sub : A * (1 - P) = 0 := by
    have hBP : B * P = B := by rw [show P = B * B from rfl, ← mul_assoc, hB]
    simp only [A, smul_mul_assoc, mul_sub, mul_one, hBP, sub_self]
  have hAP : A * P = A := by
    have hBP : B * P = B := by rw [show P = B * B from rfl, ← mul_assoc, hB]
    simp only [A, smul_mul_assoc, hBP]
  have hA2 : A * A = -P := by
    simp only [A, P, smul_mul_smul_comm, Complex.I_mul_I, neg_smul, one_smul]
  have hf_deriv : ∀ t : ℝ, HasDerivAt f 0 t := fun t ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • (-A)))
        (NormedSpace.exp (t • (-A)) * (-A)) t :=
      hasDerivAt_exp_smul_const (-A) t
    have h1' : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((-u) • A))
        (NormedSpace.exp ((-t) • A) * (-A)) t := by
      have heq : (fun u : ℝ ↦ NormedSpace.exp (u • (-A))) =
          (fun u : ℝ ↦ NormedSpace.exp ((-u) • A)) := by
        ext u i j; simp [smul_neg, neg_smul]
      rw [heq] at h1
      simpa [smul_neg, neg_smul] using h1
    have hcos : HasDerivAt (fun u : ℝ ↦ (Complex.cos (u : ℂ)) • P)
        ((-Complex.sin (t : ℂ)) • P) t := by
      have hc : HasDerivAt (fun u : ℝ ↦ Complex.cos (u : ℂ)) (-Complex.sin (t : ℂ)) t := by
        simpa [Complex.ofReal_cos, Complex.ofReal_sin] using (Real.hasDerivAt_cos t).ofReal_comp
      simpa using hc.smul_const P
    have hsin : HasDerivAt (fun u : ℝ ↦ (Complex.sin (u : ℂ)) • A)
        ((Complex.cos (t : ℂ)) • A) t := by
      have hs : HasDerivAt (fun u : ℝ ↦ Complex.sin (u : ℂ)) (Complex.cos (t : ℂ)) t := by
        simpa [Complex.ofReal_cos, Complex.ofReal_sin] using (Real.hasDerivAt_sin t).ofReal_comp
      simpa using hs.smul_const A
    have hprod := h1'.mul ((hcos.const_add (1 - P)).add hsin)
    have hzero :
        NormedSpace.exp ((-t) • A) * (-A) * g t +
          NormedSpace.exp ((-t) • A) * ((-Complex.sin (t : ℂ)) • P + (Complex.cos (t : ℂ)) • A) =
        0 := by
      rw [mul_assoc, ← mul_add]
      have hinner :
          (-A) * g t + ((-Complex.sin (t : ℂ)) • P + (Complex.cos (t : ℂ)) • A) = 0 := by
        simp only [g, neg_mul, mul_add, mul_smul_comm, hA_one_sub, hAP, hA2, smul_neg, neg_neg]
        ext i j
        simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.zero_apply]
        ring
      rw [hinner, mul_zero]
    convert hprod using 1
    exact hzero.symm
  have hf_const : f α = f 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hf_deriv t).differentiableAt)
      (fun t ↦ (hf_deriv t).deriv) α 0
  have hf0 : f 0 = 1 := by simp [f, g]
  have hcomm : Commute (α • A) ((-α) • A) := by simp [Commute, SemiconjBy]
  have hcancel : NormedSpace.exp (α • A) * NormedSpace.exp ((-α) • A) = 1 := by
    rw [← Matrix.exp_add_of_commute (α • A) ((-α) • A) hcomm]
    simp
  have hstep := congrArg (NormedSpace.exp (α • A) * ·) (hf_const.trans hf0)
  dsimp only [f] at hstep
  rw [← mul_assoc, hcancel, one_mul, mul_one] at hstep
  have hAeq : α • A = (I * (α : ℂ)) • B := by
    rw [show A = I • B from rfl, ← Complex.coe_smul, smul_smul, mul_comm]
  rw [← hAeq, ← hstep]
  simp [g, A, P, smul_smul, mul_comm]

/-- Closed-form matrix exponential for an idempotent generator `B` (`B * B = B`):
`exp ((I * α) • B) = (1 - B) + cos α • B + (I * sin α) • B`. -/
theorem exp_I_smul_idempotent {B : Matrix ι ι ℂ} (hB : B * B = B) (α : ℝ) :
    NormedSpace.exp ((I * (α : ℂ)) • B) =
      (1 - B) + (Complex.cos α) • B + (I * Complex.sin α) • B := by
  have h3 : B * B * B = B := by rw [hB, hB]
  simpa only [hB] using exp_I_smul_tripotent h3 α

end ExponentialForms

section ElementaryGates

/-- Single-qubit Pauli `Y = [[0, -i], [i, 0]]` on `Bool`, complementing `Cslib.Quantum.pauliX`
and `Cslib.Quantum.pauliZ`. -/
noncomputable def pauliY : Matrix Bool Bool ℂ :=
  fun b c ↦ if b = !c then (if b then I else -I) else 0

@[simp] theorem pauliY_apply (b c : Bool) :
    pauliY b c = if b = !c then (if b then I else -I) else 0 := by
  rfl

/-- `pauliY` is Hermitian. -/
theorem pauliY_isHermitian : pauliY.IsHermitian := by
  ext b c; cases b <;> cases c <;> simp [Matrix.conjTranspose_apply]

/-- `pauliY` squares to the identity. -/
theorem pauliY_mul_self : pauliY * pauliY = 1 := by
  ext b c; cases b <;> cases c <;> simp [Matrix.mul_apply]

/-- Lift a single-qubit matrix `Matrix Bool Bool ℂ` to `Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ`. -/
def oneQubitMat (A : Matrix Bool Bool ℂ) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  fun y x ↦ A (y 0) (x 0)

@[simp] theorem oneQubitMat_apply (A : Matrix Bool Bool ℂ) (y x : Fin 1 → Bool) :
    oneQubitMat A y x = A (y 0) (x 0) := by
  rfl

/-- Two-qubit tensor product `A ⊗ B` on `Fin 2 → Bool`. -/
def twoQubitTensor (A B : Matrix Bool Bool ℂ) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  fun y x ↦ A (y 0) (x 0) * B (y 1) (x 1)

@[simp] theorem twoQubitTensor_apply (A B : Matrix Bool Bool ℂ) (y x : Fin 2 → Bool) :
    twoQubitTensor A B y x = A (y 0) (x 0) * B (y 1) (x 1) := by
  rfl

private lemma sum_fin1_bool (f : (Fin 1 → Bool) → ℂ) :
    ∑ z : Fin 1 → Bool, f z = f (fun _ ↦ false) + f (fun _ ↦ true) := by
  let e : Bool ≃ (Fin 1 → Bool) :=
    { toFun := fun b _ ↦ b
      invFun := fun z ↦ z 0
      left_inv := fun _ ↦ rfl
      right_inv := fun z ↦ funext fun i ↦ by fin_cases i; rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_bool, add_comm]
  rfl

private lemma sum_fin2_bool (f : (Fin 2 → Bool) → ℂ) :
    ∑ z : Fin 2 → Bool, f z =
      f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
  let e : Bool × Bool ≃ (Fin 2 → Bool) :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun z ↦ (z 0, z 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun z ↦ funext fun i ↦ by fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, e, Equiv.coe_fn_mk]
  ring

/-- Multiplicativity of `twoQubitTensor`. -/
theorem twoQubitTensor_mul (A B C D : Matrix Bool Bool ℂ) :
    twoQubitTensor A B * twoQubitTensor C D = twoQubitTensor (A * C) (B * D) := by
  ext y x
  rw [Matrix.mul_apply, sum_fin2_bool]
  simp only [twoQubitTensor_apply, Matrix.mul_apply, Fintype.sum_bool, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- Conjugate transpose of `twoQubitTensor`. -/
theorem twoQubitTensor_conjTranspose (A B : Matrix Bool Bool ℂ) :
    (twoQubitTensor A B)ᴴ = twoQubitTensor Aᴴ Bᴴ := by
  ext y x
  simp [Matrix.conjTranspose_apply, twoQubitTensor_apply]

/-- `twoQubitTensor 1 1 = 1`. -/
theorem twoQubitTensor_one : twoQubitTensor (1 : Matrix Bool Bool ℂ) 1 = 1 := by
  ext y x
  simp only [twoQubitTensor_apply, Matrix.one_apply]
  by_cases h0 : y 0 = x 0 <;> by_cases h1 : y 1 = x 1
  · have hyx : y = x := funext fun i ↦ by fin_cases i <;> assumption
    simp [hyx]
  · have hyx : y ≠ x := fun h ↦ h1 (congrFun h 1)
    simp [h1, hyx]
  · have hyx : y ≠ x := fun h ↦ h0 (congrFun h 0)
    simp [h0, hyx]
  · have hyx : y ≠ x := fun h ↦ h0 (congrFun h 0)
    simp [h0, hyx]

/-- Generator `B_P = (1 - Z) / 2` of the phase gate `P(α)` (`main.tex:439`). -/
noncomputable def genP : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  (2⁻¹ : ℂ) • ((1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) - oneQubitMat pauliZ)

/-- Phase gate matrix `P(α) = diag(1, e^{iα})` (Eq. `eq:p_gate`, `main.tex:207–213`). -/
noncomputable def gatePMat (α : ℝ) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  Matrix.diagonal fun x ↦ if x 0 then Complex.exp (I * (α : ℂ)) else 1

/-- `genP` is Hermitian. -/
theorem genP_isHermitian : genP.IsHermitian := by
  have hZ1 : (oneQubitMat pauliZ)ᴴ = oneQubitMat pauliZ := by
    ext y x
    have hZ := Cslib.Quantum.pauliZ_isHermitian
    simpa [Matrix.conjTranspose_apply, oneQubitMat_apply] using
      congrFun (congrFun hZ.eq (y 0)) (x 0)
  rw [Matrix.IsHermitian, genP, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one, hZ1]
  simp

/-- `genP` is idempotent (`B_P² = B_P`). -/
theorem genP_mul_self : genP * genP = genP := by
  ext y x
  rw [Matrix.mul_apply, sum_fin1_bool]
  have hy : y = fun _ ↦ y 0 := funext fun i ↦ by fin_cases i; rfl
  have hx : x = fun _ ↦ x 0 := funext fun i ↦ by fin_cases i; rfl
  rw [hy, hx]
  cases y 0 <;> cases x 0 <;>
    simp [genP, Cslib.Quantum.pauliZ_apply, funext_iff];
    norm_num

/-- `exp (i α B_P) = P(α)` (matching Eq. `eq:p_gate` and `main.tex:437–439`). -/
theorem exp_genP_eq_gatePMat (α : ℝ) :
    NormedSpace.exp ((I * (α : ℂ)) • genP) = gatePMat α := by
  rw [exp_I_smul_idempotent genP_mul_self α]
  ext y x
  have hy : y = fun _ ↦ y 0 := funext fun i ↦ by fin_cases i; rfl
  have hx : x = fun _ ↦ x 0 := funext fun i ↦ by fin_cases i; rfl
  rw [hy, hx]
  have heuler : Complex.cos (α : ℂ) + I * Complex.sin (α : ℂ) = Complex.exp (I * (α : ℂ)) := by
    rw [show I * (α : ℂ) = (α : ℂ) * I from mul_comm _ _, Complex.exp_mul_I]; ring
  cases y 0 <;> cases x 0
  · simp [genP, gatePMat, Cslib.Quantum.pauliZ_apply]
  · simp [genP, gatePMat, Cslib.Quantum.pauliZ_apply, funext_iff]
  · simp [genP, gatePMat, Cslib.Quantum.pauliZ_apply, funext_iff]
  · simp only [genP, gatePMat, Cslib.Quantum.pauliZ_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.one_apply, Matrix.smul_apply, Matrix.diagonal_apply, oneQubitMat_apply,
      ↓reduceIte, smul_eq_mul]
    rw [← heuler]; ring

/-- `gatePMat α` is unitary (`Gate 1`). -/
theorem gatePMat_mem_unitaryGroup (α : ℝ) : gatePMat α ∈ Matrix.unitaryGroup (Fin 1 → Bool) ℂ := by
  rw [← exp_genP_eq_gatePMat α]
  exact exp_I_smul_mem_unitaryGroup genP_isHermitian α

/-- The 1-qubit phase gate `P(α) : Gate 1`. -/
noncomputable def gateP (α : ℝ) : Gate 1 :=
  ⟨gatePMat α, gatePMat_mem_unitaryGroup α⟩

/-- Generator `B_nn = (1 - Z₀)(1 - Z₁) / 4` of the density-density gate `U_nn(α)`
(`main.tex:439`). -/
noncomputable def genNN : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  (4⁻¹ : ℂ) • (twoQubitTensor 1 1 - twoQubitTensor pauliZ 1 -
    twoQubitTensor 1 pauliZ + twoQubitTensor pauliZ pauliZ)

/-- Density-density gate matrix `U_nn(α) = diag(1, 1, 1, e^{iα})` (Eq. `eq:nn_gate`,
`main.tex:218–226`). -/
noncomputable def gateNNMat (α : ℝ) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  Matrix.diagonal fun x ↦ if x 0 && x 1 then Complex.exp (I * (α : ℂ)) else 1

/-- Explicit diagonal entries of `genNN`: `1` on `|11⟩` and `0` elsewhere. -/
theorem genNN_eq_diagonal :
    genNN = Matrix.diagonal (fun x : Fin 2 → Bool ↦ if x 0 && x 1 then (1 : ℂ) else 0) := by
  ext y x
  have hy : y = ![y 0, y 1] := funext fun i ↦ by fin_cases i <;> rfl
  have hx : x = ![x 0, x 1] := funext fun i ↦ by fin_cases i <;> rfl
  rw [hy, hx]
  cases y 0 <;> cases y 1 <;> cases x 0 <;> cases x 1 <;>
    simp [genNN, Matrix.one_apply, Cslib.Quantum.pauliZ_apply, funext_iff];
    norm_num

/-- `genNN` is Hermitian. -/
theorem genNN_isHermitian : genNN.IsHermitian := by
  rw [genNN_eq_diagonal]
  ext y x
  simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst h; split_ifs <;> simp
  · simp [h, Ne.symm h]

/-- `genNN` is idempotent (`B_nn² = B_nn`). -/
theorem genNN_mul_self : genNN * genNN = genNN := by
  rw [genNN_eq_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; ext x; cases x 0 <;> cases x 1 <;> simp

/-- `exp (i α B_nn) = U_nn(α)` (matching Eq. `eq:nn_gate` and `main.tex:437–439`). -/
theorem exp_genNN_eq_gateNNMat (α : ℝ) :
    NormedSpace.exp ((I * (α : ℂ)) • genNN) = gateNNMat α := by
  rw [exp_I_smul_idempotent genNN_mul_self α, genNN_eq_diagonal]
  ext y x
  have heuler : Complex.cos (α : ℂ) + I * Complex.sin (α : ℂ) = Complex.exp (I * (α : ℂ)) := by
    rw [show I * (α : ℂ) = (α : ℂ) * I from mul_comm _ _, Complex.exp_mul_I]; ring
  by_cases hyx : y = x
  · subst hyx
    cases hy0 : y 0 <;> cases hy1 : y 1 <;> simp [gateNNMat, hy0, hy1, heuler]
  · simp [gateNNMat, hyx]

/-- `gateNNMat α` is unitary (`Gate 2`). -/
theorem gateNNMat_mem_unitaryGroup (α : ℝ) :
    gateNNMat α ∈ Matrix.unitaryGroup (Fin 2 → Bool) ℂ := by
  rw [← exp_genNN_eq_gateNNMat α]
  exact exp_I_smul_mem_unitaryGroup genNN_isHermitian α

/-- The 2-qubit density-density gate `U_nn(α) : Gate 2`. -/
noncomputable def gateNN (α : ℝ) : Gate 2 :=
  ⟨gateNNMat α, gateNNMat_mem_unitaryGroup α⟩

/-- Generator `B_{XX+YY} = (X ⊗ X + Y ⊗ Y) / 2` of the `XX+YY` gate (`main.tex:439`). -/
noncomputable def genXXYY : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  (2⁻¹ : ℂ) • (twoQubitTensor pauliX pauliX + twoQubitTensor pauliY pauliY)

/-- Repaired `XX+YY` gate matrix `exp (i α (X⊗X + Y⊗Y) / 2)` (repairing the off-diagonal sign in
Eq. `eq:xxyy_gate`, `main.tex:195–202`). -/
noncomputable def gateXXYYMat (α : ℝ) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  (1 - genXXYY * genXXYY) + (Complex.cos α) • (genXXYY * genXXYY) +
    (I * Complex.sin α) • genXXYY

/-- `genXXYY` is Hermitian. -/
theorem genXXYY_isHermitian : genXXYY.IsHermitian := by
  rw [Matrix.IsHermitian, genXXYY, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    twoQubitTensor_conjTranspose, twoQubitTensor_conjTranspose,
    Cslib.Quantum.pauliX_isHermitian.eq, pauliY_isHermitian.eq]
  simp

/-- `genXXYY` is tripotent (`B³ = B`). -/
theorem genXXYY_cube : genXXYY * genXXYY * genXXYY = genXXYY := by
  have hsq : genXXYY * genXXYY =
      Matrix.diagonal (fun x : Fin 2 → Bool ↦ if x 0 ≠ x 1 then (1 : ℂ) else 0) := by
    ext y x
    rw [Matrix.mul_apply, sum_fin2_bool]
    have hy : y = ![y 0, y 1] := funext fun i ↦ by fin_cases i <;> rfl
    have hx : x = ![x 0, x 1] := funext fun i ↦ by fin_cases i <;> rfl
    rw [hy, hx]
    cases y 0 <;> cases y 1 <;> cases x 0 <;> cases x 1 <;>
      simp [genXXYY, Cslib.Quantum.pauliX_apply, pauliY_apply, funext_iff] <;>
      norm_num
  rw [hsq]
  ext y x
  rw [Matrix.mul_apply, sum_fin2_bool]
  have hy : y = ![y 0, y 1] := funext fun i ↦ by fin_cases i <;> rfl
  have hx : x = ![x 0, x 1] := funext fun i ↦ by fin_cases i <;> rfl
  rw [hy, hx]
  cases y 0 <;> cases y 1 <;> cases x 0 <;> cases x 1 <;>
    simp [genXXYY, Cslib.Quantum.pauliX_apply, pauliY_apply, funext_iff]

/-- `exp (i α B_{XX+YY}) = gateXXYYMat α`. -/
theorem exp_genXXYY_eq_gateXXYYMat (α : ℝ) :
    NormedSpace.exp ((I * (α : ℂ)) • genXXYY) = gateXXYYMat α :=
  exp_I_smul_tripotent genXXYY_cube α

/-- `gateXXYYMat α` is unitary (`Gate 2`). -/
theorem gateXXYYMat_mem_unitaryGroup (α : ℝ) :
    gateXXYYMat α ∈ Matrix.unitaryGroup (Fin 2 → Bool) ℂ := by
  rw [← exp_genXXYY_eq_gateXXYYMat α]
  exact exp_I_smul_mem_unitaryGroup genXXYY_isHermitian α

/-- The 2-qubit `XX+YY` gate `gateXXYY α : Gate 2`. -/
noncomputable def gateXXYY (α : ℝ) : Gate 2 :=
  ⟨gateXXYYMat α, gateXXYYMat_mem_unitaryGroup α⟩

/-- Pauli-sum formula for `genXXYY`. -/
theorem genXXYY_eq :
    genXXYY = (2⁻¹ : ℂ) • (twoQubitTensor pauliX pauliX + twoQubitTensor pauliY pauliY) := by
  rfl

/-- Trigonometric expansion formula for `gateXXYYMat α`. -/
theorem gateXXYYMat_eq (α : ℝ) :
    gateXXYYMat α = (1 - genXXYY * genXXYY) + (Complex.cos α) • (genXXYY * genXXYY) +
      (I * Complex.sin α) • genXXYY := by
  rfl

/-- Explicit entries of `gateXXYYMat α`: `1` on `|00⟩, |11⟩`, `cos α` on diagonal of `|01⟩, |10⟩`,
and `+i sin α` on BOTH off-diagonal entries `(01, 10)` and `(10, 01)`. -/
theorem gateXXYYMat_entries (α : ℝ) :
    gateXXYYMat α ![false, false] ![false, false] = 1 ∧
    gateXXYYMat α ![true, true] ![true, true] = 1 ∧
    gateXXYYMat α ![false, true] ![false, true] = Complex.cos α ∧
    gateXXYYMat α ![true, false] ![true, false] = Complex.cos α ∧
    gateXXYYMat α ![false, true] ![true, false] = I * Complex.sin α ∧
    gateXXYYMat α ![true, false] ![false, true] = I * Complex.sin α := by
  have hsq : genXXYY * genXXYY =
      Matrix.diagonal (fun x : Fin 2 → Bool ↦ if x 0 ≠ x 1 then (1 : ℂ) else 0) := by
    ext y x
    rw [Matrix.mul_apply, sum_fin2_bool]
    have hy : y = ![y 0, y 1] := funext fun i ↦ by fin_cases i <;> rfl
    have hx : x = ![x 0, x 1] := funext fun i ↦ by fin_cases i <;> rfl
    rw [hy, hx]
    cases y 0 <;> cases y 1 <;> cases x 0 <;> cases x 1 <;>
      simp [genXXYY, Cslib.Quantum.pauliX_apply, pauliY_apply, funext_iff] <;>
      norm_num
  have hrew : gateXXYYMat α =
      (1 - Matrix.diagonal (fun x : Fin 2 → Bool ↦ if x 0 ≠ x 1 then (1 : ℂ) else 0)) +
        (Complex.cos α) •
          Matrix.diagonal (fun x : Fin 2 → Bool ↦ if x 0 ≠ x 1 then (1 : ℂ) else 0) +
        (I * Complex.sin α) • genXXYY := by
    rw [gateXXYYMat, hsq]
  rw [hrew]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [genXXYY, Cslib.Quantum.pauliX_apply, pauliY_apply, funext_iff] <;>
    ring

/-- Literal matrix printed in Eq. `eq:xxyy_gate` (`main.tex:195–202`), which has `-i sin α` in
row `|01⟩`, col `|10⟩` and `+i sin α` in row `|10⟩`, col `|01⟩`. -/
noncomputable def sourceGateXXYYMat (α : ℝ) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  fun y x ↦
    if y = ![false, false] ∧ x = ![false, false] then 1
    else if y = ![true, true] ∧ x = ![true, true] then 1
    else if y = ![false, true] ∧ x = ![false, true] then Complex.cos α
    else if y = ![true, false] ∧ x = ![true, false] then Complex.cos α
    else if y = ![false, true] ∧ x = ![true, false] then -(I * Complex.sin α)
    else if y = ![true, false] ∧ x = ![false, true] then I * Complex.sin α
    else 0

/-- Counterexample to the literal Eq. `eq:xxyy_gate` (`main.tex:195–202`): at `α = π / 4`, the
printed matrix is non-unitary (indeed non-invertible, since it annihilates a nonzero vector) and
differs from `exp (i (π/4) (X⊗X + Y⊗Y) / 2)`. -/
theorem source_xxyy_gate_counterexample :
    sourceGateXXYYMat (Real.pi / 4) ∉ Matrix.unitaryGroup (Fin 2 → Bool) ℂ ∧
    sourceGateXXYYMat (Real.pi / 4) ≠
      NormedSpace.exp ((I * ((Real.pi / 4 : ℝ) : ℂ)) • genXXYY) ∧
    ∃ v : (Fin 2 → Bool) → ℂ, v ≠ 0 ∧ sourceGateXXYYMat (Real.pi / 4) *ᵥ v = 0 := by
  have hcos : Complex.cos ((Real.pi : ℂ) / 4) = (Real.sqrt 2 : ℂ) / 2 := by
    rw [show ((Real.pi : ℂ) / 4) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cos, Real.cos_pi_div_four]
    push_cast; rfl
  have hsin : Complex.sin ((Real.pi : ℂ) / 4) = (Real.sqrt 2 : ℂ) / 2 := by
    rw [show ((Real.pi : ℂ) / 4) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_sin, Real.sin_pi_div_four]
    push_cast; rfl
  have hne_s : (Real.sqrt 2 : ℂ) / 2 ≠ 0 := by simp
  let v : (Fin 2 → Bool) → ℂ := fun x ↦
    if x = ![false, true] then I else if x = ![true, false] then 1 else 0
  have hv_ne : v ≠ 0 := by
    intro h
    have := congrFun h ![true, false]
    simp [v] at this
  have hker : sourceGateXXYYMat (Real.pi / 4) *ᵥ v = 0 := by
    ext y
    rw [Matrix.mulVec, dotProduct, sum_fin2_bool]
    have hy : y = ![y 0, y 1] := funext fun i ↦ by fin_cases i <;> rfl
    rw [hy]
    cases y 0 <;> cases y 1 <;>
      simp [sourceGateXXYYMat, v, hcos, hsin, funext_iff]
    · ring
    · linear_combination ((Real.sqrt 2 : ℂ) / 2) * Complex.I_mul_I
  refine ⟨?_, ?_, v, hv_ne, hker⟩
  · intro hU
    have hmul := Matrix.mem_unitaryGroup_iff'.mp hU
    have hv0 : v = 0 := by
      calc v = (1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) *ᵥ v := (Matrix.one_mulVec v).symm
        _ = (star (sourceGateXXYYMat (Real.pi / 4)) * sourceGateXXYYMat (Real.pi / 4)) *ᵥ v := by
            rw [hmul]
        _ = star (sourceGateXXYYMat (Real.pi / 4)) *ᵥ (sourceGateXXYYMat (Real.pi / 4) *ᵥ v) := by
            rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hker, Matrix.mulVec_zero]
    exact hv_ne hv0
  · rw [exp_genXXYY_eq_gateXXYYMat]
    intro heq
    have h01 := congrFun (congrFun heq ![false, true]) ![true, false]
    have hent := (gateXXYYMat_entries (Real.pi / 4)).2.2.2.2.1
    rw [hent] at h01
    simp only [sourceGateXXYYMat, funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Bool.false_eq_true, Bool.true_eq_false, and_false, false_and,
      ↓reduceIte, and_self] at h01
    push_cast at h01
    rw [hsin] at h01
    have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
    have : (2 : ℂ) * (I * ((Real.sqrt 2 : ℂ) / 2)) = 0 := by linear_combination -h01
    have hprod : (2 : ℂ) * (I * ((Real.sqrt 2 : ℂ) / 2)) ≠ 0 :=
      mul_ne_zero two_ne_zero (mul_ne_zero hI hne_s)
    exact hprod this

/-- The Pauli-expansion `ℓ₁` norms `‖b^g‖₁ = 1` for all three elementary gate generators
(`main.tex:439`). -/
theorem lucj_generator_l1_norms :
    (|(1 / 2 : ℝ)| + |-(1 / 2 : ℝ)| = 1) ∧
    (|(1 / 4 : ℝ)| + |-(1 / 4 : ℝ)| + |-(1 / 4 : ℝ)| + |(1 / 4 : ℝ)| = 1) ∧
    (|(1 / 2 : ℝ)| + |(1 / 2 : ℝ)| = 1) := by
  norm_num

end ElementaryGates

section JordanWignerLUCJ

variable {N : ℕ}

/-- Linear indexing of `2N` spin-orbitals `(p, σ) ∈ Fin N × Bool` into `Fin (2 * N)`. -/
def spinOrbEquiv (N : ℕ) : Fin N × Bool ≃ Fin (2 * N) where
  toFun p := ⟨p.1.val + if p.2 then N else 0, by have := p.1.isLt; cases p.2 <;> simp <;> omega⟩
  invFun k :=
    if h : k.val < N then (⟨k.val, h⟩, false)
    else (⟨k.val - N, by have := k.isLt; omega⟩, true)
  left_inv p := by
    rcases p with ⟨⟨i, hi⟩, b⟩
    cases b
    · simp [hi]
    · simp [show ¬ i + N < N by omega]
  right_inv k := by
    ext
    dsimp only
    by_cases h : k.val < N
    · simp [h]
    · simp [h]; omega

/-- Jordan–Wigner parity sign `(-1)^{∑_{k < j} x_k}` on `m` qubits. -/
noncomputable def jwSign {m : ℕ} (j : Fin m) (x : Fin m → Bool) : ℂ :=
  ∏ k : Fin m, if k.val < j.val ∧ x k then (-1 : ℂ) else 1

private lemma jwSign_mul_self {m : ℕ} (j : Fin m) (x : Fin m → Bool) :
    jwSign j x * jwSign j x = 1 := by
  rw [jwSign, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun k _ ↦ ?_
  split_ifs <;> norm_num

private lemma jwSign_update_self {m : ℕ} (j : Fin m) (x : Fin m → Bool) (b : Bool) :
    jwSign j (Function.update x j b) = jwSign j x := by
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  by_cases hkj : k = j
  · subst hkj; simp
  · simp [Function.update_of_ne hkj]

private lemma jwSign_update_of_lt {m : ℕ} {j k : Fin m} (hjk : j.val < k.val)
    (x : Fin m → Bool) (b : Bool) :
    jwSign k (Function.update x j b) =
      (if x j = b then 1 else -1) * jwSign k x := by
  have hne : j ≠ k := fun h ↦ by omega
  simp only [jwSign]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have hrest :
      ∏ i ∈ Finset.univ.erase j, (if i.val < k.val ∧ Function.update x j b i then (-1 : ℂ) else 1) =
      ∏ i ∈ Finset.univ.erase j, (if i.val < k.val ∧ x i then (-1 : ℂ) else 1) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hrest, Function.update_self, ← mul_assoc]
  congr 1
  cases hx : x j <;> cases b <;> simp [hjk]

private lemma jwSign_update_of_gt {m : ℕ} {j k : Fin m} (hkj : k.val < j.val)
    (x : Fin m → Bool) (b : Bool) :
    jwSign k (Function.update x j b) = jwSign k x := by
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    have : ¬ i.val < k.val := by omega
    simp [this]
  · simp [Function.update_of_ne hij]

/-- Jordan–Wigner annihilation operator `â_j` on `m` fermionic modes. -/
noncomputable def fermionDestroy {m : ℕ} (j : Fin m) :
    Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  fun y x ↦ if x j = true ∧ y = Function.update x j false then jwSign j x else 0

/-- Jordan–Wigner creation operator `â†_j` on `m` fermionic modes. -/
noncomputable def fermionCreate {m : ℕ} (j : Fin m) :
    Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  fun y x ↦ if x j = false ∧ y = Function.update x j true then jwSign j x else 0

/-- Occupation number operator `n̂_j = â†_j â_j` on `m` fermionic modes. -/
noncomputable def numberOp {m : ℕ} (j : Fin m) :
    Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  Matrix.diagonal fun x ↦ if x j then 1 else 0

/-- Diagonal formula for `numberOp`. -/
theorem numberOp_eq {m : ℕ} (j : Fin m) :
    numberOp j = Matrix.diagonal fun x : Fin m → Bool ↦ if x j then (1 : ℂ) else 0 := by
  rfl

/-- `â†_j` is the Hermitian adjoint of `â_j`. -/
theorem fermionDestroy_conjTranspose {m : ℕ} (j : Fin m) :
    (fermionDestroy j)ᴴ = fermionCreate j := by
  ext y x
  simp only [Matrix.conjTranspose_apply, fermionDestroy, fermionCreate]
  have hreal : ∀ z : Fin m → Bool, star (jwSign j z) = jwSign j z := fun z ↦ by
    rw [jwSign, Complex.star_def, map_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp
  by_cases h : x j = false ∧ y = Function.update x j true
  · rcases h with ⟨hx, rfl⟩
    have h2 : x = Function.update (Function.update x j true) j false := by
      ext k
      by_cases hkj : k = j
      · subst hkj; simp [hx]
      · simp [Function.update_of_ne hkj]
    simp [← h2, hreal, jwSign_update_self, hx]
  · have h' : ¬ (y j = true ∧ x = Function.update y j false) := by
      rintro ⟨hy, rfl⟩
      apply h
      refine ⟨by simp, ?_⟩
      ext k
      by_cases hkj : k = j
      · subst hkj; simp [hy]
      · simp [Function.update_of_ne hkj]
    simp [h, h']

/-- `â†_j â_j = n̂_j`. -/
theorem fermionCreate_mul_destroy {m : ℕ} (j : Fin m) :
    fermionCreate j * fermionDestroy j = numberOp j := by
  ext y x
  rw [Matrix.mul_apply]
  simp only [fermionCreate, fermionDestroy, numberOp, Matrix.diagonal_apply]
  by_cases hx : x j = true
  · rw [Finset.sum_eq_single (Function.update x j false)]
    · have hupd : Function.update (Function.update x j false) j true = x := by
        ext k
        by_cases hkj : k = j
        · subst hkj; simp [hx]
        · simp [Function.update_of_ne hkj]
      simp only [Function.update_self, hx, hupd, and_self, ↓reduceIte, true_and,
        jwSign_update_self]
      by_cases hyx : y = x
      · subst hyx; simp [hx, jwSign_mul_self]
      · simp [hyx]
    · intro z _ hz
      have hne : ¬ (x j = true ∧ z = Function.update x j false) := fun h ↦ hz h.2
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hxf : x j = false := Bool.eq_false_iff.mpr hx
    simp only [hxf, Bool.false_eq_true, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    by_cases hyx : y = x
    · subst hyx; simp [hxf]
    · simp [hyx]

/-- Canonical anticommutation relation `{â_j, â†_k} = δ_{jk} I` for Jordan–Wigner operators. -/
theorem fermion_car_anticommute {m : ℕ} (j k : Fin m) :
    fermionDestroy j * fermionCreate k + fermionCreate k * fermionDestroy j =
      if j = k then 1 else 0 := by
  ext y x
  simp only [Matrix.add_apply, Matrix.mul_apply, fermionDestroy, fermionCreate]
  have hterm1 :
      ∑ z : Fin m → Bool,
          (if z j = true ∧ y = Function.update z j false then jwSign j z else 0) *
          (if x k = false ∧ z = Function.update x k true then jwSign k x else 0) =
      if x k = false ∧ Function.update x k true j = true ∧
          y = Function.update (Function.update x k true) j false
      then jwSign j (Function.update x k true) * jwSign k x else 0 := by
    by_cases hxk : x k = false
    · rw [Finset.sum_eq_single (Function.update x k true)]
      · simp [hxk]
      · intro z _ hz; simp [hz]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [hxk]
  have hterm2 :
      ∑ z : Fin m → Bool,
          (if z k = false ∧ y = Function.update z k true then jwSign k z else 0) *
          (if x j = true ∧ z = Function.update x j false then jwSign j x else 0) =
      if x j = true ∧ Function.update x j false k = false ∧
          y = Function.update (Function.update x j false) k true
      then jwSign k (Function.update x j false) * jwSign j x else 0 := by
    by_cases hxj : x j = true
    · rw [Finset.sum_eq_single (Function.update x j false)]
      · simp [hxj]
      · intro z _ hz; simp [hz]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [hxj]
  rw [hterm1, hterm2]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, Matrix.one_apply, Function.update_self, true_and]
    cases hx : x j
    · have hupd : Function.update (Function.update x j true) j false = x := by
        ext i; by_cases hi : i = j
        · subst hi; simp [hx]
        · simp [Function.update_of_ne hi]
      simp [hupd, jwSign_update_self, jwSign_mul_self]
    · have hupd : Function.update (Function.update x j false) j true = x := by
        ext i; by_cases hi : i = j
        · subst hi; simp [hx]
        · simp [Function.update_of_ne hi]
      simp [hupd, jwSign_update_self, jwSign_mul_self]
  · simp only [hjk, ↓reduceIte, Matrix.zero_apply, Function.update_of_ne hjk,
      Function.update_of_ne (Ne.symm hjk)]
    have hcomm_upd : Function.update (Function.update x k true) j false =
        Function.update (Function.update x j false) k true :=
      Function.update_comm (Ne.symm hjk) true false x
    rw [hcomm_upd]
    by_cases hcond : x k = false ∧ x j = true ∧
        y = Function.update (Function.update x j false) k true
    · rcases hcond with ⟨hxk, hxj, rfl⟩
      simp only [hxk, hxj, and_self, ↓reduceIte]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
      · rw [jwSign_update_of_gt hlt, jwSign_update_of_lt hlt]
        simp [hxj]; ring
      · rw [jwSign_update_of_lt hgt, jwSign_update_of_gt hgt]
        simp [hxk]; ring
    · have h1 : ¬ (x k = false ∧ x j = true ∧
          y = Function.update (Function.update x j false) k true) := hcond
      have h2 : ¬ (x j = true ∧ x k = false ∧
          y = Function.update (Function.update x j false) k true) := fun ⟨a, b, c⟩ ↦ hcond ⟨b, a, c⟩
      simp [h1, h2]

/-- Spin-resolved particle number operator `N̂_σ = ∑_p n̂_{pσ}` on `2N` spin-orbitals. -/
noncomputable def spinNumberOp (N : ℕ) (σ : Bool) :
    Matrix (Fin (2 * N) → Bool) (Fin (2 * N) → Bool) ℂ :=
  ∑ p : Fin N, numberOp (spinOrbEquiv N (p, σ))

/-- Total particle number operator `N̂ = N̂_↑ + N̂_↓` (`main.tex:670`). -/
noncomputable def totalNumberOp (N : ℕ) :
    Matrix (Fin (2 * N) → Bool) (Fin (2 * N) → Bool) ℂ :=
  spinNumberOp N false + spinNumberOp N true

/-- Total spin projection operator `Ŝ_z = (1/2) (N̂_↑ - N̂_↓)` (`main.tex:670`). -/
noncomputable def spinZOp (N : ℕ) :
    Matrix (Fin (2 * N) → Bool) (Fin (2 * N) → Bool) ℂ :=
  (2⁻¹ : ℂ) • (spinNumberOp N false - spinNumberOp N true)

private lemma spinNumberOp_eq_diagonal (N : ℕ) (σ : Bool) :
    spinNumberOp N σ =
      Matrix.diagonal fun x : Fin (2 * N) → Bool ↦
        ∑ p : Fin N, (if x (spinOrbEquiv N (p, σ)) then (1 : ℂ) else 0) := by
  ext y x
  simp only [spinNumberOp, Matrix.sum_apply, numberOp, Matrix.diagonal_apply]
  by_cases hyx : y = x
  · subst hyx; simp
  · simp [hyx]

/-- Every same-spin excitation `â†_{pσ} â_{rσ}` commutes with both spin-number operators `N̂_τ`. -/
theorem commute_create_destroy_spinNumberOp (p r : Fin N) (σ τ : Bool) :
    Commute (fermionCreate (spinOrbEquiv N (p, σ)) * fermionDestroy (spinOrbEquiv N (r, σ)))
      (spinNumberOp N τ) := by
  rw [Commute, SemiconjBy, spinNumberOp_eq_diagonal]
  ext y x
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
  let jp := spinOrbEquiv N (p, σ)
  let jr := spinOrbEquiv N (r, σ)
  have hcount : ∀ z : Fin (2 * N) → Bool,
      (fermionCreate jp * fermionDestroy jr) y z ≠ 0 →
      (∑ q : Fin N, if y (spinOrbEquiv N (q, τ)) then (1 : ℂ) else 0) =
        ∑ q : Fin N, if z (spinOrbEquiv N (q, τ)) then (1 : ℂ) else 0 := by
    intro z hne
    rw [Matrix.mul_apply] at hne
    obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    simp only [fermionCreate, fermionDestroy] at hw
    have hw1 : w jp = false ∧ y = Function.update w jp true := by
      by_contra hc; simp [hc] at hw
    have hw2 : z jr = true ∧ w = Function.update z jr false := by
      by_contra hc; simp [hc] at hw
    rcases hw1 with ⟨hwp, rfl⟩
    rcases hw2 with ⟨hzr, rfl⟩
    by_cases hστ : σ = τ
    · subst hστ
      by_cases hpr : p = r
      · subst hpr
        have hback : Function.update (Function.update z jp false) jp true = z := by
          ext k; by_cases hk : k = jp
          · subst hk; simp only [Function.update_self, Bool.true_eq]; exact hzr
          · simp [Function.update_of_ne hk]
        rw [hback]
      · have hjp_ne_jr : jp ≠ jr := fun h ↦ hpr (congrArg Prod.fst ((spinOrbEquiv N).injective h))
        have hz_p : z jp = false := by
          simpa [Function.update_of_ne hjp_ne_jr] using hwp
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hpr, Finset.mem_univ r⟩),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hpr, Finset.mem_univ r⟩)]
        have hrest :
            ∑ q ∈ (Finset.univ.erase p).erase r,
              (if Function.update (Function.update z jr false) jp true (spinOrbEquiv N (q, σ))
                then (1 : ℂ) else 0) =
            ∑ q ∈ (Finset.univ.erase p).erase r,
              (if z (spinOrbEquiv N (q, σ)) then (1 : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          have hqr : q ≠ r := Finset.ne_of_mem_erase hq
          have hqp : q ≠ p := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hq)
          have h1 : spinOrbEquiv N (q, σ) ≠ jp := fun h ↦
            hqp (congrArg Prod.fst ((spinOrbEquiv N).injective h))
          have h2 : spinOrbEquiv N (q, σ) ≠ jr := fun h ↦
            hqr (congrArg Prod.fst ((spinOrbEquiv N).injective h))
          simp [Function.update_of_ne h1, Function.update_of_ne h2]
        rw [hrest]
        have h1 : Function.update (Function.update z jr false) jp true (spinOrbEquiv N (p, σ)) =
            true := by change Function.update (Function.update z jr false) jp true jp = true; simp
        have h2 : Function.update (Function.update z jr false) jp true (spinOrbEquiv N (r, σ)) =
            false := by
          change Function.update (Function.update z jr false) jp true jr = false
          rw [Function.update_of_ne hjp_ne_jr.symm, Function.update_self]
        have h3 : z (spinOrbEquiv N (p, σ)) = false := hz_p
        have h4 : z (spinOrbEquiv N (r, σ)) = true := hzr
        simp only [h1, h2, h3, h4, ↓reduceIte, Bool.false_eq_true]
        ring
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      have h1 : spinOrbEquiv N (q, τ) ≠ jp := fun h ↦
        hστ (congrArg Prod.snd ((spinOrbEquiv N).injective h)).symm
      have h2 : spinOrbEquiv N (q, τ) ≠ jr := fun h ↦
        hστ (congrArg Prod.snd ((spinOrbEquiv N).injective h)).symm
      simp [Function.update_of_ne h1, Function.update_of_ne h2]
  by_cases h0 : (fermionCreate jp * fermionDestroy jr) y x = 0
  · change (fermionCreate jp * fermionDestroy jr) y x * _ =
        _ * (fermionCreate jp * fermionDestroy jr) y x
    rw [h0, zero_mul, mul_zero]
  · change (fermionCreate jp * fermionDestroy jr) y x * _ =
        _ * (fermionCreate jp * fermionDestroy jr) y x
    rw [hcount x h0, mul_comm]

/-- Orbital rotation generator `K̂_μ` from Eq. (11) (`main.tex:180`). -/
noncomputable def lucjK (κ₁ κ₂ : Fin N → Fin N → ℝ) :
    Matrix (Fin (2 * N) → Bool) (Fin (2 * N) → Bool) ℂ :=
  (∑ p : Fin N, ∑ r : Fin N,
    if r < p then
      (κ₁ p r : ℂ) • ∑ σ : Bool,
        (fermionCreate (spinOrbEquiv N (p, σ)) * fermionDestroy (spinOrbEquiv N (r, σ)) -
         fermionCreate (spinOrbEquiv N (r, σ)) * fermionDestroy (spinOrbEquiv N (p, σ)))
    else 0) +
  (∑ p : Fin N, ∑ r : Fin N,
    if r ≤ p then
      (κ₂ p r : ℂ) • ∑ σ : Bool,
        (I • (fermionCreate (spinOrbEquiv N (p, σ)) * fermionDestroy (spinOrbEquiv N (r, σ))) +
         I • (fermionCreate (spinOrbEquiv N (r, σ)) * fermionDestroy (spinOrbEquiv N (p, σ))))
    else 0)

/-- Density-density generator `Ĵ_μ` from Eq. (11) (`main.tex:181`). -/
noncomputable def lucjJ (S : Finset (Fin N)) (S' : Finset (Fin N × Fin N))
    (J₁ : Fin N → ℝ) (J₂ : Fin N × Fin N → ℝ) :
    Matrix (Fin (2 * N) → Bool) (Fin (2 * N) → Bool) ℂ :=
  (∑ p ∈ S, (J₁ p : ℂ) •
    (numberOp (spinOrbEquiv N (p, false)) * numberOp (spinOrbEquiv N (p, true)))) +
  (∑ pr ∈ S', (J₂ pr : ℂ) • ∑ σ : Bool,
    (numberOp (spinOrbEquiv N (pr.1, σ)) * numberOp (spinOrbEquiv N (pr.2, σ))))

/-- `K̂_μ` is skew-Hermitian (`K̂_μᴴ = -K̂_μ`). -/
theorem lucjK_skewHermitian (κ₁ κ₂ : Fin N → Fin N → ℝ) :
    (lucjK κ₁ κ₂)ᴴ = -(lucjK κ₁ κ₂) := by
  have hterm : ∀ j k : Fin (2 * N),
      (fermionCreate j * fermionDestroy k)ᴴ = fermionCreate k * fermionDestroy j := fun j k ↦ by
    rw [Matrix.conjTranspose_mul, fermionDestroy_conjTranspose, ← fermionDestroy_conjTranspose j,
      Matrix.conjTranspose_conjTranspose]
  simp only [lucjK, Matrix.conjTranspose_add, Matrix.conjTranspose_sum, neg_add]
  congr 1
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs with h
    · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, star_def, Complex.conj_ofReal,
        ← smul_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Matrix.conjTranspose_sub, hterm, hterm, neg_sub]
    · simp
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs with h
    · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, star_def, Complex.conj_ofReal,
        ← smul_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        hterm, hterm, star_def, Complex.conj_I, neg_smul, neg_smul, neg_add, add_comm]
    · simp

/-- `Ĵ_μ` is Hermitian (`Ĵ_μᴴ = Ĵ_μ`). -/
theorem lucjJ_isHermitian (S : Finset (Fin N)) (S' : Finset (Fin N × Fin N))
    (J₁ : Fin N → ℝ) (J₂ : Fin N × Fin N → ℝ) :
    (lucjJ S S' J₁ J₂).IsHermitian := by
  have hnum : ∀ j : Fin (2 * N), (numberOp j)ᴴ = numberOp j := fun j ↦ by
    ext y x
    simp only [Matrix.conjTranspose_apply, numberOp, Matrix.diagonal_apply]
    by_cases h : x = y
    · subst h; split_ifs <;> simp
    · simp [h, Ne.symm h]
  have hcomm_num : ∀ j k : Fin (2 * N), numberOp j * numberOp k = numberOp k * numberOp j :=
    fun j k ↦ by
      simp only [numberOp, Matrix.diagonal_mul_diagonal]
      congr 1; ext x; ring
  rw [Matrix.IsHermitian, lucjJ, Matrix.conjTranspose_add, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_sum]
  congr 1
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hnum, hnum, hcomm_num,
      star_def, Complex.conj_ofReal]
  · refine Finset.sum_congr rfl fun pr _ ↦ ?_
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, star_def, Complex.conj_ofReal]
    congr 1
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Matrix.conjTranspose_mul, hnum, hnum, hcomm_num]

/-- `K̂_μ` commutes with both spin-number operators `N̂_τ`. -/
theorem lucjK_commute_spinNumberOp (κ₁ κ₂ : Fin N → Fin N → ℝ) (τ : Bool) :
    Commute (lucjK κ₁ κ₂) (spinNumberOp N τ) := by
  refine Commute.add_left ?_ ?_
  · refine Commute.sum_left _ _ _ fun p _ ↦ Commute.sum_left _ _ _ fun r _ ↦ ?_
    split_ifs
    · refine Commute.smul_left (Commute.sum_left _ _ _ fun σ _ ↦ ?_) _
      exact (commute_create_destroy_spinNumberOp p r σ τ).sub_left
        (commute_create_destroy_spinNumberOp r p σ τ)
    · exact Commute.zero_left _
  · refine Commute.sum_left _ _ _ fun p _ ↦ Commute.sum_left _ _ _ fun r _ ↦ ?_
    split_ifs
    · refine Commute.smul_left (Commute.sum_left _ _ _ fun σ _ ↦ ?_) _
      exact ((commute_create_destroy_spinNumberOp p r σ τ).smul_left _).add_left
        ((commute_create_destroy_spinNumberOp r p σ τ).smul_left _)
    · exact Commute.zero_left _

/-- `Ĵ_μ` commutes with both spin-number operators `N̂_τ` (both are diagonal). -/
theorem lucjJ_commute_spinNumberOp (S : Finset (Fin N)) (S' : Finset (Fin N × Fin N))
    (J₁ : Fin N → ℝ) (J₂ : Fin N × Fin N → ℝ) (τ : Bool) :
    Commute (lucjJ S S' J₁ J₂) (spinNumberOp N τ) := by
  have hdiag : ∀ j : Fin (2 * N), Commute (numberOp j) (spinNumberOp N τ) := fun j ↦ by
    rw [Commute, SemiconjBy, numberOp, spinNumberOp_eq_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1; ext x; ring
  refine Commute.add_left ?_ ?_
  · refine Commute.sum_left _ _ _ fun p _ ↦ Commute.smul_left ?_ _
    exact (hdiag _).mul_left (hdiag _)
  · refine Commute.sum_left _ _ _ fun pr _ ↦
      Commute.smul_left (Commute.sum_left _ _ _ fun σ _ ↦ ?_) _
    exact (hdiag _).mul_left (hdiag _)

private lemma commute_exp_of_commute {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (h : Commute A B) : Commute (NormedSpace.exp A) B := by
  have hpow : ∀ n : ℕ, Commute (A ^ n) B := fun n ↦ h.pow_left n
  rw [Commute, SemiconjBy, NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  have hsum : Summable (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • A ^ n)) :=
    NormedSpace.expSeries_summable' (𝕂 := ℂ) A
  have hL : (∑' n : ℕ, (n.factorial : ℂ)⁻¹ • A ^ n) * B =
      ∑' n : ℕ, ((n.factorial : ℂ)⁻¹ • A ^ n) * B :=
    (ContinuousLinearMap.mul ℂ (Matrix ι ι ℂ)).flip B |>.map_tsum hsum
  have hR : B * (∑' n : ℕ, (n.factorial : ℂ)⁻¹ • A ^ n) =
      ∑' n : ℕ, B * ((n.factorial : ℂ)⁻¹ • A ^ n) :=
    (ContinuousLinearMap.mul ℂ (Matrix ι ι ℂ) B).map_tsum hsum
  rw [hL, hR]
  congr 1
  ext n
  rw [smul_mul_assoc, mul_smul_comm, (hpow n).eq]

/-- The `L`-layer LUCJ unitary operator
`U_LUCJ = e^{-K_L} ∏_{μ=0}^{L-1} e^{K_μ} e^{i J_μ} e^{-K_μ}` (`main.tex:175`). -/
noncomputable def lucjUnitary (L : ℕ) (S : Finset (Fin N)) (S' : Finset (Fin N × Fin N))
    (κ₁ κ₂ : Fin (L + 1) → Fin N → Fin N → ℝ)
    (J₁ : Fin L → Fin N → ℝ) (J₂ : Fin L → Fin N × Fin N → ℝ) :
    Matrix (Fin (2 * N) → Bool) (Fin (2 * N) → Bool) ℂ :=
  NormedSpace.exp (-(lucjK (κ₁ (Fin.last L)) (κ₂ (Fin.last L)))) *
    (List.ofFn fun μ : Fin L ↦
      NormedSpace.exp (lucjK (κ₁ μ.castSucc) (κ₂ μ.castSucc)) *
      NormedSpace.exp (I • lucjJ S S' (J₁ μ) (J₂ μ)) *
      NormedSpace.exp (-(lucjK (κ₁ μ.castSucc) (κ₂ μ.castSucc)))).prod

/-- The `L`-layer LUCJ operator is unitary (`main.tex:175`). -/
theorem lucjUnitary_mem_unitaryGroup (L : ℕ) (S : Finset (Fin N)) (S' : Finset (Fin N × Fin N))
    (κ₁ κ₂ : Fin (L + 1) → Fin N → Fin N → ℝ)
    (J₁ : Fin L → Fin N → ℝ) (J₂ : Fin L → Fin N × Fin N → ℝ) :
    lucjUnitary L S S' κ₁ κ₂ J₁ J₂ ∈ Matrix.unitaryGroup (Fin (2 * N) → Bool) ℂ := by
  have hK : ∀ a b : Fin N → Fin N → ℝ,
      NormedSpace.exp (lucjK a b) ∈ Matrix.unitaryGroup (Fin (2 * N) → Bool) ℂ := fun a b ↦
    exp_mem_unitaryGroup_of_skewHermitian (lucjK_skewHermitian a b)
  have hnegK : ∀ a b : Fin N → Fin N → ℝ,
      NormedSpace.exp (-(lucjK a b)) ∈ Matrix.unitaryGroup (Fin (2 * N) → Bool) ℂ := fun a b ↦
    exp_mem_unitaryGroup_of_skewHermitian (by rw [Matrix.conjTranspose_neg, lucjK_skewHermitian])
  have hJ : ∀ j₁ j₂,
      NormedSpace.exp (I • lucjJ S S' j₁ j₂) ∈ Matrix.unitaryGroup (Fin (2 * N) → Bool) ℂ :=
    fun j₁ j₂ ↦ by
      simpa using exp_I_smul_mem_unitaryGroup (lucjJ_isHermitian S S' j₁ j₂) 1
  have hprod : ∀ l : List (Matrix (Fin (2 * N) → Bool) (Fin (2 * N) → Bool) ℂ),
      (∀ M ∈ l, M ∈ Matrix.unitaryGroup (Fin (2 * N) → Bool) ℂ) →
      l.prod ∈ Matrix.unitaryGroup (Fin (2 * N) → Bool) ℂ := by
    intro l
    induction l with
    | nil => intro _; exact one_mem _
    | cons a t ih =>
        intro hl
        rw [List.prod_cons]
        exact mul_mem (hl a List.mem_cons_self)
          (ih fun M hM ↦ hl M (List.mem_cons_of_mem a hM))
  refine mul_mem (hnegK _ _) (hprod _ fun M hM ↦ ?_)
  rw [List.mem_ofFn] at hM
  rcases hM with ⟨μ, rfl⟩
  exact mul_mem (mul_mem (hK _ _) (hJ _ _)) (hnegK _ _)

/-- The LUCJ unitary commutes with both spin-number operators `N̂_τ`, hence with total particle
number `N̂` and total spin projection `Ŝ_z` (`main.tex:670`). -/
theorem lucjUnitary_commute_spinNumberOp (L : ℕ) (S : Finset (Fin N)) (S' : Finset (Fin N × Fin N))
    (κ₁ κ₂ : Fin (L + 1) → Fin N → Fin N → ℝ)
    (J₁ : Fin L → Fin N → ℝ) (J₂ : Fin L → Fin N × Fin N → ℝ) (τ : Bool) :
    Commute (lucjUnitary L S S' κ₁ κ₂ J₁ J₂) (spinNumberOp N τ) := by
  have hlist : ∀ l : List (Matrix (Fin (2 * N) → Bool) (Fin (2 * N) → Bool) ℂ),
      (∀ M ∈ l, Commute M (spinNumberOp N τ)) →
      Commute l.prod (spinNumberOp N τ) := by
    intro l
    induction l with
    | nil => intro _; exact Commute.one_left _
    | cons a t ih =>
        intro hl
        rw [List.prod_cons]
        exact (hl a List.mem_cons_self).mul_left (ih fun M hM ↦ hl M (List.mem_cons_of_mem a hM))
  refine (commute_exp_of_commute (lucjK_commute_spinNumberOp _ _ τ).neg_left).mul_left
    (hlist _ fun M hM ↦ ?_)
  rw [List.mem_ofFn] at hM
  rcases hM with ⟨μ, rfl⟩
  exact ((commute_exp_of_commute (lucjK_commute_spinNumberOp _ _ τ)).mul_left
    (commute_exp_of_commute ((lucjJ_commute_spinNumberOp S S' _ _ τ).smul_left _))).mul_left
    (commute_exp_of_commute (lucjK_commute_spinNumberOp _ _ τ).neg_left)

/-- The LUCJ unitary commutes with the total particle number operator `N̂` (`main.tex:670`). -/
theorem lucjUnitary_commute_totalNumber (L : ℕ) (S : Finset (Fin N)) (S' : Finset (Fin N × Fin N))
    (κ₁ κ₂ : Fin (L + 1) → Fin N → Fin N → ℝ)
    (J₁ : Fin L → Fin N → ℝ) (J₂ : Fin L → Fin N × Fin N → ℝ) :
    Commute (lucjUnitary L S S' κ₁ κ₂ J₁ J₂) (totalNumberOp N) :=
  (lucjUnitary_commute_spinNumberOp L S S' κ₁ κ₂ J₁ J₂ false).add_right
    (lucjUnitary_commute_spinNumberOp L S S' κ₁ κ₂ J₁ J₂ true)

/-- The LUCJ unitary commutes with the spin-projection operator `Ŝ_z` (`main.tex:670`). -/
theorem lucjUnitary_commute_spinZ (L : ℕ) (S : Finset (Fin N)) (S' : Finset (Fin N × Fin N))
    (κ₁ κ₂ : Fin (L + 1) → Fin N → Fin N → ℝ)
    (J₁ : Fin L → Fin N → ℝ) (J₂ : Fin L → Fin N × Fin N → ℝ) :
    Commute (lucjUnitary L S S' κ₁ κ₂ J₁ J₂) (spinZOp N) :=
  ((lucjUnitary_commute_spinNumberOp L S S' κ₁ κ₂ J₁ J₂ false).sub_right
    (lucjUnitary_commute_spinNumberOp L S S' κ₁ κ₂ J₁ J₂ true)).smul_right _

/-- Exact count of real parameters in one orbital-rotation generator `K̂_μ`:
`|{(p, r) | r < p}| + |{(p, r) | r ≤ p}| = N²` (`main.tex:184`). -/
theorem orbital_rotation_param_count (N : ℕ) :
    (Finset.univ.filter fun pr : Fin N × Fin N ↦ pr.2 < pr.1).card +
      (Finset.univ.filter fun pr : Fin N × Fin N ↦ pr.2 ≤ pr.1).card = N ^ 2 := by
  have hcomp :
      (Finset.univ.filter fun pr : Fin N × Fin N ↦ pr.2 < pr.1).card =
      (Finset.univ.filter fun pr : Fin N × Fin N ↦ pr.1 < pr.2).card := by
    refine Finset.card_bij (fun pr _ ↦ (pr.2, pr.1)) ?_ ?_ ?_
    · intro pr hpr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpr ⊢; exact hpr
    · intro a _ b _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro pr hpr
      refine ⟨(pr.2, pr.1), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpr ⊢
      exact hpr
  rw [hcomp]
  have hnot : (Finset.univ.filter fun pr : Fin N × Fin N ↦ pr.1 < pr.2) =
      (Finset.univ.filter fun pr : Fin N × Fin N ↦ ¬ pr.2 ≤ pr.1) := by
    ext pr; simp [not_le]
  have hpart : (Finset.univ.filter fun pr : Fin N × Fin N ↦ pr.2 ≤ pr.1).card +
      (Finset.univ.filter fun pr : Fin N × Fin N ↦ ¬ pr.2 ≤ pr.1).card =
      (Finset.univ : Finset (Fin N × Fin N)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext pr
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact em _
    · rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h2 h1
  rw [hnot, add_comm, hpart]
  simp [sq]

/-- Total LUCJ variational parameter count `N_θ = (L + 1) N² + L (|S| + |S'|)` (`main.tex:184`). -/
def lucjParamCount (L N cardS cardS' : ℕ) : ℕ :=
  (L + 1) * N ^ 2 + L * (cardS + cardS')

/-- Total LUCJ elementary gate count `N_g = (L + 1) 2 N² + L (|S| + 2 |S'|)` (`main.tex:232`). -/
def lucjGateCount (L N cardS cardS' : ℕ) : ℕ :=
  (L + 1) * (2 * N ^ 2) + L * (cardS + 2 * cardS')

/-- Formula for `lucjGateCount`. -/
theorem lucjGateCount_eq (L N cardS cardS' : ℕ) :
    lucjGateCount L N cardS cardS' = (L + 1) * (2 * N ^ 2) + L * (cardS + 2 * cardS') := by
  rfl

/-- Parameter count identity connecting `orbital_rotation_param_count` to `lucjParamCount`. -/
theorem lucj_param_count_eq (L N : ℕ) (S : Finset (Fin N)) (S' : Finset (Fin N × Fin N)) :
    (L + 1) * ((Finset.univ.filter fun pr : Fin N × Fin N ↦ pr.2 < pr.1).card +
      (Finset.univ.filter fun pr : Fin N × Fin N ↦ pr.2 ≤ pr.1).card) +
      L * (S.card + S'.card) = lucjParamCount L N S.card S'.card := by
  rw [orbital_rotation_param_count, lucjParamCount]

end JordanWignerLUCJ

section BinarySymmetryProjectors

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Binary symmetry projector `Π̂_s = ∏_{k=0}^{g-1} (I + s_k P_k) / 2` for `g` symmetry
generators `P_k` and irrep signs `s_k ∈ {±1}` (`s : Fin g → Bool`, Eq. `eq:z2_proj`,
`main.tex:686`). -/
noncomputable def binarySymmetryProj {g : ℕ} (P : Fin g → Matrix ι ι ℂ) (s : Fin g → Bool) :
    Matrix ι ι ℂ :=
  (List.ofFn fun k : Fin g ↦ signProj (P k) (s k)).prod

private lemma list_prod_commute {α : Type*} [Monoid α] {l : List α} {a : α}
    (h : ∀ x ∈ l, Commute x a) : Commute l.prod a := by
  induction l with
  | nil => exact Commute.one_left a
  | cons b t ih =>
      rw [List.prod_cons]
      exact (h b List.mem_cons_self).mul_left (ih fun x hx ↦ h x (List.mem_cons_of_mem b hx))

private lemma list_prod_mul_of_commute {α : Type*} [Monoid α] {l₁ l₂ : List α}
    (hlen : l₁.length = l₂.length)
    (hcomm : ∀ x ∈ l₁, ∀ y ∈ l₂, Commute x y) :
    l₁.prod * l₂.prod = (List.zipWith (· * ·) l₁ l₂).prod := by
  induction l₁ generalizing l₂ with
  | nil =>
      cases l₂ with
      | nil => simp
      | cons _ _ => simp at hlen
  | cons a t₁ ih =>
      cases l₂ with
      | nil => simp at hlen
      | cons b t₂ =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          rw [List.prod_cons, List.prod_cons, List.zipWith_cons_cons, List.prod_cons]
          have htb : Commute t₁.prod b :=
            list_prod_commute fun x hx ↦ hcomm x (List.mem_cons_of_mem a hx) b List.mem_cons_self
          calc a * t₁.prod * (b * t₂.prod)
              = a * (t₁.prod * b) * t₂.prod := by simp [mul_assoc]
            _ = a * (b * t₁.prod) * t₂.prod := by rw [htb.eq]
            _ = (a * b) * (t₁.prod * t₂.prod) := by simp [mul_assoc]
            _ = (a * b) * (List.zipWith (· * ·) t₁ t₂).prod := by
                rw [ih hlen fun x hx y hy ↦
                  hcomm x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem b hy)]

/-- For pairwise commuting Hermitian involutions `P_k`, `Π̂_s` is idempotent: `Π̂_s² = Π̂_s`
(`main.tex:712`). -/
theorem binarySymmetryProj_mul_self {g : ℕ} {P : Fin g → Matrix ι ι ℂ}
    (hinv : ∀ k, P k * P k = 1) (hcomm : ∀ j k, Commute (P j) (P k)) (s : Fin g → Bool) :
    binarySymmetryProj P s * binarySymmetryProj P s = binarySymmetryProj P s := by
  rw [binarySymmetryProj, list_prod_mul_of_commute rfl]
  · congr 1
    refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
    simp only [List.getElem_zipWith, List.getElem_ofFn]
    exact Cslib.Quantum.signProj_mul_self (hinv ⟨i, by simpa using h2⟩) (s ⟨i, by simpa using h2⟩)
  · intro x hx y hy
    rw [List.mem_ofFn] at hx hy
    rcases hx with ⟨j, rfl⟩
    rcases hy with ⟨k, rfl⟩
    exact (hcomm j k).signProj (s j) (s k)

/-- Orthogonality of binary symmetry projectors for distinct irrep labels `s ≠ s'`:
`Π̂_s Π̂_{s'} = 0`. -/
theorem binarySymmetryProj_mul_of_ne {g : ℕ} {P : Fin g → Matrix ι ι ℂ}
    (hinv : ∀ k, P k * P k = 1) (hcomm : ∀ j k, Commute (P j) (P k))
    {s s' : Fin g → Bool} (hne : s ≠ s') :
    binarySymmetryProj P s * binarySymmetryProj P s' = 0 := by
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, s k₀ ≠ s' k₀ := by
    by_contra h; push Not at h; exact hne (funext h)
  rw [binarySymmetryProj, binarySymmetryProj, list_prod_mul_of_commute (by simp)]
  · have hzero_mem : (0 : Matrix ι ι ℂ) ∈
        List.zipWith (· * ·) (List.ofFn fun k ↦ signProj (P k) (s k))
          (List.ofFn fun k ↦ signProj (P k) (s' k)) := by
      have hlen : k₀.val < (List.zipWith (· * ·) (List.ofFn fun k ↦ signProj (P k) (s k))
          (List.ofFn fun k ↦ signProj (P k) (s' k))).length := by simp
      have hget : (List.zipWith (· * ·) (List.ofFn fun k ↦ signProj (P k) (s k))
          (List.ofFn fun k ↦ signProj (P k) (s' k)))[k₀.val]'hlen = 0 := by
        simp only [List.getElem_zipWith, List.getElem_ofFn, Fin.eta]
        exact Cslib.Quantum.signProj_mul_signProj_of_ne (hinv k₀) hk₀
      rw [← hget]
      exact List.getElem_mem hlen
    have hprod_zero : ∀ l : List (Matrix ι ι ℂ), (0 : Matrix ι ι ℂ) ∈ l → l.prod = 0 := by
      intro l
      induction l with
      | nil => intro h; cases h
      | cons a t ih =>
          intro h
          rw [List.prod_cons]
          rcases List.mem_cons.mp h with rfl | ht
          · exact zero_mul _
          · rw [ih ht, mul_zero]
    exact hprod_zero _ hzero_mem
  · intro x hx y hy
    rw [List.mem_ofFn] at hx hy
    rcases hx with ⟨j, rfl⟩
    rcases hy with ⟨k, rfl⟩
    exact (hcomm j k).signProj (s j) (s' k)

/-- `Π̂_s` is Hermitian for pairwise commuting Hermitian generators `P_k`. -/
theorem binarySymmetryProj_isHermitian {g : ℕ} {P : Fin g → Matrix ι ι ℂ}
    (hH : ∀ k, (P k).IsHermitian) (hcomm : ∀ j k, Commute (P j) (P k)) (s : Fin g → Bool) :
    (binarySymmetryProj P s).IsHermitian := by
  have hspH : ∀ k : Fin g, (signProj (P k) (s k))ᴴ = signProj (P k) (s k) := fun k ↦ by
    simp only [signProj, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_one, (hH k).eq]
    have h2 : star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by simp
    have hs : star (signVal (s k) : ℂ) = (signVal (s k) : ℂ) := by simp
    rw [h2, hs]
  have haux : ∀ l : List (Matrix ι ι ℂ),
      (∀ M ∈ l, Mᴴ = M) → (∀ M ∈ l, ∀ N ∈ l, Commute M N) → l.prodᴴ = l.prod := by
    intro l
    induction l with
    | nil => intro _ _; exact Matrix.conjTranspose_one
    | cons a t ih =>
        intro h1 h2
        rw [List.prod_cons, Matrix.conjTranspose_mul, h1 a List.mem_cons_self,
          ih (fun M hM ↦ h1 M (List.mem_cons_of_mem a hM))
             (fun M hM N hN ↦ h2 M (List.mem_cons_of_mem a hM) N (List.mem_cons_of_mem a hN))]
        exact (list_prod_commute fun x hx ↦
          h2 x (List.mem_cons_of_mem a hx) a List.mem_cons_self).eq
  rw [Matrix.IsHermitian, binarySymmetryProj]
  refine haux _ (fun M hM ↦ ?_) (fun M hM N hN ↦ ?_)
  · rw [List.mem_ofFn] at hM; rcases hM with ⟨k, rfl⟩; exact hspH k
  · rw [List.mem_ofFn] at hM hN
    rcases hM with ⟨j, rfl⟩; rcases hN with ⟨k, rfl⟩
    exact (hcomm j k).signProj (s j) (s k)

/-- Eigenspace action: `P_k Π̂_s = s_k Π̂_s` for every generator `k` (`main.tex:689`). -/
theorem generator_mul_binarySymmetryProj {g : ℕ} {P : Fin g → Matrix ι ι ℂ}
    (hinv : ∀ k, P k * P k = 1) (hcomm : ∀ j k, Commute (P j) (P k))
    (s : Fin g → Bool) (k : Fin g) :
    P k * binarySymmetryProj P s = (signVal (s k) : ℂ) • binarySymmetryProj P s := by
  have haux : ∀ (n : ℕ) (Q : Fin n → Matrix ι ι ℂ) (t : Fin n → Bool) (j : Fin n),
      (∀ i, Q i * Q i = 1) → (∀ a b, Commute (Q a) (Q b)) →
      Q j * (List.ofFn fun i ↦ signProj (Q i) (t i)).prod =
        (signVal (t j) : ℂ) • (List.ofFn fun i ↦ signProj (Q i) (t i)).prod := by
    intro n
    induction n with
    | zero => intro _ _ j; exact j.elim0
    | succ m ih =>
        intro Q t j hinv' hcomm'
        rw [List.ofFn_succ, List.prod_cons]
        refine Fin.cases ?_ ?_ j
        · rw [← mul_assoc, Cslib.Quantum.mul_signProj (hinv' 0), smul_mul_assoc]
        · intro j'
          have hcj : Commute (Q j'.succ) (signProj (Q 0) (t 0)) :=
            ((hcomm' 0 j'.succ).signProj_left (t 0)).symm
          rw [← mul_assoc, hcj.eq, mul_assoc,
            ih (fun i ↦ Q i.succ) (fun i ↦ t i.succ) j'
              (fun i ↦ hinv' i.succ) (fun a b ↦ hcomm' a.succ b.succ),
            mul_smul_comm]
  exact haux g P s k hinv hcomm

/-- Resolution of the identity: `∑_{s : Fin g → Bool} Π̂_s = 1`. -/
theorem sum_binarySymmetryProj {g : ℕ} (P : Fin g → Matrix ι ι ℂ) :
    ∑ s : Fin g → Bool, binarySymmetryProj P s = 1 := by
  induction g with
  | zero =>
      simp [binarySymmetryProj]
  | succ m ih =>
      let e : Bool × (Fin m → Bool) ≃ (Fin (m + 1) → Bool) :=
        { toFun := fun p ↦ Fin.cons p.1 p.2
          invFun := fun s ↦ (s 0, fun i ↦ s i.succ)
          left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
          right_inv := fun s ↦ funext fun i ↦ Fin.cases (by simp) (fun _ ↦ by simp) i }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      have hfactor : ∀ b : Bool,
          ∑ t : Fin m → Bool, binarySymmetryProj P (Fin.cons b t) =
            signProj (P 0) b * ∑ t : Fin m → Bool, binarySymmetryProj (fun i ↦ P i.succ) t :=
        fun b ↦ by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          simp [binarySymmetryProj, List.ofFn_succ]
      simp only [e, Equiv.coe_fn_mk, hfactor, ih, mul_one]
      exact Cslib.Quantum.sum_signProj (P 0)

/-- `2^g`-term Pauli expansion of `Π̂_s` (`main.tex:712`):
`Π̂_s = 2^{-g} ∑_{A ⊆ Fin g} (∏_{k ∈ A} s_k) (∏_{k ∈ A} P_k)`. -/
theorem binarySymmetryProj_eq_sum_subsets {g : ℕ} (P : Fin g → Matrix ι ι ℂ) (s : Fin g → Bool) :
    binarySymmetryProj P s =
      ((2 : ℂ) ^ g)⁻¹ • ∑ A : Finset (Fin g),
        (∏ k ∈ A, (signVal (s k) : ℂ)) •
          (List.ofFn fun k : Fin g ↦ if k ∈ A then P k else 1).prod := by
  induction g with
  | zero =>
      simp only [binarySymmetryProj, Finset.univ_unique, Finset.sum_singleton, pow_zero, inv_one,
        one_smul, List.ofFn_zero, List.prod_nil]
      rw [Finset.eq_empty_of_isEmpty default]
      simp
  | succ m ih =>
      rw [binarySymmetryProj, List.ofFn_succ, List.prod_cons]
      have htail : (List.ofFn fun i : Fin m ↦ signProj (P i.succ) (s i.succ)).prod =
          binarySymmetryProj (fun i ↦ P i.succ) (fun i ↦ s i.succ) := rfl
      rw [htail, ih (fun i ↦ P i.succ) (fun i ↦ s i.succ)]
      let e : Bool × Finset (Fin m) ≃ Finset (Fin (m + 1)) :=
        { toFun := fun p ↦
            let B := p.2.map ⟨Fin.succ, Fin.succ_injective m⟩
            if p.1 then insert 0 B else B
          invFun := fun A ↦ (0 ∈ A, A.preimage Fin.succ (Fin.succ_injective m).injOn)
          left_inv := fun ⟨b, B⟩ ↦ by
            ext
            · cases b <;> simp
            · cases b <;> simp
          right_inv := fun A ↦ by
            ext k
            refine Fin.cases ?_ ?_ k
            · by_cases h0 : (0 : Fin (m + 1)) ∈ A <;> simp [h0]
            · intro i; by_cases h0 : (0 : Fin (m + 1)) ∈ A <;> simp [h0] }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
      have hfalse : ∀ B : Finset (Fin m),
          (∏ k ∈ e (false, B), (signVal (s k) : ℂ)) •
            (List.ofFn fun k : Fin (m + 1) ↦ if k ∈ e (false, B) then P k else 1).prod =
          (∏ i ∈ B, (signVal (s i.succ) : ℂ)) •
            (List.ofFn fun i : Fin m ↦ if i ∈ B then P i.succ else 1).prod := fun B ↦ by
        simp only [e, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte, Finset.prod_map,
          Function.Embedding.coeFn_mk, List.ofFn_succ, List.prod_cons, Finset.mem_map,
          Fin.succ_ne_zero, and_false, exists_false, one_mul]
        congr 2
        refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
        simp
      have htrue : ∀ B : Finset (Fin m),
          (∏ k ∈ e (true, B), (signVal (s k) : ℂ)) •
            (List.ofFn fun k : Fin (m + 1) ↦ if k ∈ e (true, B) then P k else 1).prod =
          ((signVal (s 0) : ℂ) • P 0) *
            ((∏ i ∈ B, (signVal (s i.succ) : ℂ)) •
              (List.ofFn fun i : Fin m ↦ if i ∈ B then P i.succ else 1).prod) := fun B ↦ by
        have h0not : (0 : Fin (m + 1)) ∉ B.map ⟨Fin.succ, Fin.succ_injective m⟩ := by
          simp
        simp only [e, Equiv.coe_fn_mk, ↓reduceIte, Finset.prod_insert h0not, Finset.prod_map,
          Function.Embedding.coeFn_mk, List.ofFn_succ, List.prod_cons, Finset.mem_insert,
          true_or, Fin.succ_ne_zero, false_or, Finset.mem_map, smul_mul_smul_comm]
        congr 3
        refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
        simp
      have hpow : ((2 : ℂ) ^ (m + 1))⁻¹ = ((2 : ℂ) ^ m)⁻¹ * (2⁻¹ : ℂ) := by
        rw [pow_succ', mul_inv]; ring
      simp only [hfalse, htrue, signProj, mul_smul_comm, smul_mul_assoc, add_mul, one_mul,
        smul_smul, hpow]
      congr 1
      rw [add_comm]
      congr 1
      rw [Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [mul_smul_comm, smul_smul, mul_comm]

/-- Commutation with a symmetric Hamiltonian: if `[P_k, H] = 0` for all `k`, then
`Π̂_s H Π̂_s = H Π̂_s` (`main.tex:712`). -/
theorem binarySymmetryProj_mul_H_mul_self {g : ℕ} {P : Fin g → Matrix ι ι ℂ}
    {H : Matrix ι ι ℂ} (hinv : ∀ k, P k * P k = 1) (hcomm : ∀ j k, Commute (P j) (P k))
    (hHcomm : ∀ k, Commute (P k) H) (s : Fin g → Bool) :
    binarySymmetryProj P s * H * binarySymmetryProj P s = H * binarySymmetryProj P s := by
  have hPiH : Commute (binarySymmetryProj P s) H :=
    list_prod_commute fun x hx ↦ by
      rw [List.mem_ofFn] at hx; rcases hx with ⟨k, rfl⟩
      exact (hHcomm k).signProj_left (s k)
  rw [hPiH.eq, mul_assoc, binarySymmetryProj_mul_self hinv hcomm s]

/-- Projected variational energy identity (`main.tex:709–712`):
`⟨Ψ | Π̂_s H Π̂_s | Ψ⟩ / ⟨Ψ | Π̂_s | Ψ⟩ = ⟨Ψ | H Π̂_s | Ψ⟩ / ⟨Ψ | Π̂_s | Ψ⟩`,
which equals the Rayleigh quotient `⟨Π̂_s Ψ | H | Π̂_s Ψ⟩ / ‖Π̂_s Ψ‖²` of the projected state. -/
theorem projectedEnergy_eq {g : ℕ} {P : Fin g → Matrix ι ι ℂ} {H : Matrix ι ι ℂ}
    (hP_H : ∀ k, (P k).IsHermitian) (hinv : ∀ k, P k * P k = 1)
    (hcomm : ∀ j k, Commute (P j) (P k)) (hHcomm : ∀ k, Commute (P k) H)
    (s : Fin g → Bool) (ψ : EuclideanSpace ℂ ι) :
    inner ℂ ψ ((binarySymmetryProj P s * H * binarySymmetryProj P s).toEuclideanLin ψ) =
      inner ℂ ψ ((H * binarySymmetryProj P s).toEuclideanLin ψ) ∧
    inner ℂ ψ ((binarySymmetryProj P s * H * binarySymmetryProj P s).toEuclideanLin ψ) =
      inner ℂ ((binarySymmetryProj P s).toEuclideanLin ψ)
        (H.toEuclideanLin ((binarySymmetryProj P s).toEuclideanLin ψ)) ∧
    inner ℂ ψ ((binarySymmetryProj P s).toEuclideanLin ψ) =
      ((‖(binarySymmetryProj P s).toEuclideanLin ψ‖ ^ 2 : ℝ) : ℂ) := by
  have hPiH := binarySymmetryProj_isHermitian hP_H hcomm s
  have hPi2 := binarySymmetryProj_mul_self hinv hcomm s
  refine ⟨by rw [binarySymmetryProj_mul_H_mul_self hinv hcomm hHcomm s], ?_, ?_⟩
  · rw [toEuclideanLin_mul, toEuclideanLin_mul, inner_toEuclideanLin_hermitian hPiH]
  · calc inner ℂ ψ ((binarySymmetryProj P s).toEuclideanLin ψ)
        = inner ℂ ψ ((binarySymmetryProj P s * binarySymmetryProj P s).toEuclideanLin ψ) := by
          rw [hPi2]
      _ = inner ℂ ψ ((binarySymmetryProj P s).toEuclideanLin
            ((binarySymmetryProj P s).toEuclideanLin ψ)) := by
          rw [toEuclideanLin_mul]
      _ = inner ℂ ((binarySymmetryProj P s).toEuclideanLin ψ)
            ((binarySymmetryProj P s).toEuclideanLin ψ) :=
          inner_toEuclideanLin_hermitian hPiH _ _
      _ = ((‖(binarySymmetryProj P s).toEuclideanLin ψ‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl

/-- Concrete Jordan–Wigner spin-parity symmetry generator `P_σ = ∏_{p=0}^{N-1} Z_{pσ}`
(`main.tex:693`), defined directly via `Cslib.Quantum.pauliZPow`. -/
noncomputable def spinParityOp (N : ℕ) (σ : Bool) :
    Matrix (Fin (2 * N) → Bool) (Fin (2 * N) → Bool) ℂ :=
  pauliZPow fun j : Fin (2 * N) ↦ ((spinOrbEquiv N).symm j).2 == σ

/-- Concrete Jordan–Wigner molecular inversion (`C_i`) symmetry generator
`P_{C_i} = ∏_{p ∈ A_u} Z_{p↑} Z_{p↓}` (`main.tex:698`), defined directly via
`Cslib.Quantum.pauliZPow`. -/
noncomputable def inversionOp (N : ℕ) (Au : Finset (Fin N)) :
    Matrix (Fin (2 * N) → Bool) (Fin (2 * N) → Bool) ℂ :=
  pauliZPow fun j : Fin (2 * N) ↦ ((spinOrbEquiv N).symm j).1 ∈ Au

/-- `spinParityOp` and `inversionOp` are Hermitian, involutory, and pairwise commuting
(`main.tex:693–701`). -/
theorem jw_symmetry_generators_valid (N : ℕ) (Au : Finset (Fin N)) (σ τ : Bool) :
    (spinParityOp N σ).IsHermitian ∧
    spinParityOp N σ * spinParityOp N σ = 1 ∧
    (inversionOp N Au).IsHermitian ∧
    inversionOp N Au * inversionOp N Au = 1 ∧
    Commute (spinParityOp N σ) (spinParityOp N τ) ∧
    Commute (spinParityOp N σ) (inversionOp N Au) := by
  refine ⟨Cslib.Quantum.pauliZPow_isHermitian _, Cslib.Quantum.pauliZPow_mul_self _,
    Cslib.Quantum.pauliZPow_isHermitian _, Cslib.Quantum.pauliZPow_mul_self _, ?_, ?_⟩
  · rw [Commute, SemiconjBy, spinParityOp, spinParityOp, Cslib.Quantum.pauliZPow_mul,
      Cslib.Quantum.pauliZPow_mul, add_comm]
  · rw [Commute, SemiconjBy, spinParityOp, inversionOp, Cslib.Quantum.pauliZPow_mul,
      Cslib.Quantum.pauliZPow_mul, add_comm]

end BinarySymmetryProjectors

end Papers.arxiv_2408_01833
