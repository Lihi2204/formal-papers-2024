module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Pandelis
   Kourtessis, Symeon Chatzinotas, Dimitra I. Kaklamani, Iakovos S. Venieris, "Achievable Rate
   Optimization for Large Stacked Intelligent Metasurfaces Based on Statistical CSI",
   arXiv:2405.18920 (v1), https://arxiv.org/abs/2405.18920v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2405_18920.DownlinkSINR
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Instances.Matrix

/-!
# SIM Objectives, Closed-Form Wirtinger Gradient, and Global Smoothness (Section IV & Appendix A)

Formalizes Eqs. (12a), (13a), Proposition 2 (Eqs. (18)–(20)),
Appendix A (Eqs. (32)–(37)), Fréchet/`TauCeti.conjWirtingerDeriv` bridges,
global $C^2$ smoothness of `layerObjective`, and the Eq. (18) erratum of `arXiv:2405.18920v1`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2405_18920

open Matrix Complex
open scoped Matrix BigOperators ComplexOrder Topology

/-! ### 1. Joint and Single-Layer Sum Spectral-Efficiency Objectives -/

/-- Joint sum spectral-efficiency objective $f(\boldsymbol{\phi}, \mathbf{p}) =
\sum_{k=1}^K \log_2(1 + D_k / I_k)$ (`LargeSIMRateDouble.tex:205`,
Eq. (12a)). -/
noncomputable def jointObjective {K L N : ℕ} (β κ σ : Fin K → ℝ) (h_LoS : Fin K → Fin N → ℂ)
    (R : Matrix (Fin N) (Fin N) ℂ) (W : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → Fin N → ℂ) (ϕ : Fin L → Fin N → ℂ) (p : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, Real.logb 2 (1 + sinrNumerator p κ h_LoS (simMatrix ϕ W) w k /
    sinrDenominator p β κ σ h_LoS R (simMatrix ϕ W) w k)
theorem jointObjective_def {K L N : ℕ} (β κ σ : Fin K → ℝ) (h_LoS : Fin K → Fin N → ℂ)
    (R : Matrix (Fin N) (Fin N) ℂ) (W : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → Fin N → ℂ) (ϕ : Fin L → Fin N → ℂ) (p : Fin K → ℝ) :
    jointObjective β κ σ h_LoS R W w ϕ p =
      ∑ k : Fin K, Real.logb 2 (1 + sinrNumerator p κ h_LoS (simMatrix ϕ W) w k /
        sinrDenominator p β κ σ h_LoS R (simMatrix ϕ W) w k) := (rfl)

/-- The joint objective $f(\boldsymbol{\phi}, \mathbf{p})$ of Eq. (12a) coincides with the sum
spectral efficiency Eq. (6) evaluated at the closed-form SINR Eq. (8). -/
theorem jointObjective_eq_sumSpectralEfficiency {K L N : ℕ} (β κ σ : Fin K → ℝ)
    (h_LoS : Fin K → Fin N → ℂ) (R : Matrix (Fin N) (Fin N) ℂ)
    (W : Fin L → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ)
    (ϕ : Fin L → Fin N → ℂ) (p : Fin K → ℝ) :
    jointObjective β κ σ h_LoS R W w ϕ p =
      sumSpectralEfficiency (fun k ↦ closedFormSINR p β κ σ h_LoS R (simMatrix ϕ W) w k) := (rfl)

/-- Single-layer objective $f(\boldsymbol{\phi}_l)$ (`LargeSIMRateDouble.tex:228`, Eq. (13a)). -/
noncomputable def layerObjective {K L N : ℕ} (β κ σ : Fin K → ℝ) (h_LoS : Fin K → Fin N → ℂ)
    (R : Matrix (Fin N) (Fin N) ℂ) (W : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → Fin N → ℂ) (ϕ : Fin L → Fin N → ℂ) (p : Fin K → ℝ)
    (l : Fin L) (ϕ_l : Fin N → ℂ) : ℝ :=
  jointObjective β κ σ h_LoS R W w (Function.update ϕ l ϕ_l) p
theorem layerObjective_def {K L N : ℕ} (β κ σ : Fin K → ℝ) (h_LoS : Fin K → Fin N → ℂ)
    (R : Matrix (Fin N) (Fin N) ℂ) (W : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → Fin N → ℂ) (ϕ : Fin L → Fin N → ℂ) (p : Fin K → ℝ)
    (l : Fin L) (ϕ_l : Fin N → ℂ) :
    layerObjective β κ σ h_LoS R W w ϕ p l ϕ_l =
      jointObjective β κ σ h_LoS R W w (Function.update ϕ l ϕ_l) p := (rfl)
@[simp] theorem layerObjective_self {K L N : ℕ} (β κ σ : Fin K → ℝ) (h_LoS : Fin K → Fin N → ℂ)
    (R : Matrix (Fin N) (Fin N) ℂ) (W : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → Fin N → ℂ) (ϕ : Fin L → Fin N → ℂ) (p : Fin K → ℝ) (l : Fin L) :
    layerObjective β κ σ h_LoS R W w ϕ p l (ϕ l) = jointObjective β κ σ h_LoS R W w ϕ p := by
  simp [layerObjective_def]

/-! ### 2. Closed-Form Gradient Definitions and Layer Perturbation Linear Map -/

/-- Entrywise complex conjugate $\mathbf{M}^* = (\mathbf{M}^{\mathsf{H}})^{\mathsf{T}}$. -/
def matConj {m n : Type*} (M : Matrix m n ℂ) : Matrix m n ℂ := Mᴴᵀ
theorem matConj_def {m n : Type*} (M : Matrix m n ℂ) : matConj M = Mᴴᵀ := (rfl)
@[simp] theorem matConj_apply {m n : Type*} (M : Matrix m n ℂ) (i : m) (j : n) :
    matConj M i j = star (M i j) := (rfl)

/-- Closed-form Wirtinger gradient $\nabla_{\boldsymbol{\phi}_l} D_k$ of the SINR numerator $D_k$
(`LargeSIMRateDouble.tex:276-277,418-419`, Eq. (19)). -/
noncomputable def gradSinrNumerator {K N : ℕ} (p κ : Fin K → ℝ) (h_LoS : Fin K → Fin N → ℂ)
    (G A_l C_l : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ) (k : Fin K) : Fin N → ℂ :=
  fun n ↦ ((p k * κ k : ℝ) : ℂ) * Matrix.diag
    (matConj C_l * Matrix.vecMulVec (star (w k)) (w k) * Gᵀ *
      Matrix.vecMulVec (star (h_LoS k)) (h_LoS k) * matConj A_l) n
theorem gradSinrNumerator_def {K N : ℕ} (p κ : Fin K → ℝ) (h_LoS : Fin K → Fin N → ℂ)
    (G A_l C_l : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ) (k : Fin K) :
    gradSinrNumerator p κ h_LoS G A_l C_l w k = fun n ↦ ((p k * κ k : ℝ) : ℂ) * Matrix.diag
      (matConj C_l * Matrix.vecMulVec (star (w k)) (w k) * Gᵀ *
        Matrix.vecMulVec (star (h_LoS k)) (h_LoS k) * matConj A_l) n := (rfl)
theorem gradSinrNumerator_apply {K N : ℕ} (p κ : Fin K → ℝ) (h_LoS : Fin K → Fin N → ℂ)
    (G A_l C_l : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ) (k : Fin K) (n : Fin N) :
    gradSinrNumerator p κ h_LoS G A_l C_l w k n = ((p k * κ k : ℝ) : ℂ) * Matrix.diag
      (matConj C_l * Matrix.vecMulVec (star (w k)) (w k) * Gᵀ *
        Matrix.vecMulVec (star (h_LoS k)) (h_LoS k) * matConj A_l) n := (rfl)

/-- Closed-form Wirtinger gradient of the NLoS trace quadratic form in Appendix A Eq. (37)
(`LargeSIMRateDouble.tex:430`). -/
def gradTraceTerm {N : ℕ} (R G A_l C_l : Matrix (Fin N) (Fin N) ℂ) (w_i : Fin N → ℂ) :
    Fin N → ℂ :=
  Matrix.diag (matConj C_l * Matrix.vecMulVec (star w_i) w_i * Gᵀ * R * matConj A_l)
theorem gradTraceTerm_def {N : ℕ} (R G A_l C_l : Matrix (Fin N) (Fin N) ℂ) (w_i : Fin N → ℂ) :
    gradTraceTerm R G A_l C_l w_i =
      Matrix.diag (matConj C_l * Matrix.vecMulVec (star w_i) w_i * Gᵀ * R * matConj A_l) := (rfl)
theorem gradTraceTerm_apply {N : ℕ} (R G A_l C_l : Matrix (Fin N) (Fin N) ℂ)
    (w_i : Fin N → ℂ) (n : Fin N) :
    gradTraceTerm R G A_l C_l w_i n = Matrix.diag
      (matConj C_l * Matrix.vecMulVec (star w_i) w_i * Gᵀ * R * matConj A_l) n := (rfl)

/-- Closed-form Wirtinger gradient $\nabla_{\boldsymbol{\phi}_l} I_k$ of the SINR denominator
$I_k$ (`LargeSIMRateDouble.tex:278-280`, Eq. (20)). -/
noncomputable def gradSinrDenominator {K N : ℕ} (p κ : Fin K → ℝ) (h_LoS : Fin K → Fin N → ℂ)
    (R G A_l C_l : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ) (k : Fin K) : Fin N → ℂ :=
  fun n ↦ (∑ i : Fin K, ((p i : ℝ) : ℂ) * gradTraceTerm R G A_l C_l (w i) n) +
    (∑ i ∈ Finset.univ.erase k, ((p i * κ k : ℝ) : ℂ) * Matrix.diag
      (matConj C_l * Matrix.vecMulVec (star (w i)) (w i) * Gᵀ *
        Matrix.vecMulVec (star (h_LoS k)) (h_LoS k) * matConj A_l) n)
theorem gradSinrDenominator_def {K N : ℕ} (p κ : Fin K → ℝ) (h_LoS : Fin K → Fin N → ℂ)
    (R G A_l C_l : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ) (k : Fin K) :
    gradSinrDenominator p κ h_LoS R G A_l C_l w k = fun n ↦
      (∑ i : Fin K, ((p i : ℝ) : ℂ) * gradTraceTerm R G A_l C_l (w i) n) +
        (∑ i ∈ Finset.univ.erase k, ((p i * κ k : ℝ) : ℂ) * Matrix.diag
          (matConj C_l * Matrix.vecMulVec (star (w i)) (w i) * Gᵀ *
            Matrix.vecMulVec (star (h_LoS k)) (h_LoS k) * matConj A_l) n) := (rfl)
theorem gradSinrDenominator_apply {K N : ℕ} (p κ : Fin K → ℝ) (h_LoS : Fin K → Fin N → ℂ)
    (R G A_l C_l : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ) (k : Fin K) (n : Fin N) :
    gradSinrDenominator p κ h_LoS R G A_l C_l w k n =
      (∑ i : Fin K, ((p i : ℝ) : ℂ) * gradTraceTerm R G A_l C_l (w i) n) +
        (∑ i ∈ Finset.univ.erase k, ((p i * κ k : ℝ) : ℂ) * Matrix.diag
          (matConj C_l * Matrix.vecMulVec (star (w i)) (w i) * Gᵀ *
            Matrix.vecMulVec (star (h_LoS k)) (h_LoS k) * matConj A_l) n) := (rfl)

/-- Printed formula for $\nabla_{\boldsymbol{\phi}_l} f(\boldsymbol{\phi}_l)$ in Proposition 2,
Eq. (18) (`LargeSIMRateDouble.tex:272`). -/
noncomputable def printedGradObjective {K N : ℕ} (p β κ σ : Fin K → ℝ) (h_LoS : Fin K → Fin N → ℂ)
    (R G A_l C_l : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ) : Fin N → ℂ :=
  fun n ↦ (((1 / Real.logb 2 (Real.exp 1) : ℝ) : ℂ)) * ∑ k : Fin K,
    (((sinrDenominator p β κ σ h_LoS R G w k : ℂ) * gradSinrNumerator p κ h_LoS G A_l C_l w k n -
        (sinrNumerator p κ h_LoS G w k : ℂ) * gradSinrDenominator p κ h_LoS R G A_l C_l w k n) /
      (((1 + closedFormSINR p β κ σ h_LoS R G w k) *
        sinrDenominator p β κ σ h_LoS R G w k : ℝ) : ℂ))
theorem printedGradObjective_def {K N : ℕ} (p β κ σ : Fin K → ℝ) (h_LoS : Fin K → Fin N → ℂ)
    (R G A_l C_l : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ) :
    printedGradObjective p β κ σ h_LoS R G A_l C_l w = fun n ↦
      (((1 / Real.logb 2 (Real.exp 1) : ℝ) : ℂ)) * ∑ k : Fin K,
        (((sinrDenominator p β κ σ h_LoS R G w k : ℂ) * gradSinrNumerator p κ h_LoS G A_l C_l
            w k n - (sinrNumerator p κ h_LoS G w k : ℂ) * gradSinrDenominator p κ h_LoS R G A_l
            C_l w k n) / (((1 + closedFormSINR p β κ σ h_LoS R G w k) *
            sinrDenominator p β κ σ h_LoS R G w k : ℝ) : ℂ)) := (rfl)
theorem printedGradObjective_apply {K N : ℕ} (p β κ σ : Fin K → ℝ) (h_LoS : Fin K → Fin N → ℂ)
    (R G A_l C_l : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ) (n : Fin N) :
    printedGradObjective p β κ σ h_LoS R G A_l C_l w n =
      (((1 / Real.logb 2 (Real.exp 1) : ℝ) : ℂ)) * ∑ k : Fin K,
        (((sinrDenominator p β κ σ h_LoS R G w k : ℂ) * gradSinrNumerator p κ h_LoS G A_l C_l
            w k n - (sinrNumerator p κ h_LoS G w k : ℂ) * gradSinrDenominator p κ h_LoS R G A_l
            C_l w k n) / (((1 + closedFormSINR p β κ σ h_LoS R G w k) *
            sinrDenominator p β κ σ h_LoS R G w k : ℝ) : ℂ)) := (rfl)

/-- Exact Wirtinger gradient $\nabla_{\boldsymbol{\phi}_l} f(\boldsymbol{\phi}_l) =
\frac{\partial f}{\partial \boldsymbol{\phi}_l^*}$ derived from
$f = \sum_k \log_2(1 + D_k/I_k)$. -/
noncomputable def exactGradObjective {K N : ℕ} (p β κ σ : Fin K → ℝ) (h_LoS : Fin K → Fin N → ℂ)
    (R G A_l C_l : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ) : Fin N → ℂ :=
  fun n ↦ ((Real.logb 2 (Real.exp 1) : ℝ) : ℂ) * ∑ k : Fin K,
    (((sinrDenominator p β κ σ h_LoS R G w k : ℂ) * gradSinrNumerator p κ h_LoS G A_l C_l w k n -
        (sinrNumerator p κ h_LoS G w k : ℂ) * gradSinrDenominator p κ h_LoS R G A_l C_l w k n) /
      (((1 + closedFormSINR p β κ σ h_LoS R G w k) *
        sinrDenominator p β κ σ h_LoS R G w k ^ 2 : ℝ) : ℂ))
theorem exactGradObjective_def {K N : ℕ} (p β κ σ : Fin K → ℝ) (h_LoS : Fin K → Fin N → ℂ)
    (R G A_l C_l : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ) :
    exactGradObjective p β κ σ h_LoS R G A_l C_l w = fun n ↦
      ((Real.logb 2 (Real.exp 1) : ℝ) : ℂ) * ∑ k : Fin K,
        (((sinrDenominator p β κ σ h_LoS R G w k : ℂ) * gradSinrNumerator p κ h_LoS G A_l C_l
            w k n - (sinrNumerator p κ h_LoS G w k : ℂ) * gradSinrDenominator p κ h_LoS R G A_l
            C_l w k n) / (((1 + closedFormSINR p β κ σ h_LoS R G w k) *
            sinrDenominator p β κ σ h_LoS R G w k ^ 2 : ℝ) : ℂ)) := (rfl)
theorem exactGradObjective_apply {K N : ℕ} (p β κ σ : Fin K → ℝ) (h_LoS : Fin K → Fin N → ℂ)
    (R G A_l C_l : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ) (n : Fin N) :
    exactGradObjective p β κ σ h_LoS R G A_l C_l w n =
      ((Real.logb 2 (Real.exp 1) : ℝ) : ℂ) * ∑ k : Fin K,
        (((sinrDenominator p β κ σ h_LoS R G w k : ℂ) * gradSinrNumerator p κ h_LoS G A_l C_l
            w k n - (sinrNumerator p κ h_LoS G w k : ℂ) * gradSinrDenominator p κ h_LoS R G A_l
            C_l w k n) / (((1 + closedFormSINR p β κ σ h_LoS R G w k) *
            sinrDenominator p β κ σ h_LoS R G w k ^ 2 : ℝ) : ℂ)) := (rfl)

/-- Differential $d\mathbf{G}(\boldsymbol{\delta}) =
\mathbf{A}_l \, \mathrm{diag}(\boldsymbol{\delta}) \, \mathbf{C}_l$. -/
def simMatrixDiff {N : ℕ} (A_l C_l : Matrix (Fin N) (Fin N) ℂ) (δ : Fin N → ℂ) :
    Matrix (Fin N) (Fin N) ℂ := A_l * layerPhaseMatrix δ * C_l
theorem simMatrixDiff_def {N : ℕ} (A_l C_l : Matrix (Fin N) (Fin N) ℂ) (δ : Fin N → ℂ) :
    simMatrixDiff A_l C_l δ = A_l * layerPhaseMatrix δ * C_l := (rfl)
@[simp] theorem simMatrixDiff_zero {N : ℕ} (A_l C_l : Matrix (Fin N) (Fin N) ℂ) :
    simMatrixDiff A_l C_l 0 = 0 := by simp [simMatrixDiff_def, layerPhaseMatrix_def]
theorem simMatrixDiff_add {N : ℕ} (A_l C_l : Matrix (Fin N) (Fin N) ℂ) (δ₁ δ₂ : Fin N → ℂ) :
    simMatrixDiff A_l C_l (δ₁ + δ₂) = simMatrixDiff A_l C_l δ₁ + simMatrixDiff A_l C_l δ₂ := by
  simp only [simMatrixDiff_def, layerPhaseMatrix_def]
  rw [show Matrix.diagonal (δ₁ + δ₂) = Matrix.diagonal δ₁ + Matrix.diagonal δ₂ from
    (Matrix.diagonal_add _ _).symm, Matrix.mul_add, Matrix.add_mul]
theorem simMatrixDiff_smul {N : ℕ} (A_l C_l : Matrix (Fin N) (Fin N) ℂ) (c : ℂ)
    (δ : Fin N → ℂ) : simMatrixDiff A_l C_l (c • δ) = c • simMatrixDiff A_l C_l δ := by
  simp only [simMatrixDiff_def, layerPhaseMatrix_def]
  rw [Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]
theorem simMatrixDiff_real_smul {N : ℕ} (A_l C_l : Matrix (Fin N) (Fin N) ℂ) (t : ℝ)
    (δ : Fin N → ℂ) : simMatrixDiff A_l C_l (t • δ) = t • simMatrixDiff A_l C_l δ := by
  rw [← Complex.coe_smul, simMatrixDiff_smul, Complex.coe_smul]
private lemma simMatrixDiff_apply {N : ℕ} (A_l C_l : Matrix (Fin N) (Fin N) ℂ)
    (δ : Fin N → ℂ) (i j : Fin N) :
    simMatrixDiff A_l C_l δ i j = ∑ n : Fin N, A_l i n * δ n * C_l n j := by
  simp only [simMatrixDiff_def, layerPhaseMatrix_def, Matrix.mul_apply, Matrix.diagonal_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Continuous $\mathbb{R}$-linear perturbation map
$\boldsymbol{\delta} \mapsto \mathbf{A}_l \mathrm{diag}(\boldsymbol{\delta}) \mathbf{C}_l$. -/
noncomputable def simMatrixDiffCLM {N : ℕ} (A_l C_l : Matrix (Fin N) (Fin N) ℂ) :
    (Fin N → ℂ) →L[ℝ] Matrix (Fin N) (Fin N) ℂ where
  toFun := simMatrixDiff A_l C_l
  map_add' := simMatrixDiff_add A_l C_l
  map_smul' := simMatrixDiff_real_smul A_l C_l
  cont := by refine continuous_matrix fun i j ↦ ?_; simp_rw [simMatrixDiff_apply]; fun_prop
@[simp] theorem simMatrixDiffCLM_apply {N : ℕ} (A_l C_l : Matrix (Fin N) (Fin N) ℂ)
    (δ : Fin N → ℂ) : simMatrixDiffCLM A_l C_l δ = simMatrixDiff A_l C_l δ := (rfl)

/-- Exact affine perturbation of $\mathbf{G}(\boldsymbol{\phi}_l)$ under
$\boldsymbol{\phi}_l \mapsto \boldsymbol{\phi}_l + \boldsymbol{\delta}$. -/
theorem simMatrix_update_add {L N : ℕ} (ϕ : Fin L → Fin N → ℂ)
    (W : Fin L → Matrix (Fin N) (Fin N) ℂ) (l : Fin L) (ϕ_l δ : Fin N → ℂ) :
    simMatrix (Function.update ϕ l (ϕ_l + δ)) W = simMatrix (Function.update ϕ l ϕ_l) W +
      simMatrixDiff (simUpperMatrix ϕ W l) (simLowerMatrix ϕ W l) δ := by
  simp only [simMatrix_update_layer, simMatrixDiff_def, layerPhaseMatrix_def]
  rw [show Matrix.diagonal (ϕ_l + δ) = Matrix.diagonal ϕ_l + Matrix.diagonal δ from
    (Matrix.diagonal_add _ _).symm, Matrix.mul_add, Matrix.add_mul]

/-! ### 3. Proof of Appendix A: Trace, Transpose, and Perturbations -/

/-- Trace-diagonal identity used in Appendix A (`LargeSIMRateDouble.tex:414-430`). -/
theorem trace_mul_diagonal_star {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (δ : Fin N → ℂ) :
    (M * layerPhaseMatrix (star δ)).trace = Matrix.diag Mᵀ ⬝ᵥ star δ := by
  rw [layerPhaseMatrix_def]; simp [Matrix.trace, dotProduct]

/-- Transpose of a rank-one Hermitian outer product matrix. -/
theorem vecMulVec_star_transpose {N : ℕ} (v : Fin N → ℂ) :
    (Matrix.vecMulVec v (star v))ᵀ = Matrix.vecMulVec (star v) v := by
  ext i j; simp [Matrix.transpose_apply, Matrix.vecMulVec_apply, mul_comm]

/-- Transpose factorization connecting Appendix A Eq. (33) to Eq. (35) and Prop. 2 Eq. (19). -/
theorem transpose_los_gradient_matrix {N : ℕ}
    (A_l G C_l : Matrix (Fin N) (Fin N) ℂ) (h w : Fin N → ℂ) :
    (A_lᴴ * Matrix.vecMulVec h (star h) * G * Matrix.vecMulVec w (star w) * C_lᴴ)ᵀ =
      matConj C_l * Matrix.vecMulVec (star w) w * Gᵀ *
        Matrix.vecMulVec (star h) h * matConj A_l := by
  simp only [Matrix.transpose_mul, vecMulVec_star_transpose, matConj_def, Matrix.mul_assoc]

/-- Transpose factorization connecting Appendix A Eq. (36) to Eq. (37) and Prop. 2 Eq. (20) under
symmetry $\mathbf{R}^{\mathsf{T}} = \mathbf{R}$ (`LargeSIMRateDouble.tex:279,425,430`). -/
theorem transpose_nlos_gradient_matrix {N : ℕ}
    (A_l R G C_l : Matrix (Fin N) (Fin N) ℂ) (w : Fin N → ℂ) (hR : Rᵀ = R) :
    (A_lᴴ * R * G * Matrix.vecMulVec w (star w) * C_lᴴ)ᵀ =
      matConj C_l * Matrix.vecMulVec (star w) w * Gᵀ * R * matConj A_l := by
  simp only [Matrix.transpose_mul, vecMulVec_star_transpose, hR, matConj_def, Matrix.mul_assoc]

/-- Matrix factorization $\mathbf{G} \mathbf{w} (\mathbf{G} \mathbf{w})^{\mathsf{H}} =
\mathbf{G} \mathbf{w} \mathbf{w}^{\mathsf{H}} \mathbf{G}^{\mathsf{H}}$. -/
theorem beamOuterMatrix_eq_mul_vecMulVec_mul_conjTranspose {N : ℕ}
    (G : Matrix (Fin N) (Fin N) ℂ) (w : Fin N → ℂ) :
    beamOuterMatrix G w = G * Matrix.vecMulVec w (star w) * Gᴴ := by
  ext i j; simp only [beamOuterMatrix_apply, mulVec, dotProduct, Matrix.mul_apply,
    Matrix.vecMulVec_apply, Matrix.conjTranspose_apply, Pi.star_apply,
    star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma effectiveChannel_add_matrix {N : ℕ} (h : Fin N → ℂ)
    (G₁ G₂ : Matrix (Fin N) (Fin N) ℂ) (w : Fin N → ℂ) :
    effectiveChannel h (G₁ + G₂) w = effectiveChannel h G₁ w + effectiveChannel h G₂ w := by
  simp only [effectiveChannel_def, Matrix.add_mulVec, dotProduct_add]

private lemma effectiveChannel_simMatrixDiff {N : ℕ}
    (A_l C_l : Matrix (Fin N) (Fin N) ℂ) (h w δ : Fin N → ℂ) :
    effectiveChannel h (simMatrixDiff A_l C_l δ) w =
      ∑ n : Fin N, (A_lᵀ *ᵥ star h) n * (C_l *ᵥ w) n * δ n := by
  rw [effectiveChannel_def, simMatrixDiff_def, layerPhaseMatrix_def,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    show Matrix.diagonal δ *ᵥ (C_l *ᵥ w) = fun n ↦ δ n * (C_l *ᵥ w) n from
      funext (Matrix.mulVec_diagonal _ _)]
  generalize C_l *ᵥ w = u
  simp only [dotProduct, mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma effectiveChannel_mul_star_diff_eq_trace {N : ℕ}
    (A_l G C_l : Matrix (Fin N) (Fin N) ℂ) (h w δ : Fin N → ℂ) :
    effectiveChannel h G w * star (effectiveChannel h (simMatrixDiff A_l C_l δ) w) =
      (A_lᴴ * Matrix.vecMulVec h (star h) * G *
        Matrix.vecMulVec w (star w) * C_lᴴ * layerPhaseMatrix (star δ)).trace := by
  rw [trace_mul_diagonal_star, transpose_los_gradient_matrix,
    show matConj C_l * Matrix.vecMulVec (star w) w * Gᵀ =
        Matrix.vecMulVec (matConj C_l *ᵥ star w) (G *ᵥ w) by
      rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose],
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose,
    effectiveChannel_simMatrixDiff]
  have hvec (n : Fin N) : (Matrix.vecMulVec (matConj C_l *ᵥ star w) (G *ᵥ w) *ᵥ star h) n =
      (matConj C_l *ᵥ star w) n * effectiveChannel h G w := by
    simp only [mulVec, dotProduct, Matrix.vecMulVec_apply, effectiveChannel_def, Pi.star_apply,
      Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [dotProduct, Matrix.diag_apply, Matrix.vecMulVec_apply, hvec,
    Pi.star_apply, star_sum, star_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show (matConj C_l *ᵥ star w) n = star ((C_l *ᵥ w) n) from by
      simp [mulVec, dotProduct, matConj_apply],
    show ((matConj A_l)ᵀ *ᵥ h) n = star ((A_lᵀ *ᵥ star h) n) from by
      simp [mulVec, dotProduct, matConj_apply]]; ring

/-- **Appendix A Equations (32)–(35)** (`LargeSIMRateDouble.tex:411-420`). -/
theorem differential_sinrNumerator_conj_term {K N : ℕ} (p κ : Fin K → ℝ)
    (h_LoS : Fin K → Fin N → ℂ) (G A_l C_l : Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → Fin N → ℂ) (k : Fin K) (δ : Fin N → ℂ) : ((p k * κ k : ℝ) : ℂ) *
        (A_lᴴ * Matrix.vecMulVec (h_LoS k) (star (h_LoS k)) * G *
          Matrix.vecMulVec (w k) (star (w k)) * C_lᴴ * layerPhaseMatrix (star δ)).trace =
      gradSinrNumerator p κ h_LoS G A_l C_l w k ⬝ᵥ star δ := by
  rw [trace_mul_diagonal_star, transpose_los_gradient_matrix]
  simp only [gradSinrNumerator_def, dotProduct, Finset.mul_sum, mul_assoc]

private lemma normSq_add_eq {z dz : ℂ} :
    Complex.normSq (z + dz) = Complex.normSq z + 2 * (z * star dz).re + Complex.normSq dz := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    RCLike.star_def, Complex.conj_re, Complex.conj_im]; ring

/-- Exact finite-difference perturbation expansion of $D_k$. -/
theorem sinrNumerator_perturbation {K N : ℕ} (p κ : Fin K → ℝ)
    (h_LoS : Fin K → Fin N → ℂ) (G A_l C_l : Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → Fin N → ℂ) (k : Fin K) (δ : Fin N → ℂ) :
    sinrNumerator p κ h_LoS (G + simMatrixDiff A_l C_l δ) w k - sinrNumerator p κ h_LoS G w k =
      2 * (gradSinrNumerator p κ h_LoS G A_l C_l w k ⬝ᵥ star δ).re +
        sinrNumerator p κ h_LoS (simMatrixDiff A_l C_l δ) w k := by
  simp only [sinrNumerator_def, effectiveChannel_add_matrix, normSq_add_eq]
  have htr := congrArg Complex.re (congrArg ((((p k * κ k : ℝ) : ℂ) * ·))
    (effectiveChannel_mul_star_diff_eq_trace A_l G C_l (h_LoS k) (w k) δ))
  rw [differential_sinrNumerator_conj_term, Complex.re_ofReal_mul] at htr; linarith

/-- **Appendix A Equations (36)–(37)** (`LargeSIMRateDouble.tex:423-431`). -/
theorem differential_traceTerm_conj_term {N : ℕ}
    (R G A_l C_l : Matrix (Fin N) (Fin N) ℂ) (w_i δ : Fin N → ℂ) (hR : Rᵀ = R) :
    (A_lᴴ * R * G * Matrix.vecMulVec w_i (star w_i) * C_lᴴ * layerPhaseMatrix (star δ)).trace =
      gradTraceTerm R G A_l C_l w_i ⬝ᵥ star δ := by
  rw [trace_mul_diagonal_star, transpose_nlos_gradient_matrix A_l R G C_l w_i hR,
    gradTraceTerm_def]

/-- **Appendix A Equations (32)–(37) and Proposition 2 Eq. (20)**. -/
theorem differential_sinrDenominator_conj_term {K N : ℕ} (p κ : Fin K → ℝ)
    (h_LoS : Fin K → Fin N → ℂ) (R G A_l C_l : Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → Fin N → ℂ) (k : Fin K) (δ : Fin N → ℂ) (hR : Rᵀ = R) :
    (∑ i : Fin K, ((p i : ℝ) : ℂ) * (A_lᴴ * R * G * Matrix.vecMulVec (w i) (star (w i)) * C_lᴴ *
          layerPhaseMatrix (star δ)).trace) + (∑ i ∈ Finset.univ.erase k, ((p i * κ k : ℝ) : ℂ) *
        (A_lᴴ * Matrix.vecMulVec (h_LoS k) (star (h_LoS k)) * G *
          Matrix.vecMulVec (w i) (star (w i)) * C_lᴴ * layerPhaseMatrix (star δ)).trace) =
      gradSinrDenominator p κ h_LoS R G A_l C_l w k ⬝ᵥ star δ := by
  simp_rw [differential_traceTerm_conj_term R G A_l C_l _ δ hR,
    trace_mul_diagonal_star, transpose_los_gradient_matrix]
  simp only [gradSinrDenominator_def, dotProduct, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ),
    Finset.sum_comm (s := Finset.univ.erase k) (t := Finset.univ)]

private lemma trace_beamOuterMatrix_perturbation {N : ℕ}
    (R G A_l C_l : Matrix (Fin N) (Fin N) ℂ) (w_i δ : Fin N → ℂ)
    (hR_symm : Rᵀ = R) (hR_herm : Rᴴ = R) :
    ((beamOuterMatrix (G + simMatrixDiff A_l C_l δ) w_i * R).trace).re -
        ((beamOuterMatrix G w_i * R).trace).re =
      2 * (gradTraceTerm R G A_l C_l w_i ⬝ᵥ star δ).re +
        ((beamOuterMatrix (simMatrixDiff A_l C_l δ) w_i * R).trace).re := by
  let W_i := Matrix.vecMulVec w_i (star w_i); let dG := simMatrixDiff A_l C_l δ
  have hW_herm : W_iᴴ = W_i := by ext; simp [W_i, Matrix.vecMulVec_apply, mul_comm]
  have hanti : (G * W_i * dGᴴ * R).trace = gradTraceTerm R G A_l C_l w_i ⬝ᵥ star δ := by
    rw [← differential_traceTerm_conj_term R G A_l C_l w_i δ hR_symm]
    have hdG : dGᴴ = C_lᴴ * layerPhaseMatrix (star δ) * A_lᴴ := by
      simp [dG, simMatrixDiff_def, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [show G * W_i * dGᴴ * R = (G * W_i * C_lᴴ * layerPhaseMatrix (star δ)) * (A_lᴴ * R)
      from by rw [hdG]; simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
    simp only [W_i, Matrix.mul_assoc]
  have hholo : (dG * W_i * Gᴴ * R).trace = star ((G * W_i * dGᴴ * R).trace) := by
    rw [← Matrix.trace_conjTranspose, show (G * W_i * dGᴴ * R)ᴴ = R * (dG * W_i * Gᴴ) from by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hR_herm, hW_herm, Matrix.mul_assoc], Matrix.trace_mul_comm]
  have hre := congrArg Complex.re (show (beamOuterMatrix (G + dG) w_i * R).trace =
      (beamOuterMatrix G w_i * R).trace +
        ((dG * W_i * Gᴴ * R).trace + (G * W_i * dGᴴ * R).trace) +
      (beamOuterMatrix dG w_i * R).trace from by
    simp only [beamOuterMatrix_eq_mul_vecMulVec_mul_conjTranspose, W_i, Matrix.conjTranspose_add,
      Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]; abel)
  simp only [Complex.add_re, hholo, hanti, RCLike.star_def, Complex.conj_re] at hre; linarith

/-- Exact finite-difference perturbation expansion of $I_k$ when
$\mathbf{R}^{\mathsf{T}} = \mathbf{R}$ and $\mathbf{R}^{\mathsf{H}} = \mathbf{R}$. -/
theorem sinrDenominator_perturbation {K N : ℕ} (p β κ σ : Fin K → ℝ)
    (h_LoS : Fin K → Fin N → ℂ) (R G A_l C_l : Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → Fin N → ℂ) (k : Fin K) (δ : Fin N → ℂ) (hR_symm : Rᵀ = R) (hR_herm : Rᴴ = R) :
    sinrDenominator p β κ σ h_LoS R (G + simMatrixDiff A_l C_l δ) w k =
      sinrDenominator p β κ σ h_LoS R G w k +
        2 * (gradSinrDenominator p κ h_LoS R G A_l C_l w k ⬝ᵥ star δ).re + ((∑ i : Fin K,
            p i * ((beamOuterMatrix (simMatrixDiff A_l C_l δ) (w i) * R).trace).re) +
          (∑ i ∈ Finset.univ.erase k, p i * κ k *
            Complex.normSq (effectiveChannel (h_LoS k) (simMatrixDiff A_l C_l δ) (w i)))) := by
  let dG := simMatrixDiff A_l C_l δ
  simp only [sinrDenominator_def, quadraticForm_beamOuterMatrix_re]
  have hterm1 (i : Fin K) : p i * ((beamOuterMatrix (G + dG) (w i) * R).trace).re =
      p i * ((beamOuterMatrix G (w i) * R).trace).re +
        2 * (p i * (gradTraceTerm R G A_l C_l (w i) ⬝ᵥ star δ).re) +
        p i * ((beamOuterMatrix dG (w i) * R).trace).re := by
    rw [eq_add_of_sub_eq
      (trace_beamOuterMatrix_perturbation R G A_l C_l (w i) δ hR_symm hR_herm)]; ring
  have hterm2 (i : Fin K) :
      p i * κ k * Complex.normSq (effectiveChannel (h_LoS k) (G + dG) (w i)) =
        p i * κ k * Complex.normSq (effectiveChannel (h_LoS k) G (w i)) +
          2 * (p i * κ k * (Matrix.diag (matConj C_l * Matrix.vecMulVec (star (w i)) (w i) *
            Gᵀ * Matrix.vecMulVec (star (h_LoS k)) (h_LoS k) * matConj A_l) ⬝ᵥ star δ).re) +
          p i * κ k * Complex.normSq (effectiveChannel (h_LoS k) dG (w i)) := by
    have htr := effectiveChannel_mul_star_diff_eq_trace A_l G C_l (h_LoS k) (w i) δ
    rw [trace_mul_diagonal_star, transpose_los_gradient_matrix] at htr
    rw [effectiveChannel_add_matrix, normSq_add_eq, congrArg Complex.re htr]; ring
  have hgrad : (gradSinrDenominator p κ h_LoS R G A_l C_l w k ⬝ᵥ star δ).re =
      (∑ i : Fin K, p i * (gradTraceTerm R G A_l C_l (w i) ⬝ᵥ star δ).re) +
        (∑ i ∈ Finset.univ.erase k, p i * κ k *
          (Matrix.diag (matConj C_l * Matrix.vecMulVec (star (w i)) (w i) * Gᵀ *
            Matrix.vecMulVec (star (h_LoS k)) (h_LoS k) * matConj A_l) ⬝ᵥ star δ).re) := by
    rw [← differential_sinrDenominator_conj_term p κ h_LoS R G A_l C_l w k δ hR_symm]
    simp_rw [differential_traceTerm_conj_term R G A_l C_l _ δ hR_symm,
      trace_mul_diagonal_star, transpose_los_gradient_matrix]
    simp only [Complex.add_re, Complex.re_sum, Complex.re_ofReal_mul]
  dsimp only [dG] at hterm1 hterm2
  simp_rw [hterm1, hterm2, Finset.sum_add_distrib, ← Finset.mul_sum, hgrad]; ring

theorem exactGradObjective_dotProduct_star {K N : ℕ} (p β κ σ : Fin K → ℝ)
    (h_LoS : Fin K → Fin N → ℂ) (R G A_l C_l : Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → Fin N → ℂ) (δ : Fin N → ℂ) :
    exactGradObjective p β κ σ h_LoS R G A_l C_l w ⬝ᵥ star δ =
      ((Real.logb 2 (Real.exp 1) : ℝ) : ℂ) * ∑ k : Fin K,
        (((sinrDenominator p β κ σ h_LoS R G w k : ℂ) *
            (gradSinrNumerator p κ h_LoS G A_l C_l w k ⬝ᵥ star δ) -
          (sinrNumerator p κ h_LoS G w k : ℂ) *
            (gradSinrDenominator p κ h_LoS R G A_l C_l w k ⬝ᵥ star δ)) /
          (((1 + closedFormSINR p β κ σ h_LoS R G w k) *
            sinrDenominator p β κ σ h_LoS R G w k ^ 2 : ℝ) : ℂ)) := by
  simp only [exactGradObjective_def, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### 4. Full Fréchet Derivatives on `Fin N → ℂ` and `TauCeti.conjWirtingerDeriv` Bridges -/

/-- Continuous $\mathbb{R}$-linear functional representing the real differential of a
conjugate-Wirtinger gradient $\mathbf{g} \in \mathbb{C}^N$:
$\boldsymbol{\delta} \mapsto 2 \, \mathrm{Re}(\mathbf{g}^{\mathsf{T}} \boldsymbol{\delta}^*)$. -/
noncomputable def wirtingerRealLinearMap {N : ℕ} (g : Fin N → ℂ) : (Fin N → ℂ) →L[ℝ] ℝ where
  toFun δ := 2 * (g ⬝ᵥ star δ).re
  map_add' δ₁ δ₂ := by simp only [star_add, dotProduct_add, Complex.add_re, mul_add]
  map_smul' t δ := by
    rw [show star (t • δ) = (t : ℂ) • star δ from by ext n; simp [Complex.real_smul]]
    simp only [dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, RingHom.id_apply]; ring
  cont := by simp only [dotProduct]; fun_prop

@[simp] theorem wirtingerRealLinearMap_apply {N : ℕ} (g δ : Fin N → ℂ) :
    wirtingerRealLinearMap g δ = 2 * (g ⬝ᵥ star δ).re := (rfl)

private lemma isLittleO_of_norm_le_const_mul_norm_sq {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {r : E → F} {C : ℝ} (hC : 0 ≤ C) (hr : ∀ δ : E, ‖r δ‖ ≤ C * ‖δ‖ ^ 2) :
    r =o[𝓝 0] fun δ : E ↦ δ := by
  rw [Asymptotics.isLittleO_iff]; intro c hc; rw [Metric.eventually_nhds_iff]
  refine ⟨c / (C + 1), div_pos hc (by linarith), fun δ hδ ↦ ?_⟩
  rw [dist_zero_right] at hδ
  calc ‖r δ‖ ≤ C * ‖δ‖ * ‖δ‖ := (hr δ).trans_eq (by ring)
    _ ≤ (C + 1) * (c / (C + 1)) * ‖δ‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul (by linarith) hδ.le (norm_nonneg _) (by linarith)) (norm_nonneg _)
    _ = c * ‖δ‖ := by field_simp

private lemma norm_effectiveChannel_simMatrixDiff_le {N : ℕ}
    (A_l C_l : Matrix (Fin N) (Fin N) ℂ) (h w δ : Fin N → ℂ) :
    ‖effectiveChannel h (simMatrixDiff A_l C_l δ) w‖ ≤
      (∑ n : Fin N, ‖(A_lᵀ *ᵥ star h) n * (C_l *ᵥ w) n‖) * ‖δ‖ := by
  rw [effectiveChannel_simMatrixDiff]; refine (norm_sum_le _ _).trans ?_; rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun n _ ↦ ?_; rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm δ n) (norm_nonneg _)

private lemma abs_trace_beamOuterMatrix_simMatrixDiff_le {N : ℕ}
    (R A_l C_l : Matrix (Fin N) (Fin N) ℂ) (w_i δ : Fin N → ℂ) :
    |((beamOuterMatrix (simMatrixDiff A_l C_l δ) w_i * R).trace).re| ≤
      (∑ a : Fin N, ∑ b : Fin N, ‖R b a‖) *
        (∑ a : Fin N, ∑ n : Fin N, ‖A_l a n * (C_l *ᵥ w_i) n‖) ^ 2 * ‖δ‖ ^ 2 := by
  let M_vec : ℝ := ∑ a : Fin N, ∑ n : Fin N, ‖A_l a n * (C_l *ᵥ w_i) n‖
  let dG := simMatrixDiff A_l C_l δ
  have hdG_mul (a : Fin N) : ‖(dG *ᵥ w_i) a‖ ≤ M_vec * ‖δ‖ := by
    have hmul : (dG *ᵥ w_i) a = ∑ n : Fin N, A_l a n * (C_l *ᵥ w_i) n * δ n := by
      change ((A_l * layerPhaseMatrix δ * C_l) *ᵥ w_i) a = _
      rw [layerPhaseMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        show Matrix.diagonal δ *ᵥ (C_l *ᵥ w_i) = fun n ↦ δ n * (C_l *ᵥ w_i) n from
          funext (Matrix.mulVec_diagonal _ _)]
      simp only [mulVec, dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hle : ‖(dG *ᵥ w_i) a‖ ≤ (∑ n : Fin N, ‖A_l a n * (C_l *ᵥ w_i) n‖) * ‖δ‖ := by
      rw [hmul, Finset.sum_mul]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm δ n) (norm_nonneg _)
    exact hle.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum
      (f := fun x : Fin N ↦ ∑ n : Fin N, ‖A_l x n * (C_l *ᵥ w_i) n‖)
      (fun x _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ a)) (norm_nonneg _))
  refine (Complex.abs_re_le_norm _).trans ?_; let u := dG *ᵥ w_i
  have htr : (beamOuterMatrix dG w_i * R).trace =
      ∑ a : Fin N, ∑ b : Fin N, star (u a) * (R a b * u b) := by
    rw [trace_beamOuterMatrix_mul_eq_dotProduct_mulVec]; change star u ⬝ᵥ (R *ᵥ u) = _
    simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
  rw [htr]; refine (norm_sum_le _ _).trans ?_
  have hsum : (∑ a : Fin N, ‖∑ b : Fin N, star (u a) * (R a b * u b)‖) ≤
      ∑ a : Fin N, ∑ b : Fin N, ‖R a b‖ * (M_vec * ‖δ‖) ^ 2 := by
    refine Finset.sum_le_sum fun a _ ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
    rw [norm_mul, norm_mul, norm_star, mul_left_comm]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (hdG_mul a) (hdG_mul b) (norm_nonneg _)
      (by positivity)) (norm_nonneg _)).trans_eq (by ring)
  refine hsum.trans_eq ?_; rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul]; ring

private lemma hasFDerivAt_sinrNumerator_add {K N : ℕ} (p κ : Fin K → ℝ)
    (h_LoS : Fin K → Fin N → ℂ) (G A_l C_l : Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → Fin N → ℂ) (k : Fin K) :
    HasFDerivAt
      (fun δ : Fin N → ℂ ↦ sinrNumerator p κ h_LoS (G + simMatrixDiff A_l C_l δ) w k)
      (wirtingerRealLinearMap (gradSinrNumerator p κ h_LoS G A_l C_l w k)) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  let M : ℝ := ∑ n : Fin N, ‖(A_lᵀ *ᵥ star (h_LoS k)) n * (C_l *ᵥ w k) n‖
  rw [show (fun δ : Fin N → ℂ ↦ sinrNumerator p κ h_LoS (G + simMatrixDiff A_l C_l (0 + δ)) w k -
        sinrNumerator p κ h_LoS (G + simMatrixDiff A_l C_l 0) w k -
        wirtingerRealLinearMap (gradSinrNumerator p κ h_LoS G A_l C_l w k) δ) =
      fun δ : Fin N → ℂ ↦ sinrNumerator p κ h_LoS (simMatrixDiff A_l C_l δ) w k from by
    funext δ; simp only [zero_add, simMatrixDiff_zero, add_zero, wirtingerRealLinearMap_apply]
    rw [sinrNumerator_perturbation]; ring]
  refine isLittleO_of_norm_le_const_mul_norm_sq (C := |p k * κ k| * M ^ 2) (by positivity)
    fun δ ↦ ?_
  rw [sinrNumerator_def, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq, ← abs_mul (p k) (κ k)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (norm_effectiveChannel_simMatrixDiff_le A_l C_l (h_LoS k) (w k) δ) 2)
    (abs_nonneg _)).trans_eq (by ring)

private lemma hasFDerivAt_sub_const_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {dg : E →L[ℝ] F} (x₀ : E)
    (hg : HasFDerivAt g dg 0) : HasFDerivAt (fun x ↦ g (x - x₀)) dg x₀ := by
  have h0 : HasFDerivAt g dg ((fun x : E ↦ x - x₀) x₀) := by dsimp only; rwa [sub_self]
  have h := HasFDerivAt.comp (f := fun x : E ↦ x - x₀) x₀ h0 ((hasFDerivAt_id x₀).sub_const x₀)
  rwa [ContinuousLinearMap.comp_id] at h

private lemma simMatrix_update_sub {L N : ℕ} (ϕ : Fin L → Fin N → ℂ)
    (W : Fin L → Matrix (Fin N) (Fin N) ℂ) (l : Fin L) (ψ : Fin N → ℂ) :
    simMatrix (Function.update ϕ l ψ) W =
      simMatrix ϕ W + simMatrixDiff (simUpperMatrix ϕ W l) (simLowerMatrix ϕ W l) (ψ - ϕ l) := by
  conv_lhs => rw [show ψ = ϕ l + (ψ - ϕ l) by abel]
  rw [simMatrix_update_add, Function.update_eq_self]

/-- Full Fréchet derivative of $D_k(\boldsymbol{\phi}_l)$ on $\mathbb{C}^N$ (`Fin N → ℂ`). -/
theorem hasFDerivAt_sinrNumerator {K L N : ℕ} (p κ : Fin K → ℝ)
    (h_LoS : Fin K → Fin N → ℂ) (W : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → Fin N → ℂ) (ϕ : Fin L → Fin N → ℂ) (l : Fin L) (k : Fin K) :
    HasFDerivAt
      (fun ψ : Fin N → ℂ ↦ sinrNumerator p κ h_LoS (simMatrix (Function.update ϕ l ψ) W) w k)
      (wirtingerRealLinearMap (gradSinrNumerator p κ h_LoS (simMatrix ϕ W)
        (simUpperMatrix ϕ W l) (simLowerMatrix ϕ W l) w k)) (ϕ l) :=
  (hasFDerivAt_sub_const_comp (ϕ l) (hasFDerivAt_sinrNumerator_add p κ h_LoS (simMatrix ϕ W)
    (simUpperMatrix ϕ W l) (simLowerMatrix ϕ W l) w k)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ψ ↦ by dsimp only; rw [simMatrix_update_sub])

private lemma hasFDerivAt_sinrDenominator_add {K N : ℕ} (p β κ σ : Fin K → ℝ)
    (h_LoS : Fin K → Fin N → ℂ) (R G A_l C_l : Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → Fin N → ℂ) (k : Fin K) (hR_symm : Rᵀ = R) (hR_herm : Rᴴ = R) :
    HasFDerivAt
      (fun δ : Fin N → ℂ ↦ sinrDenominator p β κ σ h_LoS R (G + simMatrixDiff A_l C_l δ) w k)
      (wirtingerRealLinearMap (gradSinrDenominator p κ h_LoS R G A_l C_l w k)) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  let cR : ℝ := ∑ a : Fin N, ∑ b : Fin N, ‖R b a‖
  let cW (i : Fin N → ℂ) : ℝ := ∑ a : Fin N, ∑ n : Fin N, ‖A_l a n * (C_l *ᵥ i) n‖
  let cH (i : Fin N → ℂ) : ℝ := ∑ n : Fin N, ‖(A_lᵀ *ᵥ star (h_LoS k)) n * (C_l *ᵥ i) n‖
  let Ctot : ℝ := (∑ i : Fin K, |p i| * (cR * cW (w i) ^ 2)) +
    (∑ i ∈ Finset.univ.erase k, |p i * κ k| * cH (w i) ^ 2)
  rw [show (fun δ : Fin N → ℂ ↦
        sinrDenominator p β κ σ h_LoS R (G + simMatrixDiff A_l C_l (0 + δ)) w k -
          sinrDenominator p β κ σ h_LoS R (G + simMatrixDiff A_l C_l 0) w k -
          wirtingerRealLinearMap (gradSinrDenominator p κ h_LoS R G A_l C_l w k) δ) =
      fun δ : Fin N → ℂ ↦ (∑ i : Fin K, p i * ((beamOuterMatrix (simMatrixDiff A_l C_l δ)
        (w i) * R).trace).re) + (∑ i ∈ Finset.univ.erase k, p i * κ k *
          Complex.normSq (effectiveChannel (h_LoS k) (simMatrixDiff A_l C_l δ) (w i))) from by
    funext δ; simp only [zero_add, simMatrixDiff_zero, add_zero, wirtingerRealLinearMap_apply]
    rw [sinrDenominator_perturbation p β κ σ h_LoS R G A_l C_l w k δ hR_symm hR_herm]; ring]
  refine isLittleO_of_norm_le_const_mul_norm_sq (C := Ctot) (by positivity) fun δ ↦ ?_
  rw [Real.norm_eq_abs]; refine (abs_add_le _ _).trans ?_
  have h1 : |∑ i : Fin K, p i * ((beamOuterMatrix (simMatrixDiff A_l C_l δ) (w i) * R).trace).re|
      ≤ (∑ i : Fin K, |p i| * (cR * cW (w i) ^ 2)) * ‖δ‖ ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_; rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_trace_beamOuterMatrix_simMatrixDiff_le R A_l C_l
      (w i) δ) (abs_nonneg _)).trans_eq (by ring)
  have h2 : |∑ i ∈ Finset.univ.erase k, p i * κ k *
        Complex.normSq (effectiveChannel (h_LoS k) (simMatrixDiff A_l C_l δ) (w i))| ≤
      (∑ i ∈ Finset.univ.erase k, |p i * κ k| * cH (w i) ^ 2) * ‖δ‖ ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [abs_mul, abs_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (norm_effectiveChannel_simMatrixDiff_le A_l C_l (h_LoS k) (w i) δ) 2)
      (abs_nonneg _)).trans_eq (by ring)
  exact (add_le_add h1 h2).trans_eq (by dsimp [Ctot]; ring)

/-- Full Fréchet derivative of $I_k(\boldsymbol{\phi}_l)$ on $\mathbb{C}^N$ (`Fin N → ℂ`). -/
theorem hasFDerivAt_sinrDenominator {K L N : ℕ} (p β κ σ : Fin K → ℝ)
    (h_LoS : Fin K → Fin N → ℂ) (R : Matrix (Fin N) (Fin N) ℂ)
    (W : Fin L → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ)
    (ϕ : Fin L → Fin N → ℂ) (l : Fin L) (k : Fin K) (hR_symm : Rᵀ = R) (hR_herm : Rᴴ = R) :
    HasFDerivAt
      (fun ψ : Fin N → ℂ ↦
        sinrDenominator p β κ σ h_LoS R (simMatrix (Function.update ϕ l ψ) W) w k)
      (wirtingerRealLinearMap (gradSinrDenominator p κ h_LoS R (simMatrix ϕ W)
        (simUpperMatrix ϕ W l) (simLowerMatrix ϕ W l) w k)) (ϕ l) :=
  (hasFDerivAt_sub_const_comp (ϕ l) (hasFDerivAt_sinrDenominator_add p β κ σ h_LoS R
    (simMatrix ϕ W) (simUpperMatrix ϕ W l) (simLowerMatrix ϕ W l) w k hR_symm
    hR_herm)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ψ ↦ by dsimp only; rw [simMatrix_update_sub])

/-- Full Fréchet derivative of the single-layer objective $f(\boldsymbol{\phi}_l)$ on
$\mathbb{C}^N$ (`Fin N → ℂ`). -/
theorem hasFDerivAt_layerObjective {K L N : ℕ} (β κ σ : Fin K → ℝ)
    (h_LoS : Fin K → Fin N → ℂ) (R : Matrix (Fin N) (Fin N) ℂ)
    (W : Fin L → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ)
    (ϕ : Fin L → Fin N → ℂ) (p : Fin K → ℝ) (l : Fin L) (hR_symm : Rᵀ = R) (hR_herm : Rᴴ = R)
    (hI_pos : ∀ k : Fin K, 0 < sinrDenominator p β κ σ h_LoS R (simMatrix ϕ W) w k)
    (hγ_pos : ∀ k : Fin K, 0 < 1 + closedFormSINR p β κ σ h_LoS R (simMatrix ϕ W) w k) :
    HasFDerivAt (layerObjective β κ σ h_LoS R W w ϕ p l)
      (wirtingerRealLinearMap (exactGradObjective p β κ σ h_LoS R (simMatrix ϕ W)
        (simUpperMatrix ϕ W l) (simLowerMatrix ϕ W l) w)) (ϕ l) := by
  have hterm (k : Fin K) := by
    have hD := hasFDerivAt_sinrNumerator p κ h_LoS W w ϕ l k
    have hI := hasFDerivAt_sinrDenominator p β κ σ h_LoS R W w ϕ l k hR_symm hR_herm
    have hI0 : sinrDenominator p β κ σ h_LoS R (simMatrix (Function.update ϕ l (ϕ l)) W) w k
        ≠ 0 := by rw [Function.update_eq_self]; exact (hI_pos k).ne'
    have h10 : 1 + sinrNumerator p κ h_LoS (simMatrix (Function.update ϕ l (ϕ l)) W) w k /
        sinrDenominator p β κ σ h_LoS R (simMatrix (Function.update ϕ l (ϕ l)) W) w k ≠ 0 := by
      rw [Function.update_eq_self, ← closedFormSINR_def]; exact (hγ_pos k).ne'
    have hdiv := (hD.fun_mul ((hasFDerivAt_inv hI0).comp (ϕ l) hI)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ψ ↦ div_eq_mul_inv _ _)
    exact ((hdiv.const_add 1).log h10).mul_const (Real.log 2)⁻¹
  refine ((HasFDerivAt.fun_sum (fun k (_ : k ∈ Finset.univ) ↦ hterm k)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ψ ↦ by
      simp only [layerObjective_def, jointObjective_def, Real.logb, div_eq_mul_inv])).congr_fderiv
    ?_
  ext δ
  simp only [sum_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, Function.comp_apply, Function.update_eq_self,
    wirtingerRealLinearMap_apply, smul_eq_mul, exactGradObjective_dotProduct_star,
    Complex.re_ofReal_mul, Complex.re_sum, Complex.div_ofReal_re, Complex.sub_re]
  rw [show Real.logb 2 (Real.exp 1) = (Real.log 2)⁻¹ from by
    rw [Real.logb, Real.log_exp, one_div], Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hγk := (hγ_pos k).ne'; rw [closedFormSINR_def] at hγk ⊢
  field_simp [(hI_pos k).ne', hγk]; ring

/-- General `TauCeti.conjWirtingerDeriv` bridge for any real-valued function on `Fin N → ℂ`
whose Fréchet derivative is `wirtingerRealLinearMap g`. -/
theorem conjWirtingerDeriv_ofReal_of_hasFDerivAt {N : ℕ} {f : (Fin N → ℂ) → ℝ}
    {g x : Fin N → ℂ} (hf : HasFDerivAt f (wirtingerRealLinearMap g) x) (v : Fin N → ℂ) :
    TauCeti.conjWirtingerDeriv (fun ψ ↦ (f ψ : ℂ)) x v = g ⬝ᵥ star v := by
  have hF : HasFDerivAt (fun ψ ↦ (f ψ : ℂ)) (Complex.ofRealCLM.comp (wirtingerRealLinearMap g))
      x := Complex.ofRealCLM.hasFDerivAt.comp x hf
  rw [TauCeti.conjWirtingerDeriv_apply, hF.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    wirtingerRealLinearMap_apply]
  rw [show g ⬝ᵥ star (Complex.I • v) = (-Complex.I) * (g ⬝ᵥ star v) from by
    simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, RCLike.star_def,
      map_mul, Complex.conj_I, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  rw [show ((-Complex.I) * (g ⬝ᵥ star v)).re = (g ⬝ᵥ star v).im from by simp [Complex.mul_re]]
  apply Complex.ext <;> simp

/-- Coordinate `TauCeti.conjWirtingerDeriv` bridge evaluating at `Pi.single n 1`. -/
theorem conjWirtingerDeriv_ofReal_single_of_hasFDerivAt {N : ℕ} {f : (Fin N → ℂ) → ℝ}
    {g x : Fin N → ℂ} (hf : HasFDerivAt f (wirtingerRealLinearMap g) x) (n : Fin N) :
    TauCeti.conjWirtingerDeriv (fun ψ ↦ (f ψ : ℂ)) x (Pi.single n 1) = g n := by
  rw [conjWirtingerDeriv_ofReal_of_hasFDerivAt hf]
  simp [dotProduct, Pi.single_apply, apply_ite]

/-- Exact `TauCeti.conjWirtingerDeriv` identity for the SINR numerator $D_k$ (Eq. (19)). -/
theorem conjWirtingerDeriv_sinrNumerator {K L N : ℕ} (p κ : Fin K → ℝ)
    (h_LoS : Fin K → Fin N → ℂ) (W : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → Fin N → ℂ) (ϕ : Fin L → Fin N → ℂ) (l : Fin L) (k : Fin K) (n : Fin N) :
    TauCeti.conjWirtingerDeriv (fun ψ : Fin N → ℂ ↦
        (sinrNumerator p κ h_LoS (simMatrix (Function.update ϕ l ψ) W) w k : ℂ))
      (ϕ l) (Pi.single n 1) = gradSinrNumerator p κ h_LoS (simMatrix ϕ W)
        (simUpperMatrix ϕ W l) (simLowerMatrix ϕ W l) w k n :=
  conjWirtingerDeriv_ofReal_single_of_hasFDerivAt
    (hasFDerivAt_sinrNumerator p κ h_LoS W w ϕ l k) n

/-- Exact `TauCeti.conjWirtingerDeriv` identity for the SINR denominator $I_k$ (Eq. (20)). -/
theorem conjWirtingerDeriv_sinrDenominator {K L N : ℕ} (p β κ σ : Fin K → ℝ)
    (h_LoS : Fin K → Fin N → ℂ) (R : Matrix (Fin N) (Fin N) ℂ)
    (W : Fin L → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ)
    (ϕ : Fin L → Fin N → ℂ) (l : Fin L) (k : Fin K) (n : Fin N)
    (hR_symm : Rᵀ = R) (hR_herm : Rᴴ = R) :
    TauCeti.conjWirtingerDeriv (fun ψ : Fin N → ℂ ↦
        (sinrDenominator p β κ σ h_LoS R (simMatrix (Function.update ϕ l ψ) W) w k : ℂ))
      (ϕ l) (Pi.single n 1) = gradSinrDenominator p κ h_LoS R (simMatrix ϕ W)
        (simUpperMatrix ϕ W l) (simLowerMatrix ϕ W l) w k n :=
  conjWirtingerDeriv_ofReal_single_of_hasFDerivAt
    (hasFDerivAt_sinrDenominator p β κ σ h_LoS R W w ϕ l k hR_symm hR_herm) n

/-- Exact `TauCeti.conjWirtingerDeriv` identity for the single-layer objective
$f(\boldsymbol{\phi}_l)$ (repaired Proposition 2 Eq. (18)). -/
theorem conjWirtingerDeriv_layerObjective {K L N : ℕ} (p β κ σ : Fin K → ℝ)
    (h_LoS : Fin K → Fin N → ℂ) (R : Matrix (Fin N) (Fin N) ℂ)
    (W : Fin L → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ)
    (ϕ : Fin L → Fin N → ℂ) (l : Fin L) (n : Fin N) (hR_symm : Rᵀ = R) (hR_herm : Rᴴ = R)
    (hI_pos : ∀ k : Fin K, 0 < sinrDenominator p β κ σ h_LoS R (simMatrix ϕ W) w k)
    (hγ_pos : ∀ k : Fin K, 0 < 1 + closedFormSINR p β κ σ h_LoS R (simMatrix ϕ W) w k) :
    TauCeti.conjWirtingerDeriv
        (fun ψ : Fin N → ℂ ↦ (layerObjective β κ σ h_LoS R W w ϕ p l ψ : ℂ))
        (ϕ l) (Pi.single n 1) =
      exactGradObjective p β κ σ h_LoS R (simMatrix ϕ W)
        (simUpperMatrix ϕ W l) (simLowerMatrix ϕ W l) w n :=
  conjWirtingerDeriv_ofReal_single_of_hasFDerivAt
    (hasFDerivAt_layerObjective β κ σ h_LoS R W w ϕ p l hR_symm hR_herm hI_pos hγ_pos) n

private lemma hasDerivAt_line_comp {N : ℕ} {f : (Fin N → ℂ) → ℝ} {g x δ : Fin N → ℂ}
    (hf : HasFDerivAt f (wirtingerRealLinearMap g) x) :
    HasDerivAt (fun t : ℝ ↦ f (fun n : Fin N ↦ x n + (t : ℂ) * δ n))
      (2 * (g ⬝ᵥ star δ).re) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ fun n : Fin N ↦ x n + (t : ℂ) * δ n) δ 0 :=
    ((((hasDerivAt_id (0 : ℝ)).smul_const δ).const_add x).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by ext n; simp [Complex.real_smul])).congr_deriv
      (one_smul ℝ δ)
  have hcomp := (show HasFDerivAt f (wirtingerRealLinearMap g)
      (fun n : Fin N ↦ x n + ((0 : ℝ) : ℂ) * δ n) from by
    rw [show (fun n : Fin N ↦ x n + ((0 : ℝ) : ℂ) * δ n) = x by ext n; simp]; exact hf
    ).comp_hasDerivAt 0 hline
  rw [Function.comp_def, wirtingerRealLinearMap_apply] at hcomp; exact hcomp

/-- Real directional derivative of $D_k$ along $\boldsymbol{\delta}$ at $t = 0$. -/
theorem directionalDeriv_sinrNumerator {K N : ℕ} (p κ : Fin K → ℝ)
    (h_LoS : Fin K → Fin N → ℂ) (G A_l C_l : Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → Fin N → ℂ) (k : Fin K) (δ : Fin N → ℂ) : HasDerivAt
      (fun t : ℝ ↦ sinrNumerator p κ h_LoS
        (G + simMatrixDiff A_l C_l (fun n ↦ (t : ℂ) * δ n)) w k)
      (2 * (gradSinrNumerator p κ h_LoS G A_l C_l w k ⬝ᵥ star δ).re) 0 :=
  (hasDerivAt_line_comp (hasFDerivAt_sinrNumerator_add p κ h_LoS G A_l C_l w k)
    ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by simp)

/-- Real directional derivative of $I_k$ along $\boldsymbol{\delta}$ at $t = 0$. -/
theorem directionalDeriv_sinrDenominator {K N : ℕ} (p β κ σ : Fin K → ℝ)
    (h_LoS : Fin K → Fin N → ℂ) (R G A_l C_l : Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → Fin N → ℂ) (k : Fin K) (δ : Fin N → ℂ) (hR_symm : Rᵀ = R) (hR_herm : Rᴴ = R) :
    HasDerivAt (fun t : ℝ ↦ sinrDenominator p β κ σ h_LoS R
        (G + simMatrixDiff A_l C_l (fun n ↦ (t : ℂ) * δ n)) w k)
      (2 * (gradSinrDenominator p κ h_LoS R G A_l C_l w k ⬝ᵥ star δ).re) 0 :=
  (hasDerivAt_line_comp (hasFDerivAt_sinrDenominator_add p β κ σ h_LoS R G A_l C_l w k
    hR_symm hR_herm)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by simp)

/-- **Proposition 2 — Exact Wirtinger Gradient Theorem**
(`LargeSIMRateDouble.tex:269-286,408-433`). -/
theorem proposition_gradient_exact {K L N : ℕ} (p β κ σ : Fin K → ℝ)
    (h_LoS : Fin K → Fin N → ℂ) (R : Matrix (Fin N) (Fin N) ℂ)
    (W : Fin L → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ)
    (ϕ : Fin L → Fin N → ℂ) (l : Fin L) (δ : Fin N → ℂ) (hR_symm : Rᵀ = R) (hR_herm : Rᴴ = R)
    (hI_pos : ∀ k : Fin K, 0 < sinrDenominator p β κ σ h_LoS R (simMatrix ϕ W) w k)
    (hγ_pos : ∀ k : Fin K, 0 < 1 + closedFormSINR p β κ σ h_LoS R (simMatrix ϕ W) w k) :
    HasDerivAt
      (fun t : ℝ ↦ layerObjective β κ σ h_LoS R W w ϕ p l (fun n ↦ ϕ l n + (t : ℂ) * δ n))
      (2 * (exactGradObjective p β κ σ h_LoS R (simMatrix ϕ W)
        (simUpperMatrix ϕ W l) (simLowerMatrix ϕ W l) w ⬝ᵥ star δ).re) 0 :=
  hasDerivAt_line_comp
    (hasFDerivAt_layerObjective β κ σ h_LoS R W w ϕ p l hR_symm hR_herm hI_pos hγ_pos)

/-! ### 5. Global $C^2$ Smoothness of `layerObjective` -/

/-- Strict positivity of $I_k$ for arbitrary $\mathbf{G}$ when $\mathbf{R} \succeq \mathbf{0}$,
$p_i \ge 0$, $\beta_k > 0$, $\kappa_k \ge 0$, and $\sigma_k \ne 0$. -/
theorem sinrDenominator_pos_of_posSemidef {K N : ℕ} {p β κ σ : Fin K → ℝ}
    (h_LoS : Fin K → Fin N → ℂ) {R : Matrix (Fin N) (Fin N) ℂ}
    (G : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ) (k : Fin K)
    (hp : ∀ i : Fin K, 0 ≤ p i) (hβ : 0 < β k) (hκ : 0 ≤ κ k)
    (hσ : σ k ≠ 0) (hR : R.PosSemidef) :
    0 < sinrDenominator p β κ σ h_LoS R G w k := by
  rw [sinrDenominator_def]
  refine add_pos_of_nonneg_of_pos (add_nonneg (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hp i) (trace_beamOuterMatrix_mul_posSemidef_nonneg G (w i) hR))
    (Finset.sum_nonneg fun i _ ↦ by
      rw [quadraticForm_beamOuterMatrix_re]
      exact mul_nonneg (mul_nonneg (hp i) hκ) (Complex.normSq_nonneg _)))
    (div_pos (mul_pos (sq_pos_of_ne_zero hσ) (by linarith : 0 < 1 + κ k)) hβ)

private lemma contDiff_simMatrix_update_entry {L N : ℕ} (ϕ : Fin L → Fin N → ℂ)
    (W : Fin L → Matrix (Fin N) (Fin N) ℂ) (l : Fin L) (a b : Fin N) :
    ContDiff ℝ 2 (fun ψ : Fin N → ℂ ↦ simMatrix (Function.update ϕ l ψ) W a b) := by
  let A_l := simUpperMatrix ϕ W l; let C_l := simLowerMatrix ϕ W l
  rw [show (fun ψ : Fin N → ℂ ↦ simMatrix (Function.update ϕ l ψ) W a b) =
      fun ψ : Fin N → ℂ ↦ ∑ n : Fin N, (A_l a n * C_l n b) * ψ n from by
    funext ψ; rw [simMatrix_update_layer]; change simMatrixDiff A_l C_l ψ a b = _
    rw [simMatrixDiff_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact ContDiff.sum fun n _ ↦ contDiff_const.mul
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℂ) n).contDiff

private lemma contDiff_effectiveChannel_update {L N : ℕ} (h_k : Fin N → ℂ)
    (ϕ : Fin L → Fin N → ℂ) (W : Fin L → Matrix (Fin N) (Fin N) ℂ) (l : Fin L)
    (w_i : Fin N → ℂ) : ContDiff ℝ 2
      (fun ψ : Fin N → ℂ ↦ effectiveChannel h_k (simMatrix (Function.update ϕ l ψ) W) w_i) := by
  simp only [effectiveChannel_def, dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
  exact ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦
    contDiff_const.mul ((contDiff_simMatrix_update_entry ϕ W l a b).mul contDiff_const)

private lemma contDiff_normSq_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 2 (fun x ↦ Complex.normSq (f x)) := by
  rw [show (fun x ↦ Complex.normSq (f x)) =
      fun x ↦ Complex.reCLM (f x) ^ 2 + Complex.imCLM (f x) ^ 2 from by
    funext x; rw [Complex.normSq_apply, sq, sq]; rfl]
  exact ((Complex.reCLM.contDiff.comp hf).pow 2).add ((Complex.imCLM.contDiff.comp hf).pow 2)

private lemma contDiff_trace_beamOuterMatrix_update {L N : ℕ} (R : Matrix (Fin N) (Fin N) ℂ)
    (ϕ : Fin L → Fin N → ℂ) (W : Fin L → Matrix (Fin N) (Fin N) ℂ) (l : Fin L)
    (w_i : Fin N → ℂ) : ContDiff ℝ 2 (fun ψ : Fin N → ℂ ↦
      ((beamOuterMatrix (simMatrix (Function.update ϕ l ψ) W) w_i * R).trace).re) := by
  let v (ψ : Fin N → ℂ) (a : Fin N) : ℂ :=
    ∑ c : Fin N, simMatrix (Function.update ϕ l ψ) W a c * w_i c
  have hv (a : Fin N) : ContDiff ℝ 2 (fun ψ ↦ v ψ a) :=
    ContDiff.sum fun c _ ↦ (contDiff_simMatrix_update_entry ϕ W l a c).mul contDiff_const
  rw [show (fun ψ : Fin N → ℂ ↦
        ((beamOuterMatrix (simMatrix (Function.update ϕ l ψ) W) w_i * R).trace).re) =
      fun ψ : Fin N → ℂ ↦ Complex.reCLM (∑ a : Fin N, ∑ b : Fin N,
        v ψ a * Complex.conjCLE (v ψ b) * R b a) from by
    funext ψ; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, beamOuterMatrix_apply,
      mulVec, dotProduct, Complex.reCLM_apply, Complex.conjCLE_apply, RCLike.star_def]; congr 1]
  exact Complex.reCLM.contDiff.comp (ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦
    ((hv a).mul ((Complex.conjCLE.toContinuousLinearMap).contDiff.comp (hv b))).mul
      contDiff_const)

/-- Global $C^2$ smoothness of the single-layer objective $f(\boldsymbol{\phi}_l)$ on all of
$\mathbb{C}^N$ (`Fin N → ℂ`). -/
theorem contDiff_layerObjective {K L N : ℕ} (β κ σ : Fin K → ℝ)
    (h_LoS : Fin K → Fin N → ℂ) (R : Matrix (Fin N) (Fin N) ℂ)
    (W : Fin L → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ)
    (ϕ : Fin L → Fin N → ℂ) (p : Fin K → ℝ) (l : Fin L)
    (hp : ∀ i : Fin K, 0 ≤ p i) (hβ : ∀ k : Fin K, 0 < β k)
    (hκ : ∀ k : Fin K, 0 ≤ κ k) (hσ : ∀ k : Fin K, σ k ≠ 0) (hR : R.PosSemidef) :
    ContDiff ℝ 2 (layerObjective β κ σ h_LoS R W w ϕ p l) := by
  have hD (k : Fin K) : ContDiff ℝ 2 (fun ψ : Fin N → ℂ ↦
      sinrNumerator p κ h_LoS (simMatrix (Function.update ϕ l ψ) W) w k) := by
    simp_rw [sinrNumerator_def]
    exact contDiff_const.mul (contDiff_normSq_comp
      (contDiff_effectiveChannel_update (h_LoS k) ϕ W l (w k)))
  have hI (k : Fin K) : ContDiff ℝ 2 (fun ψ : Fin N → ℂ ↦
      sinrDenominator p β κ σ h_LoS R (simMatrix (Function.update ϕ l ψ) W) w k) := by
    simp_rw [sinrDenominator_def, quadraticForm_beamOuterMatrix_re]
    refine ((ContDiff.sum fun i _ ↦ contDiff_const.mul
        (contDiff_trace_beamOuterMatrix_update R ϕ W l (w i))).add
      (ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_normSq_comp
        (contDiff_effectiveChannel_update (h_LoS k) ϕ W l (w i))))).add contDiff_const
  have hI_pos (k : Fin K) (ψ : Fin N → ℂ) :
      0 < sinrDenominator p β κ σ h_LoS R (simMatrix (Function.update ϕ l ψ) W) w k :=
    sinrDenominator_pos_of_posSemidef h_LoS _ w k hp (hβ k) (hκ k) (hσ k) hR
  have harg_pos (k : Fin K) (ψ : Fin N → ℂ) :
      0 < 1 + sinrNumerator p κ h_LoS (simMatrix (Function.update ϕ l ψ) W) w k /
        sinrDenominator p β κ σ h_LoS R (simMatrix (Function.update ϕ l ψ) W) w k := by
    rw [sinrNumerator_def]
    exact add_pos_of_pos_of_nonneg one_pos (div_nonneg
      (mul_nonneg (mul_nonneg (hp k) (hκ k)) (Complex.normSq_nonneg _)) (hI_pos k ψ).le)
  change ContDiff ℝ 2 (fun ψ : Fin N → ℂ ↦ layerObjective β κ σ h_LoS R W w ϕ p l ψ)
  simp only [layerObjective_def, jointObjective_def, Real.logb]
  exact ContDiff.sum fun k _ ↦ (((contDiff_const.add ((hD k).div (hI k) fun ψ ↦
    (hI_pos k ψ).ne')).log fun ψ ↦ (harg_pos k ψ).ne')).div_const (Real.log 2)

/-! ### 6. Scaling Relation and Genuine-Carrier Eq. (18) Counterexample -/

/-- Exact scaling relation between `exactGradObjective` and `printedGradObjective`. -/
theorem exactGradObjective_eq_printedGradObjective_scaled {K N : ℕ}
    (p β κ σ : Fin K → ℝ) (h_LoS : Fin K → Fin N → ℂ)
    (R G A_l C_l : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ)
    (I₀ : ℝ) (hI : ∀ k : Fin K, sinrDenominator p β κ σ h_LoS R G w k = I₀) (n : Fin N) :
    exactGradObjective p β κ σ h_LoS R G A_l C_l w n =
      (((Real.logb 2 (Real.exp 1) ^ 2 / I₀ : ℝ) : ℂ)) *
        printedGradObjective p β κ σ h_LoS R G A_l C_l w n := by
  have hlog_ne : (Real.logb 2 (Real.exp 1) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Real.logb, Real.log_exp]
    exact one_div_ne_zero (Real.log_pos one_lt_two).ne'
  simp only [exactGradObjective_def, printedGradObjective_def, hI, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; push_cast
  rw [sq (I₀ : ℂ), ← mul_assoc ((1 + (closedFormSINR p β κ σ h_LoS R G w k : ℂ))), ← div_div]
  field_simp [hlog_ne]

/-- Concrete $K = N = L = 1$ counterexample on genuine SIM carriers (Eq. (18)):
$\mathbf{R} = \mathbf{R}_{\mathrm{SIM}}$, $\boldsymbol{\phi}$ unit-modulus via `phaseCoeff 0`,
$\mathbf{G} = \mathtt{simMatrix}\,\boldsymbol{\phi}\,\mathbf{W}$, $\mathbf{A}_0$, $\mathbf{C}_0$,
and feasible power allocation $\mathbf{p}$. -/
theorem counterexample_printedGrad11_ne_exact :
    let p : Fin 1 → ℝ := fun _ ↦ 1 / 4; let β : Fin 1 → ℝ := fun _ ↦ 3
    let κ : Fin 1 → ℝ := fun _ ↦ 2; let σ : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let h_LoS : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1; let w : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
    let R : Matrix (Fin 1) (Fin 1) ℂ := simCorrelationMatrixC 1 1 (1 / 4) (1 / 4) 1
    let ϕ : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ phaseCoeff 0
    let W : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
    let G := simMatrix ϕ W; let A_l := simUpperMatrix ϕ W 0; let C_l := simLowerMatrix ϕ W 0
    Rᵀ = R ∧ Rᴴ = R ∧ R.PosSemidef ∧ IsUnitModulusSIM ϕ ∧ IsFeasiblePowerEq p (1 / 4) ∧
      printedGradObjective p β κ σ h_LoS R G A_l C_l w 0 ≠
        exactGradObjective p β κ σ h_LoS R G A_l C_l w 0 := by
  intro p β κ σ h_LoS w R ϕ W G A_l C_l
  refine ⟨simCorrelationMatrixC_transpose 1 1 (1 / 4) (1 / 4) 1,
    simCorrelationMatrixC_conjTranspose 1 1 (1 / 4) (1 / 4) 1,
    posSemidef_simCorrelationMatrixC 1 1 (1 / 4) (1 / 4) 1,
    fun _ _ ↦ norm_phaseCoeff 0, ⟨by simp [p], fun _ ↦ by norm_num [p]⟩, fun h ↦ ?_⟩
  have hR_eq : R = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [R, simCorrelationMatrixC_apply]
  have hG_eq : G = 1 := by
    dsimp only [G]; rw [simMatrix_fin_one]; ext i j; fin_cases i; fin_cases j; simp [ϕ]
  have hre := congrArg Complex.re h
  rw [hR_eq, hG_eq, show A_l = 1 from rfl, show C_l = 1 from rfl] at hre
  have hD : sinrNumerator p κ h_LoS 1 w 0 = 1 / 2 := by
    simp [p, κ, h_LoS, w, sinrNumerator_def, effectiveChannel_def, dotProduct]; ring
  have hI : sinrDenominator p β κ σ h_LoS 1 1 w 0 = 1 / 2 := by
    simp [p, β, κ, σ, h_LoS, w, sinrDenominator_def, beamOuterMatrix_apply,
      Matrix.trace, dotProduct]; ring
  have hγ : closedFormSINR p β κ σ h_LoS 1 1 w 0 = 1 := by
    rw [closedFormSINR_def, hD, hI]; norm_num
  have hgD : gradSinrNumerator p κ h_LoS 1 1 1 w 0 0 = 1 / 2 := by
    simp [p, κ, h_LoS, w, gradSinrNumerator_def, matConj_def,
      Matrix.mul_apply, Matrix.vecMulVec_apply]; ring
  have hgI : gradSinrDenominator p κ h_LoS 1 1 1 1 w 0 0 = 1 / 4 := by
    simp [p, κ, h_LoS, w, gradSinrDenominator_def, gradTraceTerm_def, matConj_def,
      Matrix.vecMulVec_apply]
  simp only [printedGradObjective_def, exactGradObjective_def, Fin.sum_univ_one,
    hD, hI, hγ, hgD, hgI] at hre; norm_num at hre
  have hlogb_gt_one : 1 < Real.logb 2 (Real.exp 1) := by
    rw [Real.logb, Real.log_exp, one_lt_div (Real.log_pos one_lt_two), ← Real.log_exp 1]
    exact Real.log_lt_log (by norm_num)
      (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
  linarith [inv_lt_one_of_one_lt₀ hlogb_gt_one]

end Papers.arxiv_2405_18920
