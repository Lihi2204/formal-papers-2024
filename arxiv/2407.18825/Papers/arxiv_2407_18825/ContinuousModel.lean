module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhanhao Zhang, Anders Hilmar Damm
   Christensen, Steen Hørsholt, John Bagterp Jørgensen, "Numerical Discrete-Time Implementation
   of Continuous-Time Linear-Quadratic Model Predictive Control", arXiv:2407.18825,
   https://arxiv.org/abs/2407.18825. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhanhao Zhang, Anders Hilmar Damm
   Christensen, Steen Hørsholt, John Bagterp Jørgensen, "Numerical Discrete-Time
   Implementation of Continuous-Time Linear-Quadratic Model Predictive Control",
   arXiv:2407.18825, https://arxiv.org/abs/2407.18825. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See Papers/arxiv_2407_18825/README.md.
-/

public import PaperLib.Optimization.Control.TransferFunction
public import PaperLib.Optimization.Control.SampledDataLQ.Discretization

import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous-Time Output LQ Discretization and Noise-Separation Deterministic Realization

Formalization of Section 1 and the deterministic part of Section 2.1 of Zhanhao Zhang, Anders
Hilmar Damm Christensen, Steen Hørsholt, and John Bagterp Jørgensen, *"Numerical Discrete-Time
Implementation of Continuous-Time Linear-Quadratic Model Predictive Control"* (`arXiv:2407.18825`),
under standard Lean axioms:

1. **Continuous-time output LQ stage cost and exact ZOH discretization**: quadratic factorization
   `ctOutputStageCost_eq_quadForm`, positive semidefiniteness `posSemidef_ctOutputSampledWeight`,
   and exact uniform-grid integral-to-sum equivalence
   `integral_ctOutputStageCost_zoh_eq_sum_sampledLQStageCost`.
2. **Delayed deterministic and strictly proper stochastic transfer functions**: proper numerator
   polynomial `properSisoNumerPoly`, degree bounds, delayed SISO transfer function
   `delayedSisoTransferFun`, MIMO delayed deterministic transfer matrix `mimoDelayedTransferMat`,
   and strictly proper delay-free MIMO stochastic transfer matrix `mimoStochasticTransferMat`.
3. **Input-delayed SISO ZOH shift-register realization and stacked MIMO NS model**: Euclidean
   delay decomposition $\tau = m T_s + \theta$, augmented state-space matrices
   (`delayedZohStateMat`, `delayedZohInputMat`, `delayedZohOutputMat`, `delayedZohFeedthroughMat`),
   exact multi-step trajectory and output matching (`delayedZohAugState_eq_controlTrajectory`,
   `delayedZohOutput_eq_sampled_output`), zero-remainder singularity
   `not_isUnit_delayedZohStateMat_zero_rem`, and stacked MIMO Noise-Separation (NS) realization
   (`stackedNSStateMat`, `stackedNSInputMat`, `stackedNSOutputMat`, `stackedNSFeedthroughMat`,
   `controlTrajectory_stackedNS`, `stackedNS_output_eq_sum`).

## Main declarations

- `Papers.arxiv_2407_18825.ctOutputStageCost`,
  `Papers.arxiv_2407_18825.ctOutputStageCost_eq_quadForm`,
  `Papers.arxiv_2407_18825.posSemidef_ctOutputSampledWeight`,
  `Papers.arxiv_2407_18825.integral_ctOutputStageCost_zoh_eq_sum_sampledLQStageCost`.
- `Papers.arxiv_2407_18825.properSisoNumerPoly`,
  `Papers.arxiv_2407_18825.natDegree_properSisoNumerPoly_le_sisoDenomPoly`,
  `Papers.arxiv_2407_18825.natDegree_sisoNumerPoly_lt_sisoDenomPoly`,
  `Papers.arxiv_2407_18825.delayedSisoTransferFun`,
  `Papers.arxiv_2407_18825.delayedSisoTransferFun_eq_div_mul_exp`,
  `Papers.arxiv_2407_18825.mimoDelayedTransferMat`,
  `Papers.arxiv_2407_18825.mimoStochasticTransferMat`,
  `Papers.arxiv_2407_18825.mimoStochasticTransferMat_eq_mul_inv_mul`.
- `Papers.arxiv_2407_18825.zohDelaySteps`, `Papers.arxiv_2407_18825.zohDelayRem`,
  `Papers.arxiv_2407_18825.delayedZohStateMat`, `Papers.arxiv_2407_18825.delayedZohInputMat`,
  `Papers.arxiv_2407_18825.delayedZohOutputMat`,
  `Papers.arxiv_2407_18825.delayedZohFeedthroughMat`,
  `Papers.arxiv_2407_18825.delayedZohAugState`,
  `Papers.arxiv_2407_18825.delayedZohAugState_eq_controlTrajectory`,
  `Papers.arxiv_2407_18825.delayedZohOutput_eq_sampled_output`,
  `Papers.arxiv_2407_18825.not_isUnit_delayedZohStateMat_zero_rem`.
- `Papers.arxiv_2407_18825.stackedNSStateMat`, `Papers.arxiv_2407_18825.stackedNSInputMat`,
  `Papers.arxiv_2407_18825.stackedNSOutputMat`,
  `Papers.arxiv_2407_18825.stackedNSFeedthroughMat`,
  `Papers.arxiv_2407_18825.controlTrajectory_stackedNS`,
  `Papers.arxiv_2407_18825.stackedNS_output_eq_sum`.

## Source correspondence

Compiled source in `arXiv:2407.18825` (`Introduction_ZHAZ.tex`, `NumericalMethods_ZHAZ.tex`):
- `\label{eq:continuousLQOCP}`,
  `\label{eq:analyticQandq}`: `ctOutputStageCost`, `ctOutputStageCost_eq_quadForm`,
  `posSemidef_ctOutputSampledWeight`, `integral_ctOutputStageCost_zoh_eq_sum_sampledLQStageCost`.
- `\label{eq:StochasticInputOutputModel}`, `\label{eq:SISOTransferFunctionModel}`:
  `properSisoNumerPoly`, `delayedSisoTransferFun`, `delayedSisoTransferFun_eq_div_mul_exp`,
  `mimoDelayedTransferMat`, `mimoStochasticTransferMat`,
  `mimoStochasticTransferMat_eq_mul_inv_mul`.
- `\label{eq:ns-continuousStateSpace}`,
  `\label{eq:ns-discreteStateSpace-determinsitic}`: `zohDelaySteps`, `zohDelayRem`,
  `delayedZohStateMat`, `delayedZohInputMat`, `delayedZohOutputMat`, `delayedZohFeedthroughMat`,
  `delayedZohAugState_eq_controlTrajectory`, `delayedZohOutput_eq_sampled_output`,
  `stackedNSStateMat`, `stackedNSInputMat`, `stackedNSOutputMat`, `stackedNSFeedthroughMat`,
  `controlTrajectory_stackedNS`, `stackedNS_output_eq_sum`.

## Formalization Notes

None in the definitions and identities formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2407_18825

open MeasureTheory Polynomial Dynamics PaperLib.Dynamics
open scoped Matrix Topology

section ContinuousOutputLQ

section StageCostOnly
variable {nw nz : Type*} [Fintype nw] [Fintype nz]

/-- Continuous-time output stage cost $\ell_c(\tilde z) = \frac{1}{2}\|W_z \tilde z\|_2^2$. -/
noncomputable def ctOutputStageCost (Wz : Matrix nw nz ℝ) (zTilde : nz → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((Wz *ᵥ zTilde) ⬝ᵥ (Wz *ᵥ zTilde))

lemma ctOutputStageCost_def (Wz : Matrix nw nz ℝ) (zTilde : nz → ℝ) :
    ctOutputStageCost Wz zTilde = (1 / 2 : ℝ) * ((Wz *ᵥ zTilde) ⬝ᵥ (Wz *ᵥ zTilde)) := rfl

@[simp, grind =] lemma ctOutputStageCost_zero_right (Wz : Matrix nw nz ℝ) :
    ctOutputStageCost Wz 0 = 0 := by simp [ctOutputStageCost]

@[simp, grind =] lemma ctOutputStageCost_zero_left (zTilde : nz → ℝ) :
    ctOutputStageCost (0 : Matrix nw nz ℝ) zTilde = 0 := by simp [ctOutputStageCost]

/-- Nonnegativity of `ctOutputStageCost`. -/
theorem ctOutputStageCost_nonneg (Wz : Matrix nw nz ℝ) (zTilde : nz → ℝ) :
    0 ≤ ctOutputStageCost Wz zTilde :=
  mul_nonneg (by norm_num) (dotProduct_self_star_nonneg (Wz *ᵥ zTilde))

/-- Factorization $\ell_c(\tilde z) = \frac{1}{2}\tilde z^\top (W_z^\top W_z)\tilde z$. -/
theorem ctOutputStageCost_eq_quadForm (Wz : Matrix nw nz ℝ) (zTilde : nz → ℝ) :
    ctOutputStageCost Wz zTilde = (1 / 2 : ℝ) * (zTilde ⬝ᵥ ((Wzᵀ * Wz) *ᵥ zTilde)) := by
  rw [ctOutputStageCost_def, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec zTilde Wzᵀ (Wz *ᵥ zTilde), Matrix.vecMul_transpose]

end StageCostOnly

section SampledEquivalence
variable {nx nu nz nw : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu] [Fintype nz] [Fintype nw]

/-- Positive semidefiniteness of `sampledLQWeight Ac Bc Cc Dc (Wzᵀ * Wz) Ts` for $T_s \ge 0$. -/
theorem posSemidef_ctOutputSampledWeight (Ac : Matrix nx nx ℝ) (Bc : Matrix nx nu ℝ)
    (Cc : Matrix nz nx ℝ) (Dc : Matrix nz nu ℝ) (Wz : Matrix nw nz ℝ) {Ts : ℝ} (hTs : 0 ≤ Ts) :
    (sampledLQWeight Ac Bc Cc Dc (Wzᵀ * Wz) Ts).PosSemidef :=
  posSemidef_sampledLQWeight_transpose_mul_self Ac Bc Cc Dc Wz hTs

/-- **Exact ZOH discretization of the continuous-time output-tracking LQ objective** on
$[t_0, t_0 + N T_s]$ along `Matrix.controlTrajectory`. -/
theorem integral_ctOutputStageCost_zoh_eq_sum_sampledLQStageCost
    {Ac : Matrix nx nx ℝ} {Bc : Matrix nx nu ℝ} (Cc : Matrix nz nx ℝ) (Dc : Matrix nz nu ℝ)
    (Wz : Matrix nw nz ℝ) {x : ℝ → nx → ℝ} {x₀ : nx → ℝ} {u : ℕ → nu → ℝ} (zBar : ℕ → nz → ℝ)
    {t₀ Ts : ℝ} (N : ℕ) (hTs : 0 ≤ Ts) (hx₀ : x t₀ = x₀)
    (hx : ContinuousOn x (Set.Icc t₀ (t₀ + (N : ℝ) * Ts)))
    (hderiv : ∀ t ∈ Set.Ioo t₀ (t₀ + (N : ℝ) * Ts) \
        (gridNodesFinset t₀ (t₀ + (N : ℝ) * Ts) N : Set ℝ),
      HasDerivAt x (Ac *ᵥ x t + Bc *ᵥ piecewiseConstFun t₀ (t₀ + (N : ℝ) * Ts) N u t) t) :
    (∫ t in t₀..(t₀ + (N : ℝ) * Ts),
        ctOutputStageCost Wz ((Cc *ᵥ x t + Dc *ᵥ piecewiseConstFun t₀ (t₀ + (N : ℝ) * Ts) N u t) -
          piecewiseConstFun t₀ (t₀ + (N : ℝ) * Ts) N zBar t)) =
      ∑ k ∈ Finset.range N,
        sampledLQStageCost (sampledLQWeight Ac Bc Cc Dc (Wzᵀ * Wz) Ts)
          (sampledLQRefMat Ac Bc Cc Dc (Wzᵀ * Wz) Ts *ᵥ zBar k) (ctOutputStageCost Wz (zBar k) * Ts)
          (Matrix.controlTrajectory (zohStateMat Ac Ts) (zohInputMat Ac Bc Ts) x₀ u k) (u k) := by
  have hQc : (Wzᵀ * Wz).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp_rw [ctOutputStageCost_eq_quadForm Wz]; rw [← hx₀]
  exact integral_sampled_lq_horizon_eq_sum_sampledLQStageCost Cc Dc zBar N hTs hQc hx hderiv

end SampledEquivalence

end ContinuousOutputLQ

section DelayedTransferFunctions

section SISO
variable {nx : Type*} [Fintype nx] [DecidableEq nx]

/-- Numerator polynomial $b(s) = N(s) + D_c\,a(s) \in \mathbb{R}[X]$ of a proper SISO system. -/
noncomputable def properSisoNumerPoly (Ac : Matrix nx nx ℝ) (Bc Cc : nx → ℝ) (Dc : ℝ) : ℝ[X] :=
  Matrix.sisoNumerPoly Ac Bc Cc + Polynomial.C Dc * Matrix.sisoDenomPoly Ac

lemma properSisoNumerPoly_def (Ac : Matrix nx nx ℝ) (Bc Cc : nx → ℝ) (Dc : ℝ) :
    properSisoNumerPoly Ac Bc Cc Dc =
      Matrix.sisoNumerPoly Ac Bc Cc + Polynomial.C Dc * Matrix.sisoDenomPoly Ac := rfl

@[simp, grind =] lemma properSisoNumerPoly_zero_feedthrough (Ac : Matrix nx nx ℝ) (Bc Cc : nx → ℝ) :
    properSisoNumerPoly Ac Bc Cc 0 = Matrix.sisoNumerPoly Ac Bc Cc := by simp [properSisoNumerPoly]

/-- Strict properness `(sisoNumerPoly Ac Bc Cc).natDegree < (sisoDenomPoly Ac).natDegree` when `nx`
is nonempty. -/
theorem natDegree_sisoNumerPoly_lt_sisoDenomPoly [Nonempty nx]
    (Ac : Matrix nx nx ℝ) (Bc Cc : nx → ℝ) :
    (Matrix.sisoNumerPoly Ac Bc Cc).natDegree < (Matrix.sisoDenomPoly Ac).natDegree := by
  rw [Matrix.sisoDenomPoly_natDegree]
  have hpos : 0 < Fintype.card nx := Fintype.card_pos
  have hle : (Matrix.sisoNumerPoly Ac Bc Cc).natDegree ≤ Fintype.card nx - 1 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦
      Matrix.coeff_sisoNumerPoly_eq_zero_of_card_le Ac Bc Cc (by omega)
  omega

/-- Properness `(properSisoNumerPoly Ac Bc Cc Dc).natDegree ≤ (sisoDenomPoly Ac).natDegree`. -/
theorem natDegree_properSisoNumerPoly_le_sisoDenomPoly
    (Ac : Matrix nx nx ℝ) (Bc Cc : nx → ℝ) (Dc : ℝ) :
    (properSisoNumerPoly Ac Bc Cc Dc).natDegree ≤ (Matrix.sisoDenomPoly Ac).natDegree := by
  rw [properSisoNumerPoly_def, Matrix.sisoDenomPoly_natDegree]
  have h1 : (Matrix.sisoNumerPoly Ac Bc Cc).natDegree ≤ Fintype.card nx :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦
      Matrix.coeff_sisoNumerPoly_eq_zero_of_card_le Ac Bc Cc hm.le
  have h2 : (Polynomial.C Dc * Matrix.sisoDenomPoly Ac).natDegree ≤ Fintype.card nx := by
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C, zero_add, Matrix.sisoDenomPoly_natDegree]
  exact (Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)

/-- Delayed SISO transfer function $g(s) = (C_c (s I - A_c)^{-1} B_c + D_c) e^{-\tau s}$. -/
noncomputable def delayedSisoTransferFun
    (Ac : Matrix nx nx ℝ) (Bc Cc : nx → ℝ) (Dc τ : ℝ) (s : ℂ) : ℂ :=
  (Matrix.sisoTransferFun (Ac.map Complex.ofReal) (Complex.ofReal ∘ Bc)
    (Complex.ofReal ∘ Cc) s + (Dc : ℂ)) * Complex.exp (-(τ : ℂ) * s)

lemma delayedSisoTransferFun_def (Ac : Matrix nx nx ℝ) (Bc Cc : nx → ℝ) (Dc τ : ℝ) (s : ℂ) :
    delayedSisoTransferFun Ac Bc Cc Dc τ s =
      (Matrix.sisoTransferFun (Ac.map Complex.ofReal) (Complex.ofReal ∘ Bc)
        (Complex.ofReal ∘ Cc) s + (Dc : ℂ)) * Complex.exp (-(τ : ℂ) * s) := rfl

@[simp, grind =] lemma delayedSisoTransferFun_zero_delay
    (Ac : Matrix nx nx ℝ) (Bc Cc : nx → ℝ) (Dc : ℝ) (s : ℂ) :
    delayedSisoTransferFun Ac Bc Cc Dc 0 s =
      Matrix.sisoTransferFun (Ac.map Complex.ofReal) (Complex.ofReal ∘ Bc)
        (Complex.ofReal ∘ Cc) s + (Dc : ℂ) := by simp [delayedSisoTransferFun]

/-- Rational-exponential formula $g(s) = \frac{b(s)}{a(s)} e^{-\tau s}$ away from $A_c$'s spectrum.
-/
theorem delayedSisoTransferFun_eq_div_mul_exp (Ac : Matrix nx nx ℝ) (Bc Cc : nx → ℝ) (Dc τ : ℝ)
    {s : ℂ} (hs : ((Matrix.sisoDenomPoly Ac).map Complex.ofRealHom).eval s ≠ 0) :
    delayedSisoTransferFun Ac Bc Cc Dc τ s =
      (((properSisoNumerPoly Ac Bc Cc Dc).map Complex.ofRealHom).eval s /
        ((Matrix.sisoDenomPoly Ac).map Complex.ofRealHom).eval s) * Complex.exp (-(τ : ℂ) * s) := by
  have hden : Matrix.sisoDenomPoly (Ac.map Complex.ofReal) =
      (Matrix.sisoDenomPoly Ac).map Complex.ofRealHom :=
    Matrix.sisoDenomPoly_map Complex.ofRealHom Ac
  have hnum : Matrix.sisoNumerPoly (Ac.map Complex.ofReal) (Complex.ofReal ∘ Bc)
      (Complex.ofReal ∘ Cc) = (Matrix.sisoNumerPoly Ac Bc Cc).map Complex.ofRealHom :=
    Matrix.sisoNumerPoly_map Complex.ofRealHom Ac Bc Cc
  have hs' : (Matrix.sisoDenomPoly (Ac.map Complex.ofReal)).eval s ≠ 0 := by rwa [hden]
  rw [delayedSisoTransferFun_def, Matrix.sisoTransferFun_eq_div _ _ _ hs', hden, hnum,
    div_add' _ _ _ hs, properSisoNumerPoly_def, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Complex.ofRealHom_eq_coe]

end SISO

section MIMO

/-- MIMO delayed deterministic transfer matrix $G(s) \in M_{n_z \times n_u}(\mathbb{C})$. -/
noncomputable def mimoDelayedTransferMat {nz nu : Type*} {S : nz → nu → Type*}
    [∀ i j, Fintype (S i j)] [∀ i j, DecidableEq (S i j)]
    (Ac : ∀ i j, Matrix (S i j) (S i j) ℝ) (Bc Cc : ∀ i j, S i j → ℝ)
    (Dc τ : nz → nu → ℝ) (s : ℂ) : Matrix nz nu ℂ :=
  Matrix.of fun i j ↦ delayedSisoTransferFun (Ac i j) (Bc i j) (Cc i j) (Dc i j) (τ i j) s

lemma mimoDelayedTransferMat_def {nz nu : Type*} {S : nz → nu → Type*}
    [∀ i j, Fintype (S i j)] [∀ i j, DecidableEq (S i j)]
    (Ac : ∀ i j, Matrix (S i j) (S i j) ℝ) (Bc Cc : ∀ i j, S i j → ℝ)
    (Dc τ : nz → nu → ℝ) (s : ℂ) : mimoDelayedTransferMat Ac Bc Cc Dc τ s =
      Matrix.of fun i j ↦ delayedSisoTransferFun (Ac i j) (Bc i j) (Cc i j) (Dc i j) (τ i j) s :=
  rfl

@[simp, grind =] lemma mimoDelayedTransferMat_apply {nz nu : Type*} {S : nz → nu → Type*}
    [∀ i j, Fintype (S i j)] [∀ i j, DecidableEq (S i j)]
    (Ac : ∀ i j, Matrix (S i j) (S i j) ℝ) (Bc Cc : ∀ i j, S i j → ℝ)
    (Dc τ : nz → nu → ℝ) (s : ℂ) (i : nz) (j : nu) :
    mimoDelayedTransferMat Ac Bc Cc Dc τ s i j =
      delayedSisoTransferFun (Ac i j) (Bc i j) (Cc i j) (Dc i j) (τ i j) s := rfl

variable {ns nw nz : Type*} [Fintype ns] [DecidableEq ns]

/-- MIMO strictly proper delay-free stochastic transfer matrix $H(s)$. -/
noncomputable def mimoStochasticTransferMat
    (Ac_s : Matrix ns ns ℝ) (Bc_s : Matrix ns nw ℝ) (Cc_s : Matrix nz ns ℝ) (s : ℂ) :
    Matrix nz nw ℂ :=
  Matrix.of fun i p ↦ Matrix.sisoTransferFun (Ac_s.map Complex.ofReal)
    (Complex.ofReal ∘ fun r ↦ Bc_s r p) (Complex.ofReal ∘ Cc_s i) s

lemma mimoStochasticTransferMat_def
    (Ac_s : Matrix ns ns ℝ) (Bc_s : Matrix ns nw ℝ) (Cc_s : Matrix nz ns ℝ) (s : ℂ) :
    mimoStochasticTransferMat Ac_s Bc_s Cc_s s =
      Matrix.of fun i p ↦ Matrix.sisoTransferFun (Ac_s.map Complex.ofReal)
        (Complex.ofReal ∘ fun r ↦ Bc_s r p) (Complex.ofReal ∘ Cc_s i) s := rfl

@[simp, grind =] lemma mimoStochasticTransferMat_apply
    (Ac_s : Matrix ns ns ℝ) (Bc_s : Matrix ns nw ℝ) (Cc_s : Matrix nz ns ℝ)
    (s : ℂ) (i : nz) (p : nw) : mimoStochasticTransferMat Ac_s Bc_s Cc_s s i p =
      Matrix.sisoTransferFun (Ac_s.map Complex.ofReal)
        (Complex.ofReal ∘ fun r ↦ Bc_s r p) (Complex.ofReal ∘ Cc_s i) s := rfl

/-- Resolvent formula $H(s) = C_c^s (s I - A_c^s)^{-1} B_c^s$ for `mimoStochasticTransferMat`. -/
theorem mimoStochasticTransferMat_eq_mul_inv_mul
    (Ac_s : Matrix ns ns ℝ) (Bc_s : Matrix ns nw ℝ) (Cc_s : Matrix nz ns ℝ) (s : ℂ) :
    mimoStochasticTransferMat Ac_s Bc_s Cc_s s =
      Cc_s.map Complex.ofReal *
        (s • (1 : Matrix ns ns ℂ) - Ac_s.map Complex.ofReal)⁻¹ * Bc_s.map Complex.ofReal := by
  ext i p; rw [mimoStochasticTransferMat_apply, Matrix.sisoTransferFun_def, Matrix.mul_assoc]
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.map_apply, Function.comp_apply]

end MIMO

end DelayedTransferFunctions

section DelayedZOHChannel

/-- Integer delay multiple $m = \lfloor \tau / T_s \rfloor \in \mathbb{N}$. -/
noncomputable def zohDelaySteps (τ Ts : ℝ) : ℕ := ⌊τ / Ts⌋₊

lemma zohDelaySteps_def (τ Ts : ℝ) : zohDelaySteps τ Ts = ⌊τ / Ts⌋₊ := rfl

@[simp, grind =] lemma zohDelaySteps_zero (Ts : ℝ) : zohDelaySteps 0 Ts = 0 := by
  simp [zohDelaySteps]

/-- Fractional intra-sample delay remainder $\theta = \tau - m T_s$. -/
noncomputable def zohDelayRem (τ Ts : ℝ) : ℝ := τ - (zohDelaySteps τ Ts : ℝ) * Ts

lemma zohDelayRem_def (τ Ts : ℝ) : zohDelayRem τ Ts = τ - (zohDelaySteps τ Ts : ℝ) * Ts := rfl

@[simp, grind =] lemma zohDelayRem_zero (Ts : ℝ) : zohDelayRem 0 Ts = 0 := by simp [zohDelayRem]

/-- Euclidean delay decomposition $\tau = m T_s + \theta$. -/
theorem zohDelaySteps_mul_add_zohDelayRem (τ Ts : ℝ) :
    (zohDelaySteps τ Ts : ℝ) * Ts + zohDelayRem τ Ts = τ := add_sub_cancel _ _

/-- Nonnegativity $0 \le \theta$ for $\tau \ge 0$ and $T_s > 0$. -/
theorem zohDelayRem_nonneg {τ Ts : ℝ} (hτ : 0 ≤ τ) (hTs : 0 < Ts) : 0 ≤ zohDelayRem τ Ts := by
  rw [zohDelayRem_def, zohDelaySteps_def, sub_nonneg]
  exact (le_div_iff₀ hTs).mp (Nat.floor_le (div_nonneg hτ hTs.le))

/-- Strict upper bound $\theta < T_s$ for $T_s > 0$. -/
theorem zohDelayRem_lt {τ Ts : ℝ} (hTs : 0 < Ts) : zohDelayRem τ Ts < Ts := by
  rw [zohDelayRem_def, zohDelaySteps_def, sub_lt_iff_lt_add']
  linarith [(div_lt_iff₀ hTs).mp (Nat.lt_floor_add_one (τ / Ts))]

/-- Augmented discrete output matrix $C_d$ for an input-delayed SISO channel under ZOH. -/
noncomputable def delayedZohOutputMat {nx : Type*}
    (Cc : Matrix (Fin 1) nx ℝ) (Dc : Matrix (Fin 1) (Fin 1) ℝ) (m : ℕ) (θ : ℝ) :
    Matrix (Fin 1) (nx ⊕ Fin (m + 1)) ℝ :=
  Matrix.fromCols Cc (Matrix.of fun i r ↦
    if θ = 0 then (if r.1 + 1 = m then Dc i 0 else 0) else (if r.1 = m then Dc i 0 else 0))

lemma delayedZohOutputMat_def {nx : Type*}
    (Cc : Matrix (Fin 1) nx ℝ) (Dc : Matrix (Fin 1) (Fin 1) ℝ) (m : ℕ) (θ : ℝ) :
    delayedZohOutputMat Cc Dc m θ = Matrix.fromCols Cc (Matrix.of fun i r ↦
      if θ = 0 then (if r.1 + 1 = m then Dc i 0 else 0)
      else (if r.1 = m then Dc i 0 else 0)) := rfl

/-- Discrete direct-feedthrough matrix $D_d \in M_{1 \times 1}(\mathbb{R})$ under ZOH. -/
noncomputable def delayedZohFeedthroughMat
    (Dc : Matrix (Fin 1) (Fin 1) ℝ) (m : ℕ) (θ : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  if m = 0 ∧ θ = 0 then Dc else 0

lemma delayedZohFeedthroughMat_def (Dc : Matrix (Fin 1) (Fin 1) ℝ) (m : ℕ) (θ : ℝ) :
    delayedZohFeedthroughMat Dc m θ = if m = 0 ∧ θ = 0 then Dc else 0 := rfl

@[simp, grind =] lemma delayedZohFeedthroughMat_zero_delay (Dc : Matrix (Fin 1) (Fin 1) ℝ) :
    delayedZohFeedthroughMat Dc 0 0 = Dc := by simp [delayedZohFeedthroughMat]

/-- Augmented state vector $\xi_k = [x(k T_s); u_{k-1}; \dots; u_{k-m-1}]$ under ZOH. -/
def delayedZohAugState {nx : Type*} (m : ℕ) (x_k : nx → ℝ)
    (uHist : ℤ → Fin 1 → ℝ) (k : ℕ) : nx ⊕ Fin (m + 1) → ℝ :=
  Sum.elim x_k (fun r ↦ uHist ((k : ℤ) - 1 - (r.1 : ℤ)) 0)

lemma delayedZohAugState_def {nx : Type*} (m : ℕ) (x_k : nx → ℝ)
    (uHist : ℤ → Fin 1 → ℝ) (k : ℕ) : delayedZohAugState m x_k uHist k =
      Sum.elim x_k (fun r ↦ uHist ((k : ℤ) - 1 - (r.1 : ℤ)) 0) := rfl

@[simp, grind =] lemma delayedZohAugState_inl {nx : Type*} (m : ℕ) (x_k : nx → ℝ)
    (uHist : ℤ → Fin 1 → ℝ) (k : ℕ) (i : nx) :
    delayedZohAugState m x_k uHist k (Sum.inl i) = x_k i := rfl

@[simp, grind =] lemma delayedZohAugState_inr {nx : Type*} (m : ℕ) (x_k : nx → ℝ)
    (uHist : ℤ → Fin 1 → ℝ) (k : ℕ) (r : Fin (m + 1)) :
    delayedZohAugState m x_k uHist k (Sum.inr r) = uHist ((k : ℤ) - 1 - (r.1 : ℤ)) 0 := rfl

section PlantMatricesAndMatching
variable {nx : Type*} [Fintype nx] [DecidableEq nx]

/-- Augmented discrete state matrix $A_d$ for an input-delayed SISO channel under ZOH. -/
noncomputable def delayedZohStateMat
    (Ac : Matrix nx nx ℝ) (Bc : Matrix nx (Fin 1) ℝ) (Ts : ℝ) (m : ℕ) (θ : ℝ) :
    Matrix (nx ⊕ Fin (m + 1)) (nx ⊕ Fin (m + 1)) ℝ :=
  Matrix.fromBlocks (zohStateMat Ac Ts)
    (Matrix.of fun i r ↦
      (if r.1 + 1 = m then zohInputMat Ac Bc (Ts - θ) i 0 else 0) +
        (if r.1 = m then (zohStateMat Ac (Ts - θ) * zohInputMat Ac Bc θ) i 0 else 0))
    0 (Matrix.of fun r s ↦ if s.1 + 1 = r.1 then 1 else 0)

lemma delayedZohStateMat_def
    (Ac : Matrix nx nx ℝ) (Bc : Matrix nx (Fin 1) ℝ) (Ts : ℝ) (m : ℕ) (θ : ℝ) :
    delayedZohStateMat Ac Bc Ts m θ = Matrix.fromBlocks (zohStateMat Ac Ts)
      (Matrix.of fun i r ↦
        (if r.1 + 1 = m then zohInputMat Ac Bc (Ts - θ) i 0 else 0) +
          (if r.1 = m then (zohStateMat Ac (Ts - θ) * zohInputMat Ac Bc θ) i 0 else 0))
      0 (Matrix.of fun r s ↦ if s.1 + 1 = r.1 then 1 else 0) := rfl

/-- Augmented discrete input matrix $B_d$ for an input-delayed SISO channel under ZOH. -/
noncomputable def delayedZohInputMat
    (Ac : Matrix nx nx ℝ) (Bc : Matrix nx (Fin 1) ℝ) (Ts : ℝ) (m : ℕ) (θ : ℝ) :
    Matrix (nx ⊕ Fin (m + 1)) (Fin 1) ℝ :=
  Matrix.fromRows (if m = 0 then zohInputMat Ac Bc (Ts - θ) else 0)
    (Matrix.of fun r _ ↦ if r.1 = 0 then 1 else 0)

lemma delayedZohInputMat_def
    (Ac : Matrix nx nx ℝ) (Bc : Matrix nx (Fin 1) ℝ) (Ts : ℝ) (m : ℕ) (θ : ℝ) :
    delayedZohInputMat Ac Bc Ts m θ = Matrix.fromRows
      (if m = 0 then zohInputMat Ac Bc (Ts - θ) else 0)
      (Matrix.of fun r _ ↦ if r.1 = 0 then 1 else 0) := rfl

omit [Fintype nx] [DecidableEq nx] in
private lemma sum_fin_succ_eq_m (m : ℕ) (c : ℝ) (f : Fin (m + 1) → ℝ) :
    (∑ r : Fin (m + 1), (if r.1 = m then c else 0) * f r) = c * f ⟨m, Nat.lt_succ_self m⟩ := by
  rw [Finset.sum_eq_single ⟨m, Nat.lt_succ_self m⟩]
  · simp
  · intro r _ hne; simp [show r.1 ≠ m from fun h ↦ hne (Fin.ext h)]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

omit [Fintype nx] [DecidableEq nx] in
private lemma sum_fin_succ_eq_val (m : ℕ) (c : ℝ) (f : Fin (m + 2) → ℝ) :
    (∑ r : Fin (m + 2), (if r.1 + 1 = m + 1 then c else 0) * f r) = c * f ⟨m, by omega⟩ := by
  rw [Finset.sum_eq_single ⟨m, by omega⟩]
  · simp
  · intro r _ hne; simp [show r.1 ≠ m from fun h ↦ hne (Fin.ext h)]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

omit [Fintype nx] [DecidableEq nx] in
private lemma mulVec_fin_one_apply {n : Type*} (M : Matrix n (Fin 1) ℝ) (v : Fin 1 → ℝ) (i : n) :
    (M *ᵥ v) i = M i 0 * v 0 := by simp [Matrix.mulVec, dotProduct]

/-- **One-step exactness of the delayed ZOH augmented state-space representation** on
$[k T_s, (k + 1) T_s]$ for $T_s > 0$, $0 \le \theta < T_s$, and $\tau = m T_s + \theta$. -/
theorem delayedZohAugState_step_of_hasDerivAt
    {Ac : Matrix nx nx ℝ} {Bc : Matrix nx (Fin 1) ℝ} {Ts θ : ℝ} (m : ℕ)
    (hTs : 0 < Ts) (hθ_nn : 0 ≤ θ) (hθ_lt : θ < Ts) {x : ℝ → nx → ℝ} {uHist : ℤ → Fin 1 → ℝ}
    (k : ℕ) (hx : ContinuousOn x (Set.Icc ((k : ℝ) * Ts) (((k + 1 : ℕ) : ℝ) * Ts)))
    (hderiv₁ : ∀ t ∈ Set.Ioo ((k : ℝ) * Ts) ((k : ℝ) * Ts + θ),
      HasDerivAt x (Ac *ᵥ x t + Bc *ᵥ uHist ⌊(t - ((m : ℝ) * Ts + θ)) / Ts⌋) t)
    (hderiv₂ : ∀ t ∈ Set.Ioo ((k : ℝ) * Ts + θ) (((k + 1 : ℕ) : ℝ) * Ts),
      HasDerivAt x (Ac *ᵥ x t + Bc *ᵥ uHist ⌊(t - ((m : ℝ) * Ts + θ)) / Ts⌋) t) :
    delayedZohAugState m (x (((k + 1 : ℕ) : ℝ) * Ts)) uHist (k + 1) =
      delayedZohStateMat Ac Bc Ts m θ *ᵥ delayedZohAugState m (x ((k : ℝ) * Ts)) uHist k +
        delayedZohInputMat Ac Bc Ts m θ *ᵥ uHist (k : ℤ) := by
  have hk_mid : (k : ℝ) * Ts ≤ (k : ℝ) * Ts + θ := le_add_of_nonneg_right hθ_nn
  have hmid_k1 : (k : ℝ) * Ts + θ ≤ ((k + 1 : ℕ) : ℝ) * Ts := by push_cast; linarith
  have hstep₁ := eq_zohStateMat_mulVec_add_zohInputMat_of_hasDerivAt hk_mid
    (hx.mono (Set.Icc_subset_Icc le_rfl hmid_k1)) fun t ht ↦ by
      have hf : ⌊(t - ((m : ℝ) * Ts + θ)) / Ts⌋ = (k : ℤ) - (m : ℤ) - 1 :=
        Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hTs).mpr (by push_cast; nlinarith [ht.1]),
          (div_lt_iff₀ hTs).mpr (by push_cast; nlinarith [ht.2])⟩
      simpa only [hf] using hderiv₁ t ht
  have hstep₂ := eq_zohStateMat_mulVec_add_zohInputMat_of_hasDerivAt hmid_k1
    (hx.mono (Set.Icc_subset_Icc hk_mid le_rfl)) fun t ht ↦ by
      have ht2 : t < ((k : ℝ) + 1) * Ts := by simpa using ht.2
      have hf : ⌊(t - ((m : ℝ) * Ts + θ)) / Ts⌋ = (k : ℤ) - (m : ℤ) :=
        Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hTs).mpr (by push_cast; nlinarith [ht.1]),
          (div_lt_iff₀ hTs).mpr (by push_cast; nlinarith [ht2])⟩
      simpa only [hf] using hderiv₂ t ht
  rw [show (k : ℝ) * Ts + θ - (k : ℝ) * Ts = θ by ring] at hstep₁
  rw [show ((k + 1 : ℕ) : ℝ) * Ts - ((k : ℝ) * Ts + θ) = Ts - θ by push_cast; ring, hstep₁,
    Matrix.mulVec_add, Matrix.mulVec_mulVec, ← zohStateMat_add, sub_add_cancel,
    Matrix.mulVec_mulVec, add_assoc] at hstep₂
  ext (i | ⟨_ | r', hr⟩)
  · rw [delayedZohAugState_inl, Pi.add_apply, hstep₂, delayedZohStateMat_def,
      delayedZohInputMat_def, delayedZohAugState_def, Matrix.fromBlocks_mulVec,
      Matrix.fromRows_mulVec]
    simp only [Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply]
    have htap : (Matrix.of (fun i' (r : Fin (m + 1)) ↦
        (if r.1 + 1 = m then zohInputMat Ac Bc (Ts - θ) i' 0 else 0) +
          (if r.1 = m then (zohStateMat Ac (Ts - θ) * zohInputMat Ac Bc θ) i' 0 else 0)) *ᵥ
        fun r : Fin (m + 1) ↦ uHist ((k : ℤ) - 1 - (r.1 : ℤ)) 0) i =
        (∑ r : Fin (m + 1), (if r.1 + 1 = m then zohInputMat Ac Bc (Ts - θ) i 0 else 0) *
            uHist ((k : ℤ) - 1 - (r.1 : ℤ)) 0) +
          ((zohStateMat Ac (Ts - θ) * zohInputMat Ac Bc θ) *ᵥ uHist ((k : ℤ) - (m : ℤ) - 1)) i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, add_mul, Finset.sum_add_distrib,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      rw [sum_fin_succ_eq_m]
      exact congrArg (_ + _ * uHist · 0) (by change (k : ℤ) - 1 - (m : ℤ) = _; omega)
    rw [htap]
    rcases m with _ | m'
    · have h0 : ∀ r : Fin 1, r.1 + 1 ≠ 0 := fun r ↦ Nat.succ_ne_zero r.1
      simp only [h0, ↓reduceIte, zero_mul, Finset.sum_const_zero, zero_add, Int.natCast_zero,
        sub_zero]; ring
    · rw [sum_fin_succ_eq_val m', mulVec_fin_one_apply, mulVec_fin_one_apply]
      have hidx : (k : ℤ) - 1 - ((⟨m', by omega⟩ : Fin (m' + 2)).1 : ℤ) =
          (k : ℤ) - ((m' + 1 : ℕ) : ℤ) := by change (k : ℤ) - 1 - (m' : ℤ) = _; omega
      simp only [Nat.succ_ne_zero, ↓reduceIte, Matrix.zero_mulVec, Pi.zero_apply, add_zero, hidx]
      ring
  · rw [delayedZohAugState_inr, Pi.add_apply, delayedZohStateMat_def, delayedZohInputMat_def,
      delayedZohAugState_def, Matrix.fromBlocks_mulVec, Matrix.fromRows_mulVec]
    simp only [Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, zero_add]
    rw [mulVec_fin_one_apply]
    simp only [Matrix.of_apply, ↓reduceIte, one_mul, Matrix.mulVec, dotProduct, Nat.succ_ne_zero,
      zero_mul, Finset.sum_const_zero, zero_add]
    exact congrArg (uHist · 0) (by change ((k + 1 : ℕ) : ℤ) - 1 - 0 = (k : ℤ); omega)
  · rw [delayedZohAugState_inr, Pi.add_apply, delayedZohStateMat_def, delayedZohInputMat_def,
      delayedZohAugState_def, Matrix.fromBlocks_mulVec, Matrix.fromRows_mulVec]
    simp only [Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, zero_add]
    rw [mulVec_fin_one_apply]
    simp only [Matrix.of_apply, Nat.succ_ne_zero, ↓reduceIte, zero_mul, add_zero, Matrix.mulVec,
      dotProduct]
    rw [Finset.sum_eq_single ⟨r', by omega⟩]
    · simp only [↓reduceIte, one_mul]; exact congrArg (uHist · 0) (by omega)
    · intro s _ hs_ne; simp [show s.1 ≠ r' from fun h ↦ hs_ne (Fin.ext h)]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- **Multi-step exact trajectory matching for input-delayed SISO channels** ($T_s > 0$,
$\tau \ge 0$). -/
theorem delayedZohAugState_eq_controlTrajectory
    {Ac : Matrix nx nx ℝ} {Bc : Matrix nx (Fin 1) ℝ} {τ Ts : ℝ} (hTs : 0 < Ts) (hτ : 0 ≤ τ)
    {x : ℝ → nx → ℝ} {uHist : ℤ → Fin 1 → ℝ}
    (hx : ∀ j : ℕ, ContinuousOn x (Set.Icc ((j : ℝ) * Ts) (((j + 1 : ℕ) : ℝ) * Ts)))
    (hderiv₁ : ∀ (j : ℕ) (t : ℝ), t ∈ Set.Ioo ((j : ℝ) * Ts) ((j : ℝ) * Ts + zohDelayRem τ Ts) →
      HasDerivAt x (Ac *ᵥ x t + Bc *ᵥ uHist ⌊(t - τ) / Ts⌋) t)
    (hderiv₂ : ∀ (j : ℕ) (t : ℝ),
      t ∈ Set.Ioo ((j : ℝ) * Ts + zohDelayRem τ Ts) (((j + 1 : ℕ) : ℝ) * Ts) →
        HasDerivAt x (Ac *ᵥ x t + Bc *ᵥ uHist ⌊(t - τ) / Ts⌋) t) (k : ℕ) :
    delayedZohAugState (zohDelaySteps τ Ts) (x ((k : ℝ) * Ts)) uHist k =
      Matrix.controlTrajectory
        (delayedZohStateMat Ac Bc Ts (zohDelaySteps τ Ts) (zohDelayRem τ Ts))
        (delayedZohInputMat Ac Bc Ts (zohDelaySteps τ Ts) (zohDelayRem τ Ts))
        (delayedZohAugState (zohDelaySteps τ Ts) (x 0) uHist 0) (fun j ↦ uHist (j : ℤ)) k := by
  have hdecomp := zohDelaySteps_mul_add_zohDelayRem τ Ts
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Matrix.controlTrajectory_succ, ← ih]
    refine delayedZohAugState_step_of_hasDerivAt (zohDelaySteps τ Ts) hTs
      (zohDelayRem_nonneg hτ hTs) (zohDelayRem_lt hTs) k (hx k)
      (fun t ht ↦ ?_) (fun t ht ↦ ?_) <;> rw [hdecomp]
    · exact hderiv₁ k _ ‹_›
    · exact hderiv₂ k _ ‹_›

omit [DecidableEq nx] in
private lemma delayedZohOutput_augState_eq (Cc : Matrix (Fin 1) nx ℝ)
    (Dc : Matrix (Fin 1) (Fin 1) ℝ) {Ts θ : ℝ} (m k : ℕ) (hTs : 0 < Ts) (hθ_nn : 0 ≤ θ)
    (hθ_lt : θ < Ts) (x_k : nx → ℝ) (uHist : ℤ → Fin 1 → ℝ) :
    delayedZohOutputMat Cc Dc m θ *ᵥ delayedZohAugState m x_k uHist k +
        delayedZohFeedthroughMat Dc m θ *ᵥ uHist (k : ℤ) =
      Cc *ᵥ x_k + Dc *ᵥ uHist ⌊((k : ℝ) * Ts - ((m : ℝ) * Ts + θ)) / Ts⌋ := by
  ext i
  rw [Pi.add_apply, Pi.add_apply, delayedZohOutputMat_def, delayedZohFeedthroughMat_def,
    delayedZohAugState_def, Matrix.fromCols_mulVec_sumElim, Pi.add_apply, mulVec_fin_one_apply,
    mulVec_fin_one_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  by_cases hθ0 : θ = 0
  · have hfloor : ⌊((k : ℝ) * Ts - ((m : ℝ) * Ts + θ)) / Ts⌋ = (k : ℤ) - (m : ℤ) := by
      rw [hθ0, add_zero, show ((k : ℝ) * Ts - (m : ℝ) * Ts) / Ts =
        (((k : ℤ) - (m : ℤ) : ℤ) : ℝ) by push_cast; field_simp [hTs.ne'], Int.floor_intCast]
    rw [hfloor]; simp only [hθ0, ↓reduceIte, and_true]
    rcases m with _ | m'
    · simp
    · rw [sum_fin_succ_eq_val m']
      simp only [Nat.succ_ne_zero, ↓reduceIte, Matrix.zero_apply, zero_mul, add_zero]
      exact congrArg (_ + Dc i 0 * uHist · 0) (by omega)
  · have hθ_pos : 0 < θ := lt_of_le_of_ne hθ_nn (Ne.symm hθ0)
    have hfloor : ⌊((k : ℝ) * Ts - ((m : ℝ) * Ts + θ)) / Ts⌋ = (k : ℤ) - (m : ℤ) - 1 :=
      Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hTs).mpr (by push_cast; nlinarith),
        (div_lt_iff₀ hTs).mpr (by push_cast; nlinarith)⟩
    rw [hfloor]; simp only [hθ0, ↓reduceIte, and_false, Matrix.zero_apply, zero_mul, add_zero]
    rw [sum_fin_succ_eq_m]
    exact congrArg (_ + Dc i 0 * uHist · 0) (by change (k : ℤ) - 1 - (m : ℤ) = _; omega)

/-- **Exact sampled-output matching for input-delayed SISO channels** reproducing
$C_c x(k T_s) + D_c u_{\mathrm{hist}}\lfloor(k T_s - \tau)/T_s\rfloor$ at every $k \in \mathbb{N}$.
-/
theorem delayedZohOutput_eq_sampled_output
    {Ac : Matrix nx nx ℝ} {Bc : Matrix nx (Fin 1) ℝ}
    (Cc : Matrix (Fin 1) nx ℝ) (Dc : Matrix (Fin 1) (Fin 1) ℝ)
    {τ Ts : ℝ} (hTs : 0 < Ts) (hτ : 0 ≤ τ) {x : ℝ → nx → ℝ} {uHist : ℤ → Fin 1 → ℝ}
    (hx : ∀ j : ℕ, ContinuousOn x (Set.Icc ((j : ℝ) * Ts) (((j + 1 : ℕ) : ℝ) * Ts)))
    (hderiv₁ : ∀ (j : ℕ) (t : ℝ), t ∈ Set.Ioo ((j : ℝ) * Ts) ((j : ℝ) * Ts + zohDelayRem τ Ts) →
      HasDerivAt x (Ac *ᵥ x t + Bc *ᵥ uHist ⌊(t - τ) / Ts⌋) t)
    (hderiv₂ : ∀ (j : ℕ) (t : ℝ),
      t ∈ Set.Ioo ((j : ℝ) * Ts + zohDelayRem τ Ts) (((j + 1 : ℕ) : ℝ) * Ts) →
        HasDerivAt x (Ac *ᵥ x t + Bc *ᵥ uHist ⌊(t - τ) / Ts⌋) t) (k : ℕ) :
    delayedZohOutputMat Cc Dc (zohDelaySteps τ Ts) (zohDelayRem τ Ts) *ᵥ
        Matrix.controlTrajectory
          (delayedZohStateMat Ac Bc Ts (zohDelaySteps τ Ts) (zohDelayRem τ Ts))
          (delayedZohInputMat Ac Bc Ts (zohDelaySteps τ Ts) (zohDelayRem τ Ts))
          (delayedZohAugState (zohDelaySteps τ Ts) (x 0) uHist 0) (fun j ↦ uHist (j : ℤ)) k +
      delayedZohFeedthroughMat Dc (zohDelaySteps τ Ts) (zohDelayRem τ Ts) *ᵥ uHist (k : ℤ) =
      Cc *ᵥ x ((k : ℝ) * Ts) + Dc *ᵥ uHist ⌊((k : ℝ) * Ts - τ) / Ts⌋ := by
  rw [← delayedZohAugState_eq_controlTrajectory hTs hτ hx hderiv₁ hderiv₂ k,
    delayedZohOutput_augState_eq Cc Dc (zohDelaySteps τ Ts) k hTs (zohDelayRem_nonneg hτ hTs)
      (zohDelayRem_lt hTs), zohDelaySteps_mul_add_zohDelayRem]

/-- At zero fractional remainder $\theta = 0$, `(delayedZohStateMat Ac Bc Ts m 0).det = 0`. -/
theorem det_delayedZohStateMat_zero_rem
    (Ac : Matrix nx nx ℝ) (Bc : Matrix nx (Fin 1) ℝ) (Ts : ℝ) (m : ℕ) :
    (delayedZohStateMat Ac Bc Ts m 0).det = 0 := by
  refine Matrix.det_eq_zero_of_column_eq_zero (Sum.inr ⟨m, Nat.lt_succ_self m⟩) fun row ↦ ?_
  cases row with
  | inl i => simp [delayedZohStateMat_def]
  | inr r => simp [delayedZohStateMat_def, Nat.ne_of_gt r.2]

/-- At $\theta = 0$ (e.g. integer-step delays $\tau = m T_s$), `delayedZohStateMat` is singular. -/
theorem not_isUnit_delayedZohStateMat_zero_rem
    (Ac : Matrix nx nx ℝ) (Bc : Matrix nx (Fin 1) ℝ) (Ts : ℝ) (m : ℕ) :
    ¬ IsUnit (delayedZohStateMat Ac Bc Ts m 0) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_delayedZohStateMat_zero_rem]; exact not_isUnit_zero

end PlantMatricesAndMatching

end DelayedZOHChannel

section StackedMIMO

/-- Block-diagonal stacked deterministic state matrix $A^d$. -/
def stackedNSStateMat {nz nu : Type*} [DecidableEq nz] [DecidableEq nu]
    {S : nz → nu → Type*} (A : ∀ i j, Matrix (S i j) (S i j) ℝ) :
    Matrix (Σ p : nz × nu, S p.1 p.2) (Σ p : nz × nu, S p.1 p.2) ℝ :=
  Matrix.of fun q q' ↦ if h : q.1 = q'.1 then A q.1.1 q.1.2 q.2 (h ▸ q'.2) else 0

lemma stackedNSStateMat_def {nz nu : Type*} [DecidableEq nz] [DecidableEq nu]
    {S : nz → nu → Type*} (A : ∀ i j, Matrix (S i j) (S i j) ℝ) : stackedNSStateMat A =
      Matrix.of fun q q' ↦ if h : q.1 = q'.1 then A q.1.1 q.1.2 q.2 (h ▸ q'.2) else 0 := rfl

/-- Stacked deterministic input matrix $B^d$ routing input $u_j$ into every $(i, j)$ channel. -/
def stackedNSInputMat {nz nu : Type*} [DecidableEq nu]
    {S : nz → nu → Type*} (B : ∀ i j, Matrix (S i j) (Fin 1) ℝ) :
    Matrix (Σ p : nz × nu, S p.1 p.2) nu ℝ :=
  Matrix.of fun q j ↦ if q.1.2 = j then B q.1.1 q.1.2 q.2 0 else 0

lemma stackedNSInputMat_def {nz nu : Type*} [DecidableEq nu]
    {S : nz → nu → Type*} (B : ∀ i j, Matrix (S i j) (Fin 1) ℝ) :
    stackedNSInputMat B = Matrix.of fun q j ↦ if q.1.2 = j then B q.1.1 q.1.2 q.2 0 else 0 := rfl

/-- Stacked deterministic output matrix $C^d$ summing channel outputs across $j \in n_u$. -/
def stackedNSOutputMat {nz nu : Type*} [DecidableEq nz]
    {S : nz → nu → Type*} (C : ∀ i j, Matrix (Fin 1) (S i j) ℝ) :
    Matrix nz (Σ p : nz × nu, S p.1 p.2) ℝ :=
  Matrix.of fun i q ↦ if i = q.1.1 then C q.1.1 q.1.2 0 q.2 else 0

lemma stackedNSOutputMat_def {nz nu : Type*} [DecidableEq nz]
    {S : nz → nu → Type*} (C : ∀ i j, Matrix (Fin 1) (S i j) ℝ) :
    stackedNSOutputMat C = Matrix.of fun i q ↦ if i = q.1.1 then C q.1.1 q.1.2 0 q.2 else 0 := rfl

/-- Stacked deterministic feedthrough matrix $D^d \in M_{n_z \times n_u}(\mathbb{R})$. -/
def stackedNSFeedthroughMat {nz nu : Type*}
    (D : ∀ _ : nz, ∀ _ : nu, Matrix (Fin 1) (Fin 1) ℝ) : Matrix nz nu ℝ :=
  Matrix.of fun i j ↦ D i j 0 0

lemma stackedNSFeedthroughMat_def {nz nu : Type*}
    (D : ∀ _ : nz, ∀ _ : nu, Matrix (Fin 1) (Fin 1) ℝ) :
    stackedNSFeedthroughMat D = Matrix.of fun i j ↦ D i j 0 0 := rfl

@[simp, grind =] lemma stackedNSFeedthroughMat_apply {nz nu : Type*}
    (D : ∀ _ : nz, ∀ _ : nu, Matrix (Fin 1) (Fin 1) ℝ) (i : nz) (j : nu) :
    stackedNSFeedthroughMat D i j = D i j 0 0 := rfl

/-- Componentwise decoupling of `stackedNSInputMat` matrix-vector multiplication. -/
theorem stackedNSInputMat_mulVec {nz nu : Type*} [Fintype nu] [DecidableEq nu]
    {S : nz → nu → Type*} (B : ∀ i j, Matrix (S i j) (Fin 1) ℝ) (u : nu → ℝ)
    (i : nz) (j : nu) (r : S i j) :
    (stackedNSInputMat B *ᵥ u) ⟨(i, j), r⟩ = (B i j *ᵥ fun _ : Fin 1 ↦ u j) r := by
  simp only [stackedNSInputMat_def, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton]
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hne; simp [Ne.symm hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

section StackedTrajectories
variable {nz nu : Type*} [Fintype nz] [DecidableEq nz] [Fintype nu] [DecidableEq nu]
  {S : nz → nu → Type*} [∀ i j, Fintype (S i j)]

/-- Componentwise decoupling of `stackedNSStateMat` matrix-vector multiplication. -/
theorem stackedNSStateMat_mulVec (A : ∀ i j, Matrix (S i j) (S i j) ℝ)
    (x : (Σ p : nz × nu, S p.1 p.2) → ℝ) (i : nz) (j : nu) (r : S i j) :
    (stackedNSStateMat A *ᵥ x) ⟨(i, j), r⟩ = (A i j *ᵥ fun s ↦ x ⟨(i, j), s⟩) r := by
  simp only [stackedNSStateMat_def, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sigma]
  rw [Finset.sum_eq_single (i, j)]
  · simp
  · intro q _ hne; simp [Ne.symm hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- **Channel-wise decoupling of `Matrix.controlTrajectory` for the stacked MIMO NS model**. -/
theorem controlTrajectory_stackedNS (A : ∀ i j, Matrix (S i j) (S i j) ℝ)
    (B : ∀ i j, Matrix (S i j) (Fin 1) ℝ) (x₀ : ∀ i j, S i j → ℝ) (u : ℕ → nu → ℝ)
    (k : ℕ) (i : nz) (j : nu) (r : S i j) :
    Matrix.controlTrajectory (stackedNSStateMat A) (stackedNSInputMat B)
        (fun q ↦ x₀ q.1.1 q.1.2 q.2) u k ⟨(i, j), r⟩ =
      Matrix.controlTrajectory (A i j) (B i j) (x₀ i j) (fun t _ ↦ u t j) k r := by
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    rw [Matrix.controlTrajectory_succ, Pi.add_apply, stackedNSStateMat_mulVec,
      stackedNSInputMat_mulVec, Matrix.controlTrajectory_succ, Pi.add_apply]
    rw [show (fun s ↦ Matrix.controlTrajectory (stackedNSStateMat A) (stackedNSInputMat B)
        (fun q ↦ x₀ q.1.1 q.1.2 q.2) u k ⟨(i, j), s⟩) =
        Matrix.controlTrajectory (A i j) (B i j) (x₀ i j) (fun t _ ↦ u t j) k from
      funext fun s ↦ ih s]

/-- **Stacked MIMO deterministic output superposition**: the $i$-th output equals
$\sum_{j \in n_u} z^d_{ij, k}$ at every step $k \in \mathbb{N}$. -/
theorem stackedNS_output_eq_sum (A : ∀ i j, Matrix (S i j) (S i j) ℝ)
    (B : ∀ i j, Matrix (S i j) (Fin 1) ℝ) (C : ∀ i j, Matrix (Fin 1) (S i j) ℝ)
    (D : ∀ _ : nz, ∀ _ : nu, Matrix (Fin 1) (Fin 1) ℝ)
    (x₀ : ∀ i j, S i j → ℝ) (u : ℕ → nu → ℝ) (k : ℕ) (i : nz) :
    (stackedNSOutputMat C *ᵥ
        Matrix.controlTrajectory (stackedNSStateMat A) (stackedNSInputMat B)
          (fun q ↦ x₀ q.1.1 q.1.2 q.2) u k +
      stackedNSFeedthroughMat D *ᵥ u k) i =
      ∑ j : nu, (C i j *ᵥ Matrix.controlTrajectory (A i j) (B i j) (x₀ i j) (fun t _ ↦ u t j) k +
        D i j *ᵥ fun _ ↦ u k j) 0 := by
  have hC : (stackedNSOutputMat C *ᵥ
      Matrix.controlTrajectory (stackedNSStateMat A) (stackedNSInputMat B)
        (fun q ↦ x₀ q.1.1 q.1.2 q.2) u k) i =
      ∑ j : nu,
        (C i j *ᵥ Matrix.controlTrajectory (A i j) (B i j) (x₀ i j) (fun t _ ↦ u t j) k) 0 := by
    simp only [stackedNSOutputMat_def, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fintype.sum_sigma, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [↓reduceIte, controlTrajectory_stackedNS]
    · intro i' _ hne; simp [Ne.symm hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hD : (stackedNSFeedthroughMat D *ᵥ u k) i = ∑ j : nu, (D i j *ᵥ fun _ ↦ u k j) 0 := by
    simp [Matrix.mulVec, dotProduct]
  rw [Pi.add_apply, hC, hD, ← Finset.sum_add_distrib]; rfl

end StackedTrajectories

end StackedMIMO

end Papers.arxiv_2407_18825
