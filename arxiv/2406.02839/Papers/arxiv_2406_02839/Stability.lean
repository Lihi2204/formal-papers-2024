

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sun-Beom Kwon, Arun Prakash, "Scalar
   auxiliary variable (SAV) stabilization of implicit-explicit (IMEX) time integration schemes
   for nonlinear structural dynamics", arXiv:2406.02839, https://arxiv.org/abs/2406.02839, DOI:
   https://doi.org/10.1002/nme.7660. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2406_02839.Scheme
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Linear and Nonlinear Unconditional Energy Stability of IMEX-BDF$k$-SAV Schemes

Unconditional energy stability theorems, Cholesky-factor dissipation bounds, discrete Grönwall
estimates, temporal-locking recovery stability, and a concrete multi-DOF coupled damped nonlinear
oscillator witness for Kwon and Prakash (2024), *Scalar auxiliary variable (SAV) stabilization of
implicit-explicit (IMEX) time integration schemes for nonlinear structural dynamics*
(`ch-4thObjective-2SAV.tex`, Sections 2.2--2.4 and Algorithm 1).

## Main declarations

* **Algebraic and polynomial SAV scaling inequalities**:
  `Papers.arxiv_2406_02839.four_mul_psi_mul_pseudoEnergy_div_sq_le_one`,
  `Papers.arxiv_2406_02839.norm_mul_norm_div_half_sq_add_two_dt_sq_le`,
  `Papers.arxiv_2406_02839.eval_savScalePoly`,
  `Papers.arxiv_2406_02839.abs_eval_savScalePoly_le`,
  `Papers.arxiv_2406_02839.savRatio_mem_Icc`,
  `Papers.arxiv_2406_02839.abs_savScale_le_div_savScalar`,
  `Papers.arxiv_2406_02839.pseudoEnergy_savScale_smul_le`.
* **Linear unconditional energy stability (Theorem 2.1)**:
  `Papers.arxiv_2406_02839.savNext_pos_linear`,
  `Papers.arxiv_2406_02839.savNext_le_self_linear`,
  `Papers.arxiv_2406_02839.imexBdfSavPhi_pos_linear`,
  `Papers.arxiv_2406_02839.imexBdfSavPhi_succ_le_linear`,
  `Papers.arxiv_2406_02839.imexBdfSavPhi_antitone_linear`,
  `Papers.arxiv_2406_02839.exists_pseudoEnergy_bound_linear_all`,
  `Papers.arxiv_2406_02839.exists_pseudoEnergy_bound_linear`.
* **Cholesky bridge, nonlinear stability (Theorem 2.2), and Algorithm 1 recovery stability**:
  `Papers.arxiv_2406_02839.choleskyFactorOfPosDef`,
  `Papers.arxiv_2406_02839.choleskyFactorOfPosDef_mul_transpose`,
  `Papers.arxiv_2406_02839.isUnit_choleskyFactorOfPosDef`,
  `Papers.arxiv_2406_02839.inner_toEuclideanLin_eq_norm_cholesky_transpose_sq`,
  `Papers.arxiv_2406_02839.inner_eq_inner_cholesky_transpose_inv`,
  `Papers.arxiv_2406_02839.norm_cholesky_inv_sq_eq_inner_inv`,
  `Papers.arxiv_2406_02839.savTheta_div_savScalar_ge_neg_inv_two_dt`,
  `Papers.arxiv_2406_02839.abs_savTheta_div_savScalar_le_inv_two_dt_zero_damping`,
  `Papers.arxiv_2406_02839.not_forall_abs_savTheta_div_savScalar_le_inv_two_dt`,
  `Papers.arxiv_2406_02839.imexBdfSavPhi_pos_nonlinear`,
  `Papers.arxiv_2406_02839.imexBdfSavPhi_succ_le_two_mul`,
  `Papers.arxiv_2406_02839.imexBdfSavPhi_succ_le_zero_add_half_sum`,
  `Papers.arxiv_2406_02839.imexBdfSavPhi_le_two_pow_mul`,
  `Papers.arxiv_2406_02839.exists_pseudoEnergy_bound_nonlinear`,
  `Papers.arxiv_2406_02839.imexBdfSavAlgPhi_pos_nonlinear`,
  `Papers.arxiv_2406_02839.exists_pseudoEnergy_bound_alg_nonlinear`.
* **Coupled 2-DOF damped nonlinear structural dynamics witness**:
  `Papers.arxiv_2406_02839.coupledBenchmarkMass`,
  `Papers.arxiv_2406_02839.coupledBenchmarkDamping`,
  `Papers.arxiv_2406_02839.coupledBenchmarkStiffness`,
  `Papers.arxiv_2406_02839.coupledBenchmarkNL`,
  `Papers.arxiv_2406_02839.coupledBenchmarkMass_posDef`,
  `Papers.arxiv_2406_02839.coupledBenchmarkDamping_posSemidef`,
  `Papers.arxiv_2406_02839.coupledBenchmarkStiffness_posDef`,
  `Papers.arxiv_2406_02839.coupledBenchmarkNL_cholesky_bound`,
  `Papers.arxiv_2406_02839.exists_coupledBenchmark_pseudoEnergy_bound`.

## Source correspondence

* `ch-4thObjective-2SAV.tex`:
  - `\label{eqn:4thIdentity1}`, `\label{eqn:4thxi2}`, `\label{eqn:4thPfunction}`,
    `\label{eqn:4thProof1_eta}`, and `\label{eqn:4thPsinextstep}`:
    `four_mul_psi_mul_pseudoEnergy_div_sq_le_one`, `eval_savScalePoly`,
    `abs_eval_savScalePoly_le`, `savRatio_mem_Icc`, `abs_savScale_le_div_savScalar`,
    `pseudoEnergy_savScale_smul_le`.
  - `\label{eqn:4thIdentity2}`: `norm_mul_norm_div_half_sq_add_two_dt_sq_le`.
  - `\label{theorem:4th1}`, `\label{eqn:4thLTheorem1}`, and `\label{eqn:4thLTheorem2}`:
    `savNext_pos_linear`, `savNext_le_self_linear`, `imexBdfSavPhi_pos_linear`,
    `imexBdfSavPhi_succ_le_linear`, `imexBdfSavPhi_antitone_linear`,
    `exists_pseudoEnergy_bound_linear_all`, `exists_pseudoEnergy_bound_linear`.
  - `\label{theorem:4th2}`, `\label{eqn:4thNLforceEnum}`, `\label{eqn:4thNLforceEden}`,
    `\label{eqn:4thNLforceE}`, `\label{eqn:4thPhiRelation}`, `\label{eqn:4thZetaNL}`,
    `\label{eqn:4thPfunctionNL}`, `\label{eqn:4thProof2_eta}`, and `\label{eqn:4thNLTheorem2}`:
    `choleskyFactorOfPosDef`, `choleskyFactorOfPosDef_def`,
    `choleskyFactorOfPosDef_mul_transpose`, `isUnit_choleskyFactorOfPosDef`,
    `inner_toEuclideanLin_eq_norm_cholesky_transpose_sq`,
    `inner_eq_inner_cholesky_transpose_inv`, `norm_cholesky_inv_sq_eq_inner_inv`,
    `savTheta_div_savScalar_ge_neg_inv_two_dt`,
    `abs_savTheta_div_savScalar_le_inv_two_dt_zero_damping`,
    `not_forall_abs_savTheta_div_savScalar_le_inv_two_dt`,
    `savNext_pos_nonlinear`, `savNext_le_two_mul_nonlinear`,
    `imexBdfSavPhi_pos_nonlinear`, `imexBdfSavPhi_succ_le_two_mul`,
    `imexBdfSavPhi_succ_le_zero_add_half_sum`, `imexBdfSavPhi_le_two_pow_mul`,
    `exists_pseudoEnergy_bound_nonlinear`.
  - `\label{alg:4thProcedure}` and `\label{eqn:4thRecoverning}`:
    `imexBdfSavAlgPhi_pos_nonlinear`, `exists_pseudoEnergy_bound_alg_nonlinear`.
  - `\label{eqn:4thGDE}` and `\label{theorem:4th2}` (coupled 2-DOF witness):
    `coupledBenchmarkMass`, `coupledBenchmarkMass_def`, `coupledBenchmarkDamping`,
    `coupledBenchmarkDamping_def`, `coupledBenchmarkStiffness`, `coupledBenchmarkStiffness_def`,
    `coupledBenchmarkNL`, `coupledBenchmarkNL_def`, `coupledBenchmarkMass_posDef`,
    `coupledBenchmarkDamping_posSemidef`, `coupledBenchmarkStiffness_posDef`,
    `coupledBenchmarkNL_cholesky_bound`, `exists_coupledBenchmark_pseudoEnergy_bound`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2406_02839

/-! ### 1. Algebraic Identities and Polynomial SAV Scaling Bounds -/

/-- Elementary AM-GM ratio bound `(4 * ψ * Ψ) / (Ψ + ψ)^2 ≤ 1` obtained from `(Ψ - ψ)^2 ≥ 0`
for `0 ≤ Ψ` and `0 < ψ`. -/
lemma four_mul_psi_mul_pseudoEnergy_div_sq_le_one {Ψ ψ : ℝ} (hΨ : 0 ≤ Ψ) (hψ : 0 < ψ) :
    (4 * ψ * Ψ) / (Ψ + ψ) ^ 2 ≤ 1 := by
  rw [div_le_one (sq_pos_of_pos (add_pos_of_nonneg_of_pos hΨ hψ))]
  nlinarith [sq_nonneg (Ψ - ψ)]

/-- Elementary weighted Cauchy-Schwarz ratio bound
`(a * b) / ((1/2) * a^2 + 2 * Δt^2 * b^2) ≤ 1 / (2 * Δt)` for `0 < Δt` and `a, b : ℝ`,
obtained from `(a - 2 * Δt * b)^2 ≥ 0`. -/
lemma norm_mul_norm_div_half_sq_add_two_dt_sq_le {Δt : ℝ} (hΔt : 0 < Δt) (a b : ℝ) :
    (a * b) / ((1 / 2 : ℝ) * a ^ 2 + 2 * Δt ^ 2 * b ^ 2) ≤ 1 / (2 * Δt) := by
  set D : ℝ := (1 / 2 : ℝ) * a ^ 2 + 2 * Δt ^ 2 * b ^ 2
  have hD_nonneg : 0 ≤ D := by positivity
  rcases eq_or_lt_of_le hD_nonneg with hD0 | hD_pos
  · rw [← hD0, div_zero]
    exact div_nonneg zero_le_one (mul_pos zero_lt_two hΔt).le
  · rw [div_le_div_iff₀ hD_pos (mul_pos zero_lt_two hΔt)]
    have hsq : 0 ≤ (1 / 2 : ℝ) * (a - 2 * Δt * b) ^ 2 := by positivity
    dsimp only [D]
    linarith

/-- Pointwise evaluation `(savScalePoly k).eval Ξ = ∑ j ∈ range (betaParam k), (1 - Ξ)^j`. -/
lemma eval_savScalePoly (k : ℕ) (Ξ : ℝ) :
    (savScalePoly k).eval Ξ = ∑ j ∈ Finset.range (betaParam k), (1 - Ξ) ^ j := by
  rw [savScalePoly_def]
  induction betaParam k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Polynomial.eval_add, ih,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]

/-- Explicit upper bound `|(savScalePoly k).eval Ξ| ≤ β^{(k)} * (1 + R)^{β^{(k)}}` for
`0 ≤ Ξ ≤ R`. -/
lemma abs_eval_savScalePoly_le (k : ℕ) {Ξ R : ℝ} (hΞ0 : 0 ≤ Ξ) (hΞR : Ξ ≤ R) :
    |(savScalePoly k).eval Ξ| ≤ (betaParam k : ℝ) * (1 + R) ^ betaParam k := by
  have h1R : 1 ≤ 1 + R := by linarith
  have habs : |1 - Ξ| ≤ 1 + R := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [eval_savScalePoly]
  calc
    |∑ j ∈ Finset.range (betaParam k), (1 - Ξ) ^ j|
      ≤ ∑ j ∈ Finset.range (betaParam k), |(1 - Ξ) ^ j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.range (betaParam k), (1 + R) ^ betaParam k := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) habs j).trans
        (pow_le_pow_right₀ h1R (Nat.le_of_lt (Finset.mem_range.mp hj)))
    _ = (betaParam k : ℝ) * (1 + R) ^ betaParam k := by simp

/-- Whenever `0 ≤ ΦNext ≤ B` and `0 < ψ`, the SAV ratio `savRatio M K ψ uIM vIM ΦNext` lies in
the compact interval `[0, B / ψ]`. -/
lemma savRatio_mem_Icc {d : ℕ} {M K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (hK : K.PosSemidef) {ψ ΦNext B : ℝ}
    (hψ : 0 < ψ) (hΦ0 : 0 ≤ ΦNext) (hΦB : ΦNext ≤ B)
    (uIM vIM : EuclideanSpace ℝ (Fin d)) :
    savRatio M K ψ uIM vIM ΦNext ∈ Set.Icc 0 (B / ψ) := by
  refine ⟨savRatio_nonneg hM hK hψ hΦ0 uIM vIM, ?_⟩
  rw [savRatio_def, ← savScalar_def]
  calc
    ΦNext / savScalar M K ψ uIM vIM ≤ ΦNext / ψ :=
      div_le_div_of_nonneg_left hΦ0 hψ (le_savScalar hM hK ψ uIM vIM)
    _ ≤ B / ψ := div_le_div_of_nonneg_right hΦB hψ.le

/-- Pointwise bound on `|savScale k Ξ|` inversely proportional to `Ψ[uIM, vIM] + ψ` whenever
`0 ≤ ΦNext ≤ B`. -/
lemma abs_savScale_le_div_savScalar {d : ℕ} {M K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (hK : K.PosSemidef) {ψ ΦNext B : ℝ}
    (hψ : 0 < ψ) (hΦ0 : 0 ≤ ΦNext) (hΦB : ΦNext ≤ B) (k : ℕ)
    (uIM vIM : EuclideanSpace ℝ (Fin d)) :
    |savScale k (savRatio M K ψ uIM vIM ΦNext)| ≤
      (2 * Real.sqrt ψ * ((B / (2 * Real.sqrt ψ)) * (betaParam k : ℝ) *
        (1 + B / ψ) ^ betaParam k)) / (pseudoEnergy M K uIM vIM + ψ) := by
  set Ξ := savRatio M K ψ uIM vIM ΦNext
  have hmem := savRatio_mem_Icc hM hK hψ hΦ0 hΦB uIM vIM
  have hDen : 0 < pseudoEnergy M K uIM vIM + ψ := by
    rw [← savScalar_def]; exact savScalar_pos hM hK hψ uIM vIM
  have hΞ_le : Ξ ≤ B / (pseudoEnergy M K uIM vIM + ψ) := by
    dsimp only [Ξ]; rw [savRatio_def]; exact div_le_div_of_nonneg_right hΦB hDen.le
  have hpoly := abs_eval_savScalePoly_le k hmem.1 hmem.2
  have hsqrt_ne : 2 * Real.sqrt ψ ≠ 0 := mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hψ).ne'
  rw [savScale_eq_mul_eval_savScalePoly, abs_mul, abs_of_nonneg hmem.1]
  calc
    Ξ * |(savScalePoly k).eval Ξ|
      ≤ (B / (pseudoEnergy M K uIM vIM + ψ)) *
          ((betaParam k : ℝ) * (1 + B / ψ) ^ betaParam k) :=
        mul_le_mul hΞ_le hpoly (abs_nonneg _) (div_nonneg (hΦ0.trans hΦB) hDen.le)
    _ = (2 * Real.sqrt ψ * ((B / (2 * Real.sqrt ψ)) * (betaParam k : ℝ) *
          (1 + B / ψ) ^ betaParam k)) / (pseudoEnergy M K uIM vIM + ψ) := by
        field_simp [hsqrt_ne, hDen.ne']

/-- Single-step SAV stabilization energy bound: whenever `0 ≤ ΦNext ≤ B`, the scaled state
`(Υ • uIM, Υ • vIM)` satisfies an explicit `uIM, vIM`-independent pseudo-energy bound. -/
lemma pseudoEnergy_savScale_smul_le {d : ℕ} {M K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (hK : K.PosSemidef) {ψ ΦNext B : ℝ}
    (hψ : 0 < ψ) (hΦ0 : 0 ≤ ΦNext) (hΦB : ΦNext ≤ B) (k : ℕ)
    (uIM vIM : EuclideanSpace ℝ (Fin d)) :
    pseudoEnergy M K
      (savScale k (savRatio M K ψ uIM vIM ΦNext) • uIM)
      (savScale k (savRatio M K ψ uIM vIM ΦNext) • vIM) ≤
      ((B / (2 * Real.sqrt ψ)) * (betaParam k : ℝ) * (1 + B / ψ) ^ betaParam k) ^ 2 := by
  set Υ := savScale k (savRatio M K ψ uIM vIM ΦNext)
  set W := (B / (2 * Real.sqrt ψ)) * (betaParam k : ℝ) * (1 + B / ψ) ^ betaParam k
  set ΨIM := pseudoEnergy M K uIM vIM
  have hΨIM : 0 ≤ ΨIM := pseudoEnergy_nonneg hM hK uIM vIM
  have hB : 0 ≤ B := hΦ0.trans hΦB
  have hW_nonneg : 0 ≤ W := by positivity
  have hΥ : |Υ| ≤ (2 * Real.sqrt ψ * W) / (ΨIM + ψ) :=
    abs_savScale_le_div_savScalar hM hK hψ hΦ0 hΦB k uIM vIM
  have hΥ_sq : Υ ^ 2 ≤ ((2 * Real.sqrt ψ * W) / (ΨIM + ψ)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg Υ) hΥ 2
  have hsq_eq : ((2 * Real.sqrt ψ * W) / (ΨIM + ψ)) ^ 2 * ΨIM =
      W ^ 2 * ((4 * ψ * ΨIM) / (ΨIM + ψ) ^ 2) := by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hψ.le]
    ring
  rw [pseudoEnergy_smul]
  calc
    Υ ^ 2 * ΨIM ≤ ((2 * Real.sqrt ψ * W) / (ΨIM + ψ)) ^ 2 * ΨIM :=
      mul_le_mul_of_nonneg_right hΥ_sq hΨIM
    _ = W ^ 2 * ((4 * ψ * ΨIM) / (ΨIM + ψ) ^ 2) := hsq_eq
    _ ≤ W ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left (four_mul_psi_mul_pseudoEnergy_div_sq_le_one hΨIM hψ)
        (sq_nonneg W)
    _ = W ^ 2 := mul_one _

/-! ### 2. Theorem 2.1: Linear Unconditional Energy Stability -/

private lemma one_le_savStep_linear {d : ℕ} {M C K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (hC : C.PosSemidef) (hK : K.PosSemidef) {ψ Δt : ℝ}
    (hψ : 0 < ψ) (hΔt : 0 < Δt) (uIM vIM : EuclideanSpace ℝ (Fin d)) :
    1 ≤ 1 + Δt * (savTheta C 0 0 uIM vIM / (pseudoEnergy M K uIM vIM + ψ)) := by
  have hDen : 0 < pseudoEnergy M K uIM vIM + ψ := by
    rw [← savScalar_def]; exact savScalar_pos hM hK hψ uIM vIM
  have hnonneg := mul_nonneg hΔt.le (div_nonneg (savTheta_nonneg_linear hC uIM vIM) hDen.le)
  linarith

/-- Strict positivity of `savNext` in unforced linear structural dynamics whenever `0 < Φn`. -/
lemma savNext_pos_linear {d : ℕ} {M C K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (hC : C.PosSemidef) (hK : K.PosSemidef)
    {ψ Δt Φn : ℝ} (hψ : 0 < ψ) (hΔt : 0 < Δt) (hΦ : 0 < Φn)
    (uIM vIM : EuclideanSpace ℝ (Fin d)) :
    0 < savNext M C K 0 0 ψ Δt uIM vIM Φn := by
  rw [savNext_def]
  exact div_pos hΦ (lt_of_lt_of_le zero_lt_one (one_le_savStep_linear hM hC hK hψ hΔt uIM vIM))

/-- Single-step monotonicity `savNext ≤ Φn` in unforced linear structural dynamics when
`0 ≤ Φn`. -/
lemma savNext_le_self_linear {d : ℕ} {M C K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (hC : C.PosSemidef) (hK : K.PosSemidef)
    {ψ Δt Φn : ℝ} (hψ : 0 < ψ) (hΔt : 0 < Δt) (hΦ : 0 ≤ Φn)
    (uIM vIM : EuclideanSpace ℝ (Fin d)) :
    savNext M C K 0 0 ψ Δt uIM vIM Φn ≤ Φn := by
  rw [savNext_def]
  exact div_le_self hΦ (one_le_savStep_linear hM hC hK hψ hΔt uIM vIM)

/-- Every SAV iterate `Φ_n` of the unforced linear IMEX-BDF`k`-SAV scheme is strictly positive. -/
lemma imexBdfSavPhi_pos_linear {d : ℕ} {M C K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (hC : C.PosSemidef) (hK : K.PosSemidef)
    {ψ Δt : ℝ} (hψ : 0 < ψ) (hΔt : 0 < Δt) (k : ℕ)
    (uInit vInit : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    0 < imexBdfSavPhi M C K 0 0 ψ Δt k uInit vInit n := by
  induction n with
  | zero =>
    rw [imexBdfSavPhi_zero]
    exact savScalar_pos hM hK hψ (uInit 0) (vInit 0)
  | succ m ih =>
    rw [imexBdfSavPhi_succ, Pi.zero_apply, imexBdfSavStep_snd_snd]
    exact savNext_pos_linear hM hC hK hψ hΔt ih _ _

/-- One-step SAV monotonicity `Φ_{n+1} ≤ Φ_n` for unforced linear structural dynamics under
positive-definite `M`, positive semi-definite `C` and `K`, `0 < ψ`, and `0 < Δt`. -/
theorem imexBdfSavPhi_succ_le_linear {d : ℕ} {M C K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (hC : C.PosSemidef) (hK : K.PosSemidef)
    {ψ Δt : ℝ} (hψ : 0 < ψ) (hΔt : 0 < Δt) (k : ℕ)
    (uInit vInit : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    imexBdfSavPhi M C K 0 0 ψ Δt k uInit vInit (n + 1) ≤
      imexBdfSavPhi M C K 0 0 ψ Δt k uInit vInit n := by
  have hΦ : 0 ≤ imexBdfSavPhi M C K 0 0 ψ Δt k uInit vInit n :=
    (imexBdfSavPhi_pos_linear hM.posSemidef hC hK hψ hΔt k uInit vInit n).le
  rw [imexBdfSavPhi_succ, Pi.zero_apply, imexBdfSavStep_snd_snd]
  exact savNext_le_self_linear hM.posSemidef hC hK hψ hΔt hΦ _ _

/-- Monotonic nonincrease (`Antitone`) of the SAV trajectory `n ↦ Φ_n` for unforced linear
structural dynamics under positive-definite `M`, positive semi-definite `C` and `K`, `0 < ψ`, and
`0 < Δt`. -/
theorem imexBdfSavPhi_antitone_linear {d : ℕ} {M C K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (hC : C.PosSemidef) (hK : K.PosSemidef)
    {ψ Δt : ℝ} (hψ : 0 < ψ) (hΔt : 0 < Δt) (k : ℕ)
    (uInit vInit : ℕ → EuclideanSpace ℝ (Fin d)) :
    Antitone (imexBdfSavPhi M C K 0 0 ψ Δt k uInit vInit) :=
  antitone_nat_of_succ_le (imexBdfSavPhi_succ_le_linear hM hC hK hψ hΔt k uInit vInit)

/-- Infinite-horizon uniform pseudo-energy bound `Ψ[u_n, v_n] ≤ Uk^2` for all `n : ℕ` in unforced
linear structural dynamics. -/
theorem exists_pseudoEnergy_bound_linear_all {d : ℕ} {M C K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (hC : C.PosSemidef) (hK : K.PosSemidef)
    {ψ Δt : ℝ} (hψ : 0 < ψ) (hΔt : 0 < Δt) (k : ℕ)
    (uInit vInit : ℕ → EuclideanSpace ℝ (Fin d)) :
    ∃ Uk > 0, ∀ n : ℕ,
      pseudoEnergy M K
        (imexBdfSavDisp M C K 0 0 ψ Δt k uInit vInit n)
        (imexBdfSavVel M C K 0 0 ψ Δt k uInit vInit n) ≤ Uk ^ 2 := by
  set Φ0 := imexBdfSavPhi M C K 0 0 ψ Δt k uInit vInit 0
  have hΦ0_pos : 0 < Φ0 := imexBdfSavPhi_pos_linear hM.posSemidef hC hK hψ hΔt k uInit vInit 0
  set W := (Φ0 / (2 * Real.sqrt ψ)) * (betaParam k : ℝ) * (1 + Φ0 / ψ) ^ betaParam k
  have hW_nonneg : 0 ≤ W := by positivity
  set Uk := W + Real.sqrt Φ0 + 1
  have hUk_pos : 0 < Uk := by
    have hsqrt : 0 ≤ Real.sqrt Φ0 := Real.sqrt_nonneg Φ0
    linarith
  refine ⟨Uk, hUk_pos, fun n ↦ ?_⟩
  rcases n with _ | m
  · rw [imexBdfSavDisp_zero, imexBdfSavVel_zero]
    have hΨ0 : pseudoEnergy M K (uInit 0) (vInit 0) ≤ Φ0 := by
      have h0 : Φ0 = pseudoEnergy M K (uInit 0) (vInit 0) + ψ := by
        dsimp only [Φ0]; rw [imexBdfSavPhi_zero, savScalar_def]
      linarith
    have hsq : Φ0 ≤ Uk ^ 2 := by
      rw [← Real.sq_sqrt hΦ0_pos.le]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg Φ0) (by linarith : Real.sqrt Φ0 ≤ Uk) 2
    exact hΨ0.trans hsq
  · set s := imexBdfSavState M C K 0 0 ψ Δt k uInit vInit m
    have hΦ_pos := imexBdfSavPhi_pos_linear hM.posSemidef hC hK hψ hΔt k uInit vInit (m + 1)
    have hΦ_le : imexBdfSavPhi M C K 0 0 ψ Δt k uInit vInit (m + 1) ≤ Φ0 :=
      imexBdfSavPhi_antitone_linear hM hC hK hψ hΔt k uInit vInit (Nat.zero_le (m + 1))
    have hstep_eq : savNext M C K 0 0 ψ Δt
        (imexImplicitDisp M C K 0 0 k Δt (fun j : Fin k ↦ s.1 j) (fun j : Fin k ↦ s.2.1 j))
        (imexImplicitVel M C K 0 0 k Δt (fun j : Fin k ↦ s.1 j) (fun j : Fin k ↦ s.2.1 j))
        (imexBdfSavPhi M C K 0 0 ψ Δt k uInit vInit m) =
        imexBdfSavPhi M C K 0 0 ψ Δt k uInit vInit (m + 1) := by
      rw [imexBdfSavPhi_succ, Pi.zero_apply, imexBdfSavStep_snd_snd]
    rw [imexBdfSavDisp_succ, imexBdfSavVel_succ, Pi.zero_apply, imexBdfSavStep_fst,
      imexBdfSavStep_snd_fst, hstep_eq]
    have hW2 : W ^ 2 ≤ Uk ^ 2 :=
      pow_le_pow_left₀ hW_nonneg (by linarith [Real.sqrt_nonneg Φ0] : W ≤ Uk) 2
    exact (pseudoEnergy_savScale_smul_le hM.posSemidef hK hψ hΦ_pos.le hΦ_le k _ _).trans hW2

/-- Unconditional linear pseudo-energy stability of the IMEX-BDF`k`-SAV scheme: for unforced linear
structural dynamics with positive-definite `M`, positive semi-definite `C` and `K`, `0 < ψ`, and
`0 < Δt`, there exists `Uk > 0` such that `Ψ[u_n, v_n] ≤ Uk^2` for all `n` with `n ≤ T / Δt`. -/
theorem exists_pseudoEnergy_bound_linear {d : ℕ} {M C K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (hC : C.PosSemidef) (hK : K.PosSemidef)
    {ψ Δt : ℝ} (hψ : 0 < ψ) (hΔt : 0 < Δt) (T : ℝ) (k : ℕ)
    (uInit vInit : ℕ → EuclideanSpace ℝ (Fin d)) :
    ∃ Uk > 0, ∀ n : ℕ, (n : ℝ) ≤ T / Δt →
      pseudoEnergy M K
        (imexBdfSavDisp M C K 0 0 ψ Δt k uInit vInit n)
        (imexBdfSavVel M C K 0 0 ψ Δt k uInit vInit n) ≤ Uk ^ 2 := by
  obtain ⟨Uk, hUk, hbound⟩ :=
    exists_pseudoEnergy_bound_linear_all hM hC hK hψ hΔt k uInit vInit
  exact ⟨Uk, hUk, fun n _ ↦ hbound n⟩

/-! ### 3. Cholesky Bridge, Theorem 2.2 (Nonlinear Stability), and Recovery Stability -/

private lemma toEuclideanLin_mul_apply {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) = Matrix.toEuclideanLin (A * B) x := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← LinearMap.comp_apply, ← Matrix.toLin_mul]

private lemma toEuclideanLin_one_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ) x = x := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one, LinearMap.id_apply]

private lemma inner_toEuclideanLin_transpose {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ u (Matrix.toEuclideanLin A v) = inner ℝ (Matrix.toEuclideanLin Aᵀ u) v := by
  have h1 : inner ℝ u (Matrix.toEuclideanLin A v) = dotProduct u.ofLp (A.mulVec v.ofLp) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have h2 : inner ℝ (Matrix.toEuclideanLin Aᵀ u) v = dotProduct (Aᵀ.mulVec u.ofLp) v.ofLp := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [h1, h2, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

/-- Lower-triangular Cholesky factor `L` of a symmetric positive-definite real matrix `M`,
satisfying `L * Lᵀ = M` (`TauCeti.cholesky`). -/
noncomputable def choleskyFactorOfPosDef {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) : Matrix (Fin d) (Fin d) ℝ :=
  (TauCeti.cholesky ⟨⟨M, Matrix.isHermitian_iff_isSelfAdjoint.mp hM.1⟩, hM⟩).1

/-- Definitional unfolding of `choleskyFactorOfPosDef`. -/
lemma choleskyFactorOfPosDef_def {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) :
    choleskyFactorOfPosDef hM =
      (TauCeti.cholesky ⟨⟨M, Matrix.isHermitian_iff_isSelfAdjoint.mp hM.1⟩, hM⟩).1 := rfl

/-- Cholesky reconstruction identity `L * Lᵀ = M` for `L = choleskyFactorOfPosDef hM`. -/
@[simp, grind =]
lemma choleskyFactorOfPosDef_mul_transpose {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) :
    choleskyFactorOfPosDef hM * (choleskyFactorOfPosDef hM)ᵀ = M := by
  rw [choleskyFactorOfPosDef_def]
  exact TauCeti.cholesky_mul_transpose ⟨⟨M, Matrix.isHermitian_iff_isSelfAdjoint.mp hM.1⟩, hM⟩

/-- Nonsingularity (`IsUnit`) of the Cholesky factor `choleskyFactorOfPosDef hM`. -/
lemma isUnit_choleskyFactorOfPosDef {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) :
    IsUnit (choleskyFactorOfPosDef hM) := by
  rw [choleskyFactorOfPosDef_def, ← Matrix.vecMul_injective_iff_isUnit]
  exact (TauCeti.cholesky
    ⟨⟨M, Matrix.isHermitian_iff_isSelfAdjoint.mp hM.1⟩, hM⟩).vecMul_injective

/-- Cholesky quadratic-form identity `v^T M v = ‖Lᵀ v‖^2` for `L = choleskyFactorOfPosDef hM`. -/
lemma inner_toEuclideanLin_eq_norm_cholesky_transpose_sq {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ v (Matrix.toEuclideanLin M v) =
      ‖Matrix.toEuclideanLin (choleskyFactorOfPosDef hM)ᵀ v‖ ^ 2 := by
  calc
    inner ℝ v (Matrix.toEuclideanLin M v)
      = inner ℝ v (Matrix.toEuclideanLin
          (choleskyFactorOfPosDef hM * (choleskyFactorOfPosDef hM)ᵀ) v) := by
        rw [choleskyFactorOfPosDef_mul_transpose]
    _ = inner ℝ v (Matrix.toEuclideanLin (choleskyFactorOfPosDef hM)
          (Matrix.toEuclideanLin (choleskyFactorOfPosDef hM)ᵀ v)) := by
        rw [toEuclideanLin_mul_apply]
    _ = inner ℝ (Matrix.toEuclideanLin (choleskyFactorOfPosDef hM)ᵀ v)
          (Matrix.toEuclideanLin (choleskyFactorOfPosDef hM)ᵀ v) :=
        inner_toEuclideanLin_transpose _ _ _
    _ = ‖Matrix.toEuclideanLin (choleskyFactorOfPosDef hM)ᵀ v‖ ^ 2 :=
        real_inner_self_eq_norm_sq _

/-- Cholesky inner-product duality `v^T w = (Lᵀ v)^T (L⁻¹ w)` for
`L = choleskyFactorOfPosDef hM`. -/
lemma inner_eq_inner_cholesky_transpose_inv {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (v w : EuclideanSpace ℝ (Fin d)) :
    inner ℝ v w =
      inner ℝ (Matrix.toEuclideanLin (choleskyFactorOfPosDef hM)ᵀ v)
        (Matrix.toEuclideanLin (choleskyFactorOfPosDef hM)⁻¹ w) := by
  have hdet : IsUnit (choleskyFactorOfPosDef hM).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_choleskyFactorOfPosDef hM)
  calc
    inner ℝ v w = inner ℝ v (Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ) w) := by
      rw [toEuclideanLin_one_apply]
    _ = inner ℝ v (Matrix.toEuclideanLin
          (choleskyFactorOfPosDef hM * (choleskyFactorOfPosDef hM)⁻¹) w) := by
      rw [Matrix.mul_nonsing_inv _ hdet]
    _ = inner ℝ v (Matrix.toEuclideanLin (choleskyFactorOfPosDef hM)
          (Matrix.toEuclideanLin (choleskyFactorOfPosDef hM)⁻¹ w)) := by
      rw [toEuclideanLin_mul_apply]
    _ = inner ℝ (Matrix.toEuclideanLin (choleskyFactorOfPosDef hM)ᵀ v)
          (Matrix.toEuclideanLin (choleskyFactorOfPosDef hM)⁻¹ w) :=
      inner_toEuclideanLin_transpose _ _ _

/-- Inverse Cholesky norm identity `‖L⁻¹ z‖^2 = z^T M⁻¹ z` eliminating explicit triangular
inversion when verifying `2 * Δt^2 * ‖L⁻¹ fNL‖^2 ≤ ψ`. -/
lemma norm_cholesky_inv_sq_eq_inner_inv {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (z : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.toEuclideanLin (choleskyFactorOfPosDef hM)⁻¹ z‖ ^ 2 =
      inner ℝ z (Matrix.toEuclideanLin M⁻¹ z) := by
  set L := choleskyFactorOfPosDef hM
  have hLdet : IsUnit L.det :=
    (Matrix.isUnit_iff_isUnit_det L).mp (isUnit_choleskyFactorOfPosDef hM)
  have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  set x := Matrix.toEuclideanLin M⁻¹ z
  have hMx : Matrix.toEuclideanLin M x = z := by
    rw [toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv M hMdet, toEuclideanLin_one_apply]
  have hLz : Matrix.toEuclideanLin L⁻¹ z = Matrix.toEuclideanLin Lᵀ x := by
    calc
      Matrix.toEuclideanLin L⁻¹ z
        = Matrix.toEuclideanLin L⁻¹ (Matrix.toEuclideanLin M x) := by rw [hMx]
      _ = Matrix.toEuclideanLin L⁻¹ (Matrix.toEuclideanLin (L * Lᵀ) x) := by
          rw [choleskyFactorOfPosDef_mul_transpose]
      _ = Matrix.toEuclideanLin L⁻¹ (Matrix.toEuclideanLin L (Matrix.toEuclideanLin Lᵀ x)) := by
          rw [← toEuclideanLin_mul_apply]
      _ = Matrix.toEuclideanLin (L⁻¹ * L) (Matrix.toEuclideanLin Lᵀ x) := by
          rw [toEuclideanLin_mul_apply]
      _ = Matrix.toEuclideanLin Lᵀ x := by
          rw [Matrix.nonsing_inv_mul L hLdet, toEuclideanLin_one_apply]
  rw [hLz, ← inner_toEuclideanLin_eq_norm_cholesky_transpose_sq hM x, hMx, real_inner_comm]

/-- One-sided Cholesky dissipation-to-SAV ratio lower bound
`-(1 / (2 * Δt)) ≤ Θ[u, v] / (Ψ[u, v] + ψ)` for unforced nonlinear structural dynamics with
positive semi-definite damping `C`. -/
lemma savTheta_div_savScalar_ge_neg_inv_two_dt {d : ℕ} {M C K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (hC : C.PosSemidef) (hK : K.PosSemidef)
    {fNL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ψ Δt : ℝ} (hψ : 0 < ψ) (hΔt : 0 < Δt)
    (hfNL : ∀ u v,
      2 * Δt ^ 2 * ‖Matrix.toEuclideanLin (choleskyFactorOfPosDef hM)⁻¹ (fNL u v)‖ ^ 2 ≤ ψ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    -(1 / (2 * Δt)) ≤ savTheta C fNL 0 u v / (pseudoEnergy M K u v + ψ) := by
  set a := ‖Matrix.toEuclideanLin (choleskyFactorOfPosDef hM)ᵀ v‖
  set b := ‖Matrix.toEuclideanLin (choleskyFactorOfPosDef hM)⁻¹ (fNL u v)‖
  have hCv : 0 ≤ inner ℝ v (Matrix.toEuclideanLin C v) := inner_toEuclideanLin_nonneg hC v
  have hcs : |inner ℝ v (fNL u v)| ≤ a * b := by
    rw [inner_eq_inner_cholesky_transpose_inv hM v (fNL u v)]
    exact abs_real_inner_le_norm _ _
  have hnum : -(a * b) ≤ savTheta C fNL 0 u v := by
    rw [savTheta_def, sub_zero, inner_add_right]
    linarith [neg_abs_le (inner ℝ v (fNL u v))]
  have hkin : (1 / 2 : ℝ) * a ^ 2 ≤ pseudoEnergy M K u v := by
    rw [← inner_toEuclideanLin_eq_norm_cholesky_transpose_sq hM v]
    exact half_inner_vel_le_pseudoEnergy hK u v
  have hden_low : (1 / 2 : ℝ) * a ^ 2 + 2 * Δt ^ 2 * b ^ 2 ≤ pseudoEnergy M K u v + ψ := by
    linarith [hfNL u v]
  have hden_pos : 0 < pseudoEnergy M K u v + ψ := by
    rw [← savScalar_def]; exact savScalar_pos hM.posSemidef hK hψ u v
  have hab_nonneg : 0 ≤ a * b := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  suffices hneg : -savTheta C fNL 0 u v / (pseudoEnergy M K u v + ψ) ≤ 1 / (2 * Δt) by
    rw [neg_div] at hneg
    linarith
  have hstep1 : -savTheta C fNL 0 u v / (pseudoEnergy M K u v + ψ) ≤
      (a * b) / (pseudoEnergy M K u v + ψ) :=
    div_le_div_of_nonneg_right (by linarith) hden_pos.le
  rcases eq_or_lt_of_le (by positivity : 0 ≤ (1 / 2 : ℝ) * a ^ 2 + 2 * Δt ^ 2 * b ^ 2) with
    h0 | hpos
  · have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg (Δt * b)]
    have h0div : (a * b) / (pseudoEnergy M K u v + ψ) = 0 := by simp [ha0]
    exact hstep1.trans (h0div.trans_le (div_nonneg zero_le_one (mul_pos zero_lt_two hΔt).le))
  · exact hstep1.trans
      ((div_le_div_of_nonneg_left hab_nonneg hpos hden_low).trans
        (norm_mul_norm_div_half_sq_add_two_dt_sq_le hΔt a b))

/-- Two-sided absolute-value ratio bound `|Θ[u, v] / (Ψ[u, v] + ψ)| ≤ 1 / (2 * Δt)` for undamped
(`C = 0`) unforced nonlinear structural dynamics. -/
lemma abs_savTheta_div_savScalar_le_inv_two_dt_zero_damping {d : ℕ}
    {M K : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) (hK : K.PosSemidef)
    {fNL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ψ Δt : ℝ} (hψ : 0 < ψ) (hΔt : 0 < Δt)
    (hfNL : ∀ u v,
      2 * Δt ^ 2 * ‖Matrix.toEuclideanLin (choleskyFactorOfPosDef hM)⁻¹ (fNL u v)‖ ^ 2 ≤ ψ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    |savTheta 0 fNL 0 u v / (pseudoEnergy M K u v + ψ)| ≤ 1 / (2 * Δt) := by
  have hlow := savTheta_div_savScalar_ge_neg_inv_two_dt hM Matrix.PosSemidef.zero hK hψ hΔt hfNL u v
  have hfNL_neg : ∀ x y,
      2 * Δt ^ 2 * ‖Matrix.toEuclideanLin (choleskyFactorOfPosDef hM)⁻¹ ((-fNL) x y)‖ ^ 2 ≤ ψ := by
    intro x y
    simpa using hfNL x y
  have hlow_neg :=
    savTheta_div_savScalar_ge_neg_inv_two_dt hM Matrix.PosSemidef.zero hK hψ hΔt hfNL_neg u v
  have hneg_theta : savTheta 0 (-fNL) 0 u v = -savTheta 0 fNL 0 u v := by
    simp [savTheta_def]
  rw [hneg_theta, neg_div] at hlow_neg
  exact abs_le.mpr ⟨hlow, by linarith⟩

/-- With nonzero positive semi-definite damping `C`, the two-sided absolute-value ratio bound
`|Θ[u, v] / (Ψ[u, v] + ψ)| ≤ 1 / (2 * Δt)` need not hold even when `M` is positive definite, `K`
is positive semi-definite, `0 < ψ`, `0 < Δt`, and `2 * Δt^2 * ‖L⁻¹ fNL(u, v)‖^2 ≤ ψ` (since
positive damping `v^T C v > 0` increases `Θ[u, v]` in the positive direction while leaving the
one-sided lower bound `-(1 / (2 * Δt)) ≤ Θ[u, v] / (Ψ[u, v] + ψ)` intact). -/
theorem not_forall_abs_savTheta_div_savScalar_le_inv_two_dt :
    ¬ ∀ (M C K : Matrix (Fin 1) (Fin 1) ℝ) (hM : M.PosDef), C.PosSemidef → K.PosSemidef →
      ∀ (fNL : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
        (ψ Δt : ℝ), 0 < ψ → 0 < Δt →
        (∀ u v,
          2 * Δt ^ 2 * ‖Matrix.toEuclideanLin (choleskyFactorOfPosDef hM)⁻¹ (fNL u v)‖ ^ 2 ≤ ψ) →
        ∀ u v, |savTheta C fNL 0 u v / (pseudoEnergy M K u v + ψ)| ≤ 1 / (2 * Δt) := by
  intro hall
  let M : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)]]
  let C : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(4 : ℝ)]]
  have hM : M.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr ?_, fun x hx ↦ ?_⟩
    · ext i j; fin_cases i; fin_cases j; rfl
    · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
      have hquad : star x ⬝ᵥ (M *ᵥ x) = x 0 ^ 2 := by
        simp [M, dotProduct, Matrix.mulVec]; ring
      rw [hquad]
      exact sq_pos_of_ne_zero hx0
  have hC : C.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr ?_, fun x ↦ ?_⟩
    · ext i j; fin_cases i; fin_cases j; rfl
    · have hquad : star x ⬝ᵥ (C *ᵥ x) = 4 * x 0 ^ 2 := by
        simp [C, dotProduct, Matrix.mulVec]; ring
      rw [hquad]
      positivity
  let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hbound := hall M C 0 hM hC Matrix.PosSemidef.zero 0 1 1 zero_lt_one zero_lt_one
    (fun _ _ ↦ by simp) 0 v
  have htheta : savTheta C 0 0 0 v = 4 := by
    simp [savTheta_zero_fNL, C, v, PiLp.inner_apply]
  have hpsi : pseudoEnergy M 0 0 v = 1 / 2 := by
    simp [pseudoEnergy_def, M, v, PiLp.inner_apply]
  rw [htheta, hpsi] at hbound
  norm_num at hbound

private lemma half_le_savStep_nonlinear {d : ℕ} {M C K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (hC : C.PosSemidef) (hK : K.PosSemidef)
    {fNL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ψ Δt : ℝ} (hψ : 0 < ψ) (hΔt : 0 < Δt)
    (hfNL : ∀ u v,
      2 * Δt ^ 2 * ‖Matrix.toEuclideanLin (choleskyFactorOfPosDef hM)⁻¹ (fNL u v)‖ ^ 2 ≤ ψ)
    (uIM vIM : EuclideanSpace ℝ (Fin d)) :
    (1 / 2 : ℝ) ≤ 1 + Δt * (savTheta C fNL 0 uIM vIM / (pseudoEnergy M K uIM vIM + ψ)) := by
  have hm := mul_le_mul_of_nonneg_left
    (savTheta_div_savScalar_ge_neg_inv_two_dt hM hC hK hψ hΔt hfNL uIM vIM) hΔt.le
  have hcancel : Δt * -(1 / (2 * Δt)) = -(1 / 2 : ℝ) := by field_simp [hΔt.ne']
  linarith

/-- Strict positivity of `savNext` in unforced nonlinear structural dynamics whenever `0 < Φn` and
`2 * Δt^2 * ‖L⁻¹ fNL‖^2 ≤ ψ`. -/
lemma savNext_pos_nonlinear {d : ℕ} {M C K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (hC : C.PosSemidef) (hK : K.PosSemidef)
    {fNL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ψ Δt Φn : ℝ} (hψ : 0 < ψ) (hΔt : 0 < Δt)
    (hfNL : ∀ u v,
      2 * Δt ^ 2 * ‖Matrix.toEuclideanLin (choleskyFactorOfPosDef hM)⁻¹ (fNL u v)‖ ^ 2 ≤ ψ)
    (hΦ : 0 < Φn) (uIM vIM : EuclideanSpace ℝ (Fin d)) :
    0 < savNext M C K fNL 0 ψ Δt uIM vIM Φn := by
  rw [savNext_def]
  exact div_pos hΦ
    (lt_of_lt_of_le (by norm_num) (half_le_savStep_nonlinear hM hC hK hψ hΔt hfNL uIM vIM))

/-- One-step nonlinear SAV growth bound `savNext ≤ 2 * Φn` whenever `0 ≤ Φn` and
`2 * Δt^2 * ‖L⁻¹ fNL‖^2 ≤ ψ`. -/
lemma savNext_le_two_mul_nonlinear {d : ℕ} {M C K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (hC : C.PosSemidef) (hK : K.PosSemidef)
    {fNL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ψ Δt Φn : ℝ} (hψ : 0 < ψ) (hΔt : 0 < Δt)
    (hfNL : ∀ u v,
      2 * Δt ^ 2 * ‖Matrix.toEuclideanLin (choleskyFactorOfPosDef hM)⁻¹ (fNL u v)‖ ^ 2 ≤ ψ)
    (hΦ : 0 ≤ Φn) (uIM vIM : EuclideanSpace ℝ (Fin d)) :
    savNext M C K fNL 0 ψ Δt uIM vIM Φn ≤ 2 * Φn := by
  rw [savNext_def]
  calc
    Φn / (1 + Δt * (savTheta C fNL 0 uIM vIM / (pseudoEnergy M K uIM vIM + ψ)))
      ≤ Φn / (1 / 2 : ℝ) := div_le_div_of_nonneg_left hΦ (by norm_num)
          (half_le_savStep_nonlinear hM hC hK hψ hΔt hfNL uIM vIM)
    _ = 2 * Φn := by ring

/-- Every SAV iterate `Φ_n` of the unforced nonlinear IMEX-BDF`k`-SAV scheme is strictly positive
under the Cholesky time-step condition `2 * Δt^2 * ‖L⁻¹ fNL‖^2 ≤ ψ`. -/
lemma imexBdfSavPhi_pos_nonlinear {d : ℕ} {M C K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (hC : C.PosSemidef) (hK : K.PosSemidef)
    {fNL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ψ Δt : ℝ} (hψ : 0 < ψ) (hΔt : 0 < Δt)
    (hfNL : ∀ u v,
      2 * Δt ^ 2 * ‖Matrix.toEuclideanLin (choleskyFactorOfPosDef hM)⁻¹ (fNL u v)‖ ^ 2 ≤ ψ)
    (k : ℕ) (uInit vInit : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    0 < imexBdfSavPhi M C K fNL 0 ψ Δt k uInit vInit n := by
  induction n with
  | zero =>
    rw [imexBdfSavPhi_zero]
    exact savScalar_pos hM.posSemidef hK hψ (uInit 0) (vInit 0)
  | succ m ih =>
    rw [imexBdfSavPhi_succ, Pi.zero_apply, imexBdfSavStep_snd_snd]
    exact savNext_pos_nonlinear hM hC hK hψ hΔt hfNL ih _ _

/-- One-step nonlinear SAV bound `Φ_{n+1} ≤ 2 * Φ_n` for the IMEX-BDF`k`-SAV rollout. -/
lemma imexBdfSavPhi_succ_le_two_mul {d : ℕ} {M C K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (hC : C.PosSemidef) (hK : K.PosSemidef)
    {fNL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ψ Δt : ℝ} (hψ : 0 < ψ) (hΔt : 0 < Δt)
    (hfNL : ∀ u v,
      2 * Δt ^ 2 * ‖Matrix.toEuclideanLin (choleskyFactorOfPosDef hM)⁻¹ (fNL u v)‖ ^ 2 ≤ ψ)
    (k : ℕ) (uInit vInit : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    imexBdfSavPhi M C K fNL 0 ψ Δt k uInit vInit (n + 1) ≤
      2 * imexBdfSavPhi M C K fNL 0 ψ Δt k uInit vInit n := by
  have hΦ := (imexBdfSavPhi_pos_nonlinear hM hC hK hψ hΔt hfNL k uInit vInit n).le
  rw [imexBdfSavPhi_succ, Pi.zero_apply, imexBdfSavStep_snd_snd]
  exact savNext_le_two_mul_nonlinear hM hC hK hψ hΔt hfNL hΦ _ _

/-- Cumulative discrete Grönwall inequality `Φ_{m+1} ≤ Φ_0 + (1/2) * ∑_{j=0}^m Φ_{j+1}` obtained
by summing the discrete SAV evolution equation from `0` to `m`. -/
lemma imexBdfSavPhi_succ_le_zero_add_half_sum {d : ℕ} {M C K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (hC : C.PosSemidef) (hK : K.PosSemidef)
    {fNL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ψ Δt : ℝ} (hψ : 0 < ψ) (hΔt : 0 < Δt)
    (hfNL : ∀ u v,
      2 * Δt ^ 2 * ‖Matrix.toEuclideanLin (choleskyFactorOfPosDef hM)⁻¹ (fNL u v)‖ ^ 2 ≤ ψ)
    (k : ℕ) (uInit vInit : ℕ → EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    imexBdfSavPhi M C K fNL 0 ψ Δt k uInit vInit (m + 1) ≤
      imexBdfSavPhi M C K fNL 0 ψ Δt k uInit vInit 0 +
        (1 / 2 : ℝ) * ∑ j ∈ Finset.range (m + 1),
          imexBdfSavPhi M C K fNL 0 ψ Δt k uInit vInit (j + 1) := by
  induction m with
  | zero =>
    rw [Finset.sum_range_one]
    have h1 := imexBdfSavPhi_succ_le_two_mul hM hC hK hψ hΔt hfNL k uInit vInit 0
    linarith
  | succ n ih =>
    rw [Finset.sum_range_succ _ (n + 1)]
    have hstep := imexBdfSavPhi_succ_le_two_mul hM hC hK hψ hΔt hfNL k uInit vInit (n + 1)
    linarith

private lemma two_add_sum_two_pow_succ (m : ℕ) :
    (2 : ℝ) + ∑ j ∈ Finset.range m, (2 : ℝ) ^ (j + 1) = (2 : ℝ) ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    ring

private lemma le_two_pow_mul_of_le_add_half_sum {a : ℕ → ℝ}
    (hsum : ∀ m : ℕ, a (m + 1) ≤ a 0 + (1 / 2 : ℝ) * ∑ j ∈ Finset.range (m + 1), a (j + 1)) :
    ∀ m : ℕ, a m ≤ (2 : ℝ) ^ m * a 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | n
    · simp
    · have hm := hsum n
      rw [Finset.sum_range_succ] at hm
      have hdoub : a (n + 1) ≤ 2 * a 0 + ∑ j ∈ Finset.range n, a (j + 1) := by linarith
      have hbound : ∑ j ∈ Finset.range n, a (j + 1) ≤
          ∑ j ∈ Finset.range n, (2 : ℝ) ^ (j + 1) * a 0 :=
        Finset.sum_le_sum fun j hj ↦ ih (j + 1) (Nat.succ_lt_succ (Finset.mem_range.mp hj))
      calc
        a (n + 1) ≤ 2 * a 0 + ∑ j ∈ Finset.range n, (2 : ℝ) ^ (j + 1) * a 0 := by linarith
        _ = ((2 : ℝ) + ∑ j ∈ Finset.range n, (2 : ℝ) ^ (j + 1)) * a 0 := by
            rw [← Finset.sum_mul, add_mul]
        _ = (2 : ℝ) ^ (n + 1) * a 0 := by rw [two_add_sum_two_pow_succ]

/-- Exponential discrete Grönwall SAV bound `Φ_m ≤ 2^m * Φ_0` for unforced nonlinear structural
dynamics under the Cholesky force bound `2 * Δt^2 * ‖L⁻¹ fNL(u, v)‖^2 ≤ ψ`. -/
theorem imexBdfSavPhi_le_two_pow_mul {d : ℕ} {M C K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (hC : C.PosSemidef) (hK : K.PosSemidef)
    {fNL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ψ Δt : ℝ} (hψ : 0 < ψ) (hΔt : 0 < Δt)
    (hfNL : ∀ u v,
      2 * Δt ^ 2 * ‖Matrix.toEuclideanLin (choleskyFactorOfPosDef hM)⁻¹ (fNL u v)‖ ^ 2 ≤ ψ)
    (k : ℕ) (uInit vInit : ℕ → EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    imexBdfSavPhi M C K fNL 0 ψ Δt k uInit vInit m ≤
      (2 : ℝ) ^ m * imexBdfSavPhi M C K fNL 0 ψ Δt k uInit vInit 0 :=
  le_two_pow_mul_of_le_add_half_sum
    (imexBdfSavPhi_succ_le_zero_add_half_sum hM hC hK hψ hΔt hfNL k uInit vInit) m

/-- Unconditional nonlinear pseudo-energy stability of the IMEX-BDF`k`-SAV scheme: for unforced
nonlinear structural dynamics with positive-definite `M = L * Lᵀ`, positive semi-definite `C` and
`K`, `0 < ψ`, `0 < Δt`, and `2 * Δt^2 * ‖L⁻¹ fNL(u, v)‖^2 ≤ ψ`, there exists `Uk > 0` such that
`Ψ[u_n, v_n] ≤ Uk^2` for all `n` with `n ≤ T / Δt`. -/
theorem exists_pseudoEnergy_bound_nonlinear {d : ℕ} {M C K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (hC : C.PosSemidef) (hK : K.PosSemidef)
    {fNL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ψ Δt : ℝ} (hψ : 0 < ψ) (hΔt : 0 < Δt)
    (hfNL : ∀ u v,
      2 * Δt ^ 2 * ‖Matrix.toEuclideanLin (choleskyFactorOfPosDef hM)⁻¹ (fNL u v)‖ ^ 2 ≤ ψ)
    (T : ℝ) (k : ℕ) (uInit vInit : ℕ → EuclideanSpace ℝ (Fin d)) :
    ∃ Uk > 0, ∀ n : ℕ, (n : ℝ) ≤ T / Δt →
      pseudoEnergy M K
        (imexBdfSavDisp M C K fNL 0 ψ Δt k uInit vInit n)
        (imexBdfSavVel M C K fNL 0 ψ Δt k uInit vInit n) ≤ Uk ^ 2 := by
  set N : ℕ := Nat.floor (max 0 (T / Δt))
  set Φ0 := imexBdfSavPhi M C K fNL 0 ψ Δt k uInit vInit 0
  have hΦ0_pos : 0 < Φ0 := imexBdfSavPhi_pos_nonlinear hM hC hK hψ hΔt hfNL k uInit vInit 0
  set B : ℝ := (2 : ℝ) ^ N * Φ0
  have hB_pos : 0 < B := mul_pos (by positivity) hΦ0_pos
  set W := (B / (2 * Real.sqrt ψ)) * (betaParam k : ℝ) * (1 + B / ψ) ^ betaParam k
  have hW_nonneg : 0 ≤ W := by positivity
  set Uk := W + Real.sqrt B + 1
  have hUk_pos : 0 < Uk := by
    have hsqrt : 0 ≤ Real.sqrt B := Real.sqrt_nonneg B
    linarith
  refine ⟨Uk, hUk_pos, fun n hn ↦ ?_⟩
  have hnN : n ≤ N := Nat.le_floor (hn.trans (le_max_right 0 (T / Δt)))
  have hpow_le : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hnN
  rcases n with _ | m
  · rw [imexBdfSavDisp_zero, imexBdfSavVel_zero]
    have hΨ0 : pseudoEnergy M K (uInit 0) (vInit 0) ≤ Φ0 := by
      have h0 : Φ0 = pseudoEnergy M K (uInit 0) (vInit 0) + ψ := by
        dsimp only [Φ0]; rw [imexBdfSavPhi_zero, savScalar_def]
      linarith
    have hΦ0_le_B : Φ0 ≤ B := by simpa using mul_le_mul_of_nonneg_right hpow_le hΦ0_pos.le
    have hsq : B ≤ Uk ^ 2 := by
      rw [← Real.sq_sqrt hB_pos.le]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg B) (by linarith) 2
    exact (hΨ0.trans hΦ0_le_B).trans hsq
  · set s := imexBdfSavState M C K fNL 0 ψ Δt k uInit vInit m
    have hΦ_pos := imexBdfSavPhi_pos_nonlinear hM hC hK hψ hΔt hfNL k uInit vInit (m + 1)
    have hΦ_le : imexBdfSavPhi M C K fNL 0 ψ Δt k uInit vInit (m + 1) ≤ B :=
      (imexBdfSavPhi_le_two_pow_mul hM hC hK hψ hΔt hfNL k uInit vInit (m + 1)).trans
        (mul_le_mul_of_nonneg_right hpow_le hΦ0_pos.le)
    have hstep_eq : savNext M C K fNL 0 ψ Δt
        (imexImplicitDisp M C K fNL 0 k Δt (fun j : Fin k ↦ s.1 j) (fun j : Fin k ↦ s.2.1 j))
        (imexImplicitVel M C K fNL 0 k Δt (fun j : Fin k ↦ s.1 j) (fun j : Fin k ↦ s.2.1 j))
        (imexBdfSavPhi M C K fNL 0 ψ Δt k uInit vInit m) =
        imexBdfSavPhi M C K fNL 0 ψ Δt k uInit vInit (m + 1) := by
      rw [imexBdfSavPhi_succ, Pi.zero_apply, imexBdfSavStep_snd_snd]
    rw [imexBdfSavDisp_succ, imexBdfSavVel_succ, Pi.zero_apply, imexBdfSavStep_fst,
      imexBdfSavStep_snd_fst, hstep_eq]
    have hW2 : W ^ 2 ≤ Uk ^ 2 :=
      pow_le_pow_left₀ hW_nonneg (by linarith [Real.sqrt_nonneg B] : W ≤ Uk) 2
    exact (pseudoEnergy_savScale_smul_le hM.posSemidef hK hψ hΦ_pos.le hΦ_le k _ _).trans hW2

/-- Strict positivity of every SAV iterate `Φ_n` of the recovery-augmented multi-step
IMEX-BDF`k`-SAV rollout (`imexBdfSavAlgPhi`), including across temporal-locking recovery resets. -/
lemma imexBdfSavAlgPhi_pos_nonlinear {d : ℕ} {M C K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (hC : C.PosSemidef) (hK : K.PosSemidef)
    {fNL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ψ Δt : ℝ} (hψ : 0 < ψ) (hΔt : 0 < Δt)
    (hfNL : ∀ u v,
      2 * Δt ^ 2 * ‖Matrix.toEuclideanLin (choleskyFactorOfPosDef hM)⁻¹ (fNL u v)‖ ^ 2 ≤ ψ)
    (εTol : ℝ) (k : ℕ) (uStart vStart : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    0 < imexBdfSavAlgPhi M C K fNL 0 ψ Δt εTol k uStart vStart n := by
  induction n with
  | zero =>
    rw [imexBdfSavAlgPhi_zero]
    exact savScalar_pos hM.posSemidef hK hψ (uStart 0) (vStart 0)
  | succ m ih =>
    by_cases hlt : m + 1 < k
    · rw [imexBdfSavAlgPhi_of_lt M C K fNL 0 ψ Δt εTol hlt]
      exact savScalar_pos hM.posSemidef hK hψ (uStart (m + 1)) (vStart (m + 1))
    · rw [imexBdfSavAlgPhi_succ_of_ge M C K fNL 0 ψ Δt εTol (not_lt.mp hlt)]
      dsimp only
      split_ifs
      · exact savScalar_pos hM.posSemidef hK hψ _ _
      · rw [Pi.zero_apply, imexBdfSavStep_snd_snd]
        exact savNext_pos_nonlinear hM hC hK hψ hΔt hfNL ih _ _

/-- Unconditional nonlinear pseudo-energy stability of the recovery-augmented multi-step
IMEX-BDF`k`-SAV rollout with `(k - 1)`-step starting trajectory `(uStart, vStart)` and `εTol * ψ`
temporal-locking recovery: under `2 * Δt^2 * ‖L⁻¹ fNL(u, v)‖^2 ≤ ψ`, there exists `Uk > 0` such
that `Ψ[u_n, v_n] ≤ Uk^2` for all `n` with `n ≤ T / Δt`. -/
theorem exists_pseudoEnergy_bound_alg_nonlinear {d : ℕ} {M C K : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (hC : C.PosSemidef) (hK : K.PosSemidef)
    {fNL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ψ Δt : ℝ} (hψ : 0 < ψ) (hΔt : 0 < Δt)
    (hfNL : ∀ u v,
      2 * Δt ^ 2 * ‖Matrix.toEuclideanLin (choleskyFactorOfPosDef hM)⁻¹ (fNL u v)‖ ^ 2 ≤ ψ)
    (εTol T : ℝ) (k : ℕ) (uStart vStart : ℕ → EuclideanSpace ℝ (Fin d)) :
    ∃ Uk > 0, ∀ n : ℕ, (n : ℝ) ≤ T / Δt →
      pseudoEnergy M K
        (imexBdfSavAlgDisp M C K fNL 0 ψ Δt εTol k uStart vStart n)
        (imexBdfSavAlgVel M C K fNL 0 ψ Δt εTol k uStart vStart n) ≤ Uk ^ 2 := by
  set Brec : ℝ := max 0 (εTol * ψ)
  have hBrec_nonneg : 0 ≤ Brec := le_max_left 0 _
  set Wrec : ℝ := (Brec / (2 * Real.sqrt ψ)) * (betaParam k : ℝ) * (1 + Brec / ψ) ^ betaParam k
  set Crec : ℝ := Wrec ^ 2 + ψ
  have hCrec_pos : 0 < Crec := by positivity
  set Sstart : ℝ := ∑ j ∈ Finset.range (k + 1), savScalar M K ψ (uStart j) (vStart j)
  set B0 : ℝ := max Crec Sstart
  have hB0_pos : 0 < B0 := lt_of_lt_of_le hCrec_pos (le_max_left _ _)
  have hsav_B0 : ∀ j < k + 1, savScalar M K ψ (uStart j) (vStart j) ≤ B0 := fun j hj ↦
    (Finset.single_le_sum (fun i _ ↦ (savScalar_pos hM.posSemidef hK hψ _ _).le)
      (Finset.mem_range.mpr hj)).trans (le_max_right _ _)
  have hAlgPhi_le : ∀ m : ℕ,
      imexBdfSavAlgPhi M C K fNL 0 ψ Δt εTol k uStart vStart m ≤ (2 : ℝ) ^ m * B0 := by
    intro m
    induction m with
    | zero =>
      rw [imexBdfSavAlgPhi_zero, pow_zero, one_mul]
      exact hsav_B0 0 (Nat.zero_lt_succ k)
    | succ m ih =>
      by_cases hlt : m + 1 < k
      · rw [imexBdfSavAlgPhi_of_lt M C K fNL 0 ψ Δt εTol hlt]
        calc
          savScalar M K ψ (uStart (m + 1)) (vStart (m + 1)) ≤ B0 :=
            hsav_B0 (m + 1) (lt_trans hlt (Nat.lt_succ_self k))
          _ ≤ (2 : ℝ) ^ (m + 1) * B0 := by
            simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
              hB0_pos.le
      · rw [imexBdfSavAlgPhi_succ_of_ge M C K fNL 0 ψ Δt εTol (not_lt.mp hlt)]
        dsimp only
        have hΦm_pos :=
          imexBdfSavAlgPhi_pos_nonlinear hM hC hK hψ hΔt hfNL εTol k uStart vStart m
        set s := imexBdfSavAlgState M C K fNL 0 ψ Δt εTol k uStart vStart m
        set step := imexBdfSavStep M C K fNL ((0 : ℕ → EuclideanSpace ℝ (Fin d)) (m + 1)) ψ Δt k
          (fun j : Fin k ↦ s.1 j) (fun j : Fin k ↦ s.2.1 j)
          (imexBdfSavAlgPhi M C K fNL 0 ψ Δt εTol k uStart vStart m)
        have hstep_pos : 0 < step.2.2 := by
          dsimp only [step]; rw [Pi.zero_apply, imexBdfSavStep_snd_snd]
          exact savNext_pos_nonlinear hM hC hK hψ hΔt hfNL hΦm_pos _ _
        have hstep_two : step.2.2 ≤
            2 * imexBdfSavAlgPhi M C K fNL 0 ψ Δt εTol k uStart vStart m := by
          dsimp only [step]; rw [Pi.zero_apply, imexBdfSavStep_snd_snd]
          exact savNext_le_two_mul_nonlinear hM hC hK hψ hΔt hfNL hΦm_pos.le _ _
        split_ifs with hrec
        · have hle_Brec : step.2.2 ≤ Brec := hrec.le.trans (le_max_right 0 _)
          have hΨ_step : pseudoEnergy M K step.1 step.2.1 ≤ Wrec ^ 2 := by
            dsimp only [step]; rw [Pi.zero_apply, imexBdfSavStep_fst, imexBdfSavStep_snd_fst]
            exact pseudoEnergy_savScale_smul_le hM.posSemidef hK hψ hstep_pos.le hle_Brec k _ _
          have hsav_le : savScalar M K ψ step.1 step.2.1 ≤ Crec := by rw [savScalar_def]; linarith
          calc
            savScalar M K ψ step.1 step.2.1 ≤ B0 := hsav_le.trans (le_max_left _ _)
            _ ≤ (2 : ℝ) ^ (m + 1) * B0 := by
              simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
                hB0_pos.le
        · calc
            step.2.2 ≤ 2 * ((2 : ℝ) ^ m * B0) := by linarith
            _ = (2 : ℝ) ^ (m + 1) * B0 := by ring
  set N : ℕ := Nat.floor (max 0 (T / Δt))
  set B : ℝ := (2 : ℝ) ^ (N + 1) * B0
  have hB_pos : 0 < B := mul_pos (by positivity) hB0_pos
  set W := (B / (2 * Real.sqrt ψ)) * (betaParam k : ℝ) * (1 + B / ψ) ^ betaParam k
  have hW_nonneg : 0 ≤ W := by positivity
  set Uk := W + Real.sqrt B + 1
  have hUk_pos : 0 < Uk := by linarith [Real.sqrt_nonneg B]
  refine ⟨Uk, hUk_pos, fun n hn ↦ ?_⟩
  have hnN : n ≤ N := Nat.le_floor (hn.trans (le_max_right 0 (T / Δt)))
  have hstart_le : ∀ j < k + 1, pseudoEnergy M K (uStart j) (vStart j) ≤ Uk ^ 2 := fun j hj ↦ by
    have hΨ_sav : pseudoEnergy M K (uStart j) (vStart j) ≤ savScalar M K ψ (uStart j) (vStart j) :=
      by rw [savScalar_def]; linarith
    have hB0_B : B0 ≤ B := by
      simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hB0_pos.le
    have hsq : B ≤ Uk ^ 2 := by
      rw [← Real.sq_sqrt hB_pos.le]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg B) (by linarith) 2
    exact ((hΨ_sav.trans (hsav_B0 j hj)).trans hB0_B).trans hsq
  by_cases hlt : n < k
  · rw [imexBdfSavAlgDisp_of_lt M C K fNL 0 ψ Δt εTol hlt,
      imexBdfSavAlgVel_of_lt M C K fNL 0 ψ Δt εTol hlt]
    exact hstart_le n (lt_trans hlt (Nat.lt_succ_self k))
  · rcases n with _ | m
    · rw [imexBdfSavAlgDisp_zero, imexBdfSavAlgVel_zero]
      exact hstart_le 0 (Nat.zero_lt_succ k)
    · have hge : k ≤ m + 1 := not_lt.mp hlt
      set s := imexBdfSavAlgState M C K fNL 0 ψ Δt εTol k uStart vStart m
      set uIM := imexImplicitDisp M C K fNL 0 k Δt (fun j : Fin k ↦ s.1 j) (fun j : Fin k ↦ s.2.1 j)
      set vIM := imexImplicitVel M C K fNL 0 k Δt (fun j : Fin k ↦ s.1 j) (fun j : Fin k ↦ s.2.1 j)
      have hΦm_pos := imexBdfSavAlgPhi_pos_nonlinear hM hC hK hψ hΔt hfNL εTol k uStart vStart m
      have hΦNext_pos := savNext_pos_nonlinear hM hC hK hψ hΔt hfNL hΦm_pos uIM vIM
      have hΦNext_le :
          savNext M C K fNL 0 ψ Δt uIM vIM
            (imexBdfSavAlgPhi M C K fNL 0 ψ Δt εTol k uStart vStart m) ≤ B := by
        have hstep2 := savNext_le_two_mul_nonlinear hM hC hK hψ hΔt hfNL hΦm_pos.le uIM vIM
        have hpow : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ (N + 1) :=
          pow_le_pow_right₀ (by norm_num) (le_trans hnN (Nat.le_succ N))
        calc
          _ ≤ 2 * ((2 : ℝ) ^ m * B0) := by linarith [hAlgPhi_le m]
          _ = (2 : ℝ) ^ (m + 1) * B0 := by ring
          _ ≤ (2 : ℝ) ^ (N + 1) * B0 := mul_le_mul_of_nonneg_right hpow hB0_pos.le
      rw [imexBdfSavAlgDisp_succ_of_ge M C K fNL 0 ψ Δt εTol hge,
        imexBdfSavAlgVel_succ_of_ge M C K fNL 0 ψ Δt εTol hge, Pi.zero_apply,
        imexBdfSavStep_fst, imexBdfSavStep_snd_fst]
      have hW2 : W ^ 2 ≤ Uk ^ 2 :=
        pow_le_pow_left₀ hW_nonneg (by linarith [Real.sqrt_nonneg B] : W ≤ Uk) 2
      exact (pseudoEnergy_savScale_smul_le hM.posSemidef hK hψ hΦNext_pos.le hΦNext_le k _ _).trans
        hW2

/-! ### 4. Joint Multi-DOF Coupled Nonlinear Structural Dynamics Witness -/

/-- Non-diagonal symmetric positive-definite mass matrix `Matrix.of ![![2, 1], ![1, 2]]` of a
coupled 2-DOF structural oscillator. -/
def coupledBenchmarkMass : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![2, 1], ![1, 2]]

/-- Definitional unfolding of `coupledBenchmarkMass`. -/
lemma coupledBenchmarkMass_def :
    coupledBenchmarkMass = Matrix.of ![![(2 : ℝ), 1], ![1, 2]] := rfl

/-- Nonzero singular symmetric positive semi-definite dashpot damping matrix
`Matrix.of ![![1, -1], ![-1, 1]]` coupling degrees of freedom `0` and `1`. -/
def coupledBenchmarkDamping : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, -1], ![-1, 1]]

/-- Definitional unfolding of `coupledBenchmarkDamping`. -/
lemma coupledBenchmarkDamping_def :
    coupledBenchmarkDamping = Matrix.of ![![(1 : ℝ), -1], ![-1, 1]] := rfl

/-- Non-diagonal symmetric positive-definite stiffness matrix `Matrix.of ![![3, -1], ![-1, 2]]` of
a coupled 2-DOF structural oscillator. -/
def coupledBenchmarkStiffness : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![3, -1], ![-1, 2]]

/-- Definitional unfolding of `coupledBenchmarkStiffness`. -/
lemma coupledBenchmarkStiffness_def :
    coupledBenchmarkStiffness = Matrix.of ![![(3 : ℝ), -1], ![-1, 2]] := rfl

/-- Bounded sinusoidal nonlinear restoring force `(sin (u_0), sin (u_1))` on `ℝ²`. -/
noncomputable def coupledBenchmarkNL (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ Real.sin (u.ofLp i))

/-- Definitional unfolding of `coupledBenchmarkNL`. -/
lemma coupledBenchmarkNL_def (u v : EuclideanSpace ℝ (Fin 2)) :
    coupledBenchmarkNL u v = WithLp.toLp 2 (fun i : Fin 2 ↦ Real.sin (u.ofLp i)) := rfl

/-- Positive definiteness of `coupledBenchmarkMass`. -/
lemma coupledBenchmarkMass_posDef : coupledBenchmarkMass.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr ?_, fun x hx ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · have hnz : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      apply hx
      ext i; fin_cases i <;> tauto
    have hquad : star x ⬝ᵥ (coupledBenchmarkMass *ᵥ x) =
        x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2 := by
      simp [coupledBenchmarkMass_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hquad]
    rcases hnz with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0), sq_nonneg (x 0 + x 1)]

/-- Positive semi-definiteness of `coupledBenchmarkDamping`. -/
lemma coupledBenchmarkDamping_posSemidef : coupledBenchmarkDamping.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr ?_, fun x ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · have hquad : star x ⬝ᵥ (coupledBenchmarkDamping *ᵥ x) = (x 0 - x 1) ^ 2 := by
      simp [coupledBenchmarkDamping_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hquad]
    exact sq_nonneg _

/-- Positive definiteness of `coupledBenchmarkStiffness`. -/
lemma coupledBenchmarkStiffness_posDef : coupledBenchmarkStiffness.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr ?_, fun x hx ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · have hnz : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      apply hx
      ext i; fin_cases i <;> tauto
    have hquad : star x ⬝ᵥ (coupledBenchmarkStiffness *ᵥ x) =
        2 * x 0 ^ 2 + x 1 ^ 2 + (x 0 - x 1) ^ 2 := by
      simp [coupledBenchmarkStiffness_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hquad]
    rcases hnz with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 0 - x 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0), sq_nonneg (x 0 - x 1)]

/-- Explicit Cholesky force bound
`2 * (1/10)^2 * ‖L⁻¹ (coupledBenchmarkNL u v)‖^2 ≤ 1` for `coupledBenchmarkMass`. -/
lemma coupledBenchmarkNL_cholesky_bound (u v : EuclideanSpace ℝ (Fin 2)) :
    2 * (1 / 10 : ℝ) ^ 2 *
      ‖Matrix.toEuclideanLin (choleskyFactorOfPosDef coupledBenchmarkMass_posDef)⁻¹
        (coupledBenchmarkNL u v)‖ ^ 2 ≤ 1 := by
  rw [norm_cholesky_inv_sq_eq_inner_inv]
  set Minv : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![(2 / 3 : ℝ), -(1 / 3 : ℝ)], ![-(1 / 3 : ℝ), (2 / 3 : ℝ)]]
  have hmul : coupledBenchmarkMass * Minv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [coupledBenchmarkMass_def, Minv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hinv : coupledBenchmarkMass⁻¹ = Minv := Matrix.inv_eq_right_inv hmul
  rw [hinv]
  set s0 := Real.sin (u.ofLp 0)
  set s1 := Real.sin (u.ofLp 1)
  have hs0 : s0 ^ 2 ≤ 1 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg s0) (Real.abs_sin_le_one (u.ofLp 0)) 2
  have hs1 : s1 ^ 2 ≤ 1 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg s1) (Real.abs_sin_le_one (u.ofLp 1)) 2
  have hquad : inner ℝ (coupledBenchmarkNL u v)
      (Matrix.toEuclideanLin Minv (coupledBenchmarkNL u v)) =
      (1 / 3 : ℝ) * s0 ^ 2 + (1 / 3 : ℝ) * s1 ^ 2 + (1 / 3 : ℝ) * (s0 - s1) ^ 2 := by
    simp [coupledBenchmarkNL_def, PiLp.inner_apply, dotProduct, Fin.sum_univ_two, Minv, s0, s1]
    ring
  have hdiff : (s0 - s1) ^ 2 ≤ 2 * (s0 ^ 2 + s1 ^ 2) := by
    nlinarith [sq_nonneg (s0 + s1)]
  rw [hquad]
  nlinarith

/-- Concrete uniform pseudo-energy stability bound on the coupled 2-DOF damped sinusoidal nonlinear
oscillator for IMEX-BDF3-SAV with step `Δt = 1 / 10`, shift `ψ = 1`, horizon `T = 10`, and nonzero
initial history. -/
theorem exists_coupledBenchmark_pseudoEnergy_bound :
    ∃ Uk > 0, ∀ n : ℕ, (n : ℝ) ≤ (10 : ℝ) / (1 / 10 : ℝ) →
      pseudoEnergy coupledBenchmarkMass coupledBenchmarkStiffness
        (imexBdfSavDisp coupledBenchmarkMass coupledBenchmarkDamping coupledBenchmarkStiffness
          coupledBenchmarkNL 0 1 (1 / 10) 3
          (fun _ ↦ WithLp.toLp 2 ![1, -1]) (fun _ ↦ WithLp.toLp 2 ![0, 1]) n)
        (imexBdfSavVel coupledBenchmarkMass coupledBenchmarkDamping coupledBenchmarkStiffness
          coupledBenchmarkNL 0 1 (1 / 10) 3
          (fun _ ↦ WithLp.toLp 2 ![1, -1]) (fun _ ↦ WithLp.toLp 2 ![0, 1]) n) ≤ Uk ^ 2 :=
  exists_pseudoEnergy_bound_nonlinear coupledBenchmarkMass_posDef coupledBenchmarkDamping_posSemidef
    coupledBenchmarkStiffness_posDef.posSemidef zero_lt_one (by norm_num)
    coupledBenchmarkNL_cholesky_bound 10 3
    (fun _ ↦ WithLp.toLp 2 ![1, -1]) (fun _ ↦ WithLp.toLp 2 ![0, 1])

end Papers.arxiv_2406_02839
