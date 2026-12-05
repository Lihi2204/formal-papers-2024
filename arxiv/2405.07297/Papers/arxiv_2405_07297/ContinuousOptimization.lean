/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Li, Matteo Nerini, Shanpu Shen,
   Bruno Clerckx, "Beyond Diagonal Reconfigurable Intelligent Surfaces in Wideband OFDM
   Communications: Circuit-Based Modeling and Optimization", arXiv:2405.07297 (v1),
   https://arxiv.org/abs/2405.07297v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07297.Defs
public import PaperLib.Optimization.Waterfilling

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.NhdsWithin
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Matrix.Cayley

/-!
# Continuous Optimization Framework for Wideband BD-RIS SISO-OFDM

This module formalizes the continuous optimization pipeline of Li, Nerini, Shen, and Clerckx
(`arXiv:2405.07297v1`), covering the admittance-parameter channel equivalence, two-stage rate
decoupling via Jensen's inequality and water-filling power allocation, duplication-matrix and
tridiagonal reparameterizations for group- and forest-connected BD-RIS, and the sigmoidal squash
mapping with its boundary non-attainment analysis.

## Main declarations

- **Admittance-Parameter Channel Equivalence**:
  `scatteringOfAdmittance_eq_two_mul_inv_sub_one`, `admittanceSisoChannel_eq_subcarrier`,
  `subcarrierChannel_eq_admittanceSisoChannel`,
  `subcarrierChannel_reindex_eq_admittanceSisoChannel`.
- **Stage 1: Jensen Rate Bound and Block-Diagonal Channel Gain Decomposition**:
  `averageRate_le_jensen`, `averageRate_equalPower_le`, `strictMonoOn_equalPowerJensenBound`,
  `equalPowerJensenBound_le_iff`, `isUnit_I_smul_ofReal_add_smul_one`,
  `isUnit_det_I_smul_ofReal_add_smul_one`, `blockDiagonal_I_smul_add_smul_one_inv`,
  `sum_norm_sq_admittanceSisoChannel_blockDiagonal`,
  `sum_norm_sq_admittanceSisoChannel_eq_mul_blockSumChannelGain`.
- **Stage 2: Water-Filling Power Allocation Optimality**:
  `waterFillingPower_eq_waterfillingAlloc`, `exists_waterFilling_isMaxOn_averageRate`,
  `eq_waterFilling_of_isMaxOn_averageRate`.
- **Group-Connected and Forest-Connected Reparameterizations**:
  `triIdx_comm`, `unvec_duplicationMatrix_mulVec_apply`, `unvec_duplicationMatrix_isSymm`,
  `triIdx_bijective_lowerTri`, `isGroupConnectedSusceptance_iff_existsUnique_duplication`,
  `widebandGroupSusceptanceBlock_duplication`, `groupSumChannelGain_image_eq`, `tridiagMap_isSymm`,
  `tridiagMap_eq_zero_of_dist_gt_one`, `isForestConnectedSusceptance_iff_existsUnique_tridiagMap`,
  `widebandForestSusceptanceBlock_tridiagMap`, `forestSumChannelGain_image_eq`.
- **Squash Mapping, Supremum Equivalence, and Boundary Counterexample**:
  `continuous_squashMap`, `hasDerivAt_squashMap`, `differentiable_squashMap`, `deriv_squashMap_pos`,
  `strictMono_squashMap`, `tendsto_squashMap_atTop`, `tendsto_squashMap_atBot`, `squashMap_mem_Ioo`,
  `range_squashMap`, `Bmin_notMem_range_squashMap`, `Bmax_notMem_range_squashMap`,
  `continuous_groupContinuousObj`, `continuous_forestContinuousObj`, `exists_isMaxOn_box`,
  `iSup_squashMap_eq_sSup_box`, `isMaxOn_squashMap_of_interior`,
  `exists_isMaxOn_groupContinuousObj`, `iSup_squashMap_groupContinuousObj`,
  `exists_isMaxOn_forestContinuousObj`, `iSup_squashMap_forestContinuousObj`,
  `exists_groupContinuousObj_no_unconstrained_maximizer`,
  `exists_forestContinuousObj_no_unconstrained_maximizer`.

## Source correspondence

- `FINAL_VERSION.tex` (`arXiv:2405.07297v1`), Section IV-A–C
  (`\label{sc:Optimization_SISO}`, eqs. (20)–(32)):
  - `\label{eq:channel}` (eqs. (20)–(21)): `scatteringOfAdmittance_eq_two_mul_inv_sub_one`,
    `subcarrierChannel_eq_admittanceSisoChannel`.
  - `\label{eq:prob0}`, `\label{eq:sub_prob1}` (eqs. (22)–(23)): `averageRate_le_jensen`,
    `averageRate_equalPower_le`, `blockDiagonal_I_smul_add_smul_one_inv`,
    `sum_norm_sq_admittanceSisoChannel_blockDiagonal`.
  - `\label{eq:sub_prob_power}` (eq. (24)): `waterFillingPower_eq_waterfillingAlloc`,
    `exists_waterFilling_isMaxOn_averageRate`, `eq_waterFilling_of_isMaxOn_averageRate`.
  - `\label{eq:p}`, `\label{eq:sub_prob2}` (eqs. (25)–(27)):
    `isGroupConnectedSusceptance_iff_existsUnique_duplication`,
    `widebandGroupSusceptanceBlock_duplication`, `groupSumChannelGain_image_eq`.
  - `\label{eq:mapping}`, `\label{eq:sub_prob3}` (eqs. (28)–(29)): `continuous_squashMap`,
    `hasDerivAt_squashMap`, `strictMono_squashMap`, `tendsto_squashMap_atTop`,
    `tendsto_squashMap_atBot`, `range_squashMap`, `iSup_squashMap_groupContinuousObj`.
  - `\label{eq:sub_prob4}`, `\label{eq:sub_prob5}` (eqs. (30)–(32)):
    `isForestConnectedSusceptance_iff_existsUnique_tridiagMap`,
    `widebandForestSusceptanceBlock_tridiagMap`, `forestSumChannelGain_image_eq`,
    `iSup_squashMap_forestContinuousObj`.

## Formalization Notes

See `README.md#formalization-notes` regarding the open-interval image `(Bmin, Bmax)` of
`squashMap` and the concrete boundary non-attainment counterexamples
`exists_groupContinuousObj_no_unconstrained_maximizer` and
`exists_forestContinuousObj_no_unconstrained_maximizer`.
-/

public section

open Filter Set
open scoped BigOperators ComplexConjugate Matrix Topology

namespace Papers.arxiv_2405_07297

/-! ### Admittance-Parameter Channel Equivalence -/

/-- Algebraic identity rewriting the scattering-to-admittance transform
`(Y0 • 1 + Y)⁻¹ * (Y0 • 1 - Y)` as `(2 * Y0) • (Y + Y0 • 1)⁻¹ - 1` whenever `Y0 • 1 + Y` is
invertible. -/
theorem scatteringOfAdmittance_eq_two_mul_inv_sub_one {n : Type*} [Fintype n] [DecidableEq n]
    (Y0 : ℂ) (Y : Matrix n n ℂ)
    (hUnit : IsUnit (Y0 • (1 : Matrix n n ℂ) + Y)) :
    scatteringOfAdmittance Y0 Y =
      (2 * Y0) • (Y + Y0 • (1 : Matrix n n ℂ))⁻¹ - 1 := by
  have hdet : IsUnit (Y0 • (1 : Matrix n n ℂ) + Y).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hUnit
  let A : Matrix n n ℂ := Y0 • (1 : Matrix n n ℂ) + Y
  have hA_eq : Y + Y0 • (1 : Matrix n n ℂ) = A := add_comm _ _
  have hsub : Y0 • (1 : Matrix n n ℂ) - Y = (2 * Y0) • (1 : Matrix n n ℂ) - A := by
    dsimp only [A]
    rw [two_mul, add_smul]
    abel
  rw [scatteringOfAdmittance_def, hA_eq, hsub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
    Matrix.nonsing_inv_mul A hdet]

/-- Equivalence between the scattering-parameter and admittance-parameter SISO channel formulas on
an arbitrary finite index type `n` when `Y0 ≠ 0` and `Y0 • 1 + Y` is invertible. -/
theorem admittanceSisoChannel_eq_subcarrier {n : Type*} [Fintype n] [DecidableEq n]
    {Y0 : ℂ} (hY0 : Y0 ≠ 0) (Y : Matrix n n ℂ)
    (hUnit : IsUnit (Y0 • (1 : Matrix n n ℂ) + Y))
    (hRT : ℂ) (hRI hIT : n → ℂ) :
    hRT + dotProduct hRI (scatteringOfAdmittance Y0 Y *ᵥ hIT) =
      admittanceSisoChannel Y0 (admittanceChannelRT Y0 hRT hRI hIT)
        (admittanceChannelRI Y0 hRI) Y (admittanceChannelIT Y0 hIT) := by
  have h2Y0 : (2 : ℂ) * Y0 ≠ 0 := mul_ne_zero two_ne_zero hY0
  have hsmul0 : ((2 * Y0) • (Y + Y0 • (1 : Matrix n n ℂ))⁻¹) *ᵥ hIT =
      (2 * Y0) • ((Y + Y0 • (1 : Matrix n n ℂ))⁻¹ *ᵥ hIT) := by
    ext i; simp [Matrix.mulVec, dotProduct, mul_assoc, Finset.mul_sum]
  rw [scatteringOfAdmittance_eq_two_mul_inv_sub_one Y0 Y hUnit, Matrix.sub_mulVec,
    Matrix.one_mulVec, hsmul0, dotProduct_sub, dotProduct_smul,
    admittanceSisoChannel_def, admittanceChannelRT_def, admittanceChannelRI_def,
    admittanceChannelIT_def]
  have hdot1 : dotProduct (fun i ↦ -2 * Y0 * hRI i)
      ((Y + Y0 • (1 : Matrix n n ℂ))⁻¹ *ᵥ fun j ↦ -2 * Y0 * hIT j) =
      (2 * Y0) * (2 * Y0) *
        dotProduct hRI ((Y + Y0 • (1 : Matrix n n ℂ))⁻¹ *ᵥ hIT) := by
    have hsmul : (fun j ↦ -2 * Y0 * hIT j) = (-2 * Y0) • hIT := rfl
    have hsmul' : (fun i ↦ -2 * Y0 * hRI i) = (-2 * Y0) • hRI := rfl
    rw [hsmul, hsmul', Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      smul_eq_mul]
    ring
  rw [hdot1]
  change hRT + ((2 * Y0) * dotProduct hRI ((Y + Y0 • (1 : Matrix n n ℂ))⁻¹ *ᵥ hIT) -
    dotProduct hRI hIT) =
      (2 * Y0)⁻¹ * (-(-2 * Y0 * (hRT - dotProduct hRI hIT)) +
        (2 * Y0) * (2 * Y0) * dotProduct hRI ((Y + Y0 • (1 : Matrix n n ℂ))⁻¹ *ᵥ hIT))
  field_simp [h2Y0]
  ring

/-- Equivalence between `subcarrierChannel` and `admittanceSisoChannel` on `Fin M` when `Y0 ≠ 0`
and `Y0 • 1 + Y` is invertible. -/
theorem subcarrierChannel_eq_admittanceSisoChannel {M : ℕ}
    {Y0 : ℂ} (hY0 : Y0 ≠ 0) (Y : Matrix (Fin M) (Fin M) ℂ)
    (hUnit : IsUnit (Y0 • (1 : Matrix (Fin M) (Fin M) ℂ) + Y))
    (hRT : ℂ) (hRI hIT : Fin M → ℂ) :
    subcarrierChannel hRT hRI (scatteringOfAdmittance Y0 Y) hIT =
      admittanceSisoChannel Y0 (admittanceChannelRT Y0 hRT hRI hIT)
        (admittanceChannelRI Y0 hRI) Y (admittanceChannelIT Y0 hIT) := by
  rw [subcarrierChannel_def]
  exact admittanceSisoChannel_eq_subcarrier hY0 Y hUnit hRT hRI hIT

/-- Equivalence between `subcarrierChannel` on `Fin M` and `admittanceSisoChannel` on any
equivalent finite index type `n` (such as `Fin Mbar × Fin G`) under an equivalence `e : Fin M ≃ n`.
-/
theorem subcarrierChannel_reindex_eq_admittanceSisoChannel {M : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n] (e : Fin M ≃ n)
    {Y0 : ℂ} (hY0 : Y0 ≠ 0) (Y : Matrix n n ℂ)
    (hUnit : IsUnit (Y0 • (1 : Matrix n n ℂ) + Y))
    (hRT : ℂ) (hRI hIT : n → ℂ) :
    subcarrierChannel hRT (hRI ∘ e) (scatteringOfAdmittance Y0 (Y.submatrix e e)) (hIT ∘ e) =
      admittanceSisoChannel Y0 (admittanceChannelRT Y0 hRT hRI hIT)
        (admittanceChannelRI Y0 hRI) Y (admittanceChannelIT Y0 hIT) := by
  have hdot : ∀ (u v : n → ℂ), dotProduct (u ∘ e) (v ∘ e) = dotProduct u v := fun u v ↦
    e.sum_comp fun x ↦ u x * v x
  have hUnitSub : IsUnit (Y0 • (1 : Matrix (Fin M) (Fin M) ℂ) + Y.submatrix e e) := by
    have hre : Y0 • (1 : Matrix (Fin M) (Fin M) ℂ) + Y.submatrix e e =
        (Y0 • (1 : Matrix n n ℂ) + Y).submatrix e e := by
      ext i j
      simp [Matrix.submatrix_apply, Matrix.one_apply]
    rw [hre, Matrix.isUnit_iff_isUnit_det]
    rw [Matrix.isUnit_iff_isUnit_det] at hUnit
    change IsUnit ((Y0 • (1 : Matrix n n ℂ) + Y).reindex e.symm e.symm).det
    rw [Matrix.det_reindex_self]
    exact hUnit
  rw [subcarrierChannel_eq_admittanceSisoChannel hY0 (Y.submatrix e e) hUnitSub hRT
    (hRI ∘ e) (hIT ∘ e), admittanceSisoChannel_def, admittanceSisoChannel_def]
  have hRT_eq : admittanceChannelRT Y0 hRT (hRI ∘ e) (hIT ∘ e) =
      admittanceChannelRT Y0 hRT hRI hIT := by
    rw [admittanceChannelRT_def, admittanceChannelRT_def, hdot]
  have hinv : (Y.submatrix e e + Y0 • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ =
      (Y + Y0 • (1 : Matrix n n ℂ))⁻¹.submatrix e e := by
    have hre : Y.submatrix e e + Y0 • (1 : Matrix (Fin M) (Fin M) ℂ) =
        (Y + Y0 • (1 : Matrix n n ℂ)).submatrix e e := by
      ext i j
      simp [Matrix.submatrix_apply, Matrix.one_apply]
    rw [hre, Matrix.inv_submatrix_equiv]
  have hmv : (Y + Y0 • (1 : Matrix n n ℂ))⁻¹.submatrix e e *ᵥ admittanceChannelIT Y0 (hIT ∘ e) =
      ((Y + Y0 • (1 : Matrix n n ℂ))⁻¹ *ᵥ admittanceChannelIT Y0 hIT) ∘ e := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply,
      admittanceChannelIT_apply]
    exact e.sum_comp fun j ↦ (Y + Y0 • (1 : Matrix n n ℂ))⁻¹ (e i) j * (-2 * Y0 * hIT j)
  have hRI_eq : admittanceChannelRI Y0 (hRI ∘ e) = admittanceChannelRI Y0 hRI ∘ e := by
    ext i; simp [admittanceChannelRI_apply]
  rw [hRT_eq, hinv, hmv, hRI_eq, hdot]

/-! ### Stage 1: Jensen Rate Bound and Block-Diagonal Channel Gain Decomposition -/

/-- Jensen's inequality upper bound on the average OFDM rate in terms of the arithmetic mean of the
subcarrier SNRs. -/
theorem averageRate_le_jensen {N : ℕ} [NeZero N] {sigmaSq : ℝ} (hsigma : 0 < sigmaSq)
    {p : Fin N → ℝ} (hp : ∀ n, 0 ≤ p n) (h : Fin N → ℂ) :
    averageRate sigmaSq p h ≤
      Real.logb 2 (1 + (N : ℝ)⁻¹ * ∑ n : Fin N, p n * ‖h n‖ ^ 2 / sigmaSq) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hw_nonneg : ∀ n ∈ (Finset.univ : Finset (Fin N)), (0 : ℝ) ≤ (N : ℝ)⁻¹ :=
    fun _ _ ↦ inv_nonneg.mpr hN_pos.le
  have hw_sum : ∑ _n : Fin N, (N : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, Finset.card_univ, mul_inv_cancel₀ hN_pos.ne']
  have hz_mem : ∀ n ∈ (Finset.univ : Finset (Fin N)),
      1 + p n * ‖h n‖ ^ 2 / sigmaSq ∈ Set.Ioi (0 : ℝ) := fun n _ ↦ by
    have hterm : 0 ≤ p n * ‖h n‖ ^ 2 / sigmaSq :=
      div_nonneg (mul_nonneg (hp n) (sq_nonneg _)) hsigma.le
    simp only [Set.mem_Ioi]
    positivity
  have hjensen := strictConcaveOn_log_Ioi.concaveOn.le_map_sum hw_nonneg hw_sum hz_mem
  have hsum_eq : ∑ n : Fin N, (N : ℝ)⁻¹ * (1 + p n * ‖h n‖ ^ 2 / sigmaSq) =
      1 + (N : ℝ)⁻¹ * ∑ n : Fin N, p n * ‖h n‖ ^ 2 / sigmaSq := by
    simp_rw [mul_add, mul_one, Finset.sum_add_distrib, hw_sum, ← Finset.mul_sum]
  simp only [smul_eq_mul] at hjensen
  rw [hsum_eq] at hjensen
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [averageRate_def, Finset.mul_sum]
  simp_rw [Real.logb]
  have hdiv_sum : ∑ n : Fin N, (N : ℝ)⁻¹ * (Real.log (1 + p n * ‖h n‖ ^ 2 / sigmaSq) / Real.log 2) =
      (∑ n : Fin N, (N : ℝ)⁻¹ * Real.log (1 + p n * ‖h n‖ ^ 2 / sigmaSq)) / Real.log 2 := by
    simp_rw [mul_div_assoc', ← Finset.sum_div]
  rw [hdiv_sum]
  exact div_le_div_of_nonneg_right hjensen hlog2.le

/-- Jensen's inequality rate upper bound specialized to uniform power allocation `p n = P / N`. -/
theorem averageRate_equalPower_le {N : ℕ} [NeZero N] {sigmaSq P : ℝ}
    (hsigma : 0 < sigmaSq) (hP : 0 ≤ P) (h : Fin N → ℂ) :
    averageRate sigmaSq (fun _ ↦ P / (N : ℝ)) h ≤
      Real.logb 2 (1 + P / ((N : ℝ) ^ 2 * sigmaSq) * ∑ n : Fin N, ‖h n‖ ^ 2) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hp : ∀ _ : Fin N, 0 ≤ P / (N : ℝ) := fun _ ↦ div_nonneg hP hN_pos.le
  have hle := averageRate_le_jensen hsigma hp h
  have hrew : (N : ℝ)⁻¹ * ∑ n : Fin N, (P / (N : ℝ)) * ‖h n‖ ^ 2 / sigmaSq =
      P / ((N : ℝ) ^ 2 * sigmaSq) * ∑ n : Fin N, ‖h n‖ ^ 2 := by
    have hterm : ∀ n : Fin N, (P / (N : ℝ)) * ‖h n‖ ^ 2 / sigmaSq =
        (P / (N : ℝ) / sigmaSq) * ‖h n‖ ^ 2 := fun n ↦ by ring
    simp_rw [hterm, ← Finset.mul_sum]
    ring
  rwa [hrew] at hle

/-- For positive total power `P` and noise variance `sigmaSq`, the equal-power Jensen upper bound
is strictly increasing in the sum channel gain `∑ n, ‖h n‖ ^ 2` on `[0, ∞)`. -/
theorem strictMonoOn_equalPowerJensenBound {N : ℕ} [NeZero N] {sigmaSq P : ℝ}
    (hsigma : 0 < sigmaSq) (hP : 0 < P) :
    StrictMonoOn (fun S : ℝ ↦ Real.logb 2 (1 + P / ((N : ℝ) ^ 2 * sigmaSq) * S)) (Set.Ici 0) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hcoeff : 0 < P / ((N : ℝ) ^ 2 * sigmaSq) := by positivity
  intro S₁ hS₁ S₂ hS₂ hlt
  have h1 : 0 < 1 + P / ((N : ℝ) ^ 2 * sigmaSq) * S₁ := by
    have : 0 ≤ P / ((N : ℝ) ^ 2 * sigmaSq) * S₁ := mul_nonneg hcoeff.le hS₁
    linarith
  have h2 : 1 + P / ((N : ℝ) ^ 2 * sigmaSq) * S₁ < 1 + P / ((N : ℝ) ^ 2 * sigmaSq) * S₂ := by
    linarith [mul_lt_mul_of_pos_left hlt hcoeff]
  exact Real.logb_lt_logb one_lt_two h1 h2

/-- Comparing the equal-power Jensen upper bound across two channel vectors is equivalent to
comparing their sum channel gains `∑ n, ‖h n‖ ^ 2`. -/
theorem equalPowerJensenBound_le_iff {N : ℕ} [NeZero N] {sigmaSq P : ℝ}
    (hsigma : 0 < sigmaSq) (hP : 0 < P) (h₁ h₂ : Fin N → ℂ) :
    Real.logb 2 (1 + (N : ℝ)⁻¹ * ∑ n : Fin N, (P / (N : ℝ)) * ‖h₁ n‖ ^ 2 / sigmaSq) ≤
      Real.logb 2 (1 + (N : ℝ)⁻¹ * ∑ n : Fin N, (P / (N : ℝ)) * ‖h₂ n‖ ^ 2 / sigmaSq) ↔
      ∑ n : Fin N, ‖h₁ n‖ ^ 2 ≤ ∑ n : Fin N, ‖h₂ n‖ ^ 2 := by
  have hrew : ∀ h : Fin N → ℂ,
      (N : ℝ)⁻¹ * ∑ n : Fin N, (P / (N : ℝ)) * ‖h n‖ ^ 2 / sigmaSq =
        P / ((N : ℝ) ^ 2 * sigmaSq) * ∑ n : Fin N, ‖h n‖ ^ 2 := fun h ↦ by
    have hterm : ∀ n : Fin N, (P / (N : ℝ)) * ‖h n‖ ^ 2 / sigmaSq =
        (P / (N : ℝ) / sigmaSq) * ‖h n‖ ^ 2 := fun n ↦ by ring
    simp_rw [hterm, ← Finset.mul_sum]
    ring
  rw [hrew h₁, hrew h₂]
  have hs1 : 0 ≤ ∑ n : Fin N, ‖h₁ n‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hs2 : 0 ≤ ∑ n : Fin N, ‖h₂ n‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact (strictMonoOn_equalPowerJensenBound hsigma hP).le_iff_le hs1 hs2

/-- For any real symmetric matrix `B` and nonzero real characteristic admittance `Y0`, the
determinant of `I • B + Y0 • 1` is a unit in `ℂ`. -/
theorem isUnit_det_I_smul_ofReal_add_smul_one {m : Type*} [Fintype m] [DecidableEq m]
    {Y0 : ℝ} (hY0 : Y0 ≠ 0) {B : Matrix m m ℝ} (hB : B.IsSymm) :
    IsUnit (Complex.I • B.map Complex.ofReal + (Y0 : ℂ) • (1 : Matrix m m ℂ)).det := by
  let A : Matrix m m ℂ := (-(Y0 : ℝ)⁻¹ : ℂ) • B.map Complex.ofReal
  have hA : A.IsHermitian := by
    ext i j
    have hsym : B j i = B i j := congrArg (fun M : Matrix m m ℝ ↦ M i j) hB.eq
    simp [A, hsym]
  have hunitA : IsUnit (1 - Complex.I • A).det := hA.isUnit_det_one_sub_I_smul
  have hY0C : (Y0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY0
  have hfac : Complex.I • B.map Complex.ofReal + (Y0 : ℂ) • (1 : Matrix m m ℂ) =
      (Y0 : ℂ) • (1 - Complex.I • A) := by
    dsimp only [A]
    rw [smul_sub, smul_smul, smul_smul]
    have hmul : (Y0 : ℂ) * Complex.I * (-(Y0 : ℝ)⁻¹ : ℂ) = -Complex.I := by
      simp only [Complex.ofReal_inv]
      field_simp [hY0C]
    rw [hmul, neg_smul, sub_neg_eq_add, add_comm]
  rw [hfac, Matrix.det_smul]
  exact ((isUnit_iff_ne_zero.mpr hY0C).pow _).mul hunitA

/-- For any real symmetric matrix `B` and nonzero real characteristic admittance `Y0`, the matrix
`I • B + Y0 • 1` is a unit in `Matrix m m ℂ`. -/
theorem isUnit_I_smul_ofReal_add_smul_one {m : Type*} [Fintype m] [DecidableEq m]
    {Y0 : ℝ} (hY0 : Y0 ≠ 0) {B : Matrix m m ℝ} (hB : B.IsSymm) :
    IsUnit (Complex.I • B.map Complex.ofReal + (Y0 : ℂ) • (1 : Matrix m m ℂ)) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_I_smul_ofReal_add_smul_one hY0 hB)

/-- Inversion of a block-diagonal purely imaginary admittance matrix shifted by `Y0 • 1`
commutes with `Matrix.blockDiagonal` when every real symmetric block is invertible after shifting.
-/
theorem blockDiagonal_I_smul_add_smul_one_inv {G Mbar : ℕ} {Y0 : ℝ} (hY0 : Y0 ≠ 0)
    (B : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℝ) (hB : ∀ g, (B g).IsSymm) :
    (Matrix.blockDiagonal (fun g ↦ Complex.I • (B g).map Complex.ofReal) +
      (Y0 : ℂ) • (1 : Matrix (Fin Mbar × Fin G) (Fin Mbar × Fin G) ℂ))⁻¹ =
      Matrix.blockDiagonal (fun g ↦
        (Complex.I • (B g).map Complex.ofReal + (Y0 : ℂ) • (1 : Matrix (Fin Mbar) (Fin Mbar) ℂ))⁻¹)
    := by
  let D : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ :=
    fun g ↦ Complex.I • (B g).map Complex.ofReal + (Y0 : ℂ) • (1 : Matrix (Fin Mbar) (Fin Mbar) ℂ)
  have hsum : Matrix.blockDiagonal (fun g ↦ Complex.I • (B g).map Complex.ofReal) +
      (Y0 : ℂ) • (1 : Matrix (Fin Mbar × Fin G) (Fin Mbar × Fin G) ℂ) =
      Matrix.blockDiagonal D := by
    ext ⟨i, g⟩ ⟨j, g'⟩
    simp only [D, Matrix.add_apply, Matrix.blockDiagonal_apply, Matrix.smul_apply,
      Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
    split_ifs <;> simp_all
  rw [hsum]
  refine Matrix.inv_eq_right_inv ?_
  change Matrix.blockDiagonal D * Matrix.blockDiagonal (fun g ↦ (D g)⁻¹) = 1
  rw [← Matrix.blockDiagonal_mul]
  have hmul : (fun g ↦ D g * (D g)⁻¹) = fun _ ↦ (1 : Matrix (Fin Mbar) (Fin Mbar) ℂ) := by
    funext g
    exact Matrix.mul_nonsing_inv (D g) (isUnit_det_I_smul_ofReal_add_smul_one hY0 (hB g))
  rw [hmul]
  exact Matrix.blockDiagonal_one

private lemma dotProduct_blockDiagonal_mulVec {G Mbar : ℕ}
    (M : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) (u v : Fin Mbar × Fin G → ℂ) :
    dotProduct u (Matrix.blockDiagonal M *ᵥ v) =
      ∑ g : Fin G, dotProduct (fun m ↦ u (m, g)) (M g *ᵥ fun m ↦ v (m, g)) := by
  have hmv : ∀ (m : Fin Mbar) (g : Fin G),
      (Matrix.blockDiagonal M *ᵥ v) (m, g) = (M g *ᵥ fun m' ↦ v (m', g)) m := by
    intro m g
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply,
      ite_mul, zero_mul]
  simp only [dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hmv m g]

/-- Block-diagonal decomposition of the scaled sum channel gain
`∑ n, ‖2 * Y0 * admittanceSisoChannel ...‖ ^ 2` into `blockSumChannelGain`. -/
theorem sum_norm_sq_admittanceSisoChannel_blockDiagonal {N G Mbar : ℕ} {Y0 : ℝ} (hY0 : Y0 ≠ 0)
    (yRT : Fin N → ℂ) (yRI yIT : Fin N → Fin Mbar × Fin G → ℂ)
    (B : Fin N → Fin G → Matrix (Fin Mbar) (Fin Mbar) ℝ)
    (hB : ∀ n g, (B n g).IsSymm) :
    ∑ n : Fin N,
      ‖2 * (Y0 : ℂ) *
        admittanceSisoChannel (Y0 : ℂ) (yRT n) (yRI n)
          (Matrix.blockDiagonal fun g ↦ Complex.I • (B n g).map Complex.ofReal) (yIT n)‖ ^ 2 =
      blockSumChannelGain (Y0 : ℂ) yRT (fun n g m ↦ yRI n (m, g))
        (fun n g m ↦ yIT n (m, g)) B := by
  have h2Y0 : (2 : ℂ) * (Y0 : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hY0)
  rw [blockSumChannelGain_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [admittanceSisoChannel_def, ← mul_assoc, mul_inv_cancel₀ h2Y0, one_mul,
    blockDiagonal_I_smul_add_smul_one_inv hY0 (B n) (hB n), dotProduct_blockDiagonal_mulVec]

/-- Unscaled sum channel gain `∑ n, ‖admittanceSisoChannel ...‖ ^ 2` expressed as
`(4 * Y0 ^ 2)⁻¹ * blockSumChannelGain ...`. -/
theorem sum_norm_sq_admittanceSisoChannel_eq_mul_blockSumChannelGain {N G Mbar : ℕ} {Y0 : ℝ}
    (hY0 : Y0 ≠ 0) (yRT : Fin N → ℂ) (yRI yIT : Fin N → Fin Mbar × Fin G → ℂ)
    (B : Fin N → Fin G → Matrix (Fin Mbar) (Fin Mbar) ℝ)
    (hB : ∀ n g, (B n g).IsSymm) :
    ∑ n : Fin N,
      ‖admittanceSisoChannel (Y0 : ℂ) (yRT n) (yRI n)
        (Matrix.blockDiagonal fun g ↦ Complex.I • (B n g).map Complex.ofReal) (yIT n)‖ ^ 2 =
      (4 * Y0 ^ 2)⁻¹ *
        blockSumChannelGain (Y0 : ℂ) yRT (fun n g m ↦ yRI n (m, g))
          (fun n g m ↦ yIT n (m, g)) B := by
  rw [← sum_norm_sq_admittanceSisoChannel_blockDiagonal hY0 yRT yRI yIT B hB, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hnorm : ‖2 * (Y0 : ℂ)‖ ^ 2 = 4 * Y0 ^ 2 := by
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [norm_mul, mul_pow, hnorm]
  have h4Y0 : 4 * Y0 ^ 2 ≠ 0 := by positivity
  field_simp [h4Y0]

/-! ### Stage 2: Water-Filling Power Allocation Optimality -/

/-- On every active subcarrier `h n ≠ 0`, `waterFillingPower sigmaSq mu (h n)` agrees with
`Optimization.waterfillingAlloc` at unit weights, channel gains `‖h k‖ ^ 2 / sigmaSq`, and dual
water level `1 / mu`. -/
theorem waterFillingPower_eq_waterfillingAlloc {N : ℕ} (sigmaSq mu : ℝ)
    (h : Fin N → ℂ) {n : Fin N} (hn : h n ≠ 0) :
    waterFillingPower sigmaSq mu (h n) =
      Optimization.waterfillingAlloc (fun _ ↦ 1) (fun k ↦ ‖h k‖ ^ 2 / sigmaSq) (1 / mu) n := by
  rw [waterFillingPower_def, ite_eq_right_iff.mpr fun h' ↦ absurd h' hn,
    Optimization.waterfillingAlloc_apply, one_div_one_div, one_div_div]

private lemma averageRate_eq_inv_mul_sum_active {N : ℕ} (sigmaSq : ℝ) (p : Fin N → ℝ)
    (h : Fin N → ℂ) :
    averageRate sigmaSq p h =
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.univ.filter (fun k ↦ h k ≠ 0),
        1 * Real.logb 2 (1 + (‖h n‖ ^ 2 / sigmaSq) * p n) := by
  rw [averageRate_def]
  congr 1
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N))
    (fun k ↦ h k ≠ 0) (fun n ↦ Real.logb 2 (1 + p n * ‖h n‖ ^ 2 / sigmaSq))
  have hzero : ∑ n ∈ Finset.univ.filter (fun k ↦ ¬ h k ≠ 0),
      Real.logb 2 (1 + p n * ‖h n‖ ^ 2 / sigmaSq) = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, not_not, true_and] at hn
    simp [hn]
  rw [hzero, add_zero] at hsplit
  rw [← hsplit]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [one_mul, mul_comm (‖h n‖ ^ 2 / sigmaSq) (p n), mul_div_assoc']

/-- Existence and uniqueness of a positive water level `mu > 0` such that the water-filling
allocation `fun n ↦ waterFillingPower sigmaSq mu (h n)` saturates the total power budget `P` and
globally maximizes `averageRate` over the simplex/budget-capped nonnegative orthant, whenever at
least one subcarrier is nonzero. -/
theorem exists_waterFilling_isMaxOn_averageRate {N : ℕ} {sigmaSq P : ℝ}
    (hsigma : 0 < sigmaSq) (hP : 0 < P) (h : Fin N → ℂ) (hne : ∃ n, h n ≠ 0) :
    ∃! mu : ℝ, 0 < mu ∧
      (∀ n, 0 ≤ waterFillingPower sigmaSq mu (h n)) ∧
      (∑ n : Fin N, waterFillingPower sigmaSq mu (h n) = P) ∧
      IsMaxOn (fun p ↦ averageRate sigmaSq p h)
        {p : Fin N → ℝ | (∀ n, 0 ≤ p n) ∧ ∑ n : Fin N, p n ≤ P}
        (fun n ↦ waterFillingPower sigmaSq mu (h n)) := by
  let s : Finset (Fin N) := Finset.univ.filter (fun n ↦ h n ≠ 0)
  have hs : s.Nonempty := by
    obtain ⟨n₀, hn₀⟩ := hne
    exact ⟨n₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn₀⟩⟩
  let w : Fin N → ℝ := fun _ ↦ 1
  let g : Fin N → ℝ := fun n ↦ ‖h n‖ ^ 2 / sigmaSq
  have hw : ∀ n ∈ s, 0 < w n := fun _ _ ↦ one_pos
  have hg : ∀ n ∈ s, 0 < g n := fun n hn ↦ by
    have hn' : h n ≠ 0 := (Finset.mem_filter.mp hn).2
    exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr hn')) hsigma
  obtain ⟨lam, ⟨hlam_pos, hlam_tot⟩, hlam_uniq⟩ :=
    Optimization.existsUnique_waterLevel hs hw hg hP
  have hsum_eq : ∀ mu : ℝ,
      ∑ n : Fin N, waterFillingPower sigmaSq mu (h n) =
        Optimization.waterLevelTotal w g s (1 / mu) := by
    intro mu
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N))
      (fun k ↦ h k ≠ 0) (fun n ↦ waterFillingPower sigmaSq mu (h n))
    have hzero : ∑ n ∈ Finset.univ.filter (fun k ↦ ¬ h k ≠ 0),
        waterFillingPower sigmaSq mu (h n) = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, not_not, true_and] at hn
      rw [waterFillingPower_def, ite_eq_left_iff.mpr fun h' ↦ absurd hn h']
    rw [hzero, add_zero] at hsplit
    rw [← hsplit, Optimization.waterLevelTotal_def]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn' : h n ≠ 0 := (Finset.mem_filter.mp hn).2
    rw [waterFillingPower_eq_waterfillingAlloc sigmaSq mu h hn',
      Optimization.waterfillingAlloc_apply]
  refine ⟨1 / lam, ⟨one_div_pos.mpr hlam_pos, ?_, ?_, ?_⟩, ?_⟩
  · intro n
    rw [waterFillingPower_def]
    split_ifs
    · exact le_rfl
    · exact le_max_left _ _
  · rw [hsum_eq (1 / lam), one_div_one_div, hlam_tot]
  · intro p hp
    change averageRate sigmaSq p h ≤
      averageRate sigmaSq (fun n ↦ waterFillingPower sigmaSq (1 / lam) (h n)) h
    rw [averageRate_eq_inv_mul_sum_active, averageRate_eq_inv_mul_sum_active]
    have hN_nonneg : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
    refine mul_le_mul_of_nonneg_left ?_ hN_nonneg
    have hp_s : p ∈ {q : Fin N → ℝ | (∀ n ∈ s, 0 ≤ q n) ∧ ∑ n ∈ s, q n ≤ P} := by
      refine ⟨fun n _ ↦ hp.1 n, ?_⟩
      exact (Finset.sum_le_univ_sum_of_nonneg hp.1).trans hp.2
    have hwf_max := Optimization.isMaxOn_waterfillingAlloc_logb hw hg hlam_pos hlam_tot hp_s
    change ∑ n ∈ s, w n * Real.logb 2 (1 + g n * p n) ≤
      ∑ n ∈ s, w n * Real.logb 2 (1 + g n * Optimization.waterfillingAlloc w g lam n) at hwf_max
    refine hwf_max.trans_eq (Finset.sum_congr rfl fun n hn ↦ ?_)
    have hn' : h n ≠ 0 := (Finset.mem_filter.mp hn).2
    rw [waterFillingPower_eq_waterfillingAlloc sigmaSq (1 / lam) h hn', one_div_one_div]
  · intro mu' ⟨hmu'_pos, _, hmu'_sum, _⟩
    have htot' : Optimization.waterLevelTotal w g s (1 / mu') = P := by
      rw [← hsum_eq mu', hmu'_sum]
    have hlam' : 1 / mu' = lam := hlam_uniq (1 / mu') ⟨one_div_pos.mpr hmu'_pos, htot'⟩
    calc mu' = 1 / (1 / mu') := (one_div_one_div mu').symm
      _ = 1 / lam := by rw [hlam']

/-- When all subcarriers are active (`∀ n, h n ≠ 0`), any feasible maximizer of `averageRate`
at the power budget `P` equals the water-filling allocation on every subcarrier. -/
theorem eq_waterFilling_of_isMaxOn_averageRate {N : ℕ} [NeZero N] {sigmaSq P mu : ℝ}
    (hsigma : 0 < sigmaSq) (hmu : 0 < mu) {h : Fin N → ℂ} (hactive : ∀ n, h n ≠ 0)
    (hsum : ∑ n : Fin N, waterFillingPower sigmaSq mu (h n) = P)
    {p : Fin N → ℝ} (hp : p ∈ {q : Fin N → ℝ | (∀ n, 0 ≤ q n) ∧ ∑ n : Fin N, q n ≤ P})
    (hmax : IsMaxOn (fun q ↦ averageRate sigmaSq q h)
      {q : Fin N → ℝ | (∀ n, 0 ≤ q n) ∧ ∑ n : Fin N, q n ≤ P} p) :
    p = fun n ↦ waterFillingPower sigmaSq mu (h n) := by
  let w : Fin N → ℝ := fun _ ↦ 1
  let g : Fin N → ℝ := fun n ↦ ‖h n‖ ^ 2 / sigmaSq
  have hw : ∀ n ∈ (Finset.univ : Finset (Fin N)), 0 < w n := fun _ _ ↦ one_pos
  have hg : ∀ n ∈ (Finset.univ : Finset (Fin N)), 0 < g n := fun n _ ↦
    div_pos (sq_pos_of_pos (norm_pos_iff.mpr (hactive n))) hsigma
  have hlam : 0 < 1 / mu := one_div_pos.mpr hmu
  have htot : Optimization.waterLevelTotal w g Finset.univ (1 / mu) = P := by
    rw [Optimization.waterLevelTotal_def, ← hsum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [waterFillingPower_eq_waterfillingAlloc sigmaSq mu h (hactive n),
      Optimization.waterfillingAlloc_apply]
  have hp' : p ∈ {q : Fin N → ℝ | (∀ n ∈ Finset.univ, 0 ≤ q n) ∧ ∑ n ∈ Finset.univ, q n ≤ P} :=
    ⟨fun n _ ↦ hp.1 n, hp.2⟩
  have hs_univ : Finset.univ.filter (fun k : Fin N ↦ h k ≠ 0) = Finset.univ :=
    Finset.filter_eq_self.mpr fun n _ ↦ hactive n
  have hN_pos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  have hmax' : IsMaxOn (fun q : Fin N → ℝ ↦ ∑ n ∈ Finset.univ, w n * Real.logb 2 (1 + g n * q n))
      {q : Fin N → ℝ | (∀ n ∈ Finset.univ, 0 ≤ q n) ∧ ∑ n ∈ Finset.univ, q n ≤ P} p := by
    intro q hq
    have hq_feas : q ∈ {r : Fin N → ℝ | (∀ n, 0 ≤ r n) ∧ ∑ n : Fin N, r n ≤ P} :=
      ⟨fun n ↦ hq.1 n (Finset.mem_univ n), hq.2⟩
    have hle := hmax hq_feas
    change averageRate sigmaSq q h ≤ averageRate sigmaSq p h at hle
    rw [averageRate_eq_inv_mul_sum_active, averageRate_eq_inv_mul_sum_active, hs_univ] at hle
    exact le_of_mul_le_mul_left hle hN_pos
  have heq := Optimization.eq_on_of_isMaxOn_waterfillingAlloc_logb hw hg hlam htot hp' hmax'
  funext n
  rw [heq (Finset.mem_univ n), waterFillingPower_eq_waterfillingAlloc sigmaSq mu h (hactive n)]

/-! ### Group-Connected and Forest-Connected Reparameterizations -/

/-- Symmetry of the packed lower-triangular index `triIdx`. -/
theorem triIdx_comm {Mbar : ℕ} (i i' : Fin Mbar) : triIdx i i' = triIdx i' i := by
  ext
  simp only [triIdx_def, max_comm, min_comm]

/-- Applying `unvec (duplicationMatrix Mbar *ᵥ b)` recovers entry `b (triIdx i i')`. -/
theorem unvec_duplicationMatrix_mulVec_apply {Mbar : ℕ} {R : Type*} [Semiring R]
    (b : Fin (Mbar * (Mbar + 1) / 2) → R) (i i' : Fin Mbar) :
    (unvec (duplicationMatrix (R := R) Mbar *ᵥ b)) i i' = b (triIdx i i') := by
  rw [unvec_apply, Matrix.mulVec, dotProduct]
  have hterm : ∀ l : Fin (Mbar * (Mbar + 1) / 2),
      duplicationMatrix (R := R) Mbar (i, i') l * b l =
        if triIdx i i' = l then b l else 0 := fun l ↦ by
    rw [duplicationMatrix_apply]
    split_ifs <;> simp
  simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Any matrix reconstructed from `duplicationMatrix Mbar *ᵥ b` via `unvec` is symmetric. -/
theorem unvec_duplicationMatrix_isSymm {Mbar : ℕ} {R : Type*} [Semiring R]
    (b : Fin (Mbar * (Mbar + 1) / 2) → R) :
    (unvec (duplicationMatrix (R := R) Mbar *ᵥ b)).IsSymm := by
  ext i i'
  simp only [Matrix.transpose_apply, unvec_duplicationMatrix_mulVec_apply, triIdx_comm]

private lemma sum_fin_succ (Mbar : ℕ) :
    ∑ i : Fin Mbar, ((i : ℕ) + 1) = Mbar * (Mbar + 1) / 2 := by
  induction Mbar with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hdiv : n * (n + 1) / 2 + (n + 1) = (n * (n + 1) + 2 * (n + 1)) / 2 := by omega
    have hmul : n * (n + 1) + 2 * (n + 1) = (n + 1) * (n + 1 + 1) := by ring
    rw [hdiv, hmul]

/-- The packed index `triIdx` restricts to a bijection between the lower-triangular index pairs
`{(i, j) : Fin Mbar × Fin Mbar | j ≤ i}` and `Fin (Mbar * (Mbar + 1) / 2)`. -/
theorem triIdx_bijective_lowerTri (Mbar : ℕ) :
    Function.Bijective
      (fun p : {p : Fin Mbar × Fin Mbar // (p.2 : ℕ) ≤ (p.1 : ℕ)} ↦ triIdx p.1.1 p.1.2) := by
  have hinj : Function.Injective
      (fun p : {p : Fin Mbar × Fin Mbar // (p.2 : ℕ) ≤ (p.1 : ℕ)} ↦ triIdx p.1.1 p.1.2) := by
    rintro ⟨⟨i₁, j₁⟩, h₁⟩ ⟨⟨i₂, j₂⟩, h₂⟩ heq
    have hval := congrArg Fin.val heq
    simp only [triIdx_def, max_eq_left h₁, min_eq_right h₁, max_eq_left h₂,
      min_eq_right h₂] at hval
    have hlt_row : ∀ a b c d : ℕ, b ≤ a → a < c →
        a * (a + 1) / 2 + b < c * (c + 1) / 2 + d := by
      intro a b c d hba hac
      have h1 : a * (a + 1) / 2 + (a + 1) = (a + 1) * (a + 2) / 2 := by
        have hmul : a * (a + 1) + 2 * (a + 1) = (a + 1) * (a + 2) := by ring
        omega
      have h2 : (a + 1) * (a + 2) ≤ c * (c + 1) := Nat.mul_le_mul hac (by omega)
      have h3 : (a + 1) * (a + 2) / 2 ≤ c * (c + 1) / 2 := Nat.div_le_div_right h2
      omega
    rcases lt_trichotomy (i₁ : ℕ) (i₂ : ℕ) with hi | hi | hi
    · exact absurd hval (hlt_row i₁ j₁ i₂ j₂ h₁ hi).ne
    · have hj : (j₁ : ℕ) = (j₂ : ℕ) := by
        rw [hi] at hval
        omega
      exact Subtype.ext (Prod.ext (Fin.ext hi) (Fin.ext hj))
    · exact absurd hval.symm (hlt_row i₂ j₂ i₁ j₁ h₂ hi).ne
  have heq_sigma : {p : Fin Mbar × Fin Mbar // (p.2 : ℕ) ≤ (p.1 : ℕ)} ≃
      Σ i : Fin Mbar, Fin ((i : ℕ) + 1) :=
    { toFun := fun ⟨⟨i, j⟩, hij⟩ ↦ ⟨i, ⟨j, Nat.lt_succ_of_le hij⟩⟩
      invFun := fun ⟨i, j⟩ ↦ ⟨(i, ⟨j, by omega⟩), by simp; omega⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hcard : Fintype.card {p : Fin Mbar × Fin Mbar // (p.2 : ℕ) ≤ (p.1 : ℕ)} =
      Mbar * (Mbar + 1) / 2 := by
    rw [Fintype.card_congr heq_sigma, Fintype.card_sigma]
    simp_rw [Fintype.card_fin, sum_fin_succ]
  exact (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hinj, by rw [hcard, Fintype.card_fin]⟩

/-- A matrix `Bbar` satisfies `IsGroupConnectedSusceptance Bmin Bmax Bbar` if and only if it is
uniquely parameterized as `unvec (duplicationMatrix Mbar *ᵥ b)` for a packed vector `b` with
entries in `[Bmin, Bmax]`. -/
theorem isGroupConnectedSusceptance_iff_existsUnique_duplication {Mbar : ℕ}
    (Bmin Bmax : ℝ) (Bbar : Matrix (Fin Mbar) (Fin Mbar) ℝ) :
    IsGroupConnectedSusceptance Bmin Bmax Bbar ↔
      ∃! b : Fin (Mbar * (Mbar + 1) / 2) → ℝ,
        (∀ l, b l ∈ Set.Icc Bmin Bmax) ∧
        Bbar = unvec (duplicationMatrix (R := ℝ) Mbar *ᵥ b) := by
  let e := Equiv.ofBijective _ (triIdx_bijective_lowerTri Mbar)
  constructor
  · intro hBbar
    rw [isGroupConnectedSusceptance_iff] at hBbar
    let b : Fin (Mbar * (Mbar + 1) / 2) → ℝ := fun l ↦
      let p := e.symm l
      Bbar p.1.1 p.1.2
    refine ⟨b, ⟨fun l ↦ hBbar.2 _ _, ?_⟩, ?_⟩
    · ext i i'
      rw [unvec_duplicationMatrix_mulVec_apply]
      rcases le_total (i' : ℕ) (i : ℕ) with hle | hle
      · have he : triIdx i i' = e ⟨(i, i'), hle⟩ := rfl
        dsimp only [b]
        rw [he, e.symm_apply_apply]
      · have he : triIdx i' i = e ⟨(i', i), hle⟩ := rfl
        dsimp only [b]
        rw [triIdx_comm, he, e.symm_apply_apply]
        exact congrArg (fun M : Matrix (Fin Mbar) (Fin Mbar) ℝ ↦ M i i') hBbar.1.eq.symm
    · intro b' ⟨_, hb'⟩
      funext l
      obtain ⟨⟨⟨i, i'⟩, hle⟩, hl⟩ := (triIdx_bijective_lowerTri Mbar).2 l
      have hidx : triIdx i i' = l := hl
      calc b' l = b' (triIdx i i') := by rw [hidx]
        _ = Bbar i i' := by rw [hb', unvec_duplicationMatrix_mulVec_apply]
        _ = b (triIdx i i') := by
          have he : triIdx i i' = e ⟨(i, i'), hle⟩ := rfl
          dsimp only [b]
          rw [he, e.symm_apply_apply]
        _ = b l := by rw [hidx]
  · rintro ⟨b, ⟨hb_icc, rfl⟩, _⟩
    rw [isGroupConnectedSusceptance_iff]
    refine ⟨unvec_duplicationMatrix_isSymm b, fun m m' ↦ ?_⟩
    rw [unvec_duplicationMatrix_mulVec_apply]
    exact hb_icc (triIdx m m')

/-- Wideband linear frequency dependence commutes with `groupLaplacian` and `duplicationMatrix`.
-/
theorem widebandGroupSusceptanceBlock_duplication {Mbar : ℕ}
    (alpha1 beta1 alpha2 beta2 omega : ℝ) (bc : Fin (Mbar * (Mbar + 1) / 2) → ℝ) :
    widebandGroupSusceptanceBlock alpha1 beta1 alpha2 beta2 omega
        (unvec (duplicationMatrix (R := ℝ) Mbar *ᵥ bc)) =
      groupLaplacian (unvec (duplicationMatrix (R := ℝ) Mbar *ᵥ
        fun l ↦ linearSusceptance alpha1 beta1 alpha2 beta2 (bc l) omega)) := by
  rw [widebandGroupSusceptanceBlock_def]
  congr 1
  ext m m'
  rw [widebandGroupComponent_apply, unvec_duplicationMatrix_mulVec_apply,
    unvec_duplicationMatrix_mulVec_apply, linearSusceptance_apply]

private lemma unvec_duplicationMatrix_mem_groupConnected {Mbar : ℕ} {Bmin Bmax : ℝ}
    {b : Fin (Mbar * (Mbar + 1) / 2) → ℝ} (hb : ∀ l, b l ∈ Set.Icc Bmin Bmax) :
    IsGroupConnectedSusceptance Bmin Bmax (unvec (duplicationMatrix (R := ℝ) Mbar *ᵥ b)) := by
  rw [isGroupConnectedSusceptance_iff]
  refine ⟨unvec_duplicationMatrix_isSymm b, fun m m' ↦ ?_⟩
  rw [unvec_duplicationMatrix_mulVec_apply]
  exact hb (triIdx m m')

/-- Equality of feasible objective-value images between the matrix-valued group-connected
sum-channel-gain problem and the packed vector formulation `groupContinuousObj`. -/
theorem groupSumChannelGain_image_eq {N G Mbar : ℕ}
    (alpha1 beta1 alpha2 beta2 Bmin Bmax : ℝ) (omega : Fin N → ℝ) (Y0 : ℂ)
    (yRT : Fin N → ℂ) (yRI yIT : Fin N → Fin G → Fin Mbar → ℂ) :
    (fun Bc ↦ blockSumChannelGain Y0 yRT yRI yIT fun n g ↦
        widebandGroupSusceptanceBlock alpha1 beta1 alpha2 beta2 (omega n) (Bc g)) ''
      {Bc : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℝ |
        ∀ g, IsGroupConnectedSusceptance Bmin Bmax (Bc g)} =
      groupContinuousObj alpha1 beta1 alpha2 beta2 omega Y0 yRT yRI yIT ''
        {bc : Fin G → Fin (Mbar * (Mbar + 1) / 2) → ℝ |
          ∀ g l, bc g l ∈ Set.Icc Bmin Bmax} := by
  ext y
  constructor
  · rintro ⟨Bc, hBc, rfl⟩
    have hex : ∀ g, ∃ b : Fin (Mbar * (Mbar + 1) / 2) → ℝ,
        (∀ l, b l ∈ Set.Icc Bmin Bmax) ∧
        Bc g = unvec (duplicationMatrix (R := ℝ) Mbar *ᵥ b) := fun g ↦
      ((isGroupConnectedSusceptance_iff_existsUnique_duplication Bmin Bmax (Bc g)).mp
        (hBc g)).exists
    choose bc hbc_icc hbc_eq using hex
    refine ⟨bc, hbc_icc, ?_⟩
    rw [groupContinuousObj_def]
    congr 1
    funext n g
    rw [hbc_eq g, widebandGroupSusceptanceBlock_duplication]
  · rintro ⟨bc, hbc, rfl⟩
    refine ⟨fun g ↦ unvec (duplicationMatrix (R := ℝ) Mbar *ᵥ bc g),
      fun g ↦ unvec_duplicationMatrix_mem_groupConnected (hbc g), ?_⟩
    rw [groupContinuousObj_def]
    dsimp only
    congr 1
    funext n g
    exact widebandGroupSusceptanceBlock_duplication alpha1 beta1 alpha2 beta2 (omega n) (bc g)

/-- Every matrix produced by `tridiagMap` is symmetric. -/
theorem tridiagMap_isSymm {Mbar : ℕ} {R : Type*} [Zero R] (b : Fin (2 * Mbar - 1) → R) :
    (tridiagMap Mbar b).IsSymm := by
  ext m m'
  rw [Matrix.transpose_apply, tridiagMap_apply, tridiagMap_apply]
  split_ifs <;> first | rfl | (congr 1; exact Fin.ext (by omega)) | (exfalso; omega)

/-- Any entry of `tridiagMap` with index distance `|(m : ℤ) - (m' : ℤ)| > 1` vanishes. -/
theorem tridiagMap_eq_zero_of_dist_gt_one {Mbar : ℕ} {R : Type*} [Zero R]
    (b : Fin (2 * Mbar - 1) → R) {m m' : Fin Mbar}
    (h : 1 < Int.natAbs ((m : ℤ) - (m' : ℤ))) :
    tridiagMap Mbar b m m' = 0 := by
  rw [tridiagMap_apply]
  split_ifs <;> try (exfalso; omega)
  rfl

/-- A matrix `Bbar` satisfies `IsForestConnectedSusceptance Bmin Bmax Bbar` if and only if it is
uniquely parameterized as `tridiagMap Mbar b` for a tridiagonal vector `b` with entries in
`[Bmin, Bmax]`. -/
theorem isForestConnectedSusceptance_iff_existsUnique_tridiagMap {Mbar : ℕ}
    (Bmin Bmax : ℝ) (Bbar : Matrix (Fin Mbar) (Fin Mbar) ℝ) :
    IsForestConnectedSusceptance Bmin Bmax Bbar ↔
      ∃! b : Fin (2 * Mbar - 1) → ℝ,
        (∀ l, b l ∈ Set.Icc Bmin Bmax) ∧ Bbar = tridiagMap Mbar b := by
  constructor
  · intro hBbar
    rw [isForestConnectedSusceptance_iff] at hBbar
    rcases hBbar with ⟨hsym, hzero, hicc⟩
    let b : Fin (2 * Mbar - 1) → ℝ := fun l ↦
      if hl : (l : ℕ) < Mbar then
        Bbar ⟨(l : ℕ), hl⟩ ⟨(l : ℕ), hl⟩
      else
        Bbar ⟨(l : ℕ) - Mbar, by have := l.isLt; omega⟩
          ⟨(l : ℕ) - Mbar + 1, by have := l.isLt; omega⟩
    refine ⟨b, ⟨fun l ↦ ?_, ?_⟩, ?_⟩
    · dsimp only [b]
      split_ifs with hl
      · exact hicc _ _ (by simp)
      · refine hicc _ _ ?_
        change Int.natAbs ((((l : ℕ) - Mbar : ℕ) : ℤ) - (((l : ℕ) - Mbar + 1 : ℕ) : ℤ)) ≤ 1
        omega
    · ext m m'
      rw [tridiagMap_apply]
      split_ifs with h0 h1 h2
      · have hm : m = m' := Fin.ext h0
        subst hm
        dsimp only [b]
        split_ifs with hl
        · rfl
        · exact absurd m.isLt hl
      · dsimp only [b]
        split_ifs with hl
        · omega
        · have hidx1 : (⟨(Mbar + (m : ℕ)) - Mbar, by omega⟩ : Fin Mbar) = m :=
            Fin.ext (by simp)
          have hidx2 : (⟨(Mbar + (m : ℕ)) - Mbar + 1, by omega⟩ : Fin Mbar) = m' :=
            Fin.ext (by simp; omega)
          rw [hidx1, hidx2]
      · dsimp only [b]
        split_ifs with hl
        · omega
        · have hidx1 : (⟨(Mbar + (m' : ℕ)) - Mbar, by omega⟩ : Fin Mbar) = m' :=
            Fin.ext (by simp)
          have hidx2 : (⟨(Mbar + (m' : ℕ)) - Mbar + 1, by omega⟩ : Fin Mbar) = m :=
            Fin.ext (by simp; omega)
          rw [hidx1, hidx2]
          exact congrArg (fun M : Matrix (Fin Mbar) (Fin Mbar) ℝ ↦ M m m') hsym.eq.symm
      · exact hzero m m' (by omega)
    · intro b' ⟨_, hb'⟩
      funext l
      by_cases hl : (l : ℕ) < Mbar
      · have hb_l : b l = Bbar ⟨(l : ℕ), hl⟩ ⟨(l : ℕ), hl⟩ := by
          dsimp only [b]; split_ifs; rfl
        have hb'_l : Bbar ⟨(l : ℕ), hl⟩ ⟨(l : ℕ), hl⟩ = b' l := by
          rw [hb', tridiagMap_apply]
          split_ifs with h0 <;> first | rfl | exact absurd rfl h0
        exact hb'_l.symm.trans hb_l.symm
      · have hlt := l.isLt
        have hb_l : b l = Bbar ⟨(l : ℕ) - Mbar, by omega⟩ ⟨(l : ℕ) - Mbar + 1, by omega⟩ := by
          dsimp only [b]; split_ifs; rfl
        have hb'_l : Bbar ⟨(l : ℕ) - Mbar, by omega⟩ ⟨(l : ℕ) - Mbar + 1, by omega⟩ = b' l := by
          rw [hb', tridiagMap_apply]
          split_ifs <;>
            first | (congr 1; exact Fin.ext (by simp; omega)) | (exfalso; dsimp at *; omega)
        exact hb'_l.symm.trans hb_l.symm
  · rintro ⟨b, ⟨hb_icc, rfl⟩, _⟩
    rw [isForestConnectedSusceptance_iff]
    refine ⟨tridiagMap_isSymm b, fun m m' h ↦ tridiagMap_eq_zero_of_dist_gt_one b h, ?_⟩
    intro m m' h
    rw [tridiagMap_apply]
    split_ifs with h0 h1 h2
    · exact hb_icc _
    · exact hb_icc _
    · exact hb_icc _
    · exfalso; omega

/-- Wideband linear frequency dependence commutes with `groupLaplacian` and `tridiagMap`. -/
theorem widebandForestSusceptanceBlock_tridiagMap {Mbar : ℕ}
    (alpha1 beta1 alpha2 beta2 omega : ℝ) (bc : Fin (2 * Mbar - 1) → ℝ) :
    widebandForestSusceptanceBlock alpha1 beta1 alpha2 beta2 omega (tridiagMap Mbar bc) =
      groupLaplacian (tridiagMap Mbar
        fun l ↦ linearSusceptance alpha1 beta1 alpha2 beta2 (bc l) omega) := by
  rw [widebandForestSusceptanceBlock_def]
  congr 1
  ext m m'
  rw [widebandForestComponent_apply]
  split_ifs with hdist
  · exact (tridiagMap_eq_zero_of_dist_gt_one _ hdist).symm
  · rw [tridiagMap_apply, tridiagMap_apply]
    split_ifs <;> try (exfalso; omega)
    all_goals simp [linearSusceptance_apply]

private lemma tridiagMap_mem_forestConnected {Mbar : ℕ} {Bmin Bmax : ℝ}
    {b : Fin (2 * Mbar - 1) → ℝ} (hb : ∀ l, b l ∈ Set.Icc Bmin Bmax) :
    IsForestConnectedSusceptance Bmin Bmax (tridiagMap Mbar b) := by
  rw [isForestConnectedSusceptance_iff]
  refine ⟨tridiagMap_isSymm b, fun m m' h ↦ tridiagMap_eq_zero_of_dist_gt_one b h, fun m m' h ↦ ?_⟩
  rw [tridiagMap_apply]
  split_ifs with h0 h1 h2
  · exact hb _
  · exact hb _
  · exact hb _
  · exfalso; omega

/-- Equality of feasible objective-value images between the matrix-valued forest-connected
sum-channel-gain problem and the packed vector formulation `forestContinuousObj`. -/
theorem forestSumChannelGain_image_eq {N G Mbar : ℕ}
    (alpha1 beta1 alpha2 beta2 Bmin Bmax : ℝ) (omega : Fin N → ℝ) (Y0 : ℂ)
    (yRT : Fin N → ℂ) (yRI yIT : Fin N → Fin G → Fin Mbar → ℂ) :
    (fun Bc ↦ blockSumChannelGain Y0 yRT yRI yIT fun n g ↦
        widebandForestSusceptanceBlock alpha1 beta1 alpha2 beta2 (omega n) (Bc g)) ''
      {Bc : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℝ |
        ∀ g, IsForestConnectedSusceptance Bmin Bmax (Bc g)} =
      forestContinuousObj alpha1 beta1 alpha2 beta2 omega Y0 yRT yRI yIT ''
        {bc : Fin G → Fin (2 * Mbar - 1) → ℝ | ∀ g l, bc g l ∈ Set.Icc Bmin Bmax} := by
  ext y
  constructor
  · rintro ⟨Bc, hBc, rfl⟩
    have hex : ∀ g, ∃ b : Fin (2 * Mbar - 1) → ℝ,
        (∀ l, b l ∈ Set.Icc Bmin Bmax) ∧ Bc g = tridiagMap Mbar b := fun g ↦
      ((isForestConnectedSusceptance_iff_existsUnique_tridiagMap Bmin Bmax (Bc g)).mp
        (hBc g)).exists
    choose bc hbc_icc hbc_eq using hex
    refine ⟨bc, hbc_icc, ?_⟩
    rw [forestContinuousObj_def]
    congr 1
    funext n g
    rw [hbc_eq g, widebandForestSusceptanceBlock_tridiagMap]
  · rintro ⟨bc, hbc, rfl⟩
    refine ⟨fun g ↦ tridiagMap Mbar (bc g), fun g ↦ tridiagMap_mem_forestConnected (hbc g), ?_⟩
    rw [forestContinuousObj_def]
    dsimp only
    congr 1
    funext n g
    exact widebandForestSusceptanceBlock_tridiagMap alpha1 beta1 alpha2 beta2 (omega n) (bc g)

/-! ### Squash Map, Supremum Equivalence, and Boundary Counterexample -/

private lemma squashMap_radicand_pos (Bmin Bmax x : ℝ) :
    0 < x ^ 2 * ((Bmax - Bmin) / 2)⁻¹ ^ 2 + 1 := by
  have : 0 ≤ x ^ 2 * ((Bmax - Bmin) / 2)⁻¹ ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith

/-- Continuity of `squashMap Bmin Bmax` on `ℝ`. -/
theorem continuous_squashMap (Bmin Bmax : ℝ) : Continuous (squashMap Bmin Bmax) := by
  have hdef : squashMap Bmin Bmax =
      fun x ↦ x / Real.sqrt (x ^ 2 * ((Bmax - Bmin) / 2)⁻¹ ^ 2 + 1) + (Bmax + Bmin) / 2 := by
    funext x
    exact squashMap_def Bmin Bmax x
  rw [hdef]
  refine Continuous.add (Continuous.div continuous_id ?_ fun x ↦ ?_) continuous_const
  · exact Continuous.sqrt ((continuous_id.pow 2).mul continuous_const |>.add continuous_const)
  · exact (Real.sqrt_pos.mpr (squashMap_radicand_pos Bmin Bmax x)).ne'

/-- Explicit derivative of `squashMap Bmin Bmax` at every `x : ℝ`. -/
theorem hasDerivAt_squashMap (Bmin Bmax x : ℝ) :
    HasDerivAt (squashMap Bmin Bmax)
      (Real.sqrt (x ^ 2 * ((Bmax - Bmin) / 2)⁻¹ ^ 2 + 1) *
        (x ^ 2 * ((Bmax - Bmin) / 2)⁻¹ ^ 2 + 1))⁻¹ x := by
  have hdef : squashMap Bmin Bmax =
      fun y ↦ y / Real.sqrt (y ^ 2 * ((Bmax - Bmin) / 2)⁻¹ ^ 2 + 1) + (Bmax + Bmin) / 2 := by
    funext y
    exact squashMap_def Bmin Bmax y
  rw [hdef]
  set c : ℝ := ((Bmax - Bmin) / 2)⁻¹ ^ 2
  set u : ℝ := x ^ 2 * c + 1
  have hu_pos : 0 < u := squashMap_radicand_pos Bmin Bmax x
  have hsqrt_ne : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
  have hu_deriv : HasDerivAt (fun y : ℝ ↦ y ^ 2 * c + 1) (2 * x * c) x := by
    simpa using (((hasDerivAt_pow 2 x).mul_const c).add_const 1)
  have hsqrt_deriv : HasDerivAt (fun y : ℝ ↦ Real.sqrt (y ^ 2 * c + 1))
      ((2 * x * c) / (2 * Real.sqrt u)) x :=
    hu_deriv.sqrt hu_pos.ne'
  have hdiv_deriv := (hasDerivAt_id x).div hsqrt_deriv hsqrt_ne
  have hadd_deriv := hdiv_deriv.add_const ((Bmax + Bmin) / 2)
  have hfn : (fun y ↦ y / Real.sqrt (y ^ 2 * c + 1) + (Bmax + Bmin) / 2) =
      (fun y ↦ ((fun z : ℝ ↦ z) / fun z : ℝ ↦ Real.sqrt (z ^ 2 * c + 1)) y +
        (Bmax + Bmin) / 2) := rfl
  rw [hfn]
  refine hadd_deriv.congr_deriv ?_
  have hsq' : Real.sqrt (x ^ 2 * c + 1) ^ 2 = x ^ 2 * c + 1 := Real.sq_sqrt (by positivity)
  have hsq2 : Real.sqrt (x ^ 2 * c + 1) * Real.sqrt u = x ^ 2 * c + 1 :=
    Real.mul_self_sqrt hu_pos.le
  simp only [id_eq, one_mul]; field_simp [hsqrt_ne]; rw [hsq', hsq2]; dsimp [u]
  rw [add_sub_cancel_left, one_mul, div_self (by positivity)]

/-- Differentiability of `squashMap Bmin Bmax` on `ℝ`. -/
theorem differentiable_squashMap (Bmin Bmax : ℝ) : Differentiable ℝ (squashMap Bmin Bmax) :=
  fun x ↦ (hasDerivAt_squashMap Bmin Bmax x).differentiableAt

/-- Strict positivity of the derivative of `squashMap Bmin Bmax` everywhere on `ℝ`. -/
theorem deriv_squashMap_pos (Bmin Bmax x : ℝ) : 0 < deriv (squashMap Bmin Bmax) x := by
  rw [(hasDerivAt_squashMap Bmin Bmax x).deriv]
  exact inv_pos.mpr (mul_pos (Real.sqrt_pos.mpr (squashMap_radicand_pos Bmin Bmax x))
    (squashMap_radicand_pos Bmin Bmax x))

/-- Strict monotonicity of `squashMap Bmin Bmax` on `ℝ`. -/
theorem strictMono_squashMap (Bmin Bmax : ℝ) : StrictMono (squashMap Bmin Bmax) :=
  strictMono_of_deriv_pos fun x ↦ deriv_squashMap_pos Bmin Bmax x

/-- Asymptotic limit `squashMap Bmin Bmax x → Bmax` as `x → +∞` when `Bmin < Bmax`. -/
theorem tendsto_squashMap_atTop {Bmin Bmax : ℝ} (hB : Bmin < Bmax) :
    Tendsto (squashMap Bmin Bmax) atTop (nhds Bmax) := by
  have hBminus : 0 < (Bmax - Bmin) / 2 := by linarith
  have hev : ∀ᶠ x : ℝ in atTop,
      squashMap Bmin Bmax x =
        (Real.sqrt (((Bmax - Bmin) / 2)⁻¹ ^ 2 + x⁻¹ ^ 2))⁻¹ + (Bmax + Bmin) / 2 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [squashMap_def]
    have hrad : x ^ 2 * ((Bmax - Bmin) / 2)⁻¹ ^ 2 + 1 =
        x ^ 2 * (((Bmax - Bmin) / 2)⁻¹ ^ 2 + x⁻¹ ^ 2) := by
      field_simp [hx.ne']
    rw [hrad, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]
    have hsqrt_ne : Real.sqrt (((Bmax - Bmin) / 2)⁻¹ ^ 2 + x⁻¹ ^ 2) ≠ 0 := by
      have : 0 < ((Bmax - Bmin) / 2)⁻¹ ^ 2 + x⁻¹ ^ 2 := by positivity
      exact (Real.sqrt_pos.mpr this).ne'
    have hdiv : x / (x * Real.sqrt (((Bmax - Bmin) / 2)⁻¹ ^ 2 + x⁻¹ ^ 2)) =
        (Real.sqrt (((Bmax - Bmin) / 2)⁻¹ ^ 2 + x⁻¹ ^ 2))⁻¹ := by
      field_simp [hx.ne', hsqrt_ne]
    rw [hdiv]
  rw [tendsto_congr' hev]
  have hinv_sq : Tendsto (fun x : ℝ ↦ ((Bmax - Bmin) / 2)⁻¹ ^ 2 + x⁻¹ ^ 2) atTop
      (nhds (((Bmax - Bmin) / 2)⁻¹ ^ 2)) := by
    have h0 : Tendsto (fun x : ℝ ↦ x⁻¹ ^ 2) atTop (nhds ((0 : ℝ) ^ 2)) :=
      tendsto_inv_atTop_zero.pow 2
    simpa using tendsto_const_nhds.add h0
  have hsqrt : Tendsto (fun x : ℝ ↦ Real.sqrt (((Bmax - Bmin) / 2)⁻¹ ^ 2 + x⁻¹ ^ 2)) atTop
      (nhds ((Bmax - Bmin) / 2)⁻¹) := by
    have hlim := hinv_sq.sqrt
    rwa [Real.sqrt_sq (inv_pos.mpr hBminus).le] at hlim
  have hrec : Tendsto (fun x : ℝ ↦ (Real.sqrt (((Bmax - Bmin) / 2)⁻¹ ^ 2 + x⁻¹ ^ 2))⁻¹) atTop
      (nhds ((Bmax - Bmin) / 2)) := by
    have hlim := hsqrt.inv₀ (inv_pos.mpr hBminus).ne'
    rwa [inv_inv] at hlim
  have hsum := hrec.add_const ((Bmax + Bmin) / 2)
  have hBmax : (Bmax - Bmin) / 2 + (Bmax + Bmin) / 2 = Bmax := by ring
  rwa [hBmax] at hsum

/-- Asymptotic limit `squashMap Bmin Bmax x → Bmin` as `x → -∞` when `Bmin < Bmax`. -/
theorem tendsto_squashMap_atBot {Bmin Bmax : ℝ} (hB : Bmin < Bmax) :
    Tendsto (squashMap Bmin Bmax) atBot (nhds Bmin) := by
  have hsym : squashMap Bmin Bmax = fun x ↦ (Bmax + Bmin) - squashMap Bmin Bmax (-x) := by
    funext x
    rw [squashMap_def, squashMap_def, neg_pow_two]
    ring
  rw [hsym]
  have htop := (tendsto_squashMap_atTop hB).comp tendsto_neg_atBot_atTop
  have hlim := (tendsto_const_nhds (x := Bmax + Bmin)).sub htop
  have hBmin : (Bmax + Bmin) - Bmax = Bmin := by ring
  rwa [hBmin] at hlim

/-- Every value of `squashMap Bmin Bmax` lies in the open interval `(Bmin, Bmax)` when
`Bmin < Bmax`. -/
theorem squashMap_mem_Ioo {Bmin Bmax : ℝ} (hB : Bmin < Bmax) (x : ℝ) :
    squashMap Bmin Bmax x ∈ Set.Ioo Bmin Bmax := by
  have hBminus : 0 < (Bmax - Bmin) / 2 := by linarith
  have hsq : x ^ 2 * ((Bmax - Bmin) / 2)⁻¹ ^ 2 < x ^ 2 * ((Bmax - Bmin) / 2)⁻¹ ^ 2 + 1 :=
    lt_add_one _
  have hsqrt_lt : Real.sqrt (x ^ 2 * ((Bmax - Bmin) / 2)⁻¹ ^ 2) <
      Real.sqrt (x ^ 2 * ((Bmax - Bmin) / 2)⁻¹ ^ 2 + 1) :=
    Real.sqrt_lt_sqrt (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hsq
  have hleft_eq : Real.sqrt (x ^ 2 * ((Bmax - Bmin) / 2)⁻¹ ^ 2) =
      |x| * ((Bmax - Bmin) / 2)⁻¹ := by
    rw [Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq_eq_abs, Real.sqrt_sq (inv_pos.mpr hBminus).le]
  rw [hleft_eq] at hsqrt_lt
  have hden_pos : 0 < Real.sqrt (x ^ 2 * ((Bmax - Bmin) / 2)⁻¹ ^ 2 + 1) :=
    Real.sqrt_pos.mpr (squashMap_radicand_pos Bmin Bmax x)
  have habs_lt : |x| / Real.sqrt (x ^ 2 * ((Bmax - Bmin) / 2)⁻¹ ^ 2 + 1) < (Bmax - Bmin) / 2 := by
    rw [div_lt_iff₀ hden_pos]
    have hmul := mul_lt_mul_of_pos_left hsqrt_lt hBminus
    have hcancel : (Bmax - Bmin) / 2 * (|x| * ((Bmax - Bmin) / 2)⁻¹) = |x| := by
      field_simp [hBminus.ne']
    linarith
  rw [← abs_of_pos hden_pos, ← abs_div] at habs_lt
  have hneg := abs_lt.mp habs_lt
  rw [Set.mem_Ioo, squashMap_def]
  constructor <;> linarith

/-- The exact range of `squashMap Bmin Bmax` is the open interval `(Bmin, Bmax)` whenever
`Bmin < Bmax`. -/
theorem range_squashMap {Bmin Bmax : ℝ} (hB : Bmin < Bmax) :
    Set.range (squashMap Bmin Bmax) = Set.Ioo Bmin Bmax := by
  ext b
  constructor
  · rintro ⟨x, rfl⟩
    exact squashMap_mem_Ioo hB x
  · intro hb
    obtain ⟨x₁, hx₁⟩ := ((tendsto_squashMap_atBot hB).eventually (Iio_mem_nhds hb.1)).exists
    obtain ⟨x₂, hx₂⟩ := ((tendsto_squashMap_atTop hB).eventually (Ioi_mem_nhds hb.2)).exists
    rcases le_total x₁ x₂ with hle | hle
    · obtain ⟨x, _, hx⟩ := intermediate_value_Icc hle (continuous_squashMap Bmin Bmax).continuousOn
        ⟨hx₁.le, hx₂.le⟩
      exact ⟨x, hx⟩
    · exact absurd (hx₂.le.trans ((strictMono_squashMap Bmin Bmax).monotone hle))
        (not_le_of_gt hx₁)

/-- The lower endpoint `Bmin` is not attained by `squashMap Bmin Bmax` at any real point. -/
theorem Bmin_notMem_range_squashMap {Bmin Bmax : ℝ} (hB : Bmin < Bmax) :
    Bmin ∉ Set.range (squashMap Bmin Bmax) := by
  rw [range_squashMap hB]
  exact fun h ↦ lt_irrefl Bmin h.1

/-- The upper endpoint `Bmax` is not attained by `squashMap Bmin Bmax` at any real point. -/
theorem Bmax_notMem_range_squashMap {Bmin Bmax : ℝ} (hB : Bmin < Bmax) :
    Bmax ∉ Set.range (squashMap Bmin Bmax) := by
  rw [range_squashMap hB]
  exact fun h ↦ lt_irrefl Bmax h.2

private lemma continuous_symm_admittance_inv {α m : Type*} [TopologicalSpace α]
    [Fintype m] [DecidableEq m] {Y0 : ℝ} (hY0 : Y0 ≠ 0)
    (B : α → Matrix m m ℝ) (hB_cont : Continuous B) (hB_symm : ∀ a, (B a).IsSymm) :
    Continuous (fun a ↦ (Complex.I • (B a).map Complex.ofReal + (Y0 : ℂ) • 1)⁻¹) := by
  let A : α → Matrix m m ℂ := fun a ↦ Complex.I • (B a).map Complex.ofReal + (Y0 : ℂ) • 1
  have hA_cont : Continuous A := by
    have hmap : Continuous (fun a ↦ (B a).map Complex.ofReal) :=
      continuous_matrix fun i j ↦
        Complex.continuous_ofReal.comp ((continuous_apply_apply i j).comp hB_cont)
    exact (hmap.const_smul Complex.I).add continuous_const
  have hA_det : ∀ a, (A a).det ≠ 0 := fun a ↦
    (isUnit_det_I_smul_ofReal_add_smul_one hY0 (hB_symm a)).ne_zero
  have hinv_eq : (fun a ↦ (A a)⁻¹) = fun a ↦ (A a).det⁻¹ • (A a).adjugate := by
    funext a
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hinv_eq]
  exact (hA_cont.matrix_det.inv₀ hA_det).smul hA_cont.matrix_adjugate

private lemma continuous_finset_sum {ι α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert k s hk ih =>
    have h1 : Continuous (fun a ↦ f k a + ∑ i ∈ s, f i a) :=
      (hf k (Finset.mem_insert_self k s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert hk] using h1

private lemma continuous_blockSumChannelGain_of {α : Type*} [TopologicalSpace α]
    {N G Mbar : ℕ} {Y0 : ℝ} (hY0 : Y0 ≠ 0) (yRT : Fin N → ℂ)
    (yRI yIT : Fin N → Fin G → Fin Mbar → ℂ)
    (B : α → Fin N → Fin G → Matrix (Fin Mbar) (Fin Mbar) ℝ)
    (hB_cont : ∀ n g, Continuous (fun a ↦ B a n g))
    (hB_symm : ∀ a n g, (B a n g).IsSymm) :
    Continuous (fun a ↦ blockSumChannelGain (Y0 : ℂ) yRT yRI yIT (B a)) := by
  have heq : (fun a ↦ blockSumChannelGain (Y0 : ℂ) yRT yRI yIT (B a)) =
      fun a ↦ ∑ n : Fin N,
        ‖-yRT n + ∑ g : Fin G,
          dotProduct (yRI n g)
            (((Complex.I • (B a n g).map Complex.ofReal +
              (Y0 : ℂ) • (1 : Matrix (Fin Mbar) (Fin Mbar) ℂ))⁻¹) *ᵥ (yIT n g))‖ ^ 2 := by
    funext a
    exact blockSumChannelGain_def (Y0 : ℂ) yRT yRI yIT (B a)
  rw [heq]
  refine continuous_finset_sum Finset.univ fun n _ ↦ Continuous.pow ?_ 2
  refine Continuous.norm (continuous_const.add (continuous_finset_sum Finset.univ fun g _ ↦ ?_))
  have hinv := continuous_symm_admittance_inv hY0 (fun a ↦ B a n g) (hB_cont n g)
    (fun a ↦ hB_symm a n g)
  refine continuous_finset_sum (Finset.univ : Finset (Fin Mbar)) fun m _ ↦
    Continuous.mul continuous_const ?_
  refine continuous_finset_sum (Finset.univ : Finset (Fin Mbar)) fun m' _ ↦
    Continuous.mul ?_ continuous_const
  exact (continuous_apply_apply m m').comp hinv

private lemma groupLaplacian_isSymm {Mbar : ℕ} {Bbar : Matrix (Fin Mbar) (Fin Mbar) ℝ}
    (hBbar : Bbar.IsSymm) : (groupLaplacian Bbar).IsSymm := by
  ext m m'
  rw [Matrix.transpose_apply, groupLaplacian_apply, groupLaplacian_apply]
  split_ifs with h1 h2 h3
  · rw [h1]
  · exfalso; exact h2 h1.symm
  · exfalso; exact h1 h3.symm
  · have := congrArg (fun M : Matrix (Fin Mbar) (Fin Mbar) ℝ ↦ M m m') hBbar.eq
    simp only [Matrix.transpose_apply] at this
    rw [this]

/-- Continuity of the group-connected continuous optimization objective `groupContinuousObj` when
`Y0` is a nonzero real characteristic admittance. -/
theorem continuous_groupContinuousObj {N G Mbar : ℕ}
    (alpha1 beta1 alpha2 beta2 : ℝ) (omega : Fin N → ℝ) {Y0 : ℝ} (hY0 : Y0 ≠ 0)
    (yRT : Fin N → ℂ) (yRI yIT : Fin N → Fin G → Fin Mbar → ℂ) :
    Continuous (groupContinuousObj alpha1 beta1 alpha2 beta2 omega (Y0 : ℂ) yRT yRI yIT) := by
  have heq : groupContinuousObj alpha1 beta1 alpha2 beta2 omega (Y0 : ℂ) yRT yRI yIT =
      fun bc ↦ blockSumChannelGain (Y0 : ℂ) yRT yRI yIT fun n g ↦
        groupLaplacian (unvec (duplicationMatrix (R := ℝ) Mbar *ᵥ
          fun l ↦ linearSusceptance alpha1 beta1 alpha2 beta2 (bc g l) (omega n))) := by
    funext bc
    exact groupContinuousObj_def alpha1 beta1 alpha2 beta2 omega (Y0 : ℂ) yRT yRI yIT bc
  rw [heq]
  refine continuous_blockSumChannelGain_of hY0 yRT yRI yIT _ (fun n g ↦ ?_) (fun bc n g ↦ ?_)
  · refine continuous_matrix fun m m' ↦ ?_
    simp_rw [groupLaplacian_apply]
    split_ifs
    · refine continuous_finset_sum Finset.univ fun k _ ↦ ?_
      simp_rw [unvec_duplicationMatrix_mulVec_apply, linearSusceptance_apply]
      exact Continuous.add (Continuous.mul continuous_const
        ((continuous_apply (triIdx m k)).comp (continuous_apply g))) continuous_const
    · simp_rw [unvec_duplicationMatrix_mulVec_apply, linearSusceptance_apply]
      exact Continuous.neg (Continuous.add (Continuous.mul continuous_const
        ((continuous_apply (triIdx m m')).comp (continuous_apply g))) continuous_const)
  · exact groupLaplacian_isSymm (unvec_duplicationMatrix_isSymm _)

/-- Continuity of the forest-connected continuous optimization objective `forestContinuousObj`
when `Y0` is a nonzero real characteristic admittance. -/
theorem continuous_forestContinuousObj {N G Mbar : ℕ}
    (alpha1 beta1 alpha2 beta2 : ℝ) (omega : Fin N → ℝ) {Y0 : ℝ} (hY0 : Y0 ≠ 0)
    (yRT : Fin N → ℂ) (yRI yIT : Fin N → Fin G → Fin Mbar → ℂ) :
    Continuous (forestContinuousObj alpha1 beta1 alpha2 beta2 omega (Y0 : ℂ) yRT yRI yIT) := by
  have heq : forestContinuousObj alpha1 beta1 alpha2 beta2 omega (Y0 : ℂ) yRT yRI yIT =
      fun bc ↦ blockSumChannelGain (Y0 : ℂ) yRT yRI yIT fun n g ↦
        groupLaplacian (tridiagMap Mbar fun l ↦
          linearSusceptance alpha1 beta1 alpha2 beta2 (bc g l) (omega n)) := by
    funext bc
    exact forestContinuousObj_def alpha1 beta1 alpha2 beta2 omega (Y0 : ℂ) yRT yRI yIT bc
  rw [heq]
  refine continuous_blockSumChannelGain_of hY0 yRT yRI yIT _ (fun n g ↦ ?_) (fun bc n g ↦ ?_)
  · refine continuous_matrix fun m m' ↦ ?_
    simp_rw [groupLaplacian_apply]
    have hcont_entry : ∀ i j : Fin Mbar, Continuous (fun bc : Fin G → Fin (2 * Mbar - 1) → ℝ ↦
        tridiagMap Mbar (fun l ↦ linearSusceptance alpha1 beta1 alpha2 beta2 (bc g l) (omega n))
          i j) := fun i j ↦ by
      simp_rw [tridiagMap_apply, linearSusceptance_apply]
      split_ifs with h0 h1 h2
      · let idx : Fin (2 * Mbar - 1) := ⟨(i : ℕ), by have := i.isLt; omega⟩
        exact (continuous_const.mul (continuous_apply_apply g idx)).add continuous_const
      · let idx : Fin (2 * Mbar - 1) := ⟨Mbar + (i : ℕ), by have := j.isLt; omega⟩
        exact (continuous_const.mul (continuous_apply_apply g idx)).add continuous_const
      · let idx : Fin (2 * Mbar - 1) := ⟨Mbar + (j : ℕ), by have := i.isLt; omega⟩
        exact (continuous_const.mul (continuous_apply_apply g idx)).add continuous_const
      · exact continuous_const
    split_ifs
    · exact continuous_finset_sum Finset.univ fun k _ ↦ hcont_entry m k
    · exact (hcont_entry m m').neg
  · exact groupLaplacian_isSymm (tridiagMap_isSymm _)

private lemma setOf_forall_eq_univ_pi {ι : Type*} (s : Set ℝ) :
    {b : ι → ℝ | ∀ i, b i ∈ s} = Set.univ.pi (fun _ : ι ↦ s) := by
  ext b
  simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]

/-- Any continuous objective function `Φ : (ι → ℝ) → ℝ` attains its maximum on the closed box
`{b : ι → ℝ | ∀ i, b i ∈ Set.Icc Bmin Bmax}` whenever `Bmin ≤ Bmax`. -/
theorem exists_isMaxOn_box {ι : Type*} {Φ : (ι → ℝ) → ℝ} (hΦ : Continuous Φ)
    {Bmin Bmax : ℝ} (hB : Bmin ≤ Bmax) :
    ∃ bStar ∈ {b : ι → ℝ | ∀ i, b i ∈ Set.Icc Bmin Bmax},
      IsMaxOn Φ {b : ι → ℝ | ∀ i, b i ∈ Set.Icc Bmin Bmax} bStar := by
  have hcomp : IsCompact {b : ι → ℝ | ∀ i, b i ∈ Set.Icc Bmin Bmax} := by
    rw [setOf_forall_eq_univ_pi]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hne : ({b : ι → ℝ | ∀ i, b i ∈ Set.Icc Bmin Bmax}).Nonempty :=
    ⟨fun _ ↦ Bmin, fun _ ↦ ⟨le_rfl, hB⟩⟩
  exact hcomp.exists_isMaxOn hne hΦ.continuousOn

/-- For any continuous objective `Φ : (ι → ℝ) → ℝ` and `Bmin < Bmax`, the unconstrained supremum
after applying `squashMap Bmin Bmax` coordinatewise equals the constrained supremum over the closed
box `{b : ι → ℝ | ∀ i, b i ∈ Set.Icc Bmin Bmax}`. -/
theorem iSup_squashMap_eq_sSup_box {ι : Type*} {Φ : (ι → ℝ) → ℝ} (hΦ : Continuous Φ)
    {Bmin Bmax : ℝ} (hB : Bmin < Bmax) :
    ⨆ x : ι → ℝ, Φ (fun i ↦ squashMap Bmin Bmax (x i)) =
      sSup (Φ '' {b : ι → ℝ | ∀ i, b i ∈ Set.Icc Bmin Bmax}) := by
  let box : Set (ι → ℝ) := {b | ∀ i, b i ∈ Set.Icc Bmin Bmax}
  let openBox : Set (ι → ℝ) := {b | ∀ i, b i ∈ Set.Ioo Bmin Bmax}
  have hrange : Set.range (fun x : ι → ℝ ↦ Φ (fun i ↦ squashMap Bmin Bmax (x i))) =
      Φ '' openBox := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨fun i ↦ squashMap Bmin Bmax (x i), fun i ↦ squashMap_mem_Ioo hB (x i), rfl⟩
    · rintro ⟨b, hb, rfl⟩
      have hex : ∀ i, ∃ x : ℝ, squashMap Bmin Bmax x = b i := fun i ↦
        (range_squashMap hB).ge (hb i)
      choose x hx using hex
      exact ⟨x, congrArg Φ (funext hx)⟩
  have hbox_comp : IsCompact box := by
    dsimp only [box]
    rw [setOf_forall_eq_univ_pi]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hbdd_box : BddAbove (Φ '' box) := (hbox_comp.image hΦ).bddAbove
  have hsub : openBox ⊆ box := fun b hb i ↦ Set.Ioo_subset_Icc_self (hb i)
  have hne_open : (Φ '' openBox).Nonempty :=
    ⟨Φ (fun _ ↦ squashMap Bmin Bmax 0),
      ⟨fun _ ↦ squashMap Bmin Bmax 0, fun _ ↦ squashMap_mem_Ioo hB 0, rfl⟩⟩
  have hbdd_open : BddAbove (Φ '' openBox) := hbdd_box.mono (Set.image_mono hsub)
  rw [iSup, hrange]
  refine le_antisymm (csSup_le_csSup hbdd_box hne_open (Set.image_mono hsub)) ?_
  have hclos : closure openBox = box := by
    dsimp only [openBox, box]
    rw [setOf_forall_eq_univ_pi, setOf_forall_eq_univ_pi, closure_pi_set]
    congr 1
    funext i
    simp [closure_Ioo hB.ne]
  have hclosed_pre : IsClosed (Φ ⁻¹' Set.Iic (sSup (Φ '' openBox))) :=
    isClosed_Iic.preimage hΦ
  have hopen_sub : openBox ⊆ Φ ⁻¹' Set.Iic (sSup (Φ '' openBox)) := fun b hb ↦
    le_csSup hbdd_open ⟨b, hb, rfl⟩
  have hbox_sub : box ⊆ Φ ⁻¹' Set.Iic (sSup (Φ '' openBox)) := by
    rw [← hclos]
    exact hclosed_pre.closure_subset_iff.mpr hopen_sub
  have hne_box : (Φ '' box).Nonempty := hne_open.mono (Set.image_mono hsub)
  exact csSup_le hne_box fun y ⟨b, hb, hy⟩ ↦ hy ▸ hbox_sub hb

/-- If a box-constrained maximizer `bStar` of `Φ` lies in the open interior `(Bmin, Bmax)^ι`,
then its preimage under coordinatewise `squashMap Bmin Bmax` attains a global unconstrained
maximum of `x ↦ Φ (squashMap Bmin Bmax ∘ x)`. -/
theorem isMaxOn_squashMap_of_interior {ι : Type*} {Φ : (ι → ℝ) → ℝ}
    {Bmin Bmax : ℝ} (hB : Bmin < Bmax)
    {bStar : ι → ℝ} (hb_int : ∀ i, bStar i ∈ Set.Ioo Bmin Bmax)
    (hmax : IsMaxOn Φ {b : ι → ℝ | ∀ i, b i ∈ Set.Icc Bmin Bmax} bStar) :
    ∃ xStar : ι → ℝ, (∀ i, squashMap Bmin Bmax (xStar i) = bStar i) ∧
      IsMaxOn (fun x ↦ Φ (fun i ↦ squashMap Bmin Bmax (x i))) Set.univ xStar := by
  have hex : ∀ i, ∃ x : ℝ, squashMap Bmin Bmax x = bStar i := fun i ↦
    (range_squashMap hB).ge (hb_int i)
  choose xStar hxStar using hex
  refine ⟨xStar, hxStar, fun x _ ↦ ?_⟩
  change Φ (fun i ↦ squashMap Bmin Bmax (x i)) ≤ Φ (fun i ↦ squashMap Bmin Bmax (xStar i))
  rw [show (fun i ↦ squashMap Bmin Bmax (xStar i)) = bStar from funext hxStar]
  exact hmax fun i ↦ Set.Ioo_subset_Icc_self (squashMap_mem_Ioo hB (x i))

private lemma exists_isMaxOn_box₂ {ι κ : Type*} {Φ : (ι → κ → ℝ) → ℝ} (hΦ : Continuous Φ)
    {Bmin Bmax : ℝ} (hB : Bmin ≤ Bmax) :
    ∃ bcStar ∈ {bc : ι → κ → ℝ | ∀ i j, bc i j ∈ Set.Icc Bmin Bmax},
      IsMaxOn Φ {bc : ι → κ → ℝ | ∀ i j, bc i j ∈ Set.Icc Bmin Bmax} bcStar := by
  obtain ⟨bStar, hbStar_mem, hbStar_max⟩ := exists_isMaxOn_box
    (hΦ.comp (continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply (i, j))) hB
  exact ⟨Function.curry bStar, fun i j ↦ hbStar_mem (i, j), fun bc hbc ↦ hbStar_max
    (show Function.uncurry bc ∈ {b : ι × κ → ℝ | ∀ p, b p ∈ Set.Icc Bmin Bmax}
      from fun ⟨i, j⟩ ↦ hbc i j)⟩

private lemma iSup_squashMap_eq_sSup_box₂ {ι κ : Type*} {Φ : (ι → κ → ℝ) → ℝ} (hΦ : Continuous Φ)
    {Bmin Bmax : ℝ} (hB : Bmin < Bmax) :
    ⨆ x : ι → κ → ℝ, Φ (fun i j ↦ squashMap Bmin Bmax (x i j)) =
      sSup (Φ '' {bc : ι → κ → ℝ | ∀ i j, bc i j ∈ Set.Icc Bmin Bmax}) := by
  have hsup := iSup_squashMap_eq_sSup_box
    (hΦ.comp (continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply (i, j))) hB
  rw [iSup] at hsup
  dsimp only [Function.comp_def] at hsup
  have hrange_eq : Set.range (fun x : ι → κ → ℝ ↦ Φ (fun i j ↦ squashMap Bmin Bmax (x i j))) =
      Set.range (fun y : ι × κ → ℝ ↦ Φ (Function.curry fun p ↦ squashMap Bmin Bmax (y p))) :=
    Set.ext fun _ ↦ ⟨fun ⟨x, hx⟩ ↦ ⟨Function.uncurry x, hx⟩, fun ⟨y, hy⟩ ↦ ⟨Function.curry y, hy⟩⟩
  have himg_eq : (fun b : ι × κ → ℝ ↦ Φ (Function.curry b)) ''
      {b : ι × κ → ℝ | ∀ p, b p ∈ Set.Icc Bmin Bmax} =
      Φ '' {bc : ι → κ → ℝ | ∀ i j, bc i j ∈ Set.Icc Bmin Bmax} :=
    Set.ext fun _ ↦ ⟨fun ⟨b, hb, hv⟩ ↦ ⟨Function.curry b, fun i j ↦ hb (i, j), hv⟩,
      fun ⟨bc, hbc, hv⟩ ↦ ⟨Function.uncurry bc, fun ⟨i, j⟩ ↦ hbc i j, hv⟩⟩
  rw [iSup, hrange_eq, ← himg_eq]
  exact hsup

/-- Existence of a box-constrained maximizer for `groupContinuousObj` when `Y0 ≠ 0` and
`Bmin ≤ Bmax`. -/
theorem exists_isMaxOn_groupContinuousObj {N G Mbar : ℕ}
    (alpha1 beta1 alpha2 beta2 : ℝ) (omega : Fin N → ℝ) {Y0 : ℝ} (hY0 : Y0 ≠ 0)
    (yRT : Fin N → ℂ) (yRI yIT : Fin N → Fin G → Fin Mbar → ℂ)
    {Bmin Bmax : ℝ} (hB : Bmin ≤ Bmax) :
    ∃ bcStar ∈ {bc : Fin G → Fin (Mbar * (Mbar + 1) / 2) → ℝ |
        ∀ g l, bc g l ∈ Set.Icc Bmin Bmax},
      IsMaxOn (groupContinuousObj alpha1 beta1 alpha2 beta2 omega (Y0 : ℂ) yRT yRI yIT)
        {bc : Fin G → Fin (Mbar * (Mbar + 1) / 2) → ℝ | ∀ g l, bc g l ∈ Set.Icc Bmin Bmax}
        bcStar :=
  exists_isMaxOn_box₂
    (continuous_groupContinuousObj alpha1 beta1 alpha2 beta2 omega hY0 yRT yRI yIT) hB

/-- Exact supremum equivalence between the unconstrained `squashMap`-transformed objective and
the closed-box-constrained objective `groupContinuousObj`. -/
theorem iSup_squashMap_groupContinuousObj {N G Mbar : ℕ}
    (alpha1 beta1 alpha2 beta2 : ℝ) (omega : Fin N → ℝ) {Y0 : ℝ} (hY0 : Y0 ≠ 0)
    (yRT : Fin N → ℂ) (yRI yIT : Fin N → Fin G → Fin Mbar → ℂ)
    {Bmin Bmax : ℝ} (hB : Bmin < Bmax) :
    ⨆ x : Fin G → Fin (Mbar * (Mbar + 1) / 2) → ℝ,
        groupContinuousObj alpha1 beta1 alpha2 beta2 omega (Y0 : ℂ) yRT yRI yIT
          (fun g l ↦ squashMap Bmin Bmax (x g l)) =
      sSup (groupContinuousObj alpha1 beta1 alpha2 beta2 omega (Y0 : ℂ) yRT yRI yIT ''
        {bc : Fin G → Fin (Mbar * (Mbar + 1) / 2) → ℝ | ∀ g l, bc g l ∈ Set.Icc Bmin Bmax}) :=
  iSup_squashMap_eq_sSup_box₂
    (continuous_groupContinuousObj alpha1 beta1 alpha2 beta2 omega hY0 yRT yRI yIT) hB

/-- Existence of a box-constrained maximizer for `forestContinuousObj` when `Y0 ≠ 0` and
`Bmin ≤ Bmax`. -/
theorem exists_isMaxOn_forestContinuousObj {N G Mbar : ℕ}
    (alpha1 beta1 alpha2 beta2 : ℝ) (omega : Fin N → ℝ) {Y0 : ℝ} (hY0 : Y0 ≠ 0)
    (yRT : Fin N → ℂ) (yRI yIT : Fin N → Fin G → Fin Mbar → ℂ)
    {Bmin Bmax : ℝ} (hB : Bmin ≤ Bmax) :
    ∃ bcStar ∈ {bc : Fin G → Fin (2 * Mbar - 1) → ℝ | ∀ g l, bc g l ∈ Set.Icc Bmin Bmax},
      IsMaxOn (forestContinuousObj alpha1 beta1 alpha2 beta2 omega (Y0 : ℂ) yRT yRI yIT)
        {bc : Fin G → Fin (2 * Mbar - 1) → ℝ | ∀ g l, bc g l ∈ Set.Icc Bmin Bmax} bcStar :=
  exists_isMaxOn_box₂
    (continuous_forestContinuousObj alpha1 beta1 alpha2 beta2 omega hY0 yRT yRI yIT) hB

/-- Exact supremum equivalence between the unconstrained `squashMap`-transformed objective and
the closed-box-constrained objective `forestContinuousObj`. -/
theorem iSup_squashMap_forestContinuousObj {N G Mbar : ℕ}
    (alpha1 beta1 alpha2 beta2 : ℝ) (omega : Fin N → ℝ) {Y0 : ℝ} (hY0 : Y0 ≠ 0)
    (yRT : Fin N → ℂ) (yRI yIT : Fin N → Fin G → Fin Mbar → ℂ)
    {Bmin Bmax : ℝ} (hB : Bmin < Bmax) :
    ⨆ x : Fin G → Fin (2 * Mbar - 1) → ℝ,
        forestContinuousObj alpha1 beta1 alpha2 beta2 omega (Y0 : ℂ) yRT yRI yIT
          (fun g l ↦ squashMap Bmin Bmax (x g l)) =
      sSup (forestContinuousObj alpha1 beta1 alpha2 beta2 omega (Y0 : ℂ) yRT yRI yIT ''
        {bc : Fin G → Fin (2 * Mbar - 1) → ℝ | ∀ g l, bc g l ∈ Set.Icc Bmin Bmax}) :=
  iSup_squashMap_eq_sSup_box₂
    (continuous_forestContinuousObj alpha1 beta1 alpha2 beta2 omega hY0 yRT yRI yIT) hB

private lemma inv_one_by_one_eq {z : ℂ} (hz : z ≠ 0) :
    (Matrix.of (fun _ _ : Fin 1 ↦ z))⁻¹ = Matrix.of (fun _ _ : Fin 1 ↦ z⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, mul_inv_cancel₀ hz]

private lemma single_port_gain_eval (b : ℝ) :
    blockSumChannelGain ((1 / 50 : ℝ) : ℂ) (fun _ : Fin 1 ↦ (0 : ℂ))
      (fun _ _ _ : Fin 1 ↦ (1 : ℂ)) (fun _ _ _ : Fin 1 ↦ (1 : ℂ))
      (fun _ _ ↦ Matrix.of (fun _ _ : Fin 1 ↦ b)) = ((1 / 50 : ℝ) ^ 2 + b ^ 2)⁻¹ := by
  rw [blockSumChannelGain_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, neg_zero, zero_add]
  have hz : Complex.I * (b : ℂ) + ((1 / 50 : ℝ) : ℂ) ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h; simp at hre
  have hmat : Complex.I • (Matrix.of (fun _ _ : Fin 1 ↦ b)).map Complex.ofReal +
      ((1 / 50 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) =
      Matrix.of (fun _ _ : Fin 1 ↦ Complex.I * (b : ℂ) + ((1 / 50 : ℝ) : ℂ)) := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [hmat, inv_one_by_one_eq hz]
  have hdot : dotProduct (fun _ : Fin 1 ↦ (1 : ℂ))
      (Matrix.of (fun _ _ : Fin 1 ↦ (Complex.I * (b : ℂ) + ((1 / 50 : ℝ) : ℂ))⁻¹) *ᵥ
        fun _ : Fin 1 ↦ (1 : ℂ)) = (Complex.I * (b : ℂ) + ((1 / 50 : ℝ) : ℂ))⁻¹ := by
    simp [dotProduct, Matrix.mulVec]
  rw [hdot, norm_inv, inv_pow, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re, Complex.I_im,
    Complex.ofReal_im, Complex.add_im, Complex.mul_im]; ring

private lemma boundary_counterexample_of_eval {k : ℕ} (hk : 0 < k)
    (Φ : (Fin 1 → Fin k → ℝ) → ℝ)
    (heval : ∀ bc : Fin 1 → Fin k → ℝ,
      Φ bc = ((1 / 50 : ℝ) ^ 2 + (bc 0 ⟨0, hk⟩) ^ 2)⁻¹) :
    (∃ bcStar ∈ {bc : Fin 1 → Fin k → ℝ | ∀ g l, bc g l ∈ Set.Icc (1 : ℝ) 2},
      IsMaxOn Φ {bc | ∀ g l, bc g l ∈ Set.Icc (1 : ℝ) 2} bcStar) ∧
    ¬ ∃ xStar : Fin 1 → Fin k → ℝ,
      IsMaxOn (fun x ↦ Φ fun g l ↦ squashMap 1 2 (x g l)) Set.univ xStar := by
  let z : Fin k := ⟨0, hk⟩
  constructor
  · refine ⟨fun _ _ ↦ 1, fun _ _ ↦ ⟨le_rfl, by norm_num⟩, fun bc hbc ↦ ?_⟩
    change Φ bc ≤ Φ (fun _ _ ↦ 1)
    rw [heval bc, heval (fun _ _ ↦ 1)]
    have hle1 : (1 : ℝ) ≤ bc 0 z := (hbc 0 z).1
    have hsq : (1 : ℝ) ^ 2 ≤ (bc 0 z) ^ 2 := by nlinarith
    exact inv_anti₀ (by positivity) (by linarith)
  · rintro ⟨xStar, hxStar⟩
    let xBetter : Fin 1 → Fin k → ℝ := fun _ _ ↦ xStar 0 z - 1
    have hle := hxStar (Set.mem_univ xBetter)
    change Φ (fun g l ↦ squashMap 1 2 (xBetter g l)) ≤
      Φ (fun g l ↦ squashMap 1 2 (xStar g l)) at hle
    rw [heval, heval] at hle
    have hlt_b : squashMap 1 2 (xBetter 0 z) < squashMap 1 2 (xStar 0 z) :=
      strictMono_squashMap 1 2 (by simp [xBetter])
    have hpos_b : 0 < squashMap 1 2 (xBetter 0 z) :=
      lt_trans one_pos (squashMap_mem_Ioo (by norm_num : (1 : ℝ) < 2) (xBetter 0 z)).1
    have hsq : (squashMap 1 2 (xBetter 0 z)) ^ 2 < (squashMap 1 2 (xStar 0 z)) ^ 2 := by nlinarith
    have hden_pos : (0 : ℝ) < (1 / 50 : ℝ) ^ 2 + (squashMap 1 2 (xBetter 0 z)) ^ 2 := by
      positivity
    have hden_lt : (1 / 50 : ℝ) ^ 2 + (squashMap 1 2 (xBetter 0 z)) ^ 2 <
        (1 / 50 : ℝ) ^ 2 + (squashMap 1 2 (xStar 0 z)) ^ 2 := by linarith
    exact not_le_of_gt (inv_strictAnti₀ hden_pos hden_lt) hle

/-- Genuine BD-RIS counterexample demonstrating that when the constrained global maximum of
`groupContinuousObj` lies strictly on the boundary of `[Bmin, Bmax]`, the unconstrained
`squashMap`-transformed problem has no finite maximizer. -/
theorem exists_groupContinuousObj_no_unconstrained_maximizer :
    ∃ (N G Mbar : ℕ) (alpha1 beta1 alpha2 beta2 Bmin Bmax : ℝ) (omega : Fin N → ℝ)
      (Y0 : ℝ) (yRT : Fin N → ℂ) (yRI yIT : Fin N → Fin G → Fin Mbar → ℂ),
      Bmin < Bmax ∧ Y0 ≠ 0 ∧
      (∃ bcStar ∈ {bc : Fin G → Fin (Mbar * (Mbar + 1) / 2) → ℝ |
          ∀ g l, bc g l ∈ Set.Icc Bmin Bmax},
        IsMaxOn (groupContinuousObj alpha1 beta1 alpha2 beta2 omega (Y0 : ℂ) yRT yRI yIT)
          {bc | ∀ g l, bc g l ∈ Set.Icc Bmin Bmax} bcStar) ∧
      ¬ ∃ xStar : Fin G → Fin (Mbar * (Mbar + 1) / 2) → ℝ,
        IsMaxOn (fun x ↦ groupContinuousObj alpha1 beta1 alpha2 beta2 omega (Y0 : ℂ) yRT yRI yIT
          fun g l ↦ squashMap Bmin Bmax (x g l)) Set.univ xStar := by
  have heval : ∀ bc : Fin 1 → Fin (1 * (1 + 1) / 2) → ℝ,
      groupContinuousObj 0 1 0 0 (fun _ : Fin 1 ↦ 1) ((1 / 50 : ℝ) : ℂ)
        (fun _ ↦ 0) (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1) bc =
        ((1 / 50 : ℝ) ^ 2 + (bc 0 0) ^ 2)⁻¹ := by
    intro bc; rw [groupContinuousObj_def]
    have hfun : (fun (n : Fin 1) (g : Fin 1) ↦
        groupLaplacian (unvec (duplicationMatrix (R := ℝ) 1 *ᵥ
          fun l ↦ linearSusceptance 0 1 0 0 (bc g l) ((fun _ : Fin 1 ↦ (1 : ℝ)) n)))) =
        fun _ _ ↦ Matrix.of (fun _ _ : Fin 1 ↦ bc 0 0) := by
      funext n g; ext i j
      rw [Subsingleton.elim n 0, Subsingleton.elim g 0, Subsingleton.elim i 0,
        Subsingleton.elim j 0, groupLaplacian_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        unvec_duplicationMatrix_mulVec_apply, linearSusceptance_apply]
      have hidx : triIdx (0 : Fin 1) (0 : Fin 1) = (0 : Fin (1 * (1 + 1) / 2)) := Fin.ext (by simp)
      rw [hidx, Matrix.of_apply]; ring
    rw [hfun]; exact single_port_gain_eval (bc 0 0)
  obtain ⟨hmax, hno⟩ := boundary_counterexample_of_eval (by norm_num : 0 < 1 * (1 + 1) / 2) _ heval
  exact ⟨1, 1, 1, 0, 1, 0, 0, 1, 2, fun _ ↦ 1, 1 / 50, fun _ ↦ 0,
    fun _ _ _ ↦ 1, fun _ _ _ ↦ 1, by norm_num, by norm_num, hmax, hno⟩

/-- Genuine BD-RIS counterexample demonstrating that when the constrained global maximum of
`forestContinuousObj` lies strictly on the boundary of `[Bmin, Bmax]`, the unconstrained
`squashMap`-transformed problem has no finite maximizer. -/
theorem exists_forestContinuousObj_no_unconstrained_maximizer :
    ∃ (N G Mbar : ℕ) (alpha1 beta1 alpha2 beta2 Bmin Bmax : ℝ) (omega : Fin N → ℝ)
      (Y0 : ℝ) (yRT : Fin N → ℂ) (yRI yIT : Fin N → Fin G → Fin Mbar → ℂ),
      Bmin < Bmax ∧ Y0 ≠ 0 ∧
      (∃ bcStar ∈ {bc : Fin G → Fin (2 * Mbar - 1) → ℝ |
          ∀ g l, bc g l ∈ Set.Icc Bmin Bmax},
        IsMaxOn (forestContinuousObj alpha1 beta1 alpha2 beta2 omega (Y0 : ℂ) yRT yRI yIT)
          {bc | ∀ g l, bc g l ∈ Set.Icc Bmin Bmax} bcStar) ∧
      ¬ ∃ xStar : Fin G → Fin (2 * Mbar - 1) → ℝ,
        IsMaxOn (fun x ↦ forestContinuousObj alpha1 beta1 alpha2 beta2 omega (Y0 : ℂ) yRT yRI yIT
          fun g l ↦ squashMap Bmin Bmax (x g l)) Set.univ xStar := by
  have heval : ∀ bc : Fin 1 → Fin (2 * 1 - 1) → ℝ,
      forestContinuousObj 0 1 0 0 (fun _ : Fin 1 ↦ 1) ((1 / 50 : ℝ) : ℂ)
        (fun _ ↦ 0) (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1) bc =
        ((1 / 50 : ℝ) ^ 2 + (bc 0 0) ^ 2)⁻¹ := by
    intro bc; rw [forestContinuousObj_def]
    have hfun : (fun (n : Fin 1) (g : Fin 1) ↦
        groupLaplacian (tridiagMap 1
          fun l ↦ linearSusceptance 0 1 0 0 (bc g l) ((fun _ : Fin 1 ↦ (1 : ℝ)) n))) =
        fun _ _ ↦ Matrix.of (fun _ _ : Fin 1 ↦ bc 0 0) := by
      funext n g; ext i j
      rw [Subsingleton.elim n 0, Subsingleton.elim g 0, Subsingleton.elim i 0,
        Subsingleton.elim j 0]
      simp [groupLaplacian_apply, tridiagMap_apply, linearSusceptance_apply]
    rw [hfun]; exact single_port_gain_eval (bc 0 0)
  obtain ⟨hmax, hno⟩ := boundary_counterexample_of_eval (by norm_num : 0 < 2 * 1 - 1) _ heval
  exact ⟨1, 1, 1, 0, 1, 0, 0, 1, 2, fun _ ↦ 1, 1 / 50, fun _ ↦ 0, fun _ _ _ ↦ 1, fun _ _ _ ↦ 1,
    by norm_num, by norm_num, hmax, hno⟩

end Papers.arxiv_2405_07297
