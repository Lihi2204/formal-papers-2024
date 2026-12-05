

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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2406_02839.Scheme

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.OrderClosed

/-!
# Error Measures and Nonlinear Structural Benchmark Models for IMEX-BDF$k$-SAV

Discrete convergence and local/global accuracy measures together with the single- and
multi-degree-of-freedom nonlinear structural dynamics benchmark models studied in Kwon and Prakash
(2024), *Scalar auxiliary variable (SAV) stabilization of implicit-explicit (IMEX) time integration
schemes for nonlinear structural dynamics*
(`ch-4thObjective-2SAV.tex`, Section 2.4 and
`ch-4thObjective-3example.tex`, Sections 3.1--3.4).

## Main declarations

* **Discrete relative $L^2$ and local/instantaneous/maximum error measures**:
  `Papers.arxiv_2406_02839.relL2ErrorNorm`, `Papers.arxiv_2406_02839.relL2ErrorNorm_eq_zero_iff`,
  `Papers.arxiv_2406_02839.refRangeSpan`, `Papers.arxiv_2406_02839.localInstError`,
  `Papers.arxiv_2406_02839.maxInstError`, `Papers.arxiv_2406_02839.maxGlobalError`,
  `Papers.arxiv_2406_02839.maxGlobalError_eq_zero_iff`.
* **Nonlinear SDOF benchmark oscillators (Van der Pol and Duffing)**:
  `Papers.arxiv_2406_02839.vanDerPolNLForce`,
  `Papers.arxiv_2406_02839.satisfiesStructuralODEAt_vanDerPol_iff`,
  `Papers.arxiv_2406_02839.duffingNLForce`,
  `Papers.arxiv_2406_02839.satisfiesStructuralODEAt_duffing_iff`,
  `Papers.arxiv_2406_02839.vanDerPolLimitCycleVel`,
  `Papers.arxiv_2406_02839.three_sub_sq_pos_of_mem_Ioo`,
  `Papers.arxiv_2406_02839.continuousOn_vanDerPolLimitCycleVel`.
* **Simple pendulum conservation and exact analytical time-angle integral**:
  `Papers.arxiv_2406_02839.simplePendulumNLForce`,
  `Papers.arxiv_2406_02839.norm_simplePendulumNLForce_le`,
  `Papers.arxiv_2406_02839.simplePendulumEnergy`,
  `Papers.arxiv_2406_02839.simplePendulumEnergy_conservation`,
  `Papers.arxiv_2406_02839.simplePendulum_vel_sq_eq`,
  `Papers.arxiv_2406_02839.simplePendulum_radicand_pos_on_uIcc`,
  `Papers.arxiv_2406_02839.simplePendulum_time_eq_integral_pos`,
  `Papers.arxiv_2406_02839.simplePendulum_time_eq_integral_neg`,
  `Papers.arxiv_2406_02839.simplePendulum_ode_time_eq_integral_pos`,
  `Papers.arxiv_2406_02839.simplePendulum_ode_time_eq_integral_neg`.
* **2-DOF elastic spring-pendulum and manufactured analytical solution**:
  `Papers.arxiv_2406_02839.springPendulumStiffness`,
  `Papers.arxiv_2406_02839.springPendulumStiffness_posSemidef`,
  `Papers.arxiv_2406_02839.springPendulumNLForce`,
  `Papers.arxiv_2406_02839.springPendulumManDisp`,
  `Papers.arxiv_2406_02839.springPendulum_len_pos`,
  `Papers.arxiv_2406_02839.springPendulumManVel`,
  `Papers.arxiv_2406_02839.springPendulumManAcc`,
  `Papers.arxiv_2406_02839.springPendulumManForce`,
  `Papers.arxiv_2406_02839.isStructuralSolution_springPendulumMan`.
* **$N$-DOF series Duffing oscillator, 20-DOF benchmark, and seismic/Bouc--Wen laws**:
  `Papers.arxiv_2406_02839.mdofSeriesMass`, `Papers.arxiv_2406_02839.mdofSeriesMass_posDef`,
  `Papers.arxiv_2406_02839.mdofSeriesTridiag`,
  `Papers.arxiv_2406_02839.mdofSeriesTridiag_mulVec_apply`,
  `Papers.arxiv_2406_02839.inner_mdofSeriesTridiag`,
  `Papers.arxiv_2406_02839.mdofSeriesTridiag_posSemidef`,
  `Papers.arxiv_2406_02839.mdofSeriesTridiag_posDef`,
  `Papers.arxiv_2406_02839.mdofDuffingNLForce`,
  `Papers.arxiv_2406_02839.duffing20_imexEffectiveMatrix_posDef`,
  `Papers.arxiv_2406_02839.duffing20_imexImplicit_existsUnique`,
  `Papers.arxiv_2406_02839.seismicGroundForce`,
  `Papers.arxiv_2406_02839.boucWenRestoringForce`,
  `Papers.arxiv_2406_02839.boucWenHystereticRate`.

## Source correspondence

* `ch-4thObjective-2SAV.tex`:
  - `\label{eqn:4thErrorNorm}`: `relL2ErrorNorm`, `relL2ErrorNorm_def`, `relL2ErrorNorm_nonneg`,
    `relL2ErrorNorm_self`, `relL2ErrorNorm_eq_zero_iff`.
  - `\label{eqn:4thEqnVanderPol}` and `\label{eqn:4thEqnDuffing}`: `vanDerPolNLForce`,
    `vanDerPolNLForce_def`, `vanDerPolNLForce_apply_zero`,
    `satisfiesStructuralODEAt_vanDerPol_iff`, `duffingNLForce`, `duffingNLForce_def`,
    `duffingNLForce_apply_zero`, `satisfiesStructuralODEAt_duffing_iff`.
  - `\label{eqn:4thVanApp}`: `vanDerPolLimitCycleVel`, `vanDerPolLimitCycleVel_def`,
    `vanDerPolLimitCycleVel_neg_one`, `three_sub_sq_pos_of_mem_Ioo`,
    `continuousOn_vanDerPolLimitCycleVel`.
* `ch-4thObjective-3example.tex`:
  - `\label{eqn:4thErr_definition}`: `refRangeSpan`, `refRangeSpan_def`, `refRangeSpan_nonneg`,
    `localInstError`, `localInstError_def`, `localInstError_nonneg`, `localInstError_self`,
    `maxInstError`, `maxInstError_def`, `localInstError_le_maxInstError`, `maxInstError_nonneg`,
    `maxInstError_self`, `maxGlobalError`, `maxGlobalError_def`,
    `maxInstError_le_maxGlobalError`, `maxGlobalError_nonneg`, `maxGlobalError_self`,
    `maxGlobalError_eq_zero_iff`.
  - `\label{eqn:4thPendulumExact}` (Section 3.1): `simplePendulumNLForce`,
    `simplePendulumNLForce_def`, `simplePendulumNLForce_apply_zero`,
    `satisfiesStructuralODEAt_simplePendulum_iff`, `norm_simplePendulumNLForce_le`,
    `simplePendulumEnergy`, `simplePendulumEnergy_def`, `hasDerivAt_simplePendulumEnergy`,
    `simplePendulumEnergy_conservation`, `simplePendulum_vel_sq_eq`,
    `simplePendulum_radicand_pos_on_uIcc`, `simplePendulum_time_eq_integral_pos`,
    `simplePendulum_time_eq_integral_neg`, `simplePendulum_ode_time_eq_integral_pos`,
    `simplePendulum_ode_time_eq_integral_neg`.
  - `\label{eqn:4thSpringPenGE}` and `\label{eqn:4thSpringPenManSol}` (Section 3.2):
    `springPendulumStiffness`, `springPendulumStiffness_def`, `springPendulumStiffness_isSymm`,
    `springPendulumStiffness_posSemidef`, `springPendulumNLForce`, `springPendulumNLForce_def`,
    `springPendulumNLForce_apply_zero`, `springPendulumNLForce_apply_one`,
    `springPendulumManDisp`, `springPendulumManDisp_def`, `springPendulum_len_pos`,
    `springPendulumManVel`, `springPendulumManVel_def`, `springPendulumManAcc`,
    `springPendulumManAcc_def`, `springPendulumManForce`, `springPendulumManForce_def`,
    `isStructuralSolution_springPendulumMan`.
  - Section 3.3 (lines 223--255): `mdofSeriesMass`, `mdofSeriesMass_def`, `mdofSeriesMass_posDef`,
    `mdofSeriesTridiag`, `mdofSeriesTridiag_def`, `mdofSeriesTridiag_isSymm`,
    `mdofSeriesTridiag_mulVec_apply`, `inner_mdofSeriesTridiag`, `mdofSeriesTridiag_posSemidef`,
    `mdofSeriesTridiag_posDef`, `mdofDuffingNLForce`, `mdofDuffingNLForce_def`,
    `mdofDuffingNLForce_apply`, `duffing20Mass`, `duffing20Mass_def`, `duffing20Damping`,
    `duffing20Damping_def`, `duffing20Stiffness`, `duffing20Stiffness_def`, `duffing20NLForce`,
    `duffing20NLForce_def`, `duffing20ExtForce`, `duffing20ExtForce_def`,
    `duffing20_imexEffectiveMatrix_posDef`, `duffing20_imexImplicit_existsUnique`.
  - Section 3.4 (lines 294--320): `seismicGroundForce`, `seismicGroundForce_def`,
    `seismicGroundForce_zero_acc`, `seismicGroundForce_eq_neg_smul`, `boucWenRestoringForce`,
    `boucWenRestoringForce_def`, `boucWenRestoringForce_one`, `boucWenRestoringForce_eq_self`,
    `boucWenHystereticRate`, `boucWenHystereticRate_def`, `boucWenHystereticRate_zero_vel`,
    `boucWenHystereticRate_zero_disp`.
-/

@[expose] public section

namespace Papers.arxiv_2406_02839

open scoped Matrix

/-! ### 1. Discrete Relative $L^2$ and Local/Instantaneous/Maximum Error Measures -/

/-- Relative discrete `L^2` error norm `sqrt((∑_{n=0}^N (z_n - zRef_n)^2) / (∑_{n=0}^N zRef_n^2))`
over steps `0 ≤ n ≤ N`. -/
noncomputable def relL2ErrorNorm (N : ℕ) (z zRef : ℕ → ℝ) : ℝ :=
  Real.sqrt
    ((∑ n ∈ Finset.range (N + 1), (z n - zRef n) ^ 2) /
      (∑ n ∈ Finset.range (N + 1), (zRef n) ^ 2))

/-- Definitional unfolding of `relL2ErrorNorm`. -/
lemma relL2ErrorNorm_def (N : ℕ) (z zRef : ℕ → ℝ) :
    relL2ErrorNorm N z zRef =
      Real.sqrt
        ((∑ n ∈ Finset.range (N + 1), (z n - zRef n) ^ 2) /
          (∑ n ∈ Finset.range (N + 1), (zRef n) ^ 2)) := rfl

/-- Nonnegativity of `relL2ErrorNorm`. -/
lemma relL2ErrorNorm_nonneg (N : ℕ) (z zRef : ℕ → ℝ) :
    0 ≤ relL2ErrorNorm N z zRef :=
  Real.sqrt_nonneg _

/-- `relL2ErrorNorm` vanishes identically when comparing a trajectory to itself. -/
@[simp, grind =]
lemma relL2ErrorNorm_self (N : ℕ) (zRef : ℕ → ℝ) :
    relL2ErrorNorm N zRef zRef = 0 := by
  simp [relL2ErrorNorm_def]

/-- Under a nonvanishing reference trajectory (`∃ n ≤ N, zRef n ≠ 0`), `relL2ErrorNorm` vanishes
if and only if `z` agrees with `zRef` at every step `0 ≤ n ≤ N`. -/
theorem relL2ErrorNorm_eq_zero_iff (N : ℕ) (z zRef : ℕ → ℝ)
    (hRef : ∃ n ≤ N, zRef n ≠ 0) :
    relL2ErrorNorm N z zRef = 0 ↔ ∀ n ≤ N, z n = zRef n := by
  obtain ⟨n₀, hn₀, hnz⟩ := hRef
  have hn₀_mem : n₀ ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hn₀)
  have hden_pos : 0 < ∑ n ∈ Finset.range (N + 1), (zRef n) ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hnz)
      (Finset.single_le_sum (fun n _ ↦ sq_nonneg (zRef n)) hn₀_mem)
  have hnum_nonneg : 0 ≤ ∑ n ∈ Finset.range (N + 1), (z n - zRef n) ^ 2 :=
    Finset.sum_nonneg fun n _ ↦ sq_nonneg _
  rw [relL2ErrorNorm_def, Real.sqrt_eq_zero (div_nonneg hnum_nonneg hden_pos.le),
    div_eq_zero_iff, or_iff_left hden_pos.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun n _ ↦ sq_nonneg _)]
  constructor
  · intro h n hn
    have hsq := h n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro h n hn
    rw [h n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)), sub_self]
    ring

/-- Peak-to-peak amplitude `max_{n, i} zRef_n^i - min_{n, i} zRef_n^i` of an MDOF reference
trajectory over steps `0 ≤ n ≤ N` and DOFs `Fin (d + 1)`. -/
noncomputable def refRangeSpan (N d : ℕ) (zRef : ℕ → EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p : Fin (N + 1) × Fin (d + 1) ↦ zRef p.1 p.2) -
    Finset.univ.inf' Finset.univ_nonempty (fun p : Fin (N + 1) × Fin (d + 1) ↦ zRef p.1 p.2)

/-- Definitional unfolding of `refRangeSpan`. -/
lemma refRangeSpan_def (N d : ℕ) (zRef : ℕ → EuclideanSpace ℝ (Fin (d + 1))) :
    refRangeSpan N d zRef =
      Finset.univ.sup' Finset.univ_nonempty (fun p : Fin (N + 1) × Fin (d + 1) ↦ zRef p.1 p.2) -
        Finset.univ.inf' Finset.univ_nonempty
          (fun p : Fin (N + 1) × Fin (d + 1) ↦ zRef p.1 p.2) := rfl

/-- Nonnegativity of `refRangeSpan`. -/
lemma refRangeSpan_nonneg (N d : ℕ) (zRef : ℕ → EuclideanSpace ℝ (Fin (d + 1))) :
    0 ≤ refRangeSpan N d zRef := by
  rw [refRangeSpan_def, sub_nonneg]
  have hmem : ((0 : Fin (N + 1)), (0 : Fin (d + 1))) ∈ Finset.univ := Finset.mem_univ _
  exact le_trans
    (Finset.inf'_le (fun p : Fin (N + 1) × Fin (d + 1) ↦ zRef p.1 p.2) hmem)
    (Finset.le_sup' (fun p : Fin (N + 1) × Fin (d + 1) ↦ zRef p.1 p.2) hmem)

/-- Local instantaneous error `ε_n^i(z) = |z_n^i - zRef_n^i| / refRangeSpan N d zRef` at step `n`
and degree of freedom `i`. -/
noncomputable def localInstError (N d : ℕ) (z zRef : ℕ → EuclideanSpace ℝ (Fin (d + 1)))
    (n : ℕ) (i : Fin (d + 1)) : ℝ :=
  |z n i - zRef n i| / refRangeSpan N d zRef

/-- Definitional unfolding of `localInstError`. -/
lemma localInstError_def (N d : ℕ) (z zRef : ℕ → EuclideanSpace ℝ (Fin (d + 1)))
    (n : ℕ) (i : Fin (d + 1)) :
    localInstError N d z zRef n i = |z n i - zRef n i| / refRangeSpan N d zRef := rfl

/-- Nonnegativity of `localInstError`. -/
lemma localInstError_nonneg (N d : ℕ) (z zRef : ℕ → EuclideanSpace ℝ (Fin (d + 1)))
    (n : ℕ) (i : Fin (d + 1)) :
    0 ≤ localInstError N d z zRef n i :=
  div_nonneg (abs_nonneg _) (refRangeSpan_nonneg N d zRef)

/-- `localInstError` vanishes when comparing a trajectory to itself. -/
@[simp, grind =]
lemma localInstError_self (N d : ℕ) (zRef : ℕ → EuclideanSpace ℝ (Fin (d + 1)))
    (n : ℕ) (i : Fin (d + 1)) :
    localInstError N d zRef zRef n i = 0 := by
  simp [localInstError_def]

/-- Maximum instantaneous error `ε_n(z) = max_i ε_n^i(z)` across all DOFs `Fin (d + 1)`. -/
noncomputable def maxInstError (N d : ℕ) (z zRef : ℕ → EuclideanSpace ℝ (Fin (d + 1)))
    (n : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (d + 1) ↦ localInstError N d z zRef n i)

/-- Definitional unfolding of `maxInstError`. -/
lemma maxInstError_def (N d : ℕ) (z zRef : ℕ → EuclideanSpace ℝ (Fin (d + 1))) (n : ℕ) :
    maxInstError N d z zRef n =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin (d + 1) ↦ localInstError N d z zRef n i) := rfl

/-- Every DOF's `localInstError` is bounded above by `maxInstError`. -/
lemma localInstError_le_maxInstError (N d : ℕ) (z zRef : ℕ → EuclideanSpace ℝ (Fin (d + 1)))
    (n : ℕ) (i : Fin (d + 1)) :
    localInstError N d z zRef n i ≤ maxInstError N d z zRef n :=
  Finset.le_sup' (fun j : Fin (d + 1) ↦ localInstError N d z zRef n j) (Finset.mem_univ i)

/-- Nonnegativity of `maxInstError`. -/
lemma maxInstError_nonneg (N d : ℕ) (z zRef : ℕ → EuclideanSpace ℝ (Fin (d + 1))) (n : ℕ) :
    0 ≤ maxInstError N d z zRef n :=
  le_trans (localInstError_nonneg N d z zRef n 0) (localInstError_le_maxInstError N d z zRef n 0)

/-- `maxInstError` vanishes when comparing a trajectory to itself. -/
@[simp, grind =]
lemma maxInstError_self (N d : ℕ) (zRef : ℕ → EuclideanSpace ℝ (Fin (d + 1))) (n : ℕ) :
    maxInstError N d zRef zRef n = 0 :=
  le_antisymm
    (by
      rw [maxInstError_def]
      exact Finset.sup'_le _ _ fun i _ ↦ (localInstError_self N d zRef n i).le)
    (maxInstError_nonneg N d zRef zRef n)

/-- Maximum global error `ε(z) = max_{0 ≤ n ≤ N} ε_n(z)` over all steps and DOFs. -/
noncomputable def maxGlobalError (N d : ℕ) (z zRef : ℕ → EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun n : Fin (N + 1) ↦ maxInstError N d z zRef n)

/-- Definitional unfolding of `maxGlobalError`. -/
lemma maxGlobalError_def (N d : ℕ) (z zRef : ℕ → EuclideanSpace ℝ (Fin (d + 1))) :
    maxGlobalError N d z zRef =
      Finset.univ.sup' Finset.univ_nonempty
        (fun n : Fin (N + 1) ↦ maxInstError N d z zRef n) := rfl

/-- For every `n ≤ N`, `maxInstError` at step `n` is bounded above by `maxGlobalError`. -/
lemma maxInstError_le_maxGlobalError (N d : ℕ) (z zRef : ℕ → EuclideanSpace ℝ (Fin (d + 1)))
    {n : ℕ} (hn : n ≤ N) :
    maxInstError N d z zRef n ≤ maxGlobalError N d z zRef := by
  let nFin : Fin (N + 1) := ⟨n, Nat.lt_succ_of_le hn⟩
  exact Finset.le_sup' (fun m : Fin (N + 1) ↦ maxInstError N d z zRef m) (Finset.mem_univ nFin)

/-- Nonnegativity of `maxGlobalError`. -/
lemma maxGlobalError_nonneg (N d : ℕ) (z zRef : ℕ → EuclideanSpace ℝ (Fin (d + 1))) :
    0 ≤ maxGlobalError N d z zRef :=
  le_trans (maxInstError_nonneg N d z zRef 0)
    (maxInstError_le_maxGlobalError N d z zRef (Nat.zero_le N))

/-- `maxGlobalError` vanishes when comparing a trajectory to itself. -/
@[simp, grind =]
lemma maxGlobalError_self (N d : ℕ) (zRef : ℕ → EuclideanSpace ℝ (Fin (d + 1))) :
    maxGlobalError N d zRef zRef = 0 :=
  le_antisymm
    (by
      rw [maxGlobalError_def]
      exact Finset.sup'_le _ _ fun n _ ↦ (maxInstError_self N d zRef n).le)
    (maxGlobalError_nonneg N d zRef zRef)

/-- Under positive reference span (`0 < refRangeSpan N d zRef`), `maxGlobalError` vanishes if and
only if `z n i = zRef n i` for every step `0 ≤ n ≤ N` and every DOF `i : Fin (d + 1)`. -/
theorem maxGlobalError_eq_zero_iff (N d : ℕ) (z zRef : ℕ → EuclideanSpace ℝ (Fin (d + 1)))
    (hSpan : 0 < refRangeSpan N d zRef) :
    maxGlobalError N d z zRef = 0 ↔ ∀ n ≤ N, ∀ i : Fin (d + 1), z n i = zRef n i := by
  constructor
  · intro h0 n hn i
    have hle : localInstError N d z zRef n i ≤ 0 :=
      (localInstError_le_maxInstError N d z zRef n i).trans
        ((maxInstError_le_maxGlobalError N d z zRef hn).trans h0.le)
    have heq : localInstError N d z zRef n i = 0 :=
      le_antisymm hle (localInstError_nonneg N d z zRef n i)
    rw [localInstError_def, div_eq_zero_iff, or_iff_left hSpan.ne', abs_eq_zero, sub_eq_zero] at heq
    exact heq
  · intro h
    refine le_antisymm ?_ (maxGlobalError_nonneg N d z zRef)
    rw [maxGlobalError_def]
    refine Finset.sup'_le _ _ fun n _ ↦ ?_
    rw [maxInstError_def]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [localInstError_def, h n (Nat.lt_succ_iff.mp n.isLt) i, sub_self, abs_zero, zero_div]

/-! ### 2. Nonlinear SDOF Benchmark Oscillators (Van der Pol and Duffing) -/

private lemma hasDerivAt_euclideanSpace_iff {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    {f' : EuclideanSpace ℝ (Fin d)} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i : Fin d, HasDerivAt (fun s ↦ f s i) (f' i) t := by
  constructor
  · intro hf i
    exact (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (f t) i).comp_hasDerivAt t hf
  · intro hf
    exact (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 (fun i ↦ f t i)).comp_hasDerivAt t
      (hasDerivAt_pi.mpr hf)

private lemma toEuclideanLin_fin_one_apply (c : ℝ) (w : EuclideanSpace ℝ (Fin 1)) :
    Matrix.toEuclideanLin (Matrix.of ![![c]]) w 0 = c * w 0 := by
  simp [Matrix.toLpLin_apply, dotProduct]

/-- Nonlinear damping force `-μ * (1 - u_0^2) * v_0` of the SDOF Van der Pol oscillator. -/
noncomputable def vanDerPolNLForce (μ : ℝ) (u v : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![-μ * (1 - (u 0) ^ 2) * v 0]

/-- Definitional unfolding of `vanDerPolNLForce`. -/
lemma vanDerPolNLForce_def (μ : ℝ) (u v : EuclideanSpace ℝ (Fin 1)) :
    vanDerPolNLForce μ u v = WithLp.toLp 2 ![-μ * (1 - (u 0) ^ 2) * v 0] := rfl

/-- Evaluation of `vanDerPolNLForce` at the single coordinate `0 : Fin 1`. -/
@[simp, grind =]
lemma vanDerPolNLForce_apply_zero (μ : ℝ) (u v : EuclideanSpace ℝ (Fin 1)) :
    vanDerPolNLForce μ u v 0 = -μ * (1 - (u 0) ^ 2) * v 0 := rfl

/-- Equivalence between `SatisfiesStructuralODEAt` with `vanDerPolNLForce μ` and the scalar Van der
Pol differential equation `m * a + k₁ * u - μ * (1 - u^2) * v = fExt`. -/
theorem satisfiesStructuralODEAt_vanDerPol_iff (m k₁ μ : ℝ)
    (fExt u v a : ℝ → EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    SatisfiesStructuralODEAt (Matrix.of ![![m]]) 0 (Matrix.of ![![k₁]])
        (vanDerPolNLForce μ) fExt u v a t ↔
      HasDerivAt (fun s ↦ u s 0) (v t 0) t ∧
        HasDerivAt (fun s ↦ v s 0) (a t 0) t ∧
        m * a t 0 + k₁ * u t 0 - μ * (1 - (u t 0) ^ 2) * v t 0 = fExt t 0 := by
  rw [satisfiesStructuralODEAt_iff, hasDerivAt_euclideanSpace_iff, hasDerivAt_euclideanSpace_iff]
  refine and_congr ⟨fun h ↦ h 0, fun h i ↦ Subsingleton.elim 0 i ▸ h⟩
    (and_congr ⟨fun h ↦ h 0, fun h i ↦ Subsingleton.elim 0 i ▸ h⟩ ?_)
  constructor
  · intro h
    have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) h
    simp only [PiLp.add_apply, map_zero, LinearMap.zero_apply, PiLp.zero_apply,
      toEuclideanLin_fin_one_apply, vanDerPolNLForce_apply_zero] at h0
    linarith
  · intro h
    ext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simp only [PiLp.add_apply, map_zero, LinearMap.zero_apply, PiLp.zero_apply,
      toEuclideanLin_fin_one_apply, vanDerPolNLForce_apply_zero]
    linarith

/-- Cubic restoring force `k₃ * u_0^3` of the SDOF Duffing oscillator. -/
noncomputable def duffingNLForce (k₃ : ℝ) (u : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun _ ↦ WithLp.toLp 2 ![k₃ * (u 0) ^ 3]

/-- Definitional unfolding of `duffingNLForce`. -/
lemma duffingNLForce_def (k₃ : ℝ) (u v : EuclideanSpace ℝ (Fin 1)) :
    duffingNLForce k₃ u v = WithLp.toLp 2 ![k₃ * (u 0) ^ 3] := rfl

/-- Evaluation of `duffingNLForce` at the single coordinate `0 : Fin 1`. -/
@[simp, grind =]
lemma duffingNLForce_apply_zero (k₃ : ℝ) (u v : EuclideanSpace ℝ (Fin 1)) :
    duffingNLForce k₃ u v 0 = k₃ * (u 0) ^ 3 := rfl

/-- Equivalence between `SatisfiesStructuralODEAt` with `duffingNLForce k₃` and the scalar Duffing
differential equation `m * a + c * v + k₁ * u + k₃ * u^3 = fExt`. -/
theorem satisfiesStructuralODEAt_duffing_iff (m c k₁ k₃ : ℝ)
    (fExt u v a : ℝ → EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    SatisfiesStructuralODEAt (Matrix.of ![![m]]) (Matrix.of ![![c]]) (Matrix.of ![![k₁]])
        (duffingNLForce k₃) fExt u v a t ↔
      HasDerivAt (fun s ↦ u s 0) (v t 0) t ∧
        HasDerivAt (fun s ↦ v s 0) (a t 0) t ∧
        m * a t 0 + c * v t 0 + k₁ * u t 0 + k₃ * (u t 0) ^ 3 = fExt t 0 := by
  rw [satisfiesStructuralODEAt_iff, hasDerivAt_euclideanSpace_iff, hasDerivAt_euclideanSpace_iff]
  refine and_congr ⟨fun h ↦ h 0, fun h i ↦ Subsingleton.elim 0 i ▸ h⟩
    (and_congr ⟨fun h ↦ h 0, fun h i ↦ Subsingleton.elim 0 i ▸ h⟩ ?_)
  constructor
  · intro h
    have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) h
    simp only [PiLp.add_apply, toEuclideanLin_fin_one_apply, duffingNLForce_apply_zero] at h0
    linarith
  · intro h
    ext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simp only [PiLp.add_apply, toEuclideanLin_fin_one_apply, duffingNLForce_apply_zero]
    linarith

/-- Lopez--Mickens approximate limit-cycle velocity profile for the Van der Pol oscillator on
`(-sqrt 3, sqrt 3)` used to estimate the maximum pseudo-energy `Ψ_max`. -/
noncomputable def vanDerPolLimitCycleVel (μ u : ℝ) : ℝ :=
  if u ≤ -1 then
    Real.sqrt (3 - u ^ 2)
  else
    Real.sqrt (3 - u ^ 2) + μ * (-(1 / 3 : ℝ) * u ^ 3 + u + 2 / 3)

/-- Definitional unfolding of `vanDerPolLimitCycleVel`. -/
lemma vanDerPolLimitCycleVel_def (μ u : ℝ) :
    vanDerPolLimitCycleVel μ u =
      if u ≤ -1 then
        Real.sqrt (3 - u ^ 2)
      else
        Real.sqrt (3 - u ^ 2) + μ * (-(1 / 3 : ℝ) * u ^ 3 + u + 2 / 3) := rfl

/-- At the junction point `u = -1`, `vanDerPolLimitCycleVel μ (-1)` equals `sqrt 2`. -/
@[simp, grind =]
lemma vanDerPolLimitCycleVel_neg_one (μ : ℝ) :
    vanDerPolLimitCycleVel μ (-1) = Real.sqrt 2 := by
  rw [vanDerPolLimitCycleVel_def]
  norm_num

/-- Strict positivity of the radicand `3 - u^2` across the open interval `(-sqrt 3, sqrt 3)`. -/
lemma three_sub_sq_pos_of_mem_Ioo {u : ℝ} (hu : u ∈ Set.Ioo (-Real.sqrt 3) (Real.sqrt 3)) :
    0 < 3 - u ^ 2 := by
  have habs : |u| < Real.sqrt 3 := abs_lt.mpr hu
  have hsq : u ^ 2 < (Real.sqrt 3) ^ 2 := by
    rw [← sq_abs]
    exact pow_lt_pow_left₀ habs (abs_nonneg u) two_ne_zero
  rw [Real.sq_sqrt (by positivity)] at hsq
  linarith

/-- Continuity of `vanDerPolLimitCycleVel μ` across `(-sqrt 3, sqrt 3)`, including at the piecewise
transition point `u = -1` where the cubic correction vanishes. -/
theorem continuousOn_vanDerPolLimitCycleVel (μ : ℝ) :
    ContinuousOn (vanDerPolLimitCycleVel μ) (Set.Ioo (-Real.sqrt 3) (Real.sqrt 3)) := by
  have hbase : Continuous fun u : ℝ ↦ Real.sqrt (3 - u ^ 2) :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))
  have hcorr : Continuous fun u : ℝ ↦
      Real.sqrt (3 - u ^ 2) + μ * (-(1 / 3 : ℝ) * u ^ 3 + u + 2 / 3) :=
    hbase.add (continuous_const.mul
      (((continuous_const.mul (continuous_id.pow 3)).add continuous_id).add continuous_const))
  have hcont : Continuous (vanDerPolLimitCycleVel μ) := by
    rw [funext (vanDerPolLimitCycleVel_def μ)]
    exact continuous_if_le continuous_id' continuous_const hbase.continuousOn hcorr.continuousOn
      (fun u hu ↦ by subst hu; ring)
  exact hcont.continuousOn

/-! ### 3. Simple Pendulum Conservation and Exact Time-Angle Integral -/

/-- Nonlinear restoring term `(g / L) * sin(θ)` of the simple pendulum equation of motion. -/
noncomputable def simplePendulumNLForce (g L : ℝ) (u : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun _ ↦ WithLp.toLp 2 ![(g / L) * Real.sin (u 0)]

/-- Definitional unfolding of `simplePendulumNLForce`. -/
lemma simplePendulumNLForce_def (g L : ℝ) (u v : EuclideanSpace ℝ (Fin 1)) :
    simplePendulumNLForce g L u v = WithLp.toLp 2 ![(g / L) * Real.sin (u 0)] := rfl

/-- Evaluation of `simplePendulumNLForce` at coordinate `0 : Fin 1`. -/
@[simp, grind =]
lemma simplePendulumNLForce_apply_zero (g L : ℝ) (u v : EuclideanSpace ℝ (Fin 1)) :
    simplePendulumNLForce g L u v 0 = (g / L) * Real.sin (u 0) := rfl

/-- Equivalence between `SatisfiesStructuralODEAt` with `simplePendulumNLForce g L` and the scalar
simple pendulum equation `θ''(t) + (g / L) * sin(θ(t)) = 0`. -/
theorem satisfiesStructuralODEAt_simplePendulum_iff (g L : ℝ)
    (u v a : ℝ → EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    SatisfiesStructuralODEAt (Matrix.of ![![1]]) 0 0 (simplePendulumNLForce g L) 0 u v a t ↔
      HasDerivAt (fun s ↦ u s 0) (v t 0) t ∧
        HasDerivAt (fun s ↦ v s 0) (a t 0) t ∧
        a t 0 + (g / L) * Real.sin (u t 0) = 0 := by
  rw [satisfiesStructuralODEAt_iff, hasDerivAt_euclideanSpace_iff, hasDerivAt_euclideanSpace_iff]
  refine and_congr ⟨fun h ↦ h 0, fun h i ↦ Subsingleton.elim 0 i ▸ h⟩
    (and_congr ⟨fun h ↦ h 0, fun h i ↦ Subsingleton.elim 0 i ▸ h⟩ ?_)
  constructor
  · intro h
    have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) h
    simp only [PiLp.add_apply, map_zero, LinearMap.zero_apply, Pi.zero_apply, PiLp.zero_apply,
      toEuclideanLin_fin_one_apply, simplePendulumNLForce_apply_zero] at h0
    linarith
  · intro h
    ext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simp only [PiLp.add_apply, map_zero, LinearMap.zero_apply, Pi.zero_apply, PiLp.zero_apply,
      toEuclideanLin_fin_one_apply, simplePendulumNLForce_apply_zero]
    linarith

/-- Global Euclidean norm bound `‖simplePendulumNLForce g L u v‖ ≤ g / L` for `0 ≤ g`, `0 < L`. -/
theorem norm_simplePendulumNLForce_le {g L : ℝ} (hg : 0 ≤ g) (hL : 0 < L)
    (u v : EuclideanSpace ℝ (Fin 1)) :
    ‖simplePendulumNLForce g L u v‖ ≤ g / L := by
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs,
    simplePendulumNLForce_apply_zero, abs_mul, abs_of_nonneg (div_nonneg hg hL.le)]
  exact mul_le_of_le_one_right (div_nonneg hg hL.le) (Real.abs_sin_le_one (u 0))

/-- Mechanical energy `(1 / 2) * ω^2 - (g / L) * cos(θ)` per unit `m L^2` of the simple pendulum. -/
noncomputable def simplePendulumEnergy (g L θ ω : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ω ^ 2 - (g / L) * Real.cos θ

/-- Definitional unfolding of `simplePendulumEnergy`. -/
lemma simplePendulumEnergy_def (g L θ ω : ℝ) :
    simplePendulumEnergy g L θ ω = (1 / 2 : ℝ) * ω ^ 2 - (g / L) * Real.cos θ := rfl

/-- Zero instantaneous rate of change of `simplePendulumEnergy` along solutions of the simple
pendulum ODE. -/
lemma hasDerivAt_simplePendulumEnergy {g L s : ℝ} {θ ω : ℝ → ℝ} {αs : ℝ}
    (hθ : HasDerivAt θ (ω s) s) (hω : HasDerivAt ω αs s)
    (hODE : αs + (g / L) * Real.sin (θ s) = 0) :
    HasDerivAt (fun τ ↦ simplePendulumEnergy g L (θ τ) (ω τ)) 0 s := by
  have hkin : HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * (ω τ) ^ 2)
      ((1 / 2 : ℝ) * (αs * ω s + ω s * αs)) s := by
    simpa only [sq] using (hω.fun_mul hω).const_mul (1 / 2 : ℝ)
  have hpot : HasDerivAt (fun τ ↦ (g / L) * Real.cos (θ τ))
      ((g / L) * (-Real.sin (θ s) * ω s)) s :=
    ((Real.hasDerivAt_cos (θ s)).comp s hθ).const_mul (g / L)
  have hzero : (1 / 2 : ℝ) * (αs * ω s + ω s * αs) - (g / L) * (-Real.sin (θ s) * ω s) = 0 := by
    linear_combination ω s * hODE
  rw [← hzero]
  simpa only [simplePendulumEnergy_def] using hkin.fun_sub hpot

/-- Conservation of `simplePendulumEnergy` on `[0, t]` (or `[t, 0]`) along any solution of the
simple pendulum ODE. -/
theorem simplePendulumEnergy_conservation {g L t : ℝ} {θ ω α : ℝ → ℝ}
    (hODE : ∀ s ∈ Set.uIcc 0 t,
      HasDerivAt θ (ω s) s ∧ HasDerivAt ω (α s) s ∧ α s + (g / L) * Real.sin (θ s) = 0) :
    simplePendulumEnergy g L (θ t) (ω t) = simplePendulumEnergy g L (θ 0) (ω 0) := by
  have hderiv : ∀ s ∈ Set.uIcc 0 t,
      HasDerivAt (fun τ ↦ simplePendulumEnergy g L (θ τ) (ω τ)) 0 s := fun s hs ↦
    hasDerivAt_simplePendulumEnergy (hODE s hs).1 (hODE s hs).2.1 (hODE s hs).2.2
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hint
  linarith

/-- First-integral velocity identity `ω(t)^2 = ω(0)^2 + 2 * (g / L) * (cos(θ(t)) - cos(θ(0)))`
along any solution of the simple pendulum ODE. -/
theorem simplePendulum_vel_sq_eq {g L t : ℝ} {θ ω α : ℝ → ℝ}
    (hODE : ∀ s ∈ Set.uIcc 0 t,
      HasDerivAt θ (ω s) s ∧ HasDerivAt ω (α s) s ∧ α s + (g / L) * Real.sin (θ s) = 0) :
    (ω t) ^ 2 = (ω 0) ^ 2 + 2 * (g / L) * (Real.cos (θ t) - Real.cos (θ 0)) := by
  have hcons := simplePendulumEnergy_conservation hODE
  rw [simplePendulumEnergy_def, simplePendulumEnergy_def] at hcons
  linarith

/-- Strict positivity of the radicand `v₀^2 + 2 * (g / L) * (cos z - cos θ₀)` across the entire
integration interval `Set.uIcc θ₀ (θ t)` whenever `ω` is nonvanishing on `Set.Icc 0 t`. -/
lemma simplePendulum_radicand_pos_on_uIcc {g L θ₀ v₀ t : ℝ} {θ ω : ℝ → ℝ}
    (ht : 0 ≤ t) (hθ0 : θ 0 = θ₀)
    (hθ : ∀ s ∈ Set.Icc 0 t, HasDerivAt θ (ω s) s)
    (hEnergy : ∀ s ∈ Set.Icc 0 t,
      (ω s) ^ 2 = v₀ ^ 2 + 2 * (g / L) * (Real.cos (θ s) - Real.cos θ₀))
    (hω : ∀ s ∈ Set.Icc 0 t, ω s ≠ 0) :
    ∀ z ∈ Set.uIcc θ₀ (θ t), 0 < v₀ ^ 2 + 2 * (g / L) * (Real.cos z - Real.cos θ₀) := by
  have huIcc : Set.uIcc 0 t = Set.Icc 0 t := Set.uIcc_of_le ht
  have hcont : ContinuousOn θ (Set.uIcc 0 t) := by
    rw [huIcc]
    exact fun s hs ↦ (hθ s hs).continuousAt.continuousWithinAt
  intro z hz
  rw [← hθ0] at hz
  obtain ⟨s, hs, rfl⟩ := intermediate_value_uIcc hcont hz
  rw [huIcc] at hs
  rw [← hEnergy s hs]
  exact sq_pos_of_ne_zero (hω s hs)

/-- Exact analytical time-angle integral
`t = ∫_{θ₀}^{θ(t)} 1 / sqrt(v₀^2 + 2(g/L)(cos z - cos θ₀))` on `[0, t]` when `θ` has strictly
positive derivative `ω` satisfying `ω(s)^2 = v₀^2 + 2(g/L)(cos(θ(s)) - cos θ₀)`. -/
theorem simplePendulum_time_eq_integral_pos {g L θ₀ v₀ t : ℝ} {θ ω : ℝ → ℝ}
    (ht : 0 ≤ t) (hθ0 : θ 0 = θ₀)
    (hθ : ∀ s ∈ Set.Icc 0 t, HasDerivAt θ (ω s) s)
    (hEnergy : ∀ s ∈ Set.Icc 0 t,
      (ω s) ^ 2 = v₀ ^ 2 + 2 * (g / L) * (Real.cos (θ s) - Real.cos θ₀))
    (hω : ∀ s ∈ Set.Icc 0 t, 0 < ω s) :
    t = ∫ z in θ₀..(θ t),
      1 / Real.sqrt (v₀ ^ 2 + 2 * (g / L) * (Real.cos z - Real.cos θ₀)) := by
  let q : ℝ → ℝ := fun z ↦ 1 / Real.sqrt (v₀ ^ 2 + 2 * (g / L) * (Real.cos z - Real.cos θ₀))
  have huIcc : Set.uIcc 0 t = Set.Icc 0 t := Set.uIcc_of_le ht
  have hcont : ContinuousOn θ (Set.uIcc 0 t) := by
    rw [huIcc]
    exact fun s hs ↦ (hθ s hs).continuousAt.continuousWithinAt
  have hIoo : Set.Ioo (min 0 t) (max 0 t) ⊆ Set.Icc 0 t := by
    rw [min_eq_left ht, max_eq_right ht]
    exact Set.Ioo_subset_Icc_self
  have hsubst := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := q) hcont
    (fun s hs ↦ hθ s (hIoo hs)) (fun s hs ↦ (hω s (hIoo hs)).le)
  rw [hθ0] at hsubst
  rw [← hsubst]
  have hcongr : ∫ s in (0 : ℝ)..t, (q ∘ θ) s * ω s = ∫ _ in (0 : ℝ)..t, (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [huIcc] at hs
    have hpos := hω s hs
    simp only [Function.comp_apply, q, ← hEnergy s hs, Real.sqrt_sq hpos.le]
    exact one_div_mul_cancel hpos.ne'
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]

/-- Exact analytical time-angle integral
`t = -∫_{θ₀}^{θ(t)} 1 / sqrt(v₀^2 + 2(g/L)(cos z - cos θ₀))` on `[0, t]` when `θ` has strictly
negative derivative `ω` satisfying `ω(s)^2 = v₀^2 + 2(g/L)(cos(θ(s)) - cos θ₀)`. -/
theorem simplePendulum_time_eq_integral_neg {g L θ₀ v₀ t : ℝ} {θ ω : ℝ → ℝ}
    (ht : 0 ≤ t) (hθ0 : θ 0 = θ₀)
    (hθ : ∀ s ∈ Set.Icc 0 t, HasDerivAt θ (ω s) s)
    (hEnergy : ∀ s ∈ Set.Icc 0 t,
      (ω s) ^ 2 = v₀ ^ 2 + 2 * (g / L) * (Real.cos (θ s) - Real.cos θ₀))
    (hω : ∀ s ∈ Set.Icc 0 t, ω s < 0) :
    t = -∫ z in θ₀..(θ t),
      1 / Real.sqrt (v₀ ^ 2 + 2 * (g / L) * (Real.cos z - Real.cos θ₀)) := by
  let q : ℝ → ℝ := fun z ↦ 1 / Real.sqrt (v₀ ^ 2 + 2 * (g / L) * (Real.cos z - Real.cos θ₀))
  have huIcc : Set.uIcc 0 t = Set.Icc 0 t := Set.uIcc_of_le ht
  have hcont : ContinuousOn θ (Set.uIcc 0 t) := by
    rw [huIcc]
    exact fun s hs ↦ (hθ s hs).continuousAt.continuousWithinAt
  have hIoo : Set.Ioo (min 0 t) (max 0 t) ⊆ Set.Icc 0 t := by
    rw [min_eq_left ht, max_eq_right ht]
    exact Set.Ioo_subset_Icc_self
  have hsubst := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos (g := q) hcont
    (fun s hs ↦ hθ s (hIoo hs)) (fun s hs ↦ (hω s (hIoo hs)).le)
  rw [hθ0] at hsubst
  rw [← hsubst]
  have hcongr : ∫ s in (0 : ℝ)..t, (q ∘ θ) s * ω s = ∫ _ in (0 : ℝ)..t, (-1 : ℝ) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [huIcc] at hs
    have hneg := hω s hs
    have hsqrt : Real.sqrt ((ω s) ^ 2) = -ω s := by
      rw [Real.sqrt_sq_eq_abs, abs_of_neg hneg]
    simp only [Function.comp_apply, q, ← hEnergy s hs, hsqrt]
    have hne : ω s ≠ 0 := hneg.ne
    field_simp [hne]
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Exact positive-velocity time-angle integral
`t = ∫_{θ₀}^{θ(t)} 1 / sqrt(v₀^2 + 2(g/L)(cos z - cos θ₀))` derived directly from the simple
pendulum initial-value problem `θ'' + (g/L) sin θ = 0`, `θ(0) = θ₀`, `ω(0) = v₀` when `0 < ω` on
`[0, t]`. -/
theorem simplePendulum_ode_time_eq_integral_pos {g L θ₀ v₀ t : ℝ} {θ ω α : ℝ → ℝ}
    (ht : 0 ≤ t) (hθ0 : θ 0 = θ₀) (hv0 : ω 0 = v₀)
    (hODE : ∀ s ∈ Set.Icc 0 t,
      HasDerivAt θ (ω s) s ∧ HasDerivAt ω (α s) s ∧ α s + (g / L) * Real.sin (θ s) = 0)
    (hω : ∀ s ∈ Set.Icc 0 t, 0 < ω s) :
    t = ∫ z in θ₀..(θ t),
      1 / Real.sqrt (v₀ ^ 2 + 2 * (g / L) * (Real.cos z - Real.cos θ₀)) := by
  refine simplePendulum_time_eq_integral_pos ht hθ0 (fun s hs ↦ (hODE s hs).1) (fun s hs ↦ ?_) hω
  have hsub : Set.uIcc 0 s ⊆ Set.Icc 0 t := by
    rw [Set.uIcc_of_le hs.1]
    exact fun τ hτ ↦ ⟨hτ.1, hτ.2.trans hs.2⟩
  have hvel := simplePendulum_vel_sq_eq (t := s) (fun τ hτ ↦ hODE τ (hsub hτ))
  rwa [hv0, hθ0] at hvel

/-- Exact negative-velocity time-angle integral
`t = -∫_{θ₀}^{θ(t)} 1 / sqrt(v₀^2 + 2(g/L)(cos z - cos θ₀))` derived directly from the simple
pendulum initial-value problem `θ'' + (g/L) sin θ = 0`, `θ(0) = θ₀`, `ω(0) = v₀` when `ω < 0` on
`[0, t]`. -/
theorem simplePendulum_ode_time_eq_integral_neg {g L θ₀ v₀ t : ℝ} {θ ω α : ℝ → ℝ}
    (ht : 0 ≤ t) (hθ0 : θ 0 = θ₀) (hv0 : ω 0 = v₀)
    (hODE : ∀ s ∈ Set.Icc 0 t,
      HasDerivAt θ (ω s) s ∧ HasDerivAt ω (α s) s ∧ α s + (g / L) * Real.sin (θ s) = 0)
    (hω : ∀ s ∈ Set.Icc 0 t, ω s < 0) :
    t = -∫ z in θ₀..(θ t),
      1 / Real.sqrt (v₀ ^ 2 + 2 * (g / L) * (Real.cos z - Real.cos θ₀)) := by
  refine simplePendulum_time_eq_integral_neg ht hθ0 (fun s hs ↦ (hODE s hs).1) (fun s hs ↦ ?_) hω
  have hsub : Set.uIcc 0 s ⊆ Set.Icc 0 t := by
    rw [Set.uIcc_of_le hs.1]
    exact fun τ hτ ↦ ⟨hτ.1, hτ.2.trans hs.2⟩
  have hvel := simplePendulum_vel_sq_eq (t := s) (fun τ hτ ↦ hODE τ (hsub hτ))
  rwa [hv0, hθ0] at hvel

/-! ### 4. 2-DOF Elastic Spring-Pendulum and Manufactured Analytical Solution -/

/-- Linear stiffness matrix `[[kSpring / m, 0], [0, 0]]` of the 2-DOF elastic spring-pendulum. -/
noncomputable def springPendulumStiffness (kSpring m : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![kSpring / m, 0], ![0, 0]]

/-- Definitional unfolding of `springPendulumStiffness`. -/
lemma springPendulumStiffness_def (kSpring m : ℝ) :
    springPendulumStiffness kSpring m = Matrix.of ![![kSpring / m, 0], ![0, 0]] := rfl

/-- Symmetry of `springPendulumStiffness`. -/
lemma springPendulumStiffness_isSymm (kSpring m : ℝ) :
    (springPendulumStiffness kSpring m).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [springPendulumStiffness_def, Matrix.transpose_apply]

/-- Positive semi-definiteness of `springPendulumStiffness kSpring m` for `0 ≤ kSpring` and
`0 < m`. -/
theorem springPendulumStiffness_posSemidef {kSpring m : ℝ} (hk : 0 ≤ kSpring) (hm : 0 < m) :
    (springPendulumStiffness kSpring m).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (springPendulumStiffness_isSymm kSpring m)) fun x ↦ ?_
  simp only [Fin.sum_univ_two, dotProduct, Matrix.mulVec, springPendulumStiffness_def,
    Matrix.of_apply, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hkm : 0 ≤ kSpring / m := div_nonneg hk hm.le
  have hsq : 0 ≤ x 0 * (kSpring / m * x 0) := by
    have : x 0 * (kSpring / m * x 0) = (kSpring / m) * (x 0) ^ 2 := by ring
    rw [this]
    exact mul_nonneg hkm (sq_nonneg _)
  linarith

/-- Velocity-dependent nonlinear internal force vector of the 2-DOF elastic spring-pendulum. -/
noncomputable def springPendulumNLForce (L₀ g : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![-(L₀ + u 0) * (v 1) ^ 2 - g * Real.cos (u 1),
      (2 * v 0 * v 1 + g * Real.sin (u 1)) / (L₀ + u 0)]

/-- Definitional unfolding of `springPendulumNLForce`. -/
lemma springPendulumNLForce_def (L₀ g : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    springPendulumNLForce L₀ g u v =
      WithLp.toLp 2
        ![-(L₀ + u 0) * (v 1) ^ 2 - g * Real.cos (u 1),
          (2 * v 0 * v 1 + g * Real.sin (u 1)) / (L₀ + u 0)] := rfl

/-- Radial (`0`) component of `springPendulumNLForce`. -/
@[simp, grind =]
lemma springPendulumNLForce_apply_zero (L₀ g : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    springPendulumNLForce L₀ g u v 0 = -(L₀ + u 0) * (v 1) ^ 2 - g * Real.cos (u 1) := rfl

/-- Circumferential (`1`) component of `springPendulumNLForce`. -/
@[simp, grind =]
lemma springPendulumNLForce_apply_one (L₀ g : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    springPendulumNLForce L₀ g u v 1 = (2 * v 0 * v 1 + g * Real.sin (u 1)) / (L₀ + u 0) := rfl

/-- Manufactured displacement solution `x(t) = θ(t) = (1 / 10) * sin(2π t)` for the 2-DOF
spring-pendulum benchmark. -/
noncomputable def springPendulumManDisp (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 / 10 : ℝ) * Real.sin (2 * Real.pi * t),
    (1 / 10 : ℝ) * Real.sin (2 * Real.pi * t)]

/-- Definitional unfolding of `springPendulumManDisp`. -/
lemma springPendulumManDisp_def (t : ℝ) :
    springPendulumManDisp t =
      WithLp.toLp 2 ![(1 / 10 : ℝ) * Real.sin (2 * Real.pi * t),
        (1 / 10 : ℝ) * Real.sin (2 * Real.pi * t)] := rfl

/-- Strict positivity `0 < L₀ + x(t)` of the instantaneous pendulum length along
`springPendulumManDisp` whenever `1 / 10 < L₀` (including the benchmark `L₀ = 1 / 2`). -/
theorem springPendulum_len_pos {L₀ : ℝ} (hL₀ : 1 / 10 < L₀) (t : ℝ) :
    0 < L₀ + springPendulumManDisp t 0 := by
  have hsin : -1 ≤ Real.sin (2 * Real.pi * t) := Real.neg_one_le_sin _
  simp only [springPendulumManDisp_def, PiLp.toLp_apply, Matrix.cons_val_zero]
  linarith

/-- Manufactured velocity `x'(t) = θ'(t) = (π / 5) * cos(2π t)` of the spring-pendulum benchmark. -/
noncomputable def springPendulumManVel (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(Real.pi / 5) * Real.cos (2 * Real.pi * t),
    (Real.pi / 5) * Real.cos (2 * Real.pi * t)]

/-- Definitional unfolding of `springPendulumManVel`. -/
lemma springPendulumManVel_def (t : ℝ) :
    springPendulumManVel t =
      WithLp.toLp 2 ![(Real.pi / 5) * Real.cos (2 * Real.pi * t),
        (Real.pi / 5) * Real.cos (2 * Real.pi * t)] := rfl

/-- Manufactured acceleration `x''(t) = θ''(t) = -(2π^2 / 5) * sin(2π t)` of the spring-pendulum
benchmark. -/
noncomputable def springPendulumManAcc (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(2 * Real.pi ^ 2 / 5) * Real.sin (2 * Real.pi * t),
    -(2 * Real.pi ^ 2 / 5) * Real.sin (2 * Real.pi * t)]

/-- Definitional unfolding of `springPendulumManAcc`. -/
lemma springPendulumManAcc_def (t : ℝ) :
    springPendulumManAcc t =
      WithLp.toLp 2 ![-(2 * Real.pi ^ 2 / 5) * Real.sin (2 * Real.pi * t),
        -(2 * Real.pi ^ 2 / 5) * Real.sin (2 * Real.pi * t)] := rfl

/-- Manufactured external forcing `(f_x(t), f_θ(t))` obtained by substituting the trigonometric
manufactured trajectory `x(t) = θ(t) = (1 / 10) * sin(2π t)` into the 2-DOF elastic
spring-pendulum equations of motion. -/
noncomputable def springPendulumManForce (kSpring m L₀ g t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let x := (1 / 10 : ℝ) * Real.sin (2 * Real.pi * t)
  let dx := (Real.pi / 5) * Real.cos (2 * Real.pi * t)
  let ddx := -(2 * Real.pi ^ 2 / 5) * Real.sin (2 * Real.pi * t)
  WithLp.toLp 2
    ![ddx + (kSpring / m) * x - (L₀ + x) * dx ^ 2 - g * Real.cos x,
      ddx + (2 * dx ^ 2 + g * Real.sin x) / (L₀ + x)]

/-- Definitional unfolding of `springPendulumManForce`. -/
lemma springPendulumManForce_def (kSpring m L₀ g t : ℝ) :
    springPendulumManForce kSpring m L₀ g t =
      let x := (1 / 10 : ℝ) * Real.sin (2 * Real.pi * t)
      let dx := (Real.pi / 5) * Real.cos (2 * Real.pi * t)
      let ddx := -(2 * Real.pi ^ 2 / 5) * Real.sin (2 * Real.pi * t)
      WithLp.toLp 2
        ![ddx + (kSpring / m) * x - (L₀ + x) * dx ^ 2 - g * Real.cos x,
          ddx + (2 * dx ^ 2 + g * Real.sin x) / (L₀ + x)] := rfl

/-- Exact global structural-ODE verification that `(springPendulumManDisp, springPendulumManVel,
springPendulumManAcc)` solves the 2-DOF elastic spring-pendulum system under
`springPendulumManForce`. -/
theorem isStructuralSolution_springPendulumMan (kSpring m L₀ g : ℝ) :
    IsStructuralSolution (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (springPendulumStiffness kSpring m)
      (springPendulumNLForce L₀ g) (springPendulumManForce kSpring m L₀ g)
      springPendulumManDisp springPendulumManVel springPendulumManAcc := by
  rw [isStructuralSolution_iff]
  intro t
  rw [satisfiesStructuralODEAt_iff, hasDerivAt_euclideanSpace_iff, hasDerivAt_euclideanSpace_iff]
  have harg : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have hd1 : HasDerivAt (fun s : ℝ ↦ (1 / 10 : ℝ) * Real.sin (2 * Real.pi * s))
      ((Real.pi / 5) * Real.cos (2 * Real.pi * t)) t := by
    have heq : (1 / 10 : ℝ) * (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) =
        (Real.pi / 5) * Real.cos (2 * Real.pi * t) := by ring
    exact heq ▸ (harg.sin.const_mul (1 / 10 : ℝ))
  have hd2 : HasDerivAt (fun s : ℝ ↦ (Real.pi / 5) * Real.cos (2 * Real.pi * s))
      (-(2 * Real.pi ^ 2 / 5) * Real.sin (2 * Real.pi * t)) t := by
    have heq : (Real.pi / 5) * (-Real.sin (2 * Real.pi * t) * (2 * Real.pi)) =
        -(2 * Real.pi ^ 2 / 5) * Real.sin (2 * Real.pi * t) := by ring
    exact heq ▸ (harg.cos.const_mul (Real.pi / 5))
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simpa [springPendulumManDisp_def, springPendulumManVel_def] using hd1
  · fin_cases i <;> simpa [springPendulumManVel_def, springPendulumManAcc_def] using hd2
  · ext i
    fin_cases i
    · rw [Fin.zero_eta]
      simp only [PiLp.add_apply, map_zero, LinearMap.zero_apply, PiLp.zero_apply,
        Matrix.toLpLin_apply, Matrix.one_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        springPendulumStiffness_def, Matrix.of_apply, springPendulumNLForce_apply_zero,
        springPendulumManDisp_def, springPendulumManVel_def, springPendulumManAcc_def,
        springPendulumManForce_def, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · rw [Fin.mk_one]
      simp only [PiLp.add_apply, map_zero, LinearMap.zero_apply, PiLp.zero_apply,
        Matrix.toLpLin_apply, Matrix.one_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        springPendulumStiffness_def, Matrix.of_apply, springPendulumNLForce_apply_one,
        springPendulumManDisp_def, springPendulumManVel_def, springPendulumManAcc_def,
        springPendulumManForce_def, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring

/-! ### 5. $N$-DOF Series Duffing Oscillator and Seismic / Bouc--Wen Formulations -/

/-- Lumped diagonal mass matrix `diag(m_0, ..., m_{N-1})` of an `N`-DOF series chain. -/
def mdofSeriesMass {N : ℕ} (m : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal m

/-- Definitional unfolding of `mdofSeriesMass`. -/
lemma mdofSeriesMass_def {N : ℕ} (m : Fin N → ℝ) :
    mdofSeriesMass m = Matrix.diagonal m := rfl

open scoped ComplexOrder in
/-- Positive definiteness of `mdofSeriesMass m` whenever all story masses `m i` are positive. -/
theorem mdofSeriesMass_posDef {N : ℕ} {m : Fin N → ℝ} (hm : ∀ i, 0 < m i) :
    (mdofSeriesMass m).PosDef := by
  rw [mdofSeriesMass_def, Matrix.posDef_diagonal_iff]
  exact hm

/-- Symmetric tridiagonal operator of an `N`-story series chain fixed at the base and free at the
top story, parameterizing both linear damping `C` and linear stiffness `K`. -/
def mdofSeriesTridiag {N : ℕ} (kCoeff : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if j = i then
      kCoeff i + (if h : (i : ℕ) + 1 < N then kCoeff ⟨(i : ℕ) + 1, h⟩ else 0)
    else if (j : ℕ) + 1 = (i : ℕ) then
      -kCoeff i
    else if (i : ℕ) + 1 = (j : ℕ) then
      -kCoeff j
    else
      0

/-- Definitional unfolding of `mdofSeriesTridiag`. -/
lemma mdofSeriesTridiag_def {N : ℕ} (kCoeff : Fin N → ℝ) :
    mdofSeriesTridiag kCoeff =
      Matrix.of fun i j ↦
        if j = i then
          kCoeff i + (if h : (i : ℕ) + 1 < N then kCoeff ⟨(i : ℕ) + 1, h⟩ else 0)
        else if (j : ℕ) + 1 = (i : ℕ) then
          -kCoeff i
        else if (i : ℕ) + 1 = (j : ℕ) then
          -kCoeff j
        else
          0 := rfl

/-- Symmetry of `mdofSeriesTridiag kCoeff`. -/
lemma mdofSeriesTridiag_isSymm {N : ℕ} (kCoeff : Fin N → ℝ) :
    (mdofSeriesTridiag kCoeff).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, mdofSeriesTridiag_def, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    by_cases h1 : (j : ℕ) + 1 = (i : ℕ)
    · have hnot : ¬ ((i : ℕ) + 1 = (j : ℕ)) := by omega
      simp [h1, hnot]
    · by_cases h2 : (i : ℕ) + 1 = (j : ℕ)
      · simp [h1, h2]
      · simp [h1, h2]

/-- Story-wise equilibrium action `(mdofSeriesTridiag kCoeff *ᵥ u) i` of an `N`-DOF series chain:
`k_i (u_i - u_{i-1}) + k_{i+1} (u_i - u_{i+1})` with `u_{-1} = 0` at the fixed base and no spring
above story `N - 1`. -/
theorem mdofSeriesTridiag_mulVec_apply {N : ℕ} (kCoeff : Fin N → ℝ) (u : Fin N → ℝ)
    (i : Fin N) :
    (mdofSeriesTridiag kCoeff *ᵥ u) i =
      kCoeff i * (u i - if h : 0 < (i : ℕ) then u ⟨(i : ℕ) - 1, by omega⟩ else 0) +
        if h : (i : ℕ) + 1 < N then
          kCoeff ⟨(i : ℕ) + 1, h⟩ * (u i - u ⟨(i : ℕ) + 1, h⟩)
        else 0 := by
  have hentry : ∀ j : Fin N, mdofSeriesTridiag kCoeff i j * u j =
      (if j = i then (kCoeff i + if h : (i : ℕ) + 1 < N then kCoeff ⟨(i : ℕ) + 1, h⟩ else 0) * u j
        else 0) +
      (if (j : ℕ) + 1 = (i : ℕ) then -kCoeff i * u j else 0) +
      (if (i : ℕ) + 1 = (j : ℕ) then -kCoeff j * u j else 0) := by
    intro j
    rw [mdofSeriesTridiag_def, Matrix.of_apply]
    by_cases h1 : j = i
    · subst h1; simp
    · simp only [h1, ↓reduceIte, zero_add]
      by_cases h2 : (j : ℕ) + 1 = (i : ℕ)
      · have h3 : ¬ ((i : ℕ) + 1 = (j : ℕ)) := by omega
        simp [h2, h3]
      · simp only [h2, ↓reduceIte, zero_add]
        split_ifs <;> ring
  simp only [Matrix.mulVec, dotProduct, hentry, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  have hsub : (∑ x : Fin N, if (x : ℕ) + 1 = (i : ℕ) then -kCoeff i * u x else 0) =
      if h : 0 < (i : ℕ) then -kCoeff i * u ⟨(i : ℕ) - 1, by omega⟩ else 0 := by
    split_ifs with h0
    · let iPrev : Fin N := ⟨(i : ℕ) - 1, by omega⟩
      have heq : ∀ x : Fin N, ((x : ℕ) + 1 = (i : ℕ)) ↔ x = iPrev := fun x ↦ by
        rw [Fin.ext_iff]; dsimp [iPrev]; omega
      simp [heq, iPrev]
    · refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hne : (x : ℕ) + 1 ≠ (i : ℕ) := by omega
      simp [hne]
  have hsup : (∑ x : Fin N, if (i : ℕ) + 1 = (x : ℕ) then -kCoeff x * u x else 0) =
      if h : (i : ℕ) + 1 < N then -kCoeff ⟨(i : ℕ) + 1, h⟩ * u ⟨(i : ℕ) + 1, h⟩ else 0 := by
    split_ifs with h1
    · let iNext : Fin N := ⟨(i : ℕ) + 1, h1⟩
      have heq : ∀ x : Fin N, ((i : ℕ) + 1 = (x : ℕ)) ↔ x = iNext := fun x ↦ by
        rw [Fin.ext_iff]; dsimp [iNext]; omega
      simp [heq, iNext]
    · refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hne : (i : ℕ) + 1 ≠ (x : ℕ) := by have := x.isLt; omega
      simp [hne]
  rw [hsub, hsup]
  split_ifs <;> ring

/-- Exact interstory sum-of-squares identity for the quadratic form of `mdofSeriesTridiag`:
`u^T A u = k_0 u_0^2 + ∑_{i=0}^{N-1} k_{i+1} (u_{i+1} - u_i)^2`. -/
theorem inner_mdofSeriesTridiag {N : ℕ} (kCoeff : Fin (N + 1) → ℝ)
    (u : EuclideanSpace ℝ (Fin (N + 1))) :
    inner ℝ u (Matrix.toEuclideanLin (mdofSeriesTridiag kCoeff) u) =
      kCoeff 0 * (u 0) ^ 2 + ∑ i : Fin N, kCoeff i.succ * (u i.succ - u i.castSucc) ^ 2 := by
  have hdot : inner ℝ u (Matrix.toEuclideanLin (mdofSeriesTridiag kCoeff) u) =
      ∑ i : Fin (N + 1), u i * (mdofSeriesTridiag kCoeff *ᵥ u.ofLp) i := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hdot]
  simp only [mdofSeriesTridiag_mulVec_apply, mul_add, Finset.sum_add_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have h0 : ¬ (0 < ((0 : Fin (N + 1)) : ℕ)) := by simp
  have hlast : ¬ (((Fin.last N : Fin (N + 1)) : ℕ) + 1 < N + 1) := by simp
  simp only [h0, hlast, ↓reduceDIte, sub_zero, mul_zero, add_zero]
  have hleft : ∀ i : Fin N,
      u i.succ * (kCoeff i.succ *
        (u i.succ - if h : 0 < (i.succ : ℕ) then u ⟨(i.succ : ℕ) - 1, by omega⟩ else 0)) =
      u i.succ * (kCoeff i.succ * (u i.succ - u i.castSucc)) := fun i ↦ by
    have hpos : 0 < (i.succ : ℕ) := by simp
    rw [dite_eq_left hpos]
    have hprev : (⟨(i.succ : ℕ) - 1, by omega⟩ : Fin (N + 1)) = i.castSucc := by ext; simp
    rw [hprev]
  have hright : ∀ i : Fin N,
      u i.castSucc * (if h : (i.castSucc : ℕ) + 1 < N + 1 then
        kCoeff ⟨(i.castSucc : ℕ) + 1, h⟩ * (u i.castSucc - u ⟨(i.castSucc : ℕ) + 1, h⟩) else 0) =
      u i.castSucc * (kCoeff i.succ * (u i.castSucc - u i.succ)) := fun i ↦ by
    have hlt : (i.castSucc : ℕ) + 1 < N + 1 := Nat.succ_lt_succ i.isLt
    rw [dite_eq_left hlt]
    have hnext : (⟨(i.castSucc : ℕ) + 1, hlt⟩ : Fin (N + 1)) = i.succ := by ext; simp
    rw [hnext]
  simp only [hleft, hright]
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Positive semi-definiteness of `mdofSeriesTridiag c` whenever all interstory coefficients `c i`
are nonnegative. -/
theorem mdofSeriesTridiag_posSemidef {N : ℕ} {c : Fin N → ℝ} (hc : ∀ i, 0 ≤ c i) :
    (mdofSeriesTridiag c).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (mdofSeriesTridiag_isSymm c)) fun x ↦ ?_
  rcases N with _ | m
  · simp
  · have hquad := inner_mdofSeriesTridiag c (WithLp.toLp 2 x)
    have hdot : star x ⬝ᵥ (mdofSeriesTridiag c *ᵥ x) =
        inner ℝ (WithLp.toLp 2 x)
          (Matrix.toEuclideanLin (mdofSeriesTridiag c) (WithLp.toLp 2 x)) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        dotProduct, star_trivial]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hdot, hquad]
    exact add_nonneg (mul_nonneg (hc 0) (sq_nonneg _))
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i.succ) (sq_nonneg _))

/-- Strict positive definiteness of `mdofSeriesTridiag k₁` whenever all interstory stiffnesses
`k₁ i` are strictly positive. -/
theorem mdofSeriesTridiag_posDef {N : ℕ} {k₁ : Fin N → ℝ} (hk : ∀ i, 0 < k₁ i) :
    (mdofSeriesTridiag k₁).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (mdofSeriesTridiag_isSymm k₁)) fun x hx ↦ ?_
  rcases N with _ | m
  · exact (hx (Subsingleton.elim x 0)).elim
  · have hquad := inner_mdofSeriesTridiag k₁ (WithLp.toLp 2 x)
    have hdot : star x ⬝ᵥ (mdofSeriesTridiag k₁ *ᵥ x) =
        inner ℝ (WithLp.toLp 2 x)
          (Matrix.toEuclideanLin (mdofSeriesTridiag k₁) (WithLp.toLp 2 x)) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        dotProduct, star_trivial]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hdot, hquad]
    have h0_nonneg : 0 ≤ k₁ 0 * (x 0) ^ 2 := mul_nonneg (hk 0).le (sq_nonneg _)
    have hsum_nonneg : 0 ≤ ∑ i : Fin m, k₁ i.succ * (x i.succ - x i.castSucc) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hk i.succ).le (sq_nonneg _)
    by_contra! hle
    have h0_eq : k₁ 0 * (x 0) ^ 2 = 0 := by linarith
    have hsum_eq : ∑ i : Fin m, k₁ i.succ * (x i.succ - x i.castSucc) ^ 2 = 0 := by linarith
    have hx0 : x 0 = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp h0_eq).resolve_left (hk 0).ne')
    have hstep : ∀ i : Fin m, x i.succ = x i.castSucc := by
      have hall := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ ↦ mul_nonneg (hk i.succ).le (sq_nonneg _))).mp hsum_eq
      intro i
      have hi := hall i (Finset.mem_univ i)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hi).resolve_left (hk i.succ).ne'))
    have hall_zero : ∀ n (hn : n < m + 1), x ⟨n, hn⟩ = 0 := by
      intro n
      induction n with
      | zero => intro _; exact hx0
      | succ r ih =>
        intro hr
        let j : Fin m := ⟨r, Nat.lt_of_succ_lt_succ hr⟩
        have hsucc : (⟨r + 1, hr⟩ : Fin (m + 1)) = j.succ := rfl
        rw [hsucc, hstep j]
        exact ih (Nat.lt_of_succ_lt hr)
    exact hx (funext fun i ↦ hall_zero i.1 i.2)

/-- Cubic interstory restoring force `k_{3,i} (u_i - u_{i-1})^3 + k_{3,i+1} (u_i - u_{i+1})^3` of
an `N`-DOF series Duffing oscillator fixed at the base and free at the top story. -/
noncomputable def mdofDuffingNLForce {N : ℕ} (k₃ : Fin N → ℝ)
    (u : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
  fun _ ↦ WithLp.toLp 2 fun i ↦
    k₃ i * (u i - if h : 0 < (i : ℕ) then u ⟨(i : ℕ) - 1, by omega⟩ else 0) ^ 3 +
      if h : (i : ℕ) + 1 < N then
        k₃ ⟨(i : ℕ) + 1, h⟩ * (u i - u ⟨(i : ℕ) + 1, h⟩) ^ 3
      else 0

/-- Definitional unfolding of `mdofDuffingNLForce`. -/
lemma mdofDuffingNLForce_def {N : ℕ} (k₃ : Fin N → ℝ) (u v : EuclideanSpace ℝ (Fin N)) :
    mdofDuffingNLForce k₃ u v =
      WithLp.toLp 2 fun i ↦
        k₃ i * (u i - if h : 0 < (i : ℕ) then u ⟨(i : ℕ) - 1, by omega⟩ else 0) ^ 3 +
          if h : (i : ℕ) + 1 < N then
            k₃ ⟨(i : ℕ) + 1, h⟩ * (u i - u ⟨(i : ℕ) + 1, h⟩) ^ 3
          else 0 := rfl

/-- Story-wise evaluation of `mdofDuffingNLForce`. -/
@[simp, grind =]
lemma mdofDuffingNLForce_apply {N : ℕ} (k₃ : Fin N → ℝ) (u v : EuclideanSpace ℝ (Fin N))
    (i : Fin N) :
    mdofDuffingNLForce k₃ u v i =
      k₃ i * (u i - if h : 0 < (i : ℕ) then u ⟨(i : ℕ) - 1, by omega⟩ else 0) ^ 3 +
        if h : (i : ℕ) + 1 < N then
          k₃ ⟨(i : ℕ) + 1, h⟩ * (u i - u ⟨(i : ℕ) + 1, h⟩) ^ 3
        else 0 := rfl

/-- Unit mass matrix `m_i = 1` of the 20-DOF series Duffing oscillator benchmark. -/
def duffing20Mass : Matrix (Fin 20) (Fin 20) ℝ :=
  mdofSeriesMass (fun _ ↦ 1)

/-- Definitional unfolding of `duffing20Mass`. -/
lemma duffing20Mass_def : duffing20Mass = mdofSeriesMass (fun _ ↦ 1) := rfl

/-- Linear damping matrix (`c_i = 3 / 10`) of the 20-DOF series Duffing oscillator benchmark. -/
noncomputable def duffing20Damping : Matrix (Fin 20) (Fin 20) ℝ :=
  mdofSeriesTridiag (fun _ ↦ 3 / 10)

/-- Definitional unfolding of `duffing20Damping`. -/
lemma duffing20Damping_def : duffing20Damping = mdofSeriesTridiag (fun _ ↦ 3 / 10) := rfl

/-- Linear stiffness matrix (`k_{1,i} = 1`) of the 20-DOF series Duffing oscillator benchmark. -/
def duffing20Stiffness : Matrix (Fin 20) (Fin 20) ℝ :=
  mdofSeriesTridiag (fun _ ↦ 1)

/-- Definitional unfolding of `duffing20Stiffness`. -/
lemma duffing20Stiffness_def : duffing20Stiffness = mdofSeriesTridiag (fun _ ↦ 1) := rfl

/-- Cubic nonlinear restoring force (`k_{3,i} = 10`) of the 20-DOF series Duffing benchmark. -/
noncomputable def duffing20NLForce :
    EuclideanSpace ℝ (Fin 20) → EuclideanSpace ℝ (Fin 20) → EuclideanSpace ℝ (Fin 20) :=
  mdofDuffingNLForce (fun _ ↦ 10)

/-- Definitional unfolding of `duffing20NLForce`. -/
lemma duffing20NLForce_def : duffing20NLForce = mdofDuffingNLForce (fun _ ↦ 10) := rfl

/-- Top-story harmonic load `f^{ext, 19}(t) = cos(ω_p t)` (zero elsewhere) of the 20-DOF Duffing
benchmark. -/
noncomputable def duffing20ExtForce (ωp t : ℝ) : EuclideanSpace ℝ (Fin 20) :=
  WithLp.toLp 2 fun i ↦ if i = Fin.last 19 then Real.cos (ωp * t) else 0

/-- Definitional unfolding of `duffing20ExtForce`. -/
lemma duffing20ExtForce_def (ωp t : ℝ) :
    duffing20ExtForce ωp t =
      WithLp.toLp 2 fun i ↦ if i = Fin.last 19 then Real.cos (ωp * t) else 0 := rfl

/-- Positive definiteness of the IMEX-BDF`k` effective linear matrix for the 20-DOF series Duffing
benchmark for every `1 ≤ k` and `0 < Δt`. -/
theorem duffing20_imexEffectiveMatrix_posDef {k : ℕ} (hk : 1 ≤ k) {Δt : ℝ} (hΔt : 0 < Δt) :
    (imexEffectiveMatrix duffing20Mass duffing20Damping duffing20Stiffness k Δt).PosDef := by
  have hM : duffing20Mass.PosDef := by
    rw [duffing20Mass_def]
    exact mdofSeriesMass_posDef (fun _ ↦ zero_lt_one)
  have hC : duffing20Damping.PosSemidef := by
    rw [duffing20Damping_def]
    exact mdofSeriesTridiag_posSemidef (fun _ ↦ by positivity)
  have hK : duffing20Stiffness.PosDef := by
    rw [duffing20Stiffness_def]
    exact mdofSeriesTridiag_posDef (fun _ ↦ zero_lt_one)
  exact imexEffectiveMatrix_posDef hM hC hK.posSemidef hk hΔt

/-- Unique solvability of each implicit IMEX-BDF`k` substep on the 20-DOF series Duffing benchmark
under top-story harmonic excitation `duffing20ExtForce`. -/
theorem duffing20_imexImplicit_existsUnique (ωp tNext : ℝ) {k : ℕ} (hk : 1 ≤ k)
    {Δt : ℝ} (hΔt : 0 < Δt) (uHist vHist : Fin k → EuclideanSpace ℝ (Fin 20)) :
    ∃! p : EuclideanSpace ℝ (Fin 20) × EuclideanSpace ℝ (Fin 20) × EuclideanSpace ℝ (Fin 20),
      Matrix.toEuclideanLin duffing20Mass p.2.2 +
          Matrix.toEuclideanLin duffing20Damping p.2.1 +
          Matrix.toEuclideanLin duffing20Stiffness p.1 +
          duffing20NLForce (bdfExtrap k uHist) (bdfExtrap k vHist) =
          duffing20ExtForce ωp tNext ∧
        p.2.1 = bdfDiff k Δt p.1 uHist ∧ p.2.2 = bdfDiff k Δt p.2.1 vHist := by
  have hM : duffing20Mass.PosDef := by
    rw [duffing20Mass_def]
    exact mdofSeriesMass_posDef (fun _ ↦ zero_lt_one)
  have hC : duffing20Damping.PosSemidef := by
    rw [duffing20Damping_def]
    exact mdofSeriesTridiag_posSemidef (fun _ ↦ by positivity)
  have hK : duffing20Stiffness.PosDef := by
    rw [duffing20Stiffness_def]
    exact mdofSeriesTridiag_posDef (fun _ ↦ zero_lt_one)
  exact imexImplicit_existsUnique hM hC hK.posSemidef duffing20NLForce
    (duffing20ExtForce ωp tNext) hk hΔt uHist vHist

/-- Inertial seismic external load `-M (xgAcc • Γ)` induced by scalar ground acceleration `xgAcc`
along spatial influence vector `Γ`. -/
noncomputable def seismicGroundForce {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (Γ : EuclideanSpace ℝ (Fin d)) (xgAcc : ℝ) : EuclideanSpace ℝ (Fin d) :=
  -Matrix.toEuclideanLin M (xgAcc • Γ)

/-- Definitional unfolding of `seismicGroundForce`. -/
lemma seismicGroundForce_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (Γ : EuclideanSpace ℝ (Fin d)) (xgAcc : ℝ) :
    seismicGroundForce M Γ xgAcc = -Matrix.toEuclideanLin M (xgAcc • Γ) := rfl

/-- At zero ground acceleration, `seismicGroundForce` vanishes. -/
@[simp, grind =]
lemma seismicGroundForce_zero_acc {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (Γ : EuclideanSpace ℝ (Fin d)) :
    seismicGroundForce M Γ 0 = 0 := by
  simp [seismicGroundForce_def]

/-- Scalar factorization `seismicGroundForce M Γ xgAcc = -(xgAcc • M Γ)`. -/
lemma seismicGroundForce_eq_neg_smul {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (Γ : EuclideanSpace ℝ (Fin d)) (xgAcc : ℝ) :
    seismicGroundForce M Γ xgAcc = -(xgAcc • Matrix.toEuclideanLin M Γ) := by
  rw [seismicGroundForce_def, map_smul]

/-- Extended Bouc--Wen damper restoring force `F = α k u + (1 - α) k z` decomposing post-yield
linear stiffness `α k u` and hysteretic restoring component `(1 - α) k z`. -/
def boucWenRestoringForce (α k u z : ℝ) : ℝ :=
  α * k * u + (1 - α) * k * z

/-- Definitional unfolding of `boucWenRestoringForce`. -/
lemma boucWenRestoringForce_def (α k u z : ℝ) :
    boucWenRestoringForce α k u z = α * k * u + (1 - α) * k * z := rfl

/-- Purely elastic limit `α = 1` of `boucWenRestoringForce`. -/
@[simp, grind =]
lemma boucWenRestoringForce_one (k u z : ℝ) :
    boucWenRestoringForce 1 k u z = k * u := by
  rw [boucWenRestoringForce_def]
  ring

/-- Pre-yield compatibility `boucWenRestoringForce α k u u = k * u` when `z = u`. -/
lemma boucWenRestoringForce_eq_self (α k u : ℝ) :
    boucWenRestoringForce α k u u = k * u := by
  rw [boucWenRestoringForce_def]
  ring

/-- Extended Bouc--Wen hysteretic evolution rate
`z' = u' * (A - β |z|^p - γ |z|^q * sign(z * u'))` for damper velocity `u'` and hysteretic
displacement `z`. -/
noncomputable def boucWenHystereticRate (A β γ p q du z : ℝ) : ℝ :=
  du * (A - β * |z| ^ p - γ * |z| ^ q * Real.sign (z * du))

/-- Definitional unfolding of `boucWenHystereticRate`. -/
lemma boucWenHystereticRate_def (A β γ p q du z : ℝ) :
    boucWenHystereticRate A β γ p q du z =
      du * (A - β * |z| ^ p - γ * |z| ^ q * Real.sign (z * du)) := rfl

/-- Zero damper velocity implies zero hysteretic evolution rate in `boucWenHystereticRate`. -/
@[simp, grind =]
lemma boucWenHystereticRate_zero_vel (A β γ p q z : ℝ) :
    boucWenHystereticRate A β γ p q 0 z = 0 := by
  simp [boucWenHystereticRate_def]

/-- At zero hysteretic displacement (`z = 0`) with positive exponents `0 < p` and `0 < q`,
`boucWenHystereticRate` equals the linear tangent rate `A * du`. -/
lemma boucWenHystereticRate_zero_disp (A β γ : ℝ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (du : ℝ) :
    boucWenHystereticRate A β γ p q du 0 = A * du := by
  rw [boucWenHystereticRate_def, abs_zero, Real.zero_rpow hp.ne', Real.zero_rpow hq.ne']
  ring

end Papers.arxiv_2406_02839
