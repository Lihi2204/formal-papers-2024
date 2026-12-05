module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Hugo Gonzalez Martinez, Juan Ricardo
   Muñoz, "Feedback boundary stabilization for the Hirota-Satsuma system with time-delay",
   arXiv:2408.15705, https://arxiv.org/abs/2408.15705. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.IntervalThirdOrder
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2408_15705.GainMatrices
public import Papers.arxiv_2408_15705.LinearOperator
public import Papers.arxiv_2408_15705.StateSpace
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.Generator.Basic
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative

import PaperLib.Analysis.Semigroups.AdjointGeneration
import PaperLib.Analysis.Sobolev.IntervalDirichletCalculus
import PaperLib.Analysis.Sobolev.IntervalDistributionalRegularity
import PaperLib.Analysis.Sobolev.IntervalSobolevLifts
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generator.Invariance
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Hilbert-Space Adjoint, Contraction Semigroup, and Linear Trace Estimates

This module establishes the exact Hilbert-space adjoint, $C_0$-contraction semigroup generation,
energy dissipation law, and continuous linear boundary trace operators for the linearized delayed
Hirota–Satsuma system (`arXiv:2408.15705v1`, Section 2.1, Propositions 2.1, `pr:Diss`, `pr:Kato`,
and `\eqref{eq:trace1}`):

1. **Exact Hilbert-space adjoint (`adjoint_hsGenerator_eq_hsAdjointGenerator`)**: proves
   `(hsGenerator L α β h)† = hsAdjointGenerator L α β h`.
2. **Contraction semigroup generation (Proposition 2.1)**: constructs `hsSemigroup L α β h hcond`
   and proves `hsSemigroup_generator`, `hsSemigroup_domain`, and
   `hsSemigroup_realOperator_mem_domain`.
3. **Energy dissipation and monotonicity (Proposition `pr:Diss`)**: proves
   `hasDerivWithinAt_totalEnergy_hsSemigroup`, `hasDerivAt_totalEnergy_hsSemigroup`,
   `totalEnergy_orbit_add_dissipation_eq`, `totalEnergy_orbit_add_integral_traces_le`,
   `totalEnergy_hsSemigroup_antitone`, and `totalEnergy_hsSemigroup_le`.
4. **Continuous boundary traces and energy/trace estimates (`\eqref{eq:Kato1}`,
   `\eqref{eq:Katotr0}`, `\eqref{eq:trace1}`)**: extends the classical boundary traces to
   `linearTraceUxRCLM`, `linearTraceZ1RCLM`, and `linearTraceVx0RCLM`, proving
   `norm_sq_hsSemigroup_le`, `norm_sq_linearTraces_le`, and `norm_sq_linearTraceVx0_le`.

## Main declarations

* `Papers.«arxiv-2408.15705».adjoint_hsGenerator_eq_hsAdjointGenerator`: exact equality
  `(hsGenerator L α β h)† = hsAdjointGenerator L α β h`.
* `Papers.«arxiv-2408.15705».hsSemigroup`, `Papers.«arxiv-2408.15705».hsSemigroup_generator`,
  `Papers.«arxiv-2408.15705».hsSemigroup_domain`,
  `Papers.«arxiv-2408.15705».hsSemigroup_realOperator_mem_domain`: generated contraction semigroup.
* `Papers.«arxiv-2408.15705».hasDerivWithinAt_totalEnergy_hsSemigroup`,
  `Papers.«arxiv-2408.15705».hasDerivAt_totalEnergy_hsSemigroup`,
  `Papers.«arxiv-2408.15705».totalEnergy_orbit_add_dissipation_eq`,
  `Papers.«arxiv-2408.15705».totalEnergy_orbit_add_integral_traces_le`,
  `Papers.«arxiv-2408.15705».totalEnergy_hsSemigroup_antitone`,
  `Papers.«arxiv-2408.15705».totalEnergy_hsSemigroup_le`: energy dissipation and monotonicity.
* `Papers.«arxiv-2408.15705».linearTraceUxRCLM`, `Papers.«arxiv-2408.15705».linearTraceZ1RCLM`,
  `Papers.«arxiv-2408.15705».linearTraceVx0RCLM`,
  `Papers.«arxiv-2408.15705».norm_sq_hsSemigroup_le`,
  `Papers.«arxiv-2408.15705».norm_sq_linearTraces_le`,
  `Papers.«arxiv-2408.15705».norm_sq_linearTraceVx0_le`: continuous linear trace operators and
  $L^2(0, T)$ energy-trace bounds.

## Source correspondence

* `main.tex` (`arXiv:2408.15705v1`):
  * Section 2.1 (`\label{eq:Aadj}`, Proposition 2.1):
    `adjoint_hsGenerator_eq_hsAdjointGenerator`, `hsSemigroup`, `hsSemigroup_generator`,
    `hsSemigroup_realOperator_mem_domain`.
  * Proposition `pr:Diss` (`\label{eq:Diss}`):
    `hasDerivWithinAt_totalEnergy_hsSemigroup`, `totalEnergy_orbit_add_dissipation_eq`,
    `totalEnergy_orbit_add_integral_traces_le`, `totalEnergy_hsSemigroup_antitone`.
  * Proposition `pr:Kato` (`\label{eq:Kato1}`, `\label{eq:Katotr0}`) and `\label{eq:trace1}`:
    `linearTraceUxRCLM`, `linearTraceZ1RCLM`, `linearTraceVx0RCLM`, `norm_sq_hsSemigroup_le`,
    `norm_sq_linearTraces_le`, `norm_sq_linearTraceVx0_le`.

## Formalization notes

* Estimates `\eqref{eq:Kato1}` and `\eqref{eq:Katotr0}` carry the exact weighted Hilbert delay
  factor $\beta h$ and dissipation constant $1 / (2 \mathcal{K}(\alpha, \beta))$ from
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter IntervalSobolev MeasureTheory Set TauCeti TauCeti.Semigroups TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace LinearPMap Real Topology

namespace Papers.arxiv_2408_15705

section AdjointEquality

variable (L α β h : ℝ) [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]

private lemma l2_inner_eq_setIntegral {a b : ℝ}
    (f g : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    ⟪f, g⟫_ℝ = ∫ x in Ioo a b, f x * g x := by
  rw [L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [RCLike.inner_apply, mul_comm])

private lemma test_u_pair_hsAdjoint {W Y : HirotaSatsumaState L β h}
    (hpair : ∀ U : (hsGenerator L α β h).domain,
      ⟪Y, (U : HirotaSatsumaState L β h)⟫_ℝ = ⟪W, hsGenerator L α β h U⟫_ℝ) :
    ∃ ηHat : IntervalH3 0 L,
      Wkp.value 3 ηHat = W.u ∧ -(1 / 2 : ℝ) • thirdDerivLpL 0 L ηHat = Y.u := by
  let hL : 0 < L := Fact.out
  have hv0 : Wkp.firstOrder 2 (0 : IntervalH3 0 L) ∈
      w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 := by
    rw [← Wkp.firstOrderL_apply 2, map_zero]; exact (w1p0Submodule _ _ _).zero_mem
  have hpair_u : ∀ φ : 𝓓((⟨Ioo 0 L, isOpen_Ioo⟩ : Opens ℝ), ℝ),
      ∫ x in Ioo 0 L, W.u x * iteratedDeriv 3 (φ : ℝ → ℝ) x =
        -∫ x in Ioo 0 L, ((-2 : ℝ) • Y.u) x * (φ : ℝ → ℝ) x := by
    intro φ
    obtain ⟨uφ, huφ_w1p0, huφ0, -, -, huφ3, huda, hudb, -, -⟩ :=
      exists_intervalH3_of_testFunction hL φ
    let Uφ : HirotaSatsumaState L β h := ⟨Wkp.value 3 uφ, 0, 0⟩
    have hUφ : Uφ ∈ hsGeneratorDomain L α β h :=
      (mem_hsGeneratorDomain_iff L α β h).2 ⟨uφ, 0, 0, rfl,
        by rw [← Wkp.valueL_apply, map_zero],
        by rw [← W1p.valueL_apply, map_zero], huφ_w1p0, hv0, huda,
        by rw [map_zero, ContinuousMap.zero_apply, hudb],
        by simp only [map_zero, ContinuousMap.zero_apply, hudb]; ring⟩
    have heq := hpair ⟨Uφ, hUφ⟩
    have hLHS : ⟪Y, Uφ⟫_ℝ = ∫ x in Ioo 0 L, Y.u x * (φ : ℝ → ℝ) x := by
      rw [HirotaSatsumaState.inner_def]
      simp only [Uφ, inner_zero_right, add_zero, mul_zero, l2_inner_eq_setIntegral]
      refine integral_congr_ae ?_
      filter_upwards [value_ae_eq_valRepH3L hL uφ, ae_restrict_mem measurableSet_Ioo]
        with x hx hxI
      rw [hx, projIcc_of_mem hL.le (Ioo_subset_Icc_self hxI), huφ0 ⟨x, Ioo_subset_Icc_self hxI⟩]
    have hRHS : ⟪W, hsGenerator L α β h ⟨Uφ, hUφ⟩⟫_ℝ =
        (1 / 2 : ℝ) * ∫ x in Ioo 0 L, W.u x * iteratedDeriv 3 (φ : ℝ → ℝ) x := by
      rw [HirotaSatsumaState.inner_def, hsGenerator_u, hsGenerator_v, hsGenerator_z,
        hsLiftU_eq_of_value_eq hUφ rfl,
        hsLiftV_eq_of_value_eq hUφ (by rw [← Wkp.valueL_apply, map_zero]),
        hsLiftZ_eq_of_value_eq hUφ (by rw [← W1p.valueL_apply, map_zero])]
      rw [← W1p.gradientL_apply, map_zero, map_zero, neg_zero, smul_zero,
        inner_zero_right, inner_zero_right, add_zero, mul_zero, add_zero, inner_smul_right,
        l2_inner_eq_setIntegral]
      congr 1; exact integral_congr_ae (huφ3.mono fun x hx ↦ by dsimp only; rw [hx])
    have hmul : ∫ x in Ioo 0 L, ((-2 : ℝ) • Y.u) x * (φ : ℝ → ℝ) x =
        (-2 : ℝ) * ∫ x in Ioo 0 L, Y.u x * (φ : ℝ → ℝ) x := by
      rw [← MeasureTheory.integral_const_mul]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul (-2 : ℝ) Y.u] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [hLHS, hRHS] at heq; rw [hmul]; linarith [heq]
  obtain ⟨ηHat, hval, hder⟩ :=
    exists_intervalH3_of_testFunction_pairing hL W.u ((-2 : ℝ) • Y.u) hpair_u
  exact ⟨ηHat, hval, by rw [hder, smul_smul]; norm_num⟩

private lemma test_v_pair_hsAdjoint {W Y : HirotaSatsumaState L β h}
    (hpair : ∀ U : (hsGenerator L α β h).domain,
      ⟪Y, (U : HirotaSatsumaState L β h)⟫_ℝ = ⟪W, hsGenerator L α β h U⟫_ℝ) :
    ∃ ωHat : IntervalH3 0 L, Wkp.value 3 ωHat = W.v ∧ thirdDerivLpL 0 L ωHat = Y.v := by
  let hL : 0 < L := Fact.out
  have hu0 : Wkp.firstOrder 2 (0 : IntervalH3 0 L) ∈
      w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 := by
    rw [← Wkp.firstOrderL_apply 2, map_zero]; exact (w1p0Submodule _ _ _).zero_mem
  have hpair_v : ∀ ψ : 𝓓((⟨Ioo 0 L, isOpen_Ioo⟩ : Opens ℝ), ℝ),
      ∫ x in Ioo 0 L, W.v x * iteratedDeriv 3 (ψ : ℝ → ℝ) x =
        -∫ x in Ioo 0 L, Y.v x * (ψ : ℝ → ℝ) x := by
    intro ψ
    obtain ⟨vψ, hvψ_w1p0, hvψ0, -, -, hvψ3, -, hvdb, -, -⟩ :=
      exists_intervalH3_of_testFunction hL ψ
    let Uψ : HirotaSatsumaState L β h := ⟨0, Wkp.value 3 vψ, 0⟩
    have hUψ : Uψ ∈ hsGeneratorDomain L α β h :=
      (mem_hsGeneratorDomain_iff L α β h).2 ⟨0, vψ, 0,
        by rw [← Wkp.valueL_apply, map_zero], rfl,
        by rw [← W1p.valueL_apply, map_zero], hu0, hvψ_w1p0,
        by rw [map_zero]; rfl, by rw [map_zero, map_zero]; rfl,
        by simp only [map_zero, ContinuousMap.zero_apply, hvdb]; ring⟩
    have heq := hpair ⟨Uψ, hUψ⟩
    have hLHS : ⟪Y, Uψ⟫_ℝ = ∫ x in Ioo 0 L, Y.v x * (ψ : ℝ → ℝ) x := by
      rw [HirotaSatsumaState.inner_def]
      simp only [Uψ, inner_zero_right, zero_add, add_zero, mul_zero, l2_inner_eq_setIntegral]
      refine integral_congr_ae ?_
      filter_upwards [value_ae_eq_valRepH3L hL vψ, ae_restrict_mem measurableSet_Ioo]
        with x hx hxI
      rw [hx, projIcc_of_mem hL.le (Ioo_subset_Icc_self hxI), hvψ0 ⟨x, Ioo_subset_Icc_self hxI⟩]
    have hRHS : ⟪W, hsGenerator L α β h ⟨Uψ, hUψ⟩⟫_ℝ =
        -∫ x in Ioo 0 L, W.v x * iteratedDeriv 3 (ψ : ℝ → ℝ) x := by
      rw [HirotaSatsumaState.inner_def, hsGenerator_u, hsGenerator_v, hsGenerator_z,
        hsLiftU_eq_of_value_eq hUψ (by rw [← Wkp.valueL_apply, map_zero]),
        hsLiftV_eq_of_value_eq hUψ rfl,
        hsLiftZ_eq_of_value_eq hUψ (by rw [← W1p.valueL_apply, map_zero])]
      rw [← W1p.gradientL_apply, map_zero, map_zero, smul_zero, smul_zero,
        inner_zero_right, inner_zero_right, zero_add, mul_zero, add_zero, inner_neg_right,
        l2_inner_eq_setIntegral]
      exact congrArg Neg.neg (integral_congr_ae (hvψ3.mono fun x hx ↦ by dsimp only; rw [hx]))
    rw [hLHS, hRHS] at heq; linarith [heq]
  exact exists_intervalH3_of_testFunction_pairing hL W.v Y.v hpair_v

private lemma test_z_pair_hsAdjoint {W Y : HirotaSatsumaState L β h}
    (hpair : ∀ U : (hsGenerator L α β h).domain,
      ⟪Y, (U : HirotaSatsumaState L β h)⟫_ℝ = ⟪W, hsGenerator L α β h U⟫_ℝ) :
    ∃ θHat : W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
      W1p.value θHat = W.z ∧ (1 / h) • W1p.gradient θHat = Y.z := by
  have hβ0 : β ≠ 0 := (Fact.out : 0 < β).ne'
  have hh0 : h ≠ 0 := (Fact.out : 0 < h).ne'
  have h0_w1p0 : Wkp.firstOrder 2 (0 : IntervalH3 0 L) ∈
      w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 := by
    rw [← Wkp.firstOrderL_apply 2, map_zero]; exact (w1p0Submodule _ _ _).zero_mem
  have hpair_z : ∀ χ : 𝓓((⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ), ℝ),
      ∫ ρ in Ioo (0 : ℝ) 1, W.z ρ * deriv (χ : ℝ → ℝ) ρ =
        -∫ ρ in Ioo (0 : ℝ) 1, (h • Y.z) ρ * (χ : ℝ → ℝ) ρ := by
    intro χ
    let zχ := W1p.ofTestFunctionₗ volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 χ
    have hzχ0 := W1p.ofTestFunctionₗ_mem_w1p0Submodule (mu := volume)
      (Omega := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2) χ
    let Uχ : HirotaSatsumaState L β h := ⟨0, 0, W1p.value zχ⟩
    have hUχ : Uχ ∈ hsGeneratorDomain L α β h :=
      (mem_hsGeneratorDomain_iff L α β h).2 ⟨0, 0, zχ,
        by rw [← Wkp.valueL_apply, map_zero],
        by rw [← Wkp.valueL_apply, map_zero], rfl, h0_w1p0, h0_w1p0,
        by rw [map_zero]; rfl,
        by rw [intervalRepresentativeL_left_of_mem_w1p0Submodule zero_lt_one hzχ0, map_zero]; rfl,
        by rw [intervalRepresentativeL_right_of_mem_w1p0Submodule zero_lt_one hzχ0,
          map_zero]; simp only [ContinuousMap.zero_apply, mul_zero, add_zero]⟩
    have heq := hpair ⟨Uχ, hUχ⟩
    have hLHS : ⟪Y, Uχ⟫_ℝ = β * h * ∫ ρ in Ioo (0 : ℝ) 1, Y.z ρ * (χ : ℝ → ℝ) ρ := by
      rw [HirotaSatsumaState.inner_def]
      simp only [Uχ, inner_zero_right, zero_add, l2_inner_eq_setIntegral]
      congr 1; refine integral_congr_ae ?_
      filter_upwards [testFunctionLp_apply_ae (mu := volume) 2 χ] with ρ hρ
      rw [W1p.value_ofTestFunctionₗ, hρ]
    have hRHS : ⟪W, hsGenerator L α β h ⟨Uχ, hUχ⟩⟫_ℝ =
        -β * ∫ ρ in Ioo (0 : ℝ) 1, W.z ρ * deriv (χ : ℝ → ℝ) ρ := by
      rw [HirotaSatsumaState.inner_def, hsGenerator_u, hsGenerator_v, hsGenerator_z,
        hsLiftU_eq_of_value_eq hUχ (by rw [← Wkp.valueL_apply, map_zero]),
        hsLiftV_eq_of_value_eq hUχ (by rw [← Wkp.valueL_apply, map_zero]),
        hsLiftZ_eq_of_value_eq hUχ rfl]
      rw [map_zero, smul_zero, neg_zero, inner_zero_right, inner_zero_right, zero_add,
        zero_add, inner_smul_right, l2_inner_eq_setIntegral, ← mul_assoc,
        show β * h * -(1 / h) = -β by field_simp [hh0]]
      congr 1; refine integral_congr_ae ?_
      filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 χ] with ρ hρ
      rw [W1p.gradient_ofTestFunctionₗ, hρ, gradient_eq_deriv']
    rw [hLHS, hRHS] at heq
    have hcancel : h * ∫ ρ in Ioo (0 : ℝ) 1, Y.z ρ * (χ : ℝ → ℝ) ρ =
        -∫ ρ in Ioo (0 : ℝ) 1, W.z ρ * deriv (χ : ℝ → ℝ) ρ :=
      mul_left_cancel₀ hβ0 (by linarith [heq])
    have hsmul : ∫ ρ in Ioo (0 : ℝ) 1, (h • Y.z) ρ * (χ : ℝ → ℝ) ρ =
        h * ∫ ρ in Ioo (0 : ℝ) 1, Y.z ρ * (χ : ℝ → ℝ) ρ := by
      rw [← MeasureTheory.integral_const_mul]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul h Y.z] with ρ hρ
      rw [hρ, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [hsmul, hcancel, neg_neg]
  obtain ⟨θHat, hval, hgrad⟩ := exists_w1p_of_testFunction_pairing zero_lt_one W.z (h • Y.z) hpair_z
  exact ⟨θHat, hval, by rw [hgrad, smul_smul, one_div_mul_cancel hh0, one_smul]⟩

private lemma boundary_pairing_of_lifts {W Y : HirotaSatsumaState L β h}
    (hpair : ∀ U : (hsGenerator L α β h).domain,
      ⟪Y, (U : HirotaSatsumaState L β h)⟫_ℝ = ⟪W, hsGenerator L α β h U⟫_ℝ)
    {ηHat ωHat : IntervalH3 0 L} {θHat : W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2}
    (hη_val : Wkp.value 3 ηHat = W.u) (hω_val : Wkp.value 3 ωHat = W.v)
    (hθ_val : W1p.value θHat = W.z)
    (hη_der : -(1 / 2 : ℝ) • thirdDerivLpL 0 L ηHat = Y.u)
    (hω_der : thirdDerivLpL 0 L ωHat = Y.v)
    (hθ_der : (1 / h) • W1p.gradient θHat = Y.z)
    (db_u z1 da_v sa_u sb_u sa_v sb_v : ℝ) :
    let hL : 0 < L := Fact.out
    (1 / 2 * derivRepH3L hL ηHat ⟨L, right_mem_Icc.2 hL.le⟩ -
        α * derivRepH3L hL ωHat ⟨L, right_mem_Icc.2 hL.le⟩ -
        β * W1p.intervalRepresentativeL zero_lt_one θHat ⟨0, left_mem_Icc.2 zero_le_one⟩) *
        db_u +
      β * (W1p.intervalRepresentativeL zero_lt_one θHat ⟨1, right_mem_Icc.2 zero_le_one⟩ -
        derivRepH3L hL ωHat ⟨L, right_mem_Icc.2 hL.le⟩) * z1 +
      derivRepH3L hL ωHat ⟨0, left_mem_Icc.2 hL.le⟩ * da_v -
      (1 / 2) * valRepH3L hL ηHat ⟨L, right_mem_Icc.2 hL.le⟩ * sb_u +
      (1 / 2) * valRepH3L hL ηHat ⟨0, left_mem_Icc.2 hL.le⟩ * sa_u +
      valRepH3L hL ωHat ⟨L, right_mem_Icc.2 hL.le⟩ * sb_v -
      valRepH3L hL ωHat ⟨0, left_mem_Icc.2 hL.le⟩ * sa_v = 0 := by
  let hL : 0 < L := Fact.out
  have hh0 : h ≠ 0 := (Fact.out : 0 < h).ne'
  obtain ⟨u, hu0, huda, hudb, husa, husb⟩ :=
    exists_intervalH3_w1p0_boundary_jet hL 0 db_u sa_u sb_u
  obtain ⟨v, hv0, hvda, hvdb, hvsa, hvsb⟩ :=
    exists_intervalH3_w1p0_boundary_jet hL da_v (α * db_u + β * z1) sa_v sb_v
  let z : W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 := W1p.intervalLiftL 0 1 (db_u, z1)
  have hz0 : W1p.intervalRepresentativeL zero_lt_one z ⟨0, left_mem_Icc.2 zero_le_one⟩ = db_u := by
    simp [z]
  have hz1 : W1p.intervalRepresentativeL zero_lt_one z ⟨1, right_mem_Icc.2 zero_le_one⟩ = z1 := by
    simp [z]
  let U : HirotaSatsumaState L β h := ⟨Wkp.value 3 u, Wkp.value 3 v, W1p.value z⟩
  have hU : U ∈ hsGeneratorDomain L α β h :=
    (mem_hsGeneratorDomain_iff L α β h).2 ⟨u, v, z, rfl, rfl, rfl, hu0, hv0, huda,
      by rw [hz0, hudb], by rw [hvdb, hudb, hz1]⟩
  have heq := hpair ⟨U, hU⟩
  have hLHS : ⟪Y, U⟫_ℝ =
      -(1 / 2 : ℝ) * (∫ x in Ioo 0 L, thirdDerivLpL 0 L ηHat x * Wkp.value 3 u x) +
        (∫ x in Ioo 0 L, thirdDerivLpL 0 L ωHat x * Wkp.value 3 v x) +
        β * (∫ ρ in Ioo (0 : ℝ) 1, W1p.gradient θHat ρ * W1p.value z ρ) := by
    rw [HirotaSatsumaState.inner_def, ← hη_der, ← hω_der, ← hθ_der]
    simp only [U, inner_smul_left, RCLike.conj_to_real, l2_inner_eq_setIntegral]
    rw [← mul_assoc, show β * h * (1 / h) = β by field_simp [hh0]]
  have hRHS : ⟪W, hsGenerator L α β h ⟨U, hU⟩⟫_ℝ =
      (1 / 2 : ℝ) * (∫ x in Ioo 0 L, Wkp.value 3 ηHat x * thirdDerivLpL 0 L u x) -
        (∫ x in Ioo 0 L, Wkp.value 3 ωHat x * thirdDerivLpL 0 L v x) -
        β * (∫ ρ in Ioo (0 : ℝ) 1, W1p.value θHat ρ * W1p.gradient z ρ) := by
    rw [HirotaSatsumaState.inner_def, hsGenerator_u, hsGenerator_v, hsGenerator_z,
      hsLiftU_eq_of_value_eq hU rfl, hsLiftV_eq_of_value_eq hU rfl,
      hsLiftZ_eq_of_value_eq hU rfl, ← hη_val, ← hω_val, ← hθ_val]
    simp only [inner_smul_right, inner_neg_right, l2_inner_eq_setIntegral]
    rw [← mul_assoc, show β * h * -(1 / h) = -β by field_simp [hh0]]; ring
  have hibp_u := setIntegral_thirdDerivLpL_mul_value hL ηHat u
  rw [valRepH3L_left_of_mem_w1p0 hL hu0, valRepH3L_right_of_mem_w1p0 hL hu0, huda, hudb,
    husa, husb] at hibp_u
  have hibp_v := setIntegral_thirdDerivLpL_mul_value hL ωHat v
  rw [valRepH3L_left_of_mem_w1p0 hL hv0, valRepH3L_right_of_mem_w1p0 hL hv0, hvda, hvdb,
    hvsa, hvsb] at hibp_v
  have hibp_z := setIntegral_value_mul_gradient_add_gradient_mul_value zero_lt_one z θHat
  have hz_rel : ∫ ρ in Ioo (0 : ℝ) 1, W1p.gradient θHat ρ * W1p.value z ρ =
      z1 * W1p.intervalRepresentativeL zero_lt_one θHat ⟨1, right_mem_Icc.2 zero_le_one⟩ -
        db_u * W1p.intervalRepresentativeL zero_lt_one θHat ⟨0, left_mem_Icc.2 zero_le_one⟩ -
        ∫ ρ in Ioo (0 : ℝ) 1, W1p.value θHat ρ * W1p.gradient z ρ := by
    have hc1 := integral_congr_ae (ae_of_all (volume.restrict (Ioo (0 : ℝ) 1))
      fun ρ ↦ mul_comm (W1p.value z ρ) (W1p.gradient θHat ρ))
    have hc2 := integral_congr_ae (ae_of_all (volume.restrict (Ioo (0 : ℝ) 1))
      fun ρ ↦ mul_comm (W1p.gradient z ρ) (W1p.value θHat ρ))
    rw [hz0, hz1] at hibp_z; linarith [hibp_z, hc1, hc2]
  rw [hLHS, hRHS, hibp_u, hibp_v, hz_rel] at heq; linarith [heq]

/-- The exact Hilbert-space adjoint of `hsGenerator L α β h` is `hsAdjointGenerator L α β h`. -/
theorem adjoint_hsGenerator_eq_hsAdjointGenerator :
    (hsGenerator L α β h)† = hsAdjointGenerator L α β h := by
  let hL : 0 < L := Fact.out
  have hβ0 : β ≠ 0 := (Fact.out : 0 < β).ne'
  have hdense := dense_hsGeneratorDomain L α β h
  have hle : hsAdjointGenerator L α β h ≤ (hsGenerator L α β h)† :=
    (isFormalAdjoint_hsAdjointGenerator L α β h).symm.le_adjoint hdense
  have hdom : (hsGenerator L α β h)†.domain ≤ hsAdjointDomain L α β h := by
    intro W hW
    let Y : HirotaSatsumaState L β h := (hsGenerator L α β h)† ⟨W, hW⟩
    have hpair : ∀ U : (hsGenerator L α β h).domain,
        ⟪Y, (U : HirotaSatsumaState L β h)⟫_ℝ = ⟪W, hsGenerator L α β h U⟫_ℝ :=
      fun U ↦ LinearPMap.adjoint_isFormalAdjoint hdense ⟨W, hW⟩ U
    obtain ⟨ηHat, hη_val, hη_der⟩ := test_u_pair_hsAdjoint L α β h hpair
    obtain ⟨ωHat, hω_val, hω_der⟩ := test_v_pair_hsAdjoint L α β h hpair
    obtain ⟨θHat, hθ_val, hθ_der⟩ := test_z_pair_hsAdjoint L α β h hpair
    have hb := boundary_pairing_of_lifts L α β h hpair hη_val hω_val hθ_val hη_der hω_der hθ_der
    have hη_left : valRepH3L hL ηHat ⟨0, left_mem_Icc.2 hL.le⟩ = 0 := by
      have := hb 0 0 0 1 0 0 0; linarith
    have hη_right : valRepH3L hL ηHat ⟨L, right_mem_Icc.2 hL.le⟩ = 0 := by
      have := hb 0 0 0 0 1 0 0; linarith
    have hω_left : valRepH3L hL ωHat ⟨0, left_mem_Icc.2 hL.le⟩ = 0 := by
      have := hb 0 0 0 0 0 1 0; linarith
    have hω_right : valRepH3L hL ωHat ⟨L, right_mem_Icc.2 hL.le⟩ = 0 := by
      have := hb 0 0 0 0 0 0 1; linarith
    have hω'_left : derivRepH3L hL ωHat ⟨0, left_mem_Icc.2 hL.le⟩ = 0 := by
      have := hb 0 0 1 0 0 0 0; linarith
    have hθ_right : W1p.intervalRepresentativeL zero_lt_one θHat ⟨1, right_mem_Icc.2 zero_le_one⟩ =
        derivRepH3L hL ωHat ⟨L, right_mem_Icc.2 hL.le⟩ := by
      have h := hb 0 1 0 0 0 0 0
      simp only [mul_zero, mul_one, sub_zero, add_zero, zero_add] at h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hβ0)
    have hη'_right : derivRepH3L hL ηHat ⟨L, right_mem_Icc.2 hL.le⟩ =
        2 * α * derivRepH3L hL ωHat ⟨L, right_mem_Icc.2 hL.le⟩ +
          2 * β * W1p.intervalRepresentativeL zero_lt_one θHat ⟨0, left_mem_Icc.2 zero_le_one⟩ := by
      have := hb 1 0 0 0 0 0 0; linarith
    have hη_w1p0 : Wkp.firstOrder 2 ηHat ∈ w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 := by
      rw [W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by simp) hL, W1p.intervalTraceL_apply,
        Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
      rw [← valRepH3L_def hL ηHat]; exact ⟨hη_left, hη_right⟩
    have hω_w1p0 : Wkp.firstOrder 2 ωHat ∈ w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 := by
      rw [W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by simp) hL, W1p.intervalTraceL_apply,
        Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
      rw [← valRepH3L_def hL ωHat]; exact ⟨hω_left, hω_right⟩
    exact (mem_hsAdjointDomain_iff L α β h).2 ⟨ηHat, ωHat, θHat, hη_val, hω_val, hθ_val,
      hη_w1p0, hω_w1p0, hω'_left, hθ_right, hη'_right⟩
  exact (LinearPMap.eq_of_le_of_domain_eq hle (le_antisymm hle.1 hdom)).symm

end AdjointEquality

section SemigroupGeneration

variable (L α β h : ℝ) [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]

private lemma exists_hsSemigroup (hcond : IsAdmissibleGain α β) :
    ∃ S : ContractionSemigroup (HirotaSatsumaState L β h),
      S.toStronglyContinuousSemigroup.generator = hsGenerator L α β h :=
  HilbertSemigroups.exists_contractionSemigroup_of_isClosed_isDissipative_adjoint
    (isClosed_hsGenerator L α β h) (dense_hsGeneratorDomain L α β h)
    (isDissipative_hsGenerator L α β h hcond)
    (by
      rw [adjoint_hsGenerator_eq_hsAdjointGenerator]
      exact isDissipative_hsAdjointGenerator L α β h hcond)

/-- **Proposition 2.1**: strongly continuous contraction semigroup `(S(t))_{t ≥ 0}` on $H$
generated by `hsGenerator L α β h` under `IsAdmissibleGain α β`. -/
def hsSemigroup (hcond : IsAdmissibleGain α β) :
    ContractionSemigroup (HirotaSatsumaState L β h) :=
  (exists_hsSemigroup L α β h hcond).choose

/-- Identification of the infinitesimal generator of `hsSemigroup L α β h hcond` with
`hsGenerator L α β h`. -/
@[simp] theorem hsSemigroup_generator (hcond : IsAdmissibleGain α β) :
    (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.generator = hsGenerator L α β h :=
  (exists_hsSemigroup L α β h hcond).choose_spec

/-- Identification of the generator domain of `hsSemigroup L α β h hcond` with
`hsGeneratorDomain L α β h`. -/
@[simp] theorem hsSemigroup_domain (hcond : IsAdmissibleGain α β) :
    (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.domain =
      hsGeneratorDomain L α β h := by
  rw [← (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.generator_domain,
    hsSemigroup_generator, hsGenerator_domain]

/-- Domain invariance for `hsSemigroup L α β h hcond`: orbits starting in
`hsGeneratorDomain L α β h` remain in `hsGeneratorDomain L α β h` for all times `t : ℝ`. -/
theorem hsSemigroup_realOperator_mem_domain (hcond : IsAdmissibleGain α β)
    {U₀ : HirotaSatsumaState L β h} (hU₀ : U₀ ∈ hsGeneratorDomain L α β h) (t : ℝ) :
    (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator t U₀ ∈
      hsGeneratorDomain L α β h := by
  rw [← hsSemigroup_domain L α β h hcond] at hU₀ ⊢
  exact (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator_mem_domain hU₀

end SemigroupGeneration

section EnergyDissipation

variable (L α β h : ℝ) [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]
  (hcond : IsAdmissibleGain α β)

/-- Right/two-sided derivative of the total energy along a classical semigroup orbit on `[0, ∞)`. -/
theorem hasDerivWithinAt_totalEnergy_hsSemigroup
    (U₀ : hsGeneratorDomain L α β h) {t : ℝ} (ht : 0 ≤ t) :
    let hL : 0 < L := Fact.out
    let hUt := hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t
    HasDerivWithinAt
      (fun s ↦ ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator s
        (U₀ : HirotaSatsumaState L β h)).totalEnergy)
      ((1 / 2) * quadForm2 (boundaryMatrix α β)
          (derivRepH3L hL (hsLiftU hUt) ⟨L, right_mem_Icc.2 hL.le⟩)
          (W1p.intervalRepresentativeL zero_lt_one (hsLiftZ hUt) ⟨1, right_mem_Icc.2 zero_le_one⟩) -
        (1 / 2) * (derivRepH3L hL (hsLiftV hUt) ⟨0, left_mem_Icc.2 hL.le⟩) ^ 2)
      (Set.Ici 0) t := by
  let S := (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup
  let hUt := hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t
  let U₀' : S.domain := ⟨(U₀ : HirotaSatsumaState L β h),
    (hsSemigroup_domain L α β h hcond).symm ▸ U₀.2⟩
  have horbit := S.realOperator_hasDerivWithinAt_Ici U₀' ht
  have hgen_eq : S.generator ⟨S.realOperator t (U₀' : HirotaSatsumaState L β h),
      by rw [S.generator_domain]; exact S.realOperator_mem_domain U₀'.property⟩ =
      hsGenerator L α β h ⟨S.realOperator t (U₀ : HirotaSatsumaState L β h), hUt⟩ :=
    LinearPMap.congr_fun (hsSemigroup_generator L α β h hcond)
      (by rw [S.generator_domain]; exact S.realOperator_mem_domain U₀'.property) hUt
  rw [hgen_eq] at horbit
  have hnorm := horbit.norm_sq.const_mul (1 / 2 : ℝ)
  have hfun : (fun s ↦ (1 / 2 : ℝ) * ‖S.realOperator s (U₀ : HirotaSatsumaState L β h)‖ ^ 2) =
      fun s ↦ (S.realOperator s (U₀ : HirotaSatsumaState L β h)).totalEnergy :=
    funext fun s ↦ (HirotaSatsumaState.totalEnergy_eq_half_norm_sq _).symm
  have hval : (1 / 2 : ℝ) * (2 * ⟪S.realOperator t (U₀ : HirotaSatsumaState L β h),
      hsGenerator L α β h ⟨S.realOperator t (U₀ : HirotaSatsumaState L β h), hUt⟩⟫_ℝ) =
      ⟪hsGenerator L α β h ⟨S.realOperator t (U₀ : HirotaSatsumaState L β h), hUt⟩,
        S.realOperator t (U₀ : HirotaSatsumaState L β h)⟫_ℝ := by
    rw [real_inner_comm]; ring
  rw [hfun, hval] at hnorm
  simpa only [inner_hsGenerator_self_eq L α β h
    (⟨S.realOperator t (U₀ : HirotaSatsumaState L β h), hUt⟩ : (hsGenerator L α β h).domain)]
    using hnorm

/-- Two-sided derivative of the total energy along a classical semigroup orbit for `0 < t`. -/
theorem hasDerivAt_totalEnergy_hsSemigroup
    (U₀ : hsGeneratorDomain L α β h) {t : ℝ} (ht : 0 < t) :
    let hL : 0 < L := Fact.out
    let hUt := hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t
    HasDerivAt
      (fun s ↦ ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator s
        (U₀ : HirotaSatsumaState L β h)).totalEnergy)
      ((1 / 2) * quadForm2 (boundaryMatrix α β)
          (derivRepH3L hL (hsLiftU hUt) ⟨L, right_mem_Icc.2 hL.le⟩)
          (W1p.intervalRepresentativeL zero_lt_one (hsLiftZ hUt) ⟨1, right_mem_Icc.2 zero_le_one⟩) -
        (1 / 2) * (derivRepH3L hL (hsLiftV hUt) ⟨0, left_mem_Icc.2 hL.le⟩) ^ 2)
      t :=
  (hasDerivWithinAt_totalEnergy_hsSemigroup L α β h hcond U₀ ht.le).hasDerivAt (Ici_mem_nhds ht)

private lemma hsGenerator_realOperator_eq (U₀ : hsGeneratorDomain L α β h) (t : ℝ) :
    hsGenerator L α β h
        ⟨(hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator t
          (U₀ : HirotaSatsumaState L β h),
          hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t⟩ =
      (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator t
        (hsGenerator L α β h ⟨(U₀ : HirotaSatsumaState L β h), U₀.2⟩) := by
  let S := (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup
  let U₀' : S.domain := ⟨(U₀ : HirotaSatsumaState L β h),
    (hsSemigroup_domain L α β h hcond).symm ▸ U₀.2⟩
  have hmap := S.realOperator_generator_map (s := t) U₀'
  have hL := LinearPMap.congr_fun (hsSemigroup_generator L α β h hcond)
    (by rw [S.generator_domain]; exact S.realOperator_mem_domain U₀'.property)
    (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t)
  have hR := LinearPMap.congr_fun (hsSemigroup_generator L α β h hcond)
    (by rw [S.generator_domain]; exact U₀'.property) U₀.2
  rwa [hL, hR] at hmap

private lemma continuous_orbit_of_norm_bound {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] (lift : ℝ → E) (f₁ f₂ : ℝ → F) (C D : ℝ)
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hbound : ∀ t s, ‖lift t - lift s‖ ≤ C * (‖f₁ t - f₁ s‖ + D * ‖f₂ t - f₂ s‖)) :
    Continuous lift := by
  rw [continuous_iff_continuousAt]; intro s; rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have ht1 : Tendsto (fun t ↦ ‖f₁ t - f₁ s‖) (𝓝 s) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hf₁.continuousAt
  have ht2 : Tendsto (fun t ↦ ‖f₂ t - f₂ s‖) (𝓝 s) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hf₂.continuousAt
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero, add_zero] using (ht1.add (ht2.const_mul D)).const_mul C)
    (fun _ ↦ norm_nonneg _) fun t ↦ hbound t s

private lemma continuous_hsLiftU_orbit (U₀ : hsGeneratorDomain L α β h) :
    Continuous fun t : ℝ ↦
      hsLiftU (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t) := by
  let hL : 0 < L := Fact.out
  let S := (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup
  let U := fun t ↦ S.realOperator t (U₀ : HirotaSatsumaState L β h)
  let V := fun t ↦ S.realOperator t (hsGenerator L α β h ⟨(U₀ : HirotaSatsumaState L β h), U₀.2⟩)
  let hUt := fun t ↦ hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t
  obtain ⟨C, -, hCbound⟩ := exists_norm_intervalH3_le_add_norm_thirdDerivLpL hL
  refine continuous_orbit_of_norm_bound (fun t ↦ hsLiftU (hUt t))
    (fun t ↦ (U t).u) (fun t ↦ (V t).u) C 2
    (by simpa only [Function.comp_def, HirotaSatsumaState.uCLM_apply] using
      HirotaSatsumaState.uCLM.continuous.comp (S.continuous_realOperator_apply _))
    (by simpa only [Function.comp_def, HirotaSatsumaState.uCLM_apply] using
      HirotaSatsumaState.uCLM.continuous.comp (S.continuous_realOperator_apply _)) fun t s ↦ ?_
  have hd3 : ∀ r : ℝ, thirdDerivLpL 0 L (hsLiftU (hUt r)) = (2 : ℝ) • (V r).u := fun r ↦ by
    have hr : (1 / 2 : ℝ) • thirdDerivLpL 0 L (hsLiftU (hUt r)) = (V r).u := by
      rw [← hsGenerator_u L α β h ⟨U r, hUt r⟩]
      exact congrArg HirotaSatsumaState.u (hsGenerator_realOperator_eq L α β h hcond U₀ r)
    rw [← hr, smul_smul]; norm_num
  have hb := hCbound (hsLiftU (hUt t) - hsLiftU (hUt s))
  rw [← Wkp.valueL_apply, map_sub, Wkp.valueL_apply, Wkp.valueL_apply, value_hsLiftU, value_hsLiftU,
    map_sub, hd3 t, hd3 s, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)] at hb
  exact hb

private lemma continuous_hsLiftV_orbit (U₀ : hsGeneratorDomain L α β h) :
    Continuous fun t : ℝ ↦
      hsLiftV (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t) := by
  let hL : 0 < L := Fact.out
  let S := (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup
  let U := fun t ↦ S.realOperator t (U₀ : HirotaSatsumaState L β h)
  let V := fun t ↦ S.realOperator t (hsGenerator L α β h ⟨(U₀ : HirotaSatsumaState L β h), U₀.2⟩)
  let hUt := fun t ↦ hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t
  obtain ⟨C, -, hCbound⟩ := exists_norm_intervalH3_le_add_norm_thirdDerivLpL hL
  refine continuous_orbit_of_norm_bound (fun t ↦ hsLiftV (hUt t))
    (fun t ↦ (U t).v) (fun t ↦ (V t).v) C 1
    (by simpa only [Function.comp_def, HirotaSatsumaState.vCLM_apply] using
      HirotaSatsumaState.vCLM.continuous.comp (S.continuous_realOperator_apply _))
    (by simpa only [Function.comp_def, HirotaSatsumaState.vCLM_apply] using
      HirotaSatsumaState.vCLM.continuous.comp (S.continuous_realOperator_apply _)) fun t s ↦ ?_
  have hd3 : ∀ r : ℝ, thirdDerivLpL 0 L (hsLiftV (hUt r)) = -((V r).v) := fun r ↦ by
    have hr : -(thirdDerivLpL 0 L (hsLiftV (hUt r))) = (V r).v := by
      rw [← hsGenerator_v L α β h ⟨U r, hUt r⟩]
      exact congrArg HirotaSatsumaState.v (hsGenerator_realOperator_eq L α β h hcond U₀ r)
    rw [← hr, neg_neg]
  have hb := hCbound (hsLiftV (hUt t) - hsLiftV (hUt s))
  rw [← Wkp.valueL_apply, map_sub, Wkp.valueL_apply, Wkp.valueL_apply, value_hsLiftV, value_hsLiftV,
    map_sub, hd3 t, hd3 s, neg_sub_neg, norm_sub_rev ((V s).v) ((V t).v)] at hb
  simpa only [one_mul] using hb

private lemma continuous_hsLiftZ_orbit (U₀ : hsGeneratorDomain L α β h) :
    Continuous fun t : ℝ ↦
      hsLiftZ (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t) := by
  have hh0 : h ≠ 0 := (Fact.out : 0 < h).ne'
  let S := (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup
  let U := fun t ↦ S.realOperator t (U₀ : HirotaSatsumaState L β h)
  let V := fun t ↦ S.realOperator t (hsGenerator L α β h ⟨(U₀ : HirotaSatsumaState L β h), U₀.2⟩)
  let hUt := fun t ↦ hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t
  refine continuous_orbit_of_norm_bound (fun t ↦ hsLiftZ (hUt t))
    (fun t ↦ (U t).z) (fun t ↦ (V t).z) 1 h
    (by simpa only [Function.comp_def, HirotaSatsumaState.zCLM_apply] using
      HirotaSatsumaState.zCLM.continuous.comp (S.continuous_realOperator_apply _))
    (by simpa only [Function.comp_def, HirotaSatsumaState.zCLM_apply] using
      HirotaSatsumaState.zCLM.continuous.comp (S.continuous_realOperator_apply _)) fun t s ↦ ?_
  have hg : ∀ r : ℝ, W1p.gradient (hsLiftZ (hUt r)) = (-h) • (V r).z := fun r ↦ by
    have hr : -(1 / h) • W1p.gradient (hsLiftZ (hUt r)) = (V r).z := by
      rw [← hsGenerator_z L α β h ⟨U r, hUt r⟩]
      exact congrArg HirotaSatsumaState.z (hsGenerator_realOperator_eq L α β h hcond U₀ r)
    rw [← hr, smul_smul, show -h * -(1 / h) = 1 by field_simp [hh0], one_smul]
  have hb := W1p.norm_le_norm_value_add_norm_gradient (hsLiftZ (hUt t) - hsLiftZ (hUt s))
  rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply, value_hsLiftZ, value_hsLiftZ,
    W1p.gradient_sub, hg t, hg s, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_pos (Fact.out : 0 < h)] at hb
  simpa only [one_mul] using hb

/-- Continuity of `t ↦ u_x(t, L)` along a classical orbit of `hsSemigroup`. -/
theorem continuous_linearTraceUxRFun (U₀ : hsGeneratorDomain L α β h) :
    Continuous fun t : ℝ ↦
      derivRepH3L (Fact.out : 0 < L)
        (hsLiftU (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t))
        ⟨L, right_mem_Icc.2 (Fact.out : 0 < L).le⟩ := by
  simpa only [Function.comp_def, ContinuousMap.evalCLM_apply] using
    ((ContinuousMap.evalCLM ℝ ⟨L, right_mem_Icc.2 (Fact.out : 0 < L).le⟩).continuous.comp
      (derivRepH3L (Fact.out : 0 < L)).continuous).comp (continuous_hsLiftU_orbit L α β h hcond U₀)

private lemma continuous_linearTraceZ1RFun (U₀ : hsGeneratorDomain L α β h) :
    Continuous fun t : ℝ ↦
      W1p.intervalRepresentativeL zero_lt_one
        (hsLiftZ (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t))
        ⟨1, right_mem_Icc.2 zero_le_one⟩ := by
  simpa only [Function.comp_def, ContinuousMap.evalCLM_apply] using
    ((ContinuousMap.evalCLM ℝ ⟨1, right_mem_Icc.2 zero_le_one⟩).continuous.comp
      (W1p.intervalRepresentativeL zero_lt_one).continuous).comp
      (continuous_hsLiftZ_orbit L α β h hcond U₀)

private lemma continuous_linearTraceVx0RFun (U₀ : hsGeneratorDomain L α β h) :
    Continuous fun t : ℝ ↦
      derivRepH3L (Fact.out : 0 < L)
        (hsLiftV (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t))
        ⟨0, left_mem_Icc.2 (Fact.out : 0 < L).le⟩ := by
  simpa only [Function.comp_def, ContinuousMap.evalCLM_apply] using
    ((ContinuousMap.evalCLM ℝ ⟨0, left_mem_Icc.2 (Fact.out : 0 < L).le⟩).continuous.comp
      (derivRepH3L (Fact.out : 0 < L)).continuous).comp (continuous_hsLiftV_orbit L α β h hcond U₀)

/-- Exact integrated energy dissipation identity on `[0, T]` for classical orbits of
`hsSemigroup L α β h hcond`. -/
theorem totalEnergy_orbit_add_dissipation_eq
    (U₀ : hsGeneratorDomain L α β h) {T : ℝ} (hT : 0 ≤ T) :
    ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator T
        (U₀ : HirotaSatsumaState L β h)).totalEnergy +
      ∫ t in Ioo 0 T,
        ((1 / 2) * (derivRepH3L (Fact.out : 0 < L)
            (hsLiftV (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t))
            ⟨0, left_mem_Icc.2 (Fact.out : 0 < L).le⟩) ^ 2 -
          (1 / 2) * quadForm2 (boundaryMatrix α β)
            (derivRepH3L (Fact.out : 0 < L)
              (hsLiftU (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t))
              ⟨L, right_mem_Icc.2 (Fact.out : 0 < L).le⟩)
            (W1p.intervalRepresentativeL zero_lt_one
              (hsLiftZ (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t))
              ⟨1, right_mem_Icc.2 zero_le_one⟩)) =
      (U₀ : HirotaSatsumaState L β h).totalEnergy := by
  let hL : 0 < L := Fact.out
  let S := (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup
  let uxL : ℝ → ℝ := fun t ↦ derivRepH3L hL
    (hsLiftU (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t)) ⟨L, right_mem_Icc.2 hL.le⟩
  let z1 : ℝ → ℝ := fun t ↦ W1p.intervalRepresentativeL zero_lt_one
    (hsLiftZ (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t))
    ⟨1, right_mem_Icc.2 zero_le_one⟩
  let vx0 : ℝ → ℝ := fun t ↦ derivRepH3L hL
    (hsLiftV (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t)) ⟨0, left_mem_Icc.2 hL.le⟩
  let f : ℝ → ℝ := fun t ↦ (S.realOperator t (U₀ : HirotaSatsumaState L β h)).totalEnergy
  let f' : ℝ → ℝ := fun t ↦
    (1 / 2) * quadForm2 (boundaryMatrix α β) (uxL t) (z1 t) - (1 / 2) * (vx0 t) ^ 2
  have huxL : Continuous uxL := continuous_linearTraceUxRFun L α β h hcond U₀
  have hz1 : Continuous z1 := continuous_linearTraceZ1RFun L α β h hcond U₀
  have hvx0 : Continuous vx0 := continuous_linearTraceVx0RFun L α β h hcond U₀
  have hf'_cont : Continuous f' := by simp only [f', quadForm2_boundaryMatrix]; fun_prop
  have hf_cont : Continuous f := by
    have h : f = fun t ↦ (1 / 2 : ℝ) * ‖S.realOperator t (U₀ : HirotaSatsumaState L β h)‖ ^ 2 :=
      funext fun t ↦ HirotaSatsumaState.totalEnergy_eq_half_norm_sq _
    rw [h]; exact continuous_const.mul ((S.continuous_realOperator_apply _).norm.pow 2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hf_cont.continuousOn
    (fun t ht ↦ hasDerivAt_totalEnergy_hsSemigroup L α β h hcond U₀ ht.1)
    (hf'_cont.intervalIntegrable 0 T)
  have hf0 : f 0 = (U₀ : HirotaSatsumaState L β h).totalEnergy := by
    simp only [f, S.realOperator_zero_apply]
  rw [hf0, intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo] at hftc
  have hneg : ∫ t in Ioo 0 T, ((1 / 2 : ℝ) * (vx0 t) ^ 2 -
      (1 / 2) * quadForm2 (boundaryMatrix α β) (uxL t) (z1 t)) = -∫ t in Ioo 0 T, f' t := by
    rw [← integral_neg]; refine integral_congr_ae (ae_of_all _ fun t ↦ ?_); dsimp only [f']; ring
  rw [hneg, hftc]; dsimp only [f]; ring

/-- **Proposition `pr:Diss`**: quantitative energy dissipation inequality on `[0, T]` for
classical orbits of `hsSemigroup L α β h hcond`. -/
theorem totalEnergy_orbit_add_integral_traces_le
    (U₀ : hsGeneratorDomain L α β h) {T : ℝ} (hT : 0 ≤ T) :
    ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator T
        (U₀ : HirotaSatsumaState L β h)).totalEnergy +
      dissipationConst α β * ∫ t in Ioo 0 T,
        ((derivRepH3L (Fact.out : 0 < L)
            (hsLiftU (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t))
            ⟨L, right_mem_Icc.2 (Fact.out : 0 < L).le⟩) ^ 2 +
          (W1p.intervalRepresentativeL zero_lt_one
            (hsLiftZ (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t))
            ⟨1, right_mem_Icc.2 zero_le_one⟩) ^ 2 +
          (derivRepH3L (Fact.out : 0 < L)
            (hsLiftV (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t))
            ⟨0, left_mem_Icc.2 (Fact.out : 0 < L).le⟩) ^ 2) ≤
      (U₀ : HirotaSatsumaState L β h).totalEnergy := by
  let hL : 0 < L := Fact.out
  let hβ : 0 < β := Fact.out
  let uxL : ℝ → ℝ := fun t ↦ derivRepH3L hL
    (hsLiftU (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t)) ⟨L, right_mem_Icc.2 hL.le⟩
  let z1 : ℝ → ℝ := fun t ↦ W1p.intervalRepresentativeL zero_lt_one
    (hsLiftZ (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t))
    ⟨1, right_mem_Icc.2 zero_le_one⟩
  let vx0 : ℝ → ℝ := fun t ↦ derivRepH3L hL
    (hsLiftV (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t)) ⟨0, left_mem_Icc.2 hL.le⟩
  have huxL : Continuous uxL := continuous_linearTraceUxRFun L α β h hcond U₀
  have hz1 : Continuous z1 := continuous_linearTraceZ1RFun L α β h hcond U₀
  have hvx0 : Continuous vx0 := continuous_linearTraceVx0RFun L α β h hcond U₀
  have hsum_int : IntegrableOn
      (fun t ↦ dissipationConst α β * ((uxL t) ^ 2 + (z1 t) ^ 2 + (vx0 t) ^ 2))
      (Ioo 0 T) volume :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hdiss_int : IntegrableOn
      (fun t ↦ (1 / 2 : ℝ) * (vx0 t) ^ 2 -
        (1 / 2) * quadForm2 (boundaryMatrix α β) (uxL t) (z1 t))
      (Ioo 0 T) volume := by
    have hcont : Continuous fun t ↦ (1 / 2 : ℝ) * (vx0 t) ^ 2 -
        (1 / 2) * quadForm2 (boundaryMatrix α β) (uxL t) (z1 t) := by
      simp_rw [quadForm2_boundaryMatrix]; fun_prop
    exact hcont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint_le : dissipationConst α β * ∫ t in Ioo 0 T, ((uxL t) ^ 2 + (z1 t) ^ 2 + (vx0 t) ^ 2) ≤
      ∫ t in Ioo 0 T,
        ((1 / 2 : ℝ) * (vx0 t) ^ 2 - (1 / 2) * quadForm2 (boundaryMatrix α β) (uxL t) (z1 t)) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_mono_on hsum_int hdiss_int measurableSet_Ioo fun t _ ↦ ?_
    linarith [half_quadForm2_boundaryMatrix_sub_le hβ hcond (uxL t) (z1 t) (vx0 t)]
  linarith [totalEnergy_orbit_add_dissipation_eq L α β h hcond U₀ hT, hint_le]

/-- Monotonicity of `totalEnergy` along every mild semigroup orbit `t ↦ S(t) U₀`
for `0 ≤ s ≤ t`. -/
theorem totalEnergy_hsSemigroup_antitone (U₀ : HirotaSatsumaState L β h) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) :
    ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator t U₀).totalEnergy ≤
      ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator s U₀).totalEnergy :=
  by
  let S := hsSemigroup L α β h hcond
  have hsplit : S.toStronglyContinuousSemigroup.realOperator t U₀ =
      S.toStronglyContinuousSemigroup.realOperator (t - s)
        (S.toStronglyContinuousSemigroup.realOperator s U₀) := by
    rw [← S.toStronglyContinuousSemigroup.realOperator_add_apply (t - s) s (sub_nonneg.2 hst) hs,
      sub_add_cancel]
  have hnorm : ‖S.toStronglyContinuousSemigroup.realOperator t U₀‖ ≤
      ‖S.toStronglyContinuousSemigroup.realOperator s U₀‖ := by
    rw [hsplit]
    exact ((S.toStronglyContinuousSemigroup.realOperator (t - s)).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (S.contracting_real (t - s)))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [HirotaSatsumaState.totalEnergy_eq_half_norm_sq,
    HirotaSatsumaState.totalEnergy_eq_half_norm_sq]
  linarith

/-- Global energy bound `E(S(t) U₀) ≤ E(U₀)` for all `U₀ ∈ H` and `t : ℝ`. -/
theorem totalEnergy_hsSemigroup_le (U₀ : HirotaSatsumaState L β h) (t : ℝ) :
    ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator t U₀).totalEnergy ≤
      U₀.totalEnergy := by
  rcases le_total 0 t with ht | ht
  · simpa only [StronglyContinuousSemigroup.realOperator_zero_apply] using
      totalEnergy_hsSemigroup_antitone L α β h hcond U₀ le_rfl ht
  · rw [(hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator_of_nonpos_apply ht]

end EnergyDissipation

section LinearTraces

variable (L α β h : ℝ) [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]
  (hcond : IsAdmissibleGain α β) (T : ℝ)

/-- $L^2(0, T)$ integrability of `t ↦ u_x(t, L)` along a classical orbit `U₀ ∈ D(A)`. -/
theorem memLp_linearTraceUxR (U₀ : hsGeneratorDomain L α β h) :
    MemLp (fun t : ℝ ↦
      derivRepH3L (Fact.out : 0 < L)
        (hsLiftU (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t))
        ⟨L, right_mem_Icc.2 (Fact.out : 0 < L).le⟩) 2 (volume.restrict (Ioo 0 T)) :=
  (continuous_linearTraceUxRFun L α β h hcond U₀).continuousOn.memLp_restrict_of_subset_isCompact
    isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2

/-- $L^2(0, T)$ integrability of `t ↦ z(t, 1)` along a classical orbit `U₀ ∈ D(A)`. -/
theorem memLp_linearTraceZ1R (U₀ : hsGeneratorDomain L α β h) :
    MemLp (fun t : ℝ ↦
      W1p.intervalRepresentativeL zero_lt_one
        (hsLiftZ (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t))
        ⟨1, right_mem_Icc.2 zero_le_one⟩) 2 (volume.restrict (Ioo 0 T)) :=
  (continuous_linearTraceZ1RFun L α β h hcond U₀).continuousOn.memLp_restrict_of_subset_isCompact
    isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2

/-- $L^2(0, T)$ integrability of `t ↦ v_x(t, 0)` along a classical orbit `U₀ ∈ D(A)`. -/
theorem memLp_linearTraceVx0R (U₀ : hsGeneratorDomain L α β h) :
    MemLp (fun t : ℝ ↦
      derivRepH3L (Fact.out : 0 < L)
        (hsLiftV (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t))
        ⟨0, left_mem_Icc.2 (Fact.out : 0 < L).le⟩) 2 (volume.restrict (Ioo 0 T)) :=
  (continuous_linearTraceVx0RFun L α β h hcond U₀).continuousOn.memLp_restrict_of_subset_isCompact
    isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2

private lemma hsLiftU_realOperator_add (U₁ U₂ : hsGeneratorDomain L α β h) (t : ℝ) :
    hsLiftU (hsSemigroup_realOperator_mem_domain L α β h hcond
        ((hsGeneratorDomain L α β h).add_mem U₁.2 U₂.2) t) =
      hsLiftU (hsSemigroup_realOperator_mem_domain L α β h hcond U₁.2 t) +
        hsLiftU (hsSemigroup_realOperator_mem_domain L α β h hcond U₂.2 t) :=
  hsLiftU_eq_of_value_eq _ (by
    rw [Wkp.value_add, value_hsLiftU, value_hsLiftU, map_add, HirotaSatsumaState.u_add])

private lemma hsLiftU_realOperator_smul (c : ℝ) (U₀ : hsGeneratorDomain L α β h) (t : ℝ) :
    hsLiftU (hsSemigroup_realOperator_mem_domain L α β h hcond
        ((hsGeneratorDomain L α β h).smul_mem c U₀.2) t) =
      c • hsLiftU (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t) :=
  hsLiftU_eq_of_value_eq _ (by
    rw [Wkp.value_smul, value_hsLiftU, map_smul, HirotaSatsumaState.u_smul])

private lemma hsLiftV_realOperator_add (U₁ U₂ : hsGeneratorDomain L α β h) (t : ℝ) :
    hsLiftV (hsSemigroup_realOperator_mem_domain L α β h hcond
        ((hsGeneratorDomain L α β h).add_mem U₁.2 U₂.2) t) =
      hsLiftV (hsSemigroup_realOperator_mem_domain L α β h hcond U₁.2 t) +
        hsLiftV (hsSemigroup_realOperator_mem_domain L α β h hcond U₂.2 t) :=
  hsLiftV_eq_of_value_eq _ (by
    rw [Wkp.value_add, value_hsLiftV, value_hsLiftV, map_add, HirotaSatsumaState.v_add])

private lemma hsLiftV_realOperator_smul (c : ℝ) (U₀ : hsGeneratorDomain L α β h) (t : ℝ) :
    hsLiftV (hsSemigroup_realOperator_mem_domain L α β h hcond
        ((hsGeneratorDomain L α β h).smul_mem c U₀.2) t) =
      c • hsLiftV (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t) :=
  hsLiftV_eq_of_value_eq _ (by
    rw [Wkp.value_smul, value_hsLiftV, map_smul, HirotaSatsumaState.v_smul])

private lemma hsLiftZ_realOperator_add (U₁ U₂ : hsGeneratorDomain L α β h) (t : ℝ) :
    hsLiftZ (hsSemigroup_realOperator_mem_domain L α β h hcond
        ((hsGeneratorDomain L α β h).add_mem U₁.2 U₂.2) t) =
      hsLiftZ (hsSemigroup_realOperator_mem_domain L α β h hcond U₁.2 t) +
        hsLiftZ (hsSemigroup_realOperator_mem_domain L α β h hcond U₂.2 t) :=
  hsLiftZ_eq_of_value_eq _ (by
    rw [← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply,
      value_hsLiftZ, value_hsLiftZ, map_add, HirotaSatsumaState.z_add])

private lemma hsLiftZ_realOperator_smul (c : ℝ) (U₀ : hsGeneratorDomain L α β h) (t : ℝ) :
    hsLiftZ (hsSemigroup_realOperator_mem_domain L α β h hcond
        ((hsGeneratorDomain L α β h).smul_mem c U₀.2) t) =
      c • hsLiftZ (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t) :=
  hsLiftZ_eq_of_value_eq _ (by
    rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply, value_hsLiftZ,
      map_smul, HirotaSatsumaState.z_smul])

private lemma norm_sq_toLp_eq_setIntegral {T : ℝ} {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    ‖hf.toLp f‖ ^ 2 = ∫ t in Ioo 0 T, (f t) ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq (hf.toLp f)]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with t ht
  rw [ht, Real.norm_eq_abs, sq_abs]

section BoundedTraces

variable [Fact (0 < T)]

private lemma domain_traces_sq_sum_le (U₀ : hsGeneratorDomain L α β h) :
    ‖(memLp_linearTraceUxR L α β h hcond T U₀).toLp _‖ ^ 2 +
      ‖(memLp_linearTraceZ1R L α β h hcond T U₀).toLp _‖ ^ 2 +
      ‖(memLp_linearTraceVx0R L α β h hcond T U₀).toLp _‖ ^ 2 ≤
      (1 / (2 * dissipationConst α β)) * ‖(U₀ : HirotaSatsumaState L β h)‖ ^ 2 := by
  let hL : 0 < L := Fact.out
  let hβ : 0 < β := Fact.out
  let hh : 0 < h := Fact.out
  let hT : 0 < T := Fact.out
  have hK : 0 < dissipationConst α β := dissipationConst_pos hβ hcond
  have hdiss := totalEnergy_orbit_add_integral_traces_le L α β h hcond U₀ hT.le
  have hEn_nn := HirotaSatsumaState.totalEnergy_nonneg hβ.le hh.le
    ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator T
      (U₀ : HirotaSatsumaState L β h))
  have hint_le : dissipationConst α β * ∫ t in Ioo 0 T,
      ((derivRepH3L hL (hsLiftU (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t))
          ⟨L, right_mem_Icc.2 hL.le⟩) ^ 2 +
        (W1p.intervalRepresentativeL zero_lt_one
          (hsLiftZ (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t))
          ⟨1, right_mem_Icc.2 zero_le_one⟩) ^ 2 +
        (derivRepH3L hL (hsLiftV (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t))
          ⟨0, left_mem_Icc.2 hL.le⟩) ^ 2) ≤
      (1 / 2) * ‖(U₀ : HirotaSatsumaState L β h)‖ ^ 2 := by
    rw [← HirotaSatsumaState.totalEnergy_eq_half_norm_sq]; linarith
  have hi1 := (memLp_linearTraceUxR L α β h hcond T U₀).integrable_sq
  have hi2 := (memLp_linearTraceZ1R L α β h hcond T U₀).integrable_sq
  have hi3 := (memLp_linearTraceVx0R L α β h hcond T U₀).integrable_sq
  have hadd12 : ∫ t in Ioo 0 T,
      ((derivRepH3L hL (hsLiftU (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t))
          ⟨L, right_mem_Icc.2 hL.le⟩) ^ 2 +
        (W1p.intervalRepresentativeL zero_lt_one
          (hsLiftZ (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t))
          ⟨1, right_mem_Icc.2 zero_le_one⟩) ^ 2) =
      ‖(memLp_linearTraceUxR L α β h hcond T U₀).toLp _‖ ^ 2 +
        ‖(memLp_linearTraceZ1R L α β h hcond T U₀).toLp _‖ ^ 2 := by
    rw [norm_sq_toLp_eq_setIntegral (memLp_linearTraceUxR L α β h hcond T U₀),
      norm_sq_toLp_eq_setIntegral (memLp_linearTraceZ1R L α β h hcond T U₀),
      integral_add hi1 hi2]
  have hadd : ∫ t in Ioo 0 T,
      ((derivRepH3L hL (hsLiftU (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t))
          ⟨L, right_mem_Icc.2 hL.le⟩) ^ 2 +
        (W1p.intervalRepresentativeL zero_lt_one
          (hsLiftZ (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t))
          ⟨1, right_mem_Icc.2 zero_le_one⟩) ^ 2 +
        (derivRepH3L hL (hsLiftV (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t))
          ⟨0, left_mem_Icc.2 hL.le⟩) ^ 2) =
      ‖(memLp_linearTraceUxR L α β h hcond T U₀).toLp _‖ ^ 2 +
        ‖(memLp_linearTraceZ1R L α β h hcond T U₀).toLp _‖ ^ 2 +
        ‖(memLp_linearTraceVx0R L α β h hcond T U₀).toLp _‖ ^ 2 := by
    have hi12 : Integrable (fun t ↦
        (derivRepH3L hL (hsLiftU (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t))
            ⟨L, right_mem_Icc.2 hL.le⟩) ^ 2 +
          (W1p.intervalRepresentativeL zero_lt_one
            (hsLiftZ (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t))
            ⟨1, right_mem_Icc.2 zero_le_one⟩) ^ 2)
        (volume.restrict (Ioo 0 T)) := hi1.add hi2
    rw [norm_sq_toLp_eq_setIntegral (memLp_linearTraceVx0R L α β h hcond T U₀),
      integral_add hi12 hi3, hadd12]
  rw [hadd, mul_comm] at hint_le
  calc ‖(memLp_linearTraceUxR L α β h hcond T U₀).toLp _‖ ^ 2 +
        ‖(memLp_linearTraceZ1R L α β h hcond T U₀).toLp _‖ ^ 2 +
        ‖(memLp_linearTraceVx0R L α β h hcond T U₀).toLp _‖ ^ 2
      ≤ ((1 / 2) * ‖(U₀ : HirotaSatsumaState L β h)‖ ^ 2) / dissipationConst α β :=
        (le_div_iff₀ hK).2 hint_le
    _ = (1 / (2 * dissipationConst α β)) * ‖(U₀ : HirotaSatsumaState L β h)‖ ^ 2 := by ring

private def mkTraceDomCLM
    (hKpos : 0 < dissipationConst α β)
    (f : hsGeneratorDomain L α β h → ℝ → ℝ)
    (hf : ∀ U₀, MemLp (f U₀) 2 (volume.restrict (Ioo 0 T)))
    (hadd : ∀ U₁ U₂ t, f (U₁ + U₂) t = f U₁ t + f U₂ t)
    (hsmul : ∀ c U₀ t, f (c • U₀) t = c * f U₀ t)
    (hsq : ∀ U₀, ‖(hf U₀).toLp (f U₀)‖ ^ 2 ≤
      (1 / (2 * dissipationConst α β)) * ‖(U₀ : HirotaSatsumaState L β h)‖ ^ 2) :
    hsGeneratorDomain L α β h →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo 0 T)) :=
  LinearMap.mkContinuous
    { toFun := fun U₀ ↦ (hf U₀).toLp (f U₀)
      map_add' := fun U₁ U₂ ↦ by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun t ↦ hadd U₁ U₂ t)
      map_smul' := fun c U₀ ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun t ↦ hsmul c U₀ t) }
    (Real.sqrt (1 / (2 * dissipationConst α β))) fun U₀ ↦ by
      have hsq' : ‖(hf U₀).toLp (f U₀)‖ ^ 2 ≤
          (Real.sqrt (1 / (2 * dissipationConst α β)) * ‖U₀‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg zero_le_one (mul_nonneg zero_le_two hKpos.le))]
        exact hsq U₀
      exact le_of_sq_le_sq hsq' (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

private def linearTraceUxRDomCLM :
    hsGeneratorDomain L α β h →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo 0 T)) :=
  mkTraceDomCLM L α β h T (dissipationConst_pos Fact.out hcond) _
    (memLp_linearTraceUxR L α β h hcond T)
    (fun U₁ U₂ t ↦ by simp only [hsLiftU_realOperator_add, map_add, ContinuousMap.add_apply])
    (fun c U₀ t ↦ by simp only [hsLiftU_realOperator_smul, map_smul, ContinuousMap.smul_apply,
      smul_eq_mul])
    fun U₀ ↦ by
      have hsum := domain_traces_sq_sum_le L α β h hcond T U₀
      linarith [sq_nonneg ‖(memLp_linearTraceZ1R L α β h hcond T U₀).toLp _‖,
        sq_nonneg ‖(memLp_linearTraceVx0R L α β h hcond T U₀).toLp _‖]

private def linearTraceZ1RDomCLM :
    hsGeneratorDomain L α β h →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo 0 T)) :=
  mkTraceDomCLM L α β h T (dissipationConst_pos Fact.out hcond) _
    (memLp_linearTraceZ1R L α β h hcond T)
    (fun U₁ U₂ t ↦ by simp only [hsLiftZ_realOperator_add, map_add, ContinuousMap.add_apply])
    (fun c U₀ t ↦ by simp only [hsLiftZ_realOperator_smul, map_smul, ContinuousMap.smul_apply,
      smul_eq_mul])
    fun U₀ ↦ by
      have hsum := domain_traces_sq_sum_le L α β h hcond T U₀
      linarith [sq_nonneg ‖(memLp_linearTraceUxR L α β h hcond T U₀).toLp _‖,
        sq_nonneg ‖(memLp_linearTraceVx0R L α β h hcond T U₀).toLp _‖]

private def linearTraceVx0RDomCLM :
    hsGeneratorDomain L α β h →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo 0 T)) :=
  mkTraceDomCLM L α β h T (dissipationConst_pos Fact.out hcond) _
    (memLp_linearTraceVx0R L α β h hcond T)
    (fun U₁ U₂ t ↦ by simp only [hsLiftV_realOperator_add, map_add, ContinuousMap.add_apply])
    (fun c U₀ t ↦ by simp only [hsLiftV_realOperator_smul, map_smul, ContinuousMap.smul_apply,
      smul_eq_mul])
    fun U₀ ↦ by
      have hsum := domain_traces_sq_sum_le L α β h hcond T U₀
      linarith [sq_nonneg ‖(memLp_linearTraceUxR L α β h hcond T U₀).toLp _‖,
        sq_nonneg ‖(memLp_linearTraceZ1R L α β h hcond T U₀).toLp _‖]

/-- Continuous linear boundary trace operator `U₀ ↦ u_x(·, L) ∈ L²(0, T)` on $H$. -/
def linearTraceUxRCLM :
    HirotaSatsumaState L β h →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo 0 T)) :=
  (linearTraceUxRDomCLM L α β h hcond T).extend (hsGeneratorDomain L α β h).subtypeL

/-- Continuous linear boundary trace operator `U₀ ↦ z(·, 1) ∈ L²(0, T)` on $H$. -/
def linearTraceZ1RCLM :
    HirotaSatsumaState L β h →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo 0 T)) :=
  (linearTraceZ1RDomCLM L α β h hcond T).extend (hsGeneratorDomain L α β h).subtypeL

/-- Continuous linear boundary trace operator `U₀ ↦ v_x(·, 0) ∈ L²(0, T)` on $H$. -/
def linearTraceVx0RCLM :
    HirotaSatsumaState L β h →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo 0 T)) :=
  (linearTraceVx0RDomCLM L α β h hcond T).extend (hsGeneratorDomain L α β h).subtypeL

@[simp] theorem linearTraceUxRCLM_apply_coe (U₀ : hsGeneratorDomain L α β h) :
    linearTraceUxRCLM L α β h hcond T (U₀ : HirotaSatsumaState L β h) =
      (memLp_linearTraceUxR L α β h hcond T U₀).toLp (fun t : ℝ ↦
        derivRepH3L (Fact.out : 0 < L)
          (hsLiftU (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t))
          ⟨L, right_mem_Icc.2 (Fact.out : 0 < L).le⟩) :=
  ContinuousLinearMap.extend_eq _ (dense_hsGeneratorDomain L α β h).denseRange_val
    isUniformEmbedding_subtype_val.isUniformInducing U₀

@[simp] theorem linearTraceZ1RCLM_apply_coe (U₀ : hsGeneratorDomain L α β h) :
    linearTraceZ1RCLM L α β h hcond T (U₀ : HirotaSatsumaState L β h) =
      (memLp_linearTraceZ1R L α β h hcond T U₀).toLp (fun t : ℝ ↦
        W1p.intervalRepresentativeL zero_lt_one
          (hsLiftZ (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t))
          ⟨1, right_mem_Icc.2 zero_le_one⟩) :=
  ContinuousLinearMap.extend_eq _ (dense_hsGeneratorDomain L α β h).denseRange_val
    isUniformEmbedding_subtype_val.isUniformInducing U₀

@[simp] theorem linearTraceVx0RCLM_apply_coe (U₀ : hsGeneratorDomain L α β h) :
    linearTraceVx0RCLM L α β h hcond T (U₀ : HirotaSatsumaState L β h) =
      (memLp_linearTraceVx0R L α β h hcond T U₀).toLp (fun t : ℝ ↦
        derivRepH3L (Fact.out : 0 < L)
          (hsLiftV (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t))
          ⟨0, left_mem_Icc.2 (Fact.out : 0 < L).le⟩) :=
  ContinuousLinearMap.extend_eq _ (dense_hsGeneratorDomain L α β h).denseRange_val
    isUniformEmbedding_subtype_val.isUniformInducing U₀

/-- `\eqref{eq:Kato1}`: contraction energy estimate along `hsSemigroup L α β h hcond` in the
weighted Hilbert norm with delay weight `β * h`. -/
theorem norm_sq_hsSemigroup_le (U₀ : HirotaSatsumaState L β h) (t : ℝ) :
    let U := (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator t U₀
    ‖U.u‖ ^ 2 + ‖U.v‖ ^ 2 + β * h * ‖U.z‖ ^ 2 ≤
      ‖U₀.u‖ ^ 2 + ‖U₀.v‖ ^ 2 + β * h * ‖U₀.z‖ ^ 2 := by
  let S := hsSemigroup L α β h hcond
  have hnorm : ‖S.toStronglyContinuousSemigroup.realOperator t U₀‖ ≤ ‖U₀‖ :=
    ((S.toStronglyContinuousSemigroup.realOperator t).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (S.contracting_real t))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rwa [HirotaSatsumaState.norm_sq_eq, HirotaSatsumaState.norm_sq_eq] at hsq

/-- `\eqref{eq:Katotr0}`: $L^2(0, T)$ boundary trace estimate controlled by
`(1 / (2 * dissipationConst α β)) * ‖U₀‖ ^ 2` for all `U₀ ∈ H`. -/
theorem norm_sq_linearTraces_le (U₀ : HirotaSatsumaState L β h) :
    ‖linearTraceUxRCLM L α β h hcond T U₀‖ ^ 2 +
      ‖linearTraceZ1RCLM L α β h hcond T U₀‖ ^ 2 +
      ‖linearTraceVx0RCLM L α β h hcond T U₀‖ ^ 2 ≤
      (1 / (2 * dissipationConst α β)) * ‖U₀‖ ^ 2 := by
  refine (dense_hsGeneratorDomain L α β h).denseRange_val.induction_on U₀ ?_ fun U ↦ ?_
  · refine isClosed_le ?_ (continuous_const.mul (continuous_norm.pow 2))
    exact (((linearTraceUxRCLM L α β h hcond T).continuous.norm.pow 2).add
      ((linearTraceZ1RCLM L α β h hcond T).continuous.norm.pow 2)).add
      ((linearTraceVx0RCLM L α β h hcond T).continuous.norm.pow 2)
  · simp only [linearTraceUxRCLM_apply_coe,
      linearTraceZ1RCLM_apply_coe, linearTraceVx0RCLM_apply_coe]
    exact domain_traces_sq_sum_le L α β h hcond T U

/-- `\eqref{eq:trace1}`: $L^2(0, T)$ estimate for the left boundary trace `v_x(·, 0)` on $H$. -/
theorem norm_sq_linearTraceVx0_le (U₀ : HirotaSatsumaState L β h) :
    ‖linearTraceVx0RCLM L α β h hcond T U₀‖ ^ 2 ≤
      (1 / (2 * dissipationConst α β)) * ‖U₀‖ ^ 2 := by
  have hsum := norm_sq_linearTraces_le L α β h hcond T U₀
  linarith [sq_nonneg ‖linearTraceUxRCLM L α β h hcond T U₀‖,
    sq_nonneg ‖linearTraceZ1RCLM L α β h hcond T U₀‖]

end BoundedTraces

end LinearTraces

end Papers.arxiv_2408_15705

end
