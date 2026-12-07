

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios G. Patsatzis, Mario di Bernardo,
   Lucia Russo, Constantinos Siettos, "GoRINNs: Godunov-Riemann Informed Neural Networks for
   Learning Hyperbolic Conservation Laws", arXiv:2410.22193v3, https://arxiv.org/abs/2410.22193v3,
   DOI: https://doi.org/10.1016/j.jcp.2025.114002. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22193.GoRINNsTheory
public import Papers.arxiv_2410_22193.RoeParameterVector

import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Payne–Whitham Traffic Flow Model, Roe Linearization, and Density-Only GoRINNs

Formalizes the second-order Payne–Whitham (PW) traffic flow equations, optimal-velocity pressure
closure, quadratic-parameter Roe matrix derivation, eigenstructure, and density-only GoRINNs
inverse solver from Section 4.4 (`\label{sb:PW_IP}`), Appendix A.4 (`\label{sb:PW_FP}`), and
Appendix C.4 (`\label{app:RoePayne}`) of Patsatzis, di Bernardo, Russo, and Siettos
(*GoRINNs*, `arXiv:2410.22193`):

1. **Payne–Whitham model & hyperbolicity** (`\label{sb:PW_FP}`, `\eqref{eq:PWcon}`,
   `\eqref{eq:PWpres}`, `\eqref{eq:OVF}`): defines `pwDomain`, the optimal-velocity headway
   function `ovHeadwayVel`, equilibrium velocity `ovEquilVel`, traffic pressure `pwPressure`,
   convective flux `pwKnownFlux`, full PW flux `pwFlux`, and relaxation source `pwSource`.
   Proves `0 < 1 + Real.tanh β`, strict monotonicity and `C^∞` smoothness of `ovHeadwayVel` and
   `pwPressure`, positive derivatives, zero-density limits `ovEquilVel → v0` and
   `pwPressure → 0` as `ρ → 0⁺`, exact Jacobian `jacobianMatrix_pwFlux`, and hyperbolicity
   `isHyperbolicOn_pwFlux`.
2. **Roe matrix, repaired parameter-vector derivation, limit `eq:OVMprop`, and Proposition C.4**
   (`\label{app:RoePayne}`, `\eqref{eq:AmatP}`, `\eqref{eq:Proe1}`, `\eqref{eq:Proe2}`,
   `\eqref{eq:AmatP1}`, `\eqref{eq:OVMprop}`, `\eqref{eq:PayneEv}`): defines `pwVBar` (with
   diagonal extension), `pwRoeRhoBar`, `pwRoeQBar`, `pwRoeAvg`, and `pwRoeMatrix`. Proves
   `pwVBar < 0`, the hyperbolic-tangent difference identity `pwVBar_eq_tanh_diff`, diagonal
   convergence `tendsto_pwVBar`, the repaired transformed Jacobian
   `jacobianMatrix_pwFlux_comp_quadParamInverse` and line integral `integral_pwParam_flux_entry10`,
   equivalence `roeParamMatrix_pwFlux_eq_pwRoeMatrix`, full Roe certification `isRoeMatrixOn_pw`,
   eigenvalues `pwRoeEigenvalue`, right eigenvectors `pwRoeRightEigvec`, determinant positivity,
   wave-strength decomposition `sum_pwRoeWave`, and conservative fluctuation recombination.
3. **PW city scenario, errata refutations, reverse-engineering impossibility, and density-only
   GoRINNs** (`\label{sb:PW_IP}`, `\eqref{eq:unPW}`, `\eqref{eq:PWutRoe1}`, `\eqref{eq:PWxx}`):
   instantiates `pwCityTau`, `pwCityV0`, `pwCityGamma`, `pwCityBeta`; refutes the two misprinted
   Appendix C.4 expressions (`pw_param_jacobian_entry22_ne`, `pw_param_integral_exponent_ne`);
   proves `exists_pw_arithAvg_jacobian_not_rh` (and its `pwCity` specialization) showing that
   evaluating `jacobianMatrix (pwFlux ...)` at the arithmetic average fails Rankine–Hugoniot even
   when `pwRoeAvg = pwArithAvg`; and proves `secantClosureRoeMatrix_isRoeMatrixOn_pw`,
   instantiating it on both the true PW pressure and the 5-neuron `witnessParams` sigmoid network.

## Main declarations

- **PW traffic flow model**: `Papers.«arxiv-2410.22193».pwDomain`,
  `Papers.«arxiv-2410.22193».one_add_tanh_pos`, `Papers.«arxiv-2410.22193».ovHeadwayVel`,
  `Papers.«arxiv-2410.22193».ovHeadwayVel_zero`, `Papers.«arxiv-2410.22193».ovHeadwayVel_lt`,
  `Papers.«arxiv-2410.22193».strictMono_ovHeadwayVel`,
  `Papers.«arxiv-2410.22193».contDiff_ovHeadwayVel`,
  `Papers.«arxiv-2410.22193».hasDerivAt_ovHeadwayVel`,
  `Papers.«arxiv-2410.22193».deriv_ovHeadwayVel_pos`, `Papers.«arxiv-2410.22193».ovEquilVel`,
  `Papers.«arxiv-2410.22193».hasDerivAt_ovEquilVel`,
  `Papers.«arxiv-2410.22193».tendsto_ovEquilVel_nhdsWithin_zero`,
  `Papers.«arxiv-2410.22193».pwPressure`, `Papers.«arxiv-2410.22193».strictMonoOn_pwPressure`,
  `Papers.«arxiv-2410.22193».hasDerivAt_pwPressure`,
  `Papers.«arxiv-2410.22193».deriv_pwPressure_pos`,
  `Papers.«arxiv-2410.22193».tendsto_pwPressure_nhdsWithin_zero`,
  `Papers.«arxiv-2410.22193».pwKnownFlux`, `Papers.«arxiv-2410.22193».jacobianMatrix_pwKnownFlux`,
  `Papers.«arxiv-2410.22193».pwFlux`, `Papers.«arxiv-2410.22193».contDiffAt_pwFlux`,
  `Papers.«arxiv-2410.22193».jacobianMatrix_pwFlux`,
  `Papers.«arxiv-2410.22193».isHyperbolicOn_pwFlux`, `Papers.«arxiv-2410.22193».pwSource`,
  `Papers.«arxiv-2410.22193».pwSource_eq_zero_iff`,
  `Papers.«arxiv-2410.22193».isClassicalSystemSolution_pw_const`.
- **PW Roe matrix, parameter-vector derivation, and eigenstructure**:
  `Papers.«arxiv-2410.22193».pwVBar`, `Papers.«arxiv-2410.22193».pwVBar_neg`,
  `Papers.«arxiv-2410.22193».pwVBar_eq_tanh_diff`, `Papers.«arxiv-2410.22193».tendsto_pwVBar`,
  `Papers.«arxiv-2410.22193».pwRoeRhoBar`, `Papers.«arxiv-2410.22193».pwRoeQBar`,
  `Papers.«arxiv-2410.22193».pwRoeAvg`, `Papers.«arxiv-2410.22193».pwRoeMatrix`,
  `Papers.«arxiv-2410.22193».jacobianMatrix_pwFlux_comp_quadParamInverse`,
  `Papers.«arxiv-2410.22193».integral_pwParam_flux_entry10`,
  `Papers.«arxiv-2410.22193».roeParamC_pwFlux`,
  `Papers.«arxiv-2410.22193».roeParamMatrix_pwFlux_eq_pwRoeMatrix`,
  `Papers.«arxiv-2410.22193».isRoeConsistentOn_pw`,
  `Papers.«arxiv-2410.22193».isRoeHyperbolicOn_pw`,
  `Papers.«arxiv-2410.22193».satisfiesRankineHugoniotOn_pw`,
  `Papers.«arxiv-2410.22193».isRoeMatrixOn_pw`, `Papers.«arxiv-2410.22193».pwRoeEigenvalue`,
  `Papers.«arxiv-2410.22193».pwRoeRightEigvec`, `Papers.«arxiv-2410.22193».pwRoeRightEigMat`,
  `Papers.«arxiv-2410.22193».pwRoeMatrix_mulVec_rightEigvec`,
  `Papers.«arxiv-2410.22193».det_pwRoeRightEigMat`,
  `Papers.«arxiv-2410.22193».det_pwRoeRightEigMat_pos`,
  `Papers.«arxiv-2410.22193».pwRoeWaveStrength`, `Papers.«arxiv-2410.22193».pwRoeWave`,
  `Papers.«arxiv-2410.22193».sum_pwRoeWave`,
  `Papers.«arxiv-2410.22193».fluctNeg_add_fluctPos_pwRoe`.
- **City parameters, errata witnesses, impossibility, and density-only GoRINNs**:
  `Papers.«arxiv-2410.22193».pwCityTau`, `Papers.«arxiv-2410.22193».pwCityV0`,
  `Papers.«arxiv-2410.22193».pwCityGamma`, `Papers.«arxiv-2410.22193».pwCityBeta`,
  `Papers.«arxiv-2410.22193».pw_param_jacobian_entry22_ne`,
  `Papers.«arxiv-2410.22193».pw_param_integral_exponent_ne`,
  `Papers.«arxiv-2410.22193».pwArithAvg`,
  `Papers.«arxiv-2410.22193».exists_pw_arithAvg_jacobian_not_rh`,
  `Papers.«arxiv-2410.22193».exists_pwCity_arithAvg_jacobian_not_rh`,
  `Papers.«arxiv-2410.22193».pw_densityOnly_unknownRoeCond`,
  `Papers.«arxiv-2410.22193».secantClosureRoeMatrix_isRoeMatrixOn_pw`,
  `Papers.«arxiv-2410.22193».pw_secantClosureRoeMatrix_isRoeMatrixOn_city`,
  `Papers.«arxiv-2410.22193».pw_secantClosureRoeMatrix_isRoeMatrixOn_witnessParams`.

## Source correspondence

- `template2.tex` (`arXiv:2410.22193`):
  - Appendix A.4 (`\label{sb:PW_FP}`, `\label{eq:PWcon}`, `\label{eq:PWpres}`, `\label{eq:OVF}`,
    `\label{eq:PW_Roe1}`, lines 750–785): `pwDomain`, `ovHeadwayVel`, `ovEquilVel`, `pwPressure`,
    `pwFlux`, `pwSource`, `tendsto_pwPressure_nhdsWithin_zero`, `pwCityTau`, `pwCityV0`,
    `pwCityGamma`, `pwCityBeta`, `pwRoeMatrix`.
  - Appendix C.4 (`\label{app:RoePayne}`, `\label{eq:AmatP}`, `\label{eq:Proe1}`,
    `\label{eq:Proe2}`, `\label{eq:AmatP1}`, `\label{eq:OVMprop}`, `\label{eq:PayneEv}`,
    lines 1139–1236; `pwDomain` encodes the positive-density domain `0 < ρ` and `pwVBar` extends
    continuously onto the diagonal `\rho_l = \rho_r` per `\eqref{eq:OVMprop}` on line 1214):
    `jacobianMatrix_pwFlux`, `jacobianMatrix_pwFlux_comp_quadParamInverse`,
    `integral_pwParam_flux_entry10`, `roeParamMatrix_pwFlux_eq_pwRoeMatrix`, `tendsto_pwVBar`,
    `pwVBar_eq_tanh_diff`, `isRoeMatrixOn_pw`, `pwRoeEigenvalue`, `pwRoeRightEigvec`,
    `pwRoeWaveStrength`, `pwRoeWave`, `sum_pwRoeWave`.
  - Section 4.4 (`\label{sb:PW_IP}`, `\label{eq:unPW}`, `\label{eq:PWutRoe1}`, `\label{eq:PWxx}`,
    lines 500–545; extended continuously onto the diagonal `\rho_r = \rho_l` by `secantSlope`)
    and line 187: `exists_pw_arithAvg_jacobian_not_rh`, `pw_densityOnly_unknownRoeCond`,
    `secantClosureRoeMatrix_isRoeMatrixOn_pw`, `pw_secantClosureRoeMatrix_isRoeMatrixOn_city`,
    `pw_secantClosureRoeMatrix_isRoeMatrixOn_witnessParams`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped Matrix

namespace Papers.arxiv_2410_22193

private lemma finTwo_eq (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private lemma affine_pos_of_pos {a b ξ : ℝ} (ha : 0 < a) (hb : 0 < b) (hξ : ξ ∈ Icc (0 : ℝ) 1) :
    0 < a + ξ * (b - a) := by
  have hlin : a + ξ * (b - a) = (1 - ξ) * a + ξ * b := by ring
  rw [hlin]
  rcases eq_or_lt_of_le hξ.1 with rfl | hξ_pos
  · simpa using ha
  · nlinarith [mul_nonneg (sub_nonneg.mpr hξ.2) ha.le, mul_pos hξ_pos hb]

/-! ### 1. Payne–Whitham Traffic Flow Model -/

section PWModel

/-- Physical state domain `{u : Fin 2 → ℝ | 0 < u 0}` (positive car density `ρ > 0`) for the
Payne–Whitham equations. -/
def pwDomain : Set (Fin 2 → ℝ) := {u | 0 < u 0}

theorem pwDomain_def : pwDomain = {u : Fin 2 → ℝ | 0 < u 0} := rfl
@[simp, grind =] theorem mem_pwDomain (u : Fin 2 → ℝ) : u ∈ pwDomain ↔ 0 < u 0 := Iff.rfl

/-- Strict positivity `0 < 1 + Real.tanh β` for every form factor `β : ℝ`. -/
theorem one_add_tanh_pos (β : ℝ) : 0 < 1 + Real.tanh β := by linarith [Real.neg_one_lt_tanh β]

/-- Optimal velocity headway function
`V(s) = v0 * (Real.tanh (γ * s - β) + Real.tanh β) / (1 + Real.tanh β)`. -/
def ovHeadwayVel (v0 γ β s : ℝ) : ℝ :=
  v0 * (Real.tanh (γ * s - β) + Real.tanh β) / (1 + Real.tanh β)

theorem ovHeadwayVel_def (v0 γ β s : ℝ) :
    ovHeadwayVel v0 γ β s = v0 * (Real.tanh (γ * s - β) + Real.tanh β) / (1 + Real.tanh β) := rfl
@[simp, grind =] theorem ovHeadwayVel_apply (v0 γ β s : ℝ) :
    ovHeadwayVel v0 γ β s = v0 * (Real.tanh (γ * s - β) + Real.tanh β) / (1 + Real.tanh β) := rfl

/-- Vanishing of the optimal velocity headway function at zero headway: `V(0) = 0`. -/
theorem ovHeadwayVel_zero (v0 γ β : ℝ) : ovHeadwayVel v0 γ β 0 = 0 := by simp [Real.tanh_neg]

/-- Upper bound `ovHeadwayVel v0 γ β s < v0` for positive desired speed `v0 > 0`. -/
theorem ovHeadwayVel_lt {v0 : ℝ} (hv0 : 0 < v0) (γ β s : ℝ) : ovHeadwayVel v0 γ β s < v0 := by
  rw [ovHeadwayVel_def, div_lt_iff₀ (one_add_tanh_pos β)]
  nlinarith [Real.tanh_lt_one (γ * s - β), one_add_tanh_pos β]

/-- Nonnegativity of `ovHeadwayVel v0 γ β s` for `0 ≤ v0`, `0 ≤ γ`, and `0 ≤ s`. -/
theorem ovHeadwayVel_nonneg {v0 γ s : ℝ} (hv0 : 0 ≤ v0) (hγ : 0 ≤ γ) (hs : 0 ≤ s) (β : ℝ) :
    0 ≤ ovHeadwayVel v0 γ β s := by
  rw [ovHeadwayVel_def]
  have ht : -Real.tanh β ≤ Real.tanh (γ * s - β) := by
    simpa [Real.tanh_neg] using Real.tanh_strictMono.monotone (by nlinarith [mul_nonneg hγ hs] :
      -β ≤ γ * s - β)
  exact div_nonneg (mul_nonneg hv0 (by linarith)) (one_add_tanh_pos β).le

/-- Strict monotonicity of `ovHeadwayVel v0 γ β` when `0 < v0` and `0 < γ`. -/
theorem strictMono_ovHeadwayVel {v0 γ : ℝ} (hv0 : 0 < v0) (hγ : 0 < γ) (β : ℝ) :
    StrictMono (ovHeadwayVel v0 γ β) := by
  intro s1 s2 hs
  have ht := Real.tanh_lt_tanh_iff.mpr (by nlinarith : γ * s1 - β < γ * s2 - β)
  rw [ovHeadwayVel_def, ovHeadwayVel_def]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) hv0) (one_add_tanh_pos β)

/-- Global analytic (`ContDiff ℝ ⊤`) smoothness of `ovHeadwayVel v0 γ β`. -/
theorem contDiff_ovHeadwayVel (v0 γ β : ℝ) : ContDiff ℝ ⊤ (ovHeadwayVel v0 γ β) := by
  have heq : ovHeadwayVel v0 γ β =
      fun s ↦ v0 * (Real.tanh (γ * s - β) + Real.tanh β) / (1 + Real.tanh β) :=
    funext (ovHeadwayVel_def v0 γ β)
  rw [heq]
  exact ((contDiff_const.mul ((Real.contDiff_tanh.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).add contDiff_const)).div_const _)

/-- Exact derivative of `ovHeadwayVel v0 γ β` at any `s : ℝ`. -/
theorem hasDerivAt_ovHeadwayVel (v0 γ β s : ℝ) :
    HasDerivAt (ovHeadwayVel v0 γ β)
      (v0 * γ / ((1 + Real.tanh β) * Real.cosh (γ * s - β) ^ 2)) s := by
  have heq : ovHeadwayVel v0 γ β =
      fun x ↦ v0 * (Real.tanh (γ * x - β) + Real.tanh β) / (1 + Real.tanh β) :=
    funext (ovHeadwayVel_def v0 γ β)
  rw [heq]
  have hlin : HasDerivAt (fun x : ℝ ↦ γ * x - β) γ s := by
    simpa using ((hasDerivAt_id s).const_mul γ).sub_const β
  have ht : HasDerivAt (fun x : ℝ ↦ Real.tanh (γ * x - β))
      (1 / Real.cosh (γ * s - β) ^ 2 * γ) s := by
    simpa [Function.comp_def] using (Real.hasDerivAt_tanh (γ * s - β)).comp s hlin
  convert ((ht.add_const (Real.tanh β)).const_mul v0).div_const (1 + Real.tanh β) using 1
  field_simp [mul_ne_zero (one_add_tanh_pos β).ne' (pow_ne_zero 2 (Real.cosh_pos _).ne')]

/-- Closed-form `deriv (ovHeadwayVel v0 γ β) s`. -/
theorem deriv_ovHeadwayVel (v0 γ β s : ℝ) :
    deriv (ovHeadwayVel v0 γ β) s =
      v0 * γ / ((1 + Real.tanh β) * Real.cosh (γ * s - β) ^ 2) :=
  (hasDerivAt_ovHeadwayVel v0 γ β s).deriv

/-- Strict positivity of `deriv (ovHeadwayVel v0 γ β) s` for `0 < v0` and `0 < γ`. -/
theorem deriv_ovHeadwayVel_pos {v0 γ : ℝ} (hv0 : 0 < v0) (hγ : 0 < γ) (β s : ℝ) :
    0 < deriv (ovHeadwayVel v0 γ β) s := by
  rw [deriv_ovHeadwayVel]
  exact div_pos (mul_pos hv0 hγ) (mul_pos (one_add_tanh_pos β) (sq_pos_of_pos (Real.cosh_pos _)))

/-- Uniform upper bound `deriv (ovHeadwayVel v0 γ β) s ≤ v0 * γ / (1 + Real.tanh β)`. -/
theorem deriv_ovHeadwayVel_le {v0 γ : ℝ} (hv0 : 0 ≤ v0) (hγ : 0 ≤ γ) (β s : ℝ) :
    deriv (ovHeadwayVel v0 γ β) s ≤ v0 * γ / (1 + Real.tanh β) := by
  rw [deriv_ovHeadwayVel]
  have hcosh : 1 ≤ Real.cosh (γ * s - β) ^ 2 := by nlinarith [Real.one_le_cosh (γ * s - β)]
  exact div_le_div_of_nonneg_left (mul_nonneg hv0 hγ) (one_add_tanh_pos β)
    (le_mul_of_one_le_right (one_add_tanh_pos β).le hcosh)

/-- Equilibrium velocity `V_e(ρ) = V(ρ⁻¹)`. -/
def ovEquilVel (v0 γ β ρ : ℝ) : ℝ := ovHeadwayVel v0 γ β ρ⁻¹

theorem ovEquilVel_def (v0 γ β ρ : ℝ) : ovEquilVel v0 γ β ρ = ovHeadwayVel v0 γ β ρ⁻¹ := rfl
@[simp, grind =] theorem ovEquilVel_apply (v0 γ β ρ : ℝ) :
    ovEquilVel v0 γ β ρ = ovHeadwayVel v0 γ β ρ⁻¹ := rfl

/-- `ContDiffAt` regularity of `ovEquilVel v0 γ β` at any `ρ ≠ 0`. -/
theorem contDiffAt_ovEquilVel {v0 γ β ρ : ℝ} {n : WithTop ℕ∞} (hρ : ρ ≠ 0) :
    ContDiffAt ℝ n (ovEquilVel v0 γ β) ρ := by
  have heq : ovEquilVel v0 γ β = ovHeadwayVel v0 γ β ∘ Inv.inv := funext (ovEquilVel_def v0 γ β)
  rw [heq]
  exact ((contDiff_ovHeadwayVel v0 γ β).of_le le_top).contDiffAt.comp ρ (contDiffAt_inv ℝ hρ)

/-- Exact derivative of `ovEquilVel v0 γ β` at any `ρ ≠ 0`. -/
theorem hasDerivAt_ovEquilVel {v0 γ β ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (ovEquilVel v0 γ β) (-deriv (ovHeadwayVel v0 γ β) ρ⁻¹ / ρ ^ 2) ρ := by
  have heq : ovEquilVel v0 γ β = fun x ↦ ovHeadwayVel v0 γ β x⁻¹ :=
    funext (ovEquilVel_def v0 γ β)
  rw [heq]
  have hcomp : HasDerivAt (fun x : ℝ ↦ ovHeadwayVel v0 γ β x⁻¹)
      (deriv (ovHeadwayVel v0 γ β) ρ⁻¹ * -(ρ ^ 2)⁻¹) ρ := by
    simpa [Function.comp_def, deriv_ovHeadwayVel] using
      (hasDerivAt_ovHeadwayVel v0 γ β ρ⁻¹).comp ρ (hasDerivAt_inv hρ)
  convert hcomp using 1; field_simp [hρ]

/-- Closed-form derivative `deriv (ovEquilVel v0 γ β) ρ` for `ρ ≠ 0`. -/
theorem deriv_ovEquilVel {v0 γ β ρ : ℝ} (hρ : ρ ≠ 0) :
    deriv (ovEquilVel v0 γ β) ρ = -deriv (ovHeadwayVel v0 γ β) ρ⁻¹ / ρ ^ 2 :=
  (hasDerivAt_ovEquilVel hρ).deriv

/-- Zero-density limit `V_e(ρ) → v0` as `ρ → 0⁺` when `0 < γ`. -/
theorem tendsto_ovEquilVel_nhdsWithin_zero (v0 : ℝ) {γ : ℝ} (hγ : 0 < γ) (β : ℝ) :
    Tendsto (ovEquilVel v0 γ β) (nhdsWithin 0 (Set.Ioi 0)) (nhds v0) := by
  have hinv : Tendsto (fun ρ : ℝ ↦ γ * ρ⁻¹ - β) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    simpa [mul_comm, sub_eq_add_neg] using
      (tendsto_inv_nhdsGT_zero.atTop_mul_const hγ).atTop_add (tendsto_const_nhds (x := -β))
  have hlim : Tendsto
      (fun ρ : ℝ ↦ v0 * (Real.tanh (γ * ρ⁻¹ - β) + Real.tanh β) / (1 + Real.tanh β))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (v0 * (1 + Real.tanh β) / (1 + Real.tanh β))) :=
    ((tendsto_const_nhds (x := v0)).mul
      ((Real.tendsto_tanh_atTop.comp hinv).add tendsto_const_nhds)).div_const _
  rw [mul_div_cancel_right₀ v0 (one_add_tanh_pos β).ne'] at hlim
  have heq : ovEquilVel v0 γ β =
      fun ρ ↦ v0 * (Real.tanh (γ * ρ⁻¹ - β) + Real.tanh β) / (1 + Real.tanh β) := by
    ext ρ; simp
  rw [heq]; exact hlim

/-- Payne–Whitham traffic pressure `P(ρ) = (v0 - V_e(ρ)) / (2 * τ)`. -/
def pwPressure (τ v0 γ β ρ : ℝ) : ℝ := (v0 - ovEquilVel v0 γ β ρ) / (2 * τ)

theorem pwPressure_def (τ v0 γ β ρ : ℝ) :
    pwPressure τ v0 γ β ρ = (v0 - ovEquilVel v0 γ β ρ) / (2 * τ) := rfl
@[simp, grind =] theorem pwPressure_apply (τ v0 γ β ρ : ℝ) :
    pwPressure τ v0 γ β ρ = (v0 - ovEquilVel v0 γ β ρ) / (2 * τ) := rfl

/-- Positivity of `pwPressure τ v0 γ β ρ` for `0 < τ` and `0 < v0`. -/
theorem pwPressure_pos {τ v0 : ℝ} (hτ : 0 < τ) (hv0 : 0 < v0) (γ β ρ : ℝ) :
    0 < pwPressure τ v0 γ β ρ := by
  rw [pwPressure_def, ovEquilVel_def]
  exact div_pos (sub_pos.mpr (ovHeadwayVel_lt hv0 γ β ρ⁻¹)) (by positivity)

/-- Strict monotonicity of `pwPressure τ v0 γ β` on `Set.Ioi 0` when `0 < τ`, `0 < v0`, and
`0 < γ`. -/
theorem strictMonoOn_pwPressure {τ v0 γ : ℝ} (hτ : 0 < τ) (hv0 : 0 < v0) (hγ : 0 < γ) (β : ℝ) :
    StrictMonoOn (pwPressure τ v0 γ β) (Set.Ioi 0) := by
  intro ρ1 h1 ρ2 _ hlt
  have hv := strictMono_ovHeadwayVel hv0 hγ β (inv_strictAnti₀ h1 hlt)
  rw [pwPressure_def, pwPressure_def, ovEquilVel_def, ovEquilVel_def]
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- `ContDiffAt` regularity of `pwPressure τ v0 γ β` at any `ρ ≠ 0`. -/
theorem contDiffAt_pwPressure {τ v0 γ β ρ : ℝ} {n : WithTop ℕ∞} (hρ : ρ ≠ 0) :
    ContDiffAt ℝ n (pwPressure τ v0 γ β) ρ := by
  have heq : pwPressure τ v0 γ β = fun x ↦ (v0 - ovEquilVel v0 γ β x) / (2 * τ) :=
    funext (pwPressure_def τ v0 γ β)
  rw [heq]; exact (contDiffAt_const.sub (contDiffAt_ovEquilVel hρ)).div_const (2 * τ)

/-- Exact derivative of `pwPressure τ v0 γ β` at any `ρ ≠ 0`. -/
theorem hasDerivAt_pwPressure {τ v0 γ β ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (pwPressure τ v0 γ β) (deriv (ovHeadwayVel v0 γ β) ρ⁻¹ / (2 * τ * ρ ^ 2)) ρ := by
  have heq : pwPressure τ v0 γ β = fun x ↦ (v0 - ovEquilVel v0 γ β x) / (2 * τ) :=
    funext (pwPressure_def τ v0 γ β)
  rw [heq]
  have h := ((hasDerivAt_const ρ v0).sub
    (hasDerivAt_ovEquilVel (v0 := v0) (γ := γ) (β := β) hρ)).div_const (2 * τ)
  convert h using 1; ring

/-- Closed-form derivative `deriv (pwPressure τ v0 γ β) ρ` for `ρ ≠ 0`. -/
theorem deriv_pwPressure {τ v0 γ β ρ : ℝ} (hρ : ρ ≠ 0) :
    deriv (pwPressure τ v0 γ β) ρ = deriv (ovHeadwayVel v0 γ β) ρ⁻¹ / (2 * τ * ρ ^ 2) :=
  (hasDerivAt_pwPressure hρ).deriv

/-- Strict positivity of `deriv (pwPressure τ v0 γ β) ρ` for `0 < τ`, `0 < v0`, `0 < γ`, and
`0 < ρ`. -/
theorem deriv_pwPressure_pos {τ v0 γ ρ : ℝ} (hτ : 0 < τ) (hv0 : 0 < v0) (hγ : 0 < γ) (hρ : 0 < ρ)
    (β : ℝ) : 0 < deriv (pwPressure τ v0 γ β) ρ := by
  rw [deriv_pwPressure hρ.ne']; exact div_pos (deriv_ovHeadwayVel_pos hv0 hγ β ρ⁻¹) (by positivity)

/-- Inverse-square upper bound on `deriv (pwPressure τ v0 γ β) ρ` for `ρ ≠ 0`. -/
theorem deriv_pwPressure_le {τ v0 γ ρ : ℝ} (hτ : 0 < τ) (hv0 : 0 ≤ v0) (hγ : 0 ≤ γ) (hρ : ρ ≠ 0)
    (β : ℝ) :
    deriv (pwPressure τ v0 γ β) ρ ≤ (v0 * γ / (2 * τ * (1 + Real.tanh β))) / ρ ^ 2 := by
  rw [deriv_pwPressure hρ]
  have hden_pos : 0 < 2 * τ * ρ ^ 2 := mul_pos (by positivity) (sq_pos_of_ne_zero hρ)
  refine (div_le_div_of_nonneg_right (deriv_ovHeadwayVel_le hv0 hγ β ρ⁻¹) hden_pos.le).trans_eq ?_
  field_simp [hτ.ne', (one_add_tanh_pos β).ne', hρ]

/-- Zero-density pressure limit `P(ρ) → 0` as `ρ → 0⁺` when `0 < γ`. -/
theorem tendsto_pwPressure_nhdsWithin_zero (τ v0 : ℝ) {γ : ℝ} (hγ : 0 < γ) (β : ℝ) :
    Tendsto (pwPressure τ v0 γ β) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have heq : pwPressure τ v0 γ β = fun ρ ↦ (v0 - ovEquilVel v0 γ β ρ) / (2 * τ) :=
    funext (pwPressure_def τ v0 γ β)
  rw [heq]
  simpa using ((tendsto_const_nhds (x := v0)).sub
    (tendsto_ovEquilVel_nhdsWithin_zero v0 hγ β)).div_const (2 * τ)

/-- Known convective flux `f_K([ρ, q]) = [q, q² / ρ]` shared by the Shallow Water and
Payne–Whitham systems. -/
def pwKnownFlux (u : Fin 2 → ℝ) : Fin 2 → ℝ := fun i ↦ if i = 0 then u 1 else (u 1) ^ 2 / u 0

theorem pwKnownFlux_def (u : Fin 2 → ℝ) :
    pwKnownFlux u = fun i ↦ if i = 0 then u 1 else (u 1) ^ 2 / u 0 := rfl
@[simp, grind =] theorem pwKnownFlux_apply (u : Fin 2 → ℝ) (i : Fin 2) :
    pwKnownFlux u i = if i = 0 then u 1 else (u 1) ^ 2 / u 0 := rfl

/-- Smoothness (`ContDiffAt ℝ n`) of `pwKnownFlux` on `pwDomain`. -/
theorem contDiffAt_pwKnownFlux {n : WithTop ℕ∞} {u : Fin 2 → ℝ} (hu : u ∈ pwDomain) :
    ContDiffAt ℝ n pwKnownFlux u := by
  have hu0 : u 0 ≠ 0 := ((mem_pwDomain u).mp hu).ne'
  refine contDiffAt_pi.mpr fun i ↦ ?_
  rcases finTwo_eq i with rfl | rfl
  · exact (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).contDiffAt
  · exact ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1 (n := n)).contDiffAt.pow 2).div
      (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0 (n := n)).contDiffAt hu0

/-- Exact Jacobian matrix of `pwKnownFlux` on `pwDomain`: `[[0, 1], [-q² / ρ², 2 * q / ρ]]`. -/
theorem jacobianMatrix_pwKnownFlux {u : Fin 2 → ℝ} (hu : u ∈ pwDomain) :
    jacobianMatrix pwKnownFlux u =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => 0
        | 0, 1 => 1
        | 1, 0 => -(u 1) ^ 2 / (u 0) ^ 2
        | 1, 1 => 2 * u 1 / u 0 := by
  have hu0 : u 0 ≠ 0 := ((mem_pwDomain u).mp hu).ne'
  have hdiff := (contDiffAt_pwKnownFlux (n := 1) hu).differentiableAt one_ne_zero
  ext i j
  rw [jacobianMatrix_apply_eq_deriv hdiff i j, Matrix.of_apply]
  rcases finTwo_eq i with rfl | rfl <;> rcases finTwo_eq j with rfl | rfl
  · simp
  · have hline : (fun τ : ℝ ↦ pwKnownFlux (u + τ • Pi.single 1 1) 0) = fun τ : ℝ ↦ u 1 + τ := by
      ext τ; simp
    rw [hline, (by simpa using (hasDerivAt_id (0 : ℝ)).const_add (u 1) :
      HasDerivAt (fun τ : ℝ ↦ u 1 + τ) 1 0).deriv]
  · have hline : (fun τ : ℝ ↦ pwKnownFlux (u + τ • Pi.single 0 1) 1) =
        fun τ : ℝ ↦ (u 1) ^ 2 / (u 0 + τ) := by ext τ; simp
    have hd : HasDerivAt (fun τ : ℝ ↦ (u 1) ^ 2 / (u 0 + τ))
        ((0 * (u 0 + 0) - (u 1) ^ 2 * 1) / (u 0 + 0) ^ 2) 0 := by
      simpa [id_eq] using (hasDerivAt_const (0 : ℝ) ((u 1) ^ 2)).fun_div
        ((hasDerivAt_id (0 : ℝ)).const_add (u 0)) (by simpa using hu0)
    rw [hline, hd.deriv]; simp
  · have hline : (fun τ : ℝ ↦ pwKnownFlux (u + τ • Pi.single 1 1) 1) =
        fun τ : ℝ ↦ (u 1 + τ) ^ 2 / u 0 := by ext τ; simp
    have hadd : HasDerivAt (fun τ : ℝ ↦ u 1 + τ) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (u 1)
    have hd : HasDerivAt (fun τ : ℝ ↦ (u 1 + τ) ^ 2 / u 0) (2 * u 1 / u 0) 0 := by
      convert (hadd.mul hadd).div_const (u 0) using 1
      · ext τ; simp only [Pi.mul_apply]; ring
      · ring
    rw [hline, hd.deriv]

/-- Full Payne–Whitham flux `f([ρ, q]) = [q, q² / ρ + P(ρ)]`. -/
def pwFlux (τ v0 γ β : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then u 1 else (u 1) ^ 2 / u 0 + pwPressure τ v0 γ β (u 0)

theorem pwFlux_def (τ v0 γ β : ℝ) (u : Fin 2 → ℝ) :
    pwFlux τ v0 γ β u =
      fun i ↦ if i = 0 then u 1 else (u 1) ^ 2 / u 0 + pwPressure τ v0 γ β (u 0) := rfl
@[simp, grind =] theorem pwFlux_apply (τ v0 γ β : ℝ) (u : Fin 2 → ℝ) (i : Fin 2) :
    pwFlux τ v0 γ β u i =
      if i = 0 then u 1 else (u 1) ^ 2 / u 0 + pwPressure τ v0 γ β (u 0) := rfl

/-- Identification `pwFlux τ v0 γ β = secantClosureFlux pwKnownFlux (pwPressure τ v0 γ β)`. -/
theorem pwFlux_eq_secantClosureFlux (τ v0 γ β : ℝ) :
    pwFlux τ v0 γ β = secantClosureFlux pwKnownFlux (pwPressure τ v0 γ β) := by
  ext u i; rcases finTwo_eq i with rfl | rfl <;> simp

/-- `ContDiffAt ℝ n` regularity of `pwFlux τ v0 γ β` on `pwDomain`. -/
theorem contDiffAt_pwFlux {τ v0 γ β : ℝ} {n : WithTop ℕ∞} {u : Fin 2 → ℝ} (hu : u ∈ pwDomain) :
    ContDiffAt ℝ n (pwFlux τ v0 γ β) u := by
  have hu0 : u 0 ≠ 0 := ((mem_pwDomain u).mp hu).ne'
  refine contDiffAt_pi.mpr fun i ↦ ?_
  rcases finTwo_eq i with rfl | rfl
  · exact (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).contDiffAt
  · have hconv : ContDiffAt ℝ n (fun x : Fin 2 → ℝ ↦ (x 1) ^ 2 / x 0) u :=
      ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1 (n := n)).contDiffAt.pow 2).div
        (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0 (n := n)).contDiffAt hu0
    have hpres : ContDiffAt ℝ n (fun x : Fin 2 → ℝ ↦ pwPressure τ v0 γ β (x 0)) u :=
      (contDiffAt_pwPressure hu0).comp u (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).contDiffAt
    simpa [pwFlux_def] using hconv.add hpres

/-- Exact Jacobian matrix of `pwFlux τ v0 γ β` on `pwDomain`:
`[[0, 1], [-q² / ρ² + V'(ρ⁻¹) / (2 * τ * ρ²), 2 * q / ρ]]`. -/
theorem jacobianMatrix_pwFlux {τ v0 γ β : ℝ} {u : Fin 2 → ℝ} (hu : u ∈ pwDomain) :
    jacobianMatrix (pwFlux τ v0 γ β) u =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => 0
        | 0, 1 => 1
        | 1, 0 => -(u 1) ^ 2 / (u 0) ^ 2 +
            deriv (ovHeadwayVel v0 γ β) (u 0)⁻¹ / (2 * τ * (u 0) ^ 2)
        | 1, 1 => 2 * u 1 / u 0 := by
  have hu0 : u 0 ≠ 0 := ((mem_pwDomain u).mp hu).ne'
  rw [pwFlux_eq_secantClosureFlux, jacobianMatrix_secantClosureFlux
    ((contDiffAt_pwKnownFlux (n := 1) hu).differentiableAt one_ne_zero)
    (hasDerivAt_pwPressure hu0).differentiableAt,
    jacobianMatrix_pwKnownFlux hu, deriv_pwPressure hu0]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- **Hyperbolicity of the Payne–Whitham flux**: for `0 < τ`, `0 < v0`, and `0 < γ`,
`pwFlux τ v0 γ β` is hyperbolic everywhere on `pwDomain`. -/
theorem isHyperbolicOn_pwFlux {τ v0 γ : ℝ} (hτ : 0 < τ) (hv0 : 0 < v0) (hγ : 0 < γ) (β : ℝ) :
    IsHyperbolicOn (pwFlux τ v0 γ β) pwDomain := by
  rw [isHyperbolicOn_iff]
  intro u hu
  have hu0 : 0 < u 0 := (mem_pwDomain u).mp hu
  refine isRealDiagonalizable_of_trace_sq_sub_four_det_pos ?_
  rw [jacobianMatrix_pwFlux hu, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Matrix.of_apply]
  have hdisc : (0 + 2 * u 1 / u 0) ^ 2 -
      4 * (0 * (2 * u 1 / u 0) -
        1 * (-(u 1) ^ 2 / (u 0) ^ 2 +
          deriv (ovHeadwayVel v0 γ β) (u 0)⁻¹ / (2 * τ * (u 0) ^ 2))) =
      4 * (deriv (ovHeadwayVel v0 γ β) (u 0)⁻¹ / (2 * τ * (u 0) ^ 2)) := by
    field_simp [hu0.ne']; ring
  rw [hdisc]
  exact mul_pos (by norm_num) (div_pos (deriv_ovHeadwayVel_pos hv0 hγ β (u 0)⁻¹) (by positivity))

/-- Payne–Whitham relaxation source term `s([ρ, q]) = [0, (ρ * V_e(ρ) - q) / τ]`. -/
def pwSource (τ v0 γ β : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then 0 else (u 0 * ovEquilVel v0 γ β (u 0) - u 1) / τ

theorem pwSource_def (τ v0 γ β : ℝ) (u : Fin 2 → ℝ) :
    pwSource τ v0 γ β u =
      fun i ↦ if i = 0 then 0 else (u 0 * ovEquilVel v0 γ β (u 0) - u 1) / τ := rfl
@[simp, grind =] theorem pwSource_apply (τ v0 γ β : ℝ) (u : Fin 2 → ℝ) (i : Fin 2) :
    pwSource τ v0 γ β u i = if i = 0 then 0 else (u 0 * ovEquilVel v0 γ β (u 0) - u 1) / τ := rfl

/-- Characterization of equilibrium states `pwSource τ v0 γ β u = 0` when `τ ≠ 0`. -/
theorem pwSource_eq_zero_iff {τ : ℝ} (hτ : τ ≠ 0) (v0 γ β : ℝ) (u : Fin 2 → ℝ) :
    pwSource τ v0 γ β u = 0 ↔ u 1 = u 0 * ovEquilVel v0 γ β (u 0) := by
  constructor
  · intro h; have h1 := congr_fun h 1
    simp only [pwSource_apply, one_ne_zero, ↓reduceIte, Pi.zero_apply, div_eq_zero_iff, hτ,
      or_false] at h1
    linarith
  · intro h; ext i; rcases finTwo_eq i with rfl | rfl <;> simp [h]

/-- Every constant equilibrium profile `[ρ, ρ * V_e(ρ)]` (`τ ≠ 0`) is a classical solution of the
non-homogeneous Payne–Whitham system `∂ₜ u + ∂ₓ (pwFlux u) = pwSource u`. -/
theorem isClassicalSystemSolution_pw_const {τ : ℝ} (hτ : τ ≠ 0) (v0 γ β ρ : ℝ) (I Ω : Set ℝ) :
    IsClassicalSystemSolution (pwFlux τ v0 γ β) (pwSource τ v0 γ β) I Ω
      (fun _ i ↦ if i = 0 then ρ else ρ * ovEquilVel v0 γ β ρ) := by
  refine isClassicalSystemSolution_const ?_ I Ω; rw [pwSource_eq_zero_iff hτ]; simp

end PWModel

/-! ### 2. PW Roe Matrix, Repaired Parameter-Vector Derivation, Limit, and Proposition C.4 -/

section PWRoe

/-- Roe-averaged equilibrium-velocity slope `\bar{V}`, extended continuously onto the diagonal
`ρl = ρr` via `-V'(ρl⁻¹) / (2 * τ * ρl²)`. -/
def pwVBar (τ v0 γ β ρl ρr : ℝ) : ℝ :=
  if ρl = ρr then -deriv (ovHeadwayVel v0 γ β) ρl⁻¹ / (2 * τ * ρl ^ 2)
  else (ovHeadwayVel v0 γ β ρl⁻¹ - ovHeadwayVel v0 γ β ρr⁻¹) / (2 * τ * (ρl - ρr))

theorem pwVBar_def (τ v0 γ β ρl ρr : ℝ) : pwVBar τ v0 γ β ρl ρr = if ρl = ρr then
    -deriv (ovHeadwayVel v0 γ β) ρl⁻¹ / (2 * τ * ρl ^ 2) else
    (ovHeadwayVel v0 γ β ρl⁻¹ - ovHeadwayVel v0 γ β ρr⁻¹) / (2 * τ * (ρl - ρr)) := rfl
@[simp, grind =] theorem pwVBar_apply (τ v0 γ β ρl ρr : ℝ) : pwVBar τ v0 γ β ρl ρr =
    if ρl = ρr then -deriv (ovHeadwayVel v0 γ β) ρl⁻¹ / (2 * τ * ρl ^ 2) else
    (ovHeadwayVel v0 γ β ρl⁻¹ - ovHeadwayVel v0 γ β ρr⁻¹) / (2 * τ * (ρl - ρr)) := rfl

/-- Diagonal evaluation of `pwVBar`. -/
theorem pwVBar_self (τ v0 γ β ρ : ℝ) :
    pwVBar τ v0 γ β ρ ρ = -deriv (ovHeadwayVel v0 γ β) ρ⁻¹ / (2 * τ * ρ ^ 2) := by simp

/-- Off-diagonal evaluation of `pwVBar`. -/
theorem pwVBar_of_ne (τ v0 γ β : ℝ) {ρl ρr : ℝ} (h : ρl ≠ ρr) : pwVBar τ v0 γ β ρl ρr =
    (ovHeadwayVel v0 γ β ρl⁻¹ - ovHeadwayVel v0 γ β ρr⁻¹) / (2 * τ * (ρl - ρr)) := by simp [h]

/-- Exact identification `pwVBar τ v0 γ β ρl ρr = -secantSlope (pwPressure τ v0 γ β) ρl ρr` for
`ρl ≠ 0` and `ρr ≠ 0`. -/
theorem pwVBar_eq_neg_secantSlope {τ v0 γ β ρl ρr : ℝ} (hρl : ρl ≠ 0) (hρr : ρr ≠ 0) :
    pwVBar τ v0 γ β ρl ρr = -secantSlope (pwPressure τ v0 γ β) ρl ρr := by
  by_cases h : ρl = ρr
  · subst h; rw [pwVBar_self, secantSlope_self, deriv_pwPressure hρl, neg_div]
  · rw [pwVBar_of_ne τ v0 γ β h, secantSlope_of_ne h]; simp only [pwPressure_def, ovEquilVel_def]
    by_cases hτ : τ = 0
    · subst hτ; simp
    · field_simp [hτ, sub_ne_zero.mpr h, sub_ne_zero.mpr (Ne.symm h)]; ring

/-- Strict negativity of `pwVBar τ v0 γ β ρl ρr` for `0 < τ`, `0 < v0`, `0 < γ`, `0 < ρl`,
and `0 < ρr`. -/
theorem pwVBar_neg {τ v0 γ ρl ρr : ℝ} (hτ : 0 < τ) (hv0 : 0 < v0) (hγ : 0 < γ)
    (hρl : 0 < ρl) (hρr : 0 < ρr) (β : ℝ) : pwVBar τ v0 γ β ρl ρr < 0 := by
  by_cases h : ρl = ρr
  · subst h; rw [pwVBar_self]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (deriv_ovHeadwayVel_pos hv0 hγ β ρl⁻¹))
      (by positivity)
  · rw [pwVBar_of_ne τ v0 γ β h]; rcases lt_or_gt_of_ne h with hlt | hgt
    · exact div_neg_of_pos_of_neg (sub_pos.mpr (strictMono_ovHeadwayVel hv0 hγ β
        (inv_strictAnti₀ hρl hlt))) (mul_neg_of_pos_of_neg (by positivity) (by linarith))
    · exact div_neg_of_neg_of_pos (sub_neg.mpr (strictMono_ovHeadwayVel hv0 hγ β
        (inv_strictAnti₀ hρr hgt))) (mul_pos (by positivity) (by linarith))

/-- Hyperbolic-tangent difference identity: for `ρl ≠ ρr`,
`-4 * pwVBar = 2 * v0 * (tanh(β - γ * ρr⁻¹) - tanh(β - γ * ρl⁻¹))` divided by
`τ * (1 + tanh β) * (ρr - ρl)`. -/
theorem pwVBar_eq_tanh_diff (τ v0 γ β : ℝ) {ρl ρr : ℝ} (hneq : ρl ≠ ρr) :
    -4 * pwVBar τ v0 γ β ρl ρr = 2 * v0 * (Real.tanh (β - γ * ρr⁻¹) -
      Real.tanh (β - γ * ρl⁻¹)) / (τ * (1 + Real.tanh β) * (ρr - ρl)) := by
  rw [pwVBar_of_ne τ v0 γ β hneq, ovHeadwayVel_def, ovHeadwayVel_def,
    show γ * ρl⁻¹ - β = -(β - γ * ρl⁻¹) by ring, Real.tanh_neg,
    show γ * ρr⁻¹ - β = -(β - γ * ρr⁻¹) by ring, Real.tanh_neg]
  by_cases hτ : τ = 0
  · subst hτ; simp
  · field_simp [hτ, (one_add_tanh_pos β).ne', sub_ne_zero.mpr hneq, sub_ne_zero.mpr hneq.symm]
    ring

/-- **Diagonal Limit of `pwVBar`**: for `0 < τ` and `0 < ρHat`,
`pwVBar τ v0 γ β p.1 p.2 → -deriv (ovHeadwayVel v0 γ β) ρHat⁻¹ / (2 * τ * ρHat ^ 2)` as
`(p.1, p.2) → (ρHat, ρHat)` within `Set.Ioi 0 ×ˢ Set.Ioi 0`. -/
theorem tendsto_pwVBar (τ v0 γ β : ℝ) {ρHat : ℝ} (hτ : 0 < τ) (hρHat : 0 < ρHat) :
    Tendsto (fun p : ℝ × ℝ ↦ pwVBar τ v0 γ β p.1 p.2)
      (nhdsWithin (ρHat, ρHat) (Set.Ioi 0 ×ˢ Set.Ioi 0))
      (nhds (-deriv (ovHeadwayVel v0 γ β) ρHat⁻¹ / (2 * τ * ρHat ^ 2))) := by
  have hsec := (tendsto_secantSlope (contDiffAt_pwPressure (τ := τ) (v0 := v0) (γ := γ) (β := β)
    (n := 1) hρHat.ne')).neg.mono_left (nhdsWithin_le_nhds :
      nhdsWithin (ρHat, ρHat) (Set.Ioi 0 ×ˢ Set.Ioi 0) ≤ nhds (ρHat, ρHat))
  have hlim : -deriv (pwPressure τ v0 γ β) ρHat =
      -deriv (ovHeadwayVel v0 γ β) ρHat⁻¹ / (2 * τ * ρHat ^ 2) := by
    rw [deriv_pwPressure hρHat.ne']; field_simp [hτ.ne', hρHat.ne']
  rw [hlim] at hsec
  refine hsec.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact (pwVBar_eq_neg_secantSlope hp.1.ne' hp.2.ne').symm

/-- Roe-averaged density `pwRoeRhoBar ql qr = (ql 0 + qr 0) / 2`. -/
def pwRoeRhoBar (ql qr : Fin 2 → ℝ) : ℝ := (ql 0 + qr 0) / 2

theorem pwRoeRhoBar_def (ql qr : Fin 2 → ℝ) : pwRoeRhoBar ql qr = (ql 0 + qr 0) / 2 := rfl
@[simp, grind =] theorem pwRoeRhoBar_apply (ql qr : Fin 2 → ℝ) :
    pwRoeRhoBar ql qr = (ql 0 + qr 0) / 2 := rfl

/-- Positivity of `pwRoeRhoBar ql qr` on `pwDomain`. -/
theorem pwRoeRhoBar_pos {ql qr : Fin 2 → ℝ} (hql : ql ∈ pwDomain) (hqr : qr ∈ pwDomain) :
    0 < pwRoeRhoBar ql qr := half_pos (add_pos hql hqr)

/-- Roe-averaged momentum
`pwRoeQBar ql qr = pwRoeRhoBar ql qr * (ql 1 / √(ql 0) + qr 1 / √(qr 0)) / (√(ql 0) + √(qr 0))`. -/
def pwRoeQBar (ql qr : Fin 2 → ℝ) : ℝ :=
  pwRoeRhoBar ql qr * (ql 1 / Real.sqrt (ql 0) + qr 1 / Real.sqrt (qr 0)) /
    (Real.sqrt (ql 0) + Real.sqrt (qr 0))

theorem pwRoeQBar_def (ql qr : Fin 2 → ℝ) :
    pwRoeQBar ql qr = pwRoeRhoBar ql qr * (ql 1 / Real.sqrt (ql 0) + qr 1 / Real.sqrt (qr 0)) /
      (Real.sqrt (ql 0) + Real.sqrt (qr 0)) := rfl
@[simp, grind =] theorem pwRoeQBar_apply (ql qr : Fin 2 → ℝ) :
    pwRoeQBar ql qr = pwRoeRhoBar ql qr * (ql 1 / Real.sqrt (ql 0) + qr 1 / Real.sqrt (qr 0)) /
      (Real.sqrt (ql 0) + Real.sqrt (qr 0)) := rfl

/-- Combined Payne–Whitham Roe-averaged state `[pwRoeRhoBar ql qr, pwRoeQBar ql qr]`. -/
def pwRoeAvg (ql qr : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then pwRoeRhoBar ql qr else pwRoeQBar ql qr

theorem pwRoeAvg_def (ql qr : Fin 2 → ℝ) :
    pwRoeAvg ql qr = fun i ↦ if i = 0 then pwRoeRhoBar ql qr else pwRoeQBar ql qr := rfl
@[simp, grind =] theorem pwRoeAvg_apply (ql qr : Fin 2 → ℝ) (i : Fin 2) :
    pwRoeAvg ql qr i = if i = 0 then pwRoeRhoBar ql qr else pwRoeQBar ql qr := rfl

/-- Membership of `pwRoeAvg ql qr` in `pwDomain` whenever `ql, qr ∈ pwDomain`. -/
theorem pwRoeAvg_mem {ql qr : Fin 2 → ℝ} (hql : ql ∈ pwDomain) (hqr : qr ∈ pwDomain) :
    pwRoeAvg ql qr ∈ pwDomain := by simpa [pwRoeAvg_def] using pwRoeRhoBar_pos hql hqr

/-- Diagonal idempotence of `pwRoeAvg` on `pwDomain`. -/
theorem pwRoeAvg_self {q : Fin 2 → ℝ} (hq : q ∈ pwDomain) : pwRoeAvg q q = q := by
  ext i; rcases finTwo_eq i with rfl | rfl
  · simp
  · have hsq_pos : 0 < Real.sqrt (q 0) := Real.sqrt_pos.mpr hq
    simp only [pwRoeAvg_def, one_ne_zero, ↓reduceIte, pwRoeQBar_def, pwRoeRhoBar_def]
    field_simp [hsq_pos.ne']
    rw [Real.sq_sqrt hq.le]; ring

/-- Diagonal convergence of `pwRoeAvg` at any `qHat ∈ pwDomain`. -/
theorem tendsto_pwRoeAvg {qHat : Fin 2 → ℝ} (hq : qHat ∈ pwDomain) :
    Tendsto (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ pwRoeAvg p.1 p.2)
      (nhdsWithin (qHat, qHat) (pwDomain ×ˢ pwDomain)) (nhds qHat) := by
  have hsq_pos : 0 < Real.sqrt (qHat 0) := Real.sqrt_pos.mpr hq
  have hden_ne : Real.sqrt (qHat 0) + Real.sqrt (qHat 0) ≠ 0 := (add_pos hsq_pos hsq_pos).ne'
  have hcont : ContinuousAt (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ pwRoeAvg p.1 p.2)
      (qHat, qHat) := by
    refine continuousAt_pi.mpr fun i ↦ ?_
    have hc0 : Continuous (fun u : Fin 2 → ℝ ↦ u 0) := continuous_apply 0
    have hc1 : Continuous (fun u : Fin 2 → ℝ ↦ u 1) := continuous_apply 1
    rcases finTwo_eq i with rfl | rfl
    · simp only [pwRoeAvg_apply, ↓reduceIte, pwRoeRhoBar_apply]
      exact (((hc0.comp continuous_fst).add (hc0.comp continuous_snd)).div_const 2).continuousAt
    · simp only [pwRoeAvg_apply, one_ne_zero, ↓reduceIte, pwRoeQBar_apply, pwRoeRhoBar_apply]
      have h0 : ContinuousAt (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ (p.1 0 + p.2 0) / 2)
          (qHat, qHat) :=
        (((hc0.comp continuous_fst).add (hc0.comp continuous_snd)).div_const 2).continuousAt
      have h1 : ContinuousAt (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.1 1 / Real.sqrt (p.1 0))
          (qHat, qHat) := (hc1.comp continuous_fst).continuousAt.div
        (hc0.comp continuous_fst).continuousAt.sqrt hsq_pos.ne'
      have h2 : ContinuousAt (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.2 1 / Real.sqrt (p.2 0))
          (qHat, qHat) := (hc1.comp continuous_snd).continuousAt.div
        (hc0.comp continuous_snd).continuousAt.sqrt hsq_pos.ne'
      have h3 : ContinuousAt
          (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ Real.sqrt (p.1 0) + Real.sqrt (p.2 0))
          (qHat, qHat) :=
        (hc0.comp continuous_fst).continuousAt.sqrt.add
          (hc0.comp continuous_snd).continuousAt.sqrt
      exact (h0.mul (h1.add h2)).div h3 hden_ne
  simpa [pwRoeAvg_self hq] using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Payne–Whitham Roe linearized matrix:
`[[0, 1], [-qBar² / ρBar² - VBar, 2 * qBar / ρBar]]`. -/
def pwRoeMatrix (τ v0 γ β : ℝ) (ql qr : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => -(pwRoeQBar ql qr) ^ 2 / (pwRoeRhoBar ql qr) ^ 2 - pwVBar τ v0 γ β (ql 0) (qr 0)
    | 1, 1 => 2 * pwRoeQBar ql qr / pwRoeRhoBar ql qr

theorem pwRoeMatrix_def (τ v0 γ β : ℝ) (ql qr : Fin 2 → ℝ) :
    pwRoeMatrix τ v0 γ β ql qr =
      Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => 0
        | 0, 1 => 1
        | 1, 0 => -(pwRoeQBar ql qr) ^ 2 / (pwRoeRhoBar ql qr) ^ 2 - pwVBar τ v0 γ β (ql 0) (qr 0)
        | 1, 1 => 2 * pwRoeQBar ql qr / pwRoeRhoBar ql qr := rfl
@[simp, grind =] theorem pwRoeMatrix_apply (τ v0 γ β : ℝ) (ql qr : Fin 2 → ℝ) (i j : Fin 2) :
    pwRoeMatrix τ v0 γ β ql qr i j = match i, j with
      | 0, 0 => 0
      | 0, 1 => 1
      | 1, 0 => -(pwRoeQBar ql qr) ^ 2 / (pwRoeRhoBar ql qr) ^ 2 - pwVBar τ v0 γ β (ql 0) (qr 0)
      | 1, 1 => 2 * pwRoeQBar ql qr / pwRoeRhoBar ql qr := rfl

/-- Identification of `pwRoeMatrix` with `secantClosureRoeMatrix pwKnownFlux (pwPressure ...)`
evaluated at `pwRoeAvg ql qr` on `pwDomain`. -/
theorem pwRoeMatrix_eq_secantClosureRoeMatrix {τ v0 γ β : ℝ} {ql qr : Fin 2 → ℝ}
    (hql : ql ∈ pwDomain) (hqr : qr ∈ pwDomain) :
    pwRoeMatrix τ v0 γ β ql qr =
      secantClosureRoeMatrix pwKnownFlux (pwPressure τ v0 γ β) (pwRoeAvg ql qr) ql qr := by
  have hql0 : ql 0 ≠ 0 := ((mem_pwDomain ql).mp hql).ne'
  have hqr0 : qr 0 ≠ 0 := ((mem_pwDomain qr).mp hqr).ne'
  rw [secantClosureRoeMatrix_def, jacobianMatrix_pwKnownFlux (pwRoeAvg_mem hql hqr)]
  ext i j
  rcases finTwo_eq i with rfl | rfl <;> rcases finTwo_eq j with rfl | rfl
  · simp [pwRoeMatrix_apply]
  · simp [pwRoeMatrix_apply]
  · simp only [pwRoeMatrix_apply, Matrix.add_apply, Matrix.of_apply, pwRoeAvg_apply,
      ↓reduceIte, one_ne_zero]
    rw [pwVBar_eq_neg_secantSlope hql0 hqr0]; simp
  · simp [pwRoeMatrix_apply, pwRoeAvg_apply]

private lemma pwConvective_roe_id (ql0 qr0 a b ql1 qr1 : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a + b ≠ 0) (hsum : a ^ 2 + b ^ 2 ≠ 0) (ha2 : a ^ 2 = ql0) (hb2 : b ^ 2 = qr0) :
    -((a ^ 2 + b ^ 2) / 2 * (ql1 / a + qr1 / b) / (a + b)) ^ 2 / ((a ^ 2 + b ^ 2) / 2) ^ 2 *
        (qr0 - ql0) +
      2 * ((a ^ 2 + b ^ 2) / 2 * (ql1 / a + qr1 / b) / (a + b)) / ((a ^ 2 + b ^ 2) / 2) *
        (qr1 - ql1) = qr1 ^ 2 / qr0 - ql1 ^ 2 / ql0 := by
  subst ql0 qr0; field_simp [ha, hb, hab, hsum]; ring

/-- Known-flux Rankine–Hugoniot condition for `pwKnownFlux` at `pwRoeAvg ql qr` on `pwDomain`. -/
theorem satisfiesKnownRoeCond_pwKnownFlux {ql qr : Fin 2 → ℝ}
    (hql : ql ∈ pwDomain) (hqr : qr ∈ pwDomain) :
    SatisfiesKnownRoeCond pwKnownFlux (pwRoeAvg ql qr) ql qr := by
  rw [satisfiesKnownRoeCond_iff, jacobianMatrix_pwKnownFlux (pwRoeAvg_mem hql hqr)]
  ext i
  rcases finTwo_eq i with rfl | rfl
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Pi.sub_apply,
      pwKnownFlux_apply, one_ne_zero, ↓reduceIte, pwRoeAvg_def, pwRoeRhoBar_def, pwRoeQBar_def]
    have ha_pos : 0 < Real.sqrt (ql 0) := Real.sqrt_pos.mpr hql
    have hb_pos : 0 < Real.sqrt (qr 0) := Real.sqrt_pos.mpr hqr
    have ha2 : Real.sqrt (ql 0) ^ 2 = ql 0 := Real.sq_sqrt hql.le
    have hb2 : Real.sqrt (qr 0) ^ 2 = qr 0 := Real.sq_sqrt hqr.le
    simpa [ha2, hb2] using pwConvective_roe_id (ql 0) (qr 0) (Real.sqrt (ql 0)) (Real.sqrt (qr 0))
      (ql 1) (qr 1) ha_pos.ne' hb_pos.ne' (add_pos ha_pos hb_pos).ne'
      (add_pos (pow_pos ha_pos 2) (pow_pos hb_pos 2)).ne' ha2 hb2

/-! #### Repaired Parameter-Vector Derivation (`\label{eq:Proe2}`) -/

/-- Exact repaired Jacobian matrix of `pwFlux τ v0 γ β ∘ quadParamInverse` for `z 0 ≠ 0`:
`(2, 2)` entry is `2 * z 1` (not `2 * z 0`) and `(2, 1)` entry is
`V'((z 0)⁻¹ ^ 2) / (τ * (z 0) ^ 3)`. -/
theorem jacobianMatrix_pwFlux_comp_quadParamInverse (τ v0 γ β : ℝ) {z : Fin 2 → ℝ}
    (hz : z 0 ≠ 0) :
    jacobianMatrix (pwFlux τ v0 γ β ∘ quadParamInverse) z =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => z 1
        | 0, 1 => z 0
        | 1, 0 => deriv (ovHeadwayVel v0 γ β) ((z 0)⁻¹ ^ 2) / (τ * (z 0) ^ 3)
        | 1, 1 => 2 * z 1 := by
  have hu : quadParamInverse z ∈ pwDomain := by
    rw [mem_pwDomain, quadParamInverse_zero]; exact sq_pos_of_ne_zero hz
  have hf : DifferentiableAt ℝ (pwFlux τ v0 γ β) (quadParamInverse z) :=
    (contDiffAt_pwFlux (n := 1) hu).differentiableAt one_ne_zero
  have hq : DifferentiableAt ℝ quadParamInverse z :=
    (contDiffAt_quadParamInverse 1 z).differentiableAt one_ne_zero
  rw [jacobianMatrix_comp hf hq, jacobianMatrix_pwFlux hu, jacobianMatrix_quadParamInverse z]
  ext i j
  rcases finTwo_eq i with rfl | rfl <;> rcases finTwo_eq j with rfl | rfl <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, quadParamInverse_apply,
      ↓reduceIte, one_ne_zero]
  · ring
  · ring
  · rw [inv_pow]
    by_cases hτ : τ = 0
    · subst hτ; simp; field_simp [hz]; ring
    · field_simp [hτ, hz]; ring
  · field_simp [hz]; ring

/-- Repaired exact line integral of the `(2, 1)` entry of `∂_z (pwFlux ∘ quadParamInverse)` along
`z(ξ) = zl + ξ (zr - zl)` when `0 < zl 0`, `0 < zr 0`, and `zl 0 ≠ zr 0`. -/
theorem integral_pwParam_flux_entry10 (τ v0 γ β : ℝ) {zl zr : Fin 2 → ℝ}
    (hzl : 0 < zl 0) (hzr : 0 < zr 0) (hne : zl 0 ≠ zr 0) :
    ∫ ξ in (0 : ℝ)..1,
      deriv (ovHeadwayVel v0 γ β) ((zl 0 + ξ * (zr 0 - zl 0))⁻¹ ^ 2) /
        (τ * (zl 0 + ξ * (zr 0 - zl 0)) ^ 3) =
      -(ovHeadwayVel v0 γ β ((zr 0)⁻¹ ^ 2) - ovHeadwayVel v0 γ β ((zl 0)⁻¹ ^ 2)) /
        (2 * τ * (zr 0 - zl 0)) := by
  by_cases hτ : τ = 0
  · subst hτ; simp
  · have hd : zr 0 - zl 0 ≠ 0 := sub_ne_zero.mpr hne.symm
    let g : ℝ → ℝ := fun ξ ↦ zl 0 + ξ * (zr 0 - zl 0)
    let F : ℝ → ℝ := fun ξ ↦ -ovHeadwayVel v0 γ β ((g ξ)⁻¹ ^ 2) / (2 * τ * (zr 0 - zl 0))
    have hg_pos : ∀ ξ ∈ Set.uIcc (0 : ℝ) 1, 0 < g ξ := fun ξ hξ ↦
      affine_pos_of_pos hzl hzr (by rwa [Set.uIcc_of_le zero_le_one] at hξ)
    have hderiv : ∀ ξ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (deriv (ovHeadwayVel v0 γ β) ((g ξ)⁻¹ ^ 2) / (τ * g ξ ^ 3)) ξ := by
      intro ξ hξ
      have hg0 : g ξ ≠ 0 := (hg_pos ξ hξ).ne'
      have hg_d : HasDerivAt g (zr 0 - zl 0) ξ := by
        simpa [g] using ((hasDerivAt_id ξ).mul_const (zr 0 - zl 0)).const_add (zl 0)
      have hinv_d : HasDerivAt (fun t : ℝ ↦ (g t)⁻¹) (-(zr 0 - zl 0) / g ξ ^ 2) ξ := hg_d.inv hg0
      have hsq_d : HasDerivAt (fun t : ℝ ↦ (g t)⁻¹ ^ 2)
          (2 * (g ξ)⁻¹ * (-(zr 0 - zl 0) / g ξ ^ 2)) ξ := by
        convert hinv_d.mul hinv_d using 1
        · ext t; simp only [Pi.mul_apply]; ring
        · ring
      have hV_d : HasDerivAt (ovHeadwayVel v0 γ β)
          (deriv (ovHeadwayVel v0 γ β) ((g ξ)⁻¹ ^ 2)) ((g ξ)⁻¹ ^ 2) := by
        rw [deriv_ovHeadwayVel]; exact hasDerivAt_ovHeadwayVel v0 γ β ((g ξ)⁻¹ ^ 2)
      have hF_d : HasDerivAt F (-(deriv (ovHeadwayVel v0 γ β) ((g ξ)⁻¹ ^ 2) *
          (2 * (g ξ)⁻¹ * (-(zr 0 - zl 0) / g ξ ^ 2))) / (2 * τ * (zr 0 - zl 0))) ξ := by
        simpa only [F, Function.comp_def, Pi.neg_apply, Pi.div_apply] using
          ((hV_d.comp ξ hsq_d).neg.div_const (2 * τ * (zr 0 - zl 0)))
      convert hF_d using 1
      field_simp [hτ, hd, hg0]
    have hint : IntervalIntegrable
        (fun ξ ↦ deriv (ovHeadwayVel v0 γ β) ((g ξ)⁻¹ ^ 2) / (τ * g ξ ^ 3))
        MeasureTheory.volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      have hcont_V' : Continuous (deriv (ovHeadwayVel v0 γ β)) := by
        have heq : deriv (ovHeadwayVel v0 γ β) =
            fun s ↦ v0 * γ / ((1 + Real.tanh β) * Real.cosh (γ * s - β) ^ 2) :=
          funext (deriv_ovHeadwayVel v0 γ β)
        rw [heq]
        exact continuous_const.div (continuous_const.mul ((Real.continuous_cosh.comp
          ((continuous_const.mul continuous_id).sub continuous_const)).pow 2))
          fun s ↦ mul_ne_zero (one_add_tanh_pos β).ne' (pow_ne_zero 2 (Real.cosh_pos _).ne')
      have hg_cont : Continuous g := continuous_const.add (continuous_id.mul continuous_const)
      have hinv_cont : ContinuousOn (fun ξ ↦ (g ξ)⁻¹ ^ 2) (Icc 0 1) :=
        (hg_cont.continuousOn.inv₀ fun ξ hξ ↦ (hg_pos ξ (by simpa [Set.uIcc_of_le zero_le_one]
          using hξ)).ne').pow 2
      exact (hcont_V'.comp_continuousOn hinv_cont).div
        (continuous_const.mul (hg_cont.pow 3)).continuousOn
        fun ξ hξ ↦ mul_ne_zero hτ
          (pow_ne_zero 3 (hg_pos ξ (by simpa [Set.uIcc_of_le zero_le_one] using hξ)).ne')
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [F, g]
    rw [show zl 0 + (1 : ℝ) * (zr 0 - zl 0) = zr 0 by ring,
      show zl 0 + (0 : ℝ) * (zr 0 - zl 0) = zl 0 by ring]
    ring

private lemma integral_affine_unit_pw (a b : ℝ) :
    ∫ ξ in (0 : ℝ)..1, (a + ξ * (b - a)) = (a + b) / 2 := by
  let F : ℝ → ℝ := fun ξ ↦ a * ξ + (b - a) * (ξ ^ 2 / 2)
  have hderiv : ∀ ξ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (a + ξ * (b - a)) ξ := fun ξ _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ a * t) (a * 1) ξ := by
      simpa using (hasDerivAt_id ξ).const_mul a
    have h2 : HasDerivAt (fun t : ℝ ↦ (b - a) * (t ^ 2 / 2)) ((b - a) * (2 * ξ / 2)) ξ := by
      convert (((hasDerivAt_id ξ).mul (hasDerivAt_id ξ)).div_const 2).const_mul (b - a) using 1
      · ext t; simp only [Pi.mul_apply, id_eq]; ring
      · simp only [id_eq]; ring
    convert h1.fun_add h2 using 1
    ring
  have hint : IntervalIntegrable (fun ξ : ℝ ↦ a + ξ * (b - a)) MeasureTheory.volume 0 1 :=
    (continuous_const.add (continuous_id.mul continuous_const)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]; ring

/-- Exact closed-form evaluation of `roeParamC (pwFlux τ v0 γ β) quadParamInverse zl zr` when
`0 < zl 0` and `0 < zr 0`. -/
theorem roeParamC_pwFlux (τ v0 γ β : ℝ) {zl zr : Fin 2 → ℝ} (hzl : 0 < zl 0) (hzr : 0 < zr 0) :
    roeParamC (pwFlux τ v0 γ β) quadParamInverse zl zr =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => (zl 1 + zr 1) / 2
        | 0, 1 => (zl 0 + zr 0) / 2
        | 1, 0 => -pwVBar τ v0 γ β ((zl 0) ^ 2) ((zr 0) ^ 2) * (zl 0 + zr 0)
        | 1, 1 => zl 1 + zr 1 := by
  ext i j
  rw [roeParamC_def, lineAvgJacobian_def, Matrix.of_apply, Matrix.of_apply]
  have hseg : EqOn
      (fun ξ ↦ jacobianMatrix (pwFlux τ v0 γ β ∘ quadParamInverse) (zl + ξ • (zr - zl)) i j)
      (fun ξ ↦ match i, j with
        | 0, 0 => zl 1 + ξ * (zr 1 - zl 1)
        | 0, 1 => zl 0 + ξ * (zr 0 - zl 0)
        | 1, 0 => deriv (ovHeadwayVel v0 γ β) ((zl 0 + ξ * (zr 0 - zl 0))⁻¹ ^ 2) /
            (τ * (zl 0 + ξ * (zr 0 - zl 0)) ^ 3)
        | 1, 1 => 2 * (zl 1 + ξ * (zr 1 - zl 1))) (Set.uIcc 0 1) := by
    intro ξ hξ; rw [Set.uIcc_of_le zero_le_one] at hξ; dsimp only
    rw [jacobianMatrix_pwFlux_comp_quadParamInverse τ v0 γ β (affine_pos_of_pos hzl hzr hξ).ne']
    fin_cases i <;> fin_cases j <;> simp
  rw [intervalIntegral.integral_congr hseg]
  fin_cases i <;> fin_cases j
  · exact integral_affine_unit_pw (zl 1) (zr 1)
  · exact integral_affine_unit_pw (zl 0) (zr 0)
  · by_cases heq : zl 0 = zr 0
    · have hconst : (fun ξ : ℝ ↦ deriv (ovHeadwayVel v0 γ β) ((zl 0 + ξ * (zr 0 - zl 0))⁻¹ ^ 2) /
          (τ * (zl 0 + ξ * (zr 0 - zl 0)) ^ 3)) =
          fun _ ↦ deriv (ovHeadwayVel v0 γ β) ((zl 0)⁻¹ ^ 2) / (τ * (zl 0) ^ 3) := by
        ext ξ; simp [heq]
      rw [hconst, intervalIntegral.integral_const, sub_zero, one_smul, ← heq, pwVBar_self, inv_pow]
      by_cases hτ : τ = 0
      · subst hτ; simp
      · field_simp [hτ, hzl.ne']; ring
    · rw [integral_pwParam_flux_entry10 τ v0 γ β hzl hzr heq]
      have hsq_ne : (zl 0) ^ 2 ≠ (zr 0) ^ 2 := fun hsq ↦ heq ((sq_eq_sq₀ hzl.le hzr.le).mp hsq)
      rw [pwVBar_of_ne τ v0 γ β hsq_ne, inv_pow, inv_pow]
      by_cases hτ : τ = 0
      · subst hτ; simp
      · field_simp [hτ, sub_ne_zero.mpr (Ne.symm heq), sub_ne_zero.mpr hsq_ne]; ring
  · rw [intervalIntegral.integral_const_mul, integral_affine_unit_pw]; ring

/-- **Exact Roe Parameter-Vector Equality**: for all `ql, qr ∈ pwDomain`, the parameter-vector
Roe matrix `roeParamMatrix (pwFlux τ v0 γ β) quadParamInverse quadStateParam ql qr` coincides
identically with `pwRoeMatrix τ v0 γ β ql qr`. -/
theorem roeParamMatrix_pwFlux_eq_pwRoeMatrix (τ v0 γ β : ℝ) {ql qr : Fin 2 → ℝ}
    (hql : ql ∈ pwDomain) (hqr : qr ∈ pwDomain) :
    roeParamMatrix (pwFlux τ v0 γ β) quadParamInverse quadStateParam ql qr =
      pwRoeMatrix τ v0 γ β ql qr := by
  have hql_pos : 0 < ql 0 := (mem_pwDomain ql).mp hql
  have hqr_pos : 0 < qr 0 := (mem_pwDomain qr).mp hqr
  have hzl : 0 < quadStateParam ql 0 := quadStateParam_zero_pos hql_pos
  have hzr : 0 < quadStateParam qr 0 := quadStateParam_zero_pos hqr_pos
  have hsum_ne : quadStateParam ql 0 + quadStateParam qr 0 ≠ 0 := (add_pos hzl hzr).ne'
  rw [roeParamMatrix_def, roeParamC_pwFlux τ v0 γ β hzl hzr,
    inv_roeParamB_quadParamInverse hsum_ne]
  have hzl_sq : quadStateParam ql 0 ^ 2 = ql 0 := by
    rw [quadStateParam_zero, Real.sq_sqrt hql_pos.le]
  have hzr_sq : quadStateParam qr 0 ^ 2 = qr 0 := by
    rw [quadStateParam_zero, Real.sq_sqrt hqr_pos.le]
  have hratio : (quadStateParam ql 1 + quadStateParam qr 1) /
      (quadStateParam ql 0 + quadStateParam qr 0) =
      pwRoeQBar ql qr / pwRoeRhoBar ql qr := by
    simp only [pwRoeQBar_def, pwRoeRhoBar_def, quadStateParam_one, quadStateParam_zero]
    have hsum_q : ql 0 + qr 0 ≠ 0 := (add_pos hql_pos hqr_pos).ne'
    have hρ : (ql 0 + qr 0) / 2 ≠ 0 := (half_pos (add_pos hql_pos hqr_pos)).ne'
    have hsq : Real.sqrt (ql 0) + Real.sqrt (qr 0) ≠ 0 :=
      (add_pos (Real.sqrt_pos.mpr hql_pos) (Real.sqrt_pos.mpr hqr_pos)).ne'
    field_simp [hsum_q, hρ, hsq]
  ext i j
  rcases finTwo_eq i with rfl | rfl <;> rcases finTwo_eq j with rfl | rfl <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, pwRoeMatrix_apply]
  · field_simp [hsum_ne]; ring
  · field_simp [hsum_ne]; ring
  · rw [hzl_sq, hzr_sq]
    have hq_sq : (quadStateParam ql 1 + quadStateParam qr 1) ^ 2 /
        (quadStateParam ql 0 + quadStateParam qr 0) ^ 2 =
        (pwRoeQBar ql qr) ^ 2 / (pwRoeRhoBar ql qr) ^ 2 := by
      rw [← div_pow, ← div_pow, hratio]
    have hneg : -(pwRoeQBar ql qr) ^ 2 / (pwRoeRhoBar ql qr) ^ 2 =
        -((pwRoeQBar ql qr) ^ 2 / (pwRoeRhoBar ql qr) ^ 2) := by ring
    rw [hneg, ← hq_sq]
    field_simp [hsum_ne]; ring
  · have h1 : (quadStateParam ql 1 + quadStateParam qr 1) *
        (2 / (quadStateParam ql 0 + quadStateParam qr 0)) =
        2 * ((quadStateParam ql 1 + quadStateParam qr 1) /
          (quadStateParam ql 0 + quadStateParam qr 0)) := by ring
    rw [mul_zero, zero_add, h1, hratio]; ring

/-! #### Proposition C.4 (`\label{app:RoePayne}`) and Eigenstructure (`\label{eq:PayneEv}`) -/

/-- Exact discriminant `Tr(A)^2 - 4 Det(A) = -4 * pwVBar` for `pwRoeMatrix`. -/
theorem trace_sq_sub_four_det_pwRoeMatrix (τ v0 γ β : ℝ) (ql qr : Fin 2 → ℝ) :
    (pwRoeMatrix τ v0 γ β ql qr).trace ^ 2 - 4 * (pwRoeMatrix τ v0 γ β ql qr).det =
      -4 * pwVBar τ v0 γ β (ql 0) (qr 0) := by
  rw [pwRoeMatrix_def, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Matrix.of_apply]; ring

/-- Consistency property (i) for `pwRoeMatrix` on `pwDomain` when `0 < τ`. -/
theorem isRoeConsistentOn_pw (τ v0 γ β : ℝ) (hτ : 0 < τ) :
    IsRoeConsistentOn (pwFlux τ v0 γ β) pwDomain (pwRoeMatrix τ v0 γ β) := by
  rw [isRoeConsistentOn_iff]
  intro qHat hq
  have hρHat : 0 < qHat 0 := hq
  have hc0 : Continuous (fun u : Fin 2 → ℝ ↦ u 0) := continuous_apply 0
  have hc1 : Continuous (fun u : Fin 2 → ℝ ↦ u 1) := continuous_apply 1
  have hcoord : Tendsto (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ (p.1 0, p.2 0))
      (nhdsWithin (qHat, qHat) (pwDomain ×ˢ pwDomain))
      (nhdsWithin (qHat 0, qHat 0) (Set.Ioi 0 ×ˢ Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨((hc0.comp continuous_fst).prodMk
      (hc0.comp continuous_snd)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with p hp; exact ⟨hp.1, hp.2⟩⟩
  have hVlim := (tendsto_pwVBar τ v0 γ β hτ hρHat).comp hcoord
  have havg := tendsto_pwRoeAvg hq
  have h0lim : Tendsto (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ pwRoeRhoBar p.1 p.2)
      (nhdsWithin (qHat, qHat) (pwDomain ×ˢ pwDomain)) (nhds (qHat 0)) := by
    simpa only [Function.comp_def, pwRoeAvg_apply, ↓reduceIte] using
      hc0.continuousAt.tendsto.comp havg
  have h1lim : Tendsto (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ pwRoeQBar p.1 p.2)
      (nhdsWithin (qHat, qHat) (pwDomain ×ˢ pwDomain)) (nhds (qHat 1)) := by
    simpa only [Function.comp_def, pwRoeAvg_apply, one_ne_zero, ↓reduceIte] using
      hc1.continuousAt.tendsto.comp havg
  have h10 : Tendsto (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        -(pwRoeQBar p.1 p.2) ^ 2 / (pwRoeRhoBar p.1 p.2) ^ 2 -
          pwVBar τ v0 γ β (p.1 0) (p.2 0))
      (nhdsWithin (qHat, qHat) (pwDomain ×ˢ pwDomain))
      (nhds (-(qHat 1) ^ 2 / (qHat 0) ^ 2 +
        deriv (ovHeadwayVel v0 γ β) (qHat 0)⁻¹ / (2 * τ * (qHat 0) ^ 2))) := by
    simpa only [Function.comp_def, Pi.div_apply, Pi.neg_apply, Pi.pow_apply, neg_div,
      sub_neg_eq_add] using ((h1lim.pow 2).div (h0lim.pow 2) (pow_ne_zero 2 hρHat.ne')).neg.sub
        hVlim
  have h11 : Tendsto (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        2 * pwRoeQBar p.1 p.2 / pwRoeRhoBar p.1 p.2)
      (nhdsWithin (qHat, qHat) (pwDomain ×ˢ pwDomain)) (nhds (2 * qHat 1 / qHat 0)) :=
    (tendsto_const_nhds.mul h1lim).div h0lim hρHat.ne'
  rw [jacobianMatrix_pwFlux hq]
  change Tendsto (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ fun i j : Fin 2 ↦
      pwRoeMatrix τ v0 γ β p.1 p.2 i j)
    (nhdsWithin (qHat, qHat) (pwDomain ×ˢ pwDomain)) (nhds fun i j : Fin 2 ↦ _)
  rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro j
  fin_cases i <;> fin_cases j <;> simp only [pwRoeMatrix_def, Matrix.of_apply]
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact h10
  · exact h11

/-- Hyperbolicity property (ii) for `pwRoeMatrix` on `pwDomain` when `0 < τ`, `0 < v0`, and
`0 < γ`. -/
theorem isRoeHyperbolicOn_pw {τ v0 γ : ℝ} (hτ : 0 < τ) (hv0 : 0 < v0) (hγ : 0 < γ) (β : ℝ) :
    IsRoeHyperbolicOn pwDomain (pwRoeMatrix τ v0 γ β) := by
  rw [isRoeHyperbolicOn_iff]
  intro ql hql qr hqr
  refine isRealDiagonalizable_of_trace_sq_sub_four_det_pos ?_
  rw [trace_sq_sub_four_det_pwRoeMatrix]
  linarith [pwVBar_neg hτ hv0 hγ hql hqr β]

/-- Rankine–Hugoniot property (iii) for `pwRoeMatrix` on `pwDomain`. -/
theorem satisfiesRankineHugoniotOn_pw (τ v0 γ β : ℝ) :
    SatisfiesRankineHugoniotOn (pwFlux τ v0 γ β) pwDomain (pwRoeMatrix τ v0 γ β) := by
  rw [satisfiesRankineHugoniotOn_iff]
  intro ql hql qr hqr
  rw [pwRoeMatrix_eq_secantClosureRoeMatrix hql hqr, pwFlux_eq_secantClosureFlux]
  exact secantClosureRoeMatrix_rankineHugoniot_at (pwPressure τ v0 γ β)
    (satisfiesKnownRoeCond_pwKnownFlux hql hqr)

/-- **Payne–Whitham Roe Matrix Theorem**: for `0 < τ`, `0 < v0`, and `0 < γ`,
`pwRoeMatrix τ v0 γ β` is a Roe matrix for `pwFlux τ v0 γ β` on `pwDomain`. -/
theorem isRoeMatrixOn_pw {τ v0 γ : ℝ} (hτ : 0 < τ) (hv0 : 0 < v0) (hγ : 0 < γ) (β : ℝ) :
    IsRoeMatrixOn (pwFlux τ v0 γ β) pwDomain (pwRoeMatrix τ v0 γ β) :=
  ⟨isRoeConsistentOn_pw τ v0 γ β hτ, isRoeHyperbolicOn_pw hτ hv0 hγ β,
    satisfiesRankineHugoniotOn_pw τ v0 γ β⟩

/-- Payne–Whitham Roe eigenvalues `λ⁰, λ¹ = qBar / ρBar ∓ √(-pwVBar)`. -/
def pwRoeEigenvalue (τ v0 γ β : ℝ) (ql qr : Fin 2 → ℝ) (p : Fin 2) : ℝ :=
  if p = 0 then pwRoeQBar ql qr / pwRoeRhoBar ql qr - Real.sqrt (-pwVBar τ v0 γ β (ql 0) (qr 0))
  else pwRoeQBar ql qr / pwRoeRhoBar ql qr + Real.sqrt (-pwVBar τ v0 γ β (ql 0) (qr 0))

theorem pwRoeEigenvalue_def (τ v0 γ β : ℝ) (ql qr : Fin 2 → ℝ) (p : Fin 2) :
    pwRoeEigenvalue τ v0 γ β ql qr p = if p = 0 then
      pwRoeQBar ql qr / pwRoeRhoBar ql qr - Real.sqrt (-pwVBar τ v0 γ β (ql 0) (qr 0))
    else pwRoeQBar ql qr / pwRoeRhoBar ql qr + Real.sqrt (-pwVBar τ v0 γ β (ql 0) (qr 0)) := rfl
@[simp, grind =] theorem pwRoeEigenvalue_apply (τ v0 γ β : ℝ) (ql qr : Fin 2 → ℝ) (p : Fin 2) :
    pwRoeEigenvalue τ v0 γ β ql qr p = if p = 0 then
      pwRoeQBar ql qr / pwRoeRhoBar ql qr - Real.sqrt (-pwVBar τ v0 γ β (ql 0) (qr 0))
    else pwRoeQBar ql qr / pwRoeRhoBar ql qr + Real.sqrt (-pwVBar τ v0 γ β (ql 0) (qr 0)) := rfl

/-- Strict eigenvalue separation `λ⁰ < λ¹` for `0 < τ`, `0 < v0`, `0 < γ`, and
`ql, qr ∈ pwDomain`. -/
theorem pwRoeEigenvalue_strictMono {τ v0 γ : ℝ} (hτ : 0 < τ) (hv0 : 0 < v0) (hγ : 0 < γ)
    {ql qr : Fin 2 → ℝ} (hql : ql ∈ pwDomain) (hqr : qr ∈ pwDomain) (β : ℝ) :
    pwRoeEigenvalue τ v0 γ β ql qr 0 < pwRoeEigenvalue τ v0 γ β ql qr 1 := by
  have hrad := Real.sqrt_pos.mpr (neg_pos.mpr (pwVBar_neg hτ hv0 hγ hql hqr β))
  simp only [pwRoeEigenvalue_def, ↓reduceIte, one_ne_zero]; linarith

/-- Right eigenvectors `r^p = [1, λ^p]` of `pwRoeMatrix`. -/
def pwRoeRightEigvec (τ v0 γ β : ℝ) (ql qr : Fin 2 → ℝ) (p i : Fin 2) : ℝ :=
  if i = 0 then 1 else pwRoeEigenvalue τ v0 γ β ql qr p

theorem pwRoeRightEigvec_def (τ v0 γ β : ℝ) (ql qr : Fin 2 → ℝ) (p : Fin 2) :
    pwRoeRightEigvec τ v0 γ β ql qr p =
      fun i ↦ if i = 0 then 1 else pwRoeEigenvalue τ v0 γ β ql qr p := rfl
@[simp, grind =] theorem pwRoeRightEigvec_apply (τ v0 γ β : ℝ) (ql qr : Fin 2 → ℝ) (p i : Fin 2) :
    pwRoeRightEigvec τ v0 γ β ql qr p i =
      if i = 0 then 1 else pwRoeEigenvalue τ v0 γ β ql qr p := rfl

/-- Right-eigenvector matrix `R = [r⁰, r¹]` of `pwRoeMatrix`. -/
def pwRoeRightEigMat (τ v0 γ β : ℝ) (ql qr : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i p : Fin 2 ↦ pwRoeRightEigvec τ v0 γ β ql qr p i

theorem pwRoeRightEigMat_def (τ v0 γ β : ℝ) (ql qr : Fin 2 → ℝ) :
    pwRoeRightEigMat τ v0 γ β ql qr =
      Matrix.of fun i p : Fin 2 ↦ pwRoeRightEigvec τ v0 γ β ql qr p i := rfl
@[simp, grind =] theorem pwRoeRightEigMat_apply (τ v0 γ β : ℝ) (ql qr : Fin 2 → ℝ) (i p : Fin 2) :
    pwRoeRightEigMat τ v0 γ β ql qr i p = pwRoeRightEigvec τ v0 γ β ql qr p i := rfl

/-- Exact eigenvalue–eigenvector equation `pwRoeMatrix *ᵥ r^p = λ^p • r^p`. -/
theorem pwRoeMatrix_mulVec_rightEigvec {τ v0 γ : ℝ} (hτ : 0 < τ) (hv0 : 0 < v0) (hγ : 0 < γ)
    (β : ℝ) {ql qr : Fin 2 → ℝ} (hql : ql ∈ pwDomain) (hqr : qr ∈ pwDomain) (p : Fin 2) :
    pwRoeMatrix τ v0 γ β ql qr *ᵥ pwRoeRightEigvec τ v0 γ β ql qr p =
      pwRoeEigenvalue τ v0 γ β ql qr p • pwRoeRightEigvec τ v0 γ β ql qr p := by
  have hsq : Real.sqrt (-pwVBar τ v0 γ β (ql 0) (qr 0)) ^ 2 = -pwVBar τ v0 γ β (ql 0) (qr 0) :=
    Real.sq_sqrt (neg_pos.mpr (pwVBar_neg hτ hv0 hγ hql hqr β)).le
  ext i; rcases finTwo_eq i with rfl | rfl
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pwRoeRightEigvec_def]
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pwRoeMatrix_def, Matrix.of_apply,
      pwRoeRightEigvec_def, ↓reduceIte, one_ne_zero, Pi.smul_apply, smul_eq_mul]
    rcases finTwo_eq p with rfl | rfl <;>
      simp only [pwRoeEigenvalue_def, ↓reduceIte, one_ne_zero] <;> linear_combination -hsq

/-- Determinant `(pwRoeRightEigMat ...).det = 2 * √(-pwVBar ...)`. -/
theorem det_pwRoeRightEigMat (τ v0 γ β : ℝ) (ql qr : Fin 2 → ℝ) :
    (pwRoeRightEigMat τ v0 γ β ql qr).det = 2 * Real.sqrt (-pwVBar τ v0 γ β (ql 0) (qr 0)) := by
  rw [pwRoeRightEigMat_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, pwRoeRightEigvec_def, ↓reduceIte, one_ne_zero, pwRoeEigenvalue_def]
  ring

/-- Strict positivity of `(pwRoeRightEigMat ...).det` on `pwDomain` for `0 < τ, 0 < v0, 0 < γ`. -/
theorem det_pwRoeRightEigMat_pos {τ v0 γ : ℝ} (hτ : 0 < τ) (hv0 : 0 < v0) (hγ : 0 < γ) (β : ℝ)
    {ql qr : Fin 2 → ℝ} (hql : ql ∈ pwDomain) (hqr : qr ∈ pwDomain) :
    0 < (pwRoeRightEigMat τ v0 γ β ql qr).det := by
  rw [det_pwRoeRightEigMat]
  exact mul_pos two_pos (Real.sqrt_pos.mpr (neg_pos.mpr (pwVBar_neg hτ hv0 hγ hql hqr β)))

/-- Invertibility (`IsUnit det`) of `pwRoeRightEigMat` on `pwDomain` for `0 < τ, 0 < v0, 0 < γ`. -/
theorem isUnit_det_pwRoeRightEigMat {τ v0 γ : ℝ} (hτ : 0 < τ) (hv0 : 0 < v0) (hγ : 0 < γ) (β : ℝ)
    {ql qr : Fin 2 → ℝ} (hql : ql ∈ pwDomain) (hqr : qr ∈ pwDomain) :
    IsUnit (pwRoeRightEigMat τ v0 γ β ql qr).det :=
  (det_pwRoeRightEigMat_pos hτ hv0 hγ β hql hqr).ne'.isUnit

/-- Wave-strength coefficients `a = R⁻¹ *ᵥ (qr - ql)` for `pwRoeMatrix`. -/
def pwRoeWaveStrength (τ v0 γ β : ℝ) (ql qr : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (pwRoeRightEigMat τ v0 γ β ql qr)⁻¹ *ᵥ (qr - ql)

theorem pwRoeWaveStrength_def (τ v0 γ β : ℝ) (ql qr : Fin 2 → ℝ) :
    pwRoeWaveStrength τ v0 γ β ql qr = (pwRoeRightEigMat τ v0 γ β ql qr)⁻¹ *ᵥ (qr - ql) := rfl
@[simp, grind =] theorem pwRoeWaveStrength_apply (τ v0 γ β : ℝ) (ql qr : Fin 2 → ℝ) (p : Fin 2) :
    pwRoeWaveStrength τ v0 γ β ql qr p = ((pwRoeRightEigMat τ v0 γ β ql qr)⁻¹ *ᵥ (qr - ql)) p := rfl

/-- Propagating Roe waves `W^p = a^p • r^p` for `pwRoeMatrix`. -/
def pwRoeWave (τ v0 γ β : ℝ) (ql qr : Fin 2 → ℝ) (p : Fin 2) : Fin 2 → ℝ :=
  pwRoeWaveStrength τ v0 γ β ql qr p • pwRoeRightEigvec τ v0 γ β ql qr p

theorem pwRoeWave_def (τ v0 γ β : ℝ) (ql qr : Fin 2 → ℝ) (p : Fin 2) :
    pwRoeWave τ v0 γ β ql qr p =
      pwRoeWaveStrength τ v0 γ β ql qr p • pwRoeRightEigvec τ v0 γ β ql qr p := rfl
@[simp, grind =] theorem pwRoeWave_apply (τ v0 γ β : ℝ) (ql qr : Fin 2 → ℝ) (p i : Fin 2) :
    pwRoeWave τ v0 γ β ql qr p i =
      pwRoeWaveStrength τ v0 γ β ql qr p * pwRoeRightEigvec τ v0 γ β ql qr p i := rfl

/-- Wave recombination identity `W⁰ + W¹ = qr - ql` for `pwRoeWave`. -/
theorem sum_pwRoeWave {τ v0 γ : ℝ} (hτ : 0 < τ) (hv0 : 0 < v0) (hγ : 0 < γ) (β : ℝ)
    {ql qr : Fin 2 → ℝ} (hql : ql ∈ pwDomain) (hqr : qr ∈ pwDomain) :
    ∑ p : Fin 2, pwRoeWave τ v0 γ β ql qr p = qr - ql := by
  have hunit := isUnit_det_pwRoeRightEigMat hτ hv0 hγ β hql hqr
  have hmul : ∑ p : Fin 2, pwRoeWave τ v0 γ β ql qr p =
      pwRoeRightEigMat τ v0 γ β ql qr *ᵥ pwRoeWaveStrength τ v0 γ β ql qr := by
    ext i; rw [Finset.sum_apply, Fin.sum_univ_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [pwRoeWave_apply, pwRoeRightEigMat_apply, mul_comm]
  rw [hmul, pwRoeWaveStrength_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit,
    Matrix.one_mulVec]

/-- Eigen-equation for each Roe wave `W^p`: `pwRoeMatrix *ᵥ W^p = λ^p • W^p`. -/
theorem pwRoeMatrix_mulVec_wave {τ v0 γ : ℝ} (hτ : 0 < τ) (hv0 : 0 < v0) (hγ : 0 < γ) (β : ℝ)
    {ql qr : Fin 2 → ℝ} (hql : ql ∈ pwDomain) (hqr : qr ∈ pwDomain) (p : Fin 2) :
    pwRoeMatrix τ v0 γ β ql qr *ᵥ pwRoeWave τ v0 γ β ql qr p =
      pwRoeEigenvalue τ v0 γ β ql qr p • pwRoeWave τ v0 γ β ql qr p := by
  rw [pwRoeWave_def, Matrix.mulVec_smul, pwRoeMatrix_mulVec_rightEigvec hτ hv0 hγ β hql hqr p,
    smul_comm]

/-- Conservative Roe fluctuation recombination for the Payne–Whitham system:
`fluctNeg λ W + fluctPos λ W = pwFlux qr - pwFlux ql`. -/
theorem fluctNeg_add_fluctPos_pwRoe {τ v0 γ : ℝ} (hτ : 0 < τ) (hv0 : 0 < v0) (hγ : 0 < γ) (β : ℝ)
    {ql qr : Fin 2 → ℝ} (hql : ql ∈ pwDomain) (hqr : qr ∈ pwDomain) :
    fluctNeg (pwRoeEigenvalue τ v0 γ β ql qr) (pwRoeWave τ v0 γ β ql qr) +
        fluctPos (pwRoeEigenvalue τ v0 γ β ql qr) (pwRoeWave τ v0 γ β ql qr) =
      pwFlux τ v0 γ β qr - pwFlux τ v0 γ β ql :=
  fluctNeg_add_fluctPos_of_eigen (pwRoeMatrix τ v0 γ β ql qr)
    (pwRoeEigenvalue τ v0 γ β ql qr) (pwRoeWave τ v0 γ β ql qr) ql qr
    (pwFlux τ v0 γ β ql) (pwFlux τ v0 γ β qr) (pwRoeMatrix_mulVec_wave hτ hv0 hγ β hql hqr)
    (sum_pwRoeWave hτ hv0 hγ β hql hqr) (satisfiesRankineHugoniotOn_pw τ v0 γ β ql hql qr hqr)

end PWRoe

/-! ### 3. City Scenario, Errata Refutations, Impossibility, and Density-Only GoRINNs -/

section CityAndGoRINNs

/-- Relaxation time `τ = 0.65` s for the Payne–Whitham city traffic scenario. -/
def pwCityTau : ℝ := 13 / 20
/-- Desired speed `v0 = 15` m/s for the Payne–Whitham city traffic scenario. -/
def pwCityV0 : ℝ := 15
/-- Transition width `γ = 1 / 8` m⁻¹ for the Payne–Whitham city traffic scenario. -/
def pwCityGamma : ℝ := 1 / 8
/-- Form factor `β = 1.5` for the Payne–Whitham city traffic scenario. -/
def pwCityBeta : ℝ := 3 / 2

theorem pwCityTau_def : pwCityTau = 13 / 20 := rfl
theorem pwCityV0_def : pwCityV0 = 15 := rfl
theorem pwCityGamma_def : pwCityGamma = 1 / 8 := rfl
theorem pwCityBeta_def : pwCityBeta = 3 / 2 := rfl

private lemma pwCityTau_pos : 0 < pwCityTau := by rw [pwCityTau_def]; norm_num
private lemma pwCityV0_pos : 0 < pwCityV0 := by rw [pwCityV0_def]; norm_num
private lemma pwCityGamma_pos : 0 < pwCityGamma := by rw [pwCityGamma_def]; norm_num

/-- Hyperbolicity of `pwFlux` on `pwDomain` for the city scenario parameters. -/
theorem isHyperbolicOn_pwFlux_city :
    IsHyperbolicOn (pwFlux pwCityTau pwCityV0 pwCityGamma pwCityBeta) pwDomain :=
  isHyperbolicOn_pwFlux pwCityTau_pos pwCityV0_pos pwCityGamma_pos pwCityBeta

/-- Roe matrix certification on `pwDomain` for the city scenario parameters. -/
theorem isRoeMatrixOn_pw_city :
    IsRoeMatrixOn (pwFlux pwCityTau pwCityV0 pwCityGamma pwCityBeta) pwDomain
      (pwRoeMatrix pwCityTau pwCityV0 pwCityGamma pwCityBeta) :=
  isRoeMatrixOn_pw pwCityTau_pos pwCityV0_pos pwCityGamma_pos pwCityBeta

/-- Counterexample refuting the expression `2 * z 0` for the `(2, 2)` entry of
`jacobianMatrix (pwFlux ... ∘ quadParamInverse) z`: on `pwCity` parameters at `z = ![2, 1]`
(`0 < z 0`), the exact `(2, 2)` entry equals `2 ≠ 4 = 2 * z 0`. -/
theorem pw_param_jacobian_entry22_ne :
    let z : Fin 2 → ℝ := ![2, 1]
    0 < z 0 ∧
      jacobianMatrix (pwFlux pwCityTau pwCityV0 pwCityGamma pwCityBeta ∘ quadParamInverse) z 1 1 =
        2 ∧
      2 * z 0 = 4 ∧
      jacobianMatrix (pwFlux pwCityTau pwCityV0 pwCityGamma pwCityBeta ∘ quadParamInverse) z 1 1 ≠
        2 * z 0 := by
  intro z; have hz0 : (0 : ℝ) < z 0 := by simp [z]
  have hjac := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1)
    (jacobianMatrix_pwFlux_comp_quadParamInverse pwCityTau pwCityV0 pwCityGamma pwCityBeta hz0.ne')
  simp only [Matrix.of_apply] at hjac
  have hval : jacobianMatrix
      (pwFlux pwCityTau pwCityV0 pwCityGamma pwCityBeta ∘ quadParamInverse) z 1 1 = 2 := by
    rw [hjac]; norm_num [z]
  have hprinted : 2 * z 0 = 4 := by norm_num [z]
  exact ⟨hz0, hval, hprinted, by rw [hval, hprinted]; norm_num⟩

/-- Counterexample refuting the positive-exponent `+2` formula for the `(2, 1)` entry of
`roeParamC (pwFlux ...)` between `zl = ![1, 0]` and `zr = ![2, 0]` on `pwCity` parameters: the
true integral equals `-(V(zr₀⁻¹²) - V(zl₀⁻¹²)) / (2 * τ * (zr₀ - zl₀)) > 0`, whereas
`-(V(zr₀²) - V(zl₀²)) / (2 * τ * (zr₀ - zl₀)) < 0`. -/
theorem pw_param_integral_exponent_ne :
    let zl : Fin 2 → ℝ := ![1, 0]
    let zr : Fin 2 → ℝ := ![2, 0]
    0 < zl 0 ∧ 0 < zr 0 ∧ zl 0 ≠ zr 0 ∧
      roeParamC (pwFlux pwCityTau pwCityV0 pwCityGamma pwCityBeta) quadParamInverse zl zr 1 0 =
        -(ovHeadwayVel pwCityV0 pwCityGamma pwCityBeta (zr 0 ^ (-2 : ℤ)) -
          ovHeadwayVel pwCityV0 pwCityGamma pwCityBeta (zl 0 ^ (-2 : ℤ))) /
          (2 * pwCityTau * (zr 0 - zl 0)) ∧
      0 < -(ovHeadwayVel pwCityV0 pwCityGamma pwCityBeta (zr 0 ^ (-2 : ℤ)) -
          ovHeadwayVel pwCityV0 pwCityGamma pwCityBeta (zl 0 ^ (-2 : ℤ))) /
          (2 * pwCityTau * (zr 0 - zl 0)) ∧
      -(ovHeadwayVel pwCityV0 pwCityGamma pwCityBeta (zr 0 ^ 2) -
          ovHeadwayVel pwCityV0 pwCityGamma pwCityBeta (zl 0 ^ 2)) /
          (2 * pwCityTau * (zr 0 - zl 0)) < 0 ∧
      roeParamC (pwFlux pwCityTau pwCityV0 pwCityGamma pwCityBeta) quadParamInverse zl zr 1 0 ≠
        -(ovHeadwayVel pwCityV0 pwCityGamma pwCityBeta (zr 0 ^ 2) -
          ovHeadwayVel pwCityV0 pwCityGamma pwCityBeta (zl 0 ^ 2)) /
          (2 * pwCityTau * (zr 0 - zl 0)) := by
  intro zl zr
  have hzl : (0 : ℝ) < zl 0 := by simp [zl]
  have hzr : (0 : ℝ) < zr 0 := by simp [zr]
  have hC := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0)
    (roeParamC_pwFlux pwCityTau pwCityV0 pwCityGamma pwCityBeta hzl hzr)
  simp only [Matrix.of_apply] at hC
  rw [pwVBar_of_ne pwCityTau pwCityV0 pwCityGamma pwCityBeta (by norm_num [zl, zr])] at hC
  have htrue_eq :
      roeParamC (pwFlux pwCityTau pwCityV0 pwCityGamma pwCityBeta) quadParamInverse zl zr 1 0 =
        -(ovHeadwayVel pwCityV0 pwCityGamma pwCityBeta (zr 0 ^ (-2 : ℤ)) -
          ovHeadwayVel pwCityV0 pwCityGamma pwCityBeta (zl 0 ^ (-2 : ℤ))) /
          (2 * pwCityTau * (zr 0 - zl 0)) := by
    rw [hC, show (zl 0) ^ (-2 : ℤ) = ((zl 0) ^ 2)⁻¹ by norm_num [zl],
      show (zr 0) ^ (-2 : ℤ) = ((zr 0) ^ 2)⁻¹ by norm_num [zr],
      show (zl 0) ^ 2 - (zr 0) ^ 2 = -(3 : ℝ) by norm_num [zl, zr],
      show zr 0 - zl 0 = 1 by norm_num [zl, zr],
      show zl 0 = 1 by simp [zl], show zr 0 = 2 by simp [zr]]
    field_simp [pwCityTau_pos.ne']; ring
  have hmono := strictMono_ovHeadwayVel pwCityV0_pos pwCityGamma_pos pwCityBeta
  have hneg_num := hmono (by norm_num [zl, zr] : zr 0 ^ (-2 : ℤ) < zl 0 ^ (-2 : ℤ))
  have hpos_num := hmono (by norm_num [zl, zr] : zl 0 ^ 2 < zr 0 ^ 2)
  have hden_pos : 0 < 2 * pwCityTau * (zr 0 - zl 0) :=
    mul_pos (mul_pos two_pos pwCityTau_pos) (by norm_num [zl, zr])
  have htrue_pos : 0 < -(ovHeadwayVel pwCityV0 pwCityGamma pwCityBeta (zr 0 ^ (-2 : ℤ)) -
      ovHeadwayVel pwCityV0 pwCityGamma pwCityBeta (zl 0 ^ (-2 : ℤ))) /
      (2 * pwCityTau * (zr 0 - zl 0)) := div_pos (by linarith) hden_pos
  have hprint_neg : -(ovHeadwayVel pwCityV0 pwCityGamma pwCityBeta (zr 0 ^ 2) -
      ovHeadwayVel pwCityV0 pwCityGamma pwCityBeta (zl 0 ^ 2)) /
      (2 * pwCityTau * (zr 0 - zl 0)) < 0 := div_neg_of_neg_of_pos (by linarith) hden_pos
  refine ⟨hzl, hzr, by simp [zl, zr], htrue_eq, htrue_pos, hprint_neg,
    by rw [htrue_eq]; exact ne_of_gt (lt_trans hprint_neg htrue_pos)⟩

/-- State arithmetic mean `pwArithAvg ql qr = (1 / 2) • (ql + qr)`. -/
def pwArithAvg {D : ℕ} (ql qr : Fin D → ℝ) : Fin D → ℝ := (1 / 2 : ℝ) • (ql + qr)

theorem pwArithAvg_def {D : ℕ} (ql qr : Fin D → ℝ) :
    pwArithAvg ql qr = (1 / 2 : ℝ) • (ql + qr) := rfl
@[simp, grind =] theorem pwArithAvg_apply {D : ℕ} (ql qr : Fin D → ℝ) (i : Fin D) :
    pwArithAvg ql qr i = (ql i + qr i) / 2 := by simp [pwArithAvg_def]; ring

/-- **Impossibility of Arithmetic-Mean Jacobian Reverse-Engineering**: for every choice of positive
parameters `τ, v0, γ > 0` and any `β : ℝ`, there exist states `ql, qr ∈ pwDomain` with zero
momentum (`ql 1 = 0`, `qr 1 = 0`, so `pwRoeAvg ql qr = pwArithAvg`) for which
`jacobianMatrix (pwFlux τ v0 γ β) (pwArithAvg ql qr)` fails the Rankine–Hugoniot jump condition. -/
theorem exists_pw_arithAvg_jacobian_not_rh {τ v0 γ : ℝ} (hτ : 0 < τ) (hv0 : 0 < v0)
    (hγ : 0 < γ) (β : ℝ) :
    ∃ ql ∈ pwDomain, ∃ qr ∈ pwDomain,
      ql 1 = 0 ∧ qr 1 = 0 ∧ pwRoeAvg ql qr = pwArithAvg ql qr ∧
      jacobianMatrix (pwFlux τ v0 γ β) (pwArithAvg ql qr) *ᵥ (qr - ql) ≠
        pwFlux τ v0 γ β qr - pwFlux τ v0 γ β ql := by
  set C : ℝ := v0 * γ / (2 * τ * (1 + Real.tanh β))
  have hC_pos : 0 < C := div_pos (mul_pos hv0 hγ) (mul_pos (by positivity) (one_add_tanh_pos β))
  set δ : ℝ := pwPressure τ v0 γ β 2 - pwPressure τ v0 γ β 1
  have hδ_pos : 0 < δ := sub_pos.mpr (strictMonoOn_pwPressure hτ hv0 hγ β
    (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) (by norm_num : (2 : ℝ) ∈ Set.Ioi 0) (by norm_num))
  set ρr : ℝ := max 3 (4 * C / δ + 1)
  have hρr_gt2 : 2 < ρr := by linarith [le_max_left 3 (4 * C / δ + 1)]
  have hρr_pos : 0 < ρr := by linarith
  let ql : Fin 2 → ℝ := ![1, 0]
  let qr : Fin 2 → ℝ := ![ρr, 0]
  have hql1 : ql 1 = 0 := by simp [ql]
  have hqr1 : qr 1 = 0 := by simp [qr]
  have havg_mem : pwArithAvg ql qr ∈ pwDomain := by
    rw [mem_pwDomain, pwArithAvg_apply]; simp [ql, qr]; linarith
  have hLHS1 : (jacobianMatrix (pwFlux τ v0 γ β) (pwArithAvg ql qr) *ᵥ (qr - ql)) 1 =
      deriv (pwPressure τ v0 γ β) ((1 + ρr) / 2) * (ρr - 1) := by
    have havg0 : pwArithAvg ql qr 0 = (1 + ρr) / 2 := by rw [pwArithAvg_apply]; simp [ql, qr]
    have havg1 : pwArithAvg ql qr 1 = 0 := by rw [pwArithAvg_apply, hql1, hqr1]; norm_num
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, jacobianMatrix_pwFlux havg_mem]
    simp only [Matrix.of_apply, Pi.sub_apply, havg0, havg1, hql1, hqr1, zero_pow two_ne_zero,
      neg_zero, zero_div, zero_add, mul_zero, sub_self, add_zero, ql, qr, Matrix.cons_val_zero]
    rw [deriv_pwPressure (by linarith : (1 + ρr) / 2 ≠ 0)]
  have hRHS1 : (pwFlux τ v0 γ β qr - pwFlux τ v0 γ β ql) 1 =
      pwPressure τ v0 γ β ρr - pwPressure τ v0 γ β 1 := by simp [pwFlux_apply, ql, qr]
  have hratio_lt : (ρr - 1) / ((1 + ρr) / 2) ^ 2 < 4 / ρr := by
    rw [div_lt_div_iff₀ (sq_pos_of_pos (by linarith)) hρr_pos]; nlinarith
  have hLHS_lt : deriv (pwPressure τ v0 γ β) ((1 + ρr) / 2) * (ρr - 1) < 4 * C / ρr := by
    calc deriv (pwPressure τ v0 γ β) ((1 + ρr) / 2) * (ρr - 1)
        ≤ (C / ((1 + ρr) / 2) ^ 2) * (ρr - 1) :=
          mul_le_mul_of_nonneg_right (deriv_pwPressure_le hτ hv0.le hγ.le (by linarith) β)
            (by linarith)
      _ = C * ((ρr - 1) / ((1 + ρr) / 2) ^ 2) := by ring
      _ < C * (4 / ρr) := mul_lt_mul_of_pos_left hratio_lt hC_pos
      _ = 4 * C / ρr := by ring
  have hC_lt_δ : 4 * C / ρr < δ := by
    have hbig : 4 * C / δ < ρr :=
      lt_of_lt_of_le (lt_add_one (4 * C / δ)) (le_max_right 3 (4 * C / δ + 1))
    rw [div_lt_iff₀ hρr_pos, mul_comm δ ρr]
    exact (div_lt_iff₀ hδ_pos).mp hbig
  have hδ_lt_RHS : δ < pwPressure τ v0 γ β ρr - pwPressure τ v0 γ β 1 := by
    have hmono := strictMonoOn_pwPressure hτ hv0 hγ β (by norm_num : (2 : ℝ) ∈ Set.Ioi 0)
      hρr_pos hρr_gt2
    dsimp only [δ]; linarith
  refine ⟨ql, by simp [ql], qr, by simp [qr, hρr_pos], hql1, hqr1, ?_, fun heq ↦ ?_⟩
  · ext i; rcases finTwo_eq i with rfl | rfl <;> simp [hql1, hqr1]
  · have h1 := congr_fun heq 1; rw [hLHS1, hRHS1] at h1
    exact (lt_trans hLHS_lt (lt_trans hC_lt_δ hδ_lt_RHS)).ne h1

/-- Specialization of `exists_pw_arithAvg_jacobian_not_rh` to the `pwCity` scenario
parameters. -/
theorem exists_pwCity_arithAvg_jacobian_not_rh :
    ∃ ql ∈ pwDomain, ∃ qr ∈ pwDomain,
      ql 1 = 0 ∧ qr 1 = 0 ∧ pwRoeAvg ql qr = pwArithAvg ql qr ∧
      jacobianMatrix (pwFlux pwCityTau pwCityV0 pwCityGamma pwCityBeta)
          (pwArithAvg ql qr) *ᵥ (qr - ql) ≠
        pwFlux pwCityTau pwCityV0 pwCityGamma pwCityBeta qr -
          pwFlux pwCityTau pwCityV0 pwCityGamma pwCityBeta ql :=
  exists_pw_arithAvg_jacobian_not_rh pwCityTau_pos pwCityV0_pos pwCityGamma_pos pwCityBeta

/-- **Density-Only Unknown-Closure Rankine–Hugoniot Condition**: for the 1D density-dependent
pressure closure `fU u n = [0, n₀]` with `N u = [P(u₀)]`, `SatisfiesUnknownRoeCond` reduces to
`deriv P (qBar 0) * (qr 0 - ql 0) = P (qr 0) - P (ql 0)`. -/
theorem pw_densityOnly_unknownRoeCond (P : ℝ → ℝ) {qBar ql qr : Fin 2 → ℝ}
    (hP : DifferentiableAt ℝ P (qBar 0)) :
    SatisfiesUnknownRoeCond (fun _ (n : Fin 1 → ℝ) i ↦ if i = 0 then 0 else n 0)
        (fun x _ ↦ P (x 0)) qBar ql qr ↔
      deriv P (qBar 0) * (qr 0 - ql 0) = P (qr 0) - P (ql 0) := by
  rw [satisfiesUnknownRoeCond_iff, unknownRoeMatrix_mulVec
    (fun _ (n : Fin 1 → ℝ) i ↦ if i = 0 then 0 else n 0) (fun x _ ↦ P (x 0)) qBar (qr - ql)]
  have hconst : fderiv ℝ (fun _ : Fin 2 → ℝ ↦
      (fun (n : Fin 1 → ℝ) (i : Fin 2) ↦ if i = 0 then 0 else n 0) (fun _ ↦ P (qBar 0)))
      qBar = 0 := fderiv_const_apply _
  have hfU_der : HasFDerivAt (fun (n : Fin 1 → ℝ) (i : Fin 2) ↦ if i = 0 then 0 else n 0)
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        if i = 0 then 0 else ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0)
      (fun _ ↦ P (qBar 0)) := hasFDerivAt_pi.mpr fun i ↦ by
    rcases finTwo_eq i with rfl | rfl
    · exact hasFDerivAt_const _ _
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
  have hN_der : HasFDerivAt (fun (x : Fin 2 → ℝ) (_ : Fin 1) ↦ P (x 0))
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦
        deriv P (qBar 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0)
      qBar := hasFDerivAt_pi.mpr fun _ ↦ hP.hasDerivAt.comp_hasFDerivAt qBar
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
  rw [hconst, zero_apply, zero_add, hfU_der.fderiv, hN_der.fderiv]
  constructor
  · intro heq; simpa using congr_fun heq 1
  · intro h; ext i; rcases finTwo_eq i with rfl | rfl <;> [simp; simpa using h]

/-- **Density-Only GoRINNs Roe Matrix Theorem**: for any pressure closure `N : ℝ → ℝ` that is
`C¹` on `(0, ∞)` with strictly positive derivative `0 < deriv N ρ` for all `ρ > 0`,
`secantClosureRoeMatrix pwKnownFlux N (pwRoeAvg ql qr) ql qr` is a full Roe matrix for
`secantClosureFlux pwKnownFlux N` on `pwDomain`. -/
theorem secantClosureRoeMatrix_isRoeMatrixOn_pw {N : ℝ → ℝ}
    (hN_c1 : ∀ ρ : ℝ, 0 < ρ → ContDiffAt ℝ 1 N ρ) (hN_deriv : ∀ ρ : ℝ, 0 < ρ → 0 < deriv N ρ) :
    IsRoeMatrixOn (secantClosureFlux pwKnownFlux N) pwDomain
      (fun ql qr ↦ secantClosureRoeMatrix pwKnownFlux N (pwRoeAvg ql qr) ql qr) := by
  have hsec_pos : ∀ {ρl ρr : ℝ}, 0 < ρl → 0 < ρr → 0 < secantSlope N ρl ρr := by
    intro ρl ρr hρl hρr
    by_cases heq : ρl = ρr
    · subst heq; rw [secantSlope_self]; exact hN_deriv ρl hρl
    · have hmin_pos : 0 < min ρl ρr := lt_min hρl hρr
      have hslope :
          (N (max ρl ρr) - N (min ρl ρr)) / (max ρl ρr - min ρl ρr) = secantSlope N ρl ρr := by
        rw [secantSlope_of_ne heq]; rcases lt_or_gt_of_ne heq with hlt | hgt
        · rw [min_eq_left hlt.le, max_eq_right hlt.le]
        · rw [min_eq_right hgt.le, max_eq_left hgt.le]
          field_simp [sub_ne_zero.mpr hgt.ne, sub_ne_zero.mpr hgt.ne']; ring
      obtain ⟨c, hc, hderiv_c⟩ := exists_hasDerivAt_eq_slope N (deriv N) (min_lt_max.mpr heq)
        (fun z hz ↦ (hN_c1 z (lt_of_lt_of_le hmin_pos hz.1)).continuousAt.continuousWithinAt)
        (fun z hz ↦ ((hN_c1 z (lt_trans hmin_pos hz.1)).differentiableAt one_ne_zero).hasDerivAt)
      rw [← hslope, ← hderiv_c]; exact hN_deriv c (lt_trans hmin_pos hc.1)
  have hHyp : IsRoeHyperbolicOn pwDomain
      (fun ql qr ↦ secantClosureRoeMatrix pwKnownFlux N (pwRoeAvg ql qr) ql qr) := by
    intro ql hql qr hqr
    have hqBar_mem := pwRoeAvg_mem hql hqr
    have hqBar0 : pwRoeAvg ql qr 0 ≠ 0 := ((mem_pwDomain _).mp hqBar_mem).ne'
    refine isRealDiagonalizable_of_trace_sq_sub_four_det_pos ?_; dsimp only
    rw [secantClosureRoeMatrix_def, jacobianMatrix_pwKnownFlux hqBar_mem,
      Matrix.trace_fin_two, Matrix.det_fin_two]
    simp only [Matrix.add_apply, Matrix.of_apply, Fin.isValue, zero_ne_one, and_false, ↓reduceIte,
      add_zero, one_ne_zero, false_and, true_and]
    have hdisc : (0 + 2 * pwRoeAvg ql qr 1 / pwRoeAvg ql qr 0) ^ 2 -
        4 * (0 * (2 * pwRoeAvg ql qr 1 / pwRoeAvg ql qr 0) -
          1 * (-(pwRoeAvg ql qr 1) ^ 2 / (pwRoeAvg ql qr 0) ^ 2 + secantSlope N (ql 0) (qr 0))) =
        4 * secantSlope N (ql 0) (qr 0) := by field_simp [hqBar0]; ring
    rw [hdisc]; exact mul_pos (by norm_num) (hsec_pos hql hqr)
  exact secantClosureRoeMatrix_isRoeMatrixOn (fun _ hq ↦ contDiffAt_pwKnownFlux hq)
    (fun _ hq ↦ hN_c1 _ hq) (fun _ hq ↦ tendsto_pwRoeAvg hq) hHyp
    (fun _ hql _ hqr ↦ satisfiesKnownRoeCond_pwKnownFlux hql hqr)

/-- **Instantiation (a)**: `secantClosureRoeMatrix_isRoeMatrixOn_pw` applied to the exact city
Payne–Whitham pressure `pwPressure pwCityTau pwCityV0 pwCityGamma pwCityBeta`, recovering
`pwFlux` and `pwRoeMatrix`. -/
theorem pw_secantClosureRoeMatrix_isRoeMatrixOn_city :
    IsRoeMatrixOn
        (secantClosureFlux pwKnownFlux (pwPressure pwCityTau pwCityV0 pwCityGamma pwCityBeta))
        pwDomain (fun ql qr ↦ secantClosureRoeMatrix pwKnownFlux
          (pwPressure pwCityTau pwCityV0 pwCityGamma pwCityBeta) (pwRoeAvg ql qr) ql qr) ∧
      secantClosureFlux pwKnownFlux (pwPressure pwCityTau pwCityV0 pwCityGamma pwCityBeta) =
        pwFlux pwCityTau pwCityV0 pwCityGamma pwCityBeta ∧
      (∀ ql ∈ pwDomain, ∀ qr ∈ pwDomain,
        secantClosureRoeMatrix pwKnownFlux (pwPressure pwCityTau pwCityV0 pwCityGamma pwCityBeta)
            (pwRoeAvg ql qr) ql qr =
          pwRoeMatrix pwCityTau pwCityV0 pwCityGamma pwCityBeta ql qr) :=
  ⟨secantClosureRoeMatrix_isRoeMatrixOn_pw (fun _ hρ ↦ contDiffAt_pwPressure hρ.ne')
      (fun _ hρ ↦ deriv_pwPressure_pos pwCityTau_pos pwCityV0_pos pwCityGamma_pos hρ pwCityBeta),
    (pwFlux_eq_secantClosureFlux _ _ _ _).symm,
    fun _ hql _ hqr ↦ (pwRoeMatrix_eq_secantClosureRoeMatrix hql hqr).symm⟩

/-- **Instantiation (b)**: `secantClosureRoeMatrix_isRoeMatrixOn_pw` applied to the 5-neuron
shallow logistic-sigmoid GoRINNs network closure `fun ρ ↦ gorinnNet witnessParams ![ρ, 0]`. -/
theorem pw_secantClosureRoeMatrix_isRoeMatrixOn_witnessParams :
    let N : ℝ → ℝ := fun ρ ↦ gorinnNet witnessParams ![ρ, 0]
    IsRoeMatrixOn (secantClosureFlux pwKnownFlux N) pwDomain
      (fun ql qr ↦ secantClosureRoeMatrix pwKnownFlux N (pwRoeAvg ql qr) ql qr) := by
  intro N
  let lift : ℝ → Fin 2 → ℝ := fun ρ ↦ ![ρ, 0]
  have hlift_eq : lift = fun (ρ : ℝ) (i : Fin 2) ↦ if i = 0 then ρ else 0 := by
    ext ρ i; rcases finTwo_eq i with rfl | rfl <;> simp [lift]
  have hlift_c1 : ContDiff ℝ 1 lift := by
    rw [hlift_eq]; exact contDiff_pi.mpr fun i ↦ by
      rcases finTwo_eq i with rfl | rfl <;> [exact contDiff_id; exact contDiff_const]
  have hN_c1 : ContDiff ℝ 1 N := (contDiff_gorinnNet witnessParams).comp hlift_c1
  have hN_deriv : ∀ ρ : ℝ, 0 < ρ → 0 < deriv N ρ := by
    intro ρ _; let e0 : Fin 2 → ℝ := Pi.single 0 1
    have hlift_smul : lift = fun t : ℝ ↦ t • e0 := by
      ext t i; rcases finTwo_eq i with rfl | rfl <;> simp [lift, e0]
    have hhas : HasDerivAt N (fderiv ℝ (gorinnNet witnessParams) (ρ • e0) e0) ρ := by
      have hcomp := (differentiable_gorinnNet witnessParams _).hasFDerivAt.comp_hasDerivAt ρ
        ((hasDerivAt_id ρ).smul_const e0)
      change HasDerivAt (fun t ↦ gorinnNet witnessParams (lift t)) _ ρ
      rw [hlift_smul]; simpa only [Function.comp_def, id_eq, one_smul] using hcomp
    rw [hhas.deriv, fderiv_gorinnNet_apply]
    refine Finset.sum_pos (fun l _ ↦ ?_) Finset.univ_nonempty
    set z := (∑ d : Fin 2, (witnessParams.dirs l).ofLp d * (ρ • e0) d) + witnessParams.biases l
    have hw : 0 < witnessParams.weights l := by rw [witnessParams_weights]; positivity
    have hdot : ∑ d : Fin 2, (witnessParams.dirs l).ofLp d * e0 d = 1 := by
      rw [Fin.sum_univ_two]; simp [e0, witnessParams_dirs]
    rw [hdot, mul_one]
    exact mul_pos hw (mul_pos (logisticSigmoid_pos z) (sub_pos.mpr (logisticSigmoid_lt_one z)))
  exact secantClosureRoeMatrix_isRoeMatrixOn_pw (fun _ _ ↦ hN_c1.contDiffAt) hN_deriv

end CityAndGoRINNs
end Papers.arxiv_2410_22193
