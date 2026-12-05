/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renebeth B. Payod, Vasil A. Saroka, "On a
   solution to the Dirac equation with a triangular potential well", arXiv:2409.04595,
   https://arxiv.org/abs/2409.04595, DOI: https://doi.org/10.1063/5.0214567. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2409_04595.ElectricFieldODE
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Normalized Electric-Field Spinor Modes and Dispersion Relation

Formalization of Section II (`\label{sec:Analytical solutions}`, lines 250–300) of
`manuscript.tex`: boundary elimination, ratio-free mode profile
$M(\xi)$, normalized electric-field spinors (`electricModeSpinor`), unit $L^2([-L/2, L/2])$
normalization, dispersion determinant `rvDispersionDet`, complete spectral equivalence at $F \neq
0$,
equivalence with Eq. (25) when $R(\xi_1) \neq 0$, regularizing phase reality identity, and joint
non-vacuity witness.

## Formalization Notes

1. `manuscript.tex` line 297 omits the $\pm$ sign
   in $\exp(\pm i F (\xi_1^2 + \xi_2^2) / 2)$; valley $\mathbf{K}'$ requires $-$ to cancel the
   determinant's phase, as proved in `im_cexp_mul_rvDispersionDet_eq_zero`.
-/

public section

open Complex MeasureTheory
open scoped ComplexConjugate RealInnerProductSpace

namespace Papers.arxiv_2409_04595

private lemma hasDerivAt_sin_quad (c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.sin ((t : ℂ) ^ 2 / 2 - c))
      ((x : ℂ) * Complex.cos ((x : ℂ) ^ 2 / 2 - c)) x := by
  have h1 : HasDerivAt (fun z : ℂ ↦ z ^ 2 / 2 - c) ((2 * (x : ℂ)) / 2 - 0) (x : ℂ) :=
    (((hasDerivAt_pow 2 (x : ℂ)).div_const 2).sub_const c).congr_deriv (by ring)
  simpa [mul_comm] using (h1.csin.comp_ofReal).congr_deriv (by ring)

private lemma hasDerivAt_cos_quad (c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.cos ((t : ℂ) ^ 2 / 2 - c))
      (-(x : ℂ) * Complex.sin ((x : ℂ) ^ 2 / 2 - c)) x := by
  have h1 : HasDerivAt (fun z : ℂ ↦ z ^ 2 / 2 - c) ((2 * (x : ℂ)) / 2 - 0) (x : ℂ) :=
    (((hasDerivAt_pow 2 (x : ℂ)).div_const 2).sub_const c).congr_deriv (by ring)
  simpa [mul_comm] using (h1.ccos.comp_ofReal).congr_deriv (by ring)
section BoundaryConditionsNormalization

/-- Ratio-free combined mode profile
$M_v(F, \kappa_y, \varepsilon, L, \xi) = R(\xi_1) V(\xi) - V(\xi_1) R(\xi)$
where $\xi_1 = \varepsilon / F + L / 2$, avoiding division by $R(\xi_1)$ at isolated zeros. -/
noncomputable def modeProfileM (v : Valley) (F κ_y ε L : ℝ) (ξ : ℝ) : ℂ :=
  let μv := (v.sign : ℂ) * rvParamMu κ_y; let νv := (v.sign : ℂ) * rvParamNu F
  let lam := rvParamLambda F κ_y; let ξ₁ : ℂ := (xiUpper F ε L : ℂ)
  rvR ξ₁ μv νv lam * rvV (ξ : ℂ) μv νv lam - rvV ξ₁ μv νv lam * rvR (ξ : ℂ) μv νv lam
/-- Defining formula for `Papers.arxiv_2409_04595.modeProfileM`. -/
theorem modeProfileM_def (v : Valley) (F κ_y ε L : ℝ) (ξ : ℝ) :
    modeProfileM v F κ_y ε L ξ = let μv := (v.sign : ℂ) * rvParamMu κ_y
      let νv := (v.sign : ℂ) * rvParamNu F; let lam := rvParamLambda F κ_y
      let ξ₁ : ℂ := (xiUpper F ε L : ℂ)
      rvR ξ₁ μv νv lam * rvV (ξ : ℂ) μv νv lam - rvV ξ₁ μv νv lam * rvR (ξ : ℂ) μv νv lam := (rfl)
@[simp] theorem modeProfileM_xiUpper (v : Valley) (F κ_y ε L : ℝ) :
    modeProfileM v F κ_y ε L (xiUpper F ε L) = 0 := by rw [modeProfileM_def]; ring
/-- Relation `\label{eq:DiracEquation4GNRSingleComponentphiBEfieldCrelation}`: when
$\psi_v(L/2; c_1, c_2)_1 = 0$ and $R(\xi_1) \neq 0$,
$c_1 = - c_2 V(\xi_1) / R(\xi_1)$. -/
theorem c1_eq_neg_c2_mul_div_of_bc_upper {v : Valley} {F κ_y ε L : ℝ} {c₁ c₂ : ℂ}
    (hbc : rvFieldSpinor v F κ_y ε c₁ c₂ (L / 2) 1 = 0)
    (hR : rvR (xiUpper F ε L : ℂ) ((v.sign : ℂ) * rvParamMu κ_y)
      ((v.sign : ℂ) * rvParamNu F) (rvParamLambda F κ_y) ≠ 0) :
    c₁ = -c₂ * (rvV (xiUpper F ε L : ℂ) ((v.sign : ℂ) * rvParamMu κ_y)
        ((v.sign : ℂ) * rvParamNu F) (rvParamLambda F κ_y) /
      rvR (xiUpper F ε L : ℂ) ((v.sign : ℂ) * rvParamMu κ_y)
        ((v.sign : ℂ) * rvParamNu F) (rvParamLambda F κ_y)) := by
  rw [rvFieldSpinor_apply_one_eq_rvR_rvV, shiftedCoord_upper, mul_eq_zero] at hbc
  field_simp [hR]; linear_combination hbc.resolve_left (Complex.exp_ne_zero _)
/-- Relation `\label{eq:DiracEquation4GNRSingleComponentphiBEfieldCrelation1}`: when
$\psi_v(-L/2; c_1, c_2)_1 = 0$ and $R(\xi_2) \neq 0$,
$c_1 = - c_2 V(\xi_2) / R(\xi_2)$. -/
theorem c1_eq_neg_c2_mul_div_of_bc_lower {v : Valley} {F κ_y ε L : ℝ} {c₁ c₂ : ℂ}
    (hbc : rvFieldSpinor v F κ_y ε c₁ c₂ (-L / 2) 1 = 0)
    (hR : rvR (xiLower F ε L : ℂ) ((v.sign : ℂ) * rvParamMu κ_y)
      ((v.sign : ℂ) * rvParamNu F) (rvParamLambda F κ_y) ≠ 0) :
    c₁ = -c₂ * (rvV (xiLower F ε L : ℂ) ((v.sign : ℂ) * rvParamMu κ_y)
        ((v.sign : ℂ) * rvParamNu F) (rvParamLambda F κ_y) /
      rvR (xiLower F ε L : ℂ) ((v.sign : ℂ) * rvParamMu κ_y)
        ((v.sign : ℂ) * rvParamNu F) (rvParamLambda F κ_y)) := by
  rw [rvFieldSpinor_apply_one_eq_rvR_rvV, shiftedCoord_lower, mul_eq_zero] at hbc
  field_simp [hR]; linear_combination hbc.resolve_left (Complex.exp_ne_zero _)
/-- Boundary-eliminated $\phi_B$ formula in terms of $M_v(\xi)$ when
$(c_1, c_2) = (-d V(\xi_1), d R(\xi_1))$. -/
theorem rvFieldSpinor_phiB_eq_modeProfileM (v : Valley) (F κ_y ε L : ℝ) (d : ℂ) (x : ℝ) :
    let μv : ℂ := (v.sign : ℂ) * rvParamMu κ_y
    let νv : ℂ := (v.sign : ℂ) * rvParamNu F
    let lam : ℂ := rvParamLambda F κ_y
    rvFieldSpinor v F κ_y ε (-d * rvV (xiUpper F ε L : ℂ) μv νv lam)
      (d * rvR (xiUpper F ε L : ℂ) μv νv lam) x 1 =
      d * Complex.exp ((v.sign * κ_y : ℂ) * (shiftedCoord F ε x : ℂ) +
        (v.sign : ℂ) * I * (F : ℂ) * (shiftedCoord F ε x : ℂ) ^ 2 / 2) *
        modeProfileM v F κ_y ε L (shiftedCoord F ε x) := by
  dsimp only; rw [rvFieldSpinor_apply_one_eq_rvR_rvV, modeProfileM_def]; ring
/-- Boundary-eliminated $\phi_A$ formula in terms of $M_v(\xi)$ and $M_v'(\xi)$ when
$(c_1, c_2) = (-d V(\xi_1), d R(\xi_1))$, for $F \neq 0$ and $\xi(x) \neq 0$, matching
`\label{eq:DiracEquation4GNRSingleComponentphiAEfieldGenSol}`. -/
theorem rvFieldSpinor_phiA_eq_modeProfileM (v : Valley) {F : ℝ} (hF : F ≠ 0)
    (κ_y ε L : ℝ) (d : ℂ) {x : ℝ} (hξ : shiftedCoord F ε x ≠ 0) :
    let μv := (v.sign : ℂ) * rvParamMu κ_y; let νv := (v.sign : ℂ) * rvParamNu F
    let lam := rvParamLambda F κ_y
    rvFieldSpinor v F κ_y ε (-d * rvV (xiUpper F ε L : ℂ) μv νv lam)
        (d * rvR (xiUpper F ε L : ℂ) μv νv lam) x 0 =
      (-I / (localPotential F ε x : ℂ)) * d *
        Complex.exp ((v.sign * κ_y : ℂ) * (shiftedCoord F ε x : ℂ) +
          (v.sign : ℂ) * I * (F : ℂ) * (shiftedCoord F ε x : ℂ) ^ 2 / 2) *
        (deriv (fun t : ℝ ↦ modeProfileM v F κ_y ε L t) (shiftedCoord F ε x) +
          (v.sign : ℂ) * I * (localPotential F ε x : ℂ) *
            modeProfileM v F κ_y ε L (shiftedCoord F ε x)) := by
  let ξ := shiftedCoord F ε x; let μv := (v.sign : ℂ) * rvParamMu κ_y
  let νv := (v.sign : ℂ) * rvParamNu F; let lam := rvParamLambda F κ_y
  let R₁ := rvR (xiUpper F ε L : ℂ) μv νv lam; let V₁ := rvV (xiUpper F ε L : ℂ) μv νv lam
  have hM_deriv : deriv (fun t : ℝ ↦ modeProfileM v F κ_y ε L t) ξ =
      R₁ * deriv (fun w ↦ rvV w μv νv lam) (ξ : ℂ) -
        V₁ * deriv (fun w ↦ rvR w μv νv lam) (ξ : ℂ) := by
    rw [show (fun t : ℝ ↦ modeProfileM v F κ_y ε L t) =
      fun t : ℝ ↦ R₁ * rvV (t : ℂ) μv νv lam - V₁ * rvR (t : ℂ) μv νv lam from
      funext fun t ↦ modeProfileM_def v F κ_y ε L t]
    exact (((((differentiable_rvV μv νv lam (ξ : ℂ)).hasDerivAt.comp_ofReal).const_mul R₁).sub
      (((differentiable_rvR μv νv lam (ξ : ℂ)).hasDerivAt.comp_ofReal).const_mul V₁))).deriv
  dsimp only
  rw [rvFieldSpinor_apply_zero_eq_deriv_rvR_rvV v hF κ_y ε (-d * V₁) (d * R₁) hξ, hM_deriv,
    modeProfileM_def]
  ring
/-- Hard-wall boundary condition equivalence for the boundary-eliminated spinor in terms of
$M_v(\xi_2) = 0$. -/
theorem satisfiesHardWallBC_rvFieldSpinor_iff_modeProfileM (v : Valley) (F κ_y ε L : ℝ)
    {d : ℂ} (hd : d ≠ 0) :
    let μv := (v.sign : ℂ) * rvParamMu κ_y; let νv := (v.sign : ℂ) * rvParamNu F
    let lam := rvParamLambda F κ_y
    SatisfiesHardWallBC L
      (rvFieldSpinor v F κ_y ε (-d * rvV (xiUpper F ε L : ℂ) μv νv lam)
        (d * rvR (xiUpper F ε L : ℂ) μv νv lam)) ↔
    modeProfileM v F κ_y ε L (xiLower F ε L) = 0 := by
  dsimp only; rw [satisfiesHardWallBC_iff, rvFieldSpinor_phiB_eq_modeProfileM,
    rvFieldSpinor_phiB_eq_modeProfileM, shiftedCoord_lower, shiftedCoord_upper,
    modeProfileM_xiUpper, mul_zero]
  simp only [and_true, mul_eq_zero, Complex.exp_ne_zero, or_false, hd, false_or]
/-- Non-normalized boundary-eliminated electric-field spinor $\tilde{\Psi}_v(x)$ for parameter
`(v, F, κ_y, ε, L)` obtained by setting $(c_1, c_2) = (-V(\xi_1), R(\xi_1))$ in `rvFieldSpinor`.
-/
noncomputable def electricModeUnnorm (v : Valley) (F κ_y ε L : ℝ) (x : ℝ) : Fin 2 → ℂ :=
  let μv := (v.sign : ℂ) * rvParamMu κ_y; let νv := (v.sign : ℂ) * rvParamNu F
  let lam := rvParamLambda F κ_y
  rvFieldSpinor v F κ_y ε (-rvV (xiUpper F ε L : ℂ) μv νv lam)
    (rvR (xiUpper F ε L : ℂ) μv νv lam) x
/-- Defining formula for `Papers.arxiv_2409_04595.electricModeUnnorm`. -/
theorem electricModeUnnorm_def (v : Valley) (F κ_y ε L : ℝ) (x : ℝ) :
    electricModeUnnorm v F κ_y ε L x = let μv := (v.sign : ℂ) * rvParamMu κ_y
      let νv := (v.sign : ℂ) * rvParamNu F; let lam := rvParamLambda F κ_y
      rvFieldSpinor v F κ_y ε (-rvV (xiUpper F ε L : ℂ) μv νv lam)
        (rvR (xiUpper F ε L : ℂ) μv νv lam) x := (rfl)
/-- Real $L^2([-L/2, L/2])$ normalization constant $C = (\int_{-L/2}^{L/2}
\|\tilde{\Psi}_v(x)\|^2 \, dx)^{-1/2}$. -/
noncomputable def electricModeNormConst (v : Valley) (F κ_y ε L : ℝ) : ℝ :=
  (∫ x in (-L / 2)..(L / 2), spinorNormSq (electricModeUnnorm v F κ_y ε L) x) ^ (-(1 / 2 : ℝ))
/-- Defining formula for `Papers.arxiv_2409_04595.electricModeNormConst`. -/
theorem electricModeNormConst_def (v : Valley) (F κ_y ε L : ℝ) :
    electricModeNormConst v F κ_y ε L = (∫ x in (-L / 2)..(L / 2),
      spinorNormSq (electricModeUnnorm v F κ_y ε L) x) ^ (-(1 / 2 : ℝ)) := (rfl)
/-- Normalized electric-field valley Dirac eigenmode $\psi_v(x) = C \tilde{\Psi}_v(x)$ on the
planar stripe. -/
noncomputable def electricModeSpinor (v : Valley) (F κ_y ε L : ℝ) (x : ℝ) : Fin 2 → ℂ :=
  (electricModeNormConst v F κ_y ε L : ℂ) • electricModeUnnorm v F κ_y ε L x
/-- Defining formula for `Papers.arxiv_2409_04595.electricModeSpinor`. -/
theorem electricModeSpinor_def (v : Valley) (F κ_y ε L : ℝ) (x : ℝ) :
    electricModeSpinor v F κ_y ε L x =
      (electricModeNormConst v F κ_y ε L : ℂ) • electricModeUnnorm v F κ_y ε L x := (rfl)
/-- Normalized four-component $(3+1)$-dimensional Dirac wavefunction
$\Psi_v(t, x, y, z) = \mathrm{embedValleySpinor}\ v\ \kappa_y\ \varepsilon\
(\mathrm{electricModeSpinor}\ v\ F\ \kappa_y\ \varepsilon\ L)$. -/
noncomputable def electricModeWavefunction (v : Valley) (F κ_y ε L : ℝ) (x : Fin 4 → ℝ) :
    Fin 2 ⊕ Fin 2 → ℂ := embedValleySpinor v κ_y ε (electricModeSpinor v F κ_y ε L) x
/-- Defining formula for `Papers.arxiv_2409_04595.electricModeWavefunction`. -/
theorem electricModeWavefunction_def (v : Valley) (F κ_y ε L : ℝ) (x : Fin 4 → ℝ) :
    electricModeWavefunction v F κ_y ε L x =
      embedValleySpinor v κ_y ε (electricModeSpinor v F κ_y ε L) x := (rfl)
private lemma continuous_rvFieldSpinor (v : Valley) (F κ_y ε : ℝ) (c₁ c₂ : ℂ) :
    Continuous (rvFieldSpinor v F κ_y ε c₁ c₂) := by
  rw [continuous_pi_iff]; intro i
  let μv : ℂ := (v.sign : ℂ) * rvParamMu κ_y
  let νv : ℂ := (v.sign : ℂ) * rvParamNu F
  let lam : ℂ := rvParamLambda F κ_y
  have hcξ : Continuous (fun x : ℝ ↦ (shiftedCoord F ε x : ℂ)) := by
    rw [show shiftedCoord F ε = fun x ↦ ε / F + x from funext (shiftedCoord_def F ε)]
    exact Complex.continuous_ofReal.comp (continuous_const.add continuous_id)
  have hcS := (differentiable_rvSeries μv νv lam c₁ c₂).continuous.comp hcξ
  have hcD := (differentiable_rvDerivDivZ μv νv lam c₁ c₂).continuous.comp hcξ
  have hcE : Continuous (fun x : ℝ ↦ Complex.exp ((v.sign * κ_y : ℂ) * (shiftedCoord F ε x : ℂ) +
      (v.sign : ℂ) * I * (F : ℂ) * (shiftedCoord F ε x : ℂ) ^ 2 / 2)) :=
    Complex.continuous_exp.comp ((continuous_const.mul hcξ).add
      ((continuous_const.mul (hcξ.pow 2)).div_const 2))
  fin_cases i
  · change Continuous (fun x ↦ rvFieldSpinor v F κ_y ε c₁ c₂ x 0)
    simp only [rvFieldSpinor_apply_zero]
    exact (continuous_const.mul hcE).mul (hcD.add (continuous_const.mul hcS))
  · change Continuous (fun x ↦ rvFieldSpinor v F κ_y ε c₁ c₂ x 1)
    simp only [rvFieldSpinor_apply_one]; exact hcE.mul hcS
/-- `spinorNormSq (electricModeUnnorm v F κ_y ε L)` is continuous and hence interval-integrable
on $[-L/2, L/2]$. -/
theorem intervalIntegrable_spinorNormSq_electricModeUnnorm (v : Valley) (F κ_y ε L : ℝ) :
    IntervalIntegrable (spinorNormSq (electricModeUnnorm v F κ_y ε L)) volume (-L / 2) (L / 2) := by
  have hc := continuous_rvFieldSpinor v F κ_y ε
    (-rvV (xiUpper F ε L : ℂ) ((v.sign : ℂ) * rvParamMu κ_y)
      ((v.sign : ℂ) * rvParamNu F) (rvParamLambda F κ_y))
    (rvR (xiUpper F ε L : ℂ) ((v.sign : ℂ) * rvParamMu κ_y)
      ((v.sign : ℂ) * rvParamNu F) (rvParamLambda F κ_y))
  refine Continuous.intervalIntegrable ?_ _ _
  rw [show spinorNormSq (electricModeUnnorm v F κ_y ε L) =
      fun x ↦ ‖electricModeUnnorm v F κ_y ε L x 0‖ ^ 2 +
        ‖electricModeUnnorm v F κ_y ε L x 1‖ ^ 2 from funext (spinorNormSq_def _)]
  exact (((continuous_apply 0).comp hc).norm.pow 2).add (((continuous_apply 1).comp hc).norm.pow 2)
/-- `spinorNormSq (electricModeSpinor v F κ_y ε L)` is interval-integrable on $[-L/2, L/2]$. -/
theorem intervalIntegrable_spinorNormSq_electricModeSpinor (v : Valley) (F κ_y ε L : ℝ) :
    IntervalIntegrable (spinorNormSq (electricModeSpinor v F κ_y ε L)) volume (-L / 2) (L / 2) := by
  rw [show spinorNormSq (electricModeSpinor v F κ_y ε L) = fun x ↦
      (electricModeNormConst v F κ_y ε L) ^ 2 * spinorNormSq (electricModeUnnorm v F κ_y ε L) x
    from funext fun x ↦ by
      change spinorNormSq (fun t ↦ (electricModeNormConst v F κ_y ε L : ℂ) •
        electricModeUnnorm v F κ_y ε L t) x = _
      rw [spinorNormSq_smul]; simp [Complex.norm_real]]
  exact (intervalIntegrable_spinorNormSq_electricModeUnnorm v F κ_y ε L).const_mul _
private lemma rv_xiUpper_not_both_zero (v : Valley) {F : ℝ} (hF : F ≠ 0) (κ_y ε L : ℝ) :
    -rvV (xiUpper F ε L : ℂ) ((v.sign : ℂ) * rvParamMu κ_y)
        ((v.sign : ℂ) * rvParamNu F) (rvParamLambda F κ_y) ≠ 0 ∨
      rvR (xiUpper F ε L : ℂ) ((v.sign : ℂ) * rvParamMu κ_y)
        ((v.sign : ℂ) * rvParamNu F) (rvParamLambda F κ_y) ≠ 0 := by
  by_contra! hzero
  have hW := wronskian_rvFieldSpinor_basis v hF κ_y ε (L / 2)
  have hR0 : rvFieldSpinor v F κ_y ε 1 0 (L / 2) 1 = 0 := by
    rw [rvFieldSpinor_apply_one_eq_rvR_rvV, shiftedCoord_upper]; simp [hzero.2]
  have hV0 : rvFieldSpinor v F κ_y ε 0 1 (L / 2) 1 = 0 := by
    rw [rvFieldSpinor_apply_one_eq_rvR_rvV, shiftedCoord_upper]; simp [neg_eq_zero.mp hzero.1]
  rw [hR0, hV0] at hW; simp only [mul_zero, zero_mul, sub_self] at hW
  exact div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hF) hW.symm
private lemma electricModeUnnorm_ne_zero (v : Valley) {F : ℝ} (hF : F ≠ 0) (κ_y ε L x : ℝ) :
    electricModeUnnorm v F κ_y ε L x ≠ 0 := by
  have hne_coeff := rv_xiUpper_not_both_zero v hF κ_y ε L
  have hsol : SolvesValleyDirac v F κ_y ε (electricModeUnnorm v F κ_y ε L) :=
    solvesValleyDirac_rvFieldSpinor v hF κ_y ε _ _
  intro hx
  have h0 := congrFun (hsol.eq_zero_of_apply_eq_zero hx) (-(ε / F))
  change electricModeUnnorm v F κ_y ε L (-(ε / F)) = 0 at h0
  rw [electricModeUnnorm_def, rvFieldSpinor_at_origin v hF] at h0
  have hc1 : -rvV (xiUpper F ε L : ℂ) ((v.sign : ℂ) * rvParamMu κ_y)
      ((v.sign : ℂ) * rvParamNu F) (rvParamLambda F κ_y) = 0 := by simpa using congrFun h0 1
  have h00 := congrFun h0 0
  simp only [Matrix.cons_val_zero, Pi.zero_apply, hc1, mul_zero, add_zero, mul_eq_zero,
    div_eq_zero_iff, neg_eq_zero, OfNat.ofNat_ne_zero, Complex.I_ne_zero, or_self,
    Complex.ofReal_eq_zero, hF, false_or] at h00
  exact hne_coeff.elim (fun h ↦ h hc1) (fun h ↦ h h00)
/-- Strict positivity of the unnormalized $L^2([-L/2, L/2])$ norm integral and hence of
`electricModeNormConst` whenever $0 < L$ and $F \neq 0$. -/
theorem electricModeNormConst_pos (v : Valley) {F : ℝ} (hF : F ≠ 0) (κ_y ε : ℝ) {L : ℝ}
    (hL : 0 < L) : 0 < electricModeNormConst v F κ_y ε L := by
  rw [electricModeNormConst_def]
  refine Real.rpow_pos_of_pos (intervalIntegral.intervalIntegral_pos_of_pos
    (intervalIntegrable_spinorNormSq_electricModeUnnorm v F κ_y ε L)
    (fun x ↦ lt_of_le_of_ne (spinorNormSq_nonneg _ x) fun heq ↦
      electricModeUnnorm_ne_zero v hF κ_y ε L x ((spinorNormSq_eq_zero_iff _ x).mp heq.symm))
    (by linarith)) _
/-- **Unit $L^2([-L/2, L/2])$ normalization of `electricModeSpinor`**: for $F \neq 0$ and $0 < L$,
$\int_{-L/2}^{L/2} \|\psi_v(x)\|^2 \, dx = 1$. -/
theorem integral_spinorNormSq_electricModeSpinor (v : Valley) {F : ℝ} (hF : F ≠ 0) (κ_y ε : ℝ)
    {L : ℝ} (hL : 0 < L) :
    ∫ x in (-L / 2)..(L / 2), spinorNormSq (electricModeSpinor v F κ_y ε L) x = 1 := by
  let I₀ : ℝ := ∫ x in (-L / 2)..(L / 2), spinorNormSq (electricModeUnnorm v F κ_y ε L) x
  have hI₀_pos : 0 < I₀ := intervalIntegral.intervalIntegral_pos_of_pos
    (intervalIntegrable_spinorNormSq_electricModeUnnorm v F κ_y ε L)
    (fun x ↦ lt_of_le_of_ne (spinorNormSq_nonneg _ x) fun heq ↦
      electricModeUnnorm_ne_zero v hF κ_y ε L x ((spinorNormSq_eq_zero_iff _ x).mp heq.symm))
    (by linarith)
  rw [show spinorNormSq (electricModeSpinor v F κ_y ε L) = fun x ↦
      (electricModeNormConst v F κ_y ε L) ^ 2 * spinorNormSq (electricModeUnnorm v F κ_y ε L) x
    from funext fun x ↦ by
      change spinorNormSq (fun t ↦ (electricModeNormConst v F κ_y ε L : ℂ) •
        electricModeUnnorm v F κ_y ε L t) x = _
      rw [spinorNormSq_smul]; simp [Complex.norm_real], intervalIntegral.integral_const_mul]
  have hC_sq : (electricModeNormConst v F κ_y ε L) ^ 2 = I₀⁻¹ := by
    rw [electricModeNormConst_def]
    change (I₀ ^ (-(1 / 2 : ℝ))) ^ (2 : ℕ) = I₀⁻¹
    rw [← Real.rpow_natCast, ← Real.rpow_mul hI₀_pos.le]; norm_num; rw [Real.rpow_neg_one]
  rw [hC_sq, inv_mul_cancel₀ hI₀_pos.ne']
/-- Whenever $F \neq 0$ and the boundary profile vanishes at $\xi_2$ ($M_v(\xi_2) = 0$),
`electricModeSpinor v F κ_y ε L` is a confined valley Dirac mode (`IsValleyDiracMode`), and
`electricModeWavefunction v F κ_y ε L` solves the full $(3+1)$-dimensional covariant Dirac
equation `SolvesCovariantDirac F`. -/
theorem isValleyDiracMode_electricModeSpinor (v : Valley) {F : ℝ} (hF : F ≠ 0) (κ_y ε L : ℝ)
    (hdisp : modeProfileM v F κ_y ε L (xiLower F ε L) = 0) :
    IsValleyDiracMode v F κ_y ε L (electricModeSpinor v F κ_y ε L) ∧
      SolvesCovariantDirac F (electricModeWavefunction v F κ_y ε L) := by
  have hsol_u := solvesValleyDirac_rvFieldSpinor v hF κ_y ε
    (-rvV (xiUpper F ε L : ℂ) ((v.sign : ℂ) * rvParamMu κ_y)
      ((v.sign : ℂ) * rvParamNu F) (rvParamLambda F κ_y))
    (rvR (xiUpper F ε L : ℂ) ((v.sign : ℂ) * rvParamMu κ_y)
      ((v.sign : ℂ) * rvParamNu F) (rvParamLambda F κ_y))
  have hbc_u : SatisfiesHardWallBC L (electricModeUnnorm v F κ_y ε L) := by
    simpa [electricModeUnnorm] using
      (satisfiesHardWallBC_rvFieldSpinor_iff_modeProfileM v F κ_y ε L one_ne_zero).mpr hdisp
  have hmode_body : SolvesValleyDirac v F κ_y ε (electricModeSpinor v F κ_y ε L) ∧
      SatisfiesHardWallBC L (electricModeSpinor v F κ_y ε L) := by
    rw [show electricModeSpinor v F κ_y ε L = fun x ↦
        (electricModeNormConst v F κ_y ε L : ℂ) • electricModeUnnorm v F κ_y ε L x from
      funext (electricModeSpinor_def v F κ_y ε L)]
    exact ⟨hsol_u.smul _, hbc_u.smul _⟩
  exact ⟨(isValleyDiracMode_iff v F κ_y ε L _).mpr hmode_body, by
    rw [show electricModeWavefunction v F κ_y ε L =
        embedValleySpinor v κ_y ε (electricModeSpinor v F κ_y ε L) from
      funext (electricModeWavefunction_def v F κ_y ε L)]
    exact (solvesCovariantDirac_embedValleySpinor_iff v F κ_y ε _).mpr hmode_body.1⟩

end BoundaryConditionsNormalization

section DispersionRelation

/-- Exact ratio-free dispersion determinant for the electric-field Dirac stripe:
$\Delta_v(F, \kappa_y, \varepsilon, L) = R(\xi_1) V(\xi_2) - R(\xi_2) V(\xi_1)$, matching
`\label{eq:DiracEquation4GNRDispersionRelation}` and equal to `modeProfileM` at $\xi_2$. -/
noncomputable def rvDispersionDet (v : Valley) (F κ_y ε L : ℝ) : ℂ :=
  let μv := (v.sign : ℂ) * rvParamMu κ_y; let νv := (v.sign : ℂ) * rvParamNu F
  let lam := rvParamLambda F κ_y
  rvR (xiUpper F ε L : ℂ) μv νv lam * rvV (xiLower F ε L : ℂ) μv νv lam -
    rvR (xiLower F ε L : ℂ) μv νv lam * rvV (xiUpper F ε L : ℂ) μv νv lam
/-- Defining formula for `Papers.arxiv_2409_04595.rvDispersionDet`. -/
theorem rvDispersionDet_def (v : Valley) (F κ_y ε L : ℝ) :
    rvDispersionDet v F κ_y ε L = let μv := (v.sign : ℂ) * rvParamMu κ_y
      let νv := (v.sign : ℂ) * rvParamNu F; let lam := rvParamLambda F κ_y
      rvR (xiUpper F ε L : ℂ) μv νv lam * rvV (xiLower F ε L : ℂ) μv νv lam -
        rvR (xiLower F ε L : ℂ) μv νv lam * rvV (xiUpper F ε L : ℂ) μv νv lam := (rfl)
/-- `modeProfileM v F κ_y ε L (xiLower F ε L)` equals `rvDispersionDet v F κ_y ε L`. -/
theorem modeProfileM_xiLower_eq_rvDispersionDet (v : Valley) (F κ_y ε L : ℝ) :
    modeProfileM v F κ_y ε L (xiLower F ε L) = rvDispersionDet v F κ_y ε L := by
  rw [modeProfileM_def, rvDispersionDet_def]; ring
/-- **Complete spectral equivalence at $F \neq 0$**: there exists a nontrivial confined valley
Dirac mode (`IsValleyDiracMode v F κ_y ε L ψ` with `ψ ≠ 0`) if and only if the exact dispersion
determinant `rvDispersionDet v F κ_y ε L` vanishes. -/
theorem exists_nontrivial_isValleyDiracMode_iff_rvDispersionDet (v : Valley) {F : ℝ} (hF : F ≠ 0)
    (κ_y ε L : ℝ) :
    (∃ ψ : ℝ → Fin 2 → ℂ, IsValleyDiracMode v F κ_y ε L ψ ∧ ψ ≠ 0) ↔
      rvDispersionDet v F κ_y ε L = 0 := by
  let μv := (v.sign : ℂ) * rvParamMu κ_y; let νv := (v.sign : ℂ) * rvParamNu F
  let lam := rvParamLambda F κ_y
  let R₁ := rvR (xiUpper F ε L : ℂ) μv νv lam; let V₁ := rvV (xiUpper F ε L : ℂ) μv νv lam
  let R₂ := rvR (xiLower F ε L : ℂ) μv νv lam; let V₂ := rvV (xiLower F ε L : ℂ) μv νv lam
  constructor
  · rintro ⟨ψ, hmode, hne⟩
    obtain ⟨hsol, hbc⟩ := (isValleyDiracMode_iff v F κ_y ε L ψ).mp hmode
    obtain ⟨c₁, c₂, rfl⟩ := (solvesValleyDirac_iff_exists_rvFieldSpinor v hF κ_y ε ψ).mp hsol
    have hcoeff : c₁ ≠ 0 ∨ c₂ ≠ 0 := by
      by_contra! hc; rcases hc with ⟨rfl, rfl⟩; apply hne
      exact funext fun x ↦ by simpa using rvFieldSpinor_smul v F κ_y ε 0 0 0 x
    have hbc' := (satisfiesHardWallBC_iff L _).mp hbc
    have hbc_l : c₁ * R₂ + c₂ * V₂ = 0 := by
      have hl := hbc'.1
      rw [rvFieldSpinor_apply_one_eq_rvR_rvV, shiftedCoord_lower, mul_eq_zero] at hl
      exact hl.resolve_left (Complex.exp_ne_zero _)
    have hbc_u : c₁ * R₁ + c₂ * V₁ = 0 := by
      have hu := hbc'.2
      rw [rvFieldSpinor_apply_one_eq_rvR_rvV, shiftedCoord_upper, mul_eq_zero] at hu
      exact hu.resolve_left (Complex.exp_ne_zero _)
    rw [rvDispersionDet_def]
    rcases hcoeff with hc1 | hc2
    · exact (mul_eq_zero.mp (show c₁ * (R₁ * V₂ - R₂ * V₁) = 0 by
        linear_combination V₂ * hbc_u - V₁ * hbc_l)).resolve_left hc1
    · exact (mul_eq_zero.mp (show c₂ * (R₁ * V₂ - R₂ * V₁) = 0 by
        linear_combination R₁ * hbc_l - R₂ * hbc_u)).resolve_left hc2
  · intro hdet
    have hM : modeProfileM v F κ_y ε L (xiLower F ε L) = 0 := by
      rwa [modeProfileM_xiLower_eq_rvDispersionDet]
    refine ⟨electricModeUnnorm v F κ_y ε L, (isValleyDiracMode_iff v F κ_y ε L _).mpr
      ⟨solvesValleyDirac_rvFieldSpinor v hF κ_y ε _ _, by
        simpa [electricModeUnnorm] using
          (satisfiesHardWallBC_rvFieldSpinor_iff_modeProfileM v F κ_y ε L one_ne_zero).mpr hM⟩,
      fun hz ↦ electricModeUnnorm_ne_zero v hF κ_y ε L 0 (congrFun hz 0)⟩
/-- Equivalence between `rvDispersionDet v F κ_y ε L = 0` and the literal factored dispersion
equation `\label{eq:DiracEquation4GNRDispersionRelation}` with
`M_paper(\xi_2) = M_v(\xi_2) / R(\xi_1)`
when $R(\xi_1) \neq 0$. -/
theorem rvDispersionDet_eq_zero_iff_eq25 (v : Valley) (F κ_y ε L : ℝ)
    (hR₁ : rvR (xiUpper F ε L : ℂ) ((v.sign : ℂ) * rvParamMu κ_y)
      ((v.sign : ℂ) * rvParamNu F) (rvParamLambda F κ_y) ≠ 0) :
    rvDispersionDet v F κ_y ε L = 0 ↔
      Complex.exp ((v.sign : ℂ) * I * (F : ℂ) *
          ((xiUpper F ε L : ℂ) ^ 2 + (xiLower F ε L : ℂ) ^ 2) / 2) *
        ((modeProfileM v F κ_y ε L (xiLower F ε L) /
          rvR (xiUpper F ε L : ℂ) ((v.sign : ℂ) * rvParamMu κ_y)
            ((v.sign : ℂ) * rvParamNu F) (rvParamLambda F κ_y)) *
          rvR (xiUpper F ε L : ℂ) ((v.sign : ℂ) * rvParamMu κ_y)
            ((v.sign : ℂ) * rvParamNu F) (rvParamLambda F κ_y)) = 0 := by
  rw [div_mul_cancel₀ _ hR₁, modeProfileM_xiLower_eq_rvDispersionDet, mul_eq_zero]
  exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left (Complex.exp_ne_zero _)⟩
/-- **Regularizing phase reality identity** (repaired
`\label{eq:DiracEquation4GNRDispersionRelation}`): for every valley `v` and real `(F, κ_y, ε, L)`,
the phase-dressed dispersion determinant
$\exp(\mathrm{sign}(v) i F (\xi_1^2 + \xi_2^2) / 2) \, \Delta_v(F, \kappa_y, \varepsilon, L)$
has vanishing imaginary part (i.e., is purely real). -/
theorem im_cexp_mul_rvDispersionDet_eq_zero (v : Valley) (F κ_y ε L : ℝ) :
    (Complex.exp ((v.sign : ℂ) * I * (F : ℂ) *
        ((xiUpper F ε L : ℂ) ^ 2 + (xiLower F ε L : ℂ) ^ 2) / 2) *
      rvDispersionDet v F κ_y ε L).im = 0 := by
  by_cases hF : F = 0
  · subst hF
    let μv : ℂ := (v.sign : ℂ) * rvParamMu κ_y
    have hconj_μ : starRingEnd ℂ μv = μv := by simp [μv]
    have hν0 : (v.sign : ℂ) * rvParamNu 0 = 0 := by simp [rvParamNu_def]
    have hlam0 : rvParamLambda 0 κ_y = 0 := by simp [rvParamLambda_def]
    have hdet_conj : starRingEnd ℂ (rvDispersionDet v 0 κ_y ε L) =
        rvDispersionDet v 0 κ_y ε L := by
      rw [rvDispersionDet_def, hν0, hlam0]
      simp [rvR_conj, rvV_conj, Complex.conj_ofReal]
    simpa using Complex.conj_eq_iff_im.mp hdet_conj
  · let ψR := rvFieldSpinor v F κ_y ε 1 0; let ψV := rvFieldSpinor v F κ_y ε 0 1
    let φR : ℝ → Fin 2 → ℂ := fun x ↦ ![-conj (ψR x 0), conj (ψR x 1)]
    let φV : ℝ → Fin 2 → ℂ := fun x ↦ ![-conj (ψV x 0), conj (ψV x 1)]
    have hψR := solvesValleyDirac_rvFieldSpinor v hF κ_y ε 1 0
    have hψV := solvesValleyDirac_rvFieldSpinor v hF κ_y ε 0 1
    let c : ℂ := I * (F : ℂ) * (v.sign : ℂ)
    have hFc : (F : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hF
    have hφV_eq : φV = ψV := by
      apply hψV.neg_conj_zero_conj_one.eq_of_apply_eq hψV (x₀ := -(ε / F))
      rw [rvFieldSpinor_at_origin v hF κ_y ε 0 1]
      ext i; fin_cases i
      · change -(starRingEnd ℂ ((-2 * I / (F : ℂ)) * 1 + (v.sign : ℂ) * 0)) = _
        simp [Complex.conj_I, Complex.conj_ofReal, map_ofNat]; ring
      · simp
    have hφR_eq : φR = fun x ↦ ψR x - c • ψV x := by
      apply hψR.neg_conj_zero_conj_one.eq_of_apply_eq
        (by simpa [sub_eq_add_neg] using hψR.add (hψV.smul (-c))) (x₀ := -(ε / F))
      dsimp only [φR, ψR, ψV]
      rw [rvFieldSpinor_at_origin v hF κ_y ε 1 0, rvFieldSpinor_at_origin v hF κ_y ε 0 1]
      ext i; fin_cases i
      · change -(starRingEnd ℂ ((-2 * I / (F : ℂ)) * 0 + (v.sign : ℂ) * 1)) =
            ((-2 * I / (F : ℂ)) * 0 + (v.sign : ℂ) * 1) -
              c * ((-2 * I / (F : ℂ)) * 1 + (v.sign : ℂ) * 0)
        dsimp only [c]; simp only [mul_zero, zero_add, mul_one, add_zero, Complex.conj_ofReal]
        field_simp [hFc]; rw [Complex.I_sq]; ring
      · simp
    have hconj_V (x : ℝ) : conj (ψV x 1) = ψV x 1 := by
      simpa [φV] using congrFun (congrFun hφV_eq x) 1
    have hconj_R (x : ℝ) : conj (ψR x 1) = ψR x 1 - c * ψV x 1 := by
      simpa [φR, smul_eq_mul] using congrFun (congrFun hφR_eq x) 1
    have him_AB : (ψR (L / 2) 1 * ψV (-L / 2) 1 - ψR (-L / 2) 1 * ψV (L / 2) 1).im = 0 :=
      Complex.conj_eq_iff_im.mp (by
        rw [map_sub, map_mul, map_mul, hconj_R, hconj_R, hconj_V, hconj_V]; ring)
    have hAB_eq : ψR (L / 2) 1 * ψV (-L / 2) 1 - ψR (-L / 2) 1 * ψV (L / 2) 1 =
        ((Real.exp (v.sign * κ_y * (xiUpper F ε L + xiLower F ε L)) : ℝ) : ℂ) *
          (Complex.exp ((v.sign : ℂ) * I * (F : ℂ) *
              ((xiUpper F ε L : ℂ) ^ 2 + (xiLower F ε L : ℂ) ^ 2) / 2) *
            rvDispersionDet v F κ_y ε L) := by
      dsimp only [ψR, ψV]
      rw [rvFieldSpinor_apply_one_eq_rvR_rvV, rvFieldSpinor_apply_one_eq_rvR_rvV,
        rvFieldSpinor_apply_one_eq_rvR_rvV, rvFieldSpinor_apply_one_eq_rvR_rvV,
        shiftedCoord_upper, shiftedCoord_lower, rvDispersionDet_def]
      simp only [one_mul, zero_mul, add_zero, zero_add]
      have hexp_split :
          Complex.exp ((v.sign * κ_y : ℂ) * (xiUpper F ε L : ℂ) +
              (v.sign : ℂ) * I * (F : ℂ) * (xiUpper F ε L : ℂ) ^ 2 / 2) *
            Complex.exp ((v.sign * κ_y : ℂ) * (xiLower F ε L : ℂ) +
              (v.sign : ℂ) * I * (F : ℂ) * (xiLower F ε L : ℂ) ^ 2 / 2) =
          ((Real.exp (v.sign * κ_y * (xiUpper F ε L + xiLower F ε L)) : ℝ) : ℂ) *
            Complex.exp ((v.sign : ℂ) * I * (F : ℂ) *
              ((xiUpper F ε L : ℂ) ^ 2 + (xiLower F ε L : ℂ) ^ 2) / 2) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      let μv := (v.sign : ℂ) * rvParamMu κ_y; let νv := (v.sign : ℂ) * rvParamNu F
      let lam := rvParamLambda F κ_y
      linear_combination (rvR (xiUpper F ε L : ℂ) μv νv lam * rvV (xiLower F ε L : ℂ) μv νv lam -
        rvR (xiLower F ε L : ℂ) μv νv lam * rvV (xiUpper F ε L : ℂ) μv νv lam) * hexp_split
    rw [hAB_eq, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero] at him_AB
    exact (mul_eq_zero.mp him_AB).resolve_left (Real.exp_pos _).ne'
/-- **Joint intended-domain non-vacuity witness** for the electric-field valley Dirac mode API:
there exist genuine nonzero electric field $F = 1 \neq 0$, positive stripe width $L = \pi > 0$,
$\kappa_y = 0$, zero energy $\varepsilon = 0$, and valley `.K` for which:
1. the dispersion determinant `rvDispersionDet .K 1 0 0 Real.pi` vanishes;
2. `electricModeSpinor .K 1 0 0 Real.pi` is a confined `IsValleyDiracMode` with unit $L^2$ norm;
3. `electricModeWavefunction .K 1 0 0 Real.pi` solves `SolvesCovariantDirac 1`; and
4. `electricModeSpinor` is non-degenerate (`spinorNormSq > 0` at $x = 0$). -/
theorem exists_joint_witness_electricModeSpinor :
    ∃ (v : Valley) (F κ_y ε L : ℝ), F ≠ 0 ∧ 0 < L ∧
      rvDispersionDet v F κ_y ε L = 0 ∧
      IsValleyDiracMode v F κ_y ε L (electricModeSpinor v F κ_y ε L) ∧
      SolvesCovariantDirac F (electricModeWavefunction v F κ_y ε L) ∧
      ∫ x in (-L / 2)..(L / 2), spinorNormSq (electricModeSpinor v F κ_y ε L) x = 1 ∧
      0 < spinorNormSq (electricModeSpinor v F κ_y ε L) 0 := by
  have hF : (1 : ℝ) ≠ 0 := one_ne_zero
  have hL : 0 < Real.pi := Real.pi_pos
  have hdisp : rvDispersionDet .K 1 0 0 Real.pi = 0 := by
    let ψ_wit : ℝ → Fin 2 → ℂ := fun x ↦
      ![-I * Complex.cos ((x : ℂ) ^ 2 / 2 - (Real.pi : ℂ) ^ 2 / 8),
        Complex.sin ((x : ℂ) ^ 2 / 2 - (Real.pi : ℂ) ^ 2 / 8)]
    have hsol : SolvesValleyDirac .K 1 0 0 ψ_wit := by
      rw [solvesValleyDirac_iff_components]; intro x
      have hd_cos : HasDerivAt
          (fun t : ℝ ↦ -I * Complex.cos ((t : ℂ) ^ 2 / 2 - (Real.pi : ℂ) ^ 2 / 8))
          (I * (x : ℂ) * Complex.sin ((x : ℂ) ^ 2 / 2 - (Real.pi : ℂ) ^ 2 / 8)) x :=
        ((hasDerivAt_cos_quad ((Real.pi : ℂ) ^ 2 / 8) x).const_mul (-I)).congr_deriv (by ring)
      refine ⟨_, _, hd_cos, hasDerivAt_sin_quad ((Real.pi : ℂ) ^ 2 / 8) x, ?_, ?_⟩
      · simp [ψ_wit]
      · simp only [ψ_wit, Matrix.cons_val_zero, Matrix.cons_val_one, Valley.sign_K,
          Complex.ofReal_zero, mul_zero, zero_mul, zero_add, one_mul]
        calc _ = (x : ℂ) * Complex.cos ((x : ℂ) ^ 2 / 2 - (Real.pi : ℂ) ^ 2 / 8) *
            (1 + Complex.I ^ 2) := by ring
          _ = 0 := by rw [Complex.I_sq]; ring
    have hbc : SatisfiesHardWallBC Real.pi ψ_wit := by
      rw [satisfiesHardWallBC_iff]; dsimp only [ψ_wit, Matrix.cons_val_one]; push_cast
      simp [show ((-Real.pi : ℂ) / 2) ^ 2 / 2 - (Real.pi : ℂ) ^ 2 / 8 = 0 by ring,
        show ((Real.pi : ℂ) / 2) ^ 2 / 2 - (Real.pi : ℂ) ^ 2 / 8 = 0 by ring]
    have hne : ψ_wit ≠ 0 := fun hz ↦ by
      have h00 := congrFun (congrFun hz (Real.pi / 2)) 0
      dsimp only [ψ_wit, Matrix.cons_val_zero, Pi.zero_apply] at h00
      rw [show ((Real.pi / 2 : ℝ) : ℂ) ^ 2 / 2 - (Real.pi : ℂ) ^ 2 / 8 = 0 by push_cast; ring,
        Complex.cos_zero, mul_one, neg_eq_zero] at h00
      exact Complex.I_ne_zero h00
    exact (exists_nontrivial_isValleyDiracMode_iff_rvDispersionDet .K hF 0 0 Real.pi).mp
      ⟨ψ_wit, (isValleyDiracMode_iff .K 1 0 0 Real.pi ψ_wit).mpr ⟨hsol, hbc⟩, hne⟩
  have hM : modeProfileM .K 1 0 0 Real.pi (xiLower 1 0 Real.pi) = 0 := by
    rwa [modeProfileM_xiLower_eq_rvDispersionDet]
  obtain ⟨hmode, hcov⟩ := isValleyDiracMode_electricModeSpinor .K hF 0 0 Real.pi hM
  have hpos_0 : 0 < spinorNormSq (electricModeSpinor .K 1 0 0 Real.pi) 0 := by
    rw [show spinorNormSq (electricModeSpinor .K 1 0 0 Real.pi) 0 =
        (electricModeNormConst .K 1 0 0 Real.pi) ^ 2 *
          spinorNormSq (electricModeUnnorm .K 1 0 0 Real.pi) 0 from by
      change spinorNormSq (fun t ↦ (electricModeNormConst .K 1 0 0 Real.pi : ℂ) •
        electricModeUnnorm .K 1 0 0 Real.pi t) 0 = _
      rw [spinorNormSq_smul]; simp [Complex.norm_real]]
    exact mul_pos (sq_pos_of_pos (electricModeNormConst_pos .K hF 0 0 hL))
      (lt_of_le_of_ne (spinorNormSq_nonneg _ 0) fun heq ↦
        electricModeUnnorm_ne_zero .K hF 0 0 Real.pi 0 ((spinorNormSq_eq_zero_iff _ 0).mp heq.symm))
  exact ⟨.K, 1, 0, 0, Real.pi, hF, hL, hdisp, hmode, hcov,
    integral_spinorNormSq_electricModeSpinor .K hF 0 0 hL, hpos_0⟩

end DispersionRelation

end Papers.arxiv_2409_04595

end
