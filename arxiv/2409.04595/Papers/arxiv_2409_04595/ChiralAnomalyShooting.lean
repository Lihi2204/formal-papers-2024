/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renebeth B. Payod, Vasil A. Saroka, "On a
   solution to the Dirac equation with a triangular potential well", arXiv:2409.04595v1,
   https://arxiv.org/abs/2409.04595, DOI: https://doi.org/10.1063/5.0214567. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04595.ElectricFieldModes
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Real Shooting Spinor and Asymptotic ODE/$L^2$ Estimates for $F \neq 0$

Supporting analytical machinery for the large-$|\kappa_y|$ asymptotics of Section III.C
(`manuscript.tex`, lines 428–430) and Figure 1(b). We construct the real shooting solution
`shootingSpinor F κ_y ε L` normalized to `![1, 0]` at $x = -L/2$, prove reality and its coupled
first-order real ODE system, establish uniform asymptotic integrating-factor estimates on
`shootB F κ_y ε L (L / 2)` as $\kappa_y \to +\infty$, and prove $L^2([-L/2, L/2])$ projection
and remainder bounds against the boundary exponential `shootPhi κ_y L`.
-/

public section

open Filter Set Complex MeasureTheory

namespace Papers.arxiv_2409_04595

/-- Real-phase shooting spinor in valley $\mathbf{K}$ normalized to `![1, 0]` at $x = -L/2$. -/
noncomputable def shootingSpinor (F κ_y ε L x : ℝ) : Fin 2 → ℂ :=
  let ψR := rvFieldSpinor .K F κ_y ε 1 0
  let ψV := rvFieldSpinor .K F κ_y ε 0 1
  let W : ℂ := 2 * I / (F : ℂ)
  rvFieldSpinor .K F κ_y ε (ψV (-L / 2) 1 / W) (-ψR (-L / 2) 1 / W) x

private lemma shootingSpinor_eq_comb (F κ_y ε L x : ℝ) :
    let ψR := rvFieldSpinor .K F κ_y ε 1 0
    let ψV := rvFieldSpinor .K F κ_y ε 0 1
    let W : ℂ := 2 * I / (F : ℂ)
    shootingSpinor F κ_y ε L x =
      (ψV (-L / 2) 1 / W) • ψR x + (-ψR (-L / 2) 1 / W) • ψV x := by
  dsimp only [shootingSpinor]
  rw [← rvFieldSpinor_smul, ← rvFieldSpinor_smul, ← rvFieldSpinor_add]
  simp only [mul_one, mul_zero, add_zero, zero_add]

/-- `shootingSpinor` solves the valley-$\mathbf{K}$ electric-field Dirac ODE everywhere. -/
theorem solvesValleyDirac_shootingSpinor {F : ℝ} (hF : F ≠ 0) (κ_y ε L : ℝ) :
    SolvesValleyDirac .K F κ_y ε (shootingSpinor F κ_y ε L) :=
  solvesValleyDirac_rvFieldSpinor .K hF κ_y ε _ _

/-- Left boundary value `shootingSpinor F κ_y ε L (-L / 2) = ![1, 0]`. -/
theorem shootingSpinor_at_neg_half {F : ℝ} (hF : F ≠ 0) (κ_y ε L : ℝ) :
    shootingSpinor F κ_y ε L (-L / 2) = ![1, 0] := by
  have hFc : (F : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hF
  have hW : (2 * I / (F : ℂ)) ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hFc
  have hwr := wronskian_rvFieldSpinor_basis .K hF κ_y ε (-L / 2)
  rw [shootingSpinor_eq_comb]
  ext i; fin_cases i
  · change (rvFieldSpinor .K F κ_y ε 0 1 (-L / 2) 1 / (2 * I / (F : ℂ))) *
        rvFieldSpinor .K F κ_y ε 1 0 (-L / 2) 0 +
      (-rvFieldSpinor .K F κ_y ε 1 0 (-L / 2) 1 / (2 * I / (F : ℂ))) *
        rvFieldSpinor .K F κ_y ε 0 1 (-L / 2) 0 = 1
    have heq : (rvFieldSpinor .K F κ_y ε 0 1 (-L / 2) 1 / (2 * I / (F : ℂ))) *
        rvFieldSpinor .K F κ_y ε 1 0 (-L / 2) 0 +
      (-rvFieldSpinor .K F κ_y ε 1 0 (-L / 2) 1 / (2 * I / (F : ℂ))) *
        rvFieldSpinor .K F κ_y ε 0 1 (-L / 2) 0 =
      (rvFieldSpinor .K F κ_y ε 1 0 (-L / 2) 0 * rvFieldSpinor .K F κ_y ε 0 1 (-L / 2) 1 -
        rvFieldSpinor .K F κ_y ε 1 0 (-L / 2) 1 * rvFieldSpinor .K F κ_y ε 0 1 (-L / 2) 0) /
        (2 * I / (F : ℂ)) := by ring
    rw [heq, hwr, div_self hW]
  · change (rvFieldSpinor .K F κ_y ε 0 1 (-L / 2) 1 / (2 * I / (F : ℂ))) *
        rvFieldSpinor .K F κ_y ε 1 0 (-L / 2) 1 +
      (-rvFieldSpinor .K F κ_y ε 1 0 (-L / 2) 1 / (2 * I / (F : ℂ))) *
        rvFieldSpinor .K F κ_y ε 0 1 (-L / 2) 1 = 0
    ring

/-- Reality invariance: `(shootingSpinor ... 0).im = 0` and `(shootingSpinor ... 1).re = 0`. -/
theorem shootingSpinor_reality {F : ℝ} (hF : F ≠ 0) (κ_y ε L x : ℝ) :
    (shootingSpinor F κ_y ε L x 0).im = 0 ∧ (shootingSpinor F κ_y ε L x 1).re = 0 := by
  have hsol := solvesValleyDirac_shootingSpinor hF κ_y ε L
  have hsum := hsol.add hsol.neg_conj_zero_conj_one
  have hz : (fun t ↦ shootingSpinor F κ_y ε L t +
      ![-starRingEnd ℂ (shootingSpinor F κ_y ε L t 0),
        starRingEnd ℂ (shootingSpinor F κ_y ε L t 1)]) = 0 := by
    refine hsum.eq_zero_of_apply_eq_zero (x₀ := -L / 2) ?_
    rw [shootingSpinor_at_neg_half hF]
    ext i; fin_cases i <;> simp
  have hx := congrFun hz x
  refine ⟨Complex.conj_eq_iff_im.mp ?_, ?_⟩
  · have h0 := congrFun hx 0
    change shootingSpinor F κ_y ε L x 0 +
      -starRingEnd ℂ (shootingSpinor F κ_y ε L x 0) = 0 at h0
    linear_combination -h0
  · have h1 := congrArg Complex.re (congrFun hx 1)
    change (shootingSpinor F κ_y ε L x 1 +
      starRingEnd ℂ (shootingSpinor F κ_y ε L x 1)).re = 0 at h1
    rw [Complex.add_re, Complex.conj_re] at h1
    linarith

/-- Real first component `shootA F κ_y ε L x = (shootingSpinor F κ_y ε L x 0).re`. -/
noncomputable def shootA (F κ_y ε L x : ℝ) : ℝ :=
  (shootingSpinor F κ_y ε L x 0).re

/-- Pointwise formula for `shootA`. -/
theorem shootA_def (F κ_y ε L x : ℝ) :
    shootA F κ_y ε L x = (shootingSpinor F κ_y ε L x 0).re := by rfl

/-- Imaginary second component `shootB F κ_y ε L x = (shootingSpinor F κ_y ε L x 1).im`. -/
noncomputable def shootB (F κ_y ε L x : ℝ) : ℝ :=
  (shootingSpinor F κ_y ε L x 1).im

/-- Pointwise formula for `shootB`. -/
theorem shootB_def (F κ_y ε L x : ℝ) :
    shootB F κ_y ε L x = (shootingSpinor F κ_y ε L x 1).im := by rfl

/-- `shootA` starts at `1` on the left wall $x = -L/2$. -/
theorem shootA_at_neg_half {F : ℝ} (hF : F ≠ 0) (κ_y ε L : ℝ) :
    shootA F κ_y ε L (-L / 2) = 1 := by
  simp [shootA, shootingSpinor_at_neg_half hF]

/-- `shootB` starts at `0` on the left wall $x = -L/2$. -/
theorem shootB_at_neg_half {F : ℝ} (hF : F ≠ 0) (κ_y ε L : ℝ) :
    shootB F κ_y ε L (-L / 2) = 0 := by
  simp [shootB, shootingSpinor_at_neg_half hF]

private lemma shootingSpinor_eq_real {F : ℝ} (hF : F ≠ 0) (κ_y ε L x : ℝ) :
    shootingSpinor F κ_y ε L x 0 = (shootA F κ_y ε L x : ℂ) ∧
      shootingSpinor F κ_y ε L x 1 = I * (shootB F κ_y ε L x : ℂ) := by
  have hr := shootingSpinor_reality hF κ_y ε L x
  refine ⟨Complex.ext (by simp [shootA]) (by simp [hr.1]),
    Complex.ext (by simp [hr.2]) (by simp [shootB])⟩

/-- Vanishing of the second component of `shootingSpinor` from `shootB = 0`. -/
theorem shootingSpinor_one_eq_zero_of_shootB_eq_zero {F : ℝ} (hF : F ≠ 0) (κ_y ε L x : ℝ)
    (hb : shootB F κ_y ε L x = 0) : shootingSpinor F κ_y ε L x 1 = 0 := by
  rw [(shootingSpinor_eq_real hF κ_y ε L x).2, hb, Complex.ofReal_zero, mul_zero]

/-- Pointwise norm squared of `shootingSpinor` in terms of `shootA` and `shootB`. -/
theorem spinorNormSq_shootingSpinor {F : ℝ} (hF : F ≠ 0) (κ_y ε L x : ℝ) :
    spinorNormSq (shootingSpinor F κ_y ε L) x =
      (shootA F κ_y ε L x) ^ 2 + (shootB F κ_y ε L x) ^ 2 := by
  have hr := shootingSpinor_eq_real hF κ_y ε L x
  rw [spinorNormSq_def, hr.1, hr.2, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]

/-- First-order real derivative equation $a' = -\kappa_y a - \alpha b$. -/
theorem hasDerivAt_shootA {F : ℝ} (hF : F ≠ 0) (κ_y ε L x : ℝ) :
    HasDerivAt (shootA F κ_y ε L)
      (-κ_y * shootA F κ_y ε L x - localPotential F ε x * shootB F κ_y ε L x) x := by
  have hd := (solvesValleyDirac_shootingSpinor hF κ_y ε L).hasDerivAt_phiA x
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd).congr_deriv ?_
  have hr := shootingSpinor_eq_real hF κ_y ε L x
  simp only [Complex.reCLM_apply]
  rw [hr.1, hr.2, Valley.sign_K]
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_im, Complex.mul_im]
  ring

/-- First-order real derivative equation $b' = \kappa_y b + \alpha a$. -/
theorem hasDerivAt_shootB {F : ℝ} (hF : F ≠ 0) (κ_y ε L x : ℝ) :
    HasDerivAt (shootB F κ_y ε L)
      (κ_y * shootB F κ_y ε L x + localPotential F ε x * shootA F κ_y ε L x) x := by
  have hd := (solvesValleyDirac_shootingSpinor hF κ_y ε L).hasDerivAt_phiB x
  refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hd).congr_deriv ?_
  have hr := shootingSpinor_eq_real hF κ_y ε L x
  simp only [Complex.imCLM_apply]
  rw [hr.1, hr.2, Valley.sign_K]
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Continuity of `shootA F κ_y ε L`. -/
theorem continuous_shootA {F : ℝ} (hF : F ≠ 0) (κ_y ε L : ℝ) :
    Continuous (shootA F κ_y ε L) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_shootA hF κ_y ε L x).continuousAt

/-- Continuity of `shootB F κ_y ε L`. -/
theorem continuous_shootB {F : ℝ} (hF : F ≠ 0) (κ_y ε L : ℝ) :
    Continuous (shootB F κ_y ε L) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_shootB hF κ_y ε L x).continuousAt

private lemma continuous_rvFieldSpinor_energy (v : Valley) (F κ_y x : ℝ)
    (c₁ c₂ : ℂ) : Continuous (fun ε : ℝ ↦ rvFieldSpinor v F κ_y ε c₁ c₂ x 1) := by
  simp_rw [rvFieldSpinor_apply_one_eq_rvR_rvV, shiftedCoord_def]
  have hξ : Continuous (fun ε : ℝ ↦ ((ε / F + x : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_id.div_const F).add continuous_const)
  have hE : Continuous (fun ε : ℝ ↦ Complex.exp ((v.sign * κ_y : ℂ) * ((ε / F + x : ℝ) : ℂ) +
      (v.sign : ℂ) * I * (F : ℂ) * ((ε / F + x : ℝ) : ℂ) ^ 2 / 2)) :=
    Complex.continuous_exp.comp ((continuous_const.mul hξ).add
      ((continuous_const.mul (hξ.pow 2)).div_const 2))
  have hR := (differentiable_rvR ((v.sign : ℂ) * rvParamMu κ_y) ((v.sign : ℂ) * rvParamNu F)
    (rvParamLambda F κ_y)).continuous.comp hξ
  have hV := (differentiable_rvV ((v.sign : ℂ) * rvParamMu κ_y) ((v.sign : ℂ) * rvParamNu F)
    (rvParamLambda F κ_y)).continuous.comp hξ
  exact hE.mul ((continuous_const.mul hR).add (continuous_const.mul hV))

/-- Continuity of `ε ↦ shootB F κ_y ε L (L / 2)` at fixed $(F, \kappa_y, L)$. -/
theorem continuous_shootB_right (F κ_y L : ℝ) :
    Continuous (fun ε : ℝ ↦ shootB F κ_y ε L (L / 2)) := by
  have hfun : (fun ε : ℝ ↦ shootingSpinor F κ_y ε L (L / 2) 1) = fun ε : ℝ ↦
      (rvFieldSpinor .K F κ_y ε 0 1 (-L / 2) 1 / (2 * I / (F : ℂ))) *
        rvFieldSpinor .K F κ_y ε 1 0 (L / 2) 1 +
      (-rvFieldSpinor .K F κ_y ε 1 0 (-L / 2) 1 / (2 * I / (F : ℂ))) *
        rvFieldSpinor .K F κ_y ε 0 1 (L / 2) 1 := by
    ext ε; rw [shootingSpinor_eq_comb]; simp
  refine Complex.continuous_im.comp ?_
  change Continuous (fun ε : ℝ ↦ shootingSpinor F κ_y ε L (L / 2) 1)
  rw [hfun]
  have h1 := continuous_rvFieldSpinor_energy .K F κ_y (-L / 2) 0 1
  have h2 := continuous_rvFieldSpinor_energy .K F κ_y (L / 2) 1 0
  have h3 := continuous_rvFieldSpinor_energy .K F κ_y (-L / 2) 1 0
  have h4 := continuous_rvFieldSpinor_energy .K F κ_y (L / 2) 0 1
  exact ((h1.div_const _).mul h2).add (((h3.neg).div_const _).mul h4)

/-- Shooting equivalence: `shootB F κ_y ε L (L / 2) = 0 ↔ rvDispersionDet .K F κ_y ε L = 0`. -/
theorem shootB_at_half_eq_zero_iff {F : ℝ} (hF : F ≠ 0) (κ_y ε L : ℝ) :
    shootB F κ_y ε L (L / 2) = 0 ↔ rvDispersionDet .K F κ_y ε L = 0 := by
  have hr := shootingSpinor_reality hF κ_y ε L (L / 2)
  have hbc_iff : shootB F κ_y ε L (L / 2) = 0 ↔ shootingSpinor F κ_y ε L (L / 2) 1 = 0 := by
    constructor
    · intro h; dsimp only [shootB] at h; exact Complex.ext hr.2 h
    · intro h; dsimp only [shootB]; rw [h, Complex.zero_im]
  rw [hbc_iff, ← exists_nontrivial_isValleyDiracMode_iff_rvDispersionDet .K hF κ_y ε L]
  constructor
  · intro h1
    refine ⟨shootingSpinor F κ_y ε L, (isValleyDiracMode_iff _ _ _ _ _ _).mpr
      ⟨solvesValleyDirac_shootingSpinor hF κ_y ε L,
        (satisfiesHardWallBC_iff L _).mpr ⟨by simp [shootingSpinor_at_neg_half hF], h1⟩⟩, ?_⟩
    intro hz
    have h0 := congrFun (congrFun hz (-L / 2)) 0
    rw [shootingSpinor_at_neg_half hF] at h0; simp at h0
  · rintro ⟨ψ, hmode, hne⟩
    obtain ⟨hsol, hbc⟩ := (isValleyDiracMode_iff _ _ _ _ _ _).mp hmode
    obtain ⟨hbcL, hbcR⟩ := (satisfiesHardWallBC_iff L ψ).mp hbc
    have hψ_ne : ψ (-L / 2) ≠ 0 := fun h0 ↦ hne (hsol.eq_zero_of_apply_eq_zero h0)
    have h0_ne : ψ (-L / 2) 0 ≠ 0 := by
      intro h0; apply hψ_ne; ext i; fin_cases i <;> simp [h0, hbcL]
    have hEq : ψ = fun t ↦ ψ (-L / 2) 0 • shootingSpinor F κ_y ε L t := by
      refine hsol.eq_of_apply_eq ((solvesValleyDirac_shootingSpinor hF κ_y ε L).smul _)
        (x₀ := -L / 2) ?_
      rw [shootingSpinor_at_neg_half hF]; ext i; fin_cases i <;> simp [hbcL]
    have hR := congrFun (congrFun hEq (L / 2)) 1
    rw [hbcR] at hR
    exact (mul_eq_zero.mp (by simpa using hR.symm)).resolve_left h0_ne

/-- Uniform sign and localization estimate for `shootB F κ_y ε L (L / 2)` as
$\kappa_y \to +\infty$ on bounded energy windows $\varepsilon \in [-R, R]$. -/
theorem shootB_right_sign_estimate {F L R δ : ℝ} (hF : F ≠ 0) (hL : 0 < L)
    (hR : 0 ≤ R) (hδ : 0 < δ) :
    ∀ᶠ κ_y : ℝ in atTop,
      (∀ ε ∈ Set.Icc (-R) R, δ ≤ ε - F * L / 2 → 0 < shootB F κ_y ε L (L / 2)) ∧
      (∀ ε ∈ Set.Icc (-R) R, ε - F * L / 2 ≤ -δ → shootB F κ_y ε L (L / 2) < 0) := by
  let M_R : ℝ := R + |F| * L / 2 + |F| * L
  let C : ℝ := |F| + M_R ^ 3 * L / 2
  have hMR_nn : 0 ≤ M_R := by positivity
  have hC_nn : 0 ≤ C := by positivity
  have hK : ∀ᶠ κ_y : ℝ in atTop,
      1 ≤ κ_y ∧ M_R ^ 2 * L ≤ κ_y ∧ Real.log 2 / (2 * L) ≤ κ_y ∧ 4 * C / δ < κ_y :=
    (eventually_ge_atTop 1).and ((eventually_ge_atTop (M_R ^ 2 * L)).and
      ((eventually_ge_atTop (Real.log 2 / (2 * L))).and (eventually_gt_atTop (4 * C / δ))))
  refine hK.mono fun κ_y ⟨hκ1, hκM, hκlog, hκC⟩ ↦ ?_
  have hκ0 : 0 < κ_y := by linarith
  have hexp_half : 1 / 2 ≤ 1 - Real.exp (-2 * κ_y * L) := by
    have harg : Real.log 2 ≤ 2 * κ_y * L := by
      have h1 := mul_le_mul_of_nonneg_left hκlog (by positivity : (0 : ℝ) ≤ 2 * L)
      rw [mul_div_cancel₀ _ (by positivity)] at h1; linarith
    have hle : Real.exp (-2 * κ_y * L) ≤ 1 / 2 := by
      rw [show -2 * κ_y * L = -(2 * κ_y * L) by ring, Real.exp_neg,
        show (1 / 2 : ℝ) = (Real.exp (Real.log 2))⁻¹ by rw [Real.exp_log (by norm_num)]; norm_num]
      exact inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr harg)
    linarith
  have hmain : ∀ ε ∈ Set.Icc (-R) R,
      |Real.exp (-κ_y * L) * shootB F κ_y ε L (L / 2) -
          (ε - F * L / 2) * ((1 - Real.exp (-2 * κ_y * L)) / (2 * κ_y))| ≤ C / κ_y ^ 2 := by
    intro ε hε
    let a : ℝ → ℝ := fun s ↦ shootA F κ_y ε L (-L / 2 + s)
    let b : ℝ → ℝ := fun s ↦ shootB F κ_y ε L (-L / 2 + s)
    let α : ℝ → ℝ := fun s ↦ localPotential F ε (-L / 2 + s)
    let u : ℝ → ℝ := fun s ↦ Real.exp (-κ_y * s) * a s
    let v : ℝ → ℝ := fun s ↦ Real.exp (-κ_y * s) * b s
    have ha_cont : Continuous a := (continuous_shootA hF κ_y ε L).comp (by fun_prop)
    have hb_cont : Continuous b := (continuous_shootB hF κ_y ε L).comp (by fun_prop)
    have hα_cont : Continuous α := by simp only [α, localPotential_def]; fun_prop
    have hu_cont : Continuous u :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul ha_cont
    have hv_cont : Continuous v :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hb_cont
    have hα_bound : ∀ s ∈ Set.Icc (0 : ℝ) L, |α s| ≤ M_R := by
      intro s hs
      have hεabs : |ε| ≤ R := abs_le.mpr ⟨hε.1, hε.2⟩
      have hsabs : |s| ≤ L := by rw [abs_of_nonneg hs.1]; exact hs.2
      have hhalf : |F * (-L / 2)| = |F| * L / 2 := by
        rw [abs_mul, show (-L / 2 : ℝ) = -(L / 2) by ring, abs_neg, abs_div,
          abs_of_pos hL, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        ring
      calc |α s| = |ε + F * (-L / 2) + F * s| := by simp [α, localPotential_def]; ring_nf
        _ ≤ |ε| + |F * (-L / 2)| + |F * s| := (abs_add_three _ _ _).trans (by linarith)
        _ = |ε| + |F| * L / 2 + |F| * |s| := by rw [hhalf, abs_mul]
        _ ≤ R + |F| * L / 2 + |F| * L := by gcongr
    have hda (s : ℝ) : HasDerivAt a (-κ_y * a s - α s * b s) s :=
      ((hasDerivAt_shootA hF κ_y ε L (-L / 2 + s)).comp s
        ((hasDerivAt_id s).const_add (-L / 2))).congr_deriv (by dsimp [a, b, α]; ring)
    have hdb (s : ℝ) : HasDerivAt b (κ_y * b s + α s * a s) s :=
      ((hasDerivAt_shootB hF κ_y ε L (-L / 2 + s)).comp s
        ((hasDerivAt_id s).const_add (-L / 2))).congr_deriv (by dsimp [a, b, α]; ring)
    have hdv (s : ℝ) : HasDerivAt v (α s * u s) s := by
      have hexp : HasDerivAt (fun t ↦ Real.exp (-κ_y * t)) (-κ_y * Real.exp (-κ_y * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-κ_y)).exp
      exact (hexp.mul (hdb s)).congr_deriv (by dsimp [u, v]; ring)
    have hdu_exp (s : ℝ) : HasDerivAt (fun t ↦ Real.exp (2 * κ_y * t) * u t)
        (-Real.exp (2 * κ_y * s) * α s * v s) s := by
      have heq : (fun t ↦ Real.exp (2 * κ_y * t) * u t) = fun t ↦ Real.exp (κ_y * t) * a t := by
        ext t; dsimp [u]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [heq]
      have hexp : HasDerivAt (fun t ↦ Real.exp (κ_y * t)) (κ_y * Real.exp (κ_y * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul κ_y).exp
      refine (hexp.mul (hda s)).congr_deriv ?_
      have hs2 : Real.exp (2 * κ_y * s) * v s = Real.exp (κ_y * s) * b s := by
        dsimp [v]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      calc κ_y * Real.exp (κ_y * s) * a s + Real.exp (κ_y * s) * (-κ_y * a s - α s * b s)
          = -α s * (Real.exp (κ_y * s) * b s) := by ring
        _ = -α s * (Real.exp (2 * κ_y * s) * v s) := by rw [hs2]
        _ = -Real.exp (2 * κ_y * s) * α s * v s := by ring
    have hv_eq (s : ℝ) : v s = ∫ t in (0 : ℝ)..s, α t * u t := by
      have hv0 : v 0 = 0 := by simp [v, b, shootB_at_neg_half hF]
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hdv t)
        ((hα_cont.mul hu_cont).intervalIntegrable 0 s)
      linarith
    have hu_eq (t : ℝ) : u t = Real.exp (-2 * κ_y * t) -
        ∫ r in (0 : ℝ)..t, Real.exp (-2 * κ_y * (t - r)) * (α r * v r) := by
      have hu0 : Real.exp (2 * κ_y * 0) * u 0 = 1 := by simp [u, a, shootA_at_neg_half hF]
      have hcont : Continuous fun r ↦ -Real.exp (2 * κ_y * r) * α r * v r :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).neg.mul hα_cont).mul
          hv_cont
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hdu_exp r)
        (hcont.intervalIntegrable 0 t)
      rw [hu0] at hint
      have heq_mul := congrArg (Real.exp (-2 * κ_y * t) * ·) hint
      have hexp_inv : Real.exp (-2 * κ_y * t) * (Real.exp (2 * κ_y * t) * u t) = u t := by
        rw [← mul_assoc, ← Real.exp_add, show -2 * κ_y * t + 2 * κ_y * t = 0 by ring,
          Real.exp_zero, one_mul]
      have hint_mul : Real.exp (-2 * κ_y * t) * ∫ r in (0 : ℝ)..t,
          (-Real.exp (2 * κ_y * r) * α r * v r) =
          -(∫ r in (0 : ℝ)..t, Real.exp (-2 * κ_y * (t - r)) * (α r * v r)) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun r _ ↦ ?_
        rw [show Real.exp (-2 * κ_y * t) * (-Real.exp (2 * κ_y * r) * α r * v r) =
          -((Real.exp (-2 * κ_y * t) * Real.exp (2 * κ_y * r)) * (α r * v r)) by ring,
          ← Real.exp_add]
        congr 3; ring
      rw [mul_sub, hexp_inv, hint_mul] at heq_mul
      linarith
    obtain ⟨r₀, hr₀_mem, hr₀_max⟩ := isCompact_Icc.exists_isMaxOn
      ⟨(0 : ℝ), left_mem_Icc.mpr hL.le⟩ hv_cont.abs.continuousOn
    let V : ℝ := |v r₀|
    have hV_bound : ∀ r ∈ Set.Icc (0 : ℝ) L, |v r| ≤ V := fun r hr ↦ hr₀_max hr
    have hint_exp (u₀ : ℝ) :
        ∫ r in (0 : ℝ)..u₀, Real.exp (-2 * κ_y * (u₀ - r)) =
          (1 - Real.exp (-2 * κ_y * u₀)) / (2 * κ_y) := by
      have hd : ∀ r ∈ Set.uIcc 0 u₀,
          HasDerivAt (fun x ↦ Real.exp (-2 * κ_y * (u₀ - x)) / (2 * κ_y))
            (Real.exp (-2 * κ_y * (u₀ - r))) r := fun r _ ↦ by
        refine ((((hasDerivAt_id r).const_sub u₀).const_mul (-2 * κ_y)).exp.div_const
          (2 * κ_y)).congr_deriv ?_
        simp only [id_eq]; field_simp [hκ0.ne']
      have hc : Continuous fun r ↦ Real.exp (-2 * κ_y * (u₀ - r)) :=
        Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 u₀)]
      simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]; ring
    have hint_exp0 (u₀ : ℝ) :
        ∫ t in (0 : ℝ)..u₀, Real.exp (-2 * κ_y * t) =
          (1 - Real.exp (-2 * κ_y * u₀)) / (2 * κ_y) := by
      have hd : ∀ t ∈ Set.uIcc 0 u₀,
          HasDerivAt (fun x ↦ -Real.exp (-2 * κ_y * x) / (2 * κ_y))
            (Real.exp (-2 * κ_y * t)) t := fun t _ ↦ by
        refine ((((hasDerivAt_id t).const_mul (-2 * κ_y)).exp.neg).div_const
          (2 * κ_y)).congr_deriv ?_
        simp only [id_eq]; field_simp [hκ0.ne']
      have hc : Continuous fun t ↦ Real.exp (-2 * κ_y * t) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_id)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 u₀)]
      simp only [mul_zero, Real.exp_zero]; ring
    have hu_err : ∀ t ∈ Set.Icc (0 : ℝ) L,
        |u t - Real.exp (-2 * κ_y * t)| ≤ M_R * V / (2 * κ_y) := by
      intro t ht
      rw [hu_eq t, sub_sub_cancel_left, abs_neg]
      have hint_abs : |∫ r in (0 : ℝ)..t, Real.exp (-2 * κ_y * (t - r)) * (α r * v r)| ≤
          ∫ r in (0 : ℝ)..t, |Real.exp (-2 * κ_y * (t - r)) * (α r * v r)| := by
        have h : ‖∫ r in (0 : ℝ)..t, Real.exp (-2 * κ_y * (t - r)) * (α r * v r)‖ ≤
            ∫ r in (0 : ℝ)..t, ‖Real.exp (-2 * κ_y * (t - r)) * (α r * v r)‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1
        simpa only [Real.norm_eq_abs] using h
      have hc_ker : Continuous fun r ↦ Real.exp (-2 * κ_y * (t - r)) :=
        Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
      have hmono : ∫ r in (0 : ℝ)..t, |Real.exp (-2 * κ_y * (t - r)) * (α r * v r)| ≤
          ∫ r in (0 : ℝ)..t, M_R * V * Real.exp (-2 * κ_y * (t - r)) := by
        refine intervalIntegral.integral_mono_on ht.1
          ((hc_ker.mul (hα_cont.mul hv_cont)).abs.intervalIntegrable 0 t)
          ((continuous_const.mul hc_ker).intervalIntegrable 0 t) fun r hr ↦ ?_
        have hrL : r ∈ Set.Icc 0 L := ⟨hr.1, hr.2.trans ht.2⟩
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-2 * κ_y * (t - r)) * (|α r| * |v r|)
            ≤ Real.exp (-2 * κ_y * (t - r)) * (M_R * V) :=
              mul_le_mul_of_nonneg_left (mul_le_mul (hα_bound r hrL) (hV_bound r hrL)
                (abs_nonneg _) hMR_nn) (Real.exp_pos _).le
          _ = M_R * V * Real.exp (-2 * κ_y * (t - r)) := by ring
      rw [intervalIntegral.integral_const_mul, hint_exp t] at hmono
      have h1e : 1 - Real.exp (-2 * κ_y * t) ≤ 1 := by linarith [Real.exp_pos (-2 * κ_y * t)]
      calc |∫ r in (0 : ℝ)..t, Real.exp (-2 * κ_y * (t - r)) * (α r * v r)|
          ≤ M_R * V * ((1 - Real.exp (-2 * κ_y * t)) / (2 * κ_y)) := hint_abs.trans hmono
        _ ≤ M_R * V * (1 / (2 * κ_y)) := by gcongr
        _ = M_R * V / (2 * κ_y) := by ring
    have hu_bound : ∀ t ∈ Set.Icc (0 : ℝ) L,
        |u t| ≤ Real.exp (-2 * κ_y * t) + M_R * V / (2 * κ_y) := fun t ht ↦ by
      have htr := abs_sub_abs_le_abs_sub (u t) (Real.exp (-2 * κ_y * t))
      rw [abs_of_pos (Real.exp_pos _)] at htr
      linarith [hu_err t ht]
    have hv_est : ∀ s ∈ Set.Icc (0 : ℝ) L,
        |v s| ≤ M_R / (2 * κ_y) + M_R ^ 2 * L * V / (2 * κ_y) := by
      intro s hs
      rw [hv_eq s]
      have h1 : |∫ t in (0 : ℝ)..s, α t * u t| ≤ ∫ t in (0 : ℝ)..s, |α t * u t| := by
        have h : ‖∫ t in (0 : ℝ)..s, α t * u t‖ ≤ ∫ t in (0 : ℝ)..s, ‖α t * u t‖ :=
          intervalIntegral.norm_integral_le_integral_norm hs.1
        simpa only [Real.norm_eq_abs] using h
      have hec : Continuous fun t ↦ Real.exp (-2 * κ_y * t) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_id)
      have h2 : ∫ t in (0 : ℝ)..s, |α t * u t| ≤
          ∫ t in (0 : ℝ)..s, M_R * (Real.exp (-2 * κ_y * t) + M_R * V / (2 * κ_y)) := by
        refine intervalIntegral.integral_mono_on hs.1
          ((hα_cont.mul hu_cont).abs.intervalIntegrable 0 s)
          ((continuous_const.mul (hec.add continuous_const)).intervalIntegrable 0 s) fun t ht ↦ ?_
        rw [abs_mul]
        exact mul_le_mul (hα_bound t ⟨ht.1, ht.2.trans hs.2⟩)
          (hu_bound t ⟨ht.1, ht.2.trans hs.2⟩) (abs_nonneg _) hMR_nn
      have hint_rhs : ∫ t in (0 : ℝ)..s, M_R * (Real.exp (-2 * κ_y * t) + M_R * V / (2 * κ_y)) =
          M_R * ((1 - Real.exp (-2 * κ_y * s)) / (2 * κ_y) + s * (M_R * V / (2 * κ_y))) := by
        have hi1 : IntervalIntegrable (fun t ↦ Real.exp (-2 * κ_y * t)) volume 0 s :=
          hec.intervalIntegrable 0 s
        have hi2 : IntervalIntegrable (fun _ : ℝ ↦ M_R * V / (2 * κ_y)) volume 0 s :=
          continuous_const.intervalIntegrable 0 s
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi1 hi2,
          hint_exp0 s, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      rw [hint_rhs] at h2
      have h1e : (1 - Real.exp (-2 * κ_y * s)) / (2 * κ_y) ≤ 1 / (2 * κ_y) := by
        gcongr; linarith [Real.exp_pos (-2 * κ_y * s)]
      have hsL : s * (M_R * V / (2 * κ_y)) ≤ L * (M_R * V / (2 * κ_y)) := by gcongr; exact hs.2
      calc |∫ t in (0 : ℝ)..s, α t * u t|
          ≤ M_R * ((1 - Real.exp (-2 * κ_y * s)) / (2 * κ_y) + s * (M_R * V / (2 * κ_y))) :=
            h1.trans h2
        _ ≤ M_R * (1 / (2 * κ_y) + L * (M_R * V / (2 * κ_y))) := by gcongr
        _ = M_R / (2 * κ_y) + M_R ^ 2 * L * V / (2 * κ_y) := by ring
    have hV_le : V ≤ M_R / κ_y := by
      have hVr0 := hv_est r₀ hr₀_mem
      change V ≤ M_R / (2 * κ_y) + M_R ^ 2 * L * V / (2 * κ_y) at hVr0
      have hhalf : M_R ^ 2 * L * V / (2 * κ_y) ≤ V / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [hκM, abs_nonneg (v r₀)]
      have hdiv2 : M_R / (2 * κ_y) = (M_R / κ_y) / 2 := by ring
      linarith
    have hvL_diff : |v L - ∫ t in (0 : ℝ)..L, α t * Real.exp (-2 * κ_y * t)| ≤
        M_R ^ 3 * L / (2 * κ_y ^ 2) := by
      have he_cont : Continuous fun t ↦ Real.exp (-2 * κ_y * t) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_id)
      have hi1 : IntervalIntegrable (fun t ↦ α t * u t) volume 0 L :=
        (hα_cont.mul hu_cont).intervalIntegrable 0 L
      have hi2 : IntervalIntegrable (fun t ↦ α t * Real.exp (-2 * κ_y * t)) volume 0 L :=
        (hα_cont.mul he_cont).intervalIntegrable 0 L
      rw [hv_eq L, ← intervalIntegral.integral_sub hi1 hi2]
      have h1 : |∫ t in (0 : ℝ)..L, (α t * u t - α t * Real.exp (-2 * κ_y * t))| ≤
          ∫ t in (0 : ℝ)..L, |α t * u t - α t * Real.exp (-2 * κ_y * t)| := by
        have h : ‖∫ t in (0 : ℝ)..L, (α t * u t - α t * Real.exp (-2 * κ_y * t))‖ ≤
            ∫ t in (0 : ℝ)..L, ‖α t * u t - α t * Real.exp (-2 * κ_y * t)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hL.le
        simpa only [Real.norm_eq_abs] using h
      have h2 : ∫ t in (0 : ℝ)..L, |α t * u t - α t * Real.exp (-2 * κ_y * t)| ≤
          ∫ _ in (0 : ℝ)..L, (M_R * (M_R * V / (2 * κ_y))) := by
        refine intervalIntegral.integral_mono_on hL.le
          (((hα_cont.mul hu_cont).sub (hα_cont.mul he_cont)).abs.intervalIntegrable 0 L)
          (continuous_const.intervalIntegrable 0 L) fun t ht ↦ ?_
        rw [show α t * u t - α t * Real.exp (-2 * κ_y * t) =
          α t * (u t - Real.exp (-2 * κ_y * t)) by ring, abs_mul]
        exact mul_le_mul (hα_bound t ht) (hu_err t ht) (abs_nonneg _) hMR_nn
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h2
      calc |∫ t in (0 : ℝ)..L, (α t * u t - α t * Real.exp (-2 * κ_y * t))|
          ≤ L * (M_R * (M_R * V / (2 * κ_y))) := h1.trans h2
        _ ≤ L * (M_R * (M_R * (M_R / κ_y) / (2 * κ_y))) := by gcongr
        _ = M_R ^ 3 * L / (2 * κ_y ^ 2) := by ring
    have hint_lin : ∫ t in (0 : ℝ)..L, α t * Real.exp (-2 * κ_y * t) =
        (ε - F * L / 2) * ((1 - Real.exp (-2 * κ_y * L)) / (2 * κ_y)) +
          F * ∫ t in (0 : ℝ)..L, t * Real.exp (-2 * κ_y * t) := by
      have hfun : (fun t ↦ α t * Real.exp (-2 * κ_y * t)) = fun t ↦
          (ε - F * L / 2) * Real.exp (-2 * κ_y * t) + F * (t * Real.exp (-2 * κ_y * t)) := by
        ext t; simp [α, localPotential_def]; ring
      have he_cont : Continuous fun t ↦ Real.exp (-2 * κ_y * t) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_id)
      have hi1 : IntervalIntegrable (fun t ↦ (ε - F * L / 2) * Real.exp (-2 * κ_y * t))
          volume 0 L :=
        (continuous_const.mul he_cont).intervalIntegrable 0 L
      have hi2 : IntervalIntegrable (fun t ↦ F * (t * Real.exp (-2 * κ_y * t))) volume 0 L :=
        (continuous_const.mul (continuous_id.mul he_cont)).intervalIntegrable 0 L
      rw [hfun, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, hint_exp0 L]
    have ht_bound : |∫ t in (0 : ℝ)..L, t * Real.exp (-2 * κ_y * t)| ≤ 1 / κ_y ^ 2 := by
      rw [abs_of_nonneg (intervalIntegral.integral_nonneg hL.le fun t ht ↦
        mul_nonneg ht.1 (Real.exp_pos _).le)]
      have he1_cont : Continuous fun t ↦ Real.exp (-κ_y * t) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_id)
      have he2_cont : Continuous fun t ↦ Real.exp (-2 * κ_y * t) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_id)
      have hmono : ∫ t in (0 : ℝ)..L, t * Real.exp (-2 * κ_y * t) ≤
          ∫ t in (0 : ℝ)..L, (1 / κ_y) * Real.exp (-κ_y * t) := by
        refine intervalIntegral.integral_mono_on hL.le
          ((continuous_id.mul he2_cont).intervalIntegrable 0 L)
          ((continuous_const.mul he1_cont).intervalIntegrable 0 L) fun t ht ↦ ?_
        have hexp_split : Real.exp (-2 * κ_y * t) = Real.exp (-κ_y * t) * Real.exp (-κ_y * t) := by
          rw [← Real.exp_add]; congr 1; ring
        have ht_le : t * Real.exp (-κ_y * t) ≤ 1 / κ_y := by
          have hadd : κ_y * t ≤ Real.exp (κ_y * t) := by linarith [Real.add_one_le_exp (κ_y * t)]
          have h1 : κ_y * t * Real.exp (-κ_y * t) ≤ 1 := by
            calc κ_y * t * Real.exp (-κ_y * t)
                ≤ Real.exp (κ_y * t) * Real.exp (-κ_y * t) :=
                  mul_le_mul_of_nonneg_right hadd (Real.exp_pos _).le
              _ = 1 := by rw [← Real.exp_add, show κ_y * t + -κ_y * t = 0 by ring, Real.exp_zero]
          rw [le_div_iff₀ hκ0]; linarith
        rw [hexp_split, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right ht_le (Real.exp_pos _).le
      have hint1 : ∫ t in (0 : ℝ)..L, Real.exp (-κ_y * t) = (1 - Real.exp (-κ_y * L)) / κ_y := by
        have hd : ∀ t ∈ Set.uIcc 0 L,
            HasDerivAt (fun x ↦ -Real.exp (-κ_y * x) / κ_y) (Real.exp (-κ_y * t)) t := fun t _ ↦ by
          refine ((((hasDerivAt_id t).const_mul (-κ_y)).exp.neg).div_const κ_y).congr_deriv ?_
          simp only [id_eq]; field_simp [hκ0.ne']
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (he1_cont.intervalIntegrable 0 L)]
        simp only [mul_zero, Real.exp_zero]; ring
      rw [intervalIntegral.integral_const_mul, hint1] at hmono
      have h1e : 1 - Real.exp (-κ_y * L) ≤ 1 := by linarith [Real.exp_pos (-κ_y * L)]
      calc ∫ t in (0 : ℝ)..L, t * Real.exp (-2 * κ_y * t)
          ≤ (1 / κ_y) * ((1 - Real.exp (-κ_y * L)) / κ_y) := hmono
        _ ≤ (1 / κ_y) * (1 / κ_y) := by gcongr
        _ = 1 / κ_y ^ 2 := by ring
    have hvL_eq : v L = Real.exp (-κ_y * L) * shootB F κ_y ε L (L / 2) := by
      simp [v, b, show -L / 2 + L = L / 2 by ring]
    rw [← hvL_eq]
    calc |v L - (ε - F * L / 2) * ((1 - Real.exp (-2 * κ_y * L)) / (2 * κ_y))|
        = |(v L - ∫ t in (0 : ℝ)..L, α t * Real.exp (-2 * κ_y * t)) +
            F * ∫ t in (0 : ℝ)..L, t * Real.exp (-2 * κ_y * t)| := by rw [hint_lin]; ring_nf
      _ ≤ |v L - ∫ t in (0 : ℝ)..L, α t * Real.exp (-2 * κ_y * t)| +
            |F * ∫ t in (0 : ℝ)..L, t * Real.exp (-2 * κ_y * t)| := abs_add_le _ _
      _ ≤ M_R ^ 3 * L / (2 * κ_y ^ 2) + |F| * (1 / κ_y ^ 2) := by gcongr; rw [abs_mul]; gcongr
      _ = C / κ_y ^ 2 := by dsimp [C]; ring
  have herr_lt : C / κ_y ^ 2 < δ / (4 * κ_y) := by
    rw [div_lt_div_iff₀ (sq_pos_of_pos hκ0) (by positivity)]
    have h4C : 4 * C < δ * κ_y := (div_lt_iff₀ hδ).mp hκC |>.trans_eq (mul_comm _ _)
    nlinarith
  refine ⟨fun ε hε hge ↦ ?_, fun ε hε hle ↦ ?_⟩
  · have hm := abs_le.mp (hmain ε hε)
    have hmain_pos : δ / (4 * κ_y) ≤
        (ε - F * L / 2) * ((1 - Real.exp (-2 * κ_y * L)) / (2 * κ_y)) := by
      calc δ / (4 * κ_y) = δ * ((1 / 2) / (2 * κ_y)) := by ring
        _ ≤ (ε - F * L / 2) * ((1 - Real.exp (-2 * κ_y * L)) / (2 * κ_y)) :=
          mul_le_mul hge (div_le_div_of_nonneg_right hexp_half (by positivity))
            (by positivity) (by linarith)
    exact pos_of_mul_pos_right (by linarith) (Real.exp_pos _).le
  · have hm := abs_le.mp (hmain ε hε)
    have hpos : δ * ((1 / 2) / (2 * κ_y)) ≤
        -(ε - F * L / 2) * ((1 - Real.exp (-2 * κ_y * L)) / (2 * κ_y)) :=
      mul_le_mul (by linarith : δ ≤ -(ε - F * L / 2))
        (div_le_div_of_nonneg_right hexp_half (by positivity)) (by positivity) (by linarith)
    have hmain_neg : (ε - F * L / 2) * ((1 - Real.exp (-2 * κ_y * L)) / (2 * κ_y)) ≤
        -(δ / (4 * κ_y)) := by
      linarith [show δ * ((1 / 2) / (2 * κ_y)) = δ / (4 * κ_y) by ring]
    exact neg_of_mul_neg_right (by linarith) (Real.exp_pos _).le

/-- Cauchy–Schwarz inequality for continuous real interval integrals. -/
theorem intervalIntegral_mul_sq_le {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ x in a..b, f x * g x) ^ 2 ≤
      (∫ x in a..b, (f x) ^ 2) * (∫ x in a..b, (g x) ^ 2) := by
  let A : ℝ := ∫ x in a..b, (f x) ^ 2
  let B : ℝ := ∫ x in a..b, f x * g x
  let C : ℝ := ∫ x in a..b, (g x) ^ 2
  have hquad : ∀ t : ℝ, 0 ≤ A - 2 * t * B + t ^ 2 * C := fun t ↦ by
    have hnn : 0 ≤ ∫ x in a..b, (f x - t * g x) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun x _ ↦ sq_nonneg _
    have hexp : ∫ x in a..b, (f x - t * g x) ^ 2 = A - 2 * t * B + t ^ 2 * C := by
      have hfun : (fun x ↦ (f x - t * g x) ^ 2) =
          fun x ↦ (f x) ^ 2 - (2 * t) * (f x * g x) + t ^ 2 * (g x) ^ 2 := by ext x; ring
      have hi1 : IntervalIntegrable (fun x ↦ (f x) ^ 2) volume a b :=
        (hf.pow 2).intervalIntegrable a b
      have hi2 : IntervalIntegrable (fun x ↦ (2 * t) * (f x * g x)) volume a b :=
        (continuous_const.mul (hf.mul hg)).intervalIntegrable a b
      have hi3 : IntervalIntegrable (fun x ↦ t ^ 2 * (g x) ^ 2) volume a b :=
        (continuous_const.mul (hg.pow 2)).intervalIntegrable a b
      rw [hfun, intervalIntegral.integral_add (hi1.sub hi2) hi3,
        intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linarith
  by_cases hC0 : C = 0
  · by_cases hB0 : B = 0
    · change B ^ 2 ≤ A * C; rw [hB0, hC0]; simp
    · exfalso
      have h1 := hquad ((A + 1) / (2 * B))
      rw [hC0, mul_zero, add_zero] at h1
      have h2B : 2 * ((A + 1) / (2 * B)) * B = A + 1 := by field_simp [hB0]
      linarith
  · have hC_pos : 0 < C := lt_of_le_of_ne
      (intervalIntegral.integral_nonneg hab fun x _ ↦ sq_nonneg _) (Ne.symm hC0)
    have hq := hquad (B / C)
    have hcalc : A - 2 * (B / C) * B + (B / C) ^ 2 * C = A - B ^ 2 / C := by
      field_simp [hC_pos.ne']; ring
    rw [hcalc, sub_nonneg] at hq
    exact (div_le_iff₀ hC_pos).mp hq

/-- Boundary-localized exponential template $\varphi(x) = \exp(-\kappa_y(x + L/2))$. -/
noncomputable def shootPhi (κ_y L x : ℝ) : ℝ :=
  Real.exp (-κ_y * (x + L / 2))

/-- $L^2([-L/2, L/2])$ norm squared of `shootPhi`. -/
noncomputable def shootPhiSqInt (κ_y L : ℝ) : ℝ :=
  ∫ x in (-L / 2)..(L / 2), (shootPhi κ_y L x) ^ 2

/-- Orthogonal $L^2([-L/2, L/2])$ projection coefficient of `shootA` onto `shootPhi`. -/
noncomputable def shootProjC (F κ_y ε L : ℝ) : ℝ :=
  (∫ x in (-L / 2)..(L / 2), shootA F κ_y ε L x * shootPhi κ_y L x) / shootPhiSqInt κ_y L

/-- Remainder $r = a - c\,\varphi$ orthogonal to $\varphi$ on $[-L/2, L/2]$. -/
noncomputable def shootRem (F κ_y ε L x : ℝ) : ℝ :=
  shootA F κ_y ε L x - shootProjC F κ_y ε L * shootPhi κ_y L x

/-- Pointwise formula for `shootPhi`. -/
theorem shootPhi_apply (κ_y L x : ℝ) :
    shootPhi κ_y L x = Real.exp (-κ_y * (x + L / 2)) := by rfl

/-- Integral formula for `shootPhiSqInt`. -/
theorem shootPhiSqInt_def (κ_y L : ℝ) :
    shootPhiSqInt κ_y L = ∫ x in (-L / 2)..(L / 2), (shootPhi κ_y L x) ^ 2 := by rfl

/-- Defining formula for `shootProjC`. -/
theorem shootProjC_def (F κ_y ε L : ℝ) :
    shootProjC F κ_y ε L =
      (∫ x in (-L / 2)..(L / 2), shootA F κ_y ε L x * shootPhi κ_y L x) /
        shootPhiSqInt κ_y L := by rfl

/-- Pointwise formula for `shootRem`. -/
theorem shootRem_apply (F κ_y ε L x : ℝ) :
    shootRem F κ_y ε L x = shootA F κ_y ε L x - shootProjC F κ_y ε L * shootPhi κ_y L x := by rfl

/-- Continuity of `shootPhi κ_y L`. -/
theorem continuous_shootPhi (κ_y L : ℝ) : Continuous (shootPhi κ_y L) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_id.add continuous_const))

/-- Continuity of `shootRem F κ_y ε L`. -/
theorem continuous_shootRem {F : ℝ} (hF : F ≠ 0) (κ_y ε L : ℝ) :
    Continuous (shootRem F κ_y ε L) :=
  (continuous_shootA hF κ_y ε L).sub (continuous_const.mul (continuous_shootPhi κ_y L))

/-- Closed-form $L^2([-L/2, L/2])$ integral of `(shootPhi κ_y L) ^ 2`. -/
theorem shootPhiSqInt_eq {κ_y L : ℝ} (hκ : 0 < κ_y) :
    shootPhiSqInt κ_y L = (1 - Real.exp (-2 * κ_y * L)) / (2 * κ_y) := by
  have hd : ∀ x ∈ Set.uIcc (-L / 2) (L / 2),
      HasDerivAt (fun t ↦ -Real.exp (-2 * κ_y * (t + L / 2)) / (2 * κ_y))
        ((shootPhi κ_y L x) ^ 2) x := fun x _ ↦ by
    have hlin : HasDerivAt (fun t ↦ -2 * κ_y * (t + L / 2)) (-2 * κ_y) x := by
      simpa using ((hasDerivAt_id x).add_const (L / 2)).const_mul (-2 * κ_y)
    refine (hlin.exp.neg.div_const (2 * κ_y)).congr_deriv ?_
    have hsq : Real.exp (-2 * κ_y * (x + L / 2)) = (shootPhi κ_y L x) ^ 2 := by
      dsimp [shootPhi]; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hsq]; field_simp [hκ.ne']
  rw [shootPhiSqInt, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuous_shootPhi κ_y L).pow 2).intervalIntegrable _ _)]
  rw [show L / 2 + L / 2 = L by ring, show -L / 2 + L / 2 = 0 by ring, mul_zero, Real.exp_zero]
  ring

/-- Positivity of `shootPhiSqInt κ_y L` for $\kappa_y > 0$ and $L > 0$. -/
theorem shootPhiSqInt_pos {κ_y L : ℝ} (hκ : 0 < κ_y) (hL : 0 < L) :
    0 < shootPhiSqInt κ_y L := by
  rw [shootPhiSqInt_eq hκ]
  exact div_pos (by linarith [Real.exp_lt_one_iff.mpr (by nlinarith : -2 * κ_y * L < 0)])
    (by positivity)

/-- $L^2([-L/2, L/2])$ orthogonality of `shootRem` against `shootPhi`. -/
theorem shootRem_orth {F L κ_y ε : ℝ} (hF : F ≠ 0) (hL : 0 < L) (hκ : 0 < κ_y) :
    ∫ x in (-L / 2)..(L / 2), shootRem F κ_y ε L x * shootPhi κ_y L x = 0 := by
  have hΦ2_pos := shootPhiSqInt_pos hκ hL
  have hfun : (fun x ↦ shootRem F κ_y ε L x * shootPhi κ_y L x) =
      fun x ↦ shootA F κ_y ε L x * shootPhi κ_y L x -
        shootProjC F κ_y ε L * (shootPhi κ_y L x) ^ 2 := by
    ext x; dsimp [shootRem]; ring
  have hi1 : IntervalIntegrable (fun x ↦ shootA F κ_y ε L x * shootPhi κ_y L x)
      volume (-L / 2) (L / 2) :=
    ((continuous_shootA hF κ_y ε L).mul (continuous_shootPhi κ_y L)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x ↦ shootProjC F κ_y ε L * (shootPhi κ_y L x) ^ 2)
      volume (-L / 2) (L / 2) :=
    (continuous_const.mul ((continuous_shootPhi κ_y L).pow 2)).intervalIntegrable _ _
  have hΦ_ne : ∫ x in (-L / 2)..(L / 2), (shootPhi κ_y L x) ^ 2 ≠ 0 := hΦ2_pos.ne'
  rw [hfun, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
  dsimp [shootProjC, shootPhiSqInt]
  rw [div_mul_cancel₀ _ hΦ_ne, sub_self]

/-- Combined $L^2([-L/2, L/2])$ Pythagorean, minor-component, remainder, and projection bounds
for any boundary-vanishing shooting mode (`shootB F κ_y ε L (L / 2) = 0`). -/
theorem shootAB_l2_estimates {F L R κ_y ε : ℝ} (hF : F ≠ 0) (hL : 0 < L) (hκ : 0 < κ_y)
    (hε : ε ∈ Set.Icc (-R) R) (hbc : shootB F κ_y ε L (L / 2) = 0) :
    (∫ x in (-L / 2)..(L / 2), (shootA F κ_y ε L x) ^ 2 =
        (shootProjC F κ_y ε L) ^ 2 * shootPhiSqInt κ_y L +
          ∫ x in (-L / 2)..(L / 2), (shootRem F κ_y ε L x) ^ 2) ∧
      (∫ x in (-L / 2)..(L / 2), (shootB F κ_y ε L x) ^ 2 ≤
        ((R + |F| * L / 2 + |F| * L) ^ 2 / κ_y ^ 2) *
          ∫ x in (-L / 2)..(L / 2), (shootA F κ_y ε L x) ^ 2) ∧
      (∫ x in (-L / 2)..(L / 2), (shootRem F κ_y ε L x) ^ 2 ≤
        ((R + |F| * L / 2 + |F| * L) ^ 4 * L / (2 * κ_y ^ 3)) *
          ∫ x in (-L / 2)..(L / 2), (shootA F κ_y ε L x) ^ 2) ∧
      |shootProjC F κ_y ε L - 1| ≤ Real.sqrt
        (((R + |F| * L / 2 + |F| * L) ^ 4 * L / (2 * κ_y ^ 3)) *
          (∫ x in (-L / 2)..(L / 2), (shootA F κ_y ε L x) ^ 2) / shootPhiSqInt κ_y L) := by
  let a := shootA F κ_y ε L
  let b := shootB F κ_y ε L
  let φ := shootPhi κ_y L
  let Φ2 := shootPhiSqInt κ_y L
  let c := shootProjC F κ_y ε L
  let r := shootRem F κ_y ε L
  let M_R : ℝ := R + |F| * L / 2 + |F| * L
  have hR_nn : 0 ≤ R := by linarith [hε.1, hε.2]
  have hMR_nn : 0 ≤ M_R := by positivity
  have hab : -L / 2 ≤ L / 2 := by linarith
  have ha_cont := continuous_shootA hF κ_y ε L
  have hb_cont := continuous_shootB hF κ_y ε L
  have hφ_cont := continuous_shootPhi κ_y L
  have hr_cont : Continuous r := ha_cont.sub (continuous_const.mul hφ_cont)
  have hα_cont : Continuous fun t ↦ localPotential F ε t := by
    simp only [localPotential_def]; fun_prop
  have hΦ2_pos : 0 < Φ2 := shootPhiSqInt_pos hκ hL
  have hr_orth : ∫ x in (-L / 2)..(L / 2), r x * φ x = 0 := shootRem_orth hF hL hκ
  have ha_pyth : ∫ x in (-L / 2)..(L / 2), (a x) ^ 2 =
      c ^ 2 * Φ2 + ∫ x in (-L / 2)..(L / 2), (r x) ^ 2 := by
    have hfun : (fun x ↦ (a x) ^ 2) =
        fun x ↦ c ^ 2 * (φ x) ^ 2 + (2 * c) * (r x * φ x) + (r x) ^ 2 := by
      ext x; dsimp [r, shootRem]; ring
    have hi1 : IntervalIntegrable (fun x ↦ c ^ 2 * (φ x) ^ 2) volume (-L / 2) (L / 2) :=
      (continuous_const.mul (hφ_cont.pow 2)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x ↦ (2 * c) * (r x * φ x)) volume (-L / 2) (L / 2) :=
      (continuous_const.mul (hr_cont.mul hφ_cont)).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun x ↦ (r x) ^ 2) volume (-L / 2) (L / 2) :=
      (hr_cont.pow 2).intervalIntegrable _ _
    rw [hfun, intervalIntegral.integral_add (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hr_orth]
    dsimp [Φ2, shootPhiSqInt]; ring
  have hα_bound : ∀ x ∈ Set.Icc (-L / 2) (L / 2), |localPotential F ε x| ≤ M_R := by
    intro x hx
    have hxabs : |x| ≤ L / 2 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
    have hεabs : |ε| ≤ R := abs_le.mpr ⟨hε.1, hε.2⟩
    calc |localPotential F ε x| = |ε + F * x| := by rw [localPotential_def]
      _ ≤ |ε| + |F * x| := abs_add_le _ _
      _ = |ε| + |F| * |x| := by rw [abs_mul]
      _ ≤ R + |F| * (L / 2) := by gcongr
      _ ≤ M_R := by dsimp [M_R]; linarith [mul_nonneg (abs_nonneg F) hL.le]
  have hb_bound : ∫ x in (-L / 2)..(L / 2), (b x) ^ 2 ≤
      (M_R ^ 2 / κ_y ^ 2) * ∫ x in (-L / 2)..(L / 2), (a x) ^ 2 := by
    have hb_deriv_sq : ∀ x ∈ Set.Icc (-L / 2) (L / 2),
        κ_y ^ 2 * (b x) ^ 2 - κ_y * (2 * b x * deriv b x) ≤
          (localPotential F ε x * a x) ^ 2 := fun x _ ↦ by
      have hdb := hasDerivAt_shootB hF κ_y ε L x
      have h1 : deriv b x - κ_y * b x = localPotential F ε x * a x := by
        rw [hdb.deriv]; dsimp [a, b]; ring
      rw [← h1]; nlinarith [sq_nonneg (deriv b x)]
    have hdb_sq (x : ℝ) : HasDerivAt (fun t ↦ (b t) ^ 2) (2 * b x * deriv b x) x := by
      have hd := hasDerivAt_shootB hF κ_y ε L x
      change HasDerivAt b _ x at hd
      rw [← hd.deriv] at hd
      refine (hd.pow 2).congr_deriv ?_
      ring
    have hcont_db : Continuous (deriv b) := by
      have heq : deriv b = fun x ↦ κ_y * b x + localPotential F ε x * a x :=
        funext fun x ↦ (hasDerivAt_shootB hF κ_y ε L x).deriv
      rw [heq]; exact (continuous_const.mul hb_cont).add (hα_cont.mul ha_cont)
    have hi_b2 : IntervalIntegrable (fun x ↦ κ_y ^ 2 * (b x) ^ 2) volume (-L / 2) (L / 2) :=
      (continuous_const.mul (hb_cont.pow 2)).intervalIntegrable _ _
    have hi_db : IntervalIntegrable (fun x ↦ κ_y * (2 * b x * deriv b x)) volume (-L / 2) (L / 2) :=
      (continuous_const.mul ((continuous_const.mul hb_cont).mul hcont_db)).intervalIntegrable _ _
    have hi_rhs : IntervalIntegrable (fun x ↦ (localPotential F ε x * a x) ^ 2)
        volume (-L / 2) (L / 2) :=
      ((hα_cont.mul ha_cont).pow 2).intervalIntegrable _ _
    have hmono := intervalIntegral.integral_mono_on hab (hi_b2.sub hi_db) hi_rhs hb_deriv_sq
    have hftc : ∫ x in (-L / 2)..(L / 2), (2 * b x * deriv b x) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hdb_sq x)
        (((continuous_const.mul hb_cont).mul hcont_db).intervalIntegrable _ _)]
      simp [b, shootB_at_neg_half hF, hbc]
    rw [intervalIntegral.integral_sub hi_b2 hi_db, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hftc, mul_zero, sub_zero] at hmono
    have hmono2 : ∫ x in (-L / 2)..(L / 2), (localPotential F ε x * a x) ^ 2 ≤
        M_R ^ 2 * ∫ x in (-L / 2)..(L / 2), (a x) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hab hi_rhs
        ((continuous_const.mul (ha_cont.pow 2)).intervalIntegrable _ _) fun x hx ↦ ?_
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [sq_le_sq, abs_of_nonneg hMR_nn]
      exact hα_bound x hx
    have hcomb : κ_y ^ 2 * ∫ x in (-L / 2)..(L / 2), (b x) ^ 2 ≤
        M_R ^ 2 * ∫ x in (-L / 2)..(L / 2), (a x) ^ 2 := hmono.trans hmono2
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hκ)]
    linarith [mul_comm (κ_y ^ 2) (∫ x in (-L / 2)..(L / 2), (b x) ^ 2)]
  let H : ℝ → ℝ := fun x ↦
    ∫ t in (-L / 2)..x, Real.exp (κ_y * t) * (-localPotential F ε t * b t)
  let h : ℝ → ℝ := fun x ↦ Real.exp (-κ_y * x) * H x
  have hg_cont : Continuous fun t ↦ Real.exp (κ_y * t) * (-localPotential F ε t * b t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((hα_cont.neg).mul hb_cont)
  have hH_deriv (x : ℝ) : HasDerivAt H (Real.exp (κ_y * x) * (-localPotential F ε x * b x)) x :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable _ _)
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
  have hdiff_zero (x : ℝ) : HasDerivAt (fun t ↦ Real.exp (κ_y * t) * r t - H t) 0 x := by
    have hr_deriv : HasDerivAt r (-κ_y * r x - localPotential F ε x * b x) x := by
      have hφ_deriv : HasDerivAt φ (-κ_y * φ x) x := by
        have hlin : HasDerivAt (fun t ↦ -κ_y * (t + L / 2)) (-κ_y) x := by
          simpa using ((hasDerivAt_id x).add_const (L / 2)).const_mul (-κ_y)
        exact hlin.exp.congr_deriv (by dsimp [φ, shootPhi]; ring)
      exact ((hasDerivAt_shootA hF κ_y ε L x).sub (hφ_deriv.const_mul c)).congr_deriv (by
        dsimp [a, r, shootRem]; ring)
    have hexp_deriv : HasDerivAt (fun t ↦ Real.exp (κ_y * t)) (κ_y * Real.exp (κ_y * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul κ_y).exp
    exact ((hexp_deriv.mul hr_deriv).sub (hH_deriv x)).congr_deriv (by ring)
  have hr_eq_h (x : ℝ) : r x = (1 - c) * φ x + h x := by
    have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hdiff_zero t).differentiableAt)
      (fun t ↦ (hdiff_zero t).deriv) x (-L / 2)
    have hH0 : H (-L / 2) = 0 := intervalIntegral.integral_same
    have hr0 : r (-L / 2) = 1 - c := by
      dsimp [r, shootRem, a, φ, shootPhi]; rw [shootA_at_neg_half hF]
      rw [show -L / 2 + L / 2 = 0 by ring, mul_zero, Real.exp_zero, mul_one]
    rw [hH0, sub_zero, hr0] at hconst
    have heq := congrArg (Real.exp (-κ_y * x) * ·) hconst
    have hleft : Real.exp (-κ_y * x) * (Real.exp (κ_y * x) * r x - H x) = r x - h x := by
      rw [mul_sub, ← mul_assoc, ← Real.exp_add, show -κ_y * x + κ_y * x = 0 by ring,
        Real.exp_zero, one_mul]
    have hright : Real.exp (-κ_y * x) * (Real.exp (κ_y * (-L / 2)) * (1 - c)) = (1 - c) * φ x := by
      rw [← mul_assoc, ← Real.exp_add, show -κ_y * x + κ_y * (-L / 2) = -κ_y * (x + L / 2) by ring]
      dsimp [φ, shootPhi]; ring
    linarith
  have hh_cont : Continuous h :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (intervalIntegral.continuous_primitive (fun u v ↦ hg_cont.intervalIntegrable u v) (-L / 2))
  have hr_sq_le_hh : ∫ x in (-L / 2)..(L / 2), (r x) ^ 2 ≤
      ∫ x in (-L / 2)..(L / 2), (h x) ^ 2 := by
    have h1 : ∫ x in (-L / 2)..(L / 2), (r x) ^ 2 = ∫ x in (-L / 2)..(L / 2), r x * h x := by
      have hfun : (fun x ↦ (r x) ^ 2) = fun x ↦ (1 - c) * (r x * φ x) + r x * h x := by
        ext x; calc (r x) ^ 2 = r x * r x := sq (r x)
          _ = r x * ((1 - c) * φ x + h x) := by rw [hr_eq_h x]
          _ = (1 - c) * (r x * φ x) + r x * h x := by ring
      have hi1 : IntervalIntegrable (fun x ↦ (1 - c) * (r x * φ x)) volume (-L / 2) (L / 2) :=
        (continuous_const.mul (hr_cont.mul hφ_cont)).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun x ↦ r x * h x) volume (-L / 2) (L / 2) :=
        (hr_cont.mul hh_cont).intervalIntegrable _ _
      rw [hfun, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
        hr_orth, mul_zero, zero_add]
    have hcs := intervalIntegral_mul_sq_le hab hr_cont hh_cont
    rw [← h1] at hcs
    by_cases hr0 : ∫ x in (-L / 2)..(L / 2), (r x) ^ 2 = 0
    · rw [hr0]; exact intervalIntegral.integral_nonneg hab fun x _ ↦ sq_nonneg _
    · have hr_pos : 0 < ∫ x in (-L / 2)..(L / 2), (r x) ^ 2 :=
        lt_of_le_of_ne (intervalIntegral.integral_nonneg hab fun x _ ↦ sq_nonneg _) (Ne.symm hr0)
      nlinarith
  have hh_pointwise : ∀ x ∈ Set.Icc (-L / 2) (L / 2),
      (h x) ^ 2 ≤ (M_R ^ 2 / (2 * κ_y)) * ∫ t in (-L / 2)..(L / 2), (b t) ^ 2 := by
    intro x hx
    have hax : -L / 2 ≤ x := hx.1
    have hx_abs : h x = ∫ t in (-L / 2)..x,
        Real.exp (-κ_y * (x - t)) * (-localPotential F ε t * b t) := by
      dsimp [h, H]; rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    have hext_cont : Continuous fun t ↦ Real.exp (-κ_y * (x - t)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
    have hnegb_cont : Continuous fun t ↦ -localPotential F ε t * b t := (hα_cont.neg).mul hb_cont
    have hcs := intervalIntegral_mul_sq_le hax hext_cont hnegb_cont
    rw [← hx_abs] at hcs
    have hint_e : ∫ t in (-L / 2)..x, (Real.exp (-κ_y * (x - t))) ^ 2 ≤ 1 / (2 * κ_y) := by
      have hd : ∀ t ∈ Set.uIcc (-L / 2) x,
          HasDerivAt (fun s ↦ Real.exp (-2 * κ_y * (x - s)) / (2 * κ_y))
            ((Real.exp (-κ_y * (x - t))) ^ 2) t := fun t _ ↦ by
        refine ((((hasDerivAt_id t).const_sub x).const_mul (-2 * κ_y)).exp.div_const
          (2 * κ_y)).congr_deriv ?_
        have hsq : Real.exp (-2 * κ_y * (x - t)) = (Real.exp (-κ_y * (x - t))) ^ 2 := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        simp only [id_eq]; rw [hsq]; field_simp [hκ.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((hext_cont.pow 2).intervalIntegrable _ _)]
      simp only [sub_self, mul_zero, Real.exp_zero]
      linarith [div_pos (Real.exp_pos (-2 * κ_y * (x - -L / 2))) (by positivity : 0 < 2 * κ_y)]
    have hint_b : ∫ t in (-L / 2)..x, (-localPotential F ε t * b t) ^ 2 ≤
        M_R ^ 2 * ∫ t in (-L / 2)..(L / 2), (b t) ^ 2 := by
      have h1 : ∫ t in (-L / 2)..x, (-localPotential F ε t * b t) ^ 2 ≤
          ∫ t in (-L / 2)..x, M_R ^ 2 * (b t) ^ 2 := by
        refine intervalIntegral.integral_mono_on hax
          ((hnegb_cont.pow 2).intervalIntegrable (-L / 2) x)
          ((continuous_const.mul (hb_cont.pow 2)).intervalIntegrable (-L / 2) x) fun t ht ↦ ?_
        have htL : t ∈ Set.Icc (-L / 2) (L / 2) := ⟨ht.1, ht.2.trans hx.2⟩
        rw [mul_pow, neg_sq]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [sq_le_sq, abs_of_nonneg hMR_nn]
        exact hα_bound t htL
      rw [intervalIntegral.integral_const_mul] at h1
      have h2 : ∫ t in (-L / 2)..x, (b t) ^ 2 ≤ ∫ t in (-L / 2)..(L / 2), (b t) ^ 2 :=
        intervalIntegral.integral_mono_interval le_rfl hax hx.2
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          ((hb_cont.pow 2).intervalIntegrable (-L / 2) (L / 2))
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
    calc (h x) ^ 2 ≤ (∫ t in (-L / 2)..x, (Real.exp (-κ_y * (x - t))) ^ 2) *
          (∫ t in (-L / 2)..x, (-localPotential F ε t * b t) ^ 2) := hcs
      _ ≤ (1 / (2 * κ_y)) * (M_R ^ 2 * ∫ t in (-L / 2)..(L / 2), (b t) ^ 2) :=
        mul_le_mul hint_e hint_b (intervalIntegral.integral_nonneg hax fun _ _ ↦ sq_nonneg _)
          (by positivity)
      _ = (M_R ^ 2 / (2 * κ_y)) * ∫ t in (-L / 2)..(L / 2), (b t) ^ 2 := by ring
  have hh_l2 : ∫ x in (-L / 2)..(L / 2), (h x) ^ 2 ≤
      (M_R ^ 2 * L / (2 * κ_y)) * ∫ t in (-L / 2)..(L / 2), (b t) ^ 2 := by
    have h1 : ∫ x in (-L / 2)..(L / 2), (h x) ^ 2 ≤
        ∫ _ in (-L / 2)..(L / 2), (M_R ^ 2 / (2 * κ_y)) * ∫ t in (-L / 2)..(L / 2), (b t) ^ 2 :=
      intervalIntegral.integral_mono_on hab ((hh_cont.pow 2).intervalIntegrable (-L / 2) (L / 2))
        (continuous_const.intervalIntegrable (-L / 2) (L / 2)) hh_pointwise
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    calc ∫ x in (-L / 2)..(L / 2), (h x) ^ 2
        ≤ (L / 2 - -L / 2) * ((M_R ^ 2 / (2 * κ_y)) * ∫ t in (-L / 2)..(L / 2), (b t) ^ 2) := h1
      _ = (M_R ^ 2 * L / (2 * κ_y)) * ∫ t in (-L / 2)..(L / 2), (b t) ^ 2 := by ring
  have hr_l2 : ∫ x in (-L / 2)..(L / 2), (r x) ^ 2 ≤
      (M_R ^ 4 * L / (2 * κ_y ^ 3)) * ∫ x in (-L / 2)..(L / 2), (a x) ^ 2 := by
    calc ∫ x in (-L / 2)..(L / 2), (r x) ^ 2
        ≤ ∫ x in (-L / 2)..(L / 2), (h x) ^ 2 := hr_sq_le_hh
      _ ≤ (M_R ^ 2 * L / (2 * κ_y)) * ∫ t in (-L / 2)..(L / 2), (b t) ^ 2 := hh_l2
      _ ≤ (M_R ^ 2 * L / (2 * κ_y)) *
          ((M_R ^ 2 / κ_y ^ 2) * ∫ x in (-L / 2)..(L / 2), (a x) ^ 2) :=
        mul_le_mul_of_nonneg_left hb_bound (by positivity)
      _ = (M_R ^ 4 * L / (2 * κ_y ^ 3)) * ∫ x in (-L / 2)..(L / 2), (a x) ^ 2 := by ring
  have hc_sub : |c - 1| ≤ Real.sqrt ((M_R ^ 4 * L / (2 * κ_y ^ 3)) *
      (∫ x in (-L / 2)..(L / 2), (a x) ^ 2) / Φ2) := by
    have h1 : ∫ x in (-L / 2)..(L / 2), (r x * φ x - h x * φ x) = (1 - c) * Φ2 := by
      have hfun : (fun x ↦ r x * φ x - h x * φ x) = fun x ↦ (1 - c) * (φ x) ^ 2 := by
        ext x; have hx := hr_eq_h x; calc r x * φ x - h x * φ x = (r x - h x) * φ x := by ring
          _ = ((1 - c) * φ x) * φ x := by rw [show r x - h x = (1 - c) * φ x by linarith]
          _ = (1 - c) * (φ x) ^ 2 := by ring
      rw [hfun, intervalIntegral.integral_const_mul]; rfl
    have hi1 : IntervalIntegrable (fun x ↦ r x * φ x) volume (-L / 2) (L / 2) :=
      (hr_cont.mul hφ_cont).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x ↦ h x * φ x) volume (-L / 2) (L / 2) :=
      (hh_cont.mul hφ_cont).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hi1 hi2, hr_orth, zero_sub] at h1
    have hcs := intervalIntegral_mul_sq_le hab hh_cont hφ_cont
    change (∫ x in (-L / 2)..(L / 2), h x * φ x) ^ 2 ≤
      (∫ x in (-L / 2)..(L / 2), (h x) ^ 2) * Φ2 at hcs
    have hleft : (c - 1) * Φ2 = ∫ x in (-L / 2)..(L / 2), h x * φ x := by linarith
    have hc_sq : (c - 1) ^ 2 * Φ2 ^ 2 ≤ (∫ x in (-L / 2)..(L / 2), (h x) ^ 2) * Φ2 := by
      rw [← hleft] at hcs; linarith [hcs]
    have hc_sq2 : (c - 1) ^ 2 ≤ (∫ x in (-L / 2)..(L / 2), (h x) ^ 2) / Φ2 := by
      rw [le_div_iff₀ hΦ2_pos]
      have hdiv := div_le_div_of_nonneg_right hc_sq hΦ2_pos.le
      rwa [show (c - 1) ^ 2 * Φ2 ^ 2 / Φ2 = (c - 1) ^ 2 * Φ2 by field_simp [hΦ2_pos.ne'],
        mul_div_cancel_right₀ _ hΦ2_pos.ne'] at hdiv
    have hc_sq3 : (c - 1) ^ 2 ≤ (M_R ^ 4 * L / (2 * κ_y ^ 3)) *
        (∫ x in (-L / 2)..(L / 2), (a x) ^ 2) / Φ2 := by
      refine hc_sq2.trans (div_le_div_of_nonneg_right ?_ hΦ2_pos.le)
      exact hh_l2.trans ((mul_le_mul_of_nonneg_left hb_bound (by positivity)).trans_eq (by ring))
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hc_sq3
  exact ⟨ha_pyth, hb_bound, hr_l2, hc_sub⟩

/-- Positivity and lower norm domination of the leading boundary-exponential amplitude
`shootProjC` when the asymptotic parameter $(R + |F|L/2 + |F|L)^4 L / (2\kappa_y^3) \le 1/8$. -/
theorem shootAB_c_pos {F L R κ_y ε : ℝ} (hF : F ≠ 0) (hL : 0 < L)
    (hκ : 0 < κ_y) (hMR_κ : (R + |F| * L / 2 + |F| * L) ^ 4 * L / (2 * κ_y ^ 3) ≤ 1 / 8)
    (hε : ε ∈ Set.Icc (-R) R) (hbc : shootB F κ_y ε L (L / 2) = 0) :
    0 < shootProjC F κ_y ε L ∧
      1 / 2 * ∫ x in (-L / 2)..(L / 2), (shootA F κ_y ε L x) ^ 2 ≤
        (shootProjC F κ_y ε L) ^ 2 * shootPhiSqInt κ_y L := by
  have hΦ2_pos := shootPhiSqInt_pos hκ hL
  obtain ⟨ha_pyth, _, hr_l2, hc_sub⟩ := shootAB_l2_estimates hF hL hκ hε hbc
  set I_a := ∫ x in (-L / 2)..(L / 2), (shootA F κ_y ε L x) ^ 2
  set c := shootProjC F κ_y ε L
  set Φ2 := shootPhiSqInt κ_y L
  set η := (R + |F| * L / 2 + |F| * L) ^ 4 * L / (2 * κ_y ^ 3)
  have hI_nn : 0 ≤ I_a := intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
  have hc2 : 7 / 8 * I_a ≤ c ^ 2 * Φ2 := by nlinarith
  have hc2' : 1 / 2 * I_a ≤ c ^ 2 * Φ2 := by linarith
  have hIa_le : I_a ≤ 2 * (c ^ 2 * Φ2) := by linarith
  have hc_abs : |c - 1| ≤ |c| / 2 := by
    have hsq : η * I_a / Φ2 ≤ (1 / 8) * (2 * (c ^ 2 * Φ2)) / Φ2 := by gcongr
    have hsimp : (1 / 8) * (2 * (c ^ 2 * Φ2)) / Φ2 = (|c| / 2) ^ 2 := by
      field_simp [hΦ2_pos.ne']; rw [sq_abs]; ring
    rw [hsimp] at hsq
    calc |c - 1| ≤ Real.sqrt (η * I_a / Φ2) := hc_sub
      _ ≤ Real.sqrt ((|c| / 2) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = |c| / 2 := Real.sqrt_sq (by positivity)
  have hc_pos : 0 < c := by
    have := abs_le.mp hc_abs
    rcases le_total 0 c with h | h
    · rw [abs_of_nonneg h] at this; linarith
    · rw [abs_of_nonpos h] at this; linarith
  exact ⟨hc_pos, hc2'⟩

end Papers.arxiv_2409_04595

end
