module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akinori Nishino, Naomichi Hatano, "Exact
   time-evolving scattering states in open quantum-dot systems with an interaction: Discovery of
   time-evolving resonant states", arXiv:2403.10251 (v3), https://arxiv.org/abs/2403.10251, DOI:
   https://doi.org/10.1088/1751-8121/ad4d31. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_10251.DoubleQuantumDot
public import Papers.arxiv_2403_10251.Wavefunctions
public import Papers.arxiv_2403_10251.SchrodingerEq
public import Papers.arxiv_2403_10251.TwoBodyResonantStates
public import Papers.arxiv_2403_10251.ExistenceSurvivalProbabilities

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Exceptional-Point Time-Evolving Two-Body Resonant States

This module proves that the exceptional-point ($\eta = 0$) time-evolving two-body resonant state
`DoubleQuantumDot.twoBodyResonantWavefunctionEP` satisfies fermionic antisymmetry, localized
double-occupancy initial conditions at $t = 0$, `IsTwoElectronSchrodingerSol` at $\eta = 0$, causal
compact support, $L^2$-normalizability at all $t \in \mathbb{R}$, $\eta \to 0$ convergence of the
two-body resonant amplitudes and $P_{m\mathrm{d}}^{(2)}(x, t)$, and parallel-DQD non-vacuity.

## Source correspondence
- `t-dep-DQD_20240223_arXiv.tex` (`arXiv:2403.10251v3`):
  - Exceptional-point two-body resonant states: Section 4.2,
    lines 2354–2357; existence probability: Section 4.3,
    lines 2464–2474.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2403_10251

private lemma one_div_I_eq_neg_I : (1 / Complex.I : ℂ) = -Complex.I := by simp [one_div]
private lemma gamma_eq (dqd : DoubleQuantumDot) (α β : Fin 2) :
    dqd.gamma α β = (1 / 2 : ℂ) * ∑ m : Fin 2, star (dqd.v m α) * dqd.v m β := rfl
private lemma oneBodyResEnergy_eq (dqd : DoubleQuantumDot) (s : BranchSign) :
    dqd.oneBodyResEnergy s =
      dqd.epsBar - Complex.I * dqd.gammaBar + Complex.I * dqd.etaSigned s / 2 := rfl
private lemma oneBodyResEnergyZero_eq (dqd : DoubleQuantumDot) :
    dqd.oneBodyResEnergyZero = dqd.epsBar - Complex.I * dqd.gammaBar := rfl
private lemma twoBodyResEnergy_eq (dqd : DoubleQuantumDot) :
    dqd.twoBodyResEnergy = 2 * dqd.epsBar + dqd.uPrime - 2 * Complex.I * dqd.gammaBar := rfl
private lemma twoBodyResEnergy_eq_two_mul_oneBodyResEnergyZero (dqd : DoubleQuantumDot) :
    dqd.twoBodyResEnergy = 2 * dqd.oneBodyResEnergyZero + dqd.uPrime := by
  rw [twoBodyResEnergy_eq, oneBodyResEnergyZero_eq]; ring
private lemma lambda_eq (dqd : DoubleQuantumDot) (α : Fin 2) (s : BranchSign) : dqd.lambda α s =
    (1 / 2 : ℂ) * (Complex.I * dqd.deltaEps α + dqd.deltaGamma α + dqd.etaSigned s) := rfl
private lemma lambdaZero_eq (dqd : DoubleQuantumDot) (α : Fin 2) :
    dqd.lambdaZero α = (1 / 2 : ℂ) * (Complex.I * dqd.deltaEps α + dqd.deltaGamma α) := rfl
private lemma couplingY_eq (dqd : DoubleQuantumDot) (m α : Fin 2) (s : BranchSign) :
    dqd.couplingY m α s = (1 / dqd.etaSigned s) *
      (Complex.I * dqd.lambda α s.flip * dqd.v m (otherDot α) +
        (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) * dqd.v m α) := rfl
private noncomputable def epLinCoeff (dqd : DoubleQuantumDot) (m α : Fin 2) : ℂ :=
  Complex.I * dqd.lambdaZero α * dqd.v m (otherDot α) +
    (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) * dqd.v m α
private noncomputable def epWaveRate (dqd : DoubleQuantumDot) : ℂ :=
  Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergyZero)
private noncomputable def smoothLeadDotEP (dqd : DoubleQuantumDot) (m α : Fin 2) (u : ℝ) : ℂ :=
  dotSign α * (epLinCoeff dqd m α * (u : ℂ) - Complex.I * dqd.v m (otherDot α)) *
    Complex.exp (epWaveRate dqd * (u : ℂ))
private noncomputable def smoothKernelEP (dqd : DoubleQuantumDot) (m₁ m₂ : Fin 2) (u : ℝ) : ℂ :=
  Complex.I * ∑ α : Fin 2, dqd.v m₁ α * smoothLeadDotEP dqd m₂ α u
private noncomputable def stationaryLeadDotEP (dqd : DoubleQuantumDot) (m α : Fin 2) (x : ℝ) : ℂ :=
  smoothLeadDotEP dqd m α x * heavisideHalf x
private noncomputable def stationaryLeadEP (dqd : DoubleQuantumDot) (m₁ m₂ : Fin 2) (x₁ x₂ : ℝ) :
    ℂ := smoothKernelEP dqd m₁ m₂ (x₂ - x₁) * Complex.exp (Complex.I * dqd.twoBodyResEnergy * x₁) *
      heavisideHalf (x₂ - x₁) * heavisideHalf x₁ -
    smoothKernelEP dqd m₂ m₁ (x₁ - x₂) * Complex.exp (Complex.I * dqd.twoBodyResEnergy * x₂) *
      heavisideHalf (x₁ - x₂) * heavisideHalf x₂
private lemma twoBodyResonantLeadEP_eq (dqd : DoubleQuantumDot) (m₁ m₂ : Fin 2) (x₁ x₂ t : ℝ) :
    dqd.twoBodyResonantLeadEP m₁ m₂ x₁ x₂ t =
      let m : Fin 2 → Fin 2 := ![m₁, m₂]; let x : Fin 2 → ℝ := ![x₁, x₂]
      Complex.I * ∑ Q : Equiv.Perm (Fin 2), ∑ α : Fin 2, dotSign α * (Equiv.Perm.sign Q : ℂ) *
        dqd.v (m (Q 0)) α * (epLinCoeff dqd (m (Q 1)) α * ((x (Q 1) : ℂ) - x (Q 0)) -
          Complex.I * dqd.v (m (Q 1)) (otherDot α)) *
        Complex.exp (Complex.I * dqd.twoBodyResEnergy * ((x (Q 1) : ℂ) - t) -
          Complex.I * dqd.oneBodyResEnergyZero * ((x (Q 1) : ℂ) - x (Q 0))) *
        heavisideZero (t - x (Q 1)) * heavisideHalf (x (Q 1) - x (Q 0)) *
        heavisideHalf (x (Q 0)) := rfl
private lemma twoBodyResonantLeadDotEP_eq (dqd : DoubleQuantumDot) (m α : Fin 2) (x t : ℝ) :
    dqd.twoBodyResonantLeadDotEP m α x t = dotSign α * (epLinCoeff dqd m α * (x : ℂ) -
      Complex.I * dqd.v m (otherDot α)) * Complex.exp (Complex.I * dqd.twoBodyResEnergy *
        ((x : ℂ) - t) - Complex.I * dqd.oneBodyResEnergyZero * x) * heavisideZero (t - x) *
      heavisideHalf x := rfl
private lemma twoBodyResonantLead_eq_sum_leadDot (dqd : DoubleQuantumDot) (m₁ m₂ : Fin 2)
    (x₁ x₂ t : ℝ) : dqd.twoBodyResonantLead m₁ m₂ x₁ x₂ t =
      Complex.I * ∑ Q : Equiv.Perm (Fin 2), (Equiv.Perm.sign Q : ℂ) * ∑ α : Fin 2,
        dqd.v (![m₁, m₂] (Q 0)) α * dqd.twoBodyResonantLeadDot (![m₁, m₂] (Q 1)) α
          (![x₁, x₂] (Q 1) - ![x₁, x₂] (Q 0)) (t - ![x₁, x₂] (Q 0)) *
          heavisideHalf (![x₁, x₂] (Q 0)) := by
  rw [dqd.twoBodyResonantLead_eq]; dsimp only; congr 1; refine Finset.sum_congr rfl fun Q _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  set a := ![x₁, x₂] (Q 0); set b := ![x₁, x₂] (Q 1)
  rw [dqd.twoBodyResonantLeadDot_eq, sum_branchSign, sum_branchSign,
    show (t - a) - (b - a) = t - b by ring,
    show ((b - a : ℝ) : ℂ) - ((t - a : ℝ) : ℂ) = (b : ℂ) - t by push_cast; ring,
    show ((b - a : ℝ) : ℂ) = (b : ℂ) - a by push_cast; ring]; ring
private lemma twoBodyResonantLeadEP_eq_sum_leadDotEP (dqd : DoubleQuantumDot) (m₁ m₂ : Fin 2)
    (x₁ x₂ t : ℝ) : dqd.twoBodyResonantLeadEP m₁ m₂ x₁ x₂ t =
      Complex.I * ∑ Q : Equiv.Perm (Fin 2), (Equiv.Perm.sign Q : ℂ) * ∑ α : Fin 2,
        dqd.v (![m₁, m₂] (Q 0)) α * dqd.twoBodyResonantLeadDotEP (![m₁, m₂] (Q 1)) α
          (![x₁, x₂] (Q 1) - ![x₁, x₂] (Q 0)) (t - ![x₁, x₂] (Q 0)) *
          heavisideHalf (![x₁, x₂] (Q 0)) := by
  rw [twoBodyResonantLeadEP_eq]; dsimp only; congr 1; refine Finset.sum_congr rfl fun Q _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  set a := ![x₁, x₂] (Q 0); set b := ![x₁, x₂] (Q 1)
  rw [twoBodyResonantLeadDotEP_eq, show (t - a) - (b - a) = t - b by ring,
    show ((b - a : ℝ) : ℂ) - ((t - a : ℝ) : ℂ) = (b : ℂ) - t by push_cast; ring,
    show ((b - a : ℝ) : ℂ) = (b : ℂ) - a by push_cast; ring]; ring
private lemma continuous_smoothLeadDotEP (dqd : DoubleQuantumDot) (m α : Fin 2) :
    Continuous (smoothLeadDotEP dqd m α) := by unfold smoothLeadDotEP; fun_prop
private lemma continuous_smoothKernelEP (dqd : DoubleQuantumDot) (m₁ m₂ : Fin 2) :
    Continuous (smoothKernelEP dqd m₁ m₂) := by
  have := continuous_smoothLeadDotEP dqd m₂ 0; have := continuous_smoothLeadDotEP dqd m₂ 1
  unfold smoothKernelEP; simp_rw [sum_fin2]; fun_prop
private lemma step_causal_triangle_eq (a b t : ℝ) :
    heavisideZero (t - b) * heavisideHalf (b - a) =
      heavisideHalf (b - a) * heavisideZero (t - a) * heavisideZero (t - b) := by
  rcases le_or_gt t b with htb | htb
  · simp [heavisideZero_nonpos (sub_nonpos.mpr htb)]
  · rcases lt_or_ge b a with hba | hba
    exacts [by simp [heavisideHalf_neg (sub_neg.mpr hba)], by simp [heavisideZero_pos
      (sub_pos.mpr htb), heavisideZero_pos (by linarith : 0 < t - a)]]
private lemma twoBodyResonantLeadDotEP_eq_stationary (dqd : DoubleQuantumDot) (m α : Fin 2)
    (x t : ℝ) : dqd.twoBodyResonantLeadDotEP m α x t = stationaryLeadDotEP dqd m α x *
      Complex.exp (-Complex.I * dqd.twoBodyResEnergy * t) * heavisideZero (t - x) := by
  rw [twoBodyResonantLeadDotEP_eq]; dsimp only [stationaryLeadDotEP, smoothLeadDotEP, epWaveRate]
  rw [show Complex.exp (Complex.I * dqd.twoBodyResEnergy * ((x : ℂ) - t) -
        Complex.I * dqd.oneBodyResEnergyZero * x) =
      Complex.exp (Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergyZero) * x) *
        Complex.exp (-Complex.I * dqd.twoBodyResEnergy * t) by
    rw [← Complex.exp_add]; congr 1
    linear_combination Complex.I * (x : ℂ) * twoBodyResEnergy_eq_two_mul_oneBodyResEnergyZero dqd]
  ring
private lemma twoBodyResonantLeadEP_eq_stationary (dqd : DoubleQuantumDot) (m₁ m₂ : Fin 2)
    (x₁ x₂ t : ℝ) : dqd.twoBodyResonantLeadEP m₁ m₂ x₁ x₂ t =
      stationaryLeadEP dqd m₁ m₂ x₁ x₂ * Complex.exp (-Complex.I * dqd.twoBodyResEnergy * t) *
        heavisideZero (t - x₁) * heavisideZero (t - x₂) := by
  have hterm (a b : ℝ) (ma mb : Fin 2) :
      Complex.I * ∑ α : Fin 2, dqd.v ma α *
          dqd.twoBodyResonantLeadDotEP mb α (b - a) (t - a) * heavisideHalf a =
        smoothKernelEP dqd ma mb (b - a) * Complex.exp (Complex.I * dqd.twoBodyResEnergy * a) *
          heavisideHalf (b - a) * heavisideHalf a *
          Complex.exp (-Complex.I * dqd.twoBodyResEnergy * t) *
          heavisideZero (t - a) * heavisideZero (t - b) := by
    simp_rw [twoBodyResonantLeadDotEP_eq_stationary, stationaryLeadDotEP]
    rw [show (t - a) - (b - a) = t - b by ring,
      show Complex.exp (-Complex.I * dqd.twoBodyResEnergy * ((t - a : ℝ) : ℂ)) =
        Complex.exp (Complex.I * dqd.twoBodyResEnergy * a) *
          Complex.exp (-Complex.I * dqd.twoBodyResEnergy * t) by
        rw [← Complex.exp_add]; congr 1; push_cast; ring]
    have hs := congr_arg Complex.ofReal (step_causal_triangle_eq a b t)
    simp only [Complex.ofReal_mul] at hs; dsimp only [smoothKernelEP]; simp only [sum_fin2]
    linear_combination Complex.I * (dqd.v ma 0 * smoothLeadDotEP dqd mb 0 (b - a) +
        dqd.v ma 1 * smoothLeadDotEP dqd mb 1 (b - a)) *
      Complex.exp (Complex.I * dqd.twoBodyResEnergy * a) *
      Complex.exp (-Complex.I * dqd.twoBodyResEnergy * t) * (heavisideHalf a : ℂ) * hs
  rw [twoBodyResonantLeadEP_eq_sum_leadDotEP, sum_perm_fin2_apply]
  simp only [Equiv.Perm.one_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_sub]
  rw [hterm x₁ x₂ m₁ m₂, hterm x₂ x₁ m₂ m₁]; dsimp only [stationaryLeadEP]; ring
private lemma stationaryLeadDotEP_siegert (dqd : DoubleQuantumDot) (m α : Fin 2) {x : ℝ}
    (hx : x < 0) : stationaryLeadDotEP dqd m α x = 0 := by
  simp [stationaryLeadDotEP, heavisideHalf_neg hx]
private lemma stationaryLeadEP_siegert (dqd : DoubleQuantumDot) (m₁ m₂ : Fin 2) {x₁ x₂ : ℝ}
    (hx : x₁ < 0 ∨ x₂ < 0) : stationaryLeadEP dqd m₁ m₂ x₁ x₂ = 0 := by
  have hvan (y₁ y₂ : ℝ) (hy₁ : y₁ < 0) :
      (heavisideHalf (y₂ - y₁) : ℂ) * (heavisideHalf y₁ : ℂ) = 0 ∧
      (heavisideHalf (y₁ - y₂) : ℂ) * (heavisideHalf y₂ : ℂ) = 0 :=
    ⟨by simp [heavisideHalf_neg hy₁], (lt_or_ge y₂ 0).elim (fun h ↦ by simp [heavisideHalf_neg h])
      fun h ↦ by simp [heavisideHalf_neg (by linarith : y₁ - y₂ < 0)]⟩
  dsimp only [stationaryLeadEP]; rcases hx with hx₁ | hx₂
  · obtain ⟨h1, h2⟩ := hvan x₁ x₂ hx₁; simp only [mul_assoc, h1, h2, mul_zero, sub_zero]
  · obtain ⟨h1, h2⟩ := hvan x₂ x₁ hx₂; simp only [mul_assoc, h1, h2, mul_zero, sub_zero]
private lemma hasDerivAt_cexp_mul (c : ℂ) (u : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (c * (y : ℂ))) (c * Complex.exp (c * (u : ℂ))) u := by
  simpa [mul_comm] using ((hasDerivAt_id (u : ℂ)).const_mul c).cexp.comp_ofReal
private lemma hasDerivAt_mul_exp_resEnergy (dqd : DoubleQuantumDot) (A : ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ A * Complex.exp (-Complex.I * dqd.twoBodyResEnergy * τ))
      (-Complex.I * dqd.twoBodyResEnergy * A *
        Complex.exp (-Complex.I * dqd.twoBodyResEnergy * t)) t := by
  convert (hasDerivAt_cexp_mul (-Complex.I * dqd.twoBodyResEnergy) t).const_mul A using 1; ring
private lemma hasDerivAt_sub_left {f : ℝ → ℂ} {df : ℂ} (c y₀ : ℝ)
    (hf : HasDerivAt f df (c - y₀)) : HasDerivAt (fun y : ℝ ↦ f (c - y)) (-df) y₀ := by
  have h := hf.scomp y₀ ((hasDerivAt_id y₀).const_sub c); rwa [neg_one_smul] at h
private lemma hasDerivAt_sub_right {f : ℝ → ℂ} {df : ℂ} (c y₀ : ℝ)
    (hf : HasDerivAt f df (y₀ - c)) : HasDerivAt (fun y : ℝ ↦ f (y - c)) df y₀ := by
  have h := hf.scomp y₀ ((hasDerivAt_id y₀).sub_const c); rwa [one_smul] at h
private lemma eventuallyEq_stepZero_comp (g : ℝ → ℝ) {x₀ : ℝ} (hg : Continuous g) (hne : g x₀ ≠ 0) :
    (fun y : ℝ ↦ heavisideZero (g y)) =ᶠ[nhds x₀] fun _ ↦ heavisideZero (g x₀) :=
  (lt_or_gt_of_ne hne).elim
    (fun h ↦ (hg.continuousAt.eventually (eventuallyEq_heavisideZero_of_neg h)).mono fun _ hy ↦
      hy.trans (heavisideZero_neg h).symm)
    fun h ↦ (hg.continuousAt.eventually (eventuallyEq_heavisideZero_of_pos h)).mono fun _ hy ↦
      hy.trans (heavisideZero_pos h).symm
private lemma eventuallyEq_stepHalf_comp (g : ℝ → ℝ) {x₀ : ℝ} (hg : Continuous g) (hne : g x₀ ≠ 0) :
    (fun y : ℝ ↦ heavisideHalf (g y)) =ᶠ[nhds x₀] fun _ ↦ heavisideHalf (g x₀) :=
  (lt_or_gt_of_ne hne).elim
    (fun h ↦ (hg.continuousAt.eventually (eventuallyEq_heavisideHalf_of_neg h)).mono fun _ hy ↦
      hy.trans (heavisideHalf_neg h).symm)
    fun h ↦ (hg.continuousAt.eventually (eventuallyEq_heavisideHalf_of_pos h)).mono fun _ hy ↦
      hy.trans (heavisideHalf_pos h).symm
private lemma heavisideHalf_add_of_mul_pos {y a : ℝ} (hy : 0 < y * (y + a)) :
    heavisideHalf (y + a) = heavisideHalf y :=
  (mul_pos_iff.mp hy).elim (fun h ↦ by rw [heavisideHalf_pos h.2, heavisideHalf_pos h.1])
    fun h ↦ by rw [heavisideHalf_neg h.2, heavisideHalf_neg h.1]
private lemma smoothLeadDotEP_hasDerivAt (dqd : DoubleQuantumDot) (m α : Fin 2) (u : ℝ) :
    HasDerivAt (smoothLeadDotEP dqd m α) (dotSign α * (epLinCoeff dqd m α +
      epWaveRate dqd * (epLinCoeff dqd m α * (u : ℂ) - Complex.I * dqd.v m (otherDot α))) *
      Complex.exp (epWaveRate dqd * (u : ℂ))) u := by
  have hc := ((hasDerivAt_id' (u : ℂ)).const_mul (epLinCoeff dqd m α)).sub_const
    (Complex.I * dqd.v m (otherDot α)); rw [mul_one] at hc
  convert (hc.comp_ofReal.const_mul (dotSign α)).mul (hasDerivAt_cexp_mul (epWaveRate dqd) u)
    using 1
  · ext y; simp only [smoothLeadDotEP, Pi.mul_apply, mul_assoc]
  · ring
private lemma smoothKernelEP_differentiableAt (dqd : DoubleQuantumDot) (m₁ m₂ : Fin 2) (u : ℝ) :
    ∃ dk : ℂ, HasDerivAt (smoothKernelEP dqd m₁ m₂) dk u :=
  ⟨_, ((((smoothLeadDotEP_hasDerivAt dqd m₂ 0 u).const_mul (dqd.v m₁ 0)).add
    ((smoothLeadDotEP_hasDerivAt dqd m₂ 1 u).const_mul (dqd.v m₁ 1))).const_mul
      Complex.I).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
        simp [smoothKernelEP])⟩
private lemma stationaryLeadEP_pde (dqd : DoubleQuantumDot) (m₁ m₂ : Fin 2)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hx₁₂ : x₁ ≠ x₂) :
    ∃ dg1 dg2 : ℂ, HasDerivAt (fun y : ℝ ↦ stationaryLeadEP dqd m₁ m₂ y x₂) dg1 x₁ ∧
      HasDerivAt (fun y : ℝ ↦ stationaryLeadEP dqd m₁ m₂ x₁ y) dg2 x₂ ∧
      dqd.twoBodyResEnergy * stationaryLeadEP dqd m₁ m₂ x₁ x₂ + Complex.I * (dg1 + dg2) = 0 := by
  have hx₂₁ := sub_ne_zero.mpr hx₁₂.symm; have hx₁₂' := sub_ne_zero.mpr hx₁₂
  obtain ⟨dk₁₂, hdk₁₂⟩ := smoothKernelEP_differentiableAt dqd m₁ m₂ (x₂ - x₁)
  obtain ⟨dk₂₁, hdk₂₁⟩ := smoothKernelEP_differentiableAt dqd m₂ m₁ (x₁ - x₂)
  set B : ℂ := Complex.I * dqd.twoBodyResEnergy
  set E₁ : ℂ := Complex.exp (B * x₁); set E₂ : ℂ := Complex.exp (B * x₂)
  set K₁₂ := smoothKernelEP dqd m₁ m₂ (x₂ - x₁); set K₂₁ := smoothKernelEP dqd m₂ m₁ (x₁ - x₂)
  set H₁ : ℂ := (heavisideHalf (x₂ - x₁) : ℂ) * (heavisideHalf x₁ : ℂ)
  set H₂ : ℂ := (heavisideHalf (x₁ - x₂) : ℂ) * (heavisideHalf x₂ : ℂ)
  refine ⟨((-dk₁₂) * E₁ + K₁₂ * (B * E₁)) * H₁ - dk₂₁ * E₂ * H₂,
    dk₁₂ * E₁ * H₁ - ((-dk₂₁) * E₂ + K₂₁ * (B * E₂)) * H₂, ?_, ?_, ?_⟩
  · refine ((((hasDerivAt_sub_left x₂ x₁ hdk₁₂).mul (hasDerivAt_cexp_mul B x₁)).mul_const H₁).sub
      (((hasDerivAt_sub_right x₂ x₁ hdk₂₁).mul_const E₂).mul_const H₂)).congr_of_eventuallyEq ?_
    filter_upwards [eventuallyEq_stepHalf_comp (fun y ↦ y) (by fun_prop) hx₁,
      eventuallyEq_stepHalf_comp (fun y ↦ x₂ - y) (by fun_prop) hx₂₁,
      eventuallyEq_stepHalf_comp (fun y ↦ y - x₂) (by fun_prop) hx₁₂'] with y hy1 hy2 hy3
    simp only [stationaryLeadEP, Pi.sub_apply, Pi.mul_apply, B, E₂, H₁, H₂, hy1, hy2, hy3]; ring
  · refine ((((hasDerivAt_sub_right x₁ x₂ hdk₁₂).mul_const E₁).mul_const H₁).sub
      (((hasDerivAt_sub_left x₁ x₂ hdk₂₁).mul
        (hasDerivAt_cexp_mul B x₂)).mul_const H₂)).congr_of_eventuallyEq ?_
    filter_upwards [eventuallyEq_stepHalf_comp (fun y ↦ y) (by fun_prop) hx₂,
      eventuallyEq_stepHalf_comp (fun y ↦ y - x₁) (by fun_prop) hx₂₁,
      eventuallyEq_stepHalf_comp (fun y ↦ x₁ - y) (by fun_prop) hx₁₂'] with y hy1 hy2 hy3
    simp only [stationaryLeadEP, Pi.sub_apply, Pi.mul_apply, B, E₁, H₁, H₂, hy1, hy2, hy3]; ring
  · dsimp only [stationaryLeadEP, B]
    linear_combination dqd.twoBodyResEnergy * (K₁₂ * E₁ * H₁ - K₂₁ * E₂ * H₂) * Complex.I_sq
private lemma stationaryLeadEP_zero_second (dqd : DoubleQuantumDot) (m₁ m₂ : Fin 2) {x : ℝ}
    (hx : x ≠ 0) : stationaryLeadEP dqd m₁ m₂ x 0 =
      -(1 / 2 : ℂ) * Complex.I * ∑ α : Fin 2, dqd.v m₂ α * stationaryLeadDotEP dqd m₁ α x := by
  dsimp only [stationaryLeadEP, smoothKernelEP, stationaryLeadDotEP]
  rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
  · simp [heavisideHalf_neg hx_neg]
  · simp [heavisideHalf_neg (neg_lt_zero.mpr hx_pos), heavisideHalf_pos hx_pos]; ring
private lemma stationaryLeadDotEP_ode (dqd : DoubleQuantumDot) (hη : dqd.eta = 0) (m α : Fin 2)
    {x : ℝ} (hx : x ≠ 0) : ∃ de : ℂ, HasDerivAt (stationaryLeadDotEP dqd m α) de x ∧
      (dqd.twoBodyResEnergy - (dqd.epsD α : ℂ) + Complex.I * dqd.gamma α α) *
          stationaryLeadDotEP dqd m α x + Complex.I * de -
        (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
          stationaryLeadDotEP dqd m (otherDot α) x = 0 := by
  set ds : ℂ := dotSign α * (epLinCoeff dqd m α +
      epWaveRate dqd * (epLinCoeff dqd m α * (x : ℂ) - Complex.I * dqd.v m (otherDot α))) *
    Complex.exp (epWaveRate dqd * (x : ℂ))
  refine ⟨ds * heavisideHalf x, ((smoothLeadDotEP_hasDerivAt dqd m α x).mul_const
    (heavisideHalf x : ℂ)).congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [eventuallyEq_stepHalf_comp (fun y ↦ y) (by fun_prop) hx] with y hy
    dsimp only [stationaryLeadDotEP]; rw [hy]
  · have hW : dqd.twoBodyResEnergy - (dqd.epsD α : ℂ) + Complex.I * dqd.gamma α α =
        Complex.I * dqd.lambdaZero α - Complex.I * epWaveRate dqd := by
      dsimp only [epWaveRate]
      linear_combination twoBodyResEnergy_eq_two_mul_oneBodyResEnergyZero dqd +
        dqd.oneBodyResEnergyZero_eq_lambdaZero α +
        ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergyZero) * Complex.I_sq
    dsimp only [stationaryLeadDotEP, smoothLeadDotEP, ds, epLinCoeff]
    rw [hW, dotSign_otherDot, otherDot_otherDot, dqd.lambdaZero_otherDot α]
    linear_combination (dotSign α * Complex.exp (epWaveRate dqd * x) * heavisideHalf x) *
      ((-dqd.v m (otherDot α) * x) * dqd.lambdaZero_sq_of_eta_eq_zero α hη +
        (dqd.lambdaZero α ^ 2 * dqd.v m (otherDot α) * x) * Complex.I_sq)
private lemma tendsto_mul_stepZero_nhdsWithin {f : ℝ → ℂ} {L c : ℂ} {t : ℝ} (ht : 0 < t)
    (s : Set ℝ) (hf : Filter.Tendsto f (nhdsWithin 0 s) (nhds L)) :
    Filter.Tendsto (fun y : ℝ ↦ f y * c * (heavisideZero (t - y) : ℂ))
      (nhdsWithin 0 s) (nhds (L * c)) := by
  have hs : Filter.Tendsto (fun y : ℝ ↦ (heavisideZero (t - y) : ℂ)) (nhdsWithin 0 s) (nhds 1) :=
    tendsto_const_nhds.congr' <| by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds ht)] with y hy
      simp [heavisideZero_pos (sub_pos.mpr hy)]
  simpa using (hf.mul_const c).mul hs
private lemma twoBodyResonantLeadDotEP_zero_pos (dqd : DoubleQuantumDot) {t : ℝ} (ht : 0 < t)
    (m α : Fin 2) : dqd.twoBodyResonantLeadDotEP m α 0 t = (1 / 2 : ℂ) * Complex.I *
      dqd.v m (otherDot α) * twoBodyStationaryResDoubleOcc α (otherDot α) *
      Complex.exp (-Complex.I * dqd.twoBodyResEnergy * t) := by
  rw [twoBodyResonantLeadDotEP_eq_stationary, sub_zero, heavisideZero_pos ht]
  simp only [stationaryLeadDotEP, smoothLeadDotEP, Complex.ofReal_zero, mul_zero, zero_sub,
    Complex.exp_zero, mul_one, heavisideHalf_zero, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat, twoBodyStationaryResDoubleOcc_otherDot, dotSign_otherDot]; ring
private lemma twoBodyResonantLeadEP_matching_second (dqd : DoubleQuantumDot) {t x : ℝ} (ht : 0 < t)
    (hx0 : x ≠ 0) (m₁ m₂ : Fin 2) : ∃ g2Plus g2Minus : ℂ,
      Filter.Tendsto (fun y ↦ dqd.twoBodyResonantLeadEP m₁ m₂ x y t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds g2Plus) ∧
      Filter.Tendsto (fun y ↦ dqd.twoBodyResonantLeadEP m₁ m₂ x y t)
        (nhdsWithin 0 (Set.Iio 0)) (nhds g2Minus) ∧
      g2Plus - g2Minus +
        Complex.I * ∑ α : Fin 2, dqd.v m₂ α * dqd.twoBodyResonantLeadDotEP m₁ α x t = 0 ∧
      dqd.twoBodyResonantLeadEP m₁ m₂ x 0 t = (1 / 2 : ℂ) * (g2Plus + g2Minus) := by
  set gp : ℂ := -Complex.I * ∑ α : Fin 2, dqd.v m₂ α * stationaryLeadDotEP dqd m₁ α x
  set C : ℂ := Complex.exp (-Complex.I * dqd.twoBodyResEnergy * t) * (heavisideZero (t - x) : ℂ)
  have hgp : Filter.Tendsto (fun y ↦ stationaryLeadEP dqd m₁ m₂ x y)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds gp) := by
    rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
    · rw [show gp = 0 by simp [gp, stationaryLeadDotEP_siegert dqd m₁ _ hx_neg]]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨hx_neg, neg_pos.mpr hx_neg⟩)]
        with y hy
      simp [stationaryLeadEP, heavisideHalf_neg hx_neg,
        heavisideHalf_neg (by linarith [hy.1, hy.2] : x - y < 0)]
    · have hcont : Continuous (fun y : ℝ ↦ -smoothKernelEP dqd m₂ m₁ (x - y) *
          Complex.exp (Complex.I * dqd.twoBodyResEnergy * y)) :=
        (((continuous_smoothKernelEP dqd m₂ m₁).comp
          (continuous_const.sub continuous_id)).neg).mul (by fun_prop)
      have hlim : Filter.Tendsto (fun y : ℝ ↦ -smoothKernelEP dqd m₂ m₁ (x - y) *
          Complex.exp (Complex.I * dqd.twoBodyResEnergy * y)) (nhds 0) (nhds gp) := by
        simpa [gp, smoothKernelEP, stationaryLeadDotEP, heavisideHalf_pos hx_pos] using
          hcont.tendsto 0
      refine (tendsto_nhdsWithin_of_tendsto_nhds hlim).congr' ?_
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hx_pos, hx_pos⟩),
        self_mem_nhdsWithin] with y hy hy_pos
      simp [stationaryLeadEP, heavisideHalf_neg (sub_neg.mpr hy.2),
        heavisideHalf_pos (sub_pos.mpr hy.2), heavisideHalf_pos hy_pos]
  have hgm : Filter.Tendsto (fun y ↦ stationaryLeadEP dqd m₁ m₂ x y)
      (nhdsWithin 0 (Set.Iio 0)) (nhds 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy ↦
      (stationaryLeadEP_siegert dqd m₁ m₂ (Or.inr hy)).symm)
  refine ⟨gp * C, 0 * C, ?_, ?_, ?_, ?_⟩
  · exact (tendsto_mul_stepZero_nhdsWithin ht _ hgp).congr' (Filter.Eventually.of_forall fun y ↦ by
      dsimp only; rw [twoBodyResonantLeadEP_eq_stationary]; dsimp only [C]; ring)
  · exact (tendsto_mul_stepZero_nhdsWithin ht _ hgm).congr' (Filter.Eventually.of_forall fun y ↦ by
      dsimp only; rw [twoBodyResonantLeadEP_eq_stationary]; dsimp only [C]; ring)
  · simp_rw [twoBodyResonantLeadDotEP_eq_stationary]; dsimp only [gp, C]; simp only [sum_fin2]; ring
  · rw [twoBodyResonantLeadEP_eq_stationary, sub_zero, heavisideZero_pos ht,
      stationaryLeadEP_zero_second dqd m₁ m₂ hx0]
    dsimp only [gp, C]; simp only [Complex.ofReal_one, mul_one]; ring
private lemma lt_zero_or_sub_nonpos {x t : ℝ} (hx : x ∉ Set.Ico 0 t) : x < 0 ∨ t - x ≤ 0 :=
  (lt_or_ge x 0).imp_right fun h ↦ by by_contra h'; exact hx ⟨h, by linarith⟩

namespace DoubleQuantumDot

/-- Fermionic antisymmetry $g_{m_1 m_2}^{\mathrm{EP}}(x_1, x_2, t) =
-g_{m_2 m_1}^{\mathrm{EP}}(x_2, x_1, t)$ and $f_{\alpha\beta}(t) = -f_{\beta\alpha}(t)$ of the
exceptional-point time-evolving two-body resonant wavefunction. -/
theorem twoBodyResonantWavefunctionEP_antisymm (dqd : DoubleQuantumDot) :
    dqd.twoBodyResonantWavefunctionEP.IsAntisymmetric := by
  refine ⟨fun m₁ m₂ x₁ x₂ t ↦ ?_, fun α β t ↦ ?_⟩
  · simp only [twoBodyResonantWavefunctionEP_lead, twoBodyResonantLeadEP_eq_stationary,
      stationaryLeadEP]; ring
  · simp only [twoBodyResonantWavefunctionEP_doubleOcc, twoBodyResonantDoubleOcc_eq]
    rw [twoBodyStationaryResDoubleOcc_antisymm α β]; ring

/-- Causal compact support of the exceptional-point two-lead amplitude:
$g_{m_1 m_2}^{\mathrm{EP}}(x_1, x_2, t) = 0$ if $x_1 \notin [0, t)$ or $x_2 \notin [0, t)$. -/
theorem twoBodyResonantLeadEP_eq_zero_of_notMem_Ico (dqd : DoubleQuantumDot) (m₁ m₂ : Fin 2)
    {x₁ x₂ t : ℝ} (hx : x₁ ∉ Set.Ico 0 t ∨ x₂ ∉ Set.Ico 0 t) :
    dqd.twoBodyResonantLeadEP m₁ m₂ x₁ x₂ t = 0 := by
  rw [twoBodyResonantLeadEP_eq_stationary]
  rcases hx.imp lt_zero_or_sub_nonpos lt_zero_or_sub_nonpos with (h | h) | (h | h)
  exacts [by simp [stationaryLeadEP_siegert dqd m₁ m₂ (Or.inl h)], by simp [heavisideZero_nonpos h],
    by simp [stationaryLeadEP_siegert dqd m₁ m₂ (Or.inr h)], by simp [heavisideZero_nonpos h]]

/-- Causal compact support of the exceptional-point mixed lead-dot amplitude:
$e_{m,\alpha}^{\mathrm{EP}}(x, t) = 0$ whenever $x \notin [0, t)$. -/
theorem twoBodyResonantLeadDotEP_eq_zero_of_notMem_Ico (dqd : DoubleQuantumDot) (m α : Fin 2)
    {x t : ℝ} (hx : x ∉ Set.Ico 0 t) : dqd.twoBodyResonantLeadDotEP m α x t = 0 := by
  rw [twoBodyResonantLeadDotEP_eq_stationary]
  exact (lt_zero_or_sub_nonpos hx).elim (fun h ↦ by simp [stationaryLeadDotEP_siegert dqd m α h])
    fun h ↦ by simp [heavisideZero_nonpos h]

/-- Away from the dot junction $x_1 = 0, x_2 = 0$, $g_{m_1 m_2}^{\mathrm{EP}}(x_1, x_2, t) = 0$
whenever $x_1 \notin (0, t)$ or $x_2 \notin (0, t)$. -/
theorem twoBodyResonantLeadEP_eq_zero_of_notMem_Ioo (dqd : DoubleQuantumDot) (m₁ m₂ : Fin 2)
    {x₁ x₂ t : ℝ} (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hx : x₁ ∉ Set.Ioo 0 t ∨ x₂ ∉ Set.Ioo 0 t) :
    dqd.twoBodyResonantLeadEP m₁ m₂ x₁ x₂ t = 0 :=
  dqd.twoBodyResonantLeadEP_eq_zero_of_notMem_Ico m₁ m₂ <| hx.imp
    (fun h1 h ↦ h1 ⟨lt_of_le_of_ne h.1 hx₁.symm, h.2⟩)
    (fun h2 h ↦ h2 ⟨lt_of_le_of_ne h.1 hx₂.symm, h.2⟩)

/-- Away from the dot junction $x = 0$, $e_{m,\alpha}^{\mathrm{EP}}(x, t) = 0$ whenever
$x \notin (0, t)$. -/
theorem twoBodyResonantLeadDotEP_eq_zero_of_notMem_Ioo (dqd : DoubleQuantumDot) (m α : Fin 2)
    {x t : ℝ} (hx₀ : x ≠ 0) (hx : x ∉ Set.Ioo 0 t) :
    dqd.twoBodyResonantLeadDotEP m α x t = 0 :=
  dqd.twoBodyResonantLeadDotEP_eq_zero_of_notMem_Ico m α fun h ↦
    hx ⟨lt_of_le_of_ne h.1 hx₀.symm, h.2⟩

/-- Localized double-occupancy initial conditions at $t = 0$ for the exceptional-point two-body
resonant wavefunction: $g_{m_1 m_2}^{\mathrm{EP}}(x_1, x_2, 0) = 0$,
$e_{m,\alpha}^{\mathrm{EP}}(x, 0) = 0$, and
$f_{\alpha\overline{\alpha}}(0) = (-1)^{\overline{\alpha}}$. -/
theorem twoBodyResonantWavefunctionEP_initial (dqd : DoubleQuantumDot) :
    (∀ m₁ m₂ : Fin 2, ∀ x₁ x₂ : ℝ, dqd.twoBodyResonantWavefunctionEP.lead m₁ m₂ x₁ x₂ 0 = 0) ∧
    (∀ m α : Fin 2, ∀ x : ℝ, dqd.twoBodyResonantWavefunctionEP.leadDot m α x 0 = 0) ∧
    (∀ α : Fin 2,
      dqd.twoBodyResonantWavefunctionEP.doubleOcc α (otherDot α) 0 = dotSign (otherDot α)) :=
  ⟨fun m₁ m₂ _ _ ↦ dqd.twoBodyResonantLeadEP_eq_zero_of_notMem_Ico m₁ m₂ (Or.inl <| by simp),
    fun m α _ ↦ dqd.twoBodyResonantLeadDotEP_eq_zero_of_notMem_Ico m α (by simp),
    fun _ ↦ by simp [twoBodyResonantWavefunctionEP_doubleOcc, twoBodyResonantDoubleOcc_eq]⟩

/-- At an exceptional point $\eta = 0$, `dqd.twoBodyResonantWavefunctionEP` is an exact solution
of the full two-electron time-dependent Schrödinger system. -/
theorem twoBodyResonantWavefunctionEP_isSol (dqd : DoubleQuantumDot) (hη : dqd.eta = 0) :
    IsTwoElectronSchrodingerSol dqd dqd.twoBodyResonantWavefunctionEP where
  antisymm := dqd.twoBodyResonantWavefunctionEP_antisymm
  lead_pde t _ m₁ m₂ x₁ x₂ hx10 hx20 hx12 hx1t hx2t := by
    obtain ⟨dg1, dg2, hdg1, hdg2, hpde⟩ := stationaryLeadEP_pde dqd m₁ m₂ hx10 hx20 hx12
    set E : ℂ := Complex.exp (-Complex.I * dqd.twoBodyResEnergy * t)
    set H₁ : ℂ := (heavisideZero (t - x₁) : ℂ); set H₂ : ℂ := (heavisideZero (t - x₂) : ℂ)
    set gR : ℂ := stationaryLeadEP dqd m₁ m₂ x₁ x₂
    refine ⟨dg1 * (E * H₁ * H₂), dg2 * (E * H₁ * H₂),
      -Complex.I * dqd.twoBodyResEnergy * (gR * H₁ * H₂) * E, ?_, ?_, ?_, ?_⟩
    · refine (hdg1.mul_const (E * H₁ * H₂)).congr_of_eventuallyEq ?_
      filter_upwards [eventuallyEq_stepZero_comp (fun y ↦ t - y) (by fun_prop)
        (sub_ne_zero.mpr hx1t.symm)] with y₁ hy₁
      rw [twoBodyResonantWavefunctionEP_lead, twoBodyResonantLeadEP_eq_stationary, hy₁]
      dsimp only [E, H₁, H₂]; ring
    · refine (hdg2.mul_const (E * H₁ * H₂)).congr_of_eventuallyEq ?_
      filter_upwards [eventuallyEq_stepZero_comp (fun y ↦ t - y) (by fun_prop)
        (sub_ne_zero.mpr hx2t.symm)] with y₂ hy₂
      rw [twoBodyResonantWavefunctionEP_lead, twoBodyResonantLeadEP_eq_stationary, hy₂]
      dsimp only [E, H₁, H₂]; ring
    · refine (hasDerivAt_mul_exp_resEnergy dqd (gR * H₁ * H₂) t).congr_of_eventuallyEq ?_
      filter_upwards [eventuallyEq_stepZero_comp (fun τ ↦ τ - x₁) (by fun_prop)
          (sub_ne_zero.mpr hx1t.symm),
        eventuallyEq_stepZero_comp (fun τ ↦ τ - x₂) (by fun_prop)
          (sub_ne_zero.mpr hx2t.symm)] with τ hτ1 hτ2
      rw [twoBodyResonantWavefunctionEP_lead, twoBodyResonantLeadEP_eq_stationary, hτ1, hτ2]
      dsimp only [gR, H₁, H₂]; ring
    · rw [one_div_I_eq_neg_I]; dsimp only [E]
      linear_combination (Complex.exp (-Complex.I * dqd.twoBodyResEnergy * t) * H₁ * H₂) *
        (hpde - dqd.twoBodyResEnergy * gR * Complex.I_sq)
  lead_characteristic m₁ m₂ x₁ x₂ _ _ t _ a hx1a hx2a _ := by
    rw [twoBodyResonantWavefunctionEP_lead, twoBodyResonantWavefunctionEP_lead,
      twoBodyResonantLeadEP_eq_sum_leadDotEP, twoBodyResonantLeadEP_eq_sum_leadDotEP]
    congr 1; refine Finset.sum_congr rfl fun Q _ ↦ congr_arg _ (Finset.sum_congr rfl fun α _ ↦ ?_)
    have hq0 : (![x₁ + a, x₂ + a] (Q 0)) = (![x₁, x₂] (Q 0)) + a := by fin_cases Q <;> rfl
    have hq1 : (![x₁ + a, x₂ + a] (Q 1)) = (![x₁, x₂] (Q 1)) + a := by fin_cases Q <;> rfl
    have hmul : 0 < (![x₁, x₂] (Q 0)) * ((![x₁, x₂] (Q 0)) + a) := by
      fin_cases Q; exacts [hx1a, hx2a]
    rw [hq0, hq1, heavisideHalf_add_of_mul_pos hmul, add_sub_add_right_eq_sub,
      add_sub_add_right_eq_sub]
  lead_matching t ht x hx0 _ m₁ m₂ :=
    ⟨twoBodyResonantLeadEP_matching_second dqd ht hx0 m₁ m₂,
      lead_matching_first_of_second dqd.twoBodyResonantWavefunctionEP_antisymm
        (twoBodyResonantLeadEP_matching_second dqd ht hx0 m₂ m₁)⟩
  leadDot_pde t ht x hx0 hxt m α := by
    obtain ⟨de, hde, hode⟩ := stationaryLeadDotEP_ode dqd hη m α hx0
    set E : ℂ := Complex.exp (-Complex.I * dqd.twoBodyResEnergy * t)
    set H : ℂ := (heavisideZero (t - x) : ℂ)
    set eR : Fin 2 → ℂ := fun γ ↦ stationaryLeadDotEP dqd m γ x
    refine ⟨de * (E * H), -Complex.I * dqd.twoBodyResEnergy * (eR α * H) * E, ?_, ?_, ?_⟩
    · refine (hde.mul_const (E * H)).congr_of_eventuallyEq ?_
      filter_upwards [eventuallyEq_stepZero_comp (fun y ↦ t - y) (by fun_prop)
        (sub_ne_zero.mpr hxt.symm)] with y hy
      rw [twoBodyResonantWavefunctionEP_leadDot, twoBodyResonantLeadDotEP_eq_stationary, hy]
      dsimp only [E, H]; ring
    · refine (hasDerivAt_mul_exp_resEnergy dqd (eR α * H) t).congr_of_eventuallyEq ?_
      filter_upwards [eventuallyEq_stepZero_comp (fun τ ↦ τ - x) (by fun_prop)
        (sub_ne_zero.mpr hxt.symm)] with τ hτ
      rw [twoBodyResonantWavefunctionEP_leadDot, twoBodyResonantLeadDotEP_eq_stationary, hτ]
      dsimp only [eR, H]; ring
    · have hbdy (n : Fin 2) : dqd.twoBodyResonantLeadEP m n x 0 t =
          (-(1 / 2 : ℂ) * Complex.I * ∑ β : Fin 2, dqd.v n β * eR β) * (E * H) := by
        rw [twoBodyResonantLeadEP_eq_stationary, sub_zero, heavisideZero_pos ht,
          Complex.ofReal_one, mul_one, stationaryLeadEP_zero_second dqd m n hx0]
        dsimp only [E, H, eR]; ring
      have hsum : (∑ n : Fin 2, star (dqd.v n α) * dqd.twoBodyResonantLeadEP m n x 0 t) =
          (-Complex.I * dqd.gamma α α * eR α -
            Complex.I * dqd.gamma α (otherDot α) * eR (otherDot α)) * (E * H) := by
        simp only [hbdy, gamma_eq, sum_fin2]; fin_cases α <;> simp <;> ring
      simp only [twoBodyResonantWavefunctionEP_leadDot, twoBodyResonantWavefunctionEP_lead,
        twoBodyResonantLeadDotEP_eq_stationary, hsum, one_div_I_eq_neg_I, eR]
      linear_combination (E * H) * (hode -
        dqd.twoBodyResEnergy * stationaryLeadDotEP dqd m α x * Complex.I_sq)
  leadDot_matching t ht m α := by
    set E : ℂ := Complex.exp (-Complex.I * dqd.twoBodyResEnergy * t)
    set ep : ℂ := smoothLeadDotEP dqd m α 0
    have hep : Filter.Tendsto (stationaryLeadDotEP dqd m α)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ep) := by
      unfold stationaryLeadDotEP; simpa [ep, Function.comp_def] using
        (tendsto_nhdsWithin_of_tendsto_nhds ((continuous_smoothLeadDotEP dqd m α).tendsto 0)).mul
          (Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_heavisideHalf_nhdsWithin_Ioi)
    have hem : Filter.Tendsto (stationaryLeadDotEP dqd m α)
        (nhdsWithin 0 (Set.Iio 0)) (nhds 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx ↦
        (stationaryLeadDotEP_siegert dqd m α hx).symm)
    have hstat (s : Set ℝ) := Filter.Eventually.of_forall (f := nhdsWithin 0 s) fun x ↦
      (twoBodyResonantLeadDotEP_eq_stationary dqd m α x t).symm
    refine ⟨ep * E, 0, (tendsto_mul_stepZero_nhdsWithin ht _ hep).congr' (hstat _),
      by simpa using (tendsto_mul_stepZero_nhdsWithin ht _ hem).congr' (hstat _), ?_, ?_⟩
    · simp only [ep, smoothLeadDotEP, Complex.ofReal_zero, mul_zero, zero_sub, Complex.exp_zero,
        mul_one, sub_zero, twoBodyResonantWavefunctionEP_doubleOcc, twoBodyResonantDoubleOcc_eq,
        twoBodyStationaryResDoubleOcc_otherDot, dotSign_otherDot]; ring
    · rw [twoBodyResonantWavefunctionEP_leadDot, twoBodyResonantLeadDotEP_zero_pos dqd ht]
      simp only [ep, smoothLeadDotEP, Complex.ofReal_zero, mul_zero, zero_sub, Complex.exp_zero,
        mul_one, add_zero, twoBodyStationaryResDoubleOcc_otherDot, dotSign_otherDot, E]; ring
  doubleOcc_ode t ht α := by
    set E : ℂ := Complex.exp (-Complex.I * dqd.twoBodyResEnergy * t)
    set f0 : ℂ := twoBodyStationaryResDoubleOcc α (otherDot α)
    refine ⟨-Complex.I * dqd.twoBodyResEnergy * f0 * E,
      (hasDerivAt_mul_exp_resEnergy dqd f0 t).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by
          simp [twoBodyResonantWavefunctionEP_doubleOcc, twoBodyResonantDoubleOcc_eq, f0]), ?_⟩
    have hsum : (∑ m : Fin 2,
        (star (dqd.v m α) * dqd.twoBodyResonantLeadDotEP m (otherDot α) 0 t -
          star (dqd.v m (otherDot α)) * dqd.twoBodyResonantLeadDotEP m α 0 t)) =
        -2 * Complex.I * (dqd.gammaBar : ℂ) * (f0 * E) := by
      simp_rw [twoBodyResonantLeadDotEP_zero_pos dqd ht, otherDot_otherDot,
        twoBodyStationaryResDoubleOcc_antisymm (otherDot α) α]
      rw [dqd.gammaBar_eq_alpha α]; dsimp only [E, f0]; simp only [gamma_eq, sum_fin2]
      fin_cases α <;> simp <;> ring
    simp only [twoBodyResonantWavefunctionEP_doubleOcc, twoBodyResonantWavefunctionEP_leadDot, hsum]
    rw [dqd.twoBodyResonantDoubleOcc_eq, show twoBodyStationaryResDoubleOcc α (otherDot α) *
        Complex.exp (-Complex.I * dqd.twoBodyResEnergy * t) = f0 * E from rfl, twoBodyResEnergy_eq]
    linear_combination -(2 * (dqd.epsBar : ℂ) + dqd.uPrime - 2 * Complex.I * dqd.gammaBar) *
      f0 * E * Complex.I_sq

end DoubleQuantumDot

private lemma measurable_coe_heavisideZero : Measurable fun x : ℝ ↦ (heavisideZero x : ℂ) :=
  Complex.continuous_ofReal.measurable.comp
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
private lemma measurable_coe_heavisideHalf : Measurable fun x : ℝ ↦ (heavisideHalf x : ℂ) :=
  Complex.continuous_ofReal.measurable.comp (Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const))
private lemma norm_mul_half_le (z : ℂ) (a : ℝ) : ‖z * (heavisideHalf a : ℂ)‖ ≤ ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (heavisideHalf_nonneg a)]
  exact mul_le_of_le_one_right (norm_nonneg z) (heavisideHalf_le_one a)
private lemma norm_mul_zero_le (z : ℂ) (a : ℝ) : ‖z * (heavisideZero a : ℂ)‖ ≤ ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (heavisideZero_nonneg a)]
  exact mul_le_of_le_one_right (norm_nonneg z) (heavisideZero_le_one a)
private lemma integrable_normSq_of_le_compact {α : Type*} [MeasurableSpace α]
    [TopologicalSpace α] [OpensMeasurableSpace α] [T2Space α]
    {μ : MeasureTheory.Measure α} [MeasureTheory.IsFiniteMeasureOnCompacts μ]
    {S : Set α} (hS : IsCompact S) {f : α → ℂ} {B : α → ℝ} (hf : Measurable f) (hB : Continuous B)
    (hle : ∀ x ∈ S, ‖f x‖ ≤ B x) (hsupp : ∀ x ∉ S, f x = 0) :
    MeasureTheory.Integrable (fun x ↦ Complex.normSq (f x)) μ := by
  have hg : MeasureTheory.Integrable (S.indicator fun x ↦ B x ^ 2) μ :=
    (MeasureTheory.integrable_indicator_iff hS.measurableSet).mpr
      ((hB.pow 2).continuousOn.integrableOn_compact hS)
  refine hg.mono' (Complex.continuous_normSq.measurable.comp hf).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq]
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx]; exact pow_le_pow_left₀ (norm_nonneg _) (hle x hx) 2
  · simp [hx, hsupp x hx]

namespace DoubleQuantumDot

/-- $L^2$-normalizability of `dqd.twoBodyResonantWavefunctionEP` at every $t \in \mathbb{R}$. -/
theorem twoBodyResonantWavefunctionEP_isNormalizableAt (dqd : DoubleQuantumDot) (t : ℝ) :
    dqd.twoBodyResonantWavefunctionEP.IsNormalizableAt t := by
  set E : ℂ := Complex.exp (-Complex.I * dqd.twoBodyResEnergy * t)
  refine ⟨fun m₁ m₂ ↦ ?_, fun m α ↦ ?_⟩
  · set F₁ : ℝ × ℝ → ℂ := fun p ↦
      smoothKernelEP dqd m₁ m₂ (p.2 - p.1) * Complex.exp (Complex.I * dqd.twoBodyResEnergy * p.1)
    set F₂ : ℝ × ℝ → ℂ := fun p ↦
      smoothKernelEP dqd m₂ m₁ (p.1 - p.2) * Complex.exp (Complex.I * dqd.twoBodyResEnergy * p.2)
    have hF₁ : Continuous F₁ := ((continuous_smoothKernelEP dqd m₁ m₂).comp
      (continuous_snd.sub continuous_fst)).mul (by fun_prop)
    have hF₂ : Continuous F₂ := ((continuous_smoothKernelEP dqd m₂ m₁).comp
      (continuous_fst.sub continuous_snd)).mul (by fun_prop)
    have hhm (g : ℝ × ℝ → ℝ) (hg : Continuous g) := measurable_coe_heavisideHalf.comp hg.measurable
    have hzm (g : ℝ × ℝ → ℝ) (hg : Continuous g) := measurable_coe_heavisideZero.comp hg.measurable
    have hf_meas : Measurable (fun p : ℝ × ℝ ↦ dqd.twoBodyResonantLeadEP m₁ m₂ p.1 p.2 t) := by
      simp_rw [twoBodyResonantLeadEP_eq_stationary]
      exact (((((hF₁.measurable.mul (hhm _ (continuous_snd.sub continuous_fst))).mul
        (hhm _ continuous_fst)).sub ((hF₂.measurable.mul (hhm _
          (continuous_fst.sub continuous_snd))).mul (hhm _ continuous_snd))).mul
          measurable_const).mul (hzm _ (continuous_const.sub continuous_fst))).mul
        (hzm _ (continuous_const.sub continuous_snd))
    refine integrable_normSq_of_le_compact (S := Set.Icc 0 t ×ˢ Set.Icc 0 t)
      (B := fun p ↦ (‖F₁ p‖ + ‖F₂ p‖) * ‖E‖) (isCompact_Icc.prod isCompact_Icc) hf_meas
      ((hF₁.norm.add hF₂.norm).mul continuous_const) (fun p _ ↦ ?_) (fun p hp ↦ ?_)
    · rw [twoBodyResonantWavefunctionEP_lead, twoBodyResonantLeadEP_eq_stationary]
      have hst : ‖stationaryLeadEP dqd m₁ m₂ p.1 p.2‖ ≤ ‖F₁ p‖ + ‖F₂ p‖ :=
        (norm_sub_le _ _).trans (add_le_add
          ((norm_mul_half_le _ _).trans (norm_mul_half_le (F₁ p) _))
          ((norm_mul_half_le _ _).trans (norm_mul_half_le (F₂ p) _)))
      refine ((norm_mul_zero_le _ _).trans (norm_mul_zero_le _ _)).trans ?_
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right hst (norm_nonneg E)
    · refine dqd.twoBodyResonantLeadEP_eq_zero_of_notMem_Ico m₁ m₂ (by
        by_contra h; push Not at h
        exact hp ⟨Set.Ico_subset_Icc_self h.1, Set.Ico_subset_Icc_self h.2⟩)
  · have hf_meas : Measurable (fun x : ℝ ↦ dqd.twoBodyResonantLeadDotEP m α x t) := by
      simp_rw [twoBodyResonantLeadDotEP_eq_stationary, stationaryLeadDotEP]
      exact ((((continuous_smoothLeadDotEP dqd m α).measurable.mul
        measurable_coe_heavisideHalf).mul measurable_const).mul
        (measurable_coe_heavisideZero.comp (continuous_const.sub continuous_id).measurable))
    refine integrable_normSq_of_le_compact (S := Set.Icc 0 t)
      (B := fun x ↦ ‖smoothLeadDotEP dqd m α x‖ * ‖E‖) isCompact_Icc hf_meas
      ((continuous_smoothLeadDotEP dqd m α).norm.mul continuous_const) (fun x _ ↦ ?_)
      (fun x hx ↦ dqd.twoBodyResonantLeadDotEP_eq_zero_of_notMem_Ico m α fun h ↦
        hx (Set.Ico_subset_Icc_self h))
    rw [twoBodyResonantWavefunctionEP_leadDot, twoBodyResonantLeadDotEP_eq_stationary]
    refine (norm_mul_zero_le _ _).trans ?_
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (norm_mul_half_le _ _) (norm_nonneg E)

private lemma tendsto_sinh_div_zero (u : ℝ) : Filter.Tendsto
    (fun z : ℂ ↦ (Complex.exp (((u : ℂ) / 2) * z) - Complex.exp (-((u : ℂ) / 2) * z)) / z)
    (nhdsWithin 0 {0}ᶜ) (nhds (u : ℂ)) := by
  set c : ℂ := (u : ℂ) / 2
  have hd (a : ℂ) : HasDerivAt (fun z : ℂ ↦ Complex.exp (a * z))
      (Complex.exp (a * 0) * (a * 1)) 0 := ((hasDerivAt_id (0 : ℂ)).const_mul a).cexp
  have hdg : HasDerivAt (fun z : ℂ ↦ Complex.exp (c * z) - Complex.exp (-c * z)) (u : ℂ) 0 := by
    convert (hd c).sub (hd (-c)) using 1
    simp only [c, mul_zero, Complex.exp_zero, one_mul, mul_one]; ring
  exact hdg.tendsto_slope_zero.congr' (Filter.Eventually.of_forall fun _ ↦ by
    simp [smul_eq_mul, div_eq_inv_mul])

/-- Convergence of the mixed lead-dot amplitude $e_{m,\alpha}(x, t)$ to its exceptional-point form
$e_{m,\alpha}^{\mathrm{EP}}(x, t)$ along any family of open double quantum-dot parameters
converging to `dqd` at $\eta = 0$ from the non-degenerate locus $\eta \neq 0$. -/
theorem tendsto_twoBodyResonantLeadDot_ep
    {ι : Type*} {l : Filter ι} {F : ι → DoubleQuantumDot} (dqd : DoubleQuantumDot)
    (hv : ∀ m α : Fin 2, Filter.Tendsto (fun i ↦ (F i).v m α) l (nhds (dqd.v m α)))
    (hvp : Filter.Tendsto (fun i ↦ (F i).vPrime) l (nhds dqd.vPrime))
    (heps : ∀ α : Fin 2, Filter.Tendsto (fun i ↦ (F i).epsD α) l (nhds (dqd.epsD α)))
    (hu : Filter.Tendsto (fun i ↦ (F i).uPrime) l (nhds dqd.uPrime))
    (hη0 : dqd.eta = 0) (hη_ne : ∀ᶠ i in l, (F i).eta ≠ 0) (m α : Fin 2) (x t : ℝ) :
    Filter.Tendsto (fun i ↦ (F i).twoBodyResonantLeadDot m α x t) l
      (nhds (dqd.twoBodyResonantLeadDotEP m α x t)) := by
  have hg (β γ : Fin 2) : Filter.Tendsto (fun i ↦ (F i).gamma β γ) l (nhds (dqd.gamma β γ)) := by
    simp_rw [gamma_eq, sum_fin2]
    exact (((hv 0 β).star.mul (hv 0 γ)).add ((hv 1 β).star.mul (hv 1 γ))).const_mul (1 / 2 : ℂ)
  have hepsB : Filter.Tendsto (fun i ↦ ((F i).epsBar : ℂ)) l (nhds (dqd.epsBar : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (((heps 0).add (heps 1)).div_const 2)
  have hgb : Filter.Tendsto (fun i ↦ ((F i).gammaBar : ℂ)) l (nhds (dqd.gammaBar : ℂ)) := by
    simp_rw [DoubleQuantumDot.gammaBar_eq]; exact ((hg 0 0).add (hg 1 1)).div_const 2
  have heta0 : Filter.Tendsto (fun i ↦ (F i).eta) l (nhds 0) := by
    have hdEps := (Complex.continuous_ofReal.tendsto _).comp ((heps 0).sub (heps 1))
    have hdGam : Filter.Tendsto (fun i ↦ ((F i).deltaGamma 0 : ℂ)) l
        (nhds (dqd.deltaGamma 0 : ℂ)) := by
      simp_rw [DoubleQuantumDot.coe_deltaGamma, otherDot_zero]; exact (hg 0 0).sub (hg 1 1)
    have hetaSq : Filter.Tendsto (fun i ↦ (F i).etaSq) l (nhds 0) := by
      rw [show (0 : ℂ) = dqd.etaSq by rw [← dqd.eta_sq, hη0, sq, mul_zero]]
      exact (((hdEps.const_mul Complex.I).add hdGam).pow 2).sub
        (((hvp.sub ((hg 0 1).const_mul Complex.I)).const_mul 4).mul
          (hvp.star.sub ((hg 1 0).const_mul Complex.I)))
    rw [tendsto_zero_iff_norm_tendsto_zero, show (fun i ↦ ‖(F i).eta‖) =
        fun i ↦ Real.sqrt ‖(F i).etaSq‖ from funext fun i ↦ by
      rw [← (F i).eta_sq, norm_pow, Real.sqrt_sq (norm_nonneg _)]]
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto ‖(0 : ℂ)‖).comp hetaSq.norm
  have hvpDot : Filter.Tendsto (fun i ↦ (F i).vPrimeDot α) l (nhds (dqd.vPrimeDot α)) := by
    fin_cases α; exacts [hvp, hvp.star]
  have hlam0 : Filter.Tendsto (fun i ↦ (F i).lambdaZero α) l (nhds (dqd.lambdaZero α)) := by
    simp_rw [lambdaZero_eq, DoubleQuantumDot.coe_deltaGamma]
    have hdEps := (Complex.continuous_ofReal.tendsto _).comp ((heps α).sub (heps (otherDot α)))
    exact ((hdEps.const_mul Complex.I).add
      ((hg α α).sub (hg (otherDot α) (otherDot α)))).const_mul (1 / 2 : ℂ)
  have hlin := ((hlam0.const_mul Complex.I).mul (hv m (otherDot α))).add
    ((hvpDot.sub ((hg α (otherDot α)).const_mul Complex.I)).mul (hv m α))
  have hE0 : Filter.Tendsto (fun i ↦ (F i).oneBodyResEnergyZero) l
      (nhds dqd.oneBodyResEnergyZero) := hepsB.sub (hgb.const_mul Complex.I)
  have hE2 : Filter.Tendsto (fun i ↦ (F i).twoBodyResEnergy) l (nhds dqd.twoBodyResEnergy) :=
    ((hepsB.const_mul 2).add ((Complex.continuous_ofReal.tendsto _).comp hu)).sub
      (hgb.const_mul (2 * Complex.I))
  have hsinh := (tendsto_sinh_div_zero x).comp (tendsto_nhdsWithin_iff.mpr ⟨heta0, hη_ne⟩)
  have hcosh : Filter.Tendsto (fun i ↦ (Complex.exp (((x : ℂ) / 2) * (F i).eta) +
      Complex.exp (-((x : ℂ) / 2) * (F i).eta)) / 2) l (nhds 1) := by
    have hp := (Complex.continuous_exp.tendsto _).comp (heta0.const_mul ((x : ℂ) / 2))
    have hn := (Complex.continuous_exp.tendsto _).comp (heta0.const_mul (-((x : ℂ) / 2)))
    simpa [Function.comp_def] using (hp.add hn).div_const 2
  have hexp := (Complex.continuous_exp.tendsto _).comp
    (((hE2.const_mul Complex.I).mul_const ((x : ℂ) - t)).sub
      ((hE0.const_mul Complex.I).mul_const (x : ℂ)))
  have hb := ((hlin.mul hsinh).sub (((hv m (otherDot α)).const_mul Complex.I).mul hcosh)).mul hexp
  rw [mul_one] at hb; have hlim := ((hb.const_mul (dotSign α)).mul_const
    (heavisideZero (t - x) : ℂ)).mul_const (heavisideHalf x : ℂ)
  rw [show dqd.twoBodyResonantLeadDotEP m α x t =
      dotSign α * ((epLinCoeff dqd m α * (x : ℂ) - Complex.I * dqd.v m (otherDot α)) *
        Complex.exp (Complex.I * dqd.twoBodyResEnergy * ((x : ℂ) - t) -
          Complex.I * dqd.oneBodyResEnergyZero * x)) *
        heavisideZero (t - x) * heavisideHalf x by rw [twoBodyResonantLeadDotEP_eq]; ring]
  refine hlim.congr' ?_; filter_upwards [hη_ne] with i hi
  rw [(F i).twoBodyResonantLeadDot_eq, sum_branchSign]
  simp only [Function.comp_apply, couplingY_eq, etaSigned_pos, etaSigned_neg, BranchSign.flip_pos,
    BranchSign.flip_neg]
  have hlam (s : BranchSign) : (F i).lambda α s = (F i).lambdaZero α + (F i).etaSigned s / 2 := by
    rw [lambda_eq, lambdaZero_eq]; ring
  have hexp_s (s : BranchSign) :
      Complex.exp (Complex.I * (F i).twoBodyResEnergy * ((x : ℂ) - t) -
          Complex.I * (F i).oneBodyResEnergy s * x) =
        Complex.exp (Complex.I * (F i).twoBodyResEnergy * ((x : ℂ) - t) -
          Complex.I * (F i).oneBodyResEnergyZero * x) *
          Complex.exp (((x : ℂ) / 2) * (F i).etaSigned s) := by
    rw [← Complex.exp_add, oneBodyResEnergy_eq, oneBodyResEnergyZero_eq]
    congr 1; ring_nf; simp [Complex.I_sq]; ring
  rw [hlam .neg, hlam .pos, hexp_s .pos, hexp_s .neg, etaSigned_pos, etaSigned_neg,
    show (x : ℂ) / 2 * -(F i).eta = -((x : ℂ) / 2) * (F i).eta by ring]
  field_simp [hi]; ring

/-- Convergence of the two-lead amplitude $g_{m_1 m_2}(x_1, x_2, t)$ to its exceptional-point form
$g_{m_1 m_2}^{\mathrm{EP}}(x_1, x_2, t)$ along any family of open double quantum-dot parameters
converging to `dqd` at $\eta = 0$ from the non-degenerate locus $\eta \neq 0$. -/
theorem tendsto_twoBodyResonantLead_ep
    {ι : Type*} {l : Filter ι} {F : ι → DoubleQuantumDot} (dqd : DoubleQuantumDot)
    (hv : ∀ m α : Fin 2, Filter.Tendsto (fun i ↦ (F i).v m α) l (nhds (dqd.v m α)))
    (hvp : Filter.Tendsto (fun i ↦ (F i).vPrime) l (nhds dqd.vPrime))
    (heps : ∀ α : Fin 2, Filter.Tendsto (fun i ↦ (F i).epsD α) l (nhds (dqd.epsD α)))
    (hu : Filter.Tendsto (fun i ↦ (F i).uPrime) l (nhds dqd.uPrime))
    (hη0 : dqd.eta = 0) (hη_ne : ∀ᶠ i in l, (F i).eta ≠ 0) (m₁ m₂ : Fin 2) (x₁ x₂ t : ℝ) :
    Filter.Tendsto (fun i ↦ (F i).twoBodyResonantLead m₁ m₂ x₁ x₂ t) l
      (nhds (dqd.twoBodyResonantLeadEP m₁ m₂ x₁ x₂ t)) := by
  have hQ (Q : Equiv.Perm (Fin 2)) (α : Fin 2) := ((hv (![m₁, m₂] (Q 0)) α).mul
    (dqd.tendsto_twoBodyResonantLeadDot_ep hv hvp heps hu hη0 hη_ne (![m₁, m₂] (Q 1)) α
      (![x₁, x₂] (Q 1) - ![x₁, x₂] (Q 0)) (t - ![x₁, x₂] (Q 0)))).mul_const
    (heavisideHalf (![x₁, x₂] (Q 0)) : ℂ)
  simp_rw [twoBodyResonantLead_eq_sum_leadDot, sum_perm_fin2_apply, sum_fin2]
  rw [twoBodyResonantLeadEP_eq_sum_leadDotEP, sum_perm_fin2_apply, sum_fin2, sum_fin2]
  exact (((hQ 1 0).add (hQ 1 1)).sub
    ((hQ (Equiv.swap 0 1) 0).add (hQ (Equiv.swap 0 1) 1))).const_mul Complex.I

/-- Convergence of the two-electron mixed lead-dot existence probability
$P_{m\mathrm{d}}^{(2)}(x, t)$ to its exceptional-point value along any family of open double
quantum-dot parameters converging to `dqd` at $\eta = 0$ from $\eta \neq 0$. -/
theorem tendsto_twoBodyResonant_leadDotExistenceProb_ep
    {ι : Type*} {l : Filter ι} {F : ι → DoubleQuantumDot} (dqd : DoubleQuantumDot)
    (hv : ∀ m α : Fin 2, Filter.Tendsto (fun i ↦ (F i).v m α) l (nhds (dqd.v m α)))
    (hvp : Filter.Tendsto (fun i ↦ (F i).vPrime) l (nhds dqd.vPrime))
    (heps : ∀ α : Fin 2, Filter.Tendsto (fun i ↦ (F i).epsD α) l (nhds (dqd.epsD α)))
    (hη0 : dqd.eta = 0) (hη_ne : ∀ᶠ i in l, (F i).eta ≠ 0) (m : Fin 2) (x t : ℝ) :
    Filter.Tendsto (fun i ↦ leadDotExistenceProb (F i).twoBodyResonantWavefunction m x t) l
      (nhds (leadDotExistenceProb dqd.twoBodyResonantWavefunctionEP m x t)) := by
  have h (α : Fin 2) := (Complex.continuous_normSq.tendsto _).comp <|
    dqd.tendsto_twoBodyResonantLeadDot_ep (F := fun i ↦ { F i with uPrime := dqd.uPrime }) hv hvp
      heps tendsto_const_nhds hη0 hη_ne m α x t
  have hsum := (h 0).add (h 1)
  rw [show Complex.normSq (dqd.twoBodyResonantLeadDotEP m 0 x t) +
      Complex.normSq (dqd.twoBodyResonantLeadDotEP m 1 x t) =
      leadDotExistenceProb dqd.twoBodyResonantWavefunctionEP m x t by
    simp [leadDotExistenceProb_def]] at hsum
  refine hsum.congr' (Filter.Eventually.of_forall fun i ↦ ?_)
  have hind := (F i).twoBodyResonant_leadDotExistenceProb_independent_uPrime dqd.uPrime
    (F i).uPrime m x t
  have hF_eq : { F i with uPrime := (F i).uPrime } = F i := rfl
  rw [hF_eq] at hind; dsimp only [Function.comp_def]
  rw [← hind, leadDotExistenceProb_def, sum_fin2]; rfl

end DoubleQuantumDot

/-- Concrete intended-domain non-vacuity witness: the interacting parallel-coupled double
quantum-dot system `parallelDQD 1 1 1` at its exceptional point ($\Gamma = |\epsilon| = 1$,
$\overline{\Gamma} = 1 > 0$, $\eta = 0$, $U' = 1 \neq 0$) satisfies `IsParallel`, has $\eta = 0$,
$\overline{\Gamma} > 0$, and $U' \neq 0$, and its exceptional-point two-body resonant wavefunction
solves `IsTwoElectronSchrodingerSol` and is $L^2$-normalizable at all times $t \in \mathbb{R}$. -/
theorem exists_parallelDQD_twoBodyResonantEP_isSol :
    ∃ dqd : DoubleQuantumDot,
      dqd.IsParallel ∧ dqd.eta = 0 ∧ 0 < dqd.gammaBar ∧ dqd.uPrime ≠ 0 ∧
      IsTwoElectronSchrodingerSol dqd dqd.twoBodyResonantWavefunctionEP ∧
      ∀ t : ℝ, dqd.twoBodyResonantWavefunctionEP.IsNormalizableAt t := by
  let dqd := parallelDQD 1 1 1
  have hη : dqd.eta = 0 := (parallelDQD_eta_eq_zero_iff 1 1 1).mpr (by norm_num)
  have hg : 0 < dqd.gammaBar := by rw [parallelDQD_gammaBar]; norm_num
  exact ⟨dqd, parallelDQD_isParallel 1 1 1, hη, hg, one_ne_zero,
    dqd.twoBodyResonantWavefunctionEP_isSol hη,
    fun t ↦ dqd.twoBodyResonantWavefunctionEP_isNormalizableAt t⟩

end Papers.arxiv_2403_10251
