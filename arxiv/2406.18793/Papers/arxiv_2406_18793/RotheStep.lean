module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Nina Mollisaca, Mauricio Sepúlveda
   Cortés, Rodfigo Véjar Asém, Octavio Vera Villagrán, "Higher order nonlinear Schrödinger
   equation in domains with moving boundaries", arXiv:2406.18793,
   https://arxiv.org/abs/2406.18793, DOI: https://doi.org/10.1002/mma.11000. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18793.TimeReparam

import PaperLib.Analysis.PseudodifferentialHyperbolic.FriedrichsMollifier
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.ProjIcc

/-!
# Semi-Implicit Rothe BVP Step and Elliptic Bootstrap (`arXiv:2406.18793`)

Existence, uniqueness, and `e^x`-multiplier estimates for the single semi-implicit linear
third-order Rothe boundary value step on `[0, 1]`, together with one-dimensional Agmon,
Poincaré, and `H³` dispersive elliptic bootstrap inequalities, verified under standard Lean
axioms.
-/

public section
namespace Papers.arxiv_2406_18793
open Filter MeasureTheory Set Topology intervalIntegral

section RotheBVP

/-- Classical `C³([0, 1])` solution of the single semi-implicit linear third-order Rothe step. -/
def IsRotheStepSol (χ τ γs : ℝ) (Ls Vs : ℝ → ℝ) (rhs U : ℝ → ℂ) : Prop :=
  ContinuousOn U (Icc 0 1) ∧ ContinuousOn (deriv U) (Icc 0 1) ∧
    ContinuousOn (iteratedDeriv 2 U) (Icc 0 1) ∧ ContinuousOn (iteratedDeriv 3 U) (Icc 0 1) ∧
    (∀ x ∈ Icc 0 1, HasDerivAt U (deriv U x) x ∧
      HasDerivAt (deriv U) (iteratedDeriv 2 U x) x ∧
      HasDerivAt (iteratedDeriv 2 U) (iteratedDeriv 3 U x) x) ∧
    U 0 = 0 ∧ U 1 = 0 ∧ deriv U 1 = 0 ∧
    ∀ x ∈ Icc 0 1, Complex.I * U x + (τ : ℂ) * (Complex.I * (χ : ℂ) * iteratedDeriv 3 U x +
      (γs : ℂ) * iteratedDeriv 2 U x + Complex.I * (Ls x : ℂ) * deriv U x -
      (Vs x : ℂ) * U x) = rhs x

theorem isRotheStepSol_def (χ τ γs : ℝ) (Ls Vs : ℝ → ℝ) (rhs U : ℝ → ℂ) :
    IsRotheStepSol χ τ γs Ls Vs rhs U =
      (ContinuousOn U (Icc 0 1) ∧ ContinuousOn (deriv U) (Icc 0 1) ∧
        ContinuousOn (iteratedDeriv 2 U) (Icc 0 1) ∧ ContinuousOn (iteratedDeriv 3 U) (Icc 0 1) ∧
        (∀ x ∈ Icc 0 1, HasDerivAt U (deriv U x) x ∧
          HasDerivAt (deriv U) (iteratedDeriv 2 U x) x ∧
          HasDerivAt (iteratedDeriv 2 U) (iteratedDeriv 3 U x) x) ∧
        U 0 = 0 ∧ U 1 = 0 ∧ deriv U 1 = 0 ∧
        ∀ x ∈ Icc 0 1, Complex.I * U x + (τ : ℂ) * (Complex.I * (χ : ℂ) * iteratedDeriv 3 U x +
          (γs : ℂ) * iteratedDeriv 2 U x + Complex.I * (Ls x : ℂ) * deriv U x -
          (Vs x : ℂ) * U x) = rhs x) := by rfl

@[simp, grind =] theorem isRotheStepSol_iff {χ τ γs : ℝ} {Ls Vs : ℝ → ℝ} {rhs U : ℝ → ℂ} :
    IsRotheStepSol χ τ γs Ls Vs rhs U ↔
      ContinuousOn U (Icc 0 1) ∧ ContinuousOn (deriv U) (Icc 0 1) ∧
        ContinuousOn (iteratedDeriv 2 U) (Icc 0 1) ∧ ContinuousOn (iteratedDeriv 3 U) (Icc 0 1) ∧
        (∀ x ∈ Icc 0 1, HasDerivAt U (deriv U x) x ∧
          HasDerivAt (deriv U) (iteratedDeriv 2 U x) x ∧
          HasDerivAt (iteratedDeriv 2 U) (iteratedDeriv 3 U x) x) ∧
        U 0 = 0 ∧ U 1 = 0 ∧ deriv U 1 = 0 ∧
        ∀ x ∈ Icc 0 1, Complex.I * U x + (τ : ℂ) * (Complex.I * (χ : ℂ) * iteratedDeriv 3 U x +
          (γs : ℂ) * iteratedDeriv 2 U x + Complex.I * (Ls x : ℂ) * deriv U x -
          (Vs x : ℂ) * U x) = rhs x := by rfl

/-- Threshold constant `χ + γs² / χ + ML² / χ + 1` governing the `e^x`-multiplier step size. -/
noncomputable def rotheThreshold (χ γs ML : ℝ) : ℝ := χ + γs ^ 2 / χ + ML ^ 2 / χ + 1
theorem rotheThreshold_def (χ γs ML : ℝ) :
    rotheThreshold χ γs ML = χ + γs ^ 2 / χ + ML ^ 2 / χ + 1 := by rfl
@[simp, grind =] theorem rotheThreshold_apply (χ γs ML : ℝ) :
    rotheThreshold χ γs ML = χ + γs ^ 2 / χ + ML ^ 2 / χ + 1 := by rfl

theorem one_lt_rotheThreshold {χ : ℝ} (hχ : 0 < χ) (γs ML : ℝ) :
    1 < rotheThreshold χ γs ML := by
  rw [rotheThreshold_apply]
  linarith [div_nonneg (sq_nonneg γs) hχ.le, div_nonneg (sq_nonneg ML) hχ.le]

theorem rotheThreshold_pos {χ : ℝ} (hχ : 0 < χ) (γs ML : ℝ) :
    0 < rotheThreshold χ γs ML := zero_lt_one.trans (one_lt_rotheThreshold hχ γs ML)

private lemma hasDerivAt_star_c {g : ℝ → ℂ} {g' : ℂ} {x : ℝ} (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ star (g y)) (star g') x :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hg

private lemma hasDerivAt_re_pair {g h : ℝ → ℂ} {g' h' : ℂ} {x : ℝ}
    (hg : HasDerivAt g g' x) (hh : HasDerivAt h h' x) :
    HasDerivAt (fun y ↦ (g y * star (h y)).re) (g' * star (h x) + g x * star h').re x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hg.mul (hasDerivAt_star_c hh))

private lemma hasDerivAt_im_pair {g h : ℝ → ℂ} {g' h' : ℂ} {x : ℝ}
    (hg : HasDerivAt g g' x) (hh : HasDerivAt h h' x) :
    HasDerivAt (fun y ↦ (g y * star (h y)).im) (g' * star (h x) + g x * star h').im x :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hg.mul (hasDerivAt_star_c hh))

private lemma hasDerivAt_norm_sq_c {g : ℝ → ℂ} {g' : ℂ} {x : ℝ} (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ ‖g y‖ ^ 2) (2 * (g' * star (g x)).re) x := by
  rw [show (fun y ↦ ‖g y‖ ^ 2) = fun y ↦ (g y * star (g y)).re from funext fun y ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]]
  refine (hasDerivAt_re_pair hg hg).congr_deriv ?_
  have hre : (g x * star g').re = (g' * star (g x)).re := by
    rw [← Complex.conj_re (g' * star (g x)), ← Complex.star_def]; simp [mul_comm]
  rw [Complex.add_re, hre]; ring

private lemma rothe_tuple_exp_estimate {χ τ γs ML : ℝ} {Ls Vs : ℝ → ℝ}
    {rhs f₀ f₁ f₂ f₃ : ℝ → ℂ} (hχ : 0 < χ) (hτ : 0 ≤ τ)
    (hL_cont : ContinuousOn Ls (Icc 0 1)) (hV_cont : ContinuousOn Vs (Icc 0 1))
    (hLs : ∀ x ∈ Icc 0 1, |Ls x| ≤ ML)
    (hf0 : ContinuousOn f₀ (Icc 0 1)) (hf1 : ContinuousOn f₁ (Icc 0 1))
    (hf2 : ContinuousOn f₂ (Icc 0 1)) (hf3 : ContinuousOn f₃ (Icc 0 1))
    (hd : ∀ x ∈ Ioo 0 1, HasDerivAt f₀ (f₁ x) x ∧ HasDerivAt f₁ (f₂ x) x ∧
      HasDerivAt f₂ (f₃ x) x)
    (hb0 : f₀ 0 = 0) (hb1 : f₀ 1 = 0) (hb1' : f₁ 1 = 0)
    (heq : ∀ x ∈ Icc 0 1, Complex.I * f₀ x + (τ : ℂ) * (Complex.I * (χ : ℂ) * f₃ x +
      (γs : ℂ) * f₂ x + Complex.I * (Ls x : ℂ) * f₁ x - (Vs x : ℂ) * f₀ x) = rhs x) :
    weightedL2SqNorm Real.exp f₀ + τ * χ * weightedL2SqNorm Real.exp f₁ ≤
      τ * rotheThreshold χ γs ML * weightedL2SqNorm Real.exp f₀ +
        ∫ x in (0 : ℝ)..1, Real.exp x * (rhs x * star (f₀ x)).im := by
  have hML0 : 0 ≤ ML := (abs_nonneg (Ls 0)).trans (hLs 0 (left_mem_Icc.2 zero_le_one))
  let cr := Complex.reCLM.continuous; let ci := Complex.imCLM.continuous
  let cR := Complex.continuous_ofReal; have hexp : ContinuousOn Real.exp (Icc 0 1) :=
    Real.continuous_exp.continuousOn
  have hrhs_c : ContinuousOn rhs (Icc 0 1) :=
    ((continuousOn_const.mul hf0).add (continuousOn_const.mul
      ((((continuousOn_const.mul hf3).add (continuousOn_const.mul hf2)).add
        ((continuousOn_const.mul (cR.comp_continuousOn hL_cont)).mul hf1)).sub
          ((cR.comp_continuousOn hV_cont).mul hf0)))).congr fun x hx ↦ (heq x hx).symm
  let F : ℝ → ℝ := fun x ↦ Real.exp x * ((f₂ x * star (f₀ x)).re -
    (f₁ x * star (f₀ x)).re + (1 / 2) * ‖f₀ x‖ ^ 2 - (1 / 2) * ‖f₁ x‖ ^ 2)
  let F' : ℝ → ℝ := fun x ↦ Real.exp x * (f₃ x * star (f₀ x)).re +
    (1 / 2) * (Real.exp x * ‖f₀ x‖ ^ 2) - (3 / 2) * (Real.exp x * ‖f₁ x‖ ^ 2)
  have hF_c : ContinuousOn F (Icc 0 1) := hexp.mul ((((cr.comp_continuousOn (hf2.mul hf0.star)).sub
    (cr.comp_continuousOn (hf1.mul hf0.star))).add (continuousOn_const.mul (hf0.norm.pow 2))).sub
      (continuousOn_const.mul (hf1.norm.pow 2)))
  have hF_d : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F (F' x) x := fun x hx ↦ by
    obtain ⟨d0, d1, d2⟩ := hd x hx
    refine ((Real.hasDerivAt_exp x).mul ((((hasDerivAt_re_pair d2 d0).sub
      (hasDerivAt_re_pair d1 d0)).add ((hasDerivAt_norm_sq_c d0).const_mul (1 / 2))).sub
        ((hasDerivAt_norm_sq_c d1).const_mul (1 / 2)))).congr_deriv ?_
    have hs1 : (f₁ x * star (f₁ x)).re = ‖f₁ x‖ ^ 2 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hsym : (f₂ x * star (f₁ x)).re = (f₁ x * star (f₂ x)).re := by
      rw [← Complex.conj_re (f₂ x * star (f₁ x)), ← Complex.star_def]; simp [mul_comm]
    simp only [F', Pi.sub_apply, Pi.add_apply, Complex.add_re, hs1, hsym]; ring
  have hi3 : IntervalIntegrable (fun x ↦ Real.exp x * (f₃ x * star (f₀ x)).re) volume 0 1 :=
    (hexp.mul (cr.comp_continuousOn (hf3.mul hf0.star))).intervalIntegrable_of_Icc zero_le_one
  have hi0 : IntervalIntegrable (fun x ↦ Real.exp x * ‖f₀ x‖ ^ 2) volume 0 1 :=
    (hexp.mul (hf0.norm.pow 2)).intervalIntegrable_of_Icc zero_le_one
  have hi1 : IntervalIntegrable (fun x ↦ Real.exp x * ‖f₁ x‖ ^ 2) volume 0 1 :=
    (hexp.mul (hf1.norm.pow 2)).intervalIntegrable_of_Icc zero_le_one
  have hftcF := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF_c hF_d
    ((hi3.add (hi0.const_mul (1 / 2))).sub (hi1.const_mul (3 / 2)))
  rw [intervalIntegral.integral_sub (hi3.add (hi0.const_mul (1 / 2))) (hi1.const_mul (3 / 2)),
    intervalIntegral.integral_add hi3 (hi0.const_mul (1 / 2)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    show F 1 = 0 by simp [F, hb1, hb1'],
    show F 0 = -(1 / 2) * ‖f₁ 0‖ ^ 2 by simp [F, hb0]] at hftcF
  let G : ℝ → ℝ := fun x ↦ Real.exp x * (f₁ x * star (f₀ x)).im
  let G' : ℝ → ℝ := fun x ↦ Real.exp x * (f₂ x * star (f₀ x)).im +
    Real.exp x * (f₁ x * star (f₀ x)).im
  have hG_c : ContinuousOn G (Icc 0 1) := hexp.mul (ci.comp_continuousOn (hf1.mul hf0.star))
  have hG_d : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt G (G' x) x := fun x hx ↦ by
    obtain ⟨d0, d1, _⟩ := hd x hx
    refine ((Real.hasDerivAt_exp x).mul (hasDerivAt_im_pair d1 d0)).congr_deriv ?_
    have him0 : (f₁ x * star (f₁ x)).im = 0 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_im]
    simp only [G', Complex.add_im, him0]; ring
  have hi2 : IntervalIntegrable (fun x ↦ Real.exp x * (f₂ x * star (f₀ x)).im) volume 0 1 :=
    (hexp.mul (ci.comp_continuousOn (hf2.mul hf0.star))).intervalIntegrable_of_Icc zero_le_one
  have hi10_im : IntervalIntegrable (fun x ↦ Real.exp x * (f₁ x * star (f₀ x)).im) volume 0 1 :=
    hG_c.intervalIntegrable_of_Icc zero_le_one
  have hftcG := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hG_c hG_d
    (hi2.add hi10_im)
  rw [intervalIntegral.integral_add hi2 hi10_im,
    show G 1 = 0 by simp [G, hb1], show G 0 = 0 by simp [G, hb0], sub_zero] at hftcG
  have hiL : IntervalIntegrable (fun x ↦ Real.exp x * (Ls x * (f₁ x * star (f₀ x)).re))
      volume 0 1 := (hexp.mul (hL_cont.mul (cr.comp_continuousOn
        (hf1.mul hf0.star)))).intervalIntegrable_of_Icc zero_le_one
  have hiR : IntervalIntegrable (fun x ↦ Real.exp x * (rhs x * star (f₀ x)).im) volume 0 1 :=
    (hexp.mul (ci.comp_continuousOn (hrhs_c.mul hf0.star))).intervalIntegrable_of_Icc zero_le_one
  have hpt : ∀ x ∈ Icc (0 : ℝ) 1, Real.exp x * (rhs x * star (f₀ x)).im =
      Real.exp x * ‖f₀ x‖ ^ 2 + τ * χ * (Real.exp x * (f₃ x * star (f₀ x)).re) +
        τ * γs * (Real.exp x * (f₂ x * star (f₀ x)).im) +
        τ * (Real.exp x * (Ls x * (f₁ x * star (f₀ x)).re)) := fun x hx ↦ by
    have hIm : ∀ z : ℂ, (Complex.I * z).im = z.re := fun z ↦ by simp
    have hMulR_im : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) * z).im = r * z.im := fun r z ↦ by simp
    have hMulR_re : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) * z).re = r * z.re := fun r z ↦ by simp
    have him := congrArg (fun w : ℂ ↦ (w * star (f₀ x)).im) (heq x hx)
    have hself : (f₀ x * star (f₀ x)).re = ‖f₀ x‖ ^ 2 ∧ (f₀ x * star (f₀ x)).im = 0 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.ofReal_im,
        Complex.normSq_eq_norm_sq]; exact ⟨rfl, rfl⟩
    simp only [add_mul, sub_mul, Complex.add_im, Complex.sub_im, hMulR_im, hMulR_re,
      mul_assoc, hIm, hself.1, hself.2, mul_zero, sub_zero] at him
    rw [← him]; ring
  have hint_eq : (∫ x in (0 : ℝ)..1, Real.exp x * (rhs x * star (f₀ x)).im) =
      (∫ x in (0 : ℝ)..1, Real.exp x * ‖f₀ x‖ ^ 2) +
        τ * χ * (∫ x in (0 : ℝ)..1, Real.exp x * (f₃ x * star (f₀ x)).re) +
        τ * γs * (∫ x in (0 : ℝ)..1, Real.exp x * (f₂ x * star (f₀ x)).im) +
        τ * (∫ x in (0 : ℝ)..1, Real.exp x * (Ls x * (f₁ x * star (f₀ x)).re)) := by
    rw [intervalIntegral.integral_congr fun x hx ↦ hpt x (by rwa [uIcc_of_le zero_le_one] at hx),
      intervalIntegral.integral_add ((hi0.add (hi3.const_mul (τ * χ))).add
        (hi2.const_mul (τ * γs))) (hiL.const_mul τ),
      intervalIntegral.integral_add (hi0.add (hi3.const_mul (τ * χ))) (hi2.const_mul (τ * γs)),
      intervalIntegral.integral_add hi0 (hi3.const_mul (τ * χ)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hy_γ : τ * γs * (∫ x in (0 : ℝ)..1, Real.exp x * (f₁ x * star (f₀ x)).im) ≤
      τ * (χ / 4) * (∫ x in (0 : ℝ)..1, Real.exp x * ‖f₁ x‖ ^ 2) +
        τ * (γs ^ 2 / χ) * (∫ x in (0 : ℝ)..1, Real.exp x * ‖f₀ x‖ ^ 2) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hi1.const_mul _) (hi0.const_mul _)]
    refine intervalIntegral.integral_mono_on zero_le_one (hi10_im.const_mul _)
      ((hi1.const_mul _).add (hi0.const_mul _)) fun x _ ↦ ?_
    have him_le : |γs * (f₁ x * star (f₀ x)).im| ≤ |γs| * (‖f₁ x‖ * ‖f₀ x‖) := by
      rw [abs_mul, ← norm_star (f₀ x), ← norm_mul]
      exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (abs_nonneg γs)
    have hsq : |γs| * (‖f₁ x‖ * ‖f₀ x‖) ≤
        (χ / 4) * ‖f₁ x‖ ^ 2 + (γs ^ 2 / χ) * ‖f₀ x‖ ^ 2 := by
      have h0 : 0 ≤ (χ * ‖f₁ x‖ - 2 * |γs| * ‖f₀ x‖) ^ 2 / (4 * χ) :=
        div_nonneg (sq_nonneg _) (by positivity)
      have hid : (χ / 4) * ‖f₁ x‖ ^ 2 + (γs ^ 2 / χ) * ‖f₀ x‖ ^ 2 -
          |γs| * (‖f₁ x‖ * ‖f₀ x‖) = (χ * ‖f₁ x‖ - 2 * |γs| * ‖f₀ x‖) ^ 2 / (4 * χ) := by
        have habs2 : |γs| ^ 2 = γs ^ 2 := sq_abs γs
        field_simp [hχ.ne']
        linear_combination -4 * ‖f₀ x‖ ^ 2 * habs2
      linarith
    have h2 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (him_le.trans hsq))
      (mul_nonneg hτ (Real.exp_pos x).le)
    linarith
  have hy_L : -(τ * ∫ x in (0 : ℝ)..1, Real.exp x * (Ls x * (f₁ x * star (f₀ x)).re)) ≤
      τ * (χ / 4) * (∫ x in (0 : ℝ)..1, Real.exp x * ‖f₁ x‖ ^ 2) +
        τ * (ML ^ 2 / χ) * (∫ x in (0 : ℝ)..1, Real.exp x * ‖f₀ x‖ ^ 2) := by
    rw [show -(τ * ∫ x in (0 : ℝ)..1, Real.exp x * (Ls x * (f₁ x * star (f₀ x)).re)) =
        ∫ x in (0 : ℝ)..1, (-τ) * (Real.exp x * (Ls x * (f₁ x * star (f₀ x)).re)) by
      rw [intervalIntegral.integral_const_mul]; ring,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hi1.const_mul _) (hi0.const_mul _)]
    refine intervalIntegral.integral_mono_on zero_le_one (hiL.const_mul _)
      ((hi1.const_mul _).add (hi0.const_mul _)) fun x hx ↦ ?_
    have hre_le : |-Ls x * (f₁ x * star (f₀ x)).re| ≤ ML * (‖f₁ x‖ * ‖f₀ x‖) := by
      rw [abs_mul, abs_neg, ← norm_star (f₀ x), ← norm_mul]
      exact mul_le_mul (hLs x hx) (Complex.abs_re_le_norm _) (abs_nonneg _) hML0
    have hsq : ML * (‖f₁ x‖ * ‖f₀ x‖) ≤
        (χ / 4) * ‖f₁ x‖ ^ 2 + (ML ^ 2 / χ) * ‖f₀ x‖ ^ 2 := by
      have h0 : 0 ≤ (χ * ‖f₁ x‖ - 2 * ML * ‖f₀ x‖) ^ 2 / (4 * χ) :=
        div_nonneg (sq_nonneg _) (by positivity)
      have hid : (χ / 4) * ‖f₁ x‖ ^ 2 + (ML ^ 2 / χ) * ‖f₀ x‖ ^ 2 -
          ML * (‖f₁ x‖ * ‖f₀ x‖) = (χ * ‖f₁ x‖ - 2 * ML * ‖f₀ x‖) ^ 2 / (4 * χ) := by
        field_simp [hχ.ne']; ring
      linarith
    have h2 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hre_le.trans hsq))
      (mul_nonneg hτ (Real.exp_pos x).le)
    linarith
  rw [weightedL2SqNorm_apply, weightedL2SqNorm_apply, rotheThreshold_apply]
  have hE0 : 0 ≤ ∫ x in (0 : ℝ)..1, Real.exp x * ‖f₀ x‖ ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun x _ ↦
      mul_nonneg (Real.exp_pos x).le (sq_nonneg _)
  have hibp3_mul := mul_le_mul_of_nonneg_left
    (show (3 / 2) * (∫ x in (0 : ℝ)..1, Real.exp x * ‖f₁ x‖ ^ 2) -
        (1 / 2) * (∫ x in (0 : ℝ)..1, Real.exp x * ‖f₀ x‖ ^ 2) ≤
        ∫ x in (0 : ℝ)..1, Real.exp x * (f₃ x * star (f₀ x)).re by
      linarith [sq_nonneg ‖f₁ 0‖, hftcF]) (mul_nonneg hτ hχ.le)
  have hpad : 0 ≤ τ * ((1 / 2) * χ + 1) * ∫ x in (0 : ℝ)..1, Real.exp x * ‖f₀ x‖ ^ 2 :=
    mul_nonneg (mul_nonneg hτ (by linarith)) hE0
  have hg_sub : τ * γs * (∫ x in (0 : ℝ)..1, Real.exp x * (f₂ x * star (f₀ x)).im) =
      -(τ * γs * ∫ x in (0 : ℝ)..1, Real.exp x * (f₁ x * star (f₀ x)).im) := by
    linear_combination τ * γs * hftcG
  ring_nf at hint_eq hg_sub hibp3_mul hy_γ hy_L hpad ⊢
  linarith

theorem rotheStep_exp_estimate {χ τ γs ML : ℝ} {Ls Vs : ℝ → ℝ} {rhs U : ℝ → ℂ}
    (hχ : 0 < χ) (hτ : 0 ≤ τ) (hL_cont : ContinuousOn Ls (Icc 0 1))
    (hV_cont : ContinuousOn Vs (Icc 0 1)) (hLs : ∀ x ∈ Icc 0 1, |Ls x| ≤ ML)
    (hsol : IsRotheStepSol χ τ γs Ls Vs rhs U) :
    weightedL2SqNorm Real.exp U + τ * χ * weightedL2SqNorm Real.exp (deriv U) ≤
      τ * rotheThreshold χ γs ML * weightedL2SqNorm Real.exp U +
        ∫ x in (0 : ℝ)..1, Real.exp x * (rhs x * star (U x)).im :=
  rothe_tuple_exp_estimate hχ hτ hL_cont hV_cont hLs hsol.1 hsol.2.1 hsol.2.2.1 hsol.2.2.2.1
    (fun x hx ↦ hsol.2.2.2.2.1 x (Ioo_subset_Icc_self hx))
    hsol.2.2.2.2.2.1 hsol.2.2.2.2.2.2.1 hsol.2.2.2.2.2.2.2.1 hsol.2.2.2.2.2.2.2.2

theorem rotheStep_unique_on_Icc {χ τ γs ML : ℝ} {Ls Vs : ℝ → ℝ} {rhs U V : ℝ → ℂ}
    (hχ : 0 < χ) (hτ : 0 ≤ τ) (hL_cont : ContinuousOn Ls (Icc 0 1))
    (hV_cont : ContinuousOn Vs (Icc 0 1)) (hLs : ∀ x ∈ Icc 0 1, |Ls x| ≤ ML)
    (hsmall : τ * rotheThreshold χ γs ML ≤ 1 / 2)
    (hU : IsRotheStepSol χ τ γs Ls Vs rhs U) (hV : IsRotheStepSol χ τ γs Ls Vs rhs V)
    {x : ℝ} (hx : x ∈ Icc 0 1) : V x = U x := by
  let f₀ := fun y ↦ V y - U y; let f₁ := fun y ↦ deriv V y - deriv U y
  have hest := rothe_tuple_exp_estimate (χ := χ) (τ := τ) (γs := γs) (ML := ML) (rhs := 0)
    hχ hτ hL_cont hV_cont hLs (hV.1.sub hU.1) (hV.2.1.sub hU.2.1) (hV.2.2.1.sub hU.2.2.1)
    (hV.2.2.2.1.sub hU.2.2.2.1)
    (fun y hy ↦ let hy' := Ioo_subset_Icc_self hy
      ⟨(hV.2.2.2.2.1 y hy').1.sub (hU.2.2.2.2.1 y hy').1,
        (hV.2.2.2.2.1 y hy').2.1.sub (hU.2.2.2.2.1 y hy').2.1,
        (hV.2.2.2.2.1 y hy').2.2.sub (hU.2.2.2.2.1 y hy').2.2⟩)
    (by simp [hV.2.2.2.2.2.1, hU.2.2.2.2.2.1]) (by simp [hV.2.2.2.2.2.2.1, hU.2.2.2.2.2.2.1])
    (by simp [hV.2.2.2.2.2.2.2.1, hU.2.2.2.2.2.2.2.1])
    (fun y hy ↦ by
      have hsub := congrArg₂ (· - ·) (hV.2.2.2.2.2.2.2.2 y hy) (hU.2.2.2.2.2.2.2.2 y hy)
      simp only [Pi.zero_apply, Pi.sub_apply]
      linear_combination hsub)
  simp only [Pi.zero_apply, zero_mul, Complex.zero_im, mul_zero,
    intervalIntegral.integral_zero, add_zero] at hest
  have h1 : 0 ≤ weightedL2SqNorm Real.exp f₁ :=
    weightedL2SqNorm_nonneg (fun y _ ↦ (Real.exp_pos y).le) f₁
  have h0 : 0 ≤ weightedL2SqNorm Real.exp f₀ :=
    weightedL2SqNorm_nonneg (fun y _ ↦ (Real.exp_pos y).le) f₀
  have hle0 : weightedL2SqNorm Real.exp f₀ ≤ 0 := by
    have hmul : τ * rotheThreshold χ γs ML * weightedL2SqNorm Real.exp f₀ ≤
        (1 / 2) * weightedL2SqNorm Real.exp f₀ := mul_le_mul_of_nonneg_right hsmall h0
    have h2 : 0 ≤ τ * χ * weightedL2SqNorm Real.exp f₁ := mul_nonneg (mul_nonneg hτ hχ.le) h1
    change weightedL2SqNorm Real.exp f₀ + τ * χ * weightedL2SqNorm Real.exp f₁ ≤
      τ * rotheThreshold χ γs ML * weightedL2SqNorm Real.exp f₀ at hest
    linarith
  have hl2 : l2SqNorm f₀ ≤ weightedL2SqNorm Real.exp f₀ :=
    l2SqNorm_le_weightedL2SqNorm
      (((hV.1.sub hU.1).norm.pow 2).intervalIntegrable_of_Icc zero_le_one)
      ((Real.continuous_exp.continuousOn.mul
        ((hV.1.sub hU.1).norm.pow 2)).intervalIntegrable_of_Icc zero_le_one)
      fun y hy ↦ Real.one_le_exp hy.1
  exact sub_eq_zero.1 (eq_zero_on_Icc_of_l2SqNorm_eq_zero (hV.1.sub hU.1)
    (le_antisymm (hl2.trans hle0) (l2SqNorm_nonneg f₀)) hx)

theorem rotheStep_eq_zero_of_rhs_zero {χ τ γs ML : ℝ} {Ls Vs : ℝ → ℝ} {U : ℝ → ℂ}
    (hχ : 0 < χ) (hτ : 0 ≤ τ) (hL_cont : ContinuousOn Ls (Icc 0 1))
    (hV_cont : ContinuousOn Vs (Icc 0 1)) (hLs : ∀ x ∈ Icc 0 1, |Ls x| ≤ ML)
    (hsmall : τ * rotheThreshold χ γs ML ≤ 1 / 2)
    (hU : IsRotheStepSol χ τ γs Ls Vs 0 U) {x : ℝ} (hx : x ∈ Icc 0 1) : U x = 0 := by
  have hz : IsRotheStepSol χ τ γs Ls Vs 0 0 := by
    have hd1 : deriv (0 : ℝ → ℂ) = 0 := by ext; simp
    have hd2 : iteratedDeriv 2 (0 : ℝ → ℂ) = 0 := by ext; simp
    have hd3 : iteratedDeriv 3 (0 : ℝ → ℂ) = 0 := by ext; simp
    exact ⟨continuousOn_const, by rw [hd1]; exact continuousOn_const,
      by rw [hd2]; exact continuousOn_const, by rw [hd3]; exact continuousOn_const,
      fun y _ ↦ ⟨by rw [hd1]; exact hasDerivAt_const y 0,
        by rw [hd1, hd2]; exact hasDerivAt_const y 0,
        by rw [hd2, hd3]; exact hasDerivAt_const y 0⟩,
      rfl, rfl, by rw [hd1]; rfl, fun _ _ ↦ by rw [hd1, hd2, hd3]; simp⟩
  exact rotheStep_unique_on_Icc hχ hτ hL_cont hV_cont hLs hsmall hz hU hx

theorem c3_reg_of_contDiffOn_Ioo {U : ℝ → ℂ} (hU : ContDiffOn ℝ 3 U (Ioo (-1) 2)) :
    ContinuousOn U (Icc 0 1) ∧ ContinuousOn (deriv U) (Icc 0 1) ∧
      ContinuousOn (iteratedDeriv 2 U) (Icc 0 1) ∧ ContinuousOn (iteratedDeriv 3 U) (Icc 0 1) ∧
      ∀ x ∈ Icc 0 1, HasDerivAt U (deriv U x) x ∧
        HasDerivAt (deriv U) (iteratedDeriv 2 U x) x ∧
        HasDerivAt (iteratedDeriv 2 U) (iteratedDeriv 3 U x) x := by
  have hsub : Icc (0 : ℝ) 1 ⊆ Ioo (-1) 2 := fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h1 : ContDiffOn ℝ 2 (deriv U) (Ioo (-1) 2) := hU.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have h2 : ContDiffOn ℝ 1 (iteratedDeriv 2 U) (Ioo (-1) 2) := by
    simpa [iteratedDeriv_succ] using h1.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have h3 : ContDiffOn ℝ 0 (iteratedDeriv 3 U) (Ioo (-1) 2) := by
    have h2' := h2.deriv_of_isOpen (m := 0) isOpen_Ioo (by norm_num)
    simpa [iteratedDeriv_succ] using h2'
  refine ⟨hU.continuousOn.mono hsub, h1.continuousOn.mono hsub, h2.continuousOn.mono hsub,
    h3.continuousOn.mono hsub, fun x hx ↦ ?_⟩
  have hnhd := isOpen_Ioo.mem_nhds (hsub hx)
  exact ⟨((hU.contDiffAt hnhd).differentiableAt (by norm_num)).hasDerivAt,
    by simpa [iteratedDeriv_succ] using
      ((h1.contDiffAt hnhd).differentiableAt two_ne_zero).hasDerivAt,
    by simpa [iteratedDeriv_succ] using
      ((h2.contDiffAt hnhd).differentiableAt one_ne_zero).hasDerivAt⟩

private lemma exists_two_sided_linear_ode (A : ℝ → (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ))
    (g : ℝ → Fin 3 → ℂ) (hA : Continuous A) (hg : Continuous g) (w₀ : Fin 3 → ℂ) :
    ∃ W : ℝ → Fin 3 → ℂ, W 0 = w₀ ∧
      ∀ x ∈ Ioo (-1 : ℝ) 2, HasDerivAt W (A x (W x) + g x) x := by
  obtain ⟨Wp, _, hWp0, hWpd⟩ := TauCeti.exists_linear_ode_solution_Icc
    (by norm_num : (0 : ℝ) < 2) A g hA.continuousOn hg.continuousOn w₀
  have hAn : Continuous (fun s : ℝ ↦ -A (-s)) := (hA.comp continuous_neg).neg
  have hgn : Continuous (fun s : ℝ ↦ -g (-s)) := (hg.comp continuous_neg).neg
  obtain ⟨Wn, _, hWn0, hWnd⟩ := TauCeti.exists_linear_ode_solution_Icc
    zero_lt_one (fun s ↦ -A (-s)) (fun s ↦ -g (-s)) hAn.continuousOn hgn.continuousOn w₀
  let W : ℝ → Fin 3 → ℂ := fun x ↦ if x < 0 then Wn (-x) else Wp x
  have hW0 : W 0 = w₀ := by simp [W, hWp0]
  refine ⟨W, hW0, fun x hx ↦ ?_⟩
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · have hs : -x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [hx.1]⟩
    have hd_s : HasDerivAt (fun y ↦ Wn (-y)) (A x (Wn (-x)) + g x) x := by
      have h1 := (hWnd (-x) (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
      refine (h1.scomp x (hasDerivAt_id' x).neg).congr_deriv ?_
      simp [neg_smul, smul_add]
    have hev : W =ᶠ[𝓝 x] fun y ↦ Wn (-y) :=
      Filter.mem_of_superset (Iio_mem_nhds hneg) fun y hy ↦
        ite_eq_left_iff.2 fun h ↦ absurd hy h
    have hdx := hd_s.congr_of_eventuallyEq hev
    rw [show W x = Wn (-x) from ite_eq_left_iff.2 fun h ↦ absurd hneg h]
    exact hdx
  · have hdp : HasDerivWithinAt W (A 0 (W 0) + g 0) (Icc 0 2) 0 := by
      have hd0 := hWpd 0 (left_mem_Icc.2 (by norm_num))
      rw [hWp0, ← hW0] at hd0
      exact hd0.congr (fun y hy ↦ by simp [W, not_lt.2 hy.1]) (by simp [W])
    have hdn : HasDerivWithinAt W (A 0 (W 0) + g 0) (Icc (-1) 0) 0 := by
      have hd0 : HasDerivWithinAt Wn (-(A 0 (W 0) + g 0)) (Icc 0 1) (-0) := by
        rw [neg_zero, hW0, neg_add]
        simpa [hWn0] using hWnd 0 (left_mem_Icc.2 zero_le_one)
      have hneg_m : MapsTo (fun y : ℝ ↦ -y) (Icc (-1) 0) (Icc 0 1) :=
        fun y hy ↦ ⟨by linarith [hy.2], by linarith [hy.1]⟩
      have hd_neg : HasDerivWithinAt (fun y : ℝ ↦ -y) (-1) (Icc (-1) 0) 0 :=
        (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt
      have hdc : HasDerivWithinAt (fun y : ℝ ↦ Wn (-y)) (A 0 (W 0) + g 0) (Icc (-1) 0) 0 :=
        (hd0.scomp 0 hd_neg hneg_m).congr_deriv (by simp [add_comm])
      exact hdc.congr (fun y hy ↦ by
        by_cases hlt : y < 0
        · simp [W, hlt]
        · have hy0 : y = 0 := le_antisymm hy.2 (not_lt.1 hlt)
          subst hy0; simp [W, hWp0, hWn0]) (by simp [W, hWp0, hWn0])
    have hunion : Icc (-1 : ℝ) 0 ∪ Icc 0 2 = Icc (-1) 2 := Icc_union_Icc_eq_Icc
      (by norm_num) (by norm_num)
    exact (hunion ▸ hdn.union hdp).hasDerivAt (Icc_mem_nhds (by norm_num) (by norm_num))
  · have hs : x ∈ Ioo (0 : ℝ) 2 := ⟨hpos, hx.2⟩
    have hd_x := (hWpd x (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have hev : W =ᶠ[𝓝 x] Wp :=
      Filter.mem_of_superset (Ioi_mem_nhds hpos) fun y hy ↦ ite_eq_right (not_lt.2 hy.le)
    rw [show W x = Wp x from ite_eq_right (not_lt.2 hpos.le)]
    exact hd_x.congr_of_eventuallyEq hev

theorem exists_unique_rotheStepSol {χ τ γs ML : ℝ} {Ls Vs : ℝ → ℝ} {rhs : ℝ → ℂ}
    (hχ : 0 < χ) (hτ : 0 < τ) (hL_cont : ContinuousOn Ls (Icc 0 1))
    (hV_cont : ContinuousOn Vs (Icc 0 1)) (hrhs : ContinuousOn rhs (Icc 0 1))
    (hLs : ∀ x ∈ Icc 0 1, |Ls x| ≤ ML) (hsmall : τ * rotheThreshold χ γs ML ≤ 1 / 2) :
    ∃ U : ℝ → ℂ, IsRotheStepSol χ τ γs Ls Vs rhs U ∧ ContDiffOn ℝ 3 U (Ioo (-1) 2) ∧
      ∀ V, IsRotheStepSol χ τ γs Ls Vs rhs V → ∀ x ∈ Icc 0 1, V x = U x := by
  let clamp : ℝ → Icc (0 : ℝ) 1 := Set.projIcc 0 1 zero_le_one
  let L_ext : ℝ → ℝ := fun x ↦ Ls (clamp x)
  let V_ext : ℝ → ℝ := fun x ↦ Vs (clamp x)
  let r_ext : ℝ → ℂ := fun x ↦ rhs (clamp x)
  have hLc : Continuous L_ext :=
    (continuousOn_iff_continuous_domRestrict.1 hL_cont).comp continuous_projIcc
  have hVc : Continuous V_ext :=
    (continuousOn_iff_continuous_domRestrict.1 hV_cont).comp continuous_projIcc
  have hrc : Continuous r_ext :=
    (continuousOn_iff_continuous_domRestrict.1 hrhs).comp continuous_projIcc
  let cinv : ℂ := (Complex.I * ((τ * χ : ℝ) : ℂ))⁻¹
  have hcinv_mul : Complex.I * ((τ * χ : ℝ) : ℂ) * cinv = 1 :=
    mul_inv_cancel₀ (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 (mul_pos hτ hχ).ne'))
  let mkCLM (f : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)) : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) :=
    LinearMap.toContinuousLinearMap f
  let M0 : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) := mkCLM
    { toFun := fun w ↦ ![w 1, w 2, -cinv * Complex.I * w 0 - cinv * ((τ * γs : ℝ) : ℂ) * w 2]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp; ring }
  let MV : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) := mkCLM
    { toFun := fun w ↦ ![0, 0, cinv * (τ : ℂ) * w 0]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp; ring }
  let ML_op : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) := mkCLM
    { toFun := fun w ↦ ![0, 0, -cinv * Complex.I * (τ : ℂ) * w 1]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp; ring }
  let E2 : ℂ →L[ℂ] (Fin 3 → ℂ) := LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ ![0, 0, cinv * z]
      map_add' := fun a b ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp; ring }
  let A : ℝ → (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) :=
    fun x ↦ M0 + (V_ext x : ℂ) • MV + (L_ext x : ℂ) • ML_op
  let g_inhom : ℝ → Fin 3 → ℂ := fun x ↦ E2 (r_ext x)
  have hAc : Continuous A := (continuous_const.add
    ((Complex.continuous_ofReal.comp hVc).smul continuous_const)).add
      ((Complex.continuous_ofReal.comp hLc).smul continuous_const)
  have hgc : Continuous g_inhom := E2.continuous.comp hrc
  have hsol_extract : ∀ (g : ℝ → Fin 3 → ℂ) (hg : Continuous g)
      (hg01 : ∀ x, g x 0 = 0 ∧ g x 1 = 0) (w₀ : Fin 3 → ℂ),
      ∃ U : ℝ → ℂ, ContDiffOn ℝ 3 U (Ioo (-1) 2) ∧ U 0 = w₀ 0 ∧ deriv U 0 = w₀ 1 ∧
        iteratedDeriv 2 U 0 = w₀ 2 ∧ ∀ x ∈ Icc (0 : ℝ) 1,
          Complex.I * U x + (τ : ℂ) * (Complex.I * (χ : ℂ) * iteratedDeriv 3 U x +
            (γs : ℂ) * iteratedDeriv 2 U x + Complex.I * (Ls x : ℂ) * deriv U x -
            (Vs x : ℂ) * U x) = (Complex.I * ((τ * χ : ℝ) : ℂ)) * g x 2 := by
    intro g hg hg01 w₀
    obtain ⟨W, hW0, hWd⟩ := exists_two_sided_linear_ode A g hAc hg w₀
    let U : ℝ → ℂ := fun x ↦ W x 0
    have hW_cont : ContinuousOn W (Ioo (-1) 2) := fun x hx ↦
      (hWd x hx).continuousAt.continuousWithinAt
    have hproj : ∀ (i : Fin 3) (x : ℝ), x ∈ Ioo (-1 : ℝ) 2 →
        HasDerivAt (fun y ↦ W y i) ((A x (W x) + g x) i) x := fun i x hx ↦ by
      simpa [Function.comp_def] using
        (((ContinuousLinearMap.proj (R := ℂ) (ι := Fin 3) (φ := fun _ ↦ ℂ) i).restrictScalars
          ℝ).hasFDerivAt (x := W x)).comp_hasDerivAt x (hWd x hx)
    have h0_eq : ∀ x ∈ Ioo (-1 : ℝ) 2, (A x (W x) + g x) 0 = W x 1 := fun x _ ↦ by
      simp [A, M0, MV, ML_op, mkCLM, (hg01 x).1]
    have h1_eq : ∀ x ∈ Ioo (-1 : ℝ) 2, (A x (W x) + g x) 1 = W x 2 := fun x _ ↦ by
      simp [A, M0, MV, ML_op, mkCLM, (hg01 x).2]
    have hdU : ∀ x ∈ Ioo (-1 : ℝ) 2, HasDerivAt U (W x 1) x := fun x hx ↦
      (hproj 0 x hx).congr_deriv (h0_eq x hx)
    have hd1 : ∀ x ∈ Ioo (-1 : ℝ) 2, deriv U x = W x 1 := fun x hx ↦ (hdU x hx).deriv
    have hdU' : ∀ x ∈ Ioo (-1 : ℝ) 2, HasDerivAt (deriv U) (W x 2) x := fun x hx ↦ by
      have hev : deriv U =ᶠ[𝓝 x] fun y ↦ W y 1 :=
        Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) hd1
      exact ((hproj 1 x hx).congr_deriv (h1_eq x hx)).congr_of_eventuallyEq hev
    have hd2 : ∀ x ∈ Ioo (-1 : ℝ) 2, iteratedDeriv 2 U x = W x 2 := fun x hx ↦ by
      rw [congrFun (iteratedDeriv_succ (n := 1)) x, iteratedDeriv_one]
      exact (hdU' x hx).deriv
    have hdU'' : ∀ x ∈ Ioo (-1 : ℝ) 2,
        HasDerivAt (iteratedDeriv 2 U) ((A x (W x) + g x) 2) x := fun x hx ↦ by
      have hev : iteratedDeriv 2 U =ᶠ[𝓝 x] fun y ↦ W y 2 :=
        Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) hd2
      exact (hproj 2 x hx).congr_of_eventuallyEq hev
    have hd3 : ∀ x ∈ Ioo (-1 : ℝ) 2, iteratedDeriv 3 U x = (A x (W x) + g x) 2 := fun x hx ↦ by
      rw [congrFun (iteratedDeriv_succ (n := 2)) x]
      exact (hdU'' x hx).deriv
    have hcont3 : ContinuousOn (iteratedDeriv 3 U) (Ioo (-1) 2) := by
      have hA_cont : ContinuousOn (fun x ↦ (A x (W x) + g x) 2) (Ioo (-1) 2) :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 2).continuous.comp_continuousOn
          ((hAc.continuousOn.clm_apply hW_cont).add hg.continuousOn)
      exact hA_cont.congr hd3
    have hc2_d2 : ContDiffOn ℝ 1 (iteratedDeriv 2 U) (Ioo (-1) 2) := by
      rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨fun x hx ↦ (hdU'' x hx).differentiableAt.differentiableWithinAt,
        by simp, contDiffOn_zero.2 (hcont3.congr fun x _ ↦
          (congrFun (iteratedDeriv_succ (n := 2)) x).symm)⟩
    have hc1_d1 : ContDiffOn ℝ 2 (deriv U) (Ioo (-1) 2) := by
      rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨fun x hx ↦ (hdU' x hx).differentiableAt.differentiableWithinAt,
        by simp, hc2_d2.congr fun x _ ↦ by
          rw [congrFun (iteratedDeriv_succ (n := 1)) x, iteratedDeriv_one]⟩
    have hc3_U : ContDiffOn ℝ 3 U (Ioo (-1) 2) := by
      rw [show (3 : WithTop ℕ∞) = 2 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      exact ⟨fun x hx ↦ (hdU x hx).differentiableAt.differentiableWithinAt, by simp, hc1_d1⟩
    have h0_mem : (0 : ℝ) ∈ Ioo (-1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
    refine ⟨U, hc3_U, by simp [U, hW0], by rw [hd1 0 h0_mem, hW0],
      by rw [hd2 0 h0_mem, hW0], fun x hx ↦ ?_⟩
    have hx_Ioo : x ∈ Ioo (-1 : ℝ) 2 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hL_at : L_ext x = Ls x := by simp [L_ext, clamp, Set.projIcc_of_mem zero_le_one hx]
    have hV_at : V_ext x = Vs x := by simp [V_ext, clamp, Set.projIcc_of_mem zero_le_one hx]
    have hA2 : (A x (W x) + g x) 2 =
        (-cinv * Complex.I * W x 0 - cinv * ((τ * γs : ℝ) : ℂ) * W x 2) +
          (V_ext x : ℂ) * (cinv * (τ : ℂ) * W x 0) +
          (L_ext x : ℂ) * (-cinv * Complex.I * (τ : ℂ) * W x 1) + g x 2 := rfl
    have h3x : iteratedDeriv 3 U x =
        (-cinv * Complex.I * U x - cinv * ((τ * γs : ℝ) : ℂ) * iteratedDeriv 2 U x) +
          (Vs x : ℂ) * (cinv * (τ : ℂ) * U x) +
          (Ls x : ℂ) * (-cinv * Complex.I * (τ : ℂ) * deriv U x) + g x 2 := by
      rw [hd3 x hx_Ioo, hA2, hL_at, hV_at, ← hd1 x hx_Ioo, ← hd2 x hx_Ioo]
    have hτγ : ((τ * γs : ℝ) : ℂ) = (τ : ℂ) * (γs : ℂ) := Complex.ofReal_mul τ γs
    have hτχ : ((τ * χ : ℝ) : ℂ) = (τ : ℂ) * (χ : ℂ) := Complex.ofReal_mul τ χ
    have hmul := congrArg (Complex.I * ((τ * χ : ℝ) : ℂ) * ·) h3x
    rw [mul_add, mul_add, mul_add] at hmul
    rw [hτχ] at hmul ⊢
    have hsimp : Complex.I * ((τ * χ : ℝ) : ℂ) *
          (-cinv * Complex.I * U x - cinv * ((τ * γs : ℝ) : ℂ) * iteratedDeriv 2 U x) =
          -Complex.I * U x - (τ : ℂ) * ((γs : ℂ) * iteratedDeriv 2 U x) ∧
        Complex.I * ((τ * χ : ℝ) : ℂ) * ((Vs x : ℂ) * (cinv * (τ : ℂ) * U x)) =
          (τ : ℂ) * ((Vs x : ℂ) * U x) ∧
        Complex.I * ((τ * χ : ℝ) : ℂ) *
            ((Ls x : ℂ) * (-cinv * Complex.I * (τ : ℂ) * deriv U x)) =
          -(τ : ℂ) * (Complex.I * (Ls x : ℂ) * deriv U x) := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hτγ]
        linear_combination (-Complex.I * U x -
          (τ : ℂ) * (γs : ℂ) * iteratedDeriv 2 U x) * hcinv_mul
      · linear_combination ((τ : ℂ) * (Vs x : ℂ) * U x) * hcinv_mul
      · linear_combination (-Complex.I * (τ : ℂ) * (Ls x : ℂ) * deriv U x) * hcinv_mul
    rw [hτχ] at hsimp
    linear_combination hmul + hsimp.1 + hsimp.2.1 + hsimp.2.2
  obtain ⟨Up, hUp_c, hUp0, _, _, hUp_eq⟩ := hsol_extract g_inhom hgc
    (fun x ↦ by simp [g_inhom, E2]) ![0, 0, 0]
  obtain ⟨Uh1, hUh1_c, hUh1_0, hUh1_1, hUh1_2, hUh1_eq⟩ := hsol_extract 0 continuous_zero
    (fun _ ↦ ⟨rfl, rfl⟩) ![0, 1, 0]
  obtain ⟨Uh2, hUh2_c, hUh2_0, hUh2_1, hUh2_2, hUh2_eq⟩ := hsol_extract 0 continuous_zero
    (fun _ ↦ ⟨rfl, rfl⟩) ![0, 0, 1]
  let S : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) :=
    { toFun := fun ab ↦ (ab.1 * Uh1 1 + ab.2 * Uh2 1,
        ab.1 * deriv Uh1 1 + ab.2 * deriv Uh2 1)
      map_add' := fun u v ↦ by ext <;> simp <;> ring
      map_smul' := fun c u ↦ by ext <;> simp <;> ring }
  have hlin_comb : ∀ (f₀ f₁ f₂ : ℝ → ℂ) (c₀ c₁ c₂ : ℂ),
      ContDiffOn ℝ 3 f₀ (Ioo (-1) 2) → ContDiffOn ℝ 3 f₁ (Ioo (-1) 2) →
      ContDiffOn ℝ 3 f₂ (Ioo (-1) 2) →
      let F := fun x ↦ c₀ * f₀ x + c₁ * f₁ x + c₂ * f₂ x
      ContDiffOn ℝ 3 F (Ioo (-1) 2) ∧
        (∀ x ∈ Icc (0 : ℝ) 1,
          deriv F x = c₀ * deriv f₀ x + c₁ * deriv f₁ x + c₂ * deriv f₂ x ∧
          iteratedDeriv 2 F x = c₀ * iteratedDeriv 2 f₀ x +
            c₁ * iteratedDeriv 2 f₁ x + c₂ * iteratedDeriv 2 f₂ x ∧
          iteratedDeriv 3 F x = c₀ * iteratedDeriv 3 f₀ x +
            c₁ * iteratedDeriv 3 f₁ x + c₂ * iteratedDeriv 3 f₂ x) := by
    intro f₀ f₁ f₂ c₀ c₁ c₂ hf₀ hf₁ hf₂ F
    have hFc : ContDiffOn ℝ 3 F (Ioo (-1) 2) :=
      ((contDiffOn_const.mul hf₀).add (contDiffOn_const.mul hf₁)).add (contDiffOn_const.mul hf₂)
    refine ⟨hFc, fun x hx ↦ ?_⟩
    have hx' : x ∈ Ioo (-1 : ℝ) 2 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hr0 := c3_reg_of_contDiffOn_Ioo hf₀
    have hr1 := c3_reg_of_contDiffOn_Ioo hf₁
    have hr2 := c3_reg_of_contDiffOn_Ioo hf₂
    have hev1 : ∀ y ∈ Ioo (-1 : ℝ) 2,
        deriv F y = c₀ * deriv f₀ y + c₁ * deriv f₁ y + c₂ * deriv f₂ y := fun y hy ↦ by
      have hn := isOpen_Ioo.mem_nhds hy
      have d0 := ((hf₀.contDiffAt hn).differentiableAt (by norm_num)).hasDerivAt
      have d1 := ((hf₁.contDiffAt hn).differentiableAt (by norm_num)).hasDerivAt
      have d2 := ((hf₂.contDiffAt hn).differentiableAt (by norm_num)).hasDerivAt
      exact (((d0.const_mul c₀).add (d1.const_mul c₁)).add (d2.const_mul c₂)).deriv
    have hev2 : ∀ y ∈ Ioo (-1 : ℝ) 2, iteratedDeriv 2 F y =
        c₀ * iteratedDeriv 2 f₀ y + c₁ * iteratedDeriv 2 f₁ y + c₂ * iteratedDeriv 2 f₂ y :=
      fun y hy ↦ by
        have hn := isOpen_Ioo.mem_nhds hy
        have d0 := ((hf₀.deriv_of_isOpen isOpen_Ioo (by norm_num)).contDiffAt hn).differentiableAt
          two_ne_zero |>.hasDerivAt
        have d1 := ((hf₁.deriv_of_isOpen isOpen_Ioo (by norm_num)).contDiffAt hn).differentiableAt
          two_ne_zero |>.hasDerivAt
        have d2 := ((hf₂.deriv_of_isOpen isOpen_Ioo (by norm_num)).contDiffAt hn).differentiableAt
          two_ne_zero |>.hasDerivAt
        have hderiv : deriv (fun z ↦ c₀ * deriv f₀ z + c₁ * deriv f₁ z + c₂ * deriv f₂ z) y =
            c₀ * deriv (deriv f₀) y + c₁ * deriv (deriv f₁) y + c₂ * deriv (deriv f₂) y :=
          (((d0.const_mul c₀).add (d1.const_mul c₁)).add (d2.const_mul c₂)).deriv
        have hf_ev : deriv F =ᶠ[𝓝 y] fun z ↦ c₀ * deriv f₀ z + c₁ * deriv f₁ z + c₂ * deriv f₂ z :=
          Filter.mem_of_superset hn hev1
        have h2_eq : ∀ g : ℝ → ℂ, iteratedDeriv 2 g y = deriv (deriv g) y := fun g ↦ by
          rw [congrFun (iteratedDeriv_succ (n := 1)) y, iteratedDeriv_one]
        rw [h2_eq F, h2_eq f₀, h2_eq f₁, h2_eq f₂, hf_ev.deriv_eq]
        exact hderiv
    refine ⟨hev1 x hx', hev2 x hx', ?_⟩
    have hn := isOpen_Ioo.mem_nhds hx'
    have d0 : HasDerivAt (iteratedDeriv 2 f₀) (iteratedDeriv 3 f₀ x) x := (hr0.2.2.2.2 x hx).2.2
    have d1 : HasDerivAt (iteratedDeriv 2 f₁) (iteratedDeriv 3 f₁ x) x := (hr1.2.2.2.2 x hx).2.2
    have d2 : HasDerivAt (iteratedDeriv 2 f₂) (iteratedDeriv 3 f₂ x) x := (hr2.2.2.2.2 x hx).2.2
    have hderiv : deriv (fun z ↦ c₀ * iteratedDeriv 2 f₀ z + c₁ * iteratedDeriv 2 f₁ z +
          c₂ * iteratedDeriv 2 f₂ z) x =
        c₀ * iteratedDeriv 3 f₀ x + c₁ * iteratedDeriv 3 f₁ x + c₂ * iteratedDeriv 3 f₂ x :=
      (((d0.const_mul c₀).add (d1.const_mul c₁)).add (d2.const_mul c₂)).deriv
    have hf_ev : iteratedDeriv 2 F =ᶠ[𝓝 x]
        fun z ↦ c₀ * iteratedDeriv 2 f₀ z + c₁ * iteratedDeriv 2 f₁ z + c₂ * iteratedDeriv 2 f₂ z :=
      Filter.mem_of_superset hn hev2
    rw [congrFun (iteratedDeriv_succ (n := 2)) x, hf_ev.deriv_eq]
    exact hderiv
  have hS_inj : Function.Injective S := by
    rw [injective_iff_map_eq_zero]
    intro ⟨a, b⟩ hab
    have ha1 : a * Uh1 1 + b * Uh2 1 = 0 := congrArg Prod.fst hab
    have hb1 : a * deriv Uh1 1 + b * deriv Uh2 1 = 0 := congrArg Prod.snd hab
    let Uh : ℝ → ℂ := fun x ↦ 0 * Up x + a * Uh1 x + b * Uh2 x
    obtain ⟨hUh_c, hUh_d⟩ := hlin_comb Up Uh1 Uh2 0 a b hUp_c hUh1_c hUh2_c
    have hUh_reg := c3_reg_of_contDiffOn_Ioo hUh_c
    have hUh_sol : IsRotheStepSol χ τ γs Ls Vs 0 Uh := by
      refine ⟨hUh_reg.1, hUh_reg.2.1, hUh_reg.2.2.1, hUh_reg.2.2.2.1, hUh_reg.2.2.2.2, ?_, ?_, ?_,
        fun x hx ↦ ?_⟩
      · simp [Uh, hUh1_0, hUh2_0]
      · simpa [Uh] using ha1
      · rw [(hUh_d 1 (right_mem_Icc.2 zero_le_one)).1]; simpa using hb1
      · obtain ⟨hd1, hd2, hd3⟩ := hUh_d x hx
        have h1 := hUh1_eq x hx; have h2 := hUh2_eq x hx
        simp only [Pi.zero_apply, mul_zero] at h1 h2
        dsimp [Uh]; rw [hd1, hd2, hd3]
        linear_combination a * h1 + b * h2
    have hUh_zero : ∀ x ∈ Icc (0 : ℝ) 1, Uh x = 0 := fun x hx ↦
      rotheStep_eq_zero_of_rhs_zero hχ hτ.le hL_cont hV_cont hLs hsmall hUh_sol hx
    have hUh_d1 : ∀ x ∈ Ioo (0 : ℝ) 1, deriv Uh x = 0 := fun x hx ↦
      ((hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq
        (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) fun y hy ↦
          hUh_zero y (Ioo_subset_Icc_self hy))).deriv
    have hUh_d2 : ∀ x ∈ Ioo (0 : ℝ) 1, iteratedDeriv 2 Uh x = 0 := fun x hx ↦ by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
      exact ((hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq
        (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) hUh_d1)).deriv
    have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have hcl : Icc (0 : ℝ) 1 ⊆ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]
    have hderiv0 : deriv Uh 0 = 0 :=
      EqOn.of_subset_closure hUh_d1 hUh_reg.2.1 continuousOn_const Ioo_subset_Icc_self hcl h0_mem
    have hdderiv0 : iteratedDeriv 2 Uh 0 = 0 :=
      EqOn.of_subset_closure hUh_d2 hUh_reg.2.2.1 continuousOn_const Ioo_subset_Icc_self hcl h0_mem
    obtain ⟨hU10, hU20, _⟩ := hUh_d 0 h0_mem
    have ha0 : a = 0 := by
      rw [hU10, hUh1_1, hUh2_1] at hderiv0; simpa using hderiv0
    have hb0 : b = 0 := by
      rw [hU20, hUh1_2, hUh2_2] at hdderiv0; simpa using hdderiv0
    exact Prod.ext ha0 hb0
  obtain ⟨⟨a, b⟩, hab⟩ := LinearMap.surjective_of_injective hS_inj (-Up 1, -deriv Up 1)
  have ha1 : a * Uh1 1 + b * Uh2 1 = -Up 1 := congrArg Prod.fst hab
  have hb1 : a * deriv Uh1 1 + b * deriv Uh2 1 = -deriv Up 1 := congrArg Prod.snd hab
  let U : ℝ → ℂ := fun x ↦ 1 * Up x + a * Uh1 x + b * Uh2 x
  obtain ⟨hU_c, hU_d⟩ := hlin_comb Up Uh1 Uh2 1 a b hUp_c hUh1_c hUh2_c
  have hU_reg := c3_reg_of_contDiffOn_Ioo hU_c
  have hU_sol : IsRotheStepSol χ τ γs Ls Vs rhs U := by
    refine ⟨hU_reg.1, hU_reg.2.1, hU_reg.2.2.1, hU_reg.2.2.2.1, hU_reg.2.2.2.2, ?_, ?_, ?_,
      fun x hx ↦ ?_⟩
    · simp [U, hUp0, hUh1_0, hUh2_0]
    · dsimp [U]; linear_combination ha1
    · rw [(hU_d 1 (right_mem_Icc.2 zero_le_one)).1]; linear_combination hb1
    · obtain ⟨hd1, hd2, hd3⟩ := hU_d x hx
      have hp := hUp_eq x hx; have h1 := hUh1_eq x hx; have h2 := hUh2_eq x hx
      simp only [Pi.zero_apply, mul_zero] at h1 h2
      have hr : (Complex.I * ((τ * χ : ℝ) : ℂ)) * g_inhom x 2 = rhs x := by
        simp only [g_inhom, E2, r_ext, clamp, Set.projIcc_of_mem zero_le_one hx]
        change (Complex.I * ((τ * χ : ℝ) : ℂ)) * (cinv * rhs x) = rhs x
        linear_combination (rhs x) * hcinv_mul
      rw [hr] at hp
      dsimp [U]; rw [hd1, hd2, hd3]; linear_combination hp + a * h1 + b * h2
  exact ⟨U, hU_sol, hU_c, fun V hV x hx ↦ rotheStep_unique_on_Icc hχ hτ.le hL_cont hV_cont
    hLs hsmall hU_sol hV hx⟩

end RotheBVP

section EllipticBootstrap

private lemma integral_norm_mul_le_sqrt (f g : ℝ → ℂ) (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) :
    (∫ x in (0 : ℝ)..1, ‖f x‖ * ‖g x‖) ≤ √(l2SqNorm f) * √(l2SqNorm g) := by
  let a := √(l2SqNorm f); let b := √(l2SqNorm g)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _; have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = l2SqNorm f := Real.sq_sqrt (l2SqNorm_nonneg f)
  have hb2 : b ^ 2 = l2SqNorm g := Real.sq_sqrt (l2SqNorm_nonneg g)
  rcases eq_or_lt_of_le ha0 with ha_z | ha_pos
  · have hfz : l2SqNorm f = 0 := by rw [← ha2, ← ha_z]; norm_num
    have h0 : ∀ x ∈ Icc (0 : ℝ) 1, ‖f x‖ * ‖g x‖ = 0 := fun x hx ↦ by
      rw [eq_zero_on_Icc_of_l2SqNorm_eq_zero hf hfz hx, norm_zero, zero_mul]
    rw [intervalIntegral.integral_congr fun x hx ↦ h0 x (by rwa [uIcc_of_le zero_le_one] at hx),
      intervalIntegral.integral_zero]; positivity
  rcases eq_or_lt_of_le hb0 with hb_z | hb_pos
  · have hgz : l2SqNorm g = 0 := by rw [← hb2, ← hb_z]; norm_num
    have h0 : ∀ x ∈ Icc (0 : ℝ) 1, ‖f x‖ * ‖g x‖ = 0 := fun x hx ↦ by
      rw [eq_zero_on_Icc_of_l2SqNorm_eq_zero hg hgz hx, norm_zero, mul_zero]
    rw [intervalIntegral.integral_congr fun x hx ↦ h0 x (by rwa [uIcc_of_le zero_le_one] at hx),
      intervalIntegral.integral_zero]; positivity
  have hf2 : IntervalIntegrable (fun x ↦ ‖f x‖ ^ 2) volume 0 1 :=
    (hf.norm.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hg2 : IntervalIntegrable (fun x ↦ ‖g x‖ ^ 2) volume 0 1 :=
    (hg.norm.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hfg : IntervalIntegrable (fun x ↦ ‖f x‖ * ‖g x‖) volume 0 1 :=
    (hf.norm.mul hg.norm).intervalIntegrable_of_Icc zero_le_one
  have hnn : 0 ≤ ∫ x in (0 : ℝ)..1,
      (b ^ 2 * ‖f x‖ ^ 2 + a ^ 2 * ‖g x‖ ^ 2 - 2 * a * b * (‖f x‖ * ‖g x‖)) :=
    intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ by
      have hsq : 0 ≤ (b * ‖f x‖ - a * ‖g x‖) ^ 2 := sq_nonneg _; linarith
  rw [intervalIntegral.integral_sub ((hf2.const_mul _).add (hg2.const_mul _))
    (hfg.const_mul _), intervalIntegral.integral_add (hf2.const_mul _) (hg2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, ← l2SqNorm_apply f, ← l2SqNorm_apply g,
    ← ha2, ← hb2] at hnn
  have hmul : 2 * a * b * (∫ x in (0 : ℝ)..1, ‖f x‖ * ‖g x‖) ≤ (2 * a * b) * (a * b) := by
    linarith
  exact le_of_mul_le_mul_left hmul (by positivity)

theorem norm_sq_le_two_mul_l2_deriv {f : ℝ → ℂ} (hf0 : ContinuousOn f (Icc 0 1))
    (hf1 : ContinuousOn (deriv f) (Icc 0 1))
    (hfd : ∀ x ∈ Ioo 0 1, HasDerivAt f (deriv f x) x)
    (hbc : f 0 = 0 ∨ f 1 = 0) {x : ℝ} (hx : x ∈ Icc 0 1) :
    ‖f x‖ ^ 2 ≤ 2 * √(l2SqNorm f) * √(l2SqNorm (deriv f)) := by
  have hint : IntervalIntegrable (fun y ↦ 2 * (deriv f y * star (f y)).re) volume 0 1 :=
    (continuousOn_const.mul (Complex.reCLM.continuous.comp_continuousOn
      (hf1.mul hf0.star))).intervalIntegrable_of_Icc zero_le_one
  have hint_abs : IntervalIntegrable (fun y ↦ 2 * (‖deriv f y‖ * ‖f y‖)) volume 0 1 :=
    (continuousOn_const.mul (hf1.norm.mul hf0.norm)).intervalIntegrable_of_Icc zero_le_one
  have hfd_norm : ∀ y ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun z ↦ ‖f z‖ ^ 2) (2 * (deriv f y * star (f y)).re) y := fun y hy ↦
    hasDerivAt_norm_sq_c (hfd y hy)
  have hle_pt : ∀ y ∈ Icc (0 : ℝ) 1, 2 * (deriv f y * star (f y)).re ≤ 2 * (‖deriv f y‖ * ‖f y‖) :=
    fun y _ ↦ mul_le_mul_of_nonneg_left
      (by simpa [norm_star] using (Complex.re_le_norm (deriv f y * star (f y)))) (by norm_num)
  have hcs := integral_norm_mul_le_sqrt (deriv f) f hf1 hf0
  have hbound : (∫ y in (0 : ℝ)..1, 2 * (‖deriv f y‖ * ‖f y‖)) ≤
      2 * √(l2SqNorm f) * √(l2SqNorm (deriv f)) := by
    rw [intervalIntegral.integral_const_mul]; nlinarith
  have h0x_sub : uIcc 0 x ⊆ uIcc 0 1 := uIcc_subset_uIcc (left_mem_uIcc)
    (by rw [uIcc_of_le zero_le_one]; exact hx)
  have hx1_sub : uIcc x 1 ⊆ uIcc 0 1 := uIcc_subset_uIcc
    (by rw [uIcc_of_le zero_le_one]; exact hx) right_mem_uIcc
  rcases hbc with hz0 | hz1
  · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
      ((hf0.norm.pow 2).mono (Icc_subset_Icc_right hx.2))
      (fun y hy ↦ hfd_norm y ⟨hy.1, lt_of_lt_of_le hy.2 hx.2⟩) (hint.mono_set h0x_sub)
    simp only [Pi.pow_apply, hz0, norm_zero, zero_pow two_ne_zero, sub_zero] at hftc
    have h1 := intervalIntegral.integral_mono_on hx.1 (hint.mono_set h0x_sub)
      (hint_abs.mono_set h0x_sub) fun y hy ↦ hle_pt y ⟨hy.1, hy.2.trans hx.2⟩
    have h2 := intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
      (Filter.Eventually.of_forall fun _ ↦
        mul_nonneg (by norm_num) (mul_nonneg (norm_nonneg _) (norm_nonneg _))) hint_abs
    linarith
  · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2
      ((hf0.norm.pow 2).mono (Icc_subset_Icc_left hx.1))
      (fun y hy ↦ hfd_norm y ⟨lt_of_le_of_lt hx.1 hy.1, hy.2⟩) (hint.mono_set hx1_sub)
    simp only [Pi.pow_apply, hz1, norm_zero, zero_pow two_ne_zero, zero_sub] at hftc
    have hneg_le' : ∀ y ∈ Icc (0 : ℝ) 1,
        -(2 * (deriv f y * star (f y)).re) ≤ 2 * (‖deriv f y‖ * ‖f y‖) := fun y _ ↦ by
      have h1 := Complex.abs_re_le_norm (deriv f y * star (f y))
      rw [norm_mul, norm_star] at h1
      linarith [neg_le_abs (deriv f y * star (f y)).re]
    have h1 := intervalIntegral.integral_mono_on hx.2 (hint.neg.mono_set hx1_sub)
      (hint_abs.mono_set hx1_sub) fun y hy ↦ hneg_le' y ⟨hx.1.trans hy.1, hy.2⟩
    simp only [Pi.neg_apply, intervalIntegral.integral_neg] at h1
    have h2 := intervalIntegral.integral_mono_interval hx.1 hx.2 le_rfl
      (Filter.Eventually.of_forall fun _ ↦
        mul_nonneg (by norm_num) (mul_nonneg (norm_nonneg _) (norm_nonneg _))) hint_abs
    linarith

theorem norm_sq_le_l2_add_l2_deriv {f : ℝ → ℂ} (hf0 : ContinuousOn f (Icc 0 1))
    (hf1 : ContinuousOn (deriv f) (Icc 0 1))
    (hfd : ∀ x ∈ Ioo 0 1, HasDerivAt f (deriv f x) x)
    (hbc : f 0 = 0 ∨ f 1 = 0) {x : ℝ} (hx : x ∈ Icc 0 1) :
    ‖f x‖ ^ 2 ≤ l2SqNorm f + l2SqNorm (deriv f) := by
  have hsq : 2 * √(l2SqNorm f) * √(l2SqNorm (deriv f)) ≤ l2SqNorm f + l2SqNorm (deriv f) := by
    have := sq_nonneg (√(l2SqNorm f) - √(l2SqNorm (deriv f)))
    rw [sub_sq, Real.sq_sqrt (l2SqNorm_nonneg f), Real.sq_sqrt (l2SqNorm_nonneg (deriv f))] at this
    linarith
  exact (norm_sq_le_two_mul_l2_deriv hf0 hf1 hfd hbc hx).trans hsq

theorem l2SqNorm_le_l2SqNorm_deriv {f : ℝ → ℂ} (hf0 : ContinuousOn f (Icc 0 1))
    (hf1 : ContinuousOn (deriv f) (Icc 0 1))
    (hfd : ∀ x ∈ Ioo 0 1, HasDerivAt f (deriv f x) x)
    (hbc : f 0 = 0 ∨ f 1 = 0) : l2SqNorm f ≤ l2SqNorm (deriv f) := by
  have hint : IntervalIntegrable (deriv f) volume 0 1 := hf1.intervalIntegrable_of_Icc zero_le_one
  have hcs := integral_norm_mul_le_sqrt (fun _ ↦ (1 : ℂ)) (deriv f) continuousOn_const hf1
  have hone : l2SqNorm (fun _ : ℝ ↦ (1 : ℂ)) = 1 := by simp [l2SqNorm_apply]
  have hint_n : IntervalIntegrable (fun y ↦ ‖deriv f y‖) volume 0 1 :=
    hf1.norm.intervalIntegrable_of_Icc zero_le_one
  have hpt : ∀ x ∈ Icc (0 : ℝ) 1, ‖f x‖ ^ 2 ≤ l2SqNorm (deriv f) := fun x hx ↦ by
    have h0x_sub : uIcc 0 x ⊆ uIcc 0 1 := uIcc_subset_uIcc left_mem_uIcc
      (by rw [uIcc_of_le zero_le_one]; exact hx)
    have hx1_sub : uIcc x 1 ⊆ uIcc 0 1 := uIcc_subset_uIcc
      (by rw [uIcc_of_le zero_le_one]; exact hx) right_mem_uIcc
    have hnorm : ‖f x‖ ≤ ∫ y in (0 : ℝ)..1, ‖deriv f y‖ := by
      rcases hbc with hz0 | hz1
      · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
          (hf0.mono (Icc_subset_Icc_right hx.2))
          (fun y hy ↦ hfd y ⟨hy.1, lt_of_lt_of_le hy.2 hx.2⟩) (hint.mono_set h0x_sub)
        rw [hz0, sub_zero] at hftc
        calc ‖f x‖ = ‖∫ y in (0 : ℝ)..x, deriv f y‖ := by rw [hftc]
          _ ≤ ∫ y in (0 : ℝ)..x, ‖deriv f y‖ :=
            intervalIntegral.norm_integral_le_of_norm_le hx.1
              (Filter.Eventually.of_forall fun _ _ ↦ le_rfl) (hint_n.mono_set h0x_sub)
          _ ≤ ∫ y in (0 : ℝ)..1, ‖deriv f y‖ :=
            intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
              (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hint_n
      · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2
          (hf0.mono (Icc_subset_Icc_left hx.1))
          (fun y hy ↦ hfd y ⟨lt_of_le_of_lt hx.1 hy.1, hy.2⟩) (hint.mono_set hx1_sub)
        rw [hz1, zero_sub] at hftc
        calc ‖f x‖ = ‖∫ y in x..1, deriv f y‖ := by rw [hftc, norm_neg]
          _ ≤ ∫ y in x..1, ‖deriv f y‖ :=
            intervalIntegral.norm_integral_le_of_norm_le hx.2
              (Filter.Eventually.of_forall fun _ _ ↦ le_rfl) (hint_n.mono_set hx1_sub)
          _ ≤ ∫ y in (0 : ℝ)..1, ‖deriv f y‖ :=
            intervalIntegral.integral_mono_interval hx.1 hx.2 le_rfl
              (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hint_n
    have hcs' : (∫ y in (0 : ℝ)..1, ‖deriv f y‖) ≤ √(l2SqNorm (deriv f)) := by
      simpa [hone] using hcs
    have hsq := pow_le_pow_left₀ (norm_nonneg (f x)) (hnorm.trans hcs') 2
    rwa [Real.sq_sqrt (l2SqNorm_nonneg (deriv f))] at hsq
  calc l2SqNorm f = ∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2 := l2SqNorm_apply f
    _ ≤ ∫ _ in (0 : ℝ)..1, l2SqNorm (deriv f) :=
      intervalIntegral.integral_mono_on zero_le_one ((hf0.norm.pow 2).intervalIntegrable_of_Icc
        zero_le_one) intervalIntegrable_const hpt
    _ = l2SqNorm (deriv f) := by simp

/-- Explicit elliptic bootstrap constant for `‖U''‖_{L∞}`, `‖U''‖_{L²}`, and `‖U'''‖_{L²}`. -/
noncomputable def h3BootstrapConst (χ Mγ : ℝ) : ℝ :=
  let δ := min 1 (1 / (Mγ / χ + 1))
  let c2 := 2 * (240 / δ ^ 3) ^ 2 + 2 * (3 / χ) ^ 2
  c2 + (2 / χ ^ 2 + 2 * Mγ ^ 2 / χ ^ 2 * c2)
theorem h3BootstrapConst_def (χ Mγ : ℝ) : h3BootstrapConst χ Mγ =
    let δ := min 1 (1 / (Mγ / χ + 1))
    let c2 := 2 * (240 / δ ^ 3) ^ 2 + 2 * (3 / χ) ^ 2
    c2 + (2 / χ ^ 2 + 2 * Mγ ^ 2 / χ ^ 2 * c2) := by rfl

theorem h3BootstrapConst_pos {χ Mγ : ℝ} (hχ : 0 < χ) (hMγ : 0 ≤ Mγ) :
    0 < h3BootstrapConst χ Mγ := by
  rw [h3BootstrapConst_def]; positivity

theorem h3_bootstrap_of_dispersive_op {χ Mγ γs : ℝ} {U : ℝ → ℂ}
    (hχ : 0 < χ) (hγ : |γs| ≤ Mγ)
    (hU0 : ContinuousOn U (Icc 0 1)) (hU1 : ContinuousOn (deriv U) (Icc 0 1))
    (hU2 : ContinuousOn (iteratedDeriv 2 U) (Icc 0 1))
    (hU3 : ContinuousOn (iteratedDeriv 3 U) (Icc 0 1))
    (hUd : ∀ x ∈ Ioo 0 1, HasDerivAt U (deriv U x) x ∧
      HasDerivAt (deriv U) (iteratedDeriv 2 U x) x ∧
      HasDerivAt (iteratedDeriv 2 U) (iteratedDeriv 3 U x) x) :
    let H := fun x ↦ Complex.I * (χ : ℂ) * iteratedDeriv 3 U x + (γs : ℂ) * iteratedDeriv 2 U x
    (∀ x ∈ Icc 0 1, ‖iteratedDeriv 2 U x‖ ^ 2 ≤ h3BootstrapConst χ Mγ * (l2SqNorm U + l2SqNorm H)) ∧
      l2SqNorm (iteratedDeriv 2 U) ≤ h3BootstrapConst χ Mγ * (l2SqNorm U + l2SqNorm H) ∧
      l2SqNorm (iteratedDeriv 3 U) ≤ h3BootstrapConst χ Mγ * (l2SqNorm U + l2SqNorm H) := by
  intro H
  have hMγ0 : 0 ≤ Mγ := (abs_nonneg γs).trans hγ
  let δ := min (1 : ℝ) (1 / (Mγ / χ + 1))
  have hδ0 : 0 < δ := lt_min zero_lt_one (div_pos zero_lt_one (by positivity))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ_mul : (|γs| / χ) * δ ≤ 1 := by
    have h1 : δ ≤ 1 / (Mγ / χ + 1) := min_le_right _ _
    have h2 : Mγ / χ ≤ Mγ / χ + 1 := by linarith
    have h3 : (|γs| / χ) * δ ≤ (Mγ / χ + 1) * (1 / (Mγ / χ + 1)) :=
      mul_le_mul ((div_le_div_iff_of_pos_right hχ).2 hγ |>.trans h2) h1 hδ0.le (by positivity)
    rwa [mul_one_div_cancel (by positivity)] at h3
  have hHc : ContinuousOn H (Icc 0 1) :=
    (continuousOn_const.mul hU3).add (continuousOn_const.mul hU2)
  let μ : ℝ := γs / χ
  let Z : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * (μ : ℂ) * (x : ℂ)) * iteratedDeriv 2 U x
  let Z' : ℝ → ℂ := fun x ↦
    Complex.exp (-Complex.I * (μ : ℂ) * (x : ℂ)) * ((-Complex.I / (χ : ℂ)) * H x)
  have hZc : ContinuousOn Z (Icc 0 1) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn.mul
      hU2
  have hZ'c : ContinuousOn Z' (Icc 0 1) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn.mul
      (continuousOn_const.mul hHc)
  have hZd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt Z (Z' x) x := fun x hx ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := by
      simpa [Function.comp_def] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id' x)
    have he := (h1.const_mul (-Complex.I * (μ : ℂ))).cexp
    refine (he.mul (hUd x hx).2.2).congr_deriv ?_
    simp only [Z', H, μ, mul_one]
    have hχc : (χ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hχ.ne'
    calc Complex.exp (-Complex.I * ↑(γs / χ) * ↑x) * (-Complex.I * ↑(γs / χ)) *
            iteratedDeriv 2 U x +
          Complex.exp (-Complex.I * ↑(γs / χ) * ↑x) * iteratedDeriv 3 U x
        = Complex.exp (-Complex.I * ↑(γs / χ) * ↑x) *
            ((-(Complex.I * Complex.I)) * ((χ : ℂ)⁻¹ * (χ : ℂ)) * iteratedDeriv 3 U x -
              Complex.I * (↑γs * (χ : ℂ)⁻¹) * iteratedDeriv 2 U x) := by
          push_cast; rw [Complex.I_mul_I, inv_mul_cancel₀ hχc]; ring
      _ = Complex.exp (-Complex.I * ↑(γs / χ) * ↑x) * (-Complex.I / ↑χ *
            (Complex.I * ↑χ * iteratedDeriv 3 U x + ↑γs * iteratedDeriv 2 U x)) := by
          push_cast; ring
  have hnorm_exp : ∀ t : ℝ, ‖Complex.exp (-Complex.I * (μ : ℂ) * (t : ℂ))‖ = 1 := fun t ↦ by
    rw [show -Complex.I * (μ : ℂ) * (t : ℂ) = ((-μ * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hnormZ : ∀ x : ℝ, ‖Z x‖ = ‖iteratedDeriv 2 U x‖ := fun x ↦ by
    rw [norm_mul, hnorm_exp x, one_mul]
  have hZ_diff : ∀ x ∈ Icc (0 : ℝ) 1, ‖Z x - Z 0‖ ≤ √(l2SqNorm H) / χ := fun x hx ↦ by
    have h0x_sub : uIcc 0 x ⊆ uIcc 0 1 := uIcc_subset_uIcc left_mem_uIcc
      (by rw [uIcc_of_le zero_le_one]; exact hx)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
      (hZc.mono (Icc_subset_Icc_right hx.2))
      (fun y hy ↦ hZd y ⟨hy.1, lt_of_lt_of_le hy.2 hx.2⟩)
      ((hZ'c.intervalIntegrable_of_Icc zero_le_one).mono_set h0x_sub)
    have hcs := integral_norm_mul_le_sqrt (fun _ ↦ (1 : ℂ)) Z' continuousOn_const hZ'c
    have hlZ' : l2SqNorm Z' = l2SqNorm H / χ ^ 2 := by
      simp only [l2SqNorm_apply, Z', norm_mul, hnorm_exp, one_mul, norm_div, norm_neg,
        Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hχ, one_div]
      rw [div_eq_mul_inv, ← intervalIntegral.integral_mul_const]; congr 1; ext y; ring
    have hsub : ‖Z x - Z 0‖ ≤ ∫ y in (0 : ℝ)..x, ‖Z' y‖ := by
      rw [← hftc]
      exact intervalIntegral.norm_integral_le_of_norm_le hx.1
        (Filter.Eventually.of_forall fun _ _ ↦ le_rfl)
        ((hZ'c.norm.intervalIntegrable_of_Icc zero_le_one).mono_set h0x_sub)
    have hmon : (∫ y in (0 : ℝ)..x, ‖Z' y‖) ≤ ∫ y in (0 : ℝ)..1, ‖Z' y‖ :=
      intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hZ'c.norm.intervalIntegrable_of_Icc zero_le_one)
    have hcs' : (∫ y in (0 : ℝ)..1, ‖Z' y‖) ≤ √(l2SqNorm H) / χ := by
      have h1 : l2SqNorm (fun _ : ℝ ↦ (1 : ℂ)) = 1 := by simp [l2SqNorm_apply]
      rw [h1, Real.sqrt_one, one_mul, hlZ', Real.sqrt_div (l2SqNorm_nonneg H),
        Real.sqrt_sq hχ.le] at hcs
      simpa using hcs
    exact hsub.trans (hmon.trans hcs')
  let φ : ℝ → ℝ := fun y ↦ y ^ 2 * (δ - y) ^ 2
  let φ' : ℝ → ℝ := fun y ↦ 2 * δ ^ 2 * y - 6 * δ * y ^ 2 + 4 * y ^ 3
  let φ'' : ℝ → ℝ := fun y ↦ 2 * δ ^ 2 - 12 * δ * y + 12 * y ^ 2
  have hφ_c : ContDiff ℝ 2 φ :=
    (contDiff_id.pow 2).mul ((contDiff_const.sub contDiff_id).pow 2)
  have hφ_d : ∀ y : ℝ, HasDerivAt φ (φ' y) y := fun y ↦ by
    have h : φ = fun t ↦ δ ^ 2 * t ^ 2 - 2 * δ * t ^ 3 + t ^ 4 := by ext t; dsimp [φ]; ring
    rw [h]
    exact ((((hasDerivAt_pow 2 y).const_mul (δ ^ 2)).sub
      ((hasDerivAt_pow 3 y).const_mul (2 * δ))).add (hasDerivAt_pow 4 y)).congr_deriv
      (by push_cast; dsimp [φ']; ring)
  have hφ'_d : ∀ y : ℝ, HasDerivAt φ' (φ'' y) y := fun y ↦
    ((((hasDerivAt_id' y).const_mul (2 * δ ^ 2)).sub
      ((hasDerivAt_pow 2 y).const_mul (6 * δ))).add ((hasDerivAt_pow 3 y).const_mul 4)).congr_deriv
      (by push_cast; dsimp [φ'']; ring)
  have hφ_int : (∫ y in (0 : ℝ)..δ, φ y) = δ ^ 5 / 30 := by
    have hF : ∀ y ∈ uIcc (0 : ℝ) δ,
        HasDerivAt (fun t ↦ δ ^ 2 * t ^ 3 / 3 - δ * t ^ 4 / 2 + t ^ 5 / 5) (φ y) y := fun y _ ↦
      (((((hasDerivAt_pow 3 y).const_mul (δ ^ 2)).div_const 3).sub
        (((hasDerivAt_pow 4 y).const_mul δ).div_const 2)).add
          ((hasDerivAt_pow 5 y).div_const 5)).congr_deriv (by push_cast; dsimp [φ]; ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (hφ_c.continuous.intervalIntegrable 0 δ)
    rw [hftc]; ring
  have hδIcc : Icc 0 δ ⊆ Icc 0 1 := Icc_subset_Icc_right hδ1
  have hφ_ibp : (∫ y in (0 : ℝ)..δ, (φ y : ℂ) * iteratedDeriv 2 U y) =
      ∫ y in (0 : ℝ)..δ, (φ'' y : ℂ) * U y := by
    let F : ℝ → ℂ := fun y ↦ (φ y : ℂ) * deriv U y - (φ' y : ℂ) * U y
    let F' : ℝ → ℂ := fun y ↦ (φ y : ℂ) * iteratedDeriv 2 U y - (φ'' y : ℂ) * U y
    have hFc : ContinuousOn F (Icc 0 δ) :=
      ((Complex.continuous_ofReal.comp hφ_c.continuous).continuousOn.mul (hU1.mono hδIcc)).sub
        ((Complex.continuous_ofReal.comp (continuousOn_univ.1
          (by simpa using continuous_iff_continuousAt.2 fun y ↦
            (hφ'_d y).differentiableAt.continuousAt))).continuousOn.mul (hU0.mono hδIcc))
    have hFd : ∀ y ∈ Ioo (0 : ℝ) δ, HasDerivAt F (F' y) y := fun y hy ↦ by
      have hdφ := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hφ_d y)
      have hdφ' := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hφ'_d y)
      have hy1 : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, lt_of_lt_of_le hy.2 hδ1⟩
      exact ((hdφ.mul (hUd y hy1).2.1).sub (hdφ'.mul (hUd y hy1).1)).congr_deriv
        (by dsimp [F']; ring)
    have hi1 : IntervalIntegrable (fun y ↦ (φ y : ℂ) * iteratedDeriv 2 U y) volume 0 δ :=
      ((Complex.continuous_ofReal.comp hφ_c.continuous).continuousOn.mul
        (hU2.mono hδIcc)).intervalIntegrable_of_Icc hδ0.le
    have hi2 : IntervalIntegrable (fun y ↦ (φ'' y : ℂ) * U y) volume 0 δ :=
      (((Complex.continuous_ofReal.comp (by continuity : Continuous φ'')).continuousOn).mul
        (hU0.mono hδIcc)).intervalIntegrable_of_Icc hδ0.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hδ0.le hFc hFd (hi1.sub hi2)
    have hFδ : F δ = 0 := by
      have hp : φ δ = 0 := by simp [φ]
      have hp' : φ' δ = 0 := by dsimp [φ']; ring
      simp [F, hp, hp']
    rw [intervalIntegral.integral_sub hi1 hi2, hFδ,
      show F 0 = 0 by simp [F, φ, φ'], sub_zero] at hftc
    exact sub_eq_zero.1 hftc
  have hcos_ge : ∀ y ∈ Icc 0 δ, 1 / 2 ≤ Real.cos (μ * y) := fun y hy ↦ by
    have habs : |μ * y| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hy.1]
      exact (mul_le_mul_of_nonneg_left hy.2 (abs_nonneg μ)).trans
        (by simpa [μ, abs_div, abs_of_pos hχ] using hδ_mul)
    have hsq1 : (μ * y) ^ 2 ≤ 1 := by simpa using sq_le_sq' (abs_le.1 habs).1 (abs_le.1 habs).2
    linarith [Real.one_sub_sq_div_two_le_cos (x := μ * y)]
  let Iexp : ℂ := ∫ y in (0 : ℝ)..δ, (φ y : ℂ) * Complex.exp (Complex.I * (μ : ℂ) * (y : ℂ))
  have hIexp_cont : ContinuousOn (fun y : ℝ ↦ (φ y : ℂ) *
      Complex.exp (Complex.I * (μ : ℂ) * (y : ℂ))) (Icc 0 δ) :=
    (Complex.continuous_ofReal.comp hφ_c.continuous).continuousOn.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
  have hIexp_re : δ ^ 5 / 60 ≤ Iexp.re := by
    have hre_comm : Iexp.re = ∫ y in (0 : ℝ)..δ,
        ((φ y : ℂ) * Complex.exp (Complex.I * (μ : ℂ) * (y : ℂ))).re := by
      simpa [Iexp] using (Complex.reCLM.intervalIntegral_comp_comm
        (hIexp_cont.intervalIntegrable_of_Icc hδ0.le)).symm
    have hre_eq : ∀ y : ℝ, ((φ y : ℂ) * Complex.exp (Complex.I * (μ : ℂ) * (y : ℂ))).re =
        φ y * Real.cos (μ * y) := fun y ↦ by
      rw [show Complex.I * (μ : ℂ) * (y : ℂ) = ((μ * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hre_comm, intervalIntegral.integral_congr fun y _ ↦ hre_eq y]
    calc δ ^ 5 / 60 = ∫ y in (0 : ℝ)..δ, (1 / 2) * φ y := by
          rw [intervalIntegral.integral_const_mul, hφ_int]; ring
      _ ≤ ∫ y in (0 : ℝ)..δ, φ y * Real.cos (μ * y) :=
        intervalIntegral.integral_mono_on hδ0.le
          ((continuousOn_const.mul hφ_c.continuous.continuousOn).intervalIntegrable_of_Icc hδ0.le)
          ((hφ_c.continuous.continuousOn.mul
            (Real.continuous_cos.comp
              (continuous_const.mul continuous_id)).continuousOn).intervalIntegrable_of_Icc
              hδ0.le)
          fun y hy ↦ by nlinarith [mul_nonneg (sq_nonneg y) (sq_nonneg (δ - y)), hcos_ge y hy]
  have hIexp_norm : δ ^ 5 / 60 ≤ ‖Iexp‖ := hIexp_re.trans (Complex.re_le_norm Iexp)
  have hU2_split : ∀ y : ℝ, (φ y : ℂ) * iteratedDeriv 2 U y =
      Z 0 * ((φ y : ℂ) * Complex.exp (Complex.I * (μ : ℂ) * (y : ℂ))) +
        (φ y : ℂ) * Complex.exp (Complex.I * (μ : ℂ) * (y : ℂ)) * (Z y - Z 0) := fun y ↦ by
    have hmul : Complex.exp (Complex.I * (μ : ℂ) * (y : ℂ)) * Z y = iteratedDeriv 2 U y := by
      dsimp [Z]; rw [← mul_assoc, ← Complex.exp_add]; simp
    rw [← hmul]; ring
  have hRem_cont : ContinuousOn (fun y : ℝ ↦ (φ y : ℂ) *
      Complex.exp (Complex.I * (μ : ℂ) * (y : ℂ)) * (Z y - Z 0)) (Icc 0 δ) :=
    (hIexp_cont.mul ((hZc.mono hδIcc).sub continuousOn_const))
  have hsplit_int : Z 0 * Iexp = (∫ y in (0 : ℝ)..δ, (φ'' y : ℂ) * U y) -
      ∫ y in (0 : ℝ)..δ, (φ y : ℂ) * Complex.exp (Complex.I * (μ : ℂ) * (y : ℂ)) * (Z y - Z 0) := by
    rw [← hφ_ibp, intervalIntegral.integral_congr fun y _ ↦ hU2_split y,
      intervalIntegral.integral_add ((hIexp_cont.intervalIntegrable_of_Icc hδ0.le).const_mul (Z 0))
        (hRem_cont.intervalIntegrable_of_Icc hδ0.le),
      intervalIntegral.integral_const_mul]; ring
  have hφ''_bd : ∀ y ∈ Icc 0 δ, |φ'' y| ≤ 2 * δ ^ 2 := fun y hy ↦ by
    rw [abs_le]
    refine ⟨?_, ?_⟩ <;> dsimp [φ''] <;>
      nlinarith [hy.1, hy.2, sq_nonneg (y - δ / 2), sq_nonneg y, sq_nonneg δ]
  have hterm1 : ‖∫ y in (0 : ℝ)..δ, (φ'' y : ℂ) * U y‖ ≤ 2 * δ ^ 2 * √(l2SqNorm U) := by
    have hnorm : ‖∫ y in (0 : ℝ)..δ, (φ'' y : ℂ) * U y‖ ≤ ∫ y in (0 : ℝ)..δ, 2 * δ ^ 2 * ‖U y‖ :=
      intervalIntegral.norm_integral_le_of_norm_le hδ0.le (Filter.Eventually.of_forall fun y hy ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hφ''_bd y ⟨hy.1.le, hy.2⟩) (norm_nonneg _))
        ((continuousOn_const.mul (hU0.mono hδIcc).norm).intervalIntegrable_of_Icc hδ0.le)
    have hmon : (∫ y in (0 : ℝ)..δ, 2 * δ ^ 2 * ‖U y‖) ≤ 2 * δ ^ 2 * ∫ y in (0 : ℝ)..1, ‖U y‖ := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval le_rfl hδ0.le hδ1
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hU0.norm.intervalIntegrable_of_Icc zero_le_one)) (by positivity)
    have hcsU := integral_norm_mul_le_sqrt (fun _ ↦ (1 : ℂ)) U continuousOn_const hU0
    have h1 : l2SqNorm (fun _ : ℝ ↦ (1 : ℂ)) = 1 := by simp [l2SqNorm_apply]
    rw [h1, Real.sqrt_one, one_mul] at hcsU
    exact hnorm.trans (hmon.trans (mul_le_mul_of_nonneg_left (by simpa using hcsU) (by positivity)))
  have hterm2 : ‖∫ y in (0 : ℝ)..δ, (φ y : ℂ) * Complex.exp (Complex.I * (μ : ℂ) * (y : ℂ)) *
      (Z y - Z 0)‖ ≤ (δ ^ 5 / 30) * (√(l2SqNorm H) / χ) := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le hδ0.le
      (Filter.Eventually.of_forall fun y hy ↦ by
        have hy1 : y ∈ Icc (0 : ℝ) 1 := hδIcc ⟨hy.1.le, hy.2⟩
        have hexp1 : ‖Complex.exp (Complex.I * (μ : ℂ) * (y : ℂ))‖ = 1 := by
          rw [show Complex.I * (μ : ℂ) * (y : ℂ) = ((μ * y : ℝ) : ℂ) * Complex.I by push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        have hφ_nn : 0 ≤ φ y := mul_nonneg (sq_nonneg y) (sq_nonneg (δ - y))
        calc ‖(φ y : ℂ) * Complex.exp (Complex.I * (μ : ℂ) * (y : ℂ)) * (Z y - Z 0)‖
            = ‖(φ y : ℂ)‖ * ‖Complex.exp (Complex.I * (μ : ℂ) * (y : ℂ))‖ * ‖Z y - Z 0‖ := by
              rw [norm_mul, norm_mul]
          _ = φ y * 1 * ‖Z y - Z 0‖ := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hφ_nn, hexp1]
          _ ≤ φ y * (√(l2SqNorm H) / χ) := by
              rw [mul_one]; exact mul_le_mul_of_nonneg_left (hZ_diff y hy1) hφ_nn)
      (show IntervalIntegrable (fun y ↦ φ y * (√(l2SqNorm H) / χ)) volume 0 δ from
        (hφ_c.continuous.continuousOn.mul
          (continuousOn_const (c := √(l2SqNorm H) / χ))).intervalIntegrable_of_Icc hδ0.le)
    rw [intervalIntegral.integral_mul_const, hφ_int] at hnorm
    exact hnorm
  have hZ0_le : ‖Z 0‖ ≤ (120 / δ ^ 3) * √(l2SqNorm U) + (2 / χ) * √(l2SqNorm H) := by
    have hnum : ‖Z 0‖ * (δ ^ 5 / 60) ≤
        2 * δ ^ 2 * √(l2SqNorm U) + (δ ^ 5 / 30) * (√(l2SqNorm H) / χ) := by
      calc ‖Z 0‖ * (δ ^ 5 / 60) ≤ ‖Z 0‖ * ‖Iexp‖ :=
            mul_le_mul_of_nonneg_left hIexp_norm (norm_nonneg _)
        _ = ‖Z 0 * Iexp‖ := (norm_mul _ _).symm
        _ ≤ ‖∫ y in (0 : ℝ)..δ, (φ'' y : ℂ) * U y‖ +
            ‖∫ y in (0 : ℝ)..δ, (φ y : ℂ) * Complex.exp (Complex.I * (μ : ℂ) * (y : ℂ)) *
              (Z y - Z 0)‖ := by rw [hsplit_int]; exact norm_sub_le _ _
        _ ≤ 2 * δ ^ 2 * √(l2SqNorm U) + (δ ^ 5 / 30) * (√(l2SqNorm H) / χ) :=
            add_le_add hterm1 hterm2
    have hid : ((120 / δ ^ 3) * √(l2SqNorm U) + (2 / χ) * √(l2SqNorm H)) * (δ ^ 5 / 60) =
        2 * δ ^ 2 * √(l2SqNorm U) + (δ ^ 5 / 30) * (√(l2SqNorm H) / χ) := by
      field_simp [hδ0.ne', hχ.ne']; ring
    rw [← hid] at hnum
    exact le_of_mul_le_mul_right hnum (by positivity)
  let c2 := 2 * (240 / δ ^ 3) ^ 2 + 2 * (3 / χ) ^ 2
  have hpt2 : ∀ x ∈ Icc (0 : ℝ) 1,
      ‖iteratedDeriv 2 U x‖ ^ 2 ≤ c2 * (l2SqNorm U + l2SqNorm H) := fun x hx ↦ by
    have hzx : ‖iteratedDeriv 2 U x‖ ≤
        (240 / δ ^ 3) * √(l2SqNorm U) + (3 / χ) * √(l2SqNorm H) := by
      calc ‖iteratedDeriv 2 U x‖ = ‖Z x‖ := (hnormZ x).symm
        _ ≤ ‖Z 0‖ + ‖Z x - Z 0‖ := by simpa using norm_add_le (Z 0) (Z x - Z 0)
        _ ≤ (120 / δ ^ 3) * √(l2SqNorm U) + (2 / χ) * √(l2SqNorm H) + √(l2SqNorm H) / χ :=
          add_le_add hZ0_le (hZ_diff x hx)
        _ ≤ (240 / δ ^ 3) * √(l2SqNorm U) + (3 / χ) * √(l2SqNorm H) := by
          have h120 : (120 / δ ^ 3) * √(l2SqNorm U) ≤ (240 / δ ^ 3) * √(l2SqNorm U) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (by positivity))
              (Real.sqrt_nonneg _)
          have hχ3 : (120 / δ ^ 3) * √(l2SqNorm U) + (2 / χ) * √(l2SqNorm H) + √(l2SqNorm H) / χ =
              (120 / δ ^ 3) * √(l2SqNorm U) + (3 / χ) * √(l2SqNorm H) := by ring
          rw [hχ3]
          linarith
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hzx 2
    have hquad : ((240 / δ ^ 3) * √(l2SqNorm U) + (3 / χ) * √(l2SqNorm H)) ^ 2 ≤
        2 * ((240 / δ ^ 3) ^ 2 * l2SqNorm U) + 2 * ((3 / χ) ^ 2 * l2SqNorm H) := by
      have hn : 0 ≤ ((240 / δ ^ 3) * √(l2SqNorm U) - (3 / χ) * √(l2SqNorm H)) ^ 2 := sq_nonneg _
      have hsub : ((240 / δ ^ 3) * √(l2SqNorm U) - (3 / χ) * √(l2SqNorm H)) ^ 2 =
          (240 / δ ^ 3) ^ 2 * l2SqNorm U - 2 * ((240 / δ ^ 3) * √(l2SqNorm U)) *
            ((3 / χ) * √(l2SqNorm H)) + (3 / χ) ^ 2 * l2SqNorm H := by
        rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt (l2SqNorm_nonneg U),
          Real.sq_sqrt (l2SqNorm_nonneg H)]
      have hadd : ((240 / δ ^ 3) * √(l2SqNorm U) + (3 / χ) * √(l2SqNorm H)) ^ 2 =
          (240 / δ ^ 3) ^ 2 * l2SqNorm U + 2 * ((240 / δ ^ 3) * √(l2SqNorm U)) *
            ((3 / χ) * √(l2SqNorm H)) + (3 / χ) ^ 2 * l2SqNorm H := by
        rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt (l2SqNorm_nonneg U),
          Real.sq_sqrt (l2SqNorm_nonneg H)]
      linarith
    have hc2_bd : 2 * ((240 / δ ^ 3) ^ 2 * l2SqNorm U) + 2 * ((3 / χ) ^ 2 * l2SqNorm H) ≤
        c2 * (l2SqNorm U + l2SqNorm H) := by
      dsimp [c2]
      nlinarith [l2SqNorm_nonneg U, l2SqNorm_nonneg H, sq_nonneg (240 / δ ^ 3), sq_nonneg (3 / χ)]
    exact hsq.trans (hquad.trans hc2_bd)
  have hl2_2 : l2SqNorm (iteratedDeriv 2 U) ≤ c2 * (l2SqNorm U + l2SqNorm H) := by
    calc l2SqNorm (iteratedDeriv 2 U) = ∫ x in (0 : ℝ)..1, ‖iteratedDeriv 2 U x‖ ^ 2 :=
          l2SqNorm_apply _
      _ ≤ ∫ _ in (0 : ℝ)..1, c2 * (l2SqNorm U + l2SqNorm H) :=
        intervalIntegral.integral_mono_on zero_le_one
          ((hU2.norm.pow 2).intervalIntegrable_of_Icc zero_le_one) intervalIntegrable_const hpt2
      _ = c2 * (l2SqNorm U + l2SqNorm H) := by simp
  have hl2_3 : l2SqNorm (iteratedDeriv 3 U) ≤
      (2 / χ ^ 2 + 2 * Mγ ^ 2 / χ ^ 2 * c2) * (l2SqNorm U + l2SqNorm H) := by
    have hpt3 : ∀ x ∈ Icc (0 : ℝ) 1, ‖iteratedDeriv 3 U x‖ ^ 2 ≤
        (2 / χ ^ 2) * ‖H x‖ ^ 2 + (2 * Mγ ^ 2 / χ ^ 2) * ‖iteratedDeriv 2 U x‖ ^ 2 := fun x _ ↦ by
      have hid : iteratedDeriv 3 U x =
          (-Complex.I / (χ : ℂ)) * (H x - (γs : ℂ) * iteratedDeriv 2 U x) := by
        have hχc : (χ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hχ.ne'
        calc iteratedDeriv 3 U x
            = (-(Complex.I * Complex.I)) * ((χ : ℂ)⁻¹ * (χ : ℂ)) * iteratedDeriv 3 U x := by
              rw [Complex.I_mul_I, inv_mul_cancel₀ hχc]; ring
          _ = (-Complex.I / (χ : ℂ)) * (H x - (γs : ℂ) * iteratedDeriv 2 U x) := by
              dsimp [H]; ring
      have hnorm3 : ‖iteratedDeriv 3 U x‖ ≤ (‖H x‖ + Mγ * ‖iteratedDeriv 2 U x‖) / χ := by
        rw [hid, norm_mul, norm_div, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hχ, one_div, mul_comm, ← div_eq_mul_inv]
        refine div_le_div_of_nonneg_right ?_ hχ.le
        exact (norm_sub_le _ _).trans (by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact add_le_add_right (mul_le_mul_of_nonneg_right hγ (norm_nonneg _)) _)
      have hsq : ‖iteratedDeriv 3 U x‖ ^ 2 ≤ ((‖H x‖ + Mγ * ‖iteratedDeriv 2 U x‖) / χ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm3 2
      have hq : ((‖H x‖ + Mγ * ‖iteratedDeriv 2 U x‖) / χ) ^ 2 ≤
          (2 / χ ^ 2) * ‖H x‖ ^ 2 + (2 * Mγ ^ 2 / χ ^ 2) * ‖iteratedDeriv 2 U x‖ ^ 2 := by
        have hn : 0 ≤ (‖H x‖ - Mγ * ‖iteratedDeriv 2 U x‖) ^ 2 / χ ^ 2 :=
          div_nonneg (sq_nonneg _) (sq_nonneg _)
        field_simp [hχ.ne'] at hn ⊢; linarith
      exact hsq.trans hq
    have hint3 : IntervalIntegrable (fun x ↦ ‖iteratedDeriv 3 U x‖ ^ 2) volume 0 1 :=
      (hU3.norm.pow 2).intervalIntegrable_of_Icc zero_le_one
    have hintH : IntervalIntegrable (fun x ↦ ‖H x‖ ^ 2) volume 0 1 :=
      (hHc.norm.pow 2).intervalIntegrable_of_Icc zero_le_one
    have hint2 : IntervalIntegrable (fun x ↦ ‖iteratedDeriv 2 U x‖ ^ 2) volume 0 1 :=
      (hU2.norm.pow 2).intervalIntegrable_of_Icc zero_le_one
    have hint_int := intervalIntegral.integral_mono_on zero_le_one hint3
      ((hintH.const_mul (2 / χ ^ 2)).add (hint2.const_mul (2 * Mγ ^ 2 / χ ^ 2))) hpt3
    rw [intervalIntegral.integral_add (hintH.const_mul _) (hint2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      ← l2SqNorm_apply H, ← l2SqNorm_apply (iteratedDeriv 2 U),
      ← l2SqNorm_apply (iteratedDeriv 3 U)] at hint_int
    have hU_nn := l2SqNorm_nonneg U; have hH_nn := l2SqNorm_nonneg H
    calc l2SqNorm (iteratedDeriv 3 U) ≤
          (2 / χ ^ 2) * l2SqNorm H + (2 * Mγ ^ 2 / χ ^ 2) * l2SqNorm (iteratedDeriv 2 U) := hint_int
      _ ≤ (2 / χ ^ 2) * (l2SqNorm U + l2SqNorm H) +
          (2 * Mγ ^ 2 / χ ^ 2) * (c2 * (l2SqNorm U + l2SqNorm H)) :=
        add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
          (mul_le_mul_of_nonneg_left hl2_2 (by positivity))
      _ = (2 / χ ^ 2 + 2 * Mγ ^ 2 / χ ^ 2 * c2) * (l2SqNorm U + l2SqNorm H) := by ring
  have hsum_nn : 0 ≤ l2SqNorm U + l2SqNorm H := add_nonneg (l2SqNorm_nonneg U) (l2SqNorm_nonneg H)
  have htail_nn : 0 ≤ 2 / χ ^ 2 + 2 * Mγ ^ 2 / χ ^ 2 * c2 := by dsimp [c2]; positivity
  have hc2_nn : 0 ≤ c2 := by dsimp [c2]; positivity
  rw [h3BootstrapConst_def]
  refine ⟨fun x hx ↦ (hpt2 x hx).trans (mul_le_mul_of_nonneg_right (by dsimp [δ, c2]; linarith)
    hsum_nn),
    hl2_2.trans (mul_le_mul_of_nonneg_right (by dsimp [δ, c2]; linarith) hsum_nn),
    hl2_3.trans (mul_le_mul_of_nonneg_right (by dsimp [δ, c2]; linarith) hsum_nn)⟩

end EllipticBootstrap
end Papers.arxiv_2406_18793
