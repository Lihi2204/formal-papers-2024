module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Changbing Hu, Junyuan Yang, James D. Johnson, and Jiaxu Li, "Modeling the distribution of insulin
in pancreas", arXiv:2406.00458 (v1), https://arxiv.org/abs/2406.00458v1. Original paper copyright
(c) 2024 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2406_00458.Defs
public import Papers.arxiv_2406_00458.HomogeneousODE
public import Papers.arxiv_2406_00458.SingularPerturbation
public import Papers.arxiv_2406_00458.SteadyStateStability

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 3.3: Inhomogeneous Green's Operator and Elliptic Steady-State Perturbation

Formalizes the remainder of Section 3.3, Lemma 3.6, Appendix A.5, and
Theorem 3.3 of Hu, Yang, Johnson, and Li (`arXiv:2406.00458v1`).
-/

@[expose] public section

open Filter MeasureTheory Set Metric ContinuousLinearMap
open scoped NNReal Topology

namespace Papers.arxiv_2406_00458

/-! ### Part 1: Inhomogeneous Green's Operator `[Sg](x)` & Exact Boundary Value Problem -/

private noncomputable def expConv (A : State →L[ℝ] State) (g : ℝ → State) (x : ℝ) : State :=
  NormedSpace.exp (x • A) (∫ y in (0 : ℝ)..x, NormedSpace.exp ((-y) • A) (g y))

private lemma expConv_eq_integral (A : State →L[ℝ] State) {g : ℝ → State} (hg : Continuous g)
    (x : ℝ) :
    expConv A g x = ∫ y in (0 : ℝ)..x, NormedSpace.exp ((x - y) • A) (g y) := by
  let _ : NormedAlgebra ℚ (State →L[ℝ] State) := .restrictScalars ℚ ℝ (State →L[ℝ] State)
  have hcont : Continuous (fun y : ℝ ↦ NormedSpace.exp ((-y) • A) (g y)) :=
    (((differentiable_exp_smul_const ℝ A).continuous.comp continuous_neg).clm_apply hg)
  dsimp only [expConv]
  rw [← (NormedSpace.exp (x • A)).intervalIntegral_comp_comm (hcont.intervalIntegrable 0 x)]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  have hcomm : Commute (x • A) ((-y) • A) := by
    ext v; simp only [mul_apply_eq_comp, smul_apply, map_smul, smul_smul, mul_comm]
  rw [sub_eq_add_neg, add_smul, NormedSpace.exp_add_of_commute hcomm]; rfl

private lemma clm_expConv_eq_integral (L A : State →L[ℝ] State) {g : ℝ → State} (hg : Continuous g)
    (x : ℝ) :
    L (expConv A g x) = ∫ y in (0 : ℝ)..x, L (NormedSpace.exp ((x - y) • A) (g y)) := by
  have hcont : Continuous (fun y : ℝ ↦ NormedSpace.exp ((x - y) • A) (g y)) :=
    (((differentiable_exp_smul_const ℝ A).continuous.comp
      (continuous_const.sub continuous_id)).clm_apply hg)
  rw [expConv_eq_integral A hg x, L.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 x)]

private lemma hasDerivAt_expConv (A : State →L[ℝ] State) {g : ℝ → State} (hg : Continuous g)
    (x : ℝ) :
    HasDerivAt (expConv A g) (A (expConv A g x) + g x) x := by
  let _ : NormedAlgebra ℚ (State →L[ℝ] State) := .restrictScalars ℚ ℝ (State →L[ℝ] State)
  let h : ℝ → State := fun y ↦ NormedSpace.exp ((-y) • A) (g y)
  have hcont : Continuous h :=
    (((differentiable_exp_smul_const ℝ A).continuous.comp continuous_neg).clm_apply hg)
  have hint : HasDerivAt (fun t : ℝ ↦ ∫ y in (0 : ℝ)..t, h y) (h x) x :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  refine ((hasDerivAt_exp_smul_const' A x).clm_apply hint).congr_deriv ?_
  have h1 : NormedSpace.exp (x • A) (h x) = g x := by
    have hcomm : Commute (x • A) ((-x) • A) := by
      ext v; simp only [mul_apply_eq_comp, smul_apply, map_smul, smul_smul, mul_comm]
    dsimp only [h]
    change (NormedSpace.exp (x • A) * NormedSpace.exp ((-x) • A)) (g x) = g x
    rw [← NormedSpace.exp_add_of_commute hcomm, ← add_smul, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero]; rfl
  rw [h1]; rfl

/-- Inhomogeneous elliptic Green's operator `[Sg](x)` solving `-ε u'' + u' = B u + g(x)` on `[0, L]`
with boundary conditions `u(0) = 0` and `u'(L) = u'(0)` (eqs. `\label{diffusionwithg}` and
`\label{comp2}`). -/
noncomputable def ellipticInhomGreen (p : Params) (ε : ℝ) (g : ℝ → State) (x : ℝ) : State :=
  -(ε⁻¹ • blockFundD12 p ε x (invOneSubD22L p ε
      (∫ y in (0 : ℝ)..p.L, blockFundD22 p ε (p.L - y) (g y)))) -
    (ε⁻¹ • ∫ y in (0 : ℝ)..x, blockFundD12 p ε (x - y) (g y))

lemma ellipticInhomGreen_def (p : Params) (ε : ℝ) (g : ℝ → State) (x : ℝ) :
    ellipticInhomGreen p ε g x =
      -(ε⁻¹ • blockFundD12 p ε x (invOneSubD22L p ε
          (∫ y in (0 : ℝ)..p.L, blockFundD22 p ε (p.L - y) (g y)))) -
        (ε⁻¹ • ∫ y in (0 : ℝ)..x, blockFundD12 p ε (x - y) (g y)) := rfl

private lemma integral_blockFundD12_eq (p : Params) (ε : ℝ) {g : ℝ → State} (hg : Continuous g)
    (x : ℝ) :
    (∫ y in (0 : ℝ)..x, blockFundD12 p ε (x - y) (g y)) =
      riccatiInvDiff p ε (expConv (riccatiFastOp p ε) g x) -
        riccatiInvDiff p ε (expConv (riccatiSlowOp p ε) g x) := by
  have hcont : ∀ A : State →L[ℝ] State,
      Continuous (fun y : ℝ ↦ riccatiInvDiff p ε (NormedSpace.exp ((x - y) • A) (g y))) :=
    fun A ↦ (riccatiInvDiff p ε).continuous.comp
      (((differentiable_exp_smul_const ℝ A).continuous.comp
        (continuous_const.sub continuous_id)).clm_apply hg)
  have hsplit : (fun y : ℝ ↦ blockFundD12 p ε (x - y) (g y)) =
      (fun y : ℝ ↦
        riccatiInvDiff p ε (NormedSpace.exp ((x - y) • riccatiFastOp p ε) (g y)) -
        riccatiInvDiff p ε (NormedSpace.exp ((x - y) • riccatiSlowOp p ε) (g y))) := by
    ext y; rw [blockFundD12_def]; simp only [mul_apply_eq_comp, sub_apply, map_sub]
  rw [hsplit, intervalIntegral.integral_sub ((hcont _).intervalIntegrable 0 x)
    ((hcont _).intervalIntegrable 0 x),
    clm_expConv_eq_integral _ _ hg, clm_expConv_eq_integral _ _ hg]

private lemma integral_blockFundD22_eq (p : Params) (ε : ℝ) {g : ℝ → State} (hg : Continuous g)
    (x : ℝ) :
    (∫ y in (0 : ℝ)..x, blockFundD22 p ε (x - y) (g y)) =
      (riccatiInvDiff p ε * riccatiFastOp p ε) (expConv (riccatiFastOp p ε) g x) -
        (riccatiInvDiff p ε * riccatiSlowOp p ε) (expConv (riccatiSlowOp p ε) g x) := by
  have hcont : ∀ A : State →L[ℝ] State,
      Continuous (fun y : ℝ ↦ (riccatiInvDiff p ε * A)
        (NormedSpace.exp ((x - y) • A) (g y))) := fun A ↦
    (riccatiInvDiff p ε * A).continuous.comp
      (((differentiable_exp_smul_const ℝ A).continuous.comp
        (continuous_const.sub continuous_id)).clm_apply hg)
  have hsplit : (fun y : ℝ ↦ blockFundD22 p ε (x - y) (g y)) =
      (fun y : ℝ ↦
        (riccatiInvDiff p ε * riccatiFastOp p ε)
          (NormedSpace.exp ((x - y) • riccatiFastOp p ε) (g y)) -
        (riccatiInvDiff p ε * riccatiSlowOp p ε)
          (NormedSpace.exp ((x - y) • riccatiSlowOp p ε) (g y))) := by
    ext y; rw [blockFundD22_def]
    simp only [mul_apply_eq_comp, sub_apply, map_sub]
  rw [hsplit, intervalIntegral.integral_sub ((hcont _).intervalIntegrable 0 x)
    ((hcont _).intervalIntegrable 0 x),
    clm_expConv_eq_integral _ _ hg, clm_expConv_eq_integral _ _ hg]

private noncomputable def greenFirstDeriv (p : Params) (ε : ℝ) (g : ℝ → State) (x : ℝ) : State :=
  -(ε⁻¹ • blockFundD22 p ε x (invOneSubD22L p ε
      (∫ y in (0 : ℝ)..p.L, blockFundD22 p ε (p.L - y) (g y)))) -
    (ε⁻¹ • ∫ y in (0 : ℝ)..x, blockFundD22 p ε (x - y) (g y))

private noncomputable def greenD22Deriv (p : Params) (ε s : ℝ) : State →L[ℝ] State :=
  riccatiInvDiff p ε *
    (riccatiFastOp p ε * (riccatiFastOp p ε * NormedSpace.exp (s • riccatiFastOp p ε)) -
      riccatiSlowOp p ε * (riccatiSlowOp p ε * NormedSpace.exp (s • riccatiSlowOp p ε)))

private lemma hasDerivAt_greenD22 (p : Params) (ε s : ℝ) :
    HasDerivAt (blockFundD22 p ε) (greenD22Deriv p ε s) s := by
  rw [funext (blockFundD22_def p ε)]
  exact (((hasDerivAt_exp_smul_const' (riccatiFastOp p ε) s).const_mul (riccatiFastOp p ε)).sub
    ((hasDerivAt_exp_smul_const' (riccatiSlowOp p ε) s).const_mul (riccatiSlowOp p ε))).const_mul
    (riccatiInvDiff p ε)

private lemma greenD22_ode {p : Params} {ε : ℝ} (h : IsRiccatiSmall p ε) (s : ℝ) :
    -(ε • greenD22Deriv p ε s) + blockFundD22 p ε s = eqJacobianCLM p * blockFundD12 p ε s := by
  obtain ⟨_, D22', hD22', hode⟩ := blockFundD12_D22_ode h s
  have heq : D22' s = greenD22Deriv p ε s := (hD22' s).unique (hasDerivAt_greenD22 p ε s)
  rwa [← heq]

private noncomputable def greenSecondDeriv (p : Params) (ε : ℝ) (g : ℝ → State) (x : ℝ) : State :=
  -(ε⁻¹ • greenD22Deriv p ε x (invOneSubD22L p ε
      (∫ y in (0 : ℝ)..p.L, blockFundD22 p ε (p.L - y) (g y)))) -
    (ε⁻¹ • ((∫ y in (0 : ℝ)..x, greenD22Deriv p ε (x - y) (g y)) + g x))

private lemma hasDerivAt_ellipticInhomGreen {p : Params} {ε : ℝ} (h : IsRiccatiSmall p ε)
    {g : ℝ → State} (hg : Continuous g) (x : ℝ) :
    HasDerivAt (ellipticInhomGreen p ε g) (greenFirstDeriv p ε g x) x := by
  obtain ⟨hd12, _⟩ := blockFundD12_D22_ode h x
  set w₀ := invOneSubD22L p ε (∫ y in (0 : ℝ)..p.L, blockFundD22 p ε (p.L - y) (g y))
  have h1 : HasDerivAt (fun t : ℝ ↦ -(ε⁻¹ • blockFundD12 p ε t w₀))
      (-(ε⁻¹ • blockFundD22 p ε x w₀)) x :=
    (((hd12.clm_apply (hasDerivAt_const x w₀)).congr_deriv (by simp)).const_smul ε⁻¹).neg
  have hconv : HasDerivAt (fun t : ℝ ↦ ∫ y in (0 : ℝ)..t, blockFundD12 p ε (t - y) (g y))
      (∫ y in (0 : ℝ)..x, blockFundD22 p ε (x - y) (g y)) x := by
    rw [funext (integral_blockFundD12_eq p ε hg)]
    refine ((((hasDerivAt_const x (riccatiInvDiff p ε)).clm_apply
        (hasDerivAt_expConv (riccatiFastOp p ε) hg x)).sub
      ((hasDerivAt_const x (riccatiInvDiff p ε)).clm_apply
        (hasDerivAt_expConv (riccatiSlowOp p ε) hg x))).congr_deriv ?_)
    rw [integral_blockFundD22_eq p ε hg]
    simp only [zero_apply, zero_add, map_add, mul_apply_eq_comp]
    abel
  exact h1.sub (hconv.const_smul ε⁻¹)

private lemma hasDerivAt_greenFirstDeriv {p : Params} {ε : ℝ} (h : IsRiccatiSmall p ε)
    {g : ℝ → State} (hg : Continuous g) (x : ℝ) :
    HasDerivAt (greenFirstDeriv p ε g) (greenSecondDeriv p ε g x) x := by
  set w₀ := invOneSubD22L p ε (∫ y in (0 : ℝ)..p.L, blockFundD22 p ε (p.L - y) (g y))
  have h1 : HasDerivAt (fun t : ℝ ↦ -(ε⁻¹ • blockFundD22 p ε t w₀))
      (-(ε⁻¹ • greenD22Deriv p ε x w₀)) x :=
    ((((hasDerivAt_greenD22 p ε x).clm_apply (hasDerivAt_const x w₀)).congr_deriv
      (by simp)).const_smul ε⁻¹).neg
  have hconv : HasDerivAt (fun t : ℝ ↦ ∫ y in (0 : ℝ)..t, blockFundD22 p ε (t - y) (g y))
      ((∫ y in (0 : ℝ)..x, greenD22Deriv p ε (x - y) (g y)) + g x) x := by
    rw [funext (integral_blockFundD22_eq p ε hg)]
    refine ((((hasDerivAt_const x (riccatiInvDiff p ε * riccatiFastOp p ε)).clm_apply
        (hasDerivAt_expConv (riccatiFastOp p ε) hg x)).sub
      ((hasDerivAt_const x (riccatiInvDiff p ε * riccatiSlowOp p ε)).clm_apply
        (hasDerivAt_expConv (riccatiSlowOp p ε) hg x))).congr_deriv ?_)
    simp only [zero_apply, zero_add, map_add]
    have hcontA : ∀ A : State →L[ℝ] State,
        Continuous (fun y : ℝ ↦
          (riccatiInvDiff p ε * (A * A)) (NormedSpace.exp ((x - y) • A) (g y))) := fun A ↦
      (riccatiInvDiff p ε * (A * A)).continuous.comp
        (((differentiable_exp_smul_const ℝ A).continuous.comp
          (continuous_const.sub continuous_id)).clm_apply hg)
    have hint_D22' : (∫ y in (0 : ℝ)..x, greenD22Deriv p ε (x - y) (g y)) =
        (riccatiInvDiff p ε * (riccatiFastOp p ε * riccatiFastOp p ε))
          (expConv (riccatiFastOp p ε) g x) -
        (riccatiInvDiff p ε * (riccatiSlowOp p ε * riccatiSlowOp p ε))
          (expConv (riccatiSlowOp p ε) g x) := by
      have hfn : (fun y : ℝ ↦ greenD22Deriv p ε (x - y) (g y)) =
          (fun y : ℝ ↦
            (riccatiInvDiff p ε * (riccatiFastOp p ε * riccatiFastOp p ε))
              (NormedSpace.exp ((x - y) • riccatiFastOp p ε) (g y)) -
            (riccatiInvDiff p ε * (riccatiSlowOp p ε * riccatiSlowOp p ε))
              (NormedSpace.exp ((x - y) • riccatiSlowOp p ε) (g y))) := by
        ext y; dsimp only [greenD22Deriv]
        simp only [mul_apply_eq_comp, sub_apply, map_sub]
      rw [hfn, intervalIntegral.integral_sub ((hcontA _).intervalIntegrable 0 x)
        ((hcontA _).intervalIntegrable 0 x),
        clm_expConv_eq_integral _ _ hg, clm_expConv_eq_integral _ _ hg]
    have hgx : (riccatiInvDiff p ε * riccatiFastOp p ε) (g x) -
        (riccatiInvDiff p ε * riccatiSlowOp p ε) (g x) = g x := by
      have hmul := congrArg (fun T : State →L[ℝ] State ↦ T (g x)) (riccatiInvDiff_mul_sub h)
      simpa [mul_sub] using hmul
    rw [hint_D22']
    simp only [mul_apply_eq_comp]
    calc (riccatiInvDiff p ε) ((riccatiFastOp p ε) ((riccatiFastOp p ε)
            (expConv (riccatiFastOp p ε) g x))) +
          (riccatiInvDiff p ε) ((riccatiFastOp p ε) (g x)) -
          ((riccatiInvDiff p ε) ((riccatiSlowOp p ε) ((riccatiSlowOp p ε)
            (expConv (riccatiSlowOp p ε) g x))) +
            (riccatiInvDiff p ε) ((riccatiSlowOp p ε) (g x)))
        = ((riccatiInvDiff p ε) ((riccatiFastOp p ε) ((riccatiFastOp p ε)
            (expConv (riccatiFastOp p ε) g x))) -
          (riccatiInvDiff p ε) ((riccatiSlowOp p ε) ((riccatiSlowOp p ε)
            (expConv (riccatiSlowOp p ε) g x)))) +
          ((riccatiInvDiff p ε * riccatiFastOp p ε) (g x) -
            (riccatiInvDiff p ε * riccatiSlowOp p ε) (g x)) := by
          simp only [mul_apply_eq_comp]; abel
      _ = _ := by rw [hgx]
  exact h1.sub (hconv.const_smul ε⁻¹)

/-- Exact classical `C²` solution property of `[Sg](x)` for `-ε u'' + u' = B u + g(x)` with
`u(0) = 0` and `u'(L) = u'(0)`. -/
theorem ellipticInhomGreen_solves_ode {p : Params} {ε : ℝ} (h : IsRiccatiSmall p ε)
    (herr : ‖boundaryLayerError p ε‖ ≤ 1 / 2) {g : ℝ → State} (hg : Continuous g) :
    let u := ellipticInhomGreen p ε g
    (∀ x : ℝ, HasDerivAt u (deriv u x) x ∧ HasDerivAt (deriv u) (deriv (deriv u) x) x) ∧
    (∀ x : ℝ, -(ε • deriv (deriv u) x) + deriv u x = eqJacobianCLM p (u x) + g x) ∧
    u 0 = 0 ∧ deriv u p.L = deriv u 0 := by
  intro u
  have hd1 : ∀ x : ℝ, HasDerivAt u (greenFirstDeriv p ε g x) x :=
    hasDerivAt_ellipticInhomGreen h hg
  have hderiv1 : ∀ x : ℝ, deriv u x = greenFirstDeriv p ε g x := fun x ↦ (hd1 x).deriv
  have hd2 : ∀ x : ℝ, HasDerivAt (deriv u) (greenSecondDeriv p ε g x) x := fun x ↦ by
    rw [show deriv u = greenFirstDeriv p ε g from funext hderiv1]
    exact hasDerivAt_greenFirstDeriv h hg x
  have hderiv2 : ∀ x : ℝ, deriv (deriv u) x = greenSecondDeriv p ε g x := fun x ↦ (hd2 x).deriv
  have hcontD12 : Continuous (blockFundD12 p ε) :=
    continuous_iff_continuousAt.mpr fun y ↦ (blockFundD12_D22_ode h y).1.continuousAt
  have hcontD22 : Continuous (blockFundD22 p ε) :=
    continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_greenD22 p ε y).continuousAt
  have hcontD22' : Continuous (greenD22Deriv p ε) :=
    continuous_const.mul ((continuous_const.mul (continuous_const.mul
      (differentiable_exp_smul_const ℝ (riccatiFastOp p ε)).continuous)).sub
      (continuous_const.mul (continuous_const.mul
        (differentiable_exp_smul_const ℝ (riccatiSlowOp p ε)).continuous)))
  refine ⟨fun x ↦ ⟨hderiv1 x ▸ hd1 x, hderiv2 x ▸ hd2 x⟩, fun x ↦ ?_, ?_, ?_⟩
  · rw [hderiv1 x, hderiv2 x]
    set w₀ := invOneSubD22L p ε (∫ y in (0 : ℝ)..p.L, blockFundD22 p ε (p.L - y) (g y))
    change -(ε • (-(ε⁻¹ • greenD22Deriv p ε x w₀) -
        ε⁻¹ • ((∫ y in (0 : ℝ)..x, greenD22Deriv p ε (x - y) (g y)) + g x))) +
      (-(ε⁻¹ • blockFundD22 p ε x w₀) - ε⁻¹ • ∫ y in (0 : ℝ)..x, blockFundD22 p ε (x - y) (g y)) =
      eqJacobianCLM p (-(ε⁻¹ • blockFundD12 p ε x w₀) -
        ε⁻¹ • ∫ y in (0 : ℝ)..x, blockFundD12 p ε (x - y) (g y)) + g x
    have h1 : -(ε • (-(ε⁻¹ • greenD22Deriv p ε x w₀))) + -(ε⁻¹ • blockFundD22 p ε x w₀) =
        eqJacobianCLM p (-(ε⁻¹ • blockFundD12 p ε x w₀)) := by
      have hc := congrArg (fun T : State →L[ℝ] State ↦ -(ε⁻¹ • T w₀)) (greenD22_ode h x)
      simp only [add_apply, neg_apply, smul_apply, mul_apply_eq_comp] at hc
      have hsc : -(ε⁻¹ • (-(ε • greenD22Deriv p ε x w₀) + blockFundD22 p ε x w₀)) =
          -(ε • (-(ε⁻¹ • greenD22Deriv p ε x w₀))) + -(ε⁻¹ • blockFundD22 p ε x w₀) := by
        simp only [smul_add, smul_neg, smul_smul, mul_inv_cancel₀ h.1.ne',
          inv_mul_cancel₀ h.1.ne', one_smul, neg_neg]
        abel
      rw [← hsc, hc, map_neg, map_smul]
    have h2 : -(ε • (-(ε⁻¹ • ((∫ y in (0 : ℝ)..x, greenD22Deriv p ε (x - y) (g y)) + g x)))) +
        -(ε⁻¹ • ∫ y in (0 : ℝ)..x, blockFundD22 p ε (x - y) (g y)) =
        eqJacobianCLM p (-(ε⁻¹ • ∫ y in (0 : ℝ)..x, blockFundD12 p ε (x - y) (g y))) + g x := by
      have hcont1 : Continuous (fun y : ℝ ↦ -(ε • greenD22Deriv p ε (x - y) (g y))) :=
        ((hcontD22'.comp (continuous_const.sub continuous_id)).clm_apply hg).const_smul ε |>.neg
      have hcont2 : Continuous (fun y : ℝ ↦ blockFundD22 p ε (x - y) (g y)) :=
        (hcontD22.comp (continuous_const.sub continuous_id)).clm_apply hg
      have hlhs : -(ε • (-(ε⁻¹ • ((∫ y in (0 : ℝ)..x, greenD22Deriv p ε (x - y) (g y)) + g x)))) +
          -(ε⁻¹ • ∫ y in (0 : ℝ)..x, blockFundD22 p ε (x - y) (g y)) =
          (-(ε⁻¹ • ∫ y in (0 : ℝ)..x,
            (-(ε • greenD22Deriv p ε (x - y) (g y)) + blockFundD22 p ε (x - y) (g y)))) + g x := by
        rw [intervalIntegral.integral_add (hcont1.intervalIntegrable 0 x)
          (hcont2.intervalIntegrable 0 x), intervalIntegral.integral_neg,
          intervalIntegral.integral_smul]
        simp only [smul_add, smul_neg, smul_smul,
          inv_mul_cancel₀ h.1.ne', mul_inv_cancel₀ h.1.ne', one_smul, neg_neg]
        abel
      have hrhs : eqJacobianCLM p (-(ε⁻¹ • ∫ y in (0 : ℝ)..x, blockFundD12 p ε (x - y) (g y))) =
          -(ε⁻¹ • ∫ y in (0 : ℝ)..x, eqJacobianCLM p (blockFundD12 p ε (x - y) (g y))) := by
        have hcont3 : Continuous (fun y : ℝ ↦ blockFundD12 p ε (x - y) (g y)) :=
          (hcontD12.comp (continuous_const.sub continuous_id)).clm_apply hg
        rw [map_neg, map_smul, (eqJacobianCLM p).intervalIntegral_comp_comm
          (hcont3.intervalIntegrable 0 x)]
      rw [hlhs, hrhs]; congr 3
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      exact congrArg (fun T : State →L[ℝ] State ↦ T (g y)) (greenD22_ode h (x - y))
    rw [map_sub]
    calc -(ε • (-(ε⁻¹ • greenD22Deriv p ε x w₀) -
            ε⁻¹ • ((∫ y in (0 : ℝ)..x, greenD22Deriv p ε (x - y) (g y)) + g x))) +
          (-(ε⁻¹ • blockFundD22 p ε x w₀) -
            ε⁻¹ • ∫ y in (0 : ℝ)..x, blockFundD22 p ε (x - y) (g y))
        = (-(ε • (-(ε⁻¹ • greenD22Deriv p ε x w₀))) + -(ε⁻¹ • blockFundD22 p ε x w₀)) +
          (-(ε • (-(ε⁻¹ • ((∫ y in (0 : ℝ)..x, greenD22Deriv p ε (x - y) (g y)) + g x)))) +
            -(ε⁻¹ • ∫ y in (0 : ℝ)..x, blockFundD22 p ε (x - y) (g y))) := by
          simp only [smul_add, smul_neg, sub_eq_add_neg]; abel
      _ = eqJacobianCLM p (-(ε⁻¹ • blockFundD12 p ε x w₀)) +
          (eqJacobianCLM p (-(ε⁻¹ • ∫ y in (0 : ℝ)..x, blockFundD12 p ε (x - y) (g y))) + g x) := by
          rw [h1, h2]
      _ = eqJacobianCLM p (-(ε⁻¹ • blockFundD12 p ε x w₀)) -
          eqJacobianCLM p (ε⁻¹ • ∫ y in (0 : ℝ)..x, blockFundD12 p ε (x - y) (g y)) + g x := by
          simp only [map_neg]; abel
  · dsimp only [u, ellipticInhomGreen]
    simp [blockFundD12_zero]
  · rw [hderiv1 p.L, hderiv1 0]
    dsimp only [greenFirstDeriv]
    rw [blockFundD22_zero h, intervalIntegral.integral_same, smul_zero, sub_zero]
    set I_L := ∫ y in (0 : ℝ)..p.L, blockFundD22 p ε (p.L - y) (g y)
    have hmul : invOneSubD22L p ε I_L - blockFundD22 p ε p.L (invOneSubD22L p ε I_L) = I_L := by
      have hc := congrArg (fun T : State →L[ℝ] State ↦ T I_L)
        (invOneSubD22L_inv_props h herr).2.1
      simpa [sub_apply] using hc
    have hsum : blockFundD22 p ε p.L (invOneSubD22L p ε I_L) + I_L = invOneSubD22L p ε I_L :=
      (sub_eq_iff_eq_add'.mp hmul).symm
    change -(ε⁻¹ • blockFundD22 p ε p.L (invOneSubD22L p ε I_L)) - (ε⁻¹ • I_L) =
      -(ε⁻¹ • invOneSubD22L p ε I_L)
    rw [sub_eq_add_neg, ← neg_add, ← smul_add, hsum]

/-! ### Part 2: Appendix A.5 Splitting & Lemma 3.6 -/

/-- First Green's kernel term `I₁` in Appendix A.5. -/
noncomputable def greenTermI1 (p : Params) (ε : ℝ) (g : ℝ → State) (x : ℝ) : State :=
  ε⁻¹ • blockFundD12 p ε x (invOneSubD22L p ε (∫ y in (0 : ℝ)..p.L,
    (riccatiInvDiff p ε * riccatiFastOp p ε *
      NormedSpace.exp ((p.L - y) • riccatiFastOp p ε)) (g y)))

/-- Second Green's kernel term `I₂` in Appendix A.5. -/
noncomputable def greenTermI2 (p : Params) (ε : ℝ) (g : ℝ → State) (x : ℝ) : State :=
  ε⁻¹ • blockFundD12 p ε x (invOneSubD22L p ε (∫ y in (0 : ℝ)..p.L,
    (riccatiInvDiff p ε * riccatiSlowOp p ε *
      NormedSpace.exp ((p.L - y) • riccatiSlowOp p ε)) (g y)))

/-- Third Green's kernel term `I₃` in Appendix A.5. -/
noncomputable def greenTermI3 (p : Params) (ε : ℝ) (g : ℝ → State) (x : ℝ) : State :=
  ε⁻¹ • ∫ y in (0 : ℝ)..x,
    (riccatiInvDiff p ε * NormedSpace.exp ((x - y) • riccatiFastOp p ε)) (g y)

/-- Fourth Green's kernel term `I₄` in Appendix A.5. -/
noncomputable def greenTermI4 (p : Params) (ε : ℝ) (g : ℝ → State) (x : ℝ) : State :=
  ε⁻¹ • ∫ y in (0 : ℝ)..x,
    (riccatiInvDiff p ε * NormedSpace.exp ((x - y) • riccatiSlowOp p ε)) (g y)

/-- Appendix A.5 four-term decomposition `[Sg](x) = -I₁ + I₂ - I₃ + I₄`. -/
theorem ellipticInhomGreen_eq_four_terms (p : Params) (ε : ℝ) {g : ℝ → State} (hg : Continuous g)
    (x : ℝ) :
    ellipticInhomGreen p ε g x =
      -greenTermI1 p ε g x + greenTermI2 p ε g x - greenTermI3 p ε g x + greenTermI4 p ε g x := by
  have hcont22 : ∀ A : State →L[ℝ] State,
      Continuous (fun y : ℝ ↦ (riccatiInvDiff p ε * A *
        NormedSpace.exp ((p.L - y) • A)) (g y)) := fun A ↦
    (riccatiInvDiff p ε * A).continuous.comp
      (((differentiable_exp_smul_const ℝ A).continuous.comp
        (continuous_const.sub continuous_id)).clm_apply hg)
  have hcont12 : ∀ A : State →L[ℝ] State,
      Continuous (fun y : ℝ ↦ (riccatiInvDiff p ε *
        NormedSpace.exp ((x - y) • A)) (g y)) := fun A ↦
    (riccatiInvDiff p ε).continuous.comp
      (((differentiable_exp_smul_const ℝ A).continuous.comp
        (continuous_const.sub continuous_id)).clm_apply hg)
  have hfn22 : (fun y : ℝ ↦ blockFundD22 p ε (p.L - y) (g y)) =
      (fun y : ℝ ↦
        (riccatiInvDiff p ε * riccatiFastOp p ε *
          NormedSpace.exp ((p.L - y) • riccatiFastOp p ε)) (g y) -
        (riccatiInvDiff p ε * riccatiSlowOp p ε *
          NormedSpace.exp ((p.L - y) • riccatiSlowOp p ε)) (g y)) := by
    ext y; rw [blockFundD22_def]; simp only [mul_assoc, mul_apply_eq_comp, sub_apply, map_sub]
  have hfn12 : (fun y : ℝ ↦ blockFundD12 p ε (x - y) (g y)) =
      (fun y : ℝ ↦
        (riccatiInvDiff p ε * NormedSpace.exp ((x - y) • riccatiFastOp p ε)) (g y) -
        (riccatiInvDiff p ε * NormedSpace.exp ((x - y) • riccatiSlowOp p ε)) (g y)) := by
    ext y; rw [blockFundD12_def]; simp only [mul_apply_eq_comp, sub_apply, map_sub]
  dsimp only [ellipticInhomGreen, greenTermI1, greenTermI2, greenTermI3, greenTermI4]
  rw [hfn22, hfn12, intervalIntegral.integral_sub ((hcont22 _).intervalIntegrable 0 p.L)
      ((hcont22 _).intervalIntegrable 0 p.L),
    intervalIntegral.integral_sub ((hcont12 _).intervalIntegrable 0 x)
      ((hcont12 _).intervalIntegrable 0 x),
    map_sub, map_sub, smul_sub, smul_sub]
  abel

private lemma integral_exp_neg_div_le {ε a b : ℝ} (hε : 0 < ε) (_hab : a ≤ b) :
    (∫ y in a..b, Real.exp (-(y - a) / (2 * ε))) ≤ 2 * ε := by
  have hderiv : ∀ y ∈ uIcc a b,
      HasDerivAt (fun t : ℝ ↦ -2 * ε * Real.exp (-(t - a) / (2 * ε)))
        (Real.exp (-(y - a) / (2 * ε))) y := by
    intro y _
    have h1 : HasDerivAt (fun t : ℝ ↦ -(t - a) / (2 * ε)) (-(1 / (2 * ε))) y := by
      convert (((hasDerivAt_id y).sub_const a).neg.div_const (2 * ε)) using 1
      · ext t; simp
      · ring
    convert (h1.exp.const_mul (-2 * ε)) using 1
    field_simp [hε.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_exp.comp
      ((continuous_id.sub continuous_const).neg.div_const _)).intervalIntegrable a b)]
  have hexp_pos : 0 < Real.exp (-(b - a) / (2 * ε)) := Real.exp_pos _
  have hprod : 0 < 2 * ε * Real.exp (-(b - a) / (2 * ε)) := by positivity
  simp only [sub_self, neg_zero, zero_div, Real.exp_zero, mul_one]
  linarith

private lemma invOneSubD22L_mul_invDiff_fastOp {p : Params} {ε M₀ : ℝ}
    (hric : IsRiccatiSmall p ε) (hM₀ : 1 ≤ M₀)
    (hslowL : ‖NormedSpace.exp (p.L • riccatiSlowOp p ε)‖ ≤ M₀)
    (hfastL : ‖NormedSpace.exp (-p.L • riccatiFastOp p ε)‖ ≤ Real.exp (-p.L / (2 * ε)))
    (hinv_left : invOneSubD22L p ε * (1 - blockFundD22 p ε p.L) = 1)
    (hKR : (1 + 2 * (‖eqJacobianCLM p‖ + 1) * (1 + M₀)) * (2 / p.L) * ε ≤ 1 / 2) :
    ∃ M_WR : State →L[ℝ] State,
      ‖M_WR‖ ≤ 2 * (1 + 2 * (‖eqJacobianCLM p‖ + 1) * (1 + M₀)) ∧
      invOneSubD22L p ε * (riccatiInvDiff p ε * riccatiFastOp p ε) =
        -NormedSpace.exp (-p.L • riccatiFastOp p ε) -
          NormedSpace.exp (-p.L • riccatiFastOp p ε) * M_WR *
            NormedSpace.exp (-p.L • riccatiFastOp p ε) := by
  let _ : NormedAlgebra ℚ (State →L[ℝ] State) := .restrictScalars ℚ ℝ (State →L[ℝ] State)
  have hε := hric.1
  set b := ‖eqJacobianCLM p‖
  have hb_nn : 0 ≤ b := norm_nonneg _
  have hM₀_pos : 0 < M₀ := zero_lt_one.trans_le hM₀
  set E_neg := NormedSpace.exp (-p.L • riccatiFastOp p ε)
  have hepsD0_le : ‖ε • riccatiSlowOp p ε‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg hε.le]
    have h1 := mul_le_mul_of_nonneg_left (norm_riccatiSlowOp_le hric) hε.le
    have h2 : ε * (b + 1) ≤ 1 / 4 := by
      have hsq : ε * (b + 1) ≤ ε * (b + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) hε.le
      linarith [hric.2]
    linarith
  have hU_mul1 : (1 - ε • riccatiSlowOp p ε) * Ring.inverse (1 - ε • riccatiSlowOp p ε) = 1 :=
    Ring.mul_inverse_cancel _ (Units.oneSub _ (by linarith)).isUnit
  have hU_mul2 : Ring.inverse (1 - ε • riccatiSlowOp p ε) * (1 - ε • riccatiSlowOp p ε) = 1 :=
    Ring.inverse_mul_cancel _ (Units.oneSub _ (by linarith)).isUnit
  have hU_le : ‖Ring.inverse (1 - ε • riccatiSlowOp p ε)‖ ≤ 2 := by
    have hm1 : Ring.inverse (1 - ε • riccatiSlowOp p ε) -
        ε • riccatiSlowOp p ε * Ring.inverse (1 - ε • riccatiSlowOp p ε) = 1 := by
      simpa [sub_mul, one_mul] using hU_mul1
    have hm : Ring.inverse (1 - ε • riccatiSlowOp p ε) - 1 =
        ε • riccatiSlowOp p ε * Ring.inverse (1 - ε • riccatiSlowOp p ε) :=
      sub_eq_iff_eq_add'.mpr (eq_add_of_sub_eq hm1)
    have h3 : ‖ε • riccatiSlowOp p ε * Ring.inverse (1 - ε • riccatiSlowOp p ε)‖ ≤
        (1 / 2) * ‖Ring.inverse (1 - ε • riccatiSlowOp p ε)‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hepsD0_le (norm_nonneg _))
    have h4 : ‖Ring.inverse (1 - ε • riccatiSlowOp p ε)‖ ≤
        ‖Ring.inverse (1 - ε • riccatiSlowOp p ε) - 1‖ + 1 := by
      calc ‖Ring.inverse (1 - ε • riccatiSlowOp p ε)‖
          = ‖(Ring.inverse (1 - ε • riccatiSlowOp p ε) - 1) + 1‖ := by rw [sub_add_cancel]
        _ ≤ ‖Ring.inverse (1 - ε • riccatiSlowOp p ε) - 1‖ + ‖(1 : State →L[ℝ] State)‖ :=
            norm_add_le _ _
        _ = ‖Ring.inverse (1 - ε • riccatiSlowOp p ε) - 1‖ + 1 := by rw [norm_one]
    rw [hm] at h4; linarith
  set invDe : State →L[ℝ] State := ε • Ring.inverse (1 - ε • riccatiSlowOp p ε)
  have hDe_invDe : riccatiFastOp p ε * invDe = 1 := by
    dsimp only [invDe]
    rw [mul_smul_comm, riccatiFastOp_def, sub_mul, smul_sub, smul_mul_assoc, smul_smul,
      mul_inv_cancel₀ hε.ne', one_smul, one_mul]
    exact hU_mul1
  have hinvDe_De : invDe * riccatiFastOp p ε = 1 := by
    dsimp only [invDe]
    rw [smul_mul_assoc, riccatiFastOp_def, mul_sub, smul_sub, mul_smul_comm, smul_smul,
      mul_inv_cancel₀ hε.ne', one_smul, mul_one]
    simpa [mul_sub, mul_one] using hU_mul2
  have hinvDe_le : ‖invDe‖ ≤ 2 * ε := by
    dsimp only [invDe]
    rw [norm_smul, Real.norm_of_nonneg hε.le]
    exact (mul_le_mul_of_nonneg_left hU_le hε.le).trans_eq (mul_comm _ _)
  set R_L0 : State →L[ℝ] State :=
    1 - invDe * riccatiSlowOp p ε +
      invDe * riccatiSlowOp p ε * NormedSpace.exp (p.L • riccatiSlowOp p ε)
  set R_L : State →L[ℝ] State := R_L0 * E_neg
  have hinvDe_D0 : ‖invDe * riccatiSlowOp p ε‖ ≤ 2 * (b + 1) := by
    have hεb : ε * (b + 1) ≤ 1 := by nlinarith [hric.2, sq_nonneg b]
    exact (norm_mul_le _ _).trans
      ((mul_le_mul hinvDe_le (norm_riccatiSlowOp_le hric) (norm_nonneg _)
        (by positivity)).trans (by linarith))
  have hRL0_le : ‖R_L0‖ ≤ 1 + 2 * (b + 1) * (1 + M₀) := by
    dsimp only [R_L0]
    have ht1 := (norm_sub_le _ _).trans (add_le_add (by rw [norm_one]) hinvDe_D0)
    have ht2 : ‖invDe * riccatiSlowOp p ε * NormedSpace.exp (p.L • riccatiSlowOp p ε)‖ ≤
        2 * (b + 1) * M₀ :=
      (norm_mul_le _ _).trans (mul_le_mul hinvDe_D0 hslowL (norm_nonneg _) (by positivity))
    linarith [(norm_add_le _ _).trans (add_le_add ht1 ht2)]
  have hEneg_eps : ‖E_neg‖ ≤ (2 / p.L) * ε := by
    have hpos : 0 < p.L / (2 * ε) := div_pos p.hL (by positivity)
    have hexp1 : p.L / (2 * ε) ≤ Real.exp (p.L / (2 * ε)) := by
      linarith [Real.add_one_le_exp (p.L / (2 * ε))]
    have hexp2 : Real.exp (-p.L / (2 * ε)) ≤ (2 / p.L) * ε := by
      rw [show -p.L / (2 * ε) = -(p.L / (2 * ε)) by ring, Real.exp_neg]
      calc (Real.exp (p.L / (2 * ε)))⁻¹
          ≤ (p.L / (2 * ε))⁻¹ := inv_anti₀ hpos hexp1
        _ = (2 / p.L) * ε := by field_simp [p.hL.ne', hε.ne']
    exact hfastL.trans hexp2
  have hRL_le : ‖R_L‖ ≤ 1 / 2 := by
    have h1 : ‖R_L‖ ≤ (1 + 2 * (b + 1) * (1 + M₀)) * (2 / p.L) * ε :=
      (norm_mul_le _ _).trans ((mul_le_mul hRL0_le hEneg_eps (norm_nonneg _)
        (by positivity)).trans_eq (by ring))
    linarith
  have hWR_mul : (1 - R_L) * Ring.inverse (1 - R_L) = 1 :=
    Ring.mul_inverse_cancel _ (Units.oneSub _ (by linarith)).isUnit
  have hWR_left : Ring.inverse (1 - R_L) * (1 - R_L) = 1 :=
    Ring.inverse_mul_cancel _ (Units.oneSub _ (by linarith)).isUnit
  generalize Ring.inverse (1 - R_L) = W_R at hWR_mul hWR_left
  have hWR_le : ‖W_R‖ ≤ 2 := by
    have hm : W_R = 1 + R_L * W_R := eq_add_of_sub_eq (by simpa [sub_mul, one_mul] using hWR_mul)
    have h3 : ‖R_L * W_R‖ ≤ (1 / 2) * ‖W_R‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hRL_le (norm_nonneg _))
    have h4 : ‖W_R‖ ≤ 1 + ‖R_L * W_R‖ := by
      calc ‖W_R‖ = ‖(1 : State →L[ℝ] State) + R_L * W_R‖ := congrArg norm hm
        _ ≤ ‖(1 : State →L[ℝ] State)‖ + ‖R_L * W_R‖ := norm_add_le _ _
        _ = 1 + ‖R_L * W_R‖ := by rw [norm_one]
    linarith
  have hc_invDe_D0 : Commute invDe (riccatiSlowOp p ε) := by
    have hcU : Commute (1 - ε • riccatiSlowOp p ε) (riccatiSlowOp p ε) :=
      (Commute.one_left _).sub_left ((Commute.refl _).smul_left ε)
    have hcInv : Commute (Ring.inverse (1 - ε • riccatiSlowOp p ε)) (riccatiSlowOp p ε) := by
      calc Ring.inverse (1 - ε • riccatiSlowOp p ε) * riccatiSlowOp p ε
          = Ring.inverse (1 - ε • riccatiSlowOp p ε) *
              (riccatiSlowOp p ε * ((1 - ε • riccatiSlowOp p ε) *
                Ring.inverse (1 - ε • riccatiSlowOp p ε))) := by rw [hU_mul1, mul_one]
        _ = Ring.inverse (1 - ε • riccatiSlowOp p ε) *
              ((1 - ε • riccatiSlowOp p ε) * riccatiSlowOp p ε) *
              Ring.inverse (1 - ε • riccatiSlowOp p ε) := by simp only [mul_assoc, hcU.eq]
        _ = riccatiSlowOp p ε * Ring.inverse (1 - ε • riccatiSlowOp p ε) := by
              rw [← mul_assoc, hU_mul2, one_mul]
    exact hcInv.smul_left ε
  have hcS : Commute invDe (NormedSpace.exp (p.L • riccatiSlowOp p ε)) :=
    (hc_invDe_D0.smul_right p.L).exp_right
  have hcE : Commute invDe E_neg :=
    (Commute.smul_right (hinvDe_De.trans hDe_invDe.symm) (-p.L)).exp_right
  have hEneg_Epos : NormedSpace.exp (p.L • riccatiFastOp p ε) * E_neg = 1 := by
    have hc : Commute (p.L • riccatiFastOp p ε) (-p.L • riccatiFastOp p ε) := by
      ext v; simp only [mul_apply_eq_comp, smul_apply, map_smul, smul_smul, mul_comm]
    dsimp only [E_neg]
    rw [← NormedSpace.exp_add_of_commute hc, ← add_smul, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero]
  have hstep1 : (1 - blockFundD22 p ε p.L) * E_neg * invDe =
      -(riccatiInvDiff p ε * (1 - R_L)) := by
    have ha : (1 - blockFundD22 p ε p.L) * E_neg =
        riccatiInvDiff p ε * ((riccatiFastOp p ε - riccatiSlowOp p ε) * E_neg -
          riccatiFastOp p ε + riccatiSlowOp p ε * NormedSpace.exp (p.L • riccatiSlowOp p ε) *
            E_neg) := by
      rw [blockFundD22_def, sub_mul, one_mul, mul_assoc (riccatiInvDiff p ε),
        sub_mul (riccatiFastOp p ε * _), mul_assoc (riccatiFastOp p ε), hEneg_Epos, mul_one]
      conv_lhs =>
        congr
        rw [← one_mul E_neg, ← riccatiInvDiff_mul_sub hric, mul_assoc (riccatiInvDiff p ε)]
      rw [← mul_sub]; congr 1; simp only [sub_mul]; abel
    have hb : ((riccatiFastOp p ε - riccatiSlowOp p ε) * E_neg -
        riccatiFastOp p ε + riccatiSlowOp p ε * NormedSpace.exp (p.L • riccatiSlowOp p ε) *
          E_neg) * invDe = -(1 - R_L) := by
      dsimp only [R_L, R_L0]
      simp only [sub_mul, add_mul, mul_assoc]
      rw [one_mul, hcE.symm.eq, ← mul_assoc (riccatiFastOp p ε), hDe_invDe,
        ← mul_assoc (riccatiSlowOp p ε), hc_invDe_D0.symm.eq,
        ← mul_assoc (NormedSpace.exp (p.L • riccatiSlowOp p ε)), hcS.symm.eq,
        ← mul_assoc (riccatiSlowOp p ε), ← mul_assoc (riccatiSlowOp p ε), hc_invDe_D0.symm.eq]
      simp only [mul_assoc, one_mul, sub_eq_add_neg]; abel
    rw [ha, mul_assoc, hb, mul_neg]
  have hcW : Commute invDe W_R := by
    have hcRL : Commute invDe R_L := by
      dsimp only [R_L, R_L0]
      exact (((Commute.one_right _).sub_right
        ((Commute.refl _).mul_right hc_invDe_D0)).add_right
        ((((Commute.refl _).mul_right hc_invDe_D0).mul_right hcS))).mul_right hcE
    have hc1RL : Commute invDe (1 - R_L) := (Commute.one_right _).sub_right hcRL
    calc invDe * W_R = (W_R * (1 - R_L)) * (invDe * W_R) := by rw [hWR_left, one_mul]
      _ = W_R * ((1 - R_L) * invDe) * W_R := by simp only [mul_assoc]
      _ = W_R * (invDe * (1 - R_L)) * W_R := by rw [hc1RL.eq]
      _ = (W_R * invDe) * ((1 - R_L) * W_R) := by simp only [mul_assoc]
      _ = W_R * invDe := by rw [hWR_mul, mul_one]
  have hfactor : (1 - blockFundD22 p ε p.L) *
      (-(E_neg * W_R * invDe * (riccatiFastOp p ε - riccatiSlowOp p ε))) = 1 := by
    calc (1 - blockFundD22 p ε p.L) *
          (-(E_neg * W_R * invDe * (riccatiFastOp p ε - riccatiSlowOp p ε)))
        = -(((1 - blockFundD22 p ε p.L) * E_neg * invDe) * W_R *
            (riccatiFastOp p ε - riccatiSlowOp p ε)) := by
          simp only [mul_neg, mul_assoc, hcW.eq]
      _ = -((-(riccatiInvDiff p ε * (1 - R_L))) * W_R *
            (riccatiFastOp p ε - riccatiSlowOp p ε)) := by rw [hstep1]
      _ = riccatiInvDiff p ε * ((1 - R_L) * W_R) *
            (riccatiFastOp p ε - riccatiSlowOp p ε) := by
          simp only [neg_mul, neg_neg, mul_assoc]
      _ = 1 := by rw [hWR_mul, mul_one, riccatiInvDiff_mul_sub hric]
  have hinv_eq2 : invOneSubD22L p ε =
      -(E_neg * W_R * invDe * (riccatiFastOp p ε - riccatiSlowOp p ε)) := by
    calc invOneSubD22L p ε
        = invOneSubD22L p ε * ((1 - blockFundD22 p ε p.L) *
            (-(E_neg * W_R * invDe * (riccatiFastOp p ε - riccatiSlowOp p ε)))) := by
          rw [hfactor, mul_one]
      _ = (invOneSubD22L p ε * (1 - blockFundD22 p ε p.L)) *
            (-(E_neg * W_R * invDe * (riccatiFastOp p ε - riccatiSlowOp p ε))) :=
          (mul_assoc _ _ _).symm
      _ = -(E_neg * W_R * invDe * (riccatiFastOp p ε - riccatiSlowOp p ε)) := by
          rw [hinv_left, one_mul]
  have hWR_split : W_R = 1 + (W_R * R_L0) * E_neg := by
    have h1 : W_R = 1 + W_R * R_L :=
      eq_add_of_sub_eq (by simpa [mul_sub, mul_one] using hWR_left)
    conv_lhs => rw [h1]
    rw [mul_assoc]
  refine ⟨W_R * R_L0, (norm_mul_le _ _).trans (mul_le_mul hWR_le hRL0_le (norm_nonneg _)
    zero_le_two), ?_⟩
  calc invOneSubD22L p ε * (riccatiInvDiff p ε * riccatiFastOp p ε)
      = -((E_neg * W_R * invDe) *
          ((riccatiFastOp p ε - riccatiSlowOp p ε) * riccatiInvDiff p ε) *
          riccatiFastOp p ε) := by
        rw [hinv_eq2]; simp only [neg_mul, mul_assoc]
    _ = -(E_neg * W_R * (invDe * riccatiFastOp p ε)) := by
        rw [riccatiFastOp_sub_mul_invDiff hric, mul_one]; simp only [mul_assoc]
    _ = -(E_neg * (1 + (W_R * R_L0) * E_neg)) := by
        rw [hinvDe_De, mul_one]; conv_lhs => rw [hWR_split]
    _ = -E_neg - E_neg * (W_R * R_L0) * E_neg := by
        simp only [mul_add, mul_one, neg_add, sub_eq_add_neg, mul_assoc]

/-- **Lemma 3.6 (`\label{comparison2}`, Appendix A.5)**: uniform `O(ε)` error
estimate between the elliptic inhomogeneous Green's operator `[Sg](x)` and the reduced transport
integral `∫₀ˣ exp((x - y) • B) g(y) dy` on `[0, p.L]`, together with a uniform `O(1)` bound on
`‖[Sg](x)‖`. -/
theorem ellipticInhomGreen_asymptotics (p : Params) :
    ∃ ε₀ C_S M_S : ℝ, 0 < ε₀ ∧ 0 < C_S ∧ 0 < M_S ∧
      ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ {g : ℝ → State}, Continuous g →
        ∀ {M_g : ℝ}, 0 ≤ M_g → (∀ y ∈ Icc (0 : ℝ) p.L, ‖g y‖ ≤ M_g) →
          ∀ x ∈ Icc (0 : ℝ) p.L,
            ‖ellipticInhomGreen p ε g x -
              ∫ y in (0 : ℝ)..x, NormedSpace.exp ((x - y) • eqJacobianCLM p) (g y)‖ ≤
              C_S * ε * M_g ∧
            ‖ellipticInhomGreen p ε g x‖ ≤ M_S * M_g := by
  obtain ⟨ε₁, M₀, K_err, hε₁, hM₀, hK_err, hε₁_ric, hbounds⟩ :=
    singularPerturbation_operator_bounds p
  set b := ‖eqJacobianCLM p‖
  have hb_nn : 0 ≤ b := norm_nonneg _
  have hM₀_pos : 0 < M₀ := zero_lt_one.trans_le hM₀
  set C_slow := M₀ * (2 * b ^ 2 * p.L * Real.exp (2 * b ^ 2 * p.L))
  have hCs_nn : 0 ≤ C_slow := by have := p.hL; dsimp only [C_slow]; positivity
  set K_R := (1 + 2 * (b + 1) * (1 + M₀)) * (2 / p.L)
  have hKR_pos : 0 < K_R := by have := p.hL; dsimp only [K_R]; positivity
  set ε₀ := min ε₁ (1 / (2 * K_R))
  have hε₀ : 0 < ε₀ := lt_min hε₁ (by positivity)
  set C_S := 8 * (1 + M₀) * (b + 1) * M₀ * p.L +
    8 * (1 + M₀) * (1 + 2 * (b + 1) * (1 + M₀)) +
    4 + 4 * M₀ +
    4 * (b + 1) * M₀ * p.L + C_slow * p.L + 1
  set M_S := M₀ * p.L + C_S * ε₀ + 1
  have hCS_pos : 0 < C_S := by have := p.hL; dsimp only [C_S]; positivity
  have hMS_pos : 0 < M_S := by have := p.hL; dsimp only [M_S]; positivity
  refine ⟨ε₀, C_S, M_S, hε₀, hCS_pos, hMS_pos, fun ε hε hεle0 {g} hg {M_g} hMg hg_bd x hx ↦ ?_⟩
  let _ : NormedAlgebra ℚ (State →L[ℝ] State) := .restrictScalars ℚ ℝ (State →L[ℝ] State)
  have hεle : ε ≤ ε₁ := hεle0.trans (min_le_left _ _)
  obtain ⟨hε1, hinv_eq, _, hinv_left, hW_le, _, hfast_le, hfast_le1, hslow_all⟩ := hbounds ε hε hεle
  have hric : IsRiccatiSmall p ε :=
    ⟨hε, (mul_le_mul_of_nonneg_right hεle (sq_nonneg _)).trans hε₁_ric.2⟩
  have hinv_norm : ‖ε⁻¹ • riccatiInvDiff p ε‖ ≤ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
    exact (mul_le_mul_of_nonneg_left (norm_riccatiInvDiff_le hric) (inv_nonneg.mpr hε.le)).trans_eq
      (by field_simp [hε.ne'])
  set E_neg := NormedSpace.exp (-p.L • riccatiFastOp p ε)
  set W := Ring.inverse (1 - boundaryLayerError p ε)
  have hEneg_le : ‖E_neg‖ ≤ 1 := hfast_le1 p.L p.L_nonneg
  have hD12_Eneg_norm : ‖(ε⁻¹ • blockFundD12 p ε x) * E_neg‖ ≤ 2 * (1 + M₀) := by
    have heq : (ε⁻¹ • blockFundD12 p ε x) * E_neg =
        (ε⁻¹ • riccatiInvDiff p ε) *
          (NormedSpace.exp (-(p.L - x) • riccatiFastOp p ε) -
            NormedSpace.exp (x • riccatiSlowOp p ε) * E_neg) := by
      rw [blockFundD12_def, ← smul_mul_assoc, mul_assoc, sub_mul]
      have hc : Commute (x • riccatiFastOp p ε) (-p.L • riccatiFastOp p ε) := by
        ext v; simp only [mul_apply_eq_comp, smul_apply, map_smul, smul_smul, mul_comm]
      have hexp_eq : NormedSpace.exp (x • riccatiFastOp p ε) * E_neg =
          NormedSpace.exp (-(p.L - x) • riccatiFastOp p ε) := by
        dsimp only [E_neg]
        rw [← NormedSpace.exp_add_of_commute hc, ← add_smul,
          show x + -p.L = -(p.L - x) by ring]
      rw [hexp_eq]
    rw [heq]
    have ht1 : ‖NormedSpace.exp (x • riccatiSlowOp p ε) * E_neg‖ ≤ M₀ :=
      (norm_mul_le _ _).trans ((mul_le_mul (hslow_all x hx).1 hEneg_le (norm_nonneg _)
        hM₀_pos.le).trans_eq (mul_one _))
    have ht2 : ‖NormedSpace.exp (-(p.L - x) • riccatiFastOp p ε)‖ ≤ 1 :=
      hfast_le1 (p.L - x) (sub_nonneg.mpr hx.2)
    exact (norm_mul_le _ _).trans ((mul_le_mul hinv_norm ((norm_sub_le _ _).trans
      (add_le_add ht2 ht1)) (norm_nonneg _) zero_le_two).trans_eq (by ring))
  have hinvSlow_le : ‖riccatiInvDiff p ε * riccatiSlowOp p ε‖ ≤ 2 * (b + 1) * ε :=
    (norm_mul_le _ _).trans ((mul_le_mul (norm_riccatiInvDiff_le hric) (norm_riccatiSlowOp_le hric)
      (norm_nonneg _) (by positivity)).trans_eq (by ring))
  -- 1. Bound on I₂
  have hI2_le : ‖greenTermI2 p ε g x‖ ≤ 8 * (1 + M₀) * (b + 1) * M₀ * p.L * ε * M_g := by
    dsimp only [greenTermI2]; rw [← smul_apply, hinv_eq, neg_apply, map_neg, norm_neg,
      ← mul_apply_eq_comp, ← mul_assoc]
    have hint2 : ‖∫ y in (0 : ℝ)..p.L, (riccatiInvDiff p ε * riccatiSlowOp p ε *
        NormedSpace.exp ((p.L - y) • riccatiSlowOp p ε)) (g y)‖ ≤
        2 * (b + 1) * ε * M₀ * M_g * p.L := by
      have hbnd : ∀ y ∈ uIoc 0 p.L, ‖(riccatiInvDiff p ε * riccatiSlowOp p ε *
          NormedSpace.exp ((p.L - y) • riccatiSlowOp p ε)) (g y)‖ ≤
          2 * (b + 1) * ε * M₀ * M_g := fun y hy ↦ by
        rw [uIoc_of_le p.L_nonneg] at hy
        have hyIcc : y ∈ Icc (0 : ℝ) p.L := ⟨hy.1.le, hy.2⟩
        have hLy : p.L - y ∈ Icc (0 : ℝ) p.L := ⟨sub_nonneg.mpr hy.2, by linarith [hy.1]⟩
        exact (le_opNorm _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
          (mul_le_mul hinvSlow_le (hslow_all (p.L - y) hLy).1 (norm_nonneg _) (by positivity)))
          (hg_bd y hyIcc) (norm_nonneg _) (by positivity))
      simpa [sub_zero, abs_of_nonneg p.L_nonneg] using
        intervalIntegral.norm_integral_le_of_norm_le_const hbnd
    have hstep1 : ‖W (∫ y in (0 : ℝ)..p.L, (riccatiInvDiff p ε *
        riccatiSlowOp p ε * NormedSpace.exp ((p.L - y) • riccatiSlowOp p ε)) (g y))‖ ≤
        2 * (2 * (b + 1) * ε * M₀ * M_g * p.L) :=
      (le_opNorm _ _).trans (mul_le_mul hW_le hint2 (norm_nonneg _) zero_le_two)
    rw [mul_apply_eq_comp ((ε⁻¹ • blockFundD12 p ε x) * E_neg) W]
    exact (le_opNorm _ _).trans ((mul_le_mul hD12_Eneg_norm hstep1 (norm_nonneg _)
      (by positivity)).trans_eq
      (by ring : 2 * (1 + M₀) * (2 * (2 * (b + 1) * ε * M₀ * M_g * p.L)) =
        8 * (1 + M₀) * (b + 1) * M₀ * p.L * ε * M_g))
  -- 2. Bound on -I₁ - I₃ via exact two-sided E_neg factorization of invOneSubD22L * (K * D_ε)
  set J_fast := ∫ y in (0 : ℝ)..p.L,
    (riccatiInvDiff p ε * riccatiFastOp p ε *
      NormedSpace.exp ((p.L - y) • riccatiFastOp p ε)) (g y)
  set J_fast0 := ∫ y in (0 : ℝ)..p.L, NormedSpace.exp ((p.L - y) • riccatiFastOp p ε) (g y)
  have hI13_le : ‖-greenTermI1 p ε g x - greenTermI3 p ε g x‖ ≤
      (8 * (1 + M₀) * (1 + 2 * (b + 1) * (1 + M₀)) + 4 + 4 * M₀) * ε * M_g := by
    have hcont0 : Continuous (fun y : ℝ ↦
        NormedSpace.exp ((p.L - y) • riccatiFastOp p ε) (g y)) :=
      (((differentiable_exp_smul_const ℝ _).continuous.comp
        (continuous_const.sub continuous_id)).clm_apply hg)
    have hEnegJ0 : E_neg J_fast0 =
        ∫ y in (0 : ℝ)..p.L, NormedSpace.exp ((-y) • riccatiFastOp p ε) (g y) := by
      dsimp only [E_neg, J_fast0]
      rw [← (NormedSpace.exp (-p.L • riccatiFastOp p ε)).intervalIntegral_comp_comm
        (hcont0.intervalIntegrable 0 p.L)]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      have hc : Commute (-p.L • riccatiFastOp p ε) ((p.L - y) • riccatiFastOp p ε) := by
        ext v; simp only [mul_apply_eq_comp, smul_apply, map_smul, smul_smul, mul_comm]
      change (NormedSpace.exp (-p.L • riccatiFastOp p ε) *
        NormedSpace.exp ((p.L - y) • riccatiFastOp p ε)) (g y) = _
      rw [← NormedSpace.exp_add_of_commute hc, ← add_smul, show -p.L + (p.L - y) = -y by ring]
    have hint_0L : ‖E_neg J_fast0‖ ≤ 2 * ε * M_g := by
      rw [hEnegJ0]
      have hbnd : ∀ y ∈ uIoc 0 p.L,
          ‖NormedSpace.exp ((-y) • riccatiFastOp p ε) (g y)‖ ≤
            M_g * Real.exp (-y / (2 * ε)) := fun y hy ↦ by
        rw [uIoc_of_le p.L_nonneg] at hy
        calc ‖NormedSpace.exp ((-y) • riccatiFastOp p ε) (g y)‖
            ≤ ‖NormedSpace.exp ((-y) • riccatiFastOp p ε)‖ * ‖g y‖ := le_opNorm _ _
          _ ≤ Real.exp (-y / (2 * ε)) * M_g :=
              mul_le_mul (hfast_le y hy.1.le) (hg_bd y ⟨hy.1.le, hy.2⟩) (norm_nonneg _)
                (Real.exp_nonneg _)
          _ = M_g * Real.exp (-y / (2 * ε)) := mul_comm _ _
      have h0L := integral_exp_neg_div_le hε p.L_nonneg
      simp only [sub_zero] at h0L
      calc ‖∫ y in (0 : ℝ)..p.L, NormedSpace.exp ((-y) • riccatiFastOp p ε) (g y)‖
          ≤ ∫ y in (0 : ℝ)..p.L, M_g * Real.exp (-y / (2 * ε)) :=
            intervalIntegral.norm_integral_le_of_norm_le p.L_nonneg
              (Filter.Eventually.of_forall fun y hy ↦ hbnd y (by rwa [uIoc_of_le p.L_nonneg]))
              (((Real.continuous_exp.comp
                (continuous_id.neg.div_const _)).const_mul M_g).intervalIntegrable 0 p.L)
        _ = M_g * ∫ y in (0 : ℝ)..p.L, Real.exp (-y / (2 * ε)) :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ M_g * (2 * ε) := mul_le_mul_of_nonneg_left h0L hMg
        _ = 2 * ε * M_g := by ring
    have hKR_eps : (1 + 2 * (‖eqJacobianCLM p‖ + 1) * (1 + M₀)) * (2 / p.L) * ε ≤ 1 / 2 := by
      calc (1 + 2 * (‖eqJacobianCLM p‖ + 1) * (1 + M₀)) * (2 / p.L) * ε
          = K_R * ε := rfl
        _ ≤ K_R * (1 / (2 * K_R)) :=
            mul_le_mul_of_nonneg_left (hεle0.trans (min_le_right _ _)) hKR_pos.le
        _ = 1 / 2 := by field_simp [hKR_pos.ne']
    obtain ⟨M_WR, hMWR_le, hinv_prod⟩ := invOneSubD22L_mul_invDiff_fastOp hric hM₀
      (hslow_all p.L (right_mem_Icc.mpr p.L_nonneg)).1 (hfast_le p.L p.L_nonneg)
      hinv_left hKR_eps
    have hJfast_pull : J_fast = (riccatiInvDiff p ε * riccatiFastOp p ε) J_fast0 := by
      dsimp only [J_fast, J_fast0]
      rw [← (riccatiInvDiff p ε * riccatiFastOp p ε).intervalIntegral_comp_comm
        (hcont0.intervalIntegrable 0 p.L)]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      rw [mul_apply_eq_comp]
    have hI1_rew : -greenTermI1 p ε g x =
        (ε⁻¹ • blockFundD12 p ε x) (E_neg J_fast0) +
        ((ε⁻¹ • blockFundD12 p ε x) * E_neg) (M_WR (E_neg J_fast0)) := by
      change -(ε⁻¹ • blockFundD12 p ε x) (invOneSubD22L p ε J_fast) = _
      rw [hJfast_pull, ← mul_apply_eq_comp (invOneSubD22L p ε), hinv_prod,
        sub_apply, neg_apply, map_sub, map_neg, neg_sub, sub_eq_add_neg,
        mul_apply_eq_comp (E_neg * M_WR), mul_apply_eq_comp E_neg,
        mul_apply_eq_comp (ε⁻¹ • blockFundD12 p ε x)]
      abel
    have hpartR : ‖((ε⁻¹ • blockFundD12 p ε x) * E_neg) (M_WR (E_neg J_fast0))‖ ≤
        8 * (1 + M₀) * (1 + 2 * (b + 1) * (1 + M₀)) * ε * M_g :=
      (le_opNorm _ _).trans ((mul_le_mul hD12_Eneg_norm ((le_opNorm _ _).trans
        (mul_le_mul hMWR_le hint_0L (norm_nonneg _) (by positivity))) (norm_nonneg _)
        (by positivity)).trans_eq (by dsimp only [b]; ring))
    have hlead : (ε⁻¹ • blockFundD12 p ε x) (E_neg J_fast0) - greenTermI3 p ε g x =
        (ε⁻¹ • riccatiInvDiff p ε)
          (∫ y in x..p.L, NormedSpace.exp ((x - y) • riccatiFastOp p ε) (g y)) -
        (ε⁻¹ • riccatiInvDiff p ε) (NormedSpace.exp (x • riccatiSlowOp p ε)
          (∫ y in (0 : ℝ)..p.L, NormedSpace.exp ((-y) • riccatiFastOp p ε) (g y))) := by
      have hcont_neg : Continuous (fun y : ℝ ↦
          NormedSpace.exp ((-y) • riccatiFastOp p ε) (g y)) :=
        (((differentiable_exp_smul_const ℝ _).continuous.comp continuous_neg).clm_apply hg)
      have hcont_xy : Continuous (fun y : ℝ ↦
          NormedSpace.exp ((x - y) • riccatiFastOp p ε) (g y)) :=
        (((differentiable_exp_smul_const ℝ _).continuous.comp
          (continuous_const.sub continuous_id)).clm_apply hg)
      have hEx : NormedSpace.exp (x • riccatiFastOp p ε)
          (∫ y in (0 : ℝ)..p.L, NormedSpace.exp ((-y) • riccatiFastOp p ε) (g y)) =
          ∫ y in (0 : ℝ)..p.L, NormedSpace.exp ((x - y) • riccatiFastOp p ε) (g y) := by
        rw [← (NormedSpace.exp (x • riccatiFastOp p ε)).intervalIntegral_comp_comm
          (hcont_neg.intervalIntegrable 0 p.L)]
        refine intervalIntegral.integral_congr fun y _ ↦ ?_
        have hc : Commute (x • riccatiFastOp p ε) ((-y) • riccatiFastOp p ε) := by
          ext v; simp only [mul_apply_eq_comp, smul_apply, map_smul, smul_smul, mul_comm]
        change (NormedSpace.exp (x • riccatiFastOp p ε) *
          NormedSpace.exp ((-y) • riccatiFastOp p ε)) (g y) = _
        rw [← NormedSpace.exp_add_of_commute hc, ← add_smul, ← sub_eq_add_neg]
      have hI3_eq : greenTermI3 p ε g x = (ε⁻¹ • riccatiInvDiff p ε)
          (∫ y in (0 : ℝ)..x, NormedSpace.exp ((x - y) • riccatiFastOp p ε) (g y)) := by
        dsimp only [greenTermI3]
        rw [smul_apply, ← (riccatiInvDiff p ε).intervalIntegral_comp_comm
          (hcont_xy.intervalIntegrable 0 x)]
        rfl
      have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hcont_xy.intervalIntegrable 0 x) (hcont_xy.intervalIntegrable x p.L)
      rw [hEnegJ0, blockFundD12_def, ← smul_mul_assoc, mul_apply_eq_comp, sub_apply, hEx, map_sub,
        hI3_eq, ← hadj, map_add]
      abel
    have htail1 : ‖(ε⁻¹ • riccatiInvDiff p ε)
        (∫ y in x..p.L, NormedSpace.exp ((x - y) • riccatiFastOp p ε) (g y))‖ ≤ 4 * ε * M_g := by
      have hint_xL : ‖∫ y in x..p.L, NormedSpace.exp ((x - y) • riccatiFastOp p ε) (g y)‖ ≤
          2 * ε * M_g := by
        have hbnd : ∀ y ∈ uIoc x p.L,
            ‖NormedSpace.exp ((x - y) • riccatiFastOp p ε) (g y)‖ ≤
              M_g * Real.exp (-(y - x) / (2 * ε)) := fun y hy ↦ by
          rw [uIoc_of_le hx.2] at hy
          have hxy : x - y = -(y - x) := by ring
          calc ‖NormedSpace.exp ((x - y) • riccatiFastOp p ε) (g y)‖
              ≤ ‖NormedSpace.exp ((x - y) • riccatiFastOp p ε)‖ * ‖g y‖ := le_opNorm _ _
            _ ≤ Real.exp (-(y - x) / (2 * ε)) * M_g := by
                rw [hxy]; exact mul_le_mul (hfast_le (y - x) (sub_nonneg.mpr hy.1.le))
                  (hg_bd y ⟨hx.1.trans hy.1.le, hy.2⟩) (norm_nonneg _) (Real.exp_nonneg _)
            _ = M_g * Real.exp (-(y - x) / (2 * ε)) := mul_comm _ _
        calc ‖∫ y in x..p.L, NormedSpace.exp ((x - y) • riccatiFastOp p ε) (g y)‖
            ≤ ∫ y in x..p.L, M_g * Real.exp (-(y - x) / (2 * ε)) :=
              intervalIntegral.norm_integral_le_of_norm_le hx.2
                (Filter.Eventually.of_forall fun y hy ↦ hbnd y (by rwa [uIoc_of_le hx.2]))
                (((Real.continuous_exp.comp
                  ((continuous_id.sub continuous_const).neg.div_const _)).const_mul
                  M_g).intervalIntegrable x p.L)
          _ = M_g * ∫ y in x..p.L, Real.exp (-(y - x) / (2 * ε)) :=
              intervalIntegral.integral_const_mul _ _
          _ ≤ M_g * (2 * ε) := mul_le_mul_of_nonneg_left (integral_exp_neg_div_le hε hx.2) hMg
          _ = 2 * ε * M_g := by ring
      exact (le_opNorm _ _).trans
        ((mul_le_mul hinv_norm hint_xL (norm_nonneg _) zero_le_two).trans_eq (by ring))
    have htail2 : ‖(ε⁻¹ • riccatiInvDiff p ε) (NormedSpace.exp (x • riccatiSlowOp p ε)
        (∫ y in (0 : ℝ)..p.L, NormedSpace.exp ((-y) • riccatiFastOp p ε) (g y)))‖ ≤
        4 * M₀ * ε * M_g := by
      rw [← hEnegJ0]
      exact (le_opNorm _ _).trans ((mul_le_mul hinv_norm ((le_opNorm _ _).trans
        (mul_le_mul (hslow_all x hx).1 hint_0L (norm_nonneg _) hM₀_pos.le))
        (norm_nonneg _) zero_le_two).trans_eq
        (by ring : 2 * (M₀ * (2 * ε * M_g)) = 4 * M₀ * ε * M_g))
    have hrearr : (ε⁻¹ • blockFundD12 p ε x) (E_neg J_fast0) +
        ((ε⁻¹ • blockFundD12 p ε x) * E_neg) (M_WR (E_neg J_fast0)) -
        greenTermI3 p ε g x =
        ((ε⁻¹ • blockFundD12 p ε x) (E_neg J_fast0) - greenTermI3 p ε g x) +
        ((ε⁻¹ • blockFundD12 p ε x) * E_neg) (M_WR (E_neg J_fast0)) := by abel
    rw [hI1_rew, hrearr, hlead]
    have htri := (norm_add_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add htail1 htail2)) hpartR)
    calc ‖((ε⁻¹ • riccatiInvDiff p ε)
            (∫ y in x..p.L, NormedSpace.exp ((x - y) • riccatiFastOp p ε) (g y)) -
          (ε⁻¹ • riccatiInvDiff p ε) (NormedSpace.exp (x • riccatiSlowOp p ε)
            (∫ y in (0 : ℝ)..p.L, NormedSpace.exp ((-y) • riccatiFastOp p ε) (g y)))) +
          ((ε⁻¹ • blockFundD12 p ε x) * E_neg) (M_WR (E_neg J_fast0))‖
        ≤ 4 * ε * M_g + 4 * M₀ * ε * M_g +
          8 * (1 + M₀) * (1 + 2 * (b + 1) * (1 + M₀)) * ε * M_g := htri
      _ = (8 * (1 + M₀) * (1 + 2 * (b + 1) * (1 + M₀)) + 4 + 4 * M₀) * ε * M_g := by ring
  -- 3. Bound on I₄ - ∫₀ˣ exp((x - y) • B) g(y) dy
  have hI4_le : ‖greenTermI4 p ε g x -
      ∫ y in (0 : ℝ)..x, NormedSpace.exp ((x - y) • eqJacobianCLM p) (g y)‖ ≤
      (4 * (b + 1) * M₀ * p.L + C_slow * p.L) * ε * M_g := by
    have hcont_slow : Continuous (fun y : ℝ ↦
        NormedSpace.exp ((x - y) • riccatiSlowOp p ε) (g y)) :=
      (((differentiable_exp_smul_const ℝ _).continuous.comp
        (continuous_const.sub continuous_id)).clm_apply hg)
    have hcont_B : Continuous (fun y : ℝ ↦
        NormedSpace.exp ((x - y) • eqJacobianCLM p) (g y)) :=
      (((differentiable_exp_smul_const ℝ _).continuous.comp
        (continuous_const.sub continuous_id)).clm_apply hg)
    set J_slow := ∫ y in (0 : ℝ)..x, NormedSpace.exp ((x - y) • riccatiSlowOp p ε) (g y)
    have hJslow_le : ‖J_slow‖ ≤ M₀ * M_g * p.L := by
      have hbnd : ∀ y ∈ uIoc 0 x,
          ‖NormedSpace.exp ((x - y) • riccatiSlowOp p ε) (g y)‖ ≤ M₀ * M_g := fun y hy ↦ by
        rw [uIoc_of_le hx.1] at hy
        exact (le_opNorm _ _).trans (mul_le_mul
          (hslow_all (x - y) ⟨sub_nonneg.mpr hy.2, by linarith [hy.1, hx.2]⟩).1
          (hg_bd y ⟨hy.1.le, hy.2.trans hx.2⟩) (norm_nonneg _) hM₀_pos.le)
      calc ‖J_slow‖ ≤ (M₀ * M_g) * |x - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hbnd
        _ = M₀ * M_g * x := by rw [sub_zero, abs_of_nonneg hx.1]
        _ ≤ M₀ * M_g * p.L := mul_le_mul_of_nonneg_left hx.2 (by positivity)
    have hI4_eq : greenTermI4 p ε g x = (ε⁻¹ • riccatiInvDiff p ε) J_slow := by
      dsimp only [greenTermI4, J_slow]
      rw [smul_apply, ← (riccatiInvDiff p ε).intervalIntegral_comp_comm
        (hcont_slow.intervalIntegrable 0 x)]
      rfl
    have hinv_diff : ‖ε⁻¹ • riccatiInvDiff p ε - 1‖ ≤ 4 * (b + 1) * ε := by
      have heq : ε⁻¹ • riccatiInvDiff p ε - 1 =
          ε⁻¹ • (riccatiInvDiff p ε - ε • (1 : State →L[ℝ] State)) := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
      rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
      have h1 := norm_riccatiInvDiff_sub_smul_one_le hric
      have hS := norm_riccatiSlowOp_le hric
      calc ε⁻¹ * ‖riccatiInvDiff p ε - ε • 1‖
          ≤ ε⁻¹ * (4 * ε ^ 2 * ‖riccatiSlowOp p ε‖) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hε.le)
        _ = 4 * ε * ‖riccatiSlowOp p ε‖ := by field_simp [hε.ne']
        _ ≤ 4 * ε * (b + 1) := mul_le_mul_of_nonneg_left hS (by positivity)
        _ = 4 * (b + 1) * ε := by ring
    have hp1 : ‖(ε⁻¹ • riccatiInvDiff p ε - 1) J_slow‖ ≤ 4 * (b + 1) * M₀ * p.L * ε * M_g :=
      (le_opNorm _ _).trans
        ((mul_le_mul hinv_diff hJslow_le (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have hp2 : ‖J_slow - ∫ y in (0 : ℝ)..x, NormedSpace.exp ((x - y) • eqJacobianCLM p) (g y)‖ ≤
        C_slow * p.L * ε * M_g := by
      dsimp only [J_slow]
      rw [← intervalIntegral.integral_sub (hcont_slow.intervalIntegrable 0 x)
        (hcont_B.intervalIntegrable 0 x)]
      have hbnd : ∀ y ∈ uIoc 0 x, ‖NormedSpace.exp ((x - y) • riccatiSlowOp p ε) (g y) -
          NormedSpace.exp ((x - y) • eqJacobianCLM p) (g y)‖ ≤ C_slow * ε * M_g := fun y hy ↦ by
        rw [uIoc_of_le hx.1] at hy; rw [← sub_apply]
        exact (le_opNorm _ _).trans (mul_le_mul
          (hslow_all (x - y) ⟨sub_nonneg.mpr hy.2, by linarith [hy.1, hx.2]⟩).2.2
          (hg_bd y ⟨hy.1.le, hy.2.trans hx.2⟩) (norm_nonneg _) (by positivity))
      calc ‖∫ y in (0 : ℝ)..x, (NormedSpace.exp ((x - y) • riccatiSlowOp p ε) (g y) -
              NormedSpace.exp ((x - y) • eqJacobianCLM p) (g y))‖
          ≤ (C_slow * ε * M_g) * |x - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hbnd
        _ = (C_slow * ε * M_g) * x := by rw [sub_zero, abs_of_nonneg hx.1]
        _ ≤ (C_slow * ε * M_g) * p.L :=
            mul_le_mul_of_nonneg_left hx.2 (mul_nonneg (mul_nonneg hCs_nn hε.le) hMg)
        _ = C_slow * p.L * ε * M_g := by ring
    rw [hI4_eq]
    have hsplit4 : (ε⁻¹ • riccatiInvDiff p ε) J_slow -
        ∫ y in (0 : ℝ)..x, NormedSpace.exp ((x - y) • eqJacobianCLM p) (g y) =
        (ε⁻¹ • riccatiInvDiff p ε - 1) J_slow +
        (J_slow - ∫ y in (0 : ℝ)..x, NormedSpace.exp ((x - y) • eqJacobianCLM p) (g y)) := by
      rw [sub_apply, one_apply_eq_self]; abel
    rw [hsplit4]
    exact ((norm_add_le _ _).trans (add_le_add hp1 hp2)).trans_eq (by ring)
  -- Combine all four terms
  have herr_total : ‖ellipticInhomGreen p ε g x -
      ∫ y in (0 : ℝ)..x, NormedSpace.exp ((x - y) • eqJacobianCLM p) (g y)‖ ≤ C_S * ε * M_g := by
    rw [ellipticInhomGreen_eq_four_terms p ε hg x]
    have hgroup : -greenTermI1 p ε g x + greenTermI2 p ε g x - greenTermI3 p ε g x +
        greenTermI4 p ε g x -
        ∫ y in (0 : ℝ)..x, NormedSpace.exp ((x - y) • eqJacobianCLM p) (g y) =
        (-greenTermI1 p ε g x - greenTermI3 p ε g x) + greenTermI2 p ε g x +
        (greenTermI4 p ε g x -
          ∫ y in (0 : ℝ)..x, NormedSpace.exp ((x - y) • eqJacobianCLM p) (g y)) := by abel
    rw [hgroup]
    have htri := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add hI13_le hI2_le)) hI4_le)
    have hnn : 0 ≤ ε * M_g := mul_nonneg hε.le hMg
    have hcoeff : ((8 * (1 + M₀) * (1 + 2 * (b + 1) * (1 + M₀)) + 4 + 4 * M₀) * ε * M_g +
        8 * (1 + M₀) * (b + 1) * M₀ * p.L * ε * M_g) +
        (4 * (b + 1) * M₀ * p.L + C_slow * p.L) * ε * M_g + 1 * (ε * M_g) =
        C_S * ε * M_g := by dsimp only [C_S]; ring
    linarith
  have hred_le : ‖∫ y in (0 : ℝ)..x, NormedSpace.exp ((x - y) • eqJacobianCLM p) (g y)‖ ≤
      M₀ * p.L * M_g := by
    have hbnd : ∀ y ∈ uIoc 0 x,
        ‖NormedSpace.exp ((x - y) • eqJacobianCLM p) (g y)‖ ≤ M₀ * M_g := fun y hy ↦ by
      rw [uIoc_of_le hx.1] at hy
      exact (le_opNorm _ _).trans (mul_le_mul
        (hslow_all (x - y) ⟨sub_nonneg.mpr hy.2, by linarith [hy.1, hx.2]⟩).2.1
        (hg_bd y ⟨hy.1.le, hy.2.trans hx.2⟩) (norm_nonneg _) hM₀_pos.le)
    calc ‖∫ y in (0 : ℝ)..x, NormedSpace.exp ((x - y) • eqJacobianCLM p) (g y)‖
        ≤ (M₀ * M_g) * |x - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbnd
      _ = (M₀ * M_g) * x := by rw [sub_zero, abs_of_nonneg hx.1]
      _ ≤ (M₀ * M_g) * p.L :=
          mul_le_mul_of_nonneg_left hx.2 (mul_nonneg hM₀_pos.le hMg)
      _ = M₀ * p.L * M_g := by ring
  refine ⟨herr_total, ?_⟩
  have htri2 : ‖ellipticInhomGreen p ε g x‖ ≤
      ‖ellipticInhomGreen p ε g x -
        ∫ y in (0 : ℝ)..x, NormedSpace.exp ((x - y) • eqJacobianCLM p) (g y)‖ +
      ‖∫ y in (0 : ℝ)..x, NormedSpace.exp ((x - y) • eqJacobianCLM p) (g y)‖ := by
    calc ‖ellipticInhomGreen p ε g x‖
        = ‖(ellipticInhomGreen p ε g x -
            ∫ y in (0 : ℝ)..x, NormedSpace.exp ((x - y) • eqJacobianCLM p) (g y)) +
          ∫ y in (0 : ℝ)..x, NormedSpace.exp ((x - y) • eqJacobianCLM p) (g y)‖ := by
          rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have h1 : C_S * ε * M_g ≤ C_S * ε₀ * M_g :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεle0 hCS_pos.le) hMg
  have hMS_eq : M₀ * p.L * M_g + C_S * ε₀ * M_g + 1 * M_g = M_S * M_g := by
    dsimp only [M_S]; ring
  linarith

/-- Continuity of `x ↦ [Sg](x)` for any continuous forcing `g : ℝ → State`. -/
lemma continuous_ellipticInhomGreen (p : Params) (ε : ℝ) {g : ℝ → State} (hg : Continuous g) :
    Continuous (ellipticInhomGreen p ε g) := by
  have hcontD12 : Continuous (blockFundD12 p ε) := by
    rw [funext (blockFundD12_def p ε)]
    exact continuous_const.mul ((differentiable_exp_smul_const ℝ _).continuous.sub
      (differentiable_exp_smul_const ℝ _).continuous)
  have hcontExp : ∀ A : State →L[ℝ] State, Continuous (expConv A g) := fun A ↦ by
    have h1 : Continuous (fun y : ℝ ↦ NormedSpace.exp ((-y) • A) (g y)) :=
      (((differentiable_exp_smul_const ℝ A).continuous.comp continuous_neg).clm_apply hg)
    exact (differentiable_exp_smul_const ℝ A).continuous.clm_apply
      (intervalIntegral.continuous_primitive (fun a b ↦ h1.intervalIntegrable a b) 0)
  rw [funext (ellipticInhomGreen_def p ε g)]
  have hc1 : Continuous (fun x : ℝ ↦ -(ε⁻¹ • blockFundD12 p ε x (invOneSubD22L p ε
      (∫ y in (0 : ℝ)..p.L, blockFundD22 p ε (p.L - y) (g y))))) :=
    ((hcontD12.clm_apply continuous_const).const_smul ε⁻¹).neg
  have hc2 : Continuous (fun x : ℝ ↦ ∫ y in (0 : ℝ)..x, blockFundD12 p ε (x - y) (g y)) := by
    rw [funext (integral_blockFundD12_eq p ε hg)]
    exact ((riccatiInvDiff p ε).continuous.comp (hcontExp _)).sub
      ((riccatiInvDiff p ε).continuous.comp (hcontExp _))
  exact hc1.sub (hc2.const_smul ε⁻¹)

/-- Linearity of `g ↦ [Sg](x)` with respect to differences of continuous functions. -/
lemma ellipticInhomGreen_sub (p : Params) (ε : ℝ) {g₁ g₂ : ℝ → State}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (x : ℝ) :
    ellipticInhomGreen p ε (fun y ↦ g₁ y - g₂ y) x =
      ellipticInhomGreen p ε g₁ x - ellipticInhomGreen p ε g₂ x := by
  have hcontD12 : Continuous (blockFundD12 p ε) := by
    rw [funext (blockFundD12_def p ε)]
    exact continuous_const.mul ((differentiable_exp_smul_const ℝ _).continuous.sub
      (differentiable_exp_smul_const ℝ _).continuous)
  have hcontD22 : Continuous (blockFundD22 p ε) :=
    continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_greenD22 p ε y).continuousAt
  have hc22 : ∀ g : ℝ → State, Continuous g →
      Continuous (fun y : ℝ ↦ blockFundD22 p ε (p.L - y) (g y)) := fun g hg ↦
    (hcontD22.comp (continuous_const.sub continuous_id)).clm_apply hg
  have hc12 : ∀ g : ℝ → State, Continuous g →
      Continuous (fun y : ℝ ↦ blockFundD12 p ε (x - y) (g y)) := fun g hg ↦
    (hcontD12.comp (continuous_const.sub continuous_id)).clm_apply hg
  have hf22 : (fun y : ℝ ↦ blockFundD22 p ε (p.L - y) (g₁ y - g₂ y)) =
      (fun y : ℝ ↦ blockFundD22 p ε (p.L - y) (g₁ y) - blockFundD22 p ε (p.L - y) (g₂ y)) :=
    funext fun y ↦ map_sub _ _ _
  have hf12 : (fun y : ℝ ↦ blockFundD12 p ε (x - y) (g₁ y - g₂ y)) =
      (fun y : ℝ ↦ blockFundD12 p ε (x - y) (g₁ y) - blockFundD12 p ε (x - y) (g₂ y)) :=
    funext fun y ↦ map_sub _ _ _
  dsimp only [ellipticInhomGreen]
  rw [hf22, hf12, intervalIntegral.integral_sub ((hc22 g₁ hg₁).intervalIntegrable 0 p.L)
      ((hc22 g₂ hg₂).intervalIntegrable 0 p.L),
    intervalIntegral.integral_sub ((hc12 g₁ hg₁).intervalIntegrable 0 x)
      ((hc12 g₂ hg₂).intervalIntegrable 0 x),
    map_sub, map_sub, smul_sub, smul_sub]
  abel

end Papers.arxiv_2406_00458
