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

public import Papers.arxiv_2408_15705.InhomogeneousLinear
public import Papers.arxiv_2408_15705.NonlinearWellPosedness

import all Papers.arxiv_2408_15705.InhomogeneousLinear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Perturbed Lyapunov Functional and Equivalence Bounds

This module defines the perturbed Lyapunov functional $V = E + \mu_1 V_1 + \mu_2 V_2$ used in
Section 3.1 of `arXiv:2408.15705v1` (`\eqref{eq:V}`, `\eqref{eq:V1}`), establishes its
continuity, nonnegativity, and norm equivalence with `totalEnergy`, and supplies the weighted $L^2$
and bilinear forcing continuity estimates used for dense-domain approximation of inhomogeneous
Lyapunov identities.

## Main declarations

* `Papers.«arxiv-2408.15705».delayWeightBilinear`: bilinear form `(f, g) ↦ ∫₀¹ (1 - ρ) f g`.
* `Papers.«arxiv-2408.15705».lyapunovV1`, `Papers.«arxiv-2408.15705».lyapunovV2`,
  `Papers.«arxiv-2408.15705».lyapunovFunctional`: Lyapunov functional components and weighted sum.
* `Papers.«arxiv-2408.15705».totalEnergy_le_lyapunovFunctional`,
  `Papers.«arxiv-2408.15705».lyapunovFunctional_le_mul_totalEnergy`: equivalence with `totalEnergy`.

## Source correspondence

* `main.tex` (`arXiv:2408.15705v1`):
  * Equations `\eqref{eq:V}` and `\eqref{eq:V1}` (`main.tex:540–552`).
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped ENNReal InnerProductSpace Real Topology

namespace Papers.arxiv_2408_15705

/-! ### 1. Lyapunov Functional and Equivalence with Total Energy (`\eqref{eq:V}`, `\eqref{eq:V1}`)
-/

section LyapunovDefinitions

/-- Continuous symmetric bilinear form `(f, g) ↦ ∫₀¹ (1 - ρ) f(ρ) g(ρ) dρ` on `DelayL2`. -/
def delayWeightBilinear : DelayL2 →L[ℝ] DelayL2 →L[ℝ] ℝ :=
  weightedL2Bilinear (fun ρ ↦ 1 - ρ) 1 zero_le_one (by fun_prop)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun ρ hρ ↦ by
      rw [Real.norm_of_nonneg (by linarith [hρ.2])]; linarith [hρ.1])

/-- Evaluation formula for `delayWeightBilinear`. -/
theorem delayWeightBilinear_apply (f g : DelayL2) :
    delayWeightBilinear f g = ∫ ρ in Ioo (0 : ℝ) 1, (1 - ρ) * f ρ * g ρ :=
  weightedL2Bilinear_apply _ _ _ _ _ f g

/-- Symmetry of `delayWeightBilinear`. -/
theorem delayWeightBilinear_symm (f g : DelayL2) :
    delayWeightBilinear f g = delayWeightBilinear g f :=
  weightedL2Bilinear_symm _ _ _ _ _ f g

/-- Spatial Lyapunov perturbation `V₁(U) = (1 / 2) ∫₀ᴸ ((L - x) u² + x v²) dx` (`\eqref{eq:V1}`).
-/
def lyapunovV1 (L : ℝ) [Fact (0 < L)] {β h : ℝ} (U : HirotaSatsumaState L β h) : ℝ :=
  (1 / 2 : ℝ) * (affineWeightBilinear L L (-1) U.u U.u + affineWeightBilinear L 0 1 U.v U.v)

/-- Delay Lyapunov perturbation `V₂(U) = (β h / 2) ∫₀¹ (1 - ρ) z(ρ)² dρ` (`\eqref{eq:V1}`). -/
def lyapunovV2 (β h : ℝ) {L : ℝ} (U : HirotaSatsumaState L β h) : ℝ :=
  (β * h / 2 : ℝ) * delayWeightBilinear U.z U.z

/-- Perturbed Lyapunov functional `V(U) = E(U) + μ₁ V₁(U) + μ₂ V₂(U)` (`\eqref{eq:V}`). -/
def lyapunovFunctional (L β h μ₁ μ₂ : ℝ) [Fact (0 < L)] (U : HirotaSatsumaState L β h) : ℝ :=
  U.totalEnergy + μ₁ * lyapunovV1 L U + μ₂ * lyapunovV2 β h U

/-- Continuity of `lyapunovV1 L` on `HirotaSatsumaState L β h`. -/
theorem continuous_lyapunovV1 (L β h : ℝ) [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)] :
    Continuous (lyapunovV1 L (β := β) (h := h)) := by
  have hu : Continuous fun U : HirotaSatsumaState L β h ↦
      affineWeightBilinear L L (-1) U.u U.u :=
    ((affineWeightBilinear L L (-1)).isBoundedBilinearMap.continuous.comp
      (HirotaSatsumaState.uCLM.continuous.prodMk HirotaSatsumaState.uCLM.continuous)).congr
      fun _ ↦ by simp only [Function.comp_apply, HirotaSatsumaState.uCLM_apply]
  have hv : Continuous fun U : HirotaSatsumaState L β h ↦
      affineWeightBilinear L 0 1 U.v U.v :=
    ((affineWeightBilinear L 0 1).isBoundedBilinearMap.continuous.comp
      (HirotaSatsumaState.vCLM.continuous.prodMk HirotaSatsumaState.vCLM.continuous)).congr
      fun _ ↦ by simp only [Function.comp_apply, HirotaSatsumaState.vCLM_apply]
  exact (hu.fun_add hv).const_mul (1 / 2 : ℝ)

/-- Continuity of `lyapunovV2 β h` on `HirotaSatsumaState L β h`. -/
theorem continuous_lyapunovV2 (L β h : ℝ) [Fact (0 < β)] [Fact (0 < h)] :
    Continuous (lyapunovV2 β h (L := L)) := by
  have hz : Continuous fun U : HirotaSatsumaState L β h ↦ delayWeightBilinear U.z U.z :=
    (delayWeightBilinear.isBoundedBilinearMap.continuous.comp
      (HirotaSatsumaState.zCLM.continuous.prodMk HirotaSatsumaState.zCLM.continuous)).congr
      fun _ ↦ by simp only [Function.comp_apply, HirotaSatsumaState.zCLM_apply]
  exact hz.const_mul (β * h / 2 : ℝ)

/-- Continuity of `lyapunovFunctional L β h μ₁ μ₂` on `HirotaSatsumaState L β h`. -/
theorem continuous_lyapunovFunctional (L β h μ₁ μ₂ : ℝ) [Fact (0 < L)] [Fact (0 < β)]
    [Fact (0 < h)] :
    Continuous (lyapunovFunctional L β h μ₁ μ₂) := by
  have hE : Continuous fun U : HirotaSatsumaState L β h ↦ U.totalEnergy :=
    (continuous_norm.pow 2).const_mul (1 / 2 : ℝ) |>.congr fun U ↦
      (HirotaSatsumaState.totalEnergy_eq_half_norm_sq U).symm
  exact (hE.fun_add ((continuous_lyapunovV1 L β h).const_mul μ₁)).fun_add
    ((continuous_lyapunovV2 L β h).const_mul μ₂)

/-- Nonnegativity of `lyapunovV1 L U`. -/
theorem lyapunovV1_nonneg {L β h : ℝ} [Fact (0 < L)] (U : HirotaSatsumaState L β h) :
    0 ≤ lyapunovV1 L U := by
  unfold lyapunovV1
  rw [affineWeightBilinear_apply, affineWeightBilinear_apply]
  refine mul_nonneg (by positivity) (add_nonneg ?_ ?_)
  · refine setIntegral_nonneg measurableSet_Ioo fun x hx ↦ ?_
    have hw : 0 ≤ L + -1 * x := by linarith [hx.2]
    nlinarith [mul_self_nonneg (U.u x)]
  · refine setIntegral_nonneg measurableSet_Ioo fun x hx ↦ ?_
    have hw : 0 ≤ 0 + 1 * x := by linarith [hx.1]
    nlinarith [mul_self_nonneg (U.v x)]

/-- Nonnegativity of `lyapunovV2 β h U` for `0 ≤ β` and `0 ≤ h`. -/
theorem lyapunovV2_nonneg {L β h : ℝ} (hβ : 0 ≤ β) (hh : 0 ≤ h)
    (U : HirotaSatsumaState L β h) : 0 ≤ lyapunovV2 β h U := by
  unfold lyapunovV2
  rw [delayWeightBilinear_apply]
  refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun ρ hρ ↦ ?_)
  have hw : 0 ≤ 1 - ρ := by linarith [hρ.2]
  nlinarith [mul_self_nonneg (U.z ρ)]

private lemma integrableOn_affine_sq {L : ℝ} (c₀ c₁ : ℝ) (f : SpatialL2 L) :
    Integrable (fun x ↦ (c₀ + c₁ * x) * f x * f x) (volume.restrict (Ioo 0 L)) := by
  refine integrable_weighted_mul (fun x ↦ c₀ + c₁ * x) (|c₀| + |c₁| * L) (by fun_prop) ?_ f f
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_eq_abs]
  refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
  rw [abs_mul, abs_of_pos hx.1]
  exact mul_le_mul_of_nonneg_left hx.2.le (abs_nonneg _)

/-- Spatial Lyapunov perturbation bound `lyapunovV1 L U ≤ (L / 2) * (‖U.u‖ ^ 2 + ‖U.v‖ ^ 2)`. -/
theorem lyapunovV1_le_half_L_mul_norm_sq {L β h : ℝ} [Fact (0 < L)]
    (U : HirotaSatsumaState L β h) :
    lyapunovV1 L U ≤ (L / 2 : ℝ) * (‖U.u‖ ^ 2 + ‖U.v‖ ^ 2) := by
  unfold lyapunovV1
  rw [affineWeightBilinear_apply, affineWeightBilinear_apply]
  have hu : ∫ x in Ioo 0 L, (L + -1 * x) * U.u x * U.u x ≤
      ∫ x in Ioo 0 L, L * (U.u x) ^ 2 := by
    refine setIntegral_mono_on (integrableOn_affine_sq L (-1) U.u)
      ((Lp.memLp U.u).integrable_sq.const_mul L) measurableSet_Ioo fun x hx ↦ ?_
    nlinarith [hx.1, hx.2, sq_nonneg (U.u x)]
  have hv : ∫ x in Ioo 0 L, (0 + 1 * x) * U.v x * U.v x ≤
      ∫ x in Ioo 0 L, L * (U.v x) ^ 2 := by
    refine setIntegral_mono_on (integrableOn_affine_sq 0 1 U.v)
      ((Lp.memLp U.v).integrable_sq.const_mul L) measurableSet_Ioo fun x hx ↦ ?_
    nlinarith [hx.1, hx.2, sq_nonneg (U.v x)]
  rw [MeasureTheory.integral_const_mul, setIntegral_sq_eq_norm_sq] at hu hv
  linarith

/-- Spatial Lyapunov perturbation bound `lyapunovV1 L U ≤ L * U.totalEnergy`. -/
theorem lyapunovV1_le_mul_totalEnergy {L β h : ℝ} [Fact (0 < L)] (hβ : 0 ≤ β) (hh : 0 ≤ h)
    (U : HirotaSatsumaState L β h) : lyapunovV1 L U ≤ L * U.totalEnergy := by
  have hL : 0 < L := Fact.out
  have h1 := lyapunovV1_le_half_L_mul_norm_sq U
  rw [HirotaSatsumaState.totalEnergy_def]
  have hznn : 0 ≤ L * ((1 / 2 : ℝ) * (β * h * ‖U.z‖ ^ 2)) := by positivity
  linarith

/-- Delay Lyapunov perturbation bound `lyapunovV2 β h U ≤ (β * h / 2) * ‖U.z‖ ^ 2`. -/
theorem lyapunovV2_le_half_mul_norm_sq {L β h : ℝ} (hβ : 0 ≤ β) (hh : 0 ≤ h)
    (U : HirotaSatsumaState L β h) : lyapunovV2 β h U ≤ (β * h / 2 : ℝ) * ‖U.z‖ ^ 2 := by
  unfold lyapunovV2
  rw [delayWeightBilinear_apply]
  have hi : Integrable (fun ρ ↦ (1 - ρ) * U.z ρ * U.z ρ) (volume.restrict (Ioo 0 1)) :=
    integrable_weighted_mul (fun ρ ↦ 1 - ρ) 1 (by fun_prop)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun ρ hρ ↦ by
        rw [Real.norm_of_nonneg (by linarith [hρ.2])]; linarith [hρ.1]) U.z U.z
  have hz : ∫ ρ in Ioo (0 : ℝ) 1, (1 - ρ) * U.z ρ * U.z ρ ≤
      ∫ ρ in Ioo (0 : ℝ) 1, (U.z ρ) ^ 2 := by
    refine setIntegral_mono_on hi (Lp.memLp U.z).integrable_sq measurableSet_Ioo fun ρ hρ ↦ ?_
    nlinarith [hρ.1, hρ.2, sq_nonneg (U.z ρ)]
  rw [setIntegral_sq_eq_norm_sq] at hz
  exact mul_le_mul_of_nonneg_left hz (by positivity)

/-- Delay Lyapunov perturbation bound `lyapunovV2 β h U ≤ U.totalEnergy`. -/
theorem lyapunovV2_le_totalEnergy {L β h : ℝ} (hβ : 0 ≤ β) (hh : 0 ≤ h)
    (U : HirotaSatsumaState L β h) : lyapunovV2 β h U ≤ U.totalEnergy := by
  have h2 := lyapunovV2_le_half_mul_norm_sq hβ hh U
  rw [HirotaSatsumaState.totalEnergy_def]
  have hsp : 0 ≤ ‖U.u‖ ^ 2 + ‖U.v‖ ^ 2 := by positivity
  linarith

/-- Lower equivalence bound `U.totalEnergy ≤ lyapunovFunctional L β h μ₁ μ₂ U` for
`0 ≤ μ₁`, `0 ≤ μ₂`, `0 ≤ β`, `0 ≤ h` (`\eqref{eq:V}`). -/
theorem totalEnergy_le_lyapunovFunctional {L β h μ₁ μ₂ : ℝ} [Fact (0 < L)]
    (hβ : 0 ≤ β) (hh : 0 ≤ h) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂)
    (U : HirotaSatsumaState L β h) :
    U.totalEnergy ≤ lyapunovFunctional L β h μ₁ μ₂ U := by
  unfold lyapunovFunctional
  linarith [mul_nonneg hμ₁ (lyapunovV1_nonneg U), mul_nonneg hμ₂ (lyapunovV2_nonneg hβ hh U)]

/-- Componentwise weighted upper bound on `lyapunovFunctional L β h μ₁ μ₂ U`. -/
theorem lyapunovFunctional_le_weighted_components {L β h μ₁ μ₂ : ℝ} [Fact (0 < L)]
    (hβ : 0 ≤ β) (hh : 0 ≤ h) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂)
    (U : HirotaSatsumaState L β h) :
    lyapunovFunctional L β h μ₁ μ₂ U ≤
      (1 / 2 : ℝ) * (1 + L * μ₁) * (‖U.u‖ ^ 2 + ‖U.v‖ ^ 2) +
        (β * h / 2 : ℝ) * (1 + μ₂) * ‖U.z‖ ^ 2 := by
  unfold lyapunovFunctional
  rw [HirotaSatsumaState.totalEnergy_def]
  have h1 := mul_le_mul_of_nonneg_left (lyapunovV1_le_half_L_mul_norm_sq U) hμ₁
  have h2 := mul_le_mul_of_nonneg_left (lyapunovV2_le_half_mul_norm_sq hβ hh U) hμ₂
  linarith

/-- Upper equivalence bound `lyapunovFunctional L β h μ₁ μ₂ U ≤ (1 + max (μ₁ * L) μ₂) *
U.totalEnergy` (`\eqref{eq:V}`). -/
theorem lyapunovFunctional_le_mul_totalEnergy {L β h μ₁ μ₂ : ℝ} [Fact (0 < L)]
    (hβ : 0 ≤ β) (hh : 0 ≤ h) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂)
    (U : HirotaSatsumaState L β h) :
    lyapunovFunctional L β h μ₁ μ₂ U ≤ (1 + max (μ₁ * L) μ₂) * U.totalEnergy := by
  have hc := lyapunovFunctional_le_weighted_components hβ hh hμ₁ hμ₂ U
  have hm1 : L * μ₁ ≤ max (μ₁ * L) μ₂ := by rw [mul_comm]; exact le_max_left _ _
  have hm2 : μ₂ ≤ max (μ₁ * L) μ₂ := le_max_right _ _
  have hsp : 0 ≤ (1 / 2 : ℝ) * (‖U.u‖ ^ 2 + ‖U.v‖ ^ 2) := by positivity
  have hdel : 0 ≤ (β * h / 2 : ℝ) * ‖U.z‖ ^ 2 := by positivity
  have hb1 : (1 / 2 : ℝ) * (1 + L * μ₁) * (‖U.u‖ ^ 2 + ‖U.v‖ ^ 2) ≤
      (1 + max (μ₁ * L) μ₂) * ((1 / 2 : ℝ) * (‖U.u‖ ^ 2 + ‖U.v‖ ^ 2)) := by nlinarith
  have hb2 : (β * h / 2 : ℝ) * (1 + μ₂) * ‖U.z‖ ^ 2 ≤
      (1 + max (μ₁ * L) μ₂) * ((β * h / 2 : ℝ) * ‖U.z‖ ^ 2) := by nlinarith
  rw [HirotaSatsumaState.totalEnergy_def]
  linarith

end LyapunovDefinitions

/-! ### 2. Continuity Helpers for Weighted Time Integrals -/

section ContinuityHelpers

private lemma norm_u_le_norm_state {L β h : ℝ} [Fact (0 < β)] [Fact (0 < h)]
    (U : HirotaSatsumaState L β h) : ‖U.u‖ ≤ ‖U‖ := by
  have hsq : ‖U.u‖ ^ 2 ≤ ‖U‖ ^ 2 := by
    rw [HirotaSatsumaState.norm_sq_eq]
    have hβ : 0 < β := Fact.out; have hh : 0 < h := Fact.out
    have hh0 : 0 ≤ β * h * ‖U.z‖ ^ 2 := by positivity
    linarith [sq_nonneg ‖U.v‖]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

private lemma norm_v_le_norm_state {L β h : ℝ} [Fact (0 < β)] [Fact (0 < h)]
    (U : HirotaSatsumaState L β h) : ‖U.v‖ ≤ ‖U‖ := by
  have hsq : ‖U.v‖ ^ 2 ≤ ‖U‖ ^ 2 := by
    rw [HirotaSatsumaState.norm_sq_eq]
    have hβ : 0 < β := Fact.out; have hh : 0 < h := Fact.out
    have hh0 : 0 ≤ β * h * ‖U.z‖ ^ 2 := by positivity
    linarith [sq_nonneg ‖U.u‖]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

private lemma norm_fst_le_norm_spatialPair {L : ℝ} (y : SpatialPairL2 L) :
    ‖SpatialPairL2.fst y‖ ≤ ‖y‖ := by
  have hsq : ‖SpatialPairL2.fst y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [SpatialPairL2.norm_sq_eq]; linarith [sq_nonneg ‖SpatialPairL2.snd y‖]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

private lemma norm_snd_le_norm_spatialPair {L : ℝ} (y : SpatialPairL2 L) :
    ‖SpatialPairL2.snd y‖ ≤ ‖y‖ := by
  have hsq : ‖SpatialPairL2.snd y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [SpatialPairL2.norm_sq_eq]; linarith [sq_nonneg ‖SpatialPairL2.fst y‖]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

private lemma abs_affineWeightBilinear_le_bound {L : ℝ} [Fact (0 < L)] (c₀ c₁ : ℝ)
    (hc : ∀ x ∈ Ioo 0 L, |c₀ + c₁ * x| ≤ L) (u g : SpatialL2 L) :
    |affineWeightBilinear L c₀ c₁ u g| ≤ L * ‖u‖ * ‖g‖ := by
  have hL : 0 < L := Fact.out
  let μ := volume.restrict (Ioo 0 L)
  have hu_int : Integrable (fun x ↦ (c₀ + c₁ * x) * u x * g x) μ :=
    integrable_weighted_mul (fun x ↦ c₀ + c₁ * x) (|c₀| + |c₁| * L) (by fun_prop)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ by
        rw [Real.norm_eq_abs]
        refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
        rw [abs_mul, abs_of_pos hx.1]
        exact mul_le_mul_of_nonneg_left hx.2.le (abs_nonneg _)) u g
  let u₁ : Lp ℝ 2 μ := (Lp.memLp u).norm.toLp _
  let g₁ : Lp ℝ 2 μ := (Lp.memLp g).norm.toLp _
  have hu₁ : ‖u‖ = ‖u₁‖ := by
    dsimp only [u₁]; rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable _), ← Lp.norm_def]
  have hg₁ : ‖g‖ = ‖g₁‖ := by
    dsimp only [g₁]; rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable _), ← Lp.norm_def]
  have hinner : ∫ x in Ioo 0 L, ‖u x‖ * ‖g x‖ = ⟪u₁, g₁⟫_ℝ := by
    rw [L2.inner_def]; change ∫ x, ‖u x‖ * ‖g x‖ ∂μ = ∫ x, ⟪u₁ x, g₁ x⟫_ℝ ∂μ
    refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp u).norm.coeFn_toLp, (Lp.memLp g).norm.coeFn_toLp] with x h1 h2
    rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
    dsimp only [u₁, g₁]; rw [h1, h2, mul_comm]
  have hcs : ∫ x in Ioo 0 L, ‖u x‖ * ‖g x‖ ≤ ‖u‖ * ‖g‖ := by
    rw [hinner, hu₁, hg₁]; exact real_inner_le_norm u₁ g₁
  rw [affineWeightBilinear_apply, ← Real.norm_eq_abs]
  calc ‖∫ x in Ioo 0 L, (c₀ + c₁ * x) * u x * g x‖
      ≤ ∫ x in Ioo 0 L, ‖(c₀ + c₁ * x) * u x * g x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in Ioo 0 L, L * (‖u x‖ * ‖g x‖) := by
        refine integral_mono_ae hu_int.norm
          (((Lp.memLp u).norm.integrable_mul (Lp.memLp g).norm).const_mul L) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        rw [norm_mul, norm_mul, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul_of_nonneg_right (hc x hx) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = L * ∫ x in Ioo 0 L, ‖u x‖ * ‖g x‖ := MeasureTheory.integral_const_mul _ _
    _ ≤ L * (‖u‖ * ‖g‖) := mul_le_mul_of_nonneg_left hcs hL.le
    _ = L * ‖u‖ * ‖g‖ := by ring

private lemma norm_spatialPairCLM_le' {L β h : ℝ} [Fact (0 < β)] [Fact (0 < h)]
    (U : HirotaSatsumaState L β h) : ‖HirotaSatsumaState.spatialPairCLM U‖ ≤ ‖U‖ := by
  rw [HirotaSatsumaState.spatialPairCLM_apply]
  have hsq : ‖SpatialPairL2.mkPair U.u U.v‖ ^ 2 ≤ ‖U‖ ^ 2 := by
    rw [SpatialPairL2.norm_sq_mkPair, HirotaSatsumaState.norm_sq_eq]
    have hβ : 0 < β := Fact.out; have hh : 0 < h := Fact.out
    linarith [mul_nonneg (mul_nonneg hβ.le hh.le) (sq_nonneg ‖U.z‖)]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Continuity of `g ↦ ∫ r in Ioo s t, exp (lam * r) * ‖g r‖ ^ 2` on `Lp E 2`. -/
theorem continuous_setIntegral_exp_norm_sq {E : Type*} [NormedAddCommGroup E]
    (lam T : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ T) :
    Continuous fun g : Lp E 2 (volume.restrict (Ioo 0 T)) ↦
      ∫ r in Ioo s t, Real.exp (lam * r) * ‖g r‖ ^ 2 := by
  let M : ℝ := Real.exp (|lam| * T)
  have hexp_bd : ∀ r ∈ Ioo (0 : ℝ) T, |Real.exp (lam * r)| ≤ M := fun r hr ↦ by
    rw [Real.abs_exp]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans <| by
      rw [abs_mul, abs_of_pos hr.1]; exact mul_le_mul_of_nonneg_left hr.2.le (abs_nonneg _))
  rw [continuous_iff_continuousAt]; intro g₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun g : Lp E 2 (volume.restrict (Ioo 0 T)) ↦ ‖g - g₀‖) (𝓝 g₀) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero, zero_mul] using ((h1.mul (h1.add tendsto_const_nhds :
      Tendsto (fun g ↦ ‖g - g₀‖ + (‖g₀‖ + ‖g₀‖)) (𝓝 g₀) _)).const_mul M))
    (fun _ ↦ norm_nonneg _) fun g ↦ ?_
  have hexp_meas : AEStronglyMeasurable (fun r : ℝ ↦ Real.exp (lam * r))
      (volume.restrict (Ioo s t)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  have hi_g : IntegrableOn (fun r ↦ Real.exp (lam * r) * ‖g r‖ ^ 2) (Ioo s t) volume := by
    have hdom : IntegrableOn (fun r ↦ M * ‖g r‖ ^ 2) (Ioo s t) volume :=
      IntegrableOn.mono_set ((Lp.memLp g).norm.integrable_sq.const_mul M) (Ioo_subset_Ioo hs ht)
    have hgm : AEStronglyMeasurable (fun r ↦ ‖g r‖ ^ 2) (volume.restrict (Ioo s t)) :=
      ((Lp.aestronglyMeasurable g).mono_measure
        (Measure.restrict_mono (Ioo_subset_Ioo hs ht) le_rfl)).norm.pow 2
    refine hdom.mono' (hexp_meas.mul hgm) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [norm_mul, Real.norm_eq_abs, norm_pow, norm_norm]
    exact mul_le_mul_of_nonneg_right (hexp_bd r (Ioo_subset_Ioo hs ht hr)) (sq_nonneg _)
  have hi_g0 : IntegrableOn (fun r ↦ Real.exp (lam * r) * ‖g₀ r‖ ^ 2) (Ioo s t) volume := by
    have hdom : IntegrableOn (fun r ↦ M * ‖g₀ r‖ ^ 2) (Ioo s t) volume :=
      IntegrableOn.mono_set ((Lp.memLp g₀).norm.integrable_sq.const_mul M) (Ioo_subset_Ioo hs ht)
    have hg0m : AEStronglyMeasurable (fun r ↦ ‖g₀ r‖ ^ 2) (volume.restrict (Ioo s t)) :=
      ((Lp.aestronglyMeasurable g₀).mono_measure
        (Measure.restrict_mono (Ioo_subset_Ioo hs ht) le_rfl)).norm.pow 2
    refine hdom.mono' (hexp_meas.mul hg0m) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [norm_mul, Real.norm_eq_abs, norm_pow, norm_norm]
    exact mul_le_mul_of_nonneg_right (hexp_bd r (Ioo_subset_Ioo hs ht hr)) (sq_nonneg _)
  have hprod : IntegrableOn (fun r ↦ ‖(g - g₀) r‖ * (‖g r‖ + ‖g₀ r‖)) (Ioo 0 T) volume :=
    ((Lp.memLp (g - g₀)).norm.integrable_mul ((Lp.memLp g).norm.add (Lp.memLp g₀).norm)).congr
      (ae_of_all _ fun r ↦ by simp)
  have hdiff_int : IntegrableOn (fun r ↦ M * (‖(g - g₀) r‖ * (‖g r‖ + ‖g₀ r‖)))
      (Ioo s t) volume :=
    (hprod.mono_set (Ioo_subset_Ioo hs ht)).const_mul M
  have hcs2 : (∫ r in Ioo 0 T, ‖(g - g₀) r‖ * (‖g r‖ + ‖g₀ r‖)) ^ 2 ≤
      (‖g - g₀‖ * (‖g‖ + ‖g₀‖)) ^ 2 := by
    have hcs' := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
      (Lp.memLp (g - g₀)).norm ((Lp.memLp g).norm.add (Lp.memLp g₀).norm)
    have he1 : ∫ r in Ioo 0 T, ‖(g - g₀) r‖ ^ 2 = ‖g - g₀‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq (g - g₀)]
    let q : Lp ℝ 2 (volume.restrict (Ioo 0 T)) :=
      (Lp.memLp g).norm.toLp _ + (Lp.memLp g₀).norm.toLp _
    have hq_ae : (q : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 T)] fun r ↦ ‖g r‖ + ‖g₀ r‖ := by
      filter_upwards [Lp.coeFn_add ((Lp.memLp g).norm.toLp _) ((Lp.memLp g₀).norm.toLp _),
        (Lp.memLp g).norm.coeFn_toLp, (Lp.memLp g₀).norm.coeFn_toLp] with r ha h1 h2
      dsimp only [q]; rw [ha, Pi.add_apply, h1, h2]
    have hqnorm : ‖q‖ ≤ ‖g‖ + ‖g₀‖ := by
      have hn1 : ‖(Lp.memLp g).norm.toLp _‖ = ‖g‖ := by
        rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable _), ← Lp.norm_def]
      have hn2 : ‖(Lp.memLp g₀).norm.toLp _‖ = ‖g₀‖ := by
        rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable _), ← Lp.norm_def]
      exact (norm_add_le _ _).trans_eq (by rw [hn1, hn2])
    have he2 : ∫ r in Ioo 0 T, (‖g r‖ + ‖g₀ r‖) ^ 2 ≤ (‖g‖ + ‖g₀‖) ^ 2 := by
      have hqsq : ∫ r in Ioo 0 T, (‖g r‖ + ‖g₀ r‖) ^ 2 = ‖q‖ ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq q]
        refine integral_congr_ae ?_
        filter_upwards [hq_ae] with r hr
        rw [hr, Real.norm_of_nonneg (by positivity)]
      rw [hqsq]
      exact pow_le_pow_left₀ (norm_nonneg _) hqnorm 2
    rw [mul_pow]
    calc (∫ r in Ioo 0 T, ‖(g - g₀) r‖ * (‖g r‖ + ‖g₀ r‖)) ^ 2
        ≤ (∫ r in Ioo 0 T, ‖(g - g₀) r‖ ^ 2) * ∫ r in Ioo 0 T, (‖g r‖ + ‖g₀ r‖) ^ 2 := by
          simpa [Pi.add_apply] using hcs'
      _ ≤ ‖g - g₀‖ ^ 2 * (‖g‖ + ‖g₀‖) ^ 2 := by
          rw [he1]; exact mul_le_mul_of_nonneg_left he2 (sq_nonneg _)
  have hg_le : ‖g‖ + ‖g₀‖ ≤ ‖g - g₀‖ + (‖g₀‖ + ‖g₀‖) := by
    have hg : ‖g‖ ≤ ‖g - g₀‖ + ‖g₀‖ := by simpa using norm_add_le (g - g₀) g₀
    linarith
  calc ‖(∫ r in Ioo s t, Real.exp (lam * r) * ‖g r‖ ^ 2) -
          (∫ r in Ioo s t, Real.exp (lam * r) * ‖g₀ r‖ ^ 2)‖
      = ‖∫ r in Ioo s t, (Real.exp (lam * r) * ‖g r‖ ^ 2 -
          Real.exp (lam * r) * ‖g₀ r‖ ^ 2)‖ := by rw [integral_sub hi_g hi_g0]
    _ ≤ ∫ r in Ioo s t, ‖Real.exp (lam * r) * ‖g r‖ ^ 2 -
          Real.exp (lam * r) * ‖g₀ r‖ ^ 2‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ r in Ioo s t, M * (‖(g - g₀) r‖ * (‖g r‖ + ‖g₀ r‖)) := by
        refine integral_mono_ae (hi_g.sub hi_g0).norm hdiff_int ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hs ht)
            (Lp.coeFn_sub g g₀),
          ae_restrict_mem measurableSet_Ioo] with r hsub hrI
        have hr0 : r ∈ Ioo 0 T := Ioo_subset_Ioo hs ht hrI
        have hdiff_pt : |‖g r‖ - ‖g₀ r‖| ≤ ‖(g - g₀) r‖ := by
          rw [hsub, Pi.sub_apply]; exact abs_norm_sub_norm_le _ _
        calc ‖Real.exp (lam * r) * ‖g r‖ ^ 2 - Real.exp (lam * r) * ‖g₀ r‖ ^ 2‖
            = |Real.exp (lam * r)| * |(‖g r‖ - ‖g₀ r‖) * (‖g r‖ + ‖g₀ r‖)| := by
              rw [← mul_sub, Real.norm_eq_abs, abs_mul]; congr 2; ring
          _ = |Real.exp (lam * r)| * (|‖g r‖ - ‖g₀ r‖| * (‖g r‖ + ‖g₀ r‖)) := by
              rw [abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
          _ ≤ M * (‖(g - g₀) r‖ * (‖g r‖ + ‖g₀ r‖)) :=
              mul_le_mul (hexp_bd r hr0)
                (mul_le_mul_of_nonneg_right hdiff_pt (by positivity))
                (by positivity) (Real.exp_nonneg _)
    _ = M * ∫ r in Ioo s t, ‖(g - g₀) r‖ * (‖g r‖ + ‖g₀ r‖) := MeasureTheory.integral_const_mul _ _
    _ ≤ M * ∫ r in Ioo 0 T, ‖(g - g₀) r‖ * (‖g r‖ + ‖g₀ r‖) :=
        mul_le_mul_of_nonneg_left
          (setIntegral_mono_set hprod (Eventually.of_forall fun _ ↦ by positivity)
            (Eventually.of_forall fun _ h ↦ Ioo_subset_Ioo hs ht h))
          (Real.exp_nonneg _)
    _ ≤ M * (‖g - g₀‖ * (‖g‖ + ‖g₀‖)) :=
        mul_le_mul_of_nonneg_left (le_of_sq_le_sq hcs2 (by positivity)) (Real.exp_nonneg _)
    _ ≤ M * (‖g - g₀‖ * (‖g - g₀‖ + (‖g₀‖ + ‖g₀‖))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg_le (norm_nonneg _))
          (Real.exp_nonneg _)

/-- Continuity of `W ↦ ∫ r in Ioo s t, exp (lam * r) * (c₁ ‖spatialPair W(r)‖² + c₂ ‖z(r)‖²)`
on `C([0, T], H)`. -/
theorem continuous_setIntegral_exp_state_quad {L β h T : ℝ}
    [Fact (0 < β)] [Fact (0 < h)] [Fact (0 < T)]
    (lam c₁ c₂ : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ T) :
    Continuous fun W : C(Icc 0 T, HirotaSatsumaState L β h) ↦
      ∫ r in Ioo s t, Real.exp (lam * r) *
        (c₁ *
            ‖HirotaSatsumaState.spatialPairCLM (W (Set.projIcc 0 T (Fact.out : 0 < T).le r))‖ ^ 2 +
          c₂ * ‖(W (Set.projIcc 0 T (Fact.out : 0 < T).le r)).z‖ ^ 2) := by
  let hT : 0 < T := Fact.out
  let hβ : 0 < β := Fact.out
  let hh : 0 < h := Fact.out
  let M : ℝ := Real.exp (|lam| * T)
  let F : C(Icc 0 T, HirotaSatsumaState L β h) → ℝ → ℝ := fun W r ↦
    Real.exp (lam * r) *
      (c₁ * ‖HirotaSatsumaState.spatialPairCLM (W (Set.projIcc 0 T hT.le r))‖ ^ 2 +
        c₂ * ‖(W (Set.projIcc 0 T hT.le r)).z‖ ^ 2)
  have hF_cont : ∀ W, Continuous (F W) := fun W ↦ by
    have hW : Continuous fun r : ℝ ↦ W (Set.projIcc 0 T hT.le r) :=
      W.continuous.comp continuous_projIcc
    have hsp : Continuous fun r : ℝ ↦
        HirotaSatsumaState.spatialPairCLM (W (Set.projIcc 0 T hT.le r)) :=
      HirotaSatsumaState.spatialPairCLM.continuous.comp hW
    have hz : Continuous fun r : ℝ ↦ (W (Set.projIcc 0 T hT.le r)).z :=
      (HirotaSatsumaState.zCLM.continuous.comp hW).congr fun _ ↦ HirotaSatsumaState.zCLM_apply _
    exact (Continuous.rexp (continuous_const.mul continuous_id)).mul
      ((hsp.norm.pow 2).const_mul c₁ |>.fun_add ((hz.norm.pow 2).const_mul c₂))
  have hC_nn : 0 ≤ (|c₁| + |c₂| / (β * h)) := by positivity
  let K : ℝ := M * (|c₁| + |c₂| / (β * h)) * max (t - s) 0
  rw [continuous_iff_continuousAt]; intro W₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun W : C(Icc 0 T, HirotaSatsumaState L β h) ↦ ‖W - W₀‖) (𝓝 W₀) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero, zero_mul] using ((h1.mul (h1.add tendsto_const_nhds :
      Tendsto (fun W ↦ ‖W - W₀‖ + (‖W₀‖ + ‖W₀‖)) (𝓝 W₀) _)).const_mul K))
    (fun _ ↦ norm_nonneg _) fun W ↦ ?_
  have hiW : IntegrableOn (F W) (Ioo s t) volume :=
    ((hF_cont W).continuousOn : ContinuousOn (F W) (Icc s t)).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hiW0 : IntegrableOn (F W₀) (Ioo s t) volume :=
    ((hF_cont W₀).continuousOn : ContinuousOn (F W₀) (Icc s t)).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hpt : ∀ r ∈ Ioo s t, ‖F W r - F W₀ r‖ ≤
      M * (|c₁| + |c₂| / (β * h)) * (‖W - W₀‖ * (‖W‖ + ‖W₀‖)) := fun r hr ↦ by
    have hrT := Ioo_subset_Ioo hs ht hr
    have hexp : |Real.exp (lam * r)| ≤ M := by
      rw [Real.abs_exp]; exact Real.exp_le_exp.mpr ((le_abs_self _).trans <| by
        rw [abs_mul, abs_of_pos hrT.1]; exact mul_le_mul_of_nonneg_left hrT.2.le (abs_nonneg _))
    let τ := Set.projIcc 0 T hT.le r
    have hsp_diff : |‖HirotaSatsumaState.spatialPairCLM (W τ)‖ ^ 2 -
        ‖HirotaSatsumaState.spatialPairCLM (W₀ τ)‖ ^ 2| ≤ ‖W - W₀‖ * (‖W‖ + ‖W₀‖) := by
      have ha : |‖HirotaSatsumaState.spatialPairCLM (W τ)‖ -
          ‖HirotaSatsumaState.spatialPairCLM (W₀ τ)‖| ≤ ‖W - W₀‖ := by
        refine (abs_norm_sub_norm_le _ _).trans ?_
        rw [← map_sub]
        exact (norm_spatialPairCLM_le' _).trans (ContinuousMap.norm_coe_le_norm (W - W₀) τ)
      have hb : ‖HirotaSatsumaState.spatialPairCLM (W τ)‖ +
          ‖HirotaSatsumaState.spatialPairCLM (W₀ τ)‖ ≤ ‖W‖ + ‖W₀‖ :=
        add_le_add ((norm_spatialPairCLM_le' _).trans (ContinuousMap.norm_coe_le_norm W τ))
          ((norm_spatialPairCLM_le' _).trans (ContinuousMap.norm_coe_le_norm W₀ τ))
      rw [show ‖HirotaSatsumaState.spatialPairCLM (W τ)‖ ^ 2 -
          ‖HirotaSatsumaState.spatialPairCLM (W₀ τ)‖ ^ 2 =
          (‖HirotaSatsumaState.spatialPairCLM (W τ)‖ -
            ‖HirotaSatsumaState.spatialPairCLM (W₀ τ)‖) *
          (‖HirotaSatsumaState.spatialPairCLM (W τ)‖ +
            ‖HirotaSatsumaState.spatialPairCLM (W₀ τ)‖) by ring,
        abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul ha hb (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
    have hz_bd : ∀ U : HirotaSatsumaState L β h, β * h * ‖U.z‖ ^ 2 ≤ ‖U‖ ^ 2 := fun U ↦ by
      rw [HirotaSatsumaState.norm_sq_eq]; linarith [sq_nonneg ‖U.u‖, sq_nonneg ‖U.v‖]
    have hz_diff : |‖(W τ).z‖ ^ 2 - ‖(W₀ τ).z‖ ^ 2| ≤
        (1 / (β * h)) * (‖W - W₀‖ * (‖W‖ + ‖W₀‖)) := by
      have hz_le : ∀ U : HirotaSatsumaState L β h,
          ‖U.z‖ ≤ (1 / Real.sqrt (β * h)) * ‖U‖ := fun U ↦ by
        have hsq : ‖U.z‖ ^ 2 ≤ ((1 / Real.sqrt (β * h)) * ‖U‖) ^ 2 := by
          rw [mul_pow, one_div_pow, Real.sq_sqrt (mul_pos hβ hh).le, one_div_mul_eq_div]
          exact (le_div_iff₀' (mul_pos hβ hh)).2 (hz_bd U)
        exact le_of_sq_le_sq hsq (by positivity)
      have ha : |‖(W τ).z‖ - ‖(W₀ τ).z‖| ≤ (1 / Real.sqrt (β * h)) * ‖W - W₀‖ := by
        refine (abs_norm_sub_norm_le _ _).trans ?_
        change ‖((W - W₀) τ).z‖ ≤ _
        exact (hz_le _).trans (mul_le_mul_of_nonneg_left
          (ContinuousMap.norm_coe_le_norm (W - W₀) τ) (by positivity))
      have hb : ‖(W τ).z‖ + ‖(W₀ τ).z‖ ≤ (1 / Real.sqrt (β * h)) * (‖W‖ + ‖W₀‖) := by
        have h1 := (hz_le (W τ)).trans (mul_le_mul_of_nonneg_left
          (ContinuousMap.norm_coe_le_norm W τ) (by positivity))
        have h2 := (hz_le (W₀ τ)).trans (mul_le_mul_of_nonneg_left
          (ContinuousMap.norm_coe_le_norm W₀ τ) (by positivity))
        linarith
      rw [show ‖(W τ).z‖ ^ 2 - ‖(W₀ τ).z‖ ^ 2 =
          (‖(W τ).z‖ - ‖(W₀ τ).z‖) * (‖(W τ).z‖ + ‖(W₀ τ).z‖) by ring,
        abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      calc |‖(W τ).z‖ - ‖(W₀ τ).z‖| * (‖(W τ).z‖ + ‖(W₀ τ).z‖)
          ≤ ((1 / Real.sqrt (β * h)) * ‖W - W₀‖) * ((1 / Real.sqrt (β * h)) * (‖W‖ + ‖W₀‖)) :=
            mul_le_mul ha hb (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
        _ = (1 / (β * h)) * (‖W - W₀‖ * (‖W‖ + ‖W₀‖)) := by
            rw [show (1 / Real.sqrt (β * h)) * ‖W - W₀‖ *
                  ((1 / Real.sqrt (β * h)) * (‖W‖ + ‖W₀‖)) =
                (1 / (Real.sqrt (β * h) * Real.sqrt (β * h))) * (‖W - W₀‖ * (‖W‖ + ‖W₀‖)) by ring,
              Real.mul_self_sqrt (mul_pos hβ hh).le]
    have hcomb : |c₁ * (‖HirotaSatsumaState.spatialPairCLM (W τ)‖ ^ 2 -
            ‖HirotaSatsumaState.spatialPairCLM (W₀ τ)‖ ^ 2) +
          c₂ * (‖(W τ).z‖ ^ 2 - ‖(W₀ τ).z‖ ^ 2)| ≤
        (|c₁| + |c₂| / (β * h)) * (‖W - W₀‖ * (‖W‖ + ‖W₀‖)) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h1 := mul_le_mul_of_nonneg_left hsp_diff (abs_nonneg c₁)
      have h2 := mul_le_mul_of_nonneg_left hz_diff (abs_nonneg c₂)
      linarith [show |c₂| * ((1 / (β * h)) * (‖W - W₀‖ * (‖W‖ + ‖W₀‖))) =
        (|c₂| / (β * h)) * (‖W - W₀‖ * (‖W‖ + ‖W₀‖)) by ring]
    calc ‖F W r - F W₀ r‖
        = |Real.exp (lam * r)| * |c₁ * (‖HirotaSatsumaState.spatialPairCLM (W τ)‖ ^ 2 -
            ‖HirotaSatsumaState.spatialPairCLM (W₀ τ)‖ ^ 2) +
            c₂ * (‖(W τ).z‖ ^ 2 - ‖(W₀ τ).z‖ ^ 2)| := by
          dsimp only [F, τ]; rw [Real.norm_eq_abs, ← abs_mul]; congr 1; ring
      _ ≤ M * ((|c₁| + |c₂| / (β * h)) * (‖W - W₀‖ * (‖W‖ + ‖W₀‖))) :=
          mul_le_mul hexp hcomb (abs_nonneg _) (Real.exp_nonneg _)
      _ = M * (|c₁| + |c₂| / (β * h)) * (‖W - W₀‖ * (‖W‖ + ‖W₀‖)) := by ring
  have hW_le : ‖W‖ + ‖W₀‖ ≤ ‖W - W₀‖ + (‖W₀‖ + ‖W₀‖) := by
    have hW : ‖W‖ ≤ ‖W - W₀‖ + ‖W₀‖ := by simpa using norm_add_le (W - W₀) W₀
    linarith
  calc ‖(∫ r in Ioo s t, F W r) - ∫ r in Ioo s t, F W₀ r‖
      = ‖∫ r in Ioo s t, (F W r - F W₀ r)‖ := by rw [integral_sub hiW hiW0]
    _ ≤ ∫ r in Ioo s t, ‖F W r - F W₀ r‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ in Ioo s t, M * (|c₁| + |c₂| / (β * h)) * (‖W - W₀‖ * (‖W‖ + ‖W₀‖)) :=
        setIntegral_mono_on (hiW.sub hiW0).norm (integrableOn_const (hs := by simp))
          measurableSet_Ioo hpt
    _ = M * (|c₁| + |c₂| / (β * h)) * (‖W - W₀‖ * (‖W‖ + ‖W₀‖)) * max (t - s) 0 := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
          ENNReal.toReal_ofReal']
        ring
    _ = K * (‖W - W₀‖ * (‖W‖ + ‖W₀‖)) := by dsimp only [K]; ring
    _ ≤ K * (‖W - W₀‖ * (‖W - W₀‖ + (‖W₀‖ + ‖W₀‖))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW_le (norm_nonneg _))
          (by dsimp only [K]; positivity)

private def lyapunovForcingIntegrand {L β h T : ℝ}
    [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)] [Fact (0 < T)]
    (c₀ lam μ₁ : ℝ) (y : SpatialPairL2 L) (W : C(Icc 0 T, HirotaSatsumaState L β h))
    (r : ℝ) : ℝ :=
  Real.exp (lam * r) *
    (c₀ * ⟪y, HirotaSatsumaState.spatialPairCLM (W (Set.projIcc 0 T (Fact.out : 0 < T).le r))⟫_ℝ +
      μ₁ * (affineWeightBilinear L L (-1)
          (W (Set.projIcc 0 T (Fact.out : 0 < T).le r)).u (SpatialPairL2.fst y) +
        affineWeightBilinear L 0 1
          (W (Set.projIcc 0 T (Fact.out : 0 < T).le r)).v (SpatialPairL2.snd y)))

private lemma norm_lyapunovForcingIntegrand_le {L β h T : ℝ}
    [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)] [Fact (0 < T)]
    (c₀ lam μ₁ : ℝ) {r : ℝ} (hr : r ∈ Ioo 0 T) (y : SpatialPairL2 L)
    (W : C(Icc 0 T, HirotaSatsumaState L β h)) :
    ‖lyapunovForcingIntegrand c₀ lam μ₁ y W r‖ ≤
      Real.exp (|lam| * T) * (|c₀| + |μ₁| * (2 * L)) * ‖W‖ * ‖y‖ := by
  have hL : 0 < L := Fact.out
  have hT : 0 < T := Fact.out
  let τ := Set.projIcc 0 T hT.le r
  have hexp : |Real.exp (lam * r)| ≤ Real.exp (|lam| * T) := by
    rw [Real.abs_exp]; exact Real.exp_le_exp.mpr ((le_abs_self _).trans <| by
      rw [abs_mul, abs_of_pos hr.1]; exact mul_le_mul_of_nonneg_left hr.2.le (abs_nonneg _))
  have hbu : |affineWeightBilinear L L (-1) (W τ).u (SpatialPairL2.fst y)| ≤ L * ‖W‖ * ‖y‖ := by
    have h1 := abs_affineWeightBilinear_le_bound L (-1)
      (fun x hx ↦ by
        rw [abs_of_nonneg (by linarith [hx.2] : 0 ≤ L + -1 * x)]
        linarith [hx.1]) (W τ).u (SpatialPairL2.fst y)
    have h2 := (norm_u_le_norm_state (W τ)).trans (ContinuousMap.norm_coe_le_norm W τ)
    exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left h2 hL.le)
      (norm_fst_le_norm_spatialPair y) (norm_nonneg _) (mul_nonneg hL.le (norm_nonneg _)))
  have hbv : |affineWeightBilinear L 0 1 (W τ).v (SpatialPairL2.snd y)| ≤ L * ‖W‖ * ‖y‖ := by
    have h1 := abs_affineWeightBilinear_le_bound 0 1
      (fun x hx ↦ by
        rw [abs_of_nonneg (by linarith [hx.1] : 0 ≤ 0 + 1 * x)]
        linarith [hx.2]) (W τ).v (SpatialPairL2.snd y)
    have h2 := (norm_v_le_norm_state (W τ)).trans (ContinuousMap.norm_coe_le_norm W τ)
    exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left h2 hL.le)
      (norm_snd_le_norm_spatialPair y) (norm_nonneg _) (mul_nonneg hL.le (norm_nonneg _)))
  have hin : |c₀ * ⟪y, HirotaSatsumaState.spatialPairCLM (W τ)⟫_ℝ| ≤ |c₀| * (‖W‖ * ‖y‖) := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (abs_nonneg _)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((norm_spatialPairCLM_le' _).trans (ContinuousMap.norm_coe_le_norm W τ))
      (norm_nonneg _)
  dsimp only [lyapunovForcingIntegrand, τ] at hin hbu hbv ⊢
  rw [Real.norm_eq_abs, abs_mul]
  calc |Real.exp (lam * r)| *
          |c₀ * ⟪y, HirotaSatsumaState.spatialPairCLM (W (Set.projIcc 0 T hT.le r))⟫_ℝ +
            μ₁ * (affineWeightBilinear L L (-1)
                (W (Set.projIcc 0 T hT.le r)).u (SpatialPairL2.fst y) +
              affineWeightBilinear L 0 1
                (W (Set.projIcc 0 T hT.le r)).v (SpatialPairL2.snd y))|
      ≤ Real.exp (|lam| * T) *
          (|c₀| * (‖W‖ * ‖y‖) + |μ₁| * (L * ‖W‖ * ‖y‖ + L * ‖W‖ * ‖y‖)) := by
        refine mul_le_mul hexp ((abs_add_le _ _).trans ?_) (abs_nonneg _) (Real.exp_nonneg _)
        refine add_le_add hin ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          ((abs_add_le _ _).trans (add_le_add hbu hbv)) (abs_nonneg _)
    _ = Real.exp (|lam| * T) * (|c₀| + |μ₁| * (2 * L)) * ‖W‖ * ‖y‖ := by ring

private lemma integrableOn_lyapunovForcingPairing {L β h T : ℝ}
    [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)] [Fact (0 < T)]
    (c₀ lam μ₁ : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ T)
    (f : Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T)))
    (W : C(Icc 0 T, HirotaSatsumaState L β h)) :
    IntegrableOn (fun r ↦ lyapunovForcingIntegrand c₀ lam μ₁ (f r) W r) (Ioo s t) volume := by
  let hT : 0 < T := Fact.out
  let C : ℝ := Real.exp (|lam| * T) * (|c₀| + |μ₁| * (2 * L)) * ‖W‖
  have hproj : Continuous fun r : ℝ ↦ W (Set.projIcc 0 T hT.le r) :=
    W.continuous.comp continuous_projIcc
  have hf_meas : AEStronglyMeasurable (⇑f) (volume.restrict (Ioo s t)) :=
    (Lp.aestronglyMeasurable f).mono_measure (Measure.restrict_mono (Ioo_subset_Ioo hs ht) le_rfl)
  have h1_meas : AEStronglyMeasurable (fun r ↦
      c₀ * ⟪f r, HirotaSatsumaState.spatialPairCLM (W (Set.projIcc 0 T hT.le r))⟫_ℝ)
      (volume.restrict (Ioo s t)) :=
    (hf_meas.inner
      (HirotaSatsumaState.spatialPairCLM.continuous.comp hproj).aestronglyMeasurable).const_mul c₀
  have h2_meas : AEStronglyMeasurable (fun r ↦
      affineWeightBilinear L L (-1) (W (Set.projIcc 0 T hT.le r)).u (SpatialPairL2.fst (f r)))
      (volume.restrict (Ioo s t)) := by
    refine
      ((affineWeightBilinear L L (-1)).isBoundedBilinearMap.continuous.comp_aestronglyMeasurable
        ((HirotaSatsumaState.uCLM.continuous.comp hproj).aestronglyMeasurable.prodMk
          ((SpatialPairL2.fstCLM L).continuous.comp_aestronglyMeasurable hf_meas))).congr
      (ae_of_all _ fun r ↦ ?_)
    simp only [Function.comp_apply, HirotaSatsumaState.uCLM_apply, SpatialPairL2.fstCLM_apply]
  have h3_meas : AEStronglyMeasurable (fun r ↦
      affineWeightBilinear L 0 1 (W (Set.projIcc 0 T hT.le r)).v (SpatialPairL2.snd (f r)))
      (volume.restrict (Ioo s t)) := by
    refine ((affineWeightBilinear L 0 1).isBoundedBilinearMap.continuous.comp_aestronglyMeasurable
      ((HirotaSatsumaState.vCLM.continuous.comp hproj).aestronglyMeasurable.prodMk
        ((SpatialPairL2.sndCLM L).continuous.comp_aestronglyMeasurable hf_meas))).congr
      (ae_of_all _ fun r ↦ ?_)
    simp only [Function.comp_apply, HirotaSatsumaState.vCLM_apply, SpatialPairL2.sndCLM_apply]
  have hexp_meas : AEStronglyMeasurable (fun r : ℝ ↦ Real.exp (lam * r))
      (volume.restrict (Ioo s t)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  have htot_meas : AEStronglyMeasurable (fun r ↦ lyapunovForcingIntegrand c₀ lam μ₁ (f r) W r)
      (volume.restrict (Ioo s t)) :=
    hexp_meas.mul (h1_meas.add ((h2_meas.add h3_meas).const_mul μ₁))
  have hdom : IntegrableOn (fun r ↦ ‖f r‖ * C) (Ioo s t) volume :=
    IntegrableOn.mono_set (((Lp.memLp f).integrable le_rfl).norm.mul_const C)
      (Ioo_subset_Ioo hs ht)
  refine hdom.mono' htot_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hle := norm_lyapunovForcingIntegrand_le c₀ lam μ₁ (Ioo_subset_Ioo hs ht hr) (f r) W
  have hC : Real.exp (|lam| * T) * (|c₀| + |μ₁| * (2 * L)) * ‖W‖ * ‖f r‖ = ‖f r‖ * C := by
    dsimp only [C]; ring
  exact hle.trans_eq hC

/-- Bounded bilinearity of the exponentially weighted Lyapunov forcing pairing. -/
theorem isBoundedBilinearMap_lyapunovForcingPairing {L β h T : ℝ}
    [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)] [Fact (0 < T)]
    (c₀ lam μ₁ : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ T) :
    IsBoundedBilinearMap ℝ (fun p :
        Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T)) ×
          C(Icc 0 T, HirotaSatsumaState L β h) ↦
      ∫ r in Ioo s t, Real.exp (lam * r) *
        (c₀ * ⟪p.1 r, HirotaSatsumaState.spatialPairCLM
            (p.2 (Set.projIcc 0 T (Fact.out : 0 < T).le r))⟫_ℝ +
          μ₁ * (affineWeightBilinear L L (-1)
              (p.2 (Set.projIcc 0 T (Fact.out : 0 < T).le r)).u (SpatialPairL2.fst (p.1 r)) +
            affineWeightBilinear L 0 1
              (p.2 (Set.projIcc 0 T (Fact.out : 0 < T).le r)).v (SpatialPairL2.snd (p.1 r))))) where
  add_left f₁ f₂ W := by
    change ∫ r in Ioo s t, lyapunovForcingIntegrand c₀ lam μ₁ ((f₁ + f₂) r) W r =
      (∫ r in Ioo s t, lyapunovForcingIntegrand c₀ lam μ₁ (f₁ r) W r) +
        ∫ r in Ioo s t, lyapunovForcingIntegrand c₀ lam μ₁ (f₂ r) W r
    rw [← integral_add (integrableOn_lyapunovForcingPairing c₀ lam μ₁ hs ht f₁ W)
      (integrableOn_lyapunovForcingPairing c₀ lam μ₁ hs ht f₂ W)]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hs ht)
        (Lp.coeFn_add f₁ f₂))] with r hadd hrI
    dsimp only [lyapunovForcingIntegrand]
    rw [hadd hrI, Pi.add_apply, inner_add_left, SpatialPairL2.fst_add, SpatialPairL2.snd_add,
      map_add, map_add]; ring
  smul_left c f W := by
    change ∫ r in Ioo s t, lyapunovForcingIntegrand c₀ lam μ₁ ((c • f) r) W r =
      c • ∫ r in Ioo s t, lyapunovForcingIntegrand c₀ lam μ₁ (f r) W r
    rw [smul_eq_mul, ← integral_const_mul]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hs ht)
        (Lp.coeFn_smul c f))] with r hsm hrI
    dsimp only [lyapunovForcingIntegrand]
    rw [hsm hrI, Pi.smul_apply, inner_smul_left, RCLike.conj_to_real, SpatialPairL2.fst_smul,
      SpatialPairL2.snd_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  add_right f W₁ W₂ := by
    change ∫ r in Ioo s t, lyapunovForcingIntegrand c₀ lam μ₁ (f r) (W₁ + W₂) r =
      (∫ r in Ioo s t, lyapunovForcingIntegrand c₀ lam μ₁ (f r) W₁ r) +
        ∫ r in Ioo s t, lyapunovForcingIntegrand c₀ lam μ₁ (f r) W₂ r
    rw [← integral_add (integrableOn_lyapunovForcingPairing c₀ lam μ₁ hs ht f W₁)
      (integrableOn_lyapunovForcingPairing c₀ lam μ₁ hs ht f W₂)]
    refine setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun r _ ↦ ?_)
    dsimp only [lyapunovForcingIntegrand]
    simp only [ContinuousMap.add_apply, map_add, inner_add_right, HirotaSatsumaState.u_add,
      HirotaSatsumaState.v_add, add_apply]; ring
  smul_right c f W := by
    change ∫ r in Ioo s t, lyapunovForcingIntegrand c₀ lam μ₁ (f r) (c • W) r =
      c • ∫ r in Ioo s t, lyapunovForcingIntegrand c₀ lam μ₁ (f r) W r
    rw [smul_eq_mul, ← integral_const_mul]
    refine setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun r _ ↦ ?_)
    dsimp only [lyapunovForcingIntegrand]
    simp only [ContinuousMap.smul_apply, map_smul, inner_smul_right, HirotaSatsumaState.u_smul,
      HirotaSatsumaState.v_smul, smul_apply, smul_eq_mul]; ring
  bound := by
    have hL : 0 < L := Fact.out
    let C₀ : ℝ := Real.exp (|lam| * T) * (|c₀| + |μ₁| * (2 * L))
    let C : ℝ := C₀ + 1
    have hC₀_nn : 0 ≤ C₀ := by dsimp only [C₀]; positivity
    have hC_pos : 0 < C := by dsimp only [C]; linarith
    refine ⟨C, hC_pos, fun f W ↦ ?_⟩
    have hint2 : IntegrableOn (fun r ↦ ‖f r‖ * (C₀ * ‖W‖)) (Ioo s t) volume :=
      IntegrableOn.mono_set (((Lp.memLp f).integrable le_rfl).norm.mul_const (C₀ * ‖W‖))
        (Ioo_subset_Ioo hs ht)
    have hbd : ‖∫ r in Ioo s t, lyapunovForcingIntegrand c₀ lam μ₁ (f r) W r‖ ≤
        ∫ r in Ioo s t, ‖f r‖ * (C₀ * ‖W‖) := by
      refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
        (integrableOn_lyapunovForcingPairing c₀ lam μ₁ hs ht f W).norm hint2 ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact (norm_lyapunovForcingIntegrand_le c₀ lam μ₁ (Ioo_subset_Ioo hs ht hr)
        (f r) W).trans_eq (by dsimp only [C₀]; ring)
    have hC₀_le : C₀ ≤ C := by dsimp only [C]; linarith
    calc ‖∫ r in Ioo s t, Real.exp (lam * r) * _‖
        ≤ ∫ r in Ioo s t, ‖f r‖ * (C₀ * ‖W‖) := hbd
      _ = (∫ r in Ioo s t, ‖f r‖) * (C₀ * ‖W‖) := MeasureTheory.integral_mul_const _ _
      _ ≤ (∫ r in Ioo 0 T, ‖f r‖) * (C₀ * ‖W‖) :=
          mul_le_mul_of_nonneg_right (setIntegral_mono_set ((Lp.memLp f).integrable le_rfl).norm
            (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (Eventually.of_forall fun _ h ↦ Ioo_subset_Ioo hs ht h))
            (mul_nonneg hC₀_nn (norm_nonneg _))
      _ = C₀ * ‖f‖ * ‖W‖ := by rw [L1.norm_eq_integral_norm]; ring
      _ ≤ C * ‖f‖ * ‖W‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC₀_le (norm_nonneg _)) (norm_nonneg _)

end ContinuityHelpers

end Papers.arxiv_2408_15705

end
