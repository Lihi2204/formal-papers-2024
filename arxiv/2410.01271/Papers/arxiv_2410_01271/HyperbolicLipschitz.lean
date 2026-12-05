module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Mateljević, N. Mutavdžić, B. Purtić,
   "Green function for $T_\alpha$-Laplacian in higher dimensions", arXiv:2410.01271,
   https://arxiv.org/abs/2410.01271. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01271.HyperbolicGreen
public import Papers.arxiv_2410_01271.HyperbolicPoisson
public import Papers.arxiv_2410_01271.OperatorsAndGreenIdentity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2410_01271.MobiusTransformations
import Papers.arxiv_2410_01271.SphericalIntegrals
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Global Lipschitz Regularity for Hyperbolic Poisson and Green Potentials

Formalizes Theorem `\ref{ChenRasThm}` and parts **(A)** and **(B)** from M. Mateljević,
N. Mutavdžić, and B. Purtić, *"Green function for $T_\alpha$-Laplacian in higher dimensions"*
(`arXiv:2410.01271v1`, `main.tex` lines 1070–1096), unconditionally under standard Lean axioms.

## Source correspondence

* `main.tex` lines 1070–1087 (`\ref{ChenRasThm}`): `hyperbolic_dirichlet_lipschitz`,
  `hyperbolic_dirichlet_lipschitz_self`, `hyperbolic_poisson_eq_lipschitz`, and the witness
  `hyperbolic_dirichlet_lipschitz_witness`.
* `main.tex` lines 1088–1096 (parts **(A)** and **(B)**):
  `hyperbolicVecPoissonIntegral_lipschitz_of_lipschitz`,
  `hyperbolicVecGreenIntegral_lipschitz_of_bound`.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal Gradient RealInnerProductSpace

namespace Papers.arxiv_2410_01271

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma integral_uniformSphereMeasure_eq_inv_smul_toSphere {n : ℕ} (hn : 1 ≤ n)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (g : sphere (0 : Euc n) 1 → G) :
    ∫ t, g t ∂TauCeti.Probability.uniformSphereMeasure (Euc n) =
      (TauCeti.roundSphereVolume (n - 1))⁻¹ • ∫ t, g t ∂(volume : Measure (Euc n)).toSphere := by
  rw [TauCeti.Probability.uniformSphereMeasure_def, integral_smul_measure, ENNReal.toReal_inv,
    TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin,
    show (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 by norm_cast; omega,
    ← TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma (n - 1),
    ENNReal.toReal_ofReal (TauCeti.roundSphereVolume_pos (n - 1)).le]

private lemma integrable_toSphere_of_continuous {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {f : sphere (0 : Euc n) 1 → F} (hf : Continuous f) :
    Integrable f (volume : Measure (Euc n)).toSphere :=
  integrableOn_univ.mp (hf.continuousOn.integrableOn_compact isCompact_univ)

private lemma ball_diff_singleton_ae_eq {n : ℕ} (hn : 1 ≤ n) (p : Euc n) :
    (ball (0 : Euc n) 1 \ {p}) =ᵐ[volume] ball (0 : Euc n) 1 := by
  have : Nontrivial (Euc n) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  rw [ae_eq_set]
  exact ⟨by simp, measure_mono_null (fun z hz ↦ by by_contra h; exact hz.2 ⟨hz.1, h⟩)
    (measure_singleton p)⟩

private lemma sphere_mem_of_unit {n : ℕ} (hn : 1 ≤ n) (x : Euc n) :
    ∃ x₀ : sphere (0 : Euc n) 1, x = ‖x‖ • (x₀ : Euc n) := by
  by_cases hx : x = 0
  · subst hx; have : NeZero n := ⟨by omega⟩; exact ⟨unitLast n, by simp⟩
  · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    exact ⟨⟨‖x‖⁻¹ • x, by rw [mem_sphere_zero_iff_norm, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hxn.le), inv_mul_cancel₀ hxn.ne']⟩,
      by simp [smul_smul, mul_inv_cancel₀ hxn.ne']⟩

private lemma opNorm_smulRight_le {n m : ℕ} (L : Euc n →L[ℝ] ℝ) (v : Euc m) :
    ‖L.smulRight v‖ ≤ ‖L‖ * ‖v‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ by
    simp only [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (L.le_opNorm w) (norm_nonneg v)).trans_eq (by ring)

private lemma one_sub_norm_sq_le_mobiusBracketSq {n : ℕ} {x z : Euc n}
    (hx : ‖x‖ < 1) (hz : ‖z‖ < 1) : (1 - ‖x‖) ^ 2 ≤ mobiusBracketSq x z :=
  (sq_le_sq' (by nlinarith [norm_nonneg x, norm_nonneg z])
    (by nlinarith [norm_nonneg x, norm_nonneg z])).trans
    (one_sub_norm_mul_sq_le_mobiusBracketSq x z)

private lemma pow_succ_sub_one {n : ℕ} (hn : 1 ≤ n) (a : ℝ) : a ^ n = a * a ^ (n - 1) := by
  rw [← pow_succ', show n - 1 + 1 = n by omega]

/-! ### Part (A): Global Lipschitz Continuity of `hyperbolicVecPoissonIntegral` -/

section PoissonLipschitz

private lemma continuous_hyperbolicPoissonKernel_sphere {n : ℕ} {z : Euc n} (hz : ‖z‖ < 1) :
    Continuous (fun ζ : sphere (0 : Euc n) 1 ↦ hyperbolicPoissonKernel n z ζ.1) := by
  simp_rw [hyperbolicPoissonKernel_apply]
  refine (continuous_const.div ((continuous_subtype_val.sub continuous_const).norm.pow 2)
    fun ζ ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦ by
      have := mem_sphere_zero_iff_norm.mp ζ.2; rw [h] at this; linarith))).pow _

private lemma hasFDerivAt_hyperbolicPoissonKernel {n : ℕ} (hn : 2 ≤ n)
    {z ζ : Euc n} (hζ : ‖ζ‖ = 1) (hz : ‖z‖ < 1) :
    HasFDerivAt (fun w : Euc n ↦ hyperbolicPoissonKernel n w ζ)
      ((((n - 1 : ℕ) : ℝ) * ((1 - ‖z‖ ^ 2) / ‖ζ - z‖ ^ 2) ^ (n - 2)) •
        ((‖ζ - z‖ ^ 2)⁻¹ • (-(2 : ℝ) • innerSL ℝ z) -
          ((1 - ‖z‖ ^ 2) / (‖ζ - z‖ ^ 2) ^ 2) • ((2 : ℝ) • innerSL ℝ (z - ζ)))) z := by
  have hden : ‖ζ - z‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦ by rw [h] at hζ; linarith))
  have hu : HasFDerivAt (fun w : Euc n ↦ 1 - ‖w‖ ^ 2) (-(2 : ℝ) • innerSL ℝ z) z :=
    ((hasFDerivAt_const (1 : ℝ) z).sub (hasStrictFDerivAt_norm_sq z).hasFDerivAt).congr_fderiv
      (by ext v; simp)
  have hv : HasFDerivAt (fun w : Euc n ↦ ‖ζ - w‖ ^ 2) ((2 : ℝ) • innerSL ℝ (z - ζ)) z := by
    have hsub : HasFDerivAt (fun w : Euc n ↦ w - ζ) (ContinuousLinearMap.id ℝ (Euc n)) z :=
      ((hasFDerivAt_id z).sub (hasFDerivAt_const ζ z)).congr_fderiv (by ext v; simp)
    rw [show (fun w : Euc n ↦ ‖ζ - w‖ ^ 2) = fun w ↦ ‖w - ζ‖ ^ 2 from
      funext fun w ↦ by rw [norm_sub_rev]]
    refine ((hasStrictFDerivAt_norm_sq (z - ζ)).hasFDerivAt.comp z hsub).congr_fderiv ?_
    ext v; simp
  have hq : HasFDerivAt (fun w : Euc n ↦ (1 - ‖w‖ ^ 2) / ‖ζ - w‖ ^ 2)
      ((‖ζ - z‖ ^ 2)⁻¹ • (-(2 : ℝ) • innerSL ℝ z) -
        ((1 - ‖z‖ ^ 2) / (‖ζ - z‖ ^ 2) ^ 2) • ((2 : ℝ) • innerSL ℝ (z - ζ))) z := by
    simp_rw [div_eq_mul_inv]
    refine (hu.mul ((hasDerivAt_inv hden).comp_hasFDerivAt z hv)).congr_fderiv ?_
    ext v
    simp only [add_apply, sub_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
      Function.comp_apply]
    field_simp [hden]; ring
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (n - 1))
      (((n - 1 : ℕ) : ℝ) * ((1 - ‖z‖ ^ 2) / ‖ζ - z‖ ^ 2) ^ (n - 2))
      ((1 - ‖z‖ ^ 2) / ‖ζ - z‖ ^ 2) := by
    simpa only [show n - 1 - 1 = n - 2 by omega] using
      hasDerivAt_pow (n - 1) ((1 - ‖z‖ ^ 2) / ‖ζ - z‖ ^ 2)
  simp_rw [hyperbolicPoissonKernel_apply]
  exact hpow.comp_hasFDerivAt z hq

private lemma continuous_fderiv_hyperbolicPoissonKernel {n : ℕ} (hn : 2 ≤ n)
    {z : Euc n} (hz : ‖z‖ < 1) :
    Continuous (fun ζ : sphere (0 : Euc n) 1 ↦
      fderiv ℝ (fun w ↦ hyperbolicPoissonKernel n w ζ.1) z) := by
  have hne : ∀ ζ : sphere (0 : Euc n) 1, ‖ζ.1 - z‖ ^ 2 ≠ 0 := fun ζ ↦
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦ by
      have := mem_sphere_zero_iff_norm.mp ζ.2; rw [h] at this; linarith))
  have hc : Continuous (fun ζ : sphere (0 : Euc n) 1 ↦ ‖ζ.1 - z‖ ^ 2) :=
    (continuous_subtype_val.sub continuous_const).norm.pow 2
  rw [show (fun ζ : sphere (0 : Euc n) 1 ↦ fderiv ℝ (fun w ↦ hyperbolicPoissonKernel n w ζ.1) z) =
      fun ζ ↦ (((n - 1 : ℕ) : ℝ) * ((1 - ‖z‖ ^ 2) / ‖ζ.1 - z‖ ^ 2) ^ (n - 2)) •
        ((‖ζ.1 - z‖ ^ 2)⁻¹ • (-(2 : ℝ) • innerSL ℝ z) -
          ((1 - ‖z‖ ^ 2) / (‖ζ.1 - z‖ ^ 2) ^ 2) • ((2 : ℝ) • innerSL ℝ (z - ζ.1))) from
    funext fun ζ ↦ (hasFDerivAt_hyperbolicPoissonKernel hn
      (mem_sphere_zero_iff_norm.mp ζ.2) hz).fderiv]
  exact (continuous_const.mul ((continuous_const.div hc hne).pow _)).smul
    (((hc.inv₀ hne).smul continuous_const).sub
      ((continuous_const.div (hc.pow 2) fun ζ ↦ pow_ne_zero 2 (hne ζ)).smul
        (((innerSL ℝ).continuous.comp (continuous_const.sub continuous_subtype_val)).const_smul
          (2 : ℝ))))

private lemma norm_fderiv_hyperbolicPoissonKernel_le {n : ℕ} (hn : 2 ≤ n)
    {z ζ : Euc n} (hζ : ‖ζ‖ = 1) (hz : ‖z‖ < 1) :
    ‖fderiv ℝ (fun w : Euc n ↦ hyperbolicPoissonKernel n w ζ) z‖ ≤
      2 * ((n - 1 : ℕ) : ℝ) * (1 - ‖z‖ ^ 2) ^ (n - 2) / ‖z - ζ‖ ^ (2 * n - 2) +
      2 * ((n - 1 : ℕ) : ℝ) * (1 - ‖z‖ ^ 2) ^ (n - 1) / ‖z - ζ‖ ^ (2 * n - 1) := by
  rw [(hasFDerivAt_hyperbolicPoissonKernel hn hζ hz).fderiv]
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hdist : 0 < ‖z - ζ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by rw [h] at hz; linarith)
  have hrev : ‖ζ - z‖ = ‖z - ζ‖ := norm_sub_rev ζ z
  have hcoef : 0 ≤ ((n - 1 : ℕ) : ℝ) * ((1 - ‖z‖ ^ 2) / ‖ζ - z‖ ^ 2) ^ (n - 2) := by positivity
  rw [norm_smul, Real.norm_of_nonneg hcoef]
  have h1 : ‖(‖ζ - z‖ ^ 2)⁻¹ • (-(2 : ℝ) • innerSL ℝ z)‖ ≤ 2 / ‖z - ζ‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), hrev, norm_smul,
      Real.norm_eq_abs, abs_neg, abs_of_pos two_pos, innerSL_apply_norm, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (sq_nonneg _))
  have h2 : ‖((1 - ‖z‖ ^ 2) / (‖ζ - z‖ ^ 2) ^ 2) • ((2 : ℝ) • innerSL ℝ (z - ζ))‖ ≤
      2 * (1 - ‖z‖ ^ 2) / ‖z - ζ‖ ^ 3 := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg h1z.le (sq_nonneg _)), hrev, norm_smul,
      Real.norm_of_nonneg two_pos.le, innerSL_apply_norm]
    exact le_of_eq (by field_simp [hdist.ne'])
  refine (mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add h1 h2)) hcoef).trans_eq ?_
  rw [hrev, div_pow, ← pow_mul, mul_add]; congr 1
  · field_simp [hdist.ne']; rw [show 2 * n - 2 = 2 * (n - 2) + 2 by omega, pow_add]; ring
  · field_simp [hdist.ne']
    rw [show 2 * n - 1 = 2 * (n - 2) + 3 by omega, show n - 1 = (n - 2) + 1 by omega,
      pow_add, pow_add, pow_one]; ring

private lemma hasFDerivAt_hyperbolicVecPoissonIntegral {n m : ℕ} (hn : 2 ≤ n)
    {g : Euc n → Euc m} (hg : ContinuousOn g (sphere 0 1))
    {x : Euc n} (hx : x ∈ ball (0 : Euc n) 1) :
    HasFDerivAt (hyperbolicVecPoissonIntegral n m g)
      ((TauCeti.roundSphereVolume (n - 1))⁻¹ •
        ∫ ζ : sphere (0 : Euc n) 1,
          (fderiv ℝ (fun w ↦ hyperbolicPoissonKernel n w ζ.1) x).smulRight (g ζ.1)
          ∂(volume : Measure (Euc n)).toSphere) x := by
  have hx' : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  let r : ℝ := (1 + ‖x‖) / 2
  have hr1 : r < 1 := by dsimp [r]; linarith
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hg_c : Continuous (fun ζ : sphere (0 : Euc n) 1 ↦ g ζ.1) :=
    hg.comp_continuous continuous_subtype_val fun ζ ↦ ζ.2
  obtain ⟨Cg, hCg⟩ := isCompact_univ.exists_bound_of_continuousOn hg_c.continuousOn
  let B : ℝ := (2 * ((n - 1 : ℕ) : ℝ) / (1 - r) ^ (2 * n - 2) +
      2 * ((n - 1 : ℕ) : ℝ) / (1 - r) ^ (2 * n - 1)) * max Cg 0
  rw [hyperbolicVecPoissonIntegral_def]
  refine (hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun z (ζ : sphere (0 : Euc n) 1) ↦ hyperbolicPoissonKernel n z ζ.1 • g ζ.1)
    (F' := fun z (ζ : sphere (0 : Euc n) 1) ↦
      (fderiv ℝ (fun w ↦ hyperbolicPoissonKernel n w ζ.1) z).smulRight (g ζ.1))
    (bound := fun _ ↦ B)
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (show ‖x‖ < r by dsimp [r]; linarith)))
    (by filter_upwards [isOpen_ball.mem_nhds hx] with z hz
        exact ((continuous_hyperbolicPoissonKernel_sphere
          (mem_ball_zero_iff.mp hz)).smul hg_c).aestronglyMeasurable)
    (integrable_toSphere_of_continuous
      ((continuous_hyperbolicPoissonKernel_sphere hx').smul hg_c))
    (((ContinuousLinearMap.smulRightL ℝ (Euc n) (Euc m)).isBoundedBilinearMap.continuous.comp
      ((continuous_fderiv_hyperbolicPoissonKernel hn hx').prodMk hg_c)).aestronglyMeasurable)
    (ae_of_all _ fun ζ z hz ↦ by
      have hz1 : ‖z‖ < 1 := (mem_ball_zero_iff.mp hz).trans hr1
      have hζ1 : ‖ζ.1‖ = 1 := mem_sphere_zero_iff_norm.mp ζ.2
      have hdist : 1 - r ≤ ‖z - ζ.1‖ := by
        have := norm_sub_norm_le ζ.1 z; rw [norm_sub_rev, hζ1] at this
        linarith [mem_ball_zero_iff.mp hz]
      have h1z : 0 ≤ 1 - ‖z‖ ^ 2 ∧ 1 - ‖z‖ ^ 2 ≤ 1 :=
        ⟨by nlinarith [norm_nonneg z], by nlinarith⟩
      have hbd : ∀ j k : ℕ, 2 * ((n - 1 : ℕ) : ℝ) * (1 - ‖z‖ ^ 2) ^ j / ‖z - ζ.1‖ ^ k ≤
          2 * ((n - 1 : ℕ) : ℝ) / (1 - r) ^ k := fun j k ↦
        div_le_div₀ (by positivity)
          (mul_le_of_le_one_right (by positivity) (pow_le_one₀ h1z.1 h1z.2))
          (pow_pos h1r _) (pow_le_pow_left₀ h1r.le hdist _)
      have hfd := (norm_fderiv_hyperbolicPoissonKernel_le hn hζ1 hz1).trans
        (add_le_add (hbd (n - 2) (2 * n - 2)) (hbd (n - 1) (2 * n - 1)))
      exact (opNorm_smulRight_le _ _).trans (mul_le_mul hfd
        ((hCg ζ (mem_univ ζ)).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)))
    (integrable_const B)
    (ae_of_all _ fun ζ z hz ↦ by
      have h1 := hasFDerivAt_hyperbolicPoissonKernel hn (mem_sphere_zero_iff_norm.mp ζ.2)
        ((mem_ball_zero_iff.mp hz).trans hr1)
      exact (h1.fderiv ▸ h1).smul_const (g ζ.1))).const_smul (TauCeti.roundSphereVolume (n - 1))⁻¹

private lemma integrable_shiftedSpherePower {n : ℕ} (α : ℝ) (x₀ : sphere (0 : Euc n) 1)
    {z : Euc n} (hz : ‖z‖ < 1) :
    Integrable (fun ζ : sphere (0 : Euc n) 1 ↦
      ‖(x₀ : Euc n) - (ζ : Euc n)‖ ^ (1 : ℝ) / ‖z - (ζ : Euc n)‖ ^ ((n : ℝ) + α))
      (TauCeti.Probability.uniformSphereMeasure (Euc n)) := by
  have hne : ∀ ζ : sphere (0 : Euc n) 1, 0 < ‖z - (ζ : Euc n)‖ := fun ζ ↦
    norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
      have := mem_sphere_zero_iff_norm.mp ζ.2; rw [← h] at this; linarith)
  exact integrableOn_univ.mp ((((continuous_const.sub continuous_subtype_val).norm.rpow_const
    fun _ ↦ Or.inr zero_le_one).div ((continuous_const.sub continuous_subtype_val).norm.rpow_const
    fun ζ ↦ Or.inl (hne ζ).ne') fun ζ ↦ (Real.rpow_pos_of_pos (hne ζ) _).ne').continuousOn
    |>.integrableOn_compact isCompact_univ)

private lemma one_sub_sq_pow_mul_shiftedSpherePower_le {n k : ℕ} {C : ℝ}
    (hJ : ∀ (e : sphere (0 : Euc n) 1), ∀ r ∈ Ico (0 : ℝ) 1,
      (1 - r) ^ (k : ℝ) * shiftedSpherePowerIntegral (k : ℝ) 1 e (r • (e : Euc n)) ≤
        C * (1 - r) ^ ((1 : ℝ) - 1))
    {z : Euc n} (hz : ‖z‖ < 1) {x₀ : sphere (0 : Euc n) 1} (hx₀ : z = ‖z‖ • (x₀ : Euc n)) :
    (1 - ‖z‖ ^ 2) ^ k * shiftedSpherePowerIntegral (k : ℝ) 1 x₀ z ≤ 2 ^ k * C := by
  have hle := hJ x₀ ‖z‖ ⟨norm_nonneg z, hz⟩
  rw [sub_self, Real.rpow_zero, mul_one, Real.rpow_natCast, ← hx₀] at hle
  have hJnn : 0 ≤ shiftedSpherePowerIntegral (k : ℝ) 1 x₀ z := by
    rw [shiftedSpherePowerIntegral_def]
    exact integral_nonneg fun _ ↦ div_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hsq : (1 - ‖z‖ ^ 2) ^ k ≤ 2 ^ k * (1 - ‖z‖) ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by nlinarith [norm_nonneg z]) (by nlinarith [norm_nonneg z]) k
  exact ((mul_le_mul_of_nonneg_right hsq hJnn).trans_eq (mul_assoc _ _ _)).trans
    (mul_le_mul_of_nonneg_left hle (by positivity))

/-- **Global Lipschitz Continuity of the Hyperbolic Poisson–Szegő Integral (Part (A))**: for
$n \ge 3$, if $\phi : \mathbb{S}^{n - 1} \to \mathbb{R}^m$ is $L$-Lipschitz, then its hyperbolic
Poisson–Szegő integral $P_h[\phi]$ is globally $(C \cdot L)$-Lipschitz on $\mathbb{B}^n$ with a
constant $C > 0$ depending only on $n$. -/
theorem hyperbolicVecPoissonIntegral_lipschitz_of_lipschitz {n m : ℕ} (hn : 3 ≤ n) :
    ∃ C > 0, ∀ {L : ℝ}, 0 ≤ L →
      ∀ {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)},
      (∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ∀ η ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ‖φ ξ - φ η‖ ≤ L * ‖ξ - η‖) →
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          ‖hyperbolicVecPoissonIntegral n m φ x - hyperbolicVecPoissonIntegral n m φ y‖ ≤
            (C * L) * ‖x - y‖ := by
  obtain ⟨hn2, hn1⟩ : 2 ≤ n ∧ 1 ≤ n := by omega
  obtain ⟨C₁, hC₁, hJ₁⟩ := shiftedSpherePowerIntegral_radial_le hn2
    (α := ((n - 2 : ℕ) : ℝ)) (by exact_mod_cast (show 0 < n - 2 by omega)) zero_lt_one le_rfl
  obtain ⟨C₂, hC₂, hJ₂⟩ := shiftedSpherePowerIntegral_radial_le hn2
    (α := ((n - 1 : ℕ) : ℝ)) (by exact_mod_cast (show 0 < n - 1 by omega)) zero_lt_one le_rfl
  let C : ℝ := 2 * ((n - 1 : ℕ) : ℝ) * (2 ^ (n - 2) * C₁ + 2 ^ (n - 1) * C₂)
  refine ⟨C, by have : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
                dsimp [C]; positivity, fun {L} hL {φ} hφ x hx y hy ↦ ?_⟩
  have hφ_cont : ContinuousOn φ (sphere (0 : Euc n) 1) :=
    (LipschitzOnWith.of_dist_le_mul (K := ⟨L, hL⟩) fun ξ hξ η hη ↦ by
      rw [dist_eq_norm, dist_eq_norm]; exact hφ ξ hξ η hη).continuousOn
  refine (convex_ball (0 : Euc n) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ (hasFDerivAt_hyperbolicVecPoissonIntegral hn2 hφ_cont hz).differentiableAt)
    (fun z hz ↦ ?_) hy hx
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  obtain ⟨x₀, hx₀⟩ := sphere_mem_of_unit hn1 z
  let g : Euc n → Euc m := fun ζ ↦ φ ζ - φ x₀.1
  have hg_cont : ContinuousOn g (sphere (0 : Euc n) 1) := hφ_cont.sub continuousOn_const
  have hfev : hyperbolicVecPoissonIntegral n m φ =ᶠ[𝓝 z]
      fun w ↦ hyperbolicVecPoissonIntegral n m g w + φ x₀.1 := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    have hK := continuous_hyperbolicPoissonKernel_sphere (mem_ball_zero_iff.mp hw)
    have hint1 : Integrable (fun ζ : sphere (0 : Euc n) 1 ↦
        hyperbolicPoissonKernel n w ζ.1 • φ ζ.1) (volume : Measure (Euc n)).toSphere :=
      integrable_toSphere_of_continuous
        (hK.smul (hφ_cont.comp_continuous continuous_subtype_val fun ζ ↦ ζ.2))
    have hint2 : Integrable (fun ζ : sphere (0 : Euc n) 1 ↦
        hyperbolicPoissonKernel n w ζ.1 • φ x₀.1) (volume : Measure (Euc n)).toSphere :=
      integrable_toSphere_of_continuous (hK.smul (continuous_const (y := φ x₀.1)))
    have hconst := hyperbolicVecPoissonIntegral_const (m := m) hn1 hw (φ x₀.1)
    rw [hyperbolicVecPoissonIntegral_apply] at hconst
    rw [hyperbolicVecPoissonIntegral_apply, hyperbolicVecPoissonIntegral_apply, ← hconst]
    simp only [g, smul_sub]; rw [integral_sub hint1 hint2, smul_sub, sub_add_cancel]
  rw [hfev.fderiv_eq,
    ((hasFDerivAt_hyperbolicVecPoissonIntegral hn2 hg_cont hz).add_const (φ x₀.1)).fderiv,
    ← integral_uniformSphereMeasure_eq_inv_smul_toSphere hn1]
  have hJ1_int := integrable_shiftedSpherePower ((n - 2 : ℕ) : ℝ) x₀ hz'
  have hJ2_int := integrable_shiftedSpherePower ((n - 1 : ℕ) : ℝ) x₀ hz'
  let c1 : ℝ := 2 * ((n - 1 : ℕ) : ℝ) * L * (1 - ‖z‖ ^ 2) ^ (n - 2)
  let c2 : ℝ := 2 * ((n - 1 : ℕ) : ℝ) * L * (1 - ‖z‖ ^ 2) ^ (n - 1)
  have hpt : ∀ ζ : sphere (0 : Euc n) 1,
      ‖(fderiv ℝ (fun w ↦ hyperbolicPoissonKernel n w ζ.1) z).smulRight (g ζ.1)‖ ≤
        c1 * (‖(x₀ : Euc n) - (ζ : Euc n)‖ ^ (1 : ℝ) /
            ‖z - (ζ : Euc n)‖ ^ ((n : ℝ) + ((n - 2 : ℕ) : ℝ))) +
          c2 * (‖(x₀ : Euc n) - (ζ : Euc n)‖ ^ (1 : ℝ) /
            ‖z - (ζ : Euc n)‖ ^ ((n : ℝ) + ((n - 1 : ℕ) : ℝ))) := fun ζ ↦ by
    have hg_bd : ‖g ζ.1‖ ≤ L * ‖(x₀ : Euc n) - (ζ : Euc n)‖ := by
      dsimp [g]; rw [norm_sub_rev (x₀ : Euc n)]; exact hφ ζ.1 ζ.2 x₀.1 x₀.2
    have hexp : ∀ k : ℕ, k ≤ n → ‖z - (ζ : Euc n)‖ ^ ((n : ℝ) + ((n - k : ℕ) : ℝ)) =
        ‖z - (ζ : Euc n)‖ ^ (2 * n - k) := fun k hk ↦ by
      rw [show (n : ℝ) + ((n - k : ℕ) : ℝ) = ((2 * n - k : ℕ) : ℝ) by
        rw [Nat.cast_sub hk, Nat.cast_sub (by omega)]; push_cast; ring, Real.rpow_natCast]
    refine (opNorm_smulRight_le _ _).trans ((mul_le_mul
      (norm_fderiv_hyperbolicPoissonKernel_le hn2 (mem_sphere_zero_iff_norm.mp ζ.2) hz')
      hg_bd (norm_nonneg _) (by positivity)).trans_eq ?_)
    rw [Real.rpow_one, hexp 2 hn2, hexp 1 hn1]; dsimp [c1, c2]; ring
  have hstep1 : ‖∫ ζ : sphere (0 : Euc n) 1,
        (fderiv ℝ (fun w ↦ hyperbolicPoissonKernel n w ζ.1) z).smulRight (g ζ.1)
        ∂TauCeti.Probability.uniformSphereMeasure (Euc n)‖ ≤
      c1 * shiftedSpherePowerIntegral ((n - 2 : ℕ) : ℝ) 1 x₀ z +
        c2 * shiftedSpherePowerIntegral ((n - 1 : ℕ) : ℝ) 1 x₀ z := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [shiftedSpherePowerIntegral_def, shiftedSpherePowerIntegral_def, ← integral_const_mul,
      ← integral_const_mul, ← integral_add (hJ1_int.const_mul c1) (hJ2_int.const_mul c2)]
    refine integral_mono (((hJ1_int.const_mul c1).add (hJ2_int.const_mul c2)).mono'
      (((ContinuousLinearMap.smulRightL ℝ (Euc n) (Euc m)).isBoundedBilinearMap.continuous.comp
        ((continuous_fderiv_hyperbolicPoissonKernel hn2 hz').prodMk
          (hg_cont.comp_continuous continuous_subtype_val fun ζ ↦ ζ.2))).norm
        |>.aestronglyMeasurable)
      (ae_of_all _ fun ζ ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt ζ))
      ((hJ1_int.const_mul c1).add (hJ2_int.const_mul c2)) hpt
  have hb1 := one_sub_sq_pow_mul_shiftedSpherePower_le (fun e r hr ↦ (hJ₁ e r hr).2) hz' hx₀
  have hb2 := one_sub_sq_pow_mul_shiftedSpherePower_le (fun e r hr ↦ (hJ₂ e r hr).2) hz' hx₀
  refine hstep1.trans ((le_of_eq (by dsimp [c1, c2]; ring)).trans
    ((mul_le_mul_of_nonneg_left (a := 2 * ((n - 1 : ℕ) : ℝ) * L) (add_le_add hb1 hb2)
      (by positivity)).trans_eq (by dsimp [C]; ring)))

end PoissonLipschitz

/-! ### Part (B): Global Lipschitz Continuity of `hyperbolicVecGreenIntegral` -/

section GreenLipschitz

private def greenGradKernel (n : ℕ) (x y : Euc n) : ℝ :=
  (1 - ‖x‖ ^ 2) ^ (n - 2) / (‖x - y‖ ^ (n - 1) * mobiusBracket x y ^ (n - 1))

private lemma greenGradKernel_nonneg {n : ℕ} {x y : Euc n} (hx : ‖x‖ ≤ 1) :
    0 ≤ greenGradKernel n x y :=
  div_nonneg (pow_nonneg (by nlinarith [norm_nonneg x]) _)
    (mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (mobiusBracket_nonneg _ _) _))

private lemma continuous_mobiusBracket_left {n : ℕ} (x : Euc n) :
    Continuous (mobiusBracket x) := by
  rw [show mobiusBracket x = fun y ↦ Real.sqrt (mobiusBracketSq x y) from
    funext (mobiusBracket_def x)]
  exact (contDiff_mobiusBracketSq (k := 0) x).continuous.sqrt

private lemma continuousOn_greenGradKernel_segment {n : ℕ} {x₁ x₂ y : Euc n}
    (hx₁ : x₁ ∈ ball (0 : Euc n) 1) (hx₂ : x₂ ∈ ball (0 : Euc n) 1)
    (hy : y ∈ ball (0 : Euc n) 1)
    (havoid : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • x₁ + t • x₂ ≠ y) :
    ContinuousOn (fun t : ℝ ↦ greenGradKernel n ((1 - t) • x₁ + t • x₂) y) (Icc 0 1) := by
  let γ : ℝ → Euc n := fun t ↦ (1 - t) • x₁ + t • x₂
  have hγ_c : Continuous γ := by dsimp [γ]; fun_prop
  have hB_c : Continuous (fun t : ℝ ↦ mobiusBracket (γ t) y) :=
    ((continuous_mobiusBracket_left y).comp hγ_c).congr fun _ ↦ mobiusBracket_comm _ _
  refine ((continuousOn_const.sub (hγ_c.continuousOn.norm.pow 2)).pow _).div
    (((hγ_c.continuousOn.sub continuousOn_const).norm.pow _).mul (hB_c.continuousOn.pow _))
    fun t ht ↦ mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (havoid t ht))))
      (pow_ne_zero _ (mobiusBracket_pos_of_lt_of_le (mem_ball_zero_iff.mp
        ((convex_ball (0 : Euc n) 1) hx₁ hx₂ (sub_nonneg.mpr ht.2) ht.1 (by ring)))
        (mem_ball_zero_iff.mp hy).le).ne')

private lemma measurable_greenGradKernel_comp {n : ℕ} (γ : ℝ → Euc n) (hγ : Continuous γ) :
    Measurable (fun p : ℝ × Euc n ↦ ENNReal.ofReal (greenGradKernel n (γ p.1) p.2)) := by
  have hsq : Continuous (fun p : ℝ × Euc n ↦ mobiusBracketSq (γ p.1) p.2) := by
    simp_rw [mobiusBracketSq_def]
    exact (continuous_const.add (((hγ.comp continuous_fst).norm.pow 2).mul
      (continuous_snd.norm.pow 2))).sub
      (continuous_const.mul ((hγ.comp continuous_fst).inner continuous_snd))
  have h3 : Measurable (fun p : ℝ × Euc n ↦ mobiusBracket (γ p.1) p.2 ^ (n - 1)) := by
    simp_rw [mobiusBracket_def]; exact (hsq.sqrt.pow _).measurable
  exact ((((continuous_const.sub ((hγ.comp continuous_fst).norm.pow 2)).pow _).measurable).div
    ((((hγ.comp continuous_fst).sub continuous_snd).norm.pow _).measurable.mul h3)).ennreal_ofReal

private lemma integrableOn_inv_norm_pow_ball {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (hk : k ≤ n - 1) :
    IntegrableOn (fun z : Euc n ↦ (‖z‖ ^ k)⁻¹) (ball 0 1) := by
  have : Nontrivial (Euc n) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  rw [show (fun z : Euc n ↦ (‖z‖ ^ k)⁻¹) = fun z ↦ (‖z - (0 : Euc n)‖ ^ k)⁻¹ from
    funext fun _ ↦ by simp,
    TauCeti.integrableOn_fun_norm_sub_addHaar (f := fun r : ℝ ↦ (r ^ k)⁻¹),
    finrank_euclideanSpace_fin]
  refine (integrableOn_congr_fun (fun r hr ↦ by
    conv_lhs => rw [smul_eq_mul, show n - 1 = (n - 1 - k) + k by omega, pow_add,
      mul_inv_cancel_right₀ (pow_ne_zero k hr.1.ne')]) measurableSet_Ioo).mpr ?_
  exact ((continuous_pow (n - 1 - k)).continuousOn.integrableOn_compact isCompact_Icc).mono_set
    Ioo_subset_Icc_self

private lemma integrableOn_green_integrand_of_bound {n m : ℕ} (hn : 3 ≤ n) {M : ℝ}
    {ψ : Euc n → Euc m} (hψ_meas : AEStronglyMeasurable ψ (volume.restrict (ball 0 1)))
    (hψ_bd : ∀ y ∈ ball (0 : Euc n) 1, ‖ψ y‖ ≤ M * (1 - ‖y‖ ^ 2))
    {x : Euc n} (hx : x ∈ ball (0 : Euc n) 1) :
    IntegrableOn (fun y : Euc n ↦
      (hyperbolicGreenKernel n x y / (1 - ‖y‖ ^ 2) ^ n) • ψ y) (ball 0 1) := by
  have hx' : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have h1x2 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hscalar : IntegrableOn (fun y : Euc n ↦
      hyperbolicGreenKernel n x y / (1 - ‖y‖ ^ 2) ^ (n - 1)) (ball 0 1) := by
    let C₀ : ℝ := (2 ^ (n - 1) / ((n : ℝ) - 2)) * ((1 - ‖x‖ ^ 2) / (1 - ‖x‖) ^ 2)
    have hpull_int : IntegrableOn (fun z : Euc n ↦ ((1 - ‖z‖ ^ 2) ^ n)⁻¹ *
        ((1 - ‖mobiusMap x z‖ ^ 2) * hyperbolicGreenProfileUnit n ‖z‖)) (ball 0 1) := by
      refine ((integrableOn_inv_norm_pow_ball (by omega) (n - 2) (by omega)).const_mul C₀).mono'
        ?_ ?_
      · rw [← Measure.restrict_congr_set (ball_diff_singleton_ae_eq (by omega) 0)]
        refine ((((continuousOn_const.sub (continuousOn_id.norm.pow 2)).pow n).inv₀ fun z hz ↦
          pow_ne_zero n (by dsimp; nlinarith [mem_ball_zero_iff.mp hz.1, norm_nonneg z])).mul
          ((continuousOn_const.sub (((continuousOn_mobiusMap_closedBall hx).mono
            (sdiff_subset.trans ball_subset_closedBall)).norm.pow 2)).mul fun z hz ↦ by
              change ContinuousWithinAt (fun w : Euc n ↦ hyperbolicGreenProfileUnit n ‖w‖) _ z
              simp_rw [hyperbolicGreenProfileUnit_apply]
              exact ((hasDerivAt_hyperbolicGreenProfile (n := n)
                (norm_pos_iff.mpr (by simpa using hz.2)) one_pos).continuousAt.comp
                continuous_norm.continuousAt).continuousWithinAt)).aestronglyMeasurable
          (measurableSet_ball.diff (measurableSet_singleton 0))
      · rw [← Measure.restrict_congr_set (ball_diff_singleton_ae_eq (by omega) 0)]
        filter_upwards [ae_restrict_mem
          (measurableSet_ball.diff (measurableSet_singleton 0))] with z hz
        have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz.1
        have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr (by simpa using hz.2)
        have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
        have hg_nn := hyperbolicGreenProfileUnit_nonneg (n := n) hz0 hz'.le
        have h1m_bd : 1 - ‖mobiusMap x z‖ ^ 2 ≤
            ((1 - ‖x‖ ^ 2) / (1 - ‖x‖) ^ 2) * (1 - ‖z‖ ^ 2) := by
          rw [one_sub_norm_sq_mobiusMap (mobiusBracketSq_pos_of_lt_of_le hx' hz'.le).ne',
            div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_left (mul_nonneg h1x2.le h1z.le)
            (sq_pos_of_pos (sub_pos.mpr hx')) (one_sub_norm_sq_le_mobiusBracketSq hx' hz')
        rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg h1z.le _))
          (mul_nonneg (by nlinarith [norm_mobiusMap_lt_one hx' hz', norm_nonneg (mobiusMap x z)])
            hg_nn))]
        refine (mul_le_mul_of_nonneg_left (mul_le_mul h1m_bd
          (hyperbolicGreenProfileUnit_le_global hn hz0 hz'.le) hg_nn (by positivity))
          (inv_nonneg.mpr (pow_nonneg h1z.le _))).trans_eq ?_
        dsimp [C₀]; rw [pow_succ_sub_one (by omega : 1 ≤ n)]
        field_simp [h1z.ne', (pow_pos hz0 (n - 2)).ne']
    refine ((integrableOn_ball_hyperbolic_comp_mobiusMap_smul_iff hx
      (f := fun y ↦ (1 - ‖y‖ ^ 2) * hyperbolicGreenKernel n x y)).mp
      (hpull_int.congr_fun (fun z hz ↦ by
        have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz; dsimp only
        rw [smul_eq_mul, hyperbolicGreenKernel_eq_profile_mobiusMap_left
          (mobiusBracketSq_pos_of_lt_of_le hx' (norm_mobiusMap_lt_one hx' hz').le).ne',
          mobiusMap_involutive hx' hz'.le]) measurableSet_ball)).congr_fun (fun y hy ↦ by
        have h1y : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hy, norm_nonneg y]
        dsimp only; rw [smul_eq_mul, pow_succ_sub_one (by omega : 1 ≤ n)]; field_simp [h1y.ne'])
        measurableSet_ball
  refine (hscalar.const_mul (max M 0)).mono' ((by
    rw [← Measure.restrict_congr_set (ball_diff_singleton_ae_eq (by omega) x)]
    refine (ContinuousOn.div (fun y hy ↦ ?_)
      ((continuousOn_const.sub (continuousOn_id.norm.pow 2)).pow n) fun y hy ↦ pow_ne_zero n
        (by dsimp; nlinarith [mem_ball_zero_iff.mp hy.1, norm_nonneg y])).aestronglyMeasurable
      (measurableSet_ball.diff (measurableSet_singleton x))
    have hBpos := mobiusBracket_pos_of_lt_of_le hx' (mem_ball_zero_iff.mp hy.1).le
    change ContinuousWithinAt (fun w : Euc n ↦ hyperbolicGreenKernel n x w) _ y
    simp_rw [hyperbolicGreenKernel_apply, hyperbolicGreenProfileUnit_apply]
    exact (ContinuousAt.comp (f := fun w : Euc n ↦ ‖x - w‖ / mobiusBracket x w)
      (hasDerivAt_hyperbolicGreenProfile (n := n)
        (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hy.2 h.symm)) hBpos)
        one_pos).continuousAt
      ((continuous_const.sub continuous_id).norm.continuousAt.div
        (continuous_mobiusBracket_left x).continuousAt hBpos.ne')).continuousWithinAt :
    AEStronglyMeasurable (fun y : Euc n ↦ hyperbolicGreenKernel n x y / (1 - ‖y‖ ^ 2) ^ n)
      (volume.restrict (ball 0 1))).smul hψ_meas) ?_
  rw [← Measure.restrict_congr_set (ball_diff_singleton_ae_eq (by omega) x)]
  filter_upwards [ae_restrict_mem (measurableSet_ball.diff (measurableSet_singleton x))] with y hy
  have hy' : ‖y‖ < 1 := mem_ball_zero_iff.mp hy.1
  have h1y : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have hGnn : 0 ≤ hyperbolicGreenKernel n x y := by
    rw [hyperbolicGreenKernel_apply]
    refine hyperbolicGreenProfileUnit_nonneg (div_pos
      (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hy.2 h.symm))
      (mobiusBracket_pos_of_lt_of_le hx' hy'.le)) ?_
    rw [norm_sub_rev, ← norm_mobiusMap (mobiusBracketSq_pos_of_lt_of_le hx' hy'.le).ne']
    exact (norm_mobiusMap_lt_one hx' hy').le
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg hGnn (pow_nonneg h1y.le _))]
  refine (mul_le_mul_of_nonneg_left
    ((hψ_bd y hy.1).trans (mul_le_mul_of_nonneg_right (le_max_left M 0) h1y.le))
    (div_nonneg hGnn (pow_nonneg h1y.le _))).trans_eq ?_
  rw [pow_succ_sub_one (by omega : 1 ≤ n)]; field_simp [h1y.ne']

private lemma hasDerivAt_hyperbolicGreenKernel_segment {n : ℕ} (hn : 2 ≤ n)
    {x₁ x₂ y : Euc n} (hx₁ : x₁ ∈ ball (0 : Euc n) 1) (hx₂ : x₂ ∈ ball (0 : Euc n) 1)
    (hy : y ∈ ball (0 : Euc n) 1)
    (havoid : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • x₁ + t • x₂ ≠ y) :
    |hyperbolicGreenKernel n x₂ y - hyperbolicGreenKernel n x₁ y| ≤
      ‖x₂ - x₁‖ * (1 - ‖y‖ ^ 2) ^ (n - 1) *
        ∫ t in (0 : ℝ)..1, greenGradKernel n ((1 - t) • x₁ + t • x₂) y := by
  let γ : ℝ → Euc n := fun t ↦ (1 - t) • x₁ + t • x₂
  have hy' : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
  have hγ_c : Continuous γ := by dsimp [γ]; fun_prop
  have hγ_ball : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball (0 : Euc n) 1 := fun t ht ↦
    (convex_ball (0 : Euc n) 1) hx₁ hx₂ (sub_nonneg.mpr ht.2) ht.1 (by ring)
  let w : ℝ → Euc n := fun t ↦ mobiusMap y (γ t)
  let w' : ℝ → Euc n := fun t ↦ fderiv ℝ (mobiusMap y) (γ t) (x₂ - x₁)
  let D : ℝ → ℝ := fun t ↦
    -((1 - ‖w t‖ ^ 2) ^ (n - 2) / ‖w t‖ ^ (n - 1)) * (⟪w t, w' t⟫_ℝ / ‖w t‖)
  have hw_ne : ∀ t ∈ Icc (0 : ℝ) 1, w t ≠ 0 := fun t ht h0 ↦
    havoid t ht (injOn_closedBall_mobiusMap hy (ball_subset_closedBall (hγ_ball t ht))
      (ball_subset_closedBall hy) (by dsimp [w] at h0; rw [h0, mobiusMap_self]))
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ hyperbolicGreenKernel n (γ s) y) (D t) t := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    have hBpos := mobiusBracketSq_pos_of_lt_of_le hy' (mem_ball_zero_iff.mp (hγ_ball t ht)).le
    have hw_deriv : HasDerivAt w (w' t) t :=
      (((contDiffAt_mobiusMap (k := 1) hBpos.ne').differentiableAt
        one_ne_zero).hasFDerivAt).comp_hasDerivAt t
        (((((hasDerivAt_id t).const_sub 1).smul_const x₁).add
          ((hasDerivAt_id t).smul_const x₂)).congr_deriv (by simp [sub_eq_add_neg, add_comm]))
    have hwn : 0 < ‖w t‖ := norm_pos_iff.mpr (hw_ne t ht)
    have hnorm_deriv : HasDerivAt (fun s ↦ ‖w s‖) (⟪w t, w' t⟫_ℝ / ‖w t‖) t := by
      have hsq : HasDerivAt (fun s ↦ ‖w s‖ ^ 2) (2 * ⟪w t, w' t⟫_ℝ) t :=
        ((hasStrictFDerivAt_norm_sq (w t)).hasFDerivAt.comp_hasDerivAt t hw_deriv).congr_deriv
          (by simp [smul_apply, innerSL_apply_apply])
      rw [show (fun s ↦ ‖w s‖) = fun s ↦ Real.sqrt (‖w s‖ ^ 2) from
        funext fun s ↦ (Real.sqrt_sq (norm_nonneg _)).symm]
      refine ((Real.hasDerivAt_sqrt (sq_pos_of_pos hwn).ne').comp t hsq).congr_deriv ?_
      rw [Real.sqrt_sq hwn.le]; field_simp [hwn.ne']
    have hg_deriv : HasDerivAt (fun s ↦ hyperbolicGreenProfileUnit n ‖w s‖) (D t) t := by
      simp_rw [hyperbolicGreenProfileUnit_apply]
      exact (hasDerivAt_hyperbolicGreenProfile (n := n) hwn one_pos).comp t hnorm_deriv
    exact hg_deriv.congr_of_eventuallyEq (by
      filter_upwards [(isOpen_ne_fun
        ((contDiff_mobiusBracketSq (k := 0) y).continuous.comp hγ_c)
        continuous_const).mem_nhds hBpos.ne'] with s hs
      exact hyperbolicGreenKernel_eq_profile_mobiusMap hs)
  have hD_cont : ContinuousOn D (Icc (0 : ℝ) 1) := by
    have hw_c : ContinuousOn w (Icc (0 : ℝ) 1) :=
      ((continuousOn_mobiusMap_closedBall hy).mono ball_subset_closedBall).comp hγ_c.continuousOn
        hγ_ball
    have hw'_c : ContinuousOn w' (Icc (0 : ℝ) 1) :=
      (ContinuousLinearMap.apply ℝ (Euc n) (x₂ - x₁)).continuous.comp_continuousOn
        (((contDiffOn_mobiusMap_ball (k := 2) hy).continuousOn_fderiv_of_isOpen isOpen_ball
          (by norm_num)).comp hγ_c.continuousOn hγ_ball)
    exact ((((continuousOn_const.sub (hw_c.norm.pow 2)).pow _).div (hw_c.norm.pow _)
      fun t ht ↦ pow_ne_zero _ (norm_ne_zero_iff.mpr (hw_ne t ht))).neg).mul
      ((hw_c.inner hw'_c).div hw_c.norm fun t ht ↦ norm_ne_zero_iff.mpr (hw_ne t ht))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      (hD_cont.integrableOn_compact isCompact_Icc))
  rw [show γ 0 = x₁ by simp [γ], show γ 1 = x₂ by simp [γ]] at hftc
  rw [← hftc, ← Real.norm_eq_abs, ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
    (intervalIntegral.integral_mono_on zero_le_one
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
        (hD_cont.norm.integrableOn_compact isCompact_Icc))
      (((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
        ((continuousOn_greenGradKernel_segment hx₁ hx₂ hy havoid).integrableOn_compact
          isCompact_Icc)).const_mul _) fun t ht ↦ ?_)
  have hzt' : ‖γ t‖ < 1 := mem_ball_zero_iff.mp (hγ_ball t ht)
  have hwn : 0 < ‖w t‖ := norm_pos_iff.mpr (hw_ne t ht)
  have h1w : 0 < 1 - ‖w t‖ ^ 2 := by nlinarith [norm_mobiusMap_lt_one hy' hzt', norm_nonneg (w t)]
  have hBsq_pos := mobiusBracketSq_pos_of_lt_of_le hy' hzt'.le
  have hstep : ‖D t‖ ≤ ((1 - ‖w t‖ ^ 2) ^ (n - 2) / ‖w t‖ ^ (n - 1)) * ‖w' t‖ := by
    rw [Real.norm_eq_abs]; dsimp only [D]
    rw [abs_mul, abs_neg, abs_of_nonneg (div_nonneg (pow_nonneg h1w.le _) (pow_nonneg hwn.le _))]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (pow_nonneg h1w.le _) (pow_nonneg hwn.le _))
    rw [abs_div, abs_of_pos hwn, div_le_iff₀ hwn, mul_comm]; exact abs_real_inner_le_norm _ _
  refine hstep.trans_eq ?_
  have hdist_pos : 0 < ‖γ t - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (havoid t ht))
  have hBpos' : 0 < mobiusBracket (γ t) y := mobiusBracket_pos_of_lt_of_le hzt' hy'.le
  rw [show ‖w' t‖ = ((1 - ‖y‖ ^ 2) / mobiusBracketSq y (γ t)) * ‖x₂ - x₁‖ from
      norm_fderiv_mobiusMap_apply hy' hBsq_pos.ne' (x₂ - x₁),
    one_sub_norm_sq_mobiusMap hBsq_pos.ne', norm_mobiusMap hBsq_pos.ne',
    ← sq_mobiusBracket y (γ t), mobiusBracket_comm y (γ t)]
  change (((1 - ‖y‖ ^ 2) * (1 - ‖γ t‖ ^ 2) / mobiusBracket (γ t) y ^ 2) ^ (n - 2) /
      (‖γ t - y‖ / mobiusBracket (γ t) y) ^ (n - 1)) *
      ((1 - ‖y‖ ^ 2) / mobiusBracket (γ t) y ^ 2 * ‖x₂ - x₁‖) =
    ‖x₂ - x₁‖ * (1 - ‖y‖ ^ 2) ^ (n - 1) * greenGradKernel n (γ t) y
  dsimp only [greenGradKernel]
  rw [div_pow, mul_pow, div_pow, ← pow_mul]; field_simp [hBpos'.ne', hdist_pos.ne']
  rw [show (1 - ‖y‖ ^ 2) * (1 - ‖y‖ ^ 2) ^ (n - 2) = (1 - ‖y‖ ^ 2) ^ (n - 1) by
    rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]]
  have hpow_B : mobiusBracket (γ t) y ^ (2 * (n - 2)) * mobiusBracket (γ t) y ^ 2 =
      mobiusBracket (γ t) y ^ (n - 1) * mobiusBracket (γ t) y ^ (n - 1) := by
    rw [← pow_add, ← pow_add, show 2 * (n - 2) + 2 = (n - 1) + (n - 1) by omega]
  linear_combination
    -((1 - ‖γ t‖ ^ 2) ^ (n - 2) * ‖x₂ - x₁‖ * (1 - ‖y‖ ^ 2) ^ (n - 1)) * hpow_B

private lemma integral_Ioo_one_sub_log_one_sub :
    IntegrableOn (fun ρ : ℝ ↦ 1 - Real.log (1 - ρ)) (Ioo 0 1) ∧
      ∫ ρ in Ioo (0 : ℝ) 1, (1 - Real.log (1 - ρ)) = 2 := by
  have hint_log : IntervalIntegrable (fun ρ : ℝ ↦ Real.log (1 - ρ)) volume 0 1 := by
    simpa [sub_zero, sub_self] using
      (intervalIntegral.intervalIntegrable_log' (a := (0 : ℝ)) (b := 1)).comp_sub_left 1 |>.symm
  refine ⟨(integrableOn_Ioc_iff_integrableOn_Ioo).mp
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegrable_const.sub hint_log)), ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_sub intervalIntegrable_const hint_log,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
    intervalIntegral.integral_comp_sub_left Real.log 1, sub_zero, sub_self,
    integral_log_from_zero]
  simp; norm_num

private lemma integral_Ioo_bracketSphereIntegral_two_bound {n : ℕ} (hn : 3 ≤ n) :
    ∃ B > 0, ∀ x ∈ ball (0 : Euc n) 1,
      ∫ ρ in Ioo (0 : ℝ) 1, bracketSphereIntegral 2 x ρ ≤ B := by
  have hbound : ∀ {g : ℝ → ℝ} {x : Euc n}, ‖x‖ < 1 → IntegrableOn g (Ioo 0 1) →
      (∀ ρ ∈ Ioo (0 : ℝ) 1, bracketSphereIntegral 2 x ρ ≤ g ρ) →
      ∫ ρ in Ioo (0 : ℝ) 1, bracketSphereIntegral 2 x ρ ≤ ∫ ρ in Ioo (0 : ℝ) 1, g ρ := by
    intro g x hx hg hle
    have hcont : ContinuousOn (fun ρ : ℝ ↦ bracketSphereIntegral 2 x ρ) (Ioo 0 1) := by
      have hsub : ContinuousOn (fun z : Euc n ↦ (mobiusBracket x z) ^ (-(2 : ℝ)))
          (closedBall (0 : Euc n) 1) :=
        (continuous_mobiusBracket_left x).continuousOn.rpow_const fun z hz ↦
          Or.inl (mobiusBracket_pos_of_lt_of_le hx (mem_closedBall_zero_iff.mp hz)).ne'
      exact ((hsub.integral_toSphere_smul (μ := (volume : Measure (Euc n)))).mono
        Ioo_subset_Icc_self).congr fun _ _ ↦ by rw [bracketSphereIntegral_def]
    refine setIntegral_mono_on (hg.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_) hg
      measurableSet_Ioo hle
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
    rw [Real.norm_of_nonneg (show 0 ≤ bracketSphereIntegral 2 x ρ by
      rw [bracketSphereIntegral_def]
      exact integral_nonneg fun _ ↦ Real.rpow_nonneg (mobiusBracket_nonneg _ _) _)]
    exact hle ρ hρ
  rcases eq_or_lt_of_le hn with rfl | hn4
  · obtain ⟨_, _, c₂, hc₂, _, hhi⟩ := bracketSphereIntegral_product_critical (n := 3) (by omega)
    obtain ⟨hlog_int, hlog_val⟩ := integral_Ioo_one_sub_log_one_sub
    refine ⟨2 * c₂, by positivity, fun x hx ↦ ?_⟩
    have hx' : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    refine (hbound hx' (hlog_int.const_mul c₂) fun ρ hρ ↦ ?_).trans_eq
      (by rw [integral_const_mul, hlog_val]; ring)
    rw [show (2 : ℝ) = ((3 : ℕ) : ℝ) - 1 by norm_num]
    exact (hhi x ρ hρ.1.le (by nlinarith [norm_nonneg x, hx', hρ.1, hρ.2])).trans
      (mul_le_mul_of_nonneg_left (by
        linarith [Real.log_le_log (sub_pos.mpr hρ.2)
          (show 1 - ρ ≤ 1 - ‖x‖ * ρ by nlinarith [norm_nonneg x, hx', hρ.1])]) hc₂.le)
  · obtain ⟨_, _, c₂, hc₂, hsub⟩ := bracketSphereIntegral_product_subcritical (n := n) (by omega)
      (s := 2) (by have : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn4; linarith)
    refine ⟨c₂, hc₂, fun x hx ↦ ?_⟩
    have hx' : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    refine (hbound hx' (integrableOn_const (C := c₂) measure_Ioo_lt_top.ne) fun ρ hρ ↦
      (hsub x ρ hρ.1.le (by nlinarith [norm_nonneg x, hx', hρ.1, hρ.2])).2).trans_eq ?_
    rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one,
      ENNReal.toReal_one, smul_eq_mul, one_mul]

private lemma lintegral_greenGradKernel_uniform_bound {n : ℕ} (hn : 3 ≤ n) :
    ∃ B > 0, ∀ x ∈ ball (0 : Euc n) 1,
      ∫⁻ y in ball (0 : Euc n) 1, ENNReal.ofReal (greenGradKernel n x y) ≤ ENNReal.ofReal B := by
  have : Nontrivial (Euc n) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨B, hB, hB_bd⟩ := integral_Ioo_bracketSphereIntegral_two_bound (n := n) hn
  refine ⟨B, hB, fun x hx ↦ ?_⟩
  have hx' : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have h1x2 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  let h : Euc n → ℝ := fun z ↦ (‖z‖ ^ (n - 1) * mobiusBracket x z ^ 2)⁻¹
  have hh_int : IntegrableOn h (ball (0 : Euc n) 1) := by
    refine ((integrableOn_inv_norm_pow_ball (by omega) (n - 1) le_rfl).const_mul
      ((1 - ‖x‖) ^ 2)⁻¹).mono' ?_ ?_
    · rw [← Measure.restrict_congr_set (ball_diff_singleton_ae_eq (by omega) 0)]
      have hden_c : ContinuousOn (fun z : Euc n ↦ ‖z‖ ^ (n - 1) * mobiusBracket x z ^ 2)
          (ball (0 : Euc n) 1 \ {0}) :=
        (continuousOn_id.norm.pow _).mul ((continuous_mobiusBracket_left x).continuousOn.pow 2)
      exact (hden_c.inv₀ fun z hz ↦ mul_ne_zero
        (pow_ne_zero _ (norm_ne_zero_iff.mpr (by simpa using hz.2)))
        (pow_ne_zero 2 (mobiusBracket_pos_of_lt_of_le hx'
          (mem_ball_zero_iff.mp hz.1).le).ne')).aestronglyMeasurable
        (measurableSet_ball.diff (measurableSet_singleton 0))
    · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (mul_nonneg (pow_nonneg (norm_nonneg _) _)
        (sq_nonneg _))), mul_inv, mul_comm, sq_mobiusBracket]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (sq_pos_of_pos (sub_pos.mpr hx'))
        (one_sub_norm_sq_le_mobiusBracketSq hx' (mem_ball_zero_iff.mp hz)))
        (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _))
  have hpull_eq : ∀ z ∈ ball (0 : Euc n) 1,
      ((1 - ‖x‖ ^ 2) / mobiusBracketSq x z) ^ n * greenGradKernel n x (mobiusMap x z) = h z := by
    intro z hz
    have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hBsq_pos := mobiusBracketSq_pos_of_lt_of_le hx' hz'.le
    have hB_pos := mobiusBracket_pos_of_lt_of_le hx' hz'.le
    dsimp [greenGradKernel, h]
    rw [show ‖x - mobiusMap x z‖ = (1 - ‖x‖ ^ 2) * ‖z‖ / mobiusBracket x z by
        simpa using norm_sub_mobiusMap (a := x) (x := 0) (y := z) hx'.le (by simp) hBsq_pos.ne',
      mobiusBracket_mobiusMap hx'.le hBsq_pos.ne', ← sq_mobiusBracket x z]
    by_cases hz0 : z = 0
    · subst hz0; simp [zero_pow (show n - 1 ≠ 0 by omega)]
    · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      rw [div_pow, div_pow, mul_pow, div_pow, ← pow_mul]
      field_simp [h1x2.ne', hB_pos.ne', hzn.ne']
      rw [← pow_add, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add,
        show n + (n - 2) = (n - 1) * 2 by omega, show (n - 1) * 2 + 2 = 2 * n by omega]; ring
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_ball_comp_mobiusMap_iff hx).mp
      (hh_int.congr_fun (fun z hz ↦ (hpull_eq z hz).symm) measurableSet_ball))
    (ae_of_all _ fun _ ↦ greenGradKernel_nonneg hx'.le)]
  refine ENNReal.ofReal_le_ofReal ((le_of_eq ?_).trans (hB_bd x hx))
  rw [setIntegral_ball_comp_mobiusMap hx, setIntegral_congr_fun measurableSet_ball hpull_eq,
    TauCeti.setIntegral_ball_zero_eq_integral_Ioo hh_int, finrank_euclideanSpace_fin]
  refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_
  rw [smul_eq_mul, ← integral_const_mul, bracketSphereIntegral_def]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp [h]
  rw [norm_smul, Real.norm_of_nonneg hρ.1.le, norm_eq_of_mem_sphere ξ, mul_one, mul_inv,
    ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hρ.1.ne'), one_mul,
    Real.rpow_neg (mobiusBracket_nonneg _ _), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]

private lemma ae_avoids_line_ball {n : ℕ} (hn : 3 ≤ n) (x₁ x₂ : Euc n) :
    ∀ᵐ y ∂(volume.restrict (ball (0 : Euc n) 1)),
      ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • x₁ + t • x₂ ≠ y := by
  let S : AffineSubspace ℝ (Euc n) := AffineSubspace.mk' x₁ (Submodule.span ℝ {x₂ - x₁})
  have hne_top : S ≠ ⊤ := fun htop ↦ by
    have hfr := congrArg (fun M : Submodule ℝ (Euc n) ↦ Module.finrank ℝ M)
      (by rw [htop, AffineSubspace.direction_top] : S.direction = ⊤)
    rw [AffineSubspace.direction_mk', finrank_top, finrank_euclideanSpace_fin] at hfr
    have hle : Module.finrank ℝ (Submodule.span ℝ ({x₂ - x₁} : Set (Euc n))) ≤ 1 := by
      by_cases h0 : x₂ - x₁ = 0
      · rw [h0, Submodule.span_zero_singleton, finrank_bot]; exact zero_le_one
      · rw [finrank_span_singleton h0]
    omega
  have hnot : ∀ᵐ y ∂(volume : Measure (Euc n)), y ∉ (S : Set (Euc n)) := by
    rw [ae_iff]; simpa using Measure.addHaar_affineSubspace volume S hne_top
  filter_upwards [ae_restrict_of_ae hnot] with y hy t _ hEq
  apply hy; change y ∈ AffineSubspace.mk' x₁ (Submodule.span ℝ {x₂ - x₁})
  rw [← hEq, AffineSubspace.mem_mk',
    show ((1 - t) • x₁ + t • x₂) -ᵥ x₁ = t • (x₂ - x₁) by rw [vsub_eq_sub]; module]
  exact Submodule.smul_mem _ t (Submodule.subset_span (mem_singleton _))

/-- **Global Lipschitz Continuity of the Hyperbolic Green Potential (Part (B))**: for $n \ge 3$,
if $\psi : \mathbb{B}^n \to \mathbb{R}^m$ is measurable and satisfies
$\|\psi(x)\| \le M(1 - \|x\|^2)$ on $\mathbb{B}^n$, then its hyperbolic Green potential
$G_h[\psi]$ is globally $(C \cdot M)$-Lipschitz on $\mathbb{B}^n$ with a constant $C > 0$
depending only on $n$. -/
theorem hyperbolicVecGreenIntegral_lipschitz_of_bound {n m : ℕ} (hn : 3 ≤ n) :
    ∃ C > 0, ∀ {M : ℝ}, 0 ≤ M →
      ∀ {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)},
      AEStronglyMeasurable ψ (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖ψ x‖ ≤ M * (1 - ‖x‖ ^ 2)) →
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          ‖hyperbolicVecGreenIntegral n m ψ x - hyperbolicVecGreenIntegral n m ψ y‖ ≤
            (C * M) * ‖x - y‖ := by
  obtain ⟨B, hB, hB_bd⟩ := lintegral_greenGradKernel_uniform_bound (n := n) hn
  have hω : 0 < TauCeti.roundSphereVolume (n - 1) := TauCeti.roundSphereVolume_pos (n - 1)
  refine ⟨B / TauCeti.roundSphereVolume (n - 1), div_pos hB hω,
    fun {M} hM {ψ} hψ_meas hψ_bd x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  rw [norm_sub_rev (hyperbolicVecGreenIntegral n m ψ x₁), norm_sub_rev x₁]
  have hint1 := integrableOn_green_integrand_of_bound hn hψ_meas hψ_bd hx₁
  have hint2 := integrableOn_green_integrand_of_bound hn hψ_meas hψ_bd hx₂
  rw [hyperbolicVecGreenIntegral_apply, hyperbolicVecGreenIntegral_apply, ← smul_sub,
    ← integral_sub hint2 hint1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hω.le)]
  let γ : ℝ → Euc n := fun t ↦ (1 - t) • x₁ + t • x₂
  have hγ_cont : Continuous γ := by dsimp [γ]; fun_prop
  have hγ_ball : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball (0 : Euc n) 1 := fun t ht ↦
    (convex_ball (0 : Euc n) 1) hx₁ hx₂ (sub_nonneg.mpr ht.2) ht.1 (by ring)
  let diffInt : Euc n → Euc m := fun y ↦
    (hyperbolicGreenKernel n x₂ y / (1 - ‖y‖ ^ 2) ^ n) • ψ y -
      (hyperbolicGreenKernel n x₁ y / (1 - ‖y‖ ^ 2) ^ n) • ψ y
  have hlint_bound :
      ∫⁻ y in ball (0 : Euc n) 1, ENNReal.ofReal ‖diffInt y‖ ≤
        ENNReal.ofReal (M * ‖x₂ - x₁‖) * ENNReal.ofReal B := by
    have hae_le : ∀ᵐ y ∂(volume.restrict (ball (0 : Euc n) 1)),
        ENNReal.ofReal ‖diffInt y‖ ≤ ENNReal.ofReal (M * ‖x₂ - x₁‖) *
            ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (greenGradKernel n (γ t) y) := by
      filter_upwards [ae_restrict_mem measurableSet_ball,
        ae_avoids_line_ball hn x₁ x₂] with y hy havoid
      have h1y : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hy, norm_nonneg y]
      rw [← ofReal_integral_eq_lintegral_ofReal
          (((continuousOn_greenGradKernel_segment hx₁ hx₂ hy havoid).integrableOn_compact
            isCompact_Icc).mono_set Ioc_subset_Icc_self)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ greenGradKernel_nonneg
            (mem_ball_zero_iff.mp (hγ_ball t (Ioc_subset_Icc_self ht))).le),
        ← ENNReal.ofReal_mul (mul_nonneg hM (norm_nonneg _))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show diffInt y = ((hyperbolicGreenKernel n x₂ y - hyperbolicGreenKernel n x₁ y) /
          (1 - ‖y‖ ^ 2) ^ n) • ψ y by dsimp [diffInt]; rw [← sub_smul, sub_div],
        norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos h1y n)]
      refine (mul_le_mul (div_le_div_of_nonneg_right
          (hasDerivAt_hyperbolicGreenKernel_segment (by omega) hx₁ hx₂ hy havoid)
          (pow_nonneg h1y.le _)) (hψ_bd y hy) (norm_nonneg _)
        (div_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg h1y.le _))
          (intervalIntegral.integral_nonneg zero_le_one fun t ht ↦
            greenGradKernel_nonneg (mem_ball_zero_iff.mp (hγ_ball t ht)).le))
          (pow_nonneg h1y.le _))).trans_eq ?_
      rw [intervalIntegral.integral_of_le zero_le_one, pow_succ_sub_one (by omega : 1 ≤ n)]
      field_simp [h1y.ne']
    refine ((lintegral_mono_ae hae_le).trans_eq (lintegral_const_mul _
      (measurable_greenGradKernel_comp γ hγ_cont).lintegral_prod_left')).trans ?_
    rw [← lintegral_lintegral_swap (measurable_greenGradKernel_comp γ hγ_cont).aemeasurable]
    refine (mul_le_mul' le_rfl (lintegral_mono_ae ?_)).trans_eq (by
      rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one])
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hB_bd (γ t) (hγ_ball t (Ioc_subset_Icc_self ht))
  have hint_norm : ∫ y in ball (0 : Euc n) 1, ‖diffInt y‖ ≤ B * M * ‖x₂ - x₁‖ := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y ↦ norm_nonneg (diffInt y))
      (hint2.sub hint1).norm.aestronglyMeasurable]
    have hto := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hlint_bound
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hM (norm_nonneg _)),
      ENNReal.toReal_ofReal hB.le] at hto; linarith
  exact (mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans hint_norm)
    (inv_nonneg.mpr hω.le)).trans_eq (by ring)

end GreenLipschitz

/-! ### Part (C): Theorem `\ref{ChenRasThm}` and Non-Vacuity Witness -/

section ChenRasTheorem

private lemma integrableOn_weighted_of_bound {n m : ℕ} (hn : 1 ≤ n) {M : ℝ}
    {ψ : Euc n → Euc m} (hψ_cont : ContinuousOn ψ (ball 0 1))
    (hψ_bd : ∀ z ∈ ball (0 : Euc n) 1, ‖ψ z‖ ≤ M * (1 - ‖z‖ ^ 2)) :
    IntegrableOn (fun z : Euc n ↦
      (1 - ‖z‖ ^ 2) ^ (n - 1) * ‖ψ z‖ / (1 - ‖z‖ ^ 2) ^ n) (ball 0 1) := by
  refine (integrableOn_const (C := M) measure_ball_lt_top.ne).mono'
    ((((continuousOn_const.sub (continuousOn_id.norm.pow 2)).pow (n - 1)).mul hψ_cont.norm
      |>.div ((continuousOn_const.sub (continuousOn_id.norm.pow 2)).pow n)
      fun z hz ↦ pow_ne_zero n (by dsimp; nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]))
      |>.aestronglyMeasurable measurableSet_ball) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (pow_nonneg h1z.le _) (norm_nonneg _))
    (pow_nonneg h1z.le _))]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hψ_bd z hz)
    (pow_nonneg h1z.le _)) (pow_nonneg h1z.le _)).trans_eq ?_
  rw [pow_succ_sub_one hn]; field_simp [h1z.ne']

/-- **Global Lipschitz Continuity for Hyperbolic Dirichlet Potentials** (general target dimension
$m$): for $n \ge 3$ and $L, M \ge 0$, there exists $N = N(n, L, M) \ge 0$ such that every
$u \in C^2(\mathbb{B}^n, \mathbb{R}^m) \cap C(\overline{\mathbb{B}^n}, \mathbb{R}^m)$ of the form
$u = P_h[\phi] - G_h[\psi]$ on $\mathbb{B}^n$, with $L$-Lipschitz $\phi$ on $\mathbb{S}^{n - 1}$
and measurable $\psi$ satisfying $\|\psi(x)\| \le M(1 - \|x\|^2)$, is $N$-Lipschitz on
$\mathbb{B}^n$. -/
theorem hyperbolic_dirichlet_lipschitz {n m : ℕ} (hn : 3 ≤ n) {L M : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M) :
    ∃ N ≥ 0, ∀ (u φ ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)),
      ContDiffOn ℝ 2 u (ball (0 : EuclideanSpace ℝ (Fin n)) 1) →
      ContinuousOn u (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        u x = hyperbolicVecPoissonIntegral n m φ x - hyperbolicVecGreenIntegral n m ψ x) →
      (∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ∀ η ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ‖φ ξ - φ η‖ ≤ L * ‖ξ - η‖) →
      AEStronglyMeasurable ψ (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖ψ x‖ ≤ M * (1 - ‖x‖ ^ 2)) →
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖u x - u y‖ ≤ N * ‖x - y‖ := by
  obtain ⟨C₁, hC₁, hP⟩ := hyperbolicVecPoissonIntegral_lipschitz_of_lipschitz (n := n) (m := m) hn
  obtain ⟨C₂, hC₂, hG⟩ := hyperbolicVecGreenIntegral_lipschitz_of_bound (n := n) (m := m) hn
  refine ⟨C₁ * L + C₂ * M, by positivity, fun u φ ψ _ _ hrep hφ hψ_meas hψ_bd x hx y hy ↦ ?_⟩
  rw [hrep x hx, hrep y hy,
    show hyperbolicVecPoissonIntegral n m φ x - hyperbolicVecGreenIntegral n m ψ x -
        (hyperbolicVecPoissonIntegral n m φ y - hyperbolicVecGreenIntegral n m ψ y) =
      (hyperbolicVecPoissonIntegral n m φ x - hyperbolicVecPoissonIntegral n m φ y) -
        (hyperbolicVecGreenIntegral n m ψ x - hyperbolicVecGreenIntegral n m ψ y) by abel]
  exact ((norm_sub_le _ _).trans (add_le_add (hP hL hφ x hx y hy)
    (hG hM hψ_meas hψ_bd x hx y hy))).trans_eq (by ring)

/-- **Global Lipschitz Continuity for Hyperbolic Dirichlet Potentials** (self-map case $m = n$):
global Lipschitz regularity with constant $N = N(n, L, M)$ for
$u \in C^2(\mathbb{B}^n, \mathbb{R}^n) \cap C(\overline{\mathbb{B}^n}, \mathbb{R}^n)$
represented as $u = P_h[\phi] - G_h[\psi]$. -/
theorem hyperbolic_dirichlet_lipschitz_self {n : ℕ} (hn : 3 ≤ n) {L M : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M) :
    ∃ N ≥ 0, ∀ (u φ ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      ContDiffOn ℝ 2 u (ball (0 : EuclideanSpace ℝ (Fin n)) 1) →
      ContinuousOn u (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        u x = hyperbolicVecPoissonIntegral n n φ x - hyperbolicVecGreenIntegral n n ψ x) →
      (∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ∀ η ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ‖φ ξ - φ η‖ ≤ L * ‖ξ - η‖) →
      AEStronglyMeasurable ψ (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖ψ x‖ ≤ M * (1 - ‖x‖ ^ 2)) →
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖u x - u y‖ ≤ N * ‖x - y‖ :=
  hyperbolic_dirichlet_lipschitz hn hL hM

/-- **Direct PDE Lipschitz Regularity Corollary**: for $n \ge 3$ and $L, M \ge 0$, there exists
$N = N(n, L, M) \ge 0$ such that every
$u \in C^2(\mathbb{B}^n, \mathbb{R}^m) \cap C(\overline{\mathbb{B}^n}, \mathbb{R}^m)$ with
$L$-Lipschitz boundary trace $u|_{\mathbb{S}^{n - 1}} = \phi$ and
$\|\Delta_h u(x)\| \le M(1 - \|x\|^2)$ on $\mathbb{B}^n$ is globally $N$-Lipschitz. -/
theorem hyperbolic_poisson_eq_lipschitz {n m : ℕ} (hn : 3 ≤ n) {L M : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M) :
    ∃ N ≥ 0, ∀ (u φ ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)),
      ContDiffOn ℝ 2 u (ball (0 : EuclideanSpace ℝ (Fin n)) 1) →
      ContinuousOn u (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) →
      (∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u ζ = φ ζ) →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, hyperbolicVecLaplacian u x = ψ x) →
      (∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ∀ η ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ‖φ ξ - φ η‖ ≤ L * ‖ξ - η‖) →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖ψ x‖ ≤ M * (1 - ‖x‖ ^ 2)) →
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖u x - u y‖ ≤ N * ‖x - y‖ := by
  obtain ⟨N, hN, hlip⟩ := hyperbolic_dirichlet_lipschitz (n := n) (m := m) hn hL hM
  refine ⟨N, hN, fun u φ ψ hu_c2 hu_cont hbdy hpde hφ hψ_bd x hx y hy ↦ ?_⟩
  have hψ_cont : ContinuousOn ψ (ball (0 : Euc n) 1) := by
    refine (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp_continuousOn
      (continuousOn_pi.mpr fun i ↦ ?_)
    let πᵢ : Euc m →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv (Fin m) ℝ).toContinuousLinearMap
    refine (((continuousOn_const (c := (1 : ℝ)).sub (continuousOn_id.norm.pow 2)).mul
      (continuousOn_tAlphaOp ((n : ℝ) - 2) (πᵢ.contDiff.comp_contDiffOn hu_c2)
        isOpen_ball)).congr fun z hz ↦ ?_)
    rw [← hpde z hz, hyperbolicVecLaplacian_apply, hyperbolicLaplacian_eq_mul_tAlphaOp]; rfl
  have hψ_int := integrableOn_weighted_of_bound (by omega) hψ_cont hψ_bd
  exact hlip u φ ψ hu_c2 hu_cont
    (fun z hz ↦ hyperbolic_dirichlet_representation hn hu_c2 hu_cont hbdy hpde hψ_int hz)
    hφ (hψ_cont.aestronglyMeasurable measurableSet_ball) hψ_bd x hx y hy

/-- Non-degenerate inhabitation witness for `hyperbolic_dirichlet_lipschitz`: on $\mathbb{B}^3$,
the identity map $u(x) = x$ with boundary trace $\phi(\zeta) = \zeta$ ($1$-Lipschitz) and
non-zero hyperbolic Laplacian $\psi(x) = 2(1 - \|x\|^2)x$ ($\|\psi(x)\| \le 2(1 - \|x\|^2)$)
jointly satisfies all hypotheses of the global Lipschitz theorem. -/
theorem hyperbolic_dirichlet_lipschitz_witness :
    ∃ (u φ ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      ContDiffOn ℝ 2 u (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      ContinuousOn u (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
        u x = hyperbolicVecPoissonIntegral 3 3 φ x - hyperbolicVecGreenIntegral 3 3 ψ x) ∧
      (∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∀ η ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ‖φ ξ - φ η‖ ≤ (1 : ℝ) * ‖ξ - η‖) ∧
      AEStronglyMeasurable ψ (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1, ‖ψ x‖ ≤ (2 : ℝ) * (1 - ‖x‖ ^ 2)) ∧
      (∃ x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∃ y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1, u x ≠ u y) ∧
      (∃ x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1, ψ x ≠ 0) := by
  let u : Euc 3 → Euc 3 := id
  let ψ : Euc 3 → Euc 3 := fun x ↦ (2 * (1 - ‖x‖ ^ 2)) • x
  have hψ_cont : Continuous ψ :=
    (continuous_const.mul (continuous_const.sub (continuous_norm.pow 2))).smul continuous_id
  have hpde : ∀ x ∈ ball (0 : Euc 3) 1, hyperbolicVecLaplacian u x = ψ x := fun x _ ↦ by
    rw [hyperbolicVecLaplacian_eq_of_contDiffAt contDiff_id.contDiffAt,
      TauCeti.laplacian_eq_traceL,
      show fderiv ℝ u = fun _ : Euc 3 ↦ ContinuousLinearMap.id ℝ (Euc 3) from
        funext fun _ ↦ fderiv_id,
      fderiv_const_apply, map_zero, smul_zero, zero_add, ContinuousLinearMap.id_apply]
    dsimp [ψ]; congr 1; norm_num
  have hψ_bd : ∀ x ∈ ball (0 : Euc 3) 1, ‖ψ x‖ ≤ (2 : ℝ) * (1 - ‖x‖ ^ 2) := fun x hx ↦ by
    have h1x : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hx, norm_nonneg x]
    dsimp [ψ]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    nlinarith [mem_ball_zero_iff.mp hx, norm_nonneg x]
  let p : Euc 3 := (1 / 2 : ℝ) • (unitLast 3 : Euc 3)
  have hp_norm : ‖p‖ = 1 / 2 := by
    dsimp [p]; rw [norm_smul, Real.norm_of_nonneg (by norm_num),
      mem_sphere_zero_iff_norm.mp (unitLast 3).2, mul_one]
  have hp_mem : p ∈ ball (0 : Euc 3) 1 := by rw [mem_ball_zero_iff, hp_norm]; norm_num
  have hp_ne : p ≠ 0 := by intro h; rw [h, norm_zero] at hp_norm; norm_num at hp_norm
  exact ⟨u, u, ψ, contDiff_id.contDiffOn, continuous_id.continuousOn,
    fun x hx ↦ hyperbolic_dirichlet_representation (by omega) contDiff_id.contDiffOn
      continuous_id.continuousOn (fun _ _ ↦ rfl) hpde
      (integrableOn_weighted_of_bound (n := 3) (by omega) hψ_cont.continuousOn hψ_bd) hx,
    fun ξ _ η _ ↦ by simp [u], hψ_cont.aestronglyMeasurable, hψ_bd,
    ⟨0, mem_ball_self zero_lt_one, p, hp_mem, hp_ne.symm⟩,
    ⟨p, hp_mem, smul_ne_zero (by rw [hp_norm]; norm_num) hp_ne⟩⟩

end ChenRasTheorem

end Papers.arxiv_2410_01271
