module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duc Trong Dang, Van Ha Hoang, Phuc Hung
   Thai, "Nonparametric density estimation for stationary processes under multiplicative
   measurement errors", arXiv:2403.13410, https://arxiv.org/abs/2403.13410. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_13410.ConvolutionAndMixing

import PaperLib.Analysis.MellinTransform.Convolution
import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import PaperLib.Statistics.Nonparametric.MinimaxLowerBound
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-!
# Minimax Lower Bound Model, Log-Cauchy Base Density, and Smooth Perturbations

This module constructs the i.i.d. stationary $\alpha$-mixing witness model and the local Hölder
hypothesis pair $f_0, f_1 \in \mathcal{F}_{x,r}(A, s)$ used to prove the minimax MSE lower bound
(Section 4.2, Theorem 4.3, `\label{th:lower-bounds-estimators}`) in
`Papers/arxiv-2403.13410/MinimaxLowerBound.lean`.

## Main declarations

- `Papers.«arxiv-2403.13410».IsAlphaMixingMultErrorProcess`: admissible stationary
  $\alpha$-mixing multiplicative measurement-error process $Y_j = X_j U_j$ with marginal densities
  $f_X$ and $g$.
- `Papers.«arxiv-2403.13410».iid_witness_of_densities`: construction of an admissible
  stationary $\alpha$-mixing product model from arbitrary marginal densities $f_X, g$.
- `Papers.«arxiv-2403.13410».cauchyLog`, `Papers.«arxiv-2403.13410».baseDensity`,
  `Papers.«arxiv-2403.13410».exists_baseDensity_props`, and
  `Papers.«arxiv-2403.13410».multConv_baseDensity_lower_bound`: log-Cauchy mixture base density
  $f_0 \in \mathcal{F}_{x,r}(A/2, s)$ and pointwise convolution lower bound on $f_0 * g$.
- `Papers.«arxiv-2403.13410».bumpPhi`, `Papers.«arxiv-2403.13410».phiZero`,
  `Papers.«arxiv-2403.13410».fourier_phiZero_eq_bumpPhi`,
  `Papers.«arxiv-2403.13410».perturbation`, and
  `Papers.«arxiv-2403.13410».exists_perturbation_amp_bound`: bandlimited smooth perturbation $\psi$
  preserving local Hölder regularity $f_0 + \psi \in \mathcal{F}_{x,r}(A, s)$.

## Source correspondence

- `main.tex` (`arXiv:2403.13410`): Section 4.2 (Theorem 4.3,
  `\label{th:lower-bounds-estimators}`, lines 303–314) and Section 5.4 (lines 802–810).

## Formalization notes

- None.
-/

public section

namespace Papers.arxiv_2403_13410

open MeasureTheory Complex Filter ProbabilityTheory InformationTheory
open PaperLib PaperLib.ProbabilityTheory
open scoped Topology ENNReal FourierTransform

/-! ### 1. Admissible Stationary Mixing Model and I.I.D. Witness Construction -/

section AdmissibleModel

/-- Admissible stationary $\alpha$-mixing multiplicative measurement-error process $Y_j = X_j U_j$
from model `(1.1)` with marginal densities `fX` and `g` on $(0, \infty)$. -/
@[expose] def IsAlphaMixingMultErrorProcess {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X U : ℕ → Ω → ℝ) (fX g : ℝ → ℝ) : Prop :=
  IsProbabilityMeasure P ∧
  (∀ j : ℕ, Measurable (X j)) ∧
  (∀ j : ℕ, Measurable (U j)) ∧
  IsStationaryProcess X P ∧
  IsStationaryProcess U P ∧
  IndepFun (fun ω j ↦ X j ω) (fun ω j ↦ U j ω) P ∧
  P.map (X 0) = (volume.restrict (Set.Ioi 0)).withDensity (fun t ↦ ENNReal.ofReal (fX t)) ∧
  P.map (U 0) = (volume.restrict (Set.Ioi 0)).withDensity (fun t ↦ ENNReal.ofReal (g t)) ∧
  Tendsto (natProcessAlphaMixing X P) atTop (𝓝 0) ∧
  Tendsto (natProcessAlphaMixing U P) atTop (𝓝 0) ∧
  Tendsto (natProcessAlphaMixing (fun j ω ↦ X j ω * U j ω) P) atTop (𝓝 0)

/-- Definitional equality for `IsAlphaMixingMultErrorProcess`. -/
lemma isAlphaMixingMultErrorProcess_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X U : ℕ → Ω → ℝ) (fX g : ℝ → ℝ) :
    IsAlphaMixingMultErrorProcess P X U fX g =
      (IsProbabilityMeasure P ∧
      (∀ j : ℕ, Measurable (X j)) ∧
      (∀ j : ℕ, Measurable (U j)) ∧
      IsStationaryProcess X P ∧
      IsStationaryProcess U P ∧
      IndepFun (fun ω j ↦ X j ω) (fun ω j ↦ U j ω) P ∧
      P.map (X 0) = (volume.restrict (Set.Ioi 0)).withDensity (fun t ↦ ENNReal.ofReal (fX t)) ∧
      P.map (U 0) = (volume.restrict (Set.Ioi 0)).withDensity (fun t ↦ ENNReal.ofReal (g t)) ∧
      Tendsto (natProcessAlphaMixing X P) atTop (𝓝 0) ∧
      Tendsto (natProcessAlphaMixing U P) atTop (𝓝 0) ∧
      Tendsto (natProcessAlphaMixing (fun j ω ↦ X j ω * U j ω) P) atTop (𝓝 0)) :=
  rfl

private lemma lintegral_Ioi_ofReal_eq_one {f : ℝ → ℝ}
    (hf_nn : ∀ y, 0 ≤ f y) (hf_one : (∫ y in Set.Ioi (0 : ℝ), f y) = 1) :
    (∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (f y)) = 1 := by
  have hf_int := integrableOn_Ioi_of_nonneg_of_integral_one hf_one
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int (.of_forall fun _ ↦ hf_nn _), hf_one,
    ENNReal.ofReal_one]

/-- A measurable nonnegative density on $(0, \infty)$ integrating to $1$ defines a probability
measure on `ℝ` via `withDensity`. -/
lemma isProbabilityMeasure_withDensity_Ioi {f : ℝ → ℝ}
    (hf_nn : ∀ y, 0 ≤ f y) (hf_one : (∫ y in Set.Ioi (0 : ℝ), f y) = 1) :
    IsProbabilityMeasure
      ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun y ↦ ENNReal.ofReal (f y)) :=
  ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact lintegral_Ioi_ofReal_eq_one hf_nn hf_one⟩

private lemma lintegral_Ioi_comp_mul_left_inv {c : ℝ} (hc : 0 < c) {h : ℝ → ℝ≥0∞}
    (hh : Measurable h) :
    (∫⁻ u in Set.Ioi (0 : ℝ), h (c * u)) =
      ENNReal.ofReal c⁻¹ * ∫⁻ y in Set.Ioi (0 : ℝ), h y := by
  have hmul : (fun u : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator (fun z ↦ h (c * z)) u) =
      fun u : ℝ ↦ ((Set.Ioi (0 : ℝ)).indicator h) (c * u) := by
    ext u
    by_cases hu : 0 < u
    · simp [hu, mul_pos hc hu]
    · simp [hu, show ¬ (0 < c * u) from fun hp ↦ hu (pos_of_mul_pos_right hp hc.le)]
  have hmap : (volume : Measure ℝ).map (fun u : ℝ ↦ c * u) =
      ENNReal.ofReal c⁻¹ • (volume : Measure ℝ) := by
    change (volume : Measure ℝ).map (c • ·) = _
    rw [Measure.map_addHaar_smul volume hc.ne', Module.finrank_self, pow_one,
      abs_of_pos (inv_pos.mpr hc)]
  have h1 := lintegral_map (μ := (volume : Measure ℝ)) (f := (Set.Ioi (0 : ℝ)).indicator h)
    (g := fun u : ℝ ↦ c * u) (hh.indicator measurableSet_Ioi) (measurable_const_mul c)
  rw [hmap, lintegral_smul_measure, smul_eq_mul] at h1
  rw [← lintegral_indicator measurableSet_Ioi, hmul, ← lintegral_indicator measurableSet_Ioi]
  exact h1.symm

private lemma map_mul_prod_withDensity_eq {fX g : ℝ → ℝ}
    (hfX_meas : Measurable fX) (hfX_nn : ∀ x, 0 ≤ fX x)
    (hfX_one : (∫ x in Set.Ioi (0 : ℝ), fX x) = 1)
    (hg_meas : Measurable g) (hg_nn : ∀ u, 0 ≤ g u)
    (hg_one : (∫ u in Set.Ioi (0 : ℝ), g u) = 1) :
    let μX := (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun x ↦ ENNReal.ofReal (fX x)
    let μU := (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun u ↦ ENNReal.ofReal (g u)
    let μY := (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun y ↦
      ENNReal.ofReal (multConv fX g y)
    (μX.prod μU).map (fun z : ℝ × ℝ ↦ z.1 * z.2) = μY := by
  intro μX μU μY
  have : IsProbabilityMeasure μX := isProbabilityMeasure_withDensity_Ioi hfX_nn hfX_one
  have : IsProbabilityMeasure μU := isProbabilityMeasure_withDensity_Ioi hg_nn hg_one
  let K : ℝ → ℝ → ℝ≥0∞ := fun x y ↦ ENNReal.ofReal (fX x * g (y / x) * x⁻¹)
  have hK_meas : Measurable (Function.uncurry K) :=
    ((hfX_meas.comp measurable_fst).mul
      (hg_meas.comp (measurable_snd.div measurable_fst))).mul measurable_fst.inv
      |>.ennreal_ofReal
  have h_inner_x : ∀ {x : ℝ}, 0 < x →
      (∫⁻ y in Set.Ioi (0 : ℝ), K x y) = ENNReal.ofReal (fX x) := fun {x} hx ↦ by
    have hsplit : Set.EqOn (K x)
        (fun y ↦ ENNReal.ofReal (fX x * x⁻¹) * ENNReal.ofReal (g (x⁻¹ * y)))
        (Set.Ioi 0) := fun y _ ↦ by
      dsimp only [K]
      rw [mul_assoc, mul_comm (g (y / x)) x⁻¹, ← mul_assoc,
        ENNReal.ofReal_mul (mul_nonneg (hfX_nn x) (inv_nonneg.mpr hx.le)), div_eq_inv_mul]
    rw [setLIntegral_congr_fun measurableSet_Ioi hsplit,
      lintegral_const_mul (f := fun y ↦ ENNReal.ofReal (g (x⁻¹ * y))) _
        (hg_meas.comp (measurable_const_mul x⁻¹)).ennreal_ofReal,
      lintegral_Ioi_comp_mul_left_inv (inv_pos.mpr hx) hg_meas.ennreal_ofReal, inv_inv,
      lintegral_Ioi_ofReal_eq_one hg_nn hg_one, mul_one,
      ← ENNReal.ofReal_mul (mul_nonneg (hfX_nn x) (inv_nonneg.mpr hx.le)),
      mul_assoc, inv_mul_cancel₀ hx.ne', mul_one]
  have h_tonelli : (∫⁻ y in Set.Ioi (0 : ℝ), ∫⁻ x in Set.Ioi (0 : ℝ), K x y) = 1 := by
    rw [← lintegral_lintegral_swap (μ := volume.restrict (Set.Ioi 0))
      (ν := volume.restrict (Set.Ioi 0)) hK_meas.aemeasurable,
      setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ h_inner_x hx,
      lintegral_Ioi_ofReal_eq_one hfX_nn hfX_one]
  have h_ae_conv : (fun y : ℝ ↦ ENNReal.ofReal (multConv fX g y)) =ᵐ[
      volume.restrict (Set.Ioi (0 : ℝ))] fun y : ℝ ↦ ∫⁻ x in Set.Ioi (0 : ℝ), K x y := by
    have h_lt := ae_lt_top (hK_meas.lintegral_prod_left') (h_tonelli ▸ ENNReal.one_ne_top)
    filter_upwards [h_lt, ae_restrict_mem measurableSet_Ioi] with y hy_lt _
    have h_nn : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))), 0 ≤ fX x * g (y / x) * x⁻¹ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact mul_nonneg (mul_nonneg (hfX_nn x) (hg_nn _)) (inv_nonneg.mpr hx.le)
    have h_int : IntegrableOn (fun x : ℝ ↦ fX x * g (y / x) * x⁻¹) (Set.Ioi (0 : ℝ)) :=
      ⟨(((hfX_meas.mul (hg_meas.comp (measurable_const.div measurable_id))).mul
          measurable_id.inv)).aestronglyMeasurable,
        by change (∫⁻ x in Set.Ioi (0 : ℝ), ‖fX x * g (y / x) * x⁻¹‖ₑ) < ∞
           rw [lintegral_congr_ae (h_nn.mono fun x hx ↦ Real.eNorm_eq_ofReal hx)]; exact hy_lt⟩
    rw [multConv_apply, ofReal_integral_eq_lintegral_ofReal h_int h_nn]
  refine Measure.ext fun S hS ↦ ?_
  have hm : Measurable fun z : ℝ × ℝ ↦ z.1 * z.2 := measurable_fst.mul measurable_snd
  rw [Measure.map_apply hm hS, Measure.prod_apply (hS.preimage hm),
    lintegral_withDensity_eq_lintegral_mul _ hfX_meas.ennreal_ofReal
      (measurable_measure_prodMk_left (hS.preimage hm))]
  have h_lhs : (∫⁻ a in Set.Ioi (0 : ℝ),
      ((fun x ↦ ENNReal.ofReal (fX x)) *
        fun x ↦ μU (Prod.mk x ⁻¹' ((fun z ↦ z.1 * z.2) ⁻¹' S))) a) =
      ∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ), S.indicator 1 y * K x y := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have h_pre : MeasurableSet ((fun u : ℝ ↦ x * u) ⁻¹' S) := measurable_const_mul x hS
    have h_eq_u :
        (fun u : ℝ ↦ ((fun v : ℝ ↦ x * v) ⁻¹' S).indicator (fun z ↦ ENNReal.ofReal (g z)) u) =
        fun u : ℝ ↦ (fun y : ℝ ↦ S.indicator 1 y * ENNReal.ofReal (g (y / x))) (x * u) := by
      ext u; by_cases hu : x * u ∈ S <;> simp [hu, mul_div_cancel_left₀ u (ne_of_gt hx)]
    have h_ind_g : Measurable fun y : ℝ ↦ S.indicator 1 y * ENNReal.ofReal (g (y / x)) :=
      (measurable_one.indicator hS).mul (hg_meas.comp (measurable_id.div_const x)).ennreal_ofReal
    change ENNReal.ofReal (fX x) * μU ((fun u : ℝ ↦ x * u) ⁻¹' S) = _
    rw [withDensity_apply _ h_pre, ← lintegral_indicator h_pre, h_eq_u,
      lintegral_Ioi_comp_mul_left_inv hx h_ind_g, ← mul_assoc,
      mul_comm (ENNReal.ofReal (fX x)) (ENNReal.ofReal x⁻¹), ← lintegral_const_mul _ h_ind_g]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    have hfx_inv : ENNReal.ofReal x⁻¹ * ENNReal.ofReal (fX x) = ENNReal.ofReal (fX x * x⁻¹) := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hx.le), mul_comm]
    dsimp only [K]
    rw [← mul_assoc, mul_comm (ENNReal.ofReal x⁻¹ * ENNReal.ofReal (fX x)) (S.indicator 1 y),
      mul_assoc, hfx_inv, ← ENNReal.ofReal_mul (mul_nonneg (hfX_nn x) (inv_nonneg.mpr hx.le)),
      mul_assoc, mul_comm x⁻¹ (g (y / x)), ← mul_assoc]
  rw [h_lhs, lintegral_lintegral_swap (μ := volume.restrict (Set.Ioi 0))
    (ν := volume.restrict (Set.Ioi 0))
    (((measurable_one.indicator hS).comp measurable_snd).mul hK_meas).aemeasurable,
    withDensity_apply _ hS, ← lintegral_indicator hS,
    show (fun y : ℝ ↦ ∫⁻ x in Set.Ioi (0 : ℝ), S.indicator 1 y * K x y) =
      fun y : ℝ ↦ S.indicator 1 y * ∫⁻ x in Set.Ioi (0 : ℝ), K x y from
      funext fun y ↦ lintegral_const_mul _ hK_meas.of_uncurry_right]
  refine lintegral_congr_ae (h_ae_conv.mono fun y hy ↦ ?_)
  by_cases hyS : y ∈ S
  · simp only [Set.indicator_of_mem hyS, Pi.one_apply, one_mul]
    exact hy.symm
  · simp [hyS]

/-- Construct an independent-coordinate stationary $\alpha$-mixing multiplicative measurement-error
witness process with marginal densities `fX` and `g` and $n$-sample product law
`multConv fX g`. -/
lemma iid_witness_of_densities {fX g : ℝ → ℝ}
    (hfX_meas : Measurable fX) (hfX_nn : ∀ x, 0 ≤ fX x)
    (hfX_one : (∫ x in Set.Ioi (0 : ℝ), fX x) = 1)
    (hg_meas : Measurable g) (hg_nn : ∀ u, 0 ≤ g u)
    (hg_one : (∫ u in Set.Ioi (0 : ℝ), g u) = 1) (n : ℕ) :
    let μX := (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun x ↦ ENNReal.ofReal (fX x)
    let μU := (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun u ↦ ENNReal.ofReal (g u)
    let μY := (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun y ↦
      ENNReal.ofReal (multConv fX g y)
    let P : Measure ((ℕ → ℝ) × (ℕ → ℝ)) :=
      (Measure.infinitePi fun _ : ℕ ↦ μX).prod (Measure.infinitePi fun _ : ℕ ↦ μU)
    let X : ℕ → (ℕ → ℝ) × (ℕ → ℝ) → ℝ := fun j ω ↦ ω.1 j
    let U : ℕ → (ℕ → ℝ) × (ℕ → ℝ) → ℝ := fun j ω ↦ ω.2 j
    IsAlphaMixingMultErrorProcess P X U fX g ∧
    (∀ k ≥ 1, natProcessAlphaMixing X P k = 0 ∧ natProcessAlphaMixing U P k = 0 ∧
      natProcessAlphaMixing (fun j ω ↦ X j ω * U j ω) P k = 0) ∧
    P.map (fun ω (i : Fin n) ↦ X i ω * U i ω) = Measure.pi (fun _ : Fin n ↦ μY) := by
  intro μX μU μY P X U
  have : IsProbabilityMeasure μX := isProbabilityMeasure_withDensity_Ioi hfX_nn hfX_one
  have : IsProbabilityMeasure μU := isProbabilityMeasure_withDensity_Ioi hg_nn hg_one
  have : IsProbabilityMeasure P := inferInstance
  have hX_meas : ∀ j : ℕ, Measurable (X j) := fun j ↦ (measurable_pi_apply j).comp measurable_fst
  have hU_meas : ∀ j : ℕ, Measurable (U j) := fun j ↦ (measurable_pi_apply j).comp measurable_snd
  have hX_map : ∀ j : ℕ, P.map (X j) = μX := fun j ↦ by
    rw [show X j = (fun x : ℕ → ℝ ↦ x j) ∘ Prod.fst from rfl,
      ← Measure.map_map (measurable_pi_apply j) measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul, Measure.infinitePi_map_eval]
  have hU_map : ∀ j : ℕ, P.map (U j) = μU := fun j ↦ by
    rw [show U j = (fun u : ℕ → ℝ ↦ u j) ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_pi_apply j) measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul, Measure.infinitePi_map_eval]
  have hX_indep : iIndepFun X P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hX_meas,
      show (fun ω j ↦ X j ω) = Prod.fst from rfl, Measure.map_fst_prod, measure_univ, one_smul]
    congr 1; funext j; exact (hX_map j).symm
  have hU_indep : iIndepFun U P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hU_meas,
      show (fun ω j ↦ U j ω) = Prod.snd from rfl, Measure.map_snd_prod, measure_univ, one_smul]
    congr 1; funext j; exact (hU_map j).symm
  have hX_stat : IsStationaryProcess X P :=
    (isErgodicProcess_of_iIndepFun_identDistrib hX_indep fun j ↦
      ⟨(hX_meas j).aemeasurable, (hX_meas 0).aemeasurable,
        (hX_map j).trans (hX_map 0).symm⟩).isStationaryProcess
  have hU_stat : IsStationaryProcess U P :=
    (isErgodicProcess_of_iIndepFun_identDistrib hU_indep fun j ↦
      ⟨(hU_meas j).aemeasurable, (hU_meas 0).aemeasurable,
        (hU_map j).trans (hU_map 0).symm⟩).isStationaryProcess
  have hXU_indep : IndepFun (fun ω j ↦ X j ω) (fun ω j ↦ U j ω) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    change P.map id = (P.map Prod.fst).prod (P.map Prod.snd)
    rw [Measure.map_id, Measure.map_fst_prod, Measure.map_snd_prod]; simp [P]
  have h_mix : ∀ k ≥ 1, natProcessAlphaMixing X P k = 0 ∧ natProcessAlphaMixing U P k = 0 ∧
      natProcessAlphaMixing (fun j ω ↦ X j ω * U j ω) P k = 0 := fun k hk ↦ by
    have hx0 := natProcessAlphaMixing_eq_zero_of_iIndepFun hX_meas hX_indep hk
    have hu0 := natProcessAlphaMixing_eq_zero_of_iIndepFun hU_meas hU_indep hk
    exact ⟨hx0, hu0, le_antisymm
      ((natProcessAlphaMixing_mul_le hX_meas hU_meas hXU_indep k).trans_eq
        (by rw [hx0, hu0, add_zero]))
      (natProcessAlphaMixing_nonneg _ P k)⟩
  have h_proc : IsAlphaMixingMultErrorProcess P X U fX g :=
    ⟨inferInstance, hX_meas, hU_meas, hX_stat, hU_stat, hXU_indep, hX_map 0, hU_map 0,
      tendsto_atTop_of_eventually_const (i₀ := 1) fun k hk ↦ (h_mix k hk).1,
      tendsto_atTop_of_eventually_const (i₀ := 1) fun k hk ↦ (h_mix k hk).2.1,
      tendsto_atTop_of_eventually_const (i₀ := 1) fun k hk ↦ (h_mix k hk).2.2⟩
  have h_fin_law :
      P.map (fun ω (i : Fin n) ↦ X i ω * U i ω) = Measure.pi (fun _ : Fin n ↦ μY) := by
    let πX : (ℕ → ℝ) → (Fin n → ℝ) := fun x i ↦ x i
    let πU : (ℕ → ℝ) → (Fin n → ℝ) := fun u i ↦ u i
    let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
    let mulFin : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun z i ↦ (z i).1 * (z i).2
    have hπX_meas : Measurable πX := Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ)
    have hπU_meas : Measurable πU := Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ)
    have hmulFin_meas : Measurable mulFin := Measurable.of_eval fun i ↦
      (measurable_fst.comp (measurable_pi_apply i)).mul
        (measurable_snd.comp (measurable_pi_apply i))
    have h_prod : P.map (Prod.map πX πU) =
        (Measure.pi fun _ : Fin n ↦ μX).prod (Measure.pi fun _ : Fin n ↦ μU) := by
      rw [← Measure.map_prod_map _ _ hπX_meas hπU_meas,
        Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi,
        Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]
    have h_pi_mul : (Measure.pi (fun _ : Fin n ↦ μX.prod μU)).map mulFin =
        Measure.pi (fun _ : Fin n ↦ (μX.prod μU).map (fun z : ℝ × ℝ ↦ z.1 * z.2)) := by
      refine (Measure.pi_eq fun s hs ↦ ?_).symm
      rw [Measure.map_apply hmulFin_meas (.univ_pi hs),
        show mulFin ⁻¹' Set.univ.pi s =
          Set.univ.pi fun i : Fin n ↦ (fun z : ℝ × ℝ ↦ z.1 * z.2) ⁻¹' s i from
          by ext z; simp [mulFin], Measure.pi_pi]
      exact Finset.prod_congr rfl fun i _ ↦
        (Measure.map_apply (measurable_fst.mul measurable_snd) (hs i)).symm
    rw [show (fun ω (i : Fin n) ↦ X i ω * U i ω) = mulFin ∘ e.symm ∘ Prod.map πX πU from rfl,
      ← Measure.map_map hmulFin_meas (e.symm.measurable.comp (hπX_meas.prodMap hπU_meas)),
      ← Measure.map_map e.symm.measurable (hπX_meas.prodMap hπU_meas), h_prod,
      (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
        (fun _ ↦ μX) (fun _ ↦ μU)).symm.map_eq, h_pi_mul]
    congr 1; funext i
    exact map_mul_prod_withDensity_eq hfX_meas hfX_nn hfX_one hg_meas hg_nn hg_one
  exact ⟨h_proc, h_mix, h_fin_law⟩

end AdmissibleModel

/-! ### 2. Log-Cauchy Base Density and Convolution Lower Bound -/

section BaseDensity

lemma strictFloor_bounds {s : ℝ} (hs : 0 < s) :
    (strictFloor s : ℝ) < s ∧ s ≤ (strictFloor s : ℝ) + 1 := by
  rw [strictFloor_def]
  have h1 : 1 ≤ Nat.ceil s := Nat.one_le_ceil_iff.mpr hs
  have hcast : ((Nat.ceil s - 1 : ℕ) : ℝ) + 1 = (Nat.ceil s : ℝ) := by
    exact_mod_cast (Nat.sub_add_cancel h1)
  exact ⟨by exact_mod_cast Nat.lt_ceil.mp (Nat.sub_lt h1 Nat.one_pos),
    hcast ▸ Nat.le_ceil s⟩

lemma abs_sub_le_rpow_of_deriv_le {a b : ℝ} {g : ℝ → ℝ} {α M R : ℝ}
    (hα1 : α ≤ 1) (hM : 0 ≤ M)
    (hdiff : ∀ u ∈ Set.Icc a b, DifferentiableAt ℝ g u)
    (hbnd : ∀ u ∈ Set.Icc a b, |deriv g u| ≤ M)
    {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Set.Icc a b) (hu₂ : u₂ ∈ Set.Icc a b) (hR : |u₁ - u₂| ≤ R) :
    |g u₁ - g u₂| ≤ M * R ^ (1 - α) * |u₁ - u₂| ^ α := by
  by_cases heq : u₁ = u₂
  · subst heq; simp only [sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg hM (Real.rpow_nonneg ((abs_nonneg _).trans hR) _))
      (Real.rpow_nonneg le_rfl _)
  · have hdist : 0 < |u₁ - u₂| := abs_pos.mpr (sub_ne_zero.mpr heq)
    have hmvt : |g u₁ - g u₂| ≤ M * |u₁ - u₂| := by
      simpa only [Real.norm_eq_abs] using (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
        hdiff (fun u hu ↦ by simpa only [Real.norm_eq_abs] using hbnd u hu) hu₂ hu₁
    have hrpow : |u₁ - u₂| = |u₁ - u₂| ^ (1 - α) * |u₁ - u₂| ^ α := by
      rw [← Real.rpow_add hdist, sub_add_cancel, Real.rpow_one]
    have h1a : 0 ≤ 1 - α := sub_nonneg.mpr hα1
    calc |g u₁ - g u₂| ≤ M * (|u₁ - u₂| ^ (1 - α) * |u₁ - u₂| ^ α) := hrpow ▸ hmvt
      _ ≤ M * (R ^ (1 - α) * |u₁ - u₂| ^ α) := by gcongr
      _ = M * R ^ (1 - α) * |u₁ - u₂| ^ α := by ring

/-- Unnormalized log-Cauchy density $u \mapsto (\pi u (1 + (\ln(u / x))^2))^{-1}$ on $(0, \infty)$,
extended by `0` outside $(0, \infty)$. -/
noncomputable def cauchyLog (x u : ℝ) : ℝ :=
  if 0 < u then (Real.pi * u * (1 + (Real.log (u / x)) ^ 2))⁻¹ else 0

/-- Definitional equality for `cauchyLog`. -/
lemma cauchyLog_def (x : ℝ) :
    cauchyLog x = fun u : ℝ ↦
      if 0 < u then (Real.pi * u * (1 + (Real.log (u / x)) ^ 2))⁻¹ else 0 := by
  rfl

/-- Pointwise evaluation formula for `cauchyLog`. -/
@[simp] lemma cauchyLog_apply (x u : ℝ) :
    cauchyLog x u = if 0 < u then (Real.pi * u * (1 + (Real.log (u / x)) ^ 2))⁻¹ else 0 := by
  rfl

/-- Nonnegativity of `cauchyLog`. -/
lemma cauchyLog_nonneg (x u : ℝ) : 0 ≤ cauchyLog x u := by
  by_cases hu : 0 < u
  · simp only [cauchyLog_apply, hu, ↓reduceIte]; positivity
  · simp only [cauchyLog_apply, hu, ↓reduceIte, le_rfl]

/-- Measurability of `cauchyLog x`. -/
lemma measurable_cauchyLog (x : ℝ) : Measurable (cauchyLog x) :=
  Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

/-- Pointwise bound $u \cdot \mathrm{cauchyLog}_x(u) \le \pi^{-1}$ for $u > 0$. -/
lemma mul_cauchyLog_le (x : ℝ) {u : ℝ} (hu : 0 < u) :
    u * cauchyLog x u ≤ Real.pi⁻¹ := by
  simp only [cauchyLog_apply, hu, ↓reduceIte]
  have hden : Real.pi * u ≤ Real.pi * u * (1 + (Real.log (u / x)) ^ 2) :=
    le_mul_of_one_le_right (by positivity) (by linarith [sq_nonneg (Real.log (u / x))])
  exact (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hden) hu.le).trans_eq
    (by field_simp [Real.pi_ne_zero, hu.ne'])

/-- Normalization of `cauchyLog x` on $(0, \infty)$: it is integrable and integrates to $1$. -/
lemma integral_cauchyLog_eq_one {x : ℝ} (hx : 0 < x) :
    IntegrableOn (cauchyLog x) (Set.Ioi 0) volume ∧
      (∫ u in Set.Ioi (0 : ℝ), cauchyLog x u) = 1 := by
  let h : ℝ → ℝ := fun u ↦ (Real.pi * (1 + (Real.log (u / x)) ^ 2))⁻¹
  have hcongr : Set.EqOn (cauchyLog x) (fun u : ℝ ↦ u⁻¹ • h u) (Set.Ioi 0) := fun u hu ↦ by
    have hp : 0 < u := hu
    simp only [cauchyLog_apply, hp, ↓reduceIte, h, smul_eq_mul]
    field_simp [Real.pi_ne_zero, hp.ne']
  have hexp : (fun t : ℝ ↦ h (Real.exp (-t))) =
      fun t : ℝ ↦ Real.pi⁻¹ * (1 + (t + Real.log x) ^ 2)⁻¹ := by
    ext t; dsimp only [h]
    rw [Real.log_div (Real.exp_pos (-t)).ne' hx.ne', Real.log_exp,
      show -t - Real.log x = -(t + Real.log x) by ring, neg_sq, mul_inv]
  have h_int : Integrable (fun t : ℝ ↦ h (Real.exp (-t))) volume := by
    rw [hexp]; exact (integrable_inv_one_add_sq.comp_add_right (Real.log x)).const_mul Real.pi⁻¹
  refine ⟨((integrableOn_Ioi_inv_smul_iff_integrable_exp_neg h).mpr h_int).congr_fun
    hcongr.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_Ioi_inv_smul_eq_integral_exp_neg h,
    hexp, integral_const_mul,
    integral_add_right_eq_self (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) (Real.log x),
    integral_univ_inv_one_add_sq, inv_mul_cancel₀ Real.pi_ne_zero]

lemma contDiffOn_cauchyLog {x : ℝ} (hx : 0 < x) :
    ContDiffOn ℝ ⊤ (cauchyLog x) (Set.Ioi 0) := by
  refine ContDiffOn.congr (f := fun u : ℝ ↦ (Real.pi * u * (1 + (Real.log (u / x)) ^ 2))⁻¹)
    (fun u (hu : 0 < u) ↦ ?_) (fun u (hu : 0 < u) ↦ ?_)
  · have hlog : ContDiffAt ℝ ⊤ (fun v : ℝ ↦ Real.log (v / x)) u :=
      (Real.contDiffAt_log.mpr (div_pos hu hx).ne').comp u (contDiffAt_id.div_const x)
    have hden : ContDiffAt ℝ ⊤ (fun v : ℝ ↦ Real.pi * v * (1 + (Real.log (v / x)) ^ 2)) u :=
      ((contDiffAt_const (c := Real.pi)).mul contDiffAt_id).mul
        ((contDiffAt_const (c := (1 : ℝ))).add (hlog.pow 2))
    exact (hden.inv
      (by positivity : Real.pi * u * (1 + (Real.log (u / x)) ^ 2) ≠ 0)).contDiffWithinAt
  · simp only [cauchyLog_apply, hu, ↓reduceIte]

private lemma exists_cauchyLog_holder_const {x r s : ℝ} (hx : 0 < x) (hr : 1 < r) (hs : 0 < s) :
    ∃ M_c : ℝ, 0 < M_c ∧
      (∀ k ∈ Finset.Icc 1 (strictFloor s), ∀ u ∈ Set.Icc (r⁻¹ * x) (r * x),
        |iteratedDeriv k (cauchyLog x) u| ≤ M_c) ∧
      (∀ u₁ ∈ Set.Icc (r⁻¹ * x) (r * x), ∀ u₂ ∈ Set.Icc (r⁻¹ * x) (r * x),
        |iteratedDeriv (strictFloor s) (cauchyLog x) u₁ -
            iteratedDeriv (strictFloor s) (cauchyLog x) u₂| ≤
          M_c * |u₁ - u₂| ^ (s - (strictFloor s : ℝ))) := by
  let S : Set ℝ := Set.Icc (r⁻¹ * x) (r * x)
  let l : ℕ := strictFloor s
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hS_sub : S ⊆ Set.Ioi 0 := fun u hu ↦
    lt_of_lt_of_le (mul_pos (inv_pos.mpr hr_pos) hx) hu.1
  have h_sm := contDiffOn_cauchyLog hx
  have h_bdd_each : ∀ k : ℕ, ∃ Ck ≥ 0, ∀ u ∈ S, |iteratedDeriv k (cauchyLog x) u| ≤ Ck := by
    intro k
    have hc : ContinuousOn (iteratedDeriv k (cauchyLog x)) S :=
      (((h_sm.of_le le_top).continuousOn_iteratedDerivWithin le_rfl
        isOpen_Ioi.uniqueDiffOn).mono hS_sub).congr fun u hu ↦
        (iteratedDerivWithin_of_isOpen isOpen_Ioi (hS_sub hu)).symm
    obtain ⟨Ck, hCk⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    exact ⟨max Ck 0, le_max_right _ _, fun u hu ↦ (hCk u hu).trans (le_max_left _ _)⟩
  choose C_fun hC_nn hC_le using h_bdd_each
  let B : ℝ := 1 + ∑ k ∈ Finset.range (l + 2), C_fun k
  have hB_pos : 0 < B := by
    linarith [Finset.sum_nonneg (s := Finset.range (l + 2)) fun k _ ↦ hC_nn k]
  have hB_ge : ∀ k < l + 2, ∀ u ∈ S, |iteratedDeriv k (cauchyLog x) u| ≤ B := fun k hk u hu ↦ by
    have := Finset.single_le_sum (fun j _ ↦ hC_nn j) (Finset.mem_range.mpr hk)
    linarith [hC_le k u hu]
  have h_diff_l : ∀ u ∈ S, DifferentiableAt ℝ (iteratedDeriv l (cauchyLog x)) u := fun u hu ↦
    (((h_sm.of_le le_top).differentiableOn_iteratedDerivWithin (m := l) (n := (l + 1 : ℕ))
      (Nat.cast_lt.mpr (Nat.lt_succ_self l)) isOpen_Ioi.uniqueDiffOn).differentiableAt
      (isOpen_Ioi.mem_nhds (hS_sub hu))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (hS_sub hu))
        fun v hv ↦ (iteratedDerivWithin_of_isOpen isOpen_Ioi hv).symm)
  obtain ⟨hl_lt, hs_le⟩ := strictFloor_bounds hs
  let M_c : ℝ := max B (B * (r * x) ^ (1 - (s - (l : ℝ))))
  refine ⟨M_c, lt_of_lt_of_le hB_pos (le_max_left _ _), fun k hk u hu ↦
    (hB_ge k (by have := (Finset.mem_Icc.mp hk).2; omega) u hu).trans (le_max_left _ _), ?_⟩
  intro u₁ hu₁ u₂ hu₂
  have hdist_le : |u₁ - u₂| ≤ r * x := by
    have : 0 < r⁻¹ * x := mul_pos (inv_pos.mpr hr_pos) hx
    rw [abs_sub_le_iff]
    exact ⟨by linarith [this, hu₁.2, hu₂.1], by linarith [this, hu₂.2, hu₁.1]⟩
  have h_hol := abs_sub_le_rpow_of_deriv_le (a := r⁻¹ * x) (b := r * x)
    (g := iteratedDeriv l (cauchyLog x)) (α := s - (l : ℝ)) (by linarith) hB_pos.le h_diff_l
    (fun u hu ↦ by rw [← iteratedDeriv_succ]; exact hB_ge (l + 1) (Nat.lt_succ_self _) u hu)
    hu₁ hu₂ hdist_le
  exact h_hol.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (abs_nonneg _) _))

/-- Unit-mass uniform density supported on $(2rx, 2rx + 1]$, far away from the local
regularity interval $[r^{-1} x, r x]$, used to adjust total mass without changing local Hölder
norms. -/
noncomputable def farUnif (r x u : ℝ) : ℝ :=
  Set.indicator (Set.Ioc (2 * r * x) (2 * r * x + 1)) 1 u

@[simp] lemma farUnif_apply (r x u : ℝ) :
    farUnif r x u = Set.indicator (Set.Ioc (2 * r * x) (2 * r * x + 1)) 1 u := by rfl

lemma farUnif_props {r x : ℝ} (hr : 1 < r) (hx : 0 < x) :
    Measurable (farUnif r x) ∧
    (∀ u : ℝ, 0 ≤ farUnif r x u) ∧
    (∫ u in Set.Ioi (0 : ℝ), farUnif r x u) = 1 ∧
    (∀ u ∈ Set.Ioo (0 : ℝ) (3 / 2 * r * x), farUnif r x u = 0) ∧
    (∀ u > 0, u * farUnif r x u ≤ 2 * r * x + 1) := by
  have hsub : Set.Ioc (2 * r * x) (2 * r * x + 1) ⊆ Set.Ioi 0 := fun u hu ↦
    lt_of_le_of_lt (by positivity) hu.1
  refine ⟨Measurable.indicator measurable_const measurableSet_Ioc, fun u ↦ by
      by_cases hu : u ∈ Set.Ioc (2 * r * x) (2 * r * x + 1) <;> simp [farUnif, hu], ?_, ?_, ?_⟩
  · rw [show farUnif r x = Set.indicator (Set.Ioc (2 * r * x) (2 * r * x + 1)) (fun _ ↦ 1)
        from rfl,
      setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub,
      setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioc_of_le (by linarith)]
    ring
  · intro u hu
    have hnot : u ∉ Set.Ioc (2 * r * x) (2 * r * x + 1) := fun hmem ↦ by
      have : 0 < r * x := mul_pos (zero_lt_one.trans hr) hx; linarith [hu.2, hmem.1]
    simp [farUnif, hnot]
  · intro u _
    by_cases hmem : u ∈ Set.Ioc (2 * r * x) (2 * r * x + 1)
    · simp only [farUnif, Set.indicator_of_mem hmem, Pi.one_apply, mul_one]; exact hmem.2
    · simp only [farUnif, Set.indicator_of_notMem hmem, mul_zero]; positivity

/-- Base probability density $f_0(u) = \lambda_0 \mathrm{cauchyLog}_x(u) + (1 - \lambda_0)
\mathbf{1}_{(2rx, 2rx + 1]}(u)$ supported on $(0, \infty)$. -/
noncomputable def baseDensity (x r lam₀ u : ℝ) : ℝ :=
  lam₀ * cauchyLog x u + (1 - lam₀) * farUnif r x u

/-- Definitional equality for `baseDensity`. -/
lemma baseDensity_def (x r lam₀ : ℝ) :
    baseDensity x r lam₀ = fun u : ℝ ↦
      lam₀ * cauchyLog x u +
        (1 - lam₀) * Set.indicator (Set.Ioc (2 * r * x) (2 * r * x + 1)) 1 u := by
  rfl

/-- Pointwise evaluation formula for `baseDensity`. -/
@[simp] lemma baseDensity_apply (x r lam₀ u : ℝ) :
    baseDensity x r lam₀ u =
      lam₀ * cauchyLog x u +
        (1 - lam₀) * Set.indicator (Set.Ioc (2 * r * x) (2 * r * x + 1)) 1 u := by
  rfl

/-- Existence of mixing parameter `lam₀ ∈ (0, 1/2]` such that `baseDensity x r lam₀` belongs to
the half-radius Hölder class `localHolderDensityClass x r (A / 2) s`, is integrable on `(0, ∞)`,
dominates `lam₀ * cauchyLog x`, and satisfies a first-moment envelope bound. -/
lemma exists_baseDensity_props {x r A s : ℝ} (hx : 0 < x) (hr : 1 < r)
    (hA : 0 < A) (hs : 0 < s) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ lam₀ ≤ 1 / 2 ∧
      baseDensity x r lam₀ ∈ localHolderDensityClass x r (A / 2) s ∧
      IntegrableOn (baseDensity x r lam₀) (Set.Ioi 0) volume ∧
      (∀ u > 0, lam₀ * cauchyLog x u ≤ baseDensity x r lam₀ u) ∧
      (∀ u > 0, u * baseDensity x r lam₀ u ≤ Real.pi⁻¹ + (2 * r * x + 1)) := by
  obtain ⟨M_c, hMc_pos, hMc_k, hMc_hol⟩ := exists_cauchyLog_holder_const hx hr hs
  obtain ⟨hfu_meas, hfu_nn, hfu_int, hfu_zero, hfu_mul⟩ := farUnif_props hr hx
  obtain ⟨hc_intOn, hc_int1⟩ := integral_cauchyLog_eq_one hx
  let lam₀ : ℝ := min (1 / 2) (A / (2 * M_c))
  have hlam_pos : 0 < lam₀ := lt_min (by norm_num) (by positivity)
  have hlam_le : lam₀ ≤ 1 / 2 := min_le_left _ _
  have hlam_Mc : lam₀ * M_c ≤ A / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hMc_pos.le).trans_eq
      (by field_simp [hMc_pos.ne'])
  let f₀ := baseDensity x r lam₀
  have hfu_intOn := integrableOn_Ioi_of_nonneg_of_integral_one hfu_int
  have hf₀_intOn : IntegrableOn f₀ (Set.Ioi 0) volume :=
    (hc_intOn.const_mul lam₀).add (hfu_intOn.const_mul (1 - lam₀))
  let U₀ : Set ℝ := Set.Ioo (0 : ℝ) (3 / 2 * r * x)
  have hS_sub_U₀ : Set.Icc (r⁻¹ * x) (r * x) ⊆ U₀ := fun u hu ↦
    ⟨lt_of_lt_of_le (mul_pos (inv_pos.mpr (zero_lt_one.trans hr)) hx) hu.1,
      by have : 0 < r * x := mul_pos (zero_lt_one.trans hr) hx; linarith [hu.2]⟩
  have hf₀_eq_U₀ : Set.EqOn f₀ (fun u ↦ lam₀ * cauchyLog x u) U₀ := fun u hu ↦ by
    dsimp only [f₀, baseDensity]; rw [hfu_zero u hu, mul_zero, add_zero]
  have hf₀_deriv_eq : ∀ k : ℕ, ∀ u ∈ Set.Icc (r⁻¹ * x) (r * x),
      iteratedDeriv k f₀ u = lam₀ * iteratedDeriv k (cauchyLog x) u := fun k u hu ↦ by
    have h_ev : f₀ =ᶠ[𝓝 u] fun v ↦ lam₀ * cauchyLog x v :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds (hS_sub_U₀ hu)) fun v hv ↦ hf₀_eq_U₀ hv
    rw [h_ev.iteratedDeriv_eq, iteratedDeriv_const_mul_field]
  refine ⟨lam₀, hlam_pos, hlam_le, ?_, hf₀_intOn, ?_, ?_⟩
  · rw [mem_localHolderDensityClass_iff]
    refine ⟨((measurable_cauchyLog x).const_mul lam₀).add (hfu_meas.const_mul (1 - lam₀)),
      fun u ↦ add_nonneg (mul_nonneg hlam_pos.le (cauchyLog_nonneg x u))
        (mul_nonneg (by linarith) (hfu_nn u)), ?_, ?_, ?_, ?_⟩
    · change (∫ u in Set.Ioi (0 : ℝ), lam₀ * cauchyLog x u + (1 - lam₀) * farUnif r x u) = 1
      rw [integral_add (hc_intOn.const_mul lam₀) (hfu_intOn.const_mul (1 - lam₀)),
        integral_const_mul, integral_const_mul, hc_int1, hfu_int]; ring
    · exact (((contDiffOn_const.mul ((contDiffOn_cauchyLog hx).of_le le_top)).mono
        (fun u (hu : u ∈ U₀) ↦ hu.1)).congr hf₀_eq_U₀).mono hS_sub_U₀
    · intro k hk u hu
      rw [hf₀_deriv_eq k u hu, abs_mul, abs_of_pos hlam_pos]
      exact (mul_le_mul_of_nonneg_left (hMc_k k hk u hu) hlam_pos.le).trans hlam_Mc
    · intro u₁ hu₁ u₂ hu₂
      rw [hf₀_deriv_eq _ u₁ hu₁, hf₀_deriv_eq _ u₂ hu₂, ← mul_sub, abs_mul, abs_of_pos hlam_pos]
      calc lam₀ * |iteratedDeriv (strictFloor s) (cauchyLog x) u₁ -
              iteratedDeriv (strictFloor s) (cauchyLog x) u₂|
          ≤ lam₀ * (M_c * |u₁ - u₂| ^ (s - (strictFloor s : ℝ))) :=
            mul_le_mul_of_nonneg_left (hMc_hol u₁ hu₁ u₂ hu₂) hlam_pos.le
        _ ≤ (A / 2) * |u₁ - u₂| ^ (s - (strictFloor s : ℝ)) := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hlam_Mc
              (Real.rpow_nonneg (abs_nonneg _) _)
  · intro u _; change lam₀ * cauchyLog x u ≤ lam₀ * cauchyLog x u + (1 - lam₀) * farUnif r x u
    linarith [mul_nonneg (by linarith : 0 ≤ 1 - lam₀) (hfu_nn u)]
  · intro u hu
    change u * (lam₀ * cauchyLog x u + (1 - lam₀) * farUnif r x u) ≤ Real.pi⁻¹ + (2 * r * x + 1)
    have h1 := (mul_le_mul_of_nonneg_left (mul_cauchyLog_le x hu) hlam_pos.le).trans
      (mul_le_of_le_one_left (by positivity) (by linarith))
    have h2 := (mul_le_mul_of_nonneg_left (hfu_mul u hu) (by linarith : 0 ≤ 1 - lam₀)).trans
      (mul_le_of_le_one_left (by positivity) (by linarith))
    linarith

private lemma exists_Icc_integral_ge_half {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_nn : ∀ u, 0 ≤ g u) (hg_one : (∫ u in Set.Ioi (0 : ℝ), g u) = 1) :
    ∃ K_g : ℕ, 2 ≤ K_g ∧ 1 / 2 ≤ ∫ z in Set.Icc ((K_g : ℝ)⁻¹) (K_g : ℝ), g z := by
  have hg_intOn := integrableOn_Ioi_of_nonneg_of_integral_one hg_one
  let G : ℕ → ℝ → ℝ := fun k ↦ Set.indicator (Set.Icc (((k + 2 : ℕ) : ℝ)⁻¹) (k + 2 : ℕ)) g
  have hG_lim : ∀ᵐ z ∂(volume.restrict (Set.Ioi 0)), Tendsto (fun k ↦ G k z) atTop (𝓝 (g z)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt z; obtain ⟨N₂, hN₂⟩ := exists_nat_gt z⁻¹
    refine tendsto_atTop_of_eventually_const (i₀ := N₁ + N₂) fun k hk ↦ ?_
    have hk_pos : (0 : ℝ) < (k + 2 : ℕ) := by positivity
    have h_low : ((k + 2 : ℕ) : ℝ)⁻¹ ≤ z := by
      have hgt : z⁻¹ < (k + 2 : ℕ) := hN₂.trans_le (by exact_mod_cast (by omega : N₂ ≤ k + 2))
      simpa using (inv_lt_inv₀ hk_pos (inv_pos.mpr hz) |>.mpr hgt).le
    dsimp only [G]
    have hz_mem : z ∈ Set.Icc (((k + 2 : ℕ) : ℝ)⁻¹) (k + 2 : ℕ) :=
      ⟨h_low, hN₁.le.trans (by exact_mod_cast (by omega : N₁ ≤ k + 2))⟩
    exact Set.indicator_of_mem hz_mem g
  have h_tend := tendsto_integral_of_dominated_convergence g
    (fun k ↦ (hg_meas.indicator measurableSet_Icc).aestronglyMeasurable) hg_intOn
    (fun k ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z _
      rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun y _ ↦ hg_nn y) z)]
      exact Set.indicator_le' (fun _ _ ↦ le_rfl) (fun y _ ↦ hg_nn y) z)
    hG_lim
  rw [hg_one] at h_tend
  obtain ⟨k, hk⟩ := (h_tend.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
  refine ⟨k + 2, by omega, ?_⟩
  have hsub : Set.Icc (((k + 2 : ℕ) : ℝ)⁻¹) (k + 2 : ℕ) ⊆ Set.Ioi 0 := fun z hz ↦
    lt_of_lt_of_le (inv_pos.mpr (by positivity)) hz.1
  rw [show (∫ z in Set.Ioi (0 : ℝ), G k z) =
    ∫ z in Set.Icc (((k + 2 : ℕ) : ℝ)⁻¹) (k + 2 : ℕ), g z from
    by rw [setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hsub]] at hk
  exact hk.le

/-- Pointwise log-Cauchy lower bound on the multiplicative convolution of `baseDensity x r lam₀`
with an arbitrary probability density `g` on `(0, ∞)`. -/
lemma multConv_baseDensity_lower_bound {x r lam₀ : ℝ} (hx : 0 < x) (hlam_pos : 0 < lam₀)
    (h_low : ∀ u > 0, lam₀ * cauchyLog x u ≤ baseDensity x r lam₀ u)
    (h_mul : ∀ u > 0, u * baseDensity x r lam₀ u ≤ Real.pi⁻¹ + (2 * r * x + 1))
    (hf₀_meas : Measurable (baseDensity x r lam₀)) (hf₀_nn : ∀ u, 0 ≤ baseDensity x r lam₀ u)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ u, 0 ≤ g u)
    (hg_one : (∫ u in Set.Ioi (0 : ℝ), g u) = 1) :
    ∃ c_f0 : ℝ, 0 < c_f0 ∧
      ∀ y > 0, c_f0 * (y * (1 + (Real.log (y / x)) ^ 2))⁻¹ ≤
        multConv (baseDensity x r lam₀) g y := by
  obtain ⟨K_g, hKg2, hKg_int⟩ := exists_Icc_integral_ge_half hg_meas hg_nn hg_one
  have hKg_pos : (0 : ℝ) < (K_g : ℝ) := by exact_mod_cast (by omega : 0 < K_g)
  have hg_intOn := integrableOn_Ioi_of_nonneg_of_integral_one hg_one
  let f₀ := baseDensity x r lam₀
  let C_m : ℝ := Real.pi⁻¹ + (2 * r * x + 1)
  have hCm_nn : 0 ≤ C_m := le_trans (mul_nonneg zero_le_one (hf₀_nn 1)) (h_mul 1 zero_lt_one)
  let c_f0 : ℝ := lam₀ / (4 * Real.pi * (1 + (Real.log K_g) ^ 2))
  refine ⟨c_f0, by positivity, fun y hy ↦ ?_⟩
  have h_swap : multConv f₀ g y = ∫ z in Set.Ioi (0 : ℝ), z⁻¹ • (f₀ (y / z) * g z) := by
    rw [multConv_apply, show (fun t : ℝ ↦ f₀ t * g (y / t) * t⁻¹) =
        fun t : ℝ ↦ t⁻¹ • (f₀ t * g (y / t)) from funext fun t ↦ by simp [smul_eq_mul]; ring,
      show (∫ t in Set.Ioi (0 : ℝ), t⁻¹ • (f₀ t * g (y / t))) =
        ∫ t in Set.Ioi (0 : ℝ), t⁻¹ • (f₀ (y / (y / t)) * g (y / t)) from
        setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
          simp [smul_eq_mul, div_div_cancel₀ hy.ne'],
      integral_Ioi_inv_smul_div hy (fun z ↦ f₀ (y / z) * g z)]
  have h_int_z : IntegrableOn (fun z : ℝ ↦ z⁻¹ • (f₀ (y / z) * g z)) (Set.Ioi 0) volume := by
    refine (hg_intOn.const_mul (y⁻¹ * C_m)).mono'
      (((measurable_id.inv).smul
        ((hf₀_meas.comp (measurable_const.div measurable_id)).mul hg_meas)).aestronglyMeasurable)
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
    rw [smul_eq_mul, Real.norm_of_nonneg
      (mul_nonneg (inv_nonneg.mpr hz.le) (mul_nonneg (hf₀_nn _) (hg_nn z)))]
    calc z⁻¹ * (f₀ (y / z) * g z) = (y⁻¹ * ((y / z) * f₀ (y / z))) * g z := by
          field_simp [hy.ne', hz.ne']
      _ ≤ (y⁻¹ * C_m) * g z := by gcongr; exacts [hg_nn z, h_mul (y / z) (div_pos hy hz)]
  let S_K : Set ℝ := Set.Icc ((K_g : ℝ)⁻¹) (K_g : ℝ)
  have hSK_sub : S_K ⊆ Set.Ioi 0 := fun z hz ↦ lt_of_lt_of_le (inv_pos.mpr hKg_pos) hz.1
  have h_pt_ge : ∀ z ∈ S_K,
      (2 * c_f0 * (y * (1 + (Real.log (y / x)) ^ 2))⁻¹) * g z ≤ z⁻¹ • (f₀ (y / z) * g z) := by
    intro z hz
    have hz_pos : 0 < z := hSK_sub hz
    have hyz_pos : 0 < y / z := div_pos hy hz_pos
    have hlog_z : |Real.log z| ≤ Real.log K_g :=
      abs_le.mpr ⟨(Real.log_inv (K_g : ℝ)) ▸ Real.log_le_log (inv_pos.mpr hKg_pos) hz.1,
        Real.log_le_log hz_pos hz.2⟩
    have hlog_sq : 1 + (Real.log ((y / z) / x)) ^ 2 ≤
        2 * (1 + (Real.log K_g) ^ 2) * (1 + (Real.log (y / x)) ^ 2) := by
      have h_sub : Real.log ((y / z) / x) = Real.log (y / x) - Real.log z := by
        rw [show (y / z) / x = (y / x) / z by ring, Real.log_div (div_pos hy hx).ne' hz_pos.ne']
      have h_sq_z : (Real.log z) ^ 2 ≤ (Real.log K_g) ^ 2 := by
        rw [← sq_abs (Real.log z)]
        exact sq_le_sq' (by linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K_g) :
          (1 : ℝ) ≤ K_g), abs_nonneg (Real.log z)]) hlog_z
      have h2 : (Real.log (y / x) - Real.log z) ^ 2 ≤
          2 * (Real.log (y / x)) ^ 2 + 2 * (Real.log z) ^ 2 := by
        nlinarith [sq_nonneg (Real.log (y / x) + Real.log z)]
      rw [h_sub]; nlinarith [sq_nonneg (Real.log K_g), sq_nonneg (Real.log (y / x))]
    have h_cauchy_ge : 2 * c_f0 * (y * (1 + (Real.log (y / x)) ^ 2))⁻¹ ≤
        z⁻¹ * (lam₀ * cauchyLog x (y / z)) := by
      simp only [cauchyLog_apply, hyz_pos, ↓reduceIte]
      have h_den_le : Real.pi * (y / z) * (1 + (Real.log ((y / z) / x)) ^ 2) ≤
          2 * Real.pi * (1 + (Real.log K_g) ^ 2) * (y * (1 + (Real.log (y / x)) ^ 2)) * z⁻¹ :=
        calc Real.pi * (y / z) * (1 + (Real.log ((y / z) / x)) ^ 2)
            ≤ Real.pi * (y / z) * (2 * (1 + (Real.log K_g) ^ 2) *
                (1 + (Real.log (y / x)) ^ 2)) := by gcongr
          _ = _ := by ring
      have h_inv_ge := inv_anti₀ (by positivity :
        0 < Real.pi * (y / z) * (1 + (Real.log ((y / z) / x)) ^ 2)) h_den_le
      rw [show 2 * c_f0 * (y * (1 + (Real.log (y / x)) ^ 2))⁻¹ =
          z⁻¹ * (lam₀ * (2 * Real.pi * (1 + (Real.log K_g) ^ 2) *
            (y * (1 + (Real.log (y / x)) ^ 2)) * z⁻¹)⁻¹) from
          by dsimp only [c_f0]; field_simp [Real.pi_ne_zero, hy.ne', hz_pos.ne']; norm_num]
      gcongr
    rw [smul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h_cauchy_ge.trans (mul_le_mul_of_nonneg_left
      (h_low (y / z) hyz_pos) (inv_nonneg.mpr hz_pos.le))) (hg_nn z)
  calc c_f0 * (y * (1 + (Real.log (y / x)) ^ 2))⁻¹
      = (2 * c_f0 * (y * (1 + (Real.log (y / x)) ^ 2))⁻¹) * (1 / 2) := by ring
    _ ≤ (2 * c_f0 * (y * (1 + (Real.log (y / x)) ^ 2))⁻¹) * ∫ z in S_K, g z :=
        mul_le_mul_of_nonneg_left hKg_int (by positivity)
    _ = ∫ z in S_K, (2 * c_f0 * (y * (1 + (Real.log (y / x)) ^ 2))⁻¹) * g z := by
        rw [integral_const_mul]
    _ ≤ ∫ z in S_K, z⁻¹ • (f₀ (y / z) * g z) :=
        setIntegral_mono_on ((hg_intOn.mono_set hSK_sub).const_mul _) (h_int_z.mono_set hSK_sub)
          measurableSet_Icc h_pt_ge
    _ ≤ multConv f₀ g y := by
        rw [h_swap]
        refine setIntegral_mono_set h_int_z ?_ hSK_sub.eventuallySubset
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
        exact mul_nonneg (inv_nonneg.mpr (le_of_lt hz)) (mul_nonneg (hf₀_nn _) (hg_nn z))

end BaseDensity


end Papers.arxiv_2403_13410
