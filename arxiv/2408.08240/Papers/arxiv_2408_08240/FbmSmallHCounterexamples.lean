module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilson Cabanillas B, "A note about an upper
   bound for a hitting time of the fractional Ornstein-Uhlenbeck process", arXiv:2408.08240,
   https://arxiv.org/abs/2408.08240. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import Papers.arxiv_2408_08240.Defs
public import Papers.arxiv_2408_08240.HittingCounterexamples

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2408_08240.FbmEntropyBounds
import Papers.arxiv_2408_08240.FouMeanBounds
import Papers.arxiv_2408_08240.FouVarianceBounds
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Small-`H` Counterexamples for Fractional Brownian Motion and fOU Bounds

This module formalizes standing-assumption-compliant counterexamples at small Hurst parameter
`H = 1 / 10000000` refuting `\eqref{est_Pisier}` (lines 641–643), Proposition `\label{est_e_sup}`(b)
(line 238), and the `1 / √H`-omitting quadratic-exponent coefficients of Theorem
`\label{teo_prin_2}` (lines 183–195 and 489–504) of `main.tex`
(arXiv:2408.08240v1) under standard Lean axioms:

1. `small_H_fbm_runningMax_gt` and `exists_small_H_pisier_fbm_counterexample`: construct an
   explicit Gaussian comparison family `Z_k = t_k^H * (√5 / 3 * g_0 + 2 / 3 * g_{k+1})` on
   `M = (2 ^ 150) ^ 50` grid points in `[1 / 2, 1]` and apply Slepian's comparison inequality to
   show `48 < E[sup_{t ∈ [0, 1]} B_t]` for every fractional Brownian motion `B` with
   `H = 1 / 10000000`, refuting both `2 * √π * T^H` (`\eqref{est_Pisier}`) and `4 * √π * T^H`
   (line 278) on a concrete continuous fractional Brownian motion.
2. `small_H_prop_one_b_gt` and `exists_small_H_prop_one_b_counterexample`: combine the converse
   pathwise Langevin bound `(1 + T) * sup_{[0, T]} X^ε_t ≥ ε * sup_{[0, T]} B_t` with
   `small_H_fbm_runningMax_gt` at `H = 1 / 10000000`, `T = 1`, `ε = 1` to prove
   `fouMeanBoundRawAll H T ε < 24 < E[sup_{t ∈ [0, 1]} X^1_t]`, directly refuting Proposition 1(b)
   on `fracOrnsteinUhlenbeckStd`.
3. `small_H_theorem_two_gt` and `exists_small_H_theorem_two_counterexample`: at `H = 1 / 10000000`,
   large horizon `T = 2 ≥ (4 * H + 2) / (4 * H + 1)`, `ε = 1`, and threshold
   `u = fouMeanBoundRawAll H 2 1 + 5 / 2 > fouMeanBoundRawAll H 2 1`, combine
   `16 < E[sup_{t ∈ [0, 2]} X^1_t]` with Borell–TIS lower-tail concentration to prove that
   `exp (-(u / ε)^2 * fouCoeffA H T + (u / ε) * fouCoeffBRawAll H T - fouCoeffCRawAll H T)` is
   strictly smaller than both `P(sup_{t ∈ [0, T]} X^ε_t > u)` and `P(τ_u < T)`.

## Main declarations

* `Papers.«arxiv-2408.08240».small_H_fbm_runningMax_gt`
* `Papers.«arxiv-2408.08240».exists_small_H_pisier_fbm_counterexample`
* `Papers.«arxiv-2408.08240».small_H_prop_one_b_gt`
* `Papers.«arxiv-2408.08240».exists_small_H_prop_one_b_counterexample`
* `Papers.«arxiv-2408.08240».small_H_theorem_two_gt`
* `Papers.«arxiv-2408.08240».exists_small_H_theorem_two_counterexample`

## Source correspondence

* `main.tex` (arXiv:2408.08240v1):
  * `\eqref{est_Pisier}` (lines 641–643) and line 278: `small_H_fbm_runningMax_gt`,
    `exists_small_H_pisier_fbm_counterexample`.
  * Proposition `\label{est_e_sup}`(b) (line 238): `small_H_prop_one_b_gt`,
    `exists_small_H_prop_one_b_counterexample`.
  * Theorem `\label{teo_prin_2}` (lines 183–195 and 489–504): `small_H_theorem_two_gt`,
    `exists_small_H_theorem_two_counterexample`.

-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2408_08240

section SmallHCounterexamples

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

private abbrev smallHParam : ℝ := 1 / 10000000

private def smallHGridSize : ℕ := (2 ^ 150) ^ 50

private lemma smallHGridSize_pos : 0 < smallHGridSize := by
  dsimp [smallHGridSize]; positivity

private instance instNonemptyFinSmallHGridSize : Nonempty (Fin smallHGridSize) :=
  Fin.pos_iff_nonempty.mp smallHGridSize_pos

private lemma smallHGridSize_cast_eq : (smallHGridSize : ℝ) = ((2 : ℝ) ^ 150) ^ 50 := by
  rw [smallHGridSize, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]

private def smallHGridTime (k : Fin smallHGridSize) : ℝ≥0 :=
  ⟨1 / 2 + (k : ℝ) / (2 * (smallHGridSize : ℝ)), by
    have := smallHGridSize_pos; positivity⟩

private def smallHGridMeasure : Measure (Fin (smallHGridSize + 1) → ℝ) :=
  Measure.pi fun _ ↦ gaussianReal 0 1

private def smallHGridScale (k : Fin smallHGridSize) : ℝ :=
  (smallHGridTime k : ℝ) ^ smallHParam

private def smallHGridComparison (k : Fin smallHGridSize)
    (g : Fin (smallHGridSize + 1) → ℝ) : ℝ :=
  smallHGridScale k * (√5 / 3 * g 0 + 2 / 3 * g k.succ)

private lemma memLp_two_of_hasGaussianLaw {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {X : α → ℝ} (hX : HasGaussianLaw X μ) :
    MemLp X 2 μ := by
  have hmv := hX.isGaussian_map.map_eq_gaussianReal (.id ℝ ℝ)
  change Measure.map id (Measure.map X μ) = _ at hmv
  rw [Measure.map_id] at hmv
  exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable hX.aemeasurable).mp
    (by rw [hmv]; exact memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top)

private lemma integrable_of_hasGaussianLaw {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {X : α → ℝ} (hX : HasGaussianLaw X μ) :
    Integrable X μ :=
  (memLp_two_of_hasGaussianLaw hX).integrable one_le_two

private lemma neg_two_mul_div_exp_le_foldedNormal_tail {c : ℝ} (hc : 1 ≤ c) :
    Real.exp (-c ^ 2 / 2) / (√(2 * Real.pi) * (c + 1)) ≤
      (gaussianReal 0 1).real {x : ℝ | c < x} := by
  have hmills : (c / (c ^ 2 + 1)) * (Real.exp (-c ^ 2 / 2) / √(2 * Real.pi)) ≤
      (gaussianReal 0 1).real (Set.Ioi c) := by
    have hdiv := ProbabilityTheory.div_add_one_lt_millsRatio c
    rw [ProbabilityTheory.millsRatio_def, lt_div_iff₀ (gaussianPDFReal_pos 0 1 c one_ne_zero),
      TauCeti.Probability.gaussianPDFReal_zero_one] at hdiv
    rw [← ProbabilityTheory.gaussianQ_eq_measureReal_Ioi,
      show Real.exp (-c ^ 2 / 2) / √(2 * Real.pi) =
        (√(2 * Real.pi))⁻¹ * Real.exp (-(c ^ 2 / 2)) by ring_nf]
    exact hdiv.le
  have h_eq : {x : ℝ | c < x} = Set.Ioi c := by ext x; simp
  have h1 : Real.exp (-c ^ 2 / 2) / (√(2 * Real.pi) * (c + 1)) ≤
      (c / (c ^ 2 + 1)) * (Real.exp (-c ^ 2 / 2) / √(2 * Real.pi)) := by
    have hc1_pos : 0 < c + 1 := by linarith
    have hc2_pos : 0 < c ^ 2 + 1 := by positivity
    have hlhs : Real.exp (-c ^ 2 / 2) / (√(2 * Real.pi) * (c + 1)) =
        (1 / (c + 1)) * (Real.exp (-c ^ 2 / 2) / √(2 * Real.pi)) := by
      field_simp
    rw [hlhs]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_div_iff₀ hc1_pos hc2_pos, one_mul]
    nlinarith [sq_nonneg (c - 1)]
  calc Real.exp (-c ^ 2 / 2) / (√(2 * Real.pi) * (c + 1))
      ≤ (c / (c ^ 2 + 1)) * (Real.exp (-c ^ 2 / 2) / √(2 * Real.pi)) := h1
    _ ≤ (gaussianReal 0 1).real (Set.Ioi c) := hmills
    _ = (gaussianReal 0 1).real {x : ℝ | c < x} := by rw [h_eq]

private lemma smallHGridTime_mem (k : Fin smallHGridSize) :
    smallHGridTime k ∈ Icc (0 : ℝ≥0) 1 ∧ (1 / 2 : ℝ) ≤ (smallHGridTime k : ℝ) := by
  have hM_pos := smallHGridSize_pos
  have ht_coe : (smallHGridTime k : ℝ) = 1 / 2 + (k : ℝ) / (2 * (smallHGridSize : ℝ)) := rfl
  refine ⟨⟨zero_le, NNReal.coe_le_one.mp ?_⟩, ?_⟩
  · rw [ht_coe]
    have hk : (k : ℝ) ≤ smallHGridSize := by exact_mod_cast (Fin.is_lt k).le
    have hM : (0 : ℝ) < smallHGridSize := Nat.cast_pos.mpr hM_pos
    have hdiv : (k : ℝ) / (2 * (smallHGridSize : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
    linarith
  · rw [ht_coe]
    have hM : (0 : ℝ) < smallHGridSize := Nat.cast_pos.mpr hM_pos
    linarith [show (0 : ℝ) ≤ (k : ℝ) / (2 * (smallHGridSize : ℝ)) by positivity]

private lemma pow_99_100_le_half : (99 / 100 : ℝ) ^ 100 ≤ 1 / 2 := by
  have hle_exp : (99 / 100 : ℝ) ≤ Real.exp (-1 / 100 : ℝ) := by
    linarith [Real.add_one_le_exp (-1 / 100 : ℝ)]
  have hpow : (99 / 100 : ℝ) ^ 100 ≤ Real.exp (-1 : ℝ) := by
    calc (99 / 100 : ℝ) ^ 100
        ≤ (Real.exp (-1 / 100 : ℝ)) ^ 100 := pow_le_pow_left₀ (by norm_num) hle_exp 100
      _ = Real.exp (100 * (-1 / 100 : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ = Real.exp (-1 : ℝ) := by norm_num
  have hexp1 : Real.exp (-1 : ℝ) < 1 / 2 := by
    rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)]
    linarith [Real.exp_one_gt_d9]
  exact hpow.trans hexp1.le

private lemma smallHGridScale_bounds (k : Fin smallHGridSize) :
    0 < smallHGridScale k ∧ (99 / 100 : ℝ) ≤ smallHGridScale k ∧ smallHGridScale k ≤ 1 := by
  obtain ⟨ht_mem, ht_ge⟩ := smallHGridTime_mem k
  have hpos : 0 < smallHGridScale k := Real.rpow_pos_of_pos (by linarith) smallHParam
  have hle1 : smallHGridScale k ≤ 1 :=
    Real.rpow_le_one (smallHGridTime k).coe_nonneg (NNReal.coe_le_one.mpr ht_mem.2) (by norm_num)
  have h1 : (99 / 100 : ℝ) ^ (10000000 : ℝ) ≤ 1 / 2 := by
    calc (99 / 100 : ℝ) ^ (10000000 : ℝ)
        ≤ (99 / 100 : ℝ) ^ (100 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      _ = (99 / 100 : ℝ) ^ (100 : ℕ) := by norm_cast
      _ ≤ 1 / 2 := pow_99_100_le_half
  have h12 : (99 / 100 : ℝ) ≤ (1 / 2 : ℝ) ^ smallHParam := by
    calc (99 / 100 : ℝ) = ((99 / 100 : ℝ) ^ (10000000 : ℝ)) ^ smallHParam := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num [smallHParam]
      _ ≤ (1 / 2 : ℝ) ^ smallHParam := Real.rpow_le_rpow (by positivity) h1 (by positivity)
  exact ⟨hpos, h12.trans (Real.rpow_le_rpow (by norm_num) ht_ge (by positivity)), hle1⟩

private lemma isGaussianProcess_and_mean_smallHGrid :
    IsProbabilityMeasure smallHGridMeasure ∧
      IsGaussianProcess smallHGridComparison smallHGridMeasure ∧
      ∀ k : Fin smallHGridSize, ∫ g, smallHGridComparison k g ∂smallHGridMeasure = 0 := by
  let M := smallHGridSize
  let μM := smallHGridMeasure
  have hprob : IsProbabilityMeasure μM := by dsimp [μM, smallHGridMeasure]; infer_instance
  have hcoord : iIndepFun (fun (m : Fin (M + 1)) (g : Fin (M + 1) → ℝ) ↦ g m) μM :=
    iIndepFun_pi (μ := fun _ : Fin (M + 1) ↦ (gaussianReal 0 1 : Measure ℝ))
      (X := fun _ x ↦ x) (fun _ ↦ aemeasurable_id)
  have hcoord_law (m : Fin (M + 1)) :
      HasLaw (fun g : Fin (M + 1) → ℝ ↦ g m) (gaussianReal 0 1) μM :=
    ⟨(measurable_pi_apply m).aemeasurable,
      (measurePreserving_eval (fun _ : Fin (M + 1) ↦ (gaussianReal 0 1 : Measure ℝ)) m).map_eq⟩
  have hcoord_gauss (m : Fin (M + 1)) :
      HasGaussianLaw (fun g : Fin (M + 1) → ℝ ↦ g m) μM :=
    ⟨(measurable_pi_apply m).aemeasurable, by rw [(hcoord_law m).map_eq]; infer_instance⟩
  have hZM_gauss : IsGaussianProcess smallHGridComparison μM := by
    have hpi : IsGaussianProcess (fun (m : Fin (M + 1)) (g : Fin (M + 1) → ℝ) ↦ g m) μM := by
      refine ⟨fun I ↦ ⟨AEMeasurable.of_eval (fun i ↦ (measurable_pi_apply i.1).aemeasurable),
        isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩⟩
      let c : I → ℝ := fun i ↦ L (Pi.single i 1)
      have hL_eq (x : I → ℝ) : L x = ∑ i : I, c i * x i := by
        have hx : x = ∑ i : I, x i • Pi.single i (1 : ℝ) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hx, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
      have hcomp : (fun g : Fin (M + 1) → ℝ ↦ L (I.restrict (fun m ↦ g m))) =
          fun g ↦ ∑ i : I, c i * g i.1 := by
        ext g; simp [Finset.restrict_def, hL_eq]
      rw [Measure.map_map L.continuous.measurable
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)]
      change ∃ m v, Measure.map (fun g : Fin (M + 1) → ℝ ↦ L (I.restrict (fun m ↦ g m))) μM =
        gaussianReal m v
      rw [hcomp]
      have hindep : ProbabilityTheory.iIndepFun
          (fun i : I ↦ fun g : Fin (M + 1) → ℝ ↦ c i * g i.1) μM :=
        (hcoord.precomp Subtype.val_injective).comp (fun i x ↦ c i * x)
          (fun _ ↦ measurable_const.mul measurable_id)
      have hgauss_i (i : I) : HasGaussianLaw (fun g : Fin (M + 1) → ℝ ↦ c i * g i.1) μM := by
        refine ⟨(measurable_const.mul (measurable_pi_apply i.1)).aemeasurable, ?_⟩
        have hcomp_i : (fun g : Fin (M + 1) → ℝ ↦ c i * g i.1) =
            (fun x : ℝ ↦ c i * x) ∘ (fun g : Fin (M + 1) → ℝ ↦ g i.1) := rfl
        rw [hcomp_i,
          ← Measure.map_map (f := fun g : Fin (M + 1) → ℝ ↦ g i.1) (g := fun x : ℝ ↦ c i * x)
            (by fun_prop) (measurable_pi_apply i.1),
          (hcoord_law i.1).map_eq, gaussianReal_map_const_mul]
        infer_instance
      have hsum_law : HasGaussianLaw (fun g : Fin (M + 1) → ℝ ↦ ∑ i : I, c i * g i.1) μM :=
        hindep.hasGaussianLaw_fun_sum hgauss_i
      exact ⟨_, _, by simpa using hsum_law.isGaussian_map.map_eq_gaussianReal (.id ℝ ℝ)⟩
    have hZ_sum : IsGaussianProcess
        (fun (k : Fin M) (g : Fin (M + 1) → ℝ) ↦ √5 / 3 * g 0 + 2 / 3 * g k.succ) μM :=
      hpi.of_isGaussianProcess fun k ↦
        ⟨{0, k.succ}, (√5 / 3 : ℝ) • ContinuousLinearMap.proj ⟨0, by simp⟩ +
          (2 / 3 : ℝ) • ContinuousLinearMap.proj ⟨k.succ, by simp⟩, fun g ↦ by
            change (√5 / 3) * (({0, k.succ} : Finset _).restrict g ⟨0, by simp⟩) +
              (2 / 3) * (({0, k.succ} : Finset _).restrict g ⟨k.succ, by simp⟩) = _
            simp [Finset.restrict_def]⟩
    exact hZ_sum.smul smallHGridScale
  refine ⟨hprob, hZM_gauss, fun k ↦ ?_⟩
  change ∫ g, smallHGridScale k * (√5 / 3 * g 0 + 2 / 3 * g k.succ) ∂μM = 0
  have h0 := (hcoord_law 0).integral_eq
  have hk := (hcoord_law k.succ).integral_eq
  rw [integral_id_gaussianReal] at h0 hk
  have hint0 : Integrable (fun g : Fin (M + 1) → ℝ ↦ g 0) μM :=
    integrable_of_hasGaussianLaw (hcoord_gauss 0)
  have hintk : Integrable (fun g : Fin (M + 1) → ℝ ↦ g k.succ) μM :=
    integrable_of_hasGaussianLaw (hcoord_gauss k.succ)
  have hadd : ∫ g : Fin (M + 1) → ℝ,
      (smallHGridScale k * (√5 / 3 * g 0) + smallHGridScale k * (2 / 3 * g k.succ)) ∂μM =
      smallHGridScale k * (√5 / 3 * ∫ g, g 0 ∂μM) +
        smallHGridScale k * (2 / 3 * ∫ g, g k.succ ∂μM) := by
    rw [integral_add ((hint0.const_mul _).const_mul _) ((hintk.const_mul _).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  calc ∫ g, smallHGridScale k * (√5 / 3 * g 0 + 2 / 3 * g k.succ) ∂μM
      = ∫ g, (smallHGridScale k * (√5 / 3 * g 0) +
          smallHGridScale k * (2 / 3 * g k.succ)) ∂μM := by congr 1; ext g; ring
    _ = 0 := by rw [hadd, h0, hk]; ring

private lemma smallHGrid_second_moments
    (hB : IsFractionalBrownianMotion smallHParam B P) :
    (∀ k : Fin smallHGridSize,
      ∫ g, (smallHGridComparison k g) ^ 2 ∂smallHGridMeasure =
        ∫ ω, (B (smallHGridTime k) ω) ^ 2 ∂P) ∧
    (∀ j k : Fin smallHGridSize,
      ∫ g, (smallHGridComparison j g - smallHGridComparison k g) ^ 2 ∂smallHGridMeasure ≤
        ∫ ω, (B (smallHGridTime j) ω - B (smallHGridTime k) ω) ^ 2 ∂P) := by
  let M := smallHGridSize
  let μM := smallHGridMeasure
  have : IsProbabilityMeasure μM := isGaussianProcess_and_mean_smallHGrid.1
  have hH : smallHParam ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num [smallHParam], by norm_num [smallHParam]⟩
  have hcoord : iIndepFun (fun (m : Fin (M + 1)) (g : Fin (M + 1) → ℝ) ↦ g m) μM :=
    iIndepFun_pi (μ := fun _ : Fin (M + 1) ↦ (gaussianReal 0 1 : Measure ℝ))
      (X := fun _ x ↦ x) (fun _ ↦ aemeasurable_id)
  have hcoord_law (m : Fin (M + 1)) :
      HasLaw (fun g : Fin (M + 1) → ℝ ↦ g m) (gaussianReal 0 1) μM :=
    ⟨(measurable_pi_apply m).aemeasurable,
      (measurePreserving_eval (fun _ : Fin (M + 1) ↦ (gaussianReal 0 1 : Measure ℝ)) m).map_eq⟩
  have hcoordM_memLp (m : Fin (M + 1)) : MemLp (fun g : Fin (M + 1) → ℝ ↦ g m) 2 μM :=
    (memLp_map_measure_iff measurable_id.aestronglyMeasurable
      (measurable_pi_apply m).aemeasurable).mp
      (by rw [(hcoord_law m).map_eq]; exact memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top)
  have hcoord_sq (m : Fin (M + 1)) : ∫ g : Fin (M + 1) → ℝ, (g m) ^ 2 ∂μM = 1 := by
    have hint : ∫ y : ℝ, y ^ 2 ∂Measure.map (fun g : Fin (M + 1) → ℝ ↦ g m) μM =
        ∫ g : Fin (M + 1) → ℝ, (g m) ^ 2 ∂μM :=
      integral_map (measurable_pi_apply m).aemeasurable
        (measurable_id.pow_const 2).aestronglyMeasurable
    rw [(hcoord_law m).map_eq, TauCeti.Probability.integral_sq_gaussianReal] at hint
    norm_num at hint
    exact hint.symm
  have hcoord_prod {m n : Fin (M + 1)} (hmn : m ≠ n) :
      ∫ g : Fin (M + 1) → ℝ, g m * g n ∂μM = 0 := by
    have hprod : ∫ g : Fin (M + 1) → ℝ, g m * g n ∂μM =
        (∫ g : Fin (M + 1) → ℝ, g m ∂μM) * ∫ g : Fin (M + 1) → ℝ, g n ∂μM :=
      (hcoord.indepFun hmn).integral_mul_eq_mul_integral
        (measurable_pi_apply m).aestronglyMeasurable (measurable_pi_apply n).aestronglyMeasurable
    have hm0 : ∫ g : Fin (M + 1) → ℝ, g m ∂μM = 0 := by
      rw [(hcoord_law m).integral_eq, integral_id_gaussianReal]
    rw [hprod, hm0, zero_mul]
  refine ⟨fun k ↦ ?_, fun j k ↦ ?_⟩
  · have h0k : (0 : Fin (M + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
    have hi0 : Integrable (fun g : Fin (M + 1) → ℝ ↦ (g 0) ^ 2) μM :=
      (hcoordM_memLp 0).integrable_sq
    have hik : Integrable (fun g : Fin (M + 1) → ℝ ↦ (g k.succ) ^ 2) μM :=
      (hcoordM_memLp k.succ).integrable_sq
    have hi0k : Integrable (fun g : Fin (M + 1) → ℝ ↦ g 0 * g k.succ) μM :=
      (hcoord.indepFun h0k).integrable_mul
        ((hcoordM_memLp 0).integrable one_le_two) ((hcoordM_memLp k.succ).integrable one_le_two)
    have hexp : (fun g : Fin (M + 1) → ℝ ↦ (smallHGridComparison k g) ^ 2) =
        fun g ↦ ((smallHGridScale k) ^ 2 * (5 / 9 : ℝ) * (g 0) ^ 2 +
          (smallHGridScale k) ^ 2 * (4 * √5 / 9) * (g 0 * g k.succ)) +
          (smallHGridScale k) ^ 2 * (4 / 9 : ℝ) * (g k.succ) ^ 2 := by
      ext g; dsimp [smallHGridComparison]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
    have hint12 : Integrable (fun g : Fin (M + 1) → ℝ ↦
        (smallHGridScale k) ^ 2 * (5 / 9 : ℝ) * (g 0) ^ 2 +
          (smallHGridScale k) ^ 2 * (4 * √5 / 9) * (g 0 * g k.succ)) μM :=
      (hi0.const_mul _).add (hi0k.const_mul _)
    rw [hexp, integral_add hint12 (hik.const_mul _),
      integral_add (hi0.const_mul _) (hi0k.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, hcoord_sq 0, hcoord_sq k.succ,
      hcoord_prod h0k, mul_zero, add_zero, mul_one, mul_one,
      integral_sq_fbm hB hH (smallHGridTime k)]
    have hsum : (smallHGridScale k) ^ 2 * (5 / 9 : ℝ) + (smallHGridScale k) ^ 2 * (4 / 9 : ℝ) =
        (smallHGridScale k) ^ 2 := by ring
    rw [hsum]; dsimp [smallHGridScale]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (smallHGridTime k).coe_nonneg]
    ring_nf
  · rcases eq_or_ne j k with rfl | hjk
    · simp
    · have h0j : (0 : Fin (M + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
      have h0k : (0 : Fin (M + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
      have hjk' : j.succ ≠ k.succ := fun h ↦ hjk (Fin.succ_inj.mp h)
      have hi0 : Integrable (fun g : Fin (M + 1) → ℝ ↦ (g 0) ^ 2) μM :=
        (hcoordM_memLp 0).integrable_sq
      have hij : Integrable (fun g : Fin (M + 1) → ℝ ↦ (g j.succ) ^ 2) μM :=
        (hcoordM_memLp j.succ).integrable_sq
      have hik : Integrable (fun g : Fin (M + 1) → ℝ ↦ (g k.succ) ^ 2) μM :=
        (hcoordM_memLp k.succ).integrable_sq
      have hi0j : Integrable (fun g : Fin (M + 1) → ℝ ↦ g 0 * g j.succ) μM :=
        (hcoord.indepFun h0j).integrable_mul
          ((hcoordM_memLp 0).integrable one_le_two) ((hcoordM_memLp j.succ).integrable one_le_two)
      have hi0k : Integrable (fun g : Fin (M + 1) → ℝ ↦ g 0 * g k.succ) μM :=
        (hcoord.indepFun h0k).integrable_mul
          ((hcoordM_memLp 0).integrable one_le_two) ((hcoordM_memLp k.succ).integrable one_le_two)
      have hijk : Integrable (fun g : Fin (M + 1) → ℝ ↦ g j.succ * g k.succ) μM :=
        (hcoord.indepFun hjk').integrable_mul
          ((hcoordM_memLp j.succ).integrable one_le_two)
          ((hcoordM_memLp k.succ).integrable one_le_two)
      let σj := smallHGridScale j
      let σk := smallHGridScale k
      have hexp : (fun g : Fin (M + 1) → ℝ ↦
          (smallHGridComparison j g - smallHGridComparison k g) ^ 2) =
          fun g ↦ ((((5 / 9 : ℝ) * (σj - σk) ^ 2 * (g 0) ^ 2 +
            (4 / 9 : ℝ) * σj ^ 2 * (g j.succ) ^ 2) +
            (4 / 9 : ℝ) * σk ^ 2 * (g k.succ) ^ 2) +
            (4 * √5 / 9 * (σj - σk) * σj * (g 0 * g j.succ) -
            4 * √5 / 9 * (σj - σk) * σk * (g 0 * g k.succ))) -
            (8 / 9 : ℝ) * σj * σk * (g j.succ * g k.succ) := by
        ext g; dsimp [smallHGridComparison, σj, σk]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
      have ha : Integrable (fun g : Fin (M + 1) → ℝ ↦
          (5 / 9 : ℝ) * (σj - σk) ^ 2 * (g 0) ^ 2 +
            (4 / 9 : ℝ) * σj ^ 2 * (g j.succ) ^ 2) μM :=
        (hi0.const_mul _).add (hij.const_mul _)
      have hb : Integrable (fun g : Fin (M + 1) → ℝ ↦
          ((5 / 9 : ℝ) * (σj - σk) ^ 2 * (g 0) ^ 2 +
            (4 / 9 : ℝ) * σj ^ 2 * (g j.succ) ^ 2) +
            (4 / 9 : ℝ) * σk ^ 2 * (g k.succ) ^ 2) μM :=
        ha.add (hik.const_mul _)
      have hc : Integrable (fun g : Fin (M + 1) → ℝ ↦
          4 * √5 / 9 * (σj - σk) * σj * (g 0 * g j.succ) -
            4 * √5 / 9 * (σj - σk) * σk * (g 0 * g k.succ)) μM :=
        (hi0j.const_mul _).sub (hi0k.const_mul _)
      have hint_sub : ∫ g, ((((5 / 9 : ℝ) * (σj - σk) ^ 2 * (g 0) ^ 2 +
            (4 / 9 : ℝ) * σj ^ 2 * (g j.succ) ^ 2) +
            (4 / 9 : ℝ) * σk ^ 2 * (g k.succ) ^ 2) +
            (4 * √5 / 9 * (σj - σk) * σj * (g 0 * g j.succ) -
            4 * √5 / 9 * (σj - σk) * σk * (g 0 * g k.succ))) -
            (8 / 9 : ℝ) * σj * σk * (g j.succ * g k.succ) ∂μM =
          (∫ g, ((((5 / 9 : ℝ) * (σj - σk) ^ 2 * (g 0) ^ 2 +
            (4 / 9 : ℝ) * σj ^ 2 * (g j.succ) ^ 2) +
            (4 / 9 : ℝ) * σk ^ 2 * (g k.succ) ^ 2) +
            (4 * √5 / 9 * (σj - σk) * σj * (g 0 * g j.succ) -
            4 * √5 / 9 * (σj - σk) * σk * (g 0 * g k.succ))) ∂μM) -
            ∫ g, (8 / 9 : ℝ) * σj * σk * (g j.succ * g k.succ) ∂μM :=
        integral_sub (hb.add hc) (hijk.const_mul _)
      have hint_hc : ∫ g, (4 * √5 / 9 * (σj - σk) * σj * (g 0 * g j.succ) -
            4 * √5 / 9 * (σj - σk) * σk * (g 0 * g k.succ)) ∂μM = 0 := by
        rw [integral_sub (hi0j.const_mul _) (hi0k.const_mul _),
          integral_const_mul, integral_const_mul,
          hcoord_prod h0j, hcoord_prod h0k, mul_zero, mul_zero, sub_zero]
      have hint_ijk : ∫ g, (8 / 9 : ℝ) * σj * σk * (g j.succ * g k.succ) ∂μM = 0 := by
        rw [integral_const_mul, hcoord_prod hjk', mul_zero]
      have hsub_sq : ∫ g, (smallHGridComparison j g - smallHGridComparison k g) ^ 2 ∂μM =
          (5 / 9 : ℝ) * (σj - σk) ^ 2 + (4 / 9 : ℝ) * (σj ^ 2 + σk ^ 2) := by
        rw [hexp, hint_sub, integral_add hb hc, hint_hc, hint_ijk, add_zero, sub_zero,
          integral_add ha (hik.const_mul _), integral_add (hi0.const_mul _) (hij.const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul,
          hcoord_sq 0, hcoord_sq j.succ, hcoord_sq k.succ, mul_one, mul_one, mul_one]
        ring
      rw [hsub_sq, hB.integral_sub_sq hH.1.ne' (smallHGridTime k) (smallHGridTime j), abs_sub_comm]
      have hM_pos : 0 < M := smallHGridSize_pos
      have hdiff_ge : (1 : ℝ) / (2 * (M : ℝ)) ≤
          |(smallHGridTime k : ℝ) - (smallHGridTime j : ℝ)| := by
        have hnat_ge : (1 : ℝ) ≤ |(k : ℝ) - (j : ℝ)| := by
          rcases lt_trichotomy (j : ℕ) (k : ℕ) with hlt | heq | hgt
          · have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
            rw [abs_of_nonneg (by linarith)]; linarith
          · exact False.elim (hjk (Fin.ext heq))
          · have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
            rw [abs_of_nonpos (by linarith)]; linarith
        have hM_real : (0 : ℝ) < 2 * (M : ℝ) := by positivity
        have heq_sub : (smallHGridTime k : ℝ) - (smallHGridTime j : ℝ) =
            ((k : ℝ) - (j : ℝ)) / (2 * (M : ℝ)) := by
          change (1 / 2 + (k : ℝ) / (2 * (M : ℝ))) - (1 / 2 + (j : ℝ) / (2 * (M : ℝ))) = _
          ring
        rw [heq_sub, abs_div, abs_of_pos hM_real]
        exact div_le_div_of_nonneg_right hnat_ge hM_real.le
      have hpow_ge : (99 / 100 : ℝ) ≤
          |(smallHGridTime k : ℝ) - (smallHGridTime j : ℝ)| ^ (2 * smallHParam) := by
        have h2M_le : 2 * (M : ℝ) ≤ ((2 : ℝ) ^ 151) ^ 50 := by
          rw [show (M : ℝ) = ((2 : ℝ) ^ 150) ^ 50 from smallHGridSize_cast_eq]
          have h2_50 : (2 : ℝ) ≤ (2 : ℝ) ^ 50 := by
            simpa using pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (by norm_num : 1 ≤ 50)
          calc 2 * ((2 : ℝ) ^ 150) ^ 50
              ≤ (2 : ℝ) ^ 50 * ((2 : ℝ) ^ 150) ^ 50 :=
                mul_le_mul_of_nonneg_right h2_50 (by positivity)
            _ = (2 * (2 : ℝ) ^ 150) ^ 50 := (mul_pow _ _ 50).symm
            _ = ((2 : ℝ) ^ 151) ^ 50 := by rw [← pow_succ']
        have hinv_le : (1 : ℝ) / ((2 : ℝ) ^ 151) ^ 50 ≤ (1 : ℝ) / (2 * (M : ℝ)) :=
          one_div_le_one_div_of_le (by positivity) h2M_le
        have h2 : (99 / 100 : ℝ) ^ (5000000 : ℝ) ≤ (1 : ℝ) / ((2 : ℝ) ^ 151) ^ 50 := by
          have hstep151 : (((99 / 100 : ℝ) ^ 100) ^ 151) ^ 50 ≤ ((1 / 2 : ℝ) ^ 151) ^ 50 :=
            pow_le_pow_left₀ (by positivity)
              (pow_le_pow_left₀ (by positivity) pow_99_100_le_half 151) 50
          have hexp_eq : (((99 / 100 : ℝ) ^ 100) ^ 151) ^ 50 = (99 / 100 : ℝ) ^ (755000 : ℝ) := by
            rw [show (755000 : ℝ) = ((100 : ℕ) : ℝ) * (((151 : ℕ) : ℝ) * ((50 : ℕ) : ℝ)) by
              norm_num, Real.rpow_mul (by norm_num), Real.rpow_mul (by positivity),
              Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]
          have hinv_eq : ((1 / 2 : ℝ) ^ 151) ^ 50 = (1 : ℝ) / ((2 : ℝ) ^ 151) ^ 50 := by
            rw [one_div_pow, one_div_pow]
          calc (99 / 100 : ℝ) ^ (5000000 : ℝ)
              ≤ (99 / 100 : ℝ) ^ (755000 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
            _ = (((99 / 100 : ℝ) ^ 100) ^ 151) ^ 50 := hexp_eq.symm
            _ ≤ (1 : ℝ) / ((2 : ℝ) ^ 151) ^ 50 := hstep151.trans_eq hinv_eq
        have h99 : (99 / 100 : ℝ) ≤
            ((1 : ℝ) / ((2 : ℝ) ^ 151) ^ 50) ^ (2 * smallHParam) := by
          calc (99 / 100 : ℝ)
              = ((99 / 100 : ℝ) ^ (5000000 : ℝ)) ^ (2 * smallHParam) := by
                rw [← Real.rpow_mul (by norm_num)]; norm_num [smallHParam]
            _ ≤ ((1 : ℝ) / ((2 : ℝ) ^ 151) ^ 50) ^ (2 * smallHParam) :=
                Real.rpow_le_rpow (by positivity) h2 (by positivity)
        exact h99.trans
          (Real.rpow_le_rpow (by positivity) (hinv_le.trans hdiff_ge) (by positivity))
      obtain ⟨hj0, hj99, hj1⟩ := smallHGridScale_bounds j
      obtain ⟨hk0, hk99, hk1⟩ := smallHGridScale_bounds k
      have hdiff_σ : (σj - σk) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
        have habs : |σj - σk| ≤ 1 / 100 := by
          rw [abs_sub_le_iff]; dsimp [σj, σk]; constructor <;> linarith
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hsq_sum : σj ^ 2 + σk ^ 2 ≤ 2 := by dsimp [σj, σk]; nlinarith
      linarith

private lemma measurable_sup'_eval {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω ↦ s.sup' hs (fun i ↦ f i ω)) := by
  have h : Measurable (s.sup' hs f) :=
    Finset.sup'_induction hs f (p := Measurable) (fun _ ha _ hb ↦ ha.sup hb) hf
  convert h using 1; ext ω; simp [Finset.sup'_apply]

private lemma smallHGrid_expectation_gt :
    (48 : ℝ) < ∫ g, max 0 (univ.sup' univ_nonempty (fun k ↦ smallHGridComparison k g))
      ∂smallHGridMeasure := by
  obtain ⟨hprob, hZM_gauss, _⟩ := isGaussianProcess_and_mean_smallHGrid
  have hcoord_law (m : Fin (smallHGridSize + 1)) :
      HasLaw (fun g : Fin (smallHGridSize + 1) → ℝ ↦ g m) (gaussianReal 0 1) smallHGridMeasure :=
    ⟨(measurable_pi_apply m).aemeasurable,
      (measurePreserving_eval
        (fun _ : Fin (smallHGridSize + 1) ↦ (gaussianReal 0 1 : Measure ℝ)) m).map_eq⟩
  have hmeas_sup :
      Measurable (fun g : Fin (smallHGridSize + 1) → ℝ ↦
        univ.sup' univ_nonempty (fun k ↦ smallHGridComparison k g)) :=
    measurable_sup'_eval univ univ_nonempty fun k _ ↦
      measurable_const.mul ((measurable_const.mul (measurable_pi_apply 0)).add
        (measurable_const.mul (measurable_pi_apply k.succ)))
  have hcomp_sub :
      {g : Fin (smallHGridSize + 1) → ℝ |
          univ.sup' univ_nonempty (fun k ↦ smallHGridComparison k g) ≤ 54} ⊆
        {g : Fin (smallHGridSize + 1) → ℝ | g 0 < -2} ∪
          {g : Fin (smallHGridSize + 1) → ℝ | ∀ k : Fin smallHGridSize, g k.succ ≤ 85} := by
    intro g hg
    by_cases hg0 : g 0 < -2
    · exact Or.inl hg0
    · refine Or.inr fun k ↦ ?_
      have hge0 : (-2 : ℝ) ≤ g 0 := not_lt.mp hg0
      have hzk : smallHGridScale k * (√5 / 3 * g 0 + 2 / 3 * g k.succ) ≤ 54 :=
        (Finset.le_sup' (fun k ↦ smallHGridComparison k g) (Finset.mem_univ k)).trans hg
      have hsqrt5 : √5 ≤ 9 / 4 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 4)]
        exact Real.sqrt_le_sqrt (by norm_num)
      obtain ⟨hk_pos, hk_lb, _⟩ := smallHGridScale_bounds k
      by_contra hgt
      rw [not_le] at hgt
      have h1 : -(9 / 2 : ℝ) ≤ √5 * g 0 := by
        rcases le_or_gt 0 (g 0) with h0p | h0n
        · linarith [mul_nonneg (Real.sqrt_nonneg 5) h0p]
        · have hle := mul_le_mul_of_nonneg_right hsqrt5 (neg_nonneg.mpr h0n.le)
          nlinarith
      have hlin : (331 / 6 : ℝ) ≤ √5 / 3 * g 0 + 2 / 3 * g k.succ := by linarith
      have hmul : (99 / 100 : ℝ) * (331 / 6) ≤
          smallHGridScale k * (√5 / 3 * g 0 + 2 / 3 * g k.succ) :=
        mul_le_mul hk_lb hlin (by norm_num) hk_pos.le
      linarith
  have hg0_prob : smallHGridMeasure.real
      {g : Fin (smallHGridSize + 1) → ℝ | g 0 < -2} ≤ 1 / 20 := by
    have hmap : smallHGridMeasure.real {g : Fin (smallHGridSize + 1) → ℝ | g 0 < -2} =
        (gaussianReal 0 1).real (Set.Iio (-2)) := by
      rw [measureReal_def, measureReal_def]
      have hpre : {g : Fin (smallHGridSize + 1) → ℝ | g 0 < -2} =
          (fun g : Fin (smallHGridSize + 1) → ℝ ↦ g 0) ⁻¹' Set.Iio (-2) := rfl
      rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) measurableSet_Iio,
        (hcoord_law 0).map_eq]
    rw [hmap]
    have hsym : (gaussianReal 0 1).real (Set.Iio (-2)) =
        (gaussianReal 0 1).real (Set.Ioi 2) := by
      have hneg := gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1)
      rw [neg_zero] at hneg
      rw [measureReal_def, measureReal_def, ← hneg,
        Measure.map_apply measurable_neg measurableSet_Ioi]
      congr 2; ext x; simp [Set.mem_Iio]
    rw [hsym, ← ProbabilityTheory.gaussianQ_eq_measureReal_Ioi]
    have hmills := ProbabilityTheory.millsRatio_lt_inv (x := 2) (by norm_num)
    rw [ProbabilityTheory.millsRatio_def, div_lt_iff₀ (gaussianPDFReal_pos 0 1 2 one_ne_zero),
      TauCeti.Probability.gaussianPDFReal_zero_one] at hmills
    have hexp2 : Real.exp (-2 : ℝ) ≤ 1 / 7 := by
      rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos 2) (by norm_num), one_mul, one_mul]
      have he2 : (2.7182818283 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 2
      rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * 1 = 2 by norm_num] at he2
      linarith
    have hinv_s : (√(2 * Real.pi))⁻¹ ≤ 1 / 2 := by
      rw [← one_div, div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) two_pos, one_mul, one_mul]
      conv_lhs => rw [show (2 : ℝ) = √(2 ^ 2) from (Real.sqrt_sq zero_le_two).symm]
      exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
    rw [show -(2 ^ 2 / 2 : ℝ) = -2 by norm_num] at hmills
    nlinarith [mul_le_mul hinv_s hexp2 (Real.exp_pos (-2 : ℝ)).le (by norm_num)]
  have htail85 : Real.exp (-3650 : ℝ) ≤ (gaussianReal 0 1).real {x : ℝ | (85 : ℝ) < x} := by
    have h := neg_two_mul_div_exp_le_foldedNormal_tail (c := 85) (by norm_num)
    have hnum : Real.exp (-3644 : ℝ) ≤ Real.exp (-(85 : ℝ) ^ 2 / 2) :=
      Real.exp_le_exp.mpr (by norm_num)
    have hsqrt2pi : √(2 * Real.pi) ≤ 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_le_sqrt (by linarith [Real.pi_lt_d4])
    have he6 : (258 : ℝ) ≤ Real.exp 6 := by
      have h27 : (258 : ℝ) ≤ (2.7 : ℝ) ^ 6 := by norm_num
      have hexp1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (258 : ℝ) ≤ (2.7 : ℝ) ^ 6 := h27
        _ ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) hexp1 6
        _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
    have hden : √(2 * Real.pi) * (85 + 1) ≤ Real.exp 6 := by linarith
    have hexp_div : Real.exp (-3650 : ℝ) = Real.exp (-3644 : ℝ) / Real.exp 6 := by
      rw [← Real.exp_sub]; norm_num
    rw [hexp_div]
    exact (div_le_div₀ (Real.exp_pos _).le hnum (by positivity) hden).trans h
  have hprod_real_le : smallHGridMeasure.real
      {g : Fin (smallHGridSize + 1) → ℝ | ∀ k : Fin smallHGridSize, g k.succ ≤ 85} ≤
        (1 / 20 : ℝ) := by
    let Sset : Fin (smallHGridSize + 1) → Set ℝ := fun m ↦ if m = 0 then Set.univ else Set.Iic 85
    have hpi_eq :
        {g : Fin (smallHGridSize + 1) → ℝ | ∀ k : Fin smallHGridSize, g k.succ ≤ 85} =
          Set.univ.pi Sset := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, Sset]
      refine ⟨fun hg m ↦ ?_, fun hg k ↦ by simpa using hg k.succ⟩
      cases m using Fin.cases with
      | zero => simp
      | succ k => simp [hg k]
    have hprod_eq :
        smallHGridMeasure
            {g : Fin (smallHGridSize + 1) → ℝ | ∀ k : Fin smallHGridSize, g k.succ ≤ 85} =
          (gaussianReal 0 1 (Set.Iic 85)) ^ smallHGridSize := by
      dsimp only [smallHGridMeasure]
      rw [hpi_eq, Measure.pi_pi, Fin.prod_univ_succ]
      have h0 : Sset 0 = Set.univ := ite_eq_left rfl
      have hsucc (k : Fin smallHGridSize) : Sset k.succ = Set.Iic 85 :=
        ite_eq_right (Fin.succ_ne_zero k)
      rw [h0, measure_univ, one_mul]; simp [hsucc]
    rw [measureReal_def, hprod_eq, ENNReal.toReal_pow, ← measureReal_def]
    have hp_le : (gaussianReal 0 1).real (Set.Iic 85) ≤ Real.exp (-Real.exp (-3650 : ℝ)) := by
      have h_eq : (gaussianReal 0 1).real (Set.Iic 85) =
          1 - (gaussianReal 0 1).real {x : ℝ | (85 : ℝ) < x} := by
        rw [← Set.compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ]; rfl
      have h1 := Real.add_one_le_exp (-(gaussianReal 0 1).real {x : ℝ | (85 : ℝ) < x})
      have h2 := Real.exp_le_exp.mpr (neg_le_neg htail85)
      linarith
    refine (pow_le_pow_left₀ measureReal_nonneg hp_le smallHGridSize).trans ?_
    rw [← Real.exp_nat_mul, show (smallHGridSize : ℝ) * -Real.exp (-3650 : ℝ) =
        -((smallHGridSize : ℝ) * Real.exp (-3650 : ℝ)) by ring,
      Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 20),
      one_mul, one_mul]
    have h19_le : (19 : ℝ) ≤ (smallHGridSize : ℝ) * Real.exp (-3650 : ℝ) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos 3650)]
      have he_le4 : Real.exp 1 ≤ (2 : ℝ) ^ 2 := by linarith [Real.exp_one_lt_d9]
      have he73 : (Real.exp 1) ^ 73 ≤ (2 : ℝ) ^ 146 := by
        calc (Real.exp 1) ^ 73
            ≤ ((2 : ℝ) ^ 2) ^ 73 := pow_le_pow_left₀ (Real.exp_pos 1).le he_le4 73
          _ = (2 : ℝ) ^ 146 := by rw [← pow_mul]
      have he3650 : Real.exp 3650 ≤ ((2 : ℝ) ^ 146) ^ 50 := by
        rw [show (3650 : ℝ) = ((50 : ℕ) : ℝ) * (((73 : ℕ) : ℝ) * 1) by norm_num,
          Real.exp_nat_mul, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by positivity) he73 50
      have h19_pow : (19 : ℝ) ≤ ((2 : ℝ) ^ 4) ^ 50 := by
        calc (19 : ℝ) ≤ (2 : ℝ) ^ 4 * 2 := by norm_num
          _ ≤ (2 : ℝ) ^ 4 * ((2 : ℝ) ^ 4) ^ 49 :=
              mul_le_mul_of_nonneg_left
                (le_trans (by norm_num : (2 : ℝ) ≤ ((2 : ℝ) ^ 4) ^ 1)
                  (pow_le_pow_right₀ (by norm_num) (by norm_num : 1 ≤ 49)))
                (by positivity)
          _ = ((2 : ℝ) ^ 4) ^ 50 := (pow_succ' _ 49).symm
      calc (19 : ℝ) * Real.exp 3650
          ≤ ((2 : ℝ) ^ 4) ^ 50 * ((2 : ℝ) ^ 146) ^ 50 :=
            mul_le_mul h19_pow he3650 (Real.exp_pos _).le (by positivity)
        _ = ((2 : ℝ) ^ 4 * (2 : ℝ) ^ 146) ^ 50 := (mul_pow _ _ 50).symm
        _ = ((2 : ℝ) ^ 150) ^ 50 := by rw [← pow_add]
        _ = (smallHGridSize : ℝ) := smallHGridSize_cast_eq.symm
    linarith [Real.add_one_le_exp ((smallHGridSize : ℝ) * Real.exp (-3650 : ℝ))]
  have hprob_tail : (9 / 10 : ℝ) ≤ smallHGridMeasure.real
      {g | (54 : ℝ) < univ.sup' univ_nonempty (fun k ↦ smallHGridComparison k g)} := by
    have hu := (measureReal_mono hcomp_sub).trans
      (measureReal_union_le (μ := smallHGridMeasure)
        {g : Fin (smallHGridSize + 1) → ℝ | g 0 < -2}
        {g : Fin (smallHGridSize + 1) → ℝ | ∀ k : Fin smallHGridSize, g k.succ ≤ 85})
    have hcompl :
        smallHGridMeasure.real
            {g | (54 : ℝ) < univ.sup' univ_nonempty (fun k ↦ smallHGridComparison k g)} =
          1 - smallHGridMeasure.real
            {g | univ.sup' univ_nonempty (fun k ↦ smallHGridComparison k g) ≤ 54} := by
      have hset :
          {g : Fin (smallHGridSize + 1) → ℝ |
              (54 : ℝ) < univ.sup' univ_nonempty (fun k ↦ smallHGridComparison k g)} =
            {g : Fin (smallHGridSize + 1) → ℝ |
              univ.sup' univ_nonempty (fun k ↦ smallHGridComparison k g) ≤ 54}ᶜ := by
        ext g; simp [not_le]
      rw [hset, measureReal_compl (measurableSet_le hmeas_sup measurable_const), probReal_univ]
    linarith
  let S : Set (Fin (smallHGridSize + 1) → ℝ) :=
    {g | (54 : ℝ) < univ.sup' univ_nonempty (fun k ↦ smallHGridComparison k g)}
  have hSm : MeasurableSet S := measurableSet_lt measurable_const hmeas_sup
  have hsup_int : Integrable
      (fun g ↦ univ.sup' univ_nonempty (fun k ↦ smallHGridComparison k g)) smallHGridMeasure :=
    integrable_sup'_of_integrable univ_nonempty fun k _ ↦
      integrable_of_hasGaussianLaw (hZM_gauss.hasGaussianLaw_eval k)
  have hint1 : Integrable
      (fun g ↦ max 0 (univ.sup' univ_nonempty (fun k ↦ smallHGridComparison k g)))
      smallHGridMeasure :=
    (integrable_zero _ _ _).sup hsup_int
  have hset_le : ∫ _g in S, (54 : ℝ) ∂smallHGridMeasure ≤
      ∫ g in S, max 0 (univ.sup' univ_nonempty (fun k ↦ smallHGridComparison k g))
        ∂smallHGridMeasure :=
    setIntegral_mono_on (integrableOn_const (hs := measure_ne_top smallHGridMeasure S))
      hint1.integrableOn hSm fun g hg ↦ le_max_of_le_right (le_of_lt hg)
  have hS_le :
      ∫ g in S, max 0 (univ.sup' univ_nonempty (fun k ↦ smallHGridComparison k g))
          ∂smallHGridMeasure ≤
        ∫ g, max 0 (univ.sup' univ_nonempty (fun k ↦ smallHGridComparison k g))
          ∂smallHGridMeasure :=
    setIntegral_le_integral hint1 (Eventually.of_forall fun _ ↦ le_max_left _ _)
  rw [setIntegral_const, smul_eq_mul] at hset_le
  have h48 : (48 : ℝ) < smallHGridMeasure.real S * 54 := by dsimp [S]; linarith
  exact h48.trans_le (hset_le.trans hS_le)

/-- **Small-`H` Slepian running-maximum lower bound**: at `H = 1 / 10000000`, every fractional
Brownian motion `B` satisfies `48 < E[sup_{t ∈ [0, 1]} B_t]`. -/
theorem small_H_fbm_runningMax_gt (hB : IsFractionalBrownianMotion (1 / 10000000 : ℝ) B P) :
    48 < ∫ ω, ProbabilityTheory.processRunningMax B 1 ω ∂P := by
  have := hB.isProbabilityMeasure
  have hH : smallHParam ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num [smallHParam], by norm_num [smallHParam]⟩
  obtain ⟨_, hZM_gauss, hZM_mean⟩ := isGaussianProcess_and_mean_smallHGrid
  obtain ⟨hdiag, hinc⟩ := smallHGrid_second_moments hB
  let Bt : Fin smallHGridSize → Ω → ℝ := fun k ω ↦ B (smallHGridTime k) ω
  have hBt_gauss : IsGaussianProcess Bt P := hB.isGaussianProcess.comp_right smallHGridTime
  have hslep (lam : ℝ) :
      smallHGridMeasure.real
          {g | lam < univ.sup' univ_nonempty (fun k ↦ smallHGridComparison k g)} ≤
        P.real {ω | lam < univ.sup' univ_nonempty (fun k ↦ Bt k ω)} :=
    slepian_finset hZM_gauss hBt_gauss Finset.univ_nonempty
      (fun k _ ↦ hZM_mean k) (fun k _ ↦ hB.integral_eval (smallHGridTime k))
      (fun k _ ↦ hdiag k) (fun j _ k _ ↦ hinc j k) lam
  have hM_nn : ∀ᵐ ω ∂P, 0 ≤ ProbabilityTheory.processRunningMax B 1 ω := by
    filter_upwards [hB.ae_continuous, hB.eval_zero_ae_eq_zero hH.1] with ω hω h0ω
    exact h0ω.symm.trans_le
      (ProbabilityTheory.le_processRunningMax_of_mem_Icc hω ⟨le_rfl, zero_le⟩)
  have hM_int : Integrable (ProbabilityTheory.processRunningMax B 1) P :=
    (sudakov_dudley_fbm_Icc hB hH 1).1
  have hsup_ZM_int : Integrable
      (fun g ↦ univ.sup' univ_nonempty (fun k ↦ smallHGridComparison k g)) smallHGridMeasure :=
    integrable_sup'_of_integrable univ_nonempty fun k _ ↦
      integrable_of_hasGaussianLaw (hZM_gauss.hasGaussianLaw_eval k)
  have hint1 : Integrable
      (fun g ↦ max 0 (univ.sup' univ_nonempty (fun k ↦ smallHGridComparison k g)))
      smallHGridMeasure :=
    (integrable_zero _ _ _).sup hsup_ZM_int
  have hnn1 : ∀ᵐ g ∂smallHGridMeasure,
      0 ≤ max 0 (univ.sup' univ_nonempty (fun k ↦ smallHGridComparison k g)) :=
    .of_forall fun _ ↦ le_max_left _ _
  refine smallHGrid_expectation_gt.trans_le ?_
  rw [integral_eq_lintegral_of_nonneg_ae hnn1 hint1.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hM_nn hM_int.aestronglyMeasurable]
  refine ENNReal.toReal_mono ?_ ?_
  · rw [← ofReal_integral_eq_lintegral_ofReal hM_int hM_nn]; exact ENNReal.ofReal_lt_top.ne
  · rw [lintegral_eq_lintegral_meas_lt smallHGridMeasure hnn1 hint1.aemeasurable,
      lintegral_eq_lintegral_meas_lt P hM_nn hM_int.aemeasurable]
    refine setLIntegral_mono_ae' measurableSet_Ioi (.of_forall fun u hu ↦ ?_)
    rw [Set.mem_Ioi] at hu
    have hset1 :
        {g : Fin (smallHGridSize + 1) → ℝ |
            u < max 0 (univ.sup' univ_nonempty (fun k ↦ smallHGridComparison k g))} =
          {g | u < univ.sup' univ_nonempty (fun k ↦ smallHGridComparison k g)} := by
      ext g; simp only [Set.mem_ofPred_eq, lt_max_iff]
      exact ⟨fun h ↦ h.resolve_left (not_lt.mpr hu.le), Or.inr⟩
    have hsub2 : {ω | u < univ.sup' univ_nonempty (fun k ↦ Bt k ω)} ∩
        {ω | ∀ s ∈ Icc (0 : ℝ≥0) 1, B s ω ≤ ProbabilityTheory.processRunningMax B 1 ω} ⊆
        {ω | u < ProbabilityTheory.processRunningMax B 1 ω} := by
      rintro ω ⟨h1, h2⟩
      exact h1.trans_le (Finset.sup'_le _ _ fun k _ ↦ h2 _ (smallHGridTime_mem k).1)
    have hmeas_cont : ∀ᵐ ω ∂P,
        ∀ s ∈ Icc (0 : ℝ≥0) 1, B s ω ≤ ProbabilityTheory.processRunningMax B 1 ω :=
      hB.ae_continuous.mono fun _ hω s hs ↦ ProbabilityTheory.le_processRunningMax_of_mem_Icc hω hs
    have htail_Bt : P.real {ω | u < univ.sup' univ_nonempty (fun k ↦ Bt k ω)} ≤
        P.real {ω | u < ProbabilityTheory.processRunningMax B 1 ω} := by
      have hinter : P ({ω | u < univ.sup' univ_nonempty (fun k ↦ Bt k ω)} ∩
          {ω | ∀ s ∈ Icc (0 : ℝ≥0) 1, B s ω ≤ ProbabilityTheory.processRunningMax B 1 ω}) =
          P {ω | u < univ.sup' univ_nonempty (fun k ↦ Bt k ω)} := by
        rw [Set.inter_comm]; exact Measure.measure_inter_eq_of_ae hmeas_cont
      rw [measureReal_def, ← hinter, ← measureReal_def]; exact measureReal_mono hsub2
    rw [hset1, ← ofReal_measureReal (measure_ne_top smallHGridMeasure _),
      ← ofReal_measureReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal ((hslep u).trans htail_Bt)

private lemma integrable_and_le_processAbsRunningMax_fbm
    (hB : IsFractionalBrownianMotion smallHParam B P) :
    Integrable (processAbsRunningMax B 1) P ∧
      ∫ ω, ProbabilityTheory.processRunningMax B 1 ω ∂P ≤
        ∫ ω, processAbsRunningMax B 1 ω ∂P := by
  have := hB.isProbabilityMeasure
  have hH : smallHParam ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num [smallHParam], by norm_num [smallHParam]⟩
  have hM_int := (sudakov_dudley_fbm_Icc hB hH 1).1
  have hAbs_aem : AEMeasurable (processAbsRunningMax B 1) P := by
    have hAbs_tend : ∀ᵐ ω ∂P, Tendsto
        (fun n ↦ (dyadicGrid 1 n).sup' (dyadicGrid_nonempty 1 n) (fun t ↦ |B t ω|)) atTop
        (𝓝 (processAbsRunningMax B 1 ω)) :=
      hB.ae_continuous.mono fun _ hω ↦ by
        rw [processAbsRunningMax_def]
        exact tendsto_sup'_dyadicGrid_processRunningMax hω.abs.continuousOn
    exact aemeasurable_of_tendsto_metrizable_ae'
      (fun n ↦ aemeasurable_sup' (dyadicGrid_nonempty 1 n) fun t _ ↦
        continuous_abs.measurable.comp_aemeasurable
          (hB.isGaussianProcess.hasGaussianLaw_eval t).aemeasurable)
      hAbs_tend
  have hAbs_int : Integrable (processAbsRunningMax B 1) P := by
    have hnegB : IsGaussianProcess (-B) P :=
      hB.isGaussianProcess.of_isGaussianProcess fun t ↦
        ⟨{t}, -ContinuousLinearMap.proj ⟨t, mem_singleton_self t⟩,
          fun ω ↦ by simp [Finset.restrict_def]⟩
    have hneg_int : Integrable (ProbabilityTheory.processRunningMax (-B) 1) P :=
      integrable_processRunningMax_of_isGaussianProcess hnegB
        (fun t _ ↦ by change ∫ ω, -B t ω ∂P = 0; rw [integral_neg, hB.integral_eval t, neg_zero])
        (hB.ae_continuous.mono fun _ hω ↦ hω.continuousOn.neg)
    refine (hM_int.add hneg_int).mono' hAbs_aem.aestronglyMeasurable ?_
    filter_upwards [hB.ae_continuous, hB.eval_zero_ae_eq_zero hH.1] with ω hω h0ω
    have hM_nn : 0 ≤ ProbabilityTheory.processRunningMax B 1 ω :=
      h0ω.symm.trans_le (ProbabilityTheory.le_processRunningMax_of_mem_Icc hω ⟨le_rfl, zero_le⟩)
    have hneg_nn : 0 ≤ ProbabilityTheory.processRunningMax (-B) 1 ω := by
      have h0neg : (0 : ℝ) ≤ (-B) 0 ω := by change 0 ≤ -(B 0 ω); linarith
      exact h0neg.trans
        (ProbabilityTheory.le_processRunningMax_of_mem_Icc hω.neg ⟨le_rfl, zero_le⟩)
    rw [Real.norm_of_nonneg (processAbsRunningMax_nonneg hω 1),
      processAbsRunningMax_def, ProbabilityTheory.processRunningMax_def]
    refine csSup_le ((Set.nonempty_Icc.mpr bot_le).image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    have h1 := ProbabilityTheory.le_processRunningMax_of_mem_Icc hω ht
    have h2 : -B t ω ≤ ProbabilityTheory.processRunningMax (-B) 1 ω :=
      ProbabilityTheory.le_processRunningMax_of_mem_Icc (X := -B) hω.neg ht
    change |B t ω| ≤ ProbabilityTheory.processRunningMax B 1 ω +
      ProbabilityTheory.processRunningMax (-B) 1 ω
    rcases abs_cases (B t ω) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  refine ⟨hAbs_int, integral_mono_ae hM_int hAbs_int ?_⟩
  filter_upwards [hB.ae_continuous] with ω hω
  exact processRunningMax_le_processAbsRunningMax hω 1

/-- **Self-contained small-`H` counterexample to `\eqref{est_Pisier}` (lines 641–643) and
line 278**: there exist a probability space `(Ω, P)`, Hurst parameter `H ∈ (0, 1]`, an
everywhere-continuous fractional Brownian motion `B`, and horizon `T > 0` such that
`2 * √π * T^H < 4 * √π * T^H < E[sup_{t ∈ [0, T]} B_t] ≤ E[sup_{t ∈ [0, T]} |B_t|]`. -/
theorem exists_small_H_pisier_fbm_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (H : ℝ) (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0),
      H ∈ Ioc (0 : ℝ) 1 ∧ 0 < T ∧
      IsFractionalBrownianMotion H B P ∧ (∀ ω, Continuous (B · ω)) ∧
      Integrable (ProbabilityTheory.processRunningMax B T) P ∧
      Integrable (processAbsRunningMax B T) P ∧
      2 * √Real.pi * (T : ℝ) ^ H < ∫ ω, ProbabilityTheory.processRunningMax B T ω ∂P ∧
      4 * √Real.pi * (T : ℝ) ^ H < ∫ ω, processAbsRunningMax B T ω ∂P := by
  have hH0 : 0 < smallHParam := by norm_num [smallHParam]
  have hH1 : smallHParam ≤ 1 := by norm_num [smallHParam]
  obtain ⟨P, hP, B, hB, hcont, _⟩ :=
    ProbabilityTheory.exists_continuous_isFractionalBrownianMotion hH0 hH1
  have hM_int : Integrable (ProbabilityTheory.processRunningMax B 1) P :=
    (sudakov_dudley_fbm_Icc hB ⟨hH0, hH1⟩ 1).1
  obtain ⟨hAbs_int, hM_le_Abs⟩ := integrable_and_le_processAbsRunningMax_fbm hB
  have h48 := small_H_fbm_runningMax_gt hB
  have hsqrt_pi : √Real.pi < 2 := (Real.sqrt_lt' zero_lt_two).mpr (by linarith [Real.pi_lt_four])
  refine ⟨ℝ≥0 → ℝ, inferInstance, P, hP, smallHParam, B, 1, ⟨hH0, hH1⟩, one_pos, hB, hcont,
    hM_int, hAbs_int, ?_, ?_⟩
  · rw [NNReal.coe_one, Real.one_rpow]; linarith
  · rw [NNReal.coe_one, Real.one_rpow]; linarith

/-- **Universal small-`H` disproof of Proposition `\label{est_e_sup}`(b) (line 238)**:
at `H = 1 / 10000000`, `T = 1`, and `ε = 1`, every fractional Brownian motion `B` satisfies
`fouMeanBoundRawAll H 1 1 < 24 < E[sup_{t ∈ [0, 1]} X^1_t]`. -/
theorem small_H_prop_one_b_gt (hB : IsFractionalBrownianMotion (1 / 10000000 : ℝ) B P) :
    fouMeanBoundRawAll (1 / 10000000 : ℝ) ((1 : ℝ≥0) : ℝ) 1 < 24 ∧
      (24 : ℝ) <
        ∫ ω, ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd 1 B) 1 ω ∂P := by
  have := hB.isProbabilityMeasure
  have hH : smallHParam ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num [smallHParam], by norm_num [smallHParam]⟩
  have hraw_lt : fouMeanBoundRawAll smallHParam ((1 : ℝ≥0) : ℝ) 1 < 24 := by
    rw [fouMeanBoundRawAll_apply, NNReal.coe_one, Real.one_rpow, mul_one, mul_one]
    have h1 : √(2 / Real.pi) ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt ((div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three]))
    have h2 : √2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have h3 : (1 : ℝ) / (smallHParam + 1) ≤ 1 := by norm_num [smallHParam]
    have hsum : 2 * Real.pi * √2 + 1 / (smallHParam + 1) ≤ 13 := by
      nlinarith [Real.pi_lt_four, Real.pi_pos, Real.sqrt_nonneg 2]
    have hsum_nn : 0 ≤ 2 * Real.pi * √2 + 1 / (smallHParam + 1) := by
      have : 0 ≤ (1 : ℝ) / (smallHParam + 1) := by norm_num [smallHParam]
      positivity
    have hprod := mul_le_mul h1 hsum hsum_nn zero_le_one
    linarith
  have hB_int := (sudakov_dudley_fbm_Icc hB hH 1).1
  have hX_int := integrable_processRunningMax_fracOrnsteinUhlenbeckStd hB hH 1 (hε := zero_le_one) 1
  have hae : ∀ᵐ ω ∂P,
      ProbabilityTheory.processRunningMax B 1 ω ≤
        2 * ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd 1 B) 1 ω := by
    filter_upwards [hB.ae_continuous, hB.eval_zero_ae_eq_zero hH.1] with ω hω h0ω
    have h := mul_processRunningMax_le_one_add_mul_processRunningMax_fracOUStd 1 hω h0ω 1
    rw [NNReal.coe_one] at h
    linarith
  have hmono := (integral_mono_ae hB_int (hX_int.const_mul 2) hae).trans_eq
    (integral_const_mul 2 _)
  exact ⟨hraw_lt, by linarith [small_H_fbm_runningMax_gt hB]⟩

/-- **Standing-assumption-compliant small-`H` counterexample to Proposition `\label{est_e_sup}`(b)
(line 238)**: there exist a probability space `(Ω, P)`, Hurst parameter `H ∈ (0, 1]`, an
everywhere-continuous fractional Brownian motion `B`, horizon `T > 0`, and noise intensity `ε > 0`
such that `fouMeanBoundRawAll H T ε < E[sup_{t ∈ [0, T]} X^ε_t]`. -/
theorem exists_small_H_prop_one_b_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (H : ℝ) (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ε : ℝ),
      H ∈ Ioc (0 : ℝ) 1 ∧ 0 < T ∧ 0 < ε ∧
      IsFractionalBrownianMotion H B P ∧ (∀ ω, Continuous (B · ω)) ∧
      Integrable (ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd ε B) T) P ∧
      fouMeanBoundRawAll H (T : ℝ) ε <
        ∫ ω, ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd ε B) T ω ∂P := by
  have hH0 : 0 < smallHParam := by norm_num [smallHParam]
  have hH1 : smallHParam ≤ 1 := by norm_num [smallHParam]
  obtain ⟨P, hP, B, hB, hcont, _⟩ :=
    ProbabilityTheory.exists_continuous_isFractionalBrownianMotion hH0 hH1
  obtain ⟨hraw_lt, h24_lt⟩ := small_H_prop_one_b_gt hB
  refine ⟨ℝ≥0 → ℝ, inferInstance, P, hP, smallHParam, B, 1, 1, ⟨hH0, hH1⟩, one_pos, one_pos,
    hB, hcont,
    integrable_processRunningMax_fracOrnsteinUhlenbeckStd hB ⟨hH0, hH1⟩ 1 (hε := zero_le_one) 1,
    hraw_lt.trans h24_lt⟩

private lemma two_rpow_smallH_le : (2 : ℝ) ^ smallHParam ≤ 11 / 10 := by
  have hpow : (2 : ℝ) ≤ (11 / 10 : ℝ) ^ (10000000 : ℝ) := by
    calc (2 : ℝ) ≤ (11 / 10 : ℝ) ^ (10 : ℕ) := by norm_num
      _ = (11 / 10 : ℝ) ^ (10 : ℝ) := by norm_cast
      _ ≤ (11 / 10 : ℝ) ^ (10000000 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  calc (2 : ℝ) ^ smallHParam
      ≤ ((11 / 10 : ℝ) ^ (10000000 : ℝ)) ^ smallHParam :=
        Real.rpow_le_rpow zero_le_two hpow (by norm_num [smallHParam])
    _ = 11 / 10 := by rw [← Real.rpow_mul (by norm_num)]; norm_num [smallHParam]

/-- **Universal small-`H` disproof of Theorem `\label{teo_prin_2}`'s raw coefficients in the
large-horizon (`(4 * H + 2) / (4 * H + 1) ≤ T`) and above-raw-mean (`fouMeanBoundRawAll < u`)
regime**: at `H = 1 / 10000000`, `T = 2`, `ε = 1`, and `u = fouMeanBoundRawAll H 2 1 + 5 / 2`,
every fractional Brownian motion `B` violates the raw exponential upper bound for both
`sup_{t ∈ [0, T]} X^ε_t > u` and `τ_u < T`. -/
theorem small_H_theorem_two_gt (hB : IsFractionalBrownianMotion (1 / 10000000 : ℝ) B P) :
    let H : ℝ := 1 / 10000000
    let T : ℝ≥0 := 2
    let ε : ℝ := 1
    let u : ℝ := fouMeanBoundRawAll H (T : ℝ) ε + 5 / 2
    (4 * H + 2) / (4 * H + 1) ≤ (T : ℝ) ∧
      fouMeanBoundRawAll H (T : ℝ) ε < u ∧
      Real.exp (-(u ^ 2 / ε ^ 2) * fouCoeffA H (T : ℝ) +
          (u / ε) * fouCoeffBRawAll H (T : ℝ) - fouCoeffCRawAll H (T : ℝ)) <
        P.real {ω | u < ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd ε B) T ω} ∧
      Real.exp (-(u ^ 2 / ε ^ 2) * fouCoeffA H (T : ℝ) +
          (u / ε) * fouCoeffBRawAll H (T : ℝ) - fouCoeffCRawAll H (T : ℝ)) <
        P.real {ω | hittingTimeFOU (fracOrnsteinUhlenbeckStd ε B) u ω < (T : WithTop ℝ≥0)} := by
  dsimp only
  have := hB.isProbabilityMeasure
  have hH : smallHParam ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num [smallHParam], by norm_num [smallHParam]⟩
  let u : ℝ := fouMeanBoundRawAll smallHParam ((2 : ℝ≥0) : ℝ) 1 + 5 / 2
  let X := fracOrnsteinUhlenbeckStd 1 B
  have hT_cond : (4 * smallHParam + 2) / (4 * smallHParam + 1) ≤ ((2 : ℝ≥0) : ℝ) := by
    norm_num [smallHParam]
  have hu_gt : fouMeanBoundRawAll smallHParam ((2 : ℝ≥0) : ℝ) 1 < u := by
    change fouMeanBoundRawAll smallHParam ((2 : ℝ≥0) : ℝ) 1 <
      fouMeanBoundRawAll smallHParam ((2 : ℝ≥0) : ℝ) 1 + 5 / 2
    linarith
  have hraw2_lt : fouMeanBoundRawAll smallHParam ((2 : ℝ≥0) : ℝ) 1 < 21 / 2 := by
    rw [fouMeanBoundRawAll_apply, NNReal.coe_ofNat]
    have hs_pi : √(2 / Real.pi) < 4 / 5 := by
      rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ Real.pi_pos]
      linarith [Real.pi_gt_d2]
    have hs2 : √2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h2H_pos : 0 < (2 : ℝ) ^ smallHParam := Real.rpow_pos_of_pos zero_lt_two _
    have hfac1 : √(2 / Real.pi) * (2 : ℝ) ^ smallHParam ≤ (4 / 5) * (11 / 10) :=
      mul_le_mul hs_pi.le two_rpow_smallH_le h2H_pos.le (by norm_num)
    have hfac2 : 2 * Real.pi * √2 + 2 / (smallHParam + 1) < 58 / 5 := by
      have hdiv : (2 : ℝ) / (smallHParam + 1) < 2 := by norm_num [smallHParam]
      nlinarith [Real.pi_lt_d2, Real.pi_pos, Real.sqrt_nonneg 2]
    have hfac2_nn : 0 ≤ 2 * Real.pi * √2 + 2 / (smallHParam + 1) := by
      have : 0 ≤ (2 : ℝ) / (smallHParam + 1) := by norm_num [smallHParam]
      positivity
    have hprod := mul_le_mul hfac1 hfac2.le hfac2_nn (by norm_num)
    linarith
  have hu_lt13 : u < 13 := by
    change fouMeanBoundRawAll smallHParam ((2 : ℝ≥0) : ℝ) 1 + 5 / 2 < 13
    linarith [hraw2_lt]
  have hmean_gt16 : (16 : ℝ) < ∫ ω, ProbabilityTheory.processRunningMax X 2 ω ∂P := by
    have hB1_int := (sudakov_dudley_fbm_Icc hB hH 1).1
    have hX2_int := integrable_processRunningMax_fracOrnsteinUhlenbeckStd hB hH 1
      (hε := zero_le_one) 2
    have hae : ∀ᵐ ω ∂P,
        ProbabilityTheory.processRunningMax B 1 ω ≤
          3 * ProbabilityTheory.processRunningMax X 2 ω := by
      filter_upwards [hB.ae_continuous, hB.eval_zero_ae_eq_zero hH.1] with ω hω h0ω
      obtain ⟨s, hs, hs_eq⟩ := ProbabilityTheory.exists_mem_Icc_eq_processRunningMax hω 1
      have hB12 : ProbabilityTheory.processRunningMax B 1 ω ≤
          ProbabilityTheory.processRunningMax B 2 ω := by
        rw [← hs_eq]
        exact ProbabilityTheory.le_processRunningMax_of_mem_Icc hω ⟨hs.1, hs.2.trans (by norm_num)⟩
      have h2 := mul_processRunningMax_le_one_add_mul_processRunningMax_fracOUStd 1 hω h0ω 2
      rw [NNReal.coe_ofNat] at h2
      dsimp [X]
      linarith
    have hmono := (integral_mono_ae hB1_int (hX2_int.const_mul 3) hae).trans_eq
      (integral_const_mul 3 _)
    linarith [small_H_fbm_runningMax_gt hB]
  let σSq : ℝ := ((2 : ℝ≥0) : ℝ) ^ (2 * smallHParam + 1)
  have hσSq_pos : 0 < σSq := Real.rpow_pos_of_pos (by norm_num) _
  have hσSq_le : σSq ≤ 5 / 2 := by
    change (2 : ℝ) ^ (2 * smallHParam + 1) ≤ 5 / 2
    rw [Real.rpow_add_one two_ne_zero (2 * smallHParam), two_mul,
      Real.rpow_add zero_lt_two, ← sq]
    nlinarith [two_rpow_smallH_le, Real.rpow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) smallHParam]
  have hvar : ∀ t ∈ Icc (0 : ℝ≥0) 2, ∫ ω, (X t ω) ^ 2 ∂P ≤ (√σSq) ^ 2 := fun t ht ↦ by
    rw [Real.sq_sqrt hσSq_pos.le]
    simpa [X, σSq] using integral_sq_fracOrnsteinUhlenbeckStd_le_rpow hB hH 1 ht.2 hT_cond
  have hsub := hasSubgaussianMGF_processRunningMax_sub_integral
    (isGaussianProcess_fracOrnsteinUhlenbeckStd hB hH.1 1)
    (fun t _ ↦ integral_fracOrnsteinUhlenbeckStd_eq_zero hB hH.1 1 t)
    (hB.ae_continuous.mono fun _ hω ↦ (continuous_fracOrnsteinUhlenbeckStd 1 hω).continuousOn)
    (Real.sqrt_nonneg σSq) hvar
  have hexp1 : Real.exp (-1 : ℝ) < 1 / 2 := by
    rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)]
    linarith [Real.exp_one_gt_d9]
  have hle_half : P.real {ω | ProbabilityTheory.processRunningMax X 2 ω ≤ u} < 1 / 2 := by
    have hset : {ω | ProbabilityTheory.processRunningMax X 2 ω ≤ u} ⊆
        {ω | (3 : ℝ) ≤ -(ProbabilityTheory.processRunningMax X 2 ω -
          ∫ ω', ProbabilityTheory.processRunningMax X 2 ω' ∂P)} :=
      fun ω hω ↦ by simp only [Set.mem_ofPred_eq] at hω ⊢; linarith
    have hbt : P.real {ω | (3 : ℝ) ≤ -(ProbabilityTheory.processRunningMax X 2 ω -
        ∫ ω', ProbabilityTheory.processRunningMax X 2 ω' ∂P)} ≤
        Real.exp (-(3 : ℝ) ^ 2 / (2 * σSq)) := by
      simpa [Real.coe_toNNReal _ (Real.sqrt_nonneg σSq), Real.sq_sqrt hσSq_pos.le] using
        hsub.neg.measure_ge_le (by norm_num : (0 : ℝ) ≤ 3)
    have hexp_le : Real.exp (-(3 : ℝ) ^ 2 / (2 * σSq)) ≤ Real.exp (-1 : ℝ) := by
      refine Real.exp_le_exp.mpr ?_
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
      linarith
    exact ((measureReal_mono hset).trans (hbt.trans hexp_le)).trans_lt hexp1
  have hgt_half : 1 / 2 < P.real {ω | u < ProbabilityTheory.processRunningMax X 2 ω} := by
    have hM_aem : AEMeasurable (ProbabilityTheory.processRunningMax X 2) P :=
      aemeasurable_processRunningMax_fracOrnsteinUhlenbeckStd hB hH.1 1 2
    let M_mk := hM_aem.mk (ProbabilityTheory.processRunningMax X 2)
    have hle_eq : P.real {ω | ProbabilityTheory.processRunningMax X 2 ω ≤ u} =
        P.real {ω | M_mk ω ≤ u} := by
      simp only [measureReal_def]
      congr 1
      refine measure_congr (hM_aem.ae_eq_mk.mono fun ω hω ↦ ?_)
      change (ProbabilityTheory.processRunningMax X 2 ω ≤ u) ↔ (M_mk ω ≤ u)
      rw [hω]
    have hgt_eq : P.real {ω | u < ProbabilityTheory.processRunningMax X 2 ω} =
        P.real {ω | u < M_mk ω} := by
      simp only [measureReal_def]
      congr 1
      refine measure_congr (hM_aem.ae_eq_mk.mono fun ω hω ↦ ?_)
      change (u < ProbabilityTheory.processRunningMax X 2 ω) ↔ (u < M_mk ω)
      rw [hω]
    have hcompl : P.real {ω | u < M_mk ω} = 1 - P.real {ω | M_mk ω ≤ u} := by
      have hc : {ω | u < M_mk ω} = {ω | M_mk ω ≤ u}ᶜ := by ext ω; simp [not_le]
      rw [hc, measureReal_compl (measurableSet_le hM_aem.measurable_mk measurable_const),
        probReal_univ]
    linarith
  have hhit_ge : P.real {ω | u < ProbabilityTheory.processRunningMax X 2 ω} ≤
      P.real {ω | hittingTimeFOU X u ω < ((2 : ℝ≥0) : WithTop ℝ≥0)} := by
    refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
    filter_upwards [hB.ae_continuous] with ω hω hu_lt
    exact hittingTimeFOU_lt_of_lt_processRunningMax
      (continuous_fracOrnsteinUhlenbeckStd 1 hω) (by norm_num) hu_lt
  have hrhs_lt : Real.exp (-(u ^ 2 / 1 ^ 2) * fouCoeffA smallHParam ((2 : ℝ≥0) : ℝ) +
      (u / 1) * fouCoeffBRawAll smallHParam ((2 : ℝ≥0) : ℝ) -
      fouCoeffCRawAll smallHParam ((2 : ℝ≥0) : ℝ)) < 1 / 2 := by
    rw [← exp_fouExponentRawAll_eq hH.1 (by norm_num) one_pos u]
    have hdiff : u - fouMeanBoundRawAll smallHParam ((2 : ℝ≥0) : ℝ) 1 = 5 / 2 := by
      change (fouMeanBoundRawAll smallHParam ((2 : ℝ≥0) : ℝ) 1 + 5 / 2) -
        fouMeanBoundRawAll smallHParam ((2 : ℝ≥0) : ℝ) 1 = 5 / 2
      ring
    have hexp_le : Real.exp (-(u - fouMeanBoundRawAll smallHParam ((2 : ℝ≥0) : ℝ) 1) ^ 2 /
        (2 * 1 ^ 2 * ((2 : ℝ≥0) : ℝ) ^ (2 * smallHParam + 1))) ≤ Real.exp (-1 : ℝ) := by
      rw [hdiff, one_pow, mul_one]
      refine Real.exp_le_exp.mpr ?_
      change -((5 / 2 : ℝ) ^ 2) / (2 * σSq) ≤ -1
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
      linarith
    exact hexp_le.trans_lt hexp1
  exact ⟨hT_cond, hu_gt, hrhs_lt.trans hgt_half, hrhs_lt.trans (hgt_half.trans_le hhit_ge)⟩

/-- **Standing-assumption-compliant small-`H` disproof of Theorem `\label{teo_prin_2}`'s raw
coefficients**: there exist a probability space `(Ω, P)`, subdiffusive Hurst parameter
`H ∈ (0, 1 / 2) ⊆ (0, 1]`, an everywhere-continuous fractional Brownian motion `B`,
large horizon `T ≥ (4 * H + 2) / (4 * H + 1)`, noise intensity `ε > 0`, and level
`u > fouMeanBoundRawAll H T ε > 0` such that `sup_{t ∈ [0, T]} E[(X^ε_t)^2] ≤ ε^2 * T^(2 * H + 1)`,
yet Theorem 2's raw `1 / √H`-omitting exponential bound strictly underestimates both
`P(sup_{t ∈ [0, T]} X^ε_t > u)` and `P(τ_u < T)`. -/
theorem exists_small_H_theorem_two_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (H : ℝ) (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ε u : ℝ),
      IsFractionalBrownianMotion H B P ∧
      (∀ ω, Continuous (B · ω)) ∧
      H ∈ Ioc (0 : ℝ) 1 ∧ H < 1 / 2 ∧
      0 < T ∧ (4 * H + 2) / (4 * H + 1) ≤ (T : ℝ) ∧ 0 < ε ∧ 0 < u ∧
      fouMeanBoundRawAll H (T : ℝ) ε < u ∧
      Integrable (ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd ε B) T) P ∧
      (∀ t ∈ Icc (0 : ℝ≥0) T,
        ∫ ω, (fracOrnsteinUhlenbeckStd ε B t ω) ^ 2 ∂P ≤ ε ^ 2 * (T : ℝ) ^ (2 * H + 1)) ∧
      Real.exp (-(u ^ 2 / ε ^ 2) * fouCoeffA H (T : ℝ) +
          (u / ε) * fouCoeffBRawAll H (T : ℝ) - fouCoeffCRawAll H (T : ℝ)) <
        P.real {ω | u < ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd ε B) T ω} ∧
      Real.exp (-(u ^ 2 / ε ^ 2) * fouCoeffA H (T : ℝ) +
          (u / ε) * fouCoeffBRawAll H (T : ℝ) - fouCoeffCRawAll H (T : ℝ)) <
        P.real {ω | hittingTimeFOU (fracOrnsteinUhlenbeckStd ε B) u ω < (T : WithTop ℝ≥0)} := by
  have hH0 : 0 < smallHParam := by norm_num [smallHParam]
  have hH1 : smallHParam ≤ 1 := by norm_num [smallHParam]
  obtain ⟨P, hP, B, hB, hcont, _⟩ :=
    ProbabilityTheory.exists_continuous_isFractionalBrownianMotion hH0 hH1
  obtain ⟨hT_cond, hu_gt, hlt_sup, hlt_hit⟩ := small_H_theorem_two_gt hB
  let u : ℝ := fouMeanBoundRawAll smallHParam ((2 : ℝ≥0) : ℝ) 1 + 5 / 2
  have hu_pos : 0 < u := lt_trans (fouMeanBoundRawAll_pos hH0.le (by norm_num) one_pos) hu_gt
  refine ⟨ℝ≥0 → ℝ, inferInstance, P, hP, smallHParam, B, 2, 1, u, hB, hcont, ⟨hH0, hH1⟩,
    by norm_num [smallHParam], by norm_num, hT_cond, one_pos, hu_pos, hu_gt,
    integrable_processRunningMax_fracOrnsteinUhlenbeckStd hB ⟨hH0, hH1⟩ 1 (hε := zero_le_one) 2,
    fun t ht ↦ integral_sq_fracOrnsteinUhlenbeckStd_le_rpow hB ⟨hH0, hH1⟩ 1 ht.2 hT_cond,
    hlt_sup, hlt_hit⟩

end SmallHCounterexamples

end Papers.arxiv_2408_08240
