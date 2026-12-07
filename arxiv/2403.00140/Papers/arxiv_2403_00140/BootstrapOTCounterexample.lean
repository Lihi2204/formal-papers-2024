module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Polina Arsenteva, Mohamed Amine Benadjaoud,
   Hervé Cardot, "Bootstrap inference for linear regression between variables that are never
   jointly observed: application in in vivo experiments", arXiv:2403.00140 (v4),
   https://arxiv.org/abs/2403.00140. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.WeakConvergence.MultivariatePolya
public import Papers.arxiv_2403_00140.TwoGroupCounterexampleBase

import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Optimal-Transport Bootstrap Fourth-Moment Degeneracy Counterexample

This module constructs a genuine-carrier counterexample showing that non-degenerate conditional
fourth-moment variation `∃ k₀, 0 < Var[(Y - condMeanY k₀)^2 | G = k₀]` is sharp for joint
`(d + 2)`-dimensional optimal-transport bootstrap Kolmogorov consistency in `\label{prop:bootW}` of
Polina Arsenteva, Mohamed Amine Benadjaoud, and Hervé Cardot, *"Bootstrap inference for linear
regression between variables that are never jointly observed: application in in vivo
experiments"*, `arXiv:2403.00140v4`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_00140.exists_bootW_rademacher_sigmaSq_counterexample`: for Rademacher noise
  and Dirac within-group covariates (`d = 1, K = 2`), all standing `prop_ot_asympt_norm`
  hypotheses (`MemLp X 4 P`, `MemLp Y 4 P`, `0 < Var[ε; P]`, `HasFullDesignRank`, compactness,
  interiority) hold while `Var[(Y - μ_Y^k)^2 | G = k] = 0` for every `k`, and joint `(d + 2)`-dim
  optimal-transport bootstrap Kolmogorov consistency fails a.s. for every estimator pair.

## Source correspondence

Source: `Vivo_LR_11-24.tex` (`arXiv:2403.00140v4`).

- `\label{prop:bootW}` (`Vivo_LR_11-24.tex:332-338, 815-893`):
  `exists_bootW_rademacher_sigmaSq_counterexample`.
-/

public section

namespace Papers.arxiv_2403_00140

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal

section BootstrapRademacherCounterexample

private lemma sampleGroupVarY_eq_one_sub_sq {K : ℕ} {ny : Fin K → ℕ}
    {ySample : (k : Fin K) → Fin (ny k) → ℝ} (k : Fin K) (hn : 0 < ny k) (c : ℝ)
    (hc : ∀ i : Fin (ny k), (ySample k i - c) ^ 2 = 1) :
    sampleGroupVarY ySample k = 1 - (sampleGroupMeanY ySample k - c) ^ 2 := by
  have hne : (ny k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsq : ∀ i : Fin (ny k), ySample k i ^ 2 = 1 + 2 * c * ySample k i - c ^ 2 := fun i ↦ by
    linarith [hc i]
  rw [sampleGroupVarY_apply]
  simp_rw [hsq]
  have hsum : ∑ i : Fin (ny k), (1 + 2 * c * ySample k i - c ^ 2) =
      (ny k : ℝ) * (1 - c ^ 2) + 2 * c * ∑ i : Fin (ny k), ySample k i := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [hsum, sampleGroupMeanY_apply]
  field_simp [hne]
  ring

private lemma affineBoxOpt_full_eq {uLo uHi vLo vHi wLo wHi : ℝ}
    (hu : uLo ≤ uHi) (hv : vLo ≤ vHi) (hw0 : 0 ≤ wLo) (hw : wLo ≤ wHi)
    {nx ny : Fin 2 → ℕ} {xSample : (k : Fin 2) → Fin (nx k) → EuclideanSpace ℝ (Fin 1)}
    {ySample : (k : Fin 2) → Fin (ny k) → ℝ}
    (hx : sampleGroupMeanX xSample = fun k ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ ![0, 1] k)
    (hGx : sampleGroupCovX xSample = 0)
    {θ : EuclideanSpace ℝ (Fin 3)}
    (hθ : IsOtEstimator (affineBox uLo uHi vLo vHi wLo wHi)
      (uniformGroupWeights 2) xSample ySample θ) :
    θ (Fin.last 2) = max wLo (min wHi (((sampleGroupStdY ySample 0 +
        sampleGroupStdY ySample 1) / 2) ^ 2)) ∧
      (sampleGroupMeanY ySample 0 ∈ Set.Icc uLo uHi → θ 0 = sampleGroupMeanY ySample 0) ∧
      (sampleGroupMeanY ySample 1 ∈ Set.Icc vLo vHi → θ 0 + θ 1 = sampleGroupMeanY ySample 1) := by
  have hprop := affineBox_ot_properties hu hv hw0 hw (ySample := ySample) hx hGx
  have hlast : θ (Fin.last 2) = max wLo (min wHi (((sampleGroupStdY ySample 0 +
      sampleGroupStdY ySample 1) / 2) ^ 2)) := hprop.2 θ hθ
  refine ⟨hlast, fun hy0 ↦ ?_, fun hy1 ↦ ?_⟩
  all_goals
    let μY := sampleGroupMeanY ySample; let σY := sampleGroupStdY ySample
    let θOpt := affineBoxOpt uLo uHi vLo vHi wLo wHi μY σY
    have hθ' := isOtEstimator_iff.mp hθ
    have hopt' := isOtEstimator_iff.mp hprop.1
    have hle := hθ'.2 θOpt hopt'.1
    have hloss (z : EuclideanSpace ℝ (Fin 3)) (hz : z ∈ affineBox uLo uHi vLo vHi wLo wHi) :
        otEmpiricalLoss (uniformGroupWeights 2) xSample ySample z =
          (1 / 2 : ℝ) * (z 0 - μY 0) ^ 2 + (1 / 2 : ℝ) * (z 0 + z 1 - μY 1) ^ 2 +
            (√(z (Fin.last 2)) - (σY 0 + σY 1) / 2) ^ 2 + (1 / 4 : ℝ) * (σY 0 - σY 1) ^ 2 := by
      rw [otEmpiricalLoss_apply, hx, hGx]
      exact otLoss_fin_one_zero_cov μY σY
        (by rw [paramSigmaSq_apply]; exact hw0.trans (mem_affineBox_iff.mp hz).2.2.1)
    rw [hloss θ hθ'.1, hloss θOpt hopt'.1] at hle
    have h2_eq : θ (Fin.last 2) = θOpt (Fin.last 2) := by
      simp only [θOpt, affineBoxOpt_last]; exact hlast
    rw [h2_eq] at hle
  · have hopt0 : θOpt 0 = μY 0 := by
      have hy0' : μY 0 ∈ Set.Icc uLo uHi := hy0
      rw [show θOpt 0 = max uLo (min uHi (μY 0)) from affineBoxOpt_zero _ _ _ _ _ _ μY σY,
        min_eq_right hy0'.2, max_eq_right hy0'.1]
    have hterm : (θOpt 0 + θOpt 1 - μY 1) ^ 2 ≤ (θ 0 + θ 1 - μY 1) ^ 2 := by
      have h01 : θOpt 0 + θOpt 1 = max vLo (min vHi (μY 1)) :=
        affineBoxOpt_zero_add_one _ _ _ _ _ _ μY σY
      rw [h01]
      have hmem := (mem_affineBox_iff.mp hθ'.1).2.1
      rcases le_total (μY 1) vLo with ha | ha
      · rw [min_eq_right (ha.trans hv), max_eq_left ha]; nlinarith [hmem.1]
      · rcases le_total (μY 1) vHi with hb | hb
        · rw [min_eq_right hb, max_eq_right ha, sub_self, zero_pow two_ne_zero]; positivity
        · rw [min_eq_left hb, max_eq_right hv]; nlinarith [hmem.2]
    rw [hopt0, sub_self, zero_pow two_ne_zero, mul_zero, zero_add] at hle
    rw [hopt0] at hterm
    have h0_le : (1 / 2 : ℝ) * (θ 0 - μY 0) ^ 2 ≤ 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg (θ 0 - μY 0)]))
  · have hopt01 : θOpt 0 + θOpt 1 = μY 1 := by
      have hy1' : μY 1 ∈ Set.Icc vLo vHi := hy1
      rw [show θOpt 0 + θOpt 1 = max vLo (min vHi (μY 1)) from
        affineBoxOpt_zero_add_one _ _ _ _ _ _ μY σY, min_eq_right hy1'.2, max_eq_right hy1'.1]
    rw [hopt01, sub_self, zero_pow two_ne_zero, mul_zero, add_zero] at hle
    have h1_le : (1 / 2 : ℝ) * (θ 0 + θ 1 - μY 1) ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg (θ 0 - μY 0),
        show (θOpt 0 - μY 0) ^ 2 ≤ (θ 0 - μY 0) ^ 2 by
          have h0 : θOpt 0 = max uLo (min uHi (μY 0)) :=
            affineBoxOpt_zero _ _ _ _ _ _ μY σY
          rw [h0]
          have hmem := (mem_affineBox_iff.mp hθ'.1).1
          rcases le_total (μY 0) uLo with ha | ha
          · rw [min_eq_right (ha.trans hu), max_eq_left ha]; nlinarith [hmem.1]
          · rcases le_total (μY 0) uHi with hb | hb
            · rw [min_eq_right hb, max_eq_right ha, sub_self, zero_pow two_ne_zero]; positivity
            · rw [min_eq_left hb, max_eq_right hu]; nlinarith [hmem.2]]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg (θ 0 + θ 1 - μY 1)]))

private lemma stdNormal_Ioo_neg_two_zero_ge :
    (1 / 4 : ℝ) ≤ (gaussianReal 0 1).real (Set.Ioo (-2) 0) := by
  have h1 : (gaussianReal 0 1).real (Set.Ioo (-2) 0) =
      cdf (gaussianReal 0 1) 0 - cdf (gaussianReal 0 1) (-2) := by
    have h := TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero
      (by norm_num : (-2 : ℝ) ≤ 0) subset_rfl Set.Ioo_subset_Icc_self
    simpa only [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one] using h
  have h2 : cdf (gaussianReal 0 1) 0 = 1 / 2 :=
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
  have h3 : cdf (gaussianReal 0 1) (-2) ≤ 1 / 4 := by
    rw [cdf_eq_real]
    have hsub : Set.Iic (-2 : ℝ) ⊆ {x : ℝ | 2 ≤ |x - (gaussianReal 0 1)[id]|} := by
      intro x hx
      rw [show (gaussianReal 0 1)[id] = ∫ x : ℝ, x ∂gaussianReal 0 1 from rfl,
        integral_id_gaussianReal]
      have hle : x ≤ -2 := hx
      simp only [Set.mem_ofPred_eq, sub_zero, abs_of_nonpos (by linarith : x ≤ 0)]
      linarith
    have hcheb := meas_ge_le_variance_div_sq (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
      (by norm_num : (0 : ℝ) < 2)
    have hvar : Var[id; gaussianReal 0 1] / (2 : ℝ) ^ 2 = 1 / 4 := by
      rw [variance_id_gaussianReal]; norm_num
    rw [hvar] at hcheb
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) ((measure_mono hsub).trans hcheb)
  linarith

private lemma ae_forall_bootstrapSampleLaw {m : ℕ} [NeZero m] {α : Type*} [MeasurableSpace α]
    {S : Set α} (hS : MeasurableSet S) {p : Fin m → α} (hp : ∀ i, p i ∈ S) :
    ∀ᵐ y ∂(bootstrapSampleLaw (Fin m) p), ∀ j : Fin m, y j ∈ S := by
  rw [ae_iff, bootstrapSampleLaw_eq_map_uniformOn]
  have hset : {y : Fin m → α | ¬ ∀ j : Fin m, y j ∈ S} = (Set.univ.pi fun _ : Fin m ↦ S)ᶜ := by
    ext y; simp
  have hmeas_pi : MeasurableSet (Set.univ.pi fun _ : Fin m ↦ S) := MeasurableSet.univ_pi fun _ ↦ hS
  rw [hset, Measure.map_apply (measurable_of_finite _) hmeas_pi.compl]
  have hpre : (fun (σ : Fin m → Fin m) (j : Fin m) ↦ p (σ j)) ⁻¹'
      (Set.univ.pi fun _ : Fin m ↦ S)ᶜ = ∅ := by
    ext σ; simp [hp]
  rw [hpre, measure_empty]

private lemma measurable_affineBoxOpt_snd {n : ℕ} (uLo uHi vLo vHi wLo wHi : ℝ) :
    Measurable fun p : ((k : Fin 2) → Fin (n + 1) → EuclideanSpace ℝ (Fin 1)) ×
        ((k : Fin 2) → Fin (n + 1) → ℝ) ↦
      affineBoxOpt uLo uHi vLo vHi wLo wHi (sampleGroupMeanY p.2) (sampleGroupStdY p.2) := by
  have hμY : Measurable fun p : ((k : Fin 2) → Fin (n + 1) → EuclideanSpace ℝ (Fin 1)) ×
      ((k : Fin 2) → Fin (n + 1) → ℝ) ↦ sampleGroupMeanY p.2 :=
    measurable_sampleGroupMeanY.comp measurable_snd
  have hσY : Measurable fun p : ((k : Fin 2) → Fin (n + 1) → EuclideanSpace ℝ (Fin 1)) ×
      ((k : Fin 2) → Fin (n + 1) → ℝ) ↦ sampleGroupStdY p.2 :=
    measurable_sampleGroupStdY.comp measurable_snd
  have hu : Measurable fun p : ((k : Fin 2) → Fin (n + 1) → EuclideanSpace ℝ (Fin 1)) ×
      ((k : Fin 2) → Fin (n + 1) → ℝ) ↦ max uLo (min uHi (sampleGroupMeanY p.2 0)) :=
    measurable_const.max (measurable_const.min ((measurable_pi_apply 0).comp hμY))
  have hv : Measurable fun p : ((k : Fin 2) → Fin (n + 1) → EuclideanSpace ℝ (Fin 1)) ×
      ((k : Fin 2) → Fin (n + 1) → ℝ) ↦ max vLo (min vHi (sampleGroupMeanY p.2 1)) :=
    measurable_const.max (measurable_const.min ((measurable_pi_apply 1).comp hμY))
  have hs (k : Fin 2) := (measurable_pi_apply k).comp hσY
  have heq : (fun p : ((k : Fin 2) → Fin (n + 1) → EuclideanSpace ℝ (Fin 1)) ×
        ((k : Fin 2) → Fin (n + 1) → ℝ) ↦
      affineBoxOpt uLo uHi vLo vHi wLo wHi (sampleGroupMeanY p.2) (sampleGroupStdY p.2)) =
      fun p ↦ WithLp.toLp 2 fun i : Fin 3 ↦
        affineBoxOpt uLo uHi vLo vHi wLo wHi (sampleGroupMeanY p.2) (sampleGroupStdY p.2) i := rfl
  rw [heq]
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i ↦ ?_)
  fin_cases i
  · simpa only [Fin.zero_eta, Fin.isValue, affineBoxOpt_zero] using hu
  · have heq1 : (fun p : ((k : Fin 2) → Fin (n + 1) → EuclideanSpace ℝ (Fin 1)) ×
        ((k : Fin 2) → Fin (n + 1) → ℝ) ↦
        affineBoxOpt uLo uHi vLo vHi wLo wHi (sampleGroupMeanY p.2) (sampleGroupStdY p.2) 1) =
        fun p ↦ max vLo (min vHi (sampleGroupMeanY p.2 1)) -
          max uLo (min uHi (sampleGroupMeanY p.2 0)) := by
      ext p
      have h0 := affineBoxOpt_zero uLo uHi vLo vHi wLo wHi
        (sampleGroupMeanY p.2) (sampleGroupStdY p.2)
      have h01 := affineBoxOpt_zero_add_one uLo uHi vLo vHi wLo wHi
        (sampleGroupMeanY p.2) (sampleGroupStdY p.2)
      linarith
    have h1 : Measurable fun p : ((k : Fin 2) → Fin (n + 1) → EuclideanSpace ℝ (Fin 1)) ×
        ((k : Fin 2) → Fin (n + 1) → ℝ) ↦
        max vLo (min vHi (sampleGroupMeanY p.2 1)) -
          max uLo (min uHi (sampleGroupMeanY p.2 0)) := hv.sub hu
    simp only [Fin.mk_one, Fin.isValue]
    rwa [heq1]
  · have h2 : Measurable fun p : ((k : Fin 2) → Fin (n + 1) → EuclideanSpace ℝ (Fin 1)) ×
        ((k : Fin 2) → Fin (n + 1) → ℝ) ↦
        max wLo (min wHi (((sampleGroupStdY p.2 0 + sampleGroupStdY p.2 1) / 2) ^ 2)) :=
      measurable_const.max (measurable_const.min
        ((((hs 0).add (hs 1)).div_const 2).pow_const 2))
    simpa only [Fin.reduceFinMk, Fin.isValue, show (2 : Fin 3) = Fin.last 2 from rfl,
      affineBoxOpt_last] using h2

private lemma tendstoInDistribution_rademacher_scaled_sum {Ωs : Type*} [MeasurableSpace Ωs]
    {Ps : Measure Ωs} [IsProbabilityMeasure Ps] {E : ℕ → Ωs → ℝ}
    (hE_m : ∀ i, Measurable (E i)) (hE_ind : iIndepFun E Ps)
    (hE_law : ∀ i, HasLaw (E i) TauCeti.Probability.rademacherMeasure Ps) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √((n : ℝ) + 1) * ((n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1), E i.1 ω))
      atTop (id : ℝ → ℝ) (fun _ ↦ Ps) (gaussianReal 0 1) := by
  have hident (i : ℕ) : IdentDistrib (E i) (E 0) Ps Ps :=
    ⟨(hE_m i).aemeasurable, (hE_m 0).aemeasurable,
      (hE_law i).map_eq.trans (hE_law 0).map_eq.symm⟩
  have hE0_Lp : MemLp (E 0) 2 Ps :=
    (memLp_map_measure_iff aestronglyMeasurable_id (hE_m 0).aemeasurable).mp
      ((hE_law 0).map_eq.symm ▸ rademacher_memLp 2)
  have hE0_mean : Ps[E 0] = 0 := by
    rw [show Ps[E 0] = ∫ ω, id (E 0 ω) ∂Ps from rfl,
      ← integral_map (hE_m 0).aemeasurable aestronglyMeasurable_id, (hE_law 0).map_eq]
    exact TauCeti.Probability.integral_id_rademacherMeasure
  have hE0_var : Var[E 0; Ps] = 1 := by
    rw [← variance_id_map (hE_m 0).aemeasurable, (hE_law 0).map_eq]
    exact TauCeti.Probability.variance_id_rademacherMeasure
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub (Y := (id : ℝ → ℝ))
    (by rw [hE0_var, Real.toNNReal_one]; exact HasLaw.id) hE0_Lp hE_ind hident
  have hclt_shift : TendstoInDistribution
      (fun (n : ℕ) ω ↦ (√((n + 1 : ℕ) : ℝ))⁻¹ *
        ((∑ i ∈ Finset.range (n + 1), E i ω) - (n + 1 : ℕ) * Ps[E 0]))
      atTop (id : ℝ → ℝ) (fun _ ↦ Ps) (gaussianReal 0 1) :=
    ⟨fun n ↦ hclt.forall_aemeasurable (n + 1), hclt.aemeasurable_limit,
      (hclt.tendsto.comp (tendsto_add_atTop_nat 1)).congr fun n ↦
        Subtype.ext (by
          change Measure.map _ Ps = _
          simp only [Nat.cast_add, Nat.cast_one])⟩
  have heq : (fun (n : ℕ) ω ↦ (√((n + 1 : ℕ) : ℝ))⁻¹ *
        ((∑ i ∈ Finset.range (n + 1), E i ω) - (n + 1 : ℕ) * Ps[E 0])) =
      fun (n : ℕ) ω ↦ √((n : ℝ) + 1) * ((n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1), E i.1 ω) := by
    ext n ω
    rw [hE0_mean, mul_zero, sub_zero, ← Fin.sum_univ_eq_sum_range]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    push_cast
    field_simp [(Real.sqrt_pos.mpr hpos).ne', hpos.ne']
    rw [Real.sq_sqrt hpos.le]
  rwa [← heq]

private lemma ae_boot_X_const_rademacher {Ωs : Type*}
    {Xs : Fin 2 → ℕ → Ωs → EuclideanSpace ℝ (Fin 1)} {Ys : Fin 2 → ℕ → Ωs → ℝ}
    (μX : Fin 2 → ℝ) (n : ℕ) {ω : Ωs}
    (hXω : ∀ (k : Fin 2) (i : ℕ), Xs k i ω = WithLp.toLp 2 fun _ : Fin 1 ↦ μX k) :
    ∀ᵐ p ∂(stratifiedBootstrapSampleLaw (prefixX Xs (fun _ ↦ n + 1) ω)
      (prefixY Ys (fun _ ↦ n + 1) ω)),
      ∀ (k : Fin 2) (j : Fin (n + 1)), p.1 k j = WithLp.toLp 2 fun _ : Fin 1 ↦ μX k := by
  let x := prefixX Xs (fun _ ↦ n + 1) ω
  let y := prefixY Ys (fun _ ↦ n + 1) ω
  let Sx : Fin 2 → Set (Fin (n + 1) → EuclideanSpace ℝ (Fin 1)) := fun k ↦
    Set.univ.pi fun _ : Fin (n + 1) ↦ {WithLp.toLp 2 fun _ : Fin 1 ↦ μX k}
  have hSx_meas (k : Fin 2) : MeasurableSet (Sx k) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton _
  have hboot_k (k : Fin 2) : bootstrapSampleLaw (Fin (n + 1)) (x k) (Sx k) = 1 := by
    have hae_k := ae_forall_bootstrapSampleLaw (p := x k)
      (measurableSet_singleton (WithLp.toLp 2 fun _ : Fin 1 ↦ μX k)) fun i : Fin (n + 1) ↦ by
        simp only [x, prefixX_apply, hXω k i.1, Set.mem_singleton_iff]
    have hcompl : (Sx k)ᶜ = {z : Fin (n + 1) → EuclideanSpace ℝ (Fin 1) |
        ¬ ∀ j : Fin (n + 1), z j ∈ ({WithLp.toLp 2 fun _ : Fin 1 ↦ μX k} :
          Set (EuclideanSpace ℝ (Fin 1)))} := by
      ext z; simp only [Sx, Set.mem_compl_iff, Set.mem_univ_pi, Set.mem_ofPred_eq]
    have h0 : bootstrapSampleLaw (Fin (n + 1)) (x k) (Sx k)ᶜ = 0 := by
      rw [hcompl, ← ae_iff]; exact hae_k
    have hu := measure_compl (hSx_meas k)
      (measure_ne_top (bootstrapSampleLaw (Fin (n + 1)) (x k)) _)
    rw [measure_univ, h0] at hu
    have h1 : 1 ≤ bootstrapSampleLaw (Fin (n + 1)) (x k) (Sx k) :=
      tsub_eq_zero_iff_le.mp hu.symm
    have hle := measure_mono (μ := bootstrapSampleLaw (Fin (n + 1)) (x k)) (Set.subset_univ (Sx k))
    rw [measure_univ] at hle
    exact le_antisymm hle h1
  let SpiX : Set ((k : Fin 2) → Fin (n + 1) → EuclideanSpace ℝ (Fin 1)) := Set.univ.pi Sx
  have hSpiX_meas : MeasurableSet SpiX := MeasurableSet.univ_pi hSx_meas
  have hSpiX_one : (Measure.pi fun k ↦ bootstrapSampleLaw (Fin (n + 1)) (x k)) SpiX = 1 := by
    rw [Measure.pi_pi]; simp [hboot_k]
  rw [ae_iff, stratifiedBootstrapSampleLaw_def]
  have hsub : {p : ((k : Fin 2) → Fin (n + 1) → EuclideanSpace ℝ (Fin 1)) ×
        ((k : Fin 2) → Fin (n + 1) → ℝ) |
        ¬ ∀ (k : Fin 2) (j : Fin (n + 1)), p.1 k j = WithLp.toLp 2 fun _ : Fin 1 ↦ μX k} ⊆
      (SpiX ×ˢ Set.univ)ᶜ := by
    rintro ⟨p1, p2⟩ hp hmem; apply hp; intro k j; exact hmem.1 k trivial j trivial
  have hc0 : ((Measure.pi fun k ↦ bootstrapSampleLaw (Fin (n + 1)) (x k)).prod
      (Measure.pi fun k ↦ bootstrapSampleLaw (Fin (n + 1)) (y k))) (SpiX ×ˢ Set.univ)ᶜ = 0 := by
    rw [measure_compl (hSpiX_meas.prod MeasurableSet.univ) (measure_ne_top _ _),
      Measure.prod_prod, hSpiX_one, measure_univ, measure_univ, mul_one, tsub_self]
  exact measure_mono_null hsub hc0

private lemma integrable_sum_fin {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_fin {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a t))
        (integrable_sum_fin t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma rademacher_S_memLp {Ωs : Type*} [MeasurableSpace Ωs] {Ps : Measure Ωs}
    {E : ℕ → Ωs → ℝ} (hE_Lp : ∀ i, MemLp (E i) 2 Ps) (n : ℕ) {S : Ωs → ℝ}
    (hS_eq : ∀ ω, S ω = √((n : ℝ) + 1) * ((n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1), E i.1 ω)) :
    MemLp S 2 Ps := by
  have heq : S = (√((n : ℝ) + 1) * (n + 1 : ℝ)⁻¹) • fun ω ↦ ∑ i : Fin (n + 1), E i.1 ω := by
    ext ω; rw [Pi.smul_apply, smul_eq_mul, hS_eq ω]; ring
  rw [heq]
  exact (memLp_finsetSum Finset.univ fun (i : Fin (n + 1)) _ ↦ hE_Lp i.1).const_smul
    (√((n : ℝ) + 1) * (n + 1 : ℝ)⁻¹)

private lemma exists_measurable_F_boot_approx {Ωs : Type*} [MeasurableSpace Ωs] {Ps : Measure Ωs}
    (μX : Fin 2 → ℝ)
    {Xs : Fin 2 → ℕ → Ωs → EuclideanSpace ℝ (Fin 1)} {Ys : Fin 2 → ℕ → Ωs → ℝ}
    (hYs_m : ∀ k i, Measurable (Ys k i))
    (hae_X : ∀ᵐ ω ∂Ps, ∀ (k : Fin 2) (i : ℕ), Xs k i ω = WithLp.toLp 2 fun _ : Fin 1 ↦ μX k)
    (hE_ae_sq : ∀ᵐ ω ∂Ps, ∀ (k : Fin 2) (i : ℕ), (Ys k i ω - μX k) ^ 2 = 1)
    {θHat : ℕ → Ωs → EuclideanSpace ℝ (Fin 3)}
    {θHatStar : (n : ℕ) → (((k : Fin 2) → Fin (n + 1) → EuclideanSpace ℝ (Fin 1)) ×
      ((k : Fin 2) → Fin (n + 1) → ℝ)) → EuclideanSpace ℝ (Fin 3)}
    (hθ_aem : ∀ n, AEMeasurable (θHat n) Ps)
    (hθStar_aem : ∀ n ω, AEMeasurable (θHatStar n) (stratifiedBootstrapSampleLaw
      (prefixX Xs (fun _ ↦ n + 1) ω) (prefixY Ys (fun _ ↦ n + 1) ω)))
    (t : EuclideanSpace ℝ (Fin 3)) (m : ℕ) :
    ∃ F' : Ωs → ℝ, Measurable F' ∧ F' =ᵐ[Ps] fun ω ↦
      multivariateCdf ((stratifiedBootstrapSampleLaw (prefixX Xs (fun _ ↦ m + 1) ω)
        (prefixY Ys (fun _ ↦ m + 1) ω)).map fun p ↦
          √((m : ℝ) + 1) • (θHatStar m p - θHat m ω)) t := by
  let B := Fin 2 → Fin (m + 1) → Bool
  let x₀ : (k : Fin 2) → Fin (m + 1) → EuclideanSpace ℝ (Fin 1) :=
    fun k _ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ μX k
  let yOf (b : B) : (k : Fin 2) → Fin (m + 1) → ℝ :=
    fun k j ↦ if b k j then μX k + 1 else μX k - 1
  let bOf (ω : Ωs) : B := fun k j ↦ decide (0 ≤ Ys k j.1 ω - μX k)
  have hbOf_meas : Measurable bOf := by
    refine measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun j ↦ ?_
    have heq : (fun ω : Ωs ↦ bOf ω k j) =
        fun ω ↦ if 0 ≤ Ys k j.1 ω - μX k then true else false :=
      funext fun ω ↦ by dsimp [bOf]; by_cases h0 : 0 ≤ Ys k j.1 ω - μX k <;> simp [h0]
    rw [heq]
    exact Measurable.ite (measurableSet_le measurable_const ((hYs_m k j.1).sub_const _))
      measurable_const measurable_const
  let IdxX := (k : Fin 2) → Fin (m + 1) → Fin (m + 1)
  let IdxY := (k : Fin 2) → Fin (m + 1) → Fin (m + 1)
  let Idx := IdxX × IdxY
  let νIdx : Measure (Fin (m + 1) → Fin (m + 1)) :=
    uniformOn (Set.univ : Set (Fin (m + 1) → Fin (m + 1)))
  have hνIdx_prob : IsProbabilityMeasure νIdx :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let μIdx : Measure Idx :=
    (Measure.pi fun _ : Fin 2 ↦ νIdx).prod (Measure.pi fun _ : Fin 2 ↦ νIdx)
  have hμIdx_prob : IsProbabilityMeasure μIdx := inferInstance
  let resampleFun (x : (k : Fin 2) → Fin (m + 1) → EuclideanSpace ℝ (Fin 1))
      (y : (k : Fin 2) → Fin (m + 1) → ℝ) (idx : Idx) :
      ((k : Fin 2) → Fin (m + 1) → EuclideanSpace ℝ (Fin 1)) ×
        ((k : Fin 2) → Fin (m + 1) → ℝ) :=
    (fun k i ↦ x k (idx.1 k i), fun k i ↦ y k (idx.2 k i))
  let gHat : Ωs → EuclideanSpace ℝ (Fin 3) := (hθ_aem m).mk (θHat m)
  let F' (ω : Ωs) : ℝ :=
    ∑ b : B, (bOf ⁻¹' {b}).indicator (fun ω' ↦
      ∑ idx : Idx, μIdx.real {idx} * (lowerOrthant t).indicator (fun _ ↦ (1 : ℝ))
        (√((m : ℝ) + 1) • (θHatStar m (resampleFun x₀ (yOf b) idx) - gHat ω'))) ω
  refine ⟨F', ?_, ?_⟩
  · refine Finset.measurable_sum Finset.univ fun b _ ↦ ?_
    refine Measurable.indicator (Finset.measurable_sum Finset.univ fun idx _ ↦ ?_)
      (hbOf_meas (measurableSet_singleton b))
    refine Measurable.const_mul ((measurable_const.indicator
      (measurableSet_lowerOrthant t)).comp ?_) _
    exact (measurable_const.sub (hθ_aem m).measurable_mk).const_smul (√((m : ℝ) + 1))
  · have hμIdx_pos (idx : Idx) : 0 < μIdx {idx} := by
      have hν_pos (σ : Fin (m + 1) → Fin (m + 1)) : 0 < νIdx {σ} := by
        dsimp only [νIdx]
        rw [← categoricalMeasure_uniformStdSimplex,
          TauCeti.Probability.categoricalMeasure_singleton, uniformStdSimplex_weights]
        exact ENNReal.coe_pos.mpr (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
      have hprod_eq : ({idx} : Set Idx) =
          (Set.univ.pi fun k : Fin 2 ↦ {idx.1 k}) ×ˢ (Set.univ.pi fun k : Fin 2 ↦ {idx.2 k}) := by
        ext ⟨p1, p2⟩
        constructor
        · rintro rfl; exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
        · rintro ⟨h1, h2⟩
          exact Prod.ext (funext fun k ↦ h1 k trivial) (funext fun k ↦ h2 k trivial)
      rw [hprod_eq, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
      exact ENNReal.mul_pos (Finset.prod_ne_zero_iff.mpr fun k _ ↦ (hν_pos _).ne')
        (Finset.prod_ne_zero_iff.mpr fun k _ ↦ (hν_pos _).ne')
    filter_upwards [hae_X, hE_ae_sq, (hθ_aem m).ae_eq_mk] with ω hXω hEω hgω
    have hx_eq : prefixX Xs (fun _ ↦ m + 1) ω = x₀ := by
      ext k j r; simp [x₀, hXω k j.1]
    have hy_eq : prefixY Ys (fun _ ↦ m + 1) ω = yOf (bOf ω) := by
      ext k j
      simp only [prefixY_apply, yOf, bOf, decide_eq_true_eq]
      have hsq : Ys k j.1 ω - μX k = 1 ∨ Ys k j.1 ω - μX k = -1 := sq_eq_one_iff.mp (hEω k j.1)
      split_ifs with h0
      · rcases hsq with h1 | h1 <;> linarith
      · rcases hsq with h1 | h1 <;> linarith
    have hsum_b : F' ω =
        ∑ idx : Idx, μIdx.real {idx} * (lowerOrthant t).indicator (fun _ ↦ (1 : ℝ))
          (√((m : ℝ) + 1) • (θHatStar m (resampleFun x₀ (yOf (bOf ω)) idx) - θHat m ω)) := by
      dsimp only [F']
      rw [Finset.sum_eq_single (bOf ω)]
      · rw [Set.indicator_of_mem (Set.mem_preimage.mpr (Set.mem_singleton _))]
        simp_rw [gHat, ← hgω]
      · intro b _ hb
        rw [Set.indicator_of_notMem]
        intro hmem; exact hb (Set.mem_singleton_iff.mp hmem).symm
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    rw [hsum_b]
    let x := prefixX Xs (fun _ ↦ m + 1) ω
    let y := prefixY Ys (fun _ ↦ m + 1) ω
    let ν := stratifiedBootstrapSampleLaw x y
    have hlaw_eq : ν = μIdx.map (resampleFun x y) := by
      let φX : IdxX → (k : Fin 2) → Fin (m + 1) → EuclideanSpace ℝ (Fin 1) :=
        fun σX k i ↦ x k (σX k i)
      let φY : IdxY → (k : Fin 2) → Fin (m + 1) → ℝ := fun σY k i ↦ y k (σY k i)
      have hpiX : Measure.pi (fun k ↦ bootstrapSampleLaw (Fin (m + 1)) (x k)) =
          (Measure.pi fun _ : Fin 2 ↦ νIdx).map φX := by
        simp_rw [bootstrapSampleLaw_eq_map_uniformOn]
        exact (Measure.pi_map_pi fun k ↦ (measurable_of_finite _).aemeasurable).symm
      have hpiY : Measure.pi (fun k ↦ bootstrapSampleLaw (Fin (m + 1)) (y k)) =
          (Measure.pi fun _ : Fin 2 ↦ νIdx).map φY := by
        simp_rw [bootstrapSampleLaw_eq_map_uniformOn]
        exact (Measure.pi_map_pi fun k ↦ (measurable_of_finite _).aemeasurable).symm
      rw [show ν = stratifiedBootstrapSampleLaw x y from rfl, stratifiedBootstrapSampleLaw_def,
        hpiX, hpiY]
      exact Measure.map_prod_map _ _ (measurable_of_finite φX) (measurable_of_finite φY)
    let gS := (hθStar_aem m ω).mk (θHatStar m)
    have hgS_m : Measurable gS := (hθStar_aem m ω).measurable_mk
    have hgS_ae : θHatStar m =ᵐ[ν] gS := (hθStar_aem m ω).ae_eq_mk
    have hmap_congr : ν.map (fun p ↦ √((m : ℝ) + 1) • (θHatStar m p - θHat m ω)) =
        ν.map (fun p ↦ √((m : ℝ) + 1) • (gS p - θHat m ω)) :=
      Measure.map_congr (hgS_ae.mono fun p hp ↦ by dsimp only; rw [hp])
    have hpt_eq (idx : Idx) : gS (resampleFun x y idx) = θHatStar m (resampleFun x y idx) := by
      obtain ⟨T, hsub, hTm, hT0⟩ := exists_measurable_superset_of_null (ae_iff.mp hgS_ae)
      have hpre0 : μIdx (resampleFun x y ⁻¹' T) = 0 := by
        rw [← Measure.map_apply (measurable_of_finite _) hTm, ← hlaw_eq, hT0]
      by_contra hne
      have hmem : idx ∈ resampleFun x y ⁻¹' T := hsub fun heq ↦ hne heq.symm
      have h0 := le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hmem)).trans_eq hpre0)
        bot_le
      exact (hμIdx_pos idx).ne' h0
    have hF_eq : multivariateCdf (ν.map fun p ↦ √((m : ℝ) + 1) • (θHatStar m p - θHat m ω)) t =
        multivariateCdf (μIdx.map fun idx ↦
          √((m : ℝ) + 1) • (gS (resampleFun x y idx) - θHat m ω)) t := by
      rw [hmap_congr, hlaw_eq]
      exact congrArg (fun μ ↦ multivariateCdf μ t)
        (Measure.map_map ((measurable_const_smul (√((m : ℝ) + 1))).comp
          (hgS_m.sub_const _)) (measurable_of_finite _))
    have hset : {idx : Idx | ∀ i : Fin 3,
        (√((m : ℝ) + 1) • (gS (resampleFun x y idx) - θHat m ω)) i ≤ t i} =
        (fun idx : Idx ↦ √((m : ℝ) + 1) • (gS (resampleFun x y idx) - θHat m ω)) ⁻¹'
          lowerOrthant t := by
      ext idx; simp [lowerOrthant_def]
    rw [hF_eq, multivariateCdf_map (measurable_of_finite _).aemeasurable t, hset,
      ← integral_indicator_one ((measurable_of_finite _) (measurableSet_lowerOrthant t)),
      integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [smul_eq_mul]
    congr 1
    rw [← hx_eq, ← hy_eq]
    by_cases hmem :
        √((m : ℝ) + 1) • (θHatStar m (resampleFun x y idx) - θHat m ω) ∈ lowerOrthant t
    · rw [Set.indicator_of_mem hmem,
        Set.indicator_of_mem (Set.mem_preimage.mpr (by rwa [hpt_eq idx]))]
      rfl
    · rw [Set.indicator_of_notMem hmem,
        Set.indicator_of_notMem (Set.mem_preimage.not.mpr (by rwa [hpt_eq idx]))]

private lemma rademacher_Fn_lower {Ωs : Type*} [MeasurableSpace Ωs] {Ps : Measure Ωs}
    [IsProbabilityMeasure Ps] {Xs : Fin 2 → ℕ → Ωs → EuclideanSpace ℝ (Fin 1)}
    {Ys : Fin 2 → ℕ → Ωs → ℝ}
    (hae_X : ∀ᵐ ω ∂Ps, ∀ (k : Fin 2) (i : ℕ), Xs k i ω = WithLp.toLp 2 fun _ : Fin 1 ↦ ![0, 1] k)
    (hE_ae_sq : ∀ᵐ ω ∂Ps, ∀ (k : Fin 2) (i : ℕ), (Ys k i ω - ![0, 1] k) ^ 2 = 1)
    {θHat : ℕ → Ωs → EuclideanSpace ℝ (Fin 3)} (hθ_aem : ∀ n, AEMeasurable (θHat n) Ps)
    (hEst : ∀ n, ∀ᵐ ω ∂Ps, IsOtEstimator
      (affineBox (-1 / 2) (1 / 2) (1 / 2) (3 / 2) (1 / 2) (3 / 2)) (uniformGroupWeights 2)
      (prefixX Xs (fun _ ↦ n + 1) ω) (prefixY Ys (fun _ ↦ n + 1) ω) (θHat n ω))
    {S : ℕ → Fin 2 → Ωs → ℝ}
    (hS_eq : ∀ n k ω, S n k ω = √((n : ℝ) + 1) * (sampleGroupMeanY
      (prefixY Ys (fun _ ↦ n + 1) ω) k - ![0, 1] k))
    (hS_Lp : ∀ n k, MemLp (S n k) 2 Ps) (hS_mean : ∀ n k, Ps[S n k] = 0)
    (hS_var : ∀ n k, Var[S n k; Ps] = 1)
    {θ₀ : EuclideanSpace ℝ (Fin 3)} (hθ₀_0 : θ₀ 0 = 0) (hθ₀_1 : θ₀ 1 = 1)
    (hθ₀_2 : θ₀ (Fin.last 2) = 1) (n : ℕ) (hn : 1600 ≤ n) :
    1 - 1 / 200 ≤ multivariateCdf (Ps.map fun ω' ↦ √((n : ℝ) + 1) • (θHat n ω' - θ₀))
      (WithLp.toLp 2 ![40, 40, 0]) := by
  let μX : Fin 2 → ℝ := ![0, 1]
  let π := uniformGroupWeights 2
  let Θ := affineBox (-1 / 2) (1 / 2) (1 / 2) (3 / 2) (1 / 2) (3 / 2)
  let t : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![40, 40, 0]
  let eBar (k : Fin 2) (ω' : Ωs) : ℝ := sampleGroupMeanY (prefixY Ys (fun _ ↦ n + 1) ω') k - μX k
  have hmap_aem : AEMeasurable (fun ω' ↦ √((n : ℝ) + 1) • (θHat n ω' - θ₀)) Ps :=
    (continuous_const_smul (√((n : ℝ) + 1))).measurable.comp_aemeasurable ((hθ_aem n).sub_const θ₀)
  rw [multivariateCdf_map hmap_aem t]
  let Good : Set Ωs := {ω' | (∀ k i, Xs k i ω' = WithLp.toLp 2 fun _ : Fin 1 ↦ μX k) ∧
    (∀ k i, (Ys k i ω' - μX k) ^ 2 = 1) ∧ IsOtEstimator Θ π (prefixX Xs (fun _ ↦ n + 1) ω')
      (prefixY Ys (fun _ ↦ n + 1) ω') (θHat n ω') ∧ |S n 0 ω'| < 20 ∧ |S n 1 ω'| < 20}
  have hGood_sub : Good ⊆ {ω' | ∀ i : Fin 3, (√((n : ℝ) + 1) • (θHat n ω' - θ₀)) i ≤ t i} := by
    rintro ω' ⟨hXω', hEω', hEstω', hS0, hS1⟩ i
    have hmX : sampleGroupMeanX (prefixX Xs (fun _ ↦ n + 1) ω') =
        fun k ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ μX k := funext fun k ↦ by
      ext r; rw [sampleGroupMeanX_apply]
      simp_rw [prefixX_apply, hXω' k]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), one_smul]
    have hGx : sampleGroupCovX (prefixX Xs (fun _ ↦ n + 1) ω') = 0 := funext fun k ↦ by
      ext r c; rw [Subsingleton.elim r 0, Subsingleton.elim c 0, sampleGroupCovX_apply, hmX]
      simp_rw [prefixX_apply, hXω' k]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one, Pi.zero_apply, Matrix.zero_apply]
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]; ring
    have hvarY (k : Fin 2) : sampleGroupVarY (prefixY Ys (fun _ ↦ n + 1) ω') k =
        1 - eBar k ω' ^ 2 :=
      sampleGroupVarY_eq_one_sub_sq k (Nat.succ_pos n) (μX k) fun j ↦ by
        simpa [prefixY_apply] using hEω' k j.1
    have hstd_le (k : Fin 2) : sampleGroupStdY (prefixY Ys (fun _ ↦ n + 1) ω') k ≤ 1 := by
      rw [sampleGroupStdY_apply, hvarY k]
      exact Real.sqrt_le_one.mpr (by linarith [sq_nonneg (eBar k ω')])
    have hsqrt_gt : (40 : ℝ) < √((n : ℝ) + 1) := by
      have h1 : (40 : ℝ) ^ 2 < (n : ℝ) + 1 := by
        have : (1600 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      nlinarith [Real.sqrt_nonneg ((n : ℝ) + 1),
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    have heBar_lt (k : Fin 2) (hk : |S n k ω'| < 20) : |eBar k ω'| < 1 / 2 := by
      have heq : |S n k ω'| = √((n : ℝ) + 1) * |eBar k ω'| := by
        rw [hS_eq n k ω', abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      nlinarith [abs_nonneg (eBar k ω')]
    have hy0 : sampleGroupMeanY (prefixY Ys (fun _ ↦ n + 1) ω') 0 ∈ Set.Icc (-1 / 2) (1 / 2) := by
      have h := abs_lt.mp (heBar_lt 0 hS0)
      dsimp only [eBar] at h
      have h0 : μX 0 = 0 := rfl
      rw [h0] at h
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    have hy1 : sampleGroupMeanY (prefixY Ys (fun _ ↦ n + 1) ω') 1 ∈ Set.Icc (1 / 2) (3 / 2) := by
      have h := abs_lt.mp (heBar_lt 1 hS1)
      dsimp only [eBar] at h
      have h1 : μX 1 = 1 := rfl
      rw [h1] at h
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    obtain ⟨hlast, h0_eq, h1_eq⟩ := affineBoxOpt_full_eq (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hmX hGx hEstω'
    have h0_fin := h0_eq hy0; have h1_fin := h1_eq hy1
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        t, Matrix.cons_val_zero]
      have : θHat n ω' 0 - θ₀ 0 = eBar 0 ω' := by
        rw [h0_fin, hθ₀_0, sub_zero]; change _ = sampleGroupMeanY _ 0 - 0; ring
      rw [this, show √((n : ℝ) + 1) * eBar 0 ω' = S n 0 ω' from (hS_eq n 0 ω').symm]
      linarith [(abs_lt.mp hS0).2]
    · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        t, Matrix.cons_val_one, Matrix.cons_val_zero]
      have : θHat n ω' 1 - θ₀ 1 = eBar 1 ω' - eBar 0 ω' := by
        change _ = (sampleGroupMeanY _ 1 - 1) - (sampleGroupMeanY _ 0 - 0)
        linarith [h0_fin, h1_fin, hθ₀_1]
      rw [this, mul_sub]
      dsimp only [eBar]
      have h0 : μX 0 = 0 := rfl; have h1 : μX 1 = 1 := rfl
      rw [← hS_eq n 1 ω', ← hS_eq n 0 ω']
      linarith [(abs_lt.mp hS0).1, (abs_lt.mp hS1).2]
    · simp only [Fin.reduceFinMk, Fin.isValue, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        t, Matrix.cons_val_two, Matrix.tail_cons]
      have hs_nn (k : Fin 2) : 0 ≤ sampleGroupStdY (prefixY Ys (fun _ ↦ n + 1) ω') k := by
        rw [sampleGroupStdY_apply]; positivity
      have hsq_le : ((sampleGroupStdY (prefixY Ys (fun _ ↦ n + 1) ω') 0 +
          sampleGroupStdY (prefixY Ys (fun _ ↦ n + 1) ω') 1) / 2) ^ 2 ≤ 1 := by
        have hs01 : (sampleGroupStdY (prefixY Ys (fun _ ↦ n + 1) ω') 0 +
            sampleGroupStdY (prefixY Ys (fun _ ↦ n + 1) ω') 1) / 2 ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by linarith [hs_nn 0, hs_nn 1], by linarith [hstd_le 0, hstd_le 1]⟩
        nlinarith [hs01.1, hs01.2]
      have h2_le : θHat n ω' 2 ≤ 1 := by
        change θHat n ω' (Fin.last 2) ≤ 1
        rw [hlast]; exact max_le (by norm_num) ((min_le_right _ _).trans hsq_le)
      have hdiff_le : θHat n ω' 2 - θ₀ 2 ≤ 0 := by
        rw [show θ₀ 2 = θ₀ (Fin.last 2) from rfl, hθ₀_2]; linarith
      exact mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hdiff_le
  have hBad0 : Ps {ω' | ¬ (∀ k i, Xs k i ω' = WithLp.toLp 2 fun _ : Fin 1 ↦ μX k)} = 0 :=
    ae_iff.mp hae_X
  have hBad1 : Ps {ω' | ¬ (∀ k i, (Ys k i ω' - μX k) ^ 2 = 1)} = 0 := ae_iff.mp hE_ae_sq
  have hBad2 : Ps {ω' | ¬ IsOtEstimator Θ π (prefixX Xs (fun _ ↦ n + 1) ω')
      (prefixY Ys (fun _ ↦ n + 1) ω') (θHat n ω')} = 0 := ae_iff.mp (hEst n)
  have hCheb (k : Fin 2) : Ps {ω' | 20 ≤ |S n k ω'|} ≤ ENNReal.ofReal (1 / 400) := by
    have h := meas_ge_le_variance_div_sq (hS_Lp n k) (by norm_num : (0 : ℝ) < 20)
    rw [hS_mean n k, hS_var n k] at h
    simpa only [sub_zero] using h.trans_eq (by norm_num)
  have hGood_compl : Ps Goodᶜ ≤ ENNReal.ofReal (1 / 200) := by
    have hsub : Goodᶜ ⊆ {ω' | ¬ (∀ k i, Xs k i ω' = WithLp.toLp 2 fun _ : Fin 1 ↦ μX k)} ∪
        {ω' | ¬ (∀ k i, (Ys k i ω' - μX k) ^ 2 = 1)} ∪
        {ω' | ¬ IsOtEstimator Θ π (prefixX Xs (fun _ ↦ n + 1) ω')
          (prefixY Ys (fun _ ↦ n + 1) ω') (θHat n ω')} ∪
        {ω' | 20 ≤ |S n 0 ω'|} ∪ {ω' | 20 ≤ |S n 1 ω'|} := by
      intro ω' hω'
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Good, not_and, not_lt] at hω'
      by_cases h1 : ∀ k i, Xs k i ω' = WithLp.toLp 2 fun _ : Fin 1 ↦ μX k
      · by_cases h2 : ∀ k i, (Ys k i ω' - μX k) ^ 2 = 1
        · by_cases h3 : IsOtEstimator Θ π (prefixX Xs (fun _ ↦ n + 1) ω')
              (prefixY Ys (fun _ ↦ n + 1) ω') (θHat n ω')
          · by_cases h4 : |S n 0 ω'| < 20
            · exact Or.inr (hω' h1 h2 h3 h4)
            · exact Or.inl (Or.inr (not_lt.mp h4))
          · exact Or.inl (Or.inl (Or.inr h3))
        · exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
      · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
    calc Ps Goodᶜ
        ≤ Ps _ := measure_mono hsub
      _ ≤ 0 + 0 + 0 + ENNReal.ofReal (1 / 400) + ENNReal.ofReal (1 / 400) := by
          refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
            (add_le_add ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
              (add_le_add hBad0.le hBad1.le)) hBad2.le)) (hCheb 0))) (hCheb 1))
      _ = ENNReal.ofReal (1 / 200) := by
          rw [zero_add, zero_add, zero_add, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
  have h_univ : 1 - (1 / 200 : ℝ) ≤ Ps.real Good := by
    have hu : (1 : ℝ) ≤ Ps.real Good + Ps.real Goodᶜ := by
      rw [← probReal_univ (μ := Ps), ← Set.union_compl_self Good]
      exact measureReal_union_le _ _
    have hc : Ps.real Goodᶜ ≤ 1 / 200 := ENNReal.toReal_le_of_le_ofReal (by norm_num) hGood_compl
    linarith
  exact h_univ.trans (measureReal_mono hGood_sub)

private lemma rademacher_omega_contradiction {Ωs : Type*}
    {Xs : Fin 2 → ℕ → Ωs → EuclideanSpace ℝ (Fin 1)} {Ys : Fin 2 → ℕ → Ωs → ℝ}
    {θHat : ℕ → Ωs → EuclideanSpace ℝ (Fin 3)}
    {θHatStar : (n : ℕ) → (((k : Fin 2) → Fin (n + 1) → EuclideanSpace ℝ (Fin 1)) ×
      ((k : Fin 2) → Fin (n + 1) → ℝ)) → EuclideanSpace ℝ (Fin 3)}
    (n : ℕ) (hn_1600 : 1600 ≤ n) (ω : Ωs)
    (hXω : ∀ (k : Fin 2) (i : ℕ), Xs k i ω = WithLp.toLp 2 fun _ : Fin 1 ↦ ![0, 1] k)
    (hEω : ∀ (k : Fin 2) (i : ℕ), (Ys k i ω - ![0, 1] k) ^ 2 = 1)
    (hω_est : IsOtEstimator (affineBox (-1 / 2) (1 / 2) (1 / 2) (3 / 2) (1 / 2) (3 / 2))
      (uniformGroupWeights 2) (prefixX Xs (fun _ ↦ n + 1) ω)
      (prefixY Ys (fun _ ↦ n + 1) ω) (θHat n ω))
    (hω_estS : ∀ᵐ p ∂(stratifiedBootstrapSampleLaw (prefixX Xs (fun _ ↦ n + 1) ω)
        (prefixY Ys (fun _ ↦ n + 1) ω)),
      IsOtEstimator (affineBox (-1 / 2) (1 / 2) (1 / 2) (3 / 2) (1 / 2) (3 / 2))
        (uniformGroupWeights 2) p.1 p.2 (θHatStar n p))
    (hθStar_aem : AEMeasurable (θHatStar n) (stratifiedBootstrapSampleLaw
      (prefixX Xs (fun _ ↦ n + 1) ω) (prefixY Ys (fun _ ↦ n + 1) ω)))
    (hS0 : √((n : ℝ) + 1) * (sampleGroupMeanY (prefixY Ys (fun _ ↦ n + 1) ω) 0 - ![0, 1] 0) ∈
      Set.Ioo 2 4)
    (hS1 : √((n : ℝ) + 1) * (sampleGroupMeanY (prefixY Ys (fun _ ↦ n + 1) ω) 1 - ![0, 1] 1) ∈
      Set.Ioo 2 4)
    (hq_ge : (1 / 25 : ℝ) ≤
      (bootstrapSampleLaw (Fin (n + 1)) (fun i : Fin (n + 1) ↦ Ys 0 i.1 ω)).real
        {y | √((n : ℝ) + 1) * (TauCeti.finiteMean ℝ y -
          TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ Ys 0 i.1 ω)) ∈ Set.Ioo (-2) 0} *
      (bootstrapSampleLaw (Fin (n + 1)) (fun i : Fin (n + 1) ↦ Ys 1 i.1 ω)).real
        {y | √((n : ℝ) + 1) * (TauCeti.finiteMean ℝ y -
          TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ Ys 1 i.1 ω)) ∈ Set.Ioo (-2) 0})
    (hF_pop_lower : 1 - 1 / 200 ≤
      multivariateCdf ((stratifiedBootstrapSampleLaw (prefixX Xs (fun _ ↦ n + 1) ω)
        (prefixY Ys (fun _ ↦ n + 1) ω)).map fun p ↦
          √((n : ℝ) + 1) • (θHatStar n p - θHat n ω)) (WithLp.toLp 2 ![40, 40, 0]) + 1 / 32) :
    False := by
  let μX : Fin 2 → ℝ := ![0, 1]
  let π := uniformGroupWeights 2
  let Θ := affineBox (-1 / 2) (1 / 2) (1 / 2) (3 / 2) (1 / 2) (3 / 2)
  let t : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![40, 40, 0]
  let eBar (k : Fin 2) : ℝ := sampleGroupMeanY (prefixY Ys (fun _ ↦ n + 1) ω) k - μX k
  have hsqrt_gt : (40 : ℝ) < √((n : ℝ) + 1) := by
    have h1 : (40 : ℝ) ^ 2 < (n : ℝ) + 1 := by
      have : (1600 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_1600
      linarith
    nlinarith [Real.sqrt_nonneg ((n : ℝ) + 1), Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
  have heBar_ω (k : Fin 2) : 0 < eBar k ∧ eBar k < 1 / 10 := by
    have hSω : √((n : ℝ) + 1) * eBar k ∈ Set.Ioo 2 4 := by
      fin_cases k
      · exact hS0
      · exact hS1
    have he_pos : 0 < eBar k :=
      pos_of_mul_pos_right (by linarith [hSω.1]) (Real.sqrt_nonneg _)
    have h40 : 40 * eBar k < √((n : ℝ) + 1) * eBar k := mul_lt_mul_of_pos_right hsqrt_gt he_pos
    exact ⟨he_pos, by linarith [hSω.2]⟩
  let xω := prefixX Xs (fun _ ↦ n + 1) ω
  let yω := prefixY Ys (fun _ ↦ n + 1) ω
  let Ps_boot := stratifiedBootstrapSampleLaw xω yω
  have hmX_ω : sampleGroupMeanX xω = fun k ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ μX k :=
    funext fun k ↦ by
      ext r
      have heq : xω k = fun _ : Fin (n + 1) ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ μX k :=
        funext fun j ↦ (prefixX_apply Xs (fun _ ↦ n + 1) ω k j).trans (hXω k j.1)
      rw [sampleGroupMeanX_apply, heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), one_smul]
  have hGx_ω : sampleGroupCovX xω = 0 := funext fun k ↦ by
    have heq : xω k = fun _ : Fin (n + 1) ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ μX k :=
      funext fun j ↦ (prefixX_apply Xs (fun _ ↦ n + 1) ω k j).trans (hXω k j.1)
    ext r c; rw [Subsingleton.elim r 0, Subsingleton.elim c 0, sampleGroupCovX_apply, hmX_ω]
    simp only [heq, Pi.zero_apply, Matrix.zero_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    field_simp [hne]; ring
  have hvarY_ω (k : Fin 2) : sampleGroupVarY yω k = 1 - eBar k ^ 2 :=
    sampleGroupVarY_eq_one_sub_sq k (Nat.succ_pos n) (μX k) fun j ↦ by
      simpa [yω, prefixY_apply] using hEω k j.1
  have hσY_ω_gt (k : Fin 2) : (9 / 10 : ℝ) < sampleGroupStdY yω k := by
    rw [sampleGroupStdY_apply, hvarY_ω k]
    have hsq_lt : (9 / 10 : ℝ) ^ 2 < 1 - eBar k ^ 2 := by
      nlinarith [(heBar_ω k).1, (heBar_ω k).2]
    exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _)
      (by rw [Real.sq_sqrt (by linarith)]; exact hsq_lt)
  have hθ_last_ω : θHat n ω (Fin.last 2) =
      ((sampleGroupStdY yω 0 + sampleGroupStdY yω 1) / 2) ^ 2 := by
    have h_eq := (affineBoxOpt_full_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hmX_ω hGx_ω hω_est).1
    have hm_gt : (9 / 10 : ℝ) < (sampleGroupStdY yω 0 + sampleGroupStdY yω 1) / 2 := by
      linarith [hσY_ω_gt 0, hσY_ω_gt 1]
    have hm_le : (sampleGroupStdY yω 0 + sampleGroupStdY yω 1) / 2 ≤ 1 := by
      have hs_le (k : Fin 2) : sampleGroupStdY yω k ≤ 1 := by
        rw [sampleGroupStdY_apply, hvarY_ω k]
        exact Real.sqrt_le_one.mpr (by linarith [sq_nonneg (eBar k)])
      linarith [hs_le 0, hs_le 1]
    have hsq_mem : ((sampleGroupStdY yω 0 + sampleGroupStdY yω 1) / 2) ^ 2 ∈
        Set.Icc (1 / 2 : ℝ) (3 / 2) := ⟨by nlinarith, by nlinarith⟩
    rwa [min_eq_right hsq_mem.2, max_eq_right hsq_mem.1] at h_eq
  let Sy (k : Fin 2) : Set (Fin (n + 1) → ℝ) :=
    {y | √((n : ℝ) + 1) * (TauCeti.finiteMean ℝ y -
      TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ Ys k i.1 ω)) ∈ Set.Ioo (-2) 0}
  let S_boot : Set (((k : Fin 2) → Fin (n + 1) → EuclideanSpace ℝ (Fin 1)) ×
      ((k : Fin 2) → Fin (n + 1) → ℝ)) := Set.univ ×ˢ Set.univ.pi Sy
  have hSy_meas (k : Fin 2) : MeasurableSet (Sy k) := by
    have hc_emp : Continuous (TauCeti.finiteMean ℝ : (Fin (n + 1) → ℝ) → ℝ) := by
      rw [show (TauCeti.finiteMean ℝ : (Fin (n + 1) → ℝ) → ℝ) =
          fun z ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), z i from
        funext fun z ↦ by rw [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul]]
      exact continuous_const.mul (continuous_finsetSum Finset.univ fun _ _ ↦ continuous_apply _)
    exact (isOpen_Ioo.preimage (continuous_const.mul (hc_emp.sub continuous_const))).measurableSet
  have hS_boot_meas : MeasurableSet S_boot :=
    MeasurableSet.univ.prod (MeasurableSet.univ_pi hSy_meas)
  have hS_boot_prob : (1 / 25 : ℝ) ≤ Ps_boot.real S_boot := by
    have heq : Ps_boot.real S_boot =
        (bootstrapSampleLaw (Fin (n + 1)) (fun i : Fin (n + 1) ↦ Ys 0 i.1 ω)).real (Sy 0) *
        (bootstrapSampleLaw (Fin (n + 1)) (fun i : Fin (n + 1) ↦ Ys 1 i.1 ω)).real (Sy 1) := by
      dsimp only [Ps_boot, S_boot]
      rw [stratifiedBootstrapSampleLaw_def, Measure.real_def, Measure.prod_prod, measure_univ,
        one_mul, Measure.pi_pi]
      simp only [Fin.prod_univ_two, ENNReal.toReal_mul, Measure.real_def, yω, prefixY_def]
    linarith
  have hae_boot_Y : ∀ᵐ p ∂Ps_boot, ∀ (k : Fin 2) (j : Fin (n + 1)), (p.2 k j - μX k) ^ 2 = 1 := by
    let Yset (k : Fin 2) : Set ℝ := {z | (z - μX k) ^ 2 = 1}
    have hYset_meas (k : Fin 2) : MeasurableSet (Yset k) :=
      ((continuous_id.sub continuous_const).pow 2).measurable (measurableSet_singleton 1)
    have hboot_k (k : Fin 2) : ∀ᵐ y ∂(bootstrapSampleLaw (Fin (n + 1)) (yω k)),
        ∀ j : Fin (n + 1), (y j - μX k) ^ 2 = 1 :=
      ae_forall_bootstrapSampleLaw (hYset_meas k) fun i ↦ by
        simpa [Yset, yω, prefixY_apply] using hEω k i.1
    let Spiy : Set ((k : Fin 2) → Fin (n + 1) → ℝ) :=
      Set.univ.pi fun k ↦ Set.univ.pi fun _ : Fin (n + 1) ↦ Yset k
    have hSpiy_meas : MeasurableSet Spiy :=
      MeasurableSet.univ_pi fun k ↦ MeasurableSet.univ_pi fun _ ↦ hYset_meas k
    have hpi_one : (Measure.pi fun k ↦ bootstrapSampleLaw (Fin (n + 1)) (yω k)) Spiy = 1 := by
      rw [Measure.pi_pi]
      refine Finset.prod_eq_one fun k _ ↦ ?_
      have h0 : bootstrapSampleLaw (Fin (n + 1)) (yω k)
          (Set.univ.pi fun _ : Fin (n + 1) ↦ Yset k)ᶜ = 0 := by
        have hset : (Set.univ.pi fun _ : Fin (n + 1) ↦ Yset k)ᶜ =
            {y : Fin (n + 1) → ℝ | ¬ ∀ j : Fin (n + 1), (y j - μX k) ^ 2 = 1} := by
          ext y; simp [Yset]
        rw [hset, ← ae_iff]; exact hboot_k k
      have hc := measure_compl (MeasurableSet.univ_pi fun _ ↦ hYset_meas k)
        (measure_ne_top (bootstrapSampleLaw (Fin (n + 1)) (yω k)) _)
      rw [measure_univ, h0] at hc
      have h1 : 1 ≤ bootstrapSampleLaw (Fin (n + 1)) (yω k)
          (Set.univ.pi fun _ : Fin (n + 1) ↦ Yset k) := tsub_eq_zero_iff_le.mp hc.symm
      exact le_antisymm ((measure_mono (μ := bootstrapSampleLaw (Fin (n + 1)) (yω k))
        (Set.subset_univ _)).trans_eq measure_univ) h1
    rw [ae_iff]
    have hsub : {p : ((k : Fin 2) → Fin (n + 1) → EuclideanSpace ℝ (Fin 1)) ×
          ((k : Fin 2) → Fin (n + 1) → ℝ) |
          ¬ ∀ (k : Fin 2) (j : Fin (n + 1)), (p.2 k j - μX k) ^ 2 = 1} ⊆
        (Set.univ ×ˢ Spiy)ᶜ := by
      rintro ⟨p1, p2⟩ hp hmem; apply hp; intro k j; exact hmem.2 k trivial j trivial
    have hpiX_univ : (Measure.pi fun k ↦ bootstrapSampleLaw (Fin (n + 1)) (xω k)) Set.univ = 1 := by
      have huniv : (Set.univ : Set ((k : Fin 2) → Fin (n + 1) → EuclideanSpace ℝ (Fin 1))) =
          Set.univ.pi fun _ ↦ Set.univ := by ext; simp
      rw [huniv, Measure.pi_pi]
      exact Finset.prod_eq_one fun _ _ ↦ measure_univ
    have hc0 : Ps_boot (Set.univ ×ˢ Spiy)ᶜ = 0 := by
      dsimp only [Ps_boot]
      rw [stratifiedBootstrapSampleLaw_def,
        measure_compl (MeasurableSet.univ.prod hSpiy_meas) (measure_ne_top _ _),
        Measure.prod_prod, hpiX_univ, one_mul, hpi_one, measure_univ, tsub_self]
    exact measure_mono_null hsub hc0
  have hae_boot_X := ae_boot_X_const_rademacher (Ys := Ys) μX n hXω
  have hS_boot_sub_not_orth : Ps_boot (S_boot ∩ {p | √((n : ℝ) + 1) •
      (θHatStar n p - θHat n ω) ∈ lowerOrthant t}) = 0 := by
    have hae_disj : ∀ᵐ p ∂Ps_boot, ¬ (p ∈ S_boot ∧
        √((n : ℝ) + 1) • (θHatStar n p - θHat n ω) ∈ lowerOrthant t) := by
      filter_upwards [hae_boot_X, hae_boot_Y, hω_estS] with p hpX hpY hpEst
      rintro ⟨hpS, hporth⟩
      have hmX_p : sampleGroupMeanX p.1 = fun k ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ μX k :=
        funext fun k ↦ by
          ext r
          have heq : p.1 k = fun _ : Fin (n + 1) ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ μX k :=
            funext (hpX k)
          rw [sampleGroupMeanX_apply, heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), one_smul]
      have hGx_p : sampleGroupCovX p.1 = 0 := funext fun k ↦ by
        have heq : p.1 k = fun _ : Fin (n + 1) ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ μX k :=
          funext (hpX k)
        ext r c; rw [Subsingleton.elim r 0, Subsingleton.elim c 0, sampleGroupCovX_apply, hmX_p]
        simp only [heq, Pi.zero_apply, Matrix.zero_apply, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        field_simp [hne]; ring
      let eBarStar (k : Fin 2) : ℝ := sampleGroupMeanY p.2 k - μX k
      have heBarStar_lt (k : Fin 2) : 0 < eBarStar k ∧ eBarStar k < eBar k := by
        have hmem := hpS.2 k trivial
        change √((n : ℝ) + 1) * (TauCeti.finiteMean ℝ (p.2 k) -
          TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ Ys k i.1 ω)) ∈ Set.Ioo (-2) 0 at hmem
        have heq_diff : TauCeti.finiteMean ℝ (p.2 k) -
            TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ Ys k i.1 ω) = eBarStar k - eBar k := by
          dsimp only [eBarStar, eBar]
          rw [show (fun i : Fin (n + 1) ↦ Ys k i.1 ω) = prefixY Ys (fun _ ↦ n + 1) ω k from
              funext fun i ↦ (prefixY_apply Ys (fun _ ↦ n + 1) ω k i).symm,
            ← sampleGroupMeanY_eq_finiteMean p.2 k,
            ← sampleGroupMeanY_eq_finiteMean (prefixY Ys (fun _ ↦ n + 1) ω) k]
          ring
        rw [heq_diff] at hmem
        have hSω : √((n : ℝ) + 1) * eBar k ∈ Set.Ioo 2 4 := by
          fin_cases k
          · exact hS0
          · exact hS1
        have hmul_pos : 0 < √((n : ℝ) + 1) * eBarStar k := by linarith [hmem.1, hSω.1]
        have hmul_lt : √((n : ℝ) + 1) * eBarStar k < √((n : ℝ) + 1) * eBar k := by
          linarith [hmem.2]
        have hsqrt_pos : 0 < √((n : ℝ) + 1) := by linarith
        exact ⟨pos_of_mul_pos_right hmul_pos hsqrt_pos.le,
          lt_of_mul_lt_mul_left hmul_lt hsqrt_pos.le⟩
      have hvarY_p (k : Fin 2) : sampleGroupVarY p.2 k = 1 - eBarStar k ^ 2 :=
        sampleGroupVarY_eq_one_sub_sq k (Nat.succ_pos n) (μX k) (hpY k)
      have hσY_p_gt (k : Fin 2) : sampleGroupStdY yω k < sampleGroupStdY p.2 k := by
        rw [sampleGroupStdY_apply, sampleGroupStdY_apply, hvarY_ω k, hvarY_p k]
        refine Real.sqrt_lt_sqrt (by nlinarith [(heBar_ω k).1, (heBar_ω k).2]) ?_
        have hsq : eBarStar k ^ 2 < eBar k ^ 2 :=
          pow_lt_pow_left₀ (heBarStar_lt k).2 (heBarStar_lt k).1.le two_ne_zero
        linarith
      have hσY_p_le (k : Fin 2) : sampleGroupStdY p.2 k ≤ 1 := by
        rw [sampleGroupStdY_apply, hvarY_p k]
        exact Real.sqrt_le_one.mpr (by linarith [sq_nonneg (eBarStar k)])
      have hθ_last_p : θHatStar n p (Fin.last 2) =
          ((sampleGroupStdY p.2 0 + sampleGroupStdY p.2 1) / 2) ^ 2 := by
        have h_eq := (affineBoxOpt_full_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hmX_p hGx_p hpEst).1
        have hm_gt : (9 / 10 : ℝ) < (sampleGroupStdY p.2 0 + sampleGroupStdY p.2 1) / 2 := by
          linarith [hσY_ω_gt 0, hσY_ω_gt 1, hσY_p_gt 0, hσY_p_gt 1]
        have hm_le : (sampleGroupStdY p.2 0 + sampleGroupStdY p.2 1) / 2 ≤ 1 := by
          linarith [hσY_p_le 0, hσY_p_le 1]
        have hsq_mem : ((sampleGroupStdY p.2 0 + sampleGroupStdY p.2 1) / 2) ^ 2 ∈
            Set.Icc (1 / 2 : ℝ) (3 / 2) := ⟨by nlinarith, by nlinarith⟩
        rwa [min_eq_right hsq_mem.2, max_eq_right hsq_mem.1] at h_eq
      have hlast_lt : θHat n ω (Fin.last 2) < θHatStar n p (Fin.last 2) := by
        rw [hθ_last_ω, hθ_last_p]
        have hm_pos : 0 < (sampleGroupStdY yω 0 + sampleGroupStdY yω 1) / 2 := by
          linarith [hσY_ω_gt 0, hσY_ω_gt 1]
        have hm_lt : (sampleGroupStdY yω 0 + sampleGroupStdY yω 1) / 2 <
            (sampleGroupStdY p.2 0 + sampleGroupStdY p.2 1) / 2 := by
          linarith [hσY_p_gt 0, hσY_p_gt 1]
        exact pow_lt_pow_left₀ hm_lt hm_pos.le two_ne_zero
      have hle_t := mem_lowerOrthant_iff.mp hporth (Fin.last 2)
      have hle0 : √((n : ℝ) + 1) * (θHatStar n p (Fin.last 2) - θHat n ω (Fin.last 2)) ≤ 0 := by
        simpa [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, t] using hle_t
      have hpos : 0 < √((n : ℝ) + 1) * (θHatStar n p (Fin.last 2) - θHat n ω (Fin.last 2)) :=
        mul_pos (by linarith) (sub_pos.mpr hlast_lt)
      linarith
    have heq : S_boot ∩ {p | √((n : ℝ) + 1) • (θHatStar n p - θHat n ω) ∈ lowerOrthant t} =
        {p | ¬ ¬ (p ∈ S_boot ∧ √((n : ℝ) + 1) • (θHatStar n p - θHat n ω) ∈ lowerOrthant t)} := by
      ext p; simp
    rw [heq]
    exact ae_iff.mp hae_disj
  have hF_boot_upper : multivariateCdf (Ps_boot.map fun p ↦
      √((n : ℝ) + 1) • (θHatStar n p - θHat n ω)) t ≤ 1 - 1 / 25 := by
    let gStar := hθStar_aem.mk (θHatStar n)
    have hgS_m : Measurable gStar := hθStar_aem.measurable_mk
    have hgS_ae : θHatStar n =ᵐ[Ps_boot] gStar := hθStar_aem.ae_eq_mk
    have hm_g : Measurable (fun p ↦ √((n : ℝ) + 1) • (gStar p - θHat n ω)) :=
      (continuous_const_smul _).measurable.comp (hgS_m.sub_const _)
    let E_orth := (fun p ↦ √((n : ℝ) + 1) • (gStar p - θHat n ω)) ⁻¹' lowerOrthant t
    have hE_orth_m : MeasurableSet E_orth := hm_g (measurableSet_lowerOrthant t)
    have hFb_eq : multivariateCdf (Ps_boot.map fun p ↦
        √((n : ℝ) + 1) • (θHatStar n p - θHat n ω)) t = Ps_boot.real E_orth := by
      have hmap_congr : Ps_boot.map (fun p ↦ √((n : ℝ) + 1) • (θHatStar n p - θHat n ω)) =
          Ps_boot.map (fun p ↦ √((n : ℝ) + 1) • (gStar p - θHat n ω)) :=
        Measure.map_congr (hgS_ae.mono fun p hp ↦ by dsimp only; rw [hp])
      rw [hmap_congr, multivariateCdf_map hm_g.aemeasurable t]
      congr 1; ext p
      simp only [E_orth, Set.mem_preimage, mem_lowerOrthant_iff, Set.mem_ofPred_eq]
    have hSE0 : Ps_boot (S_boot ∩ E_orth) = 0 := by
      have hae_nE : {p | p ∈ S_boot ∩ E_orth} ⊆
          {p | p ∈ S_boot ∧ √((n : ℝ) + 1) • (θHatStar n p - θHat n ω) ∈ lowerOrthant t} ∪
          {p | θHatStar n p ≠ gStar p} := by
        intro p hp
        by_cases heq : θHatStar n p = gStar p
        · left; exact ⟨hp.1, by simpa [E_orth, heq] using hp.2⟩
        · right; exact heq
      exact measure_mono_null hae_nE (measure_union_null hS_boot_sub_not_orth (ae_iff.mp hgS_ae))
    have hunion_le : Ps_boot.real S_boot + Ps_boot.real E_orth ≤ 1 := by
      have hun := measure_union_add_inter S_boot hE_orth_m (μ := Ps_boot)
      have hle1 : Ps_boot (S_boot ∪ E_orth) ≤ 1 :=
        (measure_mono (Set.subset_univ _)).trans_eq measure_univ
      rw [hSE0, add_zero] at hun
      have hmS : Ps_boot S_boot ≠ ⊤ := measure_ne_top Ps_boot _
      have hmE : Ps_boot E_orth ≠ ⊤ := measure_ne_top Ps_boot _
      have hto :
          Ps_boot.real S_boot + Ps_boot.real E_orth = (Ps_boot (S_boot ∪ E_orth)).toReal := by
        rw [Measure.real_def, Measure.real_def, ← ENNReal.toReal_add hmS hmE, hun]
      rw [hto]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle1)
    linarith
  linarith

/-- **Sharpness counterexample for joint `(d + 2)`-dim OT bootstrap Kolmogorov consistency**:
with `PX = Measure.dirac 0`, `Pε = TauCeti.Probability.rademacherMeasure`,
`μX = ![0, 1]`, `β = (0, 1)`, `π = uniformGroupWeights 2`, and `Θ = affineBox (-1/2) (1/2) (1/2)
(3/2) (1/2) (3/2)`, all model, fourth-moment, positive residual variance `Var[ε; P] = 1 > 0`,
full-rank, weight, compactness, interiority, and sampling hypotheses of `prop_ot_asympt_norm` hold,
yet `Var[(Y - condMeanY P Y G k)^2 | G = k] = 0` for all `k`, a measurable OT estimator pair
exists, and for every admissible OT estimator pair `(θHat, θHatStar)` joint `(d + 2)`-dim
optimal-transport bootstrap Kolmogorov consistency fails almost surely. -/
theorem exists_bootW_rademacher_sigmaSq_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Ωs : Type) (_ : MeasurableSpace Ωs) (Ps : Measure Ωs) (_ : IsProbabilityMeasure Ps)
      (X : Ω → EuclideanSpace ℝ (Fin 1)) (Y : Ω → ℝ) (G : Ω → Fin 2) (ε : Ω → ℝ)
      (β : EuclideanSpace ℝ (Fin 2)) (π : Fin 2 → ℝ)
      (Xs : Fin 2 → ℕ → Ωs → EuclideanSpace ℝ (Fin 1)) (Ys : Fin 2 → ℕ → Ωs → ℝ)
      (Θ : Set (EuclideanSpace ℝ (Fin 3))),
      IsGroupedLinearModel P X Y G ε β ∧
      MemLp X 4 P ∧ MemLp Y 4 P ∧ 0 < Var[ε; P] ∧
      HasFullDesignRank (condMeanX P X G) ∧
      IsProbabilityWeights π ∧ (∀ k : Fin 2, 0 < π k) ∧
      IsCompact Θ ∧ (interior Θ).Nonempty ∧ 0 ∉ Θ ∧ Θ ⊆ {θ | 0 ≤ paramSigmaSq θ} ∧
      joinParam β (Var[ε; P]) ∈ interior Θ ∧
      (∀ k : Fin 2,
        Var[fun ω ↦ (Y ω - condMeanY P Y G k) ^ 2; P[|G ⁻¹' {k}]] = 0) ∧
      IsTwoCohortSample P Ps X Y G Xs Ys ∧
      (∃ (θHat : ℕ → Ωs → EuclideanSpace ℝ (Fin 3))
        (θHatStar : (n : ℕ) → (((k : Fin 2) → Fin (n + 1) → EuclideanSpace ℝ (Fin 1)) ×
          ((k : Fin 2) → Fin (n + 1) → ℝ)) → EuclideanSpace ℝ (Fin 3)),
        (∀ n, Measurable (θHat n)) ∧ (∀ n, Measurable (θHatStar n)) ∧
        (∀ n, ∀ᵐ ω ∂Ps, IsOtEstimator Θ π (prefixX Xs (fun _ ↦ n + 1) ω)
          (prefixY Ys (fun _ ↦ n + 1) ω) (θHat n ω)) ∧
        (∀ n, ∀ᵐ ω ∂Ps, ∀ᵐ p ∂(stratifiedBootstrapSampleLaw
          (prefixX Xs (fun _ ↦ n + 1) ω) (prefixY Ys (fun _ ↦ n + 1) ω)),
          IsOtEstimator Θ π p.1 p.2 (θHatStar n p))) ∧
      ∀ (θHat : ℕ → Ωs → EuclideanSpace ℝ (Fin 3))
        (θHatStar : (n : ℕ) → (((k : Fin 2) → Fin (n + 1) → EuclideanSpace ℝ (Fin 1)) ×
          ((k : Fin 2) → Fin (n + 1) → ℝ)) → EuclideanSpace ℝ (Fin 3)),
        (∀ n, AEMeasurable (θHat n) Ps) →
        (∀ n ω, AEMeasurable (θHatStar n) (stratifiedBootstrapSampleLaw
          (prefixX Xs (fun _ ↦ n + 1) ω) (prefixY Ys (fun _ ↦ n + 1) ω))) →
        (∀ n, ∀ᵐ ω ∂Ps, IsOtEstimator Θ π (prefixX Xs (fun _ ↦ n + 1) ω)
          (prefixY Ys (fun _ ↦ n + 1) ω) (θHat n ω)) →
        (∀ n, ∀ᵐ ω ∂Ps, ∀ᵐ p ∂(stratifiedBootstrapSampleLaw
          (prefixX Xs (fun _ ↦ n + 1) ω) (prefixY Ys (fun _ ↦ n + 1) ω)),
          IsOtEstimator Θ π p.1 p.2 (θHatStar n p)) →
        ¬ ∀ᵐ ω ∂Ps, Tendsto (fun n ↦ multivariateKolmogorovDist
          (multivariateCdf ((stratifiedBootstrapSampleLaw
            (prefixX Xs (fun _ ↦ n + 1) ω) (prefixY Ys (fun _ ↦ n + 1) ω)).map fun p ↦
              √((n : ℝ) + 1) • (θHatStar n p - θHat n ω)))
          (multivariateCdf (Ps.map fun ω' ↦ √((n : ℝ) + 1) •
            (θHat n ω' - joinParam β (Var[ε; P]))))) atTop (𝓝 0) := by
  let μX : Fin 2 → ℝ := ![0, 1]
  let P := twoGroupMeasure (Measure.dirac 0) TauCeti.Probability.rademacherMeasure
  let X := twoGroupX μX; let Y := twoGroupY μX 0 1; let β := joinBeta 0 (WithLp.toLp 2 ![1])
  let π : Fin 2 → ℝ := uniformGroupWeights 2
  let Θ : Set (EuclideanSpace ℝ (Fin 3)) :=
    affineBox (-1 / 2) (1 / 2) (1 / 2) (3 / 2) (1 / 2) (3 / 2)
  obtain ⟨hmodel, hX4, hY4, hvar_eq, _, hRank, hmeanY_eq, _, _⟩ := twoGroup_dirac_setup μX
    (by simp [μX]) 0 1 (by norm_num : (2 : ℝ≥0∞) ≤ 4) (rademacher_memLp 4)
    TauCeti.Probability.integral_id_rademacherMeasure
  have hvar1 : Var[twoGroupEps; P] = 1 :=
    hvar_eq.trans TauCeti.Probability.variance_id_rademacherMeasure
  have hπ := uniformGroupWeights_two_isProb
  let θ₀ := joinParam β (Var[twoGroupEps; P])
  have hθ₀_0 : θ₀ 0 = 0 := by
    change joinParam β (Var[twoGroupEps; P]) (0 : Fin 2).castSucc = 0
    rw [joinParam_castSucc, joinBeta_zero]
  have hθ₀_1 : θ₀ 1 = 1 := by
    change joinParam β (Var[twoGroupEps; P]) (1 : Fin 2).castSucc = 1
    rw [joinParam_castSucc, show (1 : Fin 2) = (0 : Fin 1).succ from rfl, joinBeta_succ]; rfl
  have hθ₀_2 : θ₀ (Fin.last 2) = 1 := by
    change joinParam β (Var[twoGroupEps; P]) (Fin.last 2) = 1; rw [joinParam_last, hvar1]
  have hθ₀_int : θ₀ ∈ interior Θ := mem_interior_affineBox (by rw [hθ₀_0]; norm_num)
    (by rw [hθ₀_0, hθ₀_1]; norm_num) (by rw [hθ₀_2]; norm_num)
  have hSq_var0 (k : Fin 2) :
      Var[fun ω ↦ (Y ω - condMeanY P Y twoGroupG k) ^ 2; P[|twoGroupG ⁻¹' {k}]] = 0 := by
    have hprob : IsProbabilityMeasure (P[|twoGroupG ⁻¹' {k}]) :=
      isProbabilityMeasure_cond_group hmodel k
    have hmY_k : condMeanY P Y twoGroupG k = μX k := by rw [hmeanY_eq k]; ring
    simp_rw [hmY_k]
    have hmap_e : (P[|twoGroupG ⁻¹' {k}]).map (fun ω ↦ Y ω - μX k) =
        TauCeti.Probability.rademacherMeasure := by
      have hsub : (fun ω ↦ Y ω - μX k) = (fun y : ℝ ↦ y - μX k) ∘ Y := rfl
      rw [hsub, ← Measure.map_map (measurable_sub_const (μX k)) (measurable_twoGroupY μX 0 1),
        twoGroup_cond_map_Y_dirac_zero μX 0 1 k,
        Measure.map_map (measurable_sub_const (μX k)) (measurable_const_add _)]
      simp only [zero_add, one_mul, Function.comp_def, add_sub_cancel_left]
      exact Measure.map_id
    have hae_one : (fun ω ↦ (Y ω - μX k) ^ 2) =ᵐ[P[|twoGroupG ⁻¹' {k}]] fun _ ↦ (1 : ℝ) := by
      filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        hmap_e] with ω hω
      rcases hω with h | h <;> rw [h] <;> norm_num
    have hLp : MemLp (fun ω ↦ (Y ω - μX k) ^ 2) 2 (P[|twoGroupG ⁻¹' {k}]) :=
      MemLp.of_bound
        (((measurable_twoGroupY μX 0 1).sub_const _).pow_const 2).aestronglyMeasurable 1
        (hae_one.mono fun ω (hω : (Y ω - μX k) ^ 2 = 1) ↦ by
          rw [hω, Real.norm_eq_abs]; norm_num)
    have hae_sq : (fun ω ↦ ((Y ω - μX k) ^ 2) ^ 2) =ᵐ[P[|twoGroupG ⁻¹' {k}]]
        fun _ ↦ (1 : ℝ) := hae_one.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω, one_pow]
    rw [variance_eq_sub hLp]
    change (∫ ω, ((Y ω - μX k) ^ 2) ^ 2 ∂(P[|twoGroupG ⁻¹' {k}])) -
        (∫ ω, (Y ω - μX k) ^ 2 ∂(P[|twoGroupG ⁻¹' {k}])) ^ 2 = 0
    rw [integral_congr_ae hae_sq, integral_congr_ae hae_one, integral_const, probReal_univ]
    norm_num
  obtain ⟨Ωs, mΩs, Ps, Xs, Ys, hPs_prob, hsamp⟩ :=
    exists_isTwoCohortSample P X Y twoGroupG twoGroupEps β hmodel
  have hs := isTwoCohortSample_def P Ps X Y twoGroupG Xs Ys ▸ hsamp
  have hae_X := ae_Xs_eq_const_of_dirac_zero μX hsamp
  let E : Fin 2 → ℕ → Ωs → ℝ := fun k i ω ↦ Ys k i ω - μX k
  have hE_meas (k : Fin 2) (i : ℕ) : Measurable (E k i) := (hs.2.1 k i).sub_const (μX k)
  have hE_law (k : Fin 2) (i : ℕ) : HasLaw (E k i) TauCeti.Probability.rademacherMeasure Ps := by
    refine ⟨(hE_meas k i).aemeasurable, ?_⟩
    change Ps.map ((fun y ↦ y - μX k) ∘ Ys k i) = TauCeti.Probability.rademacherMeasure
    rw [← Measure.map_map (measurable_sub_const (μX k)) (hs.2.1 k i),
      (hs.2.2.2.2.2.2.2.2 k i).map_eq, twoGroup_cond_map_Y_dirac_zero μX 0 1 k,
      Measure.map_map (measurable_sub_const (μX k)) (measurable_const_add _)]
    simp only [zero_add, one_mul, Function.comp_def, add_sub_cancel_left]
    exact Measure.map_id
  have hE_ae_sq : ∀ᵐ ω ∂Ps, ∀ (k : Fin 2) (i : ℕ), (E k i ω) ^ 2 = 1 := by
    rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro i
    filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (hE_law k i).map_eq] with ω hω
    rcases hω with h | h <;> rw [h] <;> norm_num
  have hE_Lp (k : Fin 2) (i : ℕ) : MemLp (E k i) 2 Ps :=
    (memLp_map_measure_iff aestronglyMeasurable_id (hE_meas k i).aemeasurable).mp
      ((hE_law k i).map_eq.symm ▸ rademacher_memLp 2)
  have hE_mean (k : Fin 2) (i : ℕ) : Ps[E k i] = 0 := by
    rw [show Ps[E k i] = ∫ ω, id (E k i ω) ∂Ps from rfl,
      ← integral_map (hE_meas k i).aemeasurable aestronglyMeasurable_id, (hE_law k i).map_eq]
    exact TauCeti.Probability.integral_id_rademacherMeasure
  have hE_var (k : Fin 2) (i : ℕ) : Var[E k i; Ps] = 1 := by
    rw [← variance_id_map (hE_meas k i).aemeasurable, (hE_law k i).map_eq]
    exact TauCeti.Probability.variance_id_rademacherMeasure
  have hE_ind (k : Fin 2) : iIndepFun (E k) Ps :=
    (hs.2.2.2.2.2.2.1 k).comp (fun _ y ↦ y - μX k) (fun _ ↦ measurable_sub_const _)
  refine ⟨(Fin 2 × ℝ) × ℝ, inferInstance, P, inferInstance, Ωs, mΩs, Ps, hPs_prob,
    X, Y, twoGroupG, twoGroupEps, β, π, Xs, Ys, Θ, hmodel, hX4, hY4, hvar1 ▸ zero_lt_one, hRank,
    hπ, (isProbabilityWeights_iff.mp hπ).1, isCompact_affineBox _ _ _ _ _ _, ⟨θ₀, hθ₀_int⟩,
    fun h ↦ by have h' := (mem_affineBox_iff.mp h).2.1; simp at h'; norm_num at h',
    fun θ h ↦ by
      rw [Set.mem_ofPred_eq, paramSigmaSq_apply]; linarith [(mem_affineBox_iff.mp h).2.2.1],
    hθ₀_int, hSq_var0, hsamp, ⟨_, _,
      fun n ↦ measurable_affineBoxOpt _ _ _ _ _ _ hs.2.1 _,
      fun n ↦ measurable_affineBoxOpt_snd _ _ _ _ _ _, fun n ↦ by
        filter_upwards [ae_sampleGroupMeanX_and_covX_dirac_zero μX hsamp] with ω hX_c
        obtain ⟨hmX, hGx⟩ := hX_c (fun _ ↦ n + 1) fun _ ↦ Nat.succ_pos n
        exact (affineBox_ot_properties (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hmX hGx).1, fun n ↦ by
        filter_upwards [hae_X] with ω hXω
        filter_upwards [ae_boot_X_const_rademacher μX n hXω] with p hp
        have hmX : sampleGroupMeanX p.1 = fun k ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ μX k :=
          funext fun k ↦ by
            have heq : p.1 k = fun _ : Fin (n + 1) ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ μX k :=
              funext (hp k)
            ext r; rw [sampleGroupMeanX_apply, heq, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
              inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), one_smul]
        have hGx : sampleGroupCovX p.1 = 0 := funext fun k ↦ by
          have heq : p.1 k = fun _ : Fin (n + 1) ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ μX k :=
            funext (hp k)
          ext r c; rw [Subsingleton.elim r 0, Subsingleton.elim c 0, sampleGroupCovX_apply, hmX]
          simp only [heq, Pi.zero_apply, Matrix.zero_apply, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
          field_simp [hne]; ring
        exact (affineBox_ot_properties (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hmX hGx).1⟩, ?_⟩
  intro θHat θHatStar hθ_aem hθStar_aem hEst hEstStar hlim
  let t : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![40, 40, 0]
  let S (n : ℕ) (k : Fin 2) (ω : Ωs) : ℝ :=
    √((n : ℝ) + 1) * (sampleGroupMeanY (prefixY Ys (fun _ ↦ n + 1) ω) k - μX k)
  have hS_meas (n : ℕ) (k : Fin 2) : Measurable (S n k) :=
    (((measurable_pi_apply k).comp (measurable_sampleGroupMeanY_prefix hs.2.1
      (fun _ ↦ n + 1))).sub_const (μX k)).const_mul _
  have hS_eq (n : ℕ) (k : Fin 2) (ω : Ωs) :
      S n k ω = √((n : ℝ) + 1) * ((n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1), E k i.1 ω) := by
    simp only [S, sampleGroupMeanY_apply, prefixY_apply, E]
    have hsum : ∑ i : Fin (n + 1), (Ys k i.1 ω - μX k) =
        (∑ i : Fin (n + 1), Ys k i.1 ω) - ((n + 1 : ℕ) : ℝ) * μX k := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [hsum, mul_sub]
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    push_cast; field_simp [hne]
  have hS_Lp (n : ℕ) (k : Fin 2) : MemLp (S n k) 2 Ps :=
    rademacher_S_memLp (hE_Lp k) n (hS_eq n k)
  have hS_mean (n : ℕ) (k : Fin 2) : Ps[S n k] = 0 := by
    have heq : S n k = fun ω ↦ (√((n : ℝ) + 1) * (n + 1 : ℝ)⁻¹) * ∑ i : Fin (n + 1), E k i.1 ω :=
      funext fun ω ↦ by rw [hS_eq n k ω]; ring
    rw [heq, integral_const_mul, integral_sum_fin Finset.univ fun (i : Fin (n + 1)) _ ↦
      (hE_Lp k i.1).integrable one_le_two]
    simp [hE_mean]
  have hS_var (n : ℕ) (k : Fin 2) : Var[S n k; Ps] = 1 := by
    have heq : S n k = fun ω ↦ (√((n : ℝ) + 1) * (n + 1 : ℝ)⁻¹) * ∑ i : Fin (n + 1), E k i.1 ω :=
      funext fun ω ↦ by rw [hS_eq n k ω]; ring
    rw [heq, variance_const_mul, show (fun ω ↦ ∑ i : Fin (n + 1), E k i.1 ω) =
        ∑ i : Fin (n + 1), E k i.1 from funext fun ω ↦ (Finset.sum_apply _ _ _).symm,
      variance_sum fun (i : Fin (n + 1)) ↦ hE_Lp k i.1]
    have hsum : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), cov[E k i.1, E k j.1; Ps] = (n : ℝ) + 1 := by
      have hdiag (i : Fin (n + 1)) :
          ∑ j : Fin (n + 1), cov[E k i.1, E k j.1; Ps] = 1 := by
        rw [Finset.sum_eq_single i]
        · rw [covariance_self (hE_meas k i.1).aemeasurable, hE_var k i.1]
        · intro j _ hji
          exact ((hE_ind k).indepFun fun hfin ↦ hji (Fin.ext hfin).symm).covariance_eq_zero
            (hE_Lp k i.1) (hE_Lp k j.1)
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast; rfl
    rw [hsum]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [mul_pow, Real.sq_sqrt hpos.le, inv_pow]
    field_simp [hpos.ne']
  have hFn_lower (n : ℕ) (hn : 1600 ≤ n) :
      1 - 1 / 200 ≤ multivariateCdf (Ps.map fun ω' ↦ √((n : ℝ) + 1) •
        (θHat n ω' - θ₀)) t :=
    rademacher_Fn_lower hae_X hE_ae_sq hθ_aem hEst (fun m k _ ↦ rfl) hS_Lp hS_mean hS_var
      hθ₀_0 hθ₀_1 hθ₀_2 n hn
  have hS_clt (k : Fin 2) : TendstoInDistribution (fun n ω ↦ S n k ω) atTop (id : ℝ → ℝ)
      (fun _ ↦ Ps) (gaussianReal 0 1) := by
    have hclt := tendstoInDistribution_rademacher_scaled_sum (hE_meas k) (hE_ind k) (hE_law k)
    exact hclt.congr (fun n ↦ EventuallyEq.of_eq (funext fun ω ↦ (hS_eq n k ω).symm))
      EventuallyEq.rfl
  let p₀ : ℝ := (gaussianReal 0 1).real (Set.Ioo 2 4)
  have hp₀_pos : 0 < p₀ := TauCeti.Probability.measureReal_gaussianReal_pos 0 one_ne_zero
    (EReal.coe_lt_coe_iff.mpr (by norm_num : (2 : ℝ) < 4))
    fun x hx ↦ ⟨EReal.coe_lt_coe_iff.mp hx.1, EReal.coe_lt_coe_iff.mp hx.2⟩
  have hA_ev (k : Fin 2) : ∀ᶠ n in atTop, p₀ / 2 < Ps.real {ω | S n k ω ∈ Set.Ioo 2 4} := by
    have hliminf := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (hS_clt k).tendsto
      (isOpen_Ioo (a := (2 : ℝ)) (b := 4))
    simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at hliminf
    have hmap (n : ℕ) : Ps.map (S n k) (Set.Ioo 2 4) = Ps {ω | S n k ω ∈ Set.Ioo 2 4} :=
      Measure.map_apply (hS_meas n k) measurableSet_Ioo
    simp_rw [hmap] at hliminf
    have hlt : ENNReal.ofReal (p₀ / 2) < (gaussianReal 0 1) (Set.Ioo 2 4) := by
      rw [← ofReal_measureReal (measure_ne_top _ _)]
      exact (ENNReal.ofReal_lt_ofReal_iff hp₀_pos).mpr (half_lt_self hp₀_pos)
    filter_upwards [eventually_lt_of_lt_liminf (hlt.trans_le hliminf)] with n hn
    have hr := ENNReal.toReal_strict_mono (measure_ne_top Ps _) hn
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ p₀ / 2), Measure.real_def] using hr
  let A (n : ℕ) : Set Ωs := {ω | S n 0 ω ∈ Set.Ioo 2 4 ∧ S n 1 ω ∈ Set.Ioo 2 4}
  let δ₀ : ℝ := (p₀ / 2) ^ 2
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hA_ge : ∀ᶠ n in atTop, δ₀ ≤ Ps.real (A n) := by
    filter_upwards [hA_ev 0, hA_ev 1] with n h0 h1
    have hind : IndepFun (S n 0) (S n 1) Ps := by
      have hm (k : Fin 2) : Measurable (fun seq : ℕ → ℝ ↦
          √((n : ℝ) + 1) * ((n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1), (seq i.1 - μX k))) :=
        (((Finset.measurable_sum Finset.univ fun i _ ↦
          (measurable_pi_apply i.1).sub_const _).const_mul _).const_mul _)
      have h01 := (hs.2.2.2.2.1.indepFun (by decide : (0 : Fin 2) ≠ 1)).comp (hm 0) (hm 1)
      have heq0 : (fun ω ↦ √((n : ℝ) + 1) * ((n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1),
          (Ys 0 i.1 ω - μX 0))) = S n 0 := funext fun ω ↦ (hS_eq n 0 ω).symm
      have heq1 : (fun ω ↦ √((n : ℝ) + 1) * ((n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1),
          (Ys 1 i.1 ω - μX 1))) = S n 1 := funext fun ω ↦ (hS_eq n 1 ω).symm
      simp_rw [Function.comp_def] at h01
      rwa [heq0, heq1] at h01
    have hmul : Ps (A n) = Ps {ω | S n 0 ω ∈ Set.Ioo 2 4} * Ps {ω | S n 1 ω ∈ Set.Ioo 2 4} :=
      hind.measure_inter_preimage_eq_mul _ _ measurableSet_Ioo measurableSet_Ioo
    have hreal : Ps.real (A n) =
        Ps.real {ω | S n 0 ω ∈ Set.Ioo 2 4} * Ps.real {ω | S n 1 ω ∈ Set.Ioo 2 4} := by
      simp only [Measure.real, hmul, ENNReal.toReal_mul]
    dsimp only [δ₀]; rw [hreal, sq]
    exact mul_le_mul h0.le h1.le (by positivity) (by positivity)
  let qStar (n : ℕ) (ω : Ωs) : ℝ :=
    (bootstrapSampleLaw (Fin (n + 1)) (fun i : Fin (n + 1) ↦ Ys 0 i.1 ω)).real
      {y | √((n : ℝ) + 1) * (TauCeti.finiteMean ℝ y -
        TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ Ys 0 i.1 ω)) ∈ Set.Ioo (-2) 0} *
    (bootstrapSampleLaw (Fin (n + 1)) (fun i : Fin (n + 1) ↦ Ys 1 i.1 ω)).real
      {y | √((n : ℝ) + 1) * (TauCeti.finiteMean ℝ y -
        TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ Ys 1 i.1 ω)) ∈ Set.Ioo (-2) 0}
  have hae_qStar : ∀ᵐ ω ∂Ps, ∀ᶠ n in atTop, (1 / 25 : ℝ) ≤ qStar n ω := by
    have hbm (k : Fin 2) : ∀ᵐ ω ∂Ps, ∀ᶠ n in atTop, (1 / 5 : ℝ) ≤
        (bootstrapSampleLaw (Fin (n + 1)) (fun i : Fin (n + 1) ↦ Ys k i.1 ω)).real
          {y | √((n : ℝ) + 1) * (TauCeti.finiteMean ℝ y -
            TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ Ys k i.1 ω)) ∈ Set.Ioo (-2) 0} := by
      have hY0_Lp : MemLp (Ys k 0) 2 Ps := by
        have h1 : Ys k 0 = fun ω ↦ E k 0 ω + μX k := funext fun ω ↦ by simp [E]
        rw [h1]; exact (hE_Lp k 0).add (memLp_const _)
      have hY0_var : Var[Ys k 0; Ps] = 1 := by
        have h1 : Ys k 0 = fun ω ↦ E k 0 ω + μX k := funext fun ω ↦ by simp [E]
        rw [h1, variance_add_const (hE_meas k 0).aestronglyMeasurable, hE_var k 0]
      have hident (i : ℕ) : IdentDistrib (Ys k i) (Ys k 0) Ps Ps :=
        ⟨(hs.2.1 k i).aemeasurable, (hs.2.1 k 0).aemeasurable,
          (hs.2.2.2.2.2.2.2.2 k i).map_eq.trans (hs.2.2.2.2.2.2.2.2 k 0).map_eq.symm⟩
      filter_upwards [the_bmclt_real (Z := id) (P' := gaussianReal 0 1)
        (hs.2.2.2.2.2.2.1 k) hident hY0_Lp
        (by rw [show (⟨Var[Ys k 0; Ps], variance_nonneg (Ys k 0) Ps⟩ : ℝ≥0) = 1 from
            Subtype.ext hY0_var]; exact HasLaw.id)] with ω hω
      have hliminf := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hω.tendsto
        (isOpen_Ioo (a := (-2 : ℝ)) (b := 0))
      simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at hliminf
      have hlt : ENNReal.ofReal (1 / 5) < gaussianReal 0 1 (Set.Ioo (-2) 0) := by
        rw [← ofReal_measureReal (measure_ne_top _ _)]
        exact (ENNReal.ofReal_lt_ofReal_iff
          (lt_of_lt_of_le (by norm_num) stdNormal_Ioo_neg_two_zero_ge)).mpr
          (lt_of_lt_of_le (by norm_num) stdNormal_Ioo_neg_two_zero_ge)
      filter_upwards [eventually_lt_of_lt_liminf (hlt.trans_le hliminf)] with n hn
      have hc_emp : Continuous (TauCeti.finiteMean ℝ : (Fin (n + 1) → ℝ) → ℝ) := by
        rw [show (TauCeti.finiteMean ℝ : (Fin (n + 1) → ℝ) → ℝ) =
            fun z ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), z i from funext fun z ↦ by
          rw [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul]]
        exact continuous_const.mul (continuous_finsetSum Finset.univ fun _ _ ↦ continuous_apply _)
      have hm_stat : Measurable (fun y : Fin (n + 1) → ℝ ↦ √((n : ℝ) + 1) *
          (TauCeti.finiteMean ℝ y -
            TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ Ys k i.1 ω))) :=
        (continuous_const.mul (hc_emp.sub continuous_const)).measurable
      have hmap : ((⟨(bootstrapSampleLaw (Fin (n + 1)) (fun i : Fin (n + 1) ↦ Ys k i.1 ω)).map
          (fun y ↦ √((n : ℝ) + 1) * (TauCeti.finiteMean ℝ y -
            TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ Ys k i.1 ω))),
          inferInstance⟩ : ProbabilityMeasure ℝ) : Measure ℝ) (Set.Ioo (-2) 0) =
          bootstrapSampleLaw (Fin (n + 1)) (fun i : Fin (n + 1) ↦ Ys k i.1 ω)
            {y | √((n : ℝ) + 1) * (TauCeti.finiteMean ℝ y -
              TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ Ys k i.1 ω)) ∈ Set.Ioo (-2) 0} :=
        Measure.map_apply hm_stat measurableSet_Ioo
      rw [hmap] at hn
      have hr := ENNReal.toReal_strict_mono (measure_ne_top _ _) hn
      simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 5), Measure.real_def]
        using hr.le
    filter_upwards [hbm 0, hbm 1] with ω h0 h1
    filter_upwards [h0, h1] with n hn0 hn1
    have hmul := mul_le_mul hn0 hn1 (by norm_num) (measureReal_nonneg)
    norm_num at hmul; exact hmul
  have hqStar_factor_meas (m : ℕ) (k : Fin 2) : Measurable fun ω : Ωs ↦
      (bootstrapSampleLaw (Fin (m + 1)) (fun i : Fin (m + 1) ↦ Ys k i.1 ω)).real
        {y | √((m : ℝ) + 1) * (TauCeti.finiteMean ℝ y -
          TauCeti.finiteMean ℝ (fun i : Fin (m + 1) ↦ Ys k i.1 ω)) ∈ Set.Ioo (-2) 0} := by
    have hc_emp : Continuous (TauCeti.finiteMean ℝ : (Fin (m + 1) → ℝ) → ℝ) := by
      rw [show (TauCeti.finiteMean ℝ : (Fin (m + 1) → ℝ) → ℝ) =
          fun z ↦ ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (m + 1), z i from funext fun z ↦ by
        rw [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul]]
      exact continuous_const.mul (continuous_finsetSum Finset.univ fun _ _ ↦ continuous_apply _)
    have heq (ω : Ωs) :
        (bootstrapSampleLaw (Fin (m + 1)) (fun i : Fin (m + 1) ↦ Ys k i.1 ω)).real
          {y | √((m : ℝ) + 1) * (TauCeti.finiteMean ℝ y -
            TauCeti.finiteMean ℝ (fun i : Fin (m + 1) ↦ Ys k i.1 ω)) ∈ Set.Ioo (-2) 0} =
          (((m + 1 : ℕ) : ℝ) ^ (m + 1))⁻¹ * ∑ σ : Fin (m + 1) → Fin (m + 1),
            Set.indicator (Set.Ioo (-2 : ℝ) 0) (fun _ ↦ (1 : ℝ))
              (√((m : ℝ) + 1) * (TauCeti.finiteMean ℝ (fun i ↦ Ys k (σ i).1 ω) -
                TauCeti.finiteMean ℝ (fun i : Fin (m + 1) ↦ Ys k i.1 ω))) := by
      let Sω : Set (Fin (m + 1) → ℝ) := {y | √((m : ℝ) + 1) * (TauCeti.finiteMean ℝ y -
        TauCeti.finiteMean ℝ (fun i : Fin (m + 1) ↦ Ys k i.1 ω)) ∈ Set.Ioo (-2) 0}
      have hSω : MeasurableSet Sω :=
        (isOpen_Ioo.preimage (continuous_const.mul (hc_emp.sub continuous_const))).measurableSet
      have hsm : StronglyMeasurable (Set.indicator Sω (fun _ ↦ (1 : ℝ))) :=
        stronglyMeasurable_const.indicator hSω
      rw [← integral_indicator_one hSω]
      change (∫ y, Set.indicator Sω (fun _ ↦ (1 : ℝ)) y ∂bootstrapSampleLaw (Fin (m + 1))
        (fun i : Fin (m + 1) ↦ Ys k i.1 ω)) = _
      rw [integral_bootstrapSampleLaw hsm]
      simp only [Fintype.card_fin, smul_eq_mul]; rfl
    simp_rw [heq]
    refine (Finset.measurable_sum Finset.univ fun σ _ ↦ ?_).const_mul _
    have hm_emp (f : Fin (m + 1) → Ωs → ℝ) (hf : ∀ i, Measurable (f i)) :
        Measurable fun ω ↦ TauCeti.finiteMean ℝ (fun i : Fin (m + 1) ↦ f i ω) := by
      simp_rw [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul]
      exact (Finset.measurable_sum Finset.univ fun i _ ↦ hf i).const_mul _
    have hstat : Measurable fun ω ↦ √((m : ℝ) + 1) *
        (TauCeti.finiteMean ℝ (fun i ↦ Ys k (σ i).1 ω) -
          TauCeti.finiteMean ℝ (fun i : Fin (m + 1) ↦ Ys k i.1 ω)) :=
      ((hm_emp _ fun i ↦ hs.2.1 k (σ i).1).sub (hm_emp _ fun i ↦ hs.2.1 k i.1)).const_mul _
    exact (measurable_const.indicator measurableSet_Ioo).comp hstat
  have hqStar_meas (m : ℕ) : Measurable (qStar m) :=
    (hqStar_factor_meas m 0).mul (hqStar_factor_meas m 1)
  let GoodSeq (N : ℕ) : Set Ωs :=
    {ω | (∀ (k : Fin 2) (i : ℕ), Xs k i ω = WithLp.toLp 2 fun _ : Fin 1 ↦ μX k) ∧
      (∀ (k : Fin 2) (i : ℕ), (E k i ω) ^ 2 = 1) ∧ ∀ m ≥ N, (1 / 25 : ℝ) ≤ qStar m ω}
  have hGoodSeq_meas (N : ℕ) : MeasurableSet (GoodSeq N) := by
    have heq : GoodSeq N =
        (⋂ (k : Fin 2) (i : ℕ), Xs k i ⁻¹' {WithLp.toLp 2 fun _ : Fin 1 ↦ μX k}) ∩
        (⋂ (k : Fin 2) (i : ℕ), (fun ω ↦ (E k i ω) ^ 2) ⁻¹' {1}) ∩
        (⋂ (m : ℕ) (_ : N ≤ m), qStar m ⁻¹' Set.Ici (1 / 25)) := by
      ext ω
      simp only [GoodSeq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
        Set.mem_singleton_iff, Set.mem_Ici, Set.mem_ofPred_eq, and_assoc]
    rw [heq]
    refine ((MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun i ↦
        (hs.1 k i) (measurableSet_singleton _)).inter
      (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun i ↦
        ((hE_meas k i).pow_const 2) (measurableSet_singleton _))).inter
      (MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
        (hqStar_meas m) measurableSet_Ici)
  have hGoodSeq_mono : Monotone GoodSeq := fun a b hab ω hω ↦
    ⟨hω.1, hω.2.1, fun m hm ↦ hω.2.2 m (hab.trans hm)⟩
  have hGoodSeq_univ : Ps (⋃ N : ℕ, GoodSeq N) = 1 := by
    have hae : ∀ᵐ ω ∂Ps, ω ∈ ⋃ N : ℕ, GoodSeq N := by
      filter_upwards [hae_X, hE_ae_sq, hae_qStar] with ω h1 h2 h3
      obtain ⟨N, hN⟩ := eventually_atTop.mp h3
      exact Set.mem_iUnion.mpr ⟨N, h1, h2, hN⟩
    have hc : Ps (⋃ N : ℕ, GoodSeq N)ᶜ = 0 := ae_iff.mp hae
    have hu : (1 : ℝ≥0∞) ≤ Ps (⋃ N : ℕ, GoodSeq N) + Ps (⋃ N : ℕ, GoodSeq N)ᶜ := by
      rw [← measure_univ (μ := Ps), ← Set.union_compl_self (⋃ N : ℕ, GoodSeq N)]
      exact measure_union_le _ _
    rw [hc, add_zero] at hu
    exact le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq measure_univ) hu
  have hGoodSeq_tend := tendsto_measure_iUnion_atTop (μ := Ps) hGoodSeq_mono
  rw [hGoodSeq_univ] at hGoodSeq_tend
  have hGoodSeq_real : Tendsto (fun N ↦ Ps.real (GoodSeq N)) atTop (𝓝 1) := by
    simpa only [Measure.real, ENNReal.toReal_one, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hGoodSeq_tend
  obtain ⟨N₁, hN₁⟩ := (hGoodSeq_real.eventually
    (lt_mem_nhds (by linarith : (1 : ℝ) - δ₀ / 4 < 1))).exists
  let F_boot (n : ℕ) (ω : Ωs) : ℝ := multivariateCdf ((stratifiedBootstrapSampleLaw
    (prefixX Xs (fun _ ↦ n + 1) ω) (prefixY Ys (fun _ ↦ n + 1) ω)).map fun p ↦
      √((n : ℝ) + 1) • (θHatStar n p - θHat n ω)) t
  let F_pop (n : ℕ) : ℝ := multivariateCdf (Ps.map fun ω' ↦ √((n : ℝ) + 1) •
    (θHat n ω' - θ₀)) t
  have hex_Fb (m : ℕ) : ∃ F' : Ωs → ℝ, Measurable F' ∧ F' =ᵐ[Ps] F_boot m :=
    exists_measurable_F_boot_approx μX hs.2.1 hae_X hE_ae_sq hθ_aem hθStar_aem t m
  choose F_boot' hF_boot'_meas hF_boot_ae using hex_Fb
  let ConvSeq' (N : ℕ) : Set Ωs := {ω | ∀ m ≥ N, |F_boot' m ω - F_pop m| < 1 / 32}
  have hConv'_meas (N : ℕ) : MeasurableSet (ConvSeq' N) := by
    have heq : ConvSeq' N =
        ⋂ (m : ℕ) (_ : N ≤ m), (fun ω ↦ |F_boot' m ω - F_pop m|) ⁻¹' Set.Iio (1 / 32) := by
      ext ω; simp [ConvSeq']
    rw [heq]
    exact MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
      ((continuous_abs.measurable.comp ((hF_boot'_meas m).sub_const _)) measurableSet_Iio)
  have hConv'_mono : Monotone ConvSeq' := fun a b hab ω hω m hm ↦ hω m (hab.trans hm)
  have hConv'_univ : Ps (⋃ N : ℕ, ConvSeq' N) = 1 := by
    have hae : ∀ᵐ ω ∂Ps, ω ∈ ⋃ N : ℕ, ConvSeq' N := by
      filter_upwards [hlim, ae_all_iff.mpr hF_boot_ae] with ω hω hFb
      have hlt : ∀ᶠ m in atTop, multivariateKolmogorovDist
          (multivariateCdf ((stratifiedBootstrapSampleLaw (prefixX Xs (fun _ ↦ m + 1) ω)
            (prefixY Ys (fun _ ↦ m + 1) ω)).map fun p ↦
              √((m : ℝ) + 1) • (θHatStar m p - θHat m ω)))
          (multivariateCdf (Ps.map fun ω' ↦ √((m : ℝ) + 1) • (θHat m ω' - θ₀))) < 1 / 32 :=
        hω.eventually (gt_mem_nhds (by norm_num))
      obtain ⟨N, hN⟩ := eventually_atTop.mp hlt
      refine Set.mem_iUnion.mpr ⟨N, fun m hm ↦ ?_⟩
      let x := prefixX Xs (fun _ ↦ m + 1) ω; let y := prefixY Ys (fun _ ↦ m + 1) ω
      have hae_b : AEMeasurable (fun p ↦ √((m : ℝ) + 1) • (θHatStar m p - θHat m ω))
          (stratifiedBootstrapSampleLaw x y) :=
        ((continuous_const_smul (√((m : ℝ) + 1))).measurable.comp_aemeasurable
          ((hθStar_aem m ω).sub_const (θHat m ω)))
      have hae_p : AEMeasurable (fun ω' ↦ √((m : ℝ) + 1) • (θHat m ω' - θ₀)) Ps :=
        ((continuous_const_smul (√((m : ℝ) + 1))).measurable.comp_aemeasurable
          ((hθ_aem m).sub_const θ₀))
      have : IsProbabilityMeasure ((stratifiedBootstrapSampleLaw x y).map fun p ↦
          √((m : ℝ) + 1) • (θHatStar m p - θHat m ω)) :=
        (Measure.isProbabilityMeasure_map_iff hae_b).mpr inferInstance
      have : IsProbabilityMeasure (Ps.map fun ω' ↦ √((m : ℝ) + 1) • (θHat m ω' - θ₀)) :=
        (Measure.isProbabilityMeasure_map_iff hae_p).mpr inferInstance
      rw [hFb m]
      exact (abs_multivariateCdf_sub_le_multivariateKolmogorovDist _ _ t).trans_lt (hN m hm)
    have hc : Ps (⋃ N : ℕ, ConvSeq' N)ᶜ = 0 := ae_iff.mp hae
    have hu : (1 : ℝ≥0∞) ≤ Ps (⋃ N : ℕ, ConvSeq' N) + Ps (⋃ N : ℕ, ConvSeq' N)ᶜ := by
      rw [← measure_univ (μ := Ps), ← Set.union_compl_self (⋃ N : ℕ, ConvSeq' N)]
      exact measure_union_le _ _
    rw [hc, add_zero] at hu
    exact le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq measure_univ) hu
  have hConv'_tend := tendsto_measure_iUnion_atTop (μ := Ps) hConv'_mono
  rw [hConv'_univ] at hConv'_tend
  have hConv'_real : Tendsto (fun N ↦ Ps.real (ConvSeq' N)) atTop (𝓝 1) := by
    simpa only [Measure.real, ENNReal.toReal_one, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hConv'_tend
  obtain ⟨N₂, hN₂⟩ := (hConv'_real.eventually
    (lt_mem_nhds (by linarith : (1 : ℝ) - δ₀ / 4 < 1))).exists
  obtain ⟨n, ⟨⟨⟨hn_1600, hn_N1⟩, hn_N2⟩, hn_A⟩⟩ :=
    ((((eventually_ge_atTop 1600).and (eventually_ge_atTop N₁)).and
      (eventually_ge_atTop N₂)).and hA_ge).exists
  have hGood_compl : Ps.real (GoodSeq N₁)ᶜ < δ₀ / 4 := by
    have hc := measure_compl (hGoodSeq_meas N₁) (measure_ne_top Ps _)
    rw [measure_univ] at hc
    have hle1 : Ps (GoodSeq N₁) ≤ 1 := (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    have hreal : Ps.real (GoodSeq N₁)ᶜ = 1 - Ps.real (GoodSeq N₁) := by
      simp only [Measure.real, hc, ENNReal.toReal_sub_of_le hle1 ENNReal.one_ne_top,
        ENNReal.toReal_one]
    linarith
  have hConv_compl : Ps.real (ConvSeq' N₂)ᶜ < δ₀ / 4 := by
    have hc := measure_compl (hConv'_meas N₂) (measure_ne_top Ps _)
    rw [measure_univ] at hc
    have hle1 : Ps (ConvSeq' N₂) ≤ 1 := (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    have hreal : Ps.real (ConvSeq' N₂)ᶜ = 1 - Ps.real (ConvSeq' N₂) := by
      simp only [Measure.real, hc, ENNReal.toReal_sub_of_le hle1 ENNReal.one_ne_top,
        ENNReal.toReal_one]
    linarith
  let U_est := toMeasurable Ps {ω | ¬ IsOtEstimator Θ π (prefixX Xs (fun _ ↦ n + 1) ω)
    (prefixY Ys (fun _ ↦ n + 1) ω) (θHat n ω)}
  let U_estS := toMeasurable Ps {ω | ¬ ∀ᵐ p ∂(stratifiedBootstrapSampleLaw
    (prefixX Xs (fun _ ↦ n + 1) ω) (prefixY Ys (fun _ ↦ n + 1) ω)),
    IsOtEstimator Θ π p.1 p.2 (θHatStar n p)}
  let U_Fb := toMeasurable Ps {ω | F_boot' n ω ≠ F_boot n ω}
  have hU_est : Ps.real U_est = 0 := by
    rw [Measure.real, measure_toMeasurable, ae_iff.mp (hEst n), ENNReal.toReal_zero]
  have hU_estS : Ps.real U_estS = 0 := by
    rw [Measure.real, measure_toMeasurable, ae_iff.mp (hEstStar n), ENNReal.toReal_zero]
  have hU_Fb : Ps.real U_Fb = 0 := by
    rw [Measure.real, measure_toMeasurable, ae_iff.mp (hF_boot_ae n), ENNReal.toReal_zero]
  let Bad := (GoodSeq N₁)ᶜ ∪ (ConvSeq' N₂)ᶜ ∪ U_est ∪ U_estS ∪ U_Fb
  have hBad_lt : Ps.real Bad < δ₀ := by
    have hu1 := measureReal_union_le (μ := Ps)
      ((GoodSeq N₁)ᶜ ∪ (ConvSeq' N₂)ᶜ ∪ U_est ∪ U_estS) U_Fb
    have hu2 := measureReal_union_le (μ := Ps) ((GoodSeq N₁)ᶜ ∪ (ConvSeq' N₂)ᶜ ∪ U_est) U_estS
    have hu3 := measureReal_union_le (μ := Ps) ((GoodSeq N₁)ᶜ ∪ (ConvSeq' N₂)ᶜ) U_est
    have hu4 := measureReal_union_le (μ := Ps) (GoodSeq N₁)ᶜ (ConvSeq' N₂)ᶜ
    dsimp only [Bad]
    linarith
  have ⟨ω, hω_A, hω_nBad⟩ : ∃ ω ∈ A n, ω ∉ Bad := by
    by_contra hnone; push Not at hnone
    exact not_lt_of_ge (hn_A.trans (measureReal_mono hnone)) hBad_lt
  have hω_good : ω ∈ GoodSeq N₁ := by
    by_contra hnot; exact hω_nBad (Or.inl (Or.inl (Or.inl (Or.inl hnot))))
  have hω_conv : ω ∈ ConvSeq' N₂ := by
    by_contra hnot; exact hω_nBad (Or.inl (Or.inl (Or.inl (Or.inr hnot))))
  have hω_est : IsOtEstimator Θ π (prefixX Xs (fun _ ↦ n + 1) ω)
      (prefixY Ys (fun _ ↦ n + 1) ω) (θHat n ω) := by
    by_contra hnot; exact hω_nBad (Or.inl (Or.inl (Or.inr (subset_toMeasurable Ps _ hnot))))
  have hω_estS : ∀ᵐ p ∂(stratifiedBootstrapSampleLaw (prefixX Xs (fun _ ↦ n + 1) ω)
      (prefixY Ys (fun _ ↦ n + 1) ω)), IsOtEstimator Θ π p.1 p.2 (θHatStar n p) := by
    by_contra hnot; exact hω_nBad (Or.inl (Or.inr (subset_toMeasurable Ps _ hnot)))
  have hω_Fb : F_boot' n ω = F_boot n ω := by
    by_contra hnot; exact hω_nBad (Or.inr (subset_toMeasurable Ps _ hnot))
  have hF_pop_lower : 1 - 1 / 200 ≤ F_pop n := hFn_lower n hn_1600
  have hconv_n : |F_boot n ω - F_pop n| < 1 / 32 := by rw [← hω_Fb]; exact hω_conv n hn_N2
  exact rademacher_omega_contradiction n hn_1600 ω hω_good.1 hω_good.2.1 hω_est hω_estS
    (hθStar_aem n ω) hω_A.1 hω_A.2 (hω_good.2.2 n hn_N1) (by linarith [(abs_lt.mp hconv_n).1])

end BootstrapRademacherCounterexample

end Papers.arxiv_2403_00140
