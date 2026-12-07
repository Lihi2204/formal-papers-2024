module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Badolle, Ankit Gupta, Mustafa
   Khammash, "Unbiased Estimation of Second-Order Parameter Sensitivities for Stochastic
   Reaction Networks", arXiv:2410.11471v1, https://arxiv.org/abs/2410.11471, DOI:
   https://doi.org/10.1137/24m1710097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11471.JointDoubleBPABranches

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrability and Unbiasedness of Joint-Space Double BPA Estimators

Proves `Integrable` and unbiasedness (`𝔼[estimator] = S_θ^{(i,j)}(x₀, f, T)`) on the single joint
probability space `(DoubleBPASpace N M, doubleBPALaw net θ x₀)` from `JointDoubleBPA.lean` for
both:

1. the unmodulated Double BPA estimator `doubleBPAEstimator` (`integrable_doubleBPAEstimator`,
   `integral_doubleBPAEstimator_eq_secondOrderSensitivity`, corresponding to Eq. (21) / Section
   3.1.2, `main.tex:346-408`); and
2. the full Bernoulli-modulated Algorithm 1 estimator `bernoulliDoubleBPAEstimator`
   (`integrable_bernoulliDoubleBPAEstimator`,
   `integral_bernoulliDoubleBPAEstimator_eq_secondOrderSensitivity`, corresponding to Section
   3.1.3, Eqs. (24)–(25), `main.tex:415-483`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal Interval Matrix NNReal Topology

namespace Papers.arxiv_2410_11471

private local instance instSigmaFiniteSrnSplitCouplingLawUnbiased2 {N M d : ℕ}
    (net : ReactionNetwork N M d) (θ : Fin d → ℝ) (x₁ x₂ : Fin N → ℕ) :
    SigmaFinite (net.srnSplitCouplingLaw θ x₁ x₂) := by
  have := instIsProbabilityMeasureSrnSplitCouplingLaw net θ x₁ x₂
  exact @IsFiniteMeasure.toSigmaFinite _ _ _ inferInstance

private local instance instSFiniteSrnSplitCouplingLawUnbiased2 {N M d : ℕ}
    (net : ReactionNetwork N M d) (θ : Fin d → ℝ) (x₁ x₂ : Fin N → ℕ) :
    SFinite (net.srnSplitCouplingLaw θ x₁ x₂) := by
  have := instSigmaFiniteSrnSplitCouplingLawUnbiased2 net θ x₁ x₂
  exact inferInstance

section SecondOrderAndMain

variable {N M d : ℕ}

private lemma lintegral_secondBranch_inner_sum_le (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U) {i j : Fin d}
    (hreg : net.SatisfiesPropensityRegularityOn U i j) {f : (Fin N → ℕ) → ℝ}
    (hf : HasPolyGrowth f) {θ : Fin d → ℝ} (hθ : θ ∈ U) (T : ℝ≥0) :
    ∃ C₀ ≥ (0 : ℝ), ∃ m₀ : ℕ, ∀ (ω : MainPath N) (p : ℕ) (k : Fin M),
      jumpTime ω p < (T : ℝ≥0∞) →
      (∑' q : ℕ, ∑ fstSide : Bool, ∑ ℓ : Fin M,
        ∫⁻ ω₁, (if jumpTime ω₁ q < (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞) then
          ∫⁻ u₂ : unitInterval,
            ‖let y := if fstSide then (ω₁ q).1.1 else (ω₁ q).1.2
             let ω₂ := sampleCoupledPath net θ y (net.srnJumpMap ℓ y) u₂
             let rem : ℝ≥0∞ := (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞)
             (if fstSide then (-1 : ℝ) else 1) *
               partialDeriv i (net.propensity k (ω p).1) θ *
               partialDeriv j (net.propensity ℓ y) θ *
               ∫ u in (jumpTime ω₁ q).toReal..(min (jumpTime ω₁ (q + 1)) rem).toReal,
                 ∫ s in (jumpTime ω p).toReal..
                   min ((min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal) ((T : ℝ) - u),
                   (f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
                     f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1)‖ₑ ∂volume
        else 0) ∂net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1)) ≤
        ENNReal.ofReal (jumpIntervalLen ω T p * (C₀ * popLyapunov m₀ (ω p).1)) := by
  obtain ⟨K₂, hK₂, m₂, hslice⟩ := lintegral_secondTerm_slice_le net hdyn hreg hf hθ T
  obtain ⟨_, hpi, _, _⟩ := (ReactionNetwork.satisfiesPropensityRegularityOn_def net U i j).mp hreg
  obtain ⟨Ki, hKi, mi, hbd_i⟩ := exists_uniform_nat_pow_bound hpi
  obtain ⟨cT, hcT, hpair⟩ := pairPopLyapunov_splitCoupling_le net hdyn hθ T m₂
  let C₀ := (2 : ℝ) * (M : ℝ) * K₂ * (T : ℝ) * Real.exp (cT * (T : ℝ)) *
    (1 + (1 + (net.maxStoichNorm : ℝ)) ^ m₂) * Ki
  have hC₀ : 0 ≤ C₀ := by positivity
  refine ⟨C₀, hC₀, mi + m₂, fun ω p k hp ↦ ?_⟩
  let remNN : ℝ≥0 := ((T : ℝ) - (jumpTime ω p).toReal).toNNReal
  have hrem_nn : 0 ≤ (T : ℝ) - (jumpTime ω p).toReal :=
    sub_nonneg.mpr ((ENNReal.toReal_mono ENNReal.coe_ne_top hp.le).trans_eq (ENNReal.coe_toReal T))
  have hremLT : (remNN : ℝ) ≤ (T : ℝ) := by
    rw [Real.coe_toNNReal _ hrem_nn]; linarith [ENNReal.toReal_nonneg (a := jumpTime ω p)]
  have hm_bd (q : ℕ) : Measurable (fun ω₁ : CoupledPath N ↦
      if jumpTime ω₁ q < (remNN : ℝ≥0∞) then
        ENNReal.ofReal (jumpIntervalLen ω T p * |partialDeriv i (net.propensity k (ω p).1) θ| *
          (jumpIntervalLen ω₁ remNN q * (K₂ * pairPopLyapunov m₂ (ω₁ q).1))) else 0) :=
    Measurable.ite (measurableSet_lt (measurable_jumpTime q) measurable_const)
      (ENNReal.measurable_ofReal.comp (measurable_const.mul
        ((measurable_jumpIntervalLen remNN q).mul (measurable_const.mul
          ((measurable_of_countable (pairPopLyapunov m₂)).comp
            (measurable_fst.comp (measurable_pi_apply q))))))) measurable_const
  calc ∑' q : ℕ, ∑ fstSide : Bool, ∑ ℓ : Fin M,
        ∫⁻ ω₁, (if jumpTime ω₁ q < (remNN : ℝ≥0∞) then _ else 0)
          ∂net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1)
      ≤ ∑' q : ℕ, ∑ _fstSide : Bool, ∑ _ℓ : Fin M, ∫⁻ ω₁, (if jumpTime ω₁ q < (remNN : ℝ≥0∞) then
          ENNReal.ofReal (jumpIntervalLen ω T p * |partialDeriv i (net.propensity k (ω p).1) θ| *
            (jumpIntervalLen ω₁ remNN q * (K₂ * pairPopLyapunov m₂ (ω₁ q).1))) else 0)
          ∂net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1) :=
        tsum_le_tsum fun q ↦ Finset.sum_le_sum fun fstSide _ ↦
          Finset.sum_le_sum fun ℓ _ ↦ lintegral_mono fun ω₁ ↦ by
            by_cases hq : jumpTime ω₁ q < (remNN : ℝ≥0∞)
            · simp only [hq, ↓reduceIte]
              exact hslice ω p k hp ω₁ fstSide q ℓ hq
            · simp only [hq, ↓reduceIte, le_rfl]
    _ = ((2 : ℝ≥0∞) * (M : ℝ≥0∞)) * ∑' q : ℕ, ∫⁻ ω₁, (if jumpTime ω₁ q < (remNN : ℝ≥0∞) then
          ENNReal.ofReal (jumpIntervalLen ω T p * |partialDeriv i (net.propensity k (ω p).1) θ| *
            (jumpIntervalLen ω₁ remNN q * (K₂ * pairPopLyapunov m₂ (ω₁ q).1))) else 0)
          ∂net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fin,
          nsmul_eq_mul, ← mul_assoc, Nat.cast_ofNat, ENNReal.tsum_mul_left]
    _ = ((2 : ℝ≥0∞) * (M : ℝ≥0∞)) * ∫⁻ ω₁, (∑' q : ℕ, if jumpTime ω₁ q < (remNN : ℝ≥0∞) then
          ENNReal.ofReal (jumpIntervalLen ω T p * |partialDeriv i (net.propensity k (ω p).1) θ| *
            (jumpIntervalLen ω₁ remNN q * (K₂ * pairPopLyapunov m₂ (ω₁ q).1))) else 0)
          ∂net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1) := by
        rw [← lintegral_tsum fun q ↦ (hm_bd q).aemeasurable]
    _ ≤ ((2 : ℝ≥0∞) * (M : ℝ≥0∞)) * ∫⁻ ω₁, ENNReal.ofReal
          ((jumpIntervalLen ω T p * |partialDeriv i (net.propensity k (ω p).1) θ| * K₂) *
            ∫ u in (0 : ℝ)..(remNN : ℝ), pairPopLyapunov m₂ (jumpProcess ω₁ u.toNNReal))
          ∂net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1) := by
        refine mul_le_mul' le_rfl (lintegral_mono_ae ?_)
        filter_upwards [ae_jumpCountAt_lt_top_srnSplitCoupling hdyn hθ (ω p).1
          (net.srnJumpMap k (ω p).1)] with ω₁ hω₁
        obtain ⟨Q, hQ⟩ := exists_range_jumpTime_lt (hω₁ remNN)
        have hite (q : ℕ) : (if jumpTime ω₁ q < (remNN : ℝ≥0∞) then
            ENNReal.ofReal (jumpIntervalLen ω T p *
              |partialDeriv i (net.propensity k (ω p).1) θ| *
              (jumpIntervalLen ω₁ remNN q * (K₂ * pairPopLyapunov m₂ (ω₁ q).1))) else 0) =
            ENNReal.ofReal (if jumpTime ω₁ q < (remNN : ℝ≥0∞) then
              jumpIntervalLen ω T p * |partialDeriv i (net.propensity k (ω p).1) θ| *
              (jumpIntervalLen ω₁ remNN q * (K₂ * pairPopLyapunov m₂ (ω₁ q).1)) else 0) := by
          split_ifs <;> simp
        simp_rw [hite]
        rw [tsum_eq_sum (s := Finset.range (Q + 1)) (fun q hq ↦ by simp [hQ q hq]),
          ← ENNReal.ofReal_sum_of_nonneg fun q _ ↦ by
            split_ifs
            · exact mul_nonneg (mul_nonneg (jumpIntervalLen_nonneg _ _ _) (abs_nonneg _))
                (mul_nonneg (jumpIntervalLen_nonneg _ _ _)
                  (mul_nonneg hK₂ (pairPopLyapunov_nonneg _ _)))
            · exact le_rfl]
        refine ENNReal.ofReal_le_ofReal ?_
        have hts : (∑' q : ℕ, if jumpTime ω₁ q < (remNN : ℝ≥0∞) then
            jumpIntervalLen ω T p * |partialDeriv i (net.propensity k (ω p).1) θ| *
              (jumpIntervalLen ω₁ remNN q * (K₂ * pairPopLyapunov m₂ (ω₁ q).1)) else 0) =
            ∑ q ∈ Finset.range (Q + 1), if jumpTime ω₁ q < (remNN : ℝ≥0∞) then
              jumpIntervalLen ω T p * |partialDeriv i (net.propensity k (ω p).1) θ| *
                (jumpIntervalLen ω₁ remNN q * (K₂ * pairPopLyapunov m₂ (ω₁ q).1)) else 0 :=
          tsum_eq_sum fun q hq ↦ by simp [hQ q hq]
        rw [← hts]
        exact tsum_jumpTime_lt_le_integral (hω₁ remNN) fun q _ ↦ by ring_nf; exact le_rfl
    _ = ((2 : ℝ≥0∞) * (M : ℝ≥0∞)) * (ENNReal.ofReal
          (jumpIntervalLen ω T p * |partialDeriv i (net.propensity k (ω p).1) θ| * K₂) *
          ENNReal.ofReal (∫ ω₁, (∫ u in (0 : ℝ)..(remNN : ℝ),
            pairPopLyapunov m₂ (jumpProcess ω₁ u.toNNReal))
            ∂net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1))) := by
        have hfac_nn : 0 ≤ jumpIntervalLen ω T p *
            |partialDeriv i (net.propensity k (ω p).1) θ| * K₂ :=
          mul_nonneg (mul_nonneg (jumpIntervalLen_nonneg _ _ _) (abs_nonneg _)) hK₂
        have hp_int := (hpair (ω p).1 (net.srnJumpMap k (ω p).1) hremLT).1
        simp_rw [ENNReal.ofReal_mul hfac_nn]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ofReal_integral_eq_lintegral_ofReal hp_int (ae_of_all _ fun _ ↦
            intervalIntegral.integral_nonneg remNN.coe_nonneg fun _ _ ↦ pairPopLyapunov_nonneg _ _)]
    _ ≤ ENNReal.ofReal (jumpIntervalLen ω T p * (C₀ * popLyapunov (mi + m₂) (ω p).1)) := by
        have hfac_nn : 0 ≤ jumpIntervalLen ω T p *
            |partialDeriv i (net.propensity k (ω p).1) θ| * K₂ :=
          mul_nonneg (mul_nonneg (jumpIntervalLen_nonneg _ _ _) (abs_nonneg _)) hK₂
        rw [show (2 : ℝ≥0∞) * (M : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) * (M : ℝ)) from by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast],
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hbd1 := hpair (ω p).1 (net.srnJumpMap k (ω p).1) hremLT |>.2
        have hbd2 := pairPopLyapunov_srnJumpMap_le net m₂ k (ω p).1
        have hbd3 := hbd_i k (ω p).1 θ hθ
        calc (2 : ℝ) * (M : ℝ) *
              (jumpIntervalLen ω T p * |partialDeriv i (net.propensity k (ω p).1) θ| * K₂ *
                ∫ ω₁, (∫ u in (0 : ℝ)..(remNN : ℝ),
                  pairPopLyapunov m₂ (jumpProcess ω₁ u.toNNReal))
                  ∂net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1))
            ≤ (2 : ℝ) * (M : ℝ) *
              (jumpIntervalLen ω T p * (Ki * popLyapunov mi (ω p).1) * K₂ *
                ((T : ℝ) * Real.exp (cT * (T : ℝ)) *
                  ((1 + (1 + (net.maxStoichNorm : ℝ)) ^ m₂) * popLyapunov m₂ (ω p).1))) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ ?_ ?_) (by positivity)
              · exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hbd3 (jumpIntervalLen_nonneg _ _ _)) hK₂
              · exact hbd1.trans (mul_le_mul_of_nonneg_left hbd2 (by positivity))
              · exact integral_nonneg fun ω₁ ↦
                  intervalIntegral.integral_nonneg remNN.coe_nonneg fun _ _ ↦
                    pairPopLyapunov_nonneg _ _
              · exact mul_nonneg (mul_nonneg (jumpIntervalLen_nonneg _ _ _)
                  (mul_nonneg hKi (popLyapunov_nonneg _ _))) hK₂
          _ = jumpIntervalLen ω T p * (C₀ * (popLyapunov mi (ω p).1 * popLyapunov m₂ (ω p).1)) := by
              dsimp [C₀]; ring
          _ = jumpIntervalLen ω T p * (C₀ * popLyapunov (mi + m₂) (ω p).1) := by
              rw [popLyapunov_mul]

private lemma tsum_lintegral_secondBranch_lt_top (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U) {i j : Fin d}
    (hreg : net.SatisfiesPropensityRegularityOn U i j) {f : (Fin N → ℕ) → ℝ}
    (hf : HasPolyGrowth f) {θ : Fin d → ℝ} (hθ : θ ∈ U) (x₀ : Fin N → ℕ) (T : ℝ≥0) :
    (∑' idx : SecondOrderSeedIdx M,
      ∫⁻ z, ‖secondBranch net i j θ f T idx z‖ₑ ∂doubleBPALaw net θ x₀) < ⊤ := by
  obtain ⟨C₀, hC₀, m₀, hinner_bd⟩ := lintegral_secondBranch_inner_sum_le net hdyn hreg hf hθ T
  have htail (ω : MainPath N) (p : ℕ) (k : Fin M) (fstSide : Bool) (q : ℕ) (ℓ : Fin M) :
      (∫⁻ r : unitInterval × unitInterval × unitInterval × unitInterval,
        ‖secondBranch net i j θ f T (p, k, fstSide, q, ℓ)
          (sect2Map p k fstSide q ℓ (ω, r))‖ₑ
        ∂(volume.prod (volume.prod (volume.prod volume)))) =
      if jumpTime ω p < (T : ℝ≥0∞) then
        ∫⁻ ω₁, (if jumpTime ω₁ q < (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞) then
          ∫⁻ u₂ : unitInterval,
            ‖let y := if fstSide then (ω₁ q).1.1 else (ω₁ q).1.2
             let ω₂ := sampleCoupledPath net θ y (net.srnJumpMap ℓ y) u₂
             let rem : ℝ≥0∞ := (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞)
             (if fstSide then (-1 : ℝ) else 1) *
               partialDeriv i (net.propensity k (ω p).1) θ *
               partialDeriv j (net.propensity ℓ y) θ *
               ∫ u in (jumpTime ω₁ q).toReal..(min (jumpTime ω₁ (q + 1)) rem).toReal,
                 ∫ s in (jumpTime ω p).toReal..
                   min ((min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal) ((T : ℝ) - u),
                   (f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
                     f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1)‖ₑ ∂volume
        else 0) ∂net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1)
      else 0 := by
    let ff := fun r ↦ secondBranch net i j θ f T (p, k, fstSide, q, ℓ) (sect2Map p k fstSide q ℓ r)
    have hm_ff : Measurable ff :=
      (measurable_secondBranch net i j θ f T _).comp (measurable_sect2Map p k fstSide q ℓ)
    change ∫⁻ r, ‖ff (ω, r)‖ₑ ∂(volume.prod (volume.prod (volume.prod volume))) = _
    rw [lintegral_prod (fun y : unitInterval × unitInterval × unitInterval × unitInterval ↦
        ‖ff (ω, y)‖ₑ)
      (hm_ff.aestronglyMeasurable.eNorm.comp_measurable (measurable_const.prodMk measurable_id))]
    by_cases hp : jumpTime ω p < (T : ℝ≥0∞)
    · simp only [hp, ↓reduceIte]
      have hm_pair := measurable_secondBranch_slice_pair net i j θ f T ω p k hp fstSide q ℓ
      let φ₁ : CoupledPath N → ℝ≥0∞ := fun ω₁ ↦
        if jumpTime ω₁ q < (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞) then
          ∫⁻ u₂ : unitInterval,
            ‖let y := if fstSide then (ω₁ q).1.1 else (ω₁ q).1.2
             let ω₂ := sampleCoupledPath net θ y (net.srnJumpMap ℓ y) u₂
             let rem : ℝ≥0∞ := (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞)
             (if fstSide then (-1 : ℝ) else 1) *
               partialDeriv i (net.propensity k (ω p).1) θ *
               partialDeriv j (net.propensity ℓ y) θ *
               ∫ u in (jumpTime ω₁ q).toReal..(min (jumpTime ω₁ (q + 1)) rem).toReal,
                 ∫ s in (jumpTime ω p).toReal..
                   min ((min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal) ((T : ℝ) - u),
                   (f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
                     f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1)‖ₑ ∂volume
        else 0
      have hφ₁_eq : φ₁ = fun ω₁ ↦ ∫⁻ u₂ : unitInterval,
          ‖if jumpTime ω₁ q < (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞) then
            let y := if fstSide then (ω₁ q).1.1 else (ω₁ q).1.2
            let ω₂ := sampleCoupledPath net θ y (net.srnJumpMap ℓ y) u₂
            let rem : ℝ≥0∞ := (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞)
            (if fstSide then (-1 : ℝ) else 1) *
              partialDeriv i (net.propensity k (ω p).1) θ *
              partialDeriv j (net.propensity ℓ y) θ *
              ∫ u in (jumpTime ω₁ q).toReal..(min (jumpTime ω₁ (q + 1)) rem).toReal,
                ∫ s in (jumpTime ω p).toReal..
                  min ((min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal) ((T : ℝ) - u),
                  (f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
                    f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1)
          else 0‖ₑ ∂volume := by
        ext ω₁; dsimp only [φ₁]
        by_cases hq : jumpTime ω₁ q < (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞)
        · simp only [hq, ↓reduceIte]
        · simp only [hq, ↓reduceIte, eNorm_zero, lintegral_zero]
      have hm_φ₁ : Measurable φ₁ := hφ₁_eq ▸ hm_pair.eNorm.lintegral_prod_right'
      have heq_u₁ (u₁ : unitInterval) :
          (∫⁻ b₁ub : unitInterval × unitInterval × unitInterval,
              ‖ff (ω, u₁, b₁ub)‖ₑ ∂(volume.prod (volume.prod volume))) =
            φ₁ (sampleCoupledPath net θ (ω p).1 (net.srnJumpMap k (ω p).1) u₁) := by
        rw [lintegral_prod (fun y : unitInterval × unitInterval × unitInterval ↦ ‖ff (ω, u₁, y)‖ₑ)
          (hm_ff.aestronglyMeasurable.eNorm.comp_measurable (measurable_const.prodMk
            (measurable_const.prodMk measurable_id)))]
        have hb1_eq (b₁ : unitInterval) :
            (∫⁻ ub : unitInterval × unitInterval, ‖ff (ω, u₁, b₁, ub)‖ₑ ∂(volume.prod volume)) =
              φ₁ (sampleCoupledPath net θ (ω p).1 (net.srnJumpMap k (ω p).1) u₁) := by
          rw [lintegral_prod (fun y : unitInterval × unitInterval ↦ ‖ff (ω, u₁, b₁, y)‖ₑ)
            (hm_ff.aestronglyMeasurable.eNorm.comp_measurable (measurable_const.prodMk
              (measurable_const.prodMk (measurable_const.prodMk measurable_id))))]
          have hu2_eq (u₂ : unitInterval) :
              (∫⁻ b₂ : unitInterval, ‖ff (ω, u₁, b₁, u₂, b₂)‖ₑ ∂volume) =
                if jumpTime (sampleCoupledPath net θ (ω p).1 (net.srnJumpMap k (ω p).1) u₁) q <
                    (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞) then
                  ‖jointSecondTermBranchValue net i j θ f T
                    (sect2Map p k fstSide q ℓ (ω, u₁, 0, u₂, 0)) p k fstSide q ℓ‖ₑ else 0 := by
            have hc (b₂ : unitInterval) : ff (ω, u₁, b₁, u₂, b₂) =
                if jumpTime (sampleCoupledPath net θ (ω p).1 (net.srnJumpMap k (ω p).1) u₁) q <
                    (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞) then
                  jointSecondTermBranchValue net i j θ f T
                    (sect2Map p k fstSide q ℓ (ω, u₁, 0, u₂, 0)) p k fstSide q ℓ else 0 := by
              dsimp only [ff]
              simp only [secondBranch_def, jointSecondTermBranchValue_def,
                jointSecondOrderPath_def, jointFirstOrderPath_def, sect2Map_def,
                Function.update_self, hp, true_and]
            simp_rw [hc, apply_ite eNorm, eNorm_zero, lintegral_const, measure_univ, mul_one]
          simp_rw [hu2_eq]
          by_cases hq : jumpTime (sampleCoupledPath net θ (ω p).1 (net.srnJumpMap k (ω p).1) u₁) q <
              (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞)
          · simp only [φ₁, hq, ↓reduceIte]
            refine lintegral_congr fun u₂ ↦ congrArg (‖·‖ₑ) ?_
            simp only [jointSecondTermBranchValue_def, jointSecondOrderPath_def,
              jointFirstOrderPath_def, sect2Map_def, Function.update_self]
          · simp only [φ₁, hq, ↓reduceIte, lintegral_zero]
        simp_rw [hb1_eq, lintegral_const, measure_univ, mul_one]
      simp_rw [heq_u₁]
      rw [← lintegral_map hm_φ₁ (measurable_sampleCoupledPath _ _ _ _),
        map_volume_sampleCoupledPath]
    · simp only [hp, ↓reduceIte]
      have h0 : ∀ u₁ x, ff (ω, u₁, x) = 0 := fun u₁ x ↦ by
        simp [ff, secondBranch_def, sect2Map_def, hp]
      simp [h0]
  have hpiece (p : ℕ) (k : Fin M) (fstSide : Bool) (q : ℕ) (ℓ : Fin M) :
      ∫⁻ z, ‖secondBranch net i j θ f T (p, k, fstSide, q, ℓ) z‖ₑ ∂doubleBPALaw net θ x₀ =
        ∫⁻ ω, (if jumpTime ω p < (T : ℝ≥0∞) then
          ∫⁻ ω₁, (if jumpTime ω₁ q < (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞) then
            ∫⁻ u₂ : unitInterval,
              ‖let y := if fstSide then (ω₁ q).1.1 else (ω₁ q).1.2
               let ω₂ := sampleCoupledPath net θ y (net.srnJumpMap ℓ y) u₂
               let rem : ℝ≥0∞ := (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞)
               (if fstSide then (-1 : ℝ) else 1) *
                 partialDeriv i (net.propensity k (ω p).1) θ *
                 partialDeriv j (net.propensity ℓ y) θ *
                 ∫ u in (jumpTime ω₁ q).toReal..(min (jumpTime ω₁ (q + 1)) rem).toReal,
                   ∫ s in (jumpTime ω p).toReal..
                     min ((min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal) ((T : ℝ) - u),
                     (f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
                       f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1)‖ₑ ∂volume
          else 0) ∂net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1)
        else 0) ∂net.srnLaw θ x₀ := by
    let ff := fun r ↦ secondBranch net i j θ f T (p, k, fstSide, q, ℓ) (sect2Map p k fstSide q ℓ r)
    have hm_ff : Measurable ff :=
      (measurable_secondBranch net i j θ f T _).comp (measurable_sect2Map p k fstSide q ℓ)
    have hmp := measurePreserving_proj2 net θ x₀ p k fstSide q ℓ
    have hcomp : (fun z ↦ ‖secondBranch net i j θ f T (p, k, fstSide, q, ℓ) z‖ₑ) =
        fun z ↦ ‖ff (z.1, z.2.1 (p, k), z.2.2.1 (p, k),
          z.2.2.2.1 (p, k, fstSide, q, ℓ), z.2.2.2.2 (p, k, fstSide, q, ℓ))‖ₑ := by
      ext z; dsimp only [ff]
      rw [← proj2Map_def p k fstSide q ℓ z]
      exact congrArg (‖·‖ₑ) (secondBranch_comp_proj2 net i j θ f T p k fstSide q ℓ z).symm
    rw [hcomp, ← lintegral_map hm_ff.eNorm hmp.measurable, hmp.map_eq,
      lintegral_prod _ hm_ff.aestronglyMeasurable.eNorm]
    exact lintegral_congr fun ω ↦ htail ω p k fstSide q ℓ
  have hm_bd (p : ℕ) : Measurable (fun ω : MainPath N ↦
      if jumpTime ω p < (T : ℝ≥0∞) then
        ENNReal.ofReal (jumpIntervalLen ω T p * (C₀ * popLyapunov m₀ (ω p).1)) else 0) :=
    Measurable.ite (measurableSet_lt (measurable_jumpTime p) measurable_const)
      (ENNReal.measurable_ofReal.comp ((measurable_jumpIntervalLen T p).mul
        (measurable_const.mul ((measurable_of_countable (popLyapunov m₀)).comp
          (measurable_fst.comp (measurable_pi_apply p)))))) measurable_const
  calc ∑' idx : SecondOrderSeedIdx M,
        ∫⁻ z, ‖secondBranch net i j θ f T idx z‖ₑ ∂doubleBPALaw net θ x₀
      = ∑' p : ℕ, ∑ k : Fin M, ∑ fstSide : Bool, ∑' q : ℕ, ∑ ℓ : Fin M,
          ∫⁻ z, ‖secondBranch net i j θ f T (p, k, fstSide, q, ℓ) z‖ₑ
            ∂doubleBPALaw net θ x₀ := by
        rw [tsum_prod']; refine tsum_congr fun p ↦ ?_
        rw [tsum_prod', tsum_fintype]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [tsum_prod', tsum_fintype]; refine Finset.sum_congr rfl fun fstSide _ ↦ ?_
        rw [tsum_prod']; refine tsum_congr fun q ↦ ?_
        exact tsum_fintype _
    _ = ∑' p : ℕ, ∑ k : Fin M, ∑' q : ℕ, ∑ fstSide : Bool, ∑ ℓ : Fin M,
          ∫⁻ z, ‖secondBranch net i j θ f T (p, k, fstSide, q, ℓ) z‖ₑ
            ∂doubleBPALaw net θ x₀ := by
        refine tsum_congr fun p ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        exact (Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable).symm
    _ ≤ ∑' p : ℕ, ∑ k : Fin M, ∫⁻ ω, (if jumpTime ω p < (T : ℝ≥0∞) then
          ENNReal.ofReal (jumpIntervalLen ω T p * (C₀ * popLyapunov m₀ (ω p).1)) else 0)
          ∂net.srnLaw θ x₀ := by
        refine tsum_le_tsum fun p ↦ Finset.sum_le_sum fun k _ ↦ ?_
        simp_rw [hpiece p k]
        have hm_term (fstSide : Bool) (q : ℕ) (ℓ : Fin M) : Measurable (fun ω : MainPath N ↦
            if jumpTime ω p < (T : ℝ≥0∞) then
              ∫⁻ ω₁, (if jumpTime ω₁ q < (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞) then
                ∫⁻ u₂ : unitInterval,
                  ‖let y := if fstSide then (ω₁ q).1.1 else (ω₁ q).1.2
                   let ω₂ := sampleCoupledPath net θ y (net.srnJumpMap ℓ y) u₂
                   let rem : ℝ≥0∞ := (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞)
                   (if fstSide then (-1 : ℝ) else 1) *
                     partialDeriv i (net.propensity k (ω p).1) θ *
                     partialDeriv j (net.propensity ℓ y) θ *
                     ∫ u in (jumpTime ω₁ q).toReal..(min (jumpTime ω₁ (q + 1)) rem).toReal,
                       ∫ s in (jumpTime ω p).toReal..
                         min ((min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal) ((T : ℝ) - u),
                         (f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
                           f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1)‖ₑ ∂volume
              else 0) ∂net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1)
            else 0) := by
          let ff := fun r ↦ secondBranch net i j θ f T (p, k, fstSide, q, ℓ)
            (sect2Map p k fstSide q ℓ r)
          have hm_ff : Measurable ff :=
            (measurable_secondBranch net i j θ f T _).comp (measurable_sect2Map p k fstSide q ℓ)
          rw [show (fun ω : MainPath N ↦ _) =
              fun ω ↦ ∫⁻ r, ‖ff (ω, r)‖ₑ ∂(volume.prod (volume.prod (volume.prod volume))) from
            funext fun ω ↦ (htail ω p k fstSide q ℓ).symm]
          exact hm_ff.eNorm.lintegral_prod_right'
        have hm_inner_sum (q : ℕ) : Measurable (fun ω : MainPath N ↦ ∑ fstSide : Bool, ∑ ℓ : Fin M,
            if jumpTime ω p < (T : ℝ≥0∞) then
              ∫⁻ ω₁, (if jumpTime ω₁ q < (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞) then
                ∫⁻ u₂ : unitInterval,
                  ‖let y := if fstSide then (ω₁ q).1.1 else (ω₁ q).1.2
                   let ω₂ := sampleCoupledPath net θ y (net.srnJumpMap ℓ y) u₂
                   let rem : ℝ≥0∞ := (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞)
                   (if fstSide then (-1 : ℝ) else 1) *
                     partialDeriv i (net.propensity k (ω p).1) θ *
                     partialDeriv j (net.propensity ℓ y) θ *
                     ∫ u in (jumpTime ω₁ q).toReal..(min (jumpTime ω₁ (q + 1)) rem).toReal,
                       ∫ s in (jumpTime ω p).toReal..
                         min ((min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal) ((T : ℝ) - u),
                         (f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
                           f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1)‖ₑ ∂volume
              else 0) ∂net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1)
            else 0) :=
          Finset.measurable_sum _ fun fstSide _ ↦ Finset.measurable_sum _ fun ℓ _ ↦
            hm_term fstSide q ℓ
        calc ∑' q : ℕ, ∑ fstSide : Bool, ∑ ℓ : Fin M, ∫⁻ ω, _ ∂net.srnLaw θ x₀
            = ∑' q : ℕ, ∫⁻ ω, (∑ fstSide : Bool, ∑ ℓ : Fin M, _) ∂net.srnLaw θ x₀ := by
              refine tsum_congr fun q ↦ ?_
              rw [Finset.sum_congr rfl fun fstSide _ ↦
                (lintegral_finsetSum _ fun ℓ _ ↦ hm_term fstSide q ℓ).symm,
                ← lintegral_finsetSum _ fun fstSide _ ↦
                  Finset.measurable_sum _ fun ℓ _ ↦ hm_term fstSide q ℓ]
          _ = ∫⁻ ω, (∑' q : ℕ, ∑ fstSide : Bool, ∑ ℓ : Fin M, _) ∂net.srnLaw θ x₀ :=
              (lintegral_tsum fun q ↦ (hm_inner_sum q).aemeasurable).symm
          _ ≤ ∫⁻ ω, (if jumpTime ω p < (T : ℝ≥0∞) then
                ENNReal.ofReal (jumpIntervalLen ω T p * (C₀ * popLyapunov m₀ (ω p).1)) else 0)
                ∂net.srnLaw θ x₀ := by
              refine lintegral_mono fun ω ↦ ?_
              by_cases hp : jumpTime ω p < (T : ℝ≥0∞)
              · simp only [hp, ↓reduceIte]
                exact hinner_bd ω p k hp
              · simp [hp]
    _ = (M : ℝ≥0∞) * ∑' p : ℕ, ∫⁻ ω, (if jumpTime ω p < (T : ℝ≥0∞) then
          ENNReal.ofReal (jumpIntervalLen ω T p * (C₀ * popLyapunov m₀ (ω p).1)) else 0)
          ∂net.srnLaw θ x₀ := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ENNReal.tsum_mul_left]
    _ = (M : ℝ≥0∞) * ∫⁻ ω, (∑' p : ℕ, if jumpTime ω p < (T : ℝ≥0∞) then
          ENNReal.ofReal (jumpIntervalLen ω T p * (C₀ * popLyapunov m₀ (ω p).1)) else 0)
          ∂net.srnLaw θ x₀ := by
        rw [← lintegral_tsum fun p ↦ (hm_bd p).aemeasurable]
    _ ≤ (M : ℝ≥0∞) * ∫⁻ ω, ENNReal.ofReal
          (C₀ * ∫ s in (0 : ℝ)..(T : ℝ), popLyapunov m₀ (jumpProcess ω s.toNNReal))
          ∂net.srnLaw θ x₀ := by
        refine mul_le_mul' le_rfl (lintegral_mono_ae ?_)
        filter_upwards [net.ae_jumpCountAt_lt_top_of_dynkinOn hdyn hθ x₀] with ω hω
        obtain ⟨Kp, hKp⟩ := exists_range_jumpTime_lt (hω T)
        have hite (p : ℕ) : (if jumpTime ω p < (T : ℝ≥0∞) then
            ENNReal.ofReal (jumpIntervalLen ω T p * (C₀ * popLyapunov m₀ (ω p).1)) else 0) =
            ENNReal.ofReal (if jumpTime ω p < (T : ℝ≥0∞) then
              jumpIntervalLen ω T p * (C₀ * popLyapunov m₀ (ω p).1) else 0) := by
          split_ifs <;> simp
        simp_rw [hite]
        rw [tsum_eq_sum (s := Finset.range (Kp + 1)) (fun p hp ↦ by simp [hKp p hp]),
          ← ENNReal.ofReal_sum_of_nonneg fun p _ ↦ by
            split_ifs
            · exact mul_nonneg (jumpIntervalLen_nonneg _ _ _)
                (mul_nonneg hC₀ (popLyapunov_nonneg _ _))
            · exact le_rfl]
        refine ENNReal.ofReal_le_ofReal ?_
        have hts : (∑' p : ℕ, if jumpTime ω p < (T : ℝ≥0∞) then
            jumpIntervalLen ω T p * (C₀ * popLyapunov m₀ (ω p).1) else 0) =
            ∑ p ∈ Finset.range (Kp + 1), if jumpTime ω p < (T : ℝ≥0∞) then
              jumpIntervalLen ω T p * (C₀ * popLyapunov m₀ (ω p).1) else 0 :=
          tsum_eq_sum fun p hp ↦ by simp [hKp p hp]
        rw [← hts]
        exact tsum_jumpTime_lt_le_integral (hω T) fun p _ ↦ by ring_nf; exact le_rfl
    _ = (M : ℝ≥0∞) * (ENNReal.ofReal C₀ * ∫⁻ ω, ENNReal.ofReal
          (∫ s in (0 : ℝ)..(T : ℝ), popLyapunov m₀ (jumpProcess ω s.toNNReal))
          ∂net.srnLaw θ x₀) := by
        congr 1; simp_rw [ENNReal.ofReal_mul hC₀]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (lintegral_trajectory_popLyapunov_lt_top net hdyn hθ x₀ T m₀))

private lemma integral_bernoulliSecondBranch_eq (net : ReactionNetwork N M d)
    (i j : Fin d) (θ : Fin d → ℝ) (f : (Fin N → ℕ) → ℝ) (x₀ : Fin N → ℕ)
    (T : ℝ≥0) {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (p : ℕ) (k : Fin M) (fstSide : Bool) (q : ℕ) (ℓ : Fin M)
    (hbi : Integrable (bernoulliSecondBranch net i j θ f T C₁ C₂ (p, k, fstSide, q, ℓ))
      (doubleBPALaw net θ x₀))
    (hfi : Integrable (secondBranch net i j θ f T (p, k, fstSide, q, ℓ))
      (doubleBPALaw net θ x₀)) :
    ∫ z, bernoulliSecondBranch net i j θ f T C₁ C₂ (p, k, fstSide, q, ℓ) z
        ∂doubleBPALaw net θ x₀ =
      ∫ z, secondBranch net i j θ f T (p, k, fstSide, q, ℓ) z ∂doubleBPALaw net θ x₀ := by
  let bf := fun r ↦
    bernoulliSecondBranch net i j θ f T C₁ C₂ (p, k, fstSide, q, ℓ) (sect2Map p k fstSide q ℓ r)
  let ff := fun r ↦
    secondBranch net i j θ f T (p, k, fstSide, q, ℓ) (sect2Map p k fstSide q ℓ r)
  have hm_bf : Measurable bf :=
    (measurable_bernoulliSecondBranch net i j θ f T C₁ C₂ _).comp
      (measurable_sect2Map p k fstSide q ℓ)
  have hm_ff : Measurable ff :=
    (measurable_secondBranch net i j θ f T _).comp (measurable_sect2Map p k fstSide q ℓ)
  have hmp := measurePreserving_proj2 net θ x₀ p k fstSide q ℓ
  have hcomp_bf : bernoulliSecondBranch net i j θ f T C₁ C₂ (p, k, fstSide, q, ℓ) =
      bf ∘ fun z ↦ (z.1, z.2.1 (p, k), z.2.2.1 (p, k),
        z.2.2.2.1 (p, k, fstSide, q, ℓ), z.2.2.2.2 (p, k, fstSide, q, ℓ)) := by
    ext z; dsimp only [Function.comp_apply, bf]
    rw [← proj2Map_def p k fstSide q ℓ z]
    exact (bernoulliSecondBranch_comp_proj2 net i j θ f T C₁ C₂ p k fstSide q ℓ z).symm
  have hcomp_ff : secondBranch net i j θ f T (p, k, fstSide, q, ℓ) =
      ff ∘ fun z ↦ (z.1, z.2.1 (p, k), z.2.2.1 (p, k),
        z.2.2.2.1 (p, k, fstSide, q, ℓ), z.2.2.2.2 (p, k, fstSide, q, ℓ)) := by
    ext z; dsimp only [Function.comp_apply, ff]
    rw [← proj2Map_def p k fstSide q ℓ z]
    exact (secondBranch_comp_proj2 net i j θ f T p k fstSide q ℓ z).symm
  have h_bf_int : Integrable bf
      ((net.srnLaw θ x₀).prod (volume.prod (volume.prod (volume.prod volume)))) := by
    rw [← hmp.map_eq]
    exact (integrable_map_measure hm_bf.aestronglyMeasurable hmp.measurable.aemeasurable).mpr
      (hcomp_bf ▸ hbi)
  have h_ff_int : Integrable ff
      ((net.srnLaw θ x₀).prod (volume.prod (volume.prod (volume.prod volume)))) := by
    rw [← hmp.map_eq]
    exact (integrable_map_measure hm_ff.aestronglyMeasurable hmp.measurable.aemeasurable).mpr
      (hcomp_ff ▸ hfi)
  have h1 : ∫ z, bernoulliSecondBranch net i j θ f T C₁ C₂ (p, k, fstSide, q, ℓ) z
        ∂doubleBPALaw net θ x₀ =
      ∫ ω, (∫ r : unitInterval × unitInterval × unitInterval × unitInterval, bf (ω, r)
        ∂(volume.prod (volume.prod (volume.prod volume)))) ∂net.srnLaw θ x₀ := by
    rw [hcomp_bf]; dsimp only [Function.comp_def]
    rw [← integral_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact hm_bf.aestronglyMeasurable), hmp.map_eq, integral_prod _ h_bf_int]
  have h2 : ∫ z, secondBranch net i j θ f T (p, k, fstSide, q, ℓ) z ∂doubleBPALaw net θ x₀ =
      ∫ ω, (∫ r : unitInterval × unitInterval × unitInterval × unitInterval, ff (ω, r)
        ∂(volume.prod (volume.prod (volume.prod volume)))) ∂net.srnLaw θ x₀ := by
    rw [hcomp_ff]; dsimp only [Function.comp_def]
    rw [← integral_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact hm_ff.aestronglyMeasurable), hmp.map_eq, integral_prod _ h_ff_int]
  rw [h1, h2]
  refine integral_congr_ae ?_
  filter_upwards [h_bf_int.prod_right_ae, h_ff_int.prod_right_ae] with ω hbf_ω hff_ω
  rw [integral_prod _ hbf_ω, integral_prod _ hff_ω]
  refine integral_congr_ae ?_
  filter_upwards [hbf_ω.prod_right_ae, hff_ω.prod_right_ae] with u₁ hbf_u₁ hff_u₁
  let ω₁ := sampleCoupledPath net θ (ω p).1 (net.srnJumpMap k (ω p).1) u₁
  let rem : ℝ≥0∞ := (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞)
  by_cases hcond : jumpTime ω p < (T : ℝ≥0∞) ∧ jumpTime ω₁ q < rem
  · rcases hcond with ⟨hp, hq⟩
    let γ₁ := firstOrderBernoulliParam net θ C₁ T ω p k
    let γ₂ := secondOrderBernoulliParam net θ C₂ T ω p ω₁ q ℓ fstSide
    have hγ₁0 : 0 ≤ γ₁ := firstOrderBernoulliParam_nonneg net θ hC₁.le T ω p k
    have hγ₁1 : γ₁ ≤ 1 := firstOrderBernoulliParam_le_one net θ C₁ T ω p k
    have hγ₂0 : 0 ≤ γ₂ := secondOrderBernoulliParam_nonneg net θ hC₂.le T ω p ω₁ q ℓ fstSide
    have hγ₂1 : γ₂ ≤ 1 := secondOrderBernoulliParam_le_one net θ C₂ T ω p ω₁ q ℓ fstSide
    let v : unitInterval → ℝ := fun u₂ ↦
      jointSecondTermBranchValue net i j θ f T (sect2Map p k fstSide q ℓ (ω, u₁, 0, u₂, 0))
        p k fstSide q ℓ
    have hff_eq (b₁ u₂ b₂ : unitInterval) : ff (ω, u₁, b₁, u₂, b₂) = v u₂ := by
      dsimp only [ff, v]
      simp only [secondBranch_def, jointSecondTermBranchValue_def, jointSecondOrderPath_def,
        jointFirstOrderPath_def, sect2Map_def, Function.update_self, hp, hq, ω₁, rem,
        and_self, ↓reduceIte]
    obtain ⟨b₁₀, hff_b₁₀⟩ := (hff_u₁.prod_right_ae).exists
    have hv_int : Integrable v volume :=
      (hff_b₁₀.integral_prod_left).congr (ae_of_all _ fun u₂ ↦ by
        simp_rw [hff_eq, integral_const, smul_eq_mul]
        simp [Measure.real])
    have hbf_outer :
        (∫ r : unitInterval × unitInterval × unitInterval, bf (ω, u₁, r)
          ∂(volume.prod (volume.prod volume))) = ∫ u₂ : unitInterval, v u₂ ∂volume := by
      rw [integral_prod _ hbf_u₁]
      have hinner_b₁ : ∀ᵐ b₁ : unitInterval,
          (∫ ub : unitInterval × unitInterval, bf (ω, u₁, b₁, ub) ∂(volume.prod volume)) =
            if bernoulliRealize γ₁ b₁ then (∫ u₂ : unitInterval, v u₂ ∂volume) / γ₁ else 0 := by
        filter_upwards [hbf_u₁.prod_right_ae] with b₁ hbf_b₁
        rw [integral_prod _ hbf_b₁]
        have h_u2 (u₂ : unitInterval) :
            (∫ b₂ : unitInterval, bf (ω, u₁, b₁, u₂, b₂) ∂volume) =
              if bernoulliRealize γ₁ b₁ then v u₂ / γ₁ else 0 := by
          have hc1_eq (b₂ : unitInterval) :
              jointFirstOrderCoin net θ C₁ T
                (sect2Map p k fstSide q ℓ (ω, u₁, b₁, u₂, b₂)) p k =
                bernoulliRealize γ₁ b₁ := by
            simp only [jointFirstOrderCoin_def, sect2Map_def, Function.update_self, γ₁]
          have hc2_eq (b₂ : unitInterval) :
              jointSecondOrderCoin net θ C₂ T
                (sect2Map p k fstSide q ℓ (ω, u₁, b₁, u₂, b₂)) p k fstSide q ℓ =
                bernoulliRealize γ₂ b₂ := by
            simp only [jointSecondOrderCoin_def, jointFirstOrderPath_def, sect2Map_def,
              Function.update_self, γ₂, ω₁]
          have hv_eq (b₂ : unitInterval) :
              jointSecondTermBranchValue net i j θ f T
                (sect2Map p k fstSide q ℓ (ω, u₁, b₁, u₂, b₂)) p k fstSide q ℓ = v u₂ := by
            simp only [v, jointSecondTermBranchValue_def, jointSecondOrderPath_def,
              jointFirstOrderPath_def, sect2Map_def, Function.update_self]
          by_cases hc1 : bernoulliRealize γ₁ b₁
          · simp only [hc1, ↓reduceIte]
            have hstep (b₂ : unitInterval) : bf (ω, u₁, b₁, u₂, b₂) =
                if bernoulliRealize γ₂ b₂ then (v u₂ / γ₁) / γ₂ else 0 := by
              have hcond' : jumpTime (sect2Map p k fstSide q ℓ (ω, u₁, b₁, u₂, b₂)).1 p <
                    (T : ℝ≥0∞) ∧
                  jumpTime (jointFirstOrderPath net θ
                    (sect2Map p k fstSide q ℓ (ω, u₁, b₁, u₂, b₂)) p k) q <
                    (((T : ℝ) - (jumpTime (sect2Map p k fstSide q ℓ (ω, u₁, b₁, u₂, b₂)).1
                      p).toReal).toNNReal : ℝ≥0∞) := by
                simp only [sect2Map_def, jointFirstOrderPath_def, Function.update_self]
                exact ⟨hp, hq⟩
              have hγ₁_eq : firstOrderBernoulliParam net θ C₁ T
                  (sect2Map p k fstSide q ℓ (ω, u₁, b₁, u₂, b₂)).1 p k = γ₁ := by
                simp only [γ₁, sect2Map_def]
              have hγ₂_eq : secondOrderBernoulliParam net θ C₂ T
                  (sect2Map p k fstSide q ℓ (ω, u₁, b₁, u₂, b₂)).1 p
                  (jointFirstOrderPath net θ
                    (sect2Map p k fstSide q ℓ (ω, u₁, b₁, u₂, b₂)) p k) q ℓ fstSide = γ₂ := by
                simp only [γ₂, jointFirstOrderPath_def, sect2Map_def, Function.update_self, ω₁]
              dsimp only [bf]; rw [bernoulliSecondBranch_def]; dsimp only
              simp only [hcond']
              rw [hc1_eq, hc2_eq, hv_eq, hγ₁_eq, hγ₂_eq]
              simp only [hc1, true_and]
              split_ifs with hc2 <;> ring
            simp_rw [hstep]
            refine integral_bernoulliRealize_ht hγ₂0 hγ₂1 fun h20 ↦ ?_
            have hv0 := jointSecondTermBranchValue_eq_zero_of_gamma2 net i j θ f hC₂ T
              (sect2Map p k fstSide q ℓ (ω, u₁, 0, u₂, 0)) p k fstSide q ℓ
              (by simp only [sect2Map_def]; exact hp)
              (by simp only [sect2Map_def, jointFirstOrderPath_def, Function.update_self]; exact hq)
              (by simp only [γ₂, sect2Map_def, jointFirstOrderPath_def,
                    Function.update_self] at h20 ⊢
                  exact h20)
            simp only [v, hv0, zero_div]
          · simp only [hc1]
            have h0 : ∀ b₂ : unitInterval, bf (ω, u₁, b₁, u₂, b₂) = 0 := fun b₂ ↦ by
              dsimp only [bf]; rw [bernoulliSecondBranch_def]; dsimp only
              split_ifs with hcond' hc'
              · exfalso; rw [hc1_eq] at hc'; exact hc1 hc'.1
              · rfl
              · rfl
            simp [h0]
        simp_rw [h_u2]
        by_cases hc1 : bernoulliRealize γ₁ b₁
        · simp [hc1, integral_div]
        · simp [hc1]
      rw [integral_congr_ae hinner_b₁]
      refine integral_bernoulliRealize_ht hγ₁0 hγ₁1 fun h10 ↦ ?_
      have hv0 : ∀ u₂ : unitInterval, v u₂ = 0 := fun u₂ ↦
        jointSecondTermBranchValue_eq_zero_of_gamma1 net i j θ f hC₁ T
          (sect2Map p k fstSide q ℓ (ω, u₁, 0, u₂, 0)) p k fstSide q ℓ
          (by simp only [sect2Map_def]; exact hp)
          (by simp only [sect2Map_def, jointFirstOrderPath_def, Function.update_self]; exact hq)
          (by simp only [γ₁, sect2Map_def] at h10 ⊢; exact h10)
      simp [hv0]
    have hff_outer :
        (∫ r : unitInterval × unitInterval × unitInterval, ff (ω, u₁, r)
          ∂(volume.prod (volume.prod volume))) = ∫ u₂ : unitInterval, v u₂ ∂volume := by
      rw [integral_prod _ hff_u₁]
      have hinner_b₁ : ∀ᵐ b₁ : unitInterval,
          (∫ ub : unitInterval × unitInterval, ff (ω, u₁, b₁, ub) ∂(volume.prod volume)) =
            ∫ u₂ : unitInterval, v u₂ ∂volume := by
        filter_upwards [hff_u₁.prod_right_ae] with b₁ hff_b₁
        rw [integral_prod _ hff_b₁]
        simp_rw [hff_eq, integral_const, smul_eq_mul]
        simp [Measure.real]
      rw [integral_congr_ae hinner_b₁, integral_const, smul_eq_mul]
      simp [Measure.real]
    rw [hbf_outer, hff_outer]
  · have hcond' : ¬ (jumpTime ω p < (T : ℝ≥0∞) ∧ jumpTime ω₁ q < rem) := hcond
    dsimp only [ω₁, rem] at hcond'
    have h0_bf : ∀ x : unitInterval × unitInterval × unitInterval,
        bf (ω, u₁, x) = 0 := fun x ↦ by
      dsimp only [bf]
      rw [bernoulliSecondBranch_def]
      dsimp only
      simp only [sect2Map_def, jointFirstOrderPath_def, Function.update_self]
      exact ite_eq_right_iff.mpr fun h ↦ (hcond' h).elim
    have h0_ff : ∀ x : unitInterval × unitInterval × unitInterval,
        ff (ω, u₁, x) = 0 := fun x ↦ by
      dsimp only [ff]
      rw [secondBranch_def]
      dsimp only
      simp only [sect2Map_def, jointFirstOrderPath_def, Function.update_self]
      exact ite_eq_right_iff.mpr fun h ↦ (hcond' h).elim
    simp [h0_bf, h0_ff]

private lemma sum_integral_firstBranch_eq (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U) {i j : Fin d}
    (hreg : net.SatisfiesPropensityRegularityOn U i j) {f : (Fin N → ℕ) → ℝ}
    (hf : HasPolyGrowth f) {θ : Fin d → ℝ} (hθ : θ ∈ U) (x₀ : Fin N → ℕ) (T : ℝ≥0) :
    (∑' idx : FirstOrderSeedIdx M,
      ∫ z, firstBranch net i j θ f T idx z ∂doubleBPALaw net θ x₀) =
      ∑ k : Fin M, ∫ ω, (∫ s in (0 : ℝ)..(T : ℝ),
        partialDeriv2 i j (net.propensity k (jumpProcess ω s.toNNReal)) θ *
          stateDiff (net.stoich k)
            (fun y ↦ net.expectedOutput θ y f ((T : ℝ) - s).toNNReal)
            (jumpProcess ω s.toNNReal)) ∂net.srnLaw θ x₀ := by
  rw [firstTerm_eq_splitCoupling_outer net hdyn hreg hf hθ x₀ T]
  let G : FirstOrderSeedIdx M → MainPath N → ℝ := fun idx ω ↦
    if jumpTime ω idx.1 < (T : ℝ≥0∞) then
      partialDeriv2 i j (net.propensity idx.2 (ω idx.1).1) θ *
        ∫ ω', (∫ s in ((T : ℝ) - (min (jumpTime ω (idx.1 + 1)) (T : ℝ≥0∞)).toReal)..
          ((T : ℝ) - (jumpTime ω idx.1).toReal),
            (f (jumpProcess ω' s.toNNReal).2 - f (jumpProcess ω' s.toNNReal).1))
          ∂net.srnSplitCouplingLaw θ (ω idx.1).1 (net.srnJumpMap idx.2 (ω idx.1).1)
    else 0
  have hG_prop (idx : FirstOrderSeedIdx M) :
      (∫ z, firstBranch net i j θ f T idx z ∂doubleBPALaw net θ x₀ =
        ∫ ω, G idx ω ∂net.srnLaw θ x₀) ∧
      AEStronglyMeasurable (G idx) (net.srnLaw θ x₀) ∧
      ∫⁻ ω, ‖G idx ω‖ₑ ∂net.srnLaw θ x₀ ≤
        ∫⁻ z, ‖firstBranch net i j θ f T idx z‖ₑ ∂doubleBPALaw net θ x₀ := by
    let p := idx.1; let k := idx.2
    let ff := fun q ↦ firstBranch net i j θ f T (p, k) (sect1Map p k q)
    have hm_ff : Measurable ff :=
      (measurable_firstBranch net i j θ f T (p, k)).comp (measurable_sect1Map p k)
    have hmp := measurePreserving_proj1 net θ x₀ p k
    have hcomp_ff : firstBranch net i j θ f T (p, k) =
        ff ∘ fun z ↦ (z.1, z.2.1 (p, k), z.2.2.1 (p, k)) := by
      ext z; dsimp only [Function.comp_apply, ff]
      rw [← proj1Map_def p k z]
      exact (firstBranch_comp_proj1 net i j θ f T p k z).symm
    have hlt := tsum_lintegral_firstBranch_lt_top net hdyn hreg hf hθ x₀ T
    have hfi : Integrable (firstBranch net i j θ f T (p, k)) (doubleBPALaw net θ x₀) :=
      ⟨(measurable_firstBranch net i j θ f T (p, k)).aestronglyMeasurable,
        lt_of_le_of_lt (le_tsum (fun id' ↦ ∫⁻ z, ‖firstBranch net i j θ f T id' z‖ₑ
          ∂doubleBPALaw net θ x₀) (p, k)) hlt⟩
    have h_ff_int : Integrable ff
        ((net.srnLaw θ x₀).prod ((volume : Measure unitInterval).prod volume)) := by
      rw [← hmp.map_eq]
      exact (integrable_map_measure hm_ff.aestronglyMeasurable hmp.measurable.aemeasurable).mpr
        (hcomp_ff ▸ hfi)
    have hG_ae : ∀ᵐ ω ∂net.srnLaw θ x₀,
        (∫ ub : unitInterval × unitInterval, ff (ω, ub) ∂(volume.prod volume)) = G idx ω := by
      filter_upwards [h_ff_int.prod_right_ae] with ω hff_ω
      rw [integral_prod _ hff_ω]
      by_cases hp : jumpTime ω p < (T : ℝ≥0∞)
      · have hff_u₁ (u₁ b₁ : unitInterval) : ff (ω, u₁, b₁) =
            let ω₁ := sampleCoupledPath net θ (ω p).1 (net.srnJumpMap k (ω p).1) u₁
            partialDeriv2 i j (net.propensity k (ω p).1) θ *
              ∫ s in ((T : ℝ) - (min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal)..
                ((T : ℝ) - (jumpTime ω p).toReal),
                (f (jumpProcess ω₁ s.toNNReal).2 - f (jumpProcess ω₁ s.toNNReal).1) := by
          simp only [ff, firstBranch_def, jointFirstTermValue_def, jointFirstOrderPath_def,
            sect1Map_def, Function.update_self, hp, ↓reduceIte]
        simp_rw [hff_u₁, integral_const, smul_eq_mul, Measure.real, measure_univ,
          ENNReal.toReal_one, one_mul, integral_const_mul]
        have hs := map_volume_sampleCoupledPath net θ (ω p).1 (net.srnJumpMap k (ω p).1)
        let ψ : CoupledPath N → ℝ := fun ω₁ ↦
          ∫ s in ((T : ℝ) - (min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal)..
            ((T : ℝ) - (jumpTime ω p).toReal),
            (f (jumpProcess ω₁ s.toNNReal).2 - f (jumpProcess ω₁ s.toNNReal).1)
        have ha : 0 ≤ (T : ℝ) - (min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal :=
          sub_nonneg.mpr (ENNReal.toReal_mono ENNReal.coe_ne_top (min_le_right _ _))
        have hab : (T : ℝ) - (min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal ≤
            (T : ℝ) - (jumpTime ω p).toReal :=
          sub_le_sub_left (ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.coe_ne_top
            (min_le_right _ _)) (le_min (monotone_jumpTime ω (Nat.le_succ p)) hp.le)) _
        have hmψ : AEStronglyMeasurable ψ
            (net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1)) :=
          (srnSplitCoupling_intervalIntegral_sub_fubini net hdyn hθ hf (ω p).1
            (net.srnJumpMap k (ω p).1) ha hab).1.aestronglyMeasurable
        have hmap : (∫ u₁ : unitInterval, ψ (sampleCoupledPath net θ (ω p).1
            (net.srnJumpMap k (ω p).1) u₁) ∂volume) =
            ∫ ω', ψ ω' ∂net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1) := by
          rw [← integral_map (measurable_sampleCoupledPath _ _ _ _).aemeasurable
            (by rw [hs]; exact hmψ), hs]
        simp only [G, p, k, hp, ↓reduceIte]
        exact congrArg _ hmap
      · have h0 : ∀ u₁ b₁, ff (ω, u₁, b₁) = 0 := fun u₁ b₁ ↦ by
          simp only [ff, firstBranch_def, sect1Map_def, hp, ↓reduceIte]
        simp only [G, p, hp, ↓reduceIte, h0, integral_zero]
    have h1 : ∫ z, firstBranch net i j θ f T (p, k) z ∂doubleBPALaw net θ x₀ =
        ∫ ω, (∫ ub : unitInterval × unitInterval, ff (ω, ub) ∂(volume.prod volume))
          ∂net.srnLaw θ x₀ := by
      rw [hcomp_ff]; dsimp only [Function.comp_def]
      rw [← integral_map hmp.measurable.aemeasurable
          (by rw [hmp.map_eq]; exact hm_ff.aestronglyMeasurable), hmp.map_eq,
        integral_prod _ h_ff_int]
    refine ⟨h1.trans (integral_congr_ae hG_ae),
      (hm_ff.stronglyMeasurable.integral_prod_right').aestronglyMeasurable.congr hG_ae, ?_⟩
    calc ∫⁻ ω, ‖G idx ω‖ₑ ∂net.srnLaw θ x₀
        = ∫⁻ ω, ‖∫ ub : unitInterval × unitInterval, ff (ω, ub) ∂(volume.prod volume)‖ₑ
            ∂net.srnLaw θ x₀ := lintegral_congr_ae (hG_ae.mono fun ω hω ↦ congrArg (‖·‖ₑ) hω.symm)
      _ ≤ ∫⁻ ω, ∫⁻ ub : unitInterval × unitInterval, ‖ff (ω, ub)‖ₑ ∂(volume.prod volume)
            ∂net.srnLaw θ x₀ := lintegral_mono fun ω ↦ eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ q, ‖ff q‖ₑ ∂((net.srnLaw θ x₀).prod (volume.prod volume)) :=
            (lintegral_prod _ hm_ff.aestronglyMeasurable.eNorm).symm
      _ = ∫⁻ z, ‖firstBranch net i j θ f T idx z‖ₑ ∂doubleBPALaw net θ x₀ := by
            rw [← hmp.map_eq, lintegral_map hm_ff.eNorm hmp.measurable]
            exact lintegral_congr fun z ↦ by
              dsimp only [ff]
              rw [← proj1Map_def p k z]
              exact congrArg (‖·‖ₑ) (firstBranch_comp_proj1 net i j θ f T p k z)
  have hsmG : ∀ idx, AEStronglyMeasurable (G idx) (net.srnLaw θ x₀) :=
    fun idx ↦ (hG_prop idx).2.1
  have hbndG : (∑' idx : FirstOrderSeedIdx M, ∫⁻ ω, ‖G idx ω‖ₑ ∂net.srnLaw θ x₀) < ⊤ :=
    (tsum_le_tsum fun idx ↦ (hG_prop idx).2.2).trans_lt
      (tsum_lintegral_firstBranch_lt_top net hdyn hreg hf hθ x₀ T)
  calc (∑' idx : FirstOrderSeedIdx M,
        ∫ z, firstBranch net i j θ f T idx z ∂doubleBPALaw net θ x₀)
      = ∑' idx : FirstOrderSeedIdx M, ∫ ω, G idx ω ∂net.srnLaw θ x₀ :=
          tsum_congr fun idx ↦ (hG_prop idx).1
    _ = ∫ ω, (∑' idx : FirstOrderSeedIdx M, G idx ω) ∂net.srnLaw θ x₀ :=
          (integral_tsum hsmG hbndG.ne).symm
    _ = ∫ ω, (∑' p : ℕ, if jumpTime ω p < (T : ℝ≥0∞) then
          ∑ k : Fin M, partialDeriv2 i j (net.propensity k (ω p).1) θ *
            ∫ ω', (∫ s in ((T : ℝ) - (min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal)..
              ((T : ℝ) - (jumpTime ω p).toReal),
                (f (jumpProcess ω' s.toNNReal).2 - f (jumpProcess ω' s.toNNReal).1))
              ∂net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1)
        else 0) ∂net.srnLaw θ x₀ := by
          refine integral_congr_ae ?_
          filter_upwards [net.ae_jumpCountAt_lt_top_of_dynkinOn hdyn hθ x₀] with ω hω
          obtain ⟨P, hP⟩ := exists_range_jumpTime_lt (hω T)
          have hsupp1 : ∀ idx ∉ Finset.range (P + 1) ×ˢ (Finset.univ : Finset (Fin M)),
              G idx ω = 0 := fun ⟨p, k⟩ hpk ↦ by
            have hp_not : p ∉ Finset.range (P + 1) := by
              simpa [Finset.mem_product] using hpk
            simp only [G, hP p hp_not, ↓reduceIte]
          have hsupp2 : ∀ p ∉ Finset.range (P + 1),
              (if jumpTime ω p < (T : ℝ≥0∞) then
                ∑ k : Fin M, partialDeriv2 i j (net.propensity k (ω p).1) θ *
                  ∫ ω', (∫ s in ((T : ℝ) - (min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal)..
                    ((T : ℝ) - (jumpTime ω p).toReal),
                      (f (jumpProcess ω' s.toNNReal).2 - f (jumpProcess ω' s.toNNReal).1))
                    ∂net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1)
              else 0) = 0 := fun p hp_not ↦ by simp only [hP p hp_not, ↓reduceIte]
          rw [tsum_eq_sum hsupp1, Finset.sum_product, tsum_eq_sum hsupp2]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          by_cases hp : jumpTime ω p < (T : ℝ≥0∞)
          · simp [G, hp]
          · simp [G, hp]

private lemma satisfiesPropensityRegularityOn_swap' (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) {i j : Fin d}
    (hreg : net.SatisfiesPropensityRegularityOn U i j) :
    net.SatisfiesPropensityRegularityOn U j i := by
  obtain ⟨hc3, hpi, hpj, hpij⟩ :=
    (ReactionNetwork.satisfiesPropensityRegularityOn_def net U i j).mp hreg
  rw [ReactionNetwork.satisfiesPropensityRegularityOn_def]
  refine ⟨hc3, hpj, hpi, fun k ↦ ?_⟩
  obtain ⟨C, hC, r, hr, hbd⟩ := hpij k
  exact ⟨C, hC, r, hr, fun x ξ hξ ↦ by
    rw [partialDeriv2_comm_of_contDiffOn hU ((hc3 k x).of_le (m := 2) (by norm_num)) hξ j i]
    exact hbd x ξ hξ⟩

private lemma sum_integral_secondBranch_eq (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hdyn : net.SatisfiesPropensityDynkinOn U)
    {i j : Fin d} (hreg : net.SatisfiesPropensityRegularityOn U i j)
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) {θ : Fin d → ℝ} (hθ : θ ∈ U)
    (x₀ : Fin N → ℕ) (T : ℝ≥0) :
    (∑' idx : SecondOrderSeedIdx M,
      ∫ z, secondBranch net i j θ f T idx z ∂doubleBPALaw net θ x₀) =
      ∑ k : Fin M, ∫ ω, (∫ s in (0 : ℝ)..(T : ℝ),
        partialDeriv i (net.propensity k (jumpProcess ω s.toNNReal)) θ *
          stateDiff (net.stoich k)
            (fun y ↦ net.firstOrderSensitivity j θ y f ((T : ℝ) - s).toNNReal)
            (jumpProcess ω s.toNNReal)) ∂net.srnLaw θ x₀ := by
  rw [secondTerm_eq_nested_splitCoupling_outer net hU hdyn hreg hf hθ x₀ T]
  let inner : MainPath N → ℕ → Fin M → Bool → ℕ → Fin M → CoupledPath N → ℝ :=
    fun ω p k fstSide q ℓ ω₁ ↦
      let rem : ℝ≥0∞ := (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞)
      if jumpTime ω₁ q < rem then
        let y := if fstSide then (ω₁ q).1.1 else (ω₁ q).1.2
        (if fstSide then (-1 : ℝ) else 1) *
          partialDeriv i (net.propensity k (ω p).1) θ *
          partialDeriv j (net.propensity ℓ y) θ *
          ∫ ω₂, (∫ u in (jumpTime ω₁ q).toReal..(min (jumpTime ω₁ (q + 1)) rem).toReal,
            ∫ s in (jumpTime ω p).toReal..
              min ((min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal) ((T : ℝ) - u),
              (f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
                f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1))
            ∂net.srnSplitCouplingLaw θ y (net.srnJumpMap ℓ y)
      else 0
  let G₂ : SecondOrderSeedIdx M → MainPath N → ℝ := fun idx ω ↦
    if jumpTime ω idx.1 < (T : ℝ≥0∞) then
      ∫ ω₁, inner ω idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1 idx.2.2.2.2 ω₁
        ∂net.srnSplitCouplingLaw θ (ω idx.1).1 (net.srnJumpMap idx.2.1 (ω idx.1).1)
    else 0
  have hinner_eq (ω : MainPath N) (p : ℕ) (k : Fin M) (hp : jumpTime ω p < (T : ℝ≥0∞))
      (fstSide : Bool) (q : ℕ) (ℓ : Fin M) (ω₁ : CoupledPath N) :
      (∫ u₂ : unitInterval,
        (if jumpTime ω₁ q < (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞) then
          let y := if fstSide then (ω₁ q).1.1 else (ω₁ q).1.2
          let ω₂ := sampleCoupledPath net θ y (net.srnJumpMap ℓ y) u₂
          let rem : ℝ≥0∞ := (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞)
          (if fstSide then (-1 : ℝ) else 1) *
            partialDeriv i (net.propensity k (ω p).1) θ *
            partialDeriv j (net.propensity ℓ y) θ *
            ∫ u in (jumpTime ω₁ q).toReal..(min (jumpTime ω₁ (q + 1)) rem).toReal,
              ∫ s in (jumpTime ω p).toReal..
                min ((min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal) ((T : ℝ) - u),
                (f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
                  f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1)
        else 0) ∂volume) = inner ω p k fstSide q ℓ ω₁ := by
    let rem : ℝ≥0∞ := (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞)
    by_cases hq : jumpTime ω₁ q < rem
    · simp only [inner, hq, rem, ↓reduceIte]
      let y := if fstSide then (ω₁ q).1.1 else (ω₁ q).1.2
      have ht₁ : 0 ≤ (jumpTime ω p).toReal := ENNReal.toReal_nonneg
      have ht₁₂ : (jumpTime ω p).toReal ≤ (min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal :=
        ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))
          (le_min (monotone_jumpTime ω (Nat.le_succ p)) hp.le)
      have ht₂T : (min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal ≤ (T : ℝ) :=
        ENNReal.toReal_mono ENNReal.coe_ne_top (min_le_right _ _)
      have hrem_coe : rem.toReal = (T : ℝ) - (jumpTime ω p).toReal := by
        simp [rem, Real.coe_toNNReal _ (sub_nonneg.mpr (ht₁₂.trans ht₂T))]
      have ha : 0 ≤ (jumpTime ω₁ q).toReal := ENNReal.toReal_nonneg
      have hab : (jumpTime ω₁ q).toReal ≤ (min (jumpTime ω₁ (q + 1)) rem).toReal :=
        ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))
          (le_min (monotone_jumpTime ω₁ (Nat.le_succ q)) hq.le)
      have hbT : (min (jumpTime ω₁ (q + 1)) rem).toReal ≤ (T : ℝ) - (jumpTime ω p).toReal :=
        (ENNReal.toReal_mono ENNReal.coe_ne_top (min_le_right _ _)).trans_eq hrem_coe
      let ψ : CoupledPath N → ℝ := fun ω₂ ↦
        ∫ u in (jumpTime ω₁ q).toReal..(min (jumpTime ω₁ (q + 1)) rem).toReal,
          ∫ s in (jumpTime ω p).toReal..
            min ((min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal) ((T : ℝ) - u),
            (f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
              f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1)
      have hψ := (srnSplitCoupling_double_intervalIntegral_sub_fubini net hdyn hθ hf y
        (net.srnJumpMap ℓ y) ha hab hbT ht₁ ht₁₂).1
      rw [integral_const_mul]
      refine congrArg _ ?_
      have hs := map_volume_sampleCoupledPath net θ y (net.srnJumpMap ℓ y)
      change (∫ u₂ : unitInterval,
        ψ (sampleCoupledPath net θ y (net.srnJumpMap ℓ y) u₂) ∂volume) =
        ∫ ω₂, ψ ω₂ ∂net.srnSplitCouplingLaw θ y (net.srnJumpMap ℓ y)
      rw [← integral_map (measurable_sampleCoupledPath _ _ _ _).aemeasurable
        (by rw [hs]; exact hψ.aestronglyMeasurable), hs]
    · simp only [inner, rem, hq, ↓reduceIte, integral_zero]
  have hinner_sm (ω : MainPath N) (p : ℕ) (k : Fin M) (hp : jumpTime ω p < (T : ℝ≥0∞))
      (fstSide : Bool) (q : ℕ) (ℓ : Fin M) :
      StronglyMeasurable (inner ω p k fstSide q ℓ) := by
    have hm_pair := measurable_secondBranch_slice_pair net i j θ f T ω p k hp fstSide q ℓ
    have heq : inner ω p k fstSide q ℓ = fun ω₁ ↦ ∫ u₂ : unitInterval,
        (if jumpTime ω₁ q < (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞) then
          let y := if fstSide then (ω₁ q).1.1 else (ω₁ q).1.2
          let ω₂ := sampleCoupledPath net θ y (net.srnJumpMap ℓ y) u₂
          let rem : ℝ≥0∞ := (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞)
          (if fstSide then (-1 : ℝ) else 1) *
            partialDeriv i (net.propensity k (ω p).1) θ *
            partialDeriv j (net.propensity ℓ y) θ *
            ∫ u in (jumpTime ω₁ q).toReal..(min (jumpTime ω₁ (q + 1)) rem).toReal,
              ∫ s in (jumpTime ω p).toReal..
                min ((min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal) ((T : ℝ) - u),
                (f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
                  f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1)
        else 0) ∂volume := by
      ext ω₁; exact (hinner_eq ω p k hp fstSide q ℓ ω₁).symm
    exact heq ▸ hm_pair.stronglyMeasurable.integral_prod_right'
  have hG₂_prop (idx : SecondOrderSeedIdx M) :
      (∫ z, secondBranch net i j θ f T idx z ∂doubleBPALaw net θ x₀ =
        ∫ ω, G₂ idx ω ∂net.srnLaw θ x₀) ∧
      AEStronglyMeasurable (G₂ idx) (net.srnLaw θ x₀) ∧
      ∫⁻ ω, ‖G₂ idx ω‖ₑ ∂net.srnLaw θ x₀ ≤
        ∫⁻ z, ‖secondBranch net i j θ f T idx z‖ₑ ∂doubleBPALaw net θ x₀ := by
    let p := idx.1; let k := idx.2.1; let fstSide := idx.2.2.1
    let q := idx.2.2.2.1; let ℓ := idx.2.2.2.2
    let ff := fun r ↦ secondBranch net i j θ f T (p, k, fstSide, q, ℓ) (sect2Map p k fstSide q ℓ r)
    have hm_ff : Measurable ff :=
      (measurable_secondBranch net i j θ f T _).comp (measurable_sect2Map p k fstSide q ℓ)
    have hmp := measurePreserving_proj2 net θ x₀ p k fstSide q ℓ
    have hcomp_ff : secondBranch net i j θ f T (p, k, fstSide, q, ℓ) =
        ff ∘ fun z ↦ (z.1, z.2.1 (p, k), z.2.2.1 (p, k),
          z.2.2.2.1 (p, k, fstSide, q, ℓ), z.2.2.2.2 (p, k, fstSide, q, ℓ)) := by
      ext z; dsimp only [Function.comp_apply, ff]
      rw [← proj2Map_def p k fstSide q ℓ z]
      exact (secondBranch_comp_proj2 net i j θ f T p k fstSide q ℓ z).symm
    have hlt := tsum_lintegral_secondBranch_lt_top net hdyn hreg hf hθ x₀ T
    have hfi : Integrable (secondBranch net i j θ f T (p, k, fstSide, q, ℓ))
        (doubleBPALaw net θ x₀) :=
      ⟨(measurable_secondBranch net i j θ f T _).aestronglyMeasurable,
        lt_of_le_of_lt (le_tsum (fun id' ↦ ∫⁻ z, ‖secondBranch net i j θ f T id' z‖ₑ
          ∂doubleBPALaw net θ x₀) (p, k, fstSide, q, ℓ)) hlt⟩
    have h_ff_int : Integrable ff ((net.srnLaw θ x₀).prod
        (volume.prod (volume.prod (volume.prod volume)))) := by
      rw [← hmp.map_eq]
      exact (integrable_map_measure hm_ff.aestronglyMeasurable hmp.measurable.aemeasurable).mpr
        (hcomp_ff ▸ hfi)
    have hG₂_ae : ∀ᵐ ω ∂net.srnLaw θ x₀,
        (∫ r : unitInterval × unitInterval × unitInterval × unitInterval,
          ff (ω, r) ∂(volume.prod (volume.prod (volume.prod volume)))) = G₂ idx ω := by
      filter_upwards [h_ff_int.prod_right_ae] with ω hff_ω
      by_cases hp : jumpTime ω p < (T : ℝ≥0∞)
      · rw [integral_prod _ hff_ω]
        have h_u1 : ∀ᵐ u₁ : unitInterval,
            (∫ r₁ : unitInterval × unitInterval × unitInterval,
              ff (ω, u₁, r₁) ∂(volume.prod (volume.prod volume))) =
              inner ω p k fstSide q ℓ
                (sampleCoupledPath net θ (ω p).1 (net.srnJumpMap k (ω p).1) u₁) := by
          filter_upwards [hff_ω.prod_right_ae] with u₁ hff_u1
          rw [integral_prod _ hff_u1]
          have h_b1_const (b₁ : unitInterval) :
              (∫ ub : unitInterval × unitInterval,
                ff (ω, u₁, b₁, ub) ∂(volume.prod volume)) =
                ∫ ub : unitInterval × unitInterval,
                  ff (ω, u₁, 0, ub) ∂(volume.prod volume) := by
            congr 1; ext ub; dsimp only [ff]
            simp only [secondBranch_def, jointSecondTermBranchValue_def,
              jointSecondOrderPath_def, jointFirstOrderPath_def, sect2Map_def,
              Function.update_self]
          obtain ⟨b₁₀, hb₁₀⟩ := hff_u1.prod_right_ae.exists
          have h_ub0 : Integrable (fun ub : unitInterval × unitInterval ↦ ff (ω, u₁, 0, ub))
              (volume.prod volume) := by
            refine hb₁₀.congr (Filter.Eventually.of_forall fun ub ↦ ?_)
            dsimp only [ff]
            simp only [secondBranch_def, jointSecondTermBranchValue_def,
              jointSecondOrderPath_def, jointFirstOrderPath_def, sect2Map_def,
              Function.update_self]
          simp_rw [h_b1_const, integral_const, smul_eq_mul, Measure.real, measure_univ,
            ENNReal.toReal_one, one_mul]
          rw [integral_prod _ h_ub0]
          have h_u2_eq (u₂ : unitInterval) :
              (∫ b₂ : unitInterval, ff (ω, u₁, 0, u₂, b₂) ∂volume) =
                (if jumpTime (sampleCoupledPath net θ (ω p).1 (net.srnJumpMap k (ω p).1) u₁) q <
                    (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞) then
                  let ω₁ := sampleCoupledPath net θ (ω p).1 (net.srnJumpMap k (ω p).1) u₁
                  let y := if fstSide then (ω₁ q).1.1 else (ω₁ q).1.2
                  let ω₂ := sampleCoupledPath net θ y (net.srnJumpMap ℓ y) u₂
                  let rem : ℝ≥0∞ := (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞)
                  (if fstSide then (-1 : ℝ) else 1) *
                    partialDeriv i (net.propensity k (ω p).1) θ *
                    partialDeriv j (net.propensity ℓ y) θ *
                    ∫ u in (jumpTime ω₁ q).toReal..(min (jumpTime ω₁ (q + 1)) rem).toReal,
                      ∫ s in (jumpTime ω p).toReal..
                        min ((min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal) ((T : ℝ) - u),
                        (f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
                          f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1)
                else 0) := by
            have h_u2_const (b₂ : unitInterval) :
                ff (ω, u₁, 0, u₂, b₂) = ff (ω, u₁, 0, u₂, 0) := by
              dsimp only [ff]
              simp only [secondBranch_def, jointSecondTermBranchValue_def,
                jointSecondOrderPath_def, jointFirstOrderPath_def, sect2Map_def,
                Function.update_self]
            simp_rw [h_u2_const, integral_const, smul_eq_mul, Measure.real, measure_univ,
              ENNReal.toReal_one, one_mul]
            dsimp only [ff]
            simp only [secondBranch_def, jointSecondTermBranchValue_def,
              jointSecondOrderPath_def, jointFirstOrderPath_def, sect2Map_def,
              Function.update_self, hp, true_and]
          simp_rw [h_u2_eq]
          exact hinner_eq ω p k hp fstSide q ℓ
            (sampleCoupledPath net θ (ω p).1 (net.srnJumpMap k (ω p).1) u₁)
        rw [integral_congr_ae h_u1,
          ← integral_map (measurable_sampleCoupledPath _ _ _ _).aemeasurable
            (by rw [map_volume_sampleCoupledPath]
                exact (hinner_sm ω p k hp fstSide q ℓ).aestronglyMeasurable),
          map_volume_sampleCoupledPath]
        simp only [G₂, p, k, fstSide, q, ℓ, hp, ↓reduceIte]
      · have h0 : ∀ r, ff (ω, r) = 0 := fun r ↦ by
          simp only [ff, secondBranch_def, sect2Map_def, hp, false_and, ↓reduceIte]
        simp only [G₂, p, hp, ↓reduceIte, h0, integral_zero]
    have h1 : ∫ z, secondBranch net i j θ f T (p, k, fstSide, q, ℓ) z ∂doubleBPALaw net θ x₀ =
        ∫ ω, (∫ r : unitInterval × unitInterval × unitInterval × unitInterval,
          ff (ω, r) ∂(volume.prod (volume.prod (volume.prod volume)))) ∂net.srnLaw θ x₀ := by
      rw [hcomp_ff]; dsimp only [Function.comp_def]
      rw [← integral_map hmp.measurable.aemeasurable
          (by rw [hmp.map_eq]; exact hm_ff.aestronglyMeasurable), hmp.map_eq,
        integral_prod _ h_ff_int]
    refine ⟨h1.trans (integral_congr_ae hG₂_ae),
      (hm_ff.stronglyMeasurable.integral_prod_right').aestronglyMeasurable.congr hG₂_ae, ?_⟩
    calc ∫⁻ ω, ‖G₂ idx ω‖ₑ ∂net.srnLaw θ x₀
        = ∫⁻ ω, ‖∫ r : unitInterval × unitInterval × unitInterval × unitInterval,
            ff (ω, r) ∂(volume.prod (volume.prod (volume.prod volume)))‖ₑ ∂net.srnLaw θ x₀ :=
          lintegral_congr_ae (hG₂_ae.mono fun ω hω ↦ congrArg (‖·‖ₑ) hω.symm)
      _ ≤ ∫⁻ ω, ∫⁻ r : unitInterval × unitInterval × unitInterval × unitInterval,
            ‖ff (ω, r)‖ₑ ∂(volume.prod (volume.prod (volume.prod volume))) ∂net.srnLaw θ x₀ :=
          lintegral_mono fun ω ↦ eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ q, ‖ff q‖ₑ ∂((net.srnLaw θ x₀).prod
            (volume.prod (volume.prod (volume.prod volume)))) :=
          (lintegral_prod _ hm_ff.aestronglyMeasurable.eNorm).symm
      _ = ∫⁻ z, ‖secondBranch net i j θ f T idx z‖ₑ ∂doubleBPALaw net θ x₀ := by
          rw [← hmp.map_eq, lintegral_map hm_ff.eNorm hmp.measurable]
          exact lintegral_congr fun z ↦ by
            dsimp only [ff]
            rw [← proj2Map_def p k fstSide q ℓ z]
            exact congrArg (‖·‖ₑ) (secondBranch_comp_proj2 net i j θ f T p k fstSide q ℓ z)
  have hsmG₂ : ∀ idx, AEStronglyMeasurable (G₂ idx) (net.srnLaw θ x₀) :=
    fun idx ↦ (hG₂_prop idx).2.1
  have hbndG₂ : (∑' idx : SecondOrderSeedIdx M, ∫⁻ ω, ‖G₂ idx ω‖ₑ ∂net.srnLaw θ x₀) < ⊤ :=
    (tsum_le_tsum fun idx ↦ (hG₂_prop idx).2.2).trans_lt
      (tsum_lintegral_secondBranch_lt_top net hdyn hreg hf hθ x₀ T)
  have hae_summable : ∀ᵐ ω ∂net.srnLaw θ x₀,
      Summable (fun idx : SecondOrderSeedIdx M ↦ G₂ idx ω) := by
    have hlt_ae : ∫⁻ ω, (∑' idx : SecondOrderSeedIdx M, ‖G₂ idx ω‖ₑ) ∂net.srnLaw θ x₀ < ⊤ := by
      rw [lintegral_tsum fun idx ↦ (hsmG₂ idx).eNorm]
      exact hbndG₂
    filter_upwards [ae_lt_top' (AEMeasurable.tsum fun idx ↦ (hsmG₂ idx).eNorm)
      hlt_ae.ne] with ω hω
    exact Summable.of_norm ((NNReal.summable_coe.mpr
      (ENNReal.tsum_coe_ne_top_iff_summable.mp
        (by simpa [eNorm_eq_nnNorm] using hω.ne))).congr fun a ↦ (coe_nnNorm _).symm)
  obtain ⟨_, _, _, hinner_bd⟩ := lintegral_secondBranch_inner_sum_le net hdyn hreg hf hθ T
  calc (∑' idx : SecondOrderSeedIdx M,
        ∫ z, secondBranch net i j θ f T idx z ∂doubleBPALaw net θ x₀)
      = ∑' idx : SecondOrderSeedIdx M, ∫ ω, G₂ idx ω ∂net.srnLaw θ x₀ :=
          tsum_congr fun idx ↦ (hG₂_prop idx).1
    _ = ∫ ω, (∑' idx : SecondOrderSeedIdx M, G₂ idx ω) ∂net.srnLaw θ x₀ :=
          (integral_tsum hsmG₂ hbndG₂.ne).symm
    _ = ∫ ω, (∑' p : ℕ, if jumpTime ω p < (T : ℝ≥0∞) then
          ∑ k : Fin M, partialDeriv i (net.propensity k (ω p).1) θ *
            ∫ ω₁, (∑' q : ℕ,
              if jumpTime ω₁ q < (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞) then
                ∑ ℓ : Fin M,
                  ((partialDeriv j (net.propensity ℓ (ω₁ q).1.2) θ *
                    ∫ ω₂, (∫ u in (jumpTime ω₁ q).toReal..
                      (min (jumpTime ω₁ (q + 1))
                        (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞)).toReal,
                      ∫ s in (jumpTime ω p).toReal..
                        min ((min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal) ((T : ℝ) - u),
                        (f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
                          f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1))
                      ∂net.srnSplitCouplingLaw θ (ω₁ q).1.2 (net.srnJumpMap ℓ (ω₁ q).1.2)) -
                   (partialDeriv j (net.propensity ℓ (ω₁ q).1.1) θ *
                    ∫ ω₂, (∫ u in (jumpTime ω₁ q).toReal..
                      (min (jumpTime ω₁ (q + 1))
                        (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞)).toReal,
                      ∫ s in (jumpTime ω p).toReal..
                        min ((min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal) ((T : ℝ) - u),
                        (f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
                          f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1))
                      ∂net.srnSplitCouplingLaw θ (ω₁ q).1.1 (net.srnJumpMap ℓ (ω₁ q).1.1)))
              else 0) ∂net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1)
        else 0) ∂net.srnLaw θ x₀ := by
          refine integral_congr_ae ?_
          filter_upwards [net.ae_jumpCountAt_lt_top_of_dynkinOn hdyn hθ x₀,
            hae_summable] with ω hω hsumm
          obtain ⟨P, hP⟩ := exists_range_jumpTime_lt (hω T)
          have hsupp2 : ∀ p ∉ Finset.range (P + 1),
              (if jumpTime ω p < (T : ℝ≥0∞) then
                ∑ k : Fin M, partialDeriv i (net.propensity k (ω p).1) θ *
                  ∫ ω₁, (∑' q : ℕ,
                    if jumpTime ω₁ q < (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞) then
                      ∑ ℓ : Fin M,
                        ((partialDeriv j (net.propensity ℓ (ω₁ q).1.2) θ *
                          ∫ ω₂, (∫ u in (jumpTime ω₁ q).toReal..
                            (min (jumpTime ω₁ (q + 1))
                              (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞)).toReal,
                            ∫ s in (jumpTime ω p).toReal..
                              min ((min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal) ((T : ℝ) - u),
                              (f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
                                f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1))
                            ∂net.srnSplitCouplingLaw θ (ω₁ q).1.2 (net.srnJumpMap ℓ (ω₁ q).1.2)) -
                         (partialDeriv j (net.propensity ℓ (ω₁ q).1.1) θ *
                          ∫ ω₂, (∫ u in (jumpTime ω₁ q).toReal..
                            (min (jumpTime ω₁ (q + 1))
                              (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞)).toReal,
                            ∫ s in (jumpTime ω p).toReal..
                              min ((min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal) ((T : ℝ) - u),
                              (f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
                                f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1))
                            ∂net.srnSplitCouplingLaw θ (ω₁ q).1.1 (net.srnJumpMap ℓ (ω₁ q).1.1)))
                    else 0) ∂net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1)
              else 0) = 0 := fun p hp_not ↦ by simp only [hP p hp_not, ↓reduceIte]
          rw [hsumm.tsum_prod' (fun p ↦ hsumm.comp_injective fun _ _ h ↦ by simpa using h),
            tsum_eq_sum (s := Finset.range (P + 1)) (fun p hp_not ↦ by
              have h0 : ∀ r, G₂ (p, r) ω = 0 := fun r ↦ by simp only [G₂, hP p hp_not, ↓reduceIte]
              simp only [h0, tsum_zero]), tsum_eq_sum hsupp2]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          by_cases hp : jumpTime ω p < (T : ℝ≥0∞)
          · simp only [hp, ↓reduceIte]
            have hsumm_p : Summable (fun r : Fin M × Bool × ℕ × Fin M ↦ G₂ (p, r) ω) :=
              hsumm.comp_injective fun _ _ h ↦ by simpa using h
            rw [hsumm_p.tsum_prod' (fun k ↦ hsumm_p.comp_injective fun _ _ h ↦ by simpa using h),
              tsum_fintype]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            let e : ℕ × Bool × Fin M ≃ Bool × ℕ × Fin M :=
              ⟨fun r ↦ (r.2.1, r.1, r.2.2), fun r ↦ (r.2.1, r.1, r.2.2),
                fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
            rw [← e.tsum_eq]
            have hsm_r : ∀ r : ℕ × Bool × Fin M,
                AEStronglyMeasurable (fun ω₁ ↦ inner ω p k r.2.1 r.1 r.2.2 ω₁)
                  (net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1)) :=
              fun ⟨q, fstSide, ℓ⟩ ↦ (hinner_sm ω p k hp fstSide q ℓ).aestronglyMeasurable
            have hnorm_inner (q : ℕ) (fstSide : Bool) (ℓ : Fin M) (ω₁ : CoupledPath N) :
                ‖inner ω p k fstSide q ℓ ω₁‖ₑ ≤
                  if jumpTime ω₁ q < (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞) then
                    ∫⁻ u₂ : unitInterval,
                      ‖let y := if fstSide then (ω₁ q).1.1 else (ω₁ q).1.2
                       let ω₂ := sampleCoupledPath net θ y (net.srnJumpMap ℓ y) u₂
                       let rem : ℝ≥0∞ := (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞)
                       (if fstSide then (-1 : ℝ) else 1) *
                         partialDeriv i (net.propensity k (ω p).1) θ *
                         partialDeriv j (net.propensity ℓ y) θ *
                         ∫ u in (jumpTime ω₁ q).toReal..(min (jumpTime ω₁ (q + 1)) rem).toReal,
                           ∫ s in (jumpTime ω p).toReal..
                             min ((min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal) ((T : ℝ) - u),
                             (f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
                               f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1)‖ₑ ∂volume
                  else 0 := by
              rw [← hinner_eq ω p k hp fstSide q ℓ ω₁]
              by_cases hq : jumpTime ω₁ q < (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞)
              · simp only [hq, ↓reduceIte]; exact eNorm_integral_le_lintegral_eNorm _
              · simp [hq]
            have hbnd_r : (∑' r : ℕ × Bool × Fin M,
                ∫⁻ ω₁, ‖inner ω p k r.2.1 r.1 r.2.2 ω₁‖ₑ
                  ∂net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1)) < ⊤ := by
              calc (∑' r : ℕ × Bool × Fin M,
                    ∫⁻ ω₁, ‖inner ω p k r.2.1 r.1 r.2.2 ω₁‖ₑ
                      ∂net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1))
                  = ∑' q : ℕ, ∑ fstSide : Bool, ∑ ℓ : Fin M,
                      ∫⁻ ω₁, ‖inner ω p k fstSide q ℓ ω₁‖ₑ
                        ∂net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1) := by
                    rw [tsum_prod']; refine tsum_congr fun q ↦ ?_
                    rw [tsum_prod', tsum_fintype]
                    exact Finset.sum_congr rfl fun _ _ ↦ tsum_fintype _
                _ ≤ ENNReal.ofReal _ :=
                    (tsum_le_tsum fun q ↦ Finset.sum_le_sum fun fstSide _ ↦
                      Finset.sum_le_sum fun ℓ _ ↦ lintegral_mono (hnorm_inner q fstSide ℓ)).trans
                      (hinner_bd ω p k hp)
                _ < ⊤ := ENNReal.ofReal_lt_top
            have htsum_eq :
                (∑' r : ℕ × Bool × Fin M, G₂ (p, k, e r) ω) =
                  ∫ ω₁, (∑' r : ℕ × Bool × Fin M, inner ω p k r.2.1 r.1 r.2.2 ω₁)
                    ∂net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1) := by
              simpa [G₂, e, hp] using (integral_tsum hsm_r hbnd_r.ne).symm
            rw [htsum_eq, ← integral_const_mul]
            refine integral_congr_ae ?_
            let rem : ℝ≥0∞ := (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞)
            filter_upwards [ae_jumpCountAt_lt_top_srnSplitCoupling hdyn hθ (ω p).1
              (net.srnJumpMap k (ω p).1)] with ω₁ hω₁
            obtain ⟨Q, hQ⟩ := exists_range_jumpTime_lt (hω₁ rem.toNNReal)
            have hQ' : ∀ q ∉ Finset.range (Q + 1), ¬ jumpTime ω₁ q < rem := fun q hq ↦ by
              simpa [rem] using hQ q hq
            have hsupp_r : ∀ r ∉ Finset.range (Q + 1) ×ˢ
                (Finset.univ ×ˢ (Finset.univ : Finset (Fin M))),
                inner ω p k r.2.1 r.1 r.2.2 ω₁ = 0 := fun ⟨q, fstSide, ℓ⟩ hmem ↦ by
              have hq_not : q ∉ Finset.range (Q + 1) := by simpa [Finset.mem_product] using hmem
              simp [inner, rem, hQ' q hq_not]
            rw [tsum_eq_sum hsupp_r, Finset.sum_product,
              tsum_eq_sum (s := Finset.range (Q + 1)) (fun q hq ↦
                ite_eq_right_iff.mpr fun h ↦ (hQ' q hq h).elim),
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [Finset.sum_product]
            by_cases hq : jumpTime ω₁ q < rem
            · simp only [hq, ↓reduceIte, rem, Fintype.sum_bool]
              rw [← Finset.sum_add_distrib, Finset.mul_sum]
              refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
              simp only [inner, rem, hq, ↓reduceIte, Bool.false_eq_true]
              ring
            · simp [inner, rem, hq]
          · have h0 : ∀ r, G₂ (p, r) ω = 0 := fun r ↦ by simp only [G₂, hp, ↓reduceIte]
            simp only [hp, ↓reduceIte, h0, tsum_zero]

/-- Integrability of the joint-space unmodulated Double BPA estimator `doubleBPAEstimator`
under the joint probability law `doubleBPALaw net θ x₀` (Section 3.1.2, `main.tex:346-408`). -/
theorem integrable_doubleBPAEstimator (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hdyn : net.SatisfiesPropensityDynkinOn U)
    {i j : Fin d} (hreg : net.SatisfiesPropensityRegularityOn U i j)
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) {θ : Fin d → ℝ} (hθ : θ ∈ U)
    (x₀ : Fin N → ℕ) (T : ℝ≥0) :
    Integrable (doubleBPAEstimator net i j θ f T) (doubleBPALaw net θ x₀) := by
  have h1 := (integrable_tsum_of_ae_finite (measurable_firstBranch net i j θ f T)
    (tsum_lintegral_firstBranch_lt_top net hdyn hreg hf hθ x₀ T)
    (ae_finite_firstBranch_support net hdyn hθ x₀ T fun idx z h ↦ by
      simp [firstBranch_def, h])).1
  have h2 := (integrable_tsum_of_ae_finite (measurable_secondBranch net i j θ f T)
    (tsum_lintegral_secondBranch_lt_top net hdyn hreg hf hθ x₀ T)
    (ae_finite_secondBranch_support net hdyn hθ x₀ T fun idx z h ↦ by
      simp [secondBranch_def, h])).1
  have hreg_ji := satisfiesPropensityRegularityOn_swap' net hU hreg
  have h3 := (integrable_tsum_of_ae_finite (measurable_secondBranch net j i θ f T)
    (tsum_lintegral_secondBranch_lt_top net hdyn hreg_ji hf hθ x₀ T)
    (ae_finite_secondBranch_support net hdyn hθ x₀ T fun idx z h ↦ by
      simp [secondBranch_def, h])).1
  exact ((h1.add h2).add h3).congr (by
    filter_upwards [ae_doubleBPAEstimator_eq_branchSums net hdyn hθ i j f x₀ T] with z hz
    exact hz.symm)

/-- Unbiasedness of the joint-space unmodulated Double BPA estimator `doubleBPAEstimator`:
`𝔼[doubleBPAEstimator] = S_θ^{(i,j)}(x₀, f, T)` (Section 3.1.2, Eq. (21), `main.tex:346-408`). -/
theorem integral_doubleBPAEstimator_eq_secondOrderSensitivity (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hdyn : net.SatisfiesPropensityDynkinOn U)
    {i j : Fin d} (hreg : net.SatisfiesPropensityRegularityOn U i j)
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) {θ : Fin d → ℝ} (hθ : θ ∈ U)
    (x₀ : Fin N → ℕ) (T : ℝ≥0) :
    ∫ z, doubleBPAEstimator net i j θ f T z ∂doubleBPALaw net θ x₀ =
      net.secondOrderSensitivity i j θ x₀ f T := by
  have h1 := integrable_tsum_of_ae_finite (measurable_firstBranch net i j θ f T)
    (tsum_lintegral_firstBranch_lt_top net hdyn hreg hf hθ x₀ T)
    (ae_finite_firstBranch_support net hdyn hθ x₀ T fun idx z h ↦ by simp [firstBranch_def, h])
  have h2 := integrable_tsum_of_ae_finite (measurable_secondBranch net i j θ f T)
    (tsum_lintegral_secondBranch_lt_top net hdyn hreg hf hθ x₀ T)
    (ae_finite_secondBranch_support net hdyn hθ x₀ T fun idx z h ↦ by
      simp [secondBranch_def, h])
  have hreg_ji := satisfiesPropensityRegularityOn_swap' net hU hreg
  have h3 := integrable_tsum_of_ae_finite (measurable_secondBranch net j i θ f T)
    (tsum_lintegral_secondBranch_lt_top net hdyn hreg_ji hf hθ x₀ T)
    (ae_finite_secondBranch_support net hdyn hθ x₀ T fun idx z h ↦ by
      simp [secondBranch_def, h])
  have hadd123 := integral_add (h1.1.add h2.1) h3.1
  have hadd12 := integral_add h1.1 h2.1
  simp only [Pi.add_apply] at hadd123 hadd12
  rw [integral_congr_ae (ae_doubleBPAEstimator_eq_branchSums net hdyn hθ i j f x₀ T),
    hadd123, hadd12, h1.2.2, h2.2.2, h3.2.2,
    sum_integral_firstBranch_eq net hdyn hreg hf hθ x₀ T,
    sum_integral_secondBranch_eq net hU hdyn hreg hf hθ x₀ T,
    sum_integral_secondBranch_eq net hU hdyn hreg_ji hf hθ x₀ T]
  obtain ⟨hc3, hpi, hpj, hpij⟩ :=
    (ReactionNetwork.satisfiesPropensityRegularityOn_def net U i j).mp hreg
  have hreg1 : ∀ k x, ContDiffOn ℝ 1 (net.propensity k x) U :=
    fun k x ↦ (hc3 k x).of_le (by norm_num)
  obtain ⟨K₁, hK₁, m₁, hbd₁⟩ := exists_uniform_nat_pow_bound hpij
  obtain ⟨Ki, hKi, mi, hbdi⟩ := exists_uniform_nat_pow_bound hpi
  obtain ⟨Kj, hKj, mj, hbdj⟩ := exists_uniform_nat_pow_bound hpj
  obtain ⟨Kψ, hKψ, cψ, hcψ, mψ, hbdψ⟩ := net.abs_expectedOutput_le_of_polyGrowth hdyn hf
  obtain ⟨Ksj, hKsj, csj, hcsj, msj, hbdsj⟩ :=
    net.abs_firstOrderSensitivity_le_of_polyGrowth hU hdyn hreg1 hpj hf
  obtain ⟨Ksi, hKsi, csi, hcsi, msi, hbdsi⟩ :=
    net.abs_firstOrderSensitivity_le_of_polyGrowth hU hdyn hreg1 hpi hf
  have hcont_sens (a : Fin d)
      (hpa : ∀ k, ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ), ∀ x, ∀ ξ ∈ U,
        |partialDeriv a (net.propensity k x) ξ| ≤ C * (1 + (stateNorm x : ℝ) ^ r))
      (y : Fin N → ℕ) :
      Continuous (fun s : ℝ ↦ net.firstOrderSensitivity a θ y f ((T : ℝ) - s).toNNReal) := by
    have hc := (net.continuousOn_firstOrderSensitivity hU hdyn hreg1 hpa hf y).comp_continuous
      (continuous_const.prodMk ((continuous_const (y := (T : ℝ)).sub continuous_id).max
        continuous_const))
      fun _ ↦ ⟨hθ, Set.mem_Ici.mpr (le_max_right _ _)⟩
    exact hc.congr fun s ↦ by dsimp only [Function.comp_apply]; congr 1; ext; simp
  have hk1 (k : Fin M) : Integrable (fun ω ↦ ∫ s in (0 : ℝ)..(T : ℝ),
      partialDeriv2 i j (net.propensity k (jumpProcess ω s.toNNReal)) θ *
        stateDiff (net.stoich k)
          (fun y ↦ net.expectedOutput θ y f ((T : ℝ) - s).toNNReal)
          (jumpProcess ω s.toNNReal)) (net.srnLaw θ x₀) :=
    (propensityDeriv_mul_stateDiff_fubini net hdyn hθ x₀ T k hK₁ (fun y ↦ hbd₁ k y θ hθ)
      hKψ hcψ (fun r z ↦ hbdψ θ hθ r z)
      (continuous_expectedOutput_sub_stoich hdyn hreg1 hf hθ T k)).2.1
  have hk2 (k : Fin M) : Integrable (fun ω ↦ ∫ s in (0 : ℝ)..(T : ℝ),
      partialDeriv i (net.propensity k (jumpProcess ω s.toNNReal)) θ *
        stateDiff (net.stoich k)
          (fun y ↦ net.firstOrderSensitivity j θ y f ((T : ℝ) - s).toNNReal)
          (jumpProcess ω s.toNNReal)) (net.srnLaw θ x₀) :=
    (propensityDeriv_mul_stateDiff_fubini net hdyn hθ x₀ T k hKi (fun y ↦ hbdi k y θ hθ)
      hKsj hcsj (fun r z ↦ hbdsj θ hθ r z) fun y ↦ by
        simp only [stateDiff_apply, ← ReactionNetwork.srnJumpMap_apply]
        exact (hcont_sens j hpj _).sub (hcont_sens j hpj _)).2.1
  have hk3 (k : Fin M) : Integrable (fun ω ↦ ∫ s in (0 : ℝ)..(T : ℝ),
      partialDeriv j (net.propensity k (jumpProcess ω s.toNNReal)) θ *
        stateDiff (net.stoich k)
          (fun y ↦ net.firstOrderSensitivity i θ y f ((T : ℝ) - s).toNNReal)
          (jumpProcess ω s.toNNReal)) (net.srnLaw θ x₀) :=
    (propensityDeriv_mul_stateDiff_fubini net hdyn hθ x₀ T k hKj (fun y ↦ hbdj k y θ hθ)
      hKsi hcsi (fun r z ↦ hbdsi θ hθ r z) fun y ↦ by
        simp only [stateDiff_apply, ← ReactionNetwork.srnJumpMap_apply]
        exact (hcont_sens i hpi _).sub (hcont_sens i hpi _)).2.1
  have hint_t1 := MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦ hk1 k
  have hint_t2 : Integrable (secondOrderCrossTerm net i j θ f T) (net.srnLaw θ x₀) :=
    (MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦ hk2 k).congr
      (Filter.Eventually.of_forall fun ω ↦ (secondOrderCrossTerm_def net i j θ f T ω).symm)
  have hint_t3 : Integrable (secondOrderCrossTerm net j i θ f T) (net.srnLaw θ x₀) :=
    (MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦ hk3 k).congr
      (Filter.Eventually.of_forall fun ω ↦ (secondOrderCrossTerm_def net j i θ f T ω).symm)
  rw [← MeasureTheory.integral_finsetSum Finset.univ (fun k _ ↦ hk1 k),
    ← MeasureTheory.integral_finsetSum Finset.univ (fun k _ ↦ hk2 k),
    ← MeasureTheory.integral_finsetSum Finset.univ (fun k _ ↦ hk3 k)]
  simp_rw [← secondOrderCrossTerm_def]
  have hadd_t12 := integral_add hint_t1 hint_t2
  have hadd_t123 := integral_add (hint_t1.add hint_t2) hint_t3
  simp only [Pi.add_apply] at hadd_t12 hadd_t123
  rw [← hadd_t12, ← hadd_t123]
  rw [net.secondOrderSensitivity_eq_integral_secondOrderPathFunctional hU hdyn hreg hf hθ x₀ T]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  exact (secondOrderPathFunctional_eq_first_plus_cross net i j θ f T ω).symm

/-- Integrability of the Bernoulli-modulated joint-space Double BPA estimator
`bernoulliDoubleBPAEstimator` (Algorithm 1) under `doubleBPALaw net θ x₀` for any positive
thinning thresholds `C₁, C₂ > 0` (Section 3.1.3, `main.tex:415-483`). -/
theorem integrable_bernoulliDoubleBPAEstimator (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hdyn : net.SatisfiesPropensityDynkinOn U)
    {i j : Fin d} (hreg : net.SatisfiesPropensityRegularityOn U i j)
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) {θ : Fin d → ℝ} (hθ : θ ∈ U)
    (x₀ : Fin N → ℕ) (T : ℝ≥0) {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    Integrable (bernoulliDoubleBPAEstimator net i j θ f T C₁ C₂) (doubleBPALaw net θ x₀) := by
  have hbnd1 : (∑' idx : FirstOrderSeedIdx M,
      ∫⁻ z, ‖bernoulliFirstBranch net i j θ f T C₁ idx z‖ₑ ∂doubleBPALaw net θ x₀) < ⊤ := by
    simp_rw [fun idx : FirstOrderSeedIdx M ↦
      lintegral_bernoulliFirstBranch_eq net i j θ f x₀ T hC₁ idx.1 idx.2]
    exact tsum_lintegral_firstBranch_lt_top net hdyn hreg hf hθ x₀ T
  have hbnd2 : (∑' idx : SecondOrderSeedIdx M,
      ∫⁻ z, ‖bernoulliSecondBranch net i j θ f T C₁ C₂ idx z‖ₑ ∂doubleBPALaw net θ x₀) < ⊤ := by
    simp_rw [fun idx : SecondOrderSeedIdx M ↦
      lintegral_bernoulliSecondBranch_eq net i j θ f x₀ T hC₁ hC₂
        idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1 idx.2.2.2.2]
    exact tsum_lintegral_secondBranch_lt_top net hdyn hreg hf hθ x₀ T
  have hreg_ji := satisfiesPropensityRegularityOn_swap' net hU hreg
  have hbnd3 : (∑' idx : SecondOrderSeedIdx M,
      ∫⁻ z, ‖bernoulliSecondBranch net j i θ f T C₁ C₂ idx z‖ₑ ∂doubleBPALaw net θ x₀) < ⊤ := by
    simp_rw [fun idx : SecondOrderSeedIdx M ↦
      lintegral_bernoulliSecondBranch_eq net j i θ f x₀ T hC₁ hC₂
        idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1 idx.2.2.2.2]
    exact tsum_lintegral_secondBranch_lt_top net hdyn hreg_ji hf hθ x₀ T
  have h1 := (integrable_tsum_of_ae_finite (measurable_bernoulliFirstBranch net i j θ f T C₁) hbnd1
    (ae_finite_firstBranch_support net hdyn hθ x₀ T fun idx z h ↦ by
      simp [bernoulliFirstBranch_def, h])).1
  have h2 := (integrable_tsum_of_ae_finite (measurable_bernoulliSecondBranch net i j θ f T C₁ C₂)
    hbnd2 (ae_finite_secondBranch_support net hdyn hθ x₀ T fun idx z h ↦ by
      simp [bernoulliSecondBranch_def, h])).1
  have h3 := (integrable_tsum_of_ae_finite (measurable_bernoulliSecondBranch net j i θ f T C₁ C₂)
    hbnd3 (ae_finite_secondBranch_support net hdyn hθ x₀ T fun idx z h ↦ by
      simp [bernoulliSecondBranch_def, h])).1
  exact ((h1.add h2).add h3).congr (by
    filter_upwards [ae_bernoulliDoubleBPAEstimator_eq_branchSums
      net hdyn hθ i j f x₀ T C₁ C₂] with z hz
    exact hz.symm)

/-- Unbiasedness of the Bernoulli-modulated joint-space Double BPA estimator
`bernoulliDoubleBPAEstimator` (Algorithm 1):
`𝔼[bernoulliDoubleBPAEstimator] = S_θ^{(i,j)}(x₀, f, T)` (Section 3.1.3, Eqs. (24)–(25),
`main.tex:415-483`). -/
theorem integral_bernoulliDoubleBPAEstimator_eq_secondOrderSensitivity
    (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hdyn : net.SatisfiesPropensityDynkinOn U)
    {i j : Fin d} (hreg : net.SatisfiesPropensityRegularityOn U i j)
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) {θ : Fin d → ℝ} (hθ : θ ∈ U)
    (x₀ : Fin N → ℕ) (T : ℝ≥0) {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∫ z, bernoulliDoubleBPAEstimator net i j θ f T C₁ C₂ z ∂doubleBPALaw net θ x₀ =
      net.secondOrderSensitivity i j θ x₀ f T := by
  have hlt1 := tsum_lintegral_firstBranch_lt_top net hdyn hreg hf hθ x₀ T
  have hlt2 := tsum_lintegral_secondBranch_lt_top net hdyn hreg hf hθ x₀ T
  have hreg_ji := satisfiesPropensityRegularityOn_swap' net hU hreg
  have hlt3 := tsum_lintegral_secondBranch_lt_top net hdyn hreg_ji hf hθ x₀ T
  have hbnd1 : (∑' idx : FirstOrderSeedIdx M,
      ∫⁻ z, ‖bernoulliFirstBranch net i j θ f T C₁ idx z‖ₑ ∂doubleBPALaw net θ x₀) < ⊤ := by
    simp_rw [fun idx : FirstOrderSeedIdx M ↦
      lintegral_bernoulliFirstBranch_eq net i j θ f x₀ T hC₁ idx.1 idx.2]
    exact hlt1
  have hbnd2 : (∑' idx : SecondOrderSeedIdx M,
      ∫⁻ z, ‖bernoulliSecondBranch net i j θ f T C₁ C₂ idx z‖ₑ ∂doubleBPALaw net θ x₀) < ⊤ := by
    simp_rw [fun idx : SecondOrderSeedIdx M ↦
      lintegral_bernoulliSecondBranch_eq net i j θ f x₀ T hC₁ hC₂
        idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1 idx.2.2.2.2]
    exact hlt2
  have hbnd3 : (∑' idx : SecondOrderSeedIdx M,
      ∫⁻ z, ‖bernoulliSecondBranch net j i θ f T C₁ C₂ idx z‖ₑ ∂doubleBPALaw net θ x₀) < ⊤ := by
    simp_rw [fun idx : SecondOrderSeedIdx M ↦
      lintegral_bernoulliSecondBranch_eq net j i θ f x₀ T hC₁ hC₂
        idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1 idx.2.2.2.2]
    exact hlt3
  have hb1 := integrable_tsum_of_ae_finite (measurable_bernoulliFirstBranch net i j θ f T C₁) hbnd1
    (ae_finite_firstBranch_support net hdyn hθ x₀ T fun idx z h ↦ by
      simp [bernoulliFirstBranch_def, h])
  have hb2 := integrable_tsum_of_ae_finite (measurable_bernoulliSecondBranch net i j θ f T C₁ C₂)
    hbnd2 (ae_finite_secondBranch_support net hdyn hθ x₀ T fun idx z h ↦ by
      simp [bernoulliSecondBranch_def, h])
  have hb3 := integrable_tsum_of_ae_finite (measurable_bernoulliSecondBranch net j i θ f T C₁ C₂)
    hbnd3 (ae_finite_secondBranch_support net hdyn hθ x₀ T fun idx z h ↦ by
      simp [bernoulliSecondBranch_def, h])
  have hf1 := integrable_tsum_of_ae_finite (measurable_firstBranch net i j θ f T) hlt1
    (ae_finite_firstBranch_support net hdyn hθ x₀ T fun idx z h ↦ by simp [firstBranch_def, h])
  have hf2 := integrable_tsum_of_ae_finite (measurable_secondBranch net i j θ f T) hlt2
    (ae_finite_secondBranch_support net hdyn hθ x₀ T fun idx z h ↦ by simp [secondBranch_def, h])
  have hf3 := integrable_tsum_of_ae_finite (measurable_secondBranch net j i θ f T) hlt3
    (ae_finite_secondBranch_support net hdyn hθ x₀ T fun idx z h ↦ by simp [secondBranch_def, h])
  have hbadd123 := integral_add (hb1.1.add hb2.1) hb3.1
  have hbadd12 := integral_add hb1.1 hb2.1
  simp only [Pi.add_apply] at hbadd123 hbadd12
  have hfadd123 := integral_add (hf1.1.add hf2.1) hf3.1
  have hfadd12 := integral_add hf1.1 hf2.1
  simp only [Pi.add_apply] at hfadd123 hfadd12
  rw [integral_congr_ae
      (ae_bernoulliDoubleBPAEstimator_eq_branchSums net hdyn hθ i j f x₀ T C₁ C₂),
    hbadd123, hbadd12, hb1.2.2, hb2.2.2, hb3.2.2]
  have heq1 : (∑' idx : FirstOrderSeedIdx M,
      ∫ z, bernoulliFirstBranch net i j θ f T C₁ idx z ∂doubleBPALaw net θ x₀) =
      ∑' idx : FirstOrderSeedIdx M,
        ∫ z, firstBranch net i j θ f T idx z ∂doubleBPALaw net θ x₀ :=
    tsum_congr fun ⟨p, k⟩ ↦
      integral_bernoulliFirstBranch_eq net i j θ f x₀ T hC₁ p k (hb1.2.1 (p, k)) (hf1.2.1 (p, k))
  have heq2 : (∑' idx : SecondOrderSeedIdx M,
      ∫ z, bernoulliSecondBranch net i j θ f T C₁ C₂ idx z ∂doubleBPALaw net θ x₀) =
      ∑' idx : SecondOrderSeedIdx M,
        ∫ z, secondBranch net i j θ f T idx z ∂doubleBPALaw net θ x₀ :=
    tsum_congr fun ⟨p, k, fstSide, q, ℓ⟩ ↦
      integral_bernoulliSecondBranch_eq net i j θ f x₀ T hC₁ hC₂ p k fstSide q ℓ
        (hb2.2.1 _) (hf2.2.1 _)
  have heq3 : (∑' idx : SecondOrderSeedIdx M,
      ∫ z, bernoulliSecondBranch net j i θ f T C₁ C₂ idx z ∂doubleBPALaw net θ x₀) =
      ∑' idx : SecondOrderSeedIdx M,
        ∫ z, secondBranch net j i θ f T idx z ∂doubleBPALaw net θ x₀ :=
    tsum_congr fun ⟨p, k, fstSide, q, ℓ⟩ ↦
      integral_bernoulliSecondBranch_eq net j i θ f x₀ T hC₁ hC₂ p k fstSide q ℓ
        (hb3.2.1 _) (hf3.2.1 _)
  rw [heq1, heq2, heq3, ← hf1.2.2, ← hf2.2.2, ← hf3.2.2, ← hfadd12, ← hfadd123,
    ← integral_congr_ae (ae_doubleBPAEstimator_eq_branchSums net hdyn hθ i j f x₀ T)]
  exact integral_doubleBPAEstimator_eq_secondOrderSensitivity net hU hdyn hreg hf hθ x₀ T

end SecondOrderAndMain

end Papers.arxiv_2410_11471

end
