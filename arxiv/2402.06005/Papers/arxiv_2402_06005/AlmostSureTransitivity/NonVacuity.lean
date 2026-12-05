module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Cebra, Alexander Strang, "The
   Almost Sure Evolution of Hierarchy Among Similar Competitors", arXiv:2402.06005 (v1),
   https://arxiv.org/abs/2402.06005. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_06005.AlmostSureTransitivity.Core
public import Papers.arxiv_2402_06005.AlmostSureTransitivity.Witnesses

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Additional Non-Vacuity Witnesses for Theorems 2, 3, and Supplementary Corollary 3.1

This module proves unconditional non-degenerate joint-hypothesis witness theorems for
`theorem2_almost_sure_transitivity`, `theorem3_almost_sure_transitivity`, and
`supp_corollary3_1_of_ae_grad_nonzero` (`main.tex:267-300, 1114-1337`).
-/

public section

namespace Papers.arxiv_2402_06005

open Filter MeasureTheory ProbabilityTheory SimpleGraph Topology
open scoped BigOperators InnerProductSpace Matrix ENNReal

section MoreWitnesses

private lemma isotropic_posDef_witness {T : ℕ} {κ : ℝ} (hκ : 0 < κ) :
    ((κ ^ 2) • (1 : Matrix (Fin T) (Fin T) ℝ)).PosDef :=
  Matrix.PosDef.one.smul (sq_pos_of_pos hκ)

private lemma decaysSlowerThan_pow3_pow4_witness :
    DecaysSlowerThan (fun κ : ℝ ↦ κ ^ (3 : ℕ)) (fun κ : ℝ ↦ κ ^ (4 : ℕ)) := by
  have hp3 := decaysAtLeastAs_pow (by decide : (3 : ℕ) ≠ 0)
  have hp4 := decaysAtLeastAs_pow (by decide : (4 : ℕ) ≠ 0)
  rw [decaysAtLeastAs_def] at hp3 hp4
  rw [decaysSlowerThan_def, decaysFasterThan_def]
  refine ⟨hp3.1, hp3.2.1, hp3.1, hp3.2.1, ?_⟩
  refine ((continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with κ (hκ : 0 < κ)
  rw [id_eq, abs_of_pos (pow_pos hκ 4)]
  field_simp [hκ.ne']

private lemma decaysSlowerThan_rpow_id_witness {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    DecaysSlowerThan (fun κ : ℝ ↦ κ ^ a) id := by
  rw [decaysSlowerThan_def, decaysFasterThan_def]
  have hpos : ∀ᶠ κ : ℝ in 𝓝[>] 0, 0 < κ ^ a :=
    eventually_mem_nhdsWithin.mono fun _ hκ ↦ Real.rpow_pos_of_pos hκ a
  have h0 : Tendsto (fun κ : ℝ ↦ κ ^ a) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow ha0.ne'] using
      ((Real.continuous_rpow_const ha0.le).tendsto 0).mono_left nhdsWithin_le_nhds
  have hsub : Tendsto (fun κ : ℝ ↦ κ ^ (1 - a)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow (sub_pos.mpr ha1).ne'] using
      ((Real.continuous_rpow_const (sub_pos.mpr ha1).le).tendsto 0).mono_left nhdsWithin_le_nhds
  refine ⟨h0, hpos, h0, hpos, ?_⟩
  refine hsub.congr' (eventually_mem_nhdsWithin.mono fun κ (hκ : 0 < κ) ↦ ?_)
  dsimp only [id]
  rw [abs_of_pos hκ, eq_div_iff (Real.rpow_pos_of_pos hκ a).ne', ← Real.rpow_add hκ]
  simp

private lemma randomFourierMode_pair_gt_tendsto_one :
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      randomFourierMode 1 1 (1 / 8) 0 1
    let z : EuclideanSpace ℝ (Fin 2) := 0
    let π : ℝ → Measure (EuclideanSpace ℝ (Fin 2)) :=
      fun κ ↦ multivariateGaussian z ((κ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    Tendsto (fun κ ↦ ((π κ).prod (π κ)
      {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
        3 * κ ^ (3 : ℕ) < f p.1 p.2 ^ 2}).toReal) (𝓝[>] 0) (𝓝 1) := by
  intro f z π
  have hprob : ∀ κ, 0 < κ → IsProbabilityMeasure (π κ) := fun _ _ ↦ inferInstance
  have hf_meas : Measurable (Function.uncurry f) :=
    (randomFourierMode_continuous 1 1 (1 / 8) 0 1).measurable
  have h0 : Tendsto (fun κ : ℝ ↦ ((π κ).prod (π κ)
      {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
        3 * κ ^ (3 : ℕ) < f p.1 p.2 ^ 2}ᶜ).toReal) (𝓝[>] 0) (𝓝 0) := by
    let g := randomFourierModeGrad (T := 2) 1 1 (1 / 8) 0 1 z
    let Hxx := randomFourierModeHessXX (T := 2) 1 1 (1 / 8) 0 1 z
    let Hxy := randomFourierModeHessXY (T := 2) 1 1 (1 / 8) 0 1 z
    have hf_quad := randomFourierMode_isQuadraticallyApproximableAt (T := 2) 1 1 (1 / 8) 0 1 z
    have harg : 2 * Real.pi * (1 : ℕ) * ((0 : ℝ) - 1 / 8) = -(Real.pi / 4) := by ring
    have hg_ne : g ≠ 0 := fun h0' ↦ by
      have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0'
      simp only [g, randomFourierModeGrad_apply, z, PiLp.zero_apply, ↓reduceIte, zero_ne_one,
        add_zero, harg, Real.cos_neg, Real.cos_pi_div_four] at hval
      exact Real.pi_ne_zero (by
        nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)])
    have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
    obtain ⟨r₀, M', hr₀, hM', hlin⟩ := hf_quad.linear_error_bound
    let R : ℝ → ℝ := fun κ ↦ κ ^ ((4 : ℝ) / 5)
    let w : ℝ → ℝ := fun κ ↦ Real.sqrt (3 * κ ^ 3) + 4 * M' * R κ ^ 2
    have hconc_rate := gaussianIsotropic_concentratesAtRate z
    rw [concentratesAtRate_def] at hconc_rate
    have hR_tail : Tendsto (fun κ ↦ (π κ {x | R κ < ‖x - z‖}).toReal) (𝓝[>] 0) (𝓝 0) :=
      hconc_rate.2.2.2.1 R (decaysSlowerThan_rpow_id_witness (by norm_num) (by norm_num))
    let κ_max : ℝ := min 1 ((r₀ / 2) ^ ((5 : ℝ) / 4))
    have hκ_max_pos : 0 < κ_max := lt_min zero_lt_one (Real.rpow_pos_of_pos (half_pos hr₀) _)
    have hκ_max_band : ∀ κ, 0 < κ → κ ≤ κ_max → R κ < r₀ := fun κ hκ hle ↦ by
      have hrpow : κ ^ ((4 : ℝ) / 5) ≤ ((r₀ / 2) ^ ((5 : ℝ) / 4)) ^ ((4 : ℝ) / 5) :=
        Real.rpow_le_rpow hκ.le (hle.trans (min_le_right _ _)) (by norm_num)
      rw [← Real.rpow_mul (half_pos hr₀).le, show ((5 : ℝ) / 4) * ((4 : ℝ) / 5) = 1 by norm_num,
        Real.rpow_one] at hrpow
      exact hrpow.trans_lt (half_lt_self hr₀)
    let c0 : ℝ := (2 * Real.pi) ^ (-(2 : ℝ) / 2)
    let C₁ : ℝ := c0 * (2 * (Real.sqrt 3 + 4 * M') / ‖g‖) * 2
    have hC₁ : 0 ≤ C₁ := by positivity
    have hE_zero : Tendsto (fun κ ↦ ((π κ).prod (π κ) {p |
        ‖p.1 - z‖ ≤ R κ ∧ ‖p.2 - z‖ ≤ R κ ∧ |⟪g, p.1 - p.2⟫_ℝ| ≤ w κ}).toReal)
        (𝓝[>] 0) (𝓝 0) := by
      let p : ℝ := (3 : ℝ) / 10
      have hp_pos : 0 < p := by norm_num
      have hpow0 : Tendsto (fun κ : ℝ ↦ C₁ * κ ^ p) (𝓝[>] 0) (𝓝 0) := by
        simpa [p, Real.zero_rpow hp_pos.ne'] using
          ((Real.continuous_rpow_const hp_pos.le).tendsto 0).mono_left
            nhdsWithin_le_nhds |>.const_mul C₁
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_ hpow0
      filter_upwards [Ioo_mem_nhdsGT hκ_max_pos] with κ ⟨hκ, hlt⟩
      have := hprob κ hκ
      have hk1 : κ ≤ 1 := hlt.le.trans (min_le_left _ _)
      let A : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) := fun x ↦
        {y | ‖y - z‖ ≤ R κ ∧ |⟪g, x - y⟫_ℝ| ≤ w κ}
      let E : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
        {q | ‖q.1 - z‖ ≤ R κ ∧ q.2 ∈ A q.1}
      have hA_meas : ∀ x, MeasurableSet (A x) := fun x ↦
        (volume_slice_cylinder_le (T := 2) (by decide) hg_ne z x
          (Real.rpow_nonneg hκ.le _) (by positivity)).1
      have hE_meas : MeasurableSet E := by
        have h1' : MeasurableSet
            {q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) | ‖q.1 - z‖ ≤ R κ} :=
          isClosed_le (continuous_norm.comp (continuous_fst.sub continuous_const))
            continuous_const |>.measurableSet
        have h2' : MeasurableSet
            {q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) | ‖q.2 - z‖ ≤ R κ} :=
          isClosed_le (continuous_norm.comp (continuous_snd.sub continuous_const))
            continuous_const |>.measurableSet
        have h3' : MeasurableSet
            {q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
              |⟪g, q.1 - q.2⟫_ℝ| ≤ w κ} :=
          isClosed_le (continuous_abs.comp (continuous_const.inner
            (continuous_fst.sub continuous_snd))) continuous_const |>.measurableSet
        exact h1'.inter (h2'.inter h3')
      have hvol_le : ∀ x, volume (A x) ≤
          ENNReal.ofReal ((2 * w κ / ‖g‖) * (2 * R κ) ^ (2 - 1)) := fun x ↦
        (volume_slice_cylinder_le (T := 2) (by decide) hg_ne z x
          (Real.rpow_nonneg hκ.le _) (by positivity)).2
      let covS : Matrix (Fin 2) (Fin 2) ℝ := (κ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      have hcovS_pd : covS.PosDef := isotropic_posDef_witness hκ
      have hpdf_le : ∀ y, TauCeti.Probability.multivariateGaussianPDF z covS y ≤
          ENNReal.ofReal (c0 * (κ ^ 2)⁻¹) := fun y ↦ by
        simpa [covS, c0, Fintype.card_fin] using multivariateGaussianPDF_isotropic_le z hκ y
      have hpiA : ∀ x, π κ (A x) ≤
          ENNReal.ofReal (c0 * (κ ^ 2)⁻¹) *
            ENNReal.ofReal ((2 * w κ / ‖g‖) * (2 * R κ) ^ (2 - 1)) := fun x ↦ by
        change multivariateGaussian z covS (A x) ≤ _
        rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hcovS_pd z,
          withDensity_apply _ (hA_meas x)]
        calc ∫⁻ y in A x, TauCeti.Probability.multivariateGaussianPDF z covS y ∂volume
            ≤ ∫⁻ _ in A x, ENNReal.ofReal (c0 * (κ ^ 2)⁻¹) ∂volume :=
              setLIntegral_mono' (hA_meas x) fun y _ ↦ hpdf_le y
          _ = ENNReal.ofReal (c0 * (κ ^ 2)⁻¹) * volume (A x) := setLIntegral_const _ _
          _ ≤ ENNReal.ofReal (c0 * (κ ^ 2)⁻¹) *
                ENNReal.ofReal ((2 * w κ / ‖g‖) * (2 * R κ) ^ (2 - 1)) :=
              mul_le_mul_right (hvol_le x) _
      have hprod_le : (π κ).prod (π κ) E ≤
          ENNReal.ofReal (c0 * (κ ^ 2)⁻¹) *
            ENNReal.ofReal ((2 * w κ / ‖g‖) * (2 * R κ) ^ (2 - 1)) := by
        rw [Measure.prod_apply hE_meas]
        have hsec : ∀ x, π κ (Prod.mk x ⁻¹' E) ≤
            ENNReal.ofReal (c0 * (κ ^ 2)⁻¹) *
              ENNReal.ofReal ((2 * w κ / ‖g‖) * (2 * R κ) ^ (2 - 1)) := fun x ↦ by
          by_cases hx : ‖x - z‖ ≤ R κ
          · have heq : Prod.mk x ⁻¹' E = A x := by ext y; simp [E, A, hx]
            rw [heq]; exact hpiA x
          · have heq : Prod.mk x ⁻¹' E = ∅ := by ext y; simp [E, hx]
            rw [heq, measure_empty]; exact bot_le
        calc ∫⁻ x, π κ (Prod.mk x ⁻¹' E) ∂(π κ)
            ≤ ∫⁻ _, ENNReal.ofReal (c0 * (κ ^ 2)⁻¹) *
                ENNReal.ofReal ((2 * w κ / ‖g‖) * (2 * R κ) ^ (2 - 1)) ∂(π κ) :=
              lintegral_mono hsec
          _ = _ := by simp
      have hw_le : w κ ≤ (Real.sqrt 3 + 4 * M') * κ ^ ((3 : ℝ) / 2) := by
        have hsqrt : Real.sqrt (3 * κ ^ 3) = Real.sqrt 3 * κ ^ ((3 : ℝ) / 2) := by
          have h3 : 3 * κ ^ 3 = 3 * (κ ^ ((3 : ℝ) / 2)) ^ 2 := by
            rw [← Real.rpow_natCast (κ ^ ((3 : ℝ) / 2)) 2,
              ← Real.rpow_mul hκ.le, ← Real.rpow_natCast κ 3]
            norm_num
          rw [h3, Real.sqrt_mul (by norm_num), Real.sqrt_sq (Real.rpow_nonneg hκ.le _)]
        have hR2 : R κ ^ 2 = κ ^ ((8 : ℝ) / 5) := by
          dsimp only [R]
          rw [← Real.rpow_natCast (κ ^ ((4 : ℝ) / 5)) 2, ← Real.rpow_mul hκ.le]
          norm_num
        have hk85 : κ ^ ((8 : ℝ) / 5) ≤ κ ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_ge hκ hk1 (by norm_num)
        dsimp only [w]
        rw [hsqrt, hR2]
        nlinarith [mul_le_mul_of_nonneg_left hk85 (by positivity : (0 : ℝ) ≤ 4 * M')]
      have hreal_bd : (c0 * (κ ^ 2)⁻¹) * ((2 * w κ / ‖g‖) * (2 * R κ) ^ (2 - 1)) ≤
          C₁ * κ ^ p := by
        have hR1 : (2 * R κ) ^ (2 - 1) = 2 * κ ^ ((4 : ℝ) / 5) := by dsimp only [R]; norm_num
        rw [hR1]
        have hmul_pow : (κ ^ 2)⁻¹ * (κ ^ ((3 : ℝ) / 2) * κ ^ ((4 : ℝ) / 5)) = κ ^ p := by
          rw [← Real.rpow_add hκ, show (3 : ℝ) / 2 + (4 : ℝ) / 5 = (23 : ℝ) / 10 by norm_num,
            ← Real.rpow_natCast κ 2, ← Real.rpow_neg hκ.le, ← Real.rpow_add hκ]
          congr 1; dsimp only [p]; norm_num
        calc (c0 * (κ ^ 2)⁻¹) * ((2 * w κ / ‖g‖) * (2 * κ ^ ((4 : ℝ) / 5)))
            ≤ (c0 * (κ ^ 2)⁻¹) *
                ((2 * ((Real.sqrt 3 + 4 * M') * κ ^ ((3 : ℝ) / 2)) / ‖g‖) *
                  (2 * κ ^ ((4 : ℝ) / 5))) := by gcongr
          _ = C₁ * ((κ ^ 2)⁻¹ * (κ ^ ((3 : ℝ) / 2) * κ ^ ((4 : ℝ) / 5))) := by
              dsimp only [C₁]; ring
          _ = C₁ * κ ^ p := by rw [hmul_pow]
      have heq_set : {q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
          ‖q.1 - z‖ ≤ R κ ∧ ‖q.2 - z‖ ≤ R κ ∧ |⟪g, q.1 - q.2⟫_ℝ| ≤ w κ} = E := by
        ext q; simp [E, A]
      rw [heq_set]
      have hprod_ofReal : (π κ).prod (π κ) E ≤
          ENNReal.ofReal ((c0 * (κ ^ 2)⁻¹) * ((2 * w κ / ‖g‖) * (2 * R κ) ^ (2 - 1))) :=
        hprod_le.trans_eq (ENNReal.ofReal_mul (by positivity)).symm
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hprod_ofReal.trans
        (ENNReal.ofReal_le_ofReal hreal_bd))).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg hC₁ (Real.rpow_nonneg hκ.le p)))
    have htail_two : Tendsto (fun κ ↦ 2 * ((π κ) {x | R κ < ‖x - z‖}).toReal +
        ((π κ).prod (π κ) {p |
          ‖p.1 - z‖ ≤ R κ ∧ ‖p.2 - z‖ ≤ R κ ∧ |⟪g, p.1 - p.2⟫_ℝ| ≤ w κ}).toReal)
        (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul hR_tail).add hE_zero
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_ htail_two
    filter_upwards [Ioo_mem_nhdsGT hκ_max_pos] with κ ⟨hκ, hlt⟩
    have := hprob κ hκ
    have hRr0 := hκ_max_band κ hκ hlt.le
    have hsub_pair :
        {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
          3 * κ ^ (3 : ℕ) < f p.1 p.2 ^ 2}ᶜ ⊆
          {p | R κ < ‖p.1 - z‖} ∪ {p | R κ < ‖p.2 - z‖} ∪
            {p | ‖p.1 - z‖ ≤ R κ ∧ ‖p.2 - z‖ ≤ R κ ∧ |⟪g, p.1 - p.2⟫_ℝ| ≤ w κ} := by
      intro p hp
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hp
      by_cases hp1 : R κ < ‖p.1 - z‖
      · exact Or.inl (Or.inl hp1)
      · by_cases hp2 : R κ < ‖p.2 - z‖
        · exact Or.inl (Or.inr hp2)
        · right
          have hp1' : ‖p.1 - z‖ ≤ R κ := not_lt.mp hp1
          have hp2' : ‖p.2 - z‖ ≤ R κ := not_lt.mp hp2
          have hb1 : p.1 ∈ Metric.ball z r₀ := Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith)
          have hb2 : p.2 ∈ Metric.ball z r₀ := Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith)
          have herr := hlin p.1 hb1 p.2 hb2
          rw [localLinearModel_def] at herr
          have hsum_sq : (‖p.1 - z‖ + ‖p.2 - z‖) ^ 2 ≤ (2 * R κ) ^ 2 :=
            pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by linarith) 2
          have herr' : |f p.1 p.2 - ⟪g, p.1 - p.2⟫_ℝ| ≤ 4 * M' * R κ ^ 2 :=
            herr.trans ((mul_le_mul_of_nonneg_left hsum_sq hM').trans_eq (by ring))
          have hfabs : |f p.1 p.2| ≤ Real.sqrt (3 * κ ^ 3) :=
            (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt hp)
          have hinner_le : |⟪g, p.1 - p.2⟫_ℝ| ≤ w κ := by
            have htri : |⟪g, p.1 - p.2⟫_ℝ| ≤ |f p.1 p.2| + |f p.1 p.2 - ⟪g, p.1 - p.2⟫_ℝ| := by
              have hsub := abs_sub_abs_le_abs_sub (⟪g, p.1 - p.2⟫_ℝ) (f p.1 p.2)
              rw [abs_sub_comm] at hsub
              linarith
            exact htri.trans (add_le_add hfabs herr')
          exact ⟨hp1', hp2', hinner_le⟩
    have hfst : ((π κ).prod (π κ)) {p | R κ < ‖p.1 - z‖} = (π κ) {x | R κ < ‖x - z‖} := by
      have heq : {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) | R κ < ‖p.1 - z‖} =
          {x | R κ < ‖x - z‖} ×ˢ Set.univ := by ext p; simp
      rw [heq, Measure.prod_prod, measure_univ, mul_one]
    have hsnd : ((π κ).prod (π κ)) {p | R κ < ‖p.2 - z‖} = (π κ) {x | R κ < ‖x - z‖} := by
      have heq : {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) | R κ < ‖p.2 - z‖} =
          Set.univ ×ˢ {x | R κ < ‖x - z‖} := by ext p; simp
      rw [heq, Measure.prod_prod, measure_univ, one_mul]
    let E' : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
      {p | ‖p.1 - z‖ ≤ R κ ∧ ‖p.2 - z‖ ≤ R κ ∧ |⟪g, p.1 - p.2⟫_ℝ| ≤ w κ}
    have hub : ((π κ).prod (π κ)) {p | 3 * κ ^ (3 : ℕ) < f p.1 p.2 ^ 2}ᶜ ≤
        2 * (π κ) {x | R κ < ‖x - z‖} + ((π κ).prod (π κ)) E' := by
      calc ((π κ).prod (π κ)) {p | 3 * κ ^ (3 : ℕ) < f p.1 p.2 ^ 2}ᶜ
          ≤ ((π κ).prod (π κ)) ({p | R κ < ‖p.1 - z‖} ∪ {p | R κ < ‖p.2 - z‖} ∪ E') :=
              measure_mono hsub_pair
        _ ≤ ((π κ).prod (π κ)) ({p | R κ < ‖p.1 - z‖} ∪ {p | R κ < ‖p.2 - z‖}) +
              ((π κ).prod (π κ)) E' := measure_union_le _ _
        _ ≤ (((π κ).prod (π κ)) {p | R κ < ‖p.1 - z‖} +
              ((π κ).prod (π κ)) {p | R κ < ‖p.2 - z‖}) + ((π κ).prod (π κ)) E' :=
            add_le_add (measure_union_le _ _) le_rfl
        _ = 2 * (π κ) {x | R κ < ‖x - z‖} + ((π κ).prod (π κ)) E' := by
            rw [hfst, hsnd, two_mul]
    have hrt := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by simp) (measure_ne_top _ _),
        measure_ne_top _ _⟩) hub
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _))
      (measure_ne_top _ _), ENNReal.toReal_mul] at hrt
    simpa [E'] using hrt
  have h1 : Tendsto (fun κ : ℝ ↦ 1 -
      ((π κ).prod (π κ) {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
        3 * κ ^ (3 : ℕ) < f p.1 p.2 ^ 2}ᶜ).toReal) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  refine h1.congr' (eventually_mem_nhdsWithin.mono fun κ (hκ : 0 < κ) ↦ ?_)
  have := hprob κ hκ
  have hmeas_gt : MeasurableSet {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
      3 * κ ^ (3 : ℕ) < f p.1 p.2 ^ 2} :=
    measurableSet_lt measurable_const (hf_meas.pow_const 2)
  rw [measure_compl hmeas_gt (measure_ne_top _ _), measure_univ,
    ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one]
  ring

/-- Unconditional non-degenerate joint-hypothesis witness theorem for
`theorem2_almost_sure_transitivity` and `theorem3_almost_sure_transitivity`
(`main.tex:267-279, 294-300, 1114-1329`). -/
theorem theorem2_and_theorem3_nonvacuity :
    let G : SimpleGraph (Fin 3) := ⊤
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      randomFourierMode 1 1 (1 / 8) 0 1
    let z : EuclideanSpace ℝ (Fin 2) := 0
    let g := randomFourierModeGrad 1 1 (1 / 8) 0 1 z
    let Hxx := randomFourierModeHessXX 1 1 (1 / 8) 0 1 z
    let Hxy := randomFourierModeHessXY 1 1 (1 / 8) 0 1 z
    let π : ℝ → Measure (EuclideanSpace ℝ (Fin 2)) :=
      fun κ ↦ multivariateGaussian z ((κ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    let α : ℝ → ℝ := fun κ ↦ κ ^ (3 : ℕ)
    G ≠ ⊥ ∧ IsSkewSymmetric f ∧ Measurable (Function.uncurry f) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ x y, |f x y| ≤ B) ∧
      IsQuadraticallyApproximableAt f z g Hxx Hxy ∧ g ≠ 0 ∧
      HasTailConcentration π z ∧ HasQuadraticCovBound π ∧ ConcentratesAtRate π z id ∧
      DecaysSlowerThan α (fun κ ↦ κ ^ (4 : ℕ)) ∧
      Tendsto (fun κ ↦ ((π κ).prod (π κ) {p | 3 * α κ < f p.1 p.2 ^ 2}).toReal)
        (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun κ ↦ (Measure.pi (fun _ : Fin 3 ↦ π κ) {X | IsTransitiveNetwork G X f}).toReal)
        (𝓝[>] 0) (𝓝 1) := by
  intro G f z g Hxx Hxy π α
  have hG : G ≠ ⊥ := SimpleGraph.ne_bot_iff_exists_adj.mpr ⟨0, 1, by decide⟩
  have hf_skew : IsSkewSymmetric f := randomFourierMode_isSkewSymmetric 1 1 (1 / 8) 0 1
  have hf_meas : Measurable (Function.uncurry f) :=
    (randomFourierMode_continuous 1 1 (1 / 8) 0 1).measurable
  have hB : ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, |f x y| ≤ B :=
    ⟨2, by norm_num, fun x y ↦ (randomFourierMode_abs_le 1 1 (1 / 8) 0 1 x y).trans (by norm_num)⟩
  have hf_quad : IsQuadraticallyApproximableAt f z g Hxx Hxy :=
    randomFourierMode_isQuadraticallyApproximableAt 1 1 (1 / 8) 0 1 z
  have harg : 2 * Real.pi * (1 : ℕ) * ((0 : ℝ) - 1 / 8) = -(Real.pi / 4) := by ring
  have hg_ne : g ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp only [g, randomFourierModeGrad_apply, z, PiLp.zero_apply, ↓reduceIte, zero_ne_one,
      add_zero, harg, Real.cos_neg, Real.cos_pi_div_four] at hval
    exact Real.pi_ne_zero (by
      nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)])
  have hconc := gaussianIsotropic_hasTailConcentration z
  have hcov := gaussianIsotropic_hasQuadraticCovBound z
  have hconc_rate := gaussianIsotropic_concentratesAtRate z
  have hα : DecaysSlowerThan α (fun κ ↦ κ ^ (4 : ℕ)) := decaysSlowerThan_pow3_pow4_witness
  have hpair := randomFourierMode_pair_gt_tendsto_one
  have hthm3 := theorem3_almost_sure_transitivity G hf_skew hf_meas hB hf_quad hg_ne hconc hcov
    hconc_rate
  exact ⟨hG, hf_skew, hf_meas, hB, hf_quad, hg_ne, hconc, hcov, hconc_rate, hα, hpair, hthm3⟩

private lemma randomFourierMode_ae_grad_nonzero :
    ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      randomFourierModeGrad 1 1 (1 / 8) 0 1 z ≠ 0 := by
  rw [ae_iff]
  simp only [ne_eq, not_not]
  let S : Set ℝ := {x : ℝ | Real.cos (2 * Real.pi * (x - 1 / 8)) = 0}
  have hsub : {z : EuclideanSpace ℝ (Fin 2) | randomFourierModeGrad 1 1 (1 / 8) 0 1 z = 0} ⊆
      {z : EuclideanSpace ℝ (Fin 2) | z 0 ∈ S} ∪
        {z : EuclideanSpace ℝ (Fin 2) | z 1 ∈ S} := by
    intro z hz
    have hz0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hz
    simp only [randomFourierModeGrad_apply, PiLp.zero_apply, ↓reduceIte, zero_ne_one, add_zero,
      Nat.cast_one, mul_one] at hz0
    have h1 : (1 : ℝ) / 1 ^ 2 = 1 := by norm_num
    rw [h1, one_mul] at hz0
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
    rcases mul_eq_zero.mp hz0 with hpi | hcos1
    · exact absurd hpi h2pi
    · rcases mul_eq_zero.mp hcos1 with hcos0 | hcos1'
      · exact Or.inl hcos0
      · exact Or.inr hcos1'
  have h1d : (volume : Measure ℝ) S = 0 := by
    have hpre1 : S = (fun x : ℝ ↦ 2 * Real.pi * (x - 1 / 8)) ⁻¹' {y : ℝ | Real.cos y = 0} := by
      ext x; simp [S]
    have hcos0 : (volume : Measure ℝ) {y : ℝ | Real.cos y = 0} = 0 := by
      have hcos_eq : {y : ℝ | Real.cos y = 0} =
          ⋃ k : ℤ, {(2 * (k : ℝ) + 1) * Real.pi / 2} := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_singleton_iff,
          Real.cos_eq_zero_iff]
      rw [hcos_eq]
      exact measure_iUnion_null fun k ↦ measure_singleton _
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
    have hmap : Measure.map (fun x : ℝ ↦ 2 * Real.pi * (x - 1 / 8))
        (volume : Measure ℝ) =
        (ENNReal.ofReal |(2 * Real.pi)⁻¹|) • (volume : Measure ℝ) := by
      have hsub_mp : MeasurePreserving (fun x : ℝ ↦ x - 1 / 8)
          (volume : Measure ℝ) (volume : Measure ℝ) := by
        simpa [sub_eq_add_neg] using measurePreserving_add_right
          (volume : Measure ℝ) (-(1 / 8 : ℝ))
      have hmul_map : Measure.map (fun y : ℝ ↦ (2 * Real.pi) * y)
          (volume : Measure ℝ) =
          (ENNReal.ofReal |(2 * Real.pi)⁻¹|) • (volume : Measure ℝ) :=
        Real.map_volume_mul_left h2pi
      have hcomp : (fun x : ℝ ↦ 2 * Real.pi * (x - 1 / 8)) =
          (fun y : ℝ ↦ (2 * Real.pi) * y) ∘ (fun x : ℝ ↦ x - 1 / 8) := rfl
      rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hsub_mp.map_eq, hmul_map]
    have hmeas_cos : MeasurableSet {y : ℝ | Real.cos y = 0} :=
      (isClosed_singleton.preimage Real.continuous_cos).measurableSet
    have happ := congrArg (fun μ : Measure ℝ ↦ μ {y : ℝ | Real.cos y = 0}) hmap
    rw [Measure.map_apply (by fun_prop) hmeas_cos, smul_apply, smul_eq_mul, hcos0,
      mul_zero] at happ
    simpa [hpre1] using happ
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow)
  have hmp : MeasurePreserving e volume ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have hS_meas : MeasurableSet S :=
    (isClosed_singleton.preimage (by fun_prop : Continuous fun x : ℝ ↦
      Real.cos (2 * Real.pi * (x - 1 / 8)))).measurableSet
  have hnull0 : volume {z : EuclideanSpace ℝ (Fin 2) | z 0 ∈ S} = 0 := by
    have hpre : {z : EuclideanSpace ℝ (Fin 2) | z 0 ∈ S} = e ⁻¹' (S ×ˢ Set.univ) := by
      ext z; simp [e]
    rw [hpre, hmp.measure_preimage (hS_meas.prod MeasurableSet.univ).nullMeasurableSet,
      Measure.prod_prod, h1d, zero_mul]
  have hnull1 : volume {z : EuclideanSpace ℝ (Fin 2) | z 1 ∈ S} = 0 := by
    have hpre : {z : EuclideanSpace ℝ (Fin 2) | z 1 ∈ S} = e ⁻¹' (Set.univ ×ˢ S) := by
      ext z; simp [e]
    rw [hpre, hmp.measure_preimage (MeasurableSet.univ.prod hS_meas).nullMeasurableSet,
      Measure.prod_prod, h1d, mul_zero]
  exact measure_mono_null hsub (measure_union_null hnull0 hnull1)

/-- Unconditional non-degenerate joint-hypothesis witness theorem for
`supp_corollary3_1_of_ae_grad_nonzero` (`main.tex:1333-1337`). -/
theorem supp_corollary3_1_nonvacuity :
    let G : SimpleGraph (Fin 3) := ⊤
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      randomFourierMode 1 1 (1 / 8) 0 1
    let g := randomFourierModeGrad (T := 2) 1 1 (1 / 8) 0 1
    let Hxx := randomFourierModeHessXX (T := 2) 1 1 (1 / 8) 0 1
    let Hxy := randomFourierModeHessXY (T := 2) 1 1 (1 / 8) 0 1
    let π : EuclideanSpace ℝ (Fin 2) → ℝ → Measure (EuclideanSpace ℝ (Fin 2)) :=
      fun z κ ↦ multivariateGaussian z ((κ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    G ≠ ⊥ ∧ IsSkewSymmetric f ∧ Measurable (Function.uncurry f) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ x y, |f x y| ≤ B) ∧
      (∀ z, IsQuadraticallyApproximableAt f z (g z) (Hxx z) (Hxy z)) ∧
      (∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))), g z ≠ 0) ∧
      (∀ z, HasTailConcentration (π z) z) ∧
      (∀ z, HasQuadraticCovBound (π z)) ∧
      (∀ z, ConcentratesAtRate (π z) z id) ∧
      (∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
        Tendsto (fun κ ↦ (Measure.pi (fun _ : Fin 3 ↦ π z κ)
          {X | IsTransitiveNetwork G X f}).toReal) (𝓝[>] 0) (𝓝 1)) := by
  intro G f g Hxx Hxy π
  have hG : G ≠ ⊥ := SimpleGraph.ne_bot_iff_exists_adj.mpr ⟨0, 1, by decide⟩
  have hf_skew : IsSkewSymmetric f := randomFourierMode_isSkewSymmetric 1 1 (1 / 8) 0 1
  have hf_meas : Measurable (Function.uncurry f) :=
    (randomFourierMode_continuous 1 1 (1 / 8) 0 1).measurable
  have hB : ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, |f x y| ≤ B :=
    ⟨2, by norm_num, fun x y ↦ (randomFourierMode_abs_le 1 1 (1 / 8) 0 1 x y).trans (by norm_num)⟩
  have hf_quad : ∀ z, IsQuadraticallyApproximableAt f z (g z) (Hxx z) (Hxy z) :=
    randomFourierMode_isQuadraticallyApproximableAt 1 1 (1 / 8) 0 1
  have hg_ae : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))), g z ≠ 0 :=
    randomFourierMode_ae_grad_nonzero
  have hconc : ∀ z, HasTailConcentration (π z) z := gaussianIsotropic_hasTailConcentration
  have hcov : ∀ z, HasQuadraticCovBound (π z) := gaussianIsotropic_hasQuadraticCovBound
  have hconc_rate : ∀ z, ConcentratesAtRate (π z) z id := gaussianIsotropic_concentratesAtRate
  have hcor := supp_corollary3_1_of_ae_grad_nonzero G hf_skew hf_meas hB g Hxx Hxy hf_quad hg_ae
    π hconc hcov hconc_rate
  exact ⟨hG, hf_skew, hf_meas, hB, hf_quad, hg_ae, hconc, hcov, hconc_rate, hcor⟩

end MoreWitnesses

end Papers.arxiv_2402_06005
