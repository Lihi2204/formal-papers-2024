module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gayoung An, Jin Woo Jang, Donghyun Lee,
   "Quantitative pointwise estimates of the cooling process for inelastic Boltzmann equation",
   arXiv:2406.15077v2, https://arxiv.org/abs/2406.15077, DOI:
   https://doi.org/10.1007/s10955-025-03494-x. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2406.15077/README.md.
-/

public import Papers.arxiv_2406_15077.EntropyRegularization

import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Shifted Entropy Identity on Collision Space

Derives the exact regularized shifted-entropy identity on `[0, t] × ℝ³ × ℝ³ × S²` (`ε > 0`) for
any `IsInelasticBoltzmannSolution` with finite initial entropy (`arXiv:2406.15077v2`, Section 2,
Lemma 2.2 `\label{entropy_lemma}`), using the mild equation, `shifted_entropy_ftc`,
`integral_inelasticCollisionOp_self_mul_of_integrable`, and the `coll_log_integrable` regularity
hypothesis.

## Formalization notes

None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2406_15077

open KineticTransport MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

local notation "R3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => UnitSphere 3
local notation "μS" => sphereMeasure 3
local notation "postV" => inelasticPostVel
local notation "postVStar" => inelasticPostVelStar
local notation "gainLI" => inelasticGainLIntegral
local notation "gainOp" => inelasticGainOp
local notation "lossF" => inelasticLossFreq
local notation "collOp" => inelasticCollisionOp
local notation "ofR" => ENNReal.ofReal
local notation "T3" => (R3 × R3) × S2
local notation "Q4" => ℝ × ((R3 × R3) × S2)
local notation "μ3" => Measure.prod (Measure.prod (volume : Measure R3) (volume : Measure R3)) μS
local notation "μQ(" t₁ ", " t₂ ")" => Measure.prod (Measure.restrict volume (Icc t₁ t₂)) μ3
local notation "qV1(" q ")" => Prod.fst (Prod.fst (Prod.snd q))
local notation "qV2(" q ")" => Prod.snd (Prod.fst (Prod.snd q))
local notation "qN(" q ")" => Subtype.val (Prod.snd (Prod.snd q))
local notation "wQ(" f ", " q ")" =>
  |⟪qV1(q) - qV2(q), qN(q)⟫_ℝ| * f (Prod.fst q) qV1(q) * f (Prod.fst q) qV2(q)

private lemma sfinite_μ3_id : SFinite μ3 :=
  have : SFinite μS := inferInstance
  have : SFinite (Measure.prod (volume : Measure R3) (volume : Measure R3)) := inferInstance
  inferInstance

private lemma norm_postV_le_add {α : ℝ} (hα0 : 0 < α) (v vStar : R3) (n : S2) :
    ‖postV α v vStar n.1‖ ≤ (1 + restitutionBeta α) * (‖v‖ + ‖vStar‖) := by
  have hn : ‖n.1‖ = 1 := mem_sphere_zero_iff_norm.mp n.2
  have hβ_pos : 0 < restitutionBeta α := by linarith [half_lt_restitutionBeta hα0]
  have htr := (norm_sub_le v ((restitutionBeta α * ⟪v - vStar, n.1⟫_ℝ) • n.1)).trans
    (by rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hβ_pos])
  rw [← inelasticPostVel_def] at htr
  have hk : |⟪v - vStar, n.1⟫_ℝ| ≤ ‖v‖ + ‖vStar‖ :=
    ((abs_real_inner_le_norm (v - vStar) n.1).trans_eq (by rw [hn, mul_one])).trans
      (norm_sub_le v vStar)
  nlinarith [norm_nonneg v, norm_nonneg vStar]

private lemma integrable_shifted_entropy_init {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {f₀ : R3 → ℝ} (h₀ : IsNormalizedInitialDatum f₀)
    (hH₀ : Integrable (fun v ↦ f₀ v * Real.log (f₀ v)) volume) :
    Integrable (fun v ↦ (f₀ v + ε * entropyShiftWeight v) *
        Real.log (f₀ v + ε * entropyShiftWeight v) - f₀ v -
      (ε * entropyShiftWeight v) * Real.log (ε * entropyShiftWeight v)) volume := by
  let entM := entropyShiftWeight
  obtain ⟨hM_meas, hM_pos, hM_le1, hM_int, _, hM_log, hM_int_log⟩ := entropyShiftWeight_props
  have hmeas : Measurable fun v ↦ (f₀ v + ε * entM v) * Real.log (f₀ v + ε * entM v) - f₀ v -
      (ε * entM v) * Real.log (ε * entM v) :=
    (((h₀.measurable.add (hM_meas.const_mul ε)).mul (Real.measurable_log.comp
      (h₀.measurable.add (hM_meas.const_mul ε)))).sub h₀.measurable).sub
      ((hM_meas.const_mul ε).mul (Real.measurable_log.comp (hM_meas.const_mul ε)))
  have hmaj : Integrable (fun v ↦ |f₀ v * Real.log (f₀ v) - f₀ v| +
      (2 * entM v + f₀ v + entM v * (-Real.log (entM v)))) volume :=
    (hH₀.sub h₀.integrable).abs.add (((hM_int.const_mul 2).add h₀.integrable).add hM_int_log)
  refine hmaj.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
  have hsc := shifted_sub_mul_log_le (h₀.nonneg v) (mul_pos hε0 (hM_pos v))
    ((mul_le_of_le_one_left (hM_pos v).le hε1).trans (hM_le1 v))
  have hbd1 : (ε * entM v) * (1 + f₀ v - Real.log (ε * entM v)) ≤
      2 * entM v + f₀ v + entM v * (-Real.log (entM v)) := by
    rw [Real.log_mul hε0.ne' (hM_pos v).ne']
    have hlogε1 := mul_neg_log_le_one hε0
    have h_inner : (ε * entM v) * (1 + f₀ v - (Real.log ε + Real.log (entM v))) =
        entM v * (ε + ε * (-Real.log ε)) + ε * entM v * f₀ v +
          entM v * (ε * (-Real.log (entM v))) := by ring
    have ha : ε + ε * (-Real.log ε) ≤ 2 := by linarith
    have hb : entM v * (ε + ε * (-Real.log ε)) ≤ entM v * 2 :=
      mul_le_mul_of_nonneg_left ha (hM_pos v).le
    have hc : ε * entM v * f₀ v ≤ 1 * 1 * f₀ v :=
      mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (hM_pos v).le hε1).trans
        ((hM_le1 v).trans_eq (mul_one 1).symm)) (h₀.nonneg v)
    have hd : entM v * (ε * (-Real.log (entM v))) ≤ entM v * (1 * (-Real.log (entM v))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hε1 (hM_log v).1) (hM_pos v).le
    linarith
  rw [Real.norm_eq_abs]
  have hsub := abs_sub_le ((f₀ v + ε * entM v) * Real.log (f₀ v + ε * entM v) - f₀ v -
    (ε * entM v) * Real.log (ε * entM v)) (f₀ v * Real.log (f₀ v) - f₀ v) 0
  rw [sub_zero, sub_zero, abs_of_nonneg hsc.1] at hsub
  exact (hsub.trans (add_le_add (hsc.2.trans hbd1) le_rfl)).trans_eq (add_comm _ _)

private lemma shifted_log_abs_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {g : R3 → ℝ}
    (hg_nn : ∀ v, 0 ≤ g v) (v : R3) :
    |Real.log (g v + ε * entropyShiftWeight v)| ≤
      Real.log (1 + g v) + (-Real.log ε + 6 * ‖v‖) := by
  obtain ⟨_, hM_pos, hM_le1, _, _, hM_log, _⟩ := entropyShiftWeight_props
  have hfv := hg_nn v; have hmv := hM_pos v; have hmv1 := hM_le1 v
  have h_low : -(-Real.log ε + 6 * ‖v‖) ≤ Real.log (g v + ε * entropyShiftWeight v) := by
    have h1 : Real.log (ε * entropyShiftWeight v) ≤ Real.log (g v + ε * entropyShiftWeight v) :=
      Real.log_le_log (mul_pos hε0 hmv) (by linarith)
    rw [Real.log_mul hε0.ne' hmv.ne'] at h1
    linarith [(hM_log v).2]
  have h_hi : Real.log (g v + ε * entropyShiftWeight v) ≤ Real.log (1 + g v) :=
    Real.log_le_log (by positivity) (by nlinarith [hmv1])
  exact abs_le.mpr ⟨by linarith [Real.log_nonneg (by linarith : 1 ≤ 1 + g v)],
    h_hi.trans (le_add_of_nonneg_right (by linarith [Real.log_nonpos hε0.le hε1, norm_nonneg v]))⟩

private lemma integrable_coll_shifted_prod {α t ε : ℝ} (hα0 : 0 < α) (ht : 0 ≤ t)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ}
    (h : IsInelasticBoltzmannSolution α f₀ f)
    (hH₀ : Integrable (fun v ↦ f₀ v * Real.log (f₀ v)) volume) :
    let φ : ℝ → R3 → ℝ := fun s v ↦ Real.log (f s v + ε * entropyShiftWeight v)
    Integrable (fun p : ℝ × R3 ↦ gainOp α (f p.1) (f p.1) p.2 * Real.log (1 + f p.1 p.2))
      ((volume.restrict (Icc 0 t)).prod volume) ∧
    Integrable (fun p : ℝ × R3 ↦ lossF (f p.1) p.2 * f p.1 p.2 * φ p.1 p.2)
      ((volume.restrict (Icc 0 t)).prod volume) ∧
    Integrable (fun p : ℝ × R3 ↦ collOp α (f p.1) (f p.1) p.2 * φ p.1 p.2)
      ((volume.restrict (Icc 0 t)).prod volume) := by
  intro φ
  obtain ⟨hM_meas, _, _, _, _, _, _⟩ := entropyShiftWeight_props
  let μT : Measure ℝ := volume.restrict (Icc 0 t)
  have hfinT : volume (Icc (0 : ℝ) t) < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hae_mem : ∀ᵐ p : ℝ × R3 ∂(μT.prod volume), p.1 ∈ Icc 0 t := by
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_fst)]
    exact (ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ Eventually.of_forall fun _ ↦ hs
  obtain ⟨Mf, hMf_nn, hf_L12⟩ := h.bdd_L1_2 t ht
  have hφ_meas : Measurable (Function.uncurry φ) := Real.measurable_log.comp
    (h.measurable.add (measurable_const.mul (hM_meas.comp measurable_snd)))
  have hlog_coll := h.coll_log_integrable hH₀ t ht
  have hGain_log_int : Integrable (fun p : ℝ × R3 ↦ gainOp α (f p.1) (f p.1) p.2 *
      Real.log (1 + f p.1 p.2)) (μT.prod volume) :=
    hlog_coll.mono' (((measurable_uncurry_inelasticGainOp α h.measurable).mul
      (Real.measurable_log.comp (measurable_const.add h.measurable))).aestronglyMeasurable)
      (hae_mem.mono fun p hp ↦ by
        have hgnn := inelasticGainOp_nonneg α (h.nonneg p.1 hp.1) (h.nonneg p.1 hp.1) p.2
        have hlnn : 0 ≤ Real.log (1 + f p.1 p.2) :=
          Real.log_nonneg (by linarith [h.nonneg p.1 hp.1 p.2])
        have hloss_nn := mul_nonneg (inelasticLossFreq_nonneg (h.nonneg p.1 hp.1) p.2)
          (h.nonneg p.1 hp.1 p.2)
        rw [Real.norm_of_nonneg (mul_nonneg hgnn hlnn)]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hloss_nn) hlnn)
  have hLoss_log_int : Integrable (fun p : ℝ × R3 ↦ lossF (f p.1) p.2 * f p.1 p.2 *
      Real.log (1 + f p.1 p.2)) (μT.prod volume) :=
    hlog_coll.mono' ((((measurable_uncurry_inelasticLossFreq h.measurable).mul h.measurable).mul
      (Real.measurable_log.comp (measurable_const.add h.measurable))).aestronglyMeasurable)
      (hae_mem.mono fun p hp ↦ by
        have hgnn := inelasticGainOp_nonneg α (h.nonneg p.1 hp.1) (h.nonneg p.1 hp.1) p.2
        have hlnn : 0 ≤ Real.log (1 + f p.1 p.2) :=
          Real.log_nonneg (by linarith [h.nonneg p.1 hp.1 p.2])
        have hloss_nn := mul_nonneg (inelasticLossFreq_nonneg (h.nonneg p.1 hp.1) p.2)
          (h.nonneg p.1 hp.1 p.2)
        rw [Real.norm_of_nonneg (mul_nonneg hloss_nn hlnn)]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hgnn) hlnn)
  have hf12_prod_int : Integrable (fun p : ℝ × R3 ↦ f p.1 p.2 * (1 + ‖p.2‖ ^ 2))
      (μT.prod volume) := by
    have hm : Measurable fun p : ℝ × R3 ↦ f p.1 p.2 * (1 + ‖p.2‖ ^ 2) :=
      h.measurable.mul (by fun_prop)
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    change (∫⁻ p, ‖f p.1 p.2 * (1 + ‖p.2‖ ^ 2)‖ₑ ∂(μT.prod volume)) < ⊤
    rw [lintegral_prod _ hm.eNorm.aemeasurable]
    refine (setLIntegral_mono_ae' (g := fun _ : ℝ ↦ ofR Mf) measurableSet_Icc
      (ae_of_all _ fun s hs ↦ ?_)).trans_lt ?_
    · have hnorm_eq : (∫⁻ v : R3, ‖f s v * (1 + ‖v‖ ^ 2)‖ₑ ∂volume) =
          ∫⁻ v : R3, ofR (f s v * (1 + ‖v‖ ^ 2)) ∂volume := lintegral_congr fun v ↦ by
        rw [Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg (mul_nonneg (h.nonneg s hs.1 v) (by positivity))]
      dsimp only; rw [hnorm_eq, ← ofReal_integral_eq_lintegral_ofReal (hf_L12 s hs).1
        (ae_of_all _ fun v ↦ mul_nonneg (h.nonneg s hs.1 v) (by positivity))]
      exact ENNReal.ofReal_le_ofReal (hf_L12 s hs).2
    · rw [setLIntegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfinT
  let C_lin : ℝ := max (-Real.log ε) 6
  have hC_lin : 0 ≤ C_lin := le_max_of_le_right (by norm_num)
  have hloss_lin_le (s : ℝ) (hs : s ∈ Icc 0 t) (v : R3) :
      lossF (f s) v * f s v * (-Real.log ε + 6 * ‖v‖) ≤
        2 * Real.pi * Mf * C_lin * (f s v * (1 + ‖v‖ ^ 2)) := by
    have hL_le : lossF (f s) v ≤ Real.pi * Mf * (1 + ‖v‖) := by
      rw [inelasticLossFreq_def, mul_assoc Real.pi]
      refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
      have hint_w : Integrable (fun w ↦ ‖v - w‖ * f s w) volume :=
        ((hf_L12 s hs).1.const_mul (1 + ‖v‖)).mono' (((continuous_const.sub
          continuous_id).norm.measurable.mul (h.measurable_time_slice s)).aestronglyMeasurable)
          (ae_of_all _ fun w ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (h.nonneg s hs.1 w))]
            have hw : ‖v - w‖ ≤ (1 + ‖v‖) * (1 + ‖w‖ ^ 2) := (norm_sub_le v w).trans (by
              nlinarith [sq_nonneg (‖w‖ - 1 / 2), norm_nonneg v, sq_nonneg ‖w‖])
            exact (mul_le_mul_of_nonneg_right hw (h.nonneg s hs.1 w)).trans_eq (by ring))
      refine (integral_mono hint_w ((hf_L12 s hs).1.const_mul (1 + ‖v‖)) fun w ↦ by
        have hw : ‖v - w‖ ≤ (1 + ‖v‖) * (1 + ‖w‖ ^ 2) := (norm_sub_le v w).trans (by
          nlinarith [sq_nonneg (‖w‖ - 1 / 2), norm_nonneg v, sq_nonneg ‖w‖])
        exact (mul_le_mul_of_nonneg_right hw (h.nonneg s hs.1 w)).trans_eq (by ring)).trans ?_
      rw [integral_const_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hf_L12 s hs).2 (by positivity)
    have hlogε_nn : 0 ≤ -Real.log ε := neg_nonneg.mpr (Real.log_nonpos hε0.le hε1)
    have h1 : -Real.log ε + 6 * ‖v‖ ≤ C_lin * (1 + ‖v‖) := by
      dsimp only [C_lin]
      nlinarith [le_max_left (-Real.log ε) 6, le_max_right (-Real.log ε) 6, norm_nonneg v]
    have h2 : (1 + ‖v‖) ^ 2 ≤ 2 * (1 + ‖v‖ ^ 2) := by nlinarith [sq_nonneg (‖v‖ - 1)]
    have hmul1 : lossF (f s) v * f s v ≤ Real.pi * Mf * (1 + ‖v‖) * f s v :=
      mul_le_mul_of_nonneg_right hL_le (h.nonneg s hs.1 v)
    have hmul2 := mul_le_mul hmul1 h1 (by positivity)
      (mul_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le hMf_nn) (by positivity))
        (h.nonneg s hs.1 v))
    calc lossF (f s) v * f s v * (-Real.log ε + 6 * ‖v‖)
        ≤ Real.pi * Mf * (1 + ‖v‖) * f s v * (C_lin * (1 + ‖v‖)) := hmul2
      _ = Real.pi * Mf * C_lin * f s v * (1 + ‖v‖) ^ 2 := by ring
      _ ≤ Real.pi * Mf * C_lin * f s v * (2 * (1 + ‖v‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le hMf_nn)
            hC_lin) (h.nonneg s hs.1 v))
      _ = 2 * Real.pi * Mf * C_lin * (f s v * (1 + ‖v‖ ^ 2)) := by ring
  have hLoss_φ_int : Integrable (fun p : ℝ × R3 ↦ lossF (f p.1) p.2 * f p.1 p.2 * φ p.1 p.2)
      (μT.prod volume) := by
    have hm : Measurable fun p : ℝ × R3 ↦ lossF (f p.1) p.2 * f p.1 p.2 * φ p.1 p.2 :=
      ((measurable_uncurry_inelasticLossFreq h.measurable).mul h.measurable).mul hφ_meas
    refine (hLoss_log_int.add (hf12_prod_int.const_mul (2 * Real.pi * Mf * C_lin))).mono'
      hm.aestronglyMeasurable (hae_mem.mono fun p hp ↦ ?_)
    have hlnn :=
      mul_nonneg (inelasticLossFreq_nonneg (h.nonneg p.1 hp.1) p.2) (h.nonneg p.1 hp.1 p.2)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hlnn]
    exact (mul_le_mul_of_nonneg_left (shifted_log_abs_le hε0 hε1 (h.nonneg p.1 hp.1) p.2)
      hlnn).trans (by rw [mul_add]; exact add_le_add le_rfl (hloss_lin_le p.1 hp p.2))
  have hGain_lin_int : Integrable (fun p : ℝ × R3 ↦ gainOp α (f p.1) (f p.1) p.2 *
      (-Real.log ε + 6 * ‖p.2‖)) (μT.prod volume) := by
    have hm : Measurable fun p : ℝ × R3 ↦ gainOp α (f p.1) (f p.1) p.2 *
        (-Real.log ε + 6 * ‖p.2‖) :=
      (measurable_uncurry_inelasticGainOp α h.measurable).mul (by fun_prop)
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    change (∫⁻ p, ‖gainOp α (f p.1) (f p.1) p.2 * (-Real.log ε + 6 * ‖p.2‖)‖ₑ ∂(μT.prod volume)) < ⊤
    rw [lintegral_prod _ hm.eNorm.aemeasurable]
    have hsl (s : ℝ) (hs : s ∈ Icc 0 t) : (∫⁻ v₁ : R3, ‖gainOp α (f s) (f s) v₁ *
        (-Real.log ε + 6 * ‖v₁‖)‖ₑ ∂volume) ≤
        ofR (C_lin * (4 * (1 + restitutionBeta α) * Real.pi * Mf ^ 2)) := by
      have hlogε_nn : 0 ≤ -Real.log ε := neg_nonneg.mpr (Real.log_nonpos hε0.le hε1)
      have h1 : (∫⁻ v₁, ‖gainOp α (f s) (f s) v₁ * (-Real.log ε + 6 * ‖v₁‖)‖ₑ ∂volume) ≤
          ofR C_lin * ∫⁻ v₁, ofR (gainOp α (f s) (f s) v₁ * (1 + ‖v₁‖)) ∂volume := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun v₁ ↦ ?_
        have hgnn := inelasticGainOp_nonneg α (h.nonneg s hs.1) (h.nonneg s hs.1) v₁
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg hgnn (by positivity)),
          ← ENNReal.ofReal_mul hC_lin]
        refine ENNReal.ofReal_le_ofReal ?_
        have hlin : -Real.log ε + 6 * ‖v₁‖ ≤ C_lin * (1 + ‖v₁‖) := by
          dsimp only [C_lin]
          nlinarith [le_max_left (-Real.log ε) 6, le_max_right (-Real.log ε) 6, norm_nonneg v₁]
        exact (mul_le_mul_of_nonneg_left hlin hgnn).trans_eq (by ring)
      refine h1.trans ((mul_le_mul_of_nonneg_left (l12_gainOp_bound_and_ae_eq hα0
        (h.measurable_time_slice s) (h.nonneg s hs.1) (hf_L12 s hs).1 (hf_L12 s hs).2).2
          (by positivity : (0 : ℝ≥0∞) ≤ _)).trans_eq (ENNReal.ofReal_mul hC_lin).symm)
    refine (setLIntegral_mono_ae' measurableSet_Icc (ae_of_all _ hsl)).trans_lt ?_
    rw [setLIntegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfinT
  have hGain_φ_int : Integrable (fun p : ℝ × R3 ↦ gainOp α (f p.1) (f p.1) p.2 * φ p.1 p.2)
      (μT.prod volume) := by
    have hm : Measurable fun p : ℝ × R3 ↦ gainOp α (f p.1) (f p.1) p.2 * φ p.1 p.2 :=
      (measurable_uncurry_inelasticGainOp α h.measurable).mul hφ_meas
    refine (hGain_log_int.add hGain_lin_int).mono' hm.aestronglyMeasurable
      (hae_mem.mono fun p hp ↦ ?_)
    have hgnn := inelasticGainOp_nonneg α (h.nonneg p.1 hp.1) (h.nonneg p.1 hp.1) p.2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hgnn]
    exact (mul_le_mul_of_nonneg_left (shifted_log_abs_le hε0 hε1 (h.nonneg p.1 hp.1) p.2)
      hgnn).trans (by rw [mul_add]; rfl)
  exact ⟨hGain_log_int, hLoss_φ_int, (hGain_φ_int.sub hLoss_φ_int).congr (ae_of_all _ fun p ↦ by
    dsimp only [Pi.sub_apply]; rw [inelasticCollisionOp_def]; ring)⟩

private lemma integrable_q4_loss_shifted {α t ε : ℝ} (ht : 0 ≤ t)
    {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ} (h : IsInelasticBoltzmannSolution α f₀ f)
    (hLoss_φ_int : Integrable (fun p : ℝ × R3 ↦ lossF (f p.1) p.2 * f p.1 p.2 *
      Real.log (f p.1 p.2 + ε * entropyShiftWeight p.2))
        ((volume.restrict (Icc 0 t)).prod volume)) :
    Integrable (fun q : Q4 ↦ wQ(f, q) * Real.log (f q.1 qV1(q) + ε * entropyShiftWeight qV1(q)))
      μQ(0, t) := by
  have := sfinite_μ3_id
  obtain ⟨hM_meas, _, _, _, _, _, _⟩ := entropyShiftWeight_props
  let μT : Measure ℝ := volume.restrict (Icc 0 t)
  have hfinT : volume (Icc (0 : ℝ) t) < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hae_mem : ∀ᵐ p : ℝ × R3 ∂(μT.prod volume), p.1 ∈ Icc 0 t := by
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_fst)]
    exact (ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ Eventually.of_forall fun _ ↦ hs
  obtain ⟨_, _, hf_L12⟩ := h.bdd_L1_2 t ht
  let φ : ℝ → R3 → ℝ := fun s v ↦ Real.log (f s v + ε * entropyShiftWeight v)
  have hφ_meas : Measurable (Function.uncurry φ) := Real.measurable_log.comp
    (h.measurable.add (measurable_const.mul (hM_meas.comp measurable_snd)))
  have hm : Measurable fun q : Q4 ↦ wQ(f, q) * φ q.1 qV1(q) :=
    (measurable_q4_weights h.measurable (α := α)).1.mul (hφ_meas.comp (by fun_prop :
      Continuous fun q : Q4 ↦ (q.1, qV1(q))).measurable)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  change (∫⁻ q, ‖wQ(f, q) * φ q.1 qV1(q)‖ₑ ∂μQ(0, t)) < ⊤
  rw [lintegral_prod _ hm.eNorm.aemeasurable]
  have hslice (s : ℝ) (hs : s ∈ Icc 0 t) : (∫⁻ r : T3, ‖|⟪r.1.1 - r.1.2, r.2.1⟫_ℝ| *
      f s r.1.1 * f s r.1.2 * φ s r.1.1‖ₑ ∂μ3) =
      ofR 2 * ∫⁻ v : R3, ofR (lossF (f s) v * f s v * |φ s v|) ∂volume := by
    have hm_r : Measurable fun r : T3 ↦ ‖|⟪r.1.1 - r.1.2, r.2.1⟫_ℝ| * f s r.1.1 * f s r.1.2 *
        φ s r.1.1‖ₑ := (hm.comp (by fun_prop : Continuous fun r : T3 ↦ (s, r)).measurable).eNorm
    rw [lintegral_prod_symm _ hm_r.aemeasurable, lintegral_lintegral_swap
      (f := fun (n : S2) (p : R3 × R3) ↦ ‖|⟪p.1 - p.2, n.1⟫_ℝ| * f s p.1 * f s p.2 *
        φ s p.1‖ₑ) ((hm_r.comp (by fun_prop : Continuous fun x : S2 × (R3 × R3) ↦
          (x.2, x.1)).measurable).aemeasurable)]
    have hpair (p : R3 × R3) : (∫⁻ n : S2, ‖|⟪p.1 - p.2, n.1⟫_ℝ| * f s p.1 * f s p.2 *
        φ s p.1‖ₑ ∂μS) = (ofR 2 * ofR (Real.pi * (‖p.1 - p.2‖ * f s p.2))) *
          ofR (f s p.1 * |φ s p.1|) := by
      have hp_eq (n : S2) : ‖|⟪p.1 - p.2, n.1⟫_ℝ| * f s p.1 * f s p.2 * φ s p.1‖ₑ =
          ofR |⟪p.1 - p.2, n.1⟫_ℝ| * (ofR (f s p.2) * ofR (f s p.1 * |φ s p.1|)) := by
        rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_mul, abs_mul, abs_abs,
          abs_of_nonneg (h.nonneg s hs.1 p.1), abs_of_nonneg (h.nonneg s hs.1 p.2),
          ← ENNReal.ofReal_mul (h.nonneg s hs.1 p.2), ← ENNReal.ofReal_mul (abs_nonneg _)]
        congr 1; ring
      simp_rw [hp_eq]
      rw [lintegral_mul_const _ (by fun_prop : Measurable fun n : S2 ↦
          ofR |⟪p.1 - p.2, n.1⟫_ℝ|), lintegral_sphereThree_abs_inner, ← mul_assoc]
      congr 1
      rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) (norm_nonneg _)),
        ← ENNReal.ofReal_mul zero_le_two]
      congr 1; ring
    simp_rw [hpair, mul_assoc (ofR 2)]
    have hm_p : Measurable fun p : R3 × R3 ↦ ofR (Real.pi * (‖p.1 - p.2‖ * f s p.2)) *
        ofR (f s p.1 * |φ s p.1|) := (ENNReal.measurable_ofReal.comp (measurable_const.mul
          ((by fun_prop : Continuous fun p : R3 × R3 ↦ ‖p.1 - p.2‖).measurable.mul
            ((h.measurable_time_slice s).comp measurable_snd)))).mul
          (ENNReal.measurable_ofReal.comp (((h.measurable_time_slice s).comp measurable_fst).mul
            ((continuous_abs.measurable.comp
              (hφ_meas.comp (measurable_const.prodMk measurable_id))).comp measurable_fst)))
    rw [lintegral_const_mul _ hm_p, lintegral_prod _ hm_p.aemeasurable]
    congr 1; refine lintegral_congr fun v ↦ ?_
    have hm_v : Measurable fun w : R3 ↦ ofR (Real.pi * (‖v - w‖ * f s w)) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul
        ((continuous_const.sub continuous_id).norm.measurable.mul (h.measurable_time_slice s)))
    dsimp only; rw [lintegral_mul_const _ hm_v]
    have hint_w : Integrable (fun w ↦ ‖v - w‖ * f s w) volume :=
      ((hf_L12 s hs).1.const_mul (1 + ‖v‖)).mono' (((continuous_const.sub
        continuous_id).norm.measurable.mul (h.measurable_time_slice s)).aestronglyMeasurable)
        (ae_of_all _ fun w ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (h.nonneg s hs.1 w))]
          have hw : ‖v - w‖ ≤ (1 + ‖v‖) * (1 + ‖w‖ ^ 2) := (norm_sub_le v w).trans (by
            nlinarith [sq_nonneg (‖w‖ - 1 / 2), norm_nonneg v, sq_nonneg ‖w‖])
          exact (mul_le_mul_of_nonneg_right hw (h.nonneg s hs.1 w)).trans_eq (by ring))
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_w.const_mul Real.pi) (ae_of_all _ fun w ↦
        mul_nonneg Real.pi_pos.le (mul_nonneg (norm_nonneg _) (h.nonneg s hs.1 w))),
      integral_const_mul, ← inelasticLossFreq_def,
      ← ENNReal.ofReal_mul (inelasticLossFreq_nonneg (h.nonneg s hs.1) v)]
    congr 1; ring
  refine (setLIntegral_congr_fun measurableSet_Icc hslice).trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  have hm_sv : Measurable fun p : ℝ × R3 ↦ ofR (lossF (f p.1) p.2 * f p.1 p.2 * |φ p.1 p.2|) :=
    ENNReal.measurable_ofReal.comp
      (((measurable_uncurry_inelasticLossFreq h.measurable).mul h.measurable).mul
        (continuous_abs.measurable.comp hφ_meas))
  rw [← lintegral_prod _ hm_sv.aemeasurable]
  have hl_int : Integrable (fun p : ℝ × R3 ↦ lossF (f p.1) p.2 * f p.1 p.2 * |φ p.1 p.2|)
      (μT.prod volume) := hLoss_φ_int.abs.congr (hae_mem.mono fun p hp ↦ by
    dsimp only
    rw [abs_mul, abs_of_nonneg (mul_nonneg (inelasticLossFreq_nonneg (h.nonneg p.1 hp.1) p.2)
      (h.nonneg p.1 hp.1 p.2))])
  calc (∫⁻ p, ofR (lossF (f p.1) p.2 * f p.1 p.2 * |φ p.1 p.2|) ∂(μT.prod volume))
      = ∫⁻ p, ‖lossF (f p.1) p.2 * f p.1 p.2 * |φ p.1 p.2|‖ₑ ∂(μT.prod volume) :=
        lintegral_congr_ae (hae_mem.mono fun p hp ↦ by
          dsimp only
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (mul_nonneg
            (inelasticLossFreq_nonneg (h.nonneg p.1 hp.1) p.2) (h.nonneg p.1 hp.1 p.2))
              (abs_nonneg _))])
    _ < ⊤ := hl_int.2

private lemma integrable_q4_gain_shifted {α t ε : ℝ} (hα0 : 0 < α) (ht : 0 ≤ t)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ}
    (h : IsInelasticBoltzmannSolution α f₀ f)
    (hGain_log_int : Integrable (fun p : ℝ × R3 ↦ gainOp α (f p.1) (f p.1) p.2 *
      Real.log (1 + f p.1 p.2)) ((volume.restrict (Icc 0 t)).prod volume)) :
    Integrable (fun q : Q4 ↦ wQ(f, q) * Real.log (f q.1 (postV α qV1(q) qV2(q) qN(q)) +
      ε * entropyShiftWeight (postV α qV1(q) qV2(q) qN(q)))) μQ(0, t) := by
  have := sfinite_μ3_id
  obtain ⟨hM_meas, _, _, _, _, _, _⟩ := entropyShiftWeight_props
  let μT : Measure ℝ := volume.restrict (Icc 0 t)
  have hfinT : volume (Icc (0 : ℝ) t) < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hae_q4 : ∀ᵐ q : Q4 ∂μQ(0, t), q.1 ∈ Icc 0 t := by
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_fst)]
    exact (ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ Eventually.of_forall fun _ ↦ hs
  have hae_mem : ∀ᵐ p : ℝ × R3 ∂(μT.prod volume), p.1 ∈ Icc 0 t := by
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_fst)]
    exact (ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ Eventually.of_forall fun _ ↦ hs
  obtain ⟨Mf, hMf_nn, hf_L12⟩ := h.bdd_L1_2 t ht
  let φ : ℝ → R3 → ℝ := fun s v ↦ Real.log (f s v + ε * entropyShiftWeight v)
  have hφ_meas : Measurable (Function.uncurry φ) := Real.measurable_log.comp
    (h.measurable.add (measurable_const.mul (hM_meas.comp measurable_snd)))
  have hlogε_nn : 0 ≤ -Real.log ε := neg_nonneg.mpr (Real.log_nonpos hε0.le hε1)
  have hp1 : Continuous fun q : Q4 ↦ (q.1, postV α qV1(q) qV2(q) qN(q)) := by
    simp only [inelasticPostVel_def]; fun_prop
  have hm : Measurable fun q : Q4 ↦ wQ(f, q) * φ q.1 (postV α qV1(q) qV2(q) qN(q)) :=
    (measurable_q4_weights h.measurable (α := α)).1.mul (hφ_meas.comp hp1.measurable)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  change (∫⁻ q, ‖wQ(f, q) * φ q.1 (postV α qV1(q) qV2(q) qN(q))‖ₑ ∂μQ(0, t)) < ⊤
  let cβ : ℝ := 1 + restitutionBeta α
  have hcβ_pos : 0 < cβ := by linarith [half_lt_restitutionBeta hα0]
  have hmaj : (fun q : Q4 ↦ ‖wQ(f, q) * φ q.1 (postV α qV1(q) qV2(q) qN(q))‖ₑ) ≤ᵐ[μQ(0, t)]
      fun q ↦ ofR (wQ(f, q) * Real.log (1 + f q.1 (postV α qV1(q) qV2(q) qN(q)))) +
        ofR ((2 * (-Real.log ε) + 12 * cβ) * ((f q.1 qV1(q) * (1 + ‖qV1(q)‖ ^ 2)) *
          (f q.1 qV2(q) * (1 + ‖qV2(q)‖ ^ 2)))) := by
    filter_upwards [hae_q4] with q hq
    have hwnn : 0 ≤ wQ(f, q) :=
      mul_nonneg (mul_nonneg (abs_nonneg _) (h.nonneg q.1 hq.1 _)) (h.nonneg q.1 hq.1 _)
    have hpost_nn : 0 ≤ f q.1 (postV α qV1(q) qV2(q) qN(q)) := h.nonneg q.1 hq.1 _
    have hlog_post : 0 ≤ Real.log (1 + f q.1 (postV α qV1(q) qV2(q) qN(q))) :=
      Real.log_nonneg (by linarith)
    have hrem_nn : 0 ≤ (2 * -Real.log ε + 12 * cβ) *
        (f q.1 qV1(q) * (1 + ‖qV1(q)‖ ^ 2) * (f q.1 qV2(q) * (1 + ‖qV2(q)‖ ^ 2))) :=
      mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (h.nonneg q.1 hq.1 _) (by positivity))
        (mul_nonneg (h.nonneg q.1 hq.1 _) (by positivity)))
    rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg hwnn,
      ← ENNReal.ofReal_add (mul_nonneg hwnn hlog_post) hrem_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := mul_le_mul_of_nonneg_left
      (shifted_log_abs_le hε0 hε1 (h.nonneg q.1 hq.1) (postV α qV1(q) qV2(q) qN(q))) hwnn
    have hn : ‖qN(q)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2.2.2
    have hk : |⟪qV1(q) - qV2(q), qN(q)⟫_ℝ| ≤ ‖qV1(q)‖ + ‖qV2(q)‖ :=
      ((abs_real_inner_le_norm _ _).trans_eq (by rw [hn, mul_one])).trans (norm_sub_le _ _)
    have hp_norm := norm_postV_le_add hα0 qV1(q) qV2(q) q.2.2
    have hx := sq_nonneg (‖qV1(q)‖ - 1 / 2)
    have hy := sq_nonneg (‖qV2(q)‖ - 1 / 2)
    have hx_le : ‖qV1(q)‖ ≤ 1 + ‖qV1(q)‖ ^ 2 := by nlinarith
    have hy_le : ‖qV2(q)‖ ≤ 1 + ‖qV2(q)‖ ^ 2 := by nlinarith
    have hxy_add : ‖qV1(q)‖ + ‖qV2(q)‖ ≤ 2 * (1 + ‖qV1(q)‖ ^ 2) * (1 + ‖qV2(q)‖ ^ 2) := by
      nlinarith [sq_nonneg ‖qV1(q)‖, sq_nonneg ‖qV2(q)‖]
    have hxy_sq : (‖qV1(q)‖ + ‖qV2(q)‖) ^ 2 ≤ 2 * (1 + ‖qV1(q)‖ ^ 2) * (1 + ‖qV2(q)‖ ^ 2) := by
      have : 2 * ‖qV1(q)‖ * ‖qV2(q)‖ ≤ ‖qV1(q)‖ ^ 2 + ‖qV2(q)‖ ^ 2 := by
        nlinarith [sq_nonneg (‖qV1(q)‖ - ‖qV2(q)‖)]
      nlinarith [sq_nonneg ‖qV1(q)‖, sq_nonneg ‖qV2(q)‖]
    have hquad : |⟪qV1(q) - qV2(q), qN(q)⟫_ℝ| * (-Real.log ε + 6 * ‖postV α qV1(q) qV2(q) qN(q)‖) ≤
        (2 * (-Real.log ε) + 12 * cβ) * (1 + ‖qV1(q)‖ ^ 2) * (1 + ‖qV2(q)‖ ^ 2) := by
      have h2 : -Real.log ε + 6 * ‖postV α qV1(q) qV2(q) qN(q)‖ ≤
          -Real.log ε + 6 * cβ * (‖qV1(q)‖ + ‖qV2(q)‖) := by dsimp only [cβ]; linarith
      have ha := mul_le_mul_of_nonneg_left hxy_add hlogε_nn
      have hb := mul_le_mul_of_nonneg_left hxy_sq (by positivity : 0 ≤ 6 * cβ)
      have hc : (‖qV1(q)‖ + ‖qV2(q)‖) * (-Real.log ε + 6 * cβ * (‖qV1(q)‖ + ‖qV2(q)‖)) ≤
          (2 * (-Real.log ε) + 12 * cβ) * (1 + ‖qV1(q)‖ ^ 2) * (1 + ‖qV2(q)‖ ^ 2) := by linarith
      exact (mul_le_mul hk h2 (by positivity) (by positivity)).trans hc
    have h2 := mul_le_mul_of_nonneg_right hquad (mul_nonneg (h.nonneg q.1 hq.1 qV1(q))
      (h.nonneg q.1 hq.1 qV2(q)))
    linarith [show wQ(f, q) * (-Real.log ε + 6 * ‖postV α qV1(q) qV2(q) qN(q)‖) =
      (|⟪qV1(q) - qV2(q), qN(q)⟫_ℝ| * (-Real.log ε + 6 * ‖postV α qV1(q) qV2(q) qN(q)‖)) *
        (f q.1 qV1(q) * f q.1 qV2(q)) by ring,
      show (2 * (-Real.log ε) + 12 * cβ) * (1 + ‖qV1(q)‖ ^ 2) * (1 + ‖qV2(q)‖ ^ 2) *
        (f q.1 qV1(q) * f q.1 qV2(q)) = (2 * (-Real.log ε) + 12 * cβ) *
          ((f q.1 qV1(q) * (1 + ‖qV1(q)‖ ^ 2)) * (f q.1 qV2(q) * (1 + ‖qV2(q)‖ ^ 2))) by ring]
  refine (lintegral_mono_ae hmaj).trans_lt ?_
  have hm1 : Measurable fun q : Q4 ↦
      ofR (wQ(f, q) * Real.log (1 + f q.1 (postV α qV1(q) qV2(q) qN(q)))) :=
    ENNReal.measurable_ofReal.comp ((measurable_q4_weights h.measurable (α := α)).1.mul
      (Real.measurable_log.comp (measurable_const.add (h.measurable.comp hp1.measurable))))
  rw [lintegral_add_left hm1]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · rw [lintegral_prod _ hm1.aemeasurable]
    have hslice (s : ℝ) (hs : s ∈ Icc 0 t) : (∫⁻ r : T3, ofR (|⟪r.1.1 - r.1.2, r.2.1⟫_ℝ| *
        f s r.1.1 * f s r.1.2 * Real.log (1 + f s (postV α r.1.1 r.1.2 r.2.1))) ∂μ3) =
        ofR 2 * ∫⁻ v₁ : R3, ofR (gainOp α (f s) (f s) v₁ * Real.log (1 + f s v₁)) ∂volume := by
      have hp1_s : Continuous fun r : T3 ↦ (s, postV α r.1.1 r.1.2 r.2.1) := by
        simp only [inelasticPostVel_def]; fun_prop
      have hrew : (fun r : T3 ↦ ofR (|⟪r.1.1 - r.1.2, r.2.1⟫_ℝ| * f s r.1.1 * f s r.1.2 *
          Real.log (1 + f s (postV α r.1.1 r.1.2 r.2.1)))) =
          fun r ↦ ofR |⟪r.1.1 - r.1.2, r.2.1⟫_ℝ| * ofR (f s r.1.2) * ofR (f s r.1.1) *
            ofR (Real.log (1 + f s (postV α r.1.1 r.1.2 r.2.1))) := funext fun r ↦ by
        rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (abs_nonneg _) (h.nonneg s hs.1 _))
          (h.nonneg s hs.1 _)), ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _)
            (h.nonneg s hs.1 _)), ENNReal.ofReal_mul (abs_nonneg _),
          mul_right_comm (ofR |⟪r.1.1 - r.1.2, r.2.1⟫_ℝ|)]
      have hm_rew : Measurable fun r : T3 ↦ ofR |⟪r.1.1 - r.1.2, r.2.1⟫_ℝ| * ofR (f s r.1.2) *
          ofR (f s r.1.1) * ofR (Real.log (1 + f s (postV α r.1.1 r.1.2 r.2.1))) :=
        (((ENNReal.measurable_ofReal.comp (by fun_prop :
            Continuous fun r : T3 ↦ |⟪r.1.1 - r.1.2, r.2.1⟫_ℝ|).measurable).mul
            ((h.measurable_time_slice s).comp
              (measurable_snd.comp measurable_fst)).ennreal_ofReal).mul
          ((h.measurable_time_slice s).comp
            (measurable_fst.comp measurable_fst)).ennreal_ofReal).mul
          (Real.measurable_log.comp (measurable_const.add
            (h.measurable.comp hp1_s.measurable))).ennreal_ofReal
      rw [hrew, lintegral_prod _ hm_rew.aemeasurable,
        lintegral_prod _ hm_rew.lintegral_prod_right'.aemeasurable]
      have hl := lintegral_inelasticGainLIntegral_mul hα0 (h.measurable_time_slice s).ennreal_ofReal
        (h.measurable_time_slice s).ennreal_ofReal (Φ := fun v₁ : R3 ↦ ofR (Real.log (1 + f s v₁)))
        (ENNReal.measurable_ofReal.comp
          (Real.measurable_log.comp (measurable_const.add (h.measurable_time_slice s))))
      have hae_g := (l12_gainOp_bound_and_ae_eq hα0 (h.measurable_time_slice s) (h.nonneg s hs.1)
        (hf_L12 s hs).1 (hf_L12 s hs).2).1
      have hle2 : (∫⁻ v₁, gainLI α (fun w ↦ ofR (f s w)) (fun w ↦ ofR (f s w)) v₁ *
          ofR (Real.log (1 + f s v₁)) ∂volume) =
          ∫⁻ v₁, ofR (gainOp α (f s) (f s) v₁ * Real.log (1 + f s v₁)) ∂volume :=
        lintegral_congr_ae (hae_g.mono fun v₁ hv₁ ↦ by
          dsimp only
          rw [ENNReal.ofReal_mul (inelasticGainOp_nonneg α (h.nonneg s hs.1) (h.nonneg s hs.1)
            v₁), hv₁])
      rw [hl] at hle2
      have hI_eq := congrArg (ofR 2 * ·) hle2
      rw [← mul_assoc, ← ENNReal.ofReal_mul (zero_le_two : (0 : ℝ) ≤ 2),
        show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.ofReal_one, one_mul] at hI_eq
      exact hI_eq
    refine (setLIntegral_congr_fun measurableSet_Icc hslice).trans_lt ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have hm_sv : Measurable fun p : ℝ × R3 ↦ ofR (gainOp α (f p.1) (f p.1) p.2 *
        Real.log (1 + f p.1 p.2)) := ENNReal.measurable_ofReal.comp
      ((measurable_uncurry_inelasticGainOp α h.measurable).mul (Real.measurable_log.comp
        (measurable_const.add h.measurable)))
    rw [← lintegral_prod _ hm_sv.aemeasurable]
    calc (∫⁻ p, ofR (gainOp α (f p.1) (f p.1) p.2 * Real.log (1 + f p.1 p.2)) ∂(μT.prod volume))
        = ∫⁻ p, ‖gainOp α (f p.1) (f p.1) p.2 * Real.log (1 + f p.1 p.2)‖ₑ
            ∂(μT.prod volume) := lintegral_congr_ae (hae_mem.mono fun p hp ↦ by
          dsimp only
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg
            (inelasticGainOp_nonneg α (h.nonneg p.1 hp.1) (h.nonneg p.1 hp.1) p.2)
            (Real.log_nonneg (by linarith [h.nonneg p.1 hp.1 p.2])))])
      _ < ⊤ := hGain_log_int.2
  · have hm2 : Measurable fun q : Q4 ↦ ofR ((2 * (-Real.log ε) + 12 * cβ) *
        ((f q.1 qV1(q) * (1 + ‖qV1(q)‖ ^ 2)) * (f q.1 qV2(q) * (1 + ‖qV2(q)‖ ^ 2)))) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul
        (((h.measurable.comp (by fun_prop : Continuous fun q : Q4 ↦ (q.1, qV1(q))).measurable
          |>.mul (by fun_prop)).mul ((h.measurable.comp (by fun_prop :
            Continuous fun q : Q4 ↦ (q.1, qV2(q))).measurable).mul (by fun_prop)))))
    rw [lintegral_prod _ hm2.aemeasurable]
    have hsl2 (s : ℝ) (hs : s ∈ Icc 0 t) : (∫⁻ r : T3, ofR ((2 * (-Real.log ε) + 12 * cβ) *
        ((f s r.1.1 * (1 + ‖r.1.1‖ ^ 2)) * (f s r.1.2 * (1 + ‖r.1.2‖ ^ 2)))) ∂μ3) ≤
        ofR ((2 * (-Real.log ε) + 12 * cβ) * (4 * Real.pi) * Mf ^ 2) := by
      have hint_r : Integrable (fun r : T3 ↦ (2 * (-Real.log ε) + 12 * cβ) *
          ((f s r.1.1 * (1 + ‖r.1.1‖ ^ 2)) * (f s r.1.2 * (1 + ‖r.1.2‖ ^ 2)))) μ3 :=
        (((hf_L12 s hs).1.mul_prod (hf_L12 s hs).1).mul_prod (integrable_const (1 : ℝ))).const_mul
          (2 * (-Real.log ε) + 12 * cβ) |>.congr (ae_of_all _ fun _ ↦ by
            dsimp only; rw [mul_one])
      rw [← ofReal_integral_eq_lintegral_ofReal hint_r (ae_of_all _ fun r ↦ by
        have := h.nonneg s hs.1 r.1.1; have := h.nonneg s hs.1 r.1.2; positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h_fact : (∫ r : T3, (f s r.1.1 * (1 + ‖r.1.1‖ ^ 2)) *
          (f s r.1.2 * (1 + ‖r.1.2‖ ^ 2)) ∂μ3) =
          (∫ v : R3, f s v * (1 + ‖v‖ ^ 2)) ^ 2 * (4 * Real.pi) := by
        rw [show (fun r : T3 ↦ (f s r.1.1 * (1 + ‖r.1.1‖ ^ 2)) *
            (f s r.1.2 * (1 + ‖r.1.2‖ ^ 2))) = fun r ↦
            ((fun p : R3 × R3 ↦ (f s p.1 * (1 + ‖p.1‖ ^ 2)) *
              (f s p.2 * (1 + ‖p.2‖ ^ 2))) r.1) * ((fun _ : S2 ↦ (1 : ℝ)) r.2) from
          funext fun _ ↦ (mul_one _).symm,
          integral_prod_mul (μ := volume.prod volume) (ν := μS)
            (fun p : R3 × R3 ↦ (f s p.1 * (1 + ‖p.1‖ ^ 2)) * (f s p.2 * (1 + ‖p.2‖ ^ 2)))
            (fun _ : S2 ↦ (1 : ℝ)),
          integral_prod_mul (μ := volume) (ν := volume) (fun v ↦ f s v * (1 + ‖v‖ ^ 2))
            (fun v ↦ f s v * (1 + ‖v‖ ^ 2)),
          integral_const, smul_eq_mul, mul_one, ← sphereArea_def, sphereArea_three, sq]
      rw [integral_const_mul, h_fact]
      have hsq : (∫ v, f s v * (1 + ‖v‖ ^ 2)) * (∫ v, f s v * (1 + ‖v‖ ^ 2)) ≤ Mf ^ 2 := by
        rw [sq]; exact mul_le_mul (hf_L12 s hs).2 (hf_L12 s hs).2
          (integral_nonneg fun v ↦ mul_nonneg (h.nonneg s hs.1 v) (by positivity)) hMf_nn
      nlinarith [mul_le_mul_of_nonneg_left hsq
        (by positivity : (0 : ℝ) ≤ (2 * (-Real.log ε) + 12 * cβ) * (4 * Real.pi))]
    refine (setLIntegral_mono_ae' measurableSet_Icc (ae_of_all _ hsl2)).trans_lt ?_
    rw [setLIntegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfinT

/-- Exact regularized shifted-entropy identity (`0 < ε ≤ 1`): expresses the change in the shifted
Boltzmann entropy `∫ ((u + ε M) log (u + ε M) - u - ε M log (ε M))` over `[0, t]` as
`(1 / 4) ∫_{[0, t] × ℝ³ × ℝ³ × S²} w(f) Δ_ε(log(f + ε M))`. -/
theorem shifted_entropy_identity {α t ε : ℝ} (hα0 : 0 < α) (ht : 0 ≤ t)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ} (h₀ : IsNormalizedInitialDatum f₀)
    (h : IsInelasticBoltzmannSolution α f₀ f)
    (hH₀ : Integrable (fun v ↦ f₀ v * Real.log (f₀ v)) volume) :
    let entM := entropyShiftWeight
    let Φε : R3 → ℝ → ℝ := fun v u ↦
      (u + ε * entM v) * Real.log (u + ε * entM v) - u - (ε * entM v) * Real.log (ε * entM v)
    let Dε : Q4 → ℝ := fun q ↦ wQ(f, q) *
      (Real.log (f q.1 (postV α qV1(q) qV2(q) qN(q)) + ε * entM (postV α qV1(q) qV2(q) qN(q))) +
       Real.log (f q.1 (postVStar α qV1(q) qV2(q) qN(q)) +
         ε * entM (postVStar α qV1(q) qV2(q) qN(q))) -
       Real.log (f q.1 qV1(q) + ε * entM qV1(q)) - Real.log (f q.1 qV2(q) + ε * entM qV2(q)))
    Integrable (fun v ↦ Φε v (f t v)) volume ∧ Integrable (fun v ↦ Φε v (f₀ v)) volume ∧
      Integrable Dε μQ(0, t) ∧
      (∫ v, Φε v (f t v)) - (∫ v, Φε v (f₀ v)) = (1 / 4) * ∫ q, Dε q ∂μQ(0, t) := by
  intro entM Φε Dε
  have := sfinite_μ3_id
  obtain ⟨hM_meas, hM_pos, _, _, _, _, _⟩ := entropyShiftWeight_props
  let μT : Measure ℝ := volume.restrict (Icc 0 t)
  let φ : ℝ → R3 → ℝ := fun s v ↦ Real.log (f s v + ε * entM v)
  have hφ_meas : Measurable (Function.uncurry φ) := Real.measurable_log.comp
    (h.measurable.add (measurable_const.mul (hM_meas.comp measurable_snd)))
  obtain ⟨hGain_log_int, hLoss_φ_int, hColl_φ_int⟩ :=
    integrable_coll_shifted_prod hα0 ht hε0 hε1 h hH₀
  have hQ_loss_int := integrable_q4_loss_shifted ht h hLoss_φ_int
  have hQ_gain_int := integrable_q4_gain_shifted hα0 ht hε0 hε1 h hGain_log_int
  let swap4 : Q4 → Q4 := Prod.map id (Prod.map Prod.swap id)
  have hmp_swap4 : MeasurePreserving swap4 μQ(0, t) μQ(0, t) := (MeasurePreserving.id μT).prod
    ((Measure.measurePreserving_swap (μ := (volume : Measure R3)) (ν := (volume : Measure R3))).prod
      (MeasurePreserving.id μS))
  have hemb_swap4 : MeasurableEmbedding swap4 := ((Homeomorph.refl ℝ).prodCongr
    ((Homeomorph.prodComm R3 R3).prodCongr (Homeomorph.refl S2))).measurableEmbedding
  let D1 : Q4 → ℝ := fun q ↦ wQ(f, q) * (φ q.1 (postV α qV1(q) qV2(q) qN(q)) - φ q.1 qV1(q))
  have hD1_int : Integrable D1 μQ(0, t) :=
    (hQ_gain_int.sub hQ_loss_int).congr (ae_of_all _ fun _ ↦ by dsimp only [Pi.sub_apply, D1]; ring)
  have hDε_eq : Dε = fun q ↦ D1 q + D1 (swap4 q) := funext fun ⟨s, ⟨v, vStar⟩, n⟩ ↦ by
    dsimp only [Dε, D1, φ, swap4, Prod.map_apply, Prod.swap_prod_mk, id_eq]
    rw [← neg_sub v vStar, inner_neg_left, abs_neg, inelasticPostVel_swap α v vStar n.1]; ring
  have hDε_int : Integrable Dε μQ(0, t) :=
    hDε_eq ▸ hD1_int.add ((hmp_swap4.integrable_comp_emb hemb_swap4).mpr hD1_int)
  have hΦ₀_int : Integrable (fun v ↦ Φε v (f₀ v)) volume :=
    integrable_shifted_entropy_init hε0 hε1 h₀ hH₀
  have hftc_all (v : R3) : Φε v (f t v) - Φε v (f₀ v) =
      ∫ s in (0 : ℝ)..t, collOp α (f s) (f s) v * φ s v := by
    rw [← h.init v]
    obtain ⟨hg_t, hl_t, _⟩ := h.mild_eq t ht v
    have hcoll_on : IntegrableOn (fun s ↦ collOp α (f s) (f s) v) (Icc 0 t) volume :=
      (hg_t.sub hl_t).congr_fun (fun s _ ↦ by
        dsimp only [Pi.sub_apply]; rw [inelasticCollisionOp_def]; ring) measurableSet_Icc
    exact (shifted_entropy_ftc (mul_pos hε0 (hM_pos v)) ht (fun s hs ↦ h.nonneg s hs.1 v)
      hcoll_on (fun s hs ↦ h.init v ▸ (h.mild_eq s hs.1 v).2.2)).trans
      (intervalIntegral.integral_congr fun s _ ↦ mul_comm _ _)
  have hIcc_eq (v : R3) : (∫ s in (0 : ℝ)..t, collOp α (f s) (f s) v * φ s v) =
      ∫ s, collOp α (f s) (f s) v * φ s v ∂μT := by
    rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc]
  have hΦt_int : Integrable (fun v ↦ Φε v (f t v)) volume :=
    (hColl_φ_int.integral_prod_right.add hΦ₀_int).congr (ae_of_all _ fun v ↦ by
      dsimp only [Pi.add_apply]; rw [← hIcc_eq v, ← hftc_all v]; ring)
  refine ⟨hΦt_int, hΦ₀_int, hDε_int, ?_⟩
  rw [← integral_sub hΦt_int hΦ₀_int]
  have hLHS : (∫ v, Φε v (f t v) - Φε v (f₀ v)) =
      ∫ s, (∫ v, collOp α (f s) (f s) v * φ s v) ∂μT := by
    calc (∫ v, Φε v (f t v) - Φε v (f₀ v))
        = ∫ v, (∫ s, collOp α (f s) (f s) v * φ s v ∂μT) :=
          integral_congr_ae (ae_of_all _ fun v ↦ (hftc_all v).trans (hIcc_eq v))
      _ = ∫ p, collOp α (f p.1) (f p.1) p.2 * φ p.1 p.2 ∂(μT.prod volume) :=
          (integral_prod_symm _ hColl_φ_int).symm
      _ = ∫ s, (∫ v, collOp α (f s) (f s) v * φ s v) ∂μT := integral_prod _ hColl_φ_int
  have hs_eval : ∀ᵐ s ∂μT, (∫ v, collOp α (f s) (f s) v * φ s v) =
      (1 / 4) * ∫ r : T3, |⟪r.1.1 - r.1.2, r.2.1⟫_ℝ| * f s r.1.2 * f s r.1.1 *
        (φ s (postV α r.1.1 r.1.2 r.2.1) + φ s (postVStar α r.1.1 r.1.2 r.2.1) -
          φ s r.1.1 - φ s r.1.2) ∂μ3 := by
    filter_upwards [hQ_gain_int.prod_right_ae, hQ_loss_int.prod_right_ae] with s hg_s hl_s
    have hg_s' : Integrable (fun q : T3 ↦ |⟪q.1.1 - q.1.2, q.2.1⟫_ℝ| * f s q.1.2 * f s q.1.1 *
        φ s (postV α q.1.1 q.1.2 q.2.1)) μ3 := hg_s.congr (ae_of_all _ fun _ ↦ by ring)
    have hl_s' : Integrable (fun q : T3 ↦ |⟪q.1.1 - q.1.2, q.2.1⟫_ℝ| * f s q.1.2 * f s q.1.1 *
        φ s q.1.1) μ3 := hl_s.congr (ae_of_all _ fun _ ↦ by ring)
    exact (integral_inelasticCollisionOp_self_mul_of_integrable hα0 (h.measurable_time_slice s)
      (hφ_meas.comp (measurable_const.prodMk measurable_id)) hg_s' hl_s').2.2
  have hRHS : (∫ q, Dε q ∂μQ(0, t)) = ∫ s, ∫ r : T3, |⟪r.1.1 - r.1.2, r.2.1⟫_ℝ| * f s r.1.2 *
      f s r.1.1 * (φ s (postV α r.1.1 r.1.2 r.2.1) + φ s (postVStar α r.1.1 r.1.2 r.2.1) -
        φ s r.1.1 - φ s r.1.2) ∂μ3 ∂μT := by
    rw [integral_prod _ hDε_int]
    exact integral_congr_ae (ae_of_all _ fun s ↦ integral_congr_ae (ae_of_all _ fun r ↦ by
      dsimp only [Dε]; ring))
  rw [hLHS, integral_congr_ae hs_eval, integral_const_mul, hRHS]

end Papers.arxiv_2406_15077
end
