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

public import Papers.arxiv_2406_15077.EntropyIdentity

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Quantitative Boltzmann Entropy Growth Bound (Lemma 2.2)

Passes the regularization parameter `ε_n = 1 / (n + 1) → 0⁺` in `shifted_entropy_identity` via
Fatou's lemma and dominated convergence to prove Lemma 2.2 (`entropy_bound_of_solution`,
`arXiv:2406.15077v2`, Section 2) under standard Lean axioms, without
assuming strict positivity `f > 0` or a bundled nonlinear convex chain rule.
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

private lemma sfinite_μ3_eb : SFinite μ3 :=
  have : SFinite μS := inferInstance
  have : SFinite (Measure.prod (volume : Measure R3) (volume : Measure R3)) := inferInstance
  inferInstance

/-- Quantitative entropy growth bound for `IsInelasticBoltzmannSolution`:
`boltzmannEntropy (f t) ≤ Real.pi * t * (1 / α ^ 2 - 1) + boltzmannEntropy f₀` for `t ≥ 0`
and `0 < α ≤ 1` (Lemma 2.2). -/
theorem entropy_bound_of_solution {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ}
    (h₀ : IsNormalizedInitialDatum f₀) (h : IsInelasticBoltzmannSolution α f₀ f)
    (hH₀ : Integrable (fun v ↦ f₀ v * Real.log (f₀ v)) volume) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun v ↦ f t v * Real.log (f t v)) volume ∧
      boltzmannEntropy (f t) ≤ Real.pi * t * (1 / α ^ 2 - 1) + boltzmannEntropy f₀ := by
  have := sfinite_μ3_eb
  let entM := entropyShiftWeight
  obtain ⟨hM_meas, hM_pos, hM_le1, hM_int, hM_int4, hM_log, hM_int_log⟩ := entropyShiftWeight_props
  let Φ₀ : ℝ → ℝ := fun u ↦ u * Real.log u - u
  have hneg_log := integrable_negPart_mul_log_of_integrable_norm_sq
    (h.measurable_time_slice t) (h.nonneg t ht) (h.integrable ht) (h.integrable_mul_norm_sq ht)
  have hΦt_neg : Integrable (fun v ↦ max (-Φ₀ (f t v)) 0) volume :=
    (hneg_log.1.add (h.integrable ht)).mono'
      ((((Continuous.sub Real.continuous_mul_log continuous_id).measurable.comp
        (h.measurable_time_slice t)).neg.max measurable_const).aestronglyMeasurable)
      (ae_of_all _ fun v ↦ by
        rw [Real.norm_of_nonneg (le_max_right _ 0)]
        exact max_le (by dsimp only [Φ₀, Pi.add_apply]; linarith [le_max_left (-(f t v *
          Real.log (f t v))) 0]) (add_nonneg (le_max_right _ 0) (h.nonneg t ht v)))
  let Φ : ℝ → R3 → ℝ → ℝ := fun ε v u ↦
    (u + ε * entM v) * Real.log (u + ε * entM v) - u - (ε * entM v) * Real.log (ε * entM v)
  have hΦ1 := shifted_entropy_identity hα0 ht zero_lt_one le_rfl h₀ h hH₀
  have hΦt_pos : Integrable (fun v ↦ max (Φ₀ (f t v)) 0) volume :=
    hΦ1.1.abs.mono' (((Continuous.sub Real.continuous_mul_log continuous_id).measurable.comp
      (h.measurable_time_slice t)).max measurable_const).aestronglyMeasurable
      (ae_of_all _ fun v ↦ by
        rw [Real.norm_of_nonneg (le_max_right _ 0)]
        have hle := mul_log_sub_le_shifted (h.nonneg t ht v) (mul_pos zero_lt_one (hM_pos v))
        exact max_le (hle.trans (le_abs_self _)) (abs_nonneg _))
  have hΦt0_int : Integrable (fun v ↦ Φ₀ (f t v)) volume :=
    (hΦt_pos.sub hΦt_neg).congr (ae_of_all _ fun v ↦ by
      dsimp only [Pi.sub_apply]
      rcases le_total (Φ₀ (f t v)) 0 with h0 | h0 <;> simp [h0])
  have hft_log : Integrable (fun v ↦ f t v * Real.log (f t v)) volume :=
    (hΦt0_int.add (h.integrable ht)).congr (ae_of_all _ fun v ↦ by
      dsimp only [Pi.add_apply, Φ₀]; ring)
  refine ⟨hft_log, ?_⟩
  let Kpre : Q4 → ℝ := fun q ↦ wQ(f, q)
  let Kpost : Q4 → ℝ := fun q ↦ |⟪qV1(q) - qV2(q), qN(q)⟫_ℝ| *
    f q.1 (postV α qV1(q) qV2(q) qN(q)) * f q.1 (postVStar α qV1(q) qV2(q) qN(q))
  let E₀ : Q4 → ℝ := fun q ↦ |⟪qV1(q) - qV2(q), qN(q)⟫_ℝ| *
    (f q.1 (postV α qV1(q) qV2(q) qN(q)) * entM (postVStar α qV1(q) qV2(q) qN(q)) +
     entM (postV α qV1(q) qV2(q) qN(q)) * f q.1 (postVStar α qV1(q) qV2(q) qN(q)) +
     entM (postV α qV1(q) qV2(q) qN(q)) * entM (postVStar α qV1(q) qV2(q) qN(q)))
  have hE₀_int : Integrable E₀ μQ(0, t) := by
    obtain ⟨Mf, hMf_nn, hf_L12⟩ := h.bdd_L1_2 t ht
    let M_int := ∫ v, entM v * (1 + ‖v‖ ^ 2)
    have hM_nn : 0 ≤ M_int := integral_nonneg fun v ↦ mul_nonneg (hM_pos v).le (by positivity)
    have h1 := post_prod_integrable hα0 ht hMf_nn hM_nn (u₁ := f) (u₂ := fun _ ↦ entM)
      h.measurable (hM_meas.comp measurable_snd)
      (fun s hs v ↦ h.nonneg s hs.1 v) (fun _ _ v ↦ (hM_pos v).le) hf_L12
      (fun _ _ ↦ ⟨hM_int4, le_rfl⟩)
    have h2 := post_prod_integrable hα0 ht hM_nn hMf_nn (u₁ := fun _ ↦ entM) (u₂ := f)
      (hM_meas.comp measurable_snd) h.measurable
      (fun _ _ v ↦ (hM_pos v).le) (fun s hs v ↦ h.nonneg s hs.1 v)
      (fun _ _ ↦ ⟨hM_int4, le_rfl⟩) hf_L12
    have h3 := post_prod_integrable hα0 ht hM_nn hM_nn (u₁ := fun _ ↦ entM) (u₂ := fun _ ↦ entM)
      (hM_meas.comp measurable_snd) (hM_meas.comp measurable_snd)
      (fun _ _ v ↦ (hM_pos v).le) (fun _ _ v ↦ (hM_pos v).le)
      (fun _ _ ↦ ⟨hM_int4, le_rfl⟩) (fun _ _ ↦ ⟨hM_int4, le_rfl⟩)
    exact ((h1.add h2).add h3).congr (ae_of_all _ fun q ↦ by
      dsimp only [Pi.add_apply, E₀]; ring)
  obtain ⟨hKpre_lint, hKpost_lint⟩ := collision_pre_and_post_lintegral hα0 hα1 h₀ h t
  have hKpre_int : Integrable Kpre μQ(0, t) :=
    ⟨(measurable_q4_weights h.measurable (α := α)).1.aestronglyMeasurable,
      hKpre_lint.trans_lt ENNReal.ofReal_lt_top⟩
  have hKpost_int : Integrable Kpost μQ(0, t) :=
    ⟨(measurable_q4_weights h.measurable (α := α)).2.aestronglyMeasurable,
      by change (∫⁻ q : Q4, ‖Kpost q‖ₑ ∂μQ(0, t)) < ⊤; rw [hKpost_lint]
         exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hKpre_int.2⟩
  have hae_nonneg : ∀ᵐ q : Q4 ∂μQ(0, t), q.1 ∈ Icc 0 t := by
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_fst)]
    exact (ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ Eventually.of_forall fun _ ↦ hs
  have hnn1 : 0 ≤ᵐ[μQ(0, t)] Kpost := hae_nonneg.mono fun q hq ↦
    mul_nonneg (mul_nonneg (abs_nonneg _) (h.nonneg q.1 hq.1 _)) (h.nonneg q.1 hq.1 _)
  have hnn2 : 0 ≤ᵐ[μQ(0, t)] Kpre := hae_nonneg.mono fun q hq ↦
    mul_nonneg (mul_nonneg (abs_nonneg _) (h.nonneg q.1 hq.1 _)) (h.nonneg q.1 hq.1 _)
  have hnnE : 0 ≤ᵐ[μQ(0, t)] E₀ := hae_nonneg.mono fun q hq ↦ mul_nonneg (abs_nonneg _)
    (add_nonneg (add_nonneg (mul_nonneg (h.nonneg q.1 hq.1 _) (hM_pos _).le)
      (mul_nonneg (hM_pos _).le (h.nonneg q.1 hq.1 _))) (mul_nonneg (hM_pos _).le (hM_pos _).le))
  have hofInt {K : Q4 → ℝ} (hK : Integrable K μQ(0, t)) (hKnn : 0 ≤ᵐ[μQ(0, t)] K) :
      ofR (∫ q, K q ∂μQ(0, t)) = ∫⁻ q, ‖K q‖ₑ ∂μQ(0, t) :=
    (ofReal_integral_eq_lintegral_ofReal hK hKnn).trans (lintegral_congr_ae (hKnn.mono fun q hq ↦
      by change ofR (K q) = ‖K q‖ₑ; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hq]))
  have hKpre_bd : (∫ q, Kpre q ∂μQ(0, t)) ≤ 4 * Real.pi * t := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), hofInt hKpre_int hnn2]; exact hKpre_lint
  have hKpost_eval : (∫ q, Kpost q ∂μQ(0, t)) = (1 / α ^ 2) * ∫ q, Kpre q ∂μQ(0, t) := by
    have h1 := hofInt hKpost_int hnn1
    rw [hKpost_lint, ← hofInt hKpre_int hnn2, ← ENNReal.ofReal_mul (by positivity)] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn1)
      (mul_nonneg (by positivity) (integral_nonneg_of_ae hnn2))).mp h1
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos (n : ℕ) : 0 < ε n := by positivity
  have hε_le1 (n : ℕ) : ε n ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    (by positivity)
  let D : ℕ → Q4 → ℝ := fun n q ↦ wQ(f, q) *
    (Real.log (f q.1 (postV α qV1(q) qV2(q) qN(q)) + ε n * entM (postV α qV1(q) qV2(q) qN(q))) +
     Real.log (f q.1 (postVStar α qV1(q) qV2(q) qN(q)) +
       ε n * entM (postVStar α qV1(q) qV2(q) qN(q))) -
     Real.log (f q.1 qV1(q) + ε n * entM qV1(q)) - Real.log (f q.1 qV2(q) + ε n * entM qV2(q)))
  let W : ℕ → Q4 → ℝ := fun n q ↦ Kpost q + E₀ q - D n q
  have hW_meas (n : ℕ) : Measurable (fun q ↦ ofR (W n q)) := by
    have hk : Continuous fun q : Q4 ↦ |⟪qV1(q) - qV2(q), qN(q)⟫_ℝ| := by fun_prop
    have hp1 : Continuous fun q : Q4 ↦ (q.1, postV α qV1(q) qV2(q) qN(q)) := by
      simp only [inelasticPostVel_def]; fun_prop
    have hp2 : Continuous fun q : Q4 ↦ (q.1, postVStar α qV1(q) qV2(q) qN(q)) := by
      simp only [inelasticPostVelStar_def]; fun_prop
    have hm_post : Measurable fun q : Q4 ↦ f q.1 (postV α qV1(q) qV2(q) qN(q)) :=
      h.measurable.comp hp1.measurable
    have hm_postS : Measurable fun q : Q4 ↦ f q.1 (postVStar α qV1(q) qV2(q) qN(q)) :=
      h.measurable.comp hp2.measurable
    have hm_M1 : Measurable fun q : Q4 ↦ entM (postV α qV1(q) qV2(q) qN(q)) :=
      hM_meas.comp (continuous_snd.comp hp1).measurable
    have hm_M2 : Measurable fun q : Q4 ↦ entM (postVStar α qV1(q) qV2(q) qN(q)) :=
      hM_meas.comp (continuous_snd.comp hp2).measurable
    have hm_Kpost : Measurable Kpost := (hk.measurable.mul hm_post).mul hm_postS
    have hm_E₀ : Measurable E₀ := hk.measurable.mul
      (((hm_post.mul hm_M2).add (hm_M1.mul hm_postS)).add (hm_M1.mul hm_M2))
    have hm_D : Measurable (D n) := (measurable_q4_weights h.measurable (α := α)).1.mul
      ((((Real.measurable_log.comp (hm_post.add (hm_M1.const_mul (ε n)))).add
        (Real.measurable_log.comp (hm_postS.add (hm_M2.const_mul (ε n))))).sub
        (Real.measurable_log.comp ((h.measurable.comp (by fun_prop :
          Continuous fun q : Q4 ↦ (q.1, qV1(q))).measurable).add ((hM_meas.comp (by fun_prop :
            Continuous fun q : Q4 ↦ qV1(q)).measurable).const_mul (ε n))))).sub
        (Real.measurable_log.comp ((h.measurable.comp (by fun_prop :
          Continuous fun q : Q4 ↦ (q.1, qV2(q))).measurable).add ((hM_meas.comp (by fun_prop :
            Continuous fun q : Q4 ↦ qV2(q)).measurable).const_mul (ε n)))))
    exact ENNReal.measurable_ofReal.comp ((hm_Kpost.add hm_E₀).sub hm_D)
  have hW_nn (n : ℕ) : ∀ᵐ q : Q4 ∂μQ(0, t), 0 ≤ W n q := by
    filter_upwards [hae_nonneg] with q hq
    dsimp only [W, Kpost, E₀, D]
    set k := |⟪qV1(q) - qV2(q), qN(q)⟫_ℝ|
    set a := f q.1 qV1(q); set b := f q.1 qV2(q)
    set c := f q.1 (postV α qV1(q) qV2(q) qN(q))
    set d := f q.1 (postVStar α qV1(q) qV2(q) qN(q))
    set m₁ := entM qV1(q); set m₂ := entM qV2(q)
    set m₃ := entM (postV α qV1(q) qV2(q) qN(q))
    set m₄ := entM (postVStar α qV1(q) qV2(q) qN(q))
    have ha0 := h.nonneg q.1 hq.1 qV1(q); have hb0 := h.nonneg q.1 hq.1 qV2(q)
    have hc0 := h.nonneg q.1 hq.1 (postV α qV1(q) qV2(q) qN(q))
    have hd0 := h.nonneg q.1 hq.1 (postVStar α qV1(q) qV2(q) qN(q))
    have hm₁ := hM_pos qV1(q); have hm₂ := hM_pos qV2(q)
    have hm₃ := hM_pos (postV α qV1(q) qV2(q) qN(q))
    have hm₄ := hM_pos (postVStar α qV1(q) qV2(q) qN(q))
    have hε0 := hε_pos n; have hε1 := hε_le1 n
    have hnum_pos : 0 < (c + ε n * m₃) * (d + ε n * m₄) := by positivity
    have hden_pos : 0 < (a + ε n * m₁) * (b + ε n * m₂) := by positivity
    have hprod_cd : (c + ε n * m₃) * (d + ε n * m₄) ≤
        c * d + (c * m₄ + m₃ * d + m₃ * m₄) := by
      have h1 : ε n * (c * m₄ + m₃ * d) ≤ 1 * (c * m₄ + m₃ * d) :=
        mul_le_mul_of_nonneg_right hε1 (by positivity)
      have h2 : ε n ^ 2 * (m₃ * m₄) ≤ 1 ^ 2 * (m₃ * m₄) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hε0.le hε1 2) (by positivity)
      linarith [show (c + ε n * m₃) * (d + ε n * m₄) =
        c * d + ε n * (c * m₄ + m₃ * d) + ε n ^ 2 * (m₃ * m₄) by ring]
    have hD_le : k * a * b * (Real.log (c + ε n * m₃) + Real.log (d + ε n * m₄) -
        Real.log (a + ε n * m₁) - Real.log (b + ε n * m₂)) ≤
        k * c * d + k * (c * m₄ + m₃ * d + m₃ * m₄) := by
      have hlog_eq : Real.log (c + ε n * m₃) + Real.log (d + ε n * m₄) -
          Real.log (a + ε n * m₁) - Real.log (b + ε n * m₂) =
          Real.log (((c + ε n * m₃) * (d + ε n * m₄)) / ((a + ε n * m₁) * (b + ε n * m₂))) := by
        rw [sub_sub, ← Real.log_mul (by positivity) (by positivity),
          ← Real.log_mul (by positivity) (by positivity), Real.log_div hnum_pos.ne' hden_pos.ne']
      rw [hlog_eq]
      have hlog_le := (Real.log_le_sub_one_of_pos (div_pos hnum_pos hden_pos)).trans
        (sub_le_self _ zero_le_one)
      have hab_den : a * b ≤ (a + ε n * m₁) * (b + ε n * m₂) := by
        nlinarith [mul_nonneg hε0.le hm₁.le, mul_nonneg hε0.le hm₂.le]
      have hk_nn : 0 ≤ k := abs_nonneg _
      have h1 := mul_le_mul_of_nonneg_left hlog_le (mul_nonneg (mul_nonneg hk_nn ha0) hb0)
      have h2 : k * (a * b) * (((c + ε n * m₃) * (d + ε n * m₄)) /
          ((a + ε n * m₁) * (b + ε n * m₂))) ≤ k * ((c + ε n * m₃) * (d + ε n * m₄)) := by
        have hfrac : (a * b) / ((a + ε n * m₁) * (b + ε n * m₂)) ≤ 1 :=
          (div_le_one hden_pos).mpr hab_den
        calc k * (a * b) * (((c + ε n * m₃) * (d + ε n * m₄)) /
              ((a + ε n * m₁) * (b + ε n * m₂)))
            = k * ((a * b) / ((a + ε n * m₁) * (b + ε n * m₂))) *
                ((c + ε n * m₃) * (d + ε n * m₄)) := by ring
          _ ≤ k * 1 * ((c + ε n * m₃) * (d + ε n * m₄)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac hk_nn)
                hnum_pos.le
          _ = k * ((c + ε n * m₃) * (d + ε n * m₄)) := by ring
      calc k * a * b * Real.log (((c + ε n * m₃) * (d + ε n * m₄)) /
            ((a + ε n * m₁) * (b + ε n * m₂)))
          ≤ k * (a * b) * (((c + ε n * m₃) * (d + ε n * m₄)) /
              ((a + ε n * m₁) * (b + ε n * m₂))) := by linarith
        _ ≤ k * ((c + ε n * m₃) * (d + ε n * m₄)) := h2
        _ ≤ k * (c * d + (c * m₄ + m₃ * d + m₃ * m₄)) :=
            mul_le_mul_of_nonneg_left hprod_cd hk_nn
        _ = k * c * d + k * (c * m₄ + m₃ * d + m₃ * m₄) := by ring
    linarith
  have hliminf : ∀ᵐ q : Q4 ∂μQ(0, t),
      ofR (E₀ q + Kpre q) ≤ liminf (fun n ↦ ofR (W n q)) atTop := by
    filter_upwards [hae_nonneg] with q hq
    dsimp only [W, Kpost, Kpre, E₀, D]
    set k := |⟪qV1(q) - qV2(q), qN(q)⟫_ℝ|
    set a := f q.1 qV1(q); set b := f q.1 qV2(q)
    set c := f q.1 (postV α qV1(q) qV2(q) qN(q))
    set d := f q.1 (postVStar α qV1(q) qV2(q) qN(q))
    set m₁ := entM qV1(q); set m₂ := entM qV2(q)
    set m₃ := entM (postV α qV1(q) qV2(q) qN(q))
    set m₄ := entM (postVStar α qV1(q) qV2(q) qN(q))
    have ha0 := h.nonneg q.1 hq.1 qV1(q); have hb0 := h.nonneg q.1 hq.1 qV2(q)
    have hc0 := h.nonneg q.1 hq.1 (postV α qV1(q) qV2(q) qN(q))
    have hd0 := h.nonneg q.1 hq.1 (postVStar α qV1(q) qV2(q) qN(q))
    have hm₁ := hM_pos qV1(q); have hm₂ := hM_pos qV2(q)
    have hm₃ := hM_pos (postV α qV1(q) qV2(q) qN(q))
    have hm₄ := hM_pos (postVStar α qV1(q) qV2(q) qN(q))
    have hε_tend : Tendsto ε atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    rcases eq_or_lt_of_le (abs_nonneg ⟪qV1(q) - qV2(q), qN(q)⟫_ℝ) with hk0 | hk_pos
    · have hk0' : k = 0 := hk0.symm
      simp [hk0']
    rcases eq_or_lt_of_le ha0 with ha0' | ha_pos
    · have ha_zero : a = 0 := ha0'.symm
      simp only [ha_zero, zero_mul, mul_zero, add_zero, sub_zero, tendsto_const_nhds.liminf_eq]
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (by positivity : 0 ≤ k * c * d))
    rcases eq_or_lt_of_le hb0 with hb0' | hb_pos
    · have hb_zero : b = 0 := hb0'.symm
      simp only [hb_zero, mul_zero, zero_mul, add_zero, sub_zero, tendsto_const_nhds.liminf_eq]
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (by positivity : 0 ≤ k * c * d))
    have hE_nonneg : 0 ≤ k * (c * m₄ + m₃ * d + m₃ * m₄) := by positivity
    by_cases hcd : c = 0 ∨ d = 0
    · have hcd_zero : k * c * d = 0 := by rcases hcd with h0 | h0 <;> simp [h0]
      have hdiv_tend : Tendsto (fun n ↦ ((c + ε n * m₃) * (d + ε n * m₄)) /
          ((a + ε n * m₁) * (b + ε n * m₂))) atTop (𝓝 0) := by
        have hnum : Tendsto (fun n ↦ (c + ε n * m₃) * (d + ε n * m₄)) atTop (𝓝 0) := by
          have hc_t := (tendsto_const_nhds (x := c)).add (hε_tend.mul_const m₃)
          have hd_t := (tendsto_const_nhds (x := d)).add (hε_tend.mul_const m₄)
          simpa only [zero_mul, mul_zero, add_zero,
            show c * d = 0 by rcases hcd with h0 | h0 <;> simp [h0]] using hc_t.mul hd_t
        have hden : Tendsto (fun n ↦ (a + ε n * m₁) * (b + ε n * m₂)) atTop (𝓝 (a * b)) := by
          simpa only [zero_mul, add_zero] using
            ((tendsto_const_nhds (x := a)).add (hε_tend.mul_const m₁)).mul
              ((tendsto_const_nhds (x := b)).add (hε_tend.mul_const m₂))
        have hdiv : Tendsto (fun n ↦ (c + ε n * m₃) * (d + ε n * m₄) /
            ((a + ε n * m₁) * (b + ε n * m₂))) atTop (𝓝 (0 / (a * b))) :=
          hnum.div hden (mul_pos ha_pos hb_pos).ne'
        simpa only [zero_div] using hdiv
      have hdiv_nhdsGT : Tendsto (fun n ↦ ((c + ε n * m₃) * (d + ε n * m₄)) /
          ((a + ε n * m₁) * (b + ε n * m₂))) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨hdiv_tend, Eventually.of_forall fun n ↦
          div_pos (mul_pos (by have := hε_pos n; positivity) (by have := hε_pos n; positivity))
            (mul_pos (by have := hε_pos n; positivity) (by have := hε_pos n; positivity))⟩
      have hW_top : Tendsto (fun n ↦ ofR (k * c * d + k * (c * m₄ + m₃ * d + m₃ * m₄) -
          k * a * b * (Real.log (c + ε n * m₃) + Real.log (d + ε n * m₄) -
            Real.log (a + ε n * m₁) - Real.log (b + ε n * m₂)))) atTop (𝓝 ⊤) := by
        have hlog_bot : Tendsto (fun n ↦ Real.log (((c + ε n * m₃) * (d + ε n * m₄)) /
            ((a + ε n * m₁) * (b + ε n * m₂)))) atTop atBot :=
          Real.tendsto_log_nhdsGT_zero.comp hdiv_nhdsGT
        have hreal_top : Tendsto (fun n ↦ k * c * d + k * (c * m₄ + m₃ * d + m₃ * m₄) -
            k * a * b * (Real.log (c + ε n * m₃) + Real.log (d + ε n * m₄) -
              Real.log (a + ε n * m₁) - Real.log (b + ε n * m₂))) atTop atTop := by
          have heq : (fun n ↦ k * c * d + k * (c * m₄ + m₃ * d + m₃ * m₄) -
              k * a * b * (Real.log (c + ε n * m₃) + Real.log (d + ε n * m₄) -
                Real.log (a + ε n * m₁) - Real.log (b + ε n * m₂))) =
              fun n ↦ k * c * d + k * (c * m₄ + m₃ * d + m₃ * m₄) + (k * a * b) *
                (-Real.log (((c + ε n * m₃) * (d + ε n * m₄)) /
                  ((a + ε n * m₁) * (b + ε n * m₂)))) := funext fun n ↦ by
            have hnum_p : 0 < (c + ε n * m₃) * (d + ε n * m₄) :=
              mul_pos (by have := hε_pos n; positivity) (by have := hε_pos n; positivity)
            have hden_p : 0 < (a + ε n * m₁) * (b + ε n * m₂) :=
              mul_pos (by have := hε_pos n; positivity) (by have := hε_pos n; positivity)
            rw [Real.log_div hnum_p.ne' hden_p.ne', Real.log_mul (by have := hε_pos n; positivity)
              (by have := hε_pos n; positivity), Real.log_mul (by have := hε_pos n; positivity)
              (by have := hε_pos n; positivity)]
            ring
          rw [heq]
          have hkab_pos : 0 < k * a * b := by positivity
          exact tendsto_const_nhds.add_atTop
            ((Filter.tendsto_neg_atBot_atTop.comp hlog_bot).const_mul_atTop hkab_pos)
        exact ENNReal.tendsto_ofReal_atTop.comp hreal_top
      rw [hW_top.liminf_eq]; exact le_top
    · push Not at hcd; obtain ⟨hc_ne, hd_ne⟩ := hcd
      have hc_pos : 0 < c := lt_of_le_of_ne hc0 hc_ne.symm
      have hd_pos : 0 < d := lt_of_le_of_ne hd0 hd_ne.symm
      let Llim : ℝ := k * c * d + k * (c * m₄ + m₃ * d + m₃ * m₄) -
        k * a * b * Real.log ((c * d) / (a * b))
      have hL_ge : k * (c * m₄ + m₃ * d + m₃ * m₄) + k * a * b ≤ Llim := by
        have hlog := Real.log_le_sub_one_of_pos (div_pos (mul_pos hc_pos hd_pos)
          (mul_pos ha_pos hb_pos))
        have h1 := mul_le_mul_of_nonneg_left hlog (mul_nonneg (mul_nonneg hk_pos.le ha0) hb0)
        have h2 : k * a * b * ((c * d) / (a * b) - 1) = k * c * d - k * a * b := calc
          k * a * b * ((c * d) / (a * b) - 1) =
              k * ((a * b) * ((c * d) / (a * b)) - a * b) := by ring
          _ = k * (c * d - a * b) := by rw [mul_div_cancel₀ _ (mul_pos ha_pos hb_pos).ne']
          _ = k * c * d - k * a * b := by ring
        dsimp only [Llim]; linarith
      have htend : Tendsto (fun n ↦ k * c * d + k * (c * m₄ + m₃ * d + m₃ * m₄) -
          k * a * b * (Real.log (c + ε n * m₃) + Real.log (d + ε n * m₄) -
            Real.log (a + ε n * m₁) - Real.log (b + ε n * m₂))) atTop (𝓝 Llim) := by
        have hc_t := ((Real.continuousAt_log hc_pos.ne').tendsto).comp (by
          simpa only [zero_mul, add_zero] using tendsto_const_nhds.add (hε_tend.mul_const m₃))
        have hd_t := ((Real.continuousAt_log hd_pos.ne').tendsto).comp (by
          simpa only [zero_mul, add_zero] using tendsto_const_nhds.add (hε_tend.mul_const m₄))
        have ha_t := ((Real.continuousAt_log ha_pos.ne').tendsto).comp (by
          simpa only [zero_mul, add_zero] using tendsto_const_nhds.add (hε_tend.mul_const m₁))
        have hb_t := ((Real.continuousAt_log hb_pos.ne').tendsto).comp (by
          simpa only [zero_mul, add_zero] using tendsto_const_nhds.add (hε_tend.mul_const m₂))
        have hlim_eq : Real.log c + Real.log d - Real.log a - Real.log b =
            Real.log ((c * d) / (a * b)) := by
          rw [sub_sub, ← Real.log_mul hc_pos.ne' hd_pos.ne', ← Real.log_mul ha_pos.ne' hb_pos.ne',
            Real.log_div (mul_pos hc_pos hd_pos).ne' (mul_pos ha_pos hb_pos).ne']
        have hsub := (((hc_t.add hd_t).sub ha_t).sub hb_t).const_mul (k * a * b)
        rw [hlim_eq] at hsub
        exact tendsto_const_nhds.sub hsub
      have hlim_eq' : liminf (fun n ↦ ofR (k * c * d + k * (c * m₄ + m₃ * d + m₃ * m₄) -
          k * a * b * (Real.log (c + ε n * m₃) + Real.log (d + ε n * m₄) -
            Real.log (a + ε n * m₁) - Real.log (b + ε n * m₂)))) atTop = ofR Llim :=
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend).liminf_eq
      rw [hlim_eq']
      exact ENNReal.ofReal_le_ofReal hL_ge
  have hfatou := (lintegral_mono_ae hliminf).trans (lintegral_liminf_le hW_meas)
  have hLHS_ofR : (∫⁻ q : Q4, ofR (E₀ q + Kpre q) ∂μQ(0, t)) =
      ofR (∫ q, E₀ q + Kpre q ∂μQ(0, t)) :=
    (ofReal_integral_eq_lintegral_ofReal (hE₀_int.add hKpre_int)
      (by filter_upwards [hnnE, hnn2] with q h1 h2; exact add_nonneg h1 h2)).symm
  let A : ℕ → ℝ := fun n ↦ (∫ v, Φ (ε n) v (f₀ v)) - ∫ v, Φ₀ (f t v)
  have hW_int_le (n : ℕ) : (∫⁻ q : Q4, ofR (W n q) ∂μQ(0, t)) ≤
      ofR (max 0 ((∫ q, Kpost q ∂μQ(0, t)) + (∫ q, E₀ q ∂μQ(0, t)) + 4 * A n)) := by
    have hsh := shifted_entropy_identity hα0 ht (hε_pos n) (hε_le1 n) h₀ h hH₀
    have hW_int : Integrable (W n) μQ(0, t) := (hKpost_int.add hE₀_int).sub hsh.2.2.1
    have hΦ_le : (∫ v, Φ₀ (f t v)) ≤ ∫ v, Φ (ε n) v (f t v) :=
      integral_mono hΦt0_int hsh.1 fun v ↦ mul_log_sub_le_shifted (h.nonneg t ht v)
        (mul_pos (hε_pos n) (hM_pos v))
    have hD_ge : -4 * A n ≤ ∫ q, D n q ∂μQ(0, t) := by
      have hid : (∫ v, Φ (ε n) v (f t v)) - (∫ v, Φ (ε n) v (f₀ v)) =
          (1 / 4) * ∫ q, D n q ∂μQ(0, t) := hsh.2.2.2
      dsimp only [A]; linarith
    have hW_eq : (∫ q, W n q ∂μQ(0, t)) =
        (∫ q, Kpost q ∂μQ(0, t)) + (∫ q, E₀ q ∂μQ(0, t)) - ∫ q, D n q ∂μQ(0, t) := by
      have hKE_int : Integrable (fun q ↦ Kpost q + E₀ q) μQ(0, t) := hKpost_int.add hE₀_int
      change (∫ q, (Kpost q + E₀ q) - D n q ∂μQ(0, t)) = _
      rw [integral_sub hKE_int hsh.2.2.1, integral_add hKpost_int hE₀_int]
    rw [← ofReal_integral_eq_lintegral_ofReal hW_int (hW_nn n)]
    exact ENNReal.ofReal_le_ofReal ((by linarith : (∫ q, W n q ∂μQ(0, t)) ≤
      (∫ q, Kpost q ∂μQ(0, t)) + (∫ q, E₀ q ∂μQ(0, t)) + 4 * A n).trans (le_max_right _ _))
  have hA_lim : Tendsto A atTop (𝓝 (boltzmannEntropy f₀ - boltzmannEntropy (f t))) := by
    have hΦ₀_tend : Tendsto (fun n ↦ ∫ v, Φ (ε n) v (f₀ v)) atTop (𝓝 (∫ v, Φ₀ (f₀ v))) := by
      refine tendsto_integral_of_dominated_convergence
        (fun v ↦ |Φ₀ (f₀ v)| + (2 * entM v + f₀ v + entM v * (-Real.log (entM v))))
        (fun n ↦ (((h₀.measurable.add (hM_meas.const_mul (ε n))).mul
          (Real.measurable_log.comp (h₀.measurable.add (hM_meas.const_mul (ε n))))).sub
            h₀.measurable).sub ((hM_meas.const_mul (ε n)).mul
              (Real.measurable_log.comp (hM_meas.const_mul (ε n)))) |>.aestronglyMeasurable)
        ((hH₀.sub h₀.integrable).abs.add (((hM_int.const_mul 2).add h₀.integrable).add hM_int_log))
        (fun n ↦ ae_of_all _ fun v ↦ ?_) (ae_of_all _ fun v ↦ ?_)
      · have hsc := shifted_sub_mul_log_le (h₀.nonneg v) (mul_pos (hε_pos n) (hM_pos v))
          ((mul_le_of_le_one_left (hM_pos v).le (hε_le1 n)).trans (hM_le1 v))
        have hbd1 : (ε n * entM v) * (1 + f₀ v - Real.log (ε n * entM v)) ≤
            2 * entM v + f₀ v + entM v * (-Real.log (entM v)) := by
          rw [Real.log_mul (hε_pos n).ne' (hM_pos v).ne']
          have hlogε1 := mul_neg_log_le_one (hε_pos n)
          have h_inner : (ε n * entM v) * (1 + f₀ v - (Real.log (ε n) + Real.log (entM v))) =
              entM v * (ε n + ε n * (-Real.log (ε n))) + ε n * entM v * f₀ v +
                entM v * (ε n * (-Real.log (entM v))) := by ring
          have ha : ε n + ε n * (-Real.log (ε n)) ≤ 2 := by linarith [hε_le1 n]
          have hb : entM v * (ε n + ε n * (-Real.log (ε n))) ≤ entM v * 2 :=
            mul_le_mul_of_nonneg_left ha (hM_pos v).le
          have hεM : ε n * entM v ≤ 1 :=
            (mul_le_of_le_one_left (hM_pos v).le (hε_le1 n)).trans (hM_le1 v)
          have hc : ε n * entM v * f₀ v ≤ 1 * 1 * f₀ v :=
            mul_le_mul_of_nonneg_right (hεM.trans_eq (one_mul 1).symm) (h₀.nonneg v)
          have hd : entM v * (ε n * (-Real.log (entM v))) ≤
              entM v * (1 * (-Real.log (entM v))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hε_le1 n) (hM_log v).1)
              (hM_pos v).le
          linarith
        rw [Real.norm_eq_abs]
        have hsub := abs_sub_le (Φ (ε n) v (f₀ v)) (Φ₀ (f₀ v)) 0
        rw [sub_zero, sub_zero, abs_of_nonneg hsc.1] at hsub
        exact (hsub.trans (add_le_add (hsc.2.trans hbd1) le_rfl)).trans_eq (add_comm _ _)
      · have hε_tend : Tendsto ε atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hm_tend : Tendsto (fun n ↦ ε n * entM v) atTop (𝓝 0) := by
          simpa only [zero_mul] using hε_tend.mul_const (entM v)
        have h1 : Tendsto (fun n ↦ (f₀ v + ε n * entM v) * Real.log (f₀ v + ε n * entM v))
            atTop (𝓝 (f₀ v * Real.log (f₀ v))) :=
          (Real.continuous_mul_log.tendsto _).comp
            (by simpa only [add_zero] using tendsto_const_nhds.add hm_tend)
        have h2 : Tendsto (fun n ↦ (ε n * entM v) * Real.log (ε n * entM v)) atTop (𝓝 0) := by
          simpa only [Function.comp_def, zero_mul, Real.log_zero, mul_zero] using
            (Real.continuous_mul_log.tendsto 0).comp hm_tend
        simpa only [Φ, Φ₀, sub_zero] using (h1.sub_const (f₀ v)).sub h2
    have hΦ_diff_eq : (∫ v, Φ₀ (f₀ v)) - (∫ v, Φ₀ (f t v)) =
        boltzmannEntropy f₀ - boltzmannEntropy (f t) := by
      rw [integral_sub hH₀ h₀.integrable, integral_sub hft_log (h.integrable ht),
        h₀.integral_eq_one, h.integral_eq_one h₀ ht, boltzmannEntropy_def, boltzmannEntropy_def]
      ring
    simpa only [A, hΦ_diff_eq] using hΦ₀_tend.sub_const (∫ v, Φ₀ (f t v))
  let B : ℝ := (∫ q, Kpost q ∂μQ(0, t)) + (∫ q, E₀ q ∂μQ(0, t)) +
    4 * (boltzmannEntropy f₀ - boltzmannEntropy (f t))
  have hRHS_lim : Tendsto (fun n ↦ ofR (max 0 ((∫ q, Kpost q ∂μQ(0, t)) +
      (∫ q, E₀ q ∂μQ(0, t)) + 4 * A n))) atTop (𝓝 (ofR (max 0 B))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((continuous_const.max continuous_id).continuousAt.tendsto.comp
      (tendsto_const_nhds.add (hA_lim.const_mul 4)))
  have h_top_le : ofR (∫ q, E₀ q + Kpre q ∂μQ(0, t)) ≤ ofR (max 0 B) := by
    rw [hLHS_ofR] at hfatou
    exact hfatou.trans ((Filter.liminf_le_liminf (Eventually.of_forall hW_int_le)).trans_eq
      hRHS_lim.liminf_eq)
  have hB_nn : 0 ≤ B := by
    have hnn_n (n : ℕ) : 0 ≤ (∫ q, Kpost q ∂μQ(0, t)) + (∫ q, E₀ q ∂μQ(0, t)) + 4 * A n := by
      have hsh := shifted_entropy_identity hα0 ht (hε_pos n) (hε_le1 n) h₀ h hH₀
      have hΦ_le : (∫ v, Φ₀ (f t v)) ≤ ∫ v, Φ (ε n) v (f t v) :=
        integral_mono hΦt0_int hsh.1 fun v ↦ mul_log_sub_le_shifted (h.nonneg t ht v)
          (mul_pos (hε_pos n) (hM_pos v))
      have hKE_int : Integrable (fun q ↦ Kpost q + E₀ q) μQ(0, t) := hKpost_int.add hE₀_int
      have hW_int_nn : 0 ≤ ∫ q, (Kpost q + E₀ q) - D n q ∂μQ(0, t) :=
        integral_nonneg_of_ae (hW_nn n)
      rw [integral_sub hKE_int hsh.2.2.1, integral_add hKpost_int hE₀_int] at hW_int_nn
      dsimp only [A]; linarith [hsh.2.2.2]
    exact ge_of_tendsto (tendsto_const_nhds.add (hA_lim.const_mul 4)) (Eventually.of_forall hnn_n)
  rw [max_eq_right hB_nn, ENNReal.ofReal_le_ofReal_iff hB_nn,
    integral_add hE₀_int hKpre_int] at h_top_le
  have hα_nn : 0 ≤ 1 / α ^ 2 - 1 := sub_nonneg.mpr ((one_le_div (sq_pos_of_pos hα0)).mpr
    (by nlinarith))
  have h_step : 4 * (boltzmannEntropy (f t) - boltzmannEntropy f₀) ≤
      (1 / α ^ 2 - 1) * ∫ q, Kpre q ∂μQ(0, t) := by
    dsimp only [B] at h_top_le; linarith
  linarith [mul_le_mul_of_nonneg_left hKpre_bd hα_nn]

end Papers.arxiv_2406_15077
end
