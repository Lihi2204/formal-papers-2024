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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2406_15077.CollisionOperator
public import Papers.arxiv_2406_15077.WeightedSpaces

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Inelastic Boltzmann Solutions, Conservation Laws, Cooling Time, and Maxwellian Witness

Mild and weak solution framework for `∂_t f = Q(f, f)` (`arXiv:2406.15077v2`, Section 1.4.2–1.5),
sufficient `L¹₃` derivation of the quadratic weak identity, conservation and energy-dissipation
laws, cooling time `T_c`, and a 3D normalized Maxwellian stationary solution witness at `α = 1`,
under standard Lean axioms.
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
local notation "preV" => inelasticPreVel
local notation "preVStar" => inelasticPreVelStar
local notation "ofR" => ENNReal.ofReal
local notation "gainOp" => inelasticGainOp
local notation "lossF" => inelasticLossFreq
local notation "collOp" => inelasticCollisionOp
local notation "rPi" => Real.pi
local notation "rExp" => Real.exp
local notation "T3" => (R3 × R3) × S2
local notation "Q4" => ℝ × ((R3 × R3) × S2)
local notation "μ3" => Measure.prod (Measure.prod (volume : Measure R3) (volume : Measure R3)) μS
local notation "μQ(" t₁ ", " t₂ ")" => Measure.prod (Measure.restrict volume (Icc t₁ t₂)) μ3
local notation "qV1(" q ")" => Prod.fst (Prod.fst (Prod.snd q))
local notation "qV2(" q ")" => Prod.snd (Prod.fst (Prod.snd q))
local notation "qN(" q ")" => Subtype.val (Prod.snd (Prod.snd q))
local notation "wQ(" f ", " q ")" =>
  |⟪qV1(q) - qV2(q), qN(q)⟫_ℝ| * f (Prod.fst q) qV1(q) * f (Prod.fst q) qV2(q)
local notation "dQ(" α ", " φ ", " q ")" =>
  φ (postV α qV1(q) qV2(q) qN(q)) + φ (postVStar α qV1(q) qV2(q) qN(q)) - φ qV1(q) - φ qV2(q)
local notation "dQDeriv(" α ", " Φ ", " f ", " q ")" => deriv Φ (f (Prod.fst q)
  (postV α qV1(q) qV2(q) qN(q))) + deriv Φ (f (Prod.fst q) (postVStar α qV1(q) qV2(q) qN(q))) -
  deriv Φ (f (Prod.fst q) qV1(q)) - deriv Φ (f (Prod.fst q) qV2(q))
local notation "wT(" g ", " r ")" =>
  |⟪Prod.fst (Prod.fst r) - Prod.snd (Prod.fst r), Subtype.val (Prod.snd r)⟫_ℝ| *
    g (Prod.fst (Prod.fst r)) * g (Prod.snd (Prod.fst r))
/-! ### 1. Solution Predicate and `L¹₃` Derivation of the Weak Quadratic Identity -/
/-- Mild and weak solution predicate for `∂_t f = Q(f, f)` with datum `f₀` and restitution `α`. -/
structure IsInelasticBoltzmannSolution (α : ℝ) (f₀ : R3 → ℝ) (f : ℝ → R3 → ℝ) : Prop where
  /-- Joint Borel measurability of `(t, v) ↦ f t v`. -/
  measurable : Measurable (Function.uncurry f)
  /-- Nonnegativity on `[0, ∞) × ℝ³`. -/
  nonneg : ∀ t ≥ 0, ∀ v, 0 ≤ f t v
  /-- Initial condition `f 0 = f₀`. -/
  init : ∀ v, f 0 v = f₀ v
  /-- Local-in-time uniform `L¹₂(ℝ³)` integrability and bound. -/
  bdd_L1_2 : ∀ T ≥ 0, ∃ M ≥ 0, ∀ t ∈ Icc 0 T,
    Integrable (fun v ↦ f t v * (1 + ‖v‖ ^ 2)) volume ∧ (∫ v, f t v * (1 + ‖v‖ ^ 2)) ≤ M
  /-- Pointwise mild Duhamel formulation `f(t, v) = f₀(v) + ∫₀ᵗ Q(f, f)(s, v) ds`. -/
  mild_eq : ∀ t ≥ 0, ∀ v, IntegrableOn (fun s ↦ gainOp α (f s) (f s) v) (Icc 0 t) volume ∧
    IntegrableOn (fun s ↦ lossF (f s) v * f s v) (Icc 0 t) volume ∧
    f t v = f₀ v + ∫ s in (0 : ℝ)..t, collOp α (f s) (f s) v
  /-- Integrated 4-term weak formulation for quadratically growing measurable test functions `φ`. -/
  weak_quad_eq : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → ∀ ⦃φ : R3 → ℝ⦄, Measurable φ →
    (∃ C ≥ 0, ∀ v, |φ v| ≤ C * (1 + ‖v‖ ^ 2)) → Integrable (fun q ↦ wQ(f, q) * max dQ(α, φ, q) 0)
      μQ(t₁, t₂) → Integrable (fun q ↦ wQ(f, q) * dQ(α, φ, q)) μQ(t₁, t₂) ∧
      (∫ v, f t₂ v * φ v) - (∫ v, f t₁ v * φ v) = (1 / 4) * ∫ q, wQ(f, q) * dQ(α, φ, q) ∂μQ(t₁, t₂)
  /-- Finite-entropy `[0, T] × ℝ³` log-integrability justifying differentiating `∫ f log f`. -/
  coll_log_integrable : Integrable (fun v ↦ f₀ v * Real.log (f₀ v)) volume → ∀ T ≥ 0,
    Integrable (fun p : ℝ × R3 ↦ (gainOp α (f p.1) (f p.1) p.2 + lossF (f p.1) p.2 * f p.1 p.2) *
      Real.log (1 + f p.1 p.2)) ((volume.restrict (Icc 0 T)).prod volume)
/-- Equivalence characterization of `IsInelasticBoltzmannSolution`. -/
@[simp, grind =] theorem isInelasticBoltzmannSolution_iff (α : ℝ) (f₀ : R3 → ℝ) (f : ℝ → R3 → ℝ) :
    IsInelasticBoltzmannSolution α f₀ f ↔ Measurable (Function.uncurry f) ∧
      (∀ t ≥ 0, ∀ v, 0 ≤ f t v) ∧ (∀ v, f 0 v = f₀ v) ∧
      (∀ T ≥ 0, ∃ M ≥ 0, ∀ t ∈ Icc 0 T, Integrable (fun v ↦ f t v * (1 + ‖v‖ ^ 2)) volume ∧
        (∫ v, f t v * (1 + ‖v‖ ^ 2)) ≤ M) ∧ (∀ t ≥ 0, ∀ v, IntegrableOn (fun s ↦ gainOp α (f s)
        (f s) v) (Icc 0 t) volume ∧ IntegrableOn (fun s ↦ lossF (f s) v * f s v) (Icc 0 t) volume ∧
        f t v = f₀ v + ∫ s in (0 : ℝ)..t, collOp α (f s) (f s) v) ∧
      (∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → ∀ ⦃φ : R3 → ℝ⦄, Measurable φ → (∃ C ≥ 0, ∀ v, |φ v| ≤
        C * (1 + ‖v‖ ^ 2)) → Integrable (fun q ↦ wQ(f, q) * max dQ(α, φ, q) 0) μQ(t₁, t₂) →
        Integrable (fun q ↦ wQ(f, q) * dQ(α, φ, q)) μQ(t₁, t₂) ∧ (∫ v, f t₂ v * φ v) -
          (∫ v, f t₁ v * φ v) = (1 / 4) * ∫ q, wQ(f, q) * dQ(α, φ, q) ∂μQ(t₁, t₂)) ∧
      (Integrable (fun v ↦ f₀ v * Real.log (f₀ v)) volume → ∀ T ≥ 0,
        Integrable (fun p : ℝ × R3 ↦ (gainOp α (f p.1) (f p.1) p.2 + lossF (f p.1) p.2 *
          f p.1 p.2) * Real.log (1 + f p.1 p.2)) ((volume.restrict (Icc 0 T)).prod volume)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩
private lemma meas_slice {f : ℝ → R3 → ℝ} (hf : Measurable (Function.uncurry f)) (s : ℝ) :
    Measurable (f s) := hf.comp (measurable_const.prodMk measurable_id)
private lemma preVel_one_eq (v₁ w n : R3) :
    preV 1 v₁ w n = postV 1 v₁ w n ∧ preVStar 1 v₁ w n = postVStar 1 v₁ w n := by
  rw [inelasticPreVel_def, inelasticPostVel_def, inelasticPreVelStar_def, inelasticPostVelStar_def,
    restitutionGamma_def, restitutionBeta_def]; constructor <;> norm_num
private lemma meas_quad_post (α : ℝ) {f : ℝ → R3 → ℝ} (hf : Measurable (Function.uncurry f))
    {φ : R3 → ℝ} (hφ : Measurable φ) :
    Measurable fun q : Q4 ↦ wQ(f, q) * φ (postV α qV1(q) qV2(q) qN(q)) :=
  ((((by fun_prop : Continuous fun q : Q4 ↦ |⟪qV1(q) - qV2(q), qN(q)⟫_ℝ|).measurable.mul
    (hf.comp (by fun_prop : Continuous fun q : Q4 ↦ (q.1, qV1(q))).measurable)).mul
    (hf.comp (by fun_prop : Continuous fun q : Q4 ↦ (q.1, qV2(q))).measurable)).mul
    (hφ.comp (by simp only [inelasticPostVel_def]; fun_prop :
      Continuous fun q : Q4 ↦ postV α qV1(q) qV2(q) qN(q)).measurable))
/-- Joint Borel measurability of `(t, v) ↦ inelasticGainOp α (f t) (f t) v`. -/
theorem measurable_uncurry_inelasticGainOp (α : ℝ) {f : ℝ → R3 → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable fun p : ℝ × R3 ↦ gainOp α (f p.1) (f p.1) p.2 := by
  simp only [inelasticGainOp_def]
  have hc1 : Continuous fun x : (ℝ × R3) × (R3 × S2) ↦ (x.1.1, preVStar α x.1.2 x.2.1 x.2.2.1) :=
    by simp only [inelasticPreVelStar_def]; fun_prop
  have hc2 : Continuous fun x : (ℝ × R3) × (R3 × S2) ↦ (x.1.1, preV α x.1.2 x.2.1 x.2.2.1) := by
    simp only [inelasticPreVel_def]; fun_prop
  exact measurable_const.mul ((((by fun_prop : Continuous fun x : (ℝ × R3) × (R3 × S2) ↦
    |⟪x.1.2 - x.2.1, x.2.2.1⟫_ℝ|).measurable.mul (hf.comp hc1.measurable)).mul
    (hf.comp hc2.measurable)).stronglyMeasurable.integral_prod_right' (ν := volume.prod μS)
      |>.measurable)
private lemma meas_gainOp (α : ℝ) {f : ℝ → R3 → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable fun p : ℝ × R3 ↦ gainOp α (f p.1) (f p.1) p.2 :=
  measurable_uncurry_inelasticGainOp α hf
/-- Joint Borel measurability of `(t, v) ↦ inelasticLossFreq (f t) v`. -/
theorem measurable_uncurry_inelasticLossFreq {f : ℝ → R3 → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable fun p : ℝ × R3 ↦ lossF (f p.1) p.2 := by
  simp only [inelasticLossFreq_def]
  exact measurable_const.mul (((by fun_prop : Continuous fun x : (ℝ × R3) × R3 ↦
    ‖x.1.2 - x.2‖).measurable.mul (hf.comp (by fun_prop : Continuous fun x : (ℝ × R3) × R3 ↦
      (x.1.1, x.2)).measurable)).stronglyMeasurable.integral_prod_right' (ν := volume)
      |>.measurable)
private lemma meas_lossF {f : ℝ → R3 → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable fun p : ℝ × R3 ↦ lossF (f p.1) p.2 :=
  measurable_uncurry_inelasticLossFreq hf
private lemma postVel_quad_le (α : ℝ) (v w : R3) {n : R3} (hn : ‖n‖ = 1) :
    |⟪v - w, n⟫_ℝ| * (1 + ‖postV α v w n‖ ^ 2) ≤
      (4 * (1 + |restitutionBeta α|) ^ 2 + 2) * ((1 + ‖v‖ ^ 3) * (1 + ‖w‖ ^ 3)) := by
  let b := |restitutionBeta α|; have hb := abs_nonneg (restitutionBeta α); have hv := norm_nonneg v
  have hw := norm_nonneg w; have hker : |⟪v - w, n⟫_ℝ| ≤ ‖v‖ + ‖w‖ :=
    ((abs_real_inner_le_norm (v - w) n).trans_eq (by rw [hn, mul_one])).trans (norm_sub_le _ _)
  have hpost : ‖postV α v w n‖ ≤ (1 + b) * (‖v‖ + ‖w‖) := by
    have htri := (norm_sub_le v ((restitutionBeta α * ⟪v - w, n⟫_ℝ) • n)).trans
      (by rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_mul])
    rw [← inelasticPostVel_def] at htri; nlinarith
  have hcub : (‖v‖ + ‖w‖) ^ 3 ≤ 4 * ((1 + ‖v‖ ^ 3) * (1 + ‖w‖ ^ 3)) := by
    have : 0 ≤ (‖v‖ - ‖w‖) ^ 2 * (‖v‖ + ‖w‖) := by positivity
    nlinarith [mul_nonneg (pow_nonneg hv 3) (pow_nonneg hw 3), pow_nonneg hv 3, pow_nonneg hw 3]
  have hlin : ‖v‖ + ‖w‖ ≤ 2 * ((1 + ‖v‖ ^ 3) * (1 + ‖w‖ ^ 3)) := by
    nlinarith [sq_nonneg (‖v‖ - 1), sq_nonneg (‖w‖ - 1),
      mul_nonneg (pow_nonneg hv 3) (pow_nonneg hw 3), pow_nonneg hv 3, pow_nonneg hw 3]
  have h1 := mul_le_mul hker (show 1 + ‖postV α v w n‖ ^ 2 ≤ 1 + (1 + b) ^ 2 * (‖v‖ + ‖w‖) ^ 2 by
    nlinarith [norm_nonneg (postV α v w n)]) (by positivity) (by positivity)
  nlinarith [sq_nonneg (1 + b), show (‖v‖ + ‖w‖) * (1 + (1 + b) ^ 2 * (‖v‖ + ‖w‖) ^ 2) =
    (‖v‖ + ‖w‖) + (1 + b) ^ 2 * (‖v‖ + ‖w‖) ^ 3 by ring]
private lemma integrable_quad_post (α : ℝ) {f : ℝ → R3 → ℝ} (hf_meas : Measurable
    (Function.uncurry f)) (hf_nn : ∀ t ≥ 0, ∀ v, 0 ≤ f t v) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) {M : ℝ}
    (hM : 0 ≤ M) (hL13 : ∀ t ∈ Icc t₁ t₂, Integrable (fun v ↦ f t v * (1 + ‖v‖ ^ 3)) volume ∧
      (∫ v, f t v * (1 + ‖v‖ ^ 3)) ≤ M) {φ : R3 → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : 0 ≤ C)
    (hφ_bdd : ∀ v, |φ v| ≤ C * (1 + ‖v‖ ^ 2)) :
    Integrable (fun q : Q4 ↦ wQ(f, q) * φ (postV α qV1(q) qV2(q) qN(q))) μQ(t₁, t₂) := by
  let K : ℝ := C * (4 * (1 + |restitutionBeta α|) ^ 2 + 2)
  have hmeas := meas_quad_post α hf_meas hφ
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩; change (∫⁻ q, ‖_‖ₑ ∂((volume.restrict _).prod μ3)) < ⊤
  rw [lintegral_prod _ hmeas.eNorm.aemeasurable]
  have hslice (s : ℝ) (hs : s ∈ Icc t₁ t₂) : (∫⁻ r : T3, ‖wT(f s, r) *
      φ (postV α r.1.1 r.1.2 r.2.1)‖ₑ ∂μ3) ≤ ofR (K * (4 * rPi) * M ^ 2) := by
    have hs0 : 0 ≤ s := ht₁.trans hs.1; obtain ⟨hL_int, hL_le⟩ := hL13 s hs
    let g (v : R3) : ℝ := f s v * (1 + ‖v‖ ^ 3)
    have hg_nn (v : R3) : 0 ≤ g v := mul_nonneg (hf_nn s hs0 v) (by positivity)
    have hMaj_int : Integrable (fun r : T3 ↦ K * (g r.1.1 * g r.1.2)) μ3 :=
      (((hL_int.mul_prod hL_int).mul_prod (integrable_const (1 : ℝ))).const_mul K).congr
        (ae_of_all _ fun _ ↦ by dsimp only [g]; ring)
    have hMaj_nn (r : T3) : 0 ≤ K * (g r.1.1 * g r.1.2) :=
      mul_nonneg (by positivity) (mul_nonneg (hg_nn r.1.1) (hg_nn r.1.2))
    have hpt (r : T3) : ‖wT(f s, r) * φ (postV α r.1.1 r.1.2 r.2.1)‖ₑ ≤
        ofR (K * (g r.1.1 * g r.1.2)) := by
      rw [Real.eNorm_eq_ofReal_abs]; refine ENNReal.ofReal_le_ofReal ?_
      rw [abs_mul, abs_mul, abs_mul, abs_abs, abs_of_nonneg (hf_nn s hs0 _),
        abs_of_nonneg (hf_nn s hs0 _)]; have hker0 : 0 ≤ wT(f s, r) :=
        mul_nonneg (mul_nonneg (abs_nonneg _) (hf_nn s hs0 r.1.1)) (hf_nn s hs0 r.1.2)
      have h1 := mul_le_mul_of_nonneg_left (hφ_bdd (postV α r.1.1 r.1.2 r.2.1)) hker0
      have h2 := mul_le_mul_of_nonneg_left (postVel_quad_le α r.1.1 r.1.2
        (mem_sphere_zero_iff_norm.mp r.2.2)) (mul_nonneg hC (mul_nonneg (hf_nn s hs0 r.1.1)
          (hf_nn s hs0 r.1.2)))
      dsimp only [K, g]; linarith [show wT(f s, r) * (C * (1 + ‖postV α r.1.1 r.1.2 r.2.1‖ ^ 2)) =
        C * (f s r.1.1 * f s r.1.2) * (|⟪r.1.1 - r.1.2, r.2.1⟫_ℝ| *
          (1 + ‖postV α r.1.1 r.1.2 r.2.1‖ ^ 2)) by ring,
        show C * (f s r.1.1 * f s r.1.2) * ((4 * (1 + |restitutionBeta α|) ^ 2 + 2) *
          ((1 + ‖r.1.1‖ ^ 3) * (1 + ‖r.1.2‖ ^ 3))) = K * (g r.1.1 * g r.1.2) by dsimp [K, g]; ring]
    refine (lintegral_mono hpt).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hMaj_int (ae_of_all _ hMaj_nn)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_const_mul, show (∫ r : T3, g r.1.1 * g r.1.2 ∂μ3) =
        (∫ p : R3 × R3, g p.1 * g p.2 ∂(volume.prod volume)) * (∫ _ : S2, (1 : ℝ) ∂μS) from by
          simpa [mul_one] using integral_prod_mul (μ := volume.prod volume) (ν := μS)
            (fun p : R3 × R3 ↦ g p.1 * g p.2) (fun _ : S2 ↦ (1 : ℝ)),
      integral_prod_mul (μ := volume) (ν := volume) g g, integral_const, smul_eq_mul, mul_one,
      ← sphereArea_def, sphereArea_three]; have hsq : (∫ v, g v) * (∫ v, g v) ≤ M ^ 2 := by
      rw [sq]; exact mul_le_mul hL_le hL_le (integral_nonneg hg_nn) hM
    linarith [mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ K * (4 * rPi) by positivity)]
  refine lt_of_le_of_lt (setLIntegral_mono_ae' measurableSet_Icc (ae_of_all _ hslice)) ?_
  rw [setLIntegral_const, Real.volume_Icc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
/-- Sufficient `L¹₃` derivation of the integrated 4-term quadratic weak identity from the mild
formulation `f(t, v) = f₀(v) + ∫₀ᵗ Q(f, f)(s, v) ds`. -/
theorem weak_quad_eq_of_mild_L1_3 {α : ℝ} (hα : 0 < α) {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ}
    (hf_meas : Measurable (Function.uncurry f)) (hf_nn : ∀ t ≥ 0, ∀ v, 0 ≤ f t v) {t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (hmild : ∀ t ∈ ({t₁, t₂} : Set ℝ), ∀ v,
      IntegrableOn (fun s ↦ gainOp α (f s) (f s) v) (Icc 0 t) volume ∧
      IntegrableOn (fun s ↦ lossF (f s) v * f s v) (Icc 0 t) volume ∧
      f t v = f₀ v + ∫ s in (0 : ℝ)..t, collOp α (f s) (f s) v) {M : ℝ} (hM : 0 ≤ M)
    (hL13 : ∀ t ∈ Icc t₁ t₂, Integrable (fun v ↦ f t v * (1 + ‖v‖ ^ 3)) volume ∧
      (∫ v, f t v * (1 + ‖v‖ ^ 3)) ≤ M) {φ : R3 → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : 0 ≤ C)
    (hφ_bdd : ∀ v, |φ v| ≤ C * (1 + ‖v‖ ^ 2)) :
    Integrable (fun q : Q4 ↦ wQ(f, q) * dQ(α, φ, q)) μQ(t₁, t₂) ∧ (∫ v, f t₂ v * φ v) -
      (∫ v, f t₁ v * φ v) = (1 / 4) * ∫ q : Q4, wQ(f, q) * dQ(α, φ, q) ∂μQ(t₁, t₂) := by
  let μT : Measure ℝ := volume.restrict (Icc t₁ t₂)
  have hgain_q := integrable_quad_post α hf_meas hf_nn ht₁ hM hL13 hφ hC hφ_bdd
  have hloss_q : Integrable (fun q : Q4 ↦ wQ(f, q) * φ qV1(q)) μQ(t₁, t₂) :=
    (integrable_quad_post (-1) hf_meas hf_nn ht₁ hM hL13 hφ hC hφ_bdd).congr
      (ae_of_all _ fun _ ↦ by simp [restitutionBeta_def])
  let swap4 : Q4 → Q4 := Prod.map id (Prod.map Prod.swap id)
  have hmp_swap4 : MeasurePreserving swap4 μQ(t₁, t₂) μQ(t₁, t₂) := (MeasurePreserving.id μT).prod
    ((Measure.measurePreserving_swap (μ := (volume : Measure R3)) (ν := (volume : Measure R3))).prod
      (MeasurePreserving.id μS))
  have hemb_swap4 : MeasurableEmbedding swap4 := ((Homeomorph.refl ℝ).prodCongr
    ((Homeomorph.prodComm R3 R3).prodCongr (Homeomorph.refl S2))).measurableEmbedding
  have hD_int : Integrable (fun q : Q4 ↦ wQ(f, q) * (φ (postV α qV1(q) qV2(q) qN(q)) - φ qV1(q)))
      μQ(t₁, t₂) := (hgain_q.sub hloss_q).congr (ae_of_all _ fun _ ↦ by
        dsimp only [Pi.sub_apply]; ring)
  have h4_int : Integrable (fun q : Q4 ↦ wQ(f, q) * dQ(α, φ, q)) μQ(t₁, t₂) :=
    (hD_int.add ((hmp_swap4.integrable_comp_emb hemb_swap4).mpr hD_int)).congr
      (ae_of_all _ fun ⟨s, ⟨v, vStar⟩, n⟩ ↦ by
        dsimp only [Pi.add_apply, Function.comp_apply, swap4, Prod.map_apply, id_eq,
          Prod.swap_prod_mk]
        rw [← neg_sub v vStar, inner_neg_left, abs_neg, inelasticPostVel_swap α v vStar n.1]; ring)
  refine ⟨h4_int, ?_⟩; let Φg : ℝ × R3 → ℝ := fun p ↦ gainOp α (f p.1) (f p.1) p.2 * φ p.2
  let Φl : ℝ × R3 → ℝ := fun p ↦ f p.1 p.2 * lossF (f p.1) p.2 * φ p.2
  have hΦg_meas : Measurable Φg := (meas_gainOp α hf_meas).mul (hφ.comp measurable_snd)
  have hΦl_meas : Measurable Φl := (hf_meas.mul (meas_lossF hf_meas)).mul (hφ.comp measurable_snd)
  have hΦg_int : Integrable Φg (μT.prod volume) := by refine ⟨hΦg_meas.aestronglyMeasurable, ?_⟩; (
    change (∫⁻ p, ‖Φg p‖ₑ ∂(μT.prod volume)) < ⊤; rw [lintegral_prod _ hΦg_meas.eNorm.aemeasurable]
    have hsl (s : ℝ) (hs : s ∈ Icc t₁ t₂) : (∫⁻ v, ‖Φg (s, v)‖ₑ ∂volume) ≤ ofR (1 / 2) *
        ∫⁻ r : T3, ‖wT(f s, r) * φ (postV α r.1.1 r.1.2 r.2.1)‖ₑ ∂μ3 := by
      have hs0 : 0 ≤ s := ht₁.trans hs.1
      have hle_v (v : R3) : ‖Φg (s, v)‖ₑ ≤ inelasticGainLIntegral α (fun w ↦ ofR (f s w))
          (fun w ↦ ofR (f s w)) v * ofR |φ v| := by
        dsimp only [Φg]; rw [eNorm_mul, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg (inelasticGainOp_nonneg α (hf_nn s hs0) (hf_nn s hs0) v),
          inelasticGainOp_eq_toReal_inelasticGainLIntegral α (meas_slice hf_meas s)
            (meas_slice hf_meas s) (hf_nn s hs0) (hf_nn s hs0) v]
        exact mul_le_mul_of_nonneg_right ENNReal.ofReal_toReal_le (by positivity)
      have hφa : Measurable fun v : R3 ↦ ofR |φ v| :=
        (continuous_abs.measurable.comp hφ).ennreal_ofReal
      refine (lintegral_mono hle_v).trans_eq ?_
      rw [lintegral_inelasticGainLIntegral_mul hα (meas_slice hf_meas s).ennreal_ofReal
        (meas_slice hf_meas s).ennreal_ofReal hφa]; congr 1
      have hms : Measurable fun r : T3 ↦ ‖wT(f s, r) * φ (postV α r.1.1 r.1.2 r.2.1)‖ₑ :=
        ((meas_quad_post α hf_meas hφ).comp
          (by fun_prop : Continuous fun r : T3 ↦ (s, r)).measurable).eNorm
      rw [lintegral_prod _ hms.aemeasurable,
        lintegral_prod _ hms.lintegral_prod_right'.aemeasurable]
      refine lintegral_congr fun v ↦ lintegral_congr fun vStar ↦ lintegral_congr fun n ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_mul, abs_mul, abs_abs,
        abs_of_nonneg (hf_nn s hs0 _), abs_of_nonneg (hf_nn s hs0 _),
        ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (abs_nonneg _) (hf_nn s hs0 _)) (hf_nn s hs0 _)),
        ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (hf_nn s hs0 _)),
        ENNReal.ofReal_mul (abs_nonneg _)]; dsimp only; ring
    have hbd : (∫⁻ s in Icc t₁ t₂, ∫⁻ v, ‖Φg (s, v)‖ₑ ∂volume) ≤ ofR (1 / 2) * ∫⁻ q : Q4,
        ‖wQ(f, q) * φ (postV α qV1(q) qV2(q) qN(q))‖ₑ ∂μQ(t₁, t₂) := by
      rw [lintegral_prod _ (meas_quad_post α hf_meas hφ).eNorm.aemeasurable,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact setLIntegral_mono_ae' measurableSet_Icc (ae_of_all _ hsl)
    exact lt_of_le_of_lt hbd (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgain_q.2))
  have hΦl_int : Integrable Φl (μT.prod volume) := by refine ⟨hΦl_meas.aestronglyMeasurable, ?_⟩; (
    change (∫⁻ p, ‖Φl p‖ₑ ∂(μT.prod volume)) < ⊤; rw [lintegral_prod _ hΦl_meas.eNorm.aemeasurable]
    have hc_nn : 0 ≤ 2 * rPi * C * M := mul_nonneg (mul_nonneg (by positivity) hC) hM
    have hsl (s : ℝ) (hs : s ∈ Icc t₁ t₂) : (∫⁻ v, ‖Φl (s, v)‖ₑ ∂volume) ≤
        ofR (2 * rPi * C * M ^ 2) := by
      have hs0 : 0 ≤ s := ht₁.trans hs.1; obtain ⟨hL_int, hL_le⟩ := hL13 s hs
      have hpt (v : R3) : ‖Φl (s, v)‖ₑ ≤ ofR ((2 * rPi * C * M) * (f s v * (1 + ‖v‖ ^ 3))) := by
        dsimp only [Φl]; rw [Real.eNorm_eq_ofReal_abs]; refine ENNReal.ofReal_le_ofReal ?_
        have hLf_le : lossF (f s) v ≤ rPi * ((1 + ‖v‖) * M) := by
          rw [inelasticLossFreq_def]; refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
          by_cases hint : Integrable (fun w ↦ ‖v - w‖ * f s w) volume
          · refine (integral_mono hint (hL_int.const_mul (1 + ‖v‖)) fun w ↦ ?_).trans
              (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hL_le (by positivity))
            have hw : ‖v - w‖ ≤ (1 + ‖v‖) * (1 + ‖w‖ ^ 3) := (norm_sub_le v w).trans (by
              linarith [mul_nonneg (sq_nonneg (‖w‖ - 1)) (norm_nonneg w), sq_nonneg (‖w‖ - 1),
                sq_nonneg ‖w‖, mul_nonneg (norm_nonneg v) (pow_nonneg (norm_nonneg w) 3)])
            exact (mul_le_mul_of_nonneg_right hw (hf_nn s hs0 w)).trans_eq (by ring)
          · rw [integral_undef hint]; exact mul_nonneg (by positivity) hM
        rw [abs_mul, abs_mul, abs_of_nonneg (hf_nn s hs0 v),
          abs_of_nonneg (inelasticLossFreq_nonneg (hf_nn s hs0) v)]
        have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hLf_le (hf_nn s hs0 v)) (hφ_bdd v)
          (abs_nonneg _) (mul_nonneg (hf_nn s hs0 v) (mul_nonneg Real.pi_pos.le
            (mul_nonneg (by positivity) hM)))
        have h2 := mul_le_mul_of_nonneg_left (show (1 + ‖v‖) * (1 + ‖v‖ ^ 2) ≤ 2 * (1 + ‖v‖ ^ 3) by
          nlinarith [sq_nonneg (‖v‖ - 1), norm_nonneg v])
          (mul_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le hC) hM) (hf_nn s hs0 v))
        linarith [show f s v * (rPi * ((1 + ‖v‖) * M)) * (C * (1 + ‖v‖ ^ 2)) =
          rPi * C * M * f s v * ((1 + ‖v‖) * (1 + ‖v‖ ^ 2)) by ring]
      refine (lintegral_mono hpt).trans ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (hL_int.const_mul _)
        (ae_of_all _ fun v ↦ mul_nonneg hc_nn (mul_nonneg (hf_nn s hs0 v) (by positivity))),
        integral_const_mul, show 2 * rPi * C * M ^ 2 = 2 * rPi * C * M * M by ring]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hL_le hc_nn)
    refine lt_of_le_of_lt (setLIntegral_mono_ae' measurableSet_Icc (ae_of_all _ hsl)) ?_
    rw [setLIntegral_const, Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hΦq_int : Integrable (fun p : ℝ × R3 ↦ Φg p - Φl p) (μT.prod volume) := hΦg_int.sub hΦl_int
  have hf_phi_int (t : ℝ) (ht : t ∈ Icc t₁ t₂) : Integrable (fun v ↦ f t v * φ v) volume :=
    ((hL13 t ht).1.const_mul (2 * C)).mono' ((meas_slice hf_meas t).mul hφ).aestronglyMeasurable
      (ae_of_all _ fun v ↦ by
        have ht0 : 0 ≤ t := ht₁.trans ht.1
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn t ht0 v)]
        have h1 := mul_le_mul_of_nonneg_left (hφ_bdd v) (hf_nn t ht0 v)
        have h2 : 1 + ‖v‖ ^ 2 ≤ 2 * (1 + ‖v‖ ^ 3) := by
          nlinarith [sq_nonneg (‖v‖ - 1), norm_nonneg v]
        nlinarith [mul_nonneg hC (hf_nn t ht0 v)])
  have hdiff_v (v) : f t₂ v * φ v - f t₁ v * φ v = ∫ s in Icc t₁ t₂, (Φg (s, v) - Φl (s, v)) := by
    obtain ⟨_, _, heq1⟩ := hmild t₁ (mem_insert t₁ _) v
    obtain ⟨hg2, hl2, heq2⟩ := hmild t₂ (mem_insert_of_mem t₁ rfl) v
    have hQ : IntegrableOn (fun s ↦ collOp α (f s) (f s) v) (Icc 0 t₂) volume :=
      (hg2.sub hl2).congr_fun (fun s _ ↦ by
        dsimp only [Pi.sub_apply]; rw [inelasticCollisionOp_def]; ring) measurableSet_Icc
    rw [← sub_mul, show f t₂ v - f t₁ v = ∫ s in Icc t₁ t₂, collOp α (f s) (f s) v by
      rw [heq2, heq1, add_sub_add_left_eq_sub, ← intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht₁).mpr (hQ.mono_set
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht₁₂))))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht₁₂).mpr (hQ.mono_set
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ht₁)))), add_sub_cancel_left,
        intervalIntegral.integral_of_le ht₁₂, integral_Icc_eq_integral_Ioc], ← integral_mul_const]
    exact setIntegral_congr_fun measurableSet_Icc fun s _ ↦ by
      dsimp only [Φg, Φl]; rw [inelasticCollisionOp_def]; ring
  rw [← integral_sub (hf_phi_int t₂ ⟨ht₁₂, le_rfl⟩) (hf_phi_int t₁ ⟨le_rfl, ht₁₂⟩),
    show (fun v ↦ f t₂ v * φ v - f t₁ v * φ v) = fun v ↦ ∫ s in Icc t₁ t₂, (Φg (s, v) -
      Φl (s, v)) from funext hdiff_v, ← integral_prod_symm _ hΦq_int, integral_prod _ hΦq_int,
    integral_prod _ h4_int, ← integral_const_mul]; refine integral_congr_ae <| by
    filter_upwards [hgain_q.prod_right_ae, hloss_q.prod_right_ae] with s hgs hls
    obtain ⟨_, _, heval⟩ := integral_inelasticCollisionOp_self_mul_of_integrable hα
      (meas_slice hf_meas s) hφ (hgs.congr (ae_of_all _ fun _ ↦ by ring))
      (hls.congr (ae_of_all _ fun _ ↦ by ring))
    rw [show (fun v ↦ Φg (s, v) - Φl (s, v)) = fun v ↦ collOp α (f s) (f s) v * φ v from funext
      fun _ ↦ by dsimp only [Φg, Φl]; rw [inelasticCollisionOp_def]; ring, heval]
    congr 1; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
/-! ### 2. Conservation Laws, Energy Dissipation, and Propagated Normalization -/
namespace IsInelasticBoltzmannSolution
variable {α : ℝ} {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ}
/-- Borel measurability of the velocity slice `f t` at any time `t : ℝ`. -/
theorem measurable_time_slice (h : IsInelasticBoltzmannSolution α f₀ f) (t : ℝ) :
    Measurable (f t) := meas_slice h.measurable t
/-- `L¹₂` integrability of `v ↦ f t v * (1 + ‖v‖ ^ 2)` for `t ≥ 0`. -/
theorem integrable_L1_2 (h : IsInelasticBoltzmannSolution α f₀ f) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun v ↦ f t v * (1 + ‖v‖ ^ 2)) volume :=
  let ⟨_, _, hbd⟩ := h.bdd_L1_2 t ht; (hbd t ⟨ht, le_rfl⟩).1
/-- `L¹` integrability of `f t` for `t ≥ 0`. -/
theorem integrable (h : IsInelasticBoltzmannSolution α f₀ f) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (f t) volume := (h.integrable_L1_2 ht).mono'
  (h.measurable_time_slice t).aestronglyMeasurable (ae_of_all _ fun v ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (h.nonneg t ht v)]
    nlinarith [h.nonneg t ht v, sq_nonneg ‖v‖])
/-- Integrability of the kinetic-energy density `v ↦ f t v * ‖v‖ ^ 2` for `t ≥ 0`. -/
theorem integrable_mul_norm_sq (h : IsInelasticBoltzmannSolution α f₀ f) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun v ↦ f t v * ‖v‖ ^ 2) volume := (h.integrable_L1_2 ht).mono'
  ((h.measurable_time_slice t).mul (continuous_norm.pow 2).measurable).aestronglyMeasurable
  (ae_of_all _ fun v ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h.nonneg t ht v) (sq_nonneg _))]
    nlinarith [h.nonneg t ht v])
/-- Integrability of `v ↦ f t v * ‖v‖` for `t ≥ 0`. -/
theorem integrable_mul_norm (h : IsInelasticBoltzmannSolution α f₀ f) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun v ↦ f t v * ‖v‖) volume := (h.integrable_L1_2 ht).mono'
  ((h.measurable_time_slice t).mul continuous_norm.measurable).aestronglyMeasurable (ae_of_all _
    fun v ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h.nonneg t ht v) (norm_nonneg _))]
               nlinarith [h.nonneg t ht v, sq_nonneg (‖v‖ - 1)])
/-- Integrability of the `i`-th momentum density `v ↦ f t v * v i` for `t ≥ 0`. -/
theorem integrable_mul_coord (h : IsInelasticBoltzmannSolution α f₀ f) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin 3) : Integrable (fun v ↦ f t v * v i) volume :=
  (h.integrable_mul_norm ht).mono' ((h.measurable_time_slice t).mul
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).measurable).aestronglyMeasurable (ae_of_all _
      fun v ↦ by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.nonneg t ht v)]
                 exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v i) (h.nonneg t ht v))
/-- Conservation of total mass `∫ v, f t v = ∫ v, f₀ v` for `t ≥ 0`. -/
theorem integral_eq_init (h : IsInelasticBoltzmannSolution α f₀ f) {t : ℝ} (ht : 0 ≤ t) :
    (∫ v, f t v) = ∫ v, f₀ v := by
  have hw := (h.weak_quad_eq le_rfl ht (φ := fun _ ↦ (1 : ℝ)) measurable_const
    ⟨1, zero_le_one, fun v ↦ by rw [abs_one, one_mul]; linarith [sq_nonneg ‖v‖]⟩ (by simp)).2
  simp only [mul_one, add_sub_cancel_right, sub_self, mul_zero, integral_zero, h.init] at hw
  linarith
/-- Conservation of bulk momentum `∫ v, f t v * v i = ∫ v, f₀ v * v i` for `t ≥ 0`. -/
theorem integral_mul_coord_eq_init (h : IsInelasticBoltzmannSolution α f₀ f) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin 3) : (∫ v, f t v * v i) = ∫ v, f₀ v * v i := by
  have hzero (q : Q4) : dQ(α, fun v : R3 ↦ v i, q) = 0 := by
    have hsum := congrArg (fun w : R3 ↦ w i) (inelasticPostVel_add_star α qV1(q) qV2(q) qN(q))
    simp only [PiLp.add_apply] at hsum; linarith
  have hw := (h.weak_quad_eq le_rfl ht (φ := fun v : R3 ↦ v i)
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).measurable ⟨1, zero_le_one, fun v ↦ by
      have hv : |v i| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
      nlinarith [sq_nonneg (‖v‖ - 1)]⟩ (by simp_rw [hzero]; simp)).2
  simp only [hzero, mul_zero, integral_zero, h.init] at hw; linarith
/-- Monotonicity (dissipation) of kinetic energy on `0 ≤ t₁ ≤ t₂` for `0 ≤ α ≤ 1`. -/
theorem integral_mul_norm_sq_mono (h : IsInelasticBoltzmannSolution α f₀ f) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    (∫ v, f t₂ v * ‖v‖ ^ 2) ≤ ∫ v, f t₁ v * ‖v‖ ^ 2 := by
  have hle_pt (q : Q4) : dQ(α, fun v : R3 ↦ ‖v‖ ^ 2, q) ≤ 0 := by
    linarith [norm_sq_inelasticPostVel_add_star_le hα0 hα1 qV1(q) qV2(q)
      (mem_sphere_zero_iff_norm.mp q.2.2.2)]
  have hw := (h.weak_quad_eq ht₁ ht₁₂ (φ := fun v : R3 ↦ ‖v‖ ^ 2) (continuous_norm.pow 2).measurable
    ⟨1, zero_le_one, fun v ↦ by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith⟩
    (by simp_rw [fun q ↦ max_eq_right (hle_pt q)]; simp)).2
  have hnonpos : ∫ q : Q4, wQ(f, q) * dQ(α, fun v : R3 ↦ ‖v‖ ^ 2, q) ∂μQ(t₁, t₂) ≤ 0 :=
    integral_nonpos_of_ae <| by
      filter_upwards [(Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_fst)).mpr
        ((ae_restrict_mem measurableSet_Icc).mono fun _ hs ↦ ae_of_all _ fun _ ↦ hs)] with q hq
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg (abs_nonneg _)
        (h.nonneg q.1 (ht₁.trans hq.1) _)) (h.nonneg q.1 (ht₁.trans hq.1) _)) (hle_pt q)
  linarith
/-- Kinetic energy at time `t ≥ 0` does not exceed the initial kinetic energy (`0 ≤ α ≤ 1`). -/
theorem integral_mul_norm_sq_le_init (h : IsInelasticBoltzmannSolution α f₀ f) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {t : ℝ} (ht : 0 ≤ t) : (∫ v, f t v * ‖v‖ ^ 2) ≤ ∫ v, f₀ v * ‖v‖ ^ 2 := by
  simpa [h.init] using h.integral_mul_norm_sq_mono hα0 hα1 le_rfl ht
/-- Membership of `f t` in `L¹₂(ℝ³)` for `t ≥ 0`. -/
theorem memWeightedLp_one_two (h : IsInelasticBoltzmannSolution α f₀ f) {t : ℝ} (ht : 0 ≤ t) :
    MemWeightedLp 1 2 (f t) := by rw [memWeightedLp_iff, memLp_one_iff_integrable]; (
  simpa only [japaneseWeight_two] using h.integrable_L1_2 ht)
/-- Membership of `f t` in `L¹₀(ℝ³)` for `t ≥ 0`. -/
theorem memWeightedLp_one_zero (h : IsInelasticBoltzmannSolution α f₀ f) {t : ℝ} (ht : 0 ≤ t) :
    MemWeightedLp 1 0 (f t) := (h.memWeightedLp_one_two ht).mono_exponent (by norm_num)
private lemma weightedLpNorm_one_eq (h : IsInelasticBoltzmannSolution α f₀ f) {t : ℝ} (ht : 0 ≤ t)
    {s : ℝ} (hs : Integrable (fun v ↦ f t v * japaneseWeight s v) volume) :
    weightedLpNorm 1 s (f t) = ∫ v, f t v * japaneseWeight s v := by
  have hnn (v) : 0 ≤ f t v * japaneseWeight s v :=
    mul_nonneg (h.nonneg t ht v) (japaneseWeight_pos s v).le
  rw [weightedLpNorm_def, eLpNorm_one_eq_lintegral_eNorm hs.aestronglyMeasurable,
    show (fun v ↦ ‖f t v * japaneseWeight s v‖ₑ) = fun v ↦ ofR (f t v * japaneseWeight s v) from
      funext fun v ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn v)],
    ← ofReal_integral_eq_lintegral_ofReal hs (ae_of_all _ hnn),
    ENNReal.toReal_ofReal (integral_nonneg hnn)]
/-- Unit mass propagation `∫ v, f t v = 1` for normalized initial data. -/
theorem integral_eq_one (h : IsInelasticBoltzmannSolution α f₀ f) (h₀ : IsNormalizedInitialDatum f₀)
    {t : ℝ} (ht : 0 ≤ t) : (∫ v, f t v) = 1 := (h.integral_eq_init ht).trans h₀.integral_eq_one
/-- Exact propagated `L¹₀` norm `weightedLpNorm 1 0 (f t) = 1` for normalized initial data. -/
theorem weightedLpNorm_one_zero_eq_one (h : IsInelasticBoltzmannSolution α f₀ f)
    (h₀ : IsNormalizedInitialDatum f₀) {t : ℝ} (ht : 0 ≤ t) : weightedLpNorm 1 0 (f t) = 1 := by
  rw [h.weightedLpNorm_one_eq ht (by simpa [japaneseWeight_zero_left] using h.integrable ht)]
  simpa only [japaneseWeight_zero_left, mul_one] using h.integral_eq_one h₀ ht
/-- Zero bulk momentum propagation `∫ v, f t v * v i = 0` for normalized initial data. -/
theorem integral_mul_coord_eq_zero (h : IsInelasticBoltzmannSolution α f₀ f)
    (h₀ : IsNormalizedInitialDatum f₀) {t : ℝ} (ht : 0 ≤ t) (i : Fin 3) : (∫ v, f t v * v i) = 0 :=
  (h.integral_mul_coord_eq_init ht i).trans (h₀.integral_mul_coord_eq_zero i)
/-- Propagated kinetic-energy bound `∫ v, f t v * ‖v‖ ^ 2 ≤ 1` for `0 ≤ α ≤ 1`. -/
theorem integral_mul_norm_sq_le_one (h : IsInelasticBoltzmannSolution α f₀ f)
    (h₀ : IsNormalizedInitialDatum f₀) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    (∫ v, f t v * ‖v‖ ^ 2) ≤ 1 :=
  (h.integral_mul_norm_sq_le_init hα0 hα1 ht).trans_eq h₀.integral_mul_norm_sq_eq_one
/-- Propagated `L¹₂` norm bound `weightedLpNorm 1 2 (f t) ≤ 2` for `0 ≤ α ≤ 1`. -/
theorem weightedLpNorm_one_two_le_two (h : IsInelasticBoltzmannSolution α f₀ f)
    (h₀ : IsNormalizedInitialDatum f₀) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    weightedLpNorm 1 2 (f t) ≤ 2 := by
  rw [h.weightedLpNorm_one_eq ht (by simpa only [japaneseWeight_two] using h.integrable_L1_2 ht),
    show (fun v ↦ f t v * japaneseWeight 2 v) = fun v ↦ f t v + f t v * ‖v‖ ^ 2 from funext
      fun v ↦ by rw [japaneseWeight_two]; ring,
    integral_add (h.integrable ht) (h.integrable_mul_norm_sq ht), h.integral_eq_one h₀ ht]
  linarith [h.integral_mul_norm_sq_le_one h₀ hα0 hα1 ht]
/-- Propagated first-moment bound `∫ v, f t v * ‖v‖ ≤ 1` for `0 ≤ α ≤ 1`. -/
theorem integral_mul_norm_le_one (h : IsInelasticBoltzmannSolution α f₀ f)
    (h₀ : IsNormalizedInitialDatum f₀) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    (∫ v, f t v * ‖v‖) ≤ 1 := by
  have hsum : Integrable (fun v ↦ f t v + f t v * ‖v‖ ^ 2) volume :=
    (h.integrable ht).add (h.integrable_mul_norm_sq ht)
  have hle := integral_mono (h.integrable_mul_norm ht) (hsum.const_mul (1 / 2))
    fun v ↦ by nlinarith [h.nonneg t ht v, sq_nonneg (‖v‖ - 1)]
  rw [integral_const_mul, integral_add (h.integrable ht) (h.integrable_mul_norm_sq ht),
    h.integral_eq_one h₀ ht] at hle; linarith [h.integral_mul_norm_sq_le_one h₀ hα0 hα1 ht]
end IsInelasticBoltzmannSolution
/-! ### 3. Kinetic Energy and Cooling Time -/
/-- Total kinetic energy `𝓔(t) = ∫ v, f(t, v) * ‖v‖ ^ 2`. -/
def kineticEnergy (f : ℝ → R3 → ℝ) (t : ℝ) : ℝ := ∫ v, f t v * ‖v‖ ^ 2
/-- Definitional expansion of `kineticEnergy`. -/
theorem kineticEnergy_def (f : ℝ → R3 → ℝ) (t : ℝ) : kineticEnergy f t = ∫ v, f t v * ‖v‖ ^ 2 := rfl
/-- Evaluation formula for `kineticEnergy`. -/
@[simp, grind =] theorem kineticEnergy_apply (f : ℝ → R3 → ℝ) (t : ℝ) :
    kineticEnergy f t = ∫ v, f t v * ‖v‖ ^ 2 := rfl
/-- Nonnegativity of `kineticEnergy f t` when `0 ≤ f t`. -/
theorem kineticEnergy_nonneg {f : ℝ → R3 → ℝ} {t : ℝ} (hf : ∀ v, 0 ≤ f t v) :
    0 ≤ kineticEnergy f t := integral_nonneg fun v ↦ mul_nonneg (hf v) (sq_nonneg _)
/-- Monotonicity (`AntitoneOn`) of `kineticEnergy f` on `[0, ∞)` for `0 ≤ α ≤ 1`. -/
theorem IsInelasticBoltzmannSolution.kineticEnergy_antitoneOn {α : ℝ} {f₀ : R3 → ℝ}
    {f : ℝ → R3 → ℝ} (h : IsInelasticBoltzmannSolution α f₀ f) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    AntitoneOn (kineticEnergy f) (Ici 0) := fun _ ht₁ _ _ ht₁₂ ↦
  h.integral_mul_norm_sq_mono hα0 hα1 ht₁ ht₁₂
/-- Cooling time `T_c = inf {T ≥ 0 | ∀ t > T, 𝓔(t) = 0}` valued in `ℝ≥0∞`. -/
def coolingTime (f : ℝ → R3 → ℝ) : ℝ≥0∞ :=
  sInf {T : ℝ≥0∞ | ∀ t : ℝ, 0 ≤ t → T < ofR t → kineticEnergy f t = 0}
/-- Definitional expansion of `coolingTime`. -/
theorem coolingTime_def (f : ℝ → R3 → ℝ) : coolingTime f =
    sInf {T : ℝ≥0∞ | ∀ t : ℝ, 0 ≤ t → T < ofR t → kineticEnergy f t = 0} := rfl
/-- Supremum formula `T_c = sup {S ≥ 0 | ∀ 0 ≤ t < S, 𝓔(t) > 0}` for antitone nonneg energy. -/
theorem coolingTime_eq_sSup {f : ℝ → R3 → ℝ} (hnn : ∀ t ≥ 0, 0 ≤ kineticEnergy f t)
    (hant : AntitoneOn (kineticEnergy f) (Ici 0)) : coolingTime f =
      sSup {S : ℝ≥0∞ | ∀ t : ℝ, 0 ≤ t → ofR t < S → 0 < kineticEnergy f t} := by
  refine le_antisymm (not_lt.mp fun hlt ↦ ?_) (sSup_le fun S hS ↦ le_sInf fun T hT ↦
    not_lt.mp fun hTS ↦ let ⟨u, hu0, hTu, huS⟩ := ENNReal.lt_iff_exists_real_btwn.mp hTS
      (hS u hu0 huS).ne' (hT u hu0 hTu))
  obtain ⟨u, hu0, hAu, huB⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
  rcases eq_or_lt_of_le (hnn u hu0) with he0 | hpos
  · exact huB.not_ge (sInf_le fun t ht hut ↦ le_antisymm ((hant hu0 ht (not_lt.mp fun hlt ↦
      hut.not_ge (ENNReal.ofReal_le_ofReal hlt.le))).trans_eq he0.symm) (hnn t ht))
  · exact hAu.not_ge (le_sSup fun t ht htu ↦ hpos.trans_le (hant ht hu0 (not_lt.mp fun hlt ↦
      htu.not_ge (ENNReal.ofReal_le_ofReal hlt.le))))
/-- Infinite cooling time `coolingTime f = ⊤` whenever `kineticEnergy f t > 0` for all `t > 0`. -/
theorem coolingTime_eq_top_of_pos {f : ℝ → R3 → ℝ} (hpos : ∀ t > 0, 0 < kineticEnergy f t) :
    coolingTime f = ⊤ := eq_top_iff.mpr <| le_sInf fun T hT ↦ not_lt.mp fun hlt ↦ by
  obtain ⟨u, hu0, hTu, _⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
  exact (hpos (u + 1) (by linarith)).ne' (hT (u + 1) (by linarith)
    (hTu.trans ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))))
/-! ### 4. Concrete 3D Normalized Maxwellian Stationary Solution Witness (`α = 1`) -/
/-- Unit-mass, zero-momentum, unit-energy 3D Maxwellian `M(v) = (3/(2π))^{3/2} exp(-(3/2)‖v‖²)`. -/
def unitNormalizedMaxwellian (v : R3) : ℝ :=
  (3 / (2 * rPi)) ^ (3 / 2 : ℝ) * rExp (-(3 / 2) * ‖v‖ ^ 2)
local notation "uMaxw" => unitNormalizedMaxwellian
/-- Definitional expansion of `unitNormalizedMaxwellian`. -/
theorem unitNormalizedMaxwellian_def (v : R3) :
    uMaxw v = (3 / (2 * rPi)) ^ (3 / 2 : ℝ) * rExp (-(3 / 2) * ‖v‖ ^ 2) := rfl
/-- Evaluation formula for `unitNormalizedMaxwellian`. -/
@[simp, grind =] theorem unitNormalizedMaxwellian_apply (v : R3) :
    uMaxw v = (3 / (2 * rPi)) ^ (3 / 2 : ℝ) * rExp (-(3 / 2) * ‖v‖ ^ 2) := rfl
/-- Strict positivity of `unitNormalizedMaxwellian`. -/
theorem unitNormalizedMaxwellian_pos (v : R3) : 0 < uMaxw v := by
  rw [unitNormalizedMaxwellian_def]; positivity
/-- Continuity of `unitNormalizedMaxwellian`. -/
theorem continuous_unitNormalizedMaxwellian : Continuous uMaxw := by
  unfold unitNormalizedMaxwellian; fun_prop
/-- Borel measurability of `unitNormalizedMaxwellian`. -/
theorem measurable_unitNormalizedMaxwellian : Measurable uMaxw :=
  continuous_unitNormalizedMaxwellian.measurable
private lemma integral_sq_gaussian :
    (∫ x : ℝ, x ^ 2 * rExp (-(3 / 2 : ℝ) * x ^ 2)) = (1 / 3) * √(2 * rPi / 3) := by
  let b : ℝ := 3 / 2; let v : ℝ → ℝ := fun x ↦ -(1 / (2 * b)) * rExp (-b * x ^ 2)
  have hv (x : ℝ) : HasDerivAt v (x * rExp (-b * x ^ 2)) x :=
    (((by simpa [mul_assoc, mul_comm, mul_left_comm] using ((hasDerivAt_pow 2 x).const_mul (-b)) :
      HasDerivAt (fun t : ℝ ↦ -b * t ^ 2) (-2 * b * x) x).exp).const_mul (-(1 / (2 * b))))
      |>.congr_deriv (by dsimp only [b]; ring)
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ ↦ hasDerivAt_id x)
    (fun x _ ↦ hv x) ((integrable_rpow_mul_exp_neg_mul_sq (b := b) (by norm_num) (s := 2)
      (by norm_num)).congr (ae_of_all _ fun x ↦ by
        dsimp only [Pi.mul_apply, id_eq]; rw [Real.rpow_two]; ring))
    (((integrable_exp_neg_mul_sq (b := b) (by norm_num)).const_mul (-(1 / (2 * b)))).congr
      (ae_of_all _ fun x ↦ by simp [v]))
    (((integrable_mul_exp_neg_mul_sq (b := b) (by norm_num)).const_mul (-(1 / (2 * b)))).congr
      (ae_of_all _ fun x ↦ by simp [v]; ring))
  rw [show (∫ x : ℝ, x ^ 2 * rExp (-(3 / 2 : ℝ) * x ^ 2)) = ∫ x : ℝ, id x * (x * rExp (-b * x ^ 2))
    from integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only [id_eq, b]; ring), hibp]
  simp only [one_mul, v, integral_const_mul, integral_gaussian b, b]
  rw [show rPi / (3 / 2 : ℝ) = 2 * rPi / 3 by ring]; ring
private lemma integral_mul_gaussian : (∫ x : ℝ, x * rExp (-(3 / 2 : ℝ) * x ^ 2)) = 0 := by
  have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    measurableEmbedding_neg (fun x : ℝ ↦ x * rExp (-(3 / 2 : ℝ) * x ^ 2))
  simp only [neg_sq, neg_mul, integral_neg] at hneg
  linarith [show (∫ x : ℝ, x * rExp (-(3 / 2 : ℝ) * x ^ 2)) = ∫ x : ℝ, x * rExp (-(3 / 2 * x ^ 2))
    from integral_congr_ae (ae_of_all _ fun x ↦ by ring_nf)]
private lemma maxw_const_cube : (3 / (2 * rPi)) ^ (3 / 2 : ℝ) * √(2 * rPi / 3) ^ 3 = 1 := by
  rw [show (3 / (2 * rPi)) ^ (3 / 2 : ℝ) = √(3 / (2 * rPi)) ^ 3 by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num,
    ← mul_pow, ← Real.sqrt_mul (by positivity),
    show 3 / (2 * rPi) * (2 * rPi / 3) = 1 by field_simp [Real.pi_pos.ne'], Real.sqrt_one, one_pow]
/-- `unitNormalizedMaxwellian` satisfies all normalized initial-datum conditions. -/
theorem isNormalizedInitialDatum_unitNormalizedMaxwellian : IsNormalizedInitialDatum uMaxw := by
  let c : ℝ := (3 / (2 * rPi)) ^ (3 / 2 : ℝ); let g : ℝ → ℝ := fun x ↦ rExp (-(3 / 2 : ℝ) * x ^ 2)
  have hg_int : Integrable g volume := integrable_exp_neg_mul_sq (by norm_num)
  have hg_eval : (∫ x : ℝ, g x) = √(2 * rPi / 3) := by
    simpa [g, show rPi / (3 / 2 : ℝ) = 2 * rPi / 3 by ring] using integral_gaussian (3 / 2 : ℝ)
  have hme := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding
  have hfac (x : Fin 3 → ℝ) : uMaxw (WithLp.toLp 2 x) = c * ∏ i : Fin 3, g (x i) := by
    rw [unitNormalizedMaxwellian_def, PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs, Finset.mul_sum, Real.exp_sum, c, g]
  have h1d (ψ : ℝ → ℝ) (hψ : Integrable (fun x ↦ ψ x * g x) volume) (i : Fin 3) :
      Integrable (fun v : R3 ↦ uMaxw v * ψ (v i)) volume ∧
      (∫ v : R3, uMaxw v * ψ (v i)) = c * ((∫ x : ℝ, ψ x * g x) * √(2 * rPi / 3) ^ 2) := by
    let ψi : Fin 3 → ℝ → ℝ := fun j t ↦ if j = i then ψ t * g t else g t; have hpt (x : Fin 3 → ℝ) :
        uMaxw (WithLp.toLp 2 x) * ψ ((WithLp.toLp 2 x) i) = c * ∏ j : Fin 3, ψi j (x j) := by
      rw [hfac x]; fin_cases i <;> simp [Fin.prod_univ_three, ψi] <;> ring
    refine ⟨((PiLp.volume_preserving_toLp (Fin 3)).integrable_comp_emb hme).mp (by
      rw [volume_pi]; simpa only [Function.comp_def, hpt] using (Integrable.fintype_prod (f := ψi)
        fun j ↦ by dsimp only [ψi]; split_ifs <;> assumption).const_mul c), ?_⟩
    rw [← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp hme (fun v ↦ uMaxw v * ψ (v i))]
    simp_rw [hpt]; rw [integral_const_mul, integral_fintype_prod_volume_eq_prod ψi]; congr 1
    fin_cases i <;> simp [Fin.prod_univ_three, ψi, hg_eval] <;> ring
  have hm := h1d (fun _ ↦ 1) (by simpa only [one_mul] using hg_int) 0
  have hsq (i : Fin 3) : Integrable (fun v : R3 ↦ uMaxw v * (v i) ^ 2) volume ∧
      (∫ v : R3, uMaxw v * (v i) ^ 2) = 1 / 3 := by
    obtain ⟨hi, hev⟩ := h1d (fun t ↦ t ^ 2) ((integrable_rpow_mul_exp_neg_mul_sq (b := 3 / 2)
      (by norm_num) (s := 2) (by norm_num)).congr (ae_of_all _ fun x ↦ by
        dsimp only [g]; rw [Real.rpow_two])) i
    refine ⟨hi, hev.trans ?_⟩
    rw [show (∫ x : ℝ, x ^ 2 * g x) = (1 / 3) * √(2 * rPi / 3) from integral_sq_gaussian,
      show c * (1 / 3 * √(2 * rPi / 3) * √(2 * rPi / 3) ^ 2) =
        (1 / 3) * (c * √(2 * rPi / 3) ^ 3) by ring, maxw_const_cube, mul_one]
  have hsum_fn : (fun v : R3 ↦ uMaxw v * ‖v‖ ^ 2) = fun v ↦
      (uMaxw v * (v 0) ^ 2 + uMaxw v * (v 1) ^ 2) + uMaxw v * (v 2) ^ 2 := funext fun v ↦ by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs]; ring
  have h01 := (hsq 0).1.add (hsq 1).1
  refine ⟨measurable_unitNormalizedMaxwellian, fun v ↦ (unitNormalizedMaxwellian_pos v).le,
    by simpa only [mul_one] using hm.1, ?_, fun i ↦ ?_, hsum_fn ▸ h01.add (hsq 2).1, ?_⟩
  · have h := hm.2; simp only [mul_one, one_mul, hg_eval] at h; rw [h, ← pow_succ', maxw_const_cube]
  · simpa only [id_eq, show (∫ x : ℝ, x * g x) = 0 from integral_mul_gaussian, zero_mul,
      mul_zero] using (h1d id ((integrable_mul_exp_neg_mul_sq (b := 3 / 2) (by norm_num)).congr
        (ae_of_all _ fun _ ↦ rfl)) i).2
  · have h1 := integral_add h01 (hsq 2).1; have h2 := integral_add (hsq 0).1 (hsq 1).1
    rw [hsum_fn]; dsimp only [Pi.add_apply] at h1 h2; rw [h1, h2, (hsq 0).2, (hsq 1).2, (hsq 2).2]
    norm_num
/-- Weighted `L^∞_s` membership of `unitNormalizedMaxwellian` for every `s : ℝ`. -/
theorem memWeightedLp_top_unitNormalizedMaxwellian (s : ℝ) : MemWeightedLp ⊤ s uMaxw := by
  rw [memWeightedLp_iff]; let k : ℕ := Nat.ceil (max (s / 2) 0)
  let B : ℝ := (3 / (2 * rPi)) ^ (3 / 2 : ℝ) * (2 / 3) ^ k * (k.factorial : ℝ) * rExp (3 / 2)
  refine memLp_top_of_bound (continuous_unitNormalizedMaxwellian.mul
    (continuous_japaneseWeight s)).aestronglyMeasurable B (ae_of_all _ fun v ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (unitNormalizedMaxwellian_pos v)
    (japaneseWeight_pos s v)), unitNormalizedMaxwellian_def, japaneseWeight_def]
  have hpow : (1 + ‖v‖ ^ 2) ^ (s / 2) ≤ (1 + ‖v‖ ^ 2) ^ k :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖v‖])
      ((le_max_left _ _).trans (Nat.le_ceil _))).trans_eq (Real.rpow_natCast _ k)
  have hle1 : ((3 / 2 : ℝ) * (1 + ‖v‖ ^ 2)) ^ k ≤ (k.factorial : ℝ) * rExp ((3 / 2) *
      (1 + ‖v‖ ^ 2)) := ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp
    (Real.pow_div_factorial_le_exp ((3 / 2 : ℝ) * (1 + ‖v‖ ^ 2)) (by positivity) k)).trans_eq
      (mul_comm _ _)
  have hle2 : (1 + ‖v‖ ^ 2) ^ k ≤
      (2 / 3 : ℝ) ^ k * (k.factorial : ℝ) * rExp ((3 / 2) * (1 + ‖v‖ ^ 2)) := by
    rw [mul_pow] at hle1; have hmul := mul_le_mul_of_nonneg_left hle1
      (show (0 : ℝ) ≤ (2 / 3 : ℝ) ^ k by positivity)
    rw [← mul_assoc, ← mul_pow, show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, one_pow,
      one_mul] at hmul; linarith
  refine (mul_le_mul_of_nonneg_left (hpow.trans hle2) (by positivity)).trans_eq ?_
  dsimp only [B]; rw [show rExp (3 / 2 : ℝ) = rExp (-(3 / 2) * ‖v‖ ^ 2 + (3 / 2) * (1 + ‖v‖ ^ 2)) by
    congr 1; ring, Real.exp_add]; ring
/-- Integrability of `v ↦ M v * log (M v)` for `unitNormalizedMaxwellian`. -/
theorem integrable_mul_log_unitNormalizedMaxwellian :
    Integrable (fun v ↦ uMaxw v * Real.log (uMaxw v)) volume :=
  (integrable_mul_log_of_memWeightedLp_top measurable_unitNormalizedMaxwellian
    (fun v ↦ (unitNormalizedMaxwellian_pos v).le)
    isNormalizedInitialDatum_unitNormalizedMaxwellian.memWeightedLp_one_two
    (memWeightedLp_top_unitNormalizedMaxwellian 0)).1
private lemma maxw_preVel_one_mul (v₁ w : R3) {n : R3} (hn : ‖n‖ = 1) :
    uMaxw (preVStar 1 v₁ w n) * uMaxw (preV 1 v₁ w n) = uMaxw w * uMaxw v₁ := by
  have hene : ‖postV 1 v₁ w n‖ ^ 2 + ‖postVStar 1 v₁ w n‖ ^ 2 = ‖v₁‖ ^ 2 + ‖w‖ ^ 2 := by
    have hsub := norm_sq_inelasticPostVel_add_star_sub 1 v₁ w hn
    rw [show -((1 - (1 : ℝ) ^ 2) / 2) * ⟪v₁ - w, n⟫_ℝ ^ 2 = 0 by ring] at hsub; linarith
  rw [(preVel_one_eq v₁ w n).1, (preVel_one_eq v₁ w n).2, unitNormalizedMaxwellian_def,
    unitNormalizedMaxwellian_def, unitNormalizedMaxwellian_def, unitNormalizedMaxwellian_def,
    mul_mul_mul_comm, ← Real.exp_add, mul_mul_mul_comm _ (rExp _), ← Real.exp_add]
  congr 2; linarith
/-- Elastic detailed balance: `Q⁺(M, M)(v₁) = M(v₁) * L(M)(v₁)` at `α = 1`. -/
theorem inelasticGainOp_one_unitNormalizedMaxwellian (v₁ : R3) :
    gainOp 1 uMaxw uMaxw v₁ = uMaxw v₁ * lossF uMaxw v₁ := by
  have hpt (p : R3 × S2) : |⟪v₁ - p.1, p.2.1⟫_ℝ| * uMaxw (preVStar 1 v₁ p.1 p.2.1) *
      uMaxw (preV 1 v₁ p.1 p.2.1) = (|⟪v₁ - p.1, p.2.1⟫_ℝ| * uMaxw p.1) * uMaxw v₁ := by
    rw [mul_assoc, maxw_preVel_one_mul v₁ p.1 (mem_sphere_zero_iff_norm.mp p.2.2)]; ring
  have hnorm_int : Integrable (fun w : R3 ↦ (‖v₁‖ + ‖w‖) * uMaxw w) volume :=
    ((isNormalizedInitialDatum_unitNormalizedMaxwellian.integrable.const_mul ‖v₁‖).add
      isNormalizedInitialDatum_unitNormalizedMaxwellian.integrable_mul_norm).congr
      (ae_of_all _ fun _ ↦ by dsimp only [Pi.add_apply]; ring)
  have hint_prod : Integrable (fun p : R3 × S2 ↦ |⟪v₁ - p.1, p.2.1⟫_ℝ| * uMaxw p.1)
      (volume.prod μS) :=
    (hnorm_int.mul_prod (integrable_const (1 : ℝ))).mono' ((by fun_prop : Continuous fun p : R3 × S2
      ↦ |⟪v₁ - p.1, p.2.1⟫_ℝ|).mul (continuous_unitNormalizedMaxwellian.comp
      continuous_fst)).aestronglyMeasurable (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (unitNormalizedMaxwellian_pos p.1),
          mul_one]
        exact mul_le_mul_of_nonneg_right (((abs_real_inner_le_norm (v₁ - p.1) p.2.1).trans_eq (by
          rw [mem_sphere_zero_iff_norm.mp p.2.2, mul_one])).trans (norm_sub_le v₁ p.1))
          (unitNormalizedMaxwellian_pos p.1).le)
  rw [inelasticGainOp_def, show (1 / (2 * (1 : ℝ) ^ 2) : ℝ) = 1 / 2 by norm_num]; simp_rw [hpt]
  rw [integral_mul_const, integral_prod _ hint_prod, inelasticLossFreq_eq_sphere_integral]; ring
/-- Vanishing of the elastic collision operator `Q(M, M)(v₁) = 0` at `α = 1`. -/
theorem inelasticCollisionOp_one_unitNormalizedMaxwellian (v₁ : R3) : collOp 1 uMaxw uMaxw v₁ = 0 :=
  by rw [inelasticCollisionOp_def, inelasticGainOp_one_unitNormalizedMaxwellian, sub_self]
/-- Non-vacuity witness: the constant-in-time `unitNormalizedMaxwellian` is a full
`IsInelasticBoltzmannSolution` at `α = 1`. -/
theorem isInelasticBoltzmannSolution_one_unitNormalizedMaxwellian :
    IsInelasticBoltzmannSolution 1 uMaxw (fun _ ↦ uMaxw) := by
  have hM₀ : IsNormalizedInitialDatum uMaxw := isNormalizedInitialDatum_unitNormalizedMaxwellian
  have hM_L13 : Integrable (fun v : R3 ↦ uMaxw v * (1 + ‖v‖ ^ 3)) volume := by
    let c : ℝ := (3 / (2 * rPi)) ^ (3 / 2 : ℝ)
    refine (integrable_exp_neg_norm_sq_div_four.const_mul (4 * c)).mono'
      (continuous_unitNormalizedMaxwellian.mul (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun v ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (unitNormalizedMaxwellian_pos v) (by positivity)),
      unitNormalizedMaxwellian_def]
    have hexp := Real.pow_div_factorial_le_exp (‖v‖ ^ 2) (sq_nonneg ‖v‖) 2
    norm_num [Nat.factorial] at hexp; have h13 : 1 + ‖v‖ ^ 3 ≤ 4 * rExp (‖v‖ ^ 2) := by
      nlinarith [sq_nonneg (‖v‖ ^ 2 - ‖v‖ / 2), sq_nonneg (‖v‖ - 2 / 3),
        Real.one_le_exp (sq_nonneg ‖v‖)]
    calc c * rExp (-(3 / 2) * ‖v‖ ^ 2) * (1 + ‖v‖ ^ 3)
        ≤ c * rExp (-(3 / 2) * ‖v‖ ^ 2) * (4 * rExp (‖v‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left h13 (by positivity)
      _ = 4 * c * rExp (-(3 / 2) * ‖v‖ ^ 2 + ‖v‖ ^ 2) := by rw [Real.exp_add]; ring
      _ ≤ 4 * c * rExp (-(‖v‖ ^ 2) / 4) := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖v‖])) (by positivity)
  have hM_L12 : Integrable (fun v : R3 ↦ uMaxw v * (1 + ‖v‖ ^ 2)) volume ∧
      (∫ v, uMaxw v * (1 + ‖v‖ ^ 2)) = 2 := by
    rw [show (fun v : R3 ↦ uMaxw v * (1 + ‖v‖ ^ 2)) = fun v ↦ uMaxw v + uMaxw v * ‖v‖ ^ 2 from
      funext fun _ ↦ by ring]; exact ⟨hM₀.integrable.add hM₀.integrable_mul_norm_sq, by
      rw [integral_add hM₀.integrable hM₀.integrable_mul_norm_sq, hM₀.integral_eq_one,
        hM₀.integral_mul_norm_sq_eq_one]; norm_num⟩
  have hmild_all (t : ℝ) (_ : 0 ≤ t) (v : R3) :
      IntegrableOn (fun _ : ℝ ↦ gainOp 1 uMaxw uMaxw v) (Icc 0 t) volume ∧
      IntegrableOn (fun _ : ℝ ↦ lossF uMaxw v * uMaxw v) (Icc 0 t) volume ∧
      uMaxw v = uMaxw v + ∫ _ in (0 : ℝ)..t, collOp 1 uMaxw uMaxw v := by
    have hfin : volume (Icc (0 : ℝ) t) ≠ ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    exact ⟨integrableOn_const hfin, integrableOn_const hfin, by
      rw [inelasticCollisionOp_one_unitNormalizedMaxwellian]; simp⟩
  have hmeas_const : Measurable (Function.uncurry fun _ : ℝ ↦ uMaxw) :=
    (continuous_unitNormalizedMaxwellian.comp continuous_snd).measurable
  refine ⟨hmeas_const, fun _ _ v ↦ (unitNormalizedMaxwellian_pos v).le, fun _ ↦ rfl,
    fun _ _ ↦ ⟨2, by norm_num, fun _ _ ↦ ⟨hM_L12.1, hM_L12.2.le⟩⟩, hmild_all, ?_, ?_⟩
  · intro t₁ t₂ ht₁ ht₁₂ φ hφ ⟨C, hC, hφ_bdd⟩ _
    exact weak_quad_eq_of_mild_L1_3 (f := fun _ ↦ uMaxw) zero_lt_one hmeas_const
      (fun _ _ v ↦ (unitNormalizedMaxwellian_pos v).le) ht₁ ht₁₂
      (fun t ht v ↦ hmild_all t (by rcases ht with rfl | rfl <;> linarith) v)
      (integral_nonneg fun v ↦ mul_nonneg (unitNormalizedMaxwellian_pos v).le (by positivity))
      (fun _ _ ↦ ⟨hM_L13, le_rfl⟩) hφ hC hφ_bdd
  · intro _ T hT
    let K : ℝ := 8 * rPi * Real.log (1 + uMaxw 0)
    have hK_nn : 0 ≤ K := mul_nonneg (by positivity)
      (Real.log_nonneg (by linarith [unitNormalizedMaxwellian_pos (0 : R3)]))
    have hfinT : volume (Icc (0 : ℝ) T) ≠ ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    have hmaj : Integrable (fun p : ℝ × R3 ↦ (1 : ℝ) * (K * (uMaxw p.2 * (1 + ‖p.2‖ ^ 2))))
        ((volume.restrict (Icc 0 T)).prod volume) :=
      (integrableOn_const hfinT).mul_prod (hM_L12.1.const_mul K)
    have hmeas_log : Measurable fun p : ℝ × R3 ↦ (gainOp 1 uMaxw uMaxw p.2 +
        lossF uMaxw p.2 * uMaxw p.2) * Real.log (1 + uMaxw p.2) :=
      ((meas_gainOp 1 hmeas_const).add ((meas_lossF hmeas_const).mul hmeas_const)).mul
        (Real.measurable_log.comp (measurable_const.add hmeas_const))
    refine hmaj.mono' hmeas_log.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    have hv_pos := unitNormalizedMaxwellian_pos p.2
    have hloss_nn := inelasticLossFreq_nonneg (fun w ↦ (unitNormalizedMaxwellian_pos w).le) p.2
    have hlog_nn : 0 ≤ Real.log (1 + uMaxw p.2) := Real.log_nonneg (by linarith)
    have hlog_le : Real.log (1 + uMaxw p.2) ≤ Real.log (1 + uMaxw 0) :=
      Real.log_le_log (by positivity) (by
        have hexp : rExp (-(3 / 2) * ‖p.2‖ ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖p.2‖])
        rw [unitNormalizedMaxwellian_def, unitNormalizedMaxwellian_def, norm_zero]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          Real.exp_zero, mul_one]
        nlinarith [show (0 : ℝ) < (3 / (2 * rPi)) ^ (3 / 2 : ℝ) by positivity])
    have hloss_le : lossF uMaxw p.2 ≤ rPi * ((1 + ‖p.2‖) * 2) := by
      rw [inelasticLossFreq_def]; refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
      by_cases hint : Integrable (fun w ↦ ‖p.2 - w‖ * uMaxw w) volume
      · refine (integral_mono hint (hM_L12.1.const_mul (1 + ‖p.2‖)) fun w ↦ ?_).trans
          (by rw [integral_const_mul, hM_L12.2])
        have hw : ‖p.2 - w‖ ≤ (1 + ‖p.2‖) * (1 + ‖w‖ ^ 2) := (norm_sub_le p.2 w).trans (by
          nlinarith [sq_nonneg (‖w‖ - 1 / 2), norm_nonneg p.2, sq_nonneg ‖w‖])
        exact (mul_le_mul_of_nonneg_right hw (unitNormalizedMaxwellian_pos w).le).trans_eq (by ring)
      · rw [integral_undef hint]; positivity
    have hgain_eq : gainOp 1 uMaxw uMaxw p.2 = lossF uMaxw p.2 * uMaxw p.2 :=
      (inelasticGainOp_one_unitNormalizedMaxwellian p.2).trans (mul_comm _ _)
    rw [Real.norm_of_nonneg (mul_nonneg (add_nonneg (hgain_eq ▸ mul_nonneg hloss_nn hv_pos.le)
      (mul_nonneg hloss_nn hv_pos.le)) hlog_nn), hgain_eq, one_mul]
    have h1 : lossF uMaxw p.2 * uMaxw p.2 + lossF uMaxw p.2 * uMaxw p.2 ≤
        4 * rPi * (1 + ‖p.2‖) * uMaxw p.2 := by nlinarith [hv_pos]
    have h2 : (1 + ‖p.2‖) * uMaxw p.2 ≤ 2 * (uMaxw p.2 * (1 + ‖p.2‖ ^ 2)) := by
      nlinarith [sq_nonneg (‖p.2‖ - 1), hv_pos]
    have h3 : (lossF uMaxw p.2 * uMaxw p.2 + lossF uMaxw p.2 * uMaxw p.2) *
        Real.log (1 + uMaxw p.2) ≤ (4 * rPi * (2 * (uMaxw p.2 * (1 + ‖p.2‖ ^ 2)))) *
          Real.log (1 + uMaxw 0) :=
      mul_le_mul (h1.trans (by nlinarith [Real.pi_pos])) hlog_le hlog_nn (by positivity)
    exact h3.trans_eq (by dsimp only [K]; ring)
end Papers.arxiv_2406_15077
end
