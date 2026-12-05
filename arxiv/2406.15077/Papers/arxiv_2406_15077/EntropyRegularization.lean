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

public import Papers.arxiv_2406_15077.BoltzmannSolutions

import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Shifted Entropy Regularization and Collision Moment Integrability Helpers

Analytic building blocks under standard Lean axioms for the shifted convex-entropy regularization
of `arXiv:2406.15077v2` (Section 2, Lemma 2.2 `\label{entropy_lemma}`): decaying Gaussian-like
weight `entropyShiftWeight`, elementary shifted `u log u` inequalities, Lipschitz-composition FTC
on `[0, t]`, pre- and post-collisional `L¹` bounds on `[0, t] × ℝ³ × ℝ³ × S²`, and `L¹₁` gain
integrability from `L¹₂` data.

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

private lemma sfinite_μ3_reg : SFinite μ3 :=
  have : SFinite μS := inferInstance
  have : SFinite (Measure.prod (volume : Measure R3) (volume : Measure R3)) := inferInstance
  inferInstance

/-- Measurability of the pre-collisional and post-collisional bilinear Boltzmann weights on `Q4`. -/
theorem measurable_q4_weights {α : ℝ} {f : ℝ → R3 → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun q : Q4 ↦ wQ(f, q)) ∧ Measurable (fun q : Q4 ↦
      |⟪qV1(q) - qV2(q), qN(q)⟫_ℝ| * f q.1 (postV α qV1(q) qV2(q) qN(q)) *
        f q.1 (postVStar α qV1(q) qV2(q) qN(q))) := by
  have hk : Continuous fun q : Q4 ↦ |⟪qV1(q) - qV2(q), qN(q)⟫_ℝ| := by fun_prop
  have hp1 : Continuous fun q : Q4 ↦ (q.1, postV α qV1(q) qV2(q) qN(q)) := by
    simp only [inelasticPostVel_def]; fun_prop
  have hp2 : Continuous fun q : Q4 ↦ (q.1, postVStar α qV1(q) qV2(q) qN(q)) := by
    simp only [inelasticPostVelStar_def]; fun_prop
  exact ⟨(hk.measurable.mul (hf.comp (by fun_prop :
      Continuous fun q : Q4 ↦ (q.1, qV1(q))).measurable)).mul
      (hf.comp (by fun_prop : Continuous fun q : Q4 ↦ (q.1, qV2(q))).measurable),
    (hk.measurable.mul (hf.comp hp1.measurable)).mul (hf.comp hp2.measurable)⟩

private lemma enorm_col_prod {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ‖|a| * b * c‖ₑ = ENNReal.ofReal |a| * (ENNReal.ofReal b * ENNReal.ofReal c) := by
  rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_mul, abs_abs, abs_of_nonneg hb, abs_of_nonneg hc,
    ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) hb), ENNReal.ofReal_mul (abs_nonneg _), mul_assoc]

/-- Pre-collisional `L¹` bound `4π t` and exact `1 / α²` post-collisional Jacobian relation on
`[0, t] × ℝ³ × ℝ³ × S²` for `IsInelasticBoltzmannSolution`. -/
theorem collision_pre_and_post_lintegral {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ} (h₀ : IsNormalizedInitialDatum f₀)
    (h : IsInelasticBoltzmannSolution α f₀ f) (t : ℝ) :
    (∫⁻ q : Q4, ‖wQ(f, q)‖ₑ ∂μQ(0, t)) ≤ ENNReal.ofReal (4 * Real.pi * t) ∧
    (∫⁻ q : Q4, ‖|⟪qV1(q) - qV2(q), qN(q)⟫_ℝ| * f q.1 (postV α qV1(q) qV2(q) qN(q)) *
        f q.1 (postVStar α qV1(q) qV2(q) qN(q))‖ₑ ∂μQ(0, t)) =
      ENNReal.ofReal (1 / α ^ 2) * ∫⁻ q : Q4, ‖wQ(f, q)‖ₑ ∂μQ(0, t) := by
  have := sfinite_μ3_reg
  have hpre : (∫⁻ q : Q4, ‖wQ(f, q)‖ₑ ∂μQ(0, t)) ≤ ENNReal.ofReal (4 * Real.pi * t) := by
    rw [lintegral_prod _ (measurable_q4_weights h.measurable (α := α)).1.eNorm.aemeasurable]
    have hsl (s : ℝ) (hs : s ∈ Icc 0 t) : (∫⁻ r : T3, ‖|⟪r.1.1 - r.1.2, r.2.1⟫_ℝ| *
        f s r.1.1 * f s r.1.2‖ₑ ∂μ3) ≤ ENNReal.ofReal (4 * Real.pi) := by
      have hs0 : 0 ≤ s := hs.1
      have hm_r : Measurable fun r : T3 ↦ ‖|⟪r.1.1 - r.1.2, r.2.1⟫_ℝ| * f s r.1.1 * f s r.1.2‖ₑ :=
        ((measurable_q4_weights h.measurable (α := α)).1.comp
          (by fun_prop : Continuous fun r : T3 ↦ (s, r)).measurable).eNorm
      rw [lintegral_prod_symm _ hm_r.aemeasurable, lintegral_lintegral_swap
        (f := fun (n : S2) (p : R3 × R3) ↦ ‖|⟪p.1 - p.2, n.1⟫_ℝ| * f s p.1 * f s p.2‖ₑ)
        ((hm_r.comp (by fun_prop : Continuous fun x : S2 × (R3 × R3) ↦ (x.2, x.1)).measurable)
          |>.aemeasurable)]
      have h_pair (p : R3 × R3) :
          (∫⁻ n : S2, ‖|⟪p.1 - p.2, n.1⟫_ℝ| * f s p.1 * f s p.2‖ₑ ∂μS) =
            ENNReal.ofReal (2 * Real.pi * ‖p.1 - p.2‖) *
              (ENNReal.ofReal (f s p.1) * ENNReal.ofReal (f s p.2)) := by
        simp_rw [enorm_col_prod (h.nonneg s hs0 _) (h.nonneg s hs0 _)]
        rw [lintegral_mul_const _ (by fun_prop : Measurable fun n : S2 ↦
          ENNReal.ofReal |⟪p.1 - p.2, n.1⟫_ℝ|), lintegral_sphereThree_abs_inner]
      have hG_int : Integrable (fun p : R3 × R3 ↦
          2 * Real.pi * ((‖p.1‖ + ‖p.2‖) * (f s p.1 * f s p.2))) (volume.prod volume) :=
        ((((h.integrable_mul_norm hs0).mul_prod (h.integrable hs0)).add
          ((h.integrable hs0).mul_prod (h.integrable_mul_norm hs0))).const_mul (2 * Real.pi)).congr
            (ae_of_all _ fun _ ↦ by dsimp only [Pi.add_apply]; ring)
      have hG_eval : (∫ p : R3 × R3, 2 * Real.pi * ((‖p.1‖ + ‖p.2‖) * (f s p.1 * f s p.2))
          ∂(volume.prod volume)) ≤ 4 * Real.pi := by
        rw [integral_const_mul, show (fun p : R3 × R3 ↦ (‖p.1‖ + ‖p.2‖) * (f s p.1 * f s p.2)) =
            fun p ↦ (f s p.1 * ‖p.1‖) * f s p.2 + f s p.1 * (f s p.2 * ‖p.2‖) from
            funext fun _ ↦ by ring,
          integral_add ((h.integrable_mul_norm hs0).mul_prod (h.integrable hs0))
            ((h.integrable hs0).mul_prod (h.integrable_mul_norm hs0)),
          integral_prod_mul (fun x : R3 ↦ f s x * ‖x‖) (f s),
          integral_prod_mul (f s) (fun x : R3 ↦ f s x * ‖x‖), h.integral_eq_one h₀ hs0]
        nlinarith [h.integral_mul_norm_le_one h₀ hα0.le hα1 hs0, Real.pi_pos]
      simp_rw [h_pair]
      calc (∫⁻ p : R3 × R3, ENNReal.ofReal (2 * Real.pi * ‖p.1 - p.2‖) *
              (ENNReal.ofReal (f s p.1) * ENNReal.ofReal (f s p.2)) ∂(volume.prod volume))
          ≤ ∫⁻ p : R3 × R3, ENNReal.ofReal
              (2 * Real.pi * ((‖p.1‖ + ‖p.2‖) * (f s p.1 * f s p.2))) ∂(volume.prod volume) :=
            lintegral_mono fun p ↦ by
              rw [← ENNReal.ofReal_mul (h.nonneg s hs0 _),
                ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (norm_nonneg _)), ← mul_assoc]
              exact ENNReal.ofReal_le_ofReal (by
                have := mul_le_mul_of_nonneg_left (norm_sub_le p.1 p.2)
                  (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
                    (mul_nonneg (h.nonneg s hs0 p.1) (h.nonneg s hs0 p.2)))
                linarith)
        _ ≤ ENNReal.ofReal (4 * Real.pi) := by
            rw [← ofReal_integral_eq_lintegral_ofReal hG_int (ae_of_all _ fun p ↦ by
              have := h.nonneg s hs0 p.1; have := h.nonneg s hs0 p.2; positivity)]
            exact ENNReal.ofReal_le_ofReal hG_eval
    refine (setLIntegral_mono_ae' measurableSet_Icc (ae_of_all _ hsl)).trans_eq ?_
    rw [setLIntegral_const, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
  refine ⟨hpre, ?_⟩
  rw [lintegral_prod _ (measurable_q4_weights h.measurable (α := α)).2.eNorm.aemeasurable,
    lintegral_prod _ (measurable_q4_weights h.measurable (α := α)).1.eNorm.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
  have hs0 : 0 ≤ s := hs.1
  have hm1 : Measurable fun r : T3 ↦ ‖|⟪r.1.1 - r.1.2, r.2.1⟫_ℝ| *
      f s (postV α r.1.1 r.1.2 r.2.1) * f s (postVStar α r.1.1 r.1.2 r.2.1)‖ₑ :=
    ((measurable_q4_weights h.measurable (α := α)).2.comp
      (by fun_prop : Continuous fun r : T3 ↦ (s, r)).measurable).eNorm
  have hm2 : Measurable fun r : T3 ↦ ‖|⟪r.1.1 - r.1.2, r.2.1⟫_ℝ| * f s r.1.1 * f s r.1.2‖ₑ :=
    ((measurable_q4_weights h.measurable (α := α)).1.comp
      (by fun_prop : Continuous fun r : T3 ↦ (s, r)).measurable).eNorm
  rw [lintegral_prod_symm _ hm1.aemeasurable, lintegral_prod_symm _ hm2.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun n ↦ ?_
  have hn : ‖n.1‖ = 1 := mem_sphere_zero_iff_norm.mp n.2
  let F : R3 × R3 → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (f s p.1) * ENNReal.ofReal (f s p.2)
  have hF : Measurable F := ((h.measurable_time_slice s).ennreal_ofReal.comp measurable_fst).mul
    ((h.measurable_time_slice s).ennreal_ofReal.comp measurable_snd)
  have hL1 : (fun p : R3 × R3 ↦ ‖|⟪p.1 - p.2, n.1⟫_ℝ| * f s (postV α p.1 p.2 n.1) *
        f s (postVStar α p.1 p.2 n.1)‖ₑ) =
      fun p ↦ ENNReal.ofReal |⟪p.1 - p.2, n.1⟫_ℝ| * F (inelasticCollisionCLE hα0.ne' hn p) :=
    funext fun p ↦ by rw [enorm_col_prod (h.nonneg s hs0 _) (h.nonneg s hs0 _)]; rfl
  have hL2 : (fun p : R3 × R3 ↦ ‖|⟪p.1 - p.2, n.1⟫_ℝ| * f s p.1 * f s p.2‖ₑ) =
      fun p ↦ ENNReal.ofReal |⟪p.1 - p.2, n.1⟫_ℝ| * F p :=
    funext fun p ↦ enorm_col_prod (h.nonneg s hs0 _) (h.nonneg s hs0 _)
  rw [hL1, hL2, lintegral_abs_inner_comp_inelasticCollisionCLE hα0 hn hF]

/-- Strictly positive, `L¹₂`-integrable, polynomially decaying regularization weight
`(1 + ‖v‖²)⁻³` used in shifted convex entropy regularization. -/
def entropyShiftWeight (v : R3) : ℝ := (1 + ‖v‖ ^ 2) ^ (-3 : ℝ)

/-- Analytic properties of `entropyShiftWeight`: measurability, `(0, 1]` range, `L¹₂`
integrability, logarithmic growth bound `-log M(v) ≤ 6 ‖v‖`, and `M (-log M) ∈ L¹`. -/
theorem entropyShiftWeight_props : Measurable entropyShiftWeight ∧
    (∀ v, 0 < entropyShiftWeight v) ∧ (∀ v, entropyShiftWeight v ≤ 1) ∧
    Integrable entropyShiftWeight volume ∧
    Integrable (fun v ↦ entropyShiftWeight v * (1 + ‖v‖ ^ 2)) volume ∧
    (∀ v, 0 ≤ -Real.log (entropyShiftWeight v) ∧ -Real.log (entropyShiftWeight v) ≤ 6 * ‖v‖) ∧
    Integrable (fun v ↦ entropyShiftWeight v * (-Real.log (entropyShiftWeight v))) volume := by
  have hmeas : Measurable entropyShiftWeight :=
    (continuous_const.add (continuous_norm.pow 2)).rpow_const
      (fun v ↦ Or.inl (by positivity : (1 + ‖v‖ ^ 2 : ℝ) ≠ 0)) |>.measurable
  have hpos (v : R3) : 0 < entropyShiftWeight v := by dsimp only [entropyShiftWeight]; positivity
  have hle1 (v : R3) : entropyShiftWeight v ≤ 1 := by
    dsimp only [entropyShiftWeight]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖v‖]) (by norm_num)
  have hint4 : Integrable (fun v : R3 ↦ entropyShiftWeight v * (1 + ‖v‖ ^ 2)) volume := by
    have hr4 := integrable_rpow_neg_one_add_norm_sq (E := R3) (μ := volume) (r := 4)
      (by rw [finrank_euclideanSpace_fin]; norm_num)
    refine hr4.congr (ae_of_all _ fun v ↦ ?_)
    have hb : 0 < 1 + ‖v‖ ^ 2 := by positivity
    dsimp only [entropyShiftWeight]
    calc (1 + ‖v‖ ^ 2) ^ (-4 / 2 : ℝ) = (1 + ‖v‖ ^ 2) ^ ((-3 : ℝ) + 1) := by norm_num
      _ = (1 + ‖v‖ ^ 2) ^ (-3 : ℝ) * (1 + ‖v‖ ^ 2) ^ (1 : ℝ) := Real.rpow_add hb _ _
      _ = (1 + ‖v‖ ^ 2) ^ (-3 : ℝ) * (1 + ‖v‖ ^ 2) := by rw [Real.rpow_one]
  have hintM : Integrable entropyShiftWeight volume := hint4.mono' hmeas.aestronglyMeasurable
    (ae_of_all _ fun v ↦ by
      rw [Real.norm_of_nonneg (hpos v).le]
      exact le_mul_of_one_le_right (hpos v).le (by linarith [sq_nonneg ‖v‖]))
  have hlog (v : R3) : 0 ≤ -Real.log (entropyShiftWeight v) ∧
      -Real.log (entropyShiftWeight v) ≤ 6 * ‖v‖ := by
    have hb : 1 ≤ 1 + ‖v‖ ^ 2 := by linarith [sq_nonneg ‖v‖]
    have hlog_eq : -Real.log (entropyShiftWeight v) = 3 * Real.log (1 + ‖v‖ ^ 2) := by
      dsimp only [entropyShiftWeight]; rw [Real.log_rpow (by positivity)]; ring
    rw [hlog_eq]
    refine ⟨mul_nonneg (by norm_num) (Real.log_nonneg hb), ?_⟩
    have h1 : 1 + ‖v‖ ^ 2 ≤ (1 + ‖v‖) ^ 2 := by nlinarith [norm_nonneg v]
    have h2 : Real.log (1 + ‖v‖ ^ 2) ≤ 2 * Real.log (1 + ‖v‖) := by
      have hl := Real.log_le_log (by positivity) h1
      rwa [Real.log_pow, Nat.cast_ofNat] at hl
    have h3 : Real.log (1 + ‖v‖) ≤ ‖v‖ := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + ‖v‖)]
    linarith
  have hint_log : Integrable (fun v ↦ entropyShiftWeight v * (-Real.log (entropyShiftWeight v)))
      volume :=
    (hint4.const_mul 6).mono' (hmeas.mul (Real.measurable_log.comp hmeas).neg).aestronglyMeasurable
      (ae_of_all _ fun v ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hpos v).le (hlog v).1)]
        have hv : ‖v‖ ≤ 1 + ‖v‖ ^ 2 := by nlinarith [sq_nonneg (‖v‖ - 1)]
        calc entropyShiftWeight v * (-Real.log (entropyShiftWeight v))
            ≤ entropyShiftWeight v * (6 * ‖v‖) :=
              mul_le_mul_of_nonneg_left (hlog v).2 (hpos v).le
          _ ≤ entropyShiftWeight v * (6 * (1 + ‖v‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (by norm_num)) (hpos v).le
          _ = 6 * (entropyShiftWeight v * (1 + ‖v‖ ^ 2)) := by ring)
  exact ⟨hmeas, hpos, hle1, hintM, hint4, hlog, hint_log⟩

/-- Lower monotonicity bound for shifted `u log u - u`. -/
theorem mul_log_sub_le_shifted {u m : ℝ} (hu : 0 ≤ u) (hm : 0 < m) :
    u * Real.log u - u ≤ (u + m) * Real.log (u + m) - u - m * Real.log m := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp
  have h1 := mul_le_mul_of_nonneg_left (Real.log_le_log hu_pos (by linarith : u ≤ u + m)) hu
  have h2 := mul_le_mul_of_nonneg_left (Real.log_le_log hm (by linarith : m ≤ u + m)) hm.le
  linarith [show (u + m) * Real.log (u + m) = u * Real.log (u + m) + m * Real.log (u + m) by ring]

/-- Two-sided bound for `(u + m) log (u + m) - u - m log m - (u log u - u)` when `0 < m ≤ 1`. -/
theorem shifted_sub_mul_log_le {u m : ℝ} (hu : 0 ≤ u) (hm0 : 0 < m) (hm1 : m ≤ 1) :
    0 ≤ ((u + m) * Real.log (u + m) - u - m * Real.log m) - (u * Real.log u - u) ∧
      ((u + m) * Real.log (u + m) - u - m * Real.log m) - (u * Real.log u - u) ≤
        m * (1 + u - Real.log m) := by
  refine ⟨sub_nonneg.mpr (mul_log_sub_le_shifted hu hm0), ?_⟩
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp only [zero_add, zero_mul, sub_zero, sub_self]
    exact mul_nonneg hm0.le (by linarith [Real.log_nonpos hm0.le hm1])
  have hdiff : Real.log (u + m) - Real.log u ≤ m / u := by
    rw [← Real.log_div (by linarith) hu_pos.ne']
    have hl := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < u + m) hu_pos)
    rwa [show (u + m) / u - 1 = m / u by field_simp [hu_pos.ne']; ring] at hl
  have h1 : u * (Real.log (u + m) - Real.log u) ≤ m :=
    (mul_le_mul_of_nonneg_left hdiff hu).trans_eq (mul_div_cancel₀ m hu_pos.ne')
  have h2 : Real.log (u + m) ≤ u := by
    have hlog := Real.log_le_sub_one_of_pos (by linarith : 0 < u + 1)
    exact (Real.log_le_log (by linarith : 0 < u + m) (by linarith : u + m ≤ u + 1)).trans
      (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h2 hm0.le]

/-- Elementary bound `ε (-log ε) ≤ 1` for all `ε > 0`. -/
theorem mul_neg_log_le_one {ε : ℝ} (hε0 : 0 < ε) : ε * (-Real.log ε) ≤ 1 := by
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hε0)
  rw [Real.log_inv] at hlog
  nlinarith [mul_le_mul_of_nonneg_left (show -Real.log ε ≤ ε⁻¹ by linarith) hε0.le,
    mul_inv_cancel₀ hε0.ne']

/-- Fundamental theorem of calculus for the shifted entropy `(y + c) log (y + c) - y - c log c`
of a nonnegative absolutely continuous trajectory `y(s) = y(0) + ∫₀ˢ g(τ) dτ`. -/
theorem shifted_entropy_ftc {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) {y g : ℝ → ℝ}
    (hy_nn : ∀ s ∈ Icc 0 t, 0 ≤ y s) (hg_int : IntegrableOn g (Icc 0 t) volume)
    (hy_eq : ∀ s ∈ Icc 0 t, y s = y 0 + ∫ τ in (0 : ℝ)..s, g τ) :
    ((y t + c) * Real.log (y t + c) - y t - c * Real.log c) -
        ((y 0 + c) * Real.log (y 0 + c) - y 0 - c * Real.log c) =
      ∫ s in (0 : ℝ)..t, Real.log (y s + c) * g s := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  have hg_ii : IntervalIntegrable g volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr (hg_int.mono_set Ioc_subset_Icc_self)
  have hy_ac : AbsolutelyContinuousOnInterval y 0 t :=
    ((ContDiffOn.absolutelyContinuousOnInterval (contDiffOn_const (c := y 0))).add
      (hg_ii.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)).congr
      fun r hr ↦ by rw [uIcc_of_le ht] at hr; exact (hy_eq r hr).symm
  have hy_cont : ContinuousOn y (Icc 0 t) := uIcc_of_le ht ▸ hy_ac.continuousOn
  let U : ℝ := max 0 (sSup (y '' Icc 0 t))
  have hBdd : BddAbove (y '' Icc 0 t) := (isCompact_Icc.image_of_continuousOn hy_cont).bddAbove
  have hU_nn : 0 ≤ U := le_max_left 0 _
  have hy_mem (s : ℝ) (hs : s ∈ Icc 0 t) : 0 ≤ y s ∧ y s ≤ U :=
    ⟨hy_nn s hs, (le_csSup hBdd (mem_image_of_mem y hs)).trans (le_max_right _ _)⟩
  let κ : ℝ → ℝ := fun x ↦ Real.log (max (min x U) 0 + c)
  have hκ_pos (x : ℝ) : 0 < max (min x U) 0 + c := by linarith [le_max_right (min x U) 0]
  have hκ_cont : Continuous κ :=
    (((continuous_id.min continuous_const).max continuous_const).add continuous_const).log
      fun x ↦ (hκ_pos x).ne'
  let L : ℝ≥0 := ⟨max |Real.log c| |Real.log (U + c)|, by positivity⟩
  have hκ_bd (x : ℝ) : ‖κ x‖ ≤ (L : ℝ) := by
    rw [Real.norm_eq_abs, abs_le]
    have hlow : Real.log c ≤ κ x := Real.log_le_log hc (by linarith [le_max_right (min x U) 0])
    have hhi : κ x ≤ Real.log (U + c) := Real.log_le_log (hκ_pos x)
      (by linarith [max_le (min_le_right x U) hU_nn])
    have hL1 : -(L : ℝ) ≤ Real.log c := by
      change -(max |Real.log c| |Real.log (U + c)|) ≤ Real.log c
      linarith [neg_abs_le (Real.log c), le_max_left |Real.log c| |Real.log (U + c)|]
    have hL2 : Real.log (U + c) ≤ (L : ℝ) := by
      dsimp only [L]; exact (le_abs_self _).trans (le_max_right _ _)
    exact ⟨hL1.trans hlow, hhi.trans hL2⟩
  let ψ_ext : ℝ → ℝ := fun u ↦ ∫ x in (0 : ℝ)..u, κ x
  have hψ_deriv (u : ℝ) : HasDerivAt ψ_ext (κ u) u :=
    (hκ_cont.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hψ_lip : LipschitzWith L ψ_ext := lipschitzWith_of_nnNorm_deriv_le
    (fun u ↦ (hψ_deriv u).differentiableAt) fun u ↦ by
      rw [(hψ_deriv u).deriv, ← NNReal.coe_le_coe, coe_nnNorm]; exact hκ_bd u
  have hftc := (hψ_lip.comp_absolutelyContinuousOnInterval hy_ac).integral_deriv_eq_sub
  dsimp only [Function.comp_apply] at hftc
  have hψ_eval (u : ℝ) (hu0 : 0 ≤ u) (huU : u ≤ U) :
      ψ_ext u = (u + c) * Real.log (u + c) - u - c * Real.log c := by
    let F : ℝ → ℝ := fun x ↦ (x + c) * Real.log (x + c) - x - c * Real.log c
    have hcongr : ψ_ext u = ∫ x in (0 : ℝ)..u, Real.log (x + c) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le hu0] at hx
        dsimp only [κ]; rw [min_eq_left (hx.2.trans huU), max_eq_left hx.1]
    have hF_deriv (x : ℝ) (hx : x ∈ uIcc 0 u) : HasDerivAt F (Real.log (x + c)) x := by
      rw [uIcc_of_le hu0] at hx
      have hx_pos : x + c ≠ 0 := (by linarith [hx.1] : 0 < x + c).ne'
      exact (((Real.hasDerivAt_mul_log hx_pos).comp x ((hasDerivAt_id x).add_const c)).sub
        (hasDerivAt_id x)).sub_const (c * Real.log c) |>.congr_deriv (by ring)
    have hcont_log : ContinuousOn (fun x ↦ Real.log (x + c)) (uIcc 0 u) := by
      rw [uIcc_of_le hu0]
      exact ContinuousOn.log (continuous_id.add continuous_const).continuousOn
        fun x hx ↦ (by linarith [hx.1] : 0 < x + c).ne'
    rw [hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hcont_log.intervalIntegrable]
    simp [F]
  have hae : ∀ᵐ s : ℝ ∂volume, s ∈ uIoc 0 t →
      deriv (ψ_ext ∘ y) s = Real.log (y s + c) * g s := by
    filter_upwards [hg_ii.ae_hasDerivAt_integral,
      show ∀ᵐ s : ℝ ∂volume, s ≠ t by simp [ae_iff, measure_singleton]] with s hs hst hsu
    rw [uIoc_of_le ht] at hsu; have hs_oo : s ∈ Ioo 0 t := ⟨hsu.1, lt_of_le_of_ne hsu.2 hst⟩
    have hs_icc : s ∈ Icc 0 t := Ioo_subset_Icc_self hs_oo
    have hs_uIcc : s ∈ uIcc 0 t := by rw [uIcc_of_le ht]; exact hs_icc
    have hy_nhds : y =ᶠ[𝓝 s] fun r ↦ y 0 + ∫ τ in (0 : ℝ)..r, g τ := Filter.eventuallyEq_of_mem
      (isOpen_Ioo.mem_nhds hs_oo) fun r hr ↦ hy_eq r (Ioo_subset_Icc_self hr)
    have hderiv := ((hψ_deriv (y s)).comp s
      (((hs hs_uIcc 0 left_mem_uIcc).const_add (y 0)).congr_of_eventuallyEq hy_nhds)).deriv
    dsimp only [κ] at hderiv
    rwa [min_eq_left (hy_mem s hs_icc).2, max_eq_left (hy_mem s hs_icc).1] at hderiv
  rw [← hψ_eval (y t) (hy_mem t ⟨ht, le_rfl⟩).1 (hy_mem t ⟨ht, le_rfl⟩).2,
    ← hψ_eval (y 0) (hy_mem 0 ⟨le_rfl, ht⟩).1 (hy_mem 0 ⟨le_rfl, ht⟩).2, ← hftc]
  exact intervalIntegral.integral_congr_ae hae

/-- Post-collisional product integrability on `[0, t] × ℝ³ × ℝ³ × S²` from uniform `L¹₂` bounds
via the `1 / α²` inelastic collision Jacobian. -/
theorem post_prod_integrable {α t M₁ M₂ : ℝ} (hα0 : 0 < α) (_ht : 0 ≤ t)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) {u₁ u₂ : ℝ → R3 → ℝ}
    (hu₁_meas : Measurable (Function.uncurry u₁)) (hu₂_meas : Measurable (Function.uncurry u₂))
    (hu₁_nn : ∀ s ∈ Icc 0 t, ∀ v, 0 ≤ u₁ s v) (hu₂_nn : ∀ s ∈ Icc 0 t, ∀ v, 0 ≤ u₂ s v)
    (hu₁_bd : ∀ s ∈ Icc 0 t, Integrable (fun v ↦ u₁ s v * (1 + ‖v‖ ^ 2)) volume ∧
      (∫ v, u₁ s v * (1 + ‖v‖ ^ 2)) ≤ M₁)
    (hu₂_bd : ∀ s ∈ Icc 0 t, Integrable (fun v ↦ u₂ s v * (1 + ‖v‖ ^ 2)) volume ∧
      (∫ v, u₂ s v * (1 + ‖v‖ ^ 2)) ≤ M₂) :
    Integrable (fun q : Q4 ↦ |⟪qV1(q) - qV2(q), qN(q)⟫_ℝ| *
      u₁ q.1 (postV α qV1(q) qV2(q) qN(q)) *
        u₂ q.1 (postVStar α qV1(q) qV2(q) qN(q))) μQ(0, t) := by
  have := sfinite_μ3_reg
  have hm : Measurable fun q : Q4 ↦ |⟪qV1(q) - qV2(q), qN(q)⟫_ℝ| *
      u₁ q.1 (postV α qV1(q) qV2(q) qN(q)) * u₂ q.1 (postVStar α qV1(q) qV2(q) qN(q)) := by
    have hk : Continuous fun q : Q4 ↦ |⟪qV1(q) - qV2(q), qN(q)⟫_ℝ| := by fun_prop
    have hp1 : Continuous fun q : Q4 ↦ (q.1, postV α qV1(q) qV2(q) qN(q)) := by
      simp only [inelasticPostVel_def]; fun_prop
    have hp2 : Continuous fun q : Q4 ↦ (q.1, postVStar α qV1(q) qV2(q) qN(q)) := by
      simp only [inelasticPostVelStar_def]; fun_prop
    exact (hk.measurable.mul (hu₁_meas.comp hp1.measurable)).mul (hu₂_meas.comp hp2.measurable)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  change (∫⁻ q : Q4, ‖_‖ₑ ∂μQ(0, t)) < ⊤
  rw [lintegral_prod _ hm.eNorm.aemeasurable]
  have hsl (s : ℝ) (hs : s ∈ Icc 0 t) : (∫⁻ r : T3, ‖|⟪r.1.1 - r.1.2, r.2.1⟫_ℝ| *
      u₁ s (postV α r.1.1 r.1.2 r.2.1) * u₂ s (postVStar α r.1.1 r.1.2 r.2.1)‖ₑ ∂μ3) ≤
      ofR ((1 / α ^ 2) * (4 * Real.pi * M₁ * M₂)) := by
    have hm_r : Measurable fun r : T3 ↦ ‖|⟪r.1.1 - r.1.2, r.2.1⟫_ℝ| *
        u₁ s (postV α r.1.1 r.1.2 r.2.1) * u₂ s (postVStar α r.1.1 r.1.2 r.2.1)‖ₑ :=
      (hm.comp (by fun_prop : Continuous fun r : T3 ↦ (s, r)).measurable).eNorm
    rw [lintegral_prod_symm _ hm_r.aemeasurable]
    have hslice (n : S2) : (∫⁻ p : R3 × R3, ‖|⟪p.1 - p.2, n.1⟫_ℝ| *
        u₁ s (postV α p.1 p.2 n.1) * u₂ s (postVStar α p.1 p.2 n.1)‖ₑ ∂(volume.prod volume)) ≤
        ofR ((1 / α ^ 2) * (M₁ * M₂)) := by
      have hn : ‖n.1‖ = 1 := mem_sphere_zero_iff_norm.mp n.2
      let F : R3 × R3 → ℝ≥0∞ := fun p ↦ ofR (u₁ s p.1) * ofR (u₂ s p.2)
      have hF : Measurable F := ((hu₁_meas.comp (measurable_const.prodMk measurable_id))
        |>.ennreal_ofReal.comp measurable_fst).mul
        ((hu₂_meas.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal.comp measurable_snd)
      have hL1 : (fun p : R3 × R3 ↦ ‖|⟪p.1 - p.2, n.1⟫_ℝ| * u₁ s (postV α p.1 p.2 n.1) *
            u₂ s (postVStar α p.1 p.2 n.1)‖ₑ) =
          fun p ↦ ofR |⟪p.1 - p.2, n.1⟫_ℝ| * F (inelasticCollisionCLE hα0.ne' hn p) :=
        funext fun p ↦ by rw [enorm_col_prod (hu₁_nn s hs _) (hu₂_nn s hs _)]; rfl
      rw [hL1, lintegral_abs_inner_comp_inelasticCollisionCLE hα0 hn hF,
        ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / α ^ 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ≥0∞) ≤ _)
      have hpt (p : R3 × R3) : ofR |⟪p.1 - p.2, n.1⟫_ℝ| * F p ≤
          ofR ((u₁ s p.1 * (1 + ‖p.1‖ ^ 2)) * (u₂ s p.2 * (1 + ‖p.2‖ ^ 2))) := by
        have hk1 : |⟪p.1 - p.2, n.1⟫_ℝ| ≤ (1 + ‖p.1‖ ^ 2) * (1 + ‖p.2‖ ^ 2) := by
          have hk0 : |⟪p.1 - p.2, n.1⟫_ℝ| ≤ ‖p.1‖ + ‖p.2‖ :=
            ((abs_real_inner_le_norm (p.1 - p.2) n.1).trans_eq (by rw [hn, mul_one])).trans
              (norm_sub_le _ _)
          nlinarith [sq_nonneg (‖p.1‖ - 1 / 2), sq_nonneg (‖p.2‖ - 1 / 2), sq_nonneg ‖p.1‖,
            sq_nonneg ‖p.2‖]
        have hu12 := mul_nonneg (hu₁_nn s hs p.1) (hu₂_nn s hs p.2)
        have hle := mul_le_mul_of_nonneg_left hk1 hu12
        calc ofR |⟪p.1 - p.2, n.1⟫_ℝ| * F p
            = ofR (u₁ s p.1 * u₂ s p.2 * |⟪p.1 - p.2, n.1⟫_ℝ|) := by
              dsimp only [F]; rw [← ENNReal.ofReal_mul (hu₁_nn s hs _),
                ← ENNReal.ofReal_mul (abs_nonneg _), mul_comm |⟪p.1 - p.2, n.1⟫_ℝ|]
          _ ≤ ofR (u₁ s p.1 * (1 + ‖p.1‖ ^ 2) * (u₂ s p.2 * (1 + ‖p.2‖ ^ 2))) :=
              ENNReal.ofReal_le_ofReal (by nlinarith)
      refine (lintegral_mono hpt).trans ?_
      have hprod_int := (hu₁_bd s hs).1.mul_prod (hu₂_bd s hs).1
      rw [← ofReal_integral_eq_lintegral_ofReal hprod_int (ae_of_all _ fun p ↦
        mul_nonneg (mul_nonneg (hu₁_nn s hs p.1) (by positivity))
          (mul_nonneg (hu₂_nn s hs p.2) (by positivity)))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [integral_prod_mul (fun v ↦ u₁ s v * (1 + ‖v‖ ^ 2)) (fun v ↦ u₂ s v * (1 + ‖v‖ ^ 2))]
      exact mul_le_mul (hu₁_bd s hs).2 (hu₂_bd s hs).2
        (integral_nonneg fun v ↦ mul_nonneg (hu₂_nn s hs v) (by positivity)) hM₁
    refine (lintegral_mono hslice).trans_eq ?_
    rw [lintegral_const, ← ENNReal.ofReal_toReal (measure_ne_top μS Set.univ),
      ← Measure.real_def, ← sphereArea_def, sphereArea_three, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  refine (setLIntegral_mono_ae' measurableSet_Icc (ae_of_all _ hsl)).trans_lt ?_
  rw [setLIntegral_const, Real.volume_Icc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Almost-everywhere finiteness of `inelasticGainOp α g g` and `L¹₁` gain bound for any
nonnegative measurable `g ∈ L¹₂(ℝ³)` with `∫ g(v) (1 + ‖v‖²) ≤ M`. -/
theorem l12_gainOp_bound_and_ae_eq {α : ℝ} (hα0 : 0 < α) {g : R3 → ℝ} (hg : Measurable g)
    (hg_nn : ∀ v, 0 ≤ g v) {M : ℝ} (hg_12 : Integrable (fun v ↦ g v * (1 + ‖v‖ ^ 2)) volume)
    (hg_bd : (∫ v, g v * (1 + ‖v‖ ^ 2)) ≤ M) :
    (∀ᵐ v₁ ∂volume, ofR (gainOp α g g v₁) = gainLI α (fun w ↦ ofR (g w)) (fun w ↦ ofR (g w)) v₁) ∧
      (∫⁻ v₁, ofR (gainOp α g g v₁ * (1 + ‖v₁‖)) ∂volume) ≤
        ofR (4 * (1 + restitutionBeta α) * Real.pi * M ^ 2) := by
  have hg1 : Integrable g volume := hg_12.mono' hg.aestronglyMeasurable (ae_of_all _ fun v ↦ by
    rw [Real.norm_of_nonneg (hg_nn v)]; exact le_mul_of_one_le_right (hg_nn v)
      (by linarith [sq_nonneg ‖v‖]))
  have hM_nn : 0 ≤ M := (integral_nonneg fun v ↦ mul_nonneg (hg_nn v) (by positivity)).trans hg_bd
  have hβ_pos : 0 < restitutionBeta α := by rw [restitutionBeta_def]; positivity
  have hgain1 : (∫⁻ v₁, gainLI α (fun w ↦ ofR (g w)) (fun w ↦ ofR (g w)) v₁ ∂volume) < ⊤ := by
    have heq := lintegral_inelasticGainLIntegral_mul hα0 hg.ennreal_ofReal hg.ennreal_ofReal
      (measurable_const (a := (1 : ℝ≥0∞)))
    simp_rw [mul_one] at heq; rw [heq]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have hpt (v vStar : R3) :
        (∫⁻ n : S2, ofR |⟪v - vStar, n.1⟫_ℝ| * ofR (g vStar) * ofR (g v) ∂μS) ≤
          ofR (2 * Real.pi * ((g v * (1 + ‖v‖ ^ 2)) * (g vStar * (1 + ‖vStar‖ ^ 2)))) := by
      simp_rw [mul_assoc]
      rw [lintegral_mul_const _ (by fun_prop : Measurable fun n : S2 ↦ ofR |⟪v - vStar, n.1⟫_ℝ|),
        lintegral_sphereThree_abs_inner, ← ENNReal.ofReal_mul (hg_nn vStar),
        ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (norm_nonneg _)), ← mul_assoc]
      refine ENNReal.ofReal_le_ofReal ?_
      have hk : ‖v - vStar‖ ≤ (1 + ‖v‖ ^ 2) * (1 + ‖vStar‖ ^ 2) := (norm_sub_le v vStar).trans (by
        nlinarith [sq_nonneg (‖v‖ - 1 / 2), sq_nonneg (‖vStar‖ - 1 / 2), sq_nonneg ‖v‖,
          sq_nonneg ‖vStar‖])
      have hgg : 0 ≤ 2 * Real.pi * (g vStar * g v) := by positivity [hg_nn vStar, hg_nn v]
      calc 2 * Real.pi * ‖v - vStar‖ * g vStar * g v
          = (2 * Real.pi * (g vStar * g v)) * ‖v - vStar‖ := by ring
        _ ≤ (2 * Real.pi * (g vStar * g v)) * ((1 + ‖v‖ ^ 2) * (1 + ‖vStar‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hk hgg
        _ = 2 * (Real.pi * (g v * ((1 + ‖v‖ ^ 2) * (g vStar * (1 + ‖vStar‖ ^ 2))))) := by ring
    have hI_fin : (∫⁻ v : R3, ofR (g v * (1 + ‖v‖ ^ 2))) < ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hg_12 (ae_of_all _ fun v ↦
        mul_nonneg (hg_nn v) (by positivity))]
      exact ENNReal.ofReal_lt_top
    have hprod_eq : (∫⁻ v : R3, ∫⁻ vStar : R3, ofR (2 * Real.pi *
          ((g v * (1 + ‖v‖ ^ 2)) * (g vStar * (1 + ‖vStar‖ ^ 2))))) =
        ofR (2 * Real.pi) * (∫⁻ v : R3, ofR (g v * (1 + ‖v‖ ^ 2))) *
          (∫⁻ vStar : R3, ofR (g vStar * (1 + ‖vStar‖ ^ 2))) := by
      have hm1 : Measurable fun vStar : R3 ↦ ofR (g vStar * (1 + ‖vStar‖ ^ 2)) :=
        (hg.mul (by fun_prop)).ennreal_ofReal
      have hrew (v vStar : R3) : ofR (2 * Real.pi * ((g v * (1 + ‖v‖ ^ 2)) *
            (g vStar * (1 + ‖vStar‖ ^ 2)))) =
          (ofR (2 * Real.pi) * ofR (g v * (1 + ‖v‖ ^ 2))) *
            ofR (g vStar * (1 + ‖vStar‖ ^ 2)) := by
        rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
          ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (mul_nonneg (hg_nn v) (by positivity)))]
        congr 1; ring
      simp_rw [hrew]
      rw [lintegral_congr fun v ↦ lintegral_const_mul _ hm1]
      simp_rw [mul_right_comm (ofR (2 * Real.pi)) _ (∫⁻ _, _)]
      rw [lintegral_const_mul _ hm1]
    refine lt_of_le_of_lt (lintegral_mono fun v ↦ lintegral_mono fun vStar ↦ hpt v vStar) ?_
    rw [hprod_eq]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI_fin) hI_fin
  have hae : ∀ᵐ v₁ ∂volume, ofR (gainOp α g g v₁) =
      gainLI α (fun w ↦ ofR (g w)) (fun w ↦ ofR (g w)) v₁ :=
    (ae_lt_top (measurable_inelasticGainLIntegral α hg.ennreal_ofReal hg.ennreal_ofReal)
      hgain1.ne).mono fun v₁ hv₁ ↦
        ofReal_inelasticGainOp_eq_inelasticGainLIntegral α hg hg hg_nn hg_nn hv₁
  refine ⟨hae, ?_⟩
  have h1 : (∫⁻ v₁, ofR (gainOp α g g v₁ * (1 + ‖v₁‖)) ∂volume) =
      ∫⁻ v₁, gainLI α (fun w ↦ ofR (g w)) (fun w ↦ ofR (g w)) v₁ *
        ofR (1 + ‖v₁‖) ∂volume :=
    lintegral_congr_ae (hae.mono fun v₁ hv₁ ↦ by
      dsimp only
      rw [ENNReal.ofReal_mul (inelasticGainOp_nonneg α hg_nn hg_nn v₁), hv₁])
  rw [h1, lintegral_inelasticGainLIntegral_mul hα0 hg.ennreal_ofReal hg.ennreal_ofReal
    (by fun_prop : Measurable fun v₁ : R3 ↦ ofR (1 + ‖v₁‖))]
  let c : ℝ := 1 + restitutionBeta α
  have hc_ge : 1 ≤ c := by dsimp only [c]; linarith
  have hpt3 (v vStar : R3) :
      (∫⁻ n : S2, ofR |⟪v - vStar, n.1⟫_ℝ| * ofR (g vStar) * ofR (g v) *
          ofR (1 + ‖postV α v vStar n.1‖) ∂μS) ≤
        ofR ((8 * c * Real.pi) * ((g v * (1 + ‖v‖ ^ 2)) * (g vStar * (1 + ‖vStar‖ ^ 2)))) := by
    have hle_n (n : S2) : ofR |⟪v - vStar, n.1⟫_ℝ| * ofR (g vStar) * ofR (g v) *
        ofR (1 + ‖postV α v vStar n.1‖) ≤
        ofR (2 * c * ((g v * (1 + ‖v‖ ^ 2)) * (g vStar * (1 + ‖vStar‖ ^ 2)))) := by
      have hn : ‖n.1‖ = 1 := mem_sphere_zero_iff_norm.mp n.2
      rw [← ENNReal.ofReal_mul (abs_nonneg _),
        ← ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (hg_nn _)),
        ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (abs_nonneg _) (hg_nn _)) (hg_nn _))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hk : |⟪v - vStar, n.1⟫_ℝ| ≤ ‖v‖ + ‖vStar‖ :=
        ((abs_real_inner_le_norm (v - vStar) n.1).trans_eq (by rw [hn, mul_one])).trans
          (norm_sub_le _ _)
      have hp : ‖postV α v vStar n.1‖ ≤ c * (‖v‖ + ‖vStar‖) := by
        have htr := (norm_sub_le v ((restitutionBeta α * ⟪v - vStar, n.1⟫_ℝ) • n.1)).trans
          (by rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hβ_pos])
        rw [← inelasticPostVel_def] at htr
        dsimp only [c]; nlinarith [norm_nonneg v, norm_nonneg vStar]
      have hx_le : ‖v‖ ≤ ‖v‖ ^ 2 + 1 / 4 := by nlinarith [sq_nonneg (‖v‖ - 1 / 2)]
      have hy_le : ‖vStar‖ ≤ ‖vStar‖ ^ 2 + 1 / 4 := by nlinarith [sq_nonneg (‖vStar‖ - 1 / 2)]
      have hxy_le : 2 * ‖v‖ * ‖vStar‖ ≤ 2 * ‖v‖ ^ 2 * ‖vStar‖ ^ 2 + 1 / 2 := by
        nlinarith [sq_nonneg (2 * ‖v‖ * ‖vStar‖ - 1)]
      have hsq_le : (‖v‖ + ‖vStar‖) ^ 2 ≤
          2 * ‖v‖ ^ 2 + 2 * ‖vStar‖ ^ 2 + 2 * ‖v‖ ^ 2 * ‖vStar‖ ^ 2 + 1 / 2 := by
        rw [add_sq]; linarith [sq_nonneg ‖v‖, sq_nonneg ‖vStar‖]
      have hquad : (‖v‖ + ‖vStar‖) * (1 + c * (‖v‖ + ‖vStar‖)) ≤
          2 * c * (1 + ‖v‖ ^ 2) * (1 + ‖vStar‖ ^ 2) := by
        have hc_sq := mul_le_mul_of_nonneg_left hsq_le (by positivity : 0 ≤ c)
        have hlin : ‖v‖ + ‖vStar‖ ≤ c * (‖v‖ ^ 2 + ‖vStar‖ ^ 2 + 1 / 2) := by
          have : ‖v‖ + ‖vStar‖ ≤ ‖v‖ ^ 2 + ‖vStar‖ ^ 2 + 1 / 2 := by linarith
          exact this.trans (le_mul_of_one_le_left (by positivity) hc_ge)
        nlinarith [show (‖v‖ + ‖vStar‖) * (1 + c * (‖v‖ + ‖vStar‖)) =
            (‖v‖ + ‖vStar‖) + c * (‖v‖ + ‖vStar‖) ^ 2 by ring,
          show 2 * c * (1 + ‖v‖ ^ 2) * (1 + ‖vStar‖ ^ 2) =
            2 * c + 2 * c * ‖v‖ ^ 2 + 2 * c * ‖vStar‖ ^ 2 + 2 * c * ‖v‖ ^ 2 * ‖vStar‖ ^ 2 by ring]
      have hmul := mul_le_mul hk (by linarith : 1 + ‖postV α v vStar n.1‖ ≤ 1 + c * (‖v‖ + ‖vStar‖))
        (by positivity) (by positivity)
      have hg_prod := mul_nonneg (hg_nn vStar) (hg_nn v)
      exact ((mul_le_mul_of_nonneg_right (hmul.trans hquad) hg_prod).trans_eq (by ring)).trans_eq'
        (by ring)
    refine (lintegral_mono hle_n).trans ?_
    rw [lintegral_const, ← ENNReal.ofReal_toReal (measure_ne_top μS Set.univ), ← Measure.real_def,
      ← sphereArea_def, sphereArea_three,
      ← ENNReal.ofReal_mul (by positivity [hg_nn v, hg_nn vStar])]
    exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)
  have houter : (∫⁻ v : R3, ∫⁻ vStar : R3, ofR ((8 * c * Real.pi) *
        ((g v * (1 + ‖v‖ ^ 2)) * (g vStar * (1 + ‖vStar‖ ^ 2))))) ≤
      ofR (8 * c * Real.pi * M ^ 2) := by
    have hm1 : Measurable fun vStar : R3 ↦ ofR (g vStar * (1 + ‖vStar‖ ^ 2)) :=
      (hg.mul (by fun_prop)).ennreal_ofReal
    have hI_le : (∫⁻ v : R3, ofR (g v * (1 + ‖v‖ ^ 2))) ≤ ofR M := by
      rw [← ofReal_integral_eq_lintegral_ofReal hg_12 (ae_of_all _ fun v ↦
        mul_nonneg (hg_nn v) (by positivity))]
      exact ENNReal.ofReal_le_ofReal hg_bd
    have hrew (v vStar : R3) : ofR (8 * c * Real.pi * ((g v * (1 + ‖v‖ ^ 2)) *
          (g vStar * (1 + ‖vStar‖ ^ 2)))) =
        (ofR (8 * c * Real.pi) * ofR (g v * (1 + ‖v‖ ^ 2))) *
          ofR (g vStar * (1 + ‖vStar‖ ^ 2)) := by
      rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 8 * c * Real.pi),
        ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (mul_nonneg (hg_nn v) (by positivity)))]
      congr 1; ring
    simp_rw [hrew]
    rw [lintegral_congr fun v ↦ lintegral_const_mul _ hm1]
    simp_rw [mul_right_comm (ofR (8 * c * Real.pi)) _ (∫⁻ _, _)]
    rw [lintegral_const_mul _ hm1]
    calc ofR (8 * c * Real.pi) * (∫⁻ _, _) * (∫⁻ _, _)
        ≤ ofR (8 * c * Real.pi) * ofR M * ofR M := by gcongr
      _ = ofR (8 * c * Real.pi * M ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), sq]
          ring_nf
  refine (mul_le_mul_of_nonneg_left ((lintegral_mono fun v ↦
    lintegral_mono fun vStar ↦ hpt3 v vStar).trans houter) (by positivity : (0 : ℝ≥0∞) ≤ _)).trans
    ?_
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact ENNReal.ofReal_le_ofReal (by dsimp only [c]; ring_nf; rfl)

end Papers.arxiv_2406_15077
end
