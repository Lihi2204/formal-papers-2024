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

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Papers.arxiv_2406_15077.DissipativeMaxwellian

/-!
# Smooth Unbounded Elastic Counterexample to Lemma 3.2 and Near-Elastic Divergence

Constructive smooth (`ContDiff ℝ ⊤`), strictly positive, normalized (`IsNormalizedInitialDatum`),
exponentially integrable counterexample demonstrating both that Lemma 3.2 in
`arXiv:2406.15077v2` fails at `α = 1` without an `L^∞` bound and that no uniform radius `R`
exists as `α → 1⁻` without an `L^∞` bound.

## Main declarations

- `lemma_3_2_counterexample_elastic_unbounded`: for every `a > 0` and `b : ℝ`, constructs
  `f ∈ C^∞(ℝ³)` with `f > 0`, `IsNormalizedInitialDatum f`, `f * exp(2 a ‖v‖²) ∈ L¹(ℝ³)`, and
  `0 < Q₁(f, exp(-a‖·‖² + b))(k e₁)` for every `k ≥ 1`.
- `lemma_3_2_no_uniform_radius_near_elastic`: for every `a > 0`, `b : ℝ`, and `R > 0`, exhibits
  `v₁` with `R < ‖v₁‖` and `δ > 0` such that `gainLI α < ⊤` and `0 < Q_α(f, M)(v₁)` for all
  `α ∈ (1 - δ, 1)` on the same density `f`, proving `(1 - α)⁻¹` blowup of the un-bounded radius.

## Source correspondence

- `main.tex` (`arXiv:2406.15077v2`), Section 3 (Lemma 3.2,
  lines 1053–1240; `ε₂ = 1 - β` blowup, lines 1170–1176): proves the necessity of
  the `L^∞` bound assumed in Lemma 5 of Gamba–Panferov–Villani (2009) both at `α = 1` and
  uniformly as `α → 1⁻` (formalized under standard Lean axioms).
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2406_15077
open KineticTransport MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

local notation "R3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => UnitSphere 3
local notation "μS" => sphereMeasure 3
local notation "pMeas" => planeMeasure
local notation "collOp" => inelasticCollisionOp
local notation "gainOp" => inelasticGainOp
local notation "gainLI" => inelasticGainLIntegral
local notation "lossF" => inelasticLossFreq

private def gauss3 (c : R3) (B : ℝ) (v : R3) : ℝ :=
  (B / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-B * ‖v - c‖ ^ 2)

private lemma gauss3_pos (c : R3) {B : ℝ} (hB : 0 < B) (v : R3) : 0 < gauss3 c B v := by
  dsimp only [gauss3]; positivity

private lemma contDiff_gauss3 (c : R3) (B : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (gauss3 c B) := by
  have hsq : gauss3 c B =
      fun v ↦ (B / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-B * ⟪v - c, v - c⟫_ℝ) :=
    funext fun v ↦ by rw [gauss3, real_inner_self_eq_norm_sq]
  rw [hsq]
  exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul
    ((contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const))))

private lemma integrable_exp_neg_mul_norm_sq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {B : ℝ} (hB : 0 < B) : Integrable (fun v : V ↦ Real.exp (-B * ‖v‖ ^ 2)) volume := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := V) (b := (B : ℂ)) hB 0
    (0 : V)).norm
  refine h.congr (ae_of_all _ fun v ↦ ?_)
  dsimp only; rw [zero_mul, add_zero, Complex.norm_exp]; congr 1
  simp only [Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im]; norm_cast; ring

private lemma integrable_gauss3 (c : R3) {B : ℝ} (hB : 0 < B) :
    Integrable (gauss3 c B) volume :=
  (((integrable_exp_neg_mul_norm_sq (V := R3) hB).comp_sub_right c).const_mul _).congr
    (ae_of_all _ fun _ ↦ rfl)

private lemma integral_gauss3 (c : R3) {B : ℝ} (hB : 0 < B) :
    (∫ v : R3, gauss3 c B v) = 1 := by
  simp only [gauss3, integral_const_mul]
  rw [integral_sub_right_eq_self (fun v : R3 ↦ Real.exp (-B * ‖v‖ ^ 2)) c,
    GaussianFourier.integral_rexp_neg_mul_sq_norm (V := R3) hB, finrank_euclideanSpace_fin,
    show ((3 : ℕ) : ℝ) / 2 = 3 / 2 by norm_num, ← Real.mul_rpow (by positivity) (by positivity),
    show (B / Real.pi) * (Real.pi / B) = 1 by field_simp [hB.ne', Real.pi_pos.ne'], Real.one_rpow]

private lemma integrable_gauss3_mul_exp {a : ℝ} (ha : 0 ≤ a) (c : R3) {B : ℝ}
    (hB : 4 * a < B) :
    Integrable (fun v : R3 ↦ gauss3 c B v * Real.exp (2 * a * ‖v‖ ^ 2)) volume := by
  have hB0 : 0 < B := by linarith
  have hmaj := ((integrable_exp_neg_mul_norm_sq (V := R3) (sub_pos.mpr hB)).comp_sub_right c)
    |>.const_mul ((B / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (4 * a * ‖c‖ ^ 2))
  refine hmaj.mono' (((contDiff_gauss3 c B).continuous.mul (Real.continuous_exp.comp
    (continuous_const.mul (continuous_norm.pow 2)))).measurable).aestronglyMeasurable
    (ae_of_all _ fun v ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (gauss3_pos c hB0 v).le (Real.exp_pos _).le)]
  dsimp only [Function.comp_apply, gauss3]
  rw [mul_assoc, ← Real.exp_add, mul_assoc ((B / Real.pi) ^ (3 / 2 : ℝ)), ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have htri : ‖v‖ ^ 2 ≤ 2 * ‖v - c‖ ^ 2 + 2 * ‖c‖ ^ 2 := by
    have h1 : ‖v‖ ≤ ‖v - c‖ + ‖c‖ := by simpa [sub_add_cancel] using norm_add_le (v - c) c
    have h2 : (‖v - c‖ - ‖c‖) ^ 2 ≥ 0 := sq_nonneg _
    nlinarith [norm_nonneg v, norm_nonneg (v - c), norm_nonneg c]
  nlinarith

private lemma integral_gauss3_zero_mul_norm_sq {B : ℝ} (hB : 0 < B) :
    Integrable (fun v : R3 ↦ gauss3 0 B v * ‖v‖ ^ 2) volume ∧
      (∫ v : R3, gauss3 0 B v * ‖v‖ ^ 2) = 3 / (2 * B) := by
  let g : ℝ → ℝ := fun x ↦ Real.exp (-B * x ^ 2)
  have hg_int : Integrable g volume := integrable_exp_neg_mul_sq hB
  have hg_eval : (∫ x : ℝ, g x) = Real.sqrt (Real.pi / B) := integral_gaussian B
  have hx2_int : Integrable (fun x : ℝ ↦ x ^ 2 * g x) volume :=
    (integrable_rpow_mul_exp_neg_mul_sq hB (s := 2) (by norm_num)).congr
      (ae_of_all _ fun x ↦ by dsimp only [g]; rw [Real.rpow_two])
  have hx2_eval : (∫ x : ℝ, x ^ 2 * g x) = (1 / (2 * B)) * Real.sqrt (Real.pi / B) := by
    let v : ℝ → ℝ := fun x ↦ -(1 / (2 * B)) * g x
    have hv (x : ℝ) : HasDerivAt v (x * g x) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ -B * t ^ 2) (-2 * B * x) x :=
        ((hasDerivAt_pow 2 x).const_mul (-B)).congr_deriv (by simp [pow_one]; ring)
      exact (h1.exp.const_mul (-(1 / (2 * B)))).congr_deriv
        (by dsimp only [g]; field_simp [hB.ne'])
    have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ ↦ hasDerivAt_id x)
      (fun x _ ↦ hv x)
      (hx2_int.congr (ae_of_all _ fun x ↦ by dsimp only [Pi.mul_apply, id_eq]; ring))
      ((hg_int.const_mul (-(1 / (2 * B)))).congr (ae_of_all _ fun x ↦ by
        dsimp only [Pi.mul_apply, v]; ring))
      (((integrable_mul_exp_neg_mul_sq hB).const_mul (-(1 / (2 * B)))).congr
        (ae_of_all _ fun x ↦ by dsimp only [Pi.mul_apply, id_eq, v, g]; ring))
    rw [show (∫ x : ℝ, x ^ 2 * g x) = ∫ x : ℝ, id x * (x * g x) from
      integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only [id_eq]; ring), hibp]
    simp only [one_mul, v, integral_const_mul, hg_eval]; ring
  let c : ℝ := (B / Real.pi) ^ (3 / 2 : ℝ)
  have hc_pow : c = Real.sqrt (B / Real.pi) ^ 3 := by
    dsimp only [c]; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hcube : c * Real.sqrt (Real.pi / B) ^ 3 = 1 := by
    rw [hc_pow, ← mul_pow, ← Real.sqrt_mul (by positivity),
      show B / Real.pi * (Real.pi / B) = 1 by field_simp [hB.ne', Real.pi_pos.ne'],
      Real.sqrt_one, one_pow]
  have hme := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding
  have hfac (x : Fin 3 → ℝ) : gauss3 0 B (WithLp.toLp 2 x) = c * ∏ j : Fin 3, g (x j) := by
    rw [gauss3, sub_zero, PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs, Finset.mul_sum, Real.exp_sum, c, g]
  have hcoord (i : Fin 3) : Integrable (fun v : R3 ↦ gauss3 0 B v * (v i) ^ 2) volume ∧
      (∫ v : R3, gauss3 0 B v * (v i) ^ 2) = 1 / (2 * B) := by
    let ψi : Fin 3 → ℝ → ℝ := fun j t ↦ if j = i then t ^ 2 * g t else g t
    have hpt (x : Fin 3 → ℝ) :
        gauss3 0 B (WithLp.toLp 2 x) * ((WithLp.toLp 2 x) i) ^ 2 =
          c * ∏ j : Fin 3, ψi j (x j) := by
      rw [hfac x]; fin_cases i <;> simp [Fin.prod_univ_three, ψi] <;> ring
    refine ⟨((PiLp.volume_preserving_toLp (Fin 3)).integrable_comp_emb hme).mp (by
      rw [volume_pi]; simpa only [Function.comp_def, hpt] using (Integrable.fintype_prod (f := ψi)
        fun j ↦ by dsimp only [ψi]; split_ifs <;> assumption).const_mul c), ?_⟩
    rw [← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp hme
      (fun v ↦ gauss3 0 B v * (v i) ^ 2)]
    simp_rw [hpt]; rw [integral_const_mul, integral_fintype_prod_volume_eq_prod ψi]
    have hp : (∏ j : Fin 3, ∫ t : ℝ, ψi j t) =
        (1 / (2 * B)) * Real.sqrt (Real.pi / B) ^ 3 := by
      fin_cases i <;> simp [Fin.prod_univ_three, ψi, hg_eval, hx2_eval] <;> ring
    rw [hp, show c * ((1 / (2 * B)) * Real.sqrt (Real.pi / B) ^ 3) =
      (1 / (2 * B)) * (c * Real.sqrt (Real.pi / B) ^ 3) by ring, hcube, mul_one]
  have hsum_fn : (fun v : R3 ↦ gauss3 0 B v * ‖v‖ ^ 2) = fun v ↦
      (gauss3 0 B v * (v 0) ^ 2 + gauss3 0 B v * (v 1) ^ 2) + gauss3 0 B v * (v 2) ^ 2 :=
    funext fun v ↦ by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs]; ring
  have h01 := (hcoord 0).1.add (hcoord 1).1
  refine ⟨hsum_fn ▸ h01.add (hcoord 2).1, ?_⟩
  have h1 := integral_add h01 (hcoord 2).1; have h2 := integral_add (hcoord 0).1 (hcoord 1).1
  rw [hsum_fn]; dsimp only [Pi.add_apply] at h1 h2
  rw [h1, h2, (hcoord 0).2, (hcoord 1).2, (hcoord 2).2]; ring

private lemma integral_gauss3_mul_norm_sq (c : R3) {B : ℝ} (hB : 0 < B) :
    Integrable (fun v : R3 ↦ gauss3 c B v * ‖v‖ ^ 2) volume ∧
      (∫ v : R3, gauss3 c B v * ‖v‖ ^ 2) = ‖c‖ ^ 2 + 3 / (2 * B) := by
  obtain ⟨h0_sq, hev0⟩ := integral_gauss3_zero_mul_norm_sq hB
  have h0_int := integrable_gauss3 0 hB
  have h0_norm : Integrable (fun u : R3 ↦ gauss3 0 B u * ‖u‖) volume :=
    (h0_int.add h0_sq).mono'
      (((contDiff_gauss3 0 B).continuous.mul continuous_norm).measurable.aestronglyMeasurable)
      (ae_of_all _ fun u ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (gauss3_pos 0 hB u).le (norm_nonneg u))]
        dsimp only [Pi.add_apply]; nlinarith [(gauss3_pos 0 hB u).le, sq_nonneg (‖u‖ - 1)])
  have hin_int : Integrable (fun u : R3 ↦ gauss3 0 B u * ⟪u, c⟫_ℝ) volume :=
    (h0_norm.const_mul ‖c‖).mono' (((contDiff_gauss3 0 B).continuous.mul
      (continuous_id.inner continuous_const)).measurable).aestronglyMeasurable
      (ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gauss3_pos 0 hB u)]
        exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u c)
          (gauss3_pos 0 hB u).le).trans_eq (by ring))
  have hin_zero : (∫ u : R3, gauss3 0 B u * ⟪u, c⟫_ℝ) = 0 := by
    have hneg := (Measure.measurePreserving_neg (volume : Measure R3)).integral_comp
      measurableEmbedding_neg (fun u : R3 ↦ gauss3 0 B u * ⟪u, c⟫_ℝ)
    have hsym : (fun u : R3 ↦ gauss3 0 B (-u) * ⟪-u, c⟫_ℝ) =
        fun u ↦ -(gauss3 0 B u * ⟪u, c⟫_ℝ) := funext fun u ↦ by
      simp only [gauss3, sub_zero, norm_neg, inner_neg_left, mul_neg]
    rw [hsym, integral_neg] at hneg; linarith
  have hsplit : (fun u : R3 ↦ gauss3 c B (u + c) * ‖u + c‖ ^ 2) = fun u ↦
      (gauss3 0 B u * ‖u‖ ^ 2 + 2 * (gauss3 0 B u * ⟪u, c⟫_ℝ)) + ‖c‖ ^ 2 * gauss3 0 B u := by
    ext u; have hg : gauss3 c B (u + c) = gauss3 0 B u := by simp [gauss3]
    rw [hg, norm_add_sq_real]; ring
  have hsum_int : Integrable (fun u : R3 ↦ gauss3 c B (u + c) * ‖u + c‖ ^ 2) volume :=
    hsplit ▸ (h0_sq.add (hin_int.const_mul 2)).add (h0_int.const_mul (‖c‖ ^ 2))
  refine ⟨(hsum_int.comp_sub_right c).congr (ae_of_all _ fun u ↦ by simp), ?_⟩
  have hadd1 := integral_add (h0_sq.add (hin_int.const_mul 2)) (h0_int.const_mul (‖c‖ ^ 2))
  have hadd2 := integral_add h0_sq (hin_int.const_mul 2)
  simp only [Pi.add_apply] at hadd1 hadd2
  rw [← integral_add_right_eq_self (fun v : R3 ↦ gauss3 c B v * ‖v‖ ^ 2) c, hsplit, hadd1, hadd2,
    integral_const_mul, integral_const_mul, hev0, hin_zero, integral_gauss3 0 hB]; ring

private lemma integral_Ioi_r_exp_neg {c : ℝ} (hc : 0 < c) :
    (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r * Real.exp (-c * r ^ 2))) =
      ENNReal.ofReal (1 / (2 * c)) := by
  let F : ℝ → ℝ := fun r ↦ -(1 / (2 * c)) * Real.exp (-c * r ^ 2)
  have hF_deriv (r : ℝ) : HasDerivAt F (r * Real.exp (-c * r ^ 2)) r := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -c * t ^ 2) (-2 * c * r) r :=
      ((hasDerivAt_pow 2 r).const_mul (-c)).congr_deriv (by simp [pow_one]; ring)
    exact (h1.exp.const_mul (-(1 / (2 * c)))).congr_deriv (by field_simp [hc.ne'])
  have hF_tend : Tendsto F atTop (𝓝 0) := by
    have hexp : Tendsto (fun r : ℝ ↦ Real.exp (-c * r ^ 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg
        (neg_lt_zero.mpr hc) (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
    simpa [F, mul_assoc] using hexp.const_mul (-(1 / (2 * c)))
  have hint : IntegrableOn (fun r : ℝ ↦ r * Real.exp (-c * r ^ 2)) (Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg (hF_deriv 0).continuousAt.continuousWithinAt
      (fun r _ ↦ hF_deriv r) (fun r hr ↦ mul_nonneg hr.le (Real.exp_pos _).le) hF_tend
  have hev := integral_Ioi_of_hasDerivAt_of_tendsto (a := (0 : ℝ))
    (hF_deriv 0).continuousAt.continuousWithinAt (fun r _ ↦ hF_deriv r) hint hF_tend
  simp only [F, show (0 : ℝ) ^ 2 = 0 by norm_num, mul_zero, Real.exp_zero, mul_one,
    sub_neg_eq_add, zero_add] at hev
  rw [← ofReal_integral_eq_lintegral_ofReal hint (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg hr.le (Real.exp_pos _).le), hev]

private lemma integrable_and_integral_tsum_of_loc {T : ℕ → R3 → ℝ}
    (hT_cont : ∀ j, Continuous (T j)) (hT_nn : ∀ j v, 0 ≤ T j v)
    (hT_loc : ∀ v : R3, ∃ N : ℕ, ∀ j ≥ N, T j v = 0)
    {w : R3 → ℝ} (hw_cont : Continuous w) (hw_nn : ∀ v, 0 ≤ w v)
    (hTw_int : ∀ j, Integrable (fun v ↦ T j v * w v) volume)
    (hTw_bd : ∀ j, (∫ v : R3, T j v * w v) ≤ (2 : ℝ)⁻¹ ^ (j + 1)) :
    Integrable (fun v : R3 ↦ (∑' j : ℕ, T j v) * w v) volume ∧
      (∫ v : R3, (∑' j : ℕ, T j v) * w v) = ∑' j : ℕ, ∫ v : R3, T j v * w v := by
  have heq : (fun v : R3 ↦ (∑' j : ℕ, T j v) * w v) = fun v ↦ ∑' j : ℕ, T j v * w v :=
    funext fun _ ↦ tsum_mul_right.symm
  have hsum : (∑' j : ℕ, ∫⁻ v : R3, ‖T j v * w v‖ₑ) ≠ ⊤ := by
    have hle (j : ℕ) : (∫⁻ v : R3, ‖T j v * w v‖ₑ) ≤ (2⁻¹ : ℝ≥0∞) ^ j := by
      have h1 : (fun v : R3 ↦ ‖T j v * w v‖ₑ) = fun v ↦ ENNReal.ofReal (T j v * w v) :=
        funext fun v ↦ by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (hT_nn j v) (hw_nn v))]
      have hgeo : (2 : ℝ)⁻¹ ^ (j + 1) ≤ (2 : ℝ)⁻¹ ^ j := by
        rw [pow_succ']; exact mul_le_of_le_one_left (by positivity) (by norm_num)
      rw [h1, ← ofReal_integral_eq_lintegral_ofReal (hTw_int j)
        (ae_of_all _ fun v ↦ mul_nonneg (hT_nn j v) (hw_nn v))]
      refine (ENNReal.ofReal_le_ofReal ((hTw_bd j).trans hgeo)).trans ?_
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
        ENNReal.ofReal_ofNat]
    exact ne_top_of_le_ne_top (by rw [ENNReal.tsum_geometric]; norm_num) (tsum_le_tsum hle)
  have hmeas_sum : Measurable fun v : R3 ↦ (∑' j : ℕ, T j v) * w v :=
    (Measurable.tsum (fun j ↦ (hT_cont j).measurable)).mul hw_cont.measurable
  refine ⟨⟨hmeas_sum.aestronglyMeasurable, ?_⟩, ?_⟩
  · have hpt (v : R3) : ‖(∑' j : ℕ, T j v) * w v‖ₑ ≤ ∑' j : ℕ, ‖T j v * w v‖ₑ := by
      obtain ⟨N, hN⟩ := hT_loc v
      have hts : (∑' j : ℕ, T j v) = ∑ j ∈ Finset.range N, T j v :=
        tsum_eq_sum fun j hj ↦ hN j (by simpa [Finset.mem_range] using hj)
      rw [hts, Finset.sum_mul, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hT_nn j v) (hw_nn v)),
        ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg (hT_nn j v) (hw_nn v))]
      simp_rw [fun j ↦ Real.eNorm_eq_ofReal_abs (T j v * w v),
        fun j ↦ abs_of_nonneg (mul_nonneg (hT_nn j v) (hw_nn v))]
      exact sum_le_tsum (Finset.range N)
    refine lt_of_le_of_lt (lintegral_mono hpt) ?_
    have hmeas_j (j : ℕ) : Measurable fun v : R3 ↦ ‖T j v * w v‖ₑ :=
      ((hT_cont j).measurable.mul hw_cont.measurable).eNorm
    rw [lintegral_tsum fun j ↦ (hmeas_j j).aemeasurable]
    exact lt_top_iff_ne_top.mpr hsum
  · rw [heq]; exact integral_tsum (fun j ↦ (hTw_int j).1) hsum

private def ceE1 : R3 := EuclideanSpace.single 0 (1 : ℝ)

private lemma ceE1_norm : ‖ceE1‖ = 1 := by simp [ceE1, PiLp.norm_single]

private def ceBump : ContDiffBump (0 : R3) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private def ceB0 (a : ℝ) : ℝ := 4 * a + 4

private def ceB (a : ℝ) (j : ℕ) : ℝ := Real.exp (20 * (a + 1) * ((j : ℝ) + 2) ^ 2)

private def ceR (a : ℝ) (j : ℕ) : ℝ := Real.exp (-10 * (a + 1) * ((j : ℝ) + 2) ^ 2)

private def ceM (a : ℝ) (j : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ (j + 1) * Real.exp (-4 * (a + 1) * ((j : ℝ) + 2) ^ 2)

private def ceC (j : ℕ) : R3 := ((j : ℝ) + 1) • ceE1

private def ceTail (a : ℝ) (j : ℕ) (v : R3) : ℝ :=
  (ceM a j / 2) *
    (ceBump (v - ceC j) * gauss3 (ceC j) (ceB a j) v +
     ceBump (v + ceC j) * gauss3 (-ceC j) (ceB a j) v)

private lemma ceB_pos (a : ℝ) (j : ℕ) : 0 < ceB a j := Real.exp_pos _

private lemma ceR_pos (a : ℝ) (j : ℕ) : 0 < ceR a j := Real.exp_pos _

private lemma ceBr_eq_one (a : ℝ) (j : ℕ) : ceB a j * ceR a j ^ 2 = 1 := by
  dsimp only [ceB, ceR]; rw [← Real.exp_nat_mul, ← Real.exp_add]
  have h0 : 20 * (a + 1) * ((j : ℝ) + 2) ^ 2 +
      ((2 : ℕ) : ℝ) * (-10 * (a + 1) * ((j : ℝ) + 2) ^ 2) = 0 := by norm_num; ring
  rw [h0, Real.exp_zero]

private lemma ceR_lt {a : ℝ} (ha : 0 < a) (j : ℕ) : ceR a j < 1 / 4 := by
  have hexp : (4 : ℝ) < Real.exp (10 * (a + 1) * ((j : ℝ) + 2) ^ 2) := by
    have hj2 : (4 : ℝ) ≤ ((j : ℝ) + 2) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have hbig : (40 : ℝ) ≤ 10 * (a + 1) * ((j : ℝ) + 2) ^ 2 := by nlinarith
    linarith [Real.add_one_le_exp (10 * (a + 1) * ((j : ℝ) + 2) ^ 2)]
  rw [show ceR a j = (Real.exp (10 * (a + 1) * ((j : ℝ) + 2) ^ 2))⁻¹ by
    dsimp only [ceR]; rw [← Real.exp_neg]; congr 1; ring,
    inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  norm_num; exact hexp

private lemma ceC_norm (j : ℕ) : ‖ceC j‖ = (j : ℝ) + 1 := by
  dsimp only [ceC]; rw [norm_smul, Real.norm_of_nonneg (by positivity), ceE1_norm, mul_one]

private lemma ceTail_contDiff (a : ℝ) (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (ceTail a j) := by
  have hχ : ContDiff ℝ (⊤ : ℕ∞) (ceBump : R3 → ℝ) := ceBump.contDiff
  unfold ceTail
  exact contDiff_const.mul
    (((hχ.comp (contDiff_id.sub contDiff_const)).mul (contDiff_gauss3 (ceC j) (ceB a j))).add
     ((hχ.comp (contDiff_id.add contDiff_const)).mul (contDiff_gauss3 (-ceC j) (ceB a j))))

private lemma ceTail_nonneg (a : ℝ) (j : ℕ) (v : R3) : 0 ≤ ceTail a j v := by
  dsimp only [ceTail]
  exact mul_nonneg (by dsimp only [ceM]; positivity) (add_nonneg
    (mul_nonneg ceBump.nonneg (gauss3_pos _ (ceB_pos a j) _).le)
    (mul_nonneg ceBump.nonneg (gauss3_pos _ (ceB_pos a j) _).le))

private lemma ceTail_le_gauss (a : ℝ) (j : ℕ) (v : R3) :
    ceTail a j v ≤ (ceM a j / 2) * (gauss3 (ceC j) (ceB a j) v + gauss3 (-ceC j) (ceB a j) v) := by
  dsimp only [ceTail]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_of_le_one_left (gauss3_pos _ (ceB_pos a j) _).le ceBump.le_one)
    (mul_le_of_le_one_left (gauss3_pos _ (ceB_pos a j) _).le ceBump.le_one))
    (by dsimp only [ceM]; positivity)

private lemma ceTail_supp {a : ℝ} {j : ℕ} {v : R3} (hv : ceTail a j v ≠ 0) :
    (j : ℝ) + 1 / 2 < ‖v‖ ∧ ‖v‖ < (j : ℝ) + 2 := by
  have hcase : ‖v - ceC j‖ < 1 / 2 ∨ ‖v + ceC j‖ < 1 / 2 := by
    by_contra hcon; push Not at hcon
    have h1 : ceBump (v - ceC j) = 0 :=
      ceBump.zero_of_le_dist (by simpa [ceBump, dist_zero_right] using hcon.1)
    have h2 : ceBump (v + ceC j) = 0 :=
      ceBump.zero_of_le_dist (by simpa [ceBump, dist_zero_right] using hcon.2)
    apply hv; dsimp only [ceTail]; rw [h1, h2]; ring
  rcases hcase with h | h
  · have h1 : ‖ceC j‖ ≤ ‖v - ceC j‖ + ‖v‖ := by
      have ht := norm_add_le (ceC j - v) v; rwa [sub_add_cancel, norm_sub_rev] at ht
    have h2 := norm_add_le (v - ceC j) (ceC j); rw [sub_add_cancel] at h2
    rw [ceC_norm j] at h1 h2; exact ⟨by linarith, by linarith⟩
  · have h1 : ‖ceC j‖ ≤ ‖v + ceC j‖ + ‖v‖ := by
      have ht := norm_sub_le (v + ceC j) v; rwa [add_sub_cancel_left] at ht
    have h2 := norm_add_le (v + ceC j) (-ceC j)
    rw [add_neg_cancel_right, norm_neg] at h2
    rw [ceC_norm j] at h1 h2; exact ⟨by linarith, by linarith⟩

private lemma ceTail_zero_of_le {a : ℝ} {j : ℕ} {v : R3} (hv : ‖v‖ ≤ (j : ℝ) + 1 / 2) :
    ceTail a j v = 0 := by
  by_contra hne; linarith [(ceTail_supp hne).1]

private lemma ceTail_int (a : ℝ) (j : ℕ) : Integrable (ceTail a j) volume :=
  (((integrable_gauss3 (ceC j) (ceB_pos a j)).add
    (integrable_gauss3 (-ceC j) (ceB_pos a j))).const_mul (ceM a j / 2)).mono'
    (ceTail_contDiff a j).continuous.aestronglyMeasurable
    (ae_of_all _ fun v ↦ by
      rw [Real.norm_of_nonneg (ceTail_nonneg a j v)]; exact ceTail_le_gauss a j v)

private lemma ceTail_mass_le (a : ℝ) (j : ℕ) : (∫ v : R3, ceTail a j v) ≤ ceM a j := by
  have hm_int := ((integrable_gauss3 (ceC j) (ceB_pos a j)).add
    (integrable_gauss3 (-ceC j) (ceB_pos a j))).const_mul (ceM a j / 2)
  refine (integral_mono (ceTail_int a j) hm_int (ceTail_le_gauss a j)).trans_eq ?_
  have hadd := integral_add (integrable_gauss3 (ceC j) (ceB_pos a j))
    (integrable_gauss3 (-ceC j) (ceB_pos a j))
  rw [integral_const_mul]; dsimp only [Pi.add_apply]
  rw [hadd, integral_gauss3 _ (ceB_pos a j), integral_gauss3 _ (ceB_pos a j)]; ring

private lemma ceM_le_geo {a : ℝ} (ha : 0 < a) (j : ℕ) : ceM a j ≤ (2 : ℝ)⁻¹ ^ (j + 1) := by
  dsimp only [ceM]; exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)))

private lemma ceM_le_quarter {a : ℝ} (ha : 0 < a) (j : ℕ) :
    ceM a j ≤ (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ (j + 1) := by
  have h16 : (16 : ℝ) ≤ 4 * (a + 1) * ((j : ℝ) + 2) ^ 2 := by
    have hj2 : (4 : ℝ) ≤ ((j : ℝ) + 2) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
    nlinarith
  have hexp : Real.exp (-4 * (a + 1) * ((j : ℝ) + 2) ^ 2) ≤ 1 / 4 := by
    rw [show -4 * (a + 1) * ((j : ℝ) + 2) ^ 2 = -(4 * (a + 1) * ((j : ℝ) + 2) ^ 2) by ring,
      Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_le_exp (4 * (a + 1) * ((j : ℝ) + 2) ^ 2)]
  dsimp only [ceM]; calc (2 : ℝ)⁻¹ ^ (j + 1) * Real.exp (-4 * (a + 1) * ((j : ℝ) + 2) ^ 2)
      ≤ (2 : ℝ)⁻¹ ^ (j + 1) * (1 / 4) := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (1 / 4) * (2 : ℝ)⁻¹ ^ (j + 1) := by ring

private lemma ceTail_sq_bound {a : ℝ} (ha : 0 < a) (j : ℕ) :
    Integrable (fun v : R3 ↦ ceTail a j v * ‖v‖ ^ 2) volume ∧
      (∫ v : R3, ceTail a j v * ‖v‖ ^ 2) ≤ (1 / 32 : ℝ) * (2 : ℝ)⁻¹ ^ (j + 1) := by
  have hle (v : R3) : ceTail a j v * ‖v‖ ^ 2 ≤ ((j : ℝ) + 2) ^ 2 * ceTail a j v := by
    by_cases h0 : ceTail a j v = 0
    · simp [h0]
    · have hsq : ‖v‖ ^ 2 ≤ ((j : ℝ) + 2) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg v]) (ceTail_supp h0).2.le
      exact (mul_le_mul_of_nonneg_left hsq (ceTail_nonneg a j v)).trans_eq (mul_comm _ _)
  have hint : Integrable (fun v : R3 ↦ ceTail a j v * ‖v‖ ^ 2) volume :=
    ((ceTail_int a j).const_mul (((j : ℝ) + 2) ^ 2)).mono'
      (((ceTail_contDiff a j).continuous.mul
        (continuous_norm.pow 2)).measurable.aestronglyMeasurable)
      (ae_of_all _ fun v ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (ceTail_nonneg a j v) (sq_nonneg _))]; exact hle v)
  refine ⟨hint, ?_⟩
  have hint_le : (∫ v : R3, ceTail a j v * ‖v‖ ^ 2) ≤ ((j : ℝ) + 2) ^ 2 * ceM a j := by
    have h1 := integral_mono hint ((ceTail_int a j).const_mul (((j : ℝ) + 2) ^ 2)) hle
    rw [integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (ceTail_mass_le a j) (sq_nonneg _))
  let x : ℝ := ((j : ℝ) + 2) ^ 2
  have hx4 : 4 ≤ x := by dsimp only [x]; nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hexp_pow := Real.pow_div_factorial_le_exp (4 * x) (by positivity) 2
  norm_num [Nat.factorial] at hexp_pow
  have hx_exp : x * Real.exp (-4 * (a + 1) * x) ≤ 1 / 32 := by
    have h1 : Real.exp (4 * x) ≤ Real.exp (4 * (a + 1) * x) := Real.exp_le_exp.mpr (by nlinarith)
    have h2 : 8 * x ^ 2 ≤ Real.exp (4 * (a + 1) * x) :=
      (by linarith : 8 * x ^ 2 ≤ (4 * x) ^ 2 / 2).trans (hexp_pow.trans h1)
    have h3 : 32 * x ≤ Real.exp (4 * (a + 1) * x) := (by nlinarith : 32 * x ≤ 8 * x ^ 2).trans h2
    rw [show -4 * (a + 1) * x = -(4 * (a + 1) * x) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith
  calc (∫ v : R3, ceTail a j v * ‖v‖ ^ 2) ≤ x * ceM a j := hint_le
    _ = (2 : ℝ)⁻¹ ^ (j + 1) * (x * Real.exp (-4 * (a + 1) * x)) := by dsimp only [ceM, x]; ring
    _ ≤ (2 : ℝ)⁻¹ ^ (j + 1) * (1 / 32) := mul_le_mul_of_nonneg_left hx_exp (by positivity)
    _ = (1 / 32 : ℝ) * (2 : ℝ)⁻¹ ^ (j + 1) := by ring

private lemma ceTail_exp_bd {a : ℝ} (ha : 0 < a) (j : ℕ) :
    Integrable (fun v : R3 ↦ ceTail a j v * Real.exp (2 * a * ‖v‖ ^ 2)) volume ∧
      (∫ v : R3, ceTail a j v * Real.exp (2 * a * ‖v‖ ^ 2)) ≤ (2 : ℝ)⁻¹ ^ (j + 1) := by
  have hle (v : R3) : ceTail a j v * Real.exp (2 * a * ‖v‖ ^ 2) ≤
      Real.exp (2 * a * ((j : ℝ) + 2) ^ 2) * ceTail a j v := by
    by_cases h0 : ceTail a j v = 0
    · simp [h0]
    · have hbd := sq_le_sq' (by linarith [norm_nonneg v]) (ceTail_supp h0).2.le
      have hexp : Real.exp (2 * a * ‖v‖ ^ 2) ≤ Real.exp (2 * a * ((j : ℝ) + 2) ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact (mul_le_mul_of_nonneg_left hexp (ceTail_nonneg a j v)).trans_eq (mul_comm _ _)
  have hint : Integrable (fun v : R3 ↦ ceTail a j v * Real.exp (2 * a * ‖v‖ ^ 2)) volume :=
    ((ceTail_int a j).const_mul (Real.exp (2 * a * ((j : ℝ) + 2) ^ 2))).mono'
      (((ceTail_contDiff a j).continuous.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_norm.pow 2)))).measurable.aestronglyMeasurable)
      (ae_of_all _ fun v ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (ceTail_nonneg a j v) (Real.exp_pos _).le)]
        exact hle v)
  refine ⟨hint, ?_⟩
  have h1 : (∫ v : R3, ceTail a j v * Real.exp (2 * a * ‖v‖ ^ 2)) ≤
      Real.exp (2 * a * ((j : ℝ) + 2) ^ 2) * ceM a j := by
    have hm := integral_mono hint ((ceTail_int a j).const_mul _) hle
    rw [integral_const_mul] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left (ceTail_mass_le a j) (Real.exp_pos _).le)
  refine h1.trans ?_; dsimp only [ceM]
  rw [mul_left_comm, ← Real.exp_add]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by
    have hj2 : (0 : ℝ) ≤ ((j : ℝ) + 2) ^ 2 := sq_nonneg _; nlinarith))

private def ceMassT (a : ℝ) : ℝ := ∑' j : ℕ, ∫ v : R3, ceTail a j v

private def ceEnergyT (a : ℝ) : ℝ := ∑' j : ℕ, ∫ v : R3, ceTail a j v * ‖v‖ ^ 2

private def ceAlpha1 (a : ℝ) : ℝ :=
  ((1 - ceEnergyT a) - (1 - ceMassT a) * (3 / (2 * ceB0 a))) / 4

private def ceAlpha0 (a : ℝ) : ℝ := (1 - ceMassT a) - ceAlpha1 a

private def ceDensity (a : ℝ) (v : R3) : ℝ :=
  ceAlpha0 a * gauss3 0 (ceB0 a) v +
    ceAlpha1 a * ((1 / 2 : ℝ) * (gauss3 (2 • ceE1) (ceB0 a) v + gauss3 (-2 • ceE1) (ceB0 a) v)) +
    ∑' j : ℕ, ceTail a j v

private lemma ceAlpha_pos {a : ℝ} (ha : 0 < a) : 0 < ceAlpha0 a ∧ 0 < ceAlpha1 a := by
  have hgeo_sum : Summable (fun j : ℕ ↦ (2 : ℝ)⁻¹ ^ (j + 1)) := by
    simpa [pow_succ'] using summable_geometric_two.mul_left (1 / 2 : ℝ)
  have hgeo_eval : (∑' j : ℕ, (2 : ℝ)⁻¹ ^ (j + 1)) = 1 := by
    simp_rw [pow_succ', tsum_mul_left]; rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, tsum_geometric_two]
    norm_num
  have hMT_sum : Summable fun j : ℕ ↦ ∫ v : R3, ceTail a j v := Summable.of_nonneg_of_le
    (fun j ↦ integral_nonneg (ceTail_nonneg a j))
    (fun j ↦ (ceTail_mass_le a j).trans (ceM_le_quarter ha j)) (hgeo_sum.mul_left _)
  have hET_sum : Summable fun j : ℕ ↦ ∫ v : R3, ceTail a j v * ‖v‖ ^ 2 := Summable.of_nonneg_of_le
    (fun j ↦ integral_nonneg fun v ↦ mul_nonneg (ceTail_nonneg a j v) (sq_nonneg _))
    (fun j ↦ (ceTail_sq_bound ha j).2) (hgeo_sum.mul_left _)
  have hMT_nn : 0 ≤ ceMassT a := tsum_nonneg fun j ↦ integral_nonneg (ceTail_nonneg a j)
  have hMT_le : ceMassT a ≤ 1 / 4 := (hMT_sum.tsum_le_tsum (fun j ↦ (ceTail_mass_le a j).trans
    (ceM_le_quarter ha j)) (hgeo_sum.mul_left _)).trans_eq
    (by rw [tsum_mul_left, hgeo_eval, mul_one])
  have hET_nn : 0 ≤ ceEnergyT a := tsum_nonneg fun j ↦ integral_nonneg fun v ↦
    mul_nonneg (ceTail_nonneg a j v) (sq_nonneg _)
  have hET_le : ceEnergyT a ≤ 1 / 32 := (hET_sum.tsum_le_tsum
    (fun j ↦ (ceTail_sq_bound ha j).2) (hgeo_sum.mul_left _)).trans_eq
    (by rw [tsum_mul_left, hgeo_eval, mul_one])
  have he₀_pos : 0 < 3 / (2 * ceB0 a) := by dsimp only [ceB0]; positivity
  have he₀_lt : 3 / (2 * ceB0 a) < 3 / 8 := by
    dsimp only [ceB0]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  dsimp only [ceAlpha0, ceAlpha1]; constructor <;> nlinarith

private lemma ceTail_pt_loc (a : ℝ) (v : R3) : ∃ N : ℕ, ∀ j ≥ N, ceTail a j v = 0 :=
  ⟨Nat.ceil ‖v‖ + 1, fun j hj ↦ ceTail_zero_of_le (by
    have hj_r : (Nat.ceil ‖v‖ : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hj
    linarith [Nat.le_ceil ‖v‖])⟩

private lemma ceDensity_props {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ (⊤ : ℕ∞) (ceDensity a) ∧ (∀ v, 0 < ceDensity a v) ∧
      IsNormalizedInitialDatum (ceDensity a) ∧
      Integrable (fun v ↦ ceDensity a v * Real.exp (2 * a * ‖v‖ ^ 2)) volume := by
  obtain ⟨hα₀_pos, hα₁_pos⟩ := ceAlpha_pos ha
  have hB₀ : 0 < ceB0 a := by dsimp only [ceB0]; positivity
  have hB₀_4a : 4 * a < ceB0 a := by dsimp only [ceB0]; linarith
  have hT_loc (v₀ : R3) : ∀ᶠ v in 𝓝 v₀,
      (∑' j : ℕ, ceTail a j v) = ∑ j ∈ Finset.range (Nat.ceil ‖v₀‖ + 1), ceTail a j v :=
    Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds v₀ zero_lt_one) fun v hv ↦ by
      rw [mem_ball, dist_eq_norm] at hv
      have hv_bd : ‖v‖ < (Nat.ceil ‖v₀‖ : ℝ) + 1 := by
        have h := norm_add_le (v - v₀) v₀; rw [sub_add_cancel] at h
        linarith [Nat.le_ceil ‖v₀‖]
      exact tsum_eq_sum fun j hj ↦ ceTail_zero_of_le (by
        have hj_r : (Nat.ceil ‖v₀‖ : ℝ) + 1 ≤ (j : ℝ) := by
          exact_mod_cast (by simpa [Finset.mem_range] using hj : Nat.ceil ‖v₀‖ + 1 ≤ j)
        linarith)
  have hTsum_contDiff : ContDiff ℝ (⊤ : ℕ∞) (fun v : R3 ↦ ∑' j : ℕ, ceTail a j v) :=
    contDiff_iff_contDiffAt.mpr fun v₀ ↦
      ((ContDiff.sum (fun j _ ↦ ceTail_contDiff a j)).contDiffAt).congr_of_eventuallyEq
        (hT_loc v₀)
  have hf_contDiff : ContDiff ℝ (⊤ : ℕ∞) (ceDensity a) :=
    ((contDiff_const.mul (contDiff_gauss3 0 (ceB0 a))).add
      (contDiff_const.mul (contDiff_const.mul ((contDiff_gauss3 (2 • ceE1) (ceB0 a)).add
        (contDiff_gauss3 (-2 • ceE1) (ceB0 a)))))).add hTsum_contDiff
  have hf_pos (v : R3) : 0 < ceDensity a v := by
    have hH₁_nn : 0 ≤ (1 / 2 : ℝ) * (gauss3 (2 • ceE1) (ceB0 a) v +
        gauss3 (-2 • ceE1) (ceB0 a) v) := mul_nonneg (by positivity)
      (add_nonneg (gauss3_pos _ hB₀ v).le (gauss3_pos _ hB₀ v).le)
    have hTsum_nn : 0 ≤ ∑' j : ℕ, ceTail a j v := tsum_nonneg fun j ↦ ceTail_nonneg a j v
    dsimp only [ceDensity]
    linarith [mul_pos hα₀_pos (gauss3_pos 0 hB₀ v), mul_nonneg hα₁_pos.le hH₁_nn]
  have hf_even (v : R3) : ceDensity a (-v) = ceDensity a v := by
    have hH₀_ev : gauss3 0 (ceB0 a) (-v) = gauss3 0 (ceB0 a) v := by simp [gauss3]
    have hH₁_ev : gauss3 (2 • ceE1) (ceB0 a) (-v) + gauss3 (-2 • ceE1) (ceB0 a) (-v) =
        gauss3 (2 • ceE1) (ceB0 a) v + gauss3 (-2 • ceE1) (ceB0 a) v := by
      have hn1 : ‖-v - 2 • ceE1‖ = ‖v - (-2 • ceE1)‖ := by
        rw [show -v - 2 • ceE1 = -(v - (-2 • ceE1)) by abel, norm_neg]
      have hn2 : ‖-v - (-2 • ceE1)‖ = ‖v - 2 • ceE1‖ := by
        rw [show -v - (-2 • ceE1) = -(v - 2 • ceE1) by abel, norm_neg]
      dsimp only [gauss3]; rw [hn1, hn2]; ring
    have hT_ev (j : ℕ) : ceTail a j (-v) = ceTail a j v := by
      have hx1 : ceBump (-v - ceC j) = ceBump (v + ceC j) := by
        rw [show -v - ceC j = -(v + ceC j) by abel, ceBump.neg]
      have hx2 : ceBump (-v + ceC j) = ceBump (v - ceC j) := by
        rw [show -v + ceC j = -(v - ceC j) by abel, ceBump.neg]
      have hn1 : ‖-v - ceC j‖ = ‖v - (-ceC j)‖ := by
        rw [show -v - ceC j = -(v - (-ceC j)) by abel, norm_neg]
      have hn2 : ‖-v - (-ceC j)‖ = ‖v - ceC j‖ := by
        rw [show -v - (-ceC j) = -(v - ceC j) by abel, norm_neg]
      dsimp only [ceTail, gauss3]; rw [hx1, hx2, hn1, hn2]; ring
    dsimp only [ceDensity]; rw [hH₀_ev, hH₁_ev]; simp_rw [hT_ev]
  obtain ⟨hTsum_int, hTsum_eval⟩ := integrable_and_integral_tsum_of_loc
    (fun j ↦ (ceTail_contDiff a j).continuous) (ceTail_nonneg a) (ceTail_pt_loc a)
    continuous_const (fun _ ↦ zero_le_one) (fun j ↦ by simpa only [mul_one] using ceTail_int a j)
    (fun j ↦ by simpa only [mul_one] using (ceTail_mass_le a j).trans (ceM_le_geo ha j))
  obtain ⟨hTsum_sq_int, hTsum_sq_eval⟩ := integrable_and_integral_tsum_of_loc
    (fun j ↦ (ceTail_contDiff a j).continuous) (ceTail_nonneg a) (ceTail_pt_loc a)
    (by fun_prop : Continuous fun v : R3 ↦ ‖v‖ ^ 2) (fun _ ↦ sq_nonneg _)
    (fun j ↦ (ceTail_sq_bound ha j).1)
    (fun j ↦ (ceTail_sq_bound ha j).2.trans (mul_le_of_le_one_left (by positivity) (by norm_num)))
  obtain ⟨hTsum_exp_int, _⟩ := integrable_and_integral_tsum_of_loc
    (fun j ↦ (ceTail_contDiff a j).continuous) (ceTail_nonneg a) (ceTail_pt_loc a)
    (by fun_prop : Continuous fun v : R3 ↦ Real.exp (2 * a * ‖v‖ ^ 2))
    (fun _ ↦ (Real.exp_pos _).le) (fun j ↦ (ceTail_exp_bd ha j).1)
    (fun j ↦ (ceTail_exp_bd ha j).2)
  let H₁ : R3 → ℝ := fun v ↦
    (1 / 2 : ℝ) * (gauss3 (2 • ceE1) (ceB0 a) v + gauss3 (-2 • ceE1) (ceB0 a) v)
  have hH₁_int : Integrable H₁ volume :=
    ((integrable_gauss3 (2 • ceE1) hB₀).add (integrable_gauss3 (-2 • ceE1) hB₀)).const_mul (1 / 2)
  have hH₁_mass : (∫ v : R3, H₁ v) = 1 := by
    dsimp only [H₁]; rw [integral_const_mul, integral_add (integrable_gauss3 _ hB₀)
      (integrable_gauss3 _ hB₀), integral_gauss3 _ hB₀, integral_gauss3 _ hB₀]; ring
  have hH₁_sq_int : Integrable (fun v : R3 ↦ H₁ v * ‖v‖ ^ 2) volume ∧
      (∫ v : R3, H₁ v * ‖v‖ ^ 2) = 4 + 3 / (2 * ceB0 a) := by
    have h1 := integral_gauss3_mul_norm_sq (2 • ceE1) hB₀
    have h2 := integral_gauss3_mul_norm_sq (-2 • ceE1) hB₀
    have h2e₁ : ‖(2 • ceE1 : R3)‖ ^ 2 = 4 := by
      rw [show (2 • ceE1 : R3) = (2 : ℝ) • ceE1 by module, norm_smul, Real.norm_ofNat, ceE1_norm]
      norm_num
    have hm2e₁ : ‖(-2 • ceE1 : R3)‖ ^ 2 = 4 := by
      rw [show (-2 • ceE1 : R3) = (-2 : ℝ) • ceE1 by module, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos zero_lt_two, ceE1_norm]; norm_num
    have hfn : (fun v : R3 ↦ H₁ v * ‖v‖ ^ 2) = fun v ↦ (1 / 2 : ℝ) *
        (gauss3 (2 • ceE1) (ceB0 a) v * ‖v‖ ^ 2 + gauss3 (-2 • ceE1) (ceB0 a) v * ‖v‖ ^ 2) :=
      funext fun _ ↦ by dsimp only [H₁]; ring
    rw [hfn]; refine ⟨(h1.1.add h2.1).const_mul _, ?_⟩
    rw [integral_const_mul, integral_add h1.1 h2.1, h1.2, h2.2, h2e₁, hm2e₁]; ring
  have h0_int : Integrable (fun v : R3 ↦ ceAlpha0 a * gauss3 0 (ceB0 a) v) volume :=
    (integrable_gauss3 0 hB₀).const_mul (ceAlpha0 a)
  have h1_int : Integrable (fun v : R3 ↦ ceAlpha1 a * H₁ v) volume := hH₁_int.const_mul (ceAlpha1 a)
  have hT_int' : Integrable (fun v : R3 ↦ ∑' j : ℕ, ceTail a j v) volume := by
    simpa only [mul_one] using hTsum_int
  have hT_eval' : (∫ v : R3, ∑' j : ℕ, ceTail a j v) = ceMassT a := by
    dsimp only [ceMassT]; simpa only [mul_one] using hTsum_eval
  have hf_int : Integrable (ceDensity a) volume := (h0_int.add h1_int).add hT_int'
  have hf_mass : (∫ v : R3, ceDensity a v) = 1 := by
    change ∫ v : R3, (ceAlpha0 a * gauss3 0 (ceB0 a) v + ceAlpha1 a * H₁ v) +
      ∑' j : ℕ, ceTail a j v = 1
    have hadd1 := integral_add (h0_int.add h1_int) hT_int'
    have hadd2 := integral_add h0_int h1_int
    simp only [Pi.add_apply] at hadd1 hadd2
    rw [hadd1, hadd2, integral_const_mul, integral_const_mul, integral_gauss3 0 hB₀, hH₁_mass,
      hT_eval']
    dsimp only [ceAlpha0]; ring
  have h0_sq := integral_gauss3_zero_mul_norm_sq hB₀
  have h0_sq_m : Integrable (fun v : R3 ↦ ceAlpha0 a * (gauss3 0 (ceB0 a) v * ‖v‖ ^ 2)) volume :=
    h0_sq.1.const_mul (ceAlpha0 a)
  have h1_sq_m : Integrable (fun v : R3 ↦ ceAlpha1 a * (H₁ v * ‖v‖ ^ 2)) volume :=
    hH₁_sq_int.1.const_mul (ceAlpha1 a)
  have hT_sq_m : Integrable (fun v : R3 ↦ (∑' j : ℕ, ceTail a j v) * ‖v‖ ^ 2) volume :=
    hTsum_sq_int
  have hf_sq_fn : (fun v : R3 ↦ ceDensity a v * ‖v‖ ^ 2) = fun v ↦
      (ceAlpha0 a * (gauss3 0 (ceB0 a) v * ‖v‖ ^ 2) + ceAlpha1 a * (H₁ v * ‖v‖ ^ 2)) +
        (∑' j : ℕ, ceTail a j v) * ‖v‖ ^ 2 := funext fun _ ↦ by dsimp only [ceDensity, H₁]; ring
  have hf_sq_int : Integrable (fun v : R3 ↦ ceDensity a v * ‖v‖ ^ 2) volume :=
    hf_sq_fn ▸ (h0_sq_m.add h1_sq_m).add hT_sq_m
  have hf_sq : (∫ v : R3, ceDensity a v * ‖v‖ ^ 2) = 1 := by
    have hadd1 := integral_add (h0_sq_m.add h1_sq_m) hT_sq_m
    have hadd2 := integral_add h0_sq_m h1_sq_m
    simp only [Pi.add_apply] at hadd1 hadd2
    rw [hf_sq_fn, hadd1, hadd2, integral_const_mul, integral_const_mul, h0_sq.2, hH₁_sq_int.2,
      hTsum_sq_eval]
    change ceAlpha0 a * (3 / (2 * ceB0 a)) + ceAlpha1 a * (4 + 3 / (2 * ceB0 a)) + ceEnergyT a = 1
    dsimp only [ceAlpha0, ceAlpha1]; ring
  have hf_mom (i : Fin 3) : (∫ v : R3, ceDensity a v * v i) = 0 := by
    have hint_i : Integrable (fun v : R3 ↦ ceDensity a v * v i) volume :=
      (hf_int.add hf_sq_int).mono' (hf_contDiff.continuous.mul (PiLp.continuous_apply 2
        (fun _ : Fin 3 ↦ ℝ) i)).measurable.aestronglyMeasurable (ae_of_all _ fun v ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hf_pos v)]
        have hv : |v i| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
        dsimp only [Pi.add_apply]; nlinarith [(hf_pos v).le, sq_nonneg (‖v‖ - 1)])
    have hneg := (Measure.measurePreserving_neg (volume : Measure R3)).integral_comp
      measurableEmbedding_neg (fun v : R3 ↦ ceDensity a v * v i)
    have hsym : (fun v : R3 ↦ ceDensity a (-v) * (-v) i) = fun v ↦ -(ceDensity a v * v i) :=
      funext fun v ↦ by rw [hf_even v, PiLp.neg_apply]; ring
    rw [hsym, integral_neg] at hneg; linarith
  have hf_exp_int :
      Integrable (fun v : R3 ↦ ceDensity a v * Real.exp (2 * a * ‖v‖ ^ 2)) volume := by
    have hfn : (fun v : R3 ↦ ceDensity a v * Real.exp (2 * a * ‖v‖ ^ 2)) = fun v ↦
        (ceAlpha0 a * (gauss3 0 (ceB0 a) v * Real.exp (2 * a * ‖v‖ ^ 2)) +
          ceAlpha1 a * ((1 / 2 : ℝ) * (gauss3 (2 • ceE1) (ceB0 a) v * Real.exp (2 * a * ‖v‖ ^ 2) +
            gauss3 (-2 • ceE1) (ceB0 a) v * Real.exp (2 * a * ‖v‖ ^ 2)))) +
          (∑' j : ℕ, ceTail a j v) * Real.exp (2 * a * ‖v‖ ^ 2) := funext fun _ ↦ by
      dsimp only [ceDensity]; ring
    rw [hfn]; exact (((integrable_gauss3_mul_exp ha.le 0 hB₀_4a).const_mul (ceAlpha0 a)).add
      ((((integrable_gauss3_mul_exp ha.le (2 • ceE1) hB₀_4a).add
        (integrable_gauss3_mul_exp ha.le (-2 • ceE1) hB₀_4a)).const_mul (1 / 2)).const_mul
        (ceAlpha1 a))).add hTsum_exp_int
  exact ⟨hf_contDiff, hf_pos, ⟨hf_contDiff.continuous.measurable, fun v ↦ (hf_pos v).le, hf_int,
    hf_mass, hf_mom, hf_sq_int, hf_sq⟩, hf_exp_int⟩

private lemma r_mul_maxwellian_le {a b : ℝ} (ha : 0 ≤ a) (v₁ : R3) (ω : S2) {r : ℝ} (hr : 0 < r) :
    r * Real.exp (-a * ‖v₁ + r • ω.1‖ ^ 2 + b) ≤
      Real.exp (a * ‖v₁‖ ^ 2 + b) * (r * Real.exp (-(a / 2) * r ^ 2)) := by
  have hω1 : ‖ω.1‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
  have htri : r ^ 2 ≤ 2 * ‖v₁ + r • ω.1‖ ^ 2 + 2 * ‖v₁‖ ^ 2 := by
    have h1 : r ≤ ‖v₁ + r • ω.1‖ + ‖v₁‖ := by
      have hsub := norm_sub_le (v₁ + r • ω.1) v₁
      rwa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le, hω1, mul_one] at hsub
    have h2 : (‖v₁ + r • ω.1‖ - ‖v₁‖) ^ 2 ≥ 0 := sq_nonneg _
    nlinarith [norm_nonneg (v₁ + r • ω.1), norm_nonneg v₁]
  have hexp : Real.exp (-a * ‖v₁ + r • ω.1‖ ^ 2 + b) ≤
      Real.exp (a * ‖v₁‖ ^ 2 + b) * Real.exp (-(a / 2) * r ^ 2) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [htri, ha])
  calc r * Real.exp (-a * ‖v₁ + r • ω.1‖ ^ 2 + b)
      ≤ r * (Real.exp (a * ‖v₁‖ ^ 2 + b) * Real.exp (-(a / 2) * r ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp hr.le
    _ = Real.exp (a * ‖v₁‖ ^ 2 + b) * (r * Real.exp (-(a / 2) * r ^ 2)) := by ring

private lemma ceDensity_gainLI_ge {a : ℝ} (ha : 0 < a) (b : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hf_meas : Measurable (ceDensity a)) :
    ENNReal.ofReal ((4 * Real.pi / 3) * Real.exp (-a + b) * ((k : ℝ) + 1)⁻¹ *
      ((ceM a (k - 1) / 2) * (ceB a (k - 1) / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-1) *
        (Real.pi * ceR a (k - 1) ^ 2))) ≤
      gainLI 1 (fun w ↦ ENNReal.ofReal (ceDensity a w))
        (fun w ↦ ENNReal.ofReal (Real.exp (-a * ‖w‖ ^ 2 + b))) ((k : ℝ) • ceE1) := by
  let v₁ : R3 := (k : ℝ) • ceE1; let j₀ : ℕ := k - 1
  have hk_pos : 0 < (k : ℝ) := by exact_mod_cast hk
  have hv₁_norm : ‖v₁‖ = (k : ℝ) := by
    dsimp only [v₁]; rw [norm_smul, Real.norm_of_nonneg hk_pos.le, ceE1_norm, mul_one]
  have hj₀_add : (j₀ : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk
  have hcj₀ : ceC j₀ = v₁ := by dsimp only [ceC, v₁]; rw [hj₀_add]
  obtain ⟨hα₀_pos, hα₁_pos⟩ := ceAlpha_pos ha
  have hB₀ : 0 < ceB0 a := by dsimp only [ceB0]; positivity
  let M : R3 → ℝ := fun w ↦ Real.exp (-a * ‖w‖ ^ 2 + b)
  have hM_meas : Measurable M := (Real.continuous_exp.comp
    ((continuous_const.mul (continuous_norm.pow 2)).add continuous_const)).measurable
  rw [inelasticGainLIntegral_eq_carleman zero_lt_one hf_meas.ennreal_ofReal hM_meas.ennreal_ofReal
    v₁, restitutionBeta_one, one_pow, div_one, ENNReal.ofReal_one, one_mul]
  simp_rw [carlemanPoint_one]
  refine le_trans ?_ (setLIntegral_le_lintegral (ball (0 : R3) 1) _)
  have hball_pt (v : R3) (hv : v ∈ ball (0 : R3) 1) :
      ENNReal.ofReal (Real.exp (-a + b) * ((k : ℝ) + 1)⁻¹ *
        ((ceM a j₀ / 2) * (ceB a j₀ / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-1) *
          (Real.pi * ceR a j₀ ^ 2))) ≤
        ENNReal.ofReal (M v) * ENNReal.ofReal ‖v₁ - v‖⁻¹ *
          ∫⁻ vStar, ENNReal.ofReal (ceDensity a vStar) ∂pMeas v₁ (v - v₁) := by
    rw [mem_ball_zero_iff] at hv
    have hne : v - v₁ ≠ 0 := fun h ↦ by
      have hv_eq : v = v₁ := sub_eq_zero.mp h; rw [hv_eq, hv₁_norm] at hv; linarith
    have hM_ge : ENNReal.ofReal (Real.exp (-a + b)) ≤ ENNReal.ofReal (M v) := by
      have hsq : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith [hsq, ha]))
    have hdist_le : ‖v₁ - v‖ ≤ (k : ℝ) + 1 :=
      (norm_sub_le v₁ v).trans (by rw [hv₁_norm]; linarith)
    have hinv_ge : ENNReal.ofReal ((k : ℝ) + 1)⁻¹ ≤ ENNReal.ofReal ‖v₁ - v‖⁻¹ :=
      ENNReal.ofReal_le_ofReal (inv_anti₀
        (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hne)))) hdist_le)
    have hplane_ge : ENNReal.ofReal ((ceM a j₀ / 2) * (ceB a j₀ / Real.pi) ^ (3 / 2 : ℝ) *
        Real.exp (-1) * (Real.pi * ceR a j₀ ^ 2)) ≤
        ∫⁻ vStar, ENNReal.ofReal (ceDensity a vStar) ∂pMeas v₁ (v - v₁) := by
      let K := (Submodule.span ℝ {v - v₁})ᗮ
      have hdimK : Module.finrank ℝ K = 2 := by
        have hadd : 1 + Module.finrank ℝ K = 3 := by
          simpa [hne, finrank_span_singleton, finrank_euclideanSpace_fin] using
            (Submodule.span ℝ {v - v₁}).finrank_add_finrank_orthogonal
        omega
      let _ : Nontrivial K := Module.nontrivial_of_finrank_pos (by rw [hdimK]; norm_num)
      rw [lintegral_planeMeasure]
      refine le_trans ?_ (setLIntegral_le_lintegral (closedBall (0 : K) (ceR a j₀)) _)
      have hpt_K (y : K) (hy : y ∈ closedBall (0 : K) (ceR a j₀)) :
          ENNReal.ofReal ((ceM a j₀ / 2) * (ceB a j₀ / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-1)) ≤
            ENNReal.ofReal (ceDensity a (v₁ + y.1)) := by
        rw [mem_closedBall_zero_iff] at hy; have hy_norm : ‖y.1‖ ≤ ceR a j₀ := hy
        have hχ1 : ceBump (v₁ + y.1 - ceC j₀) = 1 := ceBump.one_of_mem_closedBall (by
          rw [mem_closedBall, dist_zero_right, hcj₀, add_sub_cancel_left]
          exact hy_norm.trans (ceR_lt ha j₀).le)
        have hT_ge : (ceM a j₀ / 2) * (ceB a j₀ / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-1) ≤
            ceTail a j₀ (v₁ + y.1) := by
          have hT_part : (ceM a j₀ / 2) * (ceBump (v₁ + y.1 - ceC j₀) *
              gauss3 (ceC j₀) (ceB a j₀) (v₁ + y.1)) ≤ ceTail a j₀ (v₁ + y.1) := by
            dsimp only [ceTail]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
              (mul_nonneg ceBump.nonneg (gauss3_pos _ (ceB_pos a j₀) _).le))
              (by dsimp only [ceM]; positivity)
          refine le_trans ?_ hT_part
          rw [hχ1, one_mul, hcj₀, gauss3, add_sub_cancel_left, ← mul_assoc]
          have hpos_m : 0 ≤ (ceM a j₀ / 2) * (ceB a j₀ / Real.pi) ^ (3 / 2 : ℝ) := by
            dsimp only [ceM]; have := ceB_pos a j₀; positivity
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hpos_m
          have hsq : ceB a j₀ * ‖y.1‖ ^ 2 ≤ ceB a j₀ * ceR a j₀ ^ 2 :=
            mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [norm_nonneg y.1]) hy_norm)
              (ceB_pos a j₀).le
          rw [ceBr_eq_one a j₀] at hsq; linarith
        have hf_ge : ceTail a j₀ (v₁ + y.1) ≤ ceDensity a (v₁ + y.1) := by
          have hle1 : ceTail a j₀ (v₁ + y.1) ≤ ∑' j : ℕ, ceTail a j (v₁ + y.1) := by
            obtain ⟨N, hN⟩ := ceTail_pt_loc a (v₁ + y.1)
            by_cases hjN : j₀ < N
            · rw [tsum_eq_sum fun j hj ↦ hN j (not_lt.mp (mt Finset.mem_range.mpr hj))]
              exact Finset.single_le_sum (fun j _ ↦ ceTail_nonneg a j _)
                (Finset.mem_range.mpr hjN)
            · rw [hN j₀ (not_lt.mp hjN)]; exact tsum_nonneg fun j ↦ ceTail_nonneg a j _
          have hH₁_nn : 0 ≤ (1 / 2 : ℝ) * (gauss3 (2 • ceE1) (ceB0 a) (v₁ + y.1) +
              gauss3 (-2 • ceE1) (ceB0 a) (v₁ + y.1)) := mul_nonneg (by positivity)
            (add_nonneg (gauss3_pos _ hB₀ _).le (gauss3_pos _ hB₀ _).le)
          dsimp only [ceDensity]
          linarith [mul_nonneg hα₀_pos.le (gauss3_pos 0 hB₀ (v₁ + y.1)).le,
            mul_nonneg hα₁_pos.le hH₁_nn]
        exact ENNReal.ofReal_le_ofReal (hT_ge.trans hf_ge)
      have hvol_K : (volume : Measure K) (closedBall (0 : K) (ceR a j₀)) =
          ENNReal.ofReal (Real.pi * ceR a j₀ ^ 2) := by
        rw [InnerProductSpace.volume_closedBall_of_dim_even (k := 1) (by simpa using hdimK),
          hdimK, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
          ← ENNReal.ofReal_pow (ceR_pos a j₀).le, ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
      refine le_trans (le_of_eq ?_)
        (setLIntegral_mono_ae' measurableSet_closedBall (ae_of_all _ hpt_K))
      rw [setLIntegral_const, hvol_K,
        ← ENNReal.ofReal_mul (by dsimp only [ceM]; have := ceB_pos a j₀; positivity)]
    rw [ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (by positivity)),
      ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact mul_le_mul (mul_le_mul hM_ge hinv_ge zero_le zero_le) hplane_ge zero_le zero_le
  have hvol_R3 : (volume : Measure R3) (ball (0 : R3) 1) = ENNReal.ofReal (4 * Real.pi / 3) := by
    rw [EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul]; congr 1; ring
  refine (setLIntegral_mono_ae' measurableSet_ball
    (ae_of_all _ hball_pt)).trans' ?_
  have hpos : 0 ≤ Real.exp (-a + b) * ((k : ℝ) + 1)⁻¹ *
      ((ceM a j₀ / 2) * (ceB a j₀ / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-1) *
        (Real.pi * ceR a j₀ ^ 2)) := by
    dsimp only [ceM]; have := ceB_pos a j₀; have := ceR_pos a j₀; positivity
  rw [setLIntegral_const, hvol_R3, ← ENNReal.ofReal_mul hpos]
  refine le_of_eq (congrArg ENNReal.ofReal ?_); dsimp only [j₀]; ring

private lemma ce_c_low_gt {a : ℝ} (ha : 0 < a) (b : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    Real.exp b * (Real.pi * ((k : ℝ) + 1)) <
      (4 * Real.pi / 3) * Real.exp (-a + b) * ((k : ℝ) + 1)⁻¹ *
        ((ceM a (k - 1) / 2) * (ceB a (k - 1) / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-1) *
          (Real.pi * ceR a (k - 1) ^ 2)) := by
  let j₀ : ℕ := k - 1
  have hj₀_add : (j₀ : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk
  have hpow : (ceB a j₀ / Real.pi) ^ (3 / 2 : ℝ) * (Real.pi * ceR a j₀ ^ 2) =
      (Real.sqrt Real.pi)⁻¹ * Real.sqrt (ceB a j₀) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add (div_pos (ceB_pos a j₀) Real.pi_pos), Real.rpow_one,
      Real.div_rpow (ceB_pos a j₀).le Real.pi_pos.le, ← Real.sqrt_eq_rpow (ceB a j₀),
      ← Real.sqrt_eq_rpow Real.pi]
    calc ceB a j₀ / Real.pi * (Real.sqrt (ceB a j₀) / Real.sqrt Real.pi) *
          (Real.pi * ceR a j₀ ^ 2)
        = (ceB a j₀ * ceR a j₀ ^ 2) * (Real.pi / Real.pi) *
            ((Real.sqrt Real.pi)⁻¹ * Real.sqrt (ceB a j₀)) := by ring
      _ = (Real.sqrt Real.pi)⁻¹ * Real.sqrt (ceB a j₀) := by
          rw [ceBr_eq_one a j₀, div_self Real.pi_pos.ne', one_mul, one_mul]
  have hj2 : (j₀ : ℝ) + 2 = (k : ℝ) + 1 := by linarith
  have hB_sqrt : Real.sqrt (ceB a j₀) = Real.exp (10 * (a + 1) * ((k : ℝ) + 1) ^ 2) := by
    dsimp only [ceB]; rw [Real.sqrt_eq_rpow, ← Real.exp_mul, hj2]; congr 1; ring
  have hc_eq : (4 * Real.pi / 3) * Real.exp (-a + b) * ((k : ℝ) + 1)⁻¹ *
      ((ceM a j₀ / 2) * (ceB a j₀ / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-1) *
        (Real.pi * ceR a j₀ ^ 2)) =
      (2 * Real.sqrt Real.pi / (3 * Real.exp 1)) * Real.exp b * ((k : ℝ) + 1)⁻¹ *
        (2 : ℝ)⁻¹ ^ k * Real.exp (-a + 6 * (a + 1) * ((k : ℝ) + 1) ^ 2) := by
    have hm_eq : ceM a j₀ = (2 : ℝ)⁻¹ ^ k * Real.exp (-4 * (a + 1) * ((k : ℝ) + 1) ^ 2) := by
      dsimp only [ceM]; rw [show j₀ + 1 = k from Nat.sub_add_cancel hk, hj2]
    have hexp_comb : Real.exp (-a + b) * Real.exp (-4 * (a + 1) * ((k : ℝ) + 1) ^ 2) *
        Real.exp (10 * (a + 1) * ((k : ℝ) + 1) ^ 2) =
        Real.exp b * Real.exp (-a + 6 * (a + 1) * ((k : ℝ) + 1) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hpi_sq : Real.pi * (Real.sqrt Real.pi)⁻¹ = Real.sqrt Real.pi := by
      nth_rw 1 [← Real.mul_self_sqrt Real.pi_pos.le]
      rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne', mul_one]
    calc (4 * Real.pi / 3) * Real.exp (-a + b) * ((k : ℝ) + 1)⁻¹ *
          ((ceM a j₀ / 2) * (ceB a j₀ / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-1) *
            (Real.pi * ceR a j₀ ^ 2))
        = (4 * Real.pi / 3) * Real.exp (-a + b) * ((k : ℝ) + 1)⁻¹ *
            ((ceM a j₀ / 2) * Real.exp (-1) *
              ((ceB a j₀ / Real.pi) ^ (3 / 2 : ℝ) * (Real.pi * ceR a j₀ ^ 2))) := by ring
      _ = (2 * (Real.pi * (Real.sqrt Real.pi)⁻¹) / (3 * Real.exp 1)) * ((k : ℝ) + 1)⁻¹ *
            (2 : ℝ)⁻¹ ^ k * (Real.exp (-a + b) * Real.exp (-4 * (a + 1) * ((k : ℝ) + 1) ^ 2) *
              Real.exp (10 * (a + 1) * ((k : ℝ) + 1) ^ 2)) := by
          rw [hpow, hB_sqrt, hm_eq, Real.exp_neg 1]; ring
      _ = _ := by rw [hpi_sq, hexp_comb]; ring
  have hconst : (1 / 5 : ℝ) < 2 * Real.sqrt Real.pi / (3 * Real.exp 1) := by
    have hsqrt1 : 1 < Real.sqrt Real.pi := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.pi_gt_three])
    have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    rw [lt_div_iff₀ (mul_pos (by norm_num) (Real.exp_pos 1))]; linarith
  let n : ℝ := (k : ℝ) + 1; have hn : 2 ≤ n := by dsimp only [n]; exact_mod_cast Nat.succ_le_succ hk
  have hpow2 : (2 : ℝ) ^ k ≤ Real.exp n := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (2 : ℝ) ^ k ≤ (Real.exp 1) ^ k := pow_le_pow_left₀ zero_le_two h2e k
      _ = Real.exp (k : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ Real.exp n := Real.exp_le_exp.mpr (by dsimp only [n]; linarith)
  have hexp_big : 20 * n ^ 2 < Real.exp (5 * n ^ 2 - 1) := by
    have hsq := Real.pow_div_factorial_le_exp (5 * n ^ 2 - 1) (by nlinarith) 2
    norm_num [Nat.factorial] at hsq
    have hn_sq : 4 ≤ n ^ 2 := by nlinarith
    have h1 : 4 * n ^ 2 ≤ 5 * n ^ 2 - 1 := by nlinarith
    have h2 : 8 * n ^ 4 ≤ (5 * n ^ 2 - 1) ^ 2 / 2 := by nlinarith
    have h3 : 20 * n ^ 2 < 8 * n ^ 4 := by nlinarith [hn_sq, sq_nonneg n]
    linarith
  have hexp_shift : 20 * n ^ 2 * 2 ^ k < Real.exp (-a + 6 * (a + 1) * n ^ 2) := by
    have hprod : Real.exp n * Real.exp (5 * n ^ 2 - 1) ≤ Real.exp (-a + 6 * (a + 1) * n ^ 2) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by
        have hn2 : n ≤ n ^ 2 := by nlinarith
        nlinarith [sq_nonneg n])
    calc 20 * n ^ 2 * 2 ^ k ≤ (20 * n ^ 2) * Real.exp n :=
          mul_le_mul_of_nonneg_left hpow2 (by positivity)
      _ < Real.exp (5 * n ^ 2 - 1) * Real.exp n := mul_lt_mul_of_pos_right hexp_big (Real.exp_pos _)
      _ = Real.exp n * Real.exp (5 * n ^ 2 - 1) := by ring
      _ ≤ Real.exp (-a + 6 * (a + 1) * n ^ 2) := hprod
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hmain : Real.pi * n < (1 / 5 : ℝ) * n⁻¹ * (2 : ℝ)⁻¹ ^ k *
      Real.exp (-a + 6 * (a + 1) * n ^ 2) := by
    rw [show (1 / 5 : ℝ) * n⁻¹ * (2 : ℝ)⁻¹ ^ k * Real.exp (-a + 6 * (a + 1) * n ^ 2) =
        Real.exp (-a + 6 * (a + 1) * n ^ 2) / (5 * n * (2 : ℝ) ^ k) by rw [inv_pow]; field_simp,
      lt_div_iff₀ (by positivity)]
    have hn2 : 0 < n ^ 2 := by positivity
    have h5 : 5 * Real.pi * n ^ 2 < 20 * n ^ 2 := by nlinarith [hn2, hpi4]
    have h6 := mul_lt_mul_of_pos_right h5 (pow_pos (zero_lt_two (α := ℝ)) k)
    linarith [h6, hexp_shift]
  rw [hc_eq]
  have h1 : Real.exp b * (Real.pi * n) <
      Real.exp b * ((1 / 5 : ℝ) * n⁻¹ * (2 : ℝ)⁻¹ ^ k * Real.exp (-a + 6 * (a + 1) * n ^ 2)) :=
    mul_lt_mul_of_pos_left hmain (Real.exp_pos _)
  have h2 : Real.exp b * ((1 / 5 : ℝ) * n⁻¹ * (2 : ℝ)⁻¹ ^ k *
        Real.exp (-a + 6 * (a + 1) * n ^ 2)) <
      (2 * Real.sqrt Real.pi / (3 * Real.exp 1)) * Real.exp b * n⁻¹ * (2 : ℝ)⁻¹ ^ k *
        Real.exp (-a + 6 * (a + 1) * n ^ 2) := by
    have hlt := mul_lt_mul_of_pos_right hconst
      (by positivity : 0 < Real.exp b * n⁻¹ * (2 : ℝ)⁻¹ ^ k * Real.exp (-a + 6 * (a + 1) * n ^ 2))
    linarith
  exact h1.trans h2

private lemma ceDensity_gainLI_lt_top_near_elastic {α a : ℝ} (hα₀ : 0 < α) (ha : 0 < a) (b : ℝ)
    (v₁ : R3) :
    gainLI α (fun w ↦ ENNReal.ofReal (ceDensity a w))
      (fun w ↦ ENNReal.ofReal (Real.exp (-a * ‖w‖ ^ 2 + b))) v₁ < ⊤ := by
  obtain ⟨hf_cd, _, hf_norm, _⟩ := ceDensity_props ha
  let β : ℝ := restitutionBeta α
  have hβ_pos : 0 < β := by linarith [half_lt_restitutionBeta hα₀]
  let M : R3 → ℝ := fun w ↦ Real.exp (-a * ‖w‖ ^ 2 + b)
  let s : ℝ → ℝ := fun r ↦ -((1 / β - 1) * r)
  have hcPt (ω : S2) (r : ℝ) : carlemanPoint β (v₁ + r • ω.1) v₁ = v₁ + s r • ω.1 := by
    dsimp only [s]; rw [carlemanPoint_def]; module
  let F : S2 × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (p.2 * Real.exp (-(a / 2) * p.2 ^ 2)) *
    ∫⁻ vStar, ENNReal.ofReal (ceDensity a vStar) ∂pMeas (v₁ + s p.2 • p.1.1) p.1.1
  have hF_meas : Measurable F := by
    have hm1 : Measurable fun p : S2 × ℝ ↦ ENNReal.ofReal (p.2 * Real.exp (-(a / 2) * p.2 ^ 2)) :=
      ENNReal.measurable_ofReal.comp ((continuous_snd.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_snd.pow 2))))).measurable
    have hm2 : Measurable fun p : S2 × ℝ ↦
        ∫⁻ vStar, ENNReal.ofReal (ceDensity a vStar) ∂pMeas (v₁ + s p.2 • p.1.1) p.1.1 :=
      measurable_planeLIntegral_of_ne
        (continuous_const.add ((continuous_const.mul continuous_snd).neg.smul
          (continuous_subtype_val.comp continuous_fst))).measurable
        (continuous_subtype_val.comp continuous_fst).measurable
        (fun p h ↦ by
          have h1 := mem_sphere_zero_iff_norm.mp p.1.2
          have hp0 : p.1.1 = 0 := h
          rw [hp0, norm_zero] at h1
          norm_num at h1)
        hf_norm.measurable.ennreal_ofReal
    exact hm1.mul hm2
  obtain ⟨K₀, hK₀⟩ :=
    (isCompact_closedBall v₁ 1).exists_bound_of_continuousOn hf_cd.continuous.continuousOn
  let K : ℝ := max K₀ 0
  have hK_nn : 0 ≤ K := le_max_right _ _
  have hx_bd (x : R3) :
      ENNReal.ofReal (ceDensity a x) * ENNReal.ofReal ‖x - v₁‖⁻¹ ≤
        ENNReal.ofReal (ceDensity a x) +
          (ball v₁ 1).indicator (fun z ↦ ENNReal.ofReal (K * ‖z - v₁‖⁻¹)) x := by
    by_cases hx : x ∈ ball v₁ 1
    · have hfx_le : ceDensity a x ≤ K :=
        ((Real.norm_eq_abs _ ▸ le_abs_self _).trans
          (hK₀ x (ball_subset_closedBall hx))).trans (le_max_left _ _)
      rw [Set.indicator_of_mem hx, ← ENNReal.ofReal_mul (hf_norm.nonneg x)]
      exact (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hfx_le (inv_nonneg.mpr (norm_nonneg _)))).trans le_add_self
    · have hdist : 1 ≤ ‖x - v₁‖ := by simpa [mem_ball, dist_eq_norm] using hx
      have hinv : ENNReal.ofReal ‖x - v₁‖⁻¹ ≤ 1 :=
        ENNReal.ofReal_le_one.mpr (inv_le_one_of_one_le₀ hdist)
      exact (mul_le_of_le_one_right zero_le hinv).trans le_self_add
  have hball_int : (∫⁻ z in ball v₁ 1, ENNReal.ofReal (K * ‖z - v₁‖⁻¹)) =
      ENNReal.ofReal (K * (2 * Real.pi)) := by
    obtain ⟨hint_ball, heval_ball⟩ := integrableOn_and_setIntegral_ball_inv_norm_sub v₁ zero_le_one
    have hint_z : IntegrableOn (fun z ↦ K * ‖z - v₁‖⁻¹) (ball v₁ 1) volume :=
      (hint_ball.congr_fun (fun z _ ↦ by rw [norm_sub_rev]) measurableSet_ball).const_mul K
    have heval_z : (∫ z in ball v₁ 1, K * ‖z - v₁‖⁻¹) = K * (2 * Real.pi) := by
      rw [integral_const_mul]
      have heq : (∫ z in ball v₁ 1, ‖z - v₁‖⁻¹) = ∫ z in ball v₁ 1, ‖v₁ - z‖⁻¹ :=
        setIntegral_congr_fun measurableSet_ball fun z _ ↦ by rw [norm_sub_rev]
      rw [heq, heval_ball, one_pow, mul_one]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_z (ae_restrict_of_ae (ae_of_all _ fun _ ↦
      mul_nonneg hK_nn (inv_nonneg.mpr (norm_nonneg _)))), heval_z]
  let I_bd : ℝ≥0∞ := 1 + ENNReal.ofReal (K * (2 * Real.pi))
  have hI_bd : (∫⁻ x : R3, ENNReal.ofReal (ceDensity a x) * ENNReal.ofReal ‖x - v₁‖⁻¹) ≤ I_bd := by
    refine (lintegral_mono hx_bd).trans ?_
    rw [lintegral_add_left hf_norm.measurable.ennreal_ofReal,
      lintegral_indicator measurableSet_ball, hball_int,
      ← ofReal_integral_eq_lintegral_ofReal hf_norm.integrable (ae_of_all _ hf_norm.nonneg),
      hf_norm.integral_eq_one, ENNReal.ofReal_one]
  have hI_top : I_bd < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩
  have hswap : (∫⁻ ω : S2, (∫⁻ r in Ioi (0 : ℝ), F (ω, r)) ∂μS) =
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ ω : S2, F (ω, r) ∂μS := by
    have : SFinite (volume.restrict (Ioi (0 : ℝ))) := inferInstance
    exact lintegral_lintegral_swap hF_meas.aemeasurable
  have hmeas_r : Measurable fun r : ℝ ↦ ENNReal.ofReal (r * Real.exp (-(a / 2) * r ^ 2)) :=
    ENNReal.measurable_ofReal.comp (continuous_id.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_pow 2)))).measurable
  rw [inelasticGainLIntegral_maxwellian_polar hα₀ hf_norm.measurable v₁]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  calc (∫⁻ ω : S2, (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r * M (v₁ + r • ω.1)) *
          ∫⁻ vStar, ENNReal.ofReal (ceDensity a vStar)
            ∂pMeas (carlemanPoint β (v₁ + r • ω.1) v₁) ω.1) ∂μS)
      ≤ ∫⁻ ω : S2, (∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (a * ‖v₁‖ ^ 2 + b)) * F (ω, r)) ∂μS := by
        refine lintegral_mono fun ω ↦ setLIntegral_mono_ae' measurableSet_Ioi
          (ae_of_all _ fun r (hr : 0 < r) ↦ ?_)
        rw [hcPt ω r, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_right
          (ENNReal.ofReal_le_ofReal (r_mul_maxwellian_le ha.le v₁ ω hr)) zero_le
    _ = ENNReal.ofReal (Real.exp (a * ‖v₁‖ ^ 2 + b)) *
          ∫⁻ ω : S2, (∫⁻ r in Ioi (0 : ℝ), F (ω, r)) ∂μS := by
        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (Real.exp (a * ‖v₁‖ ^ 2 + b)) *
          ∫⁻ r in Ioi (0 : ℝ), (∫⁻ ω : S2, F (ω, r) ∂μS) ∂volume := by rw [hswap]
    _ ≤ ENNReal.ofReal (Real.exp (a * ‖v₁‖ ^ 2 + b)) *
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r * Real.exp (-(a / 2) * r ^ 2)) *
            (ENNReal.ofReal (2 * Real.pi) * I_bd) := by
        refine mul_le_mul_of_nonneg_left (setLIntegral_mono_ae' measurableSet_Ioi
          (ae_of_all _ fun r _ ↦ ?_)) zero_le
        dsimp only [F]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_of_nonneg_left
          ((lintegral_sphereThree_planeMeasure_shift_le v₁ (s r)
            hf_norm.measurable.ennreal_ofReal).trans (mul_le_mul_of_nonneg_left hI_bd zero_le))
          zero_le
    _ < ⊤ := by
        rw [lintegral_mul_const _ hmeas_r, integral_Ioi_r_exp_neg (half_pos ha)]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI_top))

private lemma ceDensity_elastic_strict {a : ℝ} (ha : 0 < a) (b : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    let v₁ : R3 := (k : ℝ) • ceE1
    let M : R3 → ℝ := fun w ↦ Real.exp (-a * ‖w‖ ^ 2 + b)
    ENNReal.ofReal (M v₁ * lossF (ceDensity a) v₁) <
        gainLI 1 (fun w ↦ ENNReal.ofReal (ceDensity a w)) (fun w ↦ ENNReal.ofReal (M w)) v₁ ∧
      M v₁ * lossF (ceDensity a) v₁ < gainOp 1 (ceDensity a) M v₁ := by
  obtain ⟨_, _, hf_norm, _⟩ := ceDensity_props ha
  let v₁ : R3 := (k : ℝ) • ceE1
  let M : R3 → ℝ := fun w ↦ Real.exp (-a * ‖w‖ ^ 2 + b)
  have hM_meas : Measurable M := (Real.continuous_exp.comp
    ((continuous_const.mul (continuous_norm.pow 2)).add continuous_const)).measurable
  have hM_nn (w : R3) : 0 ≤ M w := (Real.exp_pos _).le
  have hk_pos : 0 < (k : ℝ) := by exact_mod_cast hk
  have hv₁_norm : ‖v₁‖ = (k : ℝ) := by
    dsimp only [v₁]; rw [norm_smul, Real.norm_of_nonneg hk_pos.le, ceE1_norm, mul_one]
  have hloss_le : M v₁ * lossF (ceDensity a) v₁ ≤ Real.exp b * (Real.pi * ((k : ℝ) + 1)) := by
    have hM_le : M v₁ ≤ Real.exp b := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖v₁‖])
    have hnorm_int : Integrable (fun w : R3 ↦ ‖v₁ - w‖ * ceDensity a w) volume :=
      ((hf_norm.integrable.const_mul ‖v₁‖).add hf_norm.integrable_mul_norm).mono'
        (((continuous_const.sub continuous_id).norm.measurable).mul
          hf_norm.measurable).aestronglyMeasurable (ae_of_all _ fun w ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hf_norm.nonneg w))]
            dsimp only [Pi.add_apply]
            exact (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (hf_norm.nonneg w)).trans_eq
              (by ring))
    have hL_le : lossF (ceDensity a) v₁ ≤ Real.pi * ((k : ℝ) + 1) := by
      rw [inelasticLossFreq_def]; refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
      have h1 := integral_mono hnorm_int
        ((hf_norm.integrable.const_mul (k : ℝ)).add hf_norm.integrable_mul_norm) fun w ↦ by
          dsimp only [Pi.add_apply]; have htri := norm_sub_le v₁ w; rw [hv₁_norm] at htri
          exact (mul_le_mul_of_nonneg_right htri (hf_norm.nonneg w)).trans_eq (by ring)
      have hadd := integral_add (hf_norm.integrable.const_mul (k : ℝ)) hf_norm.integrable_mul_norm
      dsimp only [Pi.add_apply] at h1
      rw [hadd, integral_const_mul, hf_norm.integral_eq_one, mul_one] at h1
      linarith [hf_norm.integral_mul_norm_le_one]
    exact mul_le_mul hM_le hL_le (inelasticLossFreq_nonneg hf_norm.nonneg v₁) (Real.exp_pos _).le
  have hfin := ceDensity_gainLI_lt_top_near_elastic zero_lt_one ha b v₁
  have hlow := ceDensity_gainLI_ge ha b hk hf_norm.measurable
  have hpos : 0 < (4 * Real.pi / 3) * Real.exp (-a + b) * ((k : ℝ) + 1)⁻¹ *
      ((ceM a (k - 1) / 2) * (ceB a (k - 1) / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-1) *
        (Real.pi * ceR a (k - 1) ^ 2)) := by
    dsimp only [ceM]; have := ceB_pos a (k - 1); have := ceR_pos a (k - 1); positivity
  have hlt1 : ENNReal.ofReal (M v₁ * lossF (ceDensity a) v₁) <
      gainLI 1 (fun w ↦ ENNReal.ofReal (ceDensity a w)) (fun w ↦ ENNReal.ofReal (M w)) v₁ :=
    ((ENNReal.ofReal_lt_ofReal_iff hpos).mpr
      (hloss_le.trans_lt (ce_c_low_gt ha b hk))).trans_le hlow
  have hlt2 : M v₁ * lossF (ceDensity a) v₁ < gainOp 1 (ceDensity a) M v₁ := by
    by_contra hle
    rw [not_lt] at hle
    have hof : ENNReal.ofReal (gainOp 1 (ceDensity a) M v₁) ≤
        ENNReal.ofReal (M v₁ * lossF (ceDensity a) v₁) := ENNReal.ofReal_le_ofReal hle
    rw [ofReal_inelasticGainOp_eq_inelasticGainLIntegral 1 hf_norm.measurable hM_meas
      hf_norm.nonneg hM_nn hfin] at hof
    exact absurd (hlt1.trans_le hof) (lt_irrefl _)
  exact ⟨hlt1, hlt2⟩

/-- **Elastic counterexample without an `L^∞` bound**: for every `a > 0` and `b : ℝ`, there
exists `f ∈ C^∞(ℝ³)` strictly positive, satisfying `IsNormalizedInitialDatum f` and
`f(v) exp(2 a ‖v‖²) ∈ L¹(ℝ³)`, such that `Q₁(f, exp(-a‖·‖² + b))(k e₁) > 0` for all `k ≥ 1`. -/
theorem lemma_3_2_counterexample_elastic_unbounded {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ f : R3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ (∀ v, 0 < f v) ∧ IsNormalizedInitialDatum f ∧
      Integrable (fun v ↦ f v * Real.exp (2 * a * ‖v‖ ^ 2)) volume ∧
      ∀ k : ℕ, 1 ≤ k →
        0 < collOp 1 f (fun w ↦ Real.exp (-a * ‖w‖ ^ 2 + b))
          ((k : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) := by
  obtain ⟨hf_cd, hf_pos, hf_norm, hf_exp⟩ := ceDensity_props ha
  refine ⟨ceDensity a, hf_cd, hf_pos, hf_norm, hf_exp, fun k hk ↦ ?_⟩
  change 0 < collOp 1 (ceDensity a) (fun w ↦ Real.exp (-a * ‖w‖ ^ 2 + b)) ((k : ℝ) • ceE1)
  rw [inelasticCollisionOp_def, sub_pos]
  exact (ceDensity_elastic_strict ha b hk).2

/-- **Near-elastic non-uniformity without `L^∞`**: on the same normalized smooth density
`ceDensity a`, for every `a > 0`, `b : ℝ`, and `R > 0`, there exist `v₁` with `R < ‖v₁‖` and `δ > 0`
such that `gainLI α < ⊤` and `0 < collOp α (ceDensity a) (exp (-a‖·‖² + b)) v₁` for all
`α ∈ (1 - δ, 1)`, showing that the un-bounded radius of Lemma 3.2 blows up as `α → 1⁻`. -/
theorem lemma_3_2_no_uniform_radius_near_elastic {a : ℝ} (ha : 0 < a) (b : ℝ) {R : ℝ}
    (_hR : 0 < R) :
    ∃ f : R3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ (∀ v, 0 < f v) ∧ IsNormalizedInitialDatum f ∧
      Integrable (fun v ↦ f v * Real.exp (2 * a * ‖v‖ ^ 2)) volume ∧
      ∃ v₁ : R3, R < ‖v₁‖ ∧ ∃ δ > 0, ∀ {α : ℝ}, 1 - δ < α → α < 1 →
        gainLI α (fun w ↦ ENNReal.ofReal (f w))
          (fun w ↦ ENNReal.ofReal (Real.exp (-a * ‖w‖ ^ 2 + b))) v₁ < ⊤ ∧
          0 < collOp α f (fun w ↦ Real.exp (-a * ‖w‖ ^ 2 + b)) v₁ := by
  obtain ⟨hf_cd, hf_pos, hf_norm, hf_exp⟩ := ceDensity_props ha
  let k : ℕ := Nat.floor R + 1
  have hk : 1 ≤ k := Nat.le_add_left 1 _
  let v₁ : R3 := (k : ℝ) • ceE1
  have hk_pos : (0 : ℝ) < k := by positivity
  have hkR : R < ‖v₁‖ := by
    rw [show ‖v₁‖ = (k : ℝ) by
      dsimp only [v₁]; rw [norm_smul, Real.norm_of_nonneg hk_pos.le, ceE1_norm, mul_one]]
    dsimp only [k]; push_cast; exact Nat.lt_floor_add_one R
  let M : R3 → ℝ := fun w ↦ Real.exp (-a * ‖w‖ ^ 2 + b)
  have hM_meas : Measurable M := (Real.continuous_exp.comp
    ((continuous_const.mul (continuous_norm.pow 2)).add continuous_const)).measurable
  have hM_nn (w : R3) : 0 ≤ M w := (Real.exp_pos _).le
  refine ⟨ceDensity a, hf_cd, hf_pos, hf_norm, hf_exp, v₁, hkR, ?_⟩
  by_contra hnone
  have hbad (n : ℕ) : ∃ α : ℝ, 1 - 1 / (3 * ((n : ℝ) + 1)) < α ∧ α < 1 ∧
      collOp α (ceDensity a) M v₁ ≤ 0 := by
    by_contra hok; apply hnone
    refine ⟨1 / (3 * ((n : ℝ) + 1)), by positivity, fun {α} h1 h2 ↦ ?_⟩
    have hα0 : 0 < α := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hδ : 1 / (3 * ((n : ℝ) + 1)) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    refine ⟨ceDensity_gainLI_lt_top_near_elastic hα0 ha b v₁, ?_⟩
    by_contra hle; exact hok ⟨α, h1, h2, not_lt.mp hle⟩
  choose α hα_low hα_hi hα_coll using hbad
  have hα_pos (n : ℕ) : 0 < α n := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hδ : 1 / (3 * ((n : ℝ) + 1)) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith [hα_low n]
  have hβ_pos (n : ℕ) : 0 < restitutionBeta (α n) := by
    linarith [half_lt_restitutionBeta (hα_pos n)]
  have hβ_lt (n : ℕ) : restitutionBeta (α n) < 1 := by
    simp only [restitutionBeta_def]; linarith [hα_hi n]
  have hα_tend : Tendsto α atTop (𝓝 1) := by
    have hδ_tend : Tendsto (fun n : ℕ ↦ 1 - 1 / (3 * ((n : ℝ) + 1))) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (3 * ((n : ℝ) + 1))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
            (by norm_num))
      simpa using tendsto_const_nhds.sub hdiv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hδ_tend tendsto_const_nhds
      (fun n ↦ (hα_low n).le) (fun n ↦ (hα_hi n).le)
  have hβ_tend : Tendsto (fun n ↦ restitutionBeta (α n)) atTop (𝓝 1) := by
    have hlim : Tendsto (fun n ↦ ((1 : ℝ) + α n) / 2) atTop (𝓝 (((1 : ℝ) + 1) / 2)) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).add hα_tend).div_const 2
    norm_num at hlim
    simpa only [restitutionBeta_def] using hlim
  have hgain_le (n : ℕ) :
      gainLI (α n) (fun w ↦ ENNReal.ofReal (ceDensity a w)) (fun w ↦ ENNReal.ofReal (M w)) v₁ ≤
        ENNReal.ofReal (M v₁ * lossF (ceDensity a) v₁) := by
    have hfin := ceDensity_gainLI_lt_top_near_elastic (hα_pos n) ha b v₁
    have hop : gainOp (α n) (ceDensity a) M v₁ ≤ M v₁ * lossF (ceDensity a) v₁ := by
      have hc := hα_coll n; rw [inelasticCollisionOp_def] at hc; linarith
    rw [← ofReal_inelasticGainOp_eq_inelasticGainLIntegral (α n) hf_norm.measurable hM_meas
      hf_norm.nonneg hM_nn hfin]
    exact ENNReal.ofReal_le_ofReal hop
  let Φ : ℕ → R3 → ℝ≥0∞ := fun n v ↦ ENNReal.ofReal (M v * ‖v₁ - v‖⁻¹) *
    if v = v₁ then 0 else ∫⁻ vStar, ENNReal.ofReal (ceDensity a vStar)
      ∂pMeas (carlemanPoint (restitutionBeta (α n)) v v₁) (v - v₁)
  let Φlim : R3 → ℝ≥0∞ := fun v ↦ ENNReal.ofReal (M v * ‖v₁ - v‖⁻¹) *
    if v = v₁ then 0 else ∫⁻ vStar, ENNReal.ofReal (ceDensity a vStar) ∂pMeas v₁ (v - v₁)
  have he₀ : ceE1 ≠ 0 := fun h ↦ by
    have := ceE1_norm; rw [h, norm_zero] at this; norm_num at this
  have hΦ_meas (n : ℕ) : Measurable (Φ n) := by
    let u : R3 → R3 := fun v ↦ if v = v₁ then ceE1 else v - v₁
    have hm_u := measurable_planeLIntegral_of_ne
      (P := fun v : R3 ↦ carlemanPoint (restitutionBeta (α n)) v v₁) (u := u)
      (by
        simp only [carlemanPoint_def]
        exact (by fun_prop : Continuous fun v : R3 ↦
          (1 / restitutionBeta (α n)) • v₁ - (1 / restitutionBeta (α n) - 1) • v).measurable)
      (Measurable.ite (measurableSet_singleton v₁) measurable_const
        (continuous_id.sub continuous_const).measurable)
      (fun v ↦ by dsimp only [u]; split_ifs with hv <;> [exact he₀; exact sub_ne_zero.mpr hv])
      hf_norm.measurable.ennreal_ofReal
    have hm_ite : Measurable fun v : R3 ↦ if v = v₁ then (0 : ℝ≥0∞) else
        ∫⁻ vStar, ENNReal.ofReal (ceDensity a vStar)
          ∂pMeas (carlemanPoint (restitutionBeta (α n)) v v₁) (v - v₁) := by
      rw [show (fun v : R3 ↦ if v = v₁ then (0 : ℝ≥0∞) else ∫⁻ vStar, ENNReal.ofReal (ceDensity a
          vStar) ∂pMeas (carlemanPoint (restitutionBeta (α n)) v v₁) (v - v₁)) = fun v ↦
            if v = v₁ then (0 : ℝ≥0∞) else ∫⁻ vStar, ENNReal.ofReal (ceDensity a vStar)
              ∂pMeas (carlemanPoint (restitutionBeta (α n)) v v₁) (u v) from
        funext fun v ↦ by by_cases hv : v = v₁ <;> simp [u, hv]]
      exact Measurable.ite (measurableSet_singleton v₁) measurable_const hm_u
    have hm_pref : Measurable fun v : R3 ↦ ENNReal.ofReal (M v * ‖v₁ - v‖⁻¹) :=
      ENNReal.measurable_ofReal.comp
        (hM_meas.mul (continuous_const.sub continuous_id).norm.measurable.inv)
    exact hm_pref.mul hm_ite
  have hΦ_pt (v : R3) : Φlim v ≤ liminf (fun n ↦ Φ n v) atTop := by
    by_cases hv : v = v₁
    · subst hv; simp [Φlim]
    · let K := (Submodule.span ℝ {v - v₁})ᗮ
      let g : ℕ → K → ℝ≥0∞ := fun n y ↦ ENNReal.ofReal (M v * ‖v₁ - v‖⁻¹ *
        ceDensity a (carlemanPoint (restitutionBeta (α n)) v v₁ + y.1))
      let glim : K → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (M v * ‖v₁ - v‖⁻¹ * ceDensity a (v₁ + y.1))
      have hg_meas (n : ℕ) : Measurable (g n) := ENNReal.measurable_ofReal.comp
        (measurable_const.mul (hf_cd.continuous.measurable.comp
          (continuous_const.add continuous_subtype_val).measurable))
      have hΦn_eq (n : ℕ) : Φ n v = ∫⁻ y : K, g n y := by
        dsimp only [Φ, g]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hv), lintegral_planeMeasure,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun y ↦
          (ENNReal.ofReal_mul (mul_nonneg (hM_nn v) (inv_nonneg.mpr (norm_nonneg _)))).symm
      have hΦlim_eq : Φlim v = ∫⁻ y : K, glim y := by
        dsimp only [Φlim, glim]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hv), lintegral_planeMeasure,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun y ↦
          (ENNReal.ofReal_mul (mul_nonneg (hM_nn v) (inv_nonneg.mpr (norm_nonneg _)))).symm
      have hg_tend (y : K) : glim y = liminf (fun n ↦ g n y) atTop := by
        have hinv : Tendsto (fun n ↦ (1 : ℝ) / restitutionBeta (α n)) atTop (𝓝 1) := by
          have h : Tendsto (fun n ↦ (1 : ℝ) / restitutionBeta (α n)) atTop (𝓝 ((1 : ℝ) / 1)) :=
            (tendsto_const_nhds (x := (1 : ℝ))).div hβ_tend one_ne_zero
          rwa [div_one] at h
        have hc_tend : Tendsto (fun n ↦ carlemanPoint (restitutionBeta (α n)) v v₁ + y.1)
            atTop (𝓝 (v₁ + y.1)) := by
          have heq : (1 : ℝ) • v₁ - ((1 : ℝ) - 1) • v + y.1 = v₁ + y.1 := by
            rw [one_smul, sub_self, zero_smul, sub_zero]
          simpa only [carlemanPoint_def, heq] using
            ((hinv.smul_const v₁).sub ((hinv.sub_const 1).smul_const v)).add_const y.1
        have hdens := hf_cd.continuous.continuousAt.tendsto.comp hc_tend
        have hofR : Tendsto (fun n ↦ g n y) atTop (𝓝 (glim y)) :=
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.mul hdens)
        exact hofR.liminf_eq.symm
      rw [hΦlim_eq]; simp_rw [hΦn_eq, hg_tend]
      exact lintegral_liminf_le hg_meas
  have hae_ne : ∀ᵐ v : R3 ∂volume, v ≠ v₁ := by
    rw [ae_iff, show {v : R3 | ¬v ≠ v₁} = {v₁} by ext; simp]; exact measure_singleton v₁
  have h1_le_lim :
      gainLI 1 (fun w ↦ ENNReal.ofReal (ceDensity a w)) (fun w ↦ ENNReal.ofReal (M w)) v₁ ≤
        ∫⁻ v, Φlim v := by
    rw [inelasticGainLIntegral_eq_carleman zero_lt_one hf_norm.measurable.ennreal_ofReal
      hM_meas.ennreal_ofReal v₁, restitutionBeta_one, one_pow, div_one, ENNReal.ofReal_one,
      one_mul]
    refine le_of_eq (lintegral_congr_ae (hae_ne.mono fun v hv ↦ ?_))
    dsimp only [Φlim]
    rw [carlemanPoint_one, ite_eq_right_iff.mpr (fun h ↦ absurd h hv), ENNReal.ofReal_mul (hM_nn v)]
  have hle_n (n : ℕ) : (∫⁻ v, Φ n v) ≤
      gainLI (α n) (fun w ↦ ENNReal.ofReal (ceDensity a w)) (fun w ↦ ENNReal.ofReal (M w)) v₁ := by
    rw [inelasticGainLIntegral_eq_carleman (hα_pos n) hf_norm.measurable.ennreal_ofReal
      hM_meas.ennreal_ofReal v₁]
    have hbeta1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / restitutionBeta (α n) ^ 2) :=
      ENNReal.one_le_ofReal.mpr ((one_le_div (sq_pos_of_pos (hβ_pos n))).mpr
        (pow_le_one₀ (hβ_pos n).le (hβ_lt n).le))
    refine (one_mul _).symm.trans_le (mul_le_mul hbeta1
      (lintegral_mono_ae (hae_ne.mono fun v hv ↦ ?_)) zero_le zero_le)
    dsimp only [Φ]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hv), ENNReal.ofReal_mul (hM_nn v)]
  have hcontra :
      gainLI 1 (fun w ↦ ENNReal.ofReal (ceDensity a w)) (fun w ↦ ENNReal.ofReal (M w)) v₁ ≤
        ENNReal.ofReal (M v₁ * lossF (ceDensity a) v₁) :=
    h1_le_lim.trans ((lintegral_mono hΦ_pt).trans ((lintegral_liminf_le hΦ_meas).trans
      (liminf_le_of_frequently_le'
        (Eventually.of_forall fun n ↦ (hle_n n).trans (hgain_le n)).frequently)))
  exact absurd ((ceDensity_elastic_strict ha b hk).1.trans_le hcontra) (lt_irrefl _)

end Papers.arxiv_2406_15077
end
