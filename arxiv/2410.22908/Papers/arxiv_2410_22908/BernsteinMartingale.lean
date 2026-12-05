module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Safwan Labbi, Daniil Tiapkin, Lorenzo
   Mancini, Paul Mangold, Eric Moulines, "Federated UCBVI: Communication-Efficient Federated
   Regret Minimization with Heterogeneous Agents", arXiv:2410.22908,
   https://arxiv.org/abs/2410.22908. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2410_22908.KLDeviation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL1
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Anytime Self-Normalized Bernstein and Bernoulli Martingale Inequalities

This module proves unconditionally under standard Lean axioms **Theorem E.1** (`th:bernstein`,
Domingues et al. 2021) and **Corollary E.2** (`cor:bernoulli-deviation`) from `arXiv:2410.22908`,
Appendix E.2, using the exponential-mixture supermartingale over `(1, ∞)` and Ville's inequality.

## Main results

* `bernstein_martingale_cramer`: **Theorem E.1** (`th:bernstein`, Cramér-transform form).
* `bernstein_martingale`: **Theorem E.1** (`th:bernstein`, explicit square-root + linear form).
* `bernoulli_deviation_inequality`: **Corollary E.2** (`cor:bernoulli-deviation`).
-/

public section

namespace Papers.arxiv_2410_22908

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

section AnytimeBernstein

private theorem lintegral_prior_Ioi_one :
    ∫⁻ u in Set.Ioi (1 : ℝ), ENNReal.ofReal ((1 / 2) * u * Real.exp (-(u - 1))) ∂volume = 1 := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun x ↦ -(1 / 2) * (x + 1) * Real.exp (-(x - 1)))
      ((1 / 2) * u * Real.exp (-(u - 1))) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ ↦ -(1 / 2) * (x + 1)) (-(1 / 2)) u :=
      (((hasDerivAt_id u).add_const (1 : ℝ)).const_mul (-(1 / 2))).congr_deriv (by ring)
    have hl : HasDerivAt (fun x : ℝ ↦ -(x - 1)) (-1) u :=
      ((hasDerivAt_id u).sub_const (1 : ℝ)).neg
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-(x - 1))) (-Real.exp (-(u - 1))) u :=
      hl.exp.congr_deriv (by ring)
    exact (h1.mul h2).congr_deriv (by ring)
  have hlim : Filter.Tendsto (fun x : ℝ ↦ -(1 / 2) * (x + 1) * Real.exp (-(x - 1)))
      Filter.atTop (nhds 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h2 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
    have h3 : Filter.Tendsto (fun x : ℝ ↦
        (-(1 / 2) * Real.exp 1) * (x ^ 1 * Real.exp (-x) + x ^ 0 * Real.exp (-x)))
        Filter.atTop (nhds 0) := by
      simpa using (h1.add h2).const_mul (-(1 / 2) * Real.exp 1)
    refine h3.congr fun x ↦ ?_
    rw [pow_one, pow_zero, one_mul, show -(x - 1) = -x + 1 by ring, Real.exp_add]
    ring
  have hint_eq : ∫ u in Set.Ioi (1 : ℝ), (1 / 2) * u * Real.exp (-(u - 1)) ∂volume = 1 := by
    have h := integral_Ioi_of_hasDerivAt_of_nonneg'
      (fun u _ ↦ hderiv u)
      (fun u (hu : 1 < u) ↦ by positivity) hlim
    have hval : (0 : ℝ) - (-(1 / 2) * ((1 : ℝ) + 1) * Real.exp (-((1 : ℝ) - 1))) = 1 := by
      norm_num
    linarith
  have hint : IntegrableOn (fun u : ℝ ↦ (1 / 2) * u * Real.exp (-(u - 1)))
      (Set.Ioi 1) volume :=
    integrableOn_Ioi_deriv_of_nonneg' (fun u _ ↦ hderiv u)
      (fun u (hu : 1 < u) ↦ by positivity) hlim
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall
      fun u (hu : 1 < u) ↦ by positivity)), hint_eq, ENNReal.ofReal_one]

private theorem log_one_add_sub_ge_neg_sq_div_two {z : ℝ} (hz : 0 ≤ z) :
    -(z ^ 2 / 2) ≤ Real.log (1 + z) - z := by
  let f : ℝ → ℝ := fun t ↦ Real.log (1 + t) - t + t ^ 2 / 2
  have hderiv : ∀ y : ℝ, 0 ≤ y → HasDerivAt f (y ^ 2 / (1 + y)) y := by
    intro y hy
    have h1y : 1 + y ≠ 0 := by linarith
    have hl : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 y := by
      simpa using (hasDerivAt_id y).const_add (1 : ℝ)
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + y)) y :=
      hl.log h1y
    have hq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) y y :=
      ((hasDerivAt_pow 2 y).div_const (2 : ℝ)).congr_deriv (by norm_num)
    exact ((hlog.sub (hasDerivAt_id y)).add hq).congr_deriv (by field_simp [h1y]; ring)
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun y hy ↦ (hderiv y hy).continuousAt.continuousWithinAt
    · exact fun y hy ↦ (hderiv y (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      have hy0 : 0 ≤ y := interior_subset hy
      rw [(hderiv y hy0).deriv]
      positivity
  have h0 : f 0 = 0 := by simp [f]
  have hle := hmono (by simp) hz hz
  rw [h0] at hle
  dsimp [f] at hle
  linarith

/-- Deterministic lower bound on the exponential mixture integral when `0 ≤ S`, `0 ≤ V ≤ t`. -/
private theorem exp_mixture_lower_bound {S V : ℝ} {t : ℕ}
    (hS : 0 ≤ S) (hV0 : 0 ≤ V) (hVt : V ≤ t) :
    ENNReal.ofReal ((1 / (2 * Real.exp 1 * (2 * (t : ℝ) + 1))) *
      Real.exp ((V + 1) * cramerTransform (S / (V + 1)))) ≤
    ∫⁻ u in Set.Ioi (1 : ℝ),
      ENNReal.ofReal (Real.exp (Real.log u * S - (u - 1 - Real.log u) * V) *
        ((1 / 2) * u * Real.exp (-(u - 1)))) ∂volume := by
  let B : ℝ := V + 1
  have hB_pos : 0 < B := by dsimp [B]; linarith
  let uStar : ℝ := 1 + S / B
  have huStar_ge : 1 ≤ uStar := by dsimp [uStar]; linarith [div_nonneg hS hB_pos.le]
  have huStar_pos : 0 < uStar := by linarith
  let δ₀ : ℝ := Real.sqrt (2 * uStar / B)
  have hδ₀_pos : 0 < δ₀ := Real.sqrt_pos.mpr (by positivity)
  have hsub : Set.Ioo uStar (uStar + δ₀) ⊆ Set.Ioi (1 : ℝ) := fun u hu ↦
    lt_of_le_of_lt huStar_ge hu.1
  have hpt : ∀ u ∈ Set.Ioo uStar (uStar + δ₀),
      ENNReal.ofReal ((1 / 2) * Real.exp (-1) * Real.exp (B * cramerTransform (S / B))) ≤
      ENNReal.ofReal (Real.exp (Real.log u * S - (u - 1 - Real.log u) * V) *
        ((1 / 2) * u * Real.exp (-(u - 1)))) := by
    intro u hu
    refine ENNReal.ofReal_le_ofReal ?_
    have hu_pos : 0 < u := lt_trans huStar_pos hu.1
    let r : ℝ := u - uStar
    have hr0 : 0 < r := sub_pos.mpr hu.1
    have hr_lt : r < δ₀ := by dsimp [r]; linarith [hu.2]
    have hrew : Real.exp (Real.log u * S - (u - 1 - Real.log u) * V) *
        ((1 / 2) * u * Real.exp (-(u - 1))) =
        (1 / 2) * Real.exp ((S + B) * Real.log u - B * (u - 1)) := by
      have hu_eq : u = Real.exp (Real.log u) := (Real.exp_log hu_pos).symm
      conv_lhs => rw [show ((1 / 2) * u * Real.exp (-(u - 1))) =
        (1 / 2) * (Real.exp (Real.log u) * Real.exp (-(u - 1))) by
          rw [← hu_eq]; ring]
      rw [← mul_assoc, mul_comm _ (1 / 2), mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2; dsimp [B]; ring
    rw [hrew, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hSB : S + B = B * uStar := by
      dsimp [uStar]; field_simp [hB_pos.ne']; ring
    have hvalStar : (S + B) * Real.log uStar - B * (uStar - 1) =
        B * cramerTransform (S / B) := by
      rw [hSB, cramerTransform_eq]
      dsimp [uStar]
      have h1 : S / B + 1 = 1 + S / B := add_comm _ _
      rw [h1]
      field_simp [hB_pos.ne']
      ring
    have hlog_split : Real.log u = Real.log uStar + Real.log (1 + r / uStar) := by
      have h1 : u = uStar * (1 + r / uStar) := by
        dsimp [r]; field_simp [huStar_pos.ne']; ring
      rw [h1, Real.log_mul huStar_pos.ne' (by positivity)]
    have hdiff : ((S + B) * Real.log u - B * (u - 1)) - B * cramerTransform (S / B) =
        B * uStar * (Real.log (1 + r / uStar) - r / uStar) := by
      rw [← hvalStar, hlog_split, hSB]
      dsimp [r]
      field_simp [huStar_pos.ne']
      ring
    have hquad : -(r ^ 2 / (2 * uStar ^ 2)) ≤ Real.log (1 + r / uStar) - r / uStar := by
      have h := log_one_add_sub_ge_neg_sq_div_two (div_nonneg hr0.le huStar_pos.le)
      have hrew2 : (r / uStar) ^ 2 / 2 = r ^ 2 / (2 * uStar ^ 2) := by
        rw [div_pow, div_div, mul_comm (uStar ^ 2) 2]
      rwa [hrew2] at h
    have hquad2 : -1 ≤ B * uStar * (Real.log (1 + r / uStar) - r / uStar) := by
      have h1 : -(B * r ^ 2 / (2 * uStar)) ≤
          B * uStar * (Real.log (1 + r / uStar) - r / uStar) := by
        have hm := mul_le_mul_of_nonneg_left hquad (mul_nonneg hB_pos.le huStar_pos.le)
        calc
          -(B * r ^ 2 / (2 * uStar)) = B * uStar * -(r ^ 2 / (2 * uStar ^ 2)) := by
            field_simp [huStar_pos.ne']
          _ ≤ B * uStar * (Real.log (1 + r / uStar) - r / uStar) := hm
      have hr2 : r ^ 2 ≤ 2 * uStar / B := by
        calc
          r ^ 2 ≤ δ₀ ^ 2 := by nlinarith
          _ = 2 * uStar / B := Real.sq_sqrt (by positivity)
      have h2 : B * r ^ 2 / (2 * uStar) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have := mul_le_mul_of_nonneg_left hr2 hB_pos.le
        rwa [mul_div_cancel₀ _ hB_pos.ne'] at this
      linarith
    linarith
  have hle_const : (1 / (2 * Real.exp 1 * (2 * (t : ℝ) + 1))) ≤
      (1 / 2) * Real.exp (-1) * δ₀ := by
    have hB_le : B ≤ (t : ℝ) + 1 := by dsimp [B]; linarith
    have hsq : (1 / (2 * (t : ℝ) + 1)) ^ 2 ≤ 2 * uStar / B := by
      rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) hB_pos]
      nlinarith
    have hδ_ge : 1 / (2 * (t : ℝ) + 1) ≤ δ₀ := by
      calc
        1 / (2 * (t : ℝ) + 1) = Real.sqrt ((1 / (2 * (t : ℝ) + 1)) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (2 * uStar / B) := Real.sqrt_le_sqrt hsq
    rw [Real.exp_neg]
    have hmul := mul_le_mul_of_nonneg_left hδ_ge (by positivity : 0 ≤ (1 / 2) * (Real.exp 1)⁻¹)
    calc
      1 / (2 * Real.exp 1 * (2 * (t : ℝ) + 1))
          = (1 / 2) * (Real.exp 1)⁻¹ * (1 / (2 * (t : ℝ) + 1)) := by
        field_simp [Real.exp_ne_zero, show (2 : ℝ) * (t : ℝ) + 1 ≠ 0 by positivity]
      _ ≤ (1 / 2) * (Real.exp 1)⁻¹ * δ₀ := hmul
  calc
    ENNReal.ofReal ((1 / (2 * Real.exp 1 * (2 * (t : ℝ) + 1))) *
        Real.exp ((V + 1) * cramerTransform (S / (V + 1))))
        ≤ ENNReal.ofReal (((1 / 2) * Real.exp (-1) * δ₀) *
            Real.exp (B * cramerTransform (S / B))) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hle_const (Real.exp_nonneg _))
    _ = ENNReal.ofReal ((1 / 2) * Real.exp (-1) * Real.exp (B * cramerTransform (S / B))) *
          ENNReal.ofReal δ₀ := by
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    _ = ∫⁻ _u in Set.Ioo uStar (uStar + δ₀),
          ENNReal.ofReal ((1 / 2) * Real.exp (-1) *
            Real.exp (B * cramerTransform (S / B))) ∂volume := by
      rw [setLIntegral_const, Real.volume_Ioo, add_sub_cancel_left]
    _ ≤ ∫⁻ u in Set.Ioo uStar (uStar + δ₀),
          ENNReal.ofReal (Real.exp (Real.log u * S - (u - 1 - Real.log u) * V) *
            ((1 / 2) * u * Real.exp (-(u - 1)))) ∂volume :=
      setLIntegral_mono' measurableSet_Ioo hpt
    _ ≤ ∫⁻ u in Set.Ioi (1 : ℝ),
          ENNReal.ofReal (Real.exp (Real.log u * S - (u - 1 - Real.log u) * V) *
            ((1 / 2) * u * Real.exp (-(u - 1)))) ∂volume :=
      lintegral_mono_set hsub

/-- One-sided exponential mixture supermartingale bound for normalized martingale differences
`|Y_s| ≤ 1`, `w_s ∈ [0, 1]`. -/
private theorem bernstein_one_sided_supermartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {w Y : ℕ → Ω → ℝ}
    (hw_meas : ∀ s, StronglyMeasurable[ℱ s] (w s))
    (hw_bdd : ∀ s, ∀ᵐ ω ∂μ, w s ω ∈ Set.Icc (0 : ℝ) 1)
    (hY_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (Y s))
    (hY_bdd : ∀ s, ∀ᵐ ω ∂μ, |Y s ω| ≤ 1)
    (hY_mean : ∀ s, μ[Y s | ℱ s] =ᵐ[μ] 0) :
    let S : ℕ → Ω → ℝ := fun t ω ↦ ∑ s ∈ Finset.range t, w s ω * Y s ω
    let V : ℕ → Ω → ℝ := fun t ω ↦
      ∑ s ∈ Finset.range t, (w s ω) ^ 2 * μ[fun ω' ↦ (Y s ω') ^ 2 | ℱ s] ω
    let M : ℕ → Ω → ℝ≥0∞ := fun t ω ↦
      ∫⁻ u in Set.Ioi (1 : ℝ),
        ENNReal.ofReal (Real.exp (Real.log u * S t ω - (u - 1 - Real.log u) * V t ω) *
          ((1 / 2) * u * Real.exp (-(u - 1)))) ∂volume
    (∀ t, Measurable[ℱ t] (M t)) ∧
    (∀ t, ∀ A : Set Ω, MeasurableSet[ℱ t] A →
      ∫⁻ ω in A, M (t + 1) ω ∂μ ≤ ∫⁻ ω in A, M t ω ∂μ) ∧
    (∫⁻ ω, M 0 ω ∂μ = 1) := by
  intro S V M
  have hS_sm : ∀ t : ℕ, StronglyMeasurable[ℱ t] (S t) := by
    intro t
    refine Finset.stronglyMeasurable_fun_sum (Finset.range t) fun s hs ↦ ?_
    have hst : s + 1 ≤ t := Finset.mem_range.mp hs
    exact ((hw_meas s).mono (ℱ.mono (Nat.le_of_succ_le hst))).mul
      ((hY_meas s).mono (ℱ.mono hst))
  have hV_sm : ∀ t : ℕ, StronglyMeasurable[ℱ t] (V t) := by
    intro t
    refine Finset.stronglyMeasurable_fun_sum (Finset.range t) fun s hs ↦ ?_
    have hst : s ≤ t := Nat.le_of_lt (Finset.mem_range.mp hs)
    exact (((hw_meas s).pow 2).mul stronglyMeasurable_condExp).mono (ℱ.mono hst)
  have hS_bdd : ∀ t : ℕ, ∀ᵐ ω ∂μ, |S t ω| ≤ (t : ℝ) := by
    intro t
    have hstep : ∀ s ∈ Finset.range t, ∀ᵐ ω ∂μ, |w s ω * Y s ω| ≤ 1 := by
      intro s _
      filter_upwards [hw_bdd s, hY_bdd s] with ω hw hY
      rw [abs_mul, abs_of_nonneg hw.1]
      nlinarith [hw.1, hw.2, abs_nonneg (Y s ω)]
    filter_upwards [(ae_ball_iff (Finset.countable_toSet (Finset.range t))).mpr hstep] with ω hω
    calc
      |S t ω| ≤ ∑ s ∈ Finset.range t, |w s ω * Y s ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s ∈ Finset.range t, (1 : ℝ) := Finset.sum_le_sum fun s hs ↦ hω s hs
      _ = (t : ℝ) := by simp
  have hY2_bdd : ∀ s : ℕ, ∀ᵐ ω ∂μ, (Y s ω) ^ 2 ≤ 1 := by
    intro s
    filter_upwards [hY_bdd s] with ω hY
    nlinarith [abs_le.mp hY]
  have hY2_int : ∀ s : ℕ, Integrable (fun ω ↦ (Y s ω) ^ 2) μ := by
    intro s
    refine Integrable.of_bound (((hY_meas s).mono (ℱ.le (s + 1))).pow 2).aestronglyMeasurable
      1 ?_
    filter_upwards [hY2_bdd s] with ω h
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact h
  have hcond_Y2_bdd : ∀ s : ℕ, ∀ᵐ ω ∂μ,
      μ[fun ω' ↦ (Y s ω') ^ 2 | ℱ s] ω ∈ Set.Icc (0 : ℝ) 1 := by
    intro s
    have h0 : (0 : Ω → ℝ) ≤ᵐ[μ] μ[fun ω' ↦ (Y s ω') ^ 2 | ℱ s] :=
      condExp_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    have h1 : μ[fun ω' ↦ (Y s ω') ^ 2 | ℱ s] ≤ᵐ[μ] (fun _ ↦ (1 : ℝ)) := by
      have hm := condExp_mono (m := ℱ s) (hY2_int s) (integrable_const (1 : ℝ)) (hY2_bdd s)
      rwa [condExp_const (ℱ.le s) (1 : ℝ)] at hm
    filter_upwards [h0, h1] with ω h0ω h1ω
    exact ⟨h0ω, h1ω⟩
  have hV_bdd : ∀ t : ℕ, ∀ᵐ ω ∂μ, V t ω ∈ Set.Icc (0 : ℝ) (t : ℝ) := by
    intro t
    have hstep : ∀ s ∈ Finset.range t, ∀ᵐ ω ∂μ,
        (w s ω) ^ 2 * μ[fun ω' ↦ (Y s ω') ^ 2 | ℱ s] ω ∈ Set.Icc (0 : ℝ) 1 := by
      intro s _
      filter_upwards [hw_bdd s, hcond_Y2_bdd s] with ω hw hc
      refine ⟨mul_nonneg (sq_nonneg _) hc.1, ?_⟩
      have hw2 : (w s ω) ^ 2 ≤ 1 := by nlinarith [hw.1, hw.2]
      nlinarith [sq_nonneg (w s ω), hc.1, hc.2]
    filter_upwards [(ae_ball_iff (Finset.countable_toSet (Finset.range t))).mpr hstep] with ω hω
    refine ⟨Finset.sum_nonneg fun s hs ↦ (hω s hs).1, ?_⟩
    calc
      V t ω ≤ ∑ _s ∈ Finset.range t, (1 : ℝ) := Finset.sum_le_sum fun s hs ↦ (hω s hs).2
      _ = (t : ℝ) := by simp
  have hjoint_meas : ∀ t : ℕ,
      @Measurable (ℝ × Ω) ℝ≥0∞ (MeasurableSpace.prod inferInstance (ℱ t)) inferInstance
        (fun p ↦ ENNReal.ofReal (Real.exp (Real.log p.1 * S t p.2 -
          (p.1 - 1 - Real.log p.1) * V t p.2) *
          ((1 / 2) * p.1 * Real.exp (-(p.1 - 1))))) := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    have hS' : Measurable (fun p : ℝ × Ω ↦ S t p.2) := (hS_sm t).measurable.comp measurable_snd
    have hV' : Measurable (fun p : ℝ × Ω ↦ V t p.2) := (hV_sm t).measurable.comp measurable_snd
    have hu' : Measurable (fun p : ℝ × Ω ↦ p.1) := measurable_fst
    have hlog : Measurable (fun p : ℝ × Ω ↦ Real.log p.1) := Real.measurable_log.comp hu'
    have hexp1 : Measurable (fun p : ℝ × Ω ↦
        Real.exp (Real.log p.1 * S t p.2 - (p.1 - 1 - Real.log p.1) * V t p.2)) :=
      Real.measurable_exp.comp ((hlog.mul hS').sub (((hu'.sub measurable_const).sub hlog).mul hV'))
    have hexp2 : Measurable (fun p : ℝ × Ω ↦ (1 / 2) * p.1 * Real.exp (-(p.1 - 1))) :=
      (measurable_const.mul hu').mul (Real.measurable_exp.comp (hu'.sub measurable_const).neg)
    exact ENNReal.measurable_ofReal.comp (hexp1.mul hexp2)
  have hM_meas : ∀ t : ℕ, Measurable[ℱ t] (M t) := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    exact Measurable.lintegral_prod_left (hjoint_meas t)
  have hstep_u : ∀ (t : ℕ) (u : ℝ), 1 < u → ∀ A : Set Ω, MeasurableSet[ℱ t] A →
      ∫⁻ ω in A, ENNReal.ofReal (Real.exp (Real.log u * S (t + 1) ω -
        (u - 1 - Real.log u) * V (t + 1) ω)) ∂μ ≤
      ∫⁻ ω in A, ENNReal.ofReal (Real.exp (Real.log u * S t ω -
        (u - 1 - Real.log u) * V t ω)) ∂μ := by
    intro t u hu A hA
    have hu0 : 0 < u := by linarith
    have hlog_pos : 0 < Real.log u := Real.log_pos hu
    have hphi_nn : 0 ≤ u - 1 - Real.log u := by
      have := Real.add_one_le_exp (Real.log u)
      rw [Real.exp_log hu0] at this; linarith
    let E_t : Ω → ℝ := fun ω ↦ Real.exp (Real.log u * S t ω - (u - 1 - Real.log u) * V t ω)
    let c_t : Ω → ℝ := fun ω ↦ (w t ω) ^ 2 * μ[fun ω' ↦ (Y t ω') ^ 2 | ℱ t] ω
    let Z_t : Ω → ℝ := fun ω ↦ E_t ω * Real.exp (-(u - 1 - Real.log u) * c_t ω)
    let X_t : Ω → ℝ := fun ω ↦ Real.exp (Real.log u * (w t ω * Y t ω))
    have hE_sm : StronglyMeasurable[ℱ t] E_t :=
      Real.continuous_exp.comp_stronglyMeasurable
        (((hS_sm t).const_mul (Real.log u)).sub ((hV_sm t).const_mul (u - 1 - Real.log u)))
    have hc_sm : StronglyMeasurable[ℱ t] c_t :=
      ((hw_meas t).pow 2).mul stronglyMeasurable_condExp
    have hZ_sm : StronglyMeasurable[ℱ t] Z_t :=
      hE_sm.mul (Real.continuous_exp.comp_stronglyMeasurable (hc_sm.const_mul _))
    have hX_sm : StronglyMeasurable[ℱ (t + 1)] X_t :=
      Real.continuous_exp.comp_stronglyMeasurable
        ((((hw_meas t).mono (ℱ.mono (Nat.le_succ t))).mul (hY_meas t)).const_mul (Real.log u))
    have hE_int : Integrable E_t μ := by
      refine Integrable.of_bound (hE_sm.mono (ℱ.le t)).aestronglyMeasurable
        (Real.exp (Real.log u * (t : ℝ))) ?_
      filter_upwards [hS_bdd t, hV_bdd t] with ω hSω hVω
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
      refine Real.exp_le_exp.mpr ?_
      have h1 : Real.log u * S t ω ≤ Real.log u * (t : ℝ) :=
        mul_le_mul_of_nonneg_left (le_of_abs_le hSω) hlog_pos.le
      have h2 : 0 ≤ (u - 1 - Real.log u) * V t ω := mul_nonneg hphi_nn hVω.1
      linarith
    have hZ_bdd : ∀ᵐ ω ∂μ, |Z_t ω| ≤ Real.exp (Real.log u * (t : ℝ)) := by
      filter_upwards [hS_bdd t, hV_bdd t, hcond_Y2_bdd t] with ω hSω hVω hcω
      rw [abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))]
      have h1 : E_t ω ≤ Real.exp (Real.log u * (t : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have := mul_le_mul_of_nonneg_left (le_of_abs_le hSω) hlog_pos.le
        have := mul_nonneg hphi_nn hVω.1
        linarith
      have h2 : Real.exp (-(u - 1 - Real.log u) * c_t ω) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ c_t ω := mul_nonneg (sq_nonneg _) hcω.1
        nlinarith
      nlinarith [Real.exp_nonneg (Real.log u * S t ω - (u - 1 - Real.log u) * V t ω)]
    have hX_bdd : ∀ᵐ ω ∂μ, |X_t ω| ≤ Real.exp (Real.log u) := by
      filter_upwards [hw_bdd t, hY_bdd t] with ω hw hY
      rw [abs_of_nonneg (Real.exp_nonneg _)]
      refine Real.exp_le_exp.mpr ?_
      have hwy : w t ω * Y t ω ≤ 1 := by
        have := abs_mul (w t ω) (Y t ω)
        rw [abs_of_nonneg hw.1] at this
        have habs : |w t ω * Y t ω| ≤ 1 := by rw [this]; nlinarith [hw.1, hw.2, abs_nonneg (Y t ω)]
        exact (le_abs_self _).trans habs
      nlinarith
    have hZX_int : Integrable (fun ω ↦ Z_t ω * X_t ω) μ := by
      refine Integrable.of_bound
        ((hZ_sm.mono (ℱ.le t)).mul (hX_sm.mono (ℱ.le (t + 1)))).aestronglyMeasurable
        (Real.exp (Real.log u * (t : ℝ)) * Real.exp (Real.log u)) ?_
      filter_upwards [hZ_bdd, hX_bdd] with ω hZω hXω
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hZω hXω (abs_nonneg _) (Real.exp_nonneg _)
    have hX_int : Integrable X_t μ :=
      Integrable.of_bound (hX_sm.mono (ℱ.le (t + 1))).aestronglyMeasurable (Real.exp (Real.log u))
        (by filter_upwards [hX_bdd] with ω h; rwa [Real.norm_eq_abs])
    have hY_int : Integrable (Y t) μ :=
      Integrable.of_bound ((hY_meas t).mono (ℱ.le (t + 1))).aestronglyMeasurable 1
        (by filter_upwards [hY_bdd t] with ω h; rwa [Real.norm_eq_abs])
    have hwY_int : Integrable (fun ω ↦ w t ω * Y t ω) μ := by
      refine Integrable.of_bound
        (((hw_meas t).mono (ℱ.le t)).mul ((hY_meas t).mono (ℱ.le (t + 1)))).aestronglyMeasurable
        1 ?_
      filter_upwards [hw_bdd t, hY_bdd t] with ω hw hY
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw.1]
      nlinarith [hw.1, hw.2, abs_nonneg (Y t ω)]
    have hw2Y2_int : Integrable (fun ω ↦ (w t ω) ^ 2 * (Y t ω) ^ 2) μ := by
      refine Integrable.of_bound
        ((((hw_meas t).mono (ℱ.le t)).pow 2).mul
          (((hY_meas t).mono (ℱ.le (t + 1))).pow 2)).aestronglyMeasurable 1 ?_
      filter_upwards [hw_bdd t, hY2_bdd t] with ω hw hY
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      nlinarith [hw.1, hw.2, sq_nonneg (w t ω), sq_nonneg (Y t ω)]
    have hX_cond_le : μ[X_t | ℱ t] ≤ᵐ[μ] fun ω ↦ Real.exp ((u - 1 - Real.log u) * c_t ω) := by
      have hpt_le : X_t ≤ᵐ[μ] fun ω ↦ 1 + Real.log u * (w t ω * Y t ω) +
          (u - 1 - Real.log u) * ((w t ω) ^ 2 * (Y t ω) ^ 2) := by
        filter_upwards [hw_bdd t, hY_bdd t] with ω hw hY
        have hwy_abs : |w t ω * Y t ω| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg hw.1]
          nlinarith [hw.1, hw.2, abs_nonneg (Y t ω)]
        have hineq := exp_sub_one_sub_le_sq_mul hlog_pos.le hwy_abs
        rw [Real.exp_log hu0] at hineq
        dsimp [X_t]
        nlinarith [mul_pow (w t ω) (Y t ω) 2]
      have hrhs_int : Integrable (fun ω ↦ 1 + Real.log u * (w t ω * Y t ω) +
          (u - 1 - Real.log u) * ((w t ω) ^ 2 * (Y t ω) ^ 2)) μ :=
        ((integrable_const (1 : ℝ)).add (hwY_int.const_mul _)).add (hw2Y2_int.const_mul _)
      have hmono := condExp_mono (m := ℱ t) hX_int hrhs_int hpt_le
      have hlin1 : μ[fun ω ↦ 1 + Real.log u * (w t ω * Y t ω) +
          (u - 1 - Real.log u) * ((w t ω) ^ 2 * (Y t ω) ^ 2) | ℱ t] =ᵐ[μ]
          μ[fun ω ↦ 1 + Real.log u * (w t ω * Y t ω) | ℱ t] +
          μ[fun ω ↦ (u - 1 - Real.log u) * ((w t ω) ^ 2 * (Y t ω) ^ 2) | ℱ t] :=
        condExp_add ((integrable_const 1).add (hwY_int.const_mul _)) (hw2Y2_int.const_mul _) (ℱ t)
      have hlin2 : μ[fun ω ↦ 1 + Real.log u * (w t ω * Y t ω) | ℱ t] =ᵐ[μ]
          μ[fun _ ↦ (1 : ℝ) | ℱ t] + μ[fun ω ↦ Real.log u * (w t ω * Y t ω) | ℱ t] :=
        condExp_add (integrable_const 1) (hwY_int.const_mul _) (ℱ t)
      have h1_c : μ[fun _ ↦ (1 : ℝ) | ℱ t] = (fun _ ↦ (1 : ℝ)) := condExp_const (ℱ.le t) (1 : ℝ)
      have h2_c : μ[fun ω ↦ Real.log u * (w t ω * Y t ω) | ℱ t] =ᵐ[μ] 0 := by
        have ha : μ[fun ω ↦ Real.log u * (w t ω * Y t ω) | ℱ t] =ᵐ[μ]
            Real.log u • μ[fun ω ↦ w t ω * Y t ω | ℱ t] :=
          condExp_smul (Real.log u) (fun ω ↦ w t ω * Y t ω) (ℱ t)
        have hb : μ[fun ω ↦ w t ω * Y t ω | ℱ t] =ᵐ[μ] w t * μ[Y t | ℱ t] :=
          condExp_mul_of_stronglyMeasurable_left (hw_meas t) hwY_int hY_int
        filter_upwards [ha, hb, hY_mean t] with ω h1 h2 h3
        simp [h1, h2, h3]
      have h3_c : μ[fun ω ↦ (u - 1 - Real.log u) * ((w t ω) ^ 2 * (Y t ω) ^ 2) | ℱ t] =ᵐ[μ]
          fun ω ↦ (u - 1 - Real.log u) * c_t ω := by
        have ha : μ[fun ω ↦ (u - 1 - Real.log u) * ((w t ω) ^ 2 * (Y t ω) ^ 2) | ℱ t] =ᵐ[μ]
            (u - 1 - Real.log u) • μ[fun ω ↦ (w t ω) ^ 2 * (Y t ω) ^ 2 | ℱ t] :=
          condExp_smul (μ := μ) (u - 1 - Real.log u)
            (fun ω ↦ (w t ω) ^ 2 * (Y t ω) ^ 2) (ℱ t)
        have hb := condExp_mul_of_stronglyMeasurable_left ((hw_meas t).pow 2) hw2Y2_int (hY2_int t)
        filter_upwards [ha, hb] with ω h1 h2
        simpa [c_t, Pi.mul_apply, smul_eq_mul] using
          h1.trans (congrArg ((u - 1 - Real.log u) * ·) h2)
      filter_upwards [hmono, hlin1, hlin2, h2_c, h3_c] with ω hm hl1 hl2 h2 h3
      have hrhs : μ[X_t | ℱ t] ω ≤ 1 + (u - 1 - Real.log u) * c_t ω := by
        have h2' : μ[fun ω ↦ Real.log u * (w t ω * Y t ω) | ℱ t] ω = 0 := h2
        have h1' : μ[fun _ ↦ (1 : ℝ) | ℱ t] ω = 1 := congrFun h1_c ω
        have : μ[fun ω ↦ 1 + Real.log u * (w t ω * Y t ω) +
            (u - 1 - Real.log u) * ((w t ω) ^ 2 * (Y t ω) ^ 2) | ℱ t] ω =
            1 + (u - 1 - Real.log u) * c_t ω := by
          rw [hl1, Pi.add_apply, hl2, Pi.add_apply, h1', h2', add_zero, h3]
        linarith
      exact hrhs.trans (by linarith [Real.add_one_le_exp ((u - 1 - Real.log u) * c_t ω)])
    have hZX_eq_pt : ∀ ω, Real.exp (Real.log u * S (t + 1) ω -
        (u - 1 - Real.log u) * V (t + 1) ω) = Z_t ω * X_t ω := by
      intro ω
      simp only [S, V, Finset.sum_range_succ, Z_t, E_t, X_t, c_t, ← Real.exp_add]
      congr 1; ring
    have hbochner : ∫ ω in A, Z_t ω * X_t ω ∂μ ≤ ∫ ω in A, E_t ω ∂μ := by
      have hcond_eq : ∫ ω in A, Z_t ω * X_t ω ∂μ =
          ∫ ω in A, μ[fun ω' ↦ Z_t ω' * X_t ω' | ℱ t] ω ∂μ :=
        (setIntegral_condExp (ℱ.le t) hZX_int hA).symm
      have hpull : μ[fun ω' ↦ Z_t ω' * X_t ω' | ℱ t] =ᵐ[μ] fun ω ↦ Z_t ω * μ[X_t | ℱ t] ω :=
        condExp_mul_of_stronglyMeasurable_left hZ_sm hZX_int hX_int
      rw [hcond_eq, setIntegral_congr_ae (ℱ.le t _ hA) (hpull.mono fun _ h _ ↦ h)]
      have hZ_Xcond_int : IntegrableOn (fun ω ↦ Z_t ω * μ[X_t | ℱ t] ω) A μ :=
        (integrable_condExp.congr hpull).integrableOn
      refine setIntegral_mono_ae_restrict hZ_Xcond_int hE_int.integrableOn ?_
      filter_upwards [ae_restrict_of_ae hX_cond_le] with ω hω
      calc
        Z_t ω * μ[X_t | ℱ t] ω ≤ Z_t ω * Real.exp ((u - 1 - Real.log u) * c_t ω) :=
          mul_le_mul_of_nonneg_left hω (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
        _ = E_t ω := by
          dsimp [Z_t]
          rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    simp_rw [hZX_eq_pt]
    rw [← ofReal_integral_eq_lintegral_ofReal hZX_int.integrableOn
        (Filter.Eventually.of_forall fun _ ↦
          mul_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) (Real.exp_nonneg _)),
      ← ofReal_integral_eq_lintegral_ofReal hE_int.integrableOn
        (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hbochner
  refine ⟨hM_meas, ?_, ?_⟩
  · intro t A hA
    have hswap : ∀ k,
        ∫⁻ ω in A, M k ω ∂μ =
          ∫⁻ u in Set.Ioi (1 : ℝ),
            (∫⁻ ω in A, ENNReal.ofReal (Real.exp (Real.log u * S k ω -
              (u - 1 - Real.log u) * V k ω)) ∂μ) *
            ENNReal.ofReal ((1 / 2) * u * Real.exp (-(u - 1))) ∂volume := by
      intro k
      have hm_prod : AEMeasurable
          (Function.uncurry fun ω u ↦ ENNReal.ofReal (Real.exp (Real.log u * S k ω -
            (u - 1 - Real.log u) * V k ω) * ((1 / 2) * u * Real.exp (-(u - 1)))))
          ((μ.restrict A).prod (volume.restrict (Set.Ioi (1 : ℝ)))) := by
        have hm' := (hjoint_meas k).mono (MeasurableSpace.prod_mono le_rfl (ℱ.le k)) le_rfl
        exact (hm'.comp measurable_swap).aemeasurable
      rw [lintegral_lintegral_swap hm_prod]
      refine setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      have hfactor : ∀ ω,
          ENNReal.ofReal (Real.exp (Real.log u * S k ω - (u - 1 - Real.log u) * V k ω) *
            ((1 / 2) * u * Real.exp (-(u - 1)))) =
          ENNReal.ofReal (Real.exp (Real.log u * S k ω - (u - 1 - Real.log u) * V k ω)) *
            ENNReal.ofReal ((1 / 2) * u * Real.exp (-(u - 1))) :=
        fun ω ↦ ENNReal.ofReal_mul (Real.exp_nonneg _)
      simp_rw [hfactor]
      exact lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    rw [hswap (t + 1), hswap t]
    refine setLIntegral_mono' measurableSet_Ioi fun u (hu : 1 < u) ↦ ?_
    exact mul_le_mul_left (hstep_u t u hu A hA) _
  · have hM0 : ∀ ω, M 0 ω = 1 := by
      intro ω
      simp only [M, S, V, Finset.range_zero, Finset.sum_empty, mul_zero, sub_self, Real.exp_zero,
        one_mul]
      exact lintegral_prior_Ioi_one
    simp [hM0]

private theorem measure_le_ofReal_of_lt_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Set Ω} {δ : ℝ}
    (h : δ < 1 → μ s ≤ ENNReal.ofReal δ) : μ s ≤ ENNReal.ofReal δ := by
  by_cases hδ1 : 1 ≤ δ
  · calc
      μ s ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
      _ ≤ ENNReal.ofReal δ := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hδ1
  · exact h (not_le.mp hδ1)

/-- **Theorem E.1 (`th:bernstein`, Domingues et al. 2021)** — Cramér-transform anytime
self-normalized Bernstein inequality for martingales. -/
theorem bernstein_martingale_cramer {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {w Y : ℕ → Ω → ℝ} {b : ℝ} (hb : 0 < b)
    (hw_meas : ∀ s, StronglyMeasurable[ℱ s] (w s))
    (hw_bdd : ∀ s, ∀ᵐ ω ∂μ, w s ω ∈ Set.Icc (0 : ℝ) 1)
    (hY_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (Y s))
    (hY_bdd : ∀ s, ∀ᵐ ω ∂μ, |Y s ω| ≤ b)
    (hY_mean : ∀ s, μ[Y s | ℱ s] =ᵐ[μ] 0)
    {δ : ℝ} (hδ : 0 < δ) :
    let S : ℕ → Ω → ℝ := fun t ω ↦ ∑ s ∈ Finset.range t, w s ω * Y s ω
    let V : ℕ → Ω → ℝ := fun t ω ↦
      ∑ s ∈ Finset.range t, (w s ω) ^ 2 * μ[fun ω' ↦ (Y s ω') ^ 2 | ℱ s] ω
    μ {ω | ∃ t ≥ 1,
      (V t ω / b ^ 2 + 1) * cramerTransform (b * |S t ω| / (V t ω + b ^ 2)) ≥
        Real.log (1 / δ) + Real.log (4 * Real.exp 1 * (2 * (t : ℝ) + 1))} ≤
      ENNReal.ofReal δ := by
  intro S V
  refine measure_le_ofReal_of_lt_one fun hδ1 ↦ ?_
  · let Yn : ℕ → Ω → ℝ := fun s ω ↦ Y s ω / b
    have hYn_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (Yn s) := fun s ↦ by
      have heq : Yn s = fun ω ↦ b⁻¹ * Y s ω := by ext ω; dsimp [Yn]; ring
      rw [heq]; exact (hY_meas s).const_mul b⁻¹
    have hYn_bdd : ∀ s, ∀ᵐ ω ∂μ, |Yn s ω| ≤ 1 := by
      intro s
      filter_upwards [hY_bdd s] with ω h
      dsimp [Yn]
      rw [abs_div, abs_of_pos hb, div_le_one hb]
      exact h
    have hYn_mean : ∀ s, μ[Yn s | ℱ s] =ᵐ[μ] 0 := by
      intro s
      have heq : Yn s = b⁻¹ • Y s := by ext ω; dsimp [Yn]; simp [div_eq_inv_mul]
      have hc : μ[Yn s | ℱ s] =ᵐ[μ] b⁻¹ • μ[Y s | ℱ s] := by
        rw [heq]; exact condExp_smul b⁻¹ (Y s) (ℱ s)
      filter_upwards [hc, hY_mean s] with ω h1 h2
      simp [h1, h2]
    let Yneg : ℕ → Ω → ℝ := fun s ω ↦ -(Yn s ω)
    have hYneg_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (Yneg s) := fun s ↦ (hYn_meas s).neg
    have hYneg_bdd : ∀ s, ∀ᵐ ω ∂μ, |Yneg s ω| ≤ 1 := by
      intro s; filter_upwards [hYn_bdd s] with ω h; simpa [Yneg] using h
    have hYneg_mean : ∀ s, μ[Yneg s | ℱ s] =ᵐ[μ] 0 := by
      intro s
      have hc : μ[Yneg s | ℱ s] =ᵐ[μ] -μ[Yn s | ℱ s] := condExp_neg (Yn s) (ℱ s)
      filter_upwards [hc, hYn_mean s] with ω h1 h2
      simp [h1, h2]
    obtain ⟨hM1_meas, hM1_super, hM1_0⟩ :=
      bernstein_one_sided_supermartingale hw_meas hw_bdd hYn_meas hYn_bdd hYn_mean
    obtain ⟨hM2_meas, hM2_super, hM2_0⟩ :=
      bernstein_one_sided_supermartingale hw_meas hw_bdd hYneg_meas hYneg_bdd hYneg_mean
    let Sn : ℕ → Ω → ℝ := fun t ω ↦ ∑ s ∈ Finset.range t, w s ω * Yn s ω
    let Vn : ℕ → Ω → ℝ := fun t ω ↦
      ∑ s ∈ Finset.range t, (w s ω) ^ 2 * μ[fun ω' ↦ (Yn s ω') ^ 2 | ℱ s] ω
    let Sneg : ℕ → Ω → ℝ := fun t ω ↦ ∑ s ∈ Finset.range t, w s ω * Yneg s ω
    let Vneg : ℕ → Ω → ℝ := fun t ω ↦
      ∑ s ∈ Finset.range t, (w s ω) ^ 2 * μ[fun ω' ↦ (Yneg s ω') ^ 2 | ℱ s] ω
    let M1 : ℕ → Ω → ℝ≥0∞ := fun t ω ↦
      ∫⁻ u in Set.Ioi (1 : ℝ),
        ENNReal.ofReal (Real.exp (Real.log u * Sn t ω - (u - 1 - Real.log u) * Vn t ω) *
          ((1 / 2) * u * Real.exp (-(u - 1)))) ∂volume
    let M2 : ℕ → Ω → ℝ≥0∞ := fun t ω ↦
      ∫⁻ u in Set.Ioi (1 : ℝ),
        ENNReal.ofReal (Real.exp (Real.log u * Sneg t ω - (u - 1 - Real.log u) * Vneg t ω) *
          ((1 / 2) * u * Real.exp (-(u - 1)))) ∂volume
    let M : ℕ → Ω → ℝ≥0∞ := fun t ω ↦
      ENNReal.ofReal (1 / 2) * M1 t ω + ENNReal.ofReal (1 / 2) * M2 t ω
    have hM_meas : ∀ t, Measurable[ℱ t] (M t) :=
      fun t ↦ ((hM1_meas t).const_mul _).add ((hM2_meas t).const_mul _)
    have hM_super : ∀ t, ∀ A : Set Ω, MeasurableSet[ℱ t] A →
        ∫⁻ ω in A, M (t + 1) ω ∂μ ≤ ∫⁻ ω in A, M t ω ∂μ := by
      intro t A hA
      have h1 : ∀ k, ∫⁻ ω in A, M k ω ∂μ =
          ENNReal.ofReal (1 / 2) * (∫⁻ ω in A, M1 k ω ∂μ) +
          ENNReal.ofReal (1 / 2) * (∫⁻ ω in A, M2 k ω ∂μ) := by
        intro k
        dsimp [M]
        rw [lintegral_add_left (((hM1_meas k).mono (ℱ.le k) le_rfl).const_mul _),
          lintegral_const_mul _ ((hM1_meas k).mono (ℱ.le k) le_rfl),
          lintegral_const_mul _ ((hM2_meas k).mono (ℱ.le k) le_rfl)]
      rw [h1 (t + 1), h1 t]
      exact add_le_add (mul_le_mul_right (hM1_super t A hA) _)
        (mul_le_mul_right (hM2_super t A hA) _)
    have hM_0 : ∫⁻ ω, M 0 ω ∂μ = 1 := by
      dsimp [M]
      rw [lintegral_add_left (((hM1_meas 0).mono (ℱ.le 0) le_rfl).const_mul _),
        lintegral_const_mul _ ((hM1_meas 0).mono (ℱ.le 0) le_rfl),
        lintegral_const_mul _ ((hM2_meas 0).mono (ℱ.le 0) le_rfl), hM1_0, hM2_0, mul_one,
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    have hYn2_eq : ∀ s, μ[fun ω' ↦ (Yn s ω') ^ 2 | ℱ s] =ᵐ[μ]
        fun ω ↦ μ[fun ω' ↦ (Y s ω') ^ 2 | ℱ s] ω / b ^ 2 := by
      intro s
      have hfun : (fun ω' ↦ (Yn s ω') ^ 2) = (b ^ 2)⁻¹ • fun ω' ↦ (Y s ω') ^ 2 := by
        ext ω'; dsimp [Yn]; rw [div_pow, div_eq_inv_mul]
      rw [hfun]
      filter_upwards [condExp_smul (μ := μ) (b ^ 2)⁻¹ (fun ω' ↦ (Y s ω') ^ 2) (ℱ s)] with ω hω
      simpa [div_eq_inv_mul] using hω
    have hYneg2_eq : ∀ s, (fun ω' ↦ (Yneg s ω') ^ 2) = (fun ω' ↦ (Yn s ω') ^ 2) := by
      intro s; ext ω'; simp [Yneg]
    have hY2_bdd : ∀ s, ∀ᵐ ω ∂μ, (Yn s ω) ^ 2 ≤ 1 := by
      intro s; filter_upwards [hYn_bdd s] with ω h; nlinarith [abs_le.mp h]
    have hY2_int : ∀ s, Integrable (fun ω ↦ (Yn s ω) ^ 2) μ := by
      intro s
      refine Integrable.of_bound (((hYn_meas s).mono (ℱ.le (s + 1))).pow 2).aestronglyMeasurable
        1 ?_
      filter_upwards [hY2_bdd s] with ω h
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact h
    have hVn_good : ∀ᵐ ω ∂μ, ∀ t : ℕ,
        Vn t ω = V t ω / b ^ 2 ∧ Vn t ω ∈ Set.Icc (0 : ℝ) (t : ℝ) := by
      rw [ae_all_iff]
      intro t
      have h1 : ∀ s ∈ Finset.range t, ∀ᵐ ω ∂μ,
          μ[fun ω' ↦ (Yn s ω') ^ 2 | ℱ s] ω = μ[fun ω' ↦ (Y s ω') ^ 2 | ℱ s] ω / b ^ 2 ∧
          (w s ω) ^ 2 * μ[fun ω' ↦ (Yn s ω') ^ 2 | ℱ s] ω ∈ Set.Icc (0 : ℝ) 1 := by
        intro s _
        have h0 : (0 : Ω → ℝ) ≤ᵐ[μ] μ[fun ω' ↦ (Yn s ω') ^ 2 | ℱ s] :=
          condExp_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        have h1' : μ[fun ω' ↦ (Yn s ω') ^ 2 | ℱ s] ≤ᵐ[μ] (fun _ ↦ (1 : ℝ)) := by
          have hm := condExp_mono (m := ℱ s) (hY2_int s) (integrable_const (1 : ℝ)) (hY2_bdd s)
          rwa [condExp_const (ℱ.le s) (1 : ℝ)] at hm
        filter_upwards [hYn2_eq s, hw_bdd s, h0, h1'] with ω heq hw h0ω h1ω
        refine ⟨heq, mul_nonneg (sq_nonneg _) h0ω, ?_⟩
        nlinarith [hw.1, hw.2, sq_nonneg (w s ω), h0ω, h1ω]
      filter_upwards [(ae_ball_iff (Finset.countable_toSet (Finset.range t))).mpr h1] with ω hω
      refine ⟨?_, Finset.sum_nonneg fun s hs ↦ (hω s hs).2.1, ?_⟩
      · simp only [Vn, V, Finset.sum_div]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [(hω s hs).1, mul_div_assoc]
      · calc
          Vn t ω ≤ ∑ _s ∈ Finset.range t, (1 : ℝ) := Finset.sum_le_sum fun s hs ↦ (hω s hs).2.2
          _ = (t : ℝ) := by simp
    let Bad : Set Ω := {ω | ¬ ∀ t : ℕ, Vn t ω = V t ω / b ^ 2 ∧ Vn t ω ∈ Set.Icc (0 : ℝ) (t : ℝ)}
    have hBad : μ Bad = 0 := by simpa [Bad, ae_iff] using hVn_good
    have hsub :
        {ω | ∃ t ≥ 1,
          (V t ω / b ^ 2 + 1) * cramerTransform (b * |S t ω| / (V t ω + b ^ 2)) ≥
            Real.log (1 / δ) + Real.log (4 * Real.exp 1 * (2 * (t : ℝ) + 1))} ⊆
        (⋃ t : ℕ, {ω | ENNReal.ofReal (1 / δ) ≤ M t ω}) ∪ Bad := by
      intro ω hω
      by_cases hbω : ω ∈ Bad
      · exact Or.inr hbω
      · left
        have hgood : ∀ t : ℕ, Vn t ω = V t ω / b ^ 2 ∧ Vn t ω ∈ Set.Icc (0 : ℝ) (t : ℝ) := by
          simpa [Bad] using hbω
        rcases hω with ⟨t, ht, hge⟩
        refine Set.mem_iUnion.mpr ⟨t, ?_⟩
        have hSn_eq : Sn t ω = S t ω / b := by
          simp only [Sn, S, Yn, Finset.sum_div, mul_div_assoc]
        have hSneg_eq : Sneg t ω = -(Sn t ω) := by
          simp only [Sneg, Sn, Yneg, mul_neg, Finset.sum_neg_distrib]
        have hVneg_eq : Vneg t ω = Vn t ω := by
          simp only [Vneg, Vn, hYneg2_eq]
        have hVn_eq : Vn t ω = V t ω / b ^ 2 := (hgood t).1
        have harg : b * |S t ω| / (V t ω + b ^ 2) = |Sn t ω| / (Vn t ω + 1) := by
          rw [hSn_eq, hVn_eq, abs_div, abs_of_pos hb]
          field_simp [hb.ne']
        have hM_lb : ENNReal.ofReal ((1 / (4 * Real.exp 1 * (2 * (t : ℝ) + 1))) *
            Real.exp ((Vn t ω + 1) * cramerTransform (|Sn t ω| / (Vn t ω + 1)))) ≤ M t ω := by
          have hhalf : ∀ x : ℝ, 0 ≤ x →
              ENNReal.ofReal ((1 / (4 * Real.exp 1 * (2 * (t : ℝ) + 1))) * x) =
              ENNReal.ofReal (1 / 2) *
                ENNReal.ofReal ((1 / (2 * Real.exp 1 * (2 * (t : ℝ) + 1))) * x) := by
            intro x _
            rw [← ENNReal.ofReal_mul (by norm_num)]
            congr 1
            field_simp [Real.exp_ne_zero, show (2 : ℝ) * (t : ℝ) + 1 ≠ 0 by positivity]
            ring
          rw [hhalf _ (Real.exp_nonneg _)]
          by_cases hpos : 0 ≤ Sn t ω
          · rw [abs_of_nonneg hpos]
            refine le_trans ?_ le_self_add
            gcongr
            exact exp_mixture_lower_bound hpos (hgood t).2.1 (hgood t).2.2
          · push Not at hpos
            have hneg0 : 0 ≤ Sneg t ω := by rw [hSneg_eq]; linarith
            rw [abs_of_neg hpos, ← hSneg_eq, ← hVneg_eq]
            refine le_trans ?_ le_add_self
            gcongr
            exact exp_mixture_lower_bound hneg0 (by rw [hVneg_eq]; exact (hgood t).2.1)
              (by rw [hVneg_eq]; exact (hgood t).2.2)
        change ENNReal.ofReal (1 / δ) ≤ M t ω
        refine le_trans ?_ hM_lb
        refine ENNReal.ofReal_le_ofReal ?_
        have hcpos : 0 < 4 * Real.exp 1 * (2 * (t : ℝ) + 1) := by positivity
        rw [harg, ← hVn_eq] at hge
        have hexp_ge : (1 / δ) * (4 * Real.exp 1 * (2 * (t : ℝ) + 1)) ≤
            Real.exp ((Vn t ω + 1) * cramerTransform (|Sn t ω| / (Vn t ω + 1))) := by
          rw [← Real.exp_log (div_pos one_pos hδ), ← Real.exp_log hcpos, ← Real.exp_add]
          exact Real.exp_le_exp.mpr hge
        calc
          1 / δ = (1 / (4 * Real.exp 1 * (2 * (t : ℝ) + 1))) *
              ((1 / δ) * (4 * Real.exp 1 * (2 * (t : ℝ) + 1))) := by
            field_simp [hcpos.ne']
          _ ≤ (1 / (4 * Real.exp 1 * (2 * (t : ℝ) + 1))) *
              Real.exp ((Vn t ω + 1) * cramerTransform (|Sn t ω| / (Vn t ω + 1))) :=
            mul_le_mul_of_nonneg_left hexp_ge (by positivity)
    have hville := ville_inequality hM_meas hM_super (ENNReal.ofReal (1 / δ))
    rw [hM_0] at hville
    have hprob : μ (⋃ t : ℕ, {ω | ENNReal.ofReal (1 / δ) ≤ M t ω}) ≤ ENNReal.ofReal δ := by
      have hpos : ENNReal.ofReal (1 / δ) ≠ 0 := (ENNReal.ofReal_pos.mpr (div_pos one_pos hδ)).ne'
      have hinv : (ENNReal.ofReal (1 / δ))⁻¹ = ENNReal.ofReal δ := by
        rw [one_div, ENNReal.ofReal_inv_of_pos hδ, inv_inv]
      calc
        μ (⋃ t : ℕ, {ω | ENNReal.ofReal (1 / δ) ≤ M t ω})
            = (ENNReal.ofReal (1 / δ))⁻¹ *
                (ENNReal.ofReal (1 / δ) *
                  μ (⋃ t : ℕ, {ω | ENNReal.ofReal (1 / δ) ≤ M t ω})) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hpos ENNReal.ofReal_ne_top, one_mul]
        _ ≤ (ENNReal.ofReal (1 / δ))⁻¹ * 1 := by gcongr
        _ = ENNReal.ofReal δ := by rw [mul_one, hinv]
    calc
      μ _ ≤ μ ((⋃ t : ℕ, {ω | ENNReal.ofReal (1 / δ) ≤ M t ω}) ∪ Bad) := measure_mono hsub
      _ ≤ μ (⋃ t : ℕ, {ω | ENNReal.ofReal (1 / δ) ≤ M t ω}) + μ Bad := measure_union_le _ _
      _ ≤ ENNReal.ofReal δ := by rw [hBad, add_zero]; exact hprob

/-- **Theorem E.1 (`th:bernstein`, weakened explicit form)** — with probability at least `1 - δ`,
`|S_t| ≤ √(2 V_t L_t) + 3 b L_t` simultaneously for all `t ≥ 1`, where
`L_t = log(4 e (2 t + 1) / δ)`. -/
theorem bernstein_martingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {w Y : ℕ → Ω → ℝ} {b : ℝ} (hb : 0 < b)
    (hw_meas : ∀ s, StronglyMeasurable[ℱ s] (w s))
    (hw_bdd : ∀ s, ∀ᵐ ω ∂μ, w s ω ∈ Set.Icc (0 : ℝ) 1)
    (hY_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (Y s))
    (hY_bdd : ∀ s, ∀ᵐ ω ∂μ, |Y s ω| ≤ b)
    (hY_mean : ∀ s, μ[Y s | ℱ s] =ᵐ[μ] 0)
    {δ : ℝ} (hδ : 0 < δ) :
    let S : ℕ → Ω → ℝ := fun t ω ↦ ∑ s ∈ Finset.range t, w s ω * Y s ω
    let V : ℕ → Ω → ℝ := fun t ω ↦
      ∑ s ∈ Finset.range t, (w s ω) ^ 2 * μ[fun ω' ↦ (Y s ω') ^ 2 | ℱ s] ω
    μ {ω | ∃ t ≥ 1,
      |S t ω| > Real.sqrt (2 * V t ω * Real.log (4 * Real.exp 1 * (2 * (t : ℝ) + 1) / δ)) +
        3 * b * Real.log (4 * Real.exp 1 * (2 * (t : ℝ) + 1) / δ)} ≤
      ENNReal.ofReal δ := by
  intro S V
  refine measure_le_ofReal_of_lt_one fun hδ1 ↦ ?_
  · have hV_nonneg : ∀ᵐ ω ∂μ, ∀ t : ℕ, 0 ≤ V t ω := by
      rw [ae_all_iff]
      intro t
      have h1 : ∀ s ∈ Finset.range t, ∀ᵐ ω ∂μ,
          0 ≤ (w s ω) ^ 2 * μ[fun ω' ↦ (Y s ω') ^ 2 | ℱ s] ω := by
        intro s _
        have h0 : (0 : Ω → ℝ) ≤ᵐ[μ] μ[fun ω' ↦ (Y s ω') ^ 2 | ℱ s] :=
          condExp_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        filter_upwards [h0] with ω h0ω
        exact mul_nonneg (sq_nonneg _) h0ω
      filter_upwards [(ae_ball_iff (Finset.countable_toSet (Finset.range t))).mpr h1] with ω hω
      exact Finset.sum_nonneg hω
    let BadV : Set Ω := {ω | ¬ ∀ t : ℕ, 0 ≤ V t ω}
    have hBadV : μ BadV = 0 := by simpa [BadV, ae_iff] using hV_nonneg
    have hsub :
        {ω | ∃ t ≥ 1,
          |S t ω| > Real.sqrt (2 * V t ω * Real.log (4 * Real.exp 1 * (2 * (t : ℝ) + 1) / δ)) +
            3 * b * Real.log (4 * Real.exp 1 * (2 * (t : ℝ) + 1) / δ)} ⊆
        {ω | ∃ t ≥ 1,
          (V t ω / b ^ 2 + 1) * cramerTransform (b * |S t ω| / (V t ω + b ^ 2)) ≥
            Real.log (1 / δ) + Real.log (4 * Real.exp 1 * (2 * (t : ℝ) + 1))} ∪ BadV := by
      intro ω hω
      by_cases hbω : ω ∈ BadV
      · exact Or.inr hbω
      · left
        have hV0 : ∀ t : ℕ, 0 ≤ V t ω := by simpa [BadV] using hbω
        rcases hω with ⟨t, ht, hgt⟩
        refine ⟨t, ht, ?_⟩
        let L : ℝ := Real.log (4 * Real.exp 1 * (2 * (t : ℝ) + 1) / δ)
        have hcpos : 0 < 4 * Real.exp 1 * (2 * (t : ℝ) + 1) := by positivity
        have hL_eq : L = Real.log (1 / δ) + Real.log (4 * Real.exp 1 * (2 * (t : ℝ) + 1)) := by
          dsimp [L]
          rw [show 4 * Real.exp 1 * (2 * (t : ℝ) + 1) / δ =
            (1 / δ) * (4 * Real.exp 1 * (2 * (t : ℝ) + 1)) by ring,
            Real.log_mul (div_pos one_pos hδ).ne' hcpos.ne']
        rw [← hL_eq]
        have hL_ge : 1 ≤ L := by
          dsimp [L]
          rw [Real.le_log_iff_exp_le (by positivity)]
          have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
          rw [le_div_iff₀ hδ]
          nlinarith [Real.exp_pos 1]
        let a : ℝ := V t ω / b ^ 2 + 1
        have ha_pos : 0 < a := by dsimp [a]; have := hV0 t; positivity
        let x : ℝ := Real.sqrt (2 * L / a)
        have hx0 : 0 ≤ x := Real.sqrt_nonneg _
        have hx_bound : b * a * (x + x ^ 2 / 6) ≤
            Real.sqrt (2 * V t ω * L) + 3 * b * L := by
          have hax : b * a * x = Real.sqrt (2 * (V t ω + b ^ 2) * L) := by
            have h1 : b * a * x = Real.sqrt ((b * a) ^ 2 * (2 * L / a)) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
            rw [h1]
            congr 1
            dsimp [a]
            field_simp [hb.ne', ha_pos.ne']
          have hax2 : b * a * (x ^ 2 / 6) = b * L / 3 := by
            dsimp [x]
            rw [Real.sq_sqrt (by positivity)]
            field_simp [ha_pos.ne']; ring
          have hsqrt_add : Real.sqrt (2 * (V t ω + b ^ 2) * L) ≤
              Real.sqrt (2 * V t ω * L) + Real.sqrt (2 * b ^ 2 * L) := by
            have hL0 : 0 ≤ L := by linarith
            have hV := hV0 t
            have hsq : 2 * (V t ω + b ^ 2) * L ≤
                (Real.sqrt (2 * V t ω * L) + Real.sqrt (2 * b ^ 2 * L)) ^ 2 := by
              rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
              have : 0 ≤ 2 * Real.sqrt (2 * V t ω * L) * Real.sqrt (2 * b ^ 2 * L) := by positivity
              linarith
            exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
          have hsqrt_b : Real.sqrt (2 * b ^ 2 * L) ≤ 2 * b * L := by
            have hsq : 2 * b ^ 2 * L ≤ (2 * b * L) ^ 2 := by nlinarith
            exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
          rw [mul_add, hax, hax2]
          have hbL : 0 ≤ b * L := mul_nonneg hb.le (by linarith)
          linarith
        have hu_gt : x + x ^ 2 / 6 < b * |S t ω| / (V t ω + b ^ 2) := by
          have hba : b * a = (V t ω + b ^ 2) / b := by
            dsimp [a]; field_simp [hb.ne']
          have h1 : b * a * (x + x ^ 2 / 6) < |S t ω| := lt_of_le_of_lt hx_bound hgt
          rw [hba, div_mul_eq_mul_div, div_lt_iff₀ hb] at h1
          have hden : 0 < V t ω + b ^ 2 := by have := hV0 t; positivity
          rw [lt_div_iff₀ hden]
          linarith
        have hch := cramerTransform_strictMonoOn
          (show 0 ≤ x + x ^ 2 / 6 by positivity)
          (show 0 ≤ b * |S t ω| / (V t ω + b ^ 2) by have := hV0 t; positivity) hu_gt
        have hge2 := cramerTransform_add_sq_div_six_ge hx0
        have hax2 : a * (x ^ 2 / 2) = L := by
          dsimp [x]
          rw [Real.sq_sqrt (by positivity)]
          field_simp [ha_pos.ne']
        have hfin := mul_le_mul_of_nonneg_left (hge2.trans hch.le) ha_pos.le
        rw [hax2] at hfin
        exact hfin
    calc
      μ _ ≤ μ ({ω | ∃ t ≥ 1,
            (V t ω / b ^ 2 + 1) * cramerTransform (b * |S t ω| / (V t ω + b ^ 2)) ≥
              Real.log (1 / δ) + Real.log (4 * Real.exp 1 * (2 * (t : ℝ) + 1))} ∪ BadV) :=
        measure_mono hsub
      _ ≤ _ + μ BadV := measure_union_le _ _
      _ ≤ ENNReal.ofReal δ := by
        rw [hBadV, add_zero]
        exact bernstein_martingale_cramer hb hw_meas hw_bdd hY_meas hY_bdd hY_mean hδ

/-- **Corollary E.1 (`cor:bernoulli-deviation`)** — anytime deviation inequality for adapted
Bernoulli random variables `X_t ∈ {0, 1}` with predictable means `P_t = E[X_t | ℱ_t]`. -/
theorem bernoulli_deviation_inequality {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (X s))
    (hX_bern : ∀ s, ∀ᵐ ω ∂μ, X s ω = 0 ∨ X s ω = 1)
    {δ : ℝ} (hδ : 0 < δ) :
    let P : ℕ → Ω → ℝ := fun s ↦ μ[X s | ℱ s]
    μ {ω | ∃ n ≥ 1,
      |∑ s ∈ Finset.range n, (X s ω - P s ω)| >
        (1 / 8) * (∑ s ∈ Finset.range n, P s ω) +
          11 * Real.log (4 * Real.exp 1 * (2 * (n : ℝ) + 1) / δ)} ≤
      ENNReal.ofReal δ := by
  intro P
  refine measure_le_ofReal_of_lt_one fun hδ1 ↦ ?_
  · let w : ℕ → Ω → ℝ := fun _ _ ↦ 1
    let Y : ℕ → Ω → ℝ := fun s ω ↦ X s ω - P s ω
    have hX_Icc : ∀ s, ∀ᵐ ω ∂μ, X s ω ∈ Set.Icc (0 : ℝ) 1 := by
      intro s; filter_upwards [hX_bern s] with ω h
      rcases h with h0 | h1
      · simp [h0]
      · simp [h1]
    have hX_int : ∀ s, Integrable (X s) μ := by
      intro s
      refine Integrable.of_bound ((hX_meas s).mono (ℱ.le (s + 1))).aestronglyMeasurable 1 ?_
      filter_upwards [hX_Icc s] with ω h
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2
    have hP_Icc : ∀ s, ∀ᵐ ω ∂μ, P s ω ∈ Set.Icc (0 : ℝ) 1 := by
      intro s
      have h0 : (0 : Ω → ℝ) ≤ᵐ[μ] P s :=
        condExp_nonneg ((hX_Icc s).mono fun _ h ↦ h.1)
      have h1 : P s ≤ᵐ[μ] (fun _ ↦ (1 : ℝ)) := by
        have hm := condExp_mono (m := ℱ s) (hX_int s) (integrable_const (1 : ℝ))
          ((hX_Icc s).mono fun _ h ↦ h.2)
        rwa [condExp_const (ℱ.le s) (1 : ℝ)] at hm
      filter_upwards [h0, h1] with ω h0ω h1ω; exact ⟨h0ω, h1ω⟩
    have hY_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (Y s) :=
      fun s ↦ (hX_meas s).sub (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ s)))
    have hY_bdd : ∀ s, ∀ᵐ ω ∂μ, |Y s ω| ≤ 1 := by
      intro s
      filter_upwards [hX_Icc s, hP_Icc s] with ω hX hP
      dsimp [Y]; rw [abs_le]; constructor <;> linarith [hX.1, hX.2, hP.1, hP.2]
    have hY_mean : ∀ s, μ[Y s | ℱ s] =ᵐ[μ] 0 := by
      intro s
      have hYeq : Y s = X s - P s := rfl
      rw [hYeq]
      have hsub := condExp_sub (hX_int s)
        (integrable_condExp (m := ℱ s) (μ := μ) (f := X s)) (ℱ s)
      have hid : μ[P s | ℱ s] = P s := condExp_of_stronglyMeasurable (ℱ.le s)
        stronglyMeasurable_condExp integrable_condExp
      filter_upwards [hsub] with ω hω
      simpa [P, hid] using hω
    have hV_le_P : ∀ᵐ ω ∂μ, ∀ n : ℕ,
        0 ≤ (∑ s ∈ Finset.range n, (w s ω) ^ 2 * μ[fun ω' ↦ (Y s ω') ^ 2 | ℱ s] ω) ∧
        (∑ s ∈ Finset.range n, (w s ω) ^ 2 * μ[fun ω' ↦ (Y s ω') ^ 2 | ℱ s] ω) ≤
          ∑ s ∈ Finset.range n, P s ω := by
      rw [ae_all_iff]
      intro n
      have h1 : ∀ s ∈ Finset.range n, ∀ᵐ ω ∂μ,
          0 ≤ μ[fun ω' ↦ (Y s ω') ^ 2 | ℱ s] ω ∧ μ[fun ω' ↦ (Y s ω') ^ 2 | ℱ s] ω ≤ P s ω := by
        intro s _
        have h0 : (0 : Ω → ℝ) ≤ᵐ[μ] μ[fun ω' ↦ (Y s ω') ^ 2 | ℱ s] :=
          condExp_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        have hsq_le : (fun ω' ↦ (Y s ω') ^ 2) ≤ᵐ[μ]
            fun ω' ↦ X s ω' - 2 * P s ω' * X s ω' + (P s ω') ^ 2 := by
          filter_upwards [hX_bern s] with ω h
          have hX2 : (X s ω) ^ 2 = X s ω := by
            rcases h with h0 | h1
            · simp [h0]
            · simp [h1]
          dsimp [Y]; nlinarith
        have hPX_int : Integrable (fun ω' ↦ P s ω' * X s ω') μ := by
          refine Integrable.of_bound
            ((stronglyMeasurable_condExp.mono (ℱ.le s)).mul
              ((hX_meas s).mono (ℱ.le (s + 1)))).aestronglyMeasurable 1 ?_
          filter_upwards [hP_Icc s, hX_Icc s] with ω hP hX
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hP.1 hX.1)]
          nlinarith [hP.1, hP.2, hX.1, hX.2]
        have hP2_int : Integrable (fun ω' ↦ (P s ω') ^ 2) μ := by
          refine Integrable.of_bound
            ((stronglyMeasurable_condExp.mono (ℱ.le s)).pow 2).aestronglyMeasurable 1 ?_
          filter_upwards [hP_Icc s] with ω hP
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith [hP.1, hP.2]
        have hY2_int : Integrable (fun ω' ↦ (Y s ω') ^ 2) μ := by
          refine Integrable.of_bound
            (((hY_meas s).mono (ℱ.le (s + 1))).pow 2).aestronglyMeasurable 1 ?_
          filter_upwards [hY_bdd s] with ω h
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith [abs_le.mp h]
        have h2PX_int : Integrable (fun ω' ↦ 2 * P s ω' * X s ω') μ := by
          simpa [mul_assoc] using hPX_int.const_mul 2
        have hmono := condExp_mono (m := ℱ s) hY2_int (((hX_int s).sub h2PX_int).add hP2_int) hsq_le
        have hc1 := condExp_add ((hX_int s).sub h2PX_int) hP2_int (ℱ s)
        have hc2 := condExp_sub (hX_int s) h2PX_int (ℱ s)
        have hc3 : μ[fun ω' ↦ 2 * P s ω' * X s ω' | ℱ s] =ᵐ[μ] fun ω ↦ 2 * (P s ω) ^ 2 := by
          have ha : (fun ω' ↦ 2 * P s ω' * X s ω') = (fun ω' ↦ 2 * P s ω') * X s := rfl
          rw [ha]
          have hb := condExp_mul_of_stronglyMeasurable_left (m := ℱ s) (μ := μ)
            (stronglyMeasurable_condExp.const_mul 2) h2PX_int (hX_int s)
          filter_upwards [hb] with ω hω
          rw [hω]; dsimp [P]; ring
        have hc4 : μ[fun ω' ↦ (P s ω') ^ 2 | ℱ s] = fun ω' ↦ (P s ω') ^ 2 :=
          condExp_of_stronglyMeasurable (ℱ.le s) (stronglyMeasurable_condExp.pow 2) hP2_int
        filter_upwards [h0, hmono, hc1, hc2, hc3] with ω h0ω hm h1 h2 h3
        refine ⟨h0ω, ?_⟩
        have heq : μ[(X s - fun ω' ↦ 2 * P s ω' * X s ω') + fun ω' ↦ (P s ω') ^ 2 | ℱ s] ω =
            P s ω - (P s ω) ^ 2 := by
          rw [h1, Pi.add_apply, h2, Pi.sub_apply, h3, congrFun hc4 ω]; dsimp [P]; ring
        nlinarith [sq_nonneg (P s ω)]
      filter_upwards [(ae_ball_iff (Finset.countable_toSet (Finset.range n))).mpr h1] with ω hω
      refine ⟨Finset.sum_nonneg fun s hs ↦ by simpa [w] using (hω s hs).1,
        Finset.sum_le_sum fun s hs ↦ by simpa [w] using (hω s hs).2⟩
    let BadP : Set Ω := {ω | ¬ ∀ n : ℕ,
      0 ≤ (∑ s ∈ Finset.range n, (w s ω) ^ 2 * μ[fun ω' ↦ (Y s ω') ^ 2 | ℱ s] ω) ∧
      (∑ s ∈ Finset.range n, (w s ω) ^ 2 * μ[fun ω' ↦ (Y s ω') ^ 2 | ℱ s] ω) ≤
        ∑ s ∈ Finset.range n, P s ω}
    have hBadP : μ BadP = 0 := by simpa [BadP, ae_iff] using hV_le_P
    have hsub :
        {ω | ∃ n ≥ 1,
          |∑ s ∈ Finset.range n, (X s ω - P s ω)| >
            (1 / 8) * (∑ s ∈ Finset.range n, P s ω) +
              11 * Real.log (4 * Real.exp 1 * (2 * (n : ℝ) + 1) / δ)} ⊆
        {ω | ∃ t ≥ 1,
          |∑ s ∈ Finset.range t, w s ω * Y s ω| >
            Real.sqrt (2 * (∑ s ∈ Finset.range t, (w s ω) ^ 2 * μ[fun ω' ↦ (Y s ω') ^ 2 | ℱ s] ω) *
              Real.log (4 * Real.exp 1 * (2 * (t : ℝ) + 1) / δ)) +
            3 * 1 * Real.log (4 * Real.exp 1 * (2 * (t : ℝ) + 1) / δ)} ∪ BadP := by
      intro ω hω
      by_cases hbω : ω ∈ BadP
      · exact Or.inr hbω
      · left
        have hVP : ∀ n : ℕ,
            0 ≤ (∑ s ∈ Finset.range n, (w s ω) ^ 2 * μ[fun ω' ↦ (Y s ω') ^ 2 | ℱ s] ω) ∧
            (∑ s ∈ Finset.range n, (w s ω) ^ 2 * μ[fun ω' ↦ (Y s ω') ^ 2 | ℱ s] ω) ≤
              ∑ s ∈ Finset.range n, P s ω := by simpa [BadP] using hbω
        rcases hω with ⟨n, hn, hgt⟩
        refine ⟨n, hn, ?_⟩
        let L : ℝ := Real.log (4 * Real.exp 1 * (2 * (n : ℝ) + 1) / δ)
        let Vn : ℝ := ∑ s ∈ Finset.range n, (w s ω) ^ 2 * μ[fun ω' ↦ (Y s ω') ^ 2 | ℱ s] ω
        let Pn : ℝ := ∑ s ∈ Finset.range n, P s ω
        have hL0 : 0 ≤ L := by
          dsimp [L]
          refine Real.log_nonneg ?_
          rw [one_le_div hδ]
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          nlinarith [Real.exp_pos 1, Real.add_one_le_exp (1 : ℝ)]
        have hVn0 : 0 ≤ Vn := (hVP n).1
        have hsqrt_le : Real.sqrt (2 * Vn * L) ≤ (1 / 8) * Pn + 8 * L := by
          have hsq : 2 * Vn * L ≤ ((1 / 8) * Vn + 8 * L) ^ 2 := by
            nlinarith [sq_nonneg ((1 / 8) * Vn - 8 * L)]
          have h2 : Real.sqrt (2 * Vn * L) ≤ (1 / 8) * Vn + 8 * L :=
            (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
          linarith [(hVP n).2]
        have hS_eq : (∑ s ∈ Finset.range n, w s ω * Y s ω) =
            ∑ s ∈ Finset.range n, (X s ω - P s ω) := by
          simp [w, Y]
        rw [hS_eq]
        dsimp only [L, Vn, Pn] at hsqrt_le
        linarith
    calc
      μ _ ≤ μ ({ω | ∃ t ≥ 1,
            |∑ s ∈ Finset.range t, w s ω * Y s ω| >
              Real.sqrt (2 * (∑ s ∈ Finset.range t,
                  (w s ω) ^ 2 * μ[fun ω' ↦ (Y s ω') ^ 2 | ℱ s] ω) *
                Real.log (4 * Real.exp 1 * (2 * (t : ℝ) + 1) / δ)) +
              3 * 1 * Real.log (4 * Real.exp 1 * (2 * (t : ℝ) + 1) / δ)} ∪ BadP) :=
        measure_mono hsub
      _ ≤ _ + μ BadP := measure_union_le _ _
      _ ≤ ENNReal.ofReal δ := by
        rw [hBadP, add_zero]
        exact bernstein_martingale one_pos (fun _ ↦ stronglyMeasurable_const)
          (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ ⟨zero_le_one, le_rfl⟩)
          hY_meas hY_bdd hY_mean hδ

end AnytimeBernstein

end Papers.arxiv_2410_22908
