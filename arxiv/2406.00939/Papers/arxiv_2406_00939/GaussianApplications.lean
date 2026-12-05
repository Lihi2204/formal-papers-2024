module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinchun Yu, Shuangqing Wei, Xiao-Ping
   Zhang, "Bounds on f-Divergences between Distributions within Generalized
   Quasi-$\varepsilon$-Neighborhood", arXiv:2406.00939 (v1), https://arxiv.org/abs/2406.00939.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00939.NeighborhoodBounds
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.Probability.GaussianTail.MillsRatio

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Section IV.A: Local Gaussian Family Applications

Formalization of Section IV.A (and shared Taylor/reverse-Pinsker helpers) of Yu–Wei–Zhang
(`arXiv:2406.00939v1`), built on `Papers/arxiv-2406.00939/NeighborhoodBounds.lean` and verified
under standard Lean axioms:

* **Shared Taylor & $\chi^2$ reverse-Pinsker helpers**: `taylor_cubic_bound_on_Icc` and
  `theorem_one_chiSq_of_isInGenQuasiEps`.
* **Section IV.A (Local Gaussian family)**: `rnDeriv_gaussianReal_ae`,
  `toReal_rnDeriv_gaussianReal_ae`, `probTvDist_gaussianReal_eq`, `probTvDist_gaussianReal_lt`,
  `tendsto_probTvDist_gaussianReal_div`, `chiSqDiv_gaussianReal_ne_top`,
  `chiSqDivReal_gaussianReal_eq`, `fDiv_gaussianReal_ne_top`, `tendsto_fDiv_gaussianReal_taylor`,
  `exp_half_sub_one_le_exp_sub`, `exp_sub_lt_exp_half_sub_one`, `exp_sub_le_exp_mul`,
  `Ioi_max_subset_exp_gt`, `Iio_subset_exp_lt`, `gaussianReal_tail_millsRatio_bounds`,
  `exists_isInGenQuasiEps_gaussianReal`, and `gaussianReal_chiSq_le_reverse_pinsker`.

## Source correspondence

* `arXiv:2406.00939`
  `Bounds_on_f-Divergences_between_Distributions_within_Generalized_Quasi--Neighborhood.tex`
  (compiled lines 1325–1380): Section IV.A.

## Discrepancies and repairs

* Line 1330: `TV(P_t, P_0) = |t| / √(2π)` holds only asymptotically (`ratio → 1`); for `t ≠ 0`,
  `probTvDist (gaussianReal t 1) (gaussianReal 0 1) = 1 - 2 * gaussianQ (|t| / 2) < |t| / √(2π)`.
* Line 1334: requires dominated-growth / integrability control on `g` for `fDiv ≠ ⊤` and `o(t^2)`.
* Line 1349: `exp(t * x / 2) - 1 ≤ exp(t * x - t ^ 2 / 2) - 1` holds on `x ≥ t`, reversing on
  `x < t` for `t > 0`.
* Line 1378: the reverse-Pinsker lower bound carries `deltaCoeff` in the denominator.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2406_00939

/-! ### Shared Algebraic & Generator Helpers -/

private lemma abs_pow_four (x : ℝ) : |x| ^ 4 = x ^ 4 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]

private lemma pow_four_le_exp_abs (x : ℝ) : x ^ 4 ≤ 24 * Real.exp |x| := by
  have h4 := Real.sum_le_exp_of_nonneg (abs_nonneg x) 5
  have hterm := Finset.single_le_sum (f := fun i ↦ |x| ^ i / (i.factorial : ℝ))
    (fun _ _ ↦ by positivity) (by simp : 4 ∈ Finset.range 5)
  norm_num [Nat.factorial] at hterm
  linarith [hterm.trans h4, abs_pow_four x]

/-- Uniform cubic Lagrange Taylor remainder bound on `[a, b] ⊆ (0, ∞)` around `1` for any `C³`
function `g` on `(0, ∞)`. -/
theorem taylor_cubic_bound_on_Icc {g : ℝ → ℝ} (hg : ContDiffOn ℝ 3 g (Set.Ioi 0))
    {a b : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hb1 : 1 ≤ b) :
    ∃ K ≥ 0, ∀ u ∈ Set.Icc a b,
      |g u - g 1 - deriv g 1 * (u - 1) - (1 / 2) * iteratedDeriv 2 g 1 * (u - 1) ^ 2| ≤
        (1 / 6) * K * |u - 1| ^ 3 := by
  have hsub : Set.Icc a b ⊆ Set.Ioi 0 := fun _ hu ↦ ha0.trans_le hu.1
  have hcont3 : ContinuousOn (iteratedDeriv 3 g) (Set.Icc a b) :=
    ((hg.continuousOn_iteratedDerivWithin le_rfl isOpen_Ioi.uniqueDiffOn).mono hsub).congr
      fun u hu ↦ (iteratedDerivWithin_of_isOpen isOpen_Ioi (hsub hu)).symm
  obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image hcont3.abs
  refine ⟨max K 0, le_max_right K 0, fun u hu ↦ ?_⟩
  rcases eq_or_ne u 1 with rfl | hu1
  · simp
  · obtain ⟨θ, hθ_mem, hrem⟩ := taylor_lagrange_order_three hg (by simp)
      (ordConnected_Ioi.uIcc_subset zero_lt_one (hsub hu)) hu1.symm
    have hθ_Icc : θ ∈ Set.Icc a b :=
      (convex_Icc a b).ordConnected.uIcc_subset ⟨ha1, hb1⟩ hu (Set.uIoo_subset_uIcc_self hθ_mem)
    have hθ_abs : |iteratedDeriv 3 g θ| ≤ max K 0 := (hK ⟨θ, hθ_Icc, rfl⟩).trans (le_max_left K 0)
    have hreq : g u - g 1 - deriv g 1 * (u - 1) - (1 / 2) * iteratedDeriv 2 g 1 * (u - 1) ^ 2 =
        (1 / 6) * iteratedDeriv 3 g θ * (u - 1) ^ 3 := by
      rw [hrem, show deriv (deriv g) 1 = iteratedDeriv 2 g 1 by
        rw [iteratedDeriv_succ, iteratedDeriv_one]]
      ring
    rw [hreq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6), abs_pow]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ_abs (by positivity))
      (pow_nonneg (abs_nonneg _) 3)

/-- Reverse Pinsker upper bounds on `√(χ²(P₁ ‖ P₀) / δ_ε)` and `√(χ²(P₁ ‖ P₀))` in terms of
`probTvDist P₁ P₀` over any generalized quasi-`ε_{(M,m)}`-neighborhood. -/
theorem theorem_one_chiSq_of_isInGenQuasiEps {Ω : Type*} [MeasurableSpace Ω]
    {ε m M cTilde : ℝ} {P₁ P₀ : Measure Ω} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀]
    {S : Set Ω} (hnb : IsInGenQuasiEps ε m M cTilde P₁ P₀ S) :
    Real.sqrt (chiSqDivReal P₁ P₀ / deltaCoeff ε P₁ P₀) ≤
        2 * max m M * ProbabilityTheory.probTvDist P₁ P₀ /
          ((1 - cTilde) * deltaCoeff ε P₁ P₀) ∧
      Real.sqrt (chiSqDivReal P₁ P₀) ≤
        2 * max m M * ProbabilityTheory.probTvDist P₁ P₀ /
          ((1 - cTilde) * Real.sqrt (deltaCoeff ε P₁ P₀)) := by
  have ht_pos : 0 < 1 - cTilde := sub_pos.mpr hnb.cTilde_lt_one
  have hΔ_pos : 0 < deltaCoeff ε P₁ P₀ := hnb.deltaCoeff_pos
  have hγ_pos : 0 < max m M := lt_of_lt_of_le hnb.pos_m (le_max_left m M)
  have h12 : Real.sqrt (chiSqDivReal P₁ P₀ / deltaCoeff ε P₁ P₀) ≤
      2 * max m M * ProbabilityTheory.probTvDist P₁ P₀ /
        ((1 - cTilde) * deltaCoeff ε P₁ P₀) := by
    by_cases hmε : 0 < 1 - m * ε
    · let g : ℝ → ℝ := fun u ↦ u ^ 2 - 1
      have hg_cvx : ConvexOn ℝ (Set.Ioi 0) g := ⟨convex_Ioi 0, fun x _ y _ a b ha hb hab ↦ by
        have hcv := (Even.convexOn_pow ⟨1, rfl⟩ : ConvexOn ℝ Set.univ (fun z : ℝ ↦ z ^ 2)).2
          (mem_univ x) (mem_univ y) ha hb hab
        simp only [smul_eq_mul] at hcv ⊢; linarith⟩
      have hg : IsD2Generator g :=
        ⟨hg_cvx, by norm_num [g], (by fun_prop : ContDiff ℝ 3 g).contDiffOn⟩
      have hd1 : deriv g = fun u : ℝ ↦ 2 * u := funext fun u ↦ by
        simp [g, ((hasDerivAt_pow 2 u).sub_const 1).deriv]
      have hd2_fn : deriv (deriv g) = fun _ : ℝ ↦ 2 := funext fun u ↦ by rw [hd1]; simp
      have hd2 : iteratedDeriv 2 g 1 = 2 := by rw [iteratedDeriv_succ, iteratedDeriv_one, hd2_fn]
      have hd3 : ∀ θ : ℝ, iteratedDeriv 3 g θ = 0 := fun θ ↦ by
        rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd2_fn]; simp
      have htail : tailTaylorRemainder g ε P₁ P₀ S ≤ 0 * deltaCoeff ε P₁ P₀ := by
        rw [tailTaylorRemainder_def, zero_mul]
        have h0 : ∀ x : Ω, (2 / ε ^ 2) * (g (P₁.rnDeriv P₀ x).toReal - g 1 -
            deriv g 1 * ((P₁.rnDeriv P₀ x).toReal - 1) -
            (1 / 2) * deriv (deriv g) 1 * ((P₁.rnDeriv P₀ x).toReal - 1) ^ 2) = 0 := fun x ↦ by
          rw [hd2_fn, hd1]; dsimp only [g]; ring
        simp_rw [h0, integral_zero, le_rfl]
      have hγ : gammaSup g ε m M = 0 :=
        (gammaSup_gammaInf_eq_zero_of_thirdDeriv_eq_zero hnb.pos_eps hnb.pos_m hnb.pos_M
          fun θ _ ↦ hd3 θ).1
      have h0 : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
        ((by fun_prop : Continuous g).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      have hfin : InformationTheory.fDiv g P₁ P₀ ≠ ⊤ := by
        rw [fDiv_eq_lintegral_ofReal_sub_deriv hg hnb.ac (Or.inl h0)]
        have heq : (fun x : Ω ↦ ENNReal.ofReal
            (g (P₁.rnDeriv P₀ x).toReal - deriv g 1 * ((P₁.rnDeriv P₀ x).toReal - 1))) =
            fun x ↦ ENNReal.ofReal (((P₁.rnDeriv P₀ x).toReal - 1) ^ 2) := by
          ext x; rw [hd1]; dsimp only [g]; congr 1; ring
        rw [heq, ← InformationTheory.chiSqDiv_of_ac hnb.ac]; exact hnb.chiSq_ne_top
      obtain ⟨h1, h2, _⟩ := theorem_one_reverse_pinsker hg (by linarith) hnb hmε htail
        (c := 0) (by rw [hγ]; simp) hfin (Or.inl h0)
      have hG : GUpperBound g 0 0 = 2 := by simp [GUpperBound_zero, hd2]
      rw [← chiSqDivReal_eq_toReal_fDiv_sq_sub_one P₁ P₀, hG] at h1
      rw [show 2 * chiSqDivReal P₁ P₀ / (deltaCoeff ε P₁ P₀ * 2) =
        chiSqDivReal P₁ P₀ / deltaCoeff ε P₁ P₀ by ring] at h1
      exact h1.trans h2
    · have hle := mul_le_mul_of_nonneg_right (lower_probTvDist_genQuasiEps hnb)
        (by positivity : 0 ≤ 2 * max m M)
      rw [div_mul_cancel₀ _ (by positivity)] at hle
      have hsq : Real.sqrt (chiSqDivReal P₁ P₀ / deltaCoeff ε P₁ P₀) = ε := by
        rw [← eps_sq_mul_deltaCoeff_eq_chiSqDivReal hnb.pos_eps.ne' hnb.chiSq_ne_top,
          mul_div_cancel_right₀ _ hΔ_pos.ne', Real.sqrt_sq hnb.pos_eps.le]
      exact hsq.le.trans ((le_div_iff₀ (mul_pos ht_pos hΔ_pos)).mpr (by linarith only [hle]))
  have hsqrt_Δ : 0 < Real.sqrt (deltaCoeff ε P₁ P₀) := Real.sqrt_pos.mpr hΔ_pos
  have hmid := (mul_le_mul_of_nonneg_right h12 hsqrt_Δ.le).trans_eq (by
    have hden : (1 - cTilde) * deltaCoeff ε P₁ P₀ =
        (1 - cTilde) * Real.sqrt (deltaCoeff ε P₁ P₀) * Real.sqrt (deltaCoeff ε P₁ P₀) := by
      rw [mul_assoc, Real.mul_self_sqrt hΔ_pos.le]
    rw [div_mul_eq_mul_div, hden, mul_div_mul_right _ _ hsqrt_Δ.ne'])
  rw [Real.sqrt_div (chiSqDivReal_nonneg P₁ P₀), div_mul_cancel₀ _ hsqrt_Δ.ne'] at hmid
  exact ⟨h12, hmid⟩

/-! ### Section IV.A: Local Gaussian Family -/

section LocalGaussianFamily

private lemma gaussianPDFReal_shift_ratio (t x : ℝ) :
    gaussianPDFReal t 1 x / gaussianPDFReal 0 1 x = Real.exp (t * x - t ^ 2 / 2) := by
  have hden : (Real.sqrt (2 * π))⁻¹ ≠ 0 := by positivity
  rw [gaussianPDFReal_def, gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [mul_div_mul_left _ _ hden, ← Real.exp_sub]; congr 1; ring

/-- Exact Radon–Nikodym derivative of `gaussianReal t 1` with respect to `gaussianReal 0 1`. -/
theorem rnDeriv_gaussianReal_ae (t : ℝ) :
    (gaussianReal t 1).rnDeriv (gaussianReal 0 1) =ᵐ[gaussianReal 0 1]
      fun x ↦ ENNReal.ofReal (Real.exp (t * x - t ^ 2 / 2)) := by
  have hac_t := gaussianReal_absolutelyContinuous t one_ne_zero
  have hac_0 := gaussianReal_absolutelyContinuous 0 one_ne_zero
  filter_upwards [Measure.rnDeriv_eq_div hac_t hac_0, hac_0.ae_le (rnDeriv_gaussianReal t 1),
    hac_0.ae_le (rnDeriv_gaussianReal 0 1)] with x hx ht h0
  simp only [hx, ht, h0, gaussianPDF_def]
  rw [← ENNReal.ofReal_div_of_pos (gaussianPDFReal_pos 0 1 x one_ne_zero),
    gaussianPDFReal_shift_ratio]

/-- Real-valued Radon–Nikodym derivative of `gaussianReal t 1` with respect to `gaussianReal 0 1`
`gaussianReal 0 1`-almost everywhere. -/
theorem toReal_rnDeriv_gaussianReal_ae (t : ℝ) :
    ∀ᵐ x ∂gaussianReal 0 1,
      ((gaussianReal t 1).rnDeriv (gaussianReal 0 1) x).toReal = Real.exp (t * x - t ^ 2 / 2) := by
  filter_upwards [rnDeriv_gaussianReal_ae t] with x hx
  rw [hx, ENNReal.toReal_ofReal (Real.exp_pos _).le]

private lemma ae_pos_rnDeriv_gaussianReal (t : ℝ) :
    ∀ᵐ x ∂gaussianReal 0 1, 0 < ((gaussianReal t 1).rnDeriv (gaussianReal 0 1) x).toReal := by
  filter_upwards [toReal_rnDeriv_gaussianReal_ae t] with x hx
  rw [hx]; exact Real.exp_pos _

private lemma probTvDist_eq_setIntegral_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {P₁ P₀ : Measure Ω} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀] (hPQ : P₁ ≪ P₀) :
    ProbabilityTheory.probTvDist P₁ P₀ =
      ∫ x in {x | (P₁.rnDeriv P₀ x).toReal < 1}, (1 - (P₁.rnDeriv P₀ x).toReal) ∂P₀ := by
  have hint : Integrable (fun x ↦ 1 - (P₁.rnDeriv P₀ x).toReal) P₀ :=
    (integrable_const 1).sub Measure.integrable_toReal_rnDeriv
  have hmeas : MeasurableSet {x : Ω | (P₁.rnDeriv P₀ x).toReal < 1} :=
    measurableSet_lt (P₁.measurable_rnDeriv P₀).ennreal_toReal measurable_const
  have hzero : ∫ x, (1 - (P₁.rnDeriv P₀ x).toReal) ∂P₀ = 0 := by
    rw [integral_sub (integrable_const 1) Measure.integrable_toReal_rnDeriv, integral_const,
      probReal_univ, smul_eq_mul, mul_one,
      (Measure.integral_toReal_rnDeriv hPQ).trans probReal_univ, sub_self]
  have hsplit : (fun x : Ω ↦ |(P₁.rnDeriv P₀ x).toReal - 1| + (1 - (P₁.rnDeriv P₀ x).toReal)) =
      {x : Ω | (P₁.rnDeriv P₀ x).toReal < 1}.indicator
        (fun x ↦ 2 * (1 - (P₁.rnDeriv P₀ x).toReal)) := by
    ext x; by_cases hx : (P₁.rnDeriv P₀ x).toReal < 1
    · rw [Set.indicator_of_mem hx, abs_of_neg (sub_neg.mpr hx)]; ring
    · rw [Set.indicator_of_notMem hx, abs_of_nonneg (sub_nonneg.mpr (not_lt.mp hx))]; ring
  have h2 : ∫ x, |(P₁.rnDeriv P₀ x).toReal - 1| ∂P₀ =
      2 * ∫ x in {x | (P₁.rnDeriv P₀ x).toReal < 1}, (1 - (P₁.rnDeriv P₀ x).toReal) ∂P₀ := by
    rw [← add_zero (∫ x, _ ∂P₀), ← hzero,
      ← integral_add (f := fun x ↦ |(P₁.rnDeriv P₀ x).toReal - 1|)
        (g := fun x ↦ 1 - (P₁.rnDeriv P₀ x).toReal)
        (Measure.integrable_toReal_rnDeriv.sub (integrable_const 1)).abs hint,
      hsplit, integral_indicator hmeas, ← integral_const_mul]
  rw [ProbabilityTheory.probTvDist_def, MeasureTheory.tvDist_eq_integral_abs_rnDeriv_of_ac hPQ,
    integral_congr_ae (ae_of_all _ fun _ ↦ abs_sub_comm _ _), h2]; ring

private lemma gaussianReal_real_Iio_eq_cdf (t a : ℝ) :
    (gaussianReal t 1).real (Set.Iio a) = cdf (gaussianReal t 1) a := by
  let _ := nullSingletonClass_gaussianReal (μ := t) one_ne_zero
  rw [cdf_eq_real]
  refine le_antisymm (measureReal_mono Set.Iio_subset_Iic_self) ?_
  have hsub : Set.Iic a ⊆ Set.Iio a ∪ {a} := fun x hx ↦ lt_or_eq_of_le hx
  have hunion := measureReal_union_le (μ := gaussianReal t 1) (Set.Iio a) {a}
  have hsing : (gaussianReal t 1).real {a} = 0 := by simp [measureReal_def]
  linarith [measureReal_mono (μ := gaussianReal t 1) hsub, hunion, hsing]

/-- Exact total variation distance between `gaussianReal t 1` and `gaussianReal 0 1`:
`probTvDist (gaussianReal t 1) (gaussianReal 0 1) = 1 - 2 * gaussianQ (|t| / 2)`. -/
theorem probTvDist_gaussianReal_eq (t : ℝ) :
    ProbabilityTheory.probTvDist (gaussianReal t 1) (gaussianReal 0 1) =
      1 - 2 * ProbabilityTheory.gaussianQ (|t| / 2) := by
  have hPQ := InformationTheory.gaussianReal_absolutelyContinuous_gaussianReal
    t 0 one_ne_zero one_ne_zero
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hset : {x : ℝ | ((gaussianReal t 1).rnDeriv (gaussianReal 0 1) x).toReal < 1}
        =ᵐ[gaussianReal 0 1] Set.Ioi (t / 2) := by
      filter_upwards [toReal_rnDeriv_gaussianReal_ae t] with x hx
      simp only [Set.mem_Ioi, hx, Real.exp_lt_one_iff]
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    have h2 : ∫ x in Set.Ioi (t / 2), ((gaussianReal t 1).rnDeriv (gaussianReal 0 1) x).toReal
          ∂gaussianReal 0 1 = (gaussianReal t 1).real (Set.Ioi (t / 2)) := by
      simpa using setIntegral_rnDeriv_smul hPQ measurableSet_Ioi (f := fun _ : ℝ ↦ (1 : ℝ))
    rw [probTvDist_eq_setIntegral_lt_one hPQ, setIntegral_congr_set hset,
      integral_sub integrableOn_const Measure.integrable_toReal_rnDeriv.integrableOn,
      setIntegral_const, smul_eq_mul, mul_one, h2,
      TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero,
      TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf t one_ne_zero]
    simp only [zero_sub, NNReal.coe_one, Real.sqrt_one, div_one]
    have hq1 := gaussianQ_eq_one_sub_cdf (-t / 2)
    have hq2 := gaussianQ_eq_cdf_neg (-t / 2)
    rw [abs_of_neg ht, show -(t / 2) = -t / 2 by ring, show t - t / 2 = -(-t / 2) by ring]
    linarith only [hq1, hq2]
  · simp [probTvDist_self]
  · have hset : {x : ℝ | ((gaussianReal t 1).rnDeriv (gaussianReal 0 1) x).toReal < 1}
        =ᵐ[gaussianReal 0 1] Set.Iio (t / 2) := by
      filter_upwards [toReal_rnDeriv_gaussianReal_ae t] with x hx
      simp only [Set.mem_Iio, hx, Real.exp_lt_one_iff]
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    have h2 : ∫ x in Set.Iio (t / 2), ((gaussianReal t 1).rnDeriv (gaussianReal 0 1) x).toReal
          ∂gaussianReal 0 1 = (gaussianReal t 1).real (Set.Iio (t / 2)) := by
      simpa using setIntegral_rnDeriv_smul hPQ measurableSet_Iio (f := fun _ : ℝ ↦ (1 : ℝ))
    rw [probTvDist_eq_setIntegral_lt_one hPQ, setIntegral_congr_set hset,
      integral_sub integrableOn_const Measure.integrable_toReal_rnDeriv.integrableOn,
      setIntegral_const, smul_eq_mul, mul_one, h2,
      gaussianReal_real_Iio_eq_cdf 0 (t / 2), gaussianReal_real_Iio_eq_cdf t (t / 2),
      TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one t one_ne_zero]
    simp only [NNReal.coe_one, Real.sqrt_one, div_one]
    have hq1 := gaussianQ_eq_one_sub_cdf (t / 2)
    have hq2 := gaussianQ_eq_cdf_neg (t / 2)
    rw [abs_of_pos ht, show t / 2 - t = -(t / 2) by ring]; linarith only [hq1, hq2]

/-- Strict total variation upper bound for nonzero shift `t ≠ 0`:
`probTvDist (gaussianReal t 1) (gaussianReal 0 1) < |t| / √(2 * π)`. -/
theorem probTvDist_gaussianReal_lt {t : ℝ} (ht : t ≠ 0) :
    ProbabilityTheory.probTvDist (gaussianReal t 1) (gaussianReal 0 1) <
      |t| / Real.sqrt (2 * π) := by
  have hx : 0 < |t| / 2 := half_pos (abs_pos.mpr ht)
  rw [probTvDist_gaussianReal_eq, gaussianQ_eq_half_sub_intervalIntegral]
  have hint_lt : ∫ u in (0 : ℝ)..(|t| / 2), Real.exp (-u ^ 2 / 2) <
      ∫ _ in (0 : ℝ)..(|t| / 2), (1 : ℝ) :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hx
      (by fun_prop) continuousOn_const
      (fun u _ ↦ Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u]))
      ⟨|t| / 2, ⟨hx.le, le_rfl⟩, Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos hx])⟩
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hint_lt
  have hmul := mul_lt_mul_of_pos_left hint_lt (by positivity : 0 < 2 * (Real.sqrt (2 * π))⁻¹)
  linarith [show 2 * (Real.sqrt (2 * π))⁻¹ * (|t| / 2) = |t| / Real.sqrt (2 * π) by
    rw [div_eq_mul_inv]; ring]

/-- Small-`t` asymptotic ratio for the local Gaussian total variation distance:
`probTvDist (gaussianReal t 1) (gaussianReal 0 1) / (|t| / √(2 * π)) → 1` as `t → 0, t ≠ 0`. -/
theorem tendsto_probTvDist_gaussianReal_div :
    Tendsto (fun t : ℝ ↦ ProbabilityTheory.probTvDist (gaussianReal t 1) (gaussianReal 0 1) /
        (|t| / Real.sqrt (2 * π))) (𝓝[≠] 0) (𝓝 1) := by
  have hcont : Tendsto (fun t : ℝ ↦ |t| / 2) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((continuous_abs.div_const (2 : ℝ)).continuousAt
      (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hhalf : Tendsto (fun t : ℝ ↦ |t| / 2) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hcont,
      by filter_upwards [self_mem_nhdsWithin] with t ht using (half_pos (abs_pos.mpr ht)).ne'⟩
  have hlim : Tendsto
      (fun t : ℝ ↦ -Real.sqrt (2 * π) * ((|t| / 2)⁻¹ • (gaussianQ (|t| / 2) - gaussianQ 0)))
      (𝓝[≠] 0) (𝓝 1) := by
    have hmul := (tendsto_const_nhds (x := -Real.sqrt (2 * π))).mul
      ((hasDerivAt_gaussianQ 0).tendsto_slope_zero.comp hhalf)
    simp only [Function.comp_apply, zero_add, gaussianPDFReal_zero_one_zero, smul_eq_mul] at hmul
    have h1 : Real.sqrt 2 * Real.sqrt π * ((Real.sqrt π)⁻¹ * (Real.sqrt 2)⁻¹) = 1 := by
      have hs2 : Real.sqrt 2 ≠ 0 := by positivity
      have hsp : Real.sqrt π ≠ 0 := by positivity
      field_simp
    simpa [h1] using hmul
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [probTvDist_gaussianReal_eq, gaussianQ_zero, smul_eq_mul]
  have hsne : Real.sqrt (2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have htne : |t| ≠ 0 := abs_ne_zero.mpr ht
  field_simp; ring

private lemma integrable_and_integral_exp_shift_sq_sub_one_sq (t : ℝ) :
    Integrable (fun x : ℝ ↦ (Real.exp (t * x - t ^ 2 / 2) - 1) ^ 2) (gaussianReal 0 1) ∧
      ∫ x : ℝ, (Real.exp (t * x - t ^ 2 / 2) - 1) ^ 2 ∂gaussianReal 0 1 = Real.exp (t ^ 2) - 1 := by
  have heq : (fun x : ℝ ↦ (Real.exp (t * x - t ^ 2 / 2) - 1) ^ 2) =
      fun x ↦ Real.exp (-t ^ 2) * Real.exp ((2 * t) * x) -
        2 * Real.exp (-t ^ 2 / 2) * Real.exp (t * x) + 1 := by
    ext x
    have h1 : Real.exp (t * x - t ^ 2 / 2) ^ 2 = Real.exp (-t ^ 2) * Real.exp ((2 * t) * x) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (t * x - t ^ 2 / 2) = Real.exp (-t ^ 2 / 2) * Real.exp (t * x) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith [show (Real.exp (t * x - t ^ 2 / 2) - 1) ^ 2 =
      Real.exp (t * x - t ^ 2 / 2) ^ 2 - 2 * Real.exp (t * x - t ^ 2 / 2) + 1 by ring]
  have hint1 : Integrable (fun x ↦ Real.exp (-t ^ 2) * Real.exp ((2 * t) * x))
      (gaussianReal 0 1) := (integrable_exp_mul_gaussianReal (2 * t)).const_mul _
  have hint2 : Integrable (fun x ↦ 2 * Real.exp (-t ^ 2 / 2) * Real.exp (t * x))
      (gaussianReal 0 1) := (integrable_exp_mul_gaussianReal t).const_mul _
  have hint12 : Integrable (fun x ↦ Real.exp (-t ^ 2) * Real.exp ((2 * t) * x) -
      2 * Real.exp (-t ^ 2 / 2) * Real.exp (t * x)) (gaussianReal 0 1) := hint1.sub hint2
  have hmgf1 : ∫ x, Real.exp ((2 * t) * x) ∂gaussianReal 0 1 = Real.exp (2 * t ^ 2) := by
    have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (2 * t)
    simp only [mgf, id_eq, zero_mul, zero_add, NNReal.coe_one, one_mul] at h
    rw [h]; congr 1; ring
  have hmgf2 : ∫ x, Real.exp (t * x) ∂gaussianReal 0 1 = Real.exp (t ^ 2 / 2) := by
    have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t
    simpa only [mgf, id_eq, zero_mul, zero_add, NNReal.coe_one, one_mul] using h
  refine ⟨heq ▸ hint12.add (integrable_const 1), ?_⟩
  rw [heq, integral_add hint12 (integrable_const 1), integral_sub hint1 hint2,
    integral_const_mul, integral_const_mul, hmgf1, hmgf2, integral_const, probReal_univ,
    smul_eq_mul, mul_one, mul_assoc 2 _ _, ← Real.exp_add, ← Real.exp_add,
    show -t ^ 2 + 2 * t ^ 2 = t ^ 2 by ring, show -t ^ 2 / 2 + t ^ 2 / 2 = 0 by ring, Real.exp_zero]
  ring

/-- Finiteness of `chiSqDiv (gaussianReal t 1) (gaussianReal 0 1)` for all `t : ℝ`. -/
theorem chiSqDiv_gaussianReal_ne_top (t : ℝ) :
    InformationTheory.chiSqDiv (gaussianReal t 1) (gaussianReal 0 1) ≠ ⊤ := by
  have hPQ := InformationTheory.gaussianReal_absolutelyContinuous_gaussianReal
    t 0 one_ne_zero one_ne_zero
  rw [InformationTheory.chiSqDiv_of_ac hPQ]
  have hae : (fun x : ℝ ↦ ENNReal.ofReal
        ((((gaussianReal t 1).rnDeriv (gaussianReal 0 1) x).toReal - 1) ^ 2)) =ᵐ[gaussianReal 0 1]
      fun x ↦ ENNReal.ofReal ((Real.exp (t * x - t ^ 2 / 2) - 1) ^ 2) := by
    filter_upwards [toReal_rnDeriv_gaussianReal_ae t] with x hx; rw [hx]
  rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal
    (integrable_and_integral_exp_shift_sq_sub_one_sq t).1 (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_ne_top

/-- Exact closed form `chiSqDivReal (gaussianReal t 1) (gaussianReal 0 1) = Real.exp (t ^ 2) - 1`.
-/
theorem chiSqDivReal_gaussianReal_eq (t : ℝ) :
    chiSqDivReal (gaussianReal t 1) (gaussianReal 0 1) = Real.exp (t ^ 2) - 1 := by
  rw [chiSqDivReal_eq_integral_of_ac (chiSqDiv_gaussianReal_ne_top t)]
  refine (integral_congr_ae ?_).trans (integrable_and_integral_exp_shift_sq_sub_one_sq t).2
  filter_upwards [toReal_rnDeriv_gaussianReal_ae t] with x hx; rw [hx]

private lemma integrable_exp_abs_gaussianReal (c : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (c * |x|)) (gaussianReal 0 1) := by
  rcases le_or_gt c 0 with hc | hc
  · exact (integrable_const 1).mono' (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg hc (abs_nonneg x))
  · refine ((integrable_exp_mul_gaussianReal c).add (integrable_exp_mul_gaussianReal (-c))).mono'
      (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]; exact le_add_of_nonneg_left (Real.exp_pos _).le

private lemma abs_exp_sub_one_le_two_mul {w : ℝ} (hw : |w| ≤ 1 / 2) :
    |Real.exp w - 1| ≤ 2 * |w| := by
  rcases le_total 0 w with hw0 | hw0
  · rw [abs_of_nonneg hw0] at hw ⊢
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hw0))]
    have h1 := Real.exp_bound_div_one_sub_of_interval hw0 (by linarith)
    have h2 : 1 / (1 - w) - 1 ≤ 2 * w := by
      rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]; nlinarith
    linarith only [h1, h2]
  · rw [abs_of_nonpos hw0, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hw0))]
    linarith only [Real.add_one_le_exp w, hw0]

/-- Finiteness of `fDiv g (gaussianReal t 1) (gaussianReal 0 1)` for any `IsD2Generator g`
satisfying polynomial-growth bounds `|g u| ≤ C * (u ^ p + u ^ (-p))` on `(0, ∞)`. -/
theorem fDiv_gaussianReal_ne_top {g : ℝ → ℝ} (hg : IsD2Generator g)
    (hg_bd : ∃ C p : ℝ, 0 ≤ C ∧ 0 ≤ p ∧ ∀ u > 0, |g u| ≤ C * (u ^ p + u ^ (-p))) (t : ℝ) :
    InformationTheory.fDiv g (gaussianReal t 1) (gaussianReal 0 1) ≠ ⊤ := by
  obtain ⟨C, p, hC, _, hbd⟩ := hg_bd
  have hPQ := InformationTheory.gaussianReal_absolutelyContinuous_gaussianReal
    t 0 one_ne_zero one_ne_zero
  rw [fDiv_eq_lintegral_ofReal_sub_deriv hg hPQ (Or.inr (ae_pos_rnDeriv_gaussianReal t))]
  set B : ℝ → ℝ := fun x ↦
    C * (Real.exp (-p * t ^ 2 / 2) * Real.exp ((p * t) * x) +
      Real.exp (p * t ^ 2 / 2) * Real.exp ((-p * t) * x)) +
      |deriv g 1| * (Real.exp (-t ^ 2 / 2) * Real.exp (t * x) + 1)
  have hB_int : Integrable B (gaussianReal 0 1) :=
    ((((integrable_exp_mul_gaussianReal (p * t)).const_mul _).add
      ((integrable_exp_mul_gaussianReal (-p * t)).const_mul _)).const_mul C).add
      ((((integrable_exp_mul_gaussianReal t).const_mul _).add (integrable_const 1)).const_mul _)
  have hae : (fun x : ℝ ↦ ENNReal.ofReal
        (g ((gaussianReal t 1).rnDeriv (gaussianReal 0 1) x).toReal -
          deriv g 1 * (((gaussianReal t 1).rnDeriv (gaussianReal 0 1) x).toReal - 1)))
      ≤ᵐ[gaussianReal 0 1] fun x ↦ ENNReal.ofReal (B x) := by
    filter_upwards [toReal_rnDeriv_gaussianReal_ae t] with x hx
    refine ENNReal.ofReal_le_ofReal ?_
    set r : ℝ := Real.exp (t * x - t ^ 2 / 2)
    have hr_pos : 0 < r := Real.exp_pos _
    have hr_p : r ^ p = Real.exp (-p * t ^ 2 / 2) * Real.exp ((p * t) * x) := by
      dsimp only [r]; rw [Real.rpow_def_of_pos hr_pos, Real.log_exp, ← Real.exp_add]; congr 1; ring
    have hr_np : r ^ (-p) = Real.exp (p * t ^ 2 / 2) * Real.exp ((-p * t) * x) := by
      dsimp only [r]; rw [Real.rpow_def_of_pos hr_pos, Real.log_exp, ← Real.exp_add]; congr 1; ring
    have hr_1 : r = Real.exp (-t ^ 2 / 2) * Real.exp (t * x) := by
      dsimp only [r]; rw [← Real.exp_add]; congr 1; ring
    have h1 : g r - deriv g 1 * (r - 1) ≤ |g r| + |deriv g 1| * |r - 1| := by
      linarith only [le_abs_self (g r), neg_le_abs (deriv g 1 * (r - 1)),
        abs_mul (deriv g 1) (r - 1)]
    have h2 : |r - 1| ≤ r + 1 := (abs_sub r 1).trans (by simp [abs_of_pos hr_pos])
    rw [hx]
    calc g r - deriv g 1 * (r - 1) ≤ |g r| + |deriv g 1| * |r - 1| := h1
      _ ≤ C * (r ^ p + r ^ (-p)) + |deriv g 1| * (r + 1) :=
          add_le_add (hbd r hr_pos) (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
      _ = B x := by rw [hr_p, hr_np, hr_1]
  refine ((lintegral_mono_ae hae).trans_lt ?_).ne
  rw [← ofReal_integral_eq_lintegral_ofReal hB_int
    (ae_of_all _ fun _ ↦ by dsimp only [B]; positivity)]
  exact ENNReal.ofReal_lt_top

private lemma gaussianReal_rem_pt_bound {g : ℝ → ℝ} (hg : IsD2Generator g)
    {C p K0 : ℝ} (hC : 0 ≤ C) (hp : 0 ≤ p) (hK0 : 0 ≤ K0)
    (hbd : ∀ u > 0, |g u| ≤ C * (u ^ p + u ^ (-p)))
    (hK_bd : ∀ u ∈ Set.Icc (Real.exp (-1 / 2)) (Real.exp (1 / 2)),
      |g u - g 1 - deriv g 1 * (u - 1) - (1 / 2) * iteratedDeriv 2 g 1 * (u - 1) ^ 2| ≤
        (1 / 6) * K0 * |u - 1| ^ 3)
    {t : ℝ} (ht12 : |t| ≤ 1 / 2) (x : ℝ) :
    let rem := fun u ↦
      g u - g 1 - deriv g 1 * (u - 1) - (1 / 2) * iteratedDeriv 2 g 1 * (u - 1) ^ 2
    let C1 := C * (Real.exp p + Real.exp p) + |deriv g 1| * (Real.exp 1 + 1) +
      (1 / 2) * |iteratedDeriv 2 g 1| * (2 * Real.exp 2 + 2)
    |rem (Real.exp (t * x - t ^ 2 / 2))| ≤
      (4 / 3 : ℝ) * K0 * |t| ^ 3 * (|x| + 1) ^ 3 +
        C1 * (8 / 3 : ℝ) ^ 4 * 24 * t ^ 4 * Real.exp ((max p 2 + 1) * |x|) := by
  intro rem C1
  set w : ℝ := t * x - t ^ 2 / 2
  have hC1 : 0 ≤ C1 := by positivity
  have htri : |w| ≤ |t| * |x| + t ^ 2 / 2 := (abs_sub (t * x) (t ^ 2 / 2)).trans_eq
    (by rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ t ^ 2 / 2)])
  by_cases hw : |w| ≤ 1 / 2
  · have hw_mem : Real.exp w ∈ Set.Icc (Real.exp (-1 / 2)) (Real.exp (1 / 2)) :=
      ⟨Real.exp_le_exp.mpr (by linarith [(abs_le.mp hw).1]),
       Real.exp_le_exp.mpr (abs_le.mp hw).2⟩
    have hw_le : |w| ≤ |t| * (|x| + 1) := by
      have ht_sq : t ^ 2 / 2 ≤ |t| := by nlinarith only [ht12, sq_abs t, abs_nonneg t]
      linarith only [htri, ht_sq]
    have hpow3 : |Real.exp w - 1| ^ 3 ≤ 8 * |t| ^ 3 * (|x| + 1) ^ 3 :=
      ((pow_le_pow_left₀ (abs_nonneg _) (abs_exp_sub_one_le_two_mul hw) 3).trans
        (by
          have hp3 := pow_le_pow_left₀ (abs_nonneg w) hw_le 3
          have hm3 := mul_le_mul_of_nonneg_left hp3 (by positivity : (0 : ℝ) ≤ 8)
          linarith only [hm3, show (2 * |w|) ^ 3 = 8 * |w| ^ 3 by ring,
            show 8 * (|t| * (|x| + 1)) ^ 3 = 8 * |t| ^ 3 * (|x| + 1) ^ 3 by ring]))
    have hle1 : |rem (Real.exp w)| ≤ (4 / 3 : ℝ) * K0 * |t| ^ 3 * (|x| + 1) ^ 3 :=
      (hK_bd _ hw_mem).trans ((mul_le_mul_of_nonneg_left hpow3 (by positivity)).trans_eq (by ring))
    have hterm2_nn : 0 ≤ C1 * (8 / 3 : ℝ) ^ 4 * 24 * t ^ 4 * Real.exp ((max p 2 + 1) * |x|) := by
      positivity
    linarith only [hle1, hterm2_nn]
  · push Not at hw
    have ht2_le : t ^ 2 / 2 ≤ 1 / 8 := by nlinarith only [ht12, sq_abs t, abs_nonneg t]
    have h1_le_pow4 : 1 ≤ (8 / 3 : ℝ) ^ 4 * t ^ 4 * x ^ 4 := by
      have heq : ((8 / 3 : ℝ) * |t| * |x|) ^ 4 = (8 / 3 : ℝ) ^ 4 * t ^ 4 * x ^ 4 := by
        rw [mul_pow, mul_pow, abs_pow_four, abs_pow_four]
      exact (one_le_pow₀ (by linarith only [hw, htri, ht2_le] :
        (1 : ℝ) ≤ (8 / 3 : ℝ) * |t| * |x|) (n := 4)).trans_eq heq
    have hw_abs : |w| ≤ |x| + 1 := by
      have htx : |t| * |x| ≤ |x| :=
        (mul_le_mul_of_nonneg_right (by linarith only [ht12]) (abs_nonneg x)).trans_eq (one_mul _)
      linarith only [htri, ht2_le, htx]
    set r : ℝ := Real.exp w
    have hr_pos : 0 < r := Real.exp_pos _
    have hmp_x := mul_le_mul_of_nonneg_right (le_max_left p 2) (abs_nonneg x)
    have hrp : r ^ p ≤ Real.exp p * Real.exp (max p 2 * |x|) := by
      rw [Real.rpow_def_of_pos hr_pos, Real.log_exp, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by
        have h1 := mul_le_mul_of_nonneg_left ((le_abs_self w).trans hw_abs) hp
        nlinarith only [h1, hmp_x, hp])
    have hrnp : r ^ (-p) ≤ Real.exp p * Real.exp (max p 2 * |x|) := by
      rw [Real.rpow_def_of_pos hr_pos, Real.log_exp, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by
        have h1 := mul_le_mul_of_nonneg_left ((neg_le_abs w).trans hw_abs) hp
        nlinarith only [h1, hmp_x, hp])
    have hexp_mp : 1 ≤ Real.exp (max p 2 * |x|) := Real.one_le_exp (by positivity)
    have hr1 : |r - 1| ≤ (Real.exp 1 + 1) * Real.exp (max p 2 * |x|) := by
      have h1_le : (1 : ℝ) ≤ max p 2 := by linarith only [le_max_right p 2]
      have hx1 : |x| ≤ max p 2 * |x| :=
        (le_mul_of_one_le_left (abs_nonneg x) h1_le)
      have hr_le : r ≤ Real.exp 1 * Real.exp (max p 2 * |x|) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith only [le_abs_self w, hw_abs, hx1])
      have habs1 : |(1 : ℝ)| = 1 := abs_one
      linarith only [abs_sub r 1, abs_of_pos hr_pos, habs1, hr_le, hexp_mp]
    have hr_sq : (r - 1) ^ 2 ≤ (2 * Real.exp 2 + 2) * Real.exp (max p 2 * |x|) := by
      have hx2 := mul_le_mul_of_nonneg_right (le_max_right p 2) (abs_nonneg x)
      have hr2 : r ^ 2 ≤ Real.exp 2 * Real.exp (max p 2 * |x|) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        exact Real.exp_le_exp.mpr
          (by simp only [Nat.cast_ofNat]; linarith only [le_abs_self w, hw_abs, hx2])
      have hsq : (r - 1) ^ 2 ≤ 2 * r ^ 2 + 2 := by nlinarith only [sq_nonneg (r + 1)]
      linarith only [hsq, hr2, hexp_mp]
    have hrem_tri : |rem r| ≤
        |g r| + |deriv g 1| * |r - 1| + (1 / 2) * |iteratedDeriv 2 g 1| * (r - 1) ^ 2 := by
      dsimp only [rem]; rw [hg.one, sub_zero]
      have h1 := abs_sub (g r - deriv g 1 * (r - 1)) ((1 / 2) * iteratedDeriv 2 g 1 * (r - 1) ^ 2)
      have h2 := abs_sub (g r) (deriv g 1 * (r - 1))
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_nonneg (sq_nonneg (r - 1))] at h1
      rw [abs_mul] at h2; linarith only [h1, h2]
    have hrem_exp : |rem r| ≤ C1 * Real.exp (max p 2 * |x|) := by
      have h0 := hbd r hr_pos
      have h1 := mul_le_mul_of_nonneg_left hr1 (abs_nonneg (deriv g 1))
      have h2 := mul_le_mul_of_nonneg_left hr_sq
        (by positivity : 0 ≤ (1 / 2) * |iteratedDeriv 2 g 1|)
      have h3 := mul_le_mul_of_nonneg_left (add_le_add hrp hrnp) hC
      dsimp only [C1]; linarith only [hrem_tri, h0, h1, h2, h3]
    have hcomb : |rem r| ≤
        C1 * (8 / 3 : ℝ) ^ 4 * 24 * t ^ 4 * Real.exp ((max p 2 + 1) * |x|) := by
      have hstep1 := (hrem_exp.trans (le_mul_of_one_le_right (by positivity) h1_le_pow4)).trans_eq
        (by ring : C1 * Real.exp (max p 2 * |x|) * ((8 / 3 : ℝ) ^ 4 * t ^ 4 * x ^ 4) =
          (C1 * Real.exp (max p 2 * |x|) * ((8 / 3 : ℝ) ^ 4 * t ^ 4)) * x ^ 4)
      have hstep2 := hstep1.trans
        (mul_le_mul_of_nonneg_left (pow_four_le_exp_abs x) (by positivity))
      exact hstep2.trans_eq (by
        rw [show (max p 2 + 1) * |x| = max p 2 * |x| + |x| by ring, Real.exp_add]; ring)
    have hterm1_nn : 0 ≤ (4 / 3 : ℝ) * K0 * |t| ^ 3 * (|x| + 1) ^ 3 := by positivity
    linarith only [hcomb, hterm1_nn]

/-- Quadratic Taylor expansion of `fDiv g (gaussianReal t 1) (gaussianReal 0 1)` as `t → 0`,
for any `IsD2Generator g` with polynomial-growth control on `(0, ∞)`. -/
theorem tendsto_fDiv_gaussianReal_taylor {g : ℝ → ℝ} (hg : IsD2Generator g)
    (hg_bd : ∃ C p : ℝ, 0 ≤ C ∧ 0 ≤ p ∧ ∀ u > 0, |g u| ≤ C * (u ^ p + u ^ (-p))) :
    Tendsto (fun t : ℝ ↦ ((InformationTheory.fDiv g (gaussianReal t 1) (gaussianReal 0 1)).toReal -
        (1 / 2) * iteratedDeriv 2 g 1 * t ^ 2) / t ^ 2) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨C, p, hC, hp, hbd⟩ := hg_bd
  obtain ⟨K0, hK0, hK_bd⟩ := taylor_cubic_bound_on_Icc hg.contDiff (a := Real.exp (-1 / 2))
    (b := Real.exp (1 / 2)) (Real.exp_pos _) (Real.exp_le_one_iff.mpr (by norm_num))
    (Real.one_le_exp (by norm_num))
  let rem : ℝ → ℝ := fun u ↦
    g u - g 1 - deriv g 1 * (u - 1) - (1 / 2) * iteratedDeriv 2 g 1 * (u - 1) ^ 2
  have hint_cube : Integrable (fun x : ℝ ↦ (|x| + 1) ^ 3) (gaussianReal 0 1) := by
    refine ((integrable_exp_abs_gaussianReal 1).const_mul 56).mono' (by fun_prop)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), one_mul]
    have h3 := Real.sum_le_exp_of_nonneg (abs_nonneg x) 4
    have hterm := Finset.single_le_sum (f := fun i ↦ |x| ^ i / (i.factorial : ℝ))
      (fun _ _ ↦ by positivity) (by simp : 3 ∈ Finset.range 4)
    norm_num [Nat.factorial] at hterm
    have hcub : (|x| + 1) ^ 3 ≤ 8 * (|x| ^ 3 + 1) := by
      nlinarith only [abs_nonneg x, sq_nonneg (|x| - 1)]
    linarith only [hterm.trans h3, hcub, Real.one_le_exp (abs_nonneg x)]
  let q : ℝ := max p 2 + 1
  let C1 : ℝ := C * (Real.exp p + Real.exp p) + |deriv g 1| * (Real.exp 1 + 1) +
    (1 / 2) * |iteratedDeriv 2 g 1| * (2 * Real.exp 2 + 2)
  have hint_expq := integrable_exp_abs_gaussianReal q
  let M_S : ℝ := (4 / 3 : ℝ) * K0 * ∫ x : ℝ, (|x| + 1) ^ 3 ∂gaussianReal 0 1
  let M_tail : ℝ := C1 * (8 / 3 : ℝ) ^ 4 * 24 * ∫ x : ℝ, Real.exp (q * |x|) ∂gaussianReal 0 1
  have hrem_bd : ∀ t : ℝ, |t| ≤ 1 / 2 →
      |(InformationTheory.fDiv g (gaussianReal t 1) (gaussianReal 0 1)).toReal -
        (1 / 2) * iteratedDeriv 2 g 1 * (Real.exp (t ^ 2) - 1)| ≤
        M_S * |t| ^ 3 + M_tail * t ^ 4 := by
    intro t ht12
    have hfin := fDiv_gaussianReal_ne_top hg ⟨C, p, hC, hp, hbd⟩ t
    have hPQ := InformationTheory.gaussianReal_absolutelyContinuous_gaussianReal
      t 0 one_ne_zero one_ne_zero
    have hpos := ae_pos_rnDeriv_gaussianReal t
    have htot := fDiv_toReal_eq_integral_sub_deriv hg hfin hPQ (Or.inr hpos)
    have hphi_int := integrable_sub_deriv_of_fDiv_ne_top hg hfin hPQ (Or.inr hpos)
    have hchi_int :=
      (integrable_sq_rnDeriv_sub_one_of_chiSqDiv_ne_top (chiSqDiv_gaussianReal_ne_top t)).2
    have hrem_int : Integrable (fun x : ℝ ↦ rem (Real.exp (t * x - t ^ 2 / 2)))
        (gaussianReal 0 1) := by
      refine (hphi_int.sub (hchi_int.const_mul ((1 / 2) * iteratedDeriv 2 g 1))).congr ?_
      filter_upwards [toReal_rnDeriv_gaussianReal_ae t] with x hx
      simp only [Pi.sub_apply, rem, hx, hg.one, sub_zero]
    have hdiff_eq : (InformationTheory.fDiv g (gaussianReal t 1) (gaussianReal 0 1)).toReal -
          (1 / 2) * iteratedDeriv 2 g 1 * (Real.exp (t ^ 2) - 1) =
        ∫ x : ℝ, rem (Real.exp (t * x - t ^ 2 / 2)) ∂gaussianReal 0 1 := by
      rw [htot, ← chiSqDivReal_gaussianReal_eq t,
        chiSqDivReal_eq_integral_of_ac (chiSqDiv_gaussianReal_ne_top t),
        ← integral_const_mul, ← integral_sub hphi_int (hchi_int.const_mul _)]
      refine integral_congr_ae ?_
      filter_upwards [toReal_rnDeriv_gaussianReal_ae t] with x hx
      simp only [rem, hx, hg.one, sub_zero]
    rw [hdiff_eq]
    calc |∫ x : ℝ, rem (Real.exp (t * x - t ^ 2 / 2)) ∂gaussianReal 0 1|
        ≤ ∫ x : ℝ, |rem (Real.exp (t * x - t ^ 2 / 2))| ∂gaussianReal 0 1 :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x : ℝ, ((4 / 3 : ℝ) * K0 * |t| ^ 3 * (|x| + 1) ^ 3 +
            C1 * (8 / 3 : ℝ) ^ 4 * 24 * t ^ 4 * Real.exp (q * |x|)) ∂gaussianReal 0 1 :=
          integral_mono hrem_int.abs ((hint_cube.const_mul _).add (hint_expq.const_mul _))
            fun x ↦ gaussianReal_rem_pt_bound hg hC hp hK0 hbd hK_bd ht12 x
      _ = M_S * |t| ^ 3 + M_tail * t ^ 4 := by
          rw [integral_add (hint_cube.const_mul _) (hint_expq.const_mul _),
            integral_const_mul, integral_const_mul]
          dsimp only [M_S, M_tail]; ring
  have h1_lim : Tendsto
      (fun t : ℝ ↦ ((InformationTheory.fDiv g (gaussianReal t 1) (gaussianReal 0 1)).toReal -
        (1 / 2) * iteratedDeriv 2 g 1 * (Real.exp (t ^ 2) - 1)) / t ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have hmaj : Tendsto (fun t : ℝ ↦ M_S * |t| + M_tail * t ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((by fun_prop : Continuous fun t : ℝ ↦ M_S * |t| + M_tail * t ^ 2).continuousAt
        (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ)
      (by norm_num : (0 : ℝ) < 1 / 2)), self_mem_nhdsWithin] with t ht_ball ht_ne
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_ne_zero ht_ne)]
    refine (div_le_div_of_nonneg_right (hrem_bd t (mem_ball_zero_iff.mp ht_ball).le)
      (sq_nonneg t)).trans_eq ?_
    rw [show M_S * |t| ^ 3 + M_tail * t ^ 4 = (M_S * |t| + M_tail * t ^ 2) * t ^ 2 by
      calc M_S * |t| ^ 3 + M_tail * t ^ 4
          = M_S * |t| * |t| ^ 2 + M_tail * t ^ 2 * t ^ 2 := by ring
        _ = (M_S * |t| + M_tail * t ^ 2) * t ^ 2 := by rw [sq_abs t]; ring,
      mul_div_cancel_right₀ _ (sq_pos_of_ne_zero ht_ne).ne']
  have h2_lim : Tendsto
      (fun t : ℝ ↦ (1 / 2) * iteratedDeriv 2 g 1 * ((Real.exp (t ^ 2) - 1 - t ^ 2) / t ^ 2))
      (𝓝[≠] 0) (𝓝 0) := by
    have hexp_lim : Tendsto (fun t : ℝ ↦ (Real.exp (t ^ 2) - 1 - t ^ 2) / t ^ 2)
        (𝓝[≠] 0) (𝓝 0) := by
      have hsq_lim : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[≠] 0) (𝓝 0) := by
        simpa using ((continuous_pow 2).continuousAt
          (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hsq_lim
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ)
        (by norm_num : (0 : ℝ) < 1 / 2)), self_mem_nhdsWithin] with t ht_ball ht_ne
      have ht12 : |t| ≤ 1 / 2 := (mem_ball_zero_iff.mp ht_ball).le
      have ht2_le : t ^ 2 ≤ 1 / 2 := by nlinarith only [ht12, sq_abs t, abs_nonneg t]
      have hnn : 0 ≤ Real.exp (t ^ 2) - 1 - t ^ 2 := by linarith only [Real.add_one_le_exp (t ^ 2)]
      have hb := Real.exp_bound' (sq_nonneg t) (by linarith only [ht2_le] : t ^ 2 ≤ 1) (n := 2)
        zero_lt_two
      rw [Finset.sum_range_succ, Finset.sum_range_one] at hb
      simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, div_one, Nat.factorial_one, pow_one,
        Nat.factorial_two, Nat.cast_ofNat] at hb
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hnn, abs_of_pos (sq_pos_of_ne_zero ht_ne)]
      exact (div_le_div_of_nonneg_right (by linarith only [hb, sq_nonneg (t ^ 2)] :
        Real.exp (t ^ 2) - 1 - t ^ 2 ≤ (t ^ 2) ^ 2) (sq_nonneg t)).trans_eq
        (by rw [sq (t ^ 2), mul_div_cancel_right₀ _ (sq_pos_of_ne_zero ht_ne).ne'])
    simpa using (tendsto_const_nhds (x := (1 / 2) * iteratedDeriv 2 g 1)).mul hexp_lim
  have hsum := h1_lim.add h2_lim
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  field_simp [ht]
  ring

/-- Lower bound `exp (t * x / 2) - 1 ≤ exp (t * x - t ^ 2 / 2) - 1` for `0 ≤ t` and `t ≤ x`. -/
theorem exp_half_sub_one_le_exp_sub {t x : ℝ} (ht : 0 ≤ t) (hx : t ≤ x) :
    Real.exp (t * x / 2) - 1 ≤ Real.exp (t * x - t ^ 2 / 2) - 1 := by
  linarith [Real.exp_le_exp.mpr (by nlinarith : t * x / 2 ≤ t * x - t ^ 2 / 2)]

/-- Strict reversal `exp (t * x - t ^ 2 / 2) - 1 < exp (t * x / 2) - 1` for `0 < t` and
`x < t`. -/
theorem exp_sub_lt_exp_half_sub_one {t x : ℝ} (ht : 0 < t) (hx : x < t) :
    Real.exp (t * x - t ^ 2 / 2) - 1 < Real.exp (t * x / 2) - 1 := by
  linarith [Real.exp_lt_exp.mpr (by nlinarith : t * x - t ^ 2 / 2 < t * x / 2)]

/-- Upper bound `exp (t * x - t ^ 2 / 2) - 1 ≤ exp (t * x) - 1` for all `t, x : ℝ`. -/
theorem exp_sub_le_exp_mul (t x : ℝ) :
    Real.exp (t * x - t ^ 2 / 2) - 1 ≤ Real.exp (t * x) - 1 := by
  linarith [Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t] : t * x - t ^ 2 / 2 ≤ t * x)]

/-- Upper threshold inclusion for shifted Gaussian density ratios on `x > max t (...)`:
`{x | max t (2 * Real.log (1 + M * ε) / t) < x} ⊆ {x | M * ε < Real.exp (t * x - t ^ 2 / 2) - 1}`.
-/
theorem Ioi_max_subset_exp_gt {t M ε : ℝ} (ht : 0 < t) (hMε : 0 ≤ M * ε) :
    {x : ℝ | max t (2 * Real.log (1 + M * ε) / t) < x} ⊆
      {x : ℝ | M * ε < Real.exp (t * x - t ^ 2 / 2) - 1} := by
  intro x hx
  have htx : t < x := (le_max_left _ _).trans_lt hx
  have hmul := mul_lt_mul_of_pos_left ((le_max_right _ _).trans_lt hx) ht
  rw [mul_div_cancel₀ _ ht.ne'] at hmul
  have hexp := Real.exp_lt_exp.mpr (by nlinarith only [htx, ht, hmul] :
    Real.log (1 + M * ε) < t * x - t ^ 2 / 2)
  rw [Real.exp_log (by linarith)] at hexp
  exact lt_sub_iff_add_lt'.mpr hexp

/-- Lower threshold inclusion for shifted Gaussian density ratios:
`{x | x < Real.log (1 - m * ε) / t} ⊆ {x | Real.exp (t * x - t ^ 2 / 2) - 1 < -m * ε}`. -/
theorem Iio_subset_exp_lt {t m ε : ℝ} (ht : 0 < t) (hmε : 0 < 1 - m * ε) :
    {x : ℝ | x < Real.log (1 - m * ε) / t} ⊆
      {x : ℝ | Real.exp (t * x - t ^ 2 / 2) - 1 < -m * ε} := by
  intro x hx
  have hmul := mul_lt_mul_of_pos_left hx ht
  rw [mul_div_cancel₀ _ ht.ne'] at hmul
  have hexp := Real.exp_lt_exp.mpr
    ((by nlinarith [sq_nonneg t] : t * x - t ^ 2 / 2 ≤ t * x).trans_lt hmul)
  rw [Real.exp_log hmε] at hexp
  have hlin : 1 - m * ε - 1 = -m * ε := by ring
  rw [← hlin]
  exact sub_lt_sub_right hexp 1

/-- Gordon–Mills two-sided standard Gaussian tail bounds for `x > 0`. -/
theorem gaussianReal_tail_millsRatio_bounds {x : ℝ} (hx : 0 < x) :
    (Real.sqrt (2 * π))⁻¹ * (x / (x ^ 2 + 1)) * Real.exp (-x ^ 2 / 2) <
        (gaussianReal 0 1).real (Set.Ioi x) ∧
      (gaussianReal 0 1).real (Set.Ioi x) <
        (Real.sqrt (2 * π))⁻¹ * x⁻¹ * Real.exp (-x ^ 2 / 2) := by
  rw [← gaussianQ_eq_measureReal_Ioi, gaussianQ_eq_millsRatio_mul_gaussianPDFReal,
    gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  have hφ : 0 < (Real.sqrt (2 * π))⁻¹ * Real.exp (-x ^ 2 / 2) := by positivity
  exact ⟨by linarith [mul_lt_mul_of_pos_right (div_add_one_lt_millsRatio x) hφ],
    by linarith [mul_lt_mul_of_pos_right (millsRatio_lt_inv hx) hφ]⟩

/-- Generalized quasi-$\varepsilon_{(M,m)}$-neighborhood witness for the local Gaussian family
`(gaussianReal t 1, gaussianReal 0 1)` on `S = Icc (log(1 - mε)/t + t/2) (log(1 + Mε)/t + t/2)`
for sufficiently small `t > 0`. -/
theorem exists_isInGenQuasiEps_gaussianReal {ε m M cTilde : ℝ}
    (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M) (hmε : 0 < 1 - m * ε)
    (hcT0 : 0 < cTilde) (hcT1 : cTilde < 1) :
    ∃ t₀ > 0, ∀ t ∈ Set.Ioo 0 t₀,
      IsInGenQuasiEps ε m M cTilde (gaussianReal t 1) (gaussianReal 0 1)
        (Set.Icc (Real.log (1 - m * ε) / t + t / 2) (Real.log (1 + M * ε) / t + t / 2)) := by
  let δ : ℝ := min (-Real.log (1 - m * ε)) (Real.log (1 + M * ε))
  have hδ : 0 < δ := lt_min (neg_pos.mpr (Real.log_neg hmε (by linarith [mul_pos hm hε])))
    (Real.log_pos (by linarith [mul_pos hM hε]))
  let C_tail : ℝ := 96 * (2 / δ) ^ 4 * ∫ x : ℝ, Real.exp (3 * |x|) ∂gaussianReal 0 1
  have hC_tail : 0 ≤ C_tail :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
  let t₀ : ℝ := min 1 (min (Real.sqrt δ) (Real.sqrt (cTilde / (C_tail + 1))))
  have ht₀ : 0 < t₀ := lt_min zero_lt_one
    (lt_min (Real.sqrt_pos.mpr hδ) (Real.sqrt_pos.mpr (div_pos hcT0 (by linarith))))
  refine ⟨t₀, ht₀, fun t ⟨ht_pos, ht_lt⟩ ↦ ?_⟩
  have ht_le1 : t ≤ 1 := ht_lt.le.trans (min_le_left _ _)
  have ht_le_sqrtδ : t ≤ Real.sqrt δ := ht_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht_lt_c : t < Real.sqrt (cTilde / (C_tail + 1)) :=
    ht_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hPQ := InformationTheory.gaussianReal_absolutelyContinuous_gaussianReal
    t 0 one_ne_zero one_ne_zero
  have hchi := chiSqDiv_gaussianReal_ne_top t
  set a : ℝ := Real.log (1 - m * ε) / t + t / 2
  set b : ℝ := Real.log (1 + M * ε) / t + t / 2
  have hae_bd : ∀ᵐ x ∂(gaussianReal 0 1).restrict (Set.Icc a b),
      -m ≤ relPerturb ε (gaussianReal t 1) (gaussianReal 0 1) x ∧
        relPerturb ε (gaussianReal t 1) (gaussianReal 0 1) x ≤ M := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [toReal_rnDeriv_gaussianReal_ae t] with x hx hmem
    have hmul_lo := mul_le_mul_of_nonneg_left hmem.1 ht_pos.le
    have hmul_hi := mul_le_mul_of_nonneg_left hmem.2 ht_pos.le
    dsimp only [a, b] at hmul_lo hmul_hi
    rw [mul_add, mul_div_cancel₀ _ ht_pos.ne'] at hmul_lo hmul_hi
    have hexp_lo := Real.exp_le_exp.mpr (by linarith only [hmul_lo] :
      Real.log (1 - m * ε) ≤ t * x - t ^ 2 / 2)
    have hexp_hi := Real.exp_le_exp.mpr (by linarith only [hmul_hi] :
      t * x - t ^ 2 / 2 ≤ Real.log (1 + M * ε))
    rw [Real.exp_log hmε] at hexp_lo
    rw [Real.exp_log (by linarith [mul_pos hM hε])] at hexp_hi
    rw [relPerturb_def, hx, ← div_eq_inv_mul]
    exact ⟨(le_div_iff₀ hε).mpr (by linarith), (div_le_iff₀ hε).mpr (by linarith)⟩
  have htail_lt :
      ∫ x in (Set.Icc a b)ᶜ,
        (((gaussianReal t 1).rnDeriv (gaussianReal 0 1) x).toReal - 1) ^ 2 ∂gaussianReal 0 1 <
        cTilde * chiSqDivReal (gaussianReal t 1) (gaussianReal 0 1) := by
    have hpt : ∀ x ∈ (Set.Icc a b)ᶜ,
        (Real.exp (t * x - t ^ 2 / 2) - 1) ^ 2 ≤
          (96 * (2 / δ) ^ 4 * t ^ 4) * Real.exp (3 * |x|) := by
      intro x hx_mem
      have hnot : x < a ∨ b < x := by
        by_contra hcon; push Not at hcon; exact hx_mem ⟨hcon.1, hcon.2⟩
      have hδ_lt : δ < |t * x - t ^ 2 / 2| := by
        rcases hnot with hxa | hbx
        · have hmul := mul_lt_mul_of_pos_left hxa ht_pos
          dsimp only [a] at hmul; rw [mul_add, mul_div_cancel₀ _ ht_pos.ne'] at hmul
          exact (min_le_left _ _).trans_lt
            ((by linarith only [hmul] : -Real.log (1 - m * ε) < -(t * x - t ^ 2 / 2)).trans_le
              (neg_le_abs _))
        · have hmul := mul_lt_mul_of_pos_left hbx ht_pos
          dsimp only [b] at hmul; rw [mul_add, mul_div_cancel₀ _ ht_pos.ne'] at hmul
          exact (min_le_right _ _).trans_lt
            ((by linarith only [hmul] : Real.log (1 + M * ε) < t * x - t ^ 2 / 2).trans_le
              (le_abs_self _))
      have ht2_δ : t ^ 2 / 2 ≤ δ / 2 := by
        have hsq := pow_le_pow_left₀ ht_pos.le ht_le_sqrtδ 2
        rw [Real.sq_sqrt hδ.le] at hsq; linarith only [hsq]
      have htri : |t * x - t ^ 2 / 2| ≤ t * |x| + t ^ 2 / 2 :=
        (abs_sub (t * x) (t ^ 2 / 2)).trans_eq
          (by rw [abs_mul, abs_of_pos ht_pos, abs_of_nonneg (by positivity : 0 ≤ t ^ 2 / 2)])
      have hmul_δ := mul_lt_mul_of_pos_left (by linarith only [hδ_lt, ht2_δ, htri] :
        δ / 2 < t * |x|) (div_pos two_pos hδ)
      have hcancel : (2 / δ) * (δ / 2) = 1 := by field_simp [hδ.ne']
      have h1_lt : (1 : ℝ) ≤ (2 / δ) * t * |x| := by
        linarith only [hmul_δ, hcancel, show (2 / δ) * (t * |x|) = (2 / δ) * t * |x| by ring]
      have hpow4 : 1 ≤ (2 / δ) ^ 4 * t ^ 4 * x ^ 4 := by
        have heq : ((2 / δ) * t * |x|) ^ 4 = (2 / δ) ^ 4 * t ^ 4 * x ^ 4 := by
          rw [mul_pow, mul_pow, abs_pow_four]
        exact (one_le_pow₀ h1_lt (n := 4)).trans_eq heq
      have hexp_sq : (Real.exp (t * x - t ^ 2 / 2) - 1) ^ 2 ≤ 4 * Real.exp (2 * |x|) := by
        have h2 : Real.exp (t * x - t ^ 2 / 2) ^ 2 ≤ Real.exp (2 * |x|) := by
          rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by
            have htx1 := mul_le_mul_of_nonneg_left (le_abs_self x) ht_pos.le
            have htx2 := mul_le_mul_of_nonneg_right ht_le1 (abs_nonneg x)
            have ht2_nn : 0 ≤ t ^ 2 := sq_nonneg t
            simp only [Nat.cast_ofNat]; linarith only [htx1, htx2, ht2_nn])
        have h1 : (Real.exp (t * x - t ^ 2 / 2) - 1) ^ 2 ≤
            2 * Real.exp (t * x - t ^ 2 / 2) ^ 2 + 2 := by
          nlinarith only [sq_nonneg (Real.exp (t * x - t ^ 2 / 2) + 1)]
        linarith only [h1, h2, Real.one_le_exp (by positivity : 0 ≤ 2 * |x|)]
      have hstep1 := (hexp_sq.trans (le_mul_of_one_le_right (by positivity) hpow4)).trans_eq
        (by ring : 4 * Real.exp (2 * |x|) * ((2 / δ) ^ 4 * t ^ 4 * x ^ 4) =
          (4 * Real.exp (2 * |x|) * ((2 / δ) ^ 4 * t ^ 4)) * x ^ 4)
      have hstep2 := hstep1.trans
        (mul_le_mul_of_nonneg_left (pow_four_le_exp_abs x) (by positivity))
      exact hstep2.trans_eq (by
        rw [show (3 : ℝ) * |x| = 2 * |x| + |x| by ring, Real.exp_add]; ring)
    have hint_rhs := (integrable_exp_abs_gaussianReal 3).const_mul (96 * (2 / δ) ^ 4 * t ^ 4)
    have hint_lhs : IntegrableOn (fun x : ℝ ↦ (Real.exp (t * x - t ^ 2 / 2) - 1) ^ 2)
        (Set.Icc a b)ᶜ (gaussianReal 0 1) := by
      refine ((integrable_sq_rnDeriv_sub_one_of_chiSqDiv_ne_top hchi).2.integrableOn).congr ?_
      filter_upwards [ae_restrict_of_ae (toReal_rnDeriv_gaussianReal_ae t)] with x hx; rw [hx]
    have hset_le : ∫ x in (Set.Icc a b)ᶜ, (Real.exp (t * x - t ^ 2 / 2) - 1) ^ 2 ∂gaussianReal 0 1 ≤
        C_tail * t ^ 4 :=
      ((setIntegral_mono_on hint_lhs hint_rhs.integrableOn measurableSet_Icc.compl hpt).trans
        (setIntegral_le_integral hint_rhs (ae_of_all _ fun _ ↦ by positivity))).trans_eq
        (by rw [integral_const_mul]; dsimp only [C_tail]; ring)
    have ht_sq_lt : t ^ 2 < cTilde / (C_tail + 1) := by
      have hsq := pow_lt_pow_left₀ ht_lt_c ht_pos.le (by norm_num : 2 ≠ 0)
      rwa [Real.sq_sqrt (div_pos hcT0 (by linarith)).le] at hsq
    have hct_lt : C_tail * t ^ 2 < cTilde :=
      (mul_le_mul_of_nonneg_right (by linarith only : C_tail ≤ C_tail + 1) (sq_nonneg t)).trans_lt
        ((lt_div_iff₀' (by linarith only [hC_tail])).mp ht_sq_lt)
    have hchi_ge : t ^ 2 ≤ chiSqDivReal (gaussianReal t 1) (gaussianReal 0 1) := by
      rw [chiSqDivReal_gaussianReal_eq]; linarith only [Real.add_one_le_exp (t ^ 2)]
    have hcompl_eq :
        ∫ x in (Set.Icc a b)ᶜ,
          (((gaussianReal t 1).rnDeriv (gaussianReal 0 1) x).toReal - 1) ^ 2 ∂gaussianReal 0 1 =
          ∫ x in (Set.Icc a b)ᶜ, (Real.exp (t * x - t ^ 2 / 2) - 1) ^ 2 ∂gaussianReal 0 1 := by
      refine setIntegral_congr_ae measurableSet_Icc.compl ?_
      filter_upwards [toReal_rnDeriv_gaussianReal_ae t] with x hx _; rw [hx]
    rw [hcompl_eq]
    have hlt1 : C_tail * t ^ 4 < cTilde * t ^ 2 := by
      rw [show C_tail * t ^ 4 = (C_tail * t ^ 2) * t ^ 2 by ring]
      exact mul_lt_mul_of_pos_right hct_lt (sq_pos_of_ne_zero ht_pos.ne')
    exact (hset_le.trans_lt hlt1).trans_le (mul_le_mul_of_nonneg_left hchi_ge hcT0.le)
  exact ⟨hε, hm, hM, hcT1, hPQ, hchi, measurableSet_Icc, hae_bd, htail_lt⟩

/-- Specialization of `theorem_one_reverse_pinsker` for `g(u) = u ^ 2 - 1` on
`(gaussianReal t 1, gaussianReal 0 1)` with `deltaCoeff` in the lower-bound denominator. -/
theorem gaussianReal_chiSq_le_reverse_pinsker {ε m M cTilde t : ℝ} {S : Set ℝ}
    (hnb : IsInGenQuasiEps ε m M cTilde (gaussianReal t 1) (gaussianReal 0 1) S) :
    Real.sqrt ((Real.exp (t ^ 2) - 1) / deltaCoeff ε (gaussianReal t 1) (gaussianReal 0 1)) ≤
        2 * max m M * ProbabilityTheory.probTvDist (gaussianReal t 1) (gaussianReal 0 1) /
          ((1 - cTilde) * deltaCoeff ε (gaussianReal t 1) (gaussianReal 0 1)) ∧
      Real.sqrt (Real.exp (t ^ 2) - 1) ≤
        2 * max m M * ProbabilityTheory.probTvDist (gaussianReal t 1) (gaussianReal 0 1) /
          ((1 - cTilde) * Real.sqrt (deltaCoeff ε (gaussianReal t 1) (gaussianReal 0 1))) := by
  have h := theorem_one_chiSq_of_isInGenQuasiEps hnb
  rwa [chiSqDivReal_gaussianReal_eq] at h

end LocalGaussianFamily

end Papers.arxiv_2406_00939
