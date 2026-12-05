module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashot V. Kakosyan, Lev B. Klebanov, "On an
   arithmetical property of moments and cumulants", arXiv:2403.11906,
   https://arxiv.org/abs/2403.11906. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_11906/README.md.
-/

public import Papers.arxiv_2403_11906.Defs

import PaperLib.Probability.CharacteristicFunction.AnalyticStrip
import PaperLib.Probability.CharacteristicFunction.CharacteristicMoments.Basic
import PaperLib.RingTheory.PowerSeries.SzegoNaturalBoundary
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Property of Moments (`arxiv-2403.11906`, Sections 1 and 2)

This module formalizes Sections 1 and 2 of Kakosyan and Klebanov, "On an arithmetical property of
moments and cumulants" (arXiv:2403.11906), under standard Lean axioms:

* `eq1_is_special_case_of_eq2`: the remark that characteristic functions of the form (2.1) are
  special cases of (2.2).
* `momentQuotSet_of_eq2`: the Addition to Theorem 2.1 showing that for characteristic functions of
  the form (2.2), `momentQuotSet μ = {1, a, 1 - b}` and `(momentQuotSet μ).ncard ≤ 3`.
* `theorem_2_1`: classification of non-degenerate probability measures with analytic characteristic
  function at zero whose normalized moment set `momentQuotSet μ` is finite, via Szegő's natural
  boundary theorem, strip extension, pole classification at `±i`, degree bounds, and positive
  mixture weight identification.
* `theorem_1_1` / `corollary_2_1`: unconditional classification for non-degenerate probability
  measures with finite moments of all orders.
* Concrete witnesses for `ncard = 1` (`expPosMeasure`), `ncard = 2` (`laplaceMeasure`), and
  sharpness `ncard = 3` (`expMixtureMeasure (1 / 2) (1 / 4)`).
-/

public section

namespace Papers.arxiv_2403_11906

open MeasureTheory ProbabilityTheory Filter Topology PaperLib PaperLib.MeasureTheory
open scoped ENNReal NNReal Polynomial PowerSeries

/-! ### Algebraic reduction and Addition to Theorem 2.1 -/

private theorem one_add_I_mul_ne_zero (t : ℝ) : (1 : ℂ) + Complex.I * (t : ℂ) ≠ 0 := by
  intro h
  have hre := congr_arg Complex.re h
  simp at hre

private theorem one_sub_I_mul_ne_zero (t : ℝ) : (1 : ℂ) - Complex.I * (t : ℂ) ≠ 0 := by
  intro h
  have hre := congr_arg Complex.re h
  simp at hre

private theorem one_add_sq_ne_zero (t : ℝ) : (1 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := by
  exact_mod_cast (by positivity : (0 : ℝ) < 1 + t ^ 2).ne'

/-- Remark in Section 2: characteristic functions of the form `(1 ± i a t) / (1 ± i t)` with
`0 ≤ a ≤ 1` are special cases of `(1 + i a' t + b' t^2) / (1 + t^2)` with nonnegative mixture
weights `b'`, `(1 - a' - b') / 2`, and `(1 + a' - b') / 2`. -/
theorem eq1_is_special_case_of_eq2 {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (∃ a' b' : ℝ, 0 ≤ b' ∧ 0 ≤ (1 - a' - b') / 2 ∧ 0 ≤ (1 + a' - b') / 2 ∧
      ∀ t : ℝ, (1 + Complex.I * a * t) / (1 + Complex.I * t) =
        (1 + Complex.I * a' * t + b' * (t : ℂ) ^ 2) / (1 + (t : ℂ) ^ 2)) ∧
    (∃ a' b' : ℝ, 0 ≤ b' ∧ 0 ≤ (1 - a' - b') / 2 ∧ 0 ≤ (1 + a' - b') / 2 ∧
      ∀ t : ℝ, (1 - Complex.I * a * t) / (1 - Complex.I * t) =
        (1 + Complex.I * a' * t + b' * (t : ℂ) ^ 2) / (1 + (t : ℂ) ^ 2)) := by
  refine ⟨⟨a - 1, a, ha0, by linarith, by linarith, fun t ↦ ?_⟩,
    ⟨1 - a, a, ha0, by linarith, by linarith, fun t ↦ ?_⟩⟩
  · have h1 := one_add_I_mul_ne_zero t
    have h2 := one_add_sq_ne_zero t
    push_cast
    field_simp [h1, h2]
    ring_nf
    simp [Complex.I_sq]
    ring
  · have h1 := one_sub_I_mul_ne_zero t
    have h2 := one_add_sq_ne_zero t
    push_cast
    field_simp [h1, h2]
    ring_nf
    simp [Complex.I_sq]
    ring

/-- **Addition to Theorem 2.1**: If `μ` is a probability measure with characteristic function
`(1 + i a t + b t^2) / (1 + t^2)` and nonnegative mixture weights `b`, `(1 - a - b) / 2`,
`(1 + a - b) / 2`, then `μ_0 / 0! = 1`, `μ_{2k-1} / (2k-1)! = a`, and `μ_{2k} / (2k)! = 1 - b` for
all `k ≥ 1`; hence `momentQuotSet μ = {1, a, 1 - b}` and `(momentQuotSet μ).ncard ≤ 3`. -/
theorem momentQuotSet_of_eq2 {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b : ℝ}
    (hb : 0 ≤ b) (hm : 0 ≤ (1 - a - b) / 2) (hp : 0 ≤ (1 + a - b) / 2)
    (hcf : ∀ t : ℝ, charFun μ t =
      (1 + Complex.I * a * t + b * (t : ℂ) ^ 2) / (1 + (t : ℂ) ^ 2)) :
    (∀ k : ℕ, 1 ≤ k →
      ProbabilityTheory.moment id (2 * k - 1) μ / ((2 * k - 1).factorial : ℝ) = a ∧
      ProbabilityTheory.moment id (2 * k) μ / ((2 * k).factorial : ℝ) = 1 - b) ∧
    momentQuotSet μ = {1, a, 1 - b} ∧
    (momentQuotSet μ).ncard ≤ 3 := by
  have hprob : IsProbabilityMeasure (expMixtureMeasure a b) :=
    isProbabilityMeasure_expMixtureMeasure hb hm hp
  have hμ : μ = expMixtureMeasure a b := by
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    rw [hcf t, charFun_expMixtureMeasure hb hm hp t]
  have hzero : ProbabilityTheory.moment id 0 μ / ((0 : ℕ).factorial : ℝ) = 1 := by
    change (∫ x : ℝ, x ^ 0 ∂μ) / ((0 : ℕ).factorial : ℝ) = 1
    simp
  have hpos : ∀ k : ℕ, 1 ≤ k →
      ProbabilityTheory.moment id (2 * k - 1) μ / ((2 * k - 1).factorial : ℝ) = a ∧
      ProbabilityTheory.moment id (2 * k) μ / ((2 * k).factorial : ℝ) = 1 - b := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [hμ]
    have h1 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
    rw [h1]
    exact ⟨moment_expMixtureMeasure_odd hb hm hp j, moment_expMixtureMeasure_even hb hm hp j⟩
  have hset : momentQuotSet μ = {1, a, 1 - b} := by
    ext y
    simp only [mem_momentQuotSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨m, rfl⟩
      rcases eq_or_ne m 0 with rfl | hm0
      · exact Or.inl hzero
      · rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨j, rfl⟩
        · have hk1 : 1 ≤ k := by omega
          have hm2 : m = 2 * k := by omega
          rw [hm2]
          exact Or.inr (Or.inr (hpos k hk1).2)
        · have hodd : 2 * j + 1 = 2 * (j + 1) - 1 := by omega
          rw [hodd]
          exact Or.inr (Or.inl (hpos (j + 1) (Nat.succ_pos j)).1)
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, hzero⟩
      · exact ⟨1, by simpa using (hpos 1 le_rfl).1⟩
      · exact ⟨2, by simpa using (hpos 1 le_rfl).2⟩
  have hcard : (momentQuotSet μ).ncard ≤ 3 := by
    rw [hset]
    calc
      ({1, a, 1 - b} : Set ℝ).ncard ≤ ({a, 1 - b} : Set ℝ).ncard + 1 := Set.ncard_insert_le _ _
      _ ≤ ({1 - b} : Set ℝ).ncard + 1 + 1 := by gcongr; exact Set.ncard_insert_le _ _
      _ = 3 := by simp
  exact ⟨hpos, hset, hcard⟩

/-! ### Strip analyticity and Szegő identity from finite normalized moments -/

private theorem contDiffAt_top_charFun_zero_of_isAnalytic {μ : Measure ℝ} {r : ℝ}
    (hanal : IsAnalyticCharFunAtZero μ r) :
    ContDiffAt ℝ (⊤ : ℕ∞) (charFun μ) 0 := by
  rcases (isAnalyticCharFunAtZero_iff μ r).mp hanal with ⟨hr, F, hF, hagree⟩
  have hF0 : AnalyticAt ℂ F 0 := hF 0 (Metric.mem_ball_self hr)
  have hF_diff : ContDiffAt ℝ (⊤ : ℕ∞) F (Complex.ofRealCLM 0) := by
    simpa using (hF0.contDiffAt (n := (⊤ : ℕ∞))).restrict_scalars ℝ
  have hcomp : ContDiffAt ℝ (⊤ : ℕ∞) (F ∘ Complex.ofRealCLM) 0 :=
    hF_diff.comp (0 : ℝ) (Complex.ofRealCLM.contDiff.contDiffAt (n := (⊤ : ℕ∞)))
  have hev : (F ∘ Complex.ofRealCLM) =ᶠ[𝓝 (0 : ℝ)] charFun μ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with t ht
    exact hagree t (by simpa [Real.dist_eq] using ht)
  exact hcomp.congr_of_eventuallyEq hev.symm

private theorem iteratedDeriv_eq_iteratedDeriv_charFun_of_ball {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r) {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 r))
    (hagree : ∀ t : ℝ, |t| < r → F (t : ℂ) = charFun μ t) :
    ∀ m : ℕ, ∀ t : ℝ, |t| < r → iteratedDeriv m F (t : ℂ) = iteratedDeriv m (charFun μ) t := by
  have hcont0 : ContDiffAt ℝ (⊤ : ℕ∞) (charFun μ) 0 :=
    contDiffAt_top_charFun_zero_of_isAnalytic
      ((isAnalyticCharFunAtZero_iff μ r).mpr ⟨hr, F, hF, hagree⟩)
  have hcont : ContDiff ℝ (⊤ : ℕ∞) (charFun μ) :=
    contDiff_charFun_of_contDiffAt_top_zero hcont0
  intro m
  induction m with
  | zero =>
    intro t ht
    simpa [iteratedDeriv_zero] using hagree t ht
  | succ m ih =>
    intro t ht
    have htB : (t : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      simpa [Metric.mem_ball, Complex.dist_eq, Complex.norm_real] using ht
    have hdiffC : DifferentiableAt ℂ (iteratedDeriv m F) (t : ℂ) := by
      rw [iteratedDeriv_eq_iterate]
      exact (hF.iterated_deriv m (t : ℂ) htB).differentiableAt
    have hdiffR : DifferentiableAt ℝ (iteratedDeriv m (charFun μ)) t :=
      (hcont.differentiable_iteratedDeriv m
        (by norm_cast; exact WithTop.coe_lt_top m)).differentiableAt
    have hdC : HasDerivAt (fun s : ℝ ↦ iteratedDeriv m F (s : ℂ))
        (deriv (iteratedDeriv m F) (t : ℂ)) t :=
      hdiffC.hasDerivAt.comp_ofReal
    have hdR : HasDerivAt (iteratedDeriv m (charFun μ))
        (deriv (iteratedDeriv m (charFun μ)) t) t :=
      hdiffR.hasDerivAt
    have hev : (fun s : ℝ ↦ iteratedDeriv m F (s : ℂ)) =ᶠ[𝓝 t]
        iteratedDeriv m (charFun μ) := by
      filter_upwards [isOpen_Ioo.eventually_mem (abs_lt.mp ht)] with s hs
      exact ih s (abs_lt.mpr hs)
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    exact (hdC.congr_of_eventuallyEq hev.symm).unique hdR

private theorem Ioo_neg_one_one_subset_integrableExpSet_of_finite_momentQuotSet
    {μ : Measure ℝ} (hmom : HasAllFiniteMoments μ)
    (hfin : (momentQuotSet μ).Finite) :
    Set.Ioo (-1 : ℝ) 1 ⊆ ProbabilityTheory.integrableExpSet id μ := by
  have hmom' : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ := (hasAllFiniteMoments_iff μ).mp hmom
  have hbd_set : Bornology.IsBounded (momentQuotSet μ) := hfin.isBounded
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)] at hbd_set
  obtain ⟨M₀, hM₀⟩ := hbd_set
  set M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  have hmom_bd : ∀ k : ℕ, ∫ x : ℝ, x ^ (2 * k) ∂μ ≤ M * ((2 * k).factorial : ℝ) := by
    intro k
    have hmem : ProbabilityTheory.moment id (2 * k) μ / ((2 * k).factorial : ℝ) ∈
        Metric.closedBall (0 : ℝ) M₀ :=
      hM₀ ((mem_momentQuotSet_iff μ _).mpr ⟨2 * k, rfl⟩)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    have hle : |ProbabilityTheory.moment id (2 * k) μ / ((2 * k).factorial : ℝ)| ≤ M :=
      hmem.trans (le_max_left M₀ 0)
    have hfac_pos : (0 : ℝ) < ((2 * k).factorial : ℝ) := by positivity
    have hdiv : (∫ x : ℝ, x ^ (2 * k) ∂μ) / ((2 * k).factorial : ℝ) ≤ M :=
      le_trans (le_abs_self _) hle
    exact (div_le_iff₀ hfac_pos).mp hdiv
  intro y hy
  have hy_abs : |y| < 1 := abs_lt.mpr hy
  set a : ℝ := |y|
  have ha_nonneg : 0 ≤ a := abs_nonneg y
  have hterm_bd : ∀ k : ℕ,
      ∫⁻ x : ℝ, ENNReal.ofReal ((a * x) ^ (2 * k) / ((2 * k).factorial : ℝ)) ∂μ ≤
        ENNReal.ofReal (M * a ^ (2 * k)) := by
    intro k
    have hrew : ∀ x : ℝ, (a * x) ^ (2 * k) / ((2 * k).factorial : ℝ) =
        (a ^ (2 * k) / ((2 * k).factorial : ℝ)) * x ^ (2 * k) := fun x ↦ by
      rw [mul_pow, div_mul_eq_mul_div]
    simp_rw [hrew]
    have hint : Integrable
        (fun x : ℝ ↦ (a ^ (2 * k) / ((2 * k).factorial : ℝ)) * x ^ (2 * k)) μ :=
      (hmom' (2 * k)).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun x ↦
        mul_nonneg (by positivity) ((even_two.mul_right k).pow_nonneg x))]
    apply ENNReal.ofReal_le_ofReal
    rw [integral_const_mul]
    have hfac_pos : (0 : ℝ) < ((2 * k).factorial : ℝ) := by positivity
    calc
      a ^ (2 * k) / ((2 * k).factorial : ℝ) * ∫ x : ℝ, x ^ (2 * k) ∂μ
          ≤ a ^ (2 * k) / ((2 * k).factorial : ℝ) * (M * ((2 * k).factorial : ℝ)) := by
            gcongr
            exact hmom_bd k
      _ = M * a ^ (2 * k) := by
            field_simp [hfac_pos.ne']
  have hcosh_eq : ∀ x : ℝ,
      ENNReal.ofReal (Real.cosh (a * x)) =
        ∑' k : ℕ, ENNReal.ofReal ((a * x) ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
    intro x
    have hsum := Real.hasSum_cosh (a * x)
    have hnonneg : ∀ k : ℕ, 0 ≤ (a * x) ^ (2 * k) / ((2 * k).factorial : ℝ) := fun k ↦
      div_nonneg ((even_two.mul_right k).pow_nonneg (a * x)) (by positivity)
    rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnonneg hsum.summable]
  have hgeom_summable : Summable (fun k : ℕ ↦ M * a ^ (2 * k)) := by
    have hq_nonneg : 0 ≤ a ^ 2 := sq_nonneg a
    have hq_lt : a ^ 2 < 1 := by nlinarith
    have hpow : (fun k : ℕ ↦ M * a ^ (2 * k)) = fun k : ℕ ↦ M * (a ^ 2) ^ k := by
      ext k; rw [pow_mul]
    rw [hpow]
    exact (summable_geometric_of_lt_one hq_nonneg hq_lt).mul_left M
  have hcosh_lt_top : ∫⁻ x : ℝ, ENNReal.ofReal (Real.cosh (a * x)) ∂μ < ⊤ := by
    calc
      ∫⁻ x : ℝ, ENNReal.ofReal (Real.cosh (a * x)) ∂μ
          = ∫⁻ x : ℝ, ∑' k : ℕ,
              ENNReal.ofReal ((a * x) ^ (2 * k) / ((2 * k).factorial : ℝ)) ∂μ := by
            simp_rw [hcosh_eq]
      _ = ∑' k : ℕ,
            ∫⁻ x : ℝ, ENNReal.ofReal ((a * x) ^ (2 * k) / ((2 * k).factorial : ℝ)) ∂μ := by
            refine lintegral_tsum fun k ↦ ?_
            exact (Measurable.ennreal_ofReal (by fun_prop)).aemeasurable
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (M * a ^ (2 * k)) :=
            tsum_le_tsum hterm_bd
      _ = ENNReal.ofReal (∑' k : ℕ, M * a ^ (2 * k)) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hgeom_summable).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  change Integrable (fun x : ℝ ↦ Real.exp (y * x)) μ
  refine ⟨(Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x ↦ (Real.exp_pos _).le)]
  have hexp_le : ∀ x : ℝ,
      ENNReal.ofReal (Real.exp (y * x)) ≤
        ENNReal.ofReal 2 * ENNReal.ofReal (Real.cosh (a * x)) := by
    intro x
    rw [← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.cosh_eq]
    have hmul_le : y * x ≤ a * |x| := by
      calc
        y * x ≤ |y * x| := le_abs_self (y * x)
        _ = a * |x| := abs_mul y x
    have h1 : Real.exp (y * x) ≤ Real.exp (a * |x|) := Real.exp_le_exp.mpr hmul_le
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx] at h1
      linarith [Real.exp_pos (-(a * x))]
    · rw [abs_of_neg hx, mul_neg] at h1
      linarith [Real.exp_pos (a * x)]
  calc
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (y * x)) ∂μ
        ≤ ∫⁻ x : ℝ, ENNReal.ofReal 2 * ENNReal.ofReal (Real.cosh (a * x)) ∂μ :=
          lintegral_mono hexp_le
    _ = ENNReal.ofReal 2 * ∫⁻ x : ℝ, ENNReal.ofReal (Real.cosh (a * x)) ∂μ :=
          lintegral_const_mul _ (Measurable.ennreal_ofReal (by fun_prop))
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hcosh_lt_top

private theorem complex_I_pow_mem_four (k : ℕ) :
    Complex.I ^ k ∈ ({1, Complex.I, -1, -Complex.I} : Set ℂ) := by
  have hmod : Complex.I ^ k = Complex.I ^ (k % 4) := by
    conv_lhs => rw [← Nat.div_add_mod k 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
  rw [hmod]
  have hlt : k % 4 < 4 := Nat.mod_lt k (by norm_num)
  interval_cases (k % 4) <;> simp [pow_succ]

private theorem eq_dirac_zero_of_even_moment_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {k : ℕ} (hint : Integrable (fun x : ℝ ↦ x ^ (2 * k)) μ)
    (h0 : ∫ x : ℝ, x ^ (2 * k) ∂μ = 0) : μ = Measure.dirac 0 := by
  have hae_pow : (fun x : ℝ ↦ x ^ (2 * k)) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ (even_two.mul_right k).pow_nonneg x) hint).mp h0
  have hae_zero : ∀ᵐ x : ℝ ∂μ, x = 0 := by
    filter_upwards [hae_pow] with x hx
    exact eq_zero_of_pow_eq_zero hx
  have hcompl : μ ({0}ᶜ : Set ℝ) = 0 := by
    rw [ae_iff] at hae_zero
    exact hae_zero
  ext s hs
  have hdisj : μ s = μ (s ∩ {0}) + μ (s ∩ {0}ᶜ) := by
    rw [← measure_union (Disjoint.mono Set.inter_subset_right Set.inter_subset_right
      disjoint_compl_right) (hs.inter (measurableSet_singleton 0).compl),
      Set.inter_union_compl]
  have hzero_compl : μ (s ∩ {0}ᶜ) = 0 := measure_mono_null Set.inter_subset_right hcompl
  rw [hdisj, hzero_compl, add_zero, Measure.dirac_apply' (0 : ℝ) hs]
  by_cases h0s : (0 : ℝ) ∈ s
  · rw [Set.indicator_of_mem h0s, Pi.one_apply]
    have hinter : s ∩ {0} = {0} := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr h0s)
    rw [hinter]
    have huniv : μ ({0} : Set ℝ) + μ ({0}ᶜ : Set ℝ) = 1 := by
      rw [← measure_union disjoint_compl_right (measurableSet_singleton 0).compl,
        Set.union_compl_self, measure_univ]
    rw [hcompl, add_zero] at huniv
    exact huniv
  · rw [Set.indicator_of_notMem h0s]
    have hinter : s ∩ {0} = ∅ := Set.inter_singleton_eq_empty.mpr h0s
    rw [hinter, measure_empty]

private theorem szego_identity_on_strip {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hnd : IsNonDegenerate μ) (hmom : HasAllFiniteMoments μ)
    (hfin : (momentQuotSet μ).Finite) :
    ∃ (P₀ : Polynomial ℂ) (m : ℕ), 0 < m ∧
      ∀ z : ℂ, |z.im| < 1 →
        (1 - z ^ m) * ProbabilityTheory.complexMGF id μ (Complex.I * z) = P₀.eval z := by
  have hsub : Set.Ioo (-1 : ℝ) 1 ⊆ ProbabilityTheory.integrableExpSet id μ :=
    Ioo_neg_one_one_subset_integrableExpSet_of_finite_momentQuotSet hmom hfin
  let G : ℂ → ℂ := fun z ↦ ProbabilityTheory.complexMGF id μ (Complex.I * z)
  let S : Set ℂ := {z : ℂ | |z.im| < 1}
  have hG_strip : AnalyticOnNhd ℂ G S :=
    analyticOnNhd_complexMGF_I_mul_strip hsub
  have hball_sub : Metric.ball (0 : ℂ) 1 ⊆ S := by
    intro z hz
    have hnorm : ‖z‖ < 1 := by simpa [Metric.mem_ball, Complex.dist_eq] using hz
    exact lt_of_le_of_lt (Complex.abs_im_le_norm z) hnorm
  have hG_ball : AnalyticOnNhd ℂ G (Metric.ball 0 1) := hG_strip.mono hball_sub
  have hG_real : ∀ t : ℝ, G (t : ℂ) = charFun μ t := fun t ↦ complexMGF_I_mul_ofReal μ t
  have hcont0 : ContDiffAt ℝ (⊤ : ℕ∞) (charFun μ) 0 :=
    contDiffAt_top_charFun_zero_of_isAnalytic
      ((isAnalyticCharFunAtZero_iff μ 1).mpr
        ⟨zero_lt_one, G, hG_ball, fun t _ ↦ hG_real t⟩)
  let f_ps : ℂ⟦X⟧ := PowerSeries.mk fun k : ℕ ↦
    Complex.I ^ k * ((ProbabilityTheory.moment id k μ / (k.factorial : ℝ) : ℝ) : ℂ)
  have hfin_ps : (Set.range (fun k : ℕ ↦ PowerSeries.coeff k f_ps)).Finite := by
    have hsub_range : Set.range (fun k : ℕ ↦ PowerSeries.coeff k f_ps) ⊆
        (fun p : ℂ × ℝ ↦ p.1 * (p.2 : ℂ)) ''
          (({1, Complex.I, -1, -Complex.I} : Set ℂ) ×ˢ momentQuotSet μ) := by
      rintro _ ⟨k, rfl⟩
      refine ⟨(Complex.I ^ k, ProbabilityTheory.moment id k μ / (k.factorial : ℝ)),
        ⟨complex_I_pow_mem_four k, (mem_momentQuotSet_iff μ _).mpr ⟨k, rfl⟩⟩, ?_⟩
      simp [f_ps]
    have hfour : ({1, Complex.I, -1, -Complex.I} : Set ℂ).Finite := by
      simp
    exact ((hfour.prod hfin).image _).subset hsub_range
  have hG_eq_evalSeries : ∀ z ∈ Metric.ball (0 : ℂ) 1, G z = f_ps.evalSeries z := by
    intro z hz
    have htaylor := Complex.taylorSeries_eq_on_ball' hz hG_ball.differentiableOn
    rw [PowerSeries.evalSeries_def, ← htaylor]
    congr 1
    ext k
    have hdk : iteratedDeriv k G 0 = iteratedDeriv k (charFun μ) 0 := by
      simpa using iteratedDeriv_eq_iteratedDeriv_charFun_of_ball zero_lt_one hG_ball
        (fun t _ ↦ hG_real t) k 0 (by simp)
    rw [hdk, iteratedDeriv_charFun_zero_of_contDiffAt_top hcont0 k, sub_zero]
    simp only [f_ps, PowerSeries.coeff_mk]
    have hmom_eq : ProbabilityTheory.moment id k μ = ∫ x : ℝ, x ^ k ∂μ := rfl
    rw [hmom_eq]
    push_cast
    ring
  have hS_open : IsOpen S :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hcont_one : f_ps.HasAnalyticContinuationAt 1 1 := by
    rw [PowerSeries.hasAnalyticContinuationAt_def]
    refine ⟨S, G, hS_open, by simp [S], hG_strip, fun z hz ↦ hG_eq_evalSeries z hz.2⟩
  obtain ⟨P₀, m, hm, hmul⟩ :=
    PowerSeries.szego_exists_poly_one_sub_X_pow_mul hfin_ps (by simp) hcont_one
  have hnot_ev_zero : ∀ N : ℕ, ∃ n ≥ N, PowerSeries.coeff n f_ps ≠ 0 := by
    intro N
    refine ⟨2 * (N + 1), by omega, ?_⟩
    simp only [f_ps, PowerSeries.coeff_mk]
    intro h0
    have hI : Complex.I ^ (2 * (N + 1)) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
    have hq0 : ((ProbabilityTheory.moment id (2 * (N + 1)) μ /
        ((2 * (N + 1)).factorial : ℝ) : ℝ) : ℂ) = 0 := (mul_eq_zero.mp h0).resolve_left hI
    have hq0' : ProbabilityTheory.moment id (2 * (N + 1)) μ /
        ((2 * (N + 1)).factorial : ℝ) = 0 := Complex.ofReal_eq_zero.mp hq0
    have hfac : ((2 * (N + 1)).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hm0 : ∫ x : ℝ, x ^ (2 * (N + 1)) ∂μ = 0 := (div_eq_zero_iff.mp hq0').resolve_right hfac
    exact (isNonDegenerate_iff μ).mp hnd 0
      (eq_dirac_zero_of_even_moment_zero
        ((hasAllFiniteMoments_iff μ).mp hmom (2 * (N + 1))) hm0)
  have hrad : f_ps.HasConvergenceRadius 1 :=
    PowerSeries.hasConvergenceRadius_one_of_finite_range_coeff_of_not_eventually_zero
      hfin_ps hnot_ev_zero
  have hball_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 - z ^ m) * G z = P₀.eval z := by
    intro z hz
    have hnorm : ‖z‖ < 1 := by simpa [Metric.mem_ball, Complex.dist_eq] using hz
    rw [hG_eq_evalSeries z hz]
    simpa using hrad.evalSeries_eq_of_poly_mul hmul hnorm
  have hS_conv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    change |x.im| < 1 at hx
    change |y.im| < 1 at hy
    change |(a • x + b • y).im| < 1
    have him : (a • x + b • y).im = a * x.im + b * y.im := by
      simp [Complex.add_im, Complex.real_smul]
    rw [him]
    calc
      |a * x.im + b * y.im| ≤ |a * x.im| + |b * y.im| := abs_add_le _ _
      _ = a * |x.im| + b * |y.im| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * 1 + b * 1 := by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1
          simpa using hy
        · have h1 : a * |x.im| < a * 1 := mul_lt_mul_of_pos_left hx ha_pos
          have h2 : b * |y.im| ≤ b * 1 := mul_le_mul_of_nonneg_left (le_of_lt hy) hb
          linarith
      _ = 1 := by linarith
  have hH1 : AnalyticOnNhd ℂ (fun z : ℂ ↦ (1 - z ^ m) * G z) S :=
    ((analyticOnNhd_const.sub (analyticOnNhd_id.pow m)).mul hG_strip)
  have hH2 : AnalyticOnNhd ℂ (fun z : ℂ ↦ P₀.eval z) S := by
    have heq : (fun z : ℂ ↦ P₀.eval z) =
        ∑ k ∈ Finset.range (P₀.natDegree + 1),
          fun z : ℂ ↦ P₀.coeff k * ((fun w : ℂ ↦ w) ^ k) z := by
      ext z
      rw [Finset.sum_apply, Polynomial.eval_eq_sum_range]
      simp
    rw [heq]
    exact Finset.analyticOnNhd_sum _ fun k _ ↦ analyticOnNhd_const.mul (analyticOnNhd_id.pow k)
  have hev0 : (fun z : ℂ ↦ (1 - z ^ m) * G z) =ᶠ[𝓝 (0 : ℂ)] fun z : ℂ ↦ P₀.eval z := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
    exact hball_eq z hz
  have hEqOn : Set.EqOn (fun z : ℂ ↦ (1 - z ^ m) * G z) (fun z : ℂ ↦ P₀.eval z) S :=
    hH1.eqOn_of_preconnected_of_eventuallyEq hH2 hS_conv.isPreconnected (by simp [S]) hev0
  exact ⟨P₀, m, hm, fun z hz ↦ hEqOn hz⟩

/-! ### Pole classification via factorization of `1 - X ^ m` -/

private theorem multiset_eq_of_nodup {α : Type*} {s t : Multiset α}
    (hs : s.Nodup) (ht : t.Nodup) (h : ∀ a, a ∈ s ↔ a ∈ t) : s = t := by
  classical
  ext a
  by_cases ha : a ∈ s
  · rw [Multiset.count_eq_one_of_mem hs ha, Multiset.count_eq_one_of_mem ht ((h a).mp ha)]
  · rw [Multiset.count_eq_zero_of_notMem ha, Multiset.count_eq_zero_of_notMem (mt (h a).mpr ha)]

private theorem prod_linear_dvd_of_eval_zero {s : Multiset ℂ} {P : Polynomial ℂ}
    (hnodup : s.Nodup) (hzero : ∀ a ∈ s, P.eval a = 0) :
    (s.map fun a ↦ Polynomial.X - Polynomial.C a).prod ∣ P := by
  induction s using Multiset.induction_on generalizing P with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.nodup_cons] at hnodup
    obtain ⟨ha_notMem, ht_nodup⟩ := hnodup
    have ht_zero : ∀ b ∈ t, P.eval b = 0 := fun b hb ↦ hzero b (Multiset.mem_cons_of_mem hb)
    obtain ⟨Q, hQ⟩ := ih ht_nodup ht_zero
    have ha_eval : P.eval a = 0 := hzero a (Multiset.mem_cons_self a t)
    rw [hQ, Polynomial.eval_mul, Polynomial.eval_multiset_prod] at ha_eval
    have hprod_ne : ((t.map fun b ↦ Polynomial.X - Polynomial.C b).map
        (Polynomial.eval a)).prod ≠ 0 := by
      refine Multiset.prod_ne_zero fun h0 ↦ ?_
      rw [Multiset.mem_map] at h0
      obtain ⟨p, hp, hpeval⟩ := h0
      rw [Multiset.mem_map] at hp
      obtain ⟨b, hb, rfl⟩ := hp
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hpeval
      subst hpeval
      exact ha_notMem hb
    have hQ_zero : Q.eval a = 0 := (mul_eq_zero.mp ha_eval).resolve_left hprod_ne
    obtain ⟨R, hR⟩ := Polynomial.dvd_iff_isRoot.mpr hQ_zero
    refine ⟨R, ?_⟩
    rw [Multiset.map_cons, Multiset.prod_cons, hQ, hR]
    ring

private theorem root_one_sub_X_pow_im_lt_one {m : ℕ} (hm : 0 < m) {a : ℂ}
    (hroot : (1 - Polynomial.X ^ m : Polynomial ℂ).eval a = 0)
    (hneI : a ≠ Complex.I) (hneNegI : a ≠ -Complex.I) : |a.im| < 1 := by
  have ham : a ^ m = 1 := by
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
      sub_eq_zero] at hroot
    exact hroot.symm
  have hnorm_pow : ‖a‖ ^ m = 1 := by
    rw [← norm_pow, ham, norm_one]
  have hnorm : ‖a‖ = 1 := by
    rcases lt_trichotomy ‖a‖ 1 with hlt | heq | hgt
    · exact absurd hnorm_pow (ne_of_lt (pow_lt_one₀ (norm_nonneg a) hlt hm.ne'))
    · exact heq
    · exact absurd hnorm_pow (ne_of_gt (one_lt_pow₀ hgt hm.ne'))
  have hsq : a.re ^ 2 + a.im ^ 2 = 1 := by
    have hns : Complex.normSq a = ‖a‖ ^ 2 := Complex.normSq_eq_norm_sq a
    rw [Complex.normSq_apply, hnorm, one_pow] at hns
    nlinarith
  have him_le : |a.im| ≤ 1 := by
    nlinarith [sq_abs a.im, sq_nonneg a.re, abs_nonneg a.im]
  rcases lt_or_eq_of_le him_le with hlt | heq
  · exact hlt
  · exfalso
    have him_sq : a.im ^ 2 = 1 := by
      have := sq_abs a.im
      rw [heq] at this
      linarith
    have hre0 : a.re = 0 := by nlinarith
    rcases eq_or_eq_neg_of_abs_eq heq with him1 | himNeg1
    · exact hneI (Complex.ext (by simp [hre0]) (by simp [him1]))
    · exact hneNegI (Complex.ext (by simp [hre0]) (by simp [himNeg1]))

private theorem roots_nodup_one_sub_X_pow {m : ℕ} (hm : 0 < m) :
    (1 - Polynomial.X ^ m : Polynomial ℂ).roots.Nodup := by
  set D : Polynomial ℂ := 1 - Polynomial.X ^ m
  have hD_ne : D ≠ 0 := by
    intro h0
    have h := congr_arg (Polynomial.eval (0 : ℂ)) h0
    simp [D, zero_pow hm.ne'] at h
  rw [Multiset.nodup_iff_count_le_one]
  intro a
  rw [Polynomial.count_roots, Polynomial.rootMultiplicity_le_iff hD_ne]
  rintro ⟨Q, hQ⟩
  have ha_root : D.eval a = 0 := by
    rw [hQ]
    simp
  have ham : a ^ m = 1 := by
    simp only [D, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
      sub_eq_zero] at ha_root
    exact ha_root.symm
  have ha_ne : a ≠ 0 := by
    intro h0
    subst h0
    rw [zero_pow hm.ne'] at ham
    exact zero_ne_one ham
  have hderiv := congr_arg (fun p : Polynomial ℂ ↦ (Polynomial.derivative p).eval a) hQ
  have hderiv_lhs : (Polynomial.derivative D).eval a = -((m : ℂ) * a ^ (m - 1)) := by
    simp [D, Polynomial.derivative_pow]
  have hderiv_rhs :
      (Polynomial.derivative ((Polynomial.X - Polynomial.C a) ^ 2 * Q)).eval a = 0 := by
    simp [Polynomial.derivative_mul, Polynomial.derivative_pow]
  rw [hderiv_lhs, hderiv_rhs] at hderiv
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hpow_ne : a ^ (m - 1) ≠ 0 := pow_ne_zero _ ha_ne
  exact (neg_ne_zero.mpr (mul_ne_zero hm_ne hpow_ne)) hderiv

private theorem pole_classification {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {P₀ : Polynomial ℂ} {m : ℕ} (hm : 0 < m)
    (hstrip : ∀ z : ℂ, |z.im| < 1 →
      (1 - z ^ m) * ProbabilityTheory.complexMGF id μ (Complex.I * z) = P₀.eval z) :
    (∃ P : Polynomial ℂ, ∀ t : ℝ, charFun μ t = P.eval (t : ℂ)) ∨
    (∃ P : Polynomial ℂ, ∀ t : ℝ, charFun μ t = P.eval (t : ℂ) / (1 + Complex.I * t)) ∨
    (∃ P : Polynomial ℂ, ∀ t : ℝ, charFun μ t = P.eval (t : ℂ) / (1 - Complex.I * t)) ∨
    (∃ P : Polynomial ℂ, ∀ t : ℝ, charFun μ t = P.eval (t : ℂ) / (1 + (t : ℂ) ^ 2)) := by
  classical
  set D : Polynomial ℂ := 1 - Polynomial.X ^ m
  have hD_ne : D ≠ 0 := by
    intro h0
    have h := congr_arg (Polynomial.eval (0 : ℂ)) h0
    simp [D, zero_pow hm.ne'] at h
  have hD_nodup : D.roots.Nodup := roots_nodup_one_sub_X_pow hm
  have hD_splits : D.Splits := by
    simpa [Polynomial.map_id] using IsAlgClosed.splits_domain (f := RingHom.id ℂ) D
  have hD_prod : D = Polynomial.C D.leadingCoeff *
      (D.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod :=
    hD_splits.eq_prod_roots
  let pI : ℂ → Prop := fun a ↦ a = Complex.I ∨ a = -Complex.I
  set sR : Multiset ℂ := D.roots.filter pI
  set sQ : Multiset ℂ := D.roots.filter (fun a ↦ ¬ pI a)
  set R : Polynomial ℂ :=
    Polynomial.C D.leadingCoeff * (sR.map fun a ↦ Polynomial.X - Polynomial.C a).prod
  set Q : Polynomial ℂ := (sQ.map fun a ↦ Polynomial.X - Polynomial.C a).prod
  have hD_eq : D = R * Q := by
    have hsplit : sR + sQ = D.roots := Multiset.filter_add_not pI D.roots
    calc
      D = Polynomial.C D.leadingCoeff *
            ((sR + sQ).map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
          rw [hsplit]; exact hD_prod
      _ = R * Q := by
          rw [Multiset.map_add, Multiset.prod_add, mul_assoc]
  have hsQ_nodup : sQ.Nodup := hD_nodup.filter _
  have hsQ_zero : ∀ a ∈ sQ, P₀.eval a = 0 := by
    intro a ha
    rw [Multiset.mem_filter] at ha
    obtain ⟨ha_root, ha_notI⟩ := ha
    have hDa : D.eval a = 0 := (Polynomial.mem_roots hD_ne).mp ha_root
    have hneI : a ≠ Complex.I := fun h ↦ ha_notI (Or.inl h)
    have hneNegI : a ≠ -Complex.I := fun h ↦ ha_notI (Or.inr h)
    have him : |a.im| < 1 := root_one_sub_X_pow_im_lt_one hm hDa hneI hneNegI
    have heq := hstrip a him
    have h1a : 1 - a ^ m = 0 := by simpa [D] using hDa
    rw [h1a, zero_mul] at heq
    exact heq.symm
  obtain ⟨P₁, hP₀⟩ := prod_linear_dvd_of_eval_zero hsQ_nodup hsQ_zero
  change P₀ = Q * P₁ at hP₀
  have hQ_ne : Q ≠ 0 := by
    refine Multiset.prod_ne_zero fun h0 ↦ ?_
    rw [Multiset.mem_map] at h0
    obtain ⟨a, _, ha⟩ := h0
    exact Polynomial.X_sub_C_ne_zero a ha
  have hR_real_eq : ∀ t : ℝ, R.eval (t : ℂ) * charFun μ t = P₁.eval (t : ℂ) := by
    have hcont1 : Continuous (fun t : ℝ ↦ R.eval (t : ℂ) * charFun μ t) :=
      (R.continuous.comp Complex.continuous_ofReal).mul continuous_charFun
    have hcont2 : Continuous (fun t : ℝ ↦ P₁.eval (t : ℂ)) :=
      P₁.continuous.comp Complex.continuous_ofReal
    have hEq_ne : ∀ t : ℝ, Q.eval (t : ℂ) ≠ 0 →
        R.eval (t : ℂ) * charFun μ t = P₁.eval (t : ℂ) := by
      intro t hQt
      have hst := hstrip (t : ℂ) (by simp)
      rw [complexMGF_I_mul_ofReal] at hst
      have hDt : D.eval (t : ℂ) = 1 - (t : ℂ) ^ m := by simp [D]
      have hst' : (R.eval (t : ℂ) * Q.eval (t : ℂ)) * charFun μ t =
          Q.eval (t : ℂ) * P₁.eval (t : ℂ) := by
        calc
          (R.eval (t : ℂ) * Q.eval (t : ℂ)) * charFun μ t
              = D.eval (t : ℂ) * charFun μ t := by rw [← Polynomial.eval_mul, ← hD_eq]
          _ = (1 - (t : ℂ) ^ m) * charFun μ t := by rw [hDt]
          _ = P₀.eval (t : ℂ) := hst
          _ = Q.eval (t : ℂ) * P₁.eval (t : ℂ) := by rw [hP₀, Polynomial.eval_mul]
      have hmul' : Q.eval (t : ℂ) * (R.eval (t : ℂ) * charFun μ t) =
          Q.eval (t : ℂ) * P₁.eval (t : ℂ) := by
        linear_combination hst'
      exact mul_left_cancel₀ hQt hmul'
    have hdense : Dense {t : ℝ | Q.eval (t : ℂ) ≠ 0} := by
      rw [Metric.dense_iff]
      intro x r hr
      by_contra hnone
      rw [Set.not_nonempty_iff_eq_empty] at hnone
      have hsub : Set.Ioo (x - r) (x + r) ⊆
          (fun t : ℝ ↦ (t : ℂ)) ⁻¹' (Q.roots.toFinset : Set ℂ) := by
        intro t ht
        have hdist : t ∈ Metric.ball x r := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hQt : Q.eval (t : ℂ) = 0 := by
          by_contra hne
          have hmem : t ∈ Metric.ball x r ∩ {s : ℝ | Q.eval (s : ℂ) ≠ 0} := ⟨hdist, hne⟩
          rw [hnone] at hmem
          exact hmem
        simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset,
          Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
        exact hQt
      have hinf : (Set.Ioo (x - r) (x + r)).Infinite := Set.Ioo_infinite (by linarith)
      have hfin_pre : ((fun t : ℝ ↦ (t : ℂ)) ⁻¹' (Q.roots.toFinset : Set ℂ)).Finite :=
        (Finset.finite_toSet _).preimage Complex.ofReal_injective.injOn
      exact hinf (hfin_pre.subset hsub)
    intro t
    exact congrFun (hcont1.ext_on hdense hcont2 fun s hs ↦ hEq_ne s hs) t
  have hc_ne : D.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hD_ne
  have hsR_nodup : sR.Nodup := hD_nodup.filter _
  have hsR_sub : ∀ a ∈ sR, a = Complex.I ∨ a = -Complex.I := fun a ha ↦
    (Multiset.mem_filter.mp ha).2
  have hI_ne_negI : (Complex.I : ℂ) ≠ -Complex.I := by
    intro h
    have him := congr_arg Complex.im h
    norm_num at him
  by_cases hI : Complex.I ∈ sR <;> by_cases hNegI : -Complex.I ∈ sR
  · -- Both `I` and `-I` are roots: `R = C c * (1 + X^2)`
    have hsR_eq : sR = Complex.I ::ₘ {-Complex.I} := by
      have hpair_nodup : (Complex.I ::ₘ ({-Complex.I} : Multiset ℂ)).Nodup :=
        Multiset.nodup_cons.mpr ⟨by simpa using hI_ne_negI, Multiset.nodup_singleton _⟩
      refine multiset_eq_of_nodup hsR_nodup hpair_nodup fun a ↦ ?_
      simp only [Multiset.mem_cons, Multiset.mem_singleton]
      constructor
      · exact hsR_sub a
      · rintro (rfl | rfl) <;> assumption
    refine Or.inr (Or.inr (Or.inr ⟨Polynomial.C D.leadingCoeff⁻¹ * P₁, fun t ↦ ?_⟩))
    have hRt : R.eval (t : ℂ) = D.leadingCoeff * (1 + (t : ℂ) ^ 2) := by
      change (Polynomial.C D.leadingCoeff *
        (sR.map fun a ↦ Polynomial.X - Polynomial.C a).prod).eval (t : ℂ) = _
      rw [hsR_eq]
      simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
        Multiset.prod_singleton, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_sub, Polynomial.eval_X]
      ring_nf
      rw [Complex.I_sq]
      ring
    have heq := hR_real_eq t
    rw [hRt] at heq
    have hden := one_add_sq_ne_zero t
    rw [Polynomial.eval_mul, Polynomial.eval_C, eq_div_iff hden]
    calc
      charFun μ t * (1 + (t : ℂ) ^ 2)
          = D.leadingCoeff⁻¹ * (D.leadingCoeff * (1 + (t : ℂ) ^ 2) * charFun μ t) := by
            field_simp [hc_ne]
      _ = D.leadingCoeff⁻¹ * P₁.eval (t : ℂ) := by rw [heq]
  · -- Only `I` is a root: `R = C (-c * I) * (1 + I * X)`
    have hsR_eq : sR = {Complex.I} := by
      refine multiset_eq_of_nodup hsR_nodup (Multiset.nodup_singleton _) fun a ↦ ?_
      simp only [Multiset.mem_singleton]
      constructor
      · intro ha
        rcases hsR_sub a ha with rfl | rfl
        · rfl
        · exact absurd ha hNegI
      · rintro rfl; exact hI
    refine Or.inr (Or.inl ⟨Polynomial.C (-(D.leadingCoeff * Complex.I))⁻¹ * P₁, fun t ↦ ?_⟩)
    have hRt : R.eval (t : ℂ) = -(D.leadingCoeff * Complex.I) * (1 + Complex.I * (t : ℂ)) := by
      change (Polynomial.C D.leadingCoeff *
        (sR.map fun a ↦ Polynomial.X - Polynomial.C a).prod).eval (t : ℂ) = _
      rw [hsR_eq]
      simp only [Multiset.map_singleton, Multiset.prod_singleton, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
      ring_nf
      rw [Complex.I_sq]
      ring
    have heq := hR_real_eq t
    rw [hRt] at heq
    have hden := one_add_I_mul_ne_zero t
    have hcoeff_ne : -(D.leadingCoeff * Complex.I) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero hc_ne Complex.I_ne_zero)
    rw [Polynomial.eval_mul, Polynomial.eval_C, eq_div_iff hden]
    calc
      charFun μ t * (1 + Complex.I * (t : ℂ))
          = (-(D.leadingCoeff * Complex.I))⁻¹ *
              (-(D.leadingCoeff * Complex.I) * (1 + Complex.I * (t : ℂ)) * charFun μ t) := by
            field_simp [hcoeff_ne]
      _ = (-(D.leadingCoeff * Complex.I))⁻¹ * P₁.eval (t : ℂ) := by rw [heq]
  · -- Only `-I` is a root: `R = C (c * I) * (1 - I * X)`
    have hsR_eq : sR = {-Complex.I} := by
      refine multiset_eq_of_nodup hsR_nodup (Multiset.nodup_singleton _) fun a ↦ ?_
      simp only [Multiset.mem_singleton]
      constructor
      · intro ha
        rcases hsR_sub a ha with rfl | rfl
        · exact absurd ha hI
        · rfl
      · rintro rfl; exact hNegI
    refine Or.inr (Or.inr (Or.inl ⟨Polynomial.C (D.leadingCoeff * Complex.I)⁻¹ * P₁, fun t ↦ ?_⟩))
    have hRt : R.eval (t : ℂ) = (D.leadingCoeff * Complex.I) * (1 - Complex.I * (t : ℂ)) := by
      change (Polynomial.C D.leadingCoeff *
        (sR.map fun a ↦ Polynomial.X - Polynomial.C a).prod).eval (t : ℂ) = _
      rw [hsR_eq]
      simp only [Multiset.map_singleton, Multiset.prod_singleton, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
      ring_nf
      rw [Complex.I_sq]
      ring
    have heq := hR_real_eq t
    rw [hRt] at heq
    have hden := one_sub_I_mul_ne_zero t
    have hcoeff_ne : D.leadingCoeff * Complex.I ≠ 0 := mul_ne_zero hc_ne Complex.I_ne_zero
    rw [Polynomial.eval_mul, Polynomial.eval_C, eq_div_iff hden]
    calc
      charFun μ t * (1 - Complex.I * (t : ℂ))
          = (D.leadingCoeff * Complex.I)⁻¹ *
              ((D.leadingCoeff * Complex.I) * (1 - Complex.I * (t : ℂ)) * charFun μ t) := by
            field_simp [hcoeff_ne]
      _ = (D.leadingCoeff * Complex.I)⁻¹ * P₁.eval (t : ℂ) := by rw [heq]
  · -- Neither `I` nor `-I` is a root: `R = C c`
    have hsR_eq : sR = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro a ha
      rcases hsR_sub a ha with rfl | rfl
      · exact hI ha
      · exact hNegI ha
    refine Or.inl ⟨Polynomial.C D.leadingCoeff⁻¹ * P₁, fun t ↦ ?_⟩
    have hRt : R.eval (t : ℂ) = D.leadingCoeff := by
      simp [R, hsR_eq]
    have heq := hR_real_eq t
    rw [hRt] at heq
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    calc
      charFun μ t = D.leadingCoeff⁻¹ * (D.leadingCoeff * charFun μ t) := by
        field_simp [hc_ne]
      _ = D.leadingCoeff⁻¹ * P₁.eval (t : ℂ) := by rw [heq]

/-! ### Degree bounds and positive mixture weights -/

private theorem natDegree_le_of_norm_eval_le {P : Polynomial ℂ} {d : ℕ} {C : ℝ}
    (hbd : ∀ t : ℝ, 1 ≤ t → ‖P.eval (t : ℂ)‖ ≤ C * t ^ d) : P.natDegree ≤ d := by
  by_contra hgt
  push Not at hgt
  set n : ℕ := P.natDegree
  have hn_pos : 0 < n := by omega
  have hP_ne : P ≠ 0 := by
    intro h0
    subst h0
    simp [n] at hn_pos
  have ha_pos : 0 < ‖P.leadingCoeff‖ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP_ne)
  set S : ℝ := ∑ k ∈ Finset.range n, ‖P.coeff k‖
  set B : ℝ := S + max C 0
  set t : ℝ := max 1 ((B + 1) / ‖P.leadingCoeff‖)
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have heval : P.eval (t : ℂ) =
      P.leadingCoeff * (t : ℂ) ^ n + ∑ k ∈ Finset.range n, P.coeff k * (t : ℂ) ^ k := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm, Polynomial.leadingCoeff]
  have hlow_sum : ‖∑ k ∈ Finset.range n, P.coeff k * (t : ℂ) ^ k‖ ≤ S * t ^ (n - 1) := by
    calc
      ‖∑ k ∈ Finset.range n, P.coeff k * (t : ℂ) ^ k‖
          ≤ ∑ k ∈ Finset.range n, ‖P.coeff k * (t : ℂ) ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range n, ‖P.coeff k‖ * t ^ (n - 1) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
            have hk_le : k ≤ n - 1 := by
              rw [Finset.mem_range] at hk
              omega
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 hk_le) (norm_nonneg _)
      _ = S * t ^ (n - 1) := by rw [Finset.sum_mul]
  have hrev : ‖P.leadingCoeff‖ * t ^ n - S * t ^ (n - 1) ≤ ‖P.eval (t : ℂ)‖ := by
    have htri := norm_sub_norm_le (P.leadingCoeff * (t : ℂ) ^ n)
      (-(∑ k ∈ Finset.range n, P.coeff k * (t : ℂ) ^ k))
    rw [sub_neg_eq_add, norm_neg, ← heval, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg ht_pos.le] at htri
    linarith
  have hup : ‖P.eval (t : ℂ)‖ ≤ max C 0 * t ^ (n - 1) := by
    calc
      ‖P.eval (t : ℂ)‖ ≤ C * t ^ d := hbd t ht1
      _ ≤ max C 0 * t ^ d := mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg ht_pos.le d)
      _ ≤ max C 0 * t ^ (n - 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 (by omega)) (le_max_right C 0)
  have htn : t ^ n = t * t ^ (n - 1) := by
    have h1 : n = (n - 1) + 1 := by omega
    conv_lhs => rw [h1, pow_succ']
  have hineq : ‖P.leadingCoeff‖ * t * t ^ (n - 1) ≤ B * t ^ (n - 1) := by
    have hcomb : ‖P.leadingCoeff‖ * t ^ n ≤ B * t ^ (n - 1) := by
      dsimp only [B]
      linarith
    rwa [htn, ← mul_assoc] at hcomb
  have hpow_pos : 0 < t ^ (n - 1) := pow_pos ht_pos (n - 1)
  have hlt_B : ‖P.leadingCoeff‖ * t ≤ B := le_of_mul_le_mul_right hineq hpow_pos
  have hge_B1 : B + 1 ≤ ‖P.leadingCoeff‖ * t := by
    have ht_ge : (B + 1) / ‖P.leadingCoeff‖ ≤ t := le_max_right _ _
    have hmul := mul_le_mul_of_nonneg_left ht_ge ha_pos.le
    rwa [mul_div_cancel₀ _ ha_pos.ne'] at hmul
  linarith

private theorem integrable_charFun_kernel (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) μ := by
  refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun x ↦ ?_)
  have hre : (((t : ℂ) * (x : ℂ) * Complex.I).re) = 0 := by simp
  rw [Complex.norm_exp, hre, Real.exp_zero]

private theorem charFun_three_combo {w₀ w₁ w₂ : ℝ} (h0 : 0 ≤ w₀) (h1 : 0 ≤ w₁) (h2 : 0 ≤ w₂)
    (t : ℝ) :
    charFun (ENNReal.ofReal w₀ • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal w₁ • expNegMeasure + ENNReal.ofReal w₂ • expPosMeasure) t =
      (w₀ : ℂ) + (w₁ : ℂ) / (1 + Complex.I * (t : ℂ)) +
        (w₂ : ℂ) / (1 - Complex.I * (t : ℂ)) := by
  rw [charFun_apply_real]
  have hi0 : Integrable (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))
      (ENNReal.ofReal w₀ • Measure.dirac 0) :=
    (integrable_charFun_kernel (Measure.dirac 0) t).smul_measure ENNReal.ofReal_ne_top
  have hi1 : Integrable (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))
      (ENNReal.ofReal w₁ • expNegMeasure) :=
    (integrable_charFun_kernel expNegMeasure t).smul_measure ENNReal.ofReal_ne_top
  have hi2 : Integrable (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))
      (ENNReal.ofReal w₂ • expPosMeasure) :=
    (integrable_charFun_kernel expPosMeasure t).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure (hi0.add_measure hi1) hi2, integral_add_measure hi0 hi1,
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2,
    integral_dirac, ← charFun_apply_real, ← charFun_apply_real,
    charFun_expNegMeasure, charFun_expPosMeasure]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, Complex.real_smul,
    mul_one, mul_one_div]

private theorem nonneg_weights_of_charFun_eq_linear_comb {μ : Measure ℝ} [IsFiniteMeasure μ]
    {c₀ c₁ c₂ : ℝ}
    (hcf : ∀ t : ℝ, charFun μ t =
      (c₀ : ℂ) + (c₁ : ℂ) / (1 + Complex.I * (t : ℂ)) +
        (c₂ : ℂ) / (1 - Complex.I * (t : ℂ))) :
    0 ≤ c₀ ∧ 0 ≤ c₁ ∧ 0 ≤ c₂ := by
  let ν_pos : Measure ℝ :=
    ENNReal.ofReal (max c₀ 0) • Measure.dirac 0 +
      ENNReal.ofReal (max c₁ 0) • expNegMeasure +
      ENNReal.ofReal (max c₂ 0) • expPosMeasure
  let ν_neg : Measure ℝ :=
    ENNReal.ofReal (max (-c₀) 0) • Measure.dirac 0 +
      ENNReal.ofReal (max (-c₁) 0) • expNegMeasure +
      ENNReal.ofReal (max (-c₂) 0) • expPosMeasure
  have hfin_pos : IsFiniteMeasure ν_pos := by
    refine ⟨?_⟩
    simp only [ν_pos, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
      ENNReal.ofReal_lt_top⟩, ENNReal.ofReal_lt_top⟩
  have hfin_neg : IsFiniteMeasure ν_neg := by
    refine ⟨?_⟩
    simp only [ν_neg, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
      ENNReal.ofReal_lt_top⟩, ENNReal.ofReal_lt_top⟩
  have hfin_add : IsFiniteMeasure (μ + ν_neg) := inferInstance
  have heq_cf : charFun (μ + ν_neg) = charFun ν_pos := by
    ext t
    rw [charFun_apply_real, integral_add_measure (integrable_charFun_kernel μ t)
      (integrable_charFun_kernel ν_neg t), ← charFun_apply_real, ← charFun_apply_real,
      hcf t, charFun_three_combo (le_max_right _ _) (le_max_right _ _) (le_max_right _ _),
      charFun_three_combo (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)]
    have hsplit : ∀ c : ℝ, (c : ℂ) + ((max (-c) 0 : ℝ) : ℂ) = ((max c 0 : ℝ) : ℂ) := by
      intro c
      exact_mod_cast (by rcases le_total 0 c with hc | hc <;>
        simp [hc] : c + max (-c) 0 = max c 0)
    have h0 := hsplit c₀
    have h1 := hsplit c₁
    have h2 := hsplit c₂
    calc
      (c₀ : ℂ) + (c₁ : ℂ) / (1 + Complex.I * (t : ℂ)) +
          (c₂ : ℂ) / (1 - Complex.I * (t : ℂ)) +
          (((max (-c₀) 0 : ℝ) : ℂ) +
            ((max (-c₁) 0 : ℝ) : ℂ) / (1 + Complex.I * (t : ℂ)) +
            ((max (-c₂) 0 : ℝ) : ℂ) / (1 - Complex.I * (t : ℂ)))
          = ((c₀ : ℂ) + ((max (-c₀) 0 : ℝ) : ℂ)) +
              ((c₁ : ℂ) + ((max (-c₁) 0 : ℝ) : ℂ)) / (1 + Complex.I * (t : ℂ)) +
              ((c₂ : ℂ) + ((max (-c₂) 0 : ℝ) : ℂ)) / (1 - Complex.I * (t : ℂ)) := by ring
      _ = ((max c₀ 0 : ℝ) : ℂ) +
            ((max c₁ 0 : ℝ) : ℂ) / (1 + Complex.I * (t : ℂ)) +
            ((max c₂ 0 : ℝ) : ℂ) / (1 - Complex.I * (t : ℂ)) := by rw [h0, h1, h2]
  have hmeas_eq : μ + ν_neg = ν_pos := Measure.ext_of_charFun heq_cf
  have hnonneg_from_eq : ∀ {c : ℝ} {s : Set ℝ},
      μ s + ENNReal.ofReal (max (-c) 0) = ENNReal.ofReal (max c 0) → 0 ≤ c := by
    intro c s hs
    by_contra hlt
    push Not at hlt
    rw [max_eq_right hlt.le, ENNReal.ofReal_zero] at hs
    have h0 : ENNReal.ofReal (max (-c) 0) = 0 := (add_eq_zero.mp hs).2
    rw [ENNReal.ofReal_eq_zero, max_le_iff] at h0
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have h0 := congr_arg (fun m : Measure ℝ ↦ m {0}) hmeas_eq
    have hd0 : (Measure.dirac (0 : ℝ)) {0} = 1 := by
      rw [Measure.dirac_apply' (0 : ℝ) (measurableSet_singleton 0),
        Set.indicator_of_mem (Set.mem_singleton (0 : ℝ)), Pi.one_apply]
    simp only [ν_pos, ν_neg, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hd0, expNegMeasure_singleton_zero, expPosMeasure_singleton_zero,
      mul_one, mul_zero, add_zero] at h0
    exact hnonneg_from_eq h0
  · have h1 := congr_arg (fun m : Measure ℝ ↦ m (Set.Iio 0)) hmeas_eq
    have hd1 : (Measure.dirac (0 : ℝ)) (Set.Iio 0) = 0 := by
      rw [Measure.dirac_apply' (0 : ℝ) measurableSet_Iio, Set.indicator_of_notMem (by simp)]
    simp only [ν_pos, ν_neg, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hd1, expNegMeasure_Iio_zero, expPosMeasure_Iio_zero,
      mul_one, mul_zero, zero_add, add_zero] at h1
    exact hnonneg_from_eq h1
  · have h2 := congr_arg (fun m : Measure ℝ ↦ m (Set.Ioi 0)) hmeas_eq
    have hd2 : (Measure.dirac (0 : ℝ)) (Set.Ioi 0) = 0 := by
      rw [Measure.dirac_apply' (0 : ℝ) measurableSet_Ioi, Set.indicator_of_notMem (by simp)]
    simp only [ν_pos, ν_neg, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hd2, expNegMeasure_Ioi_zero, expPosMeasure_Ioi_zero,
      mul_one, mul_zero, zero_add, add_zero] at h2
    exact hnonneg_from_eq h2

/-! ### Case analysis for Theorem 2.1 -/

private theorem absurd_of_charFun_eq_poly {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hnd : IsNonDegenerate μ) {P : Polynomial ℂ}
    (hcf : ∀ t : ℝ, charFun μ t = P.eval (t : ℂ)) : False := by
  have hdeg : P.natDegree ≤ 0 := by
    refine natDegree_le_of_norm_eval_le (C := 1) fun t _ ↦ ?_
    rw [← hcf t, pow_zero, mul_one]
    exact norm_charFun_le_one t
  have hP0 : P.eval 0 = 1 := by
    have h0 := hcf 0
    simp [charFun_zero] at h0
    exact h0.symm
  have hP_const : ∀ z : ℂ, P.eval z = 1 := by
    intro z
    rw [Polynomial.eq_C_of_natDegree_le_zero hdeg] at hP0 ⊢
    simpa using hP0
  have hdirac : μ = Measure.dirac 0 := by
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    rw [hcf t, hP_const, charFun_apply_real, integral_dirac]
    simp
  exact (isNonDegenerate_iff μ).mp hnd 0 hdirac

private theorem poly_coeff_zero_eq_one {μ : Measure ℝ} [IsProbabilityMeasure μ] {P : Polynomial ℂ}
    {d : ℝ → ℂ} (hd0 : d 0 = 1) (hcf : ∀ t : ℝ, charFun μ t = P.eval (t : ℂ) / d t) :
    P.coeff 0 = 1 := by
  have h0 := hcf 0
  rw [Complex.ofReal_zero, hd0, div_one] at h0
  rw [Polynomial.coeff_zero_eq_eval_zero, ← h0]
  simp [charFun_zero]

private theorem case_eq2_5_pos {μ : Measure ℝ} [IsProbabilityMeasure μ] {P : Polynomial ℂ}
    (hcf : ∀ t : ℝ, charFun μ t = P.eval (t : ℂ) / (1 + Complex.I * (t : ℂ))) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧
      ∀ t : ℝ, charFun μ t = (1 + Complex.I * a * t) / (1 + Complex.I * t) := by
  have hdeg : P.natDegree ≤ 1 := by
    refine natDegree_le_of_norm_eval_le (C := 2) fun t ht ↦ ?_
    have hmul : P.eval (t : ℂ) = charFun μ t * (1 + Complex.I * (t : ℂ)) :=
      ((eq_div_iff (one_add_I_mul_ne_zero t)).mp (hcf t)).symm
    rw [hmul, norm_mul, pow_one]
    have h1 : ‖charFun μ t‖ ≤ 1 := norm_charFun_le_one t
    have h2 : ‖(1 : ℂ) + Complex.I * (t : ℂ)‖ ≤ 2 * t := by
      calc
        ‖(1 : ℂ) + Complex.I * (t : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.I * (t : ℂ)‖ := norm_add_le _ _
        _ = 1 + t := by
          rw [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_of_nonneg (by linarith)]
        _ ≤ 2 * t := by linarith
    calc
      ‖charFun μ t‖ * ‖(1 : ℂ) + Complex.I * (t : ℂ)‖
          ≤ 1 * (2 * t) := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 2 * t := one_mul _
  have hP_eq : ∀ z : ℂ, P.eval z = P.coeff 0 + P.coeff 1 * z := by
    intro z
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    simp [Finset.sum_range_succ, mul_comm]
  have hcoeff0 : P.coeff 0 = 1 :=
    poly_coeff_zero_eq_one (d := fun t : ℝ ↦ 1 + Complex.I * (t : ℂ)) (by simp) hcf
  set B : ℂ := P.coeff 1
  have hcf_B : ∀ t : ℝ, charFun μ t = (1 + B * (t : ℂ)) / (1 + Complex.I * (t : ℂ)) := by
    intro t
    rw [hcf t, hP_eq t, hcoeff0]
  have hneg1 : charFun μ (-1) = starRingEnd ℂ (charFun μ 1) := charFun_neg (μ := μ) 1
  rw [hcf_B (-1), hcf_B 1] at hneg1
  simp only [Complex.ofReal_neg, Complex.ofReal_one, mul_neg, mul_one, map_div₀, map_add, map_one,
    Complex.conj_I] at hneg1
  have hden : (1 : ℂ) + -Complex.I ≠ 0 := by
    simpa [sub_eq_add_neg] using one_sub_I_mul_ne_zero 1
  have hnum : (1 : ℂ) + -B = 1 + starRingEnd ℂ B := by
    have h1 := congr_arg (· * ((1 : ℂ) + -Complex.I)) hneg1
    rwa [div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden] at h1
  have hBre : B.re = 0 := by
    have hre := congr_arg Complex.re hnum
    simp at hre
    linarith
  set a : ℝ := B.im
  have hB_eq : B = Complex.I * (a : ℂ) := by
    apply Complex.ext
    · simp [hBre]
    · simp [a]
  have hcf_a : ∀ t : ℝ, charFun μ t = (1 + Complex.I * a * t) / (1 + Complex.I * t) := by
    intro t
    rw [hcf_B t, hB_eq]
  have hlin : ∀ t : ℝ, charFun μ t =
      (a : ℂ) + ((1 - a : ℝ) : ℂ) / (1 + Complex.I * (t : ℂ)) +
        ((0 : ℝ) : ℂ) / (1 - Complex.I * (t : ℂ)) := by
    intro t
    rw [hcf_a t]
    have hd := one_add_I_mul_ne_zero t
    push_cast
    field_simp [hd]
    ring
  obtain ⟨ha0, h1a, _⟩ := nonneg_weights_of_charFun_eq_linear_comb hlin
  exact ⟨a, ha0, by linarith, hcf_a⟩

private theorem case_eq2_5_neg {μ : Measure ℝ} [IsProbabilityMeasure μ] {P : Polynomial ℂ}
    (hcf : ∀ t : ℝ, charFun μ t = P.eval (t : ℂ) / (1 - Complex.I * (t : ℂ))) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧
      ∀ t : ℝ, charFun μ t = (1 - Complex.I * a * t) / (1 - Complex.I * t) := by
  have hdeg : P.natDegree ≤ 1 := by
    refine natDegree_le_of_norm_eval_le (C := 2) fun t ht ↦ ?_
    have hmul : P.eval (t : ℂ) = charFun μ t * (1 - Complex.I * (t : ℂ)) :=
      ((eq_div_iff (one_sub_I_mul_ne_zero t)).mp (hcf t)).symm
    rw [hmul, norm_mul, pow_one]
    have h1 : ‖charFun μ t‖ ≤ 1 := norm_charFun_le_one t
    have h2 : ‖(1 : ℂ) - Complex.I * (t : ℂ)‖ ≤ 2 * t := by
      calc
        ‖(1 : ℂ) - Complex.I * (t : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.I * (t : ℂ)‖ := norm_sub_le _ _
        _ = 1 + t := by
          rw [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_of_nonneg (by linarith)]
        _ ≤ 2 * t := by linarith
    calc
      ‖charFun μ t‖ * ‖(1 : ℂ) - Complex.I * (t : ℂ)‖
          ≤ 1 * (2 * t) := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 2 * t := one_mul _
  have hP_eq : ∀ z : ℂ, P.eval z = P.coeff 0 + P.coeff 1 * z := by
    intro z
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    simp [Finset.sum_range_succ, mul_comm]
  have hcoeff0 : P.coeff 0 = 1 :=
    poly_coeff_zero_eq_one (d := fun t : ℝ ↦ 1 - Complex.I * (t : ℂ)) (by simp) hcf
  set B : ℂ := P.coeff 1
  have hcf_B : ∀ t : ℝ, charFun μ t = (1 + B * (t : ℂ)) / (1 - Complex.I * (t : ℂ)) := by
    intro t
    rw [hcf t, hP_eq t, hcoeff0]
  have hneg1 : charFun μ (-1) = starRingEnd ℂ (charFun μ 1) := charFun_neg (μ := μ) 1
  rw [hcf_B (-1), hcf_B 1] at hneg1
  simp only [Complex.ofReal_neg, Complex.ofReal_one, mul_neg, mul_one, sub_neg_eq_add, map_div₀,
    map_add, map_sub, map_one, Complex.conj_I] at hneg1
  have hden : (1 : ℂ) + Complex.I ≠ 0 := by simpa using one_add_I_mul_ne_zero 1
  have hnum : (1 : ℂ) + -B = 1 + starRingEnd ℂ B := by
    have h1 := congr_arg (· * ((1 : ℂ) + Complex.I)) hneg1
    rwa [div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden] at h1
  have hBre : B.re = 0 := by
    have hre := congr_arg Complex.re hnum
    simp at hre
    linarith
  set a : ℝ := -B.im
  have hB_eq : B = -(Complex.I * (a : ℂ)) := by
    apply Complex.ext
    · simp [hBre]
    · simp [a]
  have hcf_a : ∀ t : ℝ, charFun μ t = (1 - Complex.I * a * t) / (1 - Complex.I * t) := by
    intro t
    rw [hcf_B t, hB_eq]
    ring
  have hlin : ∀ t : ℝ, charFun μ t =
      (a : ℂ) + ((0 : ℝ) : ℂ) / (1 + Complex.I * (t : ℂ)) +
        ((1 - a : ℝ) : ℂ) / (1 - Complex.I * (t : ℂ)) := by
    intro t
    rw [hcf_a t]
    have hd := one_sub_I_mul_ne_zero t
    push_cast
    field_simp [hd]
    ring
  obtain ⟨ha0, _, h1a⟩ := nonneg_weights_of_charFun_eq_linear_comb hlin
  exact ⟨a, ha0, by linarith, hcf_a⟩

private theorem case_eq2_6 {μ : Measure ℝ} [IsProbabilityMeasure μ] {P : Polynomial ℂ}
    (hcf : ∀ t : ℝ, charFun μ t = P.eval (t : ℂ) / (1 + (t : ℂ) ^ 2)) :
    ∃ a b : ℝ, 0 ≤ b ∧ 0 ≤ (1 - a - b) / 2 ∧ 0 ≤ (1 + a - b) / 2 ∧
      ∀ t : ℝ, charFun μ t = (1 + Complex.I * a * t + b * (t : ℂ) ^ 2) / (1 + (t : ℂ) ^ 2) := by
  have hdeg : P.natDegree ≤ 2 := by
    refine natDegree_le_of_norm_eval_le (C := 2) fun t ht ↦ ?_
    have hmul : P.eval (t : ℂ) = charFun μ t * (1 + (t : ℂ) ^ 2) :=
      ((eq_div_iff (one_add_sq_ne_zero t)).mp (hcf t)).symm
    rw [hmul, norm_mul]
    have h1 : ‖charFun μ t‖ ≤ 1 := norm_charFun_le_one t
    have h2 : ‖(1 : ℂ) + (t : ℂ) ^ 2‖ ≤ 2 * t ^ 2 := by
      have hcast : ((1 + t ^ 2 : ℝ) : ℂ) = (1 : ℂ) + (t : ℂ) ^ 2 := by push_cast; rfl
      rw [← hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      nlinarith
    calc
      ‖charFun μ t‖ * ‖(1 : ℂ) + (t : ℂ) ^ 2‖
          ≤ 1 * (2 * t ^ 2) := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 2 * t ^ 2 := one_mul _
  have hP_eq : ∀ z : ℂ, P.eval z = P.coeff 0 + P.coeff 1 * z + P.coeff 2 * z ^ 2 := by
    intro z
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    simp [Finset.sum_range_succ, mul_comm, add_assoc]
  have hcoeff0 : P.coeff 0 = 1 :=
    poly_coeff_zero_eq_one (d := fun t : ℝ ↦ 1 + (t : ℂ) ^ 2) (by simp) hcf
  set B : ℂ := P.coeff 1
  set C : ℂ := P.coeff 2
  have hcf_BC : ∀ t : ℝ,
      charFun μ t = (1 + B * (t : ℂ) + C * (t : ℂ) ^ 2) / (1 + (t : ℂ) ^ 2) := by
    intro t
    rw [hcf t, hP_eq t, hcoeff0]
  have hherm : ∀ t : ℝ,
      1 - B * (t : ℂ) + C * (t : ℂ) ^ 2 =
        1 + starRingEnd ℂ B * (t : ℂ) + starRingEnd ℂ C * (t : ℂ) ^ 2 := by
    intro t
    have hneg := charFun_neg (μ := μ) t
    rw [hcf_BC (-t), hcf_BC t] at hneg
    have hden := one_add_sq_ne_zero t
    have h1 : (1 + B * ((-t : ℝ) : ℂ) + C * ((-t : ℝ) : ℂ) ^ 2) / (1 + ((-t : ℝ) : ℂ) ^ 2) =
        (1 - B * (t : ℂ) + C * (t : ℂ) ^ 2) / (1 + (t : ℂ) ^ 2) := by
      push_cast; ring
    have h2 : starRingEnd ℂ ((1 + B * (t : ℂ) + C * (t : ℂ) ^ 2) / (1 + (t : ℂ) ^ 2)) =
        (1 + starRingEnd ℂ B * (t : ℂ) + starRingEnd ℂ C * (t : ℂ) ^ 2) / (1 + (t : ℂ) ^ 2) := by
      simp [map_div₀, map_add, map_mul, map_pow]
    rw [h1, h2] at hneg
    have h3 := congr_arg (· * (1 + (t : ℂ) ^ 2)) hneg
    rwa [div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden] at h3
  have he1 := hherm 1
  have he2 := hherm 2
  have hBre : B.re = 0 := by
    have hre1 := congr_arg Complex.re he1
    simp at hre1
    linarith
  have hCim : C.im = 0 := by
    have him1 := congr_arg Complex.im he1
    have him2 := congr_arg Complex.im he2
    simp at him1 him2
    linarith
  set a : ℝ := B.im
  set b : ℝ := C.re
  have hB_eq : B = Complex.I * (a : ℂ) := Complex.ext (by simp [hBre]) (by simp [a])
  have hC_eq : C = (b : ℂ) := Complex.ext (by simp [b]) (by simp [hCim])
  have hcf_ab : ∀ t : ℝ,
      charFun μ t = (1 + Complex.I * a * t + b * (t : ℂ) ^ 2) / (1 + (t : ℂ) ^ 2) := by
    intro t
    rw [hcf_BC t, hB_eq, hC_eq]
  have hlin : ∀ t : ℝ, charFun μ t =
      (b : ℂ) + (((1 - a - b) / 2 : ℝ) : ℂ) / (1 + Complex.I * (t : ℂ)) +
        (((1 + a - b) / 2 : ℝ) : ℂ) / (1 - Complex.I * (t : ℂ)) := by
    intro t
    rw [hcf_ab t]
    have hd1 := one_add_I_mul_ne_zero t
    have hd2 := one_sub_I_mul_ne_zero t
    have hd3 := one_add_sq_ne_zero t
    push_cast
    field_simp [hd1, hd2, hd3]
    ring_nf
    simp [Complex.I_sq]
    ring
  obtain ⟨hb, hm, hp⟩ := nonneg_weights_of_charFun_eq_linear_comb hlin
  exact ⟨a, b, hb, hm, hp, hcf_ab⟩

/-! ### Main theorems of Sections 1 and 2 -/

/-- **Theorem 2.1**: Let `μ` be a non-degenerate probability distribution on `ℝ` whose
characteristic function `f(t)` is analytic in a disk `|t| < r` (`r > 0`). Then the set
`momentQuotSet μ` of normalized moments `μ_k / k!` is finite if and only if `f(t)` has either the
form `(1 ± i a t) / (1 ± i t)` with `0 ≤ a ≤ 1`, or the form
`(1 + i a t + b t^2) / (1 + t^2)` with `0 ≤ b`, `0 ≤ (1 - a - b) / 2`, and
`0 ≤ (1 + a - b) / 2`. -/
theorem theorem_2_1 {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hnd : IsNonDegenerate μ) {r : ℝ} (hanal : IsAnalyticCharFunAtZero μ r) :
    (momentQuotSet μ).Finite ↔
      (∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧
        ((∀ t : ℝ, charFun μ t = (1 + Complex.I * a * t) / (1 + Complex.I * t)) ∨
         (∀ t : ℝ, charFun μ t = (1 - Complex.I * a * t) / (1 - Complex.I * t)))) ∨
      (∃ a b : ℝ, 0 ≤ b ∧ 0 ≤ (1 - a - b) / 2 ∧ 0 ≤ (1 + a - b) / 2 ∧
        ∀ t : ℝ, charFun μ t =
          (1 + Complex.I * a * t + b * (t : ℂ) ^ 2) / (1 + (t : ℂ) ^ 2)) := by
  constructor
  · intro hfin
    have hcont0 : ContDiffAt ℝ (⊤ : ℕ∞) (charFun μ) 0 :=
      contDiffAt_top_charFun_zero_of_isAnalytic hanal
    have hmom : HasAllFiniteMoments μ :=
      (hasAllFiniteMoments_iff μ).mpr (integrable_pow_of_contDiffAt_top_charFun_zero hcont0)
    obtain ⟨P₀, m, hm, hstrip⟩ := szego_identity_on_strip hnd hmom hfin
    rcases pole_classification hm hstrip with
      ⟨P, hP⟩ | ⟨P, hP⟩ | ⟨P, hP⟩ | ⟨P, hP⟩
    · exact False.elim (absurd_of_charFun_eq_poly hnd hP)
    · obtain ⟨a, ha0, ha1, hcf⟩ := case_eq2_5_pos hP
      exact Or.inl ⟨a, ha0, ha1, Or.inl hcf⟩
    · obtain ⟨a, ha0, ha1, hcf⟩ := case_eq2_5_neg hP
      exact Or.inl ⟨a, ha0, ha1, Or.inr hcf⟩
    · exact Or.inr (case_eq2_6 hP)
  · rintro (⟨a, ha0, ha1, hplus | hminus⟩ | ⟨a, b, hb, hm, hp, hcf⟩)
    · obtain ⟨⟨a', b', hb', hm', hp', heq⟩, _⟩ := eq1_is_special_case_of_eq2 ha0 ha1
      have hset := (momentQuotSet_of_eq2 hb' hm' hp' fun t ↦ (hplus t).trans (heq t)).2.1
      rw [hset]
      simp
    · obtain ⟨_, ⟨a', b', hb', hm', hp', heq⟩⟩ := eq1_is_special_case_of_eq2 ha0 ha1
      have hset := (momentQuotSet_of_eq2 hb' hm' hp' fun t ↦ (hminus t).trans (heq t)).2.1
      rw [hset]
      simp
    · have hset := (momentQuotSet_of_eq2 hb hm hp hcf).2.1
      rw [hset]
      simp

/-- **Theorem 1.1** / **Corollary 2.1**: Let `μ` be a non-degenerate probability distribution on
`ℝ` with finite moments of all orders. Then `momentQuotSet μ` is either infinite or has cardinality
at most `3`, and in the finite case there exist `a, b : ℝ` with `0 ≤ b`, `0 ≤ (1 - a - b) / 2`,
and `0 ≤ (1 + a - b) / 2` such that `μ_0 / 0! = 1`, `μ_{2k-1} / (2k-1)! = a`,
`μ_{2k} / (2k)! = 1 - b` (`k ≥ 1`), and
`charFun μ t = (1 + i a t + b t^2) / (1 + t^2)` for all `t : ℝ`. -/
theorem theorem_1_1 {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hnd : IsNonDegenerate μ) (hmom : HasAllFiniteMoments μ) :
    (momentQuotSet μ).Infinite ∨
      ((momentQuotSet μ).Finite ∧ (momentQuotSet μ).ncard ≤ 3 ∧
        ∃ a b : ℝ, 0 ≤ b ∧ 0 ≤ (1 - a - b) / 2 ∧ 0 ≤ (1 + a - b) / 2 ∧
          ProbabilityTheory.moment id 0 μ / (0 : ℕ).factorial = 1 ∧
          (∀ k : ℕ, 1 ≤ k →
            ProbabilityTheory.moment id (2 * k - 1) μ / ((2 * k - 1).factorial : ℝ) = a ∧
            ProbabilityTheory.moment id (2 * k) μ / ((2 * k).factorial : ℝ) = 1 - b) ∧
          ∀ t : ℝ, charFun μ t =
            (1 + Complex.I * a * t + b * (t : ℂ) ^ 2) / (1 + (t : ℂ) ^ 2)) := by
  by_cases hfin : (momentQuotSet μ).Finite
  · right
    have hsub : Set.Ioo (-1 : ℝ) 1 ⊆ ProbabilityTheory.integrableExpSet id μ :=
      Ioo_neg_one_one_subset_integrableExpSet_of_finite_momentQuotSet hmom hfin
    have hball_sub : Metric.ball (0 : ℂ) 1 ⊆ {z : ℂ | |z.im| < 1} := by
      intro z hz
      have hnorm : ‖z‖ < 1 := by simpa [Metric.mem_ball, Complex.dist_eq] using hz
      exact lt_of_le_of_lt (Complex.abs_im_le_norm z) hnorm
    have hanal : IsAnalyticCharFunAtZero μ 1 :=
      (isAnalyticCharFunAtZero_iff μ 1).mpr
        ⟨zero_lt_one, fun z ↦ ProbabilityTheory.complexMGF id μ (Complex.I * z),
          (analyticOnNhd_complexMGF_I_mul_strip hsub).mono hball_sub,
          fun t _ ↦ complexMGF_I_mul_ofReal μ t⟩
    have hform := (theorem_2_1 hnd hanal).mp hfin
    have hex : ∃ a b : ℝ, 0 ≤ b ∧ 0 ≤ (1 - a - b) / 2 ∧ 0 ≤ (1 + a - b) / 2 ∧
        ∀ t : ℝ, charFun μ t =
          (1 + Complex.I * a * t + b * (t : ℂ) ^ 2) / (1 + (t : ℂ) ^ 2) := by
      rcases hform with ⟨a, ha0, ha1, hplus | hminus⟩ | h2
      · obtain ⟨⟨a', b', hb', hm', hp', heq⟩, _⟩ := eq1_is_special_case_of_eq2 ha0 ha1
        exact ⟨a', b', hb', hm', hp', fun t ↦ (hplus t).trans (heq t)⟩
      · obtain ⟨_, ⟨a', b', hb', hm', hp', heq⟩⟩ := eq1_is_special_case_of_eq2 ha0 ha1
        exact ⟨a', b', hb', hm', hp', fun t ↦ (hminus t).trans (heq t)⟩
      · exact h2
    obtain ⟨a, b, hb, hm, hp, hcf⟩ := hex
    obtain ⟨hpos, _, hcard⟩ := momentQuotSet_of_eq2 hb hm hp hcf
    have hzero : ProbabilityTheory.moment id 0 μ / (0 : ℕ).factorial = 1 := by
      change (∫ x : ℝ, x ^ 0 ∂μ) / ((0 : ℕ).factorial : ℝ) = 1
      simp
    exact ⟨hfin, hcard, a, b, hb, hm, hp, hzero, hpos, hcf⟩
  · exact Or.inl hfin

/-- **Corollary 2.1**: coincides with `theorem_1_1`. -/
theorem corollary_2_1 {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hnd : IsNonDegenerate μ) (hmom : HasAllFiniteMoments μ) :
    (momentQuotSet μ).Infinite ∨
      ((momentQuotSet μ).Finite ∧ (momentQuotSet μ).ncard ≤ 3 ∧
        ∃ a b : ℝ, 0 ≤ b ∧ 0 ≤ (1 - a - b) / 2 ∧ 0 ≤ (1 + a - b) / 2 ∧
          ProbabilityTheory.moment id 0 μ / (0 : ℕ).factorial = 1 ∧
          (∀ k : ℕ, 1 ≤ k →
            ProbabilityTheory.moment id (2 * k - 1) μ / ((2 * k - 1).factorial : ℝ) = a ∧
            ProbabilityTheory.moment id (2 * k) μ / ((2 * k).factorial : ℝ) = 1 - b) ∧
          ∀ t : ℝ, charFun μ t =
            (1 + Complex.I * a * t + b * (t : ℂ) ^ 2) / (1 + (t : ℂ) ^ 2)) :=
  theorem_1_1 hnd hmom

/-! ### Concrete witnesses (Introduction A and sharpness of the bound `≤ 3`) -/

/-- For the standard exponential distribution `expPosMeasure`, every normalized moment `μ_k / k!`
equals `1`, so `momentQuotSet expPosMeasure = {1}` (cardinality `1`). -/
theorem momentQuotSet_expPosMeasure : momentQuotSet expPosMeasure = {1} := by
  ext y
  simp only [mem_momentQuotSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, rfl⟩
    rw [moment_expPosMeasure k, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
  · rintro rfl
    exact ⟨0, by rw [moment_expPosMeasure 0]; simp⟩

/-- The standard exponential distribution attains `(momentQuotSet expPosMeasure).ncard = 1`. -/
theorem ncard_momentQuotSet_expPosMeasure : (momentQuotSet expPosMeasure).ncard = 1 := by
  rw [momentQuotSet_expPosMeasure, Set.ncard_singleton]

/-- For the standard Laplace distribution `laplaceMeasure`, the normalized moments take the two
values `1` and `0`, so `momentQuotSet laplaceMeasure = {1, 0}` (cardinality `2`). -/
theorem momentQuotSet_laplaceMeasure : momentQuotSet laplaceMeasure = {1, 0} := by
  have hcf : ∀ t : ℝ, charFun laplaceMeasure t =
      (1 + Complex.I * (0 : ℝ) * t + (0 : ℝ) * (t : ℂ) ^ 2) / (1 + (t : ℂ) ^ 2) := by
    intro t
    rw [charFun_laplaceMeasure t]
    simp
  have hset := (momentQuotSet_of_eq2 (a := 0) (b := 0)
    (by norm_num) (by norm_num) (by norm_num) hcf).2.1
  rw [hset]
  ext x
  simp [or_comm]

/-- The standard Laplace distribution attains `(momentQuotSet laplaceMeasure).ncard = 2`. -/
theorem ncard_momentQuotSet_laplaceMeasure : (momentQuotSet laplaceMeasure).ncard = 2 := by
  rw [momentQuotSet_laplaceMeasure, Set.ncard_pair (by norm_num : (1 : ℝ) ≠ 0)]

/-- Sharpness and non-vacuity of Theorem 1.1: `expMixtureMeasure (1 / 2) (1 / 4)` is a
non-degenerate probability measure with all finite moments whose normalized moment set is
`{1, 1 / 2, 3 / 4}` of cardinality `3`. -/
theorem exists_three_distinct_momentQuots :
    IsProbabilityMeasure (expMixtureMeasure (1 / 2) (1 / 4)) ∧
      IsNonDegenerate (expMixtureMeasure (1 / 2) (1 / 4)) ∧
      HasAllFiniteMoments (expMixtureMeasure (1 / 2) (1 / 4)) ∧
      momentQuotSet (expMixtureMeasure (1 / 2) (1 / 4)) = {1, (1 / 2 : ℝ), 3 / 4} ∧
      (momentQuotSet (expMixtureMeasure (1 / 2) (1 / 4))).ncard = 3 := by
  have hb : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hb1 : (1 / 4 : ℝ) < 1 := by norm_num
  have hm : (0 : ℝ) ≤ (1 - 1 / 2 - 1 / 4) / 2 := by norm_num
  have hp : (0 : ℝ) ≤ (1 + 1 / 2 - 1 / 4) / 2 := by norm_num
  have hprob : IsProbabilityMeasure (expMixtureMeasure (1 / 2) (1 / 4)) :=
    isProbabilityMeasure_expMixtureMeasure hb hm hp
  have hnd : IsNonDegenerate (expMixtureMeasure (1 / 2) (1 / 4)) :=
    isNonDegenerate_expMixtureMeasure hb1
  have hmom : HasAllFiniteMoments (expMixtureMeasure (1 / 2) (1 / 4)) :=
    (hasAllFiniteMoments_iff _).mpr (integrable_pow_expMixtureMeasure (1 / 2) (1 / 4))
  have hcf : ∀ t : ℝ, charFun (expMixtureMeasure (1 / 2) (1 / 4)) t =
      (1 + Complex.I * (1 / 2 : ℝ) * t + (1 / 4 : ℝ) * (t : ℂ) ^ 2) / (1 + (t : ℂ) ^ 2) :=
    fun t ↦ charFun_expMixtureMeasure hb hm hp t
  have hset : momentQuotSet (expMixtureMeasure (1 / 2) (1 / 4)) = {1, (1 / 2 : ℝ), 3 / 4} := by
    have h := (momentQuotSet_of_eq2 hb hm hp hcf).2.1
    norm_num at h
    exact h
  have hcard : (momentQuotSet (expMixtureMeasure (1 / 2) (1 / 4))).ncard = 3 := by
    rw [hset, Set.ncard_insert_of_notMem (by norm_num), Set.ncard_pair (by norm_num)]
  exact ⟨hprob, hnd, hmom, hset, hcard⟩

end Papers.arxiv_2403_11906

end
