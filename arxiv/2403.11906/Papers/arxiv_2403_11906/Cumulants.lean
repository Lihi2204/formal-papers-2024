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

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2403_11906.Defs

import PaperLib.Probability.CharacteristicFunction.AnalyticStrip
import PaperLib.Probability.Moments.Cumulant
import PaperLib.Probability.Moments.CumulantSeries
import PaperLib.RingTheory.PowerSeries.SzegoNaturalBoundary
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Topology.Order.IntermediateValue

/-!
# Classification of Distributions with Finitely Many Normalized Cumulants

This module formalizes Section 3 of Ashot V. Kakosyan and Lev B. Klebanov, *On an arithmetical
property of moments and cumulants*, under standard Lean axioms:

* `Papers.arxiv_2403_11906.theorem_3_1`: classification of non-degenerate distributions with
  characteristic function analytic near zero and finite normalized cumulant set `{κ_k / k!}`.
* `Papers.arxiv_2403_11906.eqc2_is_special_case_of_eqc3`: the linear-denominator form is a
  special case of the quadratic-denominator form `P(z) / (1 + z ^ 2)`.
* Disproofs of the sign and algebraic slips in the prose degree-4 example
  (`not_exists_charFun_exp_one_sub_inv`, `one_sub_inv_sub_half_sq_ne_printed`,
  `not_exists_charFun_exp_printed_deg4`, `not_exists_charFun_exp_actual_lhs_deg4`) and its sharp
  repair via the convolution `degFourMeasure = cpLaplaceMeasure ∗ gaussianReal 0 1`
  (`exists_deg_four_cumulant_example`).
-/

public section

namespace Papers.arxiv_2403_11906

open MeasureTheory ProbabilityTheory Filter Topology PaperLib
open scoped ENNReal NNReal Polynomial MeasureTheory

/-! ### Private auxiliary definitions and analytic lemmas -/

private noncomputable def cumulantCoeff (μ : Measure ℝ) (k : ℕ) : ℂ :=
  Complex.I ^ k * ((ProbabilityTheory.cumulant id k μ / (k.factorial : ℝ) : ℝ) : ℂ)

private noncomputable def cumulantSeries (μ : Measure ℝ) : PowerSeries ℂ :=
  PowerSeries.mk (cumulantCoeff μ)

private lemma coeff_cumulantSeries (μ : Measure ℝ) (k : ℕ) :
    PowerSeries.coeff k (cumulantSeries μ) = cumulantCoeff μ k := by
  simp [cumulantSeries]

private lemma finite_range_I_pow : (Set.range (fun k : ℕ ↦ Complex.I ^ k)).Finite := by
  refine ((Set.finite_univ : (Set.univ : Set (Fin 4)).Finite).image
    (fun j : Fin 4 ↦ Complex.I ^ (j : ℕ))).subset ?_
  rintro _ ⟨k, rfl⟩
  refine ⟨⟨k % 4, Nat.mod_lt k (by norm_num)⟩, Set.mem_univ _, ?_⟩
  dsimp only
  have hdiv : 4 * (k / 4) + k % 4 = k := Nat.div_add_mod k 4
  conv_rhs => rw [← hdiv, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

private lemma finite_range_coeff_cumulantSeries {μ : Measure ℝ}
    (hfin : (cumulantQuotSet μ).Finite) :
    (Set.range (fun k : ℕ ↦ PowerSeries.coeff k (cumulantSeries μ))).Finite := by
  have hprod : ((Set.range fun k : ℕ ↦ Complex.I ^ k) ×ˢ
      (Complex.ofReal '' cumulantQuotSet μ)).Finite :=
    finite_range_I_pow.prod (hfin.image Complex.ofReal)
  refine (hprod.image (fun p : ℂ × ℂ ↦ p.1 * p.2)).subset ?_
  rintro _ ⟨k, rfl⟩
  dsimp only
  rw [coeff_cumulantSeries]
  exact ⟨(Complex.I ^ k, ((ProbabilityTheory.cumulant id k μ / (k.factorial : ℝ) : ℝ) : ℂ)),
    ⟨⟨k, rfl⟩, ⟨ProbabilityTheory.cumulant id k μ / (k.factorial : ℝ),
      (mem_cumulantQuotSet_iff μ _).mpr ⟨k, rfl⟩, rfl⟩⟩, rfl⟩

private lemma frequently_nhdsWithin_zero_of_pos_lt {P : ℂ → Prop} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ t : ℝ, 0 < t → t < δ → P (t : ℂ)) :
    ∃ᶠ z in 𝓝[≠] (0 : ℂ), P z := by
  let u : ℕ → ℂ := fun n ↦ ((δ / ((n : ℝ) + 2) : ℝ) : ℂ)
  have hu_ne : ∀ n : ℕ, u n ≠ 0 := fun n ↦ Complex.ofReal_ne_zero.mpr (by positivity)
  have hu_lim : Tendsto u atTop (𝓝 (0 : ℂ)) := by
    have hreal : Tendsto (fun n : ℕ ↦ δ / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) :=
      ((tendsto_const_div_atTop_nhds_zero_nat δ).comp (tendsto_add_atTop_nat 2)).congr fun n ↦ by
        simp [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat]
    exact (Complex.continuous_ofReal.tendsto 0).comp hreal
  refine (tendsto_nhdsWithin_iff.mpr ⟨hu_lim, Eventually.of_forall hu_ne⟩).frequently
    (Eventually.of_forall fun n ↦ ?_).frequently
  refine h (δ / ((n : ℝ) + 2)) (by positivity) ?_
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
  nlinarith

private lemma exists_poly_of_eventually_zero {f : PowerSeries ℂ} {N : ℕ}
    (hN : ∀ k ≥ N, PowerSeries.coeff k f = 0) :
    ∃ P : Polynomial ℂ, (P : PowerSeries ℂ) = f ∧ ∀ k : ℕ, P.coeff k = PowerSeries.coeff k f := by
  let P : Polynomial ℂ := ∑ j ∈ Finset.range N, Polynomial.monomial j (PowerSeries.coeff j f)
  have hcoeff : ∀ k : ℕ, P.coeff k = PowerSeries.coeff k f := by
    intro k
    change (Polynomial.lcoeff ℂ k) P = PowerSeries.coeff k f
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    by_cases hk : k < N
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [hjk]
      · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
    · rw [Finset.sum_eq_zero]
      · exact (hN k (by omega)).symm
      · intro j hj
        have hne : j ≠ k := by have := Finset.mem_range.mp hj; omega
        simp [hne]
  exact ⟨P, by ext k; rw [Polynomial.coeff_coe, hcoeff k], hcoeff⟩

private lemma iteratedDeriv_comp_neg_I_eq_mgf
    {μ : Measure ℝ} {δ : ℝ}
    (hsub : Set.Ioo (-δ) δ ⊆ ProbabilityTheory.integrableExpSet id μ)
    {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F (Metric.ball 0 δ))
    (hagree : ∀ y : ℝ, |y| < δ → F (-Complex.I * (y : ℂ)) = (ProbabilityTheory.mgf id μ y : ℂ)) :
    ∀ m : ℕ, ∀ y : ℝ, |y| < δ →
      (-Complex.I) ^ m * iteratedDeriv m F (-Complex.I * (y : ℂ)) =
        Complex.ofReal (iteratedDeriv m (ProbabilityTheory.mgf id μ) y) := by
  have hsub_int : Set.Ioo (-δ) δ ⊆ interior (ProbabilityTheory.integrableExpSet id μ) :=
    interior_maximal hsub isOpen_Ioo
  intro m
  induction m with
  | zero =>
    intro y hy
    simpa [iteratedDeriv_zero] using hagree y hy
  | succ m ih =>
    intro y hy
    have hyB : -Complex.I * (y : ℂ) ∈ Metric.ball (0 : ℂ) δ := by
      simpa [Metric.mem_ball, Complex.dist_eq, norm_mul, Complex.norm_I, Complex.norm_real] using hy
    have hdiffC : DifferentiableAt ℂ (iteratedDeriv m F) (-Complex.I * (y : ℂ)) := by
      rw [iteratedDeriv_eq_iterate]
      exact (hF.iterated_deriv m (-Complex.I * (y : ℂ)) hyB).differentiableAt
    have hline : HasDerivAt (fun s : ℝ ↦ -Complex.I * (s : ℂ)) (-Complex.I) y := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (-Complex.I)
    have hcompC : HasDerivAt (fun s : ℝ ↦ (-Complex.I) ^ m *
        iteratedDeriv m F (-Complex.I * (s : ℂ)))
        ((-Complex.I) ^ m * (deriv (iteratedDeriv m F) (-Complex.I * (y : ℂ)) * (-Complex.I)))
        y := (hdiffC.hasDerivAt.comp y hline).const_mul ((-Complex.I) ^ m)
    have hdiffR : DifferentiableAt ℝ (iteratedDeriv m (ProbabilityTheory.mgf id μ)) y :=
      ProbabilityTheory.differentiableAt_iteratedDeriv_mgf (hsub_int (abs_lt.mp hy)) m
    have hcompR : HasDerivAt
        (fun s : ℝ ↦ Complex.ofReal (iteratedDeriv m (ProbabilityTheory.mgf id μ) s))
        (Complex.ofReal (deriv (iteratedDeriv m (ProbabilityTheory.mgf id μ)) y)) y :=
      hdiffR.hasDerivAt.ofReal_comp
    have hev : (fun s : ℝ ↦ (-Complex.I) ^ m * iteratedDeriv m F (-Complex.I * (s : ℂ))) =ᶠ[𝓝 y]
        fun s : ℝ ↦ Complex.ofReal (iteratedDeriv m (ProbabilityTheory.mgf id μ) s) := by
      filter_upwards [isOpen_Ioo.eventually_mem (abs_lt.mp hy)] with s hs
      exact ih s (abs_lt.mpr hs)
    have huniq := (hcompC.congr_of_eventuallyEq hev.symm).unique hcompR
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    calc
      (-Complex.I) ^ (m + 1) * deriv (iteratedDeriv m F) (-Complex.I * (y : ℂ))
          = (-Complex.I) ^ m *
              (deriv (iteratedDeriv m F) (-Complex.I * (y : ℂ)) * (-Complex.I)) := by
            rw [pow_succ]; ring
      _ = Complex.ofReal (deriv (iteratedDeriv m (ProbabilityTheory.mgf id μ)) y) := huniq

/-- If `F` is analytic on `Metric.ball 0 R` (`0 < R`) and agrees with `charFun μ` on `(-δ, δ)`
(`0 < δ`), then `Set.Ioo (-R) R ⊆ ProbabilityTheory.integrableExpSet id μ`. -/
private lemma Ioo_subset_integrableExpSet_of_analyticOnNhd_local_charFun
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F (Metric.ball 0 R))
    (hagree : ∀ t : ℝ, |t| < δ → F (t : ℂ) = charFun μ t) :
    Set.Ioo (-R) R ⊆ ProbabilityTheory.integrableExpSet id μ := by
  let δ' : ℝ := min R δ
  have hδ' : 0 < δ' := lt_min hR hδ
  have hF_loc : AnalyticOnNhd ℂ F (Metric.ball 0 δ') :=
    hF.mono (Metric.ball_subset_ball (min_le_left R δ))
  have hagree_loc : ∀ t : ℝ, |t| < δ' → F (t : ℂ) = charFun μ t :=
    fun t ht ↦ hagree t (lt_of_lt_of_le ht (min_le_right R δ))
  have hsub_loc : Set.Ioo (-δ') δ' ⊆ ProbabilityTheory.integrableExpSet id μ :=
    MeasureTheory.Ioo_subset_integrableExpSet_of_analyticOnNhd_charFun hδ' hF_loc hagree_loc
  have h0_int : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet id μ) :=
    ProbabilityTheory.zero_mem_interior_integrableExpSet_of_Ioo_subset hδ' hsub_loc
  have hmom : ∀ m : ℕ, Integrable (fun x : ℝ ↦ x ^ m) μ :=
    ProbabilityTheory.integrable_pow_of_zero_mem_interior_integrableExpSet h0_int
  have hF_mgf : ∀ y : ℝ, |y| < δ' →
      F (-Complex.I * (y : ℂ)) = (ProbabilityTheory.mgf id μ y : ℂ) := by
    intro y hy
    have hyB : -Complex.I * (y : ℂ) ∈ Metric.ball (0 : ℂ) δ' := by
      simpa [Metric.mem_ball, Complex.dist_eq, norm_mul, Complex.norm_I, Complex.norm_real] using hy
    have h1 := MeasureTheory.complexMGF_I_mul_eq_on_ball_of_analyticOnNhd_charFun hδ' hF_loc
      hagree_loc hyB
    have hmul : Complex.I * (-Complex.I * (y : ℂ)) = (y : ℂ) := by
      rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    rw [hmul, ProbabilityTheory.complexMGF_ofReal] at h1
    exact h1.symm
  have hderiv_zero : ∀ m : ℕ,
      (-Complex.I) ^ m * iteratedDeriv m F 0 = (ProbabilityTheory.moment id m μ : ℂ) := by
    intro m
    have h1 := iteratedDeriv_comp_neg_I_eq_mgf hsub_loc hF_loc hF_mgf m 0 (by simpa using hδ')
    simpa [ProbabilityTheory.iteratedDeriv_mgf_zero_eq_moment h0_int m] using h1
  intro y hy
  set a : ℝ := |y|
  have ha_nonneg : 0 ≤ a := abs_nonneg y
  have hy_abs : a < R := abs_lt.mpr hy
  obtain ⟨s, has, hsR⟩ : ∃ s : ℝ, a < s ∧ s < R := ⟨(a + R) / 2, by linarith, by linarith⟩
  have hs_pos : 0 < s := lt_of_le_of_lt ha_nonneg has
  have hcb_sub : Metric.closedBall (0 : ℂ) s ⊆ Metric.ball (0 : ℂ) R :=
    Metric.closedBall_subset_ball hsR
  have hF_cl : DiffContOnCl ℂ F (Metric.ball 0 s) :=
    ⟨hF.differentiableOn.mono (Metric.ball_subset_ball hsR.le),
      hF.continuousOn.mono ((Metric.closure_ball_subset_closedBall).trans hcb_sub)⟩
  obtain ⟨M₀, hM₀⟩ := (isCompact_sphere (0 : ℂ) s).exists_bound_of_continuousOn
    (hF.continuousOn.mono (Metric.sphere_subset_closedBall.trans hcb_sub))
  set M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  have hM_bd : ∀ z ∈ Metric.sphere (0 : ℂ) s, ‖F z‖ ≤ M := fun z hz ↦
    (hM₀ z hz).trans (le_max_left M₀ 0)
  have hmom_bd : ∀ k : ℕ,
      ∫ x : ℝ, x ^ (2 * k) ∂μ ≤ M * ((2 * k).factorial : ℝ) / s ^ (2 * k) := by
    intro k
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      (2 * k) hs_pos hF_cl hM_bd
    have hnonneg : 0 ≤ ∫ x : ℝ, x ^ (2 * k) ∂μ :=
      integral_nonneg fun x ↦ (even_two.mul_right k).pow_nonneg x
    have hnorm_eq : ‖iteratedDeriv (2 * k) F 0‖ = ∫ x : ℝ, x ^ (2 * k) ∂μ := by
      have h1 := congr_arg norm (hderiv_zero (2 * k))
      rw [norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul, Complex.norm_real] at h1
      change ‖iteratedDeriv (2 * k) F 0‖ = ‖∫ x : ℝ, x ^ (2 * k) ∂μ‖ at h1
      rwa [Real.norm_of_nonneg hnonneg] at h1
    rw [hnorm_eq] at hcauchy
    simpa [mul_comm] using hcauchy
  have hterm_bd : ∀ k : ℕ,
      ∫⁻ x : ℝ, ENNReal.ofReal ((a * x) ^ (2 * k) / ((2 * k).factorial : ℝ)) ∂μ ≤
        ENNReal.ofReal (M * (a / s) ^ (2 * k)) := by
    intro k
    have hrew : ∀ x : ℝ, (a * x) ^ (2 * k) / ((2 * k).factorial : ℝ) =
        (a ^ (2 * k) / ((2 * k).factorial : ℝ)) * x ^ (2 * k) := fun x ↦ by
      rw [mul_pow, div_mul_eq_mul_div]
    simp_rw [hrew]
    rw [← ofReal_integral_eq_lintegral_ofReal ((hmom (2 * k)).const_mul _)
      (Filter.Eventually.of_forall fun x ↦
        mul_nonneg (by positivity) ((even_two.mul_right k).pow_nonneg x))]
    apply ENNReal.ofReal_le_ofReal
    rw [integral_const_mul]
    have hfac_pos : (0 : ℝ) < ((2 * k).factorial : ℝ) := by positivity
    calc
      a ^ (2 * k) / ((2 * k).factorial : ℝ) * ∫ x : ℝ, x ^ (2 * k) ∂μ
          ≤ a ^ (2 * k) / ((2 * k).factorial : ℝ) *
              (M * ((2 * k).factorial : ℝ) / s ^ (2 * k)) := by gcongr; exact hmom_bd k
      _ = M * (a / s) ^ (2 * k) := by rw [div_pow]; field_simp [hfac_pos.ne', hs_pos.ne']
  have hcosh_eq : ∀ x : ℝ,
      ENNReal.ofReal (Real.cosh (a * x)) =
        ∑' k : ℕ, ENNReal.ofReal ((a * x) ^ (2 * k) / ((2 * k).factorial : ℝ)) := fun x ↦ by
    have hsum := Real.hasSum_cosh (a * x)
    rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ div_nonneg ((even_two.mul_right k).pow_nonneg (a * x)) (by positivity))
      hsum.summable]
  have hgeom_summable : Summable (fun k : ℕ ↦ M * (a / s) ^ (2 * k)) := by
    have hq_lt : (a / s) ^ 2 < 1 := by
      have hdiv_lt : a / s < 1 := (div_lt_one hs_pos).mpr has
      have hdiv_nn : 0 ≤ a / s := div_nonneg ha_nonneg hs_pos.le
      nlinarith
    have hpow : (fun k : ℕ ↦ M * (a / s) ^ (2 * k)) = fun k : ℕ ↦ M * ((a / s) ^ 2) ^ k := by
      ext k; rw [pow_mul]
    rw [hpow]
    exact (summable_geometric_of_lt_one (sq_nonneg _) hq_lt).mul_left M
  have hcosh_lt_top : ∫⁻ x : ℝ, ENNReal.ofReal (Real.cosh (a * x)) ∂μ < ⊤ := by
    calc
      ∫⁻ x : ℝ, ENNReal.ofReal (Real.cosh (a * x)) ∂μ
          = ∫⁻ x : ℝ, ∑' k : ℕ,
              ENNReal.ofReal ((a * x) ^ (2 * k) / ((2 * k).factorial : ℝ)) ∂μ := by
            simp_rw [hcosh_eq]
      _ = ∑' k : ℕ,
            ∫⁻ x : ℝ, ENNReal.ofReal ((a * x) ^ (2 * k) / ((2 * k).factorial : ℝ)) ∂μ :=
            lintegral_tsum fun k ↦ (Measurable.ennreal_ofReal (by fun_prop)).aemeasurable
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (M * (a / s) ^ (2 * k)) := tsum_le_tsum hterm_bd
      _ = ENNReal.ofReal (∑' k : ℕ, M * (a / s) ^ (2 * k)) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hgeom_summable).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  change Integrable (fun x : ℝ ↦ Real.exp (y * x)) μ
  refine ⟨(Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x ↦ (Real.exp_pos _).le)]
  have hexp_le : ∀ x : ℝ,
      ENNReal.ofReal (Real.exp (y * x)) ≤
        ENNReal.ofReal 2 * ENNReal.ofReal (Real.cosh (a * x)) := fun x ↦ by
    rw [← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.cosh_eq]
    have h1 : Real.exp (y * x) ≤ Real.exp (a * |x|) :=
      Real.exp_le_exp.mpr ((le_abs_self (y * x)).trans (abs_mul y x).le)
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx] at h1; linarith [Real.exp_pos (-(a * x))]
    · rw [abs_of_neg hx, mul_neg] at h1; linarith [Real.exp_pos (a * x)]
  calc
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (y * x)) ∂μ
        ≤ ∫⁻ x : ℝ, ENNReal.ofReal 2 * ENNReal.ofReal (Real.cosh (a * x)) ∂μ :=
          lintegral_mono hexp_le
    _ = ENNReal.ofReal 2 * ∫⁻ x : ℝ, ENNReal.ofReal (Real.cosh (a * x)) ∂μ :=
          lintegral_const_mul _ (Measurable.ennreal_ofReal (by fun_prop))
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hcosh_lt_top

/-- Two continuous complex functions on a convex set with equal exponentials that agree at one
point coincide everywhere on the set. -/
private lemma eqOn_of_exp_eq_on_convex {V : Set ℂ} (hV : Convex ℝ V) {f g : ℂ → ℂ}
    (hf : ContinuousOn f V) (hg : ContinuousOn g V)
    (hexp : ∀ z ∈ V, Complex.exp (f z) = Complex.exp (g z))
    {w₀ : ℂ} (hw₀ : w₀ ∈ V) (h0 : f w₀ = g w₀) :
    ∀ z ∈ V, f z = g z := by
  intro z hz
  let γ : ℝ → ℂ := fun t ↦ (1 - t) • w₀ + t • z
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ V := fun t ht ↦
    hV hw₀ hz (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  let φ : ℝ → ℝ := fun t ↦ ((f (γ t) - g (γ t)) / (2 * Real.pi * Complex.I)).re
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
    Complex.continuous_re.comp_continuousOn
      (((hf.comp hγ_cont.continuousOn hγ_mem).sub
        (hg.comp hγ_cont.continuousOn hγ_mem)).div_const _)
  have hφ_int : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ k : ℤ, φ t = (k : ℝ) := by
    intro t ht
    have h1 : Complex.exp (f (γ t) - g (γ t)) = 1 := by
      rw [Complex.exp_sub, hexp (γ t) (hγ_mem t ht), div_self (Complex.exp_ne_zero _)]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
    exact ⟨k, by dsimp only [φ]; rw [hk, mul_div_cancel_right₀ _ h2pi_ne]; simp⟩
  have hφ0 : φ 0 = 0 := by simp [φ, γ, h0]
  have hφ1 : φ 1 = 0 := by
    by_contra hne
    obtain ⟨k, hk⟩ := hφ_int 1 ⟨zero_le_one, le_rfl⟩
    have hk_ne : k ≠ 0 := fun h0' ↦ hne (by rw [hk, h0', Int.cast_zero])
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt
    · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      have hmem : (-1 / 2 : ℝ) ∈ Set.uIcc (φ 0) (φ 1) := by
        rw [hφ0, hk, Set.uIcc_of_ge (by linarith)]; exact ⟨by linarith, by norm_num⟩
      obtain ⟨t₀, ht₀, hval⟩ := intermediate_value_uIcc
        (by simpa [Set.uIcc_of_le zero_le_one] using hφ_cont) hmem
      obtain ⟨m, hm⟩ := hφ_int t₀ (by simpa [Set.uIcc_of_le zero_le_one] using ht₀)
      have h2m : (2 * m : ℤ) = -1 := by
        exact_mod_cast (by linarith [hm.symm.trans hval] : (2 * (m : ℝ)) = (-1 : ℝ))
      omega
    · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
      have hmem : (1 / 2 : ℝ) ∈ Set.uIcc (φ 0) (φ 1) := by
        rw [hφ0, hk, Set.uIcc_of_le (by linarith)]; exact ⟨by norm_num, by linarith⟩
      obtain ⟨t₀, ht₀, hval⟩ := intermediate_value_uIcc
        (by simpa [Set.uIcc_of_le zero_le_one] using hφ_cont) hmem
      obtain ⟨m, hm⟩ := hφ_int t₀ (by simpa [Set.uIcc_of_le zero_le_one] using ht₀)
      have h2m : (2 * m : ℤ) = 1 := by
        exact_mod_cast (by linarith [hm.symm.trans hval] : (2 * (m : ℝ)) = (1 : ℝ))
      omega
  have h1 : Complex.exp (f z - g z) = 1 := by
    rw [Complex.exp_sub, hexp z hz, div_self (Complex.exp_ne_zero _)]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
  have hk0 : (k : ℝ) = 0 := by
    have hcalc : φ 1 = (k : ℝ) := by
      dsimp only [φ]
      rw [show γ 1 = z by simp [γ], hk, mul_div_cancel_right₀ _ h2pi_ne]
      simp
    linarith
  have hk_int : k = 0 := by exact_mod_cast hk0
  rw [hk_int, Int.cast_zero, zero_mul] at hk
  exact sub_eq_zero.mp hk

/-- The open horizontal strip `{z : ℂ | |z.im| < 1}` is convex. -/
private lemma convex_unitStrip : Convex ℝ {z : ℂ | |z.im| < 1} := by
  intro x hx y hy a b ha hb hab
  change |(a • x + b • y).im| < 1
  have him : (a • x + b • y).im = a * x.im + b * y.im := by simp [Complex.real_smul]
  rw [him]
  have htri : |a * x.im + b * y.im| ≤ a * |x.im| + b * |y.im| := by
    calc
      |a * x.im + b * y.im| ≤ |a * x.im| + |b * y.im| := abs_add_le _ _
      _ = a * |x.im| + b * |y.im| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hx' : |x.im| < 1 := hx
  have hy' : |y.im| < 1 := hy
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; linarith
  · nlinarith

/-- Removing a finite set from the open horizontal strip `{z : ℂ | |z.im| < 1}` leaves a
preconnected set. -/
private lemma isPreconnected_unitStrip_diff_finite {F : Set ℂ} (hF : F.Finite) :
    IsPreconnected ({z : ℂ | |z.im| < 1} \ F) := by
  set S : Set ℂ := {z : ℂ | |z.im| < 1}
  obtain ⟨y₀, hy₀_Ioo, hy₀_not⟩ :=
    ((Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).sdiff (hF.image Complex.im)).nonempty
  have hy₀_abs : |y₀| < 1 := abs_lt.mpr hy₀_Ioo
  let L : Set ℂ := {z : ℂ | z.im = y₀}
  have hL_sub : L ⊆ S \ F := fun z hz ↦
    ⟨by change |z.im| < 1; rw [hz]; exact hy₀_abs, fun hzF ↦ hy₀_not ⟨z, hzF, hz⟩⟩
  have hL_pre : IsPreconnected L := by
    have hEq : L = (fun x : ℝ ↦ (x : ℂ) + (y₀ : ℂ) * Complex.I) '' Set.univ := by
      ext z
      refine ⟨fun hz ↦ ⟨z.re, Set.mem_univ _, Complex.ext (by simp) (by simpa using hz.symm)⟩, ?_⟩
      rintro ⟨x, -, rfl⟩
      simp [L]
    rw [hEq]
    exact isPreconnected_univ.image _ (Complex.continuous_ofReal.add continuous_const).continuousOn
  have hp₀ : ((0 : ℝ) : ℂ) + (y₀ : ℂ) * Complex.I ∈ L := by simp [L]
  have hjoin : ∀ a ∈ S \ F, ∃ T : Set ℂ, IsPreconnected T ∧ T ⊆ S \ F ∧
      a ∈ T ∧ ((0 : ℝ) : ℂ) + (y₀ : ℂ) * Complex.I ∈ T := by
    intro a ha
    by_cases hay : a.im = y₀
    · exact ⟨L, hL_pre, hL_sub, hay, hp₀⟩
    · let bad : ℂ → ℝ := fun f ↦
        let t := (f.im - a.im) / (y₀ - a.im)
        (f.re - (1 - t) * a.re) / t
      obtain ⟨x, -, hx_not⟩ := (Set.infinite_univ.sdiff (hF.image bad)).nonempty
      let b : ℂ := (x : ℂ) + (y₀ : ℂ) * Complex.I
      have hbL : b ∈ L := by simp [b, L]
      let seg : Set ℂ := (fun t : ℝ ↦ (1 - t) • a + t • b) '' Set.Icc 0 1
      have hseg_pre : IsPreconnected seg :=
        isPreconnected_Icc.image _
          (((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)).continuousOn
      have hseg_sub : seg ⊆ S \ F := by
        rintro _ ⟨t, ht, rfl⟩
        refine ⟨convex_unitStrip ha.1 (hL_sub hbL).1 (sub_nonneg.mpr ht.2) ht.1 (by ring), ?_⟩
        intro hf
        dsimp only at hf
        set f : ℂ := (1 - t) • a + t • b
        have ht0 : t ≠ 0 := fun h0 ↦ ha.2 (by rwa [show f = a by simp [f, h0]] at hf)
        have hfim : f.im = (1 - t) * a.im + t * y₀ := by simp [f, b, Complex.real_smul]
        have hfre : f.re = (1 - t) * a.re + t * x := by simp [f, b, Complex.real_smul]
        have ht_eq : t = (f.im - a.im) / (y₀ - a.im) :=
          (eq_div_iff (sub_ne_zero.mpr (Ne.symm hay))).mpr (by linarith)
        have hx_eq : bad f = x := by
          dsimp only [bad]; rw [← ht_eq, hfre]; field_simp [ht0]; ring
        exact hx_not ⟨f, hf, hx_eq⟩
      refine ⟨L ∪ seg, hL_pre.union' ⟨b, hbL, ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩⟩ hseg_pre,
        Set.union_subset hL_sub hseg_sub, Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩, Or.inl hp₀⟩
  intro U V hU hV hsub ⟨a, ha_SF, ha_U⟩ ⟨c, hc_SF, hc_V⟩
  obtain ⟨Ta, hTa_pre, hTa_sub, ha_Ta, hp₀_Ta⟩ := hjoin a ha_SF
  obtain ⟨Tc, hTc_pre, hTc_sub, hc_Tc, hp₀_Tc⟩ := hjoin c hc_SF
  obtain ⟨w, hwT, hwUV⟩ := (hTa_pre.union' ⟨_, hp₀_Ta, hp₀_Tc⟩ hTc_pre) U V hU hV
    ((Set.union_subset hTa_sub hTc_sub).trans hsub) ⟨a, Or.inl ha_Ta, ha_U⟩ ⟨c, Or.inr hc_Tc, hc_V⟩
  exact ⟨w, (Set.union_subset hTa_sub hTc_sub) hwT, hwUV⟩

/-- Classification of nonzero complex polynomials whose roots are all simple and lie in `{I, -I}`.
-/
private lemma classify_simple_poly_roots_subset_I_neg_I {Q : Polynomial ℂ} (hQ : Q ≠ 0)
    (hroots : ∀ ζ : ℂ, Q.eval ζ = 0 → ζ = Complex.I ∨ ζ = -Complex.I)
    (hsimple : ∀ ζ : ℂ, Q.eval ζ = 0 → Q.derivative.eval ζ ≠ 0) :
    (∃ c : ℂ, c ≠ 0 ∧ Q = Polynomial.C c) ∨
    (∃ c : ℂ, c ≠ 0 ∧ Q = Polynomial.C c * (1 + Polynomial.C Complex.I * Polynomial.X)) ∨
    (∃ c : ℂ, c ≠ 0 ∧ Q = Polynomial.C c * (1 - Polynomial.C Complex.I * Polynomial.X)) ∨
    (∃ c : ℂ, c ≠ 0 ∧ Q = Polynomial.C c * (1 + Polynomial.X ^ 2)) := by
  by_cases hdeg0 : Q.natDegree = 0
  · left
    have hQeq := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    exact ⟨Q.coeff 0, fun h0 ↦ hQ (by rwa [h0, map_zero] at hQeq), hQeq⟩
  · have hdeg_ne : Q.degree ≠ 0 := by rw [Polynomial.degree_eq_natDegree hQ]; exact_mod_cast hdeg0
    obtain ⟨ζ₁, hζ₁⟩ := IsAlgClosed.exists_root Q hdeg_ne
    have hζ₁_eval : Q.eval ζ₁ = 0 := hζ₁
    obtain ⟨Q₁, hQ₁⟩ := Polynomial.dvd_iff_isRoot.mpr hζ₁
    have hQ₁_ne : Q₁ ≠ 0 := fun h0 ↦ hQ (by rw [hQ₁, h0, mul_zero])
    have hQ₁_ne_ζ₁ : Q₁.eval ζ₁ ≠ 0 := by
      have hderiv := congr_arg (fun p : Polynomial ℂ ↦ p.derivative.eval ζ₁) hQ₁
      simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C,
        sub_zero, one_mul, sub_self, zero_mul, add_zero] at hderiv
      rw [← hderiv]
      exact hsimple ζ₁ hζ₁_eval
    have hQ₁_roots : ∀ ζ : ℂ, Q₁.eval ζ = 0 → ζ = -ζ₁ := by
      intro ζ hζ
      have hQζ : Q.eval ζ = 0 := by rw [hQ₁, Polynomial.eval_mul, hζ, mul_zero]
      have hne : ζ ≠ ζ₁ := fun h ↦ hQ₁_ne_ζ₁ (h ▸ hζ)
      rcases hroots ζ₁ hζ₁_eval with rfl | rfl <;> rcases hroots ζ hQζ with rfl | rfl
      · exact absurd rfl hne
      · rfl
      · simp
      · exact absurd rfl hne
    by_cases hdeg1 : Q₁.natDegree = 0
    · set c₀ : ℂ := Q₁.coeff 0
      have hQ₁eq : Q₁ = Polynomial.C c₀ := Polynomial.eq_C_of_natDegree_eq_zero hdeg1
      have hc : c₀ ≠ 0 := fun h0 ↦ hQ₁_ne (by rwa [h0, map_zero] at hQ₁eq)
      have hI2 : Polynomial.C Complex.I * Polynomial.C Complex.I = -1 := by
        rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
      rcases hroots ζ₁ hζ₁_eval with rfl | rfl
      · right; left
        refine ⟨-Complex.I * c₀, mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hc, ?_⟩
        rw [hQ₁, hQ₁eq]
        simp only [map_mul, map_neg]
        linear_combination (Polynomial.C c₀ * Polynomial.X) * hI2
      · right; right; left
        refine ⟨Complex.I * c₀, mul_ne_zero Complex.I_ne_zero hc, ?_⟩
        rw [hQ₁, hQ₁eq]
        simp only [map_mul, map_neg]
        linear_combination (Polynomial.C c₀ * Polynomial.X) * hI2
    · have hdeg1_ne : Q₁.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hQ₁_ne]; exact_mod_cast hdeg1
      obtain ⟨ζ₂, hζ₂⟩ := IsAlgClosed.exists_root Q₁ hdeg1_ne
      obtain ⟨Q₂, hQ₂⟩ := Polynomial.dvd_iff_isRoot.mpr hζ₂
      have hQ₂_ne : Q₂ ≠ 0 := fun h0 ↦ hQ₁_ne (by rw [hQ₂, h0, mul_zero])
      have hprod_eq : (Polynomial.X - Polynomial.C ζ₁) * (Polynomial.X - Polynomial.C ζ₂) =
          1 + Polynomial.X ^ 2 := by
        rw [hQ₁_roots ζ₂ hζ₂, map_neg]
        have hsq : ζ₁ ^ 2 = -1 := by
          rcases hroots ζ₁ hζ₁_eval with rfl | rfl <;> simp [Complex.I_sq]
        have hfact : (Polynomial.X - Polynomial.C ζ₁) * (Polynomial.X - -Polynomial.C ζ₁) =
            Polynomial.X ^ 2 - Polynomial.C (ζ₁ ^ 2) := by rw [map_pow]; ring
        rw [hfact, hsq, map_neg, map_one]; ring
      have hQ_fac : Q = (1 + Polynomial.X ^ 2) * Q₂ := by rw [hQ₁, hQ₂, ← mul_assoc, hprod_eq]
      have hdeg2 : Q₂.natDegree = 0 := by
        by_contra hdeg2_ne
        have hdeg2' : Q₂.degree ≠ 0 := by
          rw [Polynomial.degree_eq_natDegree hQ₂_ne]; exact_mod_cast hdeg2_ne
        obtain ⟨ζ₃, hζ₃⟩ := IsAlgClosed.exists_root Q₂ hdeg2'
        have hQζ₃ : Q.eval ζ₃ = 0 := by rw [hQ_fac, Polynomial.eval_mul, hζ₃, mul_zero]
        have h1sq : (1 + Polynomial.X ^ 2 : Polynomial ℂ).eval ζ₃ = 0 := by
          rcases hroots ζ₃ hQζ₃ with rfl | rfl <;> simp [Complex.I_sq]
        have hderiv := congr_arg (fun p : Polynomial ℂ ↦ p.derivative.eval ζ₃) hQ_fac
        rw [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_mul, hζ₃, h1sq, mul_zero, zero_mul, add_zero] at hderiv
        exact hsimple ζ₃ hQζ₃ hderiv
      have hQ₂eq := Polynomial.eq_C_of_natDegree_eq_zero hdeg2
      have hc : Q₂.coeff 0 ≠ 0 := fun h0 ↦ hQ₂_ne (by rwa [h0, map_zero] at hQ₂eq)
      right; right; right
      refine ⟨Q₂.coeff 0, hc, ?_⟩
      rw [hQ_fac, mul_comm]
      exact congrArg (· * (1 + Polynomial.X ^ 2)) hQ₂eq

/-- Uniqueness of complex power series coefficients on an open disk around `0`. -/
private lemma coeff_eq_of_hasSum_eq_on_ball {a b : ℕ → ℂ} {f : ℂ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (ha : ∀ z ∈ Metric.ball (0 : ℂ) δ, HasSum (fun n : ℕ ↦ a n * z ^ n) (f z))
    (hb : ∀ z ∈ Metric.ball (0 : ℂ) δ, HasSum (fun n : ℕ ↦ b n * z ^ n) (f z)) :
    ∀ n : ℕ, a n = b n := by
  have hfps : ∀ (c : ℕ → ℂ),
      (∀ z ∈ Metric.ball (0 : ℂ) δ, HasSum (fun n : ℕ ↦ c n * z ^ n) (f z)) →
      HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
    intro c hc
    set p := FormalMultilinearSeries.ofScalars ℂ c
    have hhalf_mem : ((δ / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) δ := by
      simp only [Metric.mem_ball, Complex.dist_eq, sub_zero, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ δ / 2)]
      linarith
    have htend : Tendsto (fun n : ℕ ↦ ‖p n‖ * (δ / 2) ^ n) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ ‖c n * ((δ / 2 : ℝ) : ℂ) ^ n‖) atTop (𝓝 0) := by
        simpa using (hc _ hhalf_mem).summable.tendsto_atTop_zero.norm
      refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) h0
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ δ / 2)]
      have hmk : ‖ContinuousMultilinearMap.mkPiAlgebraFin ℂ n ℂ‖ ≤ 1 := by
        rw [ContinuousMultilinearMap.norm_mkPiAlgebraFin]
      have hpn : ‖p n‖ ≤ ‖c n‖ := by
        dsimp only [p, FormalMultilinearSeries.ofScalars]
        rw [norm_smul]
        exact mul_le_of_le_one_right (norm_nonneg _) hmk
      exact mul_le_mul_of_nonneg_right hpn (by positivity)
    have hrad : ENNReal.ofReal (δ / 2) ≤ p.radius := by
      rw [ENNReal.ofReal_eq_coe_nnreal (by positivity : (0 : ℝ) ≤ δ / 2)]
      exact p.le_radius_of_tendsto (r := ⟨δ / 2, by positivity⟩) htend
    refine ⟨ENNReal.ofReal (δ / 2), ⟨hrad, ENNReal.ofReal_pos.mpr (by positivity), fun {y} hy ↦ ?_⟩⟩
    have hyB : y ∈ Metric.ball (0 : ℂ) δ := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm] at hy
      have hlt : ‖y‖ < δ / 2 := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hy
      simp only [Metric.mem_ball, Complex.dist_eq, sub_zero]
      linarith
    simpa [p, FormalMultilinearSeries.ofScalars, ContinuousMultilinearMap.mkPiRing_apply,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm] using hc y hyB
  have heq := (hfps a ha).eq_formalMultilinearSeries (hfps b hb)
  intro n
  have h1 := congr_arg (fun q : FormalMultilinearSeries ℂ ℂ ℂ ↦ q n (fun _ ↦ 1)) heq
  simpa [FormalMultilinearSeries.ofScalars] using h1

/-! ### Theorem 3.1 and its remark -/

/-- The linear-denominator rational form `P(z) / (1 ± I * z)` is a special case of the
quadratic-denominator form `Q(z) / (1 + z ^ 2)` away from `±I`. -/
theorem eqc2_is_special_case_of_eqc3 (P : Polynomial ℂ) :
    (∃ Q : Polynomial ℂ, ∀ z : ℂ, z ≠ Complex.I → z ≠ -Complex.I →
      P.eval z / (1 + Complex.I * z) = Q.eval z / (1 + z ^ 2)) ∧
    (∃ Q : Polynomial ℂ, ∀ z : ℂ, z ≠ Complex.I → z ≠ -Complex.I →
      P.eval z / (1 - Complex.I * z) = Q.eval z / (1 + z ^ 2)) := by
  have h1z2 : ∀ z : ℂ, z ≠ Complex.I → z ≠ -Complex.I → (1 : ℂ) + z ^ 2 ≠ 0 := by
    intro z h1 h2 h0
    have hfac : (z - Complex.I) * (z + Complex.I) = 0 := by
      calc
        (z - Complex.I) * (z + Complex.I) = z ^ 2 - Complex.I ^ 2 := by ring
        _ = 1 + z ^ 2 := by rw [Complex.I_sq]; ring
        _ = 0 := h0
    rcases mul_eq_zero.mp hfac with ha | hb
    · exact h1 (sub_eq_zero.mp ha)
    · exact h2 (eq_neg_of_add_eq_zero_left hb)
  have hplus : ∀ z : ℂ, z ≠ Complex.I → (1 : ℂ) + Complex.I * z ≠ 0 := by
    intro z h1 h0
    apply h1
    have hmul := congr_arg (fun w : ℂ ↦ -Complex.I * w) h0
    simp only [mul_add, mul_one, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul,
      mul_zero] at hmul
    exact eq_of_sub_eq_zero (by linear_combination hmul)
  have hminus : ∀ z : ℂ, z ≠ -Complex.I → (1 : ℂ) - Complex.I * z ≠ 0 := by
    intro z h2 h0
    apply h2
    have hmul := congr_arg (fun w : ℂ ↦ Complex.I * w) h0
    simp only [mul_sub, mul_one, ← mul_assoc, Complex.I_mul_I, neg_one_mul, sub_neg_eq_add,
      mul_zero] at hmul
    exact eq_neg_of_add_eq_zero_right hmul
  constructor
  · refine ⟨P * (1 - Polynomial.C Complex.I * Polynomial.X), fun z h1 h2 ↦ ?_⟩
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C,
      Polynomial.eval_X]
    field_simp [hplus z h1, h1z2 z h1 h2]
    ring_nf
    simp [Complex.I_sq]
  · refine ⟨P * (1 + Polynomial.C Complex.I * Polynomial.X), fun z h1 h2 ↦ ?_⟩
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_C,
      Polynomial.eval_X]
    field_simp [hminus z h2, h1z2 z h1 h2]
    ring_nf
    simp [Complex.I_sq]

/-- Helper for rewriting rational representations `P / (C c * R)` as `(C c⁻¹ * P) / R` on the unit
disk and on the real line. -/
private lemma rational_cumulant_branch {μ : Measure ℝ} {P Q R : Polynomial ℂ} {c : ℂ} (hc : c ≠ 0)
    (hQeq : Q = Polynomial.C c * R)
    (hQ_roots_I : ∀ ζ : ℂ, Q.eval ζ = 0 → ζ = Complex.I ∨ ζ = -Complex.I)
    (hsum_ball : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ cumulantCoeff μ k * z ^ k) (P.eval z / Q.eval z))
    (hG_strip : ∀ z ∈ ({w : ℂ | |w.im| < 1} \ {w : ℂ | Q.eval w = 0}),
      ProbabilityTheory.complexMGF id μ (Complex.I * z) = Complex.exp (P.eval z / Q.eval z)) :
    (∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦
      Complex.I ^ k * ((ProbabilityTheory.cumulant id k μ / (k.factorial : ℝ) : ℝ) : ℂ) * z ^ k)
      ((Polynomial.C c⁻¹ * P).eval z / R.eval z)) ∧
    (∀ t : ℝ, charFun μ t = Complex.exp ((Polynomial.C c⁻¹ * P).eval (t : ℂ) / R.eval (t : ℂ))) :=
  by
  have hdiv : ∀ z : ℂ, P.eval z / Q.eval z = (Polynomial.C c⁻¹ * P).eval z / R.eval z := by
    intro z
    rw [hQeq, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C]
    field_simp [hc]
  refine ⟨fun z hz ↦ ?_, fun t ↦ ?_⟩
  · have h1 := hsum_ball z hz
    rw [hdiv z] at h1
    exact h1
  · have hQt : Q.eval (t : ℂ) ≠ 0 := by
      intro h0
      rcases hQ_roots_I (t : ℂ) h0 with h1 | h1 <;>
        · have him := congr_arg Complex.im h1; simp at him
    have hGt := hG_strip (t : ℂ) ⟨by simp, hQt⟩
    rw [MeasureTheory.complexMGF_I_mul_ofReal, hdiv (t : ℂ)] at hGt
    exact hGt

/-- Classification of non-degenerate probability distributions on `ℝ` whose characteristic function
is analytic in a disk around zero and whose set of normalized cumulants `{κ_k / k!}` is finite:
the cumulant series converges on the open unit disk and extends to either a Gaussian quadratic
polynomial, a rational function `P(z) / (1 ± I * z)`, or a rational function `P(z) / (1 + z ^ 2)`
satisfying `charFun μ t = Complex.exp (g t)` for all real `t`. -/
theorem theorem_3_1 {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hnd : IsNonDegenerate μ) {r : ℝ} (hanal : IsAnalyticCharFunAtZero μ r)
    (hfin : (cumulantQuotSet μ).Finite) :
    (∃ (σ a : ℝ), 0 < σ ∧
      (∀ z : ℂ, HasSum (fun k : ℕ ↦
        Complex.I ^ k * ((ProbabilityTheory.cumulant id k μ / (k.factorial : ℝ) : ℝ) : ℂ) * z ^ k)
        (-((σ : ℂ) ^ 2) * z ^ 2 + Complex.I * (a : ℂ) * z)) ∧
      (∀ t : ℝ, charFun μ t =
        Complex.exp (-((σ : ℂ) ^ 2) * (t : ℂ) ^ 2 + Complex.I * (a : ℂ) * (t : ℂ)))) ∨
    (∃ P : Polynomial ℂ,
      ((∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦
          Complex.I ^ k * ((ProbabilityTheory.cumulant id k μ / (k.factorial : ℝ) : ℝ) : ℂ) *
            z ^ k)
          (P.eval z / (1 + Complex.I * z))) ∧
        (∀ t : ℝ, charFun μ t = Complex.exp (P.eval (t : ℂ) / (1 + Complex.I * (t : ℂ))))) ∨
      ((∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦
          Complex.I ^ k * ((ProbabilityTheory.cumulant id k μ / (k.factorial : ℝ) : ℝ) : ℂ) *
            z ^ k)
          (P.eval z / (1 - Complex.I * z))) ∧
        (∀ t : ℝ, charFun μ t = Complex.exp (P.eval (t : ℂ) / (1 - Complex.I * (t : ℂ)))))) ∨
    (∃ P : Polynomial ℂ,
      (∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦
        Complex.I ^ k * ((ProbabilityTheory.cumulant id k μ / (k.factorial : ℝ) : ℝ) : ℂ) * z ^ k)
        (P.eval z / (1 + z ^ 2))) ∧
      (∀ t : ℝ, charFun μ t = Complex.exp (P.eval (t : ℂ) / (1 + (t : ℂ) ^ 2)))) := by
  classical
  -- Step 1: Unpack local analyticity and obtain the local cumulant power series expansion.
  rw [isAnalyticCharFunAtZero_iff] at hanal
  obtain ⟨hr, F₀, hF₀_an, hF₀_agree⟩ := hanal
  have hsub_r : Set.Ioo (-r) r ⊆ ProbabilityTheory.integrableExpSet id μ :=
    MeasureTheory.Ioo_subset_integrableExpSet_of_analyticOnNhd_charFun hr hF₀_an hF₀_agree
  obtain ⟨ε, hε, hslit, _, _, hsum_cgf⟩ :=
    ProbabilityTheory.exists_ball_differentiableOn_hasSum_complexCGF_of_Ioo_subset hr hsub_r
  let g : PowerSeries ℂ := cumulantSeries μ
  have hfin_g : (Set.range (fun k : ℕ ↦ PowerSeries.coeff k g)).Finite :=
    finite_range_coeff_cumulantSeries hfin
  have hcoeff0 : cumulantCoeff μ 0 = 0 := by
    simp [cumulantCoeff, ProbabilityTheory.cumulant_zero_right]
  have hlocal_sum : ∀ z ∈ Metric.ball (0 : ℂ) ε,
      HasSum (fun k : ℕ ↦ cumulantCoeff μ k * z ^ k)
        (ProbabilityTheory.complexCGF id μ (Complex.I * z)) := by
    intro z hz
    have hIz : Complex.I * z ∈ Metric.ball (0 : ℂ) ε := by
      simpa [Metric.mem_ball, Complex.dist_eq, norm_mul, Complex.norm_I] using hz
    have h2 : HasSum (fun n : ℕ ↦ cumulantCoeff μ (n + 1) * z ^ (n + 1))
        (ProbabilityTheory.complexCGF id μ (Complex.I * z) -
          ∑ i ∈ Finset.range 1, cumulantCoeff μ i * z ^ i) := by
      simp only [Finset.sum_range_one, pow_zero, mul_one, hcoeff0, sub_zero]
      refine (hsum_cgf (Complex.I * z) hIz).congr_fun fun n ↦ ?_
      simp only [cumulantCoeff, mul_pow, Complex.ofReal_div, Complex.ofReal_natCast]
      ring
    exact (hasSum_nat_add_iff' 1).mp h2
  have hlocal_exp : ∀ z ∈ Metric.ball (0 : ℂ) ε,
      Complex.exp (g.evalSeries z) = ProbabilityTheory.complexMGF id μ (Complex.I * z) := by
    intro z hz
    have hIz : Complex.I * z ∈ Metric.ball (0 : ℂ) ε := by
      simpa [Metric.mem_ball, Complex.dist_eq, norm_mul, Complex.norm_I] using hz
    have heval : g.evalSeries z = ProbabilityTheory.complexCGF id μ (Complex.I * z) := by
      rw [PowerSeries.evalSeries_def]
      simpa [g, coeff_cumulantSeries] using (hlocal_sum z hz).tsum_eq
    rw [heval, ProbabilityTheory.complexCGF_def,
      Complex.exp_log (Complex.slitPlane_ne_zero (hslit _ hIz).2)]
  -- Step 2: Split between the polynomial case and the radius-1 case.
  by_cases hpoly : ∃ N : ℕ, ∀ k ≥ N, PowerSeries.coeff k g = 0
  · -- Case A: `g` is a polynomial; apply Marcinkiewicz's theorem.
    obtain ⟨N, hN⟩ := hpoly
    obtain ⟨P, hP_coe, hP_coeff⟩ := exists_poly_of_eventually_zero hN
    have hP_sum : ∀ z : ℂ, HasSum (fun k : ℕ ↦ cumulantCoeff μ k * z ^ k) (P.eval z) := by
      intro z
      have hzero : ∀ k ∉ Finset.range N, cumulantCoeff μ k * z ^ k = 0 := fun k hk ↦ by
        have hck : PowerSeries.coeff k g = 0 := hN k (Nat.le_of_not_lt (Finset.mem_range.not.mp hk))
        rw [coeff_cumulantSeries] at hck
        rw [hck, zero_mul]
      have hsum_fin : HasSum (fun k : ℕ ↦ cumulantCoeff μ k * z ^ k)
          (∑ k ∈ Finset.range N, cumulantCoeff μ k * z ^ k) :=
        hasSum_sum_of_ne_finset_zero hzero
      by_cases hN0 : N = 0
      · subst hN0
        have hPzero : P = 0 := by
          ext k
          rw [hP_coeff k, hN k (Nat.zero_le k), Polynomial.coeff_zero]
        subst hPzero
        simpa using hsum_fin
      · have hPeval : P.eval z = ∑ k ∈ Finset.range N, cumulantCoeff μ k * z ^ k := by
          rw [Polynomial.eval_eq_sum_range' (n := N)]
          · exact Finset.sum_congr rfl fun k _ ↦ by rw [hP_coeff k, coeff_cumulantSeries]
          · by_cases hP0 : P = 0
            · subst hP0; exact Nat.pos_of_ne_zero hN0
            · by_contra hle
              have h0 := hN P.natDegree (Nat.le_of_not_lt hle)
              rw [← hP_coeff P.natDegree] at h0
              exact Polynomial.leadingCoeff_ne_zero.mpr hP0 h0
        rw [hPeval]
        exact hsum_fin
    have hP0 : P.eval 0 = 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, hP_coeff 0, coeff_cumulantSeries, hcoeff0]
    have hF_entire : AnalyticOnNhd ℂ (fun z : ℂ ↦ Complex.exp (P.eval z)) Set.univ :=
      (Complex.differentiable_exp.comp P.differentiable).differentiableOn.analyticOnNhd isOpen_univ
    have hagree_eps : ∀ t : ℝ, |t| < ε → Complex.exp (P.eval (t : ℂ)) = charFun μ t := by
      intro t ht
      have htB : (t : ℂ) ∈ Metric.ball (0 : ℂ) ε := by
        simpa [Metric.mem_ball, Complex.dist_eq, Complex.norm_real] using ht
      have hgeval : g.evalSeries (t : ℂ) = P.eval (t : ℂ) := by
        rw [← hP_coe, PowerSeries.evalSeries_coe]
      rw [← hgeval, hlocal_exp (t : ℂ) htB, MeasureTheory.complexMGF_I_mul_ofReal]
    have hcf_all : ∀ t : ℝ, charFun μ t = Complex.exp (P.eval (t : ℂ)) := by
      intro t
      have hR : 0 < |t| + 1 := by positivity
      have hsub_R : Set.Ioo (-(|t| + 1)) (|t| + 1) ⊆ ProbabilityTheory.integrableExpSet id μ :=
        Ioo_subset_integrableExpSet_of_analyticOnNhd_local_charFun hR hε
          (hF_entire.mono (Set.subset_univ _)) hagree_eps
      have hG_an : AnalyticOnNhd ℂ
          (fun z : ℂ ↦ ProbabilityTheory.complexMGF id μ (Complex.I * z))
          (Metric.ball 0 (|t| + 1)) :=
        (MeasureTheory.analyticOnNhd_complexMGF_I_mul_strip hsub_R).mono fun z hz ↦
          lt_of_le_of_lt (Complex.abs_im_le_norm z)
            (by simpa [Metric.mem_ball, Complex.dist_eq] using hz)
      have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ),
          ProbabilityTheory.complexMGF id μ (Complex.I * z) = Complex.exp (P.eval z) :=
        frequently_nhdsWithin_zero_of_pos_lt hε fun s hs_pos hs_lt ↦ by
          rw [MeasureTheory.complexMGF_I_mul_ofReal, hagree_eps s (by rwa [abs_of_pos hs_pos])]
      have htB : (t : ℂ) ∈ Metric.ball (0 : ℂ) (|t| + 1) := by
        simp only [Metric.mem_ball, Complex.dist_eq, sub_zero, Complex.norm_real, Real.norm_eq_abs]
        linarith
      simpa [MeasureTheory.complexMGF_I_mul_ofReal] using
        hG_an.eqOn_of_preconnected_of_frequently_eq (hF_entire.mono (Set.subset_univ _))
          (convex_ball (0 : ℂ) (|t| + 1)).isPreconnected (Metric.mem_ball_self hR) hfreq htB
    obtain ⟨_, σ, a, hσ, hP_form⟩ :=
      MeasureTheory.marcinkiewicz_of_charFun_eq_exp_polynomial hP0 hcf_all
    have hσ_pos : 0 < σ := lt_of_le_of_ne hσ fun h0 ↦ by
      subst h0
      refine (isNonDegenerate_iff μ).mp hnd a (Measure.ext_of_charFun (funext fun t ↦ ?_))
      rw [hcf_all t, hP_form (t : ℂ), charFun_dirac]
      congr 1
      simp [mul_comm, mul_left_comm]
    left
    refine ⟨σ, a, hσ_pos, fun z ↦ ?_, fun t ↦ ?_⟩
    · rw [← hP_form z]; exact hP_sum z
    · rw [← hP_form (t : ℂ)]; exact hcf_all t
  · -- Case B: `g` is not eventually zero, so `g` has convergence radius `1`.
    have hinf : ∀ N : ℕ, ∃ k ≥ N, PowerSeries.coeff k g ≠ 0 := fun N ↦ by
      by_contra h; push Not at h; exact hpoly ⟨N, h⟩
    have hrad : g.HasConvergenceRadius 1 :=
      PowerSeries.hasConvergenceRadius_one_of_finite_range_coeff_of_not_eventually_zero hfin_g hinf
    have hg_an : AnalyticOnNhd ℂ g.evalSeries (Metric.ball 0 1) := hrad.analyticOnNhd_ball
    have hexpg_an : AnalyticOnNhd ℂ (fun z : ℂ ↦ Complex.exp (g.evalSeries z)) (Metric.ball 0 1) :=
      fun z hz ↦ (hg_an z hz).cexp
    have hagree_eps : ∀ t : ℝ, |t| < ε → Complex.exp (g.evalSeries (t : ℂ)) = charFun μ t := by
      intro t ht
      have htB : (t : ℂ) ∈ Metric.ball (0 : ℂ) ε := by
        simpa [Metric.mem_ball, Complex.dist_eq, Complex.norm_real] using ht
      rw [hlocal_exp (t : ℂ) htB, MeasureTheory.complexMGF_I_mul_ofReal]
    have hsub_1 : Set.Ioo (-1 : ℝ) 1 ⊆ ProbabilityTheory.integrableExpSet id μ :=
      Ioo_subset_integrableExpSet_of_analyticOnNhd_local_charFun zero_lt_one hε hexpg_an hagree_eps
    set S : Set ℂ := {z : ℂ | |z.im| < 1}
    let G : ℂ → ℂ := fun z ↦ ProbabilityTheory.complexMGF id μ (Complex.I * z)
    have hG_an : AnalyticOnNhd ℂ G S :=
      MeasureTheory.analyticOnNhd_complexMGF_I_mul_strip hsub_1
    have hball_sub_S : Metric.ball (0 : ℂ) 1 ⊆ S := fun z hz ↦
      lt_of_le_of_lt (Complex.abs_im_le_norm z)
        (by simpa [Metric.mem_ball, Complex.dist_eq] using hz)
    have hG_eq_expg_ball : ∀ z ∈ Metric.ball (0 : ℂ) 1, G z = Complex.exp (g.evalSeries z) := by
      have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), G z = Complex.exp (g.evalSeries z) :=
        frequently_nhdsWithin_zero_of_pos_lt hε fun s hs_pos hs_lt ↦
          (hlocal_exp (s : ℂ) (by
            simpa [Metric.mem_ball, Complex.dist_eq, Complex.norm_real,
              Real.norm_of_nonneg hs_pos.le] using hs_lt)).symm
      exact fun z hz ↦ (hG_an.mono hball_sub_S).eqOn_of_preconnected_of_frequently_eq hexpg_an
        (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self zero_lt_one) hfreq hz
    -- Step 3: Find a point `z₀` on the unit circle inside `S` where `G z₀ ≠ 0`.
    have hexists_z₀ : ∃ z₀ : ℂ, ‖z₀‖ = 1 ∧ z₀ ∈ S ∧ G z₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      let γ : ℝ → ℂ := fun θ ↦ Complex.exp ((θ : ℂ) * Complex.I)
      let u : ℕ → ℂ := fun n ↦ γ (Real.pi / (4 * ((n : ℝ) + 1)))
      have hu_ne : ∀ n : ℕ, u n ≠ 1 := by
        intro n h1
        have him := congr_arg Complex.im h1
        simp only [u, γ, Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
        have hpos : 0 < Real.pi / (4 * ((n : ℝ) + 1)) := by positivity
        have hlt_pi : Real.pi / (4 * ((n : ℝ) + 1)) < Real.pi := by
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * ((n : ℝ) + 1))]
          nlinarith [Real.pi_pos]
        exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt_pi).ne' him
      have hu_lim : Tendsto u atTop (𝓝 (1 : ℂ)) := by
        have hreal : Tendsto (fun n : ℕ ↦ Real.pi / (4 * ((n : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
          have h1 := ((tendsto_const_div_atTop_nhds_zero_nat (Real.pi / 4)).comp
            (tendsto_add_atTop_nat 1))
          exact h1.congr fun n ↦ by
            simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
            field_simp
        have hcont : Continuous γ :=
          Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
        have hlim : Tendsto (γ ∘ fun n : ℕ ↦ Real.pi / (4 * ((n : ℝ) + 1))) atTop (𝓝 (γ 0)) :=
          (hcont.tendsto 0).comp hreal
        have hγ0 : γ 0 = 1 := by simp [γ]
        rw [hγ0] at hlim
        exact hlim
      have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), G z = 0 := by
        refine (tendsto_nhdsWithin_iff.mpr ⟨hu_lim, Eventually.of_forall hu_ne⟩).frequently
          (Eventually.of_forall fun n ↦ ?_).frequently
        have hθ_pos : 0 < Real.pi / (4 * ((n : ℝ) + 1)) := by positivity
        have hθ_lt : Real.pi / (4 * ((n : ℝ) + 1)) < Real.pi / 2 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [Real.pi_pos]
        have hu_S : u n ∈ S := by
          change |(Complex.exp (((Real.pi / (4 * ((n : ℝ) + 1)) : ℝ) : ℂ) * Complex.I)).im| < 1
          rw [Complex.exp_ofReal_mul_I_im, abs_of_pos
            (Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos]))]
          have hlt := Real.strictMonoOn_sin
            ⟨by linarith [Real.pi_pos], hθ_lt.le⟩
            ⟨by linarith [Real.pi_pos], le_rfl⟩ hθ_lt
          simpa [Real.sin_pi_div_two] using hlt
        exact hall (u n) (Complex.norm_exp_ofReal_mul_I _) hu_S
      have hG0 : G 0 = 0 := hG_an.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
        convex_unitStrip.isPreconnected (by simp [S]) hfreq (by simp [S])
      have hG0_one : G 0 = 1 := by
        simpa [G, charFun_zero] using MeasureTheory.complexMGF_I_mul_ofReal μ 0
      exact zero_ne_one (hG0.symm.trans hG0_one)
    obtain ⟨z₀, hz₀_norm, hz₀_S, hGz₀_ne⟩ := hexists_z₀
    -- Step 4: Construct a local logarithm of `G` near `z₀` to get analytic continuation of `g`.
    have hS_open : IsOpen S :=
      isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    have hdiv_z₀ : G z₀ / G z₀ ∈ Complex.slitPlane := by
      rw [div_self hGz₀_ne]; exact Complex.one_mem_slitPlane
    have hnhds : {z : ℂ | z ∈ S ∧ G z / G z₀ ∈ Complex.slitPlane} ∈ 𝓝 z₀ :=
      Filter.inter_mem (hS_open.mem_nhds hz₀_S)
        (((hG_an z₀ hz₀_S).continuousAt.div_const (G z₀)).preimage_mem_nhds
          (Complex.isOpen_slitPlane.mem_nhds hdiv_z₀))
    obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.mem_nhds_iff.mp hnhds
    let δ : ℝ := min δ₀ 1
    have hδ_pos : 0 < δ := lt_min hδ₀_pos zero_lt_one
    have hδ_le1 : δ ≤ 1 := min_le_right δ₀ 1
    have hball_δ : ∀ z ∈ Metric.ball z₀ δ, z ∈ S ∧ G z / G z₀ ∈ Complex.slitPlane :=
      fun z hz ↦ hδ₀_sub (Metric.ball_subset_ball (min_le_left δ₀ 1) hz)
    let w₁ : ℂ := ((1 - δ / 2 : ℝ) : ℂ) * z₀
    have hw₁_ball0 : w₁ ∈ Metric.ball (0 : ℂ) 1 := by
      simp only [w₁, Metric.mem_ball, Complex.dist_eq, sub_zero, norm_mul, Complex.norm_real,
        hz₀_norm, mul_one, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - δ / 2)]
      linarith
    have hw₁_ballz₀ : w₁ ∈ Metric.ball z₀ δ := by
      simp only [Metric.mem_ball, Complex.dist_eq]
      have hsub : w₁ - z₀ = ((-(δ / 2) : ℝ) : ℂ) * z₀ := by simp only [w₁]; push_cast; ring
      rw [hsub, norm_mul, Complex.norm_real, hz₀_norm, mul_one, Real.norm_eq_abs, abs_neg,
        abs_of_pos (by linarith : 0 < δ / 2)]
      linarith
    let L : ℂ → ℂ := fun z ↦
      Complex.log (G z / G z₀) + (g.evalSeries w₁ - Complex.log (G w₁ / G z₀))
    have hL_an : AnalyticOnNhd ℂ L (Metric.ball z₀ δ) := fun z hz ↦
      (((hG_an z (hball_δ z hz).1).div analyticAt_const hGz₀_ne).clog (hball_δ z hz).2).add
        analyticAt_const
    have hL_agree : ∀ z ∈ Metric.ball z₀ δ ∩ Metric.ball (0 : ℂ) 1, L z = g.evalSeries z := by
      refine eqOn_of_exp_eq_on_convex ((convex_ball z₀ δ).inter (convex_ball (0 : ℂ) 1))
        (hL_an.continuousOn.mono Set.inter_subset_left)
        (hg_an.continuousOn.mono Set.inter_subset_right) ?_ ⟨hw₁_ballz₀, hw₁_ball0⟩ (by simp [L])
      intro z hz
      have hGw₁_ne : G w₁ ≠ 0 := fun h0 ↦
        Complex.slitPlane_ne_zero (hball_δ w₁ hw₁_ballz₀).2 (by rw [h0, zero_div])
      have hexp_L : Complex.exp (L z) = G z := by
        dsimp only [L]
        rw [Complex.exp_add, Complex.exp_sub,
          Complex.exp_log (Complex.slitPlane_ne_zero (hball_δ z hz.1).2),
          Complex.exp_log (Complex.slitPlane_ne_zero (hball_δ w₁ hw₁_ballz₀).2),
          ← hG_eq_expg_ball w₁ hw₁_ball0]
        field_simp [hGz₀_ne, hGw₁_ne]
      rw [hexp_L, hG_eq_expg_ball z hz.2]
    have hcont : g.HasAnalyticContinuationAt 1 z₀ := by
      rw [PowerSeries.hasAnalyticContinuationAt_def]
      exact ⟨Metric.ball z₀ δ, L, Metric.isOpen_ball, Metric.mem_ball_self hδ_pos, hL_an, hL_agree⟩
    -- Step 5: Apply Szegő's theorem and reduce `P₀ / (1 - X ^ m)` to coprime `P / Q`.
    obtain ⟨P₀, m, hm_pos, hmul⟩ :=
      PowerSeries.szego_exists_poly_one_sub_X_pow_mul hfin_g hz₀_norm hcont
    have h1Xm_ne : (1 - Polynomial.X ^ m : Polynomial ℂ) ≠ 0 := fun h0 ↦ by
      have hev := congr_arg (fun p : Polynomial ℂ ↦ p.eval 0) h0
      simp [zero_pow hm_pos.ne'] at hev
    let D : Polynomial ℂ := EuclideanDomain.gcd P₀ (1 - Polynomial.X ^ m)
    have hD_dvd_P₀ : D ∣ P₀ := EuclideanDomain.gcd_dvd_left _ _
    have hD_dvd_Q₀ : D ∣ (1 - Polynomial.X ^ m) := EuclideanDomain.gcd_dvd_right _ _
    have hD_ne : D ≠ 0 := fun h0 ↦ h1Xm_ne (zero_dvd_iff.mp (h0 ▸ hD_dvd_Q₀))
    let P : Polynomial ℂ := P₀ / D
    let Q : Polynomial ℂ := (1 - Polynomial.X ^ m) / D
    have hDP : D * P = P₀ := EuclideanDomain.mul_div_cancel' hD_ne hD_dvd_P₀
    have hDQ : D * Q = 1 - Polynomial.X ^ m := EuclideanDomain.mul_div_cancel' hD_ne hD_dvd_Q₀
    have hQ_ne : Q ≠ 0 := fun h0 ↦ h1Xm_ne (by rw [← hDQ, h0, mul_zero])
    have hcoprime : IsCoprime P Q := by
      refine ⟨EuclideanDomain.gcdA P₀ (1 - Polynomial.X ^ m),
        EuclideanDomain.gcdB P₀ (1 - Polynomial.X ^ m), ?_⟩
      have hbez : D = P₀ * EuclideanDomain.gcdA P₀ (1 - Polynomial.X ^ m) +
          (1 - Polynomial.X ^ m) * EuclideanDomain.gcdB P₀ (1 - Polynomial.X ^ m) :=
        EuclideanDomain.gcd_eq_gcd_ab P₀ (1 - Polynomial.X ^ m)
      have hfac : D * 1 = D * (EuclideanDomain.gcdA P₀ (1 - Polynomial.X ^ m) * P +
          EuclideanDomain.gcdB P₀ (1 - Polynomial.X ^ m) * Q) := by
        calc
          D * 1 = D := mul_one D
          _ = (D * P) * EuclideanDomain.gcdA P₀ (1 - Polynomial.X ^ m) +
                (D * Q) * EuclideanDomain.gcdB P₀ (1 - Polynomial.X ^ m) := by
              rw [hDP, hDQ]; exact hbez
          _ = D * (EuclideanDomain.gcdA P₀ (1 - Polynomial.X ^ m) * P +
                EuclideanDomain.gcdB P₀ (1 - Polynomial.X ^ m) * Q) := by ring
      exact (mul_left_cancel₀ hD_ne hfac).symm
    have hg_rat_ball : ∀ z ∈ Metric.ball (0 : ℂ) 1, g.evalSeries z = P.eval z / Q.eval z := by
      intro z hz
      have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball, Complex.dist_eq] using hz
      have heval := PowerSeries.evalSeries_eq_div_one_sub_pow_of_poly_mul hm_pos (Or.inl hrad)
        hmul hz'
      have h1zm_ne : (1 : ℂ) - z ^ m ≠ 0 := fun h0 ↦ by
        have hzm : z ^ m = 1 := (sub_eq_zero.mp h0).symm
        have hnorm : ‖z‖ ^ m = 1 := by rw [← norm_pow, hzm, norm_one]
        linarith [pow_lt_one₀ (norm_nonneg z) hz' hm_pos.ne']
      have hDQ_eval : D.eval z * Q.eval z = 1 - z ^ m := by
        simpa using congr_arg (fun p : Polynomial ℂ ↦ p.eval z) hDQ
      have hDP_eval : D.eval z * P.eval z = P₀.eval z := by
        simpa using congr_arg (fun p : Polynomial ℂ ↦ p.eval z) hDP
      have hDz_ne : D.eval z ≠ 0 := fun h0 ↦ h1zm_ne (by rw [← hDQ_eval, h0, zero_mul])
      rw [heval, ← hDP_eval, ← hDQ_eval, mul_div_mul_left _ _ hDz_ne]
    -- Step 6: Extend `G z = exp (P.eval z / Q.eval z)` to `S \ {roots of Q}` and eliminate poles.
    let Z : Set ℂ := {z : ℂ | Q.eval z = 0}
    have hZ_fin : Z.Finite := (Q.roots.toFinset.finite_toSet).subset fun z hz ↦ by
      have hz' : Q.eval z = 0 := hz
      simpa [Polynomial.mem_roots hQ_ne] using hz'
    have hG_eq_rat_strip : ∀ z ∈ S \ Z, G z = Complex.exp (P.eval z / Q.eval z) := by
      have hrat_an : AnalyticOnNhd ℂ (fun z : ℂ ↦ Complex.exp (P.eval z / Q.eval z)) (S \ Z) :=
        fun z hz ↦ ((AnalyticOnNhd.eval_polynomial P z (Set.mem_univ z)).div
          (AnalyticOnNhd.eval_polynomial Q z (Set.mem_univ z)) hz.2).cexp
      have h0_mem : (0 : ℂ) ∈ S \ Z := by
        refine ⟨by simp [S], fun hQ0 ↦ ?_⟩
        have hQ0' : Q.eval 0 = 0 := hQ0
        have h1 := congr_arg (fun p : Polynomial ℂ ↦ p.eval 0) hDQ
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
          Polynomial.eval_pow, Polynomial.eval_X, hQ0', mul_zero, zero_pow hm_pos.ne',
          sub_zero] at h1
        exact zero_ne_one h1
      have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), G z = Complex.exp (P.eval z / Q.eval z) :=
        frequently_nhdsWithin_zero_of_pos_lt zero_lt_one fun s hs_pos hs_lt ↦ by
          have hsB : (s : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
            simpa [Metric.mem_ball, Complex.dist_eq, Complex.norm_real,
              Real.norm_of_nonneg hs_pos.le] using hs_lt
          rw [hG_eq_expg_ball (s : ℂ) hsB, hg_rat_ball (s : ℂ) hsB]
      exact fun z hz ↦ (hG_an.mono Set.sdiff_subset).eqOn_of_preconnected_of_frequently_eq
        hrat_an (isPreconnected_unitStrip_diff_finite hZ_fin) h0_mem hfreq hz
    have hQ_root_norm : ∀ ζ : ℂ, Q.eval ζ = 0 → ‖ζ‖ = 1 := by
      intro ζ hζ
      have h1 := congr_arg (fun p : Polynomial ℂ ↦ p.eval ζ) hDQ
      simp [hζ] at h1
      have hpow : ‖ζ‖ ^ m = 1 := by rw [← norm_pow, (sub_eq_zero.mp h1.symm).symm, norm_one]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (pow_lt_one₀ (norm_nonneg ζ) hlt hm_pos.ne').ne hpow
      · exact (one_lt_pow₀ hgt hm_pos.ne').ne' hpow
    have hQ_root_simple : ∀ ζ : ℂ, Q.eval ζ = 0 → Q.derivative.eval ζ ≠ 0 := by
      intro ζ hζ hderiv0
      have hdiff := congr_arg (fun p : Polynomial ℂ ↦ p.derivative.eval ζ) hDQ
      rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
        Polynomial.derivative_X_pow, zero_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_mul, hζ, hderiv0, mul_zero, mul_zero, add_zero, Polynomial.eval_neg,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at hdiff
      have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hQ_root_norm ζ hζ]; norm_num)
      exact neg_ne_zero.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr hm_pos.ne')
        (pow_ne_zero _ hζ_ne)) hdiff.symm
    have hQ_roots_I : ∀ ζ : ℂ, Q.eval ζ = 0 → ζ = Complex.I ∨ ζ = -Complex.I := by
      intro ζ hζ
      by_contra hnot
      push Not at hnot
      have hζ_norm : ‖ζ‖ = 1 := hQ_root_norm ζ hζ
      have hζ_S : ζ ∈ S := by
        change |ζ.im| < 1
        refine lt_of_le_of_ne (by simpa [hζ_norm] using Complex.abs_im_le_norm ζ) fun heq ↦ ?_
        have hsq : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
          have h := Complex.normSq_eq_norm_sq ζ
          rw [hζ_norm, one_pow, Complex.normSq_apply] at h; linarith
        have hre0 : ζ.re = 0 := by nlinarith [show ζ.im ^ 2 = 1 by rw [← sq_abs, heq, one_pow]]
        rcases eq_or_eq_neg_of_abs_eq heq with h1 | h1
        · exact hnot.1 (Complex.ext (by simp [hre0]) (by simp [h1]))
        · exact hnot.2 (Complex.ext (by simp [hre0]) (by simp [h1]))
      have hPζ_ne : P.eval ζ ≠ 0 := by
        obtain ⟨a₀, b₀, hab⟩ := hcoprime
        have hev := congr_arg (fun p : Polynomial ℂ ↦ p.eval ζ) hab
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hζ, mul_zero,
          add_zero] at hev
        exact fun hP0 ↦ zero_ne_one (by rwa [hP0, mul_zero] at hev)
      have hQ'ζ_ne : Q.derivative.eval ζ ≠ 0 := hQ_root_simple ζ hζ
      set c : ℂ := P.eval ζ / Q.derivative.eval ζ
      have hc_ne : c ≠ 0 := div_ne_zero hPζ_ne hQ'ζ_ne
      have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
      set u : ℂ := c / (‖c‖ : ℂ)
      have hu_ne : u ≠ 0 := div_ne_zero hc_ne (Complex.ofReal_ne_zero.mpr hc_pos.ne')
      let h : ℕ → ℂ := fun n ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * u
      let zseq : ℕ → ℂ := fun n ↦ ζ + h n
      have hh_lim : Tendsto h atTop (𝓝 (0 : ℂ)) := by
        have hreal : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
          ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)).congr
            fun n ↦ by simp [Function.comp_apply, Nat.cast_add, Nat.cast_one]
        simpa [h] using ((Complex.continuous_ofReal.tendsto 0).comp hreal).mul_const u
      have hz_lim : Tendsto zseq atTop (𝓝 ζ) := by simpa [zseq] using tendsto_const_nhds.add hh_lim
      have hslope : Tendsto (fun n : ℕ ↦ Q.eval (zseq n) / h n) atTop
          (𝓝 (Q.derivative.eval ζ)) := by
        have hh_nw : Tendsto h atTop (𝓝[≠] (0 : ℂ)) :=
          tendsto_nhdsWithin_iff.mpr ⟨hh_lim, Eventually.of_forall fun n ↦
            mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) hu_ne⟩
        exact ((Q.hasDerivAt ζ).tendsto_slope_zero.comp hh_nw).congr fun n ↦ by
          simp [Function.comp_apply, zseq, hζ, smul_eq_mul, div_eq_inv_mul]
      have hQ_ev : ∀ᶠ n : ℕ in atTop, Q.eval (zseq n) ≠ 0 := by
        filter_upwards [hslope.eventually_ne hQ'ζ_ne] with n hn h0
        exact hn (by rw [h0, zero_div])
      have hscaled_lim : Tendsto
          (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * (P.eval (zseq n) / Q.eval (zseq n)))
          atTop (𝓝 ((‖c‖ : ℂ))) := by
        have hcu : c / u = (‖c‖ : ℂ) := by
          dsimp only [u]; field_simp [hc_ne, Complex.ofReal_ne_zero.mpr hc_pos.ne']
        have hlim := (((P.continuous.tendsto ζ).comp hz_lim).div hslope hQ'ζ_ne).div_const u
        rw [hcu] at hlim
        refine hlim.congr' ?_
        filter_upwards [hQ_ev] with n hQn
        have hr_ne : ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (by positivity)
        dsimp only [Function.comp_apply, Pi.div_apply, h]
        field_simp [hQn, hu_ne, hr_ne]
      have hre_lim : Tendsto
          (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * (P.eval (zseq n) / Q.eval (zseq n)).re)
          atTop (𝓝 ‖c‖) := by
        have h1 : Tendsto
            (Complex.re ∘ fun n : ℕ ↦
              ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * (P.eval (zseq n) / Q.eval (zseq n)))
            atTop (𝓝 ((‖c‖ : ℂ).re)) :=
          (Complex.continuous_re.tendsto ((‖c‖ : ℂ))).comp hscaled_lim
        rw [Complex.ofReal_re] at h1
        exact h1.congr fun n ↦ by
          dsimp only [Function.comp_apply]
          rw [Complex.re_ofReal_mul]
      have hre_ev : ∀ᶠ n : ℕ in atTop,
          ‖c‖ / 2 < (1 / ((n : ℝ) + 1)) * (P.eval (zseq n) / Q.eval (zseq n)).re :=
        hre_lim.eventually (lt_mem_nhds (by linarith))
      have hS_ev : ∀ᶠ n : ℕ in atTop, zseq n ∈ S := hz_lim.eventually (hS_open.mem_nhds hζ_S)
      have hG_bd : ∀ᶠ n : ℕ in atTop, ‖G (zseq n)‖ < ‖G ζ‖ + 1 :=
        ((hG_an ζ hζ_S).continuousAt.norm.tendsto.comp hz_lim).eventually
          (gt_mem_nhds (by linarith))
      have hbig : ∀ᶠ n : ℕ in atTop, ‖G ζ‖ + 1 < ((n : ℝ) + 1) * (‖c‖ / 2) := by
        obtain ⟨N, hN⟩ := exists_nat_gt ((‖G ζ‖ + 1) / (‖c‖ / 2))
        refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
        exact (div_lt_iff₀ (by positivity : (0 : ℝ) < ‖c‖ / 2)).mp
          (lt_of_lt_of_le hN (by exact_mod_cast (show N ≤ n + 1 by omega)))
      obtain ⟨n, hre_n, hS_n, hQ_n, hG_n, hbig_n⟩ :=
        (hre_ev.and (hS_ev.and (hQ_ev.and (hG_bd.and hbig)))).exists
      have hGn_eq : G (zseq n) = Complex.exp (P.eval (zseq n) / Q.eval (zseq n)) :=
        hG_eq_rat_strip (zseq n) ⟨hS_n, hQ_n⟩
      have hre_lb : ((n : ℝ) + 1) * (‖c‖ / 2) < (P.eval (zseq n) / Q.eval (zseq n)).re := by
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hmul := mul_lt_mul_of_pos_left hre_n hpos
        field_simp [hpos.ne'] at hmul
        linarith
      rw [hGn_eq, Complex.norm_exp] at hG_n
      linarith [Real.add_one_le_exp (P.eval (zseq n) / Q.eval (zseq n)).re]
    -- Step 7: Classify `Q` into the 4 simple factors and conclude.
    have hsum_ball : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun k : ℕ ↦ cumulantCoeff μ k * z ^ k) (P.eval z / Q.eval z) := by
      intro z hz
      have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball, Complex.dist_eq] using hz
      rw [← hg_rat_ball z hz, PowerSeries.evalSeries_def]
      simpa [g, coeff_cumulantSeries] using (hrad.summable_of_norm_lt hz').hasSum
    rcases classify_simple_poly_roots_subset_I_neg_I hQ_ne hQ_roots_I hQ_root_simple with
      ⟨c, hc, hQeq⟩ | ⟨c, hc, hQeq⟩ | ⟨c, hc, hQeq⟩ | ⟨c, hc, hQeq⟩
    · exfalso
      have hD_coe_ne : (D : PowerSeries ℂ) ≠ 0 := fun h0 ↦
        hD_ne (Polynomial.coe_injective ℂ (by simpa using h0))
      have hmul_eq : (D : PowerSeries ℂ) * ((Polynomial.C c : PowerSeries ℂ) * g) =
          (D : PowerSeries ℂ) * (P : PowerSeries ℂ) := by
        rw [← mul_assoc, ← Polynomial.coe_mul, ← hQeq, hDQ, hmul, ← hDP, Polynomial.coe_mul]
      have hcg : (Polynomial.C c : PowerSeries ℂ) * g = (P : PowerSeries ℂ) :=
        mul_left_cancel₀ hD_coe_ne hmul_eq
      have hg_poly : g = ((Polynomial.C c⁻¹ * P : Polynomial ℂ) : PowerSeries ℂ) := by
        have h1 := congr_arg (fun s : PowerSeries ℂ ↦ (Polynomial.C c⁻¹ : PowerSeries ℂ) * s) hcg
        rw [← mul_assoc, ← Polynomial.coe_mul, ← map_mul, inv_mul_cancel₀ hc, map_one,
          Polynomial.coe_one, one_mul, ← Polynomial.coe_mul] at h1
        exact h1
      obtain ⟨k, hk_ge, hk_ne⟩ := hinf ((Polynomial.C c⁻¹ * P).natDegree + 1)
      rw [hg_poly, Polynomial.coeff_coe] at hk_ne
      exact hk_ne (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
    · right; left
      refine ⟨Polynomial.C c⁻¹ * P, Or.inl ?_⟩
      simpa [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X] using
        rational_cumulant_branch hc hQeq hQ_roots_I hsum_ball hG_eq_rat_strip
    · right; left
      refine ⟨Polynomial.C c⁻¹ * P, Or.inr ?_⟩
      simpa [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X] using
        rational_cumulant_branch hc hQeq hQ_roots_I hsum_ball hG_eq_rat_strip
    · right; right
      refine ⟨Polynomial.C c⁻¹ * P, ?_⟩
      simpa [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X] using
        rational_cumulant_branch hc hQeq hQ_roots_I hsum_ball hG_eq_rat_strip

/-! ### Prose degree-4 example: disproofs and sharp repair -/

/-- No probability distribution on `ℝ` has characteristic function `exp (1 - 1 / (1 + t ^ 2))`,
since at `t = 1` the modulus is `exp (1 / 2) > 1`. -/
theorem not_exists_charFun_exp_one_sub_inv :
    ¬ ∃ (μ : Measure ℝ), IsProbabilityMeasure μ ∧
      ∀ t : ℝ, charFun μ t = Complex.exp (1 - 1 / (1 + (t : ℂ) ^ 2)) := by
  rintro ⟨μ, hprob, hcf⟩
  have hle : ‖charFun μ 1‖ ≤ 1 := MeasureTheory.norm_charFun_le_one 1
  have hval : charFun μ 1 = Complex.exp ((1 / 2 : ℝ) : ℂ) := by rw [hcf 1]; congr 1; norm_num
  rw [hval, Complex.norm_exp, Complex.ofReal_re] at hle
  linarith [Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)]

/-- The algebraic identity
`1 - 1 / (1 + t ^ 2) - t ^ 2 / 2 = (1 + t ^ 2 - t ^ 4) / (2 * (1 + t ^ 2))` fails at `t = 0`. -/
theorem one_sub_inv_sub_half_sq_ne_printed :
    ¬ ∀ t : ℝ, 1 - 1 / (1 + t ^ 2) - t ^ 2 / 2 = (1 + t ^ 2 - t ^ 4) / (2 * (1 + t ^ 2)) := by
  intro h
  have h0 := h 0
  norm_num at h0

/-- No probability distribution on `ℝ` has characteristic function
`exp ((1 + t ^ 2 - t ^ 4) / (2 * (1 + t ^ 2)))`, since at `t = 0` it evaluates to `exp (1 / 2) ≠ 1`.
-/
theorem not_exists_charFun_exp_printed_deg4 :
    ¬ ∃ (μ : Measure ℝ), IsProbabilityMeasure μ ∧
      ∀ t : ℝ, charFun μ t =
        Complex.exp ((1 + (t : ℂ) ^ 2 - (t : ℂ) ^ 4) / (2 * (1 + (t : ℂ) ^ 2))) := by
  rintro ⟨μ, hprob, hcf⟩
  have h0 : charFun μ 0 = 1 := by simp [charFun_zero]
  have hval : charFun μ 0 = Complex.exp ((1 / 2 : ℝ) : ℂ) := by rw [hcf 0]; congr 1; norm_num
  have hnorm := congr_arg norm (h0.symm.trans hval)
  rw [norm_one, Complex.norm_exp, Complex.ofReal_re] at hnorm
  linarith [Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)]

/-- No probability distribution on `ℝ` has characteristic function
`exp (1 - 1 / (1 + t ^ 2) - t ^ 2 / 2)`, since at `t = 1 / 2` the exponent is `3 / 40 > 0`. -/
theorem not_exists_charFun_exp_actual_lhs_deg4 :
    ¬ ∃ (μ : Measure ℝ), IsProbabilityMeasure μ ∧
      ∀ t : ℝ, charFun μ t = Complex.exp (1 - 1 / (1 + (t : ℂ) ^ 2) - (t : ℂ) ^ 2 / 2) := by
  rintro ⟨μ, hprob, hcf⟩
  have hle : ‖charFun μ (1 / 2)‖ ≤ 1 := MeasureTheory.norm_charFun_le_one (1 / 2)
  have hval : charFun μ (1 / 2) = Complex.exp ((3 / 40 : ℝ) : ℂ) := by
    rw [hcf (1 / 2)]; congr 1; norm_num
  rw [hval, Complex.norm_exp, Complex.ofReal_re] at hle
  linarith [Real.add_one_lt_exp (by norm_num : (3 / 40 : ℝ) ≠ 0)]

/-- The convolution of `cpLaplaceMeasure` and the standard normal distribution `gaussianReal 0 1`,
providing the sharp degree-4 example for the cumulant classification theorem. -/
noncomputable def degFourMeasure : Measure ℝ :=
  cpLaplaceMeasure ∗ ProbabilityTheory.gaussianReal 0 1

/-- Definitional equation for `degFourMeasure`. -/
theorem degFourMeasure_def :
    degFourMeasure = cpLaplaceMeasure ∗ ProbabilityTheory.gaussianReal 0 1 := by
  rfl

/-- `degFourMeasure` is a probability measure. -/
instance isProbabilityMeasure_degFourMeasure : IsProbabilityMeasure degFourMeasure := by
  rw [degFourMeasure_def]
  infer_instance

private noncomputable def degFourCharFunExt (z : ℂ) : ℂ :=
  Complex.exp (((-3 / 2 : ℂ) * z ^ 2 - (1 / 2 : ℂ) * z ^ 4) / (1 + z ^ 2))

private lemma analyticOnNhd_degFourCharFunExt :
    AnalyticOnNhd ℂ degFourCharFunExt (Metric.ball 0 1) := by
  intro z hz
  have hnorm : ‖z‖ < 1 := by simpa [Metric.mem_ball, Complex.dist_eq] using hz
  have hden : (1 : ℂ) + z ^ 2 ≠ 0 := fun h0 ↦ by
    have hz2 : z ^ 2 = -1 := eq_neg_of_add_eq_zero_right h0
    have h1 : ‖z‖ ^ 2 = 1 := by rw [← norm_pow, hz2, norm_neg, norm_one]
    nlinarith [norm_nonneg z]
  have hnum : AnalyticAt ℂ (fun w : ℂ ↦ (-3 / 2 : ℂ) * w ^ 2 - (1 / 2 : ℂ) * w ^ 4) z :=
    (analyticAt_const.mul (analyticAt_id.pow 2)).sub (analyticAt_const.mul (analyticAt_id.pow 4))
  exact (hnum.div (analyticAt_const.add (analyticAt_id.pow 2)) hden).cexp

/-- Characteristic function of `degFourMeasure`. -/
theorem charFun_degFourMeasure (t : ℝ) :
    charFun degFourMeasure t =
      Complex.exp (((-3 / 2 : ℂ) * (t : ℂ) ^ 2 - (1 / 2 : ℂ) * (t : ℂ) ^ 4) /
        (1 + (t : ℂ) ^ 2)) := by
  rw [degFourMeasure_def, MeasureTheory.charFun_conv, charFun_cpLaplaceMeasure,
    ProbabilityTheory.charFun_gaussianReal, ← Complex.exp_add]
  congr 1
  have hden : (1 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + t ^ 2).ne'
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one, one_mul,
    zero_sub]
  field_simp [hden]
  ring

/-- `degFourMeasure` is non-degenerate. -/
theorem isNonDegenerate_degFourMeasure : IsNonDegenerate degFourMeasure := by
  rw [isNonDegenerate_iff]
  intro c hc
  have hcf := congr_arg (fun ν : Measure ℝ ↦ ‖charFun ν 1‖) hc
  have hdirac : ‖charFun (Measure.dirac c) 1‖ = 1 := by
    rw [charFun_dirac, Complex.norm_exp]
    simp
  have hdeg : ‖charFun degFourMeasure 1‖ = Real.exp (-1) := by
    rw [charFun_degFourMeasure 1]
    simp only [Complex.ofReal_one]
    have hexp : (((-3 / 2 : ℂ) * (1 : ℂ) ^ 2 - (1 / 2 : ℂ) * (1 : ℂ) ^ 4) /
        (1 + (1 : ℂ) ^ 2)) = ((-1 : ℝ) : ℂ) := by norm_num
    rw [hexp, Complex.norm_exp, Complex.ofReal_re]
  rw [hdeg, hdirac] at hcf
  linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]

/-- The characteristic function of `degFourMeasure` is analytic on the open unit disk. -/
theorem isAnalyticCharFunAtZero_degFourMeasure : IsAnalyticCharFunAtZero degFourMeasure 1 := by
  rw [isAnalyticCharFunAtZero_iff]
  exact ⟨zero_lt_one, degFourCharFunExt, analyticOnNhd_degFourCharFunExt,
    fun t _ ↦ (charFun_degFourMeasure t).symm⟩

private noncomputable def degFourCumulantCoeff (n : ℕ) : ℝ :=
  if n = 0 then 0 else if n = 2 then 3 / 2 else if n % 2 = 0 then 1 else 0

private lemma hasSum_degFourCumulantCoeff {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ ↦ (degFourCumulantCoeff n : ℂ) * w ^ n)
      (1 / (1 - w ^ 2) - 1 + w ^ 2 / 2) := by
  have hw2 : ‖w ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg w]
  have hshift : HasSum (fun k : ℕ ↦ (w ^ 2) ^ (k + 1)) ((1 - w ^ 2)⁻¹ - 1) := by
    have hne : (1 : ℂ) - w ^ 2 ≠ 0 := by
      intro h0
      have hw1 : w ^ 2 = 1 := (sub_eq_zero.mp h0).symm
      rw [hw1, norm_one] at hw2
      exact lt_irrefl 1 hw2
    have hmul : w ^ 2 * (1 - w ^ 2)⁻¹ = (1 - w ^ 2)⁻¹ - 1 := by
      field_simp [hne]
      ring
    rw [← hmul]
    exact ((hasSum_geometric_of_norm_lt_one hw2).mul_left (w ^ 2)).congr_fun fun k ↦ by
      rw [pow_succ']
  let g₁ : ℕ → ℂ := fun n ↦ if n ≠ 0 ∧ n % 2 = 0 then w ^ n else 0
  have hsplit : HasSum g₁ ((1 - w ^ 2)⁻¹ - 1) := by
    have hinj : Function.Injective (fun k : ℕ ↦ 2 * (k + 1)) := fun a b h ↦ by
      dsimp only at h; omega
    have hsupp : ∀ n : ℕ, n ∉ Set.range (fun k : ℕ ↦ 2 * (k + 1)) → g₁ n = 0 := by
      intro n hn
      have hnot : ¬ (n ≠ 0 ∧ n % 2 = 0) := by
        rintro ⟨hne, hmod⟩
        exact hn ⟨n / 2 - 1, by dsimp only; omega⟩
      exact ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)
    have hcomp : g₁ ∘ (fun k : ℕ ↦ 2 * (k + 1)) = fun k : ℕ ↦ (w ^ 2) ^ (k + 1) := by
      ext k
      change (if 2 * (k + 1) ≠ 0 ∧ 2 * (k + 1) % 2 = 0 then w ^ (2 * (k + 1)) else 0) = _
      have hcond : 2 * (k + 1) ≠ 0 ∧ 2 * (k + 1) % 2 = 0 := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), pow_mul]
    rw [← Function.Injective.hasSum_iff hinj hsupp, hcomp]
    exact hshift
  have hlim : (1 - w ^ 2)⁻¹ - 1 + w ^ 2 / 2 = 1 / (1 - w ^ 2) - 1 + w ^ 2 / 2 := by
    rw [one_div]
  rw [← hlim]
  refine (hsplit.add (hasSum_ite_eq 2 (w ^ 2 / 2))).congr_fun fun n ↦ ?_
  dsimp only [g₁, degFourCumulantCoeff]
  by_cases h0 : n = 0
  · subst h0; norm_num
  · by_cases h2 : n = 2
    · subst h2
      norm_num
      ring
    · by_cases hm : n % 2 = 0 <;> simp [h0, h2, hm]

/-- The normalized cumulant set of `degFourMeasure` is finite (in fact a subset of `{0, 3 / 2, 1}`).
-/
theorem finite_cumulantQuotSet_degFourMeasure : (cumulantQuotSet degFourMeasure).Finite := by
  have hsub : Set.Ioo (-1 : ℝ) 1 ⊆ ProbabilityTheory.integrableExpSet id degFourMeasure :=
    MeasureTheory.Ioo_subset_integrableExpSet_of_analyticOnNhd_charFun zero_lt_one
      analyticOnNhd_degFourCharFunExt (fun t _ ↦ (charFun_degFourMeasure t).symm)
  obtain ⟨ε, hε, hslit, _, hcgf_an, hsum_cgf⟩ :=
    ProbabilityTheory.exists_ball_differentiableOn_hasSum_complexCGF_of_Ioo_subset zero_lt_one hsub
  let δ : ℝ := min ε 1
  have hδ : 0 < δ := lt_min hε zero_lt_one
  have hw_lt1 : ∀ w ∈ Metric.ball (0 : ℂ) δ, ‖w‖ < 1 := fun w hw ↦ by
    rw [Metric.mem_ball, Complex.dist_eq, sub_zero] at hw
    exact lt_of_lt_of_le hw (min_le_right ε 1)
  let H : ℂ → ℂ := fun w ↦ 1 / (1 - w ^ 2) - 1 + w ^ 2 / 2
  have hH_an : AnalyticOnNhd ℂ H (Metric.ball 0 δ) := by
    intro w hw
    have hw1 := hw_lt1 w hw
    have hden : (1 : ℂ) - w ^ 2 ≠ 0 := fun h0 ↦ by
      have hw2 : w ^ 2 = 1 := (sub_eq_zero.mp h0).symm
      have h1 : ‖w‖ ^ 2 = 1 := by rw [← norm_pow, hw2, norm_one]
      nlinarith [norm_nonneg w]
    exact ((analyticAt_const.div (analyticAt_const.sub (analyticAt_id.pow 2)) hden).sub
      analyticAt_const).add ((analyticAt_id.pow 2).div analyticAt_const two_ne_zero)
  have hMGF_eq : ∀ w ∈ Metric.ball (0 : ℂ) δ,
      ProbabilityTheory.complexMGF id degFourMeasure w = Complex.exp (H w) := by
    intro w hw
    have hw1 := hw_lt1 w hw
    have hnegIw : -Complex.I * w ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [Metric.mem_ball, Complex.dist_eq, norm_mul, Complex.norm_I] using hw1
    have h1 := MeasureTheory.complexMGF_I_mul_eq_on_ball_of_analyticOnNhd_charFun zero_lt_one
      analyticOnNhd_degFourCharFunExt (fun t _ ↦ (charFun_degFourMeasure t).symm) hnegIw
    have hmul : Complex.I * (-Complex.I * w) = w := by
      rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    rw [hmul] at h1
    rw [h1, degFourCharFunExt]
    congr 1
    have hden : (1 : ℂ) - w ^ 2 ≠ 0 := fun h0 ↦ by
      have hw2 : w ^ 2 = 1 := (sub_eq_zero.mp h0).symm
      have h1' : ‖w‖ ^ 2 = 1 := by rw [← norm_pow, hw2, norm_one]
      nlinarith [norm_nonneg w]
    have hsq : (-Complex.I * w) ^ 2 = -w ^ 2 := by rw [mul_pow, neg_sq, Complex.I_sq]; ring
    have hpow4 : (-Complex.I * w) ^ 4 = w ^ 4 := by
      calc
        (-Complex.I * w) ^ 4 = ((-Complex.I * w) ^ 2) ^ 2 := by ring
        _ = (-w ^ 2) ^ 2 := by rw [hsq]
        _ = w ^ 4 := by ring
    rw [hsq, hpow4]
    dsimp only [H]
    have hden' : (1 : ℂ) + -w ^ 2 ≠ 0 := by simpa [sub_eq_add_neg] using hden
    field_simp [hden, hden']
    ring
  have hCGF_eq_H : ∀ w ∈ Metric.ball (0 : ℂ) δ,
      ProbabilityTheory.complexCGF id degFourMeasure w = H w := by
    refine eqOn_of_exp_eq_on_convex (convex_ball (0 : ℂ) δ)
      ((hcgf_an.mono (Metric.ball_subset_ball (min_le_left ε 1))).continuousOn)
      hH_an.continuousOn ?_ (Metric.mem_ball_self hδ) ?_
    · intro w hw
      have hwε : w ∈ Metric.ball (0 : ℂ) ε := Metric.ball_subset_ball (min_le_left ε 1) hw
      rw [ProbabilityTheory.complexCGF_def,
        Complex.exp_log (Complex.slitPlane_ne_zero (hslit w hwε).2), hMGF_eq w hw]
    · rw [ProbabilityTheory.complexCGF_zero]
      simp [H]
  have hcoeff_eq : ∀ n : ℕ,
      ((ProbabilityTheory.cumulant id n degFourMeasure / (n.factorial : ℝ) : ℝ) : ℂ) =
        (degFourCumulantCoeff n : ℂ) := by
    refine coeff_eq_of_hasSum_eq_on_ball (f := H) hδ ?_ fun w hw ↦
      hasSum_degFourCumulantCoeff (hw_lt1 w hw)
    intro w hw
    have hwε : w ∈ Metric.ball (0 : ℂ) ε := Metric.ball_subset_ball (min_le_left ε 1) hw
    have h1 : HasSum
        (fun n : ℕ ↦
          ((ProbabilityTheory.cumulant id (n + 1) degFourMeasure /
            ((n + 1).factorial : ℝ) : ℝ) : ℂ) * w ^ (n + 1))
        (H w - ∑ i ∈ Finset.range 1,
          ((ProbabilityTheory.cumulant id i degFourMeasure / (i.factorial : ℝ) : ℝ) : ℂ) *
            w ^ i) := by
      simp only [Finset.sum_range_one, pow_zero, mul_one, ProbabilityTheory.cumulant_zero_right,
        zero_div, Complex.ofReal_zero, sub_zero]
      rw [← hCGF_eq_H w hw]
      exact (hsum_cgf w hwε).congr_fun fun n ↦ by
        simp only [Complex.ofReal_div, Complex.ofReal_natCast]
    exact (hasSum_nat_add_iff' 1).mp h1
  have hsub_fin : cumulantQuotSet degFourMeasure ⊆ ({0, 3 / 2, 1} : Set ℝ) := by
    rw [cumulantQuotSet_def]
    rintro _ ⟨n, rfl⟩
    dsimp only
    have hEq : ProbabilityTheory.cumulant id n degFourMeasure / (n.factorial : ℝ) =
        degFourCumulantCoeff n := Complex.ofReal_injective (hcoeff_eq n)
    rw [hEq]
    dsimp only [degFourCumulantCoeff]
    split_ifs <;> simp
  exact (Set.toFinite ({0, 3 / 2, 1} : Set ℝ)).subset hsub_fin

/-- Sharp repair of the degree-4 example: there exist a non-degenerate probability measure `μ`
with characteristic function analytic on the open unit disk and finite normalized cumulant set, and
a degree-4 polynomial `P` non-vanishing at `±I`, such that
`charFun μ t = Complex.exp (P.eval (t : ℂ) / (1 + (t : ℂ) ^ 2))` for all `t : ℝ`. -/
theorem exists_deg_four_cumulant_example :
    ∃ (μ : Measure ℝ) (P : Polynomial ℂ),
      IsProbabilityMeasure μ ∧
      IsNonDegenerate μ ∧
      IsAnalyticCharFunAtZero μ 1 ∧
      (cumulantQuotSet μ).Finite ∧
      P.natDegree = 4 ∧
      P.eval Complex.I ≠ 0 ∧
      P.eval (-Complex.I) ≠ 0 ∧
      ∀ t : ℝ, charFun μ t = Complex.exp (P.eval (t : ℂ) / (1 + (t : ℂ) ^ 2)) := by
  let P : Polynomial ℂ :=
    Polynomial.C (-3 / 2 : ℂ) * Polynomial.X ^ 2 + Polynomial.C (-1 / 2 : ℂ) * Polynomial.X ^ 4
  have hdeg : P.natDegree = 4 := by
    have hdeg1 : (Polynomial.C (-3 / 2 : ℂ) * Polynomial.X ^ 2).natDegree ≤ 2 :=
      Polynomial.natDegree_mul_le.trans (by simp)
    have hdeg2 : (Polynomial.C (-1 / 2 : ℂ) * Polynomial.X ^ 4).natDegree = 4 := by
      rw [Polynomial.natDegree_C_mul (by norm_num : (-1 / 2 : ℂ) ≠ 0), Polynomial.natDegree_X_pow]
    rw [show P = _ from rfl, Polynomial.natDegree_add_eq_right_of_natDegree_lt (by omega), hdeg2]
  have hPI : P.eval Complex.I ≠ 0 := by
    have hev : P.eval Complex.I = 1 := by
      simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Complex.I_sq, Complex.I_pow_four]
      norm_num
    rw [hev]; exact one_ne_zero
  have hPnegI : P.eval (-Complex.I) ≠ 0 := by
    have hev : P.eval (-Complex.I) = 1 := by
      simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, neg_sq, Complex.I_sq]
      have h4 : (-Complex.I) ^ 4 = 1 := by
        calc
          (-Complex.I) ^ 4 = ((-Complex.I) ^ 2) ^ 2 := by ring
          _ = (-1 : ℂ) ^ 2 := by rw [neg_sq, Complex.I_sq]
          _ = 1 := by norm_num
      rw [h4]; norm_num
    rw [hev]; exact one_ne_zero
  refine ⟨degFourMeasure, P, isProbabilityMeasure_degFourMeasure, isNonDegenerate_degFourMeasure,
    isAnalyticCharFunAtZero_degFourMeasure, finite_cumulantQuotSet_degFourMeasure,
    hdeg, hPI, hPnegI, fun t ↦ ?_⟩
  rw [charFun_degFourMeasure t]
  congr 2
  simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  ring

end Papers.arxiv_2403_11906
