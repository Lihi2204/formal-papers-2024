module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Lucas Pesenti, "Fourier
   Analysis of Iterative Algorithms", arXiv:2404.07881v2, https://arxiv.org/abs/2404.07881.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.TightNormed
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Moments.Determinacy
import TauCeti.Probability.Moments.VanishingMoments

/-!
# Multivariate Method of Moments and Moment-Determinacy Counterexample

Formalizes the multivariate method of moments from Section 2 (`prelims.tex`, Lemma
`lem:method-of-moments`) of Jones and Pesenti, *"Fourier Analysis of Iterative Algorithms"*
(`arXiv:2404.07881v2`):

- `tendstoInDistribution_of_tendsto_moments_of_exp_moment`: multivariate method of moments under
  finite exponential moments of coordinates.
- `tendstoInDistribution_of_tendsto_moments_of_deg_le_two_gaussian`: specialization to degree
  $\le 2$ polynomials in Gaussian random variables.
- `exists_not_tendstoInDistribution_gaussian_pow_nine`: counterexample showing that higher-degree
  Gaussian polynomials such as $G^9$ ($G \sim \mathcal{N}(0, 1)$) are not moment-determinate.

## Main results

- `tendstoInDistribution_of_tendsto_moments_of_exp_moment`
- `tendstoInDistribution_of_tendsto_moments_of_deg_le_two_gaussian`
- `exists_not_tendstoInDistribution_gaussian_pow_nine`
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Polynomial Finset Set
open scoped ENNReal NNReal Nat Topology BigOperators BoundedContinuousFunction

namespace Papers.arxiv_2404_07881

section MethodOfMoments

private noncomputable def cutoffBCF {d : ℕ} (R : ℝ) (_hR : 0 < R) (q : Fin d → ℕ) :
    (Fin d → ℝ) →ᵇ ℝ where
  toFun x := (∏ i : Fin d, x i ^ q i) * max 0 (min 1 (R + 1 - ‖x‖))
  continuous_toFun := by fun_prop
  map_bounded' := by
    refine ⟨2 * (R + 1) ^ (∑ i : Fin d, q i) + 1, fun x y ↦ ?_⟩
    have hχ : ∀ z : Fin d → ℝ, 0 ≤ max 0 (min 1 (R + 1 - ‖z‖)) ∧
        max 0 (min 1 (R + 1 - ‖z‖)) ≤ 1 := fun z ↦
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hbound : ∀ z : Fin d → ℝ,
        |(∏ i : Fin d, z i ^ q i) * max 0 (min 1 (R + 1 - ‖z‖))| ≤
          (R + 1) ^ (∑ i : Fin d, q i) := by
      intro z
      rw [abs_mul, abs_of_nonneg (hχ z).1]
      rcases le_or_gt ‖z‖ (R + 1) with hz | hz
      · have hprod : |∏ i : Fin d, z i ^ q i| ≤ (R + 1) ^ (∑ i : Fin d, q i) := by
          rw [Finset.abs_prod, ← Finset.prod_pow_eq_pow_sum]
          have hprod_le : ∀ s : Finset (Fin d), ∏ i ∈ s, |z i ^ q i| ≤ ∏ i ∈ s, (R + 1) ^ q i := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | @insert a s ha ih =>
              rw [Finset.prod_insert ha, Finset.prod_insert ha]
              refine mul_le_mul ?_ ih (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
              rw [abs_pow]
              exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm z a).trans hz) _
          exact hprod_le Finset.univ
        exact (mul_le_of_le_one_right (abs_nonneg _) (hχ z).2).trans hprod
      · have hzero : max 0 (min 1 (R + 1 - ‖z‖)) = 0 :=
          max_eq_left ((min_le_right _ _).trans (by linarith))
        rw [hzero, mul_zero]
        positivity
    rw [Real.dist_eq]
    calc |(∏ i, x i ^ q i) * max 0 (min 1 (R + 1 - ‖x‖)) -
          (∏ i, y i ^ q i) * max 0 (min 1 (R + 1 - ‖y‖))|
      _ ≤ |(∏ i, x i ^ q i) * max 0 (min 1 (R + 1 - ‖x‖))| +
          |(∏ i, y i ^ q i) * max 0 (min 1 (R + 1 - ‖y‖))| := abs_sub _ _
      _ ≤ (R + 1) ^ (∑ i, q i) + (R + 1) ^ (∑ i, q i) := add_le_add (hbound x) (hbound y)
      _ ≤ 2 * (R + 1) ^ (∑ i, q i) + 1 := by linarith

private lemma sq_prod_pow_eq {d : ℕ} (q : Fin d → ℕ) (x : Fin d → ℝ) :
    (∏ i : Fin d, x i ^ q i) ^ 2 = ∏ i : Fin d, x i ^ (2 * q i) := by
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← pow_mul, mul_comm]

private lemma integral_mul_sq_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f g : α → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ) (hg2 : Integrable (fun x ↦ g x ^ 2) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) := by
  have hfg : Integrable (fun x ↦ f x * g x) μ := by
    refine ((hf2.add hg2).const_mul (1 / 2 : ℝ)).mono' (hf.mul hg) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, Pi.add_apply, abs_mul]
    nlinarith [sq_abs (f x), sq_abs (g x), sq_nonneg (|f x| - |g x|)]
  let A : ℝ := ∫ x, f x ^ 2 ∂μ
  let B : ℝ := ∫ x, g x ^ 2 ∂μ
  let C : ℝ := ∫ x, f x * g x ∂μ
  have hB_nn : 0 ≤ B := integral_nonneg fun x ↦ sq_nonneg (g x)
  have hquad : ∀ t : ℝ, 0 ≤ A - 2 * t * C + t ^ 2 * B := by
    intro t
    have h0 : 0 ≤ ∫ x, (f x - t * g x) ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
    have h1 : Integrable (fun x ↦ f x ^ 2 - 2 * t * (f x * g x)) μ :=
      hf2.sub (hfg.const_mul (2 * t))
    have h2 : Integrable (fun x ↦ t ^ 2 * g x ^ 2) μ := hg2.const_mul (t ^ 2)
    have hint_eq : ∫ x, (f x - t * g x) ^ 2 ∂μ = A - 2 * t * C + t ^ 2 * B := by
      rw [show (fun x ↦ (f x - t * g x) ^ 2) =
        fun x ↦ (f x ^ 2 - 2 * t * (f x * g x)) + t ^ 2 * g x ^ 2 by ext x; ring]
      rw [integral_add h1 h2, integral_sub hf2 (hfg.const_mul (2 * t)),
        integral_const_mul, integral_const_mul]
    linarith
  rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
  · by_contra hlt
    push Not at hlt
    change A * B < C ^ 2 at hlt
    have hC_ne : C ≠ 0 := by intro h0; rw [h0, ← hB0] at hlt; linarith
    have h1 := hquad ((A + 1) / (2 * C))
    rw [← hB0, mul_zero, add_zero] at h1
    have h2 : 2 * ((A + 1) / (2 * C)) * C = A + 1 := by field_simp [hC_ne]
    linarith
  · have h1 := hquad (C / B)
    have h2 : 2 * (C / B) * C = 2 * (C ^ 2 / B) := by ring
    have h3 : (C / B) ^ 2 * B = C ^ 2 / B := by field_simp [hB_pos.ne']
    rw [h2, h3] at h1
    have h4 : C ^ 2 / B ≤ A := by linarith
    exact (div_le_iff₀ hB_pos).mp h4

private lemma integrable_exp_of_same_even_moments {ν μ : Measure ℝ}
    (hν_pow : ∀ m : ℕ, Integrable (fun y : ℝ ↦ y ^ m) ν)
    (hμ_pow : ∀ m : ℕ, Integrable (fun y : ℝ ↦ y ^ m) μ)
    (hmom : ∀ m : ℕ, ∫ y : ℝ, y ^ m ∂ν = ∫ y : ℝ, y ^ m ∂μ)
    {δ : ℝ} (_hδ_pos : 0 < δ) (hμ_exp : Integrable (fun y : ℝ ↦ Real.exp (δ * |y|)) μ) :
    Integrable (fun y : ℝ ↦ Real.exp (δ * |y|)) ν := by
  have hcosh_μ : Integrable (fun y : ℝ ↦ Real.cosh (δ * y)) μ := by
    refine hμ_exp.mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (Real.cosh_pos _).le, Real.cosh_eq]
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]; linarith [Real.exp_pos (-(δ * y)), Real.exp_le_exp.mpr
        (show -(δ * y) ≤ δ * y by nlinarith)]
    · rw [abs_of_nonpos hy, mul_neg]; linarith [Real.exp_pos (δ * y), Real.exp_le_exp.mpr
        (show δ * y ≤ -(δ * y) by nlinarith)]
  have hterm_nn : ∀ (m : ℕ) (y : ℝ), 0 ≤ (δ * y) ^ (2 * m) / ((2 * m).factorial : ℝ) :=
    fun m y ↦ div_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m) (Nat.cast_nonneg _)
  have hterm_int : ∀ (ρ : Measure ℝ), (∀ m : ℕ, Integrable (fun y : ℝ ↦ y ^ m) ρ) →
      ∀ m : ℕ, Integrable (fun y : ℝ ↦ (δ * y) ^ (2 * m) / ((2 * m).factorial : ℝ)) ρ := by
    intro ρ hρ m
    refine ((hρ (2 * m)).const_mul (δ ^ (2 * m) / ((2 * m).factorial : ℝ))).congr
      (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [mul_pow]; ring
  have hcosh_eq : ∀ y : ℝ, ENNReal.ofReal (Real.cosh (δ * y)) =
      ∑' m : ℕ, ENNReal.ofReal ((δ * y) ^ (2 * m) / ((2 * m).factorial : ℝ)) := by
    intro y
    rw [Real.cosh_eq_tsum (δ * y)]
    exact ENNReal.ofReal_tsum_of_nonneg (fun m ↦ hterm_nn m y) (Real.hasSum_cosh (δ * y)).summable
  have hlint_eq : ∫⁻ y : ℝ, ENNReal.ofReal (Real.cosh (δ * y)) ∂ν =
      ∫⁻ y : ℝ, ENNReal.ofReal (Real.cosh (δ * y)) ∂μ := by
    simp_rw [hcosh_eq]
    rw [lintegral_tsum (fun m ↦ ((hterm_int ν hν_pow m).aemeasurable.ennreal_ofReal)),
      lintegral_tsum (fun m ↦ ((hterm_int μ hμ_pow m).aemeasurable.ennreal_ofReal))]
    refine tsum_congr fun m ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hterm_int ν hν_pow m) (ae_of_all _ (hterm_nn m)),
      ← ofReal_integral_eq_lintegral_ofReal (hterm_int μ hμ_pow m) (ae_of_all _ (hterm_nn m))]
    congr 1
    have hrew : ∀ y : ℝ, (δ * y) ^ (2 * m) / ((2 * m).factorial : ℝ) =
        (δ ^ (2 * m) / ((2 * m).factorial : ℝ)) * y ^ (2 * m) := fun y ↦ by rw [mul_pow]; ring
    simp_rw [hrew]
    rw [integral_const_mul, integral_const_mul, hmom (2 * m)]
  have hcosh_ν : Integrable (fun y : ℝ ↦ Real.cosh (δ * y)) ν := by
    refine ⟨(Real.continuous_cosh.comp (continuous_const.mul continuous_id)).aestronglyMeasurable,
      ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (fun y : ℝ ↦ ‖Real.cosh (δ * y)‖ₑ) =
        fun y : ℝ ↦ ENNReal.ofReal (Real.cosh (δ * y)) :=
      funext fun y ↦ Real.eNorm_eq_ofReal (Real.cosh_pos _).le
    rw [heq, hlint_eq, ← ofReal_integral_eq_lintegral_ofReal hcosh_μ
      (ae_of_all _ fun y ↦ (Real.cosh_pos _).le)]
    exact ENNReal.ofReal_lt_top
  refine (hcosh_ν.const_mul 2).mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.cosh_eq]
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]; linarith [Real.exp_pos (-(δ * y))]
  · rw [abs_of_nonpos hy, mul_neg]; linarith [Real.exp_pos (δ * y)]

private lemma continuous_prod_pow_pi {d : ℕ} (q : Fin d → ℕ) :
    Continuous (fun x : Fin d → ℝ ↦ ∏ i : Fin d, x i ^ q i) := by
  fun_prop

/-- **Multivariate method of moments** (`prelims.tex`, Lemma `lem:method-of-moments`, repaired
form): if all joint moments of $X_n \in \mathbb{R}^d$ converge to those of $Z \in \mathbb{R}^d$,
and each coordinate $Z_i$ has finite exponential moments in a neighborhood of $0$, then
$X_n \overset{d}{\longrightarrow} Z$. -/
theorem tendstoInDistribution_of_tendsto_moments_of_exp_moment
    {d : ℕ} {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {X : ∀ n, Ωn n → Fin d → ℝ} (hX_meas : ∀ n, Measurable (X n))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → Fin d → ℝ} (hZ_meas : Measurable Z)
    (hX_int : ∀ (n : ℕ) (q : Fin d → ℕ), Integrable (fun ω ↦ ∏ i : Fin d, X n ω i ^ q i) (Pn n))
    (hZ_int : ∀ q : Fin d → ℕ, Integrable (fun ω ↦ ∏ i : Fin d, Z ω i ^ q i) P)
    (hmom : ∀ q : Fin d → ℕ,
      Tendsto (fun n ↦ ∫ ω, (∏ i : Fin d, X n ω i ^ q i) ∂(Pn n)) atTop
        (𝓝 (∫ ω, (∏ i : Fin d, Z ω i ^ q i) ∂P)))
    (hexp : ∃ a : ℝ, 0 < a ∧ ∀ i : Fin d, Integrable (fun ω ↦ Real.exp (a * |Z ω i|)) P) :
    TendstoInDistribution X atTop Z Pn P := by
  let μn : ℕ → ProbabilityMeasure (Fin d → ℝ) := fun n ↦
    ⟨(Pn n).map (X n), inferInstance⟩
  let μ : ProbabilityMeasure (Fin d → ℝ) :=
    ⟨P.map Z, inferInstance⟩
  refine ⟨fun n ↦ (hX_meas n).aemeasurable, hZ_meas.aemeasurable, ?_⟩
  change Tendsto μn atTop (𝓝 μ)
  have hμn_int : ∀ (n : ℕ) (q : Fin d → ℕ),
      Integrable (fun x : Fin d → ℝ ↦ ∏ i : Fin d, x i ^ q i) (μn n : Measure (Fin d → ℝ)) := by
    intro n q
    exact (integrable_map_measure (continuous_prod_pow_pi q).aestronglyMeasurable
      (hX_meas n).aemeasurable).mpr (hX_int n q)
  have hμ_int : ∀ q : Fin d → ℕ,
      Integrable (fun x : Fin d → ℝ ↦ ∏ i : Fin d, x i ^ q i) (μ : Measure (Fin d → ℝ)) := by
    intro q
    exact (integrable_map_measure (continuous_prod_pow_pi q).aestronglyMeasurable
      hZ_meas.aemeasurable).mpr (hZ_int q)
  have hμn_mom : ∀ q : Fin d → ℕ,
      Tendsto (fun n ↦ ∫ x : Fin d → ℝ, (∏ i : Fin d, x i ^ q i) ∂(μn n : Measure (Fin d → ℝ)))
        atTop (𝓝 (∫ x : Fin d → ℝ, (∏ i : Fin d, x i ^ q i) ∂(μ : Measure (Fin d → ℝ)))) := by
    intro q
    have heq_n : ∀ n, ∫ x : Fin d → ℝ, (∏ i, x i ^ q i) ∂(μn n : Measure (Fin d → ℝ)) =
        ∫ ω, (∏ i, X n ω i ^ q i) ∂(Pn n) := fun n ↦
      integral_map (hX_meas n).aemeasurable (continuous_prod_pow_pi q).aestronglyMeasurable
    have heq_μ : ∫ x : Fin d → ℝ, (∏ i, x i ^ q i) ∂(μ : Measure (Fin d → ℝ)) =
        ∫ ω, (∏ i, Z ω i ^ q i) ∂P :=
      integral_map hZ_meas.aemeasurable (continuous_prod_pow_pi q).aestronglyMeasurable
    simpa only [heq_n, heq_μ] using hmom q
  let q_sq : Fin d → Fin d → ℕ := fun i j ↦ if j = i then 2 else 0
  have hprod_sq : ∀ (i : Fin d) (x : Fin d → ℝ), (∏ j : Fin d, x j ^ q_sq i j) = x i ^ 2 := by
    intro i x; simp [q_sq]
  have hsq_tend : ∀ i : Fin d,
      Tendsto (fun n ↦ ∫ x : Fin d → ℝ, x i ^ 2 ∂(μn n : Measure (Fin d → ℝ)))
        atTop (𝓝 (∫ x : Fin d → ℝ, x i ^ 2 ∂(μ : Measure (Fin d → ℝ)))) := by
    intro i; simpa only [hprod_sq] using hμn_mom (q_sq i)
  have hsum_sq_tend :
      Tendsto (fun n ↦ ∑ i : Fin d, ∫ x : Fin d → ℝ, x i ^ 2 ∂(μn n : Measure (Fin d → ℝ)))
        atTop (𝓝 (∑ i : Fin d, ∫ x : Fin d → ℝ, x i ^ 2 ∂(μ : Measure (Fin d → ℝ)))) :=
    tendsto_finsetSum Finset.univ fun i _ ↦ hsq_tend i
  let M : ℝ := (∑ i : Fin d, ∫ x : Fin d → ℝ, x i ^ 2 ∂(μ : Measure (Fin d → ℝ))) + 1
  have hM_pos : 0 < M := by
    have hnn : 0 ≤ ∑ i : Fin d, ∫ x : Fin d → ℝ, x i ^ 2 ∂(μ : Measure (Fin d → ℝ)) :=
      Finset.sum_nonneg fun i _ ↦ integral_nonneg fun x ↦ sq_nonneg (x i)
    linarith
  have hev_M : ∀ᶠ n in atTop,
      ∑ i : Fin d, ∫ x : Fin d → ℝ, x i ^ 2 ∂(μn n : Measure (Fin d → ℝ)) ≤ M :=
    (hsum_sq_tend.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h ↦ h.le
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_M
  let S : Set (ProbabilityMeasure (Fin d → ℝ)) := μn '' Set.Ici N₀
  have htight : IsTightMeasureSet {((ν : ProbabilityMeasure (Fin d → ℝ)) : Measure (Fin d → ℝ)) |
      ν ∈ S} := by
    refine isTightMeasureSet_iff_tendsto_measure_norm_gt.mpr ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ : ℝ ↦ (0 : ℝ≥0∞))
      (h := fun r : ℝ ↦ ENNReal.ofReal (M / r ^ 2)) tendsto_const_nhds ?_
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    · have h0 : Tendsto (fun r : ℝ ↦ M / r ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_id)
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp h0
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      refine iSup₂_le fun ρ hρ ↦ ?_
      rcases hρ with ⟨ν, ⟨n, hn, rfl⟩, rfl⟩
      have hint_sum : Integrable (fun x : Fin d → ℝ ↦ ∑ i : Fin d, x i ^ 2)
          (μn n : Measure (Fin d → ℝ)) :=
        integrable_finsetSum Finset.univ fun i _ ↦ by
          simpa only [hprod_sq] using hμn_int n (q_sq i)
      have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := (μn n : Measure (Fin d → ℝ)))
        (f := fun x : Fin d → ℝ ↦ ∑ i : Fin d, x i ^ 2)
        (ae_of_all _ fun x ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _) hint_sum (r ^ 2)
      have hsub : {x : Fin d → ℝ | r < ‖x‖} ⊆ {x : Fin d → ℝ | r ^ 2 ≤ ∑ i : Fin d, x i ^ 2} := by
        intro x hx
        simp only [Set.mem_ofPred_eq] at hx ⊢
        obtain ⟨i, hi⟩ : ∃ i : Fin d, r < |x i| := by
          by_contra hall
          push Not at hall
          exact hx.not_ge ((pi_norm_le_iff_of_nonneg hr.le).mpr fun i ↦ hall i)
        exact ((pow_le_pow_left₀ hr.le hi.le 2).trans_eq (sq_abs (x i))).trans
          (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i))
      have hmeas_real : (μn n : Measure (Fin d → ℝ)).real {x : Fin d → ℝ | r < ‖x‖} ≤
          M / r ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hr), mul_comm]
        calc r ^ 2 * (μn n : Measure (Fin d → ℝ)).real {x : Fin d → ℝ | r < ‖x‖}
          _ ≤ r ^ 2 * (μn n : Measure (Fin d → ℝ)).real {x : Fin d → ℝ | r ^ 2 ≤ ∑ i, x i ^ 2} :=
              mul_le_mul_of_nonneg_left
                (measureReal_mono hsub (measure_ne_top (μn n : Measure (Fin d → ℝ)) _))
                (sq_nonneg r)
          _ ≤ ∫ x : Fin d → ℝ, ∑ i, x i ^ 2 ∂(μn n : Measure (Fin d → ℝ)) := hmarkov
          _ = ∑ i, ∫ x : Fin d → ℝ, x i ^ 2 ∂(μn n : Measure (Fin d → ℝ)) :=
              integral_finsetSum Finset.univ fun i _ ↦ by
                simpa only [hprod_sq] using hμn_int n (q_sq i)
          _ ≤ M := hN₀ n hn
      rw [← ENNReal.ofReal_toReal (measure_ne_top (μn n : Measure (Fin d → ℝ)) _)]
      exact ENNReal.ofReal_le_ofReal hmeas_real
  have hcompact : IsCompact (closure S) := isCompact_closure_of_isTightMeasureSet htight
  refine hcompact.tendsto_nhds_of_unique_mapClusterPt
    (eventually_atTop.mpr ⟨N₀, fun n hn ↦ subset_closure ⟨n, hn, rfl⟩⟩) fun ν _ hcluster ↦ ?_
  obtain ⟨U, hU, hU_tend⟩ := mapClusterPt_iff_ultrafilter.mp hcluster
  have hν_mom : ∀ q : Fin d → ℕ,
      Integrable (fun x : Fin d → ℝ ↦ ∏ i : Fin d, x i ^ q i) (ν : Measure (Fin d → ℝ)) ∧
        ∫ x : Fin d → ℝ, (∏ i : Fin d, x i ^ q i) ∂(ν : Measure (Fin d → ℝ)) =
          ∫ x : Fin d → ℝ, (∏ i : Fin d, x i ^ q i) ∂(μ : Measure (Fin d → ℝ)) := by
    have heven_int : ∀ q : Fin d → ℕ,
        Integrable (fun x : Fin d → ℝ ↦ (∏ i : Fin d, x i ^ q i) ^ 2)
          (ν : Measure (Fin d → ℝ)) := by
      intro q
      let m2 : ℝ := ∫ x : Fin d → ℝ, (∏ i, x i ^ (2 * q i)) ∂(μ : Measure (Fin d → ℝ))
      have hlint_k : ∀ k : ℕ,
          ∫⁻ x : Fin d → ℝ,
            ENNReal.ofReal (cutoffBCF ((k : ℝ) + 1) (by positivity) (fun i ↦ 2 * q i) x)
              ∂(ν : Measure (Fin d → ℝ)) ≤ ENNReal.ofReal m2 := by
        intro k
        let f := cutoffBCF ((k : ℝ) + 1) (by positivity) (fun i ↦ 2 * q i)
        have hf_nn : ∀ x : Fin d → ℝ, 0 ≤ f x := fun x ↦ by
          refine mul_nonneg (Finset.prod_nonneg fun i _ ↦ ?_) (le_max_left _ _)
          rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
        have hf_le : ∀ x : Fin d → ℝ, f x ≤ ∏ i : Fin d, x i ^ (2 * q i) := fun x ↦ by
          refine mul_le_of_le_one_right (Finset.prod_nonneg fun i _ ↦ ?_)
            (max_le zero_le_one (min_le_left _ _))
          rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
        have hweak : Tendsto (fun n ↦ ∫ x, f x ∂(μn n : Measure (Fin d → ℝ))) U
            (𝓝 (∫ x, f x ∂(ν : Measure (Fin d → ℝ)))) :=
          (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hU_tend) f
        have hle_real : ∫ x, f x ∂(ν : Measure (Fin d → ℝ)) ≤ m2 :=
          le_of_tendsto_of_tendsto hweak ((hμn_mom (fun i ↦ 2 * q i)).mono_left hU)
            (Eventually.of_forall fun n ↦ integral_mono (f.integrable _)
              (hμn_int n (fun i ↦ 2 * q i)) hf_le)
        rw [← ofReal_integral_eq_lintegral_ofReal (f.integrable _) (ae_of_all _ hf_nn)]
        exact ENNReal.ofReal_le_ofReal hle_real
      have hliminf : ∀ x : Fin d → ℝ, ENNReal.ofReal ((∏ i, x i ^ q i) ^ 2) =
          atTop.liminf fun k : ℕ ↦
            ENNReal.ofReal (cutoffBCF ((k : ℝ) + 1) (by positivity) (fun i ↦ 2 * q i) x) := by
        intro x
        rw [sq_prod_pow_eq]
        refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_const_nhds.congr' ?_)).liminf_eq.symm
        filter_upwards [eventually_ge_atTop (Nat.ceil ‖x‖)] with k hk
        have hx : ‖x‖ ≤ (k : ℝ) + 1 := by
          linarith [Nat.le_ceil ‖x‖, show (Nat.ceil ‖x‖ : ℝ) ≤ k from Nat.cast_le.mpr hk]
        change (∏ i, x i ^ (2 * q i)) =
          (∏ i, x i ^ (2 * q i)) * max 0 (min 1 ((k : ℝ) + 1 + 1 - ‖x‖))
        have hmin : min 1 ((k : ℝ) + 1 + 1 - ‖x‖) = 1 := min_eq_left (by linarith)
        rw [hmin, max_eq_right zero_le_one, mul_one]
      have hlint_le : ∫⁻ x : Fin d → ℝ, ENNReal.ofReal ((∏ i, x i ^ q i) ^ 2)
          ∂(ν : Measure (Fin d → ℝ)) ≤ ENNReal.ofReal m2 :=
        (lintegral_congr hliminf).trans_le
          ((lintegral_liminf_le fun k : ℕ ↦
            (cutoffBCF ((k : ℝ) + 1) (by positivity)
              (fun i ↦ 2 * q i)).continuous.measurable.ennreal_ofReal).trans
            (liminf_le_of_frequently_le' (Frequently.of_forall hlint_k)))
      refine ⟨((continuous_prod_pow_pi q).pow 2).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm,
        show (fun x : Fin d → ℝ ↦ ‖(∏ i, x i ^ q i) ^ 2‖ₑ) =
          fun x : Fin d → ℝ ↦ ENNReal.ofReal ((∏ i, x i ^ q i) ^ 2) from
          funext fun x ↦ Real.eNorm_eq_ofReal (sq_nonneg _)]
      exact hlint_le.trans_lt ENNReal.ofReal_lt_top
    intro q
    have hq_int : Integrable (fun x : Fin d → ℝ ↦ ∏ i, x i ^ q i) (ν : Measure (Fin d → ℝ)) := by
      refine ((integrable_const (1 : ℝ)).add (heven_int q)).mono'
        (continuous_prod_pow_pi q).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, Pi.add_apply]
      nlinarith [sq_abs (∏ i, x i ^ q i)]
    refine ⟨hq_int, ?_⟩
    let q2 : Fin d → ℕ := fun i ↦ 2 * q i
    let B : ℝ := |∫ x, (∏ i, x i ^ q2 i) ∂(μ : Measure (Fin d → ℝ))| +
      |∫ x, (∏ i, x i ^ (fun i ↦ 2 * q2 i) i) ∂(μ : Measure (Fin d → ℝ))| + 1
    have hB_pos : 0 < B := by positivity
    have hev_B : ∀ᶠ n in atTop,
        ∫ x, (∏ i, x i ^ q2 i) ∂(μn n : Measure (Fin d → ℝ)) ≤ B := by
      have hlt := (hμn_mom q2).eventually (gt_mem_nhds (by
        have : ∫ x, (∏ i, x i ^ q2 i) ∂(μ : Measure (Fin d → ℝ)) < B := by
          linarith [le_abs_self (∫ x, (∏ i, x i ^ q2 i) ∂(μ : Measure (Fin d → ℝ))),
            abs_nonneg (∫ x, (∏ i, x i ^ (fun i ↦ 2 * q2 i) i) ∂(μ : Measure (Fin d → ℝ)))]
        exact this))
      exact hlt.mono fun _ h ↦ h.le
    have hdiff_k : ∀ k : ℕ,
        |∫ x, (∏ i, x i ^ q i) ∂(μ : Measure (Fin d → ℝ)) -
          ∫ x, cutoffBCF ((k : ℝ) + 1) (by positivity) q x ∂(ν : Measure (Fin d → ℝ))| ≤
          Real.sqrt B * Real.sqrt (M / ((k : ℝ) + 1) ^ 2) := by
      intro k
      let R : ℝ := (k : ℝ) + 1
      have hR : 0 < R := by positivity
      let f := cutoffBCF R hR q
      have hweak : Tendsto (fun n ↦ ∫ x, f x ∂(μn n : Measure (Fin d → ℝ))) U
          (𝓝 (∫ x, f x ∂(ν : Measure (Fin d → ℝ)))) :=
        (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hU_tend) f
      have htend_lhs :
          Tendsto (fun n ↦ |∫ x, (∏ i, x i ^ q i) ∂(μn n : Measure (Fin d → ℝ)) -
            ∫ x, f x ∂(μn n : Measure (Fin d → ℝ))|) U
            (𝓝 |∫ x, (∏ i, x i ^ q i) ∂(μ : Measure (Fin d → ℝ)) -
              ∫ x, f x ∂(ν : Measure (Fin d → ℝ))|) :=
        (((hμn_mom q).mono_left hU).sub hweak).abs
      refine le_of_tendsto htend_lhs ?_
      have hev_N0 : ∀ᶠ n in (U : Filter ℕ), N₀ ≤ n := hU (eventually_ge_atTop N₀)
      filter_upwards [hU hev_B, hev_N0] with n hnB hnN0
      rw [← integral_sub (hμn_int n q) (f.integrable _)]
      have hpoint : ∀ x : Fin d → ℝ,
          |(∏ i, x i ^ q i) - f x| ≤ |∏ i, x i ^ q i| * (Set.indicator {x | R < ‖x‖} 1 x) := by
        intro x
        change |(∏ i, x i ^ q i) - (∏ i, x i ^ q i) * max 0 (min 1 (R + 1 - ‖x‖))| ≤ _
        rw [← mul_one_sub, abs_mul]
        by_cases hx : R < ‖x‖
        · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
          refine mul_le_of_le_one_right (abs_nonneg _) ?_
          rw [abs_of_nonneg (sub_nonneg.mpr (max_le zero_le_one (min_le_left _ _)))]
          linarith [le_max_left (0 : ℝ) (min 1 (R + 1 - ‖x‖))]
        · push Not at hx
          have hmin : min 1 (R + 1 - ‖x‖) = 1 := min_eq_left (by linarith)
          rw [hmin, max_eq_right zero_le_one, sub_self, abs_zero, mul_zero,
            Set.indicator_of_notMem (not_lt.mpr hx), mul_zero]
      have hint_ind : Integrable (fun x : Fin d → ℝ ↦
          |∏ i, x i ^ q i| * Set.indicator {x | R < ‖x‖} 1 x) (μn n : Measure (Fin d → ℝ)) := by
        refine (hμn_int n q).norm.mono' ?_ (ae_of_all _ fun x ↦ ?_)
        · exact ((continuous_prod_pow_pi q).norm.measurable.mul
            (measurable_const.indicator
              (isOpen_lt continuous_const continuous_norm).measurableSet)).aestronglyMeasurable
        · simp only [Real.norm_eq_abs, abs_mul, abs_abs, Set.indicator_apply, Pi.one_apply]
          split_ifs <;> simp
      have hint_ind2 : Integrable (fun x : Fin d → ℝ ↦
          (Set.indicator {x | R < ‖x‖} (1 : (Fin d → ℝ) → ℝ) x) ^ 2)
          (μn n : Measure (Fin d → ℝ)) := by
        have hsq_ind : (fun x : Fin d → ℝ ↦
            (Set.indicator {x | R < ‖x‖} (1 : (Fin d → ℝ) → ℝ) x) ^ 2) =
            Set.indicator {x | R < ‖x‖} 1 := by
          ext x; by_cases hx : R < ‖x‖ <;> simp [hx]
        rw [hsq_ind]
        exact (integrable_indicator_iff
          (isOpen_lt continuous_const continuous_norm).measurableSet).mpr
          (integrableOn_const (measure_ne_top _ _))
      have hcs2 : (∫ x, |∏ i, x i ^ q i| * Set.indicator {x | R < ‖x‖} 1 x
          ∂(μn n : Measure (Fin d → ℝ))) ^ 2 ≤
          (∫ x, |∏ i, x i ^ q i| ^ 2 ∂(μn n : Measure (Fin d → ℝ))) *
          (∫ x, (Set.indicator {x | R < ‖x‖} (1 : (Fin d → ℝ) → ℝ) x) ^ 2
            ∂(μn n : Measure (Fin d → ℝ))) := by
        have hsq_g : Integrable (fun x : Fin d → ℝ ↦ |∏ i, x i ^ q i| ^ 2)
            (μn n : Measure (Fin d → ℝ)) := by
          simpa only [sq_abs, sq_prod_pow_eq] using hμn_int n q2
        exact integral_mul_sq_le (μn n : Measure (Fin d → ℝ))
          (continuous_prod_pow_pi q).norm.aestronglyMeasurable
          (measurable_const.indicator
            (isOpen_lt continuous_const continuous_norm).measurableSet).aestronglyMeasurable
          hsq_g hint_ind2
      have hsq_g_le : ∫ x, |∏ i, x i ^ q i| ^ 2 ∂(μn n : Measure (Fin d → ℝ)) ≤ B := by
        simpa only [sq_abs, sq_prod_pow_eq] using hnB
      have hind_le : ∫ x, (Set.indicator {x | R < ‖x‖} (1 : (Fin d → ℝ) → ℝ) x) ^ 2
          ∂(μn n : Measure (Fin d → ℝ)) ≤ M / R ^ 2 := by
        have hsq_ind : (fun x : Fin d → ℝ ↦
            (Set.indicator {x | R < ‖x‖} (1 : (Fin d → ℝ) → ℝ) x) ^ 2) =
            Set.indicator {x | R < ‖x‖} 1 := by
          ext x; by_cases hx : R < ‖x‖ <;> simp [hx]
        rw [hsq_ind, integral_indicator (isOpen_lt continuous_const continuous_norm).measurableSet]
        simp only [Pi.one_apply, integral_const, smul_eq_mul, mul_one, Measure.real,
          Measure.restrict_apply_univ]
        rw [le_div_iff₀ (sq_pos_of_pos hR), mul_comm]
        have hint_sum : Integrable (fun x : Fin d → ℝ ↦ ∑ i : Fin d, x i ^ 2)
            (μn n : Measure (Fin d → ℝ)) :=
          integrable_finsetSum Finset.univ fun i _ ↦ by
            simpa only [hprod_sq] using hμn_int n (q_sq i)
        have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := (μn n : Measure (Fin d → ℝ)))
          (f := fun x : Fin d → ℝ ↦ ∑ i : Fin d, x i ^ 2)
          (ae_of_all _ fun x ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _) hint_sum (R ^ 2)
        have hsub : {x : Fin d → ℝ | R < ‖x‖} ⊆ {x : Fin d → ℝ | R ^ 2 ≤ ∑ i : Fin d, x i ^ 2} := by
          intro x hx
          simp only [Set.mem_ofPred_eq] at hx ⊢
          obtain ⟨i, hi⟩ : ∃ i : Fin d, R < |x i| := by
            by_contra hall
            push Not at hall
            exact hx.not_ge ((pi_norm_le_iff_of_nonneg hR.le).mpr fun i ↦ hall i)
          exact ((pow_le_pow_left₀ hR.le hi.le 2).trans_eq (sq_abs (x i))).trans
            (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i))
        calc R ^ 2 * ((μn n : Measure (Fin d → ℝ)) {x | R < ‖x‖}).toReal
          _ ≤ R ^ 2 * (μn n : Measure (Fin d → ℝ)).real {x | R ^ 2 ≤ ∑ i, x i ^ 2} :=
              mul_le_mul_of_nonneg_left
                (measureReal_mono hsub (measure_ne_top (μn n : Measure (Fin d → ℝ)) _))
                (sq_nonneg R)
          _ ≤ ∫ x, ∑ i, x i ^ 2 ∂(μn n : Measure (Fin d → ℝ)) := hmarkov
          _ = ∑ i, ∫ x, x i ^ 2 ∂(μn n : Measure (Fin d → ℝ)) :=
              integral_finsetSum Finset.univ fun i _ ↦ by
                simpa only [hprod_sq] using hμn_int n (q_sq i)
          _ ≤ M := hN₀ n hnN0
      have hprod_le : (∫ x, |∏ i, x i ^ q i| * Set.indicator {x | R < ‖x‖} 1 x
          ∂(μn n : Measure (Fin d → ℝ))) ^ 2 ≤ (Real.sqrt B * Real.sqrt (M / R ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hB_pos.le, Real.sq_sqrt (div_nonneg hM_pos.le (sq_nonneg R))]
        exact hcs2.trans
          (mul_le_mul hsq_g_le hind_le (integral_nonneg fun _ ↦ sq_nonneg _) hB_pos.le)
      calc |∫ x, ((∏ i, x i ^ q i) - f x) ∂(μn n : Measure (Fin d → ℝ))|
        _ ≤ ∫ x, |(∏ i, x i ^ q i) - f x| ∂(μn n : Measure (Fin d → ℝ)) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ x, |∏ i, x i ^ q i| * Set.indicator {x | R < ‖x‖} 1 x
            ∂(μn n : Measure (Fin d → ℝ)) :=
            integral_mono ((hμn_int n q).sub (f.integrable _)).abs hint_ind hpoint
        _ ≤ Real.sqrt B * Real.sqrt (M / R ^ 2) :=
            (abs_le_of_sq_le_sq' hprod_le (by positivity)).2
    have htend_ν : Tendsto
        (fun k : ℕ ↦ ∫ x, cutoffBCF ((k : ℝ) + 1) (by positivity) q x ∂(ν : Measure (Fin d → ℝ)))
        atTop (𝓝 (∫ x, (∏ i, x i ^ q i) ∂(ν : Measure (Fin d → ℝ)))) :=
      tendsto_integral_of_dominated_convergence (fun x : Fin d → ℝ ↦ ‖∏ i, x i ^ q i‖)
        (fun k ↦ (cutoffBCF ((k : ℝ) + 1) (by positivity) q).continuous.aestronglyMeasurable)
        hq_int.norm
        (fun k ↦ ae_of_all _ fun x ↦ by
          change ‖(∏ i, x i ^ q i) * max 0 (min 1 ((k : ℝ) + 1 + 1 - ‖x‖))‖ ≤ ‖∏ i, x i ^ q i‖
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (le_max_left (0 : ℝ) (min 1 ((k : ℝ) + 1 + 1 - ‖x‖)))]
          exact mul_le_of_le_one_right (abs_nonneg _) (max_le zero_le_one (min_le_left _ _)))
        (ae_of_all _ fun x ↦ tendsto_const_nhds.congr' <| by
          filter_upwards [eventually_ge_atTop (Nat.ceil ‖x‖)] with k hk
          have hx : ‖x‖ ≤ (k : ℝ) + 1 := by
            linarith [Nat.le_ceil ‖x‖, show (Nat.ceil ‖x‖ : ℝ) ≤ k from Nat.cast_le.mpr hk]
          change (∏ i, x i ^ q i) =
            (∏ i, x i ^ q i) * max 0 (min 1 ((k : ℝ) + 1 + 1 - ‖x‖))
          have hmin : min 1 ((k : ℝ) + 1 + 1 - ‖x‖) = 1 := min_eq_left (by linarith)
          rw [hmin, max_eq_right zero_le_one, mul_one])
    have htend_rhs : Tendsto (fun k : ℕ ↦ Real.sqrt B * Real.sqrt (M / ((k : ℝ) + 1) ^ 2))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ M / ((k : ℝ) + 1) ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      simpa using (tendsto_const_nhds (x := Real.sqrt B)).mul
        ((Real.continuous_sqrt.tendsto 0).comp h0)
    have htend_μ : Tendsto
        (fun k : ℕ ↦ ∫ x, cutoffBCF ((k : ℝ) + 1) (by positivity) q x ∂(ν : Measure (Fin d → ℝ)))
        atTop (𝓝 (∫ x, (∏ i, x i ^ q i) ∂(μ : Measure (Fin d → ℝ)))) := by
      have hsub := squeeze_zero_norm (fun k ↦ by rw [Real.norm_eq_abs]; exact hdiff_k k) htend_rhs
      simpa using (tendsto_const_nhds
        (x := ∫ x, (∏ i, x i ^ q i) ∂(μ : Measure (Fin d → ℝ)))).sub hsub
    exact tendsto_nhds_unique htend_ν htend_μ
  refine ProbabilityMeasure.toMeasure_injective
    (Measure.ext_of_charFunDual (funext fun L : StrongDual ℝ (Fin d → ℝ) ↦ ?_))
  rw [charFunDual_eq_charFun_map_one L, charFunDual_eq_charFun_map_one L]
  congr 1
  let t : Fin d → ℝ := fun i ↦ L (Pi.single i 1)
  have hL_meas : Measurable L := L.continuous.measurable
  have hL_eq : ∀ x : Fin d → ℝ, L x = ∑ i : Fin d, x i * t i := by
    intro x
    have hx : x = ∑ i : Fin d, x i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Pi.single_apply]
    conv_lhs => rw [hx]
    simp [t, map_sum, map_smul, smul_eq_mul]
  have hpow_exp : ∀ (x : Fin d → ℝ) (m : ℕ),
      (L x) ^ m = ∑ f : Fin m → Fin d,
        (∏ i : Fin d, t i ^ (Finset.univ.filter (fun k : Fin m ↦ f k = i)).card) *
          (∏ i : Fin d, x i ^ (Finset.univ.filter (fun k : Fin m ↦ f k = i)).card) := by
    intro x m
    rw [hL_eq x, Fintype.sum_pow]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Finset.prod_mul_distrib, mul_comm]
    congr 1
    · rw [← Finset.prod_fiberwise Finset.univ f (fun k ↦ t (f k))]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Finset.prod_congr rfl (fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]), Finset.prod_const]
    · rw [← Finset.prod_fiberwise Finset.univ f (fun k ↦ x (f k))]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Finset.prod_congr rfl (fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]), Finset.prod_const]
  have hlin_pow_int : ∀ (ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure ρ]
      (hρ : ∀ q : Fin d → ℕ, Integrable (fun x : Fin d → ℝ ↦ ∏ i, x i ^ q i) ρ) (m : ℕ),
      Integrable (fun y : ℝ ↦ y ^ m) (ρ.map L) := by
    intro ρ _ hρ m
    rw [integrable_map_measure (by fun_prop) hL_meas.aemeasurable]
    dsimp only [Function.comp_def]
    simp_rw [hpow_exp _ m]
    exact integrable_finsetSum _ fun f _ ↦ (hρ _).const_mul _
  have hlin_mom : ∀ m : ℕ,
      ∫ y : ℝ, y ^ m ∂((ν : Measure (Fin d → ℝ)).map L) =
        ∫ y : ℝ, y ^ m ∂((μ : Measure (Fin d → ℝ)).map L) := by
    intro m
    rw [integral_map hL_meas.aemeasurable (by fun_prop),
      integral_map hL_meas.aemeasurable (by fun_prop)]
    simp_rw [hpow_exp _ m]
    rw [integral_finsetSum _ fun f _ ↦ ((hν_mom _).1).const_mul _,
      integral_finsetSum _ fun f _ ↦ (hμ_int _).const_mul _]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [integral_const_mul, integral_const_mul, (hν_mom _).2]
  obtain ⟨a, ha_pos, ha_int⟩ := hexp
  let T : ℝ := 1 + ∑ i : Fin d, |t i|
  have hT_pos : 0 < T := by positivity
  let δ : ℝ := a / ((d : ℝ) * T + 1)
  have hδ_pos : 0 < δ := by positivity
  have hμ_exp : Integrable (fun y : ℝ ↦ Real.exp (δ * |y|))
      ((μ : Measure (Fin d → ℝ)).map L) := by
    have hexp_meas : ∀ c : ℝ, Measurable (fun y : ℝ ↦ Real.exp (c * |y|)) := fun c ↦
      Real.measurable_exp.comp (measurable_const.mul measurable_norm)
    rw [integrable_map_measure (hexp_meas δ).aestronglyMeasurable hL_meas.aemeasurable]
    have hdom : Integrable (fun x : Fin d → ℝ ↦ 1 + ∑ i : Fin d, Real.exp (a * |x i|))
        (μ : Measure (Fin d → ℝ)) :=
      (integrable_const (1 : ℝ)).add <|
        integrable_finsetSum Finset.univ fun i _ ↦
          (integrable_map_measure ((hexp_meas a).comp (measurable_pi_apply i)).aestronglyMeasurable
            hZ_meas.aemeasurable).mpr (ha_int i)
    refine hdom.mono' ((hexp_meas δ).comp hL_meas).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    dsimp only [Function.comp_def]
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [hL_eq x]
    · have habs_L : δ * |L x| ≤ ∑ i : Fin d, (a / (d : ℝ)) * |x i| := by
        rw [hL_eq x]
        have htri : |∑ i : Fin d, x i * t i| ≤ ∑ i : Fin d, |x i| * |t i| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ (abs_mul _ _).le)
        have hle_T : ∑ i : Fin d, |x i| * |t i| ≤ T * ∑ i : Fin d, |x i| := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hti : |t i| ≤ T := by
            linarith [Finset.single_le_sum (fun j _ ↦ abs_nonneg (t j)) (Finset.mem_univ i)]
          nlinarith [abs_nonneg (x i)]
        have hδ_le : δ * T ≤ a / (d : ℝ) := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr hd)]
          nlinarith
        calc δ * |∑ i : Fin d, x i * t i|
          _ ≤ δ * (T * ∑ i : Fin d, |x i|) :=
              (mul_le_mul_of_nonneg_left htri hδ_pos.le).trans
                (mul_le_mul_of_nonneg_left hle_T hδ_pos.le)
          _ = (δ * T) * ∑ i : Fin d, |x i| := by ring
          _ ≤ (a / (d : ℝ)) * ∑ i : Fin d, |x i| :=
              mul_le_mul_of_nonneg_right hδ_le (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
          _ = ∑ i : Fin d, (a / (d : ℝ)) * |x i| := Finset.mul_sum _ _ _
      have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
        ⟨⟨0, hd⟩, Finset.mem_univ _⟩
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ
        (fun i : Fin d ↦ (a / (d : ℝ)) * |x i|) hne
      have hsum_le : ∑ i : Fin d, (a / (d : ℝ)) * |x i| ≤ a * |x i₀| := by
        calc ∑ i : Fin d, (a / (d : ℝ)) * |x i|
          _ ≤ ∑ _i : Fin d, (a / (d : ℝ)) * |x i₀| :=
              Finset.sum_le_sum fun i _ ↦ hi₀ i (Finset.mem_univ i)
          _ = (d : ℝ) * ((a / (d : ℝ)) * |x i₀|) := by simp
          _ = a * |x i₀| := by field_simp [(Nat.cast_pos.mpr hd).ne']
      have hexp_le : Real.exp (a * |x i₀|) ≤ ∑ i : Fin d, Real.exp (a * |x i|) :=
        Finset.single_le_sum (f := fun i : Fin d ↦ Real.exp (a * |x i|))
          (fun i _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i₀)
      calc Real.exp (δ * |L x|)
        _ ≤ Real.exp (∑ i : Fin d, (a / (d : ℝ)) * |x i|) := Real.exp_le_exp.mpr habs_L
        _ ≤ Real.exp (a * |x i₀|) := Real.exp_le_exp.mpr hsum_le
        _ ≤ ∑ i : Fin d, Real.exp (a * |x i|) := hexp_le
        _ ≤ 1 + ∑ i : Fin d, Real.exp (a * |x i|) := le_add_of_nonneg_left zero_le_one
  have hν_exp : Integrable (fun y : ℝ ↦ Real.exp (δ * |y|))
      ((ν : Measure (Fin d → ℝ)).map L) :=
    integrable_exp_of_same_even_moments
      (hlin_pow_int (ν : Measure _) fun q ↦ (hν_mom q).1)
      (hlin_pow_int (μ : Measure _) hμ_int)
      hlin_mom hδ_pos hμ_exp
  exact TauCeti.Measure.ext_of_forall_integral_pow_eq_of_exists_integrable_exp
    ⟨δ, hδ_pos, hν_exp⟩ ⟨δ, hδ_pos, hμ_exp⟩ hlin_mom

private lemma integrable_exp_quarter_sq_gaussianReal_zero_one :
    Integrable (fun z : ℝ ↦ Real.exp ((1 / 4 : ℝ) * z ^ 2)) (gaussianReal 0 1) := by
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero]
  have hint : Integrable (fun z : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
      Real.exp (-(1 / 4 : ℝ) * z ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
  refine hint.congr (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [smul_eq_mul, TauCeti.Probability.gaussianPDFReal_zero_one, mul_assoc, ← Real.exp_add]
  congr 2
  ring

private lemma exists_integrable_exp_poly_deg_le_two_gaussian (m : ℝ) (v : ℝ≥0) (p : ℝ[X])
    (hp : p.degree ≤ 2) :
    ∃ a : ℝ, 0 < a ∧ Integrable (fun y : ℝ ↦ Real.exp (a * |y|))
      ((gaussianReal m v).map (fun x : ℝ ↦ p.eval x)) := by
  have hp_nat : p.natDegree ≤ 2 := Polynomial.natDegree_le_of_degree_le hp
  have hp_eq : ∀ x : ℝ, p.eval x = p.coeff 0 + p.coeff 1 * x + p.coeff 2 * x ^ 2 := by
    intro x
    conv_lhs => rw [Polynomial.as_sum_range' p 3 (Nat.lt_succ_of_le hp_nat)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Polynomial.eval_add, Polynomial.eval_monomial]
    ring
  let c₀ : ℝ := |p.coeff 0|
  let c₁ : ℝ := |p.coeff 1|
  let c₂ : ℝ := |p.coeff 2|
  let C₀ : ℝ := c₀ + c₁ + (c₁ + c₂) * (2 * m ^ 2)
  let C₁ : ℝ := 2 * (c₁ + c₂) * (v : ℝ)
  let a : ℝ := (4 * (C₁ + 1))⁻¹
  have ha_pos : 0 < a := by positivity
  refine ⟨a, ha_pos, ?_⟩
  have hmap : gaussianReal m v =
      (gaussianReal 0 1).map (fun z : ℝ ↦ m + Real.sqrt (v : ℝ) * z) := by
    have hcomp : (fun z : ℝ ↦ m + Real.sqrt (v : ℝ) * z) =
        (m + ·) ∘ (Real.sqrt (v : ℝ) * ·) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
      gaussianReal_map_const_mul, gaussianReal_map_const_add]
    simp
  rw [hmap, Measure.map_map (by fun_prop) (by fun_prop),
    integrable_map_measure (by fun_prop) (by fun_prop)]
  change Integrable (fun z : ℝ ↦ Real.exp (a * |p.eval (m + Real.sqrt (v : ℝ) * z)|))
    (gaussianReal 0 1)
  refine (integrable_exp_quarter_sq_gaussianReal_zero_one.const_mul (Real.exp (a * C₀))).mono'
    (by fun_prop) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  set x : ℝ := m + Real.sqrt (v : ℝ) * z
  have habs_p : |p.eval x| ≤ (c₀ + c₁) + (c₁ + c₂) * x ^ 2 := by
    rw [hp_eq x]
    have hx_le : |x| ≤ 1 + x ^ 2 := by nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
    calc |p.coeff 0 + p.coeff 1 * x + p.coeff 2 * x ^ 2|
      _ ≤ |p.coeff 0 + p.coeff 1 * x| + |p.coeff 2 * x ^ 2| := abs_add_le _ _
      _ ≤ |p.coeff 0| + |p.coeff 1 * x| + |p.coeff 2 * x ^ 2| := by
          linarith [abs_add_le (p.coeff 0) (p.coeff 1 * x)]
      _ = c₀ + c₁ * |x| + c₂ * x ^ 2 := by rw [abs_mul, abs_mul, abs_pow, sq_abs]
      _ ≤ c₀ + c₁ * (1 + x ^ 2) + c₂ * x ^ 2 := by nlinarith [abs_nonneg (p.coeff 1)]
      _ = (c₀ + c₁) + (c₁ + c₂) * x ^ 2 := by ring
  have hx2 : x ^ 2 ≤ 2 * m ^ 2 + 2 * (v : ℝ) * z ^ 2 := by
    have hsq : (Real.sqrt (v : ℝ) * z) ^ 2 = (v : ℝ) * z ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (NNReal.coe_nonneg v)]
    nlinarith [sq_nonneg (m - Real.sqrt (v : ℝ) * z)]
  have hc12 : 0 ≤ c₁ + c₂ := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have haC1 : a * C₁ ≤ 1 / 4 := by
    rw [show a * C₁ = C₁ / (4 * (C₁ + 1)) by ring, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [show 0 ≤ C₁ by positivity]
  calc a * |p.eval x|
    _ ≤ a * ((c₀ + c₁) + (c₁ + c₂) * (2 * m ^ 2 + 2 * (v : ℝ) * z ^ 2)) :=
        mul_le_mul_of_nonneg_left (habs_p.trans (by nlinarith)) ha_pos.le
    _ = a * C₀ + (a * C₁) * z ^ 2 := by simp [C₀, C₁]; ring
    _ ≤ a * C₀ + (1 / 4 : ℝ) * z ^ 2 := by nlinarith [sq_nonneg z]

/-- **Multivariate method of moments for degree $\le 2$ Gaussian polynomials** (`prelims.tex`,
Lemma `lem:method-of-moments`, repaired form): if all joint moments of $X_n \in \mathbb{R}^d$
converge to those of $Z \in \mathbb{R}^d$, and each coordinate $Z_i$ has the distribution of a
polynomial of degree at most $2$ in a Gaussian random variable, then
$X_n \overset{d}{\longrightarrow} Z$. -/
theorem tendstoInDistribution_of_tendsto_moments_of_deg_le_two_gaussian
    {d : ℕ} {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {X : ∀ n, Ωn n → Fin d → ℝ} (hX_meas : ∀ n, Measurable (X n))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → Fin d → ℝ} (hZ_meas : Measurable Z)
    (hX_int : ∀ (n : ℕ) (q : Fin d → ℕ), Integrable (fun ω ↦ ∏ i : Fin d, X n ω i ^ q i) (Pn n))
    (hZ_int : ∀ q : Fin d → ℕ, Integrable (fun ω ↦ ∏ i : Fin d, Z ω i ^ q i) P)
    (hmom : ∀ q : Fin d → ℕ,
      Tendsto (fun n ↦ ∫ ω, (∏ i : Fin d, X n ω i ^ q i) ∂(Pn n)) atTop
        (𝓝 (∫ ω, (∏ i : Fin d, Z ω i ^ q i) ∂P)))
    (hgauss : ∀ i : Fin d, ∃ (m : ℝ) (v : ℝ≥0) (p : ℝ[X]),
      p.degree ≤ 2 ∧ Measure.map (fun ω ↦ Z ω i) P = (gaussianReal m v).map (fun x ↦ p.eval x)) :
    TendstoInDistribution X atTop Z Pn P := by
  choose m v p hp_deg hp_law using hgauss
  choose ai hai_pos hai_int using fun i : Fin d ↦
    exists_integrable_exp_poly_deg_le_two_gaussian (m i) (v i) (p i) (hp_deg i)
  let a : ℝ := (1 + ∑ i : Fin d, (ai i)⁻¹)⁻¹
  have ha_pos : 0 < a := by
    have : 0 ≤ ∑ i : Fin d, (ai i)⁻¹ := Finset.sum_nonneg fun i _ ↦ (inv_pos.mpr (hai_pos i)).le
    positivity
  refine tendstoInDistribution_of_tendsto_moments_of_exp_moment hX_meas hZ_meas hX_int hZ_int hmom
    ⟨a, ha_pos, fun i ↦ ?_⟩
  have hint_i : Integrable (fun ω ↦ Real.exp (ai i * |Z ω i|)) P := by
    have h1 : Integrable (fun y : ℝ ↦ Real.exp (ai i * |y|))
        (Measure.map (fun ω ↦ Z ω i) P) := by
      rw [hp_law i]
      exact hai_int i
    exact (integrable_map_measure (Continuous.aestronglyMeasurable (by fun_prop))
      ((measurable_pi_apply i).comp hZ_meas).aemeasurable).mp h1
  refine hint_i.mono' (by fun_prop) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  have hle_sum : (ai i)⁻¹ ≤ 1 + ∑ j : Fin d, (ai j)⁻¹ := by
    linarith [Finset.single_le_sum (fun j _ ↦ (inv_pos.mpr (hai_pos j)).le) (Finset.mem_univ i)]
  calc a = (1 + ∑ j : Fin d, (ai j)⁻¹)⁻¹ := rfl
    _ ≤ ((ai i)⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr (hai_pos i)) hle_sum
    _ = ai i := inv_inv (ai i)

private noncomputable def momentCounterexamplePerturb (u : ℝ) : ℝ :=
  if 0 < u then
    (1 / 120000 : ℝ) * u ^ 8 * Real.exp (-(1 / 2 : ℝ) * u ^ 3) *
      Real.sin ((Real.sqrt 3 / 2) * u ^ 3)
  else 0

private lemma measurable_momentCounterexamplePerturb :
    Measurable momentCounterexamplePerturb := by
  unfold momentCounterexamplePerturb
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

private lemma abs_momentCounterexamplePerturb_le (u : ℝ) :
    |momentCounterexamplePerturb u| ≤ (1 / 2 : ℝ) * gaussianPDFReal 0 1 u := by
  unfold momentCounterexamplePerturb
  split_ifs with hu
  · have hpi : (1 / 3 : ℝ) ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
      have hsq : Real.sqrt (2 * Real.pi) ≤ 3 := by
        rw [Real.sqrt_le_iff]
        refine ⟨by norm_num, ?_⟩
        linarith [Real.pi_lt_four]
      calc (1 / 3 : ℝ) = 3⁻¹ := by norm_num
        _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ := inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hsq
    have hpdf : (1 / 3 : ℝ) * Real.exp (-(1 / 2 : ℝ) * u ^ 2) ≤ gaussianPDFReal 0 1 u := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one]
      have hexp : -(u ^ 2 / 2) = -(1 / 2 : ℝ) * u ^ 2 := by ring
      rw [hexp]
      exact mul_le_mul_of_nonneg_right hpi (Real.exp_pos _).le
    have hsin : |Real.sin ((Real.sqrt 3 / 2) * u ^ 3)| ≤ 1 := Real.abs_sin_le_one _
    have habs : |(1 / 120000 : ℝ) * u ^ 8 * Real.exp (-(1 / 2 : ℝ) * u ^ 3) *
        Real.sin ((Real.sqrt 3 / 2) * u ^ 3)| ≤
        (1 / 120000 : ℝ) * (u ^ 8 * Real.exp (-(1 / 2 : ℝ) * u ^ 3)) := by
      have hpos : 0 ≤ (1 / 120000 : ℝ) * u ^ 8 * Real.exp (-(1 / 2 : ℝ) * u ^ 3) := by positivity
      calc |(1 / 120000 : ℝ) * u ^ 8 * Real.exp (-(1 / 2 : ℝ) * u ^ 3) *
            Real.sin ((Real.sqrt 3 / 2) * u ^ 3)|
        _ = ((1 / 120000 : ℝ) * u ^ 8 * Real.exp (-(1 / 2 : ℝ) * u ^ 3)) *
              |Real.sin ((Real.sqrt 3 / 2) * u ^ 3)| := by
            rw [abs_mul, abs_of_nonneg hpos]
        _ ≤ ((1 / 120000 : ℝ) * u ^ 8 * Real.exp (-(1 / 2 : ℝ) * u ^ 3)) * 1 :=
            mul_le_mul_of_nonneg_left hsin hpos
        _ = (1 / 120000 : ℝ) * (u ^ 8 * Real.exp (-(1 / 2 : ℝ) * u ^ 3)) := by ring
    have hcore : u ^ 8 * Real.exp (-(1 / 2 : ℝ) * u ^ 3) ≤
        18432 * Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
      rcases le_or_gt u 2 with hu2 | hu2
      · have hu8 : u ^ 8 ≤ 256 := by
          calc u ^ 8 ≤ 2 ^ 8 := pow_le_pow_left₀ hu.le hu2 8
            _ = 256 := by norm_num
        have hexp1 : Real.exp (-(1 / 2 : ℝ) * u ^ 3) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [pow_nonneg hu.le 3])
        have hexp2 : (1 : ℝ) ≤ 8 * Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
          have h1 : Real.exp ((1 / 2 : ℝ) * u ^ 2) ≤ Real.exp 2 :=
            Real.exp_le_exp.mpr (by nlinarith)
          have h2 : Real.exp 2 ≤ 8 := by
            have he : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
            calc Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
              _ ≤ 2.72 * 2.72 := mul_le_mul he he (Real.exp_pos 1).le (by norm_num)
              _ ≤ 8 := by norm_num
          have hprod : Real.exp (-(1 / 2 : ℝ) * u ^ 2) * Real.exp ((1 / 2 : ℝ) * u ^ 2) = 1 := by
            rw [← Real.exp_add]; simp
          nlinarith [Real.exp_pos (-(1 / 2 : ℝ) * u ^ 2)]
        calc u ^ 8 * Real.exp (-(1 / 2 : ℝ) * u ^ 3)
          _ ≤ 256 * 1 := mul_le_mul hu8 hexp1 (Real.exp_pos _).le (by norm_num)
          _ ≤ 256 * (8 * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) := by linarith
          _ ≤ 18432 * Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
              nlinarith [Real.exp_pos (-(1 / 2 : ℝ) * u ^ 2)]
      · have hu8 : u ^ 8 ≤ (u ^ 3) ^ 4 := by
          have : (u ^ 3) ^ 4 = u ^ 12 := by ring
          rw [this]
          exact pow_le_pow_right₀ (by linarith) (by norm_num)
        have hsum := Real.sum_le_exp_of_nonneg (x := (1 / 4 : ℝ) * u ^ 3) (by positivity) 5
        have hterm4 : ((1 / 4 : ℝ) * u ^ 3) ^ 4 / (Nat.factorial 4 : ℝ) ≤
            ∑ i ∈ Finset.range 5, ((1 / 4 : ℝ) * u ^ 3) ^ i / (Nat.factorial i : ℝ) :=
          Finset.single_le_sum (f := fun i ↦ ((1 / 4 : ℝ) * u ^ 3) ^ i / (Nat.factorial i : ℝ))
            (fun i _ ↦ div_nonneg (pow_nonneg (by positivity) i) (Nat.cast_nonneg _))
            (Finset.mem_range.mpr (by norm_num))
        have hu12 : (u ^ 3) ^ 4 ≤ 6144 * Real.exp ((1 / 4 : ℝ) * u ^ 3) := by
          have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num
          rw [hfac] at hterm4
          have hle := hterm4.trans hsum
          have : ((1 / 4 : ℝ) * u ^ 3) ^ 4 / 24 = (u ^ 3) ^ 4 / 6144 := by ring
          linarith
        have hexp_split : Real.exp (-(1 / 2 : ℝ) * u ^ 3) ≤
            Real.exp (-(1 / 4 : ℝ) * u ^ 3) * Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          nlinarith [sq_nonneg u]
        have hcancel : Real.exp ((1 / 4 : ℝ) * u ^ 3) * Real.exp (-(1 / 4 : ℝ) * u ^ 3) = 1 := by
          rw [← Real.exp_add]; simp
        calc u ^ 8 * Real.exp (-(1 / 2 : ℝ) * u ^ 3)
          _ ≤ (u ^ 3) ^ 4 * (Real.exp (-(1 / 4 : ℝ) * u ^ 3) * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) :=
              mul_le_mul hu8 hexp_split (Real.exp_pos _).le (by positivity)
          _ ≤ (6144 * Real.exp ((1 / 4 : ℝ) * u ^ 3)) *
                (Real.exp (-(1 / 4 : ℝ) * u ^ 3) * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) :=
              mul_le_mul_of_nonneg_right hu12 (by positivity)
          _ = 6144 * (Real.exp ((1 / 4 : ℝ) * u ^ 3) * Real.exp (-(1 / 4 : ℝ) * u ^ 3)) *
                Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by ring
          _ = 6144 * Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by rw [hcancel, mul_one]
          _ ≤ 18432 * Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
              nlinarith [Real.exp_pos (-(1 / 2 : ℝ) * u ^ 2)]
    have habs2 : (1 / 120000 : ℝ) * (u ^ 8 * Real.exp (-(1 / 2 : ℝ) * u ^ 3)) ≤
        (1 / 120000 : ℝ) * (18432 * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) :=
      mul_le_mul_of_nonneg_left hcore (by norm_num)
    linarith [Real.exp_pos (-(1 / 2 : ℝ) * u ^ 2)]
  · rw [abs_zero]
    exact mul_nonneg (by norm_num) (gaussianPDFReal_nonneg 0 1 u)

private lemma momentCounterexamplePerturb_pos_of_mem_Ioo {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    0 < momentCounterexamplePerturb u := by
  unfold momentCounterexamplePerturb
  rw [ite_eq_left hu.1]
  have hsqrt : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hu_pos : 0 < u := hu.1
  have hu3 : u ^ 3 < 1 := pow_lt_one₀ hu.1.le hu.2 (by norm_num)
  have harg_pos : 0 < (Real.sqrt 3 / 2) * u ^ 3 := by positivity
  have harg_lt : (Real.sqrt 3 / 2) * u ^ 3 < Real.pi := by
    have h1 : (Real.sqrt 3 / 2) * u ^ 3 < 1 := by
      calc (Real.sqrt 3 / 2) * u ^ 3
        _ ≤ 1 * u ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hu.1.le 3)
        _ < 1 := by linarith
    linarith [Real.pi_gt_three]
  have hsin : 0 < Real.sin ((Real.sqrt 3 / 2) * u ^ 3) :=
    Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt
  have hu8 : 0 < u ^ 8 := pow_pos hu_pos 8
  have hexp : 0 < Real.exp (-(1 / 2 : ℝ) * u ^ 3) := Real.exp_pos _
  positivity

private lemma integral_pow_nine_mul_perturb (m : ℕ) :
    ∫ u : ℝ, u ^ (9 * m) * momentCounterexamplePerturb u = 0 := by
  let c : ℂ := ⟨1 / 2, -(Real.sqrt 3 / 2)⟩
  have hc_cube : c ^ 3 = -1 := by
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [pow_three]
    apply Complex.ext
    · simp only [c, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.one_re]
      ring_nf
      rw [hsq]
      norm_num
    · simp only [c, Complex.mul_re, Complex.mul_im, Complex.neg_im, Complex.one_im]
      ring_nf
      have hcube_sq : Real.sqrt 3 ^ 3 = Real.sqrt 3 * Real.sqrt 3 ^ 2 := by ring
      rw [hcube_sq, hsq]
      ring
  let n : ℕ := 3 * m + 2
  have hn_pow : c ^ (n + 1) = (-1 : ℂ) ^ (m + 1) := by
    have hexp : n + 1 = 3 * (m + 1) := by omega
    rw [hexp, pow_mul, hc_cube]
  let F : ℝ → ℂ := fun u ↦ -(1 / 3 : ℂ) *
    ∑ j ∈ Finset.range (n + 1),
      ((n.factorial : ℂ) / ((j.factorial : ℂ) * c ^ (n + 1 - j))) *
        ((u : ℂ) ^ 3) ^ j * Complex.exp (-c * (u : ℂ) ^ 3)
  let f : ℝ → ℂ := fun u ↦ (u : ℂ) ^ (9 * m + 8) * Complex.exp (-c * (u : ℂ) ^ 3)
  have hc_ne : c ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp [c] at this
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt F (f u) u := by
    intro u _
    have hu_deriv : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
    have hcube : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ 3) (3 * (u : ℂ) ^ 2) u := by
      convert hu_deriv.pow 3 using 1
      ring
    have hexp_d : HasDerivAt (fun x : ℝ ↦ Complex.exp (-c * (x : ℂ) ^ 3))
        (Complex.exp (-c * (u : ℂ) ^ 3) * (-c * (3 * (u : ℂ) ^ 2))) u :=
      (hcube.const_mul (-c)).cexp
    have hterm_d : ∀ j ∈ Finset.range (n + 1),
        HasDerivAt
          (fun x : ℝ ↦ ((n.factorial : ℂ) / ((j.factorial : ℂ) * c ^ (n + 1 - j))) *
            ((x : ℂ) ^ 3) ^ j * Complex.exp (-c * (x : ℂ) ^ 3))
          (((n.factorial : ℂ) / ((j.factorial : ℂ) * c ^ (n + 1 - j))) *
            ((j : ℂ) * ((u : ℂ) ^ 3) ^ (j - 1) * (3 * (u : ℂ) ^ 2) *
              Complex.exp (-c * (u : ℂ) ^ 3) +
              ((u : ℂ) ^ 3) ^ j *
                (Complex.exp (-c * (u : ℂ) ^ 3) * (-c * (3 * (u : ℂ) ^ 2))))) u := by
      intro j _
      have hpow_j : HasDerivAt (fun x : ℝ ↦ ((x : ℂ) ^ 3) ^ j)
          ((j : ℂ) * ((u : ℂ) ^ 3) ^ (j - 1) * (3 * (u : ℂ) ^ 2)) u := by
        rcases j with _ | j
        · simp [hasDerivAt_const]
        · convert hcube.pow (j + 1) using 1
      have hmul := (hpow_j.const_mul
        ((n.factorial : ℂ) / ((j.factorial : ℂ) * c ^ (n + 1 - j)))).mul hexp_d
      convert hmul using 1
      ring
    have hsum_d := (HasDerivAt.sum hterm_d).const_mul (-(1 / 3 : ℂ))
    have hF_eq : (fun y : ℝ ↦ -(1 / 3 : ℂ) *
        (∑ i ∈ Finset.range (n + 1), fun x : ℝ ↦
          ((n.factorial : ℂ) / ((i.factorial : ℂ) * c ^ (n + 1 - i))) *
            ((x : ℂ) ^ 3) ^ i * Complex.exp (-c * (x : ℂ) ^ 3)) y) = F := by
      ext y; simp [F]
    rw [hF_eq] at hsum_d
    have hteles : ∀ k : ℕ, k ≤ n →
        -(1 / 3 : ℂ) * ∑ j ∈ Finset.range (k + 1),
          ((n.factorial : ℂ) / ((j.factorial : ℂ) * c ^ (n + 1 - j))) *
            ((j : ℂ) * ((u : ℂ) ^ 3) ^ (j - 1) * (3 * (u : ℂ) ^ 2) *
              Complex.exp (-c * (u : ℂ) ^ 3) +
              ((u : ℂ) ^ 3) ^ j * (Complex.exp (-c * (u : ℂ) ^ 3) * (-c * (3 * (u : ℂ) ^ 2)))) =
        ((n.factorial : ℂ) / ((k.factorial : ℂ) * c ^ (n - k))) *
          ((u : ℂ) ^ 3) ^ k * (u : ℂ) ^ 2 * Complex.exp (-c * (u : ℂ) ^ 3) := by
      intro k hk
      induction k with
      | zero =>
        simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero,
          Nat.cast_one, one_mul, Nat.sub_zero, Nat.cast_zero, zero_mul, zero_add, pow_zero, mul_one]
        have hc_split : c ^ (n + 1) = c * c ^ n := pow_succ' c n
        rw [hc_split]
        field_simp [hc_ne]
      | succ k ih =>
        rw [Finset.sum_range_succ, mul_add, ih (Nat.le_of_succ_le hk)]
        have hfac : ((k + 1).factorial : ℂ) = (k + 1 : ℂ) * (k.factorial : ℂ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hpow_c : c ^ (n - k) = c * c ^ (n - (k + 1)) := by
          have : n - k = (n - (k + 1)) + 1 := by omega
          rw [this, pow_succ']
        have hfac_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hk1_ne : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
        have hcpow_ne : c ^ (n - (k + 1)) ≠ 0 := pow_ne_zero _ hc_ne
        have hsub_eq : n + 1 - (k + 1) = n - k := by omega
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        rw [hsub_eq, hpow_c, hfac]
        field_simp [hfac_ne, hk1_ne, hc_ne, hcpow_ne]
        ring
    have htop := hteles n le_rfl
    rw [Nat.sub_self, pow_zero, mul_one, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),
      one_mul] at htop
    convert hsum_d using 1
    rw [htop]
    simp only [f, n]
    have hpow_u : ((u : ℂ) ^ 3) ^ (3 * m + 2) * (u : ℂ) ^ 2 = (u : ℂ) ^ (9 * m + 8) := by
      rw [← pow_mul, ← pow_add]
      congr 1; omega
    rw [hpow_u]
  have hf_int : IntegrableOn f (Set.Ioi 0) := by
    let N := 9 * m + 9
    let C : ℝ := (1 + (Nat.factorial N : ℝ) * 4 ^ N) * 3
    have hdom_int : Integrable (fun u : ℝ ↦ C * Real.exp (-(1 / 4 : ℝ) * u ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul C
    refine hdom_int.integrableOn.mono' (by fun_prop) ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ ?_
    have hu_pos : 0 < u := hu
    have hnorm : ‖f u‖ = u ^ (9 * m + 8) * Real.exp (-(1 / 2 : ℝ) * u ^ 3) := by
      simp only [f, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu_pos.le,
        Complex.norm_exp]
      congr 2
      have hre : (-c * (u : ℂ) ^ 3).re = -(1 / 2 : ℝ) * u ^ 3 := by
        have : (u : ℂ) ^ 3 = ((u ^ 3 : ℝ) : ℂ) := by push_cast; ring
        rw [this, neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        simp [c]
      rw [hre]
    rw [hnorm]
    have hu_pow : u ^ (9 * m + 8) ≤ 1 + (u ^ 3) ^ N := by
      rcases le_or_gt u 1 with hu1 | hu1
      · linarith [pow_le_one₀ hu_pos.le hu1 (n := 9 * m + 8), pow_nonneg (pow_nonneg hu_pos.le 3) N]
      · have : u ^ (9 * m + 8) ≤ (u ^ 3) ^ N := by
          rw [← pow_mul]
          exact pow_le_pow_right₀ hu1.le (by omega)
        linarith
    have hsum := Real.sum_le_exp_of_nonneg (x := (1 / 4 : ℝ) * u ^ 3) (by positivity) (N + 1)
    have hterm : ((1 / 4 : ℝ) * u ^ 3) ^ N / (Nat.factorial N : ℝ) ≤
        Real.exp ((1 / 4 : ℝ) * u ^ 3) :=
      (Finset.single_le_sum (f := fun i ↦ ((1 / 4 : ℝ) * u ^ 3) ^ i / (Nat.factorial i : ℝ))
        (fun i _ ↦ div_nonneg (pow_nonneg (by positivity) i) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_self N))).trans hsum
    have hpowN : (u ^ 3) ^ N ≤ (Nat.factorial N : ℝ) * 4 ^ N * Real.exp ((1 / 4 : ℝ) * u ^ 3) := by
      have hfac_pos : (0 : ℝ) < Nat.factorial N := Nat.cast_pos.mpr (Nat.factorial_pos N)
      have hq : ((1 / 4 : ℝ) * u ^ 3) ^ N = (4 ^ N)⁻¹ * (u ^ 3) ^ N := by
        rw [mul_pow, one_div, inv_pow]
      rw [hq, div_eq_mul_inv] at hterm
      have h1 := mul_le_mul_of_nonneg_left hterm hfac_pos.le
      have hcancel1 : (Nat.factorial N : ℝ) * ((4 ^ N)⁻¹ * (u ^ 3) ^ N * (Nat.factorial N : ℝ)⁻¹) =
          (4 ^ N)⁻¹ * (u ^ 3) ^ N := by field_simp [hfac_pos.ne']
      rw [hcancel1] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 ^ N)
      have hcancel2 : (4 : ℝ) ^ N * ((4 ^ N)⁻¹ * (u ^ 3) ^ N) = (u ^ 3) ^ N := by field_simp
      linarith
    have hexp_bound : Real.exp (-(1 / 2 : ℝ) * u ^ 3) ≤
        Real.exp 1 * Real.exp (-(1 / 4 : ℝ) * u ^ 3) * Real.exp (-(1 / 4 : ℝ) * u ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      nlinarith [sq_nonneg (u - 1), sq_nonneg u]
    have hcancel_e : Real.exp ((1 / 4 : ℝ) * u ^ 3) * Real.exp (-(1 / 4 : ℝ) * u ^ 3) = 1 := by
      rw [← Real.exp_add]; simp
    have h1_le : (1 : ℝ) ≤ Real.exp ((1 / 4 : ℝ) * u ^ 3) := Real.one_le_exp (by positivity)
    have htot : u ^ (9 * m + 8) ≤
        (1 + (Nat.factorial N : ℝ) * 4 ^ N) * Real.exp ((1 / 4 : ℝ) * u ^ 3) := by
      linarith
    have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
    calc u ^ (9 * m + 8) * Real.exp (-(1 / 2 : ℝ) * u ^ 3)
      _ ≤ ((1 + (Nat.factorial N : ℝ) * 4 ^ N) * Real.exp ((1 / 4 : ℝ) * u ^ 3)) *
            (Real.exp 1 * Real.exp (-(1 / 4 : ℝ) * u ^ 3) * Real.exp (-(1 / 4 : ℝ) * u ^ 2)) :=
          mul_le_mul htot hexp_bound (Real.exp_pos _).le (by positivity)
      _ = (1 + (Nat.factorial N : ℝ) * 4 ^ N) * Real.exp 1 *
            (Real.exp ((1 / 4 : ℝ) * u ^ 3) * Real.exp (-(1 / 4 : ℝ) * u ^ 3)) *
            Real.exp (-(1 / 4 : ℝ) * u ^ 2) := by ring
      _ = ((1 + (Nat.factorial N : ℝ) * 4 ^ N) * Real.exp 1) * Real.exp (-(1 / 4 : ℝ) * u ^ 2) := by
          rw [hcancel_e, mul_one]
      _ ≤ C * Real.exp (-(1 / 4 : ℝ) * u ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left he3 (by positivity)
  have hF_tend : Tendsto F atTop (𝓝 0) := by
    suffices hsum_tend : Tendsto (fun u : ℝ ↦ ∑ j ∈ Finset.range (n + 1),
        ((n.factorial : ℂ) / ((j.factorial : ℂ) * c ^ (n + 1 - j))) *
          ((u : ℂ) ^ 3) ^ j * Complex.exp (-c * (u : ℂ) ^ 3)) atTop (𝓝 0) by
      simpa [F] using hsum_tend.const_mul (-(1 / 3 : ℂ))
    rw [← Finset.sum_const_zero (s := Finset.range (n + 1))]
    refine tendsto_finsetSum (Finset.range (n + 1)) fun j _ ↦ ?_
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hterm_tend : Tendsto (fun u : ℝ ↦
        (n.factorial : ℝ) * (u ^ (3 * j) * Real.exp (-(1 / 2 : ℝ) * u))) atTop (𝓝 0) := by
      have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (3 * j)).comp
        (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
      have h2 := h1.const_mul ((n.factorial : ℝ) * (2 : ℝ) ^ (3 * j))
      rw [mul_zero] at h2
      refine h2.congr fun u ↦ ?_
      dsimp only [Function.comp_apply, id_eq]
      have hpow : (2 : ℝ) ^ (3 * j) * ((1 / 2 : ℝ) * u) ^ (3 * j) = u ^ (3 * j) := by
        rw [← mul_pow]
        have h2u : (2 : ℝ) * ((1 / 2 : ℝ) * u) = u := by ring
        rw [h2u]
      calc (n.factorial : ℝ) * (2 : ℝ) ^ (3 * j) *
            (((1 / 2 : ℝ) * u) ^ (3 * j) * Real.exp (-((1 / 2 : ℝ) * u)))
        _ = (n.factorial : ℝ) * ((2 : ℝ) ^ (3 * j) * ((1 / 2 : ℝ) * u) ^ (3 * j)) *
              Real.exp (-(1 / 2 : ℝ) * u) := by rw [← mul_assoc, ← mul_assoc, neg_mul]
        _ = (n.factorial : ℝ) * (u ^ (3 * j) * Real.exp (-(1 / 2 : ℝ) * u)) := by rw [hpow]; ring
    refine squeeze_zero_norm' ?_ hterm_tend
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    have hu_nn : 0 ≤ u := by linarith
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul, norm_pow, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hu_nn, Complex.norm_exp, ← pow_mul]
    have hre : (-c * (u : ℂ) ^ 3).re = -(1 / 2 : ℝ) * u ^ 3 := by
      have : (u : ℂ) ^ 3 = ((u ^ 3 : ℝ) : ℂ) := by push_cast; ring
      rw [this, neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      simp [c]
    rw [hre]
    have hexp_le : Real.exp (-(1 / 2 : ℝ) * u ^ 3) ≤ Real.exp (-(1 / 2 : ℝ) * u) := by
      refine Real.exp_le_exp.mpr ?_
      nlinarith [sq_nonneg u]
    have hconst_le : ‖(n.factorial : ℂ) / ((j.factorial : ℂ) * c ^ (n + 1 - j))‖ ≤
        (n.factorial : ℝ) := by
      rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
      have hc_norm : ‖c‖ = 1 := by
        have hcsq : ‖c‖ ^ 2 = 1 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [c]
          have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          nlinarith
        have hprod : (‖c‖ - 1) * (‖c‖ + 1) = 0 := by linarith
        nlinarith [norm_nonneg c]
      rw [hc_norm, one_pow, mul_one]
      exact div_le_self (Nat.cast_nonneg _) (Nat.one_le_cast.mpr (Nat.factorial_pos j))
    calc ‖(n.factorial : ℂ) / ((j.factorial : ℂ) * c ^ (n + 1 - j))‖ *
          u ^ (3 * j) * Real.exp (-(1 / 2 : ℝ) * u ^ 3)
      _ ≤ (n.factorial : ℝ) * u ^ (3 * j) * Real.exp (-(1 / 2 : ℝ) * u) := by
          gcongr
      _ = (n.factorial : ℝ) * (u ^ (3 * j) * Real.exp (-(1 / 2 : ℝ) * u)) := by ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hf_int hF_tend
  have hF0 : F 0 = (((-(1 / 3 : ℝ) * (n.factorial : ℝ) / ((-1 : ℝ) ^ (m + 1))) : ℝ) : ℂ) := by
    simp only [F, Complex.ofReal_zero]
    rw [Finset.sum_range_succ']
    have hzero : ∑ k ∈ Finset.range n,
        ((n.factorial : ℂ) / (((k + 1).factorial : ℂ) * c ^ (n + 1 - (k + 1)))) *
          ((0 : ℂ) ^ 3) ^ (k + 1) * Complex.exp (-c * (0 : ℂ) ^ 3) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp
    rw [hzero, zero_add]
    simp only [Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one,
      zero_pow (by norm_num : 3 ≠ 0), mul_zero, Complex.exp_zero, hn_pow]
    push_cast
    rw [one_mul, ← mul_div_assoc]
  have him_zero : ∫ u in Set.Ioi (0 : ℝ), (f u).im = 0 := by
    have him := congrArg Complex.im hftc
    change Complex.imCLM (∫ u in Set.Ioi (0 : ℝ), f u) = (0 - F 0).im at him
    rw [← ContinuousLinearMap.integral_comp_comm Complex.imCLM hf_int, hF0,
      ← Complex.ofReal_zero, ← Complex.ofReal_sub, Complex.ofReal_im] at him
    simpa [Complex.imCLM_apply] using him
  have hrew : (fun u : ℝ ↦ u ^ (9 * m) * momentCounterexamplePerturb u) =
      Set.indicator (Set.Ioi 0) (fun u : ℝ ↦ (1 / 120000 : ℝ) * (f u).im) := by
    ext u
    by_cases hu : 0 < u
    · rw [Set.indicator_of_mem hu]
      unfold momentCounterexamplePerturb
      rw [ite_eq_left hu]
      have hfu : (f u).im = u ^ (9 * m + 8) * Real.exp (-(1 / 2 : ℝ) * u ^ 3) *
          Real.sin ((Real.sqrt 3 / 2) * u ^ 3) := by
        have hpow_c : (u : ℂ) ^ (9 * m + 8) = ((u ^ (9 * m + 8) : ℝ) : ℂ) := by
          rw [Complex.ofReal_pow]
        have harg : -c * (u : ℂ) ^ 3 =
            ⟨-(1 / 2 : ℝ) * u ^ 3, (Real.sqrt 3 / 2) * u ^ 3⟩ := by
          rw [← Complex.ofReal_pow]
          apply Complex.ext <;> simp [-Complex.ofReal_pow, c]
        simp only [f, hpow_c, harg, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.exp_im, zero_mul, add_zero]
        ring
      rw [hfu, show u ^ (9 * m + 8) = u ^ (9 * m) * u ^ 8 by rw [← pow_add]]
      ring
    · rw [Set.indicator_of_notMem hu]
      unfold momentCounterexamplePerturb
      rw [ite_eq_right hu, mul_zero]
  rw [hrew, integral_indicator measurableSet_Ioi, integral_const_mul, him_zero, mul_zero]

/-- **Counterexample to `lem:method-of-moments` for higher-degree Gaussian polynomials**
(`prelims.tex`, Lemma `lem:method-of-moments`): there exists a probability measure $P_Y$ on
$\mathbb{R}$ whose moments of all orders match those of $Z = G^9$ ($G \sim \mathcal{N}(0, 1)$),
so the constant sequence $X_n \sim P_Y$ has converging moments of all orders to $Z$, yet
$X_n$ does not converge in distribution to $Z$. -/
theorem exists_not_tendstoInDistribution_gaussian_pow_nine :
    ∃ (ΩY : Type) (mY : MeasurableSpace ΩY) (PY : @Measure ΩY mY)
      (ΩZ : Type) (mZ : MeasurableSpace ΩZ) (PZ : @Measure ΩZ mZ)
      (X : ℕ → ΩY → Fin 1 → ℝ) (Z : ΩZ → Fin 1 → ℝ),
      ∃ (hPY : @IsProbabilityMeasure ΩY mY PY) (hPZ : @IsProbabilityMeasure ΩZ mZ PZ),
        (∀ n, @Measurable ΩY (Fin 1 → ℝ) mY _ (X n)) ∧
        @Measurable ΩZ (Fin 1 → ℝ) mZ _ Z ∧
        (∀ (n : ℕ) (q : Fin 1 → ℕ), Integrable (fun ω ↦ ∏ i : Fin 1, X n ω i ^ q i) PY) ∧
        (∀ q : Fin 1 → ℕ, Integrable (fun ω ↦ ∏ i : Fin 1, Z ω i ^ q i) PZ) ∧
        (∀ q : Fin 1 → ℕ,
          Tendsto (fun n ↦ ∫ ω, (∏ i : Fin 1, X n ω i ^ q i) ∂PY) atTop
            (𝓝 (∫ ω, (∏ i : Fin 1, Z ω i ^ q i) ∂PZ))) ∧
        (∃ (m : ℝ) (v : ℝ≥0) (p : ℝ[X]),
          Measure.map (fun ω ↦ Z ω 0) PZ = (gaussianReal m v).map (fun x ↦ p.eval x)) ∧
        ¬ @TendstoInDistribution ℕ (Fin 1 → ℝ) ΩZ (fun _ ↦ ΩY) (fun _ ↦ mY) mZ _ _ _ X atTop Z
            (fun _ ↦ PY) (fun _ ↦ hPY) PZ hPZ := by
  let dens : ℝ → ℝ := fun u ↦ gaussianPDFReal 0 1 u + momentCounterexamplePerturb u
  have hdens_nn : ∀ u : ℝ, 0 ≤ dens u := fun u ↦ by
    have hle := neg_le_of_abs_le (abs_momentCounterexamplePerturb_le u)
    linarith [gaussianPDFReal_nonneg 0 1 u]
  have hdens_meas : Measurable dens :=
    (measurable_gaussianPDFReal 0 1).add measurable_momentCounterexamplePerturb
  have hpert_int : Integrable momentCounterexamplePerturb volume :=
    ((integrable_gaussianPDFReal 0 1).const_mul (1 / 2 : ℝ)).mono'
      measurable_momentCounterexamplePerturb.aestronglyMeasurable
      (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs]; exact abs_momentCounterexamplePerturb_le u)
  have hdens_int : Integrable dens volume :=
    (integrable_gaussianPDFReal 0 1).add hpert_int
  have hdens_one : ∫ u : ℝ, dens u = 1 := by
    rw [integral_add (integrable_gaussianPDFReal 0 1) hpert_int,
      integral_gaussianPDFReal_eq_one 0 one_ne_zero]
    have h0 := integral_pow_nine_mul_perturb 0
    simp only [mul_zero, pow_zero, one_mul] at h0
    linarith
  let densNN : ℝ → ℝ≥0 := fun u ↦ ⟨dens u, hdens_nn u⟩
  have hdensNN_meas : Measurable densNN := hdens_meas.subtype_mk
  let φNN : ℝ → ℝ≥0 := fun u ↦ ⟨gaussianPDFReal 0 1 u, gaussianPDFReal_nonneg 0 1 u⟩
  have hφNN_meas : Measurable φNN := (measurable_gaussianPDFReal 0 1).subtype_mk
  let μU : Measure ℝ := volume.withDensity (fun u ↦ (densNN u : ℝ≥0∞))
  have hμU_prob : IsProbabilityMeasure μU := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hcoe : (fun u : ℝ ↦ (densNN u : ℝ≥0∞)) = fun u : ℝ ↦ ENNReal.ofReal (dens u) := by
      ext u; exact (ENNReal.ofReal_coe_nnreal).symm
    rw [hcoe, ← ofReal_integral_eq_lintegral_ofReal hdens_int (ae_of_all _ hdens_nn), hdens_one,
      ENNReal.ofReal_one]
  have hgauss_eq : gaussianReal 0 1 = volume.withDensity (fun u ↦ (φNN u : ℝ≥0∞)) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
    refine withDensity_congr_ae (ae_of_all _ fun u ↦ ?_)
    rw [← ENNReal.ofReal_toReal (gaussianPDF_lt_top (μ := 0) (v := 1) (x := u)).ne,
      toReal_gaussianPDF]
    dsimp only
    exact ENNReal.ofReal_coe_nnreal (p := φNN u)
  let μY : Measure ℝ := μU.map (fun u : ℝ ↦ u ^ 9)
  let μZ : Measure ℝ := (gaussianReal 0 1).map (fun u : ℝ ↦ u ^ 9)
  have hμY_prob : IsProbabilityMeasure μY :=
    ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ,
      hμU_prob.measure_univ]⟩
  have hμZ_prob : IsProbabilityMeasure μZ :=
    ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hpow9_int_gauss : ∀ m : ℕ, Integrable (fun u : ℝ ↦ (u ^ 9) ^ m) (gaussianReal 0 1) := by
    intro m
    have hint : Integrable (fun u : ℝ ↦ u ^ (9 * m)) (gaussianReal 0 1) :=
      TauCeti.integrable_pow_of_exp_moment
        ⟨1, zero_lt_one, integrable_exp_mul_abs
          (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 1)
          (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-1))⟩ (9 * m)
    refine hint.congr (ae_of_all _ fun u ↦ ?_)
    exact pow_mul u 9 m
  have hpow9_int_vol : ∀ m : ℕ,
      Integrable (fun u : ℝ ↦ gaussianPDFReal 0 1 u • (u ^ 9) ^ m) volume := fun m ↦
    (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero).mp
      (hpow9_int_gauss m)
  have hpow9_int_μU : ∀ m : ℕ, Integrable (fun u : ℝ ↦ (u ^ 9) ^ m) μU := by
    intro m
    rw [integrable_withDensity_iff_integrable_smul hdensNN_meas]
    refine ((hpow9_int_vol m).norm.const_mul (3 / 2 : ℝ)).mono'
      (by fun_prop) (ae_of_all _ fun u ↦ ?_)
    change |dens u * (u ^ 9) ^ m| ≤ (3 / 2 : ℝ) * |gaussianPDFReal 0 1 u * (u ^ 9) ^ m|
    rw [abs_mul, abs_mul, abs_of_nonneg (hdens_nn u), abs_of_nonneg (gaussianPDFReal_nonneg 0 1 u)]
    have hdens_le : dens u ≤ (3 / 2 : ℝ) * gaussianPDFReal 0 1 u := by
      have hle := (abs_le.mp (abs_momentCounterexamplePerturb_le u)).2
      linarith
    calc dens u * |(u ^ 9) ^ m|
      _ ≤ ((3 / 2 : ℝ) * gaussianPDFReal 0 1 u) * |(u ^ 9) ^ m| :=
          mul_le_mul_of_nonneg_right hdens_le (abs_nonneg _)
      _ = (3 / 2 : ℝ) * (gaussianPDFReal 0 1 u * |(u ^ 9) ^ m|) := by ring
  have hpow9_int_pert : ∀ m : ℕ,
      Integrable (fun u : ℝ ↦ u ^ (9 * m) * momentCounterexamplePerturb u) volume := by
    intro m
    refine ((hpow9_int_vol m).norm.const_mul (1 / 2 : ℝ)).mono'
      (by fun_prop) (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_eq_abs, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (gaussianPDFReal_nonneg 0 1 u), pow_mul]
    calc |(u ^ 9) ^ m| * |momentCounterexamplePerturb u|
      _ ≤ |(u ^ 9) ^ m| * ((1 / 2 : ℝ) * gaussianPDFReal 0 1 u) :=
          mul_le_mul_of_nonneg_left (abs_momentCounterexamplePerturb_le u) (abs_nonneg _)
      _ = (1 / 2 : ℝ) * (gaussianPDFReal 0 1 u * |(u ^ 9) ^ m|) := by ring
  have hmom_eq : ∀ m : ℕ, ∫ y : ℝ, y ^ m ∂μY = ∫ y : ℝ, y ^ m ∂μZ := by
    intro m
    rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop),
      integral_withDensity_eq_integral_smul hdensNN_meas,
      hgauss_eq, integral_withDensity_eq_integral_smul hφNN_meas]
    have hsplit : (fun u : ℝ ↦ densNN u • (u ^ 9) ^ m) =
        fun u : ℝ ↦ gaussianPDFReal 0 1 u • (u ^ 9) ^ m +
          u ^ (9 * m) * momentCounterexamplePerturb u := by
      ext u
      change dens u * (u ^ 9) ^ m = gaussianPDFReal 0 1 u * (u ^ 9) ^ m +
        u ^ (9 * m) * momentCounterexamplePerturb u
      simp only [dens, ← pow_mul]
      ring
    have hφ_eq : (fun u : ℝ ↦ φNN u • (u ^ 9) ^ m) =
        fun u : ℝ ↦ gaussianPDFReal 0 1 u • (u ^ 9) ^ m := rfl
    rw [hsplit, hφ_eq, integral_add (hpow9_int_vol m) (hpow9_int_pert m),
      integral_pow_nine_mul_perturb m, add_zero]
  let g : ℝ →ᵇ ℝ :=
    { toFun := fun x ↦ max 0 (x * (1 - x))
      continuous_toFun := by fun_prop
      map_bounded' := by
        refine ⟨2, fun x y ↦ ?_⟩
        have hb : ∀ z : ℝ, 0 ≤ max 0 (z * (1 - z)) ∧ max 0 (z * (1 - z)) ≤ 1 := by
          intro z
          refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
          rcases le_total z 0 with hz0 | hz0
          · nlinarith
          · rcases le_total z 1 with hz1 | hz1
            · nlinarith
            · nlinarith
        rw [Real.dist_eq, abs_le]
        constructor <;> linarith [(hb x).1, (hb x).2, (hb y).1, (hb y).2] }
  have hg_diff : ∫ y : ℝ, g y ∂μY ≠ ∫ y : ℝ, g y ∂μZ := by
    have hg_le1 : ∀ z : ℝ, |g z| ≤ 1 := by
      intro z
      change |max 0 (z * (1 - z))| ≤ 1
      have hb : 0 ≤ max 0 (z * (1 - z)) ∧ max 0 (z * (1 - z)) ≤ 1 := by
        refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
        rcases le_total z 0 with hz0 | hz0
        · nlinarith
        · rcases le_total z 1 with hz1 | hz1
          · nlinarith
          · nlinarith
      exact abs_le.mpr ⟨by linarith [hb.1], hb.2⟩
    have hg_int_gauss : Integrable (fun u : ℝ ↦ g (u ^ 9)) (gaussianReal 0 1) :=
      (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs]; exact hg_le1 (u ^ 9))
    rw [integral_map (by fun_prop) g.continuous.aestronglyMeasurable,
      integral_map (by fun_prop) g.continuous.aestronglyMeasurable,
      integral_withDensity_eq_integral_smul hdensNN_meas,
      hgauss_eq, integral_withDensity_eq_integral_smul hφNN_meas]
    have hg_int_vol : Integrable (fun u : ℝ ↦ gaussianPDFReal 0 1 u • g (u ^ 9)) volume :=
      (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
        one_ne_zero).mp hg_int_gauss
    have hg_int_pert :
        Integrable (fun u : ℝ ↦ momentCounterexamplePerturb u * g (u ^ 9)) volume := by
      refine (hg_int_vol.norm.const_mul (1 / 2 : ℝ)).mono'
        (by fun_prop) (ae_of_all _ fun u ↦ ?_)
      rw [Real.norm_eq_abs, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (gaussianPDFReal_nonneg 0 1 u)]
      exact (mul_le_mul_of_nonneg_right (abs_momentCounterexamplePerturb_le u)
        (abs_nonneg _)).trans_eq (by ring)
    have hsplit : (fun u : ℝ ↦ densNN u • g (u ^ 9)) =
        fun u : ℝ ↦ gaussianPDFReal 0 1 u • g (u ^ 9) +
          momentCounterexamplePerturb u * g (u ^ 9) := by
      ext u
      change dens u * g (u ^ 9) = gaussianPDFReal 0 1 u * g (u ^ 9) +
        momentCounterexamplePerturb u * g (u ^ 9)
      simp [dens, add_mul]
    have hφ_eq : (fun u : ℝ ↦ φNN u • g (u ^ 9)) =
        fun u : ℝ ↦ gaussianPDFReal 0 1 u • g (u ^ 9) := rfl
    rw [hsplit, hφ_eq, integral_add hg_int_vol hg_int_pert]
    have hpos_int : 0 < ∫ u : ℝ, momentCounterexamplePerturb u * g (u ^ 9) := by
      have hnn : ∀ u : ℝ, 0 ≤ momentCounterexamplePerturb u * g (u ^ 9) := by
        intro u
        rcases le_or_gt u 0 with hu0 | hu0
        · unfold momentCounterexamplePerturb
          rw [ite_eq_right (not_lt.mpr hu0), zero_mul]
        · rcases lt_or_ge u 1 with hu1 | hu1
          · exact mul_nonneg (momentCounterexamplePerturb_pos_of_mem_Ioo ⟨hu0, hu1⟩).le
              (le_max_left _ _)
          · have hu9 : 1 ≤ u ^ 9 := one_le_pow₀ hu1
            have hg0 : g (u ^ 9) = 0 := by
              change max 0 (u ^ 9 * (1 - u ^ 9)) = 0
              exact max_eq_left (by nlinarith)
            rw [hg0, mul_zero]
      rw [integral_pos_iff_support_of_nonneg hnn hg_int_pert]
      have hsub : Set.Ioo (0 : ℝ) 1 ⊆
          Function.support (fun u : ℝ ↦ momentCounterexamplePerturb u * g (u ^ 9)) := by
        intro u hu
        rw [Function.mem_support]
        have hp := momentCounterexamplePerturb_pos_of_mem_Ioo hu
        have hu9_pos : 0 < u ^ 9 := pow_pos hu.1 9
        have hu9_lt : u ^ 9 < 1 := pow_lt_one₀ hu.1.le hu.2 (by norm_num)
        have hgp : 0 < g (u ^ 9) := by
          change 0 < max 0 (u ^ 9 * (1 - u ^ 9))
          exact lt_max_of_lt_right (mul_pos hu9_pos (sub_pos.mpr hu9_lt))
        exact (mul_pos hp hgp).ne'
      exact (by simp : (0 : ℝ≥0∞) < volume (Set.Ioo (0 : ℝ) 1)).trans_le (measure_mono hsub)
    linarith
  refine ⟨ℝ, inferInstance, μY, ℝ, inferInstance, μZ,
    (fun _ y _ ↦ y), (fun z _ ↦ z), hμY_prob, hμZ_prob,
    (fun _ ↦ by fun_prop), (by fun_prop), ?_, ?_, ?_, ?_, ?_⟩
  · intro _ q
    have hrew : (fun y : ℝ ↦ ∏ i : Fin 1, y ^ q i) = fun y : ℝ ↦ y ^ (q 0) := by
      ext y; simp
    rw [hrew]
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).mpr (hpow9_int_μU (q 0))
  · intro q
    have hrew : (fun z : ℝ ↦ ∏ i : Fin 1, z ^ q i) = fun z : ℝ ↦ z ^ (q 0) := by
      ext z; simp
    rw [hrew]
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).mpr (hpow9_int_gauss (q 0))
  · intro q
    have hrew : ∀ y : ℝ, (∏ i : Fin 1, y ^ q i) = y ^ (q 0) := fun y ↦ by simp
    simp_rw [hrew, hmom_eq (q 0)]
    exact tendsto_const_nhds
  · refine ⟨0, 1, Polynomial.X ^ 9, ?_⟩
    have hid : (fun z : ℝ ↦ z) = id := rfl
    simp [μZ, hid]
  · intro htend
    let G : (Fin 1 → ℝ) →ᵇ ℝ :=
      { toFun := fun x ↦ g (x 0)
        continuous_toFun := g.continuous.comp (continuous_apply 0)
        map_bounded' := by
          obtain ⟨C, hC⟩ := g.map_bounded'
          exact ⟨C, fun x y ↦ hC (x 0) (y 0)⟩ }
    have hlim := ((tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      (fun _ ↦ by fun_prop) (by fun_prop)).mp htend) G
    have hconst : (fun _ : ℕ ↦ ∫ y : ℝ, G (fun _ ↦ y) ∂μY) = fun _ : ℕ ↦ ∫ y : ℝ, g y ∂μY := by
      ext n; rfl
    have hlim_z : ∫ z : ℝ, G (fun _ ↦ z) ∂μZ = ∫ z : ℝ, g z ∂μZ := rfl
    rw [hconst, hlim_z] at hlim
    exact hg_diff (tendsto_nhds_unique hlim tendsto_const_nhds).symm

end MethodOfMoments

end Papers.arxiv_2404_07881
