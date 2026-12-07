module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayar Karmakar, Moumanti Podder, Souvik
   Roy, Soumyarup Sadhukhan, "Percolation games on rooted, edge-weighted random trees",
   arXiv:2406.00831, https://arxiv.org/abs/2406.00831v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00831.DrawZeroDichotomy
public import Papers.arxiv_2406_00831.FixedPointThm1

import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv

/-!
# Probability Box Bounds and Lipschitz Constants for $\kappa = 3$

This module establishes differentiability and convexity of `TauCeti.Probability.pgf id χ` on
$[0, 1]$ under finite mean, defines the computable lower/upper bounds $A_{i,j} \le \ell_{i,j}$ and
$1 - w_{i,j} \le B_{i,j}$ (`kappa3A11`–`kappa3B22`), auxiliary maps `kappa3f1`, `kappa3f2`,
and the contraction coefficients `kappa3E` (Eq. (4.8)) from Theorem 4.5
of `arXiv:2406.00831v2`.

## Main declarations

- `Papers.arxiv_2406_00831.differentiableOn_pgf_Icc_of_integrable`,
  `Papers.arxiv_2406_00831.convexOn_pgf_Icc`,
  `Papers.arxiv_2406_00831.monotoneOn_derivWithin_pgf_Icc`,
  `Papers.arxiv_2406_00831.derivWithin_pgf_Icc_nonneg`,
  `Papers.arxiv_2406_00831.abs_pgf_sub_le_of_derivWithin`,
  `Papers.arxiv_2406_00831.pgfDerivENNReal`,
  `Papers.arxiv_2406_00831.ennreal_abs_pgf_sub_le`
- `Papers.arxiv_2406_00831.kappa3A11`, `Papers.arxiv_2406_00831.kappa3A12`,
  `Papers.arxiv_2406_00831.kappa3A21`, `Papers.arxiv_2406_00831.kappa3A22`,
  `Papers.arxiv_2406_00831.kappa3B11`, `Papers.arxiv_2406_00831.kappa3B12`,
  `Papers.arxiv_2406_00831.kappa3B21`, `Papers.arxiv_2406_00831.kappa3B22`,
  `Papers.arxiv_2406_00831.kappa3f1`, `Papers.arxiv_2406_00831.kappa3f2`,
  `Papers.arxiv_2406_00831.kappa3E`, `Papers.arxiv_2406_00831.kappa3EENNReal`
- `Papers.arxiv_2406_00831.kappa3_bounds`, `Papers.arxiv_2406_00831.kappa3A_B_mem_Icc`

## Source correspondence

- `arXiv:2406.00831v2` §4 (Theorem 4.5, Eq. (4.8)):
  `kappa3A11`–`kappa3E`.
- `arXiv:2406.00831v2` §6.7.1 (§6.7.1, lines 1530–1557):
  `kappa3_bounds`.

## Formalization Notes

None in the box bounds `$A_{i,j} \le \ell_{i,j}$` and `$1 - w_{i,j} \le B_{i,j}$` formalized here.
-/

public section

noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology

namespace Papers.arxiv_2406_00831

/-! ### 1. Differentiability, convexity, and derivative bounds for `pgf id χ` on `[0, 1]` -/

section PGFCalculus

/-- If a finite measure `χ` on `ℕ` has finite mean (`Integrable (fun k : ℕ ↦ (k : ℝ)) χ`),
then `pgf id χ` is differentiable on `[0, 1]`. -/
theorem differentiableOn_pgf_Icc_of_integrable (χ : Measure ℕ) [IsFiniteMeasure χ]
    (hint : Integrable (fun k : ℕ ↦ (k : ℝ)) χ) :
    DifferentiableOn ℝ (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1) := by
  have han := TauCeti.Probability.analyticOnNhd_pgf χ
  intro x hx
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · have hcont : ContinuousWithinAt (TauCeti.Probability.pgf id χ) (Ioo (-1 : ℝ) 1) 1 :=
      (continuousOn_pgf_Icc χ 1 (by simp)).mono Ioo_subset_Icc_self
    have hlim : Tendsto (fun z : ℝ ↦ deriv (TauCeti.Probability.pgf id χ) z) (𝓝[<] 1)
        (𝓝 (∫ k : ℕ, (k : ℝ) ∂χ)) := by
      have h1 :=
        TauCeti.Probability.tendsto_iteratedDeriv_pgf_nhdsLT_one_of_integrable_pow_natCast
          (ν := χ) (n := 1) (by simpa using hint)
      simpa [iteratedDeriv_one, Nat.descFactorial_one] using h1
    have hleft : HasDerivWithinAt (TauCeti.Probability.pgf id χ)
        (∫ k : ℕ, (k : ℝ) ∂χ) (Iic 1) 1 :=
      hasDerivWithinAt_Iic_of_tendsto_deriv han.differentiableOn hcont
        (Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)) hlim
    exact (hleft.mono Icc_subset_Iic_self).differentiableWithinAt
  · have hxoo : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx1⟩
    exact (han x hxoo).differentiableAt.differentiableWithinAt

/-- For any finite measure `χ` on `ℕ`, `pgf id χ` is convex on `[0, 1]`. -/
theorem convexOn_pgf_Icc (χ : Measure ℕ) [IsFiniteMeasure χ] :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (TauCeti.Probability.pgf id χ) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a * x + b * y ∈ Icc (0 : ℝ) 1 := (convex_Icc (0 : ℝ) 1) hx hy ha hb hab
  have hint_c := TauCeti.Probability.integrable_pow_of_abs_le_one (μ := χ) aemeasurable_id
    (abs_le.mpr ⟨by linarith [hxy.1], hxy.2⟩)
  have hint_x := TauCeti.Probability.integrable_pow_of_abs_le_one (μ := χ) aemeasurable_id
    (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩)
  have hint_y := TauCeti.Probability.integrable_pow_of_abs_le_one (μ := χ) aemeasurable_id
    (abs_le.mpr ⟨by linarith [hy.1], hy.2⟩)
  simp only [id_eq] at hint_c hint_x hint_y
  rw [TauCeti.Probability.pgf_def, TauCeti.Probability.pgf_def, TauCeti.Probability.pgf_def]
  simp only [id_eq]
  calc
    ∫ k : ℕ, (a * x + b * y) ^ k ∂χ
      ≤ ∫ k : ℕ, (a * x ^ k + b * y ^ k) ∂χ := by
        refine integral_mono hint_c ((hint_x.const_mul a).add (hint_y.const_mul b)) fun k ↦ ?_
        exact (convexOn_pow k).2 hx.1 hy.1 ha hb hab
    _ = a * (∫ k : ℕ, x ^ k ∂χ) + b * (∫ k : ℕ, y ^ k ∂χ) := by
        rw [integral_add (hint_x.const_mul a) (hint_y.const_mul b),
          integral_const_mul, integral_const_mul]
    _ = a • (∫ k : ℕ, x ^ k ∂χ) + b • (∫ k : ℕ, y ^ k ∂χ) := by
        simp [smul_eq_mul]

/-- When `pgf id χ` is differentiable on `[0, 1]`, `derivWithin (pgf id χ) (Icc 0 1)` is
monotone on `[0, 1]`. -/
theorem monotoneOn_derivWithin_pgf_Icc (χ : Measure ℕ) [IsFiniteMeasure χ]
    (hG : DifferentiableOn ℝ (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)) :
    MonotoneOn (derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
  (convexOn_pgf_Icc χ).monotoneOn_derivWithin hG

/-- When `pgf id χ` is differentiable on `[0, 1]`, `derivWithin (pgf id χ) (Icc 0 1)` is
nonnegative on `[0, 1]`. -/
theorem derivWithin_pgf_Icc_nonneg (χ : Measure ℕ) [IsFiniteMeasure χ]
    (hG : DifferentiableOn ℝ (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1) x := by
  have h0 : derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1) 0 = χ.real {1} := by
    have hd0 : DifferentiableAt ℝ (TauCeti.Probability.pgf id χ) 0 :=
      (TauCeti.Probability.analyticOnNhd_pgf χ 0 (by simp)).differentiableAt
    rw [hd0.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 (by simp)),
      TauCeti.Probability.deriv_pgf_zero]
  have hmono := monotoneOn_derivWithin_pgf_Icc χ hG (by simp : (0 : ℝ) ∈ Icc 0 1) hx hx.1
  rw [h0] at hmono
  exact le_trans measureReal_nonneg hmono

/-- Mean-value Lipschitz bound on any subinterval `[a, b] ⊆ [0, 1]` using the right-endpoint
derivative `derivWithin (pgf id χ) (Icc 0 1) b`. -/
theorem abs_pgf_sub_le_of_derivWithin (χ : Measure ℕ) [IsFiniteMeasure χ]
    (hG : DifferentiableOn ℝ (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1))
    {a b u v : ℝ} (ha0 : 0 ≤ a) (hb1 : b ≤ 1) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    |TauCeti.Probability.pgf id χ u - TauCeti.Probability.pgf id χ v| ≤
      derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1) b * |u - v| := by
  let G := TauCeti.Probability.pgf id χ
  let G' := derivWithin G (Icc (0 : ℝ) 1)
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha0 hb1
  have hb_mem : b ∈ Icc (0 : ℝ) 1 := hsub (right_mem_Icc.mpr (hu.1.trans hu.2))
  have hderiv : ∀ x ∈ Icc a b, HasDerivWithinAt G (G' x) (Icc a b) x := fun x hx ↦
    ((hG x (hsub hx)).hasDerivWithinAt).mono hsub
  have hbound : ∀ x ∈ Icc a b, ‖G' x‖ ≤ G' b := fun x hx ↦ by
    have hx_mem := hsub hx
    rw [Real.norm_eq_abs, abs_of_nonneg (derivWithin_pgf_Icc_nonneg χ hG hx_mem)]
    exact monotoneOn_derivWithin_pgf_Icc χ hG hx_mem hb_mem hx.2
  simpa only [Real.norm_eq_abs] using
    (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hv hu

/-- Extended-real derivative $G'(x) = \sum_{k=0}^\infty k\,\chi(\{k\})\,x^{k-1} \in [0, \infty]$
of `TauCeti.Probability.pgf id χ` for $x \in [0, 1]$, avoiding finite-mean regularity assumptions
or junk-value totalization at $x = 1$. -/
def pgfDerivENNReal (χ : Measure ℕ) (x : ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, (k : ℝ≥0∞) * χ {k} * (ENNReal.ofReal x) ^ (k - 1)

/-- Definitional unfolding of `pgfDerivENNReal`. -/
theorem pgfDerivENNReal_def (χ : Measure ℕ) (x : ℝ) :
    pgfDerivENNReal χ x = ∑' k : ℕ, (k : ℝ≥0∞) * χ {k} * (ENNReal.ofReal x) ^ (k - 1) := by rfl

private lemma deriv_pgf_eq_tsum_Ico (χ : Measure ℕ) [IsProbabilityMeasure χ]
    {y : ℝ} (hy : |y| < 1) :
    deriv (TauCeti.Probability.pgf id χ) y =
      ∑' k : ℕ, (k : ℝ) * χ.real {k} * y ^ (k - 1) := by
  have hy_ball : ‖y‖ₑ < 1 := by
    rw [← ofReal_norm, ENNReal.ofReal_lt_one]
    simpa only [Real.norm_eq_abs] using hy
  rw [← iteratedDeriv_one,
    (TauCeti.Probability.hasFPowerSeriesOnBall_pgf χ).iteratedDeriv_eq_tsum_descFactorial_mul_pow
      hy_ball 1]
  simp_rw [Nat.descFactorial_one]

private lemma summable_deriv_pgf_Ico (χ : Measure ℕ) [IsProbabilityMeasure χ]
    {y : ℝ} (hy : |y| < 1) :
    Summable (fun k : ℕ ↦ (k : ℝ) * χ.real {k} * y ^ (k - 1)) := by
  have h1 : Summable (fun m : ℕ ↦ (m : ℝ) ^ 1 * |y| ^ m) :=
    summable_pow_mul_geometric_of_norm_lt_one 1
      (by simpa only [Real.norm_eq_abs, abs_abs] using hy)
  have h2 : Summable (fun m : ℕ ↦ |y| ^ m) :=
    summable_geometric_of_lt_one (abs_nonneg y) hy
  have hadd : Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * |y| ^ m) := by
    refine (h1.add h2).congr fun m ↦ ?_
    push_cast; ring
  have hmaj : Summable (fun k : ℕ ↦ (k : ℝ) * |y| ^ (k - 1)) :=
    (summable_nat_add_iff 1).mp (by simpa using hadd)
  refine Summable.of_norm_bounded hmaj fun k ↦ ?_
  rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg k),
    Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, norm_pow, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (Nat.cast_nonneg k) measureReal_le_one)
    (pow_nonneg (abs_nonneg y) _)

/-- On `[0, 1)`, `pgfDerivENNReal χ x` equals `ENNReal.ofReal (deriv (pgf id χ) x)`. -/
theorem pgfDerivENNReal_eq_ofReal_deriv (χ : Measure ℕ) [IsProbabilityMeasure χ]
    {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    pgfDerivENNReal χ x = ENNReal.ofReal (deriv (TauCeti.Probability.pgf id χ) x) := by
  have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
  rw [deriv_pgf_eq_tsum_Ico χ hx_abs,
    ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg k) measureReal_nonneg)
        (pow_nonneg hx.1 _))
      (summable_deriv_pgf_Ico χ hx_abs),
    pgfDerivENNReal_def]
  refine tsum_congr fun k ↦ ?_
  rw [ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg k) measureReal_nonneg),
    ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast,
    Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top χ {k}), ENNReal.ofReal_pow hx.1]

private lemma pgfDerivENNReal_one_eq_lintegral (χ : Measure ℕ) :
    pgfDerivENNReal χ 1 = ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂χ := by
  rw [pgfDerivENNReal_def, lintegral_countable' (fun k : ℕ ↦ (k : ℝ≥0∞))]
  refine tsum_congr fun k ↦ ?_
  simp

/-- Finite `pgfDerivENNReal χ 1` implies finite mean `Integrable (fun k : ℕ ↦ (k : ℝ)) χ`. -/
theorem integrable_natCast_of_pgfDerivENNReal_one_lt_top (χ : Measure ℕ)
    (h1 : pgfDerivENNReal χ 1 < ⊤) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) χ := by
  refine ⟨measurable_from_top.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  simp_rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ _),
    ENNReal.ofReal_natCast]
  rwa [← pgfDerivENNReal_one_eq_lintegral]

/-- When `pgf id χ` is differentiable on `[0, 1]`, `pgfDerivENNReal χ x` matches
`ENNReal.ofReal (derivWithin (pgf id χ) (Icc 0 1) x)` for all `x ∈ [0, 1]`. -/
theorem pgfDerivENNReal_eq_ofReal_derivWithin (χ : Measure ℕ) [IsProbabilityMeasure χ]
    (hG : DifferentiableOn ℝ (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    pgfDerivENNReal χ x =
      ENNReal.ofReal (derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1) x) := by
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · have hle_one : pgfDerivENNReal χ 1 ≤
        ENNReal.ofReal (derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1) 1) := by
      rw [pgfDerivENNReal_def, tsum_eq_iSup_sum]
      refine iSup_le fun s ↦ ?_
      have hterm_cont :
          Continuous (fun t : ℝ ↦ ∑ k ∈ s, (k : ℝ) * χ.real {k} * t ^ (k - 1)) := by
        fun_prop
      have hterm_tendsto : Tendsto
          (fun t : ℝ ↦ ∑ k ∈ s, (k : ℝ) * χ.real {k} * t ^ (k - 1)) (𝓝[<] 1)
          (𝓝 (∑ k ∈ s, (k : ℝ) * χ.real {k})) := by
        simpa using (hterm_cont.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      have hbd : ∀ᶠ t : ℝ in 𝓝[<] 1,
          ∑ k ∈ s, (k : ℝ) * χ.real {k} * t ^ (k - 1) ≤
            derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1) 1 := by
        filter_upwards [Ico_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht
        have ht_abs : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩
        have hdt : derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1) t =
            deriv (TauCeti.Probability.pgf id χ) t := by
          have hd : DifferentiableAt ℝ (TauCeti.Probability.pgf id χ) t :=
            (TauCeti.Probability.analyticOnNhd_pgf χ t
              ⟨by linarith [ht.1], ht.2⟩).differentiableAt
          exact hd.hasDerivAt.hasDerivWithinAt.derivWithin
            (uniqueDiffOn_Icc zero_lt_one t ⟨ht.1, ht.2.le⟩)
        have hsum_le : ∑ k ∈ s, (k : ℝ) * χ.real {k} * t ^ (k - 1) ≤
            deriv (TauCeti.Probability.pgf id χ) t := by
          rw [deriv_pgf_eq_tsum_Ico χ ht_abs]
          exact (summable_deriv_pgf_Ico χ ht_abs).sum_le_tsum s fun k _ ↦
            mul_nonneg (mul_nonneg (Nat.cast_nonneg k) measureReal_nonneg) (pow_nonneg ht.1 _)
        exact hsum_le.trans (hdt ▸ monotoneOn_derivWithin_pgf_Icc χ hG ⟨ht.1, ht.2.le⟩
          ⟨zero_le_one, le_rfl⟩ ht.2.le)
      have hreal_le : ∑ k ∈ s, (k : ℝ) * χ.real {k} ≤
          derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1) 1 :=
        le_of_tendsto hterm_tendsto hbd
      calc ∑ k ∈ s, (k : ℝ≥0∞) * χ {k} * (ENNReal.ofReal 1) ^ (k - 1)
          = ∑ k ∈ s, ENNReal.ofReal ((k : ℝ) * χ.real {k}) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp [ENNReal.ofReal_mul (Nat.cast_nonneg k), Measure.real_def,
              ENNReal.ofReal_toReal (measure_ne_top χ {k})]
        _ = ENNReal.ofReal (∑ k ∈ s, (k : ℝ) * χ.real {k}) :=
            (ENNReal.ofReal_sum_of_nonneg fun k _ ↦
              mul_nonneg (Nat.cast_nonneg k) measureReal_nonneg).symm
        _ ≤ ENNReal.ofReal (derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1) 1) :=
            ENNReal.ofReal_le_ofReal hreal_le
    have hlt_top : pgfDerivENNReal χ 1 < ⊤ := lt_of_le_of_lt hle_one ENNReal.ofReal_lt_top
    have hint := integrable_natCast_of_pgfDerivENNReal_one_lt_top χ hlt_top
    have han := TauCeti.Probability.analyticOnNhd_pgf χ
    have hcont : ContinuousWithinAt (TauCeti.Probability.pgf id χ) (Ioo (-1 : ℝ) 1) 1 :=
      (continuousOn_pgf_Icc χ 1 (by simp)).mono Ioo_subset_Icc_self
    have hlim : Tendsto (fun z : ℝ ↦ deriv (TauCeti.Probability.pgf id χ) z) (𝓝[<] 1)
        (𝓝 (∫ k : ℕ, (k : ℝ) ∂χ)) := by
      have h1 :=
        TauCeti.Probability.tendsto_iteratedDeriv_pgf_nhdsLT_one_of_integrable_pow_natCast
          (ν := χ) (n := 1) (by simpa using hint)
      simpa [iteratedDeriv_one, Nat.descFactorial_one] using h1
    have hleft : HasDerivWithinAt (TauCeti.Probability.pgf id χ)
        (∫ k : ℕ, (k : ℝ) ∂χ) (Iic 1) 1 :=
      hasDerivWithinAt_Iic_of_tendsto_deriv han.differentiableOn hcont
        (Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)) hlim
    have hdw : derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1) 1 =
        ∫ k : ℕ, (k : ℝ) ∂χ :=
      (hleft.mono Icc_subset_Iic_self).derivWithin (uniqueDiffOn_Icc zero_lt_one 1 (by simp))
    rw [hdw, pgfDerivENNReal_one_eq_lintegral]
    have hcast : (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂χ) = ∫⁻ k : ℕ, ENNReal.ofReal (k : ℝ) ∂χ := by
      simp [ENNReal.ofReal_natCast]
    rw [hcast, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun k ↦ Nat.cast_nonneg k)]
  · have hd : DifferentiableAt ℝ (TauCeti.Probability.pgf id χ) x :=
      (TauCeti.Probability.analyticOnNhd_pgf χ x ⟨by linarith [hx.1], hx1⟩).differentiableAt
    rw [pgfDerivENNReal_eq_ofReal_deriv χ ⟨hx.1, hx1⟩,
      hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)]

/-- Unconditional extended-real mean-value Lipschitz bound on any subinterval
`[a, b] ⊆ [0, 1]`, requiring no differentiability or finite-mean assumption at `1`. -/
theorem ennreal_abs_pgf_sub_le (χ : Measure ℕ) [IsProbabilityMeasure χ]
    {a b u v : ℝ} (ha0 : 0 ≤ a) (hb1 : b ≤ 1) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    ENNReal.ofReal |TauCeti.Probability.pgf id χ u - TauCeti.Probability.pgf id χ v| ≤
      pgfDerivENNReal χ b * ENNReal.ofReal |u - v| := by
  by_cases hG1 : pgfDerivENNReal χ 1 < ⊤
  · have hG := differentiableOn_pgf_Icc_of_integrable χ
      (integrable_natCast_of_pgfDerivENNReal_one_lt_top χ hG1)
    have hb_mem : b ∈ Icc (0 : ℝ) 1 := ⟨ha0.trans (hu.1.trans hu.2), hb1⟩
    have hbd := abs_pgf_sub_le_of_derivWithin χ hG ha0 hb1 hu hv
    rw [pgfDerivENNReal_eq_ofReal_derivWithin χ hG hb_mem,
      ← ENNReal.ofReal_mul (derivWithin_pgf_Icc_nonneg χ hG hb_mem)]
    exact ENNReal.ofReal_le_ofReal hbd
  · rcases eq_or_lt_of_le hb1 with rfl | hb_lt
    · have htop : pgfDerivENNReal χ 1 = ⊤ := top_le_iff.mp (not_lt.mp hG1)
      rw [htop]
      by_cases huv : u = v
      · simp [huv]
      · have hpos : 0 < ENNReal.ofReal |u - v| :=
          ENNReal.ofReal_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr huv))
        rw [ENNReal.top_mul hpos.ne']
        exact le_top
    · have hb0 : 0 ≤ b := ha0.trans (hu.1.trans hu.2)
      rcases eq_or_lt_of_le hb0 with rfl | hb_pos
      · have hu0 : u = 0 := le_antisymm hu.2 (ha0.trans hu.1)
        have hv0 : v = 0 := le_antisymm hv.2 (ha0.trans hv.1)
        simp [hu0, hv0]
      · let G := TauCeti.Probability.pgf id χ
        have hGb : DifferentiableOn ℝ G (Icc (0 : ℝ) b) := fun x hx ↦
          (TauCeti.Probability.analyticOnNhd_pgf χ x
            ⟨by linarith [hx.1], hx.2.trans_lt hb_lt⟩).differentiableAt.differentiableWithinAt
        have hconv : ConvexOn ℝ (Icc (0 : ℝ) b) G :=
          (convexOn_pgf_Icc χ).subset (Icc_subset_Icc_right hb_lt.le) (convex_Icc 0 b)
        have hmono : MonotoneOn (derivWithin G (Icc (0 : ℝ) b)) (Icc (0 : ℝ) b) :=
          hconv.monotoneOn_derivWithin hGb
        have hdw_eq : ∀ x ∈ Icc (0 : ℝ) b, derivWithin G (Icc (0 : ℝ) b) x = deriv G x :=
          fun x hx ↦
            (TauCeti.Probability.analyticOnNhd_pgf χ x
              ⟨by linarith [hx.1], hx.2.trans_lt hb_lt⟩).differentiableAt.hasDerivAt
                |>.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hb_pos x hx)
        have h0_nn : 0 ≤ deriv G 0 := by
          rw [TauCeti.Probability.deriv_pgf_zero]
          exact measureReal_nonneg
        have hsub : Icc a b ⊆ Icc (0 : ℝ) b := Icc_subset_Icc_left ha0
        have hderiv : ∀ x ∈ Icc a b, HasDerivWithinAt G (deriv G x) (Icc a b) x := fun x hx ↦
          (TauCeti.Probability.analyticOnNhd_pgf χ x
            ⟨by linarith [ha0, hx.1], hx.2.trans_lt hb_lt⟩).differentiableAt.hasDerivAt
              |>.hasDerivWithinAt
        have hbound : ∀ x ∈ Icc a b, ‖deriv G x‖ ≤ deriv G b := fun x hx ↦ by
          have hx_mem := hsub hx
          have hnn : 0 ≤ deriv G x := by
            have h0x := hmono (left_mem_Icc.mpr hb_pos.le) hx_mem hx_mem.1
            rw [hdw_eq 0 (left_mem_Icc.mpr hb_pos.le), hdw_eq x hx_mem] at h0x
            exact h0_nn.trans h0x
          have hxb := hmono hx_mem (right_mem_Icc.mpr hb_pos.le) hx.2
          rw [hdw_eq x hx_mem, hdw_eq b (right_mem_Icc.mpr hb_pos.le)] at hxb
          rwa [Real.norm_eq_abs, abs_of_nonneg hnn]
        have hbd : |G u - G v| ≤ deriv G b * |u - v| := by
          simpa only [Real.norm_eq_abs] using
            (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hv hu
        have hdb_nn : 0 ≤ deriv G b := by
          have h0b := hmono (left_mem_Icc.mpr hb_pos.le) (right_mem_Icc.mpr hb_pos.le) hb_pos.le
          rw [hdw_eq 0 (left_mem_Icc.mpr hb_pos.le), hdw_eq b (right_mem_Icc.mpr hb_pos.le)] at h0b
          exact h0_nn.trans h0b
        rw [pgfDerivENNReal_eq_ofReal_deriv χ ⟨hb0, hb_lt⟩, ← ENNReal.ofReal_mul hdb_nn]
        exact ENNReal.ofReal_le_ofReal hbd

end PGFCalculus

/-! ### 2. Box bounds `A_{i,j}`, `B_{i,j}`, maps `f_1, f_2`, and Lipschitz entries `E_{i,j}` -/

section Kappa3Definitions

/-- Lower bound $A_{1,1} = G(p_{-1})$ for $\ell_{1,1}$ when $\kappa = 3$. -/
def kappa3A11 (χ : Measure ℕ) (pm1 : ℝ) : ℝ :=
  TauCeti.Probability.pgf id χ pm1

/-- Lower bound $A_{1,2} = G(p_{-1})$ for $\ell_{1,2}$ when $\kappa = 3$. -/
def kappa3A12 (χ : Measure ℕ) (pm1 : ℝ) : ℝ :=
  TauCeti.Probability.pgf id χ pm1

/-- Lower bound $A_{2,1} = G[p_{-1}\{1 - G[1 - (1 - p_{-1})G(p_{-1})]\}]$ for $\ell_{2,1}$. -/
def kappa3A21 (χ : Measure ℕ) (pm1 : ℝ) : ℝ :=
  let G := TauCeti.Probability.pgf id χ
  G (pm1 * (1 - G (1 - (1 - pm1) * G pm1)))

/-- Lower bound $A_{2,2}$ for $\ell_{2,2}$ (Theorem 4.5). -/
def kappa3A22 (χ : Measure ℕ) (pm1 p1 : ℝ) : ℝ :=
  let G := TauCeti.Probability.pgf id χ
  G (pm1 * (1 - G (1 - G pm1))) + G ((1 - p1) * (1 - G (1 - p1))) -
    G (pm1 * (1 - G (1 - p1) - G (1 - G pm1) + G ((1 - p1) * (1 - G pm1))))

/-- Upper bound $B_{1,1}$ for $1 - w_{1,1}$ (Theorem 4.5). -/
def kappa3B11 (χ : Measure ℕ) (pm1 p1 : ℝ) : ℝ :=
  let G := TauCeti.Probability.pgf id χ
  G (1 - (1 - pm1) * G pm1) - G ((1 - pm1) * (1 - G pm1) + pm1) +
    G ((1 - pm1) * (1 - G pm1) + pm1 - p1 * G (1 - G (1 - p1)) +
      p1 * G (pm1 * (1 - G (1 - p1))))

/-- Upper bound $B_{1,2} = G[1 - p_1 G[(1 - p_1)\{1 - G(1 - p_1)\}]]$ for $1 - w_{1,2}$. -/
def kappa3B12 (χ : Measure ℕ) (p1 : ℝ) : ℝ :=
  let G := TauCeti.Probability.pgf id χ
  G (1 - p1 * G ((1 - p1) * (1 - G (1 - p1))))

/-- Upper bound $B_{2,1} = G(1 - p_1)$ for $1 - w_{2,1}$. -/
def kappa3B21 (χ : Measure ℕ) (p1 : ℝ) : ℝ :=
  TauCeti.Probability.pgf id χ (1 - p1)

/-- Upper bound $B_{2,2} = G(1 - p_1)$ for $1 - w_{2,2}$. -/
def kappa3B22 (χ : Measure ℕ) (p1 : ℝ) : ℝ :=
  TauCeti.Probability.pgf id χ (1 - p1)

/-- First auxiliary function $f_1(x_1, x_2) = G(1 - p_1 x_2 - p_0 x_1)$. -/
def kappa3f1 (χ : Measure ℕ) (p0 p1 x1 x2 : ℝ) : ℝ :=
  TauCeti.Probability.pgf id χ (1 - p1 * x2 - p0 * x1)

/-- Second auxiliary function $f_2(x_1, x_2) = G(p_0 + p_{-1} - p_0 x_2 - p_{-1} x_1)$. -/
def kappa3f2 (χ : Measure ℕ) (pm1 p0 x1 x2 : ℝ) : ℝ :=
  TauCeti.Probability.pgf id χ (p0 + pm1 - p0 * x2 - pm1 * x1)

/-- Contraction matrix entry $E_{i,j}$ (Eq. (4.8)) for $i, j \in \{1, 2\}$, using
`derivWithin (TauCeti.Probability.pgf id χ) (Icc 0 1)` for $G'$ and returning `0` outside
$\{1, 2\}^2$. -/
def kappa3E (χ : Measure ℕ) (pm1 p0 p1 : ℝ) (i j : ℕ) : ℝ :=
  if (i = 1 ∨ i = 2) ∧ (j = 1 ∨ j = 2) then
    let G' := derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
    let a1 := if i = 1 then kappa3A11 χ pm1 else kappa3A21 χ pm1
    let a2 := if i = 1 then kappa3A12 χ pm1 else kappa3A22 χ pm1 p1
    let b11 := kappa3B11 χ pm1 p1
    let b12 := kappa3B12 χ p1
    let b21 := kappa3B21 χ p1
    let b22 := kappa3B22 χ p1
    let pi1 := if i = 1 then p0 else p1
    let pi2 := if i = 1 then pm1 else p0
    let df1 := -(if j = 1 then p0 else p1) * G' (1 - p1 * a2 - p0 * a1)
    let df2 := -(if j = 1 then pm1 else p0) * G' (p0 + pm1 - p0 * a2 - pm1 * a1)
    let f1B2 := kappa3f1 χ p0 p1 b21 b22
    let f1B1 := kappa3f1 χ p0 p1 b11 b12
    let f2B2 := kappa3f2 χ pm1 p0 b21 b22
    let f2B1 := kappa3f2 χ pm1 p0 b11 b12
    |pi1 * df1 * G' (1 - p1 * f1B2 - p0 * f1B1) +
      pi1 * df2 * G' (1 - p1 * f2B2 - p0 * f2B1) +
      pi2 * df1 * G' (p0 + pm1 - p0 * f1B2 - pm1 * f1B1) +
      pi2 * df2 * G' (p0 + pm1 - p0 * f2B2 - pm1 * f2B1)|
  else 0

theorem kappa3A11_def (χ : Measure ℕ) (pm1 : ℝ) :
    kappa3A11 χ pm1 = TauCeti.Probability.pgf id χ pm1 := by rfl

theorem kappa3A12_def (χ : Measure ℕ) (pm1 : ℝ) :
    kappa3A12 χ pm1 = TauCeti.Probability.pgf id χ pm1 := by rfl

theorem kappa3A21_def (χ : Measure ℕ) (pm1 : ℝ) :
    kappa3A21 χ pm1 =
      TauCeti.Probability.pgf id χ
        (pm1 * (1 - TauCeti.Probability.pgf id χ
          (1 - (1 - pm1) * TauCeti.Probability.pgf id χ pm1))) :=
  by exact rfl

theorem kappa3A22_def (χ : Measure ℕ) (pm1 p1 : ℝ) :
    kappa3A22 χ pm1 p1 =
      TauCeti.Probability.pgf id χ (pm1 * (1 - TauCeti.Probability.pgf id χ
          (1 - TauCeti.Probability.pgf id χ pm1))) +
        TauCeti.Probability.pgf id χ ((1 - p1) * (1 - TauCeti.Probability.pgf id χ (1 - p1))) -
        TauCeti.Probability.pgf id χ (pm1 * (1 - TauCeti.Probability.pgf id χ (1 - p1) -
          TauCeti.Probability.pgf id χ (1 - TauCeti.Probability.pgf id χ pm1) +
          TauCeti.Probability.pgf id χ ((1 - p1) * (1 - TauCeti.Probability.pgf id χ pm1)))) :=
  by exact rfl

theorem kappa3B11_def (χ : Measure ℕ) (pm1 p1 : ℝ) :
    kappa3B11 χ pm1 p1 =
      TauCeti.Probability.pgf id χ (1 - (1 - pm1) * TauCeti.Probability.pgf id χ pm1) -
        TauCeti.Probability.pgf id χ ((1 - pm1) * (1 - TauCeti.Probability.pgf id χ pm1) + pm1) +
        TauCeti.Probability.pgf id χ ((1 - pm1) * (1 - TauCeti.Probability.pgf id χ pm1) + pm1 -
          p1 * TauCeti.Probability.pgf id χ (1 - TauCeti.Probability.pgf id χ (1 - p1)) +
          p1 * TauCeti.Probability.pgf id χ (pm1 * (1 - TauCeti.Probability.pgf id χ (1 - p1)))) :=
  by exact rfl

/-- Cancellation of the first two terms in `kappa3B11`. -/
theorem kappa3B11_eq (χ : Measure ℕ) (pm1 p1 : ℝ) :
    kappa3B11 χ pm1 p1 =
      TauCeti.Probability.pgf id χ ((1 - pm1) * (1 - TauCeti.Probability.pgf id χ pm1) + pm1 -
        p1 * TauCeti.Probability.pgf id χ (1 - TauCeti.Probability.pgf id χ (1 - p1)) +
        p1 * TauCeti.Probability.pgf id χ (pm1 * (1 - TauCeti.Probability.pgf id χ (1 - p1)))) := by
  have harg : (1 - pm1) * (1 - TauCeti.Probability.pgf id χ pm1) + pm1 =
      1 - (1 - pm1) * TauCeti.Probability.pgf id χ pm1 := by ring
  rw [kappa3B11_def, harg, sub_self, zero_add]

theorem kappa3B12_def (χ : Measure ℕ) (p1 : ℝ) :
    kappa3B12 χ p1 =
      TauCeti.Probability.pgf id χ (1 - p1 * TauCeti.Probability.pgf id χ
        ((1 - p1) * (1 - TauCeti.Probability.pgf id χ (1 - p1)))) := by rfl

theorem kappa3B21_def (χ : Measure ℕ) (p1 : ℝ) :
    kappa3B21 χ p1 = TauCeti.Probability.pgf id χ (1 - p1) := by rfl

theorem kappa3B22_def (χ : Measure ℕ) (p1 : ℝ) :
    kappa3B22 χ p1 = TauCeti.Probability.pgf id χ (1 - p1) := by rfl

theorem kappa3f1_def (χ : Measure ℕ) (p0 p1 x1 x2 : ℝ) :
    kappa3f1 χ p0 p1 x1 x2 = TauCeti.Probability.pgf id χ (1 - p1 * x2 - p0 * x1) := by rfl

theorem kappa3f2_def (χ : Measure ℕ) (pm1 p0 x1 x2 : ℝ) :
    kappa3f2 χ pm1 p0 x1 x2 = TauCeti.Probability.pgf id χ (p0 + pm1 - p0 * x2 - pm1 * x1) := by rfl

theorem kappa3E_def (χ : Measure ℕ) (pm1 p0 p1 : ℝ) (i j : ℕ) :
    kappa3E χ pm1 p0 p1 i j =
      if (i = 1 ∨ i = 2) ∧ (j = 1 ∨ j = 2) then
        let G' := derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
        let a1 := if i = 1 then kappa3A11 χ pm1 else kappa3A21 χ pm1
        let a2 := if i = 1 then kappa3A12 χ pm1 else kappa3A22 χ pm1 p1
        let b11 := kappa3B11 χ pm1 p1
        let b12 := kappa3B12 χ p1
        let b21 := kappa3B21 χ p1
        let b22 := kappa3B22 χ p1
        let pi1 := if i = 1 then p0 else p1
        let pi2 := if i = 1 then pm1 else p0
        let df1 := -(if j = 1 then p0 else p1) * G' (1 - p1 * a2 - p0 * a1)
        let df2 := -(if j = 1 then pm1 else p0) * G' (p0 + pm1 - p0 * a2 - pm1 * a1)
        let f1B2 := kappa3f1 χ p0 p1 b21 b22
        let f1B1 := kappa3f1 χ p0 p1 b11 b12
        let f2B2 := kappa3f2 χ pm1 p0 b21 b22
        let f2B1 := kappa3f2 χ pm1 p0 b11 b12
        |pi1 * df1 * G' (1 - p1 * f1B2 - p0 * f1B1) +
          pi1 * df2 * G' (1 - p1 * f2B2 - p0 * f2B1) +
          pi2 * df1 * G' (p0 + pm1 - p0 * f1B2 - pm1 * f1B1) +
          pi2 * df2 * G' (p0 + pm1 - p0 * f2B2 - pm1 * f2B1)|
      else 0 := by rfl

/-- Extended-real contraction matrix entry $E_{i,j} \in [0, \infty]$ (Eq. (4.8))
for $i, j \in \{1, 2\}$, using `pgfDerivENNReal` to avoid finite-mean assumptions or junk-value
totalization at `1`. -/
def kappa3EENNReal (χ : Measure ℕ) (pm1 p0 p1 : ℝ) (i j : ℕ) : ℝ≥0∞ :=
  if (i = 1 ∨ i = 2) ∧ (j = 1 ∨ j = 2) then
    let G' := pgfDerivENNReal χ
    let a1 := if i = 1 then kappa3A11 χ pm1 else kappa3A21 χ pm1
    let a2 := if i = 1 then kappa3A12 χ pm1 else kappa3A22 χ pm1 p1
    let b11 := kappa3B11 χ pm1 p1
    let b12 := kappa3B12 χ p1
    let b21 := kappa3B21 χ p1
    let b22 := kappa3B22 χ p1
    let pi1 := ENNReal.ofReal (if i = 1 then p0 else p1)
    let pi2 := ENNReal.ofReal (if i = 1 then pm1 else p0)
    let c1 := ENNReal.ofReal (if j = 1 then p0 else p1)
    let c2 := ENNReal.ofReal (if j = 1 then pm1 else p0)
    let g1A := G' (1 - p1 * a2 - p0 * a1)
    let g2A := G' (p0 + pm1 - p0 * a2 - pm1 * a1)
    let f1B2 := kappa3f1 χ p0 p1 b21 b22
    let f1B1 := kappa3f1 χ p0 p1 b11 b12
    let f2B2 := kappa3f2 χ pm1 p0 b21 b22
    let f2B1 := kappa3f2 χ pm1 p0 b11 b12
    let o11 := G' (1 - p1 * f1B2 - p0 * f1B1)
    let o12 := G' (1 - p1 * f2B2 - p0 * f2B1)
    let o21 := G' (p0 + pm1 - p0 * f1B2 - pm1 * f1B1)
    let o22 := G' (p0 + pm1 - p0 * f2B2 - pm1 * f2B1)
    pi1 * (c1 * g1A) * o11 + pi1 * (c2 * g2A) * o12 +
      pi2 * (c1 * g1A) * o21 + pi2 * (c2 * g2A) * o22
  else 0

/-- Definitional unfolding of `kappa3EENNReal`. -/
theorem kappa3EENNReal_def (χ : Measure ℕ) (pm1 p0 p1 : ℝ) (i j : ℕ) :
    kappa3EENNReal χ pm1 p0 p1 i j =
      if (i = 1 ∨ i = 2) ∧ (j = 1 ∨ j = 2) then
        let G' := pgfDerivENNReal χ
        let a1 := if i = 1 then kappa3A11 χ pm1 else kappa3A21 χ pm1
        let a2 := if i = 1 then kappa3A12 χ pm1 else kappa3A22 χ pm1 p1
        let b11 := kappa3B11 χ pm1 p1
        let b12 := kappa3B12 χ p1
        let b21 := kappa3B21 χ p1
        let b22 := kappa3B22 χ p1
        let pi1 := ENNReal.ofReal (if i = 1 then p0 else p1)
        let pi2 := ENNReal.ofReal (if i = 1 then pm1 else p0)
        let c1 := ENNReal.ofReal (if j = 1 then p0 else p1)
        let c2 := ENNReal.ofReal (if j = 1 then pm1 else p0)
        let g1A := G' (1 - p1 * a2 - p0 * a1)
        let g2A := G' (p0 + pm1 - p0 * a2 - pm1 * a1)
        let f1B2 := kappa3f1 χ p0 p1 b21 b22
        let f1B1 := kappa3f1 χ p0 p1 b11 b12
        let f2B2 := kappa3f2 χ pm1 p0 b21 b22
        let f2B1 := kappa3f2 χ pm1 p0 b11 b12
        let o11 := G' (1 - p1 * f1B2 - p0 * f1B1)
        let o12 := G' (1 - p1 * f2B2 - p0 * f2B1)
        let o21 := G' (p0 + pm1 - p0 * f1B2 - pm1 * f1B1)
        let o22 := G' (p0 + pm1 - p0 * f2B2 - pm1 * f2B1)
        pi1 * (c1 * g1A) * o11 + pi1 * (c2 * g2A) * o12 +
          pi2 * (c1 * g1A) * o21 + pi2 * (c2 * g2A) * o22
      else 0 := by rfl

end Kappa3Definitions

/-! ### 3. Probabilistic box bounds `A_{i,j} ≤ ℓ_{i,j}` and `1 - w_{i,j} ≤ B_{i,j}` -/

section Kappa3Bounds

private def allChildNegOne : Set GameTree :=
  {r | ∀ k < r.1 [], r.2 [k] ∈ ({-1} : Set ℤ) ∧ shiftSubtree [k] r ∈ Set.univ}

private def existsChildPosOne : Set GameTree :=
  {s | ∃ v < s.1 [], s.2 [v] ∈ ({1} : Set ℤ) ∧ shiftSubtree [v] s ∈ Set.univ}

private def existsChildAllNegOne : Set GameTree :=
  {s | ∃ v < s.1 [], s.2 [v] ∈ (Set.univ : Set ℤ) ∧ shiftSubtree [v] s ∈ allChildNegOne}

private def allChildExistsPosOne : Set GameTree :=
  {s | ∀ v < s.1 [], s.2 [v] ∈ (Set.univ : Set ℤ) ∧ shiftSubtree [v] s ∈ existsChildPosOne}

private lemma measurableSet_allChildNegOne : MeasurableSet allChildNegOne := by
  have heq : allChildNegOne =
      {r : GameTree | ∀ k < r.1 [], (r.2 [k], shiftSubtree [k] r) ∈ ({-1} : Set ℤ) ×ˢ Set.univ} :=
    by exact rfl
  exact heq ▸ measurableSet_forall_child ((measurableSet_singleton (-1)).prod MeasurableSet.univ)

private lemma rootWeightInvariant_allChildNegOne : RootWeightInvariant allChildNegOne := by
  have heq : allChildNegOne =
      {r : GameTree | ∀ k < r.1 [], (r.2 [k], shiftSubtree [k] r) ∈ ({-1} : Set ℤ) ×ˢ Set.univ} :=
    by exact rfl
  exact heq ▸ rootWeightInvariant_forall_child

private lemma measurableSet_existsChildPosOne : MeasurableSet existsChildPosOne := by
  have heq : existsChildPosOne =
      {s : GameTree | ∃ v < s.1 [], (s.2 [v], shiftSubtree [v] s) ∈ ({1} : Set ℤ) ×ˢ Set.univ} :=
    by exact rfl
  exact heq ▸ measurableSet_exists_child ((measurableSet_singleton 1).prod MeasurableSet.univ)

private lemma rootWeightInvariant_existsChildPosOne : RootWeightInvariant existsChildPosOne := by
  have heq : existsChildPosOne =
      {s : GameTree | ∃ v < s.1 [], (s.2 [v], shiftSubtree [v] s) ∈ ({1} : Set ℤ) ×ˢ Set.univ} :=
    by exact rfl
  exact heq ▸ rootWeightInvariant_exists_child

private lemma measurableSet_existsChildAllNegOne : MeasurableSet existsChildAllNegOne := by
  have heq : existsChildAllNegOne =
      {s : GameTree | ∃ v < s.1 [],
        (s.2 [v], shiftSubtree [v] s) ∈ Set.univ ×ˢ allChildNegOne} := by rfl
  exact heq ▸ measurableSet_exists_child (MeasurableSet.univ.prod measurableSet_allChildNegOne)

private lemma rootWeightInvariant_existsChildAllNegOne :
    RootWeightInvariant existsChildAllNegOne := by
  have heq : existsChildAllNegOne =
      {s : GameTree | ∃ v < s.1 [],
        (s.2 [v], shiftSubtree [v] s) ∈ Set.univ ×ˢ allChildNegOne} := by rfl
  exact heq ▸ rootWeightInvariant_exists_child

private lemma measurableSet_allChildExistsPosOne : MeasurableSet allChildExistsPosOne := by
  have heq : allChildExistsPosOne =
      {s : GameTree | ∀ v < s.1 [],
        (s.2 [v], shiftSubtree [v] s) ∈ Set.univ ×ˢ existsChildPosOne} := by rfl
  exact heq ▸ measurableSet_forall_child (MeasurableSet.univ.prod measurableSet_existsChildPosOne)

private lemma rootWeightInvariant_allChildExistsPosOne :
    RootWeightInvariant allChildExistsPosOne := by
  have heq : allChildExistsPosOne =
      {s : GameTree | ∀ v < s.1 [],
        (s.2 [v], shiftSubtree [v] s) ∈ Set.univ ×ˢ existsChildPosOne} := by rfl
  exact heq ▸ rootWeightInvariant_forall_child

section WithParams

variable (χ : Measure ℕ) [IsProbabilityMeasure χ] {pm1 p0 p1 : ℝ}
  (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : pm1 + p0 + p1 = 1)

include hpm1 hp0 hp1 hsum

private lemma prob_allChildNegOne :
    (gwEdgeWeightedMeasure χ pm1 p0 p1).real allChildNegOne = TauCeti.Probability.pgf id χ pm1 := by
  have := isProbabilityMeasure_gwEdgeWeightedMeasure χ hpm1 hp0 hp1 hsum
  rw [allChildNegOne, gwEdgeWeightedMeasure_real_forall_child_and χ hpm1 hp0 hp1 hsum
    {-1} MeasurableSet.univ rootWeightInvariant_univ,
    edgeWeightMeasure_real_neg_one hpm1, probReal_univ, mul_one]

private lemma prob_existsChildPosOne :
    (gwEdgeWeightedMeasure χ pm1 p0 p1).real existsChildPosOne =
      1 - TauCeti.Probability.pgf id χ (1 - p1) := by
  have := isProbabilityMeasure_gwEdgeWeightedMeasure χ hpm1 hp0 hp1 hsum
  rw [existsChildPosOne, gwEdgeWeightedMeasure_real_exists_child_and χ hpm1 hp0 hp1 hsum
    {1} MeasurableSet.univ rootWeightInvariant_univ,
    edgeWeightMeasure_real_pos_one hp1, probReal_univ, mul_one]

private lemma prob_existsChildAllNegOne :
    (gwEdgeWeightedMeasure χ pm1 p0 p1).real existsChildAllNegOne =
      1 - TauCeti.Probability.pgf id χ (1 - TauCeti.Probability.pgf id χ pm1) := by
  have := isProbabilityMeasure_edgeWeightMeasure hpm1 hp0 hp1 hsum
  rw [existsChildAllNegOne, gwEdgeWeightedMeasure_real_exists_child_and χ hpm1 hp0 hp1 hsum
    Set.univ measurableSet_allChildNegOne rootWeightInvariant_allChildNegOne,
    probReal_univ, one_mul, prob_allChildNegOne χ hpm1 hp0 hp1 hsum]

private lemma prob_allChildExistsPosOne :
    (gwEdgeWeightedMeasure χ pm1 p0 p1).real allChildExistsPosOne =
      TauCeti.Probability.pgf id χ (1 - TauCeti.Probability.pgf id χ (1 - p1)) := by
  have := isProbabilityMeasure_edgeWeightMeasure hpm1 hp0 hp1 hsum
  rw [allChildExistsPosOne, gwEdgeWeightedMeasure_real_forall_child_and χ hpm1 hp0 hp1 hsum
    Set.univ measurableSet_existsChildPosOne rootWeightInvariant_existsChildPosOne,
    probReal_univ, one_mul, prob_existsChildPosOne χ hpm1 hp0 hp1 hsum]

private lemma kappa3A11_le_lossProb (j : ℕ) (hj0 : 1 ≤ j) (hj3 : j < 3) :
    kappa3A11 χ pm1 ≤ lossProb χ pm1 p0 p1 3 1 j := by
  have hl1 : lossFinProb χ pm1 p0 p1 3 1 1 j = TauCeti.Probability.pgf id χ pm1 := by
    rw [lossFinProb_succ χ hpm1 hp0 hp1 hsum (le_refl 1) (by omega) hj0 hj3,
      winFinProb_zero χ hj0 hj3 (by omega) (by omega),
      winFinProb_zero χ hj0 hj3 (le_refl 1) (by omega),
      winFinProb_of_win_boundary χ hpm1 hp0 hp1 hsum 3 0 (Or.inr rfl)]
    simp
  rw [kappa3A11_def, ← hl1]
  exact lossFinProb_le_lossProb χ hpm1 hp0 hp1 hsum 3 1 1 j

private lemma kappa3B21_ge_one_sub_winProb (j : ℕ) (hj0 : 1 ≤ j) (hj3 : j < 3) :
    1 - winProb χ pm1 p0 p1 3 2 j ≤ kappa3B21 χ p1 := by
  have hw1 : winFinProb χ pm1 p0 p1 3 1 2 j = 1 - TauCeti.Probability.pgf id χ (1 - p1) := by
    rw [winFinProb_succ χ hpm1 hp0 hp1 hsum (by omega) (by omega) hj0 hj3,
      lossFinProb_of_loss_boundary χ hpm1 hp0 hp1 hsum 3 0 (by omega) (Or.inr le_rfl),
      lossFinProb_zero χ hj0 hj3 (by omega) (by omega),
      lossFinProb_zero χ hj0 hj3 (le_refl 1) (by omega)]
    congr 2; ring
  have hle := winFinProb_le_winProb χ hpm1 hp0 hp1 hsum 3 1 2 j
  rw [hw1] at hle
  rw [kappa3B21_def]
  linarith

private lemma kappa3A21_le_lossProb :
    kappa3A21 χ pm1 ≤ lossProb χ pm1 p0 p1 3 2 1 := by
  have hw2_11 : winFinProb χ pm1 p0 p1 3 2 1 1 =
      1 - TauCeti.Probability.pgf id χ (1 - (1 - pm1) * TauCeti.Probability.pgf id χ pm1) := by
    have hl1_12 : lossFinProb χ pm1 p0 p1 3 1 1 2 = TauCeti.Probability.pgf id χ pm1 := by
      rw [lossFinProb_succ χ hpm1 hp0 hp1 hsum (le_refl 1) (by omega) (by omega) (by omega),
        winFinProb_zero χ (by omega) (by omega) (by omega) (by omega),
        winFinProb_zero χ (by omega) (by omega) (le_refl 1) (by omega),
        winFinProb_of_win_boundary χ hpm1 hp0 hp1 hsum 3 0 (Or.inr rfl)]
      simp
    have hl1_11 : lossFinProb χ pm1 p0 p1 3 1 1 1 = TauCeti.Probability.pgf id χ pm1 := by
      rw [lossFinProb_succ χ hpm1 hp0 hp1 hsum (le_refl 1) (by omega) (le_refl 1) (by omega),
        winFinProb_zero χ (le_refl 1) (by omega) (by omega) (by omega),
        winFinProb_zero χ (le_refl 1) (by omega) (le_refl 1) (by omega),
        winFinProb_of_win_boundary χ hpm1 hp0 hp1 hsum 3 0 (Or.inr rfl)]
      simp
    rw [winFinProb_succ χ hpm1 hp0 hp1 hsum (le_refl 1) (by omega) (le_refl 1) (by omega),
      hl1_12, hl1_11, lossFinProb_of_win_boundary χ 3 1 (Or.inr rfl)]
    congr 2
    have hp01 : p1 + p0 = 1 - pm1 := by linarith
    rw [show 1 - p1 * TauCeti.Probability.pgf id χ pm1 -
        p0 * TauCeti.Probability.pgf id χ pm1 - pm1 * 0 =
      1 - (p1 + p0) * TauCeti.Probability.pgf id χ pm1 by ring, hp01]
  have hl3_21 : lossFinProb χ pm1 p0 p1 3 3 2 1 =
      TauCeti.Probability.pgf id χ
        (p0 * winFinProb χ pm1 p0 p1 3 2 1 2 + pm1 * winFinProb χ pm1 p0 p1 3 2 1 1) := by
    rw [lossFinProb_succ χ hpm1 hp0 hp1 hsum (by omega) (by omega) (le_refl 1) (by omega),
      winFinProb_of_loss_boundary χ 3 2 (by omega) (Or.inr le_rfl), mul_zero, zero_add]
  have ha1_mem : pm1 * (1 - TauCeti.Probability.pgf id χ
      (1 - (1 - pm1) * TauCeti.Probability.pgf id χ pm1)) ∈ Icc (0 : ℝ) 1 := by
    have hGpm := mapsTo_pgf_Icc χ ⟨hpm1, by linarith⟩
    have hinner : 1 - (1 - pm1) * TauCeti.Probability.pgf id χ pm1 ∈ Icc (0 : ℝ) 1 :=
      ⟨by nlinarith [hGpm.1, hGpm.2], by nlinarith [hGpm.1, hGpm.2]⟩
    have hG2 := mapsTo_pgf_Icc χ hinner
    exact ⟨by nlinarith [hG2.1, hG2.2], by nlinarith [hG2.1, hG2.2]⟩
  have ha2_mem : p0 * winFinProb χ pm1 p0 p1 3 2 1 2 +
      pm1 * winFinProb χ pm1 p0 p1 3 2 1 1 ∈ Icc (0 : ℝ) 1 := by
    have h0a := winFinProb_nonneg χ pm1 p0 p1 3 2 1 2
    have h1a := winFinProb_le_one χ hpm1 hp0 hp1 hsum 3 2 1 2
    have h0b := winFinProb_nonneg χ pm1 p0 p1 3 2 1 1
    have h1b := winFinProb_le_one χ hpm1 hp0 hp1 hsum 3 2 1 1
    exact ⟨by nlinarith, by nlinarith⟩
  have harg_le : pm1 * (1 - TauCeti.Probability.pgf id χ
      (1 - (1 - pm1) * TauCeti.Probability.pgf id χ pm1)) ≤
      p0 * winFinProb χ pm1 p0 p1 3 2 1 2 + pm1 * winFinProb χ pm1 p0 p1 3 2 1 1 := by
    rw [← hw2_11]
    have h0 := mul_nonneg hp0 (winFinProb_nonneg χ pm1 p0 p1 3 2 1 2)
    linarith
  have hpgf_le := monotoneOn_pgf_Icc χ ha1_mem ha2_mem harg_le
  rw [kappa3A21_def]
  exact hpgf_le.trans (hl3_21 ▸ lossFinProb_le_lossProb χ hpm1 hp0 hp1 hsum 3 3 2 1)

private lemma kappa3B12_ge_one_sub_winProb :
    1 - winProb χ pm1 p0 p1 3 1 2 ≤ kappa3B12 χ p1 := by
  have hw1_22 : winFinProb χ pm1 p0 p1 3 1 2 2 = 1 - TauCeti.Probability.pgf id χ (1 - p1) := by
    rw [winFinProb_succ χ hpm1 hp0 hp1 hsum (by omega) (by omega) (by omega) (by omega),
      lossFinProb_of_loss_boundary χ hpm1 hp0 hp1 hsum 3 0 (by omega) (Or.inr le_rfl),
      lossFinProb_zero χ (by omega) (by omega) (by omega) (by omega),
      lossFinProb_zero χ (by omega) (by omega) (le_refl 1) (by omega)]
    congr 2; ring
  have hw1_21 : winFinProb χ pm1 p0 p1 3 1 2 1 = 1 - TauCeti.Probability.pgf id χ (1 - p1) := by
    rw [winFinProb_succ χ hpm1 hp0 hp1 hsum (by omega) (by omega) (le_refl 1) (by omega),
      lossFinProb_of_loss_boundary χ hpm1 hp0 hp1 hsum 3 0 (by omega) (Or.inr le_rfl),
      lossFinProb_zero χ (le_refl 1) (by omega) (by omega) (by omega),
      lossFinProb_zero χ (le_refl 1) (by omega) (le_refl 1) (by omega)]
    congr 2; ring
  have hl2_22 : lossFinProb χ pm1 p0 p1 3 2 2 2 =
      TauCeti.Probability.pgf id χ ((1 - p1) * (1 - TauCeti.Probability.pgf id χ (1 - p1))) := by
    rw [lossFinProb_succ χ hpm1 hp0 hp1 hsum (by omega) (by omega) (by omega) (by omega),
      winFinProb_of_loss_boundary χ 3 1 (by omega) (Or.inr le_rfl), hw1_22, hw1_21]
    congr 1
    have hp0m : p0 + pm1 = 1 - p1 := by linarith
    rw [show p1 * 0 + p0 * (1 - TauCeti.Probability.pgf id χ (1 - p1)) +
        pm1 * (1 - TauCeti.Probability.pgf id χ (1 - p1)) =
      (p0 + pm1) * (1 - TauCeti.Probability.pgf id χ (1 - p1)) by ring, hp0m]
  have hw3_12 : winFinProb χ pm1 p0 p1 3 3 1 2 =
      1 - TauCeti.Probability.pgf id χ
        (1 - p1 * lossFinProb χ pm1 p0 p1 3 2 2 2 - p0 * lossFinProb χ pm1 p0 p1 3 2 2 1) := by
    rw [winFinProb_succ χ hpm1 hp0 hp1 hsum (le_refl 1) (by omega) (by omega) (by omega),
      lossFinProb_of_win_boundary χ 3 2 (Or.inr rfl), mul_zero, sub_zero]
  have ha1_mem : 1 - p1 * lossFinProb χ pm1 p0 p1 3 2 2 2 -
      p0 * lossFinProb χ pm1 p0 p1 3 2 2 1 ∈ Icc (0 : ℝ) 1 := by
    have h0a := lossFinProb_nonneg χ pm1 p0 p1 3 2 2 2
    have h1a := lossFinProb_le_one χ hpm1 hp0 hp1 hsum 3 2 2 2
    have h0b := lossFinProb_nonneg χ pm1 p0 p1 3 2 2 1
    have h1b := lossFinProb_le_one χ hpm1 hp0 hp1 hsum 3 2 2 1
    exact ⟨by nlinarith, by nlinarith⟩
  have ha2_mem : 1 - p1 * TauCeti.Probability.pgf id χ
      ((1 - p1) * (1 - TauCeti.Probability.pgf id χ (1 - p1))) ∈ Icc (0 : ℝ) 1 := by
    have hGp := mapsTo_pgf_Icc χ (show (1 - p1) ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)
    have hinner : (1 - p1) * (1 - TauCeti.Probability.pgf id χ (1 - p1)) ∈ Icc (0 : ℝ) 1 :=
      ⟨by nlinarith [hGp.1, hGp.2], by nlinarith [hGp.1, hGp.2]⟩
    have hG2 := mapsTo_pgf_Icc χ hinner
    exact ⟨by nlinarith [hG2.1, hG2.2], by nlinarith [hG2.1, hG2.2]⟩
  have harg_le : 1 - p1 * lossFinProb χ pm1 p0 p1 3 2 2 2 -
      p0 * lossFinProb χ pm1 p0 p1 3 2 2 1 ≤
      1 - p1 * TauCeti.Probability.pgf id χ
        ((1 - p1) * (1 - TauCeti.Probability.pgf id χ (1 - p1))) := by
    rw [← hl2_22]
    have h0 := mul_nonneg hp0 (lossFinProb_nonneg χ pm1 p0 p1 3 2 2 1)
    linarith
  have hpgf_le := monotoneOn_pgf_Icc χ ha1_mem ha2_mem harg_le
  have hw_le := winFinProb_le_winProb χ hpm1 hp0 hp1 hsum 3 3 1 2
  rw [hw3_12] at hw_le
  rw [kappa3B12_def]
  linarith

private lemma kappa3A22_eq_prob_and_le :
    kappa3A22 χ pm1 p1 =
      (gwEdgeWeightedMeasure χ pm1 p0 p1).real
        ({t | ∀ u < t.1 [], t.2 [u] ∈ ({-1} : Set ℤ) ∧
            shiftSubtree [u] t ∈ existsChildAllNegOne} ∪
          {t | ∀ u < t.1 [], t.2 [u] ∈ ({-1, 0} : Set ℤ) ∧
            shiftSubtree [u] t ∈ existsChildPosOne}) ∧
    kappa3A22 χ pm1 p1 ≤ lossProb χ pm1 p0 p1 3 2 2 := by
  have := isProbabilityMeasure_gwEdgeWeightedMeasure χ hpm1 hp0 hp1 hsum
  let P := gwEdgeWeightedMeasure χ pm1 p0 p1
  let E₁ : Set GameTree := {t | ∀ u < t.1 [], t.2 [u] ∈ ({-1} : Set ℤ) ∧
    shiftSubtree [u] t ∈ existsChildAllNegOne}
  let E₂ : Set GameTree := {t | ∀ u < t.1 [], t.2 [u] ∈ ({-1, 0} : Set ℤ) ∧
    shiftSubtree [u] t ∈ existsChildPosOne}
  have hmE₁ : MeasurableSet E₁ := by
    have hE : E₁ = {t | ∀ u < t.1 [],
        (t.2 [u], shiftSubtree [u] t) ∈ ({-1} : Set ℤ) ×ˢ existsChildAllNegOne} := by rfl
    exact hE ▸ measurableSet_forall_child
      ((measurableSet_singleton (-1)).prod measurableSet_existsChildAllNegOne)
  have hmE₂ : MeasurableSet E₂ := by
    have hE : E₂ = {t | ∀ u < t.1 [],
        (t.2 [u], shiftSubtree [u] t) ∈ ({-1, 0} : Set ℤ) ×ˢ existsChildPosOne} := by rfl
    exact hE ▸ measurableSet_forall_child
      (((measurableSet_singleton (-1)).union (measurableSet_singleton 0)).prod
        measurableSet_existsChildPosOne)
  have hPE₁ : P.real E₁ =
      TauCeti.Probability.pgf id χ
        (pm1 * (1 - TauCeti.Probability.pgf id χ (1 - TauCeti.Probability.pgf id χ pm1))) := by
    rw [show E₁ = {t | ∀ u < t.1 [], t.2 [u] ∈ ({-1} : Set ℤ) ∧
        shiftSubtree [u] t ∈ existsChildAllNegOne} from rfl,
      gwEdgeWeightedMeasure_real_forall_child_and χ hpm1 hp0 hp1 hsum {-1}
        measurableSet_existsChildAllNegOne rootWeightInvariant_existsChildAllNegOne,
      edgeWeightMeasure_real_neg_one hpm1, prob_existsChildAllNegOne χ hpm1 hp0 hp1 hsum]
  have hPE₂ : P.real E₂ =
      TauCeti.Probability.pgf id χ
        ((1 - p1) * (1 - TauCeti.Probability.pgf id χ (1 - p1))) := by
    rw [show E₂ = {t | ∀ u < t.1 [], t.2 [u] ∈ ({-1, 0} : Set ℤ) ∧
        shiftSubtree [u] t ∈ existsChildPosOne} from rfl,
      gwEdgeWeightedMeasure_real_forall_child_and χ hpm1 hp0 hp1 hsum {-1, 0}
        measurableSet_existsChildPosOne rootWeightInvariant_existsChildPosOne,
      edgeWeightMeasure_real_neg_one_zero hpm1 hp0, show pm1 + p0 = 1 - p1 by linarith [hsum],
      prob_existsChildPosOne χ hpm1 hp0 hp1 hsum]
  have hPC_union_compl : P.real (existsChildAllNegOne ∪ existsChildPosOne)ᶜ =
      TauCeti.Probability.pgf id χ ((1 - p1) * (1 - TauCeti.Probability.pgf id χ pm1)) := by
    have hae : (existsChildAllNegOne ∪ existsChildPosOne)ᶜ =ᵐ[P]
        {s : GameTree | ∀ v < s.1 [], s.2 [v] ∈ ({-1, 0} : Set ℤ) ∧
          shiftSubtree [v] s ∈ allChildNegOneᶜ} := by
      filter_upwards [ae_gwEdgeWeightedMeasure_weights χ hpm1 hp0 hp1 hsum] with s hs
      simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq,
        Set.mem_insert_iff, Set.mem_singleton_iff, existsChildAllNegOne, existsChildPosOne,
        Set.mem_univ, true_and, and_true, not_or, not_exists, not_and]
      refine ⟨fun ⟨h1, h2⟩ v hv ↦ ⟨?_, h1 v hv⟩, fun h ↦ ⟨fun v hv ↦ (h v hv).2,
        fun v hv hv1 ↦ ?_⟩⟩
      · rcases hs [v] with hw | hw | hw
        · exact Or.inl hw
        · exact Or.inr hw
        · exact False.elim (h2 v hv (Set.mem_singleton_iff.mp hw))
      · rcases (h v hv).1 with hneg | h0 <;> linarith
    rw [measureReal_congr hae, gwEdgeWeightedMeasure_real_forall_child_and χ hpm1 hp0 hp1 hsum
        {-1, 0} measurableSet_allChildNegOne.compl rootWeightInvariant_allChildNegOne.compl,
      edgeWeightMeasure_real_neg_one_zero hpm1 hp0, show pm1 + p0 = 1 - p1 by linarith [hsum],
      probReal_compl_eq_one_sub measurableSet_allChildNegOne,
      prob_allChildNegOne χ hpm1 hp0 hp1 hsum]
  have hPC_inter : P.real (existsChildAllNegOne ∩ existsChildPosOne) =
      1 - TauCeti.Probability.pgf id χ (1 - p1) -
        TauCeti.Probability.pgf id χ (1 - TauCeti.Probability.pgf id χ pm1) +
        TauCeti.Probability.pgf id χ ((1 - p1) * (1 - TauCeti.Probability.pgf id χ pm1)) := by
    have hincl := measureReal_union_add_inter (μ := P) (s := existsChildAllNegOne)
      measurableSet_existsChildPosOne
    have hc : P.real (existsChildAllNegOne ∪ existsChildPosOne) =
        1 - TauCeti.Probability.pgf id χ ((1 - p1) * (1 - TauCeti.Probability.pgf id χ pm1)) := by
      rw [← hPC_union_compl, probReal_compl_eq_one_sub
        (measurableSet_existsChildAllNegOne.union measurableSet_existsChildPosOne), sub_sub_cancel]
    rw [prob_existsChildAllNegOne χ hpm1 hp0 hp1 hsum,
      prob_existsChildPosOne χ hpm1 hp0 hp1 hsum, hc] at hincl
    linarith
  have hE_inter : E₁ ∩ E₂ =
      {t | ∀ u < t.1 [], t.2 [u] ∈ ({-1} : Set ℤ) ∧
        shiftSubtree [u] t ∈ (existsChildAllNegOne ∩ existsChildPosOne)} := by
    ext t
    simp only [E₁, E₂, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      Set.mem_insert_iff]
    exact ⟨fun ⟨h1, h2⟩ u hu ↦ ⟨(h1 u hu).1, (h1 u hu).2, (h2 u hu).2⟩,
      fun h ↦ ⟨fun u hu ↦ ⟨(h u hu).1, (h u hu).2.1⟩,
        fun u hu ↦ ⟨Or.inl (h u hu).1, (h u hu).2.2⟩⟩⟩
  have hPE_inter : P.real (E₁ ∩ E₂) =
      TauCeti.Probability.pgf id χ
        (pm1 * (1 - TauCeti.Probability.pgf id χ (1 - p1) -
          TauCeti.Probability.pgf id χ (1 - TauCeti.Probability.pgf id χ pm1) +
          TauCeti.Probability.pgf id χ ((1 - p1) * (1 - TauCeti.Probability.pgf id χ pm1)))) := by
    rw [hE_inter, gwEdgeWeightedMeasure_real_forall_child_and χ hpm1 hp0 hp1 hsum {-1}
        (measurableSet_existsChildAllNegOne.inter measurableSet_existsChildPosOne)
        (rootWeightInvariant_existsChildAllNegOne.inter rootWeightInvariant_existsChildPosOne),
      edgeWeightMeasure_real_neg_one hpm1, hPC_inter]
  have hA22_eq : kappa3A22 χ pm1 p1 = P.real (E₁ ∪ E₂) := by
    have hincl := measureReal_union_add_inter (μ := P) (s := E₁) hmE₂
    rw [hPE₁, hPE₂, hPE_inter] at hincl
    rw [kappa3A22_def]
    linarith
  refine ⟨hA22_eq, ?_⟩
  have hae_sub : (E₁ ∪ E₂ : Set GameTree) ≤ᵐ[P] {t : GameTree | [] ∈ lossFinSet t 3 3 2 2} := by
    filter_upwards [ae_gwEdgeWeightedMeasure_weights χ hpm1 hp0 hp1 hsum] with t hw ht
    rw [mem_lossFinSet_succ_iff (by omega) (by omega) (by omega) (by omega)]
    refine ⟨ProbabilityTheory.nil_mem_ulamHarrisAliveSet t.1, fun u hu ↦ ?_⟩
    rw [List.nil_append]
    have hu_al : [u] ∈ ProbabilityTheory.ulamHarrisAliveSet t.1 :=
      ProbabilityTheory.mem_ulamHarrisAliveSet_snoc_iff.mpr
        ⟨ProbabilityTheory.nil_mem_ulamHarrisAliveSet t.1, hu⟩
    rcases ht with ht1 | ht2
    · obtain ⟨hu_w, v, hv, _, hv_neg⟩ := ht1 u hu
      simp only [shiftSubtree_apply_fst, ProbabilityTheory.ulamHarrisShift_apply] at hv
      simp only [allChildNegOne, shiftSubtree_apply_fst, shiftSubtree_apply_snd,
        ProbabilityTheory.ulamHarrisShift_apply, Set.mem_ofPred_eq] at hv_neg
      have hwu : t.2 [u] = -1 := Set.mem_singleton_iff.mp hu_w
      rw [hwu, capStep_neg_one]
      rw [mem_winFinSet_succ_iff (by omega) (by omega) (by omega) (by omega)]
      refine ⟨hu_al, v, hv, ?_⟩
      have huv_al : [u, v] ∈ ProbabilityTheory.ulamHarrisAliveSet t.1 :=
        ProbabilityTheory.mem_ulamHarrisAliveSet_snoc_iff.mpr ⟨hu_al, hv⟩
      rcases hw [u, v] with hwuv | hwuv | hwuv
      · have hwt : t.2 ([u] ++ [v]) = -1 := hwuv
        rw [hwt, capStep_neg_one]
        rw [mem_lossFinSet_succ_iff (by omega) (by omega) (by omega) (by omega)]
        refine ⟨huv_al, fun k hk ↦ ?_⟩
        have hwk : t.2 ([u] ++ [v] ++ [k]) = -1 :=
          Set.mem_singleton_iff.mp (hv_neg k hk).1
        rw [hwk, capStep_neg_one, show (2 - 1 : ℕ) - 1 = 0 from rfl,
          winFinSet_of_win_boundary t 3 0 (Or.inr rfl)]
        exact ProbabilityTheory.mem_ulamHarrisAliveSet_snoc_iff.mpr ⟨huv_al, hk⟩
      · have hwt : t.2 ([u] ++ [v]) = 0 := hwuv
        rw [hwt, capStep_zero]
        rw [mem_lossFinSet_succ_iff (by omega) (by omega) (by omega) (by omega)]
        refine ⟨huv_al, fun k hk ↦ ?_⟩
        have hwk : t.2 ([u] ++ [v] ++ [k]) = -1 :=
          Set.mem_singleton_iff.mp (hv_neg k hk).1
        rw [hwk, capStep_neg_one, show (2 - 1 : ℕ) - 1 = 0 from rfl,
          winFinSet_of_win_boundary t 3 0 (Or.inr rfl)]
        exact ProbabilityTheory.mem_ulamHarrisAliveSet_snoc_iff.mpr ⟨huv_al, hk⟩
      · have hwt : t.2 ([u] ++ [v]) = 1 := Set.mem_singleton_iff.mp hwuv
        rw [hwt, capStep_one, lossFinSet_of_loss_boundary t 3 1 (by omega) (Or.inr le_rfl)]
        exact huv_al
    · obtain ⟨hu_w, v, hv, hv1, _⟩ := ht2 u hu
      simp only [shiftSubtree_apply_fst, shiftSubtree_apply_snd,
        ProbabilityTheory.ulamHarrisShift_apply] at hv hv1
      have hcap_bd : capStep 2 (t.2 [u]) = 1 ∨ capStep 2 (t.2 [u]) = 2 := by
        rcases hu_w with h1 | h0
        · rw [Set.mem_singleton_iff.mp h1, capStep_neg_one]; exact Or.inl rfl
        · rw [Set.mem_singleton_iff.mp h0, capStep_zero]; exact Or.inr rfl
      have hcap_lt : capStep 2 (t.2 [u]) < 3 := by rcases hcap_bd with h | h <;> omega
      have hcap_ge : 1 ≤ capStep 2 (t.2 [u]) := by rcases hcap_bd with h | h <;> omega
      change [u] ∈ winFinSet t 3 (1 + 1) 2 (capStep 2 (t.2 [u]))
      rw [mem_winFinSet_succ_iff (by omega) (by omega) hcap_ge hcap_lt]
      refine ⟨hu_al, v, hv, ?_⟩
      have hwt : t.2 ([u] ++ [v]) = 1 := Set.mem_singleton_iff.mp hv1
      rw [hwt, capStep_one, lossFinSet_of_loss_boundary t 3 1 (by omega) (Or.inr le_rfl)]
      exact ProbabilityTheory.mem_ulamHarrisAliveSet_snoc_iff.mpr ⟨hu_al, hv⟩
  rw [hA22_eq]
  have hle_fin : P.real (E₁ ∪ E₂) ≤ P.real {t : GameTree | [] ∈ lossFinSet t 3 3 2 2} :=
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr
      (measure_mono_ae hae_sub)
  exact hle_fin.trans
    (lossFinProb_def χ pm1 p0 p1 3 3 2 2 ▸ lossFinProb_le_lossProb χ hpm1 hp0 hp1 hsum 3 3 2 2)

private lemma kappa3B11_eq_prob_and_ge :
    kappa3B11 χ pm1 p1 =
      (gwEdgeWeightedMeasure χ pm1 p0 p1).real
        {t | ∀ u < t.1 [], t.2 [u] = -1 ∨
          (t.2 [u] = 0 ∧ shiftSubtree [u] t ∉ allChildNegOne) ∨
          (t.2 [u] = 1 ∧ shiftSubtree [u] t ∉ allChildNegOne ∧
            shiftSubtree [u] t ∉ allChildExistsPosOne)} ∧
    1 - winProb χ pm1 p0 p1 3 1 1 ≤ kappa3B11 χ pm1 p1 := by
  have := isProbabilityMeasure_gwEdgeWeightedMeasure χ hpm1 hp0 hp1 hsum
  let P := gwEdgeWeightedMeasure χ pm1 p0 p1
  let E_not34 : Set (ℤ × GameTree) :=
    {p | p.1 = -1 ∨ (p.1 = 0 ∧ p.2 ∉ allChildNegOne) ∨
      (p.1 = 1 ∧ p.2 ∉ allChildNegOne ∧ p.2 ∉ allChildExistsPosOne)}
  let S_not34 : Set GameTree := {t | ∀ u < t.1 [], (t.2 [u], shiftSubtree [u] t) ∈ E_not34}
  have hmE : MeasurableSet E_not34 := by
    have h0 : MeasurableSet ({p : ℤ × GameTree | p.1 = -1}) :=
      (measurableSet_singleton (-1)).preimage measurable_fst
    have h1 : MeasurableSet ({p : ℤ × GameTree | p.1 = 0} ∩
        {p : ℤ × GameTree | p.2 ∉ allChildNegOne}) :=
      ((measurableSet_singleton 0).preimage measurable_fst).inter
        (measurableSet_allChildNegOne.compl.preimage measurable_snd)
    have h2 : MeasurableSet ({p : ℤ × GameTree | p.1 = 1} ∩
        ({p : ℤ × GameTree | p.2 ∉ allChildNegOne} ∩
          {p : ℤ × GameTree | p.2 ∉ allChildExistsPosOne})) :=
      ((measurableSet_singleton 1).preimage measurable_fst).inter
        ((measurableSet_allChildNegOne.compl.preimage measurable_snd).inter
          (measurableSet_allChildExistsPosOne.compl.preimage measurable_snd))
    exact h0.union (h1.union h2)
  have hE_inv : ∀ w t, (w, t) ∈ E_not34 ↔ (w, eraseRootWeight t) ∈ E_not34 := fun w t ↦ by
    simp only [E_not34, Set.mem_ofPred_eq]
    exact or_congr Iff.rfl (or_congr (and_congr_right fun _ ↦
      not_congr (rootWeightInvariant_allChildNegOne t))
      (and_congr_right fun _ ↦ and_congr (not_congr (rootWeightInvariant_allChildNegOne t))
        (not_congr (rootWeightInvariant_allChildExistsPosOne t))))
  have hf_neg : {s : GameTree | (-1, s) ∈ E_not34} = Set.univ := by
    ext s; simp [E_not34]
  have hf_zero : {s : GameTree | (0, s) ∈ E_not34} = allChildNegOneᶜ := by
    ext s; simp [E_not34]
  have hf_pos : {s : GameTree | (1, s) ∈ E_not34} =
      allChildNegOneᶜ ∩ allChildExistsPosOneᶜ := by
    ext s; simp [E_not34]
  have hP_inter : P.real (allChildNegOne ∩ allChildExistsPosOne) =
      TauCeti.Probability.pgf id χ (pm1 * (1 - TauCeti.Probability.pgf id χ (1 - p1))) := by
    have heq : allChildNegOne ∩ allChildExistsPosOne =
        {s | ∀ v < s.1 [], s.2 [v] ∈ ({-1} : Set ℤ) ∧
          shiftSubtree [v] s ∈ existsChildPosOne} := by
      ext s
      simp only [allChildNegOne, allChildExistsPosOne, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_univ, Set.mem_singleton_iff]
      exact ⟨fun ⟨h1, h2⟩ v hv ↦ ⟨(h1 v hv).1, (h2 v hv).2⟩,
        fun h ↦ ⟨fun v hv ↦ ⟨(h v hv).1, trivial⟩, fun v hv ↦ ⟨trivial, (h v hv).2⟩⟩⟩
    rw [heq, gwEdgeWeightedMeasure_real_forall_child_and χ hpm1 hp0 hp1 hsum {-1}
        measurableSet_existsChildPosOne rootWeightInvariant_existsChildPosOne,
      edgeWeightMeasure_real_neg_one hpm1, prob_existsChildPosOne χ hpm1 hp0 hp1 hsum]
  have hP_compl_inter : P.real (allChildNegOneᶜ ∩ allChildExistsPosOneᶜ) =
      1 - TauCeti.Probability.pgf id χ pm1 -
        TauCeti.Probability.pgf id χ (1 - TauCeti.Probability.pgf id χ (1 - p1)) +
        TauCeti.Probability.pgf id χ (pm1 * (1 - TauCeti.Probability.pgf id χ (1 - p1))) := by
    have hincl := measureReal_union_add_inter (μ := P) (s := allChildNegOne)
      measurableSet_allChildExistsPosOne
    have hcomp : P.real (allChildNegOneᶜ ∩ allChildExistsPosOneᶜ) =
        1 - P.real (allChildNegOne ∪ allChildExistsPosOne) := by
      rw [← Set.compl_union, probReal_compl_eq_one_sub
        (measurableSet_allChildNegOne.union measurableSet_allChildExistsPosOne)]
    rw [hcomp, prob_allChildNegOne χ hpm1 hp0 hp1 hsum,
      prob_allChildExistsPosOne χ hpm1 hp0 hp1 hsum, hP_inter] at *
    linarith
  have hB11_eq : kappa3B11 χ pm1 p1 = P.real S_not34 := by
    rw [show S_not34 = {t | ∀ u < t.1 [], (t.2 [u], shiftSubtree [u] t) ∈ E_not34} from rfl,
      gwEdgeWeightedMeasure_real_forall_child χ hpm1 hp0 hp1 hsum hmE hE_inv,
      hf_neg, hf_zero, hf_pos, probReal_univ, mul_one,
      probReal_compl_eq_one_sub measurableSet_allChildNegOne,
      prob_allChildNegOne χ hpm1 hp0 hp1 hsum, hP_compl_inter, kappa3B11_eq]
    congr 1
    have hp0' : p0 = 1 - pm1 - p1 := by linarith
    rw [hp0']
    ring
  refine ⟨hB11_eq, ?_⟩
  have hm_win : MeasurableSet {t : GameTree | [] ∈ winFinSet t 3 3 1 1} :=
    measurableSet_root_winFinSet 3 3 1 1
  have hae_sub : {t : GameTree | [] ∈ winFinSet t 3 3 1 1}ᶜ ≤ᵐ[P] S_not34 := by
    filter_upwards [ae_gwEdgeWeightedMeasure_weights χ hpm1 hp0 hp1 hsum] with t hw ht_not
    by_contra hns
    simp only [S_not34, E_not34, Set.mem_ofPred_eq, not_forall] at hns
    obtain ⟨u, hu, hnu⟩ := hns
    apply ht_not
    have hu_al : [u] ∈ ProbabilityTheory.ulamHarrisAliveSet t.1 :=
      ProbabilityTheory.mem_ulamHarrisAliveSet_snoc_iff.mpr
        ⟨ProbabilityTheory.nil_mem_ulamHarrisAliveSet t.1, hu⟩
    have hwu_ne : t.2 [u] ≠ -1 := fun h ↦ hnu (Or.inl h)
    have hwu_cases : t.2 [u] = 0 ∨ t.2 [u] = 1 := by
      rcases hw [u] with h | h | h
      · exact False.elim (hwu_ne h)
      · exact Or.inl h
      · exact Or.inr (Set.mem_singleton_iff.mp h)
    by_cases hneg1 : shiftSubtree [u] t ∈ allChildNegOne
    · have hneg1' := hneg1
      simp only [allChildNegOne, shiftSubtree_apply_fst, shiftSubtree_apply_snd,
        ProbabilityTheory.ulamHarrisShift_apply, Set.mem_ofPred_eq] at hneg1'
      have hw2 : [] ∈ winFinSet t 3 2 1 1 := by
        rw [mem_winFinSet_succ_iff (le_refl 1) (by omega) (le_refl 1) (by omega)]
        refine ⟨ProbabilityTheory.nil_mem_ulamHarrisAliveSet t.1, u, hu, ?_⟩
        have hcap : capStep 1 (t.2 [u]) = 1 ∨ capStep 1 (t.2 [u]) = 2 := by
          rcases hwu_cases with h | h <;> simp [h]
        have hcap_ge : 1 ≤ capStep 1 (t.2 [u]) := by rcases hcap with h | h <;> omega
        have hcap_lt : capStep 1 (t.2 [u]) < 3 := by rcases hcap with h | h <;> omega
        rw [List.nil_append, mem_lossFinSet_succ_iff (le_refl 1) (by omega) hcap_ge hcap_lt]
        refine ⟨hu_al, fun v hv ↦ ?_⟩
        have hwv : t.2 ([u] ++ [v]) = -1 := Set.mem_singleton_iff.mp (hneg1' v hv).1
        rw [hwv, capStep_neg_one, winFinSet_of_win_boundary t 3 0 (Or.inr rfl)]
        exact ProbabilityTheory.mem_ulamHarrisAliveSet_snoc_iff.mpr ⟨hu_al, hv⟩
      exact winFinSet_mono_horizon t 3 (by decide : 2 ≤ 3) 1 1 hw2
    · have hwu1 : t.2 [u] = 1 := by
        rcases hwu_cases with h0 | h1
        · exact False.elim (hnu (Or.inr (Or.inl ⟨h0, hneg1⟩)))
        · exact h1
      have hexPos : shiftSubtree [u] t ∈ allChildExistsPosOne := by
        by_contra hnex
        exact hnu (Or.inr (Or.inr ⟨hwu1, hneg1, hnex⟩))
      simp only [allChildExistsPosOne, existsChildPosOne, shiftSubtree_apply_fst,
        shiftSubtree_apply_snd, ProbabilityTheory.ulamHarrisShift_apply,
        Set.mem_ofPred_eq] at hexPos
      change [] ∈ winFinSet t 3 3 1 1
      rw [mem_winFinSet_succ_iff (le_refl 1) (by omega) (le_refl 1) (by omega)]
      refine ⟨ProbabilityTheory.nil_mem_ulamHarrisAliveSet t.1, u, hu, ?_⟩
      rw [List.nil_append, hwu1, capStep_one,
        mem_lossFinSet_succ_iff (le_refl 1) (by omega) (by omega) (by omega)]
      refine ⟨hu_al, fun v hv ↦ ?_⟩
      have huv_al : [u, v] ∈ ProbabilityTheory.ulamHarrisAliveSet t.1 :=
        ProbabilityTheory.mem_ulamHarrisAliveSet_snoc_iff.mpr ⟨hu_al, hv⟩
      rcases hw [u, v] with hwuv | hwuv | hwuv
      · have hwt : t.2 ([u] ++ [v]) = -1 := hwuv
        rw [hwt, capStep_neg_one, winFinSet_of_win_boundary t 3 1 (Or.inr rfl)]
        exact huv_al
      · have hwt : t.2 ([u] ++ [v]) = 0 := hwuv
        rw [hwt, capStep_zero, mem_winFinSet_succ_iff (by omega) (by omega) (le_refl 1) (by omega)]
        obtain ⟨_, w, hw_lt, hw1, _⟩ := hexPos v hv
        refine ⟨huv_al, w, hw_lt, ?_⟩
        have hw_eq : t.2 ([u, v] ++ [w]) = 1 := Set.mem_singleton_iff.mp hw1
        rw [show [u] ++ [v] ++ [w] = [u, v] ++ [w] from rfl, hw_eq, capStep_one,
          lossFinSet_of_loss_boundary t 3 0 (by omega) (Or.inr le_rfl)]
        exact ProbabilityTheory.mem_ulamHarrisAliveSet_snoc_iff.mpr ⟨huv_al, hw_lt⟩
      · have hwt : t.2 ([u] ++ [v]) = 1 := Set.mem_singleton_iff.mp hwuv
        rw [hwt, capStep_one, mem_winFinSet_succ_iff (by omega) (by omega) (by omega) (by omega)]
        obtain ⟨_, w, hw_lt, hw1, _⟩ := hexPos v hv
        refine ⟨huv_al, w, hw_lt, ?_⟩
        have hw_eq : t.2 ([u, v] ++ [w]) = 1 := Set.mem_singleton_iff.mp hw1
        rw [show [u] ++ [v] ++ [w] = [u, v] ++ [w] from rfl, hw_eq, capStep_one,
          lossFinSet_of_loss_boundary t 3 0 (by omega) (Or.inr le_rfl)]
        exact ProbabilityTheory.mem_ulamHarrisAliveSet_snoc_iff.mpr ⟨huv_al, hw_lt⟩
  have hle1 : 1 - winProb χ pm1 p0 p1 3 1 1 ≤ 1 - winFinProb χ pm1 p0 p1 3 3 1 1 :=
    sub_le_sub_left (winFinProb_le_winProb χ hpm1 hp0 hp1 hsum 3 3 1 1) 1
  have hle2 : 1 - winFinProb χ pm1 p0 p1 3 3 1 1 =
      P.real {t : GameTree | [] ∈ winFinSet t 3 3 1 1}ᶜ := by
    rw [winFinProb_def]; exact (probReal_compl_eq_one_sub hm_win).symm
  have hle3 : P.real {t : GameTree | [] ∈ winFinSet t 3 3 1 1}ᶜ ≤ P.real S_not34 :=
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr
      (measure_mono_ae hae_sub)
  exact hle1.trans (hle2 ▸ hB11_eq ▸ hle3)

/-- Probability box bounds for `κ = 3`: `kappa3A_{i,j} ≤ ℓ_{i,j}` and
`1 - w_{i,j} ≤ kappa3B_{i,j}` for all `(i, j) ∈ {1, 2}²`. -/
theorem kappa3_bounds :
    kappa3A11 χ pm1 ≤ lossProb χ pm1 p0 p1 3 1 1 ∧
    kappa3A12 χ pm1 ≤ lossProb χ pm1 p0 p1 3 1 2 ∧
    kappa3A21 χ pm1 ≤ lossProb χ pm1 p0 p1 3 2 1 ∧
    kappa3A22 χ pm1 p1 ≤ lossProb χ pm1 p0 p1 3 2 2 ∧
    1 - winProb χ pm1 p0 p1 3 1 1 ≤ kappa3B11 χ pm1 p1 ∧
    1 - winProb χ pm1 p0 p1 3 1 2 ≤ kappa3B12 χ p1 ∧
    1 - winProb χ pm1 p0 p1 3 2 1 ≤ kappa3B21 χ p1 ∧
    1 - winProb χ pm1 p0 p1 3 2 2 ≤ kappa3B22 χ p1 :=
  ⟨kappa3A11_le_lossProb χ hpm1 hp0 hp1 hsum 1 (le_refl 1) (by omega),
   kappa3A11_le_lossProb χ hpm1 hp0 hp1 hsum 2 (by omega) (by omega),
   kappa3A21_le_lossProb χ hpm1 hp0 hp1 hsum,
   (kappa3A22_eq_prob_and_le χ hpm1 hp0 hp1 hsum).2,
   (kappa3B11_eq_prob_and_ge χ hpm1 hp0 hp1 hsum).2,
   kappa3B12_ge_one_sub_winProb χ hpm1 hp0 hp1 hsum,
   kappa3B21_ge_one_sub_winProb χ hpm1 hp0 hp1 hsum 1 (le_refl 1) (by omega),
   kappa3B21_ge_one_sub_winProb χ hpm1 hp0 hp1 hsum 2 (by omega) (by omega)⟩

/-- All eight box endpoints `kappa3A_{i,j}` and `kappa3B_{i,j}` lie in `[0, 1]`. -/
theorem kappa3A_B_mem_Icc :
    kappa3A11 χ pm1 ∈ Icc (0 : ℝ) 1 ∧ kappa3A12 χ pm1 ∈ Icc (0 : ℝ) 1 ∧
    kappa3A21 χ pm1 ∈ Icc (0 : ℝ) 1 ∧ kappa3A22 χ pm1 p1 ∈ Icc (0 : ℝ) 1 ∧
    kappa3B11 χ pm1 p1 ∈ Icc (0 : ℝ) 1 ∧ kappa3B12 χ p1 ∈ Icc (0 : ℝ) 1 ∧
    kappa3B21 χ p1 ∈ Icc (0 : ℝ) 1 ∧ kappa3B22 χ p1 ∈ Icc (0 : ℝ) 1 := by
  have hpm1_mem : pm1 ∈ Icc (0 : ℝ) 1 := ⟨hpm1, by linarith⟩
  have hp1c_mem : 1 - p1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hA11 : kappa3A11 χ pm1 ∈ Icc (0 : ℝ) 1 := mapsTo_pgf_Icc χ hpm1_mem
  have hB21 : kappa3B21 χ p1 ∈ Icc (0 : ℝ) 1 := mapsTo_pgf_Icc χ hp1c_mem
  have hA11' : TauCeti.Probability.pgf id χ pm1 ∈ Icc (0 : ℝ) 1 := by
    simpa [kappa3A11_def] using hA11
  have hB21' : TauCeti.Probability.pgf id χ (1 - p1) ∈ Icc (0 : ℝ) 1 := by
    simpa [kappa3B21_def] using hB21
  have hA21 : kappa3A21 χ pm1 ∈ Icc (0 : ℝ) 1 := by
    have h1 : 1 - (1 - pm1) * TauCeti.Probability.pgf id χ pm1 ∈ Icc (0 : ℝ) 1 :=
      ⟨by nlinarith [hpm1_mem.1, hpm1_mem.2, hA11'.1, hA11'.2],
       by nlinarith [hpm1_mem.1, hpm1_mem.2, hA11'.1, hA11'.2]⟩
    have h2 := mapsTo_pgf_Icc χ h1
    exact mapsTo_pgf_Icc χ ⟨by nlinarith [hpm1_mem.1, hpm1_mem.2, h2.1, h2.2],
      by nlinarith [hpm1_mem.1, hpm1_mem.2, h2.1, h2.2]⟩
  have hB12 : kappa3B12 χ p1 ∈ Icc (0 : ℝ) 1 := by
    have h1 : (1 - p1) * (1 - TauCeti.Probability.pgf id χ (1 - p1)) ∈ Icc (0 : ℝ) 1 :=
      ⟨by nlinarith [hp1c_mem.1, hp1c_mem.2, hB21'.1, hB21'.2],
       by nlinarith [hp1c_mem.1, hp1c_mem.2, hB21'.1, hB21'.2]⟩
    have h2 := mapsTo_pgf_Icc χ h1
    exact mapsTo_pgf_Icc χ ⟨by nlinarith [hp1c_mem.1, hp1c_mem.2, h2.1, h2.2],
      by nlinarith [hp1c_mem.1, hp1c_mem.2, h2.1, h2.2]⟩
  have hA22 : kappa3A22 χ pm1 p1 ∈ Icc (0 : ℝ) 1 := by
    have := isProbabilityMeasure_gwEdgeWeightedMeasure χ hpm1 hp0 hp1 hsum
    rw [(kappa3A22_eq_prob_and_le χ hpm1 hp0 hp1 hsum).1]
    exact ⟨measureReal_nonneg, measureReal_le_one⟩
  have hB11 : kappa3B11 χ pm1 p1 ∈ Icc (0 : ℝ) 1 := by
    have := isProbabilityMeasure_gwEdgeWeightedMeasure χ hpm1 hp0 hp1 hsum
    rw [(kappa3B11_eq_prob_and_ge χ hpm1 hp0 hp1 hsum).1]
    exact ⟨measureReal_nonneg, measureReal_le_one⟩
  exact ⟨hA11, hA11, hA21, hA22, hB11, hB12, hB21, hB21⟩

end WithParams

end Kappa3Bounds

end Papers.arxiv_2406_00831
