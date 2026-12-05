module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ancona, Mohamed Bentaibi, Francesco
   Rossi, "On the continuum limit of the Follow-the-Leader model and its stability",
   arXiv:2403.11526, https://arxiv.org/abs/2403.11526, DOI:
   https://doi.org/10.3934/dcds.2024132. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_2403_11526.EulerianStatic

import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Probability.Cdf
import TauCeti.Probability.Quantile
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Interpolation Inequalities and Inter-Vehicle Wasserstein-1 Stability

This module establishes the $L^\infty$--$L^1$ interpolation inequality for $1$-Lipschitz
integrable functions on $\mathbb{R}$, the general $L^1$--$W_1$--$\mathrm{TV}$ interpolation
inequality for compactly supported bounded-variation probability densities, and the $1$-Wasserstein
stability estimate for Eulerian discrete densities with respect to inter-vehicle gap differences.

## Main declarations

* `Papers.arxiv_2403_11526.abs_sq_le_integral_abs_of_lipschitzWith_one`,
  `Papers.arxiv_2403_11526.abs_le_sqrt_integral_abs_of_lipschitzWith_one`,
  `Papers.arxiv_2403_11526.eLpNorm_top_le_sqrt_l1_of_lipschitzWith_one`: $L^\infty$--$L^1$
  interpolation for $1$-Lipschitz integrable functions on $\mathbb{R}$.
* `Papers.arxiv_2403_11526.integral_sq_sub_le_eLpNorm_top_mul_tv`,
  `Papers.arxiv_2403_11526.l1_sub_sq_le_diam_mul_sqrt_wasserstein1_mul_tv`: general
  $L^1$--$W_1$--$\mathrm{TV}$ interpolation inequality for compactly supported bounded-variation
  probability densities bounded by $1$.
* `Papers.arxiv_2403_11526.wasserstein1_eulerianMeasure_le_two_mul_sum_gap_diff`:
  1-Wasserstein stability of Eulerian discrete densities with common leading vehicle position.

## Source correspondence (`arXiv:2403.11526v1`)

* $1$-Lipschitz $L^\infty$--$L^1$ interpolation.
* $L^1$--$W_1$--$\mathrm{TV}$ interpolation.
* Wasserstein-1 stability via Lagrangian gap differences.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_11526

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

/-! ### $1$-Lipschitz $L^\infty$--$L^1$ interpolation -/

/-- Pointwise quadratic lower bound $|f(x_0)|^2 \le \int_{\mathbb{R}} |f(x)|\,dx$ for any
$1$-Lipschitz integrable function $f : \mathbb{R} \to \mathbb{R}$ and any $x_0 \in \mathbb{R}$. -/
theorem abs_sq_le_integral_abs_of_lipschitzWith_one {f : ℝ → ℝ} (hf : LipschitzWith 1 f)
    (hint : Integrable f volume) (x₀ : ℝ) :
    |f x₀| ^ 2 ≤ ∫ x, |f x| := by
  let M := |f x₀|; have hM := abs_nonneg (f x₀)
  have hle : ∀ x, indicator (Icc (x₀ - M) (x₀ + M)) (fun x ↦ M - |x - x₀|) x ≤ |f x| := fun x ↦ by
    by_cases hx : x ∈ Icc (x₀ - M) (x₀ + M)
    · have hl := hf.dist_le_mul x₀ x
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, abs_sub_comm x₀] at hl
      rw [indicator_of_mem hx]; linarith [abs_sub_abs_le_abs_sub (f x₀) (f x)]
    · rw [indicator_of_notMem hx]; exact abs_nonneg _
  have hc : Continuous (fun x : ℝ ↦ M - |x - x₀|) :=
    continuous_const.sub (continuous_id.sub continuous_const).abs
  have hd1 : ∀ x ∈ uIcc (x₀ - M) x₀,
      HasDerivAt (fun w ↦ ((w - (x₀ - M)) * (w - (x₀ - M))) / 2) (M + x - x₀) x := fun x _ ↦ by
    have hd : HasDerivAt (fun w ↦ w - (x₀ - M)) 1 x := (hasDerivAt_id x).sub_const _
    convert (hd.fun_mul hd).div_const 2 using 1; ring
  have hd2 : ∀ x ∈ uIcc x₀ (x₀ + M),
      HasDerivAt (fun w ↦ -(((x₀ + M - w) * (x₀ + M - w)) / 2)) (M - x + x₀) x := fun x _ ↦ by
    have hd : HasDerivAt (fun w ↦ x₀ + M - w) (-1) x := (hasDerivAt_id x).const_sub (x₀ + M)
    convert ((hd.fun_mul hd).div_const 2).neg using 1; ring
  have hval : ∫ x, indicator (Icc (x₀ - M) (x₀ + M)) (fun x ↦ M - |x - x₀|) x = M ^ 2 := by
    rw [integral_indicator measurableSet_Icc, ← setIntegral_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (μ := volume) (x₀ - M) x₀)
        (hc.intervalIntegrable (μ := volume) x₀ (x₀ + M)),
      intervalIntegral.integral_congr (fun x hx ↦ by
        rw [uIcc_of_le (by linarith)] at hx; rw [abs_of_nonpos (by linarith [hx.2])]; ring :
        EqOn _ (fun x ↦ M + x - x₀) (uIcc (x₀ - M) x₀)),
      intervalIntegral.integral_congr (fun x hx ↦ by
        rw [uIcc_of_le (by linarith)] at hx; rw [abs_of_nonneg (by linarith [hx.1])]; ring :
        EqOn _ (fun x ↦ M - x + x₀) (uIcc x₀ (x₀ + M))),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd1
        (((continuous_const.add continuous_id).sub continuous_const).intervalIntegrable _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd2
        (((continuous_const.sub continuous_id).add continuous_const).intervalIntegrable _ _)]; ring
  rw [← hval]; exact integral_mono
    (hc.continuousOn.integrableOn_Icc.integrable_indicator measurableSet_Icc) hint.abs hle

/-- Pointwise square-root bound $|f(x_0)| \le \sqrt{\int_{\mathbb{R}} |f(x)|\,dx}$ for any
$1$-Lipschitz integrable function $f : \mathbb{R} \to \mathbb{R}$. -/
theorem abs_le_sqrt_integral_abs_of_lipschitzWith_one {f : ℝ → ℝ} (hf : LipschitzWith 1 f)
    (hint : Integrable f volume) (x₀ : ℝ) :
    |f x₀| ≤ Real.sqrt (∫ x, |f x|) := by
  rw [← Real.sqrt_sq (abs_nonneg (f x₀))]
  exact Real.sqrt_le_sqrt (abs_sq_le_integral_abs_of_lipschitzWith_one hf hint x₀)

/-- Essential supremum interpolation
$\|f\|_{L^\infty(\mathbb{R})} \le \sqrt{\|f\|_{L^1(\mathbb{R})}}$
for any $1$-Lipschitz integrable function $f : \mathbb{R} \to \mathbb{R}$. -/
theorem eLpNorm_top_le_sqrt_l1_of_lipschitzWith_one {f : ℝ → ℝ} (hf : LipschitzWith 1 f)
    (hint : Integrable f volume) :
    (eLpNorm f ∞ volume).toReal ≤ Real.sqrt (∫ x, |f x|) := by
  refine ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg _) ?_
  rw [eLpNorm_exponent_top hint.aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs]; exact abs_le_sqrt_integral_abs_of_lipschitzWith_one hf hint x)

/-! ### $L^1$--$W_1$--$\mathrm{TV}$ interpolation -/

private lemma cumulDist_densityMeasure_endpoints {a b : ℝ} {ρ : ℝ → ℝ}
    (hρ0 : ∀ x, 0 ≤ ρ x) (hρ_supp : ∀ x ∉ Icc a b, ρ x = 0)
    (hρ_int : Integrable ρ volume) (hρ_mass : ∫ x, ρ x = 1)
    (_ : IsProbabilityMeasure (densityMeasure ρ)) :
    (∀ ξ < a, cumulDist (densityMeasure ρ) ξ = 0) ∧
      cumulDist (densityMeasure ρ) a = 0 ∧ (∀ ξ ≥ b, cumulDist (densityMeasure ρ) ξ = 1) := by
  have hI : ∀ ξ, cumulDist (densityMeasure ρ) ξ = ∫ y in Iic ξ, ρ y := fun ξ ↦ by
    rw [cumulDist_eq_measureReal_Iic, measureReal_def, densityMeasure_apply_set _ measurableSet_Iic,
      ← ofReal_integral_eq_lintegral_ofReal hρ_int.integrableOn (Eventually.of_forall hρ0),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun y _ ↦ hρ0 y)]
  refine ⟨fun ξ hξ ↦ (hI ξ).trans (setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦
      hρ_supp y fun hm ↦ not_le_of_gt (hy.trans_lt hξ) hm.1), ?_,
    fun ξ hξ ↦ by rw [hI, setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦
      hρ_supp y fun hm ↦ hy (hm.2.trans hξ), hρ_mass]⟩
  rw [hI a, ← setIntegral_congr_set (Iio_ae_eq_Iic (a := a))]
  exact setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ hρ_supp y fun hm ↦ not_le_of_gt hy hm.1

private lemma cumulDist_densityMeasure_sub {ρ₁ ρ₂ : ℝ → ℝ}
    (hρ₁0 : ∀ x, 0 ≤ ρ₁ x) (hρ₂0 : ∀ x, 0 ≤ ρ₂ x)
    (hρ₁_int : Integrable ρ₁ volume) (hρ₂_int : Integrable ρ₂ volume)
    (hprob₁ : IsProbabilityMeasure (densityMeasure ρ₁))
    (hprob₂ : IsProbabilityMeasure (densityMeasure ρ₂)) {c d : ℝ} (hcd : c ≤ d) :
    (cumulDist (densityMeasure ρ₁) d - cumulDist (densityMeasure ρ₂) d) -
        (cumulDist (densityMeasure ρ₁) c - cumulDist (densityMeasure ρ₂) c) =
      ∫ y in c..d, (ρ₁ y - ρ₂ y) := by
  have hdiff : ∀ (ρ : ℝ → ℝ), (∀ x, 0 ≤ ρ x) → Integrable ρ volume →
      IsProbabilityMeasure (densityMeasure ρ) →
      cumulDist (densityMeasure ρ) d - cumulDist (densityMeasure ρ) c = ∫ y in c..d, ρ y :=
    fun ρ h0 hint hpr ↦ by
      rw [cumulDist_apply, cumulDist_apply, ← Measure.measureReal_Ioc_eq_cdf_sub _ hcd,
        measureReal_def, densityMeasure_apply_set _ measurableSet_Ioc,
        ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn (Eventually.of_forall h0),
        ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun y _ ↦ h0 y),
        intervalIntegral.integral_of_le hcd]
  rw [show (cumulDist (densityMeasure ρ₁) d - cumulDist (densityMeasure ρ₂) d) -
      (cumulDist (densityMeasure ρ₁) c - cumulDist (densityMeasure ρ₂) c) =
      (cumulDist (densityMeasure ρ₁) d - cumulDist (densityMeasure ρ₁) c) -
      (cumulDist (densityMeasure ρ₂) d - cumulDist (densityMeasure ρ₂) c) by ring,
    hdiff ρ₁ hρ₁0 hρ₁_int hprob₁, hdiff ρ₂ hρ₂0 hρ₂_int hprob₂,
    ← intervalIntegral.integral_sub
      (hρ₁_int.intervalIntegrable : IntervalIntegrable ρ₁ volume c d)
      (hρ₂_int.intervalIntegrable : IntervalIntegrable ρ₂ volume c d)]

private lemma abel_sum_diff {n : ℕ} (hn : 0 < n) (c G : ℕ → ℝ) (hG0 : G 0 = 0) (hGn : G n = 0) :
    ∑ k ∈ Finset.range n, c k * (G (k + 1) - G k) =
      ∑ k ∈ Finset.range (n - 1), (c k - c (k + 1)) * G (k + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hrew : ∀ k, c k * (G (k + 1) - G k) = c k * G (k + 1) - c k * G k := fun k ↦ by ring
  simp_rw [hrew, Finset.sum_sub_distrib, Nat.succ_sub_one]
  have hs1 : ∑ k ∈ Finset.range (m + 1), c k * G (k + 1) =
      ∑ k ∈ Finset.range m, c k * G (k + 1) := by
    rw [Finset.sum_range_succ, hGn, mul_zero, add_zero]
  have hs2 : ∑ k ∈ Finset.range (m + 1), c k * G k =
      ∑ k ∈ Finset.range m, c (k + 1) * G (k + 1) := by
    rw [Finset.sum_range_succ', hG0, mul_zero, add_zero]
  rw [hs1, hs2, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma density_pair_setup {a b : ℝ} {ρ₁ ρ₂ : ℝ → ℝ}
    (hρ₁_mem : ∀ x, ρ₁ x ∈ Icc 0 1) (hρ₂_mem : ∀ x, ρ₂ x ∈ Icc 0 1)
    (hρ₁_supp : ∀ x ∉ Icc a b, ρ₁ x = 0) (hρ₂_supp : ∀ x ∉ Icc a b, ρ₂ x = 0)
    (hρ₁_int : Integrable ρ₁ volume) (hρ₂_int : Integrable ρ₂ volume)
    (hρ₁_mass : ∫ x, ρ₁ x = 1) (hρ₂_mass : ∫ x, ρ₂ x = 1) :
    let μ₁ := densityMeasure ρ₁; let μ₂ := densityMeasure ρ₂
    let G := fun x ↦ cumulDist μ₁ x - cumulDist μ₂ x
    IsCompactProbMeasure μ₁ ∧ IsCompactProbMeasure μ₂ ∧
      LipschitzWith 1 G ∧ Integrable G volume ∧
      Integrable (fun x ↦ (ρ₁ x - ρ₂ x) ^ 2) volume ∧ G a = 0 ∧ G b = 0 := by
  have hcp : ∀ {ρ : ℝ → ℝ}, (∀ x, 0 ≤ ρ x) → (∀ x ∉ Icc a b, ρ x = 0) →
      (∫ x, ρ x = 1) → IsCompactProbMeasure (densityMeasure ρ) := fun {ρ} h0 hs hm ↦ by
    have hp : IsProbabilityMeasure (densityMeasure ρ) :=
      ⟨by rw [densityMeasure_apply_set _ MeasurableSet.univ, setLIntegral_univ]
          exact TauCeti.MeasureTheory.lintegral_ofReal_eq_one (Eventually.of_forall h0) hm⟩
    exact (isCompactProbMeasure_iff _).mpr ⟨hp, (Metric.isBounded_Icc a b).subset
      (Measure.support_subset_of_isClosed isClosed_Icc (by
        rw [mem_ae_iff, densityMeasure_apply_set _ isClosed_Icc.measurableSet.compl,
          setLIntegral_congr_fun isClosed_Icc.measurableSet.compl
            fun x hx ↦ by rw [hs x hx, ENNReal.ofReal_zero], lintegral_zero]))⟩
  have hμ₁ := hcp (fun x ↦ (hρ₁_mem x).1) hρ₁_supp hρ₁_mass
  have hμ₂ := hcp (fun x ↦ (hρ₂_mem x).1) hρ₂_supp hρ₂_mass
  have hp₁ := ((isCompactProbMeasure_iff _).mp hμ₁).1
  have hp₂ := ((isCompactProbMeasure_iff _).mp hμ₂).1
  obtain ⟨h1l, h1a, h1b⟩ := cumulDist_densityMeasure_endpoints
    (fun x ↦ (hρ₁_mem x).1) hρ₁_supp hρ₁_int hρ₁_mass hp₁
  obtain ⟨h2l, h2a, h2b⟩ := cumulDist_densityMeasure_endpoints
    (fun x ↦ (hρ₂_mem x).1) hρ₂_supp hρ₂_int hρ₂_mass hp₂
  have habs : ∀ x, |ρ₁ x - ρ₂ x| ≤ 1 := fun x ↦ abs_sub_le_iff.mpr
    ⟨by linarith [(hρ₁_mem x).2, (hρ₂_mem x).1], by linarith [(hρ₂_mem x).2, (hρ₁_mem x).1]⟩
  have hlip : LipschitzWith 1
      (fun x ↦ cumulDist (densityMeasure ρ₁) x - cumulDist (densityMeasure ρ₂) x) := by
    refine LipschitzWith.of_dist_le_mul fun c d ↦ ?_
    wlog hcd : c ≤ d generalizing c d
    · rw [dist_comm, dist_comm c d]; exact this d c (le_of_not_ge hcd)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, abs_sub_comm (cumulDist _ c - _),
      abs_sub_comm c, abs_of_nonneg (sub_nonneg.mpr hcd),
      cumulDist_densityMeasure_sub (fun x ↦ (hρ₁_mem x).1) (fun x ↦ (hρ₂_mem x).1)
        hρ₁_int hρ₂_int hp₁ hp₂ hcd, intervalIntegral.integral_of_le hcd]
    exact abs_integral_le_integral_abs.trans ((setIntegral_mono_on
      (hρ₁_int.sub hρ₂_int).abs.integrableOn
      (integrableOn_const (C := (1 : ℝ)) (by simp [Real.volume_Ioc]))
      measurableSet_Ioc fun y _ ↦ habs y).trans_eq (by simp [Real.volume_real_Ioc,
        sub_nonneg.mpr hcd]))
  have hG_int : Integrable
      (fun x ↦ cumulDist (densityMeasure ρ₁) x - cumulDist (densityMeasure ρ₂) x) volume := by
    refine ((integrableOn_const (C := (1 : ℝ))
        (by simp [Real.volume_Icc] : volume (Icc a b) < ⊤).ne).integrable_indicator
      measurableSet_Icc).mono' hlip.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Icc a b
    · rw [indicator_of_mem hx, Real.norm_eq_abs, cumulDist_apply, cumulDist_apply]
      have hc10 : (0 : ℝ) ≤ cdf (densityMeasure ρ₁) x := cdf_nonneg _ _
      have hc11 : (cdf (densityMeasure ρ₁) x : ℝ) ≤ 1 := cdf_le_one _ _
      have hc20 : (0 : ℝ) ≤ cdf (densityMeasure ρ₂) x := cdf_nonneg _ _
      have hc21 : (cdf (densityMeasure ρ₂) x : ℝ) ≤ 1 := cdf_le_one _ _
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    · rw [indicator_of_notMem hx, Real.norm_eq_abs]; rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hlt | hgt
      · rw [h1l x hlt, h2l x hlt, sub_self, abs_zero]
      · rw [h1b x hgt.le, h2b x hgt.le, sub_self, abs_zero]
  have hsq : Integrable (fun x ↦ (ρ₁ x - ρ₂ x) ^ 2) volume :=
    ((hρ₁_int.sub hρ₂_int).abs.const_mul 1).mono' ((hρ₁_int.sub hρ₂_int).aestronglyMeasurable.pow 2)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_pow, sq, Pi.sub_apply, one_mul]
        exact (mul_le_mul_of_nonneg_right (habs x) (abs_nonneg _)).trans_eq (one_mul _))
  exact ⟨hμ₁, hμ₂, hlip, hG_int, hsq, by dsimp; rw [h1a, h2a, sub_self],
    by dsimp; rw [h1b b le_rfl, h2b b le_rfl, sub_self]⟩

/-- $L^2$--$L^\infty$--$\mathrm{TV}$ interpolation bound for bounded-variation probability
densities on $[a, b]$ taking values in $[0, 1]$:
$\int_{\mathbb{R}} (\rho_1 - \rho_2)^2\,dx \le
  \|F_{\rho_1} - F_{\rho_2}\|_{L^\infty(\mathbb{R})} \mathrm{TV}(\rho_1 - \rho_2; \mathbb{R})$. -/
theorem integral_sq_sub_le_eLpNorm_top_mul_tv {a b : ℝ} (hab : a ≤ b) {ρ₁ ρ₂ : ℝ → ℝ}
    (hρ₁_mem : ∀ x, ρ₁ x ∈ Icc 0 1) (hρ₂_mem : ∀ x, ρ₂ x ∈ Icc 0 1)
    (hρ₁_supp : ∀ x ∉ Icc a b, ρ₁ x = 0) (hρ₂_supp : ∀ x ∉ Icc a b, ρ₂ x = 0)
    (hρ₁_int : Integrable ρ₁ volume) (hρ₂_int : Integrable ρ₂ volume)
    (hρ₁_mass : ∫ x, ρ₁ x = 1) (hρ₂_mass : ∫ x, ρ₂ x = 1)
    (hbv₁ : BoundedVariationOn ρ₁ univ) (hbv₂ : BoundedVariationOn ρ₂ univ) :
    ∫ x, (ρ₁ x - ρ₂ x) ^ 2 ≤
      (eLpNorm (fun x ↦ cumulDist (densityMeasure ρ₁) x - cumulDist (densityMeasure ρ₂) x)
        ∞ volume).toReal * (eVariationOn (ρ₁ - ρ₂) univ).toReal := by
  obtain ⟨hμ₁, hμ₂, hG_lip, hG_int, hδ_sq_int, hG_a, hG_b⟩ := density_pair_setup
    hρ₁_mem hρ₂_mem hρ₁_supp hρ₂_supp hρ₁_int hρ₂_int hρ₁_mass hρ₂_mass
  have hp₁ := ((isCompactProbMeasure_iff _).mp hμ₁).1
  have hp₂ := ((isCompactProbMeasure_iff _).mp hμ₂).1
  let δ := ρ₁ - ρ₂
  let G : ℝ → ℝ := fun x ↦ cumulDist (densityMeasure ρ₁) x - cumulDist (densityMeasure ρ₂) x
  have hδ_bv : BoundedVariationOn δ univ := hbv₁.sub hbv₂
  have hδ_supp : ∀ x ∉ Icc a b, δ x = 0 := fun x hx ↦ by simp [δ, hρ₁_supp x hx, hρ₂_supp x hx]
  have hδ_abs : ∀ x, |δ x| ≤ 1 := fun x ↦ abs_sub_le_iff.mpr
    ⟨by linarith [(hρ₁_mem x).2, (hρ₂_mem x).1], by linarith [(hρ₂_mem x).2, (hρ₁_mem x).1]⟩
  have hδ_int : Integrable δ volume := hρ₁_int.sub hρ₂_int
  have hM_bound : ∀ x, |G x| ≤ (eLpNorm G ∞ volume).toReal := fun x ↦ by
    have hae : ∀ᵐ y ∂volume, |G y| ≤ (eLpNorm G ∞ volume).toReal := by
      have htop : eLpNormEssSup G volume < ⊤ := eLpNormEssSup_lt_top_of_ae_bound
        (Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs]
          exact abs_le_sqrt_integral_abs_of_lipschitzWith_one hG_lip hG_int y)
      filter_upwards [ae_le_eLpNormEssSup (f := G) (μ := volume)] with y hy
      rw [eLpNorm_exponent_top hG_int.aestronglyMeasurable]; rw [Real.eNorm_eq_ofReal_abs] at hy
      exact (ENNReal.toReal_mono htop.ne hy).trans_eq' (ENNReal.toReal_ofReal (abs_nonneg _))
    exact (hG_lip.continuous.abs.ae_le_iff_le volume continuous_const).mp hae x
  let M_G := (eLpNorm G ∞ volume).toReal; let V := (eVariationOn δ univ).toReal
  have hstep : ∀ n : ℕ, 0 < n → ∫ x, δ x ^ 2 ≤ M_G * V + ((b - a) / n) * V := fun n hn ↦ by
    let xg : ℕ → ℝ := fun k ↦ a + (k : ℝ) * (b - a) / n
    have hx_mono : Monotone xg := fun i j hij ↦ add_le_add_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (sub_nonneg.mpr hab)) (Nat.cast_nonneg n)) a
    have hx_0 : xg 0 = a := by simp [xg]
    have hx_n : xg n = b := by
      have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'; dsimp [xg]; field_simp; ring
    have hsq_eq : ∫ x, δ x ^ 2 = ∑ k ∈ Finset.range n, ∫ y in (xg k)..(xg (k + 1)), δ y ^ 2 := by
      have h_ab : ∫ x, δ x ^ 2 = ∫ x in a..b, δ x ^ 2 := by
        rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc,
          setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
            rw [hδ_supp x hx, zero_pow two_ne_zero]]
      rw [h_ab, ← hx_0, ← hx_n]
      exact (intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦
        (hδ_sq_int.intervalIntegrable : IntervalIntegrable (fun x ↦ δ x ^ 2) volume _ _)).symm
    let c : ℕ → ℝ := fun k ↦ δ (xg k)
    have hsum_bv : ∑ k ∈ Finset.range (n - 1), |c k - c (k + 1)| ≤ V := by
      have hreal : (∑ k ∈ Finset.range (n - 1), edist (δ (xg (k + 1))) (δ (xg k))).toReal ≤ V :=
        ENNReal.toReal_mono hδ_bv (eVariationOn.sum_le hx_mono (fun _ ↦ mem_univ _))
      rw [ENNReal.toReal_sum (fun _ _ ↦ edist_ne_top _ _)] at hreal
      refine (Finset.sum_le_sum fun k _ ↦ ?_).trans hreal
      rw [abs_sub_comm, ← Real.dist_eq, edist_dist, ENNReal.toReal_ofReal dist_nonneg]
    have hpart1 : ∑ k ∈ Finset.range n, c k * (G (xg (k + 1)) - G (xg k)) ≤ M_G * V := by
      rw [abel_sum_diff hn c (fun k ↦ G (xg k)) (hx_0 ▸ hG_a) (hx_n ▸ hG_b)]
      refine (Finset.sum_le_sum fun _ _ ↦ (le_abs_self _).trans_eq (abs_mul _ _) |>.trans
        (mul_le_mul_of_nonneg_left (hM_bound _) (abs_nonneg _))).trans ?_
      rw [← Finset.sum_mul, mul_comm M_G V]
      exact mul_le_mul_of_nonneg_right hsum_bv ENNReal.toReal_nonneg
    have hpart2 : ∑ k ∈ Finset.range n,
        ∫ y in (xg k)..(xg (k + 1)), (δ y - c k) * δ y ≤ ((b - a) / n) * V := by
      have hterm : ∀ k ∈ Finset.range n, ∫ y in (xg k)..(xg (k + 1)), (δ y - c k) * δ y ≤
          ((b - a) / n) * (eVariationOn δ (Icc (xg k) (xg (k + 1)))).toReal := fun k _ ↦ by
        have hle_k := hx_mono (Nat.le_succ k)
        have hbv_k : eVariationOn δ (Icc (xg k) (xg (k + 1))) ≠ ⊤ :=
          ne_top_of_le_ne_top hδ_bv (eVariationOn.mono δ (subset_univ _))
        rw [intervalIntegral.integral_of_le hle_k]
        refine (setIntegral_mono_on (((hδ_sq_int.sub (hδ_int.const_mul (c k))).congr
            (Eventually.of_forall fun y ↦ by simp only [Pi.sub_apply, δ]; ring)).integrableOn)
          (integrableOn_const (C := (eVariationOn δ (Icc (xg k) (xg (k + 1)))).toReal)
            (by simp [Real.volume_Ioc])) measurableSet_Ioc fun y hy ↦ by
            have hed := eVariationOn.edist_le δ (s := Icc (xg k) (xg (k + 1)))
              ⟨hy.1.le, hy.2⟩ ⟨le_rfl, hle_k⟩
            rw [edist_dist, Real.dist_eq] at hed
            exact (le_abs_self _).trans_eq (abs_mul _ _) |>.trans
              (mul_le_mul_of_nonneg_left (hδ_abs y) (abs_nonneg _)) |>.trans (by
                simpa only [mul_one, ENNReal.toReal_ofReal (abs_nonneg _)] using
                  ENNReal.toReal_mono hbv_k hed)).trans_eq (by
            rw [setIntegral_const, Real.volume_real_Ioc, smul_eq_mul,
              show xg (k + 1) - xg k = (b - a) / n by dsimp [xg]; push_cast; ring,
              max_eq_left (div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg n)), mul_comm])
      have hvar_sum : ∑ k ∈ Finset.range n, (eVariationOn δ (Icc (xg k) (xg (k + 1)))).toReal ≤
          V := by
        have hle := eVariationOn.mono δ (subset_univ (Icc (xg 0) (xg n)))
        rw [← eVariationOn.sum' δ hx_mono (n := n)] at hle
        have htr := ENNReal.toReal_mono hδ_bv hle
        rwa [ENNReal.toReal_sum fun k _ ↦
          ne_top_of_le_ne_top hδ_bv (eVariationOn.mono δ (subset_univ _))] at htr
      exact (Finset.sum_le_sum hterm).trans (by
        rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left hvar_sum
          (div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg n)))
    have hdecomp : ∀ k ∈ Finset.range n, ∫ y in (xg k)..(xg (k + 1)), δ y ^ 2 =
        c k * (G (xg (k + 1)) - G (xg k)) +
          ∫ y in (xg k)..(xg (k + 1)), (δ y - c k) * δ y := fun k _ ↦ by
      rw [cumulDist_densityMeasure_sub (fun x ↦ (hρ₁_mem x).1) (fun x ↦ (hρ₂_mem x).1)
          hρ₁_int hρ₂_int hp₁ hp₂ (hx_mono (Nat.le_succ k)), ← intervalIntegral.integral_const_mul]
      change _ = (∫ y in (xg k)..(xg (k + 1)), c k * δ y) +
        ∫ y in (xg k)..(xg (k + 1)), (δ y - c k) * δ y
      rw [← intervalIntegral.integral_add (hδ_int.const_mul (c k)).intervalIntegrable
        ((hδ_sq_int.sub (hδ_int.const_mul (c k))).congr
          (Eventually.of_forall fun y ↦ by simp only [Pi.sub_apply, δ]; ring)).intervalIntegrable]
      exact intervalIntegral.integral_congr fun y _ ↦ by ring
    rw [hsq_eq, Finset.sum_congr rfl hdecomp, Finset.sum_add_distrib]
    exact add_le_add hpart1 hpart2
  have hlim : Tendsto (fun n : ℕ ↦ M_G * V + ((b - a) / (n : ℝ)) * V) atTop (𝓝 (M_G * V)) := by
    simpa only [zero_mul, add_zero] using
      tendsto_const_nhds.add
        ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).mul_const V)
  exact ge_of_tendsto hlim (eventually_atTop.mpr ⟨1, fun n hn ↦ hstep n hn⟩)

/-- General $L^1$--$W_1$--$\mathrm{TV}$ interpolation inequality for compactly supported
bounded-variation probability densities $\rho_1, \rho_2 : \mathbb{R} \to [0, 1]$ supported in
$[a, b]$:
$\left(\int_{\mathbb{R}} |\rho_1 - \rho_2|\,dx\right)^2 \le
  (b - a) \sqrt{W_1(\rho_1, \rho_2)} \left(\mathrm{TV}(\rho_1; \mathbb{R}) +
    \mathrm{TV}(\rho_2; \mathbb{R})\right)$. -/
theorem l1_sub_sq_le_diam_mul_sqrt_wasserstein1_mul_tv {a b : ℝ} (hab : a ≤ b) {ρ₁ ρ₂ : ℝ → ℝ}
    (hρ₁_mem : ∀ x, ρ₁ x ∈ Icc 0 1) (hρ₂_mem : ∀ x, ρ₂ x ∈ Icc 0 1)
    (hρ₁_supp : ∀ x ∉ Icc a b, ρ₁ x = 0) (hρ₂_supp : ∀ x ∉ Icc a b, ρ₂ x = 0)
    (hρ₁_int : Integrable ρ₁ volume) (hρ₂_int : Integrable ρ₂ volume)
    (hρ₁_mass : ∫ x, ρ₁ x = 1) (hρ₂_mass : ∫ x, ρ₂ x = 1)
    (hbv₁ : BoundedVariationOn ρ₁ univ) (hbv₂ : BoundedVariationOn ρ₂ univ) :
    (∫ x, |ρ₁ x - ρ₂ x|) ^ 2 ≤
      (b - a) * Real.sqrt (wasserstein1 (densityMeasure ρ₁) (densityMeasure ρ₂)) *
        ((eVariationOn ρ₁ univ).toReal + (eVariationOn ρ₂ univ).toReal) := by
  obtain ⟨hμ₁, hμ₂, hG_lip, hG_int, hδ_sq_int, _, _⟩ := density_pair_setup
    hρ₁_mem hρ₂_mem hρ₁_supp hρ₂_supp hρ₁_int hρ₂_int hρ₁_mass hρ₂_mass
  let μ₁ := densityMeasure ρ₁; let μ₂ := densityMeasure ρ₂
  have hcs : (∫ x, |ρ₁ x - ρ₂ x|) ^ 2 ≤ (b - a) * ∫ x, (ρ₁ x - ρ₂ x) ^ 2 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          rw [hρ₁_supp x hx, hρ₂_supp x hx, sub_zero, abs_zero],
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun x ↦ (ρ₁ x - ρ₂ x) ^ 2)
        fun x hx ↦ by rw [hρ₁_supp x hx, hρ₂_supp x hx, sub_zero, zero_pow two_ne_zero],
      ← show ∫ x in Icc a b, |ρ₁ x - ρ₂ x| ^ 2 = ∫ x in Icc a b, (ρ₁ x - ρ₂ x) ^ 2
        from by simp_rw [sq_abs]]
    simpa [Real.volume_real_Icc, sub_nonneg.mpr hab] using
      TauCeti.MeasureTheory.sq_setIntegral_le_measureReal_mul_setIntegral_sq
        (fun x ↦ |ρ₁ x - ρ₂ x|) (Icc a b) isCompact_Icc.measure_lt_top.ne
        (hδ_sq_int.congr (Eventually.of_forall fun x ↦ (sq_abs _).symm)).integrableOn
  have hinf : (eLpNorm (fun x ↦ cumulDist μ₁ x - cumulDist μ₂ x) ∞ volume).toReal ≤
      Real.sqrt (wasserstein1 μ₁ μ₂) := by
    rw [wasserstein1_eq_integral_abs_cumulDist_sub hμ₁ hμ₂]
    exact eLpNorm_top_le_sqrt_l1_of_lipschitzWith_one hG_lip hG_int
  have htv : (eVariationOn (ρ₁ - ρ₂) univ).toReal ≤
      (eVariationOn ρ₁ univ).toReal + (eVariationOn ρ₂ univ).toReal := by
    rw [← ENNReal.toReal_add hbv₁ hbv₂]; exact ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hbv₁, hbv₂⟩) (eVariationOn.sub_le (f := ρ₁) (g := ρ₂) (s := univ))
  exact hcs.trans ((mul_le_mul_of_nonneg_left (integral_sq_sub_le_eLpNorm_top_mul_tv hab hρ₁_mem
    hρ₂_mem hρ₁_supp hρ₂_supp hρ₁_int hρ₂_int hρ₁_mass hρ₂_mass hbv₁ hbv₂)
    (sub_nonneg.mpr hab)).trans ((mul_le_mul_of_nonneg_left (mul_le_mul hinf htv
    ENNReal.toReal_nonneg (Real.sqrt_nonneg _)) (sub_nonneg.mpr hab)).trans_eq (by ring)))

/-! ### Wasserstein-1 stability via inter-vehicle gap differences -/

private lemma exists_fin_mem_Ico_grid {N : ℕ} (hN : 0 < N) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    ∃ j : Fin N, z ∈ Ico ((j.val : ℝ) / N) (((j.val : ℝ) + 1) / N) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hk_lt : Nat.floor (z * N) < N := by
    rw [Nat.floor_lt (mul_nonneg hz.1.le hN_pos.le)]
    exact (mul_lt_iff_lt_one_left hN_pos).mpr hz.2
  refine ⟨⟨Nat.floor (z * N), hk_lt⟩, ?_, ?_⟩
  · exact (div_le_iff₀ hN_pos).mpr (Nat.floor_le (mul_nonneg hz.1.le hN_pos.le))
  · exact (lt_div_iff₀ hN_pos).mpr (Nat.lt_floor_add_one (z * N))

private lemma pseudoInverse_eulerianMeasure_eval {N : ℕ} (hN : 0 < N)
    {x : ℝ → Fin (N + 1) → ℝ} {t : ℝ} (hmono : StrictMono (x t)) {j : Fin N} {z : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1) (hj : z ∈ Ico ((j.val : ℝ) / N) (((j.val : ℝ) + 1) / N)) :
    pseudoInverse (eulerianMeasure N x t) z =
      x t j.castSucc + (z - (j.val : ℝ) / N) / discreteDensity N x t j := by
  rw [pseudoInverse_eulerianMeasure_eq hN hmono ⟨hz0, hz1.le⟩,
    indicator_of_notMem (fun hm ↦ hz1.ne (mem_singleton_iff.mp hm)), add_zero]
  rw [Finset.sum_eq_single j (fun k _ hkj ↦ indicator_of_notMem (fun hm ↦ by
    have hle : ∀ {p q : Fin N}, p < q → ((p.val : ℝ) + 1) / N ≤ (q.val : ℝ) / N := fun h ↦
      div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg N)
    rcases lt_or_gt_of_ne hkj with hk | hk <;> linarith [hle hk, hm.1, hm.2, hj.1, hj.2]) _)
    (fun hm ↦ absurd (Finset.mem_univ j) hm), indicator_of_mem hj]

private lemma abs_coord_sub_le_sum_gap_diff {N : ℕ} (a b : Fin (N + 1) → ℝ)
    (hlast : a (Fin.last N) = b (Fin.last N)) (j : Fin (N + 1)) :
    |a j - b j| ≤ ∑ k : Fin N, |(a k.succ - a k.castSucc) - (b k.succ - b k.castSucc)| := by
  induction N with
  | zero =>
    rw [Fin.ext (by omega : j.val = (Fin.last 0).val), hlast, sub_self, abs_zero]
    exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  | succ m ih =>
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · have hi1 := ih (fun r ↦ a r.succ) (fun r ↦ b r.succ) hlast 0
      simp only [Fin.succ_zero_eq_one, Fin.succ_castSucc] at hi1
      have htri : |a 0 - b 0| ≤ |a 1 - a 0 - (b 1 - b 0)| + |a 1 - b 1| := by
        rw [show a 0 - b 0 = -((a 1 - a 0) - (b 1 - b 0)) + (a 1 - b 1) by ring]
        exact (abs_add_le _ _).trans (by rw [abs_neg])
      rw [Fin.sum_univ_succ]; simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero]; linarith
    · have hi := ih (fun r ↦ a r.succ) (fun r ↦ b r.succ) hlast i
      simp only [Fin.succ_castSucc] at hi; rw [Fin.sum_univ_succ]
      exact le_add_of_nonneg_of_le (abs_nonneg _) hi

/-- $1$-Wasserstein stability of Eulerian discrete densities with common leading vehicle position:
$W_1(\rho^{E,N}(t), \tilde{\rho}^{E,N}(t)) \le
  2 \sum_{j=0}^{N-1} |(x_{j+1}(t) - x_j(t)) - (\tilde{x}_{j+1}(t) - \tilde{x}_j(t))|$. -/
theorem wasserstein1_eulerianMeasure_le_two_mul_sum_gap_diff {N : ℕ} (hN : 0 < N)
    {x xTilde : ℝ → Fin (N + 1) → ℝ} {t : ℝ}
    (hx : IsInitialVehicleConfig N (x t)) (hxTilde : IsInitialVehicleConfig N (xTilde t))
    (hlast : x t (Fin.last N) = xTilde t (Fin.last N)) :
    wasserstein1 (eulerianMeasure N x t) (eulerianMeasure N xTilde t) ≤
      2 * ∑ j : Fin N,
        |(x t j.succ - x t j.castSucc) - (xTilde t j.succ - xTilde t j.castSucc)| := by
  have hmono := hx.strictMono hN; have hmonoT := hxTilde.strictMono hN
  let S := ∑ k : Fin N, |(x t k.succ - x t k.castSucc) - (xTilde t k.succ - xTilde t k.castSucc)|
  change _ ≤ 2 * S
  rw [wasserstein1_eq_setIntegral_abs_pseudoInverse_sub
      (isCompactProbMeasure_eulerianMeasure hN x t hmono)
      (isCompactProbMeasure_eulerianMeasure hN xTilde t hmonoT),
    ← setIntegral_congr_set Ioo_ae_eq_Icc]
  have hpt : ∀ z ∈ Ioo (0 : ℝ) 1, |pseudoInverse (eulerianMeasure N x t) z -
      pseudoInverse (eulerianMeasure N xTilde t) z| ≤ 2 * S := fun z hz ↦ by
    obtain ⟨j, hj⟩ := exists_fin_mem_Ico_grid hN hz
    rw [pseudoInverse_eulerianMeasure_eval hN hmono hz.1 hz.2 hj,
      pseudoInverse_eulerianMeasure_eval hN hmonoT hz.1 hz.2 hj]
    let α := (z - (j.val : ℝ) / N) * N
    have hα0 : 0 ≤ α := mul_nonneg (sub_nonneg.mpr hj.1) (Nat.cast_nonneg N)
    have hα1 : α ≤ 1 := (mul_le_mul_of_nonneg_right
      (by linarith [hj.2, show ((j.val : ℝ) + 1) / N = (j.val : ℝ) / N + (1 : ℝ) / N by ring])
      (Nat.cast_nonneg N)).trans_eq (one_div_mul_cancel (Nat.cast_ne_zero.mpr hN.ne'))
    have hdiv : ∀ (u : ℝ → Fin (N + 1) → ℝ),
        (z - (j.val : ℝ) / N) / discreteDensity N u t j = α * (u t j.succ - u t j.castSucc) :=
      fun u ↦ by
        rw [div_eq_mul_one_div, ← invDiscreteDensity_eq_one_div_discreteDensity,
          invDiscreteDensity_eq_mul_sub]
        dsimp [α]; ring
    rw [hdiv x, hdiv xTilde, show (x t j.castSucc + α * (x t j.succ - x t j.castSucc)) -
        (xTilde t j.castSucc + α * (xTilde t j.succ - xTilde t j.castSucc)) =
        (1 - α) * (x t j.castSucc - xTilde t j.castSucc) +
          α * (x t j.succ - xTilde t j.succ) by ring]
    have hbd : |(1 - α) * (x t j.castSucc - xTilde t j.castSucc) +
          α * (x t j.succ - xTilde t j.succ)| ≤
        (1 - α) * |x t j.castSucc - xTilde t j.castSucc| +
          α * |x t j.succ - xTilde t j.succ| := (abs_add_le _ _).trans_eq (by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hα1), abs_of_nonneg hα0])
    have hbd2 := add_le_add
      (mul_le_mul_of_nonneg_left (abs_coord_sub_le_sum_gap_diff _ _ hlast j.castSucc)
        (sub_nonneg.mpr hα1))
      (mul_le_mul_of_nonneg_left (abs_coord_sub_le_sum_gap_diff _ _ hlast j.succ) hα0)
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hint : IntegrableOn (fun z ↦ |pseudoInverse (eulerianMeasure N x t) z -
      pseudoInverse (eulerianMeasure N xTilde t) z|) (Ioo (0 : ℝ) 1) volume := by
    have hmeas : AEStronglyMeasurable (fun z ↦ |pseudoInverse (eulerianMeasure N x t) z -
        pseudoInverse (eulerianMeasure N xTilde t) z|) (volume.restrict (Ioo (0 : ℝ) 1)) := by
      simp_rw [pseudoInverse_eq_quantile, ← Real.norm_eq_abs]
      exact (((Measure.measurable_quantile _).sub
        (Measure.measurable_quantile _)).aestronglyMeasurable).norm
    refine Integrable.mono' (integrableOn_const (C := 2 * S) (by simp [Real.volume_Ioo])) hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    rw [Real.norm_eq_abs, abs_abs]; exact hpt z hz
  exact (setIntegral_mono_on hint (integrableOn_const (C := 2 * S) (by simp [Real.volume_Ioo]))
    measurableSet_Ioo hpt).trans_eq (by simp [Real.volume_real_Ioo])

end Papers.arxiv_2403_11526
