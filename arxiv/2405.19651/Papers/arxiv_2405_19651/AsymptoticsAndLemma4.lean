module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiehong Zhao, Zhen-Hang Yang, "Absolutely
   monotonic functions related to the asymptotic formula for the complete elliptic integral of
   the first kind", arXiv:2405.19651, https://arxiv.org/abs/2405.19651. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19651.SeriesCriteria
public import TauCeti.Analysis.CompletelyMonotone.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Asymptotic
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Refined Boundary Asymptotics, Petrović's Inequality, `₂F₁` at `1/2`, and Lemma 4

Analytical tools for Sections 3–4 of `arXiv:2405.19651v1`:
1. Boundary limits for `K(r)` and `exp(K(√x))` (`tendsto_legendreK_sub_log_div_sqrt_nhdsLT_one`,
   `tendsto_exp_legendreK_sub_four_div_sqrt_nhdsLT_one`).
2. Petrović's inequality:
   `petrovic_{le,lt}_of_{convexOn,strictConvexOn}[_Ici]`.
3. Hypergeometric formula at `1/2`:
   `ordinaryHypergeometric_{one_sub,half_half_one,half_half_two}_at_half`.
4. Lemma 4 for `symQuot`: integral tower, smoothness, convexity/concavity, and
   CM/AM on `(c - R, c + R)` and `ℝ`.

Source: `main.tex`. Errata: none.
-/

namespace Papers.arxiv_2405_19651

open Filter MeasureTheory Real Set TauCeti.Real
open scoped ContDiff Interval Topology

public section

/-! ### 1. Refined Boundary Asymptotics for `K(r)` and `exp(K(√x))` -/

private lemma sin_nonneg_le_one_of_Icc {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    0 ≤ Real.sin θ ∧ Real.sin θ ≤ 1 :=
  ⟨Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos]), Real.sin_le_one θ⟩

private lemma integral_mul_sin_mul_legendreF_integrand {k : ℝ} (hk : k ^ 2 < 1) :
    ∫ θ in (0 : ℝ)..Real.pi / 2,
        k * Real.sin θ * (1 - k ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) =
      Real.log (1 + k) - Real.log (Real.sqrt (1 - k ^ 2)) := by
  have hderiv (θ : ℝ) : HasDerivAt
      (fun θ ↦ -Real.log (k * Real.cos θ + Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)))
      (k * Real.sin θ * (1 - k ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ)) θ := by
    have hΔ : 0 < 1 - k ^ 2 * Real.sin θ ^ 2 := by
      nlinarith [Real.sin_sq_le_one θ, sq_nonneg k, sq_nonneg (Real.sin θ)]
    have hu : 0 < k * Real.cos θ + Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) := by
      nlinarith [Real.sin_sq_add_cos_sq θ, Real.sqrt_pos.mpr hΔ, Real.sq_sqrt hΔ.le,
        sq_nonneg (k * Real.cos θ + Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))]
    have hΔ' : HasDerivAt (fun θ ↦ 1 - k ^ 2 * Real.sin θ ^ 2)
        (-(k ^ 2 * (2 * Real.sin θ * Real.cos θ))) θ := by
      simpa using (((Real.hasDerivAt_sin θ).pow 2).const_mul (k ^ 2)).const_sub 1
    refine ((((Real.hasDerivAt_cos θ).const_mul k).add
      ((Real.hasDerivAt_sqrt hΔ.ne').comp θ hΔ')).log hu.ne' |>.neg).congr_deriv ?_
    simp only [Pi.add_apply, Function.comp_apply]
    rw [TauCeti.Real.legendreF_integrand_eq_inv_sqrt]; field_simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hderiv θ)
    (((continuous_const.mul Real.continuous_sin).mul
      (TauCeti.Real.continuous_legendreF_integrand hk)).intervalIntegrable _ _)]
  simp [add_comm, sub_eq_add_neg]

private lemma cos_div_one_add_sin_eq_sqrt {θ : ℝ} (hθ : θ ∈ Ι (0 : ℝ) (Real.pi / 2)) :
    Real.cos θ / (1 + Real.sin θ) = Real.sqrt ((1 - Real.sin θ) / (1 + Real.sin θ)) := by
  rw [uIoc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
  have hs0 := (sin_nonneg_le_one_of_Icc (Ioc_subset_Icc_self hθ)).1
  have hc0 : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have h1p : 0 < 1 + Real.sin θ := by linarith
  have hc : Real.cos θ = Real.sqrt (1 - Real.sin θ) * Real.sqrt (1 + Real.sin θ) := by
    rw [← Real.sqrt_mul (by linarith [Real.sin_le_one θ]),
      show (1 - Real.sin θ) * (1 + Real.sin θ) = Real.cos θ ^ 2 by
        nlinarith [Real.sin_sq_add_cos_sq θ], Real.sqrt_sq hc0]
  rw [Real.sqrt_div (by linarith [Real.sin_le_one θ]), hc]
  field_simp [(Real.sqrt_pos.mpr h1p).ne']; rw [Real.sq_sqrt h1p.le]

private lemma legendreK_sub_log_eq_integral_add {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    (legendreK k - Real.log (4 / Real.sqrt (1 - k ^ 2))) / Real.sqrt (1 - k ^ 2) =
      (Real.log (1 + k) - Real.log 2) / Real.sqrt (1 - k ^ 2) +
        ∫ θ in (0 : ℝ)..Real.pi / 2,
          (Real.sqrt ((1 - k * Real.sin θ) / (1 + k * Real.sin θ)) -
            Real.sqrt ((1 - Real.sin θ) / (1 + Real.sin θ))) / Real.sqrt (1 - k ^ 2) := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hden : Real.sqrt (1 - k ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hpi : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hpos_sin : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2), 0 < 1 + Real.sin θ := fun θ hθ ↦ by
    rw [uIcc_of_le hpi] at hθ; linarith [(sin_nonneg_le_one_of_Icc hθ).1]
  have hint1 : IntervalIntegrable
      (fun θ ↦ Real.sqrt ((1 - k * Real.sin θ) / (1 + k * Real.sin θ))) volume 0 (Real.pi / 2) :=
    (Continuous.sqrt (Continuous.div (by fun_prop) (by fun_prop) fun θ ↦ by
      nlinarith [abs_le.mp (Real.abs_sin_le_one θ)])).intervalIntegrable _ _
  have hcos_int : IntervalIntegrable (fun θ ↦ Real.cos θ / (1 + Real.sin θ)) volume 0
      (Real.pi / 2) := ContinuousOn.intervalIntegrable
    (Real.continuous_cos.continuousOn.div (by fun_prop) fun θ hθ ↦ (hpos_sin θ hθ).ne')
  have hint2 : IntervalIntegrable
      (fun θ ↦ Real.sqrt ((1 - Real.sin θ) / (1 + Real.sin θ))) volume 0 (Real.pi / 2) :=
    hcos_int.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2
      (Filter.Eventually.of_forall fun _ ↦ cos_div_one_add_sin_eq_sqrt))
  have hsplit : legendreK k = (∫ θ in (0 : ℝ)..Real.pi / 2,
      Real.sqrt ((1 - k * Real.sin θ) / (1 + k * Real.sin θ))) + ∫ θ in (0 : ℝ)..Real.pi / 2,
        k * Real.sin θ * (1 - k ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) := by
    have hint_sin : IntervalIntegrable (fun θ ↦ k * Real.sin θ *
        (1 - k ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ)) volume 0 (Real.pi / 2) :=
      ((continuous_const.mul Real.continuous_sin).mul
        (TauCeti.Real.continuous_legendreF_integrand hk2)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add hint1 hint_sin, TauCeti.Real.legendreK_def,
      TauCeti.Real.legendreF_def]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun θ _ ↦ ?_)
    have h1 : (1 - k * Real.sin θ) * (1 - k ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) =
        Real.sqrt ((1 - k * Real.sin θ) / (1 + k * Real.sin θ)) := by
      rw [show k ^ 2 * Real.sin θ ^ 2 = (k * Real.sin θ) ^ 2 by ring,
        Real.one_sub_mul_one_sub_sq_rpow_neg_one_div_two,
        Real.sqrt_div (by nlinarith [abs_le.mp (Real.abs_sin_le_one θ)])]
    rw [← h1]; ring
  have hlog2 : Real.log 2 =
      ∫ θ in (0 : ℝ)..Real.pi / 2, Real.sqrt ((1 - Real.sin θ) / (1 + Real.sin θ)) := by
    rw [intervalIntegral.integral_congr_ae
      (Filter.Eventually.of_forall fun _ hθ ↦ (cos_div_one_add_sin_eq_sqrt hθ).symm),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ ↦ Real.log (1 + Real.sin θ))
        (fun θ hθ ↦ by simpa using ((Real.hasDerivAt_sin θ).const_add 1).log (hpos_sin θ hθ).ne')
        hcos_int]; norm_num
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub hint1 hint2, ← hlog2, hsplit,
    integral_mul_sin_mul_legendreF_integrand hk2, Real.log_div (by norm_num) hden,
    show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul two_ne_zero two_ne_zero]
  field_simp [hden]; ring

private lemma sqrt_ratio_sub_bounds {k θ : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1)
    (hθ : θ ∈ Ioc (0 : ℝ) (Real.pi / 2)) :
    let A := (1 - k * Real.sin θ) / (1 + k * Real.sin θ)
    let B := (1 - Real.sin θ) / (1 + Real.sin θ)
    0 ≤ Real.sqrt A - Real.sqrt B ∧
      (Real.sqrt A - Real.sqrt B) / Real.sqrt (1 - k ^ 2) ≤ Real.sqrt 2 ∧
      (0 < B → (Real.sqrt A - Real.sqrt B) / Real.sqrt (1 - k ^ 2) ≤
        2 * Real.sqrt (1 - k) / Real.sqrt B) := by
  intro A B
  obtain ⟨hs0, hs1⟩ := sin_nonneg_le_one_of_Icc (Ioc_subset_Icc_self hθ)
  have hB0 : 0 ≤ B := div_nonneg (by linarith) (by linarith)
  have h1ks : 0 < 1 + k * Real.sin θ := by nlinarith [hk.1]
  have h1s : 0 < 1 + Real.sin θ := by linarith
  have hAB_eq : A - B = 2 * (1 - k) * Real.sin θ / ((1 + k * Real.sin θ) * (1 + Real.sin θ)) := by
    simp only [A, B]; field_simp [h1ks.ne', h1s.ne']; ring
  have hBA : B ≤ A :=
    sub_nonneg.mp (hAB_eq ▸ div_nonneg (by nlinarith [hk.2]) (mul_pos h1ks h1s).le)
  have hAB_le : A - B ≤ 2 * (1 - k) := by
    rw [hAB_eq, div_le_iff₀ (mul_pos h1ks h1s)]
    have hprod_ge : 1 ≤ (1 + k * Real.sin θ) * (1 + Real.sin θ) := by nlinarith [hk.1.le, hs0]
    nlinarith [hk.2, hs1, hprod_ge]
  have h1k : 0 < 1 - k := sub_pos.mpr hk.2
  have h1pk : 0 < 1 + k := by linarith [hk.1]
  have hdenom : 0 < Real.sqrt (1 - k ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hk.1, hk.2])
  have hsq_diff : Real.sqrt A - Real.sqrt B ≤ Real.sqrt (A - B) := Real.le_sqrt_of_sq_le (by
    nlinarith [Real.sqrt_nonneg B, Real.sqrt_le_sqrt hBA, Real.sq_sqrt hB0,
      Real.sq_sqrt (hB0.trans hBA)])
  refine ⟨sub_nonneg.mpr (Real.sqrt_le_sqrt hBA), ?_, fun hB_pos ↦ ?_⟩
  · refine (div_le_div_of_nonneg_right
      (hsq_diff.trans (Real.sqrt_le_sqrt hAB_le)) hdenom.le).trans ?_
    rw [← Real.sqrt_div (by linarith), show 2 * (1 - k) / (1 - k ^ 2) = 2 / (1 + k) by
      field_simp [(by nlinarith [hk.1, hk.2] : 1 - k ^ 2 ≠ 0), h1pk.ne']; ring]
    exact Real.sqrt_le_sqrt (by rw [div_le_iff₀ h1pk]; linarith [hk.1])
  · have hmul : (Real.sqrt A - Real.sqrt B) * (Real.sqrt A + Real.sqrt B) = A - B := by
      rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (hB0.trans hBA), Real.sq_sqrt hB0]
    have hsum_pos : 0 < Real.sqrt A + Real.sqrt B := by
      linarith [Real.sqrt_nonneg A, Real.sqrt_pos.mpr hB_pos]
    have hle : (A - B) / ((Real.sqrt A + Real.sqrt B) * Real.sqrt (1 - k ^ 2)) ≤
        (2 * (1 - k)) / (Real.sqrt B * Real.sqrt (1 - k)) := by
      refine div_le_div₀ (by linarith) hAB_le (by positivity) ?_
      rw [show 1 - k ^ 2 = (1 - k) * (1 + k) by ring, Real.sqrt_mul h1k.le]
      exact mul_le_mul (by linarith [Real.sqrt_nonneg A]) (le_mul_of_one_le_right
        (Real.sqrt_nonneg _) (Real.one_le_sqrt.mpr (by linarith [hk.1]))) (by positivity)
        (by positivity)
    rw [eq_div_of_mul_eq hsum_pos.ne' hmul, div_div]; refine hle.trans_eq ?_
    field_simp [(Real.sqrt_pos.mpr hB_pos).ne', (Real.sqrt_pos.mpr h1k).ne']
    rw [Real.sq_sqrt h1k.le]

/-- **Refined logarithmic asymptotic for `K(k)`**:
`(K(k) - ln(4 / √(1 - k²))) / √(1 - k²) → 0` as `k → 1⁻`. -/
theorem tendsto_legendreK_sub_log_div_sqrt_nhdsLT_one :
    Tendsto (fun k : ℝ ↦
        (legendreK k - Real.log (4 / Real.sqrt (1 - k ^ 2))) / Real.sqrt (1 - k ^ 2))
      (𝓝[<] 1) (𝓝 0) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT one_pos
  have hlog_part :
      Tendsto (fun k : ℝ ↦ (Real.log (1 + k) - Real.log 2) / Real.sqrt (1 - k ^ 2))
        (𝓝[<] 1) (𝓝 0) := by
    have hderiv : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / 2) 1 := by
      simpa [one_add_one_eq_two] using ((hasDerivAt_id (1 : ℝ)).const_add 1).log (by norm_num)
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left (nhdsLT_le_nhdsNE (1 : ℝ))
    have hfac : Tendsto (fun k : ℝ ↦ (k - 1) / Real.sqrt (1 - k ^ 2)) (𝓝[<] 1) (𝓝 0) := by
      have hc : ContinuousAt (fun k : ℝ ↦ -Real.sqrt ((1 - k) / (1 + k))) 1 :=
        (ContinuousAt.sqrt (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))).neg
      refine (by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds :
        Tendsto (fun k : ℝ ↦ -Real.sqrt ((1 - k) / (1 + k))) (𝓝[<] 1) (𝓝 0)).congr' ?_
      filter_upwards [hmem] with k hk
      have h1k : 0 < 1 - k := sub_pos.mpr hk.2
      rw [Real.sqrt_div h1k.le, show 1 - k ^ 2 = (1 - k) * (1 + k) by ring, Real.sqrt_mul h1k.le]
      field_simp [(Real.sqrt_pos.mpr h1k).ne', (Real.sqrt_pos.mpr (by linarith [hk.1])).ne']
      rw [Real.sq_sqrt h1k.le]; ring
    refine (by simpa using hslope.mul hfac : Tendsto (fun k : ℝ ↦
      slope (fun t ↦ Real.log (1 + t)) 1 k * ((k - 1) / Real.sqrt (1 - k ^ 2)))
      (𝓝[<] 1) (𝓝 0)).congr' ?_
    filter_upwards [hmem] with k hk
    rw [slope_def_field, one_add_one_eq_two]; field_simp [sub_ne_zero.mpr hk.2.ne]
  have hint_part :
      Tendsto (fun k : ℝ ↦ ∫ θ in (0 : ℝ)..Real.pi / 2,
          (Real.sqrt ((1 - k * Real.sin θ) / (1 + k * Real.sin θ)) -
            Real.sqrt ((1 - Real.sin θ) / (1 + Real.sin θ))) / Real.sqrt (1 - k ^ 2))
        (𝓝[<] 1) (𝓝 0) := by
    have hpi : (0 : ℝ) ≤ Real.pi / 2 := by positivity
    nth_rw 2 [← intervalIntegral.integral_zero (μ := volume) (a := (0 : ℝ)) (b := Real.pi / 2)]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ Real.sqrt 2) ?_ ?_ _root_.intervalIntegrable_const ?_
    · filter_upwards [hmem] with k hk
      refine ContinuousOn.aestronglyMeasurable (ContinuousOn.div (ContinuousOn.sub
        (ContinuousOn.sqrt (ContinuousOn.div (by fun_prop) (by fun_prop) fun θ _ ↦ by
          nlinarith [abs_le.mp (Real.abs_sin_le_one θ), hk.1, hk.2]))
        (ContinuousOn.sqrt (ContinuousOn.div (by fun_prop) (by fun_prop) fun θ hθ ↦ by
          rw [uIoc_of_le hpi] at hθ
          linarith [(sin_nonneg_le_one_of_Icc (Ioc_subset_Icc_self hθ)).1])))
        continuousOn_const fun _ _ ↦ (Real.sqrt_pos.mpr (by nlinarith [hk.1, hk.2])).ne')
        measurableSet_uIoc
    · filter_upwards [hmem] with k hk
      refine ae_of_all _ fun θ hθ ↦ ?_
      rw [uIoc_of_le hpi] at hθ; obtain ⟨hnn, hle, _⟩ := sqrt_ratio_sub_bounds hk hθ
      rwa [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnn (Real.sqrt_nonneg _))]
    · filter_upwards [(show ∀ᵐ θ ∂volume, θ ≠ Real.pi / 2 by simp [ae_iff])] with θ hθ_ne hθ
      rw [uIoc_of_le hpi] at hθ
      have hcos := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hθ.1, Real.pi_pos], lt_of_le_of_ne hθ.2 hθ_ne⟩
      have hs_lt : Real.sin θ < 1 := by nlinarith [Real.sin_sq_add_cos_sq θ, sq_pos_of_pos hcos]
      have hs0 := (sin_nonneg_le_one_of_Icc (Ioc_subset_Icc_self hθ)).1
      have hB_pos : 0 < (1 - Real.sin θ) / (1 + Real.sin θ) := div_pos (by linarith) (by linarith)
      have hc : ContinuousAt (fun k : ℝ ↦
          2 * Real.sqrt (1 - k) / Real.sqrt ((1 - Real.sin θ) / (1 + Real.sin θ))) 1 :=
        ContinuousAt.div (ContinuousAt.const_mul (ContinuousAt.sqrt (by fun_prop)) _)
          continuousAt_const (Real.sqrt_pos.mpr hB_pos).ne'
      exact tendsto_const_nhds.squeeze' (by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [hmem] with k hk
            exact div_nonneg (sqrt_ratio_sub_bounds hk hθ).1 (Real.sqrt_nonneg _))
        (by filter_upwards [hmem] with k hk
            exact (sqrt_ratio_sub_bounds hk hθ).2.2 hB_pos)
  refine (by simpa using hlog_part.add hint_part : Tendsto (fun k : ℝ ↦
      (Real.log (1 + k) - Real.log 2) / Real.sqrt (1 - k ^ 2) +
        ∫ θ in (0 : ℝ)..Real.pi / 2,
          (Real.sqrt ((1 - k * Real.sin θ) / (1 + k * Real.sin θ)) -
            Real.sqrt ((1 - Real.sin θ) / (1 + Real.sin θ))) / Real.sqrt (1 - k ^ 2))
      (𝓝[<] 1) (𝓝 0)).congr' ?_
  filter_upwards [hmem] with k hk; exact (legendreK_sub_log_eq_integral_add hk.1 hk.2).symm

/-- Boundary limit `exp(K(√x)) - 4 / √(1 - x) → 0` as `x → 1⁻` (used in Proposition 2). -/
theorem tendsto_exp_legendreK_sub_four_div_sqrt_nhdsLT_one :
    Tendsto (fun x : ℝ ↦ Real.exp (legendreK (Real.sqrt x)) - 4 / Real.sqrt (1 - x))
      (𝓝[<] 1) (𝓝 0) := by
  have hsqrt : Tendsto Real.sqrt (𝓝[<] (1 : ℝ)) (𝓝[<] 1) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using (Real.continuous_sqrt.tendsto 1).mono_left nhdsWithin_le_nhds,
      by filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
         exact (Real.sqrt_lt_sqrt hx.1.le hx.2).trans_eq Real.sqrt_one⟩
  let Δ : ℝ → ℝ := fun k ↦ legendreK k - Real.log (4 / Real.sqrt (1 - k ^ 2))
  let q : ℝ → ℝ := Function.update (fun u : ℝ ↦ (Real.exp u - 1) / u) 0 1
  have hΔ : Tendsto (fun x : ℝ ↦ Δ (Real.sqrt x)) (𝓝[<] 1) (𝓝 0) :=
    TauCeti.Real.tendsto_legendreK_sub_log_nhdsLT_one.comp hsqrt
  have hΔ_div : Tendsto (fun x : ℝ ↦ Δ (Real.sqrt x) / Real.sqrt (1 - x)) (𝓝[<] 1) (𝓝 0) := by
    refine (tendsto_legendreK_sub_log_div_sqrt_nhdsLT_one.comp hsqrt).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx; simp [Δ, Real.sq_sqrt hx.1.le]
  have hq_lim : Tendsto (fun x : ℝ ↦ q (Δ (Real.sqrt x))) (𝓝[<] 1) (𝓝 1) :=
    ((by simpa [q] using (Real.hasDerivAt_exp 0).continuousAt_div : ContinuousAt q 0).tendsto.comp
      hΔ).trans_eq (by simp [q])
  refine (by simpa using (hΔ_div.const_mul 4).mul hq_lim : Tendsto
      (fun x : ℝ ↦ 4 * (Δ (Real.sqrt x) / Real.sqrt (1 - x)) * q (Δ (Real.sqrt x)))
      (𝓝[<] 1) (𝓝 0)).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
  have hlog : Real.exp (Real.log (4 / Real.sqrt (1 - x))) = 4 / Real.sqrt (1 - x) :=
    Real.exp_log (div_pos (by norm_num) (Real.sqrt_pos.mpr (sub_pos.mpr hx.2)))
  have hK : legendreK (Real.sqrt x) = Real.log (4 / Real.sqrt (1 - x)) + Δ (Real.sqrt x) := by
    simp only [Δ, Real.sq_sqrt hx.1.le]; ring
  have hq_eq : Real.exp (Δ (Real.sqrt x)) - 1 = Δ (Real.sqrt x) * q (Δ (Real.sqrt x)) := by
    by_cases h0 : Δ (Real.sqrt x) = 0 <;> simp [q, h0, mul_div_cancel₀]
  rw [hK, Real.exp_add, hlog]; linear_combination -4 / Real.sqrt (1 - x) * hq_eq

/-! ### 2. Petrović's Inequality -/

private lemma petrovic_comb {x y : ℝ} (h : x + y ≠ 0) :
    (y / (x + y)) • (0 : ℝ) + (x / (x + y)) • (x + y) = x := by
  simp only [smul_eq_mul, mul_zero, zero_add]; field_simp [h]

private lemma petrovic_rhs_eq (f : ℝ → ℝ) {x y : ℝ} (hsum : y / (x + y) + x / (x + y) = 1) :
    (y / (x + y) * f 0 + x / (x + y) * f (x + y)) +
      (x / (x + y) * f 0 + y / (x + y) * f (x + y)) = f 0 + f (x + y) := by
  linear_combination (f 0 + f (x + y)) * hsum

/-- **Petrović's inequality** on `[0, R)`. -/
theorem petrovic_le_of_convexOn {f : ℝ → ℝ} {R x y : ℝ} (hf : ConvexOn ℝ (Ico 0 R) f)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y < R) : f x + f y ≤ f 0 + f (x + y) := by
  rcases eq_or_lt_of_le hx with rfl | _; · simp
  rcases eq_or_lt_of_le hy with rfl | _; · simp [add_comm]
  have hxy_pos : 0 < x + y := by linarith
  have hsum : y / (x + y) + x / (x + y) = 1 := by field_simp [hxy_pos.ne']; ring
  have h1 := hf.2 ⟨le_rfl, by linarith⟩ ⟨by linarith, hxy⟩ (by positivity) (by positivity) hsum
  have h2 := hf.2 ⟨le_rfl, by linarith⟩ ⟨by linarith, hxy⟩ (by positivity) (by positivity)
    ((add_comm (x / (x + y)) (y / (x + y))).trans hsum)
  rw [petrovic_comb hxy_pos.ne', smul_eq_mul, smul_eq_mul] at h1
  rw [show x + y = y + x from add_comm _ _, petrovic_comb (add_comm x y ▸ hxy_pos.ne'),
    add_comm y x, smul_eq_mul, smul_eq_mul] at h2
  linarith [petrovic_rhs_eq f hsum]

/-- Global **Petrović's inequality** on `[0, ∞)`. -/
theorem petrovic_le_of_convexOn_Ici {f : ℝ → ℝ} {x y : ℝ} (hf : ConvexOn ℝ (Ici 0) f)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : f x + f y ≤ f 0 + f (x + y) :=
  petrovic_le_of_convexOn (hf.subset Ico_subset_Ici_self (convex_Ico 0 (x + y + 1)))
    hx hy (by linarith)

/-- Strict **Petrović's inequality** on `[0, R)`. -/
theorem petrovic_lt_of_strictConvexOn {f : ℝ → ℝ} {R x y : ℝ}
    (hf : StrictConvexOn ℝ (Ico 0 R) f) (hx : 0 < x) (hy : 0 < y) (hxy : x + y < R) :
    f x + f y < f 0 + f (x + y) := by
  have hxy_pos : 0 < x + y := by linarith
  have hsum : y / (x + y) + x / (x + y) = 1 := by field_simp [hxy_pos.ne']; ring
  have h1 := hf.2 ⟨le_rfl, by linarith⟩ ⟨by linarith, hxy⟩ hxy_pos.ne (by positivity)
    (by positivity) hsum
  have h2 := hf.2 ⟨le_rfl, by linarith⟩ ⟨by linarith, hxy⟩ hxy_pos.ne (by positivity)
    (by positivity) ((add_comm (x / (x + y)) (y / (x + y))).trans hsum)
  rw [petrovic_comb hxy_pos.ne', smul_eq_mul, smul_eq_mul] at h1
  rw [show x + y = y + x from add_comm _ _, petrovic_comb (add_comm x y ▸ hxy_pos.ne'),
    add_comm y x, smul_eq_mul, smul_eq_mul] at h2
  linarith [petrovic_rhs_eq f hsum]

/-- Global strict **Petrović's inequality** on `[0, ∞)`. -/
theorem petrovic_lt_of_strictConvexOn_Ici {f : ℝ → ℝ} {x y : ℝ}
    (hf : StrictConvexOn ℝ (Ici 0) f) (hx : 0 < x) (hy : 0 < y) :
    f x + f y < f 0 + f (x + y) :=
  petrovic_lt_of_strictConvexOn (hf.subset Ico_subset_Ici_self (convex_Ico 0 (x + y + 1)))
    hx hy (by linarith)

/-! ### 3. Hypergeometric Formula at `x = 1 / 2` -/

private lemma integral_rpow_mul_one_sub_sq_rpow {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ u in (0 : ℝ)..1, u ^ (2 * α - 1) * (1 - u ^ 2) ^ (β - 1) =
      ProbabilityTheory.beta α β / 2 := by
  have h := integral_image_eq_integral_abs_deriv_smul
    (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) 1))
    (fun u hu ↦ (Real.hasDerivAt_rpow_const (Or.inl hu.1.ne')).hasDerivWithinAt)
    ((Real.rpow_left_injOn two_ne_zero).mono fun _ hu ↦ hu.1.le)
    (fun v : ℝ ↦ v ^ (α - 1) * (1 - v) ^ (β - 1))
  rw [Real.image_rpow_Ioo_zero_one two_pos, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow hα hβ] at h
  have hleft : ∫ u in Ioo (0 : ℝ) 1, |2 * u ^ ((2 : ℝ) - 1)| •
        ((u ^ (2 : ℝ)) ^ (α - 1) * (1 - u ^ (2 : ℝ)) ^ (β - 1)) =
      2 * ∫ u in (0 : ℝ)..1, u ^ (2 * α - 1) * (1 - u ^ 2) ^ (β - 1) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hrpow : u * u ^ (2 * α - 2) = u ^ (2 * α - 1) := by
      nth_rw 1 [← Real.rpow_one u]
      rw [← Real.rpow_add hu.1, show 1 + (2 * α - 2) = 2 * α - 1 by ring]
    rw [smul_eq_mul, abs_of_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg hu.1.le _)),
      ← Real.rpow_mul hu.1.le, Real.rpow_two, show 2 * (α - 1) = 2 * α - 2 by ring,
      show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    linear_combination 2 * (1 - u ^ 2) ^ (β - 1) * hrpow
  linarith

/-- **Formula**: for `0 < a` and `a < b`,
`F(a, 1 - a; b; 1 / 2) = 2^(1 - b) * √π * Γ(b) / (Γ((a + b) / 2) * Γ((1 + b - a) / 2))`. -/
theorem ordinaryHypergeometric_one_sub_at_half {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ordinaryHypergeometric a (1 - a) b (1 / 2) =
      2 ^ (1 - b) * Real.sqrt Real.pi * Real.Gamma b /
        (Real.Gamma ((a + b) / 2) * Real.Gamma ((1 + b - a) / 2)) := by
  have hba : 0 < (b - a) / 2 := by linarith
  have hint_eq : ∫ t in (0 : ℝ)..1,
      t ^ (a - 1) * (1 - t) ^ (b - a - 1) * (1 - (1 / 2) * t) ^ (-(1 - a)) =
      (1 / 2 : ℝ) ^ (a - 1) *
        ∫ u in (0 : ℝ)..1, u ^ (2 * ((b - a) / 2) - 1) * (1 - u ^ 2) ^ (a - 1) := by
    have hcomp := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ (1 / 2 : ℝ) ^ (a - 1) *
      (u ^ (2 * ((b - a) / 2) - 1) * (1 - u ^ 2) ^ (a - 1))) 1 (a := 0) (b := 1)
    simp only [sub_zero, sub_self] at hcomp
    rw [← intervalIntegral.integral_const_mul, ← hcomp]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
    rw [uIoc_of_le zero_le_one] at ht
    rw [show -(1 - a) = a - 1 by ring, show b - a - 1 = 2 * ((b - a) / 2) - 1 by ring]
    have h1 : t ^ (a - 1) * (1 - (1 / 2) * t) ^ (a - 1) =
        (1 / 2 : ℝ) ^ (a - 1) * (1 - (1 - t) ^ 2) ^ (a - 1) := by
      rw [← Real.mul_rpow ht.1.le (by linarith [ht.2]),
        show t * (1 - (1 / 2 : ℝ) * t) = (1 / 2 : ℝ) * (1 - (1 - t) ^ 2) by ring,
        Real.mul_rpow (by norm_num) (by nlinarith [ht.1.le, ht.2])]
    linear_combination (1 - t) ^ (2 * ((b - a) / 2) - 1) * h1
  rw [Real.ordinaryHypergeometric_eq_euler_integral (1 - a) ha hab (by norm_num), hint_eq,
    integral_rpow_mul_one_sub_sq_rpow hba ha, ProbabilityTheory.beta,
    show (b - a) / 2 + a = (a + b) / 2 by ring]
  have hdup := Real.Gamma_two_mul_eq ((b - a) / 2)
  rw [show 2 * ((b - a) / 2) = b - a by ring,
    show (b - a) / 2 + 1 / 2 = (1 + b - a) / 2 by ring, Real.Gamma_one_half_eq] at hdup
  have hpow : (2 : ℝ) ^ (b - a - 1) * 2 ^ (a - 1) * 2 ^ (1 - b) * 2 = 1 := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
      show b - a - 1 + (a - 1) + (1 - b) = -1 by ring, Real.rpow_neg_one]; norm_num
  rw [hdup, one_div, Real.inv_rpow two_pos.le]
  field_simp [(Real.Gamma_pos_of_pos ha).ne', (Real.Gamma_pos_of_pos hba).ne',
    (Real.Gamma_pos_of_pos (by linarith : 0 < (a + b) / 2)).ne',
    (Real.Gamma_pos_of_pos (by linarith : 0 < (1 + b - a) / 2)).ne',
    (Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.rpow_pos_of_pos two_pos _).ne']
  linear_combination -Real.Gamma b * hpow

private lemma gamma_one_fourth_mul_gamma_three_fourths_sq :
    (Real.Gamma (1 / 4 : ℝ) * Real.Gamma (3 / 4 : ℝ)) ^ 2 = 2 * Real.pi ^ 2 := by
  have h := Real.Gamma_mul_Gamma_one_sub (1 / 4 : ℝ)
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring,
    Real.sin_pi_div_four] at h
  rw [h, div_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring

private lemma pi_rpow_three_halves : Real.pi ^ (3 / 2 : ℝ) = Real.pi * Real.sqrt Real.pi := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_one,
    Real.sqrt_eq_rpow]

/-- Explicit evaluation `F(1/2, 1/2; 1; 1/2) = Γ(1/4)² / (2 π^(3/2))`. -/
theorem ordinaryHypergeometric_half_half_one_at_half :
    ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 (1 / 2) =
      Real.Gamma (1 / 4) ^ 2 / (2 * Real.pi ^ (3 / 2 : ℝ)) := by
  have h := ordinaryHypergeometric_one_sub_at_half (a := (1 / 2 : ℝ)) (b := 1)
    (by norm_num) (by norm_num)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show ((1 / 2 : ℝ) + 1) / 2 = 3 / 4 by norm_num,
    show (1 + 1 - (1 / 2 : ℝ)) / 2 = 3 / 4 by norm_num, sub_self, Real.rpow_zero, Real.Gamma_one,
    one_mul, mul_one] at h
  have hg34 : 0 < Real.Gamma (3 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  rw [h, pi_rpow_three_halves, div_eq_div_iff (mul_pos hg34 hg34).ne' (by positivity)]
  have hsq := gamma_one_fourth_mul_gamma_three_fourths_sq; rw [mul_pow] at hsq
  linear_combination 2 * Real.pi * Real.sq_sqrt Real.pi_pos.le - hsq

/-- Explicit evaluation `F(1/2, 1/2; 2; 1/2) = 4 Γ(3/4)² / π^(3/2)`. -/
theorem ordinaryHypergeometric_half_half_two_at_half :
    ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 2 (1 / 2) =
      4 * Real.Gamma (3 / 4) ^ 2 / Real.pi ^ (3 / 2 : ℝ) := by
  have h := ordinaryHypergeometric_one_sub_at_half (a := (1 / 2 : ℝ)) (b := 2)
    (by norm_num) (by norm_num)
  have hg54 : Real.Gamma (5 / 4 : ℝ) = (1 / 4 : ℝ) * Real.Gamma (1 / 4) := by
    rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show ((1 / 2 : ℝ) + 2) / 2 = 5 / 4 by norm_num,
    show (1 + 2 - (1 / 2 : ℝ)) / 2 = 5 / 4 by norm_num, show (1 : ℝ) - 2 = -1 by norm_num,
    Real.rpow_neg_one, show Real.Gamma (2 : ℝ) = 1 by simp, mul_one, hg54] at h
  rw [h, pi_rpow_three_halves, div_eq_div_iff (by positivity) (by positivity)]
  have hsq := gamma_one_fourth_mul_gamma_three_fourths_sq; rw [mul_pow] at hsq
  linear_combination (1 / 2 : ℝ) * Real.pi * Real.sq_sqrt Real.pi_pos.le - (1 / 4 : ℝ) * hsq

/-! ### 4. Lemma 4: Symmetric Difference Quotient -/

/-- The symmetric difference quotient `φ(x) = (h(2c - x) - h(x)) / (2c - 2x)` for `x ≠ c`,
with `φ(c) = h'(c)`. -/
noncomputable def symQuot (h : ℝ → ℝ) (c x : ℝ) : ℝ :=
  if x = c then deriv h c else (h (2 * c - x) - h x) / (2 * c - 2 * x)

/-- Unfolding lemma for `symQuot`. -/
theorem symQuot_def (h : ℝ → ℝ) (c x : ℝ) :
    symQuot h c x = if x = c then deriv h c else (h (2 * c - x) - h x) / (2 * c - 2 * x) := by
  rw [symQuot]

/-- Value of `symQuot` at the center `c`. -/
@[simp]
theorem symQuot_self (h : ℝ → ℝ) (c : ℝ) : symQuot h c c = deriv h c := by simp [symQuot_def]

/-- Off-center formula for `symQuot`. -/
theorem symQuot_of_ne (h : ℝ → ℝ) {c x : ℝ} (hx : x ≠ c) :
    symQuot h c x = (h (2 * c - x) - h x) / (2 * c - 2 * x) := by simp [symQuot_def, hx]

/-- Integral representation of the `m`-th derivative of `symQuot h c`:
`(1 / 2) * ∫ t in 0..1, t^m * (h^(m+1)(c + t(x - c)) + (-1)^m h^(m+1)(c - t(x - c)))`. -/
noncomputable def symQuotIntegral (h : ℝ → ℝ) (c : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1,
    t ^ m * (iteratedDeriv (m + 1) h (c + t * (x - c)) +
      (-1 : ℝ) ^ m * iteratedDeriv (m + 1) h (c - t * (x - c)))

/-- Unfolding lemma for `symQuotIntegral`. -/
theorem symQuotIntegral_def (h : ℝ → ℝ) (c : ℝ) (m : ℕ) (x : ℝ) :
    symQuotIntegral h c m x =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1,
        t ^ m * (iteratedDeriv (m + 1) h (c + t * (x - c)) +
          (-1 : ℝ) ^ m * iteratedDeriv (m + 1) h (c - t * (x - c))) := by
  rw [symQuotIntegral]

private lemma mem_symm_Ioo {c R x t : ℝ} (hx : x ∈ Ioo (c - R) (c + R))
    (ht : t ∈ Icc (0 : ℝ) 1) :
    c + t * (x - c) ∈ Ioo (c - R) (c + R) ∧ c - t * (x - c) ∈ Ioo (c - R) (c + R) := by
  have htabs : |t * (x - c)| < R := by
    rw [abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt
      (abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  exact ⟨⟨by linarith [(abs_lt.mp htabs).1], by linarith [(abs_lt.mp htabs).2]⟩,
    ⟨by linarith [(abs_lt.mp htabs).2], by linarith [(abs_lt.mp htabs).1]⟩⟩

private lemma continuousOn_symQuot_term {g : ℝ → ℝ} {c R x : ℝ} (m : ℕ) (a : ℝ)
    (hg : ContinuousOn g (Ioo (c - R) (c + R))) (hx : x ∈ Ioo (c - R) (c + R)) :
    ContinuousOn (fun t : ℝ ↦ t ^ m * (g (c + t * (x - c)) + a * g (c - t * (x - c))))
      (Icc 0 1) :=
  (continuousOn_pow m).mul (ContinuousOn.add
    (hg.comp (by fun_prop) fun _ ht ↦ (mem_symm_Ioo hx ht).1)
    (continuousOn_const.mul (hg.comp (by fun_prop) fun _ ht ↦ (mem_symm_Ioo hx ht).2)))

private lemma mem_Ioo_abs_add_one (x c : ℝ) :
    x ∈ Ioo (c - (|x - c| + 1)) (c + (|x - c| + 1)) :=
  ⟨by linarith [(abs_lt.mp (lt_add_one |x - c|)).1],
    by linarith [(abs_lt.mp (lt_add_one |x - c|)).2]⟩

private lemma contDiffOn_iteratedDeriv_Ioo {h : ℝ → ℝ} {c R : ℝ}
    (hh : ContDiffOn ℝ ∞ h (Ioo (c - R) (c + R))) (m : ℕ) :
    ContDiffOn ℝ ∞ (iteratedDeriv m h) (Ioo (c - R) (c + R)) := by
  induction m with
  | zero => simpa using hh
  | succ m ih =>
    rw [iteratedDeriv_succ]; exact ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).mp ih).2

/-- Integral representation of `symQuot h c` on a symmetric interval `(c - R, c + R)`. -/
theorem symQuot_eq_integral {h : ℝ → ℝ} {c R x : ℝ} (_hR : 0 < R)
    (hh : ContDiffOn ℝ ∞ h (Ioo (c - R) (c + R))) (hx : x ∈ Ioo (c - R) (c + R)) :
    symQuot h c x =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1,
        (deriv h (c + t * (x - c)) + deriv h (c - t * (x - c))) := by
  rcases eq_or_ne x c with rfl | hxc; · simp; ring
  have hcont_d : ContinuousOn (deriv h) (Ioo (c - R) (c + R)) := by
    simpa using ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).mp hh).2.continuousOn
  have hd (z : ℝ) (hz : z ∈ Ioo (c - R) (c + R)) : HasDerivAt h (deriv h z) z :=
    ((hh.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds hz)).hasDerivAt
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ h (c + t * (x - c)) - h (c - t * (x - c)))
        ((x - c) * (deriv h (c + t * (x - c)) + deriv h (c - t * (x - c)))) t := fun t ht ↦ by
    rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
    refine (((hd _ (mem_symm_Ioo hx ht).1).comp t
        (((hasDerivAt_id t).mul_const (x - c)).const_add c)).sub
      ((hd _ (mem_symm_Ioo hx ht).2).comp t
        (((hasDerivAt_id t).mul_const (x - c)).const_sub c))).congr_deriv ?_; ring
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ (x - c) * (deriv h (c + t * (x - c)) + deriv h (c - t * (x - c))))
      volume 0 1 := ContinuousOn.intervalIntegrable (by
    rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact ((continuousOn_const (c := x - c)).mul
      (continuousOn_symQuot_term 0 1 hcont_d hx)).congr fun t _ ↦ by simp)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [intervalIntegral.integral_const_mul, zero_mul, add_zero, sub_zero, one_mul,
    add_sub_cancel] at hftc
  have hsub : x - c ≠ 0 := sub_ne_zero.mpr hxc
  rw [symQuot_of_ne h hxc, show ∫ t in (0 : ℝ)..1,
      (deriv h (c + t * (x - c)) + deriv h (c - t * (x - c))) = (h x - h (2 * c - x)) / (x - c)
    from by rw [eq_div_iff hsub, show 2 * c - x = c - (x - c) by ring]; linear_combination hftc]
  field_simp [hsub]; ring

/-- Derivative tower `d/dx symQuotIntegral h c m x = symQuotIntegral h c (m + 1) x` on
`(c - R, c + R)`. -/
theorem hasDerivAt_symQuotIntegral {h : ℝ → ℝ} {c R : ℝ} (_hR : 0 < R)
    (hh : ContDiffOn ℝ ∞ h (Ioo (c - R) (c + R))) (m : ℕ) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo (c - R) (c + R)) :
    HasDerivAt (symQuotIntegral h c m) (symQuotIntegral h c (m + 1) x₀) x₀ := by
  have hxabs : |x₀ - c| < R := abs_lt.mpr ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩
  let δ : ℝ := (R - |x₀ - c|) / 2; have hδ : 0 < δ := half_pos (sub_pos.mpr hxabs)
  let r₀ : ℝ := |x₀ - c| + δ; have hr₀ : r₀ < R := by dsimp [r₀, δ]; linarith
  let s : Set ℝ := Icc (x₀ - δ) (x₀ + δ)
  have hs : s ∈ 𝓝 x₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hsub_K : Icc (c - r₀) (c + r₀) ⊆ Ioo (c - R) (c + R) := fun _ hy ↦
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hcd_m1 := contDiffOn_iteratedDeriv_Ioo hh (m + 1)
  have hcd_m2 := contDiffOn_iteratedDeriv_Ioo hh (m + 2)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcd_m2.continuousOn.mono hsub_K)
  have hmem_pm : ∀ x ∈ s, ∀ t ∈ Icc (0 : ℝ) 1,
      c + t * (x - c) ∈ Icc (c - r₀) (c + r₀) ∧ c - t * (x - c) ∈ Icc (c - r₀) (c + r₀) := by
    intro x hx t ht
    have hxx₀ : |x - x₀| ≤ δ := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hx_le : |x - c| ≤ r₀ := (abs_sub_le x x₀ c).trans (by dsimp [r₀]; linarith)
    have hl := abs_le.mp ((abs_mul t (x - c)).trans_le
      ((mul_le_of_le_one_left (abs_nonneg _) ((abs_of_nonneg ht.1).trans_le ht.2)).trans hx_le))
    exact ⟨⟨by linarith [hl.1], by linarith [hl.2]⟩, ⟨by linarith [hl.2], by linarith [hl.1]⟩⟩
  let F : ℝ → ℝ → ℝ := fun x t ↦ t ^ m * (iteratedDeriv (m + 1) h (c + t * (x - c)) +
    (-1 : ℝ) ^ m * iteratedDeriv (m + 1) h (c - t * (x - c)))
  let F' : ℝ → ℝ → ℝ := fun x t ↦ t ^ (m + 1) * (iteratedDeriv (m + 2) h (c + t * (x - c)) +
    (-1 : ℝ) ^ (m + 1) * iteratedDeriv (m + 2) h (c - t * (x - c)))
  have hIoc : Ι (0 : ℝ) 1 = Ioc 0 1 := uIoc_of_le zero_le_one
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) (volume.restrict (Ι (0 : ℝ) 1)) := by
    filter_upwards [hs] with x hx; rw [hIoc]
    exact ((continuousOn_symQuot_term m ((-1) ^ m) hcd_m1.continuousOn
      (by simpa using hsub_K (hmem_pm x hx 1 ⟨zero_le_one, le_rfl⟩).1)).mono
      Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have h_bound : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → ∀ x ∈ s, ‖F' x t‖ ≤ 2 * M := by
    refine ae_of_all _ fun t ht x hx ↦ ?_
    have ht' := Ioc_subset_Icc_self (hIoc ▸ ht); have hpm := hmem_pm x hx t ht'
    have hsum : |iteratedDeriv (m + 2) h (c + t * (x - c)) +
        (-1 : ℝ) ^ (m + 1) * iteratedDeriv (m + 2) h (c - t * (x - c))| ≤ 2 * M :=
      (abs_add_le _ _).trans (by
        simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        linarith [Real.norm_eq_abs _ ▸ hM _ hpm.1, Real.norm_eq_abs _ ▸ hM _ hpm.2])
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul ((abs_of_nonneg (pow_nonneg ht'.1 _)).symm ▸ pow_le_one₀ ht'.1 ht'.2)
      hsum (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h_diff : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → ∀ x ∈ s,
      HasDerivAt (fun x ↦ F x t) (F' x t) x := by
    refine ae_of_all _ fun t ht x hx ↦ ?_
    have hpm := hmem_pm x hx t (Ioc_subset_Icc_self (hIoc ▸ ht))
    have hd {z : ℝ} (hz : z ∈ Icc (c - r₀) (c + r₀)) :
        HasDerivAt (iteratedDeriv (m + 1) h) (iteratedDeriv (m + 2) h z) z := by
      rw [congrFun (iteratedDeriv_succ (n := m + 1) (f := h))]
      exact ((hcd_m1.differentiableOn (by simp)).differentiableAt
        (isOpen_Ioo.mem_nhds (hsub_K hz))).hasDerivAt
    refine ((((hd hpm.1).comp x ((((hasDerivAt_id x).sub_const c).const_mul t).const_add c)).add
      (((hd hpm.2).comp x ((((hasDerivAt_id x).sub_const c).const_mul t).const_sub c)).const_mul
        ((-1 : ℝ) ^ m))).const_mul (t ^ m)).congr_deriv ?_
    simp only [F']; rw [pow_succ, pow_succ]; ring
  refine (((intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas
    (ContinuousOn.intervalIntegrable (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸
      continuousOn_symQuot_term m ((-1) ^ m) hcd_m1.continuousOn hx₀))
    (by rw [hIoc]; exact ((continuousOn_symQuot_term (m + 1) ((-1) ^ (m + 1))
      hcd_m2.continuousOn hx₀).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    h_bound _root_.intervalIntegrable_const h_diff).2.const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ symQuotIntegral_def h c m x)).congr_deriv
    (symQuotIntegral_def h c (m + 1) x₀).symm

/-- Smoothness of `symQuot h c` on `(c - R, c + R)`. -/
theorem contDiffOn_symQuot_Ioo {h : ℝ → ℝ} {c R : ℝ} (hR : 0 < R)
    (hh : ContDiffOn ℝ ∞ h (Ioo (c - R) (c + R))) :
    ContDiffOn ℝ ∞ (symQuot h c) (Ioo (c - R) (c + R)) := by
  have hd : ContDiffOn ℝ ∞ (deriv h) (Ioo (c - R) (c + R)) := by
    simpa [iteratedDeriv_one] using contDiffOn_iteratedDeriv_Ioo hh 1
  let f : ℝ → ℝ → ℝ := fun x t ↦ deriv h (c + t * (x - c)) + deriv h (c - t * (x - c))
  have hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) f.uncurry (Ioo (c - R) (c + R) ×ˢ uIcc (0 : ℝ) 1) :=
    (hd.comp (by fun_prop) fun ⟨x, t⟩ ⟨hx, ht⟩ ↦
      (mem_symm_Ioo hx (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht)).1).add
    (hd.comp (by fun_prop) fun ⟨x, t⟩ ⟨hx, ht⟩ ↦
      (mem_symm_Ioo hx (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht)).2)
  refine ((hf_cd.parametric_intervalIntegral (μ := volume) isOpen_Ioo).const_smul
    (1 / 2 : ℝ)).congr fun x hx ↦ ?_
  simpa [smul_eq_mul, f] using symQuot_eq_integral hR hh hx

/-- Global smoothness of `symQuot h c` when `h` is smooth on `ℝ`. -/
theorem contDiff_symQuot {h : ℝ → ℝ} (c : ℝ) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (symQuot h c) := by
  rw [contDiff_iff_contDiffAt]; intro x
  exact (contDiffOn_symQuot_Ioo (R := |x - c| + 1) (by positivity) hh.contDiffOn).contDiffAt
    (isOpen_Ioo.mem_nhds (mem_Ioo_abs_add_one x c))

/-- Exact formula `iteratedDeriv m (symQuot h c) x = symQuotIntegral h c m x` on
`(c - R, c + R)`. -/
theorem iteratedDeriv_symQuot_eq_Ioo {h : ℝ → ℝ} {c R : ℝ} (hR : 0 < R)
    (hh : ContDiffOn ℝ ∞ h (Ioo (c - R) (c + R))) (m : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (c - R) (c + R)) :
    iteratedDeriv m (symQuot h c) x = symQuotIntegral h c m x := by
  have heq : EqOn (symQuot h c) (symQuotIntegral h c 0) (Ioo (c - R) (c + R)) := fun y hy ↦ by
    simpa [symQuotIntegral_def] using symQuot_eq_integral hR hh hy
  have hiter : ∀ n : ℕ, ∀ y ∈ Ioo (c - R) (c + R),
      iteratedDeriv n (symQuotIntegral h c 0) y = symQuotIntegral h c n y := by
    intro n; induction n with
    | zero => intro y _; simp
    | succ n ih =>
      intro y hy
      rw [iteratedDeriv_succ,
        Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy) ih)]
      exact (hasDerivAt_symQuotIntegral hR hh n hy).deriv
  rw [heq.iteratedDeriv_of_isOpen isOpen_Ioo m hx]; exact hiter m x hx

/-- Global formula `iteratedDeriv m (symQuot h c) x = symQuotIntegral h c m x` on `ℝ`. -/
theorem iteratedDeriv_symQuot_eq {h : ℝ → ℝ} (c : ℝ) (hh : ContDiff ℝ ∞ h) (m : ℕ) (x : ℝ) :
    iteratedDeriv m (symQuot h c) x = symQuotIntegral h c m x :=
  iteratedDeriv_symQuot_eq_Ioo (R := |x - c| + 1) (by positivity) hh.contDiffOn m
    (mem_Ioo_abs_add_one x c)

private lemma symQuotIntegral_even_pos {h : ℝ → ℝ} {c R : ℝ} (_hR : 0 < R)
    (hh : ContDiffOn ℝ ∞ h (Ioo (c - R) (c + R))) {k : ℕ}
    (hpos : ∀ x ∈ Ioo (c - R) (c + R), 0 < iteratedDeriv (2 * k + 1) h x) {x : ℝ}
    (hx : x ∈ Ioo (c - R) (c + R)) : 0 < symQuotIntegral h c (2 * k) x := by
  have heven : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  rw [symQuotIntegral_def]
  refine mul_pos (by norm_num) (intervalIntegral.integral_pos (zero_lt_one' ℝ)
    (continuousOn_symQuot_term (2 * k) _ (contDiffOn_iteratedDeriv_Ioo hh _).continuousOn hx)
    (fun t ht ↦ ?_) ⟨1 / 2, by norm_num, ?_⟩)
  · have ht' := Ioc_subset_Icc_self ht; rw [heven, one_mul]
    exact mul_nonneg (pow_nonneg ht'.1 _)
      (by linarith [hpos _ (mem_symm_Ioo hx ht').1, hpos _ (mem_symm_Ioo hx ht').2])
  · rw [heven, one_mul]; exact mul_pos (by positivity)
      (by linarith [hpos _ (mem_symm_Ioo hx hhalf).1, hpos _ (mem_symm_Ioo hx hhalf).2])

private lemma symQuotIntegral_odd_sign {h : ℝ → ℝ} {c R : ℝ} (_hR : 0 < R)
    (hh : ContDiffOn ℝ ∞ h (Ioo (c - R) (c + R))) {k : ℕ} (hk : 1 ≤ k)
    (hpos : ∀ x ∈ Ioo (c - R) (c + R), 0 < iteratedDeriv (2 * k + 1) h x) :
    (∀ x ∈ Ioo (c - R) c, symQuotIntegral h c (2 * k - 1) x < 0) ∧
      (∀ x ∈ Ioo c (c + R), 0 < symQuotIntegral h c (2 * k - 1) x) := by
  have hm : 2 * k - 1 + 1 = 2 * k := by omega
  have hodd : (-1 : ℝ) ^ (2 * k - 1) = -1 := by
    rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega, pow_succ, pow_mul]; norm_num
  have hcd := contDiffOn_iteratedDeriv_Ioo hh (2 * k)
  have hmono : StrictMonoOn (iteratedDeriv (2 * k) h) (Ioo (c - R) (c + R)) :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _) hcd.continuousOn fun y hy ↦ by
      rw [interior_Ioo] at hy; rw [← iteratedDeriv_succ]; exact hpos y hy
  have hint_pos {x : ℝ} (hxb : x ∈ Ioo (c - R) (c + R)) (hcx : c < x) :
      0 < symQuotIntegral h c (2 * k - 1) x := by
    rw [symQuotIntegral_def, hm, hodd]
    refine mul_pos (by norm_num) (intervalIntegral.integral_pos (zero_lt_one' ℝ)
      (continuousOn_symQuot_term _ (-1) hcd.continuousOn hxb) (fun t ht ↦ ?_)
      ⟨1 / 2, by norm_num, ?_⟩)
    · have ht' := Ioc_subset_Icc_self ht; rw [neg_one_mul, ← sub_eq_add_neg]
      exact mul_nonneg (pow_nonneg ht'.1 _) (sub_nonneg.mpr (hmono.monotoneOn
        (mem_symm_Ioo hxb ht').2 (mem_symm_Ioo hxb ht').1 (by nlinarith [ht'.1])))
    · rw [neg_one_mul, ← sub_eq_add_neg]; exact mul_pos (by positivity) (sub_pos.mpr (hmono
        (mem_symm_Ioo hxb (by norm_num)).2 (mem_symm_Ioo hxb (by norm_num)).1 (by linarith)))
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ hint_pos ⟨by linarith [hx.1], hx.2⟩ hx.1⟩
  have hneg :
      symQuotIntegral h c (2 * k - 1) x = -symQuotIntegral h c (2 * k - 1) (2 * c - x) := by
    simp only [symQuotIntegral_def, hm, hodd, ← mul_neg, ← intervalIntegral.integral_neg]
    congr 2; ext t
    rw [show c + t * (2 * c - x - c) = c - t * (x - c) by ring,
      show c - t * (2 * c - x - c) = c + t * (x - c) by ring]; ring
  rw [hneg, neg_lt_zero]
  exact hint_pos ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith [hx.2])

/-- **Lemma 4**, interval version (`>` case). -/
theorem symQuot_strictConvexOn_Ioo {h : ℝ → ℝ} {c R : ℝ} (hR : 0 < R)
    (hh : ContDiffOn ℝ ∞ h (Ioo (c - R) (c + R))) {k : ℕ} (hk : 1 ≤ k)
    (hpos : ∀ x ∈ Ioo (c - R) (c + R), 0 < iteratedDeriv (2 * k + 1) h x) :
    StrictConvexOn ℝ (Ioo (c - R) (c + R)) (iteratedDeriv (2 * k - 2) (symQuot h c)) ∧
      StrictAntiOn (iteratedDeriv (2 * k - 2) (symQuot h c)) (Ioc (c - R) c) ∧
      StrictMonoOn (iteratedDeriv (2 * k - 2) (symQuot h c)) (Ico c (c + R)) := by
  have hcont_g :=
    (contDiffOn_iteratedDeriv_Ioo (contDiffOn_symQuot_Ioo hR hh) (2 * k - 2)).continuousOn
  have hd1 (x : ℝ) : deriv (iteratedDeriv (2 * k - 2) (symQuot h c)) x =
      iteratedDeriv (2 * k - 1) (symQuot h c) x := by
    rw [← iteratedDeriv_succ, show 2 * k - 2 + 1 = 2 * k - 1 by omega]
  have hd2 (x : ℝ) : (deriv^[2] (iteratedDeriv (2 * k - 2) (symQuot h c))) x =
      iteratedDeriv (2 * k) (symQuot h c) x := by
    rw [← iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
      ← Function.iterate_add_apply, ← iteratedDeriv_eq_iterate, show 2 + (2 * k - 2) = 2 * k by
        omega]
  obtain ⟨hodd_neg, hodd_pos⟩ := symQuotIntegral_odd_sign hR hh hk hpos
  refine ⟨strictConvexOn_of_deriv2_pos (convex_Ioo _ _) hcont_g fun x hx ↦ ?_,
    strictAntiOn_of_deriv_neg (convex_Ioc _ _) (hcont_g.mono (Ioc_subset_Ioo_right (by linarith)))
      fun x hx ↦ ?_,
    strictMonoOn_of_deriv_pos (convex_Ico _ _) (hcont_g.mono (Ico_subset_Ioo_left (by linarith)))
      fun x hx ↦ ?_⟩
  · rw [interior_Ioo] at hx; rw [hd2, iteratedDeriv_symQuot_eq_Ioo hR hh _ hx]
    exact symQuotIntegral_even_pos hR hh hpos hx
  · rw [interior_Ioc] at hx; rw [hd1, iteratedDeriv_symQuot_eq_Ioo hR hh _
      ⟨hx.1, by linarith [hx.2]⟩]; exact hodd_neg x hx
  · rw [interior_Ico] at hx; rw [hd1, iteratedDeriv_symQuot_eq_Ioo hR hh _
      ⟨by linarith [hx.1], hx.2⟩]; exact hodd_pos x hx

/-- **Lemma 4**, global `ℝ` version (`>` case). -/
theorem symQuot_strictConvexOn {h : ℝ → ℝ} (c : ℝ) (hh : ContDiff ℝ ∞ h) {k : ℕ} (hk : 1 ≤ k)
    (hpos : ∀ x : ℝ, 0 < iteratedDeriv (2 * k + 1) h x) :
    StrictConvexOn ℝ univ (iteratedDeriv (2 * k - 2) (symQuot h c)) ∧
      StrictAntiOn (iteratedDeriv (2 * k - 2) (symQuot h c)) (Iic c) ∧
      StrictMonoOn (iteratedDeriv (2 * k - 2) (symQuot h c)) (Ici c) := by
  have hIoo (R : ℝ) (hR : 0 < R) :=
    symQuot_strictConvexOn_Ioo (c := c) hR hh.contDiffOn hk fun z _ ↦ hpos z
  refine ⟨⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩, fun x hx y hy hxy ↦ ?_,
    fun x hx y hy hxy ↦ ?_⟩
  · let R : ℝ := max |x - c| |y - c| + 1
    have hmem {z : ℝ} (hz : |z - c| < R) : z ∈ Ioo (c - R) (c + R) :=
      ⟨by linarith [(abs_lt.mp hz).1], by linarith [(abs_lt.mp hz).2]⟩
    exact (hIoo R (by positivity)).1.2 (hmem ((le_max_left _ _).trans_lt (lt_add_one _)))
      (hmem ((le_max_right _ _).trans_lt (lt_add_one _))) hxy ha hb hab
  · exact (hIoo (|x - c| + 1) (by positivity)).2.1 ⟨(mem_Ioo_abs_add_one x c).1, hx⟩
      ⟨by linarith [(mem_Ioo_abs_add_one x c).1, show x < y from hxy], hy⟩ hxy
  · exact (hIoo (|y - c| + 1) (by positivity)).2.2
      ⟨hx, by linarith [(mem_Ioo_abs_add_one y c).2, show x < y from hxy]⟩
      ⟨hy, (mem_Ioo_abs_add_one y c).2⟩ hxy

private lemma iteratedDeriv_symQuot_neg (h : ℝ → ℝ) (c : ℝ) (n : ℕ) :
    iteratedDeriv n (symQuot (fun x ↦ -h x) c) = -iteratedDeriv n (symQuot h c) := by
  have hsq : symQuot (-h) c = -symQuot h c := by
    ext x; simp only [symQuot_def, Pi.neg_apply]; split_ifs <;> [exact deriv.neg; ring]
  ext x; rw [show (fun x ↦ -h x) = -h from rfl, hsq, iteratedDeriv_neg, Pi.neg_apply]

private lemma strictConcave_triple_of_neg {s sl sr : Set ℝ} {g : ℝ → ℝ}
    (h : StrictConvexOn ℝ s (-g) ∧ StrictAntiOn (-g) sl ∧ StrictMonoOn (-g) sr) :
    StrictConcaveOn ℝ s g ∧ StrictMonoOn g sl ∧ StrictAntiOn g sr :=
  ⟨⟨h.1.1, fun x hx y hy hxy a b ha hb hab ↦ by
      have h' := h.1.2 hx hy hxy ha hb hab; simp only [Pi.neg_apply, smul_eq_mul] at *; linarith⟩,
    fun x hx y hy hxy ↦ by have h' := h.2.1 hx hy hxy; simp only [Pi.neg_apply] at h'; linarith,
    fun x hx y hy hxy ↦ by have h' := h.2.2 hx hy hxy; simp only [Pi.neg_apply] at h'; linarith⟩

/-- **Lemma 4**, interval version (`<` case). -/
theorem symQuot_strictConcaveOn_Ioo {h : ℝ → ℝ} {c R : ℝ} (hR : 0 < R)
    (hh : ContDiffOn ℝ ∞ h (Ioo (c - R) (c + R))) {k : ℕ} (hk : 1 ≤ k)
    (hneg : ∀ x ∈ Ioo (c - R) (c + R), iteratedDeriv (2 * k + 1) h x < 0) :
    StrictConcaveOn ℝ (Ioo (c - R) (c + R)) (iteratedDeriv (2 * k - 2) (symQuot h c)) ∧
      StrictMonoOn (iteratedDeriv (2 * k - 2) (symQuot h c)) (Ioc (c - R) c) ∧
      StrictAntiOn (iteratedDeriv (2 * k - 2) (symQuot h c)) (Ico c (c + R)) :=
  strictConcave_triple_of_neg <| by
    simpa [iteratedDeriv_symQuot_neg] using symQuot_strictConvexOn_Ioo hR hh.neg hk fun x hx ↦ by
      change 0 < iteratedDeriv (2 * k + 1) (-h) x; rw [iteratedDeriv_neg]; linarith [hneg x hx]

/-- **Lemma 4**, global `ℝ` version (`<` case). -/
theorem symQuot_strictConcaveOn {h : ℝ → ℝ} (c : ℝ) (hh : ContDiff ℝ ∞ h) {k : ℕ} (hk : 1 ≤ k)
    (hneg : ∀ x : ℝ, iteratedDeriv (2 * k + 1) h x < 0) :
    StrictConcaveOn ℝ univ (iteratedDeriv (2 * k - 2) (symQuot h c)) ∧
      StrictMonoOn (iteratedDeriv (2 * k - 2) (symQuot h c)) (Iic c) ∧
      StrictAntiOn (iteratedDeriv (2 * k - 2) (symQuot h c)) (Ici c) :=
  strictConcave_triple_of_neg <| by
    simpa [iteratedDeriv_symQuot_neg] using symQuot_strictConvexOn c hh.neg hk fun x ↦ by
      change 0 < iteratedDeriv (2 * k + 1) (-h) x; rw [iteratedDeriv_neg]; linarith [hneg x]

private lemma symQuotIntegral_nonneg_of_am {h : ℝ → ℝ} {c R x : ℝ} {m : ℕ}
    (hnonneg : ∀ y ∈ Ioo (c - R) (c + R), 0 ≤ iteratedDeriv (m + 1) h y)
    (hmono : MonotoneOn (iteratedDeriv (m + 1) h) (Ioo (c - R) (c + R)))
    (hx : x ∈ Ioo (c - R) (c + R)) :
    (x ≤ c → 0 ≤ (-1 : ℝ) ^ m * symQuotIntegral h c m x) ∧
      (c ≤ x → 0 ≤ symQuotIntegral h c m x) := by
  have heven (j : ℕ) : (-1 : ℝ) ^ (j + j) = 1 := by rw [← two_mul, pow_mul]; norm_num
  have hodd (j : ℕ) : (-1 : ℝ) ^ (2 * j + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  have hrhs {y : ℝ} (hy : y ∈ Ioo (c - R) (c + R)) (hcy : c ≤ y) :
      0 ≤ symQuotIntegral h c m y := by
    rw [symQuotIntegral_def]
    refine mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ ?_)
    rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [heven, one_mul]; exact mul_nonneg (pow_nonneg ht.1 _)
        (add_nonneg (hnonneg _ (mem_symm_Ioo hy ht).1) (hnonneg _ (mem_symm_Ioo hy ht).2))
    · rw [hodd, neg_one_mul, ← sub_eq_add_neg]; exact mul_nonneg (pow_nonneg ht.1 _)
        (sub_nonneg.mpr (hmono (mem_symm_Ioo hy ht).2 (mem_symm_Ioo hy ht).1
          (by nlinarith [ht.1])))
  refine ⟨fun hxc ↦ ?_, hrhs hx⟩
  have hsymm : (-1 : ℝ) ^ m * symQuotIntegral h c m x = symQuotIntegral h c m (2 * c - x) := by
    rw [symQuotIntegral_def, symQuotIntegral_def, mul_left_comm,
      ← intervalIntegral.integral_const_mul]
    congr 2; ext t
    rw [show c + t * (2 * c - x - c) = c - t * (x - c) by ring,
      show c - t * (2 * c - x - c) = c + t * (x - c) by ring]
    rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [heven]; ring
    · rw [hodd]; ring
  rw [hsymm]; exact hrhs ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)

/-- **Lemma 4**, interval CM/AM part. -/
theorem symQuot_cm_am_Ioo {h : ℝ → ℝ} {c R : ℝ} (hR : 0 < R)
    (hh : ContDiffOn ℝ ∞ h (Ioo (c - R) (c + R)))
    (ham : AbsolutelyMonotoneOn (deriv h) (Ioo (c - R) (c + R))) :
    TauCeti.CompletelyMonotoneOn (symQuot h c) (Ioo (c - R) c) ∧
      AbsolutelyMonotoneOn (symQuot h c) (Ioo c (c + R)) := by
  have hcd_phi := contDiffOn_symQuot_Ioo hR hh
  have hnonneg (m : ℕ) {y : ℝ} (hy : y ∈ Ioo (c - R) (c + R)) :
      0 ≤ iteratedDeriv (m + 1) h y := by
    rw [iteratedDeriv_succ', ← iteratedDerivWithin_of_isOpen isOpen_Ioo hy]
    exact ham.iteratedDerivWithin_nonneg (uniqueDiffOn_Ioo (c - R) (c + R)) m hy
  have hmono (m : ℕ) : MonotoneOn (iteratedDeriv (m + 1) h) (Ioo (c - R) (c + R)) :=
    monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
      (contDiffOn_iteratedDeriv_Ioo hh (m + 1)).continuousOn
      (((contDiffOn_iteratedDeriv_Ioo hh (m + 1)).differentiableOn (by simp)).mono
        interior_subset)
      fun y hy ↦ by rw [interior_Ioo] at hy; rw [← iteratedDeriv_succ]; exact hnonneg (m + 1) hy
  refine ⟨?_, ?_⟩
  · rw [TauCeti.CompletelyMonotoneOn.iff_neg_one_pow_mul_iteratedDerivWithin_nonneg
      (uniqueDiffOn_Ioo (c - R) c)]
    refine ⟨hcd_phi.mono (Ioo_subset_Ioo_right (by linarith)), fun m x hx ↦ ?_⟩
    rw [iteratedDerivWithin_of_isOpen isOpen_Ioo hx,
      iteratedDeriv_symQuot_eq_Ioo hR hh m ⟨hx.1, by linarith [hx.2]⟩]
    exact (symQuotIntegral_nonneg_of_am (fun _ ↦ hnonneg m) (hmono m)
      ⟨hx.1, by linarith [hx.2]⟩).1 hx.2.le
  · rw [AbsolutelyMonotoneOn.iff_iteratedDerivWithin_nonneg (uniqueDiffOn_Ioo c (c + R))]
    refine ⟨hcd_phi.mono (Ioo_subset_Ioo_left (by linarith)), fun m x hx ↦ ?_⟩
    rw [iteratedDerivWithin_of_isOpen isOpen_Ioo hx,
      iteratedDeriv_symQuot_eq_Ioo hR hh m ⟨by linarith [hx.1], hx.2⟩]
    exact (symQuotIntegral_nonneg_of_am (fun _ ↦ hnonneg m) (hmono m)
      ⟨by linarith [hx.1], hx.2⟩).2 hx.1.le

/-- **Lemma 4**, global `ℝ` CM/AM part. -/
theorem symQuot_cm_am {h : ℝ → ℝ} (c : ℝ) (hh : ContDiff ℝ ∞ h)
    (ham : AbsolutelyMonotoneOn (deriv h) univ) :
    TauCeti.CompletelyMonotoneOn (symQuot h c) (Iio c) ∧
      AbsolutelyMonotoneOn (symQuot h c) (Ioi c) := by
  have hIoo (R : ℝ) (hR : 0 < R) := symQuot_cm_am_Ioo (c := c) hR hh.contDiffOn
    ((AbsolutelyMonotoneOn.iff_iteratedDerivWithin_nonneg (uniqueDiffOn_Ioo _ _)).2
      ⟨ham.contDiffOn.mono (subset_univ _), fun m y hy ↦ by
        rw [iteratedDerivWithin_of_isOpen isOpen_Ioo hy, ← iteratedDerivWithin_univ]
        exact ham.iteratedDerivWithin_nonneg uniqueDiffOn_univ m (mem_univ y)⟩)
  refine ⟨TauCeti.CompletelyMonotoneOn.of_contDiff (contDiff_symQuot c hh) fun m x hx ↦ ?_,
    AbsolutelyMonotoneOn.of_contDiff (contDiff_symQuot c hh) fun m x hx ↦ ?_⟩
  · rw [← iteratedDerivWithin_of_isOpen isOpen_Ioo ⟨(mem_Ioo_abs_add_one x c).1, hx⟩]
    exact (hIoo (|x - c| + 1) (by positivity)).1.neg_one_pow_mul_iteratedDerivWithin_nonneg
      (uniqueDiffOn_Ioo _ _) m ⟨(mem_Ioo_abs_add_one x c).1, hx⟩
  · rw [← iteratedDerivWithin_of_isOpen isOpen_Ioo ⟨hx, (mem_Ioo_abs_add_one x c).2⟩]
    exact (hIoo (|x - c| + 1) (by positivity)).2.iteratedDerivWithin_nonneg
      (uniqueDiffOn_Ioo _ _) m ⟨hx, (mem_Ioo_abs_add_one x c).2⟩

end

end Papers.arxiv_2405_19651
