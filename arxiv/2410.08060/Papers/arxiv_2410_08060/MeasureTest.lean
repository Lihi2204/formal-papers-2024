module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Sadr, Peyman Mohajerin Esfahani,
   Hossein Gorji, "Optimal Transportation by Orthogonal Coupling Dynamics", arXiv:2410.08060,
   https://arxiv.org/abs/2410.08060, DOI: https://doi.org/10.1137/25m1734555. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2410_08060.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Test-Function Uniqueness, Differentiation Under Expectation, and Standard Gaussian Witness

This module provides foundational measure-theoretic, analytical, and non-vacuity tools for
`arXiv:2410.08060` (*Optimal Transportation by Orthogonal Coupling Dynamics*), proved under
standard Lean axioms:

* `measure_ext_of_integral_contDiff_eq`: finite Borel measures on `ℝ^n` are uniquely determined
  by their integrals against smooth compactly supported test functions `g ∈ C_c^∞(ℝ^n)`.
* Differentiation under expectation (`hasDerivAt_integral_comp_*`, `hasDerivAt_integral_cost`,
  `hasDerivAt_crossCorr_entry`) and continuity on `[0, ∞)` (`continuousOn_integral_comp_*`,
  `continuousOn_integral_cost`, `continuousOn_crossCorr_entry`) derived from `ODERegularity`.
* An explicit standard Gaussian `L²`-OCD trajectory (`stdGaussProd`, `stdGaussX`, `stdGaussY`,
  `stdGaussV₁`, `stdGaussV₂`) witnessing `ODERegularity` for every dimension `n : ℕ`.
-/

public section

namespace Papers.arxiv_2410_08060

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal InnerProductSpace

/-! ## Section 1: Smooth Compactly Supported Test Functions Determine Finite Measures -/

/-- Two finite Borel measures on `ℝ^n` whose integrals agree on all smooth compactly supported
test functions `g ∈ C_c^∞(ℝ^n)` are equal. -/
theorem measure_ext_of_integral_contDiff_eq {n : ℕ} {μ ν : Measure (E n)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ g : E n → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      ∫ x, g x ∂μ = ∫ x, g x ∂ν) :
    μ = ν := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  apply eq_of_abs_sub_le_all
  intro ε hε
  set lam : Measure (E n) := μ + ν
  have hf_int_lam : Integrable (f : E n → ℝ) lam :=
    f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hf_lp : MemLp (f : E n → ℝ) 1 lam := memLp_one_iff_integrable.mpr hf_int_lam
  have hdense := MeasureTheory.Lp.dense_hasCompactSupport_contDiff
    (E := E n) (F := ℝ) (μ := lam) (p := 1) (by norm_num)
  obtain ⟨H, hdist, g, hHg, hgc, hgcd⟩ :=
    Metric.dense_iff.mp hdense (hf_lp.toLp (f : E n → ℝ)) ε hε
  have hf_int_μ : Integrable (f : E n → ℝ) μ :=
    f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hf_int_ν : Integrable (f : E n → ℝ) ν :=
    f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hg_int_μ : Integrable g μ :=
    hgcd.continuous.integrable_of_hasCompactSupport hgc
  have hg_int_ν : Integrable g ν :=
    hgcd.continuous.integrable_of_hasCompactSupport hgc
  have hfg_eq : ∀ᵐ x ∂lam, (hf_lp.toLp (f : E n → ℝ) - H) x = f x - g x := by
    filter_upwards [Lp.coeFn_sub (hf_lp.toLp (f : E n → ℝ)) H, hf_lp.coeFn_toLp, hHg] with
      x hx1 hx2 hx3
    rw [hx1, Pi.sub_apply, hx2, hx3]
  have hnorm_lt : ∫ x, ‖f x - g x‖ ∂lam < ε := by
    have h1 : ‖hf_lp.toLp (f : E n → ℝ) - H‖ = ∫ x, ‖(hf_lp.toLp (f : E n → ℝ) - H) x‖ ∂lam :=
      L1.norm_eq_integral_norm _
    have h2 : ∫ x, ‖(hf_lp.toLp (f : E n → ℝ) - H) x‖ ∂lam = ∫ x, ‖f x - g x‖ ∂lam := by
      refine integral_congr_ae ?_
      filter_upwards [hfg_eq] with x hx
      rw [hx]
    rw [← h2, ← h1, ← dist_eq_norm, dist_comm]
    simpa [Metric.mem_ball] using hdist
  have hadd : ∫ x, ‖f x - g x‖ ∂lam =
      (∫ x, ‖f x - g x‖ ∂μ) + ∫ x, ‖f x - g x‖ ∂ν :=
    integral_add_measure (hf_int_μ.sub hg_int_μ).norm (hf_int_ν.sub hg_int_ν).norm
  have hdiff : ∫ x, f x ∂μ - ∫ x, f x ∂ν =
      (∫ x, (f x - g x) ∂μ) - ∫ x, (f x - g x) ∂ν := by
    rw [integral_sub hf_int_μ hg_int_μ, integral_sub hf_int_ν hg_int_ν, h g hgcd hgc]
    ring
  have hle_μ : |∫ x, (f x - g x) ∂μ| ≤ ∫ x, ‖f x - g x‖ ∂μ := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => f x - g x)
  have hle_ν : |∫ x, (f x - g x) ∂ν| ≤ ∫ x, ‖f x - g x‖ ∂ν := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => f x - g x)
  rw [hdiff]
  calc |∫ x, (f x - g x) ∂μ - ∫ x, (f x - g x) ∂ν|
      ≤ |∫ x, (f x - g x) ∂μ| + |∫ x, (f x - g x) ∂ν| := abs_sub _ _
    _ ≤ (∫ x, ‖f x - g x‖ ∂μ) + ∫ x, ‖f x - g x‖ ∂ν := add_le_add hle_μ hle_ν
    _ = ∫ x, ‖f x - g x‖ ∂lam := hadd.symm
    _ ≤ ε := hnorm_lt.le

/-! ## Section 2: Partial Gradients and Differentiation Under Expectation -/

/-- Decomposition of the Fréchet derivative on `ℝ^n × ℝ^n` into partial Euclidean gradients. -/
theorem fderiv_prod_eq_inner_gradX_add_gradY {n : ℕ} {h : E n × E n → ℝ} {z : E n × E n}
    (hh : DifferentiableAt ℝ h z) (u w : E n) :
    fderiv ℝ h z (u, w) = ⟪gradX h z, u⟫_ℝ + ⟪gradY h z, w⟫_ℝ := by
  have hdecomp : (u, w) = (u, (0 : E n)) + ((0 : E n), w) := by ext <;> simp
  rw [hdecomp, map_add, inner_gradX, inner_gradY]
  congr 1
  · have h1 : HasFDerivAt (fun x : E n => (x, z.2))
        (ContinuousLinearMap.inl ℝ (E n) (E n)) z.1 :=
      (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
    have hcomp := hh.hasFDerivAt.comp z.1 h1
    exact congrArg (fun L => L u) hcomp.fderiv.symm
  · have h2 : HasFDerivAt (fun y : E n => (z.1, y))
        (ContinuousLinearMap.inr ℝ (E n) (E n)) z.2 :=
      (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
    have hcomp := hh.hasFDerivAt.comp z.2 h2
    exact congrArg (fun L => L w) hcomp.fderiv.symm

/-- Continuous `C¹` functions on `ℝ^n × ℝ^n` have continuous partial gradient `gradX`. -/
private lemma continuous_gradX_of_contDiff {n : ℕ} {h : E n × E n → ℝ} (hh : ContDiff ℝ 1 h) :
    Continuous (gradX h) := by
  have hf : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
  have heq : gradX h = fun z =>
      (InnerProductSpace.toDual ℝ (E n)).symm
        ((fderiv ℝ h z).comp (ContinuousLinearMap.inl ℝ (E n) (E n))) := by
    funext z
    apply (InnerProductSpace.toDual ℝ (E n)).injective
    ext u
    simp only [LinearIsometryEquiv.apply_symm_apply, InnerProductSpace.toDual_apply_apply,
      inner_gradX, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    have h1 : HasFDerivAt (fun x : E n => (x, z.2))
        (ContinuousLinearMap.inl ℝ (E n) (E n)) z.1 :=
      (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
    have hcomp := (hh.differentiable one_ne_zero z).hasFDerivAt.comp z.1 h1
    exact congrArg (fun L => L u) hcomp.fderiv
  rw [heq]
  have hcomp_cont : Continuous (fun z =>
      (fderiv ℝ h z).comp (ContinuousLinearMap.inl ℝ (E n) (E n))) :=
    (((ContinuousLinearMap.compL ℝ (E n) (E n × E n) ℝ).flip
      (ContinuousLinearMap.inl ℝ (E n) (E n))).continuous).comp hf
  exact (InnerProductSpace.toDual ℝ (E n)).symm.continuous.comp hcomp_cont

/-- Continuous `C¹` functions on `ℝ^n × ℝ^n` have continuous partial gradient `gradY`. -/
private lemma continuous_gradY_of_contDiff {n : ℕ} {h : E n × E n → ℝ} (hh : ContDiff ℝ 1 h) :
    Continuous (gradY h) := by
  have hf : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
  have heq : gradY h = fun z =>
      (InnerProductSpace.toDual ℝ (E n)).symm
        ((fderiv ℝ h z).comp (ContinuousLinearMap.inr ℝ (E n) (E n))) := by
    funext z
    apply (InnerProductSpace.toDual ℝ (E n)).injective
    ext w
    simp only [LinearIsometryEquiv.apply_symm_apply, InnerProductSpace.toDual_apply_apply,
      inner_gradY, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    have h2 : HasFDerivAt (fun y : E n => (z.1, y))
        (ContinuousLinearMap.inr ℝ (E n) (E n)) z.2 :=
      (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
    have hcomp := (hh.differentiable one_ne_zero z).hasFDerivAt.comp z.2 h2
    exact congrArg (fun L => L w) hcomp.fderiv
  rw [heq]
  have hcomp_cont : Continuous (fun z =>
      (fderiv ℝ h z).comp (ContinuousLinearMap.inr ℝ (E n) (E n))) :=
    (((ContinuousLinearMap.compL ℝ (E n) (E n × E n) ℝ).flip
      (ContinuousLinearMap.inr ℝ (E n) (E n))).continuous).comp hf
  exact (InnerProductSpace.toDual ℝ (E n)).symm.continuous.comp hcomp_cont

/-- Quadratic growth of a `C¹` function on `ℝ^n × ℝ^n` whose partial gradients grow linearly. -/
private lemma norm_le_of_grad_linear_growth {n : ℕ} {h : E n × E n → ℝ} {C : ℝ}
    (hh : ContDiff ℝ 1 h) (hC : 0 ≤ C)
    (hgrow : ∀ z : E n × E n, ‖gradX h z‖ + ‖gradY h z‖ ≤ C * (1 + ‖z.1‖ + ‖z.2‖))
    (z : E n × E n) :
    ‖h z‖ ≤ ‖h 0‖ + C * (1 + ‖z.1‖ + ‖z.2‖) ^ 2 := by
  let φ : ℝ → ℝ := fun s => h (s • z)
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt φ (⟪gradX h (s • z), z.1⟫_ℝ + ⟪gradY h (s • z), z.2⟫_ℝ) s := by
    intro s _
    have hs : HasDerivAt (fun r : ℝ => r • z) z s := by
      simpa using (hasDerivAt_id s).smul_const z
    have hcomp := (hh.differentiable one_ne_zero (s • z)).hasFDerivAt.comp_hasDerivAt s hs
    rw [fderiv_prod_eq_inner_gradX_add_gradY (hh.differentiable one_ne_zero (s • z))] at hcomp
    exact hcomp
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖⟪gradX h (s • z), z.1⟫_ℝ + ⟪gradY h (s • z), z.2⟫_ℝ‖ ≤
        C * (1 + ‖z.1‖ + ‖z.2‖) ^ 2 := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hs1 : s ≤ 1 := hs.2
    have hnorm_sz : ‖(s • z).1‖ + ‖(s • z).2‖ ≤ ‖z.1‖ + ‖z.2‖ := by
      simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_of_nonneg hs0]
      nlinarith [norm_nonneg z.1, norm_nonneg z.2]
    have h1 : ‖⟪gradX h (s • z), z.1⟫_ℝ + ⟪gradY h (s • z), z.2⟫_ℝ‖ ≤
        (‖gradX h (s • z)‖ + ‖gradY h (s • z)‖) * (‖z.1‖ + ‖z.2‖) := by
      calc ‖⟪gradX h (s • z), z.1⟫_ℝ + ⟪gradY h (s • z), z.2⟫_ℝ‖
          ≤ ‖⟪gradX h (s • z), z.1⟫_ℝ‖ + ‖⟪gradY h (s • z), z.2⟫_ℝ‖ := norm_add_le _ _
        _ ≤ ‖gradX h (s • z)‖ * ‖z.1‖ + ‖gradY h (s • z)‖ * ‖z.2‖ :=
            add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
        _ ≤ (‖gradX h (s • z)‖ + ‖gradY h (s • z)‖) * (‖z.1‖ + ‖z.2‖) := by
            nlinarith [norm_nonneg (gradX h (s • z)), norm_nonneg (gradY h (s • z)),
              norm_nonneg z.1, norm_nonneg z.2]
    have h2 : ‖gradX h (s • z)‖ + ‖gradY h (s • z)‖ ≤ C * (1 + ‖z.1‖ + ‖z.2‖) :=
      (hgrow (s • z)).trans (mul_le_mul_of_nonneg_left (by linarith) hC)
    calc ‖⟪gradX h (s • z), z.1⟫_ℝ + ⟪gradY h (s • z), z.2⟫_ℝ‖
        ≤ (‖gradX h (s • z)‖ + ‖gradY h (s • z)‖) * (‖z.1‖ + ‖z.2‖) := h1
      _ ≤ (C * (1 + ‖z.1‖ + ‖z.2‖)) * (‖z.1‖ + ‖z.2‖) :=
          mul_le_mul_of_nonneg_right h2 (add_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ C * (1 + ‖z.1‖ + ‖z.2‖) ^ 2 := by
          nlinarith [norm_nonneg z.1, norm_nonneg z.2]
  have hmvt : ‖φ 1 - φ 0‖ ≤ C * (1 + ‖z.1‖ + ‖z.2‖) ^ 2 * ‖(1 : ℝ) - 0‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := φ) (f' := fun s => ⟪gradX h (s • z), z.1⟫_ℝ + ⟪gradY h (s • z), z.2⟫_ℝ)
      (s := Set.Icc 0 1) ?_ ?_ (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    · intro s hs
      exact (hderiv s hs).hasDerivWithinAt
    · exact hbound
  have hφ1 : φ 1 = h z := by simp [φ]
  have hφ0 : φ 0 = h 0 := by simp [φ]
  rw [hφ1, hφ0, sub_zero, norm_one, mul_one] at hmvt
  calc ‖h z‖ = ‖(h z - h 0) + h 0‖ := by ring_nf
    _ ≤ ‖h z - h 0‖ + ‖h 0‖ := norm_add_le _ _
    _ ≤ C * (1 + ‖z.1‖ + ‖z.2‖) ^ 2 + ‖h 0‖ := by linarith
    _ = ‖h 0‖ + C * (1 + ‖z.1‖ + ‖z.2‖) ^ 2 := by ring

/-- Master continuity-on-`[0, ∞)` lemma for expectations of `C¹` functions with linear gradient
growth under `ODERegularity`. -/
private lemma continuousOn_integral_comp_of_linear_growth {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℝ → Ω → E n} {v₁ v₂ : ℝ → E n × E n → E n} {c : E n × E n → ℝ}
    (hreg : ODERegularity P X Y v₁ v₂ c)
    {h : E n × E n → ℝ} (hh : ContDiff ℝ 1 h)
    {C : ℝ} (hC : 0 ≤ C)
    (hgrow : ∀ z : E n × E n, ‖gradX h z‖ + ‖gradY h z‖ ≤ C * (1 + ‖z.1‖ + ‖z.2‖)) :
    ContinuousOn (fun s => ∫ ω, h (X s ω, Y s ω) ∂P) (Set.Ici 0) := by
  intro t₀ ht₀
  obtain ⟨δ, hδ, B, hB_lp, hB_ae⟩ := hreg.loc_L2_dom t₀ ht₀
  let bound : Ω → ℝ := fun ω => ‖h 0‖ + C * (1 + max (B ω) 0) ^ 2
  have hB_pos_lp : MemLp (fun ω => max (B ω) 0) 2 P := by
    have h1 : MemLp (fun ω => ‖B ω‖) 2 P := hB_lp.norm
    refine h1.mono' (hB_lp.aestronglyMeasurable.sup aestronglyMeasurable_const) ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hbound_int : Integrable bound P := by
    have hlp : MemLp (fun ω => 1 + max (B ω) 0) 2 P :=
      (memLp_const (1 : ℝ)).add hB_pos_lp
    have h1 : Integrable (fun ω => (1 + max (B ω) 0) ^ 2) P := by
      have hm := hlp.integrable_mul hlp
      convert hm using 1
      funext ω
      simp [pow_two]
    exact (integrable_const ‖h 0‖).add (h1.const_mul C)
  refine MeasureTheory.continuousWithinAt_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
  · rw [eventually_nhdsWithin_iff]
    refine Filter.Eventually.of_forall fun s hs => ?_
    exact (hh.continuous.measurable.comp
      ((hreg.measurable_X s hs).prodMk (hreg.measurable_Y s hs))).aestronglyMeasurable
  · rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds t₀ hδ] with s hs hs0
    filter_upwards [hB_ae] with ω hω
    have hωs := hω s ⟨hs0, hs⟩
    have hXY : ‖X s ω‖ + ‖Y s ω‖ ≤ max (B ω) 0 := by
      have hle : ‖X s ω‖ + ‖Y s ω‖ ≤ B ω := by
        linarith [norm_nonneg (v₁ s (X s ω, Y s ω)), norm_nonneg (v₂ s (X s ω, Y s ω))]
      exact hle.trans (le_max_left _ _)
    calc ‖h (X s ω, Y s ω)‖
        ≤ ‖h 0‖ + C * (1 + ‖X s ω‖ + ‖Y s ω‖) ^ 2 :=
          norm_le_of_grad_linear_growth hh hC hgrow (X s ω, Y s ω)
      _ ≤ bound ω := by
          dsimp [bound]
          have h0 : 0 ≤ 1 + ‖X s ω‖ + ‖Y s ω‖ := by
            linarith [norm_nonneg (X s ω), norm_nonneg (Y s ω)]
          have hle : 1 + ‖X s ω‖ + ‖Y s ω‖ ≤ 1 + max (B ω) 0 := by linarith
          gcongr
  · filter_upwards [hreg.hasDerivWithinAt_X, hreg.hasDerivWithinAt_Y] with ω hXω hYω
    have hXc : ContinuousWithinAt (fun s => X s ω) (Set.Ici 0) t₀ :=
      (hXω t₀ ht₀).continuousWithinAt
    have hYc : ContinuousWithinAt (fun s => Y s ω) (Set.Ici 0) t₀ :=
      (hYω t₀ ht₀).continuousWithinAt
    exact (hh.continuous.continuousAt).comp_continuousWithinAt (hXc.prodMk hYc)

/-- Master differentiation-under-expectation lemma for `C¹` functions with linear gradient
growth under `ODERegularity`. -/
private lemma hasDerivAt_integral_comp_of_linear_growth {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℝ → Ω → E n} {v₁ v₂ : ℝ → E n × E n → E n} {c : E n × E n → ℝ}
    (hreg : ODERegularity P X Y v₁ v₂ c)
    {h : E n × E n → ℝ} (hh : ContDiff ℝ 1 h)
    {C : ℝ} (hC : 0 ≤ C)
    (hgrow : ∀ z : E n × E n, ‖gradX h z‖ + ‖gradY h z‖ ≤ C * (1 + ‖z.1‖ + ‖z.2‖))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => ∫ ω, h (X s ω, Y s ω) ∂P)
      (∫ ω, (⟪gradX h (X t ω, Y t ω), v₁ t (X t ω, Y t ω)⟫_ℝ +
        ⟪gradY h (X t ω, Y t ω), v₂ t (X t ω, Y t ω)⟫_ℝ) ∂P) t := by
  obtain ⟨δ, hδ, B, hB_lp, hB_ae⟩ := hreg.loc_L2_dom t ht.le
  set r : ℝ := min δ (t / 2)
  have hr : 0 < r := lt_min hδ (half_pos ht)
  let s : Set ℝ := Metric.ball t r
  have hs_mem : s ∈ 𝓝 t := Metric.ball_mem_nhds t hr
  have hs_sub : ∀ u ∈ s, u ∈ Set.Ici (0 : ℝ) ∩ Metric.ball t δ := by
    intro u hu
    have hdist : |u - t| < r := by simpa [s, Metric.mem_ball, Real.dist_eq] using hu
    have hu_pos : 0 < u := by
      have : |u - t| < t / 2 := lt_of_lt_of_le hdist (min_le_right _ _)
      linarith [(abs_lt.mp this).1]
    have hu_δ : u ∈ Metric.ball t δ := by
      rw [Metric.mem_ball, Real.dist_eq]
      exact lt_of_lt_of_le hdist (min_le_left _ _)
    exact ⟨hu_pos.le, hu_δ⟩
  have hs_pos : ∀ u ∈ s, 0 < u := by
    intro u hu
    have hdist : |u - t| < r := by simpa [s, Metric.mem_ball, Real.dist_eq] using hu
    have : |u - t| < t / 2 := lt_of_lt_of_le hdist (min_le_right _ _)
    linarith [(abs_lt.mp this).1]
  let F : ℝ → Ω → ℝ := fun u ω => h (X u ω, Y u ω)
  let F' : ℝ → Ω → ℝ := fun u ω =>
    ⟪gradX h (X u ω, Y u ω), v₁ u (X u ω, Y u ω)⟫_ℝ +
      ⟪gradY h (X u ω, Y u ω), v₂ u (X u ω, Y u ω)⟫_ℝ
  let bound : Ω → ℝ := fun ω => C * (1 + max (B ω) 0) * max (B ω) 0
  have hB_pos_lp : MemLp (fun ω => max (B ω) 0) 2 P := by
    refine hB_lp.norm.mono' (hB_lp.aestronglyMeasurable.sup aestronglyMeasurable_const) ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hbound_int : Integrable bound P := by
    have hlp1 : MemLp (fun ω => C * (1 + max (B ω) 0)) 2 P :=
      ((memLp_const (1 : ℝ)).add hB_pos_lp).const_mul C
    exact hlp1.integrable_mul hB_pos_lp
  have hF_meas : ∀ᶠ u in 𝓝 t, AEStronglyMeasurable (F u) P := by
    filter_upwards [hs_mem] with u hu
    have hu0 : 0 ≤ u := (hs_sub u hu).1
    exact (hh.continuous.measurable.comp
      ((hreg.measurable_X u hu0).prodMk (hreg.measurable_Y u hu0))).aestronglyMeasurable
  have hF_int : Integrable (F t) P := by
    have hlp : MemLp (fun ω => 1 + max (B ω) 0) 2 P :=
      (memLp_const (1 : ℝ)).add hB_pos_lp
    have hsq_int : Integrable (fun ω => (1 + max (B ω) 0) ^ 2) P := by
      have hm := hlp.integrable_mul hlp
      convert hm using 1
      funext ω
      simp [pow_two]
    have hdom_int : Integrable (fun ω => ‖h 0‖ + C * (1 + max (B ω) 0) ^ 2) P :=
      (integrable_const ‖h 0‖).add (hsq_int.const_mul C)
    refine hdom_int.mono' (hh.continuous.measurable.comp
      ((hreg.measurable_X t ht.le).prodMk (hreg.measurable_Y t ht.le))).aestronglyMeasurable ?_
    filter_upwards [hB_ae] with ω hω
    have hωt := hω t ⟨ht.le, Metric.mem_ball_self hδ⟩
    have hXY : ‖X t ω‖ + ‖Y t ω‖ ≤ max (B ω) 0 := by
      have hle : ‖X t ω‖ + ‖Y t ω‖ ≤ B ω := by
        linarith [norm_nonneg (v₁ t (X t ω, Y t ω)), norm_nonneg (v₂ t (X t ω, Y t ω))]
      exact hle.trans (le_max_left _ _)
    calc ‖F t ω‖
        ≤ ‖h 0‖ + C * (1 + ‖X t ω‖ + ‖Y t ω‖) ^ 2 :=
          norm_le_of_grad_linear_growth hh hC hgrow (X t ω, Y t ω)
      _ ≤ ‖h 0‖ + C * (1 + max (B ω) 0) ^ 2 := by
          have h0 : 0 ≤ 1 + ‖X t ω‖ + ‖Y t ω‖ := by
            linarith [norm_nonneg (X t ω), norm_nonneg (Y t ω)]
          have hle : 1 + ‖X t ω‖ + ‖Y t ω‖ ≤ 1 + max (B ω) 0 := by linarith
          gcongr
  have hF'_meas : AEStronglyMeasurable (F' t) P := by
    have hXY_meas : Measurable (fun ω => (X t ω, Y t ω)) :=
      (hreg.measurable_X t ht.le).prodMk (hreg.measurable_Y t ht.le)
    have hv₁_meas : AEStronglyMeasurable (fun ω => v₁ t (X t ω, Y t ω)) P := by
      have := (hreg.memLp_v₁ t ht.le).aestronglyMeasurable
      rw [jointLaw_def] at this
      exact this.comp_measurable hXY_meas
    have hv₂_meas : AEStronglyMeasurable (fun ω => v₂ t (X t ω, Y t ω)) P := by
      have := (hreg.memLp_v₂ t ht.le).aestronglyMeasurable
      rw [jointLaw_def] at this
      exact this.comp_measurable hXY_meas
    have hgx_meas : AEStronglyMeasurable (fun ω => gradX h (X t ω, Y t ω)) P :=
      ((continuous_gradX_of_contDiff hh).measurable.comp hXY_meas).aestronglyMeasurable
    have hgy_meas : AEStronglyMeasurable (fun ω => gradY h (X t ω, Y t ω)) P :=
      ((continuous_gradY_of_contDiff hh).measurable.comp hXY_meas).aestronglyMeasurable
    exact (hgx_meas.inner hv₁_meas).add (hgy_meas.inner hv₂_meas)
  have h_bound : ∀ᵐ ω ∂P, ∀ u ∈ s, ‖F' u ω‖ ≤ bound ω := by
    filter_upwards [hB_ae] with ω hω u hu
    have hωu := hω u (hs_sub u hu)
    have hB0 : 0 ≤ max (B ω) 0 := le_max_right _ _
    have hXY : ‖X u ω‖ + ‖Y u ω‖ ≤ max (B ω) 0 := by
      have : ‖X u ω‖ + ‖Y u ω‖ ≤ B ω := by
        linarith [norm_nonneg (v₁ u (X u ω, Y u ω)), norm_nonneg (v₂ u (X u ω, Y u ω))]
      exact this.trans (le_max_left _ _)
    have hv : ‖v₁ u (X u ω, Y u ω)‖ + ‖v₂ u (X u ω, Y u ω)‖ ≤ max (B ω) 0 := by
      have : ‖v₁ u (X u ω, Y u ω)‖ + ‖v₂ u (X u ω, Y u ω)‖ ≤ B ω := by
        linarith [norm_nonneg (X u ω), norm_nonneg (Y u ω)]
      exact this.trans (le_max_left _ _)
    calc ‖F' u ω‖
        ≤ ‖⟪gradX h (X u ω, Y u ω), v₁ u (X u ω, Y u ω)⟫_ℝ‖ +
            ‖⟪gradY h (X u ω, Y u ω), v₂ u (X u ω, Y u ω)⟫_ℝ‖ := norm_add_le _ _
      _ ≤ ‖gradX h (X u ω, Y u ω)‖ * ‖v₁ u (X u ω, Y u ω)‖ +
            ‖gradY h (X u ω, Y u ω)‖ * ‖v₂ u (X u ω, Y u ω)‖ :=
          add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      _ ≤ (‖gradX h (X u ω, Y u ω)‖ + ‖gradY h (X u ω, Y u ω)‖) *
            (‖v₁ u (X u ω, Y u ω)‖ + ‖v₂ u (X u ω, Y u ω)‖) := by
          nlinarith [norm_nonneg (gradX h (X u ω, Y u ω)), norm_nonneg (gradY h (X u ω, Y u ω)),
            norm_nonneg (v₁ u (X u ω, Y u ω)), norm_nonneg (v₂ u (X u ω, Y u ω))]
      _ ≤ (C * (1 + ‖X u ω‖ + ‖Y u ω‖)) * (‖v₁ u (X u ω, Y u ω)‖ + ‖v₂ u (X u ω, Y u ω)‖) :=
          mul_le_mul_of_nonneg_right (hgrow (X u ω, Y u ω))
            (add_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ bound ω := by
          dsimp [bound]
          have h1 : C * (1 + ‖X u ω‖ + ‖Y u ω‖) ≤ C * (1 + max (B ω) 0) :=
            mul_le_mul_of_nonneg_left (by linarith) hC
          exact mul_le_mul h1 hv (add_nonneg (norm_nonneg _) (norm_nonneg _))
            (mul_nonneg hC (by linarith))
  have h_diff : ∀ᵐ ω ∂P, ∀ u ∈ s, HasDerivAt (fun x => F x ω) (F' u ω) u := by
    filter_upwards [hreg.hasDerivWithinAt_X, hreg.hasDerivWithinAt_Y] with ω hXω hYω u hu
    have hu_pos : 0 < u := hs_pos u hu
    have hXu : HasDerivAt (fun x => X x ω) (v₁ u (X u ω, Y u ω)) u :=
      (hXω u hu_pos.le).hasDerivAt (Ici_mem_nhds hu_pos)
    have hYu : HasDerivAt (fun x => Y x ω) (v₂ u (X u ω, Y u ω)) u :=
      (hYω u hu_pos.le).hasDerivAt (Ici_mem_nhds hu_pos)
    have hXYu : HasDerivAt (fun x => (X x ω, Y x ω))
        (v₁ u (X u ω, Y u ω), v₂ u (X u ω, Y u ω)) u := by
      rw [hasDerivAt_iff_hasFDerivAt]
      refine (hXu.hasFDerivAt.prodMk hYu.hasFDerivAt).congr_fderiv ?_
      ext r <;> simp
    have hdiff_h := hh.differentiable one_ne_zero (X u ω, Y u ω)
    have hcomp := hdiff_h.hasFDerivAt.comp_hasDerivAt u hXYu
    rw [fderiv_prod_eq_inner_gradX_add_gradY hdiff_h] at hcomp
    exact hcomp
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_mem hF_meas hF_int hF'_meas
    h_bound hbound_int h_diff).2

/-- Helper: `grad g x = 0` whenever `fderiv ℝ g x = 0`. -/
private lemma grad_eq_zero_of_fderiv_eq_zero {n : ℕ} {g : E n → ℝ} {x : E n}
    (hf : fderiv ℝ g x = 0) : grad g x = 0 := by
  apply (InnerProductSpace.toDual ℝ (E n)).injective
  ext u
  simp [hf]

/-- Helper: `gradX g z = 0` whenever the partial `x`-derivative vanishes at `z`. -/
private lemma gradX_eq_zero_of_fderiv_eq_zero {n : ℕ} {g : E n × E n → ℝ} {z : E n × E n}
    (hf : fderiv ℝ (fun x => g (x, z.2)) z.1 = 0) : gradX g z = 0 := by
  apply (InnerProductSpace.toDual ℝ (E n)).injective
  ext u
  simp [hf]

/-- Helper: `gradY g z = 0` whenever the partial `y`-derivative vanishes at `z`. -/
private lemma gradY_eq_zero_of_fderiv_eq_zero {n : ℕ} {g : E n × E n → ℝ} {z : E n × E n}
    (hf : fderiv ℝ (fun y => g (z.1, y)) z.2 = 0) : gradY g z = 0 := by
  apply (InnerProductSpace.toDual ℝ (E n)).injective
  ext w
  simp [hf]

/-- Helper: a `C¹` compactly supported function on `ℝ^n × ℝ^n` has bounded partial gradients. -/
private lemma grad_linear_growth_of_hasCompactSupport {n : ℕ} {g : E n × E n → ℝ}
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : E n × E n,
      ‖gradX g z‖ + ‖gradY g z‖ ≤ C * (1 + ‖z.1‖ + ‖z.2‖) := by
  have hsupp_x : HasCompactSupport (gradX g) := by
    refine HasCompactSupport.of_support_subset_isCompact hgc fun z hz => ?_
    by_contra hnot
    rw [notMem_tsupport_iff_eventuallyEq] at hnot
    have h0' : (fun x => g (x, z.2)) =ᶠ[𝓝 z.1] 0 := by
      have hcont : ContinuousAt (fun x : E n => (x, z.2)) z.1 :=
        (continuous_id.prodMk continuous_const).continuousAt
      exact hnot.comp_tendsto hcont
    have hf0 : fderiv ℝ (fun x => g (x, z.2)) z.1 = 0 := by
      rw [h0'.fderiv_eq]
      simp
    exact hz (gradX_eq_zero_of_fderiv_eq_zero hf0)
  have hsupp_y : HasCompactSupport (gradY g) := by
    refine HasCompactSupport.of_support_subset_isCompact hgc fun z hz => ?_
    by_contra hnot
    rw [notMem_tsupport_iff_eventuallyEq] at hnot
    have h0' : (fun y => g (z.1, y)) =ᶠ[𝓝 z.2] 0 := by
      have hcont : ContinuousAt (fun y : E n => (z.1, y)) z.2 :=
        (continuous_const.prodMk continuous_id).continuousAt
      exact hnot.comp_tendsto hcont
    have hf0 : fderiv ℝ (fun y => g (z.1, y)) z.2 = 0 := by
      rw [h0'.fderiv_eq]
      simp
    exact hz (gradY_eq_zero_of_fderiv_eq_zero hf0)
  have hcont : Continuous (fun z => ‖gradX g z‖ + ‖gradY g z‖) :=
    (continuous_gradX_of_contDiff hg).norm.add (continuous_gradY_of_contDiff hg).norm
  have hcs : HasCompactSupport (fun z => ‖gradX g z‖ + ‖gradY g z‖) :=
    (hsupp_x.norm).add (hsupp_y.norm)
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hcs
  refine ⟨max C 0, le_max_right _ _, fun z => ?_⟩
  have hnorm_eq : ‖‖gradX g z‖ + ‖gradY g z‖‖ = ‖gradX g z‖ + ‖gradY g z‖ :=
    Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have h1 : ‖gradX g z‖ + ‖gradY g z‖ ≤ max C 0 := by
    rw [← hnorm_eq]
    exact (hC z).trans (le_max_left _ _)
  have h2 : 1 ≤ 1 + ‖z.1‖ + ‖z.2‖ := by linarith [norm_nonneg z.1, norm_nonneg z.2]
  calc ‖gradX g z‖ + ‖gradY g z‖ ≤ max C 0 := h1
    _ = max C 0 * 1 := (mul_one _).symm
    _ ≤ max C 0 * (1 + ‖z.1‖ + ‖z.2‖) := mul_le_mul_of_nonneg_left h2 (le_max_right _ _)

/-- Helper: for `g : E n → ℝ`, `gradX (g ∘ Prod.fst) (x, y) = grad g x` and `gradY = 0`. -/
private lemma gradX_comp_fst {n : ℕ} (g : E n → ℝ) (z : E n × E n) :
    gradX (fun p : E n × E n => g p.1) z = grad g z.1 := by
  apply (InnerProductSpace.toDual ℝ (E n)).injective
  ext u
  simp

private lemma gradY_comp_fst {n : ℕ} (g : E n → ℝ) (z : E n × E n) :
    gradY (fun p : E n × E n => g p.1) z = 0 := by
  apply (InnerProductSpace.toDual ℝ (E n)).injective
  ext w
  simp

private lemma gradX_comp_snd {n : ℕ} (g : E n → ℝ) (z : E n × E n) :
    gradX (fun p : E n × E n => g p.2) z = 0 := by
  apply (InnerProductSpace.toDual ℝ (E n)).injective
  ext u
  simp

private lemma gradY_comp_snd {n : ℕ} (g : E n → ℝ) (z : E n × E n) :
    gradY (fun p : E n × E n => g p.2) z = grad g z.2 := by
  apply (InnerProductSpace.toDual ℝ (E n)).injective
  ext w
  simp

private lemma continuous_grad_of_contDiff {n : ℕ} {g : E n → ℝ} (hg : ContDiff ℝ 1 g) :
    Continuous (grad g) := by
  have heq : grad g = fun x => (InnerProductSpace.toDual ℝ (E n)).symm (fderiv ℝ g x) := by
    funext x
    apply (InnerProductSpace.toDual ℝ (E n)).injective
    ext u
    simp
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (E n)).symm.continuous.comp (hg.continuous_fderiv one_ne_zero)

private lemma grad_linear_growth_comp_fst {n : ℕ} {g : E n → ℝ}
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : E n × E n,
      ‖gradX (fun p : E n × E n => g p.1) z‖ + ‖gradY (fun p : E n × E n => g p.1) z‖ ≤
        C * (1 + ‖z.1‖ + ‖z.2‖) := by
  have hcont : Continuous (fun x => ‖grad g x‖) := (continuous_grad_of_contDiff hg).norm
  have hcs : HasCompactSupport (fun x => ‖grad g x‖) := by
    refine (HasCompactSupport.of_support_subset_isCompact hgc fun x hx => ?_).norm
    by_contra hnot
    rw [notMem_tsupport_iff_eventuallyEq] at hnot
    have hf0 : fderiv ℝ g x = 0 := by rw [hnot.fderiv_eq]; simp
    exact hx (grad_eq_zero_of_fderiv_eq_zero hf0)
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hcs
  refine ⟨max C 0, le_max_right _ _, fun z => ?_⟩
  rw [gradX_comp_fst, gradY_comp_fst, norm_zero, add_zero]
  have h1 : ‖grad g z.1‖ ≤ max C 0 := by
    have := hC z.1
    rw [norm_norm] at this
    exact this.trans (le_max_left _ _)
  have h2 : 1 ≤ 1 + ‖z.1‖ + ‖z.2‖ := by linarith [norm_nonneg z.1, norm_nonneg z.2]
  calc ‖grad g z.1‖ ≤ max C 0 := h1
    _ = max C 0 * 1 := (mul_one _).symm
    _ ≤ max C 0 * (1 + ‖z.1‖ + ‖z.2‖) := mul_le_mul_of_nonneg_left h2 (le_max_right _ _)

private lemma grad_linear_growth_comp_snd {n : ℕ} {g : E n → ℝ}
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : E n × E n,
      ‖gradX (fun p : E n × E n => g p.2) z‖ + ‖gradY (fun p : E n × E n => g p.2) z‖ ≤
        C * (1 + ‖z.1‖ + ‖z.2‖) := by
  have hcont : Continuous (fun y => ‖grad g y‖) := (continuous_grad_of_contDiff hg).norm
  have hcs : HasCompactSupport (fun y => ‖grad g y‖) := by
    refine (HasCompactSupport.of_support_subset_isCompact hgc fun y hy => ?_).norm
    by_contra hnot
    rw [notMem_tsupport_iff_eventuallyEq] at hnot
    have hf0 : fderiv ℝ g y = 0 := by rw [hnot.fderiv_eq]; simp
    exact hy (grad_eq_zero_of_fderiv_eq_zero hf0)
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hcs
  refine ⟨max C 0, le_max_right _ _, fun z => ?_⟩
  rw [gradX_comp_snd, gradY_comp_snd, norm_zero, zero_add]
  have h1 : ‖grad g z.2‖ ≤ max C 0 := by
    have := hC z.2
    rw [norm_norm] at this
    exact this.trans (le_max_left _ _)
  have h2 : 1 ≤ 1 + ‖z.1‖ + ‖z.2‖ := by linarith [norm_nonneg z.1, norm_nonneg z.2]
  calc ‖grad g z.2‖ ≤ max C 0 := h1
    _ = max C 0 * 1 := (mul_one _).symm
    _ ≤ max C 0 * (1 + ‖z.1‖ + ‖z.2‖) := mul_le_mul_of_nonneg_left h2 (le_max_right _ _)

/-- Continuity on `[0, ∞)` of `s ↦ E[g(X_s)]` for `g ∈ C_c¹(ℝ^n)`. -/
theorem continuousOn_integral_comp_X {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℝ → Ω → E n} {v₁ v₂ : ℝ → E n × E n → E n} {c : E n × E n → ℝ}
    (hreg : ODERegularity P X Y v₁ v₂ c)
    {g : E n → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    ContinuousOn (fun s => ∫ ω, g (X s ω) ∂P) (Set.Ici 0) := by
  obtain ⟨C, hC, hgrow⟩ := grad_linear_growth_comp_fst hg hgc
  exact continuousOn_integral_comp_of_linear_growth hreg (hg.comp contDiff_fst) hC hgrow

/-- Differentiation under expectation for `s ↦ E[g(X_s)]` with `g ∈ C_c¹(ℝ^n)`. -/
theorem hasDerivAt_integral_comp_X {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℝ → Ω → E n} {v₁ v₂ : ℝ → E n × E n → E n} {c : E n × E n → ℝ}
    (hreg : ODERegularity P X Y v₁ v₂ c)
    {g : E n → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => ∫ ω, g (X s ω) ∂P)
      (∫ ω, ⟪grad g (X t ω), v₁ t (X t ω, Y t ω)⟫_ℝ ∂P) t := by
  obtain ⟨C, hC, hgrow⟩ := grad_linear_growth_comp_fst hg hgc
  have h := hasDerivAt_integral_comp_of_linear_growth hreg (hg.comp contDiff_fst) hC hgrow ht
  simpa [gradX_comp_fst, gradY_comp_fst] using h

/-- Continuity on `[0, ∞)` of `s ↦ E[g(Y_s)]` for `g ∈ C_c¹(ℝ^n)`. -/
theorem continuousOn_integral_comp_Y {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℝ → Ω → E n} {v₁ v₂ : ℝ → E n × E n → E n} {c : E n × E n → ℝ}
    (hreg : ODERegularity P X Y v₁ v₂ c)
    {g : E n → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    ContinuousOn (fun s => ∫ ω, g (Y s ω) ∂P) (Set.Ici 0) := by
  obtain ⟨C, hC, hgrow⟩ := grad_linear_growth_comp_snd hg hgc
  exact continuousOn_integral_comp_of_linear_growth hreg (hg.comp contDiff_snd) hC hgrow

/-- Differentiation under expectation for `s ↦ E[g(Y_s)]` with `g ∈ C_c¹(ℝ^n)`. -/
theorem hasDerivAt_integral_comp_Y {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℝ → Ω → E n} {v₁ v₂ : ℝ → E n × E n → E n} {c : E n × E n → ℝ}
    (hreg : ODERegularity P X Y v₁ v₂ c)
    {g : E n → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => ∫ ω, g (Y s ω) ∂P)
      (∫ ω, ⟪grad g (Y t ω), v₂ t (X t ω, Y t ω)⟫_ℝ ∂P) t := by
  obtain ⟨C, hC, hgrow⟩ := grad_linear_growth_comp_snd hg hgc
  have h := hasDerivAt_integral_comp_of_linear_growth hreg (hg.comp contDiff_snd) hC hgrow ht
  simpa [gradX_comp_snd, gradY_comp_snd] using h

/-- Continuity on `[0, ∞)` of `s ↦ E[g(X_s, Y_s)]` for `g ∈ C_c¹(ℝ^n × ℝ^n)`. -/
theorem continuousOn_integral_comp_prod {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℝ → Ω → E n} {v₁ v₂ : ℝ → E n × E n → E n} {c : E n × E n → ℝ}
    (hreg : ODERegularity P X Y v₁ v₂ c)
    {g : E n × E n → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    ContinuousOn (fun s => ∫ ω, g (X s ω, Y s ω) ∂P) (Set.Ici 0) := by
  obtain ⟨C, hC, hgrow⟩ := grad_linear_growth_of_hasCompactSupport hg hgc
  exact continuousOn_integral_comp_of_linear_growth hreg hg hC hgrow

/-- Differentiation under expectation for `s ↦ E[g(X_s, Y_s)]` with `g ∈ C_c¹(ℝ^n × ℝ^n)`. -/
theorem hasDerivAt_integral_comp_prod {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℝ → Ω → E n} {v₁ v₂ : ℝ → E n × E n → E n} {c : E n × E n → ℝ}
    (hreg : ODERegularity P X Y v₁ v₂ c)
    {g : E n × E n → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => ∫ ω, g (X s ω, Y s ω) ∂P)
      (∫ ω, (⟪gradX g (X t ω, Y t ω), v₁ t (X t ω, Y t ω)⟫_ℝ +
        ⟪gradY g (X t ω, Y t ω), v₂ t (X t ω, Y t ω)⟫_ℝ) ∂P) t := by
  obtain ⟨C, hC, hgrow⟩ := grad_linear_growth_of_hasCompactSupport hg hgc
  exact hasDerivAt_integral_comp_of_linear_growth hreg hg hC hgrow ht

/-- Continuity on `[0, ∞)` of the expected cost `s ↦ E[c(X_s, Y_s)]`. -/
theorem continuousOn_integral_cost {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℝ → Ω → E n} {v₁ v₂ : ℝ → E n × E n → E n} {c : E n × E n → ℝ}
    (hreg : ODERegularity P X Y v₁ v₂ c) :
    ContinuousOn (fun s => ∫ ω, c (X s ω, Y s ω) ∂P) (Set.Ici 0) := by
  obtain ⟨C, hC, hgrow⟩ := hreg.grad_linear_growth
  exact continuousOn_integral_comp_of_linear_growth hreg hreg.contDiff_c hC hgrow

/-- Differentiation under expectation for the expected cost `s ↦ E[c(X_s, Y_s)]`. -/
theorem hasDerivAt_integral_cost {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℝ → Ω → E n} {v₁ v₂ : ℝ → E n × E n → E n} {c : E n × E n → ℝ}
    (hreg : ODERegularity P X Y v₁ v₂ c) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => ∫ ω, c (X s ω, Y s ω) ∂P)
      (∫ ω, (⟪gradX c (X t ω, Y t ω), v₁ t (X t ω, Y t ω)⟫_ℝ +
        ⟪gradY c (X t ω, Y t ω), v₂ t (X t ω, Y t ω)⟫_ℝ) ∂P) t := by
  obtain ⟨C, hC, hgrow⟩ := hreg.grad_linear_growth
  exact hasDerivAt_integral_comp_of_linear_growth hreg hreg.contDiff_c hC hgrow ht

/-- Helper: bilinear coordinate product `h(x, y) = (x_i - mX_i) (y_j - mY_j)`. -/
private def coordProd {n : ℕ} (mX mY : E n) (i j : Fin n) (z : E n × E n) : ℝ :=
  (z.1 i - mX i) * (z.2 j - mY j)

private lemma contDiff_coordProd {n : ℕ} (mX mY : E n) (i j : Fin n) :
    ContDiff ℝ 1 (coordProd mX mY i j) := by
  unfold coordProd
  have h1 : ContDiff ℝ 1 (fun z : E n × E n => z.1 i - mX i) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_fst).sub contDiff_const
  have h2 : ContDiff ℝ 1 (fun z : E n × E n => z.2 j - mY j) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_snd).sub contDiff_const
  exact h1.mul h2

private lemma inner_gradX_coordProd {n : ℕ} (mX mY : E n) (i j : Fin n)
    (z : E n × E n) (u : E n) :
    ⟪gradX (coordProd mX mY i j) z, u⟫_ℝ = u i * (z.2 j - mY j) := by
  rw [inner_gradX]
  have h1 : HasFDerivAt (fun x : E n => (x i - mX i) * (z.2 j - mY j))
      ((z.2 j - mY j) • (EuclideanSpace.proj (𝕜 := ℝ) i)) z.1 := by
    have hp : HasFDerivAt (fun x : E n => x i - mX i)
        (EuclideanSpace.proj (𝕜 := ℝ) i) z.1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.sub_const (mX i)
    simpa [mul_comm] using hp.mul_const (z.2 j - mY j)
  rw [show (fun x => coordProd mX mY i j (x, z.2)) =
      fun x => (x i - mX i) * (z.2 j - mY j) from rfl, h1.fderiv]
  simp [mul_comm]

private lemma inner_gradY_coordProd {n : ℕ} (mX mY : E n) (i j : Fin n)
    (z : E n × E n) (w : E n) :
    ⟪gradY (coordProd mX mY i j) z, w⟫_ℝ = (z.1 i - mX i) * w j := by
  rw [inner_gradY]
  have h2 : HasFDerivAt (fun y : E n => (z.1 i - mX i) * (y j - mY j))
      ((z.1 i - mX i) • (EuclideanSpace.proj (𝕜 := ℝ) j)) z.2 := by
    have hp : HasFDerivAt (fun y : E n => y j - mY j)
        (EuclideanSpace.proj (𝕜 := ℝ) j) z.2 :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.sub_const (mY j)
    simpa using hp.const_mul (z.1 i - mX i)
  rw [show (fun y => coordProd mX mY i j (z.1, y)) =
      fun y => (z.1 i - mX i) * (y j - mY j) from rfl, h2.fderiv]
  simp

private lemma gradX_coordProd {n : ℕ} (mX mY : E n) (i j : Fin n) (z : E n × E n) :
    gradX (coordProd mX mY i j) z = (z.2 j - mY j) • EuclideanSpace.single i 1 := by
  apply (InnerProductSpace.toDual ℝ (E n)).injective
  ext u
  rw [InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
    inner_gradX_coordProd, real_inner_smul_left, EuclideanSpace.inner_single_left]
  simp [mul_comm]

private lemma gradY_coordProd {n : ℕ} (mX mY : E n) (i j : Fin n) (z : E n × E n) :
    gradY (coordProd mX mY i j) z = (z.1 i - mX i) • EuclideanSpace.single j 1 := by
  apply (InnerProductSpace.toDual ℝ (E n)).injective
  ext w
  rw [InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
    inner_gradY_coordProd, real_inner_smul_left, EuclideanSpace.inner_single_left]
  simp

private lemma norm_euclideanSingle_one {n : ℕ} (i : Fin n) :
    ‖(EuclideanSpace.single i (1 : ℝ) : E n)‖ = 1 := by
  have hsq : ‖(EuclideanSpace.single i (1 : ℝ) : E n)‖ ^ 2 = 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private lemma grad_linear_growth_coordProd {n : ℕ} (mX mY : E n) (i j : Fin n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : E n × E n,
      ‖gradX (coordProd mX mY i j) z‖ + ‖gradY (coordProd mX mY i j) z‖ ≤
        C * (1 + ‖z.1‖ + ‖z.2‖) := by
  refine ⟨1 + |mX i| + |mY j|, by positivity, fun z => ?_⟩
  have hgx : ‖gradX (coordProd mX mY i j) z‖ ≤ ‖z.2‖ + |mY j| := by
    rw [gradX_coordProd, norm_smul, Real.norm_eq_abs, norm_euclideanSingle_one, mul_one]
    have h1 : |z.2 j| ≤ ‖z.2‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z.2 j
    calc |z.2 j - mY j| ≤ |z.2 j| + |mY j| := abs_sub _ _
      _ ≤ ‖z.2‖ + |mY j| := by linarith
  have hgy : ‖gradY (coordProd mX mY i j) z‖ ≤ ‖z.1‖ + |mX i| := by
    rw [gradY_coordProd, norm_smul, Real.norm_eq_abs, norm_euclideanSingle_one, mul_one]
    have h1 : |z.1 i| ≤ ‖z.1‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z.1 i
    calc |z.1 i - mX i| ≤ |z.1 i| + |mX i| := abs_sub _ _
      _ ≤ ‖z.1‖ + |mX i| := by linarith
  nlinarith [norm_nonneg z.1, norm_nonneg z.2, abs_nonneg (mX i), abs_nonneg (mY j)]

/-- Continuity on `[0, ∞)` of each cross-correlation entry `s ↦ (crossCorr P (X s) (Y s)) i j`
when the means of `X_t` and `Y_t` are constant on `[0, ∞)`. -/
theorem continuousOn_crossCorr_entry {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℝ → Ω → E n} {v₁ v₂ : ℝ → E n × E n → E n} {c : E n × E n → ℝ}
    (hreg : ODERegularity P X Y v₁ v₂ c) {mX mY : E n}
    (hmX : ∀ t ≥ 0, ∫ ω, X t ω ∂P = mX) (hmY : ∀ t ≥ 0, ∫ ω, Y t ω ∂P = mY)
    (i j : Fin n) :
    ContinuousOn (fun s => crossCorr P (X s) (Y s) i j) (Set.Ici 0) := by
  obtain ⟨C, hC, hgrow⟩ := grad_linear_growth_coordProd mX mY i j
  have hcont := continuousOn_integral_comp_of_linear_growth hreg
    (contDiff_coordProd mX mY i j) hC hgrow
  refine hcont.congr fun s hs => ?_
  rw [crossCorr_apply, hmX s hs, hmY s hs]
  rfl

/-- Differentiation under expectation for each cross-correlation entry
`s ↦ (crossCorr P (X s) (Y s)) i j` when the means of `X_t` and `Y_t` are constant on `[0, ∞)`. -/
theorem hasDerivAt_crossCorr_entry {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℝ → Ω → E n} {v₁ v₂ : ℝ → E n × E n → E n} {c : E n × E n → ℝ}
    (hreg : ODERegularity P X Y v₁ v₂ c) {mX mY : E n}
    (hmX : ∀ t ≥ 0, ∫ ω, X t ω ∂P = mX) (hmY : ∀ t ≥ 0, ∫ ω, Y t ω ∂P = mY)
    (i j : Fin n) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => crossCorr P (X s) (Y s) i j)
      (∫ ω, (v₁ t (X t ω, Y t ω) i * (Y t ω j - mY j) +
        (X t ω i - mX i) * v₂ t (X t ω, Y t ω) j) ∂P) t := by
  obtain ⟨C, hC, hgrow⟩ := grad_linear_growth_coordProd mX mY i j
  have hderiv := hasDerivAt_integral_comp_of_linear_growth hreg
    (contDiff_coordProd mX mY i j) hC hgrow ht
  have heq : (fun s => crossCorr P (X s) (Y s) i j) =ᶠ[𝓝 t]
      fun s => ∫ ω, coordProd mX mY i j (X s ω, Y s ω) ∂P := by
    filter_upwards [Ici_mem_nhds ht] with s hs
    rw [crossCorr_apply, hmX s hs, hmY s hs]
    rfl
  refine (hderiv.congr_of_eventuallyEq heq).congr_deriv ?_
  congr 1
  funext ω
  rw [inner_gradX_coordProd, inner_gradY_coordProd]

/-! ## Section 3: Explicit Standard Gaussian `L²`-OCD Solution (Non-Vacuity Witness) -/

/-- Product of two independent standard Gaussian measures `N(0, I_n) ⊗ N(0, I_n)` on `ℝ^n × ℝ^n`. -/
noncomputable def stdGaussProd (n : ℕ) : Measure (E n × E n) :=
  (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)).prod
    (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ))

lemma stdGaussProd_def (n : ℕ) :
    stdGaussProd n =
      (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)).prod
        (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  rfl

/-- Diagonal coefficient `α(t) = (√(1 + tanh(2t)) + √(1 - tanh(2t))) / 2` for the standard
Gaussian `L²`-OCD flow. -/
noncomputable def stdGaussAlpha (t : ℝ) : ℝ :=
  (Real.sqrt (1 + Real.tanh (2 * t)) + Real.sqrt (1 - Real.tanh (2 * t))) / 2

/-- Off-diagonal coefficient `β(t) = (√(1 + tanh(2t)) - √(1 - tanh(2t))) / 2` for the standard
Gaussian `L²`-OCD flow. -/
noncomputable def stdGaussBeta (t : ℝ) : ℝ :=
  (Real.sqrt (1 + Real.tanh (2 * t)) - Real.sqrt (1 - Real.tanh (2 * t))) / 2

/-- First trajectory `X_t(ω₁, ω₂) = α(t) ω₁ + β(t) ω₂` of the standard Gaussian `L²`-OCD flow. -/
noncomputable def stdGaussX {n : ℕ} (t : ℝ) (ω : E n × E n) : E n :=
  stdGaussAlpha t • ω.1 + stdGaussBeta t • ω.2

/-- Second trajectory `Y_t(ω₁, ω₂) = β(t) ω₁ + α(t) ω₂` of the standard Gaussian `L²`-OCD flow. -/
noncomputable def stdGaussY {n : ℕ} (t : ℝ) (ω : E n × E n) : E n :=
  stdGaussBeta t • ω.1 + stdGaussAlpha t • ω.2

/-- First velocity field `v₁(t, (x, y)) = y - tanh(2t) x` of the standard Gaussian `L²`-OCD flow. -/
noncomputable def stdGaussV₁ {n : ℕ} (t : ℝ) (z : E n × E n) : E n :=
  z.2 - Real.tanh (2 * t) • z.1

/-- Second velocity field `v₂(t, (x, y)) = x - tanh(2t) y` of the standard Gaussian `L²`-OCD
flow. -/
noncomputable def stdGaussV₂ {n : ℕ} (t : ℝ) (z : E n × E n) : E n :=
  z.1 - Real.tanh (2 * t) • z.2

@[simp]
lemma stdGaussX_apply {n : ℕ} (t : ℝ) (ω : E n × E n) :
    stdGaussX t ω = stdGaussAlpha t • ω.1 + stdGaussBeta t • ω.2 := by
  rfl

@[simp]
lemma stdGaussY_apply {n : ℕ} (t : ℝ) (ω : E n × E n) :
    stdGaussY t ω = stdGaussBeta t • ω.1 + stdGaussAlpha t • ω.2 := by
  rfl

@[simp]
lemma stdGaussV₁_apply {n : ℕ} (t : ℝ) (z : E n × E n) :
    stdGaussV₁ t z = z.2 - Real.tanh (2 * t) • z.1 := by
  rfl

@[simp]
lemma stdGaussV₂_apply {n : ℕ} (t : ℝ) (z : E n × E n) :
    stdGaussV₂ t z = z.1 - Real.tanh (2 * t) • z.2 := by
  rfl

lemma stdGaussAlpha_def (t : ℝ) :
    stdGaussAlpha t =
      (Real.sqrt (1 + Real.tanh (2 * t)) + Real.sqrt (1 - Real.tanh (2 * t))) / 2 := by
  rfl

lemma stdGaussBeta_def (t : ℝ) :
    stdGaussBeta t =
      (Real.sqrt (1 + Real.tanh (2 * t)) - Real.sqrt (1 - Real.tanh (2 * t))) / 2 := by
  rfl

/-- Elementary hyperbolic bounds and identities for `stdGaussAlpha` and `stdGaussBeta`. -/
private lemma neg_one_lt_tanh (x : ℝ) : -1 < Real.tanh x := by
  have h := Real.tanh_lt_one (-x)
  rw [Real.tanh_neg] at h
  linarith

private lemma one_sub_tanh_sq (x : ℝ) : 1 - Real.tanh x ^ 2 = (Real.cosh x)⁻¹ ^ 2 := by
  have hch : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [hch]
  nlinarith [Real.cosh_sq_sub_sinh_sq x]

private lemma stdGaussAlpha_sq_sub_beta_sq (t : ℝ) :
    stdGaussAlpha t ^ 2 - stdGaussBeta t ^ 2 = (Real.cosh (2 * t))⁻¹ := by
  have hp : 0 < 1 + Real.tanh (2 * t) := by linarith [neg_one_lt_tanh (2 * t)]
  have hm : 0 < 1 - Real.tanh (2 * t) := by linarith [Real.tanh_lt_one (2 * t)]
  have hprod : Real.sqrt (1 + Real.tanh (2 * t)) * Real.sqrt (1 - Real.tanh (2 * t)) =
      (Real.cosh (2 * t))⁻¹ := by
    rw [← Real.sqrt_mul hp.le, show (1 + Real.tanh (2 * t)) * (1 - Real.tanh (2 * t)) =
      1 - Real.tanh (2 * t) ^ 2 by ring, one_sub_tanh_sq,
      Real.sqrt_sq (inv_nonneg.mpr (Real.cosh_pos (2 * t)).le)]
  rw [stdGaussAlpha_def, stdGaussBeta_def]
  calc ((Real.sqrt (1 + Real.tanh (2 * t)) + Real.sqrt (1 - Real.tanh (2 * t))) / 2) ^ 2 -
        ((Real.sqrt (1 + Real.tanh (2 * t)) - Real.sqrt (1 - Real.tanh (2 * t))) / 2) ^ 2
      = Real.sqrt (1 + Real.tanh (2 * t)) * Real.sqrt (1 - Real.tanh (2 * t)) := by ring
    _ = (Real.cosh (2 * t))⁻¹ := hprod

private lemma hasDerivAt_sqrt_one_add_tanh_two (t : ℝ) :
    HasDerivAt (fun s => Real.sqrt (1 + Real.tanh (2 * s)))
      ((1 - Real.tanh (2 * t)) * Real.sqrt (1 + Real.tanh (2 * t))) t := by
  have hp : 0 < 1 + Real.tanh (2 * t) := by linarith [neg_one_lt_tanh (2 * t)]
  have hch : Real.cosh (2 * t) ≠ 0 := (Real.cosh_pos (2 * t)).ne'
  have htanh : HasDerivAt (fun s => Real.tanh (2 * s)) (2 / Real.cosh (2 * t) ^ 2) t := by
    have h1 := (Real.hasDerivAt_tanh (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)
    refine h1.congr_deriv ?_
    ring
  have h1 := (htanh.const_add 1).sqrt hp.ne'
  refine h1.congr_deriv ?_
  have hsq : Real.sqrt (1 + Real.tanh (2 * t)) ^ 2 = 1 + Real.tanh (2 * t) :=
    Real.sq_sqrt hp.le
  have h1sub : Real.cosh (2 * t) ^ 2 * ((1 + Real.tanh (2 * t)) * (1 - Real.tanh (2 * t))) = 1 := by
    have h := one_sub_tanh_sq (2 * t)
    have hch2 : Real.cosh (2 * t) ^ 2 ≠ 0 := pow_ne_zero 2 hch
    rw [inv_pow] at h
    have h' : (1 + Real.tanh (2 * t)) * (1 - Real.tanh (2 * t)) = (Real.cosh (2 * t) ^ 2)⁻¹ := by
      linarith
    rw [h', mul_inv_cancel₀ hch2]
  have hsqrt_ne : Real.sqrt (1 + Real.tanh (2 * t)) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  field_simp [hch, hsqrt_ne]
  rw [hsq]
  linarith

private lemma hasDerivAt_sqrt_one_sub_tanh_two (t : ℝ) :
    HasDerivAt (fun s => Real.sqrt (1 - Real.tanh (2 * s)))
      (-((1 + Real.tanh (2 * t)) * Real.sqrt (1 - Real.tanh (2 * t)))) t := by
  have hm : 0 < 1 - Real.tanh (2 * t) := by linarith [Real.tanh_lt_one (2 * t)]
  have hch : Real.cosh (2 * t) ≠ 0 := (Real.cosh_pos (2 * t)).ne'
  have htanh : HasDerivAt (fun s => Real.tanh (2 * s)) (2 / Real.cosh (2 * t) ^ 2) t := by
    have h1 := (Real.hasDerivAt_tanh (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)
    refine h1.congr_deriv ?_
    ring
  have h1 := (htanh.const_sub 1).sqrt hm.ne'
  refine h1.congr_deriv ?_
  have hsq : Real.sqrt (1 - Real.tanh (2 * t)) ^ 2 = 1 - Real.tanh (2 * t) :=
    Real.sq_sqrt hm.le
  have h1sub : Real.cosh (2 * t) ^ 2 * ((1 + Real.tanh (2 * t)) * (1 - Real.tanh (2 * t))) = 1 := by
    have h := one_sub_tanh_sq (2 * t)
    have hch2 : Real.cosh (2 * t) ^ 2 ≠ 0 := pow_ne_zero 2 hch
    rw [inv_pow] at h
    have h' : (1 + Real.tanh (2 * t)) * (1 - Real.tanh (2 * t)) = (Real.cosh (2 * t) ^ 2)⁻¹ := by
      linarith
    rw [h', mul_inv_cancel₀ hch2]
  have hsqrt_ne : Real.sqrt (1 - Real.tanh (2 * t)) ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
  field_simp [hch, hsqrt_ne]
  rw [hsq]
  linarith

private lemma hasDerivAt_stdGaussAlpha (t : ℝ) :
    HasDerivAt stdGaussAlpha (stdGaussBeta t - Real.tanh (2 * t) * stdGaussAlpha t) t := by
  have hsum := ((hasDerivAt_sqrt_one_add_tanh_two t).add
    (hasDerivAt_sqrt_one_sub_tanh_two t)).div_const 2
  refine hsum.congr_deriv ?_
  rw [stdGaussAlpha_def, stdGaussBeta_def]
  ring

private lemma hasDerivAt_stdGaussBeta (t : ℝ) :
    HasDerivAt stdGaussBeta (stdGaussAlpha t - Real.tanh (2 * t) * stdGaussBeta t) t := by
  have hsub := ((hasDerivAt_sqrt_one_add_tanh_two t).sub
    (hasDerivAt_sqrt_one_sub_tanh_two t)).div_const 2
  refine hsub.congr_deriv ?_
  rw [stdGaussAlpha_def, stdGaussBeta_def]
  ring

/-- The standard Gaussian trajectory `X_t(ω)` satisfies `Ẋ_t = v₁(t, (X_t, Y_t))` everywhere. -/
theorem stdGauss_hasDerivAt_X {n : ℕ} (t : ℝ) (ω : E n × E n) :
    HasDerivAt (fun s => stdGaussX s ω)
      (stdGaussV₁ t (stdGaussX t ω, stdGaussY t ω)) t := by
  have h1 := ((hasDerivAt_stdGaussAlpha t).smul_const ω.1).add
    ((hasDerivAt_stdGaussBeta t).smul_const ω.2)
  refine h1.congr_deriv ?_
  simp only [stdGaussV₁_apply, stdGaussX_apply, stdGaussY_apply, sub_smul, smul_add, mul_smul]
  abel

/-- The standard Gaussian trajectory `Y_t(ω)` satisfies `Ẏ_t = v₂(t, (X_t, Y_t))` everywhere. -/
theorem stdGauss_hasDerivAt_Y {n : ℕ} (t : ℝ) (ω : E n × E n) :
    HasDerivAt (fun s => stdGaussY s ω)
      (stdGaussV₂ t (stdGaussX t ω, stdGaussY t ω)) t := by
  have h1 := ((hasDerivAt_stdGaussBeta t).smul_const ω.1).add
    ((hasDerivAt_stdGaussAlpha t).smul_const ω.2)
  refine h1.congr_deriv ?_
  simp only [stdGaussV₂_apply, stdGaussX_apply, stdGaussY_apply, sub_smul, smul_add, mul_smul]
  abel

/-- The invertible continuous linear map `ω ↦ (stdGaussX t ω, stdGaussY t ω)` on `ℝ^n × ℝ^n`. -/
noncomputable def stdGaussLinEquiv (n : ℕ) (t : ℝ) : (E n × E n) ≃L[ℝ] (E n × E n) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun ω => (stdGaussX t ω, stdGaussY t ω)
      invFun := fun z =>
        (Real.cosh (2 * t) • (stdGaussAlpha t • z.1 - stdGaussBeta t • z.2),
         Real.cosh (2 * t) • (-stdGaussBeta t • z.1 + stdGaussAlpha t • z.2))
      map_add' := fun ω₁ ω₂ => by
        ext i <;> simp [stdGaussX_apply, stdGaussY_apply] <;> ring
      map_smul' := fun r ω => by
        ext i <;> simp [stdGaussX_apply, stdGaussY_apply] <;> ring
      left_inv := fun ω => by
        have hch : Real.cosh (2 * t) ≠ 0 := (Real.cosh_pos (2 * t)).ne'
        have h1 : Real.cosh (2 * t) * (stdGaussAlpha t ^ 2 - stdGaussBeta t ^ 2) = 1 := by
          rw [stdGaussAlpha_sq_sub_beta_sq t, mul_inv_cancel₀ hch]
        ext i
        · simp only [stdGaussX_apply, stdGaussY_apply, PiLp.smul_apply, PiLp.sub_apply,
            PiLp.add_apply, smul_eq_mul]
          calc Real.cosh (2 * t) *
                (stdGaussAlpha t * (stdGaussAlpha t * ω.1 i + stdGaussBeta t * ω.2 i) -
                  stdGaussBeta t * (stdGaussBeta t * ω.1 i + stdGaussAlpha t * ω.2 i))
              = (Real.cosh (2 * t) * (stdGaussAlpha t ^ 2 - stdGaussBeta t ^ 2)) * ω.1 i := by
                ring
            _ = ω.1 i := by rw [h1, one_mul]
        · simp only [stdGaussX_apply, stdGaussY_apply, PiLp.smul_apply, PiLp.add_apply,
            smul_eq_mul]
          calc Real.cosh (2 * t) *
                (-stdGaussBeta t * (stdGaussAlpha t * ω.1 i + stdGaussBeta t * ω.2 i) +
                  stdGaussAlpha t * (stdGaussBeta t * ω.1 i + stdGaussAlpha t * ω.2 i))
              = (Real.cosh (2 * t) * (stdGaussAlpha t ^ 2 - stdGaussBeta t ^ 2)) * ω.2 i := by
                ring
            _ = ω.2 i := by rw [h1, one_mul]
      right_inv := fun z => by
        have hch : Real.cosh (2 * t) ≠ 0 := (Real.cosh_pos (2 * t)).ne'
        have h1 : Real.cosh (2 * t) * (stdGaussAlpha t ^ 2 - stdGaussBeta t ^ 2) = 1 := by
          rw [stdGaussAlpha_sq_sub_beta_sq t, mul_inv_cancel₀ hch]
        ext i
        · simp only [stdGaussX_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply,
            smul_eq_mul]
          calc stdGaussAlpha t *
                  (Real.cosh (2 * t) * (stdGaussAlpha t * z.1 i - stdGaussBeta t * z.2 i)) +
                stdGaussBeta t *
                  (Real.cosh (2 * t) * (-stdGaussBeta t * z.1 i + stdGaussAlpha t * z.2 i))
              = (Real.cosh (2 * t) * (stdGaussAlpha t ^ 2 - stdGaussBeta t ^ 2)) * z.1 i := by
                ring
            _ = z.1 i := by rw [h1, one_mul]
        · simp only [stdGaussY_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply,
            smul_eq_mul]
          calc stdGaussBeta t *
                  (Real.cosh (2 * t) * (stdGaussAlpha t * z.1 i - stdGaussBeta t * z.2 i)) +
                stdGaussAlpha t *
                  (Real.cosh (2 * t) * (-stdGaussBeta t * z.1 i + stdGaussAlpha t * z.2 i))
              = (Real.cosh (2 * t) * (stdGaussAlpha t ^ 2 - stdGaussBeta t ^ 2)) * z.2 i := by
                ring
            _ = z.2 i := by rw [h1, one_mul] }

@[simp]
lemma stdGaussLinEquiv_apply (n : ℕ) (t : ℝ) (ω : E n × E n) :
    stdGaussLinEquiv n t ω = (stdGaussX t ω, stdGaussY t ω) := by
  rfl

/-- The joint law of `(stdGaussX t, stdGaussY t)` is the pushforward of `stdGaussProd n` by the
invertible continuous linear equivalence `stdGaussLinEquiv n t`. -/
theorem stdGauss_jointLaw_eq_affine (n : ℕ) (t : ℝ) :
    jointLaw (stdGaussProd n) stdGaussX stdGaussY t =
      (stdGaussProd n).map (stdGaussLinEquiv n t) := by
  rw [jointLaw_def]
  congr 1

/-- Smoothness of the quadratic cost `l2Cost`. -/
private theorem contDiff_l2Cost_aux {n : ℕ} : ContDiff ℝ 1 (l2Cost (n := n)) := by
  have heq : (l2Cost (n := n)) = fun z => (1 / 2 : ℝ) * ⟪z.1 - z.2, z.1 - z.2⟫_ℝ := by
    funext z
    rw [l2Cost_apply, real_inner_self_eq_norm_sq]
  rw [heq]
  exact contDiff_const.mul ((contDiff_fst.sub contDiff_snd).inner ℝ (contDiff_fst.sub contDiff_snd))

/-- Explicit partial gradient `∇_x l2Cost (x, y) = x - y`. -/
private theorem gradX_l2Cost_aux {n : ℕ} (z : E n × E n) : gradX l2Cost z = z.1 - z.2 := by
  apply (InnerProductSpace.toDual ℝ (E n)).injective
  ext u
  rw [InnerProductSpace.toDual_apply_apply, inner_gradX]
  have h1 : HasFDerivAt (fun x : E n => (1 / 2 : ℝ) * ⟪x - z.2, x - z.2⟫_ℝ)
      ((1 / 2 : ℝ) • ((InnerProductSpace.toDual ℝ (E n) (z.1 - z.2)) +
        (InnerProductSpace.toDual ℝ (E n) (z.1 - z.2)))) z.1 := by
    have hs : HasFDerivAt (fun x : E n => x - z.2) (ContinuousLinearMap.id ℝ (E n)) z.1 :=
      (hasFDerivAt_id z.1).sub_const z.2
    have hi := hs.inner ℝ hs
    have hmul := hi.const_mul (1 / 2 : ℝ)
    refine hmul.congr_fderiv ?_
    ext v
    simp [real_inner_comm, inner_sub_right]
    ring
  have heq : (fun x : E n => l2Cost (x, z.2)) =
      fun x : E n => (1 / 2 : ℝ) * ⟪x - z.2, x - z.2⟫_ℝ := by
    funext x
    rw [l2Cost_apply, real_inner_self_eq_norm_sq]
  rw [heq, h1.fderiv]
  simp
  ring

/-- Explicit partial gradient `∇_y l2Cost (x, y) = y - x`. -/
private theorem gradY_l2Cost_aux {n : ℕ} (z : E n × E n) : gradY l2Cost z = z.2 - z.1 := by
  apply (InnerProductSpace.toDual ℝ (E n)).injective
  ext w
  rw [InnerProductSpace.toDual_apply_apply, inner_gradY]
  have h1 : HasFDerivAt (fun y : E n => (1 / 2 : ℝ) * ⟪z.1 - y, z.1 - y⟫_ℝ)
      ((1 / 2 : ℝ) • ((InnerProductSpace.toDual ℝ (E n) (z.2 - z.1)) +
        (InnerProductSpace.toDual ℝ (E n) (z.2 - z.1)))) z.2 := by
    have hs : HasFDerivAt (fun y : E n => z.1 - y) (-ContinuousLinearMap.id ℝ (E n)) z.2 :=
      (hasFDerivAt_id z.2).const_sub z.1
    have hi := hs.inner ℝ hs
    have hmul := hi.const_mul (1 / 2 : ℝ)
    refine hmul.congr_fderiv ?_
    ext v
    simp [inner_neg_left, inner_neg_right, real_inner_comm, inner_sub_right]
    ring
  have heq : (fun y : E n => l2Cost (z.1, y)) =
      fun y : E n => (1 / 2 : ℝ) * ⟪z.1 - y, z.1 - y⟫_ℝ := by
    funext y
    rw [l2Cost_apply, real_inner_self_eq_norm_sq]
  rw [heq, h1.fderiv]
  simp
  ring

/-- `stdGaussProd n` is a probability measure. -/
theorem isProbabilityMeasure_stdGaussProd (n : ℕ) :
    IsProbabilityMeasure (stdGaussProd n) := by
  rw [stdGaussProd_def]
  infer_instance

/-- The norm `ω ↦ ‖ω‖` lies in `L²(stdGaussProd n)`. -/
private lemma memLp_norm_stdGaussProd (n : ℕ) :
    MemLp (fun ω : E n × E n => ‖ω‖) 2 (stdGaussProd n) := by
  set μ : Measure (E n) := multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)
  have hμ_isGauss : IsGaussian μ := by
    change IsGaussian (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ))
    rw [multivariateGaussian_zero_one]
    exact isGaussian_stdGaussian
  have hμ_gauss : HasGaussianLaw id μ := IsGaussian.hasGaussianLaw_id
  have hμ_lp : MemLp (id : E n → E n) 2 μ := hμ_gauss.memLp_two
  have hfst_lp : MemLp (Prod.fst : E n × E n → E n) 2 (stdGaussProd n) := by
    have hmap : (stdGaussProd n).map (Prod.fst : E n × E n → E n) = μ := by
      rw [stdGaussProd_def, Measure.map_fst_prod, measure_univ, one_smul]
    rw [← hmap] at hμ_lp
    exact (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mp hμ_lp
  have hsnd_lp : MemLp (Prod.snd : E n × E n → E n) 2 (stdGaussProd n) := by
    have hmap : (stdGaussProd n).map (Prod.snd : E n × E n → E n) = μ := by
      rw [stdGaussProd_def, Measure.map_snd_prod, measure_univ, one_smul]
    rw [← hmap] at hμ_lp
    exact (memLp_map_measure_iff aestronglyMeasurable_id measurable_snd.aemeasurable).mp hμ_lp
  refine (hfst_lp.norm.add hsnd_lp.norm).mono' continuous_norm.aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (norm_nonneg ω), Prod.norm_def]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

/-- Any continuous linear map on `ℝ^n × ℝ^n` lies in `L²(stdGaussProd n)`. -/
private lemma memLp_clm_stdGaussProd {n : ℕ} (L : (E n × E n) →L[ℝ] E n) :
    MemLp (fun ω : E n × E n => L ω) 2 (stdGaussProd n) := by
  refine ((memLp_norm_stdGaussProd n).const_mul ‖L‖).mono' L.continuous.aestronglyMeasurable ?_
  filter_upwards with ω
  exact L.le_opNorm ω

/-- The explicit standard Gaussian flow satisfies `ODERegularity` for the quadratic `L²` cost
in every dimension `n : ℕ`. -/
theorem stdGauss_ODERegularity (n : ℕ) :
    have : IsProbabilityMeasure (stdGaussProd n) := isProbabilityMeasure_stdGaussProd n
    ODERegularity (stdGaussProd n) stdGaussX stdGaussY stdGaussV₁ stdGaussV₂ l2Cost := by
  have : IsProbabilityMeasure (stdGaussProd n) := isProbabilityMeasure_stdGaussProd n
  have hX_clm : ∀ t : ℝ, ∃ L : (E n × E n) →L[ℝ] E n, (stdGaussX t : E n × E n → E n) = L := by
    intro t
    refine ⟨stdGaussAlpha t • ContinuousLinearMap.fst ℝ (E n) (E n) +
      stdGaussBeta t • ContinuousLinearMap.snd ℝ (E n) (E n), ?_⟩
    funext ω; rfl
  have hY_clm : ∀ t : ℝ, ∃ L : (E n × E n) →L[ℝ] E n, (stdGaussY t : E n × E n → E n) = L := by
    intro t
    refine ⟨stdGaussBeta t • ContinuousLinearMap.fst ℝ (E n) (E n) +
      stdGaussAlpha t • ContinuousLinearMap.snd ℝ (E n) (E n), ?_⟩
    funext ω; rfl
  have hv₁_clm : ∀ t : ℝ, ∃ L : (E n × E n) →L[ℝ] E n, (stdGaussV₁ t : E n × E n → E n) = L := by
    intro t
    refine ⟨ContinuousLinearMap.snd ℝ (E n) (E n) -
      Real.tanh (2 * t) • ContinuousLinearMap.fst ℝ (E n) (E n), ?_⟩
    funext z; rfl
  have hv₂_clm : ∀ t : ℝ, ∃ L : (E n × E n) →L[ℝ] E n, (stdGaussV₂ t : E n × E n → E n) = L := by
    intro t
    refine ⟨ContinuousLinearMap.fst ℝ (E n) (E n) -
      Real.tanh (2 * t) • ContinuousLinearMap.snd ℝ (E n) (E n), ?_⟩
    funext z; rfl
  refine
    { measurable_X := fun t _ => by
        obtain ⟨L, hL⟩ := hX_clm t
        rw [hL]; exact L.continuous.measurable
      measurable_Y := fun t _ => by
        obtain ⟨L, hL⟩ := hY_clm t
        rw [hL]; exact L.continuous.measurable
      memLp_X := fun t _ => by
        obtain ⟨L, hL⟩ := hX_clm t
        rw [hL]; exact memLp_clm_stdGaussProd L
      memLp_Y := fun t _ => by
        obtain ⟨L, hL⟩ := hY_clm t
        rw [hL]; exact memLp_clm_stdGaussProd L
      hasDensity := fun t _ => by
        have hpos : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := Matrix.PosDef.one
        have hgauss_dens : multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ) =
            volume.withDensity (TauCeti.Probability.multivariateGaussianPDF 0 1) :=
          TauCeti.Probability.multivariateGaussian_eq_withDensity hpos 0
        have hprod_dens : stdGaussProd n = volume.withDensity (fun z : E n × E n =>
            TauCeti.Probability.multivariateGaussianPDF 0 (1 : Matrix (Fin n) (Fin n) ℝ) z.1 *
            TauCeti.Probability.multivariateGaussianPDF 0 (1 : Matrix (Fin n) (Fin n) ℝ) z.2) := by
          rw [stdGaussProd_def, hgauss_dens, MeasureTheory.prod_withDensity
            (TauCeti.Probability.measurable_multivariateGaussianPDF 0 1)
            (TauCeti.Probability.measurable_multivariateGaussianPDF 0 1)]
          rfl
        let A := stdGaussLinEquiv n t
        let cdet : ℝ := |(LinearMap.det (A : (E n × E n) →ₗ[ℝ] (E n × E n)))⁻¹|
        let ρ : E n × E n → ℝ := fun z =>
          cdet * (TauCeti.Probability.multivariateGaussianPDFReal 0 1 (A.symm z).1 *
            TauCeti.Probability.multivariateGaussianPDFReal 0 1 (A.symm z).2)
        have hρ_nonneg : ∀ z, 0 ≤ ρ z := fun z =>
          mul_nonneg (abs_nonneg _)
            (mul_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 1 _)
              (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 1 _))
        have hρ_meas : Measurable ρ := by
          refine measurable_const.mul ?_
          exact ((TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 1).comp
            (measurable_fst.comp A.symm.continuous.measurable)).mul
            ((TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 1).comp
              (measurable_snd.comp A.symm.continuous.measurable))
        have hvol_haar : (volume : Measure (E n × E n)).IsAddHaarMeasure := by
          rw [Measure.volume_eq_prod]
          infer_instance
        have hlaw : jointLaw (stdGaussProd n) stdGaussX stdGaussY t =
            volume.withDensity fun z => ENNReal.ofReal (ρ z) := by
          rw [stdGauss_jointLaw_eq_affine, hprod_dens]
          have h0 : (⇑(stdGaussLinEquiv n t) : E n × E n → E n × E n) =
              fun x => (0 : E n × E n) + A x := by
            funext x; simp [A]
          rw [h0, Measure.map_affine_withDensity volume A 0]
          congr 1
          funext z
          simp only [sub_zero, TauCeti.Probability.multivariateGaussianPDF_def, ρ, cdet]
          rw [← ENNReal.ofReal_mul (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 1 _),
            ← ENNReal.ofReal_mul (abs_nonneg _)]
        have hρ_int : Integrable ρ volume := by
          refine ⟨hρ_meas.aestronglyMeasurable, ?_⟩
          rw [HasFiniteIntegral]
          have hlint : (∫⁻ z, ‖ρ z‖ₑ ∂volume) =
              (jointLaw (stdGaussProd n) stdGaussX stdGaussY t) Set.univ := by
            rw [hlaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
            refine lintegral_congr fun z => ?_
            exact Real.eNorm_eq_ofReal (hρ_nonneg z)
          rw [hlint, stdGauss_jointLaw_eq_affine, Measure.map_apply A.continuous.measurable
            MeasurableSet.univ, Set.preimage_univ, measure_univ]
          exact ENNReal.one_lt_top
        exact ⟨ρ, hρ_nonneg, hρ_int, hlaw⟩
      memLp_v₁ := fun t _ => by
        rw [stdGauss_jointLaw_eq_affine]
        obtain ⟨L, hL⟩ := hv₁_clm t
        rw [hL, memLp_map_measure_iff L.continuous.aestronglyMeasurable
          (stdGaussLinEquiv n t).continuous.measurable.aemeasurable]
        exact memLp_clm_stdGaussProd (L.comp (stdGaussLinEquiv n t).toContinuousLinearMap)
      memLp_v₂ := fun t _ => by
        rw [stdGauss_jointLaw_eq_affine]
        obtain ⟨L, hL⟩ := hv₂_clm t
        rw [hL, memLp_map_measure_iff L.continuous.aestronglyMeasurable
          (stdGaussLinEquiv n t).continuous.measurable.aemeasurable]
        exact memLp_clm_stdGaussProd (L.comp (stdGaussLinEquiv n t).toContinuousLinearMap)
      contDiff_c := contDiff_l2Cost_aux
      grad_linear_growth := by
        refine ⟨2, by norm_num, fun z => ?_⟩
        rw [gradX_l2Cost_aux, gradY_l2Cost_aux]
        have h1 : ‖z.1 - z.2‖ ≤ ‖z.1‖ + ‖z.2‖ := norm_sub_le _ _
        have h2 : ‖z.2 - z.1‖ ≤ ‖z.2‖ + ‖z.1‖ := norm_sub_le _ _
        linarith
      hasDerivWithinAt_X :=
        Filter.Eventually.of_forall fun ω t _ => (stdGauss_hasDerivAt_X t ω).hasDerivWithinAt
      hasDerivWithinAt_Y :=
        Filter.Eventually.of_forall fun ω t _ => (stdGauss_hasDerivAt_Y t ω).hasDerivWithinAt
      loc_L2_dom := fun t₀ _ => by
        refine ⟨1, zero_lt_one, fun ω => 24 * ‖ω‖, ?_, ?_⟩
        · exact (memLp_norm_stdGaussProd n).const_mul 24
        · refine Filter.Eventually.of_forall fun ω t _ => ?_
          have htp : 1 + Real.tanh (2 * t) ≤ 4 := by linarith [Real.tanh_lt_one (2 * t)]
          have htm : 1 - Real.tanh (2 * t) ≤ 4 := by linarith [neg_one_lt_tanh (2 * t)]
          have hsqrt4 : Real.sqrt 4 = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          have hsp : Real.sqrt (1 + Real.tanh (2 * t)) ≤ 2 :=
            (Real.sqrt_le_sqrt htp).trans_eq hsqrt4
          have hsm : Real.sqrt (1 - Real.tanh (2 * t)) ≤ 2 :=
            (Real.sqrt_le_sqrt htm).trans_eq hsqrt4
          have hsp0 : 0 ≤ Real.sqrt (1 + Real.tanh (2 * t)) := Real.sqrt_nonneg _
          have hsm0 : 0 ≤ Real.sqrt (1 - Real.tanh (2 * t)) := Real.sqrt_nonneg _
          have hα : |stdGaussAlpha t| ≤ 2 := by
            rw [stdGaussAlpha_def, abs_le]; constructor <;> linarith
          have hβ : |stdGaussBeta t| ≤ 2 := by
            rw [stdGaussBeta_def, abs_le]; constructor <;> linarith
          have htanh : |Real.tanh (2 * t)| ≤ 1 := by
            rw [abs_le]
            exact ⟨(neg_one_lt_tanh (2 * t)).le, (Real.tanh_lt_one (2 * t)).le⟩
          have hX : ‖stdGaussX t ω‖ ≤ 4 * ‖ω‖ := by
            calc ‖stdGaussX t ω‖
                ≤ ‖stdGaussAlpha t • ω.1‖ + ‖stdGaussBeta t • ω.2‖ := norm_add_le _ _
              _ = |stdGaussAlpha t| * ‖ω.1‖ + |stdGaussBeta t| * ‖ω.2‖ := by
                  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
              _ ≤ 2 * ‖ω‖ + 2 * ‖ω‖ :=
                  add_le_add (mul_le_mul hα (norm_fst_le ω) (norm_nonneg _) (by norm_num))
                    (mul_le_mul hβ (norm_snd_le ω) (norm_nonneg _) (by norm_num))
              _ = 4 * ‖ω‖ := by ring
          have hY : ‖stdGaussY t ω‖ ≤ 4 * ‖ω‖ := by
            calc ‖stdGaussY t ω‖
                ≤ ‖stdGaussBeta t • ω.1‖ + ‖stdGaussAlpha t • ω.2‖ := norm_add_le _ _
              _ = |stdGaussBeta t| * ‖ω.1‖ + |stdGaussAlpha t| * ‖ω.2‖ := by
                  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
              _ ≤ 2 * ‖ω‖ + 2 * ‖ω‖ :=
                  add_le_add (mul_le_mul hβ (norm_fst_le ω) (norm_nonneg _) (by norm_num))
                    (mul_le_mul hα (norm_snd_le ω) (norm_nonneg _) (by norm_num))
              _ = 4 * ‖ω‖ := by ring
          have hv₁ : ‖stdGaussV₁ t (stdGaussX t ω, stdGaussY t ω)‖ ≤ 8 * ‖ω‖ := by
            calc ‖stdGaussV₁ t (stdGaussX t ω, stdGaussY t ω)‖
                ≤ ‖stdGaussY t ω‖ + ‖Real.tanh (2 * t) • stdGaussX t ω‖ := norm_sub_le _ _
              _ = ‖stdGaussY t ω‖ + |Real.tanh (2 * t)| * ‖stdGaussX t ω‖ := by
                  rw [norm_smul, Real.norm_eq_abs]
              _ ≤ 4 * ‖ω‖ + 1 * (4 * ‖ω‖) :=
                  add_le_add hY (mul_le_mul htanh hX (norm_nonneg _) zero_le_one)
              _ = 8 * ‖ω‖ := by ring
          have hv₂ : ‖stdGaussV₂ t (stdGaussX t ω, stdGaussY t ω)‖ ≤ 8 * ‖ω‖ := by
            calc ‖stdGaussV₂ t (stdGaussX t ω, stdGaussY t ω)‖
                ≤ ‖stdGaussX t ω‖ + ‖Real.tanh (2 * t) • stdGaussY t ω‖ := norm_sub_le _ _
              _ = ‖stdGaussX t ω‖ + |Real.tanh (2 * t)| * ‖stdGaussY t ω‖ := by
                  rw [norm_smul, Real.norm_eq_abs]
              _ ≤ 4 * ‖ω‖ + 1 * (4 * ‖ω‖) :=
                  add_le_add hX (mul_le_mul htanh hY (norm_nonneg _) zero_le_one)
              _ = 8 * ‖ω‖ := by ring
          linarith }

end Papers.arxiv_2410_08060
