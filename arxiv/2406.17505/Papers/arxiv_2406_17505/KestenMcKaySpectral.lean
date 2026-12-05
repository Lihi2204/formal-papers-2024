module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yulin Gong, Wenbo Li, Shiping Liu,
   "Discrete trace formulas and holomorphic functional calculus for the adjacency matrix of
   regular graphs", arXiv:2406.17505 (v3), https://arxiv.org/abs/2406.17505. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17505.NonBacktrackingOp
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.Probability.Distributions.Semicircle.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Cosine.Transfer
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Measure
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality

/-!
# Kesten–McKay Measure, Empirical Spectral Measures, and Chebyshev Moments

This module formalizes Sections 2.2 and 2.3 (including Theorem 2.1) of Gong, Li, and Liu
(*Discrete trace formulas and holomorphic functional calculus for the adjacency matrix of
regular graphs*, `arXiv:2406.17505v3`) under standard Lean axioms:

- The Kesten–McKay distribution `kestenMcKayMeasure` ($\mu_q$, `Definition \ref{kestenmckay}`), its
  arcsine specialization at $q = 1$, probability measure normalization, and semicircular limit
  `kestenMcKaySemicircleMeasure` ($\mu_\infty$) as $q \to \infty$.
- Normalized empirical spectral measure `graphSpectralMeasure` ($\mu_G$,
  `Definition \ref{spectralmeasure}`), eigenvalue sum and trace moment identities.
- Orthogonality and $L^2(\mathbb{R}, \mu_q)$ completeness of $\{X_{r,q}\}$
  (`Lemma \ref{lemma:orthogonal}`, eq. `\eqref{orthogonalrelation}`), the Vieta–Fibonacci tree
  moment formula `integral_vietaFibonacci_kestenMcKayMeasure` (`Lemma \ref{Xrandmuq}`), the
  geometric Chebyshev moment formulas (`\eqref{1stchebgeo}`, `\eqref{2ndchebgeo}`), and
  Theorem 2.1 (`\label{primethm}`, eq. `\eqref{circuitnumber}`,
  `integral_vietaLucas_graphSpectralMeasure`).
-/

public section

namespace Papers.arxiv_2406_17505

open Filter MeasureTheory Polynomial TauCeti TauCeti.SerreGraph Topology
open PaperLib PaperLib.Polynomial
open scoped BigOperators ENNReal

/-! ### 3. Kesten–McKay Distribution and Semicircle Limit (Definition 2.5 & Lemma 2.4) -/

section KestenMcKay

/-- Real-valued density of the Kesten–McKay distribution $\mu_q$ supported on $[-2, 2]$
(`Definition \ref{kestenmckay}`). -/
noncomputable def kestenMcKayPDFReal (q : ℝ) (x : ℝ) : ℝ :=
  (Set.Icc (-2 : ℝ) 2).indicator
    (fun x => (1 / (2 * Real.pi)) *
      ((q + 1) * Real.sqrt (4 - x ^ 2) /
        ((q ^ (-(1 / 2 : ℝ)) + q ^ (1 / 2 : ℝ)) ^ 2 - x ^ 2))) x

/-- The Kesten–McKay measure $\mu_q$ on $\mathbb{R}$ (`Definition \ref{kestenmckay}`). -/
noncomputable def kestenMcKayMeasure (q : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (kestenMcKayPDFReal q x))

/-- Definitional unfolding of `kestenMcKayMeasure`. -/
theorem kestenMcKayMeasure_def (q : ℝ) :
    kestenMcKayMeasure q =
      volume.withDensity (fun x => ENNReal.ofReal (kestenMcKayPDFReal q x)) := by
  unfold kestenMcKayMeasure; rfl

/-- The radius-$2$ Wigner semicircle measure $\mu_\infty$, obtained as the pushforward of
`TauCeti.Probability.semicircleMeasure` under $x \mapsto 2 x$. -/
noncomputable def kestenMcKaySemicircleMeasure : Measure ℝ :=
  TauCeti.Probability.semicircleMeasure.map (fun x => 2 * x)

/-- Definitional unfolding of `kestenMcKaySemicircleMeasure`. -/
theorem kestenMcKaySemicircleMeasure_def :
    kestenMcKaySemicircleMeasure =
      TauCeti.Probability.semicircleMeasure.map (fun x => 2 * x) := by
  unfold kestenMcKaySemicircleMeasure; rfl

/-- Vanishing of `kestenMcKayPDFReal q x` outside `[-2, 2]`. -/
theorem kestenMcKayPDFReal_eq_zero_of_notMem_Icc {q x : ℝ} (hx : x ∉ Set.Icc (-2 : ℝ) 2) :
    kestenMcKayPDFReal q x = 0 :=
  Set.indicator_of_notMem hx _

/-- Explicit density formula for `kestenMcKayPDFReal q x` on `[-2, 2]`. -/
theorem kestenMcKayPDFReal_of_mem_Icc {q x : ℝ} (hx : x ∈ Set.Icc (-2 : ℝ) 2) :
    kestenMcKayPDFReal q x =
      (1 / (2 * Real.pi)) * ((q + 1) * Real.sqrt (4 - x ^ 2) /
        ((q ^ (-(1 / 2 : ℝ)) + q ^ (1 / 2 : ℝ)) ^ 2 - x ^ 2)) :=
  Set.indicator_of_mem hx _

private lemma kestenMcKayDenom_ge_four_sub_sq {q x : ℝ} (hq : 1 ≤ q) :
    4 - x ^ 2 ≤ (q ^ (-(1 / 2 : ℝ)) + q ^ (1 / 2 : ℝ)) ^ 2 - x ^ 2 := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hprod : q ^ (-(1 / 2 : ℝ)) * q ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hq_pos]; norm_num
  have hsq : 0 ≤ (q ^ (1 / 2 : ℝ) - q ^ (-(1 / 2 : ℝ))) ^ 2 := sq_nonneg _
  have hsum_sq : 4 ≤ (q ^ (-(1 / 2 : ℝ)) + q ^ (1 / 2 : ℝ)) ^ 2 := by nlinarith [hprod, hsq]
  linarith

private lemma kestenMcKayDenom_four_lt {q : ℝ} (hq : 1 < q) :
    4 < (q ^ (-(1 / 2 : ℝ)) + q ^ (1 / 2 : ℝ)) ^ 2 := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hprod : q ^ (-(1 / 2 : ℝ)) * q ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hq_pos]; norm_num
  have hne : q ^ (1 / 2 : ℝ) ≠ q ^ (-(1 / 2 : ℝ)) := by
    intro heq
    have h1 : (q ^ (1 / 2 : ℝ)) ^ 2 = 1 := by
      calc (q ^ (1 / 2 : ℝ)) ^ 2 = q ^ (1 / 2 : ℝ) * q ^ (-(1 / 2 : ℝ)) := by rw [sq, heq]
        _ = 1 := by rw [mul_comm, hprod]
    have hq_half : (q ^ (1 / 2 : ℝ)) ^ 2 = q := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]; norm_num
    linarith
  have hsq_pos : 0 < (q ^ (1 / 2 : ℝ) - q ^ (-(1 / 2 : ℝ))) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  nlinarith [hprod, hsq_pos]

/-- Nonnegativity of `kestenMcKayPDFReal q x` for `1 ≤ q`. -/
theorem kestenMcKayPDFReal_nonneg {q : ℝ} (hq : 1 ≤ q) (x : ℝ) :
    0 ≤ kestenMcKayPDFReal q x := by
  by_cases hx : x ∈ Set.Icc (-2 : ℝ) 2
  · rw [kestenMcKayPDFReal_of_mem_Icc hx]
    have h4 : 0 ≤ 4 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hden : 0 ≤ (q ^ (-(1 / 2 : ℝ)) + q ^ (1 / 2 : ℝ)) ^ 2 - x ^ 2 :=
      h4.trans (kestenMcKayDenom_ge_four_sub_sq hq)
    positivity
  · rw [kestenMcKayPDFReal_eq_zero_of_notMem_Icc hx]

/-- At $q = 1$, `kestenMcKayPDFReal 1 x` simplifies on $(-2, 2)$ to the arcsine density
$\frac{1}{\pi \sqrt{4 - x^2}}$ (`Lemma 2.4`, `main.tex:257-261`; `Definition \ref{kestenmckay}`). -/
theorem kestenMcKayPDFReal_one_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-2 : ℝ) 2) :
    kestenMcKayPDFReal 1 x = (1 / Real.pi) * (1 / Real.sqrt (4 - x ^ 2)) := by
  rw [kestenMcKayPDFReal_of_mem_Icc (Set.Ioo_subset_Icc_self hx)]
  have h4 : 0 < 4 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hsqrt : 0 < Real.sqrt (4 - x ^ 2) := Real.sqrt_pos.mpr h4
  simp only [Real.one_rpow]
  have hden : (1 + 1 : ℝ) ^ 2 - x ^ 2 = Real.sqrt (4 - x ^ 2) * Real.sqrt (4 - x ^ 2) := by
    rw [Real.mul_self_sqrt h4.le]; ring
  rw [hden]
  field_simp [Real.pi_ne_zero, hsqrt.ne']; norm_num

/-- Pointwise convergence of the Kesten–McKay density to the radius-$2$ Wigner semicircle density
$\frac{1}{2\pi} \sqrt{4 - x^2}$ on $(-2, 2)$ as $q \to \infty$. -/
theorem tendsto_kestenMcKayPDFReal_atTop {x : ℝ} (hx : x ∈ Set.Ioo (-2 : ℝ) 2) :
    Tendsto (fun q => kestenMcKayPDFReal q x) atTop
      (nhds ((1 / (2 * Real.pi)) * Real.sqrt (4 - x ^ 2))) := by
  have hx_icc : x ∈ Set.Icc (-2 : ℝ) 2 := Set.Ioo_subset_Icc_self hx
  have hrew : ∀ᶠ q : ℝ in atTop,
      kestenMcKayPDFReal q x =
        ((1 / (2 * Real.pi)) * Real.sqrt (4 - x ^ 2)) *
          ((1 + q⁻¹) / (q⁻¹ ^ 2 + (2 - x ^ 2) * q⁻¹ + 1)) := by
    refine (eventually_gt_atTop (0 : ℝ)).mono fun q hq => ?_
    rw [kestenMcKayPDFReal_of_mem_Icc hx_icc]
    have hprod : q ^ (-(1 / 2 : ℝ)) * q ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hq]; norm_num
    have hq_half : (q ^ (1 / 2 : ℝ)) ^ 2 = q := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]; norm_num
    have hq_nhalf : (q ^ (-(1 / 2 : ℝ))) ^ 2 = q⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
      have hexp2 : -(1 / 2 : ℝ) * (2 : ℕ) = -1 := by norm_num
      rw [hexp2, Real.rpow_neg_one]
    have hden_eq : (q ^ (-(1 / 2 : ℝ)) + q ^ (1 / 2 : ℝ)) ^ 2 - x ^ 2 =
        q * (q⁻¹ ^ 2 + (2 - x ^ 2) * q⁻¹ + 1) := by
      have hexp : (q ^ (-(1 / 2 : ℝ)) + q ^ (1 / 2 : ℝ)) ^ 2 - x ^ 2 =
          q⁻¹ + (2 - x ^ 2) + q := by
        calc (q ^ (-(1 / 2 : ℝ)) + q ^ (1 / 2 : ℝ)) ^ 2 - x ^ 2
            = (q ^ (-(1 / 2 : ℝ))) ^ 2 + 2 * (q ^ (-(1 / 2 : ℝ)) * q ^ (1 / 2 : ℝ)) +
                (q ^ (1 / 2 : ℝ)) ^ 2 - x ^ 2 := by ring
          _ = q⁻¹ + (2 - x ^ 2) + q := by rw [hq_nhalf, hprod, hq_half]; ring
      rw [hexp]; field_simp [hq.ne']
    rw [hden_eq]; field_simp [hq.ne', Real.pi_ne_zero]
  rw [tendsto_congr' hrew]
  have hinv : Tendsto (fun q : ℝ => q⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
  have hnum : Tendsto (fun q : ℝ => (1 : ℝ) + q⁻¹) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add hinv
  have hden : Tendsto (fun q : ℝ => q⁻¹ ^ 2 + (2 - x ^ 2) * q⁻¹ + 1) atTop (nhds 1) := by
    have h1 : Tendsto (fun q : ℝ => q⁻¹ ^ 2) atTop (nhds 0) := by simpa using hinv.pow 2
    have h2 : Tendsto (fun q : ℝ => (2 - x ^ 2) * q⁻¹) atTop (nhds 0) := by
      simpa using hinv.const_mul (2 - x ^ 2)
    simpa using (h1.add h2).add tendsto_const_nhds
  simpa using (hnum.div hden one_ne_zero).const_mul ((1 / (2 * Real.pi)) * Real.sqrt (4 - x ^ 2))

private lemma measurable_kestenMcKayPDFReal (q : ℝ) : Measurable (kestenMcKayPDFReal q) := by
  unfold kestenMcKayPDFReal
  exact (by fun_prop : Measurable fun x : ℝ =>
    (1 / (2 * Real.pi)) * ((q + 1) * Real.sqrt (4 - x ^ 2) /
      ((q ^ (-(1 / 2 : ℝ)) + q ^ (1 / 2 : ℝ)) ^ 2 - x ^ 2))).indicator measurableSet_Icc

/-- At $q = 1$, `kestenMcKayMeasure 1` equals the normalized pushforward of
`Polynomial.Chebyshev.measureT` under $t \mapsto 2 t$. -/
theorem kestenMcKayMeasure_one_eq_map_measureT :
    kestenMcKayMeasure 1 =
      (ENNReal.ofReal Real.pi⁻¹) •
        ((Polynomial.Chebyshev.measureT : Measure ℝ).map (fun t : ℝ => 2 * t)) := by
  have hmeas_2 : Measurable (fun t : ℝ => (2 : ℝ) * t) := by fun_prop
  rw [TauCeti.chebyshevMeasureT_eq_withDensity]
  ext s hs
  simp only [smul_apply, smul_eq_mul]
  rw [kestenMcKayMeasure, withDensity_apply _ hs, Measure.map_apply hmeas_2 hs,
    withDensity_apply _ (hmeas_2 hs), Measure.restrict_restrict (hmeas_2 hs)]
  have hscale : ∀ (g : ℝ → ℝ≥0∞), Measurable g →
      (∫⁻ t in (fun t : ℝ => 2 * t) ⁻¹' s ∩ Set.Ioc (-1 : ℝ) 1, g t) =
      (ENNReal.ofReal (1 / 2)) * ∫⁻ x in s ∩ Set.Ioc (-2 : ℝ) 2, g (x / 2) := by
    intro g hg
    have hset : (fun t : ℝ => 2 * t) ⁻¹' s ∩ Set.Ioc (-1 : ℝ) 1 =
        (fun t : ℝ => 2 * t) ⁻¹' (s ∩ Set.Ioc (-2 : ℝ) 2) := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
    have hg_half : Measurable (fun x : ℝ => g (x / 2)) := hg.comp (by fun_prop)
    have hmap := setLIntegral_map (μ := volume) (s := s ∩ Set.Ioc (-2 : ℝ) 2)
      (hs.inter measurableSet_Ioc) hg_half hmeas_2
    rw [Real.map_volume_mul_left (by norm_num : (2 : ℝ) ≠ 0), Measure.restrict_smul,
      lintegral_smul_measure, smul_eq_mul, show |(2 : ℝ)⁻¹| = 1 / 2 by norm_num] at hmap
    have hcomp : (fun t : ℝ => g ((2 * t) / 2)) = g := by ext t; congr 1; ring
    rw [hcomp] at hmap
    rw [hset, ← hmap]
  rw [hscale _ (by fun_prop)]
  have hae_s : (s ∩ Set.Ioc (-2 : ℝ) 2 : Set ℝ) =ᵐ[volume] (s ∩ Set.Ioo (-2 : ℝ) 2 : Set ℝ) :=
    ae_eq_set_inter .rfl Ioo_ae_eq_Ioc.symm
  rw [setLIntegral_congr hae_s]
  have hs_split : (∫⁻ x in s, ENNReal.ofReal (kestenMcKayPDFReal 1 x)) =
      ∫⁻ x in s ∩ Set.Ioo (-2 : ℝ) 2, ENNReal.ofReal (kestenMcKayPDFReal 1 x) := by
    rw [← lintegral_add_compl _ (measurableSet_Ioo (a := (-2 : ℝ)) (b := (2 : ℝ))),
      Measure.restrict_restrict measurableSet_Ioo, Set.inter_comm (Set.Ioo (-2 : ℝ) 2) s,
      Measure.restrict_restrict (measurableSet_Ioo (a := (-2 : ℝ)) (b := (2 : ℝ))).compl]
    have hzero : ∫⁻ x in (Set.Ioo (-2 : ℝ) 2)ᶜ ∩ s,
        ENNReal.ofReal (kestenMcKayPDFReal 1 x) = 0 := by
      refine setLIntegral_eq_zero ((measurableSet_Ioo.compl).inter hs) fun x hx => ?_
      by_cases hx_icc : x ∈ Set.Icc (-2 : ℝ) 2
      · have hbd : x = -2 ∨ x = 2 := by
          have : x ∉ Set.Ioo (-2 : ℝ) 2 := hx.1
          simp only [Set.mem_Ioo, not_and_or, not_lt] at this
          rcases this with hx1 | hx2
          · left; linarith [hx_icc.1]
          · right; linarith [hx_icc.2]
        rcases hbd with rfl | rfl <;> simp [kestenMcKayPDFReal] <;> norm_num
      · simp [kestenMcKayPDFReal_eq_zero_of_notMem_Icc hx_icc]
    rw [hzero, add_zero]
  rw [hs_split, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_nonneg),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun (hs.inter measurableSet_Ioo) fun x ⟨_, hx⟩ => ?_
  rw [kestenMcKayPDFReal_one_of_mem_Ioo hx, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h4 : 0 < 4 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have h1 : 0 < 1 - (x / 2) ^ 2 := by linarith
  have hsqrt : Real.sqrt (4 - x ^ 2) = 2 * Real.sqrt (1 - (x / 2) ^ 2) := by
    rw [show 4 - x ^ 2 = 4 * (1 - (x / 2) ^ 2) by ring, Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt, Real.sqrt_inv]
  field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr h1).ne']

private theorem intervalIntegral_Icc_two_eq_integral_cos {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ x in (-2 : ℝ)..2, g x =
      ∫ θ in (0 : ℝ)..Real.pi, g (2 * Real.cos θ) * (2 * Real.sin θ) := by
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun t : ℝ => 2 * Real.cos t) (-2 * Real.sin θ) θ := fun θ _ => by
    simpa [neg_mul] using ((Real.hasDerivAt_cos θ).const_mul (2 : ℝ))
  have hcont_deriv : ContinuousOn (fun θ : ℝ => -2 * Real.sin θ) (Set.uIcc (0 : ℝ) Real.pi) :=
    (by fun_prop : Continuous fun θ : ℝ => -2 * Real.sin θ).continuousOn
  have hcomp := intervalIntegral.integral_comp_mul_deriv hderiv hcont_deriv hg
  dsimp only [Function.comp] at hcomp
  simp only [Real.cos_zero, Real.cos_pi, mul_one, mul_neg] at hcomp
  norm_num at hcomp
  conv_rhs at hcomp => rw [intervalIntegral.integral_symm]
  have hneg : (∫ θ in (0 : ℝ)..Real.pi, g (2 * Real.cos θ) * (-2 * Real.sin θ)) =
      -(∫ θ in (0 : ℝ)..Real.pi, g (2 * Real.cos θ) * (2 * Real.sin θ)) := by
    have hfn : (fun θ : ℝ => g (2 * Real.cos θ) * (-2 * Real.sin θ)) =
        fun θ : ℝ => -(g (2 * Real.cos θ) * (2 * Real.sin θ)) := by ext θ; ring
    rw [hfn, intervalIntegral.integral_neg]
  linarith

private theorem integral_kestenMcKayMeasure_of_one_lt {q : ℝ} (hq : 1 < q) {f : ℝ → ℝ}
    (hf : Continuous f) :
    ∫ x, f x ∂kestenMcKayMeasure q =
      (2 * (q + 1) / Real.pi) *
        ∫ θ in (0 : ℝ)..Real.pi,
          f (2 * Real.cos θ) * (Real.sin θ ^ 2 / (q + q⁻¹ - 2 * Real.cos (2 * θ))) := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have h4_lt := kestenMcKayDenom_four_lt hq
  let c₀ : ℝ := (q ^ (-(1 / 2 : ℝ)) + q ^ (1 / 2 : ℝ)) ^ 2 - 4
  have hc₀_pos : 0 < c₀ := sub_pos.mpr h4_lt
  let w : ℝ → ℝ := fun x =>
    (1 / (2 * Real.pi)) * ((q + 1) * Real.sqrt (4 - x ^ 2) /
      max ((q ^ (-(1 / 2 : ℝ)) + q ^ (1 / 2 : ℝ)) ^ 2 - x ^ 2) c₀)
  have hw_cont : Continuous w := by
    unfold w
    refine continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop) fun x => ?_)
    exact ne_of_gt (lt_of_lt_of_le hc₀_pos (le_max_right _ _))
  have hw_eq : ∀ x ∈ Set.Icc (-2 : ℝ) 2, kestenMcKayPDFReal q x = w x := by
    intro x hx
    unfold kestenMcKayPDFReal w
    rw [Set.indicator_of_mem hx]
    have hx_le : x ^ 2 ≤ 4 := by nlinarith [hx.1, hx.2]
    have hmax : max ((q ^ (-(1 / 2 : ℝ)) + q ^ (1 / 2 : ℝ)) ^ 2 - x ^ 2) c₀ =
        (q ^ (-(1 / 2 : ℝ)) + q ^ (1 / 2 : ℝ)) ^ 2 - x ^ 2 :=
      max_eq_left (by dsimp [c₀]; linarith)
    rw [hmax]
  rw [kestenMcKayMeasure,
    integral_withDensity_eq_integral_toReal_smul (measurable_kestenMcKayPDFReal q).ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hrew1 : (∫ x : ℝ, (ENNReal.ofReal (kestenMcKayPDFReal q x)).toReal • f x) =
      ∫ x in (-2 : ℝ)..2, f x * w x := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (-2 : ℝ) 2)
        (fun x hx => by
          by_cases hx_icc : x ∈ Set.Icc (-2 : ℝ) 2
          · have hx_eq : x = -2 := by
              simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
              rcases hx with hx1 | hx2
              · linarith [hx_icc.1]
              · linarith [hx_icc.2]
            subst hx_eq; simp [kestenMcKayPDFReal]; norm_num
          · simp [kestenMcKayPDFReal_eq_zero_of_notMem_Icc hx_icc])]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    rw [ENNReal.toReal_ofReal (kestenMcKayPDFReal_nonneg hq.le x), smul_eq_mul,
      hw_eq x (Set.Ioc_subset_Icc_self hx), mul_comm]
  have hfw : Continuous (fun x => f x * w x) := hf.mul hw_cont
  rw [hrew1, intervalIntegral_Icc_two_eq_integral_cos hfw,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [Set.uIcc_of_le Real.pi_nonneg] at hθ
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  have hcos_icc : 2 * Real.cos θ ∈ Set.Icc (-2 : ℝ) 2 :=
    ⟨by linarith [Real.neg_one_le_cos θ], by linarith [Real.cos_le_one θ]⟩
  rw [← hw_eq _ hcos_icc, kestenMcKayPDFReal_of_mem_Icc hcos_icc]
  have hsqrt : Real.sqrt (4 - (2 * Real.cos θ) ^ 2) = 2 * Real.sin θ := by
    have h4 : 4 - (2 * Real.cos θ) ^ 2 = (2 * Real.sin θ) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [h4, Real.sqrt_sq (by positivity)]
  have hprod : q ^ (-(1 / 2 : ℝ)) * q ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hq_pos]; norm_num
  have hq_half : (q ^ (1 / 2 : ℝ)) ^ 2 = q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]; norm_num
  have hq_nhalf : (q ^ (-(1 / 2 : ℝ))) ^ 2 = q⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
    have hexp2 : -(1 / 2 : ℝ) * (2 : ℕ) = -1 := by norm_num
    rw [hexp2, Real.rpow_neg_one]
  have hden : (q ^ (-(1 / 2 : ℝ)) + q ^ (1 / 2 : ℝ)) ^ 2 - (2 * Real.cos θ) ^ 2 =
      q + q⁻¹ - 2 * Real.cos (2 * θ) := by
    have hcos2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
    calc (q ^ (-(1 / 2 : ℝ)) + q ^ (1 / 2 : ℝ)) ^ 2 - (2 * Real.cos θ) ^ 2
        = (q ^ (-(1 / 2 : ℝ))) ^ 2 + 2 * (q ^ (-(1 / 2 : ℝ)) * q ^ (1 / 2 : ℝ)) +
            (q ^ (1 / 2 : ℝ)) ^ 2 - 4 * Real.cos θ ^ 2 := by ring
      _ = q⁻¹ + 2 + q - 4 * Real.cos θ ^ 2 := by rw [hq_nhalf, hprod, hq_half]; ring
      _ = q + q⁻¹ - 2 * Real.cos (2 * θ) := by linarith
  rw [hsqrt, hden]; field_simp [Real.pi_ne_zero]

private theorem hasSum_sin_sub_div_kestenDenom {q : ℝ} (hq : 1 < q) (n : ℕ) (θ : ℝ) :
    HasSum (fun k : ℕ => (q⁻¹) ^ (k + 1) * Real.sin (((n + 1 + 2 * k : ℕ) : ℝ) * θ))
      ((Real.sin (((n + 1 : ℕ) : ℝ) * θ) -
        q⁻¹ * Real.sin ((((n : ℤ) - 1 : ℤ) : ℝ) * θ)) /
        (q + q⁻¹ - 2 * Real.cos (2 * θ))) := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  let w : ℂ := ((q⁻¹ : ℝ) : ℂ) * Complex.exp (2 * (θ : ℂ) * Complex.I)
  have hw_norm : ‖w‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hq_pos),
      show 2 * (θ : ℂ) * Complex.I = (((2 * θ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact inv_lt_one_of_one_lt₀ hq
  have hgeom : HasSum (fun k : ℕ => w ^ k) (1 - w)⁻¹ :=
    hasSum_geometric_of_norm_lt_one hw_norm
  let z₀ : ℂ := ((q⁻¹ : ℝ) : ℂ) * Complex.exp (((n + 1 : ℕ) : ℝ) * (θ : ℂ) * Complex.I)
  have him : HasSum (fun k : ℕ => (z₀ * w ^ k).im) (z₀ * (1 - w)⁻¹).im :=
    Complex.imCLM.hasSum (hgeom.mul_left z₀)
  have hterm_eq : ∀ k : ℕ,
      (z₀ * w ^ k).im = (q⁻¹) ^ (k + 1) * Real.sin (((n + 1 + 2 * k : ℕ) : ℝ) * θ) := by
    intro k
    dsimp only [z₀, w]
    rw [mul_pow, ← Complex.exp_nat_mul]
    have hexp : Complex.exp (((n + 1 : ℕ) : ℝ) * (θ : ℂ) * Complex.I) *
        Complex.exp ((k : ℂ) * (2 * (θ : ℂ) * Complex.I)) =
        Complex.exp ((((n + 1 + 2 * k : ℕ) : ℝ) * θ : ℝ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [show ((q⁻¹ : ℝ) : ℂ) * Complex.exp (((n + 1 : ℕ) : ℝ) * (θ : ℂ) * Complex.I) *
        (((q⁻¹ : ℝ) : ℂ) ^ k * Complex.exp ((k : ℂ) * (2 * (θ : ℂ) * Complex.I))) =
        ((((q⁻¹) ^ (k + 1) : ℝ) : ℂ) *
          (Complex.exp (((n + 1 : ℕ) : ℝ) * (θ : ℂ) * Complex.I) *
            Complex.exp ((k : ℂ) * (2 * (θ : ℂ) * Complex.I)))) by
      push_cast; ring, hexp, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.exp_ofReal_mul_I_im]
  have hlim_eq : (z₀ * (1 - w)⁻¹).im =
      (Real.sin (((n + 1 : ℕ) : ℝ) * θ) -
        q⁻¹ * Real.sin ((((n : ℤ) - 1 : ℤ) : ℝ) * θ)) /
        (q + q⁻¹ - 2 * Real.cos (2 * θ)) := by
    let wconj : ℂ := ((q⁻¹ : ℝ) : ℂ) * Complex.exp (-2 * (θ : ℂ) * Complex.I)
    have hden_real : (1 - w) * (1 - wconj) =
        ((q⁻¹ * (q + q⁻¹ - 2 * Real.cos (2 * θ)) : ℝ) : ℂ) := by
      dsimp only [w, wconj]
      have hexp1 :
          Complex.exp (2 * (θ : ℂ) * Complex.I) + Complex.exp (-2 * (θ : ℂ) * Complex.I) =
            ((2 * Real.cos (2 * θ) : ℝ) : ℂ) := by
        rw [show 2 * (θ : ℂ) * Complex.I = (((2 * θ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
          show -2 * (θ : ℂ) * Complex.I = (((-(2 * θ) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
          Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
        push_cast; ring
      have hexp2 :
          Complex.exp (2 * (θ : ℂ) * Complex.I) * Complex.exp (-2 * (θ : ℂ) * Complex.I) = 1 := by
        rw [← Complex.exp_add]; simp
      calc (1 - ((q⁻¹ : ℝ) : ℂ) * Complex.exp (2 * (θ : ℂ) * Complex.I)) *
            (1 - ((q⁻¹ : ℝ) : ℂ) * Complex.exp (-2 * (θ : ℂ) * Complex.I))
          = 1 - ((q⁻¹ : ℝ) : ℂ) * (Complex.exp (2 * (θ : ℂ) * Complex.I) +
              Complex.exp (-2 * (θ : ℂ) * Complex.I)) +
            ((q⁻¹ : ℝ) : ℂ) ^ 2 * (Complex.exp (2 * (θ : ℂ) * Complex.I) *
              Complex.exp (-2 * (θ : ℂ) * Complex.I)) := by ring
        _ = 1 - ((q⁻¹ : ℝ) : ℂ) * ((2 * Real.cos (2 * θ) : ℝ) : ℂ) + ((q⁻¹ : ℝ) : ℂ) ^ 2 * 1 := by
            rw [hexp1, hexp2]
        _ = ((q⁻¹ * (q + q⁻¹ - 2 * Real.cos (2 * θ)) : ℝ) : ℂ) := by
            have hreal : (1 : ℝ) - q⁻¹ * (2 * Real.cos (2 * θ)) + q⁻¹ ^ 2 =
                q⁻¹ * (q + q⁻¹ - 2 * Real.cos (2 * θ)) := by
              field_simp [hq_pos.ne']; ring
            have hc := congr_arg Complex.ofReal hreal
            simp only [← Complex.ofReal_mul, ← Complex.ofReal_pow, mul_one]
            simpa only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one] using hc
    have hden_pos : 0 < q⁻¹ * (q + q⁻¹ - 2 * Real.cos (2 * θ)) := by
      have hprod : q ^ (-(1 / 2 : ℝ)) * q ^ (1 / 2 : ℝ) = 1 := by
        rw [← Real.rpow_add hq_pos]; norm_num
      have hq_half : (q ^ (1 / 2 : ℝ)) ^ 2 = q := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]; norm_num
      have hq_nhalf : (q ^ (-(1 / 2 : ℝ))) ^ 2 = q⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
        have hexp2 : -(1 / 2 : ℝ) * (2 : ℕ) = -1 := by norm_num
        rw [hexp2, Real.rpow_neg_one]
      have h4 := kestenMcKayDenom_four_lt hq
      have hq_ge2 : 2 < q + q⁻¹ := by nlinarith [hprod, hq_half, hq_nhalf]
      exact mul_pos (inv_pos.mpr hq_pos) (by linarith [Real.cos_le_one (2 * θ)])
    have h1wconj_ne : 1 - wconj ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hden_real
      exact Complex.ofReal_ne_zero.mpr hden_pos.ne' hden_real.symm
    have hquot : z₀ * (1 - w)⁻¹ =
        (z₀ * (1 - wconj)) / ((q⁻¹ * (q + q⁻¹ - 2 * Real.cos (2 * θ)) : ℝ) : ℂ) := by
      rw [← hden_real, div_eq_mul_inv, mul_inv_rev, ← mul_assoc, mul_assoc z₀,
        mul_inv_cancel₀ h1wconj_ne, mul_one]
    rw [hquot, Complex.div_ofReal_im]
    have hnum_im : (z₀ * (1 - wconj)).im =
        q⁻¹ * (Real.sin (((n + 1 : ℕ) : ℝ) * θ) -
          q⁻¹ * Real.sin ((((n : ℤ) - 1 : ℤ) : ℝ) * θ)) := by
      dsimp only [z₀, wconj]
      have hexp3 : Complex.exp (((n + 1 : ℕ) : ℝ) * (θ : ℂ) * Complex.I) *
          Complex.exp (-2 * (θ : ℂ) * Complex.I) =
          Complex.exp (((((n : ℤ) - 1 : ℤ) : ℝ) * θ : ℝ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hmul_num : ((q⁻¹ : ℝ) : ℂ) * Complex.exp (((n + 1 : ℕ) : ℝ) * (θ : ℂ) * Complex.I) *
          (1 - ((q⁻¹ : ℝ) : ℂ) * Complex.exp (-2 * (θ : ℂ) * Complex.I)) =
          ((q⁻¹ : ℝ) : ℂ) *
            (Complex.exp ((((n + 1 : ℕ) : ℝ) * θ : ℝ) * Complex.I) -
              ((q⁻¹ : ℝ) : ℂ) * Complex.exp (((((n : ℤ) - 1 : ℤ) : ℝ) * θ : ℝ) * Complex.I)) := by
        rw [← hexp3]; push_cast; ring
      rw [hmul_num, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
    rw [hnum_im]; field_simp [hq_pos.ne']
  simpa only [hterm_eq, hlim_eq] using him

private theorem eval_serreChebyshev_two_mul_cos_mul_sin {q : ℕ} (_hq : q ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (θ : ℝ) :
    (Polynomial.serreChebyshev ℝ (q : ℕ∞) n).eval (2 * Real.cos θ) * Real.sin θ =
      Real.sin (((n + 1 : ℕ) : ℝ) * θ) -
        (q : ℝ)⁻¹ * Real.sin ((((n : ℤ) - 1 : ℤ) : ℝ) * θ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  cases m with
  | zero =>
    simp only [zero_add, serreChebyshev_one, eval_X, Nat.cast_one, sub_self, Int.cast_zero,
      zero_mul, Real.sin_zero, mul_zero, sub_zero]
    rw [show (1 + 1 : ℕ) = 2 by omega, Nat.cast_ofNat, Real.sin_two_mul]; ring
  | succ k =>
    rw [show k + 1 + 1 = k + 2 by omega, serreChebyshev_add_two, eval_sub, eval_mul, eval_C,
      serreParamInv_natCast, sub_mul, mul_assoc,
      eval_vietaFibonacci_two_mul_cos_mul_sin, eval_vietaFibonacci_two_mul_cos_mul_sin]
    have hcast : (((k + 2 : ℕ) : ℤ) - 1 : ℤ) = (k : ℤ) + 1 := by omega
    rw [hcast]
    simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, Nat.cast_add, Nat.cast_ofNat]
    ring_nf

private theorem intervalIntegral_tsum_of_le_pow {F : ℕ → ℝ → ℝ}
    (hF_cont : ∀ k : ℕ, Continuous (F k)) {M r : ℝ} (_hM : 0 ≤ M) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hle : ∀ k : ℕ, ∀ θ ∈ Set.Ioc (0 : ℝ) Real.pi, ‖F k θ‖ ≤ M * r ^ (k + 1)) :
    (∫ θ in (0 : ℝ)..Real.pi, ∑' k : ℕ, F k θ) =
      ∑' k : ℕ, ∫ θ in (0 : ℝ)..Real.pi, F k θ := by
  rw [intervalIntegral.integral_of_le Real.pi_nonneg,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm
      (fun k => (hF_cont k).integrableOn_Ioc) ?_]
  · simp_rw [intervalIntegral.integral_of_le Real.pi_nonneg]
  · have hnorm_lt : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
    have hgeom : Summable (fun k : ℕ => (M * Real.pi * r) * r ^ k) :=
      (summable_geometric_of_norm_lt_one hnorm_lt).mul_left _
    refine hgeom.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) fun k => ?_
    calc ∫ θ in Set.Ioc (0 : ℝ) Real.pi, ‖F k θ‖
        ≤ ∫ _ in Set.Ioc (0 : ℝ) Real.pi, M * r ^ (k + 1) :=
          setIntegral_mono_on (hF_cont k).norm.integrableOn_Ioc
            (integrableOn_const (by simp)) measurableSet_Ioc (hle k)
      _ = (M * Real.pi * r) * r ^ k := by
          simp [Real.pi_nonneg, pow_succ']; ring

private theorem integral_sin_sq_div_kestenDenom {q : ℝ} (hq : 1 < q) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 / (q + q⁻¹ - 2 * Real.cos (2 * θ)) =
      Real.pi / (2 * (q + 1)) := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  let F : ℕ → ℝ → ℝ := fun k θ =>
    ((q⁻¹) ^ (k + 1) * Real.sin (((1 + 2 * k : ℕ) : ℝ) * θ)) * Real.sin θ
  have hsum_pt : ∀ θ : ℝ,
      HasSum (fun k => F k θ)
        ((1 + q⁻¹) * (Real.sin θ ^ 2 / (q + q⁻¹ - 2 * Real.cos (2 * θ)))) := by
    intro θ
    have hhs := (hasSum_sin_sub_div_kestenDenom hq 0 θ).mul_right (Real.sin θ)
    simp only [zero_add, Nat.cast_zero, Nat.cast_one, one_mul] at hhs
    have hsin_neg1 : Real.sin ((((0 : ℤ) - 1 : ℤ) : ℝ) * θ) = -Real.sin θ := by
      simp [Real.sin_neg]
    have hrew : ((Real.sin θ - q⁻¹ * Real.sin ((((0 : ℤ) - 1 : ℤ) : ℝ) * θ)) /
          (q + q⁻¹ - 2 * Real.cos (2 * θ))) * Real.sin θ =
        (1 + q⁻¹) * (Real.sin θ ^ 2 / (q + q⁻¹ - 2 * Real.cos (2 * θ))) := by
      rw [hsin_neg1]; ring
    rwa [hrew] at hhs
  have htsum : (∫ θ in (0 : ℝ)..Real.pi,
      (1 + q⁻¹) * (Real.sin θ ^ 2 / (q + q⁻¹ - 2 * Real.cos (2 * θ)))) =
      ∑' k : ℕ, ∫ θ in (0 : ℝ)..Real.pi, F k θ := by
    rw [intervalIntegral.integral_congr fun θ _ => (hsum_pt θ).tsum_eq.symm]
    refine intervalIntegral_tsum_of_le_pow (fun k => by dsimp [F]; fun_prop)
      zero_le_one (inv_nonneg.mpr hq_pos.le) (inv_lt_one_of_one_lt₀ hq) fun k θ _ => ?_
    dsimp only [F]
    rw [one_mul, norm_mul, norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs,
      Real.norm_eq_abs]
    calc (q⁻¹) ^ (k + 1) * |Real.sin (((1 + 2 * k : ℕ) : ℝ) * θ)| * |Real.sin θ|
        ≤ (q⁻¹) ^ (k + 1) * 1 * 1 := by gcongr <;> exact Real.abs_sin_le_one _
      _ = (q⁻¹) ^ (k + 1) := by ring
  have hterm : ∀ k : ℕ, (∫ θ in (0 : ℝ)..Real.pi, F k θ) =
      if k = 0 then q⁻¹ * (Real.pi / 2) else 0 := by
    intro k
    have hrew : F k = fun θ : ℝ => (q⁻¹) ^ (k + 1) *
        (Real.sin ((((2 * k : ℕ) : ℝ) + 1) * θ) * Real.sin (((0 : ℝ) + 1) * θ)) := by
      ext θ; dsimp [F]
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
      ring_nf
    have horth := TauCeti.integral_sin_succ_mul_sin_succ (2 * k) 0
    simp only [Nat.cast_zero] at horth
    rw [hrew, intervalIntegral.integral_const_mul, horth]
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hk, show 2 * k ≠ 0 by omega]
  rw [intervalIntegral.integral_const_mul] at htsum
  simp_rw [hterm] at htsum
  rw [tsum_eq_single 0 (fun k hk => by simp [hk])] at htsum
  simp only [↓reduceIte] at htsum
  have h1q : 1 + q⁻¹ ≠ 0 := by positivity
  have hdiv : (∫ θ in (0 : ℝ)..Real.pi,
      Real.sin θ ^ 2 / (q + q⁻¹ - 2 * Real.cos (2 * θ))) =
      (q⁻¹ * (Real.pi / 2)) / (1 + q⁻¹) := by
    rw [← htsum, mul_div_cancel_left₀ _ h1q]
  rw [hdiv]
  field_simp [hq_pos.ne']

private theorem integral_serreChebyshev_mul_of_one_lt {q : ℕ} (hq : 1 < q) (n m : ℕ) :
    ∫ x, (Polynomial.serreChebyshev ℝ (q : ℕ∞) n).eval x *
        (Polynomial.serreChebyshev ℝ (q : ℕ∞) m).eval x ∂kestenMcKayMeasure (q : ℝ) =
      if m ≠ n then 0 else if n = 0 then 1 else 1 + (q : ℝ)⁻¹ := by
  have hq_real : (1 : ℝ) < (q : ℝ) := Nat.one_lt_cast.mpr hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := zero_lt_one.trans hq_real
  suffices hle : ∀ a b : ℕ, a ≤ b →
      ∫ x, (Polynomial.serreChebyshev ℝ (q : ℕ∞) b).eval x *
          (Polynomial.serreChebyshev ℝ (q : ℕ∞) a).eval x ∂kestenMcKayMeasure (q : ℝ) =
        if a ≠ b then 0 else if b = 0 then 1 else 1 + (q : ℝ)⁻¹ by
    rcases le_total m n with hmn | hnm
    · exact hle m n hmn
    · have hcomm : ∫ x, (Polynomial.serreChebyshev ℝ (q : ℕ∞) n).eval x *
          (Polynomial.serreChebyshev ℝ (q : ℕ∞) m).eval x ∂kestenMcKayMeasure (q : ℝ) =
          ∫ x, (Polynomial.serreChebyshev ℝ (q : ℕ∞) m).eval x *
            (Polynomial.serreChebyshev ℝ (q : ℕ∞) n).eval x ∂kestenMcKayMeasure (q : ℝ) :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x =>
          mul_comm ((Polynomial.serreChebyshev ℝ (q : ℕ∞) n).eval x)
            ((Polynomial.serreChebyshev ℝ (q : ℕ∞) m).eval x))
      rw [hcomm, hle n m hnm]
      by_cases h : n = m
      · subst h; simp
      · simp [h, Ne.symm h]
  intro a b hab
  rw [integral_kestenMcKayMeasure_of_one_lt hq_real (by fun_prop)]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha0
    simp only [serreChebyshev_zero, eval_one, one_mul, ne_eq, not_true_eq_false, ↓reduceIte,
      integral_sin_sq_div_kestenDenom hq_real]
    field_simp [Real.pi_ne_zero]
  · let g_a : ℝ → ℝ := fun θ =>
      (Polynomial.serreChebyshev ℝ (q : ℕ∞) a).eval (2 * Real.cos θ) * Real.sin θ
    have hg_a_cont : Continuous g_a :=
      ((Polynomial.serreChebyshev ℝ (q : ℕ∞) a).continuous.comp
        (continuous_const.mul Real.continuous_cos)).mul Real.continuous_sin
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_a_cont.continuousOn
    have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, Real.pi_nonneg⟩)
    let F : ℕ → ℝ → ℝ := fun k θ =>
      ((q : ℝ)⁻¹) ^ (k + 1) * Real.sin (((b + 1 + 2 * k : ℕ) : ℝ) * θ) * g_a θ
    have hsum_pt : ∀ θ : ℝ,
        HasSum (fun k => F k θ)
          ((Polynomial.serreChebyshev ℝ (q : ℕ∞) b).eval (2 * Real.cos θ) *
            (Polynomial.serreChebyshev ℝ (q : ℕ∞) a).eval (2 * Real.cos θ) *
              (Real.sin θ ^ 2 / ((q : ℝ) + (q : ℝ)⁻¹ - 2 * Real.cos (2 * θ)))) := by
      intro θ
      have hhs := (hasSum_sin_sub_div_kestenDenom hq_real b θ).mul_right (g_a θ)
      have hrew : ((Real.sin (((b + 1 : ℕ) : ℝ) * θ) -
            (q : ℝ)⁻¹ * Real.sin ((((b : ℤ) - 1 : ℤ) : ℝ) * θ)) /
            ((q : ℝ) + (q : ℝ)⁻¹ - 2 * Real.cos (2 * θ))) * g_a θ =
          (Polynomial.serreChebyshev ℝ (q : ℕ∞) b).eval (2 * Real.cos θ) *
            (Polynomial.serreChebyshev ℝ (q : ℕ∞) a).eval (2 * Real.cos θ) *
              (Real.sin θ ^ 2 / ((q : ℝ) + (q : ℝ)⁻¹ - 2 * Real.cos (2 * θ))) := by
        rw [← eval_serreChebyshev_two_mul_cos_mul_sin (by omega) hb θ]; dsimp only [g_a]; ring
      rwa [hrew] at hhs
    have htsum_eq : (∫ θ in (0 : ℝ)..Real.pi,
        (Polynomial.serreChebyshev ℝ (q : ℕ∞) b).eval (2 * Real.cos θ) *
          (Polynomial.serreChebyshev ℝ (q : ℕ∞) a).eval (2 * Real.cos θ) *
            (Real.sin θ ^ 2 / ((q : ℝ) + (q : ℝ)⁻¹ - 2 * Real.cos (2 * θ)))) =
        ∑' k : ℕ, ∫ θ in (0 : ℝ)..Real.pi, F k θ := by
      rw [intervalIntegral.integral_congr fun θ _ => (hsum_pt θ).tsum_eq.symm]
      refine intervalIntegral_tsum_of_le_pow (fun k => by dsimp [F]; fun_prop)
        hM_nn (inv_nonneg.mpr hq_pos.le) (inv_lt_one_of_one_lt₀ hq_real) fun k θ hθ => ?_
      dsimp only [F]
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
      calc ((q : ℝ)⁻¹) ^ (k + 1) * |Real.sin (((b + 1 + 2 * k : ℕ) : ℝ) * θ)| * ‖g_a θ‖
          ≤ ((q : ℝ)⁻¹) ^ (k + 1) * 1 * M := by
            gcongr
            · exact Real.abs_sin_le_one _
            · exact hM θ (Set.Ioc_subset_Icc_self hθ)
        _ = M * ((q : ℝ)⁻¹) ^ (k + 1) := by ring
    rw [htsum_eq]
    have hq_ne0 : q ≠ 0 := by omega
    have hterm_int : ∀ k : ℕ,
        (∫ θ in (0 : ℝ)..Real.pi, F k θ) =
          if a = b ∧ k = 0 then ((q : ℝ)⁻¹) * (Real.pi / 2) else 0 := by
      intro k
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · have hrew : F k = fun θ : ℝ => ((q : ℝ)⁻¹) ^ (k + 1) *
            (Real.sin (((b + 2 * k : ℕ) + 1 : ℝ) * θ) * Real.sin ((1 : ℝ) * θ)) := by
          ext θ; simp [F, g_a]; ring_nf
        have horth0 := TauCeti.integral_sin_succ_mul_sin_succ (b + 2 * k) 0
        simp only [Nat.cast_zero, zero_add] at horth0
        have hne_bk : b + 2 * k ≠ 0 := by omega
        rw [hrew, intervalIntegral.integral_const_mul, horth0,
          ite_eq_right_iff.mpr (fun h => absurd h hne_bk), mul_zero,
          ite_eq_right_iff.mpr (by omega)]
      · dsimp only [F, g_a]
        simp_rw [eval_serreChebyshev_two_mul_cos_mul_sin hq_ne0 ha]
        have hsplit : (fun θ : ℝ => ((q : ℝ)⁻¹) ^ (k + 1) *
            Real.sin (((b + 1 + 2 * k : ℕ) : ℝ) * θ) *
              (Real.sin (((a + 1 : ℕ) : ℝ) * θ) -
                (q : ℝ)⁻¹ * Real.sin ((((a : ℤ) - 1 : ℤ) : ℝ) * θ))) =
            fun θ : ℝ =>
              ((q : ℝ)⁻¹) ^ (k + 1) *
                (Real.sin ((((b + 2 * k : ℕ) : ℝ) + 1) * θ) * Real.sin (((a : ℝ) + 1) * θ)) -
              ((q : ℝ)⁻¹) ^ (k + 2) *
                (Real.sin ((((b + 2 * k : ℕ) : ℝ) + 1) * θ) *
                  Real.sin ((((a : ℤ) - 1 : ℤ) : ℝ) * θ)) := by
          ext θ
          have harg : (((b + 1 + 2 * k : ℕ) : ℝ) * θ) = ((((b + 2 * k : ℕ) : ℝ) + 1) * θ) := by
            push_cast; ring
          rw [harg]
          push_cast
          rw [pow_succ']
          ring
        rw [hsplit, intervalIntegral.integral_sub
          ((show Continuous _ by fun_prop).intervalIntegrable _ _)
          ((show Continuous _ by fun_prop).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          TauCeti.integral_sin_succ_mul_sin_succ (b + 2 * k) a]
        have h2 : (∫ θ in (0 : ℝ)..Real.pi,
            Real.sin ((((b + 2 * k : ℕ) : ℝ) + 1) * θ) *
              Real.sin ((((a : ℤ) - 1 : ℤ) : ℝ) * θ)) = 0 := by
          have hcast : (fun θ : ℝ => Real.sin ((((b + 2 * k : ℕ) : ℝ) + 1) * θ) *
              Real.sin ((((a : ℤ) - 1 : ℤ) : ℝ) * θ)) =
              fun θ : ℝ => Real.sin ((((b + 2 * k + 1 : ℕ) : ℤ) : ℝ) * θ) *
                Real.sin ((((a : ℤ) - 1 : ℤ) : ℝ) * θ) := by
            ext θ; push_cast; ring
          rw [hcast, TauCeti.integral_sin_int_mul_mul_sin_int_mul]
          have hne1 : (b : ℤ) + 2 * (k : ℤ) + 1 ≠ (a : ℤ) - 1 := by omega
          have hne2 : (b : ℤ) + 2 * (k : ℤ) + 1 ≠ 1 - (a : ℤ) := by omega
          simp [hne1, hne2]
        rw [h2, mul_zero, sub_zero]
        by_cases hcond : a = b ∧ k = 0
        · obtain ⟨rfl, rfl⟩ := hcond; simp
        · have hne_idx : b + 2 * k ≠ a := by omega
          simp [hne_idx, hcond]
    simp_rw [hterm_int]
    by_cases hab_eq : a = b
    · subst hab_eq
      rw [tsum_eq_single 0 (fun k hk => by simp [hk])]
      simp only [true_and, ↓reduceIte, ne_eq, not_true_eq_false, hb.ne']
      field_simp [Real.pi_ne_zero, hq_pos.ne']
    · simp [hab_eq]

/-- For `1 ≤ q`, `kestenMcKayMeasure q` is a probability measure on `ℝ`
(`Definition \ref{kestenmckay}`, `Lemma 2.4`). -/
theorem isProbabilityMeasure_kestenMcKayMeasure {q : ℝ} (hq : 1 ≤ q) :
    IsProbabilityMeasure (kestenMcKayMeasure q) := by
  rcases eq_or_lt_of_le hq with rfl | hq_lt
  · rw [kestenMcKayMeasure_one_eq_map_measureT]
    refine ⟨?_⟩
    simp only [smul_apply, smul_eq_mul]
    rw [Measure.map_apply (by fun_prop : Measurable fun x : ℝ => 2 * x) MeasurableSet.univ,
      Set.preimage_univ]
    have h1 : ∫ x, (1 : ℝ) ∂Polynomial.Chebyshev.measureT = Real.pi := by
      rw [Polynomial.Chebyshev.integral_measureT_eq_integral_cos]; simp
    have hfin : (Polynomial.Chebyshev.measureT : Measure ℝ) Set.univ ≠ ⊤ := by
      intro htop
      rw [integral_const, Measure.real, htop] at h1
      simp only [ENNReal.toReal_top, zero_smul] at h1
      linarith [Real.pi_pos]
    have : IsFiniteMeasure (Polynomial.Chebyshev.measureT : Measure ℝ) :=
      ⟨lt_top_iff_ne_top.mpr hfin⟩
    rw [integral_const, smul_eq_mul, mul_one] at h1
    rw [← MeasureTheory.ofReal_measureReal hfin, h1,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_nonneg),
      inv_mul_cancel₀ Real.pi_ne_zero, ENNReal.ofReal_one]
  · constructor
    have h1 : ∫ x, (1 : ℝ) ∂kestenMcKayMeasure q = 1 := by
      rw [integral_kestenMcKayMeasure_of_one_lt hq_lt continuous_const]
      simp only [one_mul, integral_sin_sq_div_kestenDenom hq_lt]
      field_simp [Real.pi_ne_zero]
    rw [integral_const, smul_eq_mul, mul_one] at h1
    have hfin : kestenMcKayMeasure q Set.univ ≠ ⊤ := by
      intro htop; rw [Measure.real, htop] at h1; simp at h1
    rw [← MeasureTheory.ofReal_measureReal hfin, h1, ENNReal.ofReal_one]

/-- The radius-$2$ semicircle distribution `kestenMcKaySemicircleMeasure` is a probability
measure. -/
theorem isProbabilityMeasure_kestenMcKaySemicircleMeasure :
    IsProbabilityMeasure kestenMcKaySemicircleMeasure :=
  ⟨by change (TauCeti.Probability.semicircleMeasure.map (fun x : ℝ => 2 * x)) Set.univ = 1
      rw [Measure.map_apply (by fun_prop : Measurable fun x : ℝ => 2 * x) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩

end KestenMcKay

/-! ### 4. Normalized Spectral Measure of a Finite Regular Graph (Definition 2.6 & Lemma 2.5) -/

section SpectralMeasure

/-- The normalized adjacency matrix $q^{-1/2} A$ of a finite Serre graph
(`Definition \ref{spectralmeasure}`). -/
@[expose] noncomputable def scaledAdjMatrix (Γ : SerreGraph) (q : ℝ) :
    Matrix Γ.V Γ.V ℂ :=
  Matrix.of fun u v => ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * adjMatrix Γ u v

/-- Definitional unfolding of `scaledAdjMatrix`. -/
theorem scaledAdjMatrix_def (Γ : SerreGraph) (q : ℝ) :
    scaledAdjMatrix Γ q =
      Matrix.of fun u v => ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * adjMatrix Γ u v := rfl

/-- The normalized adjacency matrix $q^{-1/2} A$ is Hermitian. -/
theorem isHermitian_scaledAdjMatrix (Γ : SerreGraph) (q : ℝ) :
    (scaledAdjMatrix Γ q).IsHermitian := by
  ext u v
  simp only [Matrix.conjTranspose_apply, scaledAdjMatrix, Matrix.of_apply, star_mul',
    Complex.star_def, Complex.conj_ofReal]
  rw [adjMatrix_symm]
  simp [adjMatrix_def, nbwMatrix_def]

/-- The normalized empirical spectral measure $\mu_G$ of a finite nonempty Serre graph
(`Definition \ref{spectralmeasure}`). -/
noncomputable def graphSpectralMeasure (Γ : SerreGraph) [Fintype Γ.V] [DecidableEq Γ.V]
    [Nonempty Γ.V] (q : ℝ) : ProbabilityMeasure ℝ :=
  (scaledAdjMatrix Γ q).spectralMeasure (isHermitian_scaledAdjMatrix Γ q)

/-- Definitional unfolding of `graphSpectralMeasure`. -/
theorem graphSpectralMeasure_def (Γ : SerreGraph) [Fintype Γ.V] [DecidableEq Γ.V]
    [Nonempty Γ.V] (q : ℝ) :
    (graphSpectralMeasure Γ q : Measure ℝ) =
      ((scaledAdjMatrix Γ q).spectralMeasure (isHermitian_scaledAdjMatrix Γ q) : Measure ℝ) := by
  unfold graphSpectralMeasure; rfl

/-- Eigenvalue average formula for the normalized spectral measure $\mu_G$:
$$\int_{\mathbb{R}} f(x)\,d\mu_G(x) = \frac{1}{|V|} \sum_{v \in V} f(\lambda_v(q^{-1/2} A)).$$ -/
theorem integral_graphSpectralMeasure {Γ : SerreGraph} [Fintype Γ.V] [DecidableEq Γ.V]
    [Nonempty Γ.V] (q : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℝ → E) :
    ∫ x, f x ∂(graphSpectralMeasure Γ q : Measure ℝ) =
      ((Fintype.card Γ.V : ℕ) : ℝ)⁻¹ •
        ∑ i, f ((isHermitian_scaledAdjMatrix Γ q).eigenvalues i) :=
  Matrix.integral_spectralMeasure (scaledAdjMatrix Γ q) (isHermitian_scaledAdjMatrix Γ q) f

/-- Moment trace formula for the normalized spectral measure $\mu_G$:
$$\int_{\mathbb{R}} x^k\,d\mu_G(x) = \frac{1}{|V|} \mathrm{Re} \mathrm{Tr}((q^{-1/2} A)^k).$$ -/
theorem integral_pow_graphSpectralMeasure {Γ : SerreGraph} [Fintype Γ.V] [DecidableEq Γ.V]
    [Nonempty Γ.V] (q : ℝ) (k : ℕ) :
    ∫ x, x ^ k ∂(graphSpectralMeasure Γ q : Measure ℝ) =
      ((Fintype.card Γ.V : ℕ) : ℝ)⁻¹ * Complex.re ((scaledAdjMatrix Γ q ^ k).trace) :=
  Matrix.integral_pow_spectralMeasure (scaledAdjMatrix Γ q) (isHermitian_scaledAdjMatrix Γ q) k

/-- Polynomial trace formula for the normalized spectral measure $\mu_G$:
$$\int_{\mathbb{R}} P(x)\,d\mu_G(x) = \frac{1}{|V|} \mathrm{Re} \mathrm{Tr}(P(q^{-1/2} A)).$$ -/
theorem integral_polynomial_graphSpectralMeasure {Γ : SerreGraph} [Fintype Γ.V] [DecidableEq Γ.V]
    [Nonempty Γ.V] (q : ℝ) (P : ℝ[X]) :
    ∫ x, P.eval x ∂(graphSpectralMeasure Γ q : Measure ℝ) =
      ((Fintype.card Γ.V : ℕ) : ℝ)⁻¹ *
        Complex.re ((Polynomial.aeval (scaledAdjMatrix Γ q) P).trace) := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    rw [integral_graphSpectralMeasure] at ihP ihQ ⊢
    simp only [eval_add, map_add, Matrix.trace_add, Complex.add_re, smul_eq_mul,
      Finset.sum_add_distrib] at ihP ihQ ⊢
    linear_combination ihP + ihQ
  | monomial k a =>
    have hpow := integral_pow_graphSpectralMeasure (Γ := Γ) q k
    have hev : ∀ x : ℝ, (Polynomial.monomial k a).eval x = a * x ^ k := fun x =>
      Polynomial.eval_monomial
    have haev : Polynomial.aeval (scaledAdjMatrix Γ q) (Polynomial.monomial k a) =
        (a : ℂ) • scaledAdjMatrix Γ q ^ k := by
      rw [Polynomial.aeval_monomial, Algebra.smul_def]; rfl
    simp_rw [hev]
    rw [haev, MeasureTheory.integral_const_mul, Matrix.trace_smul, smul_eq_mul,
      Complex.re_ofReal_mul]
    linear_combination a * hpow

end SpectralMeasure

/-! ### 5. Orthogonality, Completeness, and Tree Chebyshev Moments (Lemmas 2.8–2.9) -/

section Orthogonality

/-- Orthogonality of the Serre–Chebyshev polynomials $\{X_{r,q}\}_{r \in \mathbb{N}}$ with
respect to the Kesten–McKay distribution $\mu_q$
(`Lemma \ref{lemma:orthogonal}`, eq. `\eqref{orthogonalrelation}`):
$$\int_{\mathbb{R}} X_{n,q}(x) X_{m,q}(x)\,d\mu_q(x) =
  \begin{cases} 0 & m \neq n, \\ 1 & m = n = 0, \\ 1 + q^{-1} & m = n \neq 0. \end{cases}$$ -/
theorem integral_serreChebyshev_mul_kestenMcKayMeasure {q : ℕ} (hq : 1 ≤ q) (n m : ℕ) :
    ∫ x, (Polynomial.serreChebyshev ℝ (q : ℕ∞) n).eval x *
        (Polynomial.serreChebyshev ℝ (q : ℕ∞) m).eval x ∂kestenMcKayMeasure (q : ℝ) =
      if m ≠ n then 0 else if n = 0 then 1 else 1 + (q : ℝ)⁻¹ := by
  rcases eq_or_lt_of_le hq with rfl | hq_lt
  · simp only [Nat.cast_one, serreChebyshev_one_left, inv_one]
    rw [kestenMcKayMeasure_one_eq_map_measureT, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_nonneg), smul_eq_mul]
    have hcont : Continuous (fun x : ℝ => (vietaLucas ℝ n).eval x * (vietaLucas ℝ m).eval x) :=
      (vietaLucas ℝ n).continuous.mul (vietaLucas ℝ m).continuous
    rw [integral_map (by fun_prop : Measurable fun x : ℝ => 2 * x).aemeasurable
      hcont.aestronglyMeasurable, Polynomial.Chebyshev.integral_measureT_eq_integral_cos]
    have hrew : ∀ θ : ℝ,
        (vietaLucas ℝ n).eval (2 * Real.cos θ) * (vietaLucas ℝ m).eval (2 * Real.cos θ) =
          (if n = 0 then 1 else 2) * (if m = 0 then 1 else 2) *
            (TauCeti.chebyshevCosine n θ * TauCeti.chebyshevCosine m θ) := by
      intro θ
      rcases Nat.eq_zero_or_pos n with rfl | hn <;> rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · simp [hm.ne', eval_vietaLucas_two_mul_cos hm, TauCeti.chebyshevCosine_def]
      · simp [hn.ne', eval_vietaLucas_two_mul_cos hn, TauCeti.chebyshevCosine_def]
      · simp only [hn.ne', hm.ne', ↓reduceIte, eval_vietaLucas_two_mul_cos hn,
          eval_vietaLucas_two_mul_cos hm, TauCeti.chebyshevCosine_def]
        ring
    simp_rw [hrew, intervalIntegral.integral_const_mul,
      TauCeti.integral_chebyshevCosine_mul_chebyshevCosine_eq_ite]
    by_cases hmn : m ≠ n
    · simp [hmn, Ne.symm hmn]
    · rw [ne_eq, not_not] at hmn; subst hmn
      by_cases hm0 : m = 0
      · subst hm0; simp [TauCeti.chebyshevTNormSq_zero, Real.pi_ne_zero]
      · simp only [ne_eq, not_true_eq_false, ↓reduceIte, hm0,
          TauCeti.chebyshevTNormSq_of_ne_zero hm0]
        field_simp [Real.pi_ne_zero]; norm_num
  · exact integral_serreChebyshev_mul_of_one_lt hq_lt n m

private lemma ae_mem_Icc_kestenMcKayMeasure {q : ℝ} (hq : 1 ≤ q) :
    ∀ᵐ x ∂kestenMcKayMeasure q, x ∈ Set.Icc (-2 : ℝ) 2 := by
  have : IsProbabilityMeasure (kestenMcKayMeasure q) := isProbabilityMeasure_kestenMcKayMeasure hq
  rw [ae_iff, ← Set.compl_def, kestenMcKayMeasure, withDensity_apply _ measurableSet_Icc.compl]
  refine setLIntegral_eq_zero measurableSet_Icc.compl fun x hx => ?_
  simp [kestenMcKayPDFReal_eq_zero_of_notMem_Icc hx]

private lemma memLp_eval_kestenMcKayMeasure {q : ℝ} (hq : 1 ≤ q) (P : ℝ[X]) :
    MemLp (fun x : ℝ => P.eval x) 2 (kestenMcKayMeasure q) := by
  have : IsProbabilityMeasure (kestenMcKayMeasure q) := isProbabilityMeasure_kestenMcKayMeasure hq
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn P.continuous.continuousOn
  refine MemLp.of_bound P.continuous.aestronglyMeasurable M ?_
  filter_upwards [ae_mem_Icc_kestenMcKayMeasure hq] with x hx
  exact hM x hx

private lemma integrable_eval_kestenMcKayMeasure {q : ℝ} (hq : 1 ≤ q) (P : ℝ[X]) :
    Integrable (fun x : ℝ => P.eval x) (kestenMcKayMeasure q) := by
  have : IsProbabilityMeasure (kestenMcKayMeasure q) := isProbabilityMeasure_kestenMcKayMeasure hq
  exact (memLp_eval_kestenMcKayMeasure hq P).integrable one_le_two

/-- **Lemma 2.9 (`\label{Xrandmuq}`, `main.tex:376-381`)**: for any $r \in \mathbb{N}$ and
$q \in \mathbb{N}^+$,
$$\int_{\mathbb{R}} X_r(x)\,d\mu_q(x) =
  \begin{cases}
    q^{-r/2} & r \text{ even}, \\
    0 & r \text{ odd}.
  \end{cases}$$ -/
theorem integral_vietaFibonacci_kestenMcKayMeasure {q : ℕ} (hq : 1 ≤ q) (r : ℕ) :
    ∫ x, (Polynomial.vietaFibonacci ℝ r).eval x ∂kestenMcKayMeasure (q : ℝ) =
      if Even r then (q : ℝ) ^ (-((r : ℝ) / 2)) else 0 := by
  have hq_real : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have horth_single : ∀ s : ℕ,
      ∫ x, (Polynomial.serreChebyshev ℝ (q : ℕ∞) s).eval x ∂kestenMcKayMeasure (q : ℝ) =
        if s = 0 then 1 else 0 := by
    intro s
    have h := integral_serreChebyshev_mul_kestenMcKayMeasure hq s 0
    simp only [serreChebyshev_zero, eval_one, mul_one] at h
    rw [h]
    by_cases hs : s = 0 <;> simp [hs, Ne.symm]
  rw [Polynomial.vietaFibonacci_eq_sum_serreChebyshev ℝ (q : ℕ∞) r]
  simp only [eval_finsetSum, eval_mul, eval_C, serreParamInv_natCast]
  rw [MeasureTheory.integral_finsetSum _ fun k _ =>
    (integrable_eval_kestenMcKayMeasure hq_real _).const_mul _]
  simp_rw [integral_const_mul, horth_single]
  rcases Nat.even_or_odd' r with ⟨d, rfl | rfl⟩
  · have hev : Even (2 * d) := ⟨d, by ring⟩
    rw [ite_eq_left_iff.mpr fun h => absurd hev h]
    have hsingle : ∀ k ∈ Finset.range ((2 * d) / 2 + 1), k ≠ d →
        ((q : ℝ)⁻¹) ^ k * (if 2 * d - 2 * k = 0 then (1 : ℝ) else 0) = 0 := by
      intro k hk hkd
      rw [Finset.mem_range] at hk
      have hne0 : 2 * d - 2 * k ≠ 0 := by omega
      rw [ite_eq_right_iff.mpr fun h => absurd h hne0, mul_zero]
    rw [Finset.sum_eq_single d hsingle
      (fun hnot => absurd (Finset.mem_range.mpr (by omega)) hnot)]
    simp only [Nat.sub_self, ↓reduceIte, mul_one]
    have hpow_eq : ((q : ℝ)⁻¹) ^ d = (q : ℝ) ^ (-(d : ℝ)) := by
      rw [← Real.rpow_natCast, Real.inv_rpow hq_pos.le, ← Real.rpow_neg hq_pos.le]
    rw [hpow_eq]
    congr 1; push_cast; ring
  · have hodd : ¬ Even (2 * d + 1) := by rintro ⟨t, ht⟩; omega
    rw [ite_eq_right_iff.mpr fun h => absurd h hodd]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_range] at hk
    have _hdiv : (2 * d + 1) / 2 = d := by
      rw [Nat.mul_add_div (by omega : 0 < 2)]; norm_num
    have hne0 : 2 * d + 1 - 2 * k ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr fun h => absurd h hne0, mul_zero]

/-- Integral of Vieta–Lucas polynomials $Y_r$ against $\mu_q$:
$$\int_{\mathbb{R}} Y_r(x)\,d\mu_q(x) =
  \begin{cases}
    1 & r = 0, \\
    -(q - 1) q^{-r/2} & r \ge 2 \text{ even}, \\
    0 & r \text{ odd}.
  \end{cases}$$ -/
theorem integral_vietaLucas_kestenMcKayMeasure {q : ℕ} (hq : 1 ≤ q) (r : ℕ) :
    ∫ x, (Polynomial.vietaLucas ℝ r).eval x ∂kestenMcKayMeasure (q : ℝ) =
      if r = 0 then 1
      else if Even r then -(((q : ℝ) - 1) * (q : ℝ) ^ (-((r : ℝ) / 2))) else 0 := by
  have hq_real : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  have : IsProbabilityMeasure (kestenMcKayMeasure (q : ℝ)) :=
    isProbabilityMeasure_kestenMcKayMeasure hq_real
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have horth_single : ∀ s : ℕ,
      ∫ x, (Polynomial.serreChebyshev ℝ (q : ℕ∞) s).eval x ∂kestenMcKayMeasure (q : ℝ) =
        if s = 0 then 1 else 0 := by
    intro s
    have h := integral_serreChebyshev_mul_kestenMcKayMeasure hq s 0
    simp only [serreChebyshev_zero, eval_one, mul_one] at h
    rw [h]
    by_cases hs : s = 0 <;> simp [hs, Ne.symm]
  cases r with
  | zero => simp
  | succ m =>
    cases m with
    | zero =>
      have h1 : Polynomial.vietaLucas ℝ 1 = Polynomial.serreChebyshev ℝ (q : ℕ∞) 1 := by simp
      rw [h1, horth_single 1]; simp
    | succ k =>
      rw [show k + 1 + 1 = k + 2 by omega]
      have hdecomp : Polynomial.vietaLucas ℝ (k + 2) =
          Polynomial.serreChebyshev ℝ (q : ℕ∞) (k + 2) -
            C (1 - (q : ℝ)⁻¹) * Polynomial.vietaFibonacci ℝ k := by
        rw [vietaLucas_add_two, serreChebyshev_add_two, serreParamInv_natCast, map_sub, map_one]
        ring
      rw [hdecomp, Polynomial.vietaFibonacci_eq_sum_serreChebyshev ℝ (q : ℕ∞) k]
      have hint_term : ∀ j : ℕ,
          Integrable (fun x : ℝ =>
            (Polynomial.serreChebyshev ℝ (q : ℕ∞) j).eval x) (kestenMcKayMeasure (q : ℝ)) :=
        fun j => integrable_eval_kestenMcKayMeasure hq_real _
      simp only [eval_sub, eval_mul, eval_C, eval_finsetSum, serreParamInv_natCast,
        Finset.mul_sum, ← mul_assoc]
      have hint_finset : ∀ s : Finset ℕ,
          Integrable (fun x : ℝ =>
            ∑ j ∈ s, (1 - (q : ℝ)⁻¹) * ((q : ℝ)⁻¹) ^ j *
              (Polynomial.serreChebyshev ℝ (q : ℕ∞) (k - 2 * j)).eval x)
            (kestenMcKayMeasure (q : ℝ)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact ((hint_term _).const_mul _).add ih
      have hint_lin : (∫ x : ℝ,
          ∑ j ∈ Finset.range (k / 2 + 1),
            (1 - (q : ℝ)⁻¹) * ((q : ℝ)⁻¹) ^ j *
              (Polynomial.serreChebyshev ℝ (q : ℕ∞) (k - 2 * j)).eval x
            ∂kestenMcKayMeasure (q : ℝ)) =
          ∑ j ∈ Finset.range (k / 2 + 1),
            (1 - (q : ℝ)⁻¹) * ((q : ℝ)⁻¹) ^ j *
              ∫ x : ℝ, (Polynomial.serreChebyshev ℝ (q : ℕ∞) (k - 2 * j)).eval x
                ∂kestenMcKayMeasure (q : ℝ) := by
        induction Finset.range (k / 2 + 1) using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          rw [integral_add ((hint_term _).const_mul _) (hint_finset s), integral_const_mul, ih]
      have hne_k2 : k + 2 ≠ 0 := by omega
      rw [integral_sub (hint_term (k + 2)) (hint_finset _),
        horth_single (k + 2), ite_eq_right_iff.mpr fun h => absurd h hne_k2, zero_sub, hint_lin]
      simp_rw [horth_single]
      rcases Nat.even_or_odd' k with ⟨d, rfl | rfl⟩
      · have hev : Even (2 * d + 2) := ⟨d + 1, by ring⟩
        simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte, hev]
        have hsingle : ∀ j ∈ Finset.range ((2 * d) / 2 + 1), j ≠ d →
            (1 - (q : ℝ)⁻¹) * ((q : ℝ)⁻¹) ^ j *
              (if 2 * d - 2 * j = 0 then (1 : ℝ) else 0) = 0 := by
          intro j hj hjd
          rw [Finset.mem_range] at hj
          have hne0 : 2 * d - 2 * j ≠ 0 := by omega
          rw [ite_eq_right_iff.mpr fun h => absurd h hne0, mul_zero]
        rw [Finset.sum_eq_single d hsingle
          (fun hnot => absurd (Finset.mem_range.mpr (by omega)) hnot)]
        simp only [Nat.sub_self, ↓reduceIte, mul_one]
        have hpow_eq : ((q : ℝ)⁻¹) ^ d = (q : ℝ) ^ (-(d : ℝ)) := by
          rw [← Real.rpow_natCast, Real.inv_rpow hq_pos.le, ← Real.rpow_neg hq_pos.le]
        have hpow_main : (q : ℝ) ^ (-(((2 * d + 2 : ℕ) : ℝ) / 2)) =
            (q : ℝ)⁻¹ * (q : ℝ) ^ (-(d : ℝ)) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hq_pos]; congr 1; push_cast; ring
        rw [hpow_eq, hpow_main]; field_simp [hq_pos.ne']
      · have hodd : ¬ Even (2 * d + 1 + 2) := by rintro ⟨t, ht⟩; omega
        simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte, hodd,
          neg_eq_zero]
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_range] at hj
        have hdiv : (2 * d + 1) / 2 = d := by
          rw [Nat.mul_add_div (by omega : 0 < 2)]; norm_num
        have hne0 : 2 * d + 1 - 2 * j ≠ 0 := by omega
        rw [ite_eq_right_iff.mpr fun h => absurd h hne0, mul_zero]

/-- Linear embedding of real polynomials `ℝ[X]` into $L^2(\mathbb{R}, \mu_q)$ for `1 ≤ q`. -/
noncomputable def polyToKestenMcKayLp (q : ℝ) (hq : 1 ≤ q) :
    ℝ[X] →ₗ[ℝ] Lp ℝ 2 (kestenMcKayMeasure q) where
  toFun P := (memLp_eval_kestenMcKayMeasure hq P).toLp (fun x => P.eval x)
  map_add' P Q := by
    ext1
    filter_upwards [MemLp.coeFn_toLp (memLp_eval_kestenMcKayMeasure hq (P + Q)),
      MemLp.coeFn_toLp (memLp_eval_kestenMcKayMeasure hq P),
      MemLp.coeFn_toLp (memLp_eval_kestenMcKayMeasure hq Q),
      Lp.coeFn_add ((memLp_eval_kestenMcKayMeasure hq P).toLp _)
        ((memLp_eval_kestenMcKayMeasure hq Q).toLp _)] with x h1 h2 h3 h4
    simp only [eval_add] at h1 ⊢
    rw [h1, h4, Pi.add_apply, h2, h3]
  map_smul' c P := by
    ext1
    filter_upwards [MemLp.coeFn_toLp (memLp_eval_kestenMcKayMeasure hq (c • P)),
      MemLp.coeFn_toLp (memLp_eval_kestenMcKayMeasure hq P),
      Lp.coeFn_smul c ((memLp_eval_kestenMcKayMeasure hq P).toLp _)] with x h1 h2 h3
    simp only [eval_smul, smul_eq_mul, RingHom.id_apply] at h1 ⊢
    rw [h1, h3, Pi.smul_apply, smul_eq_mul, h2]

/-- Density of polynomial functions in $L^2(\mathbb{R}, \mu_q)$ via Stone–Weierstrass on $[-2, 2]$
(`Lemma \ref{lemma:orthogonal}`). -/
theorem denseRange_polyToKestenMcKayLp {q : ℝ} (hq : 1 ≤ q) :
    DenseRange (polyToKestenMcKayLp q hq) := by
  have : IsProbabilityMeasure (kestenMcKayMeasure q) := isProbabilityMeasure_kestenMcKayMeasure hq
  rw [Metric.denseRange_iff]
  intro f ε hε
  have hd_bcf : DenseRange (BoundedContinuousFunction.toLp 2 (kestenMcKayMeasure q) ℝ) :=
    BoundedContinuousFunction.toLp_denseRange ℝ (kestenMcKayMeasure q) (p := 2) ℝ (by norm_num)
  obtain ⟨g, hg⟩ := Metric.denseRange_iff.mp hd_bcf f (ε / 2) (half_pos hε)
  let gIcc : C(Set.Icc (-2 : ℝ) 2, ℝ) :=
    ⟨fun x => g x.1, g.continuous.comp continuous_subtype_val⟩
  have hmem := continuousMap_mem_polynomialFunctions_closure (-2) 2 gIcc
  rw [← SetLike.mem_coe, Subalgebra.topologicalClosure_coe, Metric.mem_closure_iff] at hmem
  obtain ⟨h, hh_range, hh_dist⟩ := hmem (ε / 2) (half_pos hε)
  rw [polynomialFunctions_coe] at hh_range
  obtain ⟨P, rfl⟩ := hh_range
  refine ⟨P, ?_⟩
  have hP_diff : dist (polyToKestenMcKayLp q hq P)
      (BoundedContinuousFunction.toLp 2 (kestenMcKayMeasure q) ℝ g) ≤ ε / 2 := by
    rw [dist_eq_norm]
    have hae_sub : ∀ᵐ x ∂kestenMcKayMeasure q,
        ‖(polyToKestenMcKayLp q hq P -
          BoundedContinuousFunction.toLp 2 (kestenMcKayMeasure q) ℝ g) x‖ ≤ ε / 2 := by
      filter_upwards [ae_mem_Icc_kestenMcKayMeasure hq,
        MemLp.coeFn_toLp (memLp_eval_kestenMcKayMeasure hq P),
        BoundedContinuousFunction.coeFn_toLp (p := 2) (μ := kestenMcKayMeasure q) (𝕜 := ℝ) g,
        Lp.coeFn_sub (polyToKestenMcKayLp q hq P)
          (BoundedContinuousFunction.toLp 2 (kestenMcKayMeasure q) ℝ g)] with x hx hP hg_lp hsub
      rw [hsub, Pi.sub_apply]
      dsimp only [polyToKestenMcKayLp, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hP, hg_lp]
      have hpt :
          dist (gIcc ⟨x, hx⟩) (Polynomial.toContinuousMapOnAlgHom (Set.Icc (-2 : ℝ) 2) P ⟨x, hx⟩) ≤
            dist gIcc (Polynomial.toContinuousMapOnAlgHom (Set.Icc (-2 : ℝ) 2) P) :=
        ContinuousMap.dist_apply_le_dist _
      rw [Real.dist_eq, abs_sub_comm] at hpt
      exact le_of_lt (lt_of_le_of_lt hpt hh_dist)
    have hnorm := MeasureTheory.Lp.norm_le_of_ae_bound (by positivity : 0 ≤ ε / 2) hae_sub
    simpa [MeasureTheory.measureUnivNNReal] using hnorm
  calc dist f (polyToKestenMcKayLp q hq P)
      ≤ dist f (BoundedContinuousFunction.toLp 2 (kestenMcKayMeasure q) ℝ g) +
          dist (BoundedContinuousFunction.toLp 2 (kestenMcKayMeasure q) ℝ g)
            (polyToKestenMcKayLp q hq P) := dist_triangle _ _ _
    _ = dist f (BoundedContinuousFunction.toLp 2 (kestenMcKayMeasure q) ℝ g) +
          dist (polyToKestenMcKayLp q hq P)
            (BoundedContinuousFunction.toLp 2 (kestenMcKayMeasure q) ℝ g) := by
          rw [_root_.dist_comm (BoundedContinuousFunction.toLp _ _ _ g)]
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hg hP_diff
    _ = ε := add_halves ε

/-- Completeness of $\{X_{r,q}\}_{r \in \mathbb{N}}$ in $L^2(\mathbb{R}, \mu_q)$
(`Lemma \ref{lemma:orthogonal}`). -/
theorem dense_span_serreChebyshev_kestenMcKayLp {q : ℕ} (hq : 1 ≤ q) :
    Dense (Submodule.span ℝ (Set.range fun n : ℕ =>
      polyToKestenMcKayLp (q : ℝ) (Nat.one_le_cast.mpr hq)
        (Polynomial.serreChebyshev ℝ (q : ℕ∞) n)) :
      Set (Lp ℝ 2 (kestenMcKayMeasure (q : ℝ)))) := by
  have hsub : Set.range (polyToKestenMcKayLp (q : ℝ) (Nat.one_le_cast.mpr hq)) ⊆
      (Submodule.span ℝ (Set.range fun n : ℕ =>
        polyToKestenMcKayLp (q : ℝ) (Nat.one_le_cast.mpr hq)
          (Polynomial.serreChebyshev ℝ (q : ℕ∞) n)) :
        Set (Lp ℝ 2 (kestenMcKayMeasure (q : ℝ)))) := by
    rintro _ ⟨P, rfl⟩
    rw [Polynomial.eq_sum_serreChebyshev ℝ (q : ℕ∞) P, map_sum]
    refine Submodule.sum_mem _ fun n _ => ?_
    rw [← smul_eq_C_mul, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  exact (denseRange_polyToKestenMcKayLp (Nat.one_le_cast.mpr hq)).mono hsub

end Orthogonality

/-! ### 6. Chebyshev Moments of Finite Regular Graphs (Lemma 2.10) -/

section ChebyshevMoments

private lemma matrix_nbw_mul_one {Γ : SerreGraph} [Fintype Γ.V] [DecidableEq Γ.V] {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) :
    Matrix.of (nbwMatrix Γ 1) * Matrix.of (nbwMatrix Γ 1) =
      Matrix.of (nbwMatrix Γ 2) + ((q : ℂ) + 1) • (1 : Matrix Γ.V Γ.V ℂ) := by
  ext u v
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  have hnat := nbwCount_two_eq hReg u v
  have hcast := congrArg (Nat.cast : ℕ → ℂ) hnat
  push_cast at hcast
  simpa [nbwMatrix_def] using hcast

private lemma matrix_nbw_mul_of_two_le {Γ : SerreGraph} [Fintype Γ.V] {q r : ℕ}
    (hReg : IsRegular Γ (q + 1)) (hr : 2 ≤ r) :
    Matrix.of (nbwMatrix Γ 1) * Matrix.of (nbwMatrix Γ r) =
      Matrix.of (nbwMatrix Γ (r + 1)) + (q : ℂ) • Matrix.of (nbwMatrix Γ (r - 1)) := by
  ext u v
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hnat := nbwCount_add_one_eq hReg hr u v
  have hcast := congrArg (Nat.cast : ℕ → ℂ) hnat
  push_cast at hcast
  simpa [nbwMatrix_def] using hcast

/-- Matrix Serre–Chebyshev identity $A_r = q^{r/2} X_{r,q}(q^{-1/2} A)$ on finite regular graphs. -/
theorem aeval_scaledAdjMatrix_serreChebyshev {Γ : SerreGraph} [Fintype Γ.V] [DecidableEq Γ.V]
    {q : ℕ} (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) (r : ℕ) :
    (((q : ℝ) ^ ((r : ℝ) / 2) : ℝ) : ℂ) •
        Polynomial.aeval (scaledAdjMatrix Γ (q : ℝ)) (Polynomial.serreChebyshev ℝ (q : ℕ∞) r) =
      Matrix.of (nbwMatrix Γ r) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
  have hc_mul : (q : ℝ) ^ ((1 : ℝ) / 2) * (q : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add hq_pos]; norm_num
  have hc_sq : ((q : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (q : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
    have hexp2 : -(1 / 2 : ℝ) * (2 : ℕ) = -1 := by norm_num
    rw [hexp2, Real.rpow_neg_one]
  have hscaled_eq : scaledAdjMatrix Γ (q : ℝ) =
      (((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • Matrix.of (nbwMatrix Γ 1) := by
    ext u v; simp [scaledAdjMatrix, adjMatrix_def]
  induction r using Nat.twoStepInduction with
  | zero =>
    simp only [Nat.cast_zero, zero_div, Real.rpow_zero, Complex.ofReal_one, one_smul,
      serreChebyshev_zero, map_one]
    ext u v; simp [Matrix.one_apply, nbwMatrix_zero]
  | one =>
    rw [Nat.cast_one, serreChebyshev_one, aeval_X, hscaled_eq, smul_smul, ← Complex.ofReal_mul,
      hc_mul, Complex.ofReal_one, one_smul]
  | more m ih0 ih1 =>
    cases m with
    | zero =>
      simp only [zero_add, Nat.cast_ofNat, serreChebyshev_two, serreParamInv_natCast, map_sub,
        map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
      have hq2 : (q : ℝ) ^ ((2 : ℝ) / 2) = (q : ℝ) := by norm_num
      have hcoeff : ((q : ℂ) * ((1 + (q : ℝ)⁻¹ : ℝ) : ℂ)) = (q : ℂ) + 1 := by
        rw [Complex.ofReal_add, Complex.ofReal_one, mul_add, mul_one, Complex.ofReal_inv (q : ℝ),
          Complex.ofReal_natCast, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega : q ≠ 0))]
      rw [hq2, hscaled_eq, smul_pow, smul_sub, smul_smul, ← Complex.ofReal_pow, hc_sq,
        ← Complex.ofReal_mul, mul_inv_cancel₀ hq_ne, Complex.ofReal_one, one_smul,
        ← IsScalarTower.algebraMap_smul ℂ (1 + (q : ℝ)⁻¹), smul_smul,
        show (algebraMap ℝ ℂ) (1 + (q : ℝ)⁻¹) = ((1 + (q : ℝ)⁻¹ : ℝ) : ℂ) from rfl,
        Complex.ofReal_natCast, hcoeff, sq, matrix_nbw_mul_one hReg]
      abel
    | succ k =>
      have hrec := Polynomial.serreChebyshev_add_three ℝ (q : ℕ∞) k
      rw [show k + 1 + 2 = k + 3 by omega, hrec, map_sub, map_mul, aeval_X]
      have hpow3 : (q : ℝ) ^ (((k + 3 : ℕ) : ℝ) / 2) =
          (q : ℝ) ^ ((1 : ℝ) / 2) * (q : ℝ) ^ (((k + 2 : ℕ) : ℝ) / 2) := by
        rw [← Real.rpow_add hq_pos]; congr 1; push_cast; ring
      have hpow1 : (q : ℝ) ^ (((k + 3 : ℕ) : ℝ) / 2) =
          (q : ℝ) * (q : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) := by
        conv_rhs => lhs; rw [← Real.rpow_one (q : ℝ)]
        rw [← Real.rpow_add hq_pos]; congr 1; push_cast; ring
      have hterm1 : (((q : ℝ) ^ (((k + 3 : ℕ) : ℝ) / 2) : ℝ) : ℂ) •
          (scaledAdjMatrix Γ (q : ℝ) *
            Polynomial.aeval (scaledAdjMatrix Γ (q : ℝ))
              (Polynomial.serreChebyshev ℝ (q : ℕ∞) (k + 2))) =
          Matrix.of (nbwMatrix Γ 1) * Matrix.of (nbwMatrix Γ (k + 2)) := by
        rw [hpow3, Complex.ofReal_mul, mul_comm (((q : ℝ) ^ ((1 : ℝ) / 2) : ℝ) : ℂ),
          mul_smul, hscaled_eq, smul_mul_assoc,
          smul_smul (((q : ℝ) ^ ((1 : ℝ) / 2) : ℝ) : ℂ),
          ← Complex.ofReal_mul, hc_mul, Complex.ofReal_one, one_smul,
          ← mul_smul_comm, show k + 2 = k + 1 + 1 by omega, ← hscaled_eq, ih1]
      have hterm2 : (((q : ℝ) ^ (((k + 3 : ℕ) : ℝ) / 2) : ℝ) : ℂ) •
          Polynomial.aeval (scaledAdjMatrix Γ (q : ℝ))
            (Polynomial.serreChebyshev ℝ (q : ℕ∞) (k + 1)) =
          (q : ℂ) • Matrix.of (nbwMatrix Γ (k + 1)) := by
        rw [hpow1, Complex.ofReal_mul, mul_smul, ih0, Complex.ofReal_natCast]
      rw [smul_sub, hterm1, hterm2]
      have hmat := matrix_nbw_mul_of_two_le hReg (r := k + 2) (by omega)
      rw [show k + 2 - 1 = k + 1 by omega] at hmat
      rw [hmat]; abel

/-- First geometric Chebyshev moment formula (`\eqref{1stchebgeo}`):
$$\int_{\mathbb{R}} X_{r, q}(x)\,d\mu_G(x) = q^{-r/2} \frac{f_r(G)}{|V|}.$$ -/
theorem integral_serreChebyshev_graphSpectralMeasure {Γ : SerreGraph} [Fintype Γ.V]
    [DecidableEq Γ.V] [Nonempty Γ.V] {q : ℕ} (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q)
    (r : ℕ) :
    ∫ x, (Polynomial.serreChebyshev ℝ (q : ℕ∞) r).eval x
        ∂(graphSpectralMeasure Γ (q : ℝ) : Measure ℝ) =
      (q : ℝ) ^ (-((r : ℝ) / 2)) * ((closedNbwCount Γ r : ℝ) / (Fintype.card Γ.V : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpos_pow : 0 < (q : ℝ) ^ ((r : ℝ) / 2) := Real.rpow_pos_of_pos hq_pos _
  have hmat := aeval_scaledAdjMatrix_serreChebyshev hReg hq r
  have htrace_eq : ((q : ℝ) ^ ((r : ℝ) / 2)) *
      Complex.re ((Polynomial.aeval (scaledAdjMatrix Γ (q : ℝ))
        (Polynomial.serreChebyshev ℝ (q : ℕ∞) r)).trace) =
      (closedNbwCount Γ r : ℝ) := by
    have ht := congr_arg (fun M : Matrix Γ.V Γ.V ℂ => Complex.re M.trace) hmat
    rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at ht
    have hrhs : Complex.re (Matrix.of (nbwMatrix Γ r)).trace = (closedNbwCount Γ r : ℝ) := by
      change Complex.re (∑ v : Γ.V, nbwMatrix Γ r v v) = ((∑ v : Γ.V, nbwCount Γ r v v : ℕ) : ℝ)
      simp [nbwMatrix_def]
    exact ht.trans hrhs
  rw [integral_polynomial_graphSpectralMeasure]
  have hre : Complex.re ((Polynomial.aeval (scaledAdjMatrix Γ (q : ℝ))
      (Polynomial.serreChebyshev ℝ (q : ℕ∞) r)).trace) =
      (q : ℝ) ^ (-((r : ℝ) / 2)) * (closedNbwCount Γ r : ℝ) := by
    rw [Real.rpow_neg hq_pos.le, inv_mul_eq_div, eq_div_iff hpos_pow.ne', mul_comm]
    exact htrace_eq
  rw [hre]; ring

/-- Second geometric Chebyshev moment formula (`\eqref{2ndchebgeo}`):
$$\int_{\mathbb{R}} X_r(x)\,d\mu_G(x) =
  q^{-r/2} \frac{1}{|V|} \sum_{k=0}^{\lfloor r/2 \rfloor} f_{r - 2k}(G).$$ -/
theorem integral_vietaFibonacci_graphSpectralMeasure {Γ : SerreGraph} [Fintype Γ.V]
    [DecidableEq Γ.V] [Nonempty Γ.V] {q : ℕ} (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q)
    (r : ℕ) :
    ∫ x, (Polynomial.vietaFibonacci ℝ r).eval x
        ∂(graphSpectralMeasure Γ (q : ℝ) : Measure ℝ) =
      (q : ℝ) ^ (-((r : ℝ) / 2)) *
        ((Fintype.card Γ.V : ℝ)⁻¹ *
          ∑ k ∈ Finset.range (r / 2 + 1), (closedNbwCount Γ (r - 2 * k) : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [integral_graphSpectralMeasure, Polynomial.vietaFibonacci_eq_sum_serreChebyshev ℝ (q : ℕ∞) r]
  simp only [eval_finsetSum, eval_mul, eval_C, serreParamInv_natCast, smul_eq_mul]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hk2 : 2 * k ≤ r := by omega
  have hterm := integral_serreChebyshev_graphSpectralMeasure hReg hq (r - 2 * k)
  rw [integral_graphSpectralMeasure] at hterm
  simp only [smul_eq_mul] at hterm
  have hpow_k : ((q : ℝ)⁻¹) ^ k = (q : ℝ) ^ (-(k : ℝ)) := by
    rw [← Real.rpow_natCast, Real.inv_rpow hq_pos.le, ← Real.rpow_neg hq_pos.le]
  have hpow_tot : (q : ℝ) ^ (-(k : ℝ)) * (q : ℝ) ^ (-(((r - 2 * k : ℕ) : ℝ) / 2)) =
      (q : ℝ) ^ (-((r : ℝ) / 2)) := by
    rw [← Real.rpow_add hq_pos]; congr 1
    rw [Nat.cast_sub hk2, Nat.cast_mul, Nat.cast_ofNat]; ring
  calc ((Fintype.card Γ.V : ℝ)⁻¹ *
          ∑ i : Γ.V, ((q : ℝ)⁻¹) ^ k *
            (Polynomial.serreChebyshev ℝ (q : ℕ∞) (r - 2 * k)).eval
              ((isHermitian_scaledAdjMatrix Γ (q : ℝ)).eigenvalues i))
      = ((q : ℝ)⁻¹) ^ k * (((Fintype.card Γ.V : ℝ)⁻¹ *
          ∑ i : Γ.V, (Polynomial.serreChebyshev ℝ (q : ℕ∞) (r - 2 * k)).eval
            ((isHermitian_scaledAdjMatrix Γ (q : ℝ)).eigenvalues i))) := by
          rw [← Finset.mul_sum]; ring
    _ = ((q : ℝ)⁻¹) ^ k * ((q : ℝ) ^ (-(((r - 2 * k : ℕ) : ℝ) / 2)) *
          ((closedNbwCount Γ (r - 2 * k) : ℝ) / (Fintype.card Γ.V : ℝ))) := by
          rw [hterm]
    _ = (q : ℝ) ^ (-((r : ℝ) / 2)) *
          ((Fintype.card Γ.V : ℝ)⁻¹ * (closedNbwCount Γ (r - 2 * k) : ℝ)) := by
          rw [hpow_k, ← mul_assoc, hpow_tot]; ring

private lemma closedNbwCount_two_step {Γ : SerreGraph} [Fintype Γ.V] {q r : ℕ}
    (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) (hr : 1 ≤ r) :
    closedNbwCount Γ (r + 2) + circuitCount Γ r =
      circuitCount Γ (r + 2) + q * closedNbwCount Γ r := by
  have h1 := closedNbwCount_eq_circuitCount_add hReg hq (r := r + 2) (by omega)
  have h2 := closedNbwCount_eq_circuitCount_add hReg hq (r := r) hr
  have hsplit :
      (∑ i ∈ Finset.Ico 1 ((r + 2 + 1) / 2), q ^ (i - 1) * circuitCount Γ (r + 2 - 2 * i)) =
      circuitCount Γ r +
        q * ∑ j ∈ Finset.Ico 1 ((r + 1) / 2), q ^ (j - 1) * circuitCount Γ (r - 2 * j) := by
    have hupper : (r + 2 + 1) / 2 = (r + 1) / 2 + 1 := by omega
    rw [hupper, Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < (r + 1) / 2 + 1)]
    simp only [Nat.sub_self, pow_zero, one_mul, Nat.add_sub_cancel]
    congr 1
    rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
    have hlen : (r + 1) / 2 + 1 - 2 = (r + 1) / 2 - 1 := by omega
    rw [hlen]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hidx1 : 2 + m - 1 = (1 + m - 1) + 1 := by omega
    have hidx2 : r + 2 - 2 * (2 + m) = r - 2 * (1 + m) := by omega
    rw [hidx1, hidx2, pow_succ', mul_assoc]
  rw [hsplit] at h1
  zify [hq] at h1 h2 ⊢
  rw [h1, h2]; ring

/-- Circuit Chebyshev moment formula (`\eqref{circuitnumber}`):
$$\int_{\mathbb{R}} Y_r(x)\,d\mu_G(x) =
  \int_{\mathbb{R}} Y_r(x)\,d\mu_q(x) + q^{-r/2} \frac{c_r(G)}{|V|}.$$ -/
theorem integral_vietaLucas_graphSpectralMeasure {Γ : SerreGraph} [Fintype Γ.V]
    [DecidableEq Γ.V] [Nonempty Γ.V] {q : ℕ} (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q)
    (r : ℕ) :
    ∫ x, (Polynomial.vietaLucas ℝ r).eval x
        ∂(graphSpectralMeasure Γ (q : ℝ) : Measure ℝ) =
      ∫ x, (Polynomial.vietaLucas ℝ r).eval x ∂kestenMcKayMeasure (q : ℝ) +
        (q : ℝ) ^ (-((r : ℝ) / 2)) * ((circuitCount Γ r : ℝ) / (Fintype.card Γ.V : ℝ)) := by
  have : IsProbabilityMeasure (kestenMcKayMeasure (q : ℝ)) :=
    isProbabilityMeasure_kestenMcKayMeasure (Nat.one_le_cast.mpr hq)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcard_ne : (Fintype.card Γ.V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  induction r using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have h1 : Polynomial.vietaLucas ℝ 1 = Polynomial.serreChebyshev ℝ (q : ℕ∞) 1 := by
      simp [vietaLucas_one, serreChebyshev_one]
    rw [h1, integral_serreChebyshev_graphSpectralMeasure hReg hq 1]
    have horth := integral_serreChebyshev_mul_kestenMcKayMeasure hq 1 0
    simp only [serreChebyshev_zero, eval_one, mul_one, ne_eq, zero_ne_one, not_false_eq_true,
      ↓reduceIte] at horth
    rw [horth, zero_add]
    have hfc := closedNbwCount_eq_circuitCount_add hReg hq (r := 1) le_rfl
    simp only [show (1 + 1) / 2 = 1 by omega, Finset.Ico_self, Finset.sum_empty, mul_zero,
      add_zero] at hfc
    rw [hfc]
  | more m ih0 _ =>
    cases m with
    | zero =>
      have hLHS2 : ∫ x, (Polynomial.vietaLucas ℝ 2).eval x
          ∂(graphSpectralMeasure Γ (q : ℝ) : Measure ℝ) =
          ((q : ℝ)⁻¹ - 1) + (q : ℝ)⁻¹ * ((closedNbwCount Γ 2 : ℝ) / (Fintype.card Γ.V : ℝ)) := by
        rw [show (2 : ℕ) = 0 + 2 from rfl, vietaLucas_add_two]
        simp only [eval_sub]
        have hX2 := integral_vietaFibonacci_graphSpectralMeasure hReg hq 2
        have hX0 := integral_vietaFibonacci_graphSpectralMeasure hReg hq 0
        have hsub_spec : (∫ x, ((Polynomial.vietaFibonacci ℝ 2).eval x -
              (Polynomial.vietaFibonacci ℝ 0).eval x)
              ∂(graphSpectralMeasure Γ (q : ℝ) : Measure ℝ)) =
            (∫ x, (Polynomial.vietaFibonacci ℝ 2).eval x
              ∂(graphSpectralMeasure Γ (q : ℝ) : Measure ℝ)) -
            (∫ x, (Polynomial.vietaFibonacci ℝ 0).eval x
              ∂(graphSpectralMeasure Γ (q : ℝ) : Measure ℝ)) := by
          rw [integral_graphSpectralMeasure, integral_graphSpectralMeasure,
            integral_graphSpectralMeasure]
          simp only [smul_eq_mul, Finset.sum_sub_distrib]; ring
        rw [hsub_spec, hX2, hX0]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.mul_zero,
          Nat.sub_zero, Nat.sub_self, closedNbwCount_zero, Nat.cast_zero, zero_div, neg_zero,
          Real.rpow_zero]
        have hpow2 : (q : ℝ) ^ (-(((2 : ℕ) : ℝ) / 2)) = (q : ℝ)⁻¹ := by
          push_cast; rw [show -((2 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]
        rw [hpow2]; field_simp [hq_pos.ne', hcard_ne]; ring
      rw [zero_add, hLHS2, integral_vietaLucas_kestenMcKayMeasure hq 2]
      have hev2 : Even (2 : ℕ) := even_two
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte, hev2]
      have hfc2 := closedNbwCount_eq_circuitCount_add hReg hq (r := 2) (by omega)
      simp only [show (2 + 1) / 2 = 1 by omega, Finset.Ico_self, Finset.sum_empty, mul_zero,
        add_zero] at hfc2
      have hpow2 : (q : ℝ) ^ (-(((2 : ℕ) : ℝ) / 2)) = (q : ℝ)⁻¹ := by
        push_cast; rw [show -((2 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]
      rw [hpow2, hfc2]; field_simp [hq_pos.ne', hcard_ne]; ring
    | succ k =>
      rw [show k + 1 + 2 = k + 3 by omega]
      have hk1 : 1 ≤ k + 1 := by omega
      have hpow_q : (q : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) / 2)) =
          (q : ℝ) ^ (-(((k + 3 : ℕ) : ℝ) / 2)) * (q : ℝ) := by
        conv_rhs => rhs; rw [← Real.rpow_one (q : ℝ)]
        rw [← Real.rpow_add hq_pos]; congr 1; push_cast; ring
      have hpoly_rel : ∀ x : ℝ,
          (Polynomial.vietaLucas ℝ (k + 3)).eval x -
            (q : ℝ)⁻¹ * (Polynomial.vietaLucas ℝ (k + 1)).eval x =
            (Polynomial.serreChebyshev ℝ (q : ℕ∞) (k + 3)).eval x -
              (Polynomial.serreChebyshev ℝ (q : ℕ∞) (k + 1)).eval x := by
        intro x
        obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hk1
        rcases j with _ | m
        · have hk0 : k = 0 := by omega
          subst hk0
          simp only [zero_add, vietaLucas_add_two, serreChebyshev_add_two, serreParamInv_natCast,
            vietaLucas_one, serreChebyshev_one, vietaFibonacci_one, eval_sub, eval_mul, eval_C,
            eval_X]
          ring
        · have hk : k = m + 1 := by omega
          subst hk
          rw [show m + 1 + 3 = (m + 2) + 2 by omega,
            show m + 1 + 1 = m + 2 by omega,
            vietaLucas_add_two, vietaLucas_add_two,
            serreChebyshev_add_two, serreChebyshev_add_two, serreParamInv_natCast]
          simp only [eval_sub, eval_mul, eval_C]
          ring
      have hstep_LHS :
          (∫ x, (Polynomial.vietaLucas ℝ (k + 3)).eval x
              ∂(graphSpectralMeasure Γ (q : ℝ) : Measure ℝ)) -
            (q : ℝ)⁻¹ * (∫ x, (Polynomial.vietaLucas ℝ (k + 1)).eval x
              ∂(graphSpectralMeasure Γ (q : ℝ) : Measure ℝ)) =
            (q : ℝ) ^ (-(((k + 3 : ℕ) : ℝ) / 2)) * ((Fintype.card Γ.V : ℝ)⁻¹ *
              ((closedNbwCount Γ (k + 3) : ℝ) -
                (q : ℝ) * (closedNbwCount Γ (k + 1) : ℝ))) := by
        have hspec_lin :
            (∫ x, (Polynomial.vietaLucas ℝ (k + 3)).eval x
                ∂(graphSpectralMeasure Γ (q : ℝ) : Measure ℝ)) -
              (q : ℝ)⁻¹ * (∫ x, (Polynomial.vietaLucas ℝ (k + 1)).eval x
                ∂(graphSpectralMeasure Γ (q : ℝ) : Measure ℝ)) =
              (∫ x, (Polynomial.serreChebyshev ℝ (q : ℕ∞) (k + 3)).eval x
                ∂(graphSpectralMeasure Γ (q : ℝ) : Measure ℝ)) -
              (∫ x, (Polynomial.serreChebyshev ℝ (q : ℕ∞) (k + 1)).eval x
                ∂(graphSpectralMeasure Γ (q : ℝ) : Measure ℝ)) := by
          rw [integral_graphSpectralMeasure, integral_graphSpectralMeasure,
            integral_graphSpectralMeasure, integral_graphSpectralMeasure]
          simp only [smul_eq_mul]
          have hsum_eq : (∑ i : Γ.V, (Polynomial.vietaLucas ℝ (k + 3)).eval
              ((isHermitian_scaledAdjMatrix Γ (q : ℝ)).eigenvalues i)) -
              (q : ℝ)⁻¹ * (∑ i : Γ.V, (Polynomial.vietaLucas ℝ (k + 1)).eval
                ((isHermitian_scaledAdjMatrix Γ (q : ℝ)).eigenvalues i)) =
              (∑ i : Γ.V, (Polynomial.serreChebyshev ℝ (q : ℕ∞) (k + 3)).eval
                ((isHermitian_scaledAdjMatrix Γ (q : ℝ)).eigenvalues i)) -
              (∑ i : Γ.V, (Polynomial.serreChebyshev ℝ (q : ℕ∞) (k + 1)).eval
                ((isHermitian_scaledAdjMatrix Γ (q : ℝ)).eigenvalues i)) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ => hpoly_rel _
          linear_combination ((Fintype.card Γ.V : ℝ)⁻¹) * hsum_eq
        rw [hspec_lin, integral_serreChebyshev_graphSpectralMeasure hReg hq (k + 3),
          integral_serreChebyshev_graphSpectralMeasure hReg hq (k + 1), hpow_q]; ring
      have h2step := congrArg (Nat.cast : ℕ → ℝ) (closedNbwCount_two_step hReg hq hk1)
      push_cast at h2step
      have hdiff_fc : (closedNbwCount Γ (k + 3) : ℝ) - (q : ℝ) * (closedNbwCount Γ (k + 1) : ℝ) =
          (circuitCount Γ (k + 3) : ℝ) - (circuitCount Γ (k + 1) : ℝ) := by linarith
      have hstep_muq :
          (∫ x, (Polynomial.vietaLucas ℝ (k + 3)).eval x ∂kestenMcKayMeasure (q : ℝ)) -
            (q : ℝ)⁻¹ * (∫ x, (Polynomial.vietaLucas ℝ (k + 1)).eval x
              ∂kestenMcKayMeasure (q : ℝ)) = 0 := by
        rw [integral_vietaLucas_kestenMcKayMeasure hq (k + 3),
          integral_vietaLucas_kestenMcKayMeasure hq (k + 1)]
        have hne3 : k + 3 ≠ 0 := by omega
        have hne1 : k + 1 ≠ 0 := by omega
        rw [ite_eq_right_iff.mpr fun h => absurd h hne3,
          ite_eq_right_iff.mpr fun h => absurd h hne1]
        have hev_iff : Even (k + 3) ↔ Even (k + 1) :=
          ⟨fun ⟨t, ht⟩ => ⟨t - 1, by omega⟩, fun ⟨t, ht⟩ => ⟨t + 1, by omega⟩⟩
        by_cases hev : Even (k + 1)
        · have hev3 : Even (k + 3) := hev_iff.mpr hev
          rw [ite_eq_left_iff.mpr fun h => absurd hev3 h,
            ite_eq_left_iff.mpr fun h => absurd hev h, hpow_q]
          field_simp [hq_pos.ne']; ring
        · have hev3 : ¬ Even (k + 3) := fun h => hev (hev_iff.mp h)
          simp [hev, hev3]
      have hih : ∫ x, (Polynomial.vietaLucas ℝ (k + 1)).eval x
          ∂(graphSpectralMeasure Γ (q : ℝ) : Measure ℝ) =
          ∫ x, (Polynomial.vietaLucas ℝ (k + 1)).eval x ∂kestenMcKayMeasure (q : ℝ) +
            (q : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) / 2)) *
              ((circuitCount Γ (k + 1) : ℝ) / (Fintype.card Γ.V : ℝ)) := by
        simpa [Nat.add_comm 1 k] using ih0
      have hstep_circ :
          (q : ℝ) ^ (-(((k + 3 : ℕ) : ℝ) / 2)) *
              ((circuitCount Γ (k + 3) : ℝ) / (Fintype.card Γ.V : ℝ)) -
            (q : ℝ)⁻¹ * ((q : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) / 2)) *
              ((circuitCount Γ (k + 1) : ℝ) / (Fintype.card Γ.V : ℝ))) =
            (q : ℝ) ^ (-(((k + 3 : ℕ) : ℝ) / 2)) * ((Fintype.card Γ.V : ℝ)⁻¹ *
              ((circuitCount Γ (k + 3) : ℝ) - (circuitCount Γ (k + 1) : ℝ))) := by
        rw [hpow_q]; field_simp [hq_pos.ne', hcard_ne]
      rw [hdiff_fc] at hstep_LHS
      linear_combination hstep_LHS + (q : ℝ)⁻¹ * hih - hstep_muq - hstep_circ

end ChebyshevMoments

end Papers.arxiv_2406_17505
