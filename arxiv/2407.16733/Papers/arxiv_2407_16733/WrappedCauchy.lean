module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Jacimovic, Marijan Markovic,
   "Conformally Natural Families of Probability Distributions on Hyperbolic Disc with a View on
   Geometric Deep Learning", arXiv:2407.16733 (v1), https://arxiv.org/abs/2407.16733. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Poisson
public import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Parametrization
public import TauCeti.Probability.Distributions.WrappedCauchy.Basic
import TauCeti.MeasureTheory.Integral.Circle.Haar
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Fourier

/-!
# The Wrapped Cauchy Family on the Unit Circle

This module formalizes Section 2 of *Conformally Natural Families of Probability Distributions on
Hyperbolic Disc with a View on Geometric Deep Learning* by Vladimir Jaćimović and Marijan Marković
(`arXiv:2407.16733v1`, `Conf-Nat.tex`, lines 91–153):

1. **Wrapped Cauchy density (`\label{wrapped_Cauchy}`, Eq. 2.1, lines 95–110, 138)**:
   - Angular density `wrappedCauchyAngularDensity r Φ φ` and complex density
     `wrappedCauchyDensity a z`, with equivalence on the unit circle
     (`wrappedCauchyDensity_circleMap_eq_angular`) and connection to the Poisson kernel
     (`wrappedCauchyDensity_eq_poissonKernel_div`).
   - Positivity (`wrappedCauchyDensity_pos`), reduction to the uniform density `1 / (2π)` at
     `a = 0` (`wrappedCauchyDensity_zero`, `wrappedCauchyAngularDensity_zero`), symmetry and
     unimodality around the mode `Φ` (`wrappedCauchyAngularDensity_symm`,
     `wrappedCauchyAngularDensity_le_self`, `wrappedCauchyAngularDensity_le_of_le_pi`), and
     boundary concentration limits as `r → 1⁻` (`tendsto_wrappedCauchyDensity_boundary_of_ne`,
     `wrappedCauchyDensity_boundary_self`, `tendsto_wrappedCauchyDensity_boundary_self`).
2. **Normalization, probability measure, Dirac limit, and center of mass (lines 98–110)**:
   - Unit normalization of the complex and angular wrapped Cauchy densities on `[0, 2π]`
     (`integral_wrappedCauchyDensity_eq_one`, `integral_wrappedCauchyAngularDensity_eq_one`).
   - The pushforward probability measure `wrappedCauchyCircleMeasure a` on the unit circle in `ℂ`
     (`isProbabilityMeasure_wrappedCauchyCircleMeasure`), weak convergence to the Dirac delta at
     `circleMap 0 1 Φ` as `a → circleMap 0 1 Φ`
     (`tendsto_integral_wrappedCauchyCircleMeasure_dirac`,
     `tendsto_integral_wrappedCauchyDensity_dirac`), and canonical identification with
     `TauCeti.Probability.wrappedCauchyMeasure` (`map_toCircle_tauCeti_wrappedCauchyMeasure`).
   - Center-of-mass identity showing that the first moment (mean value) of the wrapped Cauchy
     distribution with parameter `a` equals `a` (`integral_wrappedCauchyDensity_mean_eq`,
     `integral_id_wrappedCauchyCircleMeasure`).
3. **Möbius group action and conformal invariance (`\label{Mobius}`, Eq. 2.2 & Section 2
   Proposition 2.1, lines 112–136)**:
   - The disc/circle Möbius transformation `paperMoebius u b z` and its involutive specialization
     `paperInvolutiveMoebius b z`, together with `paperInvolutiveMoebius_zero`,
     `paperInvolutiveMoebius_self`, `paperInvolutiveMoebius_involutive`,
     `norm_paperMoebius_eq_one`, and `norm_paperMoebius_lt_one`.
   - Conformal covariance of the wrapped Cauchy density under the Möbius group action with the
     circle Jacobian `circleMoebiusJacobian` (`wrappedCauchyDensity_paperMoebius_mul_jacobian`),
     generation of every wrapped Cauchy density from the uniform density
     (`wrappedCauchyDensity_eq_uniform_mul_jacobian`), pushforward integral invariance on the unit
     circle (`integral_map_paperMoebius_wrappedCauchyCircleMeasure`), exact Borel measure
     pushforward invariance, generation from uniform, and transitivity
     (`map_paperMoebius_wrappedCauchyCircleMeasure`,
     `map_paperInvolutiveMoebius_wrappedCauchyCircleMeasure_zero`,
     `exists_moebius_map_wrappedCauchyCircleMeasure_eq`), and density transitivity
     (`exists_moebius_wrappedCauchyDensity_trans`).
-/

public section

namespace Papers.arxiv_2407_16733

open Complex MeasureTheory Metric Real Set Filter
open scoped ComplexConjugate Topology

/-! ### Wrapped Cauchy Density on the Unit Circle -/

/-- The angular form of the wrapped Cauchy probability density on the unit circle, with radial
concentration parameter `r`, modal angle `Φ`, and evaluation angle `φ`:
`p(φ) = (1 / (2π)) * (1 - r²) / (1 - 2r cos(φ - Φ) + r²)`. -/
noncomputable def wrappedCauchyAngularDensity (r Φ φ : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ((1 - r ^ 2) / (1 - 2 * r * Real.cos (φ - Φ) + r ^ 2))

/-- Unfolding lemma for `wrappedCauchyAngularDensity`. -/
theorem wrappedCauchyAngularDensity_def (r Φ φ : ℝ) :
    wrappedCauchyAngularDensity r Φ φ =
      (1 / (2 * Real.pi)) * ((1 - r ^ 2) / (1 - 2 * r * Real.cos (φ - Φ) + r ^ 2)) := by
  rfl

/-- The complex form of the wrapped Cauchy probability density on the unit circle in `ℂ`, with
disc parameter `a : ℂ` and circle point `z : ℂ`:
`p(z) = (1 / (2π)) * (1 - ‖a‖²) / ‖z - a‖²`. -/
noncomputable def wrappedCauchyDensity (a z : ℂ) : ℝ :=
  (1 / (2 * Real.pi)) * ((1 - ‖a‖ ^ 2) / ‖z - a‖ ^ 2)

/-- Unfolding lemma for `wrappedCauchyDensity`. -/
theorem wrappedCauchyDensity_def (a z : ℂ) :
    wrappedCauchyDensity a z = (1 / (2 * Real.pi)) * ((1 - ‖a‖ ^ 2) / ‖z - a‖ ^ 2) := by
  rfl

/-- Polar law-of-cosines identity for the squared distance between a point `circleMap 0 1 φ` on
the unit circle and a polar point `circleMap 0 r Φ`. -/
theorem norm_sq_circleMap_sub_circleMap (r Φ φ : ℝ) :
    ‖circleMap 0 1 φ - circleMap 0 r Φ‖ ^ 2 = 1 - 2 * r * Real.cos (φ - Φ) + r ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  simp only [circleMap_zero, Complex.exp_mul_I, one_mul, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
    Complex.sin_ofReal_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero, zero_add]
  have h1 : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have h2 : Real.cos Φ ^ 2 + Real.sin Φ ^ 2 = 1 := Real.cos_sq_add_sin_sq Φ
  rw [Real.cos_sub]
  linear_combination h1 + r ^ 2 * h2

/-- For `0 ≤ r`, evaluating the complex wrapped Cauchy density at `a = circleMap 0 r Φ` and
`z = circleMap 0 1 φ` yields the angular wrapped Cauchy density. -/
theorem wrappedCauchyDensity_circleMap_eq_angular {r : ℝ} (hr : 0 ≤ r) (Φ φ : ℝ) :
    wrappedCauchyDensity (circleMap 0 r Φ) (circleMap 0 1 φ) =
      wrappedCauchyAngularDensity r Φ φ := by
  rw [wrappedCauchyDensity_def, wrappedCauchyAngularDensity_def, norm_circleMap_zero,
    abs_of_nonneg hr, norm_sq_circleMap_sub_circleMap]

/-- On the unit circle `‖z‖ = 1`, the wrapped Cauchy density equals `(1 / (2π))` times the
Poisson kernel centered at `0`. -/
theorem wrappedCauchyDensity_eq_poissonKernel_div (a : ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    wrappedCauchyDensity a z = (1 / (2 * Real.pi)) * poissonKernel 0 a z := by
  rw [wrappedCauchyDensity_def, poissonKernel_def, sub_zero, sub_zero, hz, one_pow]

/-- On the parameterized unit circle `circleMap 0 1 φ`, the wrapped Cauchy density equals
`(1 / (2π))` times the Poisson kernel centered at `0`. -/
theorem wrappedCauchyDensity_circleMap_eq_poissonKernel_div (a : ℂ) (φ : ℝ) :
    wrappedCauchyDensity a (circleMap 0 1 φ) =
      (1 / (2 * Real.pi)) * poissonKernel 0 a (circleMap 0 1 φ) :=
  wrappedCauchyDensity_eq_poissonKernel_div a (by simp [norm_circleMap_zero])

/-- The wrapped Cauchy density is nonnegative whenever `‖a‖ ≤ 1`. -/
theorem wrappedCauchyDensity_nonneg {a : ℂ} (ha : ‖a‖ ≤ 1) (z : ℂ) :
    0 ≤ wrappedCauchyDensity a z := by
  rw [wrappedCauchyDensity_def]
  have h1 : 0 ≤ 1 - ‖a‖ ^ 2 := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg a) ha)
  positivity

/-- The wrapped Cauchy density is strictly positive for `‖a‖ < 1` and `‖z‖ = 1`. -/
theorem wrappedCauchyDensity_pos {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ = 1) :
    0 < wrappedCauchyDensity a z := by
  rw [wrappedCauchyDensity_def]
  have hnum : 0 < 1 - ‖a‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha
  have hne : z - a ≠ 0 :=
    (TauCeti.sub_ne_zero_and_one_sub_conj_mul_ne_zero_of_norm_lt_one_of_norm_eq_one ha hz).1
  have hden : 0 < ‖z - a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  positivity

/-- The angular wrapped Cauchy density is strictly positive for `0 ≤ r < 1`. -/
theorem wrappedCauchyAngularDensity_pos {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (Φ φ : ℝ) :
    0 < wrappedCauchyAngularDensity r Φ φ := by
  rw [← wrappedCauchyDensity_circleMap_eq_angular hr₀]
  refine wrappedCauchyDensity_pos ?_ (by simp [norm_circleMap_zero])
  simpa [norm_circleMap_zero, abs_of_nonneg hr₀] using hr₁

/-- At `a = 0`, the wrapped Cauchy density on the unit circle `‖z‖ = 1` reduces to the uniform
circular density `1 / (2π)`. -/
@[simp]
theorem wrappedCauchyDensity_zero {z : ℂ} (hz : ‖z‖ = 1) :
    wrappedCauchyDensity 0 z = 1 / (2 * Real.pi) := by
  rw [wrappedCauchyDensity_def, norm_zero, sub_zero, hz]
  norm_num

/-- At `r = 0`, the angular wrapped Cauchy density reduces to the uniform circular density
`1 / (2π)`. -/
@[simp]
theorem wrappedCauchyAngularDensity_zero (Φ φ : ℝ) :
    wrappedCauchyAngularDensity 0 Φ φ = 1 / (2 * Real.pi) := by
  rw [wrappedCauchyAngularDensity_def]
  ring

/-- **Symmetry of the angular wrapped Cauchy density**: `wrappedCauchyAngularDensity r Φ` is
symmetric about its modal angle `Φ`. -/
theorem wrappedCauchyAngularDensity_symm (r Φ δ : ℝ) :
    wrappedCauchyAngularDensity r Φ (Φ - δ) = wrappedCauchyAngularDensity r Φ (Φ + δ) := by
  rw [wrappedCauchyAngularDensity_def, wrappedCauchyAngularDensity_def]
  have h : Φ - δ - Φ = -(Φ + δ - Φ) := by ring
  rw [h, Real.cos_neg]

/-- **Global maximum (unimodality peak) of the angular wrapped Cauchy density**: for `0 ≤ r < 1`,
`wrappedCauchyAngularDensity r Φ φ` attains its global maximum at the modal angle `φ = Φ`. -/
theorem wrappedCauchyAngularDensity_le_self {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (Φ φ : ℝ) :
    wrappedCauchyAngularDensity r Φ φ ≤ wrappedCauchyAngularDensity r Φ Φ := by
  rw [wrappedCauchyAngularDensity_def, wrappedCauchyAngularDensity_def, sub_self, Real.cos_zero]
  have hpi : 0 ≤ 1 / (2 * Real.pi) := by positivity
  have hnum : 0 ≤ 1 - r ^ 2 := by nlinarith
  have hden_pos : 0 < 1 - 2 * r * 1 + r ^ 2 := by nlinarith
  have hden_le : 1 - 2 * r * 1 + r ^ 2 ≤ 1 - 2 * r * Real.cos (φ - Φ) + r ^ 2 := by
    have hcos : Real.cos (φ - Φ) ≤ 1 := Real.cos_le_one _
    nlinarith
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hnum hden_pos hden_le) hpi

/-- **Unimodal decay away from the mode**: for `0 ≤ r < 1` and `0 ≤ δ₁ ≤ δ₂ ≤ π`, the angular
wrapped Cauchy density decreases as the angular offset from `Φ` increases. -/
theorem wrappedCauchyAngularDensity_le_of_le_pi {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (Φ : ℝ) {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₁₂ : δ₁ ≤ δ₂) (hδ₂ : δ₂ ≤ Real.pi) :
    wrappedCauchyAngularDensity r Φ (Φ + δ₂) ≤ wrappedCauchyAngularDensity r Φ (Φ + δ₁) := by
  rw [wrappedCauchyAngularDensity_def, wrappedCauchyAngularDensity_def]
  have h1 : Φ + δ₁ - Φ = δ₁ := by ring
  have h2 : Φ + δ₂ - Φ = δ₂ := by ring
  rw [h1, h2]
  have hpi : 0 ≤ 1 / (2 * Real.pi) := by positivity
  have hnum : 0 ≤ 1 - r ^ 2 := by nlinarith
  have hden_pos : 0 < 1 - 2 * r * Real.cos δ₁ + r ^ 2 := by
    have hcos : Real.cos δ₁ ≤ 1 := Real.cos_le_one _
    nlinarith
  have hcos_le : Real.cos δ₂ ≤ Real.cos δ₁ :=
    Real.strictAntiOn_cos.antitoneOn ⟨hδ₁, hδ₁₂.trans hδ₂⟩ ⟨hδ₁.trans hδ₁₂, hδ₂⟩ hδ₁₂
  have hden_le : 1 - 2 * r * Real.cos δ₁ + r ^ 2 ≤ 1 - 2 * r * Real.cos δ₂ + r ^ 2 := by
    nlinarith
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hnum hden_pos hden_le) hpi

/-- Boundary concentration away from the mode: as `r → 1⁻`, the wrapped Cauchy density with
parameter `circleMap 0 r Φ` converges to `0` at every point `z ≠ circleMap 0 1 Φ`. -/
theorem tendsto_wrappedCauchyDensity_boundary_of_ne (Φ : ℝ) {z : ℂ}
    (hz : z ≠ circleMap 0 1 Φ) :
    Tendsto (fun r : ℝ ↦ wrappedCauchyDensity (circleMap 0 r Φ) z)
      (𝓝[<] 1) (𝓝 0) := by
  have hcont_c : Continuous fun r : ℝ ↦ circleMap 0 r Φ := by
    simp only [circleMap_zero]
    fun_prop
  have hnum : Tendsto (fun r : ℝ ↦ 1 - ‖circleMap 0 r Φ‖ ^ 2) (𝓝 1) (𝓝 0) := by
    have h1 : (1 : ℝ) - ‖circleMap 0 (1 : ℝ) Φ‖ ^ 2 = 0 := by
      simp [norm_circleMap_zero]
    rw [← h1]
    exact Continuous.tendsto (by fun_prop) 1
  have hden : Tendsto (fun r : ℝ ↦ ‖z - circleMap 0 r Φ‖ ^ 2)
      (𝓝 1) (𝓝 (‖z - circleMap 0 1 Φ‖ ^ 2)) :=
    Continuous.tendsto (by fun_prop) 1
  have hden_ne : ‖z - circleMap 0 1 Φ‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz))
  have hlim : Tendsto (fun r : ℝ ↦ wrappedCauchyDensity (circleMap 0 r Φ) z)
      (𝓝 1) (𝓝 0) := by
    have hq := (hnum.div hden hden_ne).const_mul (1 / (2 * Real.pi))
    simpa [wrappedCauchyDensity_def] using hq
  exact tendsto_nhdsWithin_of_tendsto_nhds hlim

/-- At the modal boundary point `z = circleMap 0 1 Φ`, the wrapped Cauchy density with parameter
`circleMap 0 r Φ` (`0 ≤ r < 1`) simplifies to `(1 / (2π)) * (1 + r) / (1 - r)`. -/
theorem wrappedCauchyDensity_boundary_self {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (Φ : ℝ) :
    wrappedCauchyDensity (circleMap 0 r Φ) (circleMap 0 1 Φ) =
      (1 / (2 * Real.pi)) * ((1 + r) / (1 - r)) := by
  rw [wrappedCauchyDensity_circleMap_eq_angular hr₀, wrappedCauchyAngularDensity_def,
    sub_self, Real.cos_zero]
  have hne : 1 - r ≠ 0 := sub_ne_zero.mpr hr₁.ne'
  congr 1
  calc (1 - r ^ 2) / (1 - 2 * r * 1 + r ^ 2)
      = ((1 + r) * (1 - r)) / ((1 - r) * (1 - r)) := by ring_nf
    _ = (1 + r) / (1 - r) := mul_div_mul_right (1 + r) (1 - r) hne

/-- Boundary concentration at the mode: as `r → 1⁻`, the wrapped Cauchy density at the modal
point `circleMap 0 1 Φ` diverges to `+∞`. -/
theorem tendsto_wrappedCauchyDensity_boundary_self (Φ : ℝ) :
    Tendsto (fun r : ℝ ↦ wrappedCauchyDensity (circleMap 0 r Φ) (circleMap 0 1 Φ))
      (𝓝[<] 1) atTop := by
  have hsub : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝 1) (𝓝 (1 - 1)) :=
        (continuous_const.sub continuous_id).tendsto 1
      rw [sub_self] at h
      exact tendsto_nhdsWithin_of_tendsto_nhds h
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact sub_pos.mpr hr
  have hinv : Tendsto (fun r : ℝ ↦ (1 / (2 * Real.pi)) * (1 - r)⁻¹) (𝓝[<] 1) atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity) (tendsto_inv_nhdsGT_zero.comp hsub)
  refine tendsto_atTop_mono' (𝓝[<] 1) ?_ hinv
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  rw [wrappedCauchyDensity_boundary_self hr.1.le hr.2]
  have h1 : 1 ≤ 1 + r := by linarith [hr.1]
  have h2 : 0 < 1 - r := sub_pos.mpr hr.2
  have h3 : (1 - r)⁻¹ ≤ (1 + r) / (1 - r) := by
    rw [← one_div]
    exact div_le_div_of_nonneg_right h1 h2.le
  exact mul_le_mul_of_nonneg_left h3 (by positivity)

/-! ### Normalization, Wrapped Cauchy Measure, and Mean Value -/

/-- The wrapped Cauchy density with parameter `a` (`‖a‖ < 1`) is continuous along the unit circle
parameterization `φ ↦ circleMap 0 1 φ`. -/
theorem continuous_wrappedCauchyDensity_circleMap {a : ℂ} (ha : ‖a‖ < 1) :
    Continuous fun φ : ℝ ↦ wrappedCauchyDensity a (circleMap 0 1 φ) := by
  simp only [wrappedCauchyDensity_def]
  refine continuous_const.mul (continuous_const.div ?_ fun φ ↦ ?_)
  · exact ((continuous_circleMap 0 1).sub continuous_const).norm.pow 2
  · have hne : circleMap 0 1 φ - a ≠ 0 :=
      (TauCeti.sub_ne_zero_and_one_sub_conj_mul_ne_zero_of_norm_lt_one_of_norm_eq_one ha
        (by simp [norm_circleMap_zero])).1
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)

/-- **Poisson integral formula for the wrapped Cauchy density**: integrating a function `f` that is
complex-differentiable on the open unit disc and continuous on the closed unit disc against the
wrapped Cauchy density with parameter `a` (`‖a‖ < 1`) reproduces `f a`. -/
theorem intervalIntegral_wrappedCauchyDensity_smul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} (hf : DiffContOnCl ℂ f (ball (0 : ℂ) 1))
    {a : ℂ} (ha : ‖a‖ < 1) :
    ∫ φ in (0 : ℝ)..2 * Real.pi,
      wrappedCauchyDensity a (circleMap 0 1 φ) • f (circleMap 0 1 φ) = f a := by
  have hP := hf.circleAverage_poissonKernel_smul (by simpa [mem_ball_zero_iff] using ha)
  rw [Real.circleAverage_def, ← intervalIntegral.integral_smul] at hP
  refine (intervalIntegral.integral_congr fun φ _ ↦ ?_).trans hP
  simp only [wrappedCauchyDensity_circleMap_eq_poissonKernel_div, one_div, ← smul_smul]
  rfl

/-- The wrapped Cauchy density integrates to `1` over `[0, 2π]` for every `a` in the open unit
disc `‖a‖ < 1`. -/
theorem integral_wrappedCauchyDensity_eq_one {a : ℂ} (ha : ‖a‖ < 1) :
    ∫ φ in (0 : ℝ)..2 * Real.pi, wrappedCauchyDensity a (circleMap 0 1 φ) = 1 := by
  have h := intervalIntegral_wrappedCauchyDensity_smul
    (f := fun _ : ℂ ↦ (1 : ℂ)) diffContOnCl_const ha
  have h1 : (∫ φ in (0 : ℝ)..2 * Real.pi,
      (wrappedCauchyDensity a (circleMap 0 1 φ) : ℂ)) = (1 : ℂ) := by
    simpa [Complex.real_smul] using h
  rw [intervalIntegral.integral_ofReal] at h1
  exact Complex.ofReal_inj.mp h1

/-- The angular wrapped Cauchy density integrates to `1` over `[0, 2π]` for every `0 ≤ r < 1`
and modal angle `Φ`. -/
theorem integral_wrappedCauchyAngularDensity_eq_one {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (Φ : ℝ) :
    ∫ φ in (0 : ℝ)..2 * Real.pi, wrappedCauchyAngularDensity r Φ φ = 1 := by
  simp_rw [← wrappedCauchyDensity_circleMap_eq_angular hr₀]
  refine integral_wrappedCauchyDensity_eq_one ?_
  simpa [norm_circleMap_zero, abs_of_nonneg hr₀] using hr₁

/-- **Mean value (center of mass) of the wrapped Cauchy density**: for `‖a‖ < 1`, the first
circular moment `∫₀^{2π} p_{wC}(e^{iφ}) e^{iφ} dφ` equals `a`. -/
theorem integral_wrappedCauchyDensity_mean_eq {a : ℂ} (ha : ‖a‖ < 1) :
    ∫ φ in (0 : ℝ)..2 * Real.pi,
      (wrappedCauchyDensity a (circleMap 0 1 φ) : ℂ) * circleMap 0 1 φ = a := by
  have h := intervalIntegral_wrappedCauchyDensity_smul
    (f := fun z : ℂ ↦ z) differentiable_id.diffContOnCl ha
  simpa [Complex.real_smul] using h

/-- The wrapped Cauchy probability measure on `ℂ` supported on the unit circle, defined as the
pushforward under `circleMap 0 1` of Lebesgue measure on `(0, 2π]` weighted by
`wrappedCauchyDensity a (circleMap 0 1 φ)`. -/
noncomputable def wrappedCauchyCircleMeasure (a : Complex.UnitDisc) : Measure ℂ :=
  ((volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).withDensity
    (fun φ ↦ ENNReal.ofReal (wrappedCauchyDensity (a : ℂ) (circleMap 0 1 φ)))).map
      (circleMap 0 1)

/-- The wrapped Cauchy measure `wrappedCauchyCircleMeasure a` is supported almost everywhere on
the unit circle `sphere (0 : ℂ) 1`. -/
theorem ae_mem_sphere_wrappedCauchyCircleMeasure (a : Complex.UnitDisc) :
    ∀ᵐ z ∂(wrappedCauchyCircleMeasure a), z ∈ sphere (0 : ℂ) 1 := by
  change sphere (0 : ℂ) 1 ∈ ae (wrappedCauchyCircleMeasure a)
  rw [mem_ae_iff, wrappedCauchyCircleMeasure,
    Measure.map_apply (continuous_circleMap 0 1).measurable
      isClosed_sphere.measurableSet.compl]
  have hemp : circleMap 0 1 ⁻¹' (sphere (0 : ℂ) 1)ᶜ = ∅ := by
    ext φ
    simp
  rw [hemp, measure_empty]

/-- The wrapped Cauchy measure `wrappedCauchyCircleMeasure a` is a probability measure for every
`a : Complex.UnitDisc`. -/
instance isProbabilityMeasure_wrappedCauchyCircleMeasure (a : Complex.UnitDisc) :
    IsProbabilityMeasure (wrappedCauchyCircleMeasure a) := by
  constructor
  rw [wrappedCauchyCircleMeasure,
    Measure.map_apply (continuous_circleMap 0 1).measurable MeasurableSet.univ,
    preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hcont := continuous_wrappedCauchyDensity_circleMap a.norm_lt_one
  have hint : IntegrableOn (fun φ ↦ wrappedCauchyDensity (a : ℂ) (circleMap 0 1 φ))
      (Ioc (0 : ℝ) (2 * Real.pi)) volume :=
    hcont.integrableOn_Ioc
  have hnn : ∀ φ : ℝ, 0 ≤ wrappedCauchyDensity (a : ℂ) (circleMap 0 1 φ) :=
    fun φ ↦ wrappedCauchyDensity_nonneg a.norm_lt_one.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn),
    ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
    integral_wrappedCauchyDensity_eq_one a.norm_lt_one, ENNReal.ofReal_one]

/-- Integration against `wrappedCauchyCircleMeasure a` reduces to the interval integral over
`[0, 2π]` weighted by `wrappedCauchyDensity (a : ℂ) (circleMap 0 1 φ)`. -/
theorem integral_wrappedCauchyCircleMeasure {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Complex.UnitDisc) {f : ℂ → E} (hf : ContinuousOn f (sphere (0 : ℂ) 1)) :
    ∫ z, f z ∂(wrappedCauchyCircleMeasure a) =
      ∫ φ in (0 : ℝ)..2 * Real.pi,
        wrappedCauchyDensity (a : ℂ) (circleMap 0 1 φ) • f (circleMap 0 1 φ) := by
  let w : ℝ → ℝ := fun φ ↦ wrappedCauchyDensity (a : ℂ) (circleMap 0 1 φ)
  have hw_cont : Continuous w := continuous_wrappedCauchyDensity_circleMap a.norm_lt_one
  have hw_nn : ∀ φ, 0 ≤ w φ := fun φ ↦ wrappedCauchyDensity_nonneg a.norm_lt_one.le _
  have hmeas_f : AEStronglyMeasurable f (wrappedCauchyCircleMeasure a) := by
    rw [← Measure.restrict_eq_self_of_ae_mem (ae_mem_sphere_wrappedCauchyCircleMeasure a)]
    exact hf.aestronglyMeasurable isClosed_sphere.measurableSet
  rw [wrappedCauchyCircleMeasure] at hmeas_f ⊢
  rw [integral_map (continuous_circleMap 0 1).aemeasurable hmeas_f,
    integral_withDensity_eq_integral_toReal_smul (hw_cont.measurable.ennreal_ofReal)
      (ae_of_all _ fun φ ↦ ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le Real.two_pi_pos.le]
  refine setIntegral_congr_fun measurableSet_Ioc fun φ _ ↦ ?_
  rw [ENNReal.toReal_ofReal (hw_nn φ)]

/-- Integrating a function `f` that is holomorphic on the open unit disc and continuous on the
closed unit disc against `wrappedCauchyCircleMeasure a` reproduces `f a`. -/
theorem integral_wrappedCauchyCircleMeasure_of_diffContOnCl {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (a : Complex.UnitDisc) {f : ℂ → E} (hf : DiffContOnCl ℂ f (ball (0 : ℂ) 1)) :
    ∫ z, f z ∂(wrappedCauchyCircleMeasure a) = f (a : ℂ) := by
  have hf_sphere : ContinuousOn f (sphere (0 : ℂ) 1) :=
    hf.continuousOn.mono (by rw [closure_ball (0 : ℂ) one_ne_zero]; exact sphere_subset_closedBall)
  rw [integral_wrappedCauchyCircleMeasure a hf_sphere,
    intervalIntegral_wrappedCauchyDensity_smul hf a.norm_lt_one]

/-- **Center of mass of the wrapped Cauchy measure**: the expectation `∫ z ∂wC(a)` of the
wrapped Cauchy probability measure on the unit circle equals `(a : ℂ)`. -/
theorem integral_id_wrappedCauchyCircleMeasure (a : Complex.UnitDisc) :
    ∫ z : ℂ, z ∂(wrappedCauchyCircleMeasure a) = (a : ℂ) :=
  integral_wrappedCauchyCircleMeasure_of_diffContOnCl a differentiable_id.diffContOnCl

/-! ### Möbius Transformations and Conformal Invariance of the Wrapped Cauchy Family -/

/-- The disc/circle Möbius transformation `z ↦ u * (b - z) / (1 - conj b * z)` with rotation
factor `u : ℂ` and center parameter `b : ℂ`. -/
noncomputable def paperMoebius (u b z : ℂ) : ℂ :=
  u * ((b - z) / (1 - starRingEnd ℂ b * z))

/-- Unfolding lemma for `paperMoebius`. -/
theorem paperMoebius_def (u b z : ℂ) :
    paperMoebius u b z = u * ((b - z) / (1 - starRingEnd ℂ b * z)) := by
  rfl

/-- The involutive Möbius transformation `g_b(z) = (b - z) / (1 - conj b * z)`. -/
noncomputable def paperInvolutiveMoebius (b z : ℂ) : ℂ :=
  (b - z) / (1 - starRingEnd ℂ b * z)

/-- Unfolding lemma for `paperInvolutiveMoebius`. -/
theorem paperInvolutiveMoebius_def (b z : ℂ) :
    paperInvolutiveMoebius b z = (b - z) / (1 - starRingEnd ℂ b * z) := by
  rfl

/-- `paperMoebius` is `u` times `paperInvolutiveMoebius`. -/
theorem paperMoebius_eq_mul_paperInvolutiveMoebius (u b z : ℂ) :
    paperMoebius u b z = u * paperInvolutiveMoebius b z := by
  rfl

/-- At `u = 1`, `paperMoebius 1 b z` coincides with `paperInvolutiveMoebius b z`. -/
@[simp]
theorem paperMoebius_one (b z : ℂ) :
    paperMoebius 1 b z = paperInvolutiveMoebius b z := by
  simp [paperMoebius_def, paperInvolutiveMoebius_def]

/-- `paperMoebius u b` is Borel measurable on `ℂ`. -/
theorem measurable_paperMoebius (u b : ℂ) :
    Measurable (paperMoebius u b) := by
  unfold paperMoebius
  fun_prop

/-- Bridge between `paperMoebius` and `TauCeti.unitDiscStandardAutomorphismEquiv`:
`paperMoebius u b` on the open unit disc is the scalar coercion of
`TauCeti.unitDiscStandardAutomorphismEquiv (-u) b`. -/
theorem coe_unitDiscStandardAutomorphismEquiv_neg_eq_paperMoebius
    (u : Circle) (b z : Complex.UnitDisc) :
    (TauCeti.unitDiscStandardAutomorphismEquiv (-u) b z : ℂ) =
      paperMoebius (u : ℂ) (b : ℂ) (z : ℂ) := by
  rw [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply, Circle.coe_neg, paperMoebius_def]
  ring

/-- The involutive Möbius transformation `g_b` maps `0` to `b`. -/
@[simp]
theorem paperInvolutiveMoebius_zero (b : ℂ) :
    paperInvolutiveMoebius b 0 = b := by
  simp [paperInvolutiveMoebius_def]

/-- The involutive Möbius transformation `g_b` maps `b` to `0`. -/
@[simp]
theorem paperInvolutiveMoebius_self (b : ℂ) :
    paperInvolutiveMoebius b b = 0 := by
  simp [paperInvolutiveMoebius_def]

/-- The Möbius transformation `paperMoebius u b` maps `b` to `0`. -/
@[simp]
theorem paperMoebius_self (u b : ℂ) :
    paperMoebius u b b = 0 := by
  simp [paperMoebius_def]

/-- The transformation `g_b = paperInvolutiveMoebius b` is an involution on the closed unit disc
whenever `‖b‖ < 1`: `g_b (g_b z) = z`. -/
theorem paperInvolutiveMoebius_involutive {b z : ℂ} (hb : ‖b‖ < 1) (hz : ‖z‖ ≤ 1) :
    paperInvolutiveMoebius b (paperInvolutiveMoebius b z) = z := by
  have hden : 1 - starRingEnd ℂ b * z ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz hb
  have hnorm : 1 - starRingEnd ℂ b * b ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hb.le hb
  rw [paperInvolutiveMoebius_def, paperInvolutiveMoebius_def]
  have hden₂ : 1 - starRingEnd ℂ b * ((b - z) / (1 - starRingEnd ℂ b * z)) =
      (1 - starRingEnd ℂ b * b) / (1 - starRingEnd ℂ b * z) := by
    rw [mul_div_assoc', sub_div' hden]
    congr 1
    ring
  have hnum₂ : b - (b - z) / (1 - starRingEnd ℂ b * z) =
      z * (1 - starRingEnd ℂ b * b) / (1 - starRingEnd ℂ b * z) := by
    rw [sub_div' hden]
    congr 1
    ring
  rw [hden₂, hnum₂, div_div_div_cancel_right₀ hden, mul_div_cancel_right₀ z hnorm]

/-- The norm of `paperInvolutiveMoebius b z` equals the pseudo-hyperbolic expression
`TauCeti.pseudoHyperbolicExpr z b`. -/
theorem norm_paperInvolutiveMoebius (b z : ℂ) :
    ‖paperInvolutiveMoebius b z‖ = TauCeti.pseudoHyperbolicExpr z b := by
  rw [paperInvolutiveMoebius_def, TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm,
    norm_div, norm_sub_rev]

/-- `paperInvolutiveMoebius b` preserves the unit circle `‖z‖ = 1` whenever `‖b‖ < 1`. -/
theorem norm_paperInvolutiveMoebius_eq_one {b z : ℂ} (hb : ‖b‖ < 1) (hz : ‖z‖ = 1) :
    ‖paperInvolutiveMoebius b z‖ = 1 := by
  rw [paperInvolutiveMoebius_def, norm_div]
  have hden : 0 < ‖1 - starRingEnd ℂ b * z‖ :=
    TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hz.le hb
  rw [div_eq_one_iff_eq hden.ne']
  have hid := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub z b
  rw [hz, one_pow, sub_self, zero_mul, sub_eq_zero, norm_sub_rev z b] at hid
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hid).symm

/-- `paperMoebius u b` maps the unit circle `‖z‖ = 1` to the unit circle whenever `‖u‖ = 1`
and `‖b‖ < 1`. -/
theorem norm_paperMoebius_eq_one {u b z : ℂ} (hu : ‖u‖ = 1) (hb : ‖b‖ < 1) (hz : ‖z‖ = 1) :
    ‖paperMoebius u b z‖ = 1 := by
  rw [paperMoebius_eq_mul_paperInvolutiveMoebius, norm_mul, hu, one_mul,
    norm_paperInvolutiveMoebius_eq_one hb hz]

/-- `paperInvolutiveMoebius b` maps the open unit disc `‖z‖ < 1` into itself whenever `‖b‖ < 1`. -/
theorem norm_paperInvolutiveMoebius_lt_one {b z : ℂ} (hb : ‖b‖ < 1) (hz : ‖z‖ < 1) :
    ‖paperInvolutiveMoebius b z‖ < 1 := by
  rw [norm_paperInvolutiveMoebius]
  exact TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one hz hb

/-- `paperMoebius u b` maps the open unit disc `‖z‖ < 1` into itself whenever `‖u‖ = 1` and
`‖b‖ < 1`. -/
theorem norm_paperMoebius_lt_one {u b z : ℂ} (hu : ‖u‖ = 1) (hb : ‖b‖ < 1) (hz : ‖z‖ < 1) :
    ‖paperMoebius u b z‖ < 1 := by
  rw [paperMoebius_eq_mul_paperInvolutiveMoebius, norm_mul, hu, one_mul]
  exact norm_paperInvolutiveMoebius_lt_one hb hz

/-- The boundary Jacobian factor `(1 - ‖b‖²) / ‖1 - conj b * z‖²` of the Möbius transformation
`paperMoebius u b` along the unit circle. -/
noncomputable def circleMoebiusJacobian (b z : ℂ) : ℝ :=
  (1 - ‖b‖ ^ 2) / ‖1 - starRingEnd ℂ b * z‖ ^ 2

/-- Unfolding lemma for `circleMoebiusJacobian`. -/
theorem circleMoebiusJacobian_def (b z : ℂ) :
    circleMoebiusJacobian b z = (1 - ‖b‖ ^ 2) / ‖1 - starRingEnd ℂ b * z‖ ^ 2 := by
  rfl

/-- On the unit circle `‖z‖ = 1`, the Möbius Jacobian `circleMoebiusJacobian b z` equals `2π`
times the wrapped Cauchy density `wrappedCauchyDensity b z`. -/
theorem circleMoebiusJacobian_eq_two_pi_mul_wrappedCauchyDensity (b : ℂ) {z : ℂ}
    (hz : ‖z‖ = 1) :
    circleMoebiusJacobian b z = 2 * Real.pi * wrappedCauchyDensity b z := by
  rw [circleMoebiusJacobian_def, wrappedCauchyDensity_def]
  have hid := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub z b
  rw [hz, one_pow, sub_self, zero_mul, sub_eq_zero] at hid
  rw [hid]
  have hpi : 2 * Real.pi ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
  field_simp [hpi]

/-- Difference identity for `paperMoebius u b`: for points where the denominators do not vanish,
`‖paperMoebius u b z - paperMoebius u b a‖` factors through `1 - ‖b‖²` and `‖z - a‖`. -/
theorem norm_paperMoebius_sub_paperMoebius {u b z a : ℂ}
    (hu : ‖u‖ = 1) (hb : ‖b‖ < 1) (hz : ‖z‖ ≤ 1) (ha : ‖a‖ ≤ 1) :
    ‖paperMoebius u b z - paperMoebius u b a‖ =
      (1 - ‖b‖ ^ 2) * ‖z - a‖ /
        (‖1 - starRingEnd ℂ b * z‖ * ‖1 - starRingEnd ℂ b * a‖) := by
  have hdz : 1 - starRingEnd ℂ b * z ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz hb
  have hda : 1 - starRingEnd ℂ b * a ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one ha hb
  have hdiff : paperMoebius u b z - paperMoebius u b a =
      -u * (((z - b) / (1 - starRingEnd ℂ b * z)) -
        ((a - b) / (1 - starRingEnd ℂ b * a))) := by
    simp only [paperMoebius_def]
    ring
  rw [hdiff, TauCeti.unitDiscMoebiusFormula_sub_unitDiscMoebiusFormula b hdz hda,
    norm_mul, norm_neg, hu, one_mul, norm_div, norm_mul, norm_mul,
    TauCeti.norm_one_sub_conj_mul_self_of_norm_le_one hb.le]

/-- **Conformal covariance of the wrapped Cauchy density under Möbius transformations**:
for any disc automorphism `paperMoebius u b` (`‖u‖ = 1`, `‖b‖ < 1`), disc parameter `‖a‖ < 1`,
and circle point `‖z‖ = 1`, transforming both `a` and `z` by `paperMoebius u b` and multiplying
by the circle Jacobian `circleMoebiusJacobian b z` recovers `wrappedCauchyDensity a z`. -/
theorem wrappedCauchyDensity_paperMoebius_mul_jacobian {u b a z : ℂ}
    (hu : ‖u‖ = 1) (hb : ‖b‖ < 1) (ha : ‖a‖ < 1) (hz : ‖z‖ = 1) :
    wrappedCauchyDensity (paperMoebius u b a) (paperMoebius u b z) *
      circleMoebiusJacobian b z = wrappedCauchyDensity a z := by
  have hdz : 0 < ‖1 - starRingEnd ℂ b * z‖ :=
    TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hz.le hb
  have hda : 0 < ‖1 - starRingEnd ℂ b * a‖ :=
    TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one ha.le hb
  have hb_pos : 0 < 1 - ‖b‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hb
  have hza_ne : ‖z - a‖ ≠ 0 :=
    norm_ne_zero_iff.mpr
      (TauCeti.sub_ne_zero_and_one_sub_conj_mul_ne_zero_of_norm_lt_one_of_norm_eq_one ha hz).1
  have hnum : 1 - ‖paperMoebius u b a‖ ^ 2 =
      ((1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2)) / ‖1 - starRingEnd ℂ b * a‖ ^ 2 := by
    rw [paperMoebius_eq_mul_paperInvolutiveMoebius, norm_mul, hu, one_mul,
      paperInvolutiveMoebius_def, norm_div, div_pow, one_sub_div (pow_ne_zero 2 hda.ne'),
      norm_sub_rev b a, TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub a b]
  rw [wrappedCauchyDensity_def (paperMoebius u b a), wrappedCauchyDensity_def a,
    circleMoebiusJacobian_def, hnum,
    norm_paperMoebius_sub_paperMoebius hu hb hz.le ha.le]
  have hdz2 : ‖1 - starRingEnd ℂ b * z‖ ≠ 0 := hdz.ne'
  have hda2 : ‖1 - starRingEnd ℂ b * a‖ ≠ 0 := hda.ne'
  have hb2 : 1 - ‖b‖ ^ 2 ≠ 0 := hb_pos.ne'
  field_simp [hdz2, hda2, hb2, hza_ne]

/-- **Generation of wrapped Cauchy distributions from the uniform distribution**: every wrapped
Cauchy density `wrappedCauchyDensity b w` (`‖b‖ < 1`, `‖w‖ = 1`) is obtained by pulling back the
uniform circular density `wrappedCauchyDensity 0` along the involutive Möbius transformation
`paperInvolutiveMoebius b` with its circle Jacobian `circleMoebiusJacobian b w`. -/
theorem wrappedCauchyDensity_eq_uniform_mul_jacobian {b w : ℂ} (hb : ‖b‖ < 1) (hw : ‖w‖ = 1) :
    wrappedCauchyDensity b w =
      wrappedCauchyDensity 0 (paperInvolutiveMoebius b w) * circleMoebiusJacobian b w := by
  have hnorm : ‖paperInvolutiveMoebius b w‖ = 1 :=
    norm_paperInvolutiveMoebius_eq_one hb hw
  rw [wrappedCauchyDensity_zero hnorm,
    circleMoebiusJacobian_eq_two_pi_mul_wrappedCauchyDensity b hw]
  have hpi : 2 * Real.pi ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
  field_simp [hpi]

/-- Pulling back a wrapped Cauchy density with parameter `a` along the involutive Möbius map
`paperInvolutiveMoebius b` yields the wrapped Cauchy density with transformed parameter
`paperInvolutiveMoebius b a`. -/
theorem wrappedCauchyDensity_paperInvolutiveMoebius {b a w : ℂ}
    (hb : ‖b‖ < 1) (ha : ‖a‖ < 1) (hw : ‖w‖ = 1) :
    wrappedCauchyDensity (paperInvolutiveMoebius b a) w =
      wrappedCauchyDensity a (paperInvolutiveMoebius b w) * circleMoebiusJacobian b w := by
  have ha' : ‖paperInvolutiveMoebius b a‖ < 1 := norm_paperInvolutiveMoebius_lt_one hb ha
  have h := wrappedCauchyDensity_paperMoebius_mul_jacobian (u := 1) (b := b)
    (a := paperInvolutiveMoebius b a) (z := w) norm_one hb ha' hw
  simpa [paperInvolutiveMoebius_involutive hb ha.le] using h.symm

/-- For `‖b‖ < 1`, `paperMoebius u b` is complex-differentiable on the open unit disc and
continuous on the closed unit disc. -/
theorem diffContOnCl_paperMoebius (u : ℂ) {b : ℂ} (hb : ‖b‖ < 1) :
    DiffContOnCl ℂ (paperMoebius u b) (ball (0 : ℂ) 1) := by
  refine ⟨?_, ?_⟩
  · have h := TauCeti.differentiableOn_unitDiscStandardAutomorphismFormula_of_norm_lt_one
      (-u) hb
    refine h.congr fun z _ ↦ ?_
    rw [paperMoebius_def]
    ring
  · rw [closure_ball (0 : ℂ) one_ne_zero]
    refine ContinuousOn.congr ?_ fun z _ ↦ (paperMoebius_def u b z).symm
    refine continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).div
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) fun z hz ↦ ?_)
    exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_closedBall_zero_iff.mp hz) hb

private theorem ae_mem_sphere_map_paperMoebius {u b : ℂ} (hu : ‖u‖ = 1) (hb : ‖b‖ < 1)
    (a : Complex.UnitDisc) :
    ∀ᵐ w ∂(Measure.map (paperMoebius u b) (wrappedCauchyCircleMeasure a)),
      w ∈ sphere (0 : ℂ) 1 := by
  change sphere (0 : ℂ) 1 ∈ ae (Measure.map (paperMoebius u b) (wrappedCauchyCircleMeasure a))
  rw [mem_ae_iff,
    Measure.map_apply (measurable_paperMoebius u b) isClosed_sphere.measurableSet.compl]
  have hae_a : (wrappedCauchyCircleMeasure a) (sphere (0 : ℂ) 1)ᶜ = 0 :=
    mem_ae_iff.mp (ae_mem_sphere_wrappedCauchyCircleMeasure a)
  have hsub : paperMoebius u b ⁻¹' (sphere (0 : ℂ) 1)ᶜ ⊆ (sphere (0 : ℂ) 1)ᶜ := fun z hz hzs ↦
    hz (mem_sphere_zero_iff_norm.mpr
      (norm_paperMoebius_eq_one hu hb (mem_sphere_zero_iff_norm.mp hzs)))
  exact measure_mono_null hsub hae_a

private theorem integral_map_paperMoebius_wrappedCauchyCircleMeasure_aux {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {u b : ℂ} (hu : ‖u‖ = 1) (hb : ‖b‖ < 1) (a : Complex.UnitDisc)
    {f : ℂ → E} (hf : DiffContOnCl ℂ f (ball (0 : ℂ) 1)) :
    ∫ z, f z ∂(Measure.map (paperMoebius u b) (wrappedCauchyCircleMeasure a)) =
      f (paperMoebius u b (a : ℂ)) := by
  have hg_diff : DiffContOnCl ℂ (paperMoebius u b) (ball (0 : ℂ) 1) :=
    diffContOnCl_paperMoebius u hb
  have hg_maps : MapsTo (paperMoebius u b) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦
    mem_ball_zero_iff.mpr (norm_paperMoebius_lt_one hu hb (mem_ball_zero_iff.mp hz))
  have hf_sphere : ContinuousOn f (sphere (0 : ℂ) 1) :=
    hf.continuousOn.mono
      (by rw [closure_ball (0 : ℂ) one_ne_zero]; exact sphere_subset_closedBall)
  have hf_aestrong : AEStronglyMeasurable f
      (Measure.map (paperMoebius u b) (wrappedCauchyCircleMeasure a)) := by
    rw [← Measure.restrict_eq_self_of_ae_mem (ae_mem_sphere_map_paperMoebius hu hb a)]
    exact hf_sphere.aestronglyMeasurable isClosed_sphere.measurableSet
  rw [integral_map (measurable_paperMoebius u b).aemeasurable hf_aestrong,
    ← Function.comp_def f (paperMoebius u b),
    integral_wrappedCauchyCircleMeasure_of_diffContOnCl a (hf.comp hg_diff hg_maps),
    Function.comp_apply]

/-- **Measure pushforward integral invariance of the wrapped Cauchy family**: pushing
`wrappedCauchyCircleMeasure a` forward by the disc/circle Möbius transformation
`paperMoebius (u : ℂ) (b : ℂ)` yields the same integral as
`wrappedCauchyCircleMeasure (TauCeti.unitDiscStandardAutomorphismEquiv (-u) b a)` on every test
function `f` holomorphic on the open unit disc and continuous on the closed unit disc. -/
theorem integral_map_paperMoebius_wrappedCauchyCircleMeasure {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (u : Circle) (b a : Complex.UnitDisc) {f : ℂ → E}
    (hf : DiffContOnCl ℂ f (ball (0 : ℂ) 1)) :
    ∫ z, f z ∂(Measure.map (paperMoebius (u : ℂ) (b : ℂ)) (wrappedCauchyCircleMeasure a)) =
      ∫ z, f z ∂(wrappedCauchyCircleMeasure
        (TauCeti.unitDiscStandardAutomorphismEquiv (-u) b a)) := by
  refine (integral_map_paperMoebius_wrappedCauchyCircleMeasure_aux
    (Circle.norm_coe u) b.norm_lt_one a hf).trans ?_
  refine (congrArg f
    (coe_unitDiscStandardAutomorphismEquiv_neg_eq_paperMoebius u b a).symm).trans ?_
  exact (integral_wrappedCauchyCircleMeasure_of_diffContOnCl
    (TauCeti.unitDiscStandardAutomorphismEquiv (-u) b a) hf).symm

private theorem unitDiscStandardAutomorphismEquiv_neg_one_zero (a : Complex.UnitDisc) :
    TauCeti.unitDiscStandardAutomorphismEquiv (-1) a 0 = a := by
  ext
  simp

/-- **Transitivity of the Möbius group action on the wrapped Cauchy family**: for any two disc
parameters `a₁ a₂ : Complex.UnitDisc`, the composite `paperInvolutiveMoebius a₂ ∘
paperInvolutiveMoebius a₁` coincides on the closed unit disc with a standard disc/circle Möbius
automorphism `paperMoebius u b` (`u : Circle`, `b : Complex.UnitDisc`) that sends `a₁` to `a₂` and
transforms the wrapped Cauchy density with parameter `a₁` into the wrapped Cauchy density with
parameter `a₂`. -/
theorem exists_moebius_wrappedCauchyDensity_trans (a₁ a₂ : Complex.UnitDisc) :
    ∃ (u : Circle) (b : Complex.UnitDisc),
      TauCeti.unitDiscStandardAutomorphismEquiv (-u) b a₁ = a₂ ∧
      paperMoebius (u : ℂ) (b : ℂ) (a₁ : ℂ) = (a₂ : ℂ) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1,
        paperMoebius (u : ℂ) (b : ℂ) z =
          paperInvolutiveMoebius (a₂ : ℂ) (paperInvolutiveMoebius (a₁ : ℂ) z)) ∧
      (∀ z : ℂ, ‖z‖ = 1 →
        wrappedCauchyDensity (a₂ : ℂ) (paperMoebius (u : ℂ) (b : ℂ) z) *
          circleMoebiusJacobian (b : ℂ) z = wrappedCauchyDensity (a₁ : ℂ) z) := by
  obtain ⟨v, b, hvb⟩ :=
    TauCeti.exists_mul_eq_unitDiscStandardAutomorphismEquiv (-1) (-1) a₂ a₁
  have h1 : (TauCeti.unitDiscStandardAutomorphismEquiv (-1) a₂ *
      TauCeti.unitDiscStandardAutomorphismEquiv (-1) a₁) a₁ = a₂ := by
    rw [Equiv.Perm.mul_apply, TauCeti.unitDiscStandardAutomorphismEquiv_self,
      unitDiscStandardAutomorphismEquiv_neg_one_zero]
  have ha12 : paperMoebius ((-v : Circle) : ℂ) (b : ℂ) (a₁ : ℂ) = (a₂ : ℂ) := by
    rw [← coe_unitDiscStandardAutomorphismEquiv_neg_eq_paperMoebius, neg_neg, ← hvb, h1]
  refine ⟨-v, b, by simpa [neg_neg, hvb] using h1, ha12, ?_, ?_⟩
  · have heq_ball : EqOn (paperMoebius ((-v : Circle) : ℂ) (b : ℂ))
        (fun z ↦ paperInvolutiveMoebius (a₂ : ℂ) (paperInvolutiveMoebius (a₁ : ℂ) z))
        (ball (0 : ℂ) 1) := by
      intro z hz
      let z' : Complex.UnitDisc := Complex.UnitDisc.mk z (mem_ball_zero_iff.mp hz)
      have hz' : (z' : ℂ) = z := rfl
      have hcomp := congrArg (fun e : Equiv.Perm Complex.UnitDisc ↦ (e z' : ℂ)) hvb.symm
      simp only [Equiv.Perm.mul_apply] at hcomp
      have h0 : (TauCeti.unitDiscStandardAutomorphismEquiv v b z' : ℂ) =
          paperMoebius ((-v : Circle) : ℂ) (b : ℂ) z := by
        have h0' := coe_unitDiscStandardAutomorphismEquiv_neg_eq_paperMoebius (-v) b z'
        rw [neg_neg, hz'] at h0'
        exact h0'
      have h_a₁ : (TauCeti.unitDiscStandardAutomorphismEquiv (-1) a₁ z' : ℂ) =
          paperInvolutiveMoebius (a₁ : ℂ) z := by
        rw [← hz',
          coe_unitDiscStandardAutomorphismEquiv_neg_eq_paperMoebius 1 a₁ z',
          Circle.coe_one, paperMoebius_one]
      have h_a₂ : (TauCeti.unitDiscStandardAutomorphismEquiv (-1) a₂
          (TauCeti.unitDiscStandardAutomorphismEquiv (-1) a₁ z') : ℂ) =
          paperInvolutiveMoebius (a₂ : ℂ) (paperInvolutiveMoebius (a₁ : ℂ) z) := by
        rw [coe_unitDiscStandardAutomorphismEquiv_neg_eq_paperMoebius 1 a₂,
          Circle.coe_one, paperMoebius_one, h_a₁]
      exact h0.symm.trans (hcomp.trans h_a₂)
    have hcont₁ : ContinuousOn (paperMoebius ((-v : Circle) : ℂ) (b : ℂ))
        (closedBall (0 : ℂ) 1) := by
      have h := (diffContOnCl_paperMoebius ((-v : Circle) : ℂ) b.norm_lt_one).continuousOn
      rwa [closure_ball (0 : ℂ) one_ne_zero] at h
    have hcont_a₁ : ContinuousOn (paperInvolutiveMoebius (a₁ : ℂ)) (closedBall (0 : ℂ) 1) := by
      have h := (diffContOnCl_paperMoebius 1 a₁.norm_lt_one).continuousOn
      rw [closure_ball (0 : ℂ) one_ne_zero] at h
      exact h.congr fun z _ ↦ (paperMoebius_one (a₁ : ℂ) z).symm
    have hcont_a₂ : ContinuousOn (paperInvolutiveMoebius (a₂ : ℂ)) (closedBall (0 : ℂ) 1) := by
      have h := (diffContOnCl_paperMoebius 1 a₂.norm_lt_one).continuousOn
      rw [closure_ball (0 : ℂ) one_ne_zero] at h
      exact h.congr fun z _ ↦ (paperMoebius_one (a₂ : ℂ) z).symm
    have hmaps_a₁ : MapsTo (paperInvolutiveMoebius (a₁ : ℂ))
        (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) := by
      intro z hz
      rw [mem_closedBall_zero_iff] at hz ⊢
      rcases lt_or_eq_of_le hz with hlt | heq
      · exact (norm_paperInvolutiveMoebius_lt_one a₁.norm_lt_one hlt).le
      · exact (norm_paperInvolutiveMoebius_eq_one a₁.norm_lt_one heq).le
    have hcont₂ : ContinuousOn
        (fun z ↦ paperInvolutiveMoebius (a₂ : ℂ) (paperInvolutiveMoebius (a₁ : ℂ) z))
        (closedBall (0 : ℂ) 1) :=
      hcont_a₂.comp hcont_a₁ hmaps_a₁
    exact heq_ball.of_subset_closure hcont₁ hcont₂ ball_subset_closedBall
      (closure_ball (0 : ℂ) one_ne_zero).symm.subset
  · intro z hz
    rw [← ha12]
    exact wrappedCauchyDensity_paperMoebius_mul_jacobian
      (Circle.norm_coe (-v)) b.norm_lt_one a₁.norm_lt_one hz

/-! ### Exact Borel Measure Invariance, Generation from Uniform, and Transitivity -/

private theorem fourier_apply_of_nat (n : ℕ) (θ : AddCircle (2 * Real.pi)) :
    fourier (n : ℤ) θ = (AddCircle.toCircle θ : ℂ) ^ n := by
  rw [fourier_apply, natCast_zsmul, AddCircle.toCircle_nsmul, Circle.coe_pow]

private theorem fourier_apply_negSucc (n : ℕ) (θ : AddCircle (2 * Real.pi)) :
    fourier (Int.negSucc n) θ = starRingEnd ℂ ((AddCircle.toCircle θ : ℂ) ^ (n + 1)) := by
  rw [fourier_apply, Int.negSucc_eq, ← Nat.cast_succ, neg_zsmul, AddCircle.toCircle_neg,
    natCast_zsmul, AddCircle.toCircle_nsmul, Circle.coe_inv_eq_conj, Circle.coe_pow]

private theorem measure_eq_of_ae_mem_sphere_of_forall_integral_pow_eq
    {μ₁ μ₂ : Measure ℂ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : ∀ᵐ z ∂μ₁, z ∈ sphere (0 : ℂ) 1)
    (h₂ : ∀ᵐ z ∂μ₂, z ∈ sphere (0 : ℂ) 1)
    (hmom : ∀ n : ℕ, ∫ z, z ^ n ∂μ₁ = ∫ z, z ^ n ∂μ₂) :
    μ₁ = μ₂ := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let argCircle : ℂ → AddCircle (2 * Real.pi) := fun z ↦ (Complex.arg z : AddCircle (2 * Real.pi))
  let toCircleC : AddCircle (2 * Real.pi) → ℂ := fun θ ↦ (AddCircle.toCircle θ : ℂ)
  have harg : Measurable argCircle :=
    (QuotientAddGroup.continuous_mk.measurable).comp Complex.measurable_arg
  have htoCircle : Continuous toCircleC :=
    continuous_subtype_val.comp (AddCircle.continuous_toCircle (T := 2 * Real.pi))
  have : IsProbabilityMeasure (μ₁.map argCircle) :=
    (Measure.isProbabilityMeasure_map_iff harg.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (μ₂.map argCircle) :=
    (Measure.isProbabilityMeasure_map_iff harg.aemeasurable).mpr inferInstance
  have hfourier : ∀ n : ℤ,
      ∫ θ, fourier n θ ∂(μ₁.map argCircle) = ∫ θ, fourier n θ ∂(μ₂.map argCircle) := by
    intro n
    rw [integral_map harg.aemeasurable (fourier n).continuous.aestronglyMeasurable,
      integral_map harg.aemeasurable (fourier n).continuous.aestronglyMeasurable]
    cases n with
    | ofNat k =>
      have heq₁ : (fun z ↦ fourier (Int.ofNat k) (argCircle z)) =ᵐ[μ₁] fun z ↦ z ^ k := by
        filter_upwards [h₁] with z hz
        rw [Int.ofNat_eq_natCast, fourier_apply_of_nat, AddCircle.toCircle_arg_of_mem_sphere hz]
      have heq₂ : (fun z ↦ fourier (Int.ofNat k) (argCircle z)) =ᵐ[μ₂] fun z ↦ z ^ k := by
        filter_upwards [h₂] with z hz
        rw [Int.ofNat_eq_natCast, fourier_apply_of_nat, AddCircle.toCircle_arg_of_mem_sphere hz]
      rw [integral_congr_ae heq₁, integral_congr_ae heq₂, hmom k]
    | negSucc k =>
      have heq₁ :
          (fun z ↦ fourier (Int.negSucc k) (argCircle z)) =ᵐ[μ₁]
            fun z ↦ starRingEnd ℂ (z ^ (k + 1)) := by
        filter_upwards [h₁] with z hz
        rw [fourier_apply_negSucc, AddCircle.toCircle_arg_of_mem_sphere hz]
      have heq₂ :
          (fun z ↦ fourier (Int.negSucc k) (argCircle z)) =ᵐ[μ₂]
            fun z ↦ starRingEnd ℂ (z ^ (k + 1)) := by
        filter_upwards [h₂] with z hz
        rw [fourier_apply_negSucc, AddCircle.toCircle_arg_of_mem_sphere hz]
      rw [integral_congr_ae heq₁, integral_congr_ae heq₂, integral_conj, integral_conj,
        hmom (k + 1)]
  have hmap_arg : μ₁.map argCircle = μ₂.map argCircle := by
    have hprob := ProbabilityMeasure.ext_of_forall_integral_fourier_eq
      (μ := (μ₁.map argCircle).toProbabilityMeasure)
      (ν := (μ₂.map argCircle).toProbabilityMeasure) hfourier
    simpa using congrArg ProbabilityMeasure.toMeasure hprob
  have hmap_comp : μ₁.map (toCircleC ∘ argCircle) = μ₂.map (toCircleC ∘ argCircle) := by
    rw [← Measure.map_map htoCircle.measurable harg, ← Measure.map_map htoCircle.measurable harg,
      hmap_arg]
  have hid₁ : (toCircleC ∘ argCircle) =ᵐ[μ₁] id := by
    filter_upwards [h₁] with z hz
    exact AddCircle.toCircle_arg_of_mem_sphere hz
  have hid₂ : (toCircleC ∘ argCircle) =ᵐ[μ₂] id := by
    filter_upwards [h₂] with z hz
    exact AddCircle.toCircle_arg_of_mem_sphere hz
  rw [Measure.map_congr hid₁, Measure.map_id] at hmap_comp
  rw [Measure.map_congr hid₂, Measure.map_id] at hmap_comp
  exact hmap_comp

/-- **Exact Borel measure pushforward invariance of the wrapped Cauchy family**: pushing
`wrappedCauchyCircleMeasure a` forward by the disc/circle Möbius automorphism
`paperMoebius (u : ℂ) (b : ℂ)` yields the exact Borel probability measure
`wrappedCauchyCircleMeasure (TauCeti.unitDiscStandardAutomorphismEquiv (-u) b a)`. -/
theorem map_paperMoebius_wrappedCauchyCircleMeasure (u : Circle) (b a : Complex.UnitDisc) :
    Measure.map (paperMoebius (u : ℂ) (b : ℂ)) (wrappedCauchyCircleMeasure a) =
      wrappedCauchyCircleMeasure (TauCeti.unitDiscStandardAutomorphismEquiv (-u) b a) := by
  have : IsProbabilityMeasure
      (Measure.map (paperMoebius (u : ℂ) (b : ℂ)) (wrappedCauchyCircleMeasure a)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_paperMoebius _ _).aemeasurable).mpr
      inferInstance
  refine measure_eq_of_ae_mem_sphere_of_forall_integral_pow_eq
    (ae_mem_sphere_map_paperMoebius (Circle.norm_coe u) b.norm_lt_one a)
    (ae_mem_sphere_wrappedCauchyCircleMeasure _) fun n ↦ ?_
  exact integral_map_paperMoebius_wrappedCauchyCircleMeasure u b a
    (differentiable_id.pow n).diffContOnCl

/-- **Generation of every wrapped Cauchy probability measure from the uniform circular measure**:
pushing `wrappedCauchyCircleMeasure 0` forward by the involutive Möbius transformation
`paperInvolutiveMoebius (a : ℂ)` yields `wrappedCauchyCircleMeasure a`. -/
theorem map_paperInvolutiveMoebius_wrappedCauchyCircleMeasure_zero (a : Complex.UnitDisc) :
    Measure.map (paperInvolutiveMoebius (a : ℂ)) (wrappedCauchyCircleMeasure 0) =
      wrappedCauchyCircleMeasure a := by
  have hfun : paperInvolutiveMoebius (a : ℂ) = paperMoebius ((1 : Circle) : ℂ) (a : ℂ) := by
    funext z
    simp [paperMoebius_one]
  rw [hfun, map_paperMoebius_wrappedCauchyCircleMeasure,
    unitDiscStandardAutomorphismEquiv_neg_one_zero]

/-- **Transitivity of the Möbius group action on wrapped Cauchy Borel measures**: for any two
parameters `a₁ a₂ : Complex.UnitDisc`, there exists a disc/circle Möbius automorphism
`paperMoebius (u : ℂ) (b : ℂ)` sending `a₁` to `a₂` whose pushforward maps
`wrappedCauchyCircleMeasure a₁` to `wrappedCauchyCircleMeasure a₂`. -/
theorem exists_moebius_map_wrappedCauchyCircleMeasure_eq (a₁ a₂ : Complex.UnitDisc) :
    ∃ (u : Circle) (b : Complex.UnitDisc),
      TauCeti.unitDiscStandardAutomorphismEquiv (-u) b a₁ = a₂ ∧
      Measure.map (paperMoebius (u : ℂ) (b : ℂ)) (wrappedCauchyCircleMeasure a₁) =
        wrappedCauchyCircleMeasure a₂ := by
  obtain ⟨u, b, h_aut, _, _, _⟩ := exists_moebius_wrappedCauchyDensity_trans a₁ a₂
  exact ⟨u, b, h_aut, by rw [map_paperMoebius_wrappedCauchyCircleMeasure, h_aut]⟩

/-! ### Weak Convergence to the Dirac Delta on the Boundary Circle -/

/-- **Weak convergence of wrapped Cauchy measures to the Dirac delta**: as `a : Complex.UnitDisc`
approaches a boundary point `circleMap 0 1 Φ` on the unit circle, integration of any function
`f : ℂ → ℝ` continuous on `sphere (0 : ℂ) 1` against `wrappedCauchyCircleMeasure a` converges to
`f (circleMap 0 1 Φ)`. -/
theorem tendsto_integral_wrappedCauchyCircleMeasure_dirac (Φ : ℝ) {f : ℂ → ℝ}
    (hf : ContinuousOn f (sphere (0 : ℂ) 1)) :
    Tendsto (fun a : Complex.UnitDisc ↦ ∫ z, f z ∂(wrappedCauchyCircleMeasure a))
      (comap Subtype.val (𝓝 (circleMap 0 1 Φ))) (𝓝 (f (circleMap 0 1 Φ))) := by
  set ζ₀ : ℂ := circleMap 0 1 Φ
  have hζ₀ : ζ₀ ∈ sphere (0 : ℂ) 1 := by simp [ζ₀]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hcont_δ⟩ := Metric.continuousOn_iff.mp hf ζ₀ hζ₀ (ε / 2) (half_pos hε)
  have hbdd_f : BddAbove ((fun z ↦ |f z - f ζ₀|) '' sphere (0 : ℂ) 1) := by
    have hcont_abs : ContinuousOn (fun z ↦ |f z - f ζ₀|) (sphere (0 : ℂ) 1) :=
      (hf.sub continuousOn_const).abs
    exact (isCompact_sphere (0 : ℂ) 1).image_of_continuousOn hcont_abs |>.bddAbove
  obtain ⟨M₀, hM₀⟩ := hbdd_f
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hM_bound : ∀ z ∈ sphere (0 : ℂ) 1, |f z - f ζ₀| ≤ M := fun z hz ↦
    (hM₀ ⟨z, hz, rfl⟩).trans (le_max_left M₀ 1)
  have hδ2_pos : 0 < (δ / 2) ^ 2 := sq_pos_of_pos (half_pos hδ)
  have hU₁ : {z : ℂ | ‖z - ζ₀‖ < δ / 2} ∈ 𝓝 ζ₀ := by
    simpa [Metric.ball, dist_eq_norm] using Metric.ball_mem_nhds ζ₀ (half_pos hδ)
  have hU₂ : {z : ℂ | M * ((1 - ‖z‖ ^ 2) / (δ / 2) ^ 2) < ε / 2} ∈ 𝓝 ζ₀ := by
    have hcont_err : Continuous (fun z : ℂ ↦ M * ((1 - ‖z‖ ^ 2) / (δ / 2) ^ 2)) := by
      fun_prop
    have hval : M * ((1 - ‖ζ₀‖ ^ 2) / (δ / 2) ^ 2) = 0 := by
      simp [ζ₀, norm_circleMap_zero]
    have ht : Tendsto (fun z : ℂ ↦ M * ((1 - ‖z‖ ^ 2) / (δ / 2) ^ 2)) (𝓝 ζ₀) (𝓝 0) := by
      simpa [hval] using hcont_err.tendsto ζ₀
    exact ht.eventually (Iio_mem_nhds (half_pos hε))
  refine Filter.mem_comap.mpr ⟨_, Filter.inter_mem hU₁ hU₂, ?_⟩
  intro a ha
  rcases ha with ⟨ha_dist, ha_err⟩
  change ‖(a : ℂ) - ζ₀‖ < δ / 2 at ha_dist
  change M * ((1 - ‖(a : ℂ)‖ ^ 2) / (δ / 2) ^ 2) < ε / 2 at ha_err
  change dist (∫ z, f z ∂(wrappedCauchyCircleMeasure a)) (f ζ₀) < ε
  rw [Real.dist_eq, integral_wrappedCauchyCircleMeasure a hf]
  have hf_cont_φ : Continuous fun φ : ℝ ↦ f (circleMap 0 1 φ) :=
    hf.comp_continuous (continuous_circleMap 0 1) fun φ ↦ by simp
  have hw_cont : Continuous fun φ : ℝ ↦ wrappedCauchyDensity (a : ℂ) (circleMap 0 1 φ) :=
    continuous_wrappedCauchyDensity_circleMap a.norm_lt_one
  have hsub_eq :
      (∫ φ in (0 : ℝ)..2 * Real.pi,
          wrappedCauchyDensity (a : ℂ) (circleMap 0 1 φ) * f (circleMap 0 1 φ)) - f ζ₀ =
        ∫ φ in (0 : ℝ)..2 * Real.pi,
          wrappedCauchyDensity (a : ℂ) (circleMap 0 1 φ) * (f (circleMap 0 1 φ) - f ζ₀) := by
    have h1 :
        f ζ₀ = ∫ φ in (0 : ℝ)..2 * Real.pi,
          wrappedCauchyDensity (a : ℂ) (circleMap 0 1 φ) * f ζ₀ := by
      rw [intervalIntegral.integral_mul_const,
        integral_wrappedCauchyDensity_eq_one a.norm_lt_one, one_mul]
    conv_lhs => rw [h1]
    have hint₁ : IntervalIntegrable
        (fun φ ↦ wrappedCauchyDensity (a : ℂ) (circleMap 0 1 φ) * f (circleMap 0 1 φ))
        volume 0 (2 * Real.pi) :=
      (hw_cont.mul hf_cont_φ).intervalIntegrable 0 (2 * Real.pi)
    have hint₂ : IntervalIntegrable
        (fun φ ↦ wrappedCauchyDensity (a : ℂ) (circleMap 0 1 φ) * f ζ₀)
        volume 0 (2 * Real.pi) :=
      (hw_cont.mul continuous_const).intervalIntegrable 0 (2 * Real.pi)
    rw [← intervalIntegral.integral_sub hint₁ hint₂]
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    ring
  have hsmul_eq :
      (∫ φ in (0 : ℝ)..2 * Real.pi,
          wrappedCauchyDensity (a : ℂ) (circleMap 0 1 φ) • f (circleMap 0 1 φ)) =
        ∫ φ in (0 : ℝ)..2 * Real.pi,
          wrappedCauchyDensity (a : ℂ) (circleMap 0 1 φ) * f (circleMap 0 1 φ) := rfl
  rw [hsmul_eq, hsub_eq]
  let c : ℝ := M * ((1 / (2 * Real.pi)) * ((1 - ‖(a : ℂ)‖ ^ 2) / (δ / 2) ^ 2))
  have hc_nn : 0 ≤ c := by
    have h1 : 0 ≤ 1 - ‖(a : ℂ)‖ ^ 2 :=
      sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) a.norm_lt_one.le)
    positivity
  have hdom : ∀ φ : ℝ,
      |wrappedCauchyDensity (a : ℂ) (circleMap 0 1 φ) * (f (circleMap 0 1 φ) - f ζ₀)| ≤
        (ε / 2) * wrappedCauchyDensity (a : ℂ) (circleMap 0 1 φ) + c := by
    intro φ
    set z : ℂ := circleMap 0 1 φ
    have hz : z ∈ sphere (0 : ℂ) 1 := by simp [z]
    have hw_nn : 0 ≤ wrappedCauchyDensity (a : ℂ) z :=
      wrappedCauchyDensity_nonneg a.norm_lt_one.le z
    rw [abs_mul, abs_of_nonneg hw_nn]
    by_cases hnear : ‖z - ζ₀‖ < δ
    · have hf_near : |f z - f ζ₀| < ε / 2 := by
        simpa [Real.dist_eq, dist_eq_norm] using hcont_δ z hz (by simpa [dist_eq_norm] using hnear)
      have h1 : wrappedCauchyDensity (a : ℂ) z * |f z - f ζ₀| ≤
          (ε / 2) * wrappedCauchyDensity (a : ℂ) z := by
        nlinarith
      linarith
    · push Not at hnear
      have hza_ge : δ / 2 ≤ ‖z - (a : ℂ)‖ := by
        have htri : ‖z - ζ₀‖ ≤ ‖z - (a : ℂ)‖ + ‖(a : ℂ) - ζ₀‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (z - (a : ℂ)) ((a : ℂ) - ζ₀)
        linarith
      have hza_sq : (δ / 2) ^ 2 ≤ ‖z - (a : ℂ)‖ ^ 2 :=
        sq_le_sq' (by linarith [half_pos hδ]) hza_ge
      have h1 : 0 ≤ 1 - ‖(a : ℂ)‖ ^ 2 :=
        sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) a.norm_lt_one.le)
      have hw_le : wrappedCauchyDensity (a : ℂ) z ≤
          (1 / (2 * Real.pi)) * ((1 - ‖(a : ℂ)‖ ^ 2) / (δ / 2) ^ 2) := by
        rw [wrappedCauchyDensity_def]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left h1 hδ2_pos hza_sq) (by positivity)
      have hprod : wrappedCauchyDensity (a : ℂ) z * |f z - f ζ₀| ≤ c := by
        calc wrappedCauchyDensity (a : ℂ) z * |f z - f ζ₀|
            ≤ wrappedCauchyDensity (a : ℂ) z * M :=
              mul_le_mul_of_nonneg_left (hM_bound z hz) hw_nn
          _ = M * wrappedCauchyDensity (a : ℂ) z := mul_comm _ _
          _ ≤ c := mul_le_mul_of_nonneg_left hw_le hM_pos.le
      have hfirst_nn : 0 ≤ (ε / 2) * wrappedCauchyDensity (a : ℂ) z := by positivity
      linarith
  have habs_le :
      |∫ φ in (0 : ℝ)..2 * Real.pi,
          wrappedCauchyDensity (a : ℂ) (circleMap 0 1 φ) * (f (circleMap 0 1 φ) - f ζ₀)| ≤
        ∫ φ in (0 : ℝ)..2 * Real.pi,
          ((ε / 2) * wrappedCauchyDensity (a : ℂ) (circleMap 0 1 φ) + c) := by
    calc |∫ φ in (0 : ℝ)..2 * Real.pi,
            wrappedCauchyDensity (a : ℂ) (circleMap 0 1 φ) * (f (circleMap 0 1 φ) - f ζ₀)|
        ≤ ∫ φ in (0 : ℝ)..2 * Real.pi,
            |wrappedCauchyDensity (a : ℂ) (circleMap 0 1 φ) * (f (circleMap 0 1 φ) - f ζ₀)| :=
          intervalIntegral.abs_integral_le_integral_abs Real.two_pi_pos.le
      _ ≤ ∫ φ in (0 : ℝ)..2 * Real.pi,
            ((ε / 2) * wrappedCauchyDensity (a : ℂ) (circleMap 0 1 φ) + c) := by
          refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
            ((hw_cont.mul (hf_cont_φ.sub continuous_const)).abs.intervalIntegrable 0 (2 * Real.pi))
            (((continuous_const.mul hw_cont).add continuous_const).intervalIntegrable 0
              (2 * Real.pi))
            fun φ _ ↦ hdom φ
  have hrhs_eval :
      ∫ φ in (0 : ℝ)..2 * Real.pi,
          ((ε / 2) * wrappedCauchyDensity (a : ℂ) (circleMap 0 1 φ) + c) =
        ε / 2 + M * ((1 - ‖(a : ℂ)‖ ^ 2) / (δ / 2) ^ 2) := by
    have hint₃ : IntervalIntegrable
        (fun φ ↦ (ε / 2) * wrappedCauchyDensity (a : ℂ) (circleMap 0 1 φ))
        volume 0 (2 * Real.pi) :=
      (continuous_const.mul hw_cont).intervalIntegrable 0 (2 * Real.pi)
    rw [intervalIntegral.integral_add hint₃ (continuous_const.intervalIntegrable 0 (2 * Real.pi)),
      intervalIntegral.integral_const_mul, integral_wrappedCauchyDensity_eq_one a.norm_lt_one,
      mul_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
    dsimp [c]
    field_simp [hpi]
  linarith

/-- **Radial weak convergence of the wrapped Cauchy density to the Dirac delta**: as `r → 1⁻`,
integrating a continuous function `f : ℂ → ℝ` on the unit circle against
`wrappedCauchyDensity (circleMap 0 r Φ)` converges to `f (circleMap 0 1 Φ)`. -/
theorem tendsto_integral_wrappedCauchyDensity_dirac (Φ : ℝ) {f : ℂ → ℝ}
    (hf : ContinuousOn f (sphere (0 : ℂ) 1)) :
    Tendsto (fun r : ℝ ↦ ∫ φ in (0 : ℝ)..2 * Real.pi,
        wrappedCauchyDensity (circleMap 0 r Φ) (circleMap 0 1 φ) * f (circleMap 0 1 φ))
      (𝓝[<] 1) (𝓝 (f (circleMap 0 1 Φ))) := by
  classical
  let toDisc : ℝ → Complex.UnitDisc := fun r ↦
    if hr : ‖circleMap 0 r Φ‖ < 1 then Complex.UnitDisc.mk (circleMap 0 r Φ) hr else 0
  have htoDisc_coe : (fun r : ℝ ↦ (toDisc r : ℂ)) =ᶠ[𝓝[<] 1] fun r ↦ circleMap 0 r Φ := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hlt : ‖circleMap 0 r Φ‖ < 1 := by
      simpa [norm_circleMap_zero, abs_of_pos hr.1] using hr.2
    simp only [toDisc, hlt, ↓reduceDIte, Complex.UnitDisc.coe_mk]
  have htoDisc_tendsto :
      Tendsto toDisc (𝓝[<] 1) (comap Subtype.val (𝓝 (circleMap 0 1 Φ))) := by
    refine tendsto_comap_iff.mpr ?_
    have hcont_c : Continuous fun r : ℝ ↦ circleMap 0 r Φ := by
      simp only [circleMap_zero]
      fun_prop
    exact (tendsto_nhdsWithin_of_tendsto_nhds (hcont_c.tendsto 1)).congr' htoDisc_coe.symm
  have hcomp := (tendsto_integral_wrappedCauchyCircleMeasure_dirac Φ hf).comp htoDisc_tendsto
  refine hcomp.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  have hlt : ‖circleMap 0 r Φ‖ < 1 := by
    simpa [norm_circleMap_zero, abs_of_pos hr.1] using hr.2
  rw [Function.comp_apply, integral_wrappedCauchyCircleMeasure (toDisc r) hf]
  simp only [smul_eq_mul, toDisc, hlt, ↓reduceDIte, Complex.UnitDisc.coe_mk]

/-! ### Canonical Bridge to `TauCeti.Probability.wrappedCauchyMeasure` -/

/-- **Canonical identification with `TauCeti.Probability.wrappedCauchyMeasure`**: pushing the
`AddCircle (2π)` wrapped Cauchy law `TauCeti.Probability.wrappedCauchyMeasure Φ γ` (`γ > 0`)
forward to the unit circle in `ℂ` via `AddCircle.toCircle` recovers
`wrappedCauchyCircleMeasure` with radial parameter `r = exp (-γ)` and modal angle `Φ`. -/
theorem map_toCircle_tauCeti_wrappedCauchyMeasure (Φ : ℝ) {γ : NNReal} (hγ : 0 < γ) :
    (TauCeti.Probability.wrappedCauchyMeasure (Φ : AddCircle (2 * Real.pi)) γ).map
        (fun θ ↦ (AddCircle.toCircle θ : ℂ)) =
      wrappedCauchyCircleMeasure
        (Complex.UnitDisc.mk (circleMap 0 (Real.exp (-(γ : ℝ))) Φ) (by
          rw [norm_circleMap_zero, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ))) := by
  let a : Complex.UnitDisc :=
    Complex.UnitDisc.mk (circleMap 0 (Real.exp (-(γ : ℝ))) Φ) (by
      rw [norm_circleMap_zero, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ))
  let toCircleC : AddCircle (2 * Real.pi) → ℂ := fun θ ↦ (AddCircle.toCircle θ : ℂ)
  have htoCircle : Continuous toCircleC :=
    continuous_subtype_val.comp (AddCircle.continuous_toCircle (T := 2 * Real.pi))
  have : IsProbabilityMeasure
      ((TauCeti.Probability.wrappedCauchyMeasure (Φ : AddCircle (2 * Real.pi)) γ).map toCircleC) :=
    (Measure.isProbabilityMeasure_map_iff htoCircle.measurable.aemeasurable).mpr inferInstance
  have hae₁ :
      ∀ᵐ z ∂((TauCeti.Probability.wrappedCauchyMeasure (Φ : AddCircle (2 * Real.pi)) γ).map
        toCircleC), z ∈ sphere (0 : ℂ) 1 := by
    change sphere (0 : ℂ) 1 ∈ ae _
    rw [mem_ae_iff, Measure.map_apply htoCircle.measurable isClosed_sphere.measurableSet.compl]
    have hemp : toCircleC ⁻¹' (sphere (0 : ℂ) 1)ᶜ = ∅ := by
      ext θ
      simp [toCircleC]
    rw [hemp, measure_empty]
  refine measure_eq_of_ae_mem_sphere_of_forall_integral_pow_eq hae₁
    (ae_mem_sphere_wrappedCauchyCircleMeasure a) fun n ↦ ?_
  rw [integral_map htoCircle.measurable.aemeasurable (continuous_pow n).aestronglyMeasurable,
    integral_wrappedCauchyCircleMeasure_of_diffContOnCl a (differentiable_id.pow n).diffContOnCl]
  have hfn : (fun θ : AddCircle (2 * Real.pi) ↦ toCircleC θ ^ n) =
      fun θ ↦ fourier (n : ℤ) θ := by
    funext θ
    exact (fourier_apply_of_nat n θ).symm
  rw [hfn, TauCeti.Probability.integral_fourier_wrappedCauchyMeasure]
  have hfour_Φ : fourier (n : ℤ) (Φ : AddCircle (2 * Real.pi)) = (circleMap 0 1 Φ) ^ n := by
    rw [fourier_apply_of_nat, AddCircle.toCircle_apply_mk,
      div_self Real.two_pi_pos.ne', one_mul, Circle.coe_exp]
    simp [circleMap_zero]
  have hexp_n :
      (Real.exp (-((γ : ℝ) * |((n : ℤ) : ℝ)|)) : ℂ) = (Real.exp (-(γ : ℝ)) : ℂ) ^ n := by
    have hnat : |((n : ℤ) : ℝ)| = (n : ℝ) := by
      simp only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    rw [hnat, ← Complex.ofReal_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  rw [hfour_Φ, hexp_n]
  change (circleMap 0 1 Φ) ^ n * (Real.exp (-(γ : ℝ)) : ℂ) ^ n =
    (circleMap 0 (Real.exp (-(γ : ℝ))) Φ) ^ n
  rw [← mul_pow, mul_comm, circleMap_zero, circleMap_zero, Complex.ofReal_one, one_mul]

end Papers.arxiv_2407_16733
