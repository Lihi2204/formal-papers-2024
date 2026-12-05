module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristram de Piro, "Functions Analytic at
   Infinity and Normality", arXiv:2403.09584 (v1), https://arxiv.org/abs/2403.09584. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# One-Dimensional Oscillatory Integrals, Tail Bounds, and Iterated Limits

Reusable 1D oscillatory kernel API, integration by parts, tail integral decay bounds, and the
Moore–Osgood iterated limit theorem supporting Lemmas `normal`, `quasinormal`, `normal1`,
`quasinormal1`, `normal4`, `normal4quasi`, `normal5`, and `normal5quasi` of Tristram de Piro,
*Functions Analytic at Infinity and Normality* (`arXiv:2403.09584v1`).

## Main declarations

* `Papers.«arxiv-2403.09584».oscKernel`: complex oscillatory kernel $x \mapsto e^{-i k x}$.
* `Papers.«arxiv-2403.09584».integral_oscKernel_ibp`,
  `Papers.«arxiv-2403.09584».tendsto_integral_oscKernel_ibp`: finite and improper integration by
  parts against $e^{-i k x}$.
* `Papers.«arxiv-2403.09584».integral_inv_sq_add_sq_le`,
  `Papers.«arxiv-2403.09584».integral_Ioi_inv_sq_le`: tail decay bounds for $(x^2 + c^2)^{-1}$
  and $x^{-2}$.
* `Papers.«arxiv-2403.09584».tendsto_prod_of_tendsto_uniformly`: Moore–Osgood theorem for uniform
  and iterated limits.
-/

open Filter MeasureTheory Set Topology

public section

namespace Papers.arxiv_2403_09584

/-! ### 1. Complex Oscillatory Kernel and Integration by Parts -/

/-- The complex oscillatory Fourier kernel $x \mapsto e^{-i k x}$. -/
@[expose] noncomputable def oscKernel (k x : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))

/-- Explicit defining formula for `oscKernel`. -/
theorem oscKernel_apply (k x : ℝ) :
    oscKernel k x = Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) :=
  rfl

/-- At frequency $k = 0$, the oscillatory kernel is identically $1$. -/
@[simp]
theorem oscKernel_zero_left (x : ℝ) : oscKernel 0 x = 1 := by
  simp [oscKernel]

/-- At position $x = 0$, the oscillatory kernel equals $1$. -/
@[simp]
theorem oscKernel_zero_right (k : ℝ) : oscKernel k 0 = 1 := by
  simp [oscKernel]

/-- Express `oscKernel k x` in standard Mathlib `Real.exp_ofReal_mul_I` form. -/
theorem oscKernel_eq_exp_ofReal_mul_I (k x : ℝ) :
    oscKernel k x = Complex.exp ((-(k * x) : ℝ) * Complex.I) := by
  rw [oscKernel]
  congr 1
  push_cast
  ring

/-- The oscillatory kernel has unit modulus everywhere. -/
@[simp]
theorem norm_oscKernel (k x : ℝ) : ‖oscKernel k x‖ = 1 := by
  rw [oscKernel_eq_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]

/-- Real part of `oscKernel k x` is $\cos(k x)$. -/
@[simp]
theorem oscKernel_re (k x : ℝ) : (oscKernel k x).re = Real.cos (k * x) := by
  rw [oscKernel_eq_exp_ofReal_mul_I, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

/-- Imaginary part of `oscKernel k x` is $-\sin(k x)$. -/
@[simp]
theorem oscKernel_im (k x : ℝ) : (oscKernel k x).im = -Real.sin (k * x) := by
  rw [oscKernel_eq_exp_ofReal_mul_I, Complex.exp_ofReal_mul_I_im, Real.sin_neg]

/-- Multiplicative shift property of `oscKernel` in the spatial variable. -/
theorem oscKernel_add_right (k x y : ℝ) :
    oscKernel k (x + y) = oscKernel k x * oscKernel k y := by
  simp only [oscKernel, Complex.ofReal_add]
  rw [← Complex.exp_add]
  congr 1
  ring

/-- Continuity of `oscKernel k` for fixed frequency $k$. -/
@[fun_prop]
theorem continuous_oscKernel (k : ℝ) : Continuous (oscKernel k) := by
  unfold oscKernel
  fun_prop

/-- Complex derivative of $x \mapsto e^{-i k x}$ is $-i k e^{-i k x}$. -/
theorem hasDerivAt_oscKernel (k x : ℝ) :
    HasDerivAt (oscKernel k) (-Complex.I * (k : ℂ) * oscKernel k x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -Complex.I * (k : ℂ) * (t : ℂ))
      (-Complex.I * (k : ℂ) * 1) x :=
    (Complex.ofRealCLM.hasDerivAt).const_mul (-Complex.I * (k : ℂ))
  rw [mul_one] at h1
  change HasDerivAt (fun t : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)))
    (-Complex.I * (k : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))) x
  simpa [mul_comm, mul_left_comm, mul_assoc] using h1.cexp

/-- Finite-interval integration by parts against `oscKernel k`. -/
theorem integral_oscKernel_ibp {g g' : ℝ → ℝ} {a b k : ℝ}
    (hk : k ≠ 0) (hab : a ≤ b)
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hg' : ContinuousOn g' (Icc a b)) :
    ∫ x in a..b, (g x : ℂ) * oscKernel k x =
      (Complex.I / (k : ℂ)) * ((g b : ℂ) * oscKernel k b - (g a : ℂ) * oscKernel k a) -
      (Complex.I / (k : ℂ)) * ∫ x in a..b, (g' x : ℂ) * oscKernel k x := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hu : ∀ x ∈ uIcc a b, HasDerivAt (fun t : ℝ ↦ (g t : ℂ)) (g' x : ℂ) x := by
    rw [uIcc_of_le hab]
    intro x hx
    exact (hg x hx).ofReal_comp
  have hv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun t : ℝ ↦ (Complex.I / (k : ℂ)) * oscKernel k t) (oscKernel k x) x := by
    intro x _
    have hd := (hasDerivAt_oscKernel k x).const_mul (Complex.I / (k : ℂ))
    have hcoef : (Complex.I / (k : ℂ)) * (-Complex.I * (k : ℂ) * oscKernel k x) =
        oscKernel k x := by
      have hI : Complex.I * (-Complex.I) = 1 := by
        calc
          Complex.I * (-Complex.I) = -(Complex.I * Complex.I) := by ring
          _ = -(-1) := by rw [Complex.I_mul_I]
          _ = 1 := by ring
      calc
        (Complex.I / (k : ℂ)) * (-Complex.I * (k : ℂ) * oscKernel k x) =
            (Complex.I * (-Complex.I)) * ((k : ℂ) / (k : ℂ)) * oscKernel k x := by ring
        _ = 1 * 1 * oscKernel k x := by rw [hI, div_self hkC]
        _ = oscKernel k x := by ring
    rwa [hcoef] at hd
  have hu' : IntervalIntegrable (fun t : ℝ ↦ (g' t : ℂ)) volume a b :=
    (Complex.continuous_ofReal.comp_continuousOn hg').intervalIntegrable_of_Icc hab
  have hv' : IntervalIntegrable (oscKernel k) volume a b :=
    (continuous_oscKernel k).intervalIntegrable a b
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hL : (g b : ℂ) * ((Complex.I / (k : ℂ)) * oscKernel k b) -
      (g a : ℂ) * ((Complex.I / (k : ℂ)) * oscKernel k a) =
      (Complex.I / (k : ℂ)) * ((g b : ℂ) * oscKernel k b - (g a : ℂ) * oscKernel k a) := by
    ring
  have hR : ∫ x in a..b, (g' x : ℂ) * ((Complex.I / (k : ℂ)) * oscKernel k x) =
      (Complex.I / (k : ℂ)) * ∫ x in a..b, (g' x : ℂ) * oscKernel k x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    ring
  rw [hibp, hL, hR]

/-- Multiplying an integrable real function by `oscKernel k` preserves Bochner integrability. -/
theorem integrable_ofReal_mul_oscKernel {μ : Measure ℝ} {g : ℝ → ℝ}
    (hg : Integrable g μ) (k : ℝ) :
    Integrable (fun x : ℝ ↦ (g x : ℂ) * oscKernel k x) μ := by
  have hgC : Integrable (fun x : ℝ ↦ (g x : ℂ)) μ := hg.ofReal
  refine Integrable.mono' hgC.norm ?_ ?_
  · exact hgC.aestronglyMeasurable.mul (continuous_oscKernel k).aestronglyMeasurable
  · filter_upwards with x
    simp [norm_oscKernel]

/-- Multiplying a set-integrable real function by `oscKernel k` preserves `IntegrableOn`. -/
theorem integrableOn_ofReal_mul_oscKernel {g : ℝ → ℝ} {s : Set ℝ}
    (hg : IntegrableOn g s) (k : ℝ) :
    IntegrableOn (fun x : ℝ ↦ (g x : ℂ) * oscKernel k x) s :=
  integrable_ofReal_mul_oscKernel hg k

/-- Improper symmetric integration by parts on $\mathbb{R}$ when $g(\pm r) \to 0$ and
$g' \in L^1(\mathbb{R})$. -/
theorem tendsto_integral_oscKernel_ibp {g g' : ℝ → ℝ} {k : ℝ}
    (hk : k ≠ 0)
    (hg : ∀ x : ℝ, HasDerivAt g (g' x) x)
    (hg'_cont : Continuous g')
    (hg'_int : Integrable g')
    (htop : Tendsto g atTop (𝓝 0))
    (hbot : Tendsto g atBot (𝓝 0)) :
    Tendsto (fun r : ℝ ↦ ∫ x in (-r)..r, (g x : ℂ) * oscKernel k x) atTop
      (𝓝 (-(Complex.I / (k : ℂ)) * ∫ x : ℝ, (g' x : ℂ) * oscKernel k x)) := by
  have htop_term : Tendsto (fun r : ℝ ↦ (g r : ℂ) * oscKernel k r) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun r : ℝ ↦ ‖g r‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp htop
    refine h1.congr fun r ↦ ?_
    simp [norm_oscKernel]
  have hbot_term : Tendsto (fun r : ℝ ↦ (g (-r) : ℂ) * oscKernel k (-r)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun r : ℝ ↦ ‖g (-r)‖) atTop (𝓝 0) :=
      (tendsto_zero_iff_norm_tendsto_zero.mp hbot).comp tendsto_neg_atTop_atBot
    refine h1.congr fun r ↦ ?_
    simp [norm_oscKernel]
  have hint_term :
      Tendsto (fun r : ℝ ↦ ∫ x in (-r)..r, (g' x : ℂ) * oscKernel k x) atTop
        (𝓝 (∫ x : ℝ, (g' x : ℂ) * oscKernel k x)) :=
    intervalIntegral_tendsto_integral (integrable_ofReal_mul_oscKernel hg'_int k)
      tendsto_neg_atTop_atBot tendsto_id
  have hlim :
      Tendsto (fun r : ℝ ↦
        (Complex.I / (k : ℂ)) * ((g r : ℂ) * oscKernel k r - (g (-r) : ℂ) * oscKernel k (-r)) -
        (Complex.I / (k : ℂ)) * ∫ x in (-r)..r, (g' x : ℂ) * oscKernel k x) atTop
        (𝓝 ((Complex.I / (k : ℂ)) * (0 - 0) -
          (Complex.I / (k : ℂ)) * ∫ x : ℝ, (g' x : ℂ) * oscKernel k x)) :=
    ((htop_term.sub hbot_term).const_mul _).sub (hint_term.const_mul _)
  have htarget :
      (Complex.I / (k : ℂ)) * (0 - 0) -
        (Complex.I / (k : ℂ)) * ∫ x : ℝ, (g' x : ℂ) * oscKernel k x =
      -(Complex.I / (k : ℂ)) * ∫ x : ℝ, (g' x : ℂ) * oscKernel k x := by
    ring
  rw [htarget] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  have hnr : -r ≤ r := by linarith
  exact (integral_oscKernel_ibp hk hnr (fun x _ ↦ hg x) hg'_cont.continuousOn).symm

/-- Improper upper-tail integration by parts on $(n, \infty)$. -/
theorem tendsto_integral_oscKernel_ibp_Ioi {g g' : ℝ → ℝ} {n k : ℝ}
    (hk : k ≠ 0)
    (hg : ∀ x ∈ Ici n, HasDerivAt g (g' x) x)
    (hg'_cont : ContinuousOn g' (Ici n))
    (hg'_int : IntegrableOn g' (Ioi n))
    (htop : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun r : ℝ ↦ ∫ x in n..r, (g x : ℂ) * oscKernel k x) atTop
      (𝓝 (-(Complex.I / (k : ℂ)) * ((g n : ℂ) * oscKernel k n) -
        (Complex.I / (k : ℂ)) * ∫ x in Ioi n, (g' x : ℂ) * oscKernel k x)) := by
  have htop_term : Tendsto (fun r : ℝ ↦ (g r : ℂ) * oscKernel k r) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (tendsto_zero_iff_norm_tendsto_zero.mp htop).congr fun r ↦ ?_
    simp [norm_oscKernel]
  have hint_term :
      Tendsto (fun r : ℝ ↦ ∫ x in n..r, (g' x : ℂ) * oscKernel k x) atTop
        (𝓝 (∫ x in Ioi n, (g' x : ℂ) * oscKernel k x)) :=
    intervalIntegral_tendsto_integral_Ioi n (integrableOn_ofReal_mul_oscKernel hg'_int k)
      tendsto_id
  have hlim :
      Tendsto (fun r : ℝ ↦
        (Complex.I / (k : ℂ)) * ((g r : ℂ) * oscKernel k r - (g n : ℂ) * oscKernel k n) -
        (Complex.I / (k : ℂ)) * ∫ x in n..r, (g' x : ℂ) * oscKernel k x) atTop
        (𝓝 ((Complex.I / (k : ℂ)) * (0 - (g n : ℂ) * oscKernel k n) -
          (Complex.I / (k : ℂ)) * ∫ x in Ioi n, (g' x : ℂ) * oscKernel k x)) :=
    ((htop_term.sub tendsto_const_nhds).const_mul _).sub (hint_term.const_mul _)
  have htarget :
      (Complex.I / (k : ℂ)) * (0 - (g n : ℂ) * oscKernel k n) -
        (Complex.I / (k : ℂ)) * ∫ x in Ioi n, (g' x : ℂ) * oscKernel k x =
      -(Complex.I / (k : ℂ)) * ((g n : ℂ) * oscKernel k n) -
        (Complex.I / (k : ℂ)) * ∫ x in Ioi n, (g' x : ℂ) * oscKernel k x := by
    ring
  rw [htarget] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop n] with r hr
  exact (integral_oscKernel_ibp hk hr
    (fun x hx ↦ hg x hx.1) (hg'_cont.mono Icc_subset_Ici_self)).symm

/-- Improper lower-tail integration by parts on $(-\infty, -n]$. -/
theorem tendsto_integral_oscKernel_ibp_Iic {g g' : ℝ → ℝ} {n k : ℝ}
    (hk : k ≠ 0)
    (hg : ∀ x ∈ Iic (-n), HasDerivAt g (g' x) x)
    (hg'_cont : ContinuousOn g' (Iic (-n)))
    (hg'_int : IntegrableOn g' (Iic (-n)))
    (hbot : Tendsto g atBot (𝓝 0)) :
    Tendsto (fun r : ℝ ↦ ∫ x in (-r)..(-n), (g x : ℂ) * oscKernel k x) atTop
      (𝓝 ((Complex.I / (k : ℂ)) * ((g (-n) : ℂ) * oscKernel k (-n)) -
        (Complex.I / (k : ℂ)) * ∫ x in Iic (-n), (g' x : ℂ) * oscKernel k x)) := by
  have hbot_term : Tendsto (fun r : ℝ ↦ (g (-r) : ℂ) * oscKernel k (-r)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun r : ℝ ↦ ‖g (-r)‖) atTop (𝓝 0) :=
      (tendsto_zero_iff_norm_tendsto_zero.mp hbot).comp tendsto_neg_atTop_atBot
    refine h1.congr fun r ↦ ?_
    simp [norm_oscKernel]
  have hint_term :
      Tendsto (fun r : ℝ ↦ ∫ x in (-r)..(-n), (g' x : ℂ) * oscKernel k x) atTop
        (𝓝 (∫ x in Iic (-n), (g' x : ℂ) * oscKernel k x)) :=
    intervalIntegral_tendsto_integral_Iic (-n) (integrableOn_ofReal_mul_oscKernel hg'_int k)
      tendsto_neg_atTop_atBot
  have hlim :
      Tendsto (fun r : ℝ ↦
        (Complex.I / (k : ℂ)) *
          ((g (-n) : ℂ) * oscKernel k (-n) - (g (-r) : ℂ) * oscKernel k (-r)) -
        (Complex.I / (k : ℂ)) * ∫ x in (-r)..(-n), (g' x : ℂ) * oscKernel k x) atTop
        (𝓝 ((Complex.I / (k : ℂ)) * ((g (-n) : ℂ) * oscKernel k (-n) - 0) -
          (Complex.I / (k : ℂ)) * ∫ x in Iic (-n), (g' x : ℂ) * oscKernel k x)) :=
    ((tendsto_const_nhds.sub hbot_term).const_mul _).sub (hint_term.const_mul _)
  have htarget :
      (Complex.I / (k : ℂ)) * ((g (-n) : ℂ) * oscKernel k (-n) - 0) -
        (Complex.I / (k : ℂ)) * ∫ x in Iic (-n), (g' x : ℂ) * oscKernel k x =
      (Complex.I / (k : ℂ)) * ((g (-n) : ℂ) * oscKernel k (-n)) -
        (Complex.I / (k : ℂ)) * ∫ x in Iic (-n), (g' x : ℂ) * oscKernel k x := by
    ring
  rw [htarget] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop n] with r hr
  have hnr : -r ≤ -n := by linarith
  exact (integral_oscKernel_ibp hk hnr
    (fun x hx ↦ hg x hx.2) (hg'_cont.mono Icc_subset_Iic_self)).symm

/-- Direct Bochner upper-tail integration by parts when both $g$ and $g'$ are integrable on
$(n, \infty)$. -/
theorem integral_Ioi_oscKernel_ibp {g g' : ℝ → ℝ} {n k : ℝ}
    (hk : k ≠ 0)
    (hg : ∀ x ∈ Ici n, HasDerivAt g (g' x) x)
    (hg'_cont : ContinuousOn g' (Ici n))
    (hg_int : IntegrableOn g (Ioi n))
    (hg'_int : IntegrableOn g' (Ioi n))
    (htop : Tendsto g atTop (𝓝 0)) :
    ∫ x in Ioi n, (g x : ℂ) * oscKernel k x =
      -(Complex.I / (k : ℂ)) * ((g n : ℂ) * oscKernel k n) -
      (Complex.I / (k : ℂ)) * ∫ x in Ioi n, (g' x : ℂ) * oscKernel k x :=
  tendsto_nhds_unique
    (intervalIntegral_tendsto_integral_Ioi n (integrableOn_ofReal_mul_oscKernel hg_int k)
      tendsto_id)
    (tendsto_integral_oscKernel_ibp_Ioi hk hg hg'_cont hg'_int htop)

/-- Direct Bochner lower-tail integration by parts when both $g$ and $g'$ are integrable on
$(-\infty, -n]$. -/
theorem integral_Iic_oscKernel_ibp {g g' : ℝ → ℝ} {n k : ℝ}
    (hk : k ≠ 0)
    (hg : ∀ x ∈ Iic (-n), HasDerivAt g (g' x) x)
    (hg'_cont : ContinuousOn g' (Iic (-n)))
    (hg_int : IntegrableOn g (Iic (-n)))
    (hg'_int : IntegrableOn g' (Iic (-n)))
    (hbot : Tendsto g atBot (𝓝 0)) :
    ∫ x in Iic (-n), (g x : ℂ) * oscKernel k x =
      (Complex.I / (k : ℂ)) * ((g (-n) : ℂ) * oscKernel k (-n)) -
      (Complex.I / (k : ℂ)) * ∫ x in Iic (-n), (g' x : ℂ) * oscKernel k x :=
  tendsto_nhds_unique
    (intervalIntegral_tendsto_integral_Iic (-n) (integrableOn_ofReal_mul_oscKernel hg_int k)
      tendsto_neg_atTop_atBot)
    (tendsto_integral_oscKernel_ibp_Iic hk hg hg'_cont hg'_int hbot)

/-! ### 2. Tail Integral Bounds -/

/-- Full-line integral bound $\int_{-\infty}^\infty (x^2 + c^2)^{-1}\,dx \le \pi / c$
for $c > 0$. -/
theorem integral_inv_sq_add_sq_le {c : ℝ} (hc : 0 < c) :
    ∫ x : ℝ, (x ^ 2 + c ^ 2)⁻¹ ≤ Real.pi / c := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hcomm : (fun x : ℝ ↦ (x ^ 2 + c ^ 2)⁻¹) = fun x : ℝ ↦ (c ^ 2 + x ^ 2)⁻¹ := by
    ext x; rw [add_comm]
  rw [hcomm]
  have hnonneg : ∀ x : ℝ, 0 ≤ (c ^ 2 + x ^ 2)⁻¹ := fun x ↦ by positivity
  have harctan_top : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
    Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have harctan_bot : Tendsto Real.arctan atBot (𝓝 (-(Real.pi / 2))) :=
    Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds
  have hlim_top : Tendsto (fun b : ℝ ↦ Real.arctan (b / c)) atTop (𝓝 (Real.pi / 2)) :=
    harctan_top.comp (tendsto_id.atTop_mul_const (inv_pos.mpr hc))
  have hlim_bot : Tendsto (fun a : ℝ ↦ Real.arctan (a / c)) atBot (𝓝 (-(Real.pi / 2))) :=
    harctan_bot.comp (tendsto_id.atBot_mul_const (inv_pos.mpr hc))
  have hlim :
      Tendsto (fun p : ℝ × ℝ ↦ ∫ x in p.1..p.2, (c ^ 2 + x ^ 2)⁻¹)
        (atBot ×ˢ atTop) (𝓝 (Real.pi / c)) := by
    have hcalc :
        Tendsto (fun p : ℝ × ℝ ↦ c⁻¹ * (Real.arctan (p.2 / c) - Real.arctan (p.1 / c)))
          (atBot ×ˢ atTop) (𝓝 (c⁻¹ * (Real.pi / 2 - -(Real.pi / 2)))) :=
      ((hlim_top.comp tendsto_snd).sub (hlim_bot.comp tendsto_fst)).const_mul c⁻¹
    have hval : c⁻¹ * (Real.pi / 2 - -(Real.pi / 2)) = Real.pi / c := by
      field_simp [hc_ne]; ring
    rw [hval] at hcalc
    exact hcalc.congr fun p ↦ (integral_inv_sq_add_sq hc_ne).symm
  have hlim_norm :
      Tendsto (fun p : ℝ × ℝ ↦ ∫ x in p.1..p.2, ‖(c ^ 2 + x ^ 2)⁻¹‖)
        (atBot ×ˢ atTop) (𝓝 (Real.pi / c)) :=
    hlim.congr fun p ↦ intervalIntegral.integral_congr fun x _ ↦
      (Real.norm_of_nonneg (hnonneg x)).symm
  have hcont : Continuous (fun x : ℝ ↦ (c ^ 2 + x ^ 2)⁻¹) :=
    Continuous.inv₀ (by fun_prop) fun x ↦ by positivity
  have hint : Integrable (fun x : ℝ ↦ (c ^ 2 + x ^ 2)⁻¹) :=
    integrable_of_intervalIntegral_norm_tendsto (Real.pi / c)
      (fun p ↦ hcont.integrableOn_Ioc) tendsto_fst tendsto_snd hlim_norm
  exact (tendsto_nhds_unique
    (intervalIntegral_tendsto_integral hint tendsto_fst tendsto_snd) hlim).le

/-- Upper-tail integral bound $\int_n^\infty x^{-2}\,dx \le 1 / n$ for $n > 0$. -/
theorem integral_Ioi_inv_sq_le {n : ℝ} (hn : 0 < n) :
    ∫ x in Ioi n, (x ^ 2)⁻¹ ≤ 1 / n := by
  have hderiv : ∀ x ∈ Ici n, HasDerivAt (fun t : ℝ ↦ -t⁻¹) (x ^ 2)⁻¹ x := by
    intro x hx
    have hd := (hasDerivAt_inv (ne_of_gt (lt_of_lt_of_le hn hx))).neg
    rwa [show -(-(x ^ 2)⁻¹) = (x ^ 2)⁻¹ from neg_neg _] at hd
  have hlim : Tendsto (fun t : ℝ ↦ -t⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
  have hint : IntegrableOn (fun x : ℝ ↦ (x ^ 2)⁻¹) (Ioi n) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv (fun x _ ↦ by positivity) hlim
  have heq : ∫ x in Ioi n, (x ^ 2)⁻¹ = 1 / n := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim]; ring
  exact heq.le

/-- Lower-tail integral bound $\int_{-\infty}^{-n} x^{-2}\,dx \le 1 / n$ for $n > 0$. -/
theorem integral_Iic_inv_sq_le {n : ℝ} (hn : 0 < n) :
    ∫ x in Iic (-n), (x ^ 2)⁻¹ ≤ 1 / n := by
  have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
    Measure.measurePreserving_neg volume
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Iic (-n) = Ici n := by ext x; simp
  have heq_set : ∫ x in Iic (-n), (x ^ 2)⁻¹ = ∫ x in Ioi n, (x ^ 2)⁻¹ := by
    rw [setIntegral_congr_set Ioi_ae_eq_Ici, ← hpre,
      ← hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding]
    simp
  rw [heq_set]
  exact integral_Ioi_inv_sq_le hn

/-! ### 3. Moore–Osgood Iterated Limit Theorem -/

/-- **Moore–Osgood theorem** for uniform and iterated limits in $\mathbb{C}$: if
$s(n, m) \to a(m)$ as $n \to \infty$ uniformly in $m \in \mathbb{R}$, $s(n, m) \to b(n)$ as
$m \to \infty$ for each $n \in \mathbb{R}$, and $a(m) \to L$ as $m \to \infty$, then
$b(n) \to L$ as $n \to \infty$ and $s(n, m) \to L$ jointly as $(n, m) \to (\infty, \infty)$. -/
theorem tendsto_prod_of_tendsto_uniformly {s : ℝ → ℝ → ℂ} {a b : ℝ → ℂ} {L : ℂ}
    (hunif : ∀ ε > 0, ∃ N : ℝ, ∀ n ≥ N, ∀ m : ℝ, ‖s n m - a m‖ < ε)
    (hb : ∀ n : ℝ, Tendsto (fun m ↦ s n m) atTop (𝓝 (b n)))
    (ha : Tendsto a atTop (𝓝 L)) :
    Tendsto b atTop (𝓝 L) ∧
      Tendsto (fun p : ℝ × ℝ ↦ s p.1 p.2) (atTop ×ˢ atTop) (𝓝 L) := by
  refine ⟨?_, ?_⟩
  · refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨N₁, hN₁⟩ := hunif (ε / 3) (by positivity)
    obtain ⟨M₁, hM₁⟩ :=
      Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp ha (ε / 3) (by positivity))
    refine Filter.eventually_atTop.mpr ⟨N₁, fun n hn ↦ ?_⟩
    obtain ⟨M₂, hM₂⟩ :=
      Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp (hb n) (ε / 3) (by positivity))
    set m : ℝ := max M₁ M₂
    have hm1 : ‖a m - L‖ < ε / 3 := by
      simpa [dist_eq_norm] using hM₁ m (le_max_left M₁ M₂)
    have hm2 : ‖s n m - b n‖ < ε / 3 := by
      simpa [dist_eq_norm] using hM₂ m (le_max_right M₁ M₂)
    have hm3 : ‖s n m - a m‖ < ε / 3 := hN₁ n hn m
    have htri1 := norm_add_le (b n - s n m) (s n m - a m)
    have htri2 := norm_add_le ((b n - s n m) + (s n m - a m)) (a m - L)
    have hsum : b n - L = (b n - s n m) + (s n m - a m) + (a m - L) := by ring
    have hrev : ‖b n - s n m‖ = ‖s n m - b n‖ := norm_sub_rev _ _
    rw [dist_eq_norm, hsum]
    linarith
  · refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨N₁, hN₁⟩ := hunif (ε / 2) (by positivity)
    obtain ⟨M₁, hM₁⟩ :=
      Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp ha (ε / 2) (by positivity))
    refine Filter.mem_of_superset (Filter.prod_mem_prod (Ici_mem_atTop N₁) (Ici_mem_atTop M₁)) ?_
    rintro ⟨n, m⟩ ⟨hn, hm⟩
    have h1 : ‖s n m - a m‖ < ε / 2 := hN₁ n hn m
    have h2 : ‖a m - L‖ < ε / 2 := by simpa [dist_eq_norm] using hM₁ m hm
    have htri := norm_add_le (s n m - a m) (a m - L)
    have hsum : s n m - L = (s n m - a m) + (a m - L) := by ring
    change dist (s n m) L < ε
    rw [dist_eq_norm, hsum]
    linarith

end Papers.arxiv_2403_09584
