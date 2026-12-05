module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaïs Ammari, Rachid Assel, Mouez Dimassi,
   "Spectral analysis and best decay rate of the wave propagator on the tadpole graph",
   arXiv:2404.18295 (v1), https://arxiv.org/abs/2404.18295. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18295.EdgeSpaces
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-! # Helmholtz Convolutions and Appendix Calculus on the Tadpole Graph
Sec. 3.1 (`main.tex` L795–810) and Appendix (`main.tex` L1281–1328) of `arXiv:2404.18295v1`:
kernels $T_z, K_z$, boundary functionals $\beta, \gamma_\pm$, Young/Cauchy–Schwarz bounds, $H^2$
lifts and derivatives, and $\dot{H}^1$ IBP identities with erratum counterexamples and repairs.
Uses standard Lean axioms. -/

public noncomputable section
namespace Papers.arxiv_2404_18295
open MeasureTheory Set Filter intervalIntegral TauCeti TauCeti.intervalIntegral
open scoped InnerProductSpace Topology Convolution
private abbrev μR (S : Set ℝ) := volume.restrict S
private theorem z_ne_zero {z : ℂ} (hz : z.re < 0) : z ≠ 0 := fun h ↦ by simp [h] at hz
private theorem cexp_cont (w : ℂ) : Continuous fun y : ℝ ↦ Complex.exp (w * y) := by fun_prop
private theorem exp_sub_factor (z : ℂ) (a b : ℝ) :
    Complex.exp (z * ((a - b : ℝ) : ℂ)) = Complex.exp (z * a) * Complex.exp (-z * b) := by
  rw [Complex.ofReal_sub, show z * (↑a - ↑b) = z * ↑a + -z * ↑b by ring, Complex.exp_add]
private theorem cexp_cancel (w : ℂ) : Complex.exp w * Complex.exp (-w) = 1 := by
  rw [← Complex.exp_add]; simp
private theorem norm_cexp_sq (z : ℂ) :
    (fun y : ℝ ↦ ‖Complex.exp (z * y)‖ ^ 2) = fun y ↦ Real.exp (2 * z.re * y) := by
  ext y; simp [Complex.norm_exp, Complex.mul_re, ← Real.exp_nat_mul]; ring
private theorem int_volt_factor (z : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    ∫ y in (0 : ℝ)..x, Complex.exp (z * ((x - y : ℝ) : ℂ)) * f y =
      Complex.exp (z * x) * ∫ y in (0 : ℝ)..x, Complex.exp (-z * y) * f y := by
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by rw [exp_sub_factor]; ring

/-! ### 1. Kernels, Convolutions, and Boundary Functionals -/
/-- Exponential kernel $T_z(y) = e^{z|y|}$. -/ def expKernel (z : ℂ) (y : ℝ) : ℂ :=
  Complex.exp (z * |y|)
/-- Helmholtz Green kernel $K_z(y) = e^{z|y|}/(2z)$. -/ def helmholtzKernel (z : ℂ) (y : ℝ) : ℂ :=
  Complex.exp (z * |y|) / (2 * z)
/-- $T_z * f$ on $R_1 = (0, \infty)$. -/ def convExpR1 (z : ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y in Ioi (0 : ℝ), expKernel z (x - y) * f y
/-- $T_z * f$ on $R_2 = (0, L)$. -/ def convExpR2 (L : ℝ) (z : ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y in (0 : ℝ)..L, expKernel z (x - y) * f y
/-- $K_z * f$ on $R_1 = (0, \infty)$. -/ def convKzR1 (z : ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y in Ioi (0 : ℝ), helmholtzKernel z (x - y) * f y
/-- $K_z * f$ on $R_2 = (0, L)$. -/ def convKzR2 (L : ℝ) (z : ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y in (0 : ℝ)..L, helmholtzKernel z (x - y) * f y
/-- $\beta(f) = \int_0^\infty K_z(y) f(y)\,dy$. -/ def betaOp (z : ℂ) (f : ℝ → ℂ) : ℂ :=
  ∫ y in Ioi (0 : ℝ), helmholtzKernel z y * f y
/-- $\gamma_+(f) = \int_0^L \frac{e^{zy}}{2z} f(y)\,dy$. -/
def gammaPlus (L : ℝ) (z : ℂ) (f : ℝ → ℂ) : ℂ :=
  ∫ y in (0 : ℝ)..L, (Complex.exp (z * y) / (2 * z)) * f y
/-- $\gamma_-(f) = \int_0^L \frac{e^{-zy}}{2z} f(y)\,dy$. -/
def gammaMinus (L : ℝ) (z : ℂ) (f : ℝ → ℂ) : ℂ :=
  ∫ y in (0 : ℝ)..L, (Complex.exp (-z * y) / (2 * z)) * f y
/-- Volterra convolution $\int_0^x e^{z(x-y)} f(y)\,dy$. -/
def volterraExp (z : ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y in (0 : ℝ)..x, Complex.exp (z * ((x - y : ℝ) : ℂ)) * f y

section DefAPI
variable (L : ℝ) (z c : ℂ) (f : ℝ → ℂ) (x y : ℝ)
theorem expKernel_def : expKernel z = fun y : ℝ ↦ Complex.exp (z * |y|) := by rfl
@[simp] theorem expKernel_apply : expKernel z y = Complex.exp (z * |y|) := by rfl
theorem expKernel_neg : expKernel z (-y) = expKernel z y := by simp [expKernel]
theorem norm_expKernel : ‖expKernel z y‖ = Real.exp (z.re * |y|) := by
  simp [expKernel, Complex.norm_exp, Complex.mul_re]
theorem helmholtzKernel_def :
    helmholtzKernel z = fun y : ℝ ↦ Complex.exp (z * |y|) / (2 * z) := by rfl
@[simp] theorem helmholtzKernel_apply :
    helmholtzKernel z y = Complex.exp (z * |y|) / (2 * z) := by rfl
theorem convExpR1_def :
    convExpR1 z f = fun x ↦ ∫ y in Ioi (0 : ℝ), expKernel z (x - y) * f y := by rfl
@[simp] theorem convExpR1_apply :
    convExpR1 z f x = ∫ y in Ioi (0 : ℝ), expKernel z (x - y) * f y := by rfl
theorem convExpR2_def :
    convExpR2 L z f = fun x ↦ ∫ y in (0 : ℝ)..L, expKernel z (x - y) * f y := by rfl
@[simp] theorem convExpR2_apply :
    convExpR2 L z f x = ∫ y in (0 : ℝ)..L, expKernel z (x - y) * f y := by rfl
theorem convKzR1_def :
    convKzR1 z f = fun x ↦ ∫ y in Ioi (0 : ℝ), helmholtzKernel z (x - y) * f y := by rfl
@[simp] theorem convKzR1_apply :
    convKzR1 z f x = ∫ y in Ioi (0 : ℝ), helmholtzKernel z (x - y) * f y := by rfl
theorem convKzR2_def :
    convKzR2 L z f = fun x ↦ ∫ y in (0 : ℝ)..L, helmholtzKernel z (x - y) * f y := by rfl
@[simp] theorem convKzR2_apply :
    convKzR2 L z f x = ∫ y in (0 : ℝ)..L, helmholtzKernel z (x - y) * f y := by rfl
theorem betaOp_def : betaOp z = fun f ↦ ∫ y in Ioi (0 : ℝ), helmholtzKernel z y * f y := by rfl
@[simp] theorem betaOp_apply :
    betaOp z f = ∫ y in Ioi (0 : ℝ), helmholtzKernel z y * f y := by rfl
theorem gammaPlus_def :
    gammaPlus L z = fun f ↦ ∫ y in (0 : ℝ)..L, (Complex.exp (z * y) / (2 * z)) * f y := by rfl
@[simp] theorem gammaPlus_apply :
    gammaPlus L z f = ∫ y in (0 : ℝ)..L, (Complex.exp (z * y) / (2 * z)) * f y := by rfl
theorem gammaMinus_def :
    gammaMinus L z = fun f ↦ ∫ y in (0 : ℝ)..L, (Complex.exp (-z * y) / (2 * z)) * f y := by rfl
@[simp] theorem gammaMinus_apply :
    gammaMinus L z f = ∫ y in (0 : ℝ)..L, (Complex.exp (-z * y) / (2 * z)) * f y := by rfl
theorem volterraExp_def :
    volterraExp z f = fun x ↦ ∫ y in (0 : ℝ)..x, Complex.exp (z * ((x - y : ℝ) : ℂ)) * f y := by
  rfl
@[simp] theorem volterraExp_apply :
    volterraExp z f x = ∫ y in (0 : ℝ)..x, Complex.exp (z * ((x - y : ℝ) : ℂ)) * f y := by rfl
theorem convKzR1_eq_div : convKzR1 z f x = convExpR1 z f x / (2 * z) := by
  simp only [convKzR1, convExpR1, helmholtzKernel, expKernel, div_mul_eq_mul_div,
    MeasureTheory.integral_div]
theorem convKzR2_eq_div : convKzR2 L z f x = convExpR2 L z f x / (2 * z) := by
  simp only [convKzR2, convExpR2, helmholtzKernel, expKernel, div_mul_eq_mul_div,
    intervalIntegral.integral_div]
theorem convKzR1_zero : convKzR1 z f 0 = betaOp z f := by simp [convKzR1, betaOp, helmholtzKernel]
theorem betaOp_smul : betaOp z (c • f) = c * betaOp z f := by
  rw [betaOp, betaOp, ← MeasureTheory.integral_const_mul]; congr 1; ext; simp; ring
theorem gammaPlus_smul : gammaPlus L z (c • f) = c * gammaPlus L z f := by
  rw [gammaPlus, gammaPlus, ← intervalIntegral.integral_const_mul]; congr 1; ext; simp; ring
theorem gammaMinus_smul : gammaMinus L z (c • f) = c * gammaMinus L z f := by
  rw [gammaMinus, gammaMinus, ← intervalIntegral.integral_const_mul]; congr 1; ext; simp; ring
end DefAPI
theorem convKzR2_zero {L : ℝ} (hL : 0 ≤ L) (z : ℂ) (f : ℝ → ℂ) :
    convKzR2 L z f 0 = gammaPlus L z f := intervalIntegral.integral_congr fun _ hy ↦ by
  rw [uIcc_of_le hL] at hy; simp [helmholtzKernel, abs_of_nonneg hy.1]
theorem convKzR2_L {L : ℝ} (hL : 0 ≤ L) (z : ℂ) (f : ℝ → ℂ) :
    convKzR2 L z f L = Complex.exp (z * L) * gammaMinus L z f := by
  rw [gammaMinus, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ hy ↦ by
    rw [uIcc_of_le hL] at hy
    simp only [helmholtzKernel, abs_of_nonneg (sub_nonneg.2 hy.2)]; rw [exp_sub_factor]; ring
theorem gammaMinus_eq_exp_mul_convKzR2 {L : ℝ} (hL : 0 ≤ L) (z : ℂ) (f : ℝ → ℂ) :
    gammaMinus L z f = Complex.exp (-z * L) * convKzR2 L z f L := by
  rw [convKzR2_L hL, ← mul_assoc, ← Complex.exp_add]; simp
theorem convExpR1_congr_ae {z : ℂ} {f g : ℝ → ℂ} (h : f =ᵐ[volume.restrict (Ioi 0)] g) (x : ℝ) :
    convExpR1 z f x = convExpR1 z g x := integral_congr_ae <| h.mono fun _ hy ↦ by dsimp; rw [hy]
theorem convKzR1_congr_ae {z : ℂ} {f g : ℝ → ℂ} (h : f =ᵐ[volume.restrict (Ioi 0)] g) (x : ℝ) :
    convKzR1 z f x = convKzR1 z g x := by
  rw [convKzR1_eq_div, convKzR1_eq_div, convExpR1_congr_ae h]
theorem betaOp_congr_ae {z : ℂ} {f g : ℝ → ℂ} (h : f =ᵐ[volume.restrict (Ioi 0)] g) :
    betaOp z f = betaOp z g := by rw [← convKzR1_zero, ← convKzR1_zero, convKzR1_congr_ae h]
theorem convExpR2_congr_ae {L : ℝ} (hL : 0 ≤ L) {z : ℂ} {f g : ℝ → ℂ}
    (h : f =ᵐ[volume.restrict (Ioo 0 L)] g) (x : ℝ) : convExpR2 L z f x = convExpR2 L z g x := by
  simp only [convExpR2, integral_of_le hL, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae <| h.mono fun _ hy ↦ by dsimp; rw [hy]
theorem convKzR2_congr_ae {L : ℝ} (hL : 0 ≤ L) {z : ℂ} {f g : ℝ → ℂ}
    (h : f =ᵐ[volume.restrict (Ioo 0 L)] g) (x : ℝ) : convKzR2 L z f x = convKzR2 L z g x := by
  rw [convKzR2_eq_div, convKzR2_eq_div, convExpR2_congr_ae hL h]

/-! ### 2. Appendix Lemma 6.1: $L^1$ Kernel, Young Bounds, Cauchy–Schwarz & Errata -/
private theorem cont_expK (z : ℂ) : Continuous (expKernel z) :=
  Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp continuous_abs))
private theorem young_ind {k : ℝ → ℂ} (hk : Integrable k volume) {S : Set ℝ}
    (hS : MeasurableSet S) (f : Lp ℂ 2 (μR S)) {h : ℝ → ℂ}
    (hae : h =ᵐ[μR S] k ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] S.indicator (f : ℝ → ℂ)) :
    ∃ hmem : MemLp h 2 (μR S), ‖hmem.toLp h‖ ≤ (∫ y : ℝ, ‖k y‖) * ‖f‖ := by
  have h1 := eLpNorm_convolution_le (ContinuousLinearMap.mul ℂ ℂ) hk.aestronglyMeasurable
    ((memLp_indicator_iff_restrict hS.nullMeasurableSet).2 (Lp.memLp f)).aestronglyMeasurable
    (by norm_num : (1 : ENNReal) ≤ 2)
  have hL : ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ ≤ 1 := by simp [eNorm_eq_nnNorm]
  rw [eLpNorm_one_eq_lintegral_eNorm hk.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hk,
    eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet] at h1
  have hle : eLpNorm h 2 (μR S) ≤ ENNReal.ofReal (∫ y : ℝ, ‖k y‖) * eLpNorm f 2 (μR S) := by
    rw [eLpNorm_congr_ae hae]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans <| h1.trans
      (by calc ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ * _ * _ ≤ 1 * _ * _ := by gcongr
        _ = _ := by simp)
  refine ⟨memLp_iff.2 (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (Lp.eLpNorm_lt_top f))), ?_⟩
  rw [Lp.norm_toLp]
  have htr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)] at htr
  simpa [Lp.norm_def] using htr
private theorem conv_ind_R1 (k f : ℝ → ℂ) (x : ℝ) :
    (k ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (Ioi (0 : ℝ)).indicator f) x =
      ∫ y in Ioi (0 : ℝ), k (x - y) * f y := by
  rw [convolution_mul_swap, ← MeasureTheory.integral_indicator measurableSet_Ioi]
  congr 1; ext y; by_cases hy : y ∈ Ioi (0 : ℝ) <;> simp [hy]
private theorem conv_ind_R2 {L : ℝ} (hL : 0 ≤ L) (k f : ℝ → ℂ) (x : ℝ) :
    (k ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (Ioo (0 : ℝ) L).indicator f) x =
      ∫ y in (0 : ℝ)..L, k (x - y) * f y := by
  rw [convolution_mul_swap, integral_of_le hL, integral_Ioc_eq_integral_Ioo,
    ← MeasureTheory.integral_indicator measurableSet_Ioo]
  congr 1; ext y; by_cases hy : y ∈ Ioo (0 : ℝ) L <;> simp [hy]
private def posExpK (z : ℂ) : ℝ → ℂ := (Ioi (0 : ℝ)).indicator fun t ↦ Complex.exp (z * t)
private theorem int_posExpK {z : ℂ} (hz : z.re < 0) : Integrable (posExpK z) volume :=
  (integrable_indicator_iff measurableSet_Ioi).2 <| (integrableOn_exp_mul_Ioi hz 0).mono'
    (cexp_cont z).aestronglyMeasurable
    (ae_of_all _ fun t ↦ by simp [Complex.norm_exp, Complex.mul_re])
private theorem int_norm_posExpK {z : ℂ} (hz : z.re < 0) :
    ∫ t : ℝ, ‖posExpK z t‖ = 1 / |z.re| := by
  rw [show (fun t ↦ ‖posExpK z t‖) = (Ioi (0 : ℝ)).indicator fun t ↦ Real.exp (z.re * t) from
      funext fun t ↦ by by_cases ht : t ∈ Ioi (0 : ℝ) <;>
        simp [posExpK, ht, Complex.norm_exp, Complex.mul_re],
    MeasureTheory.integral_indicator measurableSet_Ioi, integral_exp_mul_Ioi hz 0, abs_of_neg hz]
  simp [div_eq_mul_inv]
private theorem posExpConv_volt {S : Set ℝ} (z : ℂ) (f : ℝ → ℂ) {x : ℝ} (hx : 0 ≤ x)
    (hs : Ioo 0 x ⊆ S) (hg : ∀ y ∈ S, 0 < y) :
    (posExpK z ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] S.indicator f) x = volterraExp z f x := by
  rw [convolution_mul_swap, volterraExp, integral_of_le hx, integral_Ioc_eq_integral_Ioo,
    ← MeasureTheory.integral_indicator measurableSet_Ioo]
  congr 1; ext y; by_cases hy : y ∈ Ioo (0 : ℝ) x
  · simp [posExpK, hy, hs hy, show x - y ∈ Ioi (0 : ℝ) from sub_pos.2 hy.2]
  · simp only [Set.indicator_of_notMem hy]; by_cases hyS : y ∈ S
    · simp [posExpK, mem_Ioi, show ¬ (0 < x - y) from fun h ↦ hy ⟨hg y hyS, sub_pos.1 h⟩]
    · simp [hyS]
private theorem div_2z_bound {a b : ℝ} {z : ℂ} (h : a ≤ (2 / |z.re|) * b) :
    (2 * ‖z‖)⁻¹ * a ≤ (1 / (‖z‖ * |z.re|)) * b :=
  (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)

section YoungR1
variable (z : ℂ) (hz : z.re < 0)
include hz
theorem integrable_expKernel : Integrable (expKernel z) volume := by
  have h1 : IntegrableOn (expKernel z) (Ioi 0) volume :=
    ((integrableOn_exp_mul_Ioi hz 0).congr_fun (f := fun y : ℝ ↦ Real.exp (z.re * y))
      (g := fun y : ℝ ↦ Real.exp (z.re * |y|)) (fun _ hy ↦ by dsimp; rw [abs_of_pos hy])
      measurableSet_Ioi).mono' (cont_expK z).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by rw [norm_expKernel])
  have h2 : IntegrableOn (expKernel z) (Iic 0) volume :=
    ((integrableOn_exp_mul_Iic (by linarith : 0 < -z.re) 0).congr_fun
      (f := fun y : ℝ ↦ Real.exp (-z.re * y)) (g := fun y : ℝ ↦ Real.exp (z.re * |y|))
      (fun _ hy ↦ by dsimp; rw [abs_of_nonpos hy]; ring_nf) measurableSet_Iic).mono'
      (cont_expK z).aestronglyMeasurable (ae_of_all _ fun y ↦ by rw [norm_expKernel])
  simpa [← compl_Iic] using h2.union h1
theorem integral_norm_expKernel : ∫ y : ℝ, ‖expKernel z y‖ = 2 / |z.re| := by
  have hadd := integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic
    (integrable_expKernel z hz).norm
  have hp : ∫ y in Ioi (0 : ℝ), ‖expKernel z y‖ = 1 / |z.re| := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun _ hy ↦ by rw [norm_expKernel, abs_of_pos hy],
      integral_exp_mul_Ioi hz 0, abs_of_neg hz]; simp [div_eq_mul_inv]
  have hn := integral_comp_neg_Iic (0 : ℝ) (fun y ↦ ‖expKernel z y‖)
  simp only [neg_zero, expKernel_neg] at hn
  rw [compl_Iic, hn, hp] at hadd; rw [← hadd]; ring
theorem eLpNorm_expKernel_one : eLpNorm (expKernel z) 1 volume = ENNReal.ofReal (2 / |z.re|) := by
  rw [eLpNorm_one_eq_lintegral_eNorm (integrable_expKernel z hz).aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm (integrable_expKernel z hz),
    integral_norm_expKernel z hz]
theorem memLp_convExpR1 (f : L2R1) : MemLp (convExpR1 z f) 2 (volume.restrict (Ioi 0)) :=
  (young_ind (integrable_expKernel z hz) measurableSet_Ioi f
    (.of_forall fun x ↦ (conv_ind_R1 _ _ x).symm)).1
/-- $T_z * f$ in $L^2(R_1)$. -/ def convExpR1L2 (f : L2R1) : L2R1 :=
  (memLp_convExpR1 z hz f).toLp (convExpR1 z f)
theorem coeFn_convExpR1L2 (f : L2R1) :
    (convExpR1L2 z hz f : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] convExpR1 z f :=
  (memLp_convExpR1 z hz f).coeFn_toLp
/-- Young $L^2$-bound on $R_1$: $\|T_z * f\|_{L^2(R_1)} \le \frac{2}{|\Re z|}\|f\|$. -/
theorem norm_convExpR1L2_le (f : L2R1) : ‖convExpR1L2 z hz f‖ ≤ (2 / |z.re|) * ‖f‖ :=
  integral_norm_expKernel z hz ▸ (young_ind (integrable_expKernel z hz) measurableSet_Ioi f
    (.of_forall fun x ↦ (conv_ind_R1 _ _ x).symm)).2
theorem memLp_convKzR1 (f : L2R1) : MemLp (convKzR1 z f) 2 (volume.restrict (Ioi 0)) :=
  ((memLp_convExpR1 z hz f).const_smul (2 * z)⁻¹).ae_eq <|
    .of_forall fun x ↦ by rw [Pi.smul_apply, smul_eq_mul, convKzR1_eq_div, div_eq_inv_mul]
/-- $K_z * f$ in $L^2(R_1)$. -/ def convKzR1L2 (f : L2R1) : L2R1 :=
  (2 * z)⁻¹ • convExpR1L2 z hz f
theorem convKzR1L2_eq_smul (f : L2R1) :
    convKzR1L2 z hz f = (2 * z)⁻¹ • convExpR1L2 z hz f := by rfl
theorem coeFn_convKzR1L2 (f : L2R1) :
    (convKzR1L2 z hz f : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] convKzR1 z f :=
  ((Lp.coeFn_smul (2 * z)⁻¹ _).trans ((coeFn_convExpR1L2 z hz f).const_smul _)).trans <|
    .of_forall fun x ↦ by rw [Pi.smul_apply, smul_eq_mul, convKzR1_eq_div, div_eq_inv_mul]
theorem norm_convKzR1L2_le (f : L2R1) : ‖convKzR1L2 z hz f‖ ≤ (1 / (‖z‖ * |z.re|)) * ‖f‖ := by
  rw [convKzR1L2_eq_smul, norm_smul, norm_inv, norm_mul, Complex.norm_ofNat]
  exact div_2z_bound (norm_convExpR1L2_le z hz f)
theorem memLp_volterraExp_R1 (f : L2R1) : MemLp (volterraExp z f) 2 (volume.restrict (Ioi 0)) :=
  (young_ind (int_posExpK hz) measurableSet_Ioi f ((ae_restrict_mem measurableSet_Ioi).mono
    fun _ hx ↦ (posExpConv_volt z f hx.le Ioo_subset_Ioi_self fun _ h ↦ h).symm)).1
theorem norm_volterraExp_R1_le (f : L2R1) :
    ‖(memLp_volterraExp_R1 z hz f).toLp (volterraExp z f)‖ ≤ (1 / |z.re|) * ‖f‖ :=
  int_norm_posExpK hz ▸ (young_ind (int_posExpK hz) measurableSet_Ioi f
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hx ↦
      (posExpConv_volt z f hx.le Ioo_subset_Ioi_self fun _ h ↦ h).symm)).2
end YoungR1

section YoungR2
variable {L : ℝ} (hL : 0 < L) (z : ℂ) (hz : z.re < 0)
include hL hz
theorem memLp_convExpR2 (f : L2R2 L) : MemLp (convExpR2 L z f) 2 (volume.restrict (Ioo 0 L)) :=
  (young_ind (integrable_expKernel z hz) measurableSet_Ioo f
    (.of_forall fun x ↦ (conv_ind_R2 hL.le _ _ x).symm)).1
/-- $T_z * f$ in $L^2(R_2)$. -/ def convExpR2L2 (f : L2R2 L) : L2R2 L :=
  (memLp_convExpR2 hL z hz f).toLp (convExpR2 L z f)
theorem coeFn_convExpR2L2 (f : L2R2 L) :
    (convExpR2L2 hL z hz f : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 L)] convExpR2 L z f :=
  (memLp_convExpR2 hL z hz f).coeFn_toLp
/-- Young $L^2$-bound on $R_2$: $\|T_z * f\|_{L^2(R_2)} \le \frac{2}{|\Re z|}\|f\|$. -/
theorem norm_convExpR2L2_le (f : L2R2 L) : ‖convExpR2L2 hL z hz f‖ ≤ (2 / |z.re|) * ‖f‖ :=
  integral_norm_expKernel z hz ▸ (young_ind (integrable_expKernel z hz) measurableSet_Ioo f
    (.of_forall fun x ↦ (conv_ind_R2 hL.le _ _ x).symm)).2
theorem memLp_convKzR2 (f : L2R2 L) : MemLp (convKzR2 L z f) 2 (volume.restrict (Ioo 0 L)) :=
  ((memLp_convExpR2 hL z hz f).const_smul (2 * z)⁻¹).ae_eq <|
    .of_forall fun x ↦ by rw [Pi.smul_apply, smul_eq_mul, convKzR2_eq_div, div_eq_inv_mul]
/-- $K_z * f$ in $L^2(R_2)$. -/ def convKzR2L2 (f : L2R2 L) : L2R2 L :=
  (2 * z)⁻¹ • convExpR2L2 hL z hz f
theorem convKzR2L2_eq_smul (f : L2R2 L) :
    convKzR2L2 hL z hz f = (2 * z)⁻¹ • convExpR2L2 hL z hz f := by rfl
theorem coeFn_convKzR2L2 (f : L2R2 L) :
    (convKzR2L2 hL z hz f : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 L)] convKzR2 L z f :=
  ((Lp.coeFn_smul (2 * z)⁻¹ _).trans ((coeFn_convExpR2L2 hL z hz f).const_smul _)).trans <|
    .of_forall fun x ↦ by rw [Pi.smul_apply, smul_eq_mul, convKzR2_eq_div, div_eq_inv_mul]
theorem norm_convKzR2L2_le (f : L2R2 L) :
    ‖convKzR2L2 hL z hz f‖ ≤ (1 / (‖z‖ * |z.re|)) * ‖f‖ := by
  rw [convKzR2L2_eq_smul, norm_smul, norm_inv, norm_mul, Complex.norm_ofNat]
  exact div_2z_bound (norm_convExpR2L2_le hL z hz f)
end YoungR2
theorem memLp_volterraExp_R2 {L : ℝ} (z : ℂ) (hz : z.re < 0) (f : L2R2 L) :
    MemLp (volterraExp z f) 2 (volume.restrict (Ioo 0 L)) :=
  (young_ind (int_posExpK hz) measurableSet_Ioo f ((ae_restrict_mem measurableSet_Ioo).mono
    fun _ hx ↦
      (posExpConv_volt z f hx.1.le (Ioo_subset_Ioo le_rfl hx.2.le) fun _ h ↦ h.1).symm)).1
theorem norm_volterraExp_R2_le {L : ℝ} (z : ℂ) (hz : z.re < 0) (f : L2R2 L) :
    ‖(memLp_volterraExp_R2 z hz f).toLp (volterraExp z f)‖ ≤ (1 / |z.re|) * ‖f‖ :=
  int_norm_posExpK hz ▸ (young_ind (int_posExpK hz) measurableSet_Ioo f
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ hx ↦
      (posExpConv_volt z f hx.1.le (Ioo_subset_Ioo le_rfl hx.2.le) fun _ h ↦ h.1).symm)).2

private theorem memLp_conj_cexp_Ioi {z : ℂ} (hz : z.re < 0) :
    MemLp (fun y : ℝ ↦ starRingEnd ℂ (Complex.exp (z * y))) 2 (μR (Ioi 0)) :=
  (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 <|
    (integrableOn_exp_mul_Ioi (by linarith : 2 * z.re < 0) 0).congr <|
      .of_forall fun y ↦ by rw [← norm_cexp_sq z]; simp
private theorem int_exp2_Ioi {z : ℂ} (hz : z.re < 0) :
    ∫ y in Ioi (0 : ℝ), Real.exp (2 * z.re * y) = 1 / (2 * |z.re|) := by
  rw [integral_exp_mul_Ioi (by linarith : 2 * z.re < 0) 0, abs_of_neg hz]; simp [div_eq_mul_inv]
private theorem int_exp2_Ioo_le {L : ℝ} {z : ℂ} (hz : z.re < 0) :
    ∫ y in Ioo (0 : ℝ) L, Real.exp (2 * z.re * y) ≤ 1 / (2 * |z.re|) :=
  int_exp2_Ioi hz ▸ setIntegral_mono_set (integrableOn_exp_mul_Ioi (by linarith) 0)
    (.of_forall fun _ ↦ (Real.exp_pos _).le)
    (Eventually.of_forall fun (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) L) ↦ Ioo_subset_Ioi_self hy)
private theorem norm_cs_int {S : Set ℝ} {z : ℂ} {k g : ℝ → ℂ} (hm : MemLp k 2 (μR S))
    (hsq : ∫ y in S, ‖k y‖ ^ 2 ≤ 1 / (2 * |z.re|)) (f : Lp ℂ 2 (μR S))
    (hae : ∀ᵐ y ∂μR S, g y = (2 * z)⁻¹ * (starRingEnd ℂ (k y) * f y)) :
    ‖∫ y in S, g y‖ ≤ ‖f‖ / (2 * ‖z‖ * Real.sqrt (2 * |z.re|)) := by
  have hi : ∫ y in S, g y = (2 * z)⁻¹ * ⟪hm.toLp k, f⟫_ℂ := by
    rw [L2.inner_def, ← MeasureTheory.integral_const_mul]
    exact integral_congr_ae <| (hm.coeFn_toLp.and hae).mono fun _ ⟨hy, hg⟩ ↦ by
      dsimp only; rw [hg, RCLike.inner_apply, hy, mul_comm (f _)]
  have hg : ‖hm.toLp k‖ ≤ 1 / Real.sqrt (2 * |z.re|) := by
    rw [← Real.sqrt_sq (norm_nonneg _), MemLp.norm_toLp_sq]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (by rw [Real.sqrt_div zero_le_one, Real.sqrt_one])
  rw [hi, norm_mul, norm_inv, norm_mul, Complex.norm_ofNat]
  exact ((mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ f).trans
    (mul_le_mul_of_nonneg_right hg (norm_nonneg f))) (by positivity))).trans_eq (by ring)
/-- Cauchy–Schwarz bound for $\beta(f_1)$ on $L^2(R_1)$. -/
theorem norm_betaOp_le (z : ℂ) (hz : z.re < 0) (f₁ : L2R1) :
    ‖betaOp z f₁‖ ≤ ‖f₁‖ / (2 * ‖z‖ * Real.sqrt (2 * |z.re|)) :=
  norm_cs_int (memLp_conj_cexp_Ioi hz)
    (by simpa [norm_cexp_sq z] using (int_exp2_Ioi hz).le) f₁ <|
    (ae_restrict_mem measurableSet_Ioi).mono fun _ hy ↦ by
      simp only [helmholtzKernel, abs_of_pos hy, RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
/-- Cauchy–Schwarz bound for $\gamma_+(f_2)$ on $L^2(R_2)$. -/
theorem norm_gammaPlus_le {L : ℝ} (hL : 0 < L) (z : ℂ) (hz : z.re < 0) (f₂ : L2R2 L) :
    ‖gammaPlus L z f₂‖ ≤ ‖f₂‖ / (2 * ‖z‖ * Real.sqrt (2 * |z.re|)) := by
  rw [gammaPlus, integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
  exact norm_cs_int
    ((memLp_conj_cexp_Ioi hz).mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl))
    (by simpa [norm_cexp_sq z] using int_exp2_Ioo_le (L := L) hz) f₂ <|
    .of_forall fun _ ↦ by simp only [RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
/-- Cauchy–Schwarz bound for $\gamma_-(f_2)$ on $L^2(R_2)$. -/
theorem norm_gammaMinus_le {L : ℝ} (hL : 0 < L) (z : ℂ) (hz : z.re < 0) (f₂ : L2R2 L) :
    ‖gammaMinus L z f₂‖ ≤ Real.exp (|z.re| * L) * ‖f₂‖ / (2 * ‖z‖ * Real.sqrt (2 * |z.re|)) := by
  have hm : MemLp (fun y : ℝ ↦ starRingEnd ℂ (Complex.exp (z * (L - y)))) 2 (μR (Ioo 0 L)) := by
    have : Fact (volume (Ioo (0 : ℝ) L) < ⊤) := ⟨by simp⟩
    exact MemLp.of_bound (by fun_prop) 1 ((ae_restrict_mem measurableSet_Ioo).mono fun _ hy ↦ by
      simpa [Complex.norm_exp, Complex.mul_re] using
        Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hz.le (sub_nonneg.2 hy.2.le)))
  have hsq : ∫ y in Ioo (0 : ℝ) L, ‖starRingEnd ℂ (Complex.exp (z * (L - y)))‖ ^ 2 ≤
      1 / (2 * |z.re|) := by
    rw [show (fun y : ℝ ↦ ‖starRingEnd ℂ (Complex.exp (z * (L - y)))‖ ^ 2) = fun y ↦
      Real.exp (2 * z.re * (L - y)) from funext fun _ ↦ by
        simp [Complex.norm_exp, Complex.mul_re, ← Real.exp_nat_mul]; ring,
      ← integral_Ioc_eq_integral_Ioo, ← integral_of_le hL.le,
      intervalIntegral.integral_comp_sub_left (fun t ↦ Real.exp (2 * z.re * t)) L, sub_self,
      sub_zero, integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
    exact int_exp2_Ioo_le hz
  rw [gammaMinus_eq_exp_mul_convKzR2 hL.le, norm_mul, Complex.norm_exp,
    show (-z * ↑L).re = |z.re| * L by simp [Complex.mul_re, abs_of_neg hz],
    convKzR2, integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
  exact (mul_le_mul_of_nonneg_left (norm_cs_int hm hsq f₂ <|
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hy ↦ by
      simp only [helmholtzKernel, abs_of_nonneg (sub_nonneg.2 hy.2.le), Complex.ofReal_sub,
        RingHomCompTriple.comp_apply, RingHom.id_apply]; ring)
    (Real.exp_pos _).le).trans_eq (by ring)

private theorem memLp_expNeg1 : MemLp (fun y : ℝ ↦ (Real.exp (-y) : ℂ)) 2 (μR (Ioi 0)) :=
  (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 <|
    (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0).congr <| .of_forall fun y ↦ by
      dsimp only; rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        ← Real.exp_nat_mul]; ring_nf
private def expNeg1L2 : L2R1 := memLp_expNeg1.toLp _
private theorem norm_expNeg1L2_sq : ‖expNeg1L2‖ ^ 2 = 1 / 2 := by
  rw [expNeg1L2, MemLp.norm_toLp_sq, show (fun y : ℝ ↦ ‖(Real.exp (-y) : ℂ)‖ ^ 2) = fun y ↦
    Real.exp (-2 * y) from funext fun y ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
      ring_nf,
    integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0]; norm_num
/-- Counterexample refuting the negative-factor $L^2$-bound with $1/\Re z$. -/
theorem lemma6_1_literal_false :
    ¬ ∀ (z : ℂ) (hz : z.re < 0) (f : L2R1), ‖convExpR1L2 z hz f‖ ≤ (1 / z.re) * ‖f‖ := by
  intro h; have h1 := h (-1) (by simp) expNeg1L2
  have : 0 < ‖expNeg1L2‖ := by nlinarith [norm_expNeg1L2_sq, norm_nonneg expNeg1L2]
  have : (1 / (-1 : ℂ).re) * ‖expNeg1L2‖ = -‖expNeg1L2‖ := by simp
  linarith [norm_nonneg (convExpR1L2 (-1) (by simp) expNeg1L2)]
/-- Counterexample refuting the factor-$1$ $L^2$-bound with $1/|\Re z|$. -/
theorem lemma6_1_factor_one_false :
    ¬ ∀ (z : ℂ) (hz : z.re < 0) (f : L2R1), ‖convExpR1L2 z hz f‖ ≤ (1 / |z.re|) * ‖f‖ := by
  intro h; have h1 : ‖convExpR1L2 (-2) (by norm_num) expNeg1L2‖ ≤ (1 / 2) * ‖expNeg1L2‖ := by
    simpa [abs_of_neg (by norm_num : (-2 : ℝ) < 0)] using h (-2) (by norm_num) expNeg1L2
  have hsq : ‖convExpR1L2 (-2) (by norm_num) expNeg1L2‖ ^ 2 ≤ 1 / 8 := by
    nlinarith [norm_expNeg1L2_sq, norm_nonneg (convExpR1L2 (-2) (by norm_num) expNeg1L2)]
  have hval (x : ℝ) (hx : 0 ≤ x) : convExpR1 (-2) (expNeg1L2 : ℝ → ℂ) x =
      (((4 / 3 : ℝ) * Real.exp (-x) - Real.exp (-2 * x) : ℝ) : ℂ) := by
    rw [expNeg1L2, convExpR1_congr_ae memLp_expNeg1.coeFn_toLp, convExpR1]
    have h1i : IntegrableOn (fun y : ℝ ↦ Real.exp (-2 * |x - y| - y)) (Ioc 0 x) volume :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have h2i : IntegrableOn (fun y : ℝ ↦ Real.exp (-2 * |x - y| - y)) (Ioi x) volume :=
      IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi (by norm_num : (-3 : ℝ) < 0) x).const_mul
        (Real.exp (2 * x))) (fun y hy ↦ by
          rw [abs_of_nonpos (sub_nonpos.2 (le_of_lt hy)), ← Real.exp_add]; ring_nf)
        measurableSet_Ioi
    rw [show ∫ y in Ioi (0 : ℝ), expKernel (-2) (x - y) * (Real.exp (-y) : ℂ) =
        Complex.ofRealCLM (∫ y in Ioi (0 : ℝ), Real.exp (-2 * |x - y| - y)) by
      rw [← Complex.ofRealCLM.integral_comp_comm (Ioc_union_Ioi_eq_Ioi hx ▸ h1i.union h2i)]
      exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by
        simp only [expKernel, Complex.ofRealCLM_apply, Complex.ofReal_exp, ← Complex.exp_add]
        congr 1; push_cast; ring, Complex.ofRealCLM_apply]
    congr 1
    rw [← Ioc_union_Ioi_eq_Ioi hx, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      h1i h2i, ← integral_of_le hx]
    have hL : ∫ y in (0 : ℝ)..x, Real.exp (-2 * |x - y| - y) =
        Real.exp (-x) - Real.exp (-2 * x) := by
      rw [show ∫ y in (0 : ℝ)..x, Real.exp (-2 * |x - y| - y) =
          ∫ y in (0 : ℝ)..x, Real.exp (-2 * x) * Real.exp y from
        intervalIntegral.integral_congr fun y hy ↦ by
          rw [uIcc_of_le hx] at hy
          rw [abs_of_nonneg (sub_nonneg.2 hy.2), show -2 * (x - y) - y = -2 * x + y by ring,
            Real.exp_add], intervalIntegral.integral_const_mul, integral_exp, Real.exp_zero,
        mul_sub, ← Real.exp_add, mul_one]; ring_nf
    have hR : ∫ y in Ioi x, Real.exp (-2 * |x - y| - y) = (1 / 3 : ℝ) * Real.exp (-x) := by
      rw [setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by
            rw [abs_of_nonpos (sub_nonpos.2 (le_of_lt hy)),
              show -2 * -(x - y) - y = 2 * x + -3 * y by ring, Real.exp_add],
        MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-3 : ℝ) < 0) x,
        mul_div_assoc', mul_neg, ← Real.exp_add]; ring_nf
    rw [hL, hR]; ring
  have hnorm : ‖convExpR1L2 (-2) (by norm_num) expNeg1L2‖ ^ 2 = 1 / 4 := by
    rw [convExpR1L2, MemLp.norm_toLp_sq, setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ show
        ‖convExpR1 (-2) (expNeg1L2 : ℝ → ℂ) x‖ ^ 2 = (16 / 9 : ℝ) * Real.exp (-2 * x) -
          (8 / 3 : ℝ) * Real.exp (-3 * x) + Real.exp (-4 * x) by
      rw [hval x (le_of_lt hx), Complex.norm_real, Real.norm_eq_abs, sq_abs, sub_sq]
      rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
        show (2 : ℝ) * (4 / 3 * Real.exp (-x)) * Real.exp (-2 * x) =
          (8 / 3 : ℝ) * (Real.exp (-x) * Real.exp (-2 * x)) by ring, ← Real.exp_add]
      ring_nf]
    have i2 : IntegrableOn (fun x : ℝ ↦ (16 / 9 : ℝ) * Real.exp (-2 * x)) (Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0).const_mul _
    have i3 : IntegrableOn (fun x : ℝ ↦ (8 / 3 : ℝ) * Real.exp (-3 * x)) (Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-3 : ℝ) < 0) 0).const_mul _
    have i4 : IntegrableOn (fun x : ℝ ↦ Real.exp (-4 * x)) (Ioi 0) volume :=
      integrableOn_exp_mul_Ioi (by norm_num : (-4 : ℝ) < 0) 0
    have i23 : IntegrableOn (fun x : ℝ ↦ (16 / 9 : ℝ) * Real.exp (-2 * x) -
        (8 / 3 : ℝ) * Real.exp (-3 * x)) (Ioi 0) volume := i2.sub i3
    rw [integral_add i23 i4, integral_sub i2 i3, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by norm_num) 0,
      integral_exp_mul_Ioi (by norm_num) 0, integral_exp_mul_Ioi (by norm_num) 0]; norm_num
  linarith

/-! ### 3. Appendix Lemma 6.2: Regularity, $H^2$ Lifts, Derivatives & Erratum -/
private theorem hasDerivAt_cexp_mul (w : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (w * s)) (w * Complex.exp (w * t)) t :=
  ((Complex.hasDerivAt_exp (w * t)).comp t (Complex.ofRealCLM.hasDerivAt.const_mul w)).congr_deriv
    (by simp [mul_comm])
private theorem int_mul_eq_re_im {a b : ℝ} {φ h : ℝ → ℂ} (hφ : Continuous φ)
    (hh : IntervalIntegrable h volume a b) :
    ∫ t in a..b, φ t * h t =
      (∫ t in a..b, (φ t).re • h t) + Complex.I * ∫ t in a..b, (φ t).im • h t := by
  have hre : IntervalIntegrable (fun t ↦ (φ t).re • h t) volume a b :=
    hh.continuousOn_smul (Complex.continuous_re.comp hφ).continuousOn
  have him : IntervalIntegrable (fun t ↦ Complex.I * ((φ t).im • h t)) volume a b :=
    (hh.continuousOn_smul (Complex.continuous_im.comp hφ).continuousOn).const_mul Complex.I
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hre him]
  exact intervalIntegral.integral_congr fun t _ ↦ by
    rw [Complex.real_smul, Complex.real_smul]; linear_combination -(Complex.re_add_im (φ t)) * h t
private theorem integral_cexp_mul_prim {w c : ℂ} {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℂ}
    (hg : IntervalIntegrable g volume a b) :
    ∫ t in a..b, (w * Complex.exp (w * t) * (c + ∫ s in a..t, g s) + Complex.exp (w * t) * g t) =
      Complex.exp (w * b) * (c + ∫ s in a..b, g s) - Complex.exp (w * a) * c := by
  let φ (t : ℝ) : ℂ := Complex.exp (w * t); have hφd := hasDerivAt_cexp_mul w
  have hφ : ContDiff ℝ 1 φ :=
    Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hG := intervalIntegral.continuousOn_primitive_interval' hg left_mem_uIcc
  have hpart (p : ℂ →L[ℝ] ℝ) : ∫ t in a..b, (p (w * φ t)) • (∫ s in a..t, g s) =
      (p (φ b)) • (∫ s in a..b, g s) - ∫ t in a..b, (p (φ t)) • g t := by
    have hp := integral_deriv_smul_primitive_eq_sub_of_le hab (p.contDiff.comp hφ) hg
    have hd (t : ℝ) : deriv (⇑p ∘ φ) t = p (w * φ t) :=
      (p.hasFDerivAt.comp_hasDerivAt t (hφd t)).deriv
    simpa only [Function.comp_apply, hd] using hp
  have hcomb : ∫ t in a..b, w * φ t * (∫ s in a..t, g s) =
      φ b * (∫ s in a..b, g s) - ∫ t in a..b, φ t * g t := by
    have hr := hpart Complex.reCLM; have hi := hpart Complex.imCLM
    simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hr hi
    rw [int_mul_eq_re_im (by fun_prop : Continuous fun t ↦ w * φ t) hG.intervalIntegrable,
      int_mul_eq_re_im (cexp_cont w) hg, hr, hi]
    simp only [Complex.real_smul]; linear_combination (Complex.re_add_im (φ b)) * ∫ s in a..b, g s
  have hc : ∫ t in a..b, w * φ t * c = (φ b - φ a) * c := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ φ t * c)
      (fun t _ ↦ (hφd t).mul_const c) (Continuous.continuousOn (by fun_prop)).intervalIntegrable]
    ring
  have h1 : IntervalIntegrable (fun t ↦ w * φ t * c) volume a b :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  have h2 : IntervalIntegrable (fun t ↦ w * φ t * ∫ s in a..t, g s) volume a b :=
    ((Continuous.continuousOn (by fun_prop : Continuous fun t : ℝ ↦ w * φ t)).mul
      hG).intervalIntegrable
  rw [show ∫ t in a..b, (w * φ t * (c + ∫ s in a..t, g s) + φ t * g t) =
      ∫ t in a..b, ((w * φ t * c + w * φ t * ∫ s in a..t, g s) + φ t * g t) from
      intervalIntegral.integral_congr fun _ _ ↦ by ring,
    intervalIntegral.integral_add (h1.add h2) (hg.continuousOn_mul (cexp_cont w).continuousOn),
    intervalIntegral.integral_add h1 h2, hc, hcomb]; ring
private theorem int_exp_prim_cancel {w c s : ℂ} {f : ℝ → ℂ} {x : ℝ} (hx : 0 ≤ x)
    (hf : IntervalIntegrable f volume 0 x) :
    let F (t : ℝ) := c + s * ∫ y in (0 : ℝ)..t, Complex.exp (-w * y) * f y
    (∫ t in (0 : ℝ)..x, (w * (Complex.exp (w * t) * F t) + s * f t)) =
      Complex.exp (w * x) * F x - c ∧
    IntervalIntegrable (fun t ↦ w * (Complex.exp (w * t) * F t) + s * f t) volume 0 x := by
  intro F; have hA := hf.continuousOn_mul (cexp_cont (-w)).continuousOn
  have hP := integral_cexp_mul_prim (w := w) (c := c) hx (hA.const_mul s)
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
    intervalIntegral.integral_const_mul] at hP
  refine ⟨hP.symm.trans (intervalIntegral.integral_congr fun t _ ↦ by
      have h1 := cexp_cancel (w * t); dsimp [F]; rw [neg_mul]; linear_combination s * f t * h1)
    |>.symm, ?_⟩
  have hFc : ContinuousOn F (uIcc 0 x) := (continuousOn_const (c := c)).add
    (continuousOn_const.mul (intervalIntegral.continuousOn_primitive_interval' hA left_mem_uIcc))
  exact (((Continuous.continuousOn (by fun_prop : Continuous fun t : ℝ ↦ w * Complex.exp (w * t))
    ).mul hFc).congr fun _ _ ↦ by dsimp [Pi.mul_apply]; ring).intervalIntegrable.add
      (hf.const_mul s)
private theorem helmholtz_prim_pair {z c₀ : ℂ} (hz : z.re < 0) {f u : ℝ → ℂ} {x : ℝ} (hx : 0 ≤ x)
    (hf : IntervalIntegrable f volume 0 x)
    (hu : ∀ t ∈ Icc 0 x, u t = (2 * z)⁻¹ *
      (Complex.exp (z * t) * (∫ y in (0 : ℝ)..t, Complex.exp (-z * y) * f y) +
       Complex.exp (-z * t) * (c₀ - ∫ y in (0 : ℝ)..t, Complex.exp (z * y) * f y))) :
    let w := fun t ↦ -z * u t + volterraExp z f t
    u x - u 0 = (∫ t in (0 : ℝ)..x, w t) ∧
      w x - w 0 = ∫ t in (0 : ℝ)..x, (z ^ 2 * u t + f t) := by
  intro w; have hz0 := z_ne_zero hz
  have ⟨hP, hIA⟩ := int_exp_prim_cancel (w := z) (c := 0) (s := 1) hx hf
  have ⟨hQ, hIB⟩ := int_exp_prim_cancel (w := -z) (c := c₀) (s := -1) hx hf
  simp only [zero_add, one_mul, sub_zero, neg_neg, neg_one_mul, ← sub_eq_add_neg] at hP hQ hIA hIB
  let A (t : ℝ) := ∫ y in (0 : ℝ)..t, Complex.exp (-z * y) * f y
  let B (t : ℝ) := c₀ - ∫ y in (0 : ℝ)..t, Complex.exp (z * y) * f y
  have hw (t : ℝ) (ht : t ∈ Icc 0 x) :
      w t = (1 / 2 : ℂ) * (Complex.exp (z * t) * A t - Complex.exp (-z * t) * B t) := by
    simp only [w, hu t ht, volterraExp, int_volt_factor, A, B]; field_simp; ring
  have hadd := congrArg (· / (2 * z))
    ((intervalIntegral.integral_add hIA hIB).trans (by rw [hP, hQ]))
  have hsub := congrArg (· / 2) ((intervalIntegral.integral_sub hIA hIB).trans (by rw [hP, hQ]))
  rw [← intervalIntegral.integral_div] at hadd hsub
  refine ⟨?_, ?_⟩
  · rw [hu x ⟨hx, le_rfl⟩, hu 0 ⟨le_rfl, hx⟩]
    simp only [integral_same, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, sub_zero,
      zero_add]
    rw [show (2 * z)⁻¹ * (Complex.exp (z * ↑x) * A x + Complex.exp (-z * ↑x) * B x) -
      (2 * z)⁻¹ * c₀ = (Complex.exp (z * ↑x) * A x + (Complex.exp (-z * ↑x) * B x - c₀)) /
        (2 * z) by ring, ← hadd]
    exact intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hx] at ht; rw [hw t ht]; dsimp [A, B]; field_simp; ring
  · rw [hw x ⟨hx, le_rfl⟩, hw 0 ⟨le_rfl, hx⟩]
    simp only [A, B, integral_same, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
      sub_zero, zero_sub]
    rw [show (1 / 2 : ℂ) * (Complex.exp (z * ↑x) * A x - Complex.exp (-z * ↑x) * B x) -
      (1 / 2 : ℂ) * -c₀ = (Complex.exp (z * ↑x) * A x - (Complex.exp (-z * ↑x) * B x - c₀)) / 2
      by ring, ← hsub]
    exact intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hx] at ht; rw [hu t ht]; field_simp; ring
private theorem contOn_helmholtz_split {z c₀ : ℂ} {f u : ℝ → ℂ} {b : ℝ} (hb : 0 ≤ b)
    (hf : IntervalIntegrable f volume 0 b)
    (hu : ∀ t ∈ Icc 0 b, u t = (2 * z)⁻¹ *
      (Complex.exp (z * t) * (∫ y in (0 : ℝ)..t, Complex.exp (-z * y) * f y) +
       Complex.exp (-z * t) * (c₀ - ∫ y in (0 : ℝ)..t, Complex.exp (z * y) * f y))) :
    ContinuousOn u (Icc 0 b) :=
  (continuousOn_const.mul (((cexp_cont z).continuousOn.mul (uIcc_of_le hb ▸
    intervalIntegral.continuousOn_primitive_interval'
      (hf.continuousOn_mul (cexp_cont (-z)).continuousOn) left_mem_uIcc)).add
    ((cexp_cont (-z)).continuousOn.mul ((continuousOn_const (c := c₀)).sub (uIcc_of_le hb ▸
      intervalIntegral.continuousOn_primitive_interval'
        (hf.continuousOn_mul (cexp_cont z).continuousOn) left_mem_uIcc))))).congr hu
private theorem wd_of_prim_Ioo {a b : ℝ} {F F' : ℝ → ℂ} (hF' : IntegrableOn F' (Ioo a b) volume)
    (hprim : ∀ x ∈ Ioo a b, F x - F a = ∫ t in a..x, F' t) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ F F' 1 :=
  (((hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Ioo a b, isOpen_Ioo⟩) (v := (1 : ℝ)) (F a)).add
    (hasWeakLineDerivOn_intervalIntegral_left hF')).congr_ae <|
      (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ (eq_add_of_sub_eq' (hprim x hx)).symm
  ).congr_ae_deriv (.of_forall fun _ ↦ zero_add _)
private theorem wd_of_prim_Ioi {F F' : ℝ → ℂ} (hF' : ∀ b > 0, IntegrableOn F' (Ioo 0 b) volume)
    (hprim : ∀ x > 0, F x - F 0 = ∫ t in (0 : ℝ)..x, F' t) :
    HasWeakLineDerivOn volume edgeR1 F F' 1 :=
  hasWeakLineDerivOn_iff_locally.2 fun x hx ↦ ⟨⟨Ioo 0 (x + 1), isOpen_Ioo⟩, ⟨hx, lt_add_one x⟩,
    wd_of_prim_Ioo (hF' (x + 1) (by linarith [mem_edgeR1.1 hx])) fun t ht ↦ hprim t ht.1⟩
private def mkTwoOfL2 {Ω : TopologicalSpace.Opens ℝ} (u w f2 : Lp ℂ 2 (μR (Ω : Set ℝ)))
    (h1 : HasWeakLineDerivOn volume Ω u w 1) (h2 : HasWeakLineDerivOn volume Ω w f2 1) :
    EdgeHm Ω 2 :=
  EdgeHm.mkTwo (EdgeHm.mkOne u w h1) (EdgeHm.mkOne w f2 h2)
    (by rw [EdgeHm.mkOne_val, EdgeHm.mkOne_deriv])
private theorem mkTwoOfL2_val {Ω : TopologicalSpace.Opens ℝ} (u w f2 : Lp ℂ 2 (μR (Ω : Set ℝ)))
    (h1 : HasWeakLineDerivOn volume Ω u w 1) (h2 : HasWeakLineDerivOn volume Ω w f2 1) :
    (mkTwoOfL2 u w f2 h1 h2).val = u := by rw [mkTwoOfL2, EdgeHm.mkTwo_val, EdgeHm.mkOne_val]
private theorem mkTwoOfL2_deriv {Ω : TopologicalSpace.Opens ℝ} (u w f2 : Lp ℂ 2 (μR (Ω : Set ℝ)))
    (h1 : HasWeakLineDerivOn volume Ω u w 1) (h2 : HasWeakLineDerivOn volume Ω w f2 1) :
    (mkTwoOfL2 u w f2 h1 h2).deriv = w := by rw [mkTwoOfL2, EdgeHm.mkTwo_deriv, EdgeHm.mkOne_val]
private theorem mkTwoOfL2_iterDeriv_two {Ω : TopologicalSpace.Opens ℝ}
    (u w f2 : Lp ℂ 2 (μR (Ω : Set ℝ))) (h1 : HasWeakLineDerivOn volume Ω u w 1)
    (h2 : HasWeakLineDerivOn volume Ω w f2 1) : (mkTwoOfL2 u w f2 h1 h2).iterDeriv 2 = f2 := by
  rw [mkTwoOfL2, EdgeHm.mkTwo_iterDeriv_two, EdgeHm.mkOne_deriv]
private theorem ae_smul_add {S : Set ℝ} {u v : Lp ℂ 2 (μR S)} {g h : ℝ → ℂ} (c : ℂ)
    (hu : (u : ℝ → ℂ) =ᵐ[μR S] g) (hv : (v : ℝ → ℂ) =ᵐ[μR S] h) :
    ((c • u + v : Lp ℂ 2 (μR S)) : ℝ → ℂ) =ᵐ[μR S] fun x ↦ c * g x + h x :=
  (Lp.coeFn_add _ _).trans <| ((Lp.coeFn_smul c u).trans (hu.const_smul _)).add hv
private theorem int_loc_L2R1 (f : L2R1) {x : ℝ} (hx : 0 ≤ x) : IntervalIntegrable f volume 0 x :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).2 <|
    (Lp.memLp f).integrableOn_of_subset one_le_two Ioc_subset_Ioi_self (by simp)
private theorem intOn_L2R2 {L : ℝ} (f : L2R2 L) : IntegrableOn f (Ioo 0 L) volume :=
  (Lp.memLp f).integrableOn_of_subset one_le_two Subset.rfl (by simp)
private theorem intOn_cexp_L2R1 {z : ℂ} (hz : z.re < 0) (f₁ : L2R1) :
    IntegrableOn (fun y : ℝ ↦ Complex.exp (z * y) * f₁ y) (Ioi 0) volume :=
  ((Lp.memLp f₁).integrable_mul <| (memLp_two_iff_integrable_sq_norm
    (cexp_cont z).aestronglyMeasurable).2 <|
      norm_cexp_sq z ▸ integrableOn_exp_mul_Ioi (by linarith) 0).congr
    (.of_forall fun _ ↦ mul_comm _ _)
private theorem int_Ioi_split {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi 0) volume) {x : ℝ}
    (hx : 0 ≤ x) : (∫ y in (0 : ℝ)..x, f y) + ∫ y in Ioi x, f y = ∫ y in Ioi (0 : ℝ), f y := by
  rw [integral_of_le hx, ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hf.mono_set Ioc_subset_Ioi_self) (hf.mono_set (Ioi_subset_Ioi hx)), Ioc_union_Ioi_eq_Ioi hx]
private theorem int_Kz_left {z : ℂ} {f : ℝ → ℂ} {x : ℝ} (hx : 0 ≤ x) :
    ∫ y in (0 : ℝ)..x, helmholtzKernel z (x - y) * f y =
      (2 * z)⁻¹ * (Complex.exp (z * x) * ∫ y in (0 : ℝ)..x, Complex.exp (-z * y) * f y) := by
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ hy ↦ by
    rw [uIcc_of_le hx] at hy
    simp only [helmholtzKernel, abs_of_nonneg (sub_nonneg.2 hy.2)]; rw [exp_sub_factor]; ring
private theorem convKzR1_split_gen {z : ℂ} {f : ℝ → ℂ}
    (hpos : IntegrableOn (fun y : ℝ ↦ Complex.exp (z * y) * f y) (Ioi 0) volume)
    (hloc : ∀ x ≥ 0, IntervalIntegrable f volume 0 x) {x : ℝ} (hx : 0 ≤ x) :
    convKzR1 z f x = (2 * z)⁻¹ *
      (Complex.exp (z * x) * (∫ y in (0 : ℝ)..x, Complex.exp (-z * y) * f y) +
       Complex.exp (-z * x) * (∫ y in Ioi x, Complex.exp (z * y) * f y)) := by
  have h1 : IntegrableOn (fun y ↦ helmholtzKernel z (x - y) * f y) (Ioc 0 x) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).1 <| (hloc x hx).continuousOn_mul
      (((cont_expK z).comp (continuous_const.sub continuous_id) |>.div_const _).continuousOn)
  have h2 : IntegrableOn (fun y ↦ helmholtzKernel z (x - y) * f y) (Ioi x) volume :=
    ((hpos.mono_set (Ioi_subset_Ioi hx)).const_mul (Complex.exp (-z * x) / (2 * z))).congr <|
      (ae_restrict_mem measurableSet_Ioi).mono fun _ hy ↦ by
        simp only [helmholtzKernel, abs_of_nonpos (sub_nonpos.2 (le_of_lt hy)), neg_sub]
        rw [exp_sub_factor]; ring
  rw [convKzR1, ← Ioc_union_Ioi_eq_Ioi hx, setIntegral_union Ioc_disjoint_Ioi_same
    measurableSet_Ioi h1 h2, ← integral_of_le hx, int_Kz_left hx,
    show ∫ y in Ioi x, helmholtzKernel z (x - y) * f y = (2 * z)⁻¹ * (Complex.exp (-z * x) *
        ∫ y in Ioi x, Complex.exp (z * y) * f y) by
      rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ hy ↦ by
        simp only [helmholtzKernel, abs_of_nonpos (sub_nonpos.2 (le_of_lt hy)), neg_sub]
        rw [exp_sub_factor]; ring]; ring
private theorem convKzR2_split_gen {L : ℝ} (hL : 0 < L) {z : ℂ} {f : ℝ → ℂ}
    (hf : IntegrableOn f (Ioo 0 L) volume) {x : ℝ} (hx : x ∈ Icc 0 L) :
    convKzR2 L z f x = (2 * z)⁻¹ *
      (Complex.exp (z * x) * (∫ y in (0 : ℝ)..x, Complex.exp (-z * y) * f y) +
       Complex.exp (-z * x) * (∫ y in x..L, Complex.exp (z * y) * f y)) := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).2 hf
  have hI (a b : ℝ) (ha : a ∈ uIcc 0 L) (hb : b ∈ uIcc 0 L) :
      IntervalIntegrable (fun y ↦ helmholtzKernel z (x - y) * f y) volume a b :=
    (hi.mono_set (uIcc_subset_uIcc ha hb)).continuousOn_mul
      (((cont_expK z).comp (continuous_const.sub continuous_id) |>.div_const _).continuousOn)
  rw [convKzR2, ← intervalIntegral.integral_add_adjacent_intervals
    (hI 0 x left_mem_uIcc (uIcc_of_le hL.le ▸ hx))
    (hI x L (uIcc_of_le hL.le ▸ hx) right_mem_uIcc), int_Kz_left hx.1,
    show ∫ y in x..L, helmholtzKernel z (x - y) * f y = (2 * z)⁻¹ * (Complex.exp (-z * x) *
        ∫ y in x..L, Complex.exp (z * y) * f y) by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ hy ↦ by
        rw [uIcc_of_le hx.2] at hy
        simp only [helmholtzKernel, abs_of_nonpos (sub_nonpos.2 hy.1), neg_sub]
        rw [exp_sub_factor]; ring]; ring
private theorem contOn_volt_Icc {z : ℂ} {f : ℝ → ℂ} {b : ℝ} (hb : 0 ≤ b)
    (hf : IntervalIntegrable f volume 0 b) : ContinuousOn (volterraExp z f) (Icc 0 b) :=
  ((cexp_cont z).continuousOn.mul (uIcc_of_le hb ▸
    intervalIntegral.continuousOn_primitive_interval'
      (hf.continuousOn_mul (cexp_cont (-z)).continuousOn) left_mem_uIcc)).congr
    fun _ _ ↦ int_volt_factor ..
private theorem contOn_Ici_of_Icc {g : ℝ → ℂ} (h : ∀ b ≥ 0, ContinuousOn g (Icc 0 b)) :
    ContinuousOn g (Ici 0) := fun x hx ↦
  ((h (x + 1) (by linarith [mem_Ici.1 hx])).continuousWithinAt
    ⟨mem_Ici.1 hx, (lt_add_one x).le⟩).mono_of_mem_nhdsWithin <|
    mem_nhdsWithin.2 ⟨Iio (x + 1), isOpen_Iio, lt_add_one x, fun _ hy ↦ ⟨hy.2, hy.1.le⟩⟩
private theorem convKzR1_split_c0 {z : ℂ} (hz : z.re < 0) (f₁ : L2R1) {t : ℝ} (ht : 0 ≤ t) :
    convKzR1 z f₁ t = (2 * z)⁻¹ *
      (Complex.exp (z * t) * (∫ y in (0 : ℝ)..t, Complex.exp (-z * y) * f₁ y) +
       Complex.exp (-z * t) * ((∫ y in Ioi (0 : ℝ), Complex.exp (z * y) * f₁ y) -
         ∫ y in (0 : ℝ)..t, Complex.exp (z * y) * f₁ y)) := by
  have hpos := intOn_cexp_L2R1 hz f₁
  rw [convKzR1_split_gen hpos (fun _ ↦ int_loc_L2R1 f₁) ht,
    eq_sub_of_add_eq' (int_Ioi_split hpos ht)]
private theorem convKzR2_split_c0 {L : ℝ} (hL : 0 < L) (z : ℂ) (f₂ : L2R2 L) {t : ℝ}
    (ht : t ∈ Icc 0 L) : convKzR2 L z f₂ t = (2 * z)⁻¹ *
      (Complex.exp (z * t) * (∫ y in (0 : ℝ)..t, Complex.exp (-z * y) * f₂ y) +
       Complex.exp (-z * t) * ((∫ y in (0 : ℝ)..L, Complex.exp (z * y) * f₂ y) -
         ∫ y in (0 : ℝ)..t, Complex.exp (z * y) * f₂ y)) := by
  have hp := ((intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).2 (intOn_L2R2 f₂)
    ).continuousOn_mul (cexp_cont z).continuousOn
  rw [convKzR2_split_gen hL (intOn_L2R2 f₂) ht, eq_sub_of_add_eq' <|
    intervalIntegral.integral_add_adjacent_intervals
      (hp.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hL.le ▸ ht)))
      (hp.mono_set (uIcc_subset_uIcc (uIcc_of_le hL.le ▸ ht) right_mem_uIcc))]

theorem continuousOn_convKzR1 (z : ℂ) (hz : z.re < 0) (f₁ : L2R1) :
    ContinuousOn (convKzR1 z f₁) (Ici 0) := contOn_Ici_of_Icc fun _ hb ↦
  contOn_helmholtz_split hb (int_loc_L2R1 f₁ hb) fun _ ht ↦ convKzR1_split_c0 hz f₁ ht.1
private theorem convH2R1_data (z : ℂ) (hz : z.re < 0) (f₁ : L2R1) :
    let u : L2R1 := convKzR1L2 z hz f₁
    let w : L2R1 := (-z) • u + (memLp_volterraExp_R1 z hz f₁).toLp (volterraExp z f₁)
    let f2 : L2R1 := (z ^ 2) • u + f₁
    HasWeakLineDerivOn volume edgeR1 u w 1 ∧ HasWeakLineDerivOn volume edgeR1 w f2 1 ∧
    ContinuousOn (fun x ↦ -z * convKzR1 z f₁ x + volterraExp z f₁ x) (Ici 0) := by
  intro u w f2
  have hpr (x : ℝ) (hx : 0 ≤ x) := helmholtz_prim_pair hz hx (int_loc_L2R1 f₁ hx)
    (fun _ ht ↦ convKzR1_split_c0 hz f₁ ht.1)
  have hw_ae := ae_smul_add (-z) (coeFn_convKzR1L2 z hz f₁)
    (memLp_volterraExp_R1 z hz f₁).coeFn_toLp
  have hf2_ae := ae_smul_add (z ^ 2) (coeFn_convKzR1L2 z hz f₁)
    (EventuallyEq.rfl (f := (f₁ : ℝ → ℂ)))
  have hloc (v : L2R1) {g : ℝ → ℂ} (hg : (v : ℝ → ℂ) =ᵐ[μR (Ioi 0)] g) (b : ℝ) :
      IntegrableOn g (Ioo 0 b) volume := ((Lp.memLp v).integrableOn_of_subset one_le_two
    Ioo_subset_Ioi_self (by simp)).congr
      (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hg)
  exact ⟨((wd_of_prim_Ioi (fun b _ ↦ hloc w hw_ae b) fun x hx ↦ (hpr x hx.le).1).congr_ae
      (coeFn_convKzR1L2 z hz f₁).symm).congr_ae_deriv hw_ae.symm,
    ((wd_of_prim_Ioi (fun b _ ↦ hloc f2 hf2_ae b) fun x hx ↦ (hpr x hx.le).2).congr_ae
      hw_ae.symm).congr_ae_deriv hf2_ae.symm,
    (continuousOn_const.mul (continuousOn_convKzR1 z hz f₁)).add <|
      contOn_Ici_of_Icc fun _ hb ↦ contOn_volt_Icc hb (int_loc_L2R1 f₁ hb)⟩
section H2R1
variable (z : ℂ) (hz : z.re < 0) (f₁ : L2R1)
include hz
/-- Lift of $K_z * f_1$ to $H^2(R_1)$. -/ def convH2R1 : H2R1 :=
  let d := convH2R1_data z hz f₁; mkTwoOfL2 (Ω := edgeR1) _ _ _ d.1 d.2.1
@[simp] theorem convH2R1_val : (convH2R1 z hz f₁).val = convKzR1L2 z hz f₁ := mkTwoOfL2_val ..
/-- Helmholtz equation $(\partial^2 - z^2)(K_z * f_1) = f_1$ in $L^2(R_1)$. -/
theorem convH2R1_iterDeriv_two :
    (convH2R1 z hz f₁).iterDeriv 2 = (z ^ 2) • convKzR1L2 z hz f₁ + f₁ :=
  mkTwoOfL2_iterDeriv_two ..
theorem convH2R1_toHmOne_contRep {x : ℝ} (hx : 0 ≤ x) :
    H1R1.contRep (EdgeHm.toHmOne edgeR1 (convH2R1 z hz f₁)) x = convKzR1 z f₁ x :=
  (H1R1.contRep_unique _ (continuousOn_convKzR1 z hz f₁)
    (by rw [EdgeHm.toHmOne_val, convH2R1_val]; exact coeFn_convKzR1L2 z hz f₁) hx).symm
theorem convH2R1_toHmOne_traceZero :
    H1R1.traceZero (EdgeHm.toHmOne edgeR1 (convH2R1 z hz f₁)) = betaOp z f₁ := by
  rw [H1R1.traceZero_eq_contRep_zero, convH2R1_toHmOne_contRep z hz f₁ le_rfl, convKzR1_zero]
/-- Left-Volterra derivative formula: $(K_z * f_1)' = -z K_z * f_1 + \int_0^x e^{z(x-y)} f_1$. -/
theorem convH2R1_derivHmOne_contRep_left {x : ℝ} (hx : 0 ≤ x) :
    H1R1.contRep (EdgeHm.derivHmOne edgeR1 (convH2R1 z hz f₁)) x =
      -z * convKzR1 z f₁ x + ∫ y in (0 : ℝ)..x, Complex.exp (z * ((x - y : ℝ) : ℂ)) * f₁ y :=
  (H1R1.contRep_unique _ (convH2R1_data z hz f₁).2.2 (by
    rw [EdgeHm.derivHmOne_val, show (convH2R1 z hz f₁).deriv = _ from mkTwoOfL2_deriv ..]
    exact ae_smul_add (-z) (coeFn_convKzR1L2 z hz f₁) (memLp_volterraExp_R1 z hz f₁).coeFn_toLp)
    hx).symm
theorem convH2R1_derivHmOne_contRep_right {x : ℝ} (hx : 0 ≤ x) :
    H1R1.contRep (EdgeHm.derivHmOne edgeR1 (convH2R1 z hz f₁)) x =
      z * convKzR1 z f₁ x - ∫ y in Ioi x, Complex.exp (z * ((y - x : ℝ) : ℂ)) * f₁ y := by
  have hz0 := z_ne_zero hz
  rw [convH2R1_derivHmOne_contRep_left z hz f₁ hx,
    convKzR1_split_gen (intOn_cexp_L2R1 hz f₁) (fun _ ↦ int_loc_L2R1 f₁) hx, int_volt_factor,
    show ∫ y in Ioi x, Complex.exp (z * ((y - x : ℝ) : ℂ)) * f₁ y =
        Complex.exp (-z * x) * ∫ y in Ioi x, Complex.exp (z * y) * f₁ y by
      rw [← MeasureTheory.integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [exp_sub_factor]; ring]
  field_simp; ring
theorem convH2R1_deriv_traceZero :
    H1R1.traceZero (EdgeHm.derivHmOne edgeR1 (convH2R1 z hz f₁)) = -z * betaOp z f₁ := by
  rw [H1R1.traceZero_eq_contRep_zero, convH2R1_derivHmOne_contRep_left z hz f₁ le_rfl,
    convKzR1_zero, intervalIntegral.integral_same, add_zero]
end H2R1

theorem continuousOn_convKzR2 {L : ℝ} (hL : 0 < L) (z : ℂ) (f₂ : L2R2 L) :
    ContinuousOn (convKzR2 L z f₂) (Icc 0 L) :=
  contOn_helmholtz_split hL.le ((intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).2
    (intOn_L2R2 f₂)) fun _ ht ↦ convKzR2_split_c0 hL z f₂ ht
private theorem convH2R2_data {L : ℝ} (hL : 0 < L) (z : ℂ) (hz : z.re < 0) (f₂ : L2R2 L) :
    let u : L2R2 L := convKzR2L2 hL z hz f₂
    let w : L2R2 L := (-z) • u + (memLp_volterraExp_R2 z hz f₂).toLp (volterraExp z f₂)
    let f2 : L2R2 L := (z ^ 2) • u + f₂
    HasWeakLineDerivOn volume (edgeR2 L) u w 1 ∧ HasWeakLineDerivOn volume (edgeR2 L) w f2 1 ∧
    ContinuousOn (fun x ↦ -z * convKzR2 L z f₂ x + volterraExp z f₂ x) (Icc 0 L) := by
  intro u w f2; have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).2 (intOn_L2R2 f₂)
  have hpr (x : ℝ) (hx : x ∈ Icc 0 L) := helmholtz_prim_pair hz hx.1
    (hi.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hL.le ▸ hx)))
    fun _ ht ↦ convKzR2_split_c0 hL z f₂ ⟨ht.1, ht.2.trans hx.2⟩
  have hw_ae := ae_smul_add (-z) (coeFn_convKzR2L2 hL z hz f₂)
    (memLp_volterraExp_R2 z hz f₂).coeFn_toLp
  have hf2_ae := ae_smul_add (z ^ 2) (coeFn_convKzR2L2 hL z hz f₂)
    (EventuallyEq.rfl (f := (f₂ : ℝ → ℂ)))
  exact ⟨((wd_of_prim_Ioo ((intOn_L2R2 w).congr hw_ae) fun x hx ↦
      (hpr x (Ioo_subset_Icc_self hx)).1).congr_ae (coeFn_convKzR2L2 hL z hz f₂).symm
    ).congr_ae_deriv hw_ae.symm,
    ((wd_of_prim_Ioo ((intOn_L2R2 f2).congr hf2_ae) fun x hx ↦
      (hpr x (Ioo_subset_Icc_self hx)).2).congr_ae hw_ae.symm).congr_ae_deriv hf2_ae.symm,
    (continuousOn_const.mul (continuousOn_convKzR2 hL z f₂)).add (contOn_volt_Icc hL.le hi)⟩
section H2R2
variable {L : ℝ} (hL : 0 < L) (z : ℂ) (hz : z.re < 0) (f₂ : L2R2 L)
include hL hz
/-- Lift of $K_z * f_2$ to $H^2(R_2)$. -/ def convH2R2 : H2R2 L :=
  let d := convH2R2_data hL z hz f₂; mkTwoOfL2 (Ω := edgeR2 L) _ _ _ d.1 d.2.1
@[simp] theorem convH2R2_val : (convH2R2 hL z hz f₂).val = convKzR2L2 hL z hz f₂ :=
  mkTwoOfL2_val ..
/-- Helmholtz equation $(\partial^2 - z^2)(K_z * f_2) = f_2$ in $L^2(R_2)$. -/
theorem convH2R2_iterDeriv_two :
    (convH2R2 hL z hz f₂).iterDeriv 2 = (z ^ 2) • convKzR2L2 hL z hz f₂ + f₂ :=
  mkTwoOfL2_iterDeriv_two ..
theorem convH2R2_toHmOne_contRep {x : ℝ} (hx : x ∈ Icc 0 L) :
    H1R2.contRep (EdgeHm.toHmOne (edgeR2 L) (convH2R2 hL z hz f₂)) x = convKzR2 L z f₂ x :=
  (H1R2.contRep_unique hL _ (continuousOn_convKzR2 hL z f₂)
    (by rw [EdgeHm.toHmOne_val, convH2R2_val]; exact coeFn_convKzR2L2 hL z hz f₂) hx).symm
theorem convH2R2_toHmOne_traceZero :
    H1R2.traceZero (EdgeHm.toHmOne (edgeR2 L) (convH2R2 hL z hz f₂)) = gammaPlus L z f₂ := by
  rw [H1R2.traceZero_eq_contRep_zero, convH2R2_toHmOne_contRep hL z hz f₂ ⟨le_rfl, hL.le⟩,
    convKzR2_zero hL.le]
theorem convH2R2_toHmOne_traceL :
    H1R2.traceL (EdgeHm.toHmOne (edgeR2 L) (convH2R2 hL z hz f₂)) =
      Complex.exp (z * L) * gammaMinus L z f₂ := by
  rw [H1R2.traceL_eq_contRep_L, convH2R2_toHmOne_contRep hL z hz f₂ ⟨hL.le, le_rfl⟩,
    convKzR2_L hL.le]
theorem convH2R2_derivHmOne_contRep_left {x : ℝ} (hx : x ∈ Icc 0 L) :
    H1R2.contRep (EdgeHm.derivHmOne (edgeR2 L) (convH2R2 hL z hz f₂)) x =
      -z * convKzR2 L z f₂ x + ∫ y in (0 : ℝ)..x, Complex.exp (z * ((x - y : ℝ) : ℂ)) * f₂ y :=
  (H1R2.contRep_unique hL _ (convH2R2_data hL z hz f₂).2.2 (by
    rw [EdgeHm.derivHmOne_val, show (convH2R2 hL z hz f₂).deriv = _ from mkTwoOfL2_deriv ..]
    exact ae_smul_add (-z) (coeFn_convKzR2L2 hL z hz f₂)
      (memLp_volterraExp_R2 z hz f₂).coeFn_toLp) hx).symm
/-- Right-tail derivative: $(K_z * f_2)'(x) = z K_z * f_2(x) - \int_x^L e^{z(y-x)} f_2$. -/
theorem convH2R2_derivHmOne_contRep_right {x : ℝ} (hx : x ∈ Icc 0 L) :
    H1R2.contRep (EdgeHm.derivHmOne (edgeR2 L) (convH2R2 hL z hz f₂)) x =
      z * convKzR2 L z f₂ x - ∫ y in x..L, Complex.exp (z * ((y - x : ℝ) : ℂ)) * f₂ y := by
  have hz0 := z_ne_zero hz
  rw [convH2R2_derivHmOne_contRep_left hL z hz f₂ hx, convKzR2_split_gen hL (intOn_L2R2 f₂) hx,
    int_volt_factor, show ∫ y in x..L, Complex.exp (z * ((y - x : ℝ) : ℂ)) * f₂ y =
        Complex.exp (-z * x) * ∫ y in x..L, Complex.exp (z * y) * f₂ y by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by rw [exp_sub_factor]; ring]
  field_simp; ring
theorem convH2R2_deriv_traceZero :
    H1R2.traceZero (EdgeHm.derivHmOne (edgeR2 L) (convH2R2 hL z hz f₂)) =
      -z * gammaPlus L z f₂ := by
  rw [H1R2.traceZero_eq_contRep_zero, convH2R2_derivHmOne_contRep_left hL z hz f₂ ⟨le_rfl, hL.le⟩,
    convKzR2_zero hL.le, intervalIntegral.integral_same, add_zero]
theorem convH2R2_deriv_traceL :
    H1R2.traceL (EdgeHm.derivHmOne (edgeR2 L) (convH2R2 hL z hz f₂)) =
      z * Complex.exp (z * L) * gammaMinus L z f₂ := by
  rw [H1R2.traceL_eq_contRep_L, convH2R2_derivHmOne_contRep_right hL z hz f₂ ⟨hL.le, le_rfl⟩,
    convKzR2_L hL.le, intervalIntegral.integral_same, sub_zero, mul_assoc]
end H2R2
/-- Counterexample refuting the mismatched-edge right-tail derivative formula on $R_2$. -/
theorem lemma6_2_eq63_literal_false :
    ¬ ∀ {L : ℝ} (hL : 0 < L) (z : ℂ) (hz : z.re < 0) (f₁ : L2R1) (f₂ : L2R2 L) {x : ℝ}
      (_hx : x ∈ Icc 0 L),
      H1R2.contRep (EdgeHm.derivHmOne (edgeR2 L) (convH2R2 hL z hz f₂)) x =
        z * convKzR2 L z f₂ x - ∫ y in x..L, Complex.exp (z * ((x - y : ℝ) : ℂ)) * f₁ y := by
  intro h
  have h1c : MemLp (fun _ : ℝ ↦ (1 : ℂ)) 2 (μR (Ioo (0 : ℝ) 1)) := by
    have : Fact (volume (Ioo (0 : ℝ) 1) < ⊤) := ⟨by simp⟩; exact memLp_const 1
  let f₂ : L2R2 1 := h1c.toLp (fun _ ↦ 1)
  have h0 := h (L := 1) zero_lt_one (-1) (by simp) 0 f₂ (x := 0) ⟨le_rfl, zero_le_one⟩
  have hzero : ∫ y in (0 : ℝ)..1, Complex.exp ((-1 : ℂ) * ((0 - y : ℝ) : ℂ)) *
      ((0 : L2R1) : ℝ → ℂ) y = 0 := by
    rw [integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact (MeasureTheory.integral_congr_ae <| (ae_restrict_of_ae_restrict_of_subset
      Ioo_subset_Ioi_self (Lp.coeFn_zero ℂ 2 (μR (Ioi 0)))).mono fun _ hy ↦ by
        rw [hy, Pi.zero_apply, mul_zero]).trans (MeasureTheory.integral_zero _ _)
  rw [← H1R2.traceZero_eq_contRep_zero, convH2R2_deriv_traceZero, convKzR2_zero zero_le_one,
    hzero] at h0
  have hg : gammaPlus 1 (-1) f₂ = ((Real.exp (-1) - 1) / 2 : ℝ) := by
    rw [gammaPlus, integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      MeasureTheory.integral_congr_ae (h1c.coeFn_toLp.mono fun _ hy ↦ by
        rw [hy, mul_one, show Complex.exp ((-1 : ℂ) * _) / (2 * (-1 : ℂ)) =
          ((Real.exp (-_) / (-2) : ℝ) : ℂ) by simp [Complex.ofReal_exp]; ring]),
      ← integral_Ioc_eq_integral_Ioo, ← integral_of_le zero_le_one,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_div,
      intervalIntegral.integral_comp_neg Real.exp, integral_exp]; simp; ring
  have hre := congrArg Complex.re (show gammaPlus 1 (-1) f₂ = 0 by linear_combination h0 / 2)
  rw [hg, Complex.ofReal_re, Complex.zero_re] at hre
  linarith [Real.exp_lt_one_iff.2 (by norm_num : (-1 : ℝ) < 0)]

/-! ### 4. Appendix Lemma 6.3: $\dot{H}^1$ IBP Identities `(6.4)–(6.10)` & Errata -/
private theorem ibp_cexp_interval {w : ℂ} {a b : ℝ} (hab : a ≤ b) {f f' : ℝ → ℂ}
    (hf' : IntervalIntegrable f' volume a b)
    (hprim : ∀ t ∈ Icc a b, f t = f a + ∫ s in a..t, f' s) :
    ∫ t in a..b, Complex.exp (w * t) * f' t = Complex.exp (w * b) * f b -
      Complex.exp (w * a) * f a - w * ∫ t in a..b, Complex.exp (w * t) * f t := by
  have hp := integral_cexp_mul_prim (w := w) (c := f a) hab hf'
  have hf_int : IntervalIntegrable (fun t ↦ Complex.exp (w * t) * f t) volume a b :=
    ((cexp_cont w).continuousOn.mul ((continuousOn_const.add
      (intervalIntegral.continuousOn_primitive_interval' hf' left_mem_uIcc)).congr
        fun t ht ↦ hprim t (uIcc_of_le hab ▸ ht))).intervalIntegrable
  have h1 := intervalIntegral.integral_add (hf_int.const_mul w)
    (hf'.continuousOn_mul (cexp_cont w).continuousOn)
  rw [intervalIntegral.integral_const_mul, show ∫ t in a..b,
      (w * (Complex.exp (w * t) * f t) + Complex.exp (w * t) * f' t) =
      Complex.exp (w * b) * f b - Complex.exp (w * a) * f a by
    rw [hprim b ⟨hab, le_rfl⟩, ← hp]
    exact intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hab] at ht; rw [hprim t ht]; ring] at h1
  linear_combination -h1
private theorem dotH1R1_exp_bound {z : ℂ} (hz : z.re < 0) (f₁ : DotH1R1) {y : ℝ} (hy : 0 ≤ y) :
    ‖Complex.exp (z * y) * f₁.contRep y‖ ≤
      (‖f₁.traceZero‖ + ‖f₁.deriv‖ + (2 / (-z.re)) * ‖f₁.deriv‖) * Real.exp (z.re / 2 * y) := by
  have h1 := f₁.norm_contRep_sub_le le_rfl hy; rw [sub_zero, ← DotH1R1.traceZero_apply] at h1
  have hsq : Real.sqrt y ≤ 1 + y := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have hnb : ‖f₁.contRep y‖ ≤ ‖f₁.traceZero‖ + (1 + y) * ‖f₁.deriv‖ := by
    have htri := norm_add_le (f₁.contRep y - f₁.contRep 0) (f₁.contRep 0)
    rw [sub_add_cancel, ← DotH1R1.traceZero_apply] at htri; nlinarith [norm_nonneg f₁.deriv]
  have he1 : Real.exp (z.re * y) ≤ Real.exp (z.re / 2 * y) := Real.exp_le_exp.2 (by nlinarith)
  have he2 : y * Real.exp (z.re * y) ≤ (2 / (-z.re)) * Real.exp (z.re / 2 * y) := by
    have hb := mul_le_mul_of_nonneg_right (show (-z.re / 2) * y ≤ Real.exp ((-z.re / 2) * y) by
      linarith [Real.add_one_le_exp ((-z.re / 2) * y)]) (Real.exp_pos (z.re * y)).le
    rw [← Real.exp_add, show (-z.re / 2) * y + z.re * y = z.re / 2 * y by ring] at hb
    have hpos : 0 < -z.re := by linarith
    have hc := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2 / (-z.re))
    have : 2 / (-z.re) * ((-z.re / 2) * y * Real.exp (z.re * y)) = y * Real.exp (z.re * y) := by
      have := hz.ne; field_simp
    linarith
  rw [norm_mul, Complex.norm_exp, show (z * ↑y).re = z.re * y by simp [Complex.mul_re]]
  nlinarith [Real.exp_pos (z.re * y), norm_nonneg f₁.traceZero, norm_nonneg f₁.deriv]
theorem integrableOn_cexp_mul_dotH1R1 (z : ℂ) (hz : z.re < 0) (f₁ : DotH1R1) :
    IntegrableOn (fun y : ℝ ↦ Complex.exp (z * y) * f₁.contRep y) (Ioi 0) volume :=
  ((integrableOn_exp_mul_Ioi (by linarith : z.re / 2 < 0) 0).const_mul _).mono'
    (((cexp_cont z).continuousOn.mul (f₁.continuousOn_contRep.mono Ioi_subset_Ici_self)
      ).aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hy ↦
      dotH1R1_exp_bound hz f₁ (mem_Ioi.1 hy).le)
theorem tendsto_cexp_mul_dotH1R1_atTop (z : ℂ) (hz : z.re < 0) (f₁ : DotH1R1) :
    Tendsto (fun y : ℝ ↦ Complex.exp (z * y) * f₁.contRep y) atTop (nhds 0) :=
  tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ hy ↦ dotH1R1_exp_bound hz f₁ hy)
    (by simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp <|
      Tendsto.const_mul_atTop_of_neg (by linarith : z.re / 2 < 0) tendsto_id))
private theorem ibp_dotH1R1_interval {w : ℂ} (f₁ : DotH1R1) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, Complex.exp (w * t) * f₁.deriv t = Complex.exp (w * b) * f₁.contRep b -
      Complex.exp (w * a) * f₁.contRep a - w * ∫ t in a..b, Complex.exp (w * t) * f₁.contRep t :=
  ibp_cexp_interval hab ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 <|
    (Lp.memLp f₁.deriv).integrableOn_of_subset one_le_two
      (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha)) (by simp))
    fun _ ht ↦ eq_add_of_sub_eq' (f₁.contRep_sub_contRep ha (ha.trans ht.1))
private theorem ibp_dotH1R1_Ioi {z : ℂ} (hz : z.re < 0) (f₁ : DotH1R1) {a : ℝ} (ha : 0 ≤ a) :
    ∫ t in Ioi a, Complex.exp (z * t) * f₁.deriv t = -Complex.exp (z * a) * f₁.contRep a -
      z * ∫ t in Ioi a, Complex.exp (z * t) * f₁.contRep t := by
  have ht2 := ((tendsto_cexp_mul_dotH1R1_atTop z hz f₁).sub
    (tendsto_const_nhds (x := Complex.exp (z * a) * f₁.contRep a))).sub
      ((tendsto_const_nhds (x := z)).mul (intervalIntegral_tendsto_integral_Ioi a
        ((integrableOn_cexp_mul_dotH1R1 z hz f₁).mono_set (Ioi_subset_Ioi ha)) tendsto_id))
  exact (tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi a
    ((intOn_cexp_L2R1 hz f₁.deriv).mono_set (Ioi_subset_Ioi ha)) tendsto_id)
    (ht2.congr' ((eventually_ge_atTop a).mono fun _ hab ↦
      (ibp_dotH1R1_interval f₁ ha hab).symm))).trans (by ring)
private theorem ibp_dotH1R2_interval {L : ℝ} (hL : 0 < L) {w : ℂ} (f₂ : DotH1R2 L) {a b : ℝ}
    (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) (hab : a ≤ b) :
    ∫ t in a..b, Complex.exp (w * t) * f₂.deriv t = Complex.exp (w * b) * f₂.contRep b -
      Complex.exp (w * a) * f₂.contRep a - w * ∫ t in a..b, Complex.exp (w * t) * f₂.contRep t :=
  ibp_cexp_interval hab ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 <|
    (Lp.memLp f₂.deriv).integrableOn_of_subset one_le_two (Ioo_subset_Ioo ha.1 hb.2) (by simp))
    fun _ ht ↦ eq_add_of_sub_eq' (f₂.contRep_sub_contRep hL ha ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩)
private theorem hasDerivWithinAt_prim_Ici {g : ℝ → ℂ} (hg : ContinuousOn g (Ici 0)) {x : ℝ}
    (hx : 0 ≤ x) : HasDerivWithinAt (fun t ↦ ∫ y in (0 : ℝ)..t, g y) (g x) (Ici 0) x := by
  have hx1 : x ∈ Icc (0 : ℝ) (x + 1) := ⟨hx, (lt_add_one x).le⟩
  have : Fact (x ∈ Icc (0 : ℝ) (x + 1)) := ⟨hx1⟩
  have h1 : HasDerivWithinAt (fun t ↦ ∫ y in (0 : ℝ)..t, g y) (g x) (Icc 0 (x + 1)) x :=
    intervalIntegral.integral_hasDerivWithinAt_right
      (hg.mono (uIcc_of_le hx ▸ Icc_subset_Ici_self)).intervalIntegrable
      ((hg.mono Icc_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x)
      ((hg.mono Icc_subset_Ici_self) x hx1)
  exact h1.mono_of_mem_nhdsWithin <|
    mem_nhdsWithin.2 ⟨Iio (x + 1), isOpen_Iio, lt_add_one x, fun _ h ↦ ⟨h.2, h.1.le⟩⟩
private theorem convKzR1_split_deriv {z : ℂ} (hz : z.re < 0) (f₁ : DotH1R1) {x : ℝ} (hx : 0 ≤ x) :
    convKzR1 z f₁.deriv x = (2 * z)⁻¹ *
      (Complex.exp (z * x) * (∫ y in (0 : ℝ)..x, Complex.exp (-z * y) * f₁.deriv y) +
       Complex.exp (-z * x) * (∫ y in Ioi x, Complex.exp (z * y) * f₁.deriv y)) :=
  convKzR1_split_gen (intOn_cexp_L2R1 hz f₁.deriv) (fun _ ↦ int_loc_L2R1 f₁.deriv) hx
private theorem convKzR2_split_deriv {L : ℝ} (hL : 0 < L) {z : ℂ} (f₂ : DotH1R2 L) {x : ℝ}
    (hx : x ∈ Icc 0 L) : convKzR2 L z f₂.deriv x = (2 * z)⁻¹ *
      (Complex.exp (z * x) * (∫ y in (0 : ℝ)..x, Complex.exp (-z * y) * f₂.deriv y) +
       Complex.exp (-z * x) * (∫ y in x..L, Complex.exp (z * y) * f₂.deriv y)) :=
  convKzR2_split_gen hL (z := z) (intOn_L2R2 f₂.deriv) hx
private theorem dotH1R1_loc_int (f₁ : DotH1R1) (t : ℝ) (ht : 0 ≤ t) :
    IntervalIntegrable f₁.contRep volume 0 t :=
  (f₁.continuousOn_contRep.mono (uIcc_of_le ht ▸ Icc_subset_Ici_self)).intervalIntegrable

/-- Derivative of $K_z * f_1$ within $[0, \infty)$ for $f_1 \in \dot{H}^1(R_1)$. -/
theorem hasDerivWithinAt_convKzR1_dotH1R1 (z : ℂ) (hz : z.re < 0) (f₁ : DotH1R1) {x : ℝ}
    (hx : 0 ≤ x) :
    HasDerivWithinAt (convKzR1 z f₁.contRep)
      (convKzR1 z f₁.deriv x + (f₁.traceZero / (2 * z)) * Complex.exp (z * x)) (Ici 0) x := by
  have hpos := integrableOn_cexp_mul_dotH1R1 z hz f₁
  have hB : HasDerivWithinAt (fun t : ℝ ↦ ∫ y : ℝ in Ioi t, Complex.exp (z * y) * f₁.contRep y)
      (-(Complex.exp (z * x) * f₁.contRep x)) (Ici 0) x := by
    have h1 := (hasDerivWithinAt_const x (Ici (0 : ℝ))
      (∫ y : ℝ in Ioi (0 : ℝ), Complex.exp (z * y) * f₁.contRep y)).sub
      (hasDerivWithinAt_prim_Ici ((cexp_cont z).continuousOn.mul f₁.continuousOn_contRep) hx)
    simpa only [zero_sub, Pi.mul_apply] using h1.congr
      (fun _ ht ↦ eq_sub_of_add_eq' (int_Ioi_split hpos ht))
      (eq_sub_of_add_eq' (int_Ioi_split hpos hx))
  refine (((((hasDerivAt_cexp_mul z x).hasDerivWithinAt.mul (hasDerivWithinAt_prim_Ici
    ((cexp_cont (-z)).continuousOn.mul f₁.continuousOn_contRep) hx)).add
    ((hasDerivAt_cexp_mul (-z) x).hasDerivWithinAt.mul hB)).const_mul (2 * z)⁻¹).congr
    (fun _ ht ↦ convKzR1_split_gen hpos (dotH1R1_loc_int f₁) ht)
    (convKzR1_split_gen hpos (dotH1R1_loc_int f₁) hx)).congr_deriv ?_
  have hz0 := z_ne_zero hz
  rw [convKzR1_split_deriv hz f₁ hx, ibp_dotH1R1_interval (w := -z) f₁ le_rfl hx,
    ibp_dotH1R1_Ioi hz f₁ hx]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, DotH1R1.traceZero_apply,
    Pi.mul_apply, neg_mul]; field_simp; ring
/-- Interior derivative of $K_z * f_1$ on $R_1$ for $f_1 \in \dot{H}^1(R_1)$. -/
theorem hasDerivAt_convKzR1_dotH1R1 (z : ℂ) (hz : z.re < 0) (f₁ : DotH1R1) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (convKzR1 z f₁.contRep)
      (convKzR1 z f₁.deriv x + (f₁.traceZero / (2 * z)) * Complex.exp (z * x)) x :=
  (hasDerivWithinAt_convKzR1_dotH1R1 z hz f₁ hx.le).hasDerivAt (Ici_mem_nhds hx)
/-- Helmholtz–Volterra integration-by-parts identity on $R_1$ for $\dot{H}^1(R_1)$. -/
theorem helmholtz_identity_R1 (z : ℂ) (hz : z.re < 0) (f₁ : DotH1R1) {x : ℝ} (hx : 0 ≤ x) :
    f₁.contRep x + z ^ 2 * convKzR1 z f₁.contRep x =
      -z * convKzR1 z f₁.deriv x + (f₁.traceZero / 2) * Complex.exp (z * x) +
        ∫ y in (0 : ℝ)..x, Complex.exp (z * ((x - y : ℝ) : ℂ)) * f₁.deriv y := by
  have hz0 := z_ne_zero hz
  rw [convKzR1_split_gen (integrableOn_cexp_mul_dotH1R1 z hz f₁) (dotH1R1_loc_int f₁) hx,
    convKzR1_split_deriv hz f₁ hx, int_volt_factor,
    ibp_dotH1R1_interval (w := -z) f₁ le_rfl hx, ibp_dotH1R1_Ioi hz f₁ hx]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, DotH1R1.traceZero_apply,
    neg_mul]; field_simp; linear_combination -2 * f₁.contRep x * cexp_cancel (z * x)
/-- Convolution–derivative identity for $K_z * f_2'$ on $R_2$ with periodic trace. -/
theorem convKzR2_deriv_eq {L : ℝ} (hL : 0 < L) (z : ℂ) (hz : z.re < 0) (f₂ : DotH1R2 L)
    (h0L : DotH1R2.traceZero L f₂ = DotH1R2.traceL L f₂) {x : ℝ} (hx : x ∈ Icc 0 L) :
    convKzR2 L z f₂.deriv x =
      (Complex.exp (L * z) * Complex.exp (-z * x) - Complex.exp (z * x)) *
          (DotH1R2.traceZero L f₂ / (2 * z)) -
        z * convKzR2 L z f₂.contRep x +
        ∫ y in (0 : ℝ)..x, Complex.exp (z * ((x - y : ℝ) : ℂ)) * f₂.contRep y := by
  have hz0 := z_ne_zero hz
  have hfL : f₂.contRep L = f₂.contRep 0 := by
    simpa only [DotH1R2.traceZero_apply, DotH1R2.traceL_apply] using h0L.symm
  rw [convKzR2_split_gen hL ((f₂.continuousOn_contRep hL).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self) hx, convKzR2_split_deriv hL f₂ hx, int_volt_factor,
    ibp_dotH1R2_interval hL (w := -z) f₂ ⟨le_rfl, hL.le⟩ hx hx.1,
    ibp_dotH1R2_interval hL (w := z) f₂ hx ⟨hL.le, le_rfl⟩ hx.2, hfL]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, DotH1R2.traceZero_apply,
    mul_comm (L : ℂ) z]; field_simp; ring
/-- Helmholtz–Volterra integration-by-parts identity on $R_2$ for $\dot{H}^1(R_2)$. -/
theorem helmholtz_identity_R2 {L : ℝ} (hL : 0 < L) (z : ℂ) (hz : z.re < 0) (f₂ : DotH1R2 L)
    (h0L : DotH1R2.traceZero L f₂ = DotH1R2.traceL L f₂) {x : ℝ} (hx : x ∈ Icc 0 L) :
    f₂.contRep x + z ^ 2 * convKzR2 L z f₂.contRep x =
      -z * convKzR2 L z f₂.deriv x +
        (DotH1R2.traceZero L f₂ / 2) *
          (Complex.exp (z * x) + Complex.exp (L * z) * Complex.exp (-z * x)) +
        ∫ y in (0 : ℝ)..x, Complex.exp (z * ((x - y : ℝ) : ℂ)) * f₂.deriv y := by
  have hz0 := z_ne_zero hz
  rw [convKzR2_deriv_eq hL z hz f₂ h0L hx, int_volt_factor, int_volt_factor,
    ibp_dotH1R2_interval hL (w := -z) f₂ ⟨le_rfl, hL.le⟩ hx hx.1]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, DotH1R2.traceZero_apply,
    neg_mul]; field_simp; linear_combination -2 * f₂.contRep x * cexp_cancel (z * x)
private theorem ibp_dotH1R2_0L {L : ℝ} (hL : 0 < L) (w : ℂ) (f₂ : DotH1R2 L)
    (h0L : DotH1R2.traceZero L f₂ = DotH1R2.traceL L f₂) :
    ∫ t in (0 : ℝ)..L, Complex.exp (w * t) * f₂.deriv t =
      (Complex.exp (w * L) - 1) * DotH1R2.traceZero L f₂ -
        w * ∫ t in (0 : ℝ)..L, Complex.exp (w * t) * f₂.contRep t := by
  have h := ibp_dotH1R2_interval hL (w := w) f₂ ⟨le_rfl, hL.le⟩ ⟨hL.le, le_rfl⟩ hL.le
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
    show f₂.contRep L = f₂.contRep 0 by
      simpa only [DotH1R2.traceZero_apply, DotH1R2.traceL_apply] using h0L.symm] at h
  rw [DotH1R2.traceZero_apply]; linear_combination h
/-- Integration-by-parts identity for $\gamma_+(z f_2)$ on $R_2$. -/
theorem gammaPlus_smul_eq {L : ℝ} (hL : 0 < L) (z : ℂ) (f₂ : DotH1R2 L)
    (h0L : DotH1R2.traceZero L f₂ = DotH1R2.traceL L f₂) :
    gammaPlus L z (z • f₂.contRep) =
      ((Complex.exp (L * z) - 1) / (2 * z)) * DotH1R2.traceZero L f₂ -
        gammaPlus L z f₂.deriv := by
  rcases eq_or_ne z 0 with rfl | hz0; · simp [gammaPlus]
  have h := ibp_dotH1R2_0L hL z f₂ h0L
  rw [gammaPlus_smul]
  simp only [gammaPlus, div_mul_eq_mul_div, intervalIntegral.integral_div,
    mul_comm (L : ℂ) z]; field_simp; linear_combination h
/-- Integration-by-parts identity for $\gamma_-(z f_2)$ on $R_2$. -/
theorem gammaMinus_smul_eq {L : ℝ} (hL : 0 < L) (z : ℂ) (f₂ : DotH1R2 L)
    (h0L : DotH1R2.traceZero L f₂ = DotH1R2.traceL L f₂) :
    gammaMinus L z (z • f₂.contRep) =
      ((1 - Complex.exp (-(L * z))) / (2 * z)) * DotH1R2.traceZero L f₂ +
        gammaMinus L z f₂.deriv := by
  rcases eq_or_ne z 0 with rfl | hz0; · simp [gammaMinus]
  have h := ibp_dotH1R2_0L hL (-z) f₂ h0L
  rw [gammaMinus_smul]
  simp only [gammaMinus, div_mul_eq_mul_div, intervalIntegral.integral_div,
    neg_mul, mul_comm (L : ℂ) z] at h ⊢; field_simp; linear_combination -h
/-- Integration-by-parts identity for $\beta(z f_1)$ on $R_1$. -/
theorem betaOp_smul_eq (z : ℂ) (hz : z.re < 0) (f₁ : DotH1R1) :
    betaOp z (z • f₁.contRep) = -(f₁.traceZero / (2 * z)) - betaOp z f₁.deriv := by
  have hz0 := z_ne_zero hz; have h := ibp_dotH1R1_Ioi hz f₁ le_rfl
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_mul, one_mul] at h
  have hb (g : ℝ → ℂ) :
      betaOp z g = (∫ y in Ioi (0 : ℝ), Complex.exp (z * y) * g y) / (2 * z) := by
    rw [betaOp, ← MeasureTheory.integral_div]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ hy ↦ by
      simp [helmholtzKernel, abs_of_pos hy, div_mul_eq_mul_div]
  rw [betaOp_smul, hb, hb, DotH1R1.traceZero_apply]; field_simp; linear_combination h
/-- Counterexample refuting the minus-sign boundary term in the derivative of $K_z * f_1$. -/
theorem lemma6_3_eq64_literal_false :
    ¬ ∀ (z : ℂ) (_hz : z.re < 0) (f₁ : DotH1R1) {x : ℝ} (_hx : 0 < x),
      HasDerivAt (convKzR1 z f₁.contRep)
        (convKzR1 z f₁.deriv x - (f₁.traceZero / (2 * z)) * Complex.exp (z * x)) x := by
  intro h; let f₁ : DotH1R1 := H1R1.toDotH1 (H1R1.exp (-1) (by simp))
  have h1 := (hasDerivAt_convKzR1_dotH1R1 (-1) (by simp) f₁ zero_lt_one).unique
    (h (-1) (by simp) f₁ zero_lt_one)
  rw [show f₁.traceZero = 1 from H1R1.exp_traceZero (-1) (by simp)] at h1
  exact Complex.exp_ne_zero ((-1 : ℂ) * (1 : ℝ)) (by linear_combination -h1)
/-- Counterexample refuting the misplaced-$z$ Helmholtz–Volterra identity on $R_1$. -/
theorem lemma6_3_eq65_literal_false :
    ¬ ∀ (z : ℂ) (_hz : z.re < 0) (f₁ : DotH1R1) {x : ℝ} (_hx : 0 ≤ x),
      f₁.contRep x + z ^ 2 * convKzR1 z f₁.contRep x =
        -convKzR1 z f₁.deriv x + (f₁.traceZero / 2) * Complex.exp (z * x) +
          z * ∫ y in (0 : ℝ)..x, expKernel z (x - y) * f₁.deriv y := by
  intro h; let e1 := H1R1.exp (-1) (by simp); let f₁ : DotH1R1 := H1R1.toDotH1 e1
  have h0 := (helmholtz_identity_R1 (-1) (by simp) f₁ le_rfl).symm.trans
    (h (-1) (by simp) f₁ le_rfl)
  simp only [intervalIntegral.integral_same, add_zero, mul_zero, convKzR1_zero] at h0
  have hae : (f₁.deriv : ℝ → ℂ) =ᵐ[μR (Ioi 0)] ((-1 : ℂ) • f₁.contRep) := by
    rw [show f₁.deriv = (-1 : ℂ) • e1.val by simp [f₁, e1]]
    exact ((Lp.coeFn_smul (-1 : ℂ) e1.val).and e1.ae_eq_contRep).mono fun _ ⟨h1y, h2y⟩ ↦ by
      rw [h1y, Pi.smul_apply, h2y]; rfl
  have hbm := betaOp_smul_eq (-1) (by simp) f₁
  rw [← betaOp_congr_ae hae, show f₁.traceZero = 1 from H1R1.exp_traceZero (-1) (by simp)] at hbm
  rw [show betaOp (-1) f₁.deriv = 1 / 4 by linear_combination hbm / 2] at h0; norm_num at h0
/-- Counterexample refuting the duplicated-boundary Helmholtz–Volterra identity on $R_2$. -/
theorem lemma6_3_eq66_literal_false :
    ¬ ∀ {L : ℝ} (_hL : 0 < L) (z : ℂ) (_hz : z.re < 0) (f₂ : DotH1R2 L)
      (_h0L : DotH1R2.traceZero L f₂ = DotH1R2.traceL L f₂) {x : ℝ} (_hx : x ∈ Icc 0 L),
      f₂.contRep x + z ^ 2 * convKzR2 L z f₂.contRep x =
        -convKzR2 L z f₂.deriv x + (DotH1R2.traceZero L f₂ / 2) * Complex.exp (z * x) +
          z * (∫ y in (0 : ℝ)..x, expKernel z (x - y) * f₂.deriv y) +
          (DotH1R2.traceZero L f₂ / 2) *
            (Complex.exp (z * x) + Complex.exp (L * z) * Complex.exp (-z * x)) := by
  intro h
  let f₂ : DotH1R2 1 :=
    H1R2.toDotH1 1 (H1R2.ofContDiffOn zero_lt_one (contDiffOn_const (c := (1 : ℂ))))
  have hf2 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : f₂.contRep t = 1 :=
    H1R2.ofContDiffOn_contRep zero_lt_one (contDiffOn_const (c := (1 : ℂ))) ht
  have h0L : DotH1R2.traceZero 1 f₂ = DotH1R2.traceL 1 f₂ := by
    simp [hf2 0 ⟨le_rfl, zero_le_one⟩, hf2 1 ⟨zero_le_one, le_rfl⟩]
  have hd0 : (f₂.deriv : ℝ → ℂ) =ᵐ[μR (Ioo 0 1)] 0 := by
    rw [show f₂.deriv = 0 from Lp.ext <| weakLineDerivOn_unique
      (f₂.hasWeakLineDerivOn_contRep zero_lt_one) <|
      ((hasWeakLineDerivOn_const (μ := volume) (Ω := edgeR2 1) (v := (1 : ℝ)) (1 : ℂ)).congr_ae <|
        (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ (hf2 t (Ioo_subset_Icc_self ht)).symm
      ).congr_ae_deriv (Lp.coeFn_zero ℂ 2 _).symm]
    exact Lp.coeFn_zero ℂ 2 _
  have h0 := (helmholtz_identity_R2 zero_lt_one (-1) (by simp) f₂ h0L
    (x := 0) ⟨le_rfl, zero_le_one⟩).symm.trans
    (h zero_lt_one (-1) (by simp) f₂ h0L (x := 0) ⟨le_rfl, zero_le_one⟩)
  rw [convKzR2_congr_ae zero_le_one hd0] at h0
  simp only [convKzR2, Pi.zero_apply, mul_zero, intervalIntegral.integral_zero,
    intervalIntegral.integral_same, DotH1R2.traceZero_apply, hf2 0 ⟨le_rfl, zero_le_one⟩,
    Complex.ofReal_zero, Complex.exp_zero, add_zero, mul_one, neg_zero] at h0
  have : (1 / 2 : ℂ) = 0 := by linear_combination -h0
  norm_num at this

end Papers.arxiv_2404_18295
