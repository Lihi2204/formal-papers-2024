module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergő Nemes, "Asymptotic expansions for the
   generalised trigonometric integral and its zeros", arXiv:2412.19174,
   https://arxiv.org/abs/2412.19174, DOI: https://doi.org/10.1016/j.jmaa.2025.129463. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.GeneralizedTrigIntegral
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Complex.SlitPlane

/-!
# Section 1 Definitions, Basic Identities, and Fresnel Bridges

Core Section 1 definitions and identities of Gergő Nemes, *Asymptotic expansions for the
generalised trigonometric integral and its zeros*, `arXiv:2412.19174`: `tiSheet`/`ti`,
`modulusSqSheet`/`modulusSq`/`modulus`, `basicTerminantSheet`/`basicTerminant`, `sectorFactor`,
and Section 5 Fresnel integral bridges.

## Main declarations

- `tiSheet`, `ti`: generalised trigonometric integral (`paper.tex:52-74, 88, 207`), monodromy,
  derivatives, oscillatory integral `ti_integral_rep`, and `a = 1`.
- `ti_plus_counterexample`: counterexample (`a = 0, x = 1, α = 1/2`) showing the sign typo
  `\cos(t + \pi\alpha)` at `paper.tex:70` (true integrand: `\cos(t - \pi\alpha)`).
- `modulusSqSheet`, `modulusSq`, `modulus`: modulus functions (`paper.tex:116, 151-154`),
  positivity for `a < 1`, and holomorphy.
- `basicTerminantSheet`, `basicTerminant`: Dingle's basic terminant (`paper.tex:119-121, 281`)
  and Stieltjes representation `(2.10)`.
- `sectorFactor`: sector factor (`paper.tex:198, 239, 453, 695`).
- `fresnelS_eq_ti`, `fresnelC_eq_ti`, `tiSheet_fresnel_comb_eq_erf`,
  `half_sub_tiSheet_half_eq_erf`, `half_sub_tiSheet_zero_eq_erf`,
  `fresnelComplex_eq_tiSheet`, `fresnelComplexSin_eq_tiSheet`, `fresnelComplexCos_eq_tiSheet`:
  Fresnel bridges (`paper.tex:578-584`).

## Formalization notes

- At `paper.tex:70`, `\cos(t + \pi\alpha)` is printed instead of `\cos(t - \pi\alpha)`.
  We prove `ti_integral_rep` and exhibit `ti_plus_counterexample`.
-/

public section

namespace Papers.arxiv_2412_19174

open Filter MeasureTheory Set Topology
open scoped Interval Real

/-! ### 1. Generalised trigonometric integral `ti(a, z, α)` -/

section GenTrigIntegral

/-- Generalised trigonometric integral `\ti(a, e^w, α)` on the logarithmic sheet
(`paper.tex:53`). -/
noncomputable def tiSheet (a w : ℂ) (α : ℝ) : ℂ :=
  Complex.genCosIntegralSheet a w * Complex.cos (Real.pi * α) +
    Complex.genSinIntegralSheet a w * Complex.sin (Real.pi * α)

/-- Unfolding lemma for `tiSheet`. -/
theorem tiSheet_def (a w : ℂ) (α : ℝ) :
    tiSheet a w α = Complex.genCosIntegralSheet a w * Complex.cos (Real.pi * α) +
      Complex.genSinIntegralSheet a w * Complex.sin (Real.pi * α) := by with_unfolding_all rfl

/-- Principal branch of the generalised trigonometric integral `\ti(a, z, α)` (`paper.tex:53`). -/
noncomputable def ti (a z : ℂ) (α : ℝ) : ℂ :=
  Complex.genCosIntegral a z * Complex.cos (Real.pi * α) +
    Complex.genSinIntegral a z * Complex.sin (Real.pi * α)

/-- Unfolding lemma for `ti`. -/
theorem ti_def (a z : ℂ) (α : ℝ) :
    ti a z α = Complex.genCosIntegral a z * Complex.cos (Real.pi * α) +
      Complex.genSinIntegral a z * Complex.sin (Real.pi * α) := by with_unfolding_all rfl

/-- Off `z = 0`, `ti a z α = tiSheet a (Complex.log z) α`. -/
theorem ti_of_ne_zero (a : ℂ) {z : ℂ} (hz : z ≠ 0) (α : ℝ) :
    ti a z α = tiSheet a (Complex.log z) α := by
  rw [ti_def, tiSheet_def, Complex.genCosIntegral_of_ne_zero a hz,
    Complex.genSinIntegral_of_ne_zero a hz]

/-- Value of `ti a 0 α`. -/
@[simp] theorem ti_zero_right (a : ℂ) (α : ℝ) :
    ti a 0 α =
      if 0 < a.re then Complex.Gamma a * Complex.cos (Real.pi / 2 * a - Real.pi * α) else 0 := by
  rw [ti_def, Complex.genCosIntegral_zero_right, Complex.genSinIntegral_zero_right]
  split_ifs with ha
  · rw [Complex.cos_sub]; ring
  · simp

/-- Specialization `α = 1 / 2`: `tiSheet a w (1 / 2) = Complex.genSinIntegralSheet a w`. -/
theorem tiSheet_half (a w : ℂ) : tiSheet a w (1 / 2) = Complex.genSinIntegralSheet a w := by
  rw [tiSheet_def, ← Complex.ofReal_mul, show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]; simp

/-- Specialization `α = 1 / 2`: `ti a z (1 / 2) = Complex.genSinIntegral a z` (`paper.tex:60`). -/
theorem ti_half (a z : ℂ) : ti a z (1 / 2) = Complex.genSinIntegral a z := by
  rw [ti_def, ← Complex.ofReal_mul, show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]; simp

/-- Specialization `α = 0`: `tiSheet a w 0 = Complex.genCosIntegralSheet a w`. -/
@[simp] theorem tiSheet_zero (a w : ℂ) : tiSheet a w 0 = Complex.genCosIntegralSheet a w := by
  simp [tiSheet_def]

/-- Specialization `α = 0`: `ti a z 0 = Complex.genCosIntegral a z` (`paper.tex:60`). -/
@[simp] theorem ti_zero (a z : ℂ) : ti a z 0 = Complex.genCosIntegral a z := by simp [ti_def]

/-- Trivial parameter case `a = 1` on the logarithmic sheet. -/
@[simp] theorem tiSheet_one_left (w : ℂ) (α : ℝ) :
    tiSheet 1 w α = -Complex.sin (Complex.exp w - Real.pi * α) := by
  rw [tiSheet_def, Complex.genCosIntegralSheet_one_left, Complex.genSinIntegralSheet_one_left,
    Complex.sin_sub]; ring

/-- Trivial parameter case `a = 1`: `ti 1 z α = -Complex.sin (z - Real.pi * α)`
(`paper.tex:207`). -/
@[simp] theorem ti_one_left (z : ℂ) (α : ℝ) : ti 1 z α = -Complex.sin (z - Real.pi * α) := by
  rw [ti_def, Complex.genCosIntegral_one_left, Complex.genSinIntegral_one_left, Complex.sin_sub]
  ring

/-- Classical sine integral specialization `a = 0, α = 1 / 2` (`paper.tex:74`). -/
theorem ti_zero_left_half {x : ℝ} (hx : 0 < x) :
    ti 0 (x : ℂ) (1 / 2) = ((Real.pi / 2 - Real.sineIntegral x : ℝ) : ℂ) := by
  rw [ti_half, Complex.genSinIntegral_zero_left_ofReal hx]

/-- Classical cosine integral specialization `a = 0, α = 0` (`paper.tex:74`). -/
theorem ti_zero_left_zero {x : ℝ} (hx : 0 < x) :
    ti 0 (x : ℂ) 0 = ((-Real.cosineIntegral x : ℝ) : ℂ) := by
  rw [ti_zero, Complex.genCosIntegral_zero_left_ofReal hx]

/-- Schwarz conjugation symmetry of `tiSheet`. -/
theorem tiSheet_conj (a w : ℂ) (α : ℝ) :
    tiSheet (starRingEnd ℂ a) (starRingEnd ℂ w) α = starRingEnd ℂ (tiSheet a w α) := by
  rw [tiSheet_def, tiSheet_def, Complex.genCosIntegralSheet_conj,
    Complex.genSinIntegralSheet_conj, map_add, map_mul, map_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.conj_ofReal, Complex.conj_ofReal]

/-- Schwarz conjugation symmetry of `ti` off the branch cut `z.arg = π`. -/
theorem ti_conj (a : ℂ) {z : ℂ} (hz : z.arg ≠ Real.pi) (α : ℝ) :
    ti (starRingEnd ℂ a) (starRingEnd ℂ z) α = starRingEnd ℂ (ti a z α) := by
  by_cases hz0 : z = 0
  · subst hz0; simp only [map_zero, ti_zero_right, Complex.conj_re]
    split_ifs
    · rw [map_mul, Complex.Gamma_conj, ← Complex.cos_conj, map_sub, map_mul,
        ← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.conj_ofReal,
        Complex.conj_ofReal]
    · simp
  · rw [ti_of_ne_zero _ ((map_ne_zero (starRingEnd ℂ)).mpr hz0), ti_of_ne_zero _ hz0,
      Complex.log_conj z hz, tiSheet_conj]

/-- For real `a : ℝ` and `x ≥ 0`, `ti a x α` is real-valued. -/
theorem ti_im_eq_zero (a : ℝ) {x : ℝ} (hx : 0 ≤ x) (α : ℝ) :
    (ti (a : ℂ) (x : ℂ) α).im = 0 := by
  rw [ti_def]
  simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [Complex.add_im, Complex.mul_im, Complex.mul_im, Complex.genCosIntegral_im_eq_zero a hx,
    Complex.genSinIntegral_im_eq_zero a hx, Complex.ofReal_im, Complex.ofReal_im]; ring

/-- Auxiliary-function representation of `tiSheet` (`paper.tex:88` on the sheet). -/
theorem tiSheet_eq_neg_genTrigAuxFSheet_mul_sin_add_genTrigAuxGSheet_mul_cos (a w : ℂ) (α : ℝ) :
    tiSheet a w α =
      -Complex.genTrigAuxFSheet a w * Complex.sin (Complex.exp w - Real.pi * α) +
        Complex.genTrigAuxGSheet a w * Complex.cos (Complex.exp w - Real.pi * α) := by
  rw [tiSheet_def, Complex.genCosIntegralSheet_eq_neg_genTrigAuxFSheet_sin_add_genTrigAuxGSheet_cos,
    Complex.genSinIntegralSheet_eq_genTrigAuxFSheet_cos_add_genTrigAuxGSheet_sin,
    Complex.sin_sub, Complex.cos_sub]; ring

/-- Auxiliary-function representation `\eqref{tfg}` (`paper.tex:88`) for `z ≠ 0`. -/
theorem ti_eq_neg_genTrigAuxF_mul_sin_add_genTrigAuxG_mul_cos (a : ℂ) {z : ℂ} (hz : z ≠ 0)
    (α : ℝ) :
    ti a z α = -Complex.genTrigAuxF a z * Complex.sin (z - Real.pi * α) +
      Complex.genTrigAuxG a z * Complex.cos (z - Real.pi * α) := by
  rw [ti_of_ne_zero a hz, Complex.genTrigAuxF_of_ne_zero a hz,
    Complex.genTrigAuxG_of_ne_zero a hz,
    tiSheet_eq_neg_genTrigAuxFSheet_mul_sin_add_genTrigAuxGSheet_mul_cos, Complex.exp_log hz]

/-- Complex derivative of `w ↦ tiSheet a w α`. -/
theorem hasDerivAt_tiSheet (a w : ℂ) (α : ℝ) :
    HasDerivAt (fun u ↦ tiSheet a u α)
      (-(Complex.exp (a * w) * Complex.cos (Complex.exp w - Real.pi * α))) w := by
  rw [show (fun u ↦ tiSheet a u α) = fun u ↦
      Complex.genCosIntegralSheet a u * Complex.cos (Real.pi * α) +
        Complex.genSinIntegralSheet a u * Complex.sin (Real.pi * α) from funext (tiSheet_def a · α)]
  refine (((Complex.hasDerivAt_genCosIntegralSheet a w).mul_const _).add
    ((Complex.hasDerivAt_genSinIntegralSheet a w).mul_const _)).congr_deriv ?_
  rw [Complex.cos_sub]; ring

/-- `w ↦ tiSheet a w α` is entire on `ℂ`. -/
@[fun_prop] theorem differentiable_tiSheet_right (a : ℂ) (α : ℝ) :
    Differentiable ℂ (fun w ↦ tiSheet a w α) := fun w ↦ (hasDerivAt_tiSheet a w α).differentiableAt

/-- `a ↦ tiSheet a w α` is entire on `ℂ`. -/
@[fun_prop] theorem differentiable_tiSheet_left (w : ℂ) (α : ℝ) :
    Differentiable ℂ (fun a ↦ tiSheet a w α) := by simp_rw [tiSheet_def]; fun_prop

/-- Complex derivative of `z ↦ ti a z α` on `Complex.slitPlane`. -/
theorem hasDerivAt_ti {a z : ℂ} (hz : z ∈ Complex.slitPlane) (α : ℝ) :
    HasDerivAt (fun u ↦ ti a u α) (-(z ^ (a - 1) * Complex.cos (z - Real.pi * α))) z := by
  rw [show (fun u ↦ ti a u α) = fun u ↦ Complex.genCosIntegral a u * Complex.cos (Real.pi * α) +
      Complex.genSinIntegral a u * Complex.sin (Real.pi * α) from funext (ti_def a · α)]
  refine (((Complex.hasDerivAt_genCosIntegral hz).mul_const _).add
    ((Complex.hasDerivAt_genSinIntegral hz).mul_const _)).congr_deriv ?_
  rw [Complex.cos_sub]; ring

/-- `z ↦ ti a z α` is holomorphic on `Complex.slitPlane`. -/
@[fun_prop] theorem differentiableOn_ti_slitPlane (a : ℂ) (α : ℝ) :
    DifferentiableOn ℂ (fun z ↦ ti a z α) Complex.slitPlane :=
  fun _ hz ↦ (hasDerivAt_ti hz α).differentiableAt.differentiableWithinAt

/-- Monodromy formula for `tiSheet` when `a ∉ -ℕ` (`paper.tex:62`). -/
theorem tiSheet_add_two_pi_I_mul_int {a : ℂ} (ha : ∀ n : ℕ, a ≠ -(n : ℂ)) (w : ℂ) (α : ℝ)
    (m : ℤ) :
    tiSheet a (w + 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) α =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * a) * tiSheet a w α +
        (1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * a)) *
          Complex.cos ((Real.pi : ℂ) / 2 * a - Real.pi * α) * Complex.Gamma a := by
  rw [tiSheet_def, Complex.genCosIntegralSheet_add_two_pi_I_mul_int ha,
    Complex.genSinIntegralSheet_add_two_pi_I_mul_int ha, tiSheet_def, Complex.cos_sub]; ring

/-- Limiting monodromy formula for `tiSheet` at `a = -n` (`paper.tex:66`). -/
theorem tiSheet_add_two_pi_I_mul_int_neg_nat (n : ℕ) (w : ℂ) (α : ℝ) (m : ℤ) :
    tiSheet (-(n : ℂ)) (w + 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) α =
      tiSheet (-(n : ℂ)) w α -
        2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (-1 : ℂ) ^ n / (n.factorial : ℂ) *
          Complex.cos ((Real.pi : ℂ) / 2 * (-(n : ℂ)) - Real.pi * α) := by
  rw [tiSheet_def, Complex.genCosIntegralSheet_add_two_pi_I_mul_int_neg_nat,
    Complex.genSinIntegralSheet_add_two_pi_I_mul_int_neg_nat, tiSheet_def, Complex.cos_sub]; ring

/-- Improper oscillatory integral representation of `ti a x α` for `a.re < 1` and `x > 0`
(corrected integrand `\cos(t - \pi\alpha)` vs `\cos(t + \pi\alpha)` at `paper.tex:70`). -/
theorem ti_integral_rep {a : ℂ} (ha : a.re < 1) {x : ℝ} (hx : 0 < x) (α : ℝ) :
    Tendsto (fun R : ℝ ↦ ∫ t in x..R, (t : ℂ) ^ (a - 1) * Complex.cos (t - Real.pi * α))
      atTop (𝓝 (ti a (x : ℂ) α)) := by
  have hcos := (Complex.tendsto_integral_cpow_mul_cos_eq_genCosIntegral ha hx).mul_const
    (Complex.cos (Real.pi * α))
  have hsin := (Complex.tendsto_integral_cpow_mul_sin_eq_genSinIntegral ha hx).mul_const
    (Complex.sin (Real.pi * α))
  refine (hcos.add hsin).congr' ?_
  filter_upwards [eventually_ge_atTop x] with R hR
  have hcpow : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (a - 1)) (Icc x R) :=
    ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun t ht ↦
      Complex.ofReal_mem_slitPlane.mpr (hx.trans_le ht.1)
  have hint_c : IntervalIntegrable
      (fun t : ℝ ↦ (t : ℂ) ^ (a - 1) * Complex.cos t * Complex.cos (Real.pi * α)) volume x R :=
    ((hcpow.mul (Complex.continuous_cos.comp
      Complex.continuous_ofReal).continuousOn).intervalIntegrable_of_Icc hR).mul_const _
  have hint_s : IntervalIntegrable
      (fun t : ℝ ↦ (t : ℂ) ^ (a - 1) * Complex.sin t * Complex.sin (Real.pi * α)) volume x R :=
    ((hcpow.mul (Complex.continuous_sin.comp
      Complex.continuous_ofReal).continuousOn).intervalIntegrable_of_Icc hR).mul_const _
  rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_add hint_c hint_s]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [Complex.cos_sub]; ring

/-- Counterexample showing `paper.tex:70` with `\cos(t + \pi\alpha)` is false at `a = 0, x = 1,
α = 1 / 2`: `ti 0 1 (1 / 2) = \pi / 2 - \mathrm{Si}(1) > 0`, while the `+` integral converges
to `-ti 0 1 (1 / 2) < 0`. -/
theorem ti_plus_counterexample :
    0 < (ti 0 (1 : ℂ) (1 / 2)).re ∧
      Tendsto (fun R : ℝ ↦ ∫ t in (1 : ℝ)..R,
          (t : ℂ) ^ ((0 : ℂ) - 1) * Complex.cos (t + Real.pi * (1 / 2 : ℝ)))
        atTop (𝓝 (-ti 0 (1 : ℂ) (1 / 2))) ∧
      ¬ Tendsto (fun R : ℝ ↦ ∫ t in (1 : ℝ)..R,
          (t : ℂ) ^ ((0 : ℂ) - 1) * Complex.cos (t + Real.pi * (1 / 2 : ℝ)))
        atTop (𝓝 (ti 0 (1 : ℂ) (1 / 2))) := by
  have hsi_lt : Real.sineIntegral 1 < 1 := by
    rw [Real.sineIntegral_def]
    calc ∫ t in (0 : ℝ)..1, Real.sinc t < ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
        intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
          Real.continuous_sinc.continuousOn continuousOn_const
          (fun t _ ↦ (abs_le.mp (Real.abs_sinc_le_one t)).2)
          ⟨1, ⟨zero_le_one, le_rfl⟩,
            by simpa [Real.sinc_of_ne_zero one_ne_zero] using Real.sin_lt zero_lt_one⟩
      _ = 1 := by simp
  have hpos : 0 < (ti 0 (1 : ℂ) (1 / 2)).re := by
    have hval := ti_zero_left_half zero_lt_one
    rw [Complex.ofReal_one] at hval; rw [hval, Complex.ofReal_re]; linarith [Real.two_le_pi]
  have htend : Tendsto (fun R : ℝ ↦ ∫ t in (1 : ℝ)..R,
        (t : ℂ) ^ ((0 : ℂ) - 1) * Complex.cos (t + Real.pi * (1 / 2 : ℝ)))
      atTop (𝓝 (-ti 0 (1 : ℂ) (1 / 2))) := by
    have hlim := (Complex.tendsto_integral_cpow_mul_sin_eq_genSinIntegral
      (a := 0) (by norm_num) zero_lt_one).neg
    rw [Complex.ofReal_one, ← ti_half 0 (1 : ℂ)] at hlim
    refine hlim.congr fun R ↦ ?_
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Complex.cos_add, ← Complex.ofReal_mul, show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring,
      Complex.ofReal_div, Complex.ofReal_ofNat, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    ring
  refine ⟨hpos, htend, fun hbad ↦ ?_⟩
  have hre := congrArg Complex.re (tendsto_nhds_unique htend hbad)
  rw [Complex.neg_re] at hre; linarith

end GenTrigIntegral

/-! ### 2. Modulus function `M^2(a, z)` and `M(a, z)` -/

section Modulus

/-- Squared modulus function `M^2(a, e^w)` on the logarithmic sheet (`paper.tex:116`). -/
noncomputable def modulusSqSheet (a w : ℂ) : ℂ :=
  Complex.genTrigAuxFSheet a w ^ 2 + Complex.genTrigAuxGSheet a w ^ 2

/-- Unfolding lemma for `modulusSqSheet`. -/
theorem modulusSqSheet_def (a w : ℂ) :
    modulusSqSheet a w = Complex.genTrigAuxFSheet a w ^ 2 + Complex.genTrigAuxGSheet a w ^ 2 := by
  with_unfolding_all rfl

/-- Principal branch of the squared modulus function `M^2(a, z)` (`paper.tex:116, 151`). -/
noncomputable def modulusSq (a z : ℂ) : ℂ :=
  if z = 0 then 0 else modulusSqSheet a (Complex.log z)

/-- Unfolding lemma for `modulusSq`. -/
theorem modulusSq_def (a z : ℂ) :
    modulusSq a z = if z = 0 then 0 else modulusSqSheet a (Complex.log z) := by
  with_unfolding_all rfl

/-- Off `z = 0`, `modulusSq a z = modulusSqSheet a (Complex.log z)`. -/
theorem modulusSq_of_ne_zero (a : ℂ) {z : ℂ} (hz : z ≠ 0) :
    modulusSq a z = modulusSqSheet a (Complex.log z) := by
  rw [modulusSq_def, ite_eq_right_iff.mpr fun h ↦ absurd h hz]

/-- At `z = 0`, `modulusSq a 0 = 0`. -/
@[simp] theorem modulusSq_zero_right (a : ℂ) : modulusSq a 0 = 0 := by simp [modulusSq_def]

/-- Principal-branch expression `M^2(a, z) = f^2(a, z) + g^2(a, z)` (`paper.tex:116`). -/
theorem modulusSq_eq_genTrigAuxF_sq_add_genTrigAuxG_sq (a z : ℂ) :
    modulusSq a z = Complex.genTrigAuxF a z ^ 2 + Complex.genTrigAuxG a z ^ 2 := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [modulusSq_of_ne_zero a hz, modulusSqSheet_def, Complex.genTrigAuxF_of_ne_zero a hz,
      Complex.genTrigAuxG_of_ne_zero a hz]

/-- Positive-real modulus function `M(a, z)` (`paper.tex:100, 116`). -/
noncomputable def modulus (a z : ℝ) : ℝ := Real.sqrt (modulusSq (a : ℂ) (z : ℂ)).re

/-- Unfolding lemma for `modulus`. -/
theorem modulus_def (a z : ℝ) : modulus a z = Real.sqrt (modulusSq (a : ℂ) (z : ℂ)).re := by
  with_unfolding_all rfl

/-- At `z = 0`, `modulus a 0 = 0`. -/
@[simp] theorem modulus_zero_right (a : ℝ) : modulus a 0 = 0 := by simp [modulus_def]

/-- Nonnegativity of `modulus a z`. -/
theorem modulus_nonneg (a z : ℝ) : 0 ≤ modulus a z := Real.sqrt_nonneg _

/-- Identity `\eqref{M2}` (`paper.tex:116`) on the logarithmic sheet. -/
theorem modulusSqSheet_eq_genSinIntegralSheet_sq_add_genCosIntegralSheet_sq (a w : ℂ) :
    modulusSqSheet a w =
      Complex.genSinIntegralSheet a w ^ 2 + Complex.genCosIntegralSheet a w ^ 2 := by
  rw [modulusSqSheet_def, Complex.genTrigAuxFSheet_sq_add_genTrigAuxGSheet_sq_eq]

/-- Identity `\eqref{M2}` (`paper.tex:116`) on the principal branch for `z ≠ 0`. -/
theorem modulusSq_eq_genSinIntegral_sq_add_genCosIntegral_sq (a : ℂ) {z : ℂ} (hz : z ≠ 0) :
    modulusSq a z = Complex.genSinIntegral a z ^ 2 + Complex.genCosIntegral a z ^ 2 := by
  rw [modulusSq_of_ne_zero a hz, Complex.genSinIntegral_of_ne_zero a hz,
    Complex.genCosIntegral_of_ne_zero a hz,
    modulusSqSheet_eq_genSinIntegralSheet_sq_add_genCosIntegralSheet_sq]

/-- Product representation of `modulusSqSheet` in terms of `Complex.upperGammaSheet`. -/
theorem modulusSqSheet_eq_upperGammaSheet_mul (a w : ℂ) :
    modulusSqSheet a w = Complex.upperGammaSheet a (w - Real.pi / 2 * Complex.I) *
      Complex.upperGammaSheet a (w + Real.pi / 2 * Complex.I) := by
  rw [modulusSqSheet_def, Complex.genTrigAuxFSheet_sq_add_genTrigAuxGSheet_sq]

/-- Non-vanishing of `modulusSqSheet (a : ℂ) w` on `|w.im| ≤ π / 2` for `a < 1`. -/
theorem modulusSqSheet_ne_zero_of_lt_one {a : ℝ} (ha : a < 1) {w : ℂ}
    (hw : |w.im| ≤ Real.pi / 2) : modulusSqSheet (a : ℂ) w ≠ 0 := by
  have him : ((Real.pi / 2 : ℂ) * Complex.I).im = Real.pi / 2 := by simp
  have hw_le := abs_le.mp hw
  rw [modulusSqSheet_eq_upperGammaSheet_mul]
  exact mul_ne_zero
    (Complex.upperGammaSheet_ne_zero_of_lt_one ha
      (by rw [Complex.sub_im, him, abs_le]; exact ⟨by linarith, by linarith⟩))
    (Complex.upperGammaSheet_ne_zero_of_lt_one ha
      (by rw [Complex.add_im, him, abs_le]; exact ⟨by linarith, by linarith⟩))

/-- Schwarz conjugation symmetry of `modulusSqSheet`. -/
theorem modulusSqSheet_conj (a w : ℂ) :
    modulusSqSheet (starRingEnd ℂ a) (starRingEnd ℂ w) = starRingEnd ℂ (modulusSqSheet a w) := by
  rw [modulusSqSheet_def, modulusSqSheet_def, Complex.genTrigAuxFSheet_conj,
    Complex.genTrigAuxGSheet_conj, map_add, map_pow, map_pow]

/-- Schwarz conjugation symmetry of `modulusSq` off the branch cut `z.arg = π`. -/
theorem modulusSq_conj (a : ℂ) {z : ℂ} (hz : z.arg ≠ Real.pi) :
    modulusSq (starRingEnd ℂ a) (starRingEnd ℂ z) = starRingEnd ℂ (modulusSq a z) := by
  by_cases hz0 : z = 0
  · subst hz0; simp
  · rw [modulusSq_of_ne_zero _ ((map_ne_zero (starRingEnd ℂ)).mpr hz0),
      modulusSq_of_ne_zero _ hz0, Complex.log_conj z hz, modulusSqSheet_conj]

/-- For real `a` and `x ≥ 0`, `modulusSq a x` is real-valued. -/
theorem modulusSq_im_eq_zero (a : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (modulusSq (a : ℂ) (x : ℂ)).im = 0 := by
  rw [modulusSq_eq_genTrigAuxF_sq_add_genTrigAuxG_sq, Complex.add_im, sq, sq, Complex.mul_im,
    Complex.mul_im, Complex.genTrigAuxF_im_eq_zero a hx, Complex.genTrigAuxG_im_eq_zero a hx]; ring

/-- For real `a` and `x ≥ 0`, `(modulusSq a x).re ≥ 0`. -/
theorem modulusSq_nonneg (a : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (modulusSq (a : ℂ) (x : ℂ)).re := by
  rw [modulusSq_eq_genTrigAuxF_sq_add_genTrigAuxG_sq, Complex.add_re, sq, sq, Complex.mul_re,
    Complex.mul_re, Complex.genTrigAuxF_im_eq_zero a hx, Complex.genTrigAuxG_im_eq_zero a hx]
  nlinarith

/-- Positivity of `modulusSq (a : ℂ) (x : ℂ)` for `a < 1` and `x > 0` (`paper.tex:106`). -/
theorem modulusSq_pos {a : ℝ} (ha : a < 1) {x : ℝ} (hx : 0 < x) :
    0 < (modulusSq (a : ℂ) (x : ℂ)).re := by
  obtain ⟨hF_re, hF_im⟩ := Complex.genTrigAuxF_pos ha hx
  obtain ⟨hG_re, hG_im⟩ := Complex.genTrigAuxG_pos ha hx
  rw [modulusSq_eq_genTrigAuxF_sq_add_genTrigAuxG_sq, Complex.add_re, sq, sq, Complex.mul_re,
    Complex.mul_re, hF_im, hG_im]; nlinarith

/-- Positivity of `modulus a x` for `a < 1` and `x > 0` (`paper.tex:106`). -/
theorem modulus_pos {a : ℝ} (ha : a < 1) {x : ℝ} (hx : 0 < x) : 0 < modulus a x :=
  Real.sqrt_pos.mpr (modulusSq_pos ha hx)

/-- Identity `modulus a x ^ 2 = (modulusSq (a : ℂ) (x : ℂ)).re` for `x ≥ 0`. -/
theorem modulus_sq_eq (a : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    modulus a x ^ 2 = (modulusSq (a : ℂ) (x : ℂ)).re := by
  rw [modulus_def, Real.sq_sqrt (modulusSq_nonneg a hx)]

/-- Complex coercion `(modulus a x ^ 2 : ℂ) = modulusSq (a : ℂ) (x : ℂ)` for `x ≥ 0`. -/
theorem ofReal_modulus_sq (a : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ((modulus a x ^ 2 : ℝ) : ℂ) = modulusSq (a : ℂ) (x : ℂ) := by
  apply Complex.ext
  · simp [modulus_sq_eq a hx]
  · rw [Complex.ofReal_im, modulusSq_im_eq_zero a hx]

/-- Relation `M(a, x) = ‖exp (π * I * a / 2) * Γ(a, x * exp (-π * I / 2))‖` for `x > 0`
(`paper.tex:100`). -/
theorem modulus_eq_norm_upperGammaSheet (a : ℝ) {x : ℝ} (hx : 0 < x) :
    modulus a x =
      ‖Complex.exp (Real.pi / 2 * Complex.I * (a : ℂ)) *
          Complex.upperGammaSheet (a : ℂ) ((Real.log x : ℂ) - Real.pi / 2 * Complex.I)‖ := by
  have hnorm_exp : ‖Complex.exp (Real.pi / 2 * Complex.I * (a : ℂ))‖ = 1 := by
    rw [show Real.pi / 2 * Complex.I * (a : ℂ) = ((Real.pi / 2 * a : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, hnorm_exp, one_mul]
  have hconj : Complex.upperGammaSheet (a : ℂ) ((Real.log x : ℂ) + Real.pi / 2 * Complex.I) =
      starRingEnd ℂ
        (Complex.upperGammaSheet (a : ℂ) ((Real.log x : ℂ) - Real.pi / 2 * Complex.I)) := by
    simpa [map_sub, map_mul, map_div₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      sub_neg_eq_add] using
      Complex.upperGammaSheet_conj (a : ℂ) ((Real.log x : ℂ) - Real.pi / 2 * Complex.I)
  exact (sq_eq_sq₀ (modulus_nonneg a x) (norm_nonneg _)).mp (by
    rw [modulus_sq_eq a hx.le, modulusSq_of_ne_zero _ (Complex.ofReal_ne_zero.mpr hx.ne'),
      ← Complex.ofReal_log hx.le, modulusSqSheet_eq_upperGammaSheet_mul, hconj, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re])

/-- Trivial parameter case `a = 1`: `modulusSqSheet 1 w = 1`. -/
@[simp] theorem modulusSqSheet_one_left (w : ℂ) : modulusSqSheet 1 w = 1 := by
  simp [modulusSqSheet_def]

/-- Trivial parameter case `a = 1`: `modulusSq 1 z = 1` for `z ≠ 0`. -/
theorem modulusSq_one_left {z : ℂ} (hz : z ≠ 0) : modulusSq 1 z = 1 := by
  rw [modulusSq_of_ne_zero 1 hz, modulusSqSheet_one_left]

/-- Complex derivative of `w ↦ modulusSqSheet a w`. -/
theorem hasDerivAt_modulusSqSheet (a w : ℂ) :
    HasDerivAt (modulusSqSheet a)
      (-2 * Complex.exp (a * w) * Complex.genTrigAuxGSheet a w) w := by
  rw [show modulusSqSheet a = fun u ↦
      Complex.genTrigAuxFSheet a u ^ 2 + Complex.genTrigAuxGSheet a u ^ 2 from
    funext (modulusSqSheet_def a)]
  refine (((Complex.hasDerivAt_genTrigAuxFSheet a w).pow 2).add
    ((Complex.hasDerivAt_genTrigAuxGSheet a w).pow 2)).congr_deriv ?_; ring

/-- `w ↦ modulusSqSheet a w` is entire on `ℂ`. -/
@[fun_prop] theorem differentiable_modulusSqSheet_right (a : ℂ) :
    Differentiable ℂ (modulusSqSheet a) := fun w ↦ (hasDerivAt_modulusSqSheet a w).differentiableAt

/-- `a ↦ modulusSqSheet a w` is entire on `ℂ` (`paper.tex:152`). -/
@[fun_prop] theorem differentiable_modulusSqSheet_left (w : ℂ) :
    Differentiable ℂ (fun a ↦ modulusSqSheet a w) := by simp_rw [modulusSqSheet_def]; fun_prop

/-- Complex derivative `\eqref{Mdiff}` (`paper.tex:153`): `-2 * z ^ (a - 1) * g(a, z)`. -/
theorem hasDerivAt_modulusSq {a z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (modulusSq a) (-2 * z ^ (a - 1) * Complex.genTrigAuxG a z) z := by
  rw [show modulusSq a = fun u ↦ Complex.genTrigAuxF a u ^ 2 + Complex.genTrigAuxG a u ^ 2 from
    funext (modulusSq_eq_genTrigAuxF_sq_add_genTrigAuxG_sq a)]
  refine (((Complex.hasDerivAt_genTrigAuxF hz).pow 2).add
    ((Complex.hasDerivAt_genTrigAuxG hz).pow 2)).congr_deriv ?_; ring

/-- `modulusSq a` is holomorphic on `Complex.slitPlane` (`paper.tex:151`). -/
@[fun_prop] theorem differentiableOn_modulusSq_slitPlane (a : ℂ) :
    DifferentiableOn ℂ (modulusSq a) Complex.slitPlane :=
  fun _ hz ↦ (hasDerivAt_modulusSq hz).differentiableAt.differentiableWithinAt

end Modulus

/-! ### 3. Basic terminant `Π_p(z)` and sector factor -/

section TerminantAndSector

/-- Dingle's basic terminant `\Pi_p(e^w)` on the logarithmic sheet (`paper.tex:120`). -/
noncomputable def basicTerminantSheet (p w : ℂ) : ℂ :=
  Complex.exp (p * w) * Complex.genTrigAuxFSheet (1 - p) w

/-- Unfolding lemma for `basicTerminantSheet`. -/
theorem basicTerminantSheet_def (p w : ℂ) :
    basicTerminantSheet p w = Complex.exp (p * w) * Complex.genTrigAuxFSheet (1 - p) w := by
  with_unfolding_all rfl

/-- Principal branch of Dingle's basic terminant `\Pi_p(z)` (`paper.tex:120`). -/
noncomputable def basicTerminant (p z : ℂ) : ℂ :=
  if z = 0 then 0 else basicTerminantSheet p (Complex.log z)

/-- Unfolding lemma for `basicTerminant`. -/
theorem basicTerminant_def (p z : ℂ) :
    basicTerminant p z = if z = 0 then 0 else basicTerminantSheet p (Complex.log z) := by
  with_unfolding_all rfl

/-- Off `z = 0`, `basicTerminant p z = basicTerminantSheet p (Complex.log z)`. -/
theorem basicTerminant_of_ne_zero (p : ℂ) {z : ℂ} (hz : z ≠ 0) :
    basicTerminant p z = basicTerminantSheet p (Complex.log z) := by
  rw [basicTerminant_def, ite_eq_right_iff.mpr fun h ↦ absurd h hz]

/-- At `z = 0`, `basicTerminant p 0 = 0`. -/
@[simp] theorem basicTerminant_zero_right (p : ℂ) : basicTerminant p 0 = 0 := by
  simp [basicTerminant_def]

/-- Relation `\eqref{Pidef}` (`paper.tex:120`): `Π_p(z) = z ^ p * f(1 - p, z)`. -/
theorem basicTerminant_eq_cpow_mul_genTrigAuxF (p z : ℂ) :
    basicTerminant p z = z ^ p * Complex.genTrigAuxF (1 - p) z := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [basicTerminant_of_ne_zero p hz, basicTerminantSheet_def,
      Complex.genTrigAuxF_of_ne_zero (1 - p) hz, Complex.cpow_def_of_ne_zero hz, mul_comm p]

/-- Special value `p = 0` on the logarithmic sheet: `basicTerminantSheet 0 w = 1`. -/
@[simp] theorem basicTerminantSheet_zero_left (w : ℂ) : basicTerminantSheet 0 w = 1 := by
  simp [basicTerminantSheet_def]

/-- Special value `p = 0`: `basicTerminant 0 z = 1` for `z ≠ 0`. -/
theorem basicTerminant_zero_left {z : ℂ} (hz : z ≠ 0) : basicTerminant 0 z = 1 := by
  rw [basicTerminant_of_ne_zero 0 hz, basicTerminantSheet_zero_left]

/-- Schwarz conjugation symmetry of `basicTerminantSheet`. -/
theorem basicTerminantSheet_conj (p w : ℂ) :
    basicTerminantSheet (starRingEnd ℂ p) (starRingEnd ℂ w) =
      starRingEnd ℂ (basicTerminantSheet p w) := by
  rw [basicTerminantSheet_def, basicTerminantSheet_def, map_mul, ← Complex.exp_conj, map_mul,
    show 1 - starRingEnd ℂ p = starRingEnd ℂ (1 - p) by simp, Complex.genTrigAuxFSheet_conj]

/-- Schwarz conjugation symmetry of `basicTerminant` off the branch cut `z.arg = π`. -/
theorem basicTerminant_conj (p : ℂ) {z : ℂ} (hz : z.arg ≠ Real.pi) :
    basicTerminant (starRingEnd ℂ p) (starRingEnd ℂ z) = starRingEnd ℂ (basicTerminant p z) := by
  by_cases hz0 : z = 0
  · subst hz0; simp
  · rw [basicTerminant_of_ne_zero _ ((map_ne_zero (starRingEnd ℂ)).mpr hz0),
      basicTerminant_of_ne_zero _ hz0, Complex.log_conj z hz, basicTerminantSheet_conj]

/-- For real `p` and `x ≥ 0`, `basicTerminant p x` is real-valued. -/
theorem basicTerminant_im_eq_zero (p : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (basicTerminant (p : ℂ) (x : ℂ)).im = 0 := by
  rcases hx.eq_or_lt with rfl | hx0
  · simp
  · rw [basicTerminant_eq_cpow_mul_genTrigAuxF, ← Complex.ofReal_cpow hx0.le,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.mul_im, Complex.ofReal_im,
      Complex.genTrigAuxF_im_eq_zero (1 - p) hx0.le]; ring

/-- For `p > 0` and `x > 0`, `basicTerminant p x` is positive real (`paper.tex:697`). -/
theorem basicTerminant_pos_of_pos {p : ℝ} (hp : 0 < p) {x : ℝ} (hx : 0 < x) :
    0 < (basicTerminant (p : ℂ) (x : ℂ)).re ∧ (basicTerminant (p : ℂ) (x : ℂ)).im = 0 := by
  refine ⟨?_, basicTerminant_im_eq_zero p hx.le⟩
  obtain ⟨hF_re, _⟩ := Complex.genTrigAuxF_pos (a := 1 - p) (by linarith) hx
  rw [basicTerminant_eq_cpow_mul_genTrigAuxF, ← Complex.ofReal_cpow hx.le,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_pos (Real.rpow_pos_of_pos hx p) hF_re

/-- `w ↦ basicTerminantSheet p w` is entire on `ℂ`. -/
@[fun_prop] theorem differentiable_basicTerminantSheet_right (p : ℂ) :
    Differentiable ℂ (basicTerminantSheet p) := by
  rw [show basicTerminantSheet p = fun w ↦
      Complex.exp (p * w) * Complex.genTrigAuxFSheet (1 - p) w from
    funext (basicTerminantSheet_def p)]
  fun_prop

/-- `p ↦ basicTerminantSheet p w` is entire on `ℂ`. -/
@[fun_prop] theorem differentiable_basicTerminantSheet_left (w : ℂ) :
    Differentiable ℂ (fun p ↦ basicTerminantSheet p w) := by
  simp_rw [basicTerminantSheet_def]; fun_prop

/-- `basicTerminant p` is holomorphic on `Complex.slitPlane`. -/
@[fun_prop] theorem differentiableOn_basicTerminant_slitPlane (p : ℂ) :
    DifferentiableOn ℂ (basicTerminant p) Complex.slitPlane := fun z hz ↦
  (((differentiable_basicTerminantSheet_right p).differentiableAt.comp z
    (Complex.hasDerivAt_log hz).differentiableAt).congr_of_eventuallyEq
    (eventually_of_mem (Complex.isOpen_slitPlane.mem_nhds hz) fun _ hu ↦
      basicTerminant_of_ne_zero p (Complex.slitPlane_ne_zero hu))).differentiableWithinAt

/-- Stieltjes integral representation `(2.10)` (`paper.tex:281`) for `0 < p.re` and `0 < z.re`. -/
theorem basicTerminant_eq_stieltjes_integral {p z : ℂ} (hp : 0 < p.re) (hz : 0 < z.re) :
    basicTerminant p z = 1 / Complex.Gamma p *
      ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (p - 1) * Real.exp (-s) / (1 + ((s : ℂ) / z) ^ 2) := by
  have hz0 : z ≠ 0 := ne_of_apply_ne Complex.re hz.ne'
  have h1p : (1 - p).re < 1 := by rw [Complex.sub_re, Complex.one_re]; linarith
  rw [basicTerminant_eq_cpow_mul_genTrigAuxF, Complex.genTrigAuxF_eq_stieltjes_integral h1p hz,
    show 1 - (1 - p) = p by ring, show -(1 - p) = p - 1 by ring,
    show (1 - p) + 1 = 2 - p by ring]
  have hcpow : z ^ p * z ^ (2 - p) = z ^ 2 := by
    rw [← Complex.cpow_add _ _ hz0, show p + (2 - p) = (2 : ℕ) by ring, Complex.cpow_natCast]
  rw [← mul_assoc, mul_div_assoc', hcpow, div_eq_mul_one_div (z ^ 2) (Complex.Gamma p),
    mul_comm (z ^ 2), mul_assoc, ← integral_const_mul]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  have hden : 1 + ((s : ℂ) / z) ^ 2 = ((s : ℂ) ^ 2 + z ^ 2) / z ^ 2 := by field_simp [hz0]; ring
  rw [hden, div_div_eq_mul_div]; ring

/-- Sector factor bounding `(1 + (s / z) ^ 2)⁻¹` in `|arg z| < π / 2`
(`paper.tex:198, 239, 453`). -/
noncomputable def sectorFactor (z : ℂ) : ℝ :=
  if |z.arg| ≤ Real.pi / 4 then 1 else |Real.sin (2 * z.arg)|⁻¹

/-- Unfolding lemma for `sectorFactor`. -/
theorem sectorFactor_def (z : ℂ) :
    sectorFactor z = if |z.arg| ≤ Real.pi / 4 then 1 else |Real.sin (2 * z.arg)|⁻¹ := by
  with_unfolding_all rfl

/-- At `z = 0`, `sectorFactor 0 = 1`. -/
@[simp] theorem sectorFactor_zero : sectorFactor 0 = 1 := by
  rw [sectorFactor_def, Complex.arg_zero, abs_zero,
    ite_eq_left_iff.mpr fun h ↦ absurd (by positivity : (0 : ℝ) ≤ Real.pi / 4) h]

/-- In `|arg z| ≤ π / 4`, `sectorFactor z = 1`. -/
@[simp] theorem sectorFactor_of_abs_arg_le {z : ℂ} (hz : |z.arg| ≤ Real.pi / 4) :
    sectorFactor z = 1 := by rw [sectorFactor_def, ite_eq_left_iff.mpr fun h ↦ absurd hz h]

/-- Outside `|arg z| ≤ π / 4`, `sectorFactor z = |sin (2 * arg z)|⁻¹`. -/
@[simp] theorem sectorFactor_of_pi_div_four_lt {z : ℂ} (hz : Real.pi / 4 < |z.arg|) :
    sectorFactor z = |Real.sin (2 * z.arg)|⁻¹ := by
  rw [sectorFactor_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hz)]

/-- On `(0, ∞)`, `sectorFactor x = 1`. -/
@[simp] theorem sectorFactor_ofReal_pos {x : ℝ} (hx : 0 < x) : sectorFactor (x : ℂ) = 1 :=
  sectorFactor_of_abs_arg_le (by rw [Complex.arg_ofReal_of_nonneg hx.le, abs_zero]; positivity)

/-- On `[0, ∞)`, `sectorFactor x = 1`. -/
theorem sectorFactor_ofReal_nonneg {x : ℝ} (hx : 0 ≤ x) : sectorFactor (x : ℂ) = 1 := by
  rcases hx.eq_or_lt with rfl | hx0; · simp
  · exact sectorFactor_ofReal_pos hx0

/-- Strict positivity of `sectorFactor z` in `|arg z| < π / 2`. -/
theorem sectorFactor_pos {z : ℂ} (hz : |z.arg| < Real.pi / 2) : 0 < sectorFactor z := by
  rw [sectorFactor_def]
  split_ifs with hle
  · exact zero_lt_one
  · rw [inv_pos, abs_pos]
    have hgt : Real.pi / 4 < |z.arg| := lt_of_not_ge hle
    have hsin : 0 < Real.sin (2 * |z.arg|) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith)
    rcases le_or_gt 0 z.arg with h0 | h0
    · rw [abs_of_nonneg h0] at hsin; exact hsin.ne'
    · rw [abs_of_neg h0] at hsin
      rw [show 2 * z.arg = -(2 * -z.arg) by ring, Real.sin_neg]; exact neg_ne_zero.mpr hsin.ne'

/-- Nonnegativity of `sectorFactor z`. -/
theorem sectorFactor_nonneg (z : ℂ) : 0 ≤ sectorFactor z := by
  rw [sectorFactor_def]; split_ifs <;> positivity

/-- In `|arg z| < π / 2`, `1 ≤ sectorFactor z`. -/
theorem sectorFactor_ge_one {z : ℂ} (hz : |z.arg| < Real.pi / 2) : 1 ≤ sectorFactor z := by
  rw [sectorFactor_def]
  split_ifs with hle
  · exact le_rfl
  · have hpos := sectorFactor_pos hz
    rw [sectorFactor_of_pi_div_four_lt (lt_of_not_ge hle)] at hpos
    exact one_le_inv_iff₀.mpr ⟨inv_pos.mp hpos, Real.abs_sin_le_one _⟩

/-- Positive scaling invariance of `sectorFactor`. -/
@[simp] theorem sectorFactor_smul_pos {r : ℝ} (hr : 0 < r) (z : ℂ) :
    sectorFactor ((r : ℂ) * z) = sectorFactor z := by
  rw [sectorFactor_def, sectorFactor_def, Complex.arg_real_mul z hr]

/-- Conjugation invariance of `sectorFactor`. -/
@[simp] theorem sectorFactor_conj (z : ℂ) : sectorFactor (starRingEnd ℂ z) = sectorFactor z := by
  have habs : |(starRingEnd ℂ z).arg| = |z.arg| := by
    rw [Complex.arg_conj]; split_ifs with hpi; · rw [hpi]
    · exact abs_neg _
  rw [sectorFactor_def, sectorFactor_def, habs]; split_ifs; · rfl
  · rw [Complex.arg_conj]; split_ifs with hpi; · rw [hpi]
    · rw [mul_neg, Real.sin_neg, abs_neg]

end TerminantAndSector

/-! ### 4. Section 5 Fresnel integral bridges (`paper.tex:578-584`) -/

section FresnelBridges

private lemma half_sub_gamma_half_pi_four :
    (1 : ℝ) / 2 - (Complex.Gamma (1 / 2) * ((Real.sqrt 2 / 2 : ℝ) : ℂ)).re /
      Real.sqrt (2 * Real.pi) = 0 := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal,
    ← Complex.ofReal_mul, Complex.ofReal_re, Real.Gamma_one_half_eq, Real.sqrt_mul zero_le_two]
  field_simp [Real.sqrt_ne_zero'.mpr zero_lt_two, Real.sqrt_ne_zero'.mpr Real.pi_pos]; simp

/-- Bridge between `Real.fresnelS` and `ti` for `x ≥ 0` (`paper.tex:581`). -/
theorem fresnelS_eq_ti {x : ℝ} (hx : 0 ≤ x) :
    Real.fresnelS x =
      1 / 2 - (ti (1 / 2) ((Real.pi / 2 * x ^ 2 : ℝ) : ℂ) (1 / 2)).re /
        Real.sqrt (2 * Real.pi) := by
  rcases hx.eq_or_lt with rfl | hx0
  · rw [Real.fresnelS_zero, ti_half, zero_pow two_ne_zero, mul_zero, Complex.ofReal_zero,
      Complex.genSinIntegral_zero_right, ite_eq_left_iff.mpr fun h ↦ absurd
        (by norm_num : 0 < (1 / 2 : ℂ).re) h,
      show Complex.sin ((Real.pi : ℂ) / 2 * (1 / 2 : ℂ)) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) by
        rw [show (Real.pi : ℂ) / 2 * (1 / 2 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_sin, Real.sin_pi_div_four] ]
    exact half_sub_gamma_half_pi_four.symm
  · rw [ti_half, Complex.fresnelS_eq_genSinIntegral hx0]

/-- Bridge between `Real.fresnelC` and `ti` for `x ≥ 0` (`paper.tex:582`). -/
theorem fresnelC_eq_ti {x : ℝ} (hx : 0 ≤ x) :
    Real.fresnelC x =
      1 / 2 - (ti (1 / 2) ((Real.pi / 2 * x ^ 2 : ℝ) : ℂ) 0).re /
        Real.sqrt (2 * Real.pi) := by
  rcases hx.eq_or_lt with rfl | hx0
  · rw [Real.fresnelC_zero, ti_zero, zero_pow two_ne_zero, mul_zero, Complex.ofReal_zero,
      Complex.genCosIntegral_zero_right, ite_eq_left_iff.mpr fun h ↦ absurd
        (by norm_num : 0 < (1 / 2 : ℂ).re) h,
      show Complex.cos ((Real.pi : ℂ) / 2 * (1 / 2 : ℂ)) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) by
        rw [show (Real.pi : ℂ) / 2 * (1 / 2 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_cos, Real.cos_pi_div_four] ]
    exact half_sub_gamma_half_pi_four.symm
  · rw [ti_zero, Complex.fresnelC_eq_genCosIntegral hx0]

/-- Complex error-function representation of `\mathscr{F}(e^{w₀})` (`paper.tex:580`). -/
theorem tiSheet_fresnel_comb_eq_erf (w₀ : ℂ) :
    tiSheet (1 / 2) ((Real.log (Real.pi / 2) : ℂ) + 2 * w₀) 0 / (Real.sqrt (2 * Real.pi) : ℂ) +
      Complex.I * (tiSheet (1 / 2) ((Real.log (Real.pi / 2) : ℂ) + 2 * w₀) (1 / 2) /
        (Real.sqrt (2 * Real.pi) : ℂ)) =
      (1 + Complex.I) / 2 *
        (1 - Complex.erf ((Real.sqrt Real.pi / 2 : ℂ) * (1 - Complex.I) * Complex.exp w₀)) := by
  have h := Complex.half_sub_genCosIntegralSheet_add_I_mul_genSinIntegralSheet_eq_erf w₀
  rw [← tiSheet_zero (1 / 2), ← tiSheet_half (1 / 2)] at h; linear_combination -h

/-- Complex Fresnel sine sheet identity via `Complex.erf` (`paper.tex:581`). -/
theorem half_sub_tiSheet_half_eq_erf (w₀ : ℂ) :
    1 / 2 - tiSheet (1 / 2) ((Real.log (Real.pi / 2) : ℂ) + 2 * w₀) (1 / 2) /
        (Real.sqrt (2 * Real.pi) : ℂ) =
      (1 - Complex.I) / 4 *
          Complex.erf ((Real.sqrt Real.pi / 2 : ℂ) * (1 - Complex.I) * Complex.exp w₀) +
        (1 + Complex.I) / 4 *
          Complex.erf ((Real.sqrt Real.pi / 2 : ℂ) * (1 + Complex.I) * Complex.exp w₀) := by
  rw [tiSheet_half]; exact Complex.half_sub_genSinIntegralSheet_half_eq_erf w₀

/-- Complex Fresnel cosine sheet identity via `Complex.erf` (`paper.tex:582`). -/
theorem half_sub_tiSheet_zero_eq_erf (w₀ : ℂ) :
    1 / 2 - tiSheet (1 / 2) ((Real.log (Real.pi / 2) : ℂ) + 2 * w₀) 0 /
        (Real.sqrt (2 * Real.pi) : ℂ) =
      (1 + Complex.I) / 4 *
          Complex.erf ((Real.sqrt Real.pi / 2 : ℂ) * (1 - Complex.I) * Complex.exp w₀) +
        (1 - Complex.I) / 4 *
          Complex.erf ((Real.sqrt Real.pi / 2 : ℂ) * (1 + Complex.I) * Complex.exp w₀) := by
  rw [tiSheet_zero]; exact Complex.half_sub_genCosIntegralSheet_half_eq_erf w₀

private lemma integral_fresnel_exp_eq_erf (z k c ε : ℂ)
    (hk_sq : -k ^ 2 = ε * (Real.pi / 2 : ℂ) * Complex.I)
    (hk_c : c * (2 / (Real.sqrt Real.pi : ℂ)) * k = 1) :
    ∫ t in (0 : ℝ)..1,
        z * Complex.exp (ε * (Real.pi / 2 : ℂ) * Complex.I * (z * (t : ℂ)) ^ 2) =
      c * Complex.erf (k * z) := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ c * Complex.erf (k * z * (u : ℂ)))
        (z * Complex.exp (ε * (Real.pi / 2 : ℂ) * Complex.I * (z * (t : ℂ)) ^ 2)) t := by
    intro t _
    have hlin : HasDerivAt (fun u : ℝ ↦ k * z * (u : ℂ)) (k * z) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (k * z)
    refine (((Complex.hasDerivAt_erf (k * z * (t : ℂ))).comp t hlin).const_mul c).congr_deriv ?_
    rw [show -(k * z * (t : ℂ)) ^ 2 = ε * (Real.pi / 2 : ℂ) * Complex.I * (z * (t : ℂ)) ^ 2 by
      calc -(k * z * (t : ℂ)) ^ 2 = (-k ^ 2) * (z * (t : ℂ)) ^ 2 := by ring
        _ = ε * (Real.pi / 2 : ℂ) * Complex.I * (z * (t : ℂ)) ^ 2 := by rw [hk_sq] ]
    linear_combination Complex.exp (ε * (Real.pi / 2 : ℂ) * Complex.I * (z * (t : ℂ)) ^ 2) * z *
      hk_c
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous _).intervalIntegrable 0 1)

private lemma fresnel_exp_pair (z : ℂ) :
    (∫ t in (0 : ℝ)..1, z * Complex.exp ((Real.pi / 2 : ℂ) * Complex.I * (z * (t : ℂ)) ^ 2) =
      (1 + Complex.I) / 2 * Complex.erf ((Real.sqrt Real.pi / 2 : ℂ) * (1 - Complex.I) * z)) ∧
    (∫ t in (0 : ℝ)..1, z * Complex.exp (-(Real.pi / 2 : ℂ) * Complex.I * (z * (t : ℂ)) ^ 2) =
      (1 - Complex.I) / 2 * Complex.erf ((Real.sqrt Real.pi / 2 : ℂ) * (1 + Complex.I) * z)) := by
  have hsq : ((Real.sqrt Real.pi : ℝ) : ℂ) ^ 2 = (Real.pi : ℂ) := by
    exact_mod_cast Real.sq_sqrt Real.pi_pos.le
  have hsp : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  refine ⟨?_, ?_⟩
  · simpa using integral_fresnel_exp_eq_erf z ((Real.sqrt Real.pi / 2 : ℂ) * (1 - Complex.I))
      ((1 + Complex.I) / 2) 1
      (by rw [mul_pow, div_pow, hsq, sub_sq, one_pow, mul_one, Complex.I_sq]; ring)
      (by field_simp [hsp]; rw [show (1 + Complex.I) * (1 - Complex.I) = 1 - Complex.I ^ 2 by ring,
        Complex.I_sq]; ring)
  · simpa using integral_fresnel_exp_eq_erf z ((Real.sqrt Real.pi / 2 : ℂ) * (1 + Complex.I))
      ((1 - Complex.I) / 2) (-1)
      (by rw [mul_pow, div_pow, hsq, add_sq, one_pow, mul_one, Complex.I_sq]; ring)
      (by field_simp [hsp]; rw [show (1 - Complex.I) * (1 + Complex.I) = 1 - Complex.I ^ 2 by ring,
        Complex.I_sq]; ring)

private lemma fresnel_exp_lincomb (z c₁ c₂ : ℂ) :
    ∫ t in (0 : ℝ)..1,
        (c₁ * (z * Complex.exp ((Real.pi / 2 : ℂ) * Complex.I * (z * (t : ℂ)) ^ 2)) +
          c₂ * (z * Complex.exp (-(Real.pi / 2 : ℂ) * Complex.I * (z * (t : ℂ)) ^ 2))) =
      c₁ * ((1 + Complex.I) / 2 *
          Complex.erf ((Real.sqrt Real.pi / 2 : ℂ) * (1 - Complex.I) * z)) +
        c₂ * ((1 - Complex.I) / 2 *
          Complex.erf ((Real.sqrt Real.pi / 2 : ℂ) * (1 + Complex.I) * z)) := by
  obtain ⟨h₁, h₂⟩ := fresnel_exp_pair z
  have h := congrArg₂ (· + ·) (congrArg (c₁ * ·) h₁) (congrArg (c₂ * ·) h₂)
  rwa [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 1)
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)] at h

/-- Complex path integral representation of `\mathscr{F}(e^{w₀})` via `tiSheet`
(`paper.tex:580`). -/
theorem fresnelComplex_eq_tiSheet (w₀ : ℂ) :
    (1 + Complex.I) / 2 - ∫ t in (0 : ℝ)..1,
        Complex.exp w₀ * Complex.exp ((Real.pi / 2 : ℂ) * Complex.I *
          (Complex.exp w₀ * (t : ℂ)) ^ 2) =
      tiSheet (1 / 2) ((Real.log (Real.pi / 2) : ℂ) + 2 * w₀) 0 / (Real.sqrt (2 * Real.pi) : ℂ) +
        Complex.I * (tiSheet (1 / 2) ((Real.log (Real.pi / 2) : ℂ) + 2 * w₀) (1 / 2) /
          (Real.sqrt (2 * Real.pi) : ℂ)) := by
  rw [(fresnel_exp_pair (Complex.exp w₀)).1, tiSheet_fresnel_comb_eq_erf]; ring

/-- Complex path integral representation of `S(e^{w₀})` via `tiSheet` (`paper.tex:581`). -/
theorem fresnelComplexSin_eq_tiSheet (w₀ : ℂ) :
    ∫ t in (0 : ℝ)..1,
        Complex.exp w₀ * Complex.sin (Real.pi / 2 * (Complex.exp w₀ * (t : ℂ)) ^ 2) =
      1 / 2 - tiSheet (1 / 2) ((Real.log (Real.pi / 2) : ℂ) + 2 * w₀) (1 / 2) /
        (Real.sqrt (2 * Real.pi) : ℂ) := by
  have hlin := fresnel_exp_lincomb (Complex.exp w₀) (-(Complex.I / 2)) (Complex.I / 2)
  have h1 : -(Complex.I / 2) * ((1 + Complex.I) / 2) = (1 - Complex.I) / 4 := by
    calc -(Complex.I / 2) * ((1 + Complex.I) / 2) = -(Complex.I + Complex.I ^ 2) / 4 := by ring
      _ = (1 - Complex.I) / 4 := by rw [Complex.I_sq]; ring
  have h2 : (Complex.I / 2) * ((1 - Complex.I) / 2) = (1 + Complex.I) / 4 := by
    calc (Complex.I / 2) * ((1 - Complex.I) / 2) = (Complex.I - Complex.I ^ 2) / 4 := by ring
      _ = (1 + Complex.I) / 4 := by rw [Complex.I_sq]; ring
  rw [← mul_assoc, h1, ← mul_assoc, h2, ← half_sub_tiSheet_half_eq_erf] at hlin
  refine (intervalIntegral.integral_congr fun t _ ↦ ?_).trans hlin
  rw [Complex.sin, show -((Real.pi / 2 : ℂ) * (Complex.exp w₀ * (t : ℂ)) ^ 2) * Complex.I =
      -(Real.pi / 2 : ℂ) * Complex.I * (Complex.exp w₀ * (t : ℂ)) ^ 2 by ring,
    show (Real.pi / 2 : ℂ) * (Complex.exp w₀ * (t : ℂ)) ^ 2 * Complex.I =
      (Real.pi / 2 : ℂ) * Complex.I * (Complex.exp w₀ * (t : ℂ)) ^ 2 by ring]
  field_simp; ring

/-- Complex path integral representation of `C(e^{w₀})` via `tiSheet` (`paper.tex:582`). -/
theorem fresnelComplexCos_eq_tiSheet (w₀ : ℂ) :
    ∫ t in (0 : ℝ)..1,
        Complex.exp w₀ * Complex.cos (Real.pi / 2 * (Complex.exp w₀ * (t : ℂ)) ^ 2) =
      1 / 2 - tiSheet (1 / 2) ((Real.log (Real.pi / 2) : ℂ) + 2 * w₀) 0 /
        (Real.sqrt (2 * Real.pi) : ℂ) := by
  have hlin := fresnel_exp_lincomb (Complex.exp w₀) (1 / 2) (1 / 2)
  rw [half_sub_tiSheet_zero_eq_erf]
  refine (intervalIntegral.integral_congr fun t _ ↦ ?_).trans (hlin.trans (by ring))
  rw [Complex.cos, show -((Real.pi / 2 : ℂ) * (Complex.exp w₀ * (t : ℂ)) ^ 2) * Complex.I =
      -(Real.pi / 2 : ℂ) * Complex.I * (Complex.exp w₀ * (t : ℂ)) ^ 2 by ring,
    show (Real.pi / 2 : ℂ) * (Complex.exp w₀ * (t : ℂ)) ^ 2 * Complex.I =
      (Real.pi / 2 : ℂ) * Complex.I * (Complex.exp w₀ * (t : ℂ)) ^ 2 by ring]
  ring

end FresnelBridges

end Papers.arxiv_2412_19174
