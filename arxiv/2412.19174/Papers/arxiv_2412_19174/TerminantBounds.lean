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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2412_19174.Defs

import PaperLib.Analysis.SpecialFunctions.ComplexIncompleteGammaExt
import PaperLib.Analysis.SpecialFunctions.GeneralizedTrigIntegral
import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Papers.arxiv_2412_19174.HalfPlaneCauchy
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Pow.ParametricIntegral

/-!
# Appendix B: Basic Terminant Bounds (Propositions B.1–B.3)

This module formalizes Propositions B.1, B.2, and B.3, the general ray-rotated Stieltjes integral
bound, and the Nemes (2017a) sector bound from Appendix B (`\label{terminant}`,
`paper.tex:688-728`) of Gergő Nemes, *Asymptotic expansions for the generalised trigonometric
integral and its zeros*, `arXiv:2412.19174`, under standard Lean axioms.

## Main declarations

- `norm_basicTerminant_le_sectorFactor`, `norm_basicTerminant_le_of_re_pos`,
  `basicTerminant_pos_and_lt_one`: Proposition B.1 (`\label{propt1}`,
  `paper.tex:692-698`).
- `integral_ray_rotation_const`, `basicTerminantSheet_eq_ray_integral`,
  `norm_basicTerminant_le_rayRotation`: Stieltjes ray-rotation identity and bound for
  `|θ| < π / 2` and `|arg z - θ| < π / 2`.
- `norm_basicTerminant_le_sqrt_exp_div_four`: Nemes (2017a) uniform sector bound on
  `π / 4 < |arg z| ≤ π / 2` (`paper.tex:700`).
- `basicTerminantSheet_eq_midpoint`, `norm_exp_mul_upperGammaSheet_le_kummer`,
  `norm_exp_mul_upperGammaSheet_le_kummer_upper`, `norm_exp_mul_upperGammaSheet_le_stieltjes`,
  `norm_basicTerminant_le_sec_add_half_of_nonneg_arg`,
  `norm_basicTerminant_le_sec_add_half_gamma_of_nonneg_arg`,
  `norm_basicTerminant_le_sec_add_half_of_nonpos_arg`,
  `norm_basicTerminant_le_sec_add_half_gamma_of_nonpos_arg`: Proposition B.2
  (`paper.tex:702-711`).
- `terminantOptimalAngleMem`, `existsUnique_optimalRayAngle`,
  `norm_basicTerminant_le_of_optimalRayAngle`, `norm_basicTerminant_le_optimalRayAngle`:
  Proposition B.3 (`\label{eq86}`, `paper.tex:715-725`), all 6 open-interval cases.
-/

public section

namespace Papers.arxiv_2412_19174

open Complex Filter MeasureTheory Set Topology
open scoped Interval Real

private lemma norm_integral_Ioi_rpow_exp_le {r c K : ℝ} (hr : 0 < r) (hc : 0 < c) {f : ℝ → ℂ}
    (hcont : ContinuousOn f (Ioi 0))
    (hbd : ∀ s ∈ Ioi (0 : ℝ), ‖f s‖ ≤ s ^ (r - 1) * Real.exp (-(c * s)) * K) :
    ‖∫ s in Ioi (0 : ℝ), f s‖ ≤ c ^ (-r) * Real.Gamma r * K := by
  have hint_re := (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos hr hc le_rfl).mul_const K
  have hnorm_int := hint_re.mono' (hcont.aestronglyMeasurable measurableSet_Ioi).norm (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hbd s hs)
  exact (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on hnorm_int hint_re
    measurableSet_Ioi hbd).trans_eq (by
      rw [integral_mul_const, Real.integral_Ioi_zero_rpow_mul_exp_neg_mul hr hc]))

/-! ### 1. Proposition B.1 -/

section PropositionB1

/-- **Proposition B.1**, first part (`\label{eqPi}`, `paper.tex:694-696`): for `0 < p.re` and
`|\arg z| < π / 2`, `‖Π_p(z)‖ ≤ (Γ(Re p) / ‖Γ(p)‖) * sectorFactor z`. -/
theorem norm_basicTerminant_le_sectorFactor {p z : ℂ} (hp : 0 < p.re)
    (hz : |z.arg| < Real.pi / 2) :
    ‖basicTerminant p z‖ ≤ Real.Gamma p.re / ‖Complex.Gamma p‖ * sectorFactor z := by
  by_cases hz0 : z = 0
  · subst hz0; simp only [basicTerminant_zero_right, norm_zero, sectorFactor_zero, mul_one]
    exact div_nonneg (Real.Gamma_pos_of_pos hp).le (norm_nonneg _)
  have hz_re : 0 < z.re := (Complex.abs_arg_lt_pi_div_two_iff.mp hz).resolve_right hz0
  rw [basicTerminant_eq_stieltjes_integral hp hz_re, norm_mul, one_div, norm_inv]
  set c : ℝ := if |z.arg| ≤ Real.pi / 4 then 1 else |Real.sin (2 * z.arg)|
  have hc_pos : 0 < c := sector_lower_pos hz
  have hc_inv : c⁻¹ = sectorFactor z := by
    dsimp only [c]; rw [sectorFactor_def]; split_ifs <;> simp
  have hle_int := norm_integral_Ioi_rpow_exp_le hp zero_lt_one (K := sectorFactor z)
    (f := fun s : ℝ ↦
      (s : ℂ) ^ (p - 1) * (Real.exp (-s) : ℂ) / (1 + ((s : ℂ) / z) ^ 2))
    (((Complex.continuous_ofReal.continuousOn.cpow_const fun (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) ↦
      Complex.ofReal_mem_slitPlane.2 hs).mul
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousOn).div
      (Continuous.continuousOn (by fun_prop)) fun (s : ℝ) hs ↦ one_add_div_sq_ne_zero hz_re hs.le)
    fun s (hs : 0 < s) ↦ by
      rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hs, Complex.sub_re,
        Complex.one_re, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul,
        div_eq_mul_inv, ← hc_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hc_pos (norm_one_add_div_sq_ge hz_re hs.le))
        (by positivity)
  rw [Real.one_rpow, one_mul] at hle_int
  rw [div_eq_mul_inv, mul_comm (Real.Gamma p.re), mul_assoc]
  exact mul_le_mul_of_nonneg_left hle_int (inv_nonneg.2 (norm_nonneg (Complex.Gamma p)))

/-- **Proposition B.1**, explicit piecewise form (`\label{eqPi}`, `paper.tex:695`): for `0 < p.re`
and `0 < z.re`. -/
theorem norm_basicTerminant_le_of_re_pos {p z : ℂ} (hp : 0 < p.re) (hz : 0 < z.re) :
    ‖basicTerminant p z‖ ≤ Real.Gamma p.re / ‖Complex.Gamma p‖ *
      (if |z.arg| ≤ Real.pi / 4 then 1 else |Real.sin (2 * z.arg)|⁻¹) := by
  rw [← sectorFactor_def]
  exact norm_basicTerminant_le_sectorFactor hp (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hz))

/-- **Proposition B.1**, second part (`paper.tex:697`): for positive real `p` and `x`,
`0 < Π_p(x) < 1` (and `(Π_p(x)).im = 0`). -/
theorem basicTerminant_pos_and_lt_one {p x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    0 < (basicTerminant (p : ℂ) (x : ℂ)).re ∧ (basicTerminant (p : ℂ) (x : ℂ)).re < 1 ∧
      (basicTerminant (p : ℂ) (x : ℂ)).im = 0 := by
  obtain ⟨hpos, him⟩ := basicTerminant_pos_of_pos hp hx
  refine ⟨hpos, ?_, him⟩
  have heq := basicTerminant_eq_stieltjes_integral (p := (p : ℂ)) (z := (x : ℂ))
    (by simpa using hp) (by simpa using hx)
  have hint_num := Real.integrableOn_rpow_mul_exp_neg_Ioi_of_pos hp le_rfl
  have hint_den : IntegrableOn
      (fun s : ℝ ↦ s ^ (p - 1) * Real.exp (-s) / (1 + (s / x) ^ 2)) (Ioi 0) :=
    hint_num.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (_ : 0 < s)
      rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_self (by positivity) (le_add_of_nonneg_right (sq_nonneg _)))
  have hreal_int : ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ ((p : ℂ) - 1) * (Real.exp (-s) : ℂ) /
      (1 + ((s : ℂ) / (x : ℂ)) ^ 2) =
      ((∫ s in Ioi (0 : ℝ), s ^ (p - 1) * Real.exp (-s) / (1 + (s / x) ^ 2) : ℝ) : ℂ) := by
    rw [show ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ ((p : ℂ) - 1) * (Real.exp (-s) : ℂ) /
        (1 + ((s : ℂ) / (x : ℂ)) ^ 2) = ∫ s in Ioi (0 : ℝ),
          ((s ^ (p - 1) * Real.exp (-s) / (1 + (s / x) ^ 2) : ℝ) : ℂ) from
      (setIntegral_congr_fun measurableSet_Ioi fun (s : ℝ) (hs : 0 < s) ↦ by
        simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_cpow hs.le,
          Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp, Complex.ofReal_neg,
          Complex.ofReal_add, Complex.ofReal_pow])]
    simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hint_den
  rw [heq, hreal_int, Complex.Gamma_ofReal, ← Complex.ofReal_one, ← Complex.ofReal_div,
    ← Complex.ofReal_mul, Complex.ofReal_re, one_div]
  have hdiff_pos : ∀ s ∈ Ioi (0 : ℝ),
      0 < s ^ (p - 1) * Real.exp (-s) - s ^ (p - 1) * Real.exp (-s) / (1 + (s / x) ^ 2) :=
    fun s (hs : 0 < s) ↦ sub_pos.2 ((div_lt_iff₀ (by positivity)).2 (lt_mul_of_one_lt_right
      (by positivity) (lt_add_of_pos_right 1 (sq_pos_of_pos (div_pos hs hx)))))
  have hpos_diff : 0 < ∫ s in Ioi (0 : ℝ),
      (s ^ (p - 1) * Real.exp (-s) - s ^ (p - 1) * Real.exp (-s) / (1 + (s / x) ^ 2)) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun s hs ↦ (hdiff_pos s hs).le)) (hint_num.sub hint_den)]
    exact (isOpen_Ioi.measure_pos volume ⟨1, zero_lt_one⟩).trans_le
      (measure_mono fun s (hs : s ∈ Ioi (0 : ℝ)) ↦ ⟨(hdiff_pos s hs).ne', hs⟩)
  rw [integral_sub hint_num hint_den] at hpos_diff
  have hGamma := Real.integral_Ioi_zero_rpow_mul_exp_neg_mul hp zero_lt_one
  simp only [Real.one_rpow, one_mul] at hGamma
  have hGpos := Real.Gamma_pos_of_pos hp; rw [← hGamma] at hGpos ⊢
  exact (mul_lt_mul_of_pos_left (sub_pos.1 hpos_diff) (inv_pos.2 hGpos)).trans_eq
    (inv_mul_cancel₀ hGpos.ne')

end PropositionB1

/-! ### 2. Ray-rotated Stieltjes integral bound and Nemes (2017a) remark (`paper.tex:700`) -/

section RayRotation

private lemma cos_pos_of_abs_lt_pi_div_two {θ : ℝ} (hθ : |θ| < Real.pi / 2) : 0 < Real.cos θ :=
  Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ)

private lemma uniform_sector_lower_pos {M : ℝ} (hM : M < Real.pi / 2) :
    0 < if M ≤ Real.pi / 4 then (1 : ℝ) else Real.sin (2 * M) := by
  split_ifs with hle
  · exact zero_lt_one
  · exact Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith)

private lemma uniform_sector_lower_le_norm_one_add_div_sq {z : ℂ} {M : ℝ} (hM : M < Real.pi / 2)
    (hz : |z.arg| ≤ M) (hz0 : z ≠ 0) {s : ℝ} (hs : 0 ≤ s) :
    (if M ≤ Real.pi / 4 then (1 : ℝ) else Real.sin (2 * M)) ≤ ‖1 + ((s : ℂ) / z) ^ 2‖ := by
  have hz_re : 0 < z.re :=
    (Complex.abs_arg_lt_pi_div_two_iff.mp (hz.trans_lt hM)).resolve_right hz0
  refine le_trans ?_ (norm_one_add_div_sq_ge hz_re hs)
  split_ifs with hM4 hz4 hz4
  · exact le_rfl
  · exact absurd (hz.trans hM4) hz4
  · exact Real.sin_le_one _
  · have h2z : Real.pi / 2 < 2 * |z.arg| := by linarith [not_le.mp hz4]
    have hsin : Real.sin (2 * M) ≤ Real.sin (2 * |z.arg|) := by
      rw [← Real.cos_sub_pi_div_two (2 * M), ← Real.cos_sub_pi_div_two (2 * |z.arg|)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    have hz_bd := abs_le.mp hz
    have h_abs : |Real.sin (2 * z.arg)| = Real.sin (2 * |z.arg|) := by
      rcases le_or_gt 0 z.arg with h0 | h0
      · rw [abs_of_nonneg h0, abs_of_nonneg
          (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
      · rw [abs_of_neg h0, show 2 * z.arg = -(2 * -z.arg) by ring, Real.sin_neg, abs_neg,
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
    rwa [h_abs]

private lemma ray_norm {t : ℝ} (ht : 0 ≤ t) (α : ℝ) :
    ‖(t : ℂ) * Complex.exp ((α : ℂ) * Complex.I)‖ = t := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma ray_re (t α : ℝ) :
    ((t : ℂ) * Complex.exp ((α : ℂ) * Complex.I)).re = t * Real.cos α := by
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

private lemma ray_arg {t : ℝ} (ht : 0 < t) {α : ℝ} (hα : |α| < Real.pi / 2) :
    ((t : ℂ) * Complex.exp ((α : ℂ) * Complex.I)).arg = α := by
  have hα' := abs_lt.mp hα
  rw [Complex.arg_real_mul _ ht, Complex.arg_exp_mul_I,
    (toIocMod_eq_self Real.two_pi_pos).2 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]

private lemma mul_exp_neg_I_arg {z : ℂ} (hz0 : z ≠ 0) {θ : ℝ} (hzθ : |z.arg - θ| < Real.pi / 2) :
    (z * Complex.exp (-((θ : ℂ) * Complex.I))).arg = z.arg - θ := by
  have hzθ' := abs_lt.mp hzθ
  have hprod : z * Complex.exp (-((θ : ℂ) * Complex.I)) =
      (‖z‖ : ℂ) * Complex.exp (((z.arg - θ : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => lhs; rw [← Complex.norm_mul_exp_arg_mul_I z]
    rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hprod, Complex.arg_real_mul _ (norm_pos_iff.mpr hz0), Complex.arg_exp_mul_I,
    (toIocMod_eq_self Real.two_pi_pos).2 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]

private lemma ray_div_one_add_sq_ge {t x α M : ℝ} (ht : 0 < t) (hx : 0 < x)
    (hM : M < Real.pi / 2) (hα : |α| ≤ M) :
    (if M ≤ Real.pi / 4 then (1 : ℝ) else Real.sin (2 * M)) ≤
      ‖1 + ((t : ℂ) * Complex.exp ((α : ℂ) * Complex.I) / (x : ℂ)) ^ 2‖ := by
  have hα_lt := abs_lt.mp (hα.trans_lt hM)
  rw [show (t : ℂ) * Complex.exp ((α : ℂ) * Complex.I) / (x : ℂ) =
      ((t / x : ℝ) : ℂ) / Complex.exp (((-α : ℝ) : ℂ) * Complex.I) by
    rw [Complex.ofReal_div, Complex.ofReal_neg, neg_mul, Complex.exp_neg, div_inv_eq_mul]; ring]
  refine uniform_sector_lower_le_norm_one_add_div_sq hM ?_ (Complex.exp_ne_zero _)
    (div_pos ht hx).le
  rw [Complex.arg_exp_mul_I, (toIocMod_eq_self Real.two_pi_pos).2
    ⟨by linarith [hα_lt.2, Real.pi_pos], by linarith [hα_lt.1, Real.pi_pos]⟩, abs_neg]
  exact hα

private lemma inv_exp_mul_le_pi_div_two {α : ℝ} (hα : |α| < Real.pi / 2) (y : ℝ) :
    (Real.exp (α * y))⁻¹ ≤ Real.exp (Real.pi / 2 * |y|) := by
  rw [← Real.exp_neg]
  exact Real.exp_le_exp.2 ((neg_le_abs _).trans
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hα.le (abs_nonneg _)))

private lemma cos_ge_min_cos {a b α : ℝ} (ha : -(Real.pi / 2) < a) (hb : b < Real.pi / 2)
    (hα : α ∈ Icc a b) : min (Real.cos a) (Real.cos b) ≤ Real.cos α := by
  rcases le_total 0 α with hα0 | hα0
  · exact (min_le_right _ _).trans
      (Real.cos_le_cos_of_nonneg_of_le_pi hα0 (by linarith [hb, Real.pi_pos]) hα.2)
  · refine (min_le_left _ _).trans ?_
    rw [← Real.cos_neg a, ← Real.cos_neg α]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (neg_nonneg.2 hα0)
      (by linarith [ha, Real.pi_pos]) (neg_le_neg hα.1)

/-- Ray-rotation invariance for improper integrals of functions `Φ` holomorphic on `{0 < v.re}`
whose rotated integrands and `v * Φ'(v)` are locally uniformly dominated on `(-π / 2, π / 2)` and
satisfy `t * Φ (t * exp (θ * I)) → 0` at `0⁺` and `+∞`. -/
theorem integral_ray_rotation_const {Φ Φ' : ℂ → ℂ}
    (hderiv : ∀ v : ℂ, 0 < v.re → HasDerivAt Φ (Φ' v) v)
    (hcont' : ContinuousOn Φ' {v : ℂ | 0 < v.re})
    (hdom : ∀ a b : ℝ, -(Real.pi / 2) < a → b < Real.pi / 2 → a ≤ b →
      ∃ B : ℝ → ℝ, IntegrableOn B (Ioi 0) ∧ ∀ θ ∈ Icc a b, ∀ t ∈ Ioi (0 : ℝ),
        ‖Φ ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ +
          t * ‖Φ' ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ B t)
    (h0 : ∀ θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
      Tendsto (fun t : ℝ ↦ (t : ℂ) * Φ ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        (𝓝[>] 0) (𝓝 0))
    (hinf : ∀ θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
      Tendsto (fun t : ℝ ↦ (t : ℂ) * Φ ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        atTop (𝓝 0))
    {θ : ℝ} (hθ : |θ| < Real.pi / 2) :
    ∫ t in Ioi (0 : ℝ),
        Φ ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Complex.exp ((θ : ℂ) * Complex.I) =
      ∫ t in Ioi (0 : ℝ), Φ (t : ℂ) := by
  let ray : ℝ → ℝ → ℂ := fun α t ↦ (t : ℂ) * Complex.exp ((α : ℂ) * Complex.I)
  let F : ℝ → ℝ → ℂ := fun α t ↦ Φ (ray α t) * Complex.exp ((α : ℂ) * Complex.I)
  let F' : ℝ → ℝ → ℂ := fun α t ↦
    Complex.I * Complex.exp ((α : ℂ) * Complex.I) * (Φ (ray α t) + ray α t * Φ' (ray α t))
  have hre : ∀ α ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), ∀ t ∈ Ioi (0 : ℝ), 0 < (ray α t).re :=
    fun α hα t (ht : 0 < t) ↦ by
      dsimp only [ray]; rw [ray_re]; exact mul_pos ht (Real.cos_pos_of_mem_Ioo hα)
  have hΦ_cont : ContinuousOn Φ {v : ℂ | 0 < v.re} :=
    fun v hv ↦ (hderiv v hv).continuousAt.continuousWithinAt
  have hderiv_const : ∀ θ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
      HasDerivAt (fun α : ℝ ↦ ∫ t in Ioi (0 : ℝ), F α t) 0 θ₀ := by
    intro θ₀ hθ₀
    let δ : ℝ := min (θ₀ - -(Real.pi / 2)) (Real.pi / 2 - θ₀) / 2
    have hδ_pos : 0 < δ := half_pos (lt_min (sub_pos.2 hθ₀.1) (sub_pos.2 hθ₀.2))
    have hδ1 : δ ≤ (θ₀ - -(Real.pi / 2)) / 2 :=
      div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
    have hδ2 : δ ≤ (Real.pi / 2 - θ₀) / 2 :=
      div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
    have hsub_Ioo : Icc (θ₀ - δ) (θ₀ + δ) ⊆ Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun α hα ↦
      ⟨by linarith [hα.1, hθ₀.1], by linarith [hα.2, hθ₀.2]⟩
    obtain ⟨B, hB_int, hB⟩ := hdom (θ₀ - δ) (θ₀ + δ)
      (hsub_Ioo ⟨by linarith, by linarith⟩).1 (hsub_Ioo ⟨by linarith, by linarith⟩).2
      (by linarith)
    have hF_meas : ∀ᶠ α in 𝓝 θ₀, AEStronglyMeasurable (F α) (volume.restrict (Ioi 0)) := by
      filter_upwards [Icc_mem_nhds (by linarith : θ₀ - δ < θ₀) (by linarith : θ₀ < θ₀ + δ)]
        with α hα
      exact ((hΦ_cont.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
        fun t ht ↦ hre α (hsub_Ioo hα) t ht).mul continuousOn_const).aestronglyMeasurable
        measurableSet_Ioi
    have hF_int : Integrable (F θ₀) (volume.restrict (Ioi 0)) := by
      refine hB_int.mono' hF_meas.self_of_nhds ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have h1 : ‖F θ₀ t‖ = ‖Φ (ray θ₀ t)‖ := by
        dsimp only [F]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hle := hB θ₀ ⟨by linarith, by linarith⟩ t ht
      linarith [mul_nonneg (le_of_lt (mem_Ioi.mp ht)) (norm_nonneg (Φ' (ray θ₀ t)))]
    have hF'_meas : AEStronglyMeasurable (F' θ₀) (volume.restrict (Ioi 0)) :=
      (continuousOn_const.mul (((hΦ_cont.comp (Complex.continuous_ofReal.mul
        continuous_const).continuousOn fun t ht ↦ hre θ₀ hθ₀ t ht)).add
        ((Complex.continuous_ofReal.mul continuous_const).continuousOn.mul
          (hcont'.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
            fun t ht ↦ hre θ₀ hθ₀ t ht)))).aestronglyMeasurable measurableSet_Ioi
    have hbound : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ α ∈ Metric.ball θ₀ δ,
        ‖F' α t‖ ≤ B t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) α hα
      have hab := abs_lt.mp (by simpa [Real.dist_eq] using Metric.mem_ball.mp hα)
      dsimp only [F']
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, ray_norm ht.le]; exact hB α ⟨by linarith, by linarith⟩ t ht
    have hdiff_α : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ α ∈ Metric.ball θ₀ δ,
        HasDerivAt (fun β : ℝ ↦ F β t) (F' α t) α := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) α hα
      have hab := abs_lt.mp (by simpa [Real.dist_eq] using Metric.mem_ball.mp hα)
      have hexp : HasDerivAt (fun β : ℝ ↦ Complex.exp ((β : ℂ) * Complex.I))
          (Complex.I * Complex.exp ((α : ℂ) * Complex.I)) α := by
        simpa [mul_comm Complex.I] using
          (((hasDerivAt_id α).ofReal_comp).mul_const Complex.I).cexp
      have hΦ := (hderiv (ray α t) (hre α (hsub_Ioo ⟨by linarith, by linarith⟩) t ht)).comp α
        (hexp.const_mul (t : ℂ))
      refine (hΦ.mul hexp).congr_deriv ?_
      dsimp only [F', ray]; simp only [Function.comp_apply]; ring
    obtain ⟨hF'_int, hF_deriv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds θ₀ hδ_pos) hF_meas hF_int hF'_meas hbound hB_int hdiff_α
    have hint_zero : ∫ t in Ioi (0 : ℝ), F' θ₀ t = 0 := by
      let cθ := Complex.I * Complex.exp ((θ₀ : ℂ) * Complex.I)
      let G : ℝ → ℂ := fun t ↦ if t ≤ 0 then 0 else cθ * ((t : ℂ) * Φ (ray θ₀ t))
      have hG_lim0 : Tendsto G (𝓝[>] 0) (𝓝 0) := by
        have h := (tendsto_const_nhds (x := cθ)).mul (h0 θ₀ hθ₀); rw [mul_zero] at h
        exact h.congr' (by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
                           exact (ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht)).symm)
      have hG_cont : ContinuousWithinAt G (Ici 0) 0 := by
        rw [ContinuousWithinAt, show G 0 = 0 by simp [G], Metric.tendsto_nhdsWithin_nhds]
        intro ε hε; obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.tendsto_nhdsWithin_nhds.mp hG_lim0 ε hε
        refine ⟨δ', hδ'_pos, fun t ht hdist ↦ ?_⟩
        rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht0
        · simpa [G] using hε
        · exact hδ' ht0 hdist
      have hG_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt G (F' θ₀ t) t := fun t (ht : 0 < t) ↦ by
        have hray_t : HasDerivAt (fun s : ℝ ↦ ray θ₀ s)
            (Complex.exp ((θ₀ : ℂ) * Complex.I)) t := by
          simpa using ((hasDerivAt_id t).ofReal_comp).mul_const
            (Complex.exp ((θ₀ : ℂ) * Complex.I))
        have hm := (((hasDerivAt_id t).ofReal_comp).mul
          ((hderiv (ray θ₀ t) (hre θ₀ hθ₀ t ht)).comp t hray_t)).const_mul cθ
        refine (hm.congr_of_eventuallyEq (by
          filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s)
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs))).congr_deriv ?_
        dsimp only [F', ray, cθ]; simp only [Function.comp_apply, id_eq, Complex.ofReal_one]; ring
      have hG_inf : Tendsto G atTop (𝓝 0) := by
        have h := (tendsto_const_nhds (x := cθ)).mul (hinf θ₀ hθ₀); rw [mul_zero] at h
        exact h.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
                           exact (ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht)).symm)
      simpa [G] using integral_Ioi_of_hasDerivAt_of_tendsto hG_cont hG_deriv hF'_int hG_inf
    rwa [hint_zero] at hF_deriv
  have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun α hα ↦ (hderiv_const α hα).differentiableAt.differentiableWithinAt)
    (fun α hα ↦ (hderiv_const α hα).deriv) (abs_lt.mp hθ)
    ⟨neg_lt_zero.2 (half_pos Real.pi_pos), half_pos Real.pi_pos⟩
  exact hconst.trans (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp [F, ray])

private lemma norm_stieltjesPhi_le {p : ℂ} {x t α M : ℝ} (ht : 0 < t) (hx : 0 < x)
    (hM : M < Real.pi / 2) (hα : |α| ≤ M) :
    ‖((t : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) ^ (p - 1) *
        Complex.exp (-((t : ℂ) * Complex.exp ((α : ℂ) * Complex.I))) /
        (1 + ((t : ℂ) * Complex.exp ((α : ℂ) * Complex.I) / (x : ℂ)) ^ 2)‖ ≤
      Real.exp (Real.pi / 2 * |p.im|) *
        (if M ≤ Real.pi / 4 then (1 : ℝ) else Real.sin (2 * M))⁻¹ *
        (t ^ (p.re - 1) * Real.exp (-(t * Real.cos α))) := by
  let v : ℂ := (t : ℂ) * Complex.exp ((α : ℂ) * Complex.I)
  have hα_lt : |α| < Real.pi / 2 := hα.trans_lt hM
  have hv0 : v ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 ht.ne') (Complex.exp_ne_zero _)
  have hc₀ := uniform_sector_lower_pos hM
  have hden := ray_div_one_add_sq_ge ht hx hM hα
  rw [norm_div, norm_mul, Complex.norm_cpow_of_ne_zero hv0, ray_norm ht.le, ray_arg ht hα_lt,
    Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero, Complex.norm_exp,
    neg_re, ray_re, div_eq_mul_inv, div_eq_mul_inv]
  have hexp_a := inv_exp_mul_le_pi_div_two hα_lt p.im
  have hinv_d := inv_anti₀ hc₀ hden
  calc t ^ (p.re - 1) * (Real.exp (α * p.im))⁻¹ * Real.exp (-(t * Real.cos α)) *
        ‖1 + ((t : ℂ) * Complex.exp ((α : ℂ) * Complex.I) / (x : ℂ)) ^ 2‖⁻¹
      ≤ t ^ (p.re - 1) * Real.exp (Real.pi / 2 * |p.im|) * Real.exp (-(t * Real.cos α)) *
          (if M ≤ Real.pi / 4 then (1 : ℝ) else Real.sin (2 * M))⁻¹ := by gcongr
    _ = _ := by ring

private lemma rpow_one_add_sub_one {t p : ℝ} (ht : 0 < t) : t * t ^ (p - 1) = t ^ p := by
  conv_lhs => lhs; rw [← Real.rpow_one t]
  rw [← Real.rpow_add ht, add_sub_cancel]

private lemma ray_stieltjes_ofReal {p : ℂ} (hp : 0 < p.re) {θ x : ℝ} (hθ : |θ| < Real.pi / 2)
    (hx : 0 < x) :
    basicTerminantSheet p (Real.log x : ℂ) =
      (1 / Complex.Gamma p) * Complex.exp (p * ((θ : ℂ) * Complex.I)) *
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (p - 1) *
          Complex.exp (-((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) /
          (1 + ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) / (x : ℂ)) ^ 2) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  let Φ : ℂ → ℂ := fun v ↦ v ^ (p - 1) * Complex.exp (-v) / (1 + (v / (x : ℂ)) ^ 2)
  let Φ' : ℂ → ℂ := fun v ↦
    Φ v * ((p - 1) - v - 2 * (v / (x : ℂ)) ^ 2 / (1 + (v / (x : ℂ)) ^ 2)) * v⁻¹
  have hden_ne : ∀ v : ℂ, 0 < v.re → 1 + (v / (x : ℂ)) ^ 2 ≠ 0 := fun v hv ↦
    one_add_sq_ne_zero_of_abs_arg_lt (Complex.abs_arg_lt_pi_div_two_iff.2
      (Or.inl (by rw [Complex.div_ofReal_re]; exact div_pos hv hx)))
  have hderiv : ∀ v : ℂ, 0 < v.re → HasDerivAt Φ (Φ' v) v := fun v hv ↦ by
    have hv_slit : v ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inl hv)
    have hv0 : v ≠ 0 := Complex.slitPlane_ne_zero hv_slit
    have hd1 : HasDerivAt (fun u : ℂ ↦ u ^ (p - 1)) ((p - 1) * v ^ ((p - 1) - 1)) v := by
      simpa using (hasDerivAt_id v).cpow_const (c := p - 1) hv_slit
    have hd2 : HasDerivAt (fun u : ℂ ↦ Complex.exp (-u)) (-Complex.exp (-v)) v := by
      simpa using (hasDerivAt_id v).neg.cexp
    have hd3 : HasDerivAt (fun u : ℂ ↦ 1 + (u / (x : ℂ)) ^ 2) (2 * (v / (x : ℂ)) / (x : ℂ)) v :=
      ((((hasDerivAt_id v).div_const (x : ℂ)).pow 2).const_add 1).congr_deriv
        (by simp [pow_one, div_eq_mul_inv])
    refine ((hd1.mul hd2).div hd3 (hden_ne v hv)).congr_deriv ?_
    have hpow : v ^ ((p - 1) - 1) = v ^ (p - 1) * v⁻¹ := by
      rw [Complex.cpow_sub _ _ hv0, Complex.cpow_one, div_eq_mul_inv]
    dsimp only [Φ', Φ]; simp only [Pi.mul_apply]; rw [hpow]
    have hxv : (x : ℂ) ^ 2 + v ^ 2 ≠ 0 := fun h0 ↦ hden_ne v hv (by
      rw [show 1 + (v / (x : ℂ)) ^ 2 = ((x : ℂ) ^ 2 + v ^ 2) / (x : ℂ) ^ 2 by field_simp [hx0],
        h0, zero_div])
    rw [show 1 + (v / (x : ℂ)) ^ 2 = ((x : ℂ) ^ 2 + v ^ 2) / (x : ℂ) ^ 2 by field_simp [hx0],
      ← sub_eq_zero]
    field_simp [hv0, hx0, hxv]; ring
  have hcont' : ContinuousOn Φ' {v : ℂ | 0 < v.re} :=
    (((((continuousOn_id.cpow_const fun v (hv : 0 < v.re) ↦
        Complex.mem_slitPlane_iff.2 (Or.inl hv)).mul
        (Complex.continuous_exp.comp continuous_neg).continuousOn).div
        (Continuous.continuousOn (by fun_prop)) fun v hv ↦ hden_ne v hv).mul
      ((ContinuousOn.sub continuousOn_const continuousOn_id).sub
        ((Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop))
          fun v hv ↦ hden_ne v hv))).mul
      (continuousOn_inv₀.mono fun v (hv : 0 < v.re) ↦ ne_of_apply_ne Complex.re hv.ne'))
  have hdom : ∀ a b : ℝ, -(Real.pi / 2) < a → b < Real.pi / 2 → a ≤ b →
      ∃ B : ℝ → ℝ, IntegrableOn B (Ioi 0) ∧ ∀ α ∈ Icc a b, ∀ t ∈ Ioi (0 : ℝ),
        ‖Φ ((t : ℂ) * Complex.exp ((α : ℂ) * Complex.I))‖ +
          t * ‖Φ' ((t : ℂ) * Complex.exp ((α : ℂ) * Complex.I))‖ ≤ B t := by
    intro a b ha hb hab
    let M : ℝ := max |a| |b|
    have hM : M < Real.pi / 2 := max_lt (abs_lt.2 ⟨ha, by linarith⟩) (abs_lt.2 ⟨by linarith, hb⟩)
    let c : ℝ := min (Real.cos a) (Real.cos b)
    have hc : 0 < c := lt_min (Real.cos_pos_of_mem_Ioo ⟨ha, by linarith⟩)
      (Real.cos_pos_of_mem_Ioo ⟨by linarith, hb⟩)
    let c₀ : ℝ := if M ≤ Real.pi / 4 then 1 else Real.sin (2 * M)
    have hc₀ := uniform_sector_lower_pos hM
    let C : ℝ := Real.exp (Real.pi / 2 * |p.im|) * c₀⁻¹
    let K : ℝ := 1 + ‖p - 1‖ + 2 * (1 + c₀⁻¹)
    refine ⟨fun t : ℝ ↦ (C * K) * (t ^ (p.re - 1) * Real.exp (-(c * t))) +
        C * (t ^ p.re * Real.exp (-(c * t))), ?_, ?_⟩
    · have hi2 : IntegrableOn (fun t : ℝ ↦ t ^ p.re * Real.exp (-(c * t))) (Ioi 0) :=
        (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (by linarith : 0 < p.re + 1) hc
          le_rfl).congr_fun (fun _ _ ↦ by dsimp only; rw [add_sub_cancel_right]) measurableSet_Ioi
      exact ((Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos hp hc
        le_rfl).const_mul (C * K)).add (hi2.const_mul C)
    · intro α hα t (ht : 0 < t)
      let v : ℂ := (t : ℂ) * Complex.exp ((α : ℂ) * Complex.I)
      have hα_abs : |α| ≤ M := abs_le.2 ⟨by linarith [hα.1, neg_abs_le a, le_max_left |a| |b|],
        by linarith [hα.2, le_abs_self b, le_max_right |a| |b|]⟩
      have hcos : c ≤ Real.cos α := cos_ge_min_cos ha hb hα
      have hden : c₀ ≤ ‖1 + (v / (x : ℂ)) ^ 2‖ := ray_div_one_add_sq_ge ht hx hM hα_abs
      have hΦ_le : ‖Φ v‖ ≤ C * (t ^ (p.re - 1) * Real.exp (-(c * t))) :=
        (norm_stieltjesPhi_le ht hx hM hα_abs).trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (by positivity))
          (mul_nonneg (Real.exp_pos _).le (inv_nonneg.2 hc₀.le)))
      have hfac_le : ‖(p - 1) - v - 2 * (v / (x : ℂ)) ^ 2 / (1 + (v / (x : ℂ)) ^ 2)‖ ≤
          ‖p - 1‖ + t + 2 * (1 + c₀⁻¹) := by
        have hne := hden_ne v (by
          dsimp only [v]; rw [ray_re]
          exact mul_pos ht (cos_pos_of_abs_lt_pi_div_two (hα_abs.trans_lt hM)))
        let q : ℂ := (v / (x : ℂ)) ^ 2
        have hrat : ‖2 * q / (1 + q)‖ ≤ 2 * (1 + c₀⁻¹) := by
          rw [show 2 * q / (1 + q) = 2 * (1 - (1 + q)⁻¹) by
              rw [div_eq_mul_inv, show 2 * q * (1 + q)⁻¹ = 2 * (((1 + q) - 1) * (1 + q)⁻¹) by ring,
                sub_mul, mul_inv_cancel₀ hne, one_mul],
            norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
          exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by
            rw [norm_one, norm_inv]; exact add_le_add_right (inv_anti₀ hc₀ hden) 1)) zero_le_two
        refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) hrat)
        dsimp only [v]; rw [ray_norm ht.le]
      have hΦ'_le : t * ‖Φ' v‖ ≤ C * (‖p - 1‖ + 2 * (1 + c₀⁻¹)) *
          (t ^ (p.re - 1) * Real.exp (-(c * t))) + C * (t ^ p.re * Real.exp (-(c * t))) := by
        have hmul : t * ‖Φ' v‖ =
            ‖Φ v‖ * ‖(p - 1) - v - 2 * (v / (x : ℂ)) ^ 2 / (1 + (v / (x : ℂ)) ^ 2)‖ := by
          dsimp only [Φ']; rw [norm_mul, norm_mul, norm_inv, ray_norm ht.le]; field_simp [ht.ne']
        have h1 := hmul ▸ mul_le_mul hΦ_le hfac_le (norm_nonneg _) (by positivity)
        have h2 : C * (t ^ (p.re - 1) * Real.exp (-(c * t))) * (‖p - 1‖ + t + 2 * (1 + c₀⁻¹)) =
            C * (‖p - 1‖ + 2 * (1 + c₀⁻¹)) * (t ^ (p.re - 1) * Real.exp (-(c * t))) +
              C * ((t * t ^ (p.re - 1)) * Real.exp (-(c * t))) := by ring
        rw [h2, rpow_one_add_sub_one ht] at h1; exact h1
      exact (add_le_add hΦ_le hΦ'_le).trans_eq (by dsimp only [K]; ring)
  have h0 : ∀ α ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), Tendsto (fun t : ℝ ↦
      (t : ℂ) * Φ ((t : ℂ) * Complex.exp ((α : ℂ) * Complex.I))) (𝓝[>] 0) (𝓝 0) := fun α hα ↦ by
    have hα_abs : |α| < Real.pi / 2 := abs_lt.2 hα
    let C := Real.exp (Real.pi / 2 * |p.im|) *
      (if |α| ≤ Real.pi / 4 then (1 : ℝ) else Real.sin (2 * |α|))⁻¹
    have hC_nn : 0 ≤ C :=
      mul_nonneg (Real.exp_pos _).le (inv_nonneg.2 (uniform_sector_lower_pos hα_abs).le)
    refine squeeze_zero_norm' ?_ (by simpa [Real.zero_rpow hp.ne'] using
      ((continuousWithinAt_id (s := Ioi (0 : ℝ)) (x := (0 : ℝ))).rpow_const
        (Or.inr hp.le)).tendsto.const_mul C)
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hexp1 : Real.exp (-(t * Real.cos α)) ≤ 1 := Real.exp_le_one_iff.mpr
      (neg_nonpos.2 (mul_nonneg ht.le (cos_pos_of_abs_lt_pi_div_two hα_abs).le))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    have h1 := mul_le_mul_of_nonneg_left ((norm_stieltjesPhi_le (p := p) ht hx hα_abs le_rfl).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp1 (by positivity)) hC_nn)) ht.le
    have h2 : t * (C * (t ^ (p.re - 1) * 1)) = C * (t * t ^ (p.re - 1)) := by ring
    rwa [h2, rpow_one_add_sub_one ht] at h1
  have hinf : ∀ α ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), Tendsto (fun t : ℝ ↦
      (t : ℂ) * Φ ((t : ℂ) * Complex.exp ((α : ℂ) * Complex.I))) atTop (𝓝 0) := fun α hα ↦ by
    have hα_abs : |α| < Real.pi / 2 := abs_lt.2 hα
    let C := Real.exp (Real.pi / 2 * |p.im|) *
      (if |α| ≤ Real.pi / 4 then (1 : ℝ) else Real.sin (2 * |α|))⁻¹
    refine squeeze_zero_norm' ?_ (by simpa only [mul_zero, neg_mul] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
        p.re (Real.cos α) (cos_pos_of_abs_lt_pi_div_two hα_abs)).const_mul C)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t (ht : 0 < t)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    have h1 := mul_le_mul_of_nonneg_left (norm_stieltjesPhi_le (p := p) ht hx hα_abs le_rfl) ht.le
    have h2 : t * (C * (t ^ (p.re - 1) * Real.exp (-(t * Real.cos α)))) =
        C * ((t * t ^ (p.re - 1)) * Real.exp (-(Real.cos α * t))) := by
      rw [mul_comm (Real.cos α) t]; ring
    rwa [h2, rpow_one_add_sub_one ht] at h1
  have hrot := integral_ray_rotation_const hderiv hcont' hdom h0 hinf hθ
  have hrot_eq : ∫ t in Ioi (0 : ℝ),
      Φ ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Complex.exp ((θ : ℂ) * Complex.I) =
      Complex.exp (p * ((θ : ℂ) * Complex.I)) * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (p - 1) *
        Complex.exp (-((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) /
        (1 + ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) / (x : ℂ)) ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun (t : ℝ) (ht : 0 < t) ↦ ?_
    have hθ' := abs_lt.mp hθ
    have hcpow : ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (p - 1) =
        (t : ℂ) ^ (p - 1) * Complex.exp ((p - 1) * ((θ : ℂ) * Complex.I)) := by
      rw [TauCeti.ofReal_mul_cpow ht.le, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
        Complex.log_exp (by simp; linarith [Real.pi_pos]) (by simp; linarith [Real.pi_pos]),
        mul_comm (p - 1)]
    have hexp : Complex.exp ((p - 1) * ((θ : ℂ) * Complex.I)) *
        Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp (p * ((θ : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add]; congr 1; ring
    dsimp only [Φ]; rw [hcpow]
    rw [show (t : ℂ) ^ (p - 1) * Complex.exp ((p - 1) * ((θ : ℂ) * Complex.I)) *
        Complex.exp (-((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) /
        (1 + ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) / (x : ℂ)) ^ 2) *
        Complex.exp ((θ : ℂ) * Complex.I) =
      (Complex.exp ((p - 1) * ((θ : ℂ) * Complex.I)) * Complex.exp ((θ : ℂ) * Complex.I)) *
        ((t : ℂ) ^ (p - 1) * Complex.exp (-((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) /
        (1 + ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) / (x : ℂ)) ^ 2)) by ring, hexp]
  have hint_eq : ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (p - 1) * (Real.exp (-s) : ℂ) /
      (1 + ((s : ℂ) / (x : ℂ)) ^ 2) = ∫ t in Ioi (0 : ℝ), Φ (t : ℂ) :=
    setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
      dsimp only [Φ]; rw [Complex.ofReal_exp, Complex.ofReal_neg]
  rw [Complex.ofReal_log hx.le, ← basicTerminant_of_ne_zero p hx0,
    basicTerminant_eq_stieltjes_integral hp (by simpa using hx), hint_eq, ← hrot, hrot_eq]; ring

/-- Ray-rotated Stieltjes integral representation of `basicTerminantSheet p w` for `0 < p.re`,
`|θ| < π / 2`, and `|w.im - θ| < π / 2`. -/
theorem basicTerminantSheet_eq_ray_integral {p w : ℂ} (hp : 0 < p.re) {θ : ℝ}
    (hθ : |θ| < Real.pi / 2) (hw : |w.im - θ| < Real.pi / 2) :
    basicTerminantSheet p w =
      (1 / Complex.Gamma p) * Complex.exp (p * ((θ : ℂ) * Complex.I)) *
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (p - 1) *
          Complex.exp (-((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) /
          (1 + ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) / Complex.exp w) ^ 2) := by
  let S : Set ℂ := {z : ℂ | |z.im - θ| < Real.pi / 2}
  let a : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let g : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (p - 1) * Complex.exp (-((t : ℂ) * a))
  let J : ℂ → ℂ := fun v ↦ ∫ t in Ioi (0 : ℝ), g t * ((t : ℂ) + v) ^ (-1 : ℂ)
  let u : ℂ → ℂ := fun z ↦ Complex.exp (z - (θ : ℂ) * Complex.I)
  let G : ℂ → ℂ := fun z ↦ (1 / Complex.Gamma p) * Complex.exp (p * ((θ : ℂ) * Complex.I)) *
    ∫ t in Ioi (0 : ℝ), g t / (1 + ((t : ℂ) * a / Complex.exp z) ^ 2)
  have hS_open : IsOpen S := by
    rw [show S = (fun z : ℂ ↦ z.im - θ) ⁻¹' Ioo (-(Real.pi / 2)) (Real.pi / 2) by
      ext z; simp [S, abs_lt] ]
    exact isOpen_Ioo.preimage (Complex.continuous_im.sub continuous_const)
  have hS_pre : IsPreconnected S := by
    rw [show S = {z : ℂ | θ - Real.pi / 2 < z.im} ∩ {z : ℂ | z.im < θ + Real.pi / 2} by
      ext z; simp only [S, mem_inter_iff, mem_ofPred_eq, abs_lt]; constructor <;>
        intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩ ]
    exact ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)).isPreconnected
  have hg1 : IntegrableOn (fun t : ℝ ↦ g t * ((t : ℂ) + 1) ^ (-1 : ℂ)) (Ioi 0) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ g t * ((t : ℂ) + 1) ^ (-1 : ℂ)) (Ioi 0) :=
      ((Complex.continuous_ofReal.continuousOn.cpow_const fun (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) ↦
        Complex.ofReal_mem_slitPlane.2 ht).mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.mul continuous_const).neg)).continuousOn).mul
        ((Continuous.continuousOn (by fun_prop)).cpow_const fun (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) ↦
          by rw [← Complex.ofReal_one, ← Complex.ofReal_add]
             exact Complex.ofReal_mem_slitPlane.2 (by linarith [mem_Ioi.mp ht]))
    refine (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos hp
      (cos_pos_of_abs_lt_pi_div_two hθ) le_rfl).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hinv : ‖((t : ℂ) + 1) ^ (-1 : ℂ)‖ ≤ 1 := by
      rw [Complex.cpow_neg_one, norm_inv, ← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact inv_le_one_of_one_le₀ (by linarith)
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re,
      Complex.one_re, Complex.norm_exp, neg_re,
      show ((t : ℂ) * a).re = Real.cos θ * t from (by dsimp only [a]; rw [ray_re, mul_comm])]
    exact mul_le_of_le_one_right (by positivity) hinv
  have hJ : DifferentiableOn ℂ J Complex.slitPlane :=
    TauCeti.differentiableOn_integral_mul_ofReal_add_cpow Complex.one_mem_slitPlane hg1
  have hu_re : ∀ z ∈ S, 0 < (u z).re := fun z hz ↦ by
    dsimp only [u]; rw [Complex.exp_re]
    exact mul_pos (Real.exp_pos _) (cos_pos_of_abs_lt_pi_div_two (by simpa [S] using hz))
  have hG_eq : ∀ z ∈ S, G z = (1 / Complex.Gamma p) * Complex.exp (p * ((θ : ℂ) * Complex.I)) *
      ((1 / 2 : ℂ) * (Complex.I * u z * J (Complex.I * u z) +
        -(Complex.I * u z) * J (-(Complex.I * u z)))) := fun z hz ↦ by
    have hure := hu_re z hz
    have hw1 : Complex.I * u z ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.2 (Or.inr (by simp; linarith))
    have hw2 : -(Complex.I * u z) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.2 (Or.inr (by simp; linarith))
    have hi1 :=
      (TauCeti.integrableOn_mul_ofReal_add_cpow_iff Complex.one_mem_slitPlane hw1 (-1)).mp hg1
    have hi2 :=
      (TauCeti.integrableOn_mul_ofReal_add_cpow_iff Complex.one_mem_slitPlane hw2 (-1)).mp hg1
    have hpf : ∫ t in Ioi (0 : ℝ), g t / (1 + ((t : ℂ) * a / Complex.exp z) ^ 2) =
        ∫ t in Ioi (0 : ℝ), (1 / 2 : ℂ) *
          (Complex.I * u z * (g t * ((t : ℂ) + Complex.I * u z) ^ (-1 : ℂ)) +
          -(Complex.I * u z) * (g t * ((t : ℂ) + -(Complex.I * u z)) ^ (-1 : ℂ))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun (t : ℝ) _ ↦ ?_
      have hu0 : u z ≠ 0 := Complex.exp_ne_zero _
      have him : ∀ s : ℂ, s = Complex.I ∨ s = -Complex.I → (t : ℂ) + s * u z ≠ 0 := by
        rintro s (rfl | rfl) h0 <;> [have := congrArg Complex.im h0; have := congrArg Complex.im h0]
          <;> simp at this <;> linarith
      have ha_eq : a / Complex.exp z = (u z)⁻¹ := by
        dsimp only [a, u]; rw [Complex.exp_sub]; field_simp [Complex.exp_ne_zero _]
      rw [show 1 + ((t : ℂ) * a / Complex.exp z) ^ 2 =
          ((t : ℂ) + Complex.I * u z) * ((t : ℂ) + -(Complex.I * u z)) / u z ^ 2 by
          rw [mul_div_assoc, ha_eq]; field_simp [hu0]; ring_nf; simp [Complex.I_sq],
        Complex.cpow_neg_one, Complex.cpow_neg_one]
      field_simp [hu0, him _ (Or.inl rfl),
        show (t : ℂ) + -(Complex.I * u z) ≠ 0 by simpa [neg_mul] using him _ (Or.inr rfl)]
      ring_nf; simp [Complex.I_sq]
    dsimp only [G, J]; rw [hpf, integral_const_mul, integral_add (hi1.const_mul _)
      (hi2.const_mul _), integral_const_mul, integral_const_mul]
  have hG_diff : DifferentiableOn ℂ G S := by
    have hu_diff : DifferentiableOn ℂ u S :=
      (Complex.differentiable_exp.comp (differentiable_id.sub_const _)).differentiableOn
    have h1 := (hu_diff.const_mul Complex.I).mul (hJ.comp (hu_diff.const_mul Complex.I) fun z hz ↦
      Complex.mem_slitPlane_iff.2 (Or.inr (by simp; linarith [hu_re z hz])))
    have h2 := ((hu_diff.const_mul Complex.I).neg).mul
      (hJ.comp ((hu_diff.const_mul Complex.I).neg)
        fun z hz ↦ Complex.mem_slitPlane_iff.2 (Or.inr (by simp; linarith [hu_re z hz])))
    exact (((h1.add h2).const_mul (1 / 2 : ℂ)).const_mul _).congr hG_eq
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), basicTerminantSheet p z = G z := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 + ((n : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
      simpa only [add_zero] using tendsto_const_nhds.add
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun n ↦ one_div _)
    refine (tendsto_nhdsWithin_iff.2 ⟨by
      simpa only [Function.comp_def, Real.log_one, Complex.ofReal_zero] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp
          ((Real.continuousAt_log one_ne_zero).tendsto.comp h1),
      Eventually.of_forall fun n ↦ Complex.ofReal_ne_zero.2
        (Real.log_pos (by linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity])).ne'⟩
      ).frequently (Frequently.of_forall fun n ↦ ?_)
    have hx := ray_stieltjes_ofReal hp hθ (show (0 : ℝ) < 1 + ((n : ℝ) + 1)⁻¹ by positivity)
    dsimp only [G, g, a]; rw [← Complex.ofReal_exp, Real.exp_log (by positivity)]
    push_cast at hx ⊢; exact hx
  exact ((differentiable_basicTerminantSheet_right p).differentiableOn.analyticOnNhd
    hS_open).eqOn_of_preconnected_of_frequently_eq
    (hG_diff.analyticOnNhd hS_open) hS_pre (by simpa [S] using hθ) hfreq hw

/-- General ray-rotated bound for `basicTerminant`: for real `p > 0`, `z ≠ 0`, `|θ| < π / 2`,
and `|z.arg - θ| < π / 2`, `‖Π_p(z)‖ ≤ sectorFactor (z * exp (-θ * I)) / (cos θ) ^ p`. -/
theorem norm_basicTerminant_le_rayRotation {p : ℝ} (hp : 0 < p) {z : ℂ} (hz0 : z ≠ 0)
    {θ : ℝ} (hθ : |θ| < Real.pi / 2) (hzθ : |z.arg - θ| < Real.pi / 2) :
    ‖basicTerminant (p : ℂ) z‖ ≤
      sectorFactor (z * Complex.exp (-((θ : ℂ) * Complex.I))) / Real.cos θ ^ p := by
  rw [basicTerminant_of_ne_zero (p : ℂ) hz0, basicTerminantSheet_eq_ray_integral
      (by simpa using hp) hθ (by simpa [Complex.log_im] using hzθ), Complex.exp_log hz0]
  have hcos : 0 < Real.cos θ := cos_pos_of_abs_lt_pi_div_two hθ
  have hnorm_exp : ‖Complex.exp ((p : ℂ) * ((θ : ℂ) * Complex.I))‖ = 1 := by
    rw [show (p : ℂ) * ((θ : ℂ) * Complex.I) = ((p * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  let z' : ℂ := z * Complex.exp (-((θ : ℂ) * Complex.I))
  have hz'_abs : |z'.arg| < Real.pi / 2 := by rw [mul_exp_neg_I_arg hz0 hzθ]; exact hzθ
  have hz'_re : 0 < z'.re := (Complex.abs_arg_lt_pi_div_two_iff.mp hz'_abs).resolve_right
    (mul_ne_zero hz0 (Complex.exp_ne_zero _))
  let c : ℝ := if |z'.arg| ≤ Real.pi / 4 then 1 else |Real.sin (2 * z'.arg)|
  have hc_pos : 0 < c := sector_lower_pos hz'_abs
  have hc_inv : c⁻¹ = sectorFactor z' := by
    dsimp only [c]; rw [sectorFactor_def]; split_ifs <;> simp
  have hden_ge : ∀ t : ℝ, 0 ≤ t →
      c ≤ ‖1 + ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) / z) ^ 2‖ := fun t ht ↦ by
    rw [show (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) / z = (t : ℂ) / z' by
      dsimp only [z']; rw [Complex.exp_neg]; field_simp [hz0, Complex.exp_ne_zero _] ]
    exact norm_one_add_div_sq_ge hz'_re ht
  have hle_int := norm_integral_Ioi_rpow_exp_le hp hcos (K := sectorFactor z') (f := fun t : ℝ ↦
      (t : ℂ) ^ ((p : ℂ) - 1) * Complex.exp (-((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) /
        (1 + ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) / z) ^ 2))
    (((Complex.continuous_ofReal.continuousOn.cpow_const fun (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) ↦
      Complex.ofReal_mem_slitPlane.2 ht).mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.mul continuous_const).neg)).continuousOn).div
      (Continuous.continuousOn (by fun_prop)) fun t ht h0 ↦ by
        have h := hden_ge t ht.le; rw [h0, norm_zero] at h; linarith)
    fun t (ht : 0 < t) ↦ by
      rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re,
        Complex.one_re, Complex.ofReal_re, Complex.norm_exp, neg_re, ray_re,
        mul_comm t (Real.cos θ), div_eq_mul_inv, ← hc_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hc_pos (hden_ge t ht.le)) (by positivity)
  have hGnorm : ‖Complex.Gamma (p : ℂ)‖ = Real.Gamma p := by
    rw [Complex.Gamma_ofReal, Complex.norm_real, Real.norm_of_nonneg (Real.Gamma_pos_of_pos hp).le]
  rw [norm_mul, norm_mul, one_div, norm_inv, hGnorm, hnorm_exp, mul_one]
  refine (mul_le_mul_of_nonneg_left hle_int (inv_nonneg.2 (Real.Gamma_pos_of_pos hp).le)).trans_eq
    ?_
  dsimp only [z']; rw [Real.rpow_neg hcos.le, div_eq_mul_inv]
  field_simp [(Real.Gamma_pos_of_pos hp).ne']

/-- Ray-rotated bound in explicit piecewise form for `0 < p`, `z ≠ 0`, `|θ| < π / 2`, and
`|z.arg - θ| < π / 2`. -/
theorem norm_basicTerminant_le_rayRotation_if {p : ℝ} (hp : 0 < p) {z : ℂ} (hz0 : z ≠ 0)
    {θ : ℝ} (hθ : |θ| < Real.pi / 2) (hzθ : |z.arg - θ| < Real.pi / 2) :
    ‖basicTerminant (p : ℂ) z‖ ≤
      (if |z.arg - θ| ≤ Real.pi / 4 then 1 else |Real.sin (2 * (z.arg - θ))|⁻¹) /
        Real.cos θ ^ p := by
  have h := norm_basicTerminant_le_rayRotation hp hz0 hθ hzθ
  rwa [sectorFactor_def, mul_exp_neg_I_arg hz0 hzθ] at h

private lemma add_two_mul_rpow_le_exp_mul {p : ℝ} (hp : 0 < p) :
    (p + 2) * (1 + 1 / (p + 1)) ^ (p + 1) ≤ Real.exp 1 * (p + 3 / 2) := by
  let x : ℝ := 1 / (p + 1); have hx : 0 < x := by positivity
  let h : ℝ → ℝ := fun t ↦ (t + 2) * Real.log (1 + t) - 2 * t
  have hh_pos : ∀ t ∈ Ioi (0 : ℝ), 0 < h t := by
    have hmono : StrictMonoOn h (Ici 0) := strictMonoOn_of_deriv_pos (convex_Ici 0)
      (((continuousOn_id.add continuousOn_const).mul (ContinuousOn.log
        (continuousOn_const.add continuousOn_id) fun _ (ht : _ ∈ Ici (0 : ℝ)) ↦
          by dsimp; linarith [mem_Ici.mp ht])).sub (continuousOn_const.mul continuousOn_id))
      fun t ht ↦ by
        rw [interior_Ici] at ht; have ht1 : 1 + t ≠ 0 := by linarith [mem_Ioi.mp ht]
        have hd : HasDerivAt h (Real.log (1 + t) - t / (1 + t)) t := by
          refine (((((hasDerivAt_id t).add_const 2).mul (((hasDerivAt_id t).const_add (1 : ℝ)).log
            ht1)).sub ((hasDerivAt_id t).const_mul 2))).congr_deriv ?_
          simp only [id_eq, one_mul]; field_simp [ht1]; ring
        have hlt := Real.add_one_lt_exp (show -Real.log (1 + t) ≠ 0 by
          rw [neg_ne_zero]; exact (Real.log_pos (by linarith [mem_Ioi.mp ht])).ne')
        rw [Real.exp_neg, Real.exp_log (by linarith [mem_Ioi.mp ht])] at hlt
        have h1 : t / (1 + t) = 1 - (1 + t)⁻¹ := by field_simp [ht1]; ring
        rw [hd.deriv]; linarith
    intro t (ht : 0 < t)
    simpa [show h 0 = 0 by simp [h] ] using hmono Set.self_mem_Ici (le_of_lt ht) ht
  let f : ℝ → ℝ := fun t ↦ 1 + Real.log (1 + t / 2) - (1 + 1 / t) * Real.log (1 + t)
  have hf_mono : StrictMonoOn f (Ioi 0) := strictMonoOn_of_deriv_pos (convex_Ioi 0)
    ((continuousOn_const.add (ContinuousOn.log (continuousOn_const.add
      (continuousOn_id.div_const 2)) fun _ (ht : _ ∈ Ioi (0 : ℝ)) ↦
        by dsimp; linarith [mem_Ioi.mp ht])).sub ((continuousOn_const.add
      (continuousOn_const.div continuousOn_id fun _ ht ↦ ne_of_gt ht)).mul (ContinuousOn.log
      (continuousOn_const.add continuousOn_id) fun _ (ht : _ ∈ Ioi (0 : ℝ)) ↦
        by dsimp; linarith [mem_Ioi.mp ht])))
    fun t ht ↦ by
      rw [interior_Ioi] at ht; have ht0 : 0 < t := ht
      have h2 : 1 + t / 2 ≠ 0 := by linarith
      have h1 : 1 + t ≠ 0 := by linarith
      have hd1 : HasDerivAt (fun s ↦ 1 + Real.log (1 + s / 2)) ((1 / 2) / (1 + t / 2)) t := by
        simpa using ((((hasDerivAt_id t).div_const 2).const_add (1 : ℝ)).log h2).const_add 1
      have ha : HasDerivAt (fun s : ℝ ↦ 1 + 1 / s) (-1 / t ^ 2) t := by
        simpa [one_div, inv_pow] using ((hasDerivAt_id t).inv ht0.ne').const_add 1
      have hfd : HasDerivAt f (h t / (t ^ 2 * (t + 2))) t := by
        refine (hd1.sub (ha.mul (by simpa using ((hasDerivAt_id t).const_add (1 : ℝ)).log h1)
          )).congr_deriv ?_
        dsimp only [h]; field_simp [ht0.ne', h1, h2]; ring
      rw [hfd.deriv]; exact div_pos (hh_pos t ht0) (by positivity)
  have hf_tend : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have hder : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).log (by norm_num)
    have hslope : Tendsto (fun t : ℝ ↦ (1 / t) * Real.log (1 + t)) (𝓝[>] 0) (𝓝 1) :=
      (hder.tendsto_slope_zero.mono_left
        (nhdsWithin_mono 0 fun _ (hx : _ ∈ Ioi 0) ↦ hx.ne')).congr fun t ↦ by
        simp only [zero_add, add_zero, Real.log_one, sub_zero, smul_eq_mul, one_div]
    have hc : ContinuousAt (fun t : ℝ ↦ 1 + Real.log (1 + t / 2) - Real.log (1 + t)) 0 :=
      (continuousAt_const.add ((Real.continuousAt_log one_ne_zero).comp_of_eq
        (continuous_const.add (continuous_id.div_const 2)).continuousAt (by norm_num))).sub
        ((Real.continuousAt_log one_ne_zero).comp_of_eq
          (continuous_const.add continuous_id).continuousAt (by norm_num))
    have h12 : Tendsto (fun t : ℝ ↦ 1 + Real.log (1 + t / 2) - Real.log (1 + t))
        (𝓝[>] 0) (𝓝 1) := by simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have hsub : Tendsto (fun t : ℝ ↦ 1 + Real.log (1 + t / 2) - Real.log (1 + t) -
        1 / t * Real.log (1 + t)) (𝓝[>] 0) (𝓝 0) := by simpa using h12.sub hslope
    exact hsub.congr fun t ↦ by dsimp only [f]; ring
  have hfx_nn : 0 ≤ f x := le_of_tendsto hf_tend
    (by filter_upwards [Ioo_mem_nhdsGT hx] with t ht; exact (hf_mono ht.1 hx ht.2).le)
  have hexp_le := Real.exp_le_exp.2 (show (1 + 1 / x) * Real.log (1 + x) ≤ 1 + Real.log (1 + x / 2)
    by dsimp only [f] at hfx_nn; linarith)
  have hrhs : Real.exp (1 + Real.log (1 + x / 2)) = Real.exp 1 * ((p + 3 / 2) / (p + 1)) := by
    rw [Real.exp_add, Real.exp_log (by positivity)]; dsimp only [x]; field_simp; ring
  have hlhs : Real.exp ((1 + 1 / x) * Real.log (1 + x)) =
      ((p + 2) / (p + 1)) * (1 + 1 / (p + 1)) ^ (p + 1) := by
    rw [show 1 + 1 / x = 1 + (p + 1) by dsimp only [x]; field_simp, add_mul, one_mul,
      Real.exp_add, Real.exp_log (by positivity), mul_comm (p + 1),
      ← Real.rpow_def_of_pos (by positivity)]
    dsimp only [x]; congr 1; field_simp; ring
  rw [hlhs, hrhs] at hexp_le
  convert mul_le_mul_of_nonneg_right hexp_le (by linarith : (0 : ℝ) ≤ p + 1) using 1 <;>
    field_simp [show (p + 1 : ℝ) ≠ 0 by linarith]

/-- **Nemes (2017a) sector bound** (`paper.tex:700`): for positive real `p` and
`π / 4 < |z.arg| ≤ π / 2`, `‖Π_p(z)‖ ≤ √(e / 4 * (p + 3 / 2))`. -/
theorem norm_basicTerminant_le_sqrt_exp_div_four {p : ℝ} (hp : 0 < p) {z : ℂ}
    (hz1 : Real.pi / 4 < |z.arg|) (hz2 : |z.arg| ≤ Real.pi / 2) :
    ‖basicTerminant (p : ℂ) z‖ ≤ Real.sqrt (Real.exp 1 / 4 * (p + 3 / 2)) := by
  have hz_pos : ∀ {w : ℂ}, Real.pi / 4 < w.arg → w.arg ≤ Real.pi / 2 →
      ‖basicTerminant (p : ℂ) w‖ ≤ Real.sqrt (Real.exp 1 / 4 * (p + 3 / 2)) := by
    intro w hw1 hw2
    have hw0 : w ≠ 0 := fun h ↦ by rw [h, Complex.arg_zero] at hw1; linarith [Real.pi_pos]
    let t₀ : ℝ := 1 / Real.sqrt (p + 1); let θ₀ : ℝ := Real.arctan t₀
    have ht₀_lt : t₀ < 1 := (div_lt_one (Real.sqrt_pos.2 (by linarith))).2
      (Real.lt_sqrt_of_sq_lt (by linarith))
    have hθ₀_pos : 0 < θ₀ := Real.arctan_pos.2 (by positivity)
    have hθ₀_pi2 : θ₀ < Real.pi / 2 := Real.arctan_lt_pi_div_two t₀
    have hθ₀_lt : θ₀ < Real.pi / 4 := (Real.strictMonoOn_tan.lt_iff_lt
      ⟨by linarith [Real.pi_pos], hθ₀_pi2⟩ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ).1 (by rw [Real.tan_arctan, Real.tan_pi_div_four]; exact ht₀_lt)
    have hcos₀_pos : 0 < Real.cos θ₀ :=
      cos_pos_of_abs_lt_pi_div_two (abs_lt.2 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
    have hsin₀_pos : 0 < Real.sin (2 * θ₀) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hsqrt_1t : Real.sqrt (1 + t₀ ^ 2) = Real.sqrt (p + 2) / Real.sqrt (p + 1) := by
      rw [show 1 + t₀ ^ 2 = (p + 2) / (p + 1) by
        dsimp only [t₀]; rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
        field_simp [show (p + 1 : ℝ) ≠ 0 by linarith]; ring, Real.sqrt_div (by linarith)]
    have hcos₀_inv : (Real.cos θ₀ ^ (p + 1))⁻¹ = Real.sqrt ((1 + 1 / (p + 1)) ^ (p + 1)) := by
      rw [show Real.cos θ₀ = Real.sqrt ((p + 1) / (p + 2)) by
          dsimp only [θ₀]; rw [Real.cos_arctan, hsqrt_1t, one_div_div, Real.sqrt_div (by linarith)],
        Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), ← Real.inv_rpow (by positivity),
        inv_div, Real.sqrt_eq_rpow, show 1 + 1 / (p + 1) = (p + 2) / (p + 1) by
          field_simp [show (p + 1 : ℝ) ≠ 0 by linarith]; ring,
        ← Real.rpow_mul (by positivity), mul_comm (1 / 2 : ℝ) (p + 1)]
    have htrig_inv : (Real.sin (2 * θ₀))⁻¹ / Real.cos θ₀ ^ p =
        Real.sqrt ((p + 2) * (1 + 1 / (p + 1)) ^ (p + 1)) / 2 := by
      have hsin₀_eq : Real.sin (2 * θ₀) * Real.cos θ₀ ^ p =
          2 * Real.sin θ₀ * Real.cos θ₀ ^ (p + 1) := by
        rw [Real.sin_two_mul, Real.rpow_add hcos₀_pos, Real.rpow_one]; ring
      have hsin₀_val : Real.sin θ₀ = 1 / Real.sqrt (p + 2) := by
        dsimp only [θ₀]; rw [Real.sin_arctan, hsqrt_1t]; dsimp only [t₀]
        field_simp [Real.sqrt_ne_zero'.mpr (by positivity : 0 < p + 1),
          Real.sqrt_ne_zero'.mpr (by positivity : 0 < p + 2)]
      rw [div_eq_mul_inv, ← mul_inv, hsin₀_eq, mul_inv, mul_inv, hsin₀_val, one_div, inv_inv,
        hcos₀_inv, Real.sqrt_mul (by linarith)]; ring
    have htarget : (Real.sin (2 * θ₀))⁻¹ / Real.cos θ₀ ^ p ≤
        Real.sqrt (Real.exp 1 / 4 * (p + 3 / 2)) := by
      rw [htrig_inv, show Real.exp 1 / 4 * (p + 3 / 2) = Real.exp 1 * (p + 3 / 2) / 4 by ring,
        Real.sqrt_div (by positivity),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two] ]
      exact div_le_div_of_nonneg_right
        (Real.sqrt_le_sqrt (add_two_mul_rpow_le_exp_mul hp)) zero_le_two
    refine le_trans ?_ htarget
    by_cases hcase : θ₀ ≤ w.arg - Real.pi / 4
    · refine (norm_basicTerminant_le_rayRotation_if hp hw0 (θ := θ₀)
        (abs_lt.2 ⟨by linarith [Real.pi_pos], by linarith⟩)
        (abs_lt.2 ⟨by linarith [Real.pi_pos], by linarith⟩)).trans
        (div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hcos₀_pos.le _))
      split_ifs with hle
      · exact (one_le_inv₀ hsin₀_pos).mpr (Real.sin_le_one _)
      · have h2w_gt : Real.pi / 2 < 2 * (w.arg - θ₀) := by
          have := not_le.mp hle; rw [abs_of_nonneg (by linarith)] at this; linarith
        refine inv_anti₀ hsin₀_pos ?_
        rw [abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)),
          ← Real.sin_pi_sub (2 * θ₀), ← Real.cos_sub_pi_div_two (Real.pi - 2 * θ₀),
          ← Real.cos_sub_pi_div_two (2 * (w.arg - θ₀))]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    · have hlt : w.arg - Real.pi / 4 < θ₀ := lt_of_not_ge hcase
      have hdiff : w.arg - (w.arg - Real.pi / 4) = Real.pi / 4 := by ring
      have hray := norm_basicTerminant_le_rayRotation_if hp hw0 (θ := w.arg - Real.pi / 4)
        (abs_lt.2 ⟨by linarith [Real.pi_pos], by linarith⟩)
        (by rw [hdiff, abs_of_pos (by positivity)]; linarith [Real.pi_pos])
      rw [show |w.arg - (w.arg - Real.pi / 4)| = Real.pi / 4 by
        rw [hdiff, abs_of_pos (by positivity)], ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h] at hray
      have hpow_le := Real.rpow_le_rpow hcos₀_pos.le (Real.cos_le_cos_of_nonneg_of_le_pi
        (sub_pos.2 hw1).le (by linarith [Real.pi_pos]) hlt.le) hp.le
      exact hray.trans ((div_le_div_of_nonneg_left zero_le_one (Real.rpow_pos_of_pos hcos₀_pos p)
        hpow_le).trans (div_le_div_of_nonneg_right
        ((one_le_inv₀ hsin₀_pos).mpr (Real.sin_le_one _)) (Real.rpow_nonneg hcos₀_pos.le _)))
  rcases le_or_gt 0 z.arg with hz_nn | hz_neg
  · rw [abs_of_nonneg hz_nn] at hz1 hz2; exact hz_pos hz1 hz2
  · rw [abs_of_neg hz_neg] at hz1 hz2
    have hz_pi : z.arg ≠ Real.pi := by linarith [Real.pi_pos]
    have hbc := basicTerminant_conj (p : ℂ) hz_pi; rw [Complex.conj_ofReal p] at hbc
    rw [← Complex.norm_conj (basicTerminant (p : ℂ) z), ← hbc]
    have hca : (starRingEnd ℂ z).arg = -z.arg := by
      rw [Complex.arg_conj, ite_eq_right_iff.mpr fun h ↦ absurd h hz_pi]
    exact hz_pos (by rwa [hca]) (by rwa [hca])

end RayRotation

/-! ### 3. Proposition B.2 (`paper.tex:702-711`) -/

section PropositionB2

/-- Midpoint representation of `basicTerminantSheet p w` in terms of `upperGammaSheet` at
`w ± (π / 2) * I`. -/
theorem basicTerminantSheet_eq_midpoint (p w : ℂ) :
    basicTerminantSheet p w =
      (Complex.exp (p * (w - Real.pi / 2 * Complex.I) +
          Complex.exp (w - Real.pi / 2 * Complex.I)) *
        Complex.upperGammaSheet (1 - p) (w - Real.pi / 2 * Complex.I) +
       Complex.exp (p * (w + Real.pi / 2 * Complex.I) +
          Complex.exp (w + Real.pi / 2 * Complex.I)) *
        Complex.upperGammaSheet (1 - p) (w + Real.pi / 2 * Complex.I)) / 2 := by
  have hpi2 : Complex.exp ((Real.pi / 2 : ℂ) * Complex.I) = Complex.I := by
    rw [show (Real.pi / 2 : ℂ) * Complex.I = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
      push_cast; rfl, Complex.exp_ofReal_mul_I]
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hpi2n : Complex.exp (-((Real.pi / 2 : ℂ) * Complex.I)) = -Complex.I := by
    rw [Complex.exp_neg, hpi2, inv_I]
  have h12I : 1 / (2 * Complex.I) = Complex.exp (-((Real.pi / 2 : ℂ) * Complex.I)) / 2 := by
    rw [hpi2n]; field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; norm_num
  have hc1 : Complex.exp (p * w) * (1 / (2 * Complex.I)) *
      Complex.exp (Real.pi / 2 * Complex.I * (1 - p) - Complex.exp w * Complex.I) =
      Complex.exp (p * (w - Real.pi / 2 * Complex.I) +
        Complex.exp (w - Real.pi / 2 * Complex.I)) / 2 := by
    rw [h12I, mul_div_assoc', div_mul_eq_mul_div, ← Complex.exp_add, ← Complex.exp_add,
      sub_eq_add_neg w _, Complex.exp_add w _, hpi2n]; congr 2; ring
  have hc2 : -(Complex.exp (p * w) * (1 / (2 * Complex.I)) *
      Complex.exp (-(Real.pi / 2 * Complex.I * (1 - p)) + Complex.exp w * Complex.I)) =
      Complex.exp (p * (w + Real.pi / 2 * Complex.I) +
        Complex.exp (w + Real.pi / 2 * Complex.I)) / 2 := by
    rw [show -(Complex.exp (p * w) * (1 / (2 * Complex.I)) *
        Complex.exp (-(Real.pi / 2 * Complex.I * (1 - p)) + Complex.exp w * Complex.I)) =
        Complex.exp (p * w) * (Complex.exp ((Real.pi / 2 : ℂ) * Complex.I) / 2) *
          Complex.exp (-(Real.pi / 2 * Complex.I * (1 - p)) + Complex.exp w * Complex.I) by
        rw [hpi2]; field_simp [Complex.I_ne_zero]; rw [Complex.I_sq],
      mul_div_assoc', div_mul_eq_mul_div, ← Complex.exp_add, ← Complex.exp_add, Complex.exp_add w _,
      hpi2]; congr 2; ring
  rw [basicTerminantSheet_def, Complex.genTrigAuxFSheet_def]
  linear_combination Complex.upperGammaSheet (1 - p) (w - Real.pi / 2 * Complex.I) * hc1 +
    Complex.upperGammaSheet (1 - p) (w + Real.pi / 2 * Complex.I) * hc2

private lemma norm_exp_mul_upperGammaSheet_le_of_bound {p u : ℂ} (hp : 0 < p.re)
    (hu : |u.im| < Real.pi) {C : ℝ}
    (hslit : ∀ t ∈ Ioi (0 : ℝ), 1 + (t : ℂ) * Complex.exp (-u) ∈ Complex.slitPlane)
    (hbd : ∀ t ∈ Ioi (0 : ℝ), ‖(1 + (t : ℂ) * Complex.exp (-u)) ^ (-p)‖ ≤ C) :
    ‖Complex.exp (p * u + Complex.exp u) * Complex.upperGammaSheet (1 - p) u‖ ≤ C := by
  have hk := Complex.upperGammaSheet_eq_kummer_integral (a := 1 - p)
    (by rw [Complex.sub_re, Complex.one_re]; linarith) hu
  rw [show 1 - (1 - p) = p by ring, show (1 - p) - 1 = -p by ring] at hk; rw [hk]
  refine (norm_integral_Ioi_rpow_exp_le zero_lt_one zero_lt_one (K := C)
    (f := fun t : ℝ ↦ (Real.exp (-t) : ℂ) * (1 + (t : ℂ) * Complex.exp (-u)) ^ (-p))
    ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousOn.mul
      ((continuousOn_const.add
        (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)).cpow_const hslit))
    fun t (ht : 0 < t) ↦ ?_).trans_eq (by simp)
  rw [sub_self, Real.rpow_zero, one_mul, one_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (hbd t ht) (Real.exp_pos _).le

private lemma kummer_denom_parts (u : ℂ) (t : ℝ) :
    let v : ℂ := 1 + (t : ℂ) * Complex.exp (-u)
    let r : ℝ := t * Real.exp (-u.re)
    v.re = 1 + r * Real.cos u.im ∧ v.im = -(r * Real.sin u.im) ∧
      ‖v‖ ^ 2 = (r + Real.cos u.im) ^ 2 + Real.sin u.im ^ 2 ∧
      ‖v‖ * Real.sin (v.arg + u.im) = Real.sin u.im := by
  intro v r
  have hv_eq : v = 1 + (r : ℂ) * Complex.exp (((-u.im : ℝ) : ℂ) * Complex.I) := by
    have hexp : Complex.exp (-u) =
        (Real.exp (-u.re) : ℂ) * Complex.exp (((-u.im : ℝ) : ℂ) * Complex.I) := by
      rw [show -u = ((-u.re : ℝ) : ℂ) + ((-u.im : ℝ) : ℂ) * Complex.I by
        apply Complex.ext <;> simp, Complex.exp_add, Complex.ofReal_exp]
    dsimp only [v, r]; rw [hexp, Complex.ofReal_mul]; ring
  have hre : v.re = 1 + r * Real.cos u.im := by
    rw [hv_eq, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have him : v.im = -(r * Real.sin u.im) := by
    rw [hv_eq, Complex.add_im, Complex.one_im, zero_add, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg, mul_neg]
  have hnsq : ‖v‖ ^ 2 = (r + Real.cos u.im) ^ 2 + Real.sin u.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    nlinarith [Real.cos_sq_add_sin_sq u.im, sq_nonneg r]
  have hrot1 : (v * Complex.exp ((u.im : ℂ) * Complex.I)).im = Real.sin u.im := by
    rw [hv_eq, add_mul, mul_assoc, ← Complex.exp_add, show (((-u.im : ℝ) : ℂ) * Complex.I +
        (u.im : ℂ) * Complex.I) = 0 by push_cast; ring, Complex.exp_zero]; simp
  have hrot2 : (v * Complex.exp ((u.im : ℂ) * Complex.I)).im = ‖v‖ * Real.sin (v.arg + u.im) := by
    conv_lhs => arg 1; lhs; rw [← Complex.norm_mul_exp_arg_mul_I v]
    rw [mul_assoc, ← Complex.exp_add, show (v.arg : ℂ) * Complex.I + (u.im : ℂ) * Complex.I =
        ((v.arg + u.im : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  exact ⟨hre, him, hnsq, hrot2.symm.trans hrot1⟩

private lemma cpow_neg_norm_le {v p : ℂ} (hv0 : v ≠ 0) {C B : ℝ} (hpow : ‖v‖ ^ (-p.re) ≤ C)
    (hC : 0 ≤ C) (harg : p.im * v.arg ≤ max 0 B) : ‖v ^ (-p)‖ ≤ C * max 1 (Real.exp B) := by
  rw [Complex.norm_cpow_of_ne_zero hv0, Complex.neg_re, Complex.neg_im, div_eq_mul_inv,
    ← Real.exp_neg, show -(v.arg * -p.im) = p.im * v.arg by ring]
  refine (mul_le_mul hpow (Real.exp_le_exp.2 harg) (Real.exp_pos _).le hC).trans_eq ?_
  congr 1; rcases le_total 0 B with h0 | h0
  · rw [max_eq_right h0, max_eq_right (Real.one_le_exp h0)]
  · rw [max_eq_left h0, Real.exp_zero, max_eq_left (Real.exp_le_one_iff.2 h0)]

/-- Kummer integral estimate on the strip `|u.im| ≤ π / 2`:
`‖exp (p * u + exp u) * upperGammaSheet (1 - p) u‖ ≤ max 1 (exp (-p.im * u.im))`. -/
theorem norm_exp_mul_upperGammaSheet_le_kummer {p u : ℂ} (hp : 0 < p.re)
    (hu : |u.im| ≤ Real.pi / 2) :
    ‖Complex.exp (p * u + Complex.exp u) * Complex.upperGammaSheet (1 - p) u‖ ≤
      max 1 (Real.exp (-p.im * u.im)) := by
  have hnonpos : ∀ {q w : ℂ}, 0 < q.re → -(Real.pi / 2) ≤ w.im → w.im ≤ 0 →
      ‖Complex.exp (q * w + Complex.exp w) * Complex.upperGammaSheet (1 - q) w‖ ≤
        max 1 (Real.exp (-q.im * w.im)) := by
    intro q w hq hw1 hw2
    refine norm_exp_mul_upperGammaSheet_le_of_bound hq
        ((abs_le.2 ⟨hw1, by linarith⟩).trans_lt (by linarith [Real.pi_pos]))
        (fun t (ht : 0 < t) ↦ ?_) (fun t (ht : 0 < t) ↦ ?_)
    · obtain ⟨hre, _, _, _⟩ := kummer_denom_parts w t
      have hcos : 0 ≤ Real.cos w.im := Real.cos_nonneg_of_mem_Icc ⟨hw1, by linarith⟩
      exact Complex.mem_slitPlane_iff.2 (Or.inl (by rw [hre]; positivity))
    · obtain ⟨hre, him, _, hrot⟩ := kummer_denom_parts w t
      let v := 1 + (t : ℂ) * Complex.exp (-w)
      have hcos : 0 ≤ Real.cos w.im := Real.cos_nonneg_of_mem_Icc ⟨hw1, by linarith⟩
      have hv_re : 1 ≤ v.re := by
        dsimp only [v]; rw [hre]; exact le_add_of_nonneg_right (by positivity)
      have hv_norm : 1 ≤ ‖v‖ := hv_re.trans (Complex.re_le_norm v)
      have hv0 : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv_norm; linarith
      have hsin_w : Real.sin w.im ≤ 0 := by
        have h := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.2 hw2) (by linarith)
        rw [Real.sin_neg] at h; linarith
      have hv_im : 0 ≤ v.im := by
        dsimp only [v]; rw [him]
        exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity) hsin_w)
      have hv_arg_lt : v.arg < Real.pi / 2 :=
        (abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (by linarith)))).2
      have hv_arg_le : v.arg ≤ -w.im := by
        by_contra hlt; push Not at hlt
        have hpos_mul : 0 < ‖v‖ * Real.sin (v.arg + w.im) := mul_pos (by linarith)
          (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos]))
        change ‖v‖ * Real.sin (v.arg + w.im) = Real.sin w.im at hrot; linarith
      have hexp_arg : q.im * v.arg ≤ max 0 (-q.im * w.im) := by
        rcases le_or_gt 0 q.im with hqi | hqi
        · exact (mul_le_mul_of_nonneg_left hv_arg_le hqi).trans
            (by rw [mul_neg, neg_mul]; exact le_max_right _ _)
        · exact (mul_nonpos_of_nonpos_of_nonneg hqi.le (Complex.arg_nonneg_iff.2 hv_im)).trans
            (le_max_left _ _)
      simpa only [one_mul] using cpow_neg_norm_le hv0
        (Real.rpow_le_one_of_one_le_of_nonpos hv_norm (neg_nonpos.2 hq.le)) zero_le_one hexp_arg
  rcases le_or_gt u.im 0 with him | him
  · exact hnonpos hp (abs_le.1 hu).1 him
  · have hconj : Complex.exp (p * u + Complex.exp u) * Complex.upperGammaSheet (1 - p) u =
        starRingEnd ℂ (Complex.exp (starRingEnd ℂ p * starRingEnd ℂ u +
          Complex.exp (starRingEnd ℂ u)) *
          Complex.upperGammaSheet (1 - starRingEnd ℂ p) (starRingEnd ℂ u)) := by
      rw [map_mul, ← Complex.exp_conj, map_add, map_mul, ← Complex.exp_conj,
        ← Complex.upperGammaSheet_conj]; simp
    rw [hconj, Complex.norm_conj]
    simpa only [Complex.conj_im, neg_mul, mul_neg, neg_neg] using
      hnonpos (q := starRingEnd ℂ p) (w := starRingEnd ℂ u) (by simpa using hp)
        (by rw [Complex.conj_im]; linarith [(abs_le.1 hu).2]) (by rw [Complex.conj_im]; linarith)

/-- Kummer integral estimate on `π / 2 ≤ u.im < π`:
`‖exp (p * u + exp u) * upperGammaSheet (1 - p) u‖ ≤`
`(sin u.im)⁻¹ ^ p.re * max 1 (exp (-p.im * u.im))`. -/
theorem norm_exp_mul_upperGammaSheet_le_kummer_upper {p u : ℂ} (hp : 0 < p.re)
    (hu1 : Real.pi / 2 ≤ u.im) (hu2 : u.im < Real.pi) :
    ‖Complex.exp (p * u + Complex.exp u) * Complex.upperGammaSheet (1 - p) u‖ ≤
      (Real.sin u.im)⁻¹ ^ p.re * max 1 (Real.exp (-p.im * u.im)) := by
  have hsin_pos : 0 < Real.sin u.im :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) hu2
  refine norm_exp_mul_upperGammaSheet_le_of_bound hp
      (abs_lt.2 ⟨by linarith [Real.pi_pos], hu2⟩)
      (fun t (ht : 0 < t) ↦ ?_) (fun t (ht : 0 < t) ↦ ?_)
  · obtain ⟨_, him, _, _⟩ := kummer_denom_parts u t
    exact Complex.mem_slitPlane_iff.2 (Or.inr (by rw [him]; exact neg_ne_zero.2 (by positivity)))
  · obtain ⟨_, him, hnsq, hrot⟩ := kummer_denom_parts u t
    let v := 1 + (t : ℂ) * Complex.exp (-u)
    have hv_ge : Real.sin u.im ≤ ‖v‖ := le_of_sq_le_sq
      (by dsimp only [v]; rw [hnsq]; exact le_add_of_nonneg_left (sq_nonneg _)) (norm_nonneg _)
    have hv0 : v ≠ 0 := by intro h0; rw [h0, norm_zero] at hv_ge; linarith
    have hv_arg_neg : v.arg < 0 :=
      Complex.arg_neg_iff.2 (by dsimp only [v]; rw [him]; exact neg_lt_zero.2 (by positivity))
    have hv_arg_ge : -u.im ≤ v.arg := by
      by_contra hlt; push Not at hlt
      have hneg_sin : Real.sin (v.arg + u.im) < 0 := by
        rw [← neg_neg (v.arg + u.im), Real.sin_neg, neg_lt_zero]
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith)
          (by linarith [Complex.neg_pi_lt_arg v, hu1, Real.pi_pos])
      have hneg_mul := mul_neg_of_pos_of_neg (lt_of_lt_of_le hsin_pos hv_ge) hneg_sin
      change ‖v‖ * Real.sin (v.arg + u.im) = Real.sin u.im at hrot; linarith
    have hpow_le : ‖v‖ ^ (-p.re) ≤ (Real.sin u.im)⁻¹ ^ p.re := by
      rw [Real.inv_rpow hsin_pos.le, ← Real.rpow_neg hsin_pos.le]
      exact Real.rpow_le_rpow_of_nonpos hsin_pos hv_ge (neg_nonpos.2 hp.le)
    have hexp_arg : p.im * v.arg ≤ max 0 (-p.im * u.im) := by
      rcases le_or_gt 0 p.im with hpi | hpi
      · exact (mul_nonpos_of_nonneg_of_nonpos hpi hv_arg_neg.le).trans (le_max_left _ _)
      · exact (mul_le_mul_of_nonpos_left hv_arg_ge hpi.le).trans
          (by rw [mul_neg, neg_mul]; exact le_max_right _ _)
    exact cpow_neg_norm_le hv0 hpow_le (by positivity) hexp_arg

/-- Stieltjes integral estimate on `|u.im| ≤ π / 2`:
`‖exp (p * u + exp u) * upperGammaSheet (1 - p) u‖ ≤ Real.Gamma p.re / ‖Complex.Gamma p‖`. -/
theorem norm_exp_mul_upperGammaSheet_le_stieltjes {p u : ℂ} (hp : 0 < p.re)
    (hu : |u.im| ≤ Real.pi / 2) :
    ‖Complex.exp (p * u + Complex.exp u) * Complex.upperGammaSheet (1 - p) u‖ ≤
      Real.Gamma p.re / ‖Complex.Gamma p‖ := by
  have hst := Complex.upperGammaSheet_eq_stieltjes_integral (a := 1 - p)
    (by rw [Complex.sub_re, Complex.one_re]; linarith) (hu.trans_lt (by linarith [Real.pi_pos]))
  have hpref : Complex.exp (p * u + Complex.exp u) *
      (Complex.exp ((1 - p - 1) * u - Complex.exp u) / Complex.Gamma (1 - (1 - p))) =
      1 / Complex.Gamma p := by
    rw [show 1 - (1 - p) = p by ring, mul_div_assoc', ← Complex.exp_add,
      show p * u + Complex.exp u + ((1 - p - 1) * u - Complex.exp u) = 0 by ring,
      Complex.exp_zero, one_div]
  rw [hst, ← mul_assoc, hpref, show -(1 - p) = p - 1 by ring, norm_mul, one_div, norm_inv]
  have hcos : 0 ≤ Real.cos u.im := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [(abs_le.1 hu).1], by linarith [(abs_le.1 hu).2]⟩
  have hden_ge : ∀ s : ℝ, 0 ≤ s → 1 ≤ ‖1 + (s : ℂ) * Complex.exp (-u)‖ := fun s hs ↦ by
    obtain ⟨hre, _, _, _⟩ := kummer_denom_parts u s
    exact le_trans (le_add_of_nonneg_right (by positivity)) (hre ▸ Complex.re_le_norm _)
  have hle := norm_integral_Ioi_rpow_exp_le hp zero_lt_one (K := 1)
    (f := fun s : ℝ ↦ (s : ℂ) ^ (p - 1) * (Real.exp (-s) : ℂ) / (1 + (s : ℂ) * Complex.exp (-u)))
    (((Complex.continuous_ofReal.continuousOn.cpow_const fun (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) ↦
      Complex.ofReal_mem_slitPlane.2 hs).mul
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousOn).div
      (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
      fun (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) h0 ↦ by
        have h := hden_ge s hs.le; rw [h0, norm_zero] at h; linarith)
    fun s (hs : 0 < s) ↦ by
      rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hs, Complex.sub_re,
        Complex.one_re, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        div_eq_mul_inv, one_mul, mul_one]
      exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (hden_ge s hs.le))
  rw [Real.one_rpow, one_mul, mul_one] at hle
  rw [div_eq_mul_inv, mul_comm (Real.Gamma p.re)]
  exact mul_le_mul_of_nonneg_left hle (inv_nonneg.2 (norm_nonneg (Complex.Gamma p)))

private lemma propB2_midpoint_le {p z : ℂ} (hz0 : z ≠ 0) {B₁ B₂ : ℝ}
    (h1 : ‖Complex.exp (p * (Complex.log z - Real.pi / 2 * Complex.I) +
        Complex.exp (Complex.log z - Real.pi / 2 * Complex.I)) *
        Complex.upperGammaSheet (1 - p) (Complex.log z - Real.pi / 2 * Complex.I)‖ ≤ B₁)
    (h2 : ‖Complex.exp (p * (Complex.log z + Real.pi / 2 * Complex.I) +
        Complex.exp (Complex.log z + Real.pi / 2 * Complex.I)) *
        Complex.upperGammaSheet (1 - p) (Complex.log z + Real.pi / 2 * Complex.I)‖ ≤ B₂) :
    ‖basicTerminant p z‖ ≤ (B₁ + B₂) / 2 := by
  rw [basicTerminant_of_ne_zero p hz0, basicTerminantSheet_eq_midpoint, norm_div,
    show ‖(2 : ℂ)‖ = 2 by norm_num]
  exact div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add h1 h2)) zero_le_two

private lemma propB2_nonneg_im {p z : ℂ} (hz1 : 0 ≤ z.arg) (hz2 : z.arg < Real.pi / 2) :
    let u₁ := Complex.log z - Real.pi / 2 * Complex.I
    let u₂ := Complex.log z + Real.pi / 2 * Complex.I
    |u₁.im| ≤ Real.pi / 2 ∧ Real.pi / 2 ≤ u₂.im ∧ u₂.im < Real.pi ∧
      -p.im * u₁.im = p.im * (Real.pi / 2 - z.arg) ∧
      -p.im * u₂.im = p.im * (-(Real.pi / 2) - z.arg) ∧ Real.sin u₂.im = Real.cos z.arg := by
  have hu₁ : (Complex.log z - Real.pi / 2 * Complex.I).im = z.arg - Real.pi / 2 := by
    simp [Complex.log_im]
  have hu₂ : (Complex.log z + Real.pi / 2 * Complex.I).im = z.arg + Real.pi / 2 := by
    simp [Complex.log_im]
  exact ⟨by rw [hu₁]; exact abs_le.2 ⟨by linarith, by linarith⟩, by linarith, by linarith,
    by rw [hu₁]; ring, by rw [hu₂]; ring, by rw [hu₂, Real.sin_add_pi_div_two]⟩

/-- **Proposition B.2**, first inequality (`paper.tex:704`, upper sign): for `0 < p.re` and
`0 ≤ z.arg < π / 2`. -/
theorem norm_basicTerminant_le_sec_add_half_of_nonneg_arg {p z : ℂ} (hp : 0 < p.re)
    (hz1 : 0 ≤ z.arg) (hz2 : z.arg < Real.pi / 2) :
    ‖basicTerminant p z‖ ≤
      (1 / 2 : ℝ) * (Real.cos z.arg)⁻¹ ^ p.re *
          max 1 (Real.exp (p.im * (-(Real.pi / 2) - z.arg))) +
        (1 / 2 : ℝ) * max 1 (Real.exp (p.im * (Real.pi / 2 - z.arg))) := by
  by_cases hz0 : z = 0
  · subst hz0; simp only [basicTerminant_zero_right, norm_zero, Complex.arg_zero, Real.cos_zero,
      inv_one, Real.one_rpow]; positivity
  · obtain ⟨hu₁, hu₂_1, hu₂_2, him1, him2, hsin2⟩ := propB2_nonneg_im (p := p) hz1 hz2
    have h1 := norm_exp_mul_upperGammaSheet_le_kummer hp hu₁
    have h2 := norm_exp_mul_upperGammaSheet_le_kummer_upper hp hu₂_1 hu₂_2
    rw [him1] at h1; rw [him2, hsin2] at h2
    exact (propB2_midpoint_le hz0 h1 h2).trans_eq (by ring)

/-- **Proposition B.2**, second inequality (`paper.tex:708`, upper sign): for `0 < p.re` and
`0 ≤ z.arg < π / 2`. -/
theorem norm_basicTerminant_le_sec_add_half_gamma_of_nonneg_arg {p z : ℂ} (hp : 0 < p.re)
    (hz1 : 0 ≤ z.arg) (hz2 : z.arg < Real.pi / 2) :
    ‖basicTerminant p z‖ ≤
      (1 / 2 : ℝ) * (Real.cos z.arg)⁻¹ ^ p.re *
          max 1 (Real.exp (p.im * (-(Real.pi / 2) - z.arg))) +
        Real.Gamma p.re / (2 * ‖Complex.Gamma p‖) := by
  by_cases hz0 : z = 0
  · subst hz0; simp only [basicTerminant_zero_right, norm_zero, Complex.arg_zero, Real.cos_zero,
      inv_one, Real.one_rpow]
    have hGp := (Real.Gamma_pos_of_pos hp).le; positivity
  · obtain ⟨hu₁, hu₂_1, hu₂_2, _, him2, hsin2⟩ := propB2_nonneg_im (p := p) hz1 hz2
    have h2 := norm_exp_mul_upperGammaSheet_le_kummer_upper hp hu₂_1 hu₂_2
    rw [him2, hsin2] at h2
    exact (propB2_midpoint_le hz0 (norm_exp_mul_upperGammaSheet_le_stieltjes hp hu₁) h2).trans_eq
      (by ring)

private lemma propB2_conj (p : ℂ) {z : ℂ} (hz1 : -(Real.pi / 2) < z.arg) (hz2 : z.arg ≤ 0) :
    ‖basicTerminant p z‖ = ‖basicTerminant (starRingEnd ℂ p) (starRingEnd ℂ z)‖ ∧
      (starRingEnd ℂ z).arg = -z.arg ∧
      0 ≤ (starRingEnd ℂ z).arg ∧ (starRingEnd ℂ z).arg < Real.pi / 2 := by
  have hz_pi : z.arg ≠ Real.pi := by linarith [Real.pi_pos]
  have harg : (starRingEnd ℂ z).arg = -z.arg := by
    rw [Complex.arg_conj, ite_eq_right_iff.mpr fun h ↦ absurd h hz_pi]
  exact ⟨by rw [basicTerminant_conj p hz_pi, Complex.norm_conj], harg, by linarith, by linarith⟩

/-- **Proposition B.2**, first inequality (`paper.tex:704`, lower sign): for `0 < p.re` and
`-π / 2 < z.arg ≤ 0`. -/
theorem norm_basicTerminant_le_sec_add_half_of_nonpos_arg {p z : ℂ} (hp : 0 < p.re)
    (hz1 : -(Real.pi / 2) < z.arg) (hz2 : z.arg ≤ 0) :
    ‖basicTerminant p z‖ ≤
      (1 / 2 : ℝ) * (Real.cos z.arg)⁻¹ ^ p.re *
          max 1 (Real.exp (p.im * (Real.pi / 2 - z.arg))) +
        (1 / 2 : ℝ) * max 1 (Real.exp (p.im * (-(Real.pi / 2) - z.arg))) := by
  obtain ⟨hc, harg, h1, h2⟩ := propB2_conj p hz1 hz2
  rw [hc]; simpa only [harg, Real.cos_neg, Complex.conj_re, Complex.conj_im,
    show (-p.im) * (-(Real.pi / 2) - -z.arg) = p.im * (Real.pi / 2 - z.arg) by ring,
    show (-p.im) * (Real.pi / 2 - -z.arg) = p.im * (-(Real.pi / 2) - z.arg) by ring] using
    norm_basicTerminant_le_sec_add_half_of_nonneg_arg (p := starRingEnd ℂ p)
      (z := starRingEnd ℂ z) (by simpa using hp) h1 h2

/-- **Proposition B.2**, second inequality (`paper.tex:708`, lower sign): for `0 < p.re` and
`-π / 2 < z.arg ≤ 0`. -/
theorem norm_basicTerminant_le_sec_add_half_gamma_of_nonpos_arg {p z : ℂ} (hp : 0 < p.re)
    (hz1 : -(Real.pi / 2) < z.arg) (hz2 : z.arg ≤ 0) :
    ‖basicTerminant p z‖ ≤
      (1 / 2 : ℝ) * (Real.cos z.arg)⁻¹ ^ p.re *
          max 1 (Real.exp (p.im * (Real.pi / 2 - z.arg))) +
        Real.Gamma p.re / (2 * ‖Complex.Gamma p‖) := by
  obtain ⟨hc, harg, h1, h2⟩ := propB2_conj p hz1 hz2
  rw [hc]; simpa only [harg, Real.cos_neg, Complex.conj_re, Complex.conj_im, Complex.Gamma_conj,
    Complex.norm_conj,
    show (-p.im) * (-(Real.pi / 2) - -z.arg) = p.im * (Real.pi / 2 - z.arg) by ring] using
    norm_basicTerminant_le_sec_add_half_gamma_of_nonneg_arg (p := starRingEnd ℂ p)
      (z := starRingEnd ℂ z) (by simpa using hp) h1 h2

end PropositionB2

/-! ### 4. Proposition B.3 (`\label{eq86}`, `paper.tex:715-725`) -/

section PropositionB3

/-- The 6-case open-interval admissibility predicate for the optimal ray-rotation angle `θ`
of Proposition B.3 (`paper.tex:724`) as a function of `φ = z.arg`. -/
def terminantOptimalAngleMem (φ θ : ℝ) : Prop :=
  (Real.pi / 4 < φ ∧ φ < Real.pi / 2 ∧ 0 < θ ∧ θ < -(Real.pi / 4) + φ) ∨
  (Real.pi / 2 ≤ φ ∧ φ < 3 * Real.pi / 4 ∧ -(Real.pi / 2) + φ < θ ∧ θ < -(Real.pi / 4) + φ) ∨
  (3 * Real.pi / 4 ≤ φ ∧ φ < Real.pi ∧ -(Real.pi / 2) + φ < θ ∧ θ < Real.pi / 2) ∨
  (-(Real.pi / 2) < φ ∧ φ < -(Real.pi / 4) ∧ Real.pi / 4 + φ < θ ∧ θ < 0) ∨
  (-(3 * Real.pi / 4) < φ ∧ φ ≤ -(Real.pi / 2) ∧ Real.pi / 4 + φ < θ ∧ θ < Real.pi / 2 + φ) ∨
  (-Real.pi < φ ∧ φ ≤ -(3 * Real.pi / 4) ∧ -(Real.pi / 2) < θ ∧ θ < Real.pi / 2 + φ)

/-- Unfolding lemma for `terminantOptimalAngleMem`. -/
theorem terminantOptimalAngleMem_def (φ θ : ℝ) :
    terminantOptimalAngleMem φ θ =
      ((Real.pi / 4 < φ ∧ φ < Real.pi / 2 ∧ 0 < θ ∧ θ < -(Real.pi / 4) + φ) ∨
      (Real.pi / 2 ≤ φ ∧ φ < 3 * Real.pi / 4 ∧ -(Real.pi / 2) + φ < θ ∧ θ < -(Real.pi / 4) + φ) ∨
      (3 * Real.pi / 4 ≤ φ ∧ φ < Real.pi ∧ -(Real.pi / 2) + φ < θ ∧ θ < Real.pi / 2) ∨
      (-(Real.pi / 2) < φ ∧ φ < -(Real.pi / 4) ∧ Real.pi / 4 + φ < θ ∧ θ < 0) ∨
      (-(3 * Real.pi / 4) < φ ∧ φ ≤ -(Real.pi / 2) ∧ Real.pi / 4 + φ < θ ∧ θ < Real.pi / 2 + φ) ∨
      (-Real.pi < φ ∧ φ ≤ -(3 * Real.pi / 4) ∧ -(Real.pi / 2) < θ ∧ θ < Real.pi / 2 + φ)) := by
  with_unfolding_all rfl

/-- On `π / 4 < φ < π`, `terminantOptimalAngleMem φ θ` simplifies to
`max 0 (φ - π / 2) < θ ∧ θ < min (φ - π / 4) (π / 2)`. -/
theorem terminantOptimalAngleMem_pos_iff {φ θ : ℝ} (hφ1 : Real.pi / 4 < φ) (hφ2 : φ < Real.pi) :
    terminantOptimalAngleMem φ θ ↔
      max 0 (φ - Real.pi / 2) < θ ∧ θ < min (φ - Real.pi / 4) (Real.pi / 2) := by
  rw [terminantOptimalAngleMem_def]; constructor
  · rintro (h | h | h | h | h | h) <;>
      exact ⟨max_lt (by linarith) (by linarith), lt_min (by linarith) (by linarith)⟩
  · intro ⟨hlo, hhi⟩
    have hlo0 := lt_of_le_of_lt (le_max_left _ _) hlo
    have hhi1 := lt_of_lt_of_le hhi (min_le_right _ _)
    rcases lt_or_ge φ (Real.pi / 2) with h1 | h1
    · exact Or.inl ⟨hφ1, h1, hlo0, by linarith [lt_of_lt_of_le hhi (min_le_left _ _)]⟩
    · rcases lt_or_ge φ (3 * Real.pi / 4) with h2 | h2
      · exact Or.inr (Or.inl ⟨h1, h2, by linarith [lt_of_le_of_lt (le_max_right _ _) hlo],
          by linarith [lt_of_lt_of_le hhi (min_le_left _ _)]⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h2, hφ2, by linarith [lt_of_le_of_lt (le_max_right _ _) hlo],
          hhi1⟩))

/-- Reflection symmetry of `terminantOptimalAngleMem`. -/
@[simp] theorem terminantOptimalAngleMem_neg_iff (φ θ : ℝ) :
    terminantOptimalAngleMem (-φ) (-θ) ↔ terminantOptimalAngleMem φ θ := by
  simp only [terminantOptimalAngleMem_def]; constructor <;>
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
        ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by linarith, by linarith, by linarith, by linarith⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨by linarith, by linarith, by linarith, by linarith⟩))))
    · exact Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩
    · exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩))

private lemma optimalRayEquation_iff {p φ θ : ℝ} (hcos : Real.cos θ ≠ 0)
    (hsin : Real.sin (2 * (φ - θ)) ≠ 0) :
    (p + 2) * Real.cos (2 * φ - 3 * θ) = (p - 2) * Real.cos (2 * φ - θ) ↔
      p * Real.tan θ = 2 * Real.tan (2 * (φ - θ) - Real.pi / 2) := by
  let α : ℝ := 2 * (φ - θ); have hsin' : Real.sin α ≠ 0 := hsin
  have hsin_s : Real.sin (α - Real.pi / 2) = -Real.cos α := by
    rw [Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
  have hcos_s : Real.cos (α - Real.pi / 2) = Real.sin α := by
    rw [Real.cos_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
  have hlhs : (p + 2) * Real.cos (2 * φ - 3 * θ) - (p - 2) * Real.cos (2 * φ - θ) =
      2 * p * Real.sin α * Real.sin θ + 4 * Real.cos α * Real.cos θ := by
    rw [show 2 * φ - 3 * θ = α - θ by dsimp only [α]; ring,
      show 2 * φ - θ = α + θ by dsimp only [α]; ring, Real.cos_sub, Real.cos_add]; ring
  have hrhs : p * Real.tan θ - 2 * Real.tan (α - Real.pi / 2) =
      (2 * p * Real.sin α * Real.sin θ + 4 * Real.cos α * Real.cos θ) /
        (2 * Real.cos θ * Real.sin α) := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, hsin_s, hcos_s]
    field_simp [hcos, hsin']; ring
  have hden : 2 * Real.cos θ * Real.sin α ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hcos) hsin'
  rw [← sub_eq_zero, hlhs, ← sub_eq_zero (b := 2 * Real.tan _), hrhs, div_eq_zero_iff,
    or_iff_left hden]

/-- Existence and uniqueness of the optimal ray-rotation angle `θ` in Proposition B.3
(`paper.tex:715-725`) for `0 < p` and `π / 4 < |φ| < π`. -/
theorem existsUnique_optimalRayAngle {p φ : ℝ} (hp : 0 < p) (hφ1 : Real.pi / 4 < |φ|)
    (hφ2 : |φ| < Real.pi) :
    ∃! θ : ℝ, terminantOptimalAngleMem φ θ ∧
      (p + 2) * Real.cos (2 * φ - 3 * θ) = (p - 2) * Real.cos (2 * φ - θ) := by
  have hpos_case : ∀ {ψ : ℝ}, Real.pi / 4 < ψ → ψ < Real.pi →
      ∃! θ : ℝ, terminantOptimalAngleMem ψ θ ∧
        (p + 2) * Real.cos (2 * ψ - 3 * θ) = (p - 2) * Real.cos (2 * ψ - θ) := by
    intro ψ hψ1 hψ2
    let a : ℝ := max 0 (ψ - Real.pi / 2); let b : ℝ := min (ψ - Real.pi / 4) (Real.pi / 2)
    have ha0 : 0 ≤ a := le_max_left _ _; have ha_psi : ψ - Real.pi / 2 ≤ a := le_max_right _ _
    have hb_psi : b ≤ ψ - Real.pi / 4 := min_le_left _ _
    have hbpi : b ≤ Real.pi / 2 := min_le_right _ _
    have hab : a < b := max_lt (lt_min (by linarith) (by linarith [Real.pi_pos]))
      (lt_min (by linarith) (by linarith))
    let K : ℝ → ℝ := fun θ ↦ p * Real.tan θ - 2 * Real.tan (2 * (ψ - θ) - Real.pi / 2)
    have hθ_in : ∀ {θ : ℝ}, θ ∈ Ioo a b → θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun hθ ↦
      ⟨by linarith [hθ.1, ha0, Real.pi_pos], hθ.2.trans_le hbpi⟩
    have hα_in : ∀ {θ : ℝ}, θ ∈ Ioo a b →
        2 * (ψ - θ) - Real.pi / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun hθ ↦
      ⟨by linarith [hθ.2.trans_le hb_psi, Real.pi_pos], by linarith [ha_psi.trans_lt hθ.1]⟩
    have hK_iff : ∀ {θ : ℝ}, θ ∈ Ioo a b →
        ((p + 2) * Real.cos (2 * ψ - 3 * θ) = (p - 2) * Real.cos (2 * ψ - θ) ↔ K θ = 0) :=
      fun hθ ↦ (optimalRayEquation_iff (Real.cos_pos_of_mem_Ioo (hθ_in hθ)).ne'
        (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.2.trans_le hb_psi])
          (by linarith [ha_psi.trans_lt hθ.1])).ne').trans sub_eq_zero.symm
    have hK_mono : StrictMonoOn K (Ioo a b) := fun θ₁ h₁ θ₂ h₂ hlt ↦ by
      have h1 := Real.strictMonoOn_tan (hθ_in h₁) (hθ_in h₂) hlt
      have h2 := Real.strictMonoOn_tan (hα_in h₂) (hα_in h₁) (by linarith)
      dsimp only [K]; nlinarith
    have hK_cont : ContinuousOn K (Ioo a b) :=
      (continuousOn_const.mul (Real.continuousOn_tan_Ioo.mono fun _ hθ ↦ hθ_in hθ)).sub
        (continuousOn_const.mul (Real.continuousOn_tan_Ioo.comp
          (Continuous.continuousOn (by fun_prop)) fun _ hθ ↦ hα_in hθ))
    have hK_contAt : ∀ {θ : ℝ}, θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) →
        2 * (ψ - θ) - Real.pi / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) → ContinuousAt K θ :=
      fun hθ hα ↦ (continuousAt_const.mul (Real.continuousOn_tan_Ioo.continuousAt
        (isOpen_Ioo.mem_nhds hθ))).sub (continuousAt_const.mul (ContinuousAt.comp (g := Real.tan)
        (Real.continuousOn_tan_Ioo.continuousAt (isOpen_Ioo.mem_nhds hα)) (by fun_prop)))
    have h0_in : (0 : ℝ) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hneg : ∃ θ₁ ∈ Ioo a b, K θ₁ < 0 := by
      rcases lt_or_ge ψ (Real.pi / 2) with hψ | hψ
      · have hα0 : 2 * (ψ - 0) - Real.pi / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [Real.pi_pos], by linarith⟩
        have hK0 : K 0 < 0 := by
          have htan := Real.strictMonoOn_tan h0_in hα0 (by linarith)
          dsimp only [K]; rw [Real.tan_zero] at htan ⊢; linarith
        have ha_eq : a = 0 := max_eq_left (by linarith)
        obtain ⟨θ₁, h1, h2⟩ := ((((hK_contAt h0_in hα0).tendsto.mono_left (nhdsWithin_le_nhds
          (s := Ioi (0 : ℝ)))).eventually (gt_mem_nhds hK0)).and
          (ha_eq ▸ Ioo_mem_nhdsGT hab)).exists
        exact ⟨θ₁, ha_eq ▸ h2, h1⟩
      · let m : ℝ := (a + b) / 2
        have hm_in : m ∈ Ioo a b := ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩
        have ha_eq : a = ψ - Real.pi / 2 := max_eq_right (by linarith)
        have htend_α : Tendsto (fun θ : ℝ ↦ 2 * (ψ - θ) - Real.pi / 2)
            (𝓝[>] a) (𝓝[<] (Real.pi / 2)) := tendsto_nhdsWithin_iff.2 ⟨by
          have hc : ContinuousAt (fun θ : ℝ ↦ 2 * (ψ - θ) - Real.pi / 2) a := by fun_prop
          simpa only [show 2 * (ψ - a) - Real.pi / 2 = Real.pi / 2 by rw [ha_eq]; ring] using
            hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi a)),
          by filter_upwards [self_mem_nhdsWithin] with θ (hθ : a < θ)
             rw [mem_Iio]; linarith [ha_psi.trans_lt hθ]⟩
        obtain ⟨θ₁, hgt, hθ₁⟩ :=
          (((Real.tendsto_tan_pi_div_two.comp htend_α).const_mul_atTop two_pos).eventually
            (eventually_gt_atTop (p * Real.tan m)) |>.and (Ioo_mem_nhdsGT hm_in.1)).exists
        simp only [Function.comp_apply] at hgt
        have htan_le := (Real.strictMonoOn_tan (hθ_in ⟨hθ₁.1, hθ₁.2.trans hm_in.2⟩)
          (hθ_in hm_in) hθ₁.2).le
        exact ⟨θ₁, ⟨hθ₁.1, hθ₁.2.trans hm_in.2⟩, by dsimp only [K] at *; nlinarith⟩
    have hpos : ∃ θ₂ ∈ Ioo a b, 0 < K θ₂ := by
      rcases lt_or_ge ψ (3 * Real.pi / 4) with hψ | hψ
      · have hb_eq : b = ψ - Real.pi / 4 := min_eq_left (by linarith)
        have hb_in : b ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
          rw [hb_eq]; exact ⟨by linarith [Real.pi_pos], by linarith⟩
        have hαb : 2 * (ψ - b) - Real.pi / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
          rw [hb_eq, show 2 * (ψ - (ψ - Real.pi / 4)) - Real.pi / 2 = 0 by ring]; exact h0_in
        have hKb : 0 < K b := by
          have htan := Real.strictMonoOn_tan h0_in hb_in (by rw [hb_eq]; linarith)
          dsimp only [K]; rw [Real.tan_zero] at htan
          rw [show 2 * (ψ - b) - Real.pi / 2 = 0 by rw [hb_eq]; ring, Real.tan_zero]; nlinarith
        obtain ⟨θ₂, h1, h2⟩ := ((((hK_contAt hb_in hαb).tendsto.mono_left (nhdsWithin_le_nhds
          (s := Iio b))).eventually (lt_mem_nhds hKb)).and (Ioo_mem_nhdsLT hab)).exists
        exact ⟨θ₂, h2, h1⟩
      · let m : ℝ := (a + b) / 2
        have hm_in : m ∈ Ioo a b := ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩
        have hb_eq : b = Real.pi / 2 := min_eq_right (by linarith)
        have hev : ∀ᶠ θ in 𝓝[<] b, 2 * Real.tan (2 * (ψ - m) - Real.pi / 2) < p * Real.tan θ :=
          hb_eq ▸ (Real.tendsto_tan_pi_div_two.const_mul_atTop hp)
            (eventually_gt_atTop (2 * Real.tan (2 * (ψ - m) - Real.pi / 2)))
        obtain ⟨θ₂, hgt0, hθ₂⟩ := (hev.and (Ioo_mem_nhdsLT hm_in.2)).exists
        have htan_le := (Real.strictMonoOn_tan (hα_in ⟨hm_in.1.trans hθ₂.1, hθ₂.2⟩)
          (hα_in hm_in) (by linarith [hθ₂.1])).le
        exact ⟨θ₂, ⟨hm_in.1.trans hθ₂.1, hθ₂.2⟩, by dsimp only [K] at *; nlinarith⟩
    obtain ⟨θ₁, hθ₁_mem, hK₁⟩ := hneg; obtain ⟨θ₂, hθ₂_mem, hK₂⟩ := hpos
    have hθ₁₂ : θ₁ < θ₂ := by
      by_contra hle; push Not at hle; rcases hle.eq_or_lt with rfl | hlt
      · linarith
      · linarith [hK_mono hθ₂_mem hθ₁_mem hlt]
    have hsub : Icc θ₁ θ₂ ⊆ Ioo a b :=
      fun θ hθ ↦ ⟨hθ₁_mem.1.trans_le hθ.1, hθ.2.trans_lt hθ₂_mem.2⟩
    obtain ⟨θ, hθ_Ioo, hKθ⟩ := intermediate_value_Ioo hθ₁₂.le (hK_cont.mono hsub) ⟨hK₁, hK₂⟩
    have hθ_ab : θ ∈ Ioo a b := hsub (Ioo_subset_Icc_self hθ_Ioo)
    refine ⟨θ, ⟨(terminantOptimalAngleMem_pos_iff hψ1 hψ2).2 hθ_ab, (hK_iff hθ_ab).2 hKθ⟩,
      fun θ' ⟨hmem', heq'⟩ ↦ ?_⟩
    have hθ'_ab := (terminantOptimalAngleMem_pos_iff hψ1 hψ2).1 hmem'
    exact hK_mono.injOn hθ'_ab hθ_ab (((hK_iff hθ'_ab).1 heq').trans hKθ.symm)
  rcases le_or_gt 0 φ with hφ0 | hφ0
  · rw [abs_of_nonneg hφ0] at hφ1 hφ2; exact hpos_case hφ1 hφ2
  · rw [abs_of_neg hφ0] at hφ1 hφ2
    obtain ⟨θ₀, ⟨hmem₀, heq₀⟩, huniq₀⟩ := hpos_case hφ1 hφ2
    refine ⟨-θ₀, ⟨(terminantOptimalAngleMem_neg_iff _ _).1 (by simpa using hmem₀), ?_⟩, ?_⟩
    · rw [show 2 * φ - 3 * -θ₀ = -(2 * -φ - 3 * θ₀) by ring,
        show 2 * φ - -θ₀ = -(2 * -φ - θ₀) by ring, Real.cos_neg, Real.cos_neg]; exact heq₀
    · intro θ' ⟨hmem', heq'⟩
      have heq'' : (p + 2) * Real.cos (2 * (-φ) - 3 * (-θ')) =
          (p - 2) * Real.cos (2 * (-φ) - (-θ')) := by
        rw [show 2 * (-φ) - 3 * (-θ') = -(2 * φ - 3 * θ') by ring,
          show 2 * (-φ) - (-θ') = -(2 * φ - θ') by ring, Real.cos_neg, Real.cos_neg]; exact heq'
      linarith [huniq₀ (-θ') ⟨(terminantOptimalAngleMem_neg_iff _ _).2 hmem', heq''⟩]

/-- For any `0 < p`, `π / 4 < |z.arg| < π`, and admissible ray angle `θ` satisfying
`terminantOptimalAngleMem z.arg θ`, we have `‖Π_p(z)‖ ≤ |csc (2 * (arg z - θ))| / cos^p θ`
(`\label{eq86}`, `paper.tex:718`). -/
theorem norm_basicTerminant_le_of_optimalRayAngle {p : ℝ} (hp : 0 < p) {z : ℂ}
    (hz1 : Real.pi / 4 < |z.arg|) (hz2 : |z.arg| < Real.pi) {θ : ℝ}
    (hθ : terminantOptimalAngleMem z.arg θ) :
    ‖basicTerminant (p : ℂ) z‖ ≤ |Real.sin (2 * (z.arg - θ))|⁻¹ / Real.cos θ ^ p := by
  have hz0 : z ≠ 0 :=
    fun h ↦ by rw [h, Complex.arg_zero, abs_zero] at hz1; linarith [Real.pi_pos]
  have hpos_bd : ∀ {ψ α : ℝ}, Real.pi / 4 < ψ → ψ < Real.pi →
      terminantOptimalAngleMem ψ α →
      |α| < Real.pi / 2 ∧ Real.pi / 4 < |ψ - α| ∧ |ψ - α| < Real.pi / 2 := by
    intro ψ α hψ1 hψ2 hα
    obtain ⟨hlo, hhi⟩ := (terminantOptimalAngleMem_pos_iff hψ1 hψ2).1 hα
    have h1 := lt_of_le_of_lt (le_max_left _ _) hlo
    have h2 := lt_of_lt_of_le hhi (min_le_right _ _)
    have h3 := lt_of_le_of_lt (le_max_right _ _) hlo
    have h4 := lt_of_lt_of_le hhi (min_le_left _ _)
    exact ⟨abs_lt.2 ⟨by linarith [Real.pi_pos], h2⟩,
      by rw [abs_of_pos (by linarith)]; linarith, by rw [abs_of_pos (by linarith)]; linarith⟩
  have hbounds : |θ| < Real.pi / 2 ∧ Real.pi / 4 < |z.arg - θ| ∧ |z.arg - θ| < Real.pi / 2 := by
    rcases le_or_gt 0 z.arg with hnn | hneg
    · rw [abs_of_nonneg hnn] at hz1 hz2; exact hpos_bd hz1 hz2 hθ
    · rw [abs_of_neg hneg] at hz1 hz2
      simpa only [abs_neg, show -z.arg - -θ = -(z.arg - θ) by ring] using
        hpos_bd hz1 hz2 ((terminantOptimalAngleMem_neg_iff _ _).2 hθ)
  have hray := norm_basicTerminant_le_rayRotation_if hp hz0 hbounds.1 hbounds.2.2
  rwa [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hbounds.2.1)] at hray

/-- **Proposition B.3** (`\label{eq86}`, `paper.tex:715-725`): existence and uniqueness of `θ`
solving the implicit optimality equation in the exact 6-case open interval together with the
estimate `‖Π_p(z)‖ ≤ |csc (2 * (arg z - θ))| / cos^p θ`. -/
theorem norm_basicTerminant_le_optimalRayAngle {p : ℝ} (hp : 0 < p) {z : ℂ}
    (hz1 : Real.pi / 4 < |z.arg|) (hz2 : |z.arg| < Real.pi) :
    ∃! θ : ℝ, terminantOptimalAngleMem z.arg θ ∧
      (p + 2) * Real.cos (2 * z.arg - 3 * θ) = (p - 2) * Real.cos (2 * z.arg - θ) ∧
      ‖basicTerminant (p : ℂ) z‖ ≤ |Real.sin (2 * (z.arg - θ))|⁻¹ / Real.cos θ ^ p := by
  obtain ⟨θ, ⟨hmem, heq⟩, huniq⟩ := existsUnique_optimalRayAngle hp hz1 hz2
  exact ⟨θ, ⟨hmem, heq, norm_basicTerminant_le_of_optimalRayAngle hp hz1 hz2 hmem⟩,
    fun θ' ⟨hmem', heq', _⟩ ↦ huniq θ' ⟨hmem', heq'⟩⟩

end PropositionB3

end Papers.arxiv_2412_19174
