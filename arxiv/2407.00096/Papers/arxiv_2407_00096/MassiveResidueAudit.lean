module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Alonso-Marroquin, Yaoyue Tang,
   Fatemeh Gharari, M. N. Najafi, "Closed-form solutions for the Salpeter equation",
   arXiv:2407.00096 (v1), https://arxiv.org/abs/2407.00096. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_00096.Defs
public import Papers.arxiv_2407_00096.PropagatorBasic
public import Papers.arxiv_2407_00096.WaveFunctionAndResidues
public import Papers.arxiv_2407_00096.ResidueAudit
public import TauCeti.Analysis.Contour.Cauchy.PrincipalValue.Basic
public import TauCeti.Analysis.Contour.Cauchy.PrincipalValue.On
public import PaperLib.Analysis.SpecialFunctions.ComplexBesselK

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Massive Appendix D Contour Detours and Principal-Value Errata (`arXiv:2407.00096v1`)

Formalization of the massive (`m > 0`) complex contour analysis in Appendix D
(`src/appx6_theorem_of_residues.tex`, lines 96–145): analytic outer Macdonald `K₁` propagator
`salpeterPropagatorOuterComplex`, uniform small-argument `K₁(ζ) - ζ⁻¹` bound in the right
half-plane, exact lower-semicircle detour limits around `z = -t` (`eq:Residues_8`) and `z = +t`
(with the repaired `-` sign), and verified refutations (`erratum_appx6_massive_*`) of
`eq:Residues_9` and `eq:Residues_10`.

## Source correspondence

In `arXiv:2407.00096v1`:
* `src/appx6_theorem_of_residues.tex`: `G^m(z, t)` and `eq:Residues_7`–`eq:Residues_10`
  (lines 96–145).
-/

public section

noncomputable section

namespace Papers.arxiv_2407_00096

open Complex Filter MeasureTheory Set Topology
open scoped Real

/-! ### Outer Analytic Massive Propagator and Small-Argument Bounds -/

/-- Outer analytic continuation of the massive Salpeter propagator (`appx6:100-102`):
$$G^m_{\mathrm{out}}(z, t) =
\frac{\mathrm{i} m t \mathrm{e}^{\mathrm{i} m t}}{\pi \sqrt{z^2 - t^2}}
K_1\bigl(m \sqrt{z^2 - t^2}\bigr).$$ -/
def salpeterPropagatorOuterComplex (m t : ℝ) (z : ℂ) : ℂ :=
  let w : ℂ := (z ^ 2 - (t : ℂ) ^ 2) ^ (1 / 2 : ℂ)
  ((I * (m : ℂ) * (t : ℂ) * exp (I * (m : ℂ) * (t : ℂ))) / ((Real.pi : ℂ) * w)) *
    Complex.besselK 1 ((m : ℂ) * w)

theorem salpeterPropagatorOuterComplex_def :
    salpeterPropagatorOuterComplex = fun (m t : ℝ) (z : ℂ) ↦
      let w : ℂ := (z ^ 2 - (t : ℂ) ^ 2) ^ (1 / 2 : ℂ)
      ((I * (m : ℂ) * (t : ℂ) * exp (I * (m : ℂ) * (t : ℂ))) / ((Real.pi : ℂ) * w)) *
        Complex.besselK 1 ((m : ℂ) * w) := by rfl

@[simp]
theorem salpeterPropagatorOuterComplex_apply (m t : ℝ) (z : ℂ) :
    salpeterPropagatorOuterComplex m t z =
      let w : ℂ := (z ^ 2 - (t : ℂ) ^ 2) ^ (1 / 2 : ℂ)
      ((I * (m : ℂ) * (t : ℂ) * exp (I * (m : ℂ) * (t : ℂ))) / ((Real.pi : ℂ) * w)) *
        Complex.besselK 1 ((m : ℂ) * w) := by rfl

/-- Outside the light cone (`t ^ 2 < x ^ 2`) and for `m > 0`, `salpeterPropagatorOuterComplex`
agrees with `salpeterPropagator` on the real axis. -/
theorem salpeterPropagatorOuterComplex_ofReal {m x t : ℝ} (hm : 0 < m) (hxt : t ^ 2 < x ^ 2) :
    salpeterPropagatorOuterComplex m t (x : ℂ) = salpeterPropagator m x t := by
  have hdiff : 0 ≤ x ^ 2 - t ^ 2 := sub_nonneg.mpr hxt.le
  have hw : ((x : ℂ) ^ 2 - (t : ℂ) ^ 2) ^ (1 / 2 : ℂ) =
      (Real.sqrt (x ^ 2 - t ^ 2) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hdiff, ← Real.sqrt_eq_rpow]
  rw [salpeterPropagatorOuterComplex_apply, salpeterPropagator_outer hm.ne' hxt]
  dsimp only
  rw [hw, show (m : ℂ) * (Real.sqrt (x ^ 2 - t ^ 2) : ℂ) =
    ((m * Real.sqrt (x ^ 2 - t ^ 2) : ℝ) : ℂ) by push_cast; rfl, Complex.besselK_ofReal]

private lemma norm_besselK_one_sub_exp_div_le {ζ : ℂ} (hζ : 0 < ζ.re) :
    ‖Complex.besselK 1 ζ - exp (-ζ) / ζ‖ ≤ 1 := by
  have hζ0 : ζ ≠ 0 := fun h0 ↦ by simp [h0] at hζ
  have hint1 : IntegrableOn (fun s : ℝ ↦ Real.exp (-s)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).congr_fun
      (fun s _ ↦ by simp) measurableSet_Ioi
  have hint1_val : ∫ s in Ioi (0 : ℝ), Real.exp (-s) = 1 := by
    have htop : Tendsto (fun s : ℝ ↦ -Real.exp (-s)) atTop (𝓝 0) := by
      simpa using Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot |>.neg
    have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivAt (fun u : ℝ ↦ -Real.exp (-u)) (Real.exp (-s)) s :=
      fun s _ ↦ ((hasDerivAt_id s).neg.exp).neg.congr_deriv (by simp)
    simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hd hint1 htop
  have hle_exp : ∀ s : ℝ,
      ‖exp (-ζ * (Real.cosh s : ℂ)) * (Real.exp (-s) : ℂ)‖ ≤ Real.exp (-s) := fun s ↦ by
    rw [norm_mul, Complex.norm_exp, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      show (-ζ * (Real.cosh s : ℂ)).re = -ζ.re * Real.cosh s by simp]
    nlinarith [Real.exp_pos (-s), Real.exp_le_one_iff.mpr
      (show -ζ.re * Real.cosh s ≤ 0 by nlinarith [Real.cosh_pos s])]
  have hint_exp : IntegrableOn (fun s : ℝ ↦ exp (-ζ * (Real.cosh s : ℂ)) * (Real.exp (-s) : ℂ))
      (Ioi 0) :=
    hint1.mono' (by fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall hle_exp)
  have hint_sinh : IntegrableOn (fun s : ℝ ↦ exp (-ζ * (Real.cosh s : ℂ)) * (Real.sinh s : ℂ))
      (Ioi 0) := by
    refine (Complex.integrableOn_exp_neg_mul_cosh_mul_cosh 1 hζ).norm.mono'
      (by fun_prop : Continuous _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    have hsinh_pos : 0 < Real.sinh s := by
      rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (by linarith : -s < s)]
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hsinh_pos, abs_of_pos (Real.cosh_pos _),
      show (-ζ * (Real.cosh s : ℂ)).re = -ζ.re * Real.cosh s by simp, one_mul]
    exact mul_le_mul_of_nonneg_left
      (by rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-s)]) (Real.exp_pos _).le
  have hftc : ∫ s in Ioi (0 : ℝ), exp (-ζ * (Real.cosh s : ℂ)) * (Real.sinh s : ℂ) =
      exp (-ζ) / ζ := by
    let g : ℝ → ℂ := fun s ↦ -(exp (-ζ * (Real.cosh s : ℂ)) / ζ)
    have htop : Tendsto g atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa using (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (half_pos hζ)))).div_const ‖ζ‖)
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
      rw [show ‖g s‖ = Real.exp (-ζ.re * Real.cosh s) / ‖ζ‖ by
        dsimp only [g]; rw [norm_neg, norm_div, Complex.norm_exp]; simp]
      have hct : s / 2 ≤ Real.cosh s := by
        rw [Real.cosh_eq]; linarith [Real.add_one_le_exp s, Real.exp_pos (-s)]
      exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (norm_nonneg ζ)
    simpa [g, Real.cosh_zero] using integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun s _ ↦ ((((Real.hasDerivAt_cosh s).ofReal_comp).const_mul (-ζ)).cexp.div_const
        ζ).neg.congr_deriv (by field_simp [hζ0])) hint_sinh htop
  rw [show Complex.besselK 1 ζ - exp (-ζ) / ζ =
      ∫ s in Ioi (0 : ℝ), exp (-ζ * (Real.cosh s : ℂ)) * (Real.exp (-s) : ℂ) by
    rw [Complex.besselK_def, ← hftc,
      ← integral_sub (Complex.integrableOn_exp_neg_mul_cosh_mul_cosh 1 hζ) hint_sinh]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [one_mul, ← mul_sub, show (Real.cosh s : ℂ) - (Real.sinh s : ℂ) = (Real.exp (-s) : ℂ) by
      exact_mod_cast Real.cosh_sub_sinh s]]
  exact ((norm_integral_le_integral_norm _).trans
    (setIntegral_mono_on hint_exp.norm hint1 measurableSet_Ioi fun s _ ↦ hle_exp s)).trans_eq
    hint1_val

private lemma norm_exp_neg_sub_one_div_le {ζ : ℂ} (hζ : 0 < ζ.re) :
    ‖(exp (-ζ) - 1) / ζ‖ ≤ 1 := by
  have hζ0 : ζ ≠ 0 := fun h0 ↦ by simp [h0] at hζ
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ exp (-ζ * (u : ℂ))) (-ζ * exp (-ζ * (s : ℂ))) s := fun s _ ↦
    ((((hasDerivAt_id s).ofReal_comp).const_mul (-ζ)).cexp).congr_deriv (by simp [mul_comm])
  have hint : IntervalIntegrable (fun s : ℝ ↦ -ζ * exp (-ζ * (s : ℂ))) volume 0 1 :=
    (by fun_prop : Continuous fun s : ℝ ↦ -ζ * exp (-ζ * (s : ℂ))).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, exp_zero] at hftc
  rw [intervalIntegral.integral_const_mul] at hftc
  have hdiv : (exp (-ζ) - 1) / ζ = -(∫ s in (0 : ℝ)..1, exp (-ζ * (s : ℂ))) := by
    rw [← hftc]; field_simp [hζ0]
  rw [hdiv, norm_neg]
  have hbd : ‖∫ s in (0 : ℝ)..1, exp (-ζ * (s : ℂ))‖ ≤ 1 * |1 - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    rw [uIoc_of_le zero_le_one] at hs
    rw [Complex.norm_exp, show (-ζ * (s : ℂ)).re = -ζ.re * s by simp]
    exact Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
  simpa using hbd

private lemma norm_besselK_one_sub_inv_le {ζ : ℂ} (hζ : 0 < ζ.re) :
    ‖Complex.besselK 1 ζ - ζ⁻¹‖ ≤ 2 := by
  rw [show Complex.besselK 1 ζ - ζ⁻¹ =
      (Complex.besselK 1 ζ - exp (-ζ) / ζ) + (exp (-ζ) - 1) / ζ by
    have hζ0 : ζ ≠ 0 := fun h0 ↦ by simp [h0] at hζ
    field_simp [hζ0]; ring]
  have h1 := norm_besselK_one_sub_exp_div_le hζ
  have h2 := norm_exp_neg_sub_one_div_le hζ
  exact (norm_add_le _ _).trans (by linarith [h1, h2])

private lemma sq_sub_sq_lowerSemi_slit {c t eps θ : ℝ} (ht : 0 < t) (hc : c = -t ∨ c = t)
    (heps : 0 < eps) (het : eps < t) (hθ : θ ∈ Ioo Real.pi (2 * Real.pi)) :
    let z : ℂ := (c : ℂ) + (eps : ℂ) * exp (I * (θ : ℂ))
    let ζ : ℂ := z ^ 2 - (t : ℂ) ^ 2
    let w : ℂ := ζ ^ (1 / 2 : ℂ)
    ζ.im ≠ 0 ∧ ζ ≠ 0 ∧ ζ ∈ Complex.slitPlane ∧ 0 < w.re ∧ w ^ 2 = ζ ∧
      Real.sqrt (eps * t) ≤ ‖w‖ := by
  intro z ζ w
  have hsin_neg : Real.sin θ < 0 := by
    have h1 : 0 < θ - Real.pi := by linarith [hθ.1]
    have h2 : θ - Real.pi < Real.pi := by linarith [hθ.2]
    have hs := Real.sin_pos_of_pos_of_lt_pi h1 h2
    rw [show θ = (θ - Real.pi) + Real.pi by ring, Real.sin_add, Real.sin_pi, Real.cos_pi]
    linarith
  have hz_re : z.re = c + eps * Real.cos θ := by
    dsimp only [z]
    rw [show I * (θ : ℂ) = (θ : ℂ) * I by ring, Complex.exp_mul_I]
    simp [Complex.add_re, Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  have hz_im : z.im = eps * Real.sin θ := by
    dsimp only [z]
    rw [show I * (θ : ℂ) = (θ : ℂ) * I by ring, Complex.exp_mul_I]
    simp [Complex.add_im, Complex.mul_im, Complex.cos_ofReal_im, Complex.sin_ofReal_im,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  have hζ_im_eq : ζ.im = 2 * (c + eps * Real.cos θ) * (eps * Real.sin θ) := by
    dsimp only [ζ]; rw [Complex.sub_im, ← Complex.ofReal_pow, Complex.ofReal_im, sub_zero,
      sq, Complex.mul_im, hz_re, hz_im]; ring
  have hcos_bd : -1 ≤ Real.cos θ ∧ Real.cos θ ≤ 1 :=
    ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  have hζ_im : ζ.im ≠ 0 := by
    rw [hζ_im_eq]
    have hsin0 : eps * Real.sin θ < 0 := mul_neg_of_pos_of_neg heps hsin_neg
    rcases hc with hc_eq | hc_eq <;> rw [hc_eq]
    · have hfac : -t + eps * Real.cos θ < 0 := by nlinarith [hcos_bd.2]
      exact mul_ne_zero (mul_ne_zero two_ne_zero hfac.ne) hsin0.ne
    · have hfac : 0 < t + eps * Real.cos θ := by nlinarith [hcos_bd.1]
      exact mul_ne_zero (mul_ne_zero two_ne_zero hfac.ne') hsin0.ne
  have hζ_slit : ζ ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hζ_im)
  have hζ0 : ζ ≠ 0 := Complex.slitPlane_ne_zero hζ_slit
  have hw_re : 0 < w.re := by
    dsimp only [w]
    rw [Complex.cpow_def_of_ne_zero hζ0, mul_comm (Complex.log ζ) (1 / 2 : ℂ),
      show (1 / 2 : ℂ) * Complex.log ζ =
        ((Real.log ‖ζ‖ / 2 : ℝ) : ℂ) + ((ζ.arg / 2 : ℝ) : ℂ) * I by
        rw [← Complex.re_add_im (Complex.log ζ), Complex.log_re, Complex.log_im]
        push_cast; ring, Complex.exp_add_mul_I, ← Complex.ofReal_exp,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      zero_mul, mul_zero, sub_zero, add_zero]
    have harg1 : -(Real.pi / 2) < ζ.arg / 2 := by linarith [Complex.neg_pi_lt_arg ζ]
    have harg2 : ζ.arg / 2 < Real.pi / 2 := by
      have hle := Complex.arg_le_pi ζ
      have hne_pi : ζ.arg ≠ Real.pi := fun hpi ↦ hζ_im (by
        rw [Complex.arg_eq_pi_iff] at hpi; exact hpi.2)
      linarith [lt_of_le_of_ne hle hne_pi]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨harg1, harg2⟩)
  have hw_sq : w ^ 2 = ζ := by
    dsimp only [w]
    rw [Complex.cpow_def_of_ne_zero hζ0, ← Complex.exp_nat_mul,
      show (2 : ℕ) * (Complex.log ζ * (1 / 2 : ℂ)) = Complex.log ζ by push_cast; ring,
      Complex.exp_log hζ0]
  have hζ_norm : eps * t ≤ ‖ζ‖ := by
    have hfac : ζ = ((eps : ℂ) * exp (I * (θ : ℂ))) *
        (2 * (c : ℂ) + (eps : ℂ) * exp (I * (θ : ℂ))) := by
      dsimp only [ζ, z]; rcases hc with rfl | rfl <;> push_cast <;> ring
    have he_n : ‖(eps : ℂ) * exp (I * (θ : ℂ))‖ = eps := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos heps, mul_comm I _,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have h2c : ‖2 * (c : ℂ)‖ = 2 * t := by
      rcases hc with rfl | rfl <;> simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    have hrev := norm_sub_norm_le (2 * (c : ℂ)) (-((eps : ℂ) * exp (I * (θ : ℂ))))
    rw [sub_neg_eq_add, norm_neg, h2c, he_n] at hrev
    have hden_ge : t ≤ ‖2 * (c : ℂ) + (eps : ℂ) * exp (I * (θ : ℂ))‖ := by linarith
    rw [hfac, norm_mul, he_n]
    exact mul_le_mul_of_nonneg_left hden_ge heps.le
  have hw_norm : Real.sqrt (eps * t) ≤ ‖w‖ := by
    refine Real.sqrt_le_iff.mpr ⟨norm_nonneg w, ?_⟩
    rw [← norm_pow, hw_sq]; exact hζ_norm
  exact ⟨hζ_im, hζ0, hζ_slit, hw_re, hw_sq, hw_norm⟩

/-! ### Massive Lower-Semicircle Detour Limits (`appx6:111-134`, `eq:Residues_8`–`9`) -/

private lemma tendsto_lowerSemi_massive_core {m c t : ℝ} (hm : 0 < m) (ht : 0 < t)
    (hc : c = -t ∨ c = t) (x : ℝ) {ψ₀_ext : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ₀_ext ((x : ℂ) - (c : ℂ))) :
    Tendsto (fun eps : ℝ ↦ ∫ θ in Real.pi..(2 * Real.pi),
        salpeterPropagatorOuterComplex m t ((c : ℂ) + (eps : ℂ) * exp (I * (θ : ℂ))) *
          ψ₀_ext ((x : ℂ) - ((c : ℂ) + (eps : ℂ) * exp (I * (θ : ℂ)))) *
          (I * (eps : ℂ) * exp (I * (θ : ℂ))))
      (𝓝[>] 0) (𝓝 ((if c = -t then (1 / 2 : ℂ) else (-1 / 2 : ℂ)) *
        exp (I * (m : ℂ) * (t : ℂ)) * ψ₀_ext ((x : ℂ) - (c : ℂ)))) := by
  obtain ⟨δ₁, hδ₁, hψ_bd⟩ := Metric.mem_nhds_iff.mp
    (hψ.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one ‖ψ₀_ext ((x : ℂ) - (c : ℂ))‖)))
  obtain ⟨δ₀, hδ₀, hψ_an⟩ := Metric.mem_nhds_iff.mp hψ.eventually_analyticAt
  let M : ℝ := ‖ψ₀_ext ((x : ℂ) - (c : ℂ))‖ + 1
  have hM : 0 ≤ M := by positivity
  let δ : ℝ := min (min δ₀ δ₁) t
  have hδ : 0 < δ := lt_min (lt_min hδ₀ hδ₁) ht
  let z_fn : ℝ → ℝ → ℂ := fun eps θ ↦ (c : ℂ) + (eps : ℂ) * exp (I * (θ : ℂ))
  let F_main : ℝ → ℝ → ℂ := fun eps θ ↦
    exp (I * (m : ℂ) * (t : ℂ)) *
      (masslessPropagatorComplex (t : ℂ) (z_fn eps θ) *
        ψ₀_ext ((x : ℂ) - z_fn eps θ) * (I * (eps : ℂ) * exp (I * (θ : ℂ))))
  let R_err : ℝ → ℝ → ℂ := fun eps θ ↦
    let w := (z_fn eps θ ^ 2 - (t : ℂ) ^ 2) ^ (1 / 2 : ℂ)
    (((I * (m : ℂ) * (t : ℂ) * exp (I * (m : ℂ) * (t : ℂ))) / ((Real.pi : ℂ) * w)) *
      (Complex.besselK 1 ((m : ℂ) * w) - ((m : ℂ) * w)⁻¹)) *
      ψ₀_ext ((x : ℂ) - z_fn eps θ) * (I * (eps : ℂ) * exp (I * (θ : ℂ)))
  have hmain_lim : Tendsto (fun eps : ℝ ↦ ∫ θ in Real.pi..(2 * Real.pi), F_main eps θ)
      (𝓝[>] 0) (𝓝 ((if c = -t then (1 / 2 : ℂ) else (-1 / 2 : ℂ)) *
        exp (I * (m : ℂ) * (t : ℂ)) * ψ₀_ext ((x : ℂ) - (c : ℂ)))) := by
    have hbase : Tendsto (fun eps : ℝ ↦ ∫ θ in Real.pi..(2 * Real.pi),
        masslessPropagatorComplex (t : ℂ) (z_fn eps θ) *
          ψ₀_ext ((x : ℂ) - z_fn eps θ) * (I * (eps : ℂ) * exp (I * (θ : ℂ))))
        (𝓝[>] 0) (𝓝 ((if c = -t then (1 / 2 : ℂ) else (-1 / 2 : ℂ)) *
          ψ₀_ext ((x : ℂ) - (c : ℂ)))) := by
      rcases hc with hc_eq | hc_eq
      · have h1 := tendsto_lowerSemi_masslessPropagator_neg ht.ne' x
          (by simpa [hc_eq, sub_neg_eq_add] using hψ)
        simp only [neg_lowerSemicircleIntegral_eq_pi_twoPi, Complex.ofReal_neg] at h1
        have h_fn : (fun eps : ℝ ↦ ∫ θ in Real.pi..(2 * Real.pi),
            masslessPropagatorComplex (t : ℂ) (z_fn eps θ) *
              ψ₀_ext ((x : ℂ) - z_fn eps θ) * (I * (eps : ℂ) * exp (I * (θ : ℂ)))) =
            fun eps : ℝ ↦ ∫ θ in Real.pi..(2 * Real.pi),
              masslessPropagatorComplex (t : ℂ) (-(t : ℂ) + (eps : ℂ) * exp (I * (θ : ℂ))) *
                ψ₀_ext ((x : ℂ) - (-(t : ℂ) + (eps : ℂ) * exp (I * (θ : ℂ)))) *
                (I * (eps : ℂ) * exp (I * (θ : ℂ))) := by
          ext eps; simp [z_fn, hc_eq]
        rw [h_fn, show (if c = -t then (1 / 2 : ℂ) else (-1 / 2 : ℂ)) *
            ψ₀_ext ((x : ℂ) - (c : ℂ)) =
          (1 / 2 : ℂ) * ψ₀_ext ((x : ℂ) + (t : ℂ)) by simp [hc_eq, sub_neg_eq_add]]
        exact h1
      · have hne : t ≠ -t := fun h ↦ by linarith
        have h2 := tendsto_lowerSemi_masslessPropagator_pos ht.ne' x (by simpa [hc_eq] using hψ)
        simp only [neg_lowerSemicircleIntegral_eq_pi_twoPi] at h2
        simpa only [z_fn, hc_eq, ite_eq_right hne, neg_div] using h2
    have hmul := hbase.const_mul (exp (I * (m : ℂ) * (t : ℂ)))
    have h_eq_mul : (fun eps : ℝ ↦ ∫ θ in Real.pi..(2 * Real.pi), F_main eps θ) =
        fun eps : ℝ ↦ exp (I * (m : ℂ) * (t : ℂ)) * ∫ θ in Real.pi..(2 * Real.pi),
          masslessPropagatorComplex (t : ℂ) (z_fn eps θ) *
            ψ₀_ext ((x : ℂ) - z_fn eps θ) * (I * (eps : ℂ) * exp (I * (θ : ℂ))) := by
      ext eps; simp only [F_main, intervalIntegral.integral_const_mul]
    rw [h_eq_mul]
    convert hmul using 2
    ring
  have herr_lim : Tendsto (fun eps : ℝ ↦ ∫ θ in Real.pi..(2 * Real.pi), R_err eps θ)
      (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let C : ℝ := 2 * m * Real.sqrt t * M
    refine squeeze_zero_norm' ?_
      (by simpa using ((Real.continuous_sqrt.const_mul C).tendsto 0).mono_left nhdsWithin_le_nhds)
    filter_upwards [Ioo_mem_nhdsGT hδ] with eps hε
    have het : eps < t := hε.2.trans_le (min_le_right _ _)
    have he1 : eps < δ₁ := (hε.2.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
    have hle : ‖∫ θ in Real.pi..(2 * Real.pi), R_err eps θ‖ ≤
        (C / Real.pi * Real.sqrt eps) * |2 * Real.pi - Real.pi| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (2 * Real.pi))] with θ h2π hmem
      rw [uIoc_of_le (by linarith [Real.pi_pos])] at hmem
      have hθ : θ ∈ Ioo Real.pi (2 * Real.pi) := ⟨hmem.1, lt_of_le_of_ne hmem.2 h2π⟩
      obtain ⟨_, _, _, hw_re, _, hw_norm⟩ :=
        sq_sub_sq_lowerSemi_slit ht hc hε.1 het hθ
      have hmw_re : 0 < ((m : ℂ) * (z_fn eps θ ^ 2 - (t : ℂ) ^ 2) ^ (1 / 2 : ℂ)).re := by
        simpa [Complex.mul_re] using mul_pos hm hw_re
      have hbk := norm_besselK_one_sub_inv_le hmw_re
      have hψ_mem : ‖ψ₀_ext ((x : ℂ) - z_fn eps θ)‖ ≤ M := by
        refine (hψ_bd ?_).le
        rw [Metric.mem_ball, dist_eq_norm, show ((x : ℂ) - z_fn eps θ) - ((x : ℂ) - (c : ℂ)) =
            -((eps : ℂ) * exp (I * (θ : ℂ))) by simp [z_fn], norm_neg, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε.1, mul_comm I _,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact he1
      have hnum : ‖I * (m : ℂ) * (t : ℂ) * exp (I * (m : ℂ) * (t : ℂ))‖ = m * t := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hm, abs_of_pos ht,
          show I * (m : ℂ) * (t : ℂ) = ((m * t : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hjac : ‖I * (eps : ℂ) * exp (I * (θ : ℂ))‖ = eps := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hε.1, mul_comm I _, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hden : Real.pi * Real.sqrt (eps * t) ≤
          ‖(Real.pi : ℂ) * (z_fn eps θ ^ 2 - (t : ℂ) ^ 2) ^ (1 / 2 : ℂ)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
        exact mul_le_mul_of_nonneg_left hw_norm Real.pi_pos.le
      have hsqrt_pos : 0 < Real.sqrt (eps * t) := Real.sqrt_pos.mpr (mul_pos hε.1 ht)
      have hfrac : ‖I * (m : ℂ) * (t : ℂ) * exp (I * (m : ℂ) * (t : ℂ)) /
          ((Real.pi : ℂ) * (z_fn eps θ ^ 2 - (t : ℂ) ^ 2) ^ (1 / 2 : ℂ))‖ ≤
          m * t / (Real.pi * Real.sqrt (eps * t)) := by
        rw [norm_div, hnum]
        exact div_le_div_of_nonneg_left (mul_pos hm ht).le (mul_pos Real.pi_pos hsqrt_pos) hden
      dsimp only [R_err]
      rw [norm_mul, norm_mul, norm_mul, hjac]
      calc ‖I * (m : ℂ) * (t : ℂ) * exp (I * (m : ℂ) * (t : ℂ)) /
              ((Real.pi : ℂ) * (z_fn eps θ ^ 2 - (t : ℂ) ^ 2) ^ (1 / 2 : ℂ))‖ *
            ‖Complex.besselK 1 ((m : ℂ) * (z_fn eps θ ^ 2 - (t : ℂ) ^ 2) ^ (1 / 2 : ℂ)) -
              ((m : ℂ) * (z_fn eps θ ^ 2 - (t : ℂ) ^ 2) ^ (1 / 2 : ℂ))⁻¹‖ *
            ‖ψ₀_ext ((x : ℂ) - z_fn eps θ)‖ * eps
          ≤ (m * t / (Real.pi * Real.sqrt (eps * t))) * 2 * M * eps := by
            refine mul_le_mul_of_nonneg_right ?_ hε.1.le
            refine mul_le_mul (mul_le_mul hfrac hbk (norm_nonneg _) (by positivity)) hψ_mem
              (norm_nonneg _) (by positivity)
        _ = C / Real.pi * Real.sqrt eps := by
            have hsq : Real.sqrt (eps * t) = Real.sqrt eps * Real.sqrt t :=
              Real.sqrt_mul hε.1.le t
            have ht_sq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
            have he_sq : Real.sqrt eps * Real.sqrt eps = eps := Real.mul_self_sqrt hε.1.le
            calc (m * t / (Real.pi * Real.sqrt (eps * t))) * 2 * M * eps
                = (m * (Real.sqrt t * Real.sqrt t) /
                    (Real.pi * (Real.sqrt eps * Real.sqrt t))) *
                    2 * M * (Real.sqrt eps * Real.sqrt eps) := by
                  rw [ht_sq, he_sq, hsq]
              _ = C / Real.pi * Real.sqrt eps := by
                  dsimp only [C]
                  field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr hε.1).ne',
                    (Real.sqrt_pos.mpr ht).ne']
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    refine hle.trans_eq ?_
    rw [show 2 * Real.pi - Real.pi = Real.pi by ring, abs_of_pos Real.pi_pos]
    field_simp [Real.pi_ne_zero]
  have hev_eq : (fun eps : ℝ ↦ ∫ θ in Real.pi..(2 * Real.pi),
      salpeterPropagatorOuterComplex m t (z_fn eps θ) *
        ψ₀_ext ((x : ℂ) - z_fn eps θ) * (I * (eps : ℂ) * exp (I * (θ : ℂ)))) =ᶠ[𝓝[>] 0]
      fun eps : ℝ ↦
        (∫ θ in Real.pi..(2 * Real.pi), F_main eps θ) +
          ∫ θ in Real.pi..(2 * Real.pi), R_err eps θ := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with eps hε
    have het : eps < t := hε.2.trans_le (min_le_right _ _)
    have he0 : eps < δ₀ := (hε.2.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
    have he1 : eps < δ₁ := (hε.2.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
    have hcont_ψ : Continuous fun θ : ℝ ↦ ψ₀_ext ((x : ℂ) - z_fn eps θ) :=
      continuous_iff_continuousAt.mpr fun θ ↦ by
        have hmem : (x : ℂ) - z_fn eps θ ∈ Metric.ball ((x : ℂ) - (c : ℂ)) δ₀ := by
          rw [Metric.mem_ball, dist_eq_norm, show ((x : ℂ) - z_fn eps θ) - ((x : ℂ) - (c : ℂ)) =
              -((eps : ℂ) * exp (I * (θ : ℂ))) by simp [z_fn], norm_neg, norm_mul,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε.1, mul_comm I _,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          exact he0
        exact ContinuousAt.comp (f := fun θ : ℝ ↦ (x : ℂ) - z_fn eps θ)
          (hψ_an hmem).continuousAt (by fun_prop)
    have hint_main : IntervalIntegrable (F_main eps) volume Real.pi (2 * Real.pi) := by
      refine Continuous.intervalIntegrable ?_ _ _
      refine continuous_const.mul (Continuous.mul (Continuous.mul ?_ hcont_ψ) (by fun_prop))
      simp_rw [masslessPropagatorComplex_apply]
      refine continuous_const.div (continuous_const.mul ?_) fun θ ↦ ?_
      · exact ((by fun_prop : Continuous fun θ : ℝ ↦ z_fn eps θ).pow 2).sub continuous_const
      · have hfac : z_fn eps θ ^ 2 - (t : ℂ) ^ 2 =
            ((eps : ℂ) * exp (I * (θ : ℂ))) *
              (2 * (c : ℂ) + (eps : ℂ) * exp (I * (θ : ℂ))) := by
          dsimp only [z_fn]; rcases hc with hc_eq | hc_eq <;> rw [hc_eq] <;> push_cast <;> ring
        have he_n : ‖(eps : ℂ) * exp (I * (θ : ℂ))‖ = eps := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε.1, mul_comm I _,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        have h2c : ‖2 * (c : ℂ)‖ = 2 * t := by
          rcases hc with hc_eq | hc_eq <;> rw [hc_eq] <;>
            simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
        have hrev := norm_sub_norm_le (2 * (c : ℂ)) (-((eps : ℂ) * exp (I * (θ : ℂ))))
        rw [sub_neg_eq_add, norm_neg, h2c, he_n] at hrev
        have heC : (eps : ℂ) * exp (I * (θ : ℂ)) ≠ 0 :=
          mul_ne_zero (Complex.ofReal_ne_zero.mpr hε.1.ne') (Complex.exp_ne_zero _)
        have hden0 : 2 * (c : ℂ) + (eps : ℂ) * exp (I * (θ : ℂ)) ≠ 0 := fun h0 ↦ by
          rw [h0, norm_zero] at hrev; linarith
        refine mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) ?_
        rw [hfac]; exact mul_ne_zero heC hden0
    have hcont_R : ContinuousOn (R_err eps) (Ioo Real.pi (2 * Real.pi)) := by
      intro θ hθ
      obtain ⟨_, hζ0, hζ_slit, hw_re, _, _⟩ := sq_sub_sq_lowerSemi_slit ht hc hε.1 het hθ
      have hz_ca : ContinuousAt (fun φ : ℝ ↦ z_fn eps φ) θ := by dsimp [z_fn]; fun_prop
      have hζ_ca : ContinuousAt (fun φ : ℝ ↦ z_fn eps φ ^ 2 - (t : ℂ) ^ 2) θ :=
        (hz_ca.pow 2).sub continuousAt_const
      have hw_ca : ContinuousAt (fun φ : ℝ ↦ (z_fn eps φ ^ 2 - (t : ℂ) ^ 2) ^ (1 / 2 : ℂ)) θ :=
        (differentiableAt_id.cpow_const hζ_slit).continuousAt.comp
          (f := fun φ : ℝ ↦ z_fn eps φ ^ 2 - (t : ℂ) ^ 2) hζ_ca
      have hmw_re : 0 < ((m : ℂ) * (z_fn eps θ ^ 2 - (t : ℂ) ^ 2) ^ (1 / 2 : ℂ)).re := by
        simpa [Complex.mul_re] using mul_pos hm hw_re
      have hmw0 : (m : ℂ) * (z_fn eps θ ^ 2 - (t : ℂ) ^ 2) ^ (1 / 2 : ℂ) ≠ 0 := fun h0 ↦ by
        rw [h0, Complex.zero_re] at hmw_re; exact lt_irrefl 0 hmw_re
      have hbk_ca : ContinuousAt
          (fun φ : ℝ ↦ Complex.besselK 1
            ((m : ℂ) * (z_fn eps φ ^ 2 - (t : ℂ) ^ 2) ^ (1 / 2 : ℂ))) θ :=
        (Complex.analyticAt_besselK 1 hmw_re).continuousAt.comp
          (f := fun φ : ℝ ↦ (m : ℂ) * (z_fn eps φ ^ 2 - (t : ℂ) ^ 2) ^ (1 / 2 : ℂ))
          (continuousAt_const.mul hw_ca)
      have hinv_ca : ContinuousAt
          (fun φ : ℝ ↦ ((m : ℂ) * (z_fn eps φ ^ 2 - (t : ℂ) ^ 2) ^ (1 / 2 : ℂ))⁻¹) θ :=
        (continuousAt_const.mul hw_ca).inv₀ hmw0
      have hw0 : (z_fn eps θ ^ 2 - (t : ℂ) ^ 2) ^ (1 / 2 : ℂ) ≠ 0 := fun h0 ↦ by
        rw [h0, Complex.zero_re] at hw_re; exact lt_irrefl 0 hw_re
      have hpre_ca : ContinuousAt
          (fun φ : ℝ ↦ (I * (m : ℂ) * (t : ℂ) * exp (I * (m : ℂ) * (t : ℂ))) /
            ((Real.pi : ℂ) * (z_fn eps φ ^ 2 - (t : ℂ) ^ 2) ^ (1 / 2 : ℂ))) θ :=
        continuousAt_const.div (continuousAt_const.mul hw_ca)
          (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hw0)
      exact ((hpre_ca.mul (hbk_ca.sub hinv_ca)).mul hcont_ψ.continuousAt |>.mul
        (by fun_prop)).continuousWithinAt
    have hint_R : IntervalIntegrable (R_err eps) volume Real.pi (2 * Real.pi) := by
      let Cbd : ℝ := 2 * m * Real.sqrt t * M / Real.pi * Real.sqrt eps
      have hIoo : IntegrableOn (R_err eps) (Ioo Real.pi (2 * Real.pi)) volume := by
        refine (integrableOn_const (C := Cbd) (hs := measure_Ioo_lt_top.ne)).mono'
          (hcont_R.aestronglyMeasurable measurableSet_Ioo) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
        obtain ⟨_, _, _, hw_re, _, hw_norm⟩ := sq_sub_sq_lowerSemi_slit ht hc hε.1 het hθ
        have hmw_re : 0 < ((m : ℂ) * (z_fn eps θ ^ 2 - (t : ℂ) ^ 2) ^ (1 / 2 : ℂ)).re := by
          simpa [Complex.mul_re] using mul_pos hm hw_re
        have hbk := norm_besselK_one_sub_inv_le hmw_re
        have hψ_mem : ‖ψ₀_ext ((x : ℂ) - z_fn eps θ)‖ ≤ M := by
          refine (hψ_bd ?_).le
          rw [Metric.mem_ball, dist_eq_norm, show ((x : ℂ) - z_fn eps θ) - ((x : ℂ) - (c : ℂ)) =
              -((eps : ℂ) * exp (I * (θ : ℂ))) by simp [z_fn], norm_neg, norm_mul,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε.1, mul_comm I _,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          exact he1
        have hnum : ‖I * (m : ℂ) * (t : ℂ) * exp (I * (m : ℂ) * (t : ℂ))‖ = m * t := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hm, abs_of_pos ht,
            show I * (m : ℂ) * (t : ℂ) = ((m * t : ℝ) : ℂ) * I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        have hjac : ‖I * (eps : ℂ) * exp (I * (θ : ℂ))‖ = eps := by
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hε.1, mul_comm I _, Complex.norm_exp_ofReal_mul_I, mul_one]
        have hden : Real.pi * Real.sqrt (eps * t) ≤
            ‖(Real.pi : ℂ) * (z_fn eps θ ^ 2 - (t : ℂ) ^ 2) ^ (1 / 2 : ℂ)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
          exact mul_le_mul_of_nonneg_left hw_norm Real.pi_pos.le
        have hsqrt_pos : 0 < Real.sqrt (eps * t) := Real.sqrt_pos.mpr (mul_pos hε.1 ht)
        have hfrac : ‖I * (m : ℂ) * (t : ℂ) * exp (I * (m : ℂ) * (t : ℂ)) /
            ((Real.pi : ℂ) * (z_fn eps θ ^ 2 - (t : ℂ) ^ 2) ^ (1 / 2 : ℂ))‖ ≤
            m * t / (Real.pi * Real.sqrt (eps * t)) := by
          rw [norm_div, hnum]
          exact div_le_div_of_nonneg_left (mul_pos hm ht).le (mul_pos Real.pi_pos hsqrt_pos) hden
        dsimp only [R_err]
        rw [norm_mul, norm_mul, norm_mul, hjac]
        calc ‖I * (m : ℂ) * (t : ℂ) * exp (I * (m : ℂ) * (t : ℂ)) /
                ((Real.pi : ℂ) * (z_fn eps θ ^ 2 - (t : ℂ) ^ 2) ^ (1 / 2 : ℂ))‖ *
              ‖Complex.besselK 1 ((m : ℂ) * (z_fn eps θ ^ 2 - (t : ℂ) ^ 2) ^ (1 / 2 : ℂ)) -
                ((m : ℂ) * (z_fn eps θ ^ 2 - (t : ℂ) ^ 2) ^ (1 / 2 : ℂ))⁻¹‖ *
              ‖ψ₀_ext ((x : ℂ) - z_fn eps θ)‖ * eps
            ≤ (m * t / (Real.pi * Real.sqrt (eps * t))) * 2 * M * eps := by
              refine mul_le_mul_of_nonneg_right ?_ hε.1.le
              refine mul_le_mul (mul_le_mul hfrac hbk (norm_nonneg _) (by positivity)) hψ_mem
                (norm_nonneg _) (by positivity)
          _ = Cbd := by
              have hsq : Real.sqrt (eps * t) = Real.sqrt eps * Real.sqrt t :=
                Real.sqrt_mul hε.1.le t
              have ht_sq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
              have he_sq : Real.sqrt eps * Real.sqrt eps = eps := Real.mul_self_sqrt hε.1.le
              calc (m * t / (Real.pi * Real.sqrt (eps * t))) * 2 * M * eps
                  = (m * (Real.sqrt t * Real.sqrt t) /
                      (Real.pi * (Real.sqrt eps * Real.sqrt t))) *
                      2 * M * (Real.sqrt eps * Real.sqrt eps) := by
                    rw [ht_sq, he_sq, hsq]
                _ = Cbd := by
                    dsimp only [Cbd]
                    field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr hε.1).ne',
                      (Real.sqrt_pos.mpr ht).ne']
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])]
      exact hIoo.congr_set_ae Ioo_ae_eq_Ioc.symm
    have hsplit_ae : ∀ᵐ θ ∂volume, θ ∈ uIoc Real.pi (2 * Real.pi) →
        salpeterPropagatorOuterComplex m t (z_fn eps θ) *
          ψ₀_ext ((x : ℂ) - z_fn eps θ) * (I * (eps : ℂ) * exp (I * (θ : ℂ))) =
          F_main eps θ + R_err eps θ := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (2 * Real.pi))] with θ h2π hmem
      rw [uIoc_of_le (by linarith [Real.pi_pos])] at hmem
      have hθ : θ ∈ Ioo Real.pi (2 * Real.pi) := ⟨hmem.1, lt_of_le_of_ne hmem.2 h2π⟩
      obtain ⟨_, hζ0, _, hw_re, hw_sq, _⟩ := sq_sub_sq_lowerSemi_slit ht hc hε.1 het hθ
      have hw0 : (z_fn eps θ ^ 2 - (t : ℂ) ^ 2) ^ (1 / 2 : ℂ) ≠ 0 := fun h0 ↦ by
        rw [h0, Complex.zero_re] at hw_re; exact lt_irrefl 0 hw_re
      have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      dsimp only [F_main, R_err]
      rw [salpeterPropagatorOuterComplex_apply, masslessPropagatorComplex_apply]
      dsimp only
      set w : ℂ := (z_fn eps θ ^ 2 - (t : ℂ) ^ 2) ^ (1 / 2 : ℂ)
      have hw_sq' : z_fn eps θ ^ 2 - (t : ℂ) ^ 2 = w ^ 2 := hw_sq.symm
      rw [hw_sq']
      field_simp [hmC, hpi, hw0]; ring
    rw [intervalIntegral.integral_congr_ae hsplit_ae,
      intervalIntegral.integral_add hint_main hint_R]
  simpa using (hmain_lim.add herr_lim).congr' hev_eq.symm

/-- Massive lower-semicircle detour integral around `z = -t` (`appx6:111-128`, `eq:Residues_8`):
$\lim_{\varepsilon \to 0^+} \int_{C_\varepsilon^1} G^m_{\mathrm{out}}(z, t)\psi_0(x - z)\,
\mathrm{d}z = +\frac{1}{2}\mathrm{e}^{\mathrm{i} m t}\psi_0(x + t)$. -/
theorem tendsto_lowerSemi_massivePropagator_neg {m t : ℝ} (hm : 0 < m) (ht : 0 < t) (x : ℝ)
    {ψ₀_ext : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ₀_ext ((x : ℂ) + (t : ℂ))) :
    Tendsto (fun eps : ℝ ↦ -TauCeti.Contour.lowerSemicircleIntegral (-t) eps
        (fun z ↦ salpeterPropagatorOuterComplex m t z * ψ₀_ext ((x : ℂ) - z)))
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℂ) * exp (I * (m : ℂ) * (t : ℂ)) * ψ₀_ext ((x : ℂ) + (t : ℂ)))) := by
  simp_rw [neg_lowerSemicircleIntegral_eq_pi_twoPi]
  have hψ' : AnalyticAt ℂ ψ₀_ext ((x : ℂ) - ((-t : ℝ) : ℂ)) := by simpa [sub_neg_eq_add] using hψ
  simpa [sub_neg_eq_add] using tendsto_lowerSemi_massive_core hm ht (Or.inl rfl) x hψ'

/-- Massive lower-semicircle detour integral around `z = +t` (`appx6:129-134`, repaired `-` sign):
$\lim_{\varepsilon \to 0^+} \int_{C_\varepsilon^2} G^m_{\mathrm{out}}(z, t)\psi_0(x - z)\,
\mathrm{d}z = -\frac{1}{2}\mathrm{e}^{\mathrm{i} m t}\psi_0(x - t)$. -/
theorem tendsto_lowerSemi_massivePropagator_pos {m t : ℝ} (hm : 0 < m) (ht : 0 < t) (x : ℝ)
    {ψ₀_ext : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ₀_ext ((x : ℂ) - (t : ℂ))) :
    Tendsto (fun eps : ℝ ↦ -TauCeti.Contour.lowerSemicircleIntegral t eps
        (fun z ↦ salpeterPropagatorOuterComplex m t z * ψ₀_ext ((x : ℂ) - z)))
      (𝓝[>] 0) (𝓝 (-(1 / 2 : ℂ) * exp (I * (m : ℂ) * (t : ℂ)) * ψ₀_ext ((x : ℂ) - (t : ℂ)))) := by
  simp_rw [neg_lowerSemicircleIntegral_eq_pi_twoPi]
  have hne : t ≠ -t := fun h ↦ ht.ne' (by linarith)
  simpa [hne, neg_div] using tendsto_lowerSemi_massive_core hm ht (Or.inr rfl) x hψ

/-- **Refuted source claim (`appx6:132-134`, `eq:Residues_9`)**: for `m > 0`, `t > 0`, the massive
lower-semicircle integral around `z = +t` converges to
$-\frac{1}{2}\mathrm{e}^{\mathrm{i} m t}\psi_0(x - t)$, NOT
$+\frac{1}{2}\mathrm{e}^{\mathrm{i} m t}\psi_0(x - t)$, whenever $\psi_0(x - t) \neq 0$. -/
theorem erratum_appx6_massive_lowerSemi_pos_pole {m t x : ℝ} (hm : 0 < m) (ht : 0 < t)
    {ψ₀_ext : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ₀_ext ((x : ℂ) - (t : ℂ)))
    (hne : ψ₀_ext ((x : ℂ) - (t : ℂ)) ≠ 0) :
    ¬ Tendsto (fun eps : ℝ ↦ -TauCeti.Contour.lowerSemicircleIntegral t eps
        (fun z ↦ salpeterPropagatorOuterComplex m t z * ψ₀_ext ((x : ℂ) - z)))
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℂ) * exp (I * (m : ℂ) * (t : ℂ)) * ψ₀_ext ((x : ℂ) - (t : ℂ)))) := by
  intro hbad
  have heq := tendsto_nhds_unique (tendsto_lowerSemi_massivePropagator_pos hm ht x hψ) hbad
  have hc : -(1 / 2 : ℂ) * exp (I * (m : ℂ) * (t : ℂ)) =
      (1 / 2 : ℂ) * exp (I * (m : ℂ) * (t : ℂ)) :=
    mul_right_cancel₀ hne heq
  have hc2 : -(1 / 2 : ℂ) = (1 / 2 : ℂ) :=
    mul_right_cancel₀ (Complex.exp_ne_zero _) hc
  norm_num at hc2

/-- **Refuted source claim (`appx6:141-145`, `eq:Residues_10`)**: for every mass `m > 0` and every
complex extension `Gm : ℂ → ℂ` matching `salpeterPropagator m y 1` away from `y = ±1`, on
`ψ₀ = harmonicInitialWave 1` at `x = 2`, `t = 1` the support of `ψ₀(2 - y)` lies strictly
inside `(3/2, 5/2)` (outside the light cone), so for every `R ≥ 4` the Cauchy PV exists as a
continuous integral with `(e^{-im} · PV).im > 0`, whereas the claimed
$\frac{1}{2}(\psi_0(x - t) + \psi_0(x + t))\mathrm{e}^{\mathrm{i} m t} = 0$. -/
theorem erratum_appx6_massive_pv_ne {m : ℝ} (hm : 0 < m) (Gm : ℂ → ℂ)
    (hGm : ∀ y : ℝ, y ^ 2 ≠ 1 → Gm (y : ℂ) = salpeterPropagator m y 1) :
    let ψ₀ : ℝ → ℂ := harmonicInitialWave 1
    let ψ₀_ext : ℂ → ℂ := fun w ↦ ψ₀ w.re
    ∀ R : ℝ, 4 ≤ R →
      TauCeti.Contour.CauchyPVExists (fun y : ℝ ↦ (y : ℂ)) (-R) R
        (fun z ↦ Gm z * ψ₀_ext ((2 : ℝ) - z)) ∧
      (exp (-I * (m : ℂ)) * TauCeti.Contour.cauchyPV (fun y : ℝ ↦ (y : ℂ)) (-R) R
          (fun z ↦ Gm z * ψ₀_ext ((2 : ℝ) - z))).im > 0 ∧
      TauCeti.Contour.cauchyPV (fun y : ℝ ↦ (y : ℂ)) (-R) R
          (fun z ↦ Gm z * ψ₀_ext ((2 : ℝ) - z)) ≠
        (1 / 2 : ℂ) * (ψ₀ (2 - 1) + ψ₀ (2 + 1)) * exp (I * (m : ℂ) * (1 : ℝ)) := by
  intro ψ₀ ψ₀_ext R hR
  let fReal : ℝ → ℝ := fun y ↦
    (m / (Real.pi * Real.sqrt (max (y ^ 2 - 1) 1))) *
      Real.besselK 1 (m * Real.sqrt (max (y ^ 2 - 1) 1)) *
      (if |2 - y| < 1 / 2 then Real.sqrt 2 * Real.cos (Real.pi * (2 - y)) else 0)
  let F_nice : ℝ → ℂ := fun y ↦ I * exp (I * (m : ℂ)) * (fReal y : ℂ)
  have hψ_eq : ∀ y : ℝ, ψ₀ (2 - y) =
      ((if |2 - y| < 1 / 2 then Real.sqrt 2 * Real.cos (Real.pi * (2 - y)) else 0 : ℝ) : ℂ) :=
    fun y ↦ by
      dsimp only [ψ₀]; rw [harmonicInitialWave_apply]
      split_ifs <;> simp [show (2 : ℝ) / 1 = 2 by norm_num]
  have hmatch : ∀ y : ℝ, Gm (y : ℂ) * ψ₀_ext ((2 : ℝ) - (y : ℂ)) = F_nice y := fun y ↦ by
    have hψ_arg : ψ₀_ext ((2 : ℝ) - (y : ℂ)) = ψ₀ (2 - y) := by
      dsimp only [ψ₀_ext]; simp
    rw [hψ_arg]
    by_cases hy : |2 - y| < 1 / 2
    · obtain ⟨hy1, hy2⟩ := abs_lt.mp hy
      have hy_gt : 3 / 2 < y := by linarith
      have hy2_gt : 1 < y ^ 2 := by nlinarith
      have hy_diff : 1 < y ^ 2 - 1 := by nlinarith
      have hmax : max (y ^ 2 - 1) 1 = y ^ 2 - 1 := max_eq_left hy_diff.le
      rw [hGm y hy2_gt.ne', salpeterPropagator_outer hm.ne' (by simpa using hy2_gt)]
      rw [hψ_eq y]; dsimp only [F_nice, fReal]; rw [hmax]
      simp only [hy, ↓reduceIte, Complex.ofReal_one, mul_one, one_pow]
      push_cast; ring
    · have h0 : ψ₀ (2 - y) = 0 := by
        dsimp only [ψ₀]; rw [harmonicInitialWave_apply, ite_eq_right_iff]
        exact fun h ↦ absurd h hy
      rw [h0, mul_zero]
      dsimp only [F_nice, fReal]; rw [ite_eq_right hy]; simp
  have hcont_f : Continuous fReal := by
    have hsqrt : Continuous fun y : ℝ ↦ Real.sqrt (max (y ^ 2 - 1) 1) :=
      ((continuous_id.pow 2).sub continuous_const |>.max continuous_const).sqrt
    have hbk : Continuous fun y : ℝ ↦ Real.besselK 1 (m * Real.sqrt (max (y ^ 2 - 1) 1)) :=
      (Real.contDiffOn_besselK_Ioi 1).continuousOn.comp_continuous
        (continuous_const.mul hsqrt) fun y ↦ by
          have : 0 < max (y ^ 2 - 1) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
          exact mul_pos hm (Real.sqrt_pos.mpr this)
    have hwave : Continuous fun y : ℝ ↦
        if |2 - y| < 1 / 2 then Real.sqrt 2 * Real.cos (Real.pi * (2 - y)) else 0 := by
      have h1 := continuous_harmonicInitialWave (delta := 1) zero_lt_one
      have h2 : Continuous fun y : ℝ ↦ harmonicInitialWave 1 (2 - y) :=
        h1.comp (continuous_const.sub continuous_id)
      have hre := Complex.continuous_re.comp h2
      refine hre.congr fun y ↦ ?_
      simp only [Function.comp_apply, harmonicInitialWave_apply,
        show (2 : ℝ) / 1 = 2 by norm_num, div_one]
      split_ifs <;> simp only [Complex.ofReal_re, Complex.zero_re]
    have hpre : Continuous fun y : ℝ ↦ m / (Real.pi * Real.sqrt (max (y ^ 2 - 1) 1)) :=
      continuous_const.div (continuous_const.mul hsqrt) fun y ↦
        mul_ne_zero Real.pi_ne_zero (Real.sqrt_pos.mpr
          (lt_of_lt_of_le zero_lt_one (le_max_right _ _))).ne'
    exact (hpre.mul hbk).mul hwave
  have hcont_F : Continuous F_nice :=
    continuous_const.mul (Complex.continuous_ofReal.comp hcont_f)
  have hder : ∀ y : ℝ, deriv (fun s : ℝ ↦ (s : ℂ)) y = 1 := fun y ↦
    Complex.ofRealCLM.hasDerivAt.deriv
  have hint_F : IntervalIntegrable (fun y : ℝ ↦ Gm (y : ℂ) * ψ₀_ext ((2 : ℝ) - (y : ℂ)) *
      deriv (fun s : ℝ ↦ (s : ℂ)) y) volume (-R) R := by
    simp_rw [hder, mul_one, hmatch]; exact hcont_F.intervalIntegrable (-R) R
  have hPV := TauCeti.Contour.HasCauchyPV.of_integrable
    (γ := fun s : ℝ ↦ (s : ℂ)) (f := fun z ↦ Gm z * ψ₀_ext ((2 : ℝ) - z)) hint_F
  have hpv_eq : TauCeti.Contour.cauchyPV (fun y : ℝ ↦ (y : ℂ)) (-R) R
      (fun z ↦ Gm z * ψ₀_ext ((2 : ℝ) - z)) = ∫ y in (-R)..R, F_nice y := by
    rw [hPV.cauchyPV_eq]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [hder, mul_one, hmatch]
  have hf_nn : ∀ y : ℝ, 0 ≤ fReal y := fun y ↦ by
    dsimp only [fReal]
    have hsqrt_pos : 0 < Real.sqrt (max (y ^ 2 - 1) 1) :=
      Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    have hbk_pos : 0 < Real.besselK 1 (m * Real.sqrt (max (y ^ 2 - 1) 1)) :=
      Real.besselK_pos 1 (mul_pos hm hsqrt_pos)
    have hw_nn : 0 ≤ if |2 - y| < 1 / 2 then Real.sqrt 2 * Real.cos (Real.pi * (2 - y)) else 0 := by
      split_ifs with hy
      · obtain ⟨h1, h2⟩ := abs_lt.mp hy
        exact mul_nonneg (Real.sqrt_nonneg 2) (Real.cos_nonneg_of_mem_Icc
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩)
      · exact le_rfl
    exact mul_nonneg (mul_nonneg (by positivity) hbk_pos.le) hw_nn
  have hf_pos_at2 : 0 < fReal 2 := by
    dsimp only [fReal]
    have hsqrt_pos : 0 < Real.sqrt (max ((2 : ℝ) ^ 2 - 1) 1) :=
      Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    have hbk_pos : 0 < Real.besselK 1 (m * Real.sqrt (max ((2 : ℝ) ^ 2 - 1) 1)) :=
      Real.besselK_pos 1 (mul_pos hm hsqrt_pos)
    rw [sub_self, abs_zero, ite_eq_left (by norm_num : (0 : ℝ) < 1 / 2),
      mul_zero, Real.cos_zero, mul_one]
    exact mul_pos (mul_pos (by positivity) hbk_pos) (Real.sqrt_pos.mpr two_pos)
  have hint_pos : 0 < ∫ y in (-R)..R, fReal y := by
    refine (intervalIntegral.integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hf_nn)
      (hcont_f.intervalIntegrable (-R) R)).mpr ⟨by linarith, ?_⟩
    have h_open : IsOpen ((fReal ⁻¹' Ioi 0) ∩ Ioo (-R) R) :=
      (isOpen_Ioi.preimage hcont_f).inter isOpen_Ioo
    have h_pos_meas : 0 < volume ((fReal ⁻¹' Ioi 0) ∩ Ioo (-R) R) :=
      h_open.measure_pos volume ⟨2, hf_pos_at2, by linarith, by linarith⟩
    exact h_pos_meas.trans_le (measure_mono fun y ⟨hy1, hy2⟩ ↦
      ⟨ne_of_gt hy1, Ioo_subset_Ioc_self hy2⟩)
  have him_pos : (exp (-I * (m : ℂ)) * TauCeti.Contour.cauchyPV (fun y : ℝ ↦ (y : ℂ)) (-R) R
      (fun z ↦ Gm z * ψ₀_ext ((2 : ℝ) - z))).im > 0 := by
    rw [hpv_eq, ← intervalIntegral.integral_const_mul,
      ← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm
        ((hcont_F.const_mul (exp (-I * (m : ℂ)))).intervalIntegrable (-R) R)]
    simp_rw [Complex.imCLM_apply]
    have hcongr : ∀ y ∈ uIcc (-R) R, (exp (-I * (m : ℂ)) * F_nice y).im = fReal y := fun y _ ↦ by
      dsimp only [F_nice]
      rw [show exp (-I * (m : ℂ)) * (I * exp (I * (m : ℂ)) * (fReal y : ℂ)) =
          I * ((fReal y : ℂ) * (exp (-I * (m : ℂ)) * exp (I * (m : ℂ)))) by ring,
        ← Complex.exp_add, show -I * (m : ℂ) + I * (m : ℂ) = 0 by ring, Complex.exp_zero, mul_one,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rwa [intervalIntegral.integral_congr hcongr]
  refine ⟨TauCeti.Contour.CauchyPVExists.intro hPV, him_pos, ?_⟩
  intro heq
  have h1 : ψ₀ (2 - 1) = 0 := by
    dsimp only [ψ₀]; rw [harmonicInitialWave_apply, ite_eq_right_iff.mpr (by norm_num)]
  have h2 : ψ₀ (2 + 1) = 0 := by
    dsimp only [ψ₀]; rw [harmonicInitialWave_apply, ite_eq_right_iff.mpr (by norm_num)]
  rw [h1, h2, add_zero, mul_zero, zero_mul] at heq
  rw [heq, mul_zero, Complex.zero_im] at him_pos
  exact lt_irrefl 0 him_pos

end Papers.arxiv_2407_00096

end
