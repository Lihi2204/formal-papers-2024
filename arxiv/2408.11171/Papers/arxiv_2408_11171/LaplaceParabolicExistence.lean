module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deeksha Tomer, Bankim Chandra Mandal,
   "Dirichlet-Neumann and Neumann-Neumann Waveform Relaxation Methods for PDEs with Time Delay",
   arXiv:2408.11171 (v1), https://arxiv.org/abs/2408.11171v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11171.LaplaceParabolic

import PaperLib.Analysis.ODE.ConstantCoeffBVP
import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parabolic Delay PDE: Bromwich Non-Vacuity Witnesses (`arXiv:2408.11171v1`)

Explicit Bromwich Laplace-inversion witnesses establishing joint non-vacuity of the parabolic
Laplace-admissibility predicates and the DNWR/NNWR Laplace-domain convergence theorems in
`Papers.arxiv_2408_11171.LaplaceParabolic` (`arXiv:2408.11171v1`, Section 2, Theorems 1–2),
proved in Lean with standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `exists_laplaceAdmissibleParabolicLeft_and_right`: joint existence of left and right
  Laplace-admissible solutions with strictly positive interface trace at `t = 1`.
* `exists_nontrivial_parabolic_dnwr_laplace_seq`: non-trivial DNWR sequence satisfying all
  hypotheses of `parabolic_dnwr_laplace_proof` with `0 < h 0 1`.
* `exists_nontrivial_parabolic_nnwr_laplace_seq`: non-trivial NNWR sequence satisfying all
  hypotheses of `parabolic_nnwr_laplace_proof` with `0 < g 0 1`.

## Source correspondence

* `templateArxiv.tex`: Section 2.1 and
  Section 2.2.
-/

public section

namespace Papers.arxiv_2408_11171

open Complex Filter MeasureTheory Set Topology

/-! ### Non-Vacuity Witnesses via Bromwich Inversion -/

private lemma re_parabolicDispersion_ofReal_pos {υ a₁ a₂ τ s : ℝ} (hυ : 0 < υ) (hτ : 0 ≤ τ)
    (hs : |a₁| + |a₂| + 1 ≤ s) :
    0 < (parabolicDispersion υ a₁ a₂ τ (s : ℂ)).re := by
  have hs_nn : 0 ≤ s := by linarith [abs_nonneg a₁, abs_nonneg a₂]
  have hexp_le : Real.exp (-(τ * s)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hτ hs_nn))
  have ha₂_le : -(a₂ * Real.exp (-(τ * s))) ≤ |a₂| := by
    calc -(a₂ * Real.exp (-(τ * s))) ≤ |a₂ * Real.exp (-(τ * s))| := neg_le_abs _
      _ = |a₂| * Real.exp (-(τ * s)) := by rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ |a₂| * 1 := mul_le_mul_of_nonneg_left hexp_le (abs_nonneg a₂)
      _ = |a₂| := mul_one _
  have hre : 1 ≤ ((s : ℂ) + (a₁ : ℂ) + (a₂ : ℂ) * Complex.exp (-(τ : ℂ) * (s : ℂ))).re := by
    rw [show (-(τ : ℂ) * (s : ℂ)) = ((-(τ * s) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero,
      sub_zero]
    linarith [neg_abs_le a₁]
  exact re_parabolicDispersion_pos hυ (Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith)))

private lemma hasDerivAt_cexp_mul_sub (c ω : ℂ) (L x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ c * Complex.exp (ω * ((z : ℂ) - (L : ℂ))))
      (c * ω * Complex.exp (ω * ((x : ℂ) - (L : ℂ)))) x :=
  ((((hasDerivAt_id' (x : ℂ)).sub_const (L : ℂ)).const_mul ω).cexp.const_mul c).comp_ofReal
    |>.congr_deriv (by ring)

private lemma one_add_sq_le_vert_pow (σ y : ℝ) {m : ℕ} (hm : 2 ≤ m) :
    1 + y ^ 2 ≤ (1 + ‖(σ : ℂ) + (y : ℂ) * Complex.I‖) ^ m := by
  set z : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
  have him : |y| ≤ ‖z‖ := by simpa [z] using Complex.abs_im_le_norm z
  have h2 : 1 + y ^ 2 ≤ (1 + ‖z‖) ^ 2 := by
    calc 1 + y ^ 2 = 1 + |y| ^ 2 := by rw [sq_abs]
      _ ≤ (1 + |y|) ^ 2 := by nlinarith [abs_nonneg y]
      _ ≤ (1 + ‖z‖) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  exact h2.trans (pow_le_pow_right₀ (by linarith [norm_nonneg z]) hm)

private lemma parabolicDispersion_vert_bounds {υ a₁ a₂ τ : ℝ} {z : ℂ}
    (hυ : 0 < υ) (hτ : 0 ≤ τ) (hz : max 0 (|a₁| + |a₂| + 1) ≤ z.re) :
    1 / υ ≤ (parabolicDispersion υ a₁ a₂ τ z).re ∧
    ‖parabolicDispersion υ a₁ a₂ τ z‖ ≤ ((2 + |a₁| + |a₂|) / υ) * (1 + ‖z‖) ∧
    z + (a₁ : ℂ) + (a₂ : ℂ) * Complex.exp (-(τ : ℂ) * z) ∈ Complex.slitPlane := by
  have hz_nn : 0 ≤ z.re := (le_max_left 0 _).trans hz
  have hz_lb : |a₁| + |a₂| + 1 ≤ z.re := (le_max_right 0 _).trans hz
  have hexp_le : ‖Complex.exp (-(τ : ℂ) * z)‖ ≤ 1 := by
    rw [Complex.norm_exp, _root_.neg_mul, Complex.neg_re, Complex.re_ofReal_mul]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  have ha₂_norm : ‖(a₂ : ℂ) * Complex.exp (-(τ : ℂ) * z)‖ ≤ |a₂| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hexp_le (abs_nonneg a₂)).trans_eq (mul_one _)
  set W : ℂ := z + (a₁ : ℂ) + (a₂ : ℂ) * Complex.exp (-(τ : ℂ) * z)
  have h1 := (Complex.abs_re_le_norm ((a₂ : ℂ) * Complex.exp (-(τ : ℂ) * z))).trans ha₂_norm
  have hre : 1 ≤ W.re := by
    simp only [W, Complex.add_re, Complex.ofReal_re]
    linarith [neg_abs_le a₁, neg_abs_le ((a₂ : ℂ) * Complex.exp (-(τ : ℂ) * z)).re]
  have hslit : W ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))
  have hW_norm_ge : 1 ≤ ‖W‖ := hre.trans ((le_abs_self W.re).trans (Complex.abs_re_le_norm W))
  have hre_disp : 1 / υ ≤ (parabolicDispersion υ a₁ a₂ τ z).re := by
    rw [parabolicDispersion_apply, Complex.div_ofReal_re]
    exact div_le_div_of_nonneg_right (by
      rw [Complex.re_cpow_half_eq_sqrt hslit]
      exact Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith))) hυ.le
  have h1z : ‖z + (a₁ : ℂ)‖ ≤ ‖z‖ + |a₁| := by
    simpa [Complex.norm_real] using norm_add_le z (a₁ : ℂ)
  have h3 : ‖W‖ ≤ ‖z‖ + |a₁| + |a₂| := (norm_add_le _ _).trans (by linarith)
  have hW_ub : ‖W‖ ≤ (1 + |a₁| + |a₂|) * (1 + ‖z‖) := by
    nlinarith [norm_nonneg z, abs_nonneg a₁, abs_nonneg a₂]
  have hsqrt_ub : Real.sqrt ‖W‖ ≤ (2 + |a₁| + |a₂|) * (1 + ‖z‖) := by
    nlinarith [Real.sq_sqrt (norm_nonneg W), Real.sqrt_nonneg ‖W‖, norm_nonneg W, norm_nonneg z]
  refine ⟨hre_disp, ?_, hslit⟩
  rw [parabolicDispersion_apply, norm_div, Complex.norm_cpow_half, Complex.norm_real,
    Real.norm_of_nonneg hυ.le, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hsqrt_ub hυ.le

private lemma norm_cexp_disp_le {υ a₁ a₂ τ L x : ℝ} {z : ℂ}
    (hυ : 0 < υ) (hτ : 0 ≤ τ) (hx : x ≤ L) (hz : max 0 (|a₁| + |a₂| + 1) ≤ z.re) :
    ‖Complex.exp (parabolicDispersion υ a₁ a₂ τ z * ((x : ℂ) - (L : ℂ)))‖ ≤ 1 := by
  obtain ⟨hre, _⟩ := parabolicDispersion_vert_bounds hυ hτ hz
  rw [Complex.norm_exp, ← Complex.ofReal_sub, Complex.re_mul_ofReal]
  exact Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos ((by positivity : (0 : ℝ) ≤ 1 / υ).trans hre)
      (sub_nonpos.mpr hx))

private lemma continuous_parabolicDispersion_vert {υ a₁ a₂ τ σ : ℝ}
    (hυ : 0 < υ) (hτ : 0 ≤ τ) (hσ : max 0 (|a₁| + |a₂| + 1) ≤ σ) :
    Continuous (fun y : ℝ ↦ parabolicDispersion υ a₁ a₂ τ ((σ : ℂ) + (y : ℂ) * Complex.I)) := by
  have hg : Continuous (fun y : ℝ ↦ (σ : ℂ) + (y : ℂ) * Complex.I) := by fun_prop
  refine continuous_iff_continuousAt.mpr fun y ↦
    ContinuousAt.comp (g := parabolicDispersion υ a₁ a₂ τ)
      (differentiableAt_parabolicDispersion υ a₁ a₂ τ
        (parabolicDispersion_vert_bounds hυ hτ ?_).2.2).continuousAt
      (hg.continuousAt (x := y))
  simpa using hσ

private lemma bromwichReal_slice_props {σ₀ σ s : ℝ} {H : ℂ → ℂ}
    (hH : HasHalfPlaneDecay σ₀ 0 H) (hσ : σ₀ < σ) (hs : σ + 1 ≤ s) :
    ContinuousOn (bromwichHalfPlaneReal σ H) (Ici 0) ∧
    ContinuousOn (bromwichHalfPlaneReal σ H) (Ioi 0) ∧
    IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖bromwichHalfPlaneReal σ H t‖) (Ioi 0) ∧
    Tendsto (fun t ↦ Real.exp (-(s * t)) * bromwichHalfPlaneReal σ H t) atTop (𝓝 0) := by
  have hcont := continuous_bromwichHalfPlaneReal hH hσ
  obtain ⟨C, hC, hbd⟩ := exists_norm_bromwichHalfPlane_le_mul_exp hH hσ
  have hmeas : AEStronglyMeasurable
      (fun t ↦ Real.exp (-(s * t)) * ‖bromwichHalfPlaneReal σ H t‖)
      (volume.restrict (Ioi 0)) :=
    ((Continuous.continuousOn (by fun_prop)).mul
      hcont.norm.continuousOn).aestronglyMeasurable measurableSet_Ioi
  have hint :
      IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖bromwichHalfPlaneReal σ H t‖) (Ioi 0) := by
    refine ((exp_neg_integrableOn_Ioi 0 zero_lt_one).const_mul C).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := mem_Ioi.mp ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs, abs_abs]
    have hle1 := (Complex.abs_re_le_norm _).trans (hbd t)
    have hexp : Real.exp (-(s * t)) * Real.exp (σ * t) ≤ Real.exp (-1 * t) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    calc Real.exp (-(s * t)) * |bromwichHalfPlaneReal σ H t|
        ≤ Real.exp (-(s * t)) * (C * Real.exp (σ * t)) :=
          mul_le_mul_of_nonneg_left hle1 (Real.exp_pos _).le
      _ = C * (Real.exp (-(s * t)) * Real.exp (σ * t)) := by ring
      _ ≤ C * Real.exp (-1 * t) := mul_le_mul_of_nonneg_left hexp hC
  have htend : Tendsto (fun t ↦ Real.exp (-(s * t)) * bromwichHalfPlaneReal σ H t) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul C)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hle1 := (Complex.abs_re_le_norm _).trans (hbd t)
    have hexp : Real.exp (-(s * t)) * Real.exp (σ * t) ≤ Real.exp (-t) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    calc Real.exp (-(s * t)) * |bromwichHalfPlaneReal σ H t|
        ≤ Real.exp (-(s * t)) * (C * Real.exp (σ * t)) :=
          mul_le_mul_of_nonneg_left hle1 (Real.exp_pos _).le
      _ = C * (Real.exp (-(s * t)) * Real.exp (σ * t)) := by ring
      _ ≤ C * Real.exp (-t) := mul_le_mul_of_nonneg_left hexp hC
  exact ⟨hcont.continuousOn, hcont.continuousOn, hint, htend⟩

private lemma integrableOn_exp_neg_mul_norm_const_mul {f : ℝ → ℝ} {s : ℝ} (c : ℝ)
    (hf : IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖f t‖) (Ioi 0)) :
    IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖c * f t‖) (Ioi 0) :=
  IntegrableOn.congr_fun (hf.const_mul ‖c‖)
    (fun t _ ↦ by rw [norm_mul]; ring) measurableSet_Ioi

private lemma laplaceTransform_bromwichReal_of_conj {σ₀ σ s : ℝ} {H : ℂ → ℂ}
    (hH : HasHalfPlaneDecay σ₀ 0 H) (hσ : σ₀ < σ) (hs : σ < s)
    (hconj : ∀ z : ℂ, σ₀ < z.re → H (star z) = star (H z)) :
    LaplaceTransform.laplaceTransform (bromwichHalfPlaneReal σ H) (s : ℂ) = H (s : ℂ) := by
  have hs₀ : σ₀ < s := hσ.trans hs
  rw [LaplaceTransform.laplaceTransform_ofReal, LaplaceTransform.realLaplaceTransform_def,
    integral_Ioi_exp_neg_mul_bromwichHalfPlaneReal_eq hH hσ hs₀]
  have hstar : star (H (s : ℂ)) = H (s : ℂ) := by
    have hc := hconj (s : ℂ) (by simpa using hs₀)
    simpa only [Complex.star_def, Complex.conj_ofReal] using hc.symm
  have him : (H (s : ℂ)).im = 0 := by
    have h := congrArg Complex.im hstar
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  exact Complex.ext (by simp) (by simp [him])

private lemma continuous_bromwichReal_clamped_x {υ a₁ a₂ τ L t : ℝ} {A : ℂ → ℂ}
    (hυ : 0 < υ) (hτ : 0 ≤ τ)
    (hA_cont : Continuous (fun y : ℝ ↦
      A (((max 1 (|a₁| + |a₂| + 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
    {C : ℝ} (hA_bd : ∀ y : ℝ,
      ‖A (((max 1 (|a₁| + |a₂| + 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C * (1 + y ^ 2)⁻¹) :
    Continuous (fun x : ℝ ↦ bromwichHalfPlaneReal (max 1 (|a₁| + |a₂| + 2))
      (fun z ↦ A z * Complex.exp (parabolicDispersion υ a₁ a₂ τ z *
        ((min x L : ℝ) - (L : ℂ)))) t) := by
  let σ₀ := max 0 (|a₁| + |a₂| + 1)
  let σ := max 1 (|a₁| + |a₂| + 2)
  have hσ_ge : σ₀ ≤ σ := by
    dsimp [σ₀, σ]
    rcases max_cases (0 : ℝ) (|a₁| + |a₂| + 1) with ⟨h0, _⟩ | ⟨h1, _⟩
    · rw [h0]; exact le_trans zero_le_one (le_max_left _ _)
    · rw [h1]; exact le_trans (by linarith) (le_max_right _ _)
  have hdisp_cont := continuous_parabolicDispersion_vert hυ hτ hσ_ge
  have hcont_c : Continuous (fun x : ℝ ↦ ∫ y : ℝ,
      Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t) * (A ((σ : ℂ) + (y : ℂ) * Complex.I) *
        Complex.exp (parabolicDispersion υ a₁ a₂ τ ((σ : ℂ) + (y : ℂ) * Complex.I) *
          ((min x L : ℝ) - (L : ℂ))))) := by
    refine continuous_iff_continuousAt.mpr fun _ ↦ continuousAt_of_dominated
      (bound := fun y : ℝ ↦ (Real.exp (σ * t) * C) * (1 + y ^ 2)⁻¹) ?_ ?_
      (integrable_inv_one_add_sq.const_mul _) ?_
    · exact Eventually.of_forall fun x ↦ (((by fun_prop : Continuous fun y : ℝ ↦
        Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t))).mul
        (hA_cont.mul (Complex.continuous_exp.comp
          (hdisp_cont.mul continuous_const)))).aestronglyMeasurable
    · refine Eventually.of_forall fun x ↦ Eventually.of_forall fun y ↦ ?_
      set z : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
      have hexp_t : ‖Complex.exp (z * t)‖ = Real.exp (σ * t) := by
        rw [Complex.norm_exp]; simp [z]
      have hz_re : max 0 (|a₁| + |a₂| + 1) ≤ z.re := by
        have hre : z.re = σ := by simp [z]
        exact hre ▸ hσ_ge
      have hexp_x := norm_cexp_disp_le (a₁ := a₁) (a₂ := a₂) (z := z) hυ hτ
        (min_le_right x L) hz_re
      rw [norm_mul, norm_mul, hexp_t, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul (hA_bd y) hexp_x (norm_nonneg _) ((norm_nonneg _).trans (hA_bd y))).trans_eq
          (mul_one _))
        (Real.exp_pos _).le
    · refine Eventually.of_forall fun y ↦ Continuous.continuousAt ?_
      have hmin_c : Continuous (fun x : ℝ ↦ ((min x L : ℝ) : ℂ) - (L : ℂ)) :=
        (Complex.continuous_ofReal.comp (continuous_id.min continuous_const)).sub continuous_const
      exact continuous_const.mul (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul hmin_c)))
  simp_rw [bromwichHalfPlaneReal_def, bromwichHalfPlane_def, verticalLineIntegral_def]
  exact Complex.continuous_re.comp (continuous_const.mul hcont_c)

private lemma hasParamVerticalDecay_witness {υ a₁ a₂ τ L : ℝ} (hυ : 0 < υ) (hτ : 0 ≤ τ) :
    HasParamVerticalDecay (max 1 (|a₁| + |a₂| + 2)) (Iio L) 2
      (fun z x ↦ halfLineDirichletLeft L (parabolicDispersion υ a₁ a₂ τ z)
        (bromwichOrder7Hat 0 z) x) := by
  let σ₀ := max 0 (|a₁| + |a₂| + 1)
  let σ := max 1 (|a₁| + |a₂| + 2)
  have hσ : σ₀ < σ := by
    dsimp [σ₀, σ]
    rcases max_cases (0 : ℝ) (|a₁| + |a₂| + 1) with ⟨h0, _⟩ | ⟨h1, _⟩
    · rw [h0]; exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    · rw [h1]; exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hhat : HasHalfPlaneDecay σ₀ 5 (bromwichOrder7Hat 0) :=
    (hasHalfPlaneDecay_bromwichOrder7Hat 0).mono_abscissa
      (by dsimp [σ₀]; linarith [le_max_left (0 : ℝ) (|a₁| + |a₂| + 1)])
  obtain ⟨Ch, hCh, hbh⟩ := hhat.2 σ hσ
  let Cω : ℝ := (2 + |a₁| + |a₂|) / υ
  have hCω : 0 < Cω := by dsimp [Cω]; positivity
  rw [hasParamVerticalDecay_iff]
  refine ⟨fun y ↦ ?_, fun x _ ↦ ?_, fun x₀ hx₀ ↦ ⟨Iio L, Iio_mem_nhds hx₀, Subset.rfl, ?_⟩⟩
  · set z : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
    have hlin : ContDiff ℝ 2 (fun u : ℝ ↦
        parabolicDispersion υ a₁ a₂ τ z * (Complex.ofRealCLM u - (L : ℂ))) :=
      contDiff_const.mul (Complex.ofRealCLM.contDiff.sub contDiff_const)
    exact ((contDiff_const (c := bromwichOrder7Hat 0 z)).mul hlin.cexp).contDiffOn.congr
      fun u _ ↦ by simp only [halfLineDirichletLeft_apply]; rfl
  · have h1 : Continuous (fun y : ℝ ↦ bromwichOrder7Hat 0 ((σ : ℂ) + (y : ℂ) * Complex.I)) :=
      hhat.1.continuousOn.comp_continuous (by fun_prop) fun y ↦ by
        change σ₀ < ((σ : ℂ) + (y : ℂ) * Complex.I).re; simpa using hσ
    have h2 := continuous_parabolicDispersion_vert hυ hτ hσ.le
    exact (h1.mul
      (Complex.continuous_exp.comp (h2.mul continuous_const))).aestronglyMeasurable.congr
      (Eventually.of_forall fun y ↦ by simp only [halfLineDirichletLeft_apply]; rfl)
  · intro j k hjk
    let Ck : ℝ := Ch * (1 + Cω + Cω ^ 2)
    refine ⟨Ck, by positivity, fun y x hx ↦ ?_⟩
    set z : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
    have hz_ge : σ₀ ≤ z.re := by simpa [z] using hσ.le
    obtain ⟨_, hω_bd, _⟩ := parabolicDispersion_vert_bounds hυ hτ hz_ge
    have hexp_le := norm_cexp_disp_le hυ hτ (mem_Iio.mp hx).le hz_ge
    have hhat_le : ‖bromwichOrder7Hat 0 z‖ ≤ Ch / (1 + ‖z‖) ^ 7 := hbh z (by simp [z])
    have h1z : 0 < 1 + ‖z‖ := by positivity
    have hit_bound : ‖iteratedDeriv k (fun u ↦
        halfLineDirichletLeft L (parabolicDispersion υ a₁ a₂ τ z)
          (bromwichOrder7Hat 0 z) u) x‖ ≤ Ck / (1 + ‖z‖) ^ (7 - k) := by
      rcases k with _ | _ | k
      · simp only [iteratedDeriv_zero, Nat.sub_zero, halfLineDirichletLeft_apply, norm_mul]
        exact (mul_le_mul hhat_le hexp_le (norm_nonneg _) (div_nonneg hCh (by positivity))).trans
          ((mul_one _).trans_le (div_le_div_of_nonneg_right
            (by dsimp [Ck]; nlinarith [hCh, hCω]) (by positivity)))
      · rw [iteratedDeriv_one, deriv_halfLineDirichletLeft, norm_mul, norm_mul]
        have h1 : ‖bromwichOrder7Hat 0 z‖ * ‖parabolicDispersion υ a₁ a₂ τ z‖ ≤
            (Ch * Cω) / (1 + ‖z‖) ^ 6 := by
          calc ‖bromwichOrder7Hat 0 z‖ * ‖parabolicDispersion υ a₁ a₂ τ z‖
              ≤ (Ch / (1 + ‖z‖) ^ 7) * (Cω * (1 + ‖z‖)) :=
                mul_le_mul hhat_le hω_bd (norm_nonneg _) (by positivity)
            _ = (Ch * Cω) / (1 + ‖z‖) ^ 6 := by
                rw [show (1 + ‖z‖) ^ 7 = (1 + ‖z‖) * (1 + ‖z‖) ^ 6 by ring]
                field_simp [h1z.ne']
        exact (mul_le_mul h1 hexp_le (norm_nonneg _) (by positivity)).trans
          ((mul_one _).trans_le (div_le_div_of_nonneg_right
            (by dsimp [Ck, Cω]; nlinarith [hCh, sq_nonneg Cω]) (by positivity)))
      · obtain rfl : k = 0 := by omega
        rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_deriv_halfLineDirichletLeft,
          halfLineDirichletLeft_apply, norm_mul, norm_pow, norm_mul]
        calc ‖parabolicDispersion υ a₁ a₂ τ z‖ ^ 2 * _
            ≤ (Cω * (1 + ‖z‖)) ^ 2 * ((Ch / (1 + ‖z‖) ^ 7) * 1) :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hω_bd 2)
                (mul_le_mul hhat_le hexp_le (norm_nonneg _) (div_nonneg hCh (by positivity)))
                (by positivity) (by positivity)
          _ = (Ch * Cω ^ 2) / (1 + ‖z‖) ^ 5 := by
              rw [show (1 + ‖z‖) ^ 7 = (1 + ‖z‖) ^ 2 * (1 + ‖z‖) ^ 5 by ring]
              field_simp [h1z.ne']
          _ ≤ Ck / (1 + ‖z‖) ^ 5 :=
              div_le_div_of_nonneg_right (by dsimp [Ck]; nlinarith [hCh, hCω]) (by positivity)
    have hzj : ‖z ^ j‖ ≤ (1 + ‖z‖) ^ j :=
      (norm_pow z j).le.trans (pow_le_pow_left₀ (norm_nonneg z) (by linarith) j)
    rw [norm_mul]
    calc ‖z ^ j‖ * ‖iteratedDeriv k _ x‖
        ≤ (1 + ‖z‖) ^ j * (Ck / (1 + ‖z‖) ^ (7 - k)) :=
          mul_le_mul hzj hit_bound (norm_nonneg _) (by positivity)
      _ = Ck / (1 + ‖z‖) ^ (7 - k - j) := by
          rw [show (1 + ‖z‖) ^ (7 - k) = (1 + ‖z‖) ^ j * (1 + ‖z‖) ^ (7 - k - j) by
            rw [← pow_add]; congr 1; omega]
          field_simp [h1z.ne']
      _ ≤ Ck / (1 + y ^ 2) := div_le_div_of_nonneg_left (by positivity) (by positivity)
          (one_add_sq_le_vert_pow σ y (by omega))

private noncomputable def witnessLeft (υ a₁ a₂ τ L : ℝ) (x t : ℝ) : ℝ :=
  bromwichHalfPlaneReal (max 1 (|a₁| + |a₂| + 2))
    (fun z ↦ halfLineDirichletLeft L (parabolicDispersion υ a₁ a₂ τ z)
      (bromwichOrder7Hat 0 z) x) t

private lemma hasHalfPlaneDecay_witness_integrand {υ a₁ a₂ τ L x : ℝ}
    (hυ : 0 < υ) (hτ : 0 ≤ τ) (hx : x ≤ L) :
    let σ₀ := max 0 (|a₁| + |a₂| + 1)
    let F : ℂ → ℂ := fun z ↦
      halfLineDirichletLeft L (parabolicDispersion υ a₁ a₂ τ z) (bromwichOrder7Hat 0 z) x
    HasHalfPlaneDecay σ₀ 5 F ∧
    HasHalfPlaneDecay σ₀ 4 (fun z ↦ parabolicDispersion υ a₁ a₂ τ z * F z) ∧
    HasHalfPlaneDecay σ₀ 3 (fun z ↦ parabolicDispersion υ a₁ a₂ τ z ^ 2 * F z) := by
  intro σ₀ F
  have hhat : HasHalfPlaneDecay σ₀ 5 (bromwichOrder7Hat 0) :=
    (hasHalfPlaneDecay_bromwichOrder7Hat 0).mono_abscissa
      (by dsimp [σ₀]; linarith [le_max_left (0 : ℝ) (|a₁| + |a₂| + 1)])
  have hdiff_ω : DifferentiableOn ℂ (parabolicDispersion υ a₁ a₂ τ) {z : ℂ | σ₀ < z.re} :=
    fun z hz ↦ (differentiableAt_parabolicDispersion υ a₁ a₂ τ
      (parabolicDispersion_vert_bounds hυ hτ (mem_ofPred_eq.mp hz).le).2.2).differentiableWithinAt
  have hdiff_F : DifferentiableOn ℂ F {z : ℂ | σ₀ < z.re} := by
    have heq : F = fun z ↦
        bromwichOrder7Hat 0 z * Complex.exp (parabolicDispersion υ a₁ a₂ τ z * (x - L)) := by
      ext z; simp [F]
    rw [heq]; exact hhat.1.mul ((hdiff_ω.mul_const _).cexp)
  have hF : HasHalfPlaneDecay σ₀ 5 F := by
    refine ⟨hdiff_F, fun σ₁ hσ₁ ↦ ?_⟩
    obtain ⟨Ch, hCh, hbh⟩ := hhat.2 σ₁ hσ₁
    refine ⟨Ch, hCh, fun z hz ↦ ?_⟩
    simp only [F, halfLineDirichletLeft_apply, norm_mul]
    exact (mul_le_mul (hbh z hz) (norm_cexp_disp_le hυ hτ hx (hσ₁.le.trans hz))
      (norm_nonneg _) (div_nonneg hCh (by positivity))).trans_eq (mul_one _)
  let Cω : ℝ := (2 + |a₁| + |a₂|) / υ
  have hCω : 0 < Cω := by dsimp [Cω]; positivity
  refine ⟨hF, ⟨hdiff_ω.mul hdiff_F, fun σ₁ hσ₁ ↦ ?_⟩,
      ⟨(hdiff_ω.pow 2).mul hdiff_F, fun σ₁ hσ₁ ↦ ?_⟩⟩
  · obtain ⟨Ch, hCh, hbh⟩ := hF.2 σ₁ hσ₁
    refine ⟨Cω * Ch, by positivity, fun z hz ↦ ?_⟩
    obtain ⟨_, hω_bd, _⟩ := parabolicDispersion_vert_bounds hυ hτ (hσ₁.le.trans hz)
    have h1z : 0 < 1 + ‖z‖ := by positivity
    rw [norm_mul]
    calc ‖parabolicDispersion υ a₁ a₂ τ z‖ * ‖F z‖
        ≤ (Cω * (1 + ‖z‖)) * (Ch / (1 + ‖z‖) ^ (5 + 2)) :=
          mul_le_mul hω_bd (hbh z hz) (norm_nonneg _) (by positivity)
      _ = (Cω * Ch) / (1 + ‖z‖) ^ (4 + 2) := by
          rw [show (1 + ‖z‖) ^ (5 + 2) = (1 + ‖z‖) * (1 + ‖z‖) ^ (4 + 2) by ring]
          field_simp [h1z.ne']
  · obtain ⟨Ch, hCh, hbh⟩ := hF.2 σ₁ hσ₁
    refine ⟨Cω ^ 2 * Ch, by positivity, fun z hz ↦ ?_⟩
    obtain ⟨_, hω_bd, _⟩ := parabolicDispersion_vert_bounds hυ hτ (hσ₁.le.trans hz)
    have h1z : 0 < 1 + ‖z‖ := by positivity
    rw [norm_mul, norm_pow]
    calc ‖parabolicDispersion υ a₁ a₂ τ z‖ ^ 2 * ‖F z‖
        ≤ (Cω * (1 + ‖z‖)) ^ 2 * (Ch / (1 + ‖z‖) ^ (5 + 2)) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hω_bd 2) (hbh z hz)
            (norm_nonneg _) (by positivity)
      _ = (Cω ^ 2 * Ch) / (1 + ‖z‖) ^ (3 + 2) := by
          rw [show (1 + ‖z‖) ^ (5 + 2) = (1 + ‖z‖) ^ 2 * (1 + ‖z‖) ^ (3 + 2) by ring]
          field_simp [h1z.ne']

private lemma isLaplaceAdmissibleParabolicLeft_witness {υ a₁ a₂ τ L : ℝ}
    (hυ : 0 < υ) (hτ : 0 ≤ τ) :
    IsLaplaceAdmissibleParabolicLeft υ a₁ a₂ τ L (max 1 (|a₁| + |a₂| + 2) + 1)
      (witnessLeft υ a₁ a₂ τ L) ∧
    (∀ t : ℝ, witnessLeft υ a₁ a₂ τ L L t =
      bromwichOrder7Waveform 0 (max 1 (|a₁| + |a₂| + 2)) t) := by
  let σ₀ := max 0 (|a₁| + |a₂| + 1)
  let σ := max 1 (|a₁| + |a₂| + 2)
  let F : ℂ → ℝ → ℂ := fun z x ↦
    halfLineDirichletLeft L (parabolicDispersion υ a₁ a₂ τ z) (bromwichOrder7Hat 0 z) x
  have hσ : σ₀ < σ := by
    dsimp [σ₀, σ]
    rcases max_cases (0 : ℝ) (|a₁| + |a₂| + 1) with ⟨h0, _⟩ | ⟨h1, _⟩
    · rw [h0]; exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    · rw [h1]; exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hparam := hasParamVerticalDecay_witness (υ := υ) (a₁ := a₁) (a₂ := a₂) (τ := τ) (L := L)
    hυ hτ
  have hcd_space : ∀ t : ℝ, ContDiffOn ℝ 2 (fun y ↦ witnessLeft υ a₁ a₂ τ L y t) (Iio L) :=
    fun t ↦ ((contDiffOn_bromwichHalfPlaneReal_param isOpen_Iio hparam).comp
      (contDiffOn_const.prodMk contDiffOn_id) (fun _ hy ↦ ⟨mem_univ t, hy⟩)).congr
      (fun _ _ ↦ rfl)
  have hhat : HasHalfPlaneDecay σ₀ 5 (bromwichOrder7Hat 0) :=
    (hasHalfPlaneDecay_bromwichOrder7Hat 0).mono_abscissa
      (by dsimp [σ₀]; linarith [le_max_left (0 : ℝ) (|a₁| + |a₂| + 1)])
  have hconj_hat : ∀ z : ℂ, bromwichOrder7Hat 0 (star z) = star (bromwichOrder7Hat 0 z) :=
    fun z ↦ by
    change 1 / (starRingEnd ℂ z + 0 + 1) ^ 7 = starRingEnd ℂ (1 / (z + 0 + 1) ^ 7); simp
  have hconj_F : ∀ x : ℝ, ∀ z : ℂ, σ₀ < z.re → F (star z) x = star (F z x) := by
    intro x z hz
    have hstar_disp := parabolicDispersion_star υ a₁ a₂ τ
      (parabolicDispersion_vert_bounds hυ hτ hz.le).2.2
    have hstar_hat := hconj_hat z
    change halfLineDirichletLeft L (parabolicDispersion υ a₁ a₂ τ (star z))
        (bromwichOrder7Hat 0 (star z)) x =
      star (halfLineDirichletLeft L (parabolicDispersion υ a₁ a₂ τ z)
        (bromwichOrder7Hat 0 z) x)
    rw [halfLineDirichletLeft_apply, halfLineDirichletLeft_apply, hstar_disp, hstar_hat]
    change starRingEnd ℂ (bromwichOrder7Hat 0 z) *
        Complex.exp (starRingEnd ℂ (parabolicDispersion υ a₁ a₂ τ z) * (↑x - ↑L)) =
      starRingEnd ℂ (bromwichOrder7Hat 0 z *
        Complex.exp (parabolicDispersion υ a₁ a₂ τ z * (↑x - ↑L)))
    simp [← Complex.exp_conj]
  have hspace1 : ∀ x < L, ∀ t : ℝ, spatialDeriv (witnessLeft υ a₁ a₂ τ L) x t =
      bromwichHalfPlaneReal σ (fun z ↦ parabolicDispersion υ a₁ a₂ τ z * F z x) t := by
    intro x hx t
    have hit := iteratedDeriv_bromwichHalfPlaneReal_param isOpen_Iio hparam (k := 1)
      (by omega) (t := t) hx
    rw [iteratedDeriv_one] at hit; rw [spatialDeriv_apply]
    refine hit.trans (congrArg (fun H ↦ bromwichHalfPlaneReal σ H t) (funext fun z ↦ ?_))
    rw [iteratedDeriv_one]
    exact (deriv_halfLineDirichletLeft L (parabolicDispersion υ a₁ a₂ τ z)
      (bromwichOrder7Hat 0 z) x).trans (by dsimp [F]; rw [halfLineDirichletLeft_apply]; ring)
  have hspace2 : ∀ x < L, ∀ t : ℝ, spatialDeriv2 (witnessLeft υ a₁ a₂ τ L) x t =
      bromwichHalfPlaneReal σ (fun z ↦ parabolicDispersion υ a₁ a₂ τ z ^ 2 * F z x) t := by
    intro x hx t
    have hit := iteratedDeriv_bromwichHalfPlaneReal_param isOpen_Iio hparam (k := 2)
      le_rfl (t := t) hx
    rw [iteratedDeriv_succ, iteratedDeriv_one] at hit; rw [spatialDeriv2_apply]
    refine hit.trans (congrArg (fun H ↦ bromwichHalfPlaneReal σ H t) (funext fun z ↦ ?_))
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact deriv_deriv_halfLineDirichletLeft L _ _ x
  have hbd_eq : ∀ t : ℝ, boundarySpatialDeriv (witnessLeft υ a₁ a₂ τ L) (Iic L) L t =
      bromwichHalfPlaneReal σ
        (fun z ↦ parabolicDispersion υ a₁ a₂ τ z * bromwichOrder7Hat 0 z) t := by
    intro t
    obtain ⟨Ch, hCh, hbh⟩ := hhat.2 σ hσ
    let Cω : ℝ := (2 + |a₁| + |a₂|) / υ
    have hCω : 0 < Cω := by dsimp [Cω]; positivity
    have h1 : Continuous (fun y : ℝ ↦ bromwichOrder7Hat 0 ((σ : ℂ) + (y : ℂ) * Complex.I)) :=
      hhat.1.continuousOn.comp_continuous (by fun_prop) fun y ↦ by
        change σ₀ < ((σ : ℂ) + (y : ℂ) * Complex.I).re; simpa using hσ
    have h2 := continuous_parabolicDispersion_vert hυ hτ hσ.le
    have hclamped0 := continuous_bromwichReal_clamped_x (A := bromwichOrder7Hat 0)
      (C := Ch) (L := L) (t := t) hυ hτ h1 fun y ↦ by
      set z : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
      exact (hbh z (by simp [z])).trans ((div_le_div_of_nonneg_left hCh (by positivity)
        (one_add_sq_le_vert_pow σ y (by omega))).trans_eq (div_eq_mul_inv _ _))
    have hclamped1 := continuous_bromwichReal_clamped_x
      (A := fun z ↦ parabolicDispersion υ a₁ a₂ τ z * bromwichOrder7Hat 0 z)
      (C := Cω * Ch) (L := L) (t := t) hυ hτ (h2.mul h1) fun y ↦ by
      set z : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
      have hre_z : σ₀ ≤ z.re := by simpa only [z, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
        sub_self, add_zero] using hσ.le
      obtain ⟨_, hω_bd, _⟩ := parabolicDispersion_vert_bounds hυ hτ hre_z
      have h1z : 0 < 1 + ‖z‖ := by positivity
      have hmul : ‖parabolicDispersion υ a₁ a₂ τ z * bromwichOrder7Hat 0 z‖ ≤
          (Cω * Ch) / (1 + ‖z‖) ^ 6 := by
        rw [norm_mul]
        calc ‖parabolicDispersion υ a₁ a₂ τ z‖ * ‖bromwichOrder7Hat 0 z‖
            ≤ (Cω * (1 + ‖z‖)) * (Ch / (1 + ‖z‖) ^ 7) :=
              mul_le_mul hω_bd (hbh z (by simp [z])) (norm_nonneg _) (by positivity)
          _ = (Cω * Ch) / (1 + ‖z‖) ^ 6 := by
              rw [show (1 + ‖z‖) ^ 7 = (1 + ‖z‖) * (1 + ‖z‖) ^ 6 by ring]; field_simp [h1z.ne']
      exact hmul.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity)
        (one_add_sq_le_vert_pow σ y (by omega))).trans_eq (div_eq_mul_inv _ _))
    have hcont_within :
        ContinuousWithinAt (fun y ↦ witnessLeft υ a₁ a₂ τ L y t) (Iic L) L :=
      hclamped0.continuousWithinAt.congr
        (fun y hy ↦ congrArg (fun H ↦ bromwichHalfPlaneReal σ H t)
          (funext fun z ↦ by rw [halfLineDirichletLeft_apply, min_eq_left hy]))
        (congrArg (fun H ↦ bromwichHalfPlaneReal σ H t)
          (funext fun z ↦ by rw [halfLineDirichletLeft_apply, min_self]))
    have hdiff_lt : ∀ᶠ y in 𝓝[<] L, DifferentiableAt ℝ (fun w ↦ witnessLeft υ a₁ a₂ τ L w t) y :=
      Eventually.mono self_mem_nhdsWithin fun y hy ↦
        ((hcd_space t).differentiableOn (by norm_num)).differentiableAt (Iio_mem_nhds hy)
    have hderiv_eq : deriv (fun y ↦ witnessLeft υ a₁ a₂ τ L y t) =ᶠ[𝓝[<] L] fun y ↦
        bromwichHalfPlaneReal σ (fun z ↦ (parabolicDispersion υ a₁ a₂ τ z * bromwichOrder7Hat 0 z) *
          Complex.exp (parabolicDispersion υ a₁ a₂ τ z * ((min y L : ℝ) - (L : ℂ)))) t := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [← spatialDeriv_apply, hspace1 y hy t]
      refine congrArg (fun H ↦ bromwichHalfPlaneReal σ H t) (funext fun z ↦ ?_)
      dsimp [F]; rw [halfLineDirichletLeft_apply, min_eq_left (mem_Iio.mp hy).le]; ring
    have htend : Tendsto (deriv (fun y ↦ witnessLeft υ a₁ a₂ τ L y t)) (𝓝[<] L)
        (𝓝 (bromwichHalfPlaneReal σ
          (fun z ↦ parabolicDispersion υ a₁ a₂ τ z * bromwichOrder7Hat 0 z) t)) := by
      have hlim := (hclamped1.continuousAt (x := L)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Iio L))
      have hval : bromwichHalfPlaneReal σ (fun z ↦
          (parabolicDispersion υ a₁ a₂ τ z * bromwichOrder7Hat 0 z) *
            Complex.exp (parabolicDispersion υ a₁ a₂ τ z * ((min L L : ℝ) - (L : ℂ)))) t =
          bromwichHalfPlaneReal σ
            (fun z ↦ parabolicDispersion υ a₁ a₂ τ z * bromwichOrder7Hat 0 z) t := by simp
      rw [hval] at hlim
      exact hlim.congr' hderiv_eq.symm
    rw [boundarySpatialDeriv_apply]
    exact derivWithin_Iic_of_tendsto_deriv hcont_within hdiff_lt htend
  have hbd_decay : HasHalfPlaneDecay σ₀ 4
      (fun z ↦ parabolicDispersion υ a₁ a₂ τ z * bromwichOrder7Hat 0 z) := by
    have h := (hasHalfPlaneDecay_witness_integrand (a₁ := a₁) (a₂ := a₂) (x := L) hυ hτ le_rfl).2.1
    refine ⟨h.1.congr fun z _ ↦ by dsimp [F]; simp, fun σ₁ hσ₁ ↦ ?_⟩
    obtain ⟨C, hC, hb⟩ := h.2 σ₁ hσ₁
    exact ⟨C, hC, fun z hz ↦ by simpa [F] using hb z hz⟩
  refine ⟨?_, fun t ↦ ?_⟩
  · rw [isLaplaceAdmissibleParabolicLeft_iff]
    refine ⟨fun x hx t ht ↦ ?_, fun x hx t ht ↦ ?_, fun s hs ↦ ?_⟩
    · exact bromwichHalfPlaneReal_eq_zero_of_nonpos
        ((hasHalfPlaneDecay_witness_integrand (a₁ := a₁) (a₂ :=
          a₂) hυ hτ hx).1.mono_order (Nat.zero_le 5)) hσ ht
    · obtain ⟨hdec_F, _, hdec_ω2⟩ := hasHalfPlaneDecay_witness_integrand (a₁ := a₁) (a₂ :=
      a₂) hυ hτ hx.le
      have hF0 := hdec_F.mono_order (Nat.zero_le 5)
      have hzF0 := (hdec_F.mono_order (by omega : 1 ≤ 5)).mul_id
      have hω2_0 := (hdec_ω2.mono_order (Nat.zero_le 3)).const_mul ((υ ^ 2 : ℝ) : ℂ)
      have ha₁_0 := hF0.const_mul (a₁ : ℂ)
      have ha₂_0 := (hF0.cexp_neg_mul hτ).const_mul (a₂ : ℂ)
      have htime_eq : timeDeriv (witnessLeft υ a₁ a₂ τ L) x t =
          bromwichHalfPlaneReal σ (fun z ↦ z * F z x) t := by
        have hit := iteratedDeriv_bromwichHalfPlaneReal
          (hdec_F.mono_order (by omega : 1 ≤ 5)) hσ le_rfl t
        rw [iteratedDeriv_one] at hit; simp only [pow_one] at hit; rw [timeDeriv_apply]; exact hit
      have hsub_eq : witnessLeft υ a₁ a₂ τ L x (t - τ) =
          bromwichHalfPlaneReal σ (fun z ↦ Complex.exp (-z * (τ : ℂ)) * F z x) t :=
        (bromwichHalfPlaneReal_sub_delay hF0 hσ hτ t).symm
      have hcur_eq : witnessLeft υ a₁ a₂ τ L x t = bromwichHalfPlaneReal σ (fun z ↦ F z x) t := rfl
      rw [parabolicDelayOp_apply, htime_eq, hspace2 x hx t, hsub_eq]
      conv_lhs => rw [hcur_eq]
      rw [← bromwichHalfPlaneReal_ofReal_mul σ (υ ^ 2),
        ← bromwichHalfPlaneReal_ofReal_mul σ a₁, ← bromwichHalfPlaneReal_ofReal_mul σ a₂,
        ← bromwichHalfPlaneReal_sub t hzF0 hω2_0 hσ,
        ← bromwichHalfPlaneReal_add t (hzF0.sub hω2_0) ha₁_0 hσ,
        ← bromwichHalfPlaneReal_add t ((hzF0.sub hω2_0).add ha₁_0) ha₂_0 hσ]
      refine (congrArg (fun H ↦ bromwichHalfPlaneReal σ H t) (funext fun z ↦ ?_)).trans
        (bromwichHalfPlaneReal_zero σ t)
      push_cast
      rw [show (-z * (τ : ℂ)) = -(τ : ℂ) * z by ring]
      linear_combination -F z x * parabolicDispersion_sq hυ.ne' a₁ a₂ τ z
    · have hσs : σ < s := by linarith
      have hlap_F : ∀ x ≤ L, LaplaceTransform.laplaceTransform (witnessLeft υ a₁ a₂ τ L x) (s : ℂ) =
          bromwichOrder7Hat 0 (s : ℂ) *
            Complex.exp (parabolicDispersion υ a₁ a₂ τ (s : ℂ) * ((x : ℂ) - (L : ℂ))) := by
        intro x hx
        have h := laplaceTransform_bromwichReal_of_conj
          ((hasHalfPlaneDecay_witness_integrand (a₁ := a₁) (a₂ :=
            a₂) hυ hτ hx).1.mono_order (Nat.zero_le 5))
          hσ hσs (hconj_F x)
        change LaplaceTransform.laplaceTransform (witnessLeft υ a₁ a₂ τ L x) (s : ℂ) =
          F (s : ℂ) x at h
        rw [h]; exact halfLineDirichletLeft_apply L (parabolicDispersion υ a₁ a₂ τ (s : ℂ))
          (bromwichOrder7Hat 0 (s : ℂ)) x
      have hlap_dx : ∀ x < L,
          LaplaceTransform.laplaceTransform (spatialDeriv (witnessLeft υ a₁ a₂ τ L) x) (s : ℂ) =
            bromwichOrder7Hat 0 (s : ℂ) * parabolicDispersion υ a₁ a₂ τ (s : ℂ) *
              Complex.exp (parabolicDispersion υ a₁ a₂ τ (s : ℂ) * ((x : ℂ) - (L : ℂ))) := by
        intro x hx
        have hdec := (hasHalfPlaneDecay_witness_integrand (a₁ := a₁) (a₂ :=
          a₂) hυ hτ hx.le).2.1.mono_order
          (Nat.zero_le 4)
        rw [show spatialDeriv (witnessLeft υ a₁ a₂ τ L) x =
            bromwichHalfPlaneReal σ (fun z ↦ parabolicDispersion υ a₁ a₂ τ z * F z x) from
            funext (hspace1 x hx),
          laplaceTransform_bromwichReal_of_conj hdec hσ hσs fun z hz ↦ by
            have hcF : halfLineDirichletLeft L (parabolicDispersion υ a₁ a₂ τ (star z))
                (bromwichOrder7Hat 0 (star z)) x =
                star (halfLineDirichletLeft L (parabolicDispersion υ a₁ a₂ τ z)
                  (bromwichOrder7Hat 0 z) x) := hconj_F x z hz
            change parabolicDispersion υ a₁ a₂ τ (star z) *
                halfLineDirichletLeft L (parabolicDispersion υ a₁ a₂ τ (star z))
                  (bromwichOrder7Hat 0 (star z)) x =
              star (parabolicDispersion υ a₁ a₂ τ z *
                halfLineDirichletLeft L (parabolicDispersion υ a₁ a₂ τ z)
                  (bromwichOrder7Hat 0 z) x)
            rw [hcF, parabolicDispersion_star υ a₁ a₂ τ
              (parabolicDispersion_vert_bounds hυ hτ hz.le).2.2, star_mul']]
        dsimp [F]; rw [halfLineDirichletLeft_apply]; ring
      have hlap_dxx : ∀ x < L,
          LaplaceTransform.laplaceTransform (spatialDeriv2 (witnessLeft υ a₁ a₂ τ L) x) (s : ℂ) =
            parabolicDispersion υ a₁ a₂ τ (s : ℂ) ^ 2 *
              (bromwichOrder7Hat 0 (s : ℂ) *
                Complex.exp (parabolicDispersion υ a₁ a₂ τ (s : ℂ) * ((x : ℂ) - (L : ℂ)))) := by
        intro x hx
        have hdec := (hasHalfPlaneDecay_witness_integrand (a₁ := a₁) (a₂ :=
          a₂) hυ hτ hx.le).2.2.mono_order
          (Nat.zero_le 3)
        rw [show spatialDeriv2 (witnessLeft υ a₁ a₂ τ L) x =
            bromwichHalfPlaneReal σ (fun z ↦ parabolicDispersion υ a₁ a₂ τ z ^ 2 * F z x) from
            funext (hspace2 x hx),
          laplaceTransform_bromwichReal_of_conj hdec hσ hσs fun z hz ↦ by
            have hcF : halfLineDirichletLeft L (parabolicDispersion υ a₁ a₂ τ (star z))
                (bromwichOrder7Hat 0 (star z)) x =
                star (halfLineDirichletLeft L (parabolicDispersion υ a₁ a₂ τ z)
                  (bromwichOrder7Hat 0 z) x) := hconj_F x z hz
            change parabolicDispersion υ a₁ a₂ τ (star z) ^ 2 *
                halfLineDirichletLeft L (parabolicDispersion υ a₁ a₂ τ (star z))
                  (bromwichOrder7Hat 0 (star z)) x =
              star (parabolicDispersion υ a₁ a₂ τ z ^ 2 *
                halfLineDirichletLeft L (parabolicDispersion υ a₁ a₂ τ z)
                  (bromwichOrder7Hat 0 z) x)
            rw [hcF, parabolicDispersion_star υ a₁ a₂ τ
              (parabolicDispersion_vert_bounds hυ hτ hz.le).2.2, ← star_pow, star_mul']]
        dsimp [F]; rw [halfLineDirichletLeft_apply]
      have hlap_bd :
          LaplaceTransform.laplaceTransform
              (boundarySpatialDeriv (witnessLeft υ a₁ a₂ τ L) (Iic L) L) (s : ℂ) =
            bromwichOrder7Hat 0 (s : ℂ) * parabolicDispersion υ a₁ a₂ τ (s : ℂ) *
              Complex.exp (parabolicDispersion υ a₁ a₂ τ (s : ℂ) * ((L : ℂ) - (L : ℂ))) := by
        rw [show boundarySpatialDeriv (witnessLeft υ a₁ a₂ τ L) (Iic L) L = bromwichHalfPlaneReal σ
            (fun z ↦ parabolicDispersion υ a₁ a₂ τ z * bromwichOrder7Hat 0 z) from
            funext hbd_eq,
          laplaceTransform_bromwichReal_of_conj
            (hbd_decay.mono_order (Nat.zero_le 4)) hσ hσs fun z hz ↦ by
              rw [parabolicDispersion_star υ a₁ a₂ τ
                (parabolicDispersion_vert_bounds hυ hτ hz.le).2.2, hconj_hat, star_mul']]
        simp [mul_comm]
      refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, ⟨?_, ?_⟩, ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_, ?_⟩
      · obtain ⟨hc1, _, hint1, _⟩ := bromwichReal_slice_props
          ((hasHalfPlaneDecay_witness_integrand hυ hτ hx).1.mono_order (Nat.zero_le 5)) hσ hs
        exact ⟨hc1, hint1⟩
      · obtain ⟨hdec_F, _, hdec_ω2⟩ :=
          hasHalfPlaneDecay_witness_integrand (a₁ := a₁) (a₂ := a₂) hυ hτ hx.le
        have hF0 := hdec_F.mono_order (Nat.zero_le 5)
        have hzF0 := (hdec_F.mono_order (by omega : 1 ≤ 5)).mul_id
        have hω2_0 := hdec_ω2.mono_order (Nat.zero_le 3)
        have htime_fn : timeDeriv (witnessLeft υ a₁ a₂ τ L) x =
            bromwichHalfPlaneReal σ (fun z ↦ z * F z x) := by
          ext t
          have hit := iteratedDeriv_bromwichHalfPlaneReal
            (hdec_F.mono_order (by omega : 1 ≤ 5)) hσ le_rfl t
          rw [iteratedDeriv_one] at hit; simp only [pow_one] at hit; rw [timeDeriv_apply]; exact hit
        have hspace2_fn : spatialDeriv2 (witnessLeft υ a₁ a₂ τ L) x =
            bromwichHalfPlaneReal σ (fun z ↦ parabolicDispersion υ a₁ a₂ τ z ^ 2 * F z x) :=
          funext (hspace2 x hx)
        refine ⟨fun t _ ↦ ?_, ?_, ?_, ?_, (bromwichReal_slice_props hF0 hσ hs).2.2.2⟩
        · have hd := ((contDiff_bromwichHalfPlaneReal
            (hdec_F.mono_order (by omega : 1 ≤ 5)) hσ).differentiable
            (by norm_num) t).hasDerivAt
          change HasDerivAt (bromwichHalfPlaneReal σ fun z ↦ F z x)
            (timeDeriv (witnessLeft υ a₁ a₂ τ L) x t) t
          rw [timeDeriv_apply]
          have hit := iteratedDeriv_bromwichHalfPlaneReal
            (hdec_F.mono_order (by omega : 1 ≤ 5)) hσ le_rfl t
          rw [iteratedDeriv_one] at hit; simp only [pow_one] at hit
          exact hit ▸ hd
        · rw [hspace2_fn]; exact (bromwichReal_slice_props hω2_0 hσ hs).2.1
        · rw [htime_fn]; exact (bromwichReal_slice_props hzF0 hσ hs).2.2.1
        · rw [hspace2_fn]; exact (bromwichReal_slice_props hω2_0 hσ hs).2.2.1
      · rw [show boundarySpatialDeriv (witnessLeft υ a₁ a₂ τ L) (Iic L) L = bromwichHalfPlaneReal σ
            (fun z ↦ parabolicDispersion υ a₁ a₂ τ z * bromwichOrder7Hat 0 z) from
            funext hbd_eq]
        exact (bromwichReal_slice_props (hbd_decay.mono_order (Nat.zero_le 4)) hσ hs).2.1
      · rw [show boundarySpatialDeriv (witnessLeft υ a₁ a₂ τ L) (Iic L) L = bromwichHalfPlaneReal σ
            (fun z ↦ parabolicDispersion υ a₁ a₂ τ z * bromwichOrder7Hat 0 z) from
            funext hbd_eq]
        exact (bromwichReal_slice_props (hbd_decay.mono_order (Nat.zero_le 4)) hσ hs).2.2.1
      · exact ContinuousOn.congr (fun y _ ↦ (hasDerivAt_cexp_mul_sub (bromwichOrder7Hat 0 (s : ℂ))
          (parabolicDispersion υ a₁ a₂ τ (s : ℂ)) L y).continuousAt.continuousWithinAt) hlap_F
      · rw [hlap_dx x hx]
        exact (hasDerivAt_cexp_mul_sub (bromwichOrder7Hat 0 (s : ℂ))
          (parabolicDispersion υ a₁ a₂ τ (s : ℂ)) L x).congr_of_eventuallyEq
          (Eventually.mono (Iio_mem_nhds hx) fun y hy ↦ hlap_F y (mem_Iio.mp hy).le)
      · rw [hlap_dxx x hx]
        exact ((hasDerivAt_cexp_mul_sub
          (bromwichOrder7Hat 0 (s : ℂ) * parabolicDispersion υ a₁ a₂ τ (s : ℂ))
          (parabolicDispersion υ a₁ a₂ τ (s : ℂ)) L x).congr_deriv (by ring)).congr_of_eventuallyEq
          (Eventually.mono (Iio_mem_nhds hx) fun y hy ↦ hlap_dx y hy)
      · rw [hlap_bd]
        exact (hasDerivAt_cexp_mul_sub (bromwichOrder7Hat 0 (s : ℂ))
          (parabolicDispersion υ a₁ a₂ τ (s : ℂ)) L L).hasDerivWithinAt.congr
          hlap_F (hlap_F L le_rfl)
      · have hω_pos : 0 < (parabolicDispersion υ a₁ a₂ τ (s : ℂ)).re :=
          re_parabolicDispersion_ofReal_pos hυ hτ
            (by linarith [le_max_right (1 : ℝ) (|a₁| + |a₂| + 2)])
        exact (tendsto_halfLineDirichletLeft_atBot (L := L) hω_pos
          (bromwichOrder7Hat 0 (s : ℂ))).congr'
          (Eventually.mono (eventually_le_atBot L) fun x hx ↦ by
            dsimp only; rw [halfLineDirichletLeft_apply, hlap_F x hx])
  · change bromwichHalfPlaneReal σ (fun z ↦ F z L) t = bromwichOrder7Waveform 0 σ t
    simp_rw [F, halfLineDirichletLeft_eval_interface]
    rfl

/-- **Non-vacuity (Admissibility)**: For all `0 < υ`, `0 ≤ τ`, `a₁`, `a₂`, `L`, there exist `s₀`
and left/right Laplace-admissible solutions `uLeft`, `uRight` with `0 < uLeft L 1` and
`0 < uRight L 1`. -/
theorem exists_laplaceAdmissibleParabolicLeft_and_right {υ a₁ a₂ τ L : ℝ}
    (hυ : 0 < υ) (hτ : 0 ≤ τ) :
    ∃ (s₀ : ℝ) (uLeft uRight : ℝ → ℝ → ℝ),
      IsLaplaceAdmissibleParabolicLeft υ a₁ a₂ τ L s₀ uLeft ∧
      IsLaplaceAdmissibleParabolicRight υ a₁ a₂ τ L s₀ uRight ∧
      0 < uLeft L 1 ∧ 0 < uRight L 1 := by
  obtain ⟨huLeft, htrace⟩ := isLaplaceAdmissibleParabolicLeft_witness (L := L) hυ hτ
  let σ := max 1 (|a₁| + |a₂| + 2)
  have hσ : -(0 + 1 / 2 : ℝ) < σ := by linarith [le_max_left (1 : ℝ) (|a₁| + |a₂| + 2)]
  have hpos : 0 < witnessLeft υ a₁ a₂ τ L L 1 := by
    rw [htrace 1]; exact bromwichOrder7Waveform_pos hσ zero_lt_one
  refine ⟨σ + 1, witnessLeft υ a₁ a₂ τ L, reflectAt L (witnessLeft υ a₁ a₂ τ L),
    huLeft, isLaplaceAdmissibleParabolicRight_reflectAt huLeft, hpos, ?_⟩
  simpa [reflectAt_apply, show 2 * L - L = L by ring] using hpos

/-- **Non-vacuity (Theorem 1 — Parabolic DNWR)**: For all `0 < υ`, `0 ≤ τ`, `a₁`, `a₂`, `L`, `θ`,
there exists a non-trivial sequence `(h, e₁, e₂)` satisfying all hypotheses of
`parabolic_dnwr_laplace_proof` with `0 < h 0 1`. -/
theorem exists_nontrivial_parabolic_dnwr_laplace_seq {υ a₁ a₂ τ L : ℝ} (θ : ℝ)
    (hυ : 0 < υ) (hτ : 0 ≤ τ) :
    ∃ (s₀ : ℝ) (h : ℕ → ℝ → ℝ) (e₁ e₂ : ℕ → ℝ → ℝ → ℝ),
      (∀ k : ℕ, ContinuousOn (h k) (Ioi 0)) ∧
      (∀ k : ℕ, IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * ‖h k t‖) (Ioi 0)) ∧
      (∀ k : ℕ, IsLaplaceAdmissibleParabolicLeft υ a₁ a₂ τ L s₀ (e₁ (k + 1))) ∧
      (∀ k : ℕ, ∀ t > 0, e₁ (k + 1) L t = h k t) ∧
      (∀ k : ℕ, IsLaplaceAdmissibleParabolicRight υ a₁ a₂ τ L s₀ (e₂ (k + 1))) ∧
      (∀ k : ℕ, ∀ t > 0,
        boundarySpatialDeriv (e₂ (k + 1)) (Ici L) L t =
          boundarySpatialDeriv (e₁ (k + 1)) (Iic L) L t) ∧
      (∀ k : ℕ, ∀ t > 0, h (k + 1) t = dnwrUpdate θ (h k) (e₂ (k + 1) L) t) ∧
      0 < h 0 1 := by
  let σ := max 1 (|a₁| + |a₂| + 2)
  let s₀ := σ + 1
  obtain ⟨hU₁, htrace⟩ := isLaplaceAdmissibleParabolicLeft_witness (L := L) hυ hτ
  let h₀ := bromwichOrder7Waveform 0 σ
  let ρ : ℝ := 1 - 2 * θ
  let h : ℕ → ℝ → ℝ := fun k t ↦ ρ ^ k * h₀ t
  let e₁ : ℕ → ℝ → ℝ → ℝ := fun | 0, _, _ => 0 | m + 1, x, t => ρ ^ m * witnessLeft υ a₁ a₂ τ L x t
  let e₂ : ℕ → ℝ → ℝ → ℝ := fun | 0, _, _ => 0 | m + 1, x, t => -reflectAt L (e₁ (m + 1)) x t
  have hσ₀ : -(0 + 1 / 2 : ℝ) < σ := by linarith [le_max_left (1 : ℝ) (|a₁| + |a₂| + 2)]
  have hdec : HasHalfPlaneDecay (-(0 + 1 / 2 : ℝ)) 0 (bromwichOrder7Hat 0) :=
    (hasHalfPlaneDecay_bromwichOrder7Hat 0).mono_order (Nat.zero_le 5)
  obtain ⟨_, hcont₀, hint₀, _⟩ := bromwichReal_slice_props hdec hσ₀ (le_refl s₀)
  refine ⟨s₀, h, e₁, e₂,
    fun k ↦ continuousOn_const.mul hcont₀,
    fun k ↦ integrableOn_exp_neg_mul_norm_const_mul (ρ ^ k) hint₀,
    fun k ↦ isLaplaceAdmissibleParabolicLeft_const_mul (ρ ^ k) hU₁,
    fun k t _ ↦ by dsimp [h, e₁, h₀]; rw [htrace t],
    fun k ↦ isLaplaceAdmissibleParabolicRight_neg_reflectAt
      (isLaplaceAdmissibleParabolicLeft_const_mul (ρ ^ k) hU₁),
    fun k t _ ↦ boundarySpatialDeriv_Ici_neg_reflectAt L (e₁ (k + 1)) t,
    fun k t _ ↦ ?_, ?_⟩
  · have htr : e₂ (k + 1) L t = -h k t := by
      change -reflectAt L (e₁ (k + 1)) L t = -(ρ ^ k * h₀ t)
      rw [reflectAt_apply, show 2 * L - L = L by ring]
      dsimp [e₁, h₀]; rw [htrace t]
    rw [dnwrUpdate_of_neg θ (h k) (e₂ (k + 1) L) htr]
    dsimp [h, ρ]; ring
  · dsimp [h, h₀]; rw [pow_zero, one_mul]; exact bromwichOrder7Waveform_pos hσ₀ zero_lt_one

/-- **Non-vacuity (Theorem 2 — Parabolic NNWR)**: For all `0 < υ`, `0 ≤ τ`, `a₁`, `a₂`, `L`, `θ`,
there exists a non-trivial sequence `(g, e₁, e₂, φ₁, φ₂)` satisfying all hypotheses of
`parabolic_nnwr_laplace_proof` with `0 < g 0 1`. -/
theorem exists_nontrivial_parabolic_nnwr_laplace_seq {υ a₁ a₂ τ L : ℝ} (θ : ℝ)
    (hυ : 0 < υ) (hτ : 0 ≤ τ) :
    ∃ (s₀ : ℝ) (g : ℕ → ℝ → ℝ) (e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ),
      (∀ k : ℕ, ContinuousOn (g k) (Ioi 0)) ∧
      (∀ k : ℕ, IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * ‖g k t‖) (Ioi 0)) ∧
      (∀ k : ℕ, IsLaplaceAdmissibleParabolicLeft υ a₁ a₂ τ L s₀ (e₁ (k + 1))) ∧
      (∀ k : ℕ, ∀ t > 0, e₁ (k + 1) L t = g k t) ∧
      (∀ k : ℕ, IsLaplaceAdmissibleParabolicRight υ a₁ a₂ τ L s₀ (e₂ (k + 1))) ∧
      (∀ k : ℕ, ∀ t > 0, e₂ (k + 1) L t = g k t) ∧
      (∀ k : ℕ, IsLaplaceAdmissibleParabolicLeft υ a₁ a₂ τ L s₀ (φ₁ (k + 1))) ∧
      (∀ k : ℕ, ∀ t > 0,
        boundarySpatialDeriv (φ₁ (k + 1)) (Iic L) L t =
          boundarySpatialDeriv (e₁ (k + 1)) (Iic L) L t -
            boundarySpatialDeriv (e₂ (k + 1)) (Ici L) L t) ∧
      (∀ k : ℕ, IsLaplaceAdmissibleParabolicRight υ a₁ a₂ τ L s₀ (φ₂ (k + 1))) ∧
      (∀ k : ℕ, ∀ t > 0,
        boundarySpatialDeriv (φ₂ (k + 1)) (Ici L) L t =
          -(boundarySpatialDeriv (e₁ (k + 1)) (Iic L) L t -
            boundarySpatialDeriv (e₂ (k + 1)) (Ici L) L t)) ∧
      (∀ k : ℕ, ∀ t > 0, g (k + 1) t = nnwrUpdate θ (g k) (φ₁ (k + 1) L) (φ₂ (k + 1) L) t) ∧
      0 < g 0 1 := by
  let σ := max 1 (|a₁| + |a₂| + 2)
  let s₀ := σ + 1
  obtain ⟨hU₁, htrace⟩ := isLaplaceAdmissibleParabolicLeft_witness (L := L) hυ hτ
  let h₀ := bromwichOrder7Waveform 0 σ
  let ρ : ℝ := 1 - 4 * θ
  let g : ℕ → ℝ → ℝ := fun k t ↦ ρ ^ k * h₀ t
  let e₁ : ℕ → ℝ → ℝ → ℝ := fun | 0, _, _ => 0 | m + 1, x, t => ρ ^ m * witnessLeft υ a₁ a₂ τ L x t
  let e₂ : ℕ → ℝ → ℝ → ℝ := fun | 0, _, _ => 0 | m + 1, x, t => reflectAt L (e₁ (m + 1)) x t
  let φ₁ : ℕ → ℝ → ℝ → ℝ := fun | 0, _, _ => 0 | m + 1, x, t => 2 * e₁ (m + 1) x t
  let φ₂ : ℕ → ℝ → ℝ → ℝ := fun | 0, _, _ => 0 | m + 1, x, t => reflectAt L (φ₁ (m + 1)) x t
  have hσ₀ : -(0 + 1 / 2 : ℝ) < σ := by linarith [le_max_left (1 : ℝ) (|a₁| + |a₂| + 2)]
  have hdec : HasHalfPlaneDecay (-(0 + 1 / 2 : ℝ)) 0 (bromwichOrder7Hat 0) :=
    (hasHalfPlaneDecay_bromwichOrder7Hat 0).mono_order (Nat.zero_le 5)
  obtain ⟨_, hcont₀, hint₀, _⟩ := bromwichReal_slice_props hdec hσ₀ (le_refl s₀)
  refine ⟨s₀, g, e₁, e₂, φ₁, φ₂,
    fun k ↦ continuousOn_const.mul hcont₀,
    fun k ↦ integrableOn_exp_neg_mul_norm_const_mul (ρ ^ k) hint₀,
    fun k ↦ isLaplaceAdmissibleParabolicLeft_const_mul (ρ ^ k) hU₁,
    fun k t _ ↦ by dsimp [g, e₁, h₀]; rw [htrace t],
    fun k ↦ isLaplaceAdmissibleParabolicRight_reflectAt
      (isLaplaceAdmissibleParabolicLeft_const_mul (ρ ^ k) hU₁),
    fun k t _ ↦ by
      change reflectAt L (e₁ (k + 1)) L t = ρ ^ k * h₀ t
      rw [reflectAt_apply, show 2 * L - L = L by ring]
      dsimp [e₁, h₀]; rw [htrace t],
    fun k ↦ isLaplaceAdmissibleParabolicLeft_const_mul 2
      (isLaplaceAdmissibleParabolicLeft_const_mul (ρ ^ k) hU₁),
    fun k t _ ↦ by
      change boundarySpatialDeriv (fun x t ↦ 2 * e₁ (k + 1) x t) (Iic L) L t =
        boundarySpatialDeriv (e₁ (k + 1)) (Iic L) L t -
          boundarySpatialDeriv (reflectAt L (e₁ (k + 1))) (Ici L) L t
      rw [boundarySpatialDeriv_const_mul, boundarySpatialDeriv_Ici_reflectAt]; ring,
    fun k ↦ isLaplaceAdmissibleParabolicRight_reflectAt
      (isLaplaceAdmissibleParabolicLeft_const_mul 2
        (isLaplaceAdmissibleParabolicLeft_const_mul (ρ ^ k) hU₁)),
    fun k t _ ↦ by
      change boundarySpatialDeriv (reflectAt L (φ₁ (k + 1))) (Ici L) L t =
        -(boundarySpatialDeriv (e₁ (k + 1)) (Iic L) L t -
          boundarySpatialDeriv (reflectAt L (e₁ (k + 1))) (Ici L) L t)
      rw [boundarySpatialDeriv_Ici_reflectAt]
      change -boundarySpatialDeriv (fun x t ↦ 2 * e₁ (k + 1) x t) (Iic L) L t = _
      rw [boundarySpatialDeriv_const_mul, boundarySpatialDeriv_Ici_reflectAt]; ring,
    fun k t _ ↦ ?_, ?_⟩
  · have htr₁ : φ₁ (k + 1) L t = 2 * g k t := by
      change 2 * (ρ ^ k * witnessLeft υ a₁ a₂ τ L L t) = 2 * (ρ ^ k * h₀ t)
      rw [htrace t]
    have htr₂ : φ₂ (k + 1) L t = 2 * g k t := by
      change reflectAt L (φ₁ (k + 1)) L t = 2 * g k t
      rw [reflectAt_apply, show 2 * L - L = L by ring, htr₁]
    rw [nnwrUpdate_of_two_add_two θ (g k) (φ₁ (k + 1) L) (φ₂ (k + 1) L) htr₁ htr₂]
    dsimp [g, ρ]; ring
  · dsimp [g, h₀]; rw [pow_zero, one_mul]; exact bromwichOrder7Waveform_pos hσ₀ zero_lt_one

end Papers.arxiv_2408_11171

end
