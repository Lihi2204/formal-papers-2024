module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duc Trong Dang, Van Ha Hoang, Phuc Hung
   Thai, "Nonparametric density estimation for stationary processes under multiplicative
   measurement errors", arXiv:2403.13410, https://arxiv.org/abs/2403.13410. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2403_13410.Defs

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Papers.arxiv_2403_13410.ConvolutionAndMixing

/-!
# Frequency-Localized Smooth Bump and Local Hölder Perturbation

This module constructs the bandlimited smooth frequency bump $\varphi_0^*(p)$ and its inverse
Fourier transform $\varphi_0(v)$, together with quadratic tail decay and exact Fourier inversion,
used to build the local Hölder perturbation $\psi(u)$ in
`Papers/arxiv-2403.13410/MinimaxLowerPerturbation.lean`.

## Main declarations

- `Papers.«arxiv-2403.13410».bumpPhi`: smooth even compactly supported bump on $[-2, 2]$.
- `Papers.«arxiv-2403.13410».phiZero` and `Papers.«arxiv-2403.13410».fourier_phiZero_eq_bumpPhi`:
  real inverse Fourier transform $\varphi_0(v)$ with quadratic tail decay and unit Fourier
  inversion.

## Source correspondence

- `main.tex` (`arXiv:2403.13410`): Section 4.2 (Theorem 4.3,
  `\label{th:lower-bounds-estimators}`) and Section 5.4.

## Formalization notes

- None.
-/

public section

namespace Papers.arxiv_2403_13410

open MeasureTheory Complex Filter ProbabilityTheory
open scoped Topology ENNReal FourierTransform

/-! ### 3. Frequency-Localized Smooth Bump and Local Hölder Perturbation -/

section SmoothPerturbation

private noncomputable def bumpEta (t : ℝ) : ℝ :=
  Real.smoothTransition (2 * (t - 1)) * Real.smoothTransition (2 * (2 - t))

private lemma contDiff_bumpEta : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) bumpEta :=
  ((Real.smoothTransition.contDiff (n := ⊤)).comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
    ((Real.smoothTransition.contDiff (n := ⊤)).comp
      (contDiff_const.mul (contDiff_const.sub contDiff_id)))

/-- Smooth compactly supported frequency bump $\varphi_0^*(p)$ equal to `1` on $[1.5, 1.5]$ (more
generally on $[3/2, \dots]$ symmetric), supported on $[-2, 2]$, and vanishing on $[-1, 1]$. -/
noncomputable def bumpPhi (p : ℝ) : ℝ := bumpEta |p|

/-- Definitional equality for `bumpPhi`. -/
lemma bumpPhi_def :
    bumpPhi = fun p : ℝ ↦
      Real.smoothTransition (2 * (|p| - 1)) * Real.smoothTransition (2 * (2 - |p|)) := by
  rfl

/-- Pointwise evaluation formula for `bumpPhi`. -/
@[simp] lemma bumpPhi_apply (p : ℝ) :
    bumpPhi p =
      Real.smoothTransition (2 * (|p| - 1)) * Real.smoothTransition (2 * (2 - |p|)) := by
  rfl

/-- Nonnegativity of `bumpPhi`. -/
lemma bumpPhi_nonneg (p : ℝ) : 0 ≤ bumpPhi p :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

/-- Upper bound `bumpPhi p ≤ 1`. -/
lemma bumpPhi_le_one (p : ℝ) : bumpPhi p ≤ 1 :=
  (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- Evenness of `bumpPhi`: `bumpPhi (-p) = bumpPhi p`. -/
lemma bumpPhi_neg (p : ℝ) : bumpPhi (-p) = bumpPhi p := by
  dsimp only [bumpPhi]; rw [abs_neg]

/-- Value of `bumpPhi` at `3 / 2`: `bumpPhi (3 / 2) = 1`. -/
lemma bumpPhi_three_halves : bumpPhi (3 / 2) = 1 := by
  have h1 : (1 : ℝ) ≤ 2 * (|(3 / 2 : ℝ)| - 1) := by norm_num
  have h2 : (1 : ℝ) ≤ 2 * (2 - |(3 / 2 : ℝ)|) := by norm_num
  dsimp only [bumpPhi, bumpEta]
  rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, mul_one]

/-- Vanishing of `bumpPhi p` for `|p| ≤ 1`. -/
lemma bumpPhi_eq_zero_of_abs_le_one {p : ℝ} (hp : |p| ≤ 1) : bumpPhi p = 0 := by
  have h1 : 2 * (|p| - 1) ≤ 0 := by linarith
  dsimp only [bumpPhi, bumpEta]
  rw [Real.smoothTransition.zero_of_nonpos h1, zero_mul]

/-- Vanishing of `bumpPhi p` for `2 ≤ |p|`. -/
lemma bumpPhi_eq_zero_of_two_le_abs {p : ℝ} (hp : 2 ≤ |p|) : bumpPhi p = 0 := by
  have h2 : 2 * (2 - |p|) ≤ 0 := by linarith
  dsimp only [bumpPhi, bumpEta]
  rw [Real.smoothTransition.zero_of_nonpos h2, mul_zero]

/-- Smoothness (`C^∞`) of `bumpPhi` on `ℝ`. -/
lemma contDiff_bumpPhi : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) bumpPhi := by
  rw [contDiff_iff_contDiffAt]; intro p
  rcases lt_trichotomy p 0 with hp | rfl | hp
  · exact (contDiff_bumpEta.comp contDiff_neg).contDiffAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hp) fun q (hq : q < 0) ↦ by
        simp only [bumpPhi, abs_of_neg hq, Function.comp_apply])
  · exact contDiffAt_const.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds (by norm_num) (by norm_num)) fun q hq ↦
        bumpPhi_eq_zero_of_abs_le_one (abs_le.mpr ⟨hq.1.le, hq.2.le⟩))
  · exact contDiff_bumpEta.contDiffAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hp) fun q (hq : 0 < q) ↦ by
        dsimp only [bumpPhi]; rw [abs_of_pos hq])

/-- Vanishing of `deriv bumpPhi p` for `|p| < 1`. -/
lemma deriv_bumpPhi_eq_zero_of_abs_lt_one {p : ℝ} (hp : |p| < 1) :
    deriv bumpPhi p = 0 := by
  have h_ev : bumpPhi =ᶠ[𝓝 p] fun _ ↦ 0 :=
    Filter.eventually_of_mem ((isOpen_lt continuous_abs continuous_const).mem_nhds hp)
      fun q hq ↦ bumpPhi_eq_zero_of_abs_le_one hq.le
  rw [h_ev.deriv_eq, deriv_const]

/-- Vanishing of `deriv bumpPhi p` for `2 < |p|`. -/
lemma deriv_bumpPhi_eq_zero_of_two_lt_abs {p : ℝ} (hp : 2 < |p|) :
    deriv bumpPhi p = 0 := by
  have h_ev : bumpPhi =ᶠ[𝓝 p] fun _ ↦ 0 :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_abs).mem_nhds hp)
      fun q hq ↦ bumpPhi_eq_zero_of_two_le_abs hq.le
  rw [h_ev.deriv_eq, deriv_const]

/-- Real inverse Fourier transform $\varphi_0(v) = \frac{1}{2\pi} \int_{\mathbb{R}} e^{-ipv}
\varphi_0^*(p)\,dp$ of `bumpPhi`. -/
noncomputable def phiZero (v : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    (∫ p : ℝ, Complex.exp (-I * (p : ℂ) * (v : ℂ)) * (bumpPhi p : ℂ)).re

/-- Definitional equality for `phiZero`. -/
lemma phiZero_def :
    phiZero = fun v : ℝ ↦
      (2 * Real.pi)⁻¹ *
        (∫ p : ℝ, Complex.exp (-I * (p : ℂ) * (v : ℂ)) * (bumpPhi p : ℂ)).re := by
  rfl

/-- Pointwise evaluation formula for `phiZero`. -/
@[simp] lemma phiZero_apply (v : ℝ) :
    phiZero v =
      (2 * Real.pi)⁻¹ *
        (∫ p : ℝ, Complex.exp (-I * (p : ℂ) * (v : ℂ)) * (bumpPhi p : ℂ)).re := by
  rfl

/-- Complex integral representation of `(phiZero v : ℂ)` without taking `.re`. -/
lemma phiZero_eq_complex (v : ℝ) :
    (phiZero v : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ p : ℝ, Complex.exp (-I * (p : ℂ) * (v : ℂ)) * (bumpPhi p : ℂ) := by
  let F : ℝ → ℂ := fun p ↦ Complex.exp (-I * (p : ℂ) * (v : ℂ)) * (bumpPhi p : ℂ)
  have hint_conj : (∫ p : ℝ, F p) = starRingEnd ℂ (∫ p : ℝ, F p) :=
    calc (∫ p : ℝ, F p) = ∫ p : ℝ, F (-p) := (integral_neg_eq_self F volume).symm
      _ = ∫ p : ℝ, starRingEnd ℂ (F p) := by
          congr 1 with p
          simp only [F, map_mul, Complex.conj_ofReal, bumpPhi_neg]
          congr 1; rw [← Complex.exp_conj]; congr 1; simp [mul_comm]
      _ = starRingEnd ℂ (∫ p : ℝ, F p) := integral_conj
  have him : (∫ p : ℝ, F p).im = 0 := by
    have h := congrArg Complex.im hint_conj; simp only [Complex.conj_im] at h; linarith
  change (((2 * Real.pi)⁻¹ * (∫ p : ℝ, F p).re : ℝ) : ℂ) = (2 * Real.pi : ℂ)⁻¹ * ∫ p : ℝ, F p
  rw [Complex.ofReal_mul, show (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = (2 * Real.pi : ℂ)⁻¹ by push_cast; rfl]
  exact congrArg _ (Complex.ext rfl him.symm)

private lemma not_mem_Icc_three_two_le_abs {p : ℝ} (hp : p ∉ Set.Icc (-3 : ℝ) 3) : 2 ≤ |p| := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hp
  rcases hp with h | h
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

/-- Strict positivity of `phiZero` at the origin: `0 < phiZero 0`. -/
lemma phiZero_pos_at_zero : 0 < phiZero 0 := by
  have h_eq : (fun p : ℝ ↦ Complex.exp (-I * (p : ℂ) * ((0 : ℝ) : ℂ)) * (bumpPhi p : ℂ)) =
      fun p : ℝ ↦ (bumpPhi p : ℂ) := by ext p; simp
  rw [phiZero_apply, h_eq, integral_complex_ofReal, Complex.ofReal_re]
  have h_supp : bumpPhi = Set.indicator (Set.Icc (-3 : ℝ) 3) bumpPhi := by
    ext p; by_cases hp : p ∈ Set.Icc (-3 : ℝ) 3
    · simp [hp]
    · rw [Set.indicator_of_notMem hp,
        bumpPhi_eq_zero_of_two_le_abs (not_mem_Icc_three_two_le_abs hp)]
  have h_int : Integrable bumpPhi volume := by
    rw [h_supp]
    exact (contDiff_bumpPhi.continuous.continuousOn.integrableOn_compact
      isCompact_Icc).integrable_indicator measurableSet_Icc
  have h_open : IsOpen (Function.support bumpPhi) :=
    isOpen_compl_singleton.preimage contDiff_bumpPhi.continuous
  have h_meas_pos : 0 < volume (Function.support bumpPhi) :=
    h_open.measure_pos volume ⟨3 / 2, by rw [Function.mem_support, bumpPhi_three_halves]; norm_num⟩
  exact mul_pos (by positivity)
    ((integral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall bumpPhi_nonneg) h_int).mpr
      h_meas_pos)

private lemma integrable_bump_mul (g : ℝ → ℂ) (hg : Continuous g) :
    Integrable (fun p : ℝ ↦ g p * (bumpPhi p : ℂ)) volume := by
  have h_supp : (fun p : ℝ ↦ g p * (bumpPhi p : ℂ)) =
      Set.indicator (Set.Icc (-3 : ℝ) 3) (fun p ↦ g p * (bumpPhi p : ℂ)) := by
    ext p; by_cases hp : p ∈ Set.Icc (-3 : ℝ) 3
    · simp [hp]
    · rw [Set.indicator_of_notMem hp,
        bumpPhi_eq_zero_of_two_le_abs (not_mem_Icc_three_two_le_abs hp),
        Complex.ofReal_zero, mul_zero]
  rw [h_supp]
  exact ((hg.mul (Complex.continuous_ofReal.comp
    contDiff_bumpPhi.continuous)).continuousOn.integrableOn_compact
    isCompact_Icc).integrable_indicator measurableSet_Icc

/-- Quadratic decay bound `(1 + v ^ 2) * |phiZero v| ≤ M_φ` on `ℝ`. -/
lemma phiZero_decay_sq :
    ∃ M_φ : ℝ, 0 < M_φ ∧ ∀ v : ℝ, (1 + v ^ 2) * |phiZero v| ≤ M_φ := by
  have hcd2 : ContDiff ℝ (2 : ℕ) bumpPhi := contDiff_bumpPhi.of_le (by simp)
  have hcont1 : Continuous (deriv bumpPhi) := contDiff_bumpPhi.continuous_deriv (by simp)
  have hcont2 : Continuous (deriv (deriv bumpPhi)) :=
    (hcd2.continuous_iteratedDeriv (m := 2) (by norm_num)).congr fun p ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont2.continuousOn (s := Set.Icc (-3 : ℝ) 3))
  let M₂ : ℝ := max B₂ 0
  let M_φ : ℝ := (2 * Real.pi)⁻¹ * (6 + 6 * M₂) + 1
  refine ⟨M_φ, by positivity, fun v ↦ ?_⟩
  let E_v : ℝ → ℂ := fun p ↦ Complex.exp (-I * (p : ℂ) * (v : ℂ))
  have hEv_cont : Continuous E_v := by fun_prop
  have hEv_deriv : ∀ p : ℝ, HasDerivAt E_v ((-I * (v : ℂ)) * E_v p) p := fun p ↦
    (((Complex.ofRealCLM.hasDerivAt (x := p)).const_mul (-I)).mul_const
      (v : ℂ)).cexp.congr_deriv (by simp [E_v]; ring)
  have h_supp_eq : ∀ h : ℝ → ℂ, (∀ p : ℝ, 2 < |p| → h p = 0) →
      (∫ p : ℝ, E_v p * h p) = ∫ p in (-3 : ℝ)..3, E_v p * h p := fun h hh ↦ by
    have hind : (fun p : ℝ ↦ E_v p * h p) =
        Set.indicator (Set.Ioc (-3 : ℝ) 3) (fun p ↦ E_v p * h p) := by
      ext p; by_cases hp : p ∈ Set.Ioc (-3 : ℝ) 3
      · simp [hp]
      · simp only [Set.indicator_of_notMem hp]
        rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hp
        have hp2 : 2 < |p| := by
          rcases hp with h1 | h1
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        simp [hh p hp2]
    conv_lhs => rw [hind]
    rw [integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le (by norm_num)]
  have h0_eq := h_supp_eq (fun p ↦ (bumpPhi p : ℂ)) fun p hp ↦ by
    rw [bumpPhi_eq_zero_of_two_le_abs hp.le, Complex.ofReal_zero]
  have h0_norm : ‖∫ p : ℝ, E_v p * (bumpPhi p : ℂ)‖ ≤ 6 := by
    rw [h0_eq]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ)) fun p _ ↦ ?_).trans
      (by norm_num)
    rw [norm_mul, Complex.norm_exp, show (-I * (p : ℂ) * (v : ℂ)).re = 0 by simp, Real.exp_zero,
      one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (bumpPhi_nonneg p)]
    exact bumpPhi_le_one p
  have hd1 : ∀ p : ℝ, HasDerivAt (fun q : ℝ ↦ (bumpPhi q : ℂ)) ((deriv bumpPhi p : ℝ) : ℂ) p :=
    fun p ↦ (contDiff_bumpPhi.differentiable (by simp) p).hasDerivAt.ofReal_comp
  have hd2 : ∀ p : ℝ, HasDerivAt (fun q : ℝ ↦ ((deriv bumpPhi q : ℝ) : ℂ))
      ((deriv (deriv bumpPhi) p : ℝ) : ℂ) p := fun p ↦
    ((contDiff_infty_iff_deriv.mp contDiff_bumpPhi).2.differentiable
      (by simp) p).hasDerivAt.ofReal_comp
  have h_ibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun p _ ↦ hEv_deriv p) (fun p _ ↦ hd1 p)
    ((continuous_const.mul hEv_cont).intervalIntegrable (-3) 3)
    ((Complex.continuous_ofReal.comp hcont1).intervalIntegrable (-3) 3)
  have h_ibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun p _ ↦ hEv_deriv p) (fun p _ ↦ hd2 p)
    ((continuous_const.mul hEv_cont).intervalIntegrable (-3) 3)
    ((Complex.continuous_ofReal.comp hcont2).intervalIntegrable (-3) 3)
  simp only [bumpPhi_eq_zero_of_two_le_abs (p := 3) (by norm_num),
    bumpPhi_eq_zero_of_two_le_abs (p := -3) (by norm_num),
    deriv_bumpPhi_eq_zero_of_two_lt_abs (p := 3) (by norm_num),
    deriv_bumpPhi_eq_zero_of_two_lt_abs (p := -3) (by norm_num),
    Complex.ofReal_zero, mul_zero, sub_self, zero_sub] at h_ibp1 h_ibp2
  have hL : ∀ h : ℝ → ℂ, ∫ p in (-3 : ℝ)..3, ((-I * (v : ℂ)) * E_v p) * h p =
      (-I * (v : ℂ)) * ∫ p in (-3 : ℝ)..3, E_v p * h p := fun h ↦ by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun p _ ↦ by ring
  rw [hL] at h_ibp1 h_ibp2
  have h_mul_eq : (-I * (v : ℂ)) ^ 2 * ∫ p in (-3 : ℝ)..3, E_v p * (bumpPhi p : ℂ) =
      ∫ p in (-3 : ℝ)..3, E_v p * ((deriv (deriv bumpPhi) p : ℝ) : ℂ) := by
    calc (-I * (v : ℂ)) ^ 2 * ∫ p in (-3 : ℝ)..3, E_v p * (bumpPhi p : ℂ)
        = (-I * (v : ℂ)) *
            ((-I * (v : ℂ)) * ∫ p in (-3 : ℝ)..3, E_v p * (bumpPhi p : ℂ)) := by ring
      _ = -((-I * (v : ℂ)) * ∫ p in (-3 : ℝ)..3, E_v p * ((deriv bumpPhi p : ℝ) : ℂ)) := by
          rw [h_ibp1]; ring
      _ = ∫ p in (-3 : ℝ)..3, E_v p * ((deriv (deriv bumpPhi) p : ℝ) : ℂ) := by
          rw [h_ibp2]
  have h2_norm : v ^ 2 * ‖∫ p : ℝ, E_v p * (bumpPhi p : ℂ)‖ ≤ 6 * M₂ := by
    rw [h0_eq, show v ^ 2 * ‖∫ p in (-3 : ℝ)..3, E_v p * (bumpPhi p : ℂ)‖ =
        ‖(-I * (v : ℂ)) ^ 2 * ∫ p in (-3 : ℝ)..3, E_v p * (bumpPhi p : ℂ)‖ from by
          rw [norm_mul, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs, sq_abs], h_mul_eq]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M₂) fun p hp ↦ ?_).trans
      (by norm_num [M₂]; ring_nf; rfl)
    rw [Set.uIoc_of_le (by norm_num : (-3 : ℝ) ≤ 3)] at hp
    rw [norm_mul, Complex.norm_exp, show (-I * (p : ℂ) * (v : ℂ)).re = 0 by simp, Real.exp_zero,
      one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (hB₂ p ⟨hp.1.le, hp.2⟩).trans (le_max_left _ _)
  have hphi_norm : |phiZero v| = (2 * Real.pi)⁻¹ * ‖∫ p : ℝ, E_v p * (bumpPhi p : ℂ)‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, phiZero_eq_complex, norm_mul, norm_inv,
      show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi from by
        rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity)]]
  rw [hphi_norm]
  calc (1 + v ^ 2) * ((2 * Real.pi)⁻¹ * ‖∫ p : ℝ, E_v p * (bumpPhi p : ℂ)‖)
      = (2 * Real.pi)⁻¹ * (‖∫ p : ℝ, E_v p * (bumpPhi p : ℂ)‖ +
          v ^ 2 * ‖∫ p : ℝ, E_v p * (bumpPhi p : ℂ)‖) := by ring
    _ ≤ (2 * Real.pi)⁻¹ * (6 + 6 * M₂) := by gcongr
    _ ≤ M_φ := by dsimp only [M_φ]; linarith

private noncomputable def phiC (k : ℕ) (v : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ∫ p : ℝ, (-I * (p : ℂ)) ^ k * Complex.exp (-I * (p : ℂ) * (v : ℂ)) * (bumpPhi p : ℂ)

private lemma hasDerivAt_phiC (k : ℕ) (v : ℝ) : HasDerivAt (phiC k) (phiC (k + 1) v) v := by
  let F : ℝ → ℝ → ℂ := fun w p ↦
    (-I * (p : ℂ)) ^ k * Complex.exp (-I * (p : ℂ) * (w : ℂ)) * (bumpPhi p : ℂ)
  let F' : ℝ → ℝ → ℂ := fun w p ↦
    (-I * (p : ℂ)) ^ (k + 1) * Complex.exp (-I * (p : ℂ) * (w : ℂ)) * (bumpPhi p : ℂ)
  let bnd : ℝ → ℝ := Set.indicator (Set.Icc (-3 : ℝ) 3) (fun _ ↦ (3 : ℝ) ^ (k + 1))
  have hF_int : ∀ w : ℝ, Integrable (F w) volume := fun w ↦ by
    simpa [F] using integrable_bump_mul
      (fun p : ℝ ↦ (-I * (p : ℂ)) ^ k * Complex.exp (-I * (p : ℂ) * (w : ℂ))) (by fun_prop)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (bound := bnd)
    Filter.univ_mem (Filter.Eventually.of_forall fun w ↦ (hF_int w).aestronglyMeasurable) (hF_int v)
    ((integrable_bump_mul
      (fun p : ℝ ↦ (-I * (p : ℂ)) ^ (k + 1) * Complex.exp (-I * (p : ℂ) * (v : ℂ)))
      (by fun_prop)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun p w _ ↦ ?_)
    ((integrableOn_const (hs := by simp)).integrable_indicator measurableSet_Icc)
    (Filter.Eventually.of_forall fun p w _ ↦ ?_)).2.const_mul _
  · by_cases hp : p ∈ Set.Icc (-3 : ℝ) 3
    · simp only [F', bnd, Set.indicator_of_mem hp]
      rw [norm_mul, norm_mul, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
        show (-I * (p : ℂ) * (w : ℂ)).re = 0 by simp, Real.exp_zero, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (bumpPhi_nonneg p)]
      exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg p) (abs_le.mpr hp) _) (bumpPhi_le_one p)
        (bumpPhi_nonneg p) (by positivity)).trans_eq (mul_one _)
    · simp only [F', bnd, Set.indicator_of_notMem hp,
        bumpPhi_eq_zero_of_two_le_abs (not_mem_Icc_three_two_le_abs hp),
        Complex.ofReal_zero, mul_zero, norm_zero, le_rfl]
  · have hlin : HasDerivAt (fun q : ℝ ↦ -I * (p : ℂ) * (q : ℂ)) (-I * (p : ℂ)) w := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := w)).const_mul (-I * (p : ℂ))
    exact ((hlin.cexp.const_mul ((-I * (p : ℂ)) ^ k)).mul_const (bumpPhi p : ℂ)).congr_deriv
      (by dsimp only [F']; rw [pow_succ']; ring)

lemma contDiff_phiZero_and_bound :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) phiZero ∧
      ∀ k : ℕ, ∀ v : ℝ, |iteratedDeriv k phiZero v| ≤ 6 * (2 * Real.pi)⁻¹ * 3 ^ k := by
  have h_it : ∀ k : ℕ, ∀ v : ℝ,
      iteratedDeriv k phiZero v = (phiC k v).re ∧
        DifferentiableAt ℝ (iteratedDeriv k phiZero) v := by
    intro k; induction k with
    | zero =>
      intro v
      have h0 : phiZero = fun w : ℝ ↦ (phiC 0 w).re := by
        ext w; dsimp only [phiC]; simp only [pow_zero, one_mul]
        rw [← phiZero_eq_complex w, Complex.ofReal_re]
      exact ⟨by simp [h0], by
        rw [h0]
        exact (Complex.reCLM.hasFDerivAt.comp v
          (hasDerivAt_phiC 0 v).hasFDerivAt).differentiableAt⟩
    | succ k ih =>
      intro v
      have h_eq : iteratedDeriv k phiZero = fun w ↦ (phiC k w).re := funext fun w ↦ (ih w).1
      have h_eq_succ : iteratedDeriv (k + 1) phiZero = fun w ↦ (phiC (k + 1) w).re := by
        ext w; rw [iteratedDeriv_succ, h_eq]
        exact (((Complex.reCLM.hasFDerivAt.comp w
          (hasDerivAt_phiC k w).hasFDerivAt).hasDerivAt).congr_deriv (by simp)).deriv
      exact ⟨congrFun h_eq_succ v, by
        rw [h_eq_succ]
        exact (Complex.reCLM.hasFDerivAt.comp v
          (hasDerivAt_phiC (k + 1) v).hasFDerivAt).differentiableAt⟩
  refine ⟨contDiff_of_differentiable_iteratedDeriv fun m _ v ↦ (h_it m v).2, fun k v ↦ ?_⟩
  rw [(h_it k v).1]
  refine (Complex.abs_re_le_norm _).trans ?_
  dsimp only [phiC]
  rw [norm_mul, norm_inv, show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi from by
    norm_cast; exact abs_of_pos (by positivity)]
  have hind : (fun p : ℝ ↦ (-I * (p : ℂ)) ^ k * Complex.exp (-I * (p : ℂ) * (v : ℂ)) *
        (bumpPhi p : ℂ)) =
      Set.indicator (Set.Ioc (-3 : ℝ) 3) (fun p : ℝ ↦
        (-I * (p : ℂ)) ^ k * Complex.exp (-I * (p : ℂ) * (v : ℂ)) * (bumpPhi p : ℂ)) := by
    ext p; by_cases hp : p ∈ Set.Ioc (-3 : ℝ) 3
    · simp [hp]
    · simp only [Set.indicator_of_notMem hp]
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hp
      have hp2 : 2 ≤ |p| := by
        rcases hp with h | h
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      simp only [bumpPhi_eq_zero_of_two_le_abs hp2, Complex.ofReal_zero, mul_zero]
  have h_int_norm : ‖∫ p : ℝ, (-I * (p : ℂ)) ^ k * Complex.exp (-I * (p : ℂ) * (v : ℂ)) *
      (bumpPhi p : ℂ)‖ ≤ 6 * 3 ^ k := by
    rw [hind, integral_indicator measurableSet_Ioc]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (setIntegral_mono_on (integrable_bump_mul _ (by fun_prop)).norm.integrableOn
      (integrableOn_const (hs := by simp) :
        IntegrableOn (fun _ : ℝ ↦ (3 : ℝ) ^ k) (Set.Ioc (-3) 3) volume)
      measurableSet_Ioc fun p hp ↦ ?_).trans_eq ?_
    · rw [norm_mul, norm_mul, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
        show (-I * (p : ℂ) * (v : ℂ)).re = 0 by simp, Real.exp_zero, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (bumpPhi_nonneg p)]
      exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg p) (abs_le.mpr ⟨hp.1.le, hp.2⟩) k)
        (bumpPhi_le_one p) (bumpPhi_nonneg p) (by positivity)).trans_eq (mul_one _)
    · rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num), smul_eq_mul]; ring
  calc (2 * Real.pi)⁻¹ * ‖∫ p : ℝ, (-I * (p : ℂ)) ^ k * Complex.exp (-I * (p : ℂ) * (v : ℂ)) *
        (bumpPhi p : ℂ)‖
      ≤ (2 * Real.pi)⁻¹ * (6 * 3 ^ k) := mul_le_mul_of_nonneg_left h_int_norm (by positivity)
    _ = 6 * (2 * Real.pi)⁻¹ * 3 ^ k := by ring

/-- Integrability of `phiZero` on `ℝ`. -/
lemma phiZero_integrable : Integrable phiZero volume := by
  obtain ⟨M_φ, _, hM_φ⟩ := phiZero_decay_sq
  refine (integrable_inv_one_add_sq.const_mul M_φ).mono'
    contDiff_phiZero_and_bound.1.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (le_div_iff₀' (by positivity : (0 : ℝ) < 1 + v ^ 2)).mpr (hM_φ v)

/-- Fourier inversion recovery of `bumpPhi`:
$\int_{\mathbb{R}} e^{iqv} \varphi_0(v)\,dv = \varphi_0^*(q)$. -/
lemma fourier_phiZero_eq_bumpPhi (q : ℝ) :
    ∫ v : ℝ, Complex.exp (I * (q : ℂ) * (v : ℂ)) * (phiZero v : ℂ) = (bumpPhi q : ℂ) := by
  have hphi_int : Integrable (fun v : ℝ ↦ (phiZero v : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp phiZero_integrable
  let G : ℝ → ℂ := fun ξ ↦ (bumpPhi (-2 * Real.pi * ξ) : ℂ)
  have hG_cont : Continuous G := Complex.continuous_ofReal.comp
    (contDiff_bumpPhi.continuous.comp (continuous_const.mul continuous_id))
  have hG_int : Integrable G volume := by
    simpa [G] using (integrable_bump_mul (fun _ : ℝ ↦ (1 : ℂ)) continuous_const).comp_mul_left'
      (by positivity : (-2 * Real.pi : ℝ) ≠ 0)
  have hFinv_eq : 𝓕⁻ G = fun v : ℝ ↦ (phiZero v : ℂ) := by
    ext v; rw [Real.fourierInv_eq_fourier_neg, phiZero_eq_complex,
      inv_two_pi_mul_integral_exp_neg_eq_fourier (fun p ↦ (bumpPhi p : ℂ)) v]
  have hFG_int : Integrable (𝓕 G) volume := by
    rw [show 𝓕 G = fun u : ℝ ↦ (phiZero (-u) : ℂ) from funext fun u ↦ by
      have := congrFun hFinv_eq (-u); rwa [Real.fourierInv_eq_fourier_neg, neg_neg] at this]
    exact hphi_int.comp_neg
  have h_inv := congrFun (hG_cont.fourier_fourierInv_eq hG_int hFG_int) (-q / (2 * Real.pi))
  rw [hFinv_eq, Real.fourier_eq'] at h_inv
  calc ∫ v : ℝ, Complex.exp (I * (q : ℂ) * (v : ℂ)) * (phiZero v : ℂ)
      = ∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * inner ℝ v (-q / (2 * Real.pi))) * I) •
          (phiZero v : ℂ) := integral_congr_ae (.of_forall fun v ↦ by
          dsimp only
          rw [smul_eq_mul, RCLike.inner_apply, conj_trivial]
          congr 2; push_cast; field_simp [Real.pi_ne_zero])
    _ = G (-q / (2 * Real.pi)) := h_inv
    _ = (bumpPhi q : ℂ) := by
        dsimp only [G]; rw [show -2 * Real.pi * (-q / (2 * Real.pi)) = q by
          field_simp [Real.pi_ne_zero]]

/-- Vanishing integral of `phiZero`: $\int_{\mathbb{R}} \varphi_0(v)\,dv = 0$. -/
lemma integral_phiZero_eq_zero : (∫ v : ℝ, phiZero v) = 0 := by
  have h := fourier_phiZero_eq_bumpPhi 0
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul,
    bumpPhi_eq_zero_of_abs_le_one (p := 0) (by norm_num)] at h
  rw [integral_complex_ofReal] at h
  exact Complex.ofReal_injective h


end SmoothPerturbation

end Papers.arxiv_2403_13410
