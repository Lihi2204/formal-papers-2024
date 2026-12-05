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

public import Papers.arxiv_2403_13410.ConvolutionAndMixing
public import Papers.arxiv_2403_13410.MinimaxBumpKernel
public import Papers.arxiv_2403_13410.MinimaxLower

import PaperLib.Analysis.MellinTransform.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Oscillatory Log-Frequency Perturbation in the Local Hölder Ball

This module defines the scaled log-frequency perturbation $\psi(u)$ and proves that it integrates
to zero on $(0, \infty)$ while preserving membership in the local Hölder class
$\mathcal{F}_{x,r}(A, s)$ for sufficiently small amplitude $c_{\mathrm{amp}}$.

## Main declarations

- `Papers.«arxiv-2403.13410».perturbation`: scaled oscillatory perturbation $\psi(u)$.
- `Papers.«arxiv-2403.13410».integrableOn_perturbation_and_integral_zero`: integrability and
  zero-mass property $\int_0^\infty \psi(u)\,du = 0$.
- `Papers.«arxiv-2403.13410».exists_perturbation_amp_bound`: local Hölder regularity and pointwise
  domination for $f_0 + \psi$.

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

section SmoothPerturbation

/-- Oscillatory log-frequency perturbation
$\psi(u) = c_{\mathrm{amp}} \omega^{-s} u^{-1} \varphi_0(\omega \ln(u/x))$ on $(0, \infty)$
(zero for $u \le 0$). -/
noncomputable def perturbation (x ω c_amp s u : ℝ) : ℝ :=
  if 0 < u then c_amp * ω ^ (-s) * u⁻¹ * phiZero (ω * Real.log (u / x)) else 0

/-- Definitional equality for `perturbation`. -/
lemma perturbation_def (x ω c_amp s : ℝ) :
    perturbation x ω c_amp s = fun u : ℝ ↦
      if 0 < u then c_amp * ω ^ (-s) * u⁻¹ * phiZero (ω * Real.log (u / x)) else 0 := by rfl

/-- Pointwise evaluation formula for `perturbation`. -/
@[simp] lemma perturbation_apply (x ω c_amp s u : ℝ) :
    perturbation x ω c_amp s u =
      if 0 < u then c_amp * ω ^ (-s) * u⁻¹ * phiZero (ω * Real.log (u / x)) else 0 := by rfl

/-- Measurability of `perturbation x ω c_amp s`. -/
lemma measurable_perturbation (x ω c_amp s : ℝ) :
    Measurable (perturbation x ω c_amp s) :=
  Measurable.ite measurableSet_Ioi
    ((measurable_const.mul measurable_inv).mul
      (contDiff_phiZero_and_bound.1.continuous.measurable.comp
        (measurable_const.mul (Real.measurable_log.comp (measurable_id.div_const x)))))
    measurable_const

/-- Integrability and zero integral of `perturbation x ω c_amp s` on `(0, ∞)`. -/
lemma integrableOn_perturbation_and_integral_zero {x ω c_amp s : ℝ}
    (hx : 0 < x) (hω : 0 < ω) :
    IntegrableOn (perturbation x ω c_amp s) (Set.Ioi 0) volume ∧
      (∫ u in Set.Ioi (0 : ℝ), perturbation x ω c_amp s u) = 0 := by
  let h : ℝ → ℝ := fun u ↦ c_amp * ω ^ (-s) * phiZero (ω * Real.log (u / x))
  have hcongr : Set.EqOn (perturbation x ω c_amp s) (fun u ↦ u⁻¹ • h u) (Set.Ioi 0) :=
    fun u (hu : 0 < u) ↦ by simp only [perturbation, hu, ↓reduceIte, h, smul_eq_mul]; ring
  have hexp : (fun t : ℝ ↦ h (Real.exp (-t))) =
      fun t : ℝ ↦ (c_amp * ω ^ (-s)) * phiZero ((-ω) * t + (-ω * Real.log x)) := by
    ext t; dsimp only [h]; rw [Real.log_div (Real.exp_pos (-t)).ne' hx.ne', Real.log_exp]; ring_nf
  have h_int : Integrable (fun t : ℝ ↦ h (Real.exp (-t))) volume := by
    rw [hexp]; exact ((phiZero_integrable.comp_add_right (-ω * Real.log x)).comp_mul_left'
      (neg_ne_zero.mpr hω.ne')).const_mul _
  refine ⟨((integrableOn_Ioi_inv_smul_iff_integrable_exp_neg h).mpr h_int).congr_fun
    hcongr.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_Ioi_inv_smul_eq_integral_exp_neg h,
    hexp, integral_const_mul, Measure.integral_comp_mul_left
      (fun t ↦ phiZero (t + (-ω * Real.log x))) (-ω),
    integral_add_right_eq_self phiZero (-ω * Real.log x), integral_phiZero_eq_zero,
    smul_zero, mul_zero]

private noncomputable def logScaled (m : ℕ) (h : ℝ → ℝ) (ω x u : ℝ) : ℝ :=
  u⁻¹ ^ (m + 1) * h (ω * Real.log (u / x))

private lemma contDiffOn_logScaled {m : ℕ} {h : ℝ → ℝ}
    (hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (ω : ℝ) {x : ℝ} (hx : 0 < x) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (logScaled m h ω x) (Set.Ioi 0) := by
  intro u (hu : 0 < u)
  have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun v : ℝ ↦ v⁻¹) u :=
    contDiffAt_id.inv hu.ne'
  have h2 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun v : ℝ ↦ Real.log (v / x)) u :=
    (Real.contDiffAt_log.mpr (div_pos hu hx).ne').comp u (contDiffAt_id.div_const x)
  exact ((h1.pow (m + 1)).mul (hh.contDiffAt.comp u (contDiffAt_const.mul h2))).contDiffWithinAt

private lemma hasDerivAt_logScaled {m : ℕ} {h : ℝ → ℝ} (hh : Differentiable ℝ h)
    {ω x u : ℝ} (hx : 0 < x) (hu : 0 < u) :
    HasDerivAt (logScaled m h ω x)
      (-((m + 1 : ℕ) : ℝ) * logScaled (m + 1) h ω x u +
        ω * logScaled (m + 1) (deriv h) ω x u) u := by
  have hu_pow :
      HasDerivAt (fun v : ℝ ↦ v⁻¹ ^ (m + 1)) (-((m + 1 : ℕ) : ℝ) * u⁻¹ ^ (m + 2)) u := by
    refine ((hasDerivAt_inv hu.ne').pow (m + 1)).congr_deriv ?_
    simp only [Nat.cast_add, Nat.cast_one, add_tsub_cancel_right]
    rw [← inv_pow, show m + 2 = m + 1 + 1 by ring, pow_succ, pow_succ]; ring
  have h1 : HasDerivAt (fun v : ℝ ↦ v / x) (1 / x) u := (hasDerivAt_id u).div_const x
  have hlg : HasDerivAt (fun v : ℝ ↦ Real.log (v / x)) u⁻¹ u := by
    refine ((Real.hasDerivAt_log (div_pos hu hx).ne').comp u h1).congr_deriv ?_
    field_simp [hu.ne', hx.ne']
  have hlog : HasDerivAt (fun v : ℝ ↦ h (ω * Real.log (v / x)))
      (ω * u⁻¹ * deriv h (ω * Real.log (u / x))) u := by
    refine ((hh (ω * Real.log (u / x))).hasDerivAt.comp u (hlg.const_mul ω)).congr_deriv ?_
    ring
  refine (hu_pow.mul hlog).congr_deriv ?_
  dsimp only [logScaled]; rw [show m + 1 + 1 = m + 2 by ring, pow_succ]; ring

private lemma iteratedDeriv_logScaled_le {x r ω : ℝ} (hx : 0 < x) (hr : 1 < r) (hω : 1 ≤ ω) :
    ∀ (k m : ℕ) (h : ℝ → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h → ∀ H : ℝ, 0 ≤ H →
      (∀ j ≤ k, ∀ v : ℝ, |iteratedDeriv j h v| ≤ H) →
      ∀ u ∈ Set.Icc (r⁻¹ * x) (r * x),
        |iteratedDeriv k (logScaled m h ω x) u| ≤
          ((m + k + 1 : ℕ) : ℝ) ^ k * (r / x) ^ (m + k + 1) * ω ^ k * H := by
  intro k; induction k with
  | zero =>
    intro m h _ H _ hH u hu
    have hr_pos : 0 < r := zero_lt_one.trans hr
    have hu_pos : 0 < u := lt_of_lt_of_le (mul_pos (inv_pos.mpr hr_pos) hx) hu.1
    have hinv_le : u⁻¹ ≤ r / x :=
      (inv_anti₀ (mul_pos (inv_pos.mpr hr_pos) hx) hu.1).trans_eq
        (by field_simp [hr_pos.ne', hx.ne'])
    simp only [iteratedDeriv_zero, logScaled, pow_zero, mul_one, one_mul, Nat.add_zero]
    rw [abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hu_pos)]
    exact mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr hu_pos.le) hinv_le (m + 1))
      (by simpa only [iteratedDeriv_zero] using hH 0 le_rfl _) (abs_nonneg _) (by positivity)
  | succ k ih =>
    intro m h hh H hH0 hH u hu
    have hu_oi : u ∈ Set.Ioi 0 :=
      lt_of_lt_of_le (mul_pos (inv_pos.mpr (zero_lt_one.trans hr)) hx) hu.1
    have h_ev : deriv (logScaled m h ω x) =ᶠ[𝓝 u] fun v ↦
        -((m + 1 : ℕ) : ℝ) * logScaled (m + 1) h ω x v + ω * logScaled (m + 1) (deriv h) ω x v :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hu_oi) fun v hv ↦
        (hasDerivAt_logScaled (hh.differentiable (by simp)) hx hv).deriv
    have h_cd_dh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv h) :=
      (contDiff_infty_iff_deriv.mp hh).2
    have h1_cd : ContDiffAt ℝ k (fun v ↦ -((m + 1 : ℕ) : ℝ) * logScaled (m + 1) h ω x v) u :=
      (contDiffAt_const.mul ((contDiffOn_logScaled hh ω hx).contDiffAt
        (isOpen_Ioi.mem_nhds hu_oi))).of_le (by simp)
    have h2_cd : ContDiffAt ℝ k (fun v ↦ ω * logScaled (m + 1) (deriv h) ω x v) u :=
      (contDiffAt_const.mul ((contDiffOn_logScaled h_cd_dh ω hx).contDiffAt
        (isOpen_Ioi.mem_nhds hu_oi))).of_le (by simp)
    rw [iteratedDeriv_succ', h_ev.iteratedDeriv_eq,
      show (fun v ↦ -((m + 1 : ℕ) : ℝ) * logScaled (m + 1) h ω x v +
          ω * logScaled (m + 1) (deriv h) ω x v) =
        (fun v ↦ -((m + 1 : ℕ) : ℝ) * logScaled (m + 1) h ω x v) +
          (fun v ↦ ω * logScaled (m + 1) (deriv h) ω x v) from rfl,
      iteratedDeriv_add h1_cd h2_cd, iteratedDeriv_const_mul_field,
      iteratedDeriv_const_mul_field]
    have hb1 := ih (m + 1) h hh H hH0 (fun j hj v ↦ hH j (Nat.le_succ_of_le hj) v) u hu
    have hb2 := ih (m + 1) (deriv h) h_cd_dh H hH0
      (fun j hj v ↦ by rw [← iteratedDeriv_succ']; exact hH (j + 1) (Nat.succ_le_succ hj) v) u hu
    have h_coeff : ((m + 1 : ℕ) : ℝ) + ω ≤ ((m + (k + 1) + 1 : ℕ) : ℝ) * ω := by
      have : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * ω := le_mul_of_one_le_right (by positivity) hω
      have : ((m + 1 : ℕ) : ℝ) + 1 ≤ ((m + (k + 1) + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : m + 1 + 1 ≤ m + (k + 1) + 1)
      nlinarith
    calc |(-((m + 1 : ℕ) : ℝ)) * iteratedDeriv k (logScaled (m + 1) h ω x) u +
            ω * iteratedDeriv k (logScaled (m + 1) (deriv h) ω x) u|
        ≤ ((m + 1 : ℕ) : ℝ) * |iteratedDeriv k (logScaled (m + 1) h ω x) u| +
            ω * |iteratedDeriv k (logScaled (m + 1) (deriv h) ω x) u| := by
          refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_neg,
            abs_of_nonneg (by positivity), abs_of_pos (lt_of_lt_of_le zero_lt_one hω)]
      _ ≤ (((m + 1 : ℕ) : ℝ) + ω) *
            (((m + 1 + k + 1 : ℕ) : ℝ) ^ k * (r / x) ^ (m + 1 + k + 1) * ω ^ k * H) :=
          (add_le_add (mul_le_mul_of_nonneg_left hb1 (by positivity))
            (mul_le_mul_of_nonneg_left hb2 (by positivity))).trans_eq (by ring)
      _ ≤ (((m + (k + 1) + 1 : ℕ) : ℝ) * ω) *
            (((m + (k + 1) + 1 : ℕ) : ℝ) ^ k * (r / x) ^ (m + (k + 1) + 1) * ω ^ k * H) := by
          rw [show m + 1 + k + 1 = m + (k + 1) + 1 by omega]
          exact mul_le_mul_of_nonneg_right h_coeff (by positivity)
      _ = ((m + (k + 1) + 1 : ℕ) : ℝ) ^ (k + 1) * (r / x) ^ (m + (k + 1) + 1) *
            ω ^ (k + 1) * H := by
          rw [pow_succ' _ k, pow_succ' ω k]; ring

/-- Uniform amplitude threshold `(c_max, M_φ)` for `perturbation` preserving nonnegativity and
membership in `localHolderDensityClass x r A s`. -/
lemma exists_perturbation_amp_bound {x r A s lam₀ : ℝ}
    (hx : 0 < x) (hr : 1 < r) (hA : 0 < A) (hs : 0 < s) (hlam_pos : 0 < lam₀)
    (hf₀ : baseDensity x r lam₀ ∈ localHolderDensityClass x r (A / 2) s)
    (h_low : ∀ u > 0, lam₀ * cauchyLog x u ≤ baseDensity x r lam₀ u) :
    ∃ c_max M_φ : ℝ, 0 < c_max ∧ 0 < M_φ ∧
      (∀ v : ℝ, (1 + v ^ 2) * |phiZero v| ≤ M_φ) ∧
      ∀ ω c_amp : ℝ, 1 ≤ ω → 0 < c_amp → c_amp ≤ c_max →
        (∀ u : ℝ, |perturbation x ω c_amp s u| ≤ (1 / 2) * baseDensity x r lam₀ u) ∧
        (fun u ↦ baseDensity x r lam₀ u + perturbation x ω c_amp s u) ∈
          localHolderDensityClass x r A s := by
  obtain ⟨M_φ, hMφ_pos, hMφ⟩ := phiZero_decay_sq
  let l : ℕ := strictFloor s
  have hr_pos : 0 < r := zero_lt_one.trans hr
  obtain ⟨hl_lt, hs_le⟩ := strictFloor_bounds hs
  let H_l : ℝ := 6 * (2 * Real.pi)⁻¹ * 3 ^ (l + 1)
  let C_der : ℝ := ((l + 2 : ℕ) : ℝ) ^ (l + 1) * max 1 ((r / x) ^ (l + 2)) * H_l
  have hCder_pos : 0 < C_der := by positivity
  let c_max : ℝ := min (lam₀ / (2 * M_φ * Real.pi)) (A / (4 * C_der))
  refine ⟨c_max, M_φ, lt_min (by positivity) (by positivity), hMφ_pos, hMφ,
    fun ω c_amp hω hc_pos hc_le ↦ ?_⟩
  have h_om_pos : 0 < ω := lt_of_lt_of_le zero_lt_one hω
  have hc_kl : c_amp * M_φ * Real.pi ≤ lam₀ / 2 := by
    calc c_amp * M_φ * Real.pi = c_amp * (M_φ * Real.pi) := mul_assoc _ _ _
      _ ≤ (lam₀ / (2 * M_φ * Real.pi)) * (M_φ * Real.pi) :=
          mul_le_mul_of_nonneg_right (hc_le.trans (min_le_left _ _)) (by positivity)
      _ = lam₀ / 2 := by field_simp [hMφ_pos.ne', Real.pi_ne_zero]
  have hc_hol : 2 * c_amp * C_der ≤ A / 2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hc_le.trans (min_le_right _ _))
      (by norm_num)) hCder_pos.le).trans_eq (by field_simp [hCder_pos.ne']; norm_num)
  have h_half : ∀ u : ℝ,
      |perturbation x ω c_amp s u| ≤ (1 / 2) * baseDensity x r lam₀ u := fun u ↦ by
    by_cases hu : 0 < u
    · have hlog_le : 1 + (Real.log (u / x)) ^ 2 ≤ 1 + (ω * Real.log (u / x)) ^ 2 := by
        rw [mul_pow]
        linarith [le_mul_of_one_le_left (sq_nonneg (Real.log (u / x)))
          (one_le_pow₀ (n := 2) hω)]
      have hphi_le : |phiZero (ω * Real.log (u / x))| ≤ M_φ * (1 + (Real.log (u / x)) ^ 2)⁻¹ := by
        have h1 := (le_div_iff₀' (by positivity : 0 < 1 + (ω * Real.log (u / x)) ^ 2)).mpr
          (hMφ _)
        rw [div_eq_mul_inv] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hlog_le) hMφ_pos.le)
      have hcauchy_eq : u⁻¹ * (1 + (Real.log (u / x)) ^ 2)⁻¹ = Real.pi * cauchyLog x u := by
        simp only [cauchyLog_apply, hu, ↓reduceIte]; field_simp [Real.pi_ne_zero, hu.ne']
      simp only [perturbation, hu, ↓reduceIte, abs_mul, abs_of_pos hc_pos,
        abs_of_pos (Real.rpow_pos_of_pos h_om_pos (-s)), abs_of_pos (inv_pos.mpr hu)]
      calc c_amp * ω ^ (-s) * u⁻¹ * |phiZero (ω * Real.log (u / x))|
          ≤ c_amp * 1 * u⁻¹ * (M_φ * (1 + (Real.log (u / x)) ^ 2)⁻¹) := by
            have := Real.rpow_le_one_of_one_le_of_nonpos hω (neg_nonpos.mpr hs.le); gcongr
        _ = (c_amp * M_φ * Real.pi) * cauchyLog x u := by
            rw [mul_one, mul_assoc c_amp u⁻¹, ← mul_assoc u⁻¹, mul_comm u⁻¹ M_φ, mul_assoc M_φ,
              hcauchy_eq]; ring
        _ ≤ (1 / 2) * (lam₀ * cauchyLog x u) := by
            linarith [mul_le_mul_of_nonneg_right hc_kl (cauchyLog_nonneg x u)]
        _ ≤ (1 / 2) * baseDensity x r lam₀ u :=
            mul_le_mul_of_nonneg_left (h_low u hu) (by norm_num)
    · simp only [perturbation, hu, ↓reduceIte, abs_zero]
      exact mul_nonneg (by norm_num) ((mem_localHolderDensityClass_iff.mp hf₀).2.1 u)
  refine ⟨h_half, ?_⟩
  let f₀ := baseDensity x r lam₀; let ψ := perturbation x ω c_amp s
  have hf₀_p := mem_localHolderDensityClass_iff.mp hf₀
  obtain ⟨hψ_intOn, hψ_int0⟩ := integrableOn_perturbation_and_integral_zero
    (x := x) (c_amp := c_amp) (s := s) hx h_om_pos
  let S : Set ℝ := Set.Icc (r⁻¹ * x) (r * x)
  have hS_sub : S ⊆ Set.Ioi 0 := fun u hu ↦
    lt_of_lt_of_le (mul_pos (inv_pos.mpr hr_pos) hx) hu.1
  have hψ_eq_Ioi : Set.EqOn ψ (fun u ↦ (c_amp * ω ^ (-s)) * logScaled 0 phiZero ω x u)
      (Set.Ioi 0) := fun u (hu : 0 < u) ↦ by
    simp only [ψ, perturbation, hu, ↓reduceIte, logScaled, zero_add, pow_one]; ring
  have hψ_cd_Ioi : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ (Set.Ioi 0) :=
    (contDiffOn_const.mul (contDiffOn_logScaled contDiff_phiZero_and_bound.1 ω hx)).congr hψ_eq_Ioi
  have hψ_deriv_bnd : ∀ k ≤ l + 1, ∀ u ∈ S,
      |iteratedDeriv k ψ u| ≤ c_amp * C_der * ω ^ ((k : ℝ) - s) := fun k hk u hu ↦ by
    have h_ev : ψ =ᶠ[𝓝 u] fun v ↦ (c_amp * ω ^ (-s)) * logScaled 0 phiZero ω x v :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (hS_sub hu)) fun v hv ↦ hψ_eq_Ioi hv
    rw [h_ev.iteratedDeriv_eq, iteratedDeriv_const_mul_field, abs_mul,
      abs_of_pos (mul_pos hc_pos (Real.rpow_pos_of_pos h_om_pos (-s)))]
    have hls := iteratedDeriv_logScaled_le hx hr hω k 0 phiZero contDiff_phiZero_and_bound.1
      H_l (by positivity)
      (fun j hj v ↦ (contDiff_phiZero_and_bound.2 j v).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega))
          (by positivity))) u hu
    have hc1 : ((0 + k + 1 : ℕ) : ℝ) ^ k ≤ ((l + 2 : ℕ) : ℝ) ^ (l + 1) :=
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : 0 + k + 1 ≤ l + 2)) k).trans
        (pow_le_pow_right₀ (by norm_cast; omega) hk)
    have hc2 : (r / x) ^ (0 + k + 1) ≤ max 1 ((r / x) ^ (l + 2)) := by
      rcases le_or_gt (r / x) 1 with hrx | hrx
      · exact (pow_le_one₀ (by positivity) hrx).trans (le_max_left _ _)
      · exact (pow_le_pow_right₀ hrx.le (by omega : 0 + k + 1 ≤ l + 2)).trans (le_max_right _ _)
    have hls' : |iteratedDeriv k (logScaled 0 phiZero ω x) u| ≤ C_der * ω ^ k :=
      hls.trans (by
        dsimp only [C_der]
        calc ((0 + k + 1 : ℕ) : ℝ) ^ k * (r / x) ^ (0 + k + 1) * ω ^ k * H_l
            ≤ ((l + 2 : ℕ) : ℝ) ^ (l + 1) * max 1 ((r / x) ^ (l + 2)) * ω ^ k * H_l := by
              gcongr
          _ = _ := by ring)
    calc c_amp * ω ^ (-s) * |iteratedDeriv k (logScaled 0 phiZero ω x) u|
        ≤ c_amp * ω ^ (-s) * (C_der * ω ^ k) := mul_le_mul_of_nonneg_left hls' (by positivity)
      _ = c_amp * C_der * (ω ^ (-s) * ω ^ (k : ℝ)) := by rw [← Real.rpow_natCast ω k]; ring
      _ = c_amp * C_der * ω ^ ((k : ℝ) - s) := by rw [← Real.rpow_add h_om_pos, neg_add_eq_sub]
  have h_sum_deriv : ∀ k : ℕ, ∀ u ∈ S,
      iteratedDeriv k (fun v ↦ f₀ v + ψ v) u = iteratedDeriv k f₀ u + iteratedDeriv k ψ u := by
    intro k u hu
    have hev : f₀ =ᶠ[𝓝 u] fun w ↦ lam₀ * cauchyLog x w :=
      Filter.eventually_of_mem ((isOpen_Ioo (a := (0 : ℝ)) (b := 3 / 2 * r * x)).mem_nhds
        ⟨hS_sub hu, by have : 0 < r * x := mul_pos hr_pos hx; linarith [hu.2]⟩) fun w hw ↦ by
          dsimp only [f₀]
          rw [baseDensity_apply, ← farUnif_apply, (farUnif_props hr hx).2.2.2.1 w hw,
            mul_zero, add_zero]
    exact iteratedDeriv_add ((contDiffAt_const.mul (((contDiffOn_cauchyLog hx).of_le
      le_top).contDiffAt (isOpen_Ioi.mem_nhds (hS_sub hu)))).congr_of_eventuallyEq hev)
      ((hψ_cd_Ioi.of_le (by simp : (k : WithTop ℕ∞) ≤ _)).contDiffAt
        (isOpen_Ioi.mem_nhds (hS_sub hu)))
  rw [mem_localHolderDensityClass_iff]
  refine ⟨hf₀_p.1.add (measurable_perturbation x ω c_amp s),
    fun u ↦ by linarith [(abs_le.mp (h_half u)).1, hf₀_p.2.1 u],
    by rw [integral_add (integrableOn_Ioi_of_nonneg_of_integral_one hf₀_p.2.2.1) hψ_intOn,
      hf₀_p.2.2.1, hψ_int0, add_zero],
    hf₀_p.2.2.2.1.add ((hψ_cd_Ioi.of_le (WithTop.coe_le_coe.mpr le_top)).mono hS_sub), ?_, ?_⟩
  · intro k hk u hu
    rw [h_sum_deriv k u hu]
    have hk_le : k ≤ l := (Finset.mem_Icc.mp hk).2
    have hk_real : (k : ℝ) ≤ l := Nat.cast_le.mpr hk_le
    have h_om_le := Real.rpow_le_one_of_one_le_of_nonpos hω (by linarith : (k : ℝ) - s ≤ 0)
    have hc1 : c_amp * C_der ≤ A / 2 := by linarith [mul_pos hc_pos hCder_pos]
    have h_ψ_k : |iteratedDeriv k ψ u| ≤ A / 2 :=
      (hψ_deriv_bnd k (by omega) u hu).trans
        ((mul_le_of_le_one_right (by positivity) h_om_le).trans hc1)
    exact (abs_add_le _ _).trans (by linarith [hf₀_p.2.2.2.2.1 k hk u hu])
  · intro u₁ hu₁ u₂ hu₂
    rw [h_sum_deriv l u₁ hu₁, h_sum_deriv l u₂ hu₂]
    have h_hol_ψ : |iteratedDeriv l ψ u₁ - iteratedDeriv l ψ u₂| ≤
        (A / 2) * |u₁ - u₂| ^ (s - (l : ℝ)) := by
      have hexp_pos : 0 < s - (l : ℝ) := sub_pos.mpr hl_lt
      by_cases h_far : ω⁻¹ ≤ |u₁ - u₂|
      · have hrpow_le : ω ^ ((l : ℝ) - s) ≤ |u₁ - u₂| ^ (s - (l : ℝ)) := by
          rw [show (l : ℝ) - s = -(s - (l : ℝ)) by ring, Real.rpow_neg h_om_pos.le,
            ← Real.inv_rpow h_om_pos.le]
          exact Real.rpow_le_rpow (inv_nonneg.mpr h_om_pos.le) h_far hexp_pos.le
        exact (abs_sub _ _).trans ((add_le_add (hψ_deriv_bnd l (by omega) u₁ hu₁)
          (hψ_deriv_bnd l (by omega) u₂ hu₂)).trans (by
            rw [← two_mul, ← mul_assoc]
            exact mul_le_mul (by linarith : 2 * (c_amp * C_der) ≤ A / 2)
              hrpow_le (by positivity) (by positivity)))
      · push Not at h_far
        have h_diff_l : ∀ u ∈ S, DifferentiableAt ℝ (iteratedDeriv l ψ) u := fun u hu ↦
          ((hψ_cd_Ioi.differentiableOn_iteratedDerivWithin (m := l)
            (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top l))
            isOpen_Ioi.uniqueDiffOn).differentiableAt
            (isOpen_Ioi.mem_nhds (hS_sub hu))).congr_of_eventuallyEq
            (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (hS_sub hu))
              fun v hv ↦ (iteratedDerivWithin_of_isOpen isOpen_Ioi hv).symm)
        have h_hol := abs_sub_le_rpow_of_deriv_le (g := iteratedDeriv l ψ)
          (α := s - (l : ℝ)) (M := c_amp * C_der * ω ^ (((l + 1 : ℕ) : ℝ) - s))
          (by linarith) (by positivity) h_diff_l
          (fun u hu ↦ by rw [← iteratedDeriv_succ]; exact hψ_deriv_bnd (l + 1) le_rfl u hu)
          hu₁ hu₂ h_far.le
        have h_cancel : c_amp * C_der * ω ^ (((l + 1 : ℕ) : ℝ) - s) * (ω⁻¹) ^ (1 - (s - (l : ℝ))) ≤
            A / 2 := by
          rw [Real.inv_rpow h_om_pos.le, ← Real.rpow_neg h_om_pos.le, mul_assoc (c_amp * C_der),
            ← Real.rpow_add h_om_pos, show (((l + 1 : ℕ) : ℝ) - s) + (-(1 - (s - (l : ℝ)))) = 0
              by push_cast; ring, Real.rpow_zero, mul_one]
          linarith [mul_pos hc_pos hCder_pos]
        exact h_hol.trans (mul_le_mul_of_nonneg_right h_cancel (Real.rpow_nonneg (abs_nonneg _) _))
    calc |(iteratedDeriv l f₀ u₁ + iteratedDeriv l ψ u₁) -
            (iteratedDeriv l f₀ u₂ + iteratedDeriv l ψ u₂)|
        = |(iteratedDeriv l f₀ u₁ - iteratedDeriv l f₀ u₂) +
            (iteratedDeriv l ψ u₁ - iteratedDeriv l ψ u₂)| := by ring_nf
      _ ≤ (A / 2) * |u₁ - u₂| ^ (s - (l : ℝ)) + (A / 2) * |u₁ - u₂| ^ (s - (l : ℝ)) :=
          (abs_add_le _ _).trans (add_le_add (hf₀_p.2.2.2.2.2 u₁ hu₁ u₂ hu₂) h_hol_ψ)
      _ = A * |u₁ - u₂| ^ (s - (l : ℝ)) := by ring

end SmoothPerturbation

end Papers.arxiv_2403_13410
