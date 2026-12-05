module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xueke Pu, Wenli Zhou, Dongfen Bian, "Linear
   stability analysis of the Couette flow for the 2D Euler-Poisson system", arXiv:2401.17102,
   https://arxiv.org/abs/2401.17102. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2401.17102/README.md.
-/

public import Papers.arxiv_2401_17102.Wavepackets

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Ion Stability Constants and Modewise Helpers

This module defines the explicit stability and lower-bound constants for the linearized ion
Euler–Poisson system near Couette flow and provides modewise Duhamel, Sobolev, and sheared
Plancherel helper lemmas used by `DampingX`, `DampingY`, `Growth`, and `Lower`.

## Main declarations

* `Papers.«arxiv-2401.17102».ionPuxC`, `Papers.«arxiv-2401.17102».ionPuyC`,
  `Papers.«arxiv-2401.17102».ionQutC`, `Papers.«arxiv-2401.17102».ionQueLowerC`:
  explicit positive constants (with `*_def` and `*_pos` lemmas) for the ion stability estimates.
* `Papers.«arxiv-2401.17102».ion_symmVec_normSq_le`,
  `Papers.«arxiv-2401.17102».ion_symmVec_normSq_le'`,
  `Papers.«arxiv-2401.17102».ion_qt_eta_normSq_eq`,
  `Papers.«arxiv-2401.17102».ion_memStripAnisoSobolev_initSum`:
  modewise Duhamel norm-squared bounds, sheared Plancherel identity for `(Q[u_+], η_+)`, and
  anisotropic Sobolev regularity for `η_+^{in} + ω_+^{in}`.

## Source correspondence

* Section 1 (`\label{se:1}`) and Section 3 (`\label{se:3}`) ↔ ion stability constants and
  modewise sheared Plancherel / Duhamel helpers.
-/

public section
noncomputable section

namespace Papers.arxiv_2401_17102

open MeasureTheory Filter
open scoped Topology Interval

/-! ### Explicit Stability Constants -/

section Constants

/-- Explicit constant in `ion_uqp_pux` (`\eqref{fl:pux}`). -/
def ionPuxC (p : IonParams) : ℝ :=
  Real.sqrt (2 * (8 + 16 * Real.pi ^ 2 * (4 + 32 * Real.pi ^ 2 * p.e ^ 2) * ionNormUpperC p))

/-- Definitional unfolding of `ionPuxC`. -/
theorem ionPuxC_def (p : IonParams) :
    ionPuxC p =
      Real.sqrt
        (2 * (8 + 16 * Real.pi ^ 2 * (4 + 32 * Real.pi ^ 2 * p.e ^ 2) * ionNormUpperC p)) := by
  rfl

/-- Strict positivity of `ionPuxC`. -/
theorem ionPuxC_pos (p : IonParams) : 0 < ionPuxC p := by
  rw [ionPuxC_def]
  have hU := ionNormUpperC_pos p
  have hpi := Real.pi_pos
  positivity

/-- Explicit constant in `ion_uqp_puy` (`\eqref{fl:puy}`). -/
def ionPuyC (p : IonParams) : ℝ :=
  Real.sqrt (16 + 128 * Real.pi ^ 2 * ionNormUpperC p)

/-- Definitional unfolding of `ionPuyC`. -/
theorem ionPuyC_def (p : IonParams) :
    ionPuyC p = Real.sqrt (16 + 128 * Real.pi ^ 2 * ionNormUpperC p) := by rfl

/-- Strict positivity of `ionPuyC`. -/
theorem ionPuyC_pos (p : IonParams) : 0 < ionPuyC p := by
  rw [ionPuyC_def]
  have hU := ionNormUpperC_pos p
  have hpi := Real.pi_pos
  positivity

/-- Explicit constant in `ion_uqp_qut` (`\eqref{fl:qut}`). -/
def ionQutC (p : IonParams) : ℝ :=
  Real.sqrt (32 * Real.sqrt 2 * Real.pi ^ 2 * ionNormUpperC p)

/-- Definitional unfolding of `ionQutC`. -/
theorem ionQutC_def (p : IonParams) :
    ionQutC p = Real.sqrt (32 * Real.sqrt 2 * Real.pi ^ 2 * ionNormUpperC p) := by rfl

/-- Strict positivity of `ionQutC`. -/
theorem ionQutC_pos (p : IonParams) : 0 < ionQutC p := by
  rw [ionQutC_def]
  have hU := ionNormUpperC_pos p
  have hpi := Real.pi_pos
  positivity

/-- Explicit lower-bound constant `(ionNormLowerC p) / 2` in `ion_que_repaired`. -/
def ionQueLowerC (p : IonParams) : ℝ := ionNormLowerC p / 2

/-- Definitional unfolding of `ionQueLowerC`. -/
theorem ionQueLowerC_def (p : IonParams) :
    ionQueLowerC p = ionNormLowerC p / 2 := by rfl

/-- Strict positivity of `ionQueLowerC`. -/
theorem ionQueLowerC_pos (p : IonParams) : 0 < ionQueLowerC p := by
  rw [ionQueLowerC_def]
  exact half_pos (ionNormLowerC_pos p)

end Constants

/-! ### Modewise Duhamel Bounds and Sheared Plancherel Helpers -/

section Helpers

/-- Continuity of `ξ ↦ stripAlpha t k ξ` for fixed `(t, k)`. -/
theorem ion_continuous_stripAlpha_xi (t : ℝ) (k : ℤ) :
    Continuous (fun ξ : ℝ ↦ stripAlpha t k ξ) := by
  have heq : (fun ξ : ℝ ↦ stripAlpha t k ξ) = fun ξ ↦ (k : ℝ) ^ 2 + (ξ - (k : ℝ) * t) ^ 2 :=
    funext (stripAlpha_apply t k)
  rw [heq]
  fun_prop

/-- Time continuity of `ionH k ξ` for `k ≠ 0`. -/
theorem ion_continuous_H (k : ℤ) {hk : k ≠ 0} (ξ : ℝ) :
    Continuous (ionH k ξ) := by
  have heq : ionH k ξ =
      fun t ↦ (-2 * (k : ℝ) * (ξ - (k : ℝ) * t)) / (4 * stripAlpha t k ξ) :=
    funext (ionH_apply k ξ)
  rw [heq]
  exact (continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id))).div
    (continuous_const.mul (continuous_stripAlpha k ξ))
    fun t ↦ mul_ne_zero (by norm_num) (stripAlpha_pos t hk ξ).ne'

/-- Time continuity of `ionM p k ξ`. -/
theorem ion_continuous_M (p : IonParams) (k : ℤ) (ξ : ℝ) :
    Continuous (ionM p k ξ) := by
  have heq : ionM p k ξ =
      fun t ↦ Real.sqrt (p.T_pos / p.m_pos) * Real.sqrt (stripAlpha t k ξ) :=
    funext (ionM_apply p k ξ)
  rw [heq]
  exact continuous_const.mul (continuous_stripAlpha k ξ).sqrt

/-- Time continuity of `ionP p k ξ` for `k ≠ 0`. -/
theorem ion_continuous_P (p : IonParams) {k : ℤ} (hk : k ≠ 0) (ξ : ℝ) :
    Continuous (ionP p k ξ) := by
  have heq : ionP p k ξ = fun t ↦
      (4 * Real.pi * p.e ^ 2 / Real.sqrt (p.m_pos * p.T_pos)) *
          (Real.sqrt (stripAlpha t k ξ) / (stripAlpha t k ξ + 4 * Real.pi * p.e ^ 2 / p.T_neg)) +
        Real.sqrt (p.m_pos / p.T_pos) *
          (2 * (k : ℝ) ^ 2 / (stripAlpha t k ξ * Real.sqrt (stripAlpha t k ξ))) +
        Real.sqrt (p.T_pos / p.m_pos) * Real.sqrt (stripAlpha t k ξ) :=
    funext (ionP_apply p k ξ)
  rw [heq]
  have hα := continuous_stripAlpha k ξ
  have hsq : Continuous (fun t ↦ Real.sqrt (stripAlpha t k ξ)) := hα.sqrt
  have hTn := p.hT_neg
  have hpi := Real.pi_pos.le
  have h1 : Continuous (fun t ↦ Real.sqrt (stripAlpha t k ξ) /
      (stripAlpha t k ξ + 4 * Real.pi * p.e ^ 2 / p.T_neg)) :=
    hsq.div (hα.add continuous_const) fun t ↦ by
      have := stripAlpha_pos t hk ξ; positivity
  have h2 : Continuous (fun t ↦ 2 * (k : ℝ) ^ 2 /
      (stripAlpha t k ξ * Real.sqrt (stripAlpha t k ξ))) :=
    continuous_const.div (hα.mul hsq) fun t ↦
      mul_ne_zero (stripAlpha_pos t hk ξ).ne' (Real.sqrt_pos.2 (stripAlpha_pos t hk ξ)).ne'
  exact ((continuous_const.mul h1).add (continuous_const.mul h2)).add (continuous_const.mul hsq)

private lemma symmNormSq_add_le (u v : ℂ × ℂ) :
    symmNormSq (u + v) ≤ 2 * symmNormSq u + 2 * symmNormSq v := by
  rw [symmNormSq_apply, symmNormSq_apply, symmNormSq_apply]
  have h1 : ‖u.1 + v.1‖ ^ 2 ≤ 2 * ‖u.1‖ ^ 2 + 2 * ‖v.1‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u.1 v.1) 2
    nlinarith [sq_nonneg (‖u.1‖ - ‖v.1‖)]
  have h2 : ‖u.2 + v.2‖ ^ 2 ≤ 2 * ‖u.2‖ ^ 2 + 2 * ‖v.2‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u.2 v.2) 2
    nlinarith [sq_nonneg (‖u.2‖ - ‖v.2‖)]
  simp only [Prod.fst_add, Prod.snd_add]
  linarith

private lemma symmNormSq_smul_complex (c : ℂ) (v : ℂ × ℂ) :
    symmNormSq (c • v) = ‖c‖ ^ 2 * symmNormSq v := by
  simp only [symmNormSq_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_mul, mul_pow]
  ring

/-- Uniform-in-time Duhamel norm-squared upper bound on `s.symmVec k ξ t` for `k ≠ 0`. -/
theorem ion_symmVec_normSq_le (p : IonParams) (s : IonLinearizedSolution p)
    {k : ℤ} (hk : k ≠ 0) (ξ t : ℝ) :
    symmNormSq (s.symmVec k ξ t) ≤
      2 * ionNormUpperC p * symmNormSq (s.symmVec k ξ 0) +
        16 * Real.pi ^ 2 * ionNormUpperC p *
          ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2 := by
  rw [s.symmVec_duhamel hk ξ t]
  have hadd := symmNormSq_add_le (ionPropagator p k ξ t 0 (s.symmVec k ξ 0))
    ((s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ) •
      ∫ τ in (0 : ℝ)..t, ionPropagator p k ξ t τ (ionForcingVec k ξ τ))
  have h1 := (ionPropagator_normSq_bounds p hk ξ t 0 (s.symmVec k ξ 0)).2
  have h2 := ion_duhamel_forcing_normSq_le p hk ξ t
  have hk_abs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have hk_pow : (1 : ℝ) ≤ |(k : ℝ)| ^ (3 / 2 : ℝ) := Real.one_le_rpow hk_abs (by norm_num)
  have hpi : (2 * Real.pi / |(k : ℝ)| ^ (3 / 2 : ℝ)) ^ 2 ≤ 4 * Real.pi ^ 2 := by
    have hdiv : 2 * Real.pi / |(k : ℝ)| ^ (3 / 2 : ℝ) ≤ 2 * Real.pi :=
      div_le_self (by positivity) hk_pow
    have hsq := pow_le_pow_left₀ (by positivity) hdiv 2
    nlinarith
  have hU := (ionNormUpperC_pos p).le
  rw [symmNormSq_smul_complex] at hadd
  calc symmNormSq _
      ≤ 2 * symmNormSq (ionPropagator p k ξ t 0 (s.symmVec k ξ 0)) +
          2 * (‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2 *
            symmNormSq (∫ τ in (0 : ℝ)..t, ionPropagator p k ξ t τ (ionForcingVec k ξ τ))) :=
        hadd
    _ ≤ 2 * (ionNormUpperC p * symmNormSq (s.symmVec k ξ 0)) +
          2 * (‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2 *
            (2 * ionNormUpperC p * (4 * Real.pi ^ 2))) := by
        gcongr
        exact h2.trans (mul_le_mul_of_nonneg_left hpi (by positivity))
    _ = _ := by ring

/-- Symmetric `16 π^2 ionNormUpperC p` form of `ion_symmVec_normSq_le`. -/
theorem ion_symmVec_normSq_le' (p : IonParams) (s : IonLinearizedSolution p)
    {k : ℤ} (hk : k ≠ 0) (ξ t : ℝ) :
    symmNormSq (s.symmVec k ξ t) ≤
      16 * Real.pi ^ 2 * ionNormUpperC p *
        (symmNormSq (s.symmVec k ξ 0) +
          ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2) := by
  have hpi : 2 ≤ 16 * Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
  have hU := (ionNormUpperC_pos p).le
  calc symmNormSq (s.symmVec k ξ t)
      ≤ 2 * ionNormUpperC p * symmNormSq (s.symmVec k ξ 0) +
          16 * Real.pi ^ 2 * ionNormUpperC p *
            ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2 :=
        ion_symmVec_normSq_le p s hk ξ t
    _ ≤ 16 * Real.pi ^ 2 * ionNormUpperC p * symmNormSq (s.symmVec k ξ 0) +
          16 * Real.pi ^ 2 * ionNormUpperC p *
            ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2 := by
        gcongr; exact symmNormSq_nonneg _
    _ = _ := by ring

/-- Exact expansion of `symmNormSq (s.symmVec k ξ t)` for `k ≠ 0`. -/
theorem ion_symmNormSq_symmVec_eq (p : IonParams) (s : IonLinearizedSolution p)
    {k : ℤ} (hk : k ≠ 0) (ξ t : ℝ) :
    symmNormSq (s.symmVec k ξ t) =
      (p.T_pos / p.m_pos) * (stripAlpha t k ξ) ^ (-(1 / 2 : ℝ)) * ‖s.fourierLagEta t k ξ‖ ^ 2 +
        (stripAlpha t k ξ) ^ (-(3 / 2 : ℝ)) * ‖s.fourierLagPsi t k ξ‖ ^ 2 := by
  have hα := stripAlpha_pos t hk ξ
  have hT := p.hT_pos; have hm := p.hm_pos
  have h1 : (stripAlpha t k ξ ^ (-(1 / 4 : ℝ))) ^ 2 = stripAlpha t k ξ ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hα.le]; congr 1; norm_num
  have h2 : (stripAlpha t k ξ ^ (-(3 / 4 : ℝ))) ^ 2 = stripAlpha t k ξ ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hα.le]; congr 1; norm_num
  rw [symmNormSq_apply, s.symmVec_apply]
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg hα.le _), mul_pow,
    Real.sq_sqrt (div_pos hT hm).le, h1, h2]

/-- Modewise upper bound on `‖s.fourierLagEta t k ξ‖^2` in terms of `symmNormSq`. -/
theorem ion_fourierLagEta_normSq_le_symmVec (p : IonParams) (s : IonLinearizedSolution p)
    {k : ℤ} (hk : k ≠ 0) (ξ t : ℝ) :
    ‖s.fourierLagEta t k ξ‖ ^ 2 ≤
      (p.m_pos / p.T_pos) * Real.sqrt (stripAlpha t k ξ) * symmNormSq (s.symmVec k ξ t) := by
  have hα := stripAlpha_pos t hk ξ
  have hT := p.hT_pos; have hm := p.hm_pos
  have hsqrt_rpow : Real.sqrt (stripAlpha t k ξ) * (stripAlpha t k ξ) ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hα]; norm_num
  have hnonneg : 0 ≤ (stripAlpha t k ξ) ^ (-(3 / 2 : ℝ)) * ‖s.fourierLagPsi t k ξ‖ ^ 2 := by
    positivity
  have hsym := ion_symmNormSq_symmVec_eq p s hk ξ t
  have hle : (p.T_pos / p.m_pos) * (stripAlpha t k ξ) ^ (-(1 / 2 : ℝ)) *
      ‖s.fourierLagEta t k ξ‖ ^ 2 ≤ symmNormSq (s.symmVec k ξ t) := by linarith
  calc ‖s.fourierLagEta t k ξ‖ ^ 2
      = (p.m_pos / p.T_pos) * (Real.sqrt (stripAlpha t k ξ) *
          ((p.T_pos / p.m_pos) * (stripAlpha t k ξ) ^ (-(1 / 2 : ℝ)) *
            ‖s.fourierLagEta t k ξ‖ ^ 2)) := by
        rw [show (p.m_pos / p.T_pos) * (Real.sqrt (stripAlpha t k ξ) *
            ((p.T_pos / p.m_pos) * (stripAlpha t k ξ) ^ (-(1 / 2 : ℝ)) *
              ‖s.fourierLagEta t k ξ‖ ^ 2)) =
            ((p.m_pos / p.T_pos) * (p.T_pos / p.m_pos)) *
              (Real.sqrt (stripAlpha t k ξ) * (stripAlpha t k ξ) ^ (-(1 / 2 : ℝ))) *
              ‖s.fourierLagEta t k ξ‖ ^ 2 by ring, hsqrt_rpow]
        field_simp [hT.ne', hm.ne']
    _ ≤ (p.m_pos / p.T_pos) * (Real.sqrt (stripAlpha t k ξ) * symmNormSq (s.symmVec k ξ t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _))
          (div_nonneg hm.le hT.le)
    _ = (p.m_pos / p.T_pos) * Real.sqrt (stripAlpha t k ξ) * symmNormSq (s.symmVec k ξ t) := by
        ring

/-- Pointwise upper bound on `symmNormSq (s.symmVec k ξ 0)` at `t = 0`. -/
theorem ion_symmNormSq_zero_le (p : IonParams) (s : IonLinearizedSolution p)
    {k : ℤ} (hk : k ≠ 0) (ξ : ℝ) :
    symmNormSq (s.symmVec k ξ 0) ≤
      (p.T_pos / p.m_pos) * stripBracket ξ ^ (-1 : ℝ) * ‖s.fourierLagEta 0 k ξ‖ ^ 2 +
        stripBracket ξ ^ (-3 : ℝ) * ‖s.fourierLagPsi 0 k ξ‖ ^ 2 := by
  rw [ion_symmNormSq_symmVec_eq p s hk ξ 0]
  have hTm : 0 ≤ p.T_pos / p.m_pos := (div_pos p.hT_pos p.hm_pos).le
  gcongr
  · exact stripAlpha_zero_rpow_neg_half_le hk ξ
  · exact stripAlpha_zero_rpow_neg_three_halves_le hk ξ

/-- Exact identity expressing `√(α) symmNormSq (s.symmVec k ξ t)` for `k ≠ 0`. -/
theorem ion_sqrt_stripAlpha_mul_symmNormSq_eq (p : IonParams) (s : IonLinearizedSolution p)
    {k : ℤ} (hk : k ≠ 0) (ξ t : ℝ) :
    Real.sqrt (stripAlpha t k ξ) * symmNormSq (s.symmVec k ξ t) =
      (stripAlpha t k ξ)⁻¹ * ‖s.fourierLagPsi t k ξ‖ ^ 2 +
        (p.T_pos / p.m_pos) * ‖s.fourierLagEta t k ξ‖ ^ 2 := by
  have hα := stripAlpha_pos t hk ξ
  have h1 : Real.sqrt (stripAlpha t k ξ) * (stripAlpha t k ξ) ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hα]; norm_num
  have h2 : Real.sqrt (stripAlpha t k ξ) * (stripAlpha t k ξ) ^ (-(3 / 2 : ℝ)) =
      (stripAlpha t k ξ)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hα, show (1 / 2 : ℝ) + -(3 / 2 : ℝ) = -1 by norm_num,
      Real.rpow_neg_one]
  rw [ion_symmNormSq_symmVec_eq p s hk ξ t, mul_add]
  calc Real.sqrt (stripAlpha t k ξ) * ((p.T_pos / p.m_pos) *
          (stripAlpha t k ξ) ^ (-(1 / 2 : ℝ)) * ‖s.fourierLagEta t k ξ‖ ^ 2) +
        Real.sqrt (stripAlpha t k ξ) * ((stripAlpha t k ξ) ^ (-(3 / 2 : ℝ)) *
          ‖s.fourierLagPsi t k ξ‖ ^ 2)
      = (p.T_pos / p.m_pos) * (Real.sqrt (stripAlpha t k ξ) *
            (stripAlpha t k ξ) ^ (-(1 / 2 : ℝ))) * ‖s.fourierLagEta t k ξ‖ ^ 2 +
          (Real.sqrt (stripAlpha t k ξ) * (stripAlpha t k ξ) ^ (-(3 / 2 : ℝ))) *
            ‖s.fourierLagPsi t k ξ‖ ^ 2 := by ring
    _ = _ := by rw [h1, h2]; ring

/-- Slice integrability and `ℤ`-summability of squared Fourier transforms from `L¹ ∩ L²`. -/
theorem ion_integrable_summable_fourier_sq {f : PeriodicStrip → ℂ}
    (hf1 : Integrable f stripVolume) (hf2 : MemLp f 2 stripVolume) :
    (∀ k : ℤ, Integrable (fun ξ : ℝ ↦ ‖stripFourier f k ξ‖ ^ 2) volume) ∧
      Summable (fun k : ℤ ↦ ∫ ξ : ℝ, ‖stripFourier f k ξ‖ ^ 2) := by
  have hmem := hf1.memLp_stripFourier_two hf2
  have hsq : Integrable (fun q : PeriodicStripFreq ↦ ‖stripFourier f q.1 q.2‖ ^ 2)
      stripFreqMeasure :=
    (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  rw [integrable_stripFreqMeasure_iff] at hsq
  exact ⟨hsq.1, hsq.2.congr fun k ↦ integral_congr_ae (.of_forall fun ξ ↦ by
    dsimp only; rw [Real.norm_of_nonneg (sq_nonneg _)])⟩

/-- Exact Plancherel norm-squared formula for `‖Q[u_+](t)‖² + (T_+/m_+) ‖η_+(t)‖²`. -/
theorem ion_qt_eta_normSq_eq {p : IonParams} (s : IonLinearizedSolution p)
    (havg_eta : ∀ y : ℝ, stripXAvg (fun q ↦ (s.eta 0 q : ℂ)) y = 0)
    (havg_psi : ∀ y : ℝ, stripXAvg (fun q ↦ (stripDiv (s.ux 0) (s.uy 0) q : ℂ)) y = 0)
    (havg_omega : ∀ y : ℝ, stripXAvg (fun q ↦ (stripCurl (s.ux 0) (s.uy 0) q : ℂ)) y = 0)
    (t : ℝ) :
    (∀ k : ℤ, Integrable (fun ξ : ℝ ↦
        if k = 0 then 0 else Real.sqrt (stripAlpha t k ξ) * symmNormSq (s.symmVec k ξ t)) volume) ∧
      Summable (fun k : ℤ ↦ ∫ ξ : ℝ,
        if k = 0 then 0 else Real.sqrt (stripAlpha t k ξ) * symmNormSq (s.symmVec k ξ t)) ∧
      stripVecL2Norm (s.helmholtzQ t) ^ 2 + (p.T_pos / p.m_pos) * ‖s.etaLp t‖ ^ 2 =
        ∑' k : ℤ, ∫ ξ : ℝ,
          if k = 0 then 0 else Real.sqrt (stripAlpha t k ξ) * symmNormSq (s.symmVec k ξ t) := by
  have hT := p.hT_pos; have hm := p.hm_pos
  have hzero := (s.zero_x_mean_of_div_curl havg_eta havg_psi havg_omega).1
  have hfn := s.helmholtz_normSq_formulas t
  have hη_pb := ion_integrable_summable_fourier_sq
    (integrable_stripShearPullback t (integrable_of_envelope
      (continuous_of_isStripSmooth2 s.eta_smooth) s.eta_env.env0 t))
    (memLp_stripShearPullback t (memLp_of_envelope
      (continuous_of_isStripSmooth2 s.eta_smooth) s.eta_env.env0 t))
  have hψ_pb := ion_integrable_summable_fourier_sq
    (integrable_stripShearPullback t (integrable_of_envelope
      (continuous_stripDiv_of_smooth2 s.ux_smooth s.uy_smooth)
      (hasLocalVerticalEnvelope_stripDiv s.ux_env s.uy_env) t))
    (memLp_stripShearPullback t (memLp_of_envelope
      (continuous_stripDiv_of_smooth2 s.ux_smooth s.uy_smooth)
      (hasLocalVerticalEnvelope_stripDiv s.ux_env s.uy_env) t))
  have hη_int : ∀ k : ℤ, Integrable (fun ξ : ℝ ↦
      if k = 0 then 0 else (p.T_pos / p.m_pos) * ‖s.fourierLagEta t k ξ‖ ^ 2) volume := by
    intro k; by_cases hk : k = 0
    · subst hk; simp
    · simp only [hk, ite_false]; exact ((hη_pb.1 k).const_mul _).congr (.of_forall fun ξ ↦ by
        dsimp only; rw [IonLinearizedSolution.fourierLagEta_apply, stripShearPullback_def])
  have hη_sum : Summable (fun k : ℤ ↦ ∫ ξ : ℝ,
      if k = 0 then 0 else (p.T_pos / p.m_pos) * ‖s.fourierLagEta t k ξ‖ ^ 2) := by
    refine ((hη_pb.2.mul_left (p.T_pos / p.m_pos)).of_nonneg_of_le (fun k ↦ integral_nonneg
      fun ξ ↦ by split_ifs <;> positivity) fun k ↦ ?_)
    by_cases hk : k = 0
    · subst hk; simp only [ite_true, integral_zero]
      exact mul_nonneg (div_nonneg hT.le hm.le) (integral_nonneg fun _ ↦ sq_nonneg _)
    · simp only [hk, ite_false, integral_const_mul]
      exact le_of_eq (by
        congr 1; exact integral_congr_ae (.of_forall fun ξ ↦ by
          dsimp only; rw [IonLinearizedSolution.fourierLagEta_apply, stripShearPullback_def]))
  have hψ_comp := tsum_integral_mono_of_nonneg
    (f := fun k ξ ↦ if k = 0 then 0 else (stripAlpha t k ξ)⁻¹ * ‖s.fourierLagPsi t k ξ‖ ^ 2)
    (g := fun k ξ ↦ ‖stripFourier (stripShearPullback t
      (fun q ↦ (stripDiv (s.ux t) (s.uy t) q : ℂ))) k ξ‖ ^ 2)
    (fun k ξ ↦ by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (inv_nonneg.mpr (stripAlpha_nonneg t k ξ)) (sq_nonneg _))
    (fun k ξ ↦ by
      by_cases hk : k = 0
      · subst hk; simp [sq_nonneg]
      · simp only [hk, ite_false, stripShearPullback_def, ← s.fourierLagPsi_apply]
        exact mul_le_of_le_one_left (sq_nonneg _)
          (inv_le_one_of_one_le₀ (stripAlpha_ge_one t hk ξ)))
    (fun k ↦ by
      by_cases hk : k = 0
      · subst hk; simp [aestronglyMeasurable_const]
      · simp only [hk, ite_false]
        exact (((ion_continuous_stripAlpha_xi t k).inv₀ fun ξ ↦
          (stripAlpha_pos t hk ξ).ne').mul
          ((s.continuous_fourierLagPsi t k).norm.pow 2)).aestronglyMeasurable)
    hψ_pb.1 hψ_pb.2
  have hsum_int : ∀ k : ℤ, Integrable (fun ξ : ℝ ↦
      if k = 0 then 0 else Real.sqrt (stripAlpha t k ξ) * symmNormSq (s.symmVec k ξ t)) volume := by
    intro k; by_cases hk : k = 0
    · subst hk; simp
    · simp only [hk, ite_false]
      refine ((hψ_comp.1 k).add (hη_int k)).congr (.of_forall fun ξ ↦ ?_)
      simp only [hk, ite_false, Pi.add_apply, ion_sqrt_stripAlpha_mul_symmNormSq_eq p s hk ξ t]
  have hsum_sum : Summable (fun k : ℤ ↦ ∫ ξ : ℝ,
      if k = 0 then 0 else Real.sqrt (stripAlpha t k ξ) * symmNormSq (s.symmVec k ξ t)) := by
    refine (hψ_comp.2.1.add hη_sum).congr fun k ↦ ?_
    by_cases hk : k = 0
    · subst hk; simp
    · rw [← integral_add (hψ_comp.1 k) (hη_int k)]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      simp only [hk, ite_false, ion_sqrt_stripAlpha_mul_symmNormSq_eq p s hk ξ t]
  refine ⟨hsum_int, hsum_sum, ?_⟩
  rw [stripVecL2Norm_sq, hfn.2.2.1, hfn.2.2.2.2.2.2, ← tsum_mul_left]
  have hq_eq : (∑' k : ℤ, ∫ ξ : ℝ, (stripAlpha t k ξ)⁻¹ * ‖s.fourierLagPsi t k ξ‖ ^ 2) =
      ∑' k : ℤ, ∫ ξ : ℝ,
        if k = 0 then 0 else (stripAlpha t k ξ)⁻¹ * ‖s.fourierLagPsi t k ξ‖ ^ 2 := by
    refine tsum_congr fun k ↦ ?_
    by_cases hk : k = 0
    · subst hk
      have h0 : ∀ ξ, s.fourierLagPsi t 0 ξ = 0 := fun ξ ↦ (hzero t ξ).2.2
      simp_rw [h0]
      simp
    · simp [hk]
  have he_eq : (∑' k : ℤ, (p.T_pos / p.m_pos) * ∫ ξ : ℝ, ‖s.fourierLagEta t k ξ‖ ^ 2) =
      ∑' k : ℤ, ∫ ξ : ℝ,
        if k = 0 then 0 else (p.T_pos / p.m_pos) * ‖s.fourierLagEta t k ξ‖ ^ 2 := by
    refine tsum_congr fun k ↦ ?_
    by_cases hk : k = 0
    · subst hk
      have h0 : ∀ ξ, s.fourierLagEta t 0 ξ = 0 := fun ξ ↦ (hzero t ξ).1
      simp_rw [h0]
      simp
    · simp [hk, integral_const_mul]
  rw [hq_eq, he_eq, ← hψ_comp.2.1.tsum_add hη_sum]
  refine tsum_congr fun k ↦ ?_
  by_cases hk : k = 0
  · subst hk; simp
  · rw [← integral_add (hψ_comp.1 k) (hη_int k)]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    simp only [hk, ite_false, ion_sqrt_stripAlpha_mul_symmNormSq_eq p s hk ξ t]

private lemma ion_stripInitSumC_eq_add (eta ux uy : ℝ → PeriodicStrip → ℝ) :
    stripInitSumC eta ux uy = fun q ↦ stripInitEtaC eta q + stripInitOmegaC ux uy q := by
  ext q; simp [stripInitSumC_apply]

/-- Anisotropic Sobolev membership of `stripInitSumC s.eta s.ux s.uy` from `η^{in}` and `ω^{in}`. -/
theorem ion_memStripAnisoSobolev_initSum {p : IonParams}
    (s : IonLinearizedSolution p) {r s' : ℝ}
    (hη : MemStripAnisoSobolev r s' (stripInitEtaC s.eta))
    (hω : MemStripAnisoSobolev r s' (stripInitOmegaC s.ux s.uy)) :
    MemStripAnisoSobolev r s' (stripInitSumC s.eta s.ux s.uy) :=
  (ion_stripInitSumC_eq_add s.eta s.ux s.uy).symm ▸ memStripAnisoSobolev_add hη hω

/-- Slice integrability, summability, and `tsum` norm formula for `η_+^{in}` in `H^r_x H^{s'}_y`. -/
theorem ion_aniso_eta_data {p : IonParams} (s : IonLinearizedSolution p)
    {r s' : ℝ} (hη : MemStripAnisoSobolev r s' (stripInitEtaC s.eta)) :
    (∀ k : ℤ, Integrable (fun ξ : ℝ ↦
        stripBracket (k : ℝ) ^ (2 * r) * stripBracket ξ ^ (2 * s') *
          ‖s.fourierLagEta 0 k ξ‖ ^ 2) volume) ∧
      Summable (fun k : ℤ ↦ ∫ ξ : ℝ,
        stripBracket (k : ℝ) ^ (2 * r) * stripBracket ξ ^ (2 * s') *
          ‖s.fourierLagEta 0 k ξ‖ ^ 2) ∧
      ‖StripAnisoSobolev.ofFun (stripInitEtaC s.eta) hη‖ ^ 2 =
        ∑' k : ℤ, ∫ ξ : ℝ,
          stripBracket (k : ℝ) ^ (2 * r) * stripBracket ξ ^ (2 * s') *
            ‖s.fourierLagEta 0 k ξ‖ ^ 2 := by
  have hi := integrable_stripInitEtaC s.eta_smooth s.eta_env
  refine ⟨fun k ↦ (integrable_aniso_slice_ofFun hi hη k).congr (.of_forall fun ξ ↦ by
      dsimp only; rw [s.stripFourier_stripInitEtaC]),
    (summable_aniso_ofFun hi hη).congr fun k ↦ integral_congr_ae (.of_forall fun ξ ↦ by
      dsimp only; rw [s.stripFourier_stripInitEtaC]), ?_⟩
  rw [norm_sq_ofFun_aniso_eq_tsum hi hη]
  exact tsum_congr fun k ↦ integral_congr_ae (.of_forall fun ξ ↦ by
    dsimp only; rw [s.stripFourier_stripInitEtaC])

/-- Slice integrability, summability, and `tsum` norm formula for `ψ_+^{in}` in `H^r_x H^{s'}_y`. -/
theorem ion_aniso_psi_data {p : IonParams} (s : IonLinearizedSolution p)
    {r s' : ℝ} (hψ : MemStripAnisoSobolev r s' (stripInitDivC s.ux s.uy)) :
    (∀ k : ℤ, Integrable (fun ξ : ℝ ↦
        stripBracket (k : ℝ) ^ (2 * r) * stripBracket ξ ^ (2 * s') *
          ‖s.fourierLagPsi 0 k ξ‖ ^ 2) volume) ∧
      Summable (fun k : ℤ ↦ ∫ ξ : ℝ,
        stripBracket (k : ℝ) ^ (2 * r) * stripBracket ξ ^ (2 * s') *
          ‖s.fourierLagPsi 0 k ξ‖ ^ 2) ∧
      ‖StripAnisoSobolev.ofFun (stripInitDivC s.ux s.uy) hψ‖ ^ 2 =
        ∑' k : ℤ, ∫ ξ : ℝ,
          stripBracket (k : ℝ) ^ (2 * r) * stripBracket ξ ^ (2 * s') *
            ‖s.fourierLagPsi 0 k ξ‖ ^ 2 := by
  have hi := integrable_stripInitDivC s.ux_smooth s.uy_smooth s.ux_env s.uy_env
  refine ⟨fun k ↦ (integrable_aniso_slice_ofFun hi hψ k).congr (.of_forall fun ξ ↦ by
      dsimp only; rw [s.stripFourier_stripInitDivC]),
    (summable_aniso_ofFun hi hψ).congr fun k ↦ integral_congr_ae (.of_forall fun ξ ↦ by
      dsimp only; rw [s.stripFourier_stripInitDivC]), ?_⟩
  rw [norm_sq_ofFun_aniso_eq_tsum hi hψ]
  exact tsum_congr fun k ↦ integral_congr_ae (.of_forall fun ξ ↦ by
    dsimp only; rw [s.stripFourier_stripInitDivC])

/-- Slice integrability, summability, and `tsum` norm formula for `η_+^{in} + ω_+^{in}` in
`H^r_x H^{s'}_y`. -/
theorem ion_aniso_sum_data {p : IonParams} (s : IonLinearizedSolution p)
    {r s' : ℝ} (hf : MemStripAnisoSobolev r s' (stripInitSumC s.eta s.ux s.uy)) :
    (∀ k : ℤ, Integrable (fun ξ : ℝ ↦
        stripBracket (k : ℝ) ^ (2 * r) * stripBracket ξ ^ (2 * s') *
          ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2) volume) ∧
      Summable (fun k : ℤ ↦ ∫ ξ : ℝ,
        stripBracket (k : ℝ) ^ (2 * r) * stripBracket ξ ^ (2 * s') *
          ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2) ∧
      ‖StripAnisoSobolev.ofFun (stripInitSumC s.eta s.ux s.uy) hf‖ ^ 2 =
        ∑' k : ℤ, ∫ ξ : ℝ,
          stripBracket (k : ℝ) ^ (2 * r) * stripBracket ξ ^ (2 * s') *
            ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2 := by
  have hi := integrable_stripInitSumC s.eta_smooth s.ux_smooth s.uy_smooth
    s.eta_env s.ux_env s.uy_env
  refine ⟨fun k ↦ (integrable_aniso_slice_ofFun hi hf k).congr (.of_forall fun ξ ↦ by
      dsimp only; rw [s.stripFourier_stripInitSumC]),
    (summable_aniso_ofFun hi hf).congr fun k ↦ integral_congr_ae (.of_forall fun ξ ↦ by
      dsimp only; rw [s.stripFourier_stripInitSumC]), ?_⟩
  rw [norm_sq_ofFun_aniso_eq_tsum hi hf]
  exact tsum_congr fun k ↦ integral_congr_ae (.of_forall fun ξ ↦ by
    dsimp only; rw [s.stripFourier_stripInitSumC])

/-- Slice integrability, summability, and `tsum` norm formula for `η_+^{in}` in `H^{s'}`. -/
theorem ion_iso_eta_data {p : IonParams} (s : IonLinearizedSolution p)
    {s' : ℝ} (hη : MemStripSobolev s' (stripInitEtaC s.eta)) :
    (∀ k : ℤ, Integrable (fun ξ : ℝ ↦
        stripBracket₂ (k : ℝ) ξ ^ (2 * s') * ‖s.fourierLagEta 0 k ξ‖ ^ 2) volume) ∧
      Summable (fun k : ℤ ↦ ∫ ξ : ℝ,
        stripBracket₂ (k : ℝ) ξ ^ (2 * s') * ‖s.fourierLagEta 0 k ξ‖ ^ 2) ∧
      ‖StripSobolev.ofFun (stripInitEtaC s.eta) hη‖ ^ 2 =
        ∑' k : ℤ, ∫ ξ : ℝ,
          stripBracket₂ (k : ℝ) ξ ^ (2 * s') * ‖s.fourierLagEta 0 k ξ‖ ^ 2 := by
  have hi := integrable_stripInitEtaC s.eta_smooth s.eta_env
  refine ⟨fun k ↦ (integrable_iso_slice_ofFun hi hη k).congr (.of_forall fun ξ ↦ by
      dsimp only; rw [s.stripFourier_stripInitEtaC]),
    (summable_iso_ofFun hi hη).congr fun k ↦ integral_congr_ae (.of_forall fun ξ ↦ by
      dsimp only; rw [s.stripFourier_stripInitEtaC]), ?_⟩
  rw [norm_sq_ofFun_iso_eq_tsum hi hη]
  exact tsum_congr fun k ↦ integral_congr_ae (.of_forall fun ξ ↦ by
    dsimp only; rw [s.stripFourier_stripInitEtaC])

/-- Slice integrability, summability, and `tsum` norm formula for `ψ_+^{in}` in `H^{s'}`. -/
theorem ion_iso_psi_data {p : IonParams} (s : IonLinearizedSolution p)
    {s' : ℝ} (hψ : MemStripSobolev s' (stripInitDivC s.ux s.uy)) :
    (∀ k : ℤ, Integrable (fun ξ : ℝ ↦
        stripBracket₂ (k : ℝ) ξ ^ (2 * s') * ‖s.fourierLagPsi 0 k ξ‖ ^ 2) volume) ∧
      Summable (fun k : ℤ ↦ ∫ ξ : ℝ,
        stripBracket₂ (k : ℝ) ξ ^ (2 * s') * ‖s.fourierLagPsi 0 k ξ‖ ^ 2) ∧
      ‖StripSobolev.ofFun (stripInitDivC s.ux s.uy) hψ‖ ^ 2 =
        ∑' k : ℤ, ∫ ξ : ℝ,
          stripBracket₂ (k : ℝ) ξ ^ (2 * s') * ‖s.fourierLagPsi 0 k ξ‖ ^ 2 := by
  have hi := integrable_stripInitDivC s.ux_smooth s.uy_smooth s.ux_env s.uy_env
  refine ⟨fun k ↦ (integrable_iso_slice_ofFun hi hψ k).congr (.of_forall fun ξ ↦ by
      dsimp only; rw [s.stripFourier_stripInitDivC]),
    (summable_iso_ofFun hi hψ).congr fun k ↦ integral_congr_ae (.of_forall fun ξ ↦ by
      dsimp only; rw [s.stripFourier_stripInitDivC]), ?_⟩
  rw [norm_sq_ofFun_iso_eq_tsum hi hψ]
  exact tsum_congr fun k ↦ integral_congr_ae (.of_forall fun ξ ↦ by
    dsimp only; rw [s.stripFourier_stripInitDivC])

/-- Slice integrability, summability, and `tsum` norm formula for `η_+^{in} + ω_+^{in}` in
`H^{s'}`. -/
theorem ion_iso_sum_data {p : IonParams} (s : IonLinearizedSolution p)
    {s' : ℝ} (hf : MemStripSobolev s' (stripInitSumC s.eta s.ux s.uy)) :
    (∀ k : ℤ, Integrable (fun ξ : ℝ ↦
        stripBracket₂ (k : ℝ) ξ ^ (2 * s') *
          ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2) volume) ∧
      Summable (fun k : ℤ ↦ ∫ ξ : ℝ,
        stripBracket₂ (k : ℝ) ξ ^ (2 * s') *
          ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2) ∧
      ‖StripSobolev.ofFun (stripInitSumC s.eta s.ux s.uy) hf‖ ^ 2 =
        ∑' k : ℤ, ∫ ξ : ℝ,
          stripBracket₂ (k : ℝ) ξ ^ (2 * s') *
            ‖s.fourierLagOmega 0 k ξ + s.fourierLagEta 0 k ξ‖ ^ 2 := by
  have hi := integrable_stripInitSumC s.eta_smooth s.ux_smooth s.uy_smooth
    s.eta_env s.ux_env s.uy_env
  refine ⟨fun k ↦ (integrable_iso_slice_ofFun hi hf k).congr (.of_forall fun ξ ↦ by
      dsimp only; rw [s.stripFourier_stripInitSumC]),
    (summable_iso_ofFun hi hf).congr fun k ↦ integral_congr_ae (.of_forall fun ξ ↦ by
      dsimp only; rw [s.stripFourier_stripInitSumC]), ?_⟩
  rw [norm_sq_ofFun_iso_eq_tsum hi hf]
  exact tsum_congr fun k ↦ integral_congr_ae (.of_forall fun ξ ↦ by
    dsimp only; rw [s.stripFourier_stripInitSumC])

/-- Scaling identity for `√(T_+/m_+) η_+^{in}` in `StripAnisoSobolev`. -/
theorem ion_norm_const_sqrt_aniso {p : IonParams} (s : IonLinearizedSolution p)
    {r s' : ℝ} (hη : MemStripAnisoSobolev r s' (stripInitEtaC s.eta)) :
    ‖StripAnisoSobolev.ofFun
        (fun q ↦ (Real.sqrt (p.T_pos / p.m_pos) : ℂ) * stripInitEtaC s.eta q)
        (memStripAnisoSobolev_const_mul _ hη)‖ =
      Real.sqrt (p.T_pos / p.m_pos) * ‖StripAnisoSobolev.ofFun (stripInitEtaC s.eta) hη‖ := by
  rw [norm_ofFun_aniso_const_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- Scaling identity for `√(T_+/m_+) η_+^{in}` in `StripSobolev`. -/
theorem ion_norm_const_sqrt_iso {p : IonParams} (s : IonLinearizedSolution p)
    {s' : ℝ} (hη : MemStripSobolev s' (stripInitEtaC s.eta)) :
    ‖StripSobolev.ofFun
        (fun q ↦ (Real.sqrt (p.T_pos / p.m_pos) : ℂ) * stripInitEtaC s.eta q)
        (memStripSobolev_const_mul _ hη)‖ =
      Real.sqrt (p.T_pos / p.m_pos) * ‖StripSobolev.ofFun (stripInitEtaC s.eta) hη‖ := by
  rw [norm_ofFun_iso_const_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

end Helpers

end Papers.arxiv_2401_17102

end
