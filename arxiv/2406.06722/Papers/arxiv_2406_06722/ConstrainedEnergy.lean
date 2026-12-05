module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Locke, Dmitry E. Pelinovsky, "On
   smooth and peaked traveling waves in a local model for shallow water waves",
   arXiv:2406.06722, https://arxiv.org/abs/2406.06722. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06722.SobolevConjugation

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sobolev Energy Quadratic Form $\mathcal{Q}(u) = \langle \mathcal{L} u, u \rangle$ and Symmetry

Establishes the smooth action and Hermitian symmetry of `slSobolevOp`, kernel identity
$\mathcal{L}(\eta') = 0$, antiderivative identity $\Pi_0\partial_u^{-1}\Pi_0 \eta'' = \eta'$, and
the continuous $H^1_{\mathrm{per}}(\mathbb{T})$ quadratic form `slSobolevQuadForm` with its real
and imaginary splitting, shift invariance, and boundedness for Spencer Locke and Dmitry E.
Pelinovsky, *On smooth and peaked traveling waves in a local model for shallow water waves*
(`arXiv:2406.06722`).

## Main declarations
- `slSobolevOp_sobolevOfSmoothPeriodic₂`, `slSobolevOp_sobolevEtaDeriv`,
  `invDerivZeroMean_sobolevEtaDeriv2`, `fourierPairing_slSobolevOp_symm`: smooth action, translation
  kernel $\mathcal{L}\eta' = 0$, and symmetry of $\mathcal{L}_{\mathrm{sob}}$.
- `slSobolevQuadForm`, `slSobolevQuadForm_def`, `slSobolevQuadForm_inclusion`,
  `slSobolevQuadForm_eq_slQuadForm`, `continuous_slSobolevQuadForm`, `slSobolevQuadForm_le`,
  `slSobolevQuadForm_add_smul_etaDeriv`, `slSobolevQuadForm_eq_real_add_imag`,
  `fourierPairing_slSobolevOp_self_eq_quadForm`: continuous $H^1_{\mathrm{per}}(\mathbb{T})$
  quadratic form of $\mathcal{L}$, shift invariance along $\eta'$, and complex decomposition.

## Source correspondence
- `ToyModelBabenkoFin.tex` (`arXiv:2406.06722`):
  - `lin-operator` (eq. 637), `theorem-2` proof (lines 889–894), Remark 7 (lines 369–376).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2406_06722

open Set Filter MeasureTheory intervalIntegral TauCeti TauCeti.Semigroups
open scoped Topology InnerProductSpace

local instance instFactTwoPiPosCe : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### Smooth Action and Hermitian Symmetry of $\mathcal{L}_{\mathrm{sob}}$ -/

private lemma periodic_mul_two_pi {f g : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi)) (hg : Function.Periodic g (2 * Real.pi)) :
    Function.Periodic (fun x ↦ f x * g x) (2 * Real.pi) :=
  fun x ↦ by simp [hf x, hg x]

private lemma periodic_eq_zero_two_pi {f : ℝ → ℝ} (hf : f = fun _ ↦ 0) :
    Function.Periodic f (2 * Real.pi) :=
  fun x ↦ by simp [hf]

theorem periodic_linOp {c : ℝ} (hc : c ∈ Ioo 1 cStar)
    {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi)) :
    Function.Periodic (linOp c (smoothWave c) f) (2 * Real.pi) := fun u ↦ by
  have hprops := smoothWave_sl_coeff_props hc
  simp only [linOp_eq_slOp]
  have hpf := periodic_mul_two_pi hprops.2.2.2.1 (periodic_deriv_two_pi hf)
  rw [periodic_deriv_two_pi hpf u, hprops.2.2.2.2.2.2.2.2.1 u, hf u]

/-- Exact action of `slSobolevOp hc` on smooth $2\pi$-periodic functions via `linOp`. -/
theorem slSobolevOp_sobolevOfSmoothPeriodic₂ {c : ℝ} (hc : c ∈ Ioo 1 cStar)
    (f : ℝ → ℝ) (hf : Function.Periodic f (2 * Real.pi)) (hsm : ContDiff ℝ (⊤ : ℕ∞) f) :
    let hprops := smoothWave_sl_coeff_props hc
    have hL_per : Function.Periodic (linOp c (smoothWave c) f) (2 * Real.pi) :=
      periodic_linOp hc hf
    have hL_sm : ContDiff ℝ (⊤ : ℕ∞) (linOp c (smoothWave c) f) := by
      rw [show linOp c (smoothWave c) f =
          fun u ↦ -deriv (fun t ↦ slCoeffP c (smoothWave c) t * deriv f t) u +
            slCoeffQ (smoothWave c) u * f u from funext (linOp_eq_slOp c (smoothWave c) f)]
      exact (contDiff_top_deriv (hprops.2.2.2.2.2.1.mul (contDiff_top_deriv hsm))).neg.add
        (hprops.2.2.2.2.2.2.2.2.2.2.1.mul hsm)
    slSobolevOp hc (sobolevOfSmoothPeriodic₂ f hf hsm) =
      CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
        (sobolevOfSmoothPeriodic₁ (linOp c (smoothWave c) f) hL_per hL_sm) := by
  intro hprops hL_per hL_sm
  have hmul₁ : ∀ {g : ℝ → ℝ} (hg : Function.Periodic g (2 * Real.pi))
      (hsg : ContDiff ℝ (⊤ : ℕ∞) g)
      {a : ℝ → ℝ} (ha : Function.Periodic a (2 * Real.pi)) (hsa : ContDiff ℝ (⊤ : ℕ∞) a),
      smoothMulOp g hg hsg.continuous (sobolevOfSmoothPeriodic₁ a ha hsa) =
        sobolevOfSmoothPeriodic₁ (fun x ↦ g x * a x) (periodic_mul_two_pi hg ha)
          (hsg.mul hsa) := by
    intro g hg hsg a ha hsa
    apply CircleSobolev.toContinuousMap_injective (2 * Real.pi) (by norm_num : (1 : ℝ) / 2 < 1)
    have hsm_lift : ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ ↦
        liftPeriodicContinuous g hg hsg.continuous (x : AddCircle (2 * Real.pi)) := by
      simpa [Function.comp_def] using Complex.ofRealCLM.contDiff.comp hsg
    ext x
    induction x using QuotientAddGroup.induction_on with
    | H u =>
      rw [smoothMulOp_def,
        CircleSobolev.toContinuousMap_mulFourierSeries_fourierCoeff_of_contDiff
          (by norm_num : (1 : ℝ) / 2 < 1) hsm_lift,
        toContinuousMap_sobolevOfSmoothPeriodic₁ a ha hsa,
        toContinuousMap_sobolevOfSmoothPeriodic₁ (fun x ↦ g x * a x)
          (periodic_mul_two_pi hg ha) (hsg.mul hsa)]
      simp [smul_eq_mul]
  have h2 := sobolevOfSmoothPeriodic₂_props f hf hsm
  have h2_der : CircleSobolev.derivative (2 * Real.pi) (show (1 : ℝ) + 1 ≤ 2 by norm_num)
      (sobolevOfSmoothPeriodic₂ f hf hsm) =
      sobolevOfSmoothPeriodic₁ (deriv f) (periodic_deriv_two_pi hf) (contDiff_top_deriv hsm) := by
    refine CircleSobolev.ext (funext fun n ↦ ?_)
    have h0 := congrArg (fun a : CircleSobolev 1 ℂ ↦ a.coeff n) h2.2
    simpa [CircleSobolev.coeff_derivative] using h0
  have hq_sm_lift : ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ ↦
      liftPeriodicContinuous (slCoeffQ (smoothWave c)) hprops.2.2.2.2.2.2.2.2.1
        hprops.2.2.2.2.2.2.2.2.2.2.1.continuous (x : AddCircle (2 * Real.pi)) := by
    simpa [Function.comp_def] using
      Complex.ofRealCLM.contDiff.comp hprops.2.2.2.2.2.2.2.2.2.2.1
  have hd0_p : CircleSobolev.derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num)
      (smoothMulOp (slCoeffP c (smoothWave c)) hprops.2.2.2.1 hprops.2.2.2.2.2.1.continuous
        (CircleSobolev.derivative (2 * Real.pi) (show (1 : ℝ) + 1 ≤ 2 by norm_num)
          (sobolevOfSmoothPeriodic₂ f hf hsm))) =
      CircleSobolev.ofContinuousMap (2 * Real.pi)
        (liftPeriodicContinuous (deriv (fun t ↦ slCoeffP c (smoothWave c) t * deriv f t))
          (periodic_deriv_two_pi
            (periodic_mul_two_pi hprops.2.2.2.1 (periodic_deriv_two_pi hf)))
          (contDiff_top_deriv (hprops.2.2.2.2.2.1.mul (contDiff_top_deriv hsm))).continuous) := by
    rw [h2_der, hmul₁ hprops.2.2.2.1 hprops.2.2.2.2.2.1 (periodic_deriv_two_pi hf)
      (contDiff_top_deriv hsm)]
    exact derivative_sobolevOfSmoothPeriodic₁ _ _ _
  have hq_term : smoothMulOp (slCoeffQ (smoothWave c)) hprops.2.2.2.2.2.2.2.2.1
      hprops.2.2.2.2.2.2.2.2.2.2.1.continuous
      (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
        (sobolevOfSmoothPeriodic₂ f hf hsm)) =
      CircleSobolev.ofContinuousMap (2 * Real.pi)
        (liftPeriodicContinuous (fun t ↦ slCoeffQ (smoothWave c) t * f t)
          (periodic_mul_two_pi hprops.2.2.2.2.2.2.2.2.1 hf)
          (hprops.2.2.2.2.2.2.2.2.2.2.1.mul hsm).continuous) := by
    rw [← CircleSobolev.inclusion_inclusion (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (1 : ℝ) ≤ 2), h2.1, smoothMulOp_def,
      ← CircleSobolev.inclusion_mulFourierSeries (by norm_num : (0 : ℝ) ≤ 1)
        (CircleSobolev.summable_weight_mul_norm_fourierCoeff_of_contDiff hq_sm_lift |1|)
        (CircleSobolev.summable_weight_mul_norm_fourierCoeff_of_contDiff hq_sm_lift |0|),
      ← smoothMulOp_def,
      hmul₁ hprops.2.2.2.2.2.2.2.2.1 hprops.2.2.2.2.2.2.2.2.2.2.1 hf hsm,
      ← CircleSobolev.ofContinuousMap_toContinuousMap (2 * Real.pi)
        (by norm_num : (1 : ℝ) / 2 < 1),
      toContinuousMap_sobolevOfSmoothPeriodic₁ (fun t ↦ slCoeffQ (smoothWave c) t * f t)
        (periodic_mul_two_pi hprops.2.2.2.2.2.2.2.2.1 hf)
        (hprops.2.2.2.2.2.2.2.2.2.2.1.mul hsm)]
  have hsl_def : slSobolevOp hc (sobolevOfSmoothPeriodic₂ f hf hsm) =
      -(CircleSobolev.derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num)
        (smoothMulOp (slCoeffP c (smoothWave c)) hprops.2.2.2.1 hprops.2.2.2.2.2.1.continuous
          (CircleSobolev.derivative (2 * Real.pi) (show (1 : ℝ) + 1 ≤ 2 by norm_num)
            (sobolevOfSmoothPeriodic₂ f hf hsm)))) +
        smoothMulOp (slCoeffQ (smoothWave c)) hprops.2.2.2.2.2.2.2.2.1
          hprops.2.2.2.2.2.2.2.2.2.2.1.continuous
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
            (sobolevOfSmoothPeriodic₂ f hf hsm)) := by
    refine CircleSobolev.ext (funext fun n ↦ ?_)
    have h0 := congrArg (fun a : CircleSobolev 0 ℂ ↦ a.coeff n)
      (slSobolevOp_def hc (sobolevOfSmoothPeriodic₂ f hf hsm))
    simpa [CircleSobolev.coeff_add, CircleSobolev.coeff_neg,
      CircleSobolev.coeff_derivative] using h0
  rw [hsl_def, hd0_p, hq_term,
    ← CircleSobolev.ofContinuousMap_toContinuousMap (2 * Real.pi)
      (by norm_num : (1 : ℝ) / 2 < 1),
    toContinuousMap_sobolevOfSmoothPeriodic₁ (linOp c (smoothWave c) f) hL_per hL_sm]
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  simp only [CircleSobolev.coeff_add, CircleSobolev.coeff_neg, Pi.add_apply, Pi.neg_apply,
    CircleSobolev.coeff_ofContinuousMap]
  rw [fourierCoeff_eq_intervalIntegral _ n (-Real.pi),
    fourierCoeff_eq_intervalIntegral _ n (-Real.pi),
    fourierCoeff_eq_intervalIntegral _ n (-Real.pi),
    show -Real.pi + 2 * Real.pi = Real.pi by ring]
  have h1c : Continuous fun x : ℝ ↦ fourier (-n) (x : AddCircle (2 * Real.pi)) •
      liftPeriodicContinuous (deriv (fun t ↦ slCoeffP c (smoothWave c) t * deriv f t))
        (periodic_deriv_two_pi
          (periodic_mul_two_pi hprops.2.2.2.1 (periodic_deriv_two_pi hf)))
        (contDiff_top_deriv (hprops.2.2.2.2.2.1.mul (contDiff_top_deriv hsm))).continuous
        (x : AddCircle (2 * Real.pi)) :=
    ((fourier (-n)).continuous.comp (AddCircle.continuous_mk' _)).smul
      ((ContinuousMap.continuous _).comp (AddCircle.continuous_mk' _))
  have h2c : Continuous fun x : ℝ ↦ fourier (-n) (x : AddCircle (2 * Real.pi)) •
      liftPeriodicContinuous (fun t ↦ slCoeffQ (smoothWave c) t * f t)
        (periodic_mul_two_pi hprops.2.2.2.2.2.2.2.2.1 hf)
        (hprops.2.2.2.2.2.2.2.2.2.2.1.mul hsm).continuous (x : AddCircle (2 * Real.pi)) :=
    ((fourier (-n)).continuous.comp (AddCircle.continuous_mk' _)).smul
      ((ContinuousMap.continuous _).comp (AddCircle.continuous_mk' _))
  rw [← smul_neg, ← smul_add, ← intervalIntegral.integral_neg]
  have h1c_neg : Continuous fun x : ℝ ↦ -(fourier (-n) (x : AddCircle (2 * Real.pi)) •
      liftPeriodicContinuous (deriv (fun t ↦ slCoeffP c (smoothWave c) t * deriv f t))
        (periodic_deriv_two_pi
          (periodic_mul_two_pi hprops.2.2.2.1 (periodic_deriv_two_pi hf)))
        (contDiff_top_deriv (hprops.2.2.2.2.2.1.mul (contDiff_top_deriv hsm))).continuous
        (x : AddCircle (2 * Real.pi))) := h1c.neg
  rw [← intervalIntegral.integral_add
    (h1c_neg.intervalIntegrable (-Real.pi) Real.pi)
    (h2c.intervalIntegrable (-Real.pi) Real.pi)]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp only [liftPeriodicContinuous_coe, smul_eq_mul, linOp_eq_slOp]
  push_cast; ring

/-- The translation mode $\eta'$ lies in the kernel of `slSobolevOp hc`:
$\mathcal{L}_{\mathrm{sob}}(\eta') = 0$. -/
theorem slSobolevOp_sobolevEtaDeriv {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    slSobolevOp hc (sobolevEtaDeriv hc) = 0 := by
  rw [sobolevEtaDeriv_def, slSobolevOp_sobolevOfSmoothPeriodic₂ hc]
  have hzero : (fun u ↦ linOp c (smoothWave c) (deriv (smoothWave c)) u) = fun _ ↦ 0 :=
    funext (linOp_deriv_smoothWave_eq_zero hc)
  have h0 : sobolevOfSmoothPeriodic₁ (linOp c (smoothWave c) (deriv (smoothWave c)))
      (periodic_eq_zero_two_pi hzero) (by simp only [hzero]; exact contDiff_const) = 0 := by
    apply CircleSobolev.toContinuousMap_injective (2 * Real.pi) (by norm_num : (1 : ℝ) / 2 < 1)
    ext x
    induction x using QuotientAddGroup.induction_on with
    | H u =>
      rw [toContinuousMap_sobolevOfSmoothPeriodic₁ _ (periodic_eq_zero_two_pi hzero) _,
        map_zero, ContinuousMap.coe_zero, Pi.zero_apply, liftPeriodicContinuous_coe,
        linOp_deriv_smoothWave_eq_zero hc u, Complex.ofReal_zero]
  rw [show sobolevOfSmoothPeriodic₁ (linOp c (smoothWave c) (deriv (smoothWave c))) _ _ = 0 from h0,
    map_zero]

/-- Periodic antiderivative identity $\Pi_0 \partial_u^{-1} \Pi_0 \eta'' = \eta'$. -/
theorem invDerivZeroMean_sobolevEtaDeriv2 {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ (0 : ℝ) + 1)
      (invDerivZeroMean (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
        (sobolevEtaDeriv2 hc))) =
      CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (sobolevEtaDeriv hc) := by
  have hd : CircleSobolev.derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num)
      (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (sobolevEtaDeriv hc)) =
      CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (sobolevEtaDeriv2 hc) := by
    rw [CircleSobolev.derivative_inclusion, sobolevEtaDeriv_def, sobolevEtaDeriv2_def]
    refine CircleSobolev.ext (funext fun n ↦ ?_)
    have h0 := congrArg (fun a : CircleSobolev 1 ℂ ↦ a.coeff n)
      (sobolevOfSmoothPeriodic₂_props (deriv (smoothWave c)) (deriv_smoothWave_props hc).1
        (deriv_smoothWave_props hc).2.2.1).2
    simp only [CircleSobolev.coeff_derivative] at h0
    simpa [CircleSobolev.coeff_derivative, CircleSobolev.coeff_inclusion] using h0
  have hcoeff0 : (sobolevEtaDeriv hc).coeff 0 = 0 := by
    have h0 :=
      ((sobolevConstrainedSpace_iff hc _).mp (sobolevConstrainedSpace_sobolevEtaDeriv hc)).1
    simpa [CircleSobolev.coeff_inclusion] using h0
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  rw [CircleSobolev.coeff_inclusion, coeff_invDerivZeroMean, ← hd, CircleSobolev.coeff_derivative,
    CircleSobolev.coeff_inclusion, smul_eq_mul]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hcoeff0]
  · have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    have hin : (Complex.I * (n : ℂ)) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn)
    simp only [hn, ↓reduceIte]
    have hfac : (Complex.I * (n : ℂ))⁻¹ *
        (2 * Real.pi * Complex.I * (n : ℂ) / ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      push_cast; field_simp [hpi, hin]
    rw [← mul_assoc, hfac, one_mul]

/-- Hermitian symmetry of `slSobolevOp hc` on $H^2_{\mathrm{per}}(\mathbb{T})$:
$\langle \mathcal{L} u, v \rangle = \overline{\langle \mathcal{L} v, u \rangle}$. -/
theorem fourierPairing_slSobolevOp_symm {c : ℝ} (hc : c ∈ Ioo 1 cStar)
    (u v : CircleSobolev 2 ℂ) :
    fourierPairing (slSobolevOp hc u) (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 2) v) =
      starRingEnd ℂ (fourierPairing (slSobolevOp hc v)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 2) u)) := by
  have hre : ∀ a b : CircleSobolev 2 ℂ,
      (fourierPairing (slSobolevOp hc a)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 2) b)).re =
      (fourierPairing (slSobolevOp hc b)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 2) a)).re := fun a b ↦ by
    have hsh : ∀ x y : CircleSobolev 2 ℂ,
        (fourierPairing (slSobolevOp hc x)
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 2) y)).re =
        slEnergyPairing hc (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) x)
          (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) y) -
        slShiftMu hc * (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) x)
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 2) y)).re := fun x y ↦ by
      rw [slEnergyPairing_inclusion, shiftedSlSobolevOp_def, fourierPairing_add_left,
        fourierPairing_smul_left, Complex.add_re, Complex.re_ofReal_mul]
      simp
    rw [hsh a b, hsh b a, H1EnergySpace.pairing_symm]
    congr 2
    rw [fourierPairing_zero_eq_inner (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) a)
        (b' := CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) b)
        fun n ↦ by simp [CircleSobolev.coeff_inclusion],
      fourierPairing_zero_eq_inner (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) b)
        (b' := CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) a)
        fun n ↦ by simp [CircleSobolev.coeff_inclusion]]
    have hpi : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
    rw [hpi, Complex.re_ofReal_mul, Complex.re_ofReal_mul, ← inner_conj_symm, Complex.conj_re]
  have him_eq : (fourierPairing (slSobolevOp hc u)
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 2) v)).im =
      -(fourierPairing (slSobolevOp hc v)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 2) u)).im := by
    have hI := hre u (Complex.I • v)
    rw [map_smul, fourierPairing_csmul_right, map_smul, fourierPairing_csmul_left,
      Complex.conj_I, neg_mul, Complex.neg_re, Complex.I_mul_re, Complex.I_mul_re] at hI
    linarith
  exact Complex.ext (hre u v) (by simp [him_eq])

/-! ### Quadratic Form $\mathcal{Q}(u) = \langle \mathcal{L} u, u \rangle$ -/

/-- $H^1_{\mathrm{per}}(\mathbb{T})$ energy quadratic form extending
$\langle \mathcal{L} u, u \rangle$ via the shifted Gårding pairing `slEnergyPairing`. -/
@[expose] noncomputable def slSobolevQuadForm {c : ℝ} (hc : c ∈ Ioo 1 cStar)
    (u : CircleSobolev 1 ℂ) : ℝ :=
  slEnergyPairing hc u u -
    slShiftMu hc *
      (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) u)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) u)).re

theorem slSobolevQuadForm_def {c : ℝ} (hc : c ∈ Ioo 1 cStar) (u : CircleSobolev 1 ℂ) :
    slSobolevQuadForm hc u =
      slEnergyPairing hc u u -
        slShiftMu hc *
          (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) u)
            (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) u)).re := rfl

theorem slSobolevQuadForm_inclusion {c : ℝ} (hc : c ∈ Ioo 1 cStar) (u : CircleSobolev 2 ℂ) :
    slSobolevQuadForm hc (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u) =
      (fourierPairing (slSobolevOp hc u)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 2) u)).re := by
  rw [slSobolevQuadForm_def, slEnergyPairing_inclusion, shiftedSlSobolevOp_def,
    fourierPairing_add_left, fourierPairing_smul_left, Complex.add_re, Complex.re_ofReal_mul]
  have h1 : fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u)
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u)) =
      fourierPairing
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
          (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
          (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u)) := by
    simp only [fourierPairing_def, CircleSobolev.coeff_inclusion]
  have h2 : fourierPairing (slSobolevOp hc u)
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u)) =
      fourierPairing (slSobolevOp hc u)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 2) u) := by
    simp only [fourierPairing_def, CircleSobolev.coeff_inclusion]
  rw [h1, h2]
  ring

theorem slSobolevQuadForm_eq_slQuadForm {c : ℝ} (hc : c ∈ Ioo 1 cStar)
    (f : ℝ → ℝ) (hf : Function.Periodic f (2 * Real.pi)) (hsm : ContDiff ℝ (⊤ : ℕ∞) f) :
    slSobolevQuadForm hc (sobolevOfSmoothPeriodic₁ f hf hsm) =
      slQuadForm (slCoeffP c (smoothWave c)) (slCoeffQ (smoothWave c)) f := by
  have h2 := (sobolevOfSmoothPeriodic₂_props f hf hsm).1
  rw [← h2, slSobolevQuadForm_inclusion, slSobolevOp_sobolevOfSmoothPeriodic₂ hc]
  have hinc : CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 2)
      (sobolevOfSmoothPeriodic₂ f hf hsm) =
      CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
          (sobolevOfSmoothPeriodic₂ f hf hsm)) :=
    (CircleSobolev.inclusion_inclusion _ _ _).symm
  rw [hinc, h2, re_fourierPairing_eq_l2InnerPer (sobolevOfSmoothPeriodic₁_props _ _ _).2.2.2
    (sobolevOfSmoothPeriodic₁_props f hf hsm).2.2.2,
    (sobolevOfSmoothPeriodic₁_props _ _ _).2.2.1,
    (sobolevOfSmoothPeriodic₁_props f hf hsm).2.2.1]
  have hprops := smoothWave_sl_coeff_props hc
  exact l2Inner_linOp_self_eq_slQuadForm hprops.1 hf (hprops.2.2.1.of_le (by norm_num))
    (hsm.of_le (by norm_num))

/-- Continuous symmetric $\mathbb{R}$-bilinear form on `H1EnergySpace hc` associated with
`slSobolevQuadForm`. -/
@[expose] noncomputable def slQuadBilin {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    H1EnergySpace hc →L[ℝ] H1EnergySpace hc →L[ℝ] ℝ :=
  let E := H1EnergySpace.toSobolevEquiv hc
  let inc0 : CircleSobolev 1 ℂ →L[ℝ] CircleSobolev 0 ℂ :=
    (CircleSobolev.inclusion (E := ℂ) (by norm_num : (0 : ℝ) ≤ 1)).restrictScalars ℝ
  let incN : CircleSobolev 1 ℂ →L[ℝ] CircleSobolev (-0) ℂ :=
    (CircleSobolev.inclusion (E := ℂ) (by norm_num : -(0 : ℝ) ≤ 1)).restrictScalars ℝ
  let B₀ : H1EnergySpace hc →ₗ[ℝ] H1EnergySpace hc →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦
        { toFun := fun v ↦ ⟪u, v⟫_ℝ -
            slShiftMu hc * (fourierPairing (inc0 u.toSobolev) (incN v.toSobolev)).re
          map_add' := fun v₁ v₂ ↦ by
            simp only [H1EnergySpace.toSobolev_add, map_add, fourierPairing_add_right,
              Complex.add_re, inner_add_right]
            ring
          map_smul' := fun r v ↦ by
            simp only [H1EnergySpace.toSobolev_smul, ContinuousLinearMap.map_smul_of_tower,
              fourierPairing_smul_right, Complex.re_ofReal_mul, inner_smul_right,
              RingHom.id_apply, smul_eq_mul]
            ring }
      map_add' := fun u₁ u₂ ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          H1EnergySpace.toSobolev_add, map_add, fourierPairing_add_left, Complex.add_re,
          inner_add_left]
        ring
      map_smul' := fun r u ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          H1EnergySpace.toSobolev_smul, ContinuousLinearMap.map_smul_of_tower,
          fourierPairing_smul_left, Complex.re_ofReal_mul, inner_smul_left, starRingEnd_apply,
          star_trivial, RingHom.id_apply, smul_eq_mul]
        ring }
  B₀.mkContinuous₂ (1 + slShiftMu hc * (2 * Real.pi) *
      ‖(E : H1EnergySpace hc →L[ℝ] CircleSobolev 1 ℂ)‖ ^ 2) fun u v ↦ by
    have hcs := abs_real_inner_le_norm u v
    have hnorm : |(fourierPairing (inc0 u.toSobolev) (incN v.toSobolev)).re| ≤
        (2 * Real.pi) * ‖(E : H1EnergySpace hc →L[ℝ] CircleSobolev 1 ℂ)‖ ^ 2 * ‖u‖ * ‖v‖ := by
      have heq := fourierPairing_re_eq_inner (inc0 u.toSobolev) v.toSobolev
      have hinc_eq : CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) v.toSobolev =
          incN v.toSobolev := rfl
      rw [hinc_eq] at heq
      have hcs2 := norm_inner_le_norm (𝕜 := ℂ) (inc0 v.toSobolev) (inc0 u.toSobolev)
      have hre2 : |(inner ℂ (inc0 v.toSobolev) (inc0 u.toSobolev)).re| ≤
          ‖inner ℂ (inc0 v.toSobolev) (inc0 u.toSobolev)‖ := Complex.abs_re_le_norm _
      have hu1 : ‖inc0 u.toSobolev‖ ≤
          ‖(E : H1EnergySpace hc →L[ℝ] CircleSobolev 1 ℂ)‖ * ‖u‖ :=
        (CircleSobolev.norm_inclusion_le _ _).trans
          ((E : H1EnergySpace hc →L[ℝ] CircleSobolev 1 ℂ).le_opNorm u)
      have hv1 : ‖inc0 v.toSobolev‖ ≤
          ‖(E : H1EnergySpace hc →L[ℝ] CircleSobolev 1 ℂ)‖ * ‖v‖ :=
        (CircleSobolev.norm_inclusion_le _ _).trans
          ((E : H1EnergySpace hc →L[ℝ] CircleSobolev 1 ℂ).le_opNorm v)
      rw [heq, abs_mul, abs_of_pos Real.two_pi_pos]
      calc (2 * Real.pi) * |(inner ℂ (inc0 v.toSobolev) (inc0 u.toSobolev)).re|
          ≤ (2 * Real.pi) * (‖inc0 v.toSobolev‖ * ‖inc0 u.toSobolev‖) := by
            gcongr; exact hre2.trans hcs2
        _ ≤ (2 * Real.pi) *
              ((‖(E : H1EnergySpace hc →L[ℝ] CircleSobolev 1 ℂ)‖ * ‖v‖) *
               (‖(E : H1EnergySpace hc →L[ℝ] CircleSobolev 1 ℂ)‖ * ‖u‖)) := by gcongr
        _ = (2 * Real.pi) * ‖(E : H1EnergySpace hc →L[ℝ] CircleSobolev 1 ℂ)‖ ^ 2 *
              ‖u‖ * ‖v‖ := by ring
    change |⟪u, v⟫_ℝ - slShiftMu hc * (fourierPairing (inc0 u.toSobolev) (incN v.toSobolev)).re| ≤ _
    calc |⟪u, v⟫_ℝ - slShiftMu hc * (fourierPairing (inc0 u.toSobolev) (incN v.toSobolev)).re|
        ≤ |⟪u, v⟫_ℝ| + |slShiftMu hc * (fourierPairing (inc0 u.toSobolev) (incN v.toSobolev)).re| :=
          abs_sub _ _
      _ ≤ ‖u‖ * ‖v‖ + slShiftMu hc * ((2 * Real.pi) *
            ‖(E : H1EnergySpace hc →L[ℝ] CircleSobolev 1 ℂ)‖ ^ 2 * ‖u‖ * ‖v‖) := by
          gcongr
          rw [abs_mul, abs_of_pos (slShiftMu_pos hc)]
          exact mul_le_mul_of_nonneg_left hnorm (slShiftMu_pos hc).le
      _ = (1 + slShiftMu hc * (2 * Real.pi) *
            ‖(E : H1EnergySpace hc →L[ℝ] CircleSobolev 1 ℂ)‖ ^ 2) * ‖u‖ * ‖v‖ := by ring

theorem slQuadBilin_symm {c : ℝ} (hc : c ∈ Ioo 1 cStar) (u v : H1EnergySpace hc) :
    slQuadBilin hc u v = slQuadBilin hc v u := by
  change ⟪u, v⟫_ℝ - slShiftMu hc *
      (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) u.toSobolev)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) v.toSobolev)).re =
    ⟪v, u⟫_ℝ - slShiftMu hc *
      (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) v.toSobolev)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) u.toSobolev)).re
  rw [real_inner_comm]
  congr 2
  rw [fourierPairing_zero_eq_inner (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) u.toSobolev)
      (b' := CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) v.toSobolev)
      fun n ↦ by simp [CircleSobolev.coeff_inclusion],
    fourierPairing_zero_eq_inner (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) v.toSobolev)
      (b' := CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) u.toSobolev)
      fun n ↦ by simp [CircleSobolev.coeff_inclusion]]
  have hpi : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  rw [hpi, Complex.re_ofReal_mul, Complex.re_ofReal_mul, ← inner_conj_symm, Complex.conj_re]

theorem slQuadBilin_apply_self {c : ℝ} (hc : c ∈ Ioo 1 cStar) (u : H1EnergySpace hc) :
    slQuadBilin hc u u = slSobolevQuadForm hc u.toSobolev := rfl

theorem slQuadBilin_domain_eq {c : ℝ} (hc : c ∈ Ioo 1 cStar)
    (u₂ : CircleSobolev 2 ℂ) (v : CircleSobolev 1 ℂ) :
    slQuadBilin hc ⟨CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u₂⟩ ⟨v⟩ =
      (fourierPairing (slSobolevOp hc u₂)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) v)).re := by
  change slEnergyPairing hc (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u₂) v -
      slShiftMu hc * (fourierPairing
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
          (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u₂))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) v)).re = _
  rw [slEnergyPairing_inclusion, shiftedSlSobolevOp_def, fourierPairing_add_left,
    fourierPairing_smul_left, Complex.add_re, Complex.re_ofReal_mul,
    CircleSobolev.inclusion_inclusion]
  ring

theorem continuous_slSobolevQuadForm {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    Continuous (slSobolevQuadForm hc) := by
  let E := H1EnergySpace.toSobolevEquiv hc
  have heq : slSobolevQuadForm hc =
      Function.uncurry (fun x y : H1EnergySpace hc ↦ slQuadBilin hc x y) ∘
        fun u ↦ (E.symm u, E.symm u) := by
    ext u
    change slSobolevQuadForm hc u = slQuadBilin hc (E.symm u) (E.symm u)
    rw [slQuadBilin_apply_self, show (E.symm u).toSobolev = u from E.apply_symm_apply u]
  rw [heq]
  exact (slQuadBilin hc).continuous₂.comp (E.symm.continuous.prodMk E.symm.continuous)

/-- Upper bound $\mathcal{Q}(u) \le M \|u\|_{H^1}^2$ for all $u \in H^1_{\mathrm{per}}(\mathbb{T})$.
-/
theorem slSobolevQuadForm_le {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    ∃ M > 0, ∀ u : CircleSobolev 1 ℂ, slSobolevQuadForm hc u ≤ M * ‖u‖ ^ 2 := by
  obtain ⟨_, c₂, _, hc₂, hb⟩ := slEnergyPairing_bounds hc
  refine ⟨c₂, hc₂, fun u ↦ ?_⟩
  rw [slSobolevQuadForm_def]
  have hnn : 0 ≤ (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) u)
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) u)).re := by
    rw [fourierPairing_zero_eq_inner (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) u)
        (b' := CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) u)
        fun n ↦ by simp [CircleSobolev.coeff_inclusion],
      show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul]
    have hre : 0 ≤ RCLike.re (inner ℂ
        (CircleSobolev.toLpₗᵢ (2 * Real.pi)
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) u))
        (CircleSobolev.toLpₗᵢ (2 * Real.pi)
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) u))) :=
      inner_self_nonneg
    exact mul_nonneg Real.two_pi_pos.le hre
  have h1 := mul_nonneg (slShiftMu_pos hc).le hnn
  linarith [(hb u).2]

private lemma slSobolevQuadForm_add_bilin {c : ℝ} (hc : c ∈ Ioo 1 cStar)
    (x y : CircleSobolev 1 ℂ) :
    slSobolevQuadForm hc (x + y) =
      slSobolevQuadForm hc x + 2 * slQuadBilin hc ⟨x⟩ ⟨y⟩ + slSobolevQuadForm hc y := by
  have h1 : slQuadBilin hc (⟨x⟩ + ⟨y⟩) (⟨x⟩ + ⟨y⟩) =
      slQuadBilin hc ⟨x⟩ ⟨x⟩ + slQuadBilin hc ⟨x⟩ ⟨y⟩ +
        (slQuadBilin hc ⟨y⟩ ⟨x⟩ + slQuadBilin hc ⟨y⟩ ⟨y⟩) := by
    simp only [map_add, add_apply]; ring
  rw [← slQuadBilin_apply_self hc ⟨x + y⟩,
    show (⟨x + y⟩ : H1EnergySpace hc) = ⟨x⟩ + ⟨y⟩ from rfl, h1,
    slQuadBilin_symm hc ⟨y⟩ ⟨x⟩, slQuadBilin_apply_self, slQuadBilin_apply_self]
  ring

/-- Invariance of `slSobolevQuadForm` under translation shifts along $\eta'$:
$\mathcal{Q}(u + a \eta') = \mathcal{Q}(u)$. -/
theorem slSobolevQuadForm_add_smul_etaDeriv {c : ℝ} (hc : c ∈ Ioo 1 cStar)
    (u : CircleSobolev 1 ℂ) (a : ℝ) :
    slSobolevQuadForm hc
        (u + a • CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (sobolevEtaDeriv hc)) =
      slSobolevQuadForm hc u := by
  set η'₁ : CircleSobolev 1 ℂ :=
    CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (sobolevEtaDeriv hc)
  have hzero : ∀ v : CircleSobolev 1 ℂ, slQuadBilin hc ⟨η'₁⟩ ⟨v⟩ = 0 := fun v ↦ by
    dsimp [η'₁]
    rw [slQuadBilin_domain_eq hc (sobolevEtaDeriv hc) v, slSobolevOp_sobolevEtaDeriv hc,
      fourierPairing_zero_left, Complex.zero_re]
  have ha0 : slSobolevQuadForm hc (a • η'₁) = 0 := by
    rw [← slQuadBilin_apply_self hc ⟨a • η'₁⟩,
      show (⟨a • η'₁⟩ : H1EnergySpace hc) = a • ⟨η'₁⟩ from rfl]
    simp [map_smul, smul_apply, hzero η'₁]
  rw [slSobolevQuadForm_add_bilin hc u (a • η'₁),
    show (⟨a • η'₁⟩ : H1EnergySpace hc) = a • ⟨η'₁⟩ from rfl,
    slQuadBilin_symm hc ⟨u⟩ (a • ⟨η'₁⟩), map_smul, smul_apply, smul_eq_mul, hzero u, ha0]
  ring

/-- Orthogonal real/imaginary decomposition of `slSobolevQuadForm` on complex elements of
$H^1_{\mathrm{per}}(\mathbb{T})$. -/
theorem slSobolevQuadForm_eq_real_add_imag {c : ℝ} (hc : c ∈ Ioo 1 cStar)
    (u : CircleSobolev 1 ℂ) :
    slSobolevQuadForm hc u =
      slSobolevQuadForm hc (realPartSobolev u) + slSobolevQuadForm hc (imagPartSobolev u) := by
  have hsplit := realPartSobolev_add_I_smul_imagPartSobolev u
  set uR := realPartSobolev u
  set uI := imagPartSobolev u
  have hcross : ∀ x y : CircleSobolev 1 ℂ, IsRealValued x → IsRealValued y →
      slEnergyPairing hc x (Complex.I • y) = 0 ∧
      (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) x)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (Complex.I • y))).re = 0 := by
    intro x y hx hy
    have hre_z : ∀ {a : CircleSobolev 0 ℂ} {b : CircleSobolev (-0) ℂ},
        IsRealValued a → IsRealValued b →
        (fourierPairing a (Complex.I • b)).re = 0 := fun {a b} ha hb ↦ by
      simp [fourierPairing_csmul_right, Complex.conj_I, fourierPairing_isRealValued ha hb]
    refine ⟨?_, ?_⟩
    · have hprops := smoothWave_sl_coeff_props hc
      rw [slEnergyPairing_def, Complex.add_re]
      have h1 : (fourierPairing
          (smoothMulOp (slCoeffP c (smoothWave c)) hprops.2.2.2.1 hprops.2.2.2.2.2.1.continuous
            (CircleSobolev.derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num) x))
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0) (CircleSobolev.derivative
            (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num) (Complex.I • y)))).re = 0 := by
        simp only [map_smul]
        exact hre_z
          (isRealValued_smoothMulOp hprops.2.2.2.1 hprops.2.2.2.2.2.1
            (isRealValued_derivative (by norm_num : (0 : ℝ) + 1 ≤ 1) hx))
          (isRealValued_inclusion _ (isRealValued_derivative (by norm_num : (0 : ℝ) + 1 ≤ 1) hy))
      have h2 : (fourierPairing
          (smoothMulOp (slCoeffQ (smoothWave c)) hprops.2.2.2.2.2.2.2.2.1
              hprops.2.2.2.2.2.2.2.2.2.2.1.continuous
            (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) x) +
            slShiftMu hc • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) x)
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
            (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (Complex.I • y)))).re = 0 := by
        simp only [map_smul]
        exact hre_z
          (isRealValued_add
            (isRealValued_smoothMulOp hprops.2.2.2.2.2.2.2.2.1 hprops.2.2.2.2.2.2.2.2.2.2.1
              (isRealValued_inclusion _ hx))
            (isRealValued_real_smul _ (isRealValued_inclusion _ hx)))
          (isRealValued_inclusion _ (isRealValued_inclusion _ hy))
      rw [h1, h2, add_zero]
    · rw [map_smul]
      exact hre_z (isRealValued_inclusion _ hx) (isRealValued_inclusion _ hy)
  have hquad_I : ∀ y : CircleSobolev 1 ℂ,
      slSobolevQuadForm hc (Complex.I • y) = slSobolevQuadForm hc y := fun y ↦ by
    have hpair_I : ∀ {s : ℝ} (a : CircleSobolev s ℂ) (b : CircleSobolev (-s) ℂ),
        fourierPairing (Complex.I • a) (Complex.I • b) = fourierPairing a b := fun {s} a b ↦ by
      rw [fourierPairing_csmul_right, fourierPairing_csmul_left, Complex.conj_I]
      calc -Complex.I * (Complex.I * fourierPairing a b)
          = -(Complex.I * Complex.I) * fourierPairing a b := by ring
        _ = fourierPairing a b := by rw [Complex.I_mul_I]; ring
    simp only [slSobolevQuadForm_def, slEnergyPairing_def, map_smul,
      smul_comm (slShiftMu hc) Complex.I, ← smul_add, hpair_I]
  have hbil_zero : slQuadBilin hc ⟨uR⟩ ⟨Complex.I • uI⟩ = 0 := by
    obtain ⟨h1, h2⟩ := hcross uR uI
      (isRealValued_realPartSobolev u) (isRealValued_imagPartSobolev u)
    change slEnergyPairing hc uR (Complex.I • uI) -
        slShiftMu hc * (fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) uR)
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (Complex.I • uI))).re = 0
    rw [h1, h2, mul_zero, sub_zero]
  rw [← hsplit, slSobolevQuadForm_add_bilin hc uR (Complex.I • uI), hbil_zero, hquad_I uI]
  ring

/-- The $L^2(\mathbb{T})$ pairing $\langle \mathcal{L} u, u \rangle$ is real for all
$u \in H^2_{\mathrm{per}}(\mathbb{T}; \mathbb{C})$. -/
theorem fourierPairing_slSobolevOp_self_eq_quadForm {c : ℝ} (hc : c ∈ Ioo 1 cStar)
    (u : CircleSobolev 2 ℂ) :
    fourierPairing (slSobolevOp hc u) (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 2) u) =
      (slSobolevQuadForm hc (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u) : ℂ) := by
  have him : (fourierPairing (slSobolevOp hc u)
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 2) u)).im = 0 := by
    rw [← Complex.conj_eq_iff_im, starRingEnd_apply]
    exact (fourierPairing_slSobolevOp_symm hc u u).symm
  rw [slSobolevQuadForm_inclusion]
  exact Complex.ext rfl (by simp [him])

end Papers.arxiv_2406_06722
