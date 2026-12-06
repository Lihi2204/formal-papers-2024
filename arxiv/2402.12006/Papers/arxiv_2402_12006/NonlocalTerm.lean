module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liejun Shen, Marco Squassina, Xiaoyu Zeng,
   "Infinitely many solutions for a class of fractional Schrodinger equations coupled with
   neutral scalar field", arXiv:2402.12006, https://arxiv.org/abs/2402.12006. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_12006.SpectralSplitting
public import PaperLib.Analysis.Sobolev.BesselKernel

import Mathlib.Analysis.Distribution.Sobolev
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# Neutral Scalar Field Reduction `φ_u` and Nonlocal Energy `Ψ`

This module formalizes the Riesz/Bessel reduction, quartic estimate Eq. (11),
differentiability, and Lemma 2.2(i) of Shen, Squassina, and Zeng
(`arXiv:2402.12006`, Section 2.1, lines 534–639):
- For fixed `u ∈ H^s(ℝ³)`, the coupling source `K(x) u(x)²` belongs to `L²(ℝ³)`, and
  `φ_u = G_{2t} * (K u²) ∈ L^{t,2}(ℝ³)` uniquely solves `(I - Δ)^t φ_u = K(x) u²` weakly.
- The nonlocal functional `Ψ(u) = ∫ K(x) φ_u(x) u(x)² dx = ‖φ_u‖_{L^{t,2}(ℝ³)}²` satisfies
  nonnegativity, strict positivity for nonzero `u`, quartic scaling `Ψ(θ u) = θ⁴ Ψ(u)`, the
  quartic bound Eq. (11), and continuous Fréchet differentiability `Ψ ∈ C¹(X, ℝ)` with
  `Ψ'(u)[ψ] = 4 ∫ K(x) φ_u(x) u(x) ψ(x) dx`.

## Main declarations

* `Papers.arxiv_2402_12006.phiOf`: unique solution `φ_u = G_{2t} * (K u²) ∈ Lt2 t` to
  `(I - Δ)^t φ_u = K u²`.
* `Papers.arxiv_2402_12006.besselInner_phiOf`: variational identity Eq. (10).
* `Papers.arxiv_2402_12006.nonlocalFunctional`: nonlocal quartic energy `Ψ(u)`.
* `Papers.arxiv_2402_12006.nonlocalDeriv`, `Papers.arxiv_2402_12006.nonlocalDerivCLM`:
  directional and Fréchet derivatives `Ψ'(u)`.
* `Papers.arxiv_2402_12006.exists_nonlocalFunctional_le_mul_pow`: quartic bound Eq. (11).
* `Papers.arxiv_2402_12006.nonlocalFunctional_nonneg`,
  `Papers.arxiv_2402_12006.nonlocalFunctional_smul`,
  `Papers.arxiv_2402_12006.eq_zero_of_nonlocalFunctional_eq_zero`: Lemma 2.2(i) and strict
  positivity.
* `Papers.arxiv_2402_12006.hasFDerivAt_nonlocalFunctional`,
  `Papers.arxiv_2402_12006.contDiff_nonlocalFunctional`: `C¹` Fréchet smoothness of `Ψ`.

## Source correspondence

* `LMX24.tex` (`\subsection{Formulation of problem}`, lines 534–639):
  * Lax–Milgram / Riesz representation Eq. (10) (lines 549–552): `phiOf`, `besselInner_phiOf`.
  * Bessel kernel convolution Eq. (4) (lines 293–298, 555): `phiOf_toLp_eq_convolution`.
  * Quartic estimate Eq. (11) (lines 565–569): `exists_nonlocalFunctional_le_mul_pow`.
  * Lemma 2.2(i) (lines 611–612): `nonlocalFunctional_nonneg`,
    `nonlocalFunctional_smul`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TemperedDistribution TopologicalSpace TauCeti
open scoped BesselPotentialSpace Convolution ENNReal FourierTransform InnerProductSpace
  Real SchwartzMap

namespace Papers.arxiv_2402_12006

/-! ### Weighted Quartic Hölder Estimates and Bessel Convolution -/

section CouplingEstimates

/-- Helper relating `(∫ f^p)^(1/p)` to `(eLpNorm f (ofReal p) volume).toReal` for a.e. nonnegative
`f ∈ L^p(ℝ³)`. -/
theorem integral_rpow_inv_eq_eLpNorm_toReal {f : R3 → ℝ} {p : ℝ} (hp : 0 < p)
    (hf_nn : 0 ≤ᵐ[volume] f) (hf : MemLp f (ENNReal.ofReal p) volume) :
    (∫ x : R3, f x ^ p) ^ (1 / p) = (eLpNorm f (ENNReal.ofReal p) volume).toReal := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hint : Integrable (fun x : R3 ↦ |f x| ^ p) volume := by
    simpa only [hp_toReal, Real.norm_eq_abs] using hf.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
  have heq : (eLpNorm f (ENNReal.ofReal p) volume) ^ p =
      ∫⁻ x : R3, ENNReal.ofReal (|f x| ^ p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
      hp_toReal, one_div, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  have hint_eq : (∫ x : R3, f x ^ p) = (eLpNorm f (ENNReal.ofReal p) volume).toReal ^ p := by
    have hcongr : (fun x : R3 ↦ f x ^ p) =ᵐ[volume] fun x : R3 ↦ |f x| ^ p := by
      filter_upwards [hf_nn] with x hx
      rw [abs_of_nonneg hx]
    rw [integral_congr_ae hcongr, ENNReal.toReal_rpow, heq,
      ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ by positivity),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity)]
  rw [hint_eq, ← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Hölder bound `∫ W w⁴ ≤ ‖W‖_{L^{weightExp s}} ‖w‖_{L^{2^*_s}}⁴` for nonnegative weights
`W ∈ L^{weightExp s}(ℝ³)` and `w ∈ H^s(ℝ³)`. -/
theorem integral_weight_mul_pow_four_le {s : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    {W : R3 → ℝ} (hW : MemLp W (ENNReal.ofReal (weightExp s)) volume)
    (hW_nn : 0 ≤ᵐ[volume] W) (w : Hs s) :
    Integrable (fun x : R3 ↦ W x * w.toLp x ^ 4) volume ∧
      ∫ x : R3, W x * w.toLp x ^ 4 ≤
        (eLpNorm W (ENNReal.ofReal (weightExp s)) volume).toReal *
          (eLpNorm w.toLp (ENNReal.ofReal (critExp s)) volume).toReal ^ 4 := by
  have hs_pos : 0 < s := by linarith
  have hN : 2 * s < Module.finrank ℝ R3 := by
    rw [finrank_euclideanSpace_fin]; norm_num; linarith
  have hw_crit : MemLp w.toLp (ENNReal.ofReal (critExp s)) volume := by
    rw [critExp_eq, ← PaperLib.RealFracSobolev.critExpENN_def]
    exact PaperLib.RealFracSobolev.memLp_critExp hs_pos hN w
  have hw4 : MemLp (fun x : R3 ↦ w.toLp x ^ 4) (ENNReal.ofReal (critExp s / 4)) volume := by
    have h4_pos : (0 : ℝ) < 4 := by norm_num
    have heq_exp : ENNReal.ofReal (critExp s) / 4 = ENNReal.ofReal (critExp s / 4) := by
      rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
      exact (ENNReal.ofReal_div_of_pos h4_pos).symm
    rw [← heq_exp]
    refine (hw_crit.norm_rpow_div 4).ae_eq (.of_forall fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofNat, Real.norm_eq_abs,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_mul, sq_abs]
  have hconj : (weightExp s)⁻¹ + (critExp s / 4)⁻¹ = 1 := by
    rw [inv_div, div_eq_mul_inv, mul_comm]
    simpa [mul_comm] using inv_weightExp_add_four_inv_critExp s
  have hhc_real : (weightExp s).HolderConjugate (critExp s / 4) :=
    Real.holderConjugate_iff.mpr ⟨by linarith [three_lt_weightExp hs₀ hs₁], hconj⟩
  have : ENNReal.HolderConjugate (ENNReal.ofReal (weightExp s))
      (ENNReal.ofReal (critExp s / 4)) := hhc_real.ennrealOfReal
  refine ⟨hW.integrable_mul hw4, ?_⟩
  have hhold := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hhc_real hW_nn
    (.of_forall fun x ↦ by positivity) hW hw4
  have hW_norm : (∫ x : R3, W x ^ weightExp s) ^ (1 / weightExp s) =
      (eLpNorm W (ENNReal.ofReal (weightExp s)) volume).toReal :=
    integral_rpow_inv_eq_eLpNorm_toReal (by linarith [three_lt_weightExp hs₀ hs₁]) hW_nn hW
  have hcrit_pos : 0 < critExp s := by linarith [four_lt_critExp hs₀ hs₁]
  have hw4_norm :
      (∫ x : R3, (w.toLp x ^ 4) ^ (critExp s / 4)) ^ (1 / (critExp s / 4)) =
        (eLpNorm w.toLp (ENNReal.ofReal (critExp s)) volume).toReal ^ 4 := by
    have heq_in : (fun x : R3 ↦ (w.toLp x ^ 4) ^ (critExp s / 4)) =
        fun x : R3 ↦ ‖w.toLp x‖ ^ critExp s := by
      ext x
      have h4eq : w.toLp x ^ 4 = ‖w.toLp x‖ ^ (4 : ℝ) := by
        rw [Real.norm_eq_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_mul, sq_abs]
      rw [h4eq, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; ring
    rw [heq_in, show (1 : ℝ) / (critExp s / 4) = (1 / critExp s) * 4 by ring,
      Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
      integral_rpow_inv_eq_eLpNorm_toReal hcrit_pos (.of_forall fun _ ↦ norm_nonneg _) hw_crit.norm,
      eLpNorm_norm _ (Lp.aestronglyMeasurable w.toLp),
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rwa [hW_norm, hw4_norm] at hhold

private lemma integrable_weight_mul_pow_four {s : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    {K : R3 → ℝ} (hK : HasCouplingWeight s K) (u : Hs s) :
    Integrable (fun x : R3 ↦ K x * u.toLp x ^ 4) volume :=
  (integral_weight_mul_pow_four_le hs₀ hs₁ hK.1 (hK.2.2.mono fun _ h ↦ h.le) u).1

/-- Quartic Sobolev bound `∫ K(x) w(x)⁴ dx ≤ C ‖w‖_{H^s}⁴` under `(H₂)`. -/
theorem exists_integral_weight_mul_pow_four_le {s : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    {K : R3 → ℝ} (hK : HasCouplingWeight s K) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : Hs s, ∫ x : R3, K x * w.toLp x ^ 4 ≤ C * ‖w‖ ^ 4 := by
  have hs_pos : 0 < s := by linarith
  have hN : 2 * s < Module.finrank ℝ R3 := by
    rw [finrank_euclideanSpace_fin]; norm_num; linarith
  obtain ⟨S, hS_pos, hS⟩ := PaperLib.RealFracSobolev.exists_eLpNorm_le_mul_norm (E := R3)
    hs_pos hN (by linarith [two_lt_critExp hs₀ hs₁] : (2 : ℝ) ≤ critExp s) le_rfl
  set M_K := (eLpNorm K (ENNReal.ofReal (weightExp s)) volume).toReal
  refine ⟨max (M_K * S ^ 4) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun w ↦ ?_⟩
  have h4 := (integral_weight_mul_pow_four_le hs₀ hs₁ hK.1
    (hK.2.2.mono fun _ h ↦ h.le) w).2
  have hw_le : (eLpNorm w.toLp (ENNReal.ofReal (critExp s)) volume).toReal ≤ S * ‖w‖ := by
    have h' := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (hS w)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hS_pos.le,
      ENNReal.toReal_ofReal (norm_nonneg w)] at h'
  calc ∫ x : R3, K x * w.toLp x ^ 4
      ≤ M_K * (eLpNorm w.toLp (ENNReal.ofReal (critExp s)) volume).toReal ^ 4 := h4
    _ ≤ M_K * (S * ‖w‖) ^ 4 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ ENNReal.toReal_nonneg hw_le 4) ENNReal.toReal_nonneg
    _ = (M_K * S ^ 4) * ‖w‖ ^ 4 := by ring
    _ ≤ max (M_K * S ^ 4) 1 * ‖w‖ ^ 4 :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (norm_nonneg w) 4)

private lemma memLp_two_sqrt_weight_mul_sq {s : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    {K : R3 → ℝ} (hK : HasCouplingWeight s K) (u : Hs s) :
    MemLp (fun x : R3 ↦ Real.sqrt (K x) * u.toLp x ^ 2) 2 volume := by
  have hint4 := integrable_weight_mul_pow_four hs₀ hs₁ hK u
  have hmeas : AEStronglyMeasurable (fun x : R3 ↦ Real.sqrt (K x) * u.toLp x ^ 2) volume :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable hK.2.1.aestronglyMeasurable).mul
      ((Lp.aestronglyMeasurable u.toLp).pow 2)
  rw [memLp_two_iff_integrable_sq hmeas]
  refine hint4.congr ?_
  filter_upwards [hK.2.2] with x hKp
  rw [mul_pow, Real.sq_sqrt hKp.le]
  ring

private lemma memLp_two_weight_mul_mul {s : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    {K : R3 → ℝ} (hK : HasCouplingWeight s K) (u v : Hs s) :
    MemLp (fun x : R3 ↦ K x * (u.toLp x * v.toLp x)) 2 volume := by
  have hK_inf : ∀ᵐ x ∂volume, |K x| ≤ (eLpNorm K ⊤ volume).toReal := by
    have hlt : eLpNorm K ⊤ volume < ⊤ := hK.2.1.eLpNorm_lt_top
    rw [eLpNorm_exponent_top] at hlt ⊢
    · filter_upwards [ae_le_eLpNormEssSup (f := K) (μ := volume)] with x hx
      simpa [Real.norm_eq_abs] using ENNReal.toReal_mono hlt.ne hx
    · exact hK.2.1.aestronglyMeasurable
    · exact hK.2.1.aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (fun x : R3 ↦ K x * (u.toLp x * v.toLp x)) volume :=
    hK.2.1.aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable u.toLp).mul (Lp.aestronglyMeasurable v.toLp))
  have hint_u := integrable_weight_mul_pow_four hs₀ hs₁ hK u
  have hint_v := integrable_weight_mul_pow_four hs₀ hs₁ hK v
  rw [memLp_two_iff_integrable_sq hmeas]
  refine (((hint_u.add hint_v).const_mul (1 / 2 : ℝ)).const_mul
      (eLpNorm K ⊤ volume).toReal).mono' (hmeas.pow 2) ?_
  filter_upwards [hK_inf, hK.2.2] with x hinf hKp
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hsq : u.toLp x ^ 2 * v.toLp x ^ 2 ≤ (1 / 2 : ℝ) * (u.toLp x ^ 4 + v.toLp x ^ 4) := by
    linarith [sq_nonneg (u.toLp x ^ 2 - v.toLp x ^ 2)]
  calc (K x * (u.toLp x * v.toLp x)) ^ 2
      = K x * (K x * (u.toLp x ^ 2 * v.toLp x ^ 2)) := by ring
    _ ≤ |K x| * (K x * (u.toLp x ^ 2 * v.toLp x ^ 2)) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hKp.le (by positivity))
    _ ≤ (eLpNorm K ⊤ volume).toReal * (K x * (u.toLp x ^ 2 * v.toLp x ^ 2)) :=
        mul_le_mul_of_nonneg_right hinf (mul_nonneg hKp.le (by positivity))
    _ ≤ (eLpNorm K ⊤ volume).toReal *
          (K x * ((1 / 2 : ℝ) * (u.toLp x ^ 4 + v.toLp x ^ 4))) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsq hKp.le) ENNReal.toReal_nonneg
    _ = (eLpNorm K ⊤ volume).toReal *
          ((1 / 2 : ℝ) * (K x * u.toLp x ^ 4 + K x * v.toLp x ^ 4)) := by ring

private def couplingBilinSourceLp {s : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    {K : R3 → ℝ} (hK : HasCouplingWeight s K) (u v : Hs s) :
    Lp ℝ 2 (volume : Measure R3) :=
  (memLp_two_weight_mul_mul hs₀ hs₁ hK u v).toLp _

private lemma couplingBilinSourceLp_ae {s : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    {K : R3 → ℝ} (hK : HasCouplingWeight s K) (u v : Hs s) :
    couplingBilinSourceLp hs₀ hs₁ hK u v =ᵐ[volume]
      fun x : R3 ↦ K x * (u.toLp x * v.toLp x) :=
  (memLp_two_weight_mul_mul hs₀ hs₁ hK u v).coeFn_toLp

/-- The coupling source term `K(x) u(x)²` as an element of `Lp ℝ 2 volume`. -/
@[nolint defsWithUnderscore]
def couplingSourceLp {s : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    {K : R3 → ℝ} (hK : HasCouplingWeight s K) (u : Hs s) :
    Lp ℝ 2 (volume : Measure R3) :=
  couplingBilinSourceLp hs₀ hs₁ hK u u

theorem couplingSourceLp_ae {s : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    {K : R3 → ℝ} (hK : HasCouplingWeight s K) (u : Hs s) :
    couplingSourceLp hs₀ hs₁ hK u =ᵐ[volume] fun x : R3 ↦ K x * u.toLp x ^ 2 := by
  filter_upwards [couplingBilinSourceLp_ae hs₀ hs₁ hK u u] with x hx
  change (couplingBilinSourceLp hs₀ hs₁ hK u u : R3 → ℝ) x = _
  rw [hx]; ring

/-- Injectivity of `besselNorm`: any element of `Lt2 t` with `besselNorm d = 0` is `0`. -/
theorem eq_zero_of_besselNorm_eq_zero {t : ℝ} {d : Lt2 t} (hd : besselNorm d = 0) :
    d = 0 := by
  rw [besselNorm_def, norm_eq_zero] at hd
  have hdist : (besselRescale d).toBessel.toDistr = 0 := by
    rw [hd, BesselPotentialSpace.toDistr_zero]
  rw [PaperLib.RealFracSobolev.toDistr_toBessel] at hdist
  have hdist' :
      Lp.toTemperedDistributionCLM ℂ (volume : Measure R3) 2
          (Complex.ofRealCLM.compLp (besselRescale d).toLp) =
        Lp.toTemperedDistributionCLM ℂ (volume : Measure R3) 2 0 := by
    change Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (besselRescale d).toLp) =
      Lp.toTemperedDistribution (0 : Lp ℂ 2 volume)
    rw [hdist, Lp.toTemperedDistribution_zero]
  have hlp0 : Complex.ofRealCLM.compLp (besselRescale d).toLp = 0 :=
    LinearMap.ker_eq_bot.mp
      (Lp.ker_toTemperedDistributionCLM_eq_bot (E := R3) (F := ℂ) (μ := volume) (p := 2)) hdist'
  have hres0 : besselRescale d = 0 := by
    refine PaperLib.RealFracSobolev.ext (Lp.ext ?_)
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure R3),
      Lp.coeFn_zero ℂ 2 (volume : Measure R3),
      Complex.ofRealCLM.coeFn_compLp (besselRescale d).toLp] with x hzR hzC hcomp
    have h0 : (Complex.ofRealCLM.compLp (besselRescale d).toLp : R3 → ℂ) x = 0 := by
      rw [hlp0, hzC, Pi.zero_apply]
    rw [hcomp, Complex.ofRealCLM_apply, Complex.ofReal_eq_zero] at h0
    rw [h0, PaperLib.RealFracSobolev.toLp_zero, hzR, Pi.zero_apply]
  exact eq_zero_of_besselRescale_eq_zero hres0

private lemma two_pi_pos' : (0 : ℝ) < 2 * π := by positivity

/-- The physical-space Bessel potential kernel `G_s(x) = (2π)^{-3} G_s^{TauCeti}((2π)^{-1} x)`
on `ℝ³`, matching Eq. (4) of `LMX24.tex` with Mathlib Fourier transform
`𝓕 (besselKernelPhys s) ξ = (1 + (2π‖ξ‖)²)^{-s/2}`. -/
@[expose, nolint defsWithUnderscore]
def besselKernelPhys (s : ℝ) (x : R3) : ℝ :=
  (2 * π) ^ (-3 : ℝ) * TauCeti.besselKernel s ((2 * π)⁻¹ • x)

theorem besselKernelPhys_def (s : ℝ) (x : R3) :
    besselKernelPhys s x = (2 * π) ^ (-3 : ℝ) * TauCeti.besselKernel s ((2 * π)⁻¹ • x) := rfl

theorem besselKernelPhys_nonneg {s : ℝ} (hs : 0 < s) (x : R3) :
    0 ≤ besselKernelPhys s x :=
  mul_nonneg (Real.rpow_pos_of_pos two_pi_pos' _).le (TauCeti.besselKernel_nonneg hs _)

theorem integrable_besselKernelPhys {s : ℝ} (hs : 0 < s) :
    Integrable (besselKernelPhys s : R3 → ℝ) volume :=
  ((TauCeti.integrable_besselKernel hs).comp_smul (inv_pos.mpr two_pi_pos').ne').const_mul _

theorem integral_besselKernelPhys {s : ℝ} (hs : 0 < s) :
    ∫ x : R3, besselKernelPhys s x = 1 := by
  simp_rw [besselKernelPhys_def]
  rw [integral_const_mul]
  have hcomp := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure R3))
    (TauCeti.besselKernel s : R3 → ℝ) (2 * π)⁻¹ (hR := (inv_pos.mpr two_pi_pos').le)
  rw [hcomp, finrank_euclideanSpace_fin, inv_pow, inv_inv, smul_eq_mul,
    TauCeti.integral_besselKernel hs, mul_one, ← Real.rpow_natCast (2 * π) 3,
    ← Real.rpow_add two_pi_pos']
  norm_num

theorem fourier_besselKernelPhys {s : ℝ} (hs : 0 < s) (ξ : R3) :
    𝓕 (fun x : R3 ↦ (besselKernelPhys s x : ℂ)) ξ =
      (((1 + (2 * π * ‖ξ‖) ^ 2) ^ (-s / 2) : ℝ) : ℂ) := by
  rw [Real.fourier_eq']
  have hcomp := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure R3))
    (fun y : R3 ↦ Complex.exp (↑(-2 * π * ⟪y, (2 * π) • ξ⟫_ℝ) * Complex.I) •
      (TauCeti.besselKernel s y : ℂ)) (2 * π)⁻¹ (hR := (inv_pos.mpr two_pi_pos').le)
  have heq : (fun x : R3 ↦ Complex.exp (↑(-2 * π * ⟪x, ξ⟫_ℝ) * Complex.I) •
      (besselKernelPhys s x : ℂ)) =
      fun x : R3 ↦ (((2 * π) ^ (-3 : ℝ) : ℝ) : ℂ) •
        (Complex.exp (↑(-2 * π * ⟪(2 * π)⁻¹ • x, (2 * π) • ξ⟫_ℝ) * Complex.I) •
          (TauCeti.besselKernel s ((2 * π)⁻¹ • x) : ℂ)) := by
    ext x
    have hinner : ⟪(2 * π)⁻¹ • x, (2 * π) • ξ⟫_ℝ = ⟪x, ξ⟫_ℝ := by
      rw [inner_smul_left, inner_smul_right, conj_trivial, ← mul_assoc,
        inv_mul_cancel₀ two_pi_pos'.ne', one_mul]
    simp only [hinner, besselKernelPhys_def, Complex.ofReal_mul, smul_eq_mul]
    ring
  have h1 : (2 * π) ^ (-3 : ℝ) * (2 * π) ^ (3 : ℕ) = 1 := by
    rw [← Real.rpow_natCast (2 * π) 3, ← Real.rpow_add two_pi_pos']
    norm_num
  rw [heq, integral_smul, hcomp, finrank_euclideanSpace_fin, inv_pow, inv_inv,
    Complex.real_smul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, h1, Complex.ofReal_one,
    one_mul, ← Real.fourier_eq', TauCeti.fourier_besselKernel hs, norm_smul,
    Real.norm_of_nonneg two_pi_pos'.le]

private lemma besselRescaleLp_convolutionLp_besselKernelPhys {s : ℝ} (hs : 0 < s)
    (g : Lp ℝ 2 (volume : Measure R3)) :
    besselRescaleLp (convolutionLp ENNReal.ofNat_ne_top (besselKernelPhys s) volume g) =
      convolutionLp ENNReal.ofNat_ne_top (TauCeti.besselKernel s) volume (besselRescaleLp g) := by
  refine Lp.ext ?_
  have hint_phys := integrable_besselKernelPhys hs
  have hint_tc : Integrable (TauCeti.besselKernel s : R3 → ℝ) volume :=
    TauCeti.integrable_besselKernel hs
  have hconv_phys := TauCeti.convolutionLp_ae_eq_convolution_coeFn
    ENNReal.ofNat_ne_top hint_phys g
  have hconv_tc := TauCeti.convolutionLp_ae_eq_convolution_coeFn
    ENNReal.ofNat_ne_top hint_tc (besselRescaleLp g)
  have hqmp : QuasiMeasurePreserving (fun x : R3 ↦ (2 * π) • x) (volume : Measure R3)
      (volume : Measure R3) := by
    refine ⟨(continuous_const_smul (2 * π)).measurable.aemeasurable, ?_⟩
    rw [Measure.map_addHaar_smul (volume : Measure R3) two_pi_pos'.ne']
    exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
  filter_upwards [coeFn_besselRescaleLp
      (convolutionLp ENNReal.ofNat_ne_top (besselKernelPhys s) volume g),
    hqmp.ae_eq_comp hconv_phys, hconv_tc] with x hres hphys htc
  simp only [Function.comp_apply] at hphys
  rw [hres, hphys, htc]
  change (2 * π) ^ (3 / 2 : ℝ) *
      ∫ y : R3, besselKernelPhys s y * g ((2 * π) • x - y) =
    ∫ z : R3, TauCeti.besselKernel s z * (besselRescaleLp g : R3 → ℝ) (x - z)
  have hcomp := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure R3))
    (fun z : R3 ↦ TauCeti.besselKernel s z * g ((2 * π) • (x - z))) (2 * π)⁻¹
    (hR := (inv_pos.mpr two_pi_pos').le)
  have heq_y : (fun y : R3 ↦ besselKernelPhys s y * g ((2 * π) • x - y)) =
      fun y : R3 ↦ (2 * π) ^ (-3 : ℝ) *
        (TauCeti.besselKernel s ((2 * π)⁻¹ • y) * g ((2 * π) • (x - (2 * π)⁻¹ • y))) := by
    ext y
    rw [besselKernelPhys_def, smul_sub, smul_smul, mul_inv_cancel₀ two_pi_pos'.ne', one_smul]
    ring
  rw [heq_y, integral_const_mul, hcomp, finrank_euclideanSpace_fin, inv_pow, inv_inv,
    smul_eq_mul, ← mul_assoc, ← mul_assoc,
    show (2 * π) ^ (3 / 2 : ℝ) * (2 * π) ^ (-3 : ℝ) * (2 * π) ^ (3 : ℕ) =
        (2 * π) ^ (3 / 2 : ℝ) by
      rw [mul_assoc, ← Real.rpow_natCast (2 * π) 3, ← Real.rpow_add two_pi_pos']
      norm_num,
    ← integral_const_mul]
  refine integral_congr_ae ?_
  have hmp : MeasurePreserving (fun z : R3 ↦ x - z) (volume : Measure R3) (volume : Measure R3) :=
    Measure.measurePreserving_sub_left volume x
  filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp (coeFn_besselRescaleLp g)] with z hz
  simp only [Function.comp_apply] at hz
  rw [hz]; ring

private def convolveBessel {t : ℝ} (ht₀ : 0 < t)
    (g : Lp ℝ 2 (volume : Measure R3)) : Lt2 t :=
  let convLp := convolutionLp ENNReal.ofNat_ne_top (besselKernelPhys (2 * t)) volume g
  have h2t : 0 < 2 * t := by positivity
  have hmem_res : MemSobolev (2 * t) 2 (Lp.toTemperedDistribution
      (Complex.ofRealCLM.compLp (besselRescaleLp convLp))) := by
    rw [besselRescaleLp_convolutionLp_besselKernelPhys h2t g]
    exact TauCeti.memSobolev_convolutionLp_besselKernel h2t ENNReal.ofNat_ne_top
      (besselRescaleLp g)
  have hmem2t : MemSobolev (2 * t) 2 (Lp.toTemperedDistribution
      (Complex.ofRealCLM.compLp convLp)) :=
    memSobolev_of_besselRescaleLp hmem_res
  ⟨convLp, hmem2t.mono (by linarith : t ≤ 2 * t)⟩

private lemma besselRescale_convolveBessel_toLp {t : ℝ} (ht₀ : 0 < t)
    (g : Lp ℝ 2 (volume : Measure R3)) :
    (besselRescale (convolveBessel ht₀ g)).toLp =
      convolutionLp ENNReal.ofNat_ne_top (TauCeti.besselKernel (2 * t)) volume
        (besselRescaleLp g) := by
  rw [besselRescale_toLp]
  exact besselRescaleLp_convolutionLp_besselKernelPhys (by positivity : 0 < 2 * t) g

private lemma besselInner_convolveBessel {t : ℝ} (ht₀ : 0 < t)
    (g : Lp ℝ 2 (volume : Measure R3)) (v : Lt2 t) :
    besselInner (convolveBessel ht₀ g) v = ∫ x : R3, g x * v.toLp x := by
  have h2t : 0 < 2 * t := by positivity
  have hdist2t :
      TemperedDistribution.besselPotential R3 ℂ (2 * t)
          (besselRescale (convolveBessel ht₀ g)).toBessel.toDistr =
        Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (besselRescaleLp g)) := by
    rw [PaperLib.RealFracSobolev.toDistr_toBessel, besselRescale_convolveBessel_toLp ht₀ g]
    exact TauCeti.besselPotential_toTemperedDistribution_ofReal_convolutionLp h2t
      ENNReal.ofNat_ne_top (besselRescaleLp g)
  have hfour_phi :
      (𝓕 (besselRescale (convolveBessel ht₀ g)).toBessel.toLp : Lp ℂ 2 volume) =ᵐ[volume]
        fun ξ : R3 ↦ (((1 + ‖ξ‖ ^ 2) ^ (t / 2) : ℝ) : ℂ) •
          (besselRescale (convolveBessel ht₀ g)).fourierLp ξ :=
    PaperLib.RealFracSobolev.fourier_toBessel_toLp_ae _
  have hfour_v :
      (𝓕 (besselRescale v).toBessel.toLp : Lp ℂ 2 volume) =ᵐ[volume]
        fun ξ : R3 ↦ (((1 + ‖ξ‖ ^ 2) ^ (t / 2) : ℝ) : ℂ) • (besselRescale v).fourierLp ξ :=
    PaperLib.RealFracSobolev.fourier_toBessel_toLp_ae (besselRescale v)
  have hfour_src :
      (𝓕 (Complex.ofRealCLM.compLp (besselRescaleLp g)) : Lp ℂ 2 volume) =ᵐ[volume]
        fun ξ : R3 ↦ (((1 + ‖ξ‖ ^ 2) ^ t : ℝ) : ℂ) •
          (besselRescale (convolveBessel ht₀ g)).fourierLp ξ := by
    set w : R3 → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ t : ℝ) : ℂ)
    have hw : w.HasTemperateGrowth := by fun_prop
    have hloc : LocallyIntegrable
        (fun ξ : R3 ↦ w ξ • (besselRescale (convolveBessel ht₀ g)).fourierLp ξ) volume :=
      ((Lp.memLp _).locallyIntegrable one_le_two).continuous_smul hw.1.continuous
    refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _ hloc fun ψ ↦ ?_
    have hd :
        ((𝓕 (Complex.ofRealCLM.compLp (besselRescaleLp g)) : Lp ℂ 2 volume) : 𝓢'(R3, ℂ)) =
        TemperedDistribution.smulLeftCLM ℂ w
          ((besselRescale (convolveBessel ht₀ g)).fourierLp : 𝓢'(R3, ℂ)) := by
      rw [← Lp.fourier_toTemperedDistribution_eq, ← hdist2t,
        TemperedDistribution.fourier_besselPotential_eq_smulLeftCLM_fourier_apply,
        PaperLib.RealFracSobolev.toDistr_toBessel, Lp.fourier_toTemperedDistribution_eq,
        ← PaperLib.RealFracSobolev.fourierLp_def]
      have hw_eq : (fun ξ : R3 ↦ (((1 + ‖ξ‖ ^ 2) ^ ((2 * t) / 2) : ℝ) : ℂ)) = w := by
        ext ξ; simp [w, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
      rw [hw_eq]
    rw [hd, Lp.smulLeftCLM_toTemperedDistribution_apply hw _ ψ]
  rw [besselInner_def]
  change (⟪(besselRescale (convolveBessel ht₀ g)).toBessel.toLp,
    (besselRescale v).toBessel.toLp⟫_ℂ).re = _
  rw [← Lp.inner_fourier_eq, L2.inner_def]
  change Complex.reCLM (∫ ξ : R3,
    ⟪(𝓕 (besselRescale (convolveBessel ht₀ g)).toBessel.toLp : Lp ℂ 2 volume) ξ,
      (𝓕 (besselRescale v).toBessel.toLp : Lp ℂ 2 volume) ξ⟫_ℂ) = _
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
  have h_lhs_rhs :
      (∫ ξ : R3, Complex.reCLM
        ⟪(𝓕 (besselRescale (convolveBessel ht₀ g)).toBessel.toLp : Lp ℂ 2 volume) ξ,
          (𝓕 (besselRescale v).toBessel.toLp : Lp ℂ 2 volume) ξ⟫_ℂ) =
      (∫ ξ : R3, Complex.reCLM
        ⟪(𝓕 (Complex.ofRealCLM.compLp (besselRescaleLp g)) : Lp ℂ 2 volume) ξ,
          (besselRescale v).fourierLp ξ⟫_ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [hfour_phi, hfour_v, hfour_src] with ξ h1 h2 h3
    rw [h1, h2, h3]
    simp only [Complex.reCLM_apply, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, Complex.re_ofReal_mul]
    have hpow : (1 + ‖ξ‖ ^ 2) ^ (t / 2) * (1 + ‖ξ‖ ^ 2) ^ (t / 2) = (1 + ‖ξ‖ ^ 2) ^ t := by
      rw [← Real.rpow_add (by positivity), add_halves]
    calc (1 + ‖ξ‖ ^ 2) ^ (t / 2) * ((1 + ‖ξ‖ ^ 2) ^ (t / 2) *
          (⟪(besselRescale (convolveBessel ht₀ g)).fourierLp ξ,
            (besselRescale v).fourierLp ξ⟫_ℂ).re)
        = ((1 + ‖ξ‖ ^ 2) ^ (t / 2) * (1 + ‖ξ‖ ^ 2) ^ (t / 2)) *
            (⟪(besselRescale (convolveBessel ht₀ g)).fourierLp ξ,
              (besselRescale v).fourierLp ξ⟫_ℂ).re := by ring
      _ = (1 + ‖ξ‖ ^ 2) ^ t *
            (⟪(besselRescale (convolveBessel ht₀ g)).fourierLp ξ,
              (besselRescale v).fourierLp ξ⟫_ℂ).re := by rw [hpow]
  rw [h_lhs_rhs, Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
  change (⟪𝓕 (Complex.ofRealCLM.compLp (besselRescaleLp g)),
    (besselRescale v).fourierLp⟫_ℂ).re = _
  rw [PaperLib.RealFracSobolev.fourierLp_def, Lp.inner_fourier_eq, L2.inner_def]
  change Complex.reCLM (∫ x : R3, _) = _
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
  have hres_int :
      (∫ x : R3, Complex.reCLM
        ⟪(Complex.ofRealCLM.compLp (besselRescaleLp g) : R3 → ℂ) x,
          (Complex.ofRealCLM.compLp (besselRescale v).toLp : R3 → ℂ) x⟫_ℂ) =
      ⟪besselRescaleLp g, besselRescaleLp v.toLp⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (besselRescaleLp g),
      Complex.ofRealCLM.coeFn_compLp (besselRescale v).toLp] with x h1 h2
    rw [h1, h2, besselRescale_toLp]
    simp only [Complex.reCLM_apply, Complex.ofRealCLM_apply, RCLike.inner_apply,
      Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re, conj_trivial]
  rw [hres_int, inner_besselRescaleLp, L2.inner_def]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma besselNorm_convolveBessel_le {t : ℝ} (ht₀ : 0 < t)
    (g : Lp ℝ 2 (volume : Measure R3)) :
    besselNorm (convolveBessel ht₀ g) ≤ ‖g‖ := by
  by_cases h0 : besselNorm (convolveBessel ht₀ g) = 0
  · rw [h0]; exact norm_nonneg g
  have hpos : 0 < besselNorm (convolveBessel ht₀ g) :=
    lt_of_le_of_ne (besselNorm_nonneg _) (Ne.symm h0)
  have hsq : besselNorm (convolveBessel ht₀ g) ^ 2 =
      ⟪g, (convolveBessel ht₀ g).toLp⟫_ℝ := by
    rw [← besselInner_self, besselInner_convolveBessel, L2.inner_def]
    refine integral_congr_ae (.of_forall fun x ↦ by simp [mul_comm])
  have hle : besselNorm (convolveBessel ht₀ g) ^ 2 ≤
      ‖g‖ * besselNorm (convolveBessel ht₀ g) := by
    have h2 := eLpNorm_two_le_besselNorm ht₀.le (convolveBessel ht₀ g)
    rw [← Lp.norm_def] at h2
    calc besselNorm (convolveBessel ht₀ g) ^ 2
        = ⟪g, (convolveBessel ht₀ g).toLp⟫_ℝ := hsq
      _ ≤ ‖g‖ * ‖(convolveBessel ht₀ g).toLp‖ := real_inner_le_norm _ _
      _ ≤ ‖g‖ * besselNorm (convolveBessel ht₀ g) :=
          mul_le_mul_of_nonneg_left h2 (norm_nonneg g)
  exact le_of_mul_le_mul_right (by simpa only [sq] using hle) hpos

private def convolveBesselCLM {t : ℝ} (ht₀ : 0 < t) :
    Lp ℝ 2 (volume : Measure R3) →L[ℝ] Lt2 t :=
  LinearMap.mkContinuous
    { toFun := convolveBessel ht₀
      map_add' := fun g₁ g₂ ↦ by
        let d := convolveBessel ht₀ (g₁ + g₂) - (convolveBessel ht₀ g₁ + convolveBessel ht₀ g₂)
        have hd_eq : convolveBessel ht₀ (g₁ + g₂) + (-1 : ℝ) • convolveBessel ht₀ g₁ +
            (-1 : ℝ) • convolveBessel ht₀ g₂ = d := by
          simp only [d, neg_one_smul]; abel
        have hd_lhs : besselInner (convolveBessel ht₀ (g₁ + g₂) +
            (-1 : ℝ) • convolveBessel ht₀ g₁ + (-1 : ℝ) • convolveBessel ht₀ g₂) d = 0 := by
          rw [besselInner_add_left, besselInner_add_left,
            besselInner_smul_left, besselInner_smul_left,
            besselInner_convolveBessel, besselInner_convolveBessel, besselInner_convolveBessel]
          have hint : ∫ x : R3, (g₁ + g₂) x * d.toLp x =
              (∫ x : R3, g₁ x * d.toLp x) + ∫ x : R3, g₂ x * d.toLp x := by
            have heq : (fun x : R3 ↦ (g₁ + g₂) x * d.toLp x) =ᵐ[volume]
                fun x : R3 ↦ g₁ x * d.toLp x + g₂ x * d.toLp x := by
              filter_upwards [Lp.coeFn_add g₁ g₂] with x hx
              simp only [hx, Pi.add_apply]; ring
            rw [integral_congr_ae heq]
            exact integral_add
              ((Lp.memLp g₁).integrable_mul (Lp.memLp d.toLp))
              ((Lp.memLp g₂).integrable_mul (Lp.memLp d.toLp))
          rw [hint]; ring
        have hd_in : besselInner d d = 0 := hd_eq ▸ hd_lhs
        rw [besselInner_self, sq_eq_zero_iff] at hd_in
        exact sub_eq_zero.mp (eq_zero_of_besselNorm_eq_zero hd_in)
      map_smul' := fun c g ↦ by
        let d := convolveBessel ht₀ (c • g) - c • convolveBessel ht₀ g
        have hd_eq : convolveBessel ht₀ (c • g) + (-c) • convolveBessel ht₀ g = d := by
          simp only [d, sub_eq_add_neg, neg_smul]
        have hd_lhs :
            besselInner (convolveBessel ht₀ (c • g) + (-c) • convolveBessel ht₀ g) d = 0 := by
          rw [besselInner_add_left, besselInner_smul_left,
            besselInner_convolveBessel, besselInner_convolveBessel]
          have hint : ∫ x : R3, (c • g) x * d.toLp x = c * ∫ x : R3, g x * d.toLp x := by
            rw [← integral_const_mul]
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_smul c g] with x hx
            simp only [hx, Pi.smul_apply, smul_eq_mul]; ring
          rw [hint]; ring
        have hd_in : besselInner d d = 0 := hd_eq ▸ hd_lhs
        rw [besselInner_self, sq_eq_zero_iff] at hd_in
        exact sub_eq_zero.mp (eq_zero_of_besselNorm_eq_zero hd_in) }
    (Real.sqrt 2)
    (fun g ↦ by
      have h1 := norm_le_sqrt_two_mul_besselNorm ht₀.le (convolveBessel ht₀ g)
      have h2 := besselNorm_convolveBessel_le ht₀ g
      calc ‖convolveBessel ht₀ g‖
          ≤ Real.sqrt 2 * besselNorm (convolveBessel ht₀ g) := h1
        _ ≤ Real.sqrt 2 * ‖g‖ :=
            mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))

/-- Convolution `φ_u = G_{2t} * (K u²)` in `Lt2 t` solving `(I - Δ)^t φ_u = K u²` weakly. -/
@[nolint defsWithUnderscore]
def phiOf {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t)
    {K : R3 → ℝ} (hK : HasCouplingWeight s K) (u : Hs s) : Lt2 t :=
  convolveBessel ht₀ (couplingSourceLp hs₀ hs₁ hK u)

theorem phiOf_toLp_eq_convolution {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t)
    {K : R3 → ℝ} (hK : HasCouplingWeight s K) (u : Hs s) :
    (phiOf hs₀ hs₁ ht₀ hK u).toLp =
      convolutionLp ENNReal.ofNat_ne_top
        (besselKernelPhys (2 * t)) (volume : Measure R3) (couplingSourceLp hs₀ hs₁ hK u) := by
  rfl

/-- Pointwise nonnegativity a.e. of `φ_u = G_{2t} * (K u²)`. -/
theorem phiOf_toLp_nonneg_ae {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t)
    {K : R3 → ℝ} (hK : HasCouplingWeight s K) (u : Hs s) :
    ∀ᵐ x ∂volume, 0 ≤ (phiOf hs₀ hs₁ ht₀ hK u).toLp x := by
  have hnonneg : (0 : Lp ℝ 2 volume) ≤ couplingSourceLp hs₀ hs₁ hK u := by
    rw [← Lp.coeFn_nonneg]
    filter_upwards [couplingSourceLp_ae hs₀ hs₁ hK u, hK.2.2] with x hcoe hKp
    simp only [Pi.zero_apply, hcoe]
    exact mul_nonneg hKp.le (sq_nonneg _)
  have hconv := TauCeti.convolutionLp_nonneg (μ := (volume : Measure R3)) ENNReal.ofNat_ne_top
    (ae_of_all _ (besselKernelPhys_nonneg (by positivity : 0 < 2 * t))) hnonneg
  rw [← Lp.coeFn_nonneg] at hconv
  rw [phiOf_toLp_eq_convolution]
  filter_upwards [hconv] with x hx
  simpa only [Pi.zero_apply] using hx

/-- Eq. (10): `(φ_u, v)_{L^{t,2}(ℝ³)} = ∫ K(x) u(x)² v(x) dx` for all
`v ∈ L^{t,2}(ℝ³)`. -/
theorem besselInner_phiOf {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t)
    {K : R3 → ℝ} (hK : HasCouplingWeight s K) (u : Hs s) (v : Lt2 t) :
    besselInner (phiOf hs₀ hs₁ ht₀ hK u) v =
      ∫ x : R3, K x * (u.toLp x ^ 2 * v.toLp x) := by
  rw [phiOf, besselInner_convolveBessel]
  refine integral_congr_ae ?_
  filter_upwards [couplingSourceLp_ae hs₀ hs₁ hK u] with x hx
  rw [hx]; ring

end CouplingEstimates

/-! ### Nonlocal Functional `Ψ`, Quartic Bound Eq. (11), and Lemma 2.2(i) -/

section NonlocalFunctional

/-- The nonlocal quartic energy `Ψ(u) = ∫ K(x) φ_u(x) u(x)² dx`. -/
@[nolint defsWithUnderscore]
def nonlocalFunctional {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t)
    {K : R3 → ℝ} (hK : HasCouplingWeight s K) (u : Hs s) : ℝ :=
  ∫ x : R3, K x * ((phiOf hs₀ hs₁ ht₀ hK u).toLp x * u.toLp x ^ 2)

/-- Definitional formula for `nonlocalFunctional`. -/
theorem nonlocalFunctional_def {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t)
    {K : R3 → ℝ} (hK : HasCouplingWeight s K) (u : Hs s) :
    nonlocalFunctional hs₀ hs₁ ht₀ hK u =
      ∫ x : R3, K x * ((phiOf hs₀ hs₁ ht₀ hK u).toLp x * u.toLp x ^ 2) := by
  rfl

/-- The directional derivative `Ψ'(u)[ψ] = 4 ∫ K(x) φ_u(x) u(x) ψ(x) dx`. -/
@[nolint defsWithUnderscore]
def nonlocalDeriv {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t)
    {K : R3 → ℝ} (hK : HasCouplingWeight s K) (u ψ : Hs s) : ℝ :=
  4 * ∫ x : R3, K x * ((phiOf hs₀ hs₁ ht₀ hK u).toLp x * (u.toLp x * ψ.toLp x))

/-- Definitional formula for `nonlocalDeriv`. -/
theorem nonlocalDeriv_def {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t)
    {K : R3 → ℝ} (hK : HasCouplingWeight s K) (u ψ : Hs s) :
    nonlocalDeriv hs₀ hs₁ ht₀ hK u ψ =
      4 * ∫ x : R3, K x * ((phiOf hs₀ hs₁ ht₀ hK u).toLp x * (u.toLp x * ψ.toLp x)) := by
  rfl

/-- Identity `Ψ(u) = ‖φ_u‖_{L^{t,2}(ℝ³)}²` from Eq. (10) with `v = φ_u`. -/
theorem nonlocalFunctional_eq_besselNorm_sq {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (ht₀ : 0 < t) {K : R3 → ℝ} (hK : HasCouplingWeight s K) (u : Hs s) :
    nonlocalFunctional hs₀ hs₁ ht₀ hK u = besselNorm (phiOf hs₀ hs₁ ht₀ hK u) ^ 2 := by
  rw [nonlocalFunctional, ← besselInner_self, besselInner_phiOf]
  refine integral_congr_ae (.of_forall fun x ↦ by ring)

/-- Lemma 2.2(i), part 1: `Ψ(u) ≥ 0` for every `u ∈ H^s(ℝ³)`. -/
theorem nonlocalFunctional_nonneg {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (ht₀ : 0 < t) {K : R3 → ℝ} (hK : HasCouplingWeight s K) (u : Hs s) :
    0 ≤ nonlocalFunctional hs₀ hs₁ ht₀ hK u := by
  rw [nonlocalFunctional_eq_besselNorm_sq]
  exact sq_nonneg _

/-- Strict positivity / definiteness of `Ψ`: if `Ψ(u) = 0`, then `u = 0`. -/
theorem eq_zero_of_nonlocalFunctional_eq_zero {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (ht₀ : 0 < t) {K : R3 → ℝ} (hK : HasCouplingWeight s K) {u : Hs s}
    (hu : nonlocalFunctional hs₀ hs₁ ht₀ hK u = 0) : u = 0 := by
  rw [nonlocalFunctional_eq_besselNorm_sq, sq_eq_zero_iff] at hu
  have hphi0 : phiOf hs₀ hs₁ ht₀ hK u = 0 := eq_zero_of_besselNorm_eq_zero hu
  have hres0 : besselRescale (phiOf hs₀ hs₁ ht₀ hK u) = 0 := by
    rw [hphi0, besselRescale_zero]
  have hdist2t := TauCeti.besselPotential_toTemperedDistribution_ofReal_convolutionLp
    (E := R3) (by positivity : 0 < 2 * t) ENNReal.ofNat_ne_top
    (besselRescaleLp (couplingSourceLp hs₀ hs₁ hK u))
  have hcomp0 : Complex.ofRealCLM.compLp (0 : Lp ℝ 2 (volume : Measure R3)) = 0 := by
    refine Lp.ext ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (0 : Lp ℝ 2 (volume : Measure R3)),
      Lp.coeFn_zero ℝ 2 (volume : Measure R3),
      Lp.coeFn_zero ℂ 2 (volume : Measure R3)] with x h1 h2 h3
    simp only [h1, h2, h3, Pi.zero_apply, Complex.ofRealCLM_apply, Complex.ofReal_zero]
  rw [← besselRescale_convolveBessel_toLp ht₀ (couplingSourceLp hs₀ hs₁ hK u),
    show convolveBessel ht₀ (couplingSourceLp hs₀ hs₁ hK u) = phiOf hs₀ hs₁ ht₀ hK u from rfl,
    hres0, PaperLib.RealFracSobolev.toLp_zero, hcomp0,
    Lp.toTemperedDistribution_zero, map_zero] at hdist2t
  have hdist2t' :
      Lp.toTemperedDistributionCLM ℂ (volume : Measure R3) 2
          (Complex.ofRealCLM.compLp (besselRescaleLp (couplingSourceLp hs₀ hs₁ hK u))) =
        Lp.toTemperedDistributionCLM ℂ (volume : Measure R3) 2 0 := by
    change Lp.toTemperedDistribution
        (Complex.ofRealCLM.compLp (besselRescaleLp (couplingSourceLp hs₀ hs₁ hK u))) =
      Lp.toTemperedDistribution (0 : Lp ℂ 2 volume)
    rw [Lp.toTemperedDistribution_zero]
    exact hdist2t.symm
  have hlp0_res : Complex.ofRealCLM.compLp (besselRescaleLp (couplingSourceLp hs₀ hs₁ hK u)) = 0 :=
    LinearMap.ker_eq_bot.mp
      (Lp.ker_toTemperedDistributionCLM_eq_bot (E := R3) (F := ℂ) (μ := volume) (p := 2))
      hdist2t'
  have hres_zero : besselRescaleLp (couplingSourceLp hs₀ hs₁ hK u) = 0 := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure R3),
      Lp.coeFn_zero ℂ 2 (volume : Measure R3),
      Complex.ofRealCLM.coeFn_compLp (besselRescaleLp (couplingSourceLp hs₀ hs₁ hK u))]
      with x hzR hzC hcomp
    have h0 : (Complex.ofRealCLM.compLp (besselRescaleLp (couplingSourceLp hs₀ hs₁ hK u)) :
        R3 → ℂ) x = 0 := by
      rw [hlp0_res, hzC, Pi.zero_apply]
    rw [hcomp, Complex.ofRealCLM_apply, Complex.ofReal_eq_zero] at h0
    rw [h0, hzR, Pi.zero_apply]
  have hlp0 : couplingSourceLp hs₀ hs₁ hK u = 0 := by
    have hnorm0 : ‖couplingSourceLp hs₀ hs₁ hK u‖ = 0 := by
      rw [← norm_besselRescaleLp, hres_zero, norm_zero]
    exact norm_eq_zero.mp hnorm0
  refine PaperLib.RealFracSobolev.ext (Lp.ext ?_)
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure R3),
    couplingSourceLp_ae hs₀ hs₁ hK u, hK.2.2] with x hzR hsrc hKp
  have h0 : (couplingSourceLp hs₀ hs₁ hK u : R3 → ℝ) x = 0 := by
    rw [hlp0, hzR, Pi.zero_apply]
  rw [hsrc] at h0
  have hsq0 : u.toLp x ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_left hKp.ne'
  rw [sq_eq_zero_iff.mp hsq0, PaperLib.RealFracSobolev.toLp_zero, hzR, Pi.zero_apply]

/-- Quadratic scaling `φ_{θ u} = θ² φ_u`. -/
theorem phiOf_smul {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t)
    {K : R3 → ℝ} (hK : HasCouplingWeight s K) (θ : ℝ) (u : Hs s) :
    phiOf hs₀ hs₁ ht₀ hK (θ • u) = (θ ^ 2) • phiOf hs₀ hs₁ ht₀ hK u := by
  let d := phiOf hs₀ hs₁ ht₀ hK (θ • u) - (θ ^ 2) • phiOf hs₀ hs₁ ht₀ hK u
  have hd_eq : phiOf hs₀ hs₁ ht₀ hK (θ • u) + (-(θ ^ 2)) • phiOf hs₀ hs₁ ht₀ hK u = d := by
    simp only [d, sub_eq_add_neg, neg_smul]
  have hd_lhs :
      besselInner (phiOf hs₀ hs₁ ht₀ hK (θ • u) + (-(θ ^ 2)) • phiOf hs₀ hs₁ ht₀ hK u) d = 0 := by
    rw [besselInner_add_left, besselInner_smul_left, besselInner_phiOf, besselInner_phiOf]
    have hint : (∫ x : R3, K x * ((θ • u).toLp x ^ 2 * d.toLp x)) =
        θ ^ 2 * ∫ x : R3, K x * (u.toLp x ^ 2 * d.toLp x) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul θ u.toLp] with x hx
      simp only [PaperLib.RealFracSobolev.toLp_smul, hx, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hint]; ring
  have hd_inner : besselInner d d = 0 := hd_eq ▸ hd_lhs
  rw [besselInner_self, sq_eq_zero_iff] at hd_inner
  exact sub_eq_zero.mp (eq_zero_of_besselNorm_eq_zero hd_inner)

/-- Lemma 2.2(i), part 2: quartic homogeneity `Ψ(θ u) = θ⁴ Ψ(u)`. -/
theorem nonlocalFunctional_smul {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t)
    {K : R3 → ℝ} (hK : HasCouplingWeight s K) (θ : ℝ) (u : Hs s) :
    nonlocalFunctional hs₀ hs₁ ht₀ hK (θ • u) =
      θ ^ 4 * nonlocalFunctional hs₀ hs₁ ht₀ hK u := by
  rw [nonlocalFunctional_eq_besselNorm_sq, phiOf_smul, besselNorm_smul,
    nonlocalFunctional_eq_besselNorm_sq, mul_pow, sq_abs]
  ring

end NonlocalFunctional

/-! ### Bilinear Convolution Operator, Quartic Bound Eq. (11), and Smoothness -/

section BilinearAndSmoothness

private lemma norm_couplingBilinSourceLp_le {s : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    {K : R3 → ℝ} (hK : HasCouplingWeight s K) (u v : Hs s) :
    ‖couplingBilinSourceLp hs₀ hs₁ hK u v‖ ^ 2 ≤
      (eLpNorm K ⊤ volume).toReal *
        (Real.sqrt (∫ x : R3, K x * u.toLp x ^ 4) *
          Real.sqrt (∫ x : R3, K x * v.toLp x ^ 4)) := by
  have hK_inf : ∀ᵐ x ∂volume, |K x| ≤ (eLpNorm K ⊤ volume).toReal := by
    have hlt : eLpNorm K ⊤ volume < ⊤ := hK.2.1.eLpNorm_lt_top
    rw [eLpNorm_exponent_top] at hlt ⊢
    · filter_upwards [ae_le_eLpNormEssSup (f := K) (μ := volume)] with x hx
      simpa [Real.norm_eq_abs] using ENNReal.toReal_mono hlt.ne hx
    · exact hK.2.1.aestronglyMeasurable
    · exact hK.2.1.aestronglyMeasurable
  let fu : Lp ℝ 2 volume := (memLp_two_sqrt_weight_mul_sq hs₀ hs₁ hK u).toLp _
  let fv : Lp ℝ 2 volume := (memLp_two_sqrt_weight_mul_sq hs₀ hs₁ hK v).toLp _
  have hnorm_fu : ‖fu‖ ^ 2 = ∫ x : R3, K x * u.toLp x ^ 4 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_two_sqrt_weight_mul_sq hs₀ hs₁ hK u).coeFn_toLp,
      hK.2.2] with x hfu hKp
    change fu x * fu x = _
    rw [hfu]
    have hsq : Real.sqrt (K x) * Real.sqrt (K x) = K x := Real.mul_self_sqrt hKp.le
    calc (Real.sqrt (K x) * u.toLp x ^ 2) * (Real.sqrt (K x) * u.toLp x ^ 2)
        = (Real.sqrt (K x) * Real.sqrt (K x)) * u.toLp x ^ 4 := by ring
      _ = K x * u.toLp x ^ 4 := by rw [hsq]
  have hnorm_fv : ‖fv‖ ^ 2 = ∫ x : R3, K x * v.toLp x ^ 4 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_two_sqrt_weight_mul_sq hs₀ hs₁ hK v).coeFn_toLp,
      hK.2.2] with x hfv hKp
    change fv x * fv x = _
    rw [hfv]
    have hsq : Real.sqrt (K x) * Real.sqrt (K x) = K x := Real.mul_self_sqrt hKp.le
    calc (Real.sqrt (K x) * v.toLp x ^ 2) * (Real.sqrt (K x) * v.toLp x ^ 2)
        = (Real.sqrt (K x) * Real.sqrt (K x)) * v.toLp x ^ 4 := by ring
      _ = K x * v.toLp x ^ 4 := by rw [hsq]
  have hinner_uv : ⟪fu, fv⟫_ℝ = ∫ x : R3, K x * (u.toLp x ^ 2 * v.toLp x ^ 2) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_two_sqrt_weight_mul_sq hs₀ hs₁ hK u).coeFn_toLp,
      (memLp_two_sqrt_weight_mul_sq hs₀ hs₁ hK v).coeFn_toLp, hK.2.2] with x hfu hfv hKp
    change fv x * fu x = _
    rw [hfu, hfv]
    have hsq : Real.sqrt (K x) * Real.sqrt (K x) = K x := Real.mul_self_sqrt hKp.le
    calc (Real.sqrt (K x) * v.toLp x ^ 2) * (Real.sqrt (K x) * u.toLp x ^ 2)
        = (Real.sqrt (K x) * Real.sqrt (K x)) * (u.toLp x ^ 2 * v.toLp x ^ 2) := by ring
      _ = K x * (u.toLp x ^ 2 * v.toLp x ^ 2) := by rw [hsq]
  have hint_prod : Integrable (fun x : R3 ↦ K x * (u.toLp x ^ 2 * v.toLp x ^ 2)) volume := by
    refine ((Lp.memLp fu).integrable_mul (Lp.memLp fv)).congr ?_
    filter_upwards [(memLp_two_sqrt_weight_mul_sq hs₀ hs₁ hK u).coeFn_toLp,
      (memLp_two_sqrt_weight_mul_sq hs₀ hs₁ hK v).coeFn_toLp, hK.2.2] with x hfu hfv hKp
    change fu x * fv x = _
    rw [hfu, hfv]
    have hsq : Real.sqrt (K x) * Real.sqrt (K x) = K x := Real.mul_self_sqrt hKp.le
    calc (Real.sqrt (K x) * u.toLp x ^ 2) * (Real.sqrt (K x) * v.toLp x ^ 2)
        = (Real.sqrt (K x) * Real.sqrt (K x)) * (u.toLp x ^ 2 * v.toLp x ^ 2) := by ring
      _ = K x * (u.toLp x ^ 2 * v.toLp x ^ 2) := by rw [hsq]
  have hcs : ∫ x : R3, K x * (u.toLp x ^ 2 * v.toLp x ^ 2) ≤
      Real.sqrt (∫ x : R3, K x * u.toLp x ^ 4) *
        Real.sqrt (∫ x : R3, K x * v.toLp x ^ 4) := by
    rw [← hinner_uv, ← hnorm_fu, ← hnorm_fv,
      Real.sqrt_sq (norm_nonneg fu), Real.sqrt_sq (norm_nonneg fv)]
    exact real_inner_le_norm fu fv
  have hnorm_src : ‖couplingBilinSourceLp hs₀ hs₁ hK u v‖ ^ 2 =
      ∫ x : R3, (K x * (u.toLp x * v.toLp x)) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [couplingBilinSourceLp_ae hs₀ hs₁ hK u v] with x hx
    change couplingBilinSourceLp hs₀ hs₁ hK u v x * couplingBilinSourceLp hs₀ hs₁ hK u v x = _
    rw [hx]; ring
  rw [hnorm_src]
  have hle_int : ∫ x : R3, (K x * (u.toLp x * v.toLp x)) ^ 2 ≤
      (eLpNorm K ⊤ volume).toReal * ∫ x : R3, K x * (u.toLp x ^ 2 * v.toLp x ^ 2) := by
    rw [← integral_const_mul]
    refine integral_mono_ae (memLp_two_weight_mul_mul hs₀ hs₁ hK u v).integrable_sq
      (hint_prod.const_mul _) ?_
    filter_upwards [hK_inf, hK.2.2] with x hinf hKp
    calc (K x * (u.toLp x * v.toLp x)) ^ 2
        = K x * (K x * (u.toLp x ^ 2 * v.toLp x ^ 2)) := by ring
      _ ≤ |K x| * (K x * (u.toLp x ^ 2 * v.toLp x ^ 2)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hKp.le (by positivity))
      _ ≤ (eLpNorm K ⊤ volume).toReal * (K x * (u.toLp x ^ 2 * v.toLp x ^ 2)) :=
          mul_le_mul_of_nonneg_right hinf (mul_nonneg hKp.le (by positivity))
  exact hle_int.trans (mul_le_mul_of_nonneg_left hcs ENNReal.toReal_nonneg)

/-- Quartic growth bound on `Hs s`: there exists `C > 0` such that
`Ψ(u) ≤ C ‖u‖_{H^s}⁴` for all `u ∈ H^s(ℝ³)`. -/
theorem exists_nonlocalFunctional_le_mul_norm_pow {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (ht₀ : 0 < t) {K : R3 → ℝ} (hK : HasCouplingWeight s K) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Hs s,
      nonlocalFunctional hs₀ hs₁ ht₀ hK u ≤ C * ‖u‖ ^ 4 := by
  obtain ⟨C4, hC4_pos, hC4⟩ := exists_integral_weight_mul_pow_four_le hs₀ hs₁ hK
  set M_inf := (eLpNorm K ⊤ volume).toReal
  refine ⟨max (M_inf * C4) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun u ↦ ?_⟩
  have hbn : besselNorm (phiOf hs₀ hs₁ ht₀ hK u) ^ 2 ≤
      ‖couplingBilinSourceLp hs₀ hs₁ hK u u‖ ^ 2 := by
    have hphi : phiOf hs₀ hs₁ ht₀ hK u =
        convolveBessel ht₀ (couplingBilinSourceLp hs₀ hs₁ hK u u) := rfl
    rw [hphi]
    exact pow_le_pow_left₀ (besselNorm_nonneg _) (besselNorm_convolveBessel_le ht₀ _) 2
  have hsrc := norm_couplingBilinSourceLp_le hs₀ hs₁ hK u u
  have hcu := hC4 u
  have hnn : 0 ≤ ∫ x : R3, K x * u.toLp x ^ 4 :=
    integral_nonneg_of_ae (hK.2.2.mono fun _ h ↦ mul_nonneg h.le (by positivity))
  have hsqrt : Real.sqrt (∫ x : R3, K x * u.toLp x ^ 4) *
      Real.sqrt (∫ x : R3, K x * u.toLp x ^ 4) = ∫ x : R3, K x * u.toLp x ^ 4 :=
    Real.mul_self_sqrt hnn
  rw [nonlocalFunctional_eq_besselNorm_sq]
  calc besselNorm (phiOf hs₀ hs₁ ht₀ hK u) ^ 2
      ≤ ‖couplingBilinSourceLp hs₀ hs₁ hK u u‖ ^ 2 := hbn
    _ ≤ M_inf * (Real.sqrt (∫ x : R3, K x * u.toLp x ^ 4) *
          Real.sqrt (∫ x : R3, K x * u.toLp x ^ 4)) := hsrc
    _ = M_inf * ∫ x : R3, K x * u.toLp x ^ 4 := by rw [hsqrt]
    _ ≤ M_inf * (C4 * ‖u‖ ^ 4) := mul_le_mul_of_nonneg_left hcu ENNReal.toReal_nonneg
    _ = (M_inf * C4) * ‖u‖ ^ 4 := by ring
    _ ≤ max (M_inf * C4) 1 * ‖u‖ ^ 4 :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (norm_nonneg u) 4)

/-- Quartic bound Eq. (11) on the spectral norm: there exists `C > 0` such that
`Ψ(u) ≤ C ‖u‖_X⁴` for all `u ∈ H^s(ℝ³)`. -/
theorem exists_nonlocalFunctional_le_mul_pow {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (ht₀ : 0 < t) {V K : R3 → ℝ} (hV : HasSpectralGapPotential s V) (hK : HasCouplingWeight s K) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Hs s,
      nonlocalFunctional hs₀ hs₁ ht₀ hK u ≤ C * specNorm s V u ^ 4 := by
  obtain ⟨C, hC_pos, hC⟩ := exists_nonlocalFunctional_le_mul_norm_pow hs₀ hs₁ ht₀ hK
  obtain ⟨c₁, _, hc₁_pos, _, h_equiv⟩ := exists_specNorm_equiv hV
  refine ⟨C / c₁ ^ 4, div_pos hC_pos (pow_pos hc₁_pos 4), fun u ↦ ?_⟩
  have hle : ‖u‖ ≤ specNorm s V u / c₁ := (le_div_iff₀' hc₁_pos).mpr (h_equiv u).1
  calc nonlocalFunctional hs₀ hs₁ ht₀ hK u
      ≤ C * ‖u‖ ^ 4 := hC u
    _ ≤ C * (specNorm s V u / c₁) ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) hle 4) hC_pos.le
    _ = (C / c₁ ^ 4) * specNorm s V u ^ 4 := by ring

private def couplingBilinSourceLM₁ {s : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    {K : R3 → ℝ} (hK : HasCouplingWeight s K) (u : Hs s) :
    Hs s →ₗ[ℝ] Lp ℝ 2 (volume : Measure R3) where
  toFun := couplingBilinSourceLp hs₀ hs₁ hK u
  map_add' v₁ v₂ := Lp.ext <| by
    change ⇑(couplingBilinSourceLp hs₀ hs₁ hK u (v₁ + v₂)) =ᵐ[volume]
      ⇑(couplingBilinSourceLp hs₀ hs₁ hK u v₁ + couplingBilinSourceLp hs₀ hs₁ hK u v₂)
    filter_upwards [couplingBilinSourceLp_ae hs₀ hs₁ hK u (v₁ + v₂),
      Lp.coeFn_add (couplingBilinSourceLp hs₀ hs₁ hK u v₁)
        (couplingBilinSourceLp hs₀ hs₁ hK u v₂),
      couplingBilinSourceLp_ae hs₀ hs₁ hK u v₁,
      couplingBilinSourceLp_ae hs₀ hs₁ hK u v₂,
      Lp.coeFn_add v₁.toLp v₂.toLp] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, PaperLib.RealFracSobolev.toLp_add, h5, Pi.add_apply]
    ring
  map_smul' c v := Lp.ext <| by
    change ⇑(couplingBilinSourceLp hs₀ hs₁ hK u (c • v)) =ᵐ[volume]
      ⇑((RingHom.id ℝ) c • couplingBilinSourceLp hs₀ hs₁ hK u v)
    filter_upwards [couplingBilinSourceLp_ae hs₀ hs₁ hK u (c • v),
      Lp.coeFn_smul c (couplingBilinSourceLp hs₀ hs₁ hK u v),
      couplingBilinSourceLp_ae hs₀ hs₁ hK u v,
      Lp.coeFn_smul c v.toLp] with x h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, PaperLib.RealFracSobolev.toLp_smul,
      h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring

private def couplingBilinSourceLM {s : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    {K : R3 → ℝ} (hK : HasCouplingWeight s K) :
    Hs s →ₗ[ℝ] Hs s →ₗ[ℝ] Lp ℝ 2 (volume : Measure R3) where
  toFun := couplingBilinSourceLM₁ hs₀ hs₁ hK
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ Lp.ext <| by
    change ⇑(couplingBilinSourceLp hs₀ hs₁ hK (u₁ + u₂) v) =ᵐ[volume]
      ⇑(couplingBilinSourceLp hs₀ hs₁ hK u₁ v + couplingBilinSourceLp hs₀ hs₁ hK u₂ v)
    filter_upwards [couplingBilinSourceLp_ae hs₀ hs₁ hK (u₁ + u₂) v,
      Lp.coeFn_add (couplingBilinSourceLp hs₀ hs₁ hK u₁ v)
        (couplingBilinSourceLp hs₀ hs₁ hK u₂ v),
      couplingBilinSourceLp_ae hs₀ hs₁ hK u₁ v,
      couplingBilinSourceLp_ae hs₀ hs₁ hK u₂ v,
      Lp.coeFn_add u₁.toLp u₂.toLp] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, PaperLib.RealFracSobolev.toLp_add, h5, Pi.add_apply]
    ring
  map_smul' c u := LinearMap.ext fun v ↦ Lp.ext <| by
    change ⇑(couplingBilinSourceLp hs₀ hs₁ hK (c • u) v) =ᵐ[volume]
      ⇑((RingHom.id ℝ) c • couplingBilinSourceLp hs₀ hs₁ hK u v)
    filter_upwards [couplingBilinSourceLp_ae hs₀ hs₁ hK (c • u) v,
      Lp.coeFn_smul c (couplingBilinSourceLp hs₀ hs₁ hK u v),
      couplingBilinSourceLp_ae hs₀ hs₁ hK u v,
      Lp.coeFn_smul c u.toLp] with x h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, PaperLib.RealFracSobolev.toLp_smul,
      h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring

private lemma norm_couplingBilinSourceLp_le_opNorm {s : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    {K : R3 → ℝ} (hK : HasCouplingWeight s K) (u v : Hs s) :
    ‖couplingBilinSourceLM hs₀ hs₁ hK u v‖ ≤
      Real.sqrt ((eLpNorm K ⊤ volume).toReal *
        (exists_integral_weight_mul_pow_four_le hs₀ hs₁ hK).choose) * ‖u‖ * ‖v‖ := by
  let M_inf := (eLpNorm K ⊤ volume).toReal
  let C4 := (exists_integral_weight_mul_pow_four_le hs₀ hs₁ hK).choose
  have hC4 := (exists_integral_weight_mul_pow_four_le hs₀ hs₁ hK).choose_spec
  change ‖couplingBilinSourceLp hs₀ hs₁ hK u v‖ ≤ Real.sqrt (M_inf * C4) * ‖u‖ * ‖v‖
  have hsq : ‖couplingBilinSourceLp hs₀ hs₁ hK u v‖ ^ 2 ≤
      (Real.sqrt (M_inf * C4) * ‖u‖ * ‖v‖) ^ 2 := by
    have h1 := norm_couplingBilinSourceLp_le hs₀ hs₁ hK u v
    have h2 := Real.sqrt_le_sqrt (hC4.2 u)
    have h3 := Real.sqrt_le_sqrt (hC4.2 v)
    have hu_sq : Real.sqrt (C4 * ‖u‖ ^ 4) = Real.sqrt C4 * ‖u‖ ^ 2 := by
      rw [Real.sqrt_mul hC4.1.le,
        show ‖u‖ ^ 4 = (‖u‖ ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
    have hv_sq : Real.sqrt (C4 * ‖v‖ ^ 4) = Real.sqrt C4 * ‖v‖ ^ 2 := by
      rw [Real.sqrt_mul hC4.1.le,
        show ‖v‖ ^ 4 = (‖v‖ ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
    rw [hu_sq] at h2
    rw [hv_sq] at h3
    have hprod : Real.sqrt (∫ x : R3, K x * u.toLp x ^ 4) *
        Real.sqrt (∫ x : R3, K x * v.toLp x ^ 4) ≤
        C4 * (‖u‖ ^ 2 * ‖v‖ ^ 2) := by
      calc Real.sqrt (∫ x : R3, K x * u.toLp x ^ 4) *
            Real.sqrt (∫ x : R3, K x * v.toLp x ^ 4)
          ≤ (Real.sqrt C4 * ‖u‖ ^ 2) * (Real.sqrt C4 * ‖v‖ ^ 2) :=
            mul_le_mul h2 h3 (Real.sqrt_nonneg _) (by positivity)
        _ = (Real.sqrt C4 * Real.sqrt C4) * (‖u‖ ^ 2 * ‖v‖ ^ 2) := by ring
        _ = C4 * (‖u‖ ^ 2 * ‖v‖ ^ 2) := by rw [Real.mul_self_sqrt hC4.1.le]
    have hrhs : (Real.sqrt (M_inf * C4) * ‖u‖ * ‖v‖) ^ 2 =
        M_inf * (C4 * (‖u‖ ^ 2 * ‖v‖ ^ 2)) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg hC4.1.le)]
      ring
    rw [hrhs]
    exact h1.trans (mul_le_mul_of_nonneg_left hprod ENNReal.toReal_nonneg)
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

private def couplingBilinSourceCLM {s : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    {K : R3 → ℝ} (hK : HasCouplingWeight s K) :
    Hs s →L[ℝ] Hs s →L[ℝ] Lp ℝ 2 (volume : Measure R3) :=
  LinearMap.mkContinuous₂ (couplingBilinSourceLM hs₀ hs₁ hK)
    (Real.sqrt ((eLpNorm K ⊤ volume).toReal *
      (exists_integral_weight_mul_pow_four_le hs₀ hs₁ hK).choose))
    (norm_couplingBilinSourceLp_le_opNorm hs₀ hs₁ hK)

/-- Symmetric continuous bilinear map `(u, v) ↦ G_{2t} * (K u v)` into `Lt2 t`. -/
@[nolint defsWithUnderscore]
def phiOfBilin {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t)
    {K : R3 → ℝ} (hK : HasCouplingWeight s K) :
    Hs s →L[ℝ] Hs s →L[ℝ] Lt2 t :=
  ((ContinuousLinearMap.compL ℝ (Hs s) (Lp ℝ 2 (volume : Measure R3)) (Lt2 t))
    (convolveBesselCLM ht₀)).comp (couplingBilinSourceCLM hs₀ hs₁ hK)

private lemma phiOfBilin_apply {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t)
    {K : R3 → ℝ} (hK : HasCouplingWeight s K) (u v : Hs s) :
    phiOfBilin hs₀ hs₁ ht₀ hK u v =
      convolveBessel ht₀ (couplingBilinSourceLp hs₀ hs₁ hK u v) := by
  rfl

/-- Symmetry of the bilinear convolution operator `phiOfBilin`. -/
theorem phiOfBilin_symm {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t)
    {K : R3 → ℝ} (hK : HasCouplingWeight s K) (u v : Hs s) :
    phiOfBilin hs₀ hs₁ ht₀ hK u v = phiOfBilin hs₀ hs₁ ht₀ hK v u := by
  rw [phiOfBilin_apply, phiOfBilin_apply]
  congr 1
  refine Lp.ext ?_
  filter_upwards [couplingBilinSourceLp_ae hs₀ hs₁ hK u v,
    couplingBilinSourceLp_ae hs₀ hs₁ hK v u] with x h1 h2
  rw [h1, h2]; ring

/-- Diagonal evaluation `phiOfBilin u u = phiOf u`. -/
theorem phiOfBilin_self {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t)
    {K : R3 → ℝ} (hK : HasCouplingWeight s K) (u : Hs s) :
    phiOfBilin hs₀ hs₁ ht₀ hK u u = phiOf hs₀ hs₁ ht₀ hK u := by
  rfl

/-- Bessel-norm bound on `phiOfBilin a b` in terms of `∫ K a⁴` and `∫ K b⁴`. -/
theorem besselNorm_phiOfBilin_le {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t)
    {K : R3 → ℝ} (hK : HasCouplingWeight s K) (a b : Hs s) :
    besselNorm (phiOfBilin hs₀ hs₁ ht₀ hK a b) ≤
      Real.sqrt (eLpNorm K ⊤ volume).toReal *
        ((∫ x : R3, K x * a.toLp x ^ 4) ^ (1 / 4 : ℝ) *
          (∫ x : R3, K x * b.toLp x ^ 4) ^ (1 / 4 : ℝ)) := by
  rw [phiOfBilin_apply]
  have h1 := besselNorm_convolveBessel_le ht₀ (couplingBilinSourceLp hs₀ hs₁ hK a b)
  have h2 := Real.sqrt_le_sqrt (norm_couplingBilinSourceLp_le hs₀ hs₁ hK a b)
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul ENNReal.toReal_nonneg,
    Real.sqrt_mul (Real.sqrt_nonneg _)] at h2
  refine h1.trans (h2.trans_eq ?_)
  have hnn_a : 0 ≤ ∫ x : R3, K x * a.toLp x ^ 4 :=
    integral_nonneg_of_ae (hK.2.2.mono fun _ h ↦ mul_nonneg h.le (by positivity))
  have hnn_b : 0 ≤ ∫ x : R3, K x * b.toLp x ^ 4 :=
    integral_nonneg_of_ae (hK.2.2.mono fun _ h ↦ mul_nonneg h.le (by positivity))
  congr 2
  · rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hnn_a]; norm_num
  · rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hnn_b]; norm_num

/-- Operator-norm bound `‖phiOfBilin a b‖_{L^{t,2}} ≤ √(‖K‖_∞ C₄) ‖a‖ ‖b‖`. -/
theorem exists_besselNorm_phiOfBilin_le_mul_norm {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (ht₀ : 0 < t) {K : R3 → ℝ} (hK : HasCouplingWeight s K) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : Hs s,
      besselNorm (phiOfBilin hs₀ hs₁ ht₀ hK a b) ≤ C * ‖a‖ * ‖b‖ := by
  obtain ⟨C4, hC4_pos, hC4⟩ := exists_integral_weight_mul_pow_four_le hs₀ hs₁ hK
  set M_inf := (eLpNorm K ⊤ volume).toReal
  refine ⟨Real.sqrt (M_inf * C4) + 1, by positivity, fun a b ↦ ?_⟩
  have hpow_a : (∫ x : R3, K x * a.toLp x ^ 4) ^ (1 / 4 : ℝ) ≤ C4 ^ (1 / 4 : ℝ) * ‖a‖ := by
    have hnn : 0 ≤ ∫ x : R3, K x * a.toLp x ^ 4 :=
      integral_nonneg_of_ae (hK.2.2.mono fun _ h ↦ mul_nonneg h.le (by positivity))
    calc (∫ x : R3, K x * a.toLp x ^ 4) ^ (1 / 4 : ℝ)
        ≤ (C4 * ‖a‖ ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hnn (hC4 a) (by norm_num)
      _ = C4 ^ (1 / 4 : ℝ) * ‖a‖ := by
          rw [Real.mul_rpow hC4_pos.le (pow_nonneg (norm_nonneg a) 4),
            show ‖a‖ ^ 4 = ‖a‖ ^ (4 : ℝ) by norm_cast, ← Real.rpow_mul (norm_nonneg a)]
          norm_num
  have hpow_b : (∫ x : R3, K x * b.toLp x ^ 4) ^ (1 / 4 : ℝ) ≤ C4 ^ (1 / 4 : ℝ) * ‖b‖ := by
    have hnn : 0 ≤ ∫ x : R3, K x * b.toLp x ^ 4 :=
      integral_nonneg_of_ae (hK.2.2.mono fun _ h ↦ mul_nonneg h.le (by positivity))
    calc (∫ x : R3, K x * b.toLp x ^ 4) ^ (1 / 4 : ℝ)
        ≤ (C4 * ‖b‖ ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hnn (hC4 b) (by norm_num)
      _ = C4 ^ (1 / 4 : ℝ) * ‖b‖ := by
          rw [Real.mul_rpow hC4_pos.le (pow_nonneg (norm_nonneg b) 4),
            show ‖b‖ ^ 4 = ‖b‖ ^ (4 : ℝ) by norm_cast, ← Real.rpow_mul (norm_nonneg b)]
          norm_num
  have hc4_sqrt : C4 ^ (1 / 4 : ℝ) * C4 ^ (1 / 4 : ℝ) = Real.sqrt C4 := by
    rw [← Real.rpow_add hC4_pos, Real.sqrt_eq_rpow]
    norm_num
  have hcalc := besselNorm_phiOfBilin_le hs₀ hs₁ ht₀ hK a b
  calc besselNorm (convolveBessel ht₀ (couplingBilinSourceLp hs₀ hs₁ hK a b))
      = besselNorm (phiOfBilin hs₀ hs₁ ht₀ hK a b) := rfl
    _ ≤ Real.sqrt M_inf * ((∫ x : R3, K x * a.toLp x ^ 4) ^ (1 / 4 : ℝ) *
          (∫ x : R3, K x * b.toLp x ^ 4) ^ (1 / 4 : ℝ)) := hcalc
    _ ≤ Real.sqrt M_inf * ((C4 ^ (1 / 4 : ℝ) * ‖a‖) * (C4 ^ (1 / 4 : ℝ) * ‖b‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hpow_a hpow_b
            (Real.rpow_nonneg
              (integral_nonneg_of_ae (hK.2.2.mono fun _ h ↦ mul_nonneg h.le (by positivity))) _)
            (by positivity))
          (Real.sqrt_nonneg _)
    _ = Real.sqrt M_inf * (C4 ^ (1 / 4 : ℝ) * C4 ^ (1 / 4 : ℝ)) * ‖a‖ * ‖b‖ := by ring
    _ = Real.sqrt (M_inf * C4) * ‖a‖ * ‖b‖ := by
        rw [hc4_sqrt, Real.sqrt_mul ENNReal.toReal_nonneg]
    _ ≤ (Real.sqrt (M_inf * C4) + 1) * ‖a‖ * ‖b‖ := by
        nlinarith [norm_nonneg a, norm_nonneg b]

private def besselInnerCLM {t : ℝ} (ht₀ : 0 ≤ t) : Lt2 t →L[ℝ] Lt2 t →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun φ ↦
        { toFun := fun ψ ↦ besselInner φ ψ
          map_add' := besselInner_add_right φ
          map_smul' := fun c ψ ↦ by
            simp only [RingHom.id_apply, smul_eq_mul, besselInner_smul_right] }
      map_add' := fun φ₁ φ₂ ↦ by ext ψ; exact besselInner_add_left φ₁ φ₂ ψ
      map_smul' := fun c φ ↦ by ext ψ; simp [besselInner_smul_left] }
    (2 ^ t)
    (fun φ ψ ↦ by
      have h1 : besselNorm φ ≤ 2 ^ (t / 2) * ‖φ‖ := besselNorm_le_two_rpow_mul_norm ht₀ φ
      have h2 : besselNorm ψ ≤ 2 ^ (t / 2) * ‖ψ‖ := besselNorm_le_two_rpow_mul_norm ht₀ ψ
      have hpowt : (2 : ℝ) ^ (t / 2) * 2 ^ (t / 2) = 2 ^ t := by
        rw [← Real.rpow_add two_pos, add_halves]
      calc |besselInner φ ψ| ≤ besselNorm φ * besselNorm ψ := abs_besselInner_le φ ψ
        _ ≤ (2 ^ (t / 2) * ‖φ‖) * (2 ^ (t / 2) * ‖ψ‖) :=
            mul_le_mul h1 h2 (besselNorm_nonneg ψ) (by positivity)
        _ = 2 ^ t * ‖φ‖ * ‖ψ‖ := by rw [← hpowt]; ring)

/-- Continuous linear functional representation of `Ψ'(u)` in `(H^s(ℝ³))^*`. -/
@[nolint defsWithUnderscore]
def nonlocalDerivCLM {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t)
    {K : R3 → ℝ} (hK : HasCouplingWeight s K) (u : Hs s) : StrongDual ℝ (Hs s) :=
  (4 : ℝ) • ((besselInnerCLM ht₀.le (phiOf hs₀ hs₁ ht₀ hK u)).comp
    (phiOfBilin hs₀ hs₁ ht₀ hK u))

theorem nonlocalDerivCLM_apply {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t)
    {K : R3 → ℝ} (hK : HasCouplingWeight s K) (u ψ : Hs s) :
    nonlocalDerivCLM hs₀ hs₁ ht₀ hK u ψ = nonlocalDeriv hs₀ hs₁ ht₀ hK u ψ := by
  change 4 * besselInner (phiOf hs₀ hs₁ ht₀ hK u) (phiOfBilin hs₀ hs₁ ht₀ hK u ψ) = _
  rw [phiOfBilin_apply, besselInner_comm, besselInner_convolveBessel]
  rw [nonlocalDeriv]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [couplingBilinSourceLp_ae hs₀ hs₁ hK u ψ] with x hx
  rw [hx]; ring

/-- Representation `Ψ'(u)[ψ] = 4 (φ_u, phiOfBilin u ψ)_{L^{t,2}}` for Cauchy–Schwarz bounds. -/
theorem nonlocalDeriv_eq_four_besselInner {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t)
    {K : R3 → ℝ} (hK : HasCouplingWeight s K) (u ψ : Hs s) :
    nonlocalDeriv hs₀ hs₁ ht₀ hK u ψ =
      4 * besselInner (phiOf hs₀ hs₁ ht₀ hK u) (phiOfBilin hs₀ hs₁ ht₀ hK u ψ) :=
  (nonlocalDerivCLM_apply hs₀ hs₁ ht₀ hK u ψ).symm

private lemma contDiff_bilin_diag {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (B : E →L[ℝ] E →L[ℝ] F) :
    ContDiff ℝ 1 (fun x : E ↦ B x x) :=
  (B.isBoundedBilinearMap.contDiff (n := 1)).comp (contDiff_id.prodMk contDiff_id)

/-- Fréchet derivative of `Ψ(u)`: `Ψ ∈ C¹` with `HasFDerivAt Ψ (Ψ'(u)) u`. -/
theorem hasFDerivAt_nonlocalFunctional {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t)
    {K : R3 → ℝ} (hK : HasCouplingWeight s K) (u : Hs s) :
    HasFDerivAt (nonlocalFunctional hs₀ hs₁ ht₀ hK)
      (nonlocalDerivCLM hs₀ hs₁ ht₀ hK u) u := by
  have heq : nonlocalFunctional hs₀ hs₁ ht₀ hK =
      (fun φ : Lt2 t ↦ besselInnerCLM ht₀.le φ φ) ∘
        (fun w : Hs s ↦ phiOfBilin hs₀ hs₁ ht₀ hK w w) := by
    ext w
    simp only [Function.comp_apply, phiOfBilin_self, nonlocalFunctional_eq_besselNorm_sq,
      ← besselInner_self]
    rfl
  rw [heq]
  have h1 : HasFDerivAt (fun w : Hs s ↦ phiOfBilin hs₀ hs₁ ht₀ hK w w)
      ((2 : ℝ) • phiOfBilin hs₀ hs₁ ht₀ hK u) u := by
    have hraw := (phiOfBilin hs₀ hs₁ ht₀ hK).hasFDerivAt_apply_self u
    have hflip : (phiOfBilin hs₀ hs₁ ht₀ hK).flip u = phiOfBilin hs₀ hs₁ ht₀ hK u :=
      ContinuousLinearMap.ext fun ψ ↦ phiOfBilin_symm hs₀ hs₁ ht₀ hK ψ u
    rwa [hflip, ← two_smul ℝ] at hraw
  have h2 : HasFDerivAt (fun φ : Lt2 t ↦ besselInnerCLM ht₀.le φ φ)
      ((2 : ℝ) • besselInnerCLM ht₀.le (phiOf hs₀ hs₁ ht₀ hK u))
      (phiOfBilin hs₀ hs₁ ht₀ hK u u) := by
    have hraw := (besselInnerCLM ht₀.le).hasFDerivAt_apply_self (phiOfBilin hs₀ hs₁ ht₀ hK u u)
    have hflip : (besselInnerCLM ht₀.le).flip (phiOfBilin hs₀ hs₁ ht₀ hK u u) =
        besselInnerCLM ht₀.le (phiOfBilin hs₀ hs₁ ht₀ hK u u) :=
      ContinuousLinearMap.ext fun ψ ↦ besselInner_comm ψ _
    rw [hflip, ← two_smul ℝ] at hraw
    simpa only [phiOfBilin_self] using hraw
  have hcomp : HasFDerivAt
      ((fun φ : Lt2 t ↦ besselInnerCLM ht₀.le φ φ) ∘
        (fun w : Hs s ↦ phiOfBilin hs₀ hs₁ ht₀ hK w w))
      (((2 : ℝ) • besselInnerCLM ht₀.le (phiOf hs₀ hs₁ ht₀ hK u)).comp
        ((2 : ℝ) • phiOfBilin hs₀ hs₁ ht₀ hK u)) u :=
    HasFDerivAt.comp (f := fun w : Hs s ↦ phiOfBilin hs₀ hs₁ ht₀ hK w w) u h2 h1
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun ψ ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul, smul_eq_mul, nonlocalDerivCLM]
  ring

/-- Smoothness of the nonlocal quartic functional `Ψ : H^s(ℝ³) → ℝ`. -/
theorem contDiff_nonlocalFunctional {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t)
    {K : R3 → ℝ} (hK : HasCouplingWeight s K) :
    ContDiff ℝ 1 (nonlocalFunctional hs₀ hs₁ ht₀ hK) := by
  have heq : nonlocalFunctional hs₀ hs₁ ht₀ hK =
      (fun φ : Lt2 t ↦ besselInnerCLM ht₀.le φ φ) ∘
        (fun w : Hs s ↦ phiOfBilin hs₀ hs₁ ht₀ hK w w) := by
    ext w
    simp only [Function.comp_apply, phiOfBilin_self, nonlocalFunctional_eq_besselNorm_sq,
      ← besselInner_self]
    rfl
  rw [heq]
  have hc1 : ContDiff ℝ 1 (fun w : Hs s ↦ phiOfBilin hs₀ hs₁ ht₀ hK w w) :=
    contDiff_bilin_diag (phiOfBilin hs₀ hs₁ ht₀ hK)
  have hc2 : ContDiff ℝ 1 (fun φ : Lt2 t ↦ besselInnerCLM ht₀.le φ φ) :=
    contDiff_bilin_diag (besselInnerCLM ht₀.le)
  exact hc2.comp hc1

end BilinearAndSmoothness

end Papers.arxiv_2402_12006
