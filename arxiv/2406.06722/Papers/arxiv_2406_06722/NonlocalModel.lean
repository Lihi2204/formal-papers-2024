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

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Sobolev.Circle.Algebra
public import TauCeti.Analysis.Sobolev.Circle.Derivative

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Nonlocal Water-Wave Operators and Periodic Sobolev Pairing

This module formalizes the periodic Fourier-multiplier operators $T_h$, $T_h^{-1}$, $K_h$,
$\mathcal{H}$, and $\mathcal{K}_h$, pointwise Sobolev multiplication and $L^2(\mathbb{T})$ pairing
identities (Section 1.1), and the deep-water / shallow-water operator expansions (Appendix B) of
Spencer Locke and Dmitry E. Pelinovsky, *On smooth and peaked traveling waves in a local model for
shallow water waves* (`arXiv:2406.06722`). The nonlocal evolution equation, conserved quantities,
and action variations (`Sec. 1.1`) live in `Papers.arxiv_2406_06722.NonlocalConservation`, the
local shallow-water model (`Sec. 1.2`) lives in `Papers.arxiv_2406_06722.LocalModel`, and
Appendix A's conformal Euler system lives in `Papers.arxiv_2406_06722.ConformalEuler`.

## Main declarations

* `Papers.arxiv_2406_06722.IsRealValued`, `Papers.arxiv_2406_06722.projZeroMean`,
  `Papers.arxiv_2406_06722.invDerivZeroMean`, `Papers.arxiv_2406_06722.fourierPairing`,
  `Papers.arxiv_2406_06722.l2Inner`, `Papers.arxiv_2406_06722.l2Inner_deriv_left`:
  real-valued Fourier-Sobolev subspace, zero-mean projection $\Pi_0$, periodic antiderivative
  $\Pi_0 \partial_u^{-1} \Pi_0$, Fourier pairing, and $L^2(-\pi, \pi)$ integration by parts.
* `Papers.arxiv_2406_06722.opTh`, `Papers.arxiv_2406_06722.opThInv`,
  `Papers.arxiv_2406_06722.opKh`, `Papers.arxiv_2406_06722.opHilbert`,
  `Papers.arxiv_2406_06722.opILW`, `Papers.arxiv_2406_06722.opTildeKh`: continuous linear
  Fourier multiplier operators $T_h$, $T_h^{-1}$, $K_h = T_h^{-1} \partial_u$, periodic Hilbert
  transform $\mathcal{H}$, intermediate long-wave operator $\mathcal{K}_h$, and shifted operator
  $\tilde{K}_h$ on `TauCeti.CircleSobolev s ℂ`.
* `Papers.arxiv_2406_06722.opKh_fourierPairing_symm`,
  `Papers.arxiv_2406_06722.opKh_fourierPairing_nonneg`,
  `Papers.arxiv_2406_06722.opThInv_fourierPairing_skew`,
  `Papers.arxiv_2406_06722.tendsto_opThInv_coeff_atTop`,
  `Papers.arxiv_2406_06722.tendsto_opKh_coeff_atTop`,
  `Papers.arxiv_2406_06722.tendsto_opILW_coeff_atTop`,
  `Papers.arxiv_2406_06722.isBigO_opILW_sub_inv_coeff_nhdsNE_zero`,
  `Papers.arxiv_2406_06722.isBigO_opTildeKh_coeff_nhdsNE_zero`,
  `Papers.arxiv_2406_06722.hasDerivAt_opThInv_symbol`: self-adjointness and positivity of $K_h$,
  skew-adjointness of $T_h^{-1}$, deep-water limits $h \to +\infty$, shallow-water expansion
  $h \to 0$, and depth-derivative symbol identity.
* `Papers.arxiv_2406_06722.sobolevMul`, `Papers.arxiv_2406_06722.derivative_sobolevMul`,
  `Papers.arxiv_2406_06722.fourierPairing_sobolevMul`,
  `Papers.arxiv_2406_06722.re_fourierPairing_symm`,
  `Papers.arxiv_2406_06722.norm_fourierPairing_le`: Sobolev algebra operations, Leibniz rule,
  and Fourier pairing identities.

## Source correspondence

* `ToyModelBabenkoFin.tex` (`arXiv:2406.06722`):
  - `\label{operator-T}`, `\label{operator-K}`: `opTh`, `opThInv`, `opKh`,
    `opKh_eq_opThInv_comp_derivative`.
  - `\label{Hilbert}`: `opHilbert`, `tendsto_opThInv_coeff_atTop`, `tendsto_opKh_coeff_atTop`.
  - Appendix B: `opILW`, `opTildeKh`, `opILW_eq_opKh_add_mean`,
    `tendsto_opILW_coeff_atTop`, `isBigO_opILW_sub_inv_coeff_nhdsNE_zero`,
    `isBigO_opTildeKh_coeff_nhdsNE_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory Real TauCeti Topology
open scoped Interval

namespace Papers.arxiv_2406_06722

local instance instFactTwoPiPosNm : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### Diagonal Fourier multiplier constructors and periodic Sobolev framework -/

private def diagOp0 (m : ℤ → ℂ) (C : ℝ) (hm : ∀ n, ‖m n‖ ≤ C) {s : ℝ} :
    CircleSobolev s ℂ →L[ℂ] CircleSobolev s ℂ :=
  LinearMap.mkContinuous
    { toFun a := ⟨fun n ↦ m n * a.coeff n,
        CircleSobolev.memℓp_of_forall_le (a := a) (C := C) fun n ↦ by
          rw [norm_mul, ← mul_assoc, mul_comm (CircleSobolev.weight s n) (‖m n‖), mul_assoc]
          exact mul_le_mul_of_nonneg_right (hm n)
            (mul_nonneg (CircleSobolev.weight_nonneg s n) (norm_nonneg (a.coeff n)))⟩
      map_add' _ _ := CircleSobolev.ext (funext fun _ ↦ by simp [mul_add])
      map_smul' _ _ := CircleSobolev.ext (funext fun _ ↦ by simp; ring) }
    C fun a ↦ CircleSobolev.norm_le_of_forall_le fun n ↦ by
      change CircleSobolev.weight s n * ‖m n * a.coeff n‖ ≤
        C * (CircleSobolev.weight s n * ‖a.coeff n‖)
      rw [norm_mul, ← mul_assoc, mul_comm (CircleSobolev.weight s n) (‖m n‖), mul_assoc]
      exact mul_le_mul_of_nonneg_right (hm n)
        (mul_nonneg (CircleSobolev.weight_nonneg s n) (norm_nonneg (a.coeff n)))

private theorem coeff_diagOp0 (m : ℤ → ℂ) (C : ℝ) (hm : ∀ n, ‖m n‖ ≤ C)
    {s : ℝ} (a : CircleSobolev s ℂ) (n : ℤ) : (diagOp0 m C hm a).coeff n = m n * a.coeff n := rfl

private def diagOp1Base (m : ℤ → ℂ) (C : ℝ) (hm : ∀ n, ‖m n‖ ≤ C * (1 + |(n : ℝ)|)) {s : ℝ} :
    CircleSobolev (s + 1) ℂ →L[ℂ] CircleSobolev s ℂ :=
  LinearMap.mkContinuous
    { toFun a := ⟨fun n ↦ m n * a.coeff n,
        CircleSobolev.memℓp_of_forall_le (a := a) (C := C) fun n ↦ by
          rw [norm_mul, ← mul_assoc, CircleSobolev.weight_add, CircleSobolev.weight_def 1,
            Real.rpow_one]
          have hw := CircleSobolev.weight_nonneg s n; have ha := norm_nonneg (a.coeff n)
          calc CircleSobolev.weight s n * ‖m n‖ * ‖a.coeff n‖
              ≤ CircleSobolev.weight s n * (C * (1 + |(n : ℝ)|)) * ‖a.coeff n‖ := by
                gcongr; exact hm n
            _ = C * (CircleSobolev.weight s n * (1 + |(n : ℝ)|) * ‖a.coeff n‖) := by ring⟩
      map_add' _ _ := CircleSobolev.ext (funext fun _ ↦ by simp [mul_add])
      map_smul' _ _ := CircleSobolev.ext (funext fun _ ↦ by simp; ring) }
    C fun a ↦ CircleSobolev.norm_le_of_forall_le fun n ↦ by
      change CircleSobolev.weight s n * ‖m n * a.coeff n‖ ≤
        C * (CircleSobolev.weight (s + 1) n * ‖a.coeff n‖)
      rw [norm_mul, ← mul_assoc, CircleSobolev.weight_add, CircleSobolev.weight_def 1,
        Real.rpow_one]
      have hw := CircleSobolev.weight_nonneg s n; have ha := norm_nonneg (a.coeff n)
      calc CircleSobolev.weight s n * ‖m n‖ * ‖a.coeff n‖
          ≤ CircleSobolev.weight s n * (C * (1 + |(n : ℝ)|)) * ‖a.coeff n‖ := by
            gcongr; exact hm n
        _ = C * (CircleSobolev.weight s n * (1 + |(n : ℝ)|) * ‖a.coeff n‖) := by ring

private def diagOp1 (m : ℤ → ℂ) (C : ℝ) (hm : ∀ n, ‖m n‖ ≤ C * (1 + |(n : ℝ)|))
    {s t : ℝ} (hst : s + 1 ≤ t) :
    CircleSobolev t ℂ →L[ℂ] CircleSobolev s ℂ :=
  (diagOp1Base m C hm (s := s)).comp (CircleSobolev.inclusion hst)

private theorem coeff_diagOp1 (m : ℤ → ℂ) (C : ℝ) (hm : ∀ n, ‖m n‖ ≤ C * (1 + |(n : ℝ)|))
    {s t : ℝ} (hst : s + 1 ≤ t) (a : CircleSobolev t ℂ) (n : ℤ) :
    (diagOp1 m C hm hst a).coeff n = m n * a.coeff n := by
  rw [diagOp1, ContinuousLinearMap.comp_apply, diagOp1Base, LinearMap.mkContinuous_apply]
  simp [CircleSobolev.coeff_inclusion]

/-- A Sobolev element $a \in H^s(\mathbb{T}; \mathbb{C})$ represents a real-valued periodic
function when its Fourier coefficients satisfy $\hat{a}_{-n} = \overline{\hat{a}_n}$ for all
$n \in \mathbb{Z}$. -/
@[expose] def IsRealValued {s : ℝ} (a : CircleSobolev s ℂ) : Prop :=
  ∀ n : ℤ, a.coeff (-n) = starRingEnd ℂ (a.coeff n)

/-- Definitional unfolding of `IsRealValued`. -/
theorem isRealValued_iff {s : ℝ} (a : CircleSobolev s ℂ) :
    IsRealValued a ↔ ∀ n : ℤ, a.coeff (-n) = starRingEnd ℂ (a.coeff n) := Iff.rfl

/-- Zero-mean projection $\Pi_0$ on $H^s(\mathbb{T}; \mathbb{C})$, setting the $n = 0$ Fourier
coefficient to $0$ and preserving all $n \ne 0$ modes. -/
def projZeroMean {s : ℝ} : CircleSobolev s ℂ →L[ℂ] CircleSobolev s ℂ :=
  diagOp0 (fun n ↦ if n = 0 then 0 else 1) 1 fun n ↦ by split_ifs <;> simp

/-- Fourier coefficients of `projZeroMean a`. -/
@[simp]
theorem coeff_projZeroMean {s : ℝ} (a : CircleSobolev s ℂ) (n : ℤ) :
    (projZeroMean a).coeff n = if n = 0 then 0 else a.coeff n := by
  rw [projZeroMean, coeff_diagOp0]; split_ifs <;> simp

/-- Idempotence $\Pi_0^2 = \Pi_0$ of the zero-mean projection. -/
@[simp]
theorem projZeroMean_idem {s : ℝ} (a : CircleSobolev s ℂ) :
    projZeroMean (projZeroMean a) = projZeroMean a :=
  CircleSobolev.ext (funext fun n ↦ by simp only [coeff_projZeroMean]; split_ifs <;> simp)

private theorem weight_invDeriv_le (s : ℝ) (n : ℤ) (z : ℂ) :
    CircleSobolev.weight (s + 1) n * ‖(if n = 0 then (0 : ℂ) else (I * n)⁻¹) * z‖ ≤
      2 * (CircleSobolev.weight s n * ‖z‖) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [mul_nonneg (CircleSobolev.weight_nonneg s 0) (norm_nonneg z)]
  · have hnR : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have hnorm : ‖(I * (n : ℂ))⁻¹ * z‖ = |(n : ℝ)|⁻¹ * ‖z‖ := by
      rw [norm_mul, norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
    simp only [hn, ↓reduceIte]
    rw [hnorm, CircleSobolev.weight_add, CircleSobolev.weight_def 1, Real.rpow_one]
    have h1 : 1 + |(n : ℝ)| ≤ 2 * |(n : ℝ)| := by linarith
    have hw := CircleSobolev.weight_nonneg s n
    calc CircleSobolev.weight s n * (1 + |(n : ℝ)|) * (|(n : ℝ)|⁻¹ * ‖z‖)
        ≤ CircleSobolev.weight s n * (2 * |(n : ℝ)|) * (|(n : ℝ)|⁻¹ * ‖z‖) := by gcongr
      _ = 2 * (CircleSobolev.weight s n * ‖z‖) * (|(n : ℝ)| * |(n : ℝ)|⁻¹) := by ring
      _ = 2 * (CircleSobolev.weight s n * ‖z‖) := by rw [mul_inv_cancel₀ (by linarith), mul_one]

/-- Periodic antiderivative $\Pi_0 \partial_u^{-1} \Pi_0 : H^s(\mathbb{T}) \to H^{s+1}(\mathbb{T})$,
multiplying the $n$-th Fourier coefficient by $(i n)^{-1}$ for $n \ne 0$ and $0$ for $n = 0$. -/
def invDerivZeroMean {s : ℝ} : CircleSobolev s ℂ →L[ℂ] CircleSobolev (s + 1) ℂ :=
  LinearMap.mkContinuous
    { toFun a := ⟨fun n ↦ (if n = 0 then 0 else (I * n)⁻¹) * a.coeff n,
        CircleSobolev.memℓp_of_forall_le fun n ↦ weight_invDeriv_le s n (a.coeff n)⟩
      map_add' _ _ := CircleSobolev.ext (funext fun _ ↦ by simp [mul_add])
      map_smul' _ _ := CircleSobolev.ext (funext fun _ ↦ by
        simp only [CircleSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring) }
    2 fun a ↦ CircleSobolev.norm_le_of_forall_le fun n ↦ weight_invDeriv_le s n (a.coeff n)

/-- Fourier coefficients of `invDerivZeroMean a`. -/
@[simp]
theorem coeff_invDerivZeroMean {s : ℝ} (a : CircleSobolev s ℂ) (n : ℤ) :
    (invDerivZeroMean a).coeff n = (if n = 0 then 0 else (I * n)⁻¹) * a.coeff n := by
  rw [invDerivZeroMean, LinearMap.mkContinuous_apply]; rfl

/-- Right-inverse identity $\partial_u (\Pi_0 \partial_u^{-1} \Pi_0 a) = \Pi_0 a$ on
$H^s(\mathbb{T})$ for period $2\pi$. -/
theorem derivative_invDerivZeroMean {s : ℝ} (a : CircleSobolev s ℂ) :
    have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
    CircleSobolev.derivative (2 * π) le_rfl (invDerivZeroMean a) = projZeroMean a := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  rw [CircleSobolev.coeff_derivative, coeff_invDerivZeroMean, coeff_projZeroMean, smul_eq_mul]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hpi : (2 * (π : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hin : (I * (n : ℂ)) ≠ 0 := mul_ne_zero I_ne_zero (Int.cast_ne_zero.mpr hn)
    simp only [hn, ↓reduceIte]
    rw [← mul_assoc]
    have hfac : 2 * (π : ℂ) * I * (n : ℂ) / ((2 * π : ℝ) : ℂ) * (I * (n : ℂ))⁻¹ = 1 := by
      push_cast; field_simp [hpi, hin]
    rw [hfac, one_mul]

/-- The $L^2(\mathbb{T})$ Fourier sesquilinear pairing
$\langle a, b \rangle = 2\pi \sum_{n \in \mathbb{Z}} \hat{a}_n \overline{\hat{b}_n}$ for
$a \in H^s(\mathbb{T})$ and $b \in H^{-s}(\mathbb{T})$. -/
@[expose] def fourierPairing {s : ℝ} (a : CircleSobolev s ℂ) (b : CircleSobolev (-s) ℂ) : ℂ :=
  (2 * π : ℂ) * ∑' n : ℤ, a.coeff n * starRingEnd ℂ (b.coeff n)

/-- Definitional unfolding of `fourierPairing`. -/
theorem fourierPairing_def {s : ℝ} (a : CircleSobolev s ℂ) (b : CircleSobolev (-s) ℂ) :
    fourierPairing a b = (2 * π : ℂ) * ∑' n : ℤ, a.coeff n * starRingEnd ℂ (b.coeff n) := rfl

/-- Summability of Fourier pairing products $\hat{a}_n \overline{\hat{b}_n}$ for
$a \in H^s(\mathbb{T})$ and $b \in H^{-s}(\mathbb{T})$. -/
theorem summable_coeff_mul_conj {s : ℝ}
    (a : CircleSobolev s ℂ) (b : CircleSobolev (-s) ℂ) :
    Summable fun n : ℤ ↦ a.coeff n * starRingEnd ℂ (b.coeff n) := by
  refine Summable.of_norm_bounded
    (((CircleSobolev.hasSum_sq_weight_mul_norm_coeff a).summable.add
      (CircleSobolev.hasSum_sq_weight_mul_norm_coeff b).summable).mul_left (1 / 2)) fun n ↦ ?_
  rw [norm_mul, starRingEnd_apply, norm_star]
  have hw := CircleSobolev.weight_mul_weight_neg s n
  set x := CircleSobolev.weight s n * ‖a.coeff n‖
  set y := CircleSobolev.weight (-s) n * ‖b.coeff n‖
  have hxy : ‖a.coeff n‖ * ‖b.coeff n‖ = x * y := by
    calc ‖a.coeff n‖ * ‖b.coeff n‖ = 1 * (‖a.coeff n‖ * ‖b.coeff n‖) := by ring
      _ = x * y := by rw [← hw]; dsimp [x, y]; ring
  rw [hxy]; nlinarith [sq_nonneg (x - y)]

/-- Skew-symmetry of $\Pi_0 \partial_u^{-1} \Pi_0$ under the $L^2(\mathbb{T})$ Fourier pairing. -/
theorem invDerivZeroMean_fourierPairing_skew (a b : CircleSobolev 0 ℂ) :
    fourierPairing
      (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 0 + 1) (invDerivZeroMean a))
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0) b) =
      -fourierPairing a
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0 + 1) (invDerivZeroMean b)) := by
  simp only [fourierPairing, CircleSobolev.coeff_inclusion, coeff_invDerivZeroMean]
  rw [← mul_neg, ← tsum_neg]; congr 1
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [hn, ↓reduceIte, map_mul, map_inv₀, Complex.conj_I, map_intCast]; ring

/-- Real $L^2(\mathbb{T})$ inner product $\int_{-\pi}^{\pi} f(u) g(u)\,du$. -/
@[expose] def l2Inner (f g : ℝ → ℝ) : ℝ :=
  ∫ u in (-π)..π, f u * g u

/-- Definitional unfolding of `l2Inner`. -/
theorem l2Inner_def (f g : ℝ → ℝ) : l2Inner f g = ∫ u in (-π)..π, f u * g u := rfl

private lemma ii {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable f volume (-π) π :=
  hf.intervalIntegrable _ _

/-- Integration by parts $\int_{-\pi}^{\pi} f'(u) g(u)\,du = -\int_{-\pi}^{\pi} f(u) g'(u)\,du$
for $2\pi$-periodic $C^1$ functions on $\mathbb{R}$. -/
theorem l2Inner_deriv_left {f g : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * π)) (hg_per : Function.Periodic g (2 * π))
    (hf_diff : ∀ u, DifferentiableAt ℝ f u) (hf_cont : Continuous (deriv f))
    (hg_diff : ∀ u, DifferentiableAt ℝ g u) (hg_cont : Continuous (deriv g)) :
    l2Inner (deriv f) g = -l2Inner f (deriv g) := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -π) (b := π)
    (fun u _ ↦ (hf_diff u).hasDerivAt) (fun u _ ↦ (hg_diff u).hasDerivAt)
    (ii hf_cont) (ii hg_cont)
  have hf_bd : f π = f (-π) := by
    simpa [show -π + 2 * π = π by ring] using hf_per (-π)
  have hg_bd : g π = g (-π) := by
    simpa [show -π + 2 * π = π by ring] using hg_per (-π)
  simp only [l2Inner] at hibp ⊢; rw [hibp, hf_bd, hg_bd]; ring

private lemma iint_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ u in (-π)..π, (f u + g u) = (∫ u in (-π)..π, f u) + ∫ u in (-π)..π, g u :=
  intervalIntegral.integral_add (ii hf) (ii hg)

private lemma iint_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ u in (-π)..π, (f u - g u) = (∫ u in (-π)..π, f u) - ∫ u in (-π)..π, g u :=
  intervalIntegral.integral_sub (ii hf) (ii hg)

private lemma iint_eq_of_pointwise {f g : ℝ → ℝ} (h : ∀ u, f u = g u) :
    ∫ u in (-π)..π, f u = ∫ u in (-π)..π, g u :=
  intervalIntegral.integral_congr fun u _ ↦ h u

private theorem l2Inner_deriv_eq_zero {h : ℝ → ℝ} (hh_per : Function.Periodic h (2 * π))
    (hh_diff : ∀ u, DifferentiableAt ℝ h u) (hh_cont : Continuous (deriv h)) :
    l2Inner (fun _ ↦ 1) (deriv h) = 0 := by
  have h1 := l2Inner_deriv_left (fun _ ↦ rfl) hh_per
    (fun _ ↦ differentiableAt_const 1) (by simpa using continuous_const) hh_diff hh_cont
  simpa [l2Inner] using h1.symm

private theorem l2Inner_self_deriv_eq_zero {f : ℝ → ℝ} (hf_per : Function.Periodic f (2 * π))
    (hf_diff : ∀ u, DifferentiableAt ℝ f u) (hf_cont : Continuous (deriv f)) :
    l2Inner f (deriv f) = 0 := by
  have h := l2Inner_deriv_left hf_per hf_per hf_diff hf_cont hf_diff hf_cont
  have hcomm : l2Inner (deriv f) f = l2Inner f (deriv f) :=
    intervalIntegral.integral_congr fun u _ ↦ mul_comm _ _
  linarith

private lemma hasDerivAt_integral_cubic {f₀ f₁ f₂ f₃ : ℝ → ℝ}
    (h₀ : Continuous f₀) (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h₃ : Continuous f₃) :
    HasDerivAt (fun ε : ℝ ↦ ∫ u in (-π)..π, (f₀ u + ε * f₁ u + ε ^ 2 * f₂ u + ε ^ 3 * f₃ u))
      (∫ u in (-π)..π, f₁ u) 0 := by
  have heq : (fun ε : ℝ ↦ ∫ u in (-π)..π, (f₀ u + ε * f₁ u + ε ^ 2 * f₂ u + ε ^ 3 * f₃ u)) =
      fun ε : ℝ ↦ (∫ u in (-π)..π, f₀ u) + ε * (∫ u in (-π)..π, f₁ u) +
        ε ^ 2 * (∫ u in (-π)..π, f₂ u) + ε ^ 3 * (∫ u in (-π)..π, f₃ u) := by
    ext ε
    rw [iint_add (by fun_prop) (by fun_prop), iint_add (by fun_prop) (by fun_prop),
      iint_add h₀ (by fun_prop), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [heq]
  convert (((hasDerivAt_const (0 : ℝ) (∫ u in (-π)..π, f₀ u)).add
    ((hasDerivAt_id (0 : ℝ)).mul_const (∫ u in (-π)..π, f₁ u))).add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (∫ u in (-π)..π, f₂ u))).add
    ((hasDerivAt_pow 3 (0 : ℝ)).mul_const (∫ u in (-π)..π, f₃ u)) using 1
  · ext ε; simp
  · simp

/-! ### Nonlocal Fourier multiplier operators $T_h$, $T_h^{-1}$, $K_h$, $\mathcal{H}$, and
$\mathcal{K}_h$ -/

private def cothBound (h : ℝ) : ℝ := if h = 0 then 0 else 2 / (1 - Real.exp (-2 * |h|))

private theorem cothBound_nonneg (h : ℝ) : 0 ≤ cothBound h := by
  dsimp [cothBound]; split_ifs with hh
  · exact le_rfl
  · have hpos : 0 < |h| := abs_pos.mpr hh
    exact div_nonneg (by norm_num)
      (by linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * |h| < 0)])

private theorem abs_coth_mul_int_le (h : ℝ) (n : ℤ) : |Real.coth (h * n)| ≤ cothBound h := by
  by_cases hh : h = 0
  · subst hh; simp [cothBound]
  by_cases hn : n = 0
  · subst hn; simp [cothBound_nonneg h]
  have hhn : h * (n : ℝ) ≠ 0 := mul_ne_zero hh (Int.cast_ne_zero.mpr hn)
  have habs_ge : |h| ≤ |h * (n : ℝ)| := by
    rw [abs_mul]; exact le_mul_of_one_le_right (abs_nonneg h) (by exact_mod_cast Int.one_le_abs hn)
  set y := |h * (n : ℝ)|
  have hy_pos : 0 < y := abs_pos.mpr hhn
  have hcoth_abs : |Real.coth (h * n)| = Real.coth y := by
    rcases lt_or_gt_of_ne hhn with h0 | h0
    · have hy : y = -(h * (n : ℝ)) := abs_of_neg h0
      rw [hy, abs_of_neg (Real.coth_neg_of_neg h0), ← Real.coth_neg]
    · have hy : y = h * (n : ℝ) := abs_of_nonneg h0.le
      rw [hy, abs_of_nonneg (Real.coth_pos_of_pos h0).le]
  have hformula : Real.coth y = (1 + Real.exp (-2 * y)) / (1 - Real.exp (-2 * y)) := by
    rw [Real.coth_def, Real.cosh_eq, Real.sinh_eq]
    have hexp_ne : Real.exp (-y) ≠ 0 := Real.exp_ne_zero (-y)
    calc ((Real.exp y + Real.exp (-y)) / 2) / ((Real.exp y - Real.exp (-y)) / 2)
        = ((Real.exp y + Real.exp (-y)) * Real.exp (-y)) /
            ((Real.exp y - Real.exp (-y)) * Real.exp (-y)) := by field_simp [hexp_ne]
      _ = (Real.exp (y + -y) + Real.exp (-y + -y)) /
            (Real.exp (y + -y) - Real.exp (-y + -y)) := by
            rw [add_mul, sub_mul, ← Real.exp_add, ← Real.exp_add]
      _ = (1 + Real.exp (-2 * y)) / (1 - Real.exp (-2 * y)) := by
            rw [add_neg_cancel, Real.exp_zero, show -y + -y = -2 * y by ring]
  have hden_pos : 0 < 1 - Real.exp (-2 * y) := by rw [sub_pos, Real.exp_lt_one_iff]; linarith
  have hden_ge : 1 - Real.exp (-2 * |h|) ≤ 1 - Real.exp (-2 * y) := by
    linarith [Real.exp_le_exp.mpr (by linarith : -2 * y ≤ -2 * |h|)]
  have hnum_le : 1 + Real.exp (-2 * y) ≤ 2 := by
    linarith [Real.exp_le_one_iff.mpr (by linarith : -2 * y ≤ 0)]
  have hbound_pos : 0 < 1 - Real.exp (-2 * |h|) := by
    rw [sub_pos, Real.exp_lt_one_iff]; have := abs_pos.mpr hh; linarith
  rw [hcoth_abs, hformula]; simp only [cothBound, hh, ↓reduceIte]
  exact (div_le_div_of_nonneg_right hnum_le hden_pos.le).trans
    (div_le_div_of_nonneg_left (by norm_num) hbound_pos hden_ge)

/-- The nonlocal operator $T_h : H^s(\mathbb{T}) \to H^s(\mathbb{T})$ with Fourier symbol
$\widehat{(T_h)}_n = i \tanh(h n)$. -/
def opTh (h : ℝ) {s : ℝ} : CircleSobolev s ℂ →L[ℂ] CircleSobolev s ℂ :=
  diagOp0 (fun n ↦ I * (Real.tanh (h * n) : ℂ)) 1 fun n ↦ by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨(Real.neg_one_lt_tanh _).le, (Real.tanh_lt_one _).le⟩

/-- Fourier coefficients of `opTh h a`. -/
@[simp]
theorem coeff_opTh (h : ℝ) {s : ℝ} (a : CircleSobolev s ℂ) (n : ℤ) :
    (opTh h a).coeff n = (I * (Real.tanh (h * n) : ℂ)) * a.coeff n := coeff_diagOp0 _ _ _ a n

/-- The skew-adjoint operator $T_h^{-1} : H^s(\mathbb{T}) \to H^s(\mathbb{T})$ with Fourier
symbol $\widehat{(T_h^{-1})}_n = -i \coth(h n)$ for $n \ne 0$ and $0$ for $n = 0$. -/
def opThInv (h : ℝ) {s : ℝ} : CircleSobolev s ℂ →L[ℂ] CircleSobolev s ℂ :=
  diagOp0 (fun n ↦ if n = 0 then 0 else -I * (Real.coth (h * n) : ℂ)) (cothBound h) fun n ↦ by
    split_ifs
    · simpa using cothBound_nonneg h
    · simp [Complex.norm_real, Real.norm_eq_abs, abs_coth_mul_int_le h n]

/-- Fourier coefficients of `opThInv h a`. -/
@[simp]
theorem coeff_opThInv (h : ℝ) {s : ℝ} (a : CircleSobolev s ℂ) (n : ℤ) :
    (opThInv h a).coeff n = (if n = 0 then 0 else -I * (Real.coth (h * n) : ℂ)) * a.coeff n :=
  coeff_diagOp0 _ _ _ a n

/-- On zero-mean elements, `opThInv h` is a left inverse to `opTh h` for $h \ne 0$. -/
theorem opThInv_opTh {h : ℝ} (hh : h ≠ 0) {s : ℝ} (a : CircleSobolev s ℂ) :
    opThInv h (opTh h a) = projZeroMean a := by
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  simp only [coeff_opThInv, coeff_opTh, coeff_projZeroMean]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [hn, ↓reduceIte, Real.coth_eq_inv_tanh]
    have ht : Real.tanh (h * n) ≠ 0 := fun h0 ↦ mul_ne_zero hh (Int.cast_ne_zero.mpr hn)
      (Real.tanh_strictMono.injective (by simpa using h0))
    have htC : (Real.tanh (h * n) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    simp only [Complex.ofReal_inv]
    calc -I * (Real.tanh (h * n) : ℂ)⁻¹ * (I * (Real.tanh (h * n) : ℂ) * a.coeff n)
        = (-I * I) * ((Real.tanh (h * n) : ℂ)⁻¹ * (Real.tanh (h * n) : ℂ)) * a.coeff n := by ring
      _ = a.coeff n := by rw [neg_mul, I_mul_I, neg_neg, inv_mul_cancel₀ htC, one_mul, one_mul]

/-- The positive self-adjoint operator $K_h : H^t(\mathbb{T}) \to H^s(\mathbb{T})$ ($s + 1 \le t$)
with Fourier symbol $\widehat{(K_h)}_n = n \coth(h n)$ for $n \ne 0$ and $0$ for $n = 0$. -/
def opKh (h : ℝ) {s t : ℝ} (hst : s + 1 ≤ t) : CircleSobolev t ℂ →L[ℂ] CircleSobolev s ℂ :=
  diagOp1 (fun n ↦ if n = 0 then 0 else ((n : ℝ) * Real.coth (h * n) : ℂ)) (cothBound h)
    (fun n ↦ by
      split_ifs
      · simp [mul_nonneg (cothBound_nonneg h) (by positivity : (0 : ℝ) ≤ 1 + |(n : ℝ)|)]
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs]
        have h1 : |(n : ℝ)| ≤ 1 + |(n : ℝ)| := le_add_of_nonneg_left zero_le_one
        have hc := abs_coth_mul_int_le h n
        exact (mul_le_mul h1 hc (abs_nonneg _) (by positivity)).trans_eq (mul_comm _ _)) hst

/-- Fourier coefficients of `opKh h hst a`. -/
@[simp]
theorem coeff_opKh (h : ℝ) {s t : ℝ} (hst : s + 1 ≤ t) (a : CircleSobolev t ℂ) (n : ℤ) :
    (opKh h hst a).coeff n =
      (if n = 0 then 0 else ((n : ℝ) * Real.coth (h * n) : ℂ)) * a.coeff n :=
  coeff_diagOp1 _ _ _ hst a n

/-- Factorization identity $K_h = T_h^{-1} \partial_u$ on $H^t(\mathbb{T})$ ($s + 1 \le t$). -/
theorem opKh_eq_opThInv_comp_derivative (h : ℝ) {s t : ℝ} (hst : s + 1 ≤ t)
    (a : CircleSobolev t ℂ) :
    have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
    opKh h hst a = opThInv h (CircleSobolev.derivative (2 * π) hst a) := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  simp only [coeff_opKh, coeff_opThInv, CircleSobolev.coeff_derivative, smul_eq_mul]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hpi : (2 * (π : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    simp only [hn, ↓reduceIte]; push_cast
    calc (n : ℂ) * (Real.coth (h * n) : ℂ) * a.coeff n
        = (-I * I) * (n : ℂ) * (Real.coth (h * n) : ℂ) * a.coeff n := by
          rw [neg_mul, I_mul_I, neg_neg, one_mul]
      _ = -I * (Real.coth (h * n) : ℂ) *
            (2 * (π : ℂ) * I * (n : ℂ) / (2 * (π : ℂ)) * a.coeff n) := by field_simp [hpi]

/-- The periodic Hilbert transform $\mathcal{H} : H^s(\mathbb{T}) \to H^s(\mathbb{T})$ with
Fourier symbol $\widehat{\mathcal{H}}_n = i\,\mathrm{sgn}(n)$. -/
def opHilbert {s : ℝ} : CircleSobolev s ℂ →L[ℂ] CircleSobolev s ℂ :=
  diagOp0 (fun n ↦ I * (Int.sign n : ℂ)) 1 fun n ↦ by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
    cases n with
    | ofNat k => cases k <;> simp
    | negSucc k => simp

/-- Fourier coefficients of `opHilbert a`. -/
@[simp]
theorem coeff_opHilbert {s : ℝ} (a : CircleSobolev s ℂ) (n : ℤ) :
    (opHilbert a).coeff n = (I * (Int.sign n : ℂ)) * a.coeff n := coeff_diagOp0 _ _ _ a n

/-- The intermediate long-wave operator $\mathcal{K}_h : H^t(\mathbb{T}) \to H^s(\mathbb{T})$
($s + 1 \le t$) with Fourier symbol $n \coth(h n)$ for $n \ne 0$ and $h^{-1}$ for $n = 0$. -/
def opILW (h : ℝ) {s t : ℝ} (hst : s + 1 ≤ t) : CircleSobolev t ℂ →L[ℂ] CircleSobolev s ℂ :=
  diagOp1 (fun n ↦ if n = 0 then (h⁻¹ : ℂ) else ((n : ℝ) * Real.coth (h * n) : ℂ))
    (|h⁻¹| + cothBound h)
    (fun n ↦ by
      split_ifs with hn
      · subst hn; simp [le_add_of_nonneg_right (cothBound_nonneg h)]
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs]
        have h1 : |(n : ℝ)| ≤ 1 + |(n : ℝ)| := le_add_of_nonneg_left zero_le_one
        have hc : |Real.coth (h * n)| ≤ |h⁻¹| + cothBound h := by
          linarith [abs_coth_mul_int_le h n, abs_nonneg (h⁻¹)]
        exact (mul_le_mul h1 hc (abs_nonneg _) (by positivity)).trans_eq (mul_comm _ _)) hst

/-- Fourier coefficients of `opILW h hst a`. -/
@[simp]
theorem coeff_opILW (h : ℝ) {s t : ℝ} (hst : s + 1 ≤ t) (a : CircleSobolev t ℂ) (n : ℤ) :
    (opILW h hst a).coeff n =
      (if n = 0 then (h⁻¹ : ℂ) else ((n : ℝ) * Real.coth (h * n) : ℂ)) * a.coeff n :=
  coeff_diagOp1 _ _ _ hst a n

/-- Decomposition $\mathcal{K}_h a = K_h a + h^{-1} \hat{a}_0$ relating $\mathcal{K}_h$ to $K_h$. -/
theorem opILW_eq_opKh_add_mean (h : ℝ) {s t : ℝ} (hst : s + 1 ≤ t) (a : CircleSobolev t ℂ) :
    opILW h hst a = opKh h hst a + h⁻¹ • CircleSobolev.single 0 (a.coeff 0) := by
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  simp only [coeff_opILW, CircleSobolev.coeff_add, Pi.add_apply, coeff_opKh,
    CircleSobolev.coeff_real_smul, CircleSobolev.coeff_single]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn]

/-! ### Self-adjointness, positivity, deep-water limit, and shallow-water expansion -/

/-- Symmetry (self-adjointness) of $K_h$ with respect to the $L^2(\mathbb{T})$ Fourier pairing. -/
theorem opKh_fourierPairing_symm (h : ℝ) {s t₁ t₂ : ℝ} (hst₁ : s + 1 ≤ t₁)
    (hst₂ : -s + 1 ≤ t₂) (a : CircleSobolev t₁ ℂ) (b : CircleSobolev t₂ ℂ) :
    fourierPairing (opKh h hst₁ a) (CircleSobolev.inclusion (by linarith : -s ≤ t₂) b) =
      fourierPairing (CircleSobolev.inclusion (by linarith : s ≤ t₁) a) (opKh h hst₂ b) := by
  simp only [fourierPairing, coeff_opKh, CircleSobolev.coeff_inclusion]; congr 1
  refine tsum_congr fun n ↦ ?_; split_ifs
  · simp
  · simp [Complex.conj_ofReal]; ring

/-- Positivity $\mathrm{Re}\,\langle K_h a, a \rangle_{L^2(\mathbb{T})} \ge 0$ for all $h > 0$ and
$a \in H^1(\mathbb{T})$. -/
theorem opKh_fourierPairing_nonneg {h : ℝ} (hh : 0 < h) (a : CircleSobolev 1 ℂ) :
    0 ≤ (fourierPairing (opKh h (by norm_num : (0 : ℝ) + 1 ≤ 1) a)
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) a)).re := by
  have hs := summable_coeff_mul_conj (opKh h (by norm_num : (0 : ℝ) + 1 ≤ 1) a)
    (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) a)
  have hre : (fourierPairing (opKh h (by norm_num : (0 : ℝ) + 1 ≤ 1) a)
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) a)).re =
      (2 * π) * ∑' n : ℤ,
        ((opKh h (by norm_num : (0 : ℝ) + 1 ≤ 1) a).coeff n * starRingEnd ℂ (a.coeff n)).re := by
    dsimp [fourierPairing]
    have hpi : (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) := by push_cast; ring
    rw [hpi, Complex.re_ofReal_mul, Complex.re_tsum hs]
    simp only [CircleSobolev.coeff_inclusion]
  rw [hre]; refine mul_nonneg Real.two_pi_pos.le (tsum_nonneg fun n ↦ ?_); simp only [coeff_opKh]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [hn, ↓reduceIte]
    rw [← Complex.ofReal_mul, mul_assoc, Complex.re_ofReal_mul, mul_comm (a.coeff n) _,
      ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    refine mul_nonneg ?_ (Complex.normSq_nonneg _)
    have hmul : (n : ℝ) * Real.coth (h * n) = h⁻¹ * Real.mulCoth (h * n) := by
      rw [Real.mulCoth_of_ne_zero (mul_ne_zero hh.ne' (Int.cast_ne_zero.mpr hn))]
      field_simp [hh.ne']
    rw [hmul]; exact mul_nonneg (inv_nonneg.mpr hh.le) (Real.mulCoth_pos _).le

/-- Skew-symmetry of $T_h^{-1}$ under the $L^2(\mathbb{T})$ Fourier pairing. -/
theorem opThInv_fourierPairing_skew (h : ℝ) (a b : CircleSobolev 0 ℂ) :
    fourierPairing (opThInv h a) (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0) b) =
      -fourierPairing a (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0) (opThInv h b)) := by
  simp only [fourierPairing, CircleSobolev.coeff_inclusion, coeff_opThInv]
  rw [← mul_neg, ← tsum_neg]; congr 1
  refine tsum_congr fun n ↦ ?_; split_ifs
  · simp
  · simp [Complex.conj_ofReal]; ring

/-- Deep-water limit $\widehat{(T_h^{-1} a)}_n \to -\widehat{(\mathcal{H} a)}_n$ as
$h \to +\infty$. -/
theorem tendsto_opThInv_coeff_atTop {s : ℝ} (a : CircleSobolev s ℂ) (n : ℤ) :
    Tendsto (fun h : ℝ ↦ (opThInv h a).coeff n) atTop (𝓝 (-(opHilbert a).coeff n)) := by
  simp only [coeff_opThInv, coeff_opHilbert]
  cases n with
  | ofNat k => cases k with
    | zero => simp
    | succ k =>
      have hn : ((k + 1 : ℕ) : ℤ) ≠ 0 := by positivity
      have hnR : (0 : ℝ) < (((k + 1 : ℕ) : ℤ) : ℝ) := by rw [Int.cast_natCast]; positivity
      have hlim := Real.tendsto_coth_atTop.comp (Tendsto.atTop_mul_const hnR tendsto_id)
      refine (((tendsto_const_nhds (x := -I)).mul
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim)).mul_const
        (a.coeff (Int.ofNat (k + 1)))).congr (fun h ↦ ?_) |>.trans ?_
      · simp only [Function.comp_def, Int.ofNat_eq_natCast, hn, ↓reduceIte, id_eq]
      · simp
  | negSucc k =>
    have hn0 : Int.negSucc k ≠ 0 := Int.negSucc_ne_zero k
    have hnR : ((Int.negSucc k : ℤ) : ℝ) < 0 := Int.cast_lt_zero.mpr (Int.negSucc_lt_zero k)
    have hlim := Real.tendsto_coth_atBot.comp (Tendsto.atTop_mul_const_of_neg hnR tendsto_id)
    refine (((tendsto_const_nhds (x := -I)).mul
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim)).mul_const
      (a.coeff (Int.negSucc k))).congr (fun h ↦ ?_) |>.trans ?_
    · simp only [Function.comp_def, hn0, ↓reduceIte, id_eq]
    · simp

/-- Deep-water limit $\widehat{(K_h a)}_n \to |n|\,\hat{a}_n$ as $h \to +\infty$. -/
theorem tendsto_opKh_coeff_atTop {s t : ℝ} (hst : s + 1 ≤ t) (a : CircleSobolev t ℂ) (n : ℤ) :
    Tendsto (fun h : ℝ ↦ (opKh h hst a).coeff n) atTop
      (𝓝 (((|(n : ℝ)| : ℝ) : ℂ) * a.coeff n)) := by
  simp only [coeff_opKh]
  cases n with
  | ofNat k => cases k with
    | zero => simp
    | succ k =>
      have hn : ((k + 1 : ℕ) : ℤ) ≠ 0 := by positivity
      have hnR : (0 : ℝ) < (((k + 1 : ℕ) : ℤ) : ℝ) := by rw [Int.cast_natCast]; positivity
      have hlim := Real.tendsto_coth_atTop.comp (Tendsto.atTop_mul_const hnR tendsto_id)
      have h1 := (tendsto_const_nhds (x := (((k + 1 : ℕ) : ℤ) : ℝ))).mul hlim
      refine ((Complex.continuous_ofReal.continuousAt.tendsto.comp h1).mul_const
        (a.coeff (Int.ofNat (k + 1)))).congr (fun h ↦ ?_) |>.trans ?_
      · simp only [Function.comp_def, Int.ofNat_eq_natCast, hn, ↓reduceIte, id_eq,
          Complex.ofReal_mul]
      · have habs : |(((k + 1 : ℕ) : ℤ) : ℝ)| = (((k + 1 : ℕ) : ℤ) : ℝ) := abs_of_pos hnR
        rw [mul_one, Int.ofNat_eq_natCast, habs]
  | negSucc k =>
    have hn0 : Int.negSucc k ≠ 0 := Int.negSucc_ne_zero k
    have hnR : ((Int.negSucc k : ℤ) : ℝ) < 0 := Int.cast_lt_zero.mpr (Int.negSucc_lt_zero k)
    have hlim := Real.tendsto_coth_atBot.comp (Tendsto.atTop_mul_const_of_neg hnR tendsto_id)
    have h1 := (tendsto_const_nhds (x := ((Int.negSucc k : ℤ) : ℝ))).mul hlim
    refine ((Complex.continuous_ofReal.continuousAt.tendsto.comp h1).mul_const
      (a.coeff (Int.negSucc k))).congr (fun h ↦ ?_) |>.trans ?_
    · simp only [Function.comp_def, hn0, ↓reduceIte, id_eq, Complex.ofReal_mul]
    · have habs : |((Int.negSucc k : ℤ) : ℝ)| = -((Int.negSucc k : ℤ) : ℝ) := abs_of_neg hnR
      rw [mul_neg_one]
      exact le_of_eq (congrArg (fun r : ℝ ↦ 𝓝 ((r : ℂ) * a.coeff (Int.negSucc k))) habs.symm)

private lemma mulCoth_taylor_bound {u : ℝ} (hu : |u| ≤ 1) :
    |Real.mulCoth u - 1 - (1 / 3 : ℝ) * u ^ 2| ≤ 72 * |u| ^ 4 := by
  by_cases hu0 : u = 0
  · subst hu0; simp
  let g : ℝ → ℝ := fun t ↦
    t * (1 + Real.exp (-2 * t)) - (1 + (1 / 3 : ℝ) * t ^ 2) * (1 - Real.exp (-2 * t))
  let g₁ : ℝ → ℝ := fun t ↦ 1 - Real.exp (-2 * t) - (2 / 3 : ℝ) * t -
    (4 / 3 : ℝ) * t * Real.exp (-2 * t) - (2 / 3 : ℝ) * t ^ 2 * Real.exp (-2 * t)
  let g₂ : ℝ → ℝ := fun t ↦ (2 / 3 : ℝ) * Real.exp (-2 * t) - (2 / 3 : ℝ) +
    (4 / 3 : ℝ) * t * Real.exp (-2 * t) + (4 / 3 : ℝ) * t ^ 2 * Real.exp (-2 * t)
  let g₃ : ℝ → ℝ := fun t ↦ -(8 / 3 : ℝ) * t ^ 2 * Real.exp (-2 * t)
  have he : ∀ t : ℝ, HasDerivAt (fun x ↦ Real.exp (-2 * x)) (-2 * Real.exp (-2 * t)) t := fun t ↦ by
    simpa [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_exp (-2 * t)).comp t ((hasDerivAt_id t).const_mul (-2))
  have hg_d : ∀ t, HasDerivAt g (g₁ t) t := fun t ↦ by
    have h := ((hasDerivAt_id t).mul ((he t).const_add 1)).sub
      (((hasDerivAt_pow 2 t).const_mul (1 / 3 : ℝ) |>.const_add 1).mul
        ((he t).const_sub 1))
    convert h using 1
    · ext x; simp [g]
    · simp only [g₁, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have hg₁_d : ∀ t, HasDerivAt g₁ (g₂ t) t := fun t ↦ by
    have h := (((((he t).const_sub 1).sub ((hasDerivAt_id t).const_mul (2 / 3 : ℝ))).sub
      (((hasDerivAt_id t).const_mul (4 / 3 : ℝ)).mul (he t))).sub
      (((hasDerivAt_pow 2 t).const_mul (2 / 3 : ℝ)).mul (he t)))
    have hfn : ((((fun x ↦ 1 - Real.exp (-2 * x)) - fun y : ℝ ↦ (2 / 3 : ℝ) * id y) -
        (fun y : ℝ ↦ (4 / 3 : ℝ) * id y) * fun x ↦ Real.exp (-2 * x)) -
        (fun y : ℝ ↦ (2 / 3 : ℝ) * y ^ 2) * fun x ↦ Real.exp (-2 * x)) = g₁ := by
      ext x; simp only [g₁, Pi.sub_apply, Pi.mul_apply, id_eq]
    rw [hfn] at h
    convert h using 1
    simp only [g₂, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have hg₂_d : ∀ t, HasDerivAt g₂ (g₃ t) t := fun t ↦ by
    have h := (((((he t).const_mul (2 / 3 : ℝ)).sub_const (2 / 3 : ℝ)).add
      (((hasDerivAt_id t).const_mul (4 / 3 : ℝ)).mul (he t))).add
      (((hasDerivAt_pow 2 t).const_mul (4 / 3 : ℝ)).mul (he t)))
    have hval : 2 / 3 * (-2 * Real.exp (-2 * t)) +
        (4 / 3 * 1 * Real.exp (-2 * t) + 4 / 3 * id t * (-2 * Real.exp (-2 * t))) +
        (4 / 3 * ((2 : ℕ) * t ^ (2 - 1)) * Real.exp (-2 * t) +
          4 / 3 * t ^ 2 * (-2 * Real.exp (-2 * t))) = g₃ t := by
      simp only [g₃, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
    rwa [hval] at h
  have hexp2 : Real.exp 2 ≤ 16 := by
    have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    rw [Real.exp_neg] at hhalf
    have hpos : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hhalf
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 4 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    rw [show (2 : ℝ) = (4 : ℕ) * (1 / 2 : ℝ) by norm_num, Real.exp_nat_mul]
    calc Real.exp (1 / 2 : ℝ) ^ 4 = (Real.exp (1 / 2 : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ 4 ^ 2 := by nlinarith [sq_nonneg (Real.exp (1 / 2 : ℝ))]
      _ = 16 := by norm_num
  have ht_le : ∀ t ∈ Set.uIcc (0 : ℝ) u, |t| ≤ |u| := fun t ht ↦ by
    rcases Set.mem_uIcc.mp ht with ⟨h0, htu⟩ | ⟨htu, h0⟩
    · rwa [abs_of_nonneg h0, abs_of_nonneg (h0.trans htu)]
    · rw [abs_of_nonpos h0, abs_of_nonpos (htu.trans h0)]; linarith
  have hg₃_b : ∀ x ∈ Set.uIcc (0 : ℝ) u, ‖g₃ x‖ ≤ 48 * |u| ^ 2 := fun x hx ↦ by
    have hx1 : -1 ≤ x := by linarith [(abs_le.mp ((ht_le x hx).trans hu)).1]
    have hexpx : Real.exp (-2 * x) ≤ 16 := (Real.exp_le_exp.mpr (by linarith)).trans hexp2
    rw [Real.norm_eq_abs]; simp only [g₃]; rw [abs_mul, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 8 / 3), abs_pow, abs_of_pos (Real.exp_pos _)]
    have hsq : |x| ^ 2 ≤ |u| ^ 2 := by nlinarith [ht_le x hx, abs_nonneg x, abs_nonneg u]
    nlinarith [Real.exp_pos (-2 * x)]
  have hg₂_b : ∀ t ∈ Set.uIcc (0 : ℝ) u, ‖g₂ t‖ ≤ 48 * |u| ^ 3 := fun t ht ↦ by
    have h2 := (convex_uIcc 0 u).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ ↦ (hg₂_d x).hasDerivWithinAt) hg₃_b Set.left_mem_uIcc ht
    have hg₂0 : g₂ 0 = 0 := by simp [g₂]
    rw [hg₂0, sub_zero, sub_zero, Real.norm_eq_abs] at h2
    exact h2.trans ((mul_le_mul_of_nonneg_left (ht_le t ht)
      (by positivity : (0 : ℝ) ≤ 48 * |u| ^ 2)).trans_eq (by ring))
  have hg₁_b : ∀ t ∈ Set.uIcc (0 : ℝ) u, ‖g₁ t‖ ≤ 48 * |u| ^ 4 := fun t ht ↦ by
    have h1 := (convex_uIcc 0 u).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ ↦ (hg₁_d x).hasDerivWithinAt) hg₂_b Set.left_mem_uIcc ht
    have hg₁0 : g₁ 0 = 0 := by simp [g₁]
    rw [hg₁0, sub_zero, sub_zero, Real.norm_eq_abs] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left (ht_le t ht)
      (by positivity : (0 : ℝ) ≤ 48 * |u| ^ 3)).trans_eq (by ring))
  have hg_b : |g u| ≤ 48 * |u| ^ 5 := by
    have h0 := (convex_uIcc 0 u).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ ↦ (hg_d x).hasDerivWithinAt) hg₁_b Set.left_mem_uIcc Set.right_mem_uIcc
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h0
    exact h0.trans_eq (by ring)
  have hchord : (2 / 3 : ℝ) ≤ Real.expChordTwo u := by
    rw [Real.expChordTwo_of_ne_zero hu0]
    rcases lt_or_gt_of_ne hu0 with hlt | hgt
    · rw [le_div_iff_of_neg hlt]; linarith [Real.add_one_le_exp (-2 * u)]
    · have hu1 : u ≤ 1 := (abs_le.mp hu).2
      have hinv : Real.exp (-2 * u) ≤ (1 + 2 * u)⁻¹ := by
        rw [show -2 * u = -(2 * u) by ring, Real.exp_neg]
        exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (2 * u)])
      rw [le_div_iff₀ hgt]
      have h1 : 2 * u / (1 + 2 * u) ≤ 1 - Real.exp (-2 * u) := by
        rw [div_le_iff₀ (by linarith)]; nlinarith [mul_inv_cancel₀ (by linarith : 1 + 2 * u ≠ 0)]
      have h2 : (2 / 3 : ℝ) * u ≤ 2 * u / (1 + 2 * u) := by
        rw [le_div_iff₀ (by linarith)]; nlinarith
      linarith
  have habs_id : |u| * Real.expChordTwo u * |Real.mulCoth u - 1 - (1 / 3 : ℝ) * u ^ 2| = |g u| := by
    have hid : u * Real.expChordTwo u * (Real.mulCoth u - 1 - (1 / 3 : ℝ) * u ^ 2) = g u := by
      calc u * Real.expChordTwo u * (Real.mulCoth u - 1 - (1 / 3 : ℝ) * u ^ 2)
          = u * (Real.mulCoth u * Real.expChordTwo u) -
              (1 + (1 / 3 : ℝ) * u ^ 2) * (u * Real.expChordTwo u) := by ring
        _ = g u := by rw [Real.mulCoth_mul_expChordTwo, Real.mul_expChordTwo]
    rw [← hid, abs_mul, abs_mul, abs_of_pos (Real.expChordTwo_pos u)]
  have hu_pos : 0 < |u| := abs_pos.mpr hu0
  have hmul_le : |u| * (2 / 3 : ℝ) * |Real.mulCoth u - 1 - (1 / 3 : ℝ) * u ^ 2| ≤
      |u| * (2 / 3 : ℝ) * (72 * |u| ^ 4) := by
    calc |u| * (2 / 3 : ℝ) * |Real.mulCoth u - 1 - (1 / 3 : ℝ) * u ^ 2|
        ≤ |u| * Real.expChordTwo u * |Real.mulCoth u - 1 - (1 / 3 : ℝ) * u ^ 2| := by gcongr
      _ = |g u| := habs_id
      _ ≤ 48 * |u| ^ 5 := hg_b
      _ = |u| * (2 / 3 : ℝ) * (72 * |u| ^ 4) := by ring
  exact le_of_mul_le_mul_left hmul_le (by positivity)

/-- Shallow-water asymptotic expansion
$\widehat{(\mathcal{K}_h a)}_n - h^{-1} \hat{a}_n = \frac{1}{3} h n^2 \hat{a}_n + O(h^3)$ as
$h \to 0$ (`app-B`). -/
theorem isBigO_opILW_sub_inv_coeff_nhdsNE_zero {s t : ℝ} (hst : s + 1 ≤ t)
    (a : CircleSobolev t ℂ) (n : ℤ) :
    (fun h : ℝ ↦ (opILW h hst a).coeff n - (h⁻¹ : ℂ) * a.coeff n -
      ((1 / 3 : ℝ) * h * (n : ℝ) ^ 2 : ℂ) * a.coeff n) =O[𝓝[≠] (0 : ℝ)]
      fun h : ℝ ↦ h ^ 3 := by
  rcases eq_or_ne n 0 with rfl | hn
  · refine (isBigO_zero (fun h : ℝ ↦ h ^ 3) (𝓝[≠] (0 : ℝ))).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with h _; simp
  · refine IsBigO.of_bound (72 * |(n : ℝ)| ^ 4 * ‖a.coeff n‖) ?_
    have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    filter_upwards [nhdsWithin_le_nhds
        (Metric.ball_mem_nhds (0 : ℝ) (inv_pos.mpr (abs_pos.mpr hnR))),
      self_mem_nhdsWithin] with h hh_ball hh0
    rw [Set.mem_compl_singleton_iff] at hh0
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh_ball
    have hhn_le : |h * (n : ℝ)| ≤ 1 := by
      rw [abs_mul, mul_comm]
      exact (mul_le_mul_of_nonneg_left hh_ball.le (abs_nonneg _)).trans_eq
        (mul_inv_cancel₀ (abs_ne_zero.mpr hnR))
    have hcoeff : (opILW h hst a).coeff n - (h⁻¹ : ℂ) * a.coeff n -
        ((1 / 3 : ℝ) * h * (n : ℝ) ^ 2 : ℂ) * a.coeff n =
        ((h⁻¹ * (Real.mulCoth (h * n) - 1 - (1 / 3 : ℝ) * (h * n) ^ 2) : ℝ) : ℂ) *
          a.coeff n := by
      simp only [coeff_opILW, hn, ↓reduceIte, Real.mulCoth_of_ne_zero (mul_ne_zero hh0 hnR)]
      push_cast; field_simp [hh0]
    rw [hcoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_inv, Real.norm_eq_abs,
      abs_pow]
    have ht : |Real.mulCoth (h * n) - 1 - (1 / 3 : ℝ) * (h * n) ^ 2| ≤
        72 * (|h| ^ 4 * |(n : ℝ)| ^ 4) :=
      (mulCoth_taylor_bound hhn_le).trans_eq (by rw [abs_mul]; ring)
    calc |h|⁻¹ * |Real.mulCoth (h * n) - 1 - (1 / 3 : ℝ) * (h * n) ^ 2| * ‖a.coeff n‖
        ≤ |h|⁻¹ * (72 * (|h| ^ 4 * |(n : ℝ)| ^ 4)) * ‖a.coeff n‖ := by gcongr
      _ = 72 * |(n : ℝ)| ^ 4 * ‖a.coeff n‖ * |h| ^ 3 * (|h| * |h|⁻¹) := by ring
      _ = 72 * |(n : ℝ)| ^ 4 * ‖a.coeff n‖ * |h| ^ 3 := by
          rw [mul_inv_cancel₀ (abs_ne_zero.mpr hh0), mul_one]

/-- Parameter derivative identity $\partial_h (-i \coth(h n)) = -(-i \coth(h n)) \cdot
\partial_h (i \tanh(h n)) \cdot (-i \coth(h n))$ for $h \ne 0$ and $n \ne 0$ (`appendix`). -/
theorem hasDerivAt_opThInv_symbol {h : ℝ} (hh : h ≠ 0) {n : ℤ} (hn : n ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ -I * (Real.coth (t * n) : ℂ))
      (-((-I * (Real.coth (h * n) : ℂ)) * (I * ((n : ℝ) / Real.cosh (h * n) ^ 2 : ℝ)) *
        (-I * (Real.coth (h * n) : ℂ)))) h := by
  have hhn : h * (n : ℝ) ≠ 0 := mul_ne_zero hh (Int.cast_ne_zero.mpr hn)
  have hd_real : HasDerivAt (fun t : ℝ ↦ Real.coth (t * n))
      (-1 / Real.sinh (h * n) ^ 2 * (n : ℝ)) h := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_coth hhn).comp h ((hasDerivAt_id h).mul_const (n : ℝ))
  have hd_ofReal : HasDerivAt (fun t : ℝ ↦ (Real.coth (t * n) : ℂ))
      ((-1 / Real.sinh (h * n) ^ 2 * (n : ℝ) : ℝ) : ℂ) h := hd_real.ofReal_comp
  convert hd_ofReal.const_mul (-I) using 1
  have hsh : (Real.sinh (h * n) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sinh_ne_zero.mpr hhn)
  have hch : (Real.cosh (h * n) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.cosh_pos (h * n)).ne'
  rw [Real.coth_def]
  simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_pow,
    Complex.ofReal_mul, Complex.ofReal_intCast]
  field_simp [hsh, hch]; simp only [sq, I_mul_I]; ring

/-! ### Sobolev Multiplication, Operator Reality, and Pairing Identities -/

/-- Pointwise multiplication on $H^s(\mathbb{T}; \mathbb{C})$ for $s > 1/2$ via discrete
convolution of Fourier coefficients (`CircleSobolev.convolution`). -/
@[expose] def sobolevMul {s : ℝ} (hs : 1 / 2 < s) :
    CircleSobolev s ℂ →L[ℂ] CircleSobolev s ℂ →L[ℂ] CircleSobolev s ℂ :=
  CircleSobolev.convolution hs (.mul ℂ ℂ)

/-- Fourier coefficients of `sobolevMul hs a b`. -/
theorem coeff_sobolevMul_apply {s : ℝ} (hs : 1 / 2 < s)
    (a b : CircleSobolev s ℂ) (n : ℤ) :
    (sobolevMul hs a b).coeff n = ∑' m : ℤ, a.coeff (n - m) * b.coeff m :=
  CircleSobolev.coeff_convolution_apply hs (.mul ℂ ℂ) a b n

/-- Commutativity of `sobolevMul`. -/
theorem sobolevMul_comm {s : ℝ} (hs : 1 / 2 < s) (a b : CircleSobolev s ℂ) :
    sobolevMul hs a b = sobolevMul hs b a := by
  apply CircleSobolev.toContinuousMap_injective (2 * π) hs
  ext x
  simp only [sobolevMul, CircleSobolev.toContinuousMap_convolution_apply,
    ContinuousLinearMap.mul_apply']
  exact mul_comm _ _

/-- `sobolevMul` preserves real-valuedness. -/
theorem isRealValued_sobolevMul {s : ℝ} (hs : 1 / 2 < s) {a b : CircleSobolev s ℂ}
    (ha : IsRealValued a) (hb : IsRealValued b) : IsRealValued (sobolevMul hs a b) := by
  intro n
  have hs1 := Complex.conjCLE.toContinuousLinearMap.hasSum
    (CircleSobolev.hasSum_coeff_convolution hs (.mul ℂ ℂ) a b n)
  have hs2 : HasSum (fun m : ℤ ↦ Complex.conjCLE ((ContinuousLinearMap.mul ℂ ℂ)
      (a.coeff (n - m)) (b.coeff m))) ((sobolevMul hs a b).coeff (-n)) := by
    have hneg := (Equiv.neg ℤ).hasSum_iff.mpr
      (CircleSobolev.hasSum_coeff_convolution hs (.mul ℂ ℂ) a b (-n))
    refine hneg.congr_fun fun m ↦ ?_
    simp only [Function.comp_def, Equiv.neg_apply, ContinuousLinearMap.mul_apply',
      Complex.conjCLE_apply, sub_neg_eq_add, show -n + m = -(n - m) by ring, ha (n - m), hb m,
      map_mul]
  exact hs2.unique hs1

/-- Sobolev Leibniz rule for `sobolevMul`. -/
theorem derivative_sobolevMul {s t : ℝ} (ht : 1 / 2 < t) (h : t + 1 ≤ s)
    (a b : CircleSobolev s ℂ) :
    CircleSobolev.derivative (2 * π) h (sobolevMul (by linarith) a b) =
      sobolevMul ht (CircleSobolev.derivative (2 * π) h a)
        (CircleSobolev.inclusion (by linarith) b) +
      sobolevMul ht (CircleSobolev.inclusion (by linarith) a)
        (CircleSobolev.derivative (2 * π) h b) := by
  apply CircleSobolev.toContinuousMap_injective (2 * π) ht
  ext x
  induction x using QuotientAddGroup.induction_on with
  | H u =>
    have hs : 1 / 2 < s := by linarith
    have hdL := CircleSobolev.hasDerivAt_toContinuousMap (2 * π) ht h (sobolevMul hs a b) u
    have hda := CircleSobolev.hasDerivAt_toContinuousMap (2 * π) ht h a u
    have hdb := CircleSobolev.hasDerivAt_toContinuousMap (2 * π) ht h b u
    have hprod := hda.mul hdb
    have heq : (fun y : ℝ ↦ CircleSobolev.toContinuousMap (2 * π) hs
        (sobolevMul hs a b) (y : AddCircle (2 * π))) =ᶠ[𝓝 u]
        ((fun y : ℝ ↦ CircleSobolev.toContinuousMap (2 * π) (by linarith) a y) *
          (fun y : ℝ ↦ CircleSobolev.toContinuousMap (2 * π) (by linarith) b y)) := by
      refine Eventually.of_forall fun y ↦ ?_
      simp [sobolevMul, CircleSobolev.toContinuousMap_convolution_apply]
    have huniq := hdL.unique (hprod.congr_of_eventuallyEq heq)
    simpa [sobolevMul, CircleSobolev.toContinuousMap_convolution_apply,
      CircleSobolev.toContinuousMap_inclusion] using huniq

private lemma fourierPairing_sobolevMul_rhs_eq {s : ℝ} (hs : 1 / 2 < s) (hs0 : 0 ≤ s)
    (a b c : CircleSobolev s ℂ) (hb : IsRealValued b)
    (g : ℤ × ℤ → ℂ)
    (hg : g = fun p ↦ c.coeff (p.1 + p.2) * starRingEnd ℂ (b.coeff p.2) *
      starRingEnd ℂ (a.coeff p.1))
    (hgs : Summable g) :
    (∑' p : ℤ × ℤ, g p) = ∑' k : ℤ,
      (CircleSobolev.inclusion hs0 (sobolevMul hs c b)).coeff k *
        starRingEnd ℂ ((CircleSobolev.inclusion (by linarith : -(0 : ℝ) ≤ s) a).coeff k) := by
  subst hg
  rw [hgs.tsum_prod' fun k ↦ hgs.prod_factor k]
  refine tsum_congr fun k ↦ ?_
  simp only [CircleSobolev.coeff_inclusion, coeff_sobolevMul_apply]
  have hsum_c : Summable fun m : ℤ ↦ c.coeff (k - m) * b.coeff m :=
    (CircleSobolev.hasSum_coeff_convolution hs (.mul ℂ ℂ) c b k).summable
  rw [← hsum_c.tsum_mul_right (starRingEnd ℂ (a.coeff k)), ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  simp only [Equiv.neg_apply, ← sub_eq_add_neg, hb m, starRingEnd_self_apply]

/-- Moving a real-valued factor `b` across the $L^2(\mathbb{T})$ Fourier pairing of
`sobolevMul`. -/
theorem fourierPairing_sobolevMul {s : ℝ} (hs : 1 / 2 < s) (hs0 : 0 ≤ s)
    (a b c : CircleSobolev s ℂ) (hb : IsRealValued b) :
    fourierPairing (CircleSobolev.inclusion hs0 c)
        (CircleSobolev.inclusion (by linarith : -(0 : ℝ) ≤ s) (sobolevMul hs a b)) =
      fourierPairing (CircleSobolev.inclusion hs0 (sobolevMul hs c b))
        (CircleSobolev.inclusion (by linarith : -(0 : ℝ) ≤ s) a) := by
  let g : ℤ × ℤ → ℂ :=
    fun p ↦ c.coeff (p.1 + p.2) * starRingEnd ℂ (b.coeff p.2) * starRingEnd ℂ (a.coeff p.1)
  have hcw : ∀ n : ℤ, ‖c.coeff n‖ ≤ ‖c‖ := fun n ↦ by
    have h1 := CircleSobolev.norm_coeff_le c n
    have hw : CircleSobolev.weight (-s) n ≤ 1 := by
      rw [CircleSobolev.weight_def]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg (n : ℝ)])
        (neg_nonpos.mpr hs0)
    exact h1.trans (mul_le_of_le_one_left (norm_nonneg c) hw)
  have hgs : Summable g := by
    refine Summable.of_norm_bounded (((CircleSobolev.summable_norm_coeff hs a).mul_of_nonneg
      (CircleSobolev.summable_norm_coeff hs b) (fun _ ↦ norm_nonneg _)
      (fun _ ↦ norm_nonneg _)).mul_left ‖c‖) fun p ↦ ?_
    simp only [g, norm_mul, starRingEnd_apply, norm_star]
    calc ‖c.coeff (p.1 + p.2)‖ * ‖b.coeff p.2‖ * ‖a.coeff p.1‖
        ≤ ‖c‖ * ‖b.coeff p.2‖ * ‖a.coeff p.1‖ := by gcongr; exact hcw _
      _ = ‖c‖ * (‖a.coeff p.1‖ * ‖b.coeff p.2‖) := by ring
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun p := (p.1 - p.2, p.2)
      invFun p := (p.1 + p.2, p.2)
      left_inv p := by simp
      right_inv p := by simp }
  have hgs_e : Summable fun p : ℤ × ℤ ↦ g (e p) := e.summable_iff.mpr hgs
  have hsum_lhs : (∑' p : ℤ × ℤ, g p) = ∑' n : ℤ,
      (CircleSobolev.inclusion hs0 c).coeff n *
        starRingEnd ℂ ((CircleSobolev.inclusion (by linarith : -(0 : ℝ) ≤ s)
          (sobolevMul hs a b)).coeff n) := by
    rw [← e.tsum_eq, hgs_e.tsum_prod' fun n ↦ hgs_e.prod_factor n]
    refine tsum_congr fun n ↦ ?_
    simp only [e, Equiv.coe_fn_mk, g, sub_add_cancel]
    simp only [CircleSobolev.coeff_inclusion, coeff_sobolevMul_apply]
    have hsum_a : Summable fun m : ℤ ↦ a.coeff (n - m) * b.coeff m := by
      simpa [ContinuousLinearMap.mul_apply'] using
        (CircleSobolev.hasSum_coeff_convolution hs (.mul ℂ ℂ) a b n).summable
    have hconj_has := Complex.conjCLE.toContinuousLinearMap.hasSum hsum_a.hasSum
    have hconj : starRingEnd ℂ (∑' m : ℤ, a.coeff (n - m) * b.coeff m) =
        ∑' m : ℤ, starRingEnd ℂ (a.coeff (n - m) * b.coeff m) := hconj_has.tsum_eq.symm
    have hconj_sum : Summable fun m : ℤ ↦ starRingEnd ℂ (a.coeff (n - m) * b.coeff m) :=
      hconj_has.summable
    rw [hconj, ← hconj_sum.tsum_mul_left (c.coeff n)]
    refine tsum_congr fun m ↦ ?_
    rw [map_mul]; ring
  rw [fourierPairing_def, fourierPairing_def, ← hsum_lhs,
    fourierPairing_sobolevMul_rhs_eq hs hs0 a b c hb g rfl hgs]

/-- `opTh h` preserves real-valuedness. -/
theorem isRealValued_opTh (h : ℝ) {s : ℝ} {a : CircleSobolev s ℂ} (ha : IsRealValued a) :
    IsRealValued (opTh h a) := fun n ↦ by
  simp only [coeff_opTh, Int.cast_neg, mul_neg, Real.tanh_neg, Complex.ofReal_neg, map_mul,
    Complex.conj_I, Complex.conj_ofReal, ha n]
  ring

/-- `opThInv h` preserves real-valuedness. -/
theorem isRealValued_opThInv (h : ℝ) {s : ℝ} {a : CircleSobolev s ℂ} (ha : IsRealValued a) :
    IsRealValued (opThInv h a) := fun n ↦ by
  simp only [coeff_opThInv, neg_eq_zero]
  split_ifs with hn
  · simp
  · simp only [Int.cast_neg, mul_neg, Real.coth_neg, Complex.ofReal_neg, map_mul, map_neg,
      Complex.conj_I, Complex.conj_ofReal, ha n]
    ring

/-- `opKh h` preserves real-valuedness. -/
theorem isRealValued_opKh (h : ℝ) {s t : ℝ} (hst : s + 1 ≤ t) {a : CircleSobolev t ℂ}
    (ha : IsRealValued a) : IsRealValued (opKh h hst a) := fun n ↦ by
  simp only [coeff_opKh, neg_eq_zero]
  split_ifs with hn
  · simp
  · simp only [Int.cast_neg, mul_neg, Real.coth_neg, Complex.ofReal_neg, map_mul,
      Complex.conj_ofReal, ha n]
    push_cast; ring

/-- On zero-mean elements, `opThInv h` is also a right inverse to `opTh h` for $h \ne 0$. -/
theorem opTh_opThInv {h : ℝ} (hh : h ≠ 0) {s : ℝ} (a : CircleSobolev s ℂ) :
    opTh h (opThInv h a) = projZeroMean a := by
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  simp only [coeff_opTh, coeff_opThInv, coeff_projZeroMean]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [hn, ↓reduceIte, Real.coth_eq_inv_tanh]
    have ht : Real.tanh (h * n) ≠ 0 := fun h0 ↦ mul_ne_zero hh (Int.cast_ne_zero.mpr hn)
      (Real.tanh_strictMono.injective (by simpa using h0))
    have htC : (Real.tanh (h * n) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    simp only [Complex.ofReal_inv]
    calc (I * (Real.tanh (h * n) : ℂ)) * (-I * (Real.tanh (h * n) : ℂ)⁻¹ * a.coeff n)
        = (I * -I) * ((Real.tanh (h * n) : ℂ) * (Real.tanh (h * n) : ℂ)⁻¹) * a.coeff n := by ring
      _ = a.coeff n := by rw [mul_neg, I_mul_I, neg_neg, mul_inv_cancel₀ htC, one_mul, one_mul]

/-- $K_h = \partial_u T_h^{-1}$ on $H^t(\mathbb{T})$ ($s + 1 \le t$). -/
theorem derivative_opThInv (h : ℝ) {s t : ℝ} (hst : s + 1 ≤ t) (a : CircleSobolev t ℂ) :
    CircleSobolev.derivative (2 * π) hst (opThInv h a) = opKh h hst a := by
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  simp only [CircleSobolev.coeff_derivative, coeff_opThInv, coeff_opKh, smul_eq_mul]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hpi : (2 * (π : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    simp only [hn, ↓reduceIte]; push_cast
    calc (2 * (π : ℂ) * I * (n : ℂ) / (2 * (π : ℂ))) * (-I * (Real.coth (h * n) : ℂ) * a.coeff n)
        = (I * -I) * (n : ℂ) * (Real.coth (h * n) : ℂ) * a.coeff n := by
          field_simp [hpi]
      _ = (n : ℂ) * (Real.coth (h * n) : ℂ) * a.coeff n := by
          rw [mul_neg, I_mul_I, neg_neg, one_mul]

/-- Commutativity of $K_h$ and $\partial_u$ on $H^t(\mathbb{T})$ ($s + 2 \le t$). -/
theorem opKh_derivative_eq (h : ℝ) {s t : ℝ} (hst : s + 2 ≤ t) (a : CircleSobolev t ℂ) :
    opKh h le_rfl (CircleSobolev.derivative (2 * π) (by linarith : (s + 1) + 1 ≤ t) a) =
      CircleSobolev.derivative (2 * π) le_rfl
        (opKh h (by linarith : (s + 1) + 1 ≤ t) a) := by
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  simp only [coeff_opKh, CircleSobolev.coeff_derivative, smul_eq_mul]
  split_ifs <;> ring

/-- Symmetry of the real part of the $L^2(\mathbb{T})$ Fourier pairing on $H^0(\mathbb{T})$. -/
theorem re_fourierPairing_symm (a b : CircleSobolev 0 ℂ) :
    (fourierPairing a (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0) b)).re =
      (fourierPairing b (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0) a)).re := by
  have ha := summable_coeff_mul_conj a (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0) b)
  have hb := summable_coeff_mul_conj b (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0) a)
  rw [fourierPairing_def, fourierPairing_def,
    show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    ← Complex.reCLM_apply, ← Complex.reCLM_apply,
    Complex.reCLM.map_tsum ha, Complex.reCLM.map_tsum hb]
  congr 1; refine tsum_congr fun n ↦ ?_
  simp only [CircleSobolev.coeff_inclusion, Complex.reCLM_apply]
  rw [← Complex.conj_re (a.coeff n * starRingEnd ℂ (b.coeff n)), map_mul, starRingEnd_self_apply]
  ring_nf

/-- Skew-symmetry of $\partial_u$ under the $L^2(\mathbb{T})$ Fourier pairing. -/
theorem fourierPairing_deriv_skew (a b : CircleSobolev 1 ℂ) :
    fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) a)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
          (CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1) b)) =
      -fourierPairing (CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1) a)
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) b) := by
  simp only [fourierPairing_def, CircleSobolev.coeff_inclusion, CircleSobolev.coeff_derivative,
    smul_eq_mul, ← mul_neg, ← tsum_neg]
  congr 1; refine tsum_congr fun n ↦ ?_
  have hpi : (2 * (π : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hfac : 2 * (π : ℂ) * I * (n : ℂ) / ((2 * π : ℝ) : ℂ) = I * (n : ℂ) := by
    push_cast; field_simp [hpi]
  rw [hfac, map_mul, map_mul, Complex.conj_I, map_intCast]; ring

/-- Vanishing of $\mathrm{Re}\,\langle \partial_u a, a \rangle_{L^2(\mathbb{T})}$. -/
theorem re_fourierPairing_deriv_self (a : CircleSobolev 1 ℂ) :
    (fourierPairing (CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1) a)
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) a)).re = 0 := by
  have hs := summable_coeff_mul_conj
    (CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1) a)
    (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) a)
  rw [fourierPairing_def, show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
    Complex.re_ofReal_mul, ← Complex.reCLM_apply, Complex.reCLM.map_tsum hs]
  have hzero : ∀ n : ℤ, Complex.reCLM
      ((CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1) a).coeff n *
        starRingEnd ℂ ((CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) a).coeff n)) = 0 :=
    fun n ↦ by
      simp only [CircleSobolev.coeff_derivative, CircleSobolev.coeff_inclusion, smul_eq_mul,
        Complex.reCLM_apply]
      have hpi : (2 * (π : ℂ)) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      have hfac : 2 * (π : ℂ) * I * (n : ℂ) / ((2 * π : ℝ) : ℂ) = I * (n : ℂ) := by
        push_cast; field_simp [hpi]
      rw [hfac, mul_assoc (I * (n : ℂ)), Complex.mul_conj, mul_assoc I,
        show (n : ℂ) * (Complex.normSq (a.coeff n) : ℂ) =
          (((n : ℝ) * Complex.normSq (a.coeff n) : ℝ) : ℂ) by push_cast; rfl,
        Complex.I_mul_re]
      simp
  rw [tsum_congr hzero, tsum_zero, mul_zero]

/-- Vanishing of $\mathrm{Re}\,\langle \partial_u a, K_h a \rangle_{L^2(\mathbb{T})}$. -/
theorem re_fourierPairing_deriv_opKh_eq_zero (h : ℝ) (a : CircleSobolev 2 ℂ) :
    (fourierPairing
      (CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1)
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) a))
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
        (opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) a))).re = 0 := by
  have hs := summable_coeff_mul_conj
    (CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1)
      (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) a))
    (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
      (opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) a))
  rw [fourierPairing_def, show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
    Complex.re_ofReal_mul, ← Complex.reCLM_apply, Complex.reCLM.map_tsum hs]
  have hzero : ∀ n : ℤ, Complex.reCLM
      ((CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1)
          (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) a)).coeff n *
        starRingEnd ℂ ((CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
          (opKh h (by norm_num : (1 : ℝ) + 1 ≤ 2) a)).coeff n)) = 0 := fun n ↦ by
    simp only [CircleSobolev.coeff_derivative, CircleSobolev.coeff_inclusion, coeff_opKh,
      smul_eq_mul, Complex.reCLM_apply]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hpi : (2 * (π : ℂ)) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      have hfac : 2 * (π : ℂ) * I * (n : ℂ) / ((2 * π : ℝ) : ℂ) = I * (n : ℂ) := by
        push_cast; field_simp [hpi]
      simp only [hn, ↓reduceIte, hfac, map_mul, Complex.conj_ofReal]
      push_cast
      have hnorm : a.coeff n * starRingEnd ℂ (a.coeff n) = (Complex.normSq (a.coeff n) : ℂ) :=
        Complex.mul_conj _
      have h1 : (I * (n : ℂ) * a.coeff n) *
          ((n : ℂ) * (Real.coth (h * n) : ℂ) * starRingEnd ℂ (a.coeff n)) =
          I * (((n : ℝ) * (n : ℝ) * Real.coth (h * n) *
            Complex.normSq (a.coeff n) : ℝ) : ℂ) := by
        push_cast
        calc (I * (n : ℂ) * a.coeff n) *
              ((n : ℂ) * (Real.coth (h * n) : ℂ) * starRingEnd ℂ (a.coeff n))
            = I * ((n : ℂ) * (n : ℂ) * (Real.coth (h * n) : ℂ) *
                (a.coeff n * starRingEnd ℂ (a.coeff n))) := by ring
          _ = I * ((n : ℂ) * (n : ℂ) * (Real.coth (h * n) : ℂ) *
                (Complex.normSq (a.coeff n) : ℂ)) := by rw [hnorm]
      rw [h1, Complex.I_mul_re]; simp
  rw [tsum_congr hzero, tsum_zero, mul_zero]

/-- Cauchy-Schwarz norm bound for `fourierPairing`. -/
theorem norm_fourierPairing_le {s : ℝ} (a : CircleSobolev s ℂ) (b : CircleSobolev (-s) ℂ) :
    ‖fourierPairing a b‖ ≤ (2 * π) * ‖a‖ * ‖b‖ := by
  by_cases ha0 : ‖a‖ = 0
  · have ha : a = 0 := norm_eq_zero.mp ha0
    subst ha; simp [fourierPairing_def]
  by_cases hb0 : ‖b‖ = 0
  · have hb : b = 0 := norm_eq_zero.mp hb0
    subst hb; simp [fourierPairing_def]
  have ha_pos : 0 < ‖a‖ := lt_of_le_of_ne (norm_nonneg a) (Ne.symm ha0)
  have hb_pos : 0 < ‖b‖ := lt_of_le_of_ne (norm_nonneg b) (Ne.symm hb0)
  let x : ℤ → ℝ := fun n ↦ CircleSobolev.weight s n * ‖a.coeff n‖
  let y : ℤ → ℝ := fun n ↦ CircleSobolev.weight (-s) n * ‖b.coeff n‖
  have hterm : ∀ n : ℤ, ‖a.coeff n * starRingEnd ℂ (b.coeff n)‖ ≤
      (1 / 2 : ℝ) * (‖a‖ * ‖b‖) * ((x n / ‖a‖) ^ 2 + (y n / ‖b‖) ^ 2) := fun n ↦ by
    have hxy : ‖a.coeff n * starRingEnd ℂ (b.coeff n)‖ = x n * y n := by
      rw [norm_mul, starRingEnd_apply, norm_star]
      have hw := CircleSobolev.weight_mul_weight_neg s n
      calc ‖a.coeff n‖ * ‖b.coeff n‖ = 1 * (‖a.coeff n‖ * ‖b.coeff n‖) := by ring
        _ = x n * y n := by rw [← hw]; dsimp [x, y]; ring
    rw [hxy]
    have h2 : 2 * (x n / ‖a‖) * (y n / ‖b‖) ≤ (x n / ‖a‖) ^ 2 + (y n / ‖b‖) ^ 2 := by
      nlinarith [sq_nonneg (x n / ‖a‖ - y n / ‖b‖)]
    calc x n * y n = (1 / 2 : ℝ) * (‖a‖ * ‖b‖) * (2 * (x n / ‖a‖) * (y n / ‖b‖)) := by
          field_simp [ha_pos.ne', hb_pos.ne']
      _ ≤ (1 / 2 : ℝ) * (‖a‖ * ‖b‖) * ((x n / ‖a‖) ^ 2 + (y n / ‖b‖) ^ 2) := by gcongr
  have hsa : HasSum (fun n ↦ (x n / ‖a‖) ^ 2) 1 := by
    have h1 := (CircleSobolev.hasSum_sq_weight_mul_norm_coeff a).mul_right ((‖a‖ ^ 2)⁻¹)
    simpa only [x, div_eq_mul_inv, mul_pow, inv_pow,
      mul_inv_cancel₀ (pow_ne_zero 2 ha_pos.ne')] using h1
  have hsb : HasSum (fun n ↦ (y n / ‖b‖) ^ 2) 1 := by
    have h1 := (CircleSobolev.hasSum_sq_weight_mul_norm_coeff b).mul_right ((‖b‖ ^ 2)⁻¹)
    simpa only [y, div_eq_mul_inv, mul_pow, inv_pow,
      mul_inv_cancel₀ (pow_ne_zero 2 hb_pos.ne')] using h1
  have hsum_rhs : HasSum (fun n : ℤ ↦ (1 / 2 : ℝ) * (‖a‖ * ‖b‖) *
      ((x n / ‖a‖) ^ 2 + (y n / ‖b‖) ^ 2)) (‖a‖ * ‖b‖) := by
    have h2 := (hsa.add hsb).mul_left ((1 / 2 : ℝ) * (‖a‖ * ‖b‖))
    convert h2 using 1; ring
  have hsum_norm : ∑' n : ℤ, ‖a.coeff n * starRingEnd ℂ (b.coeff n)‖ ≤ ‖a‖ * ‖b‖ :=
    hasSum_le hterm (summable_coeff_mul_conj a b).norm.hasSum hsum_rhs
  have hpi_norm : ‖(2 * (π : ℂ))‖ = 2 * π := by
    rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg Real.two_pi_pos.le]
  rw [fourierPairing_def, norm_mul, hpi_norm]
  calc (2 * π) * ‖∑' n : ℤ, a.coeff n * starRingEnd ℂ (b.coeff n)‖
      ≤ (2 * π) * ∑' n : ℤ, ‖a.coeff n * starRingEnd ℂ (b.coeff n)‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (summable_coeff_mul_conj a b).norm)
          Real.two_pi_pos.le
    _ ≤ (2 * π) * (‖a‖ * ‖b‖) := mul_le_mul_of_nonneg_left hsum_norm Real.two_pi_pos.le
    _ = (2 * π) * ‖a‖ * ‖b‖ := by ring

/-! ### Appendix B: Shifted operator $\tilde{K}_h$ and deep/shallow limits of $\mathcal{K}_h$ -/

/-- Shifted shallow-water operator $\tilde{K}_h = \mathcal{K}_h - h^{-1} I : H^t(\mathbb{T})
\to H^s(\mathbb{T})$ ($s + 1 \le t$, `app-B`). -/
def opTildeKh (h : ℝ) {s t : ℝ} (hst : s + 1 ≤ t) : CircleSobolev t ℂ →L[ℂ] CircleSobolev s ℂ :=
  opILW h hst - (h⁻¹ : ℂ) • CircleSobolev.inclusion (by linarith : s ≤ t)

/-- Fourier coefficients of `opTildeKh h hst a`. -/
@[simp]
theorem coeff_opTildeKh (h : ℝ) {s t : ℝ} (hst : s + 1 ≤ t) (a : CircleSobolev t ℂ) (n : ℤ) :
    (opTildeKh h hst a).coeff n = (opILW h hst a).coeff n - (h⁻¹ : ℂ) * a.coeff n := by
  simp [opTildeKh, CircleSobolev.coeff_inclusion]

/-- Deep-water limit $\widehat{(\mathcal{K}_h a)}_n \to -(\widehat{\mathcal{H}\partial_u a})_n$
as $h \to +\infty$ (`app-B`, Benjamin–Ono limit). -/
theorem tendsto_opILW_coeff_atTop {s t : ℝ} (hst : s + 1 ≤ t) (a : CircleSobolev t ℂ) (n : ℤ) :
    Tendsto (fun h : ℝ ↦ (opILW h hst a).coeff n) atTop
      (𝓝 (-(opHilbert (CircleSobolev.derivative (2 * π) hst a)).coeff n)) := by
  have hpi : (2 * (π : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [coeff_opILW, ↓reduceIte, coeff_opHilbert, CircleSobolev.coeff_derivative,
      Int.sign_zero, Int.cast_zero, mul_zero, smul_eq_mul, zero_mul, neg_zero]
    have hlim : Tendsto (fun h : ℝ ↦ ((h⁻¹ : ℝ) : ℂ) * a.coeff 0) atTop (𝓝 (0 * a.coeff 0)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_atTop_zero).mul_const _
    simpa only [zero_mul, Complex.ofReal_inv] using hlim
  · have heq : (fun h : ℝ ↦ (opILW h hst a).coeff n) = fun h : ℝ ↦ (opKh h hst a).coeff n := by
      ext h; simp [coeff_opILW, coeff_opKh, hn]
    have hlim_rhs : -(opHilbert (CircleSobolev.derivative (2 * π) hst a)).coeff n =
        ((|(n : ℝ)| : ℝ) : ℂ) * a.coeff n := by
      simp only [coeff_opHilbert, CircleSobolev.coeff_derivative, smul_eq_mul]
      have hfac : 2 * (π : ℂ) * I * (n : ℂ) / ((2 * π : ℝ) : ℂ) = I * (n : ℂ) := by
        push_cast; field_simp [hpi]
      rw [hfac]
      have hsign : ((Int.sign n : ℝ) * (n : ℝ) : ℝ) = |(n : ℝ)| := by
        rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
        · rw [Int.sign_eq_neg_one_of_neg hn_neg, abs_of_neg (Int.cast_lt_zero.mpr hn_neg)]
          simp
        · contradiction
        · rw [Int.sign_eq_one_of_pos hn_pos, abs_of_pos (Int.cast_pos.mpr hn_pos)]
          simp
      calc -(I * (Int.sign n : ℂ) * (I * (n : ℂ) * a.coeff n))
          = -(I * I) * (((Int.sign n : ℝ) * (n : ℝ) : ℝ) : ℂ) * a.coeff n := by
            push_cast; ring
        _ = ((|(n : ℝ)| : ℝ) : ℂ) * a.coeff n := by
            rw [I_mul_I, neg_neg, one_mul, hsign]
    rw [heq, hlim_rhs]
    exact tendsto_opKh_coeff_atTop hst a n

/-- Shallow-water asymptotic expansion of $\tilde{K}_h = \mathcal{K}_h - h^{-1} I$:
$\widehat{(\tilde{K}_h a)}_n = \frac{1}{3} h n^2 \hat{a}_n + O(h^3)$ as $h \to 0$ (`app-B`). -/
theorem isBigO_opTildeKh_coeff_nhdsNE_zero {s t : ℝ} (hst : s + 1 ≤ t)
    (a : CircleSobolev t ℂ) (n : ℤ) :
    (fun h : ℝ ↦ (opTildeKh h hst a).coeff n - ((1 / 3 : ℝ) * h * (n : ℝ) ^ 2 : ℂ) * a.coeff n)
      =O[𝓝[≠] (0 : ℝ)] fun h : ℝ ↦ h ^ 3 := by
  simpa only [coeff_opTildeKh] using isBigO_opILW_sub_inv_coeff_nhdsNE_zero hst a n

end Papers.arxiv_2406_06722
