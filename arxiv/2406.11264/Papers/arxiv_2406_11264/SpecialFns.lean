module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongchun Bi, Jun Zheng, Guchuan Zhu,
   "Input-to-State Stabilization of 1-D Parabolic PDEs under Output Feedback Control",
   arXiv:2406.11264, https://arxiv.org/abs/2406.11264. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.BesselZero
public import Papers.arxiv_2406_11264.Domains
public import TauCeti.Analysis.SpecialFunctions.BesselI

import PaperLib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Factorial.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric

/-!
# Regularized Hypergeometric Functions and Normalized Hyperbolic Sine

Defines the entire analytic building blocks used in the closed-form backstepping kernels `k`
(`(6)`) and `m` (§4 Lemma `kernel proposition`):

* `regHypE n w`: regularized hypergeometric function `E_n(w) = {}_0\tilde{F}_1(; n+1; w)` with
  differentiation `(d/dw) E_n = E_{n+1}`, contiguous recurrence, and bridges to `Real.besselI` and
  `Real.besselJ`, yielding `|E₁(-w)| ≤ 1` for `w ≥ 0` (used for the `‖m‖_∞` bound in Lemma 4.1).
* `sinhcDiv α τ`: entire series `\sum_{j=0}^\infty α^j (τ/2)^{2j+1}/(2j+1)!`, bridged to
  `Complex.regularizedHGFun 0 {3/2}` for `C^∞` regularity, second-order ODE, and `sinh` identity.

## Source correspondence

* `ISS_Dirichlet_arxiv_0617.tex` (`arXiv:2406.11264`, §3 Lemma
  `proposition kernel` `(6)`, §4 Lemma `kernel proposition`, `(23)`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Nat Topology Interval

namespace Papers.arxiv_2406_11264

/-! ### 1. Regularized Hypergeometric Functions `regHypE` and Bessel Bridges -/

/-- Normalized regularized hypergeometric function `E_n(w) := {}_0\tilde{F}_1(; n+1; w)`. -/
def regHypE (n : ℕ) (w : ℝ) : ℝ :=
  (Complex.regularizedHGFun 0 {((n + 1 : ℕ) : ℂ)} (w : ℂ)).re

theorem regHypE_def (n : ℕ) (w : ℝ) :
    regHypE n w = (Complex.regularizedHGFun 0 {((n + 1 : ℕ) : ℂ)} (w : ℂ)).re := by rfl

@[simp]
theorem regHypE_zero_arg (n : ℕ) : regHypE n 0 = ((n ! : ℝ))⁻¹ := by
  rw [regHypE_def, Complex.ofReal_zero]
  have hre := Complex.regularizedHGFun_zero_singleton_ofReal_zero_re ((n + 1 : ℕ) : ℝ)
  simpa [Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial] using hre

theorem regHypE_zero_zero : regHypE 0 0 = 1 := by simp

theorem regHypE_one_zero : regHypE 1 0 = 1 := by simp

/-- Every `regHypE n` is `C^∞` on `ℝ`. -/
theorem contDiff_regHypE (n : ℕ) : ContDiff ℝ ∞ (regHypE n) := by
  have hC : ContDiff ℂ ∞ (Complex.regularizedHGFun 0 {((n + 1 : ℕ) : ℂ)}) :=
    Complex.analyticOnNhd_regularizedHGFun_zero.contDiff
  have hR : ContDiff ℝ ∞ (Complex.regularizedHGFun 0 {((n + 1 : ℕ) : ℂ)}) :=
    hC.restrict_scalars ℝ
  have hcomp : ContDiff ℝ ∞
      (fun w : ℝ ↦ (Complex.regularizedHGFun 0 {((n + 1 : ℕ) : ℂ)} (w : ℂ)).re) :=
    (Complex.reCLM.contDiff.comp hR).comp Complex.ofRealCLM.contDiff
  have heq : regHypE n =
      fun w : ℝ ↦ (Complex.regularizedHGFun 0 {((n + 1 : ℕ) : ℂ)} (w : ℂ)).re :=
    funext (regHypE_def n)
  rw [heq]
  exact hcomp

/-- Derivative shift `(d/dw) E_n(w) = E_{n+1}(w)`. -/
theorem hasDerivAt_regHypE (n : ℕ) (w : ℝ) :
    HasDerivAt (regHypE n) (regHypE (n + 1) w) w := by
  have h := Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re ((n + 1 : ℕ) : ℝ) w
  simp only [Complex.ofReal_natCast] at h
  have hc : ((n + 1 : ℕ) : ℂ) + 1 = ((n + 2 : ℕ) : ℂ) := by push_cast; ring
  rw [hc] at h
  have heq : regHypE n =
      fun y : ℝ ↦ (Complex.regularizedHGFun 0 {((n + 1 : ℕ) : ℂ)} (y : ℂ)).re :=
    funext (regHypE_def n)
  rw [heq, regHypE_def]
  exact h

/-- Contiguous recurrence `E_n(w) = (n + 1) E_{n+1}(w) + w E_{n+2}(w)`. -/
theorem regHypE_recurrence (n : ℕ) (w : ℝ) :
    regHypE n w = ((n + 1 : ℕ) : ℝ) * regHypE (n + 1) w + w * regHypE (n + 2) w := by
  have h := Complex.regularizedHGFun_zero_singleton_eq_mul_add_mul
    (((n + 1 : ℕ) : ℝ) : ℂ) (w : ℂ)
  have hre := congrArg Complex.re h
  have hc0 : ({(((n + 1 : ℕ) : ℝ) : ℂ)} : Multiset ℂ) = {((n + 1 : ℕ) : ℂ)} := rfl
  have hc1 : ({(((n + 1 : ℕ) : ℝ) : ℂ) + 1} : Multiset ℂ) = {((n + 1 + 1 : ℕ) : ℂ)} := by
    congr 1; push_cast; ring
  have hc2 : ({(((n + 1 : ℕ) : ℝ) : ℂ) + 2} : Multiset ℂ) = {((n + 2 + 1 : ℕ) : ℂ)} := by
    congr 1; push_cast; ring
  rw [hc0, hc1, hc2] at hre
  have him1 : (Complex.regularizedHGFun 0 {((n + 1 + 1 : ℕ) : ℂ)} (w : ℂ)).im = 0 := by
    simpa [Complex.ofReal_natCast] using
      Complex.regularizedHGFun_zero_singleton_ofReal_im ((n + 1 + 1 : ℕ) : ℝ) w
  have him2 : (Complex.regularizedHGFun 0 {((n + 2 + 1 : ℕ) : ℂ)} (w : ℂ)).im = 0 := by
    simpa [Complex.ofReal_natCast] using
      Complex.regularizedHGFun_zero_singleton_ofReal_im ((n + 2 + 1 : ℕ) : ℝ) w
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, him1, him2] at hre
  simpa only [regHypE_def] using hre

/-- Bridge `E₀(w) = I₀(2 √w)` for `0 ≤ w`. -/
theorem regHypE_zero_eq_besselI {w : ℝ} (hw : 0 ≤ w) :
    regHypE 0 w = Real.besselI 0 (2 * √w) := by
  rcases eq_or_lt_of_le hw with rfl | hw_pos
  · simp [Real.besselI_zero]
  · set x : ℝ := 2 * √w
    have hx : 0 < x := mul_pos two_pos (Real.sqrt_pos.2 hw_pos)
    have hxw : x ^ 2 / 4 = w := by
      dsimp [x]
      rw [mul_pow, Real.sq_sqrt hw]
      ring
    have hb := Real.regularizedHGFun_zero_singleton_ofReal_re_eq_rpow_mul_besselI 1 hx
    rw [hxw] at hb
    simpa [regHypE_def, Real.rpow_zero] using hb

/-- Bridge `E₁(w) = I₁(2 √w) / √w` for `0 < w`. -/
theorem regHypE_one_eq_besselI_div {w : ℝ} (hw : 0 < w) :
    regHypE 1 w = Real.besselI 1 (2 * √w) / √w := by
  set x : ℝ := 2 * √w
  have hx : 0 < x := mul_pos two_pos (Real.sqrt_pos.2 hw)
  have hxw : x ^ 2 / 4 = w := by
    dsimp [x]
    rw [mul_pow, Real.sq_sqrt hw.le]
    ring
  have hx2 : x / 2 = √w := by dsimp [x]; ring
  have hb := Real.regularizedHGFun_zero_singleton_ofReal_re_eq_rpow_mul_besselI 2 hx
  rw [hxw, hx2] at hb
  have hcast : ((2 : ℝ) : ℂ) = ((1 + 1 : ℕ) : ℂ) := by norm_num
  rw [regHypE_def, ← hcast, hb]
  norm_num [Real.rpow_neg_one, div_eq_inv_mul]

/-- Bridge `E₁(-w) = J₁(2 √w) / √w` for `0 < w`. -/
theorem regHypE_one_neg_eq_besselJ_div {w : ℝ} (hw : 0 < w) :
    regHypE 1 (-w) = Real.besselJ 1 (2 * √w) / √w := by
  have hs : 0 < √w := Real.sqrt_pos.2 hw
  have hJ := Real.besselJ_eq_rpow_mul 1 (2 * √w)
  have harg : -((2 * √w / 2) ^ 2) = -w := by
    have : 2 * √w / 2 = √w := by ring
    rw [this, Real.sq_sqrt hw.le]
  have hpow : (2 * √w / 2) ^ (1 : ℝ) = √w := by
    have : 2 * √w / 2 = √w := by ring
    rw [this, Real.rpow_one]
  rw [hpow, harg] at hJ
  have hcast : (((1 + 1 : ℝ) : ℂ)) = ((1 + 1 : ℕ) : ℂ) := by norm_num
  rw [regHypE_def, ← hcast, hJ]
  field_simp [hs.ne']

/-- Uniform bound `|E₁(-w)| ≤ 1` for all `0 ≤ w`. -/
theorem abs_regHypE_one_neg_le {w : ℝ} (hw : 0 ≤ w) : |regHypE 1 (-w)| ≤ 1 := by
  rcases eq_or_lt_of_le hw with rfl | hw_pos
  · simp
  · rw [regHypE_one_neg_eq_besselJ_div hw_pos, abs_div, abs_of_pos (Real.sqrt_pos.2 hw_pos)]
    have hJ := Real.abs_besselJ_le_div_Gamma (ν := (1 : ℝ)) (x := 2 * √w)
      (by norm_num) (mul_pos two_pos (Real.sqrt_pos.2 hw_pos))
    have hG : Real.Gamma ((1 : ℝ) + 1) = 1 := by norm_num
    have harg : 2 * √w / 2 = √w := by ring
    rw [hG, div_one, harg, Real.rpow_one] at hJ
    exact (div_le_one (Real.sqrt_pos.2 hw_pos)).2 hJ

/-! ### 2. Normalized Hyperbolic Sine `sinhcDiv` -/

/-- Smooth entire function `sinhcDiv α τ := ∑_{j=0}^∞ α^j (τ/2)^{2j+1} / (2j+1)!`. -/
def sinhcDiv (α τ : ℝ) : ℝ :=
  ∑' j : ℕ, α ^ j * (τ / 2) ^ (2 * j + 1) / ((2 * j + 1)! : ℝ)

theorem sinhcDiv_def (α τ : ℝ) :
    sinhcDiv α τ = ∑' j : ℕ, α ^ j * (τ / 2) ^ (2 * j + 1) / ((2 * j + 1)! : ℝ) := by rfl

@[simp]
theorem sinhcDiv_zero (α : ℝ) : sinhcDiv α 0 = 0 := by
  simp [sinhcDiv_def]

private theorem factorial_mul_gamma_three_halves (j : ℕ) :
    (j ! : ℝ) * Real.Gamma ((3 / 2 : ℝ) + j) =
      (((2 * j + 1)! : ℝ) * √Real.pi) / 2 ^ (2 * j + 1) := by
  induction j with
  | zero =>
    have hG : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.Gamma (1 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num]
      exact Real.Gamma_add_one (show (1 / 2 : ℝ) ≠ 0 by norm_num)
    rw [Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero, add_zero, hG,
      Real.Gamma_one_half_eq]
    norm_num
    ring
  | succ j ih =>
    have hs : (3 / 2 : ℝ) + j ≠ 0 := by positivity
    have hG : Real.Gamma ((3 / 2 : ℝ) + (j + 1 : ℕ)) =
        ((3 / 2 : ℝ) + j) * Real.Gamma ((3 / 2 : ℝ) + j) := by
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
      exact Real.Gamma_add_one hs
    rw [hG, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hstep : ((j : ℝ) + 1) * (j ! : ℝ) * (((3 / 2 : ℝ) + j) * Real.Gamma ((3 / 2 : ℝ) + j)) =
        ((j : ℝ) + 1) * ((3 / 2 : ℝ) + j) * ((j ! : ℝ) * Real.Gamma ((3 / 2 : ℝ) + j)) := by ring
    rw [hstep, ih]
    have hfac : (((2 * (j + 1) + 1)! : ℝ)) =
        (2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 2) * ((2 * j + 1)! : ℝ) := by
      have h1 : 2 * (j + 1) + 1 = (2 * j + 2) + 1 := by omega
      have h2 : 2 * j + 2 = (2 * j + 1) + 1 := by omega
      rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ]
      push_cast
      ring
    rw [hfac]
    have hpow : (2 : ℝ) ^ (2 * (j + 1) + 1) = 4 * 2 ^ (2 * j + 1) := by
      have : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
      rw [this, pow_add]
      norm_num
      ring
    rw [hpow]
    ring

private theorem sinhcDiv_eq_regHyp (α τ : ℝ) :
    sinhcDiv α τ =
      (√Real.pi * τ / 4) *
        (Complex.regularizedHGFun 0 {((3 / 2 : ℝ) : ℂ)} ((α * τ ^ 2 / 16 : ℝ) : ℂ)).re := by
  have hsum := (Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re (3 / 2 : ℝ)
    (α * τ ^ 2 / 16 : ℝ)).mul_left (√Real.pi * τ / 4)
  have heq : (fun j : ℕ ↦ (√Real.pi * τ / 4) *
      ((α * τ ^ 2 / 16) ^ j / ((j ! : ℝ) * Real.Gamma ((3 / 2 : ℝ) + j)))) =
      fun j : ℕ ↦ α ^ j * (τ / 2) ^ (2 * j + 1) / ((2 * j + 1)! : ℝ) := by
    ext j
    rw [factorial_mul_gamma_three_halves j]
    have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    have hfac : ((2 * j + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hpow16 : (16 : ℝ) ^ j = 2 ^ (2 * j) * 2 ^ (2 * j) := by
      have h16 : (16 : ℝ) = 2 ^ 2 * 2 ^ 2 := by norm_num
      rw [h16, mul_pow, ← pow_mul]
    rw [div_pow, mul_pow, div_pow, pow_add, pow_one, ← pow_mul, hpow16]
    field_simp [hpi, hfac]
    rw [pow_add, pow_one]
    ring
  rw [heq] at hsum
  rw [sinhcDiv_def]
  exact hsum.tsum_eq

/-- Joint `C^∞` smoothness of `sinhcDiv` on `ℝ × ℝ`. -/
theorem contDiff_sinhcDiv : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ sinhcDiv p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ sinhcDiv p.1 p.2) = fun p : ℝ × ℝ ↦
      (√Real.pi * p.2 / 4) *
        (Complex.regularizedHGFun 0 {((3 / 2 : ℝ) : ℂ)}
          ((p.1 * p.2 ^ 2 / 16 : ℝ) : ℂ)).re := by
    ext p; exact sinhcDiv_eq_regHyp p.1 p.2
  rw [heq]
  have hC : ContDiff ℂ ∞ (Complex.regularizedHGFun 0 {((3 / 2 : ℝ) : ℂ)}) :=
    Complex.analyticOnNhd_regularizedHGFun_zero.contDiff
  have hR : ContDiff ℝ ∞ (fun w : ℝ ↦
      (Complex.regularizedHGFun 0 {((3 / 2 : ℝ) : ℂ)} (w : ℂ)).re) :=
    (Complex.reCLM.contDiff.comp (hC.restrict_scalars ℝ)).comp Complex.ofRealCLM.contDiff
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ √Real.pi * p.2 / 4) := by fun_prop
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ p.1 * p.2 ^ 2 / 16) := by fun_prop
  exact h1.mul (hR.comp h2)

private theorem hasDerivAt_sinhcDiv (α τ : ℝ) :
    HasDerivAt (sinhcDiv α)
      ((√Real.pi / 2) *
        (Complex.regularizedHGFun 0 {((1 / 2 : ℝ) : ℂ)} ((α * τ ^ 2 / 16 : ℝ) : ℂ)).re) τ := by
  let R3 : ℝ → ℝ := fun y ↦ (Complex.regularizedHGFun 0 {((3 / 2 : ℝ) : ℂ)} (y : ℂ)).re
  let R5 : ℝ → ℝ := fun y ↦ (Complex.regularizedHGFun 0 {((5 / 2 : ℝ) : ℂ)} (y : ℂ)).re
  let R1 : ℝ → ℝ := fun y ↦ (Complex.regularizedHGFun 0 {((1 / 2 : ℝ) : ℂ)} (y : ℂ)).re
  have heq : sinhcDiv α = fun s ↦ (√Real.pi * s / 4) * R3 (α * s ^ 2 / 16) := by
    ext s; exact sinhcDiv_eq_regHyp α s
  rw [heq]
  have hy : HasDerivAt (fun s : ℝ ↦ α * s ^ 2 / 16) (α * (2 * τ) / 16) τ := by
    simpa [mul_assoc] using (((hasDerivAt_pow 2 τ).const_mul α).div_const 16)
  have hR3 : HasDerivAt R3 (R5 (α * τ ^ 2 / 16)) (α * τ ^ 2 / 16) := by
    have h0 := Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re (3 / 2 : ℝ)
      (α * τ ^ 2 / 16)
    have hcast : ((3 / 2 : ℝ) : ℂ) + 1 = ((5 / 2 : ℝ) : ℂ) := by norm_num
    rw [hcast] at h0
    exact h0
  have hlin : HasDerivAt (fun s : ℝ ↦ √Real.pi * s / 4) (√Real.pi / 4) τ := by
    simpa using ((hasDerivAt_id τ).const_mul √Real.pi).div_const 4
  have hprod := hlin.mul (hR3.comp τ hy)
  have hrec : R1 (α * τ ^ 2 / 16) =
      (1 / 2 : ℝ) * R3 (α * τ ^ 2 / 16) + (α * τ ^ 2 / 16) * R5 (α * τ ^ 2 / 16) := by
    have hc := congrArg Complex.re
      (Complex.regularizedHGFun_zero_singleton_eq_mul_add_mul ((1 / 2 : ℝ) : ℂ)
        ((α * τ ^ 2 / 16 : ℝ) : ℂ))
    have hc1 : ((1 / 2 : ℝ) : ℂ) + 1 = ((3 / 2 : ℝ) : ℂ) := by norm_num
    have hc2 : ((1 / 2 : ℝ) : ℂ) + 2 = ((5 / 2 : ℝ) : ℂ) := by norm_num
    have him1 : (Complex.regularizedHGFun 0 {((3 / 2 : ℝ) : ℂ)}
        ((α * τ ^ 2 / 16 : ℝ) : ℂ)).im = 0 :=
      Complex.regularizedHGFun_zero_singleton_ofReal_im (3 / 2 : ℝ) (α * τ ^ 2 / 16)
    have him2 : (Complex.regularizedHGFun 0 {((5 / 2 : ℝ) : ℂ)}
        ((α * τ ^ 2 / 16 : ℝ) : ℂ)).im = 0 :=
      Complex.regularizedHGFun_zero_singleton_ofReal_im (5 / 2 : ℝ) (α * τ ^ 2 / 16)
    rw [hc1, hc2] at hc
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, him1, him2] at hc
    exact hc
  refine hprod.congr_deriv ?_
  calc (√Real.pi / 4) * R3 (α * τ ^ 2 / 16) +
        (√Real.pi * τ / 4) * (R5 (α * τ ^ 2 / 16) * (α * (2 * τ) / 16))
      = (√Real.pi / 2) * ((1 / 2 : ℝ) * R3 (α * τ ^ 2 / 16) +
          (α * τ ^ 2 / 16) * R5 (α * τ ^ 2 / 16)) := by ring
    _ = (√Real.pi / 2) * R1 (α * τ ^ 2 / 16) := by rw [← hrec]

@[simp]
theorem deriv_sinhcDiv_zero (α : ℝ) : deriv (sinhcDiv α) 0 = 1 / 2 := by
  rw [(hasDerivAt_sinhcDiv α 0).deriv]
  have h0 := Complex.regularizedHGFun_zero_singleton_ofReal_zero_re (1 / 2 : ℝ)
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
    Complex.ofReal_zero]
  rw [h0, Real.Gamma_one_half_eq]
  field_simp [hpi]

/-- Second-order ODE `(d²/dτ²) sinhcDiv α τ = (α / 4) * sinhcDiv α τ`. -/
theorem hasDerivAt_deriv_sinhcDiv (α τ : ℝ) :
    HasDerivAt (deriv (sinhcDiv α)) ((α / 4) * sinhcDiv α τ) τ := by
  have hd_eq : deriv (sinhcDiv α) = fun s ↦ (√Real.pi / 2) *
      (Complex.regularizedHGFun 0 {((1 / 2 : ℝ) : ℂ)} ((α * s ^ 2 / 16 : ℝ) : ℂ)).re := by
    ext s; exact (hasDerivAt_sinhcDiv α s).deriv
  rw [hd_eq]
  have hy : HasDerivAt (fun s : ℝ ↦ α * s ^ 2 / 16) (α * (2 * τ) / 16) τ := by
    simpa [mul_assoc] using (((hasDerivAt_pow 2 τ).const_mul α).div_const 16)
  have hR1 : HasDerivAt (fun y : ℝ ↦
      (Complex.regularizedHGFun 0 {((1 / 2 : ℝ) : ℂ)} (y : ℂ)).re)
      ((Complex.regularizedHGFun 0 {((3 / 2 : ℝ) : ℂ)} ((α * τ ^ 2 / 16 : ℝ) : ℂ)).re)
      (α * τ ^ 2 / 16) := by
    have h0 := Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re (1 / 2 : ℝ)
      (α * τ ^ 2 / 16)
    have hc : ((1 / 2 : ℝ) : ℂ) + 1 = ((3 / 2 : ℝ) : ℂ) := by norm_num
    rw [hc] at h0
    exact h0
  have hcomp := (hR1.comp τ hy).const_mul (√Real.pi / 2)
  refine hcomp.congr_deriv ?_
  rw [sinhcDiv_eq_regHyp α τ]
  ring

/-- Closed form `sinhcDiv α τ = sinh(√α τ / 2) / √α` when `0 < α`. -/
theorem sinhcDiv_eq_sinh_div {α : ℝ} (hα : 0 < α) (τ : ℝ) :
    sinhcDiv α τ = Real.sinh (√α * τ / 2) / √α := by
  set r : ℝ := √α / 2
  have hr2 : r ^ 2 = α / 4 := by
    dsimp [r]
    rw [div_pow, Real.sq_sqrt hα.le]
    ring
  let g : ℝ → ℝ := fun s ↦ sinhcDiv α s - Real.sinh (√α * s / 2) / √α
  have hH_d1 : ∀ s : ℝ, HasDerivAt (fun t ↦ Real.sinh (√α * t / 2) / √α)
      ((1 / 2 : ℝ) * Real.cosh (√α * s / 2)) s := by
    intro s
    have hlin : HasDerivAt (fun t : ℝ ↦ √α * t / 2) (√α / 2) s := by
      simpa using ((hasDerivAt_id s).const_mul √α).div_const 2
    have h := ((Real.hasDerivAt_sinh (√α * s / 2)).comp s hlin).div_const √α
    refine h.congr_deriv ?_
    have hs : √α ≠ 0 := (Real.sqrt_pos.2 hα).ne'
    field_simp [hs]
  have hH_d2 : ∀ s : ℝ, HasDerivAt (fun t ↦ (1 / 2 : ℝ) * Real.cosh (√α * t / 2))
      ((α / 4) * (Real.sinh (√α * s / 2) / √α)) s := by
    intro s
    have hlin : HasDerivAt (fun t : ℝ ↦ √α * t / 2) (√α / 2) s := by
      simpa using ((hasDerivAt_id s).const_mul √α).div_const 2
    have h := ((Real.hasDerivAt_cosh (√α * s / 2)).comp s hlin).const_mul (1 / 2 : ℝ)
    refine h.congr_deriv ?_
    have hs : √α ≠ 0 := (Real.sqrt_pos.2 hα).ne'
    calc (1 / 2 : ℝ) * (Real.sinh (√α * s / 2) * (√α / 2))
        = (√α * √α / 4) * (Real.sinh (√α * s / 2) / √α) := by field_simp [hs]; ring
      _ = (α / 4) * (Real.sinh (√α * s / 2) / √α) := by rw [Real.mul_self_sqrt hα.le]
  let g' : ℝ → ℝ := fun s ↦ deriv (sinhcDiv α) s - (1 / 2 : ℝ) * Real.cosh (√α * s / 2)
  have hg1 : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s ↦
    ((contDiff_sinhcDiv.comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp) s).hasDerivAt.sub (hH_d1 s)
  have hg2 : ∀ s : ℝ, HasDerivAt g' (r ^ 2 * g s) s := fun s ↦ by
    rw [hr2]
    have hd : HasDerivAt (fun t ↦ deriv (sinhcDiv α) t - (1 / 2 : ℝ) * Real.cosh (√α * t / 2))
        ((α / 4) * sinhcDiv α s - (α / 4) * (Real.sinh (√α * s / 2) / √α)) s :=
      (hasDerivAt_deriv_sinhcDiv α s).sub (hH_d2 s)
    refine hd.congr_deriv ?_
    dsimp [g]; ring
  have hg0 : g 0 = 0 := by simp [g]
  have hg'0 : g' 0 = 0 := by simp [g']
  let pFun : ℝ → ℝ := fun s ↦ Real.exp (-r * s) * (g' s + r * g s)
  let mFun : ℝ → ℝ := fun s ↦ Real.exp (r * s) * (g' s - r * g s)
  have hp : ∀ s : ℝ, HasDerivAt pFun 0 s := fun s ↦ by
    have he : HasDerivAt (fun t ↦ Real.exp (-r * t)) (-r * Real.exp (-r * s)) s := by
      have hm1 : HasDerivAt (fun t : ℝ ↦ -r * t) (-r) s := by
        simpa using (hasDerivAt_id s).const_mul (-r)
      simpa [mul_comm] using hm1.exp
    have hlin : HasDerivAt (fun t ↦ g' t + r * g t) (r ^ 2 * g s + r * g' s) s :=
      (hg2 s).add ((hg1 s).const_mul r)
    refine (he.mul hlin).congr_deriv ?_
    ring
  have hm : ∀ s : ℝ, HasDerivAt mFun 0 s := fun s ↦ by
    have he : HasDerivAt (fun t ↦ Real.exp (r * t)) (r * Real.exp (r * s)) s := by
      have hm1 : HasDerivAt (fun t : ℝ ↦ r * t) r s := by
        simpa using (hasDerivAt_id s).const_mul r
      simpa [mul_comm] using hm1.exp
    have hlin : HasDerivAt (fun t ↦ g' t - r * g t) (r ^ 2 * g s - r * g' s) s :=
      (hg2 s).sub ((hg1 s).const_mul r)
    refine (he.mul hlin).congr_deriv ?_
    ring
  have hp_eq : pFun τ = pFun 0 := is_const_of_deriv_eq_zero (fun s ↦ (hp s).differentiableAt)
    (fun s ↦ (hp s).deriv) τ 0
  have hm_eq : mFun τ = mFun 0 := is_const_of_deriv_eq_zero (fun s ↦ (hm s).differentiableAt)
    (fun s ↦ (hm s).deriv) τ 0
  have hp0 : g' τ + r * g τ = 0 := by
    have h0 : pFun 0 = 0 := by simp [pFun, hg0, hg'0]
    rw [h0] at hp_eq
    exact (mul_eq_zero.mp hp_eq).resolve_left (Real.exp_pos _).ne'
  have hm0 : g' τ - r * g τ = 0 := by
    have h0 : mFun 0 = 0 := by simp [mFun, hg0, hg'0]
    rw [h0] at hm_eq
    exact (mul_eq_zero.mp hm_eq).resolve_left (Real.exp_pos _).ne'
  have hr_ne : r ≠ 0 := (half_pos (Real.sqrt_pos.2 hα)).ne'
  have hgt : g τ = 0 := by
    have hsub : 2 * r * g τ = 0 := by linarith
    exact (mul_eq_zero.mp hsub).resolve_left (mul_ne_zero two_ne_zero hr_ne)
  exact sub_eq_zero.mp hgt

end Papers.arxiv_2406_11264
