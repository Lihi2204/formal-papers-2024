module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boyong Long, "Some coefficient estimates on
   complex valued kernel $\alpha$-harmonic mappings", arXiv:2401.10434v1,
   https://arxiv.org/abs/2401.10434v1, DOI: https://doi.org/10.1007/s00605-026-02245-8. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Papers.arxiv_2401_10434.Kernel
public import Papers.arxiv_2401_10434.PoissonKernel
public import Papers.arxiv_2401_10434.Representation

import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Fourier Decay and $C^1(\overline{\mathbb{D}})$ Regularity for Smooth Circle Diffeomorphisms

This module provides the harmonic ($\alpha = 0$) Fourier analysis and $C^1(\overline{\mathbb{D}})$
extension estimates needed for the smooth Radó--Kneser--Choquet theorem (`SmoothRKC.lean`) and
the sharpness proof of Theorem 1.2 (`HeinzLemma.lean`) in Boyong Long, *"Some coefficient estimates
on complex valued kernel $\alpha$-harmonic mappings"* (`arXiv:2401.10434`):

- Given $\theta \in C^3(\mathbb{R})$ with $\theta(\varphi + 2\pi) = \theta(\varphi) + 2\pi$,
  the unimodular boundary map $f(\varphi) = e^{i\theta(\varphi)}$ satisfies $|d_n| \le M |n|^{-3}$,
  so $\sum_k |k|\,|d_k| < \infty$ and $\sum_{n \in \mathbb{Z}} d_n e^{in\varphi} = f(\varphi)$.
- The $\mathcal{P}_0$-Poisson integral $u = \text{rkcPoisson }\theta$ has `HasAlphaSeries 0 u c`,
  agrees on $\mathbb{D}$ with $h(z) + \overline{g(z)}$ (`rkcExt θ`), and extends to a uniform
  Fréchet-differentiable map on $\overline{\mathbb{D}}$ with boundary values $f(\varphi)$.

All declarations are formalized under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set Topology
open scoped ComplexConjugate Interval

namespace Papers.arxiv_2401_10434

/-! ### Definitions for Smooth Circle Diffeomorphisms and Poisson Extensions -/

/-- Unimodular $2\pi$-periodic boundary map $f(\varphi) = e^{i\theta(\varphi)}$ induced by a
real angle function $\theta$. -/
def rkcBoundary (θ : ℝ → ℝ) (φ : ℝ) : ℂ :=
  Complex.unitCircleParam (θ φ)

/-- Pointwise evaluation of `rkcBoundary`. -/
@[simp, grind =]
lemma rkcBoundary_apply (θ : ℝ → ℝ) (φ : ℝ) :
    rkcBoundary θ φ = Complex.unitCircleParam (θ φ) := by rfl

/-- Function-level unfolding of `rkcBoundary`. -/
lemma rkcBoundary_def (θ : ℝ → ℝ) :
    rkcBoundary θ = fun φ ↦ Complex.unitCircleParam (θ φ) := by rfl

/-- Fourier coefficients
$d_n = \frac{1}{2\pi}\int_0^{2\pi} e^{-in\varphi} e^{i\theta(\varphi)}\,d\varphi$
of `rkcBoundary θ`. -/
def rkcFourier (θ : ℝ → ℝ) (k : ℤ) : ℂ :=
  fourierCoeffOn Real.two_pi_pos (rkcBoundary θ) k

/-- Pointwise evaluation of `rkcFourier`. -/
@[simp, grind =]
lemma rkcFourier_apply (θ : ℝ → ℝ) (k : ℤ) :
    rkcFourier θ k = fourierCoeffOn Real.two_pi_pos (rkcBoundary θ) k := by rfl

/-- Function-level unfolding of `rkcFourier`. -/
lemma rkcFourier_def (θ : ℝ → ℝ) :
    rkcFourier θ = fourierCoeffOn Real.two_pi_pos (rkcBoundary θ) := by rfl

/-- Harmonic ($\alpha = 0$) series coefficients $c_k$ associated with `rkcBoundary θ`:
$c_k = d_k$ for $k \ge 0$ and $c_{-k} = k\,d_{-k}$ for $k \ge 1$ (since $P_{0,k} \equiv 1/k$). -/
def rkcCoeff (θ : ℝ → ℝ) (k : ℤ) : ℂ :=
  if 0 ≤ k then rkcFourier θ k else (k.natAbs : ℂ) * rkcFourier θ k

/-- Pointwise evaluation of `rkcCoeff`. -/
@[simp, grind =]
lemma rkcCoeff_apply (θ : ℝ → ℝ) (k : ℤ) :
    rkcCoeff θ k = if 0 ≤ k then rkcFourier θ k else (k.natAbs : ℂ) * rkcFourier θ k := by rfl

/-- Function-level unfolding of `rkcCoeff`. -/
lemma rkcCoeff_def (θ : ℝ → ℝ) :
    rkcCoeff θ = fun k ↦ if 0 ≤ k then rkcFourier θ k else (k.natAbs : ℂ) * rkcFourier θ k := by
  rfl

/-- Harmonic Poisson integral $u(z) = \frac{1}{2\pi}\int_0^{2\pi}
\mathcal{P}_0(z e^{-i\varphi}) e^{i\theta(\varphi)}\,d\varphi$. -/
def rkcPoisson (θ : ℝ → ℝ) (z : ℂ) : ℂ :=
  (2 * Real.pi)⁻¹ *
    ∫ φ in (0 : ℝ)..(2 * Real.pi),
      poissonKernelAlpha 0 (z * Complex.exp (-Complex.I * φ)) * rkcBoundary θ φ

/-- Pointwise evaluation of `rkcPoisson`. -/
@[simp, grind =]
lemma rkcPoisson_apply (θ : ℝ → ℝ) (z : ℂ) :
    rkcPoisson θ z = (2 * Real.pi)⁻¹ *
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        poissonKernelAlpha 0 (z * Complex.exp (-Complex.I * φ)) * rkcBoundary θ φ := by rfl

/-- Function-level unfolding of `rkcPoisson`. -/
lemma rkcPoisson_def (θ : ℝ → ℝ) :
    rkcPoisson θ = fun z ↦ (2 * Real.pi)⁻¹ *
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        poissonKernelAlpha 0 (z * Complex.exp (-Complex.I * φ)) * rkcBoundary θ φ := by rfl

/-- Holomorphic component $h(z) = \sum_{k=0}^\infty d_k z^k$ on $\overline{\mathbb{D}}$. -/
def rkcHol (θ : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, rkcFourier θ (k : ℤ) * z ^ k

/-- Pointwise evaluation of `rkcHol`. -/
@[simp, grind =]
lemma rkcHol_apply (θ : ℝ → ℝ) (z : ℂ) :
    rkcHol θ z = ∑' k : ℕ, rkcFourier θ (k : ℤ) * z ^ k := by rfl

/-- Function-level unfolding of `rkcHol`. -/
lemma rkcHol_def (θ : ℝ → ℝ) :
    rkcHol θ = fun z ↦ ∑' k : ℕ, rkcFourier θ (k : ℤ) * z ^ k := by rfl

/-- Anti-holomorphic conjugate component $g(z) = \sum_{k=0}^\infty \overline{d_{-(k+1)}} z^{k+1}$
on $\overline{\mathbb{D}}$. -/
def rkcAnti (θ : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, star (rkcFourier θ (-(k + 1 : ℤ))) * z ^ (k + 1)

/-- Pointwise evaluation of `rkcAnti`. -/
@[simp, grind =]
lemma rkcAnti_apply (θ : ℝ → ℝ) (z : ℂ) :
    rkcAnti θ z = ∑' k : ℕ, star (rkcFourier θ (-(k + 1 : ℤ))) * z ^ (k + 1) := by rfl

/-- Function-level unfolding of `rkcAnti`. -/
lemma rkcAnti_def (θ : ℝ → ℝ) :
    rkcAnti θ = fun z ↦ ∑' k : ℕ, star (rkcFourier θ (-(k + 1 : ℤ))) * z ^ (k + 1) := by rfl

/-- Canonical closed-disk harmonic extension $h(z) + \overline{g(z)}$ on
$\overline{\mathbb{D}}$. -/
def rkcExt (θ : ℝ → ℝ) (z : ℂ) : ℂ :=
  rkcHol θ z + star (rkcAnti θ z)

/-- Pointwise evaluation of `rkcExt`. -/
@[simp, grind =]
lemma rkcExt_apply (θ : ℝ → ℝ) (z : ℂ) :
    rkcExt θ z = rkcHol θ z + star (rkcAnti θ z) := by rfl

/-- Function-level unfolding of `rkcExt`. -/
lemma rkcExt_def (θ : ℝ → ℝ) :
    rkcExt θ = fun z ↦ rkcHol θ z + star (rkcAnti θ z) := by rfl

/-- Termwise derivative series $h'(z) = \sum_{k=0}^\infty (k + 1) d_{k+1} z^k$ on
$\overline{\mathbb{D}}$. -/
def rkcHolDeriv (θ : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * rkcFourier θ (k + 1 : ℤ) * z ^ k

/-- Pointwise evaluation of `rkcHolDeriv`. -/
@[simp, grind =]
lemma rkcHolDeriv_apply (θ : ℝ → ℝ) (z : ℂ) :
    rkcHolDeriv θ z = ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * rkcFourier θ (k + 1 : ℤ) * z ^ k := by rfl

/-- Function-level unfolding of `rkcHolDeriv`. -/
lemma rkcHolDeriv_def (θ : ℝ → ℝ) :
    rkcHolDeriv θ = fun z ↦ ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * rkcFourier θ (k + 1 : ℤ) * z ^ k := by
  rfl

/-- Termwise derivative series $g'(z) = \sum_{k=0}^\infty (k + 1) \overline{d_{-(k+1)}} z^k$ on
$\overline{\mathbb{D}}$. -/
def rkcAntiDeriv (θ : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * star (rkcFourier θ (-(k + 1 : ℤ))) * z ^ k

/-- Pointwise evaluation of `rkcAntiDeriv`. -/
@[simp, grind =]
lemma rkcAntiDeriv_apply (θ : ℝ → ℝ) (z : ℂ) :
    rkcAntiDeriv θ z =
      ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * star (rkcFourier θ (-(k + 1 : ℤ))) * z ^ k := by rfl

/-- Function-level unfolding of `rkcAntiDeriv`. -/
lemma rkcAntiDeriv_def (θ : ℝ → ℝ) :
    rkcAntiDeriv θ =
      fun z ↦ ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * star (rkcFourier θ (-(k + 1 : ℤ))) * z ^ k := by
  rfl

/-! ### Boundary Smoothness, Periodicity, and $O(|n|^{-3})$ Fourier Decay -/

private lemma kernelP_zero_alpha {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    kernelP 0 k x = (k : ℝ)⁻¹ := by
  rw [kernelP_apply]
  simp only [Real.rpow_zero, mul_one, integral_pow]
  rw [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, ← Nat.cast_add_one,
    Nat.sub_add_cancel hk]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hk0]

/-- `rkcBoundary θ` is $2\pi$-periodic whenever $\theta(\varphi + 2\pi) = \theta(\varphi) + 2\pi$.
-/
theorem rkcBoundary_periodic {θ : ℝ → ℝ}
    (hθ_per : ∀ φ : ℝ, θ (φ + 2 * Real.pi) = θ φ + 2 * Real.pi) :
    Function.Periodic (rkcBoundary θ) (2 * Real.pi) := by
  intro φ
  rw [rkcBoundary_apply, rkcBoundary_apply, hθ_per, Complex.unitCircleParam_def,
    Complex.unitCircleParam_def]
  rw [show Complex.I * ((θ φ + 2 * Real.pi : ℝ) : ℂ) =
      Complex.I * (θ φ : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- `rkcBoundary θ` has unit modulus everywhere. -/
theorem rkcBoundary_norm (θ : ℝ → ℝ) (φ : ℝ) : ‖rkcBoundary θ φ‖ = 1 :=
  Complex.norm_unitCircleParam (θ φ)

/-- `rkcBoundary θ` is $C^3$ whenever $\theta$ is $C^3$. -/
theorem rkcBoundary_contDiff {θ : ℝ → ℝ} (hθ_c3 : ContDiff ℝ 3 θ) :
    ContDiff ℝ 3 (rkcBoundary θ) := by
  have heq : rkcBoundary θ = fun φ ↦ Complex.exp ((Complex.ofRealCLM (θ φ)) * Complex.I) := by
    ext φ
    rw [rkcBoundary_apply, Complex.unitCircleParam_def, Complex.ofRealCLM_apply, mul_comm]
  rw [heq]
  have hexp : ContDiff ℝ 3 (Complex.exp : ℂ → ℂ) :=
    (Complex.contDiff_exp : ContDiff ℂ 3 Complex.exp).restrict_scalars ℝ
  exact hexp.comp (((Complex.ofRealCLM : ℝ →L[ℝ] ℂ).contDiff.comp hθ_c3).mul contDiff_const)

/-- Explicit integral formula for `rkcFourier θ n`. -/
theorem rkcFourier_eq_integral (θ : ℝ → ℝ) (n : ℤ) :
    rkcFourier θ n =
      (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-Complex.I * (n : ℂ) * φ) * rkcBoundary θ φ := by
  rw [rkcFourier_apply, fourierCoeffOn_eq_integral]
  simp only [smul_eq_mul, Complex.real_smul]
  have h1 : (1 / (2 * Real.pi - 0) : ℝ) = (2 * Real.pi)⁻¹ := by simp [sub_zero]
  rw [h1]
  push_cast
  congr 1
  refine intervalIntegral.integral_congr fun φ _ ↦ ?_
  rw [fourier_coe_apply]
  congr 2
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  rw [sub_zero]
  field_simp [hpi]

/-- Cubic Fourier decay: for $\theta \in C^3(\mathbb{R})$ with
$\theta(\varphi + 2\pi) = \theta(\varphi) + 2\pi$, there exists $M \ge 0$ such that
$\|d_n\| \le M / |n|^3$ for all $n \ne 0$. -/
theorem norm_rkcFourier_le_div_cube {θ : ℝ → ℝ} (hθ_c3 : ContDiff ℝ 3 θ)
    (hθ_per : ∀ φ : ℝ, θ (φ + 2 * Real.pi) = θ φ + 2 * Real.pi) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℤ, n ≠ 0 → ‖rkcFourier θ n‖ ≤ M / |(n : ℝ)| ^ 3 := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hf_c3 : ContDiff ℝ 3 (rkcBoundary θ) := rkcBoundary_contDiff hθ_c3
  have hf_per : Function.Periodic (rkcBoundary θ) (2 * Real.pi) := rkcBoundary_periodic hθ_per
  have hcont3 : Continuous (iteratedDeriv 3 (rkcBoundary θ)) :=
    hf_c3.continuous_iteratedDeriv (m := 3) (by simp)
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hcont3.continuousOn
  let M : ℝ := max M₀ 0
  refine ⟨M, le_max_right _ _, fun n hn ↦ ?_⟩
  have h_it := TauCeti.fourierCoeffOn_iteratedDeriv (T := 2 * Real.pi) hf_c3 hf_per 0 n le_rfl
  have h_bd : ‖fourierCoeffOn (lt_add_of_pos_right 0 Real.two_pi_pos)
      (iteratedDeriv 3 (rkcBoundary θ)) n‖ ≤ M := by
    refine TauCeti.norm_fourierCoeffOn_le (E := ℂ) (lt_add_of_pos_right 0 Real.two_pi_pos) ?_ n
    intro x hx
    rw [zero_add] at hx
    exact (hM₀ x (Set.Ioc_subset_Icc_self hx)).trans (le_max_left _ _)
  have h_coeff : fourierCoeffOn (lt_add_of_pos_right 0 Real.two_pi_pos) (rkcBoundary θ) n =
      rkcFourier θ n := by
    rw [rkcFourier_apply, fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]
    simp only [zero_add, sub_zero, smul_eq_mul, Complex.real_smul]
    congr 1
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [fourier_coe_apply, fourier_coe_apply, zero_add]
  have h2pi_c : (2 * (Real.pi : ℂ)) ≠ 0 := by
    norm_cast; exact Real.two_pi_pos.ne'
  have hfac : (2 * Real.pi * Complex.I * (n : ℂ) / ((2 * Real.pi : ℝ) : ℂ)) =
      Complex.I * (n : ℂ) := by
    push_cast
    field_simp [h2pi_c]
  rw [h_coeff, hfac] at h_it
  rw [h_it, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast] at h_bd
  have h_abs_pos : 0 < |(n : ℝ)| ^ 3 := pow_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hn)) 3
  exact (le_div_iff₀' h_abs_pos).mpr h_bd

/-- Summability of $k \|d_k\|$ over $k \in \mathbb{N}$. -/
theorem summable_nat_mul_rkcFourier {θ : ℝ → ℝ} (hθ_c3 : ContDiff ℝ 3 θ)
    (hθ_per : ∀ φ : ℝ, θ (φ + 2 * Real.pi) = θ φ + 2 * Real.pi) :
    Summable fun k : ℕ ↦ (k : ℝ) * ‖rkcFourier θ (k : ℤ)‖ := by
  obtain ⟨M, hM, hbd⟩ := norm_rkcFourier_le_div_cube hθ_c3 hθ_per
  have hinv2 : Summable fun k : ℕ ↦ M * ((k : ℝ) ^ 2)⁻¹ :=
    (Real.summable_nat_pow_inv (p := 2) |>.mpr (by decide)).mul_left M
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hinv2
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hkn : (k : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hk
    have hbd_k := hbd (k : ℤ) hkn
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg k)] at hbd_k
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    calc (k : ℝ) * ‖rkcFourier θ (k : ℤ)‖
        ≤ (k : ℝ) * (M / (k : ℝ) ^ 3) := mul_le_mul_of_nonneg_left hbd_k hk_pos.le
      _ = M * ((k : ℝ) ^ 2)⁻¹ := by field_simp [hk_pos.ne']

/-- Summability of $(k + 1) \|d_{-(k+1)}\|$ over $k \in \mathbb{N}$. -/
theorem summable_succ_mul_rkcFourier_neg {θ : ℝ → ℝ} (hθ_c3 : ContDiff ℝ 3 θ)
    (hθ_per : ∀ φ : ℝ, θ (φ + 2 * Real.pi) = θ φ + 2 * Real.pi) :
    Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * ‖rkcFourier θ (-(k + 1 : ℤ))‖ := by
  obtain ⟨M, hM, hbd⟩ := norm_rkcFourier_le_div_cube hθ_c3 hθ_per
  have hinv2 : Summable fun k : ℕ ↦ M * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
    ((Real.summable_nat_pow_inv (p := 2) |>.mpr (by decide)).comp_injective
      Nat.succ_injective).mul_left M
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hinv2
  have hkn : -(k + 1 : ℤ) ≠ 0 := by omega
  have hbd_k := hbd (-(k + 1 : ℤ)) hkn
  have hcast : |((-(k + 1 : ℤ) : ℤ) : ℝ)| = ((k + 1 : ℕ) : ℝ) := by
    push_cast; rw [abs_neg, abs_of_pos (by positivity)]
  rw [hcast] at hbd_k
  have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  calc ((k + 1 : ℕ) : ℝ) * ‖rkcFourier θ (-(k + 1 : ℤ))‖
      ≤ ((k + 1 : ℕ) : ℝ) * (M / ((k + 1 : ℕ) : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left hbd_k hk_pos.le
    _ = M * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by field_simp [hk_pos.ne']

/-- Absolute summability of `(rkcFourier θ : ℤ → ℂ)`. -/
theorem summable_rkcFourier {θ : ℝ → ℝ} (hθ_c3 : ContDiff ℝ 3 θ)
    (hθ_per : ∀ φ : ℝ, θ (φ + 2 * Real.pi) = θ φ + 2 * Real.pi) :
    Summable (rkcFourier θ) := by
  have hs_pos_n : Summable fun k : ℕ ↦ ‖rkcFourier θ (k : ℤ)‖ := by
    have h0 := (summable_nat_mul_rkcFourier hθ_c3 hθ_per).comp_injective Nat.succ_injective
    have hs1 : Summable fun k : ℕ ↦ ‖rkcFourier θ ((k + 1 : ℕ) : ℤ)‖ := by
      refine h0.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
      rw [Function.comp_apply, Nat.succ_eq_add_one]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hk1 (norm_nonneg _)
    exact (summable_nat_add_iff 1 (f := fun k : ℕ ↦ ‖rkcFourier θ (k : ℤ)‖)).mp hs1
  have hs_pos : Summable fun k : ℕ ↦ rkcFourier θ (k : ℤ) := hs_pos_n.of_norm
  have hs_neg_succ : Summable fun k : ℕ ↦ rkcFourier θ (-(k + 1 : ℤ)) := by
    refine .of_norm ((summable_succ_mul_rkcFourier_neg hθ_c3 hθ_per).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_)
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hk1 (norm_nonneg _)
  have hs_neg : Summable fun k : ℕ ↦ rkcFourier θ (-(k : ℤ)) := by
    refine (summable_nat_add_iff 1 (f := fun k : ℕ ↦ rkcFourier θ (-(k : ℤ)))).mp ?_
    simpa only [Nat.cast_add, Nat.cast_one, neg_add] using hs_neg_succ
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨hs_pos, hs_neg⟩

/-! ### Pointwise Fourier Inversion and Boundary Values of `rkcExt` -/

/-- On the unit circle, `rkcExt θ (e^{iφ}) = e^{iθ(φ)} = rkcBoundary θ φ`. -/
theorem rkcExt_unitCircleParam {θ : ℝ → ℝ} (hθ_c3 : ContDiff ℝ 3 θ)
    (hθ_per : ∀ φ : ℝ, θ (φ + 2 * Real.pi) = θ φ + 2 * Real.pi) (φ : ℝ) :
    rkcExt θ (Complex.unitCircleParam φ) = rkcBoundary θ φ := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hf_per : Function.Periodic (rkcBoundary θ) (2 * Real.pi) := rkcBoundary_periodic hθ_per
  have hf_cont : Continuous (rkcBoundary θ) := (rkcBoundary_contDiff hθ_c3).continuous
  let f_circ : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨hf_per.lift, hf_cont.quotient_liftOn' _⟩
  have hf_coe (x : ℝ) : f_circ (x : AddCircle (2 * Real.pi)) = rkcBoundary θ x :=
    hf_per.lift_coe x
  have hfc_eq (n : ℤ) : fourierCoeff f_circ n = rkcFourier θ n := by
    rw [TauCeti.fourierCoeff_eq_fourierCoeffOn 0 f_circ n, rkcFourier_apply,
      fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]
    simp only [hf_coe, zero_add, sub_zero, smul_eq_mul, Complex.real_smul]
    congr 1
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [fourier_coe_apply, fourier_coe_apply, zero_add]
  have hs_fc : Summable (fourierCoeff f_circ) := by
    have hfun : fourierCoeff f_circ = rkcFourier θ := funext hfc_eq
    rw [hfun]
    exact summable_rkcFourier hθ_c3 hθ_per
  have hsum := hasSum_fourier_series_of_summable hs_fc
  have hpt : HasSum (fun n : ℤ ↦ rkcFourier θ n * Complex.exp (Complex.I * (n : ℂ) * φ))
      (rkcBoundary θ φ) := by
    have hev := (ContinuousMap.evalCLM ℂ (φ : AddCircle (2 * Real.pi))).hasSum hsum
    rw [ContinuousMap.evalCLM_apply, hf_coe] at hev
    refine hev.congr_fun fun n ↦ ?_
    rw [ContinuousMap.evalCLM_apply, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, hfc_eq,
      fourier_coe_apply]
    congr 2
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hpi]
  have hs_abs : Summable fun n : ℤ ↦ rkcFourier θ n * Complex.exp (Complex.I * (n : ℂ) * φ) :=
    hpt.summable
  have hs2 : Summable fun k : ℕ ↦
      star (rkcFourier θ (-(k + 1 : ℤ))) * (Complex.unitCircleParam φ) ^ (k + 1) := by
    refine .of_norm ((summable_succ_mul_rkcFourier_neg hθ_c3 hθ_per).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_)
    rw [norm_mul, norm_star, norm_pow, Complex.norm_unitCircleParam, one_pow, mul_one]
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hk1 (norm_nonneg _)
  have hneg_sum : HasSum
      (fun k : ℕ ↦ rkcFourier θ (-(k + 1 : ℤ)) *
        Complex.exp (Complex.I * (-(k + 1 : ℤ) : ℂ) * φ))
      (star (rkcAnti θ (Complex.unitCircleParam φ))) := by
    have hst := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasSum hs2.hasSum
    change HasSum
      (fun k : ℕ ↦ Complex.conjCLE
        (star (rkcFourier θ (-(k + 1 : ℤ))) * (Complex.unitCircleParam φ) ^ (k + 1)))
      (star (rkcAnti θ (Complex.unitCircleParam φ))) at hst
    refine hst.congr_fun fun k ↦ ?_
    rw [Complex.conjCLE_apply, map_mul, map_pow]
    have hss : (starRingEnd ℂ) (star (rkcFourier θ (-(k + 1 : ℤ)))) =
        rkcFourier θ (-(k + 1 : ℤ)) := star_star _
    rw [hss]
    change rkcFourier θ (-(k + 1 : ℤ)) * Complex.exp (Complex.I * (-(k + 1 : ℤ) : ℂ) * φ) =
      rkcFourier θ (-(k + 1 : ℤ)) * (star (Complex.unitCircleParam φ)) ^ (k + 1)
    rw [Complex.star_unitCircleParam, Complex.unitCircleParam_def, ← Complex.exp_nat_mul]
    congr 2
    push_cast; ring
  have hs_pos_z : Summable fun k : ℕ ↦
      rkcFourier θ (k : ℤ) * Complex.exp (Complex.I * ((k : ℤ) : ℂ) * φ) :=
    hs_abs.comp_injective Nat.cast_injective
  have hs_neg_z : Summable fun k : ℕ ↦
      rkcFourier θ (-((k : ℤ) + 1)) * Complex.exp (Complex.I * ((-((k : ℤ) + 1) : ℤ) : ℂ) * φ) :=
    hs_abs.comp_injective fun a b hab ↦ by omega
  have htot := @tsum_of_nat_of_neg_add_one ℂ _ _ _ _
    (fun n : ℤ ↦ rkcFourier θ n * Complex.exp (Complex.I * (n : ℂ) * φ)) hs_pos_z hs_neg_z
  have hpos_eq :
      (∑' k : ℕ, rkcFourier θ (k : ℤ) * Complex.exp (Complex.I * ((k : ℤ) : ℂ) * φ)) =
        rkcHol θ (Complex.unitCircleParam φ) := by
    rw [rkcHol_apply]
    refine tsum_congr fun k ↦ ?_
    rw [Complex.unitCircleParam_def, ← Complex.exp_nat_mul]
    congr 2; push_cast; ring
  have hneg_eq :
      (∑' k : ℕ, rkcFourier θ (-((k : ℤ) + 1)) *
          Complex.exp (Complex.I * ((-((k : ℤ) + 1) : ℤ) : ℂ) * φ)) =
        star (rkcAnti θ (Complex.unitCircleParam φ)) := by
    rw [← hneg_sum.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    congr 2; push_cast; ring
  rw [rkcExt_apply, ← hpos_eq, ← hneg_eq, ← htot, hpt.tsum_eq]

/-! ### Harmonic ($\alpha = 0$) Series Representation of `rkcPoisson θ` -/

/-- `rkcPoisson θ` has harmonic series expansion `HasAlphaSeries 0 (rkcPoisson θ) (rkcCoeff θ)`,
is $\alpha$-harmonic (`IsAlphaHarmonic 0`), and equals `rkcExt θ` on `Complex.openUnitDisk`. -/
theorem hasAlphaSeries_rkcPoisson {θ : ℝ → ℝ} (hθ_c3 : ContDiff ℝ 3 θ) :
    HasAlphaSeries 0 (rkcPoisson θ) (rkcCoeff θ) := by
  have hrad :=
    (hasAlphaSeries_iff.mp (poissonKernelAlpha_hasAlphaSeries (α := 0) (by norm_num) 0)).1
  have hrad_c : HasUnitConvergenceRadius (rkcCoeff θ) := by
    rw [hasUnitConvergenceRadius_iff] at hrad ⊢
    intro r hr
    filter_upwards [hrad r hr] with k hk
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Int.natAbs_zero, Nat.cast_zero, inv_zero, Real.rpow_zero]
      exact hr.le
    · have hbd : ‖rkcFourier θ k‖ ≤ 1 := by
        rw [rkcFourier_apply]
        exact TauCeti.norm_fourierCoeffOn_le (E := ℂ) Real.two_pi_pos
          (fun φ _ ↦ by rw [rkcBoundary_norm]) k
      have hle : ‖rkcCoeff θ k‖ ≤
          ‖if 0 ≤ k then Complex.exp (-Complex.I * (k : ℂ) * (0 : ℝ))
            else Complex.exp (Complex.I * (k.natAbs : ℂ) * (0 : ℝ)) /
              ((Real.Gamma (0 + 1) * Real.Gamma (k.natAbs : ℝ) /
                Real.Gamma ((k.natAbs : ℝ) + 0 + 1) : ℝ) : ℂ)‖ := by
        by_cases hkn : 0 ≤ k
        · simp only [rkcCoeff, hkn, ↓reduceIte, Complex.ofReal_zero, mul_zero,
            Complex.exp_zero, norm_one]
          exact hbd
        · have hk1 : 1 ≤ k.natAbs := by omega
          simp only [rkcCoeff, hkn, ↓reduceIte, Complex.ofReal_zero, mul_zero,
            Complex.exp_zero, one_div, norm_mul, Complex.norm_natCast, norm_inv,
            Complex.norm_real, Real.norm_eq_abs, ← kernelP_one_eq_beta (α := 0) (by norm_num) hk1]
          rw [kernelP_zero_alpha hk1 1, abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hk1)), inv_inv]
          exact mul_le_of_le_one_right (Nat.cast_nonneg _) hbd
      exact (Real.rpow_le_rpow (norm_nonneg _) hle (by positivity)).trans hk
  refine hasAlphaSeries_iff.mpr ⟨hrad_c, fun z hz ↦ ?_⟩
  have hnorm_disk : (‖z‖ : ℂ) ∈ Complex.openUnitDisk := by
    simpa [Complex.mem_openUnitDisk_iff] using Complex.mem_openUnitDisk_iff.mp hz
  have hsum_z := poissonKernelAlpha_hasSum (α := 0) (by norm_num) hz
  have hsum_norm := poissonKernelAlpha_hasSum (α := 0) (by norm_num) hnorm_disk 0
  have hz_lt : ‖z‖ < 1 := Complex.mem_openUnitDisk_iff.mp hz
  have hP_nn (k : ℕ) : 0 ≤ kernelP 0 (k + 1) (‖z‖ ^ 2) := by
    rw [kernelP_zero_alpha (Nat.succ_pos k) _]; positivity
  have hB_pos (k : ℕ) :
      0 < Real.Gamma (0 + 1) * Real.Gamma ((k + 1 : ℕ) : ℝ) /
        Real.Gamma (((k + 1 : ℕ) : ℝ) + 0 + 1) := by
    rw [← kernelP_one_eq_beta (α := 0) (by norm_num) (Nat.succ_pos k),
      kernelP_zero_alpha (Nat.succ_pos k) 1]
    positivity
  have hbnd_meas : Measurable (rkcBoundary θ) :=
    (rkcBoundary_contDiff hθ_c3).continuous.measurable
  let R₁ : ℝ := ∑' k : ℕ, ‖z‖ ^ k
  have hF₁_int : IntervalIntegrable (fun φ : ℝ ↦
      (∑' k : ℕ, Complex.exp (-Complex.I * (k : ℂ) * φ) * z ^ k) * rkcBoundary θ φ)
      volume 0 (2 * Real.pi) := by
    refine (intervalIntegrable_const (c := R₁) (μ := volume) (a := 0) (b := 2 * Real.pi)).mono_fun'
      ?_ ?_
    · have hcont : Continuous fun φ : ℝ ↦
          ∑' k : ℕ, Complex.exp (-Complex.I * (k : ℂ) * φ) * z ^ k := by
        refine continuous_tsum (fun k ↦ (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).mul continuous_const)
          (summable_geometric_of_lt_one (norm_nonneg z) hz_lt) fun k φ ↦ ?_
        rw [norm_mul, norm_pow,
          show -Complex.I * (k : ℂ) * (φ : ℂ) = (-((k : ℝ) * φ) : ℝ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact hcont.aestronglyMeasurable.mul hbnd_meas.aestronglyMeasurable
    · rw [Set.uIoc_of_le Real.two_pi_pos.le]
      refine (ae_restrict_mem measurableSet_Ioc).mono fun φ _ ↦ ?_
      dsimp only
      rw [norm_mul, rkcBoundary_norm, mul_one]
      refine (norm_tsum_le_tsum_norm ?_).trans_eq (tsum_congr fun k ↦ ?_)
      · refine (summable_geometric_of_lt_one (norm_nonneg z) hz_lt).congr fun k ↦ ?_
        rw [norm_mul, norm_pow,
          show -Complex.I * (k : ℂ) * (φ : ℂ) = (-((k : ℝ) * φ) : ℝ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
      · rw [norm_mul, norm_pow,
          show -Complex.I * (k : ℂ) * (φ : ℂ) = (-((k : ℝ) * φ) : ℝ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  let b_norm : ℕ → ℝ := fun k ↦
    (Real.Gamma (0 + 1) * Real.Gamma ((k + 1 : ℕ) : ℝ) /
      Real.Gamma (((k + 1 : ℕ) : ℝ) + 0 + 1))⁻¹ *
      kernelP 0 (k + 1) (‖z‖ ^ 2) * ‖z‖ ^ (k + 1)
  have hb_summable : Summable b_norm := by
    have hnorm_2 := hsum_norm.2.1
    have heq : (fun k : ℕ ↦ ‖(Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * (0 : ℝ)) /
        ((Real.Gamma (0 + 1) * Real.Gamma ((k + 1 : ℕ) : ℝ) /
          Real.Gamma (((k + 1 : ℕ) : ℝ) + 0 + 1) : ℝ) : ℂ)) *
        (kernelP 0 (k + 1) (‖(‖z‖ : ℂ)‖ ^ 2) : ℂ) * (star (‖z‖ : ℂ)) ^ (k + 1)‖) = b_norm := by
      ext k
      simp only [b_norm, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_div, norm_mul,
        norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hB_pos k), norm_pow, norm_star,
        abs_of_nonneg (norm_nonneg z), abs_of_nonneg (hP_nn k)]
    rw [← heq]
    exact hnorm_2.norm
  have hsum_I₁ :
      HasSum (fun k : ℕ ↦
          (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
            (Complex.exp (-Complex.I * (k : ℂ) * φ) * z ^ k) * rkcBoundary θ φ)
        ((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (∑' k : ℕ, Complex.exp (-Complex.I * (k : ℂ) * φ) * z ^ k) * rkcBoundary θ φ) := by
    refine HasSum.mul_left _ ?_
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (bound := fun k _ ↦ ‖z‖ ^ k) ?_ ?_
      (Eventually.of_forall fun _ _ ↦ summable_geometric_of_lt_one (norm_nonneg z) hz_lt)
      intervalIntegrable_const ?_
    · intro k
      exact (((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).mul continuous_const).measurable.mul
        hbnd_meas).aestronglyMeasurable
    · intro k
      refine Eventually.of_forall fun φ _ ↦ ?_
      rw [norm_mul, norm_mul, norm_pow, rkcBoundary_norm, mul_one,
        show -Complex.I * (k : ℂ) * (φ : ℂ) = (-((k : ℝ) * φ) : ℝ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
    · refine Eventually.of_forall fun φ _ ↦ ((hsum_z φ).1.hasSum).mul_right (rkcBoundary θ φ)
  have hsum_I₂ :
      HasSum (fun k : ℕ ↦
          (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
            ((Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * φ) /
              ((Real.Gamma (0 + 1) * Real.Gamma ((k + 1 : ℕ) : ℝ) /
                Real.Gamma (((k + 1 : ℕ) : ℝ) + 0 + 1) : ℝ) : ℂ)) *
              (kernelP 0 (k + 1) (‖z‖ ^ 2) : ℂ) * (star z) ^ (k + 1)) * rkcBoundary θ φ)
        ((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (∑' k : ℕ, (Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * φ) /
            ((Real.Gamma (0 + 1) * Real.Gamma ((k + 1 : ℕ) : ℝ) /
              Real.Gamma (((k + 1 : ℕ) : ℝ) + 0 + 1) : ℝ) : ℂ)) *
            (kernelP 0 (k + 1) (‖z‖ ^ 2) : ℂ) * (star z) ^ (k + 1)) * rkcBoundary θ φ) := by
    refine HasSum.mul_left _ ?_
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (bound := fun k _ ↦ b_norm k) ?_ ?_ (Eventually.of_forall fun _ _ ↦ hb_summable)
      intervalIntegrable_const ?_
    · intro k
      exact ((((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).div_const _).mul
        continuous_const |>.mul continuous_const).measurable.mul hbnd_meas).aestronglyMeasurable
    · intro k
      refine Eventually.of_forall fun φ _ ↦ ?_
      dsimp only [b_norm]
      rw [norm_mul, rkcBoundary_norm, mul_one, norm_mul, norm_mul, norm_div,
        show Complex.I * ((k + 1 : ℕ) : ℂ) * (φ : ℂ) =
          (((k + 1 : ℕ) : ℝ) * φ : ℝ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg (hB_pos k).le,
        one_div, Complex.norm_real, Real.norm_of_nonneg (hP_nn k), norm_pow, norm_star]
    · refine Eventually.of_forall fun φ _ ↦ ((hsum_z φ).2.1.hasSum).mul_right (rkcBoundary θ φ)
  have hF₂_int : IntervalIntegrable (fun φ : ℝ ↦
      (∑' k : ℕ, (Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * φ) /
        ((Real.Gamma (0 + 1) * Real.Gamma ((k + 1 : ℕ) : ℝ) /
          Real.Gamma (((k + 1 : ℕ) : ℝ) + 0 + 1) : ℝ) : ℂ)) *
        (kernelP 0 (k + 1) (‖z‖ ^ 2) : ℂ) * (star z) ^ (k + 1)) * rkcBoundary θ φ)
      volume 0 (2 * Real.pi) := by
    refine (intervalIntegrable_const (c := ∑' k : ℕ, b_norm k) (μ := volume)
      (a := 0) (b := 2 * Real.pi)).mono_fun' ?_ ?_
    · have hcont : Continuous fun φ : ℝ ↦
          ∑' k : ℕ, (Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * φ) /
            ((Real.Gamma (0 + 1) * Real.Gamma ((k + 1 : ℕ) : ℝ) /
              Real.Gamma (((k + 1 : ℕ) : ℝ) + 0 + 1) : ℝ) : ℂ)) *
            (kernelP 0 (k + 1) (‖z‖ ^ 2) : ℂ) * (star z) ^ (k + 1) := by
        refine continuous_tsum (fun k ↦ (((Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).div_const _).mul continuous_const).mul
          continuous_const) hb_summable fun k φ ↦ ?_
        dsimp only [b_norm]
        rw [norm_mul, norm_mul, norm_div,
          show Complex.I * ((k + 1 : ℕ) : ℂ) * (φ : ℂ) =
            (((k + 1 : ℕ) : ℝ) * φ : ℝ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg (hB_pos k).le,
          one_div, Complex.norm_real, Real.norm_of_nonneg (hP_nn k), norm_pow, norm_star]
      exact hcont.aestronglyMeasurable.mul hbnd_meas.aestronglyMeasurable
    · rw [Set.uIoc_of_le Real.two_pi_pos.le]
      refine (ae_restrict_mem measurableSet_Ioc).mono fun φ _ ↦ ?_
      dsimp only
      rw [norm_mul, rkcBoundary_norm, mul_one]
      refine (norm_tsum_le_tsum_norm ?_).trans_eq (tsum_congr fun k ↦ ?_)
      · refine hb_summable.congr fun k ↦ ?_
        dsimp only [b_norm]
        rw [norm_mul, norm_mul, norm_div,
          show Complex.I * ((k + 1 : ℕ) : ℂ) * (φ : ℂ) =
            (((k + 1 : ℕ) : ℝ) * φ : ℝ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg (hB_pos k).le,
          one_div, Complex.norm_real, Real.norm_of_nonneg (hP_nn k), norm_pow, norm_star]
      · dsimp only [b_norm]
        rw [norm_mul, norm_mul, norm_div,
          show Complex.I * ((k + 1 : ℕ) : ℂ) * (φ : ℂ) =
            (((k + 1 : ℕ) : ℝ) * φ : ℝ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg (hB_pos k).le,
          one_div, Complex.norm_real, Real.norm_of_nonneg (hP_nn k), norm_pow, norm_star]
  have hterm₁ (k : ℕ) :
      (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (Complex.exp (-Complex.I * (k : ℂ) * φ) * z ^ k) * rkcBoundary θ φ =
        rkcCoeff θ (k : ℤ) * z ^ k := by
    have hp : (fun φ : ℝ ↦
          (Complex.exp (-Complex.I * (k : ℂ) * φ) * z ^ k) * rkcBoundary θ φ) =
        fun φ : ℝ ↦
          z ^ k * (Complex.exp (-Complex.I * ((k : ℤ) : ℂ) * φ) * rkcBoundary θ φ) := by
      ext φ; push_cast; ring
    rw [hp, intervalIntegral.integral_const_mul, rkcCoeff, ite_eq_left (Nat.cast_nonneg k),
      rkcFourier_eq_integral]
    ring
  have hterm₂ (k : ℕ) :
      (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ((Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * φ) /
            ((Real.Gamma (0 + 1) * Real.Gamma ((k + 1 : ℕ) : ℝ) /
              Real.Gamma (((k + 1 : ℕ) : ℝ) + 0 + 1) : ℝ) : ℂ)) *
            (kernelP 0 (k + 1) (‖z‖ ^ 2) : ℂ) * (star z) ^ (k + 1)) * rkcBoundary θ φ =
        rkcCoeff θ (-(k + 1 : ℤ)) *
          (kernelP 0 (k + 1) (‖z‖ ^ 2) : ℂ) * (star z) ^ (k + 1) := by
    have hnot : ¬ (0 : ℤ) ≤ -(k + 1 : ℤ) := by omega
    have hnat : (-(k + 1 : ℤ)).natAbs = k + 1 := by omega
    have hB_eq : (Real.Gamma (0 + 1) * Real.Gamma ((k + 1 : ℕ) : ℝ) /
          Real.Gamma (((k + 1 : ℕ) : ℝ) + 0 + 1) : ℝ) = ((k + 1 : ℕ) : ℝ)⁻¹ := by
      rw [← kernelP_one_eq_beta (α := 0) (by norm_num) (Nat.succ_pos k),
        kernelP_zero_alpha (Nat.succ_pos k) 1]
    have hp : (fun φ : ℝ ↦
        ((Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * φ) /
          ((Real.Gamma (0 + 1) * Real.Gamma ((k + 1 : ℕ) : ℝ) /
            Real.Gamma (((k + 1 : ℕ) : ℝ) + 0 + 1) : ℝ) : ℂ)) *
          (kernelP 0 (k + 1) (‖z‖ ^ 2) : ℂ) * (star z) ^ (k + 1)) * rkcBoundary θ φ) =
        fun φ : ℝ ↦ ((k + 1 : ℕ) : ℂ) * (kernelP 0 (k + 1) (‖z‖ ^ 2) : ℂ) * (star z) ^ (k + 1) *
          (Complex.exp (-Complex.I * (-(k + 1 : ℤ) : ℂ) * φ) * rkcBoundary θ φ) := by
      ext φ
      rw [hB_eq, show -Complex.I * (-(k + 1 : ℤ) : ℂ) * φ =
        Complex.I * ((k + 1 : ℕ) : ℂ) * φ by push_cast; ring, Complex.ofReal_inv, div_inv_eq_mul]
      push_cast; ring
    rw [hp, intervalIntegral.integral_const_mul, rkcCoeff, ite_eq_right hnot, hnat,
      rkcFourier_eq_integral]
    push_cast; ring
  have hs₁ : Summable fun k : ℕ ↦ rkcCoeff θ (k : ℤ) * z ^ k := by
    simp_rw [← hterm₁]; exact hsum_I₁.summable
  have hs₂ : Summable fun k : ℕ ↦
      rkcCoeff θ (-(k + 1 : ℤ)) * (kernelP 0 (k + 1) (‖z‖ ^ 2) : ℂ) * (star z) ^ (k + 1) := by
    simp_rw [← hterm₂]; exact hsum_I₂.summable
  refine ⟨hs₁, hs₂, ?_⟩
  have heq_fn :
      (fun φ : ℝ ↦ poissonKernelAlpha 0 (z * Complex.exp (-Complex.I * φ)) * rkcBoundary θ φ) =
        fun φ : ℝ ↦
          (∑' k : ℕ, Complex.exp (-Complex.I * (k : ℂ) * φ) * z ^ k) * rkcBoundary θ φ +
          (∑' k : ℕ, (Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * φ) /
            ((Real.Gamma (0 + 1) * Real.Gamma ((k + 1 : ℕ) : ℝ) /
              Real.Gamma (((k + 1 : ℕ) : ℝ) + 0 + 1) : ℝ) : ℂ)) *
            (kernelP 0 (k + 1) (‖z‖ ^ 2) : ℂ) * (star z) ^ (k + 1)) * rkcBoundary θ φ := by
    ext φ; rw [(hsum_z φ).2.2, add_mul]
  rw [rkcPoisson_apply, heq_fn, intervalIntegral.integral_add hF₁_int hF₂_int, mul_add]
  simp_rw [← hterm₁, ← hterm₂]
  rw [hsum_I₁.tsum_eq, hsum_I₂.tsum_eq]

/-- `rkcPoisson θ` is $0$-harmonic on `Complex.openUnitDisk`. -/
theorem isAlphaHarmonic_rkcPoisson {θ : ℝ → ℝ} (hθ_c3 : ContDiff ℝ 3 θ) :
    IsAlphaHarmonic 0 (rkcPoisson θ) :=
  alphaHarmonic_of_hasAlphaSeries (by norm_num) (hasAlphaSeries_rkcPoisson hθ_c3)

/-- On `Complex.openUnitDisk`, `rkcPoisson θ` coincides with `rkcExt θ`. -/
theorem rkcPoisson_eq_rkcExt {θ : ℝ → ℝ} (hθ_c3 : ContDiff ℝ 3 θ)
    (hθ_per : ∀ φ : ℝ, θ (φ + 2 * Real.pi) = θ φ + 2 * Real.pi)
    {z : ℂ} (hz : z ∈ Complex.openUnitDisk) :
    rkcPoisson θ z = rkcExt θ z := by
  have hser := (hasAlphaSeries_iff.mp (hasAlphaSeries_rkcPoisson hθ_c3)).2 z hz
  rw [hser.2.2, rkcExt_apply, rkcHol_apply, rkcAnti_apply]
  have hs_pos :
      (∑' k : ℕ, rkcCoeff θ (k : ℤ) * z ^ k) = ∑' k : ℕ, rkcFourier θ (k : ℤ) * z ^ k := by
    refine tsum_congr fun k ↦ ?_
    rw [rkcCoeff, ite_eq_left (Nat.cast_nonneg k)]
  have hs_neg :
      (∑' k : ℕ, rkcCoeff θ (-(k + 1 : ℤ)) * (kernelP 0 (k + 1) (‖z‖ ^ 2) : ℂ) *
        (star z) ^ (k + 1)) =
      star (∑' k : ℕ, star (rkcFourier θ (-(k + 1 : ℤ))) * z ^ (k + 1)) := by
    have hsumm : Summable fun k : ℕ ↦ star (rkcFourier θ (-(k + 1 : ℤ))) * z ^ (k + 1) := by
      refine .of_norm ((summable_succ_mul_rkcFourier_neg hθ_c3 hθ_per).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun k ↦ ?_)
      have hz_le : ‖z‖ ≤ 1 := (Complex.mem_openUnitDisk_iff.mp hz).le
      rw [norm_mul, norm_star, norm_pow]
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
      have h1 : ‖rkcFourier θ (-(k + 1 : ℤ))‖ * ‖z‖ ^ (k + 1) ≤
          ‖rkcFourier θ (-(k + 1 : ℤ))‖ * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg z) hz_le) (norm_nonneg _)
      have h2 : 1 * ‖rkcFourier θ (-(k + 1 : ℤ))‖ ≤
          ((k + 1 : ℕ) : ℝ) * ‖rkcFourier θ (-(k + 1 : ℤ))‖ :=
        mul_le_mul_of_nonneg_right hk1 (norm_nonneg _)
      linarith
    have hconj := ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasSum hsumm.hasSum).tsum_eq
    change ∑' k : ℕ, star (star (rkcFourier θ (-(k + 1 : ℤ))) * z ^ (k + 1)) =
      star (∑' k : ℕ, star (rkcFourier θ (-(k + 1 : ℤ))) * z ^ (k + 1)) at hconj
    rw [← hconj]
    refine tsum_congr fun k ↦ ?_
    have hnot : ¬ (0 : ℤ) ≤ -(k + 1 : ℤ) := by omega
    have hnat : (-(k + 1 : ℤ)).natAbs = k + 1 := by omega
    have hk_ne : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    rw [rkcCoeff, ite_eq_right hnot, hnat, kernelP_zero_alpha (Nat.succ_pos k), Complex.ofReal_inv,
      star_mul, star_star, star_pow]
    push_cast
    calc ((k : ℂ) + 1) * rkcFourier θ (-(k + 1 : ℤ)) * ((k : ℂ) + 1)⁻¹ * star z ^ (k + 1)
        = star z ^ (k + 1) * rkcFourier θ (-(k + 1 : ℤ)) *
            (((k : ℂ) + 1) * ((k : ℂ) + 1)⁻¹) := by ring
      _ = star z ^ (k + 1) * rkcFourier θ (-(k + 1 : ℤ)) := by rw [mul_inv_cancel₀ hk_ne, mul_one]
  rw [hs_pos, hs_neg]

/-! ### Uniform Closed-Disk Differentiability and Analyticity of `rkcHol` and `rkcAnti` -/

private lemma pow_sub_mul_deriv_eq (k : ℕ) (z z' : ℂ) :
    z' ^ (k + 1) - z ^ (k + 1) - ((k + 1 : ℕ) : ℂ) * z ^ k * (z' - z) =
      (z' - z) * ∑ j ∈ Finset.range (k + 1), (z' ^ j - z ^ j) * z ^ (k - j) := by
  have h1 : z' ^ (k + 1) - z ^ (k + 1) =
      (z' - z) * ∑ j ∈ Finset.range (k + 1), z' ^ j * z ^ (k - j) := by
    have hcon : (∑ j ∈ Finset.range (k + 1), z' ^ j * z ^ (k - j)) =
        ∑ j ∈ Finset.range (k + 1), z' ^ j * z ^ (k + 1 - 1 - j) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [Nat.add_sub_cancel]
    rw [hcon, mul_comm, geom_sum₂_mul]
  have h2 : ((k + 1 : ℕ) : ℂ) * z ^ k * (z' - z) =
      (z' - z) * ∑ j ∈ Finset.range (k + 1), z ^ j * z ^ (k - j) := by
    have hs : (∑ j ∈ Finset.range (k + 1), z ^ j * z ^ (k - j)) =
        ((k + 1 : ℕ) : ℂ) * z ^ k := by
      have hcon : ∀ j ∈ Finset.range (k + 1), z ^ j * z ^ (k - j) = z ^ k := by
        intro j hj
        rw [Finset.mem_range] at hj
        rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp hj)]
      rw [Finset.sum_congr rfl hcon, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hs]; ring
  rw [h1, h2, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma norm_pow_sub_pow_le {j : ℕ} {z z' : ℂ} (hz : ‖z‖ ≤ 1) (hz' : ‖z'‖ ≤ 1) :
    ‖z' ^ j - z ^ j‖ ≤ (j : ℝ) * ‖z' - z‖ := by
  rcases j with _ | m
  · simp
  · have hsum : z' ^ (m + 1) - z ^ (m + 1) =
        (z' - z) * ∑ i ∈ Finset.range (m + 1), z' ^ i * z ^ (m - i) := by
      have hcon : (∑ i ∈ Finset.range (m + 1), z' ^ i * z ^ (m - i)) =
          ∑ i ∈ Finset.range (m + 1), z' ^ i * z ^ (m + 1 - 1 - i) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [Nat.add_sub_cancel]
      rw [hcon, mul_comm, geom_sum₂_mul]
    rw [hsum, norm_mul]
    have hsum_le : ‖∑ i ∈ Finset.range (m + 1), z' ^ i * z ^ (m - i)‖ ≤ ((m + 1 : ℕ) : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i ∈ Finset.range (m + 1), ‖z' ^ i * z ^ (m - i)‖
          ≤ ∑ _i ∈ Finset.range (m + 1), (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [norm_mul, norm_pow, norm_pow]
            calc ‖z'‖ ^ i * ‖z‖ ^ (m - i)
                ≤ 1 * 1 := mul_le_mul (pow_le_one₀ (norm_nonneg _) hz')
                  (pow_le_one₀ (norm_nonneg _) hz) (pow_nonneg (norm_nonneg _) _) zero_le_one
              _ = 1 := one_mul 1
        _ = ((m + 1 : ℕ) : ℝ) := by simp
    calc ‖z' - z‖ * ‖∑ i ∈ Finset.range (m + 1), z' ^ i * z ^ (m - i)‖
        ≤ ‖z' - z‖ * ((m + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)
      _ = ((m + 1 : ℕ) : ℝ) * ‖z' - z‖ := mul_comm _ _

private lemma uniform_pow_series_approx {a : ℕ → ℂ}
    (ha : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * ‖a (k + 1)‖)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ closedBall (0 : ℂ) 1, ∀ z' ∈ closedBall (0 : ℂ) 1, ‖z' - z‖ < δ →
      ‖(∑' k : ℕ, a (k + 1) * z' ^ (k + 1)) - (∑' k : ℕ, a (k + 1) * z ^ (k + 1)) -
        (∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * a (k + 1) * z ^ k) * (z' - z)‖ ≤ ε * ‖z' - z‖ := by
  have hs_abs : ∀ w ∈ closedBall (0 : ℂ) 1, Summable fun k : ℕ ↦ a (k + 1) * w ^ (k + 1) := by
    intro w hw
    rw [mem_closedBall_zero_iff] at hw
    refine .of_norm (ha.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_)
    rw [norm_mul, norm_pow]
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
    have h1 : ‖a (k + 1)‖ * ‖w‖ ^ (k + 1) ≤ ‖a (k + 1)‖ * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hw) (norm_nonneg _)
    have h2 : 1 * ‖a (k + 1)‖ ≤ ((k + 1 : ℕ) : ℝ) * ‖a (k + 1)‖ :=
      mul_le_mul_of_nonneg_right hk1 (norm_nonneg _)
    linarith
  have hs_deriv : ∀ w ∈ closedBall (0 : ℂ) 1,
      Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) * a (k + 1) * w ^ k := by
    intro w hw
    rw [mem_closedBall_zero_iff] at hw
    refine .of_norm (ha.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hw)
  let b : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ) * ‖a (k + 1)‖
  have htail_zero : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, b (k + N)) atTop (𝓝 0) := by
    have hb_has : HasSum b (∑' k : ℕ, b k) := ha.hasSum
    have ht0 : Tendsto (fun N : ℕ ↦ (∑' k : ℕ, b k) - ∑ k ∈ Finset.range N, b k) atTop (𝓝 0) :=
      by simpa only [sub_self] using
        (tendsto_const_nhds (x := ∑' k : ℕ, b k)).sub hb_has.tendsto_sum_nat
    refine ht0.congr fun N ↦ ?_
    exact (eq_sub_of_add_eq' (ha.sum_add_tsum_nat_add N)).symm
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (htail_zero.eventually (Iio_mem_nhds (by positivity : 0 < ε / 4)))
  let C : ℝ := 1 + ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ 2 * ‖a (k + 1)‖
  have hC_pos : 0 < C := by positivity
  refine ⟨ε / (2 * C), by positivity, fun z hz z' hz' hdz ↦ ?_⟩
  have hz_le : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
  have hz'_le : ‖z'‖ ≤ 1 := mem_closedBall_zero_iff.mp hz'
  let T : ℕ → ℂ := fun k ↦
    a (k + 1) * (z' ^ (k + 1) - z ^ (k + 1) - ((k + 1 : ℕ) : ℂ) * z ^ k * (z' - z))
  have hs_T : Summable T := by
    have h1 := ((hs_abs z' hz').sub (hs_abs z hz)).sub ((hs_deriv z hz).mul_right (z' - z))
    refine h1.congr fun k ↦ ?_
    dsimp only [T]; ring
  have hT_eq :
      (∑' k : ℕ, a (k + 1) * z' ^ (k + 1)) - (∑' k : ℕ, a (k + 1) * z ^ (k + 1)) -
          (∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * a (k + 1) * z ^ k) * (z' - z) =
        ∑' k : ℕ, T k := by
    rw [← (hs_abs z' hz').tsum_sub (hs_abs z hz), ← tsum_mul_right,
      ← ((hs_abs z' hz').sub (hs_abs z hz)).tsum_sub ((hs_deriv z hz).mul_right (z' - z))]
    refine tsum_congr fun k ↦ ?_
    dsimp only [T]; ring
  rw [hT_eq, ← hs_T.sum_add_tsum_nat_add N]
  have hT_bd_all (k : ℕ) : ‖T k‖ ≤ 2 * b k * ‖z' - z‖ := by
    dsimp only [T, b]
    rw [pow_sub_mul_deriv_eq, ← mul_assoc, mul_comm (a (k + 1)) (z' - z), mul_assoc, norm_mul,
      norm_mul]
    have hsum_le : ‖∑ j ∈ Finset.range (k + 1), (z' ^ j - z ^ j) * z ^ (k - j)‖ ≤
        2 * ((k + 1 : ℕ) : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ j ∈ Finset.range (k + 1), ‖(z' ^ j - z ^ j) * z ^ (k - j)‖
          ≤ ∑ _j ∈ Finset.range (k + 1), (2 : ℝ) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [norm_mul, norm_pow]
            have hsub : ‖z' ^ j - z ^ j‖ ≤ 2 := by
              refine (norm_sub_le _ _).trans ?_
              rw [norm_pow, norm_pow]
              exact (add_le_add (pow_le_one₀ (norm_nonneg _) hz'_le)
                (pow_le_one₀ (norm_nonneg _) hz_le)).trans (by norm_num)
            exact (mul_le_of_le_one_right (norm_nonneg _)
              (pow_le_one₀ (norm_nonneg _) hz_le)).trans hsub
        _ = 2 * ((k + 1 : ℕ) : ℝ) := by simp; ring
    calc ‖z' - z‖ * (‖a (k + 1)‖ * ‖∑ j ∈ Finset.range (k + 1), (z' ^ j - z ^ j) * z ^ (k - j)‖)
        ≤ ‖z' - z‖ * (‖a (k + 1)‖ * (2 * ((k + 1 : ℕ) : ℝ))) := by gcongr
      _ = 2 * (((k + 1 : ℕ) : ℝ) * ‖a (k + 1)‖) * ‖z' - z‖ := by ring
  have hT_bd_head (k : ℕ) : ‖T k‖ ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * ‖a (k + 1)‖ * ‖z' - z‖ ^ 2 := by
    dsimp only [T]
    rw [pow_sub_mul_deriv_eq, ← mul_assoc, mul_comm (a (k + 1)) (z' - z), mul_assoc, norm_mul,
      norm_mul]
    have hsum_le : ‖∑ j ∈ Finset.range (k + 1), (z' ^ j - z ^ j) * z ^ (k - j)‖ ≤
        ((k + 1 : ℕ) : ℝ) ^ 2 * ‖z' - z‖ := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ j ∈ Finset.range (k + 1), ‖(z' ^ j - z ^ j) * z ^ (k - j)‖
          ≤ ∑ _j ∈ Finset.range (k + 1), ((k + 1 : ℕ) : ℝ) * ‖z' - z‖ := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            rw [norm_mul, norm_pow]
            have hj_le : (j : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast hj.le
            have h1 : ‖z' ^ j - z ^ j‖ ≤ ((k + 1 : ℕ) : ℝ) * ‖z' - z‖ :=
              (norm_pow_sub_pow_le hz_le hz'_le).trans
                (mul_le_mul_of_nonneg_right hj_le (norm_nonneg _))
            exact (mul_le_of_le_one_right (norm_nonneg _)
              (pow_le_one₀ (norm_nonneg _) hz_le)).trans h1
        _ = ((k + 1 : ℕ) : ℝ) ^ 2 * ‖z' - z‖ := by simp; ring
    calc ‖z' - z‖ * (‖a (k + 1)‖ * ‖∑ j ∈ Finset.range (k + 1), (z' ^ j - z ^ j) * z ^ (k - j)‖)
        ≤ ‖z' - z‖ * (‖a (k + 1)‖ * (((k + 1 : ℕ) : ℝ) ^ 2 * ‖z' - z‖)) := by gcongr
      _ = ((k + 1 : ℕ) : ℝ) ^ 2 * ‖a (k + 1)‖ * ‖z' - z‖ ^ 2 := by ring
  have hhead : ‖∑ k ∈ Finset.range N, T k‖ ≤ (ε / 2) * ‖z' - z‖ := by
    calc ‖∑ k ∈ Finset.range N, T k‖
        ≤ ∑ k ∈ Finset.range N, ‖T k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ 2 * ‖a (k + 1)‖ * ‖z' - z‖ ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ hT_bd_head k
      _ = (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ 2 * ‖a (k + 1)‖) * ‖z' - z‖ ^ 2 := by
          rw [← Finset.sum_mul]
      _ ≤ C * (‖z' - z‖ * ‖z' - z‖) := by
          rw [sq]
          exact mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (by positivity)
      _ ≤ C * ((ε / (2 * C)) * ‖z' - z‖) := by
          have hdz_le : ‖z' - z‖ ≤ ε / (2 * C) := hdz.le
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hdz_le (norm_nonneg _)) hC_pos.le
      _ = (ε / 2) * ‖z' - z‖ := by field_simp [hC_pos.ne']
  have htail_summ : Summable fun k : ℕ ↦ T (k + N) :=
    hs_T.comp_injective (add_left_injective N)
  have hb_shift : Summable fun k : ℕ ↦ b (k + N) :=
    ha.comp_injective (add_left_injective N)
  have htail_bd_summ : Summable fun k : ℕ ↦ 2 * b (k + N) * ‖z' - z‖ :=
    (hb_shift.mul_left 2).mul_right ‖z' - z‖
  have htail : ‖∑' k : ℕ, T (k + N)‖ ≤ (ε / 2) * ‖z' - z‖ := by
    calc ‖∑' k : ℕ, T (k + N)‖
        ≤ ∑' k : ℕ, ‖T (k + N)‖ := norm_tsum_le_tsum_norm htail_summ.norm
      _ ≤ ∑' k : ℕ, 2 * b (k + N) * ‖z' - z‖ :=
          htail_summ.norm.tsum_le_tsum (fun k ↦ hT_bd_all (k + N)) htail_bd_summ
      _ = (2 * ∑' k : ℕ, b (k + N)) * ‖z' - z‖ := by
          rw [tsum_mul_right, tsum_mul_left]
      _ ≤ (2 * (ε / 4)) * ‖z' - z‖ := by gcongr; exact (hN N le_rfl).le
      _ = (ε / 2) * ‖z' - z‖ := by ring
  exact (norm_add_le _ _).trans (by linarith)

/-- Uniform Fréchet differentiability of `rkcHol θ` on `closedBall 0 1`. -/
theorem uniform_hasFDeriv_rkcHol_closedBall {θ : ℝ → ℝ} (hθ_c3 : ContDiff ℝ 3 θ)
    (hθ_per : ∀ φ : ℝ, θ (φ + 2 * Real.pi) = θ φ + 2 * Real.pi) :
    ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ z ∈ closedBall (0 : ℂ) 1, ∀ z' ∈ closedBall (0 : ℂ) 1,
      ‖z' - z‖ < δ →
        ‖rkcHol θ z' - rkcHol θ z - rkcHolDeriv θ z * (z' - z)‖ ≤ ε * ‖z' - z‖ := by
  let a : ℕ → ℂ := fun k ↦ rkcFourier θ (k : ℤ)
  have ha : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * ‖a (k + 1)‖ :=
    (summable_nat_mul_rkcFourier hθ_c3 hθ_per).comp_injective Nat.succ_injective
  intro ε hε
  obtain ⟨δ, hδ, happrox⟩ := uniform_pow_series_approx ha hε
  refine ⟨δ, hδ, fun z hz z' hz' hdz ↦ ?_⟩
  have hs (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) 1) : Summable fun k : ℕ ↦ a k * w ^ k := by
    rw [mem_closedBall_zero_iff] at hw
    refine .of_norm ((summable_rkcFourier hθ_c3 hθ_per).norm.comp_injective Nat.cast_injective
      |>.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_)
    change ‖a k * w ^ k‖ ≤ ‖a k‖
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hw)
  have hsplit (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) 1) :
      rkcHol θ w = a 0 + ∑' k : ℕ, a (k + 1) * w ^ (k + 1) := by
    rw [rkcHol_apply]
    change ∑' k : ℕ, a k * w ^ k = a 0 + ∑' k : ℕ, a (k + 1) * w ^ (k + 1)
    rw [(hs w hw).tsum_eq_zero_add, pow_zero, mul_one]
  have heq_f' :
      (∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * a (k + 1) * z ^ k) = rkcHolDeriv θ z := by
    rw [rkcHolDeriv_apply]
    refine tsum_congr fun k ↦ ?_
    dsimp only [a]
    rw [Nat.cast_add, Nat.cast_one, Int.natCast_add, Nat.cast_one]
  rw [hsplit z' hz', hsplit z hz, add_sub_add_left_eq_sub, ← heq_f']
  exact happrox z hz z' hz' hdz

/-- Uniform Fréchet differentiability of `rkcAnti θ` on `closedBall 0 1`. -/
theorem uniform_hasFDeriv_rkcAnti_closedBall {θ : ℝ → ℝ} (hθ_c3 : ContDiff ℝ 3 θ)
    (hθ_per : ∀ φ : ℝ, θ (φ + 2 * Real.pi) = θ φ + 2 * Real.pi) :
    ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ z ∈ closedBall (0 : ℂ) 1, ∀ z' ∈ closedBall (0 : ℂ) 1,
      ‖z' - z‖ < δ →
        ‖rkcAnti θ z' - rkcAnti θ z - rkcAntiDeriv θ z * (z' - z)‖ ≤ ε * ‖z' - z‖ := by
  let a : ℕ → ℂ := fun k ↦ if k = 0 then 0 else star (rkcFourier θ (-(k : ℤ)))
  have ha : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * ‖a (k + 1)‖ := by
    refine (summable_succ_mul_rkcFourier_neg hθ_c3 hθ_per).congr fun k ↦ ?_
    simp only [a, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, norm_star, Nat.cast_add,
      Nat.cast_one]
  intro ε hε
  obtain ⟨δ, hδ, happrox⟩ := uniform_pow_series_approx ha hε
  refine ⟨δ, hδ, fun z hz z' hz' hdz ↦ ?_⟩
  have happrox' := happrox z hz z' hz' hdz
  have heq_a : ∀ k : ℕ, a (k + 1) = star (rkcFourier θ (-(k + 1 : ℤ))) := fun k ↦ by
    simp only [a, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_add,
      Nat.cast_one, neg_add]
  have heq1 : (∑' k : ℕ, a (k + 1) * z' ^ (k + 1)) = rkcAnti θ z' := by
    rw [rkcAnti_apply]; exact tsum_congr fun k ↦ by rw [heq_a k]
  have heq2 : (∑' k : ℕ, a (k + 1) * z ^ (k + 1)) = rkcAnti θ z := by
    rw [rkcAnti_apply]; exact tsum_congr fun k ↦ by rw [heq_a k]
  have heq3 : (∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * a (k + 1) * z ^ k) = rkcAntiDeriv θ z := by
    rw [rkcAntiDeriv_apply]; exact tsum_congr fun k ↦ by rw [heq_a k]
  rw [← heq1, ← heq2, ← heq3]
  exact happrox'

/-- Uniform Fréchet differentiability of `rkcExt θ` on `closedBall 0 1`. -/
theorem uniform_hasFDeriv_rkcExt_closedBall {θ : ℝ → ℝ} (hθ_c3 : ContDiff ℝ 3 θ)
    (hθ_per : ∀ φ : ℝ, θ (φ + 2 * Real.pi) = θ φ + 2 * Real.pi) :
    ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ z ∈ closedBall (0 : ℂ) 1, ∀ z' ∈ closedBall (0 : ℂ) 1,
      ‖z' - z‖ < δ →
        ‖rkcExt θ z' - rkcExt θ z -
            (rkcHolDeriv θ z * (z' - z) + star (rkcAntiDeriv θ z * (z' - z)))‖ ≤
          ε * ‖z' - z‖ := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, hh⟩ := uniform_hasFDeriv_rkcHol_closedBall hθ_c3 hθ_per (ε / 2) (by positivity)
  obtain ⟨δ₂, hδ₂, hg⟩ := uniform_hasFDeriv_rkcAnti_closedBall hθ_c3 hθ_per (ε / 2) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz z' hz' hdz ↦ ?_⟩
  have h1 := hh z hz z' hz' (lt_of_lt_of_le hdz (min_le_left _ _))
  have h2 := hg z hz z' hz' (lt_of_lt_of_le hdz (min_le_right _ _))
  have h2' : ‖star (rkcAnti θ z') - star (rkcAnti θ z) - star (rkcAntiDeriv θ z * (z' - z))‖ ≤
      (ε / 2) * ‖z' - z‖ := by
    calc ‖star (rkcAnti θ z') - star (rkcAnti θ z) - star (rkcAntiDeriv θ z * (z' - z))‖
        = ‖star (rkcAnti θ z' - rkcAnti θ z - rkcAntiDeriv θ z * (z' - z))‖ := by
            simp only [star_sub]
      _ = ‖rkcAnti θ z' - rkcAnti θ z - rkcAntiDeriv θ z * (z' - z)‖ := norm_star _
      _ ≤ (ε / 2) * ‖z' - z‖ := h2
  have heq :
      rkcExt θ z' - rkcExt θ z -
          (rkcHolDeriv θ z * (z' - z) + star (rkcAntiDeriv θ z * (z' - z))) =
        (rkcHol θ z' - rkcHol θ z - rkcHolDeriv θ z * (z' - z)) +
          (star (rkcAnti θ z') - star (rkcAnti θ z) - star (rkcAntiDeriv θ z * (z' - z))) := by
    rw [rkcExt_apply, rkcExt_apply]; ring
  rw [heq]
  exact (norm_add_le _ _).trans (by linarith)

/-- Continuity of `rkcHol θ`, `rkcAnti θ`, `rkcExt θ`, `rkcHolDeriv θ`, and `rkcAntiDeriv θ`
on `closedBall 0 1`. -/
theorem continuousOn_rkcExt_closedBall {θ : ℝ → ℝ} (hθ_c3 : ContDiff ℝ 3 θ)
    (hθ_per : ∀ φ : ℝ, θ (φ + 2 * Real.pi) = θ φ + 2 * Real.pi) :
    ContinuousOn (rkcHol θ) (closedBall 0 1) ∧
    ContinuousOn (rkcAnti θ) (closedBall 0 1) ∧
    ContinuousOn (rkcExt θ) (closedBall 0 1) ∧
    ContinuousOn (rkcHolDeriv θ) (closedBall 0 1) ∧
    ContinuousOn (rkcAntiDeriv θ) (closedBall 0 1) := by
  have hc_hol : ContinuousOn (rkcHol θ) (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_tsum (fun k ↦ continuous_const.mul (continuous_subtype_val.pow k))
      ((summable_rkcFourier hθ_c3 hθ_per).norm.comp_injective Nat.cast_injective) fun k z ↦ ?_
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp z.2))
  have hc_anti : ContinuousOn (rkcAnti θ) (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_tsum (fun k ↦ continuous_const.mul (continuous_subtype_val.pow (k + 1)))
      ((summable_succ_mul_rkcFourier_neg hθ_c3 hθ_per).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        fun k ↦ by
          have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
          have h1 : 1 * ‖star (rkcFourier θ (-(k + 1 : ℤ)))‖ ≤
              ((k + 1 : ℕ) : ℝ) * ‖star (rkcFourier θ (-(k + 1 : ℤ)))‖ :=
            mul_le_mul_of_nonneg_right hk1 (norm_nonneg _)
          rw [one_mul, norm_star] at h1
          exact h1) fun k z ↦ ?_
    rw [norm_mul, norm_star, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp z.2))
  have hc_ext : ContinuousOn (rkcExt θ) (closedBall 0 1) :=
    hc_hol.add (continuous_star.comp_continuousOn hc_anti)
  have hc_holD : ContinuousOn (rkcHolDeriv θ) (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hb_holD : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * ‖rkcFourier θ (k + 1 : ℤ)‖ :=
      (summable_nat_mul_rkcFourier hθ_c3 hθ_per).comp_injective Nat.succ_injective
      |>.congr fun k ↦ by
        rw [Function.comp_apply, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one,
          Int.natCast_add, Nat.cast_one]
    refine continuous_tsum
      (fun k ↦ continuous_const.mul (continuous_subtype_val.pow k)) hb_holD fun k z ↦ ?_
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
    exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp z.2))
  have hc_antiD : ContinuousOn (rkcAntiDeriv θ) (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hb_antiD : Summable fun k : ℕ ↦
        ((k + 1 : ℕ) : ℝ) * ‖star (rkcFourier θ (-(k + 1 : ℤ)))‖ :=
      (summable_succ_mul_rkcFourier_neg hθ_c3 hθ_per).congr fun k ↦ by rw [norm_star]
    refine continuous_tsum
      (fun k ↦ continuous_const.mul (continuous_subtype_val.pow k)) hb_antiD fun k z ↦ ?_
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
    exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp z.2))
  exact ⟨hc_hol, hc_anti, hc_ext, hc_holD, hc_antiD⟩

/-- Pointwise complex derivative and analyticity of `rkcHol θ` and `rkcAnti θ` on
`ball 0 1`. -/
theorem analyticOnNhd_rkcHol_anti_ball {θ : ℝ → ℝ} (hθ_c3 : ContDiff ℝ 3 θ)
    (hθ_per : ∀ φ : ℝ, θ (φ + 2 * Real.pi) = θ φ + 2 * Real.pi) :
    AnalyticOnNhd ℂ (rkcHol θ) (ball 0 1) ∧
    AnalyticOnNhd ℂ (rkcAnti θ) (ball 0 1) ∧
    (∀ z ∈ ball (0 : ℂ) 1, HasDerivAt (rkcHol θ) (rkcHolDeriv θ z) z) ∧
    (∀ z ∈ ball (0 : ℂ) 1, HasDerivAt (rkcAnti θ) (rkcAntiDeriv θ z) z) := by
  have hd_hol : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt (rkcHol θ) (rkcHolDeriv θ z) z := by
    intro z hz
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨δ, hδ, happrox⟩ := uniform_hasFDeriv_rkcHol_closedBall hθ_c3 hθ_per ε hε
    have hr₀ : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz)
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (lt_min hr₀ hδ)] with w hw
    rw [mem_ball_zero_iff] at hw
    have hz_cb : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    have hzw_cb : z + w ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff]
      have hlt : ‖z + w‖ < 1 := calc
        ‖z + w‖ ≤ ‖z‖ + ‖w‖ := norm_add_le _ _
        _ < ‖z‖ + (1 - ‖z‖) := by gcongr; exact lt_of_lt_of_le hw (min_le_left _ _)
        _ = 1 := by ring
      exact hlt.le
    have hw_lt : ‖(z + w) - z‖ < δ := by
      simpa only [add_sub_cancel_left] using lt_of_lt_of_le hw (min_le_right _ _)
    have h1 := happrox z hz_cb (z + w) hzw_cb hw_lt
    simpa only [add_sub_cancel_left, smul_eq_mul, mul_comm w] using h1
  have hd_anti : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt (rkcAnti θ) (rkcAntiDeriv θ z) z := by
    intro z hz
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨δ, hδ, happrox⟩ := uniform_hasFDeriv_rkcAnti_closedBall hθ_c3 hθ_per ε hε
    have hr₀ : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz)
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (lt_min hr₀ hδ)] with w hw
    rw [mem_ball_zero_iff] at hw
    have hz_cb : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    have hzw_cb : z + w ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff]
      have hlt : ‖z + w‖ < 1 := calc
        ‖z + w‖ ≤ ‖z‖ + ‖w‖ := norm_add_le _ _
        _ < ‖z‖ + (1 - ‖z‖) := by gcongr; exact lt_of_lt_of_le hw (min_le_left _ _)
        _ = 1 := by ring
      exact hlt.le
    have hw_lt : ‖(z + w) - z‖ < δ := by
      simpa only [add_sub_cancel_left] using lt_of_lt_of_le hw (min_le_right _ _)
    have h1 := happrox z hz_cb (z + w) hzw_cb hw_lt
    simpa only [add_sub_cancel_left, smul_eq_mul, mul_comm w] using h1
  have ha_hol : AnalyticOnNhd ℂ (rkcHol θ) (ball 0 1) :=
    DifferentiableOn.analyticOnNhd
      (fun z hz ↦ (hd_hol z hz).differentiableAt.differentiableWithinAt) isOpen_ball
  have ha_anti : AnalyticOnNhd ℂ (rkcAnti θ) (ball 0 1) :=
    DifferentiableOn.analyticOnNhd
      (fun z hz ↦ (hd_anti z hz).differentiableAt.differentiableWithinAt) isOpen_ball
  exact ⟨ha_hol, ha_anti, hd_hol, hd_anti⟩

end Papers.arxiv_2401_10434
