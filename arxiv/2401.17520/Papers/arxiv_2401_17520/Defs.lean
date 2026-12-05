/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Borichev, Karine Fouchet, Rachid
   Zarouf, "On the Fourier coefficients of powers of a finite Blaschke product",
   arXiv:2401.17520 (v1), https://arxiv.org/abs/2401.17520. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.AnalyticBesov.ZeroCapacity
public import PaperLib.Dynamics.Complex.BlaschkeProduct
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Arg
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.IntermediateValue

/-!
# Fourier Coefficients, Continuous Argument, and Critical Orders of Finite Blaschke Products

Defines the Fourier coefficients $\widehat{B^n}(k)$ and their $\ell^\infty$-norm
$\|\widehat{B^n}\|_{\ell^\infty}$ for powers of a finite Blaschke product
$B = \prod_{j} b_{\lambda_j}$, constructs the canonical real-analytic continuous argument
$\psi_B(\theta)$ satisfying $B(e^{\mathrm{i}\theta}) = e^{\mathrm{i}\psi_B(\theta)}$, and
develops the local vanishing order of $\psi_B''$ at every point together with its maximal order
$N \ge 3$ on $[0, 2\pi)$.

## Main declarations

* `Papers.arxiv_2401_17520.blaschkeFourierCoeff`,
  `Papers.arxiv_2401_17520.blaschkeFourierLinfty`: Fourier coefficients $\widehat{B^n}(k)$ and
  $\ell^\infty$-norm $\|\widehat{B^n}\|_{\ell^\infty}$, with unit upper bound and strict
  positivity `Papers.arxiv_2401_17520.blaschkeFourierLinfty_pos`.
* `Papers.arxiv_2401_17520.rotateZeros`: zero-tuple rotation
  $\lambda_j \mapsto e^{-\mathrm{i}\alpha}\lambda_j$ preserving `Metric.ball 0 1`, nonvanishing,
  Fourier coefficient moduli, $\ell^\infty$-norm, and maximal critical order.
* `Papers.arxiv_2401_17520.blaschkeArgDeriv`, `Papers.arxiv_2401_17520.blaschkeArg`: the Poisson
  sum $\psi_B'(\theta)$ and continuous argument $\psi_B(\theta)$ with
  `exp_I_blaschkeArg_eq`, `hasDerivAt_blaschkeArg`, `iteratedDeriv_eq_of_continuous_arg`, real
  analyticity, $2\pi$-periodicity of derivatives, and the oscillatory integral representation
  `blaschkeFourierCoeff_eq_exp_arg`.
* `Papers.arxiv_2401_17520.blaschkeOrderAt`, `Papers.arxiv_2401_17520.blaschkeMaxOrder`: finite
  vanishing orders of $\psi_B''$ and their maximal value $N \ge 3$, with finiteness and
  nonemptiness of the zero locus on $[0, 2\pi)$, the ordered zero sequence
  `exists_strictMono_zeros_blaschkeArg`, and the bridge `blaschkeMaxOrder_eq_sup_zeros`.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (definitions of $\widehat{B^n}(k)$ and $\|\widehat{B^n}\|_{\ell^\infty}$):
  `blaschkeFourierCoeff`, `blaschkeFourierLinfty`.
- Section 2 (continuous argument $\psi_B$, consecutive zeros $(\xi_\ell)_{\ell=1}^s$,
  multiplicities $N_\ell - 2$, maximal order $N$, rotation invariance):
  `blaschkeArg`, `blaschkeOrderAt`, `blaschkeMaxOrder`, `rotateZeros`,
  `exists_strictMono_zeros_blaschkeArg`, `blaschkeMaxOrder_eq_sup_zeros`,
  `exists_rotateZeros_deriv2_zero_ne_zero`.
- Section 4 (eq. (4.1) and oscillatory integral formula):
  `blaschkeArgDeriv`, `blaschkeArgDeriv_eq_poissonSum`, `exp_I_blaschkeArg_eq`,
  `blaschkeFourierCoeff_eq_exp_arg`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Real

namespace Papers.arxiv_2401_17520

/-! ### Section 1: Fourier Coefficients, $\ell^\infty$-Norm, and Rotation Invariance -/

/-- The $k$-th Fourier coefficient $\widehat{B^n}(k)$ of the $n$-th power of the finite Blaschke
product associated to $\sigma : \mathrm{Fin}\, m \to \mathbb{C}$. -/
def blaschkeFourierCoeff {m : ℕ} (σ : Fin m → ℂ) (n k : ℕ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (Complex.finiteBlaschkeProd σ (Complex.exp (Complex.I * (θ : ℂ)))) ^ n *
        Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))

/-- Definitional unfolding of `blaschkeFourierCoeff`. -/
theorem blaschkeFourierCoeff_def {m : ℕ} (σ : Fin m → ℂ) (n k : ℕ) :
    blaschkeFourierCoeff σ n k =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (Complex.finiteBlaschkeProd σ (Complex.exp (Complex.I * (θ : ℂ)))) ^ n *
            Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))) :=
  rfl

/-- The $\ell^\infty$-norm $\sup_{k \ge 0} \lvert \widehat{B^n}(k) \rvert$ of the sequence of
Fourier coefficients of $B_\sigma^n$. -/
def blaschkeFourierLinfty {m : ℕ} (σ : Fin m → ℂ) (n : ℕ) : ℝ :=
  ⨆ k : ℕ, ‖blaschkeFourierCoeff σ n k‖

/-- Definitional unfolding of `blaschkeFourierLinfty`. -/
theorem blaschkeFourierLinfty_def {m : ℕ} (σ : Fin m → ℂ) (n : ℕ) :
    blaschkeFourierLinfty σ n = ⨆ k : ℕ, ‖blaschkeFourierCoeff σ n k‖ :=
  rfl

private lemma exp_I_ofReal_mem_sphere (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) ∈ sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I θ

private lemma norm_exp_neg_I_mul_nat (k : ℕ) (θ : ℝ) :
    ‖Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))‖ = 1 := by
  have h : -(Complex.I * (k : ℂ) * (θ : ℂ)) = ((-(k * θ : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Every Fourier coefficient of $B_\sigma^n$ has modulus at most $1$ when all zeros lie in the
open unit disc. -/
theorem norm_blaschkeFourierCoeff_le_one {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) (n k : ℕ) :
    ‖blaschkeFourierCoeff σ n k‖ ≤ 1 := by
  rw [blaschkeFourierCoeff_def, norm_mul, norm_inv]
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hnorm_pi : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg hpi.le]
  have hint : ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
      (Complex.finiteBlaschkeProd σ (Complex.exp (Complex.I * (θ : ℂ)))) ^ n *
        Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))‖ ≤ 1 * |2 * Real.pi - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ ?_
    rw [norm_mul, norm_pow,
      Complex.norm_finiteBlaschkeProd_eq_one hσ (exp_I_ofReal_mem_sphere θ), one_pow, one_mul,
      norm_exp_neg_I_mul_nat]
  rw [hnorm_pi]
  rw [sub_zero, abs_of_pos hpi, one_mul] at hint
  calc (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..(2 * Real.pi), _‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi) := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hpi.le)
    _ = 1 := inv_mul_cancel₀ hpi.ne'

/-- The norms of the Fourier coefficients of $B_\sigma^n$ are bounded above when all zeros lie in
the open unit disc. -/
theorem bddAbove_norm_blaschkeFourierCoeff {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) (n : ℕ) :
    BddAbove (range fun k : ℕ ↦ ‖blaschkeFourierCoeff σ n k‖) :=
  ⟨1, by rintro _ ⟨k, rfl⟩; exact norm_blaschkeFourierCoeff_le_one hσ n k⟩

/-- The $\ell^\infty$-norm of the Fourier coefficients of $B_\sigma^n$ is at most $1$. -/
theorem blaschkeFourierLinfty_le_one {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) (n : ℕ) :
    blaschkeFourierLinfty σ n ≤ 1 :=
  ciSup_le (norm_blaschkeFourierCoeff_le_one hσ n)

/-- The $\ell^\infty$-norm of the Fourier coefficients of $B_\sigma^n$ is nonnegative. -/
theorem blaschkeFourierLinfty_nonneg {m : ℕ} (σ : Fin m → ℂ) (n : ℕ) :
    0 ≤ blaschkeFourierLinfty σ n :=
  Real.iSup_nonneg fun _ ↦ norm_nonneg _

/-- Each individual Fourier coefficient norm is bounded above by the $\ell^\infty$-norm. -/
theorem norm_blaschkeFourierCoeff_le_blaschkeFourierLinfty {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) (n k : ℕ) :
    ‖blaschkeFourierCoeff σ n k‖ ≤ blaschkeFourierLinfty σ n :=
  le_ciSup (bddAbove_norm_blaschkeFourierCoeff hσ n) k

private lemma exists_radius_one_lt_blaschke {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) :
    ∃ R : ℝ, 1 < R ∧ ∀ j, ∀ z ∈ closedBall (0 : ℂ) R, 1 - starRingEnd ℂ (σ j) * z ≠ 0 := by
  by_cases hm : m = 0
  · subst hm; exact ⟨2, by norm_num, fun j ↦ Fin.elim0 j⟩
  · have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hm)
    obtain ⟨j₀, _, hj₀⟩ := Finset.univ.exists_max_image (fun j : Fin m ↦ ‖σ j‖) Finset.univ_nonempty
    set M := ‖σ j₀‖
    have hM0 : 0 ≤ M := norm_nonneg _
    have hM1 : M < 1 := mem_ball_zero_iff.mp (hσ j₀)
    refine ⟨1 + (1 - M) / 2, by linarith, fun j z hz heq ↦ ?_⟩
    have h1 : ‖starRingEnd ℂ (σ j) * z‖ = 1 := by rw [(sub_eq_zero.mp heq).symm, norm_one]
    have h2 : ‖starRingEnd ℂ (σ j) * z‖ < 1 := by
      rw [norm_mul, RCLike.norm_conj]
      calc ‖σ j‖ * ‖z‖ ≤ M * (1 + (1 - M) / 2) :=
            mul_le_mul (hj₀ j (Finset.mem_univ j)) (mem_closedBall_zero_iff.mp hz)
              (norm_nonneg z) hM0
        _ < 1 := by nlinarith
    linarith

private lemma intervalIntegral_exp_I_int_mul (r : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ)) =
      if r = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hr
  · subst hr; simp
  · have hc : Complex.I * (r : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hr)
    have h := integral_exp_mul_complex (a := (0 : ℝ)) (b := 2 * Real.pi) hc
    have heq : (fun θ : ℝ ↦ Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ))) =
        fun θ : ℝ ↦ Complex.exp ((Complex.I * (r : ℂ)) * (θ : ℂ)) := rfl
    rw [heq, h]
    have hper : Complex.exp (Complex.I * (r : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * (r : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
        (r : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I r
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat] at hper
    simp [hper]

/-- The $\ell^\infty$-norm of the Fourier coefficients of $B_\sigma^n$ is strictly positive when
all zeros lie in the open unit disc. -/
theorem blaschkeFourierLinfty_pos {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) (n : ℕ) :
    0 < blaschkeFourierLinfty σ n := by
  by_contra hle
  have hzero : ∀ k : ℕ, blaschkeFourierCoeff σ n k = 0 := fun k ↦ by
    have hnorm : ‖blaschkeFourierCoeff σ n k‖ ≤ 0 :=
      (norm_blaschkeFourierCoeff_le_blaschkeFourierLinfty hσ n k).trans (not_lt.mp hle)
    exact norm_le_zero_iff.mp hnorm
  obtain ⟨R, hR1, hden⟩ := exists_radius_one_lt_blaschke hσ
  have hR0 : 0 < R := by linarith
  let g : ℂ → ℂ := fun z ↦ (Complex.finiteBlaschkeProd σ z) ^ n
  have hg_diff : DifferentiableOn ℂ g (closedBall (0 : ℂ) R) := by
    have hB : DifferentiableOn ℂ (Complex.finiteBlaschkeProd σ) (closedBall (0 : ℂ) R) := by
      intro z hz
      have h1 : ∀ j, AnalyticAt ℂ (Complex.blaschkeFactor (σ j)) z := fun j ↦
        Complex.analyticOnNhd_blaschkeFactor (σ j) z fun h ↦ hden j z hz (by rw [h, sub_self])
      have hprod : AnalyticAt ℂ (fun w ↦ ∏ j : Fin m, Complex.blaschkeFactor (σ j) w) z := by
        simpa using Finset.analyticAt_fun_prod Finset.univ (fun j _ ↦ h1 j)
      have heq : Complex.finiteBlaschkeProd σ =
          fun w ↦ ∏ j : Fin m, Complex.blaschkeFactor (σ j) w :=
        funext (Complex.finiteBlaschkeProd_apply σ)
      exact (heq ▸ hprod).differentiableAt.differentiableWithinAt
    exact hB.pow n
  let RN : NNReal := ⟨R, hR0.le⟩
  have hRN0 : (0 : NNReal) < RN := hR0
  have hps : HasFPowerSeriesOnBall g (cauchyPowerSeries g 0 RN) 0 RN :=
    hg_diff.hasFPowerSeriesOnBall hRN0
  let a : ℕ → ℂ := fun j ↦ cauchyPowerSeries g 0 RN j (fun _ ↦ 1)
  have ha_summable : Summable (fun j ↦ ‖a j‖) := by
    have h1 : ((1 : NNReal) : ENNReal) < (cauchyPowerSeries g 0 RN).radius := by
      calc ((1 : NNReal) : ENNReal) < (RN : ENNReal) := ENNReal.coe_lt_coe.mpr hR1
        _ ≤ (cauchyPowerSeries g 0 RN).radius := hps.r_le
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      ((cauchyPowerSeries g 0 RN).summable_norm_mul_pow h1)
    simp [a]
  have hg_sum : ∀ z : ℂ, ‖z‖ = 1 → HasSum (fun j ↦ a j * z ^ j) (g z) := fun z hz ↦ by
    have hmem : z ∈ Metric.eball (0 : ℂ) RN := by
      rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
      have h1 : ‖z‖₊ < RN := by exact_mod_cast (by simpa [hz] using hR1 : ‖z‖ < R)
      exact ENNReal.coe_lt_coe.mpr h1
    simpa [a, zero_add, smul_eq_mul, mul_comm] using hps.hasSum (by simpa using hmem)
  have ha_eq_zero : ∀ k : ℕ, a k = 0 := fun k ↦ by
    have hpi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    let μ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
    have hterm_int : ∀ j : ℕ, Integrable
        (fun θ : ℝ ↦ a j * Complex.exp (Complex.I * (θ : ℂ)) ^ j *
          Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))) μ := fun j ↦
      ((by fun_prop : Continuous _).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hterm_norm_sum : Summable (fun j : ℕ ↦ ∫ θ : ℝ,
        ‖a j * Complex.exp (Complex.I * (θ : ℂ)) ^ j *
          Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))‖ ∂μ) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
        (ha_summable.mul_right (2 * Real.pi))
      have hle : ∀ θ : ℝ,
          ‖a j * Complex.exp (Complex.I * (θ : ℂ)) ^ j *
            Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))‖ ≤ ‖a j‖ := fun θ ↦ by
        rw [norm_mul, norm_mul, norm_pow,
          mem_sphere_zero_iff_norm.mp (exp_I_ofReal_mem_sphere θ), one_pow, mul_one,
          norm_exp_neg_I_mul_nat, mul_one]
      calc ∫ θ : ℝ, _ ∂μ
          ≤ ∫ _ : ℝ, ‖a j‖ ∂μ := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (ae_of_all _ hle)
        _ = ‖a j‖ * (2 * Real.pi) := by
            simp [μ, measureReal_restrict_apply, mul_comm, Real.pi_pos.le]
    have htsum_eq : ∀ θ : ℝ,
        g (Complex.exp (Complex.I * (θ : ℂ))) *
            Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))) =
          ∑' j : ℕ, a j * Complex.exp (Complex.I * (θ : ℂ)) ^ j *
            Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))) := fun θ ↦
      ((hg_sum _ (mem_sphere_zero_iff_norm.mp (exp_I_ofReal_mem_sphere θ))).mul_right
        (Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))))).tsum_eq.symm
    have hint_eq : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        g (Complex.exp (Complex.I * (θ : ℂ))) *
          Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))) =
        ∑' j : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi),
          a j * Complex.exp (Complex.I * (θ : ℂ)) ^ j *
            Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))) := by
      simp_rw [intervalIntegral.integral_of_le hpi_nn, htsum_eq]
      exact (integral_tsum_of_summable_integral_norm hterm_int hterm_norm_sum).symm
    have hcoeff : ∀ j : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        a j * Complex.exp (Complex.I * (θ : ℂ)) ^ j *
          Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))) =
        if j = k then a k * (2 * Real.pi : ℂ) else 0 := fun j ↦ by
      have hrewrite : (fun θ : ℝ ↦ a j * Complex.exp (Complex.I * (θ : ℂ)) ^ j *
          Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))) =
          fun θ : ℝ ↦ a j * Complex.exp (Complex.I * ((j : ℤ) - (k : ℤ) : ℂ) * (θ : ℂ)) := by
        ext θ; rw [mul_assoc, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 2; push_cast; ring
      rw [hrewrite, intervalIntegral.integral_const_mul,
        show ((j : ℤ) - (k : ℤ) : ℂ) = (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) by push_cast; rfl,
        intervalIntegral_exp_I_int_mul ((j : ℤ) - (k : ℤ))]
      by_cases hjk : j = k
      · subst hjk; simp
      · have hne : (j : ℤ) - (k : ℤ) ≠ 0 := by omega
        simp [hjk, hne]
    have hsum_val : (∑' j : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        a j * Complex.exp (Complex.I * (θ : ℂ)) ^ j *
          Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))) = a k * (2 * Real.pi : ℂ) := by
      simp_rw [hcoeff]
      rw [tsum_eq_single k (fun j hj ↦ by simp [hj])]
      simp
    have h0 := hzero k
    rw [blaschkeFourierCoeff_def] at h0
    change (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      g (Complex.exp (Complex.I * (θ : ℂ))) *
        Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))) = 0 at h0
    rw [hint_eq, hsum_val] at h0
    have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    rw [mul_comm (a k), ← mul_assoc, inv_mul_cancel₀ hpi, one_mul] at h0
    exact h0
  have hg1 : g 1 = 0 := by
    have hs := hg_sum 1 norm_one
    have h0 : (fun j : ℕ ↦ a j * (1 : ℂ) ^ j) = fun _ ↦ 0 := funext fun j ↦ by simp [ha_eq_zero j]
    rw [h0] at hs
    exact hs.unique hasSum_zero
  have hnorm1 : ‖g 1‖ = 1 := by
    dsimp only [g]
    rw [norm_pow, Complex.norm_finiteBlaschkeProd_eq_one hσ (by simp), one_pow]
  rw [hg1, norm_zero] at hnorm1
  norm_num at hnorm1

/-- Rotate a zero tuple $\sigma : \mathrm{Fin}\, m \to \mathbb{C}$ by the angle $-\alpha$:
$\lambda_j \mapsto e^{-\mathrm{i}\alpha} \lambda_j$. -/
def rotateZeros (α : ℝ) {m : ℕ} (σ : Fin m → ℂ) : Fin m → ℂ :=
  fun j ↦ Complex.exp (-(Complex.I * (α : ℂ))) * σ j

/-- Definitional unfolding of `rotateZeros`. -/
theorem rotateZeros_def (α : ℝ) {m : ℕ} (σ : Fin m → ℂ) (j : Fin m) :
    rotateZeros α σ j = Complex.exp (-(Complex.I * (α : ℂ))) * σ j :=
  rfl

/-- Rotating zeros preserves membership in the open unit disc `Metric.ball (0 : ℂ) 1`. -/
theorem rotateZeros_mem_ball (α : ℝ) {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) (j : Fin m) :
    rotateZeros α σ j ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, rotateZeros_def, norm_mul,
    show -(Complex.I * (α : ℂ)) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]
  exact mem_ball_zero_iff.mp (hσ j)

/-- Rotating zeros preserves nonvanishing of each zero. -/
theorem rotateZeros_ne_zero (α : ℝ) {m : ℕ} {σ : Fin m → ℂ}
    (hne : ∀ j, σ j ≠ 0) (j : Fin m) :
    rotateZeros α σ j ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (hne j)

private lemma finiteBlaschkeProd_rotateZeros (α : ℝ) {m : ℕ} (σ : Fin m → ℂ) (θ : ℝ) :
    Complex.finiteBlaschkeProd (rotateZeros α σ) (Complex.exp (Complex.I * (θ : ℂ))) =
      Complex.exp (-(Complex.I * (m : ℂ) * (α : ℂ))) *
        Complex.finiteBlaschkeProd σ (Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ))) := by
  simp only [Complex.finiteBlaschkeProd_apply]
  have hfac : ∀ j : Fin m,
      Complex.blaschkeFactor (rotateZeros α σ j) (Complex.exp (Complex.I * (θ : ℂ))) =
        Complex.exp (-(Complex.I * (α : ℂ))) *
          Complex.blaschkeFactor (σ j) (Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ))) := fun j ↦ by
    rw [Complex.blaschkeFactor_def, Complex.blaschkeFactor_def, rotateZeros_def]
    have hconj : starRingEnd ℂ (Complex.exp (-(Complex.I * (α : ℂ)))) =
        Complex.exp (Complex.I * (α : ℂ)) := by
      rw [← Complex.exp_conj, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring_nf
    have hmul_exp : Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) =
        Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hmul_neg : Complex.exp (-(Complex.I * (α : ℂ))) *
        Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ)) = Complex.exp (Complex.I * (θ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [map_mul, hconj, mul_right_comm, hmul_exp, mul_div_assoc', mul_sub, hmul_neg,
      mul_comm (Complex.exp (Complex.I * ↑(θ + α))) (starRingEnd ℂ (σ j))]
  simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Complex.exp_nat_mul]
  congr 2; ring

/-- Rotating the zero tuple preserves the modulus of every Fourier coefficient of $B_\sigma^n$. -/
theorem norm_blaschkeFourierCoeff_rotateZeros (α : ℝ) {m : ℕ} (σ : Fin m → ℂ) (n k : ℕ) :
    ‖blaschkeFourierCoeff (rotateZeros α σ) n k‖ = ‖blaschkeFourierCoeff σ n k‖ := by
  let u : ℂ := Complex.exp (-(Complex.I * (m : ℂ) * (α : ℂ))) ^ n *
    Complex.exp (Complex.I * (k : ℂ) * (α : ℂ))
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_mul, norm_pow,
      show -(Complex.I * (m : ℂ) * (α : ℂ)) = ((-(m * α : ℝ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      show Complex.I * (k : ℂ) * (α : ℂ) = (((k * α : ℝ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, one_pow, one_mul]
  let f : ℝ → ℂ := fun t ↦
    (Complex.finiteBlaschkeProd σ (Complex.exp (Complex.I * (t : ℂ)))) ^ n *
      Complex.exp (-(Complex.I * (k : ℂ) * (t : ℂ)))
  have hf_per : Function.Periodic f (2 * Real.pi) := fun t ↦ by
    dsimp only [f]
    have h1 : Complex.exp (Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (t : ℂ)) := by
      rw [show Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ) =
        Complex.I * (t : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring]
      exact Complex.exp_periodic _
    have h2 : Complex.exp (-(Complex.I * (k : ℂ) * ((t + 2 * Real.pi : ℝ) : ℂ))) =
        Complex.exp (-(Complex.I * (k : ℂ) * (t : ℂ))) := by
      rw [show -(Complex.I * (k : ℂ) * ((t + 2 * Real.pi : ℝ) : ℂ)) =
        -(Complex.I * (k : ℂ) * (t : ℂ)) + (((-(k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) by
          push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I (-(k : ℤ)), mul_one]
    rw [h1, h2]
  have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi), f (θ + α) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ := by
    rw [intervalIntegral.integral_comp_add_right f α, zero_add, add_comm (2 * Real.pi) α]
    simpa using hf_per.intervalIntegral_add_eq α 0
  have hcoeff : blaschkeFourierCoeff (rotateZeros α σ) n k = u * blaschkeFourierCoeff σ n k := by
    rw [blaschkeFourierCoeff_def, blaschkeFourierCoeff_def]
    have hfn : (fun θ : ℝ ↦
        (Complex.finiteBlaschkeProd (rotateZeros α σ) (Complex.exp (Complex.I * (θ : ℂ)))) ^ n *
          Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))) = fun θ : ℝ ↦ u * f (θ + α) := by
      ext θ; rw [finiteBlaschkeProd_rotateZeros, mul_pow]; dsimp only [u, f]
      have hexp : Complex.exp (Complex.I * (k : ℂ) * (α : ℂ)) *
          Complex.exp (-(Complex.I * (k : ℂ) * ((θ + α : ℝ) : ℂ))) =
          Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [← hexp]; ring
    rw [hfn, intervalIntegral.integral_const_mul, hshift]; ring
  rw [hcoeff, norm_mul, hu, one_mul]

/-- Rotating the zero tuple leaves the $\ell^\infty$-norm of the Fourier coefficients invariant. -/
theorem blaschkeFourierLinfty_rotateZeros (α : ℝ) {m : ℕ} (σ : Fin m → ℂ) (n : ℕ) :
    blaschkeFourierLinfty (rotateZeros α σ) n = blaschkeFourierLinfty σ n := by
  simp only [blaschkeFourierLinfty_def, norm_blaschkeFourierCoeff_rotateZeros]

/-! ### Section 2: Continuous Argument $\psi_B(\theta)$ and Its Derivative $\psi_B'(\theta)$ -/

/-- The derivative $\psi_B'(\theta)$ of the continuous argument of the finite Blaschke product
associated to $\sigma : \mathrm{Fin}\, m \to \mathbb{C}$. -/
def blaschkeArgDeriv {m : ℕ} (σ : Fin m → ℂ) (θ : ℝ) : ℝ :=
  ∑ j : Fin m,
    ((1 + starRingEnd ℂ (σ j) * Complex.exp (Complex.I * (θ : ℂ))) /
      (1 - starRingEnd ℂ (σ j) * Complex.exp (Complex.I * (θ : ℂ)))).re

/-- Definitional unfolding of `blaschkeArgDeriv`. -/
theorem blaschkeArgDeriv_def {m : ℕ} (σ : Fin m → ℂ) (θ : ℝ) :
    blaschkeArgDeriv σ θ =
      ∑ j : Fin m,
        ((1 + starRingEnd ℂ (σ j) * Complex.exp (Complex.I * (θ : ℂ))) /
          (1 - starRingEnd ℂ (σ j) * Complex.exp (Complex.I * (θ : ℂ)))).re :=
  rfl

/-- The canonical continuous argument $\psi_B(\theta)$ of $B_\sigma(e^{\mathrm{i}\theta})$,
normalized at $\theta = 0$ by `Complex.arg (Complex.finiteBlaschkeProd σ 1)`. -/
def blaschkeArg {m : ℕ} (σ : Fin m → ℂ) (θ : ℝ) : ℝ :=
  Complex.arg (Complex.finiteBlaschkeProd σ 1) + ∫ t in (0 : ℝ)..θ, blaschkeArgDeriv σ t

/-- Definitional unfolding of `blaschkeArg`. -/
theorem blaschkeArg_def {m : ℕ} (σ : Fin m → ℂ) (θ : ℝ) :
    blaschkeArg σ θ =
      Complex.arg (Complex.finiteBlaschkeProd σ 1) + ∫ t in (0 : ℝ)..θ, blaschkeArgDeriv σ t :=
  rfl

private lemma re_one_add_div_one_sub (w : ℂ) :
    ((1 + w) / (1 - w)).re = (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
  rw [Complex.div_re, Complex.normSq_eq_norm_sq]
  simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
    zero_add, Complex.sub_im, zero_sub, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- Poisson-kernel representation of $\psi_B'(\theta)$. -/
theorem blaschkeArgDeriv_eq_poissonSum {m : ℕ} (σ : Fin m → ℂ) (θ : ℝ) :
    blaschkeArgDeriv σ θ =
      ∑ j : Fin m,
        (1 - ‖σ j‖ ^ 2) / ‖1 - starRingEnd ℂ (σ j) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 := by
  rw [blaschkeArgDeriv_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [re_one_add_div_one_sub, norm_mul, RCLike.norm_conj,
    mem_sphere_zero_iff_norm.mp (exp_I_ofReal_mem_sphere θ), mul_one]

private lemma norm_sq_one_sub_conj_exp (a : ℂ) (θ : ℝ) :
    ‖1 - starRingEnd ℂ a * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 =
      1 + ‖a‖ ^ 2 - 2 * (a.re * Real.cos θ + a.im * Real.sin θ) := by
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
  have hexp : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]; norm_cast
  rw [hexp]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.conj_re, Complex.add_re,
    Complex.ofReal_re, Complex.I_re, mul_zero, sub_zero, Complex.conj_im, Complex.add_im,
    Complex.ofReal_im, Complex.I_im, mul_one, zero_add, Complex.sub_im, Complex.one_im,
    Complex.mul_im]
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- For a nonempty tuple of zeros in the open unit disc, $\psi_B'(\theta) > 0$ for all $\theta$. -/
theorem blaschkeArgDeriv_pos {m : ℕ} {σ : Fin m → ℂ} (hm : 0 < m)
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) (θ : ℝ) :
    0 < blaschkeArgDeriv σ θ := by
  rw [blaschkeArgDeriv_eq_poissonSum]
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  refine Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty
  have hlt : ‖σ j‖ < 1 := mem_ball_zero_iff.mp (hσ j)
  exact div_pos (by nlinarith [norm_nonneg (σ j)]) (sq_pos_of_pos (norm_pos_iff.mpr
    (TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_sphere_zero_iff_norm.mp (exp_I_ofReal_mem_sphere θ)).le hlt)))

/-- The derivative $\psi_B'$ is real-analytic everywhere on $\mathbb{R}$. -/
theorem analyticOnNhd_blaschkeArgDeriv {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) :
    AnalyticOnNhd ℝ (blaschkeArgDeriv σ) univ := by
  intro θ _
  have heq : blaschkeArgDeriv σ = fun t : ℝ ↦
      ∑ j : Fin m, (1 - ‖σ j‖ ^ 2) /
        (1 + ‖σ j‖ ^ 2 - 2 * ((σ j).re * Real.cos t + (σ j).im * Real.sin t)) := by
    ext t; rw [blaschkeArgDeriv_eq_poissonSum]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [norm_sq_one_sub_conj_exp]
  rw [heq]
  refine Finset.analyticAt_fun_sum Finset.univ fun j _ ↦ ?_
  have hden : 1 + ‖σ j‖ ^ 2 - 2 * ((σ j).re * Real.cos θ + (σ j).im * Real.sin θ) ≠ 0 := by
    rw [← norm_sq_one_sub_conj_exp]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr
      (TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
        (mem_sphere_zero_iff_norm.mp (exp_I_ofReal_mem_sphere θ)).le
        (mem_ball_zero_iff.mp (hσ j))))
  refine analyticAt_const.div ?_ hden
  exact analyticAt_const.sub (analyticAt_const.mul
    ((analyticAt_const.mul (Real.analyticAt_cos (x := θ))).add
      (analyticAt_const.mul (Real.analyticAt_sin (x := θ)))))

/-- The function $\psi_B'(\theta)$ is $2\pi$-periodic. -/
theorem blaschkeArgDeriv_periodic {m : ℕ} (σ : Fin m → ℂ) :
    Function.Periodic (blaschkeArgDeriv σ) (2 * Real.pi) := fun θ ↦ by
  simp only [blaschkeArgDeriv_def]
  have h : Complex.exp (Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [show Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) =
      Complex.I * (θ : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring]
    exact Complex.exp_periodic _
  simp_rw [h]

/-- Rotating zeros by $-\alpha$ translates $\psi_B'(\theta)$ to $\psi_B'(\theta + \alpha)$. -/
theorem blaschkeArgDeriv_rotateZeros (α : ℝ) {m : ℕ} (σ : Fin m → ℂ) (θ : ℝ) :
    blaschkeArgDeriv (rotateZeros α σ) θ = blaschkeArgDeriv σ (θ + α) := by
  simp only [blaschkeArgDeriv_def, rotateZeros_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h : starRingEnd ℂ (Complex.exp (-(Complex.I * (α : ℂ))) * σ j) *
      Complex.exp (Complex.I * (θ : ℂ)) =
      starRingEnd ℂ (σ j) * Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ)) := by
    have hconj : starRingEnd ℂ (Complex.exp (-(Complex.I * (α : ℂ)))) =
        Complex.exp (Complex.I * (α : ℂ)) := by
      rw [← Complex.exp_conj, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
      congr 1; ring
    have hexp : Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) =
        Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [map_mul, hconj, mul_right_comm, hexp, mul_comm]
  rw [h]

/-- Fundamental theorem of calculus for $\psi_B$: $\psi_B'(\theta)$ is the derivative of
$\psi_B(\theta)$. -/
theorem hasDerivAt_blaschkeArg {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) (θ : ℝ) :
    HasDerivAt (blaschkeArg σ) (blaschkeArgDeriv σ θ) θ := by
  have hcont : Continuous (blaschkeArgDeriv σ) :=
    continuousOn_univ.mp (analyticOnNhd_blaschkeArgDeriv hσ).continuousOn
  exact (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 θ)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 θ)) hcont.continuousAt).const_add
    (Complex.arg (Complex.finiteBlaschkeProd σ 1))

/-- The derivative of `blaschkeArg σ` equals `blaschkeArgDeriv σ`. -/
theorem deriv_blaschkeArg {m : ℕ} {σ : Fin m → ℂ} (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) :
    deriv (blaschkeArg σ) = blaschkeArgDeriv σ :=
  funext fun θ ↦ (hasDerivAt_blaschkeArg hσ θ).deriv

/-- For $r \ge 0$, `iteratedDeriv (r + 1) (blaschkeArg σ)` equals
`iteratedDeriv r (blaschkeArgDeriv σ)`. -/
theorem iteratedDeriv_succ_blaschkeArg {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) (r : ℕ) :
    iteratedDeriv (r + 1) (blaschkeArg σ) = iteratedDeriv r (blaschkeArgDeriv σ) := by
  rw [iteratedDeriv_succ', deriv_blaschkeArg hσ]

private lemma hasDerivAt_blaschkeFactor_exp_I {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.blaschkeFactor a (Complex.exp (Complex.I * (t : ℂ))))
      (Complex.I * (((1 + starRingEnd ℂ a * Complex.exp (Complex.I * (θ : ℂ))) /
        (1 - starRingEnd ℂ a * Complex.exp (Complex.I * (θ : ℂ)))).re : ℂ) *
        Complex.blaschkeFactor a (Complex.exp (Complex.I * (θ : ℂ)))) θ := by
  set z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp (exp_I_ofReal_mem_sphere θ)
  have hden : 1 - starRingEnd ℂ a * z ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz1.le ha1
  have hz_deriv : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))) (Complex.I * z) θ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I θ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul Complex.I
    simpa [z, mul_comm] using h1.cexp
  have hbf_deriv : HasDerivAt (Complex.blaschkeFactor a)
      ((1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * z) ^ 2) z := by
    have heq : Complex.blaschkeFactor a = fun w ↦ (w - a) / (1 - starRingEnd ℂ a * w) :=
      funext (Complex.blaschkeFactor_def a)
    rw [heq]
    refine (((hasDerivAt_id z).sub_const a).div
      (by simpa using ((hasDerivAt_id z).const_mul (starRingEnd ℂ a)).const_sub 1)
      hden).congr_deriv ?_
    dsimp only [id]; ring
  have hfull : HasDerivAt (Complex.blaschkeFactor a ∘ fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)))
      ((1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * z) ^ 2 * (Complex.I * z)) θ :=
    HasDerivAt.comp θ hbf_deriv hz_deriv
  refine hfull.congr_deriv ?_
  rw [re_one_add_div_one_sub, norm_mul, RCLike.norm_conj, hz1, mul_one, Complex.blaschkeFactor_def]
  have hconj_z : starRingEnd ℂ z * z = 1 := by rw [Complex.conj_mul', hz1]; norm_num
  have hnorm_a : ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) = 1 - starRingEnd ℂ a * a := by
    push_cast; rw [Complex.conj_mul']
  have hnorm_den : ((‖1 - starRingEnd ℂ a * z‖ ^ 2 : ℝ) : ℂ) =
      (1 - a * starRingEnd ℂ z) * (1 - starRingEnd ℂ a * z) := by
    rw [Complex.ofReal_pow, ← Complex.conj_mul', map_sub, map_one, map_mul,
      starRingEnd_self_apply]
  have hden_ne_c : ((‖1 - starRingEnd ℂ a * z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hden)
  have hnum_rel : z - a = z * (1 - a * starRingEnd ℂ z) := by
    calc z - a = z - a * (starRingEnd ℂ z * z) := by rw [hconj_z, mul_one]
      _ = z * (1 - a * starRingEnd ℂ z) := by ring
  push_cast
  rw [show 1 - (‖a‖ : ℂ) ^ 2 = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl, hnorm_a,
    show (‖1 - starRingEnd ℂ a * z‖ : ℂ) ^ 2 = ((‖1 - starRingEnd ℂ a * z‖ ^ 2 : ℝ) : ℂ) by
      push_cast; rfl, hnorm_den]
  have h1 : (1 - a * starRingEnd ℂ z) ≠ 0 := fun h0 ↦
    hden_ne_c (by rw [hnorm_den, h0, zero_mul])
  rw [hnum_rel]; field_simp [hden, h1]

private lemma hasDerivAt_finiteBlaschkeProd_exp_I {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.finiteBlaschkeProd σ (Complex.exp (Complex.I * (t : ℂ))))
      (Complex.I * (blaschkeArgDeriv σ θ : ℂ) *
        Complex.finiteBlaschkeProd σ (Complex.exp (Complex.I * (θ : ℂ)))) θ := by
  have heq : (fun t : ℝ ↦ Complex.finiteBlaschkeProd σ (Complex.exp (Complex.I * (t : ℂ)))) =
      ∏ j : Fin m, fun t : ℝ ↦
        Complex.blaschkeFactor (σ j) (Complex.exp (Complex.I * (t : ℂ))) := by
    ext t; simp [Complex.finiteBlaschkeProd_apply]
  rw [heq]
  have hprod := HasDerivAt.finsetProd (u := (Finset.univ : Finset (Fin m)))
    (fun j _ ↦ hasDerivAt_blaschkeFactor_exp_I (hσ j) θ)
  refine hprod.congr_deriv ?_
  rw [blaschkeArgDeriv_def, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul,
    Complex.finiteBlaschkeProd_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_mul, mul_comm (∏ x ∈ Finset.univ.erase j, _),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  ring

/-- The continuous argument $\psi_B(\theta)$ satisfies
$e^{\mathrm{i}\psi_B(\theta)} = B_\sigma(e^{\mathrm{i}\theta})$ for all $\theta \in \mathbb{R}$. -/
theorem exp_I_blaschkeArg_eq {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) (θ : ℝ) :
    Complex.exp (Complex.I * (blaschkeArg σ θ : ℂ)) =
      Complex.finiteBlaschkeProd σ (Complex.exp (Complex.I * (θ : ℂ))) := by
  let F : ℝ → ℂ := fun t ↦
    Complex.finiteBlaschkeProd σ (Complex.exp (Complex.I * (t : ℂ))) *
      Complex.exp (-(Complex.I * (blaschkeArg σ t : ℂ)))
  have hF_deriv : ∀ t : ℝ, HasDerivAt F 0 t := fun t ↦ by
    have h1 := hasDerivAt_finiteBlaschkeProd_exp_I hσ t
    have h2 : HasDerivAt (fun s : ℝ ↦ Complex.exp (-(Complex.I * (blaschkeArg σ s : ℂ))))
        (-(Complex.I * (blaschkeArgDeriv σ t : ℂ)) *
          Complex.exp (-(Complex.I * (blaschkeArg σ t : ℂ)))) t := by
      have ha : HasDerivAt (fun s : ℝ ↦ -(Complex.I * (blaschkeArg σ s : ℂ)))
          (-(Complex.I * (blaschkeArgDeriv σ t : ℂ))) t :=
        (((hasDerivAt_blaschkeArg hσ t).ofReal_comp).const_mul Complex.I).neg
      simpa [mul_comm] using ha.cexp
    refine (h1.mul h2).congr_deriv ?_; ring
  have hF_const : F θ = F 0 := is_const_of_deriv_eq_zero
    (fun t ↦ (hF_deriv t).differentiableAt) (fun t ↦ (hF_deriv t).deriv) θ 0
  have hF0 : F 0 = 1 := by
    dsimp only [F]
    rw [blaschkeArg_def, intervalIntegral.integral_same, add_zero]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have hnorm1 : ‖Complex.finiteBlaschkeProd σ 1‖ = 1 :=
      Complex.norm_finiteBlaschkeProd_eq_one hσ (by simp)
    have hpolar := Complex.norm_mul_exp_arg_mul_I (Complex.finiteBlaschkeProd σ 1)
    rw [hnorm1, Complex.ofReal_one, one_mul, mul_comm] at hpolar
    calc Complex.finiteBlaschkeProd σ 1 *
            Complex.exp (-(Complex.I * ↑(Complex.finiteBlaschkeProd σ 1).arg))
        = Complex.exp (Complex.I * ↑(Complex.finiteBlaschkeProd σ 1).arg) *
            Complex.exp (-(Complex.I * ↑(Complex.finiteBlaschkeProd σ 1).arg)) := by
          rw [hpolar]
      _ = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hF1 : F θ = 1 := hF_const.trans hF0
  dsimp only [F] at hF1
  calc Complex.exp (Complex.I * (blaschkeArg σ θ : ℂ))
      = 1 * Complex.exp (Complex.I * (blaschkeArg σ θ : ℂ)) := (one_mul _).symm
    _ = Complex.finiteBlaschkeProd σ (Complex.exp (Complex.I * (θ : ℂ))) *
          Complex.exp (-(Complex.I * (blaschkeArg σ θ : ℂ))) *
          Complex.exp (Complex.I * (blaschkeArg σ θ : ℂ)) := by rw [hF1]
    _ = Complex.finiteBlaschkeProd σ (Complex.exp (Complex.I * (θ : ℂ))) := by
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-- Any two continuous arguments of $B_\sigma(e^{\mathrm{i}\theta})$ differ by an integer multiple
of $2\pi$, so all their derivatives of order $r \ge 1$ coincide. -/
theorem iteratedDeriv_eq_of_continuous_arg {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ)
    (hψ_exp : ∀ θ : ℝ, Complex.finiteBlaschkeProd σ (Complex.exp (Complex.I * (θ : ℂ))) =
      Complex.exp (Complex.I * (ψ θ : ℂ)))
    {r : ℕ} (hr : 1 ≤ r) :
    iteratedDeriv r ψ = iteratedDeriv r (blaschkeArg σ) := by
  have harg_cont : Continuous (blaschkeArg σ) :=
    continuous_iff_continuousAt.mpr fun θ ↦ (hasDerivAt_blaschkeArg hσ θ).continuousAt
  let g : ℝ → ℝ := fun θ ↦ (ψ θ - blaschkeArg σ θ) / (2 * Real.pi)
  have hg_cont : Continuous g := (hψ_cont.sub harg_cont).div_const _
  have hg_int : ∀ θ : ℝ, ∃ k : ℤ, g θ = k := fun θ ↦ by
    have hexp : Complex.exp (((ψ θ - blaschkeArg σ θ : ℝ) : ℂ) * Complex.I) = 1 := by
      have h1 : Complex.exp (Complex.I * (ψ θ : ℂ)) =
          Complex.exp (Complex.I * (blaschkeArg σ θ : ℂ)) := by
        rw [← hψ_exp θ, exp_I_blaschkeArg_eq hσ θ]
      rw [show ((ψ θ - blaschkeArg σ θ : ℝ) : ℂ) * Complex.I =
        Complex.I * (ψ θ : ℂ) - Complex.I * (blaschkeArg σ θ : ℂ) by push_cast; ring,
        Complex.exp_sub, h1, div_self (Complex.exp_ne_zero _)]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
    refine ⟨k, ?_⟩
    have hmul : ((ψ θ - blaschkeArg σ θ : ℝ) : ℂ) * Complex.I =
        ((k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      calc ((ψ θ - blaschkeArg σ θ : ℝ) : ℂ) * Complex.I
          = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
        _ = ((k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have heq : ψ θ - blaschkeArg σ θ = (k : ℝ) * (2 * Real.pi) :=
      Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hmul)
    dsimp only [g]; rw [heq, mul_div_cancel_right₀ _ (by positivity)]
  have hg_const : ∀ θ : ℝ, g θ = g 0 := fun θ ↦ by
    by_contra hne
    obtain ⟨k₀, hk₀⟩ := hg_int 0; obtain ⟨k₁, hk₁⟩ := hg_int θ
    have hk_ne : k₀ ≠ k₁ := fun h ↦ hne (by rw [hk₁, hk₀, h])
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt
    · have hmid : ((k₀ : ℝ) + 1 / 2) ∈ Set.Icc (g 0) (g θ) := by
        rw [hk₀, hk₁]; have : (k₀ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hlt
        constructor <;> linarith
      obtain ⟨c, _, hc⟩ := intermediate_value_uIcc (a := (0 : ℝ)) (b := θ) hg_cont.continuousOn
        (Set.Icc_subset_uIcc hmid)
      obtain ⟨k, hk⟩ := hg_int c; rw [hk] at hc
      have h2 : (2 * k : ℤ) = 2 * k₀ + 1 := by
        exact_mod_cast (by linarith : 2 * (k : ℝ) = 2 * k₀ + 1)
      omega
    · have hmid : ((k₁ : ℝ) + 1 / 2) ∈ Set.Icc (g θ) (g 0) := by
        rw [hk₀, hk₁]; have : (k₁ : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast hgt
        constructor <;> linarith
      obtain ⟨c, _, hc⟩ := intermediate_value_uIcc (a := (0 : ℝ)) (b := θ) hg_cont.continuousOn
        (Set.Icc_subset_uIcc' hmid)
      obtain ⟨k, hk⟩ := hg_int c; rw [hk] at hc
      have h2 : (2 * k : ℤ) = 2 * k₁ + 1 := by
        exact_mod_cast (by linarith : 2 * (k : ℝ) = 2 * k₁ + 1)
      omega
  have hshift : ψ = fun θ ↦ blaschkeArg σ θ + (g 0 * (2 * Real.pi)) := funext fun θ ↦ by
    have h := hg_const θ; dsimp only [g] at h
    have hsub : ψ θ - blaschkeArg σ θ = g 0 * (2 * Real.pi) := (div_eq_iff (by positivity)).mp h
    linarith
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [iteratedDeriv_succ', iteratedDeriv_succ', hshift]
  have hd : deriv (fun θ ↦ blaschkeArg σ θ + g 0 * (2 * Real.pi)) = deriv (blaschkeArg σ) :=
    funext fun θ ↦ deriv_add_const _
  rw [hd]

/-- The continuous argument $\psi_B$ is real-analytic everywhere on $\mathbb{R}$. -/
theorem analyticOnNhd_blaschkeArg {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) :
    AnalyticOnNhd ℝ (blaschkeArg σ) univ := by
  intro θ₀ _
  let c : ℂ := (Complex.finiteBlaschkeProd σ (Complex.exp (Complex.I * (θ₀ : ℂ))))⁻¹
  let u : ℂ → ℂ := fun z ↦ Complex.finiteBlaschkeProd σ (Complex.exp (Complex.I * z)) * c
  have hu_an : AnalyticAt ℂ u (θ₀ : ℂ) := by
    have hexp_an : AnalyticAt ℂ (fun z : ℂ ↦ Complex.exp (Complex.I * z)) (θ₀ : ℂ) :=
      (analyticAt_const.mul analyticAt_id).cexp
    have hB_an : AnalyticAt ℂ (Complex.finiteBlaschkeProd σ)
        (Complex.exp (Complex.I * (θ₀ : ℂ))) :=
      Complex.analyticOnNhd_finiteBlaschkeProd_closedBall hσ _
        (sphere_subset_closedBall (exp_I_ofReal_mem_sphere θ₀))
    exact (hB_an.comp_of_eq hexp_an rfl).mul analyticAt_const
  have hu0 : u (θ₀ : ℂ) = 1 := by
    dsimp only [u, c]
    have hne : Complex.finiteBlaschkeProd σ (Complex.exp (Complex.I * (θ₀ : ℂ))) ≠ 0 :=
      norm_ne_zero_iff.mp (by
        rw [Complex.norm_finiteBlaschkeProd_eq_one hσ (exp_I_ofReal_mem_sphere θ₀)]
        exact one_ne_zero)
    exact mul_inv_cancel₀ hne
  have hlog_an : AnalyticAt ℝ (fun θ : ℝ ↦ blaschkeArg σ θ₀ + (Complex.log (u (θ : ℂ))).im) θ₀ :=
    analyticAt_const.add ((hu_an.clog (by rw [hu0]; exact Complex.one_mem_slitPlane)).im_ofReal)
  have harg_cont : ContinuousAt (blaschkeArg σ) θ₀ :=
    (hasDerivAt_blaschkeArg hσ θ₀).continuousAt
  have hev : (fun θ : ℝ ↦ blaschkeArg σ θ₀ + (Complex.log (u (θ : ℂ))).im) =ᶠ[𝓝 θ₀]
      blaschkeArg σ := by
    have hopen : ∀ᶠ θ in 𝓝 θ₀, |blaschkeArg σ θ - blaschkeArg σ θ₀| < Real.pi := by
      have hc : ContinuousAt (fun θ ↦ |blaschkeArg σ θ - blaschkeArg σ θ₀|) θ₀ :=
        (harg_cont.sub continuousAt_const).abs
      have hlim : Tendsto (fun θ ↦ |blaschkeArg σ θ - blaschkeArg σ θ₀|) (𝓝 θ₀) (𝓝 0) := by
        simpa using hc.tendsto
      exact hlim.eventually (gt_mem_nhds Real.pi_pos)
    filter_upwards [hopen] with θ hθ
    have hu_exp : u (θ : ℂ) =
        Complex.exp (((blaschkeArg σ θ - blaschkeArg σ θ₀ : ℝ) : ℂ) * Complex.I) := by
      dsimp only [u, c]
      rw [← exp_I_blaschkeArg_eq hσ θ, ← exp_I_blaschkeArg_eq hσ θ₀, ← Complex.exp_neg,
        ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hu_exp, Complex.log_exp]
    · simp
    · simp [(abs_lt.mp hθ).1]
    · simp [(abs_lt.mp hθ).2.le]
  exact hlog_an.congr hev

/-- The continuous argument $\psi_B$ is smooth ($C^\infty$) on $\mathbb{R}$. -/
theorem contDiff_blaschkeArg {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) :
    ContDiff ℝ ⊤ (blaschkeArg σ) :=
  (analyticOnNhd_blaschkeArg hσ).contDiff

/-- Every derivative $\psi_B^{(r)}$ of order $r \ge 1$ is $2\pi$-periodic. -/
theorem iteratedDeriv_blaschkeArg_periodic {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) {r : ℕ} (hr : 1 ≤ r) :
    Function.Periodic (iteratedDeriv r (blaschkeArg σ)) (2 * Real.pi) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [iteratedDeriv_succ_blaschkeArg hσ]
  induction r' with
  | zero => simpa using blaschkeArgDeriv_periodic σ
  | succ k ih =>
    intro θ
    rw [iteratedDeriv_succ]
    have hcomp : deriv (iteratedDeriv k (blaschkeArgDeriv σ)) (θ + 2 * Real.pi) =
        deriv (fun t ↦ iteratedDeriv k (blaschkeArgDeriv σ) (t + 2 * Real.pi)) θ :=
      (deriv_comp_add_const (iteratedDeriv k (blaschkeArgDeriv σ)) (2 * Real.pi) θ).symm
    rw [hcomp]
    have hper : (fun t ↦ iteratedDeriv k (blaschkeArgDeriv σ) (t + 2 * Real.pi)) =
        iteratedDeriv k (blaschkeArgDeriv σ) := funext (ih (by omega))
    rw [hper]

/-- Oscillatory integral representation of the Fourier coefficients $\widehat{B_\sigma^n}(k)$ in
terms of the continuous argument $\psi_B(\theta)$. -/
theorem blaschkeFourierCoeff_eq_exp_arg {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) (n k : ℕ) :
    blaschkeFourierCoeff σ n k =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * (((n : ℝ) * blaschkeArg σ θ - (k : ℝ) * θ : ℝ) : ℂ)) := by
  rw [blaschkeFourierCoeff_def]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [← exp_I_blaschkeArg_eq hσ θ, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1; push_cast; ring

/-! ### Section 3: Zeros of $\psi_B''$, Vanishing Orders $N_\ell$, and Maximal Order $N$ -/

private lemma power_sums_zero_of_blaschkeArgDeriv_const {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) {c : ℝ}
    (hconst : ∀ θ : ℝ, blaschkeArgDeriv σ θ = c) (k : ℕ) (hk : 1 ≤ k) :
    ∑ j : Fin m, (starRingEnd ℂ (σ j)) ^ k = 0 := by
  have h1 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (blaschkeArgDeriv σ θ : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))) = 0 := by
    have hfn : (fun θ : ℝ ↦ (blaschkeArgDeriv σ θ : ℂ) *
        Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))) =
        fun θ : ℝ ↦ (c : ℂ) * Complex.exp (Complex.I * (-(k : ℤ) : ℂ) * (θ : ℂ)) := by
      ext θ; rw [hconst θ]; congr 2; push_cast; ring
    rw [hfn, intervalIntegral.integral_const_mul,
      show (-(k : ℤ) : ℂ) = (((-(k : ℤ)) : ℤ) : ℂ) by push_cast; rfl,
      intervalIntegral_exp_I_int_mul (-(k : ℤ))]
    have hne : -(k : ℤ) ≠ 0 := by omega
    simp [hne]
  have hterm : ∀ j : Fin m, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (((1 + starRingEnd ℂ (σ j) * Complex.exp (Complex.I * (θ : ℂ))) /
        (1 - starRingEnd ℂ (σ j) * Complex.exp (Complex.I * (θ : ℂ)))).re : ℂ) *
        Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))) =
      (2 * Real.pi : ℂ) * (starRingEnd ℂ (σ j)) ^ k := fun j ↦ by
    set a := starRingEnd ℂ (σ j)
    have ha : ‖a‖ < 1 := by rw [RCLike.norm_conj]; exact mem_ball_zero_iff.mp (hσ j)
    have hre_sum : ∀ θ : ℝ,
        (((1 + a * Complex.exp (Complex.I * (θ : ℂ))) /
          (1 - a * Complex.exp (Complex.I * (θ : ℂ)))).re : ℂ) =
        1 + ∑' p : ℕ, (a ^ (p + 1) * Complex.exp (Complex.I * ((p + 1 : ℕ) : ℂ) * (θ : ℂ)) +
          (σ j) ^ (p + 1) * Complex.exp (-(Complex.I * ((p + 1 : ℕ) : ℂ) * (θ : ℂ)))) := fun θ ↦ by
      set w := a * Complex.exp (Complex.I * (θ : ℂ))
      have hw : ‖w‖ < 1 := by
        rw [norm_mul, mem_sphere_zero_iff_norm.mp (exp_I_ofReal_mem_sphere θ), mul_one]; exact ha
      have hgeom : HasSum (fun p : ℕ ↦ w ^ (p + 1)) (w / (1 - w)) := by
        simpa [pow_succ', div_eq_mul_inv] using (hasSum_geometric_of_norm_lt_one hw).mul_left w
      have hgeom_conj : HasSum (fun p : ℕ ↦ (starRingEnd ℂ w) ^ (p + 1))
          (starRingEnd ℂ (w / (1 - w))) := by
        have hmap := hgeom.map (starRingEnd ℂ) Complex.continuous_conj
        simpa only [Function.comp_def, map_pow] using hmap
      have hdiv_eq : (1 + w) / (1 - w) = 1 + 2 * (w / (1 - w)) := by
        have hne : 1 - w ≠ 0 :=
          sub_ne_zero.mpr fun h ↦ by rw [← h, norm_one] at hw; exact lt_irrefl _ hw
        field_simp [hne]; ring
      have h2re : (((1 + w) / (1 - w)).re : ℂ) =
          1 + (w / (1 - w) + starRingEnd ℂ (w / (1 - w))) := by
        rw [Complex.re_eq_add_conj, hdiv_eq, map_add, map_one, map_mul, map_ofNat]; ring
      rw [h2re]; congr 1
      have hsum := hgeom.add hgeom_conj
      have hconj_w : starRingEnd ℂ w = σ j * Complex.exp (-(Complex.I * (θ : ℂ))) := by
        dsimp only [w, a]
        rw [map_mul, starRingEnd_self_apply, ← Complex.exp_conj, map_mul, Complex.conj_I,
          Complex.conj_ofReal]
        ring_nf
      have hfun : (fun p : ℕ ↦ w ^ (p + 1) + (starRingEnd ℂ w) ^ (p + 1)) =
          fun p : ℕ ↦ a ^ (p + 1) * Complex.exp (Complex.I * ((p + 1 : ℕ) : ℂ) * (θ : ℂ)) +
            (σ j) ^ (p + 1) * Complex.exp (-(Complex.I * ((p + 1 : ℕ) : ℂ) * (θ : ℂ))) := by
        ext p; rw [hconj_w, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
        congr 2 <;> (congr 1; ring)
      rw [← hfun, hsum.tsum_eq]
    have hsum_v : Summable (fun p : ℕ ↦ 2 * ‖a‖ ^ (p + 1)) := by
      simpa [pow_succ', mul_assoc] using
        (summable_geometric_of_lt_one (norm_nonneg a) ha).mul_left (2 * ‖a‖)
    have hsplit : (fun θ : ℝ ↦
        (((1 + a * Complex.exp (Complex.I * (θ : ℂ))) /
          (1 - a * Complex.exp (Complex.I * (θ : ℂ)))).re : ℂ) *
          Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))) =
        fun θ : ℝ ↦ Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))) +
          ∑' p : ℕ, (a ^ (p + 1) * Complex.exp (Complex.I * ((p + 1 : ℕ) : ℂ) * (θ : ℂ)) +
            (σ j) ^ (p + 1) * Complex.exp (-(Complex.I * ((p + 1 : ℕ) : ℂ) * (θ : ℂ)))) *
            Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))) := by
      ext θ; rw [hre_sum θ, add_mul, one_mul, tsum_mul_right]
    rw [hsplit]
    have hpi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    let μ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
    have h_int1 : IntervalIntegrable
        (fun θ : ℝ ↦ Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))) volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hterm_int : ∀ p : ℕ, Integrable
        (fun θ : ℝ ↦ (a ^ (p + 1) * Complex.exp (Complex.I * ((p + 1 : ℕ) : ℂ) * (θ : ℂ)) +
          (σ j) ^ (p + 1) * Complex.exp (-(Complex.I * ((p + 1 : ℕ) : ℂ) * (θ : ℂ)))) *
          Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))) μ := fun p ↦
      ((by fun_prop : Continuous _).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hbound : ∀ p : ℕ, ∀ θ : ℝ,
        ‖(a ^ (p + 1) * Complex.exp (Complex.I * ((p + 1 : ℕ) : ℂ) * (θ : ℂ)) +
          (σ j) ^ (p + 1) * Complex.exp (-(Complex.I * ((p + 1 : ℕ) : ℂ) * (θ : ℂ)))) *
          Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))‖ ≤ 2 * ‖a‖ ^ (p + 1) := fun p θ ↦ by
      rw [norm_mul, norm_exp_neg_I_mul_nat, mul_one]
      have h1 : ‖Complex.exp (Complex.I * ((p + 1 : ℕ) : ℂ) * (θ : ℂ))‖ = 1 := by
        rw [show Complex.I * ((p + 1 : ℕ) : ℂ) * (θ : ℂ) =
          ((((p + 1 : ℕ) * θ : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      have h2 := norm_exp_neg_I_mul_nat (p + 1) θ
      have hσ_norm : ‖σ j‖ = ‖a‖ := by dsimp only [a]; rw [RCLike.norm_conj]
      calc ‖a ^ (p + 1) * Complex.exp (Complex.I * ((p + 1 : ℕ) : ℂ) * (θ : ℂ)) +
              (σ j) ^ (p + 1) * Complex.exp (-(Complex.I * ((p + 1 : ℕ) : ℂ) * (θ : ℂ)))‖
          ≤ ‖a ^ (p + 1) * Complex.exp (Complex.I * ((p + 1 : ℕ) : ℂ) * (θ : ℂ))‖ +
            ‖(σ j) ^ (p + 1) * Complex.exp (-(Complex.I * ((p + 1 : ℕ) : ℂ) * (θ : ℂ)))‖ :=
            norm_add_le _ _
        _ = ‖a‖ ^ (p + 1) + ‖a‖ ^ (p + 1) := by
            rw [norm_mul, norm_mul, norm_pow, norm_pow, h1, h2, hσ_norm]; simp
        _ = 2 * ‖a‖ ^ (p + 1) := by ring
    have hterm_norm_sum : Summable (fun p : ℕ ↦ ∫ θ : ℝ,
        ‖(a ^ (p + 1) * Complex.exp (Complex.I * ((p + 1 : ℕ) : ℂ) * (θ : ℂ)) +
          (σ j) ^ (p + 1) * Complex.exp (-(Complex.I * ((p + 1 : ℕ) : ℂ) * (θ : ℂ)))) *
          Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))‖ ∂μ) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun p ↦ ?_) (hsum_v.mul_right (2 * Real.pi))
      calc ∫ θ : ℝ, _ ∂μ
          ≤ ∫ _ : ℝ, 2 * ‖a‖ ^ (p + 1) ∂μ :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (ae_of_all _ (hbound p))
        _ = 2 * ‖a‖ ^ (p + 1) * (2 * Real.pi) := by
            simp [μ, measureReal_restrict_apply, mul_comm, Real.pi_pos.le]
    have h_int2 : IntervalIntegrable
        (fun θ : ℝ ↦ ∑' p : ℕ,
          (a ^ (p + 1) * Complex.exp (Complex.I * ((p + 1 : ℕ) : ℂ) * (θ : ℂ)) +
            (σ j) ^ (p + 1) * Complex.exp (-(Complex.I * ((p + 1 : ℕ) : ℂ) * (θ : ℂ)))) *
            Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))) volume 0 (2 * Real.pi) :=
      (continuous_tsum (fun p ↦ by fun_prop) hsum_v hbound).intervalIntegrable _ _
    rw [intervalIntegral.integral_add h_int1 h_int2]
    have h0_first : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))) = 0 := by
      have hfn : (fun θ : ℝ ↦ Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))) =
          fun θ : ℝ ↦ Complex.exp (Complex.I * (((-(k : ℤ)) : ℤ) : ℂ) * (θ : ℂ)) := by
        ext θ; congr 1; push_cast; ring
      rw [hfn, intervalIntegral_exp_I_int_mul (-(k : ℤ))]
      have hne : -(k : ℤ) ≠ 0 := by omega
      simp [hne]
    rw [h0_first, zero_add]
    have hswap : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∑' p : ℕ, (a ^ (p + 1) * Complex.exp (Complex.I * ((p + 1 : ℕ) : ℂ) * (θ : ℂ)) +
          (σ j) ^ (p + 1) * Complex.exp (-(Complex.I * ((p + 1 : ℕ) : ℂ) * (θ : ℂ)))) *
          Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))) =
        ∑' p : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (a ^ (p + 1) * Complex.exp (Complex.I * ((p + 1 : ℕ) : ℂ) * (θ : ℂ)) +
            (σ j) ^ (p + 1) * Complex.exp (-(Complex.I * ((p + 1 : ℕ) : ℂ) * (θ : ℂ)))) *
            Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))) := by
      simp_rw [intervalIntegral.integral_of_le hpi_nn]
      exact (integral_tsum_of_summable_integral_norm hterm_int hterm_norm_sum).symm
    rw [hswap]
    have heval : ∀ p : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (a ^ (p + 1) * Complex.exp (Complex.I * ((p + 1 : ℕ) : ℂ) * (θ : ℂ)) +
          (σ j) ^ (p + 1) * Complex.exp (-(Complex.I * ((p + 1 : ℕ) : ℂ) * (θ : ℂ)))) *
          Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))) =
        if p = k - 1 then (2 * Real.pi : ℂ) * a ^ k else 0 := fun p ↦ by
      have hfn : (fun θ : ℝ ↦
          (a ^ (p + 1) * Complex.exp (Complex.I * ((p + 1 : ℕ) : ℂ) * (θ : ℂ)) +
            (σ j) ^ (p + 1) * Complex.exp (-(Complex.I * ((p + 1 : ℕ) : ℂ) * (θ : ℂ)))) *
            Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))) =
          fun θ : ℝ ↦
            a ^ (p + 1) * Complex.exp (Complex.I * ((((p + 1 : ℤ) - (k : ℤ)) : ℤ) : ℂ) * (θ : ℂ)) +
            (σ j) ^ (p + 1) *
              Complex.exp (Complex.I * (((-((p + 1 : ℤ) + (k : ℤ))) : ℤ) : ℂ) * (θ : ℂ)) := by
        ext θ
        rw [add_mul]
        congr 1
        · rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
        · rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      rw [hfn, intervalIntegral.integral_add
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral_exp_I_int_mul ((p + 1 : ℤ) - (k : ℤ)),
        intervalIntegral_exp_I_int_mul (-((p + 1 : ℤ) + (k : ℤ)))]
      have hneg_ne : -((p + 1 : ℤ) + (k : ℤ)) ≠ 0 := by omega
      simp only [hneg_ne, ↓reduceIte, mul_zero, add_zero]
      by_cases hp : p = k - 1
      · have hpk : p + 1 = k := by omega
        have hz : (p + 1 : ℤ) - (k : ℤ) = 0 := by omega
        split_ifs
        rw [hpk]; ring
      · have hz : (p + 1 : ℤ) - (k : ℤ) ≠ 0 := by omega
        simp [hz, hp]
    simp_rw [heval]
    rw [tsum_eq_single (k - 1) (fun p hp ↦ by simp [hp])]
    simp
  have hsum_int : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (blaschkeArgDeriv σ θ : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))) =
      (2 * Real.pi : ℂ) * ∑ j : Fin m, (starRingEnd ℂ (σ j)) ^ k := by
    have hfn : (fun θ : ℝ ↦ (blaschkeArgDeriv σ θ : ℂ) *
        Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))) =
        fun θ : ℝ ↦ ∑ j : Fin m,
          (((1 + starRingEnd ℂ (σ j) * Complex.exp (Complex.I * (θ : ℂ))) /
            (1 - starRingEnd ℂ (σ j) * Complex.exp (Complex.I * (θ : ℂ)))).re : ℂ) *
            Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))) := by
      ext θ; rw [blaschkeArgDeriv_def, Complex.ofReal_sum, Finset.sum_mul]
    rw [hfn, intervalIntegral.integral_finsetSum]
    · simp_rw [hterm, ← Finset.mul_sum]
    · intro j _
      have hden : ∀ θ : ℝ, 1 - starRingEnd ℂ (σ j) * Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 :=
        fun θ ↦ TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
          (mem_sphere_zero_iff_norm.mp (exp_I_ofReal_mem_sphere θ)).le (mem_ball_zero_iff.mp (hσ j))
      exact ((Complex.continuous_ofReal.comp (Complex.continuous_re.comp
        (Continuous.div (by fun_prop) (by fun_prop) hden))).mul
        (by fun_prop)).intervalIntegrable _ _
  rw [hsum_int] at h1
  exact (mul_eq_zero.mp h1).resolve_left
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))

/-- If at least one zero of $B_\sigma$ is nonzero, then $\psi_B''$ does not vanish identically. -/
theorem not_forall_iteratedDeriv_two_eq_zero {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) (hne : ∃ j, σ j ≠ 0) :
    ∃ θ : ℝ, iteratedDeriv 2 (blaschkeArg σ) θ ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  have hderiv0 : ∀ θ : ℝ, deriv (blaschkeArgDeriv σ) θ = 0 := fun θ ↦ by
    have := hall θ
    rwa [iteratedDeriv_succ_blaschkeArg hσ 1, iteratedDeriv_one] at this
  have hconst : ∀ θ : ℝ, blaschkeArgDeriv σ θ = blaschkeArgDeriv σ 0 := fun θ ↦
    is_const_of_deriv_eq_zero
      (fun t ↦ ((analyticOnNhd_blaschkeArgDeriv hσ) t trivial).differentiableAt) hderiv0 θ 0
  have hpow : ∀ k : ℕ, 1 ≤ k → ∑ j : Fin m, (starRingEnd ℂ (σ j)) ^ k = 0 :=
    power_sums_zero_of_blaschkeArgDeriv_const hσ hconst
  obtain ⟨j₁, hj₁⟩ := hne
  have hm : Finset.univ.Nonempty (α := Fin m) := ⟨j₁, Finset.mem_univ _⟩
  let a : Fin m → ℂ := fun j ↦ starRingEnd ℂ (σ j)
  obtain ⟨j₀, _, hj₀⟩ := Finset.univ.exists_max_image (fun j : Fin m ↦ ‖a j‖) hm
  have ha₀_pos : 0 < ‖a j₀‖ :=
    (norm_pos_iff.mpr ((map_ne_zero (starRingEnd ℂ)).mpr hj₁)).trans_le (hj₀ j₁ (Finset.mem_univ _))
  have ha₀_ne : a j₀ ≠ 0 := norm_pos_iff.mp ha₀_pos
  have hrat_zero : ∀ t : ℝ, 0 < t → t < 1 →
      ∑ j : Fin m, a j / (1 - a j * ((t : ℂ) * (a j₀)⁻¹)) = 0 := fun t ht0 ht1 ↦ by
    set z : ℂ := (t : ℂ) * (a j₀)⁻¹
    have hgeom : ∀ j : Fin m,
        HasSum (fun k : ℕ ↦ a j ^ (k + 1) * z ^ k) (a j / (1 - a j * z)) := fun j ↦ by
      have hlt : ‖a j * z‖ < 1 := by
        dsimp only [z]
        rw [norm_mul, norm_mul, Complex.norm_of_nonneg ht0.le, norm_inv]
        calc ‖a j‖ * (t * ‖a j₀‖⁻¹) ≤ ‖a j₀‖ * (t * ‖a j₀‖⁻¹) :=
              mul_le_mul_of_nonneg_right (hj₀ j (Finset.mem_univ _)) (by positivity)
          _ = t := by field_simp [ha₀_pos.ne']
          _ < 1 := ht1
      simpa [pow_succ', mul_pow, mul_assoc, div_eq_mul_inv] using
        (hasSum_geometric_of_norm_lt_one hlt).mul_left (a j)
    have hsum : HasSum (fun k : ℕ ↦ ∑ j : Fin m, a j ^ (k + 1) * z ^ k)
        (∑ j : Fin m, a j / (1 - a j * z)) :=
      hasSum_sum (s := (Finset.univ : Finset (Fin m))) (fun j _ ↦ hgeom j)
    have hzero_term : (fun k : ℕ ↦ ∑ j : Fin m, a j ^ (k + 1) * z ^ k) = fun _ ↦ 0 := by
      ext k; rw [← Finset.sum_mul, hpow (k + 1) (by omega), zero_mul]
    rw [hzero_term] at hsum
    exact hsum.unique hasSum_zero
  have hlim_zero : Tendsto (fun t : ℝ ↦
      (1 - (t : ℂ)) * ∑ j : Fin m, a j / (1 - a j * ((t : ℂ) * (a j₀)⁻¹)))
      (𝓝[<] 1) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    rw [hrat_zero t ht.1 ht.2, mul_zero]
  have hlim_val : Tendsto (fun t : ℝ ↦
      (1 - (t : ℂ)) * ∑ j : Fin m, a j / (1 - a j * ((t : ℂ) * (a j₀)⁻¹)))
      (𝓝[<] 1) (𝓝 (∑ j : Fin m, if a j = a j₀ then a j₀ else 0)) := by
    simp_rw [Finset.mul_sum]
    have hterm : ∀ j : Fin m, Tendsto (fun t : ℝ ↦
        (1 - (t : ℂ)) * (a j / (1 - a j * ((t : ℂ) * (a j₀)⁻¹))))
        (𝓝[<] 1) (𝓝 (if a j = a j₀ then a j₀ else 0)) := fun j ↦ by
      by_cases hjeq : a j = a j₀
      · simp only [hjeq, ↓reduceIte]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
        have h1t : (1 - (t : ℂ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ht.2.ne')
        rw [show a j₀ * ((t : ℂ) * (a j₀)⁻¹) = (t : ℂ) by field_simp [ha₀_ne]]
        field_simp [h1t]
      · simp only [hjeq, ↓reduceIte]
        have hden1 : 1 - a j * ((1 : ℂ) * (a j₀)⁻¹) ≠ 0 := by
          rw [one_mul]; intro h0; apply hjeq
          have h1 := sub_eq_zero.mp h0
          calc a j = a j * (a j₀)⁻¹ * a j₀ := by field_simp [ha₀_ne]
            _ = 1 * a j₀ := by rw [← h1]
            _ = a j₀ := one_mul _
        have hcont : ContinuousAt
            (fun t : ℝ ↦ (1 - (t : ℂ)) * (a j / (1 - a j * ((t : ℂ) * (a j₀)⁻¹)))) 1 :=
          (continuousAt_const.sub Complex.continuous_ofReal.continuousAt).mul
            (continuousAt_const.div (continuousAt_const.sub (continuousAt_const.mul
              (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)))
              (by simpa using hden1))
        simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    clear hrat_zero hlim_zero
    induction (Finset.univ : Finset (Fin m)) using Finset.cons_induction with
    | empty => simp
    | cons x s hx ih =>
      have hsum_t := (hterm x).add ih
      simpa only [Finset.sum_cons, Finset.sum_insert hx] using hsum_t
  have heq : (∑ j : Fin m, if a j = a j₀ then a j₀ else 0) = 0 :=
    tendsto_nhds_unique hlim_val hlim_zero
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at heq
  have hcard_pos : 0 < (Finset.univ.filter (fun j : Fin m ↦ a j = a j₀)).card :=
    Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hcard_pos.ne') ha₀_ne heq

/-- By Rolle's theorem on $[0, 2\pi]$, $\psi_B''$ has at least one zero in $[0, 2\pi)$. -/
theorem exists_zero_iteratedDeriv_two {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) :
    ∃ ξ ∈ Ico (0 : ℝ) (2 * Real.pi), iteratedDeriv 2 (blaschkeArg σ) ξ = 0 := by
  have hcont : Continuous (blaschkeArgDeriv σ) :=
    continuousOn_univ.mp (analyticOnNhd_blaschkeArgDeriv hσ).continuousOn
  have hper : blaschkeArgDeriv σ 0 = blaschkeArgDeriv σ (2 * Real.pi) := by
    simpa using (blaschkeArgDeriv_periodic σ 0).symm
  obtain ⟨ξ, hξ, hd⟩ := exists_deriv_eq_zero (by positivity : (0 : ℝ) < 2 * Real.pi)
    hcont.continuousOn hper
  refine ⟨ξ, ⟨hξ.1.le, hξ.2⟩, ?_⟩
  rwa [iteratedDeriv_succ_blaschkeArg hσ 1, iteratedDeriv_one]

/-- The zero set of $\psi_B''$ on $[0, 2\pi)$ is nonempty. -/
theorem nonempty_zeros_iteratedDeriv_two {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) :
    {ξ ∈ Ico (0 : ℝ) (2 * Real.pi) | iteratedDeriv 2 (blaschkeArg σ) ξ = 0}.Nonempty :=
  exists_zero_iteratedDeriv_two hσ

private lemma analyticOnNhd_iteratedDeriv2_blaschkeArg {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) :
    AnalyticOnNhd ℝ (iteratedDeriv 2 (blaschkeArg σ)) univ := by
  rw [iteratedDeriv_succ_blaschkeArg hσ 1, iteratedDeriv_one]
  exact (analyticOnNhd_blaschkeArgDeriv hσ).deriv

/-- If at least one zero of $B_\sigma$ is nonzero, then $\psi_B''$ has only finitely many zeros in
$[0, 2\pi)$. -/
theorem finite_zeros_iteratedDeriv_two {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) (hne : ∃ j, σ j ≠ 0) :
    {ξ ∈ Ico (0 : ℝ) (2 * Real.pi) | iteratedDeriv 2 (blaschkeArg σ) ξ = 0}.Finite := by
  by_contra hinf
  have hsub : {ξ ∈ Ico (0 : ℝ) (2 * Real.pi) | iteratedDeriv 2 (blaschkeArg σ) ξ = 0} ⊆
      Icc (0 : ℝ) (2 * Real.pi) := fun x hx ↦ ⟨hx.1.1, hx.1.2.le⟩
  obtain ⟨x, _, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc hsub
  have hfreq : ∃ᶠ y in 𝓝[≠] x, iteratedDeriv 2 (blaschkeArg σ) y = 0 :=
    (accPt_iff_frequently_nhdsNE.mp hacc).mono fun y hy ↦ hy.2
  have hzero : EqOn (iteratedDeriv 2 (blaschkeArg σ)) 0 univ :=
    (analyticOnNhd_iteratedDeriv2_blaschkeArg hσ).eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_univ trivial hfreq
  obtain ⟨θ, hθ⟩ := not_forall_iteratedDeriv_two_eq_zero hσ hne
  exact hθ (hzero trivial)

/-- At every point $\xi \in \mathbb{R}$, some derivative $\psi_B^{(r)}(\xi)$ with $r \ge 2$ is
nonzero whenever $B_\sigma$ has a nonzero root in $\mathbb{D}$. -/
theorem exists_iteratedDeriv_ne_zero {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) (hne : ∃ j, σ j ≠ 0) (ξ : ℝ) :
    ∃ r : ℕ, 2 ≤ r ∧ iteratedDeriv r (blaschkeArg σ) ξ ≠ 0 := by
  by_contra hall; push Not at hall
  have han := analyticOnNhd_iteratedDeriv2_blaschkeArg hσ
  have hord_top : analyticOrderAt (iteratedDeriv 2 (blaschkeArg σ)) ξ = ⊤ := by
    rw [eq_top_iff]; refine le_of_forall_lt fun a ha ↦ ?_
    cases a with
    | top => exact absurd ha (lt_irrefl _)
    | coe n =>
      refine lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self n)) ?_
      rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (han ξ trivial)]
      intro k _
      have hshift : iteratedDeriv k (iteratedDeriv 2 (blaschkeArg σ)) ξ =
          iteratedDeriv (k + 2) (blaschkeArg σ) ξ := by
        rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
          ← Function.iterate_add_apply]
      rw [hshift]; exact hall (k + 2) (by omega)
  have hzero : EqOn (iteratedDeriv 2 (blaschkeArg σ)) 0 univ :=
    han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ trivial
      (analyticOrderAt_eq_top.mp hord_top)
  obtain ⟨θ, hθ⟩ := not_forall_iteratedDeriv_two_eq_zero hσ hne
  exact hθ (hzero trivial)

/-- The order $N(\xi) = \min \{r \ge 2 \mid \psi_B^{(r)}(\xi) \ne 0\}$ of $\psi_B$ at $\xi$.
At a zero $\xi$ of $\psi_B''$ of multiplicity $N_\ell - 2$, this equals $N_\ell \ge 3$; elsewhere
it equals $2$. -/
def blaschkeOrderAt {m : ℕ} (σ : Fin m → ℂ) (ξ : ℝ) : ℕ :=
  sInf {r : ℕ | 2 ≤ r ∧ iteratedDeriv r (blaschkeArg σ) ξ ≠ 0}

/-- Definitional unfolding of `blaschkeOrderAt`. -/
theorem blaschkeOrderAt_def {m : ℕ} (σ : Fin m → ℂ) (ξ : ℝ) :
    blaschkeOrderAt σ ξ = sInf {r : ℕ | 2 ≤ r ∧ iteratedDeriv r (blaschkeArg σ) ξ ≠ 0} := rfl

/-- Every point has `blaschkeOrderAt σ ξ ≥ 2`. -/
theorem two_le_blaschkeOrderAt {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) (hne : ∃ j, σ j ≠ 0) (ξ : ℝ) :
    2 ≤ blaschkeOrderAt σ ξ :=
  (Nat.sInf_mem (s := {r : ℕ | 2 ≤ r ∧ iteratedDeriv r (blaschkeArg σ) ξ ≠ 0})
    (exists_iteratedDeriv_ne_zero hσ hne ξ)).1

/-- The derivative of order `blaschkeOrderAt σ ξ` is nonzero at $\xi$. -/
theorem iteratedDeriv_blaschkeOrderAt_ne_zero {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) (hne : ∃ j, σ j ≠ 0) (ξ : ℝ) :
    iteratedDeriv (blaschkeOrderAt σ ξ) (blaschkeArg σ) ξ ≠ 0 :=
  (Nat.sInf_mem (s := {r : ℕ | 2 ≤ r ∧ iteratedDeriv r (blaschkeArg σ) ξ ≠ 0})
    (exists_iteratedDeriv_ne_zero hσ hne ξ)).2

/-- All derivatives of order $2 \le r < \mathrm{blaschkeOrderAt}\,\sigma\,\xi$ vanish at $\xi$. -/
theorem iteratedDeriv_eq_zero_of_lt_blaschkeOrderAt {m : ℕ} {σ : Fin m → ℂ}
    {ξ : ℝ} {r : ℕ} (hr2 : 2 ≤ r) (hr : r < blaschkeOrderAt σ ξ) :
    iteratedDeriv r (blaschkeArg σ) ξ = 0 := by
  by_contra hne0
  exact (Nat.sInf_le (s := {k : ℕ | 2 ≤ k ∧ iteratedDeriv k (blaschkeArg σ) ξ ≠ 0})
    ⟨hr2, hne0⟩).not_gt hr

/-- Exact characterization of `blaschkeOrderAt σ ξ = N`. -/
theorem blaschkeOrderAt_eq_iff {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) (hne : ∃ j, σ j ≠ 0) {ξ : ℝ} {N : ℕ} (hN : 2 ≤ N) :
    blaschkeOrderAt σ ξ = N ↔
      (∀ r, 2 ≤ r → r < N → iteratedDeriv r (blaschkeArg σ) ξ = 0) ∧
        iteratedDeriv N (blaschkeArg σ) ξ ≠ 0 := by
  constructor
  · rintro rfl
    exact ⟨fun r hr2 hr ↦ iteratedDeriv_eq_zero_of_lt_blaschkeOrderAt hr2 hr,
      iteratedDeriv_blaschkeOrderAt_ne_zero hσ hne ξ⟩
  · rintro ⟨hvan, hneN⟩
    refine le_antisymm (Nat.sInf_le ⟨hN, hneN⟩) ?_
    refine le_csInf (exists_iteratedDeriv_ne_zero hσ hne ξ) fun r ⟨hr2, hrne⟩ ↦ ?_
    by_contra hlt; exact hrne (hvan r hr2 (not_le.mp hlt))

/-- Upper-bound characterization of `blaschkeOrderAt σ ξ ≤ N`. -/
theorem blaschkeOrderAt_le_iff {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) (hne : ∃ j, σ j ≠ 0) {ξ : ℝ} {N : ℕ} :
    blaschkeOrderAt σ ξ ≤ N ↔ ∃ r, 2 ≤ r ∧ r ≤ N ∧ iteratedDeriv r (blaschkeArg σ) ξ ≠ 0 :=
  ⟨fun h ↦ ⟨blaschkeOrderAt σ ξ, two_le_blaschkeOrderAt hσ hne ξ, h,
    iteratedDeriv_blaschkeOrderAt_ne_zero hσ hne ξ⟩,
   fun ⟨_, hr2, hrN, hrne⟩ ↦ (Nat.sInf_le
    (s := {k : ℕ | 2 ≤ k ∧ iteratedDeriv k (blaschkeArg σ) ξ ≠ 0}) ⟨hr2, hrne⟩).trans hrN⟩

/-- At any zero of $\psi_B''$, the local order is at least $3$. -/
theorem three_le_blaschkeOrderAt_of_deriv2_eq_zero {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) (hne : ∃ j, σ j ≠ 0) {ξ : ℝ}
    (h0 : iteratedDeriv 2 (blaschkeArg σ) ξ = 0) :
    3 ≤ blaschkeOrderAt σ ξ := by
  have h2 := two_le_blaschkeOrderAt hσ hne ξ
  have hne2 : blaschkeOrderAt σ ξ ≠ 2 := fun h ↦
    (h ▸ iteratedDeriv_blaschkeOrderAt_ne_zero hσ hne ξ) h0
  omega

/-- The local order `blaschkeOrderAt σ` is $2\pi$-periodic. -/
theorem blaschkeOrderAt_periodic {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) :
    Function.Periodic (blaschkeOrderAt σ) (2 * Real.pi) := fun ξ ↦ by
  simp only [blaschkeOrderAt_def]; congr 1; ext r; simp only [mem_ofPred_eq]
  exact and_congr_right fun hr ↦ by rw [iteratedDeriv_blaschkeArg_periodic hσ (by omega) ξ]

/-- Rotating zeros by $-\alpha$ translates `blaschkeOrderAt σ` by $+\alpha$. -/
theorem blaschkeOrderAt_rotateZeros (α : ℝ) {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) (ξ : ℝ) :
    blaschkeOrderAt (rotateZeros α σ) ξ = blaschkeOrderAt σ (ξ + α) := by
  have hrot : ∀ r : ℕ, 1 ≤ r → ∀ θ : ℝ,
      iteratedDeriv r (blaschkeArg (rotateZeros α σ)) θ =
        iteratedDeriv r (blaschkeArg σ) (θ + α) := fun r hr θ ↦ by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    rw [iteratedDeriv_succ_blaschkeArg (rotateZeros_mem_ball α hσ),
      iteratedDeriv_succ_blaschkeArg hσ,
      show blaschkeArgDeriv (rotateZeros α σ) = fun t ↦ blaschkeArgDeriv σ (t + α) from
        funext (blaschkeArgDeriv_rotateZeros α σ)]
    exact congrFun (iteratedDeriv_comp_add_const r' (blaschkeArgDeriv σ) α) θ
  simp only [blaschkeOrderAt_def]; congr 1; ext r; simp only [mem_ofPred_eq]
  exact and_congr_right fun hr ↦ by rw [hrot r (by omega) ξ]

/-- The maximal critical order
$N = \sup_{\theta \in [0, 2\pi)} \mathrm{blaschkeOrderAt}\,\sigma\,\theta$ of $\psi_B$. -/
def blaschkeMaxOrder {m : ℕ} (σ : Fin m → ℂ) : ℕ :=
  sSup (blaschkeOrderAt σ '' Ico (0 : ℝ) (2 * Real.pi))

/-- Definitional unfolding of `blaschkeMaxOrder`. -/
theorem blaschkeMaxOrder_def {m : ℕ} (σ : Fin m → ℂ) :
    blaschkeMaxOrder σ = sSup (blaschkeOrderAt σ '' Ico (0 : ℝ) (2 * Real.pi)) := rfl

private lemma finite_blaschkeOrderAt_image {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) (hne : ∃ j, σ j ≠ 0) :
    (blaschkeOrderAt σ '' Ico (0 : ℝ) (2 * Real.pi)).Finite := by
  let Z := {ξ ∈ Ico (0 : ℝ) (2 * Real.pi) | iteratedDeriv 2 (blaschkeArg σ) ξ = 0}
  have hsub : blaschkeOrderAt σ '' Ico (0 : ℝ) (2 * Real.pi) ⊆
      insert 2 (blaschkeOrderAt σ '' Z) := by
    rintro _ ⟨θ, hθ, rfl⟩
    by_cases h0 : iteratedDeriv 2 (blaschkeArg σ) θ = 0
    · exact Or.inr ⟨θ, ⟨hθ, h0⟩, rfl⟩
    · exact Or.inl ((blaschkeOrderAt_eq_iff hσ hne le_rfl).mpr ⟨fun r hr2 hr ↦ by omega, h0⟩)
  exact ((finite_zeros_iteratedDeriv_two hσ hne).image _).insert 2 |>.subset hsub

/-- The maximal critical order satisfies $N \ge 3$. -/
theorem three_le_blaschkeMaxOrder {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) (hne : ∃ j, σ j ≠ 0) :
    3 ≤ blaschkeMaxOrder σ := by
  obtain ⟨ξ, hξ, h0⟩ := exists_zero_iteratedDeriv_two hσ
  exact (three_le_blaschkeOrderAt_of_deriv2_eq_zero hσ hne h0).trans
    (le_csSup (finite_blaschkeOrderAt_image hσ hne).bddAbove ⟨ξ, hξ, rfl⟩)

/-- At every $\theta \in \mathbb{R}$, the local order is bounded above by `blaschkeMaxOrder σ`. -/
theorem blaschkeOrderAt_le_blaschkeMaxOrder {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) (hne : ∃ j, σ j ≠ 0) (θ : ℝ) :
    blaschkeOrderAt σ θ ≤ blaschkeMaxOrder σ := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  let k : ℤ := ⌊θ / (2 * Real.pi)⌋
  let θ' : ℝ := θ - k * (2 * Real.pi)
  have hθ'_mem : θ' ∈ Ico (0 : ℝ) (2 * Real.pi) :=
    ⟨by have := (le_div_iff₀ hpi).mp (Int.floor_le (θ / (2 * Real.pi))); dsimp [θ', k]; linarith,
     by have := (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))
        dsimp [θ', k]; linarith⟩
  have hper : blaschkeOrderAt σ θ = blaschkeOrderAt σ θ' := by
    simpa [θ', sub_add_cancel] using (blaschkeOrderAt_periodic hσ).int_mul k θ'
  rw [hper]
  exact le_csSup (finite_blaschkeOrderAt_image hσ hne).bddAbove ⟨θ', hθ'_mem, rfl⟩

/-- The maximal critical order is attained at some $\xi \in [0, 2\pi)$. -/
theorem exists_blaschkeOrderAt_eq_blaschkeMaxOrder {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) (hne : ∃ j, σ j ≠ 0) :
    ∃ ξ ∈ Ico (0 : ℝ) (2 * Real.pi), blaschkeOrderAt σ ξ = blaschkeMaxOrder σ := by
  have hmem : blaschkeMaxOrder σ ∈ blaschkeOrderAt σ '' Ico (0 : ℝ) (2 * Real.pi) :=
    Nat.sSup_mem ⟨blaschkeOrderAt σ 0, 0, ⟨le_rfl, by positivity⟩, rfl⟩
      (finite_blaschkeOrderAt_image hσ hne).bddAbove
  rcases hmem with ⟨ξ, hξ, hξeq⟩
  exact ⟨ξ, hξ, hξeq⟩

/-- Exact characterization of `blaschkeMaxOrder σ = N` for $N \ge 3$. -/
theorem blaschkeMaxOrder_eq_iff {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) (hne : ∃ j, σ j ≠ 0) {N : ℕ} :
    blaschkeMaxOrder σ = N ↔
      (∃ ξ ∈ Ico (0 : ℝ) (2 * Real.pi), blaschkeOrderAt σ ξ = N) ∧
        (∀ θ ∈ Ico (0 : ℝ) (2 * Real.pi),
          ∃ r, 2 ≤ r ∧ r ≤ N ∧ iteratedDeriv r (blaschkeArg σ) θ ≠ 0) := by
  constructor
  · rintro rfl
    exact ⟨exists_blaschkeOrderAt_eq_blaschkeMaxOrder hσ hne,
      fun θ _ ↦ (blaschkeOrderAt_le_iff hσ hne).mp (blaschkeOrderAt_le_blaschkeMaxOrder hσ hne θ)⟩
  · rintro ⟨⟨ξ, hξ, hξN⟩, hle⟩
    refine le_antisymm (csSup_le ⟨blaschkeOrderAt σ ξ, ξ, hξ, rfl⟩ ?_) ?_
    · rintro _ ⟨θ, hθ, rfl⟩; exact (blaschkeOrderAt_le_iff hσ hne).mpr (hle θ hθ)
    · rw [← hξN]; exact blaschkeOrderAt_le_blaschkeMaxOrder hσ hne ξ

/-- Bridge to arbitrary continuous arguments $\psi$ and enumerations $(\xi_\ell, N_\ell)$ of the
zeros of $\psi''$ on $[0, 2\pi)$: the maximal order `blaschkeMaxOrder σ` equals
$\max_\ell N_\ell$. -/
theorem blaschkeMaxOrder_eq_sup_zeros {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) (hne : ∃ j, σ j ≠ 0)
    {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ)
    (hψ_exp : ∀ θ : ℝ, Complex.finiteBlaschkeProd σ (Complex.exp (Complex.I * (θ : ℂ))) =
      Complex.exp (Complex.I * (ψ θ : ℂ)))
    {s : ℕ} {ξ : Fin s → ℝ} {N_ : Fin s → ℕ}
    (hξ_zeros : {x ∈ Ico (0 : ℝ) (2 * Real.pi) | iteratedDeriv 2 ψ x = 0} = range ξ)
    (hN_ : ∀ l : Fin s, 3 ≤ N_ l ∧
      (∀ r, 2 ≤ r → r < N_ l → iteratedDeriv r ψ (ξ l) = 0) ∧
      iteratedDeriv (N_ l) ψ (ξ l) ≠ 0) :
    blaschkeMaxOrder σ = Finset.univ.sup N_ := by
  have hord_l : ∀ l : Fin s, blaschkeOrderAt σ (ξ l) = N_ l := fun l ↦ by
    rw [blaschkeOrderAt_eq_iff hσ hne (by have := (hN_ l).1; omega)]
    refine ⟨fun r hr2 hr ↦ ?_, ?_⟩
    · rw [← iteratedDeriv_eq_of_continuous_arg hσ hψ_cont hψ_exp (by omega : 1 ≤ r)]
      exact (hN_ l).2.1 r hr2 hr
    · rw [← iteratedDeriv_eq_of_continuous_arg hσ hψ_cont hψ_exp
        (by have := (hN_ l).1; omega : 1 ≤ N_ l)]
      exact (hN_ l).2.2
  apply le_antisymm
  · obtain ⟨x, hx, hxmax⟩ := exists_blaschkeOrderAt_eq_blaschkeMaxOrder hσ hne
    have h3 : 3 ≤ blaschkeOrderAt σ x := hxmax.symm ▸ three_le_blaschkeMaxOrder hσ hne
    have hx0 : iteratedDeriv 2 ψ x = 0 := by
      rw [iteratedDeriv_eq_of_continuous_arg hσ hψ_cont hψ_exp (by omega : 1 ≤ 2)]
      exact iteratedDeriv_eq_zero_of_lt_blaschkeOrderAt le_rfl (by omega)
    obtain ⟨l, rfl⟩ : x ∈ range ξ := by rw [← hξ_zeros]; exact ⟨hx, hx0⟩
    rw [← hxmax, hord_l l]; exact Finset.le_sup (f := N_) (Finset.mem_univ l)
  · exact Finset.sup_le fun l _ ↦
      (hord_l l).symm ▸ blaschkeOrderAt_le_blaschkeMaxOrder hσ hne (ξ l)

/-- Existence of the strictly increasing enumeration $0 \le \xi_1 < \cdots < \xi_s < 2\pi$ of all
zeros of $\psi_B''$ on $[0, 2\pi)$ together with their orders $N_\ell \ge 3$ and maximal order
$N = \max_\ell N_\ell$. -/
theorem exists_strictMono_zeros_blaschkeArg {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) (hne : ∃ j, σ j ≠ 0) :
    ∃ (s : ℕ) (_ : 0 < s) (ξ : Fin s → ℝ) (N_ : Fin s → ℕ),
      StrictMono ξ ∧
      (∀ l, ξ l ∈ Ico (0 : ℝ) (2 * Real.pi)) ∧
      ({x ∈ Ico (0 : ℝ) (2 * Real.pi) | iteratedDeriv 2 (blaschkeArg σ) x = 0} = range ξ) ∧
      (∀ l, 3 ≤ N_ l ∧
        (∀ r, 2 ≤ r → r < N_ l → iteratedDeriv r (blaschkeArg σ) (ξ l) = 0) ∧
        iteratedDeriv (N_ l) (blaschkeArg σ) (ξ l) ≠ 0) ∧
      blaschkeMaxOrder σ = Finset.univ.sup N_ := by
  let Z := {x ∈ Ico (0 : ℝ) (2 * Real.pi) | iteratedDeriv 2 (blaschkeArg σ) x = 0}
  have hfin : Z.Finite := finite_zeros_iteratedDeriv_two hσ hne
  let S : Finset ℝ := hfin.toFinset
  have hs : 0 < S.card := Finset.card_pos.mpr
    (hfin.toFinset_nonempty.mpr (nonempty_zeros_iteratedDeriv_two hσ))
  let e : Fin S.card ↪o ℝ := S.orderEmbOfFin rfl
  let ξ : Fin S.card → ℝ := fun l ↦ e l
  let N_ : Fin S.card → ℕ := fun l ↦ blaschkeOrderAt σ (ξ l)
  have hrange : range ξ = Z := by
    change range (fun l ↦ e l) = Z
    rw [Finset.range_orderEmbOfFin S rfl, hfin.coe_toFinset]
  have hξ_mem : ∀ l : Fin S.card, ξ l ∈ Z := fun l ↦ by rw [← hrange]; exact ⟨l, rfl⟩
  have hN_spec : ∀ l : Fin S.card, 3 ≤ N_ l ∧
      (∀ r, 2 ≤ r → r < N_ l → iteratedDeriv r (blaschkeArg σ) (ξ l) = 0) ∧
      iteratedDeriv (N_ l) (blaschkeArg σ) (ξ l) ≠ 0 := fun l ↦
    ⟨three_le_blaschkeOrderAt_of_deriv2_eq_zero hσ hne (hξ_mem l).2,
      fun r hr2 hr ↦ iteratedDeriv_eq_zero_of_lt_blaschkeOrderAt hr2 hr,
      iteratedDeriv_blaschkeOrderAt_ne_zero hσ hne (ξ l)⟩
  have harg_cont : Continuous (blaschkeArg σ) :=
    continuous_iff_continuousAt.mpr fun θ ↦ (hasDerivAt_blaschkeArg hσ θ).continuousAt
  exact ⟨S.card, hs, ξ, N_, e.strictMono, fun l ↦ (hξ_mem l).1, hrange.symm, hN_spec,
    blaschkeMaxOrder_eq_sup_zeros hσ hne harg_cont
      (fun θ ↦ (exp_I_blaschkeArg_eq hσ θ).symm) hrange.symm hN_spec⟩

/-- Rotating the zero tuple leaves `blaschkeMaxOrder σ` invariant. -/
theorem blaschkeMaxOrder_rotateZeros (α : ℝ) {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) (hne : ∃ j, σ j ≠ 0) :
    blaschkeMaxOrder (rotateZeros α σ) = blaschkeMaxOrder σ := by
  have hσ' := rotateZeros_mem_ball α hσ
  have hne' : ∃ j, rotateZeros α σ j ≠ 0 := by
    obtain ⟨j, hj⟩ := hne
    exact ⟨j, mul_ne_zero (Complex.exp_ne_zero _) hj⟩
  apply le_antisymm
  · obtain ⟨ξ, _, hξ⟩ := exists_blaschkeOrderAt_eq_blaschkeMaxOrder hσ' hne'
    rw [← hξ, blaschkeOrderAt_rotateZeros α hσ]
    exact blaschkeOrderAt_le_blaschkeMaxOrder hσ hne (ξ + α)
  · obtain ⟨ξ, _, hξ⟩ := exists_blaschkeOrderAt_eq_blaschkeMaxOrder hσ hne
    rw [← hξ, ← (by rw [blaschkeOrderAt_rotateZeros α hσ, sub_add_cancel] :
      blaschkeOrderAt (rotateZeros α σ) (ξ - α) = blaschkeOrderAt σ ξ)]
    exact blaschkeOrderAt_le_blaschkeMaxOrder hσ' hne' (ξ - α)

/-- There exists a rotation angle $\alpha \in \mathbb{R}$ for which $\psi''$ does not vanish at
$0$, so every zero of $\psi''$ on $[0, 2\pi)$ lies strictly in $(0, 2\pi)$. -/
theorem exists_rotateZeros_deriv2_zero_ne_zero {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) (hne : ∃ j, σ j ≠ 0) :
    ∃ α : ℝ, iteratedDeriv 2 (blaschkeArg (rotateZeros α σ)) 0 ≠ 0 := by
  obtain ⟨α, hα⟩ := not_forall_iteratedDeriv_two_eq_zero hσ hne
  refine ⟨α, ?_⟩
  rw [iteratedDeriv_succ_blaschkeArg (rotateZeros_mem_ball α hσ) 1, iteratedDeriv_one,
    show blaschkeArgDeriv (rotateZeros α σ) = fun t ↦ blaschkeArgDeriv σ (t + α) from
      funext (blaschkeArgDeriv_rotateZeros α σ),
    deriv_comp_add_const, zero_add]
  rwa [iteratedDeriv_succ_blaschkeArg hσ 1, iteratedDeriv_one] at hα

end Papers.arxiv_2401_17520
