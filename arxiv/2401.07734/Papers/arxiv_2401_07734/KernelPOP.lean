module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Didier Henrion, Alessandro Rudi, "Solving
   Moment and Polynomial Optimization Problems on Sobolev Spaces", arXiv:2401.07734v3,
   https://arxiv.org/abs/2401.07734, DOI: https://doi.org/10.1137/24m163133x. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07734.TorusSobolev
public import PaperLib.Analysis.ReproducingKernel.Representer
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Kernel Sobolev POP, Reproducing Kernel Structure, and Representer Theorems

Formalization of Section 5.3 (reproducing kernel Hilbert space structure of `H^m(Tⁿ; ℝ)` for
`m > n / 2`, Theorem 3 covering point-evaluation and generalized kernel Sobolev POPs, the
continuous bounded-below extension to general RKHSs, and Example 5.3.1) of Henrion–Rudi,
`arXiv:2401.07734v3`, under standard Lean axioms.

## Main declarations

* Reproducing kernel & pointwise evaluation (`n < 2 * m`): `summable_inv_sobolevWeight`,
  `sobolevKernelSection`, `sobolevKernel`, `sobolevKernel_eq_tsum_cos`, `sobolevKernel_symm`,
  `sobolevKernel_diag_pos`, `evalTorusReal`, `evalTorusReal_eq_periodicBox_eval_re`,
  `periodicBox_eval_im_eq_zero`, `continuous_evalTorusReal`, `evalTorusReal_periodic`.
* Dedicated RKHS carrier: `SobolevRKHS`, `toTorusSobolevRealₗᵢ`, `scalarKer_sobolevRKHS`,
  `kernel_sobolevRKHS_one`.
* Theorem 3 (`\eqref{kpop}`, `\eqref{fdpop}`, `\eqref{gkpop}`): `kernelPOP_range_eq`,
  `kernelPOP_sInf_eq`, `kernelPOP_exists_minimizer_iff`, `kernelPOP_minimizer_synthesis`,
  `kernelPOP_minimizer_projection`, `kernelPOP_regularized_rep`, `genKernelPOP_range_eq`,
  `genKernelPOP_sInf_eq`, `genKernelPOP_exists_minimizer_iff`, `genKernelPOP_minimizer_synthesis`,
  `genKernelPOP_minimizer_projection`, `dualRepr`, `dualKernelPOP_range_eq`,
  `dualKernelPOP_sInf_eq`, `dualKernelPOP_exists_minimizer_iff`,
  `dualKernelPOP_minimizer_synthesis`.
* General RKHS extension remark: `rkhs_boundedBelow_sInf_eq`, `rkhs_general_exists_minimizer_iff`,
  `rkhs_general_minimizer_synthesis`, `rkhs_continuous_bddBelow_equiv`.
* Example 5.3.1: `exampleKernelPoly`, `exampleKernelPOP_sInf_eq_zero`,
  `exampleKernelPOP_fd_minimizer_iff`, `exampleKernelMinimizerPos`, `exampleKernelMinimizerNeg`,
  `isMinOn_exampleKernelMinimizerPos`, `isMinOn_exampleKernelMinimizerNeg`.

## Source correspondence

* Section 5.3: `sobolevKernelSection`, `sobolevKernel`,
  `evalTorusReal`, `SobolevRKHS`.
* Theorem 3: `kernelPOP_*`, `genKernelPOP_*`, `dualKernelPOP_*`.
* General RKHS remark (paragraph after Theorem 3): `rkhs_boundedBelow_sInf_eq`,
  `rkhs_general_exists_minimizer_iff`, `rkhs_general_minimizer_synthesis`,
  `rkhs_continuous_bddBelow_equiv`.
* Example: `exampleKernelPoly`, `exampleKernelPOP_*`,
  `exampleKernelMinimizerPos`, `exampleKernelMinimizerNeg`.

## Formalization Notes

* In `\eqref{fdpop}`, the last argument writes `c_n` in place of `c_l`, and in `\eqref{gkpop}`
  the sum `f^* = \sum_{i=1}^l w^*_j g_j` writes `i` in place of `j`; both are benign notational
  typos corrected to `Fin l` indexing below.
-/

public section

noncomputable section

open Complex Filter Topology
open scoped InnerProductSpace RKHS

namespace Papers.arxiv_2401_07734

/-! ### 1. Supercritical Reproducing Kernel and Pointwise Evaluation on `TorusSobolevReal` -/

section ReproducingKernel

private theorem half_lt_of_lt_two_mul {n m : ℕ} (hm : n < 2 * m) : (n : ℝ) / 2 < (m : ℝ) := by
  have hm' : (n : ℝ) < 2 * (m : ℝ) := by exact_mod_cast hm
  linarith

private theorem real_inner_torusSobolevReal {n m : ℕ} (f g : TorusSobolevReal n m) :
    ⟪f, g⟫_ℝ = (⟪(f : TorusSobolev n m), (g : TorusSobolev n m)⟫_ℂ).re := by
  have hR := norm_add_sq_real f g
  have hC := norm_add_sq (𝕜 := ℂ) (f : TorusSobolev n m) (g : TorusSobolev n m)
  simp only [RCLike.re_to_complex] at hC
  have h1 : ‖f + g‖ = ‖(f : TorusSobolev n m) + (g : TorusSobolev n m)‖ := rfl
  have h2 : ‖f‖ = ‖(f : TorusSobolev n m)‖ := rfl
  have h3 : ‖g‖ = ‖(g : TorusSobolev n m)‖ := rfl
  rw [h1, h2, h3] at hR; linarith

/-- For `n < 2 * m` (`m > n / 2`), the inverse Fourier Sobolev weights `w_a⁻¹` are summable. -/
theorem summable_inv_sobolevWeight {n m : ℕ} (hm : n < 2 * m) :
    Summable fun a : Fin n → ℤ ↦ (sobolevWeight n m a)⁻¹ := by
  refine (PeriodicBox.summable_inv_one_add_freqSq_rpow (fun _ : Fin n ↦ 2 * Real.pi)
    (s := (m : ℝ)) (half_lt_of_lt_two_mul hm)).congr fun a ↦ ?_
  have hfreq (i : Fin n) : PeriodicBox.freq (fun _ : Fin n ↦ 2 * Real.pi) a i = (a i : ℝ) := by
    rw [PeriodicBox.freq_of_pos (by positivity)]
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [hpi]
  have hbase : 1 + PeriodicBox.freqSq (fun _ : Fin n ↦ 2 * Real.pi) a =
      1 + ∑ i : Fin n, (a i : ℝ) ^ 2 := by rw [PeriodicBox.freqSq_def]; simp_rw [hfreq]
  have hnn : (0 : ℝ) ≤ 1 + ∑ i : Fin n, (a i : ℝ) ^ 2 := by positivity
  rw [hbase, Real.rpow_neg hnn, Real.rpow_natCast, sobolevWeight_def]

private theorem norm_exp_neg_two_pi_I_sum {n : ℕ} (a : Fin n → ℤ) (x : Fin n → ℝ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin n, (a i : ℂ) * (x i : ℂ))‖ = 1 := by
  have h : -2 * (Real.pi : ℂ) * Complex.I * ∑ i : Fin n, (a i : ℂ) * (x i : ℂ) =
      ((-2 * Real.pi * ∑ i : Fin n, (a i : ℝ) * x i : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private theorem starRingEnd_exp_neg_two_pi_I_sum {n : ℕ} (a : Fin n → ℤ) (x : Fin n → ℝ) :
    starRingEnd ℂ
        (Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin n, (a i : ℂ) * (x i : ℂ))) =
      PeriodicBox.boxChar (0 : Fin n → ℝ) (fun _ ↦ 1) a x := by
  rw [← Complex.exp_conj, PeriodicBox.boxChar_def]; congr 1
  have hfreq (i : Fin n) :
      PeriodicBox.freq (fun _ : Fin n ↦ (1 : ℝ)) a i = 2 * Real.pi * (a i : ℝ) := by
    rw [PeriodicBox.freq_of_pos zero_lt_one, div_one]
  simp only [Pi.zero_apply, sub_zero, hfreq, map_mul, map_neg, map_ofNat, Complex.conj_ofReal,
    Complex.conj_I, map_sum, map_intCast, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_intCast, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem exp_neg_two_pi_I_sum_neg {n : ℕ} (a : Fin n → ℤ) (x : Fin n → ℝ) :
    Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin n, ((-a) i : ℂ) * (x i : ℂ)) =
      starRingEnd ℂ
        (Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin n, (a i : ℂ) * (x i : ℂ))) := by
  rw [← Complex.exp_conj]; congr 1
  simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, map_mul, map_neg,
    map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_sum, map_intCast]; ring

private def sobolevKernelSectionComplex (n m : ℕ) (hm : n < 2 * m) (x : Fin n → ℝ) :
    TorusSobolev n m where
  coeff a := (sobolevWeight n m a : ℂ)⁻¹ *
    Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin n, (a i : ℂ) * (x i : ℂ))
  memℓp := by
    rw [memℓp_gen_iff (by norm_num)]
    refine (summable_inv_sobolevWeight hm).congr fun a ↦ ?_
    have hw : 0 < sobolevWeight n m a := sobolevWeight_pos n m a
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, norm_mul, norm_inv,
      Complex.norm_real, norm_sqrt_sobolevWeight, norm_exp_neg_two_pi_I_sum, mul_one,
      Real.norm_of_nonneg hw.le]
    rw [mul_pow, Real.sq_sqrt hw.le, inv_pow, sq]; field_simp [hw.ne']

/-- The reproducing kernel section `k(·, x) ∈ H^m(Tⁿ; ℝ)` for `n < 2 * m`, with Fourier
coefficients `w_a⁻¹ * exp(-2πi ⟨a, x⟩)`. -/
def sobolevKernelSection (n m : ℕ) (hm : n < 2 * m) (x : Fin n → ℝ) : TorusSobolevReal n m :=
  ⟨sobolevKernelSectionComplex n m hm x, (mem_torusSobolevRealSubmodule_iff n m _).2 fun a ↦ by
    change (sobolevWeight n m (-a) : ℂ)⁻¹ *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin n, ((-a) i : ℂ) * (x i : ℂ)) =
      star ((sobolevWeight n m a : ℂ)⁻¹ *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin n, (a i : ℂ) * (x i : ℂ)))
    rw [sobolevWeight_neg, exp_neg_two_pi_I_sum_neg, star_def, map_mul, map_inv₀,
      Complex.conj_ofReal]⟩

@[simp] theorem sobolevKernelSection_coeff (n m : ℕ) (hm : n < 2 * m) (x : Fin n → ℝ)
    (a : Fin n → ℤ) :
    ((sobolevKernelSection n m hm x : TorusSobolev n m)).coeff a =
      (sobolevWeight n m a : ℂ)⁻¹ *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin n, (a i : ℂ) * (x i : ℂ)) := by rfl

/-- The reproducing kernel section `x ↦ k(·, x)` is `ℤⁿ`-periodic. -/
theorem sobolevKernelSection_periodic (n m : ℕ) (hm : n < 2 * m) (x : Fin n → ℝ)
    (k : Fin n → ℤ) :
    sobolevKernelSection n m hm (fun i ↦ x i + (k i : ℝ)) = sobolevKernelSection n m hm x := by
  apply Subtype.ext; ext a; simp only [sobolevKernelSection_coeff]; congr 1
  have hsum :
      -2 * (Real.pi : ℂ) * Complex.I *
          ∑ i : Fin n, (a i : ℂ) * ((x i + (k i : ℝ) : ℝ) : ℂ) =
        (-2 * (Real.pi : ℂ) * Complex.I * ∑ i : Fin n, (a i : ℂ) * (x i : ℂ)) +
          (((-(∑ i : Fin n, a i * k i) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
    push_cast
    simp only [mul_add, Finset.sum_add_distrib]
    ring
  rw [hsum, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The reproducing kernel `k(x, y) = ⟨k(·, x), k(·, y)⟩_{H^m(Tⁿ)}` on `TorusSobolevReal n m`. -/
def sobolevKernel (n m : ℕ) (hm : n < 2 * m) (x y : Fin n → ℝ) : ℝ :=
  ⟪sobolevKernelSection n m hm x, sobolevKernelSection n m hm y⟫_ℝ

theorem sobolevKernel_def (n m : ℕ) (hm : n < 2 * m) (x y : Fin n → ℝ) :
    sobolevKernel n m hm x y =
      ⟪sobolevKernelSection n m hm x, sobolevKernelSection n m hm y⟫_ℝ := by rfl

/-- Symmetry of the Sobolev reproducing kernel: `k(x, y) = k(y, x)`. -/
theorem sobolevKernel_symm (n m : ℕ) (hm : n < 2 * m) (x y : Fin n → ℝ) :
    sobolevKernel n m hm x y = sobolevKernel n m hm y x := real_inner_comm _ _

/-- Closed-form Fourier cosine series for the periodic Sobolev reproducing kernel. -/
theorem sobolevKernel_eq_tsum_cos (n m : ℕ) (hm : n < 2 * m) (x y : Fin n → ℝ) :
    sobolevKernel n m hm x y =
      ∑' a : Fin n → ℤ, (sobolevWeight n m a)⁻¹ *
        Real.cos (2 * Real.pi * ∑ i : Fin n, (a i : ℝ) * (x i - y i)) := by
  rw [sobolevKernel_def, real_inner_torusSobolevReal]
  have hre := Complex.reCLM.hasSum <| hasSum_inner
    (sobolevKernelSection n m hm x : TorusSobolev n m)
    (sobolevKernelSection n m hm y : TorusSobolev n m)
  rw [← Complex.reCLM_apply, ← hre.tsum_eq]
  refine tsum_congr fun a ↦ ?_
  have hw : (sobolevWeight n m a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sobolevWeight_pos n m a).ne'
  simp only [Complex.reCLM_apply, sobolevKernelSection_coeff, map_mul, map_inv₀,
    Complex.conj_ofReal]
  rw [← Complex.exp_conj]
  have hexp :
      starRingEnd ℂ (-2 * Real.pi * Complex.I * ∑ i : Fin n, (a i : ℂ) * (x i : ℂ)) +
          (-2 * Real.pi * Complex.I * ∑ i : Fin n, (a i : ℂ) * (y i : ℂ)) =
        ((2 * Real.pi * ∑ i : Fin n, (a i : ℝ) * (x i - y i) : ℝ) : ℂ) * Complex.I := by
    simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_sum,
      map_intCast, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum,
      Complex.ofReal_intCast, Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib]
    ring
  have hterm :
      (sobolevWeight n m a : ℂ) *
          ((sobolevWeight n m a : ℂ)⁻¹ *
            Complex.exp
              (starRingEnd ℂ (-2 * Real.pi * Complex.I * ∑ i : Fin n, (a i : ℂ) * (x i : ℂ)))) *
          ((sobolevWeight n m a : ℂ)⁻¹ *
            Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin n, (a i : ℂ) * (y i : ℂ))) =
        ((sobolevWeight n m a)⁻¹ : ℝ) *
          Complex.exp
            (((2 * Real.pi * ∑ i : Fin n, (a i : ℝ) * (x i - y i) : ℝ) : ℂ) * Complex.I) := by
    rw [← hexp, Complex.exp_add]; push_cast
    linear_combination (sobolevWeight n m a : ℂ)⁻¹ *
      Complex.exp
        (starRingEnd ℂ (-2 * Real.pi * Complex.I * ∑ i : Fin n, (a i : ℂ) * (x i : ℂ))) *
      Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin n, (a i : ℂ) * (y i : ℂ)) *
      mul_inv_cancel₀ hw
  rw [hterm, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- Diagonal formula `k(x, x) = ∑' a, w_a⁻¹`. -/
theorem sobolevKernel_diag (n m : ℕ) (hm : n < 2 * m) (x : Fin n → ℝ) :
    sobolevKernel n m hm x x = ∑' a : Fin n → ℤ, (sobolevWeight n m a)⁻¹ := by
  rw [sobolevKernel_eq_tsum_cos]; simp

/-- The diagonal kernel value satisfies `1 ≤ k(x, x)`. -/
theorem one_le_sobolevKernel_diag (n m : ℕ) (hm : n < 2 * m) (x : Fin n → ℝ) :
    1 ≤ sobolevKernel n m hm x x := by
  rw [sobolevKernel_diag]
  simpa using (summable_inv_sobolevWeight hm).le_tsum (0 : Fin n → ℤ)
    (fun a _ ↦ inv_nonneg.2 (sobolevWeight_nonneg n m a))

/-- Strict positivity of the Sobolev reproducing kernel on the diagonal: `0 < k(x, x)`. -/
theorem sobolevKernel_diag_pos (n m : ℕ) (hm : n < 2 * m) (x : Fin n → ℝ) :
    0 < sobolevKernel n m hm x x := zero_lt_one.trans_le (one_le_sobolevKernel_diag n m hm x)

/-- Left `ℤⁿ`-periodicity of `sobolevKernel`. -/
theorem sobolevKernel_periodic_left (n m : ℕ) (hm : n < 2 * m) (x y : Fin n → ℝ)
    (k : Fin n → ℤ) :
    sobolevKernel n m hm (fun i ↦ x i + (k i : ℝ)) y = sobolevKernel n m hm x y := by
  rw [sobolevKernel_def, sobolevKernelSection_periodic, sobolevKernel_def]

/-- Right `ℤⁿ`-periodicity of `sobolevKernel`. -/
theorem sobolevKernel_periodic_right (n m : ℕ) (hm : n < 2 * m) (x y : Fin n → ℝ)
    (k : Fin n → ℤ) :
    sobolevKernel n m hm x (fun i ↦ y i + (k i : ℝ)) = sobolevKernel n m hm x y := by
  rw [sobolevKernel_def, sobolevKernelSection_periodic, sobolevKernel_def]

/-- Pointwise evaluation `f(x) = ⟨k(·, x), f⟩_{H^m(Tⁿ)}` on `TorusSobolevReal n m`. -/
def evalTorusReal (n m : ℕ) (hm : n < 2 * m) (f : TorusSobolevReal n m) (x : Fin n → ℝ) : ℝ :=
  ⟪sobolevKernelSection n m hm x, f⟫_ℝ

theorem evalTorusReal_def (n m : ℕ) (hm : n < 2 * m) (f : TorusSobolevReal n m) (x : Fin n → ℝ) :
    evalTorusReal n m hm f x = ⟪sobolevKernelSection n m hm x, f⟫_ℝ := by rfl

@[simp] theorem evalTorusReal_kernelSection (n m : ℕ) (hm : n < 2 * m) (x y : Fin n → ℝ) :
    evalTorusReal n m hm (sobolevKernelSection n m hm y) x = sobolevKernel n m hm x y := by rfl

theorem evalTorusReal_eq_inner_right (n m : ℕ) (hm : n < 2 * m) (f : TorusSobolevReal n m)
    (x : Fin n → ℝ) : evalTorusReal n m hm f x = ⟪f, sobolevKernelSection n m hm x⟫_ℝ :=
  real_inner_comm _ _

/-- Embedding of `TorusSobolev n m` into `PeriodicBoxSobolev (fun j ↦ 1 - 0) m` matching
`PeriodicBox.eval 0 (fun _ ↦ 1)`. -/
def toUnitPeriodicBox (n m : ℕ) (f : TorusSobolev n m) :
    PeriodicBox.PeriodicBoxSobolev (fun j : Fin n ↦ (1 : ℝ) - (0 : Fin n → ℝ) j) (m : ℝ) :=
  (show (fun _ : Fin n ↦ (1 : ℝ)) = fun j : Fin n ↦ (1 : ℝ) - (0 : Fin n → ℝ) j from
    funext fun _ ↦ (sub_zero (1 : ℝ)).symm) ▸ toPeriodicBoxSobolevEquiv n m f

@[simp] theorem toUnitPeriodicBox_coeff (n m : ℕ) (f : TorusSobolev n m) (a : Fin n → ℤ) :
    (toUnitPeriodicBox n m f).coeff a = f.coeff a := by
  have h : ∀ (L : Fin n → ℝ) (hL : (fun _ : Fin n ↦ (1 : ℝ)) = L)
      (u : PeriodicBox.PeriodicBoxSobolev (fun _ : Fin n ↦ (1 : ℝ)) (m : ℝ)),
      (hL ▸ u : PeriodicBox.PeriodicBoxSobolev L (m : ℝ)).coeff a = u.coeff a := by
    intro L hL u; subst hL; rfl
  rw [toUnitPeriodicBox, h, toPeriodicBoxSobolevEquiv_coeff]

private theorem periodicBox_conj_toUnitPeriodicBox (n m : ℕ) (f : TorusSobolevReal n m) :
    PeriodicBox.conj (toUnitPeriodicBox n m (f : TorusSobolev n m)) =
      toUnitPeriodicBox n m (f : TorusSobolev n m) := by
  ext a; rw [PeriodicBox.conj_coeff, toUnitPeriodicBox_coeff, toUnitPeriodicBox_coeff,
    TorusSobolevReal.coeff_neg_eq_star, star_def, Complex.conj_conj]

/-- For `f ∈ H^m(Tⁿ; ℝ)`, the Fourier synthesis `PeriodicBox.eval` has zero imaginary part. -/
theorem periodicBox_eval_im_eq_zero (n m : ℕ) (f : TorusSobolevReal n m) (x : Fin n → ℝ) :
    (PeriodicBox.eval (0 : Fin n → ℝ) (fun _ ↦ 1)
      (toUnitPeriodicBox n m (f : TorusSobolev n m)) x).im = 0 := by
  have hconj := PeriodicBox.eval_conj (0 : Fin n → ℝ) (fun _ ↦ 1)
    (toUnitPeriodicBox n m (f : TorusSobolev n m)) x
  rw [periodicBox_conj_toUnitPeriodicBox] at hconj
  have him := congrArg Complex.im hconj; simp only [Complex.conj_im] at him; linarith

private theorem complex_inner_kernelSection_eq_periodicBox_eval (n m : ℕ) (hm : n < 2 * m)
    (f : TorusSobolevReal n m) (x : Fin n → ℝ) :
    ⟪(sobolevKernelSection n m hm x : TorusSobolev n m), (f : TorusSobolev n m)⟫_ℂ =
      PeriodicBox.eval (0 : Fin n → ℝ) (fun _ ↦ 1)
        (toUnitPeriodicBox n m (f : TorusSobolev n m)) x := by
  have hsum := hasSum_inner (sobolevKernelSection n m hm x : TorusSobolev n m)
    (f : TorusSobolev n m)
  rw [PeriodicBox.eval_def, ← hsum.tsum_eq]
  refine tsum_congr fun a ↦ ?_
  have hw : (sobolevWeight n m a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sobolevWeight_pos n m a).ne'
  rw [sobolevKernelSection_coeff, map_mul, map_inv₀, Complex.conj_ofReal,
    starRingEnd_exp_neg_two_pi_I_sum, toUnitPeriodicBox_coeff]
  linear_combination
    PeriodicBox.boxChar (0 : Fin n → ℝ) (fun _ ↦ 1) a x * (f : TorusSobolev n m).coeff a *
      mul_inv_cancel₀ hw

/-- `evalTorusReal` agrees with the real part of `PeriodicBox.eval` on `[0, 1]ⁿ`. -/
theorem evalTorusReal_eq_periodicBox_eval_re (n m : ℕ) (hm : n < 2 * m)
    (f : TorusSobolevReal n m) (x : Fin n → ℝ) :
    evalTorusReal n m hm f x =
      (PeriodicBox.eval (0 : Fin n → ℝ) (fun _ ↦ 1)
        (toUnitPeriodicBox n m (f : TorusSobolev n m)) x).re := by
  rw [evalTorusReal_def, real_inner_torusSobolevReal,
    complex_inner_kernelSection_eq_periodicBox_eval]

/-- Coerced to `ℂ`, `evalTorusReal` equals `PeriodicBox.eval` on `[0, 1]ⁿ`. -/
theorem ofReal_evalTorusReal_eq_periodicBox_eval (n m : ℕ) (hm : n < 2 * m)
    (f : TorusSobolevReal n m) (x : Fin n → ℝ) :
    (evalTorusReal n m hm f x : ℂ) =
      PeriodicBox.eval (0 : Fin n → ℝ) (fun _ ↦ 1)
        (toUnitPeriodicBox n m (f : TorusSobolev n m)) x :=
  Complex.ext (by simp [evalTorusReal_eq_periodicBox_eval_re])
    (by simp [periodicBox_eval_im_eq_zero])

/-- Continuity of `x ↦ evalTorusReal n m hm f x` for `n < 2 * m`. -/
theorem continuous_evalTorusReal (n m : ℕ) (hm : n < 2 * m) (f : TorusSobolevReal n m) :
    Continuous (evalTorusReal n m hm f) := by
  have heq : evalTorusReal n m hm f = fun x ↦
      (PeriodicBox.eval (0 : Fin n → ℝ) (fun _ ↦ 1)
        (toUnitPeriodicBox n m (f : TorusSobolev n m)) x).re :=
    funext fun x ↦ evalTorusReal_eq_periodicBox_eval_re n m hm f x
  rw [heq]
  exact Complex.continuous_re.comp
    (PeriodicBox.continuous_eval (0 : Fin n → ℝ) (fun _ ↦ 1) (half_lt_of_lt_two_mul hm) _)

/-- `ℤⁿ`-periodicity of `x ↦ evalTorusReal n m hm f x`. -/
theorem evalTorusReal_periodic (n m : ℕ) (hm : n < 2 * m) (f : TorusSobolevReal n m)
    (x : Fin n → ℝ) (k : Fin n → ℤ) :
    evalTorusReal n m hm f (fun i ↦ x i + (k i : ℝ)) = evalTorusReal n m hm f x := by
  rw [evalTorusReal_def, sobolevKernelSection_periodic, evalTorusReal_def]

/-- Pointwise evaluation determines `f ∈ TorusSobolevReal n m` uniquely when `n < 2 * m`. -/
theorem evalTorusReal_injective (n m : ℕ) (hm : n < 2 * m) :
    Function.Injective (evalTorusReal n m hm) := by
  intro f g hfg
  have heval :
      PeriodicBox.eval (0 : Fin n → ℝ) (fun _ ↦ 1)
          (toUnitPeriodicBox n m (f : TorusSobolev n m)) =
        PeriodicBox.eval (0 : Fin n → ℝ) (fun _ ↦ 1)
          (toUnitPeriodicBox n m (g : TorusSobolev n m)) := funext fun x ↦ by
    rw [← ofReal_evalTorusReal_eq_periodicBox_eval n m hm f x,
      ← ofReal_evalTorusReal_eq_periodicBox_eval n m hm g x, congrFun hfg x]
  have hu := PeriodicBox.eval_injective (0 : Fin n → ℝ) (fun _ ↦ 1)
    (fun _ ↦ zero_lt_one) (half_lt_of_lt_two_mul hm) heval
  apply Subtype.ext; ext a
  simpa only [toUnitPeriodicBox_coeff] using congrArg (fun u ↦ u.coeff a) hu

end ReproducingKernel

/-! ### 2. Dedicated `SobolevRKHS` Carrier and Mathlib `RKHS` Instance -/

/-- Dedicated RKHS carrier isometric to `TorusSobolevReal n m` (`n < 2 * m`), carrying Mathlib's
`RKHS ℝ (SobolevRKHS n m) (Fin n → ℝ) ℝ` instance without putting `FunLike` on `Subtype`. -/
@[ext]
structure SobolevRKHS (n m : ℕ) [Fact (n < 2 * m)] where
  /-- Underlying real-valued periodic Sobolev function in `H^m(Tⁿ; ℝ)`. -/
  toSobolev : TorusSobolevReal n m

section SobolevRKHSInstance

variable {n m : ℕ} [Fact (n < 2 * m)]

theorem SobolevRKHS.toSobolev_injective :
    Function.Injective (SobolevRKHS.toSobolev (n := n) (m := m)) := fun _ _ ↦ SobolevRKHS.ext

instance : Zero (SobolevRKHS n m) := ⟨⟨0⟩⟩
instance : Add (SobolevRKHS n m) := ⟨fun f g ↦ ⟨f.toSobolev + g.toSobolev⟩⟩
instance : Neg (SobolevRKHS n m) := ⟨fun f ↦ ⟨-f.toSobolev⟩⟩
instance : Sub (SobolevRKHS n m) := ⟨fun f g ↦ ⟨f.toSobolev - g.toSobolev⟩⟩
instance : SMul ℝ (SobolevRKHS n m) := ⟨fun r f ↦ ⟨r • f.toSobolev⟩⟩
instance : SMul ℕ (SobolevRKHS n m) := ⟨fun k f ↦ ⟨k • f.toSobolev⟩⟩
instance : SMul ℤ (SobolevRKHS n m) := ⟨fun k f ↦ ⟨k • f.toSobolev⟩⟩

@[simp] theorem SobolevRKHS.zero_toSobolev : (0 : SobolevRKHS n m).toSobolev = 0 := by rfl
@[simp] theorem SobolevRKHS.add_toSobolev (f g : SobolevRKHS n m) :
    (f + g).toSobolev = f.toSobolev + g.toSobolev := by rfl
@[simp] theorem SobolevRKHS.neg_toSobolev (f : SobolevRKHS n m) :
    (-f).toSobolev = -f.toSobolev := by rfl
@[simp] theorem SobolevRKHS.sub_toSobolev (f g : SobolevRKHS n m) :
    (f - g).toSobolev = f.toSobolev - g.toSobolev := by rfl
@[simp] theorem SobolevRKHS.smul_toSobolev (r : ℝ) (f : SobolevRKHS n m) :
    (r • f).toSobolev = r • f.toSobolev := by rfl

instance : AddCommGroup (SobolevRKHS n m) :=
  SobolevRKHS.toSobolev_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance : Module ℝ (SobolevRKHS n m) :=
  SobolevRKHS.toSobolev_injective.module ℝ ⟨⟨SobolevRKHS.toSobolev, rfl⟩, fun _ _ ↦ rfl⟩
    fun _ _ ↦ rfl

/-- Canonical `ℝ`-linear equivalence `SobolevRKHS n m ≃ₗ[ℝ] TorusSobolevReal n m`. -/
def toTorusSobolevRealEquiv : SobolevRKHS n m ≃ₗ[ℝ] TorusSobolevReal n m where
  toFun := SobolevRKHS.toSobolev
  invFun := SobolevRKHS.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : NormedAddCommGroup (SobolevRKHS n m) :=
  NormedAddCommGroup.induced _ _
    (toTorusSobolevRealEquiv (n := n) (m := m))
    (toTorusSobolevRealEquiv (n := n) (m := m)).injective
instance : NormedSpace ℝ (SobolevRKHS n m) :=
  NormedSpace.induced ℝ _ _ (toTorusSobolevRealEquiv (n := n) (m := m))
instance : InnerProductSpace ℝ (SobolevRKHS n m) :=
  InnerProductSpace.induced (toTorusSobolevRealEquiv (n := n) (m := m))

/-- Canonical `ℝ`-linear isometry equivalence `SobolevRKHS n m ≃ₗᵢ[ℝ] TorusSobolevReal n m`. -/
def toTorusSobolevRealₗᵢ : SobolevRKHS n m ≃ₗᵢ[ℝ] TorusSobolevReal n m :=
  { toTorusSobolevRealEquiv with norm_map' := fun _ ↦ rfl }

@[simp] theorem toTorusSobolevRealₗᵢ_apply (f : SobolevRKHS n m) :
    toTorusSobolevRealₗᵢ f = f.toSobolev := by rfl
@[simp] theorem toTorusSobolevRealₗᵢ_symm_toSobolev (f : TorusSobolevReal n m) :
    ((toTorusSobolevRealₗᵢ (n := n) (m := m)).symm f).toSobolev = f := by rfl
theorem norm_toTorusSobolevRealₗᵢ (f : SobolevRKHS n m) : ‖toTorusSobolevRealₗᵢ f‖ = ‖f‖ := by rfl
theorem inner_toTorusSobolevRealₗᵢ (f g : SobolevRKHS n m) :
    ⟪toTorusSobolevRealₗᵢ f, toTorusSobolevRealₗᵢ g⟫_ℝ = ⟪f, g⟫_ℝ := by rfl

instance : CompleteSpace (SobolevRKHS n m) :=
  (toTorusSobolevRealₗᵢ (n := n) (m := m)).toIsometryEquiv.completeSpace_iff.2 inferInstance

instance : RKHS ℝ (SobolevRKHS n m) (Fin n → ℝ) ℝ where
  coeCLM :=
    { toFun := fun f x ↦ evalTorusReal n m Fact.out f.toSobolev x
      map_add' := fun f g ↦ funext fun x ↦ by
        simp only [evalTorusReal_def, SobolevRKHS.add_toSobolev, inner_add_right, Pi.add_apply]
      map_smul' := fun r f ↦ funext fun x ↦ by
        simp only [evalTorusReal_def, SobolevRKHS.smul_toSobolev, inner_smul_right,
          RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
      cont := continuous_pi fun x ↦ by
        have h : (fun f : SobolevRKHS n m ↦ evalTorusReal n m Fact.out f.toSobolev x) =
            fun f ↦ ⟪sobolevKernelSection n m Fact.out x, toTorusSobolevRealₗᵢ f⟫_ℝ :=
          funext fun _ ↦ rfl
        rw [h]
        exact (innerSL ℝ (sobolevKernelSection n m Fact.out x)).continuous.comp
          (toTorusSobolevRealₗᵢ (n := n) (m := m)).continuous }
  coeCLM_injective := fun _ _ hfg ↦ SobolevRKHS.ext (evalTorusReal_injective n m Fact.out hfg)

@[simp] theorem sobolevRKHS_apply (f : SobolevRKHS n m) (x : Fin n → ℝ) :
    f x = evalTorusReal n m Fact.out f.toSobolev x := by rfl

/-- Identification of `RKHS.scalarKer (SobolevRKHS n m) x` with `sobolevKernelSection`. -/
theorem scalarKer_sobolevRKHS (x : Fin n → ℝ) :
    RKHS.scalarKer (SobolevRKHS n m) x =
      (toTorusSobolevRealₗᵢ (n := n) (m := m)).symm (sobolevKernelSection n m Fact.out x) := by
  apply ext_inner_right ℝ; intro f
  rw [RKHS.inner_scalarKer_left, sobolevRKHS_apply, evalTorusReal_def,
    ← inner_toTorusSobolevRealₗᵢ, LinearIsometryEquiv.apply_symm_apply, toTorusSobolevRealₗᵢ_apply]

/-- Identification of `RKHS.kernel (SobolevRKHS n m) x y 1` with `sobolevKernel`. -/
theorem kernel_sobolevRKHS_one (x y : Fin n → ℝ) :
    RKHS.kernel (SobolevRKHS n m) x y 1 = sobolevKernel n m Fact.out x y := by
  rw [← RKHS.inner_scalarKer_scalarKer, scalarKer_sobolevRKHS, scalarKer_sobolevRKHS,
    (toTorusSobolevRealₗᵢ (n := n) (m := m)).symm.inner_map_map]
  rfl

end SobolevRKHSInstance

/-! ### 3. Theorem 3: Kernel Sobolev POP and Generalized Kernel Sobolev POP -/

section Theorem3

/-- **Theorem 3, Part 1 (range equality, `\eqref{kpop}` $\iff$ `\eqref{fdpop}`)**:
the objective range over `H^m(Tⁿ; ℝ)` equals the finite-dimensional kernel-Gram range over `ℝˡ`. -/
theorem kernelPOP_range_eq {l n m : ℕ} (hm : n < 2 * m) (p : MvPolynomial (Fin l) ℝ)
    (x : Fin l → (Fin n → ℝ)) :
    Set.range (fun f : TorusSobolevReal n m ↦
        MvPolynomial.eval (fun i ↦ evalTorusReal n m hm f (x i)) p) =
      Set.range (fun w : Fin l → ℝ ↦
        MvPolynomial.eval
          (fun i ↦ ∑ j : Fin l, w j * sobolevKernel n m hm (x i) (x j)) p) := by
  let _ : Fact (n < 2 * m) := ⟨hm⟩
  have h := RKHS.range_rkhs_eval_eq (H := SobolevRKHS n m) x (fun t ↦ MvPolynomial.eval t p)
  simp_rw [kernel_sobolevRKHS_one] at h; rw [← h]
  ext y; constructor
  · rintro ⟨f, rfl⟩
    exact ⟨(toTorusSobolevRealₗᵢ (n := n) (m := m)).symm f, by simp [sobolevRKHS_apply]⟩
  · rintro ⟨f, rfl⟩
    exact ⟨f.toSobolev, by simp [sobolevRKHS_apply]⟩

/-- Equivalence of lower boundedness between `\eqref{kpop}` and `\eqref{fdpop}`. -/
theorem kernelPOP_bddBelow_iff {l n m : ℕ} (hm : n < 2 * m) (p : MvPolynomial (Fin l) ℝ)
    (x : Fin l → (Fin n → ℝ)) :
    BddBelow (Set.range fun f : TorusSobolevReal n m ↦
        MvPolynomial.eval (fun i ↦ evalTorusReal n m hm f (x i)) p) ↔
      BddBelow (Set.range fun w : Fin l → ℝ ↦
        MvPolynomial.eval
          (fun i ↦ ∑ j : Fin l, w j * sobolevKernel n m hm (x i) (x j)) p) := by
  rw [kernelPOP_range_eq]

/-- **Theorem 3, Part 1 (equal optimal values)**: `\eqref{kpop}` and `\eqref{fdpop}` have the
same global infimum when bounded below. -/
theorem kernelPOP_sInf_eq {l n m : ℕ} (hm : n < 2 * m) (p : MvPolynomial (Fin l) ℝ)
    (x : Fin l → (Fin n → ℝ))
    (hbdd : BddBelow (Set.range fun f : TorusSobolevReal n m ↦
      MvPolynomial.eval (fun i ↦ evalTorusReal n m hm f (x i)) p)) :
    sInf (Set.range fun f : TorusSobolevReal n m ↦
        MvPolynomial.eval (fun i ↦ evalTorusReal n m hm f (x i)) p) =
      sInf (Set.range fun w : Fin l → ℝ ↦
        MvPolynomial.eval
          (fun i ↦ ∑ j : Fin l, w j * sobolevKernel n m hm (x i) (x j)) p) := by
  simpa only [evalTorusReal_def, sobolevKernel_def] using
    RKHS.sInf_range_evalInner_eq (fun i ↦ sobolevKernelSection n m hm (x i))
      (fun t ↦ MvPolynomial.eval t p) hbdd

/-- **Theorem 3, Part 1 (existence equivalence)**: `\eqref{kpop}` admits a global minimizer iff
`\eqref{fdpop}` admits a global minimizer. -/
theorem kernelPOP_exists_minimizer_iff {l n m : ℕ} (hm : n < 2 * m)
    (p : MvPolynomial (Fin l) ℝ) (x : Fin l → (Fin n → ℝ)) :
    (∃ f : TorusSobolevReal n m,
        IsMinOn (fun f ↦ MvPolynomial.eval (fun i ↦ evalTorusReal n m hm f (x i)) p)
          Set.univ f) ↔
      (∃ w : Fin l → ℝ,
        IsMinOn (fun w ↦ MvPolynomial.eval
          (fun i ↦ ∑ j : Fin l, w j * sobolevKernel n m hm (x i) (x j)) p) Set.univ w) := by
  simpa only [evalTorusReal_def, sobolevKernel_def] using
    RKHS.exists_isMinOn_evalInner_iff (fun i ↦ sobolevKernelSection n m hm (x i))
      (fun t ↦ MvPolynomial.eval t p)

/-- **Theorem 3, Part 1 (minimizer synthesis)**: any minimizer `w*` of `\eqref{fdpop}` yields the
minimizer `f* = ∑ j, w* j • k(·, x_j)` of `\eqref{kpop}`. -/
theorem kernelPOP_minimizer_synthesis {l n m : ℕ} (hm : n < 2 * m)
    {p : MvPolynomial (Fin l) ℝ} {x : Fin l → (Fin n → ℝ)} {w : Fin l → ℝ}
    (hw : IsMinOn (fun w ↦ MvPolynomial.eval
      (fun i ↦ ∑ j : Fin l, w j * sobolevKernel n m hm (x i) (x j)) p) Set.univ w) :
    IsMinOn (fun f : TorusSobolevReal n m ↦
        MvPolynomial.eval (fun i ↦ evalTorusReal n m hm f (x i)) p)
      Set.univ (∑ j : Fin l, w j • sobolevKernelSection n m hm (x j)) := by
  simpa only [evalTorusReal_def, sobolevKernel_def] using
    RKHS.isMinOn_evalInner_sum_smul (𝕜 := ℝ) (g := fun i ↦ sobolevKernelSection n m hm (x i))
      (L := fun t ↦ MvPolynomial.eval t p) hw

/-- Pointwise evaluation formula for a synthesized kernel expansion `∑ j, w j • k(·, x_j)`. -/
theorem evalTorusReal_sum_smul_kernelSection {l n m : ℕ} (hm : n < 2 * m)
    (x : Fin l → (Fin n → ℝ)) (w : Fin l → ℝ) (y : Fin n → ℝ) :
    evalTorusReal n m hm (∑ j : Fin l, w j • sobolevKernelSection n m hm (x j)) y =
      ∑ j : Fin l, w j * sobolevKernel n m hm y (x j) := by
  rw [evalTorusReal_def, inner_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [inner_smul_right, sobolevKernel_def]

/-- **Theorem 3, Part 1 (orthogonal projection)**: any global minimizer `f₀` of `\eqref{kpop}`
projects orthogonally onto a global minimizer in `span {k(·, x_j)}`. -/
theorem kernelPOP_minimizer_projection {l n m : ℕ} (hm : n < 2 * m)
    {p : MvPolynomial (Fin l) ℝ} {x : Fin l → (Fin n → ℝ)} {f₀ : TorusSobolevReal n m}
    (hf₀ : IsMinOn (fun f : TorusSobolevReal n m ↦
      MvPolynomial.eval (fun i ↦ evalTorusReal n m hm f (x i)) p) Set.univ f₀) :
    IsMinOn (fun f : TorusSobolevReal n m ↦
        MvPolynomial.eval (fun i ↦ evalTorusReal n m hm f (x i)) p)
      Set.univ
      ((Submodule.span ℝ (Set.range fun j : Fin l ↦ sobolevKernelSection n m hm (x j)))
        |>.starProjection f₀) := by
  simpa only [evalTorusReal_def] using
    RKHS.isMinOn_evalInner_starProjection (𝕜 := ℝ)
      (g := fun i ↦ sobolevKernelSection n m hm (x i)) (L := fun t ↦ MvPolynomial.eval t p) hf₀

/-- **Regularized Schölkopf–Herbrich–Smola representation corollary**: with a strictly increasing
norm penalty `ψ ‖f‖`, every global minimizer of `\eqref{kpop}` lies in `span {k(·, x_j)}`. -/
theorem kernelPOP_regularized_rep {l n m : ℕ} (hm : n < 2 * m)
    {p : MvPolynomial (Fin l) ℝ} {x : Fin l → (Fin n → ℝ)} {ψ : ℝ → ℝ}
    (hψ : StrictMonoOn ψ (Set.Ici 0)) {f₀ : TorusSobolevReal n m}
    (hf₀ : IsMinOn (fun f : TorusSobolevReal n m ↦
      MvPolynomial.eval (fun i ↦ evalTorusReal n m hm f (x i)) p + ψ ‖f‖) Set.univ f₀) :
    ∃ w : Fin l → ℝ, f₀ = ∑ j : Fin l, w j • sobolevKernelSection n m hm (x j) := by
  let _ : Fact (n < 2 * m) := ⟨hm⟩
  let g₀ : SobolevRKHS n m := (toTorusSobolevRealₗᵢ (n := n) (m := m)).symm f₀
  have hg₀ : IsMinOn
      (fun g : SobolevRKHS n m ↦ MvPolynomial.eval (fun i ↦ g (x i)) p + ψ ‖g‖) Set.univ g₀ := by
    intro g _
    change MvPolynomial.eval (fun i ↦ g₀ (x i)) p + ψ ‖g₀‖ ≤
      MvPolynomial.eval (fun i ↦ g (x i)) p + ψ ‖g‖
    have hn0 : ‖g₀‖ = ‖f₀‖ := by
      rw [← norm_toTorusSobolevRealₗᵢ, toTorusSobolevRealₗᵢ_apply,
        toTorusSobolevRealₗᵢ_symm_toSobolev]
    simp only [sobolevRKHS_apply, g₀, toTorusSobolevRealₗᵢ_symm_toSobolev, hn0,
      ← norm_toTorusSobolevRealₗᵢ, toTorusSobolevRealₗᵢ_apply]
    exact hf₀ (Set.mem_univ g.toSobolev)
  obtain ⟨w, hw⟩ := RKHS.exists_eq_sum_scalarKer_of_isMinOn_rkhs_eval_add
    (L := fun t ↦ MvPolynomial.eval t p) hψ hg₀
  refine ⟨w, ?_⟩
  have hmap := congrArg (toTorusSobolevRealₗᵢ (n := n) (m := m)) hw
  simp only [g₀, LinearIsometryEquiv.apply_symm_apply, map_sum, map_smul,
    scalarKer_sobolevRKHS] at hmap
  exact hmap

/-- **Theorem 3, Part 2 (Generalized Kernel Sobolev POP `\eqref{gkpop}`, range equality)**. -/
theorem genKernelPOP_range_eq {l n m : ℕ} (p : MvPolynomial (Fin l) ℝ)
    (g : Fin l → TorusSobolevReal n m) :
    Set.range (fun f : TorusSobolevReal n m ↦ MvPolynomial.eval (fun i ↦ ⟪g i, f⟫_ℝ) p) =
      Set.range (fun w : Fin l → ℝ ↦
        MvPolynomial.eval (fun i ↦ ∑ j : Fin l, w j * ⟪g i, g j⟫_ℝ) p) :=
  RKHS.range_evalInner_eq g (fun t ↦ MvPolynomial.eval t p)

/-- **Theorem 3, Part 2 (equal optimal values for `\eqref{gkpop}`)**: when bounded below,
`\eqref{gkpop}` and `\eqref{fdpop}` have equal global infima. -/
theorem genKernelPOP_sInf_eq {l n m : ℕ} (p : MvPolynomial (Fin l) ℝ)
    (g : Fin l → TorusSobolevReal n m)
    (hbdd : BddBelow (Set.range fun f : TorusSobolevReal n m ↦
      MvPolynomial.eval (fun i ↦ ⟪g i, f⟫_ℝ) p)) :
    sInf (Set.range fun f : TorusSobolevReal n m ↦ MvPolynomial.eval (fun i ↦ ⟪g i, f⟫_ℝ) p) =
      sInf (Set.range fun w : Fin l → ℝ ↦
        MvPolynomial.eval (fun i ↦ ∑ j : Fin l, w j * ⟪g i, g j⟫_ℝ) p) :=
  RKHS.sInf_range_evalInner_eq g (fun t ↦ MvPolynomial.eval t p) hbdd

/-- **Theorem 3, Part 2 (existence equivalence for `\eqref{gkpop}`)**: `\eqref{gkpop}` admits a
global minimizer iff `\eqref{fdpop}` admits a global minimizer. -/
theorem genKernelPOP_exists_minimizer_iff {l n m : ℕ} (p : MvPolynomial (Fin l) ℝ)
    (g : Fin l → TorusSobolevReal n m) :
    (∃ f : TorusSobolevReal n m,
        IsMinOn (fun f ↦ MvPolynomial.eval (fun i ↦ ⟪g i, f⟫_ℝ) p) Set.univ f) ↔
      (∃ w : Fin l → ℝ,
        IsMinOn (fun w ↦ MvPolynomial.eval (fun i ↦ ∑ j : Fin l, w j * ⟪g i, g j⟫_ℝ) p)
          Set.univ w) :=
  RKHS.exists_isMinOn_evalInner_iff g (fun t ↦ MvPolynomial.eval t p)

/-- **Theorem 3, Part 2 (minimizer synthesis for `\eqref{gkpop}`)**: any global minimizer `w*` of
`\eqref{fdpop}` synthesizes a global minimizer `f* = ∑ j, w* j • g j` of `\eqref{gkpop}`. -/
theorem genKernelPOP_minimizer_synthesis {l n m : ℕ} {p : MvPolynomial (Fin l) ℝ}
    {g : Fin l → TorusSobolevReal n m} {w : Fin l → ℝ}
    (hw : IsMinOn (fun w ↦ MvPolynomial.eval (fun i ↦ ∑ j : Fin l, w j * ⟪g i, g j⟫_ℝ) p)
      Set.univ w) :
    IsMinOn (fun f : TorusSobolevReal n m ↦ MvPolynomial.eval (fun i ↦ ⟪g i, f⟫_ℝ) p)
      Set.univ (∑ j : Fin l, w j • g j) :=
  RKHS.isMinOn_evalInner_sum_smul (𝕜 := ℝ) (g := g) (L := fun t ↦ MvPolynomial.eval t p) hw

/-- **Theorem 3, Part 2 (orthogonal projection for `\eqref{gkpop}`)**: any global minimizer `f₀`
of `\eqref{gkpop}` projects orthogonally onto a global minimizer in `span {g_j}`. -/
theorem genKernelPOP_minimizer_projection {l n m : ℕ} {p : MvPolynomial (Fin l) ℝ}
    {g : Fin l → TorusSobolevReal n m} {f₀ : TorusSobolevReal n m}
    (hf₀ : IsMinOn (fun f : TorusSobolevReal n m ↦ MvPolynomial.eval (fun i ↦ ⟪g i, f⟫_ℝ) p)
      Set.univ f₀) :
    IsMinOn (fun f : TorusSobolevReal n m ↦ MvPolynomial.eval (fun i ↦ ⟪g i, f⟫_ℝ) p)
      Set.univ ((Submodule.span ℝ (Set.range g)).starProjection f₀) :=
  RKHS.isMinOn_evalInner_starProjection (𝕜 := ℝ) (g := g) (L := fun t ↦ MvPolynomial.eval t p) hf₀

/-- Riesz representative in `TorusSobolevReal n m` of `φ ∈ H^{-m}(Tⁿ; ℝ)`. -/
def dualRepr {n m : ℕ} (φ : StrongDual ℝ (TorusSobolevReal n m)) : TorusSobolevReal n m :=
  (InnerProductSpace.toDual ℝ (TorusSobolevReal n m)).symm φ

theorem dualRepr_def {n m : ℕ} (φ : StrongDual ℝ (TorusSobolevReal n m)) :
    dualRepr φ = (InnerProductSpace.toDual ℝ (TorusSobolevReal n m)).symm φ := by rfl

@[simp] theorem inner_dualRepr {n m : ℕ} (φ : StrongDual ℝ (TorusSobolevReal n m))
    (f : TorusSobolevReal n m) : ⟪dualRepr φ, f⟫_ℝ = φ f := by
  rw [dualRepr_def, InnerProductSpace.toDual_symm_apply]

/-- **Theorem 3, Part 2 (dual `H^{-m}(Tⁿ)` form, range equality)**. -/
theorem dualKernelPOP_range_eq {l n m : ℕ} (p : MvPolynomial (Fin l) ℝ)
    (φ : Fin l → StrongDual ℝ (TorusSobolevReal n m)) :
    Set.range (fun f : TorusSobolevReal n m ↦ MvPolynomial.eval (fun i ↦ φ i f) p) =
      Set.range (fun w : Fin l → ℝ ↦
        MvPolynomial.eval
          (fun i ↦ ∑ j : Fin l, w j * ⟪dualRepr (φ i), dualRepr (φ j)⟫_ℝ) p) := by
  simpa only [inner_dualRepr] using genKernelPOP_range_eq p (fun i ↦ dualRepr (φ i))

/-- **Theorem 3, Part 2 (dual `H^{-m}(Tⁿ)` form, equal optimal values)**. -/
theorem dualKernelPOP_sInf_eq {l n m : ℕ} (p : MvPolynomial (Fin l) ℝ)
    (φ : Fin l → StrongDual ℝ (TorusSobolevReal n m))
    (hbdd : BddBelow (Set.range fun f : TorusSobolevReal n m ↦
      MvPolynomial.eval (fun i ↦ φ i f) p)) :
    sInf (Set.range fun f : TorusSobolevReal n m ↦ MvPolynomial.eval (fun i ↦ φ i f) p) =
      sInf (Set.range fun w : Fin l → ℝ ↦
        MvPolynomial.eval
          (fun i ↦ ∑ j : Fin l, w j * ⟪dualRepr (φ i), dualRepr (φ j)⟫_ℝ) p) := by
  simpa only [inner_dualRepr] using genKernelPOP_sInf_eq p (fun i ↦ dualRepr (φ i))
    (by simpa only [inner_dualRepr] using hbdd)

/-- **Theorem 3, Part 2 (dual `H^{-m}(Tⁿ)` form, existence equivalence)**. -/
theorem dualKernelPOP_exists_minimizer_iff {l n m : ℕ} (p : MvPolynomial (Fin l) ℝ)
    (φ : Fin l → StrongDual ℝ (TorusSobolevReal n m)) :
    (∃ f : TorusSobolevReal n m,
        IsMinOn (fun f ↦ MvPolynomial.eval (fun i ↦ φ i f) p) Set.univ f) ↔
      (∃ w : Fin l → ℝ,
        IsMinOn (fun w ↦ MvPolynomial.eval
          (fun i ↦ ∑ j : Fin l, w j * ⟪dualRepr (φ i), dualRepr (φ j)⟫_ℝ) p) Set.univ w) := by
  simpa only [inner_dualRepr] using genKernelPOP_exists_minimizer_iff p (fun i ↦ dualRepr (φ i))

/-- **Theorem 3, Part 2 (dual `H^{-m}(Tⁿ)` form, minimizer synthesis)**. -/
theorem dualKernelPOP_minimizer_synthesis {l n m : ℕ} {p : MvPolynomial (Fin l) ℝ}
    {φ : Fin l → StrongDual ℝ (TorusSobolevReal n m)} {w : Fin l → ℝ}
    (hw : IsMinOn (fun w ↦ MvPolynomial.eval
      (fun i ↦ ∑ j : Fin l, w j * ⟪dualRepr (φ i), dualRepr (φ j)⟫_ℝ) p) Set.univ w) :
    IsMinOn (fun f : TorusSobolevReal n m ↦ MvPolynomial.eval (fun i ↦ φ i f) p)
      Set.univ (∑ j : Fin l, w j • dualRepr (φ j)) := by
  simpa only [inner_dualRepr] using
    genKernelPOP_minimizer_synthesis (p := p) (g := fun i ↦ dualRepr (φ i)) hw

end Theorem3

/-! ### 4. General RKHS Extension Remark (Continuous Bounded-Below Objective) -/

section GeneralRKHSRemark

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [RKHS ℝ H X ℝ]

/-- **General RKHS infimum equality** for any bounded-below `p : (Fin l → ℝ) → ℝ`. -/
theorem rkhs_boundedBelow_sInf_eq {l : ℕ} (x : Fin l → X) {p : (Fin l → ℝ) → ℝ}
    (hp_bdd : BddBelow (Set.range p)) :
    sInf (Set.range fun f : H ↦ p (fun i ↦ f (x i))) =
      sInf (Set.range fun w : Fin l → ℝ ↦
        p (fun i ↦ ∑ j : Fin l, w j * RKHS.kernel H (x i) (x j) 1)) := by
  refine RKHS.sInf_range_rkhs_eval_eq (H := H) x p ?_
  obtain ⟨M, hM⟩ := hp_bdd
  exact ⟨M, by rintro _ ⟨f, rfl⟩; exact hM ⟨fun i ↦ f (x i), rfl⟩⟩

/-- **General RKHS minimizer existence equivalence** for any `p : (Fin l → ℝ) → ℝ`. -/
theorem rkhs_general_exists_minimizer_iff {l : ℕ} (x : Fin l → X) (p : (Fin l → ℝ) → ℝ) :
    (∃ f : H, IsMinOn (fun f ↦ p (fun i ↦ f (x i))) Set.univ f) ↔
      (∃ w : Fin l → ℝ,
        IsMinOn (fun w ↦ p (fun i ↦ ∑ j : Fin l, w j * RKHS.kernel H (x i) (x j) 1))
          Set.univ w) := RKHS.exists_isMinOn_rkhs_eval_iff (H := H) x p

/-- **General RKHS minimizer synthesis** for any `p : (Fin l → ℝ) → ℝ`. -/
theorem rkhs_general_minimizer_synthesis {l : ℕ} {x : Fin l → X} {p : (Fin l → ℝ) → ℝ}
    {w : Fin l → ℝ}
    (hw : IsMinOn (fun w : Fin l → ℝ ↦
      p (fun i ↦ ∑ j : Fin l, w j * RKHS.kernel H (x i) (x j) 1)) Set.univ w) :
    IsMinOn (fun f : H ↦ p (fun i ↦ f (x i))) Set.univ
      (∑ j : Fin l, w j • RKHS.scalarKer H (x j)) :=
  RKHS.isMinOn_rkhs_eval_sum_scalarKer (H := H) hw

/-- **Section 5.3 Remark (continuous bounded-below extension on general RKHS)**:
for any real RKHS `H` on `X` and any continuous bounded-below `p : (Fin l → ℝ) → ℝ`, both
objectives are continuous, have the same global infimum, admit minimizers simultaneously, and
satisfy kernel-expansion synthesis. -/
theorem rkhs_continuous_bddBelow_equiv {l : ℕ} (x : Fin l → X) {p : (Fin l → ℝ) → ℝ}
    (hp_cont : Continuous p) (hp_bdd : BddBelow (Set.range p)) :
    Continuous (fun f : H ↦ p (fun i ↦ f (x i))) ∧
      Continuous (fun w : Fin l → ℝ ↦
        p (fun i ↦ ∑ j : Fin l, w j * RKHS.kernel H (x i) (x j) 1)) ∧
      sInf (Set.range fun f : H ↦ p (fun i ↦ f (x i))) =
        sInf (Set.range fun w : Fin l → ℝ ↦
          p (fun i ↦ ∑ j : Fin l, w j * RKHS.kernel H (x i) (x j) 1)) ∧
      ((∃ f : H, IsMinOn (fun f ↦ p (fun i ↦ f (x i))) Set.univ f) ↔
        (∃ w : Fin l → ℝ,
          IsMinOn (fun w ↦ p (fun i ↦ ∑ j : Fin l, w j * RKHS.kernel H (x i) (x j) 1))
            Set.univ w)) ∧
      (∀ w : Fin l → ℝ,
        IsMinOn (fun w ↦ p (fun i ↦ ∑ j : Fin l, w j * RKHS.kernel H (x i) (x j) 1)) Set.univ w →
          IsMinOn (fun f : H ↦ p (fun i ↦ f (x i))) Set.univ
            (∑ j : Fin l, w j • RKHS.scalarKer H (x j))) := by
  refine ⟨hp_cont.comp (continuous_pi fun i ↦ RKHS.continuous_eval_const (H := H) (x i)),
    hp_cont.comp (continuous_pi fun i ↦ continuous_finsetSum Finset.univ fun j _ ↦
      (continuous_apply j).mul continuous_const),
    rkhs_boundedBelow_sInf_eq x hp_bdd, rkhs_general_exists_minimizer_iff x p,
    fun _ hw ↦ rkhs_general_minimizer_synthesis hw⟩

end GeneralRKHSRemark

/-! ### 5. Example 5.3.1 -/

section Example531

/-- The non-convex quartic polynomial `p(t) = (t₀² - 1/2)²` from Example 5.3.1. -/
def exampleKernelPoly : MvPolynomial (Fin 1) ℝ :=
  (MvPolynomial.X 0 ^ 2 - MvPolynomial.C (1 / 2 : ℝ)) ^ 2

theorem exampleKernelPoly_def :
    exampleKernelPoly = (MvPolynomial.X 0 ^ 2 - MvPolynomial.C (1 / 2 : ℝ)) ^ 2 := by rfl

@[simp] theorem eval_exampleKernelPoly (t : Fin 1 → ℝ) :
    MvPolynomial.eval t exampleKernelPoly = (t 0 ^ 2 - 1 / 2) ^ 2 := by
  simp [exampleKernelPoly_def]

/-- Univariate POP reduction of Example 5.3.1 at the single node `x 0 = 0`. -/
theorem exampleKernelPOP_fd_eval {n m : ℕ} (hm : n < 2 * m) (w : Fin 1 → ℝ) :
    MvPolynomial.eval
        (fun _ : Fin 1 ↦ ∑ j : Fin 1, w j * sobolevKernel n m hm (0 : Fin n → ℝ) 0)
        exampleKernelPoly =
      (w 0 ^ 2 * sobolevKernel n m hm 0 0 ^ 2 - 1 / 2) ^ 2 := by
  simp only [eval_exampleKernelPoly, Fin.sum_univ_one, mul_pow]

/-- Exact characterization of the two global minimizers `w₁ = ± √2 / (2 k(0, 0))` of the
univariate POP `w ↦ (w₀² k(0, 0)² - 1/2)²` in Example 5.3.1. -/
theorem exampleKernelPOP_fd_minimizer_iff {n m : ℕ} (hm : n < 2 * m) (w : Fin 1 → ℝ) :
    IsMinOn (fun w : Fin 1 → ℝ ↦ (w 0 ^ 2 * sobolevKernel n m hm 0 0 ^ 2 - 1 / 2) ^ 2)
        Set.univ w ↔
      w 0 = Real.sqrt 2 / (2 * sobolevKernel n m hm 0 0) ∨
        w 0 = -(Real.sqrt 2 / (2 * sobolevKernel n m hm 0 0)) := by
  set k0 : ℝ := sobolevKernel n m hm 0 0
  have hk0 : 0 < k0 := sobolevKernel_diag_pos n m hm 0
  have hval_zero (r : ℝ) (hr : r = Real.sqrt 2 / (2 * k0) ∨ r = -(Real.sqrt 2 / (2 * k0))) :
      (r ^ 2 * k0 ^ 2 - 1 / 2) ^ 2 = 0 := by
    have hsq : (Real.sqrt 2 / (2 * k0)) ^ 2 * k0 ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), mul_pow]; field_simp [hk0.ne']
    rcases hr with rfl | rfl
    · rw [hsq]; norm_num
    · rw [neg_sq, hsq]; norm_num
  constructor
  · intro hw
    have hle := hw (Set.mem_univ (fun _ : Fin 1 ↦ Real.sqrt 2 / (2 * k0)))
    change (w 0 ^ 2 * k0 ^ 2 - 1 / 2) ^ 2 ≤
      ((Real.sqrt 2 / (2 * k0)) ^ 2 * k0 ^ 2 - 1 / 2) ^ 2 at hle
    rw [hval_zero _ (Or.inl rfl)] at hle
    have hsq0 : w 0 ^ 2 * k0 ^ 2 - 1 / 2 = 0 := by nlinarith [sq_nonneg (w 0 ^ 2 * k0 ^ 2 - 1 / 2)]
    have hsq1 : (w 0 * k0) ^ 2 = (Real.sqrt 2 / 2) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq1 with hpos | hneg
    · left; rw [eq_div_iff (by positivity : 2 * k0 ≠ 0)]; linarith
    · right; rw [← neg_div, eq_div_iff (by positivity : 2 * k0 ≠ 0)]; linarith
  · intro hw v _
    change (w 0 ^ 2 * k0 ^ 2 - 1 / 2) ^ 2 ≤ (v 0 ^ 2 * k0 ^ 2 - 1 / 2) ^ 2
    rw [hval_zero (w 0) hw]; exact sq_nonneg _

/-- Positive synthesized global minimizer `f*₊ = (√2 / (2 k(0, 0))) • k(·, 0)`. -/
def exampleKernelMinimizerPos (n m : ℕ) (hm : n < 2 * m) : TorusSobolevReal n m :=
  (Real.sqrt 2 / (2 * sobolevKernel n m hm 0 0)) • sobolevKernelSection n m hm 0

/-- Negative synthesized global minimizer `f*₋ = -(√2 / (2 k(0, 0))) • k(·, 0)`. -/
def exampleKernelMinimizerNeg (n m : ℕ) (hm : n < 2 * m) : TorusSobolevReal n m :=
  (-(Real.sqrt 2 / (2 * sobolevKernel n m hm 0 0))) • sobolevKernelSection n m hm 0

theorem exampleKernelMinimizerPos_def (n m : ℕ) (hm : n < 2 * m) :
    exampleKernelMinimizerPos n m hm =
      (Real.sqrt 2 / (2 * sobolevKernel n m hm 0 0)) • sobolevKernelSection n m hm 0 := by rfl

theorem exampleKernelMinimizerNeg_def (n m : ℕ) (hm : n < 2 * m) :
    exampleKernelMinimizerNeg n m hm =
      (-(Real.sqrt 2 / (2 * sobolevKernel n m hm 0 0))) • sobolevKernelSection n m hm 0 := by rfl

/-- Pointwise formula `f*₊(x) = √2 * k(x, 0) / (2 * k(0, 0))`. -/
theorem evalTorusReal_exampleKernelMinimizerPos {n m : ℕ} (hm : n < 2 * m) (x : Fin n → ℝ) :
    evalTorusReal n m hm (exampleKernelMinimizerPos n m hm) x =
      Real.sqrt 2 * sobolevKernel n m hm x 0 / (2 * sobolevKernel n m hm 0 0) := by
  rw [exampleKernelMinimizerPos_def, evalTorusReal_def, inner_smul_right, ← sobolevKernel_def]
  ring

/-- Pointwise formula `f*₋(x) = -√2 * k(x, 0) / (2 * k(0, 0))`. -/
theorem evalTorusReal_exampleKernelMinimizerNeg {n m : ℕ} (hm : n < 2 * m) (x : Fin n → ℝ) :
    evalTorusReal n m hm (exampleKernelMinimizerNeg n m hm) x =
      -(Real.sqrt 2 * sobolevKernel n m hm x 0 / (2 * sobolevKernel n m hm 0 0)) := by
  rw [exampleKernelMinimizerNeg_def, evalTorusReal_def, inner_smul_right, ← sobolevKernel_def]
  ring

/-- Value at the origin: `f*₊(0) = √2 / 2`. -/
theorem evalTorusReal_exampleKernelMinimizerPos_zero {n m : ℕ} (hm : n < 2 * m) :
    evalTorusReal n m hm (exampleKernelMinimizerPos n m hm) 0 = Real.sqrt 2 / 2 := by
  rw [evalTorusReal_exampleKernelMinimizerPos]
  have hk0 : sobolevKernel n m hm 0 0 ≠ 0 := (sobolevKernel_diag_pos n m hm 0).ne'
  field_simp [hk0]

/-- Value at the origin: `f*₋(0) = -√2 / 2`. -/
theorem evalTorusReal_exampleKernelMinimizerNeg_zero {n m : ℕ} (hm : n < 2 * m) :
    evalTorusReal n m hm (exampleKernelMinimizerNeg n m hm) 0 = -(Real.sqrt 2 / 2) := by
  rw [evalTorusReal_exampleKernelMinimizerNeg]
  have hk0 : sobolevKernel n m hm 0 0 ≠ 0 := (sobolevKernel_diag_pos n m hm 0).ne'
  field_simp [hk0]

/-- The two synthesized minimizers `f*₊` and `f*₋` are distinct. -/
theorem exampleKernelMinimizerPos_ne_neg {n m : ℕ} (hm : n < 2 * m) :
    exampleKernelMinimizerPos n m hm ≠ exampleKernelMinimizerNeg n m hm := by
  intro heq
  have h0 := congrArg (fun f ↦ evalTorusReal n m hm f 0) heq
  rw [evalTorusReal_exampleKernelMinimizerPos_zero,
    evalTorusReal_exampleKernelMinimizerNeg_zero] at h0
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]

/-- `f*₊` is a global minimizer of Example 5.3.1, achieving objective value `0`. -/
theorem isMinOn_exampleKernelMinimizerPos {n m : ℕ} (hm : n < 2 * m) :
    IsMinOn (fun f : TorusSobolevReal n m ↦
        MvPolynomial.eval (fun _ : Fin 1 ↦ evalTorusReal n m hm f 0) exampleKernelPoly)
      Set.univ (exampleKernelMinimizerPos n m hm) ∧
      MvPolynomial.eval
        (fun _ : Fin 1 ↦ evalTorusReal n m hm (exampleKernelMinimizerPos n m hm) 0)
        exampleKernelPoly = 0 := by
  have hw : IsMinOn
      (fun w : Fin 1 → ℝ ↦ MvPolynomial.eval
        (fun _ : Fin 1 ↦ ∑ j : Fin 1, w j * sobolevKernel n m hm 0 0) exampleKernelPoly)
      Set.univ (fun _ : Fin 1 ↦ Real.sqrt 2 / (2 * sobolevKernel n m hm 0 0)) := by
    simpa only [exampleKernelPOP_fd_eval hm] using (exampleKernelPOP_fd_minimizer_iff hm
      (fun _ : Fin 1 ↦ Real.sqrt 2 / (2 * sobolevKernel n m hm 0 0))).2 (Or.inl rfl)
  have hsyn := kernelPOP_minimizer_synthesis hm (p := exampleKernelPoly)
    (x := fun _ : Fin 1 ↦ (0 : Fin n → ℝ)) hw
  rw [Fin.sum_univ_one] at hsyn
  refine ⟨hsyn, ?_⟩
  rw [eval_exampleKernelPoly, evalTorusReal_exampleKernelMinimizerPos_zero, div_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

/-- `f*₋` is a global minimizer of Example 5.3.1, achieving objective value `0`. -/
theorem isMinOn_exampleKernelMinimizerNeg {n m : ℕ} (hm : n < 2 * m) :
    IsMinOn (fun f : TorusSobolevReal n m ↦
        MvPolynomial.eval (fun _ : Fin 1 ↦ evalTorusReal n m hm f 0) exampleKernelPoly)
      Set.univ (exampleKernelMinimizerNeg n m hm) ∧
      MvPolynomial.eval
        (fun _ : Fin 1 ↦ evalTorusReal n m hm (exampleKernelMinimizerNeg n m hm) 0)
        exampleKernelPoly = 0 := by
  have hw : IsMinOn
      (fun w : Fin 1 → ℝ ↦ MvPolynomial.eval
        (fun _ : Fin 1 ↦ ∑ j : Fin 1, w j * sobolevKernel n m hm 0 0) exampleKernelPoly)
      Set.univ (fun _ : Fin 1 ↦ -(Real.sqrt 2 / (2 * sobolevKernel n m hm 0 0))) := by
    simpa only [exampleKernelPOP_fd_eval hm] using (exampleKernelPOP_fd_minimizer_iff hm
      (fun _ : Fin 1 ↦ -(Real.sqrt 2 / (2 * sobolevKernel n m hm 0 0)))).2 (Or.inr rfl)
  have hsyn := kernelPOP_minimizer_synthesis hm (p := exampleKernelPoly)
    (x := fun _ : Fin 1 ↦ (0 : Fin n → ℝ)) hw
  rw [Fin.sum_univ_one] at hsyn
  refine ⟨hsyn, ?_⟩
  rw [eval_exampleKernelPoly, evalTorusReal_exampleKernelMinimizerNeg_zero, neg_sq, div_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

/-- The global infimum of Example 5.3.1 is `0`. -/
theorem exampleKernelPOP_sInf_eq_zero {n m : ℕ} (hm : n < 2 * m) :
    sInf (Set.range fun f : TorusSobolevReal n m ↦
        MvPolynomial.eval (fun _ : Fin 1 ↦ evalTorusReal n m hm f 0) exampleKernelPoly) = 0 := by
  have hbdd : BddBelow (Set.range fun f : TorusSobolevReal n m ↦
      MvPolynomial.eval (fun _ : Fin 1 ↦ evalTorusReal n m hm f 0) exampleKernelPoly) :=
    ⟨0, by rintro _ ⟨f, rfl⟩; dsimp only; rw [eval_exampleKernelPoly]; exact sq_nonneg _⟩
  refine le_antisymm
    (csInf_le hbdd ⟨exampleKernelMinimizerPos n m hm, (isMinOn_exampleKernelMinimizerPos hm).2⟩)
    (le_csInf (Set.range_nonempty _) (by
      rintro _ ⟨f, rfl⟩; dsimp only; rw [eval_exampleKernelPoly]; exact sq_nonneg _))

end Example531

end Papers.arxiv_2401_07734
