module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Griebel, Tim Jahn, "Efficient
   solution of ill-posed integral equations through averaging", arXiv:2401.16250,
   https://arxiv.org/abs/2401.16250, DOI: https://doi.org/10.1093/imanum/draf038. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_16250.Deriv2Operator
public import Papers.arxiv_2401_16250.SpectralMultiplicity

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Explicit Smooth Full-Rank Fredholm Kernels

This module constructs an explicit parametric family of $C^\infty([0, 1]^2)$ cosine–sine series
Fredholm integral kernels `cosSinKernel φ r` on $L^2([0, 1])$ satisfying Assumption `\ref{a1}`
(`IsFullRankC2Kernel`) for every quadrature level $m \ge 1$, with exact geometric singular values
$\sigma_n(K) = r^n$ and exact right-singular eigenfamily `fun n ↦ sinBasisL2 (φ n)`.

Two concrete specializations at $r = 1 / 100$ provide:
1. `injectiveC2Kernel` ($\varphi = \mathrm{id}$): an injective full-rank $C^2$ kernel with
   $\ker K = \{0\}$ and $J_m \ge 1$ for $m \ge 30000$ (joint non-vacuity witness for
   Theorems `\ref{t4}` and `\ref{t6}`).
2. `nonInjectiveC2Kernel` ($\varphi(n) = 2n + 1$): an infinite-rank full-rank $C^2$ kernel with
   `sinBasisL2 0 ∈ ker K \ {0}` and $J_m \ge 1$ for $m \ge 30000$ (genuine-carrier counterexample
   for the literal statements of Theorems `\ref{t4}` and `\ref{t6}` without $f \in (\ker K)^\perp$).

## Main declarations

- `cosMode`, `cosModeL2`, `orthonormal_cosModeL2`
- `cosSinKernel`, `contDiff_cosSinKernel`, `contDiffOn_cosSinKernel`,
  `kernelC2Const_cosSinKernel_le`
- `fredholmOp_cosSinKernel_sinBasisL2_mem`, `fredholmOp_cosSinKernel_sinBasisL2_notMem`,
  `singularValue_fredholmOp_cosSinKernel`, `isRightSingularFamily_cosSinKernel`,
  `isFullRankC2Kernel_cosSinKernel`
- `nonInjectiveC2Kernel`, `isFullRankC2Kernel_nonInjectiveC2Kernel`,
  `sinBasisL2_zero_mem_ker_nonInjectiveC2Kernel`, `inner_sinBasisL2_zero_nonInjective_rightSing`,
  `belowSpectralCutoff_nonInjectiveC2Kernel`, `one_le_approxCutoffCount_nonInjectiveC2Kernel`
- `injectiveC2Kernel`, `isFullRankC2Kernel_injectiveC2Kernel`, `ker_injectiveC2Kernel_eq_bot`,
  `belowSpectralCutoff_injectiveC2Kernel`, `one_le_approxCutoffCount_injectiveC2Kernel`

## Source correspondence

- Assumption `\ref{a1}` (`\eqref{a1e1}`): `isFullRankC2Kernel_cosSinKernel`,
  `kernelC2Const_cosSinKernel_le`
- Theorems `\ref{t4}` and `\ref{t6}` (joint non-vacuity and nontrivial-kernel counterexample):
  `injectiveC2Kernel`, `nonInjectiveC2Kernel`

## Formalization notes

None (used downstream to test the `\ker K` hypothesis of Theorems `\ref{t4}` and `\ref{t6}`).
-/

public section
noncomputable section

namespace Papers.arxiv_2401_16250

open MeasureTheory ContinuousLinearMap
open scoped BigOperators InnerProductSpace NNReal Matrix Real Topology

/-! ### Orthonormal Cosine Basis on $[0, 1]$ -/

section CosineBasis

/-- Normalized cosine basis functions on $[0, 1]$: $u_0(x) = 1$ and
$u_n(x) = \sqrt{2} \cos(n \pi x)$ for $n \ge 1$. -/
def cosMode (n : ℕ) (x : ℝ) : ℝ :=
  if n = 0 then 1 else Real.sqrt 2 * Real.cos ((n : ℝ) * Real.pi * x)
theorem cosMode_def (n : ℕ) :
    cosMode n = fun x ↦ if n = 0 then 1 else Real.sqrt 2 * Real.cos ((n : ℝ) * Real.pi * x) := by
  rfl
@[simp] theorem cosMode_zero (x : ℝ) : cosMode 0 x = 1 := by simp [cosMode_def]
@[simp] theorem cosMode_succ (n : ℕ) (x : ℝ) :
    cosMode (n + 1) x = Real.sqrt 2 * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x) := by
  simp [cosMode_def]

/-- Continuity of `cosMode n` on `ℝ`. -/
@[fun_prop] theorem continuous_cosMode (n : ℕ) : Continuous (cosMode n) := by
  cases n with
  | zero => rw [show cosMode 0 = fun _ ↦ (1 : ℝ) from funext cosMode_zero]; exact continuous_const
  | succ k =>
    rw [show cosMode (k + 1) = fun x ↦ Real.sqrt 2 * Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * x)
      from funext (cosMode_succ k)]; fun_prop

/-- Smoothness (`ContDiff ℝ 2`) of `cosMode n` on `ℝ`. -/
theorem contDiff_cosMode (n : ℕ) : ContDiff ℝ 2 (cosMode n) := by
  cases n with
  | zero => rw [show cosMode 0 = fun _ ↦ (1 : ℝ) from funext cosMode_zero]; exact contDiff_const
  | succ k =>
    rw [show cosMode (k + 1) = fun x ↦ Real.sqrt 2 * Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * x)
      from funext (cosMode_succ k)]
    exact contDiff_const.mul ((contDiff_const.mul contDiff_id).cos)

/-- Uniform bound `|cosMode n x| ≤ √2`. -/
theorem abs_cosMode_le (n : ℕ) (x : ℝ) : |cosMode n x| ≤ Real.sqrt 2 := by
  cases n with
  | zero => rw [cosMode_zero, abs_one]; exact Real.one_le_sqrt.mpr (by norm_num)
  | succ k =>
    rw [cosMode_succ, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_cos_le_one _)

/-- Membership of `cosMode n` in `L²([0, 1])`. -/
theorem memLp_cosMode (n : ℕ) : MemLp (cosMode n) 2 unitIccMeasure :=
  memLp_unitIccMeasure_of_continuousOn (continuous_cosMode n).continuousOn

/-- `cosMode n` embedded in `Lp ℝ 2 unitIccMeasure`. -/
def cosModeL2 (n : ℕ) : Lp ℝ 2 unitIccMeasure := (memLp_cosMode n).toLp (cosMode n)
theorem cosModeL2_def (n : ℕ) : cosModeL2 n = (memLp_cosMode n).toLp (cosMode n) := by rfl
theorem coeFn_cosModeL2 (n : ℕ) : (cosModeL2 n : ℝ → ℝ) =ᵐ[unitIccMeasure] cosMode n :=
  (memLp_cosMode n).coeFn_toLp

private lemma integral_cos_int_mul_pi {m : ℤ} (hm : m ≠ 0) :
    ∫ x in (0 : ℝ)..1, Real.cos ((m : ℝ) * Real.pi * x) = 0 := by
  have hm_ne : (m : ℝ) * Real.pi ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 hm) Real.pi_ne_zero
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ Real.sin ((m : ℝ) * Real.pi * t) / ((m : ℝ) * Real.pi))
        (Real.cos ((m : ℝ) * Real.pi * x)) x := fun x _ ↦
    (((Real.hasDerivAt_sin ((m : ℝ) * Real.pi * x)).comp x
      (by simpa using (hasDerivAt_id x).const_mul ((m : ℝ) * Real.pi))).div_const
      ((m : ℝ) * Real.pi)).congr_deriv (by field_simp [hm_ne])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun x ↦ Real.cos ((m : ℝ) * Real.pi * x)).intervalIntegrable 0 1)]
  simp [Real.sin_int_mul_pi]

/-- Interval-integral orthonormality of `cosMode` on `[0, 1]`. -/
theorem integral_cosMode_mul_cosMode (i j : ℕ) :
    ∫ x in (0 : ℝ)..1, cosMode i x * cosMode j x = if i = j then 1 else 0 := by
  have hzero_succ : ∀ k : ℕ, ∫ x in (0 : ℝ)..1, cosMode (k + 1) x = 0 := fun k ↦ by
    have h0 : ∫ x in (0 : ℝ)..1, cosMode (k + 1) x =
        Real.sqrt 2 * ∫ x in (0 : ℝ)..1, Real.cos ((((k + 1 : ℕ) : ℤ) : ℝ) * Real.pi * x) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by simp
    rw [h0, integral_cos_int_mul_pi (by omega : ((k + 1 : ℕ) : ℤ) ≠ 0), mul_zero]
  cases i with
  | zero => cases j with
    | zero => simp
    | succ k => simpa using hzero_succ k
  | succ a => cases j with
    | zero => simpa using hzero_succ a
    | succ b =>
      have hprod : ∀ x : ℝ, cosMode (a + 1) x * cosMode (b + 1) x =
          Real.cos ((((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * Real.pi * x) +
            Real.cos ((((a : ℤ) + (b : ℤ) + 2 : ℤ) : ℝ) * Real.pi * x) := fun x ↦ by
        rw [cosMode_succ, cosMode_succ]
        have ha : ((a + 1 : ℕ) : ℝ) * Real.pi * x - ((b + 1 : ℕ) : ℝ) * Real.pi * x =
            (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * Real.pi * x := by push_cast; ring
        have hb : ((a + 1 : ℕ) : ℝ) * Real.pi * x + ((b + 1 : ℕ) : ℝ) * Real.pi * x =
            (((a : ℤ) + (b : ℤ) + 2 : ℤ) : ℝ) * Real.pi * x := by push_cast; ring
        have hcos : Real.cos ((((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * Real.pi * x) +
            Real.cos ((((a : ℤ) + (b : ℤ) + 2 : ℤ) : ℝ) * Real.pi * x) =
            2 * Real.cos (((a + 1 : ℕ) : ℝ) * Real.pi * x) *
              Real.cos (((b + 1 : ℕ) : ℝ) * Real.pi * x) := by
          rw [← ha, ← hb, Real.cos_sub, Real.cos_add]; ring
        have h2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        linear_combination (Real.cos (((a + 1 : ℕ) : ℝ) * Real.pi * x) *
          Real.cos (((b + 1 : ℕ) : ℝ) * Real.pi * x)) * h2sq - hcos
      simp_rw [hprod]
      rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 1)
          ((by fun_prop : Continuous _).intervalIntegrable 0 1),
        integral_cos_int_mul_pi (by omega : (a : ℤ) + (b : ℤ) + 2 ≠ 0), add_zero]
      by_cases hab : a = b
      · subst hab; simp
      · rw [integral_cos_int_mul_pi (by omega : (a : ℤ) - (b : ℤ) ≠ 0),
          ite_eq_right_iff.2 (by omega)]

/-- Orthonormality of `cosModeL2` in `L²([0, 1])`. -/
theorem orthonormal_cosModeL2 : Orthonormal ℝ cosModeL2 := by
  rw [orthonormal_iff_ite]; intro i j
  rw [cosModeL2_def, inner_toLp_unitIccMeasure (memLp_cosMode i),
    intervalIntegral_mul_ae_eq (coeFn_cosModeL2 j), integral_cosMode_mul_cosMode]

end CosineBasis

/-! ### Parametric Smooth Cosine–Sine Kernel `cosSinKernel` -/

section ParametricKernel

/-- Parametric cosine–sine series kernel
$\kappa_{\varphi, r}(x, y) = \sum_{n=0}^{\infty} r^n u_n(x) v_{\varphi(n)}(y)$. -/
def cosSinKernel (φ : ℕ → ℕ) (r : ℝ) (x y : ℝ) : ℝ :=
  ∑' n : ℕ, r ^ n * cosMode n x * sinBasisFun (φ n) y
theorem cosSinKernel_def (φ : ℕ → ℕ) (r : ℝ) :
    cosSinKernel φ r = fun x y ↦ ∑' n : ℕ, r ^ n * cosMode n x * sinBasisFun (φ n) y := by rfl
@[simp] theorem cosSinKernel_apply (φ : ℕ → ℕ) (r : ℝ) (x y : ℝ) :
    cosSinKernel φ r x y = ∑' n : ℕ, r ^ n * cosMode n x * sinBasisFun (φ n) y := by rfl

private lemma succ_sq_le_four_pow (n : ℕ) : (((n + 1 : ℕ) : ℝ)) ^ 2 ≤ (4 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    calc (((k + 1 + 1 : ℕ) : ℝ)) ^ 2 ≤ 4 * (((k + 1 : ℕ) : ℝ)) ^ 2 := by push_cast; nlinarith
      _ ≤ 4 * (4 : ℝ) ^ k := by gcongr
      _ = (4 : ℝ) ^ (k + 1) := by ring

private lemma norm_iteratedFDeriv_cosMode_le (n k : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ k (cosMode n) x‖ ≤ Real.sqrt 2 * ((n : ℝ) * Real.pi) ^ k := by
  cases n with
  | zero =>
    rw [show cosMode 0 = fun _ ↦ (1 : ℝ) from funext cosMode_zero]
    cases k with
    | zero =>
      simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_one, pow_zero, mul_one]
      exact Real.one_le_sqrt.mpr (by norm_num)
    | succ j => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]; simp
  | succ m =>
    have hnn : 0 ≤ ((m + 1 : ℕ) : ℝ) * Real.pi := by positivity
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs,
      show cosMode (m + 1) = fun t ↦ Real.sqrt 2 * Real.cos (((m + 1 : ℕ) : ℝ) * Real.pi * t)
        from funext (cosMode_succ m), iteratedDeriv_const_mul_field,
      congrFun (iteratedDeriv_comp_const_mul (n := k) Real.contDiff_cos
        (((m + 1 : ℕ) : ℝ) * Real.pi)) x,
      abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2), abs_pow, abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (by positivity) (Real.abs_iteratedDeriv_cos_le_one k _))
      (Real.sqrt_nonneg 2)

private lemma norm_iteratedFDeriv_sinBasisFun_le (m k : ℕ) (y : ℝ) :
    ‖iteratedFDeriv ℝ k (sinBasisFun m) y‖ ≤ Real.sqrt 2 * (((m + 1 : ℕ) : ℝ) * Real.pi) ^ k := by
  have hnn : 0 ≤ ((m + 1 : ℕ) : ℝ) * Real.pi := by positivity
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs,
    show sinBasisFun m = fun t ↦ Real.sqrt 2 * Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * t)
      from funext (sinBasisFun_def m), iteratedDeriv_const_mul_field,
    congrFun (iteratedDeriv_comp_const_mul (n := k) Real.contDiff_sin
      (((m + 1 : ℕ) : ℝ) * Real.pi)) y,
    abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2), abs_pow, abs_of_nonneg hnn]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (by positivity) (Real.abs_iteratedDeriv_sin_le_one k _))
    (Real.sqrt_nonneg 2)

private lemma contDiff_sinBasisFun (m : ℕ) : ContDiff ℝ 2 (sinBasisFun m) := by
  rw [show sinBasisFun m = fun t ↦ Real.sqrt 2 * Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * t)
    from funext (sinBasisFun_def m)]
  exact contDiff_const.mul ((contDiff_const.mul contDiff_id).sin)

private lemma contDiff_cosSinTerm (φ : ℕ → ℕ) (r : ℝ) (n : ℕ) :
    ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ r ^ n * cosMode n q.1 * sinBasisFun (φ n) q.2) :=
  (contDiff_const.mul ((contDiff_cosMode n).comp contDiff_fst)).mul
    ((contDiff_sinBasisFun (φ n)).comp contDiff_snd)

private lemma norm_iteratedFDeriv_term_le {φ : ℕ → ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hφ_le : ∀ n, φ n ≤ 2 * n + 1) {k : ℕ} (hk : k ≤ 2) (n : ℕ) (p : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ k
      (fun q : ℝ × ℝ ↦ r ^ n * cosMode n q.1 * sinBasisFun (φ n) q.2) p‖ ≤
      18 * Real.pi ^ 2 * (4 * r) ^ n := by
  have hf : ContDiff ℝ 2 (cosMode n ∘ Prod.fst : ℝ × ℝ → ℝ) :=
    (contDiff_cosMode n).comp contDiff_fst
  have hg : ContDiff ℝ 2 (sinBasisFun (φ n) ∘ Prod.snd : ℝ × ℝ → ℝ) :=
    (contDiff_sinBasisFun (φ n)).comp contDiff_snd
  rw [show (fun q : ℝ × ℝ ↦ r ^ n * cosMode n q.1 * sinBasisFun (φ n) q.2) =
      fun q ↦ r ^ n • ((cosMode n ∘ Prod.fst) q * (sinBasisFun (φ n) ∘ Prod.snd) q) from
        funext fun q ↦ by simp [smul_eq_mul, mul_assoc],
    iteratedFDeriv_const_smul_apply' ((hf.mul hg).contDiffAt.of_le (by exact_mod_cast hk)),
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr n)]
  have hmul := norm_iteratedFDeriv_mul_le hf hg p (n := k) (by exact_mod_cast hk)
  have hsum : ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
        ‖iteratedFDeriv ℝ j (cosMode n ∘ Prod.fst) p‖ *
        ‖iteratedFDeriv ℝ (k - j) (sinBasisFun (φ n) ∘ Prod.snd) p‖ ≤
      2 * ((n : ℝ) * Real.pi + ((φ n + 1 : ℕ) : ℝ) * Real.pi) ^ k := by
    calc _ ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
            (Real.sqrt 2 * ((n : ℝ) * Real.pi) ^ j) *
            (Real.sqrt 2 * (((φ n + 1 : ℕ) : ℝ) * Real.pi) ^ (k - j)) :=
          Finset.sum_le_sum fun j _ ↦ by
            have h1 := (TauCeti.norm_iteratedFDeriv_comp_fst_le p (i := j)).trans
              (norm_iteratedFDeriv_cosMode_le n j p.1)
            have h2 := (TauCeti.norm_iteratedFDeriv_comp_snd_le p (i := k - j)).trans
              (norm_iteratedFDeriv_sinBasisFun_le (φ n) (k - j) p.2)
            gcongr
      _ = 2 * ∑ j ∈ Finset.range (k + 1), ((n : ℝ) * Real.pi) ^ j *
            (((φ n + 1 : ℕ) : ℝ) * Real.pi) ^ (k - j) * (k.choose j : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          have h2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          linear_combination ((k.choose j : ℝ) * ((n : ℝ) * Real.pi) ^ j *
            (((φ n + 1 : ℕ) : ℝ) * Real.pi) ^ (k - j)) * h2sq
      _ = 2 * ((n : ℝ) * Real.pi + ((φ n + 1 : ℕ) : ℝ) * Real.pi) ^ k := by rw [add_pow]
  have hφn : ((φ n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) + 2 := by
    exact_mod_cast Nat.add_le_add_right (hφ_le n) 1
  have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hpow_le : ((n : ℝ) * Real.pi + ((φ n + 1 : ℕ) : ℝ) * Real.pi) ^ k ≤
      9 * Real.pi ^ 2 * (4 : ℝ) ^ n := by
    calc _ ≤ (3 * (((n + 1 : ℕ) : ℝ)) * Real.pi) ^ k := pow_le_pow_left₀ (by positivity)
            (by have := Real.pi_pos.le; push_cast at hφn ⊢; nlinarith) k
      _ ≤ (3 * (((n + 1 : ℕ) : ℝ)) * Real.pi) ^ 2 :=
            pow_le_pow_right₀ (by nlinarith [Real.pi_gt_three]) hk
      _ = 9 * Real.pi ^ 2 * (((n + 1 : ℕ) : ℝ)) ^ 2 := by ring
      _ ≤ 9 * Real.pi ^ 2 * (4 : ℝ) ^ n := by gcongr; exact succ_sq_le_four_pow n
  calc _ ≤ r ^ n * (2 * ((n : ℝ) * Real.pi + ((φ n + 1 : ℕ) : ℝ) * Real.pi) ^ k) :=
        mul_le_mul_of_nonneg_left (hmul.trans hsum) (pow_nonneg hr n)
    _ ≤ r ^ n * (2 * (9 * Real.pi ^ 2 * (4 : ℝ) ^ n)) := by gcongr
    _ = 18 * Real.pi ^ 2 * (4 * r) ^ n := by rw [mul_pow]; ring

/-- Joint `ContDiff ℝ 2` smoothness of `cosSinKernel φ r` on `ℝ × ℝ` whenever `0 ≤ r < 1 / 4` and
`φ n ≤ 2 * n + 1`. -/
theorem contDiff_cosSinKernel {φ : ℕ → ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1 / 4)
    (hφ_le : ∀ n, φ n ≤ 2 * n + 1) :
    ContDiff ℝ 2 (Function.uncurry (cosSinKernel φ r)) :=
  contDiff_tsum (v := fun _ n ↦ 18 * Real.pi ^ 2 * (4 * r) ^ n) (contDiff_cosSinTerm φ r)
    (fun _ _ ↦ (summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left _)
    (fun k n p hk ↦ norm_iteratedFDeriv_term_le hr0 hφ_le (by exact_mod_cast hk) n p)

/-- `ContDiffOn ℝ 2` smoothness of `cosSinKernel φ r` on `[0, 1]²`. -/
theorem contDiffOn_cosSinKernel {φ : ℕ → ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1 / 4)
    (hφ_le : ∀ n, φ n ≤ 2 * n + 1) :
    ContDiffOn ℝ 2 (Function.uncurry (cosSinKernel φ r)) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
  (contDiff_cosSinKernel hr0 hr hφ_le).contDiffOn

private lemma kernelC2Const_le_of_contDiff {κ : ℝ → ℝ → ℝ} {C : ℝ}
    (hκ : ContDiff ℝ 2 (Function.uncurry κ))
    (h0 : ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ 0 (Function.uncurry κ) p‖ ≤ C)
    (h1 : ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ 1 (Function.uncurry κ) p‖ ≤ C)
    (h2 : ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ 2 (Function.uncurry κ) p‖ ≤ C) :
    kernelC2Const κ ≤ C := by
  refine kernelC2Const_le_of_pointwiseMax_le fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ ?_
  have hdiff1 : Differentiable ℝ (Function.uncurry κ) := hκ.differentiable (by norm_num)
  have hdiff2 : Differentiable ℝ (fderiv ℝ (Function.uncurry κ)) :=
    (hκ.fderiv_right (by norm_num)).differentiable one_ne_zero
  have hf_fst : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 →
      derivWithin (fun t ↦ κ t b) (Set.Icc 0 1) a =
        fderiv ℝ (Function.uncurry κ) (a, b) (1, 0) := fun a b ha ↦ by
    have hL : HasDerivAt (fun t : ℝ ↦ (t, b)) ((1 : ℝ), (0 : ℝ)) a :=
      (hasDerivAt_id a).prodMk (hasDerivAt_const a b)
    exact ((hdiff1 (a, b)).hasFDerivAt.comp_hasDerivAt a hL).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one a ha)
  have hf_snd : ∀ a b : ℝ, b ∈ Set.Icc (0 : ℝ) 1 →
      derivWithin (κ a) (Set.Icc 0 1) b =
        fderiv ℝ (Function.uncurry κ) (a, b) (0, 1) := fun a b hb ↦ by
    have hR : HasDerivAt (fun t : ℝ ↦ (a, t)) ((0 : ℝ), (1 : ℝ)) b :=
      (hasDerivAt_const b a).prodMk (hasDerivAt_id b)
    exact ((hdiff1 (a, b)).hasFDerivAt.comp_hasDerivAt b hR).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one b hb)
  have h1_le : ∀ v : ℝ × ℝ, ‖v‖ ≤ 1 → |fderiv ℝ (Function.uncurry κ) (x, y) v| ≤ C := fun v hv ↦ by
    rw [← Real.norm_eq_abs]
    exact ((le_opNorm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hv)).trans
      ((norm_iteratedFDeriv_one _).symm.trans_le (h1 (x, y)))
  have h2_le : ∀ u v : ℝ × ℝ, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      |(fderiv ℝ (fderiv ℝ (Function.uncurry κ)) (x, y) u) v| ≤ C := fun u v hu hv ↦ by
    rw [← Real.norm_eq_abs]
    calc _ ≤ ‖fderiv ℝ (fderiv ℝ (Function.uncurry κ)) (x, y) u‖ * ‖v‖ := le_opNorm _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ (Function.uncurry κ)) (x, y)‖ * ‖u‖) * 1 := by
          gcongr; exact le_opNorm _ _
      _ ≤ ‖fderiv ℝ (fderiv ℝ (Function.uncurry κ)) (x, y)‖ * 1 * 1 := by gcongr
      _ = ‖iteratedFDeriv ℝ 2 (Function.uncurry κ) (x, y)‖ := by
          rw [mul_one, mul_one, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
      _ ≤ C := h2 (x, y)
  have h10 : ‖((1 : ℝ), (0 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
  have h01 : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
  have hd2_dir : ∀ {γ : ℝ → ℝ × ℝ} {t₀ : ℝ} {u v : ℝ × ℝ},
      t₀ ∈ Set.Icc (0 : ℝ) 1 → γ t₀ = (x, y) → HasDerivAt γ u t₀ → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      |derivWithin (fun t ↦ fderiv ℝ (Function.uncurry κ) (γ t) v) (Set.Icc 0 1) t₀| ≤ C := by
    intro γ t₀ u v ht₀ hγ0 hγ hu hv
    have hd := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt t₀
      ((hdiff2 (γ t₀)).hasFDerivAt.comp_hasDerivAt t₀ hγ)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one t₀ ht₀)
    exact (Eq.le (congrArg abs hd)).trans (by rw [hγ0]; exact h2_le u v hu hv)
  have hL : HasDerivAt (fun t : ℝ ↦ (t, y)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  have hR : HasDerivAt (fun t : ℝ ↦ (x, t)) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  rw [kernelC2PointwiseMax_apply]
  refine max_le (max_le ?_ (max_le ?_ ?_)) (max_le ?_ (max_le ?_ ?_))
  · simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h0 (x, y)
  · rw [hf_fst x y hx]; exact h1_le (1, 0) h10
  · rw [hf_snd x y hy]; exact h1_le (0, 1) h01
  · rw [iteratedDerivWithin_succ, iteratedDerivWithin_one,
      derivWithin_congr (fun t ht ↦ hf_fst t y ht) (hf_fst x y hx)]
    exact hd2_dir hx rfl hL h10 h10
  · rw [derivWithin_congr (fun t _ ↦ hf_snd t y hy) (hf_snd x y hy)]
    exact hd2_dir hx rfl hL h10 h01
  · rw [iteratedDerivWithin_succ, iteratedDerivWithin_one,
      derivWithin_congr (fun t ht ↦ hf_snd x t ht) (hf_snd x y hy)]
    exact hd2_dir hy rfl hR h01 h01

/-- Explicit upper bound on `kernelC2Const (cosSinKernel φ r)` for `0 ≤ r < 1 / 4` and
`φ n ≤ 2 * n + 1`. -/
theorem kernelC2Const_cosSinKernel_le {φ : ℕ → ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1 / 4)
    (hφ_le : ∀ n, φ n ≤ 2 * n + 1) :
    kernelC2Const (cosSinKernel φ r) ≤ 18 * Real.pi ^ 2 / (1 - 4 * r) := by
  have hsumm : Summable (fun n : ℕ ↦ 18 * Real.pi ^ 2 * (4 * r) ^ n) :=
    (summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left _
  have htsum_eq : ∑' n : ℕ, 18 * Real.pi ^ 2 * (4 * r) ^ n = 18 * Real.pi ^ 2 / (1 - 4 * r) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by linarith) (by linarith), div_eq_mul_inv]
  have hbound : ∀ k : ℕ, k ≤ 2 → ∀ p : ℝ × ℝ,
      ‖iteratedFDeriv ℝ k (Function.uncurry (cosSinKernel φ r)) p‖ ≤
        18 * Real.pi ^ 2 / (1 - 4 * r) := fun k hk p ↦ by
    have hts := iteratedFDeriv_tsum_apply (v := fun _ n ↦ 18 * Real.pi ^ 2 * (4 * r) ^ n)
      (contDiff_cosSinTerm φ r) (fun _ _ ↦ hsumm)
      (fun j n q hj ↦ norm_iteratedFDeriv_term_le hr0 hφ_le (by exact_mod_cast hj) n q)
      (by exact_mod_cast hk) p
    have hns : Summable (fun n : ℕ ↦ ‖iteratedFDeriv ℝ k
        (fun q : ℝ × ℝ ↦ r ^ n * cosMode n q.1 * sinBasisFun (φ n) q.2) p‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun n ↦ norm_iteratedFDeriv_term_le hr0 hφ_le hk n p) hsumm
    rw [show Function.uncurry (cosSinKernel φ r) =
      fun q : ℝ × ℝ ↦ ∑' n : ℕ, r ^ n * cosMode n q.1 * sinBasisFun (φ n) q.2 from rfl, hts,
      ← htsum_eq]
    exact (norm_tsum_le_tsum_norm hns).trans
      (hns.tsum_le_tsum (fun n ↦ norm_iteratedFDeriv_term_le hr0 hφ_le hk n p) hsumm)
  exact kernelC2Const_le_of_contDiff (contDiff_cosSinKernel hr0 hr hφ_le)
    (hbound 0 (by omega)) (hbound 1 (by omega)) (hbound 2 le_rfl)

private lemma kernelC2Const_cosSinKernel_hundredth_le {φ : ℕ → ℕ} (hφ_le : ∀ n, φ n ≤ 2 * n + 1) :
    kernelC2Const (cosSinKernel φ (1 / 100)) ≤ 300 := by
  have h1 := kernelC2Const_cosSinKernel_le (φ := φ) (r := 1 / 100)
    (by norm_num) (by norm_num) hφ_le
  have hpi : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
  norm_num at h1; linarith

/-! ### Operator Action, Exact Singular Values, and Right-Singular Family -/

private lemma integral_cosSinKernel_mul_sinBasisFun {φ : ℕ → ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1)
    (x : ℝ) (k : ℕ) :
    ∫ y in (0 : ℝ)..1, cosSinKernel φ r x y * sinBasisFun k y =
      ∑' n : ℕ, r ^ n * cosMode n x * (if φ n = k then 1 else 0) := by
  have hterm : ∀ y : ℝ, cosSinKernel φ r x y * sinBasisFun k y =
      ∑' n : ℕ, r ^ n * cosMode n x * (sinBasisFun (φ n) y * sinBasisFun k y) := fun y ↦ by
    rw [cosSinKernel_apply, ← tsum_mul_right]; exact tsum_congr fun n ↦ by ring
  simp_rw [hterm, intervalIntegral.integral_of_le zero_le_one]
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable
      (fun y : ℝ ↦ r ^ n * cosMode n x * (sinBasisFun (φ n) y * sinBasisFun k y))
      (volume.restrict (Set.Ioc 0 1)) := fun n ↦
    (continuous_const.mul ((continuous_sinBasisFun (φ n)).mul
      (continuous_sinBasisFun k))).aestronglyMeasurable
  have hnorm_le : ∀ n : ℕ, ∀ y : ℝ,
      ‖r ^ n * cosMode n x * (sinBasisFun (φ n) y * sinBasisFun k y)‖ ≤ 4 * r ^ n := fun n y ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hr0 n)]
    have hsin : ∀ m, |sinBasisFun m y| ≤ Real.sqrt 2 := fun m ↦ by
      rw [sinBasisFun_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_sin_le_one _)
    have hprod_le : |cosMode n x| * (|sinBasisFun (φ n) y| * |sinBasisFun k y|) ≤ 4 :=
      calc _ ≤ Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt 2) := by
            gcongr <;> [exact abs_cosMode_le n x; exact hsin (φ n); exact hsin k]
        _ = 2 * Real.sqrt 2 := by rw [← mul_assoc, Real.mul_self_sqrt (by norm_num)]
        _ ≤ 2 * 2 := by gcongr; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        _ = 4 := by norm_num
    nlinarith [pow_nonneg hr0 n]
  have hlintegral_ne_top :
      ∑' n : ℕ, ∫⁻ y in Set.Ioc (0 : ℝ) 1,
        ‖r ^ n * cosMode n x * (sinBasisFun (φ n) y * sinBasisFun k y)‖ₑ ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun n ↦
      calc _ ≤ ∫⁻ _y in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (4 * r ^ n) :=
            lintegral_mono fun y ↦ by
              rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hnorm_le n y)
        _ = ENNReal.ofReal (4 * r ^ n) := by
            rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one])
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
      ((summable_geometric_of_lt_one hr0 hr).mul_left 4)]
    exact ENNReal.ofReal_ne_top
  rw [MeasureTheory.integral_tsum hmeas hlintegral_ne_top]
  refine tsum_congr fun n ↦ ?_
  rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
    integral_sinBasisFun_mul_sinBasisFun]

private lemma integral_cosSinKernel_mul_sinBasisFun_mem {φ : ℕ → ℕ} {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < 1) (hφ : Function.Injective φ) (x : ℝ) (n : ℕ) :
    ∫ y in (0 : ℝ)..1, cosSinKernel φ r x y * sinBasisFun (φ n) y = r ^ n * cosMode n x := by
  rw [integral_cosSinKernel_mul_sinBasisFun hr0 hr x (φ n)]
  have hite : (fun m : ℕ ↦ r ^ m * cosMode m x * (if φ m = φ n then 1 else 0)) =
      fun m : ℕ ↦ if m = n then r ^ n * cosMode n x else 0 := by
    ext m; by_cases hmn : m = n
    · subst hmn; simp
    · have hne : φ m ≠ φ n := fun h ↦ hmn (hφ h); simp [hmn, hne]
  rw [hite, tsum_ite_eq]

/-- Action of `fredholmOp (cosSinKernel φ r) hκ` on modes in `Set.range φ`. -/
theorem fredholmOp_cosSinKernel_sinBasisL2_mem {φ : ℕ → ℕ} {r C_K : ℝ} (hr0 : 0 ≤ r) (hr : r < 1)
    (hφ : Function.Injective φ) (hκ : IsC2KernelBound (cosSinKernel φ r) C_K) (n : ℕ) :
    fredholmOp (cosSinKernel φ r) hκ (sinBasisL2 (φ n)) = r ^ n • cosModeL2 n := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fredholmOp (cosSinKernel φ r) hκ (sinBasisL2 (φ n)),
    Lp.coeFn_smul (r ^ n) (cosModeL2 n), coeFn_cosModeL2 n] with x hx hsmul hcos
  rw [hx, intervalIntegral_mul_ae_eq (coeFn_sinBasisL2 (φ n)),
    integral_cosSinKernel_mul_sinBasisFun_mem hr0 hr hφ x n, hsmul, Pi.smul_apply, hcos,
    smul_eq_mul]

/-- Action of `fredholmOp (cosSinKernel φ r) hκ` on modes outside `Set.range φ`. -/
theorem fredholmOp_cosSinKernel_sinBasisL2_notMem {φ : ℕ → ℕ} {r C_K : ℝ} (hr0 : 0 ≤ r)
    (hr : r < 1) (hκ : IsC2KernelBound (cosSinKernel φ r) C_K) {k : ℕ} (hk : k ∉ Set.range φ) :
    fredholmOp (cosSinKernel φ r) hκ (sinBasisL2 k) = 0 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fredholmOp (cosSinKernel φ r) hκ (sinBasisL2 k),
    Lp.coeFn_zero ℝ 2 unitIccMeasure] with x hx hzero
  rw [hx, intervalIntegral_mul_ae_eq (coeFn_sinBasisL2 k),
    integral_cosSinKernel_mul_sinBasisFun hr0 hr x k, hzero, Pi.zero_apply]
  have h0 : ∀ m : ℕ, r ^ m * cosMode m x * (if φ m = k then 1 else 0) = 0 := fun m ↦ by
    have hne : φ m ≠ k := fun h ↦ hk ⟨m, h⟩; simp [hne]
  simp [h0]

/-- Action of $K^* K$ on `sinBasisL2 (φ n)` for `cosSinKernel φ r`. -/
theorem adjoint_comp_fredholmOp_cosSinKernel_sinBasisL2_mem {φ : ℕ → ℕ} {r C_K : ℝ} (hr0 : 0 ≤ r)
    (hr : r < 1) (hφ : Function.Injective φ) (hκ : IsC2KernelBound (cosSinKernel φ r) C_K)
    (n : ℕ) :
    ((fredholmOp (cosSinKernel φ r) hκ).adjoint.comp (fredholmOp (cosSinKernel φ r) hκ))
        (sinBasisL2 (φ n)) = (r ^ n) ^ 2 • sinBasisL2 (φ n) := by
  refine sinBasisL2.repr.injective (lp.ext (funext fun i ↦ ?_))
  rw [sinBasisL2.repr_apply_apply, sinBasisL2.repr_apply_apply, comp_apply, adjoint_inner_right,
    inner_smul_right]
  by_cases hi : i ∈ Set.range φ
  · rcases hi with ⟨m, rfl⟩
    rw [fredholmOp_cosSinKernel_sinBasisL2_mem hr0 hr hφ hκ m,
      fredholmOp_cosSinKernel_sinBasisL2_mem hr0 hr hφ hκ n,
      inner_smul_left, inner_smul_right, conj_trivial]
    by_cases hmn : m = n
    · subst hmn
      simp only [real_inner_self_eq_norm_sq, orthonormal_cosModeL2.1 m,
        sinBasisL2.orthonormal.1 (φ m)]; ring
    · rw [orthonormal_cosModeL2.inner_eq_zero hmn,
        sinBasisL2.orthonormal.inner_eq_zero (fun h ↦ hmn (hφ h))]; simp
  · rw [fredholmOp_cosSinKernel_sinBasisL2_notMem hr0 hr hκ hi, inner_zero_left,
      sinBasisL2.orthonormal.inner_eq_zero (fun h ↦ hi ⟨n, h.symm⟩), mul_zero]

/-- Exact singular values $\sigma_n(K) = r^n$ of `fredholmOp (cosSinKernel φ r) hκ`. -/
theorem singularValue_fredholmOp_cosSinKernel {φ : ℕ → ℕ} {r C_K : ℝ} (hr0 : 0 ≤ r) (hr : r < 1)
    (hφ : Function.Injective φ) (hκ : IsC2KernelBound (cosSinKernel φ r) C_K) (n : ℕ) :
    ((fredholmOp (cosSinKernel φ r) hκ).singularValue n : ℝ) = r ^ n := by
  let K := fredholmOp (cosSinKernel φ r) hκ
  have hpair : Pairwise fun i j : ℕ ↦ ⟪K (sinBasisL2 i), K (sinBasisL2 j)⟫_ℝ = 0 := by
    intro i j hij
    by_cases hi : i ∈ Set.range φ
    · rcases hi with ⟨a, rfl⟩
      by_cases hj : j ∈ Set.range φ
      · rcases hj with ⟨b, rfl⟩
        rw [fredholmOp_cosSinKernel_sinBasisL2_mem hr0 hr hφ hκ a,
          fredholmOp_cosSinKernel_sinBasisL2_mem hr0 hr hφ hκ b, inner_smul_left,
          inner_smul_right, conj_trivial,
          orthonormal_cosModeL2.inner_eq_zero (fun h ↦ hij (congrArg φ h)), mul_zero, mul_zero]
      · rw [fredholmOp_cosSinKernel_sinBasisL2_notMem hr0 hr hκ hj, inner_zero_right]
    · rw [fredholmOp_cosSinKernel_sinBasisL2_notMem hr0 hr hκ hi, inner_zero_left]
  have hnorm_mem : ∀ m : ℕ, ‖K (sinBasisL2 (φ m))‖ = r ^ m := fun m ↦ by
    rw [fredholmOp_cosSinKernel_sinBasisL2_mem hr0 hr hφ hκ m, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hr0 m), orthonormal_cosModeL2.1 m, mul_one]
  refine le_antisymm ?_ ?_
  · exact NNReal.coe_le_coe.mpr (sinBasisL2.singularValue_le_of_pairwise_inner_eq_zero hpair
      (s := (Finset.range n).image φ) (by rw [Finset.card_image_of_injective _ hφ,
        Finset.card_range]) (c := ⟨r ^ n, pow_nonneg hr0 n⟩) fun i hi ↦ by
        by_cases hmem : i ∈ Set.range φ
        · rcases hmem with ⟨m, rfl⟩
          have hnm : n ≤ m := by
            by_contra! hlt; exact hi (Finset.mem_image_of_mem φ (Finset.mem_range.mpr hlt))
          rw [hnorm_mem m]; exact pow_le_pow_of_le_one hr0 hr.le hnm
        · rw [fredholmOp_cosSinKernel_sinBasisL2_notMem hr0 hr hκ hmem, norm_zero]
          exact pow_nonneg hr0 n)
  · exact sinBasisL2.le_singularValue_of_pairwise_inner_eq_zero hpair
      (s := (Finset.range (n + 1)).image φ)
      (by rw [Finset.card_image_of_injective _ hφ, Finset.card_range]; omega) fun i hi ↦ by
        rcases Finset.mem_image.mp hi with ⟨m, hm, rfl⟩
        rw [hnorm_mem m]
        exact pow_le_pow_of_le_one hr0 hr.le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))

/-- `fun n ↦ sinBasisL2 (φ n)` is an exact right-singular eigenfamily for
`fredholmOp (cosSinKernel φ r) hκ`. -/
theorem isRightSingularFamily_cosSinKernel {φ : ℕ → ℕ} {r C_K : ℝ} (hr0 : 0 ≤ r) (hr : r < 1)
    (hφ : Function.Injective φ) (hκ : IsC2KernelBound (cosSinKernel φ r) C_K) :
    IsRightSingularFamily (fredholmOp (cosSinKernel φ r) hκ) (fun n ↦ sinBasisL2 (φ n)) := by
  rw [isRightSingularFamily_iff]
  refine ⟨sinBasisL2.orthonormal.comp φ hφ, fun n ↦ ?_, fun x hx ↦ ?_⟩
  · rw [adjoint_comp_fredholmOp_cosSinKernel_sinBasisL2_mem hr0 hr hφ hκ n,
      singularValue_fredholmOp_cosSinKernel hr0 hr hφ hκ n]
  · have hx_sum : HasSum (fun k : ℕ ↦ ⟪sinBasisL2 k, x⟫_ℝ • sinBasisL2 k) x := by
      simpa only [sinBasisL2.repr_apply_apply] using sinBasisL2.hasSum_repr x
    exact (hφ.hasSum_iff fun k hk ↦ by
      have hker : sinBasisL2 k ∈ LinearMap.ker (fredholmOp (cosSinKernel φ r) hκ :
          Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure) :=
        fredholmOp_cosSinKernel_sinBasisL2_notMem hr0 hr hκ hk
      rw [(Submodule.mem_orthogonal _ _).mp hx _ hker, zero_smul]).mpr hx_sum

/-! ### Full-Rank Semi-Discrete Operator via Trigonometric Span and Vandermonde -/

private lemma cos_pow_mem_span_cos_nat_mul (d : ℕ) :
    (fun θ : ℝ ↦ Real.cos θ ^ d) ∈
      Submodule.span ℝ (Set.range fun n : ℕ ↦ fun θ : ℝ ↦ Real.cos ((n : ℝ) * θ)) := by
  let S : Submodule ℝ (ℝ → ℝ) :=
    Submodule.span ℝ (Set.range fun n : ℕ ↦ fun θ : ℝ ↦ Real.cos ((n : ℝ) * θ))
  change (fun θ : ℝ ↦ Real.cos θ ^ d) ∈ S
  have hmul_cos : ∀ f ∈ S, (fun θ : ℝ ↦ f θ * Real.cos θ) ∈ S := fun f hf ↦ by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨n, rfl⟩
      cases n with
      | zero =>
        rw [show (fun θ : ℝ ↦ Real.cos (((0 : ℕ) : ℝ) * θ) * Real.cos θ) =
          fun θ : ℝ ↦ Real.cos (((1 : ℕ) : ℝ) * θ) from funext fun θ ↦ by simp]
        exact Submodule.subset_span ⟨1, rfl⟩
      | succ k =>
        have h2 : (fun θ : ℝ ↦ Real.cos (((k + 1 : ℕ) : ℝ) * θ) * Real.cos θ) =
            (1 / 2 : ℝ) • (fun θ : ℝ ↦ Real.cos (((k + 2 : ℕ) : ℝ) * θ)) +
              (1 / 2 : ℝ) • (fun θ : ℝ ↦ Real.cos ((k : ℝ) * θ)) := funext fun θ ↦ by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hadd : ((k + 2 : ℕ) : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
          have hsub : (k : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
          rw [hadd, hsub, Real.cos_add, Real.cos_sub]; ring
        rw [h2]
        exact S.add_mem (S.smul_mem _ (Submodule.subset_span ⟨k + 2, rfl⟩))
          (S.smul_mem _ (Submodule.subset_span ⟨k, rfl⟩))
    · convert S.zero_mem using 1; ext θ; simp
    · intro f g _ _ hf' hg'; convert S.add_mem hf' hg' using 1; ext θ; simp [add_mul]
    · intro c f _ hf'; convert S.smul_mem c hf' using 1; ext θ; simp [mul_assoc]
  induction d with
  | zero =>
    rw [show (fun θ : ℝ ↦ Real.cos θ ^ 0) = fun θ : ℝ ↦ Real.cos (((0 : ℕ) : ℝ) * θ)
      from funext fun θ ↦ by simp]
    exact Submodule.subset_span ⟨0, rfl⟩
  | succ k ih => simpa only [pow_succ] using hmul_cos _ ih

/-- Assumption `\ref{a1}` (`IsFullRankC2Kernel`): for every quadrature level $m \ge 1$,
`cosSinKernel φ r` is $C^2$ and its semi-discrete operator `normSemiDiscreteOp` has full rank. -/
theorem isFullRankC2Kernel_cosSinKernel {φ : ℕ → ℕ} {r : ℝ} (hr0 : 0 < r) (hr : r < 1 / 4)
    (hφ : Function.Injective φ) (hφ_le : ∀ n, φ n ≤ 2 * n + 1) {m : ℕ} (hm : 1 ≤ m) :
    IsFullRankC2Kernel (cosSinKernel φ r) m := by
  rw [isFullRankC2Kernel_iff]
  have hcont := contDiffOn_cosSinKernel hr0.le hr hφ_le
  refine ⟨hcont, ?_⟩
  let hκ := isC2KernelBound_kernelC2Const hcont
  let Km := normSemiDiscreteOp (cosSinKernel φ r) hκ m
  suffices hbot : (LinearMap.range (Km : Lp ℝ 2 unitIccMeasure →ₗ[ℝ]
      EuclideanSpace ℝ (Fin m)))ᗮ = ⊥ by
    simpa [Submodule.orthogonal_orthogonal] using congrArg Submodule.orthogonal hbot
  rw [Submodule.eq_bot_iff]; intro α hα
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hcos_sum : ∀ n : ℕ,
      ∑ l : Fin m, Real.cos ((n : ℝ) * (Real.pi * midpointGrid m l)) * α l = 0 := fun n ↦ by
    have hinner : ⟪Km (sinBasisL2 (φ n)), α⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hα _ ⟨sinBasisL2 (φ n), rfl⟩
    rw [PiLp.inner_apply] at hinner
    have hfactor : ∑ l : Fin m, ⟪Km (sinBasisL2 (φ n)) l, α l⟫_ℝ =
        (r ^ n / Real.sqrt (m : ℝ)) * ∑ l : Fin m, cosMode n (midpointGrid m l) * α l := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, normSemiDiscreteOp_apply,
        intervalIntegral_mul_ae_eq (coeFn_sinBasisL2 (φ n)),
        integral_cosSinKernel_mul_sinBasisFun_mem hr0.le (by linarith) hφ]; ring
    rw [hfactor, mul_eq_zero] at hinner
    have hmode := hinner.resolve_left (by positivity : r ^ n / Real.sqrt (m : ℝ) ≠ 0)
    cases n with
    | zero => simpa [cosMode_zero] using hmode
    | succ k =>
      have hsqrt : ∑ l : Fin m, cosMode (k + 1) (midpointGrid m l) * α l =
          Real.sqrt 2 *
            ∑ l : Fin m, Real.cos (((k + 1 : ℕ) : ℝ) * (Real.pi * midpointGrid m l)) * α l := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [cosMode_succ]; ring
      rw [hsqrt, mul_eq_zero] at hmode
      exact hmode.resolve_left (Real.sqrt_ne_zero'.mpr (by norm_num))
  let x : Fin m → ℝ := fun l ↦ Real.cos (Real.pi * midpointGrid m l)
  have hpow_sum : ∀ d : ℕ, ∑ l : Fin m, x l ^ d * α l = 0 := fun d ↦ by
    let L : (ℝ → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun f ↦ ∑ l : Fin m, f (Real.pi * midpointGrid m l) * α l
        map_add' := fun f g ↦ by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c f ↦ by simp [Finset.mul_sum, mul_assoc] }
    change L (fun θ ↦ Real.cos θ ^ d) = 0
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hf hg ↦ by rw [map_add, hf, hg, add_zero])
      (fun c _ _ hf ↦ by rw [map_smul, hf, smul_zero]) (cos_pow_mem_span_cos_nat_mul d)
    rintro _ ⟨n, rfl⟩; exact hcos_sum n
  have hmulVec : (Matrix.vandermonde x).transpose.mulVec α.ofLp = 0 := by
    ext j; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.zero_apply]; exact hpow_sum j.1
  have hx_inj : Function.Injective x := fun i j hij ↦ by
    have hmem : ∀ l : Fin m, Real.pi * midpointGrid m l ∈ Set.Icc (0 : ℝ) Real.pi := fun l ↦ by
      have hIoo := midpointGrid_mem_Ioo m l
      exact ⟨by nlinarith [Real.pi_pos, hIoo.1], by nlinarith [Real.pi_pos, hIoo.2]⟩
    have hlt_map : ∀ a b : Fin m, a < b →
        Real.pi * midpointGrid m a < Real.pi * midpointGrid m b := fun a b hab ↦
      mul_lt_mul_of_pos_left (by
        rw [midpointGrid_apply, midpointGrid_apply]
        have hab' : (a.1 : ℝ) < (b.1 : ℝ) := Nat.cast_lt.mpr hab
        exact div_lt_div_of_pos_right (by linarith) (by positivity)) Real.pi_pos
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact absurd hij (Real.strictAntiOn_cos (hmem i) (hmem j) (hlt_map i j hlt)).ne'
    · exact heq
    · exact absurd hij.symm (Real.strictAntiOn_cos (hmem j) (hmem i) (hlt_map j i hgt)).ne'
  have hdet_ne : (Matrix.vandermonde x).transpose.det ≠ 0 := by
    rw [Matrix.det_transpose]; exact Matrix.det_vandermonde_ne_zero_iff.mpr hx_inj
  have hvec0 : α.ofLp = 0 := by
    have hinv := congrArg ((Matrix.vandermonde x).transpose⁻¹.mulVec) hmulVec
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_ne),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
  exact WithLp.ofLp_injective 2 (by simpa using hvec0)

/-! ### Cutoff Lower Bound for Geometric Singular Values at $r = 1 / 100$ -/

private lemma belowSpectralCutoff_of_geom_hundredth {φ : ℕ → ℕ} {C_K : ℝ}
    (hφ : Function.Injective φ) (hφ_le : ∀ n, φ n ≤ 2 * n + 1)
    (hκ : IsC2KernelBound (cosSinKernel φ (1 / 100)) C_K) {m : ℕ} (hm : 30000 ≤ m) :
    BelowSpectralCutoff (fun n ↦ ((fredholmOp (cosSinKernel φ (1 / 100)) hκ).singularValue n : ℝ))
      (kernelC2Const (cosSinKernel φ (1 / 100))) m 0 := by
  let σ : ℕ → ℝ := fun n ↦ ((fredholmOp (cosSinKernel φ (1 / 100)) hκ).singularValue n : ℝ)
  have hσ : ∀ n : ℕ, σ n = (1 / 100 : ℝ) ^ n := fun n ↦
    singularValue_fredholmOp_cosSinKernel (by norm_num) (by norm_num) hφ hκ n
  have hset0 : {i : ℕ | σ i = σ 0} = {0} := by
    ext i; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hσ]
    refine ⟨fun hi ↦ ?_, fun hi ↦ by subst hi; rfl⟩
    by_contra hne
    have hlt : (1 / 100 : ℝ) ^ i < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hne
    simp only [pow_zero] at hi; linarith
  have hmin0 : specGroupMin σ 0 = 0 := by rw [specGroupMin_def, hset0]; simp
  have hmax0 : specGroupMax σ 0 = 0 := by rw [specGroupMax_def, hset0]; simp
  have hgap0 : specGap σ 0 = 1 - (1 / 100 : ℝ) ^ 2 := by
    rw [specGap_def, ite_eq_left_iff.mpr (fun h ↦ (h hmin0).elim), hmax0, hσ 0, hσ 1]; norm_num
  have hmult0 : specMaxMult σ 0 = 1 := by rw [specMaxMult_def]; simp [hmin0, hmax0]
  have hCK_le := kernelC2Const_cosSinKernel_hundredth_le hφ_le
  have hCK_nn : 0 ≤ kernelC2Const (cosSinKernel φ (1 / 100)) :=
    (isC2KernelBound_kernelC2Const
      (contDiffOn_cosSinKernel (by norm_num) (by norm_num) hφ_le)).nonneg
  change BelowSpectralCutoff σ (kernelC2Const (cosSinKernel φ (1 / 100))) m 0
  rw [belowSpectralCutoff_iff]; intro i hi
  have hi0 : i = 0 := Nat.le_zero.mp hi; subst hi0
  have hm_real : (30000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  refine ⟨by rw [hσ 0]; norm_num, by rw [hgap0]; norm_num, max_lt ?_ ?_⟩
  · have hden : (0 : ℝ) < 3 * specGap σ 0 * (m : ℝ) ^ 2 := by rw [hgap0]; positivity
    rw [div_lt_one hden, hgap0]; have hsq := pow_le_pow_left₀ hCK_nn hCK_le 2; nlinarith
  · have hden : (0 : ℝ) < specGap σ 0 * σ 0 * (m : ℝ) ^ 2 := by rw [hgap0, hσ 0]; positivity
    rw [div_lt_one hden, hgap0, hσ 0, hmult0]
    have hcube := pow_le_pow_left₀ hCK_nn hCK_le 3; push_cast; nlinarith

end ParametricKernel

/-! ### Concrete Specializations: Non-Injective and Injective Full-Rank $C^2$ Kernels -/

section ConcreteKernels

/-- Infinite-rank $C^\infty$ full-rank kernel with `sinBasisL2 0 ∈ ker K \ {0}`:
$\kappa(x, y) = \sum_{n=0}^{\infty} 100^{-n} u_n(x) v_{2n + 1}(y)$. -/
def nonInjectiveC2Kernel (x y : ℝ) : ℝ := cosSinKernel (fun n ↦ 2 * n + 1) (1 / 100) x y
theorem nonInjectiveC2Kernel_def :
    nonInjectiveC2Kernel = cosSinKernel (fun n ↦ 2 * n + 1) (1 / 100) := by rfl
private lemma injective_two_mul_add_one : Function.Injective (fun n : ℕ ↦ 2 * n + 1) :=
  fun _ _ h ↦ by dsimp only at h; omega

/-- `nonInjectiveC2Kernel` is `ContDiff ℝ 2` on `ℝ × ℝ`. -/
theorem contDiff_nonInjectiveC2Kernel : ContDiff ℝ 2 (Function.uncurry nonInjectiveC2Kernel) :=
  contDiff_cosSinKernel (by norm_num) (by norm_num) (fun _ ↦ le_rfl)
/-- `nonInjectiveC2Kernel` is `ContDiffOn ℝ 2` on `[0, 1]²`. -/
theorem contDiffOn_nonInjectiveC2Kernel :
    ContDiffOn ℝ 2 (Function.uncurry nonInjectiveC2Kernel) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
  contDiff_nonInjectiveC2Kernel.contDiffOn
/-- Explicit $C^2$ bound `kernelC2Const nonInjectiveC2Kernel ≤ 300`. -/
theorem kernelC2Const_nonInjectiveC2Kernel_le : kernelC2Const nonInjectiveC2Kernel ≤ 300 :=
  kernelC2Const_cosSinKernel_hundredth_le (fun _ ↦ le_rfl)
/-- `nonInjectiveC2Kernel` satisfies Assumption `\ref{a1}` (`IsFullRankC2Kernel`) for $m \ge 1$. -/
theorem isFullRankC2Kernel_nonInjectiveC2Kernel {m : ℕ} (hm : 1 ≤ m) :
    IsFullRankC2Kernel nonInjectiveC2Kernel m :=
  isFullRankC2Kernel_cosSinKernel (by norm_num) (by norm_num) injective_two_mul_add_one
    (fun _ ↦ le_rfl) hm
/-- Exact singular values $\sigma_n = 100^{-n}$ of `nonInjectiveC2Kernel`. -/
theorem singularValue_nonInjectiveC2Kernel {C_K : ℝ}
    (hκ : IsC2KernelBound nonInjectiveC2Kernel C_K) (n : ℕ) :
    ((fredholmOp nonInjectiveC2Kernel hκ).singularValue n : ℝ) = (1 / 100 : ℝ) ^ n :=
  singularValue_fredholmOp_cosSinKernel (by norm_num) (by norm_num) injective_two_mul_add_one hκ n
/-- Exact right-singular eigenfamily `fun n ↦ sinBasisL2 (2 * n + 1)` of `nonInjectiveC2Kernel`. -/
theorem isRightSingularFamily_nonInjectiveC2Kernel {C_K : ℝ}
    (hκ : IsC2KernelBound nonInjectiveC2Kernel C_K) :
    IsRightSingularFamily (fredholmOp nonInjectiveC2Kernel hκ) (fun n ↦ sinBasisL2 (2 * n + 1)) :=
  isRightSingularFamily_cosSinKernel (by norm_num) (by norm_num) injective_two_mul_add_one hκ
/-- `sinBasisL2 0` is a nonzero kernel element of `fredholmOp nonInjectiveC2Kernel`. -/
theorem sinBasisL2_zero_mem_ker_nonInjectiveC2Kernel {C_K : ℝ}
    (hκ : IsC2KernelBound nonInjectiveC2Kernel C_K) :
    sinBasisL2 0 ∈ LinearMap.ker (fredholmOp nonInjectiveC2Kernel hκ :
      Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure) :=
  fredholmOp_cosSinKernel_sinBasisL2_notMem (by norm_num) (by norm_num) hκ
    (by rintro ⟨n, hn⟩; dsimp only at hn; omega)
/-- `sinBasisL2 0` is orthogonal to every right-singular mode `sinBasisL2 (2 * n + 1)`. -/
theorem inner_sinBasisL2_zero_nonInjective_rightSing (n : ℕ) :
    ⟪sinBasisL2 0, sinBasisL2 (2 * n + 1)⟫_ℝ = 0 :=
  sinBasisL2.orthonormal.inner_eq_zero (by omega)
/-- For $m \ge 30000$, mode $0$ satisfies `BelowSpectralCutoff` for `nonInjectiveC2Kernel`. -/
theorem belowSpectralCutoff_nonInjectiveC2Kernel {C_K : ℝ}
    (hκ : IsC2KernelBound nonInjectiveC2Kernel C_K) {m : ℕ} (hm : 30000 ≤ m) :
    BelowSpectralCutoff (fun n ↦ ((fredholmOp nonInjectiveC2Kernel hκ).singularValue n : ℝ))
      (kernelC2Const nonInjectiveC2Kernel) m 0 :=
  belowSpectralCutoff_of_geom_hundredth injective_two_mul_add_one (fun _ ↦ le_rfl) hκ hm
/-- For $m \ge 30000$, `1 ≤ approxCutoffCount` holds for `nonInjectiveC2Kernel`. -/
theorem one_le_approxCutoffCount_nonInjectiveC2Kernel {C_K : ℝ}
    (hκ : IsC2KernelBound nonInjectiveC2Kernel C_K) {m : ℕ} (hm : 30000 ≤ m) :
    1 ≤ approxCutoffCount (fun n ↦ ((fredholmOp nonInjectiveC2Kernel hκ).singularValue n : ℝ))
      (kernelC2Const nonInjectiveC2Kernel) m := by
  have hκ0 := isC2KernelBound_kernelC2Const contDiffOn_nonInjectiveC2Kernel
  rw [fredholmOp_congr_bound nonInjectiveC2Kernel hκ hκ0]
  exact (le_approxCutoffCount_fredholmOp_iff hκ0 (by omega) le_rfl).mpr
    (belowSpectralCutoff_nonInjectiveC2Kernel hκ0 hm)

/-- Injective $C^\infty$ full-rank kernel:
$\kappa(x, y) = \sum_{n=0}^{\infty} 100^{-n} u_n(x) v_n(y)$. -/
def injectiveC2Kernel (x y : ℝ) : ℝ := cosSinKernel id (1 / 100) x y
theorem injectiveC2Kernel_def : injectiveC2Kernel = cosSinKernel id (1 / 100) := by rfl

/-- `injectiveC2Kernel` is `ContDiff ℝ 2` on `ℝ × ℝ`. -/
theorem contDiff_injectiveC2Kernel : ContDiff ℝ 2 (Function.uncurry injectiveC2Kernel) :=
  contDiff_cosSinKernel (by norm_num) (by norm_num) (fun n ↦ by simp; omega)
/-- `injectiveC2Kernel` is `ContDiffOn ℝ 2` on `[0, 1]²`. -/
theorem contDiffOn_injectiveC2Kernel :
    ContDiffOn ℝ 2 (Function.uncurry injectiveC2Kernel) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
  contDiff_injectiveC2Kernel.contDiffOn
/-- Explicit $C^2$ bound `kernelC2Const injectiveC2Kernel ≤ 300`. -/
theorem kernelC2Const_injectiveC2Kernel_le : kernelC2Const injectiveC2Kernel ≤ 300 :=
  kernelC2Const_cosSinKernel_hundredth_le (fun n ↦ by simp; omega)
/-- `injectiveC2Kernel` satisfies Assumption `\ref{a1}` (`IsFullRankC2Kernel`) for $m \ge 1$. -/
theorem isFullRankC2Kernel_injectiveC2Kernel {m : ℕ} (hm : 1 ≤ m) :
    IsFullRankC2Kernel injectiveC2Kernel m :=
  isFullRankC2Kernel_cosSinKernel (by norm_num) (by norm_num) Function.injective_id
    (fun n ↦ by simp; omega) hm
/-- Exact singular values $\sigma_n = 100^{-n}$ of `injectiveC2Kernel`. -/
theorem singularValue_injectiveC2Kernel {C_K : ℝ}
    (hκ : IsC2KernelBound injectiveC2Kernel C_K) (n : ℕ) :
    ((fredholmOp injectiveC2Kernel hκ).singularValue n : ℝ) = (1 / 100 : ℝ) ^ n :=
  singularValue_fredholmOp_cosSinKernel (by norm_num) (by norm_num) Function.injective_id hκ n
/-- Exact right-singular eigenfamily `sinBasisL2` of `injectiveC2Kernel`. -/
theorem isRightSingularFamily_injectiveC2Kernel {C_K : ℝ}
    (hκ : IsC2KernelBound injectiveC2Kernel C_K) :
    IsRightSingularFamily (fredholmOp injectiveC2Kernel hκ) (fun n ↦ sinBasisL2 n) :=
  isRightSingularFamily_cosSinKernel (by norm_num) (by norm_num) Function.injective_id hκ
/-- `fredholmOp injectiveC2Kernel hκ` is injective (`ker K = ⊥`). -/
theorem ker_injectiveC2Kernel_eq_bot {C_K : ℝ} (hκ : IsC2KernelBound injectiveC2Kernel C_K) :
    LinearMap.ker (fredholmOp injectiveC2Kernel hκ :
      Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro f hf
  have hKf : fredholmOp injectiveC2Kernel hκ f = 0 := hf
  refine sinBasisL2.repr.injective (lp.ext (funext fun n ↦ ?_))
  rw [sinBasisL2.repr_apply_apply, sinBasisL2.repr_apply_apply, inner_zero_right]
  have hadj := adjoint_comp_fredholmOp_cosSinKernel_sinBasisL2_mem (φ := id) (r := 1 / 100)
    (by norm_num) (by norm_num) Function.injective_id hκ n
  have hmul : ((1 / 100 : ℝ) ^ n) ^ 2 * ⟪sinBasisL2 n, f⟫_ℝ = 0 := by
    calc _ = ⟪((1 / 100 : ℝ) ^ n) ^ 2 • sinBasisL2 n, f⟫_ℝ := by rw [inner_smul_left, conj_trivial]
      _ = ⟪((fredholmOp injectiveC2Kernel hκ).adjoint.comp (fredholmOp injectiveC2Kernel hκ))
            (sinBasisL2 n), f⟫_ℝ := congrArg (⟪·, f⟫_ℝ) hadj.symm
      _ = ⟪fredholmOp injectiveC2Kernel hκ (sinBasisL2 n),
            fredholmOp injectiveC2Kernel hκ f⟫_ℝ := by rw [comp_apply, adjoint_inner_left]
      _ = 0 := by rw [hKf, inner_zero_right]
  exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
/-- For $m \ge 30000$, mode $0$ satisfies `BelowSpectralCutoff` for `injectiveC2Kernel`. -/
theorem belowSpectralCutoff_injectiveC2Kernel {C_K : ℝ}
    (hκ : IsC2KernelBound injectiveC2Kernel C_K) {m : ℕ} (hm : 30000 ≤ m) :
    BelowSpectralCutoff (fun n ↦ ((fredholmOp injectiveC2Kernel hκ).singularValue n : ℝ))
      (kernelC2Const injectiveC2Kernel) m 0 :=
  belowSpectralCutoff_of_geom_hundredth Function.injective_id (fun n ↦ by simp; omega) hκ hm
/-- For $m \ge 30000$, `1 ≤ approxCutoffCount` holds for `injectiveC2Kernel`. -/
theorem one_le_approxCutoffCount_injectiveC2Kernel {C_K : ℝ}
    (hκ : IsC2KernelBound injectiveC2Kernel C_K) {m : ℕ} (hm : 30000 ≤ m) :
    1 ≤ approxCutoffCount (fun n ↦ ((fredholmOp injectiveC2Kernel hκ).singularValue n : ℝ))
      (kernelC2Const injectiveC2Kernel) m := by
  have hκ0 := isC2KernelBound_kernelC2Const contDiffOn_injectiveC2Kernel
  rw [fredholmOp_congr_bound injectiveC2Kernel hκ hκ0]
  exact (le_approxCutoffCount_fredholmOp_iff hκ0 (by omega) le_rfl).mpr
    (belowSpectralCutoff_injectiveC2Kernel hκ0 hm)

end ConcreteKernels

end Papers.arxiv_2401_16250
