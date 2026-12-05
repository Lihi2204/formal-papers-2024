module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan José Rodríguez-Aldavero, Paula
   García-Molina, Luca Tagliacozzo, Juan José García-Ripoll, "Approximation and composition of
   functions in quantized tensor trains via orthogonal polynomial expansions", arXiv:2407.09609
   (v3), https://arxiv.org/abs/2407.09609v3, DOI: https://doi.org/10.1016/j.laa.2026.08.022.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09609.NonlinearAlgebra
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Benchmark Test Functions, Separable QTT Encodings, and Sampled Error Estimation

This module formalizes the Section IV benchmark test functions and separable tensor-product QTT
encodings together with Appendix C of `arXiv:2407.09609v3`:

1. **Univariate and multivariate benchmark functions**: $f_G, f_O, f_A, f_S$,
   $\mathcal{G}_{\mathrm{product}}(\mathbf{x}) = \exp(-\sum_{i=1}^m x_i^2)$,
   $\mathcal{G}_{\mathrm{squeezed}}(\mathbf{x}) = \exp(-[\sum_{i=1}^m x_i]^2)$,
   $\mathcal{G}_{\mathrm{quartic}}(\mathbf{x}) =
   \exp(-[\sum_{i=1}^m x_i^4 + \lambda \sum_{j < i} x_i^2 x_j^2])$, and $f_{A,m}, f_{S,m}$,
   together with separable factorizations, positivity and $[0, 1]$ bounds, quartic potential
   identities, and composition decompositions.
2. **Separable bivariate QTT tensor products**: explicit serial and interleaved QTT decompositions
   for separable bivariate functions $g(x_0, x_1) = f_1(x_0) f_2(x_1)$ (including
   `productGaussianBench 2`) constructed from `serialTensorProdTT` and `interleavedTensorProdTT`.
3. **Sampled $L^\infty$ and transfer-matrix $L^2$ error estimation (Appendix C)**: monotonic
   subtensor $L^\infty$ error `sampledLinftyError`, sequential transfer-matrix contraction
   `mpsSum` (`mpsSum T = ∑ i, T.eval i`), MPS inner product `mpsInnerProd`, and exact squared
   $\ell^2$ distance identity `sum_sub_sq_eq_mpsInnerProd`.

## Main declarations

* `Papers.arxiv_2407_09609.gaussianBench`, `Papers.arxiv_2407_09609.oscillatoryBench`,
  `Papers.arxiv_2407_09609.absBench`, `Papers.arxiv_2407_09609.heavisideStep`,
  `Papers.arxiv_2407_09609.stepBench`, `Papers.arxiv_2407_09609.productGaussianBench`,
  `Papers.arxiv_2407_09609.productGaussianBench_pos`,
  `Papers.arxiv_2407_09609.productGaussianBench_le_one`,
  `Papers.arxiv_2407_09609.squeezedGaussianBench`,
  `Papers.arxiv_2407_09609.squeezedGaussianBench_pos`,
  `Papers.arxiv_2407_09609.squeezedGaussianBench_le_one`,
  `Papers.arxiv_2407_09609.quarticPotentialArg`,
  `Papers.arxiv_2407_09609.quarticPotentialBench`,
  `Papers.arxiv_2407_09609.quarticPotentialBench_eq_exp_neg`,
  `Papers.arxiv_2407_09609.quarticPotentialBench_zero_coupling`,
  `Papers.arxiv_2407_09609.two_mul_sum_Iio_sq_mul_sq`,
  `Papers.arxiv_2407_09609.quarticPotentialArg_eq_sq_sum_sq`,
  `Papers.arxiv_2407_09609.quarticPotentialArg_nonneg`,
  `Papers.arxiv_2407_09609.quarticPotentialArg_le_of_mem_Icc`,
  `Papers.arxiv_2407_09609.quarticPotentialBench_pos`,
  `Papers.arxiv_2407_09609.quarticPotentialBench_le_one`,
  `Papers.arxiv_2407_09609.multivariateAbsBench`,
  `Papers.arxiv_2407_09609.multivariateStepBench`.
* `Papers.arxiv_2407_09609.admitsTTWithRanks_qttBivariateSerial_mul`,
  `Papers.arxiv_2407_09609.admitsTTWithRanks_qttBivariateInterleaved_mul`.
* `Papers.arxiv_2407_09609.sampledLinftyError`,
  `Papers.arxiv_2407_09609.sampledLinftyError_mono`,
  `Papers.arxiv_2407_09609.sampledLinftyError_le_univ`,
  `Papers.arxiv_2407_09609.mpsSum`, `Papers.arxiv_2407_09609.mpsSum_eq_sum_eval`,
  `Papers.arxiv_2407_09609.mpsInnerProd`, `Papers.arxiv_2407_09609.mpsInnerProd_eq_sum_mul`,
  `Papers.arxiv_2407_09609.sum_sub_sq_eq_mpsInnerProd`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.09609v3`):
* Section `\label{sec:4_results}`,
  `\label{eq:3_func_gaussian}`--`\label{eq:4_step_multivariate}`, `\label{eq:sampled_error}`:
  `gaussianBench`,
  `oscillatoryBench`, `absBench`, `heavisideStep`, `stepBench`, `productGaussianBench`,
  `productGaussianBench_eq_prod`, `productGaussianBench_eq_exp_neg`, `productGaussianBench_pos`,
  `productGaussianBench_le_one`, `squeezedGaussianBench`, `squeezedGaussianBench_eq_exp_neg`,
  `squeezedGaussianBench_pos`, `squeezedGaussianBench_le_one`, `quarticPotentialArg`,
  `quarticPotentialBench`, `quarticPotentialBench_eq_exp_neg`,
  `quarticPotentialBench_zero_coupling`, `two_mul_sum_Iio_sq_mul_sq`,
  `quarticPotentialArg_eq_sq_sum_sq`, `quarticPotentialArg_nonneg`,
  `quarticPotentialArg_le_of_mem_Icc`, `quarticPotentialBench_pos`,
  `quarticPotentialBench_le_one`, `multivariateAbsBench`,
  `multivariateAbsBench_eq_absBench_sum`, `multivariateStepBench`,
  `multivariateStepBench_eq_stepBench_sum`, `admitsTTWithRanks_qttBivariateSerial_mul`,
  `admitsTTWithRanks_qttBivariateInterleaved_mul`.
* Appendix `\label{sec:C_sampling}`, `\label{fig:D_sampling}`: `sampledLinftyError`,
  `sampledLinftyError_mono`, `sampledLinftyError_le_univ`, `mpsSumPrefix`, `mpsSum`,
  `mpsSum_eq_sum_eval`, `mpsInnerProd`, `mpsInnerProd_eq_sum_mul`,
  `sum_sub_sq_eq_mpsInnerProd`.
-/

public section

namespace Papers.arxiv_2407_09609

open TensorTrain

/-! ### 1. Univariate and multivariate benchmark functions (Section IV) -/

section Benchmarks

/-- Univariate Gaussian benchmark function
$f_G(x; \sigma) = \frac{1}{\sigma \sqrt{2\pi}} \exp\left(-(x / (2\sigma))^2\right)$. -/
noncomputable def gaussianBench (σ x : ℝ) : ℝ :=
  (1 / (σ * Real.sqrt (2 * Real.pi))) * Real.exp (-((x / (2 * σ)) ^ 2))

theorem gaussianBench_def (σ x : ℝ) :
    gaussianBench σ x =
      (1 / (σ * Real.sqrt (2 * Real.pi))) * Real.exp (-((x / (2 * σ)) ^ 2)) := by rfl

/-- Univariate highly-oscillatory benchmark function
$f_O(x; \varepsilon) = \cos\left(\frac{1}{x^2 + \varepsilon}\right)$. -/
noncomputable def oscillatoryBench (ε x : ℝ) : ℝ :=
  Real.cos (1 / (x ^ 2 + ε))

theorem oscillatoryBench_def (ε x : ℝ) :
    oscillatoryBench ε x = Real.cos (1 / (x ^ 2 + ε)) := by rfl

/-- Univariate shifted absolute-value benchmark function $f_A(x; x_c) = |x - x_c|$. -/
def absBench (x_c x : ℝ) : ℝ :=
  |x - x_c|

theorem absBench_def (x_c x : ℝ) : absBench x_c x = |x - x_c| := by rfl

@[simp, grind =]
theorem absBench_apply (x_c x : ℝ) : absBench x_c x = |x - x_c| := by rfl

/-- Asymmetric Heaviside step function $\Theta(u)$ ($1$ for $u \ge 0$, $0$ for $u < 0$). -/
noncomputable def heavisideStep (u : ℝ) : ℝ :=
  if 0 ≤ u then 1 else 0

theorem heavisideStep_def (u : ℝ) : heavisideStep u = if 0 ≤ u then 1 else 0 := by rfl

@[simp, grind =]
theorem heavisideStep_of_nonneg {u : ℝ} (hu : 0 ≤ u) : heavisideStep u = 1 := by
  simp [heavisideStep, hu]

@[simp, grind =]
theorem heavisideStep_of_neg {u : ℝ} (hu : u < 0) : heavisideStep u = 0 := by
  simp [heavisideStep, not_le_of_gt hu]

/-- Univariate shifted Heaviside step benchmark function $f_S(x; x_c) = \Theta(x - x_c)$. -/
noncomputable def stepBench (x_c x : ℝ) : ℝ :=
  heavisideStep (x - x_c)

theorem stepBench_def (x_c x : ℝ) : stepBench x_c x = heavisideStep (x - x_c) := by rfl

/-- Multivariate product Gaussian benchmark function
$\mathcal{G}_{\mathrm{product}}(\mathbf{x}) = \exp\left(-\sum_{i=1}^m x_i^2\right)$. -/
noncomputable def productGaussianBench (m : ℕ) (x : Fin m → ℝ) : ℝ :=
  Real.exp (-(∑ i : Fin m, x i ^ 2))

theorem productGaussianBench_def (m : ℕ) (x : Fin m → ℝ) :
    productGaussianBench m x = Real.exp (-(∑ i : Fin m, x i ^ 2)) := by rfl

/-- `productGaussianBench` factors into the product of univariate exponentials
$\prod_{i=1}^m \exp(-x_i^2)$. -/
theorem productGaussianBench_eq_prod (m : ℕ) (x : Fin m → ℝ) :
    productGaussianBench m x = ∏ i : Fin m, Real.exp (-(x i ^ 2)) := by
  rw [productGaussianBench_def, ← Finset.sum_neg_distrib, Real.exp_sum]

/-- Composition decomposition of `productGaussianBench` via $h(u) = \exp(-u)$ at
$\sum_{i=1}^m x_i^2$. -/
theorem productGaussianBench_eq_exp_neg (m : ℕ) (x : Fin m → ℝ) :
    productGaussianBench m x = (fun u ↦ Real.exp (-u)) (∑ i : Fin m, x i ^ 2) := by rfl

/-- `productGaussianBench` is strictly positive everywhere. -/
theorem productGaussianBench_pos (m : ℕ) (x : Fin m → ℝ) :
    0 < productGaussianBench m x := by
  rw [productGaussianBench_def]
  exact Real.exp_pos _

/-- `productGaussianBench` is bounded above by $1$. -/
theorem productGaussianBench_le_one (m : ℕ) (x : Fin m → ℝ) :
    productGaussianBench m x ≤ 1 := by
  rw [productGaussianBench_def, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i))

/-- Multivariate squeezed Gaussian benchmark function
$\mathcal{G}_{\mathrm{squeezed}}(\mathbf{x}) =
  \exp\left(-\left[\sum_{i=1}^m x_i\right]^2\right)$. -/
noncomputable def squeezedGaussianBench (m : ℕ) (x : Fin m → ℝ) : ℝ :=
  Real.exp (-((∑ i : Fin m, x i) ^ 2))

theorem squeezedGaussianBench_def (m : ℕ) (x : Fin m → ℝ) :
    squeezedGaussianBench m x = Real.exp (-((∑ i : Fin m, x i) ^ 2)) := by rfl

/-- Composition decomposition of `squeezedGaussianBench` via $h(u) = \exp(-u)$ at
$\left(\sum_{i=1}^m x_i\right)^2$. -/
theorem squeezedGaussianBench_eq_exp_neg (m : ℕ) (x : Fin m → ℝ) :
    squeezedGaussianBench m x = (fun u ↦ Real.exp (-u)) ((∑ i : Fin m, x i) ^ 2) := by rfl

/-- `squeezedGaussianBench` is strictly positive everywhere. -/
theorem squeezedGaussianBench_pos (m : ℕ) (x : Fin m → ℝ) :
    0 < squeezedGaussianBench m x := by
  rw [squeezedGaussianBench_def]
  exact Real.exp_pos _

/-- `squeezedGaussianBench` is bounded above by $1$. -/
theorem squeezedGaussianBench_le_one (m : ℕ) (x : Fin m → ℝ) :
    squeezedGaussianBench m x ≤ 1 := by
  rw [squeezedGaussianBench_def, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (sq_nonneg _)

/-- Quartic potential argument
$\sum_{i=1}^m x_i^4 + \lambda \sum_{j < i} x_i^2 x_j^2$. -/
def quarticPotentialArg (m : ℕ) (lam : ℝ) (x : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, x i ^ 4 + lam * ∑ i : Fin m, ∑ j ∈ Finset.Iio i, x i ^ 2 * x j ^ 2

theorem quarticPotentialArg_def (m : ℕ) (lam : ℝ) (x : Fin m → ℝ) :
    quarticPotentialArg m lam x =
      ∑ i : Fin m, x i ^ 4 + lam * ∑ i : Fin m, ∑ j ∈ Finset.Iio i, x i ^ 2 * x j ^ 2 := by
  rfl

/-- Multivariate quartic benchmark function
$\mathcal{G}_{\mathrm{quartic}}(\mathbf{x}) =
\exp\left(-\left[\sum_{i=1}^m x_i^4 + \lambda \sum_{j < i} x_i^2 x_j^2\right]\right)$. -/
noncomputable def quarticPotentialBench (m : ℕ) (lam : ℝ) (x : Fin m → ℝ) : ℝ :=
  Real.exp (-(quarticPotentialArg m lam x))

theorem quarticPotentialBench_def (m : ℕ) (lam : ℝ) (x : Fin m → ℝ) :
    quarticPotentialBench m lam x = Real.exp (-(quarticPotentialArg m lam x)) := by rfl

/-- Composition decomposition of `quarticPotentialBench` via $h(u) = \exp(-u)$ at
`quarticPotentialArg m lam x`. -/
theorem quarticPotentialBench_eq_exp_neg (m : ℕ) (lam : ℝ) (x : Fin m → ℝ) :
    quarticPotentialBench m lam x =
      (fun u ↦ Real.exp (-u)) (quarticPotentialArg m lam x) := by rfl

/-- For zero coupling $\lambda = 0$, `quarticPotentialBench` reduces to a product of
independent univariate factors $\prod_{i=1}^m \exp(-x_i^4)$. -/
theorem quarticPotentialBench_zero_coupling (m : ℕ) (x : Fin m → ℝ) :
    quarticPotentialBench m 0 x = ∏ i : Fin m, Real.exp (-(x i ^ 4)) := by
  rw [quarticPotentialBench_def, quarticPotentialArg_def, zero_mul, add_zero,
    ← Finset.sum_neg_distrib, Real.exp_sum]

/-- Double-sum identity relating pairwise squared interactions to $(\sum_i x_i^2)^2$ and
$\sum_i x_i^4$. -/
theorem two_mul_sum_Iio_sq_mul_sq (m : ℕ) (x : Fin m → ℝ) :
    2 * ∑ i : Fin m, ∑ j ∈ Finset.Iio i, x i ^ 2 * x j ^ 2 =
      (∑ i : Fin m, x i ^ 2) ^ 2 - ∑ i : Fin m, x i ^ 4 := by
  have hsq : (∑ i : Fin m, x i ^ 2) ^ 2 =
      ∑ i : Fin m, ∑ j : Fin m, x i ^ 2 * x j ^ 2 := by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  have hsplit : ∀ i j : Fin m,
      x i ^ 2 * x j ^ 2 =
        (if j < i then x i ^ 2 * x j ^ 2 else 0) +
        (if j = i then x i ^ 2 * x j ^ 2 else 0) +
        (if i < j then x i ^ 2 * x j ^ 2 else 0) := by
    intro i j
    rcases lt_trichotomy j i with hlt | heq | hgt
    · simp [hlt, ne_of_lt hlt, not_lt_of_gt hlt]
    · simp [heq]
    · simp [hgt, ne_of_gt hgt, not_lt_of_gt hgt]
  have h1 : (∑ i : Fin m, ∑ j : Fin m, if j < i then x i ^ 2 * x j ^ 2 else 0) =
      ∑ i : Fin m, ∑ j ∈ Finset.Iio i, x i ^ 2 * x j ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    congr 1
    ext j
    simp
  have h2 : (∑ i : Fin m, ∑ j : Fin m, if j = i then x i ^ 2 * x j ^ 2 else 0) =
      ∑ i : Fin m, x i ^ 4 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Finset.sum_ite_eq', show x i ^ 2 * x i ^ 2 = x i ^ 4 by ring]
  have h3 : (∑ i : Fin m, ∑ j : Fin m, if i < j then x i ^ 2 * x j ^ 2 else 0) =
      ∑ i : Fin m, ∑ j ∈ Finset.Iio i, x i ^ 2 * x j ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hf : Finset.univ.filter (fun i : Fin m ↦ i < j) = Finset.Iio j := by
      ext i; simp
    rw [hf]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hcomb : (∑ i : Fin m, x i ^ 2) ^ 2 =
      ∑ i : Fin m, x i ^ 4 + 2 * ∑ i : Fin m, ∑ j ∈ Finset.Iio i, x i ^ 2 * x j ^ 2 := by
    rw [hsq]
    trans ∑ i : Fin m, ∑ j : Fin m,
        ((if j < i then x i ^ 2 * x j ^ 2 else 0) +
         (if j = i then x i ^ 2 * x j ^ 2 else 0) +
         (if i < j then x i ^ 2 * x j ^ 2 else 0))
    · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsplit i j
    · simp only [Finset.sum_add_distrib, h1, h2, h3]
      ring
  linarith

/-- Rewriting `quarticPotentialArg` in terms of $\sum_i x_i^4$ and $(\sum_i x_i^2)^2$. -/
theorem quarticPotentialArg_eq_sq_sum_sq (m : ℕ) (lam : ℝ) (x : Fin m → ℝ) :
    quarticPotentialArg m lam x =
      (1 - lam / 2) * ∑ i : Fin m, x i ^ 4 + (lam / 2) * (∑ i : Fin m, x i ^ 2) ^ 2 := by
  have h : ∑ i : Fin m, ∑ j ∈ Finset.Iio i, x i ^ 2 * x j ^ 2 =
      ((∑ i : Fin m, x i ^ 2) ^ 2 - ∑ i : Fin m, x i ^ 4) / 2 := by
    linarith [two_mul_sum_Iio_sq_mul_sq m x]
  rw [quarticPotentialArg_def, h]
  ring

/-- For non-negative coupling $\lambda \ge 0$, `quarticPotentialArg` is non-negative. -/
theorem quarticPotentialArg_nonneg {m : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (x : Fin m → ℝ) :
    0 ≤ quarticPotentialArg m lam x := by
  rw [quarticPotentialArg_def]
  refine add_nonneg (Finset.sum_nonneg fun i _ ↦ ?_)
    (mul_nonneg hlam (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  have h : x i ^ 4 = (x i ^ 2) ^ 2 := by ring
  rw [h]
  exact sq_nonneg _

/-- On $[-1, 1]^m$ with $\lambda \ge 0$, `quarticPotentialArg` is bounded above by
$m + \lambda \binom{m}{2}$. -/
theorem quarticPotentialArg_le_of_mem_Icc {m : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) {x : Fin m → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) :
    quarticPotentialArg m lam x ≤ (m : ℝ) + lam * ((m * (m - 1) / 2 : ℕ) : ℝ) := by
  have hsq : ∀ i : Fin m, x i ^ 2 ≤ 1 := fun i ↦ by nlinarith [(hx i).1, (hx i).2]
  have hfour : ∀ i : Fin m, x i ^ 4 ≤ 1 := fun i ↦ by
    have h2 : 0 ≤ x i ^ 2 := sq_nonneg (x i)
    nlinarith [hsq i]
  have hsum4 : ∑ i : Fin m, x i ^ 4 ≤ (m : ℝ) := by
    calc
      ∑ i : Fin m, x i ^ 4 ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hfour i
      _ = (m : ℝ) := by simp
  have htwo : 2 * (∑ i : Fin m, (Finset.Iio i).card) = m * (m - 1) := by
    have h1 := two_mul_sum_Iio_sq_mul_sq m (fun _ ↦ (1 : ℝ))
    have h1' : (2 : ℝ) * ((∑ i : Fin m, (Finset.Iio i).card : ℕ) : ℝ) =
        (m : ℝ) ^ 2 - (m : ℝ) := by
      simpa using h1
    cases m with
    | zero => simp at h1' ⊢
    | succ k =>
      have h1'' : ((2 * ∑ i : Fin (k + 1), (Finset.Iio i).card : ℕ) : ℝ) =
          (((k + 1) * k : ℕ) : ℝ) := by
        push_cast
        rw [show ((k : ℝ) + 1) * (k : ℝ) = ((k : ℝ) + 1) ^ 2 - ((k : ℝ) + 1) by ring]
        simpa using h1'
      exact_mod_cast h1''
  have hcard : ∑ i : Fin m, (Finset.Iio i).card = m * (m - 1) / 2 := by
    rw [← htwo, Nat.mul_div_cancel_left _ (by decide)]
  have hpair : ∑ i : Fin m, ∑ j ∈ Finset.Iio i, x i ^ 2 * x j ^ 2 ≤
      ((m * (m - 1) / 2 : ℕ) : ℝ) := by
    calc
      ∑ i : Fin m, ∑ j ∈ Finset.Iio i, x i ^ 2 * x j ^ 2 ≤
          ∑ i : Fin m, ∑ _j ∈ Finset.Iio i, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          (mul_le_mul (hsq i) (hsq j) (sq_nonneg _) zero_le_one).trans_eq (one_mul 1)
      _ = ((∑ i : Fin m, (Finset.Iio i).card : ℕ) : ℝ) := by simp
      _ = ((m * (m - 1) / 2 : ℕ) : ℝ) := by rw [hcard]
  rw [quarticPotentialArg_def]
  exact add_le_add hsum4 (mul_le_mul_of_nonneg_left hpair hlam)

/-- `quarticPotentialBench` is strictly positive everywhere. -/
theorem quarticPotentialBench_pos (m : ℕ) (lam : ℝ) (x : Fin m → ℝ) :
    0 < quarticPotentialBench m lam x := by
  rw [quarticPotentialBench_def]
  exact Real.exp_pos _

/-- For non-negative coupling $\lambda \ge 0$, `quarticPotentialBench` is bounded above by $1$. -/
theorem quarticPotentialBench_le_one {m : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (x : Fin m → ℝ) :
    quarticPotentialBench m lam x ≤ 1 := by
  rw [quarticPotentialBench_def, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (quarticPotentialArg_nonneg hlam x)

/-- Multivariate absolute-value benchmark function
$f_{A, m}(\mathbf{x}; x_c) = \left|\sum_{i=1}^m x_i - x_c\right|$. -/
def multivariateAbsBench (m : ℕ) (x_c : ℝ) (x : Fin m → ℝ) : ℝ :=
  |(∑ i : Fin m, x i) - x_c|

theorem multivariateAbsBench_def (m : ℕ) (x_c : ℝ) (x : Fin m → ℝ) :
    multivariateAbsBench m x_c x = |(∑ i : Fin m, x i) - x_c| := by rfl

theorem multivariateAbsBench_eq_absBench_sum (m : ℕ) (x_c : ℝ) (x : Fin m → ℝ) :
    multivariateAbsBench m x_c x = absBench x_c (∑ i : Fin m, x i) := by rfl

/-- Multivariate Heaviside step benchmark function
$f_{S, m}(\mathbf{x}; x_c) = \Theta\left(\sum_{i=1}^m x_i - x_c\right)$. -/
noncomputable def multivariateStepBench (m : ℕ) (x_c : ℝ) (x : Fin m → ℝ) : ℝ :=
  heavisideStep ((∑ i : Fin m, x i) - x_c)

theorem multivariateStepBench_def (m : ℕ) (x_c : ℝ) (x : Fin m → ℝ) :
    multivariateStepBench m x_c x = heavisideStep ((∑ i : Fin m, x i) - x_c) := by rfl

theorem multivariateStepBench_eq_stepBench_sum (m : ℕ) (x_c : ℝ) (x : Fin m → ℝ) :
    multivariateStepBench m x_c x = stepBench x_c (∑ i : Fin m, x i) := by rfl

end Benchmarks

/-! ### 2. Separable bivariate QTT encodings in serial and interleaved digit orders -/

section SeparableQTT

private lemma admitsTTWithRanks_castModes {k d₁ d₂ : ℕ} (hd : d₁ = d₂) {m₂ : Fin d₂ → ℕ}
    (hm : ∀ p : Fin d₂, m₂ p = k) {r₂ : Fin (d₂ + 1) → ℕ} {R : Type*} [Semiring R]
    [NeZero (r₂ 0)] [NeZero (r₂ (Fin.last d₂))]
    (hr20 : r₂ 0 = 1) (hr2L : r₂ (Fin.last d₂) = 1)
    (S : TTDecomposition d₂ m₂ r₂ R) :
    ∃ (r₁ : Fin (d₁ + 1) → ℕ),
      (∀ p, r₁ p = r₂ (Fin.cast (by omega) p)) ∧
      AdmitsTTWithRanks r₁
        (fun s : Fin d₁ → Fin k ↦
          S.eval (fun p ↦ Fin.cast (hm p).symm (s (Fin.cast hd.symm p)))) := by
  subst hd
  refine ⟨r₂, fun _ ↦ rfl, ?_⟩
  rw [admitsTTWithRanks_def]
  let S' : TTDecomposition d₁ (fun _ ↦ k) r₂ R :=
    ⟨fun p α s β ↦ S.cores p α (Fin.cast (hm p).symm s) β⟩
  refine ⟨hr20, hr2L, S', fun s ↦ ?_⟩
  suffices h : ∀ (q : ℕ) (hq : q ≤ d₁),
      S'.prefixMat q hq s = S.prefixMat q hq (fun p ↦ Fin.cast (hm p).symm (s p)) by
    rw [h d₁ le_rfl, TTDecomposition.eval_def]
    simp only [Fin.cast_eq_self]
  intro q hq; induction q with
  | zero => rw [TTDecomposition.prefixMat_zero, TTDecomposition.prefixMat_zero]
  | succ q ih =>
    rw [TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_succ, ih (Nat.le_of_succ_le hq)]
    congr 1; ext α β; simp [TTDecomposition.slice_apply, S']

/-- Any separable bivariate function $g(x_0, x_1) = f_1(x_0) f_2(x_1)$ whose factors admit QTT
ranks `r₁` and `r₂` admits a serial QTT representation of maximal bond dimension at most
`max (mpsMaxBond r₁) (mpsMaxBond r₂)`. -/
theorem admitsTTWithRanks_qttBivariateSerial_mul {R : Type*} [CommSemiring R] (k n : ℕ)
    {r₁ r₂ : Fin (n + 1) → ℕ} {f₁ f₂ : ℝ → R}
    (hf₁ : AdmitsTTWithRanks r₁ (qttUnivariate k n f₁))
    (hf₂ : AdmitsTTWithRanks r₂ (qttUnivariate k n f₂)) :
    ∃ r : Fin (2 * n + 1) → ℕ,
      mpsMaxBond r ≤ max (mpsMaxBond r₁) (mpsMaxBond r₂) ∧
      AdmitsTTWithRanks r (qttMultivariateSerial k 2 n (fun x ↦ f₁ (x 0) * f₂ (x 1))) := by
  rw [admitsTTWithRanks_def] at hf₁ hf₂
  obtain ⟨hr10, hr1n, T₁, hT₁⟩ := hf₁
  obtain ⟨hr20, hr2n, T₂, hT₂⟩ := hf₂
  have : NeZero (r₁ 0) := ⟨by omega⟩
  have : NeZero (r₁ (Fin.last n)) := ⟨by omega⟩
  have : NeZero (r₂ 0) := ⟨by omega⟩
  have : NeZero (r₂ (Fin.last n)) := ⟨by omega⟩
  have hrS0 : serialRank r₁ r₂ 0 = 1 := by rw [serialRank_zero, hr10]
  have hrSL : serialRank r₁ r₂ (Fin.last (n + n)) = 1 := by
    rw [serialRank_last hr1n hr20, hr2n]
  have : NeZero (serialRank r₁ r₂ (Fin.last (n + n))) := ⟨by omega⟩
  let S := serialTensorProdTT T₁ T₂ hr1n hr20
  obtain ⟨r, hr_eq, hadm⟩ := admitsTTWithRanks_castModes (k := k) (two_mul n)
    (fun p ↦ by rw [serialMode_def]; split_ifs <;> rfl) hrS0 hrSL S
  refine ⟨r, ?_, ?_⟩
  · rw [mpsMaxBond_le_iff]; intro p; rw [hr_eq p]
    exact (le_mpsMaxBond (serialRank r₁ r₂) _).trans (mpsMaxBond_serialRank_le r₁ r₂)
  · convert hadm using 1
    ext s
    rw [eval_serialTensorProdTT, TTDecomposition.eval_def, TTDecomposition.eval_def, hT₁, hT₂,
      qttMultivariateSerial_apply, qttUnivariate_apply, qttUnivariate_apply]
    refine congr_arg₂ (· * ·)
      (congr_arg (fun u ↦ f₁ (qttGridPoint k n u)) (by ext i; simp))
      (congr_arg (fun u ↦ f₂ (qttGridPoint k n u)) (by ext i; simp))

/-- Any separable bivariate function $g(x_0, x_1) = f_1(x_0) f_2(x_1)$ whose factors admit QTT
ranks `r₁` and `r₂` admits an interleaved QTT representation of maximal bond dimension at most
`mpsMaxBond r₁ * mpsMaxBond r₂`. -/
theorem admitsTTWithRanks_qttBivariateInterleaved_mul {R : Type*} [CommSemiring R] (k n : ℕ)
    {r₁ r₂ : Fin (n + 1) → ℕ} {f₁ f₂ : ℝ → R}
    (hf₁ : AdmitsTTWithRanks r₁ (qttUnivariate k n f₁))
    (hf₂ : AdmitsTTWithRanks r₂ (qttUnivariate k n f₂)) :
    ∃ r : Fin (n * 2 + 1) → ℕ,
      mpsMaxBond r ≤ mpsMaxBond r₁ * mpsMaxBond r₂ ∧
      AdmitsTTWithRanks r (qttMultivariateInterleaved k 2 n (fun x ↦ f₁ (x 0) * f₂ (x 1))) := by
  rw [admitsTTWithRanks_def] at hf₁ hf₂
  obtain ⟨hr10, hr1n, T₁, hT₁⟩ := hf₁
  obtain ⟨hr20, hr2n, T₂, hT₂⟩ := hf₂
  have : NeZero (r₁ 0) := ⟨by omega⟩
  have : NeZero (r₁ (Fin.last n)) := ⟨by omega⟩
  have : NeZero (r₂ 0) := ⟨by omega⟩
  have : NeZero (r₂ (Fin.last n)) := ⟨by omega⟩
  have hrI0 : interleavedRank r₁ r₂ 0 = 1 := by rw [interleavedRank_zero, hr10, hr20, mul_one]
  have hrIL : interleavedRank r₁ r₂ (Fin.last (2 * n)) = 1 := by
    rw [interleavedRank_last, hr1n, hr2n, mul_one]
  let S := interleavedTensorProdTT T₁ T₂
  obtain ⟨r, hr_eq, hadm⟩ := admitsTTWithRanks_castModes (k := k) (Nat.mul_comm n 2)
    (fun p ↦ by rw [interleavedMode_def]; split_ifs <;> rfl) hrI0 hrIL S
  refine ⟨r, ?_, ?_⟩
  · rw [mpsMaxBond_le_iff]; intro p; rw [hr_eq p, interleavedRank_def]; split_ifs <;>
      exact Nat.mul_le_mul (le_mpsMaxBond r₁ _) (le_mpsMaxBond r₂ _)
  · convert hadm using 1
    ext s
    rw [eval_interleavedTensorProdTT, TTDecomposition.eval_def, TTDecomposition.eval_def,
      hT₁, hT₂, qttMultivariateInterleaved_apply, qttUnivariate_apply, qttUnivariate_apply]
    refine congr_arg₂ (· * ·)
      (congr_arg (fun u ↦ f₁ (qttGridPoint k n u)) (by ext i; simp [Nat.mul_comm]))
      (congr_arg (fun u ↦ f₂ (qttGridPoint k n u)) (by ext i; simp [Nat.mul_comm]))

end SeparableQTT

/-! ### 3. Sampled $L^\infty$ and transfer-matrix $L^2$ error estimation (Appendix C) -/

section SamplingAndInnerProduct

/-- Sampled $L^\infty$ error $\max_{s \in S} |X(s) - Y(s)|$ over a non-empty sample set `S`. -/
def sampledLinftyError {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (X Y : ι → ℝ) : ℝ :=
  S.sup' hS (fun s ↦ |X s - Y s|)

theorem sampledLinftyError_def {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (X Y : ι → ℝ) :
    sampledLinftyError S hS X Y = S.sup' hS (fun s ↦ |X s - Y s|) := by rfl

/-- Enlarging the sample set monotonically increases `sampledLinftyError`. -/
theorem sampledLinftyError_mono {ι : Type*} {S₁ S₂ : Finset ι} (hS₁ : S₁.Nonempty)
    (hS₂ : S₂.Nonempty) (hsub : S₁ ⊆ S₂) (X Y : ι → ℝ) :
    sampledLinftyError S₁ hS₁ X Y ≤ sampledLinftyError S₂ hS₂ X Y :=
  Finset.sup'_mono (fun s ↦ |X s - Y s|) hsub hS₁

/-- Every sampled $L^\infty$ error is bounded above by the full-tensor $L^\infty$ error. -/
theorem sampledLinftyError_le_univ {ι : Type*} [Fintype ι] (S : Finset ι) (hS : S.Nonempty)
    (X Y : ι → ℝ) :
    sampledLinftyError S hS X Y ≤
      sampledLinftyError Finset.univ (hS.mono (Finset.subset_univ S)) X Y :=
  sampledLinftyError_mono hS _ (Finset.subset_univ S) X Y

/-- Prefix transfer matrix $\prod_{p < k} \left(\sum_{s_p} T.\mathrm{slice}\,p\,s_p\right)$ for
contracting the sum of all entries of an MPS without materializing the full tensor. -/
def mpsSumPrefix {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*} [Semiring R]
    (T : TTDecomposition d n r R) :
    (k : ℕ) → (hk : k ≤ d) →
      Matrix (Fin (r ⟨0, Nat.zero_lt_succ d⟩)) (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) R
  | 0, _ => 1
  | k + 1, hk =>
    mpsSumPrefix T k (Nat.le_of_succ_le hk) * ∑ s : Fin (n ⟨k, hk⟩), T.slice ⟨k, hk⟩ s

/-- Contracted sum of all entries of an MPS via sequential matrix products. -/
def mpsSum {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*} [Semiring R]
    [NeZero (r 0)] [NeZero (r (Fin.last d))] (T : TTDecomposition d n r R) : R :=
  mpsSumPrefix T d le_rfl ⟨0, NeZero.pos (r 0)⟩ ⟨0, NeZero.pos (r (Fin.last d))⟩

theorem mpsSum_def {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*} [Semiring R]
    [NeZero (r 0)] [NeZero (r (Fin.last d))] (T : TTDecomposition d n r R) :
    mpsSum T =
      mpsSumPrefix T d le_rfl ⟨0, NeZero.pos (r 0)⟩ ⟨0, NeZero.pos (r (Fin.last d))⟩ := by rfl

private lemma mpsSumPrefix_last_eq_sum_prefixMat {R : Type*} [Semiring R] :
    ∀ (d : ℕ) (n : Fin d → ℕ) (r : Fin (d + 1) → ℕ) (T : TTDecomposition d n r R),
      mpsSumPrefix T d le_rfl = ∑ i : (p : Fin d) → Fin (n p), T.prefixMat d le_rfl i
  | 0, n, r, T => by
    rw [Finset.univ_unique, Finset.sum_singleton, TTDecomposition.prefixMat_zero]
    rfl
  | d + 1, n, r, T => by
    let TInit : TTDecomposition d (fun p ↦ n p.castSucc) (fun q ↦ r q.castSucc) R :=
      ⟨fun p α s β ↦ T.cores p.castSucc α s β⟩
    have hsum_init : ∀ (k : ℕ) (hk : k ≤ d),
        mpsSumPrefix T k (Nat.le_succ_of_le hk) = mpsSumPrefix TInit k hk := by
      intro k hk; induction k with
      | zero => rfl
      | succ k ih =>
        dsimp only [mpsSumPrefix]
        rw [ih (Nat.le_of_succ_le hk)]
        congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
        ext α β; simp [TTDecomposition.slice_apply, TInit]
    have hpref_init : ∀ (k : ℕ) (hk : k ≤ d) (i : (p : Fin (d + 1)) → Fin (n p)),
        T.prefixMat k (Nat.le_succ_of_le hk) i = TInit.prefixMat k hk (fun p ↦ i p.castSucc) := by
      intro k hk i; induction k with
      | zero => rw [TTDecomposition.prefixMat_zero, TTDecomposition.prefixMat_zero]
      | succ k ih =>
        rw [TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_succ,
          ih (Nat.le_of_succ_le hk)]
        congr 1; ext α β; simp [TTDecomposition.slice_apply, TInit]
    dsimp only [mpsSumPrefix]
    rw [hsum_init d le_rfl, mpsSumPrefix_last_eq_sum_prefixMat d _ _ TInit,
      Matrix.sum_mul]
    simp_rw [Matrix.mul_sum]
    conv_rhs =>
      rw [← (Fin.snocEquiv (fun p ↦ Fin (n p))).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₀ _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Fin.snocEquiv_apply, TTDecomposition.prefixMat_succ, hpref_init d le_rfl]
    simp only [Fin.snoc_castSucc]
    have hlast : Fin.snoc (α := fun p ↦ Fin (n p)) i₀ s ⟨d, Nat.lt_succ_self d⟩ = s :=
      Fin.snoc_last (α := fun p ↦ Fin (n p)) s i₀
    rw [hlast]

/-- Sequential transfer-matrix contraction `mpsSum T` equals the sum of all tensor entries
`∑ i, T.eval i`. -/
theorem mpsSum_eq_sum_eval {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*} [Semiring R]
    [NeZero (r 0)] [NeZero (r (Fin.last d))] (T : TTDecomposition d n r R) :
    mpsSum T = ∑ i : (p : Fin d) → Fin (n p), T.eval i := by
  rw [mpsSum_def, mpsSumPrefix_last_eq_sum_prefixMat]
  simp only [Matrix.sum_apply, TTDecomposition.eval_def]

/-- Exact MPS inner product $\braket{T_1 | T_2}$ computed via `mpsSum (hadamardTT T₁ T₂)`. -/
def mpsInnerProd {d : ℕ} {n : Fin d → ℕ} {r₁ r₂ : Fin (d + 1) → ℕ} {R : Type*} [CommSemiring R]
    [NeZero (r₁ 0)] [NeZero (r₁ (Fin.last d))] [NeZero (r₂ 0)] [NeZero (r₂ (Fin.last d))]
    (T₁ : TTDecomposition d n r₁ R) (T₂ : TTDecomposition d n r₂ R) : R :=
  mpsSum (hadamardTT T₁ T₂)

theorem mpsInnerProd_def {d : ℕ} {n : Fin d → ℕ} {r₁ r₂ : Fin (d + 1) → ℕ} {R : Type*}
    [CommSemiring R] [NeZero (r₁ 0)] [NeZero (r₁ (Fin.last d))]
    [NeZero (r₂ 0)] [NeZero (r₂ (Fin.last d))]
    (T₁ : TTDecomposition d n r₁ R) (T₂ : TTDecomposition d n r₂ R) :
    mpsInnerProd T₁ T₂ = mpsSum (hadamardTT T₁ T₂) := by rfl

/-- `mpsInnerProd T₁ T₂` equals the Euclidean inner product $\sum_i T_1(i) T_2(i)$. -/
theorem mpsInnerProd_eq_sum_mul {d : ℕ} {n : Fin d → ℕ} {r₁ r₂ : Fin (d + 1) → ℕ} {R : Type*}
    [CommSemiring R] [NeZero (r₁ 0)] [NeZero (r₁ (Fin.last d))]
    [NeZero (r₂ 0)] [NeZero (r₂ (Fin.last d))]
    (T₁ : TTDecomposition d n r₁ R) (T₂ : TTDecomposition d n r₂ R) :
    mpsInnerProd T₁ T₂ = ∑ i : (p : Fin d) → Fin (n p), T₁.eval i * T₂.eval i := by
  rw [mpsInnerProd_def, mpsSum_eq_sum_eval]
  exact Finset.sum_congr rfl fun i _ ↦ eval_hadamardTT T₁ T₂ i

/-- Exact squared $\ell^2$ distance between two MPS decompositions expressed via three
transfer-matrix inner products. -/
theorem sum_sub_sq_eq_mpsInnerProd {d : ℕ} {n : Fin d → ℕ} {r₁ r₂ : Fin (d + 1) → ℕ}
    {R : Type*} [CommRing R] [NeZero (r₁ 0)] [NeZero (r₁ (Fin.last d))]
    [NeZero (r₂ 0)] [NeZero (r₂ (Fin.last d))]
    (T₁ : TTDecomposition d n r₁ R) (T₂ : TTDecomposition d n r₂ R) :
    ∑ i : (p : Fin d) → Fin (n p), (T₁.eval i - T₂.eval i) ^ 2 =
      mpsInnerProd T₁ T₁ - 2 * mpsInnerProd T₁ T₂ + mpsInnerProd T₂ T₂ := by
  rw [mpsInnerProd_eq_sum_mul, mpsInnerProd_eq_sum_mul, mpsInnerProd_eq_sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

end SamplingAndInnerProduct

end Papers.arxiv_2407_09609

end
