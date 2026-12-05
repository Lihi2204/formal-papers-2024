module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Macgregor, He Sun, "Spectral Toolkit
   of Algorithms for Graphs: Technical Report (2)", arXiv:2407.07096,
   https://arxiv.org/abs/2407.07096. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Kernel, Density, and Finite-PMF Moment Definitions (`arXiv:2407.07096`, §§3–4)

This module defines the shared mathematical objects used across the kernel density estimation
(`KDE.lean`) and spectral clustering (`SpectralClustering.lean`) formalizations of Peter Macgregor
and He Sun, *Spectral Toolkit of Algorithms for Graphs: Technical Report (2)*
(`arXiv:2407.07096`):

## Main definitions

* `IsKernelFunction`: the kernel-function axioms of Section 3 (`main.tex:476-481`).
* `gaussianKernel`, `exponentialKernel`, `logisticKernel`: the three canonical kernels of
  Section 3 (`main.tex:484-486`).
* `kernelDensity`: empirical kernel density `K(q) = (1 / n) * ∑ i, k(‖q - x_i‖)` (`main.tex:474`).
* `pmfExpect`, `pmfVariance`: expectation and variance of real-valued random variables under a
  finite-domain `PMF`, built on `Cslib.Probability.PMF.pi`.

## Main results

* `isKernelFunction_gaussianKernel`, `isKernelFunction_exponentialKernel`,
  `isKernelFunction_logisticKernel`: all three kernels satisfy `IsKernelFunction`, together with
  strict monotonicity and bandwidth sharpness (`not_isKernelFunction_gaussianKernel_of_neg`).
* `kernelDensity_nonneg`, `kernelDensity_le_one`, `kernelDensity_self_ge`,
  `kernelDensity_isometry`, `kernelDensity_translate`: range, self-query lower bound `k(0) / n`,
  and isometry invariance of `kernelDensity`.
* `pmfExpect_pi_sum`, `pmfVariance_pi_sum`, `pmfVariance_iid_avg`: exact linearity of expectation
  and additivity of variance for independent finite product `PMF`s.
-/

public section

namespace Papers.arxiv_2407_07096

open Cslib.Probability
open scoped ENNReal NNReal unitInterval

/-! ### Kernel Functions (`main.tex:476-487`) -/

/-- A kernel function `k : ℝ → ℝ` satisfying the three conditions of Section 3 (`main.tex:476-481`):
values in `[0, 1]`, symmetry `k(-c) = k(c)`, and monotonicity `|y| < |x| → k(x) ≤ k(y)`. -/
structure IsKernelFunction (k : ℝ → ℝ) : Prop where
  /-- Every value lies in `[0, 1]`. -/
  mem_Icc : ∀ c : ℝ, k c ∈ Set.Icc (0 : ℝ) 1
  /-- Symmetry: `k(-c) = k(c)`. -/
  even : ∀ c : ℝ, k (-c) = k c
  /-- Decreasing in absolute value: `|y| < |x| → k(x) ≤ k(y)`. -/
  antitone_abs : ∀ ⦃x y : ℝ⦄, |y| < |x| → k x ≤ k y

/-- A kernel function is everywhere nonnegative. -/
theorem IsKernelFunction.nonneg {k : ℝ → ℝ} (hk : IsKernelFunction k) (c : ℝ) : 0 ≤ k c :=
  (hk.mem_Icc c).1

/-- A kernel function is everywhere bounded above by `1`. -/
theorem IsKernelFunction.le_one {k : ℝ → ℝ} (hk : IsKernelFunction k) (c : ℝ) : k c ≤ 1 :=
  (hk.mem_Icc c).2

/-- A kernel function is non-increasing in `|x|` for non-strict inequalities `|y| ≤ |x|`. -/
theorem IsKernelFunction.antitone_abs_le {k : ℝ → ℝ} (hk : IsKernelFunction k) {x y : ℝ}
    (h : |y| ≤ |x|) : k x ≤ k y := by
  rcases h.lt_or_eq with hlt | heq
  · exact hk.antitone_abs hlt
  · rcases abs_eq_abs.mp heq with rfl | rfl
    · exact le_rfl
    · rw [hk.even]

/-- On `[0, ∞)`, a kernel function is antitone. -/
theorem IsKernelFunction.antitone_of_nonneg {k : ℝ → ℝ} (hk : IsKernelFunction k) {x y : ℝ}
    (hy : 0 ≤ y) (h : y ≤ x) : k x ≤ k y :=
  hk.antitone_abs_le (by rwa [abs_of_nonneg hy, abs_of_nonneg (hy.trans h)])

/-- The Gaussian kernel `k(x) = exp(-a * x ^ 2)` with bandwidth parameter `a` (`main.tex:484`). -/
noncomputable def gaussianKernel (a x : ℝ) : ℝ :=
  Real.exp (-a * x ^ 2)

/-- Formula for `gaussianKernel`. -/
theorem gaussianKernel_eq (a x : ℝ) : gaussianKernel a x = Real.exp (-a * x ^ 2) := by
  rfl

/-- `gaussianKernel a 0 = 1`. -/
@[simp]
theorem gaussianKernel_zero (a : ℝ) : gaussianKernel a 0 = 1 := by
  simp [gaussianKernel]

/-- `gaussianKernel a x` is strictly positive for all `a, x`. -/
theorem gaussianKernel_pos (a x : ℝ) : 0 < gaussianKernel a x :=
  Real.exp_pos _

/-- `gaussianKernel a` is even. -/
theorem gaussianKernel_neg (a x : ℝ) : gaussianKernel a (-x) = gaussianKernel a x := by
  simp [gaussianKernel]

/-- **Gaussian kernel validity (`main.tex:484`)**: for any bandwidth `a ≥ 0`, `gaussianKernel a`
is a kernel function. -/
theorem isKernelFunction_gaussianKernel {a : ℝ} (ha : 0 ≤ a) :
    IsKernelFunction (gaussianKernel a) where
  mem_Icc c := ⟨(gaussianKernel_pos a c).le,
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg c])⟩
  even := gaussianKernel_neg a
  antitone_abs {x y} h := by
    have hsq : y ^ 2 < x ^ 2 := sq_lt_sq.mpr h
    exact Real.exp_le_exp.mpr (by nlinarith)

/-- For `a > 0`, `gaussianKernel a` is strictly decreasing in `|x|`. -/
theorem gaussianKernel_strictAnti_abs {a : ℝ} (ha : 0 < a) {x y : ℝ} (h : |y| < |x|) :
    gaussianKernel a x < gaussianKernel a y := by
  have hsq : y ^ 2 < x ^ 2 := sq_lt_sq.mpr h
  exact Real.exp_lt_exp.mpr (by nlinarith)

/-- Sharpness of `a ≥ 0`: for `a < 0`, `gaussianKernel a` exceeds `1` at `x = 1` and fails
`IsKernelFunction`. -/
theorem not_isKernelFunction_gaussianKernel_of_neg {a : ℝ} (ha : a < 0) :
    ¬ IsKernelFunction (gaussianKernel a) := by
  intro hk
  have h1 : 1 < gaussianKernel a 1 := by
    rw [gaussianKernel_eq]
    exact Real.one_lt_exp_iff.mpr (by linarith)
  linarith [hk.le_one 1]

/-- The exponential kernel `k(x) = exp(-a * |x|)` with bandwidth parameter `a` (`main.tex:485`). -/
noncomputable def exponentialKernel (a x : ℝ) : ℝ :=
  Real.exp (-a * |x|)

/-- Formula for `exponentialKernel`. -/
theorem exponentialKernel_eq (a x : ℝ) : exponentialKernel a x = Real.exp (-a * |x|) := by
  rfl

/-- `exponentialKernel a 0 = 1`. -/
@[simp]
theorem exponentialKernel_zero (a : ℝ) : exponentialKernel a 0 = 1 := by
  simp [exponentialKernel]

/-- `exponentialKernel a x` is strictly positive for all `a, x`. -/
theorem exponentialKernel_pos (a x : ℝ) : 0 < exponentialKernel a x :=
  Real.exp_pos _

/-- `exponentialKernel a` is even. -/
theorem exponentialKernel_neg (a x : ℝ) : exponentialKernel a (-x) = exponentialKernel a x := by
  simp [exponentialKernel]

/-- **Exponential kernel validity (`main.tex:485`)**: for any bandwidth `a ≥ 0`,
`exponentialKernel a` is a kernel function. -/
theorem isKernelFunction_exponentialKernel {a : ℝ} (ha : 0 ≤ a) :
    IsKernelFunction (exponentialKernel a) where
  mem_Icc c := ⟨(exponentialKernel_pos a c).le,
    Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg c])⟩
  even := exponentialKernel_neg a
  antitone_abs {x y} h := Real.exp_le_exp.mpr (by nlinarith)

/-- For `a > 0`, `exponentialKernel a` is strictly decreasing in `|x|`. -/
theorem exponentialKernel_strictAnti_abs {a : ℝ} (ha : 0 < a) {x y : ℝ} (h : |y| < |x|) :
    exponentialKernel a x < exponentialKernel a y :=
  Real.exp_lt_exp.mpr (by nlinarith)

/-- **Bandwidth sharpness counterexample (`main.tex:485`)**: for any `a < 0`,
`exponentialKernel a` is not a kernel function because `exponentialKernel a 1 = exp (-a) > 1`. -/
theorem not_isKernelFunction_exponentialKernel_of_neg {a : ℝ} (ha : a < 0) :
    ¬ IsKernelFunction (exponentialKernel a) := by
  intro hk
  have h1 : exponentialKernel a 1 ≤ 1 := hk.le_one 1
  have hgt : (1 : ℝ) < exponentialKernel a 1 := by
    rw [exponentialKernel, abs_one, mul_one]
    exact Real.one_lt_exp_iff.mpr (by linarith)
  linarith

/-- The logistic kernel `k(x) = 4 / (2 + exp(x) + exp(-x))` (`main.tex:486`). -/
noncomputable def logisticKernel (x : ℝ) : ℝ :=
  4 / (2 + Real.exp x + Real.exp (-x))

/-- Formula for `logisticKernel`. -/
theorem logisticKernel_eq (x : ℝ) : logisticKernel x = 4 / (2 + Real.exp x + Real.exp (-x)) := by
  rfl

/-- `logisticKernel 0 = 1`. -/
@[simp]
theorem logisticKernel_zero : logisticKernel 0 = 1 := by
  rw [logisticKernel_eq]
  norm_num

/-- `logisticKernel x` is strictly positive for all `x`. -/
theorem logisticKernel_pos (x : ℝ) : 0 < logisticKernel x := by
  rw [logisticKernel_eq]
  positivity

/-- `logisticKernel` is even. -/
theorem logisticKernel_neg (x : ℝ) : logisticKernel (-x) = logisticKernel x := by
  rw [logisticKernel_eq, logisticKernel_eq, neg_neg]
  ring_nf

private lemma two_le_exp_add_exp_neg (x : ℝ) : 2 ≤ Real.exp x + Real.exp (-x) := by
  have h1 : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : 0 ≤ Real.exp (-x) * (Real.exp x - 1) ^ 2 := by positivity
  have h3 : Real.exp (-x) * (Real.exp x - 1) ^ 2 = Real.exp x + Real.exp (-x) - 2 := by
    calc Real.exp (-x) * (Real.exp x - 1) ^ 2
        = (Real.exp x * Real.exp (-x)) * Real.exp x -
            2 * (Real.exp x * Real.exp (-x)) + Real.exp (-x) := by ring
      _ = Real.exp x + Real.exp (-x) - 2 := by rw [h1]; ring
  linarith

private lemma exp_add_exp_neg_abs (x : ℝ) :
    Real.exp |x| + Real.exp (-|x|) = Real.exp x + Real.exp (-x) := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, neg_neg, add_comm]

private lemma exp_add_exp_neg_lt_of_abs_lt {x y : ℝ} (h : |y| < |x|) :
    Real.exp y + Real.exp (-y) < Real.exp x + Real.exp (-x) := by
  rw [← exp_add_exp_neg_abs y, ← exp_add_exp_neg_abs x]
  set a := Real.exp |x|
  set b := Real.exp |y|
  have hb1 : 1 ≤ b := Real.one_le_exp (abs_nonneg y)
  have hba : b < a := Real.exp_lt_exp.mpr h
  have ha0 : 0 < a := Real.exp_pos _
  have hb0 : 0 < b := Real.exp_pos _
  have hab : 1 < a * b := by nlinarith
  have hainv : Real.exp (-|x|) = a⁻¹ := Real.exp_neg |x|
  have hbinv : Real.exp (-|y|) = b⁻¹ := Real.exp_neg |y|
  rw [hainv, hbinv]
  have hdiff : (a + a⁻¹) - (b + b⁻¹) = (a - b) * (a * b - 1) / (a * b) := by
    field_simp
    ring
  have hpos : 0 < (a - b) * (a * b - 1) / (a * b) := by
    refine div_pos (mul_pos ?_ ?_) (mul_pos ha0 hb0) <;> linarith
  linarith

/-- `logisticKernel` is strictly decreasing in `|x|`. -/
theorem logisticKernel_strictAnti_abs {x y : ℝ} (h : |y| < |x|) :
    logisticKernel x < logisticKernel y := by
  rw [logisticKernel_eq, logisticKernel_eq]
  have hden : 0 < 2 + Real.exp y + Real.exp (-y) := by positivity
  have hlt : 2 + Real.exp y + Real.exp (-y) < 2 + Real.exp x + Real.exp (-x) := by
    linarith [exp_add_exp_neg_lt_of_abs_lt h]
  exact div_lt_div_of_pos_left (by norm_num) hden hlt

/-- **Logistic kernel validity (`main.tex:486`)**: `logisticKernel` is a kernel function. -/
theorem isKernelFunction_logisticKernel : IsKernelFunction logisticKernel where
  mem_Icc c := by
    refine ⟨(logisticKernel_pos c).le, ?_⟩
    rw [logisticKernel_eq]
    have h4 : 4 ≤ 2 + Real.exp c + Real.exp (-c) := by linarith [two_le_exp_add_exp_neg c]
    exact (div_le_one (by linarith)).mpr h4
  even := logisticKernel_neg
  antitone_abs {x y} h := (logisticKernel_strictAnti_abs h).le

/-! ### Empirical Kernel Density (`main.tex:472-475, 838`) -/

/-- The exact kernel density `K(q) = (1 / n) * ∑ i, k(‖q - x_i‖)` of a query point `q` with
respect to a finite dataset `x` and kernel `k` (`main.tex:474`). -/
noncomputable def kernelDensity {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (k : ℝ → ℝ) (x : ι → E) (q : E) : ℝ :=
  (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, k ‖q - x i‖

/-- Formula for `kernelDensity`. -/
theorem kernelDensity_eq {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (k : ℝ → ℝ) (x : ι → E) (q : E) :
    kernelDensity k x q = (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, k ‖q - x i‖ := by
  rfl

/-- For any kernel function, `kernelDensity k x q ≥ 0`. -/
theorem kernelDensity_nonneg {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    {k : ℝ → ℝ} (hk : IsKernelFunction k) (x : ι → E) (q : E) :
    0 ≤ kernelDensity k x q := by
  rw [kernelDensity_eq]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hk.nonneg _)

/-- For any kernel function, `kernelDensity k x q ≤ 1`. -/
theorem kernelDensity_le_one {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    {k : ℝ → ℝ} (hk : IsKernelFunction k) (x : ι → E) (q : E) :
    kernelDensity k x q ≤ 1 := by
  rw [kernelDensity_eq]
  by_cases hcard : Fintype.card ι = 0
  · simp [hcard]
  · have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    have hsum : ∑ i : ι, k ‖q - x i‖ ≤ (Fintype.card ι : ℝ) := by
      calc ∑ i : ι, k ‖q - x i‖ ≤ ∑ _i : ι, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ hk.le_one _
        _ = (Fintype.card ι : ℝ) := by simp
    calc (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, k ‖q - x i‖
        ≤ (1 / (Fintype.card ι : ℝ)) * (Fintype.card ι : ℝ) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := one_div_mul_cancel hpos.ne'

/-- **Self-query density lower bound (`main.tex:838`)**: querying any dataset point `x i` yields
`k(0) / n ≤ K(x i)`. In particular, for the Gaussian, exponential, and logistic kernels
(`k(0) = 1`), every dataset point has kernel density at least `1 / n` (matching STAG's default
`min_mu = 1 / n`). -/
theorem kernelDensity_self_ge {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    {k : ℝ → ℝ} (hk : IsKernelFunction k) (x : ι → E) (i : ι) :
    k 0 / (Fintype.card ι : ℝ) ≤ kernelDensity k x (x i) := by
  rw [kernelDensity_eq, div_eq_mul_inv, one_div, mul_comm ((Fintype.card ι : ℝ)⁻¹)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hsingle : k ‖x i - x i‖ ≤ ∑ j : ι, k ‖x i - x j‖ :=
    Finset.single_le_sum (f := fun j ↦ k ‖x i - x j‖) (fun j _ ↦ hk.nonneg _) (Finset.mem_univ i)
  simpa only [sub_self, norm_zero] using hsingle

/-- Kernel density is invariant under surjective isometries of the ambient metric space. -/
theorem kernelDensity_isometry {ι E F : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedAddCommGroup F] (k : ℝ → ℝ) (f : E ≃ᵢ F) (x : ι → E) (q : E) :
    kernelDensity k (fun i ↦ f (x i)) (f q) = kernelDensity k x q := by
  simp only [kernelDensity_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← dist_eq_norm (f q) (f (x i)), f.dist_eq, dist_eq_norm]

/-- Kernel density is invariant under simultaneous translation of dataset and query. -/
theorem kernelDensity_translate {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (k : ℝ → ℝ) (x : ι → E) (q v : E) :
    kernelDensity k (fun i ↦ x i + v) (q + v) = kernelDensity k x q := by
  simp only [kernelDensity_eq, add_sub_add_right_eq_sub]

/-! ### Finite-Domain `PMF` Expectation and Variance -/

/-- Expectation of a real-valued function under a finite-domain `PMF`. -/
noncomputable def pmfExpect {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) : ℝ :=
  ∑ ω : α, (p ω).toReal * f ω

/-- Variance of a real-valued function under a finite-domain `PMF`. -/
noncomputable def pmfVariance {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) : ℝ :=
  pmfExpect p fun ω ↦ (f ω - pmfExpect p f) ^ 2

/-- Formula for `pmfExpect`. -/
theorem pmfExpect_eq {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) :
    pmfExpect p f = ∑ ω : α, (p ω).toReal * f ω := by
  rfl

/-- Formula for `pmfVariance`. -/
theorem pmfVariance_eq {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) :
    pmfVariance p f = pmfExpect p fun ω ↦ (f ω - pmfExpect p f) ^ 2 := by
  rfl

/-- The probabilities of a finite-domain `PMF` sum to `1` in `ℝ`. -/
theorem sum_pmf_toReal_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ ω : α, (p ω).toReal = 1 := by
  have hsum : ∑ ω : α, p ω = 1 :=
    (tsum_fintype (L := SummationFilter.unconditional α) (fun ω ↦ p ω)).symm.trans p.tsum_coe
  have hne : ∀ ω ∈ (Finset.univ : Finset α), p ω ≠ ⊤ := fun ω _ ↦ p.apply_ne_top ω
  rw [← ENNReal.toReal_sum hne, hsum, ENNReal.toReal_one]

/-- Expectation of a constant equals that constant. -/
@[simp]
theorem pmfExpect_const {α : Type*} [Fintype α] (p : PMF α) (c : ℝ) :
    pmfExpect p (fun _ ↦ c) = c := by
  rw [pmfExpect_eq, ← Finset.sum_mul, sum_pmf_toReal_eq_one, one_mul]

/-- Expectation is additive. -/
theorem pmfExpect_add {α : Type*} [Fintype α] (p : PMF α) (f g : α → ℝ) :
    pmfExpect p (fun ω ↦ f ω + g ω) = pmfExpect p f + pmfExpect p g := by
  simp only [pmfExpect_eq, mul_add, Finset.sum_add_distrib]

/-- Expectation respects subtraction. -/
theorem pmfExpect_sub {α : Type*} [Fintype α] (p : PMF α) (f g : α → ℝ) :
    pmfExpect p (fun ω ↦ f ω - g ω) = pmfExpect p f - pmfExpect p g := by
  simp only [pmfExpect_eq, mul_sub, Finset.sum_sub_distrib]

/-- Expectation is homogeneous under scalar multiplication. -/
theorem pmfExpect_const_mul {α : Type*} [Fintype α] (p : PMF α) (c : ℝ) (f : α → ℝ) :
    pmfExpect p (fun ω ↦ c * f ω) = c * pmfExpect p f := by
  simp only [pmfExpect_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ ↦ by ring

/-- Expectation commutes with finite sums. -/
theorem pmfExpect_sum {α β : Type*} [Fintype α] (p : PMF α) (s : Finset β) (f : β → α → ℝ) :
    pmfExpect p (fun ω ↦ ∑ b ∈ s, f b ω) = ∑ b ∈ s, pmfExpect p (f b) := by
  simp only [pmfExpect_eq, Finset.mul_sum]
  exact Finset.sum_comm

/-- Expectation of a nonnegative function is nonnegative. -/
theorem pmfExpect_nonneg {α : Type*} [Fintype α] (p : PMF α) {f : α → ℝ}
    (hf : ∀ ω, 0 ≤ f ω) : 0 ≤ pmfExpect p f :=
  Finset.sum_nonneg fun ω _ ↦ mul_nonneg ENNReal.toReal_nonneg (hf ω)

/-- Expectation is monotone. -/
theorem pmfExpect_mono {α : Type*} [Fintype α] (p : PMF α) {f g : α → ℝ}
    (h : ∀ ω, f ω ≤ g ω) : pmfExpect p f ≤ pmfExpect p g :=
  Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (h ω) ENNReal.toReal_nonneg

/-- Marginal expectation of a single coordinate under an independent product `PMF.pi`. -/
theorem pmfExpect_pi_eval {ι : Type*} {α : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (α i)] (p : ∀ i, PMF (α i)) (i : ι) (f : α i → ℝ) :
    pmfExpect (Cslib.Probability.PMF.pi p) (fun ω ↦ f (ω i)) = pmfExpect (p i) f :=
  Cslib.Probability.PMF.sum_pi_mul_eval p i f

/-- Linearity of expectation for a sum of coordinate functions under `PMF.pi`. -/
theorem pmfExpect_pi_sum {ι : Type*} {α : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (α i)] (p : ∀ i, PMF (α i)) (f : ∀ i, α i → ℝ) :
    pmfExpect (Cslib.Probability.PMF.pi p) (fun ω ↦ ∑ i, f i (ω i)) =
      ∑ i, pmfExpect (p i) (f i) :=
  Cslib.Probability.PMF.sum_pi_mul_sum p f

/-- Expectation of a coin-flip indicator `if b then c else 0` equals `p * c`. -/
theorem pmfExpect_coin_ite (p : I) (c : ℝ) :
    pmfExpect (Cslib.Probability.PMF.coin p) (fun b ↦ if b then c else 0) = (p : ℝ) * c := by
  rw [pmfExpect_eq, Fintype.sum_bool]
  simp [Cslib.Probability.PMF.coin_apply_toReal]

/-- Factorization of expectation for two distinct coordinates under an independent product `PMF.pi`.
-/
theorem pmfExpect_pi_mul_of_ne {ι : Type*} {α : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (α i)] (p : ∀ i, PMF (α i)) {i j : ι} (hij : i ≠ j)
    (f : α i → ℝ) (g : α j → ℝ) :
    pmfExpect (Cslib.Probability.PMF.pi p) (fun ω ↦ f (ω i) * g (ω j)) =
      pmfExpect (p i) f * pmfExpect (p j) g := by
  let h : ∀ k : ι, α k → ℝ := fun k a ↦
    (p k a).toReal *
      if hk : k = i then f (hk ▸ a)
      else if hk' : k = j then g (hk' ▸ a)
      else 1
  have hprod_eq (ω : ∀ k, α k) :
      ∏ k : ι, h k (ω k) = (Cslib.Probability.PMF.pi p ω).toReal * (f (ω i) * g (ω j)) := by
    rw [Finset.prod_mul_distrib, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
    have hrest :
        ∏ k ∈ (Finset.univ.erase i).erase j,
          (if hk : k = i then f (hk ▸ ω k) else if hk' : k = j then g (hk' ▸ ω k) else 1) = 1 :=
      Finset.prod_eq_one fun k hk ↦ by
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [hki, hkj]
    rw [hrest, mul_one]
    simp [hij.symm]
  have hrhs_eq : ∏ k : ι, ∑ a : α k, h k a = pmfExpect (p i) f * pmfExpect (p j) g := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
    have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, ∑ a : α k, h k a = 1 :=
      Finset.prod_eq_one fun k hk ↦ by
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hsum : ∑ a : α k, h k a = ∑ a : α k, (p k a).toReal :=
          Finset.sum_congr rfl fun a _ ↦ by simp [h, hki, hkj]
        rw [hsum, sum_pmf_toReal_eq_one]
    rw [hrest, mul_one]
    have hi_term : ∑ a : α i, h i a = pmfExpect (p i) f :=
      Finset.sum_congr rfl fun a _ ↦ by simp [h]
    have hj_term : ∑ a : α j, h j a = pmfExpect (p j) g :=
      Finset.sum_congr rfl fun a _ ↦ by simp [h, hij.symm]
    rw [hi_term, hj_term]
  rw [pmfExpect_eq]
  calc ∑ ω : ∀ k, α k, (Cslib.Probability.PMF.pi p ω).toReal * (f (ω i) * g (ω j))
      = ∑ ω : ∀ k, α k, ∏ k : ι, h k (ω k) :=
        Finset.sum_congr rfl fun ω _ ↦ (hprod_eq ω).symm
    _ = ∏ k : ι, ∑ a : α k, h k a := (Fintype.prod_sum h).symm
    _ = pmfExpect (p i) f * pmfExpect (p j) g := hrhs_eq

/-- Variance is always nonnegative. -/
theorem pmfVariance_nonneg {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) :
    0 ≤ pmfVariance p f :=
  pmfExpect_nonneg p fun _ ↦ sq_nonneg _

/-- Standard expansion `Var(f) = E[f^2] - E[f]^2`. -/
theorem pmfVariance_eq_expect_sq_sub_sq {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) :
    pmfVariance p f = pmfExpect p (fun ω ↦ f ω ^ 2) - pmfExpect p f ^ 2 := by
  set μ := pmfExpect p f
  have hexp : (fun ω ↦ (f ω - μ) ^ 2) = fun ω ↦ (f ω ^ 2 - (2 * μ) * f ω) + μ ^ 2 :=
    funext fun ω ↦ by ring
  rw [pmfVariance_eq, hexp, pmfExpect_add, pmfExpect_sub, pmfExpect_const_mul, pmfExpect_const]
  ring

/-- Scaling a random variable by `c` scales its variance by `c ^ 2`. -/
theorem pmfVariance_const_mul {α : Type*} [Fintype α] (p : PMF α) (c : ℝ) (f : α → ℝ) :
    pmfVariance p (fun ω ↦ c * f ω) = c ^ 2 * pmfVariance p f := by
  rw [pmfVariance_eq, pmfExpect_const_mul]
  have hfun : (fun ω ↦ (c * f ω - c * pmfExpect p f) ^ 2) =
      fun ω ↦ c ^ 2 * (f ω - pmfExpect p f) ^ 2 := funext fun ω ↦ by ring
  rw [hfun, pmfExpect_const_mul, pmfVariance_eq]

/-- Variance of a scaled coin-flip indicator `if b then c else 0` equals `p * (1 - p) * c ^ 2`. -/
theorem pmfVariance_coin_ite (p : I) (c : ℝ) :
    pmfVariance (Cslib.Probability.PMF.coin p) (fun b ↦ if b then c else 0) =
      (p : ℝ) * (1 - (p : ℝ)) * c ^ 2 := by
  rw [pmfVariance_eq_expect_sq_sub_sq, pmfExpect_coin_ite]
  have hsq : (fun b : Bool ↦ (if b then c else 0) ^ 2) = fun b ↦ if b then c ^ 2 else 0 :=
    funext fun b ↦ by cases b <;> simp
  rw [hsq, pmfExpect_coin_ite]
  ring

/-- **Additivity of variance for independent coordinates (`PMF.pi`)**: the variance of a sum of
coordinatewise functions equals the sum of their individual variances. -/
theorem pmfVariance_pi_sum {ι : Type*} {α : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (α i)] (p : ∀ i, PMF (α i)) (f : ∀ i, α i → ℝ) :
    pmfVariance (Cslib.Probability.PMF.pi p) (fun ω ↦ ∑ i, f i (ω i)) =
      ∑ i, pmfVariance (p i) (f i) := by
  let g : ∀ i, α i → ℝ := fun i a ↦ f i a - pmfExpect (p i) (f i)
  have hg_zero (i : ι) : pmfExpect (p i) (g i) = 0 := by
    simp [g, pmfExpect_sub]
  rw [pmfVariance_eq, pmfExpect_pi_sum]
  have hcenter (ω : ∀ i, α i) :
      ((∑ i, f i (ω i)) - ∑ i, pmfExpect (p i) (f i)) ^ 2 =
        ∑ i : ι, ∑ j : ι, g i (ω i) * g j (ω j) := by
    rw [← Finset.sum_sub_distrib, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
  simp_rw [hcenter, pmfExpect_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · have hsq : (fun ω : ∀ k, α k ↦ g i (ω i) * g i (ω i)) =
        fun ω ↦ (fun a : α i ↦ (f i a - pmfExpect (p i) (f i)) ^ 2) (ω i) :=
      funext fun ω ↦ by simp [g, sq]
    rw [hsq, pmfExpect_pi_eval p i (fun a ↦ (f i a - pmfExpect (p i) (f i)) ^ 2), pmfVariance_eq]
  · intro j _ hji
    rw [pmfExpect_pi_mul_of_ne p hji.symm (g i) (g j), hg_zero i, zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- **Variance reduction under `R` independent repetitions (`main.tex:570`)**: averaging `R ≥ 1`
independent draws from `p` reduces variance by a factor of `1 / R`. -/
theorem pmfVariance_iid_avg {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) {R : ℕ}
    (hR : 0 < R) :
    pmfVariance (Cslib.Probability.PMF.pi fun _ : Fin R ↦ p)
        (fun ω ↦ (1 / (R : ℝ)) * ∑ r : Fin R, f (ω r)) =
      (1 / (R : ℝ)) * pmfVariance p f := by
  have hR_ne : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  rw [pmfVariance_const_mul, pmfVariance_pi_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end Papers.arxiv_2407_07096
