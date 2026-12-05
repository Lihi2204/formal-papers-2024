module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae san Kim, "Probabilistic
   bivariate Bell polynomials", arXiv:2403.16670, https://arxiv.org/abs/2403.16670. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.RBell
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2403_16670.BivariateBell
public import Papers.arxiv_2403_16670.ProbabilisticStirling

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Probability.Moments.MGFAnalytic
import Papers.arxiv_2403_16670.AnalyticCalculus

/-!
# Probabilistic Bivariate $r$-Bell Polynomials

This module formalizes the Section 2 theory of probabilistic bivariate $r$-Bell polynomials from
Kim and Kim's paper *Probabilistic bivariate Bell polynomials* (`arXiv:2403.16670`):

- The generating-function definition `probBivarRBell` (`\eqref{20}`) and its convergent Taylor
  expansion `hasSum_probBivarRBell_div_factorial`.
- Closed-form expansion `probBivarRBell_eq_sum` in terms of probabilistic $r$-Stirling numbers and
  falling factorials, together with the `Y = 1` specialization `probBivarRBell_const_one` and the
  `y → 0` limits `tendsto_probBivarRBell_div_zero`, `tendsto_probBivarRBell_div_sub_zero`, and
  `tendsto_probBivarBell_div_sub_zero`.
- Both Spivey-type bivariate addition recurrences: `probBivarRBell_add_rBell` (Theorem 2.4,
  `\eqref{22}`–`\eqref{23}`) and `probBivarRBell_add_bell` (Theorem 2.5,
  `\eqref{24}`), together with their `Y = 1` specializations `bivarRBell_add` (`\eqref{10}`) and
  `bivarRBell_add_bivarBell`.
- Both univariate $r$-Bell addition recurrences obtained as `y → 0` limits:
  `probRBell_add_rBell` (Theorem 2.6, `\eqref{25}`), `probRBell_add_bell` (Theorem 2.7,
  `\eqref{26}`), and the repaired `Y = 1` reduction `rBellPoly_add_eq_sum_touchardBellPoly`.

## Main declarations

- `Papers.arxiv_2403_16670.probBivarRBell`,
  `Papers.arxiv_2403_16670.hasSum_probBivarRBell_div_factorial`:
  definition and exponential generating series (`\eqref{20}`).
- `Papers.arxiv_2403_16670.probBivarRBell_eq_sum`: closed-form sum formula (Theorem 2.3,
  `\eqref{21}`).
- `Papers.arxiv_2403_16670.probBivarRBell_add_rBell`,
  `Papers.arxiv_2403_16670.probBivarRBell_add_bell`: bivariate $r$-Bell addition recurrences
  (Theorems 2.4 and 2.5, `\eqref{22}`–`\eqref{24}`).
- `Papers.arxiv_2403_16670.bivarRBell_add`,
  `Papers.arxiv_2403_16670.bivarRBell_add_eq_zheng_li`,
  `Papers.arxiv_2403_16670.bivarRBell_add_bivarBell`: classical `Y = 1` recurrences
  (`\eqref{10}`).
- `Papers.arxiv_2403_16670.probRBell_add_rBell`,
  `Papers.arxiv_2403_16670.probRBell_add_bell`,
  `Papers.arxiv_2403_16670.rBellPoly_add_eq_sum_touchardBellPoly`: univariate `y → 0` limits
  (Theorems 2.6 and 2.7, `\eqref{25}`–`\eqref{26}`, and corrected `Y = 1` remark).

## Source correspondence

- `\eqref{10}`, `\eqref{20}`–`\eqref{26}`, Theorems 2.3–2.7, and surrounding `Y = 1` / `y → 0`
  remarks in `main.tex` (`arXiv:2403.16670`).

## Formalization Notes

- In `main.tex` line 301 (`\eqref{25}`), the middle `\lim_{y \to 0}` step writes
  `\phi_{m+n}^Y(x/y, y)` instead of `\phi_{m+n, r}^Y(x/y, y)`.
- In `main.tex` lines 334–335 (the `Y = 1` remark after Theorem 2.7), the LHS omits `, r` on
  `\phi_{m+n, r}(x)` and the middle expression omits the multinomial coefficient
  `\binom{j}{l_1, \dots, l_k}`; `rBellPoly_add_eq_sum_touchardBellPoly` formalizes the corrected
  identity (`README.md#formalization-notes`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Nat Topology

namespace Papers.arxiv_2403_16670

section GeneratingFunction

/-- The probabilistic bivariate $r$-Bell polynomial associated with `Y` at order `n`, defined as
the `n`-th coefficient of `(1 + y * (mgf Y μ t - 1)) ^ x * Real.exp (r * t)` in `t ^ n / n!` at
`t = 0`. -/
noncomputable def probBivarRBell {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ) (μ : Measure Ω)
    (r n : ℕ) (x y : ℝ) : ℝ :=
  iteratedDeriv n (fun t ↦ (1 + y * (mgf Y μ t - 1)) ^ x * Real.exp ((r : ℝ) * t)) 0

/-- Definitional unfolding of `probBivarRBell`. -/
theorem probBivarRBell_def {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ) (μ : Measure Ω)
    (r n : ℕ) (x y : ℝ) :
    probBivarRBell Y μ r n x y =
      iteratedDeriv n (fun t ↦ (1 + y * (mgf Y μ t - 1)) ^ x * Real.exp ((r : ℝ) * t)) 0 := by
  unfold probBivarRBell
  rfl

/-- Specialization at `r = 0`: `probBivarRBell Y μ 0 n x y = probBivarBell Y μ n x y`. -/
@[simp]
theorem probBivarRBell_zero_left {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ) (μ : Measure Ω)
    (n : ℕ) (x y : ℝ) : probBivarRBell Y μ 0 n x y = probBivarBell Y μ n x y := by
  simp [probBivarRBell_def, probBivarBell_def]

/-- Base evaluation `probBivarRBell Y μ r 0 x y = 1` for any probability measure `μ`. -/
@[simp]
theorem probBivarRBell_zero_right {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (r : ℕ) (x y : ℝ) :
    probBivarRBell Y μ r 0 x y = 1 := by
  simp [probBivarRBell_def]

/-- Evaluation at `y = 0`: `probBivarRBell Y μ r n x 0 = (r : ℝ) ^ n`. -/
@[simp]
theorem probBivarRBell_zero_var_y {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ) (μ : Measure Ω)
    (r n : ℕ) (x : ℝ) :
    probBivarRBell Y μ r n x 0 = (r : ℝ) ^ n := by
  rw [probBivarRBell_def]
  simp [iteratedDeriv_exp_const_mul_zero]

/-- Analyticity of `t ↦ (1 + y * (mgf Y μ t - 1)) ^ x * Real.exp (r * t)` at `0`. -/
theorem analyticAt_one_add_mul_mgf_sub_one_rpow_mul_exp {Ω : Type*} [MeasurableSpace Ω]
    {Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : 0 ∈ interior (integrableExpSet Y μ)) (r : ℕ) (x y : ℝ) :
    AnalyticAt ℝ (fun t ↦ (1 + y * (mgf Y μ t - 1)) ^ x * Real.exp ((r : ℝ) * t)) 0 := by
  have h1 := analyticAt_one_add_mul_mgf_sub_one_rpow hY x y
  have h2 : AnalyticAt ℝ (fun t : ℝ ↦ Real.exp ((r : ℝ) * t)) 0 := by fun_prop
  exact h1.mul h2

/-- Generating series identity for `probBivarRBell`: for `t` sufficiently close to `0`,
$\sum_{n=0}^{\infty} \phi_{n, r}^Y(x, y) \frac{t^n}{n!} =
(1 + y (E[e^{Yt}] - 1))^x e^{rt}$. -/
theorem hasSum_probBivarRBell_div_factorial {Ω : Type*} [MeasurableSpace Ω]
    {Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : 0 ∈ interior (integrableExpSet Y μ)) (r : ℕ) (x y : ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      HasSum (fun n ↦ probBivarRBell Y μ r n x y * (t ^ n / (n ! : ℝ)))
        ((1 + y * (mgf Y μ t - 1)) ^ x * Real.exp ((r : ℝ) * t)) := by
  have hfps := (analyticAt_one_add_mul_mgf_sub_one_rpow_mul_exp hY r x y).hasFPowerSeriesAt
  filter_upwards [hasFPowerSeriesAt_iff.mp hfps] with t ht
  simp only [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, zero_add] at ht
  convert ht using 2 with n
  rw [probBivarRBell_def]
  ring

/-- Binomial convolution relating `probBivarRBell` and `probBivarBell`:
$\phi_{n, r}^Y(x, y) = \sum_{j=0}^n \binom{n}{j} \phi_j^Y(x, y) r^{n-j}$. -/
theorem probBivarRBell_eq_sum_choose_probBivarBell {Ω : Type*} [MeasurableSpace Ω]
    {Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : 0 ∈ interior (integrableExpSet Y μ)) (r n : ℕ) (x y : ℝ) :
    probBivarRBell Y μ r n x y =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * probBivarBell Y μ j x y * (r : ℝ) ^ (n - j) := by
  rw [probBivarRBell_def]
  have hc1 : ContDiffAt ℝ n (fun t ↦ (1 + y * (mgf Y μ t - 1)) ^ x) 0 :=
    (analyticAt_one_add_mul_mgf_sub_one_rpow hY x y).contDiffAt
  have hc2 : ContDiffAt ℝ n (fun t : ℝ ↦ Real.exp ((r : ℝ) * t)) 0 := by fun_prop
  rw [show (fun t ↦ (1 + y * (mgf Y μ t - 1)) ^ x * Real.exp ((r : ℝ) * t)) =
      (fun t ↦ (1 + y * (mgf Y μ t - 1)) ^ x) * (fun t ↦ Real.exp ((r : ℝ) * t)) from rfl]
  rw [iteratedDeriv_mul hc1 hc2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← probBivarBell_def, iteratedDeriv_exp_const_mul_zero]

end GeneratingFunction

section BivariateRBellExpansions

/-- Closed-form polynomial expansion of `probBivarRBell`:
$\phi_{n, r}^Y(x, y) = \sum_{k=0}^n {n+r \brace k+r}_{r, Y} (x)_k y^k$. -/
theorem probBivarRBell_eq_sum {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hY : 0 ∈ interior (integrableExpSet Y μ))
    (r n : ℕ) (x y : ℝ) :
    probBivarRBell Y μ r n x y =
      ∑ k ∈ Finset.range (n + 1),
        probRStirlingSecond Y μ r n k * (descPochhammer ℝ k).eval x * y ^ k := by
  rw [probBivarRBell_eq_sum_choose_probBivarBell hY r n x y]
  have hterm : ∀ j ∈ Finset.range (n + 1),
      (n.choose j : ℝ) * probBivarBell Y μ j x y * (r : ℝ) ^ (n - j) =
        ∑ k ∈ Finset.range (n + 1),
          ((n.choose j : ℝ) * probStirlingSecond Y μ j k * (r : ℝ) ^ (n - j)) *
            ((descPochhammer ℝ k).eval x * y ^ k) := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [probBivarBell_eq_sum hY j x y, Finset.mul_sum, Finset.sum_mul]
    have hex :
        (∑ k ∈ Finset.range (j + 1),
          (n.choose j : ℝ) * (probStirlingSecond Y μ j k * (descPochhammer ℝ k).eval x * y ^ k) *
            (r : ℝ) ^ (n - j)) =
        ∑ k ∈ Finset.range (j + 1),
          ((n.choose j : ℝ) * probStirlingSecond Y μ j k * (r : ℝ) ^ (n - j)) *
            ((descPochhammer ℝ k).eval x * y ^ k) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hex]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hjn)) fun k _ hkj ↦ ?_
    have hlt : j < k := by simp only [Finset.mem_range, not_lt] at hkj; omega
    rw [probStirlingSecond_eq_zero_of_lt _ _ hlt, mul_zero, zero_mul, zero_mul]
  have hrew :
      (∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * probBivarBell Y μ j x y * (r : ℝ) ^ (n - j)) =
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
        ((n.choose j : ℝ) * probStirlingSecond Y μ j k * (r : ℝ) ^ (n - j)) *
          ((descPochhammer ℝ k).eval x * y ^ k) :=
    Finset.sum_congr rfl hterm
  rw [hrew, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_mul, ← probRStirlingSecond_eq_sum_choose_probStirlingSecond hY r n k, mul_assoc]

/-- Specialization `Y = 1`: `probBivarRBell (fun _ ↦ 1) μ r n x y = bivarRBell r n x y`. -/
theorem probBivarRBell_const_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (r n : ℕ) (x y : ℝ) :
    probBivarRBell (fun _ : Ω ↦ (1 : ℝ)) μ r n x y = bivarRBell r n x y := by
  rw [probBivarRBell_eq_sum (zero_mem_interior_integrableExpSet_const 1 μ), bivarRBell_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [probRStirlingSecond_const_one]

/-- Limit `lim_{y → 0} probBivarRBell Y μ r i (x / y - k) y = probRBell Y μ r i x`. -/
theorem tendsto_probBivarRBell_div_sub_zero {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : 0 ∈ interior (integrableExpSet Y μ)) (r i k : ℕ) (x : ℝ) :
    Tendsto (fun y : ℝ ↦ probBivarRBell Y μ r i (x / y - (k : ℝ)) y) (𝓝[≠] 0)
      (𝓝 (probRBell Y μ r i x)) := by
  have heq : (fun y : ℝ ↦ probBivarRBell Y μ r i (x / y - (k : ℝ)) y) =
      fun y ↦ ∑ a ∈ Finset.range (i + 1),
        probRStirlingSecond Y μ r i a *
          ((descPochhammer ℝ a).eval (x / y - (k : ℝ)) * y ^ a) := by
    ext y
    rw [probBivarRBell_eq_sum hY]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  rw [heq, probRBell_def]
  refine tendsto_finsetSum _ fun a _ ↦ ?_
  exact (tendsto_descPochhammer_div_sub_mul_pow a k x).const_mul _

/-- Limit `lim_{y → 0} probBivarRBell Y μ r n (x / y) y = probRBell Y μ r n x`. -/
theorem tendsto_probBivarRBell_div_zero {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : 0 ∈ interior (integrableExpSet Y μ)) (r n : ℕ) (x : ℝ) :
    Tendsto (fun y : ℝ ↦ probBivarRBell Y μ r n (x / y) y) (𝓝[≠] 0)
      (𝓝 (probRBell Y μ r n x)) := by
  simpa using tendsto_probBivarRBell_div_sub_zero hY r n 0 x

/-- Limit `lim_{y → 0} probBivarBell Y μ i (x / y - k) y = probBell Y μ i x`. -/
theorem tendsto_probBivarBell_div_sub_zero {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : 0 ∈ interior (integrableExpSet Y μ)) (i k : ℕ) (x : ℝ) :
    Tendsto (fun y : ℝ ↦ probBivarBell Y μ i (x / y - (k : ℝ)) y) (𝓝[≠] 0)
      (𝓝 (probBell Y μ i x)) := by
  simpa using tendsto_probBivarRBell_div_sub_zero hY 0 i k x

end BivariateRBellExpansions

section Recurrences

private lemma piAntidiag_pos_filter_eq_empty_of_lt {k j : ℕ} (h : j < k) :
    (Finset.piAntidiag (Finset.univ : Finset (Fin k)) j).filter
      (fun l ↦ ∀ a : Fin k, 1 ≤ l a) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro l hl hpos
  rw [Finset.mem_piAntidiag] at hl
  have hsum : ∑ a : Fin k, l a = j := hl.1
  have hle : k ≤ ∑ a : Fin k, l a := by
    calc
      k = ∑ _a : Fin k, 1 := by simp
      _ ≤ ∑ a : Fin k, l a := Finset.sum_le_sum fun a _ ↦ hpos a
  omega

private lemma iteratedDeriv_one_add_mul_mgf_sub_one_rpow_mul_exp {Ω : Type*} [MeasurableSpace Ω]
    {Y : Ω → ℝ} {μ : Measure Ω} {t x y : ℝ}
    (ht : t ∈ interior (integrableExpSet Y μ))
    (hpos : 0 < 1 + y * (mgf Y μ t - 1)) (r m : ℕ) :
    iteratedDeriv m (fun z ↦ (1 + y * (mgf Y μ z - 1)) ^ x * Real.exp ((r : ℝ) * z)) t =
      ∑ k ∈ Finset.range (m + 1),
        ((descPochhammer ℝ k).eval x * y ^ k * (k ! : ℝ)⁻¹) *
          ∑ j ∈ Finset.Icc k m,
            ∑ l ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) j).filter
                (fun l ↦ ∀ a : Fin k, 1 ≤ l a),
              (m.choose j : ℝ) * (Nat.multinomial Finset.univ l : ℝ) * (r : ℝ) ^ (m - j) *
                ((1 + y * (mgf Y μ t - 1)) ^ (x - (k : ℝ)) * Real.exp ((r : ℝ) * t) *
                  ∏ a : Fin k, iteratedDeriv (l a) (mgf Y μ) t) := by
  have hc1 : ContDiffAt ℝ m (fun z ↦ (1 + y * (mgf Y μ z - 1)) ^ x) t :=
    (analyticAt_one_add_mul_mgf_sub_one_rpow_of_pos ht hpos).contDiffAt
  have hc2 : ContDiffAt ℝ m (fun z : ℝ ↦ Real.exp ((r : ℝ) * z)) t := by fun_prop
  rw [show (fun z ↦ (1 + y * (mgf Y μ z - 1)) ^ x * Real.exp ((r : ℝ) * z)) =
      (fun z ↦ (1 + y * (mgf Y μ z - 1)) ^ x) * (fun z ↦ Real.exp ((r : ℝ) * z)) from rfl]
  rw [iteratedDeriv_mul hc1 hc2]
  have houter :
      (∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℝ) * iteratedDeriv j (fun z ↦ (1 + y * (mgf Y μ z - 1)) ^ x) t *
          iteratedDeriv (m - j) (fun z : ℝ ↦ Real.exp ((r : ℝ) * z)) t) =
      ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1),
        ((descPochhammer ℝ k).eval x * y ^ k * (k ! : ℝ)⁻¹) *
          ∑ l ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) j).filter
              (fun l ↦ ∀ a : Fin k, 1 ≤ l a),
            (m.choose j : ℝ) * (Nat.multinomial Finset.univ l : ℝ) * (r : ℝ) ^ (m - j) *
              ((1 + y * (mgf Y μ t - 1)) ^ (x - (k : ℝ)) * Real.exp ((r : ℝ) * t) *
                ∏ a : Fin k, iteratedDeriv (l a) (mgf Y μ) t) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [iteratedDeriv_one_add_mul_mgf_sub_one_rpow_eq_sum ht hpos j,
      iteratedDeriv_exp_const_mul]
    have hex :
        ((m.choose j : ℝ) *
          ∑ k ∈ Finset.range (j + 1),
            (descPochhammer ℝ k).eval x * y ^ k / (k ! : ℝ) *
              (1 + y * (mgf Y μ t - 1)) ^ (x - (k : ℝ)) *
                ∑ l ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) j).filter
                    (fun l ↦ ∀ a : Fin k, 1 ≤ l a),
                  (Nat.multinomial Finset.univ l : ℝ) *
                    ∏ a : Fin k, iteratedDeriv (l a) (mgf Y μ) t) *
          ((r : ℝ) ^ (m - j) * Real.exp ((r : ℝ) * t)) =
        ∑ k ∈ Finset.range (j + 1),
          ((descPochhammer ℝ k).eval x * y ^ k * (k ! : ℝ)⁻¹) *
            ∑ l ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) j).filter
                (fun l ↦ ∀ a : Fin k, 1 ≤ l a),
              (m.choose j : ℝ) * (Nat.multinomial Finset.univ l : ℝ) * (r : ℝ) ^ (m - j) *
                ((1 + y * (mgf Y μ t - 1)) ^ (x - (k : ℝ)) * Real.exp ((r : ℝ) * t) *
                  ∏ a : Fin k, iteratedDeriv (l a) (mgf Y μ) t) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [hex]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hjm)) fun k _ hkj ↦ ?_
    have hlt : j < k := by simp only [Finset.mem_range, not_lt] at hkj; omega
    rw [piAntidiag_pos_filter_eq_empty_of_lt hlt, Finset.sum_empty, mul_zero]
  rw [houter, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  symm
  refine Finset.sum_subset (fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
    (Finset.mem_Icc.mp hj).2)) fun j hj hnot ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hlt : j < k := by simp only [Finset.mem_Icc, not_and, not_le] at hnot; omega
  rw [piAntidiag_pos_filter_eq_empty_of_lt hlt, Finset.sum_empty]

private lemma probBivarRBell_add_common {Ω : Type*} [MeasurableSpace Ω]
    {Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : 0 ∈ interior (integrableExpSet Y μ))
    (m n r : ℕ) (x y : ℝ)
    (T : ∀ k : ℕ, (Fin k → ℕ) → ℝ → ℝ)
    (hT_cont : ∀ k ∈ Finset.range (m + 1), ∀ j ∈ Finset.Icc k m,
      ∀ l ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) j).filter
        (fun l ↦ ∀ a : Fin k, 1 ≤ l a),
      ContDiffAt ℝ n (T k l) 0)
    (hT_eq : ∀ᶠ t in 𝓝 (0 : ℝ),
      ∀ k ∈ Finset.range (m + 1), ∀ j ∈ Finset.Icc k m,
        ∀ l ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) j).filter
          (fun l ↦ ∀ a : Fin k, 1 ≤ l a),
        (1 + y * (mgf Y μ t - 1)) ^ (x - (k : ℝ)) * Real.exp ((r : ℝ) * t) *
          ∏ a : Fin k, iteratedDeriv (l a) (mgf Y μ) t = T k l t) :
    probBivarRBell Y μ r (m + n) x y =
      ∑ k ∈ Finset.range (m + 1),
        ((descPochhammer ℝ k).eval x * y ^ k * (k ! : ℝ)⁻¹) *
          ∑ j ∈ Finset.Icc k m,
            ∑ l ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) j).filter
                (fun l ↦ ∀ a : Fin k, 1 ≤ l a),
              (m.choose j : ℝ) * (Nat.multinomial Finset.univ l : ℝ) * (r : ℝ) ^ (m - j) *
                iteratedDeriv n (T k l) 0 := by
  let F : ℝ → ℝ := fun t ↦ (1 + y * (mgf Y μ t - 1)) ^ x * Real.exp ((r : ℝ) * t)
  have hadd : probBivarRBell Y μ r (m + n) x y = iteratedDeriv n (iteratedDeriv m F) 0 := by
    rw [probBivarRBell_def, add_comm m n, iteratedDeriv_add_nat]
  rw [hadd]
  have hev : iteratedDeriv m F =ᶠ[𝓝 (0 : ℝ)]
      fun t ↦ ∑ k ∈ Finset.range (m + 1),
        ((descPochhammer ℝ k).eval x * y ^ k * (k ! : ℝ)⁻¹) *
          ∑ j ∈ Finset.Icc k m,
            ∑ l ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) j).filter
                (fun l ↦ ∀ a : Fin k, 1 ≤ l a),
              (m.choose j : ℝ) * (Nat.multinomial Finset.univ l : ℝ) * (r : ℝ) ^ (m - j) *
                T k l t := by
    filter_upwards [eventually_mem_interior_and_one_add_mul_mgf_pos hY y, hT_eq]
      with t ⟨ht, hpos⟩ hTt
    rw [iteratedDeriv_one_add_mul_mgf_sub_one_rpow_mul_exp ht hpos r m]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [hTt k hk j hj l hl]
  rw [hev.iteratedDeriv_eq n]
  have hcont_k : ∀ k ∈ Finset.range (m + 1),
      ContDiffAt ℝ n (fun t ↦
        ((descPochhammer ℝ k).eval x * y ^ k * (k ! : ℝ)⁻¹) *
          ∑ j ∈ Finset.Icc k m,
            ∑ l ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) j).filter
                (fun l ↦ ∀ a : Fin k, 1 ≤ l a),
              (m.choose j : ℝ) * (Nat.multinomial Finset.univ l : ℝ) * (r : ℝ) ^ (m - j) *
                T k l t) 0 := by
    intro k hk
    refine ContDiffAt.mul contDiffAt_const (ContDiffAt.sum fun j hj ↦ ContDiffAt.sum fun l hl ↦ ?_)
    exact ContDiffAt.mul contDiffAt_const (hT_cont k hk j hj l hl)
  rw [iteratedDeriv_fun_sum hcont_k]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [iteratedDeriv_const_mul_field]
  congr 1
  have hcont_j : ∀ j ∈ Finset.Icc k m,
      ContDiffAt ℝ n (fun t ↦
        ∑ l ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) j).filter
            (fun l ↦ ∀ a : Fin k, 1 ≤ l a),
          (m.choose j : ℝ) * (Nat.multinomial Finset.univ l : ℝ) * (r : ℝ) ^ (m - j) *
            T k l t) 0 := fun j hj ↦
    ContDiffAt.sum fun l hl ↦ ContDiffAt.mul contDiffAt_const (hT_cont k hk j hj l hl)
  rw [iteratedDeriv_fun_sum hcont_j]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hcont_l : ∀ l ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) j).filter
      (fun l ↦ ∀ a : Fin k, 1 ≤ l a),
      ContDiffAt ℝ n (fun t ↦
        (m.choose j : ℝ) * (Nat.multinomial Finset.univ l : ℝ) * (r : ℝ) ^ (m - j) *
          T k l t) 0 := fun l hl ↦
    ContDiffAt.mul contDiffAt_const (hT_cont k hk j hj l hl)
  rw [iteratedDeriv_fun_sum hcont_l]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [iteratedDeriv_const_mul_field]

/-- First Spivey-type bivariate addition recurrence for probabilistic bivariate $r$-Bell
polynomials, expressing $\phi_{m+n, r}^Y(x, y)$ in terms of $\phi_{i, r}^Y(x - k, y)$ and
unshifted mixed moments $E[S_k^{n-i} \prod_{a=1}^k Y_a^{l_a}]$. -/
theorem probBivarRBell_add_rBell {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {Y : Ω → ℝ} {μ : Measure Ω} {Yseq : ℕ → Ω' → ℝ} {ν : Measure Ω'}
    [IsProbabilityMeasure μ]
    (hY : 0 ∈ interior (integrableExpSet Y μ))
    (hInd : iIndepFun Yseq ν) (hIdent : ∀ j : ℕ, IdentDistrib (Yseq j) Y ν μ)
    (r m n : ℕ) (x y : ℝ) :
    probBivarRBell Y μ r (m + n) x y =
      ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
        (n.choose i : ℝ) * probBivarRBell Y μ r i (x - (k : ℝ)) y *
          ((descPochhammer ℝ k).eval x * y ^ k * (k ! : ℝ)⁻¹) *
          ∑ j ∈ Finset.Icc k m,
            ∑ l ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) j).filter
                (fun l ↦ ∀ a : Fin k, 1 ≤ l a),
              (m.choose j : ℝ) * (Nat.multinomial Finset.univ l : ℝ) * (r : ℝ) ^ (m - j) *
                ∫ ω', (∑ a ∈ Finset.range k, Yseq a ω') ^ (n - i) *
                  ∏ a : Fin k, Yseq a.1 ω' ^ l a ∂ν := by
  let T : ∀ k : ℕ, (Fin k → ℕ) → ℝ → ℝ := fun k l t ↦
    ((1 + y * (mgf Y μ t - 1)) ^ (x - (k : ℝ)) * Real.exp ((r : ℝ) * t)) *
      ∏ a : Fin k, iteratedDeriv (l a) (mgf Y μ) t
  have hT_cont : ∀ k ∈ Finset.range (m + 1), ∀ j ∈ Finset.Icc k m,
      ∀ l ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) j).filter
        (fun l ↦ ∀ a : Fin k, 1 ≤ l a),
      ContDiffAt ℝ n (T k l) 0 := by
    intro k _ j _ l _
    refine ContDiffAt.mul ?_ ?_
    · exact (analyticAt_one_add_mul_mgf_sub_one_rpow_mul_exp hY r (x - (k : ℝ)) y).contDiffAt
    · exact contDiffAt_prod fun a _ ↦ (analyticAt_iteratedDeriv_mgf hY (l a)).contDiffAt
  have hT_eq : ∀ᶠ t in 𝓝 (0 : ℝ),
      ∀ k ∈ Finset.range (m + 1), ∀ j ∈ Finset.Icc k m,
        ∀ l ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) j).filter
          (fun l ↦ ∀ a : Fin k, 1 ≤ l a),
        (1 + y * (mgf Y μ t - 1)) ^ (x - (k : ℝ)) * Real.exp ((r : ℝ) * t) *
          ∏ a : Fin k, iteratedDeriv (l a) (mgf Y μ) t = T k l t := by
    exact Eventually.of_forall fun _ _ _ _ _ _ _ ↦ rfl
  have hbase := probBivarRBell_add_common hY m n r x y T hT_cont hT_eq
  rw [hbase, Finset.sum_comm]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      ((descPochhammer ℝ k).eval x * y ^ k * (k ! : ℝ)⁻¹) *
        (∑ j ∈ Finset.Icc k m,
          ∑ l ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) j).filter
              (fun l ↦ ∀ a : Fin k, 1 ≤ l a),
            (m.choose j : ℝ) * (Nat.multinomial Finset.univ l : ℝ) * (r : ℝ) ^ (m - j) *
              iteratedDeriv n (T k l) 0) =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * probBivarRBell Y μ r i (x - (k : ℝ)) y *
          ((descPochhammer ℝ k).eval x * y ^ k * (k ! : ℝ)⁻¹) *
          ∑ j ∈ Finset.Icc k m,
            ∑ l ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) j).filter
                (fun l ↦ ∀ a : Fin k, 1 ≤ l a),
              (m.choose j : ℝ) * (Nat.multinomial Finset.univ l : ℝ) * (r : ℝ) ^ (m - j) *
                ∫ ω', (∑ a ∈ Finset.range k, Yseq a ω') ^ (n - i) *
                  ∏ a : Fin k, Yseq a.1 ω' ^ l a ∂ν := by
    intro k _
    have hderiv : ∀ l : Fin k → ℕ,
        iteratedDeriv n (T k l) 0 =
          ∑ i ∈ Finset.range (n + 1),
            (n.choose i : ℝ) * probBivarRBell Y μ r i (x - (k : ℝ)) y *
              ∫ ω', (∑ a ∈ Finset.range k, Yseq a ω') ^ (n - i) *
                ∏ a : Fin k, Yseq a.1 ω' ^ l a ∂ν := by
      intro l
      have hc1 : ContDiffAt ℝ n
          (fun t ↦ (1 + y * (mgf Y μ t - 1)) ^ (x - (k : ℝ)) * Real.exp ((r : ℝ) * t)) 0 :=
        (analyticAt_one_add_mul_mgf_sub_one_rpow_mul_exp hY r (x - (k : ℝ)) y).contDiffAt
      have hc2 : ContDiffAt ℝ n (fun t ↦ ∏ a : Fin k, iteratedDeriv (l a) (mgf Y μ) t) 0 :=
        contDiffAt_prod fun a _ ↦ (analyticAt_iteratedDeriv_mgf hY (l a)).contDiffAt
      change iteratedDeriv n
        ((fun t ↦ (1 + y * (mgf Y μ t - 1)) ^ (x - (k : ℝ)) * Real.exp ((r : ℝ) * t)) *
          (fun t ↦ ∏ a : Fin k, iteratedDeriv (l a) (mgf Y μ) t)) 0 = _
      rw [iteratedDeriv_mul hc1 hc2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← probBivarRBell_def, iteratedDeriv_fin_prod_mgf_zero hY hInd hIdent (n - i) l]
    simp_rw [hderiv, Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun j _ ↦ Finset.sum_comm), Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]

private lemma sum_Icc_piAntidiag_const (r m k : ℕ) (hkm : k ≤ m) (c : ℝ) :
    ∑ j ∈ Finset.Icc k m,
      (m.choose j : ℝ) *
        ∑ l ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) j).filter
            (fun l ↦ ∀ a : Fin k, 1 ≤ l a),
          (Nat.multinomial Finset.univ l : ℝ) * c * (r : ℝ) ^ (m - j) =
      (k ! : ℝ) * (Nat.rStirlingSecond r (m + r) (k + r) : ℝ) * c := by
  have hstep : ∀ j ∈ Finset.Icc k m,
      (m.choose j : ℝ) *
        ∑ l ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) j).filter
            (fun l ↦ ∀ a : Fin k, 1 ≤ l a),
          (Nat.multinomial Finset.univ l : ℝ) * c * (r : ℝ) ^ (m - j) =
      (k ! : ℝ) * ((m.choose j : ℝ) * (j.stirlingSecond k : ℝ) * (r : ℝ) ^ (m - j)) * c := by
    intro j _
    have hfactor : ∀ l ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) j).filter
        (fun l ↦ ∀ a : Fin k, 1 ≤ l a),
        (Nat.multinomial Finset.univ l : ℝ) * c * (r : ℝ) ^ (m - j) =
        (c * (r : ℝ) ^ (m - j)) * (Nat.multinomial Finset.univ l : ℝ) := by
      intro l _; ring
    rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum, sum_piAntidiag_pos_multinomial_eq j k]
    ring
  rw [Finset.sum_congr rfl hstep, ← Finset.sum_mul, ← Finset.mul_sum]
  have hrst := congrArg (Nat.cast (R := ℝ)) (Nat.rStirlingSecond_add_add_eq_sum_Icc r hkm)
  push_cast at hrst
  rw [← hrst]

/-- Classical `Y = 1` reduction of the first bivariate $r$-Bell recurrence:
$\phi_{m+n, r}(x, y) = \sum_{i=0}^n \sum_{k=0}^m \binom{n}{i} \phi_{i, r}(x - k, y)
(x)_k y^k k^{n-i} \genfrac{\{}{\}}{0pt}{}{m+r}{k+r}_r$. -/
theorem bivarRBell_add (r m n : ℕ) (x y : ℝ) :
    bivarRBell r (m + n) x y =
      ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
        (n.choose i : ℝ) * bivarRBell r i (x - (k : ℝ)) y *
          (descPochhammer ℝ k).eval x * y ^ k * (k : ℝ) ^ (n - i) *
          (Nat.rStirlingSecond r (m + r) (k + r) : ℝ) := by
  let μ : Measure Unit := Measure.dirac ()
  let Yseq : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  let ν : Measure (ℕ → ℝ) := copyMeasure (fun _ : Unit ↦ (1 : ℝ)) μ
  have hY : 0 ∈ interior (integrableExpSet (fun _ : Unit ↦ (1 : ℝ)) μ) :=
    zero_mem_interior_integrableExpSet_const 1 μ
  have hInd : iIndepFun Yseq ν :=
    iIndepFun_eval_copyMeasure (Y := fun _ : Unit ↦ (1 : ℝ)) (μ := μ)
  have hIdent : ∀ j : ℕ, IdentDistrib (Yseq j) (fun _ : Unit ↦ (1 : ℝ)) ν μ := fun j ↦
    identDistrib_eval_copyMeasure (aemeasurable_const) j
  have hmain := probBivarRBell_add_rBell hY hInd hIdent r m n x y
  simp_rw [probBivarRBell_const_one] at hmain
  rw [hmain]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hint : ∀ l : Fin k → ℕ,
      ∫ ω', (∑ a ∈ Finset.range k, Yseq a ω') ^ (n - i) * ∏ a : Fin k, Yseq a.1 ω' ^ l a ∂ν =
        (k : ℝ) ^ (n - i) := by
    intro l
    have hν : ν = Measure.dirac (fun _ : ℕ ↦ (1 : ℝ)) := copyMeasure_const 1 μ
    rw [hν, integral_dirac]
    simp [Yseq]
  have hrew :
      (∑ j ∈ Finset.Icc k m,
        ∑ l ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) j).filter
            (fun l ↦ ∀ a : Fin k, 1 ≤ l a),
          (m.choose j : ℝ) * (Nat.multinomial Finset.univ l : ℝ) * (r : ℝ) ^ (m - j) *
            ∫ ω', (∑ a ∈ Finset.range k, Yseq a ω') ^ (n - i) *
              ∏ a : Fin k, Yseq a.1 ω' ^ l a ∂ν) =
      (k ! : ℝ) * (Nat.rStirlingSecond r (m + r) (k + r) : ℝ) * (k : ℝ) ^ (n - i) := by
    calc
      _ = ∑ j ∈ Finset.Icc k m, (m.choose j : ℝ) *
            ∑ l ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) j).filter
                (fun l ↦ ∀ a : Fin k, 1 ≤ l a),
              (Nat.multinomial Finset.univ l : ℝ) * (k : ℝ) ^ (n - i) * (r : ℝ) ^ (m - j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [hint l]
          ring
      _ = (k ! : ℝ) * (Nat.rStirlingSecond r (m + r) (k + r) : ℝ) * (k : ℝ) ^ (n - i) :=
          sum_Icc_piAntidiag_const r m k hkm ((k : ℝ) ^ (n - i))
  rw [hrew]
  have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hkf]

/-- Zheng–Li recurrence for classical bivariate $r$-Bell polynomials:
$\phi_{m+n, r}(x, y) = \sum_{k=0}^m \sum_{i=0}^n k^{n-i} \binom{n}{i}
\genfrac{\{}{\}}{0pt}{}{m+r}{k+r}_r \phi_{i, r}(x - k, y) (x)_k y^k$. -/
theorem bivarRBell_add_eq_zheng_li (r m n : ℕ) (x y : ℝ) :
    bivarRBell r (m + n) x y =
      ∑ k ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (n + 1),
        (k : ℝ) ^ (n - i) * (n.choose i : ℝ) *
          (Nat.rStirlingSecond r (m + r) (k + r) : ℝ) *
          bivarRBell r i (x - (k : ℝ)) y * (descPochhammer ℝ k).eval x * y ^ k := by
  rw [bivarRBell_add r m n x y, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private noncomputable def shiftedMixedSum {Ω' : Type*} [MeasurableSpace Ω']
    (Yseq : ℕ → Ω' → ℝ) (ν : Measure Ω') (r m k q : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc k m,
    (m.choose j : ℝ) *
      ∑ l ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) j).filter
          (fun l ↦ ∀ a : Fin k, 1 ≤ l a),
        (Nat.multinomial Finset.univ l : ℝ) *
          (∫ ω', ((∑ a ∈ Finset.range k, Yseq a ω') + (r : ℝ)) ^ q *
            ∏ a : Fin k, Yseq a.1 ω' ^ l a ∂ν) *
          (r : ℝ) ^ (m - j)

private lemma shiftedMixedSum_const_one {Ω' : Type*} [MeasurableSpace Ω']
    {Yseq : ℕ → Ω' → ℝ} {ν : Measure Ω'} (r m k q : ℕ) (hkm : k ≤ m)
    (hint : ∀ l : Fin k → ℕ,
      ∫ ω', ((∑ a ∈ Finset.range k, Yseq a ω') + (r : ℝ)) ^ q *
          ∏ a : Fin k, Yseq a.1 ω' ^ l a ∂ν =
        ((r : ℝ) + (k : ℝ)) ^ q) :
    shiftedMixedSum Yseq ν r m k q =
      (k ! : ℝ) * (Nat.rStirlingSecond r (m + r) (k + r) : ℝ) *
        ((r : ℝ) + (k : ℝ)) ^ q := by
  calc
    shiftedMixedSum Yseq ν r m k q
      = ∑ j ∈ Finset.Icc k m, (m.choose j : ℝ) *
          ∑ l ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) j).filter
              (fun l ↦ ∀ a : Fin k, 1 ≤ l a),
            (Nat.multinomial Finset.univ l : ℝ) * ((r : ℝ) + (k : ℝ)) ^ q *
              (r : ℝ) ^ (m - j) := by
        refine Finset.sum_congr rfl fun j _ ↦ congrArg _ (Finset.sum_congr rfl fun l _ ↦ ?_)
        rw [hint l]
    _ = (k ! : ℝ) * (Nat.rStirlingSecond r (m + r) (k + r) : ℝ) *
          ((r : ℝ) + (k : ℝ)) ^ q :=
        sum_Icc_piAntidiag_const r m k hkm (((r : ℝ) + (k : ℝ)) ^ q)

/-- Second Spivey-type bivariate addition recurrence for probabilistic bivariate $r$-Bell
polynomials, expressing $\phi_{m+n, r}^Y(x, y)$ in terms of unshifted $\phi_i^Y(x - k, y)$ and
shifted mixed moments $E[(S_k + r)^{n-i} \prod_{a=1}^k Y_a^{l_a}]$. -/
theorem probBivarRBell_add_bell {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {Y : Ω → ℝ} {μ : Measure Ω} {Yseq : ℕ → Ω' → ℝ} {ν : Measure Ω'}
    [IsProbabilityMeasure μ]
    (hY : 0 ∈ interior (integrableExpSet Y μ))
    (hInd : iIndepFun Yseq ν) (hIdent : ∀ j : ℕ, IdentDistrib (Yseq j) Y ν μ)
    (r m n : ℕ) (x y : ℝ) :
    probBivarRBell Y μ r (m + n) x y =
      ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
        (k ! : ℝ)⁻¹ * (n.choose i : ℝ) * (descPochhammer ℝ k).eval x * y ^ k *
          probBivarBell Y μ i (x - (k : ℝ)) y *
          ∑ j ∈ Finset.Icc k m,
            (m.choose j : ℝ) *
              ∑ l ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) j).filter
                  (fun l ↦ ∀ a : Fin k, 1 ≤ l a),
                (Nat.multinomial Finset.univ l : ℝ) *
                  (∫ ω', ((∑ a ∈ Finset.range k, Yseq a ω') + (r : ℝ)) ^ (n - i) *
                    ∏ a : Fin k, Yseq a.1 ω' ^ l a ∂ν) *
                  (r : ℝ) ^ (m - j) := by
  let T : ∀ k : ℕ, (Fin k → ℕ) → ℝ → ℝ := fun k l t ↦
    (1 + y * (mgf Y μ t - 1)) ^ (x - (k : ℝ)) *
      (Real.exp ((r : ℝ) * t) * ∏ a : Fin k, iteratedDeriv (l a) (mgf Y μ) t)
  have hT_cont : ∀ k ∈ Finset.range (m + 1), ∀ j ∈ Finset.Icc k m,
      ∀ l ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) j).filter
        (fun l ↦ ∀ a : Fin k, 1 ≤ l a),
      ContDiffAt ℝ n (T k l) 0 := by
    intro k _ j _ l _
    refine ContDiffAt.mul ?_ (ContDiffAt.mul (by fun_prop) ?_)
    · exact (analyticAt_one_add_mul_mgf_sub_one_rpow hY (x - (k : ℝ)) y).contDiffAt
    · exact contDiffAt_prod fun a _ ↦ (analyticAt_iteratedDeriv_mgf hY (l a)).contDiffAt
  have hT_eq : ∀ᶠ t in 𝓝 (0 : ℝ),
      ∀ k ∈ Finset.range (m + 1), ∀ j ∈ Finset.Icc k m,
        ∀ l ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) j).filter
          (fun l ↦ ∀ a : Fin k, 1 ≤ l a),
        (1 + y * (mgf Y μ t - 1)) ^ (x - (k : ℝ)) * Real.exp ((r : ℝ) * t) *
          ∏ a : Fin k, iteratedDeriv (l a) (mgf Y μ) t = T k l t := by
    exact Eventually.of_forall fun _ _ _ _ _ _ _ ↦ by simp only [T]; ring
  have hbase := probBivarRBell_add_common hY m n r x y T hT_cont hT_eq
  rw [hbase, Finset.sum_comm]
  have hderiv : ∀ (k : ℕ) (l : Fin k → ℕ),
      iteratedDeriv n (T k l) 0 =
        ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * probBivarBell Y μ i (x - (k : ℝ)) y *
            ∫ ω', ((∑ a ∈ Finset.range k, Yseq a ω') + (r : ℝ)) ^ (n - i) *
              ∏ a : Fin k, Yseq a.1 ω' ^ l a ∂ν := by
    intro k l
    have hc1 : ContDiffAt ℝ n (fun t ↦ (1 + y * (mgf Y μ t - 1)) ^ (x - (k : ℝ))) 0 :=
      (analyticAt_one_add_mul_mgf_sub_one_rpow hY (x - (k : ℝ)) y).contDiffAt
    have hc2 : ContDiffAt ℝ n
        (fun t ↦ Real.exp ((r : ℝ) * t) * ∏ a : Fin k, iteratedDeriv (l a) (mgf Y μ) t) 0 :=
      ContDiffAt.mul (by fun_prop)
        (contDiffAt_prod fun a _ ↦ (analyticAt_iteratedDeriv_mgf hY (l a)).contDiffAt)
    change iteratedDeriv n
      ((fun t ↦ (1 + y * (mgf Y μ t - 1)) ^ (x - (k : ℝ))) *
        (fun t ↦ Real.exp ((r : ℝ) * t) * ∏ a : Fin k, iteratedDeriv (l a) (mgf Y μ) t)) 0 = _
    rw [iteratedDeriv_mul hc1 hc2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← probBivarBell_def, iteratedDeriv_exp_mul_fin_prod_mgf_zero hY hInd hIdent r (n - i) l]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      ((descPochhammer ℝ k).eval x * y ^ k * (k ! : ℝ)⁻¹) *
        (∑ j ∈ Finset.Icc k m,
          ∑ l ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) j).filter
              (fun l ↦ ∀ a : Fin k, 1 ≤ l a),
            (m.choose j : ℝ) * (Nat.multinomial Finset.univ l : ℝ) * (r : ℝ) ^ (m - j) *
              iteratedDeriv n (T k l) 0) =
      ∑ i ∈ Finset.range (n + 1),
        (k ! : ℝ)⁻¹ * (n.choose i : ℝ) * (descPochhammer ℝ k).eval x * y ^ k *
          probBivarBell Y μ i (x - (k : ℝ)) y * shiftedMixedSum Yseq ν r m k (n - i) := by
    intro k _
    simp_rw [hderiv k, Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun j _ ↦ Finset.sum_comm), Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [shiftedMixedSum]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [Finset.sum_congr rfl hterm]
  simp only [shiftedMixedSum]

/-- Classical `Y = 1` reduction of the second bivariate $r$-Bell recurrence:
$\phi_{m+n, r}(x, y) = \sum_{i=0}^n \sum_{k=0}^m \binom{n}{i} (x)_k y^k \phi_i(x - k, y)
\genfrac{\{}{\}}{0pt}{}{m+r}{k+r}_r (r + k)^{n-i}$. -/
theorem bivarRBell_add_bivarBell (r m n : ℕ) (x y : ℝ) :
    bivarRBell r (m + n) x y =
      ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
        (n.choose i : ℝ) * (descPochhammer ℝ k).eval x * y ^ k *
          bivarBell i (x - (k : ℝ)) y * (Nat.rStirlingSecond r (m + r) (k + r) : ℝ) *
          ((r : ℝ) + (k : ℝ)) ^ (n - i) := by
  let μ : Measure Unit := Measure.dirac ()
  let Yseq : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  let ν : Measure (ℕ → ℝ) := copyMeasure (fun _ : Unit ↦ (1 : ℝ)) μ
  have hY : 0 ∈ interior (integrableExpSet (fun _ : Unit ↦ (1 : ℝ)) μ) :=
    zero_mem_interior_integrableExpSet_const 1 μ
  have hInd : iIndepFun Yseq ν :=
    iIndepFun_eval_copyMeasure (Y := fun _ : Unit ↦ (1 : ℝ)) (μ := μ)
  have hIdent : ∀ j : ℕ, IdentDistrib (Yseq j) (fun _ : Unit ↦ (1 : ℝ)) ν μ := fun j ↦
    identDistrib_eval_copyMeasure (aemeasurable_const) j
  have hmain := probBivarRBell_add_bell hY hInd hIdent r m n x y
  simp_rw [probBivarRBell_const_one, probBivarBell_const_one] at hmain
  rw [hmain]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hint : ∀ l : Fin k → ℕ,
      ∫ ω', ((∑ a ∈ Finset.range k, Yseq a ω') + (r : ℝ)) ^ (n - i) *
          ∏ a : Fin k, Yseq a.1 ω' ^ l a ∂ν =
        ((r : ℝ) + (k : ℝ)) ^ (n - i) := by
    intro l
    have hν : ν = Measure.dirac (fun _ : ℕ ↦ (1 : ℝ)) := copyMeasure_const 1 μ
    rw [hν, integral_dirac]
    simp [Yseq, add_comm]
  have hrew :
      shiftedMixedSum Yseq ν r m k (n - i) =
        (k ! : ℝ) * (Nat.rStirlingSecond r (m + r) (k + r) : ℝ) *
          ((r : ℝ) + (k : ℝ)) ^ (n - i) :=
    shiftedMixedSum_const_one r m k (n - i) hkm hint
  change _ * shiftedMixedSum Yseq ν r m k (n - i) = _
  rw [hrew]
  have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hkf]

end Recurrences

section UnivariateLimits

/-- First univariate probabilistic $r$-Bell addition recurrence, obtained from
`probBivarRBell_add_rBell` as `y → 0`:
$\phi_{m+n, r}^Y(x) = \sum_{i=0}^n \sum_{k=0}^m \binom{n}{i} \phi_{i, r}^Y(x) x^k \frac{1}{k!}
\sum_{j=k}^m \binom{m}{j} \sum_{l_1+\cdots+l_k=j} \binom{j}{l_1,\dots,l_k} r^{m-j}
E\big[S_k^{n-i} \prod_{a=1}^k Y_a^{l_a}\big]$. -/
theorem probRBell_add_rBell {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {Y : Ω → ℝ} {μ : Measure Ω} {Yseq : ℕ → Ω' → ℝ} {ν : Measure Ω'}
    [IsProbabilityMeasure μ]
    (hY : 0 ∈ interior (integrableExpSet Y μ))
    (hInd : iIndepFun Yseq ν) (hIdent : ∀ j : ℕ, IdentDistrib (Yseq j) Y ν μ)
    (r m n : ℕ) (x : ℝ) :
    probRBell Y μ r (m + n) x =
      ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
        (n.choose i : ℝ) * probRBell Y μ r i x * x ^ k * (k ! : ℝ)⁻¹ *
          ∑ j ∈ Finset.Icc k m,
            (m.choose j : ℝ) *
              ∑ l ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) j).filter
                  (fun l ↦ ∀ a : Fin k, 1 ≤ l a),
                (Nat.multinomial Finset.univ l : ℝ) * (r : ℝ) ^ (m - j) *
                  ∫ ω', (∑ a ∈ Finset.range k, Yseq a ω') ^ (n - i) *
                    ∏ a : Fin k, Yseq a.1 ω' ^ l a ∂ν := by
  let S : ℕ → ℕ → ℝ := fun i k ↦ ∑ j ∈ Finset.Icc k m,
    (m.choose j : ℝ) *
      ∑ l ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) j).filter
          (fun l ↦ ∀ a : Fin k, 1 ≤ l a),
        (Nat.multinomial Finset.univ l : ℝ) * (r : ℝ) ^ (m - j) *
          ∫ ω', (∑ a ∈ Finset.range k, Yseq a ω') ^ (n - i) *
            ∏ a : Fin k, Yseq a.1 ω' ^ l a ∂ν
  change probRBell Y μ r (m + n) x =
    ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
      (n.choose i : ℝ) * probRBell Y μ r i x * x ^ k * (k ! : ℝ)⁻¹ * S i k
  have hLHS := tendsto_probBivarRBell_div_zero hY r (m + n) x
  have hfun : (fun y : ℝ ↦ probBivarRBell Y μ r (m + n) (x / y) y) =
      fun y : ℝ ↦
        ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
          (n.choose i : ℝ) * probBivarRBell Y μ r i (x / y - (k : ℝ)) y *
            ((descPochhammer ℝ k).eval (x / y) * y ^ k * (k ! : ℝ)⁻¹) * S i k := by
    ext y
    rw [probBivarRBell_add_rBell hY hInd hIdent r m n (x / y) y]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hS :
        (∑ j ∈ Finset.Icc k m,
          ∑ l ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) j).filter
              (fun l ↦ ∀ a : Fin k, 1 ≤ l a),
            (m.choose j : ℝ) * (Nat.multinomial Finset.univ l : ℝ) * (r : ℝ) ^ (m - j) *
              ∫ ω', (∑ a ∈ Finset.range k, Yseq a ω') ^ (n - i) *
                ∏ a : Fin k, Yseq a.1 ω' ^ l a ∂ν) = S i k := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [hS]
  have hRHS :
      Tendsto (fun y : ℝ ↦
        ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
          (n.choose i : ℝ) * probBivarRBell Y μ r i (x / y - (k : ℝ)) y *
            ((descPochhammer ℝ k).eval (x / y) * y ^ k * (k ! : ℝ)⁻¹) * S i k)
        (𝓝[≠] 0)
        (𝓝 (∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
          (n.choose i : ℝ) * probRBell Y μ r i x * x ^ k * (k ! : ℝ)⁻¹ * S i k)) := by
    refine tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun k _ ↦ ?_
    have h1 := (tendsto_probBivarRBell_div_sub_zero hY r i k x).const_mul (n.choose i : ℝ)
    have h2 := (tendsto_descPochhammer_div_mul_pow k x).mul_const (k ! : ℝ)⁻¹
    simpa [mul_assoc] using (h1.mul h2).mul_const (S i k)
  rw [hfun] at hLHS
  exact tendsto_nhds_unique hLHS hRHS

/-- Second univariate probabilistic $r$-Bell addition recurrence, obtained from
`probBivarRBell_add_bell` as `y → 0`:
$\phi_{m+n, r}^Y(x) = \sum_{i=0}^n \sum_{k=0}^m \binom{n}{i} x^k \phi_i^Y(x) \frac{1}{k!}
\sum_{j=k}^m \binom{m}{j} \sum_{l_1+\cdots+l_k=j} \binom{j}{l_1,\dots,l_k}
E\big[(S_k + r)^{n-i} \prod_{a=1}^k Y_a^{l_a}\big] r^{m-j}$. -/
theorem probRBell_add_bell {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {Y : Ω → ℝ} {μ : Measure Ω} {Yseq : ℕ → Ω' → ℝ} {ν : Measure Ω'}
    [IsProbabilityMeasure μ]
    (hY : 0 ∈ interior (integrableExpSet Y μ))
    (hInd : iIndepFun Yseq ν) (hIdent : ∀ j : ℕ, IdentDistrib (Yseq j) Y ν μ)
    (r m n : ℕ) (x : ℝ) :
    probRBell Y μ r (m + n) x =
      ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
        (n.choose i : ℝ) * x ^ k * probBell Y μ i x * (k ! : ℝ)⁻¹ *
          ∑ j ∈ Finset.Icc k m,
            (m.choose j : ℝ) *
              ∑ l ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) j).filter
                  (fun l ↦ ∀ a : Fin k, 1 ≤ l a),
                (Nat.multinomial Finset.univ l : ℝ) *
                  (∫ ω', ((∑ a ∈ Finset.range k, Yseq a ω') + (r : ℝ)) ^ (n - i) *
                    ∏ a : Fin k, Yseq a.1 ω' ^ l a ∂ν) *
                  (r : ℝ) ^ (m - j) := by
  let S : ℕ → ℕ → ℝ := fun i k ↦ shiftedMixedSum Yseq ν r m k (n - i)
  change probRBell Y μ r (m + n) x =
    ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
      (n.choose i : ℝ) * x ^ k * probBell Y μ i x * (k ! : ℝ)⁻¹ * S i k
  have hLHS := tendsto_probBivarRBell_div_zero hY r (m + n) x
  have hfun : (fun y : ℝ ↦ probBivarRBell Y μ r (m + n) (x / y) y) =
      fun y : ℝ ↦
        ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
          (k ! : ℝ)⁻¹ * (n.choose i : ℝ) *
            ((descPochhammer ℝ k).eval (x / y) * y ^ k *
              probBivarBell Y μ i (x / y - (k : ℝ)) y) * S i k := by
    ext y
    rw [probBivarRBell_add_bell hY hInd hIdent r m n (x / y) y]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [S, shiftedMixedSum]
    ring
  have hRHS :
      Tendsto (fun y : ℝ ↦
        ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
          (k ! : ℝ)⁻¹ * (n.choose i : ℝ) *
            ((descPochhammer ℝ k).eval (x / y) * y ^ k *
              probBivarBell Y μ i (x / y - (k : ℝ)) y) * S i k)
        (𝓝[≠] 0)
        (𝓝 (∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
          (n.choose i : ℝ) * x ^ k * probBell Y μ i x * (k ! : ℝ)⁻¹ * S i k)) := by
    refine tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun k _ ↦ ?_
    have h1 := ((tendsto_descPochhammer_div_mul_pow k x).mul
      (tendsto_probBivarBell_div_sub_zero hY i k x)).const_mul ((k ! : ℝ)⁻¹ * (n.choose i : ℝ))
    have hlim := h1.mul_const (S i k)
    have hval : (k ! : ℝ)⁻¹ * (n.choose i : ℝ) * (x ^ k * probBell Y μ i x) * S i k =
        (n.choose i : ℝ) * x ^ k * probBell Y μ i x * (k ! : ℝ)⁻¹ * S i k := by ring
    rwa [hval] at hlim
  rw [hfun] at hLHS
  exact tendsto_nhds_unique hLHS hRHS

/-- Corrected `Y = 1` specialization of the second univariate $r$-Bell recurrence:
$\phi_{m+n, r}(x) = \sum_{i=0}^n \sum_{k=0}^m \binom{n}{i} x^k \phi_i(x)
\genfrac{\{}{\}}{0pt}{}{m+r}{k+r}_r (k + r)^{n-i}$. -/
theorem rBellPoly_add_eq_sum_touchardBellPoly (r m n : ℕ) (x : ℝ) :
    Combinatorics.rBellPoly r (m + n) x =
      ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
        (n.choose i : ℝ) * x ^ k * Combinatorics.touchardBellPoly i x *
          (Nat.rStirlingSecond r (m + r) (k + r) : ℝ) * ((k : ℝ) + (r : ℝ)) ^ (n - i) := by
  have heq : (fun y : ℝ ↦ bivarRBell r (m + n) (x / y) y) =
      fun y : ℝ ↦
        ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
          (n.choose i : ℝ) * ((descPochhammer ℝ k).eval (x / y) * y ^ k) *
            bivarBell i (x / y - (k : ℝ)) y *
            (Nat.rStirlingSecond r (m + r) (k + r) : ℝ) *
            ((r : ℝ) + (k : ℝ)) ^ (n - i) := by
    ext y
    rw [bivarRBell_add_bivarBell r m n (x / y) y]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hLHS := tendsto_bivarRBell_div_zero r (m + n) x
  rw [heq] at hLHS
  have hμ := (inferInstance : IsProbabilityMeasure (Measure.dirac ()))
  have hbell : ∀ i k : ℕ,
      Tendsto (fun y : ℝ ↦ bivarBell i (x / y - (k : ℝ)) y) (𝓝[≠] 0)
        (𝓝 (Combinatorics.touchardBellPoly i x)) := by
    intro i k
    have ht := tendsto_probBivarBell_div_sub_zero
      (zero_mem_interior_integrableExpSet_const 1 (Measure.dirac ())) i k x
    simpa [probBivarBell_const_one, probBell_const_one] using ht
  have hRHS :
      Tendsto (fun y : ℝ ↦
        ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
          (n.choose i : ℝ) * ((descPochhammer ℝ k).eval (x / y) * y ^ k) *
            bivarBell i (x / y - (k : ℝ)) y *
            (Nat.rStirlingSecond r (m + r) (k + r) : ℝ) *
            ((r : ℝ) + (k : ℝ)) ^ (n - i))
        (𝓝[≠] 0)
        (𝓝 (∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
          (n.choose i : ℝ) * x ^ k * Combinatorics.touchardBellPoly i x *
            (Nat.rStirlingSecond r (m + r) (k + r) : ℝ) * ((k : ℝ) + (r : ℝ)) ^ (n - i))) := by
    refine tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun k _ ↦ ?_
    have h1 := ((tendsto_descPochhammer_div_mul_pow k x).const_mul (n.choose i : ℝ)).mul
      (hbell i k)
    have h2 := (h1.mul_const (Nat.rStirlingSecond r (m + r) (k + r) : ℝ)).mul_const
      (((k : ℝ) + (r : ℝ)) ^ (n - i))
    convert h2 using 1
    ext y
    simp only [add_comm (r : ℝ) (k : ℝ)]
  exact tendsto_nhds_unique hLHS hRHS

end UnivariateLimits

end Papers.arxiv_2403_16670
