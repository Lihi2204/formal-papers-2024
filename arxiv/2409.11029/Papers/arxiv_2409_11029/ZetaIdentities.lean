module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asghar Qadir, Aamina Jamshaid, "New
   identities for the family of Zeta function by using distributional representations",
   arXiv:2409.11029, https://arxiv.org/abs/2409.11029. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.GeneratingKernel
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Papers.arxiv_2409_11029.FourierDistributions

import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.NumberTheory.LSeries.HurwitzZetaOdd

/-!
# Negative-Integer Zeta Series Identities (Theorems I–VI)

This module formalizes Section 4 (Theorems I–VI, Eqs. (35)–(48)) of Asghar Qadir and Aamina
Jamshaid, *New identities for the family of Zeta function by using distributional representations*
(`arXiv:2409.11029`), together with rigorous Bernoulli generating-function proofs and compiling
counterexamples documenting the constant-term and regularization discrepancies in Theorems I–IV
and VI.

## Main declarations

- `Papers.arxiv_2409_11029.hasSum_bernoulli_one_pow_div_factorial`,
  `Papers.arxiv_2409_11029.hasSum_bernoulli_two_pow_div_factorial`,
  `Papers.arxiv_2409_11029.hasSum_aeval_bernoulli_neg_one_pow_div_factorial`: Bernoulli
  exponential generating series evaluations at $z = 1$, $z = 2$, and $z = -1$ via
  `Bernoulli.hasSum_aeval_bernoulli_mul_pow_div_factorial`.
- `Papers.arxiv_2409_11029.hurwitzZeta_zero_eq`,
  `Papers.arxiv_2409_11029.hurwitzZeta_neg_nat_eq_bernoulli`: values of the Hurwitz zeta
  function at all non-positive integers $-m$ ($m \in \mathbb{N}$, including $m = 0$).
- `Papers.arxiv_2409_11029.theorem_I_repaired`,
  `Papers.arxiv_2409_11029.theorem_I_tsum_repaired`,
  `Papers.arxiv_2409_11029.theorem_I_source_discrepancy`: Theorem I (Eq. (35)) and its $-1$
  constant-term repair $\sum_{m=0}^\infty \frac{(-1)^m}{m!}\zeta(-m) = \frac{1}{e-1} - 1$.
- `Papers.arxiv_2409_11029.theorem_II_repaired`,
  `Papers.arxiv_2409_11029.theorem_II_source_discrepancy`: Theorem II (Eq. (38)) for the
  extended Riemann zeta function $\zeta_b(-m) = 0$ ($b > 0$).
- `Papers.arxiv_2409_11029.theorem_III_repaired`,
  `Papers.arxiv_2409_11029.theorem_III_tsum_repaired`,
  `Papers.arxiv_2409_11029.theorem_III_source_discrepancy`: Theorem III (Eq. (42)) and its $-1$
  constant-term repair $\sum_{m=0}^\infty \frac{(-1)^m}{m!}\zeta(-m, q) = \frac{e^{1-q}}{e-1} - 1$
  for $q \in (0, 1]$.
- `Papers.arxiv_2409_11029.theorem_IV_repaired`,
  `Papers.arxiv_2409_11029.theorem_IV_source_discrepancy`: Theorem IV (Eq. (46)) for the
  extended Hurwitz zeta function $\zeta_b(-m, a) = 0$ ($b > 0$).
- `Papers.arxiv_2409_11029.theorem_V`, `Papers.arxiv_2409_11029.theorem_V_tsum`: Theorem V
  (Eq. (47)) $\sum_{m=0}^\infty \frac{(-1)^m}{m!}\eta(-m) = \frac{1}{e+1}$, which holds verbatim.
- `Papers.arxiv_2409_11029.theorem_VI_paper_def_repaired`,
  `Papers.arxiv_2409_11029.theorem_VI_standard_lambda_repaired`,
  `Papers.arxiv_2409_11029.theorem_VI_paper_def_discrepancy`,
  `Papers.arxiv_2409_11029.theorem_VI_standard_lambda_discrepancy`: Theorem VI (Eq. (48)) for
  both the paper's $\Lambda(s) = 2\eta(s)$ and the standard Dirichlet
  $\lambda(s) = (1 - 2^{-s})\zeta(s)$.

## Source correspondence

- `main.tex` (`arXiv:2409.11029`, lines 316–335, Eq. (35)):
  `theorem_I_repaired`, `theorem_I_tsum_repaired`, `theorem_I_source_discrepancy`.
- `main.tex` (`arXiv:2409.11029`, lines 338–364, Eq. (38)):
  `theorem_II_repaired`, `theorem_II_source_discrepancy`.
- `main.tex` (`arXiv:2409.11029`, lines 366–390, Eq. (42)):
  `theorem_III_repaired`, `theorem_III_tsum_repaired`, `theorem_III_source_discrepancy`.
- `main.tex` (`arXiv:2409.11029`, lines 393–397, Eq. (46)):
  `theorem_IV_repaired`, `theorem_IV_source_discrepancy`.
- `main.tex` (`arXiv:2409.11029`, lines 399–413, Eq. (47)):
  `theorem_V`, `theorem_V_tsum`.
- `main.tex` (`arXiv:2409.11029`, lines 414–419, Eq. (48)):
  `theorem_VI_paper_def_repaired`, `theorem_VI_standard_lambda_repaired`,
  `theorem_VI_paper_def_discrepancy`, `theorem_VI_standard_lambda_discrepancy`.

## Formalization Notes

- **Theorem I (Eq. (35))**: States $\sum_{m=0}^\infty \frac{(-1)^m}{m!}\zeta(-m) = \frac{1}{e-1}$.
  Because $\zeta(0) = -1/2$ whereas $-B_1/1 = +1/2$ (and $(1 - e^{-t})^{-1} = \sum_{n=0}^\infty
  e^{-nt}$ includes an $n = 0$ term), the true sum is $\frac{1}{e-1} - 1 = \frac{2-e}{e-1}$.
- **Theorem II (Eq. (38))**: States $\sum_{m=0}^\infty \frac{(-1)^m}{m!}\zeta_b(-m) =
  2\pi \frac{e^{-b}}{e-1}$. For $b > 0$, $\zeta_b(-m) = 0$ for every $m \in \mathbb{N}$ since
  $1/\Gamma(-m) = 0$ while the integral converges for all $s \in \mathbb{C}$, so the sum is $0$.
- **Theorem III (Eq. (42))**: States $\sum_{m=0}^\infty \frac{(-1)^m}{m!}\zeta(-m, q) =
  \frac{e^{1-q}}{e-1}$. Since $\zeta(-m, q) = -B_{m+1}(q)/(m+1)$ for all $m \ge 0$ and
  $\sum_{k=0}^\infty B_k(q)(-1)^k/k! = \frac{e^{1-q}}{e-1}$ starts at $k = 0$ with $B_0(q) = 1$,
  the true sum is $\frac{e^{1-q}}{e-1} - 1$.
- **Theorem IV (Eq. (46))**: States $\sum_{m=0}^\infty \frac{(-1)^m}{m!}\zeta_b(-m, q) =
  \frac{e^{1-(q+b)}}{e-1}$. For $b > 0$, $\zeta_b(-m, q) = 0$ for every $m \in \mathbb{N}$, so
  the sum is $0$.
- **Theorem VI (Eq. (48))**: States $\sum_{m=0}^\infty \frac{(-1)^m}{m!}\Lambda(-m) =
  \frac{e}{e^2-1}$. Under Eq. (14)'s definition $\Lambda(s) = 2(1 - 2^{1-s})\zeta(s) = 2\eta(s)$,
  the true sum is $\frac{2}{e+1} = \frac{2(e-1)}{e^2-1}$; under the standard Dirichlet lambda
  function $\lambda(s) = (1 - 2^{-s})\zeta(s)$, the true sum is $\frac{e}{e^2-1} - \frac{1}{2}$.
-/

@[expose] public section

namespace Papers.arxiv_2409_11029

open Complex Filter MeasureTheory Set Topology
open scoped Nat Real

/-! ### Bernoulli Exponential Generating Series Evaluations -/

private lemma one_lt_two_mul_pi : (1 : ℝ) < 2 * Real.pi := by
  linarith [Real.two_le_pi]

private lemma two_lt_two_mul_pi : (2 : ℝ) < 2 * Real.pi := by
  linarith [Real.two_le_pi]

/-- Exponential generating series of the Bernoulli polynomials at $z = -1$:
$\sum_{k=0}^\infty B_k(q) \frac{(-1)^k}{k!} = \frac{e^{1-q}}{e - 1}$. -/
theorem hasSum_aeval_bernoulli_neg_one_pow_div_factorial (q : ℂ) :
    HasSum
      (fun k : ℕ ↦
        Polynomial.aeval q (Polynomial.bernoulli k) * (-1 : ℂ) ^ k / (k.factorial : ℂ))
      (Complex.exp (1 - q) / (Complex.exp 1 - 1)) := by
  have hz : ‖(-1 : ℂ)‖ < 2 * Real.pi := by
    simpa using one_lt_two_mul_pi
  have h := Bernoulli.hasSum_aeval_bernoulli_mul_pow_div_factorial q hz
  have hker : Bernoulli.bernoulliGenKernel q (-1) =
      Complex.exp (1 - q) / (Complex.exp 1 - 1) := by
    rw [Bernoulli.bernoulliGenKernel_of_ne_zero q (by norm_num)]
    have hexp_ne : Complex.exp (1 : ℂ) ≠ 0 := Complex.exp_ne_zero _
    have hne' : 1 - Complex.exp (1 : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      rw [sub_re, one_re, zero_re, ← Complex.ofReal_one, Complex.exp_ofReal_re] at hre
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hne'' : -1 + Complex.exp (1 : ℂ) ≠ 0 := by
      intro h0
      apply hne'
      linear_combination -h0
    have hexp_q : Complex.exp (-q) * Complex.exp q = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    rw [Complex.exp_neg (1 : ℂ), Complex.exp_sub, inv_eq_one_div]
    field_simp [hexp_ne, hne', hne'']
    rw [hexp_q]
    have hmul : (-1 + Complex.exp (1 : ℂ)) * (-1 + Complex.exp (1 : ℂ))⁻¹ = 1 :=
      mul_inv_cancel₀ hne''
    linear_combination hmul
  rwa [hker] at h

/-- Exponential generating series of the Bernoulli numbers at $z = 1$:
$\sum_{k=0}^\infty B_k \frac{1}{k!} = \frac{1}{e - 1}$. -/
theorem hasSum_bernoulli_one_pow_div_factorial :
    HasSum (fun k : ℕ ↦ (bernoulli k : ℂ) / (k.factorial : ℂ))
      (1 / (Complex.exp 1 - 1)) := by
  have hz : ‖(1 : ℂ)‖ < 2 * Real.pi := by
    simpa using one_lt_two_mul_pi
  have h := Bernoulli.hasSum_aeval_bernoulli_mul_pow_div_factorial 0 hz
  have hker : Bernoulli.bernoulliGenKernel 0 1 = 1 / (Complex.exp 1 - 1) := by
    rw [Bernoulli.bernoulliGenKernel_of_ne_zero 0 one_ne_zero]
    simp
  rw [hker] at h
  refine h.congr_fun fun k ↦ ?_
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.eval_zero_map,
    Polynomial.bernoulli_eval_zero]
  simp

/-- Exponential generating series of the Bernoulli numbers at $z = 2$:
$\sum_{k=0}^\infty B_k \frac{2^k}{k!} = \frac{2}{e^2 - 1}$. -/
theorem hasSum_bernoulli_two_pow_div_factorial :
    HasSum (fun k : ℕ ↦ (bernoulli k : ℂ) * (2 : ℂ) ^ k / (k.factorial : ℂ))
      (2 / (Complex.exp 2 - 1)) := by
  have hz : ‖(2 : ℂ)‖ < 2 * Real.pi := by
    simpa using two_lt_two_mul_pi
  have h := Bernoulli.hasSum_aeval_bernoulli_mul_pow_div_factorial 0 hz
  have hker : Bernoulli.bernoulliGenKernel 0 2 = 2 / (Complex.exp 2 - 1) := by
    rw [Bernoulli.bernoulliGenKernel_of_ne_zero 0 two_ne_zero]
    simp
  rw [hker] at h
  refine h.congr_fun fun k ↦ ?_
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.eval_zero_map,
    Polynomial.bernoulli_eval_zero]
  simp

/-! ### Hurwitz Zeta Values at Non-Positive Integers -/

private lemma sin_partial_sum_bound {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ) :
    |∑ n ∈ Finset.range N, Real.sin (2 * Real.pi * q * (n : ℝ))| ≤
      1 / |Real.sin (Real.pi * q)| := by
  have ha : ∀ k : ℤ, 2 * Real.pi * q ≠ (k : ℝ) * (2 * Real.pi) := by
    intro k hk
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hqk : q = (k : ℝ) := by
      apply mul_left_cancel₀ hpi
      linarith
    have hk0 : (0 : ℝ) < (k : ℝ) := hqk ▸ hq0
    have hk1 : (k : ℝ) < 1 := hqk ▸ hq1
    have hk_int : (0 : ℤ) < k ∧ k < 1 := ⟨by exact_mod_cast hk0, by exact_mod_cast hk1⟩
    omega
  have hsum := Real.sum_sin N ha 0
  have hrew : (∑ i ∈ Finset.range N, Real.sin (2 * Real.pi * q * (i : ℝ) + 0)) =
      ∑ n ∈ Finset.range N, Real.sin (2 * Real.pi * q * (n : ℝ)) := by
    simp
  rw [hrew] at hsum
  rw [hsum]
  have hhalf : 2 * Real.pi * q / 2 = Real.pi * q := by ring
  rw [hhalf, abs_div]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
  calc |Real.sin ((N : ℝ) * (2 * Real.pi * q) / 2) *
          Real.sin (((N : ℝ) - 1) * (2 * Real.pi * q) / 2 + 0)|
      = |Real.sin ((N : ℝ) * (2 * Real.pi * q) / 2)| *
          |Real.sin (((N : ℝ) - 1) * (2 * Real.pi * q) / 2 + 0)| := abs_mul _ _
    _ ≤ 1 * 1 := mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
        (abs_nonneg _) zero_le_one
    _ = 1 := mul_one 1

private lemma sin_dirichlet_partial_sum_tail_bound {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {m n : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    |(∑ k ∈ Finset.range m, Real.sin (2 * Real.pi * q * (k : ℝ)) / (k : ℝ)) -
        (∑ k ∈ Finset.range n, Real.sin (2 * Real.pi * q * (k : ℝ)) / (k : ℝ))| ≤
      2 * (1 / |Real.sin (Real.pi * q)|) / (m : ℝ) := by
  let a : ℕ → ℝ := fun k ↦ Real.sin (2 * Real.pi * q * (k : ℝ))
  let S : ℕ → ℝ := fun N ↦ ∑ k ∈ Finset.range N, a k
  let C : ℝ := 1 / |Real.sin (Real.pi * q)|
  have hS_bound : ∀ N : ℕ, |S N| ≤ C := sin_partial_sum_bound hq0 hq1
  have hC_nonneg : 0 ≤ C := by positivity
  have hsbp : ∀ N : ℕ, m ≤ N →
      (∑ k ∈ Finset.Ico m N, a k / (k : ℝ)) =
        S N / (N : ℝ) - S m / (m : ℝ) +
          ∑ k ∈ Finset.Ico m N, S (k + 1) / ((k : ℝ) * ((k : ℝ) + 1)) := by
    intro N hMN
    induction N, hMN using Nat.le_induction with
    | base => simp
    | succ k hMk ih =>
      rw [Finset.sum_Ico_succ_top hMk, ih, Finset.sum_Ico_succ_top hMk]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans hm1 hMk
      have hk_ne : (k : ℝ) ≠ 0 := by linarith
      have hk1_ne : (k : ℝ) + 1 ≠ 0 := by linarith
      have hSk : S (k + 1) = S k + a k := Finset.sum_range_succ a k
      dsimp only [S] at hSk ⊢
      rw [Nat.cast_add, Nat.cast_one, hSk]
      field_simp [hk_ne, hk1_ne]
      ring
  have htail_sum :
      (∑ k ∈ Finset.Ico m n, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))) =
        1 / (m : ℝ) - 1 / (n : ℝ) := by
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ k hmk ih =>
      rw [Finset.sum_Ico_succ_top hmk, ih]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast le_trans hm1 hmk
      have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
      have hk1_ne : (k : ℝ) + 1 ≠ 0 := by linarith
      rw [Nat.cast_add, Nat.cast_one]
      field_simp [hk_ne, hk1_ne]
      ring
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast le_trans hm1 hmn
  have hsum_bound :
      |∑ k ∈ Finset.Ico m n, S (k + 1) / ((k : ℝ) * ((k : ℝ) + 1))| ≤
        C * (1 / (m : ℝ) - 1 / (n : ℝ)) := by
    calc |∑ k ∈ Finset.Ico m n, S (k + 1) / ((k : ℝ) * ((k : ℝ) + 1))|
        ≤ ∑ k ∈ Finset.Ico m n, |S (k + 1) / ((k : ℝ) * ((k : ℝ) + 1))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ico m n, C * ((1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk1 : 1 ≤ k := le_trans hm1 (Finset.mem_Ico.mp hk).1
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
          have hden_pos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) + 1) := by positivity
          rw [abs_div, abs_of_pos hden_pos]
          calc |S (k + 1)| / ((k : ℝ) * ((k : ℝ) + 1))
              ≤ C / ((k : ℝ) * ((k : ℝ) + 1)) :=
                div_le_div_of_nonneg_right (hS_bound (k + 1)) hden_pos.le
            _ = C * ((1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))) := by ring
      _ = C * (1 / (m : ℝ) - 1 / (n : ℝ)) := by rw [← Finset.mul_sum, htail_sum]
  have h1 : |S n / (n : ℝ)| ≤ C / (n : ℝ) := by
    rw [abs_div, abs_of_pos hn_pos]
    exact div_le_div_of_nonneg_right (hS_bound n) hn_pos.le
  have h2 : |S m / (m : ℝ)| ≤ C / (m : ℝ) := by
    rw [abs_div, abs_of_pos hm_pos]
    exact div_le_div_of_nonneg_right (hS_bound m) hm_pos.le
  have hdiff :
      (∑ k ∈ Finset.range m, a k / (k : ℝ)) - (∑ k ∈ Finset.range n, a k / (k : ℝ)) =
        -(∑ k ∈ Finset.Ico m n, a k / (k : ℝ)) := by
    rw [← Finset.sum_range_add_sum_Ico _ hmn]
    ring
  change |(∑ k ∈ Finset.range m, a k / (k : ℝ)) - (∑ k ∈ Finset.range n, a k / (k : ℝ))| ≤
    2 * C / (m : ℝ)
  rw [hdiff, abs_neg, hsbp n hmn]
  calc |S n / (n : ℝ) - S m / (m : ℝ) +
          ∑ k ∈ Finset.Ico m n, S (k + 1) / ((k : ℝ) * ((k : ℝ) + 1))|
      ≤ |S n / (n : ℝ) - S m / (m : ℝ)| +
          |∑ k ∈ Finset.Ico m n, S (k + 1) / ((k : ℝ) * ((k : ℝ) + 1))| := abs_add_le _ _
    _ ≤ |S n / (n : ℝ)| + |S m / (m : ℝ)| + C * (1 / (m : ℝ) - 1 / (n : ℝ)) := by
        linarith [abs_sub (S n / (n : ℝ)) (S m / (m : ℝ))]
    _ ≤ C / (n : ℝ) + C / (m : ℝ) + C * (1 / (m : ℝ) - 1 / (n : ℝ)) := by linarith
    _ = 2 * C / (m : ℝ) := by ring

private lemma tendsto_sin_dirichlet_partial_sums {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ L : ℝ,
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, Real.sin (2 * Real.pi * q * (n : ℝ)) / (n : ℝ))
        atTop (𝓝 L) := by
  let C : ℝ := 1 / |Real.sin (Real.pi * q)|
  have hC_nonneg : 0 ≤ C := by positivity
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨K, hK⟩ := exists_nat_gt (4 * C / ε + 1)
  refine ⟨max K 1, fun m hm n hn ↦ ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right K 1) hm
  have hn1 : 1 ≤ n := le_trans (le_max_right K 1) hn
  rw [Real.dist_eq]
  rcases le_total m n with hmn | hnm
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hK_le : (K : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans (le_max_left K 1) hm
    have h4C : 4 * C < (m : ℝ) * ε := (div_lt_iff₀ hε).mp (by linarith)
    calc |(∑ k ∈ Finset.range m, Real.sin (2 * Real.pi * q * (k : ℝ)) / (k : ℝ)) -
            (∑ k ∈ Finset.range n, Real.sin (2 * Real.pi * q * (k : ℝ)) / (k : ℝ))|
        ≤ 2 * C / (m : ℝ) := sin_dirichlet_partial_sum_tail_bound hq0 hq1 hm1 hmn
      _ < ε := by
          rw [div_lt_iff₀ hm_pos]
          linarith
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hK_le : (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left K 1) hn
    have h4C : 4 * C < (n : ℝ) * ε := (div_lt_iff₀ hε).mp (by linarith)
    rw [abs_sub_comm]
    calc |(∑ k ∈ Finset.range n, Real.sin (2 * Real.pi * q * (k : ℝ)) / (k : ℝ)) -
            (∑ k ∈ Finset.range m, Real.sin (2 * Real.pi * q * (k : ℝ)) / (k : ℝ))|
        ≤ 2 * C / (n : ℝ) := sin_dirichlet_partial_sum_tail_bound hq0 hq1 hn1 hnm
      _ < ε := by
          rw [div_lt_iff₀ hn_pos]
          linarith

private lemma dirichlet_sbp_identity (f : ℕ → ℝ) (hf0 : f 0 = 0) (α : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Finset.range N, f n / (n : ℝ) ^ α) =
      (∑ k ∈ Finset.range N, f k) * (N : ℝ) ^ (-α) +
        ∑ n ∈ Finset.Ico 1 N,
          (∑ k ∈ Finset.range (n + 1), f k) * ((n : ℝ) ^ (-α) - ((n + 1 : ℕ) : ℝ) ^ (-α)) := by
  have hico :
      (∑ n ∈ Finset.Ico 1 N, f n * (n : ℝ) ^ (-α)) =
        (∑ k ∈ Finset.range N, f k) * (N : ℝ) ^ (-α) +
          ∑ n ∈ Finset.Ico 1 N,
            (∑ k ∈ Finset.range (n + 1), f k) * ((n : ℝ) ^ (-α) - ((n + 1 : ℕ) : ℝ) ^ (-α)) := by
    induction N, hN using Nat.le_induction with
    | base => simp [hf0]
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk, ih, Finset.sum_Ico_succ_top hk, Finset.sum_range_succ f k]
      ring
  rw [← Finset.sum_range_add_sum_Ico _ hN, Finset.sum_range_one]
  simp only [hf0, zero_div, zero_add]
  have hcongr :
      (∑ n ∈ Finset.Ico 1 N, f n / (n : ℝ) ^ α) =
        ∑ n ∈ Finset.Ico 1 N, f n * (n : ℝ) ^ (-α) := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).1
    rw [div_eq_mul_inv, Real.rpow_neg hn_pos.le]
  rw [hcongr, hico]

private lemma tendsto_dirichlet_series_at_zero {f : ℕ → ℝ} {L : ℝ} (hf0 : f 0 = 0)
    (hf_summ : ∀ α : ℝ, 0 < α → Summable (fun n : ℕ ↦ f n / (n : ℝ) ^ α))
    (hL : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, f n) atTop (𝓝 L)) :
    Tendsto (fun α : ℝ ↦ ∑' n : ℕ, f n / (n : ℝ) ^ α) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  let A : ℕ → ℝ := fun N ↦ ∑ n ∈ Finset.range N, f n
  have hA_bound : ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, |A n| ≤ M := by
    obtain ⟨N_b, hN_b⟩ := Metric.tendsto_atTop.mp hL 1 zero_lt_one
    let B : ℝ := (Finset.range (N_b + 1)).sup' (Finset.nonempty_range_add_one) (fun n ↦ |A n|)
    refine ⟨max (max B (|L| + 1)) 1, by positivity, fun n ↦ ?_⟩
    by_cases hn : n ≤ N_b
    · have hmem : n ∈ Finset.range (N_b + 1) := Finset.mem_range.mpr (by omega)
      exact le_trans (Finset.le_sup' (fun k ↦ |A k|) hmem)
        (le_trans (le_max_left _ _) (le_max_left _ _))
    · push Not at hn
      have hd := hN_b n hn.le
      rw [Real.dist_eq] at hd
      have hle : |A n| ≤ |L| + 1 := by linarith [abs_sub_abs_le_abs_sub (A n) L]
      exact le_trans hle (le_trans (le_max_right _ _) (le_max_left _ _))
  rcases hA_bound with ⟨M, hM_pos, hM⟩
  have htel_hasSum : ∀ {α : ℝ}, 0 < α → ∀ k : ℕ,
      HasSum (fun j : ℕ ↦ ((j + k + 1 : ℕ) : ℝ) ^ (-α) - ((j + k + 2 : ℕ) : ℝ) ^ (-α))
        (((k + 1 : ℕ) : ℝ) ^ (-α)) := by
    intro α hα k
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hsum_tel : ∀ N : ℕ,
          (∑ j ∈ Finset.range N,
            (((j + k + 1 : ℕ) : ℝ) ^ (-α) - ((j + k + 2 : ℕ) : ℝ) ^ (-α))) =
            ((k + 1 : ℕ) : ℝ) ^ (-α) - ((N + k + 1 : ℕ) : ℝ) ^ (-α) := by
        intro N
        induction N with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, ihm]
          have h1 : (((m + 1 + k + 1 : ℕ) : ℝ)) = ((m + k + 1 : ℕ) : ℝ) + 1 := by
            rw [show m + 1 + k + 1 = (m + k + 1) + 1 by omega, Nat.cast_add_one]
          have h2 : (((m + k + 2 : ℕ) : ℝ)) = ((m + k + 1 : ℕ) : ℝ) + 1 := by
            rw [show m + k + 2 = (m + k + 1) + 1 by omega, Nat.cast_add_one]
          rw [h1, h2]
          ring
      simp_rw [hsum_tel]
      have htend0 :
          Tendsto (fun N : ℕ ↦ ((N + k + 1 : ℕ) : ℝ) ^ (-α)) atTop (𝓝 0) := by
        have hnat : Tendsto (fun N : ℕ ↦ ((N + k + 1 : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (k + 1))
        exact (tendsto_rpow_neg_atTop hα).comp hnat
      simpa using tendsto_const_nhds.sub htend0
    · intro j
      rw [sub_nonneg]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast Nat.le_succ _)
        (neg_nonpos.mpr hα.le)
  have htel_shift_summ : ∀ {α : ℝ}, 0 < α →
      Summable (fun n : ℕ ↦ if n = 0 then 0 else ((n : ℝ) ^ (-α) - ((n + 1 : ℕ) : ℝ) ^ (-α))) := by
    intro α hα
    rw [← summable_nat_add_iff 1]
    refine (htel_hasSum hα 0).summable.congr fun j ↦ ?_
    simp [Nat.add_assoc]
  have htsum_sub : ∀ {α : ℝ}, 0 < α →
      (∑' n : ℕ, f n / (n : ℝ) ^ α) - L =
        ∑' n : ℕ,
          (if n = 0 then 0 else (A (n + 1) - L) * ((n : ℝ) ^ (-α) - ((n + 1 : ℕ) : ℝ) ^ (-α))) := by
    intro α hα
    let g : ℕ → ℝ := fun n ↦
      if n = 0 then 0 else A (n + 1) * ((n : ℝ) ^ (-α) - ((n + 1 : ℕ) : ℝ) ^ (-α))
    have hg_summ : Summable g := by
      refine Summable.of_norm_bounded (g := fun n : ℕ ↦
        M * (if n = 0 then 0 else ((n : ℝ) ^ (-α) - ((n + 1 : ℕ) : ℝ) ^ (-α))))
        ((htel_shift_summ hα).mul_left M) fun n ↦ ?_
      dsimp only [g]
      split_ifs with hn
      · simp
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have hdiff_nonneg : 0 ≤ (n : ℝ) ^ (-α) - ((n + 1 : ℕ) : ℝ) ^ (-α) := by
          rw [sub_nonneg]
          exact Real.rpow_le_rpow_of_nonpos hn_pos (by exact_mod_cast Nat.le_succ n)
            (neg_nonpos.mpr hα.le)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hdiff_nonneg]
        exact mul_le_mul_of_nonneg_right (hM (n + 1)) hdiff_nonneg
    have hL_summ :
        Summable (fun n : ℕ ↦
          if n = 0 then 0 else L * ((n : ℝ) ^ (-α) - ((n + 1 : ℕ) : ℝ) ^ (-α))) := by
      refine ((htel_shift_summ hα).mul_left L).congr fun n ↦ ?_
      split_ifs <;> simp
    have hL_tsum :
        (∑' n : ℕ, if n = 0 then 0 else L * ((n : ℝ) ^ (-α) - ((n + 1 : ℕ) : ℝ) ^ (-α))) = L := by
      rw [Summable.tsum_eq_zero_add hL_summ]
      simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, zero_add]
      have hrew : (fun j : ℕ ↦
          L * (((j + 1 : ℕ) : ℝ) ^ (-α) - ((j + 1 + 1 : ℕ) : ℝ) ^ (-α))) =
          fun j : ℕ ↦ L * (((j + 0 + 1 : ℕ) : ℝ) ^ (-α) - ((j + 0 + 2 : ℕ) : ℝ) ^ (-α)) := by
        ext j
        ring_nf
      rw [hrew, ((htel_hasSum hα 0).mul_left L).tsum_eq]
      simp
    have hf_eq_g : (∑' n : ℕ, f n / (n : ℝ) ^ α) = ∑' n : ℕ, g n := by
      have h1 := ((hf_summ α hα).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
      have h2 : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), f n / (n : ℝ) ^ α)
          atTop (𝓝 (∑' n : ℕ, g n)) := by
        have hpart : ∀ N : ℕ,
            (∑ n ∈ Finset.range (N + 1), f n / (n : ℝ) ^ α) =
              A (N + 1) * ((N + 1 : ℕ) : ℝ) ^ (-α) + ∑ n ∈ Finset.range (N + 1), g n := by
          intro N
          rw [dirichlet_sbp_identity f hf0 α (N + 1) (by omega),
            ← Finset.sum_range_add_sum_Ico g (by omega : 1 ≤ N + 1), Finset.sum_range_one]
          simp only [g, ↓reduceIte, zero_add]
          congr 1
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hn0 : n ≠ 0 := by linarith [(Finset.mem_Ico.mp hn).1]
          simp [A, hn0]
        simp_rw [hpart]
        have hrem0 : Tendsto (fun N : ℕ ↦ A (N + 1) * ((N + 1 : ℕ) : ℝ) ^ (-α)) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          refine squeeze_zero (g := fun N : ℕ ↦ M * ((N + 1 : ℕ) : ℝ) ^ (-α))
            (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) ?_
          · have hN1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
            have hrp : 0 ≤ ((N + 1 : ℕ) : ℝ) ^ (-α) := Real.rpow_nonneg hN1.le _
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hrp]
            exact mul_le_mul_of_nonneg_right (hM (N + 1)) hrp
          · simpa using (((tendsto_rpow_neg_atTop hα).comp
              (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).const_mul M)
        simpa using hrem0.add ((hg_summ.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1))
      exact tendsto_nhds_unique h1 h2
    conv_lhs => rw [hf_eq_g, ← hL_tsum]
    rw [← hg_summ.tsum_sub hL_summ]
    congr 1 with n
    dsimp only [g]
    split_ifs <;> ring
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hL (ε / 4) (by positivity)
  let N₁ : ℕ := max N₀ 2
  let head : ℝ → ℝ := fun α ↦
    ∑ n ∈ Finset.range N₁,
      (if n = 0 then 0 else (A (n + 1) - L) * ((n : ℝ) ^ (-α) - ((n + 1 : ℕ) : ℝ) ^ (-α)))
  have hhead_cont : ContinuousAt head 0 := by
    have hcont : Continuous head := by
      dsimp only [head]
      induction Finset.range N₁ using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert k s hks ih =>
        simp_rw [Finset.sum_insert hks]
        refine Continuous.add ?_ ih
        split_ifs with hk
        · exact continuous_const
        · have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
          have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          refine Continuous.mul continuous_const (Continuous.sub ?_ ?_)
          · exact continuous_const.rpow continuous_id.neg fun _ ↦ Or.inl hk_ne
          · exact continuous_const.rpow continuous_id.neg fun _ ↦ Or.inl hk1_ne
    exact hcont.continuousAt
  have hhead0 : head 0 = 0 := by
    dsimp only [head]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    split_ifs <;> simp
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hhead_cont (ε / 2) (by positivity)
  refine ⟨δ, hδ_pos, fun {α} hα_mem hα_dist ↦ ?_⟩
  have hα : 0 < α := mem_Ioi.mp hα_mem
  rw [Real.dist_eq, htsum_sub hα]
  let term : ℕ → ℝ := fun n ↦
    if n = 0 then 0 else (A (n + 1) - L) * ((n : ℝ) ^ (-α) - ((n + 1 : ℕ) : ℝ) ^ (-α))
  have hterm_summ : Summable term := by
    refine Summable.of_norm_bounded (g := fun n : ℕ ↦
      (M + |L|) * (if n = 0 then 0 else ((n : ℝ) ^ (-α) - ((n + 1 : ℕ) : ℝ) ^ (-α))))
      ((htel_shift_summ hα).mul_left (M + |L|)) fun n ↦ ?_
    dsimp only [term]
    split_ifs with hn
    · simp
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hdiff_nonneg : 0 ≤ (n : ℝ) ^ (-α) - ((n + 1 : ℕ) : ℝ) ^ (-α) := by
        rw [sub_nonneg]
        exact Real.rpow_le_rpow_of_nonpos hn_pos (by exact_mod_cast Nat.le_succ n)
          (neg_nonpos.mpr hα.le)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hdiff_nonneg]
      refine mul_le_mul_of_nonneg_right ?_ hdiff_nonneg
      linarith [abs_sub (A (n + 1)) L, hM (n + 1)]
  rw [← hterm_summ.sum_add_tsum_nat_add N₁]
  have hhead_lt : |head α| < ε / 2 := by
    have hd := hδ hα_dist
    rw [Real.dist_eq, hhead0, sub_zero] at hd
    exact hd
  have htail_le : |∑' k : ℕ, term (k + N₁)| ≤ ε / 4 := by
    have htail_hasSum := (htel_hasSum hα (N₁ - 1)).mul_left (ε / 4)
    have hN1_sub : N₁ - 1 + 1 = N₁ := Nat.sub_add_cancel (by omega)
    have hrew_tel :
        (fun j : ℕ ↦
          (ε / 4) * (((j + (N₁ - 1) + 1 : ℕ) : ℝ) ^ (-α) - ((j + (N₁ - 1) + 2 : ℕ) : ℝ) ^ (-α))) =
        fun k : ℕ ↦
          (ε / 4) * (((k + N₁ : ℕ) : ℝ) ^ (-α) - ((k + N₁ + 1 : ℕ) : ℝ) ^ (-α)) := by
      ext k
      have hk1 : k + (N₁ - 1) + 1 = k + N₁ := by omega
      have hk2 : k + (N₁ - 1) + 2 = k + N₁ + 1 := by omega
      rw [hk1, hk2]
    rw [hrew_tel, hN1_sub] at htail_hasSum
    have hterm_bound : ∀ k : ℕ,
        ‖term (k + N₁)‖ ≤
          (ε / 4) * (((k + N₁ : ℕ) : ℝ) ^ (-α) - ((k + N₁ + 1 : ℕ) : ℝ) ^ (-α)) := by
      intro k
      have hk_ne : k + N₁ ≠ 0 := by omega
      have hk_pos : (0 : ℝ) < ((k + N₁ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk_ne)
      have hdiff_nonneg : 0 ≤ ((k + N₁ : ℕ) : ℝ) ^ (-α) - ((k + N₁ + 1 : ℕ) : ℝ) ^ (-α) := by
        rw [sub_nonneg]
        exact Real.rpow_le_rpow_of_nonpos hk_pos (by exact_mod_cast Nat.le_succ _)
          (neg_nonpos.mpr hα.le)
      dsimp only [term]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk_ne), Real.norm_eq_abs, abs_mul,
        abs_of_nonneg hdiff_nonneg]
      refine mul_le_mul_of_nonneg_right ?_ hdiff_nonneg
      have hdist := hN₀ (k + N₁ + 1) (by omega)
      rw [Real.dist_eq] at hdist
      exact hdist.le
    have hnorm_summ : Summable (fun k : ℕ ↦ ‖term (k + N₁)‖) :=
      htail_hasSum.summable.of_nonneg_of_le (fun k ↦ norm_nonneg (term (k + N₁))) hterm_bound
    have hle_tsum :
        ‖∑' k : ℕ, term (k + N₁)‖ ≤
          ∑' k : ℕ, (ε / 4) * (((k + N₁ : ℕ) : ℝ) ^ (-α) - ((k + N₁ + 1 : ℕ) : ℝ) ^ (-α)) :=
      le_trans (norm_tsum_le_tsum_norm hnorm_summ)
        (hnorm_summ.tsum_le_tsum hterm_bound htail_hasSum.summable)
    rw [Real.norm_eq_abs] at hle_tsum
    rw [htail_hasSum.tsum_eq] at hle_tsum
    have hrpow_le : ((N₁ : ℕ) : ℝ) ^ (-α) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ N₁))
        (neg_nonpos.mpr hα.le)
    nlinarith
  calc |∑ n ∈ Finset.range N₁, term n + ∑' k : ℕ, term (k + N₁)|
      ≤ |head α| + |∑' k : ℕ, term (k + N₁)| := abs_add_le _ _
    _ < ε / 2 + ε / 4 := by linarith
    _ < ε := by linarith

private lemma arg_one_sub_exp_two_pi_I_mul {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Complex.arg (1 - Complex.exp (2 * Real.pi * Complex.I * (q : ℂ))) =
      Real.pi * q - Real.pi / 2 := by
  have hsin_pos : 0 < Real.sin (Real.pi * q) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hq0) (by nlinarith [Real.pi_pos])
  have hfact :
      (1 : ℂ) - Complex.exp (2 * Real.pi * Complex.I * (q : ℂ)) =
        ((2 * Real.sin (Real.pi * q) : ℝ) : ℂ) *
          Complex.exp (((Real.pi * q - Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    have heuler :
        Complex.exp (((Real.pi * q - Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
          -Complex.I * Complex.exp ((Real.pi * q : ℂ) * Complex.I) := by
      push_cast
      rw [sub_mul, Complex.exp_sub]
      have hpi2 : Complex.exp ((Real.pi : ℂ) / 2 * Complex.I) = Complex.I := by
        rw [Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
        simp
      rw [hpi2, div_eq_mul_inv, inv_I]
      ring
    rw [heuler, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sin, Complex.sin]
    have hinv : Complex.exp ((Real.pi : ℂ) * (q : ℂ) * Complex.I) *
        Complex.exp (-((Real.pi : ℂ) * (q : ℂ) * Complex.I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have h2pi : 2 * (Real.pi : ℂ) * Complex.I * (q : ℂ) =
        (Real.pi : ℂ) * (q : ℂ) * Complex.I + (Real.pi : ℂ) * (q : ℂ) * Complex.I := by ring
    rw [h2pi, Complex.exp_add]
    push_cast at hinv ⊢
    field_simp [I_ne_zero]
    rw [I_sq]
    calc (1 : ℂ) - Complex.exp ((Real.pi : ℂ) * (q : ℂ) * Complex.I) ^ 2
        = Complex.exp ((Real.pi : ℂ) * (q : ℂ) * Complex.I) *
            Complex.exp (-((Real.pi : ℂ) * (q : ℂ) * Complex.I)) -
          Complex.exp ((Real.pi : ℂ) * (q : ℂ) * Complex.I) ^ 2 := by rw [hinv]
      _ = -(-1 * Complex.exp ((Real.pi : ℂ) * (q : ℂ) * Complex.I) *
            (Complex.exp (-((Real.pi : ℂ) * (q : ℂ) * Complex.I)) -
              Complex.exp ((Real.pi : ℂ) * (q : ℂ) * Complex.I))) := by ring
  rw [hfact, Complex.arg_real_mul _ (by positivity), Complex.arg_exp_mul_I]
  exact (toIocMod_eq_self Real.two_pi_pos).mpr
    ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩

private lemma sinZeta_one_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HurwitzZeta.sinZeta (q : UnitAddCircle) 1 = (Real.pi : ℂ) * (1 / 2 - (q : ℂ)) := by
  obtain ⟨L, hL⟩ := tendsto_sin_dirichlet_partial_sums hq0 hq1
  have h1 :
      Tendsto (fun σ : ℝ ↦ (HurwitzZeta.sinZeta (q : UnitAddCircle) (σ : ℂ)).re)
        (𝓝[>] (1 : ℝ)) (𝓝 L) := by
    have hdir := tendsto_dirichlet_series_at_zero (by simp)
      (fun α hα ↦ by
        refine Summable.of_norm_bounded (g := fun n : ℕ ↦ 1 / (n : ℝ) ^ (1 + α))
          (Real.summable_one_div_nat_rpow.mpr (by linarith)) fun n ↦ ?_
        rcases eq_or_ne n 0 with rfl | hn
        · simp [Real.zero_rpow (by linarith : (1 + α : ℝ) ≠ 0)]
        · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
          rw [Real.norm_eq_abs, abs_div, abs_div, abs_of_pos hn_pos,
            abs_of_pos (Real.rpow_pos_of_pos hn_pos _), div_div, Real.rpow_add hn_pos,
            Real.rpow_one]
          exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)) hL
    have hcomp : Tendsto (fun σ : ℝ ↦ σ - 1) (𝓝[>] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hcont : Continuous (fun σ : ℝ ↦ σ - 1) := by fun_prop
        simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
        exact sub_pos.mpr hσ
    refine (hdir.comp hcomp).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
    have hsre : 1 < (σ : ℂ).re := by simpa using hσ
    have hsum := HurwitzZeta.hasSum_nat_sinZeta q hsre
    have hre := Complex.reCLM.hasSum hsum
    simp only [Function.comp_apply]
    change ∑' (n : ℕ), Real.sin (2 * Real.pi * q * (n : ℝ)) / (n : ℝ) / (n : ℝ) ^ (σ - 1) =
      Complex.reCLM (HurwitzZeta.sinZeta (q : UnitAddCircle) (σ : ℂ))
    rw [← hre.tsum_eq]
    congr 1 with n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hcast : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow hn_pos.le]
        simp
      rw [Complex.reCLM_apply, hcast, ← Complex.ofReal_div, Complex.ofReal_re,
        Real.rpow_sub hn_pos, Real.rpow_one, div_div, mul_div_cancel₀ _ hn_pos.ne']
  have h2 :
      Tendsto (fun r : ℝ ↦
        ∑' n : ℕ, (Real.sin (2 * Real.pi * q * (n : ℝ)) / (n : ℝ)) * r ^ n)
        (𝓝[<] (1 : ℝ)) (𝓝 (Real.pi * (1 / 2 - q))) := by
    have hlim_z :
        Tendsto (fun r : ℝ ↦ 1 - (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (q : ℂ)))
          (𝓝[<] (1 : ℝ)) (𝓝 (1 - Complex.exp (2 * Real.pi * Complex.I * (q : ℂ)))) := by
      have hcont : Continuous
          (fun r : ℝ ↦ 1 - (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (q : ℂ))) := by
        fun_prop
      simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    have hslit : 1 - Complex.exp (2 * Real.pi * Complex.I * (q : ℂ)) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      left
      have hexp_re :
          (1 - Complex.exp (2 * Real.pi * Complex.I * (q : ℂ))).re =
            1 - Real.cos (2 * Real.pi * q) := by
        rw [sub_re, one_re,
          show 2 * (Real.pi : ℂ) * Complex.I * (q : ℂ) =
            ((2 * Real.pi * q : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_ofReal_mul_I_re]
      rw [hexp_re, sub_pos]
      refine lt_of_le_of_ne (Real.cos_le_one _) fun hcos ↦ ?_
      rw [Real.cos_eq_one_iff] at hcos
      rcases hcos with ⟨k, hk⟩
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hqk : q = (k : ℝ) := by
        apply mul_left_cancel₀ hpi
        linarith
      have hk_int : (0 : ℤ) < k ∧ k < 1 :=
        ⟨by exact_mod_cast (hqk ▸ hq0), by exact_mod_cast (hqk ▸ hq1)⟩
      omega
    have harg_cont := (Complex.continuousAt_arg hslit).tendsto.comp hlim_z
    have harg_lim :
        -Complex.arg (1 - Complex.exp (2 * Real.pi * Complex.I * (q : ℂ))) =
          Real.pi * (1 / 2 - q) := by
      rw [arg_one_sub_exp_two_pi_I_mul hq0 hq1]
      ring
    rw [← harg_lim]
    refine harg_cont.neg.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hr_norm : ‖(r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (q : ℂ))‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
        show 2 * (Real.pi : ℂ) * Complex.I * (q : ℂ) =
          ((2 * Real.pi * q : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr.2
    have hpl := Complex.polylog_one_eq hr_norm
    have him_pl := congrArg Complex.im hpl
    rw [Complex.neg_im, Complex.log_im] at him_pl
    dsimp only [Function.comp_apply]
    rw [← him_pl, Complex.polylog_def]
    have him_sum := Complex.imCLM.hasSum (Complex.summable_polylog_term 1 hr_norm).hasSum
    change Complex.imCLM
        (∑' n : ℕ,
          ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (q : ℂ))) ^ (n + 1) /
            ((n + 1 : ℂ) ^ (1 : ℂ))) = _
    rw [← him_sum.tsum_eq]
    have hterm_im : ∀ n : ℕ,
        Complex.imCLM
            (((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (q : ℂ))) ^ (n + 1) /
              ((n + 1 : ℂ) ^ (1 : ℂ))) =
          (Real.sin (2 * Real.pi * q * ((n + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ)) * r ^ (n + 1) := by
      intro n
      have hcast_n : ((n + 1 : ℂ)) = (((n + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
      rw [Complex.imCLM_apply, cpow_one, mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul,
        show ((n + 1 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (q : ℂ)) =
          ((2 * Real.pi * q * ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        hcast_n, Complex.div_ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_im]
      ring
    simp_rw [hterm_im]
    have hsumm :
        Summable (fun n : ℕ ↦ (Real.sin (2 * Real.pi * q * (n : ℝ)) / (n : ℝ)) * r ^ n) := by
      refine Summable.of_norm_bounded (g := fun n : ℕ ↦ r ^ n)
        (summable_geometric_of_lt_one hr.1.le hr.2) fun n ↦ ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hn_pos,
          abs_of_nonneg (pow_nonneg hr.1.le _)]
        calc |Real.sin (2 * Real.pi * q * (n : ℝ))| / (n : ℝ) * r ^ n
            ≤ 1 / 1 * r ^ n :=
              mul_le_mul_of_nonneg_right
                (div_le_div₀ zero_le_one (Real.abs_sin_le_one _) zero_lt_one hn1)
                (pow_nonneg hr.1.le _)
          _ = r ^ n := by ring
    rw [hsumm.tsum_eq_zero_add]
    simp
  have hL_eq : L = Real.pi * (1 / 2 - q) :=
    tendsto_nhds_unique (Real.tendsto_tsum_powerSeries_nhdsWithin_lt hL) h2
  have hcont_re :
      Tendsto (fun σ : ℝ ↦ (HurwitzZeta.sinZeta (q : UnitAddCircle) (σ : ℂ)).re)
        (𝓝[>] (1 : ℝ)) (𝓝 ((HurwitzZeta.sinZeta (q : UnitAddCircle) 1).re)) := by
    have hdiff : ContinuousAt (HurwitzZeta.sinZeta (q : UnitAddCircle)) ((1 : ℝ) : ℂ) := by
      simpa using (HurwitzZeta.differentiableAt_sinZeta (q : UnitAddCircle) 1).continuousAt
    have hcomp : ContinuousAt (fun σ : ℝ ↦ (σ : ℂ)) (1 : ℝ) :=
      Complex.continuous_ofReal.continuousAt
    exact (Complex.continuous_re.continuousAt.comp (hdiff.comp hcomp)).tendsto.mono_left
      nhdsWithin_le_nhds
  have hre_eq : (HurwitzZeta.sinZeta (q : UnitAddCircle) 1).re = Real.pi * (1 / 2 - q) := by
    rw [← hL_eq]
    exact tendsto_nhds_unique hcont_re h1
  have him_zero : (HurwitzZeta.sinZeta (q : UnitAddCircle) 1).im = 0 := by
    have hcont_im :
        Tendsto (fun σ : ℝ ↦ (HurwitzZeta.sinZeta (q : UnitAddCircle) (σ : ℂ)).im)
          (𝓝[>] (1 : ℝ)) (𝓝 ((HurwitzZeta.sinZeta (q : UnitAddCircle) 1).im)) := by
      have hdiff : ContinuousAt (HurwitzZeta.sinZeta (q : UnitAddCircle)) ((1 : ℝ) : ℂ) := by
        simpa using (HurwitzZeta.differentiableAt_sinZeta (q : UnitAddCircle) 1).continuousAt
      have hcomp : ContinuousAt (fun σ : ℝ ↦ (σ : ℂ)) (1 : ℝ) :=
        Complex.continuous_ofReal.continuousAt
      exact (Complex.continuous_im.continuousAt.comp (hdiff.comp hcomp)).tendsto.mono_left
        nhdsWithin_le_nhds
    have h0_im :
        Tendsto (fun σ : ℝ ↦ (HurwitzZeta.sinZeta (q : UnitAddCircle) (σ : ℂ)).im)
          (𝓝[>] (1 : ℝ)) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
      have hsre : 1 < (σ : ℂ).re := by simpa using hσ
      have hsum := HurwitzZeta.hasSum_nat_sinZeta q hsre
      have him := Complex.imCLM.hasSum hsum
      change 0 = Complex.imCLM (HurwitzZeta.sinZeta (q : UnitAddCircle) (σ : ℂ))
      rw [← him.tsum_eq]
      have hzero : (fun n : ℕ ↦ Complex.imCLM
          (↑(Real.sin (2 * Real.pi * q * (n : ℝ))) / (n : ℂ) ^ (σ : ℂ))) = fun _ ↦ 0 := by
        ext n
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
          have hcast : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
            rw [Complex.ofReal_cpow hn_pos.le]
            simp
          rw [Complex.imCLM_apply, hcast, ← Complex.ofReal_div, Complex.ofReal_im]
      rw [hzero, tsum_zero]
    exact tendsto_nhds_unique hcont_im h0_im
  apply Complex.ext
  · simp [hre_eq]
  · simp [him_zero]

/-- Value of the Hurwitz zeta function at $s = 0$ for $q \in (0, 1]$:
$\zeta(0, q) = \frac{1}{2} - q$. -/
theorem hurwitzZeta_zero_eq {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1) :
    HurwitzZeta.hurwitzZeta (q : UnitAddCircle) 0 = 1 / 2 - (q : ℂ) := by
  rcases eq_or_lt_of_le hq.2 with rfl | hq1
  · have h1 : ((1 : ℝ) : UnitAddCircle) = 0 := by
      rw [← QuotientAddGroup.mk_zero]
      exact QuotientAddGroup.eq.mpr (by simp)
    rw [h1, HurwitzZeta.hurwitzZeta_zero, riemannZeta_zero]
    push_cast
    ring
  · have hq0 : (q : UnitAddCircle) ≠ 0 := by
      intro h0
      have h0' : (q : UnitAddCircle) = (0 : UnitAddCircle) := h0
      rw [← QuotientAddGroup.mk_zero, QuotientAddGroup.eq] at h0'
      simp only [add_zero, AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul, mul_one] at h0'
      rcases h0' with ⟨k, hk⟩
      have hqk : q = -(k : ℝ) := by linarith
      have hk0 : (0 : ℤ) < -k := by exact_mod_cast (hqk ▸ hq.1)
      have hk1 : -k < 1 := by exact_mod_cast (hqk ▸ hq1)
      omega
    rw [HurwitzZeta.hurwitzZeta, HurwitzZeta.hurwitzZetaEven_apply_zero]
    simp only [hq0, ↓reduceIte, zero_add]
    have hsub := HurwitzZeta.hurwitzZetaOdd_one_sub (q : UnitAddCircle) (s := 1) fun n ↦ by
      have : (0 : ℝ) < 1 + (n : ℝ) := by positivity
      intro h
      have hre := congrArg Complex.re h
      simp at hre
      linarith
    simp only [sub_self, cpow_neg_one, Complex.Gamma_one, mul_one] at hsub
    rw [hsub, sinZeta_one_eq hq.1 hq1]
    have hsin : Complex.sin ((Real.pi : ℂ) / 2) = 1 := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_sin,
        Real.sin_pi_div_two, Complex.ofReal_one]
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [hsin]
    field_simp [hpi_ne]

/-- Unified value of the Hurwitz zeta function at all non-positive integers $-m$
($m \in \mathbb{N}$, including $m = 0$) for $q \in (0, 1]$:
$\zeta(-m, q) = -\frac{B_{m+1}(q)}{m + 1}$. -/
theorem hurwitzZeta_neg_nat_eq_bernoulli {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1) (m : ℕ) :
    HurwitzZeta.hurwitzZeta (q : UnitAddCircle) (-(m : ℂ)) =
      -(Polynomial.aeval (q : ℂ) (Polynomial.bernoulli (m + 1))) / ((m + 1 : ℕ) : ℂ) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [hurwitzZeta_zero_eq hq, Polynomial.bernoulli_one, Polynomial.aeval_def]
  · rw [HurwitzZeta.hurwitzZeta_neg_nat hm ⟨hq.1.le, hq.2⟩,
      Polynomial.aeval_def, Polynomial.eval_map]
    push_cast
    ring

/-! ### Theorems I–VI of Section 4 (`arXiv:2409.11029`, Eqs. (35)–(48)) -/

/-- **Repaired Theorem I** (`arXiv:2409.11029`, Eq. (35)):
$\sum_{m=0}^\infty \frac{(-1)^m}{m!}\zeta(-m) = \frac{1}{e - 1} - 1 = \frac{2 - e}{e - 1}$. -/
theorem theorem_I_repaired :
    HasSum (fun m : ℕ ↦ (-1 : ℂ) ^ m / (m.factorial : ℂ) * riemannZeta (-(m : ℂ)))
      (1 / (Complex.exp 1 - 1) - 1) := by
  have hshift :
      HasSum (fun m : ℕ ↦ (bernoulli (m + 1) : ℂ) / ((m + 1).factorial : ℂ))
        (1 / (Complex.exp 1 - 1) - 1) := by
    rw [hasSum_nat_add_iff 1 (f := fun k : ℕ ↦ (bernoulli k : ℂ) / (k.factorial : ℂ))]
    convert hasSum_bernoulli_one_pow_div_factorial using 1
    simp
  refine hshift.congr_fun fun m ↦ ?_
  have hfac : ((m + 1).factorial : ℂ) = ((m : ℂ) + 1) * (m.factorial : ℂ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [riemannZeta_neg_nat_eq_bernoulli m, hfac]
  have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc (-1 : ℂ) ^ m / (m.factorial : ℂ) *
        ((-1 : ℂ) ^ m * (bernoulli (m + 1) : ℂ) / ((m : ℂ) + 1))
      = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * (bernoulli (m + 1) : ℂ) /
          (((m : ℂ) + 1) * (m.factorial : ℂ)) := by
        simp only [div_eq_mul_inv, mul_inv]
        ring
    _ = (bernoulli (m + 1) : ℂ) / (((m : ℂ) + 1) * (m.factorial : ℂ)) := by rw [hsign, one_mul]

/-- `tsum` form of Repaired Theorem I (`arXiv:2409.11029`, Eq. (35)). -/
theorem theorem_I_tsum_repaired :
    (∑' m : ℕ, (-1 : ℂ) ^ m / (m.factorial : ℂ) * riemannZeta (-(m : ℂ))) =
      1 / (Complex.exp 1 - 1) - 1 :=
  theorem_I_repaired.tsum_eq

/-- Counterexample showing that the literal RHS $1 / (e - 1)$ stated in Theorem I (Eq. (35))
omits the $-1$ constant-term offset coming from $\zeta(0) = -1/2 \ne -B_1/1$. -/
theorem theorem_I_source_discrepancy :
    (∑' m : ℕ, (-1 : ℂ) ^ m / (m.factorial : ℂ) * riemannZeta (-(m : ℂ))) ≠
      1 / (Complex.exp 1 - 1) := by
  rw [theorem_I_tsum_repaired]
  norm_num

/-- **Repaired Theorem II** (`arXiv:2409.11029`, Eq. (38)): for every $b \in \mathbb{R}$,
$\zeta_b(-m) = 0$ for all $m \in \mathbb{N}$ (since $1/\Gamma(-m) = 0$), so
$\sum_{m=0}^\infty \frac{(-1)^m}{m!}\zeta_b(-m) = 0$. -/
theorem theorem_II_repaired (b : ℝ) :
    HasSum (fun m : ℕ ↦ (-1 : ℂ) ^ m / (m.factorial : ℂ) * extendedRiemannZeta b (-(m : ℂ)))
      0 := by
  have hzero :
      (fun m : ℕ ↦ (-1 : ℂ) ^ m / (m.factorial : ℂ) * extendedRiemannZeta b (-(m : ℂ))) =
        fun _ ↦ 0 := by
    ext m
    simp [extendedRiemannZeta_neg_nat]
  rw [hzero]
  exact hasSum_zero

/-- Counterexample showing that for every $b \in \mathbb{R}$, the sum in Theorem II (Eq. (38)) is
$0$ rather than $2\pi \frac{e^{-b}}{e - 1}$. -/
theorem theorem_II_source_discrepancy (b : ℝ) :
    (∑' m : ℕ, (-1 : ℂ) ^ m / (m.factorial : ℂ) * extendedRiemannZeta b (-(m : ℂ))) ≠
      2 * (Real.pi : ℂ) * Complex.exp (-(b : ℂ)) / (Complex.exp 1 - 1) := by
  rw [(theorem_II_repaired b).tsum_eq]
  symm
  refine div_ne_zero ?_ ?_
  · refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Complex.exp_ne_zero _)
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  · intro h
    have h1 : Complex.exp 1 = 1 := sub_eq_zero.mp h
    have hre := congrArg Complex.re h1
    rw [← Complex.ofReal_one, Complex.exp_ofReal_re] at hre
    simp at hre

/-- **Repaired Theorem III** (`arXiv:2409.11029`, Eq. (42)): for $q \in (0, 1]$,
$\sum_{m=0}^\infty \frac{(-1)^m}{m!}\zeta(-m, q) = \frac{e^{1-q}}{e - 1} - 1$. -/
theorem theorem_III_repaired {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1) :
    HasSum
      (fun m : ℕ ↦
        (-1 : ℂ) ^ m / (m.factorial : ℂ) * HurwitzZeta.hurwitzZeta (q : UnitAddCircle) (-(m : ℂ)))
      (Complex.exp (1 - (q : ℂ)) / (Complex.exp 1 - 1) - 1) := by
  have hshift :
      HasSum
        (fun m : ℕ ↦
          Polynomial.aeval (q : ℂ) (Polynomial.bernoulli (m + 1)) *
            (-1 : ℂ) ^ (m + 1) / ((m + 1).factorial : ℂ))
        (Complex.exp (1 - (q : ℂ)) / (Complex.exp 1 - 1) - 1) := by
    rw [hasSum_nat_add_iff 1
      (f := fun k : ℕ ↦
        Polynomial.aeval (q : ℂ) (Polynomial.bernoulli k) * (-1 : ℂ) ^ k / (k.factorial : ℂ))]
    convert hasSum_aeval_bernoulli_neg_one_pow_div_factorial (q : ℂ) using 1
    simp
  refine hshift.congr_fun fun m ↦ ?_
  rw [hurwitzZeta_neg_nat_eq_bernoulli hq m, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  ring

/-- `tsum` form of Repaired Theorem III (`arXiv:2409.11029`, Eq. (42)). -/
theorem theorem_III_tsum_repaired {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1) :
    (∑' m : ℕ,
      (-1 : ℂ) ^ m / (m.factorial : ℂ) * HurwitzZeta.hurwitzZeta (q : UnitAddCircle) (-(m : ℂ))) =
      Complex.exp (1 - (q : ℂ)) / (Complex.exp 1 - 1) - 1 :=
  (theorem_III_repaired hq).tsum_eq

/-- Counterexample showing that for every $q \in (0, 1]$, the literal RHS
$e^{1-q} / (e - 1)$ stated in Theorem III (Eq. (42)) omits the $-1$ constant-term offset from
$B_0(q) = 1$. -/
theorem theorem_III_source_discrepancy {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1) :
    (∑' m : ℕ,
      (-1 : ℂ) ^ m / (m.factorial : ℂ) * HurwitzZeta.hurwitzZeta (q : UnitAddCircle) (-(m : ℂ))) ≠
      Complex.exp (1 - (q : ℂ)) / (Complex.exp 1 - 1) := by
  rw [theorem_III_tsum_repaired hq]
  norm_num

/-- **Repaired Theorem IV** (`arXiv:2409.11029`, Eq. (46)): for every $b \in \mathbb{R}$ and
$a \in \mathbb{C}$, $\zeta_b(-m, a) = 0$ for all $m \in \mathbb{N}$, so
$\sum_{m=0}^\infty \frac{(-1)^m}{m!}\zeta_b(-m, a) = 0$. -/
theorem theorem_IV_repaired (b : ℝ) (a : ℂ) :
    HasSum
      (fun m : ℕ ↦ (-1 : ℂ) ^ m / (m.factorial : ℂ) * extendedHurwitzZeta b (-(m : ℂ)) a)
      0 := by
  have hzero :
      (fun m : ℕ ↦ (-1 : ℂ) ^ m / (m.factorial : ℂ) * extendedHurwitzZeta b (-(m : ℂ)) a) =
        fun _ ↦ 0 := by
    ext m
    simp [extendedHurwitzZeta_neg_nat]
  rw [hzero]
  exact hasSum_zero

/-- Counterexample showing that for every $b \in \mathbb{R}$ and $q \in \mathbb{R}$, the sum in
Theorem IV (Eq. (46)) is $0$ rather than $e^{1 - (q + b)} / (e - 1)$. -/
theorem theorem_IV_source_discrepancy (b q : ℝ) :
    (∑' m : ℕ,
      (-1 : ℂ) ^ m / (m.factorial : ℂ) * extendedHurwitzZeta b (-(m : ℂ)) (q : ℂ)) ≠
      Complex.exp (1 - ((q : ℂ) + (b : ℂ))) / (Complex.exp 1 - 1) := by
  rw [(theorem_IV_repaired b (q : ℂ)).tsum_eq]
  symm
  refine div_ne_zero (Complex.exp_ne_zero _) ?_
  intro h
  have h1 : Complex.exp 1 = 1 := sub_eq_zero.mp h
  have hre := congrArg Complex.re h1
  rw [← Complex.ofReal_one, Complex.exp_ofReal_re] at hre
  simp at hre

private lemma exp_two_eq_exp_one_sq : Complex.exp 2 = Complex.exp 1 ^ 2 := by
  rw [← Complex.exp_nat_mul]
  norm_num

private lemma exp_one_sub_one_ne_zero : Complex.exp 1 - 1 ≠ 0 := by
  intro h
  have h1' : Complex.exp 1 = 1 := sub_eq_zero.mp h
  have hre := congrArg Complex.re h1'
  rw [← Complex.ofReal_one, Complex.exp_ofReal_re] at hre
  simp at hre

private lemma exp_one_add_one_ne_zero : Complex.exp 1 + 1 ≠ 0 := by
  intro h
  have h1' : Complex.exp 1 = -1 := eq_neg_of_add_eq_zero_left h
  have hre := congrArg Complex.re h1'
  rw [← Complex.ofReal_one, Complex.exp_ofReal_re] at hre
  simp at hre
  linarith [Real.exp_pos (1 : ℝ)]

private lemma exp_one_sq_sub_one_ne_zero : Complex.exp 1 ^ 2 - 1 ≠ 0 := by
  intro h
  apply mul_ne_zero exp_one_sub_one_ne_zero exp_one_add_one_ne_zero
  linear_combination h

/-- **Theorem V** (`arXiv:2409.11029`, Eq. (47)): for the Dirichlet eta function
$\eta(s) = (1 - 2^{1-s})\zeta(s)$,
$\sum_{m=0}^\infty \frac{(-1)^m}{m!}\eta(-m) = \frac{1}{e + 1}$.
This identity holds verbatim because the $-1$ constant-term offsets from $\zeta$ and
$-2^{1-s}\zeta$ cancel. -/
theorem theorem_V :
    HasSum (fun m : ℕ ↦ (-1 : ℂ) ^ m / (m.factorial : ℂ) * dirichletEta (-(m : ℂ)))
      (1 / (Complex.exp 1 + 1)) := by
  have h1 := theorem_I_repaired
  have h2_shift :
      HasSum (fun m : ℕ ↦ (bernoulli (m + 1) : ℂ) * (2 : ℂ) ^ (m + 1) / ((m + 1).factorial : ℂ))
        (2 / (Complex.exp 2 - 1) - 1) := by
    rw [hasSum_nat_add_iff 1
      (f := fun k : ℕ ↦ (bernoulli k : ℂ) * (2 : ℂ) ^ k / (k.factorial : ℂ))]
    convert hasSum_bernoulli_two_pow_div_factorial using 1
    simp
  have hsub := h1.sub h2_shift
  have hval :
      (1 / (Complex.exp 1 - 1) - 1) - (2 / (Complex.exp 2 - 1) - 1) =
        1 / (Complex.exp 1 + 1) := by
    rw [exp_two_eq_exp_one_sq]
    field_simp [exp_one_sub_one_ne_zero, exp_one_add_one_ne_zero, exp_one_sq_sub_one_ne_zero]
    ring
  rw [hval] at hsub
  refine hsub.congr_fun fun m ↦ ?_
  have hfac : ((m + 1).factorial : ℂ) = ((m : ℂ) + 1) * (m.factorial : ℂ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hne_one : (-(m : ℂ)) ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  rw [dirichletEta_eq_of_ne_one hne_one, riemannZeta_neg_nat_eq_bernoulli m, hfac,
    sub_neg_eq_add, add_comm (1 : ℂ), Complex.cpow_add _ _ two_ne_zero,
    Complex.cpow_one, Complex.cpow_natCast, pow_succ]
  have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc (-1 : ℂ) ^ m / (m.factorial : ℂ) *
        ((1 - (2 : ℂ) ^ m * 2) *
          ((-1 : ℂ) ^ m * (bernoulli (m + 1) : ℂ) / ((m : ℂ) + 1)))
      = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * (1 - (2 : ℂ) ^ m * 2) * (bernoulli (m + 1) : ℂ) /
          (((m : ℂ) + 1) * (m.factorial : ℂ)) := by
        simp only [div_eq_mul_inv, mul_inv]
        ring
    _ = (bernoulli (m + 1) : ℂ) / (((m : ℂ) + 1) * (m.factorial : ℂ)) -
          (bernoulli (m + 1) : ℂ) * ((2 : ℂ) ^ m * 2) / (((m : ℂ) + 1) * (m.factorial : ℂ)) := by
        rw [hsign, one_mul]
        ring
    _ = (-1 : ℂ) ^ m / (m.factorial : ℂ) *
          ((-1 : ℂ) ^ m * (bernoulli (m + 1) : ℂ) / ((m : ℂ) + 1)) -
        (bernoulli (m + 1) : ℂ) * ((2 : ℂ) ^ m * 2) / (((m : ℂ) + 1) * (m.factorial : ℂ)) := by
        have h1' :
            (-1 : ℂ) ^ m / (m.factorial : ℂ) *
              ((-1 : ℂ) ^ m * (bernoulli (m + 1) : ℂ) / ((m : ℂ) + 1)) =
              ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * (bernoulli (m + 1) : ℂ) /
                (((m : ℂ) + 1) * (m.factorial : ℂ)) := by
          simp only [div_eq_mul_inv, mul_inv]
          ring
        rw [h1', hsign, one_mul]

/-- `tsum` form of Theorem V (`arXiv:2409.11029`, Eq. (47)). -/
theorem theorem_V_tsum :
    (∑' m : ℕ, (-1 : ℂ) ^ m / (m.factorial : ℂ) * dirichletEta (-(m : ℂ))) =
      1 / (Complex.exp 1 + 1) :=
  theorem_V.tsum_eq

/-- **Repaired Theorem VI (paper's Eq. (14) definition $\Lambda(s) = 2\eta(s)$)**
(`arXiv:2409.11029`, Eq. (48)):
$\sum_{m=0}^\infty \frac{(-1)^m}{m!}\Lambda(-m) = \frac{2}{e + 1} = \frac{2(e - 1)}{e^2 - 1}$. -/
theorem theorem_VI_paper_def_repaired :
    HasSum (fun m : ℕ ↦ (-1 : ℂ) ^ m / (m.factorial : ℂ) * paperDirichletLambda (-(m : ℂ)))
      (2 / (Complex.exp 1 + 1)) := by
  have h := theorem_V.mul_left 2
  rw [mul_one_div] at h
  refine h.congr_fun fun m ↦ ?_
  have hne_one : (-(m : ℂ)) ≠ 1 := by
    intro h1
    have hre := congrArg Complex.re h1
    simp at hre
    linarith
  rw [paperDirichletLambda_eq_two_mul_dirichletEta hne_one]
  ring

/-- **Repaired Theorem VI (standard Dirichlet lambda $\lambda(s) = (1 - 2^{-s})\zeta(s)$)**:
$\sum_{m=0}^\infty \frac{(-1)^m}{m!}\lambda(-m) = \frac{e}{e^2 - 1} - \frac{1}{2}$. -/
theorem theorem_VI_standard_lambda_repaired :
    HasSum (fun m : ℕ ↦ (-1 : ℂ) ^ m / (m.factorial : ℂ) * dirichletLambda (-(m : ℂ)))
      (Complex.exp 1 / (Complex.exp 2 - 1) - 1 / 2) := by
  have hsum := (theorem_I_repaired.add theorem_V).div_const 2
  have hval :
      ((1 / (Complex.exp 1 - 1) - 1) + 1 / (Complex.exp 1 + 1)) / 2 =
        Complex.exp 1 / (Complex.exp 2 - 1) - 1 / 2 := by
    rw [exp_two_eq_exp_one_sq]
    field_simp [exp_one_sub_one_ne_zero, exp_one_add_one_ne_zero, exp_one_sq_sub_one_ne_zero]
    ring
  rw [hval] at hsum
  refine hsum.congr_fun fun m ↦ ?_
  have hne_one : (-(m : ℂ)) ≠ 1 := by
    intro h1
    have hre := congrArg Complex.re h1
    simp at hre
    linarith
  have hrel := riemannZeta_add_dirichletEta_eq_two_mul_dirichletLambda hne_one
  calc (-1 : ℂ) ^ m / (m.factorial : ℂ) * dirichletLambda (-(m : ℂ))
      = (-1 : ℂ) ^ m / (m.factorial : ℂ) *
          ((riemannZeta (-(m : ℂ)) + dirichletEta (-(m : ℂ))) / 2) := by
        rw [hrel]
        ring
    _ = ((-1 : ℂ) ^ m / (m.factorial : ℂ) * riemannZeta (-(m : ℂ)) +
          (-1 : ℂ) ^ m / (m.factorial : ℂ) * dirichletEta (-(m : ℂ))) / 2 := by ring

/-- Counterexample showing that under the paper's Eq. (14) definition $\Lambda(s) = 2\eta(s)$, the
sum in Theorem VI (Eq. (48)) is $2 / (e + 1)$ rather than $e / (e^2 - 1)$. -/
theorem theorem_VI_paper_def_discrepancy :
    (∑' m : ℕ, (-1 : ℂ) ^ m / (m.factorial : ℂ) * paperDirichletLambda (-(m : ℂ))) ≠
      Complex.exp 1 / (Complex.exp 2 - 1) := by
  rw [theorem_VI_paper_def_repaired.tsum_eq, exp_two_eq_exp_one_sq]
  intro heq
  have hcross : (2 : ℂ) * (Complex.exp 1 ^ 2 - 1) = Complex.exp 1 * (Complex.exp 1 + 1) := by
    have hmul := congrArg (fun z : ℂ ↦ z * ((Complex.exp 1 + 1) * (Complex.exp 1 ^ 2 - 1))) heq
    field_simp [exp_one_add_one_ne_zero, exp_one_sq_sub_one_ne_zero] at hmul
    linear_combination hmul
  have hfac : (Complex.exp 1 + 1) * (Complex.exp 1 - 2) = 0 := by
    linear_combination hcross
  rcases mul_eq_zero.mp hfac with h_plus | h_minus
  · exact exp_one_add_one_ne_zero h_plus
  · have h1' : Complex.exp 1 = 2 := sub_eq_zero.mp h_minus
    have hre := congrArg Complex.re h1'
    rw [← Complex.ofReal_one, Complex.exp_ofReal_re] at hre
    simp only [Complex.re_ofNat] at hre
    have hbound : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    linarith

/-- Counterexample showing that even under the standard Dirichlet lambda function
$\lambda(s) = (1 - 2^{-s})\zeta(s)$, the sum in Theorem VI (Eq. (48)) is
$\frac{e}{e^2 - 1} - \frac{1}{2}$ rather than $\frac{e}{e^2 - 1}$. -/
theorem theorem_VI_standard_lambda_discrepancy :
    (∑' m : ℕ, (-1 : ℂ) ^ m / (m.factorial : ℂ) * dirichletLambda (-(m : ℂ))) ≠
      Complex.exp 1 / (Complex.exp 2 - 1) := by
  rw [theorem_VI_standard_lambda_repaired.tsum_eq]
  simp only [ne_eq, sub_eq_self, one_div, inv_eq_zero, OfNat.ofNat_ne_zero, not_false_eq_true]

end Papers.arxiv_2409_11029
