module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yahia Djemmada, Abdelghani Mehdaoui,
László Németh, and László Szalay, "The Fibonacci-Fubini and Lucas-Fubini numbers",
arXiv:2407.04409 (v1), https://arxiv.org/abs/2407.04409. Original paper copyright (c) 2024
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2407_04409.Defs

import PaperLib.Combinatorics.Enumerative.StirlingGenerating

/-!
# Explicit Formulas, Exponential Generating Functions, Dobiński Series, and Higher Derivatives

This module formalizes the analytic and algebraic properties of the Fibonacci-Fubini sequence
$(\mathcal{F}_n)_{n \ge 0}$ and the Lucas-Fubini sequence $(\mathcal{L}_n)_{n \ge 0}$ established
in Section 3 of Djemmada, Mehdaoui, Németh, and Szalay (`arXiv:2407.04409v1`):

1. **Explicit double-sum formulas**: closed-form expressions for $\mathcal{F}_n$ and
   $\mathcal{L}_n$ over $\mathbb{R}$ combining Binet's formulas with the alternating binomial
   formula for Stirling numbers of the second kind (`coe_fibFubini_eq_explicit`,
   `coe_lucasFubini_eq_explicit`).
2. **Exponential generating functions**: the convergent real exponential generating series
   `fibFubiniEGF` and `lucasFubiniEGF`, unconditional `HasSum` and `Summable` theorems across all
   $t \in \mathbb{R}$, and their closed exponential evaluations (`fibFubiniEGF_eq`,
   `lucasFubiniEGF_eq`).
3. **Dobiński-like infinite-series formulas**: unconditional convergence of the weighted power
   series $\sum_{k=0}^{\infty} \frac{a^k k^n}{k!}$ for all $a \in \mathbb{R}$ and $n \in \mathbb{N}$
   (`hasSum_pow_mul_pow_div_factorial`, `summable_pow_mul_pow_div_factorial`), together with the
   resulting Dobiński-type representations of $\mathcal{F}_n$ and $\mathcal{L}_n$
   (`coe_fibFubini_eq_dobinski`, `coe_lucasFubini_eq_dobinski`).
4. **Higher-order derivatives**: smoothness (`ContDiff ℝ ⊤`) of `fibFubiniEGF` and
   `lucasFubiniEGF`, explicit Stirling expansions for their $r$-th iterated derivatives over both
   `Finset.range (r + 1)` (all $r \ge 0$) and `Finset.Icc 1 r` ($r \ge 1$), and recovery of
   $\mathcal{F}_r$ and $\mathcal{L}_r$ upon evaluation at $t = 0$.

## Main declarations

- `Papers.arxiv_2407_04409.coe_fibFubini_eq_explicit`,
  `Papers.arxiv_2407_04409.coe_lucasFubini_eq_explicit`.
- `Papers.arxiv_2407_04409.fibFubiniEGF`,
  `Papers.arxiv_2407_04409.lucasFubiniEGF`,
  `Papers.arxiv_2407_04409.hasSum_fibFubini_div_factorial`,
  `Papers.arxiv_2407_04409.summable_fibFubini_div_factorial`,
  `Papers.arxiv_2407_04409.fibFubiniEGF_eq`,
  `Papers.arxiv_2407_04409.hasSum_lucasFubini_div_factorial`,
  `Papers.arxiv_2407_04409.summable_lucasFubini_div_factorial`,
  `Papers.arxiv_2407_04409.lucasFubiniEGF_eq`,
  `Papers.arxiv_2407_04409.fibFubiniEGF_zero`,
  `Papers.arxiv_2407_04409.lucasFubiniEGF_zero`.
- `Papers.arxiv_2407_04409.hasSum_pow_mul_pow_div_factorial`,
  `Papers.arxiv_2407_04409.summable_pow_mul_pow_div_factorial`,
  `Papers.arxiv_2407_04409.coe_fibFubini_eq_dobinski`,
  `Papers.arxiv_2407_04409.coe_lucasFubini_eq_dobinski`.
- `Papers.arxiv_2407_04409.contDiff_fibFubiniEGF`,
  `Papers.arxiv_2407_04409.contDiff_lucasFubiniEGF`,
  `Papers.arxiv_2407_04409.iteratedDeriv_fibFubiniEGF_range`,
  `Papers.arxiv_2407_04409.iteratedDeriv_fibFubiniEGF`,
  `Papers.arxiv_2407_04409.iteratedDeriv_lucasFubiniEGF_range`,
  `Papers.arxiv_2407_04409.iteratedDeriv_lucasFubiniEGF`,
  `Papers.arxiv_2407_04409.iteratedDeriv_fibFubiniEGF_zero`,
  `Papers.arxiv_2407_04409.iteratedDeriv_lucasFubiniEGF_zero`.

## Source correspondence

- Section 3.1, Explicit formulas (Theorems 1 and 2):
  `coe_fibFubini_eq_explicit`, `coe_lucasFubini_eq_explicit`.
- Section 3.2, Exponential generating functions (`\label{thm:FibSt}`, `\label{thm:LucSt}`):
  `fibFubiniEGF`, `fibFubiniEGF_def`, `lucasFubiniEGF`, `lucasFubiniEGF_def`,
  `hasSum_fibFubini_div_factorial`, `summable_fibFubini_div_factorial`, `fibFubiniEGF_eq`,
  `hasSum_lucasFubini_div_factorial`, `summable_lucasFubini_div_factorial`, `lucasFubiniEGF_eq`,
  `fibFubiniEGF_zero`, `lucasFubiniEGF_zero`.
- Section 3.3, Dobiński-like formulas (Theorems 5 and 6):
  `hasSum_pow_mul_pow_div_factorial`, `summable_pow_mul_pow_div_factorial`,
  `coe_fibFubini_eq_dobinski`, `coe_lucasFubini_eq_dobinski`.
- Section 3.4, Higher-order derivatives (`\label{th:deivate_Fibo}` and Lucas-Fubini counterpart):
  `contDiff_fibFubiniEGF`, `contDiff_lucasFubiniEGF`, `iteratedDeriv_fibFubiniEGF_range`,
  `iteratedDeriv_fibFubiniEGF`, `iteratedDeriv_lucasFubiniEGF_range`,
  `iteratedDeriv_lucasFubiniEGF`, `iteratedDeriv_fibFubiniEGF_zero`,
  `iteratedDeriv_lucasFubiniEGF_zero`.
-/

public section

namespace Papers.arxiv_2407_04409

/-! ### 1. Explicit double-sum formulas -/

section ExplicitFormulas

private lemma coe_stirlingSecond_eq_alternating_sum (n k : ℕ) :
    (n.stirlingSecond k : ℝ) =
      1 / (k.factorial : ℝ) *
        ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) * (j : ℝ) ^ n := by
  have hZ := congrArg (Int.cast (R := ℝ))
    (Nat.factorial_mul_stirlingSecond_eq_alternating_sum n k)
  push_cast at hZ
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [← hZ]
  field_simp

/-- **Explicit formula for the Fibonacci-Fubini numbers**: for every $n \in \mathbb{N}$,
$$\mathcal{F}_n = \frac{1}{\sqrt{5}} \sum_{k=0}^{n} \sum_{j=0}^{k} (-1)^{k-j} \binom{k}{j}
  \frac{\varphi^{k+1} - \psi^{k+1}}{k!}\, j^n,$$
where $\varphi = (1 + \sqrt{5}) / 2$ is `Real.goldenRatio` and $\psi = (1 - \sqrt{5}) / 2$ is
`Real.goldenConj`. -/
theorem coe_fibFubini_eq_explicit (n : ℕ) :
    (fibFubini n : ℝ) =
      1 / √5 * ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) *
          ((Real.goldenRatio ^ (k + 1) - Real.goldenConj ^ (k + 1)) / (k.factorial : ℝ)) *
          (j : ℝ) ^ n := by
  rw [fibFubini_eq_sum_fib_mul_stirlingSecond, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Nat.cast_mul, Real.coe_fib_eq, coe_stirlingSecond_eq_alternating_sum, ← mul_assoc,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Explicit formula for the Lucas-Fubini numbers**: for every $n \in \mathbb{N}$,
$$\mathcal{L}_n = \sum_{k=0}^{n} \sum_{j=0}^{k} (-1)^{k-j} \binom{k}{j}
  \frac{\varphi^{k+1} + \psi^{k+1}}{k!}\, j^n,$$
where $\varphi = (1 + \sqrt{5}) / 2$ is `Real.goldenRatio` and $\psi = (1 - \sqrt{5}) / 2$ is
`Real.goldenConj`. -/
theorem coe_lucasFubini_eq_explicit (n : ℕ) :
    (lucasFubini n : ℝ) =
      ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) *
          ((Real.goldenRatio ^ (k + 1) + Real.goldenConj ^ (k + 1)) / (k.factorial : ℝ)) *
          (j : ℝ) ^ n := by
  rw [lucasFubini_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Nat.cast_mul, coe_lucas_eq, coe_stirlingSecond_eq_alternating_sum, ← mul_assoc,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end ExplicitFormulas

/-! ### 2. Exponential generating functions -/

section ExponentialGeneratingFunctions

/-- The exponential generating function $\sum_{n=0}^{\infty} \mathcal{F}_n \frac{t^n}{n!}$ of the
Fibonacci-Fubini numbers on $\mathbb{R}$. -/
noncomputable def fibFubiniEGF (t : ℝ) : ℝ :=
  ∑' n : ℕ, (fibFubini n : ℝ) * t ^ n / (n.factorial : ℝ)

theorem fibFubiniEGF_def (t : ℝ) :
    fibFubiniEGF t = ∑' n : ℕ, (fibFubini n : ℝ) * t ^ n / (n.factorial : ℝ) := by
  rfl

/-- The exponential generating function $\sum_{n=0}^{\infty} \mathcal{L}_n \frac{t^n}{n!}$ of the
Lucas-Fubini numbers on $\mathbb{R}$. -/
noncomputable def lucasFubiniEGF (t : ℝ) : ℝ :=
  ∑' n : ℕ, (lucasFubini n : ℝ) * t ^ n / (n.factorial : ℝ)

theorem lucasFubiniEGF_def (t : ℝ) :
    lucasFubiniEGF t = ∑' n : ℕ, (lucasFubini n : ℝ) * t ^ n / (n.factorial : ℝ) := by
  rfl

private lemma hasSum_pow_div_factorial (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

private lemma hasSum_slice_stirlingSecond (a t : ℝ) (k : ℕ) :
    HasSum
      (fun n : ℕ ↦ a ^ (k + 1) * ((n.stirlingSecond k : ℝ) * t ^ n / (n.factorial : ℝ)))
      (a * (((Real.exp t - 1) * a) ^ k / (k.factorial : ℝ))) := by
  have heq : a ^ (k + 1) * ((Real.exp t - 1) ^ k / (k.factorial : ℝ)) =
      a * (((Real.exp t - 1) * a) ^ k / (k.factorial : ℝ)) := by
    rw [pow_succ', mul_pow]
    ring
  rw [← heq]
  exact (Real.hasSum_stirlingSecond_div_factorial k t).mul_left (a ^ (k + 1))

private lemma summable_prod_stirlingSecond (a t : ℝ) :
    Summable fun p : ℕ × ℕ ↦
      a ^ (p.1 + 1) * ((p.2.stirlingSecond p.1 : ℝ) * t ^ p.2 / (p.2.factorial : ℝ)) := by
  let G : ℕ × ℕ → ℝ := fun p ↦
    |a| ^ (p.1 + 1) * ((p.2.stirlingSecond p.1 : ℝ) * |t| ^ p.2 / (p.2.factorial : ℝ))
  have hG_nonneg : 0 ≤ G := fun p ↦ by
    dsimp only [G]
    positivity
  have hG_sum : Summable G := by
    rw [summable_prod_of_nonneg hG_nonneg]
    refine ⟨fun k ↦ (hasSum_slice_stirlingSecond |a| |t| k).summable, ?_⟩
    have htsum : (fun k : ℕ ↦ ∑' n : ℕ, G (k, n)) =
        fun k : ℕ ↦ |a| * (((Real.exp |t| - 1) * |a|) ^ k / (k.factorial : ℝ)) :=
      funext fun k ↦ (hasSum_slice_stirlingSecond |a| |t| k).tsum_eq
    rw [htsum]
    exact ((hasSum_pow_div_factorial ((Real.exp |t| - 1) * |a|)).mul_left |a|).summable
  refine Summable.of_norm_bounded hG_sum fun p ↦ ?_
  dsimp only [G]
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_div, Nat.abs_cast]
  exact le_rfl

private lemma hasSum_pow_stirlingSecond_div_factorial (a t : ℝ) :
    HasSum
      (fun n : ℕ ↦
        (∑ k ∈ Finset.range (n + 1), a ^ (k + 1) * (n.stirlingSecond k : ℝ)) * t ^ n /
          (n.factorial : ℝ))
      (a * Real.exp ((Real.exp t - 1) * a)) := by
  let F : ℕ × ℕ → ℝ := fun p ↦
    a ^ (p.1 + 1) * ((p.2.stirlingSecond p.1 : ℝ) * t ^ p.2 / (p.2.factorial : ℝ))
  have hF_summable : Summable F := summable_prod_stirlingSecond a t
  have hslice_k : ∀ k : ℕ,
      HasSum (fun n : ℕ ↦ F (k, n)) (a * (((Real.exp t - 1) * a) ^ k / (k.factorial : ℝ))) :=
    hasSum_slice_stirlingSecond a t
  have hg : HasSum (fun k : ℕ ↦ a * (((Real.exp t - 1) * a) ^ k / (k.factorial : ℝ)))
      (a * Real.exp ((Real.exp t - 1) * a)) :=
    (hasSum_pow_div_factorial ((Real.exp t - 1) * a)).mul_left a
  have hF_hasSum : HasSum F (a * Real.exp ((Real.exp t - 1) * a)) := by
    have h1 := hF_summable.hasSum.prod_fiberwise hslice_k
    exact h1.unique hg ▸ hF_summable.hasSum
  have hswap : HasSum (fun p : ℕ × ℕ ↦ F (p.2, p.1)) (a * Real.exp ((Real.exp t - 1) * a)) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hF_hasSum
  refine hswap.prod_fiberwise fun n ↦ ?_
  have hfin : HasSum (fun k : ℕ ↦ F (k, n)) (∑ k ∈ Finset.range (n + 1), F (k, n)) := by
    refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    have hnk : n < k := by
      simp only [Finset.mem_range, not_lt] at hk
      omega
    simp [F, Nat.stirlingSecond_eq_zero_of_lt hnk]
  have heq_sum : ∑ k ∈ Finset.range (n + 1), F (k, n) =
      (∑ k ∈ Finset.range (n + 1), a ^ (k + 1) * (n.stirlingSecond k : ℝ)) * t ^ n /
        (n.factorial : ℝ) := by
    rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [F]
    ring
  rwa [← heq_sum]

/-- The exponential generating series of `fibFubini` converges for every $t \in \mathbb{R}$ to
$\frac{1}{\sqrt{5}} \left(\varphi e^{(e^t - 1) \varphi} - \psi e^{(e^t - 1) \psi}\right)$. -/
theorem hasSum_fibFubini_div_factorial (t : ℝ) :
    HasSum (fun n : ℕ ↦ (fibFubini n : ℝ) * t ^ n / (n.factorial : ℝ))
      (1 / √5 *
        (Real.goldenRatio * Real.exp ((Real.exp t - 1) * Real.goldenRatio) -
          Real.goldenConj * Real.exp ((Real.exp t - 1) * Real.goldenConj))) := by
  have hsub := ((hasSum_pow_stirlingSecond_div_factorial Real.goldenRatio t).sub
    (hasSum_pow_stirlingSecond_div_factorial Real.goldenConj t)).mul_left (1 / √5)
  refine hsub.congr_fun fun n ↦ ?_
  rw [fibFubini_eq_sum_fib_mul_stirlingSecond, Nat.cast_sum]
  have hsum :
      ∑ k ∈ Finset.range (n + 1), ((Nat.fib (k + 1) * n.stirlingSecond k : ℕ) : ℝ) =
        1 / √5 *
          ((∑ k ∈ Finset.range (n + 1), Real.goldenRatio ^ (k + 1) * (n.stirlingSecond k : ℝ)) -
            ∑ k ∈ Finset.range (n + 1), Real.goldenConj ^ (k + 1) * (n.stirlingSecond k : ℝ)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.cast_mul, Real.coe_fib_eq]
    ring
  rw [hsum]
  ring

/-- The exponential generating series of `fibFubini` is summable at every $t \in \mathbb{R}$. -/
theorem summable_fibFubini_div_factorial (t : ℝ) :
    Summable fun n : ℕ ↦ (fibFubini n : ℝ) * t ^ n / (n.factorial : ℝ) :=
  (hasSum_fibFubini_div_factorial t).summable

/-- **Exponential generating function of the Fibonacci-Fubini numbers**: for every
$t \in \mathbb{R}$,
$$\sum_{n=0}^{\infty} \mathcal{F}_n \frac{t^n}{n!} =
  \frac{1}{\sqrt{5}} \left(\varphi e^{(e^t - 1) \varphi} - \psi e^{(e^t - 1) \psi}\right).$$ -/
theorem fibFubiniEGF_eq (t : ℝ) :
    fibFubiniEGF t =
      1 / √5 *
        (Real.goldenRatio * Real.exp ((Real.exp t - 1) * Real.goldenRatio) -
          Real.goldenConj * Real.exp ((Real.exp t - 1) * Real.goldenConj)) :=
  (hasSum_fibFubini_div_factorial t).tsum_eq

/-- The exponential generating series of `lucasFubini` converges for every $t \in \mathbb{R}$ to
$\varphi e^{(e^t - 1) \varphi} + \psi e^{(e^t - 1) \psi}$. -/
theorem hasSum_lucasFubini_div_factorial (t : ℝ) :
    HasSum (fun n : ℕ ↦ (lucasFubini n : ℝ) * t ^ n / (n.factorial : ℝ))
      (Real.goldenRatio * Real.exp ((Real.exp t - 1) * Real.goldenRatio) +
        Real.goldenConj * Real.exp ((Real.exp t - 1) * Real.goldenConj)) := by
  have hadd := (hasSum_pow_stirlingSecond_div_factorial Real.goldenRatio t).add
    (hasSum_pow_stirlingSecond_div_factorial Real.goldenConj t)
  refine hadd.congr_fun fun n ↦ ?_
  rw [lucasFubini_def, Nat.cast_sum]
  have hsum :
      ∑ k ∈ Finset.range (n + 1), ((Nat.lucas (k + 1) * n.stirlingSecond k : ℕ) : ℝ) =
        (∑ k ∈ Finset.range (n + 1), Real.goldenRatio ^ (k + 1) * (n.stirlingSecond k : ℝ)) +
          ∑ k ∈ Finset.range (n + 1), Real.goldenConj ^ (k + 1) * (n.stirlingSecond k : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.cast_mul, coe_lucas_eq]
    ring
  rw [hsum]
  ring

/-- The exponential generating series of `lucasFubini` is summable at every $t \in \mathbb{R}$. -/
theorem summable_lucasFubini_div_factorial (t : ℝ) :
    Summable fun n : ℕ ↦ (lucasFubini n : ℝ) * t ^ n / (n.factorial : ℝ) :=
  (hasSum_lucasFubini_div_factorial t).summable

/-- **Exponential generating function of the Lucas-Fubini numbers**: for every $t \in \mathbb{R}$,
$$\sum_{n=0}^{\infty} \mathcal{L}_n \frac{t^n}{n!} =
  \varphi e^{(e^t - 1) \varphi} + \psi e^{(e^t - 1) \psi}.$$ -/
theorem lucasFubiniEGF_eq (t : ℝ) :
    lucasFubiniEGF t =
      Real.goldenRatio * Real.exp ((Real.exp t - 1) * Real.goldenRatio) +
        Real.goldenConj * Real.exp ((Real.exp t - 1) * Real.goldenConj) :=
  (hasSum_lucasFubini_div_factorial t).tsum_eq

@[simp]
theorem fibFubiniEGF_zero : fibFubiniEGF 0 = 1 := by
  rw [fibFubiniEGF_eq, Real.exp_zero, sub_self, zero_mul, zero_mul, Real.exp_zero, mul_one,
    mul_one, Real.goldenRatio_sub_goldenConj]
  exact one_div_mul_cancel (by positivity)

@[simp]
theorem lucasFubiniEGF_zero : lucasFubiniEGF 0 = 1 := by
  rw [lucasFubiniEGF_eq, Real.exp_zero, sub_self, zero_mul, zero_mul, Real.exp_zero, mul_one,
    mul_one, Real.goldenRatio_add_goldenConj]

end ExponentialGeneratingFunctions

/-! ### 3. Dobiński-like formulas -/

section DobinskiFormulas

private lemma hasSum_pow_mul_descFactorial_div_factorial (a : ℝ) (j : ℕ) :
    HasSum (fun k : ℕ ↦ a ^ k * (k.descFactorial j : ℝ) / (k.factorial : ℝ))
      (Real.exp a * a ^ j) := by
  let f : ℕ → ℝ := fun k ↦ a ^ k * (k.descFactorial j : ℝ) / (k.factorial : ℝ)
  have hlow : ∑ i ∈ Finset.range j, f i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      simp [f, Nat.descFactorial_of_lt (Finset.mem_range.mp hi)]
  have hshift : HasSum (fun m : ℕ ↦ f (m + j)) (Real.exp a * a ^ j) := by
    have hexp : HasSum (fun m : ℕ ↦ a ^ j * (a ^ m / (m.factorial : ℝ))) (Real.exp a * a ^ j) := by
      rw [mul_comm (Real.exp a)]
      exact (hasSum_pow_div_factorial a).mul_left (a ^ j)
    refine hexp.congr_fun fun m ↦ ?_
    dsimp only [f]
    have hfac : ((m + j).factorial : ℝ) = (m.factorial : ℝ) * ((m + j).descFactorial j : ℝ) := by
      have hnat := Nat.factorial_mul_descFactorial (Nat.le_add_left j m)
      rw [Nat.add_sub_cancel] at hnat
      exact_mod_cast hnat.symm
    have hdesc_ne : ((m + j).descFactorial j : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr
        (Nat.pos_iff_ne_zero.mp (Nat.descFactorial_pos.mpr (Nat.le_add_left j m)))
    rw [hfac, pow_add]
    have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    field_simp
  have hfull := (hasSum_nat_add_iff (f := f) j).mp hshift
  rwa [hlow, add_zero] at hfull

/-- For every $a \in \mathbb{R}$ and $n \in \mathbb{N}$, the weighted Dobiński power series
$\sum_{k=0}^{\infty} \frac{a^k k^n}{k!}$ converges to
$e^a \sum_{j=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{j} a^j$. -/
theorem hasSum_pow_mul_pow_div_factorial (a : ℝ) (n : ℕ) :
    HasSum (fun k : ℕ ↦ a ^ k * (k : ℝ) ^ n / (k.factorial : ℝ))
      (Real.exp a * ∑ j ∈ Finset.range (n + 1), (n.stirlingSecond j : ℝ) * a ^ j) := by
  have hsum := hasSum_sum (s := Finset.range (n + 1)) fun j _ ↦
    (hasSum_pow_mul_descFactorial_div_factorial a j).mul_left (n.stirlingSecond j : ℝ)
  have hlim : ∑ j ∈ Finset.range (n + 1), (n.stirlingSecond j : ℝ) * (Real.exp a * a ^ j) =
      Real.exp a * ∑ j ∈ Finset.range (n + 1), (n.stirlingSecond j : ℝ) * a ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [← hlim]
  refine hsum.congr_fun fun k ↦ ?_
  have hpow := congrArg (Nat.cast (R := ℝ))
    (Nat.pow_eq_sum_stirlingSecond_mul_descFactorial k n)
  rw [Nat.cast_pow, Nat.cast_sum] at hpow
  rw [hpow, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.cast_mul]
  ring

/-- The weighted Dobiński power series $\sum_{k=0}^{\infty} \frac{a^k k^n}{k!}$ is summable for
every $a \in \mathbb{R}$ and $n \in \mathbb{N}$. -/
theorem summable_pow_mul_pow_div_factorial (a : ℝ) (n : ℕ) :
    Summable fun k : ℕ ↦ a ^ k * (k : ℝ) ^ n / (k.factorial : ℝ) :=
  (hasSum_pow_mul_pow_div_factorial a n).summable

private lemma mul_div_exp_mul_tsum_eq (a : ℝ) (n : ℕ) :
    a / Real.exp a * (∑' k : ℕ, a ^ k * (k : ℝ) ^ n / (k.factorial : ℝ)) =
      ∑ j ∈ Finset.range (n + 1), a ^ (j + 1) * (n.stirlingSecond j : ℝ) := by
  rw [(hasSum_pow_mul_pow_div_factorial a n).tsum_eq]
  have ha : Real.exp a ≠ 0 := Real.exp_ne_zero a
  have hcancel : a / Real.exp a *
      (Real.exp a * ∑ j ∈ Finset.range (n + 1), (n.stirlingSecond j : ℝ) * a ^ j) =
      a * ∑ j ∈ Finset.range (n + 1), (n.stirlingSecond j : ℝ) * a ^ j := by
    field_simp
  rw [hcancel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Dobiński-like formula for the Fibonacci-Fubini numbers**: for every $n \in \mathbb{N}$,
$$\mathcal{F}_n = \frac{1}{\sqrt{5}} \left(\frac{\varphi}{e^{\varphi}}
  \sum_{k=0}^{\infty} \frac{\varphi^k k^n}{k!} -
  \frac{\psi}{e^{\psi}} \sum_{k=0}^{\infty} \frac{\psi^k k^n}{k!}\right).$$ -/
theorem coe_fibFubini_eq_dobinski (n : ℕ) :
    (fibFubini n : ℝ) =
      1 / √5 * (Real.goldenRatio / Real.exp Real.goldenRatio *
          (∑' k : ℕ, Real.goldenRatio ^ k * (k : ℝ) ^ n / (k.factorial : ℝ)) -
        Real.goldenConj / Real.exp Real.goldenConj *
          (∑' k : ℕ, Real.goldenConj ^ k * (k : ℝ) ^ n / (k.factorial : ℝ))) := by
  rw [mul_div_exp_mul_tsum_eq, mul_div_exp_mul_tsum_eq, ← Finset.sum_sub_distrib, Finset.mul_sum,
    fibFubini_eq_sum_fib_mul_stirlingSecond, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.cast_mul, Real.coe_fib_eq]
  ring

/-- **Dobiński-like formula for the Lucas-Fubini numbers**: for every $n \in \mathbb{N}$,
$$\mathcal{L}_n = \frac{\varphi}{e^{\varphi}} \sum_{k=0}^{\infty} \frac{\varphi^k k^n}{k!} +
  \frac{\psi}{e^{\psi}} \sum_{k=0}^{\infty} \frac{\psi^k k^n}{k!}.$$ -/
theorem coe_lucasFubini_eq_dobinski (n : ℕ) :
    (lucasFubini n : ℝ) =
      Real.goldenRatio / Real.exp Real.goldenRatio *
          (∑' k : ℕ, Real.goldenRatio ^ k * (k : ℝ) ^ n / (k.factorial : ℝ)) +
        Real.goldenConj / Real.exp Real.goldenConj *
          (∑' k : ℕ, Real.goldenConj ^ k * (k : ℝ) ^ n / (k.factorial : ℝ)) := by
  rw [mul_div_exp_mul_tsum_eq, mul_div_exp_mul_tsum_eq, ← Finset.sum_add_distrib, lucasFubini_def,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.cast_mul, coe_lucas_eq]
  ring

end DobinskiFormulas

/-! ### 4. Higher-order derivatives of the exponential generating functions -/

section HigherDerivatives

/-- The exponential generating function `fibFubiniEGF` is smooth (`ContDiff ℝ ⊤`, real-analytic)
on $\mathbb{R}$. -/
theorem contDiff_fibFubiniEGF : ContDiff ℝ ⊤ fibFubiniEGF := by
  rw [funext fibFubiniEGF_eq]
  fun_prop

/-- The exponential generating function `lucasFubiniEGF` is smooth (`ContDiff ℝ ⊤`, real-analytic)
on $\mathbb{R}$. -/
theorem contDiff_lucasFubiniEGF : ContDiff ℝ ⊤ lucasFubiniEGF := by
  rw [funext lucasFubiniEGF_eq]
  fun_prop

private lemma iteratedDeriv_mul_exp_exp_sub_one (a : ℝ) (r : ℕ) (t : ℝ) :
    iteratedDeriv r (fun s : ℝ ↦ a * Real.exp (a * (Real.exp s - 1))) t =
      ∑ i ∈ Finset.range (r + 1),
        Real.exp ((i : ℝ) * t) * (r.stirlingSecond i : ℝ) *
          (a ^ (i + 1) * Real.exp (a * (Real.exp t - 1))) := by
  induction r generalizing t with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ, funext ih, deriv_fun_sum (fun i _ ↦ by fun_prop)]
    have hderiv_term : ∀ i : ℕ,
        deriv
          (fun s : ℝ ↦
            Real.exp ((i : ℝ) * s) * (r.stirlingSecond i : ℝ) *
              (a ^ (i + 1) * Real.exp (a * (Real.exp s - 1)))) t =
          (i : ℝ) * (r.stirlingSecond i : ℝ) * Real.exp ((i : ℝ) * t) *
              (a ^ (i + 1) * Real.exp (a * (Real.exp t - 1))) +
            (r.stirlingSecond i : ℝ) * Real.exp (((i + 1 : ℕ) : ℝ) * t) *
              (a ^ (i + 2) * Real.exp (a * (Real.exp t - 1))) := fun i ↦ by
      have hfun :
          (fun s : ℝ ↦
            Real.exp ((i : ℝ) * s) * (r.stirlingSecond i : ℝ) *
              (a ^ (i + 1) * Real.exp (a * (Real.exp s - 1)))) =
          fun s : ℝ ↦
            ((r.stirlingSecond i : ℝ) * a ^ (i + 1)) *
              Real.exp ((i : ℝ) * s + a * (Real.exp s - 1)) := by
        ext s
        rw [Real.exp_add]
        ring
      have hlin : deriv (fun s : ℝ ↦ (i : ℝ) * s + a * (Real.exp s - 1)) t =
          (i : ℝ) + a * Real.exp t :=
        ((hasDerivAt_const_mul (i : ℝ)).fun_add
          (((Real.hasDerivAt_exp t).sub_const 1).const_mul a)).deriv
      rw [hfun, deriv_const_mul _ (by fun_prop), deriv_exp (by fun_prop), hlin, Real.exp_add,
        Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.exp_add]
      ring
    simp_rw [hderiv_term]
    rw [Finset.sum_add_distrib]
    have hshift :
        ∑ i ∈ Finset.range (r + 1),
            (i : ℝ) * (r.stirlingSecond i : ℝ) * Real.exp ((i : ℝ) * t) *
              (a ^ (i + 1) * Real.exp (a * (Real.exp t - 1))) =
          ∑ i ∈ Finset.range (r + 1),
            ((i + 1 : ℕ) : ℝ) * (r.stirlingSecond (i + 1) : ℝ) *
              Real.exp (((i + 1 : ℕ) : ℝ) * t) *
              (a ^ (i + 2) * Real.exp (a * (Real.exp t - 1))) := by
      have htop :
          ((r + 1 : ℕ) : ℝ) * (r.stirlingSecond (r + 1) : ℝ) *
              Real.exp (((r + 1 : ℕ) : ℝ) * t) *
              (a ^ (r + 2) * Real.exp (a * (Real.exp t - 1))) = 0 := by
        simp [Nat.stirlingSecond_eq_zero_of_lt r.lt_succ_self]
      rw [← add_zero (∑ i ∈ Finset.range (r + 1), _), ← htop,
        ← Finset.sum_range_succ _ (r + 1), Finset.sum_range_succ']
      simp
    rw [hshift, ← Finset.sum_add_distrib, Finset.sum_range_succ' _ (r + 1)]
    simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.stirlingSecond_succ_succ]
    push_cast
    ring

private lemma sum_Icc_one_eq_sum_range_succ {r : ℕ} (hr : 1 ≤ r) (f : ℕ → ℝ) (hf0 : f 0 = 0) :
    ∑ i ∈ Finset.Icc 1 r, f i = ∑ i ∈ Finset.range (r + 1), f i := by
  have hins : insert 0 (Finset.Icc 1 r) = Finset.range (r + 1) := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_range]
    omega
  have h0 : 0 ∉ Finset.Icc 1 r := by simp
  rw [← hins, Finset.sum_insert h0, hf0, zero_add]

/-- For every $r \in \mathbb{N}$ (including $r = 0$) and $t \in \mathbb{R}$, the $r$-th iterated
derivative of `fibFubiniEGF` is given by
$$\frac{\mathrm{d}^r}{\mathrm{d}t^r} \sum_{n=0}^{\infty} \mathcal{F}_n \frac{t^n}{n!} =
  \frac{1}{\sqrt{5}} \sum_{i=0}^{r} e^{i t} \genfrac{\{}{\}}{0pt}{}{r}{i}
    \left(\varphi^{i+1} e^{\varphi (e^t - 1)} - \psi^{i+1} e^{\psi (e^t - 1)}\right).$$ -/
theorem iteratedDeriv_fibFubiniEGF_range (r : ℕ) (t : ℝ) :
    iteratedDeriv r fibFubiniEGF t =
      1 / √5 * ∑ i ∈ Finset.range (r + 1),
        Real.exp ((i : ℝ) * t) * (r.stirlingSecond i : ℝ) *
          (Real.goldenRatio ^ (i + 1) * Real.exp (Real.goldenRatio * (Real.exp t - 1)) -
            Real.goldenConj ^ (i + 1) * Real.exp (Real.goldenConj * (Real.exp t - 1))) := by
  let gφ : ℝ → ℝ := fun s ↦ Real.goldenRatio * Real.exp (Real.goldenRatio * (Real.exp s - 1))
  let gψ : ℝ → ℝ := fun s ↦ Real.goldenConj * Real.exp (Real.goldenConj * (Real.exp s - 1))
  have hfeq : fibFubiniEGF = fun s ↦ 1 / √5 * (gφ s - gψ s) := by
    ext s
    rw [fibFubiniEGF_eq]
    dsimp only [gφ, gψ]
    simp_rw [mul_comm (Real.exp s - 1)]
  rw [hfeq, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_sub (by fun_prop) (by fun_prop),
    iteratedDeriv_mul_exp_exp_sub_one, iteratedDeriv_mul_exp_exp_sub_one,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **$r$-th higher derivative of the Fibonacci-Fubini exponential generating function**: for
every $r \ge 1$ and $t \in \mathbb{R}$,
$$\frac{\mathrm{d}^r}{\mathrm{d}t^r} \sum_{n=0}^{\infty} \mathcal{F}_n \frac{t^n}{n!} =
  \frac{1}{\sqrt{5}} \sum_{i=1}^{r} e^{i t} \genfrac{\{}{\}}{0pt}{}{r}{i}
    \left(\varphi^{i+1} e^{\varphi (e^t - 1)} - \psi^{i+1} e^{\psi (e^t - 1)}\right).$$ -/
theorem iteratedDeriv_fibFubiniEGF {r : ℕ} (hr : 1 ≤ r) (t : ℝ) :
    iteratedDeriv r fibFubiniEGF t =
      1 / √5 * ∑ i ∈ Finset.Icc 1 r,
        Real.exp ((i : ℝ) * t) * (r.stirlingSecond i : ℝ) *
          (Real.goldenRatio ^ (i + 1) * Real.exp (Real.goldenRatio * (Real.exp t - 1)) -
            Real.goldenConj ^ (i + 1) * Real.exp (Real.goldenConj * (Real.exp t - 1))) := by
  rw [iteratedDeriv_fibFubiniEGF_range, sum_Icc_one_eq_sum_range_succ hr]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  simp

/-- For every $r \in \mathbb{N}$ (including $r = 0$) and $t \in \mathbb{R}$, the $r$-th iterated
derivative of `lucasFubiniEGF` is given by
$$\frac{\mathrm{d}^r}{\mathrm{d}t^r} \sum_{n=0}^{\infty} \mathcal{L}_n \frac{t^n}{n!} =
  \sum_{i=0}^{r} e^{i t} \genfrac{\{}{\}}{0pt}{}{r}{i}
    \left(\varphi^{i+1} e^{\varphi (e^t - 1)} + \psi^{i+1} e^{\psi (e^t - 1)}\right).$$ -/
theorem iteratedDeriv_lucasFubiniEGF_range (r : ℕ) (t : ℝ) :
    iteratedDeriv r lucasFubiniEGF t =
      ∑ i ∈ Finset.range (r + 1),
        Real.exp ((i : ℝ) * t) * (r.stirlingSecond i : ℝ) *
          (Real.goldenRatio ^ (i + 1) * Real.exp (Real.goldenRatio * (Real.exp t - 1)) +
            Real.goldenConj ^ (i + 1) * Real.exp (Real.goldenConj * (Real.exp t - 1))) := by
  let gφ : ℝ → ℝ := fun s ↦ Real.goldenRatio * Real.exp (Real.goldenRatio * (Real.exp s - 1))
  let gψ : ℝ → ℝ := fun s ↦ Real.goldenConj * Real.exp (Real.goldenConj * (Real.exp s - 1))
  have hfeq : lucasFubiniEGF = fun s ↦ gφ s + gψ s := by
    ext s
    rw [lucasFubiniEGF_eq]
    dsimp only [gφ, gψ]
    simp_rw [mul_comm (Real.exp s - 1)]
  rw [hfeq, iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
    iteratedDeriv_mul_exp_exp_sub_one, iteratedDeriv_mul_exp_exp_sub_one,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **$r$-th higher derivative of the Lucas-Fubini exponential generating function**: for every
$r \ge 1$ and $t \in \mathbb{R}$,
$$\frac{\mathrm{d}^r}{\mathrm{d}t^r} \sum_{n=0}^{\infty} \mathcal{L}_n \frac{t^n}{n!} =
  \sum_{i=1}^{r} e^{i t} \genfrac{\{}{\}}{0pt}{}{r}{i}
    \left(\varphi^{i+1} e^{\varphi (e^t - 1)} + \psi^{i+1} e^{\psi (e^t - 1)}\right).$$ -/
theorem iteratedDeriv_lucasFubiniEGF {r : ℕ} (hr : 1 ≤ r) (t : ℝ) :
    iteratedDeriv r lucasFubiniEGF t =
      ∑ i ∈ Finset.Icc 1 r,
        Real.exp ((i : ℝ) * t) * (r.stirlingSecond i : ℝ) *
          (Real.goldenRatio ^ (i + 1) * Real.exp (Real.goldenRatio * (Real.exp t - 1)) +
            Real.goldenConj ^ (i + 1) * Real.exp (Real.goldenConj * (Real.exp t - 1))) := by
  rw [iteratedDeriv_lucasFubiniEGF_range, sum_Icc_one_eq_sum_range_succ hr]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  simp

/-- Evaluating the $r$-th iterated derivative of `fibFubiniEGF` at $t = 0$ recovers the $r$-th
Fibonacci-Fubini number $\mathcal{F}_r$. -/
@[simp]
theorem iteratedDeriv_fibFubiniEGF_zero (r : ℕ) :
    iteratedDeriv r fibFubiniEGF 0 = (fibFubini r : ℝ) := by
  rw [iteratedDeriv_fibFubiniEGF_range, Finset.mul_sum, fibFubini_eq_sum_fib_mul_stirlingSecond,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_zero, Real.exp_zero, sub_self, mul_zero, mul_zero, Real.exp_zero, mul_one, mul_one,
    one_mul, Nat.cast_mul, Real.coe_fib_eq]
  ring

/-- Evaluating the $r$-th iterated derivative of `lucasFubiniEGF` at $t = 0$ recovers the $r$-th
Lucas-Fubini number $\mathcal{L}_r$. -/
@[simp]
theorem iteratedDeriv_lucasFubiniEGF_zero (r : ℕ) :
    iteratedDeriv r lucasFubiniEGF 0 = (lucasFubini r : ℝ) := by
  rw [iteratedDeriv_lucasFubiniEGF_range, lucasFubini_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_zero, Real.exp_zero, sub_self, mul_zero, mul_zero, Real.exp_zero, mul_one, mul_one,
    one_mul, Nat.cast_mul, coe_lucas_eq]
  ring

end HigherDerivatives

end Papers.arxiv_2407_04409
