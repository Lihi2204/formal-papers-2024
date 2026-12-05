module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ende Pan, Ce Xu, "General Mneimneh-type
   Binomial Sum involving Harmonic Numbers", arXiv:2403.04107, https://arxiv.org/abs/2403.04107.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04107.Defs
public import Papers.arxiv_2403_04107.IntegralsAndSums

/-!
# Source Discrepancies and Repaired Statements

Formal counterexamples and repaired statements for the verified source discrepancies in
`main.tex` (`arXiv:2403.04107`, dated `2024-03-06`):

1. **Lower index at $k = 0$ in the Stirling logarithmic power series (`main.tex:291`)**:
   the formula $\log^k(1 - x) = (-1)^k k! \sum_{n=1}^\infty s(n, k) x^n / n!$ omits $n = 0$ and
   therefore fails at $k = 0$ ($1 \ne 0$). We prove the $k = 0$ partial-sum convergence disproof
   at the non-degenerate interior point $x = 1/2$ (`not_tendsto_sum_stirlingFirst_log_pow_zero`,
   yielding `not_hasSum_stirlingFirst_log_pow_zero` as an immediate consequence) and the corrected
   $n = 0$-inclusive series (`hasSum_stirlingFirst_log_pow_from_zero` on $|x| < 1$, pairing with
   `tendsto_sum_stirlingFirst_log_pow_from_zero` on the full stated interval $x \in [-1, 1)$ in
   `IntegralsAndSums.lean`).
2. **Typographical variable `x^n` instead of `z^n` in `\eqref{equ-log-m-1-x}` (`main.tex:467`)**:
   the printed identity writes $x^n \log(1 - z)$ inside the formula for
   $\int_0^z t^{n-1} \log(1 - t)\,dt$. We commit a counterexample at $x = 1, y = 1, z = 1/2, n = 1$
   satisfying all Section 4 standing hypotheses $x / (x + y) > 0$ and $z < 1$
   (`not_integral_pow_mul_log_one_sub_printed_var`).
3. **Exponent typo in Genčev's sum `\eqref{equ-exp-z}` (`main.tex:227, 516`)**:
   the source prints $p^k (1 - p)^k$ on the left-hand side instead of $p^k (1 - p)^{n - k}$.
   We prove counterexamples in the unit interval $p \in (0, 1)$ at $n = 2, r = 1, p = 1/2, z = 1$
   (`not_genchev_printed_exp`), together with $n = 1, r = 1, p = 2, z = 1$
   (`not_genchev_printed_exp_p_two`).

## Main declarations

- `Papers.arxiv_2403_04107.not_tendsto_sum_stirlingFirst_log_pow_zero`,
  `Papers.arxiv_2403_04107.not_hasSum_stirlingFirst_log_pow_zero`,
  `Papers.arxiv_2403_04107.hasSum_stirlingFirst_log_pow_from_zero`: `main.tex:291` disproofs
  and repair (alongside `tendsto_sum_stirlingFirst_log_pow_from_zero` on $[-1, 1)$ in
  `IntegralsAndSums.lean`).
- `Papers.arxiv_2403_04107.not_integral_pow_mul_log_one_sub_printed_var`: `main.tex:467`
  disproof under Section 4's standing hypotheses.
- `Papers.arxiv_2403_04107.not_genchev_printed_exp`,
  `Papers.arxiv_2403_04107.not_genchev_printed_exp_p_two`: `main.tex:227, 516` disproofs.

## Source correspondence

Corresponds to `main.tex` lines 227, 291, 467, and 516.

## Formalization Notes

Items 1–3 above are formalized here with explicit counterexamples and paired with the repaired
statements in `Defs.lean`, `IntegralsAndSums.lean`, `PolylogMneimneh.lean`, and
`HigherOrderMneimneh.lean`.
-/

public section

namespace Papers.arxiv_2403_04107

open scoped Topology

/-! ### `k = 0` Lower Index in the Stirling Generating Series -/

/-- Disproof of ordered partial-sum convergence for the $n \ge 1$-indexed series
$(-1)^k k! \sum_{n=1}^\infty s(n, k) x^n / n! = \log^k(1 - x)$ at $k = 0$ and the non-degenerate
interior point $x = 1/2 \in [-1, 1)$ (where $\log(1 - 1/2) = -\log 2 \ne 0$, avoiding $0^0$):
every partial sum is $0$ since $s(n, 0) = 0$ for $n \ge 1$, whereas $\log^0(1 - 1/2) = 1$. -/
theorem not_tendsto_sum_stirlingFirst_log_pow_zero :
    (1 / 2 : ℝ) ∈ Set.Ico (-1 : ℝ) 1 ∧ Real.log (1 - (1 / 2 : ℝ)) ≠ 0 ∧
      ¬ Filter.Tendsto
        (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ 0 * ((0 : ℕ).factorial : ℝ) *
          ((Nat.stirlingFirst n 0 : ℝ) * (1 / 2 : ℝ) ^ n / (n.factorial : ℝ)))
        Filter.atTop (𝓝 (Real.log (1 - (1 / 2 : ℝ)) ^ 0)) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · have hlog : Real.log (1 - (1 / 2 : ℝ)) = Real.log (1 / 2 : ℝ) := by norm_num
    rw [hlog]
    exact (Real.log_neg (by norm_num) (by norm_num)).ne
  · have hzero :
        (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ 0 * ((0 : ℕ).factorial : ℝ) *
          ((Nat.stirlingFirst n 0 : ℝ) * (1 / 2 : ℝ) ^ n / (n.factorial : ℝ))) =
          fun _ ↦ 0 := by
      ext N
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
      simp
    rw [hzero, pow_zero]
    intro h
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds h
    norm_num at h01

/-- Disproof of unconditional `HasSum` for the $n \ge 1$-indexed series at $k = 0$ and the
non-degenerate interior point $x = 1/2 \in (-1, 1)$. -/
theorem not_hasSum_stirlingFirst_log_pow_zero :
    ¬ HasSum
      (fun n : ℕ ↦ (-1 : ℝ) ^ 0 * ((0 : ℕ).factorial : ℝ) *
        ((Nat.stirlingFirst (n + 1) 0 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) /
          ((n + 1).factorial : ℝ)))
      (Real.log (1 - (1 / 2 : ℝ)) ^ 0) := by
  intro h
  have ht := h.tendsto_sum_nat
  apply not_tendsto_sum_stirlingFirst_log_pow_zero.2.2
  refine ht.congr fun N ↦ ?_
  refine Finset.sum_bij (fun m _ ↦ m + 1)
    (fun m hm ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos m, Finset.mem_range.mp hm⟩)
    (fun _ _ _ _ h ↦ Nat.succ.inj h)
    (fun n hn ↦ ⟨n - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hn; omega),
      Nat.sub_add_cancel (Finset.mem_Icc.mp hn).1⟩)
    fun _ _ ↦ rfl

/-- Corrected logarithmic-power generating series starting at $n = 0$, valid as an unconditional
`HasSum` for all $k \in \mathbb{N}$ and $x \in (-1, 1)$ (see
`tendsto_sum_stirlingFirst_log_pow_from_zero` in `IntegralsAndSums.lean` for ordered partial-sum
convergence on the full stated interval $x \in [-1, 1)$):
$(-1)^k k! \sum_{n=0}^\infty s(n, k) \frac{x^n}{n!} = \log^k(1 - x)$. -/
theorem hasSum_stirlingFirst_log_pow_from_zero (k : ℕ) {x : ℝ} (hx : |x| < 1) :
    HasSum
      (fun n : ℕ ↦ (-1 : ℝ) ^ k * (k.factorial : ℝ) *
        ((Nat.stirlingFirst n k : ℝ) * x ^ n / (n.factorial : ℝ)))
      (Real.log (1 - x) ^ k) := by
  cases k with
  | zero =>
    have h0 :
        (fun n : ℕ ↦ (-1 : ℝ) ^ 0 * ((0 : ℕ).factorial : ℝ) *
          ((Nat.stirlingFirst n 0 : ℝ) * x ^ n / (n.factorial : ℝ))) =
          fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0 := by
      ext n
      cases n with
      | zero => simp
      | succ n => simp
    rw [h0, pow_zero]
    exact hasSum_ite_eq 0 (1 : ℝ)
  | succ k =>
    have h1 :
        HasSum
          (fun n : ℕ ↦ (-1 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) *
            ((Nat.stirlingFirst (n + 1) (k + 1) : ℝ) * x ^ (n + 1) /
              ((n + 1).factorial : ℝ)))
          (Real.log (1 - x) ^ (k + 1)) :=
      hasSum_stirlingFirst_log_pow (Nat.succ_pos k) hx
    have h0 :
        (-1 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) *
          ((Nat.stirlingFirst 0 (k + 1) : ℝ) * x ^ 0 /
            ((0 : ℕ).factorial : ℝ)) = 0 := by
      simp
    have hsub :
        Real.log (1 - x) ^ (k + 1) =
          Real.log (1 - x) ^ (k + 1) -
            ∑ i ∈ Finset.range 1,
              (-1 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) *
                ((Nat.stirlingFirst i (k + 1) : ℝ) * x ^ i / (i.factorial : ℝ)) := by
      rw [Finset.sum_range_one, h0, sub_zero]
    rw [hsub] at h1
    exact (hasSum_nat_add_iff' 1).mp h1

/-! ### Variable Typo in the Logarithmic Integral Formula -/

/-- Counterexample to the formula writing $x^n \log(1 - z)$ in place of $z^n \log(1 - z)$ for
$\int_0^z t^{n-1} \log(1 - t)\,dt$ under the hypotheses $x / (x + y) > 0$ and $z < 1$: at
$x = 1, y = 1, z = 1/2, n = 1$, we have $x / (x + y) = 1/2 > 0$ and $z = 1/2 < 1$, yet
$\int_0^{1/2} \log(1 - t)\,dt = -\frac{1}{2}\log(1/2) - \frac{1}{2} \ne -\frac{1}{2}$. -/
theorem not_integral_pow_mul_log_one_sub_printed_var :
    (0 : ℝ) < (1 : ℝ) / ((1 : ℝ) + 1) ∧ (1 / 2 : ℝ) < 1 ∧
      ∫ t in (0 : ℝ)..(1 / 2 : ℝ), t ^ (1 - 1) * Real.log (1 - t) ≠
        (1 / (1 : ℝ)) *
          ((1 : ℝ) ^ 1 * Real.log (1 - (1 / 2 : ℝ)) -
            (∑ j ∈ Finset.Icc (1 : ℕ) 1, (1 / 2 : ℝ) ^ j / (j : ℝ)) -
            Real.log (1 - (1 / 2 : ℝ))) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have hval :
      ∫ t in (0 : ℝ)..(1 / 2 : ℝ), t ^ (1 - 1) * Real.log (1 - t) =
        ((1 / 2 : ℝ) - 1) * Real.log (1 - (1 / 2 : ℝ)) - (1 / 2 : ℝ) := by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 2 : ℝ),
        HasDerivAt (fun s : ℝ ↦ (s - 1) * Real.log (1 - s) - s)
          (t ^ (1 - 1) * Real.log (1 - t)) t := by
      intro t ht
      have ht_le : t ≤ 1 / 2 := (Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2) ▸ ht).2
      have ht1 : 1 - t ≠ 0 := by linarith
      have h1 : HasDerivAt (fun s : ℝ ↦ s - 1) 1 t := (hasDerivAt_id t).sub_const 1
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) (-1 / (1 - t)) t := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_id t).const_sub 1).log ht1
      have h3 := (h1.mul h2).sub (hasDerivAt_id t)
      refine h3.congr_deriv ?_
      simp only [Nat.sub_self, pow_zero, one_mul]
      field_simp [ht1]
      ring
    have hint0 : IntervalIntegrable
        (fun t : ℝ ↦ t ^ (1 - 1) * Real.log (1 - t)) MeasureTheory.volume 0 (1 / 2) := by
      simp only [Nat.sub_self, pow_zero, one_mul]
      refine ContinuousOn.intervalIntegrable ?_
      refine (continuousOn_const.sub continuousOn_id).log fun t ht ↦ ?_
      have ht_le : t ≤ 1 / 2 := (Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2) ▸ ht).2
      change 1 - t ≠ 0
      linarith
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint0]
    norm_num
  rw [hval]
  simp only [div_one, pow_one, one_mul, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one]
  intro heq
  have hlog : Real.log (1 - (1 / 2 : ℝ)) = 0 := by linarith
  have hlog' : Real.log (1 / 2 : ℝ) = 0 := by
    calc Real.log (1 / 2 : ℝ) = Real.log (1 - (1 / 2 : ℝ)) := by norm_num
      _ = 0 := hlog
  exact (Real.log_neg (by norm_num) (by norm_num)).ne hlog'

/-! ### Exponent Typo $p^k (1 - p)^k$ in Genčev's Formula -/

/-- Counterexample in $p \in (0, 1)$ to the weight factor $p^k (1 - p)^k$ in place of
$p^k (1 - p)^{n - k}$: at $n = 2, r = 1, p = 1/2, z = 1$, the $p^k (1 - p)^k$-weighted sum
evaluates to $19 / 32$ whereas the right-hand side evaluates to $7 / 8$. -/
theorem not_genchev_printed_exp :
    ∑ k ∈ Finset.range (2 + 1),
        ((2 : ℕ).choose k : ℝ) * (∑ j ∈ Finset.Icc (1 : ℕ) k, (1 : ℝ) ^ j / (j : ℝ) ^ 1) *
          (1 / 2 : ℝ) ^ k * (1 - (1 / 2 : ℝ)) ^ k ≠
      ∑ n₁ ∈ Finset.Icc (1 : ℕ) 2,
        (1 - (1 / 2 : ℝ)) ^ n₁ * ((1 + (1 : ℝ) * (1 / 2 : ℝ) / (1 - (1 / 2 : ℝ))) ^ n₁ - 1) /
          (n₁ : ℝ) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
  simp only [pow_one, one_pow, Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self,
    Finset.sum_singleton]
  norm_num

/-- Counterexample at $n = 1, r = 1, p = 2, z = 1$ to the weight factor $p^k (1 - p)^k$ in place
of $p^k (1 - p)^{n - k}$, giving $-2 \ne 2$. -/
theorem not_genchev_printed_exp_p_two :
    ∑ k ∈ Finset.range (1 + 1),
        ((1 : ℕ).choose k : ℝ) * (∑ j ∈ Finset.Icc (1 : ℕ) k, (1 : ℝ) ^ j / (j : ℝ) ^ 1) *
          (2 : ℝ) ^ k * (1 - (2 : ℝ)) ^ k ≠
      ∑ n₁ ∈ Finset.Icc (1 : ℕ) 1,
        (1 - (2 : ℝ)) ^ n₁ * ((1 + (1 : ℝ) * (2 : ℝ) / (1 - (2 : ℝ))) ^ n₁ - 1) /
          (n₁ : ℝ) := by
  simp [Finset.sum_range_succ]
  norm_num

end Papers.arxiv_2403_04107

end
