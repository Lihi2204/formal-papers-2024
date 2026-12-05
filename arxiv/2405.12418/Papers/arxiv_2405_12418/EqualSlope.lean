module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moumanti Podder and Anish Sarkar,
   "Learning models on rooted regular trees with majority update policy: convergence and phase
   transition", arXiv:2405.12418 (v1), https://arxiv.org/abs/2405.12418v1. Original paper copyright
   (c) 2024 Moumanti Podder and Anish Sarkar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2405_12418.RussoKernel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.IntermediateValue

/-!
# Equal-Success Midpoint-Slope Monotonicity and Unique Threshold $p(m)$

Formalization under standard Lean axioms of Section 4 (lines 527–538 and 662–675) of
`arXiv:2405.12418v1`: repaired midpoint-slope expansion of $g_m$ and unhalved constant-term
counterexample, strict monotonicity and continuity of $p \mapsto g'_m(1/2)$ (Theorem 4.4),
endpoint evaluations at $p = 0, 1$ and odd/even ratios, and existence and uniqueness of the
phase-transition threshold $p(m) \in (0, 1)$ for $m \ge 3$.

## Main declarations

- Midpoint slope and constant-term counterexample:
  `deriv_majorityPoly_equal_half_eq`, `deriv_majorityPoly_equal_half_zero`,
  `deriv_majorityPoly_equal_half_one`, `deriv_majorityPoly_equal_half_two_one`,
  `deriv_majorityPoly_equal_half_three_one`, `deriv_majorityPoly_equal_half_ne_unhalved`.
- Theorem 4.4, endpoint ratios, and threshold $p(m)$:
  `midpointSlopePoly`, `midpointSlopePoly_def`, `midpointSlopePoly_coe`,
  `midpointSlopePoly_eq_folded`, `hasDerivAt_midpointSlopePoly`, `continuous_midpointSlopePoly`,
  `strictMonoOn_midpointSlopePoly`, `strictMono_deriv_majorityPoly_equal_half`,
  `strictMonoOn_deriv_majorityPoly_equal_half_Ioo`, `continuous_deriv_majorityPoly_equal_half`,
  `deriv_majorityPoly_equal_half_one_odd_ratio`, `deriv_majorityPoly_equal_half_one_even_ratio`,
  `one_lt_deriv_majorityPoly_equal_half_one`, `existsUnique_equalThreshold`, `equalThreshold`,
  `equalThreshold_def`, `deriv_majorityPoly_equal_half_at_threshold`,
  `eq_equalThreshold_of_deriv_eq_one`, `equalThreshold_pos`, `equalThreshold_lt_one`,
  `equalThreshold_coe_mem_Ioo`, `deriv_majorityPoly_equal_half_le_one_iff`,
  `one_lt_deriv_majorityPoly_equal_half_iff`.

## Source correspondence

- `Fourth_draft.tex` (`arXiv:2405.12418v1`):
  - `\eqref{g'_{m}(1/2)}` (line 536): `deriv_majorityPoly_equal_half_eq`,
    `deriv_majorityPoly_equal_half_ne_unhalved`.
  - `\label{thm:g'_{m}(1/2)_increasing}` and endpoint ratios (lines 528–538, 662–675):
    `midpointSlopePoly`, `strictMonoOn_midpointSlopePoly`,
    `strictMono_deriv_majorityPoly_equal_half`, `strictMonoOn_deriv_majorityPoly_equal_half_Ioo`,
    `continuous_deriv_majorityPoly_equal_half`, `deriv_majorityPoly_equal_half_zero`,
    `deriv_majorityPoly_equal_half_one`, `deriv_majorityPoly_equal_half_two_one`,
    `deriv_majorityPoly_equal_half_three_one`, `deriv_majorityPoly_equal_half_one_odd_ratio`,
    `deriv_majorityPoly_equal_half_one_even_ratio`, `one_lt_deriv_majorityPoly_equal_half_one`,
    `existsUnique_equalThreshold`, `equalThreshold`, `equalThreshold_coe_mem_Ioo`,
    `deriv_majorityPoly_equal_half_le_one_iff`, `one_lt_deriv_majorityPoly_equal_half_iff`.

## Formalization Notes

- `Fourth_draft.tex`, `\eqref{g'_{m}(1/2)}` and displays at lines 664, 674 (`arXiv:2405.12418v1`,
  lines 536, 664, 674): In factoring out $\frac{m}{2^{m-2}}$, the final central binomial constant
  term $\frac{m}{2^{m-1}}\binom{m-1}{\lfloor (m-1)/2 \rfloor}$ was mistakenly placed inside the
  bracket scaled by $\frac{m}{2^{m-2}}$, doubling it
  (`deriv_majorityPoly_equal_half_ne_unhalved`).
  In particular, at $p = 1$ the true midpoint slopes for $m = 2, 3$ are $1, 3/2$
  (`deriv_majorityPoly_equal_half_two_one`, `deriv_majorityPoly_equal_half_three_one`) rather than
  $2, 3$, so $g'_m(1/2)|_{p=1} > 1$ holds for $m \ge 3$ rather than $m \ge 2$ (for $m = 2$,
  $g'_2(1/2)|_{p=1} = 1$ and there is no threshold $p(2) \in (0, 1)$).
-/

@[expose] public section

namespace Papers.arxiv_2405_12418

open Filter ProbabilityTheory Set
open scoped BigOperators Topology unitInterval

/-! ### 1. Midpoint-Slope Formula and Constant-Term Erratum -/

private lemma choose_diff_eq_factorial {m ℓ : ℕ} (hm : 2 ≤ m) (hℓ : ℓ ≤ m - 1) :
    (if ℓ = 0 then -(1 : ℝ)
     else ((m - 1).choose (ℓ - 1) : ℝ) - ((m - 1).choose ℓ : ℝ)) =
      (((m - 1).factorial : ℝ) * (2 * (ℓ : ℝ) - (m : ℝ))) /
        ((ℓ.factorial : ℝ) * ((m - ℓ).factorial : ℝ)) := by
  cases ℓ with
  | zero =>
    have hm0 : 0 < m := by omega
    have hfac : (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
      exact_mod_cast (Nat.mul_factorial_pred hm0.ne').symm
    simp only [↓reduceIte, Nat.cast_zero, mul_zero, zero_sub, Nat.sub_zero, Nat.factorial_zero,
      Nat.cast_one, one_mul, hfac]
    field_simp [Nat.cast_ne_zero.mpr hm0.ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hfac1 : (m - 1 - k).factorial * (k.factorial * (m - 1).choose k) =
        (m - 1).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (n := m - 1) (k := k) (by omega); linarith
    have hfac2 : (m - 1 - (k + 1)).factorial * ((k + 1).factorial * (m - 1).choose (k + 1)) =
        (m - 1).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (n := m - 1) (k := k + 1) hℓ; linarith
    have hk_fac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ k
    have hmk_fac : ((m - (k + 1)).factorial : ℝ) =
        ((m - 1 - k : ℕ) : ℝ) * ((m - 1 - (k + 1)).factorial : ℝ) := by
      rw [show m - (k + 1) = m - 1 - k by omega, show m - 1 - (k + 1) = m - 1 - k - 1 by omega]
      exact_mod_cast (Nat.mul_factorial_pred (by omega : m - 1 - k ≠ 0)).symm
    have heq1 : (((k + 1).factorial : ℝ) * ((m - (k + 1)).factorial : ℝ)) *
        ((m - 1).choose k : ℝ) = ((k + 1 : ℕ) : ℝ) * ((m - 1).factorial : ℝ) := by
      rw [hk_fac, show m - (k + 1) = m - 1 - k by omega]
      have h1 : ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) * ((m - 1 - k).factorial : ℝ) *
          ((m - 1).choose k : ℝ) = ((k + 1 : ℕ) : ℝ) *
            (((m - 1 - k).factorial * (k.factorial * (m - 1).choose k) : ℕ) : ℝ) := by
        push_cast; ring
      rw [h1, hfac1]
    have heq2 : (((k + 1).factorial : ℝ) * ((m - (k + 1)).factorial : ℝ)) *
        ((m - 1).choose (k + 1) : ℝ) =
        ((m - 1 - k : ℕ) : ℝ) * ((m - 1).factorial : ℝ) := by
      rw [hmk_fac]
      have h2 : ((k + 1).factorial : ℝ) *
          (((m - 1 - k : ℕ) : ℝ) * ((m - 1 - (k + 1)).factorial : ℝ)) *
          ((m - 1).choose (k + 1) : ℝ) = ((m - 1 - k : ℕ) : ℝ) *
            (((m - 1 - (k + 1)).factorial *
              ((k + 1).factorial * (m - 1).choose (k + 1)) : ℕ) : ℝ) := by
        push_cast; ring
      rw [h2, hfac2]
    have hden : ((k + 1).factorial : ℝ) * ((m - (k + 1)).factorial : ℝ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    have hcast : ((m - 1 - k : ℕ) : ℝ) = (m : ℝ) - 1 - (k : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    apply (eq_div_iff hden).mpr
    rw [mul_comm, mul_sub, heq1, heq2, hcast]; push_cast; ring

private lemma sum_by_parts_choose (m : ℕ) (f : ℕ → ℝ) :
    ∀ K : ℕ, 1 ≤ K →
      (∑ ℓ ∈ Finset.range K, (f (ℓ + 1) - f ℓ) * ((m - 1).choose ℓ : ℝ)) =
        ((m - 1).choose (K - 1) : ℝ) * f K +
          ∑ ℓ ∈ Finset.range K,
            (if ℓ = 0 then -(1 : ℝ)
             else ((m - 1).choose (ℓ - 1) : ℝ) - ((m - 1).choose ℓ : ℝ)) * f ℓ := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base =>
    simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_self, Nat.choose_zero_right,
      Nat.cast_one, mul_one, one_mul, ↓reduceIte, zero_add]; ring
  | succ k hk ih =>
    have hk0 : k ≠ 0 := by omega
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    simp only [hk0, ↓reduceIte, Nat.add_sub_cancel]; ring

private lemma reflect_diff_sum {M n : ℕ} (hM : n < M) (f : ℕ → ℝ)
    (hsymm : ∀ k ≤ M, f (M - k) = 1 - f k) :
    (∑ x ∈ Finset.range n,
      (f (M - n + x + 1) - f (M - n + x)) * (((M - 1).choose (M - n + x)) : ℝ)) =
    ∑ ℓ ∈ Finset.range n, (f (ℓ + 1) - f ℓ) * (((M - 1).choose ℓ) : ℝ) := by
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  rw [Finset.mem_range] at hℓ
  have hch : (M - 1).choose (M - n + (n - 1 - ℓ)) = (M - 1).choose ℓ := by
    rw [← Nat.choose_symm (by omega)]; congr 1; omega
  rw [hch, show M - n + (n - 1 - ℓ) + 1 = M - ℓ by omega,
    show M - n + (n - 1 - ℓ) = M - (ℓ + 1) by omega, hsymm ℓ (by omega), hsymm (ℓ + 1) (by omega)]
  ring

private lemma folded_slope_sum {m : ℕ} (hm : 2 ≤ m) (f : ℕ → ℝ)
    (hsymm : ∀ k ≤ m, f (m - k) = 1 - f k) :
    ((m : ℝ) / 2 ^ (m - 1)) *
        ∑ ℓ ∈ Finset.range m, (f (ℓ + 1) - f ℓ) * ((m - 1).choose ℓ : ℝ) =
      ((m : ℝ) / 2 ^ (m - 2)) *
        ∑ ℓ ∈ Finset.range ((m - 1) / 2 + 1),
          (((m - 1).factorial : ℝ) * (2 * (ℓ : ℝ) - (m : ℝ)) * f ℓ) /
            ((ℓ.factorial : ℝ) * ((m - ℓ).factorial : ℝ)) +
      ((m : ℝ) / 2 ^ (m - 1)) * (((m - 1).choose ((m - 1) / 2)) : ℝ) := by
  have hsum_eq :
      (∑ ℓ ∈ Finset.range m, (f (ℓ + 1) - f ℓ) * ((m - 1).choose ℓ : ℝ)) =
      2 * ∑ ℓ ∈ Finset.range ((m - 1) / 2 + 1),
          (if ℓ = 0 then -(1 : ℝ)
           else ((m - 1).choose (ℓ - 1) : ℝ) - ((m - 1).choose ℓ : ℝ)) * f ℓ +
        (((m - 1).choose ((m - 1) / 2)) : ℝ) := by
    rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
    · have hn : 1 ≤ n := by omega
      rw [show (2 * n - 1) / 2 + 1 = n by omega, show (2 * n - 1) / 2 = n - 1 by omega,
        show 2 * n = n + n by omega, Finset.sum_range_add]
      have href := reflect_diff_sum (M := n + n) (n := n) (by omega) f
        (by simpa [show 2 * n = n + n by omega] using hsymm)
      simp only [Nat.add_sub_cancel_left] at href
      rw [href, ← two_mul, sum_by_parts_choose (n + n) f n hn]
      have hhalf : f n = 1 / 2 := by
        have h := hsymm n (by omega); rw [show 2 * n - n = n by omega] at h; linarith
      rw [hhalf]; ring
    · have hn : 1 ≤ n := by omega
      rw [show (2 * n + 1 - 1) / 2 = n by omega, show 2 * n + 1 = (n + 1) + n by omega,
        Finset.sum_range_add, Finset.sum_range_succ]
      have href := reflect_diff_sum (M := (n + 1) + n) (n := n) (by omega) f
        (by simpa [show 2 * n + 1 = (n + 1) + n by omega] using hsymm)
      simp only [Nat.add_sub_cancel] at href
      rw [href, add_comm _ ((f (n + 1) - _) * _), add_assoc, ← two_mul,
        sum_by_parts_choose ((n + 1) + n) f n hn]
      have hsym : f (n + 1) = 1 - f n := by
        have h := hsymm n (by omega); rwa [show 2 * n + 1 - n = n + 1 by omega] at h
      rw [hsym, Finset.sum_range_succ]; simp only [show n ≠ 0 by omega, ↓reduceIte]; ring
  have hterm :
      (∑ ℓ ∈ Finset.range ((m - 1) / 2 + 1),
        (if ℓ = 0 then -(1 : ℝ)
         else ((m - 1).choose (ℓ - 1) : ℝ) - ((m - 1).choose ℓ : ℝ)) * f ℓ) =
      ∑ ℓ ∈ Finset.range ((m - 1) / 2 + 1),
        (((m - 1).factorial : ℝ) * (2 * (ℓ : ℝ) - (m : ℝ)) * f ℓ) /
          ((ℓ.factorial : ℝ) * ((m - ℓ).factorial : ℝ)) :=
    Finset.sum_congr rfl fun ℓ hℓ ↦ by
      rw [Finset.mem_range] at hℓ; rw [choose_diff_eq_factorial hm (by omega)]; ring
  rw [hsum_eq, hterm, mul_add, mul_comm 2, ← mul_assoc,
    show (2 : ℝ) ^ (m - 1) = 2 * (2 : ℝ) ^ (m - 2) by
      rw [show m - 1 = (m - 2) + 1 by omega, pow_succ']]
  field_simp [pow_ne_zero (m - 2) two_ne_zero]

private lemma deriv_majorityPoly_equal_half_raw (m : ℕ) (p : unitInterval) :
    deriv (majorityPoly m p p) (1 / 2) =
      ((m : ℝ) / 2 ^ (m - 1)) *
        ∑ ℓ ∈ Finset.range m,
          (majorityKernel m p p (ℓ + 1) - majorityKernel m p p ℓ) *
            ((m - 1).choose ℓ : ℝ) := by
  rw [deriv_majorityPoly]
  cases m with
  | zero => simp
  | succ n =>
    rw [Nat.add_sub_cancel, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hℓ
    have hpow : ((1 / 2 : ℝ) ^ ℓ) * (1 - (1 / 2 : ℝ)) ^ (n - ℓ) = (2 ^ n : ℝ)⁻¹ := by
      have hhalf : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
      rw [hhalf, ← pow_add, Nat.add_sub_of_le hℓ, one_div, inv_pow]
    calc
      ((n + 1 : ℕ) : ℝ) *
          ((majorityKernel (n + 1) p p (ℓ + 1) - majorityKernel (n + 1) p p ℓ) *
            ((n.choose ℓ : ℝ)) * (1 / 2 : ℝ) ^ ℓ * (1 - (1 / 2 : ℝ)) ^ (n - ℓ))
        = ((n + 1 : ℕ) : ℝ) *
            ((majorityKernel (n + 1) p p (ℓ + 1) - majorityKernel (n + 1) p p ℓ) *
              (n.choose ℓ : ℝ)) * (((1 / 2 : ℝ) ^ ℓ) * (1 - (1 / 2 : ℝ)) ^ (n - ℓ)) := by ring
      _ = ((n + 1 : ℕ) : ℝ) / (2 ^ n : ℝ) *
            ((majorityKernel (n + 1) p p (ℓ + 1) - majorityKernel (n + 1) p p ℓ) *
              (n.choose ℓ : ℝ)) := by rw [hpow, div_eq_mul_inv]; ring

/-- Folded midpoint-slope formula for $m \ge 2$ under equal success probabilities:
$g'_m(1/2) = \frac{m}{2^{m-2}} \sum_{\ell=0}^{\lfloor (m-1)/2 \rfloor}
\frac{(m-1)! (2\ell - m)}{\ell!(m - \ell)!} f_m(\ell) +
\frac{m}{2^{m-1}} \binom{m-1}{\lfloor (m-1)/2 \rfloor}$. -/
theorem deriv_majorityPoly_equal_half_eq {m : ℕ} (hm : 2 ≤ m) (p : unitInterval) :
    deriv (majorityPoly m p p) (1 / 2) =
      ((m : ℝ) / 2 ^ (m - 2)) *
        ∑ ℓ ∈ Finset.range ((m - 1) / 2 + 1),
          (((m - 1).factorial : ℝ) * (2 * (ℓ : ℝ) - (m : ℝ)) * majorityKernel m p p ℓ) /
            ((ℓ.factorial : ℝ) * ((m - ℓ).factorial : ℝ)) +
      ((m : ℝ) / 2 ^ (m - 1)) * (((m - 1).choose ((m - 1) / 2)) : ℝ) := by
  rw [deriv_majorityPoly_equal_half_raw]
  exact folded_slope_sum hm (majorityKernel m p p) fun k hk ↦ majorityKernel_symm p hk

/-- At $p = 0$, $g_m$ is identically $1 / 2$, so $g'_m(1 / 2) = 0$. -/
theorem deriv_majorityPoly_equal_half_zero (m : ℕ) :
    deriv (majorityPoly m 0 0) (1 / 2) = 0 := by
  have hfun : majorityPoly m 0 0 = fun _ ↦ (1 / 2 : ℝ) := funext (majorityPoly_zero_zero m)
  rw [hfun]; exact deriv_const (1 / 2) (1 / 2)

/-- At $p = 1$ with $1 \le m$,
$g'_m(1/2) = \frac{m}{2^{m-1}}\binom{m-1}{\lfloor (m-1)/2 \rfloor}$. -/
theorem deriv_majorityPoly_equal_half_one {m : ℕ} (hm : 1 ≤ m) :
    deriv (majorityPoly m 1 1) (1 / 2) =
      ((m : ℝ) / 2 ^ (m - 1)) * (((m - 1).choose ((m - 1) / 2)) : ℝ) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · rw [deriv_majorityPoly_equal_half_raw]; simp
  · rw [deriv_majorityPoly_equal_half_eq hm2]
    have hzero :
        (∑ ℓ ∈ Finset.range ((m - 1) / 2 + 1),
          (((m - 1).factorial : ℝ) * (2 * (ℓ : ℝ) - (m : ℝ)) * majorityKernel m 1 1 ℓ) /
            ((ℓ.factorial : ℝ) * ((m - ℓ).factorial : ℝ))) = 0 := by
      refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
      rw [Finset.mem_range] at hℓ
      have hlt : ℓ < m - ℓ := by omega
      simp [majorityKernel_one_one, majorityTieWeight_of_gt hlt]
    rw [hzero, mul_zero, zero_add]

/-- Concrete midpoint-slope evaluation at $p = 1$ for $m = 2$: $g'_2(1/2) = 1$. -/
theorem deriv_majorityPoly_equal_half_two_one :
    deriv (majorityPoly 2 1 1) (1 / 2) = 1 := by
  rw [deriv_majorityPoly_equal_half_one (by decide)]; norm_num

/-- Concrete midpoint-slope evaluation at $p = 1$ for $m = 3$: $g'_3(1/2) = 3 / 2$. -/
theorem deriv_majorityPoly_equal_half_three_one :
    deriv (majorityPoly 3 1 1) (1 / 2) = 3 / 2 := by
  rw [deriv_majorityPoly_equal_half_one (by decide)]; norm_num [Nat.choose]

/-- At $p = 1$ for every $m \ge 2$, the unhalved constant term
$\frac{m}{2^{m-2}}\binom{m-1}{\lfloor (m-1)/2 \rfloor}$ equals twice the true slope $g'_m(1/2)$
and therefore differs from $g'_m(1/2)$. -/
theorem deriv_majorityPoly_equal_half_ne_unhalved {m : ℕ} (hm : 2 ≤ m) :
    ((m : ℝ) / 2 ^ (m - 2)) * (((m - 1).choose ((m - 1) / 2)) : ℝ) =
      2 * deriv (majorityPoly m 1 1) (1 / 2) ∧
    ((m : ℝ) / 2 ^ (m - 2)) * (((m - 1).choose ((m - 1) / 2)) : ℝ) ≠
      deriv (majorityPoly m 1 1) (1 / 2) := by
  rw [deriv_majorityPoly_equal_half_one (by omega)]
  have hpow : (2 : ℝ) ^ (m - 1) = 2 * (2 : ℝ) ^ (m - 2) := by
    have heq : m - 1 = (m - 2) + 1 := by omega
    rw [heq, pow_succ']
  have hpow_ne : (2 : ℝ) ^ (m - 2) ≠ 0 := pow_ne_zero _ two_ne_zero
  have heq :
      ((m : ℝ) / 2 ^ (m - 2)) * (((m - 1).choose ((m - 1) / 2)) : ℝ) =
      2 * (((m : ℝ) / 2 ^ (m - 1)) * (((m - 1).choose ((m - 1) / 2)) : ℝ)) := by
    rw [hpow]; field_simp [hpow_ne]
  refine ⟨heq, fun hne ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hch_pos : (0 : ℝ) < ((m - 1).choose ((m - 1) / 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self _ 2))
  have hpos : 0 < ((m : ℝ) / 2 ^ (m - 1)) * (((m - 1).choose ((m - 1) / 2)) : ℝ) := by positivity
  linarith


/-! ### 2. Strict Monotonicity of Midpoint Slope, Endpoint Ratios, and Threshold $p(m)$ -/

private lemma choose_pred_mul_eq {n r : ℕ} (hn : 1 ≤ n) (hr : r ≤ n) :
    n * (n - 1).choose r = (n - r) * n.choose r := by
  rcases eq_or_lt_of_le hr with rfl | hlt
  · simp [Nat.choose_eq_zero_of_lt (by omega : r - 1 < r)]
  · have hsub1 : n - r = (n - 1 - r) + 1 := by omega
    have h1 : n.choose r = n.choose (n - r) := (Nat.choose_symm hr).symm
    have h2 : (n - 1).choose r = (n - 1).choose (n - 1 - r) :=
      (Nat.choose_symm (by omega)).symm
    have hn1 : n = (n - 1) + 1 := by omega
    calc
      n * (n - 1).choose r
        = ((n - 1) + 1) * (n - 1).choose (n - 1 - r) := by rw [← hn1, h2]
      _ = ((n - 1) + 1).choose ((n - 1 - r) + 1) * ((n - 1 - r) + 1) :=
          Nat.add_one_mul_choose_eq (n - 1) (n - 1 - r)
      _ = (n - r) * n.choose r := by rw [← hn1, ← hsub1, ← h1, mul_comm]

/-- Real polynomial extending the equal-success midpoint slope $p \mapsto g'_m(1/2)$ to all
$q \in \mathbb{R}$. -/
noncomputable def midpointSlopePoly (m : ℕ) (q : ℝ) : ℝ :=
  ((m : ℝ) / 2 ^ (m - 1)) *
    ∑ ℓ ∈ Finset.range m,
      (majorityKernelEqualPoly m (ℓ + 1) q - majorityKernelEqualPoly m ℓ q) *
        ((m - 1).choose ℓ : ℝ)

/-- Definitional unfolding of `midpointSlopePoly`. -/
lemma midpointSlopePoly_def (m : ℕ) (q : ℝ) :
    midpointSlopePoly m q =
      ((m : ℝ) / 2 ^ (m - 1)) *
        ∑ ℓ ∈ Finset.range m,
          (majorityKernelEqualPoly m (ℓ + 1) q - majorityKernelEqualPoly m ℓ q) *
            ((m - 1).choose ℓ : ℝ) := rfl

/-- On $[0, 1]$, `midpointSlopePoly m` coincides with $p \mapsto g'_m(1/2)$ for every $m$. -/
@[simp]
theorem midpointSlopePoly_coe (m : ℕ) (p : unitInterval) :
    midpointSlopePoly m (p : ℝ) = deriv (majorityPoly m p p) (1 / 2) := by
  rw [midpointSlopePoly_def, deriv_majorityPoly_equal_half_raw]
  congr 1
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  rw [Finset.mem_range] at hℓ
  rw [majorityKernelEqualPoly_coe p hℓ, majorityKernelEqualPoly_coe p hℓ.le]

/-- Folded representation of `midpointSlopePoly m` on all of $\mathbb{R}$ for $m \ge 2$. -/
theorem midpointSlopePoly_eq_folded {m : ℕ} (hm : 2 ≤ m) (q : ℝ) :
    midpointSlopePoly m q =
      ((m : ℝ) / 2 ^ (m - 2)) *
        ∑ ℓ ∈ Finset.range ((m - 1) / 2 + 1),
          (((m - 1).factorial : ℝ) * (2 * (ℓ : ℝ) - (m : ℝ)) *
            majorityKernelEqualPoly m ℓ q) /
            ((ℓ.factorial : ℝ) * ((m - ℓ).factorial : ℝ)) +
      ((m : ℝ) / 2 ^ (m - 1)) * (((m - 1).choose ((m - 1) / 2)) : ℝ) := by
  rw [midpointSlopePoly_def]
  exact folded_slope_sum hm (fun ℓ ↦ majorityKernelEqualPoly m ℓ q)
    fun k hk ↦ majorityKernelEqualPoly_symm hk q

/-- `midpointSlopePoly m` is continuous on $\mathbb{R}$ for every $m$. -/
theorem continuous_midpointSlopePoly (m : ℕ) : Continuous (midpointSlopePoly m) := by
  rw [continuous_iff_continuousAt]; intro q
  have hker : ∀ ℓ : ℕ, DifferentiableAt ℝ (majorityKernelEqualPoly m ℓ) q := fun ℓ ↦
    differentiableAt_majorityKernelEqualPoly m ℓ q
  exact ((DifferentiableAt.fun_sum fun ℓ _ ↦
    ((hker (ℓ + 1)).sub (hker ℓ)).mul_const _).const_mul _).continuousAt

/-- Exact derivative of `midpointSlopePoly m` on $\mathbb{R}$ for $m \ge 2$. -/
theorem hasDerivAt_midpointSlopePoly {m : ℕ} (hm : 2 ≤ m) (q : ℝ) :
    HasDerivAt (midpointSlopePoly m)
      (((m : ℝ) / 2 ^ (m - 2)) *
        ∑ ℓ ∈ Finset.range ((m - 1) / 2 + 1),
          ((((m - 1).factorial : ℝ) * (((m - 2 * ℓ : ℕ) : ℝ) ^ 2 / 2)) /
            ((ℓ.factorial : ℝ) * ((m - ℓ).factorial : ℝ))) *
          ∑ r ∈ Finset.range (ℓ + 1),
            ((m - ℓ).choose r : ℝ) * (ℓ.choose r : ℝ) *
              q ^ (2 * r) * (1 - q) ^ (m - 1 - 2 * r))
      q := by
  have hfun : midpointSlopePoly m = fun x : ℝ ↦
      ((m : ℝ) / 2 ^ (m - 2)) *
        ∑ ℓ ∈ Finset.range ((m - 1) / 2 + 1),
          ((((m - 1).factorial : ℝ) * (2 * (ℓ : ℝ) - (m : ℝ))) /
            ((ℓ.factorial : ℝ) * ((m - ℓ).factorial : ℝ))) *
            majorityKernelEqualPoly m ℓ x +
      ((m : ℝ) / 2 ^ (m - 1)) * (((m - 1).choose ((m - 1) / 2)) : ℝ) := by
    funext x; rw [midpointSlopePoly_eq_folded hm x]
    congr 2; exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
  rw [hfun]
  have hterm : ∀ ℓ ∈ Finset.range ((m - 1) / 2 + 1),
      HasDerivAt
        (fun x : ℝ ↦
          ((((m - 1).factorial : ℝ) * (2 * (ℓ : ℝ) - (m : ℝ))) /
            ((ℓ.factorial : ℝ) * ((m - ℓ).factorial : ℝ))) *
            majorityKernelEqualPoly m ℓ x)
        (((((m - 1).factorial : ℝ) * (((m - 2 * ℓ : ℕ) : ℝ) ^ 2 / 2)) /
            ((ℓ.factorial : ℝ) * ((m - ℓ).factorial : ℝ))) *
          ∑ r ∈ Finset.range (ℓ + 1),
            ((m - ℓ).choose r : ℝ) * (ℓ.choose r : ℝ) *
              q ^ (2 * r) * (1 - q) ^ (m - 1 - 2 * r))
        q := fun ℓ hℓ ↦ by
    rw [Finset.mem_range] at hℓ
    have h2ℓ : 2 * ℓ < m := by omega
    refine ((hasDerivAt_majorityKernelEqualPoly h2ℓ q).const_mul _).congr_deriv ?_
    have hcast : ((m - 2 * ℓ : ℕ) : ℝ) = (m : ℝ) - 2 * (ℓ : ℝ) := by
      rw [Nat.cast_sub h2ℓ.le]; push_cast; ring
    rw [hcast]; ring
  exact ((HasDerivAt.fun_sum hterm).const_mul ((m : ℝ) / 2 ^ (m - 2))).add_const
    (((m : ℝ) / 2 ^ (m - 1)) * (((m - 1).choose ((m - 1) / 2)) : ℝ))

/-- For $m \ge 2$, `midpointSlopePoly m` is strictly increasing on $[0, 1]$. -/
theorem strictMonoOn_midpointSlopePoly {m : ℕ} (hm : 2 ≤ m) :
    StrictMonoOn (midpointSlopePoly m) (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (continuous_midpointSlopePoly m).continuousOn fun q hq ↦ ?_
  rw [interior_Icc] at hq
  rw [(hasDerivAt_midpointSlopePoly hm q).deriv]
  have h1q : 0 < 1 - q := sub_pos.mpr hq.2
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let term : ℕ → ℝ := fun ℓ ↦
    ((((m - 1).factorial : ℝ) * (((m - 2 * ℓ : ℕ) : ℝ) ^ 2 / 2)) /
      ((ℓ.factorial : ℝ) * ((m - ℓ).factorial : ℝ))) *
    ∑ r ∈ Finset.range (ℓ + 1),
      ((m - ℓ).choose r : ℝ) * (ℓ.choose r : ℝ) *
        q ^ (2 * r) * (1 - q) ^ (m - 1 - 2 * r)
  have h0_pos : 0 < term 0 := by
    dsimp [term]
    simp only [mul_zero, Nat.sub_zero, Nat.cast_one, one_mul, Finset.sum_singleton,
      Nat.choose_zero_right, pow_zero, mul_one]
    have hf1 : (0 : ℝ) < ((m - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hf2 : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  have hle : term 0 ≤ ∑ ℓ ∈ Finset.range ((m - 1) / 2 + 1), term ℓ :=
    Finset.single_le_sum
      (fun ℓ _ ↦ mul_nonneg (by positivity)
        (Finset.sum_nonneg fun r _ ↦ by positivity [hq.1, h1q]))
      (Finset.mem_range.mpr (Nat.zero_lt_succ _))
  exact mul_pos (by positivity) (lt_of_lt_of_le h0_pos hle)

/-- For every $m \ge 2$, the midpoint derivative $p \mapsto g'_m(1/2)$ is strictly increasing on
$[0, 1]$. -/
theorem strictMono_deriv_majorityPoly_equal_half {m : ℕ} (hm : 2 ≤ m) :
    StrictMono (fun p : unitInterval ↦ deriv (majorityPoly m p p) (1 / 2)) := by
  intro p₁ p₂ hlt; dsimp only
  rw [← midpointSlopePoly_coe, ← midpointSlopePoly_coe]
  exact strictMonoOn_midpointSlopePoly hm p₁.2 p₂.2 hlt

/-- For every $m \ge 2$, the midpoint derivative $p \mapsto g'_m(1/2)$ is strictly increasing on
$(0, 1)$. -/
theorem strictMonoOn_deriv_majorityPoly_equal_half_Ioo {m : ℕ} (hm : 2 ≤ m) :
    StrictMonoOn
      (fun q : ℝ ↦
        if hq : q ∈ Set.Icc (0 : ℝ) 1 then deriv (majorityPoly m ⟨q, hq⟩ ⟨q, hq⟩) (1 / 2) else 0)
      (Set.Ioo 0 1) := by
  intro q₁ hq₁ q₂ hq₂ hlt; dsimp only
  simp only [Set.Ioo_subset_Icc_self hq₁, Set.Ioo_subset_Icc_self hq₂, ↓reduceDIte]
  exact strictMono_deriv_majorityPoly_equal_half hm hlt

/-- The midpoint derivative $p \mapsto g'_m(1/2)$ is continuous on $[0, 1]$ for every $m$. -/
theorem continuous_deriv_majorityPoly_equal_half (m : ℕ) :
    Continuous (fun p : unitInterval ↦ deriv (majorityPoly m p p) (1 / 2)) := by
  have hfun : (fun p : unitInterval ↦ deriv (majorityPoly m p p) (1 / 2)) =
      fun p : unitInterval ↦ midpointSlopePoly m (p : ℝ) :=
    funext fun p ↦ (midpointSlopePoly_coe m p).symm
  rw [hfun]; exact (continuous_midpointSlopePoly m).comp continuous_subtype_val

/-- Ratio of successive odd midpoint slopes at $p = 1$:
$g'_{2(n+1)+1}(1/2) / g'_{2n+1}(1/2) = (2n + 3) / (2n + 2)$. -/
theorem deriv_majorityPoly_equal_half_one_odd_ratio (n : ℕ) :
    deriv (majorityPoly (2 * (n + 1) + 1) 1 1) (1 / 2) /
      deriv (majorityPoly (2 * n + 1) 1 1) (1 / 2) =
      ((2 * n + 3 : ℕ) : ℝ) / ((2 * n + 2 : ℕ) : ℝ) := by
  rw [deriv_majorityPoly_equal_half_one (by omega), deriv_majorityPoly_equal_half_one (by omega),
    show 2 * (n + 1) + 1 - 1 = 2 * n + 2 by omega, show (2 * n + 2) / 2 = n + 1 by omega,
    show 2 * n + 1 - 1 = 2 * n by omega, show (2 * n) / 2 = n by omega,
    show 2 * (n + 1) + 1 = 2 * n + 3 by omega]
  have hchoose1 : (2 * n + 2).choose (n + 1) = 2 * (2 * n + 1).choose n := by
    have h := Nat.add_one_mul_choose_eq (2 * n + 1) n
    have h1 : (2 * (n + 1)) * (2 * n + 1).choose n =
        (2 * n + 2).choose (n + 1) * (n + 1) := by
      simpa [show 2 * n + 1 + 1 = 2 * (n + 1) by omega] using h
    exact (Nat.mul_right_cancel (Nat.succ_pos n) (by linarith)).symm
  have hchoose2 : (2 * n + 1).choose n * (n + 1) = (2 * n + 1) * (2 * n).choose n := by
    have h := choose_pred_mul_eq (n := 2 * n + 1) (r := n) (by omega) (by omega)
    rw [show 2 * n + 1 - 1 = 2 * n by omega, show 2 * n + 1 - n = n + 1 by omega] at h; linarith
  have hchoose : ((2 * n + 2).choose (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) =
      2 * ((2 * n + 1 : ℕ) : ℝ) * ((2 * n).choose n : ℝ) := by
    exact_mod_cast (show (2 * n + 2).choose (n + 1) * (n + 1) =
      2 * (2 * n + 1) * (2 * n).choose n by rw [hchoose1]; linarith)
  have hpow : (2 : ℝ) ^ (2 * n + 2) = 4 * (2 : ℝ) ^ (2 * n) := by rw [pow_add]; norm_num; ring
  have hpow_ne : (2 : ℝ) ^ (2 * n) ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2n1_ne : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2n2_ne : ((2 * n + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch_ne : ((2 * n).choose n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [hpow, div_eq_div_iff (mul_ne_zero (div_ne_zero h2n1_ne hpow_ne) hch_ne) h2n2_ne,
    show ((2 * n + 2 : ℕ) : ℝ) = 2 * ((n + 1 : ℕ) : ℝ) by push_cast; ring]
  calc
    ((2 * n + 3 : ℕ) : ℝ) / (4 * (2 : ℝ) ^ (2 * n)) * ((2 * n + 2).choose (n + 1) : ℝ) *
        (2 * ((n + 1 : ℕ) : ℝ))
      = ((2 * n + 3 : ℕ) : ℝ) *
          (((2 * n + 2).choose (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ)) / (2 * (2 : ℝ) ^ (2 * n)) := by
        ring
    _ = ((2 * n + 3 : ℕ) : ℝ) *
          (2 * ((2 * n + 1 : ℕ) : ℝ) * ((2 * n).choose n : ℝ)) / (2 * (2 : ℝ) ^ (2 * n)) := by
        rw [hchoose]
    _ = ((2 * n + 3 : ℕ) : ℝ) *
          (((2 * n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * n) * ((2 * n).choose n : ℝ)) := by ring

/-- Ratio of successive even midpoint slopes at $p = 1$ for $n \ge 1$:
$g'_{2(n+1)}(1/2) / g'_{2n}(1/2) = (2n + 1) / (2n)$. -/
theorem deriv_majorityPoly_equal_half_one_even_ratio {n : ℕ} (hn : 1 ≤ n) :
    deriv (majorityPoly (2 * (n + 1)) 1 1) (1 / 2) /
      deriv (majorityPoly (2 * n) 1 1) (1 / 2) =
      ((2 * n + 1 : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ) := by
  rw [deriv_majorityPoly_equal_half_one (by omega), deriv_majorityPoly_equal_half_one (by omega),
    show 2 * (n + 1) - 1 = 2 * n + 1 by omega, show (2 * n + 1) / 2 = n by omega,
    show (2 * n - 1) / 2 = n - 1 by omega, show 2 * (n + 1) = 2 * n + 2 by omega]
  have hchoose1 : (2 * n + 1).choose n * (n + 1) = (2 * n + 1) * (2 * n).choose n := by
    have h := choose_pred_mul_eq (n := 2 * n + 1) (r := n) (by omega) (by omega)
    rw [show 2 * n + 1 - 1 = 2 * n by omega, show 2 * n + 1 - n = n + 1 by omega] at h; linarith
  have hchoose2 : (2 * n).choose n = 2 * (2 * n - 1).choose (n - 1) := by
    have h := Nat.add_one_mul_choose_eq (2 * n - 1) (n - 1)
    rw [show 2 * n - 1 + 1 = 2 * n by omega, show n - 1 + 1 = n by omega] at h
    exact (Nat.mul_right_cancel (by omega : 0 < n) (by linarith)).symm
  have hchoose : ((2 * n + 1).choose n : ℝ) * ((n + 1 : ℕ) : ℝ) =
      2 * ((2 * n + 1 : ℕ) : ℝ) * ((2 * n - 1).choose (n - 1) : ℝ) := by
    exact_mod_cast (show (2 * n + 1).choose n * (n + 1) =
      2 * (2 * n + 1) * (2 * n - 1).choose (n - 1) by rw [hchoose1, hchoose2]; ring)
  have hpow : (2 : ℝ) ^ (2 * n + 1) = 4 * (2 : ℝ) ^ (2 * n - 1) := by
    rw [show 2 * n + 1 = (2 * n - 1) + 2 by omega, pow_add]; norm_num; ring
  have hpow_ne : (2 : ℝ) ^ (2 * n - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2n_ne : ((2 * n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch_ne : ((2 * n - 1).choose (n - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [hpow, div_eq_div_iff (mul_ne_zero (div_ne_zero h2n_ne hpow_ne) hch_ne) h2n_ne,
    show ((2 * n + 2 : ℕ) : ℝ) = 2 * ((n + 1 : ℕ) : ℝ) by push_cast; ring]
  calc
    2 * ((n + 1 : ℕ) : ℝ) / (4 * (2 : ℝ) ^ (2 * n - 1)) * ((2 * n + 1).choose n : ℝ) *
        ((2 * n : ℕ) : ℝ)
      = ((2 * n : ℕ) : ℝ) *
          (((2 * n + 1).choose n : ℝ) * ((n + 1 : ℕ) : ℝ)) / (2 * (2 : ℝ) ^ (2 * n - 1)) := by
        ring
    _ = ((2 * n : ℕ) : ℝ) *
          (2 * ((2 * n + 1 : ℕ) : ℝ) * ((2 * n - 1).choose (n - 1) : ℝ)) /
            (2 * (2 : ℝ) ^ (2 * n - 1)) := by
        rw [hchoose]
    _ = ((2 * n + 1 : ℕ) : ℝ) *
          (((2 * n : ℕ) : ℝ) / (2 : ℝ) ^ (2 * n - 1) * ((2 * n - 1).choose (n - 1) : ℝ)) := by
        ring

/-- For every branching factor $m \ge 3$, the midpoint slope at $p = 1$ strictly exceeds $1$. -/
theorem one_lt_deriv_majorityPoly_equal_half_one {m : ℕ} (hm : 3 ≤ m) :
    1 < deriv (majorityPoly m 1 1) (1 / 2) := by
  have hodd : ∀ n : ℕ, 1 ≤ n → 1 < deriv (majorityPoly (2 * n + 1) 1 1) (1 / 2) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rw [show 2 * 1 + 1 = 3 by rfl, deriv_majorityPoly_equal_half_three_one]; norm_num
    | succ k hk ih =>
      have hpos : 0 < deriv (majorityPoly (2 * k + 1) 1 1) (1 / 2) := lt_trans zero_lt_one ih
      have hgt : (1 : ℝ) < ((2 * k + 3 : ℕ) : ℝ) / ((2 * k + 2 : ℕ) : ℝ) := by
        rw [one_lt_div (Nat.cast_pos.mpr (by omega))]
        exact_mod_cast (by omega : 2 * k + 2 < 2 * k + 3)
      rw [show deriv (majorityPoly (2 * (k + 1) + 1) 1 1) (1 / 2) =
          (((2 * k + 3 : ℕ) : ℝ) / ((2 * k + 2 : ℕ) : ℝ)) *
            deriv (majorityPoly (2 * k + 1) 1 1) (1 / 2) by
        rw [← deriv_majorityPoly_equal_half_one_odd_ratio k, div_mul_cancel₀ _ hpos.ne']]
      nlinarith
  have heven : ∀ n : ℕ, 2 ≤ n → 1 < deriv (majorityPoly (2 * n) 1 1) (1 / 2) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have hrat := deriv_majorityPoly_equal_half_one_even_ratio (n := 1) le_rfl
      have h2 : deriv (majorityPoly (2 * 1) 1 1) (1 / 2) = 1 := by
        simpa using deriv_majorityPoly_equal_half_two_one
      rw [h2, div_one] at hrat; rw [show 2 * 2 = 2 * (1 + 1) by rfl, hrat]; norm_num
    | succ k hk ih =>
      have hpos : 0 < deriv (majorityPoly (2 * k) 1 1) (1 / 2) := lt_trans zero_lt_one ih
      have hgt : (1 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ) := by
        rw [one_lt_div (Nat.cast_pos.mpr (by omega))]
        exact_mod_cast (by omega : 2 * k < 2 * k + 1)
      rw [show deriv (majorityPoly (2 * (k + 1)) 1 1) (1 / 2) =
          (((2 * k + 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ)) *
            deriv (majorityPoly (2 * k) 1 1) (1 / 2) by
        rw [← deriv_majorityPoly_equal_half_one_even_ratio (n := k) (by omega),
          div_mul_cancel₀ _ hpos.ne']]
      nlinarith
  rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
  · exact heven n (by omega)
  · exact hodd n (by omega)

/-- Existence and uniqueness of the phase-transition threshold $p(m) \in [0, 1]$ solving
$g'_m(1/2) = 1$ for every $m \ge 3$. -/
theorem existsUnique_equalThreshold {m : ℕ} (hm : 3 ≤ m) :
    ∃! p : unitInterval, deriv (majorityPoly m p p) (1 / 2) = 1 := by
  have h0 : midpointSlopePoly m 0 = 0 :=
    (midpointSlopePoly_coe m 0).trans (deriv_majorityPoly_equal_half_zero m)
  have h1 : 1 < midpointSlopePoly m 1 := by
    rw [show (1 : ℝ) = ((1 : unitInterval) : ℝ) from rfl, midpointSlopePoly_coe]
    exact one_lt_deriv_majorityPoly_equal_half_one hm
  obtain ⟨q, hq, hval⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    (continuous_midpointSlopePoly m).continuousOn (by rw [h0]; exact ⟨zero_le_one, h1.le⟩)
  have hq_eq : deriv (majorityPoly m ⟨q, hq⟩ ⟨q, hq⟩) (1 / 2) = 1 :=
    (midpointSlopePoly_coe m ⟨q, hq⟩).symm.trans hval
  exact ⟨⟨q, hq⟩, hq_eq, fun p hp ↦
    (strictMono_deriv_majorityPoly_equal_half (by omega)).injective (hp.trans hq_eq.symm)⟩

/-- Unique equal-success phase-transition threshold $p(m) \in (0, 1)$ for $m \ge 3$ (defaulting
to $1 / 2$ for $m < 3$). -/
noncomputable def equalThreshold (m : ℕ) : unitInterval :=
  if hm : 3 ≤ m then (existsUnique_equalThreshold hm).choose else ⟨1 / 2, by norm_num⟩

/-- Definitional unfolding of `equalThreshold`. -/
lemma equalThreshold_def (m : ℕ) :
    equalThreshold m =
      if hm : 3 ≤ m then (existsUnique_equalThreshold hm).choose else ⟨1 / 2, by norm_num⟩ := rfl

/-- At the threshold $p = p(m)$ for $m \ge 3$, the midpoint slope equals $1$. -/
theorem deriv_majorityPoly_equal_half_at_threshold {m : ℕ} (hm : 3 ≤ m) :
    deriv (majorityPoly m (equalThreshold m) (equalThreshold m)) (1 / 2) = 1 := by
  rw [equalThreshold_def]; simp only [hm, ↓reduceDIte]
  exact (existsUnique_equalThreshold hm).choose_spec.1

/-- Uniqueness characterization of `equalThreshold m` for $m \ge 3$. -/
theorem eq_equalThreshold_of_deriv_eq_one {m : ℕ} (hm : 3 ≤ m) {p : unitInterval}
    (hp : deriv (majorityPoly m p p) (1 / 2) = 1) :
    p = equalThreshold m := by
  rw [equalThreshold_def]; simp only [hm, ↓reduceDIte]
  exact (existsUnique_equalThreshold hm).choose_spec.2 p hp

/-- For $m \ge 3$, `equalThreshold m` is strictly positive. -/
theorem equalThreshold_pos {m : ℕ} (hm : 3 ≤ m) :
    (0 : unitInterval) < equalThreshold m := by
  refine (strictMono_deriv_majorityPoly_equal_half (m := m) (by omega)).lt_iff_lt.mp ?_
  rw [deriv_majorityPoly_equal_half_zero, deriv_majorityPoly_equal_half_at_threshold hm]
  exact zero_lt_one

/-- For $m \ge 3$, `equalThreshold m` is strictly less than $1$. -/
theorem equalThreshold_lt_one {m : ℕ} (hm : 3 ≤ m) :
    equalThreshold m < 1 := by
  refine (strictMono_deriv_majorityPoly_equal_half (m := m) (by omega)).lt_iff_lt.mp ?_
  rw [deriv_majorityPoly_equal_half_at_threshold hm]
  exact one_lt_deriv_majorityPoly_equal_half_one hm

/-- For $m \ge 3$, the real value of `equalThreshold m` lies in $(0, 1)$. -/
theorem equalThreshold_coe_mem_Ioo {m : ℕ} (hm : 3 ≤ m) :
    (equalThreshold m : ℝ) ∈ Set.Ioo 0 1 :=
  ⟨equalThreshold_pos hm, equalThreshold_lt_one hm⟩

/-- Threshold characterization of the subcritical/critical regime $g'_m(1/2) \le 1$ for
$m \ge 3$. -/
theorem deriv_majorityPoly_equal_half_le_one_iff {m : ℕ} (hm : 3 ≤ m) (p : unitInterval) :
    deriv (majorityPoly m p p) (1 / 2) ≤ 1 ↔ p ≤ equalThreshold m := by
  have hmono := strictMono_deriv_majorityPoly_equal_half (m := m) (by omega)
  have h1 := deriv_majorityPoly_equal_half_at_threshold hm
  exact ⟨fun h ↦ hmono.le_iff_le.mp (h.trans_eq h1.symm),
    fun h ↦ (hmono.le_iff_le.mpr h).trans_eq h1⟩

/-- Threshold characterization of the supercritical regime $g'_m(1/2) > 1$ for $m \ge 3$. -/
theorem one_lt_deriv_majorityPoly_equal_half_iff {m : ℕ} (hm : 3 ≤ m) (p : unitInterval) :
    1 < deriv (majorityPoly m p p) (1 / 2) ↔ equalThreshold m < p := by
  have hmono := strictMono_deriv_majorityPoly_equal_half (m := m) (by omega)
  have h1 := deriv_majorityPoly_equal_half_at_threshold hm
  exact ⟨fun h ↦ hmono.lt_iff_lt.mp (h1.trans_lt h),
    fun h ↦ h1.symm.trans_lt (hmono.lt_iff_lt.mpr h)⟩

end Papers.arxiv_2405_12418

end
