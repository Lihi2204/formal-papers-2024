module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran, Abdellatif Zaidi, Piotr
   Krasnowski, "Minimum Description Length and Generalization Guarantees for Representation
   Learning", arXiv:2402.03254 (v1), https://arxiv.org/abs/2402.03254. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03254.BinaryDivergence
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Data.Fintype.Perm

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Gallager Binomial Bounds and Hypergeometric Exponential Moments

This module formalizes Robbins' double Stirling inequality, Gallager's binomial entropy bounds
(together with the base-mismatch witness at $n = 2, j = 1$), hypergeometric exponential moments
`hypergeomExpHDNats` and `hypergeomExpHDNatsPos`, their uniform permutation averaging identities
over $S_{2n}$, sharp polynomial upper bounds across all regimes of $n$, and the $n = 10, V = 10$
boundary-term counterexample, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_03254.robbins_log_stirlingSeq_bounds`,
  `Papers.arxiv_2402_03254.gallager_choose_binEntropy_bounds`,
  `Papers.arxiv_2402_03254.gallager_choose_binEntropy2_rpow_bounds`,
  `Papers.arxiv_2402_03254.gallager_exp_binEntropy2_counterexample`: Robbins' double Stirling
  inequality, Gallager's binomial coefficient bounds in nats and base-2 powers, and the explicit
  base-mismatch witness at $n = 2, j = 1$.
- `Papers.arxiv_2402_03254.hypergeomExpHDNats`,
  `Papers.arxiv_2402_03254.hypergeomExpHDNatsPos`,
  `Papers.arxiv_2402_03254.firstHalfTrueCount`,
  `Papers.arxiv_2402_03254.secondHalfTrueCount`,
  `Papers.arxiv_2402_03254.permAvg_exp_hDNats_eq_hypergeomExpHDNats`,
  `Papers.arxiv_2402_03254.permAvg_exp_hDNatsPos_eq_hypergeomExpHDNatsPos`: hypergeometric
  exponential moments and their exact representation as uniform permutation averages over $S_{2n}$.
- `Papers.arxiv_2402_03254.hypergeomExpHDNatsPos_le_nat`,
  `Papers.arxiv_2402_03254.hypergeomExpHDNats_le_two_mul_add_two`,
  `Papers.arxiv_2402_03254.hypergeomExpHDNats_le_two_mul`,
  `Papers.arxiv_2402_03254.hypergeomExpHDNats_le_nat`,
  `Papers.arxiv_2402_03254.gt_ten_hypergeomExpHDNats_ten`: sharp polynomial upper bounds on
  `hypergeomExpHDNatsPos` and `hypergeomExpHDNats`, plus the explicit $n = 10, V = 10$
  boundary-term witness.

## Source correspondence

In `main.tex` (`arXiv:2402.03254v1`):
- `\label{lem:hDGallager}` (`main.tex` lines 1025–1029): `robbins_log_stirlingSeq_bounds`,
  `gallager_choose_binEntropy_bounds`, `gallager_choose_binEntropy2_rpow_bounds`,
  `gallager_exp_binEntropy2_counterexample`.
- `\label{eq:prHDExp}` (`main.tex` lines 1018–1061): `hypergeomExpHDNats`, `hypergeomExpHDNatsPos`,
  `permAvg_exp_hDNats_eq_hypergeomExpHDNats`, `permAvg_exp_hDNatsPos_eq_hypergeomExpHDNatsPos`,
  `hypergeomExpHDNatsPos_le_nat`, `hypergeomExpHDNats_le_two_mul_add_two`,
  `hypergeomExpHDNats_le_two_mul`, `hypergeomExpHDNats_le_nat`, `gt_ten_hypergeomExpHDNats_ten`.

## Formalization notes

1. **Logarithm base in `\label{lem:hDGallager}` (`main.tex:1025–1029`)**: Section 3.2 defines
   $h_b(x) = -x \log_2 x - (1 - x) \log_2 (1 - x)$ in bits, whereas `\label{lem:hDGallager}` writes
   $\binom{n}{j} e^{-n h_b(j/n)}$, mixing base-$e$ exponentiation with base-$2$ entropy. At
   $n = 2, j = 1$, $2 e^{-2} \approx 0.2707 < \frac{1}{2} = \sqrt{2 / (8 \cdot 1 \cdot 1)}$
   (`gallager_exp_binEntropy2_counterexample`). Gallager's bounds hold verbatim with
   natural-logarithm entropy `Real.binEntropy` (`gallager_choose_binEntropy_bounds`) or
   equivalently with base-$2$ powers $2^{-n h_b(j/n)}$
   (`gallager_choose_binEntropy2_rpow_bounds`).
2. **Boundary terms in `\label{eq:prHDExp}` (`main.tex:1034–1043`)**: Case i ($V \in [1, n]$)
   replaces the $j = 0$ and $j = V$ summands $e^{n h_{D,\mathrm{nats}}(V/n, 0)} / \binom{2n}{V}$ by
   $1 / \binom{2n}{V}$ as if $h_{D,\mathrm{nats}}(V/n, 0) = 0$. At $n = 10, V = 10$, the $j = 0$ and
   $j = 10$ terms alone equal $2 \cdot 4^{10} / \binom{20}{10} = 2097152 / 184756 > 11.35 > 10$
   (`gt_ten_hypergeomExpHDNats_ten`). The one-sided convex truncation `hDNatsPos` satisfies
   `hypergeomExpHDNatsPos n V ≤ n` for all $n \ge 7$ (`hypergeomExpHDNatsPos_le_nat`), while the
   full two-sided moment satisfies `hypergeomExpHDNats n V ≤ 2 * n + 2` for all $n \ge 1$,
   `≤ 2 * n` for all $n \ge 6$, and `≤ n` for all $n \ge 33$.
-/

public section

noncomputable section

open scoped BigOperators
open Set Finset InformationTheory

namespace Papers.arxiv_2402_03254

/-! ### Section 1: Robbins' Stirling inequality and Gallager's binomial bounds -/

private lemma log_stirlingSeq_sdiff_ge (m : ℕ) :
    1 / (12 * ((m : ℝ) + 1) + 1) - 1 / (12 * ((m : ℝ) + 2) + 1) ≤
      Real.log (Stirling.stirlingSeq (m + 1)) - Real.log (Stirling.stirlingSeq (m + 2)) := by
  have hsum := Stirling.log_stirlingSeq_sdiff_hasSum m
  have h0 : (1 : ℝ) / 3 * ((1 / (2 * ((m : ℝ) + 1) + 1)) ^ 2) ^ 1 ≤
      Real.log (Stirling.stirlingSeq (m + 1)) - Real.log (Stirling.stirlingSeq (m + 2)) := by
    have hmem := Summable.le_tsum hsum.summable 0 (fun k _ ↦ by positivity)
    rw [hsum.tsum_eq] at hmem
    refine le_trans ?_ hmem
    norm_num [Nat.cast_add, Nat.cast_one]
  refine le_trans ?_ h0
  have hd1 : 0 < 12 * ((m : ℝ) + 1) + 1 := by positivity
  have hd2 : 0 < 12 * ((m : ℝ) + 2) + 1 := by positivity
  have hd3 : 0 < 3 * (2 * ((m : ℝ) + 1) + 1) ^ 2 := by positivity
  rw [pow_one, div_sub_div _ _ hd1.ne' hd2.ne',
    show (1 : ℝ) / 3 * (1 / (2 * ((m : ℝ) + 1) + 1)) ^ 2 =
      1 / (3 * (2 * ((m : ℝ) + 1) + 1) ^ 2) by field_simp,
    div_le_div_iff₀ (mul_pos hd1 hd2) hd3]
  nlinarith

/-- **Robbins' double inequality for the Stirling sequence**: for every $n \ge 1$,
$\frac{1}{12 n + 1} \le \log(\mathrm{stirlingSeq}\,n) - \log\sqrt{\pi} \le \frac{1}{12 n}$. -/
theorem robbins_log_stirlingSeq_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 / (12 * (n : ℝ) + 1) ≤ Real.log (Stirling.stirlingSeq n) - Real.log √Real.pi ∧
      Real.log (Stirling.stirlingSeq n) - Real.log √Real.pi ≤ 1 / (12 * (n : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hlim_seq : Filter.Tendsto (fun N : ℕ ↦ Real.log (Stirling.stirlingSeq (m + 1 + N)))
      Filter.atTop (nhds (Real.log √Real.pi)) :=
    (Real.continuousAt_log (by positivity)).tendsto.comp
      (Stirling.tendsto_stirlingSeq_sqrt_pi.comp
        ((Filter.tendsto_add_atTop_nat (m + 1)).congr fun a ↦ add_comm a (m + 1)))
  have hlim_diff : Filter.Tendsto
      (fun N : ℕ ↦ Real.log (Stirling.stirlingSeq (m + 1)) -
        Real.log (Stirling.stirlingSeq (m + 1 + N)))
      Filter.atTop (nhds (Real.log (Stirling.stirlingSeq (m + 1)) - Real.log √Real.pi)) :=
    tendsto_const_nhds.sub hlim_seq
  have htel : ∀ N : ℕ,
      Real.log (Stirling.stirlingSeq (m + 1)) - Real.log (Stirling.stirlingSeq (m + 1 + N)) =
        ∑ i ∈ Finset.range N,
          (Real.log (Stirling.stirlingSeq (m + 1 + i)) -
            Real.log (Stirling.stirlingSeq (m + 1 + (i + 1)))) := by
    intro N
    have h := Finset.sum_range_sub' (fun i ↦ Real.log (Stirling.stirlingSeq (m + 1 + i))) N
    simpa [add_zero] using h.symm
  constructor
  · have hstep_lb : ∀ N : ℕ,
        1 / (12 * ((m + 1 : ℕ) : ℝ) + 1) - 1 / (12 * ((m + 1 + N : ℕ) : ℝ) + 1) ≤
          Real.log (Stirling.stirlingSeq (m + 1)) -
            Real.log (Stirling.stirlingSeq (m + 1 + N)) := by
      intro N
      rw [htel N,
        ← Finset.sum_range_sub' (fun i : ℕ ↦ 1 / (12 * ((m + 1 + i : ℕ) : ℝ) + 1)) N]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hg := log_stirlingSeq_sdiff_ge (m + i)
      convert hg using 2 <;> push_cast <;> ring_nf
    have hinv_zero : Filter.Tendsto
        (fun N : ℕ ↦ 1 / (12 * ((m + 1 + N : ℕ) : ℝ) + 1)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      refine squeeze_zero' (Filter.Eventually.of_forall fun N ↦ by positivity)
        (Filter.eventually_atTop.2 ⟨1, fun N hN ↦ ?_⟩) h1
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
      rw [one_div]
      refine inv_anti₀ hNpos ?_
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hlim_lb : Filter.Tendsto
        (fun N : ℕ ↦ 1 / (12 * ((m + 1 : ℕ) : ℝ) + 1) -
          1 / (12 * ((m + 1 + N : ℕ) : ℝ) + 1))
        Filter.atTop (nhds (1 / (12 * ((m + 1 : ℕ) : ℝ) + 1))) := by
      simpa using tendsto_const_nhds.sub hinv_zero
    exact le_of_tendsto_of_tendsto hlim_lb hlim_diff (Filter.Eventually.of_forall hstep_lb)
  · have hstep_ub : ∀ N : ℕ,
        Real.log (Stirling.stirlingSeq (m + 1)) -
          Real.log (Stirling.stirlingSeq (m + 1 + N)) ≤
        1 / (12 * ((m + 1 : ℕ) : ℝ)) := by
      intro N
      rw [htel N]
      calc ∑ i ∈ Finset.range N,
            (Real.log (Stirling.stirlingSeq (m + 1 + i)) -
              Real.log (Stirling.stirlingSeq (m + 1 + (i + 1))))
          ≤ ∑ i ∈ Finset.range N,
              (1 / (12 * ((m + 1 + i : ℕ) : ℝ)) -
                1 / (12 * ((m + 1 + (i + 1) : ℕ) : ℝ))) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            refine (Stirling.log_stirlingSeq_sdiff_le (m + 1 + i)).trans_eq ?_
            have h1 : (0 : ℝ) < (m + 1 + i : ℕ) := by positivity
            have h2 : (0 : ℝ) < (m + 1 + (i + 1) : ℕ) := by positivity
            field_simp
            push_cast
            ring
        _ = 1 / (12 * ((m + 1 : ℕ) : ℝ)) - 1 / (12 * ((m + 1 + N : ℕ) : ℝ)) := by
            simpa [add_zero] using
              Finset.sum_range_sub' (fun i : ℕ ↦ 1 / (12 * ((m + 1 + i : ℕ) : ℝ))) N
        _ ≤ 1 / (12 * ((m + 1 : ℕ) : ℝ)) := sub_le_self _ (by positivity)
    exact le_of_tendsto' hlim_diff hstep_ub

private lemma factorial_eq_stirlingSeq_mul {m : ℕ} (hm : 1 ≤ m) :
    (m.factorial : ℝ) = Stirling.stirlingSeq m * √(2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hpos : √(2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m ≠ 0 := by positivity
  rw [Stirling.stirlingSeq, mul_assoc, div_mul_cancel₀ _ hpos]

private lemma choose_mul_exp_neg_binEntropy_eq {n j : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ n - j) :
    (n.choose j : ℝ) * Real.exp (-(n : ℝ) * Real.binEntropy ((j : ℝ) / n)) =
      √((n : ℝ) / (2 * (j : ℝ) * (n - j : ℕ))) *
        (Stirling.stirlingSeq n /
          (Stirling.stirlingSeq j * Stirling.stirlingSeq (n - j))) := by
  set k := n - j
  have hjk : j + k = n := Nat.add_sub_of_le (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.2 (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have h1_sub : 1 - (j : ℝ) / n = (k : ℝ) / n := by
    have : (j : ℝ) + k = n := by exact_mod_cast hjk
    field_simp
    linarith
  have hexp : Real.exp (-(n : ℝ) * Real.binEntropy ((j : ℝ) / n)) =
      (j : ℝ) ^ j * (k : ℝ) ^ k / (n : ℝ) ^ n := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
      h1_sub]
    have hlin : -(n : ℝ) * (-((j : ℝ) / n * Real.log ((j : ℝ) / n)) +
        -((k : ℝ) / n * Real.log ((k : ℝ) / n))) =
        (j : ℝ) * Real.log j + (k : ℝ) * Real.log k - (n : ℝ) * Real.log n := by
      have hjk_r : (j : ℝ) + k = n := by exact_mod_cast hjk
      rw [Real.log_div hj_pos.ne' hn_pos.ne', Real.log_div hk_pos.ne' hn_pos.ne']
      field_simp
      linear_combination -Real.log (n : ℝ) * hjk_r
    have hexp_arg : -(n : ℝ) * (-((j : ℝ) / n * Real.log ((j : ℝ) / n)) +
        -((k : ℝ) / n * Real.log ((k : ℝ) / n))) =
        Real.log ((j : ℝ) ^ j * (k : ℝ) ^ k / (n : ℝ) ^ n) := by
      rw [hlin, Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    rw [show -((j : ℝ) / n) * Real.log ((j : ℝ) / n) + -((k : ℝ) / n) * Real.log ((k : ℝ) / n) =
        -((j : ℝ) / n * Real.log ((j : ℝ) / n)) + -((k : ℝ) / n * Real.log ((k : ℝ) / n)) by
      ring, hexp_arg, Real.exp_log (by positivity)]
  rw [Nat.cast_choose ℝ (by omega : j ≤ n), hexp,
    factorial_eq_stirlingSeq_mul (by omega : 1 ≤ n), factorial_eq_stirlingSeq_mul hj,
    factorial_eq_stirlingSeq_mul hk]
  have he_pow : (Real.exp 1) ^ j * (Real.exp 1) ^ k = (Real.exp 1) ^ n := by
    rw [← pow_add, hjk]
  have hsqrt : √(2 * (n : ℝ)) / (√(2 * (j : ℝ)) * √(2 * (k : ℝ))) =
      √((n : ℝ) / (2 * (j : ℝ) * (k : ℝ))) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_div (by positivity)]
    congr 1
    field_simp
  have hsj : Stirling.stirlingSeq j ≠ 0 := by
    simpa [Nat.sub_add_cancel hj] using (Stirling.stirlingSeq'_pos (j - 1)).ne'
  have hsk : Stirling.stirlingSeq k ≠ 0 := by
    simpa [Nat.sub_add_cancel hk] using (Stirling.stirlingSeq'_pos (k - 1)).ne'
  rw [← hsqrt, div_pow, div_pow, div_pow]
  have hrad_ne : √(2 * (j : ℝ)) * √(2 * (k : ℝ)) ≠ 0 := by positivity
  have hexp_n : (Real.exp 1) ^ n ≠ 0 := by positivity
  have hexp_j : (Real.exp 1) ^ j ≠ 0 := by positivity
  have hexp_k : (Real.exp 1) ^ k ≠ 0 := by positivity
  field_simp [hsj, hsk, hrad_ne, hexp_n, hexp_j, hexp_k, hn_pos.ne', hj_pos.ne', hk_pos.ne']
  rw [mul_assoc (Stirling.stirlingSeq n), he_pow]

private lemma robbins_binom_exponent_lower_bound {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hjk3 : 3 ≤ j + k) :
    -(5 / 48 : ℝ) ≤
      1 / (12 * ((j + k : ℕ) : ℝ) + 1) - 1 / (12 * (j : ℝ)) - 1 / (12 * (k : ℝ)) := by
  by_cases hj2 : 2 ≤ j
  · by_cases hk2 : 2 ≤ k
    · have h1 : 1 / (12 * (j : ℝ)) ≤ 1 / 24 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (2 : ℝ) ≤ j := Nat.ofNat_le_cast.2 hj2
        linarith
      have h2 : 1 / (12 * (k : ℝ)) ≤ 1 / 24 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.2 hk2
        linarith
      have h3 : (0 : ℝ) ≤ 1 / (12 * ((j + k : ℕ) : ℝ) + 1) := by positivity
      linarith
    · have hk1 : k = 1 := by omega
      subst hk1
      have hj_ge2 : (2 : ℝ) ≤ j := Nat.ofNat_le_cast.2 hj2
      have hd1 : 0 < 12 * ((j + 1 : ℕ) : ℝ) + 1 := by positivity
      have hd2 : (0 : ℝ) < 12 * j := by positivity
      suffices 1 / (12 * (j : ℝ)) - 1 / (12 * ((j + 1 : ℕ) : ℝ) + 1) ≤ 1 / 48 by
        norm_num at this ⊢
        linarith
      rw [div_sub_div _ _ hd2.ne' hd1.ne', div_le_div_iff₀ (mul_pos hd2 hd1) (by norm_num)]
      push_cast
      nlinarith
  · have hj1 : j = 1 := by omega
    subst hj1
    have hk2 : 2 ≤ k := by omega
    have hk_ge2 : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.2 hk2
    have hd1 : 0 < 12 * ((1 + k : ℕ) : ℝ) + 1 := by positivity
    have hd2 : (0 : ℝ) < 12 * k := by positivity
    suffices 1 / (12 * (k : ℝ)) - 1 / (12 * ((1 + k : ℕ) : ℝ) + 1) ≤ 1 / 48 by
      norm_num at this ⊢
      linarith
    rw [div_sub_div _ _ hd2.ne' hd1.ne', div_le_div_iff₀ (mul_pos hd2 hd1) (by norm_num)]
    push_cast
    nlinarith

/-- **Gallager's binomial coefficient bounds (in nats)**: for all integers $j \ge 1$ and
$n - j \ge 1$,
$\sqrt{\frac{n}{8 j (n - j)}} \le \binom{n}{j} e^{-n h_{\mathrm{bin}}(j/n)} \le
\sqrt{\frac{n}{2 \pi j (n - j)}}$. -/
theorem gallager_choose_binEntropy_bounds {n j : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ n - j) :
    √((n : ℝ) / (8 * (j : ℝ) * (n - j : ℕ))) ≤
        (n.choose j : ℝ) * Real.exp (-(n : ℝ) * Real.binEntropy ((j : ℝ) / n)) ∧
      (n.choose j : ℝ) * Real.exp (-(n : ℝ) * Real.binEntropy ((j : ℝ) / n)) ≤
        √((n : ℝ) / (2 * Real.pi * (j : ℝ) * (n - j : ℕ))) := by
  set k := n - j
  have hn1 : 1 ≤ n := by omega
  have hjk : j + k = n := Nat.add_sub_of_le (by omega)
  have hsn_pos : 0 < Stirling.stirlingSeq n := by
    simpa [Nat.sub_add_cancel hn1] using Stirling.stirlingSeq'_pos (n - 1)
  have hsj_pos : 0 < Stirling.stirlingSeq j := by
    simpa [Nat.sub_add_cancel hj] using Stirling.stirlingSeq'_pos (j - 1)
  have hsk_pos : 0 < Stirling.stirlingSeq k := by
    simpa [Nat.sub_add_cancel hk] using Stirling.stirlingSeq'_pos (k - 1)
  have hr_n := robbins_log_stirlingSeq_bounds hn1
  have hr_j := robbins_log_stirlingSeq_bounds hj
  have hr_k := robbins_log_stirlingSeq_bounds hk
  have hratio_log : Real.log (Stirling.stirlingSeq n /
      (Stirling.stirlingSeq j * Stirling.stirlingSeq k)) =
      (Real.log (Stirling.stirlingSeq n) - Real.log √Real.pi) -
        (Real.log (Stirling.stirlingSeq j) - Real.log √Real.pi) -
        (Real.log (Stirling.stirlingSeq k) - Real.log √Real.pi) - Real.log √Real.pi := by
    rw [Real.log_div hsn_pos.ne' (mul_pos hsj_pos hsk_pos).ne',
      Real.log_mul hsj_pos.ne' hsk_pos.ne']
    ring
  constructor
  · by_cases hn2 : n = 2
    · have hj1 : j = 1 := by omega
      subst hn2 hj1
      rw [show k = 1 from rfl, show Nat.choose 2 1 = 2 by decide]
      rw [show ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = 2⁻¹ by norm_num, Real.binEntropy_two_inv]
      have hexp : Real.exp (-(2 : ℝ) * Real.log 2) = 1 / 4 := by
        rw [show -(2 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (-2 : ℤ)) by
          rw [Real.log_zpow]; ring, Real.exp_log (by positivity)]
        norm_num
      have hsqrt4 : √((2 : ℕ) / (8 * (1 : ℕ) * (1 : ℕ))) = 1 / 2 := by
        rw [show ((2 : ℕ) : ℝ) / (8 * ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) = (1 / 2 : ℝ) ^ 2 by
          norm_num, Real.sqrt_sq (by norm_num)]
      rw [show -((2 : ℕ) : ℝ) * Real.log 2 = -(2 : ℝ) * Real.log 2 by norm_num, hexp, hsqrt4]
      norm_num
    · have hjk3 : 3 ≤ j + k := by omega
      rw [choose_mul_exp_neg_binEntropy_eq hj hk]
      have hlog_lb : -(5 / 48 : ℝ) - Real.log √Real.pi ≤
          Real.log (Stirling.stirlingSeq n /
            (Stirling.stirlingSeq j * Stirling.stirlingSeq k)) := by
        rw [hratio_log]
        have hrob := robbins_binom_exponent_lower_bound hj hk hjk3
        rw [hjk] at hrob
        linarith [hr_n.1, hr_j.2, hr_k.2]
      have hratio_pos : 0 < Stirling.stirlingSeq n /
          (Stirling.stirlingSeq j * Stirling.stirlingSeq k) := by positivity
      have hexp_lb : Real.exp (-(5 / 48 : ℝ)) / √Real.pi ≤
          Stirling.stirlingSeq n / (Stirling.stirlingSeq j * Stirling.stirlingSeq k) := by
        have h := Real.exp_le_exp.2 hlog_lb
        rwa [Real.exp_sub, Real.exp_log (by positivity), Real.exp_log hratio_pos] at h
      have hhalf_le : (1 / 2 : ℝ) ≤ Real.exp (-(5 / 48 : ℝ)) / √Real.pi := by
        have hexp_pos : 0 < Real.exp (5 / 48 : ℝ) := Real.exp_pos _
        have hpi : √Real.pi ≤ 89 / 50 := by
          rw [Real.sqrt_le_left (by positivity)]
          linarith [Real.pi_lt_d2]
        have hexp_5_48 : Real.exp (5 / 48 : ℝ) ≤ 552329 / 497664 := by
          have := Real.exp_bound (x := (5 / 48 : ℝ)) (by norm_num) (n := 3) (by norm_num)
          have hbound : |Real.exp (5 / 48) - (1 + 5 / 48 + (5 / 48) ^ 2 / 2)| ≤
              (5 / 48) ^ 3 * (4 / 18) := by
            refine le_trans (le_of_eq_of_le ?_ this) ?_
            · congr 2
              norm_num [Finset.sum_range_succ, Nat.factorial]
            · norm_num [Nat.factorial]
          have h2 := (abs_sub_le_iff.1 hbound).1
          norm_num at h2
          linarith
        have hmul : (1 / 2 : ℝ) * √Real.pi * Real.exp (5 / 48 : ℝ) ≤ 1 := by
          nlinarith [hpi, hexp_5_48, Real.sqrt_nonneg Real.pi]
        rw [le_div_iff₀ (by positivity), Real.exp_neg, ← one_div, le_div_iff₀ hexp_pos]
        exact hmul
      have hfac_eq : √((n : ℝ) / (8 * (j : ℝ) * (k : ℝ))) =
          √((n : ℝ) / (2 * (j : ℝ) * (k : ℝ))) * (1 / 2) := by
        rw [show (1 / 2 : ℝ) = √((1 / 2 : ℝ) ^ 2) by
          rw [Real.sqrt_sq (by norm_num)], ← Real.sqrt_mul (by positivity)]
        congr 1
        field_simp
        ring
      rw [hfac_eq]
      exact mul_le_mul_of_nonneg_left (hhalf_le.trans hexp_lb) (by positivity)
  · rw [choose_mul_exp_neg_binEntropy_eq hj hk]
    have hlog_ub : Real.log (Stirling.stirlingSeq n /
        (Stirling.stirlingSeq j * Stirling.stirlingSeq k)) ≤ -Real.log √Real.pi := by
      rw [hratio_log]
      have h12 : 1 / (12 * (n : ℝ)) ≤ 1 / (12 * (j : ℝ) + 1) + 1 / (12 * (k : ℝ) + 1) := by
        have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.2 hj
        have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
        have hn_eq : (n : ℝ) = j + k := by exact_mod_cast hjk.symm
        have hd_n : (0 : ℝ) < 12 * n := by positivity
        have hd_j : (0 : ℝ) < 12 * j + 1 := by positivity
        have hd_k : (0 : ℝ) < 12 * k + 1 := by positivity
        rw [div_add_div _ _ hd_j.ne' hd_k.ne', div_le_div_iff₀ hd_n (mul_pos hd_j hd_k)]
        nlinarith
      linarith [hr_n.2, hr_j.1, hr_k.1]
    have hratio_pos : 0 < Stirling.stirlingSeq n /
        (Stirling.stirlingSeq j * Stirling.stirlingSeq k) := by positivity
    have hexp_ub : Stirling.stirlingSeq n /
        (Stirling.stirlingSeq j * Stirling.stirlingSeq k) ≤ 1 / √Real.pi := by
      have h := Real.exp_le_exp.2 hlog_ub
      rw [Real.exp_log hratio_pos, Real.exp_neg, Real.exp_log (by positivity), ← one_div] at h
      exact h
    have hfac_eq : √((n : ℝ) / (2 * Real.pi * (j : ℝ) * (k : ℝ))) =
        √((n : ℝ) / (2 * (j : ℝ) * (k : ℝ))) * (1 / √Real.pi) := by
      rw [one_div, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp
    rw [hfac_eq]
    exact mul_le_mul_of_nonneg_left hexp_ub (by positivity)

/-- **Gallager's binomial coefficient bounds (in bits with base-2 power)**: for $j \ge 1$ and
$n - j \ge 1$,
$\sqrt{\frac{n}{8 j (n - j)}} \le \binom{n}{j} 2^{-n h_b(j/n)} \le
\sqrt{\frac{n}{2 \pi j (n - j)}}$. -/
theorem gallager_choose_binEntropy2_rpow_bounds {n j : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ n - j) :
    √((n : ℝ) / (8 * (j : ℝ) * (n - j : ℕ))) ≤
        (n.choose j : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * binEntropy2 ((j : ℝ) / n)) ∧
      (n.choose j : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * binEntropy2 ((j : ℝ) / n)) ≤
        √((n : ℝ) / (2 * Real.pi * (j : ℝ) * (n - j : ℕ))) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hrpow : (2 : ℝ) ^ (-(n : ℝ) * binEntropy2 ((j : ℝ) / n)) =
      Real.exp (-(n : ℝ) * Real.binEntropy ((j : ℝ) / n)) := by
    rw [Real.rpow_def_of_pos two_pos, binEntropy2_def]
    congr 1
    field_simp [hlog2]
  rw [hrpow]
  exact gallager_choose_binEntropy_bounds hj hk

/-- **Base-mismatch counterexample at $n = 2, j = 1$**: mixing base-$e$ exponentiation with
base-$2$ binary entropy `InformationTheory.binEntropy2` violates the lower bound in Gallager's
binomial inequality. -/
theorem gallager_exp_binEntropy2_counterexample :
    (Nat.choose 2 1 : ℝ) * Real.exp (-2 * binEntropy2 (1 / 2)) <
      √((2 : ℝ) / (8 * 1 * (2 - 1))) := by
  rw [Nat.choose_one_right, one_div, binEntropy2_two_inv, mul_one]
  have hsqrt : √((2 : ℝ) / (8 * 1 * (2 - 1))) = 1 / 2 := by
    rw [show ((2 : ℝ) / (8 * 1 * (2 - 1))) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  have hexp : Real.exp (-2) < 1 / 4 := by
    rw [show (-2 : ℝ) = ((2 : ℕ) : ℝ) * (-1) by ring, Real.exp_nat_mul]
    have h1 := Real.exp_neg_one_lt_half
    have h2 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
    nlinarith
  norm_num at hexp ⊢
  linarith

/-! ### Section 2: Hypergeometric exponential moments and uniform permutation averaging -/

/-- Two-sided hypergeometric exponential moment of `hDNats`:
$\sum_{j = \max(0, V - n)}^{\min(n, V)} \exp\bigl(n\,h_{D,\mathrm{nats}}(\frac{V - j}{n},
\frac{j}{n})\bigr)\frac{\binom{n}{j}\binom{n}{V - j}}{\binom{2n}{V}}$. -/
def hypergeomExpHDNats (n V : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc (V - n) (min n V),
    Real.exp ((n : ℝ) * hDNats (((V - j : ℕ) : ℝ) / n) ((j : ℝ) / n)) *
      ((n.choose j * n.choose (V - j) : ℕ) : ℝ) / ((2 * n).choose V : ℝ)

/-- Definitional unfolding of `hypergeomExpHDNats`. -/
lemma hypergeomExpHDNats_def (n V : ℕ) :
    hypergeomExpHDNats n V =
      ∑ j ∈ Finset.Icc (V - n) (min n V),
        Real.exp ((n : ℝ) * hDNats (((V - j : ℕ) : ℝ) / n) ((j : ℝ) / n)) *
          ((n.choose j * n.choose (V - j) : ℕ) : ℝ) / ((2 * n).choose V : ℝ) := by rfl

/-- One-sided hypergeometric exponential moment of `hDNatsPos`:
$\sum_{j = \max(0, V - n)}^{\min(n, V)} \exp\bigl(n\,h_{D,\mathrm{nats}}^+(\frac{V - j}{n},
\frac{j}{n})\bigr)\frac{\binom{n}{j}\binom{n}{V - j}}{\binom{2n}{V}}$. -/
def hypergeomExpHDNatsPos (n V : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc (V - n) (min n V),
    Real.exp ((n : ℝ) * hDNatsPos (((V - j : ℕ) : ℝ) / n) ((j : ℝ) / n)) *
      ((n.choose j * n.choose (V - j) : ℕ) : ℝ) / ((2 * n).choose V : ℝ)

/-- Definitional unfolding of `hypergeomExpHDNatsPos`. -/
lemma hypergeomExpHDNatsPos_def (n V : ℕ) :
    hypergeomExpHDNatsPos n V =
      ∑ j ∈ Finset.Icc (V - n) (min n V),
        Real.exp ((n : ℝ) * hDNatsPos (((V - j : ℕ) : ℝ) / n) ((j : ℝ) / n)) *
          ((n.choose j * n.choose (V - j) : ℕ) : ℝ) / ((2 * n).choose V : ℝ) := by rfl

/-- At $V = 0$, the two-sided hypergeometric moment equals `1`. -/
@[simp, grind =]
theorem hypergeomExpHDNats_zero_right (n : ℕ) : hypergeomExpHDNats n 0 = 1 := by
  simp [hypergeomExpHDNats]

/-- At $V = 0$, the one-sided hypergeometric moment equals `1`. -/
@[simp, grind =]
theorem hypergeomExpHDNatsPos_zero_right (n : ℕ) : hypergeomExpHDNatsPos n 0 = 1 := by
  simp [hypergeomExpHDNatsPos]

/-- At $V = 2 n$, the two-sided hypergeometric moment equals `1`. -/
@[simp, grind =]
theorem hypergeomExpHDNats_two_mul_right (n : ℕ) : hypergeomExpHDNats n (2 * n) = 1 := by
  have hsub : 2 * n - n = n := by omega
  have hmin : min n (2 * n) = n := by omega
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [hypergeomExpHDNats]
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn0
    simp [hypergeomExpHDNats, hsub, hmin, div_self hn_ne]

/-- At $V = 2 n$, the one-sided hypergeometric moment equals `1`. -/
@[simp, grind =]
theorem hypergeomExpHDNatsPos_two_mul_right (n : ℕ) : hypergeomExpHDNatsPos n (2 * n) = 1 := by
  have hsub : 2 * n - n = n := by omega
  have hmin : min n (2 * n) = n := by omega
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [hypergeomExpHDNatsPos]
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn0
    simp [hypergeomExpHDNatsPos, hsub, hmin, div_self hn_ne]

private lemma sum_hypergeom_weights_eq_one {n V : ℕ} (hV : V ≤ 2 * n) :
    ∑ j ∈ Finset.Icc (V - n) (min n V),
      ((n.choose j * n.choose (V - j) : ℕ) : ℝ) / ((2 * n).choose V : ℝ) = 1 := by
  have hpos : (0 : ℝ) < (2 * n).choose V := Nat.cast_pos.2 (Nat.choose_pos hV)
  rw [← Finset.sum_div, div_eq_one_iff_eq hpos.ne']
  norm_cast
  have hvand := Nat.add_choose_eq n n V
  rw [← two_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hvand
  dsimp only at hvand
  rw [hvand]
  have hsub : Finset.Icc (V - n) (min n V) ⊆ Finset.range V.succ := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_range]
    omega
  refine Finset.sum_subset (f := fun j ↦ n.choose j * n.choose (V - j)) hsub
    (fun j hj hnot ↦ ?_)
  rw [Finset.mem_range] at hj
  rw [Finset.mem_Icc, not_and_or, not_le] at hnot
  rcases hnot with hlt | hgt
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < V - j), mul_zero]
  · have : n < j := by omega
    rw [Nat.choose_eq_zero_of_lt this, zero_mul]

/-- Exact affine relation between the one-sided and two-sided hypergeometric exponential moments:
`hypergeomExpHDNatsPos n V = (hypergeomExpHDNats n V + 1) / 2` for all $V \le 2 n$. -/
theorem hypergeomExpHDNatsPos_eq_add_one_div_two {n V : ℕ} (hV : V ≤ 2 * n) :
    hypergeomExpHDNatsPos n V = (hypergeomExpHDNats n V + 1) / 2 := by
  have hbij : ∀ (f : ℕ → ℝ),
      ∑ j ∈ Finset.Icc (V - n) (min n V), f (V - j) =
        ∑ j ∈ Finset.Icc (V - n) (min n V), f j := by
    intro f
    refine Finset.sum_bij (fun j _ ↦ V - j) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
      (fun k hk ↦ ⟨V - k, ?_, ?_⟩) (fun _ _ ↦ rfl)
    · rw [Finset.mem_Icc] at hj ⊢; omega
    · rw [Finset.mem_Icc] at hj₁ hj₂; omega
    · rw [Finset.mem_Icc] at hk ⊢; omega
    · rw [Finset.mem_Icc] at hk; omega
  have h2 : 2 * hypergeomExpHDNatsPos n V =
      hypergeomExpHDNats n V +
        ∑ j ∈ Finset.Icc (V - n) (min n V),
          ((n.choose j * n.choose (V - j) : ℕ) : ℝ) / ((2 * n).choose V : ℝ) := by
    rw [two_mul]
    conv_lhs =>
      rhs
      rw [hypergeomExpHDNatsPos,
        ← hbij (fun j ↦ Real.exp ((n : ℝ) * hDNatsPos (((V - j : ℕ) : ℝ) / n) ((j : ℝ) / n)) *
          ((n.choose j * n.choose (V - j) : ℕ) : ℝ) / ((2 * n).choose V : ℝ))]
    rw [hypergeomExpHDNatsPos, ← Finset.sum_add_distrib, hypergeomExpHDNats,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hvj : V - (V - j) = j := by omega
    rw [hvj, Nat.mul_comm (n.choose (V - j)) (n.choose j)]
    set x' : ℝ := ((V - j : ℕ) : ℝ) / n
    set x : ℝ := (j : ℝ) / n
    have hexp_pair : Real.exp ((n : ℝ) * hDNatsPos x' x) + Real.exp ((n : ℝ) * hDNatsPos x x') =
        Real.exp ((n : ℝ) * hDNats x' x) + 1 := by
      rcases lt_trichotomy x x' with hlt | heq | hgt
      · rw [hDNatsPos_eq_of_le hlt.le, hDNatsPos_eq_zero_of_lt hlt, mul_zero, Real.exp_zero]
      · rw [heq, hDNatsPos_self, hDNats_self, mul_zero, Real.exp_zero]
      · rw [hDNatsPos_eq_zero_of_lt hgt, hDNatsPos_eq_of_le hgt.le, mul_zero, Real.exp_zero,
          hDNats_comm x x', add_comm]
    calc Real.exp ((n : ℝ) * hDNatsPos x' x) * ((n.choose j * n.choose (V - j) : ℕ) : ℝ) /
            ((2 * n).choose V : ℝ) +
          Real.exp ((n : ℝ) * hDNatsPos x x') * ((n.choose j * n.choose (V - j) : ℕ) : ℝ) /
            ((2 * n).choose V : ℝ)
        = (Real.exp ((n : ℝ) * hDNatsPos x' x) + Real.exp ((n : ℝ) * hDNatsPos x x')) *
            ((n.choose j * n.choose (V - j) : ℕ) : ℝ) / ((2 * n).choose V : ℝ) := by ring
      _ = (Real.exp ((n : ℝ) * hDNats x' x) + 1) *
            ((n.choose j * n.choose (V - j) : ℕ) : ℝ) / ((2 * n).choose V : ℝ) := by
          rw [hexp_pair]
      _ = _ := by ring
  rw [sum_hypergeom_weights_eq_one hV] at h2
  linarith

/-- Complement symmetry `hypergeomExpHDNats n (2 * n - V) = hypergeomExpHDNats n V`. -/
theorem hypergeomExpHDNats_two_mul_sub {n V : ℕ} (hV : V ≤ 2 * n) :
    hypergeomExpHDNats n (2 * n - V) = hypergeomExpHDNats n V := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have hV0 : V = 0 := by omega
    subst hV0; simp
  rw [hypergeomExpHDNats, hypergeomExpHDNats]
  refine Finset.sum_bij (fun k _ ↦ n - k) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
    (fun j hj ↦ ⟨n - j, ?_, ?_⟩) (fun k hk ↦ ?_)
  · rw [Finset.mem_Icc] at hk ⊢; omega
  · rw [Finset.mem_Icc] at hk₁ hk₂; omega
  · rw [Finset.mem_Icc] at hj ⊢; omega
  · rw [Finset.mem_Icc] at hj; omega
  · rw [Finset.mem_Icc] at hk
    have hk_le_n : k ≤ n := by omega
    have hrem : 2 * n - V - k = n - (V - (n - k)) := by omega
    have hvj_le_n : V - (n - k) ≤ n := by omega
    have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn0
    have harg1 : (((2 * n - V - k : ℕ) : ℝ) / n) = 1 - ((V - (n - k) : ℕ) : ℝ) / n := by
      rw [hrem, Nat.cast_sub hvj_le_n, sub_div, div_self hn_pos]
    have harg2 : (k : ℝ) / n = 1 - ((n - k : ℕ) : ℝ) / n := by
      rw [Nat.cast_sub hk_le_n, sub_div, div_self hn_pos]; ring
    rw [harg1, harg2, hDNats_one_sub, hrem, Nat.choose_symm hvj_le_n,
      ← Nat.choose_symm hk_le_n, Nat.choose_symm hV]

/-- Complement symmetry `hypergeomExpHDNatsPos n (2 * n - V) = hypergeomExpHDNatsPos n V`. -/
theorem hypergeomExpHDNatsPos_two_mul_sub {n V : ℕ} (hV : V ≤ 2 * n) :
    hypergeomExpHDNatsPos n (2 * n - V) = hypergeomExpHDNatsPos n V := by
  rw [hypergeomExpHDNatsPos_eq_add_one_div_two (by omega),
    hypergeomExpHDNatsPos_eq_add_one_div_two hV, hypergeomExpHDNats_two_mul_sub hV]

/-- Number of `true` entries of `e` among the first `n` indices of `Fin (2 * n)` after applying a
permutation `π`. -/
def firstHalfTrueCount (n : ℕ) (e : Fin (2 * n) → Bool) (π : Equiv.Perm (Fin (2 * n))) : ℕ :=
  #{i : Fin n | e (π (Fin.castLE (by omega) i)) = true}

/-- Definitional unfolding of `firstHalfTrueCount`. -/
lemma firstHalfTrueCount_def (n : ℕ) (e : Fin (2 * n) → Bool) (π : Equiv.Perm (Fin (2 * n))) :
    firstHalfTrueCount n e π = #{i : Fin n | e (π (Fin.castLE (by omega) i)) = true} := by rfl

/-- Number of `true` entries of `e` among the last `n` indices of `Fin (2 * n)` after applying a
permutation `π`. -/
def secondHalfTrueCount (n : ℕ) (e : Fin (2 * n) → Bool) (π : Equiv.Perm (Fin (2 * n))) : ℕ :=
  #{i : Fin n | e (π ((Fin.natAdd n i).cast (Nat.two_mul n).symm)) = true}

/-- Definitional unfolding of `secondHalfTrueCount`. -/
lemma secondHalfTrueCount_def (n : ℕ) (e : Fin (2 * n) → Bool) (π : Equiv.Perm (Fin (2 * n))) :
    secondHalfTrueCount n e π =
      #{i : Fin n | e (π ((Fin.natAdd n i).cast (Nat.two_mul n).symm)) = true} := by rfl

private def firstHalfFinset (n : ℕ) : Finset (Fin (2 * n)) :=
  Finset.univ.map ⟨fun i : Fin n ↦ Fin.castLE (by omega) i,
    fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩

private lemma mem_firstHalfFinset_iff {n : ℕ} (k : Fin (2 * n)) :
    k ∈ firstHalfFinset n ↔ k.val < n := by
  simp only [firstHalfFinset, Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.isLt, fun hk ↦ ⟨⟨k.val, hk⟩, Fin.ext rfl⟩⟩

private lemma card_firstHalfFinset (n : ℕ) : #(firstHalfFinset n) = n := by
  simp [firstHalfFinset]

private lemma firstHalfTrueCount_add_secondHalfTrueCount (n : ℕ) (e : Fin (2 * n) → Bool)
    (π : Equiv.Perm (Fin (2 * n))) :
    firstHalfTrueCount n e π + secondHalfTrueCount n e π =
      #{k : Fin (2 * n) | e k = true} := by
  set E := Finset.univ.filter (fun k : Fin (2 * n) ↦ e k = true)
  set P := Finset.univ.filter (fun k : Fin (2 * n) ↦ e (π k) = true)
  have hP_card : #P = #E := by
    refine Finset.card_bij (fun k _ ↦ π k) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ π.injective h)
      (fun y hy ↦ ⟨π.symm y, ?_, π.apply_symm_apply y⟩)
    · simp only [P, E, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk
    · simp only [P, E, Finset.mem_filter, Finset.mem_univ, true_and, π.apply_symm_apply] at hy ⊢
      exact hy
  have h1 : firstHalfTrueCount n e π = #(P ∩ firstHalfFinset n) := by
    rw [firstHalfTrueCount]
    refine Finset.card_bij (fun i _ ↦ Fin.castLE (by omega) i) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)) (fun k hk ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [P, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_firstHalfFinset_iff]
      exact ⟨hi, i.isLt⟩
    · simp only [P, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_firstHalfFinset_iff] at hk
      exact ⟨⟨k.val, hk.2⟩, by simp [hk.1], Fin.ext rfl⟩
  have h2 : secondHalfTrueCount n e π = #(P \ firstHalfFinset n) := by
    rw [secondHalfTrueCount]
    refine Finset.card_bij (fun i _ ↦ (Fin.natAdd n i).cast (Nat.two_mul n).symm)
      (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun k hk ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [P, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_firstHalfFinset_iff, Fin.val_cast, Fin.val_natAdd]
      exact ⟨hi, by omega⟩
    · simp only [P, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_firstHalfFinset_iff] at hk
      have hk_ge : n ≤ k.val := by omega
      refine ⟨⟨k.val - n, by omega⟩, ?_, Fin.ext (by simp; omega)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      convert hk.1
      ext
      simp
      omega
  rw [h1, h2, Finset.card_inter_add_card_sdiff, hP_card]

private lemma firstHalfTrueCount_eq_card_inter_map (n : ℕ) (e : Fin (2 * n) → Bool)
    (π : Equiv.Perm (Fin (2 * n))) :
    firstHalfTrueCount n e π =
      #((firstHalfFinset n).map π.toEmbedding ∩
        Finset.univ.filter (fun k : Fin (2 * n) ↦ e k = true)) := by
  rw [firstHalfTrueCount]
  refine Finset.card_bij (fun i _ ↦ π (Fin.castLE (by omega) i)) (fun i hi ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val (π.injective h)))
    (fun y hy ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_inter, Finset.mem_map, Equiv.toEmbedding_apply, mem_firstHalfFinset_iff,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨Fin.castLE (by omega) i, i.isLt, rfl⟩, hi⟩
  · simp only [Finset.mem_inter, Finset.mem_map, Equiv.toEmbedding_apply, mem_firstHalfFinset_iff,
      Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨⟨x, hx, rfl⟩, hy_e⟩ := hy
    exact ⟨⟨x.val, hx⟩, by simpa [Fin.ext_iff] using hy_e, congrArg π (Fin.ext rfl)⟩

private def permSplitEquiv {α : Type*} [Fintype α] [DecidableEq α] (L S : Finset α) :
    {π : Equiv.Perm α // L.map π.toEmbedding = S} ≃
      ({x // x ∈ L} ≃ {y // y ∈ S}) × ({x // x ∈ Lᶜ} ≃ {y // y ∈ Sᶜ}) where
  toFun := fun ⟨π, hπ⟩ ↦
    ({ toFun := fun ⟨x, hx⟩ ↦ ⟨π x, hπ ▸ Finset.mem_map_of_mem π.toEmbedding hx⟩
       invFun := fun ⟨y, hy⟩ ↦ ⟨π.symm y, by
         obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 (hπ.symm ▸ hy)
         simpa using hx⟩
       left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (π.symm_apply_apply x)
       right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (π.apply_symm_apply y) },
     { toFun := fun ⟨x, hx⟩ ↦ ⟨π x, by
         rw [Finset.mem_compl] at hx ⊢
         intro hmem
         obtain ⟨x', hx', hx'eq⟩ := Finset.mem_map.1 (hπ.symm ▸ hmem)
         exact hx (π.injective hx'eq ▸ hx')⟩
       invFun := fun ⟨y, hy⟩ ↦ ⟨π.symm y, by
         rw [Finset.mem_compl] at hy ⊢
         intro hmem
         exact hy (hπ ▸ Finset.mem_map.2 ⟨π.symm y, hmem, π.apply_symm_apply y⟩)⟩
       left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (π.symm_apply_apply x)
       right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (π.apply_symm_apply y) })
  invFun := fun ⟨e₁, e₂⟩ ↦
    ⟨{ toFun := fun x ↦ if hx : x ∈ L then (e₁ ⟨x, hx⟩).1 else (e₂ ⟨x, Finset.mem_compl.2 hx⟩).1
       invFun := fun y ↦ if hy : y ∈ S then (e₁.symm ⟨y, hy⟩).1
         else (e₂.symm ⟨y, Finset.mem_compl.2 hy⟩).1
       left_inv := fun x ↦ by
         by_cases hx : x ∈ L
         · have hy : (e₁ ⟨x, hx⟩).1 ∈ S := (e₁ ⟨x, hx⟩).2
           simp [hx, hy]
         · have hy : (e₂ ⟨x, Finset.mem_compl.2 hx⟩).1 ∉ S :=
             Finset.mem_compl.1 (e₂ ⟨x, Finset.mem_compl.2 hx⟩).2
           simp [hx, hy]
       right_inv := fun y ↦ by
         by_cases hy : y ∈ S
         · have hx : (e₁.symm ⟨y, hy⟩).1 ∈ L := (e₁.symm ⟨y, hy⟩).2
           simp [hy, hx]
         · have hx : (e₂.symm ⟨y, Finset.mem_compl.2 hy⟩).1 ∉ L :=
             Finset.mem_compl.1 (e₂.symm ⟨y, Finset.mem_compl.2 hy⟩).2
           simp [hy, hx] },
     by
       ext y
       simp only [Finset.mem_map, Equiv.toEmbedding_apply, Equiv.coe_fn_mk]
       constructor
       · rintro ⟨x, hx, rfl⟩
         simp [hx]
       · intro hy
         refine ⟨(e₁.symm ⟨y, hy⟩).1, (e₁.symm ⟨y, hy⟩).2, ?_⟩
         have hx : (e₁.symm ⟨y, hy⟩).1 ∈ L := (e₁.symm ⟨y, hy⟩).2
         simp [hx]⟩
  left_inv := fun ⟨_, _⟩ ↦ by
    ext x
    by_cases hx : x ∈ L <;> simp
  right_inv := fun ⟨_, _⟩ ↦ by
    ext ⟨x, hx⟩
    · simp
    · simp [Finset.mem_compl.1 hx]

private lemma card_perm_map_eq (n : ℕ) {S : Finset (Fin (2 * n))} (hS : #S = n) :
    #{π : Equiv.Perm (Fin (2 * n)) | (firstHalfFinset n).map π.toEmbedding = S} =
      n.factorial * n.factorial := by
  have hcardL : Fintype.card {x // x ∈ firstHalfFinset n} = n := by
    rw [Fintype.card_coe, card_firstHalfFinset]
  have hcardS : Fintype.card {y // y ∈ S} = n := by
    rw [Fintype.card_coe, hS]
  have hcardLc : Fintype.card {x // x ∈ (firstHalfFinset n)ᶜ} = n := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, card_firstHalfFinset]
    omega
  have hcardSc : Fintype.card {y // y ∈ Sᶜ} = n := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hS]
    omega
  have eqv1 : {x // x ∈ firstHalfFinset n} ≃ {y // y ∈ S} :=
    Fintype.equivOfCardEq (hcardL.trans hcardS.symm)
  have eqv2 : {x // x ∈ (firstHalfFinset n)ᶜ} ≃ {y // y ∈ Sᶜ} :=
    Fintype.equivOfCardEq (hcardLc.trans hcardSc.symm)
  have heq_sub :
      Fintype.card {π : Equiv.Perm (Fin (2 * n)) // (firstHalfFinset n).map π.toEmbedding = S} =
        n.factorial * n.factorial := by
    rw [Fintype.card_congr (permSplitEquiv (firstHalfFinset n) S), Fintype.card_prod,
      Fintype.card_equiv eqv1, Fintype.card_equiv eqv2, hcardL, hcardLc]
  rw [← heq_sub]
  change ((Finset.univ.filter
    (fun π : Equiv.Perm (Fin (2 * n)) ↦ (firstHalfFinset n).map π.toEmbedding = S)).card) =
    Fintype.card {π : Equiv.Perm (Fin (2 * n)) // (firstHalfFinset n).map π.toEmbedding = S}
  rw [← Fintype.card_coe]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma card_powersetCard_inter_eq {α : Type*} [Fintype α] [DecidableEq α]
    (E : Finset α) (n j : ℕ) (hj : j ≤ n) :
    #{S ∈ (Finset.univ : Finset α).powersetCard n | #(S ∩ E) = j} =
      E.card.choose j * (Fintype.card α - E.card).choose (n - j) := by
  have hc : (Eᶜ : Finset α).card = Fintype.card α - E.card := Finset.card_compl E
  rw [← hc, ← Finset.card_powersetCard j E, ← Finset.card_powersetCard (n - j) Eᶜ,
    ← Finset.card_product]
  refine Finset.card_bij (fun S _ ↦ (S ∩ E, S ∩ Eᶜ)) (fun S hS ↦ ?_) (fun S₁ _ S₂ _ h ↦ ?_)
    (fun p hp ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_powersetCard_univ] at hS
    simp only [Finset.mem_product, Finset.mem_powersetCard]
    refine ⟨⟨Finset.inter_subset_right, hS.2⟩, ⟨Finset.inter_subset_right, ?_⟩⟩
    have hadd := Finset.card_inter_add_card_sdiff S E
    rw [Finset.sdiff_eq_inter_compl] at hadd
    omega
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp at h1 h2
    calc S₁ = (S₁ ∩ E) ∪ (S₁ ∩ Eᶜ) := by simp
      _ = (S₂ ∩ E) ∪ (S₂ ∩ Eᶜ) := by rw [h1, h2]
      _ = S₂ := by simp
  · simp only [Finset.mem_product, Finset.mem_powersetCard] at hp
    have hdisj : Disjoint p.1 p.2 :=
      Disjoint.mono hp.1.1 hp.2.1 disjoint_compl_right
    have hinter : (p.1 ∪ p.2) ∩ E = p.1 := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨h12, hxE⟩ ↦ h12.elim id fun hx2 ↦
          False.elim ((Finset.mem_compl.1 (hp.2.1 hx2)) hxE),
        fun hx1 ↦ ⟨Or.inl hx1, hp.1.1 hx1⟩⟩
    have hinter_c : (p.1 ∪ p.2) ∩ Eᶜ = p.2 := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_compl]
      exact ⟨fun ⟨h12, hxEc⟩ ↦ h12.elim (fun hx1 ↦ False.elim (hxEc (hp.1.1 hx1))) id,
        fun hx2 ↦ ⟨Or.inr hx2, Finset.mem_compl.1 (hp.2.1 hx2)⟩⟩
    refine ⟨p.1 ∪ p.2, ?_, Prod.ext hinter hinter_c⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard_univ]
    rw [Finset.card_union_of_disjoint hdisj, hp.1.2, hp.2.2, Nat.add_sub_of_le hj, hinter,
      hp.1.2]
    exact ⟨rfl, rfl⟩

private lemma permAvg_fn_eq_hypergeom_sum (n : ℕ) (e : Fin (2 * n) → Bool) (F : ℕ → ℕ → ℝ) :
    let V := #{k : Fin (2 * n) | e k = true}
    (Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin (2 * n)),
          F (secondHalfTrueCount n e π) (firstHalfTrueCount n e π) =
      ∑ j ∈ Finset.Icc (V - n) (min n V),
        F (V - j) j * ((n.choose j * n.choose (V - j) : ℕ) : ℝ) / ((2 * n).choose V : ℝ) := by
  intro V
  set E := Finset.univ.filter (fun k : Fin (2 * n) ↦ e k = true)
  have hV_le : V ≤ 2 * n := by
    simpa [V, Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin (2 * n)))
      (fun k ↦ e k = true)
  have hsecond : ∀ π : Equiv.Perm (Fin (2 * n)),
      secondHalfTrueCount n e π = V - firstHalfTrueCount n e π := by
    intro π
    have h := firstHalfTrueCount_add_secondHalfTrueCount n e π
    omega
  simp_rw [hsecond, firstHalfTrueCount_eq_card_inter_map]
  have hmaps : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin (2 * n)))),
      (firstHalfFinset n).map π.toEmbedding ∈
        (Finset.univ : Finset (Fin (2 * n))).powersetCard n := by
    intro π _
    rw [Finset.mem_powersetCard_univ, Finset.card_map, card_firstHalfFinset]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hstep1 : ∑ S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard n,
      ∑ π ∈ Finset.univ.filter
          (fun π : Equiv.Perm (Fin (2 * n)) ↦ (firstHalfFinset n).map π.toEmbedding = S),
        F (V - #((firstHalfFinset n).map π.toEmbedding ∩ E))
          #((firstHalfFinset n).map π.toEmbedding ∩ E) =
      ((n.factorial * n.factorial : ℕ) : ℝ) *
        ∑ S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard n,
          F (V - #(S ∩ E)) #(S ∩ E) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [Finset.mem_powersetCard_univ] at hS
    have hcongr : ∑ π ∈ Finset.univ.filter
          (fun π : Equiv.Perm (Fin (2 * n)) ↦ (firstHalfFinset n).map π.toEmbedding = S),
        F (V - #((firstHalfFinset n).map π.toEmbedding ∩ E))
          #((firstHalfFinset n).map π.toEmbedding ∩ E) =
        ∑ _π ∈ Finset.univ.filter
          (fun π : Equiv.Perm (Fin (2 * n)) ↦ (firstHalfFinset n).map π.toEmbedding = S),
        F (V - #(S ∩ E)) #(S ∩ E) :=
      Finset.sum_congr rfl fun π hπ ↦ by
        rw [(Finset.mem_filter.1 hπ).2]
    rw [hcongr, Finset.sum_const, card_perm_map_eq n hS, nsmul_eq_mul]
  rw [hstep1]
  have hmaps_j : ∀ S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard n,
      #(S ∩ E) ∈ Finset.Icc (V - n) (min n V) := by
    intro S hS
    rw [Finset.mem_powersetCard_univ] at hS
    rw [Finset.mem_Icc, le_min_iff]
    have h1 : #(S ∩ E) ≤ #S := Finset.card_le_card Finset.inter_subset_left
    have h2 : #(S ∩ E) ≤ #E := Finset.card_le_card Finset.inter_subset_right
    have h3 : #(S ∪ E) ≤ 2 * n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (S ∪ E)
    have h4 := Finset.card_union_add_card_inter S E
    have hE_eq : #E = V := rfl
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_j, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_mem := Finset.mem_Icc.1 hj
  have hj_le_n : j ≤ n := le_trans hj_mem.2 (min_le_left n V)
  have hj_le_V : j ≤ V := le_trans hj_mem.2 (min_le_right n V)
  have hsub_n : V - j ≤ n := by omega
  have hsum_j : ∑ S ∈ ((Finset.univ : Finset (Fin (2 * n))).powersetCard n).filter
        (fun S ↦ #(S ∩ E) = j), F (V - #(S ∩ E)) #(S ∩ E) =
      ((V.choose j * (2 * n - V).choose (n - j) : ℕ) : ℝ) * F (V - j) j := by
    have hcongr : ∑ S ∈ ((Finset.univ : Finset (Fin (2 * n))).powersetCard n).filter
          (fun S ↦ #(S ∩ E) = j), F (V - #(S ∩ E)) #(S ∩ E) =
        ∑ _S ∈ ((Finset.univ : Finset (Fin (2 * n))).powersetCard n).filter
          (fun S ↦ #(S ∩ E) = j), F (V - j) j :=
      Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.1 hS).2]
    rw [hcongr, Finset.sum_const, card_powersetCard_inter_eq E n j hj_le_n, Fintype.card_fin,
      nsmul_eq_mul]
  rw [hsum_j, Fintype.card_perm, Fintype.card_fin]
  have hcomb_nat : n.factorial * n.factorial * (V.choose j * (2 * n - V).choose (n - j)) *
      ((2 * n).choose V) =
      (2 * n).factorial * (n.choose j * n.choose (V - j)) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial hj_le_V
    have h2 := Nat.choose_mul_factorial_mul_factorial (show n - j ≤ 2 * n - V by omega)
    have h3 := Nat.choose_mul_factorial_mul_factorial hV_le
    have h4 := Nat.choose_mul_factorial_mul_factorial hj_le_n
    have h5 := Nat.choose_mul_factorial_mul_factorial hsub_n
    have heq_sub : 2 * n - V - (n - j) = n - (V - j) := by omega
    rw [heq_sub] at h2
    have hden_pos : 0 < j.factorial * (V - j).factorial * (n - j).factorial *
        (n - (V - j)).factorial := by positivity
    have hstep_nat : n.factorial * n.factorial * (V.choose j * (2 * n - V).choose (n - j)) *
        (2 * n).choose V * (j.factorial * (V - j).factorial * (n - j).factorial *
          (n - (V - j)).factorial) =
        (2 * n).factorial * (n.choose j * n.choose (V - j)) *
          (j.factorial * (V - j).factorial * (n - j).factorial * (n - (V - j)).factorial) := by
      calc n.factorial * n.factorial * (V.choose j * (2 * n - V).choose (n - j)) *
            (2 * n).choose V * (j.factorial * (V - j).factorial * (n - j).factorial *
              (n - (V - j)).factorial)
          = ((2 * n).choose V) *
              (V.choose j * j.factorial * (V - j).factorial) *
              ((2 * n - V).choose (n - j) * (n - j).factorial * (n - (V - j)).factorial) *
              (n.factorial * n.factorial) := by ring
        _ = ((2 * n).choose V * V.factorial * (2 * n - V).factorial) *
              (n.factorial * n.factorial) := by
            rw [h1, h2]
        _ = (2 * n).factorial *
              ((n.choose j * j.factorial * (n - j).factorial) *
                (n.choose (V - j) * (V - j).factorial * (n - (V - j)).factorial)) := by
            rw [h3, h4, h5]
        _ = (2 * n).factorial * (n.choose j * n.choose (V - j)) *
              (j.factorial * (V - j).factorial * (n - j).factorial *
                (n - (V - j)).factorial) := by ring
    exact Nat.eq_of_mul_eq_mul_right hden_pos hstep_nat
  have hcomb_real : ((n.factorial * n.factorial : ℕ) : ℝ) *
      ((V.choose j * (2 * n - V).choose (n - j) : ℕ) : ℝ) * (((2 * n).choose V : ℕ) : ℝ) =
      (((2 * n).factorial : ℕ) : ℝ) * ((n.choose j * n.choose (V - j) : ℕ) : ℝ) := by
    exact_mod_cast hcomb_nat
  have hfac_ne : (((2 * n).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hchoose_ne : (((2 * n).choose V : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos hV_le).ne'
  field_simp [hfac_ne, hchoose_ne]
  linear_combination F (V - j) j * hcomb_real

/-- **Uniform permutation average representation of `hypergeomExpHDNats`**: averaging
$\exp(n\,h_{D,\mathrm{nats}}(\hat{L}', \hat{L}))$ over all permutations
$\pi \in S_{2n}$ of a boolean error vector `e` with $V$ errors equals `hypergeomExpHDNats n V`. -/
theorem permAvg_exp_hDNats_eq_hypergeomExpHDNats (n : ℕ) (e : Fin (2 * n) → Bool) :
    (Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin (2 * n)),
          Real.exp ((n : ℝ) *
            hDNats ((secondHalfTrueCount n e π : ℝ) / n)
              ((firstHalfTrueCount n e π : ℝ) / n)) =
      hypergeomExpHDNats n #{k : Fin (2 * n) | e k = true} :=
  permAvg_fn_eq_hypergeom_sum n e fun a b ↦ Real.exp ((n : ℝ) * hDNats ((a : ℝ) / n) ((b : ℝ) / n))

/-- **Uniform permutation average representation of `hypergeomExpHDNatsPos`**: averaging
$\exp(n\,h_{D,\mathrm{nats}}^+(\hat{L}', \hat{L}))$ over all permutations $\pi \in S_{2n}$ of a
boolean error vector `e` with $V$ errors equals `hypergeomExpHDNatsPos n V`. -/
theorem permAvg_exp_hDNatsPos_eq_hypergeomExpHDNatsPos (n : ℕ) (e : Fin (2 * n) → Bool) :
    (Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin (2 * n)),
          Real.exp ((n : ℝ) *
            hDNatsPos ((secondHalfTrueCount n e π : ℝ) / n)
              ((firstHalfTrueCount n e π : ℝ) / n)) =
      hypergeomExpHDNatsPos n #{k : Fin (2 * n) | e k = true} :=
  permAvg_fn_eq_hypergeom_sum n e fun a b ↦
    Real.exp ((n : ℝ) * hDNatsPos ((a : ℝ) / n) ((b : ℝ) / n))

end Papers.arxiv_2402_03254

end
