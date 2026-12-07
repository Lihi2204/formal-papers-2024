module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabee Grewal, Vishnu Iyer, William
   Kretschmer, Daniel Liang, "Agnostic Tomography of Stabilizer Product States",
   arXiv:2404.03813, https://arxiv.org/abs/2404.03813, DOI:
   https://doi.org/10.22331/q-2026-03-13-2027. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03813.Algorithm
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Time and Sample Complexity (Section 3.2), Theorem 1.2, and Concrete Witnesses

This module formalizes Section 3.2 (Time Complexity) and Theorem 1.2 (`thm:main_informal`) of
Grewal–Iyer–Kretschmer–Liang (`arXiv:2404.03813`), together with concrete non-degenerate witnesses
including the 2-qubit GHZ state from Section 1.1 (`main.tex:280`) and a strictly mixed noisy GHZ
state jointly inhabiting the hypotheses of Corollary A.4 and Theorem 1.2.

## Main definitions

* `Papers.arxiv_2404_03813.algGroupBudget` (`f(n, τ, p, δ)` from `main.tex:801`)
* `Papers.arxiv_2404_03813.algSampleComplexity` (copy count of Algorithm 1)
* `Papers.arxiv_2404_03813.algRuntime` (time bound of Algorithm 1, `main.tex:793-795`)
* `Papers.arxiv_2404_03813.ghz2` and `noisyGhz2` (concrete 2-qubit witnesses)

## Main results

* `Papers.arxiv_2404_03813.choose_mClique_k_le` (`main.tex:813-815`)
* `Papers.arxiv_2404_03813.algGroupBudget_quasipoly` (`main.tex:825`)
* `Papers.arxiv_2404_03813.runtime_quasipoly_with_promise` (`main.tex:831`)
* `Papers.arxiv_2404_03813.runtime_quasipoly_bounded_tau` (`main.tex:835`)
* `Papers.arxiv_2404_03813.main_theorem` (Theorem 1.2, `thm:main_informal`, `main.tex:303-315`)
* `Papers.arxiv_2404_03813.stabProdFidelityPure_ghz2` and `ghz2_reduced_qubit0` (`main.tex:280`)
* `Papers.arxiv_2404_03813.witness_alg_correctness_mixed` and `witness_main_theorem`

## References

* S. Grewal, V. Iyer, W. Kretschmer, D. Liang, *Agnostic Tomography of Stabilizer Product States*,
  `arXiv:2404.03813`, DOI `10.22331/q-2026-03-13-2027`, Sections 1.1, 1.2, and 3.2.
-/

public section

namespace Papers.arxiv_2404_03813

open Finset BigOperators
open Cslib.Quantum
open scoped ComplexOrder

/-! ### Elementary combinatorial and analytic bounds -/

/-- Standard binomial upper bound `C(m, k) ≤ (e * m / k)^k` for all `k ≥ 1`. -/
lemma choose_le_exp_mul_div_pow (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (Nat.choose m k : ℝ) ≤ (Real.exp 1 * (m : ℝ) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hdesc : (Nat.choose m k : ℝ) * (k.factorial : ℝ) = (m.descFactorial k : ℝ) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose m k
    have h' : (m.descFactorial k : ℝ) = (k.factorial : ℝ) * (Nat.choose m k : ℝ) := by
      exact_mod_cast h
    linarith
  have hchoose_le : (Nat.choose m k : ℝ) ≤ (m : ℝ) ^ k / (k.factorial : ℝ) := by
    rw [le_div_iff₀ hfac_pos, hdesc]
    exact_mod_cast Nat.descFactorial_le_pow m k
  have hexp_ge : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ (Real.exp 1) ^ k := by
    have hsum := Real.sum_le_exp_of_nonneg hk_pos.le (k + 1)
    have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
    have hterm : (k : ℝ) ^ k / (k.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i => (k : ℝ) ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) hmem
    have hexp_eq : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
      rw [← Real.exp_nat_mul, mul_one]
    exact hterm.trans (hsum.trans_eq hexp_eq)
  have hinv_fac : 1 / (k.factorial : ℝ) ≤ (Real.exp 1 / (k : ℝ)) ^ k := by
    rw [div_pow, div_le_div_iff₀ hfac_pos (pow_pos hk_pos k), one_mul]
    exact (div_le_iff₀ hfac_pos).mp hexp_ge
  calc (Nat.choose m k : ℝ)
      ≤ (m : ℝ) ^ k / (k.factorial : ℝ) := hchoose_le
    _ = (m : ℝ) ^ k * (1 / (k.factorial : ℝ)) := by ring
    _ ≤ (m : ℝ) ^ k * (Real.exp 1 / (k : ℝ)) ^ k :=
        mul_le_mul_of_nonneg_left hinv_fac (by positivity)
    _ = (Real.exp 1 * (m : ℝ) / (k : ℝ)) ^ k := by
        rw [← mul_pow]; congr 1; ring

/-- Elementary exponential bound `(1 + 1 / k)^k ≤ e` for `k ≥ 1`. -/
lemma one_add_inv_pow_le_exp {k : ℕ} (hk : 1 ≤ k) :
    (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have h1 : 1 + 1 / (k : ℝ) ≤ Real.exp (1 / (k : ℝ)) := by
    linarith [Real.add_one_le_exp (1 / (k : ℝ))]
  calc (1 + 1 / (k : ℝ)) ^ k
      ≤ (Real.exp (1 / (k : ℝ))) ^ k := pow_le_pow_left₀ (by positivity) h1 k
    _ = Real.exp ((k : ℝ) * (1 / (k : ℝ))) := (Real.exp_nat_mul _ k).symm
    _ = Real.exp 1 := by congr 1; field_simp [hk_pos.ne']

/-- Combining `C(m, k) ≤ (e m / k)^k` and `(1 + 1/k)^k ≤ e` when `m ≤ (k + 1) / τ^4`. -/
lemma choose_le_exp_mul_pow_of_le {m k : ℕ} (hk : 1 ≤ k) {τ : ℝ} (hτ : 0 < τ)
    (hm : (m : ℝ) ≤ ((k : ℝ) + 1) / τ ^ 4) :
    (Nat.choose m k : ℝ) ≤ Real.exp 1 * (Real.exp 1 / τ ^ 4) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hbase : Real.exp 1 * (m : ℝ) / (k : ℝ) ≤
      (1 + 1 / (k : ℝ)) * (Real.exp 1 / τ ^ 4) := by
    have h1 : Real.exp 1 * (m : ℝ) / (k : ℝ) ≤
        Real.exp 1 * (((k : ℝ) + 1) / τ ^ 4) / (k : ℝ) := by gcongr
    refine h1.trans_eq ?_
    field_simp [hk_pos.ne', hτ.ne']
  calc (Nat.choose m k : ℝ)
      ≤ (Real.exp 1 * (m : ℝ) / (k : ℝ)) ^ k := choose_le_exp_mul_div_pow m hk
    _ ≤ ((1 + 1 / (k : ℝ)) * (Real.exp 1 / τ ^ 4)) ^ k :=
        pow_le_pow_left₀ (by positivity) hbase k
    _ = (1 + 1 / (k : ℝ)) ^ k * (Real.exp 1 / τ ^ 4) ^ k := mul_pow _ _ k
    _ ≤ Real.exp 1 * (Real.exp 1 / τ ^ 4) ^ k :=
        mul_le_mul_of_nonneg_right (one_add_inv_pow_le_exp hk) (by positivity)

/-! ### Section 3.2: Algorithm 1 resource definitions -/

/-- Candidate-group budget `f(n, τ, p, δ) = m_outer * C(m_clique, k) * 3^t` (`main.tex:801`). -/
noncomputable def algGroupBudget (P : AlgParams) : ℝ :=
  (P.mOuter : ℝ) * (Nat.choose P.mClique P.k : ℝ) * (3 : ℝ) ^ P.t

/-- Link between the actual candidate-group finset size and `algGroupBudget`. -/
lemma card_allCandidateGroups_le_algGroupBudget {n : ℕ} (P : AlgParams) (ht : 0 ≤ P.t)
    (Ws : Fin P.mOuter → Fin P.mClique → WeylIndex n) :
    (#(allCandidateGroups P Ws) : ℝ) ≤ algGroupBudget P := by
  have hnat : (#(allCandidateGroups P Ws) : ℝ) ≤
      (P.mOuter : ℝ) * (Nat.choose P.mClique P.k : ℝ) * (3 : ℝ) ^ ⌊P.t⌋₊ := by
    exact_mod_cast card_allCandidateGroups_le P Ws
  have h3 : ((3 : ℝ) ^ ⌊P.t⌋₊) ≤ (3 : ℝ) ^ P.t := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le ht)
  refine hnat.trans ?_
  dsimp only [algGroupBudget]
  gcongr

/-- Total quantum copy complexity of Algorithm 1:
`4 m_outer m_clique` copies for Bell difference sampling plus at most
`algGroupBudget P * m_est` copies for stabilizer basis estimation. -/
noncomputable def algSampleComplexity (P : AlgParams) : ℝ :=
  4 * (P.mOuter : ℝ) * (P.mClique : ℝ) + algGroupBudget P * (P.mEst : ℝ)

/-- Total runtime bound of Algorithm 1 (`main.tex:793-795`):
`n` time per Bell measurement, `n * k^2` per `k`-clique check, and `n` per stabilizer basis
estimation shot across at most `algGroupBudget P` candidate groups. -/
noncomputable def algRuntime (n : ℕ) (P : AlgParams) : ℝ :=
  (n : ℝ) * (4 * (P.mOuter : ℝ) * (P.mClique : ℝ) +
    algGroupBudget P * ((P.k : ℝ) ^ 2 + (P.mEst : ℝ)))

lemma algSampleComplexity_le_algRuntime {n : ℕ} (hn : 1 ≤ n) (P : AlgParams) :
    algSampleComplexity P ≤ algRuntime n P := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hB : 0 ≤ algGroupBudget P := by dsimp only [algGroupBudget]; positivity
  have hinner : algSampleComplexity P ≤
      4 * (P.mOuter : ℝ) * (P.mClique : ℝ) +
        algGroupBudget P * ((P.k : ℝ) ^ 2 + (P.mEst : ℝ)) := by
    dsimp only [algSampleComplexity]
    nlinarith [sq_nonneg (P.k : ℝ)]
  have hnn : 0 ≤ 4 * (P.mOuter : ℝ) * (P.mClique : ℝ) +
      algGroupBudget P * ((P.k : ℝ) ^ 2 + (P.mEst : ℝ)) := by positivity
  calc algSampleComplexity P
      ≤ 1 * (4 * (P.mOuter : ℝ) * (P.mClique : ℝ) +
          algGroupBudget P * ((P.k : ℝ) ^ 2 + (P.mEst : ℝ))) := by simpa using hinner
    _ ≤ (n : ℝ) * (4 * (P.mOuter : ℝ) * (P.mClique : ℝ) +
          algGroupBudget P * ((P.k : ℝ) ^ 2 + (P.mEst : ℝ))) :=
        mul_le_mul_of_nonneg_right hn1 hnn

/-! ### Section 3.2: Explicit binomial and parameter bounds -/

/-- Exact discrete form of `main.tex:813-815` for any `p ∈ (1/2, 1)`, `n ≥ 1`, `τ ∈ (0, 1)`. -/
theorem choose_mClique_k_le {n : ℕ} (hn : 1 ≤ n) (ε δ : ℝ) {τ p : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hp0 : 1 / 2 < p) (hp1 : p < 1) :
    let P := algParams n ε τ p δ
    (Nat.choose P.mClique P.k : ℝ) ≤ Real.exp 1 * (Real.exp 1 / τ ^ 4) ^ P.k ∧
      (Nat.choose P.mClique P.k : ℝ) ≤
        Real.exp 1 * (Real.exp 1 / τ ^ 4) *
          (2 * (n : ℝ)) ^ (-(4 * Real.logb p (Real.exp 1 / τ))) := by
  intro P
  have hk1 : 1 ≤ P.k := algParams_k_pos n ε τ p δ
  have hm_le : (P.mClique : ℝ) ≤ ((P.k : ℝ) + 1) / τ ^ 4 := by
    rw [show P.mClique = ⌊((P.k : ℝ) + 1) / τ ^ 4⌋₊ from algParams_mClique n ε τ p δ]
    exact Nat.floor_le (by positivity : (0 : ℝ) ≤ ((P.k : ℝ) + 1) / τ ^ 4)
  have hfirst : (Nat.choose P.mClique P.k : ℝ) ≤ Real.exp 1 * (Real.exp 1 / τ ^ 4) ^ P.k :=
    choose_le_exp_mul_pow_of_le hk1 hτ0 hm_le
  refine ⟨hfirst, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h2n_ge2 : (2 : ℝ) ≤ 2 * (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlogp_neg : Real.log p < 0 := Real.log_neg (by linarith) hp1
  have hlogb_gt1 : 1 < Real.logb p (1 / (2 * (n : ℝ))) := by
    rw [Real.logb, one_div, Real.log_inv, lt_div_iff_of_neg hlogp_neg, one_mul]
    have hp_gt : 1 / (2 * (n : ℝ)) < p := by
      have : 1 / (2 * (n : ℝ)) ≤ 1 / 2 := by
        rw [one_div_le_one_div (by positivity) (by norm_num)]
        exact h2n_ge2
      linarith
    have hlog_lt := Real.log_lt_log (by positivity) hp_gt
    rw [one_div, Real.log_inv] at hlog_lt
    exact hlog_lt
  have hk_le : (P.k : ℝ) ≤ Real.logb p (1 / (2 * (n : ℝ))) + 1 := by
    rw [show P.k = max 1 ⌈Real.logb p (1 / (2 * (n : ℝ)))⌉₊ from algParams_k n ε τ p δ]
    have hceil_pos : 1 ≤ ⌈Real.logb p (1 / (2 * (n : ℝ)))⌉₊ :=
      Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
    rw [max_eq_right hceil_pos]
    exact (Nat.ceil_lt_add_one (by linarith)).le
  have hbase_gt1 : 1 < Real.exp 1 / τ ^ 4 := by
    have hτ4_lt1 : τ ^ 4 < 1 := pow_lt_one₀ hτ0.le hτ1 (by norm_num)
    have he1 : 1 < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
    exact (one_lt_div (pow_pos hτ0 4)).mpr (by linarith)
  have hpow_le : (Real.exp 1 / τ ^ 4) ^ P.k ≤
      (Real.exp 1 / τ ^ 4) * (Real.exp 1 / τ ^ 4) ^ Real.logb p (1 / (2 * (n : ℝ))) := by
    rw [← Real.rpow_natCast]
    calc (Real.exp 1 / τ ^ 4) ^ (P.k : ℝ)
        ≤ (Real.exp 1 / τ ^ 4) ^ (Real.logb p (1 / (2 * (n : ℝ))) + 1) :=
          Real.rpow_le_rpow_of_exponent_le hbase_gt1.le hk_le
      _ = (Real.exp 1 / τ ^ 4) ^ Real.logb p (1 / (2 * (n : ℝ))) *
            (Real.exp 1 / τ ^ 4) ^ (1 : ℝ) := Real.rpow_add (by positivity) _ _
      _ = (Real.exp 1 / τ ^ 4) *
            (Real.exp 1 / τ ^ 4) ^ Real.logb p (1 / (2 * (n : ℝ))) := by
          rw [Real.rpow_one, mul_comm]
  have hswap : (Real.exp 1 / τ ^ 4) ^ Real.logb p (1 / (2 * (n : ℝ))) =
      (2 * (n : ℝ)) ^ Real.logb p (τ ^ 4 / Real.exp 1) := by
    rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (by positivity)]
    congr 1
    rw [Real.logb, Real.logb, one_div, Real.log_inv,
      Real.log_div (Real.exp_pos 1).ne' (pow_pos hτ0 4).ne',
      Real.log_div (pow_pos hτ0 4).ne' (Real.exp_pos 1).ne']
    ring
  have hexp_le : Real.logb p (τ ^ 4 / Real.exp 1) ≤ -(4 * Real.logb p (Real.exp 1 / τ)) := by
    rw [Real.logb, Real.logb, Real.log_div (pow_pos hτ0 4).ne' (Real.exp_pos 1).ne',
      Real.log_pow, Real.log_div (Real.exp_pos 1).ne' hτ0.ne', Real.log_exp]
    have hnum : -4 * (1 - Real.log τ) ≤ 4 * Real.log τ - 1 := by linarith
    have hinv_np : (Real.log p)⁻¹ ≤ 0 := inv_nonpos.mpr hlogp_neg.le
    have hmul := mul_le_mul_of_nonpos_right hnum hinv_np
    have h1 : (4 * Real.log τ - 1) / Real.log p = (4 * Real.log τ - 1) * (Real.log p)⁻¹ :=
      div_eq_mul_inv _ _
    have h2 : -(4 * ((1 - Real.log τ) / Real.log p)) =
        (-4 * (1 - Real.log τ)) * (Real.log p)⁻¹ := by ring
    linarith
  have h2n_rpow : (2 * (n : ℝ)) ^ Real.logb p (τ ^ 4 / Real.exp 1) ≤
      (2 * (n : ℝ)) ^ (-(4 * Real.logb p (Real.exp 1 / τ))) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le
  calc (Nat.choose P.mClique P.k : ℝ)
      ≤ Real.exp 1 * (Real.exp 1 / τ ^ 4) ^ P.k := hfirst
    _ ≤ Real.exp 1 *
          ((Real.exp 1 / τ ^ 4) * (Real.exp 1 / τ ^ 4) ^ Real.logb p (1 / (2 * (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos 1).le
    _ = Real.exp 1 * (Real.exp 1 / τ ^ 4) *
          (2 * (n : ℝ)) ^ Real.logb p (τ ^ 4 / Real.exp 1) := by rw [hswap]; ring
    _ ≤ Real.exp 1 * (Real.exp 1 / τ ^ 4) *
          (2 * (n : ℝ)) ^ (-(4 * Real.logb p (Real.exp 1 / τ))) := by gcongr

/-! ### Helper log bounds for `p = 2 / 3` -/

private lemma log_two_gt_half : (1 : ℝ) / 2 < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

private lemma log_inv_delta_ge_half {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    (1 : ℝ) / 2 < Real.log (1 / δ) := by
  have h2 : (2 : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ0).mpr (by linarith)
  exact log_two_gt_half.trans_le (Real.log_le_log two_pos h2)

private lemma log_four_thirds_ge : (1 : ℝ) / 4 ≤ Real.log (4 / 3) := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 4 by norm_num)
  have hinv : Real.log (4 / 3) = -Real.log (3 / 4) := by
    rw [← Real.log_inv]; norm_num
  linarith

private lemma log_three_halves_ge : (1 : ℝ) / 3 ≤ Real.log (3 / 2) := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 / 3 by norm_num)
  have hinv : Real.log (3 / 2) = -Real.log (2 / 3) := by
    rw [← Real.log_inv]; norm_num
  linarith

private lemma algParams_mOuter_le (n : ℕ) (ε τ p : ℝ) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ((algParams n ε τ p δ).mOuter : ℝ) ≤ 10 * Real.log (1 / δ) := by
  rw [algParams_mOuter]
  have hL : (1 : ℝ) / 2 < Real.log (1 / δ) := log_inv_delta_ge_half hδ0 hδ1
  have hlog_eq : Real.logb (3 / 4) (δ / 2) = Real.log (2 / δ) / Real.log (4 / 3) := by
    rw [Real.logb]
    have h1 : Real.log (δ / 2) = -Real.log (2 / δ) := by
      rw [← Real.log_inv]; congr 1; field_simp [hδ0.ne']
    have h2 : Real.log (3 / 4) = -Real.log (4 / 3) := by
      rw [← Real.log_inv]; norm_num
    rw [h1, h2, neg_div_neg_eq]
  have hlog2d : Real.log (2 / δ) ≤ 2 * Real.log (1 / δ) := by
    rw [show (2 : ℝ) / δ = 2 * (1 / δ) by ring, Real.log_mul two_ne_zero (by positivity)]
    have h2 : (2 : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ0).mpr (by linarith)
    linarith [Real.log_le_log two_pos h2]
  have hlogb_le : Real.logb (3 / 4) (δ / 2) ≤ 8 * Real.log (1 / δ) := by
    rw [hlog_eq]
    calc Real.log (2 / δ) / Real.log (4 / 3)
        ≤ (2 * Real.log (1 / δ)) / (1 / 4) :=
          div_le_div₀ (by positivity) hlog2d (by norm_num) log_four_thirds_ge
      _ = 8 * Real.log (1 / δ) := by ring
  have hceil_le : (⌈Real.logb (3 / 4) (δ / 2)⌉₊ : ℝ) ≤ 8 * Real.log (1 / δ) + 1 := by
    by_cases h0 : 0 ≤ Real.logb (3 / 4) (δ / 2)
    · linarith [Nat.ceil_lt_add_one h0]
    · push Not at h0
      rw [Nat.ceil_eq_zero.mpr h0.le, Nat.cast_zero]
      linarith
  rw [Nat.cast_max, Nat.cast_one]
  exact max_le (by linarith) (by linarith)

private lemma algParams_k_le_two_thirds {n : ℕ} (hn : 2 ≤ n) (ε τ δ : ℝ) :
    ((algParams n ε τ (2 / 3) δ).k : ℝ) ≤ 8 * Real.log (n : ℝ) := by
  rw [algParams_k]
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_gt : (1 : ℝ) / 2 < Real.log (n : ℝ) :=
    log_two_gt_half.trans_le (Real.log_le_log two_pos hn2)
  have hlog_eq : Real.logb (2 / 3) (1 / (2 * (n : ℝ))) =
      Real.log (2 * (n : ℝ)) / Real.log (3 / 2) := by
    rw [Real.logb, one_div, Real.log_inv]
    have h2 : Real.log (2 / 3) = -Real.log (3 / 2) := by
      rw [← Real.log_inv]; norm_num
    rw [h2, neg_div_neg_eq]
  have h2n_le : Real.log (2 * (n : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
    have hsq : 2 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    calc Real.log (2 * (n : ℝ))
        ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by positivity) hsq
      _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
  have hlogb_le : Real.logb (2 / 3) (1 / (2 * (n : ℝ))) ≤ 6 * Real.log (n : ℝ) := by
    rw [hlog_eq]
    calc Real.log (2 * (n : ℝ)) / Real.log (3 / 2)
        ≤ (2 * Real.log (n : ℝ)) / (1 / 3) :=
          div_le_div₀ (by positivity) h2n_le (by norm_num) log_three_halves_ge
      _ = 6 * Real.log (n : ℝ) := by ring
  have hceil_le : (⌈Real.logb (2 / 3) (1 / (2 * (n : ℝ)))⌉₊ : ℝ) ≤ 6 * Real.log (n : ℝ) + 1 := by
    have hnn : 0 ≤ Real.logb (2 / 3) (1 / (2 * (n : ℝ))) := by
      rw [hlog_eq]
      exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith [log_three_halves_ge])
    linarith [Nat.ceil_lt_add_one hnn]
  rw [Nat.cast_max, Nat.cast_one]
  exact max_le (by linarith) (by linarith)

/-- Helper: `exp x ≤ n ^ (2 * x)` for `x ≥ 0` and `n ≥ 2`. -/
private lemma exp_le_rpow_two_mul {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    Real.exp x ≤ (n : ℝ) ^ (2 * x) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn : (1 : ℝ) / 2 < Real.log (n : ℝ) :=
    log_two_gt_half.trans_le (Real.log_le_log two_pos hn2)
  rw [Real.rpow_def_of_pos (by linarith)]
  apply Real.exp_le_exp.mpr
  nlinarith

/-- Helper: `1 / τ ^ k ≤ n ^ (2 * k * log (1 / τ))` for `0 < τ < 1`, `n ≥ 2`. -/
private lemma one_div_pow_le_rpow {n : ℕ} (hn : 2 ≤ n) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (k : ℕ) :
    1 / τ ^ k ≤ (n : ℝ) ^ (2 * (k : ℝ) * Real.log (1 / τ)) := by
  have hLτ : 0 ≤ Real.log (1 / τ) := Real.log_nonneg ((one_le_div hτ0).mpr hτ1.le)
  have heq : 1 / τ ^ k = Real.exp ((k : ℝ) * Real.log (1 / τ)) := by
    rw [show 1 / τ = τ⁻¹ from one_div τ, Real.log_inv, mul_neg, Real.exp_neg,
      Real.exp_nat_mul, Real.exp_log hτ0, one_div]
  rw [heq]
  have h := exp_le_rpow_two_mul hn (mul_nonneg (Nat.cast_nonneg k) hLτ)
  rwa [show 2 * ((k : ℝ) * Real.log (1 / τ)) = 2 * (k : ℝ) * Real.log (1 / τ) by ring] at h

/-! ### Section 3.2: Quasipolynomial bounds for `p = 2 / 3` -/

/-- Quasipolynomial candidate-group budget (`main.tex:825`):
for `p = 2 / 3`, `f(n, τ, 2/3, δ) ≤ n^{C (1 + log(1/τ))} log(1/δ)`. -/
theorem algGroupBudget_quasipoly :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 2 ≤ n →
      ∀ {ε τ δ : ℝ}, 0 < τ → τ < 1 → 0 < δ → δ ≤ 1 / 2 →
        algGroupBudget (algParams n ε τ (2 / 3) δ) ≤
          (n : ℝ) ^ (C * (1 + Real.log (1 / τ))) * Real.log (1 / δ) := by
  let c₀ : ℝ := 1 - binEntropyBits (2 / 3)
  have hc₀ : 0 < c₀ := sub_pos.mpr (binEntropyBits_lt_one (by norm_num))
  let A₁ : ℝ := 8 * Real.log 3 / (Real.log 2 * c₀)
  have hA₁ : 0 < A₁ := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    positivity
  refine ⟨38 + A₁, by positivity, ?_⟩
  intro n hn ε τ δ hτ0 hτ1 hδ0 hδ1
  set P := algParams n ε τ (2 / 3) δ
  have hn1 : 1 ≤ n := by omega
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hLτ : 0 ≤ Real.log (1 / τ) := Real.log_nonneg ((one_le_div hτ0).mpr hτ1.le)
  have hLδ : 0 < Real.log (1 / δ) := by linarith [log_inv_delta_ge_half hδ0 hδ1]
  have hmO : (P.mOuter : ℝ) ≤ (n : ℝ) ^ (4 : ℝ) * Real.log (1 / δ) := by
    have h10 : (10 : ℝ) ≤ (n : ℝ) ^ (4 : ℝ) := by
      have h1 : (10 : ℝ) ≤ (2 : ℝ) ^ (4 : ℝ) := by norm_num
      exact h1.trans (Real.rpow_le_rpow two_pos.le hn2 (by norm_num))
    exact (algParams_mOuter_le n ε τ (2 / 3) hδ0 hδ1).trans
      (mul_le_mul_of_nonneg_right h10 hLδ.le)
  have hchoose : (Nat.choose P.mClique P.k : ℝ) ≤
      (n : ℝ) ^ (34 * (1 + Real.log (1 / τ))) := by
    have hch1 := (choose_mClique_k_le hn1 ε δ hτ0 hτ1 (p := 2 / 3) (by norm_num) (by norm_num)).1
    have hk_le : (P.k : ℝ) ≤ 8 * Real.log (n : ℝ) := algParams_k_le_two_thirds hn ε τ δ
    have he_le : Real.exp 1 ≤ (n : ℝ) ^ (2 : ℝ) := by
      simpa using exp_le_rpow_two_mul hn zero_le_one
    have hpow_le : (Real.exp 1 / τ ^ 4) ^ P.k ≤
        (n : ℝ) ^ (32 * (1 + Real.log (1 / τ))) := by
      have heq : Real.exp 1 / τ ^ 4 = Real.exp (1 + 4 * Real.log (1 / τ)) := by
        rw [Real.exp_add, one_div, Real.log_inv, mul_neg, Real.exp_neg,
          show (4 : ℝ) * Real.log τ = ((4 : ℕ) : ℝ) * Real.log τ by norm_num,
          Real.exp_nat_mul, Real.exp_log hτ0, div_eq_mul_inv]
      rw [heq, ← Real.exp_nat_mul, Real.rpow_def_of_pos hn_pos]
      apply Real.exp_le_exp.mpr
      have hstep1 : (P.k : ℝ) * (1 + 4 * Real.log (1 / τ)) ≤
          8 * Real.log (n : ℝ) * (1 + 4 * Real.log (1 / τ)) :=
        mul_le_mul_of_nonneg_right hk_le (by positivity)
      nlinarith
    calc (Nat.choose P.mClique P.k : ℝ)
        ≤ Real.exp 1 * (Real.exp 1 / τ ^ 4) ^ P.k := hch1
      _ ≤ (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (32 * (1 + Real.log (1 / τ))) :=
          mul_le_mul he_le hpow_le (by positivity) (by positivity)
      _ = (n : ℝ) ^ (2 + 32 * (1 + Real.log (1 / τ))) := (Real.rpow_add hn_pos _ _).symm
      _ ≤ (n : ℝ) ^ (34 * (1 + Real.log (1 / τ))) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h3t : (3 : ℝ) ^ P.t ≤ (n : ℝ) ^ (A₁ * Real.log (1 / τ)) := by
    have ht_eq : P.t * Real.log 3 = (A₁ / 2) * Real.log (1 / τ) := by
      rw [show P.t = 4 * Real.logb 2 (1 / τ) / (1 - binEntropyBits (2 / 3)) from
        algParams_t n ε τ (2 / 3) δ]
      dsimp only [A₁, c₀]
      rw [Real.logb]
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      field_simp [hlog2, hc₀.ne']
      ring
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), mul_comm (Real.log 3), ht_eq]
    have hnn : 0 ≤ (A₁ / 2) * Real.log (1 / τ) := by positivity
    have h := exp_le_rpow_two_mul hn hnn
    rwa [show 2 * ((A₁ / 2) * Real.log (1 / τ)) = A₁ * Real.log (1 / τ) by ring] at h
  dsimp only [algGroupBudget]
  calc (P.mOuter : ℝ) * (Nat.choose P.mClique P.k : ℝ) * (3 : ℝ) ^ P.t
      ≤ ((n : ℝ) ^ (4 : ℝ) * Real.log (1 / δ)) *
          (n : ℝ) ^ (34 * (1 + Real.log (1 / τ))) *
          (n : ℝ) ^ (A₁ * Real.log (1 / τ)) := by gcongr
    _ = ((n : ℝ) ^ (4 : ℝ) * (n : ℝ) ^ (34 * (1 + Real.log (1 / τ))) *
          (n : ℝ) ^ (A₁ * Real.log (1 / τ))) * Real.log (1 / δ) := by ring
    _ = (n : ℝ) ^ (4 + 34 * (1 + Real.log (1 / τ)) + A₁ * Real.log (1 / τ)) *
          Real.log (1 / δ) := by
        rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
    _ ≤ (n : ℝ) ^ ((38 + A₁) * (1 + Real.log (1 / τ))) * Real.log (1 / δ) := by
        gcongr
        · linarith
        · nlinarith

/-- Shared positivity and logarithm inequalities under promise-regime parameters. -/
private lemma promise_param_facts {n : ℕ} (hn : 2 ≤ n)
    {ε τ δ : ℝ} (hε : 0 < ε) (hετ : ε ≤ τ) (hτ1 : τ < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    0 < τ ∧ (2 : ℝ) ≤ (n : ℝ) ∧ (0 : ℝ) < (n : ℝ) ∧ 0 ≤ Real.log (1 / τ) ∧
      (1 : ℝ) / 2 < Real.log (1 / δ) ∧ 0 < Real.log (1 / δ) ∧ ε ^ 2 ≤ 1 := by
  have hτ0 : 0 < τ := lt_of_lt_of_le hε hετ
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hLδ_half : (1 : ℝ) / 2 < Real.log (1 / δ) := log_inv_delta_ge_half hδ0 hδ1
  exact ⟨hτ0, hn2, by linarith, Real.log_nonneg ((one_le_div hτ0).mpr hτ1.le), hLδ_half,
    by linarith, pow_le_one₀ hε.le (lt_of_le_of_lt hετ hτ1).le⟩

/-- Helper: bound `mEst` in terms of `algGroupBudget`. -/
private lemma algParams_mEst_le_quasipoly {C₁ : ℝ} (hC₁ : 0 < C₁) {n : ℕ} (hn : 2 ≤ n)
    {ε τ δ : ℝ} (hε : 0 < ε) (hετ : ε ≤ τ) (hτ1 : τ < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hB : algGroupBudget (algParams n ε τ (2 / 3) δ) ≤
      (n : ℝ) ^ (C₁ * (1 + Real.log (1 / τ))) * Real.log (1 / δ)) :
    ((algParams n ε τ (2 / 3) δ).mEst : ℝ) ≤
      (n : ℝ) ^ ((C₁ + 10) * (1 + Real.log (1 / τ))) * Real.log (1 / δ) / ε ^ 2 := by
  set P := algParams n ε τ (2 / 3) δ
  obtain ⟨hτ0, hn2, hn_pos, hLτ, hLδ_half, hLδ, hε2_le1⟩ :=
    promise_param_facts hn hε hετ hτ1 hδ0 hδ1
  have hB_ge1 : (1 : ℝ) ≤ algGroupBudget P := by
    dsimp only [algGroupBudget]
    have hmO : (1 : ℝ) ≤ (P.mOuter : ℝ) := by
      exact_mod_cast algParams_mOuter_pos n ε τ (2 / 3) δ
    have hch : (1 : ℝ) ≤ (Nat.choose P.mClique P.k : ℝ) := by
      exact_mod_cast Nat.choose_pos (algParams_k_le_mClique n ε (2 / 3) δ hτ0 hτ1)
    have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ P.t :=
      Real.one_le_rpow (by norm_num) (algParams_t_pos n ε δ hτ0 hτ1 (by norm_num)).le
    have h12 : (1 : ℝ) ≤ (P.mOuter : ℝ) * (Nat.choose P.mClique P.k : ℝ) := by nlinarith
    nlinarith
  have hlog_arg : Real.log (4 * algGroupBudget P / δ) ≤
      (2 * C₁ * (1 + Real.log (1 / τ)) * Real.log (n : ℝ) + 4) * Real.log (1 / δ) := by
    have harg_le : 4 * algGroupBudget P / δ ≤
        4 * (n : ℝ) ^ (C₁ * (1 + Real.log (1 / τ))) * Real.log (1 / δ) * (1 / δ) := by
      rw [show 4 * algGroupBudget P / δ = (4 / δ) * algGroupBudget P by ring,
        show 4 * (n : ℝ) ^ (C₁ * (1 + Real.log (1 / τ))) * Real.log (1 / δ) * (1 / δ) =
          (4 / δ) * ((n : ℝ) ^ (C₁ * (1 + Real.log (1 / τ))) * Real.log (1 / δ)) by ring]
      exact mul_le_mul_of_nonneg_left hB (by positivity)
    have h1 : Real.log (4 * algGroupBudget P / δ) ≤
        Real.log (4 * (n : ℝ) ^ (C₁ * (1 + Real.log (1 / τ))) *
          Real.log (1 / δ) * (1 / δ)) :=
      Real.log_le_log (by positivity) harg_le
    have h2 : Real.log (4 * (n : ℝ) ^ (C₁ * (1 + Real.log (1 / τ))) *
          Real.log (1 / δ) * (1 / δ)) =
        Real.log 4 + C₁ * (1 + Real.log (1 / τ)) * Real.log (n : ℝ) +
          Real.log (Real.log (1 / δ)) + Real.log (1 / δ) := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) hLδ.ne',
        Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hn_pos _).ne',
        Real.log_rpow hn_pos]
    have hlog4 : Real.log 4 ≤ 2 * Real.log (1 / δ) := by
      have h4 : (4 : ℝ) ≤ (1 / δ) ^ 2 := by
        have h2d : (2 : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ0).mpr (by linarith)
        nlinarith
      calc Real.log 4 ≤ Real.log ((1 / δ) ^ 2) := Real.log_le_log (by norm_num) h4
        _ = 2 * Real.log (1 / δ) := by rw [Real.log_pow]; norm_num
    have hloglog : Real.log (Real.log (1 / δ)) ≤ Real.log (1 / δ) :=
      (Real.log_le_sub_one_of_pos hLδ).trans (by linarith)
    have ha_nn : 0 ≤ C₁ * (1 + Real.log (1 / τ)) * Real.log (n : ℝ) := by
      have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
      positivity
    calc Real.log (4 * algGroupBudget P / δ)
        ≤ Real.log 4 + C₁ * (1 + Real.log (1 / τ)) * Real.log (n : ℝ) +
            Real.log (Real.log (1 / δ)) + Real.log (1 / δ) := h1.trans_eq h2
      _ ≤ C₁ * (1 + Real.log (1 / τ)) * Real.log (n : ℝ) + 4 * Real.log (1 / δ) := by linarith
      _ ≤ (2 * C₁ * (1 + Real.log (1 / τ)) * Real.log (n : ℝ) + 4) * Real.log (1 / δ) := by
          nlinarith
  have hmEst_ceil : (P.mEst : ℝ) ≤ 8 * Real.log (4 * algGroupBudget P / δ) / ε ^ 2 + 1 := by
    have hEq := algParams_mEst n ε τ (2 / 3) δ
    change P.mEst = max 1 ⌈8 * Real.log
      (4 * (P.mOuter : ℝ) * (Nat.choose P.mClique P.k : ℝ) * (3 : ℝ) ^ P.t / δ) / ε ^ 2⌉₊ at hEq
    have hmul : 4 * (P.mOuter : ℝ) * (Nat.choose P.mClique P.k : ℝ) * (3 : ℝ) ^ P.t / δ =
        4 * algGroupBudget P / δ := by dsimp only [algGroupBudget]; ring
    rw [hEq, hmul, Nat.cast_max, Nat.cast_one]
    have hx_nn : 0 ≤ 8 * Real.log (4 * algGroupBudget P / δ) / ε ^ 2 := by
      have harg_ge1 : (1 : ℝ) ≤ 4 * algGroupBudget P / δ := by
        rw [le_div_iff₀ hδ0]; linarith
      exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg harg_ge1)) (sq_nonneg ε)
    exact max_le (by linarith) (Nat.ceil_lt_add_one hx_nn).le
  have h1_le : (1 : ℝ) ≤ 2 * Real.log (1 / δ) / ε ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hε)]; nlinarith
  have hpoly : 16 * C₁ * (1 + Real.log (1 / τ)) * Real.log (n : ℝ) + 34 ≤
      (n : ℝ) ^ ((C₁ + 10) * (1 + Real.log (1 / τ))) := by
    have hlogn_le : Real.log (n : ℝ) ≤ (n : ℝ) :=
      (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
    have h1τ_le : 1 + Real.log (1 / τ) ≤ (n : ℝ) ^ (2 * (1 + Real.log (1 / τ))) :=
      (by linarith [Real.add_one_le_exp (1 + Real.log (1 / τ))] :
        1 + Real.log (1 / τ) ≤ Real.exp (1 + Real.log (1 / τ))).trans
        (exp_le_rpow_two_mul hn (by linarith))
    have hC1_le : C₁ ≤ (n : ℝ) ^ (C₁ * (1 + Real.log (1 / τ))) := by
      have h2x : C₁ ≤ (2 : ℝ) ^ C₁ := by
        have hlog2 : (1 : ℝ) / 2 < Real.log 2 := log_two_gt_half
        have hx1 : C₁ ≤ 1 + C₁ * Real.log 2 + (C₁ * Real.log 2) ^ 2 / 2 := by
          nlinarith [sq_nonneg (C₁ * Real.log 2 - 1)]
        have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg hC₁.le (Real.log_pos one_lt_two).le) 3
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
          Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
          Nat.factorial_two, Nat.cast_ofNat, zero_add] at hsum
        rw [Real.rpow_def_of_pos two_pos, mul_comm (Real.log 2)]
        linarith
      exact (h2x.trans (Real.rpow_le_rpow two_pos.le hn2 hC₁.le)).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith))
    have h16n : (16 : ℝ) * (n : ℝ) + 34 ≤ (n : ℝ) ^ (7 : ℝ) := by
      have h33 : (33 : ℝ) ≤ (n : ℝ) ^ (6 : ℝ) := by
        have : (33 : ℝ) ≤ (2 : ℝ) ^ (6 : ℝ) := by norm_num
        exact this.trans (Real.rpow_le_rpow two_pos.le hn2 (by norm_num))
      calc (16 : ℝ) * (n : ℝ) + 34 ≤ 33 * (n : ℝ) := by linarith
        _ ≤ (n : ℝ) ^ (6 : ℝ) * (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; gcongr
        _ = (n : ℝ) ^ (7 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
    have hprod_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (C₁ * (1 + Real.log (1 / τ))) *
        (n : ℝ) ^ (2 * (1 + Real.log (1 / τ))) := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (C₁ * (1 + Real.log (1 / τ))) :=
        Real.one_le_rpow (by linarith) (by positivity)
      have h2 : (1 : ℝ) ≤ (n : ℝ) ^ (2 * (1 + Real.log (1 / τ))) :=
        Real.one_le_rpow (by linarith) (by positivity)
      nlinarith
    have hm1 : C₁ * (1 + Real.log (1 / τ)) ≤
        (n : ℝ) ^ (C₁ * (1 + Real.log (1 / τ))) * (n : ℝ) ^ (2 * (1 + Real.log (1 / τ))) :=
      mul_le_mul hC1_le h1τ_le (by positivity) (by positivity)
    have hm2 : 16 * C₁ * (1 + Real.log (1 / τ)) * Real.log (n : ℝ) ≤
        16 * (n : ℝ) * ((n : ℝ) ^ (C₁ * (1 + Real.log (1 / τ))) *
          (n : ℝ) ^ (2 * (1 + Real.log (1 / τ)))) := by
      calc 16 * C₁ * (1 + Real.log (1 / τ)) * Real.log (n : ℝ)
          = 16 * Real.log (n : ℝ) * (C₁ * (1 + Real.log (1 / τ))) := by ring
        _ ≤ 16 * (n : ℝ) * ((n : ℝ) ^ (C₁ * (1 + Real.log (1 / τ))) *
            (n : ℝ) ^ (2 * (1 + Real.log (1 / τ)))) :=
            mul_le_mul (by linarith) hm1 (by positivity) (by positivity)
    have hterm1 : 16 * C₁ * (1 + Real.log (1 / τ)) * Real.log (n : ℝ) + 34 ≤
        (16 * (n : ℝ) + 34) * ((n : ℝ) ^ (C₁ * (1 + Real.log (1 / τ))) *
          (n : ℝ) ^ (2 * (1 + Real.log (1 / τ)))) := by nlinarith
    calc 16 * C₁ * (1 + Real.log (1 / τ)) * Real.log (n : ℝ) + 34
        ≤ (n : ℝ) ^ (7 : ℝ) * ((n : ℝ) ^ (C₁ * (1 + Real.log (1 / τ))) *
            (n : ℝ) ^ (2 * (1 + Real.log (1 / τ)))) :=
          hterm1.trans (mul_le_mul_of_nonneg_right h16n (by positivity))
      _ = (n : ℝ) ^ (7 + C₁ * (1 + Real.log (1 / τ)) + 2 * (1 + Real.log (1 / τ))) := by
          rw [← mul_assoc, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      _ ≤ (n : ℝ) ^ ((C₁ + 10) * (1 + Real.log (1 / τ))) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hterm_le : 8 * Real.log (4 * algGroupBudget P / δ) / ε ^ 2 ≤
      (16 * C₁ * (1 + Real.log (1 / τ)) * Real.log (n : ℝ) + 32) * Real.log (1 / δ) / ε ^ 2 := by
    have h8 := mul_le_mul_of_nonneg_left hlog_arg (by norm_num : (0 : ℝ) ≤ 8)
    exact (div_le_div_of_nonneg_right h8 (sq_nonneg ε)).trans_eq (by ring)
  calc (P.mEst : ℝ)
      ≤ (16 * C₁ * (1 + Real.log (1 / τ)) * Real.log (n : ℝ) + 32) *
          Real.log (1 / δ) / ε ^ 2 + 2 * Real.log (1 / δ) / ε ^ 2 := by linarith
    _ = (16 * C₁ * (1 + Real.log (1 / τ)) * Real.log (n : ℝ) + 34) *
          Real.log (1 / δ) / ε ^ 2 := by ring
    _ ≤ (n : ℝ) ^ ((C₁ + 10) * (1 + Real.log (1 / τ))) * Real.log (1 / δ) / ε ^ 2 := by gcongr

/-- Helper: bound `4 * mOuter * mClique` inside `algRuntime`. -/
private lemma algRuntime_bell_le_quasipoly {C₁ : ℝ} (hC₁ : 0 < C₁) {n : ℕ} (hn : 2 ≤ n)
    {ε τ δ : ℝ} (hε : 0 < ε) (hετ : ε ≤ τ) (hτ1 : τ < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    let P := algParams n ε τ (2 / 3) δ
    4 * (P.mOuter : ℝ) * (P.mClique : ℝ) ≤
      (n : ℝ) ^ ((2 * C₁ + 20) * (1 + Real.log (1 / τ))) * (Real.log (1 / δ)) ^ 2 / ε ^ 2 := by
  intro P
  obtain ⟨hτ0, hn2, hn_pos, hLτ, hLδ_half, hLδ, hε2_le1⟩ :=
    promise_param_facts hn hε hετ hτ1 hδ0 hδ1
  have hmO := algParams_mOuter_le n ε τ (2 / 3) hδ0 hδ1
  have hk_le : (P.k : ℝ) ≤ 8 * Real.log (n : ℝ) := algParams_k_le_two_thirds hn ε τ δ
  have hlogn_le : Real.log (n : ℝ) ≤ (n : ℝ) :=
    (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
  have hmC : (P.mClique : ℝ) ≤ 9 * (n : ℝ) / τ ^ 4 := by
    rw [show P.mClique = ⌊((P.k : ℝ) + 1) / τ ^ 4⌋₊ from algParams_mClique n ε τ (2 / 3) δ]
    have hfl : (⌊((P.k : ℝ) + 1) / τ ^ 4⌋₊ : ℝ) ≤ ((P.k : ℝ) + 1) / τ ^ 4 :=
      Nat.floor_le (by positivity : (0 : ℝ) ≤ ((P.k : ℝ) + 1) / τ ^ 4)
    exact hfl.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have htau4 : 1 / τ ^ 4 ≤ (n : ℝ) ^ (8 * Real.log (1 / τ)) := by
    have h := one_div_pow_le_rpow hn hτ0 hτ1 4
    rwa [show 2 * ((4 : ℕ) : ℝ) * Real.log (1 / τ) = 8 * Real.log (1 / τ) by norm_num] at h
  have h360 : (360 : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ (10 : ℝ) := by
    have h360_le : (360 : ℝ) ≤ (n : ℝ) ^ (9 : ℝ) := by
      have : (360 : ℝ) ≤ (2 : ℝ) ^ (9 : ℝ) := by norm_num
      exact this.trans (Real.rpow_le_rpow two_pos.le hn2 (by norm_num))
    calc (360 : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ (9 : ℝ) * (n : ℝ) ^ (1 : ℝ) := by
          rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right h360_le hn_pos.le
      _ = (n : ℝ) ^ (10 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
  have h2Lδ : (1 : ℝ) ≤ 2 * Real.log (1 / δ) / ε ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hε)]; nlinarith
  have hstep1 : 4 * (P.mOuter : ℝ) * (P.mClique : ℝ) ≤
      (n : ℝ) ^ (10 + 8 * Real.log (1 / τ)) * Real.log (1 / δ) := by
    have ha : 4 * (P.mOuter : ℝ) * (P.mClique : ℝ) ≤
        4 * (10 * Real.log (1 / δ)) * (9 * (n : ℝ) / τ ^ 4) := by
      have h1 : 4 * (P.mOuter : ℝ) ≤ 4 * (10 * Real.log (1 / δ)) := by linarith
      exact mul_le_mul h1 hmC (Nat.cast_nonneg _) (by positivity)
    have hb : 4 * (10 * Real.log (1 / δ)) * (9 * (n : ℝ) / τ ^ 4) =
        (360 * (n : ℝ)) * (1 / τ ^ 4) * Real.log (1 / δ) := by ring
    have hc : (360 * (n : ℝ)) * (1 / τ ^ 4) ≤
        (n : ℝ) ^ (10 : ℝ) * (n : ℝ) ^ (8 * Real.log (1 / τ)) :=
      mul_le_mul h360 htau4 (by positivity) (by positivity)
    calc 4 * (P.mOuter : ℝ) * (P.mClique : ℝ)
        ≤ (360 * (n : ℝ)) * (1 / τ ^ 4) * Real.log (1 / δ) := ha.trans_eq hb
      _ ≤ (n : ℝ) ^ (10 : ℝ) * (n : ℝ) ^ (8 * Real.log (1 / τ)) * Real.log (1 / δ) :=
          mul_le_mul_of_nonneg_right hc hLδ.le
      _ = (n : ℝ) ^ (10 + 8 * Real.log (1 / τ)) * Real.log (1 / δ) := by
          rw [← Real.rpow_add hn_pos]
  have h2n : (2 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; exact hn2
  have hstep2 : (n : ℝ) ^ (10 + 8 * Real.log (1 / τ)) * 2 ≤
      (n : ℝ) ^ ((2 * C₁ + 20) * (1 + Real.log (1 / τ))) := by
    calc (n : ℝ) ^ (10 + 8 * Real.log (1 / τ)) * 2
        ≤ (n : ℝ) ^ (10 + 8 * Real.log (1 / τ)) * (n : ℝ) ^ (1 : ℝ) :=
          mul_le_mul_of_nonneg_left h2n (by positivity)
      _ = (n : ℝ) ^ (11 + 8 * Real.log (1 / τ)) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
      _ ≤ (n : ℝ) ^ ((2 * C₁ + 20) * (1 + Real.log (1 / τ))) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
  calc 4 * (P.mOuter : ℝ) * (P.mClique : ℝ)
      ≤ (n : ℝ) ^ (10 + 8 * Real.log (1 / τ)) * Real.log (1 / δ) := hstep1
    _ ≤ (n : ℝ) ^ (10 + 8 * Real.log (1 / τ)) * Real.log (1 / δ) *
          (2 * Real.log (1 / δ) / ε ^ 2) :=
        le_mul_of_one_le_right (by positivity) h2Lδ
    _ = ((n : ℝ) ^ (10 + 8 * Real.log (1 / τ)) * 2) * ((Real.log (1 / δ)) ^ 2 / ε ^ 2) := by ring
    _ ≤ (n : ℝ) ^ ((2 * C₁ + 20) * (1 + Real.log (1 / τ))) *
          ((Real.log (1 / δ)) ^ 2 / ε ^ 2) :=
        mul_le_mul_of_nonneg_right hstep2 (by positivity)
    _ = (n : ℝ) ^ ((2 * C₁ + 20) * (1 + Real.log (1 / τ))) *
          (Real.log (1 / δ)) ^ 2 / ε ^ 2 := by ring

/-- **Section 3.2 runtime bound with fidelity promise `τ` (`main.tex:831`)**:
With `p = 2 / 3`, for all `n ≥ 2`, `0 < ε ≤ τ < 1`, and `0 < δ ≤ 1/2`, Algorithm 1 runs in time
at most `n^{C (1 + log(1/τ))} (log(1/δ))^2 / ε^2`. -/
theorem runtime_quasipoly_with_promise :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 2 ≤ n →
      ∀ {ε τ δ : ℝ}, 0 < ε → ε ≤ τ → τ < 1 → 0 < δ → δ ≤ 1 / 2 →
        algRuntime n (algParams n ε τ (2 / 3) δ) ≤
          (n : ℝ) ^ (C * (1 + Real.log (1 / τ))) * (Real.log (1 / δ)) ^ 2 / ε ^ 2 := by
  obtain ⟨C₁, hC₁, hB_bound⟩ := algGroupBudget_quasipoly
  refine ⟨2 * C₁ + 40, by positivity, ?_⟩
  intro n hn ε τ δ hε hετ hτ1 hδ0 hδ1
  set P := algParams n ε τ (2 / 3) δ
  obtain ⟨hτ0, hn2, hn_pos, hLτ, hLδ_half, hLδ, hε2_le1⟩ :=
    promise_param_facts hn hε hετ hτ1 hδ0 hδ1
  have hB := hB_bound hn (ε := ε) hτ0 hτ1 hδ0 hδ1
  have hmEst_le := algParams_mEst_le_quasipoly hC₁ hn hε hετ hτ1 hδ0 hδ1 hB
  have hbell_le := algRuntime_bell_le_quasipoly hC₁ hn hε hετ hτ1 hδ0 hδ1
  have hk2_le : (P.k : ℝ) ^ 2 ≤
      (n : ℝ) ^ ((C₁ + 10) * (1 + Real.log (1 / τ))) * Real.log (1 / δ) / ε ^ 2 := by
    have hk_le : (P.k : ℝ) ≤ 8 * Real.log (n : ℝ) := algParams_k_le_two_thirds hn ε τ δ
    have hlogn_le : Real.log (n : ℝ) ≤ (n : ℝ) :=
      (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
    have h64n2 : (P.k : ℝ) ^ 2 ≤ (n : ℝ) ^ (8 : ℝ) := by
      have h1 : (P.k : ℝ) ^ 2 ≤ (8 * (n : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 2
      have h64 : (64 : ℝ) ≤ (n : ℝ) ^ (6 : ℝ) := by
        have : (64 : ℝ) ≤ (2 : ℝ) ^ (6 : ℝ) := by norm_num
        exact this.trans (Real.rpow_le_rpow two_pos.le hn2 (by norm_num))
      calc (P.k : ℝ) ^ 2 ≤ 64 * (n : ℝ) ^ (2 : ℝ) := by
            refine h1.trans_eq ?_; rw [Real.rpow_two]; ring
        _ ≤ (n : ℝ) ^ (6 : ℝ) * (n : ℝ) ^ (2 : ℝ) :=
            mul_le_mul_of_nonneg_right h64 (by positivity)
        _ = (n : ℝ) ^ (8 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
    have hpow : (n : ℝ) ^ (8 : ℝ) ≤ (n : ℝ) ^ ((C₁ + 10) * (1 + Real.log (1 / τ))) / 2 := by
      have h2_le : (n : ℝ) ^ (8 : ℝ) * 2 ≤ (n : ℝ) ^ (9 : ℝ) := by
        have h1 : (2 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; exact hn2
        calc (n : ℝ) ^ (8 : ℝ) * 2 ≤ (n : ℝ) ^ (8 : ℝ) * (n : ℝ) ^ (1 : ℝ) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (n : ℝ) ^ (9 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      rw [le_div_iff₀ two_pos]
      exact h2_le.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith))
    have hfactor : (1 : ℝ) / 2 ≤ Real.log (1 / δ) / ε ^ 2 := by
      rw [div_le_div_iff₀ two_pos (sq_pos_of_pos hε)]; nlinarith
    calc (P.k : ℝ) ^ 2 ≤ (n : ℝ) ^ (8 : ℝ) := h64n2
      _ ≤ (n : ℝ) ^ ((C₁ + 10) * (1 + Real.log (1 / τ))) * (1 / 2) := by
          simpa [div_eq_mul_inv] using hpow
      _ ≤ (n : ℝ) ^ ((C₁ + 10) * (1 + Real.log (1 / τ))) * (Real.log (1 / δ) / ε ^ 2) :=
          mul_le_mul_of_nonneg_left hfactor (by positivity)
      _ = (n : ℝ) ^ ((C₁ + 10) * (1 + Real.log (1 / τ))) * Real.log (1 / δ) / ε ^ 2 := by ring
  have hmain_le : algGroupBudget P * ((P.k : ℝ) ^ 2 + (P.mEst : ℝ)) ≤
      (n : ℝ) ^ ((2 * C₁ + 20) * (1 + Real.log (1 / τ))) *
        (Real.log (1 / δ)) ^ 2 / ε ^ 2 := by
    have hsum : (P.k : ℝ) ^ 2 + (P.mEst : ℝ) ≤
        2 * ((n : ℝ) ^ ((C₁ + 10) * (1 + Real.log (1 / τ))) * Real.log (1 / δ) / ε ^ 2) := by
      linarith
    have h2n : (2 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; exact hn2
    have hstep1 : algGroupBudget P * ((P.k : ℝ) ^ 2 + (P.mEst : ℝ)) ≤
        (2 * (n : ℝ) ^ ((2 * C₁ + 10) * (1 + Real.log (1 / τ)))) *
          ((Real.log (1 / δ)) ^ 2 / ε ^ 2) := by
      calc algGroupBudget P * ((P.k : ℝ) ^ 2 + (P.mEst : ℝ))
          ≤ ((n : ℝ) ^ (C₁ * (1 + Real.log (1 / τ))) * Real.log (1 / δ)) *
            (2 * ((n : ℝ) ^ ((C₁ + 10) * (1 + Real.log (1 / τ))) *
              Real.log (1 / δ) / ε ^ 2)) :=
            mul_le_mul hB hsum (by positivity) (by positivity)
        _ = (2 * ((n : ℝ) ^ (C₁ * (1 + Real.log (1 / τ))) *
              (n : ℝ) ^ ((C₁ + 10) * (1 + Real.log (1 / τ))))) *
              ((Real.log (1 / δ)) ^ 2 / ε ^ 2) := by ring
        _ = (2 * (n : ℝ) ^ ((2 * C₁ + 10) * (1 + Real.log (1 / τ)))) *
              ((Real.log (1 / δ)) ^ 2 / ε ^ 2) := by
            rw [← Real.rpow_add hn_pos]; congr 3; ring
    have hstep2 : 2 * (n : ℝ) ^ ((2 * C₁ + 10) * (1 + Real.log (1 / τ))) ≤
        (n : ℝ) ^ ((2 * C₁ + 20) * (1 + Real.log (1 / τ))) := by
      calc 2 * (n : ℝ) ^ ((2 * C₁ + 10) * (1 + Real.log (1 / τ)))
          ≤ (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ ((2 * C₁ + 10) * (1 + Real.log (1 / τ))) :=
            mul_le_mul_of_nonneg_right h2n (by positivity)
        _ = (n : ℝ) ^ (1 + (2 * C₁ + 10) * (1 + Real.log (1 / τ))) :=
            (Real.rpow_add hn_pos _ _).symm
        _ ≤ (n : ℝ) ^ ((2 * C₁ + 20) * (1 + Real.log (1 / τ))) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    exact (hstep1.trans (mul_le_mul_of_nonneg_right hstep2 (by positivity))).trans_eq (by ring)
  dsimp only [algRuntime]
  have h2n_pow : (n : ℝ) * 2 ≤ (n : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith
  have hfin : ((n : ℝ) * 2) * (n : ℝ) ^ ((2 * C₁ + 20) * (1 + Real.log (1 / τ))) ≤
      (n : ℝ) ^ ((2 * C₁ + 40) * (1 + Real.log (1 / τ))) := by
    calc ((n : ℝ) * 2) * (n : ℝ) ^ ((2 * C₁ + 20) * (1 + Real.log (1 / τ)))
        ≤ (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ ((2 * C₁ + 20) * (1 + Real.log (1 / τ))) :=
          mul_le_mul_of_nonneg_right h2n_pow (by positivity)
      _ = (n : ℝ) ^ (2 + (2 * C₁ + 20) * (1 + Real.log (1 / τ))) :=
          (Real.rpow_add hn_pos _ _).symm
      _ ≤ (n : ℝ) ^ ((2 * C₁ + 40) * (1 + Real.log (1 / τ))) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  calc (n : ℝ) * (4 * (P.mOuter : ℝ) * (P.mClique : ℝ) +
        algGroupBudget P * ((P.k : ℝ) ^ 2 + (P.mEst : ℝ)))
      ≤ (n : ℝ) * (2 * ((n : ℝ) ^ ((2 * C₁ + 20) * (1 + Real.log (1 / τ))) *
          (Real.log (1 / δ)) ^ 2 / ε ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) hn_pos.le
    _ = (((n : ℝ) * 2) * (n : ℝ) ^ ((2 * C₁ + 20) * (1 + Real.log (1 / τ)))) *
          ((Real.log (1 / δ)) ^ 2 / ε ^ 2) := by ring
    _ ≤ (n : ℝ) ^ ((2 * C₁ + 40) * (1 + Real.log (1 / τ))) *
          ((Real.log (1 / δ)) ^ 2 / ε ^ 2) :=
        mul_le_mul_of_nonneg_right hfin (by positivity)
    _ = (n : ℝ) ^ ((2 * C₁ + 40) * (1 + Real.log (1 / τ))) *
          (Real.log (1 / δ)) ^ 2 / ε ^ 2 := by ring

/-- **Section 3.2 runtime bound when `τ` is bounded away from `1` (`main.tex:835`)**:
For any fixed `τ₀ ∈ (0, 1)`, there is `C > 0` such that whenever `τ ≤ τ₀`,
the additive `+ 1` in the exponent is absorbed into `C * log(1 / τ)`. -/
theorem runtime_quasipoly_bounded_tau {τ₀ : ℝ} (hτ₀0 : 0 < τ₀) (hτ₀1 : τ₀ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 2 ≤ n →
      ∀ {ε τ δ : ℝ}, 0 < ε → ε ≤ τ → τ ≤ τ₀ → 0 < δ → δ ≤ 1 / 2 →
        algRuntime n (algParams n ε τ (2 / 3) δ) ≤
          (n : ℝ) ^ (C * Real.log (1 / τ)) * (Real.log (1 / δ)) ^ 2 / ε ^ 2 := by
  obtain ⟨C₀, hC₀, hbound⟩ := runtime_quasipoly_with_promise
  have hlog₀ : 0 < Real.log (1 / τ₀) := Real.log_pos ((one_lt_div hτ₀0).mpr hτ₀1)
  refine ⟨C₀ * (1 / Real.log (1 / τ₀) + 1), by positivity, ?_⟩
  intro n hn ε τ δ hε hετ hττ₀ hδ0 hδ1
  have hτ0 : 0 < τ := lt_of_lt_of_le hε hετ
  have hτ1 : τ < 1 := lt_of_le_of_lt hττ₀ hτ₀1
  have h1 := hbound hn hε hετ hτ1 hδ0 hδ1
  have hlog_ge : Real.log (1 / τ₀) ≤ Real.log (1 / τ) :=
    Real.log_le_log (by positivity) (one_div_le_one_div_of_le hτ0 hττ₀)
  have h1_le : 1 ≤ Real.log (1 / τ) / Real.log (1 / τ₀) := (one_le_div hlog₀).mpr hlog_ge
  have hexp : C₀ * (1 + Real.log (1 / τ)) ≤
      C₀ * (1 / Real.log (1 / τ₀) + 1) * Real.log (1 / τ) := by
    have : 1 + Real.log (1 / τ) ≤ (1 / Real.log (1 / τ₀) + 1) * Real.log (1 / τ) := by
      have : (1 / Real.log (1 / τ₀) + 1) * Real.log (1 / τ) =
          Real.log (1 / τ) / Real.log (1 / τ₀) + Real.log (1 / τ) := by ring
      linarith
    nlinarith
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact h1.trans (by gcongr; linarith)

/-! ### Theorem 1.2: Main proper agnostic tomography result -/

/-- **Theorem 1.2 (`thm:main_informal`, `main.tex:303-315`)**:
There exists a universal constant `C > 0` such that for all `n ≥ 2`, `0 < ε < 1`, and
`0 < δ ≤ 1/2`, Algorithm 1 with `τ = ε` and `p = 2/3` is a proper agnostic tomography algorithm
for the class `StabProd_n = {|0⟩, |1⟩, |+⟩, |-⟩, |i⟩, |-i⟩}^{⊗ n}` running in time (and sample
complexity) at most `n^{C (1 + log(1/ε))} (log(1/δ))^2`. -/
theorem main_theorem :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 2 ≤ n →
      ∀ {ε δ : ℝ}, 0 < ε → ε < 1 → 0 < δ → δ ≤ 1 / 2 →
        IsProperAgnosticTomography (stabProdStateSet n)
          (fun d : StabProdDesc n => stabProdState d.1 d.2) ε δ
          (stabilizerProductAlg n (algParams n ε ε (2 / 3) δ)) ∧
        algRuntime n (algParams n ε ε (2 / 3) δ) ≤
          (n : ℝ) ^ (C * (1 + Real.log (1 / ε))) * (Real.log (1 / δ)) ^ 2 := by
  obtain ⟨C₀, hC₀, hrt⟩ := runtime_quasipoly_with_promise
  refine ⟨C₀ + 4, by positivity, ?_⟩
  intro n hn ε δ hε0 hε1 hδ0 hδ1
  refine ⟨isProperAgnosticTomography_stabilizerProductAlg (by omega) hε0 hε1
    (by norm_num) (by norm_num) hδ0 (by linarith), ?_⟩
  have h1 := hrt hn hε0 le_rfl hε1 hδ0 hδ1
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hLε : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).mpr hε1.le)
  have hinv_eps2 : 1 / ε ^ 2 ≤ (n : ℝ) ^ (4 * Real.log (1 / ε)) := by
    have h := one_div_pow_le_rpow hn hε0 hε1 2
    rwa [show 2 * ((2 : ℕ) : ℝ) * Real.log (1 / ε) = 4 * Real.log (1 / ε) by norm_num] at h
  calc algRuntime n (algParams n ε ε (2 / 3) δ)
      ≤ (n : ℝ) ^ (C₀ * (1 + Real.log (1 / ε))) * (Real.log (1 / δ)) ^ 2 / ε ^ 2 := h1
    _ = ((n : ℝ) ^ (C₀ * (1 + Real.log (1 / ε))) * (1 / ε ^ 2)) *
          (Real.log (1 / δ)) ^ 2 := by ring
    _ ≤ ((n : ℝ) ^ (C₀ * (1 + Real.log (1 / ε))) * (n : ℝ) ^ (4 * Real.log (1 / ε))) *
          (Real.log (1 / δ)) ^ 2 := by gcongr
    _ = (n : ℝ) ^ (C₀ * (1 + Real.log (1 / ε)) + 4 * Real.log (1 / ε)) *
          (Real.log (1 / δ)) ^ 2 := by rw [← Real.rpow_add hn_pos]
    _ ≤ (n : ℝ) ^ ((C₀ + 4) * (1 + Real.log (1 / ε))) * (Real.log (1 / δ)) ^ 2 := by
        gcongr
        · linarith
        · linarith

/-! ### Concrete non-degenerate witnesses (`main.tex:280` GHZ state and noisy GHZ) -/

/-- Helper: sum over `Fin 2 → Bool` split into the 4 pairs `![b₀, b₁]`. -/
private lemma sum_fin2_bool {α : Type*} [AddCommMonoid α] (f : (Fin 2 → Bool) → α) :
    ∑ b : Fin 2 → Bool, f b =
      f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
  let e : Bool × Bool ≃ (Fin 2 → Bool) :=
    { toFun := fun p => ![p.1, p.2]
      invFun := fun b => (b 0, b 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun b => by ext j; fin_cases j <;> rfl }
  rw [← Fintype.sum_equiv e (fun p => f (e p)) f (fun _ => rfl), Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, e, Equiv.coe_fn_mk]
  abel

/-- The 2-qubit GHZ / Bell state `(|00⟩ + |11⟩) / √2` (`main.tex:280`). -/
noncomputable def ghz2 : EuclideanSpace ℂ (Fin 2 → Bool) :=
  (EuclideanSpace.equiv (Fin 2 → Bool) ℂ).symm fun b =>
    if b 0 = b 1 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0

lemma ghz2_apply (b : Fin 2 → Bool) :
    ghz2.ofLp b = if b 0 = b 1 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0 := by rfl

lemma norm_ghz2 : ‖ghz2‖ = 1 := by
  have hsq : ‖ghz2‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, sum_fin2_bool]
    simp only [ghz2_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, norm_zero, zero_pow two_ne_zero,
      add_zero, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt zero_le_two]
    norm_num
  nlinarith [norm_nonneg ghz2]

/-- Single-qubit reduced density matrix of `ghz2` on qubit 0 is maximally mixed `(1/2) • I`
(`main.tex:280`). -/
theorem ghz2_reduced_qubit0 (a a' : Bool) :
    ∑ b₁ : Bool, pureState ghz2 ![a, b₁] ![a', b₁] =
      if a = a' then (1 / 2 : ℂ) else 0 := by
  rw [Fintype.sum_bool]
  simp only [pureState_apply, ghz2_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  cases a <;> cases a' <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      star_zero, mul_zero, zero_mul, add_zero, zero_add]
  · rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt zero_le_two]
    norm_num
  · rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt zero_le_two]
    norm_num

/-- Fidelity of `ghz2` with `|00⟩` equals `1 / 2`. -/
lemma fidelity_ghz2_zero :
    ‖inner ℂ (stabProdState (fun _ : Fin 2 => .Z) (fun _ => false)) ghz2‖ ^ 2 = 1 / 2 := by
  have hinner : inner ℂ (stabProdState (fun _ : Fin 2 => .Z) (fun _ => false)) ghz2 =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, sum_fin2_bool]
    simp only [Pi.star_apply, ghz2_apply, stabProdState_apply, Fin.prod_univ_two,
      stab1State_Z_false_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_one, mul_zero,
      star_one, star_zero, add_zero]
  rw [hinner, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
    inv_pow, Real.sq_sqrt zero_le_two]
  norm_num

/-- **GHZ stabilizer-product fidelity (`main.tex:280`)**:
`max_{|φ⟩ ∈ StabProd_2} |⟨φ | ghz2⟩|² = 1 / 2`. -/
theorem stabProdFidelityPure_ghz2 : stabProdFidelityPure ghz2 = 1 / 2 := by
  have hub : ∀ d : StabProdDesc 2,
      ‖inner ℂ (stabProdState d.1 d.2) ghz2‖ ^ 2 ≤ 1 / 2 := by
    intro d
    have hinner : inner ℂ (stabProdState d.1 d.2) ghz2 =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          (star ((stab1State (d.1 0) (d.2 0)).ofLp false) *
              star ((stab1State (d.1 1) (d.2 1)).ofLp false) +
           star ((stab1State (d.1 0) (d.2 0)).ofLp true) *
              star ((stab1State (d.1 1) (d.2 1)).ofLp true)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, sum_fin2_bool]
      simp only [Pi.star_apply, ghz2_apply, stabProdState_apply, Fin.prod_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, star_mul']
      ring
    set a0 := ‖(stab1State (d.1 0) (d.2 0)).ofLp false‖
    set a1 := ‖(stab1State (d.1 0) (d.2 0)).ofLp true‖
    set b0 := ‖(stab1State (d.1 1) (d.2 1)).ofLp false‖
    set b1 := ‖(stab1State (d.1 1) (d.2 1)).ofLp true‖
    have ha_norm : a0 ^ 2 + a1 ^ 2 = 1 := by
      have h := norm_stab1State (d.1 0) (d.2 0)
      have hsq : ‖stab1State (d.1 0) (d.2 0)‖ ^ 2 = 1 := by rw [h]; norm_num
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool] at hsq
      dsimp only [a0, a1]; linarith
    have hb_norm : b0 ^ 2 + b1 ^ 2 = 1 := by
      have h := norm_stab1State (d.1 1) (d.2 1)
      have hsq : ‖stab1State (d.1 1) (d.2 1)‖ ^ 2 = 1 := by rw [h]; norm_num
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool] at hsq
      dsimp only [b0, b1]; linarith
    have htri : ‖star ((stab1State (d.1 0) (d.2 0)).ofLp false) *
          star ((stab1State (d.1 1) (d.2 1)).ofLp false) +
        star ((stab1State (d.1 0) (d.2 0)).ofLp true) *
          star ((stab1State (d.1 1) (d.2 1)).ofLp true)‖ ≤
        a0 * b0 + a1 * b1 := by
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul, norm_star, a0, a1, b0, b1, le_rfl]
    have hcs : (a0 * b0 + a1 * b1) ^ 2 ≤ 1 := by
      have h1 : (a0 * b0 + a1 * b1) ^ 2 + (a0 * b1 - a1 * b0) ^ 2 =
          (a0 ^ 2 + a1 ^ 2) * (b0 ^ 2 + b1 ^ 2) := by ring
      rw [ha_norm, hb_norm, mul_one] at h1
      nlinarith [sq_nonneg (a0 * b1 - a1 * b0)]
    rw [hinner, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      mul_pow, inv_pow, Real.sq_sqrt zero_le_two]
    have hsq : ‖star ((stab1State (d.1 0) (d.2 0)).ofLp false) *
          star ((stab1State (d.1 1) (d.2 1)).ofLp false) +
        star ((stab1State (d.1 0) (d.2 0)).ofLp true) *
          star ((stab1State (d.1 1) (d.2 1)).ofLp true)‖ ^ 2 ≤ 1 :=
      (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
    nlinarith
  apply le_antisymm
  · obtain ⟨d, hd⟩ := exists_stabProdDesc_eq_stabProdFidelity (pureState ghz2)
    rw [← stabProdFidelity_pureState, ← hd, trace_pureState_mul_pureState_re]
    exact hub d
  · rw [← fidelity_ghz2_zero, ← trace_pureState_mul_pureState_re, ← stabProdFidelity_pureState]
    exact fidelity_le_stabProdFidelity (pureState ghz2) (fun _ => .Z, fun _ => false)

/-- Strictly mixed 2-qubit depolarized GHZ state `(3/4) |ghz2⟩⟨ghz2| + (1/4) (I / 4)`. -/
noncomputable def noisyGhz2 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  (3 / 4 : ℂ) • pureState ghz2 +
    (1 / 4 : ℂ) • ((4 : ℂ)⁻¹ • (1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ))

lemma isDensityMatrix_noisyGhz2 : IsDensityMatrix noisyGhz2 := by
  have h34 : (0 : ℂ) ≤ (3 / 4 : ℂ) := Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩
  have h14 : (0 : ℂ) ≤ (1 / 4 : ℂ) := Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩
  have h4i : (0 : ℂ) ≤ (4 : ℂ)⁻¹ := Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩
  have h1 : Matrix.PosSemidef ((3 / 4 : ℂ) • pureState ghz2) :=
    (posSemidef_pureState ghz2).smul h34
  have h2 : Matrix.PosSemidef
      ((1 / 4 : ℂ) • ((4 : ℂ)⁻¹ • (1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ))) :=
    (Matrix.PosSemidef.one.smul h4i).smul h14
  refine ⟨h1.add h2, ?_⟩
  dsimp only [noisyGhz2]
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    trace_pureState, norm_ghz2, Matrix.trace_one, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool]
  norm_num

/-- `noisyGhz2` is strictly mixed (`tr(ρ²) = 43 / 64 < 1`). -/
lemma purity_noisyGhz2_lt_one : ((noisyGhz2 * noisyGhz2).trace).re < 1 := by
  have hpp : pureState ghz2 * pureState ghz2 = pureState ghz2 := by
    ext i j
    simp only [Matrix.mul_apply, pureState_apply]
    have hnorm : ∑ k : Fin 2 → Bool, star (ghz2.ofLp k) * ghz2.ofLp k = 1 := by
      have hsq : ‖ghz2‖ ^ 2 = 1 := by rw [norm_ghz2]; norm_num
      rw [EuclideanSpace.norm_sq_eq] at hsq
      have heq : (∑ k : Fin 2 → Bool, star (ghz2.ofLp k) * ghz2.ofLp k) =
          (((∑ k : Fin 2 → Bool, ‖ghz2.ofLp k‖ ^ 2 : ℝ) : ℂ)) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [heq, hsq]; norm_num
    calc ∑ k : Fin 2 → Bool, ghz2.ofLp i * star (ghz2.ofLp k) * (ghz2.ofLp k * star (ghz2.ofLp j))
        = ghz2.ofLp i * (∑ k : Fin 2 → Bool, star (ghz2.ofLp k) * ghz2.ofLp k) *
            star (ghz2.ofLp j) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = ghz2.ofLp i * star (ghz2.ofLp j) := by rw [hnorm, mul_one]
  have htr : (noisyGhz2 * noisyGhz2).trace = (43 / 64 : ℂ) := by
    dsimp only [noisyGhz2]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      hpp, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
      trace_pureState, norm_ghz2, Matrix.trace_one, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool]
    norm_num
  rw [htr]
  norm_num

/-- Stabilizer-product fidelity of `noisyGhz2` is at least `7 / 16` (attained by `|00⟩`). -/
lemma stabProdFidelity_noisyGhz2_ge : (7 : ℝ) / 16 ≤ stabProdFidelity noisyGhz2 := by
  have hfid : ((pureState (stabProdState (fun _ : Fin 2 => .Z) (fun _ => false)) *
      noisyGhz2).trace).re = 7 / 16 := by
    dsimp only [noisyGhz2]
    rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
      trace_pureState, norm_stabProdState, Complex.add_re]
    have hre1 : ((3 / 4 : ℂ) * (pureState (stabProdState (fun _ : Fin 2 => .Z) (fun _ => false)) *
        pureState ghz2).trace).re = (3 / 4 : ℝ) * (1 / 2 : ℝ) := by
      have hc : (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) := by norm_num
      rw [hc, Complex.re_ofReal_mul, trace_pureState_mul_pureState_re, fidelity_ghz2_zero]
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, hre1]
    norm_num
  rw [← hfid]
  exact fidelity_le_stabProdFidelity noisyGhz2 (fun _ => .Z, fun _ => false)

/-- **Joint non-vacuity witness for Corollary A.4 (`alg_correctness_mixed`)** on the strictly mixed
2-qubit depolarized GHZ state `noisyGhz2` with `τ = 1/3`, `ε = 1/6`, `p = 2/3`, `δ = 1/4`. -/
theorem witness_alg_correctness_mixed :
    let P := algParams 2 (1 / 6) (1 / 3) (2 / 3) (1 / 4)
    IsDensityMatrix noisyGhz2 ∧
      ((noisyGhz2 * noisyGhz2).trace).re < 1 ∧
      (1 : ℝ) / 3 ≤ stabProdFidelity noisyGhz2 ∧
      1 - (1 : ℝ) / 4 ≤
        ((stabilizerProductAlg 2 P noisyGhz2 isDensityMatrix_noisyGhz2).toOuterMeasure
          {d : StabProdDesc 2 |
            stabProdFidelity noisyGhz2 - 1 / 6 ≤
              ((pureState (stabProdState d.1 d.2) * noisyGhz2).trace).re}).toReal := by
  refine ⟨isDensityMatrix_noisyGhz2, purity_noisyGhz2_lt_one,
    by linarith [stabProdFidelity_noisyGhz2_ge], ?_⟩
  exact alg_correctness_mixed (by norm_num) isDensityMatrix_noisyGhz2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith [stabProdFidelity_noisyGhz2_ge])

/-- **Joint non-vacuity witness for Theorem 1.2 (`main_theorem`)** on `n = 2`, `ε = 1/6`, `δ = 1/4`,
evaluated at `noisyGhz2`. -/
theorem witness_main_theorem :
    ∃ C : ℝ, 0 < C ∧
      1 - (1 : ℝ) / 4 ≤
        ((stabilizerProductAlg 2 (algParams 2 (1 / 6) (1 / 6) (2 / 3) (1 / 4))
            noisyGhz2 isDensityMatrix_noisyGhz2).toOuterMeasure
          {d : StabProdDesc 2 |
            stabProdFidelity noisyGhz2 - 1 / 6 ≤
              ((pureState (stabProdState d.1 d.2) * noisyGhz2).trace).re}).toReal ∧
      algRuntime 2 (algParams 2 (1 / 6) (1 / 6) (2 / 3) (1 / 4)) ≤
        (2 : ℝ) ^ (C * (1 + Real.log (1 / (1 / 6 : ℝ)))) *
          (Real.log (1 / (1 / 4 : ℝ))) ^ 2 := by
  obtain ⟨C, hC, hmain⟩ := main_theorem
  obtain ⟨hprop, hrt⟩ := hmain (n := 2) (by norm_num) (ε := 1 / 6) (δ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C, hC, ?_, by simpa using hrt⟩
  have h := hprop.isAgnosticTomography.prob_ge noisyGhz2 isDensityMatrix_noisyGhz2
  simpa [norm_stabProdState, sSup_stabProdStateSet_eq_stabProdFidelity] using h

end Papers.arxiv_2404_03813
