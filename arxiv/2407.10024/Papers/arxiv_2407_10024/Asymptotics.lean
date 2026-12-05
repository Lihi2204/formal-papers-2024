module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Miklós Bóna and Boris Pittel,
"Counting pairs of cycles whose product is a permutation with restricted cycle lengths",
arXiv:2407.10024 (v1), https://arxiv.org/abs/2407.10024. Original paper copyright (c) 2024
Miklós Bóna, Boris Pittel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2407_10024/README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CentralBinom
public import Papers.arxiv_2407_10024.BlockTranspositionSorting
public import Papers.arxiv_2407_10024.CycleProductFormulas

import PaperLib.Combinatorics.Enumerative.CentralBinomial

/-!
# Asymptotics of Cycle-Restricted Maximal-Cycle Products and Block Transposition Sorting

This module formalizes the asymptotic formulas for $q_N(\mathcal{E})$ and $q_N(\mathcal{O})$
(`Papers.arxiv_2407_10024.cycleProdProb`) and the resulting counting and asymptotic lower bounds
on the set of permutations in $\mathfrak{S}_N$ requiring at least $\lceil (N + 1) / 2 \rceil$ block
transpositions to sort (`Papers.arxiv_2407_10024.hardBtdFinset`,
`Papers.arxiv_2407_10024.hardBtdFraction`).

## Main declarations

* `Papers.arxiv_2407_10024.tendsto_centralBinomHalf_mul_sqrt`,
  `Papers.arxiv_2407_10024.isEquivalent_centralBinomHalf_atTop`: Wallis squeeze asymptotic
  $c_m = \binom{2m}{m} / 4^m \sim 1 / \sqrt{\pi m}$ as $m \to \infty$.
* `Papers.arxiv_2407_10024.tendsto_cycleProdProb_evenPos_two_mul_mul_sqrt`,
  `Papers.arxiv_2407_10024.isEquivalent_cycleProdProb_evenPos_two_mul_inv_sqrt`,
  `Papers.arxiv_2407_10024.isEquivalent_cycleProdProb_evenPos_two_mul`,
  `Papers.arxiv_2407_10024.not_isEquivalent_cycleProdProb_evenPos_atTop`,
  `Papers.arxiv_2407_10024.not_isEquivalent_cycleProdProb_evenPos_inv_sqrt_atTop`:
  even-degree asymptotic $q_{2m}(\mathcal{E}) \sim (\pi (2m) / 2)^{-1/2} = 1 / \sqrt{\pi m}$ and
  odd-degree parity obstruction to unrestricted $N \to \infty$ equivalence.
* `Papers.arxiv_2407_10024.tendsto_cycleProdProb_oddPos_mul_sqrt`,
  `Papers.arxiv_2407_10024.isEquivalent_cycleProdProb_oddPos_atTop_inv_sqrt`,
  `Papers.arxiv_2407_10024.isEquivalent_cycleProdProb_oddPos_atTop`,
  `Papers.arxiv_2407_10024.not_isEquivalent_cycleProdProb_oddPos_one_atTop`,
  `Papers.arxiv_2407_10024.not_isEquivalent_cycleProdProb_oddPos_one_inv_sqrt_atTop`:
  sharp full-sequence asymptotic $q_N(\mathcal{O}) \sim 2 (\pi N / 2)^{-1/2}$ as $N \to \infty$ and
  disproof of the unscaled coefficient $1$.
* `Papers.arxiv_2407_10024.hardBtdFinset`, `Papers.arxiv_2407_10024.hardBtdFraction`,
  `Papers.arxiv_2407_10024.card_hardBtdFinset_ge_factorial_mul_cycleProdProb`,
  `Papers.arxiv_2407_10024.cycleProdProb_succ_evenPos_le_hardBtdFraction`,
  `Papers.arxiv_2407_10024.card_hardBtdFinset_odd_ge_antidiagonal`,
  `Papers.arxiv_2407_10024.cycleProdProb_succ_evenPos_of_even`,
  `Papers.arxiv_2407_10024.not_isEquivalent_cycleProdProb_succ_evenPos_atTop`,
  `Papers.arxiv_2407_10024.not_isEquivalent_cycleProdProb_succ_evenPos_rpow_atTop`,
  `Papers.arxiv_2407_10024.tendsto_cycleProdProb_succ_evenPos_odd_mul_sqrt`,
  `Papers.arxiv_2407_10024.isEquivalent_cycleProdProb_succ_evenPos_odd`,
  `Papers.arxiv_2407_10024.isEquivalent_cycleProdProb_succ_evenPos_odd_rpow`,
  `Papers.arxiv_2407_10024.eventually_hardBtdFraction_odd_ge`,
  `Papers.arxiv_2407_10024.eventually_hardBtdFraction_odd_ge_rpow`,
  `Papers.arxiv_2407_10024.one_le_liminf_hardBtdFraction_odd_mul_sqrt`,
  `Papers.arxiv_2407_10024.cycleProdProb_six_evenPos`,
  `Papers.arxiv_2407_10024.card_hardBtdFinset_five_ge`,
  `Papers.arxiv_2407_10024.hardBtdFinset_five_nonempty_witness`.

## Source correspondence

* `main.tex` (Section 1.2 `\label{thm1*}` / `\label{5*}` and
  Section 3 `\label{lowerbound}`):
  - `\label{thm1*}` (line 187): `Papers.arxiv_2407_10024.tendsto_centralBinomHalf_mul_sqrt`,
    `Papers.arxiv_2407_10024.isEquivalent_centralBinomHalf_atTop`,
    `Papers.arxiv_2407_10024.isEquivalent_cycleProdProb_evenPos_two_mul`,
    `Papers.arxiv_2407_10024.isEquivalent_cycleProdProb_evenPos_two_mul_inv_sqrt`,
    `Papers.arxiv_2407_10024.not_isEquivalent_cycleProdProb_evenPos_atTop`,
    `Papers.arxiv_2407_10024.isEquivalent_cycleProdProb_oddPos_atTop`,
    `Papers.arxiv_2407_10024.isEquivalent_cycleProdProb_oddPos_atTop_inv_sqrt`,
    `Papers.arxiv_2407_10024.not_isEquivalent_cycleProdProb_oddPos_one_atTop`.
  - `\label{lowerbound}` (lines 620–633): `Papers.arxiv_2407_10024.hardBtdFinset`,
    `Papers.arxiv_2407_10024.hardBtdFraction`,
    `Papers.arxiv_2407_10024.card_hardBtdFinset_ge_factorial_mul_cycleProdProb`,
    `Papers.arxiv_2407_10024.cycleProdProb_succ_evenPos_le_hardBtdFraction`,
    `Papers.arxiv_2407_10024.card_hardBtdFinset_odd_ge_antidiagonal`,
    `Papers.arxiv_2407_10024.cycleProdProb_succ_evenPos_of_even`,
    `Papers.arxiv_2407_10024.not_isEquivalent_cycleProdProb_succ_evenPos_atTop`,
    `Papers.arxiv_2407_10024.isEquivalent_cycleProdProb_succ_evenPos_odd`,
    `Papers.arxiv_2407_10024.eventually_hardBtdFraction_odd_ge`,
    `Papers.arxiv_2407_10024.one_le_liminf_hardBtdFraction_odd_mul_sqrt`.

## Formalization Notes

* In `arXiv:2407.10024v1` (`main.tex`, line 187), `$q_N(\mathcal{E}),\, q_N(\mathcal{O}) \sim
  (\pi N / 2)^{-1/2}$ as $N \to \infty$`: (1) $q_N(\mathcal{E}) = 0$ for odd $N$, so the asymptotic
  holds along even $N = 2m \to \infty$ (`isEquivalent_cycleProdProb_evenPos_two_mul`,
  `not_isEquivalent_cycleProdProb_evenPos_atTop`); (2) for $A = \mathcal{O}$, both endpoints
  $k = 0$ and $\ell = 0$ in `\eqref{5*}` contribute $(\pi N / 2)^{-1/2}$, giving
  $q_N(\mathcal{O}) \sim 2 (\pi N / 2)^{-1/2}$ (`isEquivalent_cycleProdProb_oddPos_atTop`,
  `not_isEquivalent_cycleProdProb_oddPos_one_atTop`).
* In `arXiv:2407.10024v1` (`main.tex`, lines 620–629), the counting bound
  $N! \, q_{N+1}(\mathcal{E}) \le \#\{u \in \mathfrak{S}_N \mid \lceil (N + 1) / 2 \rceil \le
  \mathrm{btd}(u)\}$ holds for all $N \in \mathbb{N}$
  (`card_hardBtdFinset_ge_factorial_mul_cycleProdProb`), while $q_{N+1}(\mathcal{E}) \sim
  (\pi N / 2)^{-1/2}$ requires $N + 1$ even, i.e., $N$ odd (`cycleProdProb_succ_evenPos_of_even`,
  `not_isEquivalent_cycleProdProb_succ_evenPos_atTop`,
  `isEquivalent_cycleProdProb_succ_evenPos_odd`, `eventually_hardBtdFraction_odd_ge`).
-/

public section

namespace Papers.arxiv_2407_10024

open Filter Finset Asymptotics
open scoped Asymptotics BigOperators Topology

/-! ### 1. Central binomial asymptotic helper and analytic utilities -/

private lemma rpow_neg_one_half_eq_one_div_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt x := by
  rw [Real.rpow_neg hx, ← Real.sqrt_eq_rpow, one_div]

private lemma tendsto_sqrt_one {α : Type*} {l : Filter α} {f : α → ℝ}
    (hf : Tendsto f l (𝓝 1)) : Tendsto (fun x ↦ Real.sqrt (f x)) l (𝓝 1) := by
  simpa only [Function.comp_def, Real.sqrt_one] using (Real.continuous_sqrt.tendsto 1).comp hf

private lemma isEquivalent_of_tendsto_mul {α : Type*} {l : Filter α} {f g : α → ℝ} {c : ℝ}
    (hc : c ≠ 0) (hg : ∀ᶠ x in l, g x ≠ 0)
    (hlim : Tendsto (fun x ↦ f x * g x) l (𝓝 c)) :
    f ~[l] (fun x ↦ c / g x) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hdiv : Tendsto (fun x ↦ (f x * g x) / c) l (𝓝 1) := by
    simpa [div_self hc] using hlim.div_const c
  refine hdiv.congr' ?_
  filter_upwards [hg] with x hx
  change (f x * g x) / c = f x / (c / g x)
  field_simp [hc, hx]

private lemma tendsto_atTop_of_even_and_odd {α : Type*} [TopologicalSpace α] {F : ℕ → α} {a : α}
    (heven : Tendsto (fun m ↦ F (2 * m)) atTop (𝓝 a))
    (hodd : Tendsto (fun m ↦ F (2 * m + 1)) atTop (𝓝 a)) :
    Tendsto F atTop (𝓝 a) := by
  rw [Filter.tendsto_atTop'] at heven hodd ⊢
  intro s hs
  obtain ⟨M₀, hM₀⟩ := heven s hs
  obtain ⟨M₁, hM₁⟩ := hodd s hs
  refine ⟨max (2 * M₀) (2 * M₁ + 1), fun N hN ↦ ?_⟩
  rcases Nat.even_or_odd N with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul]; exact hM₀ m (by omega)
  · exact hM₁ m (by omega)

private lemma self_le_choose {n r : ℕ} (hr1 : 1 ≤ r) (hr2 : r + 1 ≤ n) : n ≤ n.choose r := by
  induction n generalizing r with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hr1 with rfl | hr_gt1
    · simp
    · rcases eq_or_lt_of_le hr2 with hr_top | hr_lt
      · obtain rfl : r = n := by omega
        simp
      · obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
        change n + 1 ≤ (n + 1).choose (s + 1)
        rw [Nat.choose_succ_succ, Nat.succ_eq_add_one]
        have hs_pos : 1 ≤ n.choose s := Nat.choose_pos (by omega)
        have hs_ih : n ≤ n.choose (s + 1) := ih (by omega) (by omega)
        omega

private lemma tendsto_two_mul_add_div_two_mul_add (a b : ℝ) :
    Tendsto (fun m : ℕ ↦ (2 * (m : ℝ) + a) / (2 * (m : ℝ) + b)) atTop (𝓝 1) := by
  have h2m : Tendsto (fun m : ℕ ↦ 2 * (m : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have h1 : Tendsto (fun m : ℕ ↦ (1 + a / (2 * (m : ℝ))) / (1 + b / (2 * (m : ℝ))))
      atTop (𝓝 ((1 + 0) / (1 + 0))) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop h2m)).div
      (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop h2m)) (by norm_num)
  rw [show ((1 : ℝ) + 0) / (1 + 0) = 1 by norm_num] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have h2m_ne : (2 * (m : ℝ)) ≠ 0 := by
    have : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    positivity
  field_simp [h2m_ne]

/-- Wallis squeeze limit $\lim_{m \to \infty} c_m \sqrt{\pi m} = 1$ for
$c_m = \binom{2m}{m} / 4^m$ (`Real.centralBinomHalf`). -/
theorem tendsto_centralBinomHalf_mul_sqrt :
    Tendsto (fun m : ℕ ↦ Real.centralBinomHalf m * Real.sqrt (Real.pi * (m : ℝ)))
      atTop (𝓝 1) := by
  have hrat : Tendsto (fun m : ℕ ↦ (2 * (m : ℝ)) / (2 * (m : ℝ) + 1)) atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_two_mul_add_div_two_mul_add 0 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_sqrt_one hrat)
    tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have h4_pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
    have hc_gt : 1 / Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) ≤ Real.centralBinomHalf m := by
      rw [Real.centralBinomHalf_def]
      exact ((div_le_div_iff_of_pos_right h4_pos).mpr
        (Nat.four_pow_div_sqrt_pi_mul_lt_centralBinom m).le).trans_eq' (by field_simp [h4_pos.ne'])
    calc Real.sqrt ((2 * (m : ℝ)) / (2 * (m : ℝ) + 1))
        = Real.sqrt ((Real.pi * (m : ℝ)) / (Real.pi * ((m : ℝ) + 1 / 2))) := by
          congr 1; field_simp [Real.pi_ne_zero]
      _ = Real.sqrt (Real.pi * (m : ℝ)) / Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) :=
          Real.sqrt_div (by positivity) _
      _ = (1 / Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2))) * Real.sqrt (Real.pi * (m : ℝ)) := by ring
      _ ≤ Real.centralBinomHalf m * Real.sqrt (Real.pi * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hc_gt (Real.sqrt_nonneg _)
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hsqrt_pos : 0 < Real.sqrt (Real.pi * (m : ℝ)) :=
      Real.sqrt_pos.mpr (mul_pos Real.pi_pos hm_pos)
    have h4_pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
    rw [Real.centralBinomHalf_def, div_mul_eq_mul_div, div_le_one h4_pos]
    exact ((lt_div_iff₀ hsqrt_pos).mp (Nat.centralBinom_lt_four_pow_div_sqrt_pi_mul hm)).le

/-- Asymptotic equivalence $c_m \sim 1 / \sqrt{\pi m}$ as $m \to \infty$ for
`Real.centralBinomHalf`. -/
theorem isEquivalent_centralBinomHalf_atTop :
    Real.centralBinomHalf ~[atTop] (fun m : ℕ ↦ 1 / Real.sqrt (Real.pi * (m : ℝ))) := by
  refine isEquivalent_of_tendsto_mul one_ne_zero ?_ tendsto_centralBinomHalf_mul_sqrt
  filter_upwards [eventually_ge_atTop 1] with m hm
  exact (Real.sqrt_pos.mpr (mul_pos Real.pi_pos (Nat.cast_pos.mpr hm))).ne'

/-! ### 2. Asymptotics of $q_{2m}(\mathcal{E})$ and odd-degree parity obstruction -/

private lemma cycleProdProb_evenPos_two_mul_real {m : ℕ} (hm : 2 ≤ m) :
    (cycleProdProb (2 * m) evenPos : ℝ) = ((2 * (m : ℝ)) / (2 * (m : ℝ) + 1)) *
      ∑ j ∈ Finset.range (m - 1),
        (Real.centralBinomHalf j - Real.centralBinomHalf (j + 1)) *
          Real.centralBinomHalf (m - 1 - j) *
          (1 - (((2 * m).choose (2 * (m - 1 - j)) : ℝ))⁻¹) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel, cycleProdProb_evenPos_of_even_antidiagonal (by omega)
      (even_two_mul (n + 1)), Nat.mul_div_cancel_left (n + 1) (by decide),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast
  have hsum_split :
      (∑ k ∈ Finset.range (n + 1 + 1),
        (1 / (k : ℝ)) * (((2 * (k - 1)).choose (k - 1) : ℝ)) *
          (((2 * (n + 1 - k)).choose (n + 1 - k) : ℝ)) *
          (1 - (((2 * (n + 1)).choose (2 * (n + 1 - k)) : ℝ))⁻¹)) =
      ∑ j ∈ Finset.range n,
        (1 / ((j + 1 : ℕ) : ℝ)) * (((2 * j).choose j : ℝ)) *
          (((2 * (n - j)).choose (n - j) : ℝ)) *
          (1 - (((2 * (n + 1)).choose (2 * (n - j)) : ℝ))⁻¹) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, div_zero, zero_mul, add_zero]
    rw [Finset.sum_range_succ]
    have htop : (1 / ((n + 1 : ℕ) : ℝ)) * (((2 * (n + 1 - 1)).choose (n + 1 - 1) : ℝ)) *
        (((2 * (n + 1 - (n + 1))).choose (n + 1 - (n + 1)) : ℝ)) *
        (1 - (((2 * (n + 1)).choose (2 * (n + 1 - (n + 1))) : ℝ))⁻¹) = 0 := by simp
    rw [htop, add_zero]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.add_sub_cancel, Nat.add_sub_add_right]
  rw [hsum_split, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < n := Finset.mem_range.mp hj
  set ℓ := n - j
  have h2pow : (2 : ℝ) ^ (2 * (n + 1)) = 4 * (4 : ℝ) ^ j * (4 : ℝ) ^ ℓ := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    congr 1; omega
  have h4j_ne : ((4 : ℝ) ^ j) ≠ 0 := by positivity
  have h4l_ne : ((4 : ℝ) ^ ℓ) ≠ 0 := by positivity
  have hj1_ne : ((j : ℝ) + 1) ≠ 0 := by positivity
  have hden_ne : (2 * ((n : ℝ) + 1) + 1) ≠ 0 := by positivity
  rw [Real.centralBinomHalf_sub_succ, Real.centralBinomHalf_def j, Real.centralBinomHalf_def ℓ,
    Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose, h2pow]
  push_cast; field_simp [h4j_ne, h4l_ne, hj1_ne, hden_ne]; ring

private lemma sum_range_inv_sqrt_succ_le (L : ℕ) :
    ∑ r ∈ Finset.range L, 1 / Real.sqrt ((r : ℝ) + 1) ≤ 2 * Real.sqrt (L : ℝ) := by
  have hterm : ∀ r ∈ Finset.range L, 1 / Real.sqrt ((r : ℝ) + 1) ≤
      2 * (Real.sqrt ((r + 1 : ℕ) : ℝ) - Real.sqrt (r : ℝ)) := fun r _ ↦ by
    set a := Real.sqrt (r : ℝ); set b := Real.sqrt ((r : ℝ) + 1)
    have hb_pos : 0 < b := Real.sqrt_pos.mpr (by positivity)
    have hab_le : a ≤ b := Real.sqrt_le_sqrt (by linarith)
    have hsq : b ^ 2 - a ^ 2 = 1 := by
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (Nat.cast_nonneg r)]; ring
    rw [show Real.sqrt ((r + 1 : ℕ) : ℝ) = b by push_cast; rfl, div_le_iff₀ hb_pos]; nlinarith
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_range_sub (fun r : ℕ ↦ Real.sqrt (r : ℝ)) L, Nat.cast_zero,
    Real.sqrt_zero, sub_zero]

private lemma cycleProdProb_evenPos_two_mul_mul_sqrt_ge {m : ℕ} (hm : 2 ≤ m) :
    ((2 * (m : ℝ)) / (2 * (m : ℝ) + 1)) * (1 - (2 * (m : ℝ))⁻¹) *
        (1 - Real.centralBinomHalf (m - 1)) *
        (Real.centralBinomHalf m * Real.sqrt (Real.pi * (m : ℝ))) ≤
      (cycleProdProb (2 * m) evenPos : ℝ) * Real.sqrt (Real.pi * (m : ℝ)) := by
  rw [cycleProdProb_evenPos_two_mul_real hm]
  have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h1m2m : 0 ≤ 1 - (2 * (m : ℝ))⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))
  have hsum_ge :
      (1 - (2 * (m : ℝ))⁻¹) * (1 - Real.centralBinomHalf (m - 1)) * Real.centralBinomHalf m ≤
        ∑ j ∈ Finset.range (m - 1),
          (Real.centralBinomHalf j - Real.centralBinomHalf (j + 1)) *
            Real.centralBinomHalf (m - 1 - j) *
            (1 - (((2 * m).choose (2 * (m - 1 - j)) : ℝ))⁻¹) := by
    have htele : 1 - Real.centralBinomHalf (m - 1) =
        ∑ j ∈ Finset.range (m - 1),
          (Real.centralBinomHalf j - Real.centralBinomHalf (j + 1)) := by
      rw [Finset.sum_range_sub', Real.centralBinomHalf_zero]
    rw [htele, mul_comm (1 - (2 * (m : ℝ))⁻¹), mul_assoc, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_lt : j < m - 1 := Finset.mem_range.mp hj
    have hw_nonneg : 0 ≤ Real.centralBinomHalf j - Real.centralBinomHalf (j + 1) :=
      sub_nonneg.mpr (Real.strictAnti_centralBinomHalf.antitone (Nat.le_succ j))
    have hc_ge : Real.centralBinomHalf m ≤ Real.centralBinomHalf (m - 1 - j) :=
      Real.strictAnti_centralBinomHalf.antitone (by omega)
    have hch_ge : (2 * (m : ℝ)) ≤ ((2 * m).choose (2 * (m - 1 - j)) : ℝ) := by
      exact_mod_cast self_le_choose (n := 2 * m) (r := 2 * (m - 1 - j)) (by omega) (by omega)
    have hbin_ge : 1 - (2 * (m : ℝ))⁻¹ ≤ 1 - (((2 * m).choose (2 * (m - 1 - j)) : ℝ))⁻¹ :=
      sub_le_sub_left (inv_anti₀ (by linarith) hch_ge) 1
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul hc_ge hbin_ge h1m2m (Real.centralBinomHalf_pos _).le) hw_nonneg).trans_eq'
      (by ring) |>.trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsum_ge (by positivity)) (Real.sqrt_nonneg _)).trans_eq' (by ring)

private lemma evenPos_two_mul_mul_sqrt_le_sum {m : ℕ} (hm : 2 ≤ m) :
    (cycleProdProb (2 * m) evenPos : ℝ) * Real.sqrt (Real.pi * (m : ℝ)) ≤
      ∑ j ∈ Finset.range (m - 1),
        (Real.centralBinomHalf j - Real.centralBinomHalf (j + 1)) *
          Real.sqrt ((m : ℝ) / ((m - 1 - j : ℕ) : ℝ)) := by
  rw [cycleProdProb_evenPos_two_mul_real hm]
  let w : ℕ → ℝ := fun j ↦ Real.centralBinomHalf j - Real.centralBinomHalf (j + 1)
  have hw_nonneg : ∀ j, 0 ≤ w j := fun j ↦
    sub_nonneg.mpr (Real.strictAnti_centralBinomHalf.antitone (Nat.le_succ j))
  have hfrac_le : (2 * (m : ℝ)) / (2 * (m : ℝ) + 1) ≤ 1 :=
    div_le_one_of_le₀ (by linarith) (by positivity)
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range (m - 1),
      w j * Real.centralBinomHalf (m - 1 - j) *
        (1 - (((2 * m).choose (2 * (m - 1 - j)) : ℝ))⁻¹) := by
    refine Finset.sum_nonneg fun j hj ↦ ?_
    have hj_lt : j < m - 1 := Finset.mem_range.mp hj
    have hch1 : (1 : ℝ) ≤ ((2 * m).choose (2 * (m - 1 - j)) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : 2 * (m - 1 - j) ≤ 2 * m)
    exact mul_nonneg (mul_nonneg (hw_nonneg j) (Real.centralBinomHalf_pos _).le)
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ hch1))
  calc (((2 * (m : ℝ)) / (2 * (m : ℝ) + 1)) *
          ∑ j ∈ Finset.range (m - 1),
            w j * Real.centralBinomHalf (m - 1 - j) *
              (1 - (((2 * m).choose (2 * (m - 1 - j)) : ℝ))⁻¹)) *
        Real.sqrt (Real.pi * (m : ℝ))
      ≤ ∑ j ∈ Finset.range (m - 1),
          w j * (Real.centralBinomHalf (m - 1 - j) * Real.sqrt (Real.pi * (m : ℝ))) *
            (1 - (((2 * m).choose (2 * (m - 1 - j)) : ℝ))⁻¹) := by
        refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfrac_le hsum_nonneg)
          (Real.sqrt_nonneg _)).trans_eq ?_
        rw [one_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ j ∈ Finset.range (m - 1), w j * Real.sqrt ((m : ℝ) / ((m - 1 - j : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj_lt : j < m - 1 := Finset.mem_range.mp hj
        set ℓ := m - 1 - j
        have h4_pos : (0 : ℝ) < (4 : ℝ) ^ ℓ := by positivity
        have hc_le : Real.centralBinomHalf ℓ ≤ 1 / Real.sqrt (Real.pi * (ℓ : ℝ)) := by
          rw [Real.centralBinomHalf_def]
          exact ((div_le_div_iff_of_pos_right h4_pos).mpr
            (Nat.centralBinom_le_four_pow_div_sqrt_pi_mul (by omega))).trans_eq
            (by field_simp [h4_pos.ne'])
        have hprod_le : Real.centralBinomHalf ℓ * Real.sqrt (Real.pi * (m : ℝ)) ≤
            Real.sqrt ((m : ℝ) / (ℓ : ℝ)) := by
          refine (mul_le_mul_of_nonneg_right hc_le (Real.sqrt_nonneg _)).trans_eq ?_
          rw [one_div_mul_eq_div, ← Real.sqrt_div (by positivity),
            mul_div_mul_left _ _ Real.pi_ne_zero]
        refine (mul_le_mul_of_nonneg_left (sub_le_self 1 (by positivity))
          (mul_nonneg (hw_nonneg j)
            (mul_nonneg (Real.centralBinomHalf_pos ℓ).le (Real.sqrt_nonneg _)))).trans ?_
        rw [mul_one]; exact mul_le_mul_of_nonneg_left hprod_le (hw_nonneg j)

private lemma cycleProdProb_evenPos_two_mul_mul_sqrt_le {m K : ℕ} (hK : 1 ≤ K)
    (hm : 2 * K + 4 ≤ m) :
    (cycleProdProb (2 * m) evenPos : ℝ) * Real.sqrt (Real.pi * (m : ℝ)) ≤
      Real.sqrt ((m : ℝ) / ((m : ℝ) - (K : ℝ))) + 2 * Real.centralBinomHalf K +
        2 / Real.sqrt (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  let w : ℕ → ℝ := fun j ↦ Real.centralBinomHalf j - Real.centralBinomHalf (j + 1)
  have hw_nonneg : ∀ j, 0 ≤ w j := fun j ↦
    sub_nonneg.mpr (Real.strictAnti_centralBinomHalf.antitone (Nat.le_succ j))
  let F : ℕ → ℝ := fun j ↦ w j * Real.sqrt ((m : ℝ) / ((m - 1 - j : ℕ) : ℝ))
  have hstep1 : (cycleProdProb (2 * m) evenPos : ℝ) * Real.sqrt (Real.pi * (m : ℝ)) ≤
      ∑ j ∈ Finset.range (m - 1), F j := evenPos_two_mul_mul_sqrt_le_sum (by omega)
  have hsplit : ∑ j ∈ Finset.range (m - 1), F j =
      (∑ j ∈ Finset.range K, F j) + (∑ j ∈ Finset.Ico K (m / 2), F j) +
        ∑ j ∈ Finset.Ico (m / 2) (m - 1), F j := by
    rw [← Finset.sum_range_add_sum_Ico F (by omega : m / 2 ≤ m - 1),
      ← Finset.sum_range_add_sum_Ico F (by omega : K ≤ m / 2)]
  have hpart1 : ∑ j ∈ Finset.range K, F j ≤ Real.sqrt ((m : ℝ) / ((m : ℝ) - (K : ℝ))) := by
    have hmK_pos : 0 < (m : ℝ) - (K : ℝ) := by
      have : (K : ℝ) < m := by exact_mod_cast (by omega : K < m)
      linarith
    have hle_j : ∀ j ∈ Finset.range K,
        F j ≤ w j * Real.sqrt ((m : ℝ) / ((m : ℝ) - (K : ℝ))) := fun j hj ↦ by
      have hjK : j < K := Finset.mem_range.mp hj
      have hden_ge : (m : ℝ) - (K : ℝ) ≤ ((m - 1 - j : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
        have : (j : ℝ) + 1 ≤ K := by exact_mod_cast (by omega : j + 1 ≤ K)
        linarith
      exact mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hm_pos.le hmK_pos hden_ge)) (hw_nonneg j)
    refine (Finset.sum_le_sum hle_j).trans ?_
    rw [← Finset.sum_mul, Finset.sum_range_sub', Real.centralBinomHalf_zero]
    exact (mul_le_mul_of_nonneg_right
      (sub_le_self 1 (Real.centralBinomHalf_pos K).le) (Real.sqrt_nonneg _)).trans_eq (one_mul _)
  have hpart2 : ∑ j ∈ Finset.Ico K (m / 2), F j ≤ 2 * Real.centralBinomHalf K := by
    have hle_j : ∀ j ∈ Finset.Ico K (m / 2), F j ≤ w j * 2 := fun j hj ↦ by
      have hj_lt : j < m / 2 := (Finset.mem_Ico.mp hj).2
      have hℓ_pos : (0 : ℝ) < ((m - 1 - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiv_le : (m : ℝ) / ((m - 1 - j : ℕ) : ℝ) ≤ 2 ^ 2 := by
        rw [div_le_iff₀ hℓ_pos]
        have : (m : ℝ) ≤ 2 * ((m - 1 - j : ℕ) : ℝ) := by
          exact_mod_cast (by omega : m ≤ 2 * (m - 1 - j))
        linarith
      exact mul_le_mul_of_nonneg_left
        ((Real.sqrt_le_sqrt hdiv_le).trans_eq (Real.sqrt_sq zero_le_two)) (hw_nonneg j)
    have htele_Ico : ∑ j ∈ Finset.Ico K (m / 2), w j =
        Real.centralBinomHalf K - Real.centralBinomHalf (m / 2) := by
      have hadd := Finset.sum_range_add_sum_Ico w (by omega : K ≤ m / 2)
      rw [Finset.sum_range_sub', Finset.sum_range_sub'] at hadd
      linarith
    refine (Finset.sum_le_sum hle_j).trans ?_
    rw [← Finset.sum_mul, htele_Ico]
    linarith [Real.centralBinomHalf_pos (m / 2)]
  have hpart3 : ∑ j ∈ Finset.Ico (m / 2) (m - 1), F j ≤ 2 / Real.sqrt (m : ℝ) := by
    have hsqrt_m_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hle_j : ∀ j ∈ Finset.Ico (m / 2) (m - 1),
        F j ≤ (1 / (m : ℝ)) * (1 / Real.sqrt ((m - 1 - j : ℕ) : ℝ)) := fun j hj ↦ by
      obtain ⟨hj_ge, hj_lt⟩ := Finset.mem_Ico.mp hj
      have h2j1 : (m : ℝ) ≤ 2 * (j : ℝ) + 1 := by exact_mod_cast (by omega : m ≤ 2 * j + 1)
      have hc_le : Real.centralBinomHalf j ≤ 1 / Real.sqrt (m : ℝ) :=
        (Real.centralBinomHalf_le_inv_sqrt j).trans
          (one_div_le_one_div_of_le hsqrt_m_pos (Real.sqrt_le_sqrt h2j1))
      have hw_le : w j ≤ 1 / ((m : ℝ) * Real.sqrt (m : ℝ)) := by
        dsimp only [w]; rw [Real.centralBinomHalf_sub_succ]
        exact (div_le_div₀ (by positivity) hc_le hm_pos (by linarith)).trans_eq
          (by rw [div_div, mul_comm])
      dsimp only [F]; rw [Real.sqrt_div hm_pos.le]
      exact (mul_le_mul_of_nonneg_right hw_le (by positivity)).trans_eq
        (by field_simp [hm_pos.ne', hsqrt_m_pos.ne'])
    set L := m - 1 - m / 2
    have hreindex : ∑ j ∈ Finset.Ico (m / 2) (m - 1), (1 / Real.sqrt ((m - 1 - j : ℕ) : ℝ)) =
        ∑ r ∈ Finset.range L, 1 / Real.sqrt ((r : ℝ) + 1) := by
      refine Finset.sum_nbij' (fun j ↦ m - 2 - j) (fun r ↦ m - 2 - r) ?_ ?_ ?_ ?_ ?_
      · intro j hj; obtain ⟨_, _⟩ := Finset.mem_Ico.mp hj; exact Finset.mem_range.mpr (by omega)
      · intro r hr; have := Finset.mem_range.mp hr; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro j hj; obtain ⟨_, _⟩ := Finset.mem_Ico.mp hj; omega
      · intro r hr; have := Finset.mem_range.mp hr; omega
      · intro j hj; obtain ⟨_, _⟩ := Finset.mem_Ico.mp hj
        rw [show m - 1 - j = (m - 2 - j) + 1 by omega]; push_cast; rfl
    calc ∑ j ∈ Finset.Ico (m / 2) (m - 1), F j
        ≤ (1 / (m : ℝ)) * ∑ r ∈ Finset.range L, 1 / Real.sqrt ((r : ℝ) + 1) := by
          refine (Finset.sum_le_sum hle_j).trans_eq ?_; rw [← Finset.mul_sum, hreindex]
      _ ≤ (1 / (m : ℝ)) * (2 * Real.sqrt (m : ℝ)) :=
          mul_le_mul_of_nonneg_left ((sum_range_inv_sqrt_succ_le L).trans
            (by gcongr; exact_mod_cast (by omega : L ≤ m))) (by positivity)
      _ = 2 / Real.sqrt (m : ℝ) := by
          have hsq := Real.mul_self_sqrt hm_pos.le
          field_simp [hm_pos.ne', hsqrt_m_pos.ne']; linarith
  linarith [hstep1, hsplit, hpart1, hpart2, hpart3]

/-- Exact asymptotic limit $\lim_{m \to \infty} q_{2m}(\mathcal{E}) \sqrt{\pi m} = 1$. -/
theorem tendsto_cycleProdProb_evenPos_two_mul_mul_sqrt :
    Tendsto (fun m : ℕ ↦ (cycleProdProb (2 * m) evenPos : ℝ) * Real.sqrt (Real.pi * (m : ℝ)))
      atTop (𝓝 1) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have h1 : Tendsto (fun m : ℕ ↦ (2 * (m : ℝ)) / (2 * (m : ℝ) + 1)) atTop (𝓝 1) := by
      simpa only [add_zero] using tendsto_two_mul_add_div_two_mul_add 0 1
    have h2 : Tendsto (fun m : ℕ ↦ 1 - (2 * (m : ℝ))⁻¹) atTop (𝓝 1) := by
      simpa only [sub_zero, Function.comp_apply] using tendsto_const_nhds.sub
        (tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
    have h3 : Tendsto (fun m : ℕ ↦ 1 - Real.centralBinomHalf (m - 1)) atTop (𝓝 1) := by
      simpa only [sub_zero, Function.comp_apply] using tendsto_const_nhds.sub
        (Real.tendsto_centralBinomHalf_atTop.comp (tendsto_sub_atTop_nat 1))
    have hlow_lim := ((h1.mul h2).mul h3).mul tendsto_centralBinomHalf_mul_sqrt
    rw [show (1 : ℝ) * 1 * 1 * 1 = 1 by norm_num] at hlow_lim
    filter_upwards [hlow_lim.eventually (eventually_gt_nhds ha), eventually_ge_atTop 2]
      with m hm_gt hm2
    exact hm_gt.trans_le (cycleProdProb_evenPos_two_mul_mul_sqrt_ge hm2)
  · have hε : 0 < (b - 1) / 3 := by linarith
    obtain ⟨K₀, hK₀⟩ :=
      (Filter.tendsto_atTop'.mp Real.tendsto_centralBinomHalf_atTop) _ (Iio_mem_nhds hε)
    set K := max K₀ 1
    have hK1 : 1 ≤ K := le_max_right K₀ 1
    have hcK : Real.centralBinomHalf K < (b - 1) / 3 := hK₀ K (le_max_left K₀ 1)
    have hrat : Tendsto (fun m : ℕ ↦ 1 / (1 - (K : ℝ) / (m : ℝ))) atTop (𝓝 (1 / (1 - 0))) :=
      tendsto_const_nhds.div
        (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
        (by norm_num)
    rw [show (1 : ℝ) / (1 - 0) = 1 by norm_num] at hrat
    have h1 : Tendsto (fun m : ℕ ↦ Real.sqrt ((m : ℝ) / ((m : ℝ) - (K : ℝ)))) atTop (𝓝 1) := by
      refine (tendsto_sqrt_one hrat).congr' ?_
      filter_upwards [eventually_ge_atTop (K + 1)] with m hm
      congr 1; field_simp [Nat.cast_ne_zero (R := ℝ).mpr (by omega : m ≠ 0)]
    have h3 : Tendsto (fun m : ℕ ↦ 2 / Real.sqrt (m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hup_lim := (h1.add (tendsto_const_nhds (x := 2 * Real.centralBinomHalf K))).add h3
    have hlim_lt : 1 + 2 * Real.centralBinomHalf K + 0 < b := by linarith
    filter_upwards [hup_lim.eventually (eventually_lt_nhds hlim_lt),
      eventually_ge_atTop (2 * K + 4)] with m hm_lt hm_ge
    exact (cycleProdProb_evenPos_two_mul_mul_sqrt_le hK1 hm_ge).trans_lt hm_lt

/-- Even-degree asymptotic equivalence $q_{2m}(\mathcal{E}) \sim 1 / \sqrt{\pi m}$ as
$m \to \infty$. -/
theorem isEquivalent_cycleProdProb_evenPos_two_mul_inv_sqrt :
    (fun m : ℕ ↦ (cycleProdProb (2 * m) evenPos : ℝ)) ~[atTop]
      (fun m : ℕ ↦ 1 / Real.sqrt (Real.pi * (m : ℝ))) := by
  refine isEquivalent_of_tendsto_mul one_ne_zero ?_ tendsto_cycleProdProb_evenPos_two_mul_mul_sqrt
  filter_upwards [eventually_ge_atTop 1] with m hm
  exact (Real.sqrt_pos.mpr (mul_pos Real.pi_pos (Nat.cast_pos.mpr hm))).ne'

/-- Even-degree asymptotic equivalence $q_{2m}(\mathcal{E}) \sim (\pi (2m) / 2)^{-1/2}$ as
$m \to \infty$. -/
theorem isEquivalent_cycleProdProb_evenPos_two_mul :
    (fun m : ℕ ↦ (cycleProdProb (2 * m) evenPos : ℝ)) ~[atTop]
      (fun m : ℕ ↦ (Real.pi * ((2 * m : ℕ) : ℝ) / 2) ^ (-(1 / 2 : ℝ))) := by
  refine isEquivalent_cycleProdProb_evenPos_two_mul_inv_sqrt.congr_right ?_
  filter_upwards with m
  rw [show Real.pi * ((2 * m : ℕ) : ℝ) / 2 = Real.pi * (m : ℝ) by push_cast; ring,
    rpow_neg_one_half_eq_one_div_sqrt (by positivity)]

private lemma not_isEquivalent_of_comp_zero_pos {u v : ℕ → ℝ} {k : ℕ → ℕ}
    (hk : Tendsto k atTop atTop) (hu : ∀ m, u (k m) = 0) (hv : ∀ m, 0 < v (k m)) :
    ¬ (u ~[atTop] v) := by
  intro h
  have hcomp := h.comp_tendsto hk
  have hzero : u ∘ k = 0 := funext hu
  rw [hzero] at hcomp
  obtain ⟨m, hm⟩ := (isEquivalent_zero_iff_eventually_zero.mp hcomp.symm).exists
  exact (hv m).ne' hm

/-- Along unrestricted $N \to \infty$, $q_N(\mathcal{E})$ is not asymptotically equivalent to
$(\pi N / 2)^{-1/2}$ because $q_{2m+1}(\mathcal{E}) = 0$ for every odd $N = 2m + 1$. -/
theorem not_isEquivalent_cycleProdProb_evenPos_atTop :
    ¬ ((fun N : ℕ ↦ (cycleProdProb N evenPos : ℝ)) ~[atTop]
      (fun N : ℕ ↦ (Real.pi * (N : ℝ) / 2) ^ (-(1 / 2 : ℝ)))) :=
  not_isEquivalent_of_comp_zero_pos (k := fun m ↦ 2 * m + 1)
    (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ hm ↦ by omega⟩)
    (fun m ↦ by simp [cycleProdProb_evenPos_of_odd ⟨m, rfl⟩])
    (fun m ↦ Real.rpow_pos_of_pos (by positivity) _)

/-- Inverse-square-root form of `not_isEquivalent_cycleProdProb_evenPos_atTop`: along unrestricted
$N \to \infty$, $q_N(\mathcal{E})$ is not asymptotically equivalent to $1 / \sqrt{\pi N / 2}$. -/
theorem not_isEquivalent_cycleProdProb_evenPos_inv_sqrt_atTop :
    ¬ ((fun N : ℕ ↦ (cycleProdProb N evenPos : ℝ)) ~[atTop]
      (fun N : ℕ ↦ 1 / Real.sqrt (Real.pi * (N : ℝ) / 2))) := fun h ↦
  not_isEquivalent_cycleProdProb_evenPos_atTop <| h.congr_right <|
    Eventually.of_forall fun _ ↦ (rpow_neg_one_half_eq_one_div_sqrt (by positivity)).symm

/-! ### 3. Sharp repaired asymptotic $q_N(\mathcal{O}) \sim 2 (\pi N / 2)^{-1/2}$ -/

private lemma mul_sum_choose_eq_centralBinomHalf (n : ℕ) (num den : ℝ) (hden : den ≠ 0)
    (w : ℕ → ℝ) :
    (num / (den * (2 : ℝ) ^ (2 * n))) *
        (∑ k ∈ Finset.range (n + 1),
          ((2 * k).choose k : ℝ) * ((2 * (n - k)).choose (n - k) : ℝ) * w k) =
      (num / den) * ∑ k ∈ Finset.range (n + 1),
        Real.centralBinomHalf k * Real.centralBinomHalf (n - k) * w k := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h2pow : (2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ k * (4 : ℝ) ^ (n - k) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1; omega
  have h4k_ne : ((4 : ℝ) ^ k) ≠ 0 := by positivity
  have h4nk_ne : ((4 : ℝ) ^ (n - k)) ≠ 0 := by positivity
  rw [Real.centralBinomHalf_def k, Real.centralBinomHalf_def (n - k),
    Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose, h2pow]
  field_simp [h4k_ne, h4nk_ne, hden]

private lemma sum_centralBinomHalf_mul_le {n : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.range (n + 1)) {w : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ k ∈ S, w k ≤ B) :
    ∑ k ∈ S, Real.centralBinomHalf k * Real.centralBinomHalf (n - k) * w k ≤ B := by
  calc ∑ k ∈ S, Real.centralBinomHalf k * Real.centralBinomHalf (n - k) * w k
      ≤ ∑ k ∈ S, Real.centralBinomHalf k * Real.centralBinomHalf (n - k) * B :=
        Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hw k hk)
          (mul_nonneg (Real.centralBinomHalf_pos _).le (Real.centralBinomHalf_pos _).le)
    _ ≤ (∑ k ∈ Finset.range (n + 1),
          Real.centralBinomHalf k * Real.centralBinomHalf (n - k)) * B := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg hS fun k _ _ ↦
            mul_nonneg (Real.centralBinomHalf_pos _).le (Real.centralBinomHalf_pos _).le) hB
    _ = B := by rw [Real.sum_range_centralBinomHalf_mul n, one_mul]

private lemma cycleProdProb_oddPos_even_bounds {m : ℕ} (hm : 2 ≤ m) :
    ((2 * (m : ℝ)) / (2 * (m : ℝ) + 1)) * (2 * Real.centralBinomHalf m) ≤
        (cycleProdProb (2 * m) oddPos : ℝ) ∧
      (cycleProdProb (2 * m) oddPos : ℝ) ≤
        ((2 * (m : ℝ)) / (2 * (m : ℝ) + 1)) * (2 * Real.centralBinomHalf m) +
          2 / (2 * (m : ℝ) + 1) := by
  have h2m_pos : 0 < 2 * (m : ℝ) := by
    have : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    positivity
  have hden_ne : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  rw [cycleProdProb_oddPos_of_even (by omega) (even_two_mul m),
    Nat.mul_div_cancel_left m (by decide), show (2 * m - 2) / 2 = m - 1 by omega,
    show 2 * m - 2 = 2 * (m - 1) by omega,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast
  rw [mul_comm ((2 : ℝ) ^ (2 * m)) (2 * (m : ℝ) + 1),
    mul_comm ((2 : ℝ) ^ (2 * (m - 1 : ℕ))) (2 * (m : ℝ) + 1),
    mul_sum_choose_eq_centralBinomHalf m (2 * (m : ℝ)) (2 * (m : ℝ) + 1) hden_ne,
    mul_sum_choose_eq_centralBinomHalf (m - 1) (2 * (m : ℝ)) (2 * (m : ℝ) + 1) hden_ne]
  let g₁ : ℕ → ℝ := fun k ↦
    Real.centralBinomHalf k * Real.centralBinomHalf (m - k) *
      (((2 * m).choose (2 * (m - k)) : ℝ))⁻¹
  let g₂ : ℕ → ℝ := fun k ↦
    Real.centralBinomHalf k * Real.centralBinomHalf (m - 1 - k) *
      (((2 * m).choose (2 * (m - 1 - k) + 1) : ℝ))⁻¹
  change ((2 * (m : ℝ)) / (2 * (m : ℝ) + 1)) * (2 * Real.centralBinomHalf m) ≤
      ((2 * (m : ℝ)) / (2 * (m : ℝ) + 1)) * (∑ k ∈ Finset.range (m + 1), g₁ k) +
        ((2 * (m : ℝ)) / (2 * (m : ℝ) + 1)) * (∑ k ∈ Finset.range (m - 1 + 1), g₂ k) ∧ _
  have hg₁_split : ∑ k ∈ Finset.range (m + 1), g₁ k =
      2 * Real.centralBinomHalf m + ∑ k ∈ Finset.Ico 1 m, g₁ k := by
    rw [Finset.sum_range_succ, ← Finset.sum_range_add_sum_Ico g₁ (by omega : 1 ≤ m),
      Finset.range_one, Finset.sum_singleton]
    have hg0 : g₁ 0 = Real.centralBinomHalf m := by
      simp [g₁, Real.centralBinomHalf_zero, Nat.choose_self]
    have hgm : g₁ m = Real.centralBinomHalf m := by simp [g₁, Real.centralBinomHalf_zero]
    rw [hg0, hgm]; ring
  have hmid_le : ∑ k ∈ Finset.Ico 1 m, g₁ k ≤ (2 * (m : ℝ))⁻¹ :=
    sum_centralBinomHalf_mul_le
      (fun k hk ↦ Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hk).2; omega))
      (by positivity) fun k hk ↦ by
        obtain ⟨_, _⟩ := Finset.mem_Ico.mp hk
        exact inv_anti₀ h2m_pos
          (by exact_mod_cast self_le_choose (n := 2 * m) (r := 2 * (m - k)) (by omega) (by omega))
  have hg₂_le : ∑ k ∈ Finset.range (m - 1 + 1), g₂ k ≤ (2 * (m : ℝ))⁻¹ :=
    sum_centralBinomHalf_mul_le Finset.Subset.rfl (by positivity) fun k hk ↦ by
      have := Finset.mem_range.mp hk
      exact inv_anti₀ h2m_pos (by
        exact_mod_cast self_le_choose (n := 2 * m) (r := 2 * (m - 1 - k) + 1) (by omega) (by omega))
  have hnonneg1 : 0 ≤ ((2 * (m : ℝ)) / (2 * (m : ℝ) + 1)) * ∑ k ∈ Finset.Ico 1 m, g₁ k :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ mul_nonneg
      (mul_nonneg (Real.centralBinomHalf_pos _).le (Real.centralBinomHalf_pos _).le)
      (by positivity))
  have hnonneg2 : 0 ≤ ((2 * (m : ℝ)) / (2 * (m : ℝ) + 1)) * ∑ k ∈ Finset.range (m - 1 + 1), g₂ k :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ mul_nonneg
      (mul_nonneg (Real.centralBinomHalf_pos _).le (Real.centralBinomHalf_pos _).le)
      (by positivity))
  have hrem_le : ((2 * (m : ℝ)) / (2 * (m : ℝ) + 1)) * (∑ k ∈ Finset.Ico 1 m, g₁ k) +
      ((2 * (m : ℝ)) / (2 * (m : ℝ) + 1)) * (∑ k ∈ Finset.range (m - 1 + 1), g₂ k) ≤
      2 / (2 * (m : ℝ) + 1) := by
    refine (add_le_add (mul_le_mul_of_nonneg_left hmid_le (by positivity))
      (mul_le_mul_of_nonneg_left hg₂_le (by positivity))).trans_eq ?_
    field_simp [h2m_pos.ne']; ring
  rw [hg₁_split, mul_add]; exact ⟨by linarith, by linarith⟩

private lemma cycleProdProb_oddPos_odd_bounds {m : ℕ} (hm : 2 ≤ m) :
    ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) *
        (2 * Real.centralBinomHalf m * (1 + (2 * (m : ℝ) + 1)⁻¹)) ≤
        (cycleProdProb (2 * m + 1) oddPos : ℝ) ∧
      (cycleProdProb (2 * m + 1) oddPos : ℝ) ≤
        ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) *
          (2 * Real.centralBinomHalf m * (1 + (2 * (m : ℝ) + 1)⁻¹)) +
          2 / (2 * (m : ℝ) + 2) := by
  have h2m1_pos : 0 < 2 * (m : ℝ) + 1 := by positivity
  rw [cycleProdProb_oddPos_of_odd ⟨m, rfl⟩, Nat.add_sub_cancel,
    Nat.mul_div_cancel_left m (by decide), Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast
  rw [show 2 * (m : ℝ) + 1 + 1 = 2 * (m : ℝ) + 2 by ring,
    mul_sum_choose_eq_centralBinomHalf m (2 * (m : ℝ) + 1) (2 * (m : ℝ) + 2) (by positivity)]
  let g : ℕ → ℝ := fun ℓ ↦ Real.centralBinomHalf ℓ * Real.centralBinomHalf (m - ℓ) *
    ((((2 * m + 1).choose (2 * ℓ) : ℝ))⁻¹ + (((2 * m + 1).choose (2 * ℓ + 1) : ℝ))⁻¹)
  change _ ≤ ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) * (∑ ℓ ∈ Finset.range (m + 1), g ℓ) ∧
    ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) * (∑ ℓ ∈ Finset.range (m + 1), g ℓ) ≤ _
  have hg_split : ∑ ℓ ∈ Finset.range (m + 1), g ℓ =
      2 * Real.centralBinomHalf m * (1 + (2 * (m : ℝ) + 1)⁻¹) + ∑ ℓ ∈ Finset.Ico 1 m, g ℓ := by
    rw [Finset.sum_range_succ, ← Finset.sum_range_add_sum_Ico g (by omega : 1 ≤ m),
      Finset.range_one, Finset.sum_singleton]
    have hg0 : g 0 = Real.centralBinomHalf m * (1 + (2 * (m : ℝ) + 1)⁻¹) := by
      simp [g, Real.centralBinomHalf_zero]
    have hgm : g m = Real.centralBinomHalf m * ((2 * (m : ℝ) + 1)⁻¹ + 1) := by
      simp [g, Real.centralBinomHalf_zero, Nat.choose_self]
    rw [hg0, hgm]; ring
  have hmid_le : ∑ ℓ ∈ Finset.Ico 1 m, g ℓ ≤ 2 * (2 * (m : ℝ) + 1)⁻¹ :=
    sum_centralBinomHalf_mul_le
      (fun ℓ hℓ ↦ Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hℓ).2; omega))
      (by positivity) fun ℓ hℓ ↦ by
        obtain ⟨_, _⟩ := Finset.mem_Ico.mp hℓ
        have hch1 : (2 * (m : ℝ) + 1) ≤ ((2 * m + 1).choose (2 * ℓ) : ℝ) := by
          exact_mod_cast self_le_choose (n := 2 * m + 1) (r := 2 * ℓ) (by omega) (by omega)
        have hch2 : (2 * (m : ℝ) + 1) ≤ ((2 * m + 1).choose (2 * ℓ + 1) : ℝ) := by
          exact_mod_cast self_le_choose (n := 2 * m + 1) (r := 2 * ℓ + 1) (by omega) (by omega)
        linarith [inv_anti₀ h2m1_pos hch1, inv_anti₀ h2m1_pos hch2]
  have hnonneg : 0 ≤ ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) * ∑ ℓ ∈ Finset.Ico 1 m, g ℓ :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ mul_nonneg
      (mul_nonneg (Real.centralBinomHalf_pos _).le (Real.centralBinomHalf_pos _).le)
      (by positivity))
  have hrem_le : ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) * (∑ ℓ ∈ Finset.Ico 1 m, g ℓ) ≤
      2 / (2 * (m : ℝ) + 2) :=
    (mul_le_mul_of_nonneg_left hmid_le (by positivity)).trans_eq (by field_simp [h2m1_pos.ne'])
  rw [hg_split, mul_add]; exact ⟨by linarith, by linarith⟩

private lemma tendsto_two_div_two_mul_add_mul_sqrt {c : ℝ} (hc : 0 ≤ c) {f : ℕ → ℝ}
    (hf_le : ∀ m, f m ≤ Real.pi * ((m : ℝ) + 1)) :
    Tendsto (fun m : ℕ ↦ (2 / (2 * (m : ℝ) + c)) * Real.sqrt (f m)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun m : ℕ ↦ Real.sqrt ((2 * Real.pi) / (m : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall fun _ ↦ mul_nonneg (by positivity) (Real.sqrt_nonneg _)) ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  calc (2 / (2 * (m : ℝ) + c)) * Real.sqrt (f m)
      ≤ (2 / (2 * (m : ℝ))) * Real.sqrt (Real.pi * (2 * (m : ℝ))) :=
        mul_le_mul (div_le_div_of_nonneg_left zero_le_two (by positivity) (by linarith))
          (Real.sqrt_le_sqrt ((hf_le m).trans (by nlinarith [Real.pi_pos])))
          (Real.sqrt_nonneg _) (by positivity)
    _ = Real.sqrt ((1 / (m : ℝ)) ^ 2) * Real.sqrt (Real.pi * (2 * (m : ℝ))) := by
        rw [Real.sqrt_sq (by positivity)]; congr 1; field_simp [hm_pos.ne']
    _ = Real.sqrt ((2 * Real.pi) / (m : ℝ)) := by
        rw [← Real.sqrt_mul (sq_nonneg _)]; congr 1; field_simp [hm_pos.ne']

/-- Full-sequence asymptotic limit $\lim_{N \to \infty} q_N(\mathcal{O}) \sqrt{\pi N / 2} = 2$. -/
theorem tendsto_cycleProdProb_oddPos_mul_sqrt :
    Tendsto (fun N : ℕ ↦ (cycleProdProb N oddPos : ℝ) * Real.sqrt (Real.pi * (N : ℝ) / 2))
      atTop (𝓝 2) := by
  refine tendsto_atTop_of_even_and_odd ?_ ?_
  · have hfrac : Tendsto (fun m : ℕ ↦ (2 * (m : ℝ)) / (2 * (m : ℝ) + 1)) atTop (𝓝 1) := by
      simpa only [add_zero] using tendsto_two_mul_add_div_two_mul_add 0 1
    have hmain := (hfrac.mul (tendsto_const_nhds (x := (2 : ℝ)))).mul
      tendsto_centralBinomHalf_mul_sqrt
    rw [show (1 : ℝ) * 2 * 1 = 2 by norm_num] at hmain
    have herr := tendsto_two_div_two_mul_add_mul_sqrt (c := 1) zero_le_one
      (f := fun m ↦ Real.pi * (m : ℝ)) (fun _ ↦ by nlinarith [Real.pi_pos])
    have hup := hmain.add herr; rw [add_zero] at hup
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmain hup ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with m hm
      rw [show Real.pi * ((2 * m : ℕ) : ℝ) / 2 = Real.pi * (m : ℝ) by push_cast; ring]
      exact (mul_le_mul_of_nonneg_right (cycleProdProb_oddPos_even_bounds hm).1
        (Real.sqrt_nonneg _)).trans_eq' (by ring)
    · filter_upwards [eventually_ge_atTop 2] with m hm
      rw [show Real.pi * ((2 * m : ℕ) : ℝ) / 2 = Real.pi * (m : ℝ) by push_cast; ring]
      exact (mul_le_mul_of_nonneg_right (cycleProdProb_oddPos_even_bounds hm).2
        (Real.sqrt_nonneg _)).trans_eq (by ring)
  · have hrat0 : Tendsto (fun m : ℕ ↦ (2 * (m : ℝ) + 1) / (2 * (m : ℝ))) atTop (𝓝 1) := by
      simpa only [add_zero] using tendsto_two_mul_add_div_two_mul_add 1 0
    have h1_inv : Tendsto (fun m : ℕ ↦ 1 + (2 * (m : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
      simpa only [add_zero, Function.comp_apply] using tendsto_const_nhds.add
        (tendsto_inv_atTop_zero.comp (((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
          (by norm_num : (0 : ℝ) < 2)).atTop_add tendsto_const_nhds))
    have hmain := ((((tendsto_two_mul_add_div_two_mul_add 1 2).mul
      (tendsto_const_nhds (x := (2 : ℝ)))).mul h1_inv).mul
      tendsto_centralBinomHalf_mul_sqrt).mul (tendsto_sqrt_one hrat0)
    rw [show (1 : ℝ) * 2 * 1 * 1 * 1 = 2 by norm_num] at hmain
    have herr := tendsto_two_div_two_mul_add_mul_sqrt (c := 2) zero_le_two
      (f := fun m ↦ Real.pi * ((2 * m + 1 : ℕ) : ℝ) / 2)
      (fun _ ↦ by push_cast; nlinarith [Real.pi_pos])
    have hup := hmain.add herr; rw [add_zero] at hup
    have hsqrt_split : ∀ m : ℕ, 1 ≤ m →
        Real.sqrt (Real.pi * ((2 * m + 1 : ℕ) : ℝ) / 2) =
          Real.sqrt (Real.pi * (m : ℝ)) * Real.sqrt ((2 * (m : ℝ) + 1) / (2 * (m : ℝ))) := by
      intro m hm; rw [← Real.sqrt_mul (by positivity)]
      congr 1; push_cast; field_simp [(Nat.cast_pos (α := ℝ).mpr hm).ne']
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmain hup ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with m hm
      refine (mul_le_mul_of_nonneg_right (cycleProdProb_oddPos_odd_bounds hm).1
        (Real.sqrt_nonneg _)).trans_eq' ?_
      rw [hsqrt_split m (by omega)]; ring
    · filter_upwards [eventually_ge_atTop 2] with m hm
      refine (mul_le_mul_of_nonneg_right (cycleProdProb_oddPos_odd_bounds hm).2
        (Real.sqrt_nonneg _)).trans_eq ?_
      rw [add_mul, hsqrt_split m (by omega)]; ring

/-- Full-sequence asymptotic equivalence $q_N(\mathcal{O}) \sim 2 / \sqrt{\pi N / 2}$ as
$N \to \infty$. -/
theorem isEquivalent_cycleProdProb_oddPos_atTop_inv_sqrt :
    (fun N : ℕ ↦ (cycleProdProb N oddPos : ℝ)) ~[atTop]
      (fun N : ℕ ↦ 2 / Real.sqrt (Real.pi * (N : ℝ) / 2)) := by
  refine isEquivalent_of_tendsto_mul two_ne_zero ?_ tendsto_cycleProdProb_oddPos_mul_sqrt
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  exact (Real.sqrt_pos.mpr (by positivity)).ne'

/-- Full-sequence asymptotic equivalence $q_N(\mathcal{O}) \sim 2 (\pi N / 2)^{-1/2}$ as
$N \to \infty$. -/
theorem isEquivalent_cycleProdProb_oddPos_atTop :
    (fun N : ℕ ↦ (cycleProdProb N oddPos : ℝ)) ~[atTop]
      (fun N : ℕ ↦ 2 * (Real.pi * (N : ℝ) / 2) ^ (-(1 / 2 : ℝ))) :=
  isEquivalent_cycleProdProb_oddPos_atTop_inv_sqrt.congr_right <| Eventually.of_forall fun _ ↦ by
    dsimp only; rw [rpow_neg_one_half_eq_one_div_sqrt (by positivity), mul_one_div]

/-- Disproof of the unscaled coefficient $1$ for $q_N(\mathcal{O})$: $q_N(\mathcal{O})$ is not
asymptotically equivalent to $(\pi N / 2)^{-1/2}$ as $N \to \infty$. -/
theorem not_isEquivalent_cycleProdProb_oddPos_one_atTop :
    ¬ ((fun N : ℕ ↦ (cycleProdProb N oddPos : ℝ)) ~[atTop]
      (fun N : ℕ ↦ (Real.pi * (N : ℝ) / 2) ^ (-(1 / 2 : ℝ)))) := by
  intro h1
  have hnz : ∀ᶠ N : ℕ in atTop, (Real.pi * (N : ℝ) / 2) ^ (-(1 / 2 : ℝ)) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    exact (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hmul : Tendsto (fun N : ℕ ↦ (cycleProdProb N oddPos : ℝ) *
      Real.sqrt (Real.pi * (N : ℝ) / 2)) atTop (𝓝 1) := by
    refine ((Asymptotics.isEquivalent_iff_tendsto_one hnz).mp h1).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N _
    change (cycleProdProb N oddPos : ℝ) / (Real.pi * (N : ℝ) / 2) ^ (-(1 / 2 : ℝ)) = _
    rw [rpow_neg_one_half_eq_one_div_sqrt (by positivity), one_div, div_inv_eq_mul]
  have h21 : (2 : ℝ) = 1 := tendsto_nhds_unique tendsto_cycleProdProb_oddPos_mul_sqrt hmul
  norm_num at h21

/-- Inverse-square-root form of `not_isEquivalent_cycleProdProb_oddPos_one_atTop`. -/
theorem not_isEquivalent_cycleProdProb_oddPos_one_inv_sqrt_atTop :
    ¬ ((fun N : ℕ ↦ (cycleProdProb N oddPos : ℝ)) ~[atTop]
      (fun N : ℕ ↦ 1 / Real.sqrt (Real.pi * (N : ℝ) / 2))) := fun h ↦
  not_isEquivalent_cycleProdProb_oddPos_one_atTop <| h.congr_right <|
    Eventually.of_forall fun _ ↦ (rpow_neg_one_half_eq_one_div_sqrt (by positivity)).symm

/-! ### 4. Counting and asymptotic lower bounds for block transposition sorting -/

/-- The finite set of permutations $u \in \mathfrak{S}_N$ requiring at least
$\lceil (N + 1) / 2 \rceil$ block transpositions to sort. -/
noncomputable def hardBtdFinset (N : ℕ) : Finset (Equiv.Perm (Fin N)) :=
  Finset.univ.filter fun u ↦ ⌈((N : ℚ) + 1) / 2⌉₊ ≤ btd u

/-- Definitional unfolding of `Papers.arxiv_2407_10024.hardBtdFinset`. -/
theorem hardBtdFinset_def (N : ℕ) :
    hardBtdFinset N = Finset.univ.filter fun u ↦ ⌈((N : ℚ) + 1) / 2⌉₊ ≤ btd u := (rfl)

/-- Membership characterization of `Papers.arxiv_2407_10024.hardBtdFinset`. -/
@[simp, grind =]
theorem mem_hardBtdFinset_iff {N : ℕ} {u : Equiv.Perm (Fin N)} :
    u ∈ hardBtdFinset N ↔ ⌈((N : ℚ) + 1) / 2⌉₊ ≤ btd u := by
  simp [hardBtdFinset_def]

/-- The fraction $|`hardBtdFinset N`| / N! \in \mathbb{R}$ of permutations in $\mathfrak{S}_N$
requiring at least $\lceil (N + 1) / 2 \rceil$ block transpositions to sort. -/
noncomputable def hardBtdFraction (N : ℕ) : ℝ :=
  ((hardBtdFinset N).card : ℝ) / (N.factorial : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2407_10024.hardBtdFraction`. -/
theorem hardBtdFraction_def (N : ℕ) :
    hardBtdFraction N = ((hardBtdFinset N).card : ℝ) / (N.factorial : ℝ) := (rfl)

/-- The sorting fraction `hardBtdFraction N` lies in $[0, 1]$ for all $N \in \mathbb{N}$. -/
theorem hardBtdFraction_mem_Icc (N : ℕ) : hardBtdFraction N ∈ Set.Icc (0 : ℝ) 1 := by
  rw [hardBtdFraction_def, Set.mem_Icc]
  have hfac_pos : (0 : ℝ) < N.factorial := Nat.cast_pos.mpr N.factorial_pos
  refine ⟨by positivity, (div_le_one hfac_pos).mpr ?_⟩
  have hle : (hardBtdFinset N).card ≤ N.factorial := by
    simpa [Fintype.card_perm, Fintype.card_fin] using (hardBtdFinset N).card_le_univ
  exact_mod_cast hle

/-- Unconditional exact counting lower bound for every $N \in \mathbb{N}$: the number of
permutations $u \in \mathfrak{S}_N$ taking at least $\lceil (N + 1) / 2 \rceil$ block transpositions
to sort is at least $N! \, q_{N+1}(\mathcal{E})$. -/
theorem card_hardBtdFinset_ge_factorial_mul_cycleProdProb (N : ℕ) :
    (N.factorial : ℚ) * cycleProdProb (N + 1) evenPos ≤ ((hardBtdFinset N).card : ℚ) := by
  have hcard := factorial_pred_mul_cycleProdProb_eq_card_finRotate (N := N + 1) (by omega) evenPos
  rw [Nat.add_sub_cancel] at hcard
  rw [hcard, hardBtdFinset_def]
  exact_mod_cast card_fullCycles_evenPos_le_card_btd_ge_ceil N

/-- Unconditional fraction lower bound for every $N \in \mathbb{N}$:
$q_{N+1}(\mathcal{E}) \le \text{`hardBtdFraction N`}$. -/
theorem cycleProdProb_succ_evenPos_le_hardBtdFraction (N : ℕ) :
    (cycleProdProb (N + 1) evenPos : ℝ) ≤ hardBtdFraction N := by
  rw [hardBtdFraction_def, le_div_iff₀' (Nat.cast_pos.mpr N.factorial_pos)]
  exact_mod_cast card_hardBtdFinset_ge_factorial_mul_cycleProdProb N

/-- Explicit positive-term central-binomial counting lower bound on `#(hardBtdFinset N)` when $N$ is
odd (so $N + 1$ is even). -/
theorem card_hardBtdFinset_odd_ge_antidiagonal {N : ℕ} (hN : Odd N) :
    (N.factorial : ℚ) * ((2 * ((N + 1 : ℕ) : ℚ) /
        ((((N + 1 : ℕ) + 1 : ℚ)) * (2 : ℚ) ^ (N + 1))) *
      ∑ p ∈ Finset.antidiagonal ((N + 1) / 2) with 1 ≤ p.1,
        (1 / (p.1 : ℚ)) * (((2 * (p.1 - 1)).choose (p.1 - 1) : ℚ)) *
          (((2 * p.2).choose p.2 : ℚ)) *
          (1 - (((N + 1).choose (2 * p.2) : ℚ))⁻¹)) ≤
      ((hardBtdFinset N).card : ℚ) := by
  have heven : Even (N + 1) := by obtain ⟨m, rfl⟩ := hN; exact ⟨m + 1, by ring⟩
  rw [← cycleProdProb_evenPos_of_even (by omega) heven]
  exact card_hardBtdFinset_ge_factorial_mul_cycleProdProb N

/-- For every even $N$, $N + 1$ is odd and therefore $q_{N+1}(\mathcal{E}) = 0$. -/
theorem cycleProdProb_succ_evenPos_of_even {N : ℕ} (hN : Even N) :
    cycleProdProb (N + 1) evenPos = 0 :=
  cycleProdProb_evenPos_of_odd hN.add_one

/-- Along unrestricted $N \to \infty$, $q_{N+1}(\mathcal{E})$ is not asymptotically equivalent to
$1 / \sqrt{\pi N / 2}$ because $q_{N+1}(\mathcal{E}) = 0$ for every even $N$. -/
theorem not_isEquivalent_cycleProdProb_succ_evenPos_atTop :
    ¬ ((fun N : ℕ ↦ (cycleProdProb (N + 1) evenPos : ℝ)) ~[atTop]
      (fun N : ℕ ↦ 1 / Real.sqrt (Real.pi * (N : ℝ) / 2))) :=
  not_isEquivalent_of_comp_zero_pos (k := fun m ↦ 2 * (m + 1))
    (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ hm ↦ by omega⟩)
    (fun m ↦ by simp [cycleProdProb_succ_evenPos_of_even (even_two_mul (m + 1))])
    (fun m ↦ by
      have : (0 : ℝ) < (2 * (m + 1) : ℕ) := Nat.cast_pos.mpr (by omega)
      positivity)

/-- Power-notation form of `not_isEquivalent_cycleProdProb_succ_evenPos_atTop`: along unrestricted
$N \to \infty$, $q_{N+1}(\mathcal{E})$ is not asymptotically equivalent to $(\pi N / 2)^{-1/2}$. -/
theorem not_isEquivalent_cycleProdProb_succ_evenPos_rpow_atTop :
    ¬ ((fun N : ℕ ↦ (cycleProdProb (N + 1) evenPos : ℝ)) ~[atTop]
      (fun N : ℕ ↦ (Real.pi * (N : ℝ) / 2) ^ (-(1 / 2 : ℝ)))) := fun h ↦
  not_isEquivalent_cycleProdProb_succ_evenPos_atTop <| h.congr_right <|
    Eventually.of_forall fun _ ↦ rpow_neg_one_half_eq_one_div_sqrt (by positivity)

/-- Along odd lengths $N = 2m + 1$,
$\lim_{m \to \infty} q_{(2m+1)+1}(\mathcal{E}) \sqrt{\pi (2m + 1) / 2} = 1$. -/
theorem tendsto_cycleProdProb_succ_evenPos_odd_mul_sqrt :
    Tendsto (fun m : ℕ ↦ (cycleProdProb ((2 * m + 1) + 1) evenPos : ℝ) *
      Real.sqrt (Real.pi * ((2 * m + 1 : ℕ) : ℝ) / 2)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun m : ℕ ↦ (cycleProdProb (2 * (m + 1)) evenPos : ℝ) *
      Real.sqrt (Real.pi * ((m + 1 : ℕ) : ℝ))) atTop (𝓝 1) :=
    tendsto_cycleProdProb_evenPos_two_mul_mul_sqrt.comp (tendsto_add_atTop_nat 1)
  have hmul := h1.mul (tendsto_sqrt_one (tendsto_two_mul_add_div_two_mul_add 1 2))
  rw [mul_one] at hmul
  refine hmul.congr fun m ↦ ?_
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  change (cycleProdProb (2 * (m + 1)) evenPos : ℝ) * Real.sqrt (Real.pi * ((m + 1 : ℕ) : ℝ)) *
      Real.sqrt ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) = _
  rw [show (2 * m + 1) + 1 = 2 * (m + 1) by omega, mul_assoc]
  congr 1
  rw [← Real.sqrt_mul (by positivity)]
  congr 1; push_cast; field_simp [hm1_pos.ne']

/-- Repaired odd-$N$ asymptotic equivalence ($N = 2m + 1$):
$q_{(2m+1)+1}(\mathcal{E}) \sim 1 / \sqrt{\pi (2m + 1) / 2}$ as $m \to \infty$. -/
theorem isEquivalent_cycleProdProb_succ_evenPos_odd :
    (fun m : ℕ ↦ (cycleProdProb ((2 * m + 1) + 1) evenPos : ℝ)) ~[atTop]
      (fun m : ℕ ↦ 1 / Real.sqrt (Real.pi * ((2 * m + 1 : ℕ) : ℝ) / 2)) :=
  isEquivalent_of_tendsto_mul one_ne_zero
    (Eventually.of_forall fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne')
    tendsto_cycleProdProb_succ_evenPos_odd_mul_sqrt

/-- Power-notation form of `isEquivalent_cycleProdProb_succ_evenPos_odd`: along odd lengths
$N = 2m + 1$, $q_{(2m+1)+1}(\mathcal{E}) \sim (\pi (2m + 1) / 2)^{-1/2}$ as $m \to \infty$. -/
theorem isEquivalent_cycleProdProb_succ_evenPos_odd_rpow :
    (fun m : ℕ ↦ (cycleProdProb ((2 * m + 1) + 1) evenPos : ℝ)) ~[atTop]
      (fun m : ℕ ↦ (Real.pi * ((2 * m + 1 : ℕ) : ℝ) / 2) ^ (-(1 / 2 : ℝ))) :=
  isEquivalent_cycleProdProb_succ_evenPos_odd.congr_right <|
    Eventually.of_forall fun _ ↦ (rpow_neg_one_half_eq_one_div_sqrt (by positivity)).symm

/-- Asymptotic sorting-fraction lower bound along odd lengths $N = 2m + 1$: for every
$\varepsilon > 0$, eventually
$(1 - \varepsilon) / \sqrt{\pi (2m + 1) / 2} \le \text{`hardBtdFraction (2 * m + 1)`}$. -/
theorem eventually_hardBtdFraction_odd_ge {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      (1 - ε) / Real.sqrt (Real.pi * ((2 * m + 1 : ℕ) : ℝ) / 2) ≤
        hardBtdFraction (2 * m + 1) := by
  have hlt : 1 - ε < 1 := by linarith
  filter_upwards [tendsto_cycleProdProb_succ_evenPos_odd_mul_sqrt.eventually
    (eventually_gt_nhds hlt)] with m hm
  have hsqrt_pos : 0 < Real.sqrt (Real.pi * ((2 * m + 1 : ℕ) : ℝ) / 2) :=
    Real.sqrt_pos.mpr (by positivity)
  exact ((div_le_iff₀ hsqrt_pos).mpr hm.le).trans
    (cycleProdProb_succ_evenPos_le_hardBtdFraction (2 * m + 1))

/-- Power-notation form of `eventually_hardBtdFraction_odd_ge`. -/
theorem eventually_hardBtdFraction_odd_ge_rpow {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      (1 - ε) * (Real.pi * ((2 * m + 1 : ℕ) : ℝ) / 2) ^ (-(1 / 2 : ℝ)) ≤
        hardBtdFraction (2 * m + 1) := by
  filter_upwards [eventually_hardBtdFraction_odd_ge hε] with m hm
  rwa [rpow_neg_one_half_eq_one_div_sqrt (by positivity), mul_one_div]

/-- Extended-real limit-inferior form of the odd-$N$ sorting-fraction lower bound:
$$1 \le \liminf_{m \to \infty} \mathrm{hardBtdFraction}(2m + 1) \sqrt{\pi (2m + 1) / 2}.$$ -/
theorem one_le_liminf_hardBtdFraction_odd_mul_sqrt :
    (1 : EReal) ≤ Filter.liminf (fun m : ℕ ↦ ((hardBtdFraction (2 * m + 1) *
      Real.sqrt (Real.pi * ((2 * m + 1 : ℕ) : ℝ) / 2) : ℝ) : EReal)) atTop := by
  have hlim := EReal.tendsto_coe.mpr tendsto_cycleProdProb_succ_evenPos_odd_mul_sqrt
  rw [EReal.coe_one] at hlim; rw [← hlim.liminf_eq]
  exact Filter.liminf_le_liminf <| Eventually.of_forall fun m ↦ EReal.coe_le_coe_iff.mpr
    (mul_le_mul_of_nonneg_right (cycleProdProb_succ_evenPos_le_hardBtdFraction (2 * m + 1))
      (Real.sqrt_nonneg _))

/-! ### 5. Explicit odd-$N$ non-vacuity witness ($N = 5$) -/

/-- Exact evaluation $q_6(\mathcal{E}) = 1 / 5$. -/
theorem cycleProdProb_six_evenPos : cycleProdProb 6 evenPos = 1 / 5 := by
  rw [cycleProdProb_evenPos_of_even_antidiagonal (by decide) (by decide),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ, Nat.choose]

/-- At least $24$ permutations in $\mathfrak{S}_5$ require at least $\lceil (5 + 1) / 2 \rceil = 3$
block transpositions to sort. -/
theorem card_hardBtdFinset_five_ge : 24 ≤ (hardBtdFinset 5).card := by
  have h := card_hardBtdFinset_ge_factorial_mul_cycleProdProb 5
  rw [cycleProdProb_six_evenPos] at h; norm_num [Nat.factorial] at h; exact_mod_cast h

/-- Concrete intended-domain witness at odd length $N = 5$ verifying $q_6(\mathcal{E}) = 1 / 5$,
`24 ≤ (hardBtdFinset 5).card`, nonemptiness of `hardBtdFinset 5`, and
`1 / 5 ≤ hardBtdFraction 5`. -/
theorem hardBtdFinset_five_nonempty_witness :
    Odd 5 ∧ cycleProdProb 6 evenPos = 1 / 5 ∧ 24 ≤ (hardBtdFinset 5).card ∧
      (hardBtdFinset 5).Nonempty ∧ (1 / 5 : ℝ) ≤ hardBtdFraction 5 := by
  have hcard := card_hardBtdFinset_five_ge
  have hfrac := cycleProdProb_succ_evenPos_le_hardBtdFraction 5
  rw [cycleProdProb_six_evenPos] at hfrac; norm_num at hfrac
  exact ⟨by decide, cycleProdProb_six_evenPos, hcard, Finset.card_pos.mp (by omega), hfrac⟩

end Papers.arxiv_2407_10024

end
