module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Reiher and Sofia Zotova,
   "Large sum-free sets in finite vector spaces I", arXiv:2408.11232 (v2),
   https://arxiv.org/abs/2408.11232. Original paper copyright (c) 2024 Christian Reiher and
   Sofia Zotova, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Cosine Estimates Modulo Eleven and Linear-Programming Bounds

This file proves the explicit rational upper bounds for $1 - \cos(2 k \pi / 11)$ ($1 \le k \le 5$),
the modulo-$11$ cosine pairing identities reducing sums over $\{1, \dots, 10\}$ to symmetric pairs
$\beta_k = \alpha_k + \alpha_{-k}$ ($1 \le k \le 5$), and the linear-programming deductions on
$(\alpha, \beta_1, \dots, \beta_5)$ used in the $p = 11$ Fourier analysis of sum-free subsets of
$\mathbb{F}_{11}^n$.

## Main declarations

* `Real.one_sub_cos_two_pi_div_eleven_le`: $1 - \cos(2\pi / 11) \le 159 / 1000$.
* `Real.one_sub_cos_four_pi_div_eleven_le`: $1 - \cos(4\pi / 11) \le 585 / 1000$.
* `Real.one_sub_cos_six_pi_div_eleven_le`: $1 - \cos(6\pi / 11) \le 1143 / 1000$.
* `Real.one_sub_cos_eight_pi_div_eleven_le`: $1 - \cos(8\pi / 11) \le 1655 / 1000$.
* `Real.one_sub_cos_ten_pi_div_eleven_le`: $1 - \cos(10\pi / 11) \le 196 / 100$.
* `Real.cos_two_mul_eleven_sub_pi_div_eleven`: symmetry
  $\cos(2(11 - k)\pi / 11) = \cos(2k\pi / 11)$ for $k \le 11$.
* `Real.sum_Icc_one_sub_cos_two_mul_pi_div_eleven_le`: rational linear upper bound for
  $\sum_{k=1}^5 (1 - \cos(2k\pi / 11)) \beta_k$ when $\beta_1, \dots, \beta_5 \ge 0$.
* `Real.eleven_div_eight_mul_le_of_le_sum_one_sub_cos_eleven`: deduction of
  $1.375\,\alpha \le 0.159\,\beta_1 + 0.585\,\beta_2 + 1.143\,\beta_3 + 1.655\,\beta_4
  + 1.96\,\beta_5$ from $11\alpha / 8 \le \sum_{k=1}^5 (1 - \cos(2k\pi / 11)) \beta_k$.
* `ZMod.sum_Icc_one_sub_cos_two_mul_pi_div_eleven` and
  `ZMod.sum_Icc_one_sub_cos_two_mul_pi_div_eleven_neg`: pairing of
  $\sum_{k=1}^{10} (1 - \cos(2k\pi / 11)) \alpha(k)$ into five symmetric pairs modulo $11$.
* `ZMod.sum_univ_eleven_eq_zero_add_paired`: decomposition of $\sum_{x \in \mathbb{Z}/11\mathbb{Z}}
  \alpha(x)$ into $\alpha(0)$ plus the five negation pairs $\alpha(k) + \alpha(-k)$.
* `Real.ten_lt_apply_five_of_eleven_lp`: linear-programming bound $10 < \beta_5$.
* `Real.two_hundred_twenty_four_div_ten_lt_of_eleven_lp`: linear-programming bound
  $22.4 < \beta_2 + \beta_4 + \beta_5$.
* `Real.ten_lt_and_lt_sum_of_eleven_lp`: combined linear-programming deduction of both
  $10 < \beta_5$ and $22.4 < \beta_2 + \beta_4 + \beta_5$.
* `Real.two_hundred_thirty_one_div_ten_lt_of_sum_eq_eleven_lp`: strengthened linear-programming
  bound $23.1 < \beta_2 + \beta_4 + \beta_5$ when $\beta_1 + \beta_2 + \beta_3 + \beta_4 + \beta_5
  = \alpha$.

## Source correspondence

Formalizes the trigonometric and linear-programming estimates inside the proof of Proposition 4.3
(`\label{prop:24}`, lines 1248--1375) of Christian Reiher and Sofia Zotova, *Large sum-free sets in
finite vector spaces I*, `arXiv:2408.11232v2`:

* `\label{eq:1156}`: `ZMod.sum_univ_eleven_eq_zero_add_paired`.
* `\label{eq:1150}`: `Real.one_sub_cos_two_pi_div_eleven_le`,
  `Real.one_sub_cos_four_pi_div_eleven_le`, `Real.one_sub_cos_six_pi_div_eleven_le`,
  `Real.one_sub_cos_eight_pi_div_eleven_le`, `Real.one_sub_cos_ten_pi_div_eleven_le`,
  `ZMod.sum_Icc_one_sub_cos_two_mul_pi_div_eleven`,
  `ZMod.sum_Icc_one_sub_cos_two_mul_pi_div_eleven_neg`,
  `Real.sum_Icc_one_sub_cos_two_mul_pi_div_eleven_le`,
  `Real.eleven_div_eight_mul_le_of_le_sum_one_sub_cos_eleven`.
* `\label{eq:beta5}`: `Real.ten_lt_apply_five_of_eleven_lp`, `Real.ten_lt_and_lt_sum_of_eleven_lp`.
* `\label{eq:224}`: `Real.two_hundred_twenty_four_div_ten_lt_of_eleven_lp`,
  `Real.ten_lt_and_lt_sum_of_eleven_lp`.
* `\label{eq:1424}`: `Real.two_hundred_thirty_one_div_ten_lt_of_sum_eq_eleven_lp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_11232

open Real

namespace Real

private lemma two_mul_sq_sub_one_le_cos_two_mul {θ c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ cos θ) :
    2 * c ^ 2 - 1 ≤ cos (2 * θ) := by
  rw [cos_two_mul]
  gcongr

private lemma one_sub_cos_mul_pi_div_eleven_le_of_rat {m target c₀ c₁ c₂ c₃ c₄ c₅ : ℝ}
    (h : 0 ≤ m ∧
      0 ≤ c₀ ∧ c₀ ≤ 1 - (m * (3141593 / 1000000) / 704) ^ 2 / 2 ∧
      0 ≤ c₁ ∧ c₁ ≤ 2 * c₀ ^ 2 - 1 ∧
      0 ≤ c₂ ∧ c₂ ≤ 2 * c₁ ^ 2 - 1 ∧
      0 ≤ c₃ ∧ c₃ ≤ 2 * c₂ ^ 2 - 1 ∧
      0 ≤ c₄ ∧ c₄ ≤ 2 * c₃ ^ 2 - 1 ∧
      0 ≤ c₅ ∧ c₅ ≤ 2 * c₄ ^ 2 - 1 ∧
      1 - target ≤ 2 * c₅ ^ 2 - 1) :
    1 - cos (m * π / 11) ≤ target := by
  rcases h with ⟨hm, hc0, h0, hc1, h1, hc2, h2, hc3, h3, hc4, h4, hc5, h5, h6⟩
  let w : ℝ := m * π / 704
  have hw0 : 0 ≤ w := by
    dsimp only [w]
    positivity
  have hw_le : w ≤ m * (3141593 / 1000000) / 704 := by
    dsimp only [w]
    have hpi : π ≤ 3141593 / 1000000 := by
      linarith [pi_lt_d6]
    gcongr
  have hcos0 : c₀ ≤ cos w := by
    refine (h0.trans ?_).trans one_sub_sq_div_two_le_cos
    gcongr
  have hcos1 : c₁ ≤ cos (2 * w) := h1.trans (two_mul_sq_sub_one_le_cos_two_mul hc0 hcos0)
  have hcos2 : c₂ ≤ cos (2 * (2 * w)) := h2.trans (two_mul_sq_sub_one_le_cos_two_mul hc1 hcos1)
  have hcos3 : c₃ ≤ cos (2 * (2 * (2 * w))) :=
    h3.trans (two_mul_sq_sub_one_le_cos_two_mul hc2 hcos2)
  have hcos4 : c₄ ≤ cos (2 * (2 * (2 * (2 * w)))) :=
    h4.trans (two_mul_sq_sub_one_le_cos_two_mul hc3 hcos3)
  have hcos5 : c₅ ≤ cos (2 * (2 * (2 * (2 * (2 * w))))) :=
    h5.trans (two_mul_sq_sub_one_le_cos_two_mul hc4 hcos4)
  have hcos6 : 1 - target ≤ cos (2 * (2 * (2 * (2 * (2 * (2 * w)))))) :=
    h6.trans (two_mul_sq_sub_one_le_cos_two_mul hc5 hcos5)
  have hangle : 2 * (2 * (2 * (2 * (2 * (2 * w))))) = m * π / 11 := by
    dsimp only [w]
    ring
  rw [hangle] at hcos6
  linarith

/-- Explicit rational upper bound $1 - \cos(2\pi / 11) \le 0.159$. -/
theorem one_sub_cos_two_pi_div_eleven_le : 1 - cos (2 * π / 11) ≤ 159 / 1000 :=
  one_sub_cos_mul_pi_div_eleven_le_of_rat
    (c₀ := 99996017 / 100000000) (c₁ := 24996017 / 25000000) (c₂ := 99936277 / 100000000)
    (c₃ := 99745189 / 100000000) (c₄ := 49491027 / 50000000) (c₅ := 4797447 / 5000000)
    (by norm_num)

/-- Explicit rational upper bound $1 - \cos(4\pi / 11) \le 0.585$. -/
theorem one_sub_cos_four_pi_div_eleven_le : 1 - cos (4 * π / 11) ≤ 585 / 1000 :=
  one_sub_cos_mul_pi_div_eleven_le_of_rat
    (c₀ := 24996017 / 25000000) (c₁ := 99936277 / 100000000) (c₂ := 99745189 / 100000000)
    (c₃ := 49491027 / 50000000) (c₄ := 4797447 / 5000000) (c₅ := 84123981 / 100000000)
    (by norm_num)

/-- Explicit rational upper bound $1 - \cos(6\pi / 11) \le 1.143$. -/
theorem one_sub_cos_six_pi_div_eleven_le : 1 - cos (6 * π / 11) ≤ 1143 / 1000 :=
  one_sub_cos_mul_pi_div_eleven_le_of_rat
    (c₀ := 19992831 / 20000000) (c₁ := 19971329 / 20000000) (c₂ := 99426991 / 100000000)
    (c₃ := 9771453 / 10000000) (c₄ := 90962587 / 100000000) (c₅ := 16370961 / 25000000)
    (by norm_num)

/-- Explicit rational upper bound $1 - \cos(8\pi / 11) \le 1.655$. -/
theorem one_sub_cos_eight_pi_div_eleven_le : 1 - cos (8 * π / 11) ≤ 1655 / 1000 :=
  one_sub_cos_mul_pi_div_eleven_le_of_rat
    (c₀ := 3997451 / 4000000) (c₁ := 99745181 / 100000000) (c₂ := 49491011 / 50000000)
    (c₃ := 95948813 / 100000000) (c₄ := 42061747 / 50000000) (c₅ := 10383811 / 25000000)
    (by norm_num)

/-- Explicit rational upper bound $1 - \cos(10\pi / 11) \le 1.96$. -/
theorem one_sub_cos_ten_pi_div_eleven_le : 1 - cos (10 * π / 11) ≤ 196 / 100 :=
  one_sub_cos_mul_pi_div_eleven_le_of_rat
    (c₀ := 9990043 / 10000000) (c₁ := 49800959 / 50000000) (c₂ := 98410841 / 100000000)
    (c₃ := 5855867 / 6250000) (c₄ := 75570833 / 100000000) (c₅ := 1777377 / 12500000)
    (by norm_num)

/-- Cosine reflection identity $\cos(2(11 - k)\pi / 11) = \cos(2k\pi / 11)$ for $k \le 11$. -/
theorem cos_two_mul_eleven_sub_pi_div_eleven {k : ℕ} (hk : k ≤ 11) :
    cos (2 * ((11 - k : ℕ) : ℝ) * π / 11) = cos (2 * (k : ℝ) * π / 11) := by
  rw [Nat.cast_sub hk, Nat.cast_ofNat,
    show 2 * ((11 : ℝ) - (k : ℝ)) * π / 11 = 2 * π - 2 * (k : ℝ) * π / 11 by ring,
    cos_two_pi_sub]

/-- Rational linear upper bound on $\sum_{k=1}^5 (1 - \cos(2k\pi / 11)) \beta_k$ for nonnegative
weights $\beta_1, \dots, \beta_5$. -/
theorem sum_Icc_one_sub_cos_two_mul_pi_div_eleven_le {β : ℕ → ℝ}
    (hβ : ∀ k ∈ Finset.Icc (1 : ℕ) 5, 0 ≤ β k) :
    ∑ k ∈ Finset.Icc (1 : ℕ) 5, (1 - cos (2 * (k : ℝ) * π / 11)) * β k ≤
      (159 / 1000) * β 1 + (585 / 1000) * β 2 + (1143 / 1000) * β 3 +
        (1655 / 1000) * β 4 + (196 / 100) * β 5 := by
  have hexpand : (Finset.Icc (1 : ℕ) 5 : Finset ℕ) = {1, 2, 3, 4, 5} := by decide
  rw [hexpand]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, Nat.cast_one,
    Nat.cast_ofNat]
  rw [show 2 * (1 : ℝ) * π / 11 = 2 * π / 11 by ring,
    show 2 * (2 : ℝ) * π / 11 = 4 * π / 11 by ring,
    show 2 * (3 : ℝ) * π / 11 = 6 * π / 11 by ring,
    show 2 * (4 : ℝ) * π / 11 = 8 * π / 11 by ring,
    show 2 * (5 : ℝ) * π / 11 = 10 * π / 11 by ring]
  have h1 := mul_le_mul_of_nonneg_right one_sub_cos_two_pi_div_eleven_le (hβ 1 (by decide))
  have h2 := mul_le_mul_of_nonneg_right one_sub_cos_four_pi_div_eleven_le (hβ 2 (by decide))
  have h3 := mul_le_mul_of_nonneg_right one_sub_cos_six_pi_div_eleven_le (hβ 3 (by decide))
  have h4 := mul_le_mul_of_nonneg_right one_sub_cos_eight_pi_div_eleven_le (hβ 4 (by decide))
  have h5 := mul_le_mul_of_nonneg_right one_sub_cos_ten_pi_div_eleven_le (hβ 5 (by decide))
  linarith

/-- If $\beta_1, \dots, \beta_5 \ge 0$ and
$11\alpha / 8 \le \sum_{k=1}^5 (1 - \cos(2k\pi / 11)) \beta_k$, then
$1.375\,\alpha \le 0.159\,\beta_1 + 0.585\,\beta_2 + 1.143\,\beta_3 + 1.655\,\beta_4
+ 1.96\,\beta_5$. -/
theorem eleven_div_eight_mul_le_of_le_sum_one_sub_cos_eleven {α : ℝ} {β : ℕ → ℝ}
    (hβ : ∀ k ∈ Finset.Icc (1 : ℕ) 5, 0 ≤ β k)
    (hα : 11 * α / 8 ≤ ∑ k ∈ Finset.Icc (1 : ℕ) 5, (1 - cos (2 * (k : ℝ) * π / 11)) * β k) :
    (1375 / 1000) * α ≤
      (159 / 1000) * β 1 + (585 / 1000) * β 2 + (1143 / 1000) * β 3 +
        (1655 / 1000) * β 4 + (196 / 100) * β 5 := by
  linarith [sum_Icc_one_sub_cos_two_mul_pi_div_eleven_le hβ]

/-- Linear-programming lower bound $10 < \beta_5$ under $\alpha \ge 33$,
$\beta_1 + \dots + \beta_5 \le \alpha$, the symmetric triple bounds $\le 24$, and the rationalized
cosine inequality. -/
theorem ten_lt_apply_five_of_eleven_lp {α : ℝ} {β : ℕ → ℝ}
    (hα : 33 ≤ α)
    (hsum : β 1 + β 2 + β 3 + β 4 + β 5 ≤ α)
    (h245 : β 2 + β 4 + β 5 ≤ 24)
    (h34 : β 3 + 2 * β 4 ≤ 24)
    (h35 : 2 * β 3 + β 5 ≤ 24)
    (hcos : (1375 / 1000) * α ≤
      (159 / 1000) * β 1 + (585 / 1000) * β 2 + (1143 / 1000) * β 3 +
        (1655 / 1000) * β 4 + (196 / 100) * β 5) :
    10 < β 5 := by
  linarith

/-- Linear-programming lower bound $22.4 < \beta_2 + \beta_4 + \beta_5$ under $\alpha \ge 33$,
the symmetric triple bounds $\le 24$, $\beta_5 \le 11$, and the rationalized cosine inequality. -/
theorem two_hundred_twenty_four_div_ten_lt_of_eleven_lp {α : ℝ} {β : ℕ → ℝ}
    (hα : 33 ≤ α)
    (h15 : β 1 + 2 * β 5 ≤ 24)
    (h34 : β 3 + 2 * β 4 ≤ 24)
    (h35 : 2 * β 3 + β 5 ≤ 24)
    (h5 : β 5 ≤ 11)
    (hcos : (1375 / 1000) * α ≤
      (159 / 1000) * β 1 + (585 / 1000) * β 2 + (1143 / 1000) * β 3 +
        (1655 / 1000) * β 4 + (196 / 100) * β 5) :
    224 / 10 < β 2 + β 4 + β 5 := by
  linarith

/-- Combined linear-programming deduction $10 < \beta_5 \wedge 22.4 < \beta_2 + \beta_4 + \beta_5$
from the full system of linear inequalities for $(\alpha, \beta_1, \dots, \beta_5)$. -/
theorem ten_lt_and_lt_sum_of_eleven_lp {α : ℝ} {β : ℕ → ℝ}
    (hα : 33 ≤ α)
    (hsum : β 1 + β 2 + β 3 + β 4 + β 5 ≤ α)
    (h15 : β 1 + 2 * β 5 ≤ 24)
    (h245 : β 2 + β 4 + β 5 ≤ 24)
    (h34 : β 3 + 2 * β 4 ≤ 24)
    (h35 : 2 * β 3 + β 5 ≤ 24)
    (h5 : β 5 ≤ 11)
    (hcos : (1375 / 1000) * α ≤
      (159 / 1000) * β 1 + (585 / 1000) * β 2 + (1143 / 1000) * β 3 +
        (1655 / 1000) * β 4 + (196 / 100) * β 5) :
    10 < β 5 ∧ 224 / 10 < β 2 + β 4 + β 5 :=
  ⟨ten_lt_apply_five_of_eleven_lp hα hsum h245 h34 h35 hcos,
    two_hundred_twenty_four_div_ten_lt_of_eleven_lp hα h15 h34 h35 h5 hcos⟩

/-- Strengthened linear-programming lower bound $23.1 < \beta_2 + \beta_4 + \beta_5$ when equality
$\beta_1 + \beta_2 + \beta_3 + \beta_4 + \beta_5 = \alpha$ holds alongside $\alpha \ge 33$, the
symmetric triple bounds $\le 24$, and the rationalized cosine inequality. -/
theorem two_hundred_thirty_one_div_ten_lt_of_sum_eq_eleven_lp {α : ℝ} {β : ℕ → ℝ}
    (hα : 33 ≤ α)
    (hsum : β 1 + β 2 + β 3 + β 4 + β 5 = α)
    (h15 : β 1 + 2 * β 5 ≤ 24)
    (h34 : β 3 + 2 * β 4 ≤ 24)
    (h35 : 2 * β 3 + β 5 ≤ 24)
    (hcos : (1375 / 1000) * α ≤
      (159 / 1000) * β 1 + (585 / 1000) * β 2 + (1143 / 1000) * β 3 +
        (1655 / 1000) * β 4 + (196 / 100) * β 5) :
    231 / 10 < β 2 + β 4 + β 5 := by
  linarith

end Real

namespace ZMod

private lemma eleven_sub_natCast_eq_neg {k : ℕ} (hk : k ≤ 11) :
    ((11 - k : ℕ) : ZMod 11) = -(k : ZMod 11) := by
  rw [Nat.cast_sub hk, ZMod.natCast_self, zero_sub]

/-- Pairing identity folding $\sum_{k=1}^{10} (1 - \cos(2k\pi / 11)) \alpha(k)$ modulo $11$ into
$\sum_{k=1}^5 (1 - \cos(2k\pi / 11)) (\alpha(k) + \alpha(11 - k))$. -/
theorem sum_Icc_one_sub_cos_two_mul_pi_div_eleven (α : ZMod 11 → ℝ) :
    ∑ k ∈ Finset.Icc (1 : ℕ) 10,
        (1 - Real.cos (2 * (k : ℝ) * Real.pi / 11)) * α (k : ZMod 11) =
      ∑ k ∈ Finset.Icc (1 : ℕ) 5,
        (1 - Real.cos (2 * (k : ℝ) * Real.pi / 11)) *
          (α (k : ZMod 11) + α ((11 - k : ℕ) : ZMod 11)) := by
  have hsplit : Finset.Icc (1 : ℕ) 10 = Finset.Icc 1 5 ∪ Finset.Icc 6 10 := by decide
  have hdisj : Disjoint (Finset.Icc (1 : ℕ) 5) (Finset.Icc 6 10) := by decide
  rw [hsplit, Finset.sum_union hdisj]
  have hbij : ∑ k ∈ Finset.Icc (6 : ℕ) 10,
        (1 - Real.cos (2 * (k : ℝ) * Real.pi / 11)) * α (k : ZMod 11) =
      ∑ k ∈ Finset.Icc (1 : ℕ) 5,
        (1 - Real.cos (2 * (k : ℝ) * Real.pi / 11)) * α ((11 - k : ℕ) : ZMod 11) := by
    refine Finset.sum_nbij' (11 - ·) (11 - ·) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      rw [Real.cos_two_mul_eleven_sub_pi_div_eleven (by omega),
        show 11 - (11 - k) = k by omega]
  rw [hbij, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Pairing identity folding $\sum_{k=1}^{10} (1 - \cos(2k\pi / 11)) \alpha(k)$ modulo $11$ into
$\sum_{k=1}^5 (1 - \cos(2k\pi / 11)) (\alpha(k) + \alpha(-k))$. -/
theorem sum_Icc_one_sub_cos_two_mul_pi_div_eleven_neg (α : ZMod 11 → ℝ) :
    ∑ k ∈ Finset.Icc (1 : ℕ) 10,
        (1 - Real.cos (2 * (k : ℝ) * Real.pi / 11)) * α (k : ZMod 11) =
      ∑ k ∈ Finset.Icc (1 : ℕ) 5,
        (1 - Real.cos (2 * (k : ℝ) * Real.pi / 11)) *
          (α (k : ZMod 11) + α (-(k : ZMod 11))) := by
  rw [sum_Icc_one_sub_cos_two_mul_pi_div_eleven]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp only [Finset.mem_Icc] at hk
  rw [eleven_sub_natCast_eq_neg (by omega)]

/-- Decomposition of $\sum_{x \in \mathbb{Z}/11\mathbb{Z}} \alpha(x)$ into $\alpha(0)$ plus the five
symmetric negation pairs $\alpha(k) + \alpha(-k)$ for $1 \le k \le 5$. -/
theorem sum_univ_eleven_eq_zero_add_paired (α : ZMod 11 → ℝ) :
    ∑ x : ZMod 11, α x =
      α 0 + ((α 1 + α (-1)) + (α 2 + α (-2)) + (α 3 + α (-3)) +
        (α 4 + α (-4)) + (α 5 + α (-5))) := by
  have huniv : (Finset.univ : Finset (ZMod 11)) =
      {0, 1, -1, 2, -2, 3, -3, 4, -4, 5, -5} := by decide
  rw [huniv]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  ring

end ZMod

end Papers.arxiv_2408_11232
