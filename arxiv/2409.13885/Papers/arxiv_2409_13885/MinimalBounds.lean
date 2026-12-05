module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Alfaya, L. A. Calvo, A. Martínez de
   Guinea, J. Rodrigo, A. Srinivasan, "Markoff $m$-triples with $k$-Fibonacci components",
   arXiv:2409.13885 (v1), https://arxiv.org/abs/2409.13885v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_13885.Preliminary

/-!
# Analytic Lower Bounds and Monotonicity for Minimal Markoff $m$-Triples

This file formalizes Lemmas `\ref{lemma:KaramataBound}`, `\ref{lemma:Lkinequality}`, and
`\ref{lemma:increasing}` of `arXiv:2409.13885v1`:
* The Karamata-type lower bound $m_k(a, b, c) > L_k \alpha_k^{2c} / D_k^2$ at the minimality
  threshold ($c = a + b + 1$ for $k = 2$, $c = a + b$ for $k \ge 3$).
* The strict lower bound $L_k > \alpha_k^{-2}$ for all $k \ge 2$.
* Monotonicity of $m_k(a, b, c)$ in $(a, b)$ for $c \ge 3$ and its specialization to minimal
  Markoff $m$-triples.

## Main declarations

* `karamata_bound_two`, `karamata_bound_ge_three`: Lemma `\ref{lemma:KaramataBound}`.
* `constL_gt_inv_alpha_sq`: Lemma `\ref{lemma:Lkinequality}`.
* `markoffIndex_anti`, `markoffIndex_eq_iff_of_le`, `markoffIndex_minimal_bounds`:
  Lemma `\ref{lemma:increasing}`.

## Source correspondence

* `main.tex`:
  * `\label{lemma:KaramataBound}` (`karamata_bound_two`, `karamata_bound_ge_three`)
  * `\label{lemma:Lkinequality}` (`constL_gt_inv_alpha_sq`)
  * `\label{lemma:increasing}` (`markoffIndex_anti`, `markoffIndex_eq_iff_of_le`,
    `markoffIndex_minimal_bounds`)

## Formalization Notes

* In `arXiv:2409.13885v1` (`main.tex` line 510), $L_3$ is printed with $\alpha_2^{-4}$ instead of
  $\alpha_3^{-4}$; `karamata_bound_ge_three` and `constL_gt_inv_alpha_sq` use `constL 3` (with
  $\alpha_3^{-4}$, matching line 570 of `main.tex`).
* In `arXiv:2409.13885v1` (`main.tex` line 599), the lower bound
  $m_k(a, b, c) \ge m_k(a, c - a - s, c)$ has the single sporadic exception
  $(k, a, b, c) = (2, 2, 2, 4)$, excluded explicitly in `markoffIndex_minimal_bounds`.
-/

@[expose] public section

namespace Papers.arxiv_2409_13885

/-! ### Numerical bounds on Binet constants -/

/-- Rational enclosures for $D_2 = \sqrt{8}$, $\alpha_2$, and $\alpha_2^{-1}$. -/
theorem binet_two_bounds :
    (2.82 : ℝ) < binetDisc 2 ∧ binetDisc 2 < 2.83 ∧
      (2.41 : ℝ) < binetAlpha 2 ∧ binetAlpha 2 < 2.415 ∧
      (0.41 : ℝ) < (binetAlpha 2)⁻¹ ∧ (binetAlpha 2)⁻¹ < 0.415 := by
  have hd_lo : (2.82 : ℝ) < binetDisc 2 := by
    rw [binetDisc_def]
    refine Real.lt_sqrt_of_sq_lt ?_
    norm_num
  have hd_hi : binetDisc 2 < 2.83 := by
    rw [binetDisc_def]
    refine Real.sqrt_lt' (by norm_num) |>.mpr ?_
    norm_num
  have ha_lo : (2.41 : ℝ) < binetAlpha 2 := by
    rw [binetAlpha_def]; push_cast; linarith
  have ha_hi : binetAlpha 2 < 2.415 := by
    rw [binetAlpha_def]; push_cast; linarith
  have hmul : binetAlpha 2 * (binetAlpha 2)⁻¹ = 1 :=
    mul_inv_cancel₀ (binetAlpha_pos 2).ne'
  have hinv_pos : 0 < (binetAlpha 2)⁻¹ := inv_pos.mpr (binetAlpha_pos 2)
  refine ⟨hd_lo, hd_hi, ha_lo, ha_hi, ?_, ?_⟩
  · nlinarith
  · nlinarith

/-- Rational enclosures for $D_3 = \sqrt{13}$ and $\alpha_3$. -/
theorem binet_three_bounds :
    (3.6 : ℝ) < binetDisc 3 ∧ binetDisc 3 < 3.61 ∧
      (3.3 : ℝ) < binetAlpha 3 ∧ binetAlpha 3 < 3.305 := by
  have hd_lo : (3.6 : ℝ) < binetDisc 3 := by
    rw [binetDisc_def]
    refine Real.lt_sqrt_of_sq_lt ?_
    norm_num
  have hd_hi : binetDisc 3 < 3.61 := by
    rw [binetDisc_def]
    refine Real.sqrt_lt' (by norm_num) |>.mpr ?_
    norm_num
  have ha_lo : (3.3 : ℝ) < binetAlpha 3 := by
    rw [binetAlpha_def]; push_cast; linarith
  have ha_hi : binetAlpha 3 < 3.305 := by
    rw [binetAlpha_def]; push_cast; linarith
  exact ⟨hd_lo, hd_hi, ha_lo, ha_hi⟩

/-- Lower enclosures $D_k > 4.4$ and $\alpha_k > 4.2$ for $k \ge 4$. -/
private lemma binet_ge_four_bounds {k : ℕ} (hk : 4 ≤ k) :
    (4.4 : ℝ) < binetDisc k ∧ (4.2 : ℝ) < binetAlpha k := by
  have hkR : (4 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hd : (4.4 : ℝ) < binetDisc k := by
    rw [binetDisc_def]
    refine Real.lt_sqrt_of_sq_lt ?_
    nlinarith
  have ha : (4.2 : ℝ) < binetAlpha k := by
    rw [binetAlpha_def]; linarith
  exact ⟨hd, ha⟩

/-! ### Binet square lower bound and product upper bounds -/

/-- For every $k, n \in \mathbb{N}$, $F_k(n)^2 > (\alpha_k^{2n} - 2) / D_k^2$. -/
private lemma kFib_sq_gt_binetAlpha_pow_sub_two (k n : ℕ) :
    (binetAlpha k ^ (2 * n) - 2) / binetDisc k ^ 2 < (kFib k n : ℝ) ^ 2 := by
  have hd2 : 0 < binetDisc k ^ 2 := sq_pos_of_pos (binetDisc_pos k)
  rw [div_lt_iff₀ hd2]
  have hmul : (kFib k n : ℝ) ^ 2 * binetDisc k ^ 2 =
      (binetDisc k * (kFib k n : ℝ)) ^ 2 := by ring
  rw [hmul, binetDisc_mul_kFib]
  have hbeta_ne : binetBeta k ≠ 0 := by
    rw [binetBeta_eq_neg_inv]
    exact neg_ne_zero.mpr (inv_ne_zero (binetAlpha_pos k).ne')
  have hbeta_sq : 0 < binetBeta k ^ (2 * n) := by
    rw [pow_mul]
    exact pow_pos (sq_pos_of_ne_zero hbeta_ne) n
  have hprod : binetAlpha k ^ n * binetBeta k ^ n = (-1 : ℝ) ^ n := by
    rw [← mul_pow, binetAlpha_mul_binetBeta]
  have hpow_le : (-1 : ℝ) ^ n ≤ 1 := by
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have : (-1 : ℝ) ^ (m + m) = 1 := Even.neg_one_pow ⟨m, rfl⟩
      linarith
    · have : (-1 : ℝ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
      linarith
  have hexp : (binetAlpha k ^ n - binetBeta k ^ n) ^ 2 =
      binetAlpha k ^ (2 * n) + binetBeta k ^ (2 * n) -
        2 * (binetAlpha k ^ n * binetBeta k ^ n) := by
    have h2n : 2 * n = n + n := by omega
    rw [h2n, pow_add, pow_add]; ring
  rw [hexp, hprod]
  linarith

/-- For every $k \ge 1$ and $n \in \mathbb{N}$,
$0 \le \alpha_k^n - \bar{\alpha}_k^n \le \alpha_k^n + \alpha_k^{-n}$. -/
theorem binet_sub_nonneg_and_le {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    0 ≤ binetAlpha k ^ n - binetBeta k ^ n ∧
      binetAlpha k ^ n - binetBeta k ^ n ≤
        (binetAlpha k) ^ (n : ℤ) + (binetAlpha k) ^ (-n : ℤ) := by
  have hpos : 0 < binetAlpha k := binetAlpha_pos k
  have hA1 : 1 < binetAlpha k := one_lt_binetAlpha hk
  have hbeta : binetBeta k ^ n = (-1 : ℝ) ^ n * (binetAlpha k) ^ (-n : ℤ) := by
    rw [binetBeta_eq_neg_inv, neg_eq_neg_one_mul, mul_pow, ← zpow_neg_one]
    congr 1
    rw [← zpow_natCast, ← zpow_mul]
    congr 1; ring
  have hinv_pos : 0 < (binetAlpha k) ^ (-n : ℤ) := zpow_pos hpos _
  have h1 : (-1 : ℝ) ^ n ≤ 1 := by
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [Even.neg_one_pow ⟨m, rfl⟩]
    · rw [Odd.neg_one_pow ⟨m, rfl⟩]; norm_num
  have h2 : (-1 : ℝ) ≤ (-1 : ℝ) ^ n := by
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [Even.neg_one_pow ⟨m, rfl⟩]; norm_num
    · rw [Odd.neg_one_pow ⟨m, rfl⟩]
  have hpow_le : (binetAlpha k) ^ (-n : ℤ) ≤ (binetAlpha k) ^ (n : ℤ) :=
    zpow_le_zpow_right₀ hA1.le (by omega)
  have hub : (-1 : ℝ) ^ n * (binetAlpha k) ^ (-n : ℤ) ≤ (binetAlpha k) ^ (-n : ℤ) := by
    nlinarith
  have hlb : -((binetAlpha k) ^ (-n : ℤ)) ≤ (-1 : ℝ) ^ n * (binetAlpha k) ^ (-n : ℤ) := by
    nlinarith
  rw [hbeta, zpow_natCast]
  rw [zpow_natCast] at hpow_le
  exact ⟨by linarith, by linarith⟩

/-- Product upper bound for $k = 2$, $c = a + b + 1$:
$D_2^3 F_2(c) F_2(b) F_2(a) <
  \alpha_2^{2c - 1} + \alpha_2^{2c - 1 - 2a} + \alpha_2^{2a + 1} + \alpha_2 + 3$. -/
private lemma pell_binet_triple_lt {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    binetDisc 2 ^ 3 * (kFib 2 (a + b + 1) : ℝ) * (kFib 2 b : ℝ) * (kFib 2 a : ℝ) <
      (binetAlpha 2) ^ (2 * ((a + b + 1 : ℕ) : ℤ) - 1) +
        (binetAlpha 2) ^ (2 * ((a + b + 1 : ℕ) : ℤ) - 1 - 2 * (a : ℤ)) +
        (binetAlpha 2) ^ (2 * (a : ℤ) + 1) + binetAlpha 2 + 3 := by
  set A := binetAlpha 2
  set c := a + b + 1
  have hA1 : 1 < A := one_lt_binetAlpha (by omega)
  have hA0 : A ≠ 0 := (binetAlpha_pos 2).ne'
  have hmul : binetDisc 2 ^ 3 * (kFib 2 c : ℝ) * (kFib 2 b : ℝ) * (kFib 2 a : ℝ) =
      (binetDisc 2 * (kFib 2 c : ℝ)) * (binetDisc 2 * (kFib 2 b : ℝ)) *
        (binetDisc 2 * (kFib 2 a : ℝ)) := by ring
  rw [hmul, binetDisc_mul_kFib, binetDisc_mul_kFib, binetDisc_mul_kFib]
  obtain ⟨hc0, hc_le⟩ := binet_sub_nonneg_and_le (by omega : 1 ≤ 2) c
  obtain ⟨hb0, hb_le⟩ := binet_sub_nonneg_and_le (by omega : 1 ≤ 2) b
  obtain ⟨ha0, ha_le⟩ := binet_sub_nonneg_and_le (by omega : 1 ≤ 2) a
  have hprod_le :
      (A ^ c - binetBeta 2 ^ c) * (A ^ b - binetBeta 2 ^ b) * (A ^ a - binetBeta 2 ^ a) ≤
      (A ^ (c : ℤ) + A ^ (-c : ℤ)) * (A ^ (b : ℤ) + A ^ (-b : ℤ)) *
        (A ^ (a : ℤ) + A ^ (-a : ℤ)) := by
    refine mul_le_mul (mul_le_mul hc_le hb_le hb0 (add_nonneg (zpow_nonneg (binetAlpha_pos 2).le _)
      (zpow_nonneg (binetAlpha_pos 2).le _))) ha_le ha0 ?_
    exact mul_nonneg (add_nonneg (zpow_nonneg (binetAlpha_pos 2).le _)
      (zpow_nonneg (binetAlpha_pos 2).le _))
      (add_nonneg (zpow_nonneg (binetAlpha_pos 2).le _)
        (zpow_nonneg (binetAlpha_pos 2).le _))
  have hexp :
      (A ^ (c : ℤ) + A ^ (-c : ℤ)) * (A ^ (b : ℤ) + A ^ (-b : ℤ)) *
        (A ^ (a : ℤ) + A ^ (-a : ℤ)) =
      A ^ (2 * (c : ℤ) - 1) + A ^ (2 * (c : ℤ) - 1 - 2 * (a : ℤ)) +
        A ^ (2 * (a : ℤ) + 1) + A +
        (A ^ (-1 : ℤ) + A ^ (-2 * (a : ℤ) - 1) + A ^ (2 * (a : ℤ) - 2 * (c : ℤ) + 1) +
          A ^ (1 - 2 * (c : ℤ))) := by
    have he1 : (c : ℤ) + (b : ℤ) + (a : ℤ) = 2 * (c : ℤ) - 1 := by omega
    have he2 : (c : ℤ) + (b : ℤ) + -(a : ℤ) = 2 * (c : ℤ) - 1 - 2 * (a : ℤ) := by omega
    have he3 : (c : ℤ) + -(b : ℤ) + (a : ℤ) = 2 * (a : ℤ) + 1 := by omega
    have he4 : (c : ℤ) + -(b : ℤ) + -(a : ℤ) = 1 := by omega
    have he5 : -(c : ℤ) + (b : ℤ) + (a : ℤ) = -1 := by omega
    have he6 : -(c : ℤ) + (b : ℤ) + -(a : ℤ) = -2 * (a : ℤ) - 1 := by omega
    have he7 : -(c : ℤ) + -(b : ℤ) + (a : ℤ) = 2 * (a : ℤ) - 2 * (c : ℤ) + 1 := by omega
    have he8 : -(c : ℤ) + -(b : ℤ) + -(a : ℤ) = 1 - 2 * (c : ℤ) := by omega
    calc
      (A ^ (c : ℤ) + A ^ (-c : ℤ)) * (A ^ (b : ℤ) + A ^ (-b : ℤ)) *
          (A ^ (a : ℤ) + A ^ (-a : ℤ))
        = A ^ (c : ℤ) * A ^ (b : ℤ) * A ^ (a : ℤ) +
            A ^ (c : ℤ) * A ^ (b : ℤ) * A ^ (-a : ℤ) +
            A ^ (c : ℤ) * A ^ (-b : ℤ) * A ^ (a : ℤ) +
            A ^ (c : ℤ) * A ^ (-b : ℤ) * A ^ (-a : ℤ) +
            (A ^ (-c : ℤ) * A ^ (b : ℤ) * A ^ (a : ℤ) +
              A ^ (-c : ℤ) * A ^ (b : ℤ) * A ^ (-a : ℤ) +
              A ^ (-c : ℤ) * A ^ (-b : ℤ) * A ^ (a : ℤ) +
              A ^ (-c : ℤ) * A ^ (-b : ℤ) * A ^ (-a : ℤ)) := by ring
      _ = A ^ ((c : ℤ) + (b : ℤ) + (a : ℤ)) + A ^ ((c : ℤ) + (b : ℤ) + -(a : ℤ)) +
            A ^ ((c : ℤ) + -(b : ℤ) + (a : ℤ)) + A ^ ((c : ℤ) + -(b : ℤ) + -(a : ℤ)) +
            (A ^ (-(c : ℤ) + (b : ℤ) + (a : ℤ)) + A ^ (-(c : ℤ) + (b : ℤ) + -(a : ℤ)) +
              A ^ (-(c : ℤ) + -(b : ℤ) + (a : ℤ)) + A ^ (-(c : ℤ) + -(b : ℤ) + -(a : ℤ))) := by
            simp only [← zpow_add₀ hA0]
      _ = _ := by rw [he1, he2, he3, he4, he5, he6, he7, he8, zpow_one]
  have ht1 : A ^ (-1 : ℤ) < 0.5 := by
    rw [zpow_neg_one]
    exact binet_two_bounds.2.2.2.2.2.trans (by norm_num)
  have ht2 : A ^ (-2 * (a : ℤ) - 1) ≤ A ^ (-1 : ℤ) :=
    zpow_le_zpow_right₀ hA1.le (by omega)
  have ht3 : A ^ (2 * (a : ℤ) - 2 * (c : ℤ) + 1) ≤ A ^ (-1 : ℤ) :=
    zpow_le_zpow_right₀ hA1.le (by omega)
  have ht4 : A ^ (1 - 2 * (c : ℤ)) ≤ A ^ (-1 : ℤ) :=
    zpow_le_zpow_right₀ hA1.le (by omega)
  linarith

/-- Product upper bound for $k \ge 3$, $c = a + b$:
$D_k^3 F_k(c) F_k(b) F_k(a) < \alpha_k^{2c} + \alpha_k^{2c - 2a} + \alpha_k^{2a} + 4$. -/
private lemma ge_three_binet_triple_lt {k a b : ℕ} (hk : 3 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    binetDisc k ^ 3 * (kFib k (a + b) : ℝ) * (kFib k b : ℝ) * (kFib k a : ℝ) <
      (binetAlpha k) ^ (2 * ((a + b : ℕ) : ℤ)) +
        (binetAlpha k) ^ (2 * ((a + b : ℕ) : ℤ) - 2 * (a : ℤ)) +
        (binetAlpha k) ^ (2 * (a : ℤ)) + 4 := by
  set A := binetAlpha k
  set c := a + b
  have hA1 : 1 < A := one_lt_binetAlpha (by omega)
  have hA0 : A ≠ 0 := (binetAlpha_pos k).ne'
  have hmul : binetDisc k ^ 3 * (kFib k c : ℝ) * (kFib k b : ℝ) * (kFib k a : ℝ) =
      (binetDisc k * (kFib k c : ℝ)) * (binetDisc k * (kFib k b : ℝ)) *
        (binetDisc k * (kFib k a : ℝ)) := by ring
  rw [hmul, binetDisc_mul_kFib, binetDisc_mul_kFib, binetDisc_mul_kFib]
  obtain ⟨hc0, hc_le⟩ := binet_sub_nonneg_and_le (k := k) (by omega) c
  obtain ⟨hb0, hb_le⟩ := binet_sub_nonneg_and_le (k := k) (by omega) b
  obtain ⟨ha0, ha_le⟩ := binet_sub_nonneg_and_le (k := k) (by omega) a
  have hprod_le :
      (A ^ c - binetBeta k ^ c) * (A ^ b - binetBeta k ^ b) * (A ^ a - binetBeta k ^ a) ≤
      (A ^ (c : ℤ) + A ^ (-c : ℤ)) * (A ^ (b : ℤ) + A ^ (-b : ℤ)) *
        (A ^ (a : ℤ) + A ^ (-a : ℤ)) := by
    refine mul_le_mul (mul_le_mul hc_le hb_le hb0 (add_nonneg (zpow_nonneg (binetAlpha_pos k).le _)
      (zpow_nonneg (binetAlpha_pos k).le _))) ha_le ha0 ?_
    exact mul_nonneg (add_nonneg (zpow_nonneg (binetAlpha_pos k).le _)
      (zpow_nonneg (binetAlpha_pos k).le _))
      (add_nonneg (zpow_nonneg (binetAlpha_pos k).le _)
        (zpow_nonneg (binetAlpha_pos k).le _))
  have hexp :
      (A ^ (c : ℤ) + A ^ (-c : ℤ)) * (A ^ (b : ℤ) + A ^ (-b : ℤ)) *
        (A ^ (a : ℤ) + A ^ (-a : ℤ)) =
      A ^ (2 * (c : ℤ)) + A ^ (2 * (c : ℤ) - 2 * (a : ℤ)) + A ^ (2 * (a : ℤ)) + 2 +
        (A ^ (-2 * (a : ℤ)) + A ^ (2 * (a : ℤ) - 2 * (c : ℤ)) + A ^ (-2 * (c : ℤ))) := by
    have he1 : (c : ℤ) + (b : ℤ) + (a : ℤ) = 2 * (c : ℤ) := by omega
    have he2 : (c : ℤ) + (b : ℤ) + -(a : ℤ) = 2 * (c : ℤ) - 2 * (a : ℤ) := by omega
    have he3 : (c : ℤ) + -(b : ℤ) + (a : ℤ) = 2 * (a : ℤ) := by omega
    have he4 : (c : ℤ) + -(b : ℤ) + -(a : ℤ) = 0 := by omega
    have he5 : -(c : ℤ) + (b : ℤ) + (a : ℤ) = 0 := by omega
    have he6 : -(c : ℤ) + (b : ℤ) + -(a : ℤ) = -2 * (a : ℤ) := by omega
    have he7 : -(c : ℤ) + -(b : ℤ) + (a : ℤ) = 2 * (a : ℤ) - 2 * (c : ℤ) := by omega
    have he8 : -(c : ℤ) + -(b : ℤ) + -(a : ℤ) = -2 * (c : ℤ) := by omega
    calc
      (A ^ (c : ℤ) + A ^ (-c : ℤ)) * (A ^ (b : ℤ) + A ^ (-b : ℤ)) *
          (A ^ (a : ℤ) + A ^ (-a : ℤ))
        = A ^ (c : ℤ) * A ^ (b : ℤ) * A ^ (a : ℤ) +
            A ^ (c : ℤ) * A ^ (b : ℤ) * A ^ (-a : ℤ) +
            A ^ (c : ℤ) * A ^ (-b : ℤ) * A ^ (a : ℤ) +
            A ^ (c : ℤ) * A ^ (-b : ℤ) * A ^ (-a : ℤ) +
            (A ^ (-c : ℤ) * A ^ (b : ℤ) * A ^ (a : ℤ) +
              A ^ (-c : ℤ) * A ^ (b : ℤ) * A ^ (-a : ℤ)) +
            (A ^ (-c : ℤ) * A ^ (-b : ℤ) * A ^ (a : ℤ) +
              A ^ (-c : ℤ) * A ^ (-b : ℤ) * A ^ (-a : ℤ)) := by ring
      _ = A ^ ((c : ℤ) + (b : ℤ) + (a : ℤ)) + A ^ ((c : ℤ) + (b : ℤ) + -(a : ℤ)) +
            A ^ ((c : ℤ) + -(b : ℤ) + (a : ℤ)) + A ^ ((c : ℤ) + -(b : ℤ) + -(a : ℤ)) +
            (A ^ (-(c : ℤ) + (b : ℤ) + (a : ℤ)) + A ^ (-(c : ℤ) + (b : ℤ) + -(a : ℤ))) +
            (A ^ (-(c : ℤ) + -(b : ℤ) + (a : ℤ)) + A ^ (-(c : ℤ) + -(b : ℤ) + -(a : ℤ))) := by
            simp only [← zpow_add₀ hA0]
      _ = _ := by rw [he1, he2, he3, he4, he5, he6, he7, he8, zpow_zero]; ring
  have hA_gt3 : (3 : ℝ) < A := by
    have hkR : (3 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    have hd : (3 : ℝ) < binetDisc k := by
      rw [binetDisc_def]; refine Real.lt_sqrt_of_sq_lt ?_; nlinarith
    rw [show A = ((k : ℝ) + binetDisc k) / 2 from rfl]; linarith
  have hinv2_lt : A ^ (-2 : ℤ) < 0.5 := by
    have hinv_pos : 0 < A ^ (-2 : ℤ) := zpow_pos (binetAlpha_pos k) _
    have hmul2 : A ^ (-2 : ℤ) * A ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ hA0]; simp
    nlinarith
  have ht1 : A ^ (-2 * (a : ℤ)) < 0.5 :=
    lt_of_le_of_lt (zpow_le_zpow_right₀ hA1.le (by omega)) hinv2_lt
  have ht2 : A ^ (2 * (a : ℤ) - 2 * (c : ℤ)) < 0.5 :=
    lt_of_le_of_lt (zpow_le_zpow_right₀ hA1.le (by omega)) hinv2_lt
  have ht3 : A ^ (-2 * (c : ℤ)) < 0.5 :=
    lt_of_le_of_lt (zpow_le_zpow_right₀ hA1.le (by omega)) hinv2_lt
  dsimp only [A] at hprod_le hexp ht1 ht2 ht3 ⊢
  linarith

/-! ### Lemma 4.1 -/

/-- **Lemma `\ref{lemma:KaramataBound}` ($k = 2$)**: for $1 \le a \le b$ and $c = a + b + 1$,
$m_2(a, b, c) > L_2 \alpha_2^{2c} / D_2^2$. -/
theorem karamata_bound_two {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    constL 2 * binetAlpha 2 ^ (2 * (a + b + 1)) / binetDisc 2 ^ 2 <
      (markoffIndex 2 a b (a + b + 1) : ℝ) := by
  set A := binetAlpha 2
  set D := binetDisc 2
  set c := a + b + 1
  have hA1 : 1 < A := one_lt_binetAlpha (by omega)
  have hA0 : A ≠ 0 := (binetAlpha_pos 2).ne'
  have hDpos : 0 < D := binetDisc_pos 2
  have hD2 : 0 < D ^ 2 := sq_pos_of_pos hDpos
  have hsq_c := kFib_sq_gt_binetAlpha_pow_sub_two 2 c
  have hsq_b := kFib_sq_gt_binetAlpha_pow_sub_two 2 b
  have hsq_a := kFib_sq_gt_binetAlpha_pow_sub_two 2 a
  have htrip := pell_binet_triple_lt ha (by omega : 1 ≤ b)
  rw [markoffIndex_eq]
  push_cast
  have hstep1 :
      ((A ^ (2 * c) + A ^ (2 * b) + A ^ (2 * a) - 6) -
        3 / D * (A ^ (2 * (c : ℤ) - 1) + A ^ (2 * (c : ℤ) - 1 - 2 * (a : ℤ)) +
          A ^ (2 * (a : ℤ) + 1) + A + 3)) / D ^ 2 <
      (kFib 2 a : ℝ) ^ 2 + (kFib 2 b : ℝ) ^ 2 + (kFib 2 c : ℝ) ^ 2 -
        3 * (kFib 2 a : ℝ) * (kFib 2 b : ℝ) * (kFib 2 c : ℝ) := by
    have h1 : (A ^ (2 * c) + A ^ (2 * b) + A ^ (2 * a) - 6) / D ^ 2 <
        (kFib 2 a : ℝ) ^ 2 + (kFib 2 b : ℝ) ^ 2 + (kFib 2 c : ℝ) ^ 2 := by
      have : (A ^ (2 * c) + A ^ (2 * b) + A ^ (2 * a) - 6) / D ^ 2 =
          (A ^ (2 * a) - 2) / D ^ 2 + (A ^ (2 * b) - 2) / D ^ 2 + (A ^ (2 * c) - 2) / D ^ 2 := by
        ring
      linarith
    have h2 : 3 * (kFib 2 a : ℝ) * (kFib 2 b : ℝ) * (kFib 2 c : ℝ) <
        (3 / D * (A ^ (2 * (c : ℤ) - 1) + A ^ (2 * (c : ℤ) - 1 - 2 * (a : ℤ)) +
          A ^ (2 * (a : ℤ) + 1) + A + 3)) / D ^ 2 := by
      rw [lt_div_iff₀ hD2]
      have h3 : (3 * (kFib 2 a : ℝ) * (kFib 2 b : ℝ) * (kFib 2 c : ℝ)) * D ^ 2 * D =
          3 * (D ^ 3 * (kFib 2 c : ℝ) * (kFib 2 b : ℝ) * (kFib 2 a : ℝ)) := by ring
      have h4 : 3 / D * (A ^ (2 * (c : ℤ) - 1) + A ^ (2 * (c : ℤ) - 1 - 2 * (a : ℤ)) +
          A ^ (2 * (a : ℤ) + 1) + A + 3) * D =
          3 * (A ^ (2 * (c : ℤ) - 1) + A ^ (2 * (c : ℤ) - 1 - 2 * (a : ℤ)) +
            A ^ (2 * (a : ℤ) + 1) + A + 3) := by
        field_simp [hDpos.ne']
      nlinarith
    linarith [show ((A ^ (2 * c) + A ^ (2 * b) + A ^ (2 * a) - 6) -
        3 / D * (A ^ (2 * (c : ℤ) - 1) + A ^ (2 * (c : ℤ) - 1 - 2 * (a : ℤ)) +
          A ^ (2 * (a : ℤ) + 1) + A + 3)) / D ^ 2 =
        (A ^ (2 * c) + A ^ (2 * b) + A ^ (2 * a) - 6) / D ^ 2 -
          (3 / D * (A ^ (2 * (c : ℤ) - 1) + A ^ (2 * (c : ℤ) - 1 - 2 * (a : ℤ)) +
            A ^ (2 * (a : ℤ) + 1) + A + 3)) / D ^ 2 by ring]
  have hfactor :
      (A ^ (2 * c) + A ^ (2 * b) + A ^ (2 * a) - 6) -
        3 / D * (A ^ (2 * (c : ℤ) - 1) + A ^ (2 * (c : ℤ) - 1 - 2 * (a : ℤ)) +
          A ^ (2 * (a : ℤ) + 1) + A + 3) =
      A ^ (2 * c) * ((1 - 3 / D * A⁻¹) +
        (1 - 3 / D * A) * (A ^ (-2 - 2 * (a : ℤ)) + A ^ (2 * (a : ℤ) - 2 * (c : ℤ))) -
        (6 + 3 / D * A + 9 / D) * A ^ (-2 * (c : ℤ))) := by
    have hp1 : A ^ (2 * c) * A⁻¹ = A ^ (2 * (c : ℤ) - 1) := by
      rw [← zpow_natCast, ← zpow_neg_one, ← zpow_add₀ hA0]; congr 1
    have hp2 : A ^ (2 * c) * A ^ (-2 - 2 * (a : ℤ)) = A ^ (2 * b) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hA0]; congr 1; omega
    have hp3 : A ^ (2 * c) * A * A ^ (-2 - 2 * (a : ℤ)) = A ^ (2 * (c : ℤ) - 1 - 2 * (a : ℤ)) := by
      rw [mul_assoc, ← zpow_natCast]
      nth_rw 2 [← zpow_one A]
      rw [← zpow_add₀ hA0, ← zpow_add₀ hA0]
      congr 1; omega
    have hp4 : A ^ (2 * c) * A ^ (2 * (a : ℤ) - 2 * (c : ℤ)) = A ^ (2 * a) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hA0]; congr 1; omega
    have hp5 : A ^ (2 * c) * A * A ^ (2 * (a : ℤ) - 2 * (c : ℤ)) = A ^ (2 * (a : ℤ) + 1) := by
      rw [mul_assoc, ← zpow_natCast]
      nth_rw 2 [← zpow_one A]
      rw [← zpow_add₀ hA0, ← zpow_add₀ hA0]
      congr 1; omega
    have hp6 : A ^ (2 * c) * A ^ (-2 * (c : ℤ)) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ hA0]; simp
    calc
      (A ^ (2 * c) + A ^ (2 * b) + A ^ (2 * a) - 6) -
          3 / D * (A ^ (2 * (c : ℤ) - 1) + A ^ (2 * (c : ℤ) - 1 - 2 * (a : ℤ)) +
            A ^ (2 * (a : ℤ) + 1) + A + 3)
        = A ^ (2 * c) - 3 / D * (A ^ (2 * c) * A⁻¹) +
            (A ^ (2 * c) * A ^ (-2 - 2 * (a : ℤ)) -
              3 / D * (A ^ (2 * c) * A * A ^ (-2 - 2 * (a : ℤ)))) +
            (A ^ (2 * c) * A ^ (2 * (a : ℤ) - 2 * (c : ℤ)) -
              3 / D * (A ^ (2 * c) * A * A ^ (2 * (a : ℤ) - 2 * (c : ℤ)))) -
            (6 + 3 / D * A + 9 / D) * (A ^ (2 * c) * A ^ (-2 * (c : ℤ))) := by
          rw [hp1, hp2, hp3, hp4, hp5, hp6]; ring
      _ = _ := by ring
  have hcoeff_neg : 1 - 3 / D * A < 0 := by
    obtain ⟨_, hd_hi, ha_lo, _⟩ := binet_two_bounds
    change D < 2.83 at hd_hi
    change 2.41 < A at ha_lo
    have hdiv : 1 < (3 * A) / D := by
      rw [one_lt_div hDpos]
      nlinarith
    have hmul : 3 / D * A = (3 * A) / D := div_mul_eq_mul_div 3 D A
    linarith
  have hc_def : (c : ℤ) = (a : ℤ) + (b : ℤ) + 1 := by simp [c]
  have habZ : (a : ℤ) ≤ (b : ℤ) := Int.ofNat_le.mpr hab
  have haZ : (1 : ℤ) ≤ (a : ℤ) := Int.ofNat_le.mpr ha
  have hkaramata :
      A ^ (-2 - 2 * (a : ℤ)) + A ^ (2 * (a : ℤ) - 2 * (c : ℤ)) ≤
        A ^ (-4 : ℤ) + A ^ (2 - 2 * (c : ℤ)) := by
    have hdiff :
        A ^ (-4 : ℤ) + A ^ (2 - 2 * (c : ℤ)) -
          (A ^ (-2 - 2 * (a : ℤ)) + A ^ (2 * (a : ℤ) - 2 * (c : ℤ))) =
        (A ^ (2 * (a : ℤ) - 2) - 1) * (A ^ (-2 - 2 * (a : ℤ)) - A ^ (2 - 2 * (c : ℤ))) := by
      have h1 : A ^ (2 * (a : ℤ) - 2) * A ^ (-2 - 2 * (a : ℤ)) = A ^ (-4 : ℤ) := by
        rw [← zpow_add₀ hA0]; congr 1; ring
      have h2 : A ^ (2 * (a : ℤ) - 2) * A ^ (2 - 2 * (c : ℤ)) =
          A ^ (2 * (a : ℤ) - 2 * (c : ℤ)) := by
        rw [← zpow_add₀ hA0]; congr 1; ring
      calc
        A ^ (-4 : ℤ) + A ^ (2 - 2 * (c : ℤ)) -
            (A ^ (-2 - 2 * (a : ℤ)) + A ^ (2 * (a : ℤ) - 2 * (c : ℤ)))
          = A ^ (2 * (a : ℤ) - 2) * A ^ (-2 - 2 * (a : ℤ)) + A ^ (2 - 2 * (c : ℤ)) -
              (A ^ (-2 - 2 * (a : ℤ)) + A ^ (2 * (a : ℤ) - 2) * A ^ (2 - 2 * (c : ℤ))) := by
            rw [h1, h2]
        _ = _ := by ring
    have hf1 : 0 ≤ A ^ (2 * (a : ℤ) - 2) - 1 :=
      sub_nonneg.mpr (one_le_zpow₀ hA1.le (by linarith))
    have hf2 : 0 ≤ A ^ (-2 - 2 * (a : ℤ)) - A ^ (2 - 2 * (c : ℤ)) :=
      sub_nonneg.mpr (zpow_le_zpow_right₀ hA1.le (by linarith))
    have hprod : 0 ≤ (A ^ (2 * (a : ℤ) - 2) - 1) *
        (A ^ (-2 - 2 * (a : ℤ)) - A ^ (2 - 2 * (c : ℤ))) :=
      mul_nonneg hf1 hf2
    linarith
  have hc_pow1 : A ^ (2 - 2 * (c : ℤ)) ≤ A ^ (-4 : ℤ) :=
    zpow_le_zpow_right₀ hA1.le (by omega)
  have hc_pow2 : A ^ (-2 * (c : ℤ)) ≤ A ^ (-6 : ℤ) :=
    zpow_le_zpow_right₀ hA1.le (by omega)
  have hlast_pos : 0 ≤ 6 + 3 / D * A + 9 / D := by positivity
  have hbrack : constL 2 ≤
      (1 - 3 / D * A⁻¹) +
        (1 - 3 / D * A) * (A ^ (-2 - 2 * (a : ℤ)) + A ^ (2 * (a : ℤ) - 2 * (c : ℤ))) -
        (6 + 3 / D * A + 9 / D) * A ^ (-2 * (c : ℤ)) := by
    rw [constL_two]
    nlinarith
  have hAc_pos : 0 < A ^ (2 * c) := pow_pos (binetAlpha_pos 2) _
  have hstep2 : constL 2 * A ^ (2 * c) / D ^ 2 ≤
      ((A ^ (2 * c) + A ^ (2 * b) + A ^ (2 * a) - 6) -
        3 / D * (A ^ (2 * (c : ℤ) - 1) + A ^ (2 * (c : ℤ) - 1 - 2 * (a : ℤ)) +
          A ^ (2 * (a : ℤ) + 1) + A + 3)) / D ^ 2 := by
    rw [hfactor]
    exact div_le_div_of_nonneg_right (by nlinarith) hD2.le
  exact lt_of_le_of_lt hstep2 hstep1

/-- Isolated parabola lower bound for $k \ge 3$ and $c \ge 2$ in Lemma `\ref{lemma:KaramataBound}`:
$L_k \le (1 - 3 / D_k) (1 + 2 \alpha_k^{-c}) - (6 + 12 / D_k) \alpha_k^{-2c}$. -/
private lemma ge_three_parabola_lower_bound {k c : ℕ} (hk : 3 ≤ k) (hc : 2 ≤ c) :
    constL k ≤
      (1 - 3 / binetDisc k) * (1 + 2 * (binetAlpha k) ^ (- (c : ℤ))) -
        (6 + 12 / binetDisc k) * (binetAlpha k) ^ (-2 * (c : ℤ)) := by
  set A := binetAlpha k
  set D := binetDisc k
  have hA1 : 1 < A := one_lt_binetAlpha (by omega)
  have hA0 : A ≠ 0 := (binetAlpha_pos k).ne'
  have hDpos : 0 < D := binetDisc_pos k
  set x := A ^ (- (c : ℤ))
  have hx_pos : 0 < x := zpow_pos (binetAlpha_pos k) _
  have hx_le : x ≤ A ^ (-2 : ℤ) := zpow_le_zpow_right₀ hA1.le (by omega)
  have hx_sq : A ^ (-2 * (c : ℤ)) = x ^ 2 := by
    rw [← zpow_natCast, ← zpow_mul]; congr 1; omega
  rw [hx_sq]
  rcases eq_or_lt_of_le hk with rfl | hk4
  · rw [constL_three]
    have hA4 : (A ^ (-2 : ℤ)) ^ 2 = A ^ (-4 : ℤ) := by
      rw [← zpow_natCast, ← zpow_mul]; congr 1
    obtain ⟨hd_lo, hd_hi, ha_lo, ha_hi⟩ := binet_three_bounds
    have hA_inv2 : A ^ (-2 : ℤ) * A ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ hA0]; simp
    have hA_inv_bounds : (0.091 : ℝ) < A ^ (-2 : ℤ) ∧ A ^ (-2 : ℤ) < 0.092 := by
      have hA2 : (10.89 : ℝ) < A ^ 2 ∧ A ^ 2 < 10.93 := ⟨by nlinarith, by nlinarith⟩
      have hinv_pos : 0 < A ^ (-2 : ℤ) := zpow_pos (binetAlpha_pos 3) _
      exact ⟨by nlinarith, by nlinarith⟩
    have hd_inv : (3 / 3.61 : ℝ) < 3 / D ∧ 3 / D < 3 / 3.6 := by
      refine ⟨?_, ?_⟩
      · rw [div_lt_div_iff₀ (by norm_num) hDpos]; nlinarith
      · rw [div_lt_div_iff₀ hDpos (by norm_num)]; nlinarith
    have h12d : (6 + 12 / D) < 9.34 := by
      have : 12 / D < 12 / 3.6 := by rw [div_lt_div_iff₀ hDpos (by norm_num)]; nlinarith
      linarith
    have hquad : 0 ≤ (A ^ (-2 : ℤ) - x) *
        ((6 + 12 / D) * (A ^ (-2 : ℤ) + x) - 2 * (1 - 3 / D)) := by
      refine mul_nonneg (sub_nonneg.mpr hx_le) ?_
      have h6 : 6 < 6 + 12 / D := by
        have : 0 < 12 / D := by positivity
        linarith
      nlinarith [hA_inv_bounds.1, hA_inv_bounds.2]
    have hdiff_id : ((1 - 3 / D) * (1 + 2 * x) - (6 + 12 / D) * x ^ 2) -
        ((1 - 3 / D) * (1 + 2 * A ^ (-2 : ℤ)) - (6 + 12 / D) * (A ^ (-2 : ℤ)) ^ 2) =
        (A ^ (-2 : ℤ) - x) * ((6 + 12 / D) * (A ^ (-2 : ℤ) + x) - 2 * (1 - 3 / D)) := by ring
    rw [← hA4]
    linarith
  · rw [constL_of_four_le hk4]
    obtain ⟨hd_lo, ha_lo⟩ := binet_ge_four_bounds hk4
    have hA_inv2 : A ^ (-2 : ℤ) * A ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ hA0]; simp
    have hA_inv_lt : A ^ (-2 : ℤ) < 0.06 := by
      have hA2 : (17.64 : ℝ) < A ^ 2 := by nlinarith
      have hinv_pos : 0 < A ^ (-2 : ℤ) := zpow_pos (binetAlpha_pos k) _
      nlinarith
    have hd_inv : 3 / D < 0.69 := by
      rw [div_lt_iff₀ hDpos]; nlinarith
    have h12d : 6 + 12 / D < 8.76 := by
      have : 12 / D < 2.76 := by rw [div_lt_iff₀ hDpos]; nlinarith
      linarith
    have hquad : 0 ≤ x * (2 * (1 - 3 / D) - (6 + 12 / D) * x) := by
      refine mul_nonneg hx_pos.le ?_
      nlinarith
    linarith [show (1 - 3 / D) * (1 + 2 * x) - (6 + 12 / D) * x ^ 2 =
        (1 - 3 / D) + x * (2 * (1 - 3 / D) - (6 + 12 / D) * x) by ring]

/-- **Lemma `\ref{lemma:KaramataBound}` ($k \ge 3$)**: for $k \ge 3$, $1 \le a \le b$, and
$c = a + b$, $m_k(a, b, c) > L_k \alpha_k^{2c} / D_k^2$. -/
theorem karamata_bound_ge_three {k a b : ℕ} (hk : 3 ≤ k) (ha : 1 ≤ a) (hab : a ≤ b) :
    constL k * binetAlpha k ^ (2 * (a + b)) / binetDisc k ^ 2 <
      (markoffIndex k a b (a + b) : ℝ) := by
  set A := binetAlpha k
  set D := binetDisc k
  set c := a + b
  have hA1 : 1 < A := one_lt_binetAlpha (by omega)
  have hA0 : A ≠ 0 := (binetAlpha_pos k).ne'
  have hDpos : 0 < D := binetDisc_pos k
  have hD2 : 0 < D ^ 2 := sq_pos_of_pos hDpos
  have hsq_c := kFib_sq_gt_binetAlpha_pow_sub_two k c
  have hsq_b := kFib_sq_gt_binetAlpha_pow_sub_two k b
  have hsq_a := kFib_sq_gt_binetAlpha_pow_sub_two k a
  have htrip := ge_three_binet_triple_lt hk ha (by omega : 1 ≤ b)
  rw [markoffIndex_eq]
  push_cast
  have hstep1 :
      ((A ^ (2 * c) + A ^ (2 * b) + A ^ (2 * a) - 6) -
        3 / D * (A ^ (2 * (c : ℤ)) + A ^ (2 * (c : ℤ) - 2 * (a : ℤ)) +
          A ^ (2 * (a : ℤ)) + 4)) / D ^ 2 <
      (kFib k a : ℝ) ^ 2 + (kFib k b : ℝ) ^ 2 + (kFib k c : ℝ) ^ 2 -
        3 * (kFib k a : ℝ) * (kFib k b : ℝ) * (kFib k c : ℝ) := by
    have h1 : (A ^ (2 * c) + A ^ (2 * b) + A ^ (2 * a) - 6) / D ^ 2 <
        (kFib k a : ℝ) ^ 2 + (kFib k b : ℝ) ^ 2 + (kFib k c : ℝ) ^ 2 := by
      have : (A ^ (2 * c) + A ^ (2 * b) + A ^ (2 * a) - 6) / D ^ 2 =
          (A ^ (2 * a) - 2) / D ^ 2 + (A ^ (2 * b) - 2) / D ^ 2 + (A ^ (2 * c) - 2) / D ^ 2 := by
        ring
      linarith
    have h2 : 3 * (kFib k a : ℝ) * (kFib k b : ℝ) * (kFib k c : ℝ) <
        (3 / D * (A ^ (2 * (c : ℤ)) + A ^ (2 * (c : ℤ) - 2 * (a : ℤ)) +
          A ^ (2 * (a : ℤ)) + 4)) / D ^ 2 := by
      rw [lt_div_iff₀ hD2]
      have h3 : (3 * (kFib k a : ℝ) * (kFib k b : ℝ) * (kFib k c : ℝ)) * D ^ 2 * D =
          3 * (D ^ 3 * (kFib k c : ℝ) * (kFib k b : ℝ) * (kFib k a : ℝ)) := by ring
      have h4 : 3 / D * (A ^ (2 * (c : ℤ)) + A ^ (2 * (c : ℤ) - 2 * (a : ℤ)) +
          A ^ (2 * (a : ℤ)) + 4) * D =
          3 * (A ^ (2 * (c : ℤ)) + A ^ (2 * (c : ℤ) - 2 * (a : ℤ)) +
            A ^ (2 * (a : ℤ)) + 4) := by
        field_simp [hDpos.ne']
      nlinarith
    linarith [show ((A ^ (2 * c) + A ^ (2 * b) + A ^ (2 * a) - 6) -
        3 / D * (A ^ (2 * (c : ℤ)) + A ^ (2 * (c : ℤ) - 2 * (a : ℤ)) +
          A ^ (2 * (a : ℤ)) + 4)) / D ^ 2 =
        (A ^ (2 * c) + A ^ (2 * b) + A ^ (2 * a) - 6) / D ^ 2 -
          (3 / D * (A ^ (2 * (c : ℤ)) + A ^ (2 * (c : ℤ) - 2 * (a : ℤ)) +
            A ^ (2 * (a : ℤ)) + 4)) / D ^ 2 by ring]
  have hfactor :
      (A ^ (2 * c) + A ^ (2 * b) + A ^ (2 * a) - 6) -
        3 / D * (A ^ (2 * (c : ℤ)) + A ^ (2 * (c : ℤ) - 2 * (a : ℤ)) +
          A ^ (2 * (a : ℤ)) + 4) =
      A ^ (2 * c) * ((1 - 3 / D) * (1 + A ^ (-2 * (a : ℤ)) + A ^ (2 * (a : ℤ) - 2 * (c : ℤ))) -
        (6 + 12 / D) * A ^ (-2 * (c : ℤ))) := by
    have hp1 : A ^ (2 * c) = A ^ (2 * (c : ℤ)) := by rw [← zpow_natCast]; push_cast; rfl
    have hp2 : A ^ (2 * c) * A ^ (-2 * (a : ℤ)) = A ^ (2 * b) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hA0]; congr 1; omega
    have hp3 : A ^ (2 * c) * A ^ (-2 * (a : ℤ)) = A ^ (2 * (c : ℤ) - 2 * (a : ℤ)) := by
      rw [← zpow_natCast, ← zpow_add₀ hA0]; congr 1
    have hp4 : A ^ (2 * c) * A ^ (2 * (a : ℤ) - 2 * (c : ℤ)) = A ^ (2 * a) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hA0]; congr 1; omega
    have hp5 : A ^ (2 * c) * A ^ (2 * (a : ℤ) - 2 * (c : ℤ)) = A ^ (2 * (a : ℤ)) := by
      rw [← zpow_natCast, ← zpow_add₀ hA0]; congr 1; omega
    have hp6 : A ^ (2 * c) * A ^ (-2 * (c : ℤ)) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ hA0]; simp
    calc
      (A ^ (2 * c) + A ^ (2 * b) + A ^ (2 * a) - 6) -
          3 / D * (A ^ (2 * (c : ℤ)) + A ^ (2 * (c : ℤ) - 2 * (a : ℤ)) +
            A ^ (2 * (a : ℤ)) + 4)
        = (A ^ (2 * c) - 3 / D * A ^ (2 * (c : ℤ))) +
            (A ^ (2 * b) - 3 / D * A ^ (2 * (c : ℤ) - 2 * (a : ℤ))) +
            (A ^ (2 * a) - 3 / D * A ^ (2 * (a : ℤ))) - (6 + 12 / D) := by ring
      _ = (1 - 3 / D) * (A ^ (2 * c) + A ^ (2 * c) * A ^ (-2 * (a : ℤ)) +
            A ^ (2 * c) * A ^ (2 * (a : ℤ) - 2 * (c : ℤ))) -
            (6 + 12 / D) * (A ^ (2 * c) * A ^ (-2 * (c : ℤ))) := by
          rw [← hp1, ← hp2, hp3, ← hp4, hp5, hp6]; ring
      _ = _ := by ring
  have hD_gt3 : 3 < D := by
    have hkR : (3 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    rw [show D = Real.sqrt ((k : ℝ) ^ 2 + 4) from rfl]
    refine Real.lt_sqrt_of_sq_lt ?_
    nlinarith
  have h1m3D : 0 < 1 - 3 / D := by
    rw [sub_pos, div_lt_one hDpos]
    exact hD_gt3
  have hamgm : 2 * A ^ (- (c : ℤ)) ≤ A ^ (-2 * (a : ℤ)) + A ^ (2 * (a : ℤ) - 2 * (c : ℤ)) := by
    have hsq := sq_nonneg (A ^ (- (a : ℤ)) - A ^ ((a : ℤ) - (c : ℤ)))
    have h1 : (A ^ (- (a : ℤ))) ^ 2 = A ^ (-2 * (a : ℤ)) := by
      rw [← zpow_natCast, ← zpow_mul]; congr 1; omega
    have h2 : (A ^ ((a : ℤ) - (c : ℤ))) ^ 2 = A ^ (2 * (a : ℤ) - 2 * (c : ℤ)) := by
      rw [← zpow_natCast, ← zpow_mul]; congr 1; omega
    have h3 : A ^ (- (a : ℤ)) * A ^ ((a : ℤ) - (c : ℤ)) = A ^ (- (c : ℤ)) := by
      rw [← zpow_add₀ hA0]; congr 1; omega
    nlinarith
  have hparab := ge_three_parabola_lower_bound hk (show 2 ≤ c by omega)
  have hbrack : constL k ≤
      (1 - 3 / D) * (1 + A ^ (-2 * (a : ℤ)) + A ^ (2 * (a : ℤ) - 2 * (c : ℤ))) -
        (6 + 12 / D) * A ^ (-2 * (c : ℤ)) := by
    have hmul : (1 - 3 / D) * (1 + 2 * A ^ (- (c : ℤ))) ≤
        (1 - 3 / D) * (1 + A ^ (-2 * (a : ℤ)) + A ^ (2 * (a : ℤ) - 2 * (c : ℤ))) :=
      mul_le_mul_of_nonneg_left (by linarith) h1m3D.le
    linarith
  have hAc_pos : 0 < A ^ (2 * c) := pow_pos (binetAlpha_pos k) _
  have hstep2 : constL k * A ^ (2 * c) / D ^ 2 ≤
      ((A ^ (2 * c) + A ^ (2 * b) + A ^ (2 * a) - 6) -
        3 / D * (A ^ (2 * (c : ℤ)) + A ^ (2 * (c : ℤ) - 2 * (a : ℤ)) +
          A ^ (2 * (a : ℤ)) + 4)) / D ^ 2 := by
    rw [hfactor, mul_comm (constL k) (A ^ (2 * c))]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbrack hAc_pos.le) hD2.le
  exact lt_of_le_of_lt hstep2 hstep1

/-! ### Lemma 4.2 -/

/-- **Lemma `\ref{lemma:Lkinequality}`**: $L_k > \alpha_k^{-2}$ for every $k \ge 2$. -/
theorem constL_gt_inv_alpha_sq {k : ℕ} (hk : 2 ≤ k) :
    (binetAlpha k) ^ (-2 : ℤ) < constL k := by
  set A := binetAlpha k
  set D := binetDisc k
  have hA0 : A ≠ 0 := (binetAlpha_pos k).ne'
  have hDpos : 0 < D := binetDisc_pos k
  rcases eq_or_lt_of_le hk with rfl | hk3
  · rw [constL_two]
    obtain ⟨hd_lo, hd_hi, ha_lo, ha_hi, hinv_lo, hinv_hi⟩ := binet_two_bounds
    have hA_inv2 : A ^ (-2 : ℤ) = A⁻¹ ^ 2 := by rw [← zpow_natCast, ← zpow_neg_one, ← zpow_mul]; rfl
    have hA_inv4 : A ^ (-4 : ℤ) = A⁻¹ ^ 4 := by rw [← zpow_natCast, ← zpow_neg_one, ← zpow_mul]; rfl
    have hA_inv6 : A ^ (-6 : ℤ) = A⁻¹ ^ 6 := by rw [← zpow_natCast, ← zpow_neg_one, ← zpow_mul]; rfl
    have hi2 : (0.168 : ℝ) < A⁻¹ ^ 2 ∧ A⁻¹ ^ 2 < 0.1725 := ⟨by nlinarith, by nlinarith⟩
    have hi4 : A⁻¹ ^ 4 < 0.03 := by nlinarith [hi2.1, hi2.2]
    have hi6 : A⁻¹ ^ 6 < 0.0055 := by nlinarith [hi2.1, hi2.2, hi4]
    have hd_inv : (3 / 2.83 : ℝ) < 3 / D ∧ 3 / D < 3 / 2.82 := by
      refine ⟨?_, ?_⟩
      · rw [div_lt_div_iff₀ (by norm_num) hDpos]; nlinarith
      · rw [div_lt_div_iff₀ hDpos (by norm_num)]; nlinarith
    have h9d : 9 / D < 9 / 2.82 := by
      rw [div_lt_div_iff₀ hDpos (by norm_num)]; nlinarith
    have ht1 : (0.558 : ℝ) < 1 - 3 / D * A⁻¹ := by nlinarith
    have ht2_coeff : (-1.57 : ℝ) < 1 - 3 / D * A := by nlinarith
    have ht2 : (-0.095 : ℝ) < 2 * (1 - 3 / D * A) * A ^ (-4 : ℤ) := by
      rw [hA_inv4]
      have h4_pos : 0 < A⁻¹ ^ 4 := pow_pos (inv_pos.mpr (binetAlpha_pos 2)) 4
      nlinarith
    have ht3_coeff : 6 + 3 / D * A + 9 / D < 11.77 := by nlinarith
    have ht3 : (-0.065 : ℝ) < -((6 + 3 / D * A + 9 / D) * A ^ (-6 : ℤ)) := by
      rw [hA_inv6]
      have h6_pos : 0 < A⁻¹ ^ 6 := pow_pos (inv_pos.mpr (binetAlpha_pos 2)) 6
      nlinarith
    rw [hA_inv2]
    linarith
  · rcases eq_or_lt_of_le (show 3 ≤ k by omega) with rfl | hk4
    · rw [constL_three]
      obtain ⟨hd_lo, hd_hi, ha_lo, ha_hi⟩ := binet_three_bounds
      have hA_inv2 : A ^ (-2 : ℤ) * A ^ 2 = 1 := by
        rw [← zpow_natCast, ← zpow_add₀ hA0]; simp
      have hA4 : A ^ (-4 : ℤ) = (A ^ (-2 : ℤ)) ^ 2 := by
        rw [← zpow_natCast, ← zpow_mul]; congr 1
      have hA_inv_bounds : (0.0914 : ℝ) < A ^ (-2 : ℤ) ∧ A ^ (-2 : ℤ) < 0.0919 := by
        have hA2 : (10.89 : ℝ) < A ^ 2 ∧ A ^ 2 < 10.9231 := ⟨by nlinarith, by nlinarith⟩
        have hinv_pos : 0 < A ^ (-2 : ℤ) := zpow_pos (binetAlpha_pos 3) _
        exact ⟨by nlinarith, by nlinarith⟩
      have hA4_lt : A ^ (-4 : ℤ) < 0.0085 := by
        rw [hA4]; nlinarith [hA_inv_bounds.1, hA_inv_bounds.2]
      have hd_inv : 3 / D < 3 / 3.6 := by
        rw [div_lt_div_iff₀ hDpos (by norm_num)]; nlinarith
      have h12d : 6 + 12 / D < 6 + 12 / 3.6 := by
        have : 12 / D < 12 / 3.6 := by rw [div_lt_div_iff₀ hDpos (by norm_num)]; nlinarith
        linarith
      have h4_pos : 0 < A ^ (-4 : ℤ) := zpow_pos (binetAlpha_pos 3) _
      nlinarith [hA_inv_bounds.1, hA_inv_bounds.2]
    · rw [constL_of_four_le hk4]
      obtain ⟨hd_lo, ha_lo⟩ := binet_ge_four_bounds hk4
      have hA_inv2 : A ^ (-2 : ℤ) * A ^ 2 = 1 := by
        rw [← zpow_natCast, ← zpow_add₀ hA0]; simp
      have hA_inv_lt : A ^ (-2 : ℤ) < 0.06 := by
        have hA2 : (17.64 : ℝ) < A ^ 2 := by nlinarith
        have hinv_pos : 0 < A ^ (-2 : ℤ) := zpow_pos (binetAlpha_pos k) _
        nlinarith
      have hd_inv : 3 / D < 0.69 := by
        rw [div_lt_iff₀ hDpos]; nlinarith
      linarith

/-! ### Lemma 4.3 -/

/-- Single-coordinate strict monotonicity of `markoffIndex`: for $k \ge 2$, $c \ge 3$,
$1 \le x \le c$, and $1 \le y < y' \le c$, we have $m_k(x, y', c) < m_k(x, y, c)$. -/
private lemma markoffIndex_strictAnti_second {k x y y' c : ℕ} (hk : 2 ≤ k) (hc : 3 ≤ c)
    (hx1 : 1 ≤ x) (hyy' : y < y') (hy'c : y' ≤ c) :
    markoffIndex k x y' c < markoffIndex k x y c := by
  rw [markoffIndex_eq, markoffIndex_eq]
  have hX : (1 : ℤ) ≤ (kFib k x : ℤ) := by exact_mod_cast one_le_kFib (by omega) hx1
  have hY_lt : (kFib k y : ℤ) < (kFib k y' : ℤ) := by
    exact_mod_cast kFib_strictMono hk hyy'
  have hY_le : (kFib k y : ℤ) ≤ (kFib k c : ℤ) := by
    exact_mod_cast kFib_mono (by omega) (le_trans hyy'.le hy'c)
  have hY'_le : (kFib k y' : ℤ) ≤ (kFib k c : ℤ) := by
    exact_mod_cast kFib_mono (by omega) hy'c
  have hZ : (5 : ℤ) ≤ (kFib k c : ℤ) := by
    have h3 : kFib k 3 ≤ kFib k c := kFib_mono (by omega) hc
    rw [kFib_three] at h3
    have h5 : 5 ≤ k ^ 2 + 1 := by nlinarith
    exact_mod_cast le_trans h5 h3
  have hdiff :
      ((kFib k x : ℤ) ^ 2 + (kFib k y : ℤ) ^ 2 + (kFib k c : ℤ) ^ 2 -
        3 * (kFib k x : ℤ) * (kFib k y : ℤ) * (kFib k c : ℤ)) -
      ((kFib k x : ℤ) ^ 2 + (kFib k y' : ℤ) ^ 2 + (kFib k c : ℤ) ^ 2 -
        3 * (kFib k x : ℤ) * (kFib k y' : ℤ) * (kFib k c : ℤ)) =
      ((kFib k y' : ℤ) - (kFib k y : ℤ)) *
        (3 * (kFib k x : ℤ) * (kFib k c : ℤ) - ((kFib k y : ℤ) + (kFib k y' : ℤ))) := by ring
  have hpos1 : 0 < (kFib k y' : ℤ) - (kFib k y : ℤ) := by linarith
  have hpos2 : 0 < 3 * (kFib k x : ℤ) * (kFib k c : ℤ) - ((kFib k y : ℤ) + (kFib k y' : ℤ)) := by
    nlinarith
  have hprod := mul_pos hpos1 hpos2
  linarith

/-- **Lemma `\ref{lemma:increasing}` (monotonicity)**: for $k \ge 2$, $c \ge 3$,
$1 \le a \le a' \le c$, and $1 \le b \le b' \le c$, we have $m_k(a', b', c) \le m_k(a, b, c)$. -/
theorem markoffIndex_anti {k a b a' b' c : ℕ} (hk : 2 ≤ k) (hc : 3 ≤ c)
    (ha1 : 1 ≤ a) (haa' : a ≤ a') (ha'c : a' ≤ c)
    (hb1 : 1 ≤ b) (hbb' : b ≤ b') (hb'c : b' ≤ c) :
    markoffIndex k a' b' c ≤ markoffIndex k a b c := by
  have h1 : markoffIndex k a b' c ≤ markoffIndex k a b c := by
    rcases eq_or_lt_of_le hbb' with rfl | hlt
    · exact le_rfl
    · exact (markoffIndex_strictAnti_second hk hc ha1 hlt hb'c).le
  have h2 : markoffIndex k a' b' c ≤ markoffIndex k a b' c := by
    rw [markoffIndex_swap k a' b' c, markoffIndex_swap k a b' c]
    rcases eq_or_lt_of_le haa' with rfl | hlt
    · exact le_rfl
    · exact (markoffIndex_strictAnti_second hk hc (le_trans hb1 hbb') hlt ha'c).le
  exact le_trans h2 h1

/-- **Lemma `\ref{lemma:increasing}` (equality case)**: under $k \ge 2$, $c \ge 3$,
$1 \le a \le a' \le c$, and $1 \le b \le b' \le c$, equality $m_k(a, b, c) = m_k(a', b', c)$
holds iff $a = a'$ and $b = b'$. -/
theorem markoffIndex_eq_iff_of_le {k a b a' b' c : ℕ} (hk : 2 ≤ k) (hc : 3 ≤ c)
    (ha1 : 1 ≤ a) (haa' : a ≤ a') (ha'c : a' ≤ c)
    (hb1 : 1 ≤ b) (hbb' : b ≤ b') (hb'c : b' ≤ c) :
    markoffIndex k a b c = markoffIndex k a' b' c ↔ a = a' ∧ b = b' := by
  constructor
  · intro heq
    have h1 : markoffIndex k a b' c ≤ markoffIndex k a b c := by
      rcases eq_or_lt_of_le hbb' with rfl | hlt
      · exact le_rfl
      · exact (markoffIndex_strictAnti_second hk hc ha1 hlt hb'c).le
    have h2 : markoffIndex k a' b' c ≤ markoffIndex k a b' c := by
      rw [markoffIndex_swap k a' b' c, markoffIndex_swap k a b' c]
      rcases eq_or_lt_of_le haa' with rfl | hlt
      · exact le_rfl
      · exact (markoffIndex_strictAnti_second hk hc (le_trans hb1 hbb') hlt ha'c).le
    refine ⟨?_, ?_⟩
    · by_contra hne
      have hlt : a < a' := lt_of_le_of_ne haa' hne
      have hstrict : markoffIndex k a' b' c < markoffIndex k a b' c := by
        rw [markoffIndex_swap k a' b' c, markoffIndex_swap k a b' c]
        exact markoffIndex_strictAnti_second hk hc (le_trans hb1 hbb') hlt ha'c
      omega
    · by_contra hne
      have hlt : b < b' := lt_of_le_of_ne hbb' hne
      have hstrict : markoffIndex k a b' c < markoffIndex k a b c :=
        markoffIndex_strictAnti_second hk hc ha1 hlt hb'c
      omega
  · rintro ⟨rfl, rfl⟩
    rfl

/-- **Lemma `\ref{lemma:increasing}` (minimal triple bounds)**: if $k \ge 2$, $c \ge 3$,
$1 \le a \le b \le c$, and $(F_k(a), F_k(b), F_k(c))$ is minimal ($3 F_k(a) F_k(b) \le F_k(c)$),
then $m_k(a, b, c) \le m_k(1, 1, c)$, and (provided $(k, a, b, c) \ne (2, 2, 2, 4)$)
$m_k(a, c - a - s, c) \le m_k(a, b, c)$ where $s = 1$ if $k = 2$ and $s = 0$ if $k \ge 3$. -/
theorem markoffIndex_minimal_bounds {k a b c : ℕ} (hk : 2 ≤ k) (hc : 3 ≤ c)
    (ha1 : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hmin : 3 * kFib k a * kFib k b ≤ kFib k c) :
    markoffIndex k a b c ≤ markoffIndex k 1 1 c ∧
      (¬ (k = 2 ∧ a = 2 ∧ b = 2 ∧ c = 4) →
        markoffIndex k a (c - a - if k = 2 then 1 else 0) c ≤ markoffIndex k a b c) := by
  refine ⟨markoffIndex_anti hk hc (by omega) ha1 (le_trans hab hbc)
    (by omega) (le_trans ha1 hab) hbc, fun hne ↦ ?_⟩
  rcases eq_or_lt_of_le hk with rfl | hk3
  · simp only [↓reduceIte]
    have hiff := (pell_ge_three_mul_iff (a := a) (b := b) (c := c)
      ha1 (by omega) (by omega)).mp hmin
    have hc_ge : a + b + 1 ≤ c := by
      rcases hiff with h | ⟨rfl, rfl, rfl⟩
      · exact h
      · exact absurd ⟨rfl, rfl, rfl, rfl⟩ hne
    exact markoffIndex_anti (by omega) hc ha1 (le_refl a) (le_trans hab hbc)
      (by omega) (by omega) (by omega)
  · have hne2 : k ≠ 2 := by omega
    simp only [hne2, ↓reduceIte, Nat.sub_zero]
    have hc_ge : a + b ≤ c :=
      (kFib_ge_three_mul_iff (k := k) (a := a) (b := b) (c := c)
        hk3 ha1 (by omega)).mp hmin
    exact markoffIndex_anti hk hc ha1 (le_refl a) (le_trans hab hbc)
      (by omega) (by omega) (by omega)

end Papers.arxiv_2409_13885
