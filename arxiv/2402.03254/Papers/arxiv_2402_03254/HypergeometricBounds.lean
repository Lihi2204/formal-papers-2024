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

public import Papers.arxiv_2402_03254.HypergeometricMoments

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Sharp Polynomial Bounds on Hypergeometric Exponential Moments

This module establishes the sharp polynomial upper bounds across all regimes of $n$ for the
hypergeometric exponential moments `hypergeomExpHDNats` and `hypergeomExpHDNatsPos` defined in
`HypergeometricMoments.lean`, together with the explicit $n = 10, V = 10$ boundary-term
counterexample, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_03254.gt_ten_hypergeomExpHDNats_ten`: witness
  $10 < \mathrm{hypergeomExpHDNats}\,10\,10$ showing the $j = 0, V$ boundary terms exceed $n$ at
  $n = 10, V = 10$.
- `Papers.arxiv_2402_03254.hypergeomExpHDNats_le_two_mul_add_two`: universal bound
  $\mathrm{hypergeomExpHDNats}\,n\,V \le 2 n + 2$ for all $n \ge 1$ and $V \le 2 n$.
- `Papers.arxiv_2402_03254.hypergeomExpHDNats_le_two_mul`: sharp bound
  $\mathrm{hypergeomExpHDNats}\,n\,V \le 2 n$ for all $n \ge 6$ and $V \le 2 n$.
- `Papers.arxiv_2402_03254.hypergeomExpHDNats_le_two_mul_sub_one`: sharp bound
  $\mathrm{hypergeomExpHDNats}\,n\,V \le 2 n - 1$ for all $n \ge 7$ and $V \le 2 n$.
- `Papers.arxiv_2402_03254.hypergeomExpHDNatsPos_le_nat`: one-sided bound
  $\mathrm{hypergeomExpHDNatsPos}\,n\,V \le n$ for all $n \ge 7$ and $V \le 2 n$.
- `Papers.arxiv_2402_03254.hypergeomExpHDNats_le_nat`: full two-sided bound
  $\mathrm{hypergeomExpHDNats}\,n\,V \le n$ for all $n \ge 33$ and $V \le 2 n$.

## Source correspondence

In `main.tex` (`arXiv:2402.03254v1`):
- `\label{eq:prHDExp}` (`main.tex` lines 1018–1061): `gt_ten_hypergeomExpHDNats_ten`,
  `hypergeomExpHDNats_le_two_mul_add_two`, `hypergeomExpHDNats_le_two_mul`,
  `hypergeomExpHDNats_le_two_mul_sub_one`, `hypergeomExpHDNatsPos_le_nat`,
  `hypergeomExpHDNats_le_nat`.
-/

public section

noncomputable section

open scoped BigOperators
open Set Finset

namespace Papers.arxiv_2402_03254

/-! ### Section 1: Boundary-term witness at $n = 10, V = 10$ and harmonic growth bounds -/

/-- **Counterexample to the $n$-bound at $n = 10, V = 10$**: the boundary summands $j = 0$ and
$j = 10$ alone equal $2 \cdot 4^{10} / \binom{20}{10} = 2097152 / 184756 > 10$. -/
theorem gt_ten_hypergeomExpHDNats_ten : 10 < hypergeomExpHDNats 10 10 := by
  rw [hypergeomExpHDNats_def]
  have hsub : (10 - 10 : ℕ) = 0 := rfl
  have hmin : min 10 10 = 10 := rfl
  rw [hsub, hmin]
  have hnn : ∀ j ∈ Finset.Icc 0 10,
      0 ≤ Real.exp ((10 : ℝ) * hDNats (((10 - j : ℕ) : ℝ) / 10) ((j : ℝ) / 10)) *
        ((Nat.choose 10 j * Nat.choose 10 (10 - j) : ℕ) : ℝ) /
        ((Nat.choose 20 10 : ℕ) : ℝ) :=
    fun j _ ↦ by positivity
  have h010 : ({0, 10} : Finset ℕ) ⊆ Finset.Icc 0 10 := by decide
  have hle : ∑ j ∈ ({0, 10} : Finset ℕ),
        Real.exp ((10 : ℝ) * hDNats (((10 - j : ℕ) : ℝ) / 10) ((j : ℝ) / 10)) *
          ((Nat.choose 10 j * Nat.choose 10 (10 - j) : ℕ) : ℝ) /
          ((Nat.choose 20 10 : ℕ) : ℝ) ≤
      ∑ j ∈ Finset.Icc 0 10,
        Real.exp ((10 : ℝ) * hDNats (((10 - j : ℕ) : ℝ) / 10) ((j : ℝ) / 10)) *
          ((Nat.choose 10 j * Nat.choose 10 (10 - j) : ℕ) : ℝ) /
          ((Nat.choose 20 10 : ℕ) : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg h010 (fun j hj _ ↦ hnn j hj)
  have hpair : ∑ j ∈ ({0, 10} : Finset ℕ),
        Real.exp ((10 : ℝ) * hDNats (((10 - j : ℕ) : ℝ) / 10) ((j : ℝ) / 10)) *
          ((Nat.choose 10 j * Nat.choose 10 (10 - j) : ℕ) : ℝ) /
          ((Nat.choose 20 10 : ℕ) : ℝ) =
      2 * (4 : ℝ) ^ 10 / (Nat.choose 20 10 : ℝ) := by
    rw [Finset.sum_pair (by decide)]
    have hexp : Real.exp ((10 : ℝ) * (2 * Real.log 2)) = (4 : ℝ) ^ 10 := by
      rw [show (10 : ℝ) * (2 * Real.log 2) = ((10 : ℕ) : ℝ) * Real.log 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring,
        Real.exp_nat_mul, Real.exp_log (by norm_num)]
    norm_num [Nat.choose_zero_right, Nat.choose_self, hDNats_one_zero, hDNats_zero_one, hexp]
    ring
  have hnum : (10 : ℝ) < 2 * (4 : ℝ) ^ 10 / (Nat.choose 20 10 : ℝ) := by
    have hch : Nat.choose 20 10 = 184756 := by decide
    rw [hch]
    norm_num
  exact hnum.trans_le (hpair ▸ hle)

private lemma harmonic_le_sqrt (n : ℕ) : (harmonic (n - 1) : ℝ) ≤ √(n : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rcases le_or_gt 5 m with hm5 | hm5
    · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
      have hm1_pos : (0 : ℝ) < m + 1 := by positivity
      have hsub_sqrt : (m : ℝ)⁻¹ ≤ √((m + 1 : ℕ) : ℝ) - √(m : ℝ) := by
        have hdiff_mul :
            (√((m + 1 : ℕ) : ℝ) - √(m : ℝ)) * (√((m + 1 : ℕ) : ℝ) + √(m : ℝ)) = 1 := by
          rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          push_cast
          ring
        have hsum_le : √((m + 1 : ℕ) : ℝ) + √(m : ℝ) ≤ (m : ℝ) := by
          have hm_r : (5 : ℝ) ≤ m := Nat.ofNat_le_cast.2 hm5
          have h1 : √((m + 1 : ℕ) : ℝ) ≤ (m : ℝ) / 2 := by
            rw [Real.sqrt_le_left (by positivity)]
            push_cast
            nlinarith [hm_r]
          have h2 : √(m : ℝ) ≤ (m : ℝ) / 2 := by
            rw [Real.sqrt_le_left (by positivity)]
            nlinarith [hm_r]
          linarith
        have hmul_pos : 0 ≤ √((m + 1 : ℕ) : ℝ) - √(m : ℝ) := by
          rw [sub_nonneg]
          exact Real.sqrt_le_sqrt (by push_cast; linarith)
        rw [inv_le_iff_one_le_mul₀ hm_pos]
        have hmul_le : (1 : ℝ) ≤ (√((m + 1 : ℕ) : ℝ) - √(m : ℝ)) * (m : ℝ) :=
          hdiff_mul ▸ mul_le_mul_of_nonneg_left hsum_le hmul_pos
        linarith [mul_comm (m : ℝ) (√((m + 1 : ℕ) : ℝ) - √(m : ℝ))]
      simp only [Nat.add_sub_cancel] at ih ⊢
      have hm_eq : m = m - 1 + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ m)).symm
      conv_lhs =>
        rw [hm_eq, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, ← hm_eq]
      have hih : (harmonic (m - 1) : ℝ) ≤ √(m : ℝ) := ih
      linarith
    · interval_cases m
      · simp
      · simp
      · rw [show (2 + 1 - 1 : ℕ) = 2 by rfl]
        have hq : (harmonic 2 : ℝ) = 3 / 2 := by norm_num [harmonic, Finset.sum_range_succ]
        rw [hq, Real.le_sqrt' (by norm_num)]
        norm_num
      · rw [show (3 + 1 - 1 : ℕ) = 3 by rfl]
        have hq : (harmonic 3 : ℝ) = 11 / 6 := by norm_num [harmonic, Finset.sum_range_succ]
        rw [hq, Real.le_sqrt' (by norm_num)]
        norm_num
      · rw [show (4 + 1 - 1 : ℕ) = 4 by rfl]
        have hq : (harmonic 4 : ℝ) = 25 / 12 := by norm_num [harmonic, Finset.sum_range_succ]
        rw [hq, Real.le_sqrt' (by norm_num)]
        norm_num

private lemma harmonic_le_one_third_sqrt_add {n : ℕ} (hn : 42 ≤ n) :
    (harmonic (n - 1) : ℝ) ≤ √(n : ℝ) / 3 + 259 / 100 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have h1 : (harmonic (n - 1) : ℝ) ≤ 1 + Real.log ((n - 1 : ℕ) : ℝ) := harmonic_le_one_add_log _
  have h2 : Real.log ((n - 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) := by
    refine Real.log_le_log (by exact_mod_cast (by omega : 0 < n - 1)) ?_
    exact_mod_cast (by omega : n - 1 ≤ n)
  have hlog_sqrt : Real.log (n : ℝ) ≤ √(n : ℝ) / 3 + 2 * (Real.log 2 + Real.log 3) - 2 := by
    have hns : (n : ℝ) = (√(n : ℝ) / 6) ^ 2 * (2 * 3) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hn_pos.le]
      ring
    have hsqrt_pos : 0 < √(n : ℝ) / 6 := by positivity
    have hlog_eq :
        Real.log (n : ℝ) = 2 * Real.log (√(n : ℝ) / 6) + 2 * (Real.log 2 + Real.log 3) := by
      conv_lhs => rw [hns]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_mul two_ne_zero three_ne_zero]
      push_cast
      ring
    have hlin : Real.log (√(n : ℝ) / 6) ≤ √(n : ℝ) / 6 - 1 :=
      Real.log_le_sub_one_of_pos hsqrt_pos
    linarith
  have hlog2 := Real.log_two_lt_d9
  have hlog3 := Real.log_three_lt_d9
  linarith

/-! ### Section 2: General analytic bounds for $1 \le V \le n - 1$ and $V = n$ -/

private lemma exp_n_mul_hDNats_interior_eq {n a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : a + b ≤ 2 * n) :
    Real.exp ((n : ℝ) * hDNats ((a : ℝ) / n) ((b : ℝ) / n)) =
      (Real.exp (-(2 * n : ℝ) * Real.binEntropy (((a + b : ℕ) : ℝ) / (2 * n))))⁻¹ *
        Real.exp (-(n : ℝ) * Real.binEntropy ((a : ℝ) / n)) *
        Real.exp (-(n : ℝ) * Real.binEntropy ((b : ℝ) / n)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hmid : ((a : ℝ) / n + (b : ℝ) / n) / 2 = ((a + b : ℕ) : ℝ) / (2 * n) := by
    push_cast
    field_simp
  have hlin : (n : ℝ) * hDNats ((a : ℝ) / n) ((b : ℝ) / n) =
      -((-(2 * n : ℝ) * Real.binEntropy (((a + b : ℕ) : ℝ) / (2 * n)))) +
        (-(n : ℝ) * Real.binEntropy ((a : ℝ) / n)) +
        (-(n : ℝ) * Real.binEntropy ((b : ℝ) / n)) := by
    rw [hDNats_def, hmid]
    ring
  rw [hlin, Real.exp_add, Real.exp_add, Real.exp_neg]

private lemma exp_n_mul_hDNats_boundary_eq {n V : ℕ} (hn : 1 ≤ n) :
    Real.exp ((n : ℝ) * hDNats ((V : ℝ) / n) 0) =
      (Real.exp (-(2 * n : ℝ) * Real.binEntropy ((V : ℝ) / (2 * n))))⁻¹ *
        Real.exp (-(n : ℝ) * Real.binEntropy ((V : ℝ) / n)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hmid : ((V : ℝ) / n + 0) / 2 = (V : ℝ) / (2 * n) := by
    rw [add_zero]
    ring
  have hlin : (n : ℝ) * hDNats ((V : ℝ) / n) 0 =
      -((-(2 * n : ℝ) * Real.binEntropy ((V : ℝ) / (2 * n)))) +
        (-(n : ℝ) * Real.binEntropy ((V : ℝ) / n)) := by
    rw [hDNats_def, hmid, Real.binEntropy_zero]
    ring
  rw [hlin, Real.exp_add, Real.exp_neg]

private lemma hypergeomExpHDNats_lt_bound {n V : ℕ} (hV1 : 1 ≤ V) (hVn : V ≤ n - 1) :
    hypergeomExpHDNats n V ≤
      2 * √(2 * ((n : ℝ) + 1) / Real.pi) + (2 / Real.pi) * (n : ℝ) := by
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hV_le_n : V ≤ n := by omega
  have hV_le_2n : V ≤ 2 * n := by omega
  have hsub_n : V - n = 0 := Nat.sub_eq_zero_of_le hV_le_n
  have hmin_n : min n V = V := min_eq_right hV_le_n
  rw [hypergeomExpHDNats_def, hsub_n, hmin_n]
  have hsplit : ∑ j ∈ Finset.Icc 0 V,
        Real.exp ((n : ℝ) * hDNats (((V - j : ℕ) : ℝ) / n) ((j : ℝ) / n)) *
          ((n.choose j * n.choose (V - j) : ℕ) : ℝ) / ((2 * n).choose V : ℝ) =
      (Real.exp ((n : ℝ) * hDNats ((V : ℝ) / n) 0) * ((n.choose V : ℕ) : ℝ) /
          ((2 * n).choose V : ℝ)) +
        (Real.exp ((n : ℝ) * hDNats 0 ((V : ℝ) / n)) * ((n.choose V : ℕ) : ℝ) /
          ((2 * n).choose V : ℝ)) +
        ∑ j ∈ Finset.Icc 1 (V - 1),
          Real.exp ((n : ℝ) * hDNats (((V - j : ℕ) : ℝ) / n) ((j : ℝ) / n)) *
            ((n.choose j * n.choose (V - j) : ℕ) : ℝ) / ((2 * n).choose V : ℝ) := by
    have h0_mem : 0 ∈ Finset.Icc 0 V := Finset.left_mem_Icc.2 (Nat.zero_le V)
    have hV_mem : V ∈ (Finset.Icc 0 V).erase 0 :=
      Finset.mem_erase.2 ⟨by omega, Finset.right_mem_Icc.2 (Nat.zero_le V)⟩
    have herase : ((Finset.Icc 0 V).erase 0).erase V = Finset.Icc 1 (V - 1) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_Icc]
      omega
    rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ hV_mem, herase]
    simp only [Nat.sub_zero, Nat.cast_zero, zero_div, Nat.choose_zero_right, one_mul,
      Nat.sub_self, mul_one]
    ring
  rw [hsplit]
  have hgal_den_raw := (gallager_choose_binEntropy_bounds (n := 2 * n) (j := V) hV1 (by omega)).1
  have hrew : ((2 * n : ℕ) : ℝ) * Real.binEntropy ((V : ℝ) / ((2 * n : ℕ) : ℝ)) =
      (2 * n : ℝ) * Real.binEntropy ((V : ℝ) / (2 * n)) := by
    push_cast
    rfl
  have hgal_den : √(((2 * n : ℕ) : ℝ) / (8 * (V : ℝ) * ((2 * n - V : ℕ) : ℝ))) ≤
      ((2 * n).choose V : ℝ) * Real.exp (-(2 * n : ℝ) * Real.binEntropy ((V : ℝ) / (2 * n))) := by
    simpa only [neg_mul, hrew] using hgal_den_raw
  have hden_rad_pos : 0 < √(((2 * n : ℕ) : ℝ) / (8 * (V : ℝ) * ((2 * n - V : ℕ) : ℝ))) := by
    have : 0 < 2 * n - V := by omega
    positivity
  have hbd_single :
      Real.exp ((n : ℝ) * hDNats ((V : ℝ) / n) 0) * ((n.choose V : ℕ) : ℝ) /
          ((2 * n).choose V : ℝ) ≤
        √(2 * ((n : ℝ) + 1) / Real.pi) := by
    have hgal_num := (gallager_choose_binEntropy_bounds (n := n) (j := V) hV1 (by omega)).2
    rw [exp_n_mul_hDNats_boundary_eq hn1]
    have hquot : ((n.choose V : ℝ) * Real.exp (-(n : ℝ) * Real.binEntropy ((V : ℝ) / n))) /
        (((2 * n).choose V : ℝ) * Real.exp (-(2 * n : ℝ) * Real.binEntropy ((V : ℝ) / (2 * n)))) ≤
        √((n : ℝ) / (2 * Real.pi * (V : ℝ) * ((n - V : ℕ) : ℝ))) /
        √(((2 * n : ℕ) : ℝ) / (8 * (V : ℝ) * ((2 * n - V : ℕ) : ℝ))) :=
      div_le_div₀ (by positivity) hgal_num hden_rad_pos hgal_den
    have heq_lhs : (Real.exp (-(2 * n : ℝ) * Real.binEntropy ((V : ℝ) / (2 * n))))⁻¹ *
        Real.exp (-(n : ℝ) * Real.binEntropy ((V : ℝ) / n)) * ((n.choose V : ℕ) : ℝ) /
        ((2 * n).choose V : ℝ) =
        ((n.choose V : ℝ) * Real.exp (-(n : ℝ) * Real.binEntropy ((V : ℝ) / n))) /
        (((2 * n).choose V : ℝ) *
          Real.exp (-(2 * n : ℝ) * Real.binEntropy ((V : ℝ) / (2 * n)))) := by
      have hexp_ne : Real.exp (-(2 * n : ℝ) * Real.binEntropy ((V : ℝ) / (2 * n))) ≠ 0 := by
        positivity
      field_simp [hexp_ne]
    rw [heq_lhs]
    refine hquot.trans ?_
    rw [← Real.sqrt_div (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have hV_pos : (0 : ℝ) < V := Nat.cast_pos.2 hV1
    have hnV_pos : (0 : ℝ) < (n - V : ℕ) := Nat.cast_pos.2 (by omega)
    have h2nV_pos : (0 : ℝ) < (2 * n - V : ℕ) := Nat.cast_pos.2 (by omega)
    have hfrac_eq : ((n : ℝ) / (2 * Real.pi * (V : ℝ) * ((n - V : ℕ) : ℝ))) /
        (((2 * n : ℕ) : ℝ) / (8 * (V : ℝ) * ((2 * n - V : ℕ) : ℝ))) =
        2 * (((2 * n - V : ℕ) : ℝ) / ((n - V : ℕ) : ℝ)) / Real.pi := by
      push_cast
      field_simp [hn_pos.ne', hV_pos.ne', hnV_pos.ne', h2nV_pos.ne', Real.pi_pos.ne']
      ring
    rw [hfrac_eq]
    have hratio_le : ((2 * n - V : ℕ) : ℝ) / ((n - V : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
      rw [div_le_iff₀ hnV_pos, Nat.cast_sub (by omega), Nat.cast_sub hV_le_n]
      have h1 : (1 : ℝ) ≤ (n : ℝ) - V := by
        have : (1 : ℕ) ≤ n - V := by omega
        rw [← Nat.cast_sub hV_le_n]
        exact_mod_cast this
      push_cast
      nlinarith
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hratio_le zero_le_two)
      Real.pi_pos.le
  have hbd_comm :
      Real.exp ((n : ℝ) * hDNats 0 ((V : ℝ) / n)) * ((n.choose V : ℕ) : ℝ) /
          ((2 * n).choose V : ℝ) ≤
        √(2 * ((n : ℝ) + 1) / Real.pi) := by
    rw [hDNats_comm]
    exact hbd_single
  have hint_term : ∀ j ∈ Finset.Icc 1 (V - 1),
      Real.exp ((n : ℝ) * hDNats (((V - j : ℕ) : ℝ) / n) ((j : ℝ) / n)) *
          ((n.choose j * n.choose (V - j) : ℕ) : ℝ) / ((2 * n).choose V : ℝ) ≤
        (√(n : ℝ) / (2 * Real.pi)) *
          (1 / (j : ℝ) + 1 / ((V - j : ℕ) : ℝ) + 1 / ((n - j : ℕ) : ℝ) +
            1 / ((n - (V - j) : ℕ) : ℝ)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hj1 : 1 ≤ j := hj.1
    have hjV : j ≤ V - 1 := hj.2
    have hVj1 : 1 ≤ V - j := by omega
    have hnj1 : 1 ≤ n - j := by omega
    have hnVj1 : 1 ≤ n - (V - j) := by omega
    have hgal_j := (gallager_choose_binEntropy_bounds (n := n) (j := j) hj1 hnj1).2
    have hgal_Vj := (gallager_choose_binEntropy_bounds (n := n) (j := V - j) hVj1 hnVj1).2
    rw [exp_n_mul_hDNats_interior_eq hVj1 hj1 (by omega), show V - j + j = V by omega]
    have heq_prod :
        (Real.exp (-(2 * n : ℝ) * Real.binEntropy ((V : ℝ) / (2 * n))))⁻¹ *
            Real.exp (-(n : ℝ) * Real.binEntropy (((V - j : ℕ) : ℝ) / n)) *
            Real.exp (-(n : ℝ) * Real.binEntropy ((j : ℝ) / n)) *
            ((n.choose j * n.choose (V - j) : ℕ) : ℝ) / ((2 * n).choose V : ℝ) =
          (((n.choose j : ℝ) * Real.exp (-(n : ℝ) * Real.binEntropy ((j : ℝ) / n))) *
            ((n.choose (V - j) : ℝ) *
              Real.exp (-(n : ℝ) * Real.binEntropy (((V - j : ℕ) : ℝ) / n)))) /
            (((2 * n).choose V : ℝ) *
              Real.exp (-(2 * n : ℝ) * Real.binEntropy ((V : ℝ) / (2 * n)))) := by
      have hexp_ne : Real.exp (-(2 * n : ℝ) * Real.binEntropy ((V : ℝ) / (2 * n))) ≠ 0 := by
        positivity
      push_cast
      field_simp [hexp_ne]
    rw [heq_prod]
    have hnum_le :
        ((n.choose j : ℝ) * Real.exp (-(n : ℝ) * Real.binEntropy ((j : ℝ) / n))) *
            ((n.choose (V - j) : ℝ) *
              Real.exp (-(n : ℝ) * Real.binEntropy (((V - j : ℕ) : ℝ) / n))) ≤
          √((n : ℝ) / (2 * Real.pi * (j : ℝ) * ((n - j : ℕ) : ℝ))) *
            √((n : ℝ) / (2 * Real.pi * ((V - j : ℕ) : ℝ) * ((n - (V - j) : ℕ) : ℝ))) :=
      mul_le_mul hgal_j hgal_Vj (by positivity) (by positivity)
    have hdiv_le :
        (((n.choose j : ℝ) * Real.exp (-(n : ℝ) * Real.binEntropy ((j : ℝ) / n))) *
            ((n.choose (V - j) : ℝ) *
              Real.exp (-(n : ℝ) * Real.binEntropy (((V - j : ℕ) : ℝ) / n)))) /
            (((2 * n).choose V : ℝ) *
              Real.exp (-(2 * n : ℝ) * Real.binEntropy ((V : ℝ) / (2 * n)))) ≤
          (√((n : ℝ) / (2 * Real.pi * (j : ℝ) * ((n - j : ℕ) : ℝ))) *
            √((n : ℝ) / (2 * Real.pi * ((V - j : ℕ) : ℝ) * ((n - (V - j) : ℕ) : ℝ)))) /
            √(((2 * n : ℕ) : ℝ) / (8 * (V : ℝ) * ((2 * n - V : ℕ) : ℝ))) :=
      div_le_div₀ (by positivity) hnum_le hden_rad_pos hgal_den
    refine hdiv_le.trans ?_
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.2 hj1
    have hVj_pos : (0 : ℝ) < (V - j : ℕ) := Nat.cast_pos.2 hVj1
    have hnj_pos : (0 : ℝ) < (n - j : ℕ) := Nat.cast_pos.2 hnj1
    have hnVj_pos : (0 : ℝ) < (n - (V - j) : ℕ) := Nat.cast_pos.2 hnVj1
    have hV_pos : (0 : ℝ) < V := Nat.cast_pos.2 hV1
    have h2nV_pos : (0 : ℝ) < (2 * n - V : ℕ) := Nat.cast_pos.2 (by omega)
    have hrad_eq :
        (√((n : ℝ) / (2 * Real.pi * (j : ℝ) * ((n - j : ℕ) : ℝ))) *
            √((n : ℝ) / (2 * Real.pi * ((V - j : ℕ) : ℝ) * ((n - (V - j) : ℕ) : ℝ)))) /
            √(((2 * n : ℕ) : ℝ) / (8 * (V : ℝ) * ((2 * n - V : ℕ) : ℝ))) =
          (√(n : ℝ) / Real.pi) *
            √((1 / (j : ℝ) + 1 / ((V - j : ℕ) : ℝ)) *
              (1 / ((n - j : ℕ) : ℝ) + 1 / ((n - (V - j) : ℕ) : ℝ))) := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_div (by positivity),
        show (√(n : ℝ) / Real.pi) = √((n : ℝ) / Real.pi ^ 2) by
          rw [Real.sqrt_div hn_pos.le, Real.sqrt_sq Real.pi_pos.le],
        ← Real.sqrt_mul (by positivity)]
      congr 1
      have hV_sum : (j : ℝ) + ((V - j : ℕ) : ℝ) = V := by
        exact_mod_cast Nat.add_sub_cancel' (by omega : j ≤ V)
      have h2nV_sum : ((n - j : ℕ) : ℝ) + ((n - (V - j) : ℕ) : ℝ) = ((2 * n - V : ℕ) : ℝ) := by
        exact_mod_cast (by omega : (n - j) + (n - (V - j)) = 2 * n - V)
      push_cast
      rw [← hV_sum, ← h2nV_sum]
      field_simp [hn_pos.ne', hj_pos.ne', hVj_pos.ne', hnj_pos.ne', hnVj_pos.ne',
        hV_pos.ne', h2nV_pos.ne', Real.pi_pos.ne']
      ring
    rw [hrad_eq]
    have hamgm :
        √((1 / (j : ℝ) + 1 / ((V - j : ℕ) : ℝ)) *
            (1 / ((n - j : ℕ) : ℝ) + 1 / ((n - (V - j) : ℕ) : ℝ))) ≤
          (1 / 2 : ℝ) * (1 / (j : ℝ) + 1 / ((V - j : ℕ) : ℝ) + 1 / ((n - j : ℕ) : ℝ) +
            1 / ((n - (V - j) : ℕ) : ℝ)) := by
      set A := 1 / (j : ℝ) + 1 / ((V - j : ℕ) : ℝ)
      set B := 1 / ((n - j : ℕ) : ℝ) + 1 / ((n - (V - j) : ℕ) : ℝ)
      have hAB : 4 * (A * B) ≤ (A + B) ^ 2 := by
        have : 0 ≤ (A - B) ^ 2 := sq_nonneg _
        linarith
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      nlinarith
    calc (√(n : ℝ) / Real.pi) *
          √((1 / (j : ℝ) + 1 / ((V - j : ℕ) : ℝ)) *
            (1 / ((n - j : ℕ) : ℝ) + 1 / ((n - (V - j) : ℕ) : ℝ)))
        ≤ (√(n : ℝ) / Real.pi) * ((1 / 2 : ℝ) *
            (1 / (j : ℝ) + 1 / ((V - j : ℕ) : ℝ) + 1 / ((n - j : ℕ) : ℝ) +
              1 / ((n - (V - j) : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hamgm (by positivity)
      _ = _ := by ring
  have hsum_le :
      ∑ j ∈ Finset.Icc 1 (V - 1),
          Real.exp ((n : ℝ) * hDNats (((V - j : ℕ) : ℝ) / n) ((j : ℝ) / n)) *
            ((n.choose j * n.choose (V - j) : ℕ) : ℝ) / ((2 * n).choose V : ℝ) ≤
        (2 / Real.pi) * (n : ℝ) := by
    have hH_eq : (harmonic (n - 1) : ℝ) = ∑ k ∈ Finset.Icc 1 (n - 1), (1 / (k : ℝ)) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by simp [one_div]
    have h1 : ∑ j ∈ Finset.Icc 1 (V - 1), (1 / (j : ℝ)) ≤ (harmonic (n - 1) : ℝ) := by
      rw [hH_eq]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) (fun j _ _ ↦ by positivity)
      rw [Finset.mem_Icc] at hj ⊢
      omega
    have h2 : ∑ j ∈ Finset.Icc 1 (V - 1), (1 / ((V - j : ℕ) : ℝ)) ≤ (harmonic (n - 1) : ℝ) := by
      have hbij : ∑ j ∈ Finset.Icc 1 (V - 1), (1 / ((V - j : ℕ) : ℝ)) =
          ∑ k ∈ Finset.Icc 1 (V - 1), (1 / (k : ℝ)) := by
        refine Finset.sum_bij (fun j _ ↦ V - j) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
          (fun k hk ↦ ⟨V - k, ?_, ?_⟩) (fun _ _ ↦ rfl)
        · rw [Finset.mem_Icc] at hj ⊢; omega
        · rw [Finset.mem_Icc] at hj₁ hj₂; omega
        · rw [Finset.mem_Icc] at hk ⊢; omega
        · rw [Finset.mem_Icc] at hk; omega
      rw [hbij]
      exact h1
    have h3 : ∑ j ∈ Finset.Icc 1 (V - 1), (1 / ((n - j : ℕ) : ℝ)) ≤ (harmonic (n - 1) : ℝ) := by
      have himg : ∑ j ∈ Finset.Icc 1 (V - 1), (1 / ((n - j : ℕ) : ℝ)) =
          ∑ k ∈ (Finset.Icc 1 (V - 1)).image (fun j ↦ n - j), (1 / (k : ℝ)) := by
        symm
        refine Finset.sum_image fun j₁ hj₁ j₂ hj₂ h ↦ ?_
        rw [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
        omega
      rw [himg, hH_eq]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun k _ _ ↦ by positivity)
      rw [Finset.mem_image] at hk
      obtain ⟨j, hj, rfl⟩ := hk
      rw [Finset.mem_Icc] at hj ⊢
      omega
    have h4 : ∑ j ∈ Finset.Icc 1 (V - 1), (1 / ((n - (V - j) : ℕ) : ℝ)) ≤
        (harmonic (n - 1) : ℝ) := by
      have himg : ∑ j ∈ Finset.Icc 1 (V - 1), (1 / ((n - (V - j) : ℕ) : ℝ)) =
          ∑ k ∈ (Finset.Icc 1 (V - 1)).image (fun j ↦ n - (V - j)), (1 / (k : ℝ)) := by
        symm
        refine Finset.sum_image fun j₁ hj₁ j₂ hj₂ h ↦ ?_
        rw [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
        omega
      rw [himg, hH_eq]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun k _ _ ↦ by positivity)
      rw [Finset.mem_image] at hk
      obtain ⟨j, hj, rfl⟩ := hk
      rw [Finset.mem_Icc] at hj ⊢
      omega
    have hsum_items := Finset.sum_le_sum hint_term
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum_items
    calc ∑ j ∈ Finset.Icc 1 (V - 1),
          Real.exp ((n : ℝ) * hDNats (((V - j : ℕ) : ℝ) / n) ((j : ℝ) / n)) *
            ((n.choose j * n.choose (V - j) : ℕ) : ℝ) / ((2 * n).choose V : ℝ)
        ≤ (√(n : ℝ) / (2 * Real.pi)) * (4 * (harmonic (n - 1) : ℝ)) := by
          refine hsum_items.trans (mul_le_mul_of_nonneg_left (by linarith [h1, h2, h3, h4])
            (by positivity))
      _ = (2 / Real.pi) * √(n : ℝ) * (harmonic (n - 1) : ℝ) := by ring
      _ ≤ (2 / Real.pi) * √(n : ℝ) * √(n : ℝ) := by
          refine mul_le_mul_of_nonneg_left (harmonic_le_sqrt n) (by positivity)
      _ = (2 / Real.pi) * (n : ℝ) := by rw [mul_assoc, Real.mul_self_sqrt hn_pos.le]
  linarith [hbd_single, hbd_comm, hsum_le]

/-! ### Section 3: Analytic and exact bounds at $V = n$ -/

private def exactCenterMomentQ (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.Icc 0 n,
    ((4 : ℚ) ^ n * (j : ℚ) ^ (2 * j) * ((n - j : ℕ) : ℚ) ^ (2 * (n - j)) *
        ((n.choose j : ℕ) : ℚ) ^ 2) /
      (((n : ℚ) ^ (2 * n)) * (((2 * n).choose n : ℕ) : ℚ))

private lemma hypergeomExpHDNats_self_eq_rat {n : ℕ} (hn : 1 ≤ n) :
    hypergeomExpHDNats n n = (exactCenterMomentQ n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsub : n - n = 0 := Nat.sub_self n
  have hmin : min n n = n := min_self n
  rw [hypergeomExpHDNats_def, hsub, hmin, exactCenterMomentQ, Rat.cast_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  rw [Nat.choose_symm hj.2]
  have hexp_term : Real.exp ((n : ℝ) * hDNats (((n - j : ℕ) : ℝ) / n) ((j : ℝ) / n)) =
      (4 : ℝ) ^ n * (j : ℝ) ^ (2 * j) * ((n - j : ℕ) : ℝ) ^ (2 * (n - j)) /
        (n : ℝ) ^ (2 * n) := by
    by_cases hj0 : j = 0
    · subst hj0
      rw [Nat.sub_zero, div_self hn_pos.ne', Nat.cast_zero, zero_div, hDNats_one_zero]
      have h4 : Real.exp ((n : ℝ) * (2 * Real.log 2)) = (4 : ℝ) ^ n := by
        rw [show (n : ℝ) * (2 * Real.log 2) = ((n : ℕ) : ℝ) * Real.log 4 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring,
          Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [h4]
      simp [pow_zero, hn_pos.ne']
    · by_cases hjn : j = n
      · rw [hjn, Nat.sub_self, Nat.cast_zero, zero_div, div_self hn_pos.ne', hDNats_zero_one]
        have h4 : Real.exp ((n : ℝ) * (2 * Real.log 2)) = (4 : ℝ) ^ n := by
          rw [show (n : ℝ) * (2 * Real.log 2) = ((n : ℕ) : ℝ) * Real.log 4 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring,
            Real.exp_nat_mul, Real.exp_log (by norm_num)]
        rw [h4]
        simp [pow_zero, hn_pos.ne']
      · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
        have hnj1 : 1 ≤ n - j := by omega
        have hj_pos : (0 : ℝ) < j := Nat.cast_pos.2 hj1
        have hnj_pos : (0 : ℝ) < (n - j : ℕ) := Nat.cast_pos.2 hnj1
        have hmid : (((n - j : ℕ) : ℝ) / n + (j : ℝ) / n) / 2 = 2⁻¹ := by
          have hsum : ((n - j : ℕ) : ℝ) + (j : ℝ) = n := by
            exact_mod_cast Nat.sub_add_cancel hj.2
          field_simp [hn_pos.ne']
          linarith
        have h1_sub : 1 - (j : ℝ) / n = ((n - j : ℕ) : ℝ) / n := by
          have hsum : ((n - j : ℕ) : ℝ) + (j : ℝ) = n := by
            exact_mod_cast Nat.sub_add_cancel hj.2
          field_simp [hn_pos.ne']
          linarith
        have hbin_sym :
            Real.binEntropy (((n - j : ℕ) : ℝ) / n) = Real.binEntropy ((j : ℝ) / n) := by
          rw [← h1_sub, Real.binEntropy_one_sub]
        have hexp_bin : Real.exp (-(n : ℝ) * Real.binEntropy ((j : ℝ) / n)) =
            (j : ℝ) ^ j * ((n - j : ℕ) : ℝ) ^ (n - j) / (n : ℝ) ^ n := by
          rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
            h1_sub]
          have hsum : ((n - j : ℕ) : ℝ) + (j : ℝ) = n := by
            exact_mod_cast Nat.sub_add_cancel hj.2
          have hlin : -(n : ℝ) * (-((j : ℝ) / n * Real.log ((j : ℝ) / n)) +
              -(((n - j : ℕ) : ℝ) / n * Real.log (((n - j : ℕ) : ℝ) / n))) =
              Real.log ((j : ℝ) ^ j * ((n - j : ℕ) : ℝ) ^ (n - j) / (n : ℝ) ^ n) := by
            rw [Real.log_div hj_pos.ne' hn_pos.ne', Real.log_div hnj_pos.ne' hn_pos.ne',
              Real.log_div (by positivity) (by positivity),
              Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
              Real.log_pow]
            field_simp [hn_pos.ne']
            linear_combination -Real.log (n : ℝ) * hsum
          rw [show -((j : ℝ) / n) * Real.log ((j : ℝ) / n) +
              -(((n - j : ℕ) : ℝ) / n) * Real.log (((n - j : ℕ) : ℝ) / n) =
              -((j : ℝ) / n * Real.log ((j : ℝ) / n)) +
                -(((n - j : ℕ) : ℝ) / n * Real.log (((n - j : ℕ) : ℝ) / n)) by ring,
            hlin, Real.exp_log (by positivity)]
        have hlin_hD : (n : ℝ) * hDNats (((n - j : ℕ) : ℝ) / n) ((j : ℝ) / n) =
            (n : ℝ) * (2 * Real.log 2) + 2 * (-(n : ℝ) * Real.binEntropy ((j : ℝ) / n)) := by
          rw [hDNats_def, hmid, Real.binEntropy_two_inv, hbin_sym]
          ring
        have h4 : Real.exp ((n : ℝ) * (2 * Real.log 2)) = (4 : ℝ) ^ n := by
          rw [show (n : ℝ) * (2 * Real.log 2) = ((n : ℕ) : ℝ) * Real.log 4 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring,
            Real.exp_nat_mul, Real.exp_log (by norm_num)]
        rw [hlin_hD, Real.exp_add, h4, show (2 : ℝ) * (-(n : ℝ) * Real.binEntropy ((j : ℝ) / n)) =
            ((2 : ℕ) : ℝ) * (-(n : ℝ) * Real.binEntropy ((j : ℝ) / n)) by norm_num,
          Real.exp_nat_mul, hexp_bin]
        rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm j 2, mul_comm (n - j) 2,
          mul_comm n 2]
        ring
  rw [hexp_term]
  push_cast
  have hsq : (n.choose j * n.choose j : ℕ) = (n.choose j) ^ 2 := (sq _).symm
  rw [← Nat.cast_mul, hsq]
  push_cast
  ring

private lemma exactCenterMomentQ_le_two_mul_add_two :
    ∀ n ∈ Finset.Icc 1 5, exactCenterMomentQ n ≤ 2 * (n : ℚ) + 2 := by
  intro n hn
  rw [Finset.mem_Icc] at hn
  have h1 : n ≤ 5 := hn.2
  have hc2 : Nat.choose 4 2 = 6 := by decide
  have hc3 : Nat.choose 6 3 = 20 := by decide
  have hc4 : Nat.choose 8 4 = 70 := by decide
  have hc42 : Nat.choose 4 2 = 6 := by decide
  have hc5 : Nat.choose 10 5 = 252 := by decide
  have hc52 : Nat.choose 5 2 = 10 := by decide
  have hc53 : Nat.choose 5 3 = 10 := by decide
  interval_cases n <;>
    norm_num [exactCenterMomentQ, Finset.sum_Icc_succ_top, hc2, hc3, hc4, hc42, hc5, hc52, hc53]

private lemma exactCenterMomentQ_six_le : exactCenterMomentQ 6 ≤ 12 := by
  have h12 : Nat.choose 12 6 = 924 := by decide
  have h62 : Nat.choose 6 2 = 15 := by decide
  have h63 : Nat.choose 6 3 = 20 := by decide
  have h64 : Nat.choose 6 4 = 15 := by decide
  norm_num [exactCenterMomentQ, Finset.sum_Icc_succ_top, h12, h62, h63, h64]

private lemma exactCenterMomentQ_seven_le : exactCenterMomentQ 7 ≤ 13 := by
  have h14 : Nat.choose 14 7 = 3432 := by decide
  have h72 : Nat.choose 7 2 = 21 := by decide
  have h73 : Nat.choose 7 3 = 35 := by decide
  have h74 : Nat.choose 7 4 = 35 := by decide
  have h75 : Nat.choose 7 5 = 21 := by decide
  norm_num [exactCenterMomentQ, Finset.sum_Icc_succ_top, h14, h72, h73, h74, h75]

private lemma choose_mul_exp_neg_binEntropy_eq' {n j : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ n - j) :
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
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog, h1_sub]
    have hexp_arg : -(n : ℝ) * (-((j : ℝ) / n * Real.log ((j : ℝ) / n)) +
        -((k : ℝ) / n * Real.log ((k : ℝ) / n))) =
        Real.log ((j : ℝ) ^ j * (k : ℝ) ^ k / (n : ℝ) ^ n) := by
      rw [Real.log_div hj_pos.ne' hn_pos.ne', Real.log_div hk_pos.ne' hn_pos.ne',
        Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
      have hjk_r : (j : ℝ) + k = n := by exact_mod_cast hjk
      field_simp
      linear_combination -Real.log (n : ℝ) * hjk_r
    rw [show -((j : ℝ) / n) * Real.log ((j : ℝ) / n) + -((k : ℝ) / n) * Real.log ((k : ℝ) / n) =
        -((j : ℝ) / n * Real.log ((j : ℝ) / n)) + -((k : ℝ) / n * Real.log ((k : ℝ) / n)) by ring,
      hexp_arg, Real.exp_log (by positivity)]
  have hfac : ∀ {m : ℕ}, 1 ≤ m →
      (m.factorial : ℝ) = Stirling.stirlingSeq m * √(2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m := by
    intro m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
    have hpos : √(2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m ≠ 0 := by positivity
    rw [Stirling.stirlingSeq, mul_assoc, div_mul_cancel₀ _ hpos]
  rw [Nat.cast_choose ℝ (by omega : j ≤ n), hexp, hfac (by omega : 1 ≤ n), hfac hj, hfac hk]
  have he_pow : (Real.exp 1) ^ j * (Real.exp 1) ^ k = (Real.exp 1) ^ n := by rw [← pow_add, hjk]
  have hsqrt : √(2 * (n : ℝ)) / (√(2 * (j : ℝ)) * √(2 * (k : ℝ))) =
      √((n : ℝ) / (2 * (j : ℝ) * (k : ℝ))) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_div (by positivity)]
    congr 1
    field_simp
  rw [← hsqrt]
  field_simp [hn_pos.ne', hj_pos.ne', hk_pos.ne', (Real.exp_pos 1).ne',
    (Real.sqrt_pos.2 (by positivity : 0 < 2 * (j : ℝ))).ne',
    (Real.sqrt_pos.2 (by positivity : 0 < 2 * (k : ℝ))).ne',
    (Stirling.stirlingSeq'_pos (j - 1)).ne',
    (Stirling.stirlingSeq'_pos (k - 1)).ne']
  rw [div_pow, div_pow, div_pow]
  field_simp [hn_pos.ne', hj_pos.ne', hk_pos.ne', (Real.exp_pos 1).ne']
  rw [mul_assoc (Stirling.stirlingSeq n), he_pow]

private lemma center_boundary_term_le {n : ℕ} (hn : 1 ≤ n) :
    (4 : ℝ) ^ n / ((2 * n).choose n : ℝ) ≤
      √(Real.pi * (n : ℝ)) * Real.exp (1 / (6 * (n : ℝ)) - 1 / (24 * (n : ℝ) + 1)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h2n_pos : 1 ≤ 2 * n := by omega
  have hsn_pos : 0 < Stirling.stirlingSeq n := by
    simpa [Nat.sub_add_cancel hn] using Stirling.stirlingSeq'_pos (n - 1)
  have hs2n_pos : 0 < Stirling.stirlingSeq (2 * n) := by
    simpa [Nat.sub_add_cancel h2n_pos] using Stirling.stirlingSeq'_pos (2 * n - 1)
  have hr_n := robbins_log_stirlingSeq_bounds hn
  have hr_2n := robbins_log_stirlingSeq_bounds h2n_pos
  have hchoose_eq : ((2 * n).choose n : ℝ) * (4 : ℝ) ^ (-(n : ℤ)) =
      √(1 / (Real.pi * (n : ℝ))) *
        (Stirling.stirlingSeq (2 * n) * √Real.pi / (Stirling.stirlingSeq n) ^ 2) := by
    have h4 : (4 : ℝ) ^ (-(n : ℤ)) =
        Real.exp (-((2 * n : ℕ) : ℝ) * Real.binEntropy ((n : ℝ) / ((2 * n : ℕ) : ℝ))) := by
      have hhalf : (n : ℝ) / ((2 * n : ℕ) : ℝ) = 2⁻¹ := by
        push_cast
        field_simp [hn_pos.ne']
      rw [hhalf, Real.binEntropy_two_inv, zpow_neg, zpow_natCast,
        show -(((2 * n : ℕ) : ℝ)) * Real.log 2 = -((n : ℝ) * Real.log 4) by
          push_cast; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring,
        Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have hcb := choose_mul_exp_neg_binEntropy_eq' (n := 2 * n) (j := n) hn (by omega)
    have h2n_sub : 2 * n - n = n := by omega
    rw [← h4, h2n_sub] at hcb
    rw [hcb]
    have hrad : √(((2 * n : ℕ) : ℝ) / (2 * (n : ℝ) * (n : ℝ))) =
        √(1 / (Real.pi * (n : ℝ))) * √Real.pi := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      push_cast
      field_simp [hn_pos.ne', Real.pi_pos.ne']
    rw [hrad]
    ring
  have hlog_lb : -(1 / (6 * (n : ℝ)) - 1 / (24 * (n : ℝ) + 1)) ≤
      Real.log (Stirling.stirlingSeq (2 * n) * √Real.pi / (Stirling.stirlingSeq n) ^ 2) := by
    rw [Real.log_div (mul_pos hs2n_pos (by positivity)).ne' (pow_ne_zero 2 hsn_pos.ne'),
      Real.log_mul hs2n_pos.ne' (by positivity), Real.log_pow]
    have h1 :
        1 / (24 * (n : ℝ) + 1) ≤ Real.log (Stirling.stirlingSeq (2 * n)) - Real.log √Real.pi := by
      convert hr_2n.1 using 2
      push_cast
      ring
    have h2 : Real.log (Stirling.stirlingSeq n) - Real.log √Real.pi ≤ 1 / (12 * (n : ℝ)) := hr_n.2
    have hdiv6 : (2 : ℝ) * (1 / (12 * (n : ℝ))) = 1 / (6 * (n : ℝ)) := by
      field_simp [hn_pos.ne']
      ring
    push_cast
    linarith [h1, h2, hdiv6]
  have hexp_lb : Real.exp (-(1 / (6 * (n : ℝ)) - 1 / (24 * (n : ℝ) + 1))) ≤
      Stirling.stirlingSeq (2 * n) * √Real.pi / (Stirling.stirlingSeq n) ^ 2 := by
    have h := Real.exp_le_exp.2 hlog_lb
    rwa [Real.exp_log (div_pos (mul_pos hs2n_pos (by positivity)) (pow_pos hsn_pos 2))] at h
  have hden_lb : √(1 / (Real.pi * (n : ℝ))) *
      Real.exp (-(1 / (6 * (n : ℝ)) - 1 / (24 * (n : ℝ) + 1))) ≤
      ((2 * n).choose n : ℝ) * (4 : ℝ) ^ (-(n : ℤ)) := by
    rw [hchoose_eq]
    exact mul_le_mul_of_nonneg_left hexp_lb (by positivity)
  have hden_pos : 0 < √(1 / (Real.pi * (n : ℝ))) *
      Real.exp (-(1 / (6 * (n : ℝ)) - 1 / (24 * (n : ℝ) + 1))) := by positivity
  have hinv := inv_anti₀ hden_pos hden_lb
  have hlhs : (((2 * n).choose n : ℝ) * (4 : ℝ) ^ (-(n : ℤ)))⁻¹ =
      (4 : ℝ) ^ n / ((2 * n).choose n : ℝ) := by
    rw [zpow_neg, zpow_natCast, mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
  have hrhs : (√(1 / (Real.pi * (n : ℝ))) *
      Real.exp (-(1 / (6 * (n : ℝ)) - 1 / (24 * (n : ℝ) + 1))))⁻¹ =
      √(Real.pi * (n : ℝ)) * Real.exp (1 / (6 * (n : ℝ)) - 1 / (24 * (n : ℝ) + 1)) := by
    rw [mul_inv, ← Real.sqrt_inv, one_div, inv_inv, Real.exp_neg, inv_inv]
  rwa [hlhs, hrhs] at hinv

private lemma center_interior_factor_eq {n j : ℕ} (hj : 1 ≤ j) (hjn : 1 ≤ n - j) :
    Real.exp ((n : ℝ) * hDNats (((n - j : ℕ) : ℝ) / n) ((j : ℝ) / n)) *
        ((n.choose j * n.choose (n - j) : ℕ) : ℝ) / ((2 * n).choose n : ℝ) =
      √((n : ℝ) / Real.pi) * ((1 / 2 : ℝ) * (1 / (j : ℝ) + 1 / ((n - j : ℕ) : ℝ))) *
        Real.exp (4 * (Real.log (Stirling.stirlingSeq n) - Real.log √Real.pi) -
          (Real.log (Stirling.stirlingSeq (2 * n)) - Real.log √Real.pi) -
          2 * (Real.log (Stirling.stirlingSeq j) - Real.log √Real.pi) -
          2 * (Real.log (Stirling.stirlingSeq (n - j)) - Real.log √Real.pi)) := by
  have hn1 : 1 ≤ n := by omega
  have h2n1 : 1 ≤ 2 * n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.2 hj
  have hnj_pos : (0 : ℝ) < (n - j : ℕ) := Nat.cast_pos.2 hjn
  have hsn_pos : 0 < Stirling.stirlingSeq n := by
    simpa [Nat.sub_add_cancel hn1] using Stirling.stirlingSeq'_pos (n - 1)
  have hs2n_pos : 0 < Stirling.stirlingSeq (2 * n) := by
    simpa [Nat.sub_add_cancel h2n1] using Stirling.stirlingSeq'_pos (2 * n - 1)
  have hsj_pos : 0 < Stirling.stirlingSeq j := by
    simpa [Nat.sub_add_cancel hj] using Stirling.stirlingSeq'_pos (j - 1)
  have hsnj_pos : 0 < Stirling.stirlingSeq (n - j) := by
    simpa [Nat.sub_add_cancel hjn] using Stirling.stirlingSeq'_pos (n - j - 1)
  have hsum_nj : ((n - j : ℕ) : ℝ) + (j : ℝ) = n := by exact_mod_cast (by omega : (n - j) + j = n)
  have hmid : (((n - j : ℕ) : ℝ) / n + (j : ℝ) / n) / 2 = 2⁻¹ := by
    field_simp [hn_pos.ne']
    linarith
  have h1_sub : 1 - (j : ℝ) / n = ((n - j : ℕ) : ℝ) / n := by
    field_simp [hn_pos.ne']
    linarith
  have hbin_sym : Real.binEntropy (((n - j : ℕ) : ℝ) / n) = Real.binEntropy ((j : ℝ) / n) := by
    rw [← h1_sub, Real.binEntropy_one_sub]
  have hhalf_rew : (n : ℝ) / ((2 * n : ℕ) : ℝ) = 2⁻¹ := by
    push_cast
    field_simp [hn_pos.ne']
  have hlin_hD : (n : ℝ) * hDNats (((n - j : ℕ) : ℝ) / n) ((j : ℝ) / n) =
      (2 * n : ℝ) * Real.binEntropy 2⁻¹ + 2 * (-(n : ℝ) * Real.binEntropy ((j : ℝ) / n)) := by
    rw [hDNats_def, hmid, hbin_sym]
    ring
  have hnum_cb := choose_mul_exp_neg_binEntropy_eq' (n := n) (j := j) hj hjn
  have hden_cb := choose_mul_exp_neg_binEntropy_eq' (n := 2 * n) (j := n) hn1 (by omega)
  have h2n_sub : 2 * n - n = n := by omega
  rw [hhalf_rew, h2n_sub] at hden_cb
  have hnum_exp : Real.exp ((n : ℝ) * hDNats (((n - j : ℕ) : ℝ) / n) ((j : ℝ) / n)) *
      ((n.choose j * n.choose (n - j) : ℕ) : ℝ) / ((2 * n).choose n : ℝ) =
      ((n.choose j : ℝ) * Real.exp (-(n : ℝ) * Real.binEntropy ((j : ℝ) / n))) ^ 2 /
        (((2 * n).choose n : ℝ) * Real.exp (-((2 * n : ℕ) : ℝ) * Real.binEntropy 2⁻¹)) := by
    rw [hlin_hD, Real.exp_add, show (2 : ℝ) * (-(n : ℝ) * Real.binEntropy ((j : ℝ) / n)) =
        ((2 : ℕ) : ℝ) * (-(n : ℝ) * Real.binEntropy ((j : ℝ) / n)) by norm_num, Real.exp_nat_mul,
      Nat.choose_symm (by omega : j ≤ n), Nat.cast_mul, ← sq, mul_pow]
    push_cast
    have hexp_neg : Real.exp (-(2 * (n : ℝ)) * Real.binEntropy 2⁻¹) =
        (Real.exp (2 * (n : ℝ) * Real.binEntropy 2⁻¹))⁻¹ := by
      rw [← Real.exp_neg]
      congr 1
      ring
    rw [hexp_neg]
    have hpos_e : Real.exp (2 * (n : ℝ) * Real.binEntropy 2⁻¹) ≠ 0 := (Real.exp_pos _).ne'
    have hpos_c : (((2 * n).choose n : ℕ) : ℝ) ≠ 0 :=
      (Nat.cast_pos.2 (Nat.choose_pos (by omega))).ne'
    field_simp [hpos_e, hpos_c]
  rw [hnum_exp, hnum_cb, hden_cb, mul_pow, Real.sq_sqrt (by positivity)]
  have hrad_den : √(((2 * n : ℕ) : ℝ) / (2 * (n : ℝ) * (n : ℝ))) = √(1 / (n : ℝ)) := by
    congr 1
    push_cast
    field_simp [hn_pos.ne']
  rw [hrad_den]
  have hexp_stirling :
      Real.exp (4 * (Real.log (Stirling.stirlingSeq n) - Real.log √Real.pi) -
        (Real.log (Stirling.stirlingSeq (2 * n)) - Real.log √Real.pi) -
        2 * (Real.log (Stirling.stirlingSeq j) - Real.log √Real.pi) -
        2 * (Real.log (Stirling.stirlingSeq (n - j)) - Real.log √Real.pi)) =
      √Real.pi * (Stirling.stirlingSeq n ^ 4 /
        (Stirling.stirlingSeq (2 * n) * Stirling.stirlingSeq j ^ 2 *
          Stirling.stirlingSeq (n - j) ^ 2)) := by
    have hlog_eq :
        4 * (Real.log (Stirling.stirlingSeq n) - Real.log √Real.pi) -
          (Real.log (Stirling.stirlingSeq (2 * n)) - Real.log √Real.pi) -
          2 * (Real.log (Stirling.stirlingSeq j) - Real.log √Real.pi) -
          2 * (Real.log (Stirling.stirlingSeq (n - j)) - Real.log √Real.pi) =
        Real.log (√Real.pi * (Stirling.stirlingSeq n ^ 4 /
          (Stirling.stirlingSeq (2 * n) * Stirling.stirlingSeq j ^ 2 *
            Stirling.stirlingSeq (n - j) ^ 2))) := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_div (pow_ne_zero 4 hsn_pos.ne') (by positivity),
        Real.log_mul (by positivity) (pow_ne_zero 2 hsnj_pos.ne'),
        Real.log_mul hs2n_pos.ne' (pow_ne_zero 2 hsj_pos.ne'),
        Real.log_pow, Real.log_pow, Real.log_pow]
      ring
    rw [hlog_eq, Real.exp_log (by positivity)]
  rw [hexp_stirling]
  have hsqrt_n : √(1 / (n : ℝ)) = 1 / √(n : ℝ) := by
    rw [one_div, Real.sqrt_inv, one_div]
  have hsqrt_npi : √((n : ℝ) / Real.pi) = √(n : ℝ) / √Real.pi := Real.sqrt_div hn_pos.le _
  rw [hsqrt_n, hsqrt_npi]
  have hfrac : (n : ℝ) / (2 * (j : ℝ) * ((n - j : ℕ) : ℝ)) =
      (1 / 2 : ℝ) * (1 / (j : ℝ) + 1 / ((n - j : ℕ) : ℝ)) := by
    rw [← hsum_nj]
    field_simp [hj_pos.ne', hnj_pos.ne']
  rw [hfrac]
  field_simp [(Real.sqrt_pos.2 Real.pi_pos).ne', hsn_pos.ne', hs2n_pos.ne', hsj_pos.ne',
    hsnj_pos.ne', (Real.sqrt_pos.2 hn_pos).ne']

private lemma center_interior_exp_le_one {n j : ℕ} (hj : 1 ≤ j) (hjn : 1 ≤ n - j) :
    Real.exp (4 * (Real.log (Stirling.stirlingSeq n) - Real.log √Real.pi) -
      (Real.log (Stirling.stirlingSeq (2 * n)) - Real.log √Real.pi) -
      2 * (Real.log (Stirling.stirlingSeq j) - Real.log √Real.pi) -
      2 * (Real.log (Stirling.stirlingSeq (n - j)) - Real.log √Real.pi)) ≤ 1 := by
  have hn1 : 1 ≤ n := by omega
  have hr_n := robbins_log_stirlingSeq_bounds hn1
  have hr_2n := robbins_log_stirlingSeq_bounds (by omega : 1 ≤ 2 * n)
  have hr_j := robbins_log_stirlingSeq_bounds hj
  have hr_nj := robbins_log_stirlingSeq_bounds hjn
  have hj_le : 12 * (j : ℝ) + 1 ≤ 12 * (n : ℝ) := by
    exact_mod_cast (by omega : 12 * j + 1 ≤ 12 * n)
  have hnj_le : 12 * ((n - j : ℕ) : ℝ) + 1 ≤ 12 * (n : ℝ) := by
    exact_mod_cast (by omega : 12 * (n - j) + 1 ≤ 12 * n)
  have h1 : 1 / (12 * (n : ℝ)) ≤ 1 / (12 * (j : ℝ) + 1) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) hj_le
  have h2 : 1 / (12 * (n : ℝ)) ≤ 1 / (12 * ((n - j : ℕ) : ℝ) + 1) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) hnj_le
  have h3 : (0 : ℝ) ≤ 1 / (12 * ((2 * n : ℕ) : ℝ) + 1) := by positivity
  rw [← Real.exp_zero]
  refine Real.exp_le_exp.2 ?_
  linarith [hr_n.2, hr_2n.1, hr_j.1, hr_nj.1]

private lemma hypergeomExpHDNats_self_split {n : ℕ} (hn : 2 ≤ n) :
    hypergeomExpHDNats n n =
      2 * ((4 : ℝ) ^ n / ((2 * n).choose n : ℝ)) +
        ∑ j ∈ Finset.Icc 1 (n - 1),
          Real.exp ((n : ℝ) * hDNats (((n - j : ℕ) : ℝ) / n) ((j : ℝ) / n)) *
            ((n.choose j * n.choose (n - j) : ℕ) : ℝ) / ((2 * n).choose n : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hsub : n - n = 0 := Nat.sub_self n
  have hmin : min n n = n := min_self n
  rw [hypergeomExpHDNats_def, hsub, hmin]
  have h0_mem : 0 ∈ Finset.Icc 0 n := Finset.left_mem_Icc.2 (Nat.zero_le n)
  have hn_mem : n ∈ (Finset.Icc 0 n).erase 0 :=
    Finset.mem_erase.2 ⟨by omega, Finset.right_mem_Icc.2 (Nat.zero_le n)⟩
  have herase : ((Finset.Icc 0 n).erase 0).erase n = Finset.Icc 1 (n - 1) := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_Icc]
    omega
  have h4 : Real.exp ((n : ℝ) * (2 * Real.log 2)) = (4 : ℝ) ^ n := by
    rw [show (n : ℝ) * (2 * Real.log 2) = ((n : ℕ) : ℝ) * Real.log 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring,
      Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ hn_mem, herase]
  simp only [Nat.sub_zero, div_self hn_pos.ne', Nat.cast_zero, zero_div, hDNats_one_zero,
    hDNats_zero_one, h4, Nat.choose_zero_right, Nat.choose_self, Nat.sub_self, mul_one,
    Nat.cast_one]
  ring

private lemma hypergeomExpHDNats_self_analytic {n : ℕ} (hn : 2 ≤ n) :
    hypergeomExpHDNats n n ≤
      2 * √(Real.pi * (n : ℝ)) * Real.exp (1 / (6 * (n : ℝ)) - 1 / (24 * (n : ℝ) + 1)) +
        √((n : ℝ) / Real.pi) * (harmonic (n - 1) : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  rw [hypergeomExpHDNats_self_split hn]
  have hbd := center_boundary_term_le hn1
  have hint : ∀ j ∈ Finset.Icc 1 (n - 1),
      Real.exp ((n : ℝ) * hDNats (((n - j : ℕ) : ℝ) / n) ((j : ℝ) / n)) *
          ((n.choose j * n.choose (n - j) : ℕ) : ℝ) / ((2 * n).choose n : ℝ) ≤
        √((n : ℝ) / Real.pi) * ((1 / 2 : ℝ) * (1 / (j : ℝ) + 1 / ((n - j : ℕ) : ℝ))) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hj1 : 1 ≤ j := hj.1
    have hjn1 : 1 ≤ n - j := by omega
    rw [center_interior_factor_eq hj1 hjn1]
    exact mul_le_of_le_one_right (by positivity) (center_interior_exp_le_one hj1 hjn1)
  have hsum_int :
      ∑ j ∈ Finset.Icc 1 (n - 1),
          √((n : ℝ) / Real.pi) * ((1 / 2 : ℝ) * (1 / (j : ℝ) + 1 / ((n - j : ℕ) : ℝ))) =
        √((n : ℝ) / Real.pi) * (harmonic (n - 1) : ℝ) := by
    have hH_eq : (harmonic (n - 1) : ℝ) = ∑ k ∈ Finset.Icc 1 (n - 1), (1 / (k : ℝ)) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by simp [one_div]
    have hbij : ∑ j ∈ Finset.Icc 1 (n - 1), (1 / ((n - j : ℕ) : ℝ)) =
        ∑ k ∈ Finset.Icc 1 (n - 1), (1 / (k : ℝ)) := by
      refine Finset.sum_bij (fun j _ ↦ n - j) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
        (fun k hk ↦ ⟨n - k, ?_, ?_⟩) (fun _ _ ↦ rfl)
      · rw [Finset.mem_Icc] at hj ⊢; omega
      · rw [Finset.mem_Icc] at hj₁ hj₂; omega
      · rw [Finset.mem_Icc] at hk ⊢; omega
      · rw [Finset.mem_Icc] at hk; omega
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, hbij, ← hH_eq]
    ring
  have hint_sum := (Finset.sum_le_sum hint).trans_eq hsum_int
  linarith [hbd, hint_sum]

private noncomputable def robbinsSavingTerm (j : ℕ) : ℝ :=
  (1 / (j : ℝ)) *
    ((2 / (12 * (j : ℝ) + 1) - 1 / 198) / (1 + (2 / (12 * (j : ℝ) + 1) - 1 / 198)))

private def robbinsSavingQ : ℚ :=
  ∑ j ∈ Finset.Icc (1 : ℕ) 6,
    (1 / (j : ℚ)) *
      ((2 / (12 * (j : ℚ) + 1) - 1 / 198) / (1 + (2 / (12 * (j : ℚ) + 1) - 1 / 198)))

private lemma robbinsSavingQ_gt : (1976 / 10000 : ℚ) ≤ robbinsSavingQ := by
  norm_num [robbinsSavingQ, Finset.sum_Icc_succ_top]

private lemma robbinsSavingQ_le_one : robbinsSavingQ ≤ 1 := by
  norm_num [robbinsSavingQ, Finset.sum_Icc_succ_top]

private lemma center_interior_saving_small {n j : ℕ} (hn33 : 33 ≤ n) (hj1 : 1 ≤ j)
    (hj6 : j ≤ 6) :
    Real.exp (4 * (Real.log (Stirling.stirlingSeq n) - Real.log √Real.pi) -
      (Real.log (Stirling.stirlingSeq (2 * n)) - Real.log √Real.pi) -
      2 * (Real.log (Stirling.stirlingSeq j) - Real.log √Real.pi) -
      2 * (Real.log (Stirling.stirlingSeq (n - j)) - Real.log √Real.pi)) ≤
      1 - (2 / (12 * (j : ℝ) + 1) - 1 / 198) / (1 + (2 / (12 * (j : ℝ) + 1) - 1 / 198)) := by
  have hn1 : 1 ≤ n := by omega
  have hjn : 1 ≤ n - j := by omega
  have hr_n := robbins_log_stirlingSeq_bounds hn1
  have hr_2n := robbins_log_stirlingSeq_bounds (by omega : 1 ≤ 2 * n)
  have hr_j := robbins_log_stirlingSeq_bounds hj1
  have hr_nj := robbins_log_stirlingSeq_bounds hjn
  have hnj_le : 12 * ((n - j : ℕ) : ℝ) + 1 ≤ 12 * (n : ℝ) := by
    exact_mod_cast (by omega : 12 * (n - j) + 1 ≤ 12 * n)
  have h2 : 1 / (12 * (n : ℝ)) ≤ 1 / (12 * ((n - j : ℕ) : ℝ) + 1) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) hnj_le
  have h6n : 1 / (6 * (n : ℝ)) ≤ 1 / 198 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by exact_mod_cast (by omega : 198 ≤ 6 * n))
  set d : ℝ := 2 / (12 * (j : ℝ) + 1) - 1 / 198
  have hd_pos : 0 < d := by
    have hle : (2 : ℝ) / 73 ≤ 2 / (12 * (j : ℝ) + 1) :=
      div_le_div_of_nonneg_left zero_le_two (by positivity)
        (by exact_mod_cast (by omega : 12 * j + 1 ≤ 73))
    dsimp only [d]; linarith
  have h_2n : (0 : ℝ) ≤ Real.log (Stirling.stirlingSeq (2 * n)) - Real.log √Real.pi :=
    le_trans (by positivity) hr_2n.1
  have h_nj : 1 / (12 * (n : ℝ)) ≤ Real.log (Stirling.stirlingSeq (n - j)) - Real.log √Real.pi :=
    h2.trans hr_nj.1
  have hmul6 : 4 * (1 / (12 * (n : ℝ))) - 2 * (1 / (12 * (n : ℝ))) = 1 / (6 * (n : ℝ)) := by
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    field_simp [hn_ne]; ring
  have h2j : 2 * (1 / (12 * (j : ℝ) + 1)) = 2 / (12 * (j : ℝ) + 1) := by ring
  have hexp_le :
      4 * (Real.log (Stirling.stirlingSeq n) - Real.log √Real.pi) -
        (Real.log (Stirling.stirlingSeq (2 * n)) - Real.log √Real.pi) -
        2 * (Real.log (Stirling.stirlingSeq j) - Real.log √Real.pi) -
        2 * (Real.log (Stirling.stirlingSeq (n - j)) - Real.log √Real.pi) ≤ -d := by
    dsimp only [d]; linarith [hr_n.2, h_2n, hr_j.1, h_nj, hmul6, h2j, h6n]
  have hexp_neg : Real.exp (-d) ≤ (1 + d)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp d])
  have hid : (1 + d)⁻¹ = 1 - d / (1 + d) := by field_simp [show 1 + d ≠ 0 by linarith]; ring
  exact (Real.exp_le_exp.2 hexp_le).trans (hid ▸ hexp_neg)

private lemma saving_prod_le {a b : ℕ} (ha : 1 ≤ a) (ha6 : a ≤ 6) (hb : 1 ≤ b) {S : ℝ}
    (hS : S ≤ 1 - (2 / (12 * (a : ℝ) + 1) - 1 / 198) /
      (1 + (2 / (12 * (a : ℝ) + 1) - 1 / 198))) :
    ((1 / 2 : ℝ) * (1 / (a : ℝ) + 1 / (b : ℝ))) * S ≤
      ((1 / 2 : ℝ) * (1 / (a : ℝ) + 1 / (b : ℝ))) - (1 / 2 : ℝ) * robbinsSavingTerm a := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.2 ha
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.2 hb
  have h12a : (12 * (a : ℝ) + 1) ≤ 73 := by exact_mod_cast (by omega : 12 * a + 1 ≤ 73)
  have hle : (2 : ℝ) / 73 ≤ 2 / (12 * (a : ℝ) + 1) :=
    div_le_div_of_nonneg_left zero_le_two (by positivity) h12a
  have hq_nn : 0 ≤ (2 / (12 * (a : ℝ) + 1) - 1 / 198) /
      (1 + (2 / (12 * (a : ℝ) + 1) - 1 / 198)) :=
    div_nonneg (by linarith) (by linarith)
  have hrem : 0 ≤ (1 / 2 : ℝ) * (1 / (b : ℝ)) *
      ((2 / (12 * (a : ℝ) + 1) - 1 / 198) /
        (1 + (2 / (12 * (a : ℝ) + 1) - 1 / 198))) := by positivity
  refine (mul_le_mul_of_nonneg_left hS (by positivity)).trans ?_
  rw [robbinsSavingTerm]
  linarith

private lemma hypergeomExpHDNats_self_refined {n : ℕ} (hn33 : 33 ≤ n) :
    hypergeomExpHDNats n n ≤
      2 * √(Real.pi * (n : ℝ)) * Real.exp (1 / (6 * (n : ℝ)) - 1 / (24 * (n : ℝ) + 1)) +
        √((n : ℝ) / Real.pi) * ((harmonic (n - 1) : ℝ) - (robbinsSavingQ : ℝ)) := by
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  rw [hypergeomExpHDNats_self_split hn2]
  have hbd := center_boundary_term_le hn1
  have hint : ∀ j ∈ Finset.Icc 1 (n - 1),
      Real.exp ((n : ℝ) * hDNats (((n - j : ℕ) : ℝ) / n) ((j : ℝ) / n)) *
          ((n.choose j * n.choose (n - j) : ℕ) : ℝ) / ((2 * n).choose n : ℝ) ≤
        √((n : ℝ) / Real.pi) * ((1 / 2 : ℝ) * (1 / (j : ℝ) + 1 / ((n - j : ℕ) : ℝ))) -
          √((n : ℝ) / Real.pi) * ((1 / 2 : ℝ) *
            ((if j ≤ 6 then robbinsSavingTerm j else 0) +
              (if n - j ≤ 6 then robbinsSavingTerm (n - j) else 0))) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hj1 : 1 ≤ j := hj.1
    have hjn1 : 1 ≤ n - j := by omega
    rw [center_interior_factor_eq hj1 hjn1]
    set Sexp := Real.exp (4 * (Real.log (Stirling.stirlingSeq n) - Real.log √Real.pi) -
      (Real.log (Stirling.stirlingSeq (2 * n)) - Real.log √Real.pi) -
      2 * (Real.log (Stirling.stirlingSeq j) - Real.log √Real.pi) -
      2 * (Real.log (Stirling.stirlingSeq (n - j)) - Real.log √Real.pi))
    by_cases hj6 : j ≤ 6
    · have hnj_gt6 : ¬(n - j ≤ 6) := by omega
      simp only [hj6, ↓reduceIte, hnj_gt6, add_zero]
      have hprod := saving_prod_le hj1 hj6 hjn1 (center_interior_saving_small hn33 hj1 hj6)
      nlinarith [mul_le_mul_of_nonneg_left hprod (Real.sqrt_nonneg ((n : ℝ) / Real.pi))]
    · by_cases hnj6 : n - j ≤ 6
      · have hS_eq : Sexp = Real.exp (4 * (Real.log (Stirling.stirlingSeq n) - Real.log √Real.pi) -
            (Real.log (Stirling.stirlingSeq (2 * n)) - Real.log √Real.pi) -
            2 * (Real.log (Stirling.stirlingSeq (n - j)) - Real.log √Real.pi) -
            2 * (Real.log (Stirling.stirlingSeq (n - (n - j))) - Real.log √Real.pi)) := by
          dsimp only [Sexp]; rw [Nat.sub_sub_self (by omega : j ≤ n)]; ring_nf
        have hS_small := hS_eq ▸ center_interior_saving_small hn33 hjn1 hnj6
        simp only [hj6, ↓reduceIte, hnj6, zero_add]
        have hprod := saving_prod_le hjn1 hnj6 hj1 hS_small
        rw [add_comm (1 / (j : ℝ))]
        nlinarith [mul_le_mul_of_nonneg_left hprod (Real.sqrt_nonneg ((n : ℝ) / Real.pi))]
      · simp only [hj6, ↓reduceIte, hnj6, add_zero, mul_zero, sub_zero]
        exact mul_le_of_le_one_right (by positivity) (center_interior_exp_le_one hj1 hjn1)
  have hsum_int := Finset.sum_le_sum hint
  rw [Finset.sum_sub_distrib] at hsum_int
  have hH_eq : (harmonic (n - 1) : ℝ) = ∑ k ∈ Finset.Icc 1 (n - 1), (1 / (k : ℝ)) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by simp [one_div]
  have hbij : ∑ j ∈ Finset.Icc 1 (n - 1), (1 / ((n - j : ℕ) : ℝ)) =
      ∑ k ∈ Finset.Icc 1 (n - 1), (1 / (k : ℝ)) := by
    refine Finset.sum_bij (fun j _ ↦ n - j) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
      (fun k hk ↦ ⟨n - k, ?_, ?_⟩) (fun _ _ ↦ rfl)
    · rw [Finset.mem_Icc] at hj ⊢; omega
    · rw [Finset.mem_Icc] at hj₁ hj₂; omega
    · rw [Finset.mem_Icc] at hk ⊢; omega
    · rw [Finset.mem_Icc] at hk; omega
  have hmain_term :
      ∑ j ∈ Finset.Icc 1 (n - 1),
          √((n : ℝ) / Real.pi) * ((1 / 2 : ℝ) * (1 / (j : ℝ) + 1 / ((n - j : ℕ) : ℝ))) =
        √((n : ℝ) / Real.pi) * (harmonic (n - 1) : ℝ) := by
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, hbij, ← hH_eq]; ring
  have hsav_Q_cast : (robbinsSavingQ : ℝ) = ∑ j ∈ Finset.Icc 1 6, robbinsSavingTerm j := by
    rw [robbinsSavingQ, Rat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [robbinsSavingTerm]; push_cast; rfl
  have hsav1 : ∑ j ∈ Finset.Icc 1 (n - 1), (if j ≤ 6 then robbinsSavingTerm j else 0) =
      (robbinsSavingQ : ℝ) := by
    rw [hsav_Q_cast, ← Finset.sum_filter]
    refine Finset.sum_congr (by ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega)
      (fun _ _ ↦ rfl)
  have hsav2 : ∑ j ∈ Finset.Icc 1 (n - 1), (if n - j ≤ 6 then robbinsSavingTerm (n - j) else 0) =
      (robbinsSavingQ : ℝ) := by
    have hbij_sav :
        ∑ j ∈ Finset.Icc 1 (n - 1), (if n - j ≤ 6 then robbinsSavingTerm (n - j) else 0) =
          ∑ k ∈ Finset.Icc 1 (n - 1), (if k ≤ 6 then robbinsSavingTerm k else 0) := by
      refine Finset.sum_bij (fun j _ ↦ n - j) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
        (fun k hk ↦ ⟨n - k, ?_, ?_⟩) (fun _ _ ↦ rfl)
      · rw [Finset.mem_Icc] at hj ⊢; omega
      · rw [Finset.mem_Icc] at hj₁ hj₂; omega
      · rw [Finset.mem_Icc] at hk ⊢; omega
      · rw [Finset.mem_Icc] at hk; omega
    rw [hbij_sav, hsav1]
  have hsav_total :
      ∑ j ∈ Finset.Icc 1 (n - 1),
          √((n : ℝ) / Real.pi) * ((1 / 2 : ℝ) *
            ((if j ≤ 6 then robbinsSavingTerm j else 0) +
              (if n - j ≤ 6 then robbinsSavingTerm (n - j) else 0))) =
        √((n : ℝ) / Real.pi) * (robbinsSavingQ : ℝ) := by
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, hsav1, hsav2]; ring
  rw [hmain_term, hsav_total] at hsum_int
  linarith [hbd, hsum_int]

private lemma exp_small_bound {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 48) :
    Real.exp x ≤ 1 + x + x ^ 2 * (3 / 4) := by
  have h := Real.exp_bound (x := x) (by rw [abs_of_nonneg hx0]; linarith) (n := 2) (by norm_num)
  have h1 : |Real.exp x - (1 + x)| ≤ x ^ 2 * (3 / 4) := by
    refine le_trans (le_of_eq_of_le ?_ h) ?_
    · congr 2
      norm_num [Finset.sum_range_succ, Nat.factorial]
    · rw [abs_of_nonneg hx0]
      norm_num [Nat.factorial]
  linarith [(abs_sub_le_iff.1 h1).1]

private lemma sqrt_pi_lt_bound : √Real.pi ≤ 17725 / 10000 := by
  rw [Real.sqrt_le_left (by positivity)]
  linarith [Real.pi_lt_d4]

private lemma inv_sqrt_pi_lt_bound : (√Real.pi)⁻¹ ≤ 5643 / 10000 := by
  have hsq : (1 : ℝ) ≤ (5643 / 10000 : ℝ) ^ 2 * Real.pi := by
    nlinarith [Real.pi_gt_d4]
  have hsqrt : (1 : ℝ) ≤ (5643 / 10000 : ℝ) * √Real.pi := by
    rw [← Real.sqrt_one]
    have hrew : (5643 / 10000 : ℝ) * √Real.pi = √((5643 / 10000 : ℝ) ^ 2 * Real.pi) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [hrew]
    exact Real.sqrt_le_sqrt hsq
  rw [inv_le_iff_one_le_mul₀ (Real.sqrt_pos.2 Real.pi_pos)]
  linarith

private lemma harmonic_32_le : (harmonic 32 : ℚ) ≤ 40585 / 10000 := by
  norm_num [harmonic, Finset.sum_range_succ]

private lemma harmonic_35_le : (harmonic 35 : ℚ) ≤ 4147 / 1000 := by
  norm_num [harmonic, Finset.sum_range_succ]

private lemma harmonic_sub_le {a b : ℕ} (hab : a ≤ b) :
    (harmonic b : ℝ) - (harmonic a : ℝ) ≤ ((b - a : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ) := by
  rw [harmonic_eq_sum_Icc, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_sum]
  have hsub : Finset.Icc 1 a ⊆ Finset.Icc 1 b := by
    intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    omega
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  have hsdiff : Finset.Icc 1 b \ Finset.Icc 1 a = Finset.Icc (a + 1) b := by
    ext k
    simp only [Finset.mem_sdiff, Finset.mem_Icc]
    omega
  rw [hsdiff]
  have hterm : ∀ k ∈ Finset.Icc (a + 1) b, ((k : ℚ) : ℝ)⁻¹ ≤ 1 / ((a + 1 : ℕ) : ℝ) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Rat.cast_natCast, one_div]
    exact inv_anti₀ (by positivity) (by exact_mod_cast hk.1)
  calc ∑ k ∈ Finset.Icc (a + 1) b, (((k : ℚ)⁻¹ : ℚ) : ℝ)
      = ∑ k ∈ Finset.Icc (a + 1) b, ((k : ℚ) : ℝ)⁻¹ := by
          refine Finset.sum_congr rfl fun k _ ↦ by rw [Rat.cast_inv]
    _ ≤ ∑ _k ∈ Finset.Icc (a + 1) b, (1 / ((a + 1 : ℕ) : ℝ)) := Finset.sum_le_sum hterm
    _ = ((b - a : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        have : b + 1 - (a + 1) = b - a := by omega
        rw [this, mul_one_div]

private lemma hypergeomExpHDNats_self_le_two_mul_sub_one {n : ℕ} (hn7 : 7 ≤ n) :
    hypergeomExpHDNats n n ≤ 2 * (n : ℝ) - 1 := by
  by_cases hn7_eq : n = 7
  · subst hn7_eq
    rw [hypergeomExpHDNats_self_eq_rat (by decide)]
    exact_mod_cast exactCenterMomentQ_seven_le
  · have hn8 : 8 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have h1 := hypergeomExpHDNats_self_analytic (by omega : 2 ≤ n)
    have hexp_ub : Real.exp (1 / (6 * (n : ℝ)) - 1 / (24 * (n : ℝ) + 1)) ≤ 1022 / 1000 := by
      have harg_le : 1 / (6 * (n : ℝ)) - 1 / (24 * (n : ℝ) + 1) ≤ 1 / 48 := by
        have : 1 / (6 * (n : ℝ)) ≤ 1 / 48 := by
          refine div_le_div_of_nonneg_left zero_le_one (by norm_num) ?_
          exact_mod_cast (by omega : 48 ≤ 6 * n)
        linarith [show (0 : ℝ) ≤ 1 / (24 * (n : ℝ) + 1) by positivity]
      have harg_nn : 0 ≤ 1 / (6 * (n : ℝ)) - 1 / (24 * (n : ℝ) + 1) := by
        have hle : 6 * (n : ℝ) ≤ 24 * (n : ℝ) + 1 := by linarith
        linarith [div_le_div_of_nonneg_left zero_le_one (by positivity) hle]
      have h2 := exp_small_bound harg_nn harg_le
      nlinarith
    have hsqrt_ub : √(n : ℝ) ≤ (n : ℝ) / 6 + 3 / 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      have hn_r : (8 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn8
      have hsq_diff : ((n : ℝ) / 6 + 3 / 2) ^ 2 - (n : ℝ) = ((n : ℝ) / 6 - 3 / 2) ^ 2 := by ring
      nlinarith [sq_nonneg ((n : ℝ) / 6 - 3 / 2)]
    have hbd1 : √(Real.pi * (n : ℝ)) * Real.exp (1 / (6 * (n : ℝ)) - 1 / (24 * (n : ℝ) + 1)) ≤
        ((17725 / 10000 : ℝ) * ((n : ℝ) / 6 + 3 / 2)) * (1022 / 1000) := by
      rw [Real.sqrt_mul Real.pi_pos.le]
      exact mul_le_mul (mul_le_mul sqrt_pi_lt_bound hsqrt_ub (by positivity) (by positivity))
        hexp_ub (by positivity) (by positivity)
    have hint1 : √((n : ℝ) / Real.pi) * (harmonic (n - 1) : ℝ) ≤
        (5643 / 10000 : ℝ) * (n : ℝ) := by
      rw [Real.sqrt_div hn_pos.le]
      calc (√(n : ℝ) / √Real.pi) * (harmonic (n - 1) : ℝ)
          ≤ (√(n : ℝ) / √Real.pi) * √(n : ℝ) :=
            mul_le_mul_of_nonneg_left (harmonic_le_sqrt n) (by positivity)
        _ = (√Real.pi)⁻¹ * (n : ℝ) := by
            rw [div_eq_mul_inv, mul_comm (√(n : ℝ)) (√Real.pi)⁻¹, mul_assoc,
              Real.mul_self_sqrt hn_pos.le]
        _ ≤ (5643 / 10000 : ℝ) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right inv_sqrt_pi_lt_bound hn_pos.le
    have hn_r : (8 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn8
    linarith

private lemma hypergeomExpHDNats_self_le_nat {n : ℕ} (hn33 : 33 ≤ n) :
    hypergeomExpHDNats n n ≤ (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hsqrt_pi : √Real.pi ≤ 17725 / 10000 := sqrt_pi_lt_bound
  have hinv_sqrt_pi : (√Real.pi)⁻¹ ≤ 5643 / 10000 := inv_sqrt_pi_lt_bound
  by_cases hn42 : 42 ≤ n
  · have h1 := hypergeomExpHDNats_self_analytic (by omega : 2 ≤ n)
    have hexp_ub : Real.exp (1 / (6 * (n : ℝ)) - 1 / (24 * (n : ℝ) + 1)) ≤ 1004 / 1000 := by
      have harg_le : 1 / (6 * (n : ℝ)) - 1 / (24 * (n : ℝ) + 1) ≤ 1 / 252 := by
        have : 1 / (6 * (n : ℝ)) ≤ 1 / 252 := by
          refine div_le_div_of_nonneg_left zero_le_one (by norm_num) ?_
          exact_mod_cast (by omega : 252 ≤ 6 * n)
        linarith [show (0 : ℝ) ≤ 1 / (24 * (n : ℝ) + 1) by positivity]
      have harg_nn : 0 ≤ 1 / (6 * (n : ℝ)) - 1 / (24 * (n : ℝ) + 1) := by
        have hle : 6 * (n : ℝ) ≤ 24 * (n : ℝ) + 1 := by linarith
        linarith [div_le_div_of_nonneg_left zero_le_one (by positivity) hle]
      have h2 := exp_small_bound harg_nn (by linarith : _ ≤ (1 / 48 : ℝ))
      nlinarith
    have hsqrt_ub : √(n : ℝ) ≤ (n : ℝ) / 14 + 7 / 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      have hsq_diff : ((n : ℝ) / 14 + 7 / 2) ^ 2 - (n : ℝ) = ((n : ℝ) / 14 - 7 / 2) ^ 2 := by ring
      nlinarith [sq_nonneg ((n : ℝ) / 14 - 7 / 2)]
    have hbd1 : √(Real.pi * (n : ℝ)) * Real.exp (1 / (6 * (n : ℝ)) - 1 / (24 * (n : ℝ) + 1)) ≤
        ((17725 / 10000 : ℝ) * ((n : ℝ) / 14 + 7 / 2)) * (1004 / 1000) := by
      rw [Real.sqrt_mul Real.pi_pos.le]
      exact mul_le_mul (mul_le_mul hsqrt_pi hsqrt_ub (by positivity) (by positivity))
        hexp_ub (by positivity) (by positivity)
    have hH := harmonic_le_one_third_sqrt_add hn42
    have hH_nn : 0 ≤ (harmonic (n - 1) : ℝ) := Rat.cast_nonneg.2 (by
      rw [harmonic_eq_sum_Icc]
      exact Finset.sum_nonneg fun k _ ↦ by positivity)
    have hint1 : √((n : ℝ) / Real.pi) * (harmonic (n - 1) : ℝ) ≤
        (5643 / 10000 : ℝ) * ((n : ℝ) / 3 + (259 / 100 : ℝ) * ((n : ℝ) / 14 + 7 / 2)) := by
      rw [Real.sqrt_div hn_pos.le, div_eq_mul_inv]
      calc (√(n : ℝ) * (√Real.pi)⁻¹) * (harmonic (n - 1) : ℝ)
          ≤ (√(n : ℝ) * (5643 / 10000 : ℝ)) * (√(n : ℝ) / 3 + 259 / 100) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hinv_sqrt_pi (by positivity))
              hH hH_nn (by positivity)
        _ = (5643 / 10000 : ℝ) * ((√(n : ℝ) * √(n : ℝ)) / 3 + (259 / 100 : ℝ) * √(n : ℝ)) := by
            ring
        _ = (5643 / 10000 : ℝ) * ((n : ℝ) / 3 + (259 / 100 : ℝ) * √(n : ℝ)) := by
            rw [Real.mul_self_sqrt hn_pos.le]
        _ ≤ (5643 / 10000 : ℝ) * ((n : ℝ) / 3 + (259 / 100 : ℝ) * ((n : ℝ) / 14 + 7 / 2)) := by
            gcongr
    have hn_r : (42 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn42
    linarith
  · by_cases hn36 : 36 ≤ n
    · have h1 := hypergeomExpHDNats_self_analytic (by omega : 2 ≤ n)
      have hexp_ub : Real.exp (1 / (6 * (n : ℝ)) - 1 / (24 * (n : ℝ) + 1)) ≤ 1005 / 1000 := by
        have harg_le : 1 / (6 * (n : ℝ)) - 1 / (24 * (n : ℝ) + 1) ≤ 1 / 216 := by
          have : 1 / (6 * (n : ℝ)) ≤ 1 / 216 := by
            refine div_le_div_of_nonneg_left zero_le_one (by norm_num) ?_
            exact_mod_cast (by omega : 216 ≤ 6 * n)
          linarith [show (0 : ℝ) ≤ 1 / (24 * (n : ℝ) + 1) by positivity]
        have harg_nn : 0 ≤ 1 / (6 * (n : ℝ)) - 1 / (24 * (n : ℝ) + 1) := by
          have hle : 6 * (n : ℝ) ≤ 24 * (n : ℝ) + 1 := by linarith
          linarith [div_le_div_of_nonneg_left zero_le_one (by positivity) hle]
        have h2 := exp_small_bound harg_nn (by linarith : _ ≤ (1 / 48 : ℝ))
        nlinarith
      have hsqrt_ub : √(n : ℝ) ≤ (n : ℝ) / 12 + 3 := by
        rw [Real.sqrt_le_left (by positivity)]
        have hsq_diff : ((n : ℝ) / 12 + 3) ^ 2 - (n : ℝ) = ((n : ℝ) / 12 - 3) ^ 2 := by ring
        nlinarith [sq_nonneg ((n : ℝ) / 12 - 3)]
      have hbd1 : √(Real.pi * (n : ℝ)) * Real.exp (1 / (6 * (n : ℝ)) - 1 / (24 * (n : ℝ) + 1)) ≤
          ((17725 / 10000 : ℝ) * ((n : ℝ) / 12 + 3)) * (1005 / 1000) := by
        rw [Real.sqrt_mul Real.pi_pos.le]
        exact mul_le_mul (mul_le_mul hsqrt_pi hsqrt_ub (by positivity) (by positivity))
          hexp_ub (by positivity) (by positivity)
      have hH_ub : (harmonic (n - 1) : ℝ) ≤ 4147 / 1000 + ((n : ℝ) - 36) / 36 := by
        have hsub := harmonic_sub_le (a := 35) (b := n - 1) (by omega)
        have h35 : ((harmonic 35 : ℚ) : ℝ) ≤ 4147 / 1000 := by
          have hq := Rat.cast_le (K := ℝ).2 harmonic_35_le
          push_cast at hq
          exact hq
        have hcast : (((n - 1 - 35 : ℕ) : ℝ) / ((35 + 1 : ℕ) : ℝ)) = ((n : ℝ) - 36) / 36 := by
          have hn1 : 36 ≤ n := hn36
          have hsub_eq : (n - 1 - 35 : ℕ) = n - 36 := by omega
          rw [hsub_eq, Nat.cast_sub hn1]
          push_cast
          ring
        linarith [hsub, h35, hcast]
      have hH_num : (harmonic (n - 1) : ℝ) ≤ 4147 / 1000 + (41 - 36 : ℝ) / 36 := by
        have hn_r : (n : ℝ) ≤ 41 := by exact_mod_cast (by omega : n ≤ 41)
        linarith
      have hH_nn : 0 ≤ (harmonic (n - 1) : ℝ) := Rat.cast_nonneg.2 (by
        rw [harmonic_eq_sum_Icc]
        exact Finset.sum_nonneg fun k _ ↦ by positivity)
      have hint1 : √((n : ℝ) / Real.pi) * (harmonic (n - 1) : ℝ) ≤
          ((5643 / 10000 : ℝ) * ((n : ℝ) / 12 + 3)) * (4147 / 1000 + (41 - 36 : ℝ) / 36) := by
        rw [Real.sqrt_div hn_pos.le, div_eq_mul_inv]
        have hfac : √(n : ℝ) * (√Real.pi)⁻¹ ≤ (5643 / 10000 : ℝ) * ((n : ℝ) / 12 + 3) := by
          rw [mul_comm]
          exact mul_le_mul hinv_sqrt_pi hsqrt_ub (by positivity) (by positivity)
        exact mul_le_mul hfac hH_num hH_nn (by positivity)
      have hn_r1 : (36 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn36
      have hn_r2 : (n : ℝ) ≤ 41 := by exact_mod_cast (by omega : n ≤ 41)
      linarith
    · have h1 := hypergeomExpHDNats_self_refined hn33
      have hexp_ub : Real.exp (1 / (6 * (n : ℝ)) - 1 / (24 * (n : ℝ) + 1)) ≤ 10040 / 10000 := by
        have harg_le : 1 / (6 * (n : ℝ)) - 1 / (24 * (n : ℝ) + 1) ≤ 1 / 198 - 1 / 841 := by
          have h_a : 1 / (6 * (n : ℝ)) ≤ 1 / 198 := by
            refine div_le_div_of_nonneg_left zero_le_one (by norm_num) ?_
            exact_mod_cast (by omega : 198 ≤ 6 * n)
          have h_b : 1 / 841 ≤ 1 / (24 * (n : ℝ) + 1) := by
            refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
            exact_mod_cast (by omega : 24 * n + 1 ≤ 841)
          linarith
        have harg_nn : 0 ≤ 1 / (6 * (n : ℝ)) - 1 / (24 * (n : ℝ) + 1) := by
          have hle : 6 * (n : ℝ) ≤ 24 * (n : ℝ) + 1 := by linarith
          linarith [div_le_div_of_nonneg_left zero_le_one (by positivity) hle]
        have h2 := exp_small_bound harg_nn (by linarith : _ ≤ (1 / 48 : ℝ))
        nlinarith
      have hsqrt_ub : √(n : ℝ) ≤ 2 * (n : ℝ) / 23 + 23 / 8 := by
        rw [Real.sqrt_le_left (by positivity)]
        have hsq_diff : (2 * (n : ℝ) / 23 + 23 / 8) ^ 2 - (n : ℝ) =
            (2 * (n : ℝ) / 23 - 23 / 8) ^ 2 := by ring
        nlinarith [sq_nonneg (2 * (n : ℝ) / 23 - 23 / 8)]
      have hbd1 : √(Real.pi * (n : ℝ)) * Real.exp (1 / (6 * (n : ℝ)) - 1 / (24 * (n : ℝ) + 1)) ≤
          ((17725 / 10000 : ℝ) * (2 * (n : ℝ) / 23 + 23 / 8)) * (10040 / 10000) := by
        rw [Real.sqrt_mul Real.pi_pos.le]
        exact mul_le_mul (mul_le_mul hsqrt_pi hsqrt_ub (by positivity) (by positivity))
          hexp_ub (by positivity) (by positivity)
      have hH_ub : (harmonic (n - 1) : ℝ) - (robbinsSavingQ : ℝ) ≤
          40585 / 10000 + ((n : ℝ) - 33) / 33 - 1976 / 10000 := by
        have hsub := harmonic_sub_le (a := 32) (b := n - 1) (by omega)
        have h32 : ((harmonic 32 : ℚ) : ℝ) ≤ 40585 / 10000 := by
          have hq := Rat.cast_le (K := ℝ).2 harmonic_32_le
          push_cast at hq
          exact hq
        have hsav : (1976 / 10000 : ℝ) ≤ ((robbinsSavingQ : ℚ) : ℝ) := by
          have hq := Rat.cast_le (K := ℝ).2 robbinsSavingQ_gt
          push_cast at hq
          exact hq
        have hcast : (((n - 1 - 32 : ℕ) : ℝ) / ((32 + 1 : ℕ) : ℝ)) = ((n : ℝ) - 33) / 33 := by
          have hsub_eq : (n - 1 - 32 : ℕ) = n - 33 := by omega
          rw [hsub_eq, Nat.cast_sub hn33]
          push_cast
          ring
        linarith [hsub, h32, hsav, hcast]
      have hint_nn : 0 ≤ (harmonic (n - 1) : ℝ) - (robbinsSavingQ : ℝ) := by
        have h1_rat : (1 : ℚ) ≤ harmonic (n - 1) := by
          rw [harmonic_eq_sum_Icc]
          have hmem : 1 ∈ Finset.Icc 1 (n - 1) := by rw [Finset.mem_Icc]; omega
          have hnonneg : ∀ k ∈ Finset.Icc 1 (n - 1), (0 : ℚ) ≤ (k : ℚ)⁻¹ := fun k _ ↦ by positivity
          simpa using Finset.single_le_sum hnonneg hmem
        have h1_r : (1 : ℝ) ≤ (harmonic (n - 1) : ℝ) := by
          have hq := Rat.cast_le (K := ℝ).2 h1_rat
          push_cast at hq
          exact hq
        have hsav_le : ((robbinsSavingQ : ℚ) : ℝ) ≤ 1 := by
          have hq := Rat.cast_le (K := ℝ).2 robbinsSavingQ_le_one
          push_cast at hq
          exact hq
        linarith
      have hint1 : √((n : ℝ) / Real.pi) * ((harmonic (n - 1) : ℝ) - (robbinsSavingQ : ℝ)) ≤
          ((5643 / 10000 : ℝ) * (2 * (n : ℝ) / 23 + 23 / 8)) *
            (40585 / 10000 + ((n : ℝ) - 33) / 33 - 1976 / 10000) := by
        rw [Real.sqrt_div hn_pos.le, div_eq_mul_inv]
        have hfac : √(n : ℝ) * (√Real.pi)⁻¹ ≤
            (5643 / 10000 : ℝ) * (2 * (n : ℝ) / 23 + 23 / 8) := by
          rw [mul_comm]
          exact mul_le_mul hinv_sqrt_pi hsqrt_ub (by positivity) (by positivity)
        exact mul_le_mul hfac hH_ub hint_nn (by positivity)
      have hquad :
          2 * (((17725 / 10000 : ℝ) * (2 * (n : ℝ) / 23 + 23 / 8)) * (10040 / 10000)) +
            ((5643 / 10000 : ℝ) * (2 * (n : ℝ) / 23 + 23 / 8)) *
              (40585 / 10000 + ((n : ℝ) - 33) / 33 - 1976 / 10000) ≤ (n : ℝ) := by
        have hn_r1 : (33 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn33
        have hn_r2 : (n : ℝ) ≤ 35 := by exact_mod_cast (by omega : n ≤ 35)
        nlinarith [mul_nonneg (sub_nonneg.2 hn_r1) (sub_nonneg.2 hn_r2)]
      linarith

/-! ### Section 4: Sharp polynomial upper bounds for all $V \le 2 n$ -/

private lemma hypergeomExpHDNats_le_of_le_self {n V : ℕ} {B : ℝ} (hV : V ≤ 2 * n)
    (h_center : hypergeomExpHDNats n n ≤ B)
    (h_lt : ∀ {V' : ℕ}, 1 ≤ V' → V' ≤ n - 1 → hypergeomExpHDNats n V' ≤ B)
    (h_one : 1 ≤ B) :
    hypergeomExpHDNats n V ≤ B := by
  by_cases hV0 : V = 0
  · subst hV0; simpa using h_one
  · by_cases hV2n : V = 2 * n
    · subst hV2n; simpa using h_one
    · rcases lt_trichotomy V n with hlt | rfl | hgt
      · exact h_lt (Nat.pos_of_ne_zero hV0) (Nat.le_pred_of_lt hlt)
      · exact h_center
      · rw [← hypergeomExpHDNats_two_mul_sub hV]
        exact h_lt (by omega) (by omega)

private lemma hypergeomExpHDNats_lt_linear {n V' : ℕ} (hV1 : 1 ≤ V') (hVn : V' ≤ n - 1)
    {a b B : ℝ} (hrad : 2 * ((n : ℝ) + 1) / (31415 / 10000) ≤ (a * (n : ℝ) + b) ^ 2)
    (hlin_nn : 0 ≤ a * (n : ℝ) + b)
    (hB : 2 * (a * (n : ℝ) + b) + (6367 / 10000 : ℝ) * (n : ℝ) ≤ B) :
    hypergeomExpHDNats n V' ≤ B := by
  have h1 := hypergeomExpHDNats_lt_bound hV1 hVn
  have hpi_lb : (31415 / 10000 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d4]
  have hrad_le : √(2 * ((n : ℝ) + 1) / Real.pi) ≤ a * (n : ℝ) + b := by
    rw [Real.sqrt_le_left hlin_nn]
    exact (div_le_div_of_nonneg_left (by positivity) (by norm_num) hpi_lb).trans hrad
  have h2pi : 2 / Real.pi ≤ 6367 / 10000 := by
    rw [div_le_iff₀ Real.pi_pos]
    nlinarith [Real.pi_gt_d4]
  have h2n_le : (2 / Real.pi) * (n : ℝ) ≤ (6367 / 10000 : ℝ) * (n : ℝ) :=
    mul_le_mul_of_nonneg_right h2pi (by positivity)
  linarith

/-- **Sharp bound for $n \ge 7$ (two-sided)**: `hypergeomExpHDNats n V ≤ 2 * n - 1` for all
$n \ge 7$ and $V \le 2 n$. -/
theorem hypergeomExpHDNats_le_two_mul_sub_one {n V : ℕ} (hn : 7 ≤ n) (hV : V ≤ 2 * n) :
    hypergeomExpHDNats n V ≤ 2 * (n : ℝ) - 1 := by
  have hn_r : (7 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn
  refine hypergeomExpHDNats_le_of_le_self hV (hypergeomExpHDNats_self_le_two_mul_sub_one hn)
    (fun {V'} hV1 hVn ↦ hypergeomExpHDNats_lt_linear hV1 hVn (a := 8 / 60) (b := 14 / 10)
      (by nlinarith [sq_nonneg ((n : ℝ) - 6)]) (by linarith) (by linarith)) (by linarith)

/-- **One-sided bound for $n \ge 7$**: `hypergeomExpHDNatsPos n V ≤ n` for every $n \ge 7$ and
$V \le 2 n$. -/
theorem hypergeomExpHDNatsPos_le_nat {n V : ℕ} (hn : 7 ≤ n) (hV : V ≤ 2 * n) :
    hypergeomExpHDNatsPos n V ≤ (n : ℝ) := by
  rw [hypergeomExpHDNatsPos_eq_add_one_div_two hV]
  linarith [hypergeomExpHDNats_le_two_mul_sub_one hn hV]

/-- **Sharp bound for $n \ge 6$ (two-sided)**: `hypergeomExpHDNats n V ≤ 2 * n` for every
$n \ge 6$ and $V \le 2 n$. -/
theorem hypergeomExpHDNats_le_two_mul {n V : ℕ} (hn : 6 ≤ n) (hV : V ≤ 2 * n) :
    hypergeomExpHDNats n V ≤ 2 * (n : ℝ) := by
  by_cases hn7 : 7 ≤ n
  · linarith [hypergeomExpHDNats_le_two_mul_sub_one hn7 hV]
  · have hn6 : n = 6 := by omega
    subst hn6
    refine hypergeomExpHDNats_le_of_le_self hV ?_ (fun {V'} hV1 hVn ↦ ?_) (by norm_num)
    · rw [hypergeomExpHDNats_self_eq_rat (by decide)]
      exact_mod_cast exactCenterMomentQ_six_le
    · exact hypergeomExpHDNats_lt_linear hV1 hVn (a := 0) (b := 23 / 10)
        (by norm_num) (by norm_num) (by norm_num)

/-- **Universal bound for all $n \ge 1$ (two-sided)**: `hypergeomExpHDNats n V ≤ 2 * n + 2` for
every $n \ge 1$ and $V \le 2 n$. -/
theorem hypergeomExpHDNats_le_two_mul_add_two {n V : ℕ} (hn : 1 ≤ n) (hV : V ≤ 2 * n) :
    hypergeomExpHDNats n V ≤ 2 * (n : ℝ) + 2 := by
  by_cases hn6 : 6 ≤ n
  · linarith [hypergeomExpHDNats_le_two_mul hn6 hV]
  · have hn_le5 : n ≤ 5 := by omega
    have hn_r : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
    refine hypergeomExpHDNats_le_of_le_self hV ?_ (fun {V'} hV1 hVn ↦
      hypergeomExpHDNats_lt_linear hV1 hVn (a := 1 / 5) (b := 11 / 10)
        (by nlinarith [sq_nonneg ((n : ℝ) - 1)]) (by linarith) (by linarith)) (by linarith)
    rw [hypergeomExpHDNats_self_eq_rat hn]
    exact_mod_cast exactCenterMomentQ_le_two_mul_add_two n (Finset.mem_Icc.2 ⟨hn, hn_le5⟩)

/-- **Full two-sided $n$-bound for $n \ge 33$**: `hypergeomExpHDNats n V ≤ n` for every $n \ge 33$
and $V \le 2 n$. -/
theorem hypergeomExpHDNats_le_nat {n V : ℕ} (hn : 33 ≤ n) (hV : V ≤ 2 * n) :
    hypergeomExpHDNats n V ≤ (n : ℝ) := by
  have hn_r : (33 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn
  refine hypergeomExpHDNats_le_of_le_self hV (hypergeomExpHDNats_self_le_nat hn)
    (fun {V'} hV1 hVn ↦ hypergeomExpHDNats_lt_linear hV1 hVn (a := 8 / 120) (b := 248 / 100)
      (by nlinarith [sq_nonneg ((n : ℝ) - 33)]) (by linarith) (by linarith)) (by linarith)

end Papers.arxiv_2402_03254

end
