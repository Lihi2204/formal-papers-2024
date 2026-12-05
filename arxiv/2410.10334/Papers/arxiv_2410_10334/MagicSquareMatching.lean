module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Souvik Ray, "Component Spectrum of Large
   Sparse Uniformly Random Magical Squares", arXiv:2410.10334, https://arxiv.org/abs/2410.10334v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2410_10334.MagicSquareDefectSum

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Pure Matching Sum Asymptotic for the Configuration Model of Magical Squares

Formalizes the $O(1/n)$ asymptotic evaluation of `matchingSum n r` from the configuration-model
expansion of `MagicSquare.magicSquareCount n r` ($H(n, r)$) backing Equation `\label{asymp}` in
Section 1 of Souvik Ray, *Component Spectrum of Large Sparse Uniformly Random Magical Squares*
(`arXiv:2410.10334v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `MagicSquare.matchingSum_asymptotic`:
  `∃ C > 0, ∀ n ≥ 1, |matchingSum n r - Real.exp (((r : ℝ) - 1) ^ 2 / 2)| ≤ C / n` for `2 ≤ r`.

## Source correspondence

Source file: `main.tex` (`arXiv:2410.10334v1`, Section 1):

* Equation `\label{asymp}` (pure matching sum contribution):
  `MagicSquare.matchingSum_asymptotic`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Nat

namespace Papers.arxiv_2410_10334.MagicSquare

/-! ### Pure Matching Sum Asymptotic -/

section MatchingAsymptotic

private lemma real_exp_sub_sum_le {a : ℝ} (ha : 0 ≤ a) {M : ℕ} (hM : 2 * a ≤ (M : ℝ) + 1) :
    |Real.exp a - ∑ k ∈ Finset.range M, a ^ k / (k ! : ℝ)| ≤ 2 * (a ^ M / (M ! : ℝ)) := by
  have hnorm : ‖(a : ℂ)‖ / (M.succ : ℝ) ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg ha, div_le_div_iff₀ (Nat.cast_pos.mpr
      (Nat.succ_pos M)) zero_lt_two]
    push_cast; linarith
  have h := Complex.exp_bound' hnorm
  have hnorm_eq : ‖Complex.exp (a : ℂ) - ∑ k ∈ Finset.range M, (a : ℂ) ^ k / (k ! : ℂ)‖ =
      |Real.exp a - ∑ k ∈ Finset.range M, a ^ k / (k ! : ℝ)| := by
    have heq : Complex.exp (a : ℂ) - ∑ k ∈ Finset.range M, (a : ℂ) ^ k / (k ! : ℂ) =
        ((Real.exp a - ∑ k ∈ Finset.range M, a ^ k / (k ! : ℝ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_exp, Complex.ofReal_sum]; simp
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq] at h
  exact h.trans_eq (by rw [Complex.norm_real, Real.norm_of_nonneg ha, mul_comm])

private lemma prod_sub_one_le {k : ℕ} {b : ℕ → ℝ} {δ : ℝ}
    (hb0 : ∀ j < k, 0 ≤ b j) (hb2 : ∀ j < k, b j ≤ 2) (hbd : ∀ j < k, |b j - 1| ≤ δ) :
    |∏ j ∈ Finset.range k, b j - 1| ≤ ((2 : ℝ) ^ k - 1) * δ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ihk := ih (fun j hj ↦ hb0 j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hb2 j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hbd j (Nat.lt_succ_of_lt hj))
    have hbk0 := hb0 k (Nat.lt_succ_self k)
    have hbk2 := hb2 k (Nat.lt_succ_self k)
    have hbkd := hbd k (Nat.lt_succ_self k)
    calc |∏ j ∈ Finset.range (k + 1), b j - 1|
        ≤ |b k * (∏ j ∈ Finset.range k, b j - 1)| + |b k - 1| := by
          rw [show ∏ j ∈ Finset.range (k + 1), b j - 1 =
            b k * (∏ j ∈ Finset.range k, b j - 1) + (b k - 1) by rw [Finset.prod_range_succ]; ring]
          exact abs_add_le _ _
      _ = b k * |∏ j ∈ Finset.range k, b j - 1| + |b k - 1| := by rw [abs_mul, abs_of_nonneg hbk0]
      _ ≤ 2 * (((2 : ℝ) ^ k - 1) * δ) + δ := by gcongr
      _ = ((2 : ℝ) ^ (k + 1) - 1) * δ := by rw [pow_succ]; ring

private lemma sum_nat_mul_pow_div_factorial_le (x : ℝ) (hx : 0 ≤ x) (N : ℕ) :
    ∑ k ∈ Finset.range N, (k : ℝ) * (x ^ k / (k ! : ℝ)) ≤ x * Real.exp x := by
  cases N with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
  | succ m =>
    have h0 : ∑ k ∈ Finset.range (m + 1), (k : ℝ) * (x ^ k / (k ! : ℝ)) =
        ∑ k ∈ Finset.range m, x * (x ^ k / (k ! : ℝ)) := by
      rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
      have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
      have hkfac : ((k ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      push_cast; field_simp [hk1, hkfac]
    rw [h0, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hx m) hx

private lemma descFactorial_ratio_eq_prod {n r k : ℕ} (hk : k ≤ n) :
    ((n.descFactorial k : ℝ) ^ 2 * (r : ℝ) ^ (2 * k)) /
      (((n * r).descFactorial (2 * k) : ℕ) : ℝ) =
      ∏ j ∈ Finset.range k, (((n - j : ℕ) : ℝ) ^ 2 * (r : ℝ) ^ 2) /
        (((n * r - 2 * j : ℕ) : ℝ) * ((n * r - 2 * j - 1 : ℕ) : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hnum : ((n.descFactorial (k + 1) : ℝ) ^ 2 * (r : ℝ) ^ (2 * (k + 1))) =
        ((n.descFactorial k : ℝ) ^ 2 * (r : ℝ) ^ (2 * k)) *
          (((n - k : ℕ) : ℝ) ^ 2 * (r : ℝ) ^ 2) := by
      rw [Nat.descFactorial_succ, mul_comm (n - k) _, Nat.cast_mul, mul_pow,
        show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring
    have hden : (((n * r).descFactorial (2 * (k + 1)) : ℕ) : ℝ) =
        (((n * r).descFactorial (2 * k) : ℕ) : ℝ) *
          (((n * r - 2 * k : ℕ) : ℝ) * ((n * r - 2 * k - 1 : ℕ) : ℝ)) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.descFactorial_succ,
        Nat.descFactorial_succ, show n * r - (2 * k + 1) = n * r - 2 * k - 1 by omega]
      push_cast; ring
    rw [hnum, hden, ← div_mul_div_comm, ih (Nat.le_of_succ_le hk), Finset.prod_range_succ]

private lemma matching_step_le_two {n r j : ℕ} (hr : 2 ≤ r) (hj : j < n) :
    (((n - j : ℕ) : ℝ) ^ 2 * (r : ℝ) ^ 2) /
      (((n * r - 2 * j : ℕ) : ℝ) * ((n * r - 2 * j - 1 : ℕ) : ℝ)) ≤ 2 := by
  have hjn : j ≤ n := hj.le; have hnj1 : 1 ≤ n - j := by omega
  have h2jnr : 2 * j ≤ n * r := by nlinarith
  have h1 : (n - j) * r ≤ n * r - 2 * j := by zify [hjn, h2jnr]; nlinarith
  have h2 : (n - j) * r - 1 ≤ n * r - 2 * j - 1 := Nat.sub_le_sub_right h1 1
  have h2le : 2 ≤ (n - j) * r := by nlinarith
  have h3 : (n - j) * r ≤ 2 * ((n - j) * r - 1) := by omega
  have hnat : ((n - j) * r) ^ 2 ≤ 2 * (n * r - 2 * j) * (n * r - 2 * j - 1) := by
    calc ((n - j) * r) ^ 2 = ((n - j) * r) * ((n - j) * r) := sq _
      _ ≤ (n - j) * r * (2 * ((n - j) * r - 1)) := Nat.mul_le_mul_left _ h3
      _ = 2 * ((n - j) * r) * ((n - j) * r - 1) := by ring
      _ ≤ 2 * (n * r - 2 * j) * (n * r - 2 * j - 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) h2
  have hpos_d : (0 : ℝ) < ((n * r - 2 * j : ℕ) : ℝ) * ((n * r - 2 * j - 1 : ℕ) : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  rw [div_le_iff₀ hpos_d]
  have hrc : ((n - j : ℕ) : ℝ) ^ 2 * (r : ℝ) ^ 2 ≤
      2 * (((n * r - 2 * j : ℕ) : ℝ) * ((n * r - 2 * j - 1 : ℕ) : ℝ)) := by
    exact_mod_cast (by simpa [mul_pow, mul_assoc] using hnat)
  linarith

/-- **Pure matching sum asymptotic**: for `2 ≤ r`, there exists `C > 0` such that
`|matchingSum n r - exp ((r - 1)^2 / 2)| ≤ C / n` for all `n ≥ 1`. -/
theorem matchingSum_asymptotic {r : ℕ} (hr : 2 ≤ r) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      |matchingSum n r - Real.exp (((r : ℝ) - 1) ^ 2 / 2)| ≤ C / (n : ℝ) := by
  let a : ℝ := ((r : ℝ) - 1) ^ 2 / 2
  have ha : 0 ≤ a := div_nonneg (sq_nonneg _) zero_le_two
  let C_main : ℝ := (4 * (r : ℝ) ^ 2 + 2) * (2 * a) * Real.exp (2 * a)
  let C_tail : ℝ := 4 * a * Real.exp (2 * a) + 4 * a * Real.exp a
  let M₀ : ℕ := Nat.ceil (4 * a) + 2
  let C_fin : ℝ := ∑ n' ∈ Finset.range M₀, (n' : ℝ) * |matchingSum n' r - Real.exp a|
  refine ⟨max 1 (max (C_main + C_tail) C_fin), by positivity, fun n hn ↦ ?_⟩
  by_cases hnM : M₀ ≤ n
  · let M : ℕ := n / 2 + 1
    have hMn : M ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let f : ℕ → ℝ := fun k ↦
      ((n.descFactorial k : ℝ) ^ 2 * (r : ℝ) ^ (2 * k)) / (((n * r).descFactorial (2 * k) : ℕ) : ℝ)
    have hf_sub : ∀ k ∈ Finset.range M,
        |f k - 1| ≤ (2 : ℝ) ^ k * ((4 * (r : ℝ) ^ 2 + 2) * (k : ℝ) / (n : ℝ)) := fun k hk ↦ by
      have hk_lt : k < M := Finset.mem_range.mp hk; have hk_le : k ≤ n := by omega
      let b : ℕ → ℝ := fun j ↦ (((n - j : ℕ) : ℝ) ^ 2 * (r : ℝ) ^ 2) /
        (((n * r - 2 * j : ℕ) : ℝ) * ((n * r - 2 * j - 1 : ℕ) : ℝ))
      have hbd : ∀ j < k, |b j - 1| ≤ (4 * (r : ℝ) ^ 2 + 2) * (k : ℝ) / (n : ℝ) := fun j hj ↦ by
        have h2j : 2 * j + 2 ≤ n := by omega
        have hnr_ge : n + 2 * j + 2 ≤ n * r := by nlinarith
        have hden_ge : (n : ℝ) ^ 2 ≤ ((n * r - 2 * j : ℕ) : ℝ) * ((n * r - 2 * j - 1 : ℕ) : ℝ) := by
          have hn1 : (n : ℝ) ≤ ((n * r - 2 * j : ℕ) : ℝ) := by
            exact_mod_cast (by omega : n ≤ n * r - 2 * j)
          have hn2 : (n : ℝ) ≤ ((n * r - 2 * j - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : n ≤ n * r - 2 * j - 1)
          simpa [sq] using mul_le_mul hn1 hn2 (Nat.cast_nonneg n) (by positivity)
        have hden_pos : (0 : ℝ) < ((n * r - 2 * j : ℕ) : ℝ) * ((n * r - 2 * j - 1 : ℕ) : ℝ) :=
          lt_of_lt_of_le (sq_pos_of_pos hn_pos) hden_ge
        have hcast_nj : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := Nat.cast_sub (by omega)
        have hcast_nr1 : ((n * r - 2 * j : ℕ) : ℝ) = (n : ℝ) * r - 2 * j := by
          rw [Nat.cast_sub (by omega)]; push_cast; rfl
        have hcast_nr2 : ((n * r - 2 * j - 1 : ℕ) : ℝ) = (n : ℝ) * r - 2 * j - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n * r - 2 * j), hcast_nr1]; push_cast; rfl
        have hnum_id : (((n - j : ℕ) : ℝ) ^ 2 * (r : ℝ) ^ 2) -
            ((n * r - 2 * j : ℕ) : ℝ) * ((n * r - 2 * j - 1 : ℕ) : ℝ) =
            (n : ℝ) * r + 2 * (n : ℝ) * j * r * (2 - r) + (j : ℝ) ^ 2 * (r ^ 2 - 4) - 2 * j := by
          rw [hcast_nj, hcast_nr1, hcast_nr2]; ring
        have hj_le : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj.le
        have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_le
        have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        have hnum_abs : |(((n - j : ℕ) : ℝ) ^ 2 * (r : ℝ) ^ 2) -
            ((n * r - 2 * j : ℕ) : ℝ) * ((n * r - 2 * j - 1 : ℕ) : ℝ)| ≤
            (4 * (r : ℝ) ^ 2 + 2) * (k : ℝ) * (n : ℝ) := by
          rw [hnum_id, sub_eq_add_neg]
          have hA : |(n : ℝ) * r| ≤ (r : ℝ) ^ 2 * (k : ℝ) * (n : ℝ) := by
            rw [abs_of_nonneg (by positivity)]
            have hr2 : (r : ℝ) ≤ (r : ℝ) ^ 2 * (k : ℝ) := by nlinarith
            nlinarith
          have hB : |2 * (n : ℝ) * j * r * (2 - r)| ≤ 2 * (r : ℝ) ^ 2 * (k : ℝ) * (n : ℝ) := by
            have hle : |2 - (r : ℝ)| ≤ r := by rw [abs_of_nonpos (by linarith)]; linarith
            rw [abs_mul, abs_of_nonneg (by positivity)]
            refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans ?_
            calc 2 * (n : ℝ) * (j : ℝ) * (r : ℝ) * (r : ℝ)
                = 2 * (r : ℝ) ^ 2 * (j : ℝ) * (n : ℝ) := by ring
              _ ≤ 2 * (r : ℝ) ^ 2 * (k : ℝ) * (n : ℝ) := by gcongr
          have hC : |(j : ℝ) ^ 2 * ((r : ℝ) ^ 2 - 4)| ≤ (r : ℝ) ^ 2 * (k : ℝ) * (n : ℝ) := by
            have hle : |(r : ℝ) ^ 2 - 4| ≤ (r : ℝ) ^ 2 := by
              rw [abs_of_nonneg (by nlinarith)]; nlinarith
            have hj2 : (j : ℝ) ^ 2 ≤ (k : ℝ) * (n : ℝ) := by
              rw [sq]; exact mul_le_mul hj_le (hj_le.trans hk_le_n) (by positivity) (by positivity)
            rw [abs_mul, abs_of_nonneg (by positivity)]
            exact (mul_le_mul hj2 hle (abs_nonneg _) (by positivity)).trans_eq (by ring)
          have hD : |-(2 * (j : ℝ))| ≤ 2 * (k : ℝ) * (n : ℝ) := by
            rw [abs_neg, abs_of_nonneg (by positivity)]
            nlinarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
          have ht1 := abs_add_le ((n : ℝ) * r + 2 * (n : ℝ) * j * r * (2 - r) +
            (j : ℝ) ^ 2 * ((r : ℝ) ^ 2 - 4)) (-(2 * (j : ℝ)))
          have ht2 := abs_add_le ((n : ℝ) * r + 2 * (n : ℝ) * j * r * (2 - r))
            ((j : ℝ) ^ 2 * ((r : ℝ) ^ 2 - 4))
          have ht3 := abs_add_le ((n : ℝ) * r) (2 * (n : ℝ) * j * r * (2 - r))
          linarith
        rw [div_sub_one hden_pos.ne', abs_div, abs_of_pos hden_pos]
        exact (div_le_div₀ (by positivity) hnum_abs (sq_pos_of_pos hn_pos) hden_ge).trans_eq
          (by rw [sq]; field_simp [hn_pos.ne'])
      have hprod := prod_sub_one_le (k := k) (b := b) (fun _ _ ↦ by positivity)
        (fun j hj ↦ matching_step_le_two hr (by omega)) hbd
      rw [← descFactorial_ratio_eq_prod hk_le] at hprod
      refine hprod.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have hsplit_match : matchingSum n r =
        (∑ k ∈ Finset.range M, a ^ k / (k ! : ℝ) * f k) +
          ∑ k ∈ Finset.Ico M (n + 1), a ^ k / (k ! : ℝ) * f k := by
      rw [matchingSum_def, ← Finset.sum_range_add_sum_Ico _ (Nat.le_succ_of_le hMn)]
    have hmain_err : |∑ k ∈ Finset.range M, a ^ k / (k ! : ℝ) * f k -
        ∑ k ∈ Finset.range M, a ^ k / (k ! : ℝ)| ≤ C_main / (n : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      calc |∑ k ∈ Finset.range M, (a ^ k / (k ! : ℝ) * f k - a ^ k / (k ! : ℝ))|
          ≤ ∑ k ∈ Finset.range M, (a ^ k / (k ! : ℝ)) * |f k - 1| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
            rw [← mul_sub_one, abs_mul, abs_of_nonneg (by positivity)]
        _ ≤ ∑ k ∈ Finset.range M, (a ^ k / (k ! : ℝ)) *
              ((2 : ℝ) ^ k * ((4 * (r : ℝ) ^ 2 + 2) * (k : ℝ) / (n : ℝ))) :=
            Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hf_sub k hk) (by positivity)
        _ = ((4 * (r : ℝ) ^ 2 + 2) / (n : ℝ)) *
              ∑ k ∈ Finset.range M, (k : ℝ) * ((2 * a) ^ k / (k ! : ℝ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow]; ring
        _ ≤ C_main / (n : ℝ) := by
            dsimp only [C_main]
            have := mul_le_mul_of_nonneg_left
              (sum_nat_mul_pow_div_factorial_le (2 * a) (by positivity) M)
              (by positivity : 0 ≤ (4 * (r : ℝ) ^ 2 + 2) / (n : ℝ))
            linarith [show ((4 * (r : ℝ) ^ 2 + 2) / (n : ℝ)) * ((2 * a) * Real.exp (2 * a)) =
              (4 * (r : ℝ) ^ 2 + 2) * (2 * a) * Real.exp (2 * a) / (n : ℝ) by ring]
    have htail_match : |∑ k ∈ Finset.Ico M (n + 1), a ^ k / (k ! : ℝ) * f k| ≤
        4 * a * Real.exp (2 * a) / (n : ℝ) := by
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
      calc ∑ k ∈ Finset.Ico M (n + 1), a ^ k / (k ! : ℝ) * f k
          ≤ ∑ k ∈ Finset.Ico M (n + 1), (2 * (k : ℝ) / (n : ℝ)) * ((2 * a) ^ k / (k ! : ℝ)) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hkM := (Finset.mem_Ico.mp hk).1
            have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2
            have h1_le : 1 ≤ 2 * (k : ℝ) / (n : ℝ) := by
              rw [le_div_iff₀ hn_pos, one_mul]; exact_mod_cast (by omega : n ≤ 2 * k)
            have hfk : f k ≤ (2 : ℝ) ^ k := by
              dsimp only [f]; rw [descFactorial_ratio_eq_prod hkn]
              exact (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hj ↦
                matching_step_le_two hr (by have := Finset.mem_range.mp hj; omega)).trans_eq
                (by simp)
            calc a ^ k / (k ! : ℝ) * f k ≤ (2 * a) ^ k / (k ! : ℝ) := by
                  rw [mul_pow, show (2 : ℝ) ^ k * a ^ k / (k ! : ℝ) =
                    a ^ k / (k ! : ℝ) * (2 : ℝ) ^ k by ring]; gcongr
              _ ≤ (2 * (k : ℝ) / (n : ℝ)) * ((2 * a) ^ k / (k ! : ℝ)) :=
                  le_mul_of_one_le_left (by positivity) h1_le
        _ ≤ ∑ k ∈ Finset.range (n + 1), (2 * (k : ℝ) / (n : ℝ)) * ((2 * a) ^ k / (k ! : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_range.mpr
              (Finset.mem_Ico.mp hk).2) (fun _ _ _ ↦ by positivity)
        _ = (2 / (n : ℝ)) * ∑ k ∈ Finset.range (n + 1), (k : ℝ) * ((2 * a) ^ k / (k ! : ℝ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ ≤ 4 * a * Real.exp (2 * a) / (n : ℝ) := by
            have := mul_le_mul_of_nonneg_left
              (sum_nat_mul_pow_div_factorial_le (2 * a) (by positivity) (n + 1))
              (by positivity : 0 ≤ 2 / (n : ℝ))
            linarith [show (2 / (n : ℝ)) * ((2 * a) * Real.exp (2 * a)) =
              4 * a * Real.exp (2 * a) / (n : ℝ) by ring]
    have htail_exp : |∑ k ∈ Finset.range M, a ^ k / (k ! : ℝ) - Real.exp a| ≤
        4 * a * Real.exp a / (n : ℝ) := by
      have h4a : 4 * a ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil (4 * a) ≤ n by omega))
      have h2M : (n : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * M)
      rw [abs_sub_comm]
      have hM_fac : (2 : ℝ) * (a ^ M / (M ! : ℝ)) =
          (2 * a / (M : ℝ)) * (a ^ (M - 1) / (((M - 1)! : ℕ) : ℝ)) := by
        have hMfac : M ! = M * (M - 1)! := (Nat.mul_factorial_pred (by omega)).symm
        have hMp : a ^ M = a * a ^ (M - 1) := by rw [← pow_succ', show M - 1 + 1 = M by omega]
        field_simp [Nat.cast_ne_zero.mpr (by omega : M ≠ 0),
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (M - 1))]
        rw [hMfac, hMp, Nat.cast_mul]; ring
      have hdiv : 2 * a / (M : ℝ) ≤ 4 * a / (n : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith
      have hexp1 : a ^ (M - 1) / (((M - 1)! : ℕ) : ℝ) ≤ Real.exp a :=
        (Finset.single_le_sum (f := fun j ↦ a ^ j / (j ! : ℝ)) (fun _ _ ↦ by positivity)
          (Finset.mem_range.mpr (Nat.lt_succ_self (M - 1)))).trans (Real.sum_le_exp_of_nonneg ha _)
      exact ((real_exp_sub_sum_le ha (by linarith)).trans_eq hM_fac).trans
        ((mul_le_mul hdiv hexp1 (by positivity) (by positivity)).trans_eq (by ring))
    have htri := abs_sub_le (matchingSum n r) (∑ k ∈ Finset.range M, a ^ k / (k ! : ℝ)) (Real.exp a)
    have h12 : |matchingSum n r - ∑ k ∈ Finset.range M, a ^ k / (k ! : ℝ)| ≤
        C_main / (n : ℝ) + 4 * a * Real.exp (2 * a) / (n : ℝ) := by
      rw [show matchingSum n r - ∑ k ∈ Finset.range M, a ^ k / (k ! : ℝ) =
        (∑ k ∈ Finset.range M, a ^ k / (k ! : ℝ) * f k -
          ∑ k ∈ Finset.range M, a ^ k / (k ! : ℝ)) +
          ∑ k ∈ Finset.Ico M (n + 1), a ^ k / (k ! : ℝ) * f k by rw [hsplit_match]; ring]
      exact (abs_add_le _ _).trans (add_le_add hmain_err htail_match)
    have hmax : (C_main + C_tail) / (n : ℝ) ≤ max 1 (max (C_main + C_tail) C_fin) / (n : ℝ) := by
      gcongr; exact le_trans (le_max_left _ _) (le_max_right _ _)
    dsimp only [C_tail] at hmax
    linarith [add_div C_main (4 * a * Real.exp (2 * a) + 4 * a * Real.exp a) (n : ℝ),
      add_div (4 * a * Real.exp (2 * a)) (4 * a * Real.exp a) (n : ℝ)]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hfin_le : (n : ℝ) * |matchingSum n r - Real.exp a| ≤ C_fin :=
      Finset.single_le_sum (f := fun n' : ℕ ↦ (n' : ℝ) * |matchingSum n' r - Real.exp a|)
        (fun n' _ ↦ mul_nonneg (Nat.cast_nonneg n') (abs_nonneg _))
        (Finset.mem_range.mpr (by omega))
    exact (div_le_div_of_nonneg_right (hfin_le.trans (le_trans (le_max_right _ _)
      (le_max_right _ _))) hn_pos.le).trans_eq' (mul_div_cancel_left₀ _ hn_pos.ne')

end MatchingAsymptotic

end Papers.arxiv_2410_10334.MagicSquare
