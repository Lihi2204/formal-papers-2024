module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chengchang Liu, Luo Luo, John C. S. Lui, "An Enhanced Levenberg--Marquardt Method via Gram
Reduction", arXiv:2412.08561 (v1), https://arxiv.org/abs/2412.08561. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive Sequence Inequalities for Gram-Reduced Levenberg--Marquardt

This module formalizes the scalar sequence inequalities used in the global and local convergence
analyses of the Gram-Reduced Levenberg--Marquardt (GRLM) method.

## Main declarations

- `Papers.arxiv_2412_08561.sum_cube_prefix_Ico_le`: cubic prefix-sum inequality on
  `Finset.Ico 1 m`.
- `Papers.arxiv_2412_08561.sum_cube_prefix_range_le`: 0-indexed cubic prefix-sum inequality on
  `Finset.range m`.
- `Papers.arxiv_2412_08561.superlinear_seq_bound_of_weights`: weighted conditional superlinear
  decay bound for periodic-snapshot recurrences with `c₁ / 4 + c₂ + c₃ / 4 ≤ 1`.
- `Papers.arxiv_2412_08561.superlinear_seq_bound`: superlinear decay bound for a nonnegative
  sequence satisfying the periodic-snapshot recurrence with snapshot count `t / m` in the exponent.
- `Papers.arxiv_2412_08561.superlinear_seq_bound_m_one`: specialization of
  `superlinear_seq_bound` to `m = 1`.
- `Papers.arxiv_2412_08561.superlinear_seq_bound_m_one_linear`: explicit geometric bound for
  `m = 1` with exponent `4 * (1 + t / 2)`.
- `Papers.arxiv_2412_08561.superlinear_seq_counterexample_pi_exp`: concrete positive sequence
  showing that placing `π(t) = m * (t / m)` instead of `t / m` in the exponent is false at `m = 2`,
  `t = 2`.
- `Papers.arxiv_2412_08561.superlinear_seq_counterexample_t_ge_one`: concrete positive sequence
  showing that requiring the recurrence only for `t ≥ 1` leaves `s 1` unconstrained and violates
  the bound at `t = 1`.

## Source correspondence

- `appendix.tex`, Appendix A:
  - Lemma 17: `sum_cube_prefix_Ico_le`, `sum_cube_prefix_range_le`.
  - Lemma 18: `superlinear_seq_bound`, `superlinear_seq_bound_m_one`,
    `superlinear_seq_counterexample_pi_exp`, `superlinear_seq_counterexample_t_ge_one`.
- `main.tex`, Remark 16:
  - `superlinear_seq_bound_m_one_linear`.

## Formalization notes

In `appendix.tex` (Lemma 18), the stated recurrence is
indexed by `t ≥ 1` (leaving `s 1` unconstrained relative to `s 0`) and writes `π(t) = m ⌊t / m⌋`
in the exponent `(1 + m / 2)^(π(t))` instead of the snapshot index `⌊t / m⌋`. Both discrepancies
are witnessed by `superlinear_seq_counterexample_t_ge_one` and
`superlinear_seq_counterexample_pi_exp`, while `superlinear_seq_bound` proves the sharp bound with
the recurrence for all `t : ℕ` and exponent `(1 + m / 2)^(t / m)`.
-/

public section

namespace Papers.arxiv_2412_08561

/-! ### Cubic Prefix-Sum Inequalities -/

/-- Power-mean inequality for cubes: `(∑ i ∈ s, f i) ^ 3 ≤ s.card ^ 2 * ∑ i ∈ s, f i ^ 3` for
nonnegative terms on a finite set. -/
private lemma sum_cube_le_card_sq_mul_sum_cube {ι : Type*} (s : Finset ι)
    (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i) ^ 3 ≤ (s.card : ℝ) ^ 2 * ∑ i ∈ s, f i ^ 3 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    have hx_nonneg : 0 ≤ f x := hf x (Finset.mem_insert_self x s)
    have hs_nonneg : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hih := ih hs_nonneg
    have hS_nonneg : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hs_nonneg
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.card_insert_of_notMem hx, Nat.cast_add,
      Nat.cast_one]
    set a := f x
    set S := ∑ i ∈ s, f i
    set T := ∑ i ∈ s, f i ^ 3
    set n : ℝ := (s.card : ℝ)
    by_cases hn : s.card = 0
    · have hs_empty : s = ∅ := Finset.card_eq_zero.mp hn
      subst hs_empty
      simp [S, T, n]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hsq_pos : 0 < n ^ 2 := sq_pos_of_pos hn_pos
      have hident :
          n ^ 2 * (n + 1) ^ 2 * a ^ 3 + (n + 1) ^ 2 * S ^ 3 - n ^ 2 * (a + S) ^ 3 =
            (n * a - S) ^ 2 * ((n ^ 2 + 2 * n) * a + (2 * n + 1) * S) := by ring
      have hfactor : 0 ≤ (n ^ 2 + 2 * n) * a + (2 * n + 1) * S := by positivity
      have hdiff : 0 ≤ n ^ 2 * (n + 1) ^ 2 * a ^ 3 + (n + 1) ^ 2 * S ^ 3 - n ^ 2 * (a + S) ^ 3 := by
        rw [hident]
        exact mul_nonneg (sq_nonneg _) hfactor
      have hstep : n ^ 2 * (a + S) ^ 3 ≤ n ^ 2 * ((n + 1) ^ 2 * (a ^ 3 + T)) := by
        nlinarith [hih, sq_nonneg (n + 1)]
      exact le_of_mul_le_mul_left hstep hsq_pos

/-- Elementary upper bound `∑ t ∈ Finset.range m, (t : ℝ) ^ 2 ≤ m ^ 3 / 3`. -/
private lemma sum_sq_range_le (m : ℕ) :
    ∑ t ∈ Finset.range m, (t : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 / 3 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]

/-- Cubic prefix-sum inequality on `Finset.Ico 1 m`: for any sequence `r : ℕ → ℝ` that is
nonnegative on `1 ≤ i < m`,
`∑_{t=1}^{m-1} (∑_{i=1}^t r_i)^3 ≤ (m^3 / 3) * ∑_{t=1}^{m-1} r_t^3`. -/
theorem sum_cube_prefix_Ico_le (m : ℕ) (r : ℕ → ℝ) (hr : ∀ i ∈ Finset.Ico 1 m, 0 ≤ r i) :
    ∑ t ∈ Finset.Ico 1 m, (∑ i ∈ Finset.Icc 1 t, r i) ^ 3 ≤
      (m : ℝ) ^ 3 / 3 * ∑ t ∈ Finset.Ico 1 m, r t ^ 3 := by
  have hterm : ∀ t ∈ Finset.Ico 1 m,
      (∑ i ∈ Finset.Icc 1 t, r i) ^ 3 ≤ (t : ℝ) ^ 2 * ∑ i ∈ Finset.Ico 1 m, r i ^ 3 := by
    intro t ht
    have hsub : Finset.Icc 1 t ⊆ Finset.Ico 1 m := by
      intro i hi
      simp only [Finset.mem_Icc, Finset.mem_Ico] at hi ht ⊢
      omega
    have hcard : ((Finset.Icc 1 t).card : ℝ) = t := by
      have ht1 : 1 ≤ t := (Finset.mem_Ico.mp ht).1
      rw [Nat.card_Icc]
      have : t + 1 - 1 = t := by omega
      rw [this]
    have h1 := sum_cube_le_card_sq_mul_sum_cube (Finset.Icc 1 t) r (fun i hi ↦ hr i (hsub hi))
    rw [hcard] at h1
    have h2 : ∑ i ∈ Finset.Icc 1 t, r i ^ 3 ≤ ∑ i ∈ Finset.Ico 1 m, r i ^ 3 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ ↦ pow_nonneg (hr i hi) 3)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
  have hsum_sq : ∑ t ∈ Finset.Ico 1 m, (t : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 / 3 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ sq_nonneg _)).trans
      (sum_sq_range_le m)
    intro t ht
    simp only [Finset.mem_Ico, Finset.mem_range] at ht ⊢
    exact ht.2
  have hR_nonneg : 0 ≤ ∑ i ∈ Finset.Ico 1 m, r i ^ 3 :=
    Finset.sum_nonneg fun i hi ↦ pow_nonneg (hr i hi) 3
  calc
    ∑ t ∈ Finset.Ico 1 m, (∑ i ∈ Finset.Icc 1 t, r i) ^ 3
      ≤ ∑ t ∈ Finset.Ico 1 m, (t : ℝ) ^ 2 * ∑ i ∈ Finset.Ico 1 m, r i ^ 3 :=
        Finset.sum_le_sum hterm
    _ = (∑ t ∈ Finset.Ico 1 m, (t : ℝ) ^ 2) * ∑ i ∈ Finset.Ico 1 m, r i ^ 3 := by
        rw [Finset.sum_mul]
    _ ≤ (m : ℝ) ^ 3 / 3 * ∑ t ∈ Finset.Ico 1 m, r t ^ 3 :=
        mul_le_mul_of_nonneg_right hsum_sq hR_nonneg

/-- Zero-indexed cubic prefix-sum inequality on `Finset.range m`: for any sequence `r : ℕ → ℝ`
that is nonnegative on `0 ≤ i < m`,
`∑_{t=0}^{m-1} (∑_{i=0}^{t-1} r_i)^3 ≤ (m^3 / 3) * ∑_{t=0}^{m-1} r_t^3`. -/
theorem sum_cube_prefix_range_le (m : ℕ) (r : ℕ → ℝ) (hr : ∀ i ∈ Finset.range m, 0 ≤ r i) :
    ∑ t ∈ Finset.range m, (∑ i ∈ Finset.range t, r i) ^ 3 ≤
      (m : ℝ) ^ 3 / 3 * ∑ t ∈ Finset.range m, r t ^ 3 := by
  have hterm : ∀ t ∈ Finset.range m,
      (∑ i ∈ Finset.range t, r i) ^ 3 ≤ (t : ℝ) ^ 2 * ∑ i ∈ Finset.range m, r i ^ 3 := by
    intro t ht
    have hsub : Finset.range t ⊆ Finset.range m :=
      Finset.range_mono (le_of_lt (Finset.mem_range.mp ht))
    have h1 := sum_cube_le_card_sq_mul_sum_cube (Finset.range t) r (fun i hi ↦ hr i (hsub hi))
    rw [Finset.card_range] at h1
    have h2 : ∑ i ∈ Finset.range t, r i ^ 3 ≤ ∑ i ∈ Finset.range m, r i ^ 3 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ ↦ pow_nonneg (hr i hi) 3)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
  have hR_nonneg : 0 ≤ ∑ i ∈ Finset.range m, r i ^ 3 :=
    Finset.sum_nonneg fun i hi ↦ pow_nonneg (hr i hi) 3
  calc
    ∑ t ∈ Finset.range m, (∑ i ∈ Finset.range t, r i) ^ 3
      ≤ ∑ t ∈ Finset.range m, (t : ℝ) ^ 2 * ∑ i ∈ Finset.range m, r i ^ 3 :=
        Finset.sum_le_sum hterm
    _ = (∑ t ∈ Finset.range m, (t : ℝ) ^ 2) * ∑ i ∈ Finset.range m, r i ^ 3 := by
        rw [Finset.sum_mul]
    _ ≤ (m : ℝ) ^ 3 / 3 * ∑ t ∈ Finset.range m, r t ^ 3 :=
        mul_le_mul_of_nonneg_right (sum_sq_range_le m) hR_nonneg

/-! ### Superlinear Recurrence Bounds and Sharpness Counterexamples -/

/-- Weighted superlinear decay bound for a nonnegative sequence satisfying a conditional
periodic-snapshot recurrence with period `m > 0`, weights `c₁, c₂, c₃ ≥ 0` obeying
`c₁ / 4 + c₂ + c₃ / 4 ≤ 1`, and initial bound `s 0 ≤ (1 / 2) ^ 4`. -/
theorem superlinear_seq_bound_of_weights {m : ℕ} (hm : 0 < m) {c₁ c₂ c₃ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hsum : c₁ / 4 + c₂ + c₃ / 4 ≤ 1)
    {s : ℕ → ℝ} (hs_nonneg : ∀ t, 0 ≤ s t) (hs0 : s 0 ≤ (1 / 2 : ℝ) ^ 4)
    (hrec : ∀ t, s t ≤ (1 / 2 : ℝ) ^ 4 → s (m * (t / m)) ≤ (1 / 2 : ℝ) ^ 4 →
      s (t + 1) ≤ c₁ * s t ^ 2 + c₂ * (s t) ^ ((3 : ℝ) / 2) + c₃ * s (m * (t / m)) * s t) :
    ∀ t, s t ≤
      (1 / 2 : ℝ) ^ (2 * (1 + (1 + (m : ℝ) / 2) ^ (t / m)) * (1 + ((t % m : ℕ) : ℝ) / 2)) := by
  let a : ℕ → ℝ := fun k ↦ 2 * (1 + (1 + (m : ℝ) / 2) ^ k)
  let e : ℕ → ℕ → ℝ := fun k j ↦ a k * (1 + (j : ℝ) / 2)
  have hm_ge : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have ha_ge : ∀ k, (4 : ℝ) ≤ a k := by
    intro k
    have hpow : (1 : ℝ) ≤ (1 + (m : ℝ) / 2) ^ k :=
      one_le_pow₀ (by linarith)
    dsimp [a]
    linarith
  have he_ge_a : ∀ k j, a k ≤ e k j := by
    intro k j
    have ha_pos : 0 ≤ a k := by linarith [ha_ge k]
    have hj : (0 : ℝ) ≤ (j : ℝ) / 2 := by positivity
    dsimp [e]
    nlinarith
  have he_succ : ∀ k j, e k (j + 1) = e k j + a k / 2 := by
    intro k j
    dsimp [e]
    push_cast
    ring
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalf_le : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hmain : ∀ t, s t ≤ (1 / 2 : ℝ) ^ (e (t / m) (t % m)) := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero =>
        have he0 : e (0 / m) (0 % m) = (4 : ℝ) := by
          simp [e, a]
          ring
        rw [he0]
        simpa [Real.rpow_ofNat] using hs0
      | succ t =>
        set k := t / m
        set j := t % m
        have hst : s t ≤ (1 / 2 : ℝ) ^ (e k j) := ih t (Nat.lt_succ_self t)
        have hsnap_lt : m * k < t + 1 := Nat.lt_succ_of_le (Nat.mul_div_le t m)
        have hsnap_div : (m * k) / m = k := Nat.mul_div_right k hm
        have hsnap_mod : (m * k) % m = 0 := Nat.mul_mod_right m k
        have hsnap : s (m * k) ≤ (1 / 2 : ℝ) ^ (a k) := by
          have h := ih (m * k) hsnap_lt
          rw [hsnap_div, hsnap_mod] at h
          simpa [e] using h
        have ha4 : (4 : ℝ) ≤ a k := ha_ge k
        have he_a : a k ≤ e k j := he_ge_a k j
        have hst_16 : s t ≤ (1 / 2 : ℝ) ^ 4 := by
          have h1 : (1 / 2 : ℝ) ^ (e k j) ≤ (1 / 2 : ℝ) ^ (4 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hhalf_pos hhalf_le (ha4.trans he_a)
          have h2 : (1 / 2 : ℝ) ^ (4 : ℝ) = (1 / 2 : ℝ) ^ 4 := by norm_num
          exact hst.trans (h1.trans_eq h2)
        have hsnap_16 : s (m * k) ≤ (1 / 2 : ℝ) ^ 4 := by
          have h1 : (1 / 2 : ℝ) ^ (a k) ≤ (1 / 2 : ℝ) ^ (4 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hhalf_pos hhalf_le ha4
          have h2 : (1 / 2 : ℝ) ^ (4 : ℝ) = (1 / 2 : ℝ) ^ 4 := by norm_num
          exact hsnap.trans (h1.trans_eq h2)
        have hterm1 : c₁ * s t ^ 2 ≤ (c₁ / 4) * (1 / 2 : ℝ) ^ (e k (j + 1)) := by
          have hsq : s t ^ 2 ≤ (1 / 2 : ℝ) ^ (2 * e k j) := by
            calc
              s t ^ 2 ≤ ((1 / 2 : ℝ) ^ (e k j)) ^ 2 :=
                pow_le_pow_left₀ (hs_nonneg t) hst 2
              _ = ((1 / 2 : ℝ) ^ (e k j)) ^ (2 : ℝ) := by rw [Real.rpow_two]
              _ = (1 / 2 : ℝ) ^ (2 * e k j) := by
                rw [← Real.rpow_mul hhalf_pos.le, mul_comm]
          have hexp : 2 + e k (j + 1) ≤ 2 * e k j := by
            rw [he_succ]
            linarith
          have hrpow : (1 / 2 : ℝ) ^ (2 * e k j) ≤ (1 / 2 : ℝ) ^ (2 + e k (j + 1)) :=
            Real.rpow_le_rpow_of_exponent_ge hhalf_pos hhalf_le hexp
          have hsplit : (1 / 2 : ℝ) ^ (2 + e k (j + 1)) =
              (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (e k (j + 1)) := by
            rw [Real.rpow_add hhalf_pos]
            norm_num
          calc
            c₁ * s t ^ 2 ≤ c₁ * ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (e k (j + 1))) :=
              mul_le_mul_of_nonneg_left (hsq.trans (hrpow.trans_eq hsplit)) hc₁
            _ = (c₁ / 4) * (1 / 2 : ℝ) ^ (e k (j + 1)) := by ring
        have hterm2 : c₂ * (s t) ^ ((3 : ℝ) / 2) ≤ c₂ * (1 / 2 : ℝ) ^ (e k (j + 1)) := by
          have hrpow1 : (s t) ^ ((3 : ℝ) / 2) ≤ (1 / 2 : ℝ) ^ (e k j * ((3 : ℝ) / 2)) := by
            calc
              (s t) ^ ((3 : ℝ) / 2) ≤ ((1 / 2 : ℝ) ^ (e k j)) ^ ((3 : ℝ) / 2) :=
                Real.rpow_le_rpow (hs_nonneg t) hst (by norm_num)
              _ = (1 / 2 : ℝ) ^ (e k j * ((3 : ℝ) / 2)) := by
                rw [← Real.rpow_mul hhalf_pos.le]
          have hexp : e k (j + 1) ≤ e k j * ((3 : ℝ) / 2) := by
            rw [he_succ]
            linarith
          have hrpow2 : (1 / 2 : ℝ) ^ (e k j * ((3 : ℝ) / 2)) ≤
              (1 / 2 : ℝ) ^ (e k (j + 1)) :=
            Real.rpow_le_rpow_of_exponent_ge hhalf_pos hhalf_le hexp
          exact mul_le_mul_of_nonneg_left (hrpow1.trans hrpow2) hc₂
        have hterm3 : c₃ * s (m * k) * s t ≤ (c₃ / 4) * (1 / 2 : ℝ) ^ (e k (j + 1)) := by
          have hprod : s (m * k) * s t ≤ (1 / 2 : ℝ) ^ (a k + e k j) := by
            calc
              s (m * k) * s t ≤ (1 / 2 : ℝ) ^ (a k) * (1 / 2 : ℝ) ^ (e k j) :=
                mul_le_mul hsnap hst (hs_nonneg t) (Real.rpow_nonneg hhalf_pos.le _)
              _ = (1 / 2 : ℝ) ^ (a k + e k j) := by rw [← Real.rpow_add hhalf_pos]
          have hexp : 2 + e k (j + 1) ≤ a k + e k j := by
            rw [he_succ]
            linarith
          have hrpow : (1 / 2 : ℝ) ^ (a k + e k j) ≤ (1 / 2 : ℝ) ^ (2 + e k (j + 1)) :=
            Real.rpow_le_rpow_of_exponent_ge hhalf_pos hhalf_le hexp
          have hsplit : (1 / 2 : ℝ) ^ (2 + e k (j + 1)) =
              (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (e k (j + 1)) := by
            rw [Real.rpow_add hhalf_pos]
            norm_num
          calc
            c₃ * s (m * k) * s t = c₃ * (s (m * k) * s t) := by ring
            _ ≤ c₃ * ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (e k (j + 1))) :=
              mul_le_mul_of_nonneg_left (hprod.trans (hrpow.trans_eq hsplit)) hc₃
            _ = (c₃ / 4) * (1 / 2 : ℝ) ^ (e k (j + 1)) := by ring
        have hstep : s (t + 1) ≤ (1 / 2 : ℝ) ^ (e k (j + 1)) := by
          have hrpow_nonneg : 0 ≤ (1 / 2 : ℝ) ^ (e k (j + 1)) :=
            Real.rpow_nonneg hhalf_pos.le _
          have hrec_t := hrec t hst_16 hsnap_16
          have hcomb := mul_le_mul_of_nonneg_right hsum hrpow_nonneg
          linarith
        have hj_lt : j < m := Nat.mod_lt t hm
        by_cases hjm : j + 1 < m
        · have hdiv_eq : (t + 1) / m = k := by
            have ht_eq : t = m * k + j := (Nat.div_add_mod t m).symm
            have h1 : t + 1 = m * k + (j + 1) := by omega
            rw [h1, Nat.mul_add_div hm, Nat.div_eq_of_lt hjm, add_zero]
          have hmod_eq : (t + 1) % m = j + 1 := by
            have ht_eq : t = m * k + j := (Nat.div_add_mod t m).symm
            have h1 : t + 1 = m * k + (j + 1) := by omega
            rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hjm]
          rw [hdiv_eq, hmod_eq]
          exact hstep
        · have hjm_eq : j + 1 = m := by omega
          have ht_eq : t = m * k + j := (Nat.div_add_mod t m).symm
          have h1 : t + 1 = m * (k + 1) := by
            calc
              t + 1 = m * k + (j + 1) := by omega
              _ = m * k + m := by rw [hjm_eq]
              _ = m * (k + 1) := by ring
          have hdiv_eq : (t + 1) / m = k + 1 := by
            rw [h1, Nat.mul_div_right _ hm]
          have hmod_eq : (t + 1) % m = 0 := by
            rw [h1, Nat.mul_mod_right]
          rw [hdiv_eq, hmod_eq]
          have hboundary : e (k + 1) 0 ≤ e k (j + 1) := by
            rw [hjm_eq]
            dsimp [e, a]
            rw [pow_succ]
            nlinarith
          exact hstep.trans (Real.rpow_le_rpow_of_exponent_ge hhalf_pos hhalf_le hboundary)
  exact hmain

/-- Superlinear decay bound for a nonnegative sequence satisfying the periodic-snapshot recurrence
with period `m > 0`, initial bound `s 0 ≤ (1 / 2) ^ 4`, and recurrence
`s (t + 1) ≤ (1 / 2) * (s t ^ 2 + (s t) ^ (3 / 2)) + s (m * (t / m)) * s t` for all `t : ℕ`.
The exponent carries the snapshot count `t / m` rather than `m * (t / m)`. -/
theorem superlinear_seq_bound {m : ℕ} (hm : 0 < m) {s : ℕ → ℝ}
    (hs_nonneg : ∀ t, 0 ≤ s t)
    (hs0 : s 0 ≤ (1 / 2 : ℝ) ^ 4)
    (hrec : ∀ t, s (t + 1) ≤
      (1 / 2) * (s t ^ 2 + (s t) ^ ((3 : ℝ) / 2)) + s (m * (t / m)) * s t) :
    ∀ t, s t ≤
      (1 / 2 : ℝ) ^ (2 * (1 + (1 + (m : ℝ) / 2) ^ (t / m)) * (1 + ((t % m : ℕ) : ℝ) / 2)) :=
  superlinear_seq_bound_of_weights hm (c₁ := 1 / 2) (c₂ := 1 / 2) (c₃ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs_nonneg hs0 fun t _ _ ↦ by
      linarith [hrec t]

/-- Specialization of `superlinear_seq_bound` to `m = 1` (standard Levenberg--Marquardt without
lazy snapshots). -/
theorem superlinear_seq_bound_m_one {s : ℕ → ℝ}
    (hs_nonneg : ∀ t, 0 ≤ s t)
    (hs0 : s 0 ≤ (1 / 2 : ℝ) ^ 4)
    (hrec : ∀ t, s (t + 1) ≤ (1 / 2) * (s t ^ 2 + (s t) ^ ((3 : ℝ) / 2)) + s t * s t) :
    ∀ t, s t ≤ (1 / 2 : ℝ) ^ (2 * (1 + (3 / 2 : ℝ) ^ t)) := by
  have hrec1 : ∀ t, s (t + 1) ≤
      (1 / 2) * (s t ^ 2 + (s t) ^ ((3 : ℝ) / 2)) + s (1 * (t / 1)) * s t := by
    intro t
    simpa using hrec t
  intro t
  have h := superlinear_seq_bound Nat.one_pos hs_nonneg hs0 hrec1 t
  have hexp :
      2 * (1 + (1 + ((1 : ℕ) : ℝ) / 2) ^ (t / 1)) * (1 + ((t % 1 : ℕ) : ℝ) / 2) =
        2 * (1 + (3 / 2 : ℝ) ^ t) := by
    simp only [Nat.div_one, Nat.mod_one, Nat.cast_one, Nat.cast_zero, zero_div, add_zero, mul_one]
    norm_num
  rwa [hexp] at h

/-- Explicit linear-exponent decay bound for `m = 1`: under `s 0 ≤ (1 / 2) ^ 4` and the `m = 1`
recurrence, `s t ≤ (1 / 2) ^ (4 * (1 + t / 2))` for all `t : ℕ`. -/
theorem superlinear_seq_bound_m_one_linear {s : ℕ → ℝ}
    (hs_nonneg : ∀ t, 0 ≤ s t)
    (hs0 : s 0 ≤ (1 / 2 : ℝ) ^ 4)
    (hrec : ∀ t, s (t + 1) ≤ (1 / 2) * (s t ^ 2 + (s t) ^ ((3 : ℝ) / 2)) + s t * s t) :
    ∀ t, s t ≤ (1 / 2 : ℝ) ^ (4 * (1 + (t : ℝ) / 2)) := by
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalf_le : (1 / 2 : ℝ) ≤ 1 := by norm_num
  intro t
  induction t with
  | zero =>
    have h4 : (4 : ℝ) * (1 + ((0 : ℕ) : ℝ) / 2) = 4 := by norm_num
    rw [h4]
    simpa [Real.rpow_ofNat] using hs0
  | succ k ih =>
    have hge4 : (4 : ℝ) ≤ 4 * (1 + (k : ℝ) / 2) := by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    have hsk_le : s k ≤ 1 / 16 := by
      have h16 : (1 / 2 : ℝ) ^ (4 * (1 + (k : ℝ) / 2)) ≤ (1 / 2 : ℝ) ^ (4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hhalf_pos hhalf_le hge4
      have h16_eq : (1 / 2 : ℝ) ^ (4 : ℝ) = 1 / 16 := by norm_num
      exact ih.trans (h16.trans_eq h16_eq)
    have hsqrt_le : Real.sqrt (s k) ≤ 1 / 4 := by
      calc
        Real.sqrt (s k) ≤ Real.sqrt (1 / 16) := Real.sqrt_le_sqrt hsk_le
        _ = 1 / 4 := by
          rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hrpow_32 : (s k) ^ ((3 : ℝ) / 2) = s k * Real.sqrt (s k) := by
      have h32 : ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) := by norm_num
      rw [h32, Real.rpow_add' (hs_nonneg k) (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]
    have hstep : s (k + 1) ≤ (1 / 4 : ℝ) * s k := by
      have h1 := hrec k
      rw [hrpow_32, ← sq] at h1
      have h2 : s k * Real.sqrt (s k) ≤ s k * (1 / 4) :=
        mul_le_mul_of_nonneg_left hsqrt_le (hs_nonneg k)
      have h3 : s k ^ 2 ≤ (1 / 16 : ℝ) * s k := by
        nlinarith [hs_nonneg k, hsk_le]
      linarith [hs_nonneg k]
    have hpow_step : (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (4 * (1 + (k : ℝ) / 2)) =
        (1 / 2 : ℝ) ^ (4 * (1 + ((k + 1 : ℕ) : ℝ) / 2)) := by
      have hexp : 4 * (1 + ((k + 1 : ℕ) : ℝ) / 2) = 2 + 4 * (1 + (k : ℝ) / 2) := by
        push_cast
        ring
      rw [hexp, Real.rpow_add hhalf_pos]
      norm_num
    calc
      s (k + 1) ≤ (1 / 4 : ℝ) * s k := hstep
      _ ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (4 * (1 + (k : ℝ) / 2)) := by linarith
      _ = (1 / 2 : ℝ) ^ (4 * (1 + ((k + 1 : ℕ) : ℝ) / 2)) := hpow_step

/-- Concrete witness sequence for `m = 2` achieving equality in the periodic-snapshot recurrence. -/
private noncomputable def piExpCounterSeq : ℕ → ℝ
  | 0 => 1 / 16
  | t + 1 =>
    (1 / 2) * (piExpCounterSeq t ^ 2 + (piExpCounterSeq t) ^ ((3 : ℝ) / 2)) +
      piExpCounterSeq (2 * (t / 2)) * piExpCounterSeq t
termination_by t => t
decreasing_by
  all_goals omega

private lemma piExpCounterSeq_zero : piExpCounterSeq 0 = 1 / 16 := by
  simp [piExpCounterSeq]

private lemma piExpCounterSeq_succ (t : ℕ) :
    piExpCounterSeq (t + 1) =
      (1 / 2) * (piExpCounterSeq t ^ 2 + (piExpCounterSeq t) ^ ((3 : ℝ) / 2)) +
        piExpCounterSeq (2 * (t / 2)) * piExpCounterSeq t := by
  rw [piExpCounterSeq]

private lemma piExpCounterSeq_pos : ∀ t, 0 < piExpCounterSeq t := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [piExpCounterSeq_zero]
      norm_num
    | succ k =>
      rw [piExpCounterSeq_succ]
      have h1 : 0 < piExpCounterSeq k := ih k (Nat.lt_succ_self k)
      have h2 : 0 < piExpCounterSeq (2 * (k / 2)) :=
        ih (2 * (k / 2)) (Nat.lt_succ_of_le (Nat.mul_div_le k 2))
      positivity

/-- Counterexample showing that placing `π(t) = m * (t / m)` in the exponent `(1 + m / 2)^(π(t))`
fails for `m = 2` at `t = 2`, even for a strictly positive sequence satisfying `s 0 = (1 / 2) ^ 4`
and exact equality in the recurrence for all `t : ℕ`. -/
theorem superlinear_seq_counterexample_pi_exp :
    ∃ s : ℕ → ℝ,
      (∀ t, 0 < s t) ∧
      s 0 ≤ (1 / 2 : ℝ) ^ 4 ∧
      (∀ t, s (t + 1) ≤
        (1 / 2) * (s t ^ 2 + (s t) ^ ((3 : ℝ) / 2)) + s (2 * (t / 2)) * s t) ∧
      (1 / 2 : ℝ) ^
        (2 * (1 + (1 + (2 : ℝ) / 2) ^ (2 * (2 / 2))) * (1 + ((2 % 2 : ℕ) : ℝ) / 2)) < s 2 := by
  refine ⟨piExpCounterSeq, piExpCounterSeq_pos, ?_, ?_, ?_⟩
  · rw [piExpCounterSeq_zero]
    norm_num
  · intro t
    rw [piExpCounterSeq_succ]
  · have hs0 : piExpCounterSeq 0 = 1 / 16 := piExpCounterSeq_zero
    have hs1 : piExpCounterSeq 1 = 7 / 512 := by
      rw [piExpCounterSeq_succ 0]
      simp only [Nat.zero_div, mul_zero, hs0]
      have h32 : ((1 / 16 : ℝ)) ^ ((3 : ℝ) / 2) = 1 / 64 := by
        have h1 : ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) := by norm_num
        rw [h1, Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow,
          show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        norm_num
      rw [h32]
      norm_num
    have hsqrt_gt : (1 / 10 : ℝ) < Real.sqrt (7 / 512) := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hs1_32 : (7 / 5120 : ℝ) < (7 / 512 : ℝ) ^ ((3 : ℝ) / 2) := by
      have h1 : ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) := by norm_num
      rw [h1, Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
      nlinarith
    have hs2_eq : piExpCounterSeq 2 =
        (1 / 2) * ((7 / 512 : ℝ) ^ 2 + (7 / 512 : ℝ) ^ ((3 : ℝ) / 2)) +
          (1 / 16 : ℝ) * (7 / 512 : ℝ) := by
      rw [piExpCounterSeq_succ 1]
      have hdiv : 2 * (1 / 2 : ℕ) = 0 := by decide
      rw [hdiv, hs0, hs1]
    have hlhs :
        (1 / 2 : ℝ) ^
          (2 * (1 + (1 + (2 : ℝ) / 2) ^ (2 * (2 / 2))) * (1 + ((2 % 2 : ℕ) : ℝ) / 2)) =
          1 / 1024 := by
      have h1 : 2 * (2 / 2 : ℕ) = 2 := by decide
      have h2 : 2 % 2 = 0 := by decide
      rw [h1, h2]
      norm_num
    rw [hlhs, hs2_eq]
    nlinarith

/-- Concrete witness sequence showing that omitting `t = 0` from the recurrence leaves `s 1`
unconstrained. -/
private noncomputable def tGeOneCounterSeq : ℕ → ℝ
  | 0 => 1 / 16
  | 1 => 1
  | t + 2 => (1 / 2) * tGeOneCounterSeq (t + 1) ^ 2

private lemma tGeOneCounterSeq_pos : ∀ t, 0 < tGeOneCounterSeq t
  | 0 => by simp [tGeOneCounterSeq]
  | 1 => by simp [tGeOneCounterSeq]
  | t + 2 => by
    rw [tGeOneCounterSeq]
    have h := tGeOneCounterSeq_pos (t + 1)
    positivity

/-- Counterexample showing that restricting the recurrence to `t ≥ 1` fails at `t = 1` for every
`m > 0`, even for a strictly positive sequence with `s 0 = (1 / 2) ^ 4`. -/
theorem superlinear_seq_counterexample_t_ge_one {m : ℕ} (hm : 0 < m) :
    ∃ s : ℕ → ℝ,
      (∀ t, 0 < s t) ∧
      s 0 ≤ (1 / 2 : ℝ) ^ 4 ∧
      (∀ t ≥ 1, s (t + 1) ≤
        (1 / 2) * (s t ^ 2 + (s t) ^ ((3 : ℝ) / 2)) + s (m * (t / m)) * s t) ∧
      (1 / 2 : ℝ) ^
        (2 * (1 + (1 + (m : ℝ) / 2) ^ (1 / m)) * (1 + ((1 % m : ℕ) : ℝ) / 2)) < s 1 := by
  refine ⟨tGeOneCounterSeq, tGeOneCounterSeq_pos, ?_, ?_, ?_⟩
  · simp [tGeOneCounterSeq]
    norm_num
  · intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    change tGeOneCounterSeq (k + 2) ≤ _
    rw [tGeOneCounterSeq]
    have h1 : 0 ≤ (tGeOneCounterSeq (k + 1)) ^ ((3 : ℝ) / 2) :=
      Real.rpow_nonneg (tGeOneCounterSeq_pos _).le _
    have h2 : 0 ≤ tGeOneCounterSeq (m * ((k + 1) / m)) * tGeOneCounterSeq (k + 1) :=
      mul_nonneg (tGeOneCounterSeq_pos _).le (tGeOneCounterSeq_pos _).le
    linarith
  · have hm_ge : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    have hpow : (1 : ℝ) ≤ (1 + (m : ℝ) / 2) ^ (1 / m) := one_le_pow₀ (by linarith)
    have hmod : (0 : ℝ) ≤ ((1 % m : ℕ) : ℝ) / 2 := by positivity
    have hexp_pos :
        (0 : ℝ) < 2 * (1 + (1 + (m : ℝ) / 2) ^ (1 / m)) * (1 + ((1 % m : ℕ) : ℝ) / 2) := by
      nlinarith
    have hs1 : tGeOneCounterSeq 1 = 1 := rfl
    rw [hs1]
    exact Real.rpow_lt_one (by norm_num) (by norm_num) hexp_pos

end Papers.arxiv_2412_08561
