module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Kuznetsov, Alex Rusnak, Anton
   Yezhov, Kateryna Kuznetsova, Dzianis Kanonik, Oleksandr Domin, "Evaluating the Security of
   Merkle Trees in the Internet of Things: An Analysis of Data Falsification Probabilities",
   arXiv:2404.12093, https://arxiv.org/abs/2404.12093, DOI:
   https://doi.org/10.3390/cryptography8030033. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_12093.Defs
public import Papers.arxiv_2404_12093.ExactFormula

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential Approximation Formula and Discrepancy Analysis

Formalizes Formula (4) from Section IV and the quantitative discrepancy analysis from Section V
(Table 1) of Kuznetsov et al. (`arXiv:2404.12093`).

## Main results

* `approxFalsificationProb_eq_sub_pow`, `approxFalsificationProb_strictMono_pathLen`,
  `tendsto_approxFalsificationProb_atTop_pathLen`: exact algebraic rewrite, strict monotonicity in
  path length `m`, and large-`m` limit `1 / 2 ^ b + exp (-1 / 2 ^ b) > 1` of Formula (4).
* `eventually_approxFalsificationProb_gt_one`, `approxFalsificationProb_gt_one_b2_m50`: Formula (4)
  exceeds `1` for all sufficiently large `m` (and concretely at Table 1 entry `(b = 2, m = 50)`).
* `approxFalsificationProb_sub_exact`: exact decomposition of `P_approx(b, m) - P_exact(b, m)`
  into two nonnegative opposite-sign remainder terms.
* `approxDiscrepancy_le_fixed_pathLen`, `approxDiscrepancy_le_uniform`: sharp non-asymptotic
  discrepancy bounds `|P_exact - P_approx| ≤ (m + 1) / (2 * 4 ^ b)` and uniformly in `m`,
  `|P_exact - P_approx| ≤ 1 / 2 ^ (b + 1)`.
* `tendsto_approxDiscrepancy_atTop_pathLen`, `limitingDiscrepancy_strictAnti_hashLen`,
  `tendsto_approxDiscrepancy_atTop_hashLen`: the `m → ∞` limiting discrepancy
  `exp (-1 / 2 ^ b) - (1 - 1 / 2 ^ b)` strictly decreases with `b`, and for fixed `m` the
  discrepancy vanishes as `b → ∞`.
* `approxDiscrepancy_b2_m10_lt`, `approxDiscrepancy_b4_m10_gt`,
  `approxDiscrepancy_not_antitone_hashLen`: rigorous verification that at `m = 10` (Table 1 rows 1
  and 6), `approxDiscrepancy 2 10 < 8 / 1000 < 9 / 1000 < approxDiscrepancy 4 10`, showing that
  the pointwise discrepancy is not globally antitone in `b` for fixed `m` despite converging to `0`
  uniformly.
-/

public section

namespace Papers.arxiv_2404_12093

open Filter Topology

/-! ### Alternating Taylor bounds for `Real.exp (-x)` on `[0, ∞)` -/

private noncomputable def taylorExpNeg (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), (-x) ^ j / (j.factorial : ℝ)

private lemma taylorExpNeg_zero (x : ℝ) : taylorExpNeg 0 x = 1 := by
  simp [taylorExpNeg]

private lemma taylorExpNeg_at_zero (n : ℕ) : taylorExpNeg n 0 = 1 := by
  induction n with
  | zero => simp [taylorExpNeg]
  | succ n ih =>
    rw [taylorExpNeg, Finset.sum_range_succ, ← taylorExpNeg, ih]
    simp

private lemma hasDerivAt_neg_pow (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (-t) ^ k) (-(k : ℝ) * (-x) ^ (k - 1)) x := by
  induction k with
  | zero =>
    simpa using hasDerivAt_const x (1 : ℝ)
  | succ k ih =>
    have hmul := ih.mul (hasDerivAt_id' x).neg
    convert hmul using 1
    · funext t
      exact pow_succ (-t) k
    · cases k with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel, pow_succ, Pi.neg_apply]
        push_cast
        ring

private lemma hasDerivAt_taylorExpNeg_succ (n : ℕ) (x : ℝ) :
    HasDerivAt (taylorExpNeg (n + 1)) (-taylorExpNeg n x) x := by
  have hsum :
      ∀ m : ℕ, HasDerivAt (fun t : ℝ => ∑ j ∈ Finset.range (m + 1), (-t) ^ j / (j.factorial : ℝ))
        (∑ j ∈ Finset.range m, -((-x) ^ j / (j.factorial : ℝ))) x := by
    intro m
    induction m with
    | zero =>
      simpa using hasDerivAt_const x (1 : ℝ)
    | succ m ih =>
      have hterm :
          HasDerivAt (fun t : ℝ => (-t) ^ (m + 1) / ((m + 1).factorial : ℝ))
            (-((-x) ^ m / (m.factorial : ℝ))) x := by
        have hpow := hasDerivAt_neg_pow (m + 1) x
        have hdiv := hpow.div_const (((m + 1).factorial : ℝ))
        convert hdiv using 1
        simp only [Nat.add_sub_cancel, Nat.factorial_succ]
        push_cast
        have hfac : (m.factorial : ℝ) ≠ 0 := by positivity
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hfac, hm1]
      have hadd := ih.add hterm
      convert hadd using 1
      · funext t
        exact Finset.sum_range_succ (fun j => (-t) ^ j / (j.factorial : ℝ)) (m + 1)
      · exact Finset.sum_range_succ (fun j => -((-x) ^ j / (j.factorial : ℝ))) m
  have h := hsum (n + 1)
  rw [Finset.sum_neg_distrib] at h
  exact h

private lemma taylorExpNeg_sign_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (-1 : ℝ) ^ n * (taylorExpNeg n x - Real.exp (-x)) := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero, one_mul, taylorExpNeg_zero]
    have hle : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  | succ n ih =>
    let f : ℝ → ℝ := fun t => (-1 : ℝ) ^ (n + 1) * (taylorExpNeg (n + 1) t - Real.exp (-t))
    have hderiv : ∀ t : ℝ, HasDerivAt f ((-1 : ℝ) ^ n * (taylorExpNeg n t - Real.exp (-t))) t := by
      intro t
      have h1 := hasDerivAt_taylorExpNeg_succ n t
      have h2 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-t)) t := by
        simpa using ((hasDerivAt_id t).neg).exp
      have h3 := (h1.sub h2).const_mul ((-1 : ℝ) ^ (n + 1))
      convert h3 using 1
      rw [pow_succ]
      ring
    have hmono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
        (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Ici] at ht
          rw [(hderiv t).deriv]
          exact ih ht.le)
    have hf0 : f 0 = 0 := by
      simp [f, taylorExpNeg_at_zero]
    have hle : f 0 ≤ f x := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
    simpa [hf0] using hle

private lemma exp_neg_le_taylor_even (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ taylorExpNeg (2 * k) x := by
  have h := taylorExpNeg_sign_nonneg (2 * k) hx
  have hsign : (-1 : ℝ) ^ (2 * k) = 1 := by simp [pow_mul]
  rw [hsign, one_mul] at h
  linarith

private lemma taylor_odd_le_exp_neg (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    taylorExpNeg (2 * k + 1) x ≤ Real.exp (-x) := by
  have h := taylorExpNeg_sign_nonneg (2 * k + 1) hx
  have hsign : (-1 : ℝ) ^ (2 * k + 1) = -1 := by simp [pow_succ, pow_mul]
  rw [hsign] at h
  linarith

private lemma exp_neg_le_quad {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h := exp_neg_le_taylor_even 1 hx
  simp only [taylorExpNeg, Nat.mul_one, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.factorial] at h
  linarith [show (0 : ℝ) + (-x) ^ 0 / (1 : ℝ) + (-x) ^ 1 / (1 : ℝ) + (-x) ^ 2 / (2 : ℝ) =
    1 - x + x ^ 2 / 2 by ring]

private lemma exp_neg_ge_cubic {x : ℝ} (hx : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) := by
  have h := taylor_odd_le_exp_neg 1 hx
  simp only [taylorExpNeg, Nat.mul_one, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.factorial] at h
  linarith [show (0 : ℝ) + (-x) ^ 0 / (1 : ℝ) + (-x) ^ 1 / (1 : ℝ) + (-x) ^ 2 / (2 : ℝ) +
      (-x) ^ 3 / (6 : ℝ) = 1 - x + x ^ 2 / 2 - x ^ 3 / 6 by ring]

private lemma exp_neg_le_quartic {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 := by
  have h := exp_neg_le_taylor_even 2 hx
  simp only [taylorExpNeg, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.factorial] at h
  linarith [show (0 : ℝ) + (-x) ^ 0 / (1 : ℝ) + (-x) ^ 1 / (1 : ℝ) + (-x) ^ 2 / (2 : ℝ) +
      (-x) ^ 3 / (6 : ℝ) + (-x) ^ 4 / (24 : ℝ) =
      1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 by ring]

/-! ### Properties of the approximate Formula (4) -/

/-- Formula (4) strictly increases with the Merkle path length `m` for every hash bit length `b`. -/
theorem approxFalsificationProb_strictMono_pathLen (b : ℕ) :
    StrictMono (approxFalsificationProb b) := by
  intro m₁ m₂ hlt
  rw [approxFalsificationProb_eq_sub_pow, approxFalsificationProb_eq_sub_pow]
  have hpos : 0 < Real.exp (-1 / (2 : ℝ) ^ b) := Real.exp_pos _
  have hlt1 : Real.exp (-1 / (2 : ℝ) ^ b) < 1 := by
    rw [Real.exp_lt_one_iff]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
    exact div_neg_of_neg_of_pos (by norm_num) h2pos
  have hpow : (Real.exp (-1 / (2 : ℝ) ^ b)) ^ (m₂ + 1) < (Real.exp (-1 / (2 : ℝ) ^ b)) ^ (m₁ + 1) :=
    pow_lt_pow_right_of_lt_one₀ hpos hlt1 (Nat.add_lt_add_right hlt 1)
  linarith

/-- As `m → ∞`, Formula (4) converges to `1 / 2 ^ b + exp (-1 / 2 ^ b)`. -/
theorem tendsto_approxFalsificationProb_atTop_pathLen (b : ℕ) :
    Tendsto (approxFalsificationProb b) atTop
      (𝓝 (1 / (2 : ℝ) ^ b + Real.exp (-1 / (2 : ℝ) ^ b))) := by
  have hpos : 0 ≤ Real.exp (-1 / (2 : ℝ) ^ b) := (Real.exp_pos _).le
  have hlt1 : Real.exp (-1 / (2 : ℝ) ^ b) < 1 := by
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hpow : Tendsto (fun m : ℕ => (Real.exp (-1 / (2 : ℝ) ^ b)) ^ (m + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hpos hlt1).comp (tendsto_add_atTop_nat 1)
  have heq : approxFalsificationProb b =
      fun m => 1 / (2 : ℝ) ^ b + Real.exp (-1 / (2 : ℝ) ^ b) -
        (Real.exp (-1 / (2 : ℝ) ^ b)) ^ (m + 1) :=
    funext (approxFalsificationProb_eq_sub_pow b)
  rw [heq]
  simpa using (tendsto_const_nhds (x := 1 / (2 : ℝ) ^ b + Real.exp (-1 / (2 : ℝ) ^ b))).sub hpow

/-- The large-`m` limit of Formula (4) strictly exceeds `1` for every hash bit length `b`. -/
theorem limit_approxFalsificationProb_gt_one (b : ℕ) :
    1 < 1 / (2 : ℝ) ^ b + Real.exp (-1 / (2 : ℝ) ^ b) := by
  have hp : (-1 : ℝ) / (2 : ℝ) ^ b ≠ 0 := by
    exact div_ne_zero (by norm_num) (by positivity)
  have hneg : (-1 : ℝ) / (2 : ℝ) ^ b = -(1 / (2 : ℝ) ^ b) := by ring
  have hstrict := Real.add_one_lt_exp hp
  rw [hneg] at hstrict ⊢
  linarith

/-- For every hash bit length `b`, Formula (4) eventually exceeds `1` as `m → ∞` (so it does not
remain bounded by `1` for arbitrarily long Merkle paths). -/
theorem eventually_approxFalsificationProb_gt_one (b : ℕ) :
    ∀ᶠ m in atTop, 1 < approxFalsificationProb b m :=
  (tendsto_approxFalsificationProb_atTop_pathLen b).eventually
    (Ioi_mem_nhds (limit_approxFalsificationProb_gt_one b))

/-- Concrete overshoot witness at Table 1 entry `(b = 2, m = 50)`: Formula (4) strictly exceeds
`1` (`approxFalsificationProb 2 50 > 1`). -/
theorem approxFalsificationProb_gt_one_b2_m50 : 1 < approxFalsificationProb 2 50 := by
  rw [approxFalsificationProb_eq_sub_pow]
  have h14 : (1 : ℝ) / (2 : ℝ) ^ 2 = 1 / 4 := by norm_num
  have hm14 : (-1 : ℝ) / (2 : ℝ) ^ 2 = -(1 / 4 : ℝ) := by norm_num
  rw [h14, hm14]
  have hlo : (299 : ℝ) / 384 ≤ Real.exp (-(1 / 4 : ℝ)) := by
    have h := exp_neg_ge_cubic (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    linarith
  have hhi : Real.exp (-(1 / 4 : ℝ)) ≤ 4 / 5 := by
    have h := exp_neg_le_quad (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    linarith
  have hpow : (Real.exp (-(1 / 4 : ℝ))) ^ 51 ≤ (4 / 5 : ℝ) ^ 20 := by
    calc
      (Real.exp (-(1 / 4 : ℝ))) ^ 51 ≤ (4 / 5 : ℝ) ^ 51 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hhi 51
      _ ≤ (4 / 5 : ℝ) ^ 20 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide : 20 ≤ 51)
  have hnum : (4 / 5 : ℝ) ^ 20 < 11 / 384 := by norm_num
  linarith

/-! ### Exact error decomposition and sharp uniform / fixed-`m` discrepancy bounds -/

/-- Exact signed discrepancy decomposition between Formula (4) and Formula (3):
`P_approx(b, m) - P_exact(b, m) = A(b) - B(b, m)`, where both
`A(b) = exp (-1 / 2 ^ b) - (1 - 1 / 2 ^ b)` and
`B(b, m) = exp ((-m - 1) / 2 ^ b) - (1 - 1 / 2 ^ b) ^ (m + 1)` are nonnegative. -/
theorem approxFalsificationProb_sub_exact (b m : ℕ) :
    approxFalsificationProb b m - exactFalsificationProb b m =
      (Real.exp (-1 / (2 : ℝ) ^ b) - (1 - 1 / (2 : ℝ) ^ b)) -
        (Real.exp ((-(m : ℝ) - 1) / (2 : ℝ) ^ b) - (1 - 1 / (2 : ℝ) ^ b) ^ (m + 1)) := by
  rw [approxFalsificationProb_eq_sub_pow, exactFalsificationProb_eq_one_sub_pow,
    ← Real.exp_nat_mul]
  have hexp :
      ((m + 1 : ℕ) : ℝ) * (-1 / (2 : ℝ) ^ b) = (-(m : ℝ) - 1) / (2 : ℝ) ^ b := by
    push_cast
    ring
  rw [hexp]
  ring

private lemma pow_sub_pow_le_mul {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (n : ℕ) :
    x ^ n - y ^ n ≤ (n : ℝ) * x ^ (n - 1) * (x - y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      have hx0 : 0 ≤ x := hy.trans hyx
      have hxy : 0 ≤ x - y := sub_nonneg.mpr hyx
      have hstep : x ^ (n + 2) - y ^ (n + 2) =
          x * (x ^ (n + 1) - y ^ (n + 1)) + (x - y) * y ^ (n + 1) := by
        ring
      have hy_le : y ^ (n + 1) ≤ x ^ (n + 1) := pow_le_pow_left₀ hy hyx (n + 1)
      have h1 : x * (x ^ (n + 1) - y ^ (n + 1)) ≤
          x * (((n + 1 : ℕ) : ℝ) * x ^ n * (x - y)) :=
        mul_le_mul_of_nonneg_left ih hx0
      have h2 : (x - y) * y ^ (n + 1) ≤ (x - y) * x ^ (n + 1) :=
        mul_le_mul_of_nonneg_left hy_le hxy
      rw [hstep]
      have hEq : x * (((n + 1 : ℕ) : ℝ) * x ^ n * (x - y)) + (x - y) * x ^ (n + 1) =
          ((n + 2 : ℕ) : ℝ) * x ^ (n + 1) * (x - y) := by
        push_cast
        ring
      simpa only [Nat.add_sub_cancel] using (add_le_add h1 h2).trans_eq hEq

private lemma approx_rem_bounds (b m : ℕ) :
    let p := (1 : ℝ) / (2 : ℝ) ^ b
    let A := Real.exp (-p) - (1 - p)
    let B := Real.exp ((-(m : ℝ) - 1) * p) - (1 - p) ^ (m + 1)
    0 ≤ A ∧ A ≤ p ^ 2 / 2 ∧ 0 ≤ B ∧ B ≤ ((m : ℝ) + 1) * Real.exp (-(m : ℝ) * p) * A := by
  intro p A B
  have hp_pos : 0 < p := by positivity
  have hp_le1 : p ≤ 1 := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ b := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    exact div_le_one_of_le₀ h1 (by positivity)
  have h1mp_nn : 0 ≤ 1 - p := by linarith
  have hA_nn : 0 ≤ A := by
    have h := Real.add_one_le_exp (-p)
    dsimp only [A]
    linarith
  have hA_ub : A ≤ p ^ 2 / 2 := by
    have h := exp_neg_le_quad hp_pos.le
    dsimp only [A]
    linarith
  have hB_eq : B = (Real.exp (-p)) ^ (m + 1) - (1 - p) ^ (m + 1) := by
    dsimp only [B]
    rw [← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  have h1mp_le_exp : 1 - p ≤ Real.exp (-p) := by linarith [hA_nn]
  have hB_nn : 0 ≤ B := by
    rw [hB_eq]
    exact sub_nonneg.mpr (pow_le_pow_left₀ h1mp_nn h1mp_le_exp (m + 1))
  have hB_ub : B ≤ ((m : ℝ) + 1) * Real.exp (-(m : ℝ) * p) * A := by
    rw [hB_eq]
    have hpow := pow_sub_pow_le_mul h1mp_nn h1mp_le_exp (m + 1)
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hpow
    have hexp : (Real.exp (-p)) ^ m = Real.exp (-(m : ℝ) * p) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rwa [hexp] at hpow
  exact ⟨hA_nn, hA_ub, hB_nn, hB_ub⟩

/-- **Fixed-path-length `O(4⁻ᵇ)` discrepancy bound (Sections IV & V)**: for every hash length `b`
and Merkle path length `m`, `|P_exact(b, m) - P_approx(b, m)| ≤ (m + 1) / (2 * 4 ^ b)`. -/
theorem approxDiscrepancy_le_fixed_pathLen (b m : ℕ) :
    approxDiscrepancy b m ≤ ((m : ℝ) + 1) / (2 * (4 : ℝ) ^ b) := by
  rw [approxDiscrepancy_eq_abs_sub, approxFalsificationProb_sub_exact]
  have hdiv : ((-(m : ℝ) - 1) / (2 : ℝ) ^ b) = (-(m : ℝ) - 1) * (1 / (2 : ℝ) ^ b) := by ring
  have hneg : (-1 / (2 : ℝ) ^ b) = -(1 / (2 : ℝ) ^ b) := by ring
  rw [hdiv, hneg]
  obtain ⟨hA_nn, hA_ub, hB_nn, hB_ub⟩ := approx_rem_bounds b m
  have hp2 : ((1 : ℝ) / (2 : ℝ) ^ b) ^ 2 / 2 = 1 / (2 * (4 : ℝ) ^ b) := by
    rw [show (4 : ℝ) ^ b = ((2 : ℝ) ^ b) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    ring
  have hexp_le1 : Real.exp (-(m : ℝ) * (1 / (2 : ℝ) ^ b)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have h1 : (0 : ℝ) ≤ (m : ℝ) * (1 / (2 : ℝ) ^ b) := by positivity
    linarith
  have hA_bound : Real.exp (-(1 / (2 : ℝ) ^ b)) - (1 - 1 / (2 : ℝ) ^ b) ≤
      ((m : ℝ) + 1) / (2 * (4 : ℝ) ^ b) := by
    have h1 : (1 : ℝ) / (2 * (4 : ℝ) ^ b) ≤ ((m : ℝ) + 1) / (2 * (4 : ℝ) ^ b) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    exact (hA_ub.trans_eq hp2).trans h1
  have hB_bound : Real.exp ((-(m : ℝ) - 1) * (1 / (2 : ℝ) ^ b)) - (1 - 1 / (2 : ℝ) ^ b) ^ (m + 1) ≤
      ((m : ℝ) + 1) / (2 * (4 : ℝ) ^ b) := by
    have h1 : ((m : ℝ) + 1) * Real.exp (-(m : ℝ) * (1 / (2 : ℝ) ^ b)) ≤ (m : ℝ) + 1 := by
      have hm1 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
      nlinarith
    calc
      Real.exp ((-(m : ℝ) - 1) * (1 / (2 : ℝ) ^ b)) - (1 - 1 / (2 : ℝ) ^ b) ^ (m + 1)
          ≤ ((m : ℝ) + 1) * Real.exp (-(m : ℝ) * (1 / (2 : ℝ) ^ b)) *
              (Real.exp (-(1 / (2 : ℝ) ^ b)) - (1 - 1 / (2 : ℝ) ^ b)) := hB_ub
      _ ≤ ((m : ℝ) + 1) * (1 / (2 * (4 : ℝ) ^ b)) := by
            have hstep := mul_le_mul h1 (hA_ub.trans_eq hp2) hA_nn (by positivity)
            exact hstep
      _ = ((m : ℝ) + 1) / (2 * (4 : ℝ) ^ b) := by ring
  rw [abs_le]
  constructor <;> linarith

/-- **Uniform-in-`m` `O(2⁻ᵇ)` discrepancy bound (Sections IV & V)**: for every hash bit length `b`
and **every** Merkle path length `m`, `|P_exact(b, m) - P_approx(b, m)| ≤ 1 / 2 ^ (b + 1)`. -/
theorem approxDiscrepancy_le_uniform (b m : ℕ) :
    approxDiscrepancy b m ≤ 1 / (2 : ℝ) ^ (b + 1) := by
  rw [approxDiscrepancy_eq_abs_sub, approxFalsificationProb_sub_exact]
  have hdiv : ((-(m : ℝ) - 1) / (2 : ℝ) ^ b) = (-(m : ℝ) - 1) * (1 / (2 : ℝ) ^ b) := by ring
  have hneg : (-1 / (2 : ℝ) ^ b) = -(1 / (2 : ℝ) ^ b) := by ring
  rw [hdiv, hneg]
  obtain ⟨hA_nn, hA_ub, hB_nn, hB_ub⟩ := approx_rem_bounds b m
  set p : ℝ := 1 / (2 : ℝ) ^ b
  have hp_pos : 0 < p := by positivity
  have hp_le1 : p ≤ 1 := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ b := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    exact div_le_one_of_le₀ h1 (by positivity)
  have hp2_eq : p / 2 = 1 / (2 : ℝ) ^ (b + 1) := by
    simp only [p, pow_succ]
    ring
  have hA_bound : Real.exp (-p) - (1 - p) ≤ 1 / (2 : ℝ) ^ (b + 1) := by
    have hsq : p ^ 2 / 2 ≤ p / 2 := by nlinarith
    exact (hA_ub.trans hsq).trans_eq hp2_eq
  have hB_bound : Real.exp ((-(m : ℝ) - 1) * p) - (1 - p) ^ (m + 1) ≤ 1 / (2 : ℝ) ^ (b + 1) := by
    have hmp : ((m : ℝ) + 1) * p ≤ Real.exp ((m : ℝ) * p) := by
      have hexp := Real.add_one_le_exp ((m : ℝ) * p)
      linarith
    have hprod : ((m : ℝ) + 1) * p * Real.exp (-(m : ℝ) * p) ≤ 1 := by
      have hpos : 0 < Real.exp ((m : ℝ) * p) := Real.exp_pos _
      rw [show -(m : ℝ) * p = -((m : ℝ) * p) by ring, Real.exp_neg, ← div_eq_mul_inv]
      exact (div_le_one hpos).mpr hmp
    have hmul :
        ((m : ℝ) + 1) * Real.exp (-(m : ℝ) * p) * (p ^ 2 / 2) ≤ p / 2 := by
      have hEq : ((m : ℝ) + 1) * Real.exp (-(m : ℝ) * p) * (p ^ 2 / 2) =
          (((m : ℝ) + 1) * p * Real.exp (-(m : ℝ) * p)) * (p / 2) := by ring
      rw [hEq]
      nlinarith
    calc
      Real.exp ((-(m : ℝ) - 1) * p) - (1 - p) ^ (m + 1)
          ≤ ((m : ℝ) + 1) * Real.exp (-(m : ℝ) * p) * (Real.exp (-p) - (1 - p)) := hB_ub
      _ ≤ ((m : ℝ) + 1) * Real.exp (-(m : ℝ) * p) * (p ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hA_ub (by positivity)
      _ ≤ p / 2 := hmul
      _ = 1 / (2 : ℝ) ^ (b + 1) := hp2_eq
  rw [abs_le]
  constructor <;> linarith

/-! ### Asymptotic behavior of the discrepancy (Section V) -/

/-- For fixed hash bit length `b`, as `m → ∞` the absolute discrepancy converges to
`exp (-1 / 2 ^ b) - (1 - 1 / 2 ^ b) > 0` (matching the limiting saturation values in Table 1). -/
theorem tendsto_approxDiscrepancy_atTop_pathLen (b : ℕ) :
    Tendsto (approxDiscrepancy b) atTop
      (𝓝 (Real.exp (-1 / (2 : ℝ) ^ b) - (1 - 1 / (2 : ℝ) ^ b))) := by
  have hsub := (tendsto_exactFalsificationProb_atTop_pathLen b).sub
    (tendsto_approxFalsificationProb_atTop_pathLen b)
  have habs :
      Tendsto (fun m => |exactFalsificationProb b m - approxFalsificationProb b m|) atTop
        (𝓝 |1 - (1 / (2 : ℝ) ^ b + Real.exp (-1 / (2 : ℝ) ^ b))|) :=
    hsub.abs
  have hpos : 0 ≤ Real.exp (-1 / (2 : ℝ) ^ b) - (1 - 1 / (2 : ℝ) ^ b) := by
    have hneg : (-1 : ℝ) / (2 : ℝ) ^ b = -(1 / (2 : ℝ) ^ b) := by ring
    have h := Real.add_one_le_exp (-(1 / (2 : ℝ) ^ b))
    rw [hneg]
    linarith
  have habs_eq :
      |1 - (1 / (2 : ℝ) ^ b + Real.exp (-1 / (2 : ℝ) ^ b))| =
        Real.exp (-1 / (2 : ℝ) ^ b) - (1 - 1 / (2 : ℝ) ^ b) := by
    rw [show 1 - (1 / (2 : ℝ) ^ b + Real.exp (-1 / (2 : ℝ) ^ b)) =
        -(Real.exp (-1 / (2 : ℝ) ^ b) - (1 - 1 / (2 : ℝ) ^ b)) by ring, abs_neg,
      abs_of_nonneg hpos]
  rwa [habs_eq] at habs

/-- The `m → ∞` limiting discrepancy `exp (-1 / 2 ^ b) - (1 - 1 / 2 ^ b)` strictly decreases as
the hash bit length `b` increases. -/
theorem limitingDiscrepancy_strictAnti_hashLen :
    StrictAnti (fun b : ℕ => Real.exp (-1 / (2 : ℝ) ^ b) - (1 - 1 / (2 : ℝ) ^ b)) := by
  have hmono : StrictMonoOn (fun t : ℝ => Real.exp (-t) - (1 - t)) (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact ((Real.continuous_exp.comp continuous_neg).sub
        (continuous_const.sub continuous_id)).continuousOn
    · intro t ht
      rw [interior_Ici] at ht
      have hderiv : HasDerivAt (fun u : ℝ => Real.exp (-u) - (1 - u)) (1 - Real.exp (-t)) t := by
        have h1 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-t)) t := by
          simpa using ((hasDerivAt_id t).neg).exp
        have h2 : HasDerivAt (fun u : ℝ => (1 : ℝ) - u) (-1) t := by
          convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t) using 1
          norm_num
        convert h1.sub h2 using 1
        ring
      rw [hderiv.deriv]
      have hlt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith [Set.mem_Ioi.mp ht])
      linarith
  intro b₁ b₂ hlt
  dsimp only
  have h1 : (-1 : ℝ) / (2 : ℝ) ^ b₁ = -(1 / (2 : ℝ) ^ b₁) := by ring
  have h2 : (-1 : ℝ) / (2 : ℝ) ^ b₂ = -(1 / (2 : ℝ) ^ b₂) := by ring
  rw [h1, h2]
  have h2lt : (2 : ℝ) ^ b₁ < (2 : ℝ) ^ b₂ := by
    exact_mod_cast Nat.pow_lt_pow_right (by decide : 1 < 2) hlt
  have hinv : (1 : ℝ) / (2 : ℝ) ^ b₂ < 1 / (2 : ℝ) ^ b₁ :=
    one_div_lt_one_div_of_lt (by positivity) h2lt
  exact hmono (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by positivity)) hinv

/-- For every fixed Merkle path length `m`, the discrepancy vanishes as `b → ∞`. -/
theorem tendsto_approxDiscrepancy_atTop_hashLen (m : ℕ) :
    Tendsto (fun b : ℕ => approxDiscrepancy b m) atTop (𝓝 0) := by
  have hub : Tendsto (fun b : ℕ => (1 : ℝ) / (2 : ℝ) ^ (b + 1)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun b : ℕ => (1 : ℝ) / (2 : ℝ) ^ b) atTop (𝓝 0) := by
      simpa [one_div, inv_pow] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
          (by norm_num : (2 : ℝ)⁻¹ < 1)
    exact hinv.comp (tendsto_add_atTop_nat 1)
  exact squeeze_zero (fun b => approxDiscrepancy_nonneg b m)
    (fun b => approxDiscrepancy_le_uniform b m) hub

/-! ### Section V (Table 1) numerical verification and non-monotonicity counterexample -/

/-- Table 1 row 1 verification: at `(b = 2, m = 10)` (tabulated as `0.007108...`),
`approxDiscrepancy 2 10 < 8 / 1000`. -/
theorem approxDiscrepancy_b2_m10_lt : approxDiscrepancy 2 10 < 8 / 1000 := by
  rw [approxDiscrepancy_eq_abs_sub, abs_sub_comm, exactFalsificationProb_eq_one_sub_pow,
    approxFalsificationProb_eq_sub_pow]
  have h14 : (1 : ℝ) / (2 : ℝ) ^ 2 = 1 / 4 := by norm_num
  have hm14 : (-1 : ℝ) / (2 : ℝ) ^ 2 = -(1 / 4 : ℝ) := by norm_num
  rw [h14, hm14]
  have hlo : (299 : ℝ) / 384 ≤ Real.exp (-(1 / 4 : ℝ)) := by
    linarith [exp_neg_ge_cubic (show (0 : ℝ) ≤ 1 / 4 by norm_num)]
  have hhi : Real.exp (-(1 / 4 : ℝ)) ≤ 1595 / 2048 := by
    linarith [exp_neg_le_quartic (show (0 : ℝ) ≤ 1 / 4 by norm_num)]
  have hpow_lo : ((299 : ℝ) / 384) ^ 11 ≤ (Real.exp (-(1 / 4 : ℝ))) ^ 11 :=
    pow_le_pow_left₀ (by norm_num) hlo 11
  have hpow_hi : (Real.exp (-(1 / 4 : ℝ))) ^ 11 ≤ ((1595 : ℝ) / 2048) ^ 11 :=
    pow_le_pow_left₀ (Real.exp_pos _).le hhi 11
  rw [abs_lt]
  constructor
  · have hnum :
        -(8 / 1000 : ℝ) <
          (1 - (1 - 1 / 4 : ℝ) ^ 11) - (1 / 4 + 1595 / 2048 - ((299 : ℝ) / 384) ^ 11) := by
      norm_num
    linarith
  · have hnum :
        (1 - (1 - 1 / 4 : ℝ) ^ 11) - (1 / 4 + 299 / 384 - ((1595 : ℝ) / 2048) ^ 11) <
          8 / 1000 := by
      norm_num
    linarith

/-- Table 1 row 6 verification: at `(b = 4, m = 10)` (tabulated as `0.009236...`),
`9 / 1000 < approxDiscrepancy 4 10`. -/
theorem approxDiscrepancy_b4_m10_gt : 9 / 1000 < approxDiscrepancy 4 10 := by
  rw [approxDiscrepancy_eq_abs_sub, abs_sub_comm, exactFalsificationProb_eq_one_sub_pow,
    approxFalsificationProb_eq_sub_pow]
  have h116 : (1 : ℝ) / (2 : ℝ) ^ 4 = 1 / 16 := by norm_num
  have hm116 : (-1 : ℝ) / (2 : ℝ) ^ 4 = -(1 / 16 : ℝ) := by norm_num
  rw [h116, hm116]
  have hlo : (23087 : ℝ) / 24576 ≤ Real.exp (-(1 / 16 : ℝ)) := by
    linarith [exp_neg_ge_cubic (show (0 : ℝ) ≤ 1 / 16 by norm_num)]
  have hhi : Real.exp (-(1 / 16 : ℝ)) ≤ 1477569 / 1572864 := by
    linarith [exp_neg_le_quartic (show (0 : ℝ) ≤ 1 / 16 by norm_num)]
  have hpow_lo : ((23087 : ℝ) / 24576) ^ 11 ≤ (Real.exp (-(1 / 16 : ℝ))) ^ 11 :=
    pow_le_pow_left₀ (by norm_num) hlo 11
  have hnum :
      (9 / 1000 : ℝ) <
        (1 - (1 - 1 / 16 : ℝ) ^ 11) -
          (1 / 16 + 1477569 / 1572864 - ((23087 : ℝ) / 24576) ^ 11) := by
    norm_num
  have hlt :
      (9 / 1000 : ℝ) <
        (1 - (1 - 1 / 16 : ℝ) ^ 11) -
          (1 / 16 + Real.exp (-(1 / 16 : ℝ)) - (Real.exp (-(1 / 16 : ℝ))) ^ 11) := by
    linarith
  exact lt_of_lt_of_le hlt (le_abs_self _)

/-- **Counterexample to pointwise monotonicity of the discrepancy in `b` (Section V, Table 1)**:
at `m = 10`, increasing `b` from `2` to `4` strictly **increases** the discrepancy
(`approxDiscrepancy 2 10 < approxDiscrepancy 4 10`), refuting a literal pointwise-decreasing
reading of *"As `b` increased, the discrepancy consistently decreased"*. By contrast, the uniform
bound `1 / 2 ^ (b + 1)` and the `m → ∞` limiting discrepancy strictly decrease with `b`. -/
theorem approxDiscrepancy_not_antitone_hashLen :
    approxDiscrepancy 2 10 < approxDiscrepancy 4 10 ∧
      ¬ Antitone (fun b : ℕ => approxDiscrepancy b 10) := by
  have hlt : approxDiscrepancy 2 10 < approxDiscrepancy 4 10 :=
    lt_trans approxDiscrepancy_b2_m10_lt
      (lt_trans (by norm_num : (8 : ℝ) / 1000 < 9 / 1000) approxDiscrepancy_b4_m10_gt)
  refine ⟨hlt, fun hanti => ?_⟩
  have hle : approxDiscrepancy 4 10 ≤ approxDiscrepancy 2 10 := hanti (by decide : 2 ≤ 4)
  linarith

/-- Table 1 (`b = 10`) uniform accuracy guarantee: for every Merkle path length `m`,
`approxDiscrepancy 10 m < 5 / 10000`. -/
theorem approxDiscrepancy_b10_lt (m : ℕ) : approxDiscrepancy 10 m < 5 / 10000 := by
  calc
    approxDiscrepancy 10 m ≤ 1 / (2 : ℝ) ^ (10 + 1) := approxDiscrepancy_le_uniform 10 m
    _ < 5 / 10000 := by norm_num

end Papers.arxiv_2404_12093
