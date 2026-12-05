module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Bringmann, Nick Fischer, Vasileios
   Nakos, "Beating Bellman's Algorithm for Subset Sum", arXiv:2410.21942,
   https://arxiv.org/abs/2410.21942. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_21942.Defs
public import Papers.arxiv_2410_21942.RangeTree
public import Papers.arxiv_2410_21942.CoordPartition
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Analytic and Budget Combinators for Prefix-Restricted Sumsets

Formalizes Theorem 4.1 (`thm:prefix-sumset-high-dim`, `main.tex:498-551`): given
$A, B \subseteq [0 \dots t]^d$, computes $C = (A + B) \cap [0 \dots t]^d$ (more generally,
$(A + B) \cap ([0 \dots t]^k \times [0 \dots \infty)^{d - k})$ for $0 \le k \le d$) in:

- deterministic time
  $O((|A| + |B| + 1 + (|A||B|)^{1 - 1/(d+1)} |C|^{1/(d+1)}) \cdot (\log(t + 2))^{O(d)})$, and
- Las Vegas time
  $O((|A| + |B| + 1 + (|A||B|)^{1 - 1/(d+1)} |C|^{1/(d+1)}) \cdot (\log(|A||B| + 2))^{O(d)})$,

in the `Cslib.FreeM (SumsetOp d)` query-cost model using Lemma 2.2 (`detConvCost` / `lvConvCost`)
at the $k = 0$ base case and genuine exponential-doubling guesses (`s = 0, 1, 2, 4, ...`) with
budget interruption (without ever reading `|C|` a priori).

In dimension $k \ge 2$, the `main.tex:508` preprocessing step (disproved by
`range_search_not_le_card_C_counterexample` in `RangeTree.lean`) is repaired unconditionally via
capped orthogonal range reporting (`rangeReportCapped`) when $|A|^k \ge |B| s^k$ (WLOG
$|B| \le |A|$) and the paper's coordinate-partitioning recursion when $|A|^k < |B| s^k$.
-/

public section

namespace Papers.arxiv_2410_21942

open scoped Pointwise

/-! ### Potential function, explicit constants, and analytic inequalities -/

/-- Potential function governing the running time of Theorem 4.1 at prefix dimension `k`:
`prefixPhi k a b s = a + b + 1 + (a * b)^(1 - 1/(k+1)) * s^(1/(k+1))`. -/
@[expose]
noncomputable def prefixPhi (k a b s : ℕ) : ℝ :=
  (a : ℝ) + (b : ℝ) + 1 +
    ((a : ℝ) * (b : ℝ)) ^ (1 - 1 / ((k : ℝ) + 1)) * (s : ℝ) ^ (1 / ((k : ℝ) + 1))

/-- Explicit recursive constant factor for dimension `k` in Theorem 4.1. -/
@[expose]
noncomputable def prefixConst : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
      5 * (20 * (prefixConst k + 2) + 420 + 6 * ((k : ℝ) + 3) * (2 : ℝ) ^ (k + 1))

/-- Single-guess constant factor at dimension `k + 1`. -/
@[expose]
noncomputable def guessFactor (k : ℕ) : ℝ :=
  20 * (prefixConst k + 2) + 420 + 6 * ((k : ℝ) + 3) * (2 : ℝ) ^ (k + 1)

/-- Time budget allotted to a single guess `s` at dimension `k + 1`. -/
@[expose]
noncomputable def guessBudget (k a b : ℕ) (M L : ℝ) (s : ℕ) : ℝ :=
  guessFactor k * M * L ^ (2 * k + 1) * prefixPhi (k + 1) a b s

/-- Exponential-doubling guess sequence `0, 1, 2, 4, 8, ...` (`main.tex:544`). -/
@[expose]
def doublingGuess : ℕ → ℕ
  | 0 => 0
  | ℓ + 1 => 2 ^ ℓ

theorem prefixConst_zero : prefixConst 0 = 1 := rfl

theorem prefixConst_ge_one (k : ℕ) : 1 ≤ prefixConst k := by
  induction k with
  | zero => simp [prefixConst]
  | succ k ih =>
    simp only [prefixConst]
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
    nlinarith [Nat.cast_nonneg (α := ℝ) k]

theorem guessFactor_ge_branch2 (k : ℕ) : 20 * (prefixConst k + 2) + 420 ≤ guessFactor k := by
  unfold guessFactor; linarith [show (0 : ℝ) ≤ 6 * ((k : ℝ) + 3) * (2 : ℝ) ^ (k + 1) by positivity]

theorem guessFactor_pos (k : ℕ) : 1 ≤ guessFactor k := by
  linarith [guessFactor_ge_branch2 k, prefixConst_ge_one k]

theorem guessFactor_ge_range (k : ℕ) :
    6 * (((k + 2 : ℕ) : ℝ) + 2) * (2 : ℝ) ^ (k + 2) ≤ guessFactor (k + 1) := by
  unfold guessFactor; have := prefixConst_ge_one (k + 1); push_cast; linarith

theorem add_add_one_le_prefixPhi (k a b s : ℕ) : ((a + b + 1 : ℕ) : ℝ) ≤ prefixPhi k a b s := by
  unfold prefixPhi; push_cast
  linarith [show (0 : ℝ) ≤ ((a : ℝ) * (b : ℝ)) ^ (1 - 1 / ((k : ℝ) + 1)) *
    (s : ℝ) ^ (1 / ((k : ℝ) + 1)) by positivity]

theorem prefixPhi_ge_one (k a b s : ℕ) : 1 ≤ prefixPhi k a b s := by
  have := add_add_one_le_prefixPhi k a b s; push_cast at this
  linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]

theorem prefixPhi_nonneg (k a b s : ℕ) : 0 ≤ prefixPhi k a b s :=
  le_trans zero_le_one (prefixPhi_ge_one k a b s)

theorem rpow_term_le_prefixPhi (k a b s : ℕ) :
    ((a : ℝ) * (b : ℝ)) ^ (1 - 1 / ((k : ℝ) + 1)) * (s : ℝ) ^ (1 / ((k : ℝ) + 1)) ≤
      prefixPhi k a b s := by
  unfold prefixPhi; linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]

theorem left_le_prefixPhi (k a b s : ℕ) : (a : ℝ) ≤ prefixPhi k a b s := by
  have := add_add_one_le_prefixPhi k a b s; push_cast at this
  linarith [Nat.cast_nonneg (α := ℝ) b]

theorem add_one_le_prefixPhi_zero (a b s : ℕ) : ((s + 1 : ℕ) : ℝ) ≤ prefixPhi 0 a b s := by
  unfold prefixPhi
  simp only [Nat.cast_zero, zero_add, div_one, sub_self, Real.rpow_zero, one_mul, Real.rpow_one]
  push_cast; linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]

theorem mul_add_rpow_eq_mul_prefixPhi (k a b s : ℕ) (c : ℝ) :
    ((a : ℝ) + (b : ℝ) + 1) * c + c *
      (((a : ℝ) * (b : ℝ)) ^ (1 - 1 / ((k : ℝ) + 1)) * (s : ℝ) ^ (1 / ((k : ℝ) + 1))) =
    c * prefixPhi k a b s := by
  unfold prefixPhi; rw [mul_comm _ c, ← mul_add]

theorem guessBudget_nonneg {k a b : ℕ} {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) (s : ℕ) :
    0 ≤ guessBudget k a b M L s := by
  have := guessFactor_pos k; have := prefixPhi_nonneg (k + 1) a b s
  unfold guessBudget; positivity

theorem guessBudget_le_mul_of_phi {k a b s : ℕ} {M L c : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hc : prefixPhi (k + 1) a b s ≤ c) :
    guessBudget k a b M L s ≤ guessFactor k * M * L ^ (2 * k + 1) * c := by
  have := guessFactor_pos k; unfold guessBudget
  exact mul_le_mul_of_nonneg_left hc (by positivity)

theorem mul_le_guessBudget {k a b s : ℕ} {M L c : ℝ} (hc : c ≤ guessFactor k)
    (hM : 0 ≤ M) (hL : 0 ≤ L) :
    c * M * L ^ (2 * k + 1) * prefixPhi (k + 1) a b s ≤ guessBudget k a b M L s := by
  unfold guessBudget
  have := prefixPhi_nonneg (k + 1) a b s
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hM) (by positivity)) this

theorem mul_le_guessBudget_of_factor {k a b s : ℕ} {M L x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h1 : x ≤ guessFactor k * M) (h2 : y ≤ L ^ (2 * k + 1) * prefixPhi (k + 1) a b s) :
    x * y ≤ guessBudget k a b M L s := by
  unfold guessBudget; exact (mul_le_mul h1 h2 hy (hx.trans h1)).trans_eq (by ring)

theorem three_mul_prefixPhi_le_guessBudget {k a b s : ℕ} {M L : ℝ} (hM : 1 ≤ M) (hL : 2 ≤ L) :
    3 * prefixPhi (k + 1) a b s ≤ guessBudget k a b M L s := by
  unfold guessBudget
  have hgf : (3 : ℝ) ≤ guessFactor k := by linarith [guessFactor_ge_branch2 k, prefixConst_ge_one k]
  have h1 : 1 ≤ M * L ^ (2 * k + 1) := one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ (by linarith))
  have h2 : (3 : ℝ) ≤ guessFactor k * M * L ^ (2 * k + 1) := by nlinarith
  exact mul_le_mul_of_nonneg_right h2 (prefixPhi_nonneg (k + 1) a b s)

/-- Potential bound used for large-item steps (`LargeItems.lean` and `Unbounded.lean`). -/
theorem prefixPhi_large_step_le (d z b n : ℕ) (hb : b ≤ n) :
    prefixPhi d z (b + 1) z ≤
      (b : ℝ) + 3 * ((z : ℝ) + 1) * ((n : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) := by
  unfold prefixPhi
  have hbr : ((b + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hb 1
  have hp_nn : 0 ≤ 1 - 1 / ((d : ℝ) + 1) := by
    have : 1 / ((d : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) d]) (by positivity)
    linarith
  have h1pow : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) :=
    Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) hp_nn
  have hz_pow : (z : ℝ) ^ (1 - 1 / ((d : ℝ) + 1)) * (z : ℝ) ^ (1 / ((d : ℝ) + 1)) ≤ (z : ℝ) := by
    by_cases hz0 : z = 0
    · subst hz0; simp only [Nat.cast_zero]
      rw [Real.zero_rpow (by positivity : (1 / ((d : ℝ) + 1)) ≠ 0), mul_zero]
    · rw [← Real.rpow_add (Nat.cast_pos.2 (Nat.pos_of_ne_zero hz0)), sub_add_cancel, Real.rpow_one]
  have hprod : ((z : ℝ) * ((b + 1 : ℕ) : ℝ)) ^ (1 - 1 / ((d : ℝ) + 1)) *
      (z : ℝ) ^ (1 / ((d : ℝ) + 1)) ≤ (z : ℝ) * ((n : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) := by
    rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), mul_right_comm]
    exact mul_le_mul hz_pow (Real.rpow_le_rpow (Nat.cast_nonneg _) hbr hp_nn)
      (by positivity) (Nat.cast_nonneg _)
  push_cast at hprod ⊢
  have hz2 : (z : ℝ) + 2 ≤ 2 * ((z : ℝ) + 1) * ((n : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) z]
  linarith

theorem prefixPhi_comm (k a b s : ℕ) : prefixPhi k a b s = prefixPhi k b a s := by
  unfold prefixPhi; ring_nf

theorem prefixPhi_mono {k a₁ a₂ b₁ b₂ s₁ s₂ : ℕ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hs : s₁ ≤ s₂) :
    prefixPhi k a₁ b₁ s₁ ≤ prefixPhi k a₂ b₂ s₂ := by
  unfold prefixPhi
  have h1 : (a₁ : ℝ) ≤ (a₂ : ℝ) := Nat.cast_le.2 ha
  have h2 : (b₁ : ℝ) ≤ (b₂ : ℝ) := Nat.cast_le.2 hb
  have h3 : (s₁ : ℝ) ≤ (s₂ : ℝ) := Nat.cast_le.2 hs
  have hp : 0 ≤ 1 - 1 / ((k : ℝ) + 1) := by
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hk (by positivity)
    linarith
  have hq : 0 ≤ 1 / ((k : ℝ) + 1) := by positivity
  have hab : (a₁ : ℝ) * (b₁ : ℝ) ≤ (a₂ : ℝ) * (b₂ : ℝ) :=
    mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hr1 : ((a₁ : ℝ) * (b₁ : ℝ)) ^ (1 - 1 / ((k : ℝ) + 1)) ≤
      ((a₂ : ℝ) * (b₂ : ℝ)) ^ (1 - 1 / ((k : ℝ) + 1)) :=
    Real.rpow_le_rpow (by positivity) hab hp
  have hr2 : (s₁ : ℝ) ^ (1 / ((k : ℝ) + 1)) ≤ (s₂ : ℝ) ^ (1 / ((k : ℝ) + 1)) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) h3 hq
  have hmul : ((a₁ : ℝ) * (b₁ : ℝ)) ^ (1 - 1 / ((k : ℝ) + 1)) * (s₁ : ℝ) ^ (1 / ((k : ℝ) + 1)) ≤
      ((a₂ : ℝ) * (b₂ : ℝ)) ^ (1 - 1 / ((k : ℝ) + 1)) * (s₂ : ℝ) ^ (1 / ((k : ℝ) + 1)) :=
    mul_le_mul hr1 hr2 (by positivity) (by positivity)
  linarith

theorem prefixPhi_mul_two_le (k a b s : ℕ) :
    prefixPhi k a b (2 * s) ≤ 2 * prefixPhi k a b s := by
  unfold prefixPhi
  have hq0 : 0 ≤ 1 / ((k : ℝ) + 1) := by positivity
  have hq1 : 1 / ((k : ℝ) + 1) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
  have h2q : (2 : ℝ) ^ (1 / ((k : ℝ) + 1)) ≤ 2 := by
    calc
      (2 : ℝ) ^ (1 / ((k : ℝ) + 1)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hq1
      _ = 2 := Real.rpow_one 2
  have hpow : ((2 * s : ℕ) : ℝ) ^ (1 / ((k : ℝ) + 1)) ≤ 2 * (s : ℝ) ^ (1 / ((k : ℝ) + 1)) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (Nat.cast_nonneg s)]
    exact mul_le_mul_of_nonneg_right h2q (by positivity)
  have hprod := mul_le_mul_of_nonneg_left hpow
    (by positivity : 0 ≤ ((a : ℝ) * (b : ℝ)) ^ (1 - 1 / ((k : ℝ) + 1)))
  linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]

/-- Discrete Hölder inequality for conjugate exponents `(1 - 1/(k+1))` and `1/(k+1)`. -/
theorem holder_sum_rpow {ι : Type*} (S : Finset ι) (k : ℕ)
    (x y : ι → ℝ) (hx : ∀ i ∈ S, 0 ≤ x i) (hy : ∀ i ∈ S, 0 ≤ y i) :
    ∑ i ∈ S, (x i) ^ (1 - 1 / ((k : ℝ) + 1)) * (y i) ^ (1 / ((k : ℝ) + 1)) ≤
      (∑ i ∈ S, x i) ^ (1 - 1 / ((k : ℝ) + 1)) * (∑ i ∈ S, y i) ^ (1 / ((k : ℝ) + 1)) := by
  cases k with
  | zero =>
    simp only [Nat.cast_zero, zero_add, div_one, sub_self, Real.rpow_zero, one_mul, Real.rpow_one]
    exact le_rfl
  | succ k =>
    set p : ℝ := 1 - 1 / (((k + 1 : ℕ) : ℝ) + 1)
    set q : ℝ := 1 / (((k + 1 : ℕ) : ℝ) + 1)
    have hq_pos : 0 < q := by dsimp only [q]; positivity
    have hp_pos : 0 < p := by
      dsimp only [p]
      have hk : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 1 := by
        have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        linarith
      have : 1 / (((k + 1 : ℕ) : ℝ) + 1) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) hk
      linarith
    have hpq : p + q = 1 := by dsimp only [p, q]; ring
    set X := ∑ i ∈ S, x i
    set Y := ∑ i ∈ S, y i
    have hX : 0 ≤ X := Finset.sum_nonneg hx
    have hY : 0 ≤ Y := Finset.sum_nonneg hy
    by_cases hX0 : X = 0
    · have hzero : ∀ i ∈ S, x i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hx).1 hX0
      have hlhs : ∑ i ∈ S, (x i) ^ p * (y i) ^ q = 0 := Finset.sum_eq_zero fun i hi ↦ by
        rw [hzero i hi, Real.zero_rpow hp_pos.ne', zero_mul]
      rw [hlhs]; positivity
    · by_cases hY0 : Y = 0
      · have hzero : ∀ i ∈ S, y i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hy).1 hY0
        have hlhs : ∑ i ∈ S, (x i) ^ p * (y i) ^ q = 0 := Finset.sum_eq_zero fun i hi ↦ by
          rw [hzero i hi, Real.zero_rpow hq_pos.ne', mul_zero]
        rw [hlhs]; positivity
      · have hXpos : 0 < X := lt_of_le_of_ne hX (Ne.symm hX0)
        have hYpos : 0 < Y := lt_of_le_of_ne hY (Ne.symm hY0)
        have hterm : ∀ i ∈ S,
            (x i / X) ^ p * (y i / Y) ^ q ≤ p * (x i / X) + q * (y i / Y) := fun i hi ↦
          Real.geom_mean_le_arith_mean2_weighted hp_pos.le hq_pos.le
            (div_nonneg (hx i hi) hXpos.le) (div_nonneg (hy i hi) hYpos.le) hpq
        have hsum_div : ∑ i ∈ S, (x i / X) ^ p * (y i / Y) ^ q ≤ 1 := by
          calc
            ∑ i ∈ S, (x i / X) ^ p * (y i / Y) ^ q
              ≤ ∑ i ∈ S, (p * (x i / X) + q * (y i / Y)) := Finset.sum_le_sum hterm
            _ = p * (∑ i ∈ S, x i) / X + q * (∑ i ∈ S, y i) / Y := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                  ← Finset.sum_div, ← Finset.sum_div]
                ring
            _ = p * 1 + q * 1 := by
                change p * X / X + q * Y / Y = _
                rw [mul_div_cancel_right₀ p hXpos.ne', mul_div_cancel_right₀ q hYpos.ne']
                ring
            _ = 1 := by linarith
        have hscale : ∑ i ∈ S, (x i) ^ p * (y i) ^ q =
            (X ^ p * Y ^ q) * ∑ i ∈ S, (x i / X) ^ p * (y i / Y) ^ q := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Real.div_rpow (hx i hi) hXpos.le, Real.div_rpow (hy i hi) hYpos.le]
          have hXp : X ^ p ≠ 0 := (Real.rpow_pos_of_pos hXpos p).ne'
          have hYq : Y ^ q ≠ 0 := (Real.rpow_pos_of_pos hYpos q).ne'
          field_simp [hXp, hYq]
        rw [hscale]
        exact mul_le_of_le_one_right (by positivity) hsum_div

/-- Branch 1 inequality (`k + 1 ≥ 2`): if `b * s^(k+1) ≤ a^(k+1)`, then
`b * s ≤ (a * b)^(1 - 1/(k+2)) * s^(1/(k+2))`. -/
theorem branch1_bs_le {k a b s : ℕ} (hcond : b * s ^ (k + 1) ≤ a ^ (k + 1)) :
    (b : ℝ) * (s : ℝ) ≤
      ((a : ℝ) * (b : ℝ)) ^ (1 - 1 / (((k + 1 : ℕ) : ℝ) + 1)) *
        (s : ℝ) ^ (1 / (((k + 1 : ℕ) : ℝ) + 1)) := by
  by_cases hb0 : b = 0
  · subst hb0; simp only [Nat.cast_zero, zero_mul, mul_zero]; positivity
  by_cases hs0 : s = 0
  · subst hs0; simp only [Nat.cast_zero, mul_zero]; positivity
  set m : ℕ := k + 2
  have hm_pos : 0 < m := by omega
  have hm_ne : ((m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm_pos.ne'
  have hcond_r : (b : ℝ) * (s : ℝ) ^ (k + 1) ≤ (a : ℝ) ^ (k + 1) := by exact_mod_cast hcond
  have hexp1 : (1 - 1 / (((k + 1 : ℕ) : ℝ) + 1)) * (m : ℝ) = ((k + 1 : ℕ) : ℝ) := by
    have : (((k + 1 : ℕ) : ℝ) + 1) = (m : ℝ) := by dsimp only [m]; push_cast; ring
    rw [this]; field_simp [hm_ne]; dsimp only [m]; push_cast; ring
  have hexp2 : (1 / (((k + 1 : ℕ) : ℝ) + 1)) * (m : ℝ) = 1 := by
    have : (((k + 1 : ℕ) : ℝ) + 1) = (m : ℝ) := by dsimp only [m]; push_cast; ring
    rw [this]; field_simp [hm_ne]
  have hrhs_pow :
      (((a : ℝ) * (b : ℝ)) ^ (1 - 1 / (((k + 1 : ℕ) : ℝ) + 1)) *
        (s : ℝ) ^ (1 / (((k + 1 : ℕ) : ℝ) + 1))) ^ m =
      ((a : ℝ) * (b : ℝ)) ^ (k + 1) * (s : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast (((a : ℝ) * (b : ℝ)) ^ _),
      ← Real.rpow_mul (by positivity), hexp1, Real.rpow_natCast,
      ← Real.rpow_natCast ((s : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg s), hexp2,
      Real.rpow_one]
  have hlhs_pow : ((b : ℝ) * (s : ℝ)) ^ m ≤
      (((a : ℝ) * (b : ℝ)) ^ (1 - 1 / (((k + 1 : ℕ) : ℝ) + 1)) *
        (s : ℝ) ^ (1 / (((k + 1 : ℕ) : ℝ) + 1))) ^ m := by
    rw [hrhs_pow]
    have hsplit : ((b : ℝ) * (s : ℝ)) ^ m =
        ((b : ℝ) ^ (k + 1) * (s : ℝ)) * ((b : ℝ) * (s : ℝ) ^ (k + 1)) := by
      dsimp only [m]; ring
    rw [hsplit]
    calc
      ((b : ℝ) ^ (k + 1) * (s : ℝ)) * ((b : ℝ) * (s : ℝ) ^ (k + 1))
        ≤ ((b : ℝ) ^ (k + 1) * (s : ℝ)) * (a : ℝ) ^ (k + 1) :=
          mul_le_mul_of_nonneg_left hcond_r (by positivity)
      _ = ((a : ℝ) * (b : ℝ)) ^ (k + 1) * (s : ℝ) := by ring
  exact le_of_pow_le_pow_left₀ hm_pos.ne' (by positivity) hlhs_pow

/-- Small-product shortcut: when `a * b ≤ 2^(k+2) * s`,
`a * b ≤ 2 * (a * b)^(1 - 1/(k+2)) * s^(1/(k+2))`. -/
theorem small_prod_le {k a b s : ℕ} (hcond : a * b ≤ 2 ^ (k + 2) * s) :
    (a : ℝ) * (b : ℝ) ≤
      2 * (((a : ℝ) * (b : ℝ)) ^ (1 - 1 / (((k + 1 : ℕ) : ℝ) + 1)) *
        (s : ℝ) ^ (1 / (((k + 1 : ℕ) : ℝ) + 1))) := by
  set m : ℕ := k + 2
  have hm_pos : 0 < m := by omega
  have hm_ne : ((m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm_pos.ne'
  have hcond_r : (a : ℝ) * (b : ℝ) ≤ (2 : ℝ) ^ m * (s : ℝ) := by exact_mod_cast hcond
  have hexp1 : (1 - 1 / (((k + 1 : ℕ) : ℝ) + 1)) * (m : ℝ) = ((k + 1 : ℕ) : ℝ) := by
    have : (((k + 1 : ℕ) : ℝ) + 1) = (m : ℝ) := by dsimp only [m]; push_cast; ring
    rw [this]; field_simp [hm_ne]; dsimp only [m]; push_cast; ring
  have hexp2 : (1 / (((k + 1 : ℕ) : ℝ) + 1)) * (m : ℝ) = 1 := by
    have : (((k + 1 : ℕ) : ℝ) + 1) = (m : ℝ) := by dsimp only [m]; push_cast; ring
    rw [this]; field_simp [hm_ne]
  have hpow : ((a : ℝ) * (b : ℝ)) ^ m ≤
      (2 * (((a : ℝ) * (b : ℝ)) ^ (1 - 1 / (((k + 1 : ℕ) : ℝ) + 1)) *
        (s : ℝ) ^ (1 / (((k + 1 : ℕ) : ℝ) + 1)))) ^ m := by
    conv_rhs =>
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (((a : ℝ) * (b : ℝ)) ^ _),
        ← Real.rpow_mul (by positivity), hexp1, Real.rpow_natCast,
        ← Real.rpow_natCast ((s : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg s), hexp2,
        Real.rpow_one]
    have hsplit : ((a : ℝ) * (b : ℝ)) ^ m =
        ((a : ℝ) * (b : ℝ)) ^ (k + 1) * ((a : ℝ) * (b : ℝ)) := by
      dsimp only [m]; ring
    rw [hsplit]
    calc
      ((a : ℝ) * (b : ℝ)) ^ (k + 1) * ((a : ℝ) * (b : ℝ))
        ≤ ((a : ℝ) * (b : ℝ)) ^ (k + 1) * ((2 : ℝ) ^ m * (s : ℝ)) :=
          mul_le_mul_of_nonneg_left hcond_r (by positivity)
      _ = (2 : ℝ) ^ m * (((a : ℝ) * (b : ℝ)) ^ (k + 1) * (s : ℝ)) := by ring
  exact le_of_pow_le_pow_left₀ hm_pos.ne' (by positivity) hpow

/-- Branch 2 parameter `g = ⌊(a * b / s)^(1/(k+2))⌋₊` bounds for `a * b > 2^(k+2) * s`. -/
theorem branch2_g_bounds {k a b s : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hs : 1 ≤ s) (hbig : 2 ^ (k + 2) * s < a * b)
    (hbal : (k = 0 ∧ a ≤ s ∧ b ≤ s) ∨ (1 ≤ k ∧ b ≤ a ∧ a ^ (k + 1) < b * s ^ (k + 1))) :
    let g := ⌊((a : ℝ) * (b : ℝ) / (s : ℝ)) ^ (1 / (((k + 1 : ℕ) : ℝ) + 1))⌋₊
    let R := ((a : ℝ) * (b : ℝ)) ^ (1 - 1 / (((k + 1 : ℕ) : ℝ) + 1)) *
      (s : ℝ) ^ (1 / (((k + 1 : ℕ) : ℝ) + 1))
    2 ≤ g ∧ g ≤ a ∧
    (a : ℝ) * (b : ℝ) / (g : ℝ) ≤ 2 * R ∧
    (g : ℝ) ^ (1 / ((k : ℝ) + 1)) *
      ((a : ℝ) * (b : ℝ)) ^ (1 - 1 / ((k : ℝ) + 1)) * (s : ℝ) ^ (1 / ((k : ℝ) + 1)) ≤ R ∧
    (g : ℝ) * (a : ℝ) ≤ R ∧ (g : ℝ) * (b : ℝ) ≤ R := by
  dsimp only
  set m : ℕ := k + 2
  have hm_pos : 0 < m := by omega
  have hm_ne : ((m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm_pos.ne'
  have hm_eq : (((k + 1 : ℕ) : ℝ) + 1) = (m : ℝ) := by dsimp only [m]; push_cast; ring
  set x : ℝ := ((a : ℝ) * (b : ℝ) / (s : ℝ)) ^ (1 / (((k + 1 : ℕ) : ℝ) + 1))
  set g : ℕ := ⌊x⌋₊
  set R : ℝ := ((a : ℝ) * (b : ℝ)) ^ (1 - 1 / (((k + 1 : ℕ) : ℝ) + 1)) *
    (s : ℝ) ^ (1 / (((k + 1 : ℕ) : ℝ) + 1))
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.2 (by omega)
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.2 (by omega)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.2 (by omega)
  have hab_pos : (0 : ℝ) < (a : ℝ) * (b : ℝ) := mul_pos ha_pos hb_pos
  have hx_pow : x ^ m = (a : ℝ) * (b : ℝ) / (s : ℝ) := by
    dsimp only [x]
    rw [hm_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel hm_ne,
      Real.rpow_one]
  have hx_gt2 : 2 < x := by
    have h1 : (2 : ℝ) ^ m < x ^ m := by
      rw [hx_pow, lt_div_iff₀ hs_pos]
      exact_mod_cast hbig
    by_contra hle
    push Not at hle
    have : x ^ m ≤ (2 : ℝ) ^ m := pow_le_pow_left₀ (by dsimp only [x]; positivity) hle m
    linarith
  have hg2 : 2 ≤ g := Nat.le_floor (by norm_num; linarith)
  have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.2 (by omega)
  have hg_le_x : (g : ℝ) ≤ x := Nat.floor_le (by dsimp only [x]; positivity)
  have hx_lt_g1 : x < (g : ℝ) + 1 := Nat.lt_floor_add_one x
  have hx_le_2g : x ≤ 2 * (g : ℝ) := by
    have : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast (by omega : 1 ≤ g)
    linarith
  have hxR_eq : x * R = (a : ℝ) * (b : ℝ) := by
    dsimp only [x, R]
    rw [Real.div_rpow hab_pos.le hs_pos.le]
    have hsp : (s : ℝ) ^ (1 / (((k + 1 : ℕ) : ℝ) + 1)) ≠ 0 :=
      (Real.rpow_pos_of_pos hs_pos _).ne'
    have hmerge : ((a : ℝ) * (b : ℝ)) ^ (1 / (((k + 1 : ℕ) : ℝ) + 1)) *
        ((a : ℝ) * (b : ℝ)) ^ (1 - 1 / (((k + 1 : ℕ) : ℝ) + 1)) = (a : ℝ) * (b : ℝ) := by
      rw [← Real.rpow_add hab_pos, add_sub_cancel, Real.rpow_one]
    calc
      ((a : ℝ) * (b : ℝ)) ^ (1 / (((k + 1 : ℕ) : ℝ) + 1)) /
          (s : ℝ) ^ (1 / (((k + 1 : ℕ) : ℝ) + 1)) *
        (((a : ℝ) * (b : ℝ)) ^ (1 - 1 / (((k + 1 : ℕ) : ℝ) + 1)) *
          (s : ℝ) ^ (1 / (((k + 1 : ℕ) : ℝ) + 1)))
        = (((a : ℝ) * (b : ℝ)) ^ (1 / (((k + 1 : ℕ) : ℝ) + 1)) *
            ((a : ℝ) * (b : ℝ)) ^ (1 - 1 / (((k + 1 : ℕ) : ℝ) + 1))) *
          ((s : ℝ) ^ (1 / (((k + 1 : ℕ) : ℝ) + 1)) /
            (s : ℝ) ^ (1 / (((k + 1 : ℕ) : ℝ) + 1))) := by ring
      _ = (a : ℝ) * (b : ℝ) := by rw [hmerge, div_self hsp, mul_one]
  have hab_div_g : (a : ℝ) * (b : ℝ) / (g : ℝ) ≤ 2 * R := by
    rw [div_le_iff₀ hg_pos, ← hxR_eq]
    have hRnn : 0 ≤ R := by dsimp only [R]; positivity
    nlinarith
  have hholder_term : (g : ℝ) ^ (1 / ((k : ℝ) + 1)) *
      ((a : ℝ) * (b : ℝ)) ^ (1 - 1 / ((k : ℝ) + 1)) * (s : ℝ) ^ (1 / ((k : ℝ) + 1)) ≤ R := by
    have hg_rpow : (g : ℝ) ^ (1 / ((k : ℝ) + 1)) ≤ x ^ (1 / ((k : ℝ) + 1)) :=
      Real.rpow_le_rpow hg_pos.le hg_le_x (by positivity)
    have hstep1 : (g : ℝ) ^ (1 / ((k : ℝ) + 1)) *
        ((a : ℝ) * (b : ℝ)) ^ (1 - 1 / ((k : ℝ) + 1)) * (s : ℝ) ^ (1 / ((k : ℝ) + 1)) ≤
        x ^ (1 / ((k : ℝ) + 1)) *
        ((a : ℝ) * (b : ℝ)) ^ (1 - 1 / ((k : ℝ) + 1)) * (s : ℝ) ^ (1 / ((k : ℝ) + 1)) := by
      have hnn : 0 ≤ ((a : ℝ) * (b : ℝ)) ^ (1 - 1 / ((k : ℝ) + 1)) *
          (s : ℝ) ^ (1 / ((k : ℝ) + 1)) := by positivity
      calc
        _ = (g : ℝ) ^ (1 / ((k : ℝ) + 1)) *
            (((a : ℝ) * (b : ℝ)) ^ (1 - 1 / ((k : ℝ) + 1)) * (s : ℝ) ^ (1 / ((k : ℝ) + 1))) := by
              ring
        _ ≤ x ^ (1 / ((k : ℝ) + 1)) *
            (((a : ℝ) * (b : ℝ)) ^ (1 - 1 / ((k : ℝ) + 1)) * (s : ℝ) ^ (1 / ((k : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_right hg_rpow hnn
        _ = _ := by ring
    refine hstep1.trans_eq ?_
    have hk1_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hk2_ne : (((k + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    have he1 : 1 / (((k + 1 : ℕ) : ℝ) + 1) * (1 / ((k : ℝ) + 1)) + (1 - 1 / ((k : ℝ) + 1)) =
        1 - 1 / (((k + 1 : ℕ) : ℝ) + 1) := by
      push_cast; field_simp [hk1_ne, hk2_ne]; ring
    have he2 : 1 / ((k : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 1) * (1 / ((k : ℝ) + 1)) =
        1 / (((k + 1 : ℕ) : ℝ) + 1) := by
      push_cast; field_simp [hk1_ne, hk2_ne]; ring
    dsimp only [x, R]
    rw [← Real.rpow_mul (by positivity), Real.div_rpow hab_pos.le hs_pos.le]
    calc
      ((a : ℝ) * (b : ℝ)) ^ (1 / (((k + 1 : ℕ) : ℝ) + 1) * (1 / ((k : ℝ) + 1))) /
          (s : ℝ) ^ (1 / (((k + 1 : ℕ) : ℝ) + 1) * (1 / ((k : ℝ) + 1))) *
        ((a : ℝ) * (b : ℝ)) ^ (1 - 1 / ((k : ℝ) + 1)) * (s : ℝ) ^ (1 / ((k : ℝ) + 1))
        = (((a : ℝ) * (b : ℝ)) ^ (1 / (((k + 1 : ℕ) : ℝ) + 1) * (1 / ((k : ℝ) + 1))) *
            ((a : ℝ) * (b : ℝ)) ^ (1 - 1 / ((k : ℝ) + 1))) *
          ((s : ℝ) ^ (1 / ((k : ℝ) + 1)) /
            (s : ℝ) ^ (1 / (((k + 1 : ℕ) : ℝ) + 1) * (1 / ((k : ℝ) + 1)))) := by ring
      _ = ((a : ℝ) * (b : ℝ)) ^ (1 - 1 / (((k + 1 : ℕ) : ℝ) + 1)) *
            (s : ℝ) ^ (1 / (((k + 1 : ℕ) : ℝ) + 1)) := by
          rw [← Real.rpow_add hab_pos, he1, ← Real.rpow_sub hs_pos, he2]
  have hga_hgb : g ≤ a ∧ (g : ℝ) * (a : ℝ) ≤ R ∧ (g : ℝ) * (b : ℝ) ≤ R := by
    have hR_pow : R ^ m = ((a : ℝ) * (b : ℝ)) ^ (k + 1) * (s : ℝ) := by
      have hexp1 : (1 - 1 / (((k + 1 : ℕ) : ℝ) + 1)) * (m : ℝ) = ((k + 1 : ℕ) : ℝ) := by
        rw [hm_eq]; field_simp [hm_ne]; dsimp only [m]; push_cast; ring
      have hexp2 : (1 / (((k + 1 : ℕ) : ℝ) + 1)) * (m : ℝ) = 1 := by
        rw [hm_eq]; field_simp [hm_ne]
      dsimp only [R]
      rw [mul_pow, ← Real.rpow_natCast (((a : ℝ) * (b : ℝ)) ^ _),
        ← Real.rpow_mul hab_pos.le, hexp1, Real.rpow_natCast,
        ← Real.rpow_natCast ((s : ℝ) ^ _), ← Real.rpow_mul hs_pos.le, hexp2, Real.rpow_one]
    rcases hbal with ⟨rfl, has, hbs⟩ | ⟨hk1, hba, hpow_lt⟩
    · have hm2 : m = 2 := rfl
      have hxa : x ≤ (a : ℝ) := by
        have h1 : x ^ 2 ≤ (a : ℝ) ^ 2 := by
          rw [← hm2, hx_pow, div_le_iff₀ hs_pos]
          have h1n : a * b ≤ a * a * s := by
            have : b ≤ a * s := le_trans hbs (Nat.le_mul_of_pos_left s (by omega))
            have hmul := Nat.mul_le_mul_left a this
            rwa [← mul_assoc] at hmul
          have h1r : (a : ℝ) * (b : ℝ) ≤ (a : ℝ) * (a : ℝ) * (s : ℝ) := by exact_mod_cast h1n
          rw [hm2, sq]
          exact h1r
        exact le_of_pow_le_pow_left₀ (by norm_num) ha_pos.le h1
      have hga_le : g ≤ a := Nat.floor_le_of_le (by linarith)
      have hxaR : x * (a : ℝ) ≤ R := by
        have h1 : (x * (a : ℝ)) ^ 2 ≤ R ^ 2 := by
          rw [mul_pow, ← hm2, hx_pow, hR_pow, div_mul_eq_mul_div, div_le_iff₀ hs_pos, hm2]
          have has_r : (a : ℝ) ≤ (s : ℝ) := Nat.cast_le.2 has
          have hrew1 : (a : ℝ) * (b : ℝ) * (a : ℝ) ^ 2 =
              ((a : ℝ) * (b : ℝ) * (a : ℝ)) * (a : ℝ) := by
            ring
          have hrew2 : ((a : ℝ) * (b : ℝ)) ^ (0 + 1) * (s : ℝ) * (s : ℝ) =
              ((a : ℝ) * (b : ℝ) * (s : ℝ)) * (s : ℝ) := by ring
          rw [hrew1, hrew2]
          exact mul_le_mul (mul_le_mul_of_nonneg_left has_r (by positivity)) has_r ha_pos.le
            (by positivity)
        exact le_of_pow_le_pow_left₀ (by norm_num) (by dsimp only [R]; positivity) h1
      have hxbR : x * (b : ℝ) ≤ R := by
        have h1 : (x * (b : ℝ)) ^ 2 ≤ R ^ 2 := by
          rw [mul_pow, ← hm2, hx_pow, hR_pow, div_mul_eq_mul_div, div_le_iff₀ hs_pos, hm2]
          have hbs_r : (b : ℝ) ≤ (s : ℝ) := Nat.cast_le.2 hbs
          have hrew1 : (a : ℝ) * (b : ℝ) * (b : ℝ) ^ 2 =
              ((a : ℝ) * (b : ℝ) * (b : ℝ)) * (b : ℝ) := by
            ring
          have hrew2 : ((a : ℝ) * (b : ℝ)) ^ (0 + 1) * (s : ℝ) * (s : ℝ) =
              ((a : ℝ) * (b : ℝ) * (s : ℝ)) * (s : ℝ) := by ring
          rw [hrew1, hrew2]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hbs_r (by positivity)) hbs_r hb_pos.le
            (by positivity)
        exact le_of_pow_le_pow_left₀ (by norm_num) (by dsimp only [R]; positivity) h1
      exact ⟨hga_le, (mul_le_mul_of_nonneg_right hg_le_x ha_pos.le).trans hxaR,
        (mul_le_mul_of_nonneg_right hg_le_x hb_pos.le).trans hxbR⟩
    · have hxa : x ≤ (a : ℝ) := by
        have h1 : x ^ m ≤ (a : ℝ) ^ m := by
          rw [hx_pow, div_le_iff₀ hs_pos]
          have h1n : a * b ≤ a ^ m * s := by
            have h2 : a * b ≤ a * a := Nat.mul_le_mul_left a hba
            have h3 : a * a ≤ a ^ m := by
              have : a ^ 2 ≤ a ^ m := Nat.pow_le_pow_right ha (by omega)
              simpa [sq] using this
            exact (h2.trans h3).trans (Nat.le_mul_of_pos_right _ (by omega))
          exact_mod_cast h1n
        exact le_of_pow_le_pow_left₀ hm_pos.ne' ha_pos.le h1
      have hga_le : g ≤ a := Nat.floor_le_of_le (by linarith)
      have ha2_le : a ^ 2 ≤ b ^ k * s ^ 2 := by
        have hpow_k : (a ^ 2) ^ (k + 1) ≤ (b ^ k * s ^ 2) ^ (k + 1) := by
          have h1 : (a ^ 2) ^ (k + 1) = (a ^ (k + 1)) ^ 2 := by ring
          have h2 : (a ^ (k + 1)) ^ 2 ≤ (b * s ^ (k + 1)) ^ 2 :=
            Nat.pow_le_pow_left hpow_lt.le 2
          have h3 : (b * s ^ (k + 1)) ^ 2 = b ^ 2 * (s ^ 2) ^ (k + 1) := by ring
          have h4 : (b ^ k * s ^ 2) ^ (k + 1) = b ^ (k * (k + 1)) * (s ^ 2) ^ (k + 1) := by
            rw [mul_pow, ← pow_mul]
          have hk2 : 2 ≤ k * (k + 1) := by nlinarith
          have hbpow : b ^ 2 ≤ b ^ (k * (k + 1)) := Nat.pow_le_pow_right hb hk2
          rw [h1, h4]
          exact h2.trans (h3.le.trans (Nat.mul_le_mul_right _ hbpow))
        exact le_of_pow_le_pow_left₀ (by omega : k + 1 ≠ 0) (Nat.zero_le _) hpow_k
      have hxaR : x * (a : ℝ) ≤ R := by
        have h1 : (x * (a : ℝ)) ^ m ≤ R ^ m := by
          rw [mul_pow, hx_pow, hR_pow, div_mul_eq_mul_div, div_le_iff₀ hs_pos]
          have ha2_r : (a : ℝ) ^ 2 ≤ (b : ℝ) ^ k * (s : ℝ) ^ 2 := by exact_mod_cast ha2_le
          have hl : (a : ℝ) * (b : ℝ) * (a : ℝ) ^ m =
              ((a : ℝ) ^ (k + 1) * (b : ℝ)) * (a : ℝ) ^ 2 := by
            dsimp only [m]; ring
          have hr : ((a : ℝ) * (b : ℝ)) ^ (k + 1) * (s : ℝ) * (s : ℝ) =
              ((a : ℝ) ^ (k + 1) * (b : ℝ)) * ((b : ℝ) ^ k * (s : ℝ) ^ 2) := by
            ring
          rw [hl, hr]
          exact mul_le_mul_of_nonneg_left ha2_r (by positivity)
        exact le_of_pow_le_pow_left₀ hm_pos.ne' (by dsimp only [R]; positivity) h1
      have hgaR : (g : ℝ) * (a : ℝ) ≤ R :=
        (mul_le_mul_of_nonneg_right hg_le_x ha_pos.le).trans hxaR
      have hgbR : (g : ℝ) * (b : ℝ) ≤ R :=
        (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hba) hg_pos.le).trans hgaR
      exact ⟨hga_le, hgaR, hgbR⟩
  exact ⟨hg2, hga_hgb.1, hab_div_g, hholder_term, hga_hgb.2.1, hga_hgb.2.2⟩

/-! ### Budget-passing combinators over `SumsetProg d` primitives -/

/-- Sequential composition of two budget-bounded computations. -/
noncomputable def budgetBind {α β : Type} (budget : ℝ)
    (m : ℝ → Option α × ℝ) (f : α → ℝ → Option β × ℝ) : Option β × ℝ :=
  match m budget with
  | (none, c) => (none, c)
  | (some a, c) =>
      let r2 := f a (budget - c)
      (r2.1, c + r2.2)

theorem budgetBind_cost_le {α β : Type} {budget : ℝ} (hb : 0 ≤ budget)
    {m : ℝ → Option α × ℝ} {f : α → ℝ → Option β × ℝ}
    (hm : ∀ b, 0 ≤ b → 0 ≤ (m b).2 ∧ (m b).2 ≤ b)
    (hf : ∀ a b, 0 ≤ b → 0 ≤ (f a b).2 ∧ (f a b).2 ≤ b) :
    0 ≤ (budgetBind budget m f).2 ∧ (budgetBind budget m f).2 ≤ budget := by
  unfold budgetBind
  have ⟨h1, h2⟩ := hm budget hb
  rcases hres : m budget with ⟨o, c⟩
  rw [hres] at h1 h2
  cases o with
  | none => exact ⟨h1, h2⟩
  | some a =>
    have ⟨h3, h4⟩ := hf a (budget - c) (by linarith)
    exact ⟨by linarith, by linarith⟩

theorem budgetBind_eq_some {α β : Type} {budget : ℝ}
    {m : ℝ → Option α × ℝ} {f : α → ℝ → Option β × ℝ} {y : β}
    (h : (budgetBind budget m f).1 = some y) :
    ∃ a, (m budget).1 = some a ∧ (f a (budget - (m budget).2)).1 = some y := by
  unfold budgetBind at h
  rcases hres : m budget with ⟨o, c⟩
  rw [hres] at h
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

theorem budgetBind_complete {α β : Type} {budget b₁ b₂ : ℝ}
    {m : ℝ → Option α × ℝ} {f : α → ℝ → Option β × ℝ} {a : α} {y : β}
    (hb : b₁ + b₂ ≤ budget)
    (hm : ∀ b, b₁ ≤ b → (m b).1 = some a ∧ (m b).2 ≤ b₁)
    (hf : ∀ b, b₂ ≤ b → (f a b).1 = some y ∧ (f a b).2 ≤ b₂)
    (hb₂ : 0 ≤ b₂) :
    (budgetBind budget m f).1 = some y ∧ (budgetBind budget m f).2 ≤ b₁ + b₂ := by
  have ⟨hm1, hm2⟩ := hm budget (by linarith)
  have ⟨hf1, hf2⟩ := hf (budget - (m budget).2) (by linarith)
  unfold budgetBind
  rcases hres : m budget with ⟨o, c⟩
  rw [hres] at hm1 hm2 hf1 hf2
  dsimp only at hm1 hm2 hf1 hf2
  subst hm1
  exact ⟨hf1, by linarith⟩

/-- Left fold of a budget-bounded step function over a list. -/
noncomputable def budgetFold {α σ : Type}
    (step : σ → α → ℝ → Option σ × ℝ) :
    List α → σ → ℝ → Option σ × ℝ
  | [], s, _ => (some s, 0)
  | x :: xs, s, budget =>
      budgetBind budget (step s x) fun s' rem ↦ budgetFold step xs s' rem

theorem budgetFold_cost_le {α σ : Type}
    (step : σ → α → ℝ → Option σ × ℝ)
    (hstep : ∀ s x b, 0 ≤ b → 0 ≤ (step s x b).2 ∧ (step s x b).2 ≤ b)
    (l : List α) (s : σ) {budget : ℝ} (hb : 0 ≤ budget) :
    0 ≤ (budgetFold step l s budget).2 ∧ (budgetFold step l s budget).2 ≤ budget := by
  induction l generalizing s budget with
  | nil => exact ⟨le_rfl, hb⟩
  | cons x xs ih =>
    exact budgetBind_cost_le hb (fun b hb' ↦ hstep s x b hb') (fun s' b hb' ↦ ih s' hb')

theorem budgetFold_sound {α σ : Type}
    (step : σ → α → ℝ → Option σ × ℝ) (fn : σ → α → σ)
    (hstep : ∀ s x b s', (step s x b).1 = some s' → s' = fn s x)
    (l : List α) (s : σ) {budget : ℝ} {sfin : σ}
    (h : (budgetFold step l s budget).1 = some sfin) :
    sfin = l.foldl fn s := by
  induction l generalizing s budget with
  | nil =>
    simp only [budgetFold, Option.some.injEq] at h
    exact h.symm
  | cons x xs ih =>
    obtain ⟨s', hs', hrest⟩ := budgetBind_eq_some h
    have heq := hstep s x budget s' hs'
    subst heq
    exact ih (fn s x) hrest

theorem budgetFold_complete {α σ : Type}
    (step : σ → α → ℝ → Option σ × ℝ) (fn : σ → α → σ) (costB : α → ℝ)
    (hcost_nn : ∀ x, 0 ≤ costB x)
    (hstep : ∀ s x b, costB x ≤ b → (step s x b).1 = some (fn s x) ∧ (step s x b).2 ≤ costB x)
    (l : List α) (s : σ) {budget : ℝ} (hb : (l.map costB).sum ≤ budget) :
    (budgetFold step l s budget).1 = some (l.foldl fn s) ∧
      (budgetFold step l s budget).2 ≤ (l.map costB).sum := by
  induction l generalizing s budget with
  | nil => exact ⟨rfl, le_rfl⟩
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.foldl_cons] at hb ⊢
    have htail_nn : 0 ≤ (xs.map costB).sum := List.sum_nonneg (by
      intro r hr; obtain ⟨y, _, rfl⟩ := List.mem_map.1 hr; exact hcost_nn y)
    exact budgetBind_complete hb (fun b hb' ↦ hstep s x b hb')
      (fun b hb' ↦ ih (fn s x) hb') htail_nn

/-- Exponential-doubling loop trying `ℓ = 0, 1, ..., maxIdx` with per-guess budget `attemptBudget`
and global remaining budget `budget` (`main.tex:544-548`). -/
noncomputable def doublingLoop {α : Type}
    (attempt : ℕ → ℝ → Option α × ℝ) (attemptBudget : ℕ → ℝ) :
    ℕ → ℕ → ℝ → Option α × ℝ
  | 0, _, _ => (none, 0)
  | fuel + 1, ℓ, budget =>
      let s := doublingGuess ℓ
      let b := min budget (attemptBudget s)
      let r := attempt s b
      match r.1 with
      | some a => (some a, r.2)
      | none =>
          let r2 := doublingLoop attempt attemptBudget fuel (ℓ + 1) (budget - r.2)
          (r2.1, r.2 + r2.2)

theorem doublingLoop_cost_le {α : Type}
    (attempt : ℕ → ℝ → Option α × ℝ) (attemptBudget : ℕ → ℝ)
    (hB_nn : ∀ s, 0 ≤ attemptBudget s)
    (hatt : ∀ s b, 0 ≤ b → 0 ≤ (attempt s b).2 ∧ (attempt s b).2 ≤ b)
    (fuel ℓ : ℕ) {budget : ℝ} (hb : 0 ≤ budget) :
    0 ≤ (doublingLoop attempt attemptBudget fuel ℓ budget).2 ∧
      (doublingLoop attempt attemptBudget fuel ℓ budget).2 ≤ budget := by
  induction fuel generalizing ℓ budget with
  | zero => exact ⟨le_rfl, hb⟩
  | succ fuel ih =>
    simp only [doublingLoop]
    have hmin_nn : 0 ≤ min budget (attemptBudget (doublingGuess ℓ)) :=
      le_min hb (hB_nn _)
    have ⟨h1, h2⟩ := hatt (doublingGuess ℓ) _ hmin_nn
    have h2' : (attempt (doublingGuess ℓ) (min budget (attemptBudget (doublingGuess ℓ)))).2 ≤
        budget := h2.trans (min_le_left _ _)
    cases hres : (attempt (doublingGuess ℓ) (min budget (attemptBudget (doublingGuess ℓ)))).1 with
    | some a => exact ⟨h1, h2'⟩
    | none =>
      have ⟨h3, h4⟩ := ih (ℓ + 1) (budget := budget -
        (attempt (doublingGuess ℓ) (min budget (attemptBudget (doublingGuess ℓ)))).2) (by linarith)
      exact ⟨by linarith, by linarith⟩

theorem doublingLoop_sound {α : Type}
    (attempt : ℕ → ℝ → Option α × ℝ) (attemptBudget : ℕ → ℝ) (target : α)
    (hatt : ∀ s b a, (attempt s b).1 = some a → a = target)
    (fuel ℓ : ℕ) {budget : ℝ} {a : α}
    (h : (doublingLoop attempt attemptBudget fuel ℓ budget).1 = some a) :
    a = target := by
  induction fuel generalizing ℓ budget with
  | zero => simp [doublingLoop] at h
  | succ fuel ih =>
    simp only [doublingLoop] at h
    cases hres : (attempt (doublingGuess ℓ) (min budget (attemptBudget (doublingGuess ℓ)))).1 with
    | some x =>
      rw [hres] at h
      have hxa : x = a := Option.some.inj h
      exact hxa ▸ hatt _ _ x hres
    | none =>
      rw [hres] at h
      exact ih (ℓ + 1) h

theorem doublingLoop_complete {α : Type}
    (attempt : ℕ → ℝ → Option α × ℝ) (attemptBudget : ℕ → ℝ) (target : α)
    (hB_nn : ∀ s, 0 ≤ attemptBudget s)
    (hatt_cost : ∀ s b, 0 ≤ b → 0 ≤ (attempt s b).2 ∧ (attempt s b).2 ≤ b)
    (hatt_sound : ∀ s b a, (attempt s b).1 = some a → a = target)
    (fuel ℓ ℓstar : ℕ) (hle : ℓ ≤ ℓstar) (hfuel : ℓstar - ℓ < fuel)
    (hstar : ∀ b, attemptBudget (doublingGuess ℓstar) ≤ b →
      (attempt (doublingGuess ℓstar) b).1 = some target ∧
        (attempt (doublingGuess ℓstar) b).2 ≤ attemptBudget (doublingGuess ℓstar))
    {budget : ℝ}
    (hbud : (∑ i ∈ Finset.Icc ℓ ℓstar, attemptBudget (doublingGuess i)) ≤ budget) :
    (doublingLoop attempt attemptBudget fuel ℓ budget).1 = some target ∧
      (doublingLoop attempt attemptBudget fuel ℓ budget).2 ≤
        ∑ i ∈ Finset.Icc ℓ ℓstar, attemptBudget (doublingGuess i) := by
  induction fuel generalizing ℓ budget with
  | zero => omega
  | succ fuel ih =>
    simp only [doublingLoop]
    have hBℓ_le_sum : attemptBudget (doublingGuess ℓ) ≤
        ∑ i ∈ Finset.Icc ℓ ℓstar, attemptBudget (doublingGuess i) :=
      Finset.single_le_sum (fun i _ ↦ hB_nn (doublingGuess i)) (Finset.mem_Icc.2 ⟨le_rfl, hle⟩)
    have hmin_eq : min budget (attemptBudget (doublingGuess ℓ)) =
        attemptBudget (doublingGuess ℓ) := min_eq_right (hBℓ_le_sum.trans hbud)
    rw [hmin_eq]
    have ⟨hc1, hc2⟩ := hatt_cost (doublingGuess ℓ) (attemptBudget (doublingGuess ℓ)) (hB_nn _)
    by_cases heq : ℓ = ℓstar
    · subst heq
      have ⟨hs1, hs2⟩ := hstar (attemptBudget (doublingGuess ℓ)) le_rfl
      rw [hs1]
      exact ⟨rfl, by simpa using hs2⟩
    · have hlt : ℓ < ℓstar := lt_of_le_of_ne hle heq
      have hIcc_split :
          ∑ i ∈ Finset.Icc ℓ ℓstar, attemptBudget (doublingGuess i) =
            attemptBudget (doublingGuess ℓ) +
              ∑ i ∈ Finset.Icc (ℓ + 1) ℓstar, attemptBudget (doublingGuess i) := by
        have hdisj : Disjoint ({ℓ} : Finset ℕ) (Finset.Icc (ℓ + 1) ℓstar) := by
          simp [Finset.disjoint_singleton_left]
        have hunion : {ℓ} ∪ Finset.Icc (ℓ + 1) ℓstar = Finset.Icc ℓ ℓstar := by
          ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]; omega
        rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]
      cases hres : (attempt (doublingGuess ℓ) (attemptBudget (doublingGuess ℓ))).1 with
      | some a =>
        have ha := hatt_sound _ _ a hres
        subst ha
        exact ⟨rfl, hc2.trans hBℓ_le_sum⟩
      | none =>
        have hrem : ∑ i ∈ Finset.Icc (ℓ + 1) ℓstar, attemptBudget (doublingGuess i) ≤
            budget - (attempt (doublingGuess ℓ) (attemptBudget (doublingGuess ℓ))).2 := by
          linarith
        have ⟨h1, h2⟩ := ih (ℓ + 1) (by omega) (by omega) hrem
        exact ⟨h1, by linarith⟩

/-! ### Block extrema helpers and 1D linear filtering -/

/-- Minimum value of coordinate `k` over a finite set of vectors (`0` if empty). -/
noncomputable def blockMinCoord {d : ℕ} (k : Fin d) (S : Finset (Fin d → ℕ)) : ℕ :=
  if h : S.Nonempty then (S.image (· k)).min' (h.image _) else 0

/-- Maximum value of coordinate `k` over a finite set of vectors (`0` if empty). -/
noncomputable def blockMaxCoord {d : ℕ} (k : Fin d) (S : Finset (Fin d → ℕ)) : ℕ :=
  if h : S.Nonempty then (S.image (· k)).max' (h.image _) else 0

theorem blockMinCoord_le {d : ℕ} (k : Fin d) {S : Finset (Fin d → ℕ)}
    {x : Fin d → ℕ} (hx : x ∈ S) : blockMinCoord k S ≤ x k := by
  have hne : S.Nonempty := ⟨x, hx⟩
  simp only [blockMinCoord, hne, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem (· k) hx)

theorem exists_eq_blockMinCoord {d : ℕ} (k : Fin d) {S : Finset (Fin d → ℕ)}
    (hne : S.Nonempty) : ∃ x ∈ S, x k = blockMinCoord k S := by
  simp only [blockMinCoord, hne, ↓reduceDIte]
  have hm := Finset.min'_mem (S.image (· k)) (hne.image _)
  exact Finset.mem_image.1 hm

theorem le_blockMaxCoord {d : ℕ} (k : Fin d) {S : Finset (Fin d → ℕ)}
    {x : Fin d → ℕ} (hx : x ∈ S) : x k ≤ blockMaxCoord k S := by
  have hne : S.Nonempty := ⟨x, hx⟩
  simp only [blockMaxCoord, hne, ↓reduceDIte]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem (· k) hx)

theorem exists_eq_blockMaxCoord {d : ℕ} (k : Fin d) {S : Finset (Fin d → ℕ)}
    (hne : S.Nonempty) : ∃ x ∈ S, x k = blockMaxCoord k S := by
  simp only [blockMaxCoord, hne, ↓reduceDIte]
  have hm := Finset.max'_mem (S.image (· k)) (hne.image _)
  exact Finset.mem_image.1 hm

theorem isPartiallyRelevant_iff_min {d k : ℕ} {hk : k < d} {A B : Finset (Fin d → ℕ)}
    {t g : ℕ} (P : CoordPartition d k hk A B t g)
    {i j : ℕ} (hi : i < P.blocksA.length) (hj : j < P.blocksB.length) :
    P.IsPartiallyRelevant i j hi hj ↔
      blockMinCoord ⟨k, hk⟩ P.blocksA[i] + blockMinCoord ⟨k, hk⟩ P.blocksB[j] ≤ t := by
  constructor
  · rintro ⟨a, ha, b, hb, hle⟩
    have h1 := blockMinCoord_le ⟨k, hk⟩ ha
    have h2 := blockMinCoord_le ⟨k, hk⟩ hb
    omega
  · intro hle
    obtain ⟨a, ha, ha_eq⟩ := exists_eq_blockMinCoord ⟨k, hk⟩ (P.nonemptyA i hi)
    obtain ⟨b, hb, hb_eq⟩ := exists_eq_blockMinCoord ⟨k, hk⟩ (P.nonemptyB j hj)
    exact ⟨a, ha, b, hb, by omega⟩

theorem isTotallyRelevant_iff_max {d k : ℕ} {hk : k < d} {A B : Finset (Fin d → ℕ)}
    {t g : ℕ} (P : CoordPartition d k hk A B t g)
    {i j : ℕ} (hi : i < P.blocksA.length) (hj : j < P.blocksB.length) :
    P.IsTotallyRelevant i j hi hj ↔
      blockMaxCoord ⟨k, hk⟩ P.blocksA[i] + blockMaxCoord ⟨k, hk⟩ P.blocksB[j] ≤ t := by
  constructor
  · intro hall
    obtain ⟨a, ha, ha_eq⟩ := exists_eq_blockMaxCoord ⟨k, hk⟩ (P.nonemptyA i hi)
    obtain ⟨b, hb, hb_eq⟩ := exists_eq_blockMaxCoord ⟨k, hk⟩ (P.nonemptyB j hj)
    have := hall a ha b hb
    omega
  · intro hle a ha b hb
    have h1 := le_blockMaxCoord ⟨k, hk⟩ ha
    have h2 := le_blockMaxCoord ⟨k, hk⟩ hb
    omega


theorem foldl_union_pairs_eq {d k : ℕ} {hk : k < d} {A B : Finset (Fin d → ℕ)}
    {t g : ℕ} (P : CoordPartition d k hk A B t g) :
    let pairs := (List.finRange P.blocksA.length).flatMap fun i ↦
      (List.finRange P.blocksB.length).map fun j ↦ (i, j)
    let fn : Finset (Fin d → ℕ) → Fin P.blocksA.length × Fin P.blocksB.length →
        Finset (Fin d → ℕ) := fun acc ij ↦
      let Ai := P.blocksA[ij.1.val]'ij.1.isLt
      let Bj := P.blocksB[ij.2.val]'ij.2.isLt
      if blockMinCoord ⟨k, hk⟩ Ai + blockMinCoord ⟨k, hk⟩ Bj > t then acc
      else if blockMaxCoord ⟨k, hk⟩ Ai + blockMaxCoord ⟨k, hk⟩ Bj ≤ t then
        acc ∪ prefixRestrict d k t (Ai + Bj)
      else
        acc ∪ prefixRestrict d (k + 1) t (Ai + Bj)
    pairs.foldl fn ∅ = prefixRestrict d (k + 1) t (A + B) := by
  dsimp only
  set pairs := (List.finRange P.blocksA.length).flatMap fun i ↦
    (List.finRange P.blocksB.length).map fun j ↦ (i, j)
  set contrib : Fin P.blocksA.length × Fin P.blocksB.length → Finset (Fin d → ℕ) := fun ij ↦
    let Ai := P.blocksA[ij.1.val]'ij.1.isLt
    let Bj := P.blocksB[ij.2.val]'ij.2.isLt
    if blockMinCoord ⟨k, hk⟩ Ai + blockMinCoord ⟨k, hk⟩ Bj > t then ∅
    else if blockMaxCoord ⟨k, hk⟩ Ai + blockMaxCoord ⟨k, hk⟩ Bj ≤ t then
      prefixRestrict d k t (Ai + Bj)
    else
      prefixRestrict d (k + 1) t (Ai + Bj)
  have hfold_eq : ∀ (l : List (Fin P.blocksA.length × Fin P.blocksB.length))
      (acc : Finset (Fin d → ℕ)),
      l.foldl (fun a ij ↦
        let Ai := P.blocksA[ij.1.val]'ij.1.isLt
        let Bj := P.blocksB[ij.2.val]'ij.2.isLt
        if blockMinCoord ⟨k, hk⟩ Ai + blockMinCoord ⟨k, hk⟩ Bj > t then a
        else if blockMaxCoord ⟨k, hk⟩ Ai + blockMaxCoord ⟨k, hk⟩ Bj ≤ t then
          a ∪ prefixRestrict d k t (Ai + Bj)
        else
          a ∪ prefixRestrict d (k + 1) t (Ai + Bj)) acc =
      acc ∪ (l.map contrib).foldr (· ∪ ·) ∅ := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons ij ls ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.foldr_cons]
      rw [ih]
      dsimp only [contrib]
      split_ifs <;> simp [Finset.union_assoc]
  rw [hfold_eq, Finset.empty_union]
  have hmem_foldr : ∀ (l : List (Fin P.blocksA.length × Fin P.blocksB.length)) (z : Fin d → ℕ),
      z ∈ (l.map contrib).foldr (· ∪ ·) ∅ ↔ ∃ ij ∈ l, z ∈ contrib ij := by
    intro l z
    induction l with
    | nil => simp
    | cons ij ls ih => simp [ih]
  ext z
  rw [hmem_foldr]
  constructor
  · rintro ⟨⟨i, j⟩, _, hz⟩
    dsimp only [contrib] at hz
    split_ifs at hz with hgt htot
    · simp at hz
    · have htr : P.IsTotallyRelevant i.val j.val i.isLt j.isLt :=
        (isTotallyRelevant_iff_max P i.isLt j.isLt).2 htot
      exact P.totallyRelevant_subset htr hz
    · obtain ⟨hadd, hle⟩ := mem_prefixRestrict_iff.1 hz
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 hadd
      exact mem_prefixRestrict_iff.2
        ⟨Finset.add_mem_add (P.blockA_subset i.isLt ha) (P.blockB_subset j.isLt hb), hle⟩
  · intro hz
    obtain ⟨hadd, hle⟩ := mem_prefixRestrict_iff.1 hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 hadd
    obtain ⟨i, hi, hai⟩ := (P.mem_A_iff a).1 ha
    obtain ⟨j, hj, hbj⟩ := (P.mem_B_iff b).1 hb
    refine ⟨(⟨i, hi⟩, ⟨j, hj⟩), ?_, ?_⟩
    · dsimp only [pairs]
      rw [List.mem_flatMap]
      exact ⟨⟨i, hi⟩, List.mem_finRange _, List.mem_map.2 ⟨⟨j, hj⟩, List.mem_finRange _, rfl⟩⟩
    · dsimp only [contrib]
      have hpr : P.IsPartiallyRelevant i j hi hj :=
        ⟨a, hai, b, hbj, hle ⟨k, hk⟩ (Nat.lt_succ_self k)⟩
      have hmin : blockMinCoord ⟨k, hk⟩ P.blocksA[i] + blockMinCoord ⟨k, hk⟩ P.blocksB[j] ≤ t :=
        (isPartiallyRelevant_iff_min P hi hj).1 hpr
      have hnotgt : ¬blockMinCoord ⟨k, hk⟩ P.blocksA[i] + blockMinCoord ⟨k, hk⟩ P.blocksB[j] > t :=
        by omega
      simp only [hnotgt, ↓reduceIte]
      split_ifs
      · exact mem_prefixRestrict_iff.2 ⟨Finset.add_mem_add hai hbj,
          fun r hr ↦ hle r (Nat.lt_succ_of_lt hr)⟩
      · exact mem_prefixRestrict_iff.2 ⟨Finset.add_mem_add hai hbj, hle⟩


/-! ### Chain-summation bound for Branch 2 -/

private theorem sum_fin_list_card {d : ℕ} (l : List (Finset (Fin d → ℕ))) :
    ∑ i : Fin l.length, (l[i.val]'i.isLt).card = (l.map Finset.card).sum := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp

private theorem chain_bnd_one {d k : ℕ} {hk : k < d} {A B : Finset (Fin d → ℕ)}
    {t g : ℕ} (P : CoordPartition d k hk A B t g) (hg : 1 ≤ g) (hga : g ≤ A.card)
    (Δ : ℕ) :
    let Δfn : Fin P.blocksA.length × Fin P.blocksB.length → ℕ :=
      fun ij ↦ ij.1.val + P.blocksB.length - ij.2.val
    let bndTerm : Fin P.blocksA.length × Fin P.blocksB.length → ℝ := fun ij ↦
      let Ai := P.blocksA[ij.1.val]'ij.1.isLt
      let Bj := P.blocksB[ij.2.val]'ij.2.isLt
      if ¬(blockMinCoord ⟨k, hk⟩ Ai + blockMinCoord ⟨k, hk⟩ Bj > t) ∧
          ¬(blockMaxCoord ⟨k, hk⟩ Ai + blockMaxCoord ⟨k, hk⟩ Bj ≤ t) then
        ((Ai.card * Bj.card + 1 : ℕ) : ℝ)
      else 0
    ∑ ij ∈ (Finset.univ : Finset (Fin P.blocksA.length × Fin P.blocksB.length)).filter
        (fun ij ↦ Δfn ij = Δ), bndTerm ij ≤
      84 * ((A.card : ℝ) * (B.card : ℝ)) / ((g : ℝ) * (g : ℝ)) +
        14 * (A.card : ℝ) / (g : ℝ) + 1 := by
  dsimp only
  have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.2 (by omega)
  set Δfn : Fin P.blocksA.length × Fin P.blocksB.length → ℕ :=
    fun ij ↦ ij.1.val + P.blocksB.length - ij.2.val
  set S_b := ((Finset.univ : Finset (Fin P.blocksA.length × Fin P.blocksB.length)).filter
      (fun ij ↦ Δfn ij = Δ)).filter fun ij ↦
    ¬(blockMinCoord ⟨k, hk⟩ (P.blocksA[ij.1.val]'ij.1.isLt) +
        blockMinCoord ⟨k, hk⟩ (P.blocksB[ij.2.val]'ij.2.isLt) > t) ∧
      ¬(blockMaxCoord ⟨k, hk⟩ (P.blocksA[ij.1.val]'ij.1.isLt) +
          blockMaxCoord ⟨k, hk⟩ (P.blocksB[ij.2.val]'ij.2.isLt) ≤ t)
  have hsum_Sb : ∑ ij ∈ (Finset.univ : Finset (Fin P.blocksA.length × Fin P.blocksB.length)).filter
      (fun ij ↦ Δfn ij = Δ),
      (if ¬(blockMinCoord ⟨k, hk⟩ (P.blocksA[ij.1.val]'ij.1.isLt) +
          blockMinCoord ⟨k, hk⟩ (P.blocksB[ij.2.val]'ij.2.isLt) > t) ∧
        ¬(blockMaxCoord ⟨k, hk⟩ (P.blocksA[ij.1.val]'ij.1.isLt) +
          blockMaxCoord ⟨k, hk⟩ (P.blocksB[ij.2.val]'ij.2.isLt) ≤ t) then
        (((P.blocksA[ij.1.val]'ij.1.isLt).card * (P.blocksB[ij.2.val]'ij.2.isLt).card + 1 : ℕ) : ℝ)
      else 0) =
      ∑ ij ∈ S_b, (((P.blocksA[ij.1.val]'ij.1.isLt).card *
        (P.blocksB[ij.2.val]'ij.2.isLt).card + 1 : ℕ) : ℝ) := by
    exact (Finset.sum_filter _ _).symm
  rw [hsum_Sb]
  have hSb_card : S_b.card ≤ 1 := by
    refine Finset.card_le_one.2 fun ij₁ h₁ ij₂ h₂ ↦ ?_
    obtain ⟨h₁f, h₁p, h₁nt⟩ := Finset.mem_filter.1 h₁
    obtain ⟨h₂f, h₂p, h₂nt⟩ := Finset.mem_filter.1 h₂
    have hΔ₁ := (Finset.mem_filter.1 h₁f).2
    have hΔ₂ := (Finset.mem_filter.1 h₂f).2
    have hch : (ij₁.1.val : ℤ) - (ij₁.2.val : ℤ) = (ij₂.1.val : ℤ) - (ij₂.2.val : ℤ) := by
      dsimp only [Δfn] at hΔ₁ hΔ₂
      have := ij₁.2.isLt; have := ij₂.2.isLt; omega
    have hp₁ : P.IsPartiallyRelevant ij₁.1.val ij₁.2.val ij₁.1.isLt ij₁.2.isLt :=
      (isPartiallyRelevant_iff_min P ij₁.1.isLt ij₁.2.isLt).2 (by omega)
    have hnt₁ : ¬P.IsTotallyRelevant ij₁.1.val ij₁.2.val ij₁.1.isLt ij₁.2.isLt := by
      rwa [isTotallyRelevant_iff_max P ij₁.1.isLt ij₁.2.isLt]
    have hp₂ : P.IsPartiallyRelevant ij₂.1.val ij₂.2.val ij₂.1.isLt ij₂.2.isLt :=
      (isPartiallyRelevant_iff_min P ij₂.1.isLt ij₂.2.isLt).2 (by omega)
    have hnt₂ : ¬P.IsTotallyRelevant ij₂.1.val ij₂.2.val ij₂.1.isLt ij₂.2.isLt := by
      rwa [isTotallyRelevant_iff_max P ij₂.1.isLt ij₂.2.isLt]
    obtain ⟨hi, hj⟩ := P.chain_at_most_one_boundary hch hp₁ hnt₁ hp₂ hnt₂
    exact Prod.ext (Fin.ext hi) (Fin.ext hj)
  rcases Finset.eq_empty_or_nonempty S_b with hSb0 | ⟨ij, hij⟩
  · rw [hSb0, Finset.sum_empty]; positivity
  · have hSb_sing : S_b = {ij} := Finset.eq_singleton_iff_unique_mem.2
      ⟨hij, fun ij' hij' ↦ Finset.card_le_one.1 hSb_card ij' hij' ij hij⟩
    rw [hSb_sing, Finset.sum_singleton]
    obtain ⟨_, h₁p, h₁nt⟩ := Finset.mem_filter.1 hij
    have hp : P.IsPartiallyRelevant ij.1.val ij.2.val ij.1.isLt ij.2.isLt :=
      (isPartiallyRelevant_iff_min P ij.1.isLt ij.2.isLt).2 (by omega)
    have hnt : ¬P.IsTotallyRelevant ij.1.val ij.2.val ij.1.isLt ij.2.isLt := by
      rwa [isTotallyRelevant_iff_max P ij.1.isLt ij.2.isLt]
    have hBj_light := P.boundary_is_light hp hnt
    have hBj_r : ((P.blocksB[ij.2.val]'ij.2.isLt).card : ℝ) ≤ 12 * (B.card : ℝ) / (g : ℝ) + 2 := by
      have h1 : ((12 * B.card / g : ℕ) : ℝ) ≤ 12 * (B.card : ℝ) / (g : ℝ) := by
        rw [le_div_iff₀ hg_pos]
        exact_mod_cast Nat.div_mul_le_self (12 * B.card) g
      have h2 : ((P.blocksB[ij.2.val]'ij.2.isLt).card : ℝ) ≤ ((12 * B.card / g : ℕ) : ℝ) + 2 := by
        exact_mod_cast hBj_light
      linarith
    have hAi_r : ((P.blocksA[ij.1.val]'ij.1.isLt).card : ℝ) ≤ 7 * (A.card : ℝ) / (g : ℝ) := by
      have h1 : ((6 * A.card / g : ℕ) : ℝ) ≤ 6 * (A.card : ℝ) / (g : ℝ) := by
        rw [le_div_iff₀ hg_pos]
        exact_mod_cast Nat.div_mul_le_self (6 * A.card) g
      have h3 : (1 : ℝ) ≤ (A.card : ℝ) / (g : ℝ) := by
        rw [one_le_div hg_pos]; exact_mod_cast hga
      have h2 : ((P.blocksA[ij.1.val]'ij.1.isLt).card : ℝ) ≤ ((6 * A.card / g : ℕ) : ℝ) + 1 := by
        exact_mod_cast P.prop3 ij.1.val ij.1.isLt
      have h4 : 6 * (A.card : ℝ) / (g : ℝ) + (A.card : ℝ) / (g : ℝ) =
          7 * (A.card : ℝ) / (g : ℝ) := by ring
      linarith
    push_cast
    have hprod : ((P.blocksA[ij.1.val]'ij.1.isLt).card : ℝ) *
        ((P.blocksB[ij.2.val]'ij.2.isLt).card : ℝ) ≤
        (7 * (A.card : ℝ) / (g : ℝ)) * (12 * (B.card : ℝ) / (g : ℝ) + 2) :=
      mul_le_mul hAi_r hBj_r (Nat.cast_nonneg _) (by positivity)
    have hring : (7 * (A.card : ℝ) / (g : ℝ)) * (12 * (B.card : ℝ) / (g : ℝ) + 2) =
        84 * ((A.card : ℝ) * (B.card : ℝ)) / ((g : ℝ) * (g : ℝ)) +
          14 * (A.card : ℝ) / (g : ℝ) := by ring
    linarith

private theorem chain_tot_one {d k : ℕ} {hk : k < d} {A B : Finset (Fin d → ℕ)}
    {t g s : ℕ} (P : CoordPartition d k hk A B t g)
    (hg : 1 ≤ g) (hga : g ≤ A.card) (hs : (prefixRestrict d (k + 1) t (A + B)).card ≤ s)
    (Δ : ℕ) :
    let Δfn : Fin P.blocksA.length × Fin P.blocksB.length → ℕ :=
      fun ij ↦ ij.1.val + P.blocksB.length - ij.2.val
    let S_t := ((Finset.univ : Finset (Fin P.blocksA.length × Fin P.blocksB.length)).filter
        (fun ij ↦ Δfn ij = Δ)).filter fun ij ↦
      ¬(blockMinCoord ⟨k, hk⟩ (P.blocksA[ij.1.val]'ij.1.isLt) +
          blockMinCoord ⟨k, hk⟩ (P.blocksB[ij.2.val]'ij.2.isLt) > t) ∧
        (blockMaxCoord ⟨k, hk⟩ (P.blocksA[ij.1.val]'ij.1.isLt) +
            blockMaxCoord ⟨k, hk⟩ (P.blocksB[ij.2.val]'ij.2.isLt) ≤ t)
    ∑ ij ∈ S_t, prefixPhi k (P.blocksA[ij.1.val]'ij.1.isLt).card
        (P.blocksB[ij.2.val]'ij.2.isLt).card
        (prefixRestrict d k t
          ((P.blocksA[ij.1.val]'ij.1.isLt) + (P.blocksB[ij.2.val]'ij.2.isLt))).card ≤
      2 * (A.card : ℝ) + (B.card : ℝ) +
        7 * ((A.card : ℝ) * (B.card : ℝ) / (g : ℝ)) ^ (1 - 1 / ((k : ℝ) + 1)) *
          (s : ℝ) ^ (1 / ((k : ℝ) + 1)) := by
  dsimp only
  have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.2 (by omega)
  set Δfn : Fin P.blocksA.length × Fin P.blocksB.length → ℕ :=
    fun ij ↦ ij.1.val + P.blocksB.length - ij.2.val
  set S_t := ((Finset.univ : Finset (Fin P.blocksA.length × Fin P.blocksB.length)).filter
      (fun ij ↦ Δfn ij = Δ)).filter fun ij ↦
    ¬(blockMinCoord ⟨k, hk⟩ (P.blocksA[ij.1.val]'ij.1.isLt) +
        blockMinCoord ⟨k, hk⟩ (P.blocksB[ij.2.val]'ij.2.isLt) > t) ∧
      (blockMaxCoord ⟨k, hk⟩ (P.blocksA[ij.1.val]'ij.1.isLt) +
          blockMaxCoord ⟨k, hk⟩ (P.blocksB[ij.2.val]'ij.2.isLt) ≤ t)
  have hAi_bound : ∀ i : Fin P.blocksA.length,
      ((P.blocksA[i.val]'i.isLt).card : ℝ) ≤ 7 * (A.card : ℝ) / (g : ℝ) := by
    intro i
    have h1 : ((6 * A.card / g : ℕ) : ℝ) ≤ 6 * (A.card : ℝ) / (g : ℝ) := by
      rw [le_div_iff₀ hg_pos]; exact_mod_cast Nat.div_mul_le_self (6 * A.card) g
    have h3 : (1 : ℝ) ≤ (A.card : ℝ) / (g : ℝ) := by
      rw [one_le_div hg_pos]; exact_mod_cast hga
    have h2 : ((P.blocksA[i.val]'i.isLt).card : ℝ) ≤ ((6 * A.card / g : ℕ) : ℝ) + 1 := by
      exact_mod_cast P.prop3 i.val i.isLt
    have h4 : 6 * (A.card : ℝ) / (g : ℝ) + (A.card : ℝ) / (g : ℝ) =
        7 * (A.card : ℝ) / (g : ℝ) := by ring
    linarith
  have hinj1 : Set.InjOn Prod.fst (S_t : Set (Fin P.blocksA.length × Fin P.blocksB.length)) := by
    intro ij₁ h₁ ij₂ h₂ heq
    have hΔ₁ := (Finset.mem_filter.1 (Finset.mem_filter.1 h₁).1).2
    have hΔ₂ := (Finset.mem_filter.1 (Finset.mem_filter.1 h₂).1).2
    dsimp only [Δfn] at hΔ₁ hΔ₂
    have h1v : ij₁.1.val = ij₂.1.val := congrArg Fin.val heq
    have h2v : ij₁.2.val = ij₂.2.val := by have := ij₁.2.isLt; have := ij₂.2.isLt; omega
    exact Prod.ext heq (Fin.ext h2v)
  have hinj2 : Set.InjOn Prod.snd (S_t : Set (Fin P.blocksA.length × Fin P.blocksB.length)) := by
    intro ij₁ h₁ ij₂ h₂ heq
    have hΔ₁ := (Finset.mem_filter.1 (Finset.mem_filter.1 h₁).1).2
    have hΔ₂ := (Finset.mem_filter.1 (Finset.mem_filter.1 h₂).1).2
    dsimp only [Δfn] at hΔ₁ hΔ₂
    have h2v : ij₁.2.val = ij₂.2.val := congrArg Fin.val heq
    have h1v : ij₁.1.val = ij₂.1.val := by have := ij₁.2.isLt; have := ij₂.2.isLt; omega
    exact Prod.ext (Fin.ext h1v) heq
  have hsumA_le : ∑ ij ∈ S_t, ((P.blocksA[ij.1.val]'ij.1.isLt).card : ℝ) ≤ (A.card : ℝ) := by
    have h1 : ∑ ij ∈ S_t, (P.blocksA[ij.1.val]'ij.1.isLt).card ≤ A.card := by
      calc
        ∑ ij ∈ S_t, (P.blocksA[ij.1.val]'ij.1.isLt).card
          = ∑ i ∈ S_t.image Prod.fst, (P.blocksA[i.val]'i.isLt).card := by
            rw [Finset.sum_image (fun x hx y hy hxy ↦ hinj1 hx hy hxy)]
        _ ≤ ∑ i : Fin P.blocksA.length, (P.blocksA[i.val]'i.isLt).card :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        _ = (P.blocksA.map Finset.card).sum := sum_fin_list_card P.blocksA
        _ = A.card := P.sum_card_blocksA
    exact_mod_cast h1
  have hsumB_le : ∑ ij ∈ S_t, ((P.blocksB[ij.2.val]'ij.2.isLt).card : ℝ) ≤ (B.card : ℝ) := by
    have h1 : ∑ ij ∈ S_t, (P.blocksB[ij.2.val]'ij.2.isLt).card ≤ B.card := by
      calc
        ∑ ij ∈ S_t, (P.blocksB[ij.2.val]'ij.2.isLt).card
          = ∑ j ∈ S_t.image Prod.snd, (P.blocksB[j.val]'j.isLt).card := by
            rw [Finset.sum_image (fun x hx y hy hxy ↦ hinj2 hx hy hxy)]
        _ ≤ ∑ j : Fin P.blocksB.length, (P.blocksB[j.val]'j.isLt).card :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        _ = (P.blocksB.map Finset.card).sum := sum_fin_list_card P.blocksB
        _ = B.card := P.sum_card_blocksB
    exact_mod_cast h1
  have hsum1_le : ∑ _ ∈ S_t, (1 : ℝ) ≤ ∑ ij ∈ S_t, ((P.blocksA[ij.1.val]'ij.1.isLt).card : ℝ) :=
    Finset.sum_le_sum fun ij _ ↦ by exact_mod_cast (P.nonemptyA ij.1.val ij.1.isLt).card_pos
  have hsumC_le : ∑ ij ∈ S_t,
      ((prefixRestrict d k t
        ((P.blocksA[ij.1.val]'ij.1.isLt) + (P.blocksB[ij.2.val]'ij.2.isLt))).card : ℝ) ≤
      (s : ℝ) := by
    have hdisj : (S_t : Set (Fin P.blocksA.length × Fin P.blocksB.length)).PairwiseDisjoint
        (fun ij ↦ prefixRestrict d k t
          ((P.blocksA[ij.1.val]'ij.1.isLt) + (P.blocksB[ij.2.val]'ij.2.isLt))) := by
      intro ij₁ h₁ ij₂ h₂ hne
      have hΔ₁ := (Finset.mem_filter.1 (Finset.mem_filter.1 h₁).1).2
      have hΔ₂ := (Finset.mem_filter.1 (Finset.mem_filter.1 h₂).1).2
      dsimp only [Δfn] at hΔ₁ hΔ₂
      have hch : (ij₁.1.val : ℤ) - (ij₁.2.val : ℤ) = (ij₂.1.val : ℤ) - (ij₂.2.val : ℤ) := by
        have := ij₁.2.isLt; have := ij₂.2.isLt; omega
      have hi_ne : ij₁.1.val ≠ ij₂.1.val := fun heq ↦ hne (hinj1 h₁ h₂ (Fin.ext heq))
      exact P.chain_sumsets_disjoint hch hi_ne
    have hsub : S_t.biUnion (fun ij ↦
        prefixRestrict d k t
          ((P.blocksA[ij.1.val]'ij.1.isLt) + (P.blocksB[ij.2.val]'ij.2.isLt))) ⊆
        prefixRestrict d (k + 1) t (A + B) := by
      intro z hz
      obtain ⟨ij, hij, hz'⟩ := Finset.mem_biUnion.1 hz
      have htot : P.IsTotallyRelevant ij.1.val ij.2.val ij.1.isLt ij.2.isLt :=
        (isTotallyRelevant_iff_max P ij.1.isLt ij.2.isLt).2 (Finset.mem_filter.1 hij).2.2
      exact P.totallyRelevant_subset htot hz'
    have hnat : ∑ ij ∈ S_t,
        (prefixRestrict d k t
          ((P.blocksA[ij.1.val]'ij.1.isLt) + (P.blocksB[ij.2.val]'ij.2.isLt))).card ≤ s := by
      rw [← Finset.card_biUnion hdisj]
      exact (Finset.card_le_card hsub).trans hs
    exact_mod_cast hnat
  have hsumAB_le : ∑ ij ∈ S_t,
      ((P.blocksA[ij.1.val]'ij.1.isLt).card : ℝ) *
        ((P.blocksB[ij.2.val]'ij.2.isLt).card : ℝ) ≤
      7 * ((A.card : ℝ) * (B.card : ℝ) / (g : ℝ)) := by
    calc
      ∑ ij ∈ S_t, ((P.blocksA[ij.1.val]'ij.1.isLt).card : ℝ) *
          ((P.blocksB[ij.2.val]'ij.2.isLt).card : ℝ)
        ≤ ∑ ij ∈ S_t, (7 * (A.card : ℝ) / (g : ℝ)) *
            ((P.blocksB[ij.2.val]'ij.2.isLt).card : ℝ) :=
          Finset.sum_le_sum fun ij _ ↦ mul_le_mul_of_nonneg_right (hAi_bound ij.1)
            (Nat.cast_nonneg _)
      _ = (7 * (A.card : ℝ) / (g : ℝ)) *
          ∑ ij ∈ S_t, ((P.blocksB[ij.2.val]'ij.2.isLt).card : ℝ) := (Finset.mul_sum ..).symm
      _ ≤ (7 * (A.card : ℝ) / (g : ℝ)) * (B.card : ℝ) :=
          mul_le_mul_of_nonneg_left hsumB_le (by positivity)
      _ = 7 * ((A.card : ℝ) * (B.card : ℝ) / (g : ℝ)) := by ring
  have hholder := holder_sum_rpow S_t k
    (fun ij ↦ ((P.blocksA[ij.1.val]'ij.1.isLt).card : ℝ) *
      ((P.blocksB[ij.2.val]'ij.2.isLt).card : ℝ))
    (fun ij ↦ ((prefixRestrict d k t
      ((P.blocksA[ij.1.val]'ij.1.isLt) + (P.blocksB[ij.2.val]'ij.2.isLt))).card : ℝ))
    (fun _ _ ↦ by positivity) (fun _ _ ↦ Nat.cast_nonneg _)
  have hp_nn : 0 ≤ 1 - 1 / ((k : ℝ) + 1) := by
    have : 1 / ((k : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    linarith
  have hp_le1 : 1 - 1 / ((k : ℝ) + 1) ≤ 1 := by
    have : 0 ≤ 1 / ((k : ℝ) + 1) := by positivity
    linarith
  have h7pow : (7 : ℝ) ^ (1 - 1 / ((k : ℝ) + 1)) ≤ 7 := by
    calc
      (7 : ℝ) ^ (1 - 1 / ((k : ℝ) + 1)) ≤ (7 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hp_le1
      _ = 7 := Real.rpow_one 7
  have hholder' : ∑ ij ∈ S_t,
      (((P.blocksA[ij.1.val]'ij.1.isLt).card : ℝ) *
        ((P.blocksB[ij.2.val]'ij.2.isLt).card : ℝ)) ^ (1 - 1 / ((k : ℝ) + 1)) *
      ((prefixRestrict d k t
        ((P.blocksA[ij.1.val]'ij.1.isLt) + (P.blocksB[ij.2.val]'ij.2.isLt))).card : ℝ) ^
        (1 / ((k : ℝ) + 1)) ≤
      7 * ((A.card : ℝ) * (B.card : ℝ) / (g : ℝ)) ^ (1 - 1 / ((k : ℝ) + 1)) *
        (s : ℝ) ^ (1 / ((k : ℝ) + 1)) := by
    have h1 : (∑ ij ∈ S_t, ((P.blocksA[ij.1.val]'ij.1.isLt).card : ℝ) *
        ((P.blocksB[ij.2.val]'ij.2.isLt).card : ℝ)) ^ (1 - 1 / ((k : ℝ) + 1)) ≤
        (7 * ((A.card : ℝ) * (B.card : ℝ) / (g : ℝ))) ^ (1 - 1 / ((k : ℝ) + 1)) :=
      Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hsumAB_le hp_nn
    have h2 : (∑ ij ∈ S_t, ((prefixRestrict d k t
        ((P.blocksA[ij.1.val]'ij.1.isLt) + (P.blocksB[ij.2.val]'ij.2.isLt))).card : ℝ)) ^
          (1 / ((k : ℝ) + 1)) ≤ (s : ℝ) ^ (1 / ((k : ℝ) + 1)) :=
      Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hsumC_le (by positivity)
    have hABg_nn : 0 ≤ (A.card : ℝ) * (B.card : ℝ) / (g : ℝ) := by positivity
    have h3 : (7 * ((A.card : ℝ) * (B.card : ℝ) / (g : ℝ))) ^ (1 - 1 / ((k : ℝ) + 1)) ≤
        7 * ((A.card : ℝ) * (B.card : ℝ) / (g : ℝ)) ^ (1 - 1 / ((k : ℝ) + 1)) := by
      rw [Real.mul_rpow (by norm_num) hABg_nn]
      exact mul_le_mul_of_nonneg_right h7pow (Real.rpow_nonneg hABg_nn _)
    exact hholder.trans (mul_le_mul (h1.trans h3) h2 (by positivity) (by positivity))
  have hsplit_phi : ∑ ij ∈ S_t, prefixPhi k (P.blocksA[ij.1.val]'ij.1.isLt).card
      (P.blocksB[ij.2.val]'ij.2.isLt).card
      (prefixRestrict d k t
        ((P.blocksA[ij.1.val]'ij.1.isLt) + (P.blocksB[ij.2.val]'ij.2.isLt))).card =
      (∑ ij ∈ S_t, ((P.blocksA[ij.1.val]'ij.1.isLt).card : ℝ)) +
      (∑ ij ∈ S_t, ((P.blocksB[ij.2.val]'ij.2.isLt).card : ℝ)) +
      (∑ _ ∈ S_t, (1 : ℝ)) +
      (∑ ij ∈ S_t, (((P.blocksA[ij.1.val]'ij.1.isLt).card : ℝ) *
          ((P.blocksB[ij.2.val]'ij.2.isLt).card : ℝ)) ^ (1 - 1 / ((k : ℝ) + 1)) *
        ((prefixRestrict d k t
          ((P.blocksA[ij.1.val]'ij.1.isLt) + (P.blocksB[ij.2.val]'ij.2.isLt))).card : ℝ) ^
          (1 / ((k : ℝ) + 1))) := by
    simp only [prefixPhi, Finset.sum_add_distrib]
  rw [hsplit_phi]
  linarith

/-- Chain-summation bound over all block pairs `(i, j)` in a `CoordPartition`
(`main.tex:526-538`). -/
theorem chain_sum_bound {d k : ℕ} {hk : k < d} {A B : Finset (Fin d → ℕ)}
    {t g s : ℕ} (P : CoordPartition d k hk A B t g)
    (hg : 1 ≤ g) (hga : g ≤ A.card) (hs : (prefixRestrict d (k + 1) t (A + B)).card ≤ s)
    (K : ℝ) (hK : 1 ≤ K) :
    let pairs := (List.finRange P.blocksA.length).flatMap fun i ↦
      (List.finRange P.blocksB.length).map fun j ↦ (i, j)
    let stepB : Fin P.blocksA.length × Fin P.blocksB.length → ℝ := fun ij ↦
      let Ai := P.blocksA[ij.1.val]'ij.1.isLt
      let Bj := P.blocksB[ij.2.val]'ij.2.isLt
      1 + if blockMinCoord ⟨k, hk⟩ Ai + blockMinCoord ⟨k, hk⟩ Bj > t then 0
          else if blockMaxCoord ⟨k, hk⟩ Ai + blockMaxCoord ⟨k, hk⟩ Bj ≤ t then
            K * prefixPhi k Ai.card Bj.card (prefixRestrict d k t (Ai + Bj)).card +
              (((prefixRestrict d k t (Ai + Bj)).card + 1 : ℕ) : ℝ)
          else
            ((Ai.card * Bj.card + 1 : ℕ) : ℝ)
    (pairs.map stepB).sum ≤
      (g : ℝ) * (g : ℝ) +
      2 * (g : ℝ) * (84 * ((A.card : ℝ) * (B.card : ℝ)) / ((g : ℝ) * (g : ℝ)) +
        14 * (A.card : ℝ) / (g : ℝ) + 1) +
      (K + 2) * (2 * (g : ℝ)) * (2 * (A.card : ℝ) + (B.card : ℝ) +
        7 * ((A.card : ℝ) * (B.card : ℝ) / (g : ℝ)) ^ (1 - 1 / ((k : ℝ) + 1)) *
          (s : ℝ) ^ (1 / ((k : ℝ) + 1))) := by
  dsimp only
  set mA := P.blocksA.length
  set mB := P.blocksB.length
  set pairs := (List.finRange mA).flatMap fun i ↦ (List.finRange mB).map fun j ↦ (i, j)
  set I_all : Finset (Fin mA × Fin mB) := Finset.univ
  have hpairs_nodup : pairs.Nodup := by
    dsimp only [pairs]
    rw [List.nodup_flatMap]
    refine ⟨fun i _ ↦ (List.nodup_finRange mB).map (fun j₁ j₂ h ↦ (Prod.mk.inj h).2), ?_⟩
    exact (List.nodup_finRange mA).pairwise_of_forall_ne fun i₁ _ i₂ _ hne ↦ by
      dsimp only [Function.onFun]
      rw [List.disjoint_iff_ne]
      rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
      obtain ⟨_, _, h1'⟩ := List.mem_map.1 h1
      obtain ⟨_, _, h2'⟩ := List.mem_map.1 h2
      have h1a := (Prod.mk.inj h1').1
      have h2a := (Prod.mk.inj h2').1
      have ha12 := (Prod.mk.inj heq).1
      exact hne (h1a.trans (ha12.trans h2a.symm))
  have hpairs_toFinset : pairs.toFinset = I_all := by
    ext ⟨i, j⟩
    simp only [List.mem_toFinset, I_all, Finset.mem_univ, iff_true, pairs, List.mem_flatMap,
      List.mem_map]
    exact ⟨i, List.mem_finRange i, j, List.mem_finRange j, rfl⟩
  set f_pair : Fin mA × Fin mB → ℝ := fun ij ↦
    let Ai := P.blocksA[ij.1.val]'ij.1.isLt
    let Bj := P.blocksB[ij.2.val]'ij.2.isLt
    1 + if blockMinCoord ⟨k, hk⟩ Ai + blockMinCoord ⟨k, hk⟩ Bj > t then 0
        else if blockMaxCoord ⟨k, hk⟩ Ai + blockMaxCoord ⟨k, hk⟩ Bj ≤ t then
          K * prefixPhi k Ai.card Bj.card (prefixRestrict d k t (Ai + Bj)).card +
            (((prefixRestrict d k t (Ai + Bj)).card + 1 : ℕ) : ℝ)
        else
          ((Ai.card * Bj.card + 1 : ℕ) : ℝ)
  have hsum_eq : (pairs.map f_pair).sum = ∑ ij ∈ I_all, f_pair ij := by
    rw [← hpairs_toFinset, ← List.sum_toFinset _ hpairs_nodup]
  rw [hsum_eq]
  set Δfn : Fin mA × Fin mB → ℕ := fun ij ↦ ij.1.val + mB - ij.2.val
  have hΔ_mem : ∀ ij ∈ I_all, Δfn ij ∈ Finset.range (mA + mB) := fun ij _ ↦
    Finset.mem_range.2 (by dsimp only [Δfn]; omega)
  set bndTerm : Fin mA × Fin mB → ℝ := fun ij ↦
    let Ai := P.blocksA[ij.1.val]'ij.1.isLt
    let Bj := P.blocksB[ij.2.val]'ij.2.isLt
    if ¬(blockMinCoord ⟨k, hk⟩ Ai + blockMinCoord ⟨k, hk⟩ Bj > t) ∧
        ¬(blockMaxCoord ⟨k, hk⟩ Ai + blockMaxCoord ⟨k, hk⟩ Bj ≤ t) then
      ((Ai.card * Bj.card + 1 : ℕ) : ℝ)
    else 0
  set totTerm : Fin mA × Fin mB → ℝ := fun ij ↦
    let Ai := P.blocksA[ij.1.val]'ij.1.isLt
    let Bj := P.blocksB[ij.2.val]'ij.2.isLt
    if ¬(blockMinCoord ⟨k, hk⟩ Ai + blockMinCoord ⟨k, hk⟩ Bj > t) ∧
        (blockMaxCoord ⟨k, hk⟩ Ai + blockMaxCoord ⟨k, hk⟩ Bj ≤ t) then
      (K + 2) * prefixPhi k Ai.card Bj.card (prefixRestrict d k t (Ai + Bj)).card
    else 0
  have hf_le : ∀ ij ∈ I_all, f_pair ij ≤ 1 + bndTerm ij + totTerm ij := by
    intro ij _
    dsimp only [f_pair, bndTerm, totTerm]
    set Ai := P.blocksA[ij.1.val]'ij.1.isLt
    set Bj := P.blocksB[ij.2.val]'ij.2.isLt
    by_cases hgt : blockMinCoord ⟨k, hk⟩ Ai + blockMinCoord ⟨k, hk⟩ Bj > t
    · simp [hgt]
    · by_cases htot : blockMaxCoord ⟨k, hk⟩ Ai + blockMaxCoord ⟨k, hk⟩ Bj ≤ t
      · simp only [hgt, htot, ↓reduceIte, not_false_eq_true, not_true_eq_false, and_false, and_true,
          add_zero]
        have hC_le_phi : (((prefixRestrict d k t (Ai + Bj)).card + 1 : ℕ) : ℝ) ≤
            2 * prefixPhi k Ai.card Bj.card (prefixRestrict d k t (Ai + Bj)).card := by
          have hC_le_ab : (prefixRestrict d k t (Ai + Bj)).card ≤ Ai.card * Bj.card :=
            (Finset.card_le_card (prefixRestrict_subset d k t _)).trans Finset.card_add_le
          set c := (prefixRestrict d k t (Ai + Bj)).card
          have hcr : (c : ℝ) ≤ ((Ai.card : ℝ) * (Bj.card : ℝ)) ^ (1 - 1 / ((k : ℝ) + 1)) *
              (c : ℝ) ^ (1 / ((k : ℝ) + 1)) := by
            have h1 : (c : ℝ) ≤ (Ai.card : ℝ) * (Bj.card : ℝ) := by exact_mod_cast hC_le_ab
            have hq : 0 ≤ 1 - 1 / ((k : ℝ) + 1) := by
              have : 1 / ((k : ℝ) + 1) ≤ 1 :=
                div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
              linarith
            by_cases hc0 : c = 0
            · rw [hc0]; simp only [Nat.cast_zero]; positivity
            · have hcpos : (0 : ℝ) < c := Nat.cast_pos.2 (Nat.pos_of_ne_zero hc0)
              calc
                (c : ℝ) = (c : ℝ) ^ (1 - 1 / ((k : ℝ) + 1)) * (c : ℝ) ^ (1 / ((k : ℝ) + 1)) := by
                  rw [← Real.rpow_add hcpos, sub_add_cancel, Real.rpow_one]
                _ ≤ ((Ai.card : ℝ) * (Bj.card : ℝ)) ^ (1 - 1 / ((k : ℝ) + 1)) *
                    (c : ℝ) ^ (1 / ((k : ℝ) + 1)) :=
                  mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hcpos.le h1 hq) (by positivity)
          unfold prefixPhi
          push_cast
          linarith [Nat.cast_nonneg (α := ℝ) Ai.card, Nat.cast_nonneg (α := ℝ) Bj.card]
        linarith
      · simp [hgt, htot]
  have hsum_split : ∑ ij ∈ I_all, f_pair ij ≤
      (I_all.card : ℝ) + (∑ ij ∈ I_all, bndTerm ij) + (∑ ij ∈ I_all, totTerm ij) := by
    calc
      ∑ ij ∈ I_all, f_pair ij ≤ ∑ ij ∈ I_all, (1 + bndTerm ij + totTerm ij) :=
        Finset.sum_le_sum hf_le
      _ = (∑ _ ∈ I_all, (1 : ℝ)) + (∑ ij ∈ I_all, bndTerm ij) + (∑ ij ∈ I_all, totTerm ij) := by
          simp [Finset.sum_add_distrib]
      _ = _ := by simp
  have hcard_all : (I_all.card : ℝ) ≤ (g : ℝ) * (g : ℝ) := by
    have : I_all.card = mA * mB := by simp [I_all]
    rw [this]
    have h1 : mA * mB ≤ g * g := Nat.mul_le_mul P.lenA_le P.lenB_le
    exact_mod_cast h1
  have hmAB_le : ((mA + mB : ℕ) : ℝ) ≤ 2 * (g : ℝ) := by
    have : mA + mB ≤ 2 * g := by have := P.lenA_le; have := P.lenB_le; omega
    exact_mod_cast this
  have hbnd_total : ∑ ij ∈ I_all, bndTerm ij ≤
      2 * (g : ℝ) * (84 * ((A.card : ℝ) * (B.card : ℝ)) / ((g : ℝ) * (g : ℝ)) +
        14 * (A.card : ℝ) / (g : ℝ) + 1) := by
    rw [← Finset.sum_fiberwise_of_maps_to hΔ_mem]
    calc
      ∑ Δ ∈ Finset.range (mA + mB), ∑ ij ∈ I_all.filter (fun ij ↦ Δfn ij = Δ), bndTerm ij
        ≤ ∑ _ ∈ Finset.range (mA + mB),
            (84 * ((A.card : ℝ) * (B.card : ℝ)) / ((g : ℝ) * (g : ℝ)) +
              14 * (A.card : ℝ) / (g : ℝ) + 1) :=
          Finset.sum_le_sum fun Δ _ ↦ chain_bnd_one P hg hga Δ
      _ = ((mA + mB : ℕ) : ℝ) * (84 * ((A.card : ℝ) * (B.card : ℝ)) / ((g : ℝ) * (g : ℝ)) +
            14 * (A.card : ℝ) / (g : ℝ) + 1) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hmAB_le (by positivity)
  have htot_total : ∑ ij ∈ I_all, totTerm ij ≤
      (K + 2) * (2 * (g : ℝ)) * (2 * (A.card : ℝ) + (B.card : ℝ) +
        7 * ((A.card : ℝ) * (B.card : ℝ) / (g : ℝ)) ^ (1 - 1 / ((k : ℝ) + 1)) *
          (s : ℝ) ^ (1 / ((k : ℝ) + 1))) := by
    rw [← Finset.sum_fiberwise_of_maps_to hΔ_mem]
    have hchain_tot : ∀ Δ ∈ Finset.range (mA + mB),
        ∑ ij ∈ I_all.filter (fun ij ↦ Δfn ij = Δ), totTerm ij ≤
          (K + 2) * (2 * (A.card : ℝ) + (B.card : ℝ) +
            7 * ((A.card : ℝ) * (B.card : ℝ) / (g : ℝ)) ^ (1 - 1 / ((k : ℝ) + 1)) *
              (s : ℝ) ^ (1 / ((k : ℝ) + 1))) := by
      intro Δ _
      have hrew : ∑ ij ∈ I_all.filter (fun ij ↦ Δfn ij = Δ), totTerm ij =
          (K + 2) * ∑ ij ∈ (I_all.filter (fun ij ↦ Δfn ij = Δ)).filter (fun ij ↦
            ¬(blockMinCoord ⟨k, hk⟩ (P.blocksA[ij.1.val]'ij.1.isLt) +
                blockMinCoord ⟨k, hk⟩ (P.blocksB[ij.2.val]'ij.2.isLt) > t) ∧
              (blockMaxCoord ⟨k, hk⟩ (P.blocksA[ij.1.val]'ij.1.isLt) +
                  blockMaxCoord ⟨k, hk⟩ (P.blocksB[ij.2.val]'ij.2.isLt) ≤ t)),
            prefixPhi k (P.blocksA[ij.1.val]'ij.1.isLt).card (P.blocksB[ij.2.val]'ij.2.isLt).card
              (prefixRestrict d k t
                ((P.blocksA[ij.1.val]'ij.1.isLt) + (P.blocksB[ij.2.val]'ij.2.isLt))).card := by
        symm
        rw [Finset.mul_sum, Finset.sum_filter]
      rw [hrew]
      exact mul_le_mul_of_nonneg_left (chain_tot_one P hg hga hs Δ) (by linarith)
    calc
      ∑ Δ ∈ Finset.range (mA + mB), ∑ ij ∈ I_all.filter (fun ij ↦ Δfn ij = Δ), totTerm ij
        ≤ ∑ _ ∈ Finset.range (mA + mB),
            (K + 2) * (2 * (A.card : ℝ) + (B.card : ℝ) +
              7 * ((A.card : ℝ) * (B.card : ℝ) / (g : ℝ)) ^ (1 - 1 / ((k : ℝ) + 1)) *
                (s : ℝ) ^ (1 / ((k : ℝ) + 1))) := Finset.sum_le_sum hchain_tot
      _ = ((mA + mB : ℕ) : ℝ) * ((K + 2) * (2 * (A.card : ℝ) + (B.card : ℝ) +
            7 * ((A.card : ℝ) * (B.card : ℝ) / (g : ℝ)) ^ (1 - 1 / ((k : ℝ) + 1)) *
              (s : ℝ) ^ (1 / ((k : ℝ) + 1)))) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (2 * (g : ℝ)) * ((K + 2) * (2 * (A.card : ℝ) + (B.card : ℝ) +
            7 * ((A.card : ℝ) * (B.card : ℝ) / (g : ℝ)) ^ (1 - 1 / ((k : ℝ) + 1)) *
              (s : ℝ) ^ (1 / ((k : ℝ) + 1)))) :=
          mul_le_mul_of_nonneg_right hmAB_le (by positivity)
      _ = _ := by ring
  linarith

/-- Monotonicity of the exponential doubling schedule `doublingGuess`. -/
theorem doublingGuess_mono {i j : ℕ} (h : i ≤ j) :
    doublingGuess i ≤ doublingGuess j := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ i =>
    cases j with
    | zero => omega
    | succ j => exact Nat.pow_le_pow_right (by omega) (by omega)

/-- The doubling schedule hits within a factor of `2` of any target cardinality `c`. -/
theorem doublingGuess_target (c : ℕ) :
    let ℓ := if c = 0 then 0 else Nat.clog 2 c + 1
    c ≤ doublingGuess ℓ ∧ doublingGuess ℓ ≤ 2 * c := by
  dsimp only
  split_ifs with hc
  · subst hc; simp [doublingGuess]
  · simp only [doublingGuess]
    refine ⟨Nat.le_pow_clog Nat.one_lt_two c, ?_⟩
    cases hcl : Nat.clog 2 c with
    | zero => omega
    | succ m =>
      have hlt : 2 ^ m < c := by
        by_contra hle
        push Not at hle
        have := Nat.clog_le_of_le_pow hle
        omega
      rw [pow_succ']
      omega

/-- Upper bound on the number of doubling iterations in terms of `Nat.log 2 (a + b + 2)`. -/
theorem clog_prod_add_two_le (a b : ℕ) :
    Nat.clog 2 (a * b) + 2 ≤ 2 * (Nat.log 2 (a + b + 2) + 2) := by
  have h1 : a + b + 2 < 2 ^ (Nat.log 2 (a + b + 2) + 1) :=
    Nat.lt_pow_succ_log_self Nat.one_lt_two (a + b + 2)
  have h2 : a * b ≤ (a + b + 2) * (a + b + 2) := by nlinarith
  have h3 : (a + b + 2) * (a + b + 2) ≤ 2 ^ (2 * (Nat.log 2 (a + b + 2) + 1)) := by
    have hsq : 2 ^ (2 * (Nat.log 2 (a + b + 2) + 1)) =
        2 ^ (Nat.log 2 (a + b + 2) + 1) * 2 ^ (Nat.log 2 (a + b + 2) + 1) := by
      rw [two_mul, pow_add]
    rw [hsq]
    exact Nat.mul_le_mul h1.le h1.le
  have hclog := Nat.clog_le_of_le_pow (h2.trans h3)
  omega

/-- Conversion from discrete `Nat.log 2 (n + 2)` to `2 * Real.log (n + 2)`. -/
theorem natLog2_le_two_mul_realLog (n : ℕ) :
    (Nat.log 2 (n + 2) : ℝ) ≤ 2 * Real.log ((n : ℝ) + 2) := by
  have h1 : (2 : ℝ) ^ Nat.log 2 (n + 2) ≤ (n : ℝ) + 2 := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n + 2 ≠ 0)
  have hlog : Real.log ((2 : ℝ) ^ Nat.log 2 (n + 2)) ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have h2 : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 2 : ℝ)).le
      rwa [inv_mul_cancel₀ (Real.exp_pos _).ne'] at this
    exact (Real.le_log_iff_exp_le (by norm_num)).2 (by linarith)
  have hnn : (0 : ℝ) ≤ (Nat.log 2 (n + 2) : ℝ) := Nat.cast_nonneg _
  nlinarith

end Papers.arxiv_2410_21942
