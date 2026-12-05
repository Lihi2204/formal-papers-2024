module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "A probabilistic
   proof of a recurrence relation for sums of values of degenerate falling factorials",
   arXiv:2409.07742 (v1), https://arxiv.org/abs/2409.07742v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.DegenerateStirling

/-!
# Definitions for Sums of Powers and Degenerate Falling Factorials

Core definitions and basic API for the power sums $S_m(n) = \sum_{j=1}^{n} j^m$ and the sums
of values of degenerate falling factorials $S_{k,\lambda}(n) = \sum_{j=1}^{n} (j)_{k,\lambda}$,
stated on top of the canonical degenerate falling factorial `degenerateDescFactorial`.

## Main declarations

- `Papers.arxiv_2409_07742.powerSum`: power sum $S_m(n) = \sum_{j=1}^{n} j^m$ in any semiring.
- `Papers.arxiv_2409_07742.degFallingSum`: degenerate falling factorial sum
  $S_{k,\lambda}(n) = \sum_{j=1}^{n} (j)_{k,\lambda}$ in any commutative ring.
- `Papers.arxiv_2409_07742.degFallingSum_zero_param`,
  `Papers.arxiv_2409_07742.continuous_degFallingSum`,
  `Papers.arxiv_2409_07742.tendsto_degFallingSum_zero`: specialization at $\lambda = 0$,
  continuity in $\lambda \in \mathbb{R}$, and convergence $\lim_{\lambda \to 0} S_{k,\lambda}(n)
  = S_k(n)$.

## Source correspondence

Source: `main.tex` (`arXiv:2409.07742v1`, Section 1):

- Section 1 (lines 87–91, 107): `powerSum`, `powerSum_def`, `powerSum_zero_right`,
  `powerSum_zero_left`, `powerSum_succ_right`, `powerSum_eq_sum_range_succ`,
  `powerSum_one_eq_choose`, `six_mul_powerSum_two`, `powerSum_three_eq_sq`.
- Eq. `(8)` (`\label{8}`, line 138): `degFallingSum`, `degFallingSum_def`,
  `degFallingSum_zero_right`, `degFallingSum_zero_left`, `degFallingSum_succ_right`,
  `degFallingSum_one_right`, `degFallingSum_one_left`, `degFallingSum_zero_param`,
  `degFallingSum_eq_sum_range_succ`, `degFallingSum_pred_eq_sum_range`, `map_degFallingSum`,
  `continuous_degenerateDescFactorial`, `continuous_degFallingSum`, `tendsto_degFallingSum_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_07742

open Finset
open scoped Topology

/-! ### Classical power sums $S_m(n)$ -/

section PowerSum

variable {R : Type*} [Semiring R]

/-- The classical sum of $m$-th powers of the first $n$ positive integers,
$S_m(n) = \sum_{j=1}^{n} j^m$, in a semiring $R$. -/
def powerSum (m n : ℕ) : R :=
  ∑ j ∈ Finset.Icc 1 n, (j : R) ^ m

/-- Unfolding identity for `powerSum`. -/
theorem powerSum_def (m n : ℕ) :
    (powerSum m n : R) = ∑ j ∈ Finset.Icc 1 n, (j : R) ^ m := by
  rfl

@[simp, grind =]
theorem powerSum_zero_right (m : ℕ) : (powerSum m 0 : R) = 0 := by
  simp [powerSum_def]

@[simp, grind =]
theorem powerSum_zero_left (n : ℕ) : (powerSum 0 n : R) = n := by
  simp [powerSum_def]

/-- Right-hand step recurrence $S_m(n + 1) = S_m(n) + (n + 1)^m$. -/
theorem powerSum_succ_right (m n : ℕ) :
    (powerSum m (n + 1) : R) = powerSum m n + ((n : R) + 1) ^ m := by
  rw [powerSum_def, Finset.sum_Icc_succ_top (Nat.succ_pos n), ← powerSum_def, Nat.cast_add,
    Nat.cast_one]

/-- For $m \ge 1$, the power sum $S_m(n)$ equals $\sum_{j=0}^{n} j^m$ since $0^m = 0$. -/
theorem powerSum_eq_sum_range_succ {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (powerSum m n : R) = ∑ j ∈ Finset.range (n + 1), (j : R) ^ m := by
  induction n with
  | zero =>
    rw [powerSum_zero_right, Finset.sum_range_one, Nat.cast_zero, zero_pow (by omega)]
  | succ n ih =>
    rw [powerSum_succ_right, ih, Finset.sum_range_succ _ (n + 1), Nat.cast_add, Nat.cast_one]

/-- Ring homomorphisms preserve `powerSum`. -/
theorem map_powerSum {S : Type*} [Semiring S] (f : R →+* S) (m n : ℕ) :
    f (powerSum m n) = powerSum m n := by
  simp [powerSum_def, map_sum]

/-- Elementary sum of the first $n$ positive integers: $S_1(n) = \binom{n + 1}{2}$. -/
theorem powerSum_one_eq_choose (n : ℕ) :
    (powerSum 1 n : R) = ((n + 1).choose 2 : R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [powerSum_succ_right, ih, pow_one, Nat.choose_succ_succ (n + 1) 1, Nat.choose_one_right,
      Nat.cast_add, Nat.cast_add, Nat.cast_one, add_comm]

/-- Cleared-denominator sum of squares: $6 S_2(n) = n (n + 1) (2n + 1)$. -/
theorem six_mul_powerSum_two (n : ℕ) :
    6 * (powerSum 2 n : R) = (n : R) * ((n : R) + 1) * (2 * (n : R) + 1) := by
  have hnat : ∀ k : ℕ, 6 * (powerSum 2 k : ℕ) = k * (k + 1) * (2 * k + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [powerSum_succ_right, mul_add, ih]
      push_cast
      ring
  have hcast := congr_arg (Nat.cast (R := R)) (hnat n)
  simpa [powerSum_def] using hcast

/-- Sum of cubes identity (Nicomachus): $S_3(n) = S_1(n)^2$. -/
theorem powerSum_three_eq_sq (n : ℕ) :
    (powerSum 3 n : R) = (powerSum 1 n : R) ^ 2 := by
  have hnat : ∀ k : ℕ, (powerSum 3 k : ℕ) = (powerSum 1 k : ℕ) ^ 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : 2 * (powerSum 1 k : ℕ) = k * (k + 1) := by
        rw [powerSum_one_eq_choose, Nat.choose_two_right]
        have heven : 2 ∣ (k + 1) * k := by
          rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · exact ⟨(m + m + 1) * m, by ring⟩
          · exact ⟨(m + 1) * (2 * m + 1), by ring⟩
        have hmul := Nat.mul_div_cancel' heven
        simpa [Nat.add_sub_cancel, mul_comm] using hmul
      rw [powerSum_succ_right, powerSum_succ_right, ih]
      push_cast
      nlinarith
  have hcast := congr_arg (Nat.cast (R := R)) (hnat n)
  simpa [powerSum_def] using hcast

end PowerSum

/-! ### Degenerate falling factorial sums $S_{k,\lambda}(n)$ -/

section DegFallingSum

variable {R : Type*} [CommRing R]

/-- The sum of values of degenerate falling factorials
$S_{k,\lambda}(n) = \sum_{j=1}^{n} (j)_{k,\lambda}$ over a commutative ring $R$. -/
def degFallingSum (lam : R) (k n : ℕ) : R :=
  ∑ j ∈ Finset.Icc 1 n, degenerateDescFactorial lam (j : R) k

/-- Unfolding identity for `degFallingSum`. -/
theorem degFallingSum_def (lam : R) (k n : ℕ) :
    degFallingSum lam k n = ∑ j ∈ Finset.Icc 1 n, degenerateDescFactorial lam (j : R) k := by
  rfl

@[simp, grind =]
theorem degFallingSum_zero_right (lam : R) (k : ℕ) :
    degFallingSum lam k 0 = 0 := by
  simp [degFallingSum_def]

@[simp, grind =]
theorem degFallingSum_zero_left (lam : R) (n : ℕ) :
    degFallingSum lam 0 n = n := by
  simp [degFallingSum_def]

/-- Right-hand step recurrence $S_{k,\lambda}(n + 1) = S_{k,\lambda}(n) + (n + 1)_{k,\lambda}$. -/
theorem degFallingSum_succ_right (lam : R) (k n : ℕ) :
    degFallingSum lam k (n + 1) =
      degFallingSum lam k n + degenerateDescFactorial lam ((n : R) + 1) k := by
  rw [degFallingSum_def, Finset.sum_Icc_succ_top (Nat.succ_pos n), ← degFallingSum_def,
    Nat.cast_add, Nat.cast_one]

/-- Evaluation at $n = 1$: $S_{k,\lambda}(1) = (1)_{k,\lambda}$. -/
theorem degFallingSum_one_right (lam : R) (k : ℕ) :
    degFallingSum lam k 1 = degenerateDescFactorial lam 1 k := by
  simp [degFallingSum_def]

/-- Evaluation at $k = 1$: $S_{1,\lambda}(n) = S_1(n)$. -/
theorem degFallingSum_one_left (lam : R) (n : ℕ) :
    degFallingSum lam 1 n = powerSum 1 n := by
  simp [degFallingSum_def, powerSum_def]

@[simp, grind =]
theorem degFallingSum_zero_param (k n : ℕ) :
    degFallingSum (0 : R) k n = powerSum k n := by
  simp [degFallingSum_def, powerSum_def]

/-- For $k \ge 1$, the sum $S_{k,\lambda}(n)$ equals $\sum_{j=0}^{n} (j)_{k,\lambda}$
because $(0)_{k,\lambda} = 0$. -/
theorem degFallingSum_eq_sum_range_succ (lam : R) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    degFallingSum lam k n = ∑ j ∈ Finset.range (n + 1), degenerateDescFactorial lam (j : R) k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  induction n with
  | zero =>
    rw [degFallingSum_zero_right, Finset.sum_range_one, Nat.cast_zero,
      degenerateDescFactorial_zero_arg_succ]
  | succ n ih =>
    rw [degFallingSum_succ_right, ih, Finset.sum_range_succ _ (n + 1), Nat.cast_add, Nat.cast_one]

/-- For $k \ge 1$ and any $n \in \mathbb{N}$, $S_{k,\lambda}(n - 1) =
\sum_{j=0}^{n - 1} (j)_{k,\lambda}$. -/
theorem degFallingSum_pred_eq_sum_range (lam : R) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    degFallingSum lam k (n - 1) = ∑ j ∈ Finset.range n, degenerateDescFactorial lam (j : R) k := by
  cases n with
  | zero => simp
  | succ m =>
    simpa [Nat.succ_sub_one] using degFallingSum_eq_sum_range_succ lam hk m

/-- Ring homomorphisms preserve `degFallingSum`. -/
theorem map_degFallingSum {S : Type*} [CommRing S] (f : R →+* S) (lam : R) (k n : ℕ) :
    f (degFallingSum lam k n) = degFallingSum (f lam) k n := by
  simp [degFallingSum_def, map_sum, RingHom.map_degenerateDescFactorial]

end DegFallingSum

/-! ### Continuity and classical $\lambda \to 0$ limit over $\mathbb{R}$ -/

section RealLimit

/-- For fixed $x \in \mathbb{R}$ and $k \in \mathbb{N}$, the degenerate falling factorial
$\lambda \mapsto (x)_{k,\lambda}$ is continuous. -/
theorem continuous_degenerateDescFactorial (x : ℝ) (k : ℕ) :
    Continuous (fun lam : ℝ ↦ degenerateDescFactorial lam x k) := by
  induction k with
  | zero =>
    simpa only [degenerateDescFactorial_zero] using continuous_const
  | succ k ih =>
    have heq : (fun lam : ℝ ↦ degenerateDescFactorial lam x (k + 1)) =
        fun lam : ℝ ↦ degenerateDescFactorial lam x k * (x - (k : ℝ) * lam) := by
      ext lam
      exact degenerateDescFactorial_succ lam x k
    rw [heq]
    exact ih.mul (continuous_const.sub (continuous_const.mul continuous_id))

/-- For fixed $k, n \in \mathbb{N}$, the sum $\lambda \mapsto S_{k,\lambda}(n)$ is continuous. -/
theorem continuous_degFallingSum (k n : ℕ) :
    Continuous (fun lam : ℝ ↦ degFallingSum lam k n) := by
  induction n with
  | zero =>
    simpa only [degFallingSum_zero_right] using continuous_const
  | succ n ih =>
    have heq : (fun lam : ℝ ↦ degFallingSum lam k (n + 1)) =
        fun lam : ℝ ↦ degFallingSum lam k n + degenerateDescFactorial lam ((n : ℝ) + 1) k := by
      ext lam
      exact degFallingSum_succ_right lam k n
    rw [heq]
    exact ih.add (continuous_degenerateDescFactorial ((n : ℝ) + 1) k)

/-- As $\lambda \to 0$, the degenerate falling factorial sum converges to the classical power sum:
$\lim_{\lambda \to 0} S_{k,\lambda}(n) = S_k(n)$. -/
theorem tendsto_degFallingSum_zero (k n : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ degFallingSum lam k n) (𝓝 0) (𝓝 (powerSum k n)) := by
  simpa [degFallingSum_zero_param] using (continuous_degFallingSum k n).tendsto 0

end RealLimit

end Papers.arxiv_2409_07742
