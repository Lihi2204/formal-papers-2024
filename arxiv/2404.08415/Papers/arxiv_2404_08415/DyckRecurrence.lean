module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manosij Ghosh Dastidar and Michael Wallner,
"Asymptotics of relaxed k-ary trees", arXiv:2404.08415 (v1), https://arxiv.org/abs/2404.08415.
Original paper copyright (c) 2024 Manosij Ghosh Dastidar and Michael Wallner, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyck-Like Recurrence, Backward Path Weights, and Checkpoint Truncation (`arXiv:2404.08415`)

Lean 4 formalization (in Lean with standard axioms) of the generalized Dyck-like recurrence,
backward lattice-path weights, reverse-induction monotonicity, checkpoint truncation, union bound,
and binomial Chernoff tail bound from Manosij Ghosh Dastidar and Michael Wallner,
*Asymptotics of relaxed $k$-ary trees* (`arXiv:2404.08415v1`).

## Main declarations

- **Dyck step weights and recurrences**:
  - `dyckWeightU`, `dyckWeightU_eq_sub`,
    `dyckWeightU_nonneg`, `dyckWeightU_pos`,
    `dyckWeightU_le_sub_one`: zero-drift up-step weight $U(i, j)$ and its subtracted
    form, positivity, and upper bound for $j \ge k - 1$.
  - `tildeU`, `dyckTildeD`: unrescaled up-step weight $\tilde{U}(i, j)$
    and generalized Dyck-like array $\tilde{d}_{i, j}$.
  - `dyckRecurrenceD`, `dyckRecurrenceD_nonneg`,
    `dyckRecurrenceD_eq_zero_of_lt`,
    `dyckRecurrenceD_eq_zero_of_not_dvd`,
    `dyckRecurrenceD_pos_of_dvd`,
    `dyckRecurrenceD_eq_pow_mul_dyckTildeD`,
    `dyckRecurrenceD_mul_le_choose_mul_pow_mul_choose`: rescaled Dyck-like recurrence
    $d_{i, j}$, support and positivity in the $k$-divisible cone $j \le i$, scaling identity
    relating $d_{i, j}$ to $\tilde{d}_{i, j}$, and explicit binomial upper bound.
- **Backward path weights and reverse-induction monotonicity**:
  - `backwardPathWeightP`, `backwardPathWeightP_eq_zero_of_gt_maxDrop`,
    `backwardPathWeightP_nonneg`: backward lattice-path weights $p_{r, s, kn}$ ending
    at $(kn, 0)$, maximum-drop vanishing, and nonnegativity on $s \le r$.
  - `dyckRecurrenceD_mul_zero_eq_sum_mul_backwardPathWeightP`,
    `dyckRecurrenceD_mul_backwardPathWeightP_le`: forward-backward path-splitting
    convolution at arbitrary step $r \le kn$ and single-checkpoint lower bound.
  - `backwardPathWeightP_div_succ_anti`,
    `backwardPathWeightP_mul_le_succ_mul_zero`: reverse-induction monotonicity of
    $p_{r, s, kn} / (s + 1)$ along residue classes modulo $k$ and linear altitude bound
    $p_{kx, ky, kn} \le (ky + 1) p_{kx, 0, kn}$.
- **Checkpoint truncation, union bound, and binomial Chernoff bound**:
  - `isBadCheckpoint`, `dyckTruncD`, `dyckTruncD_nonneg`,
    `dyckTruncD_le_dyckRecurrenceD`, `dyckTruncD_eq_of_le`,
    `dyckTruncD_altitude_le_of_ne_zero`: pathwise checkpoint-truncated recurrence
    excluding intermediate points $(kx, ky)$ with $x > I$ and $y > x^{3/4}$, comparison bounds,
    agreement for $n \le I$, and altitude support bound $k \lfloor i / k \rfloor^{3/4} + k$.
  - `dyckRecurrenceD_sub_dyckTruncD_le_sum`: union bound on $d_{kn, 0}$ minus its
    checkpoint-truncated counterpart over bad checkpoints $(kx, ky)$.
  - `binomial_chernoff_le_exp`: exponential Chernoff tail bound
    $\frac{(k - 1)^{(k - 1) x + y}}{k^{kx}} \binom{kx}{x - y} \le \exp(-y^2 / (2x))$.

## Source correspondence

Corresponds to `main.tex`:
- `\label{sec:rectrafo}` (lines 511–608),
  `\label{eq:rkndijrelaxed}`: `dyckWeightU`, `tildeU`,
  `dyckRecurrenceD`, `dyckTildeD`, and their support, positivity, and
  scaling properties.
- `\label{sec:proofmainresult}` (lines 770–851), `\label{lem:chooseconst}`: `backwardPathWeightP`,
  `backwardPathWeightP_div_succ_anti`,
  `backwardPathWeightP_mul_le_succ_mul_zero`, `dyckTruncD`,
  `dyckRecurrenceD_sub_dyckTruncD_le_sum`, and
  `binomial_chernoff_le_exp`.

## Formalization Notes

Two formalization notes in `main.tex` (Section 3.4):
1. Display `\eqref{eq:defddh}` (lines 775–780) writes a pointwise indicator cutoff for the
   truncated sequence, whereas line 820 states the intended pathwise checkpoint definition counting
   walks with no intermediate point $(kx, ky)$ satisfying $x > I$ and $y > x^{3/4}$;
   `dyckTruncD` formalizes the pathwise checkpoint recurrence from line 820.
2. Lines 843–844 state $d_{kx, ky} \le (k - 1)^{(k - 1) x + y} \binom{kx}{x - y}$ by citing
   $U(i, j) \le k - 1$ for $i, j \ge 0$. While $U(i, j) \le k - 1$ holds whenever $j \ge k - 1$
   (hence for all $j \ge 1$ when $k = 2$, see `dyckRecurrenceD_two_mul_le_choose`),
   for $k \ge 3$ and $1 \le j \le k - 2$ one has $U(i, j) > k - 1$ (witnessed at $k = 3, x = y = 1$
   by `not_dyckRecurrenceD_three_three_le_pow_mul_choose`, where $d_{3, 3} = 32 / 3 >
   8$). Including the polynomial factor $\binom{(k - 1) x + y + k - 2}{k - 2}$ yields the valid
   bound `dyckRecurrenceD_mul_le_choose_mul_pow_mul_choose` for all $k \ge 2$.
-/

@[expose] public section

namespace Papers.arxiv_2404_08415

/-! ### 1. Dyck step weights and generalized Dyck-like recurrences -/

/-- Rescaled up-step weight $U(i, j) = \frac{(k - 1)^2 (i - j + k)}{(k - 1) i + j}$ in the
zero-drift Dyck-like lattice-path model for relaxed $k$-ary trees. -/
noncomputable def dyckWeightU (k : ℕ) (i j : ℤ) : ℝ :=
  ((k : ℝ) - 1) ^ 2 * ((i : ℝ) - (j : ℝ) + (k : ℝ)) / (((k : ℝ) - 1) * (i : ℝ) + (j : ℝ))

/-- Definitional unfolding of `dyckWeightU`. -/
theorem dyckWeightU_def (k : ℕ) (i j : ℤ) :
    dyckWeightU k i j =
      ((k : ℝ) - 1) ^ 2 * ((i : ℝ) - (j : ℝ) + (k : ℝ)) /
        (((k : ℝ) - 1) * (i : ℝ) + (j : ℝ)) := rfl

/-- Subtracted representation $U(i, j) = (k - 1) \left(1 - \frac{k (j - k + 1)}{(k - 1) i +
j}\right)$ whenever the denominator $(k - 1) i + j$ is nonzero. -/
theorem dyckWeightU_eq_sub {k : ℕ} {i j : ℤ} (h : ((k : ℝ) - 1) * (i : ℝ) + (j : ℝ) ≠ 0) :
    dyckWeightU k i j =
      ((k : ℝ) - 1) *
        (1 - (k : ℝ) * ((j : ℝ) - (k : ℝ) + 1) / (((k : ℝ) - 1) * (i : ℝ) + (j : ℝ))) := by
  rw [dyckWeightU_def]; field_simp [h]; ring

private lemma denom_pos {k : ℕ} {i j : ℤ} (hk : 2 ≤ k) (hi : 1 ≤ i) (hj0 : 0 ≤ j) :
    0 < ((k : ℝ) - 1) * (i : ℝ) + (j : ℝ) := by
  have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hi' : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hj' : (0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj0
  nlinarith

/-- Nonnegativity of `dyckWeightU` on $2 \le k$, $1 \le i$, $0 \le j \le i + k$. -/
theorem dyckWeightU_nonneg {k : ℕ} {i j : ℤ} (hk : 2 ≤ k) (hi : 1 ≤ i) (hj0 : 0 ≤ j)
    (hji : j ≤ i + k) : 0 ≤ dyckWeightU k i j := by
  rw [dyckWeightU_def]
  have hji' : (j : ℝ) ≤ (i : ℝ) + (k : ℝ) := by exact_mod_cast hji
  exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (denom_pos hk hi hj0).le

/-- Strict positivity of `dyckWeightU` on $2 \le k$, $1 \le i$, $0 \le j$,
$j < i + k$. -/
theorem dyckWeightU_pos {k : ℕ} {i j : ℤ} (hk : 2 ≤ k) (hi : 1 ≤ i) (hj0 : 0 ≤ j)
    (hji : j < i + k) : 0 < dyckWeightU k i j := by
  rw [dyckWeightU_def]
  have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hji' : (j : ℝ) < (i : ℝ) + (k : ℝ) := by exact_mod_cast hji
  have hk1 : 0 < (k : ℝ) - 1 := by linarith
  exact div_pos (mul_pos (sq_pos_of_pos hk1) (by linarith)) (denom_pos hk hi hj0)

/-- Upper bound $U(i, j) \le k - 1$ valid whenever $2 \le k$, $1 \le i$, and $k - 1 \le j$. -/
theorem dyckWeightU_le_sub_one {k : ℕ} {i j : ℤ} (hk : 2 ≤ k) (hi : 1 ≤ i)
    (hj : (k : ℤ) - 1 ≤ j) : dyckWeightU k i j ≤ (k : ℝ) - 1 := by
  have hden : 0 < ((k : ℝ) - 1) * (i : ℝ) + (j : ℝ) := denom_pos hk hi (by omega)
  rw [dyckWeightU_eq_sub hden.ne']
  have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hj' : (k : ℝ) - 1 ≤ (j : ℝ) := by exact_mod_cast hj
  have hfrac : 0 ≤ (k : ℝ) * ((j : ℝ) - (k : ℝ) + 1) / (((k : ℝ) - 1) * (i : ℝ) + (j : ℝ)) :=
    div_nonneg (mul_nonneg (by positivity) (by linarith)) hden.le
  nlinarith

/-- Unrescaled up-step weight $\tilde{U}(i, j) = \frac{i - j + k}{(k - 1) i + j}$. -/
noncomputable def tildeU (k : ℕ) (i j : ℤ) : ℝ :=
  ((i : ℝ) - (j : ℝ) + (k : ℝ)) / (((k : ℝ) - 1) * (i : ℝ) + (j : ℝ))

/-- Definitional unfolding of `tildeU`. -/
theorem tildeU_def (k : ℕ) (i j : ℤ) :
    tildeU k i j = ((i : ℝ) - (j : ℝ) + (k : ℝ)) / (((k : ℝ) - 1) * (i : ℝ) + (j : ℝ)) := rfl

/-- Factoring identity $U(i, j) = (k - 1)^2 \tilde{U}(i, j)$. -/
theorem dyckWeightU_eq_mul_tildeU (k : ℕ) (i j : ℤ) :
    dyckWeightU k i j = ((k : ℝ) - 1) ^ 2 * tildeU k i j := by
  rw [dyckWeightU_def, tildeU_def, mul_div_assoc]

/-- Nonnegativity of `tildeU` on $2 \le k$, $1 \le i$, $0 \le j \le i + k$. -/
theorem tildeU_nonneg {k : ℕ} {i j : ℤ} (hk : 2 ≤ k) (hi : 1 ≤ i) (hj0 : 0 ≤ j)
    (hji : j ≤ i + k) : 0 ≤ tildeU k i j := by
  rw [tildeU_def]
  have hji' : (j : ℝ) ≤ (i : ℝ) + (k : ℝ) := by exact_mod_cast hji
  exact div_nonneg (by linarith) (denom_pos hk hi hj0).le

/-- Strict positivity of `tildeU` on $2 \le k$, $1 \le i$, $0 \le j$, $j < i + k$. -/
theorem tildeU_pos {k : ℕ} {i j : ℤ} (hk : 2 ≤ k) (hi : 1 ≤ i) (hj0 : 0 ≤ j)
    (hji : j < i + k) : 0 < tildeU k i j := by
  rw [tildeU_def]
  have hji' : (j : ℝ) < (i : ℝ) + (k : ℝ) := by exact_mod_cast hji
  exact div_pos (by linarith) (denom_pos hk hi hj0)

/-- Rescaled generalized Dyck-like recurrence $d_{i, j}$ with initial value $d_{0, 0} = 1$,
boundary $d_{0, j + 1} = 0$ and $d_{i, -1} = 0$, up-step $(1, 1)$ weighted by $U(i, j)$, and
down-step $(1, -(k - 1))$ weighted by $1$. -/
noncomputable def dyckRecurrenceD (k : ℕ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | i + 1, 0 => dyckRecurrenceD k i (k - 1)
  | i + 1, j + 1 =>
      dyckWeightU k (i + 1) (j + 1) * dyckRecurrenceD k i j + dyckRecurrenceD k i (j + k)

@[simp, grind =] theorem dyckRecurrenceD_zero_zero (k : ℕ) : dyckRecurrenceD k 0 0 = 1 := rfl
@[simp, grind =] theorem dyckRecurrenceD_zero_succ (k j : ℕ) : dyckRecurrenceD k 0 (j + 1) = 0 :=
  rfl

/-- Initial row characterization of `dyckRecurrenceD` at $i = 0$. -/
theorem dyckRecurrenceD_zero (k j : ℕ) : dyckRecurrenceD k 0 j = if j = 0 then 1 else 0 := by
  cases j <;> simp

@[simp, grind =] theorem dyckRecurrenceD_succ_zero (k i : ℕ) :
    dyckRecurrenceD k (i + 1) 0 = dyckRecurrenceD k i (k - 1) := rfl

@[simp, grind =] theorem dyckRecurrenceD_succ_succ (k i j : ℕ) :
    dyckRecurrenceD k (i + 1) (j + 1) =
      dyckWeightU k (i + 1) (j + 1) * dyckRecurrenceD k i j + dyckRecurrenceD k i (j + k) := rfl

/-- Unified step recurrence for `dyckRecurrenceD` across $j = 0$ and $j \ge 1$. -/
theorem dyckRecurrenceD_succ (k i j : ℕ) :
    dyckRecurrenceD k (i + 1) j =
      (if j = 0 then 0 else dyckWeightU k (i + 1) j * dyckRecurrenceD k i (j - 1)) +
        dyckRecurrenceD k i (j + k - 1) := by
  cases j with
  | zero => simp
  | succ j => simp [show j + 1 + k - 1 = j + k by omega]

/-- Piecewise equation for `dyckRecurrenceD` at arbitrary
$(i, j) \in \mathbb{N}^2$. -/
theorem dyckRecurrenceD_def (k i j : ℕ) :
    dyckRecurrenceD k i j =
      if i = 0 then (if j = 0 then 1 else 0)
      else (if j = 0 then 0 else dyckWeightU k i j * dyckRecurrenceD k (i - 1) (j - 1)) +
        dyckRecurrenceD k (i - 1) (j + k - 1) := by
  cases i with
  | zero => exact dyckRecurrenceD_zero k j
  | succ i => simpa using dyckRecurrenceD_succ k i j

/-- Unrescaled generalized Dyck-like recurrence $\tilde{d}_{i, j}$ with up-step weight
$\tilde{U}(i, j)$ and down-step weight $1$. -/
noncomputable def dyckTildeD (k : ℕ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | i + 1, 0 => dyckTildeD k i (k - 1)
  | i + 1, j + 1 => tildeU k (i + 1) (j + 1) * dyckTildeD k i j + dyckTildeD k i (j + k)

@[simp, grind =] theorem dyckTildeD_zero_zero (k : ℕ) : dyckTildeD k 0 0 = 1 := rfl
@[simp, grind =] theorem dyckTildeD_zero_succ (k j : ℕ) : dyckTildeD k 0 (j + 1) = 0 := rfl

/-- Initial row characterization of `dyckTildeD` at $i = 0$. -/
theorem dyckTildeD_zero (k j : ℕ) : dyckTildeD k 0 j = if j = 0 then 1 else 0 := by
  cases j <;> simp

@[simp, grind =] theorem dyckTildeD_succ_zero (k i : ℕ) :
    dyckTildeD k (i + 1) 0 = dyckTildeD k i (k - 1) := rfl

@[simp, grind =] theorem dyckTildeD_succ_succ (k i j : ℕ) :
    dyckTildeD k (i + 1) (j + 1) =
      tildeU k (i + 1) (j + 1) * dyckTildeD k i j + dyckTildeD k i (j + k) := rfl

/-- Unified step recurrence for `dyckTildeD` across $j = 0$ and $j \ge 1$. -/
theorem dyckTildeD_succ (k i j : ℕ) :
    dyckTildeD k (i + 1) j =
      (if j = 0 then 0 else tildeU k (i + 1) j * dyckTildeD k i (j - 1)) +
        dyckTildeD k i (j + k - 1) := by
  cases j with
  | zero => simp
  | succ j => simp [show j + 1 + k - 1 = j + k by omega]

/-- Piecewise equation for `dyckTildeD` at arbitrary $(i, j) \in \mathbb{N}^2$. -/
theorem dyckTildeD_def (k i j : ℕ) :
    dyckTildeD k i j =
      if i = 0 then (if j = 0 then 1 else 0)
      else (if j = 0 then 0 else tildeU k i j * dyckTildeD k (i - 1) (j - 1)) +
        dyckTildeD k (i - 1) (j + k - 1) := by
  cases i with
  | zero => exact dyckTildeD_zero k j
  | succ i => simpa using dyckTildeD_succ k i j

/-- Above-diagonal vanishing: $d_{i, j} = 0$ whenever $i < j$. -/
theorem dyckRecurrenceD_eq_zero_of_lt {k i j : ℕ} (h : i < j) : dyckRecurrenceD k i j = 0 := by
  induction i generalizing j with
  | zero => cases j with | zero => omega | succ j => simp
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j => rw [dyckRecurrenceD_succ_succ, ih (by omega), ih (by omega), mul_zero, add_zero]

/-- Above-diagonal vanishing for the unrescaled recurrence $\tilde{d}_{i, j}$. -/
theorem dyckTildeD_eq_zero_of_lt {k i j : ℕ} (h : i < j) : dyckTildeD k i j = 0 := by
  induction i generalizing j with
  | zero => cases j with | zero => omega | succ j => simp
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j => rw [dyckTildeD_succ_succ, ih (by omega), ih (by omega), mul_zero, add_zero]

/-- Nonnegativity of `dyckRecurrenceD` for all $i, j \in \mathbb{N}$ when
$2 \le k$. -/
theorem dyckRecurrenceD_nonneg {k : ℕ} (hk : 2 ≤ k) (i j : ℕ) : 0 ≤ dyckRecurrenceD k i j := by
  induction i generalizing j with
  | zero => rw [dyckRecurrenceD_zero]; split_ifs <;> norm_num
  | succ i ih =>
    cases j with
    | zero => exact ih (k - 1)
    | succ j =>
      by_cases hij : i < j
      · rw [dyckRecurrenceD_eq_zero_of_lt (by omega)]
      · exact add_nonneg
          (mul_nonneg (dyckWeightU_nonneg hk (by omega) (by omega) (by omega)) (ih j))
          (ih (j + k))

/-- Nonnegativity of `dyckTildeD` for all $i, j \in \mathbb{N}$ when $2 \le k$. -/
theorem dyckTildeD_nonneg {k : ℕ} (hk : 2 ≤ k) (i j : ℕ) : 0 ≤ dyckTildeD k i j := by
  induction i generalizing j with
  | zero => rw [dyckTildeD_zero]; split_ifs <;> norm_num
  | succ i ih =>
    cases j with
    | zero => exact ih (k - 1)
    | succ j =>
      by_cases hij : i < j
      · rw [dyckTildeD_eq_zero_of_lt (by omega)]
      · exact add_nonneg
          (mul_nonneg (tildeU_nonneg hk (by omega) (by omega) (by omega)) (ih j))
          (ih (j + k))

/-- Congruence support of `dyckRecurrenceD`: $d_{i, j} = 0$ unless $k \mid (i - j)$,
reflecting that each step $(1, 1)$ or $(1, -(k - 1))$ preserves $i - j \pmod k$. -/
theorem dyckRecurrenceD_eq_zero_of_not_dvd {k i j : ℕ} (hk : 2 ≤ k)
    (h : ¬ ((k : ℤ) ∣ ((i : ℤ) - (j : ℤ)))) : dyckRecurrenceD k i j = 0 := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact absurd ⟨0, by ring⟩ h
    | succ j => simp
  | succ i ih =>
    cases j with
    | zero =>
      rw [dyckRecurrenceD_succ_zero]
      refine ih fun hdvd ↦ h ?_
      have heq : ((i + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) = ((i : ℤ) - ((k - 1 : ℕ) : ℤ)) + (k : ℤ) := by
        omega
      rw [heq]; exact dvd_add hdvd (dvd_refl _)
    | succ j =>
      rw [dyckRecurrenceD_succ_succ]
      have h1 : ¬ ((k : ℤ) ∣ ((i : ℤ) - (j : ℤ))) := fun hdvd ↦ h (by
        rwa [show ((i + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) = (i : ℤ) - (j : ℤ) by omega])
      have h2 : ¬ ((k : ℤ) ∣ ((i : ℤ) - ((j + k : ℕ) : ℤ))) := fun hdvd ↦ h (by
        rw [show ((i + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) =
          ((i : ℤ) - ((j + k : ℕ) : ℤ)) + (k : ℤ) by omega]
        exact dvd_add hdvd (dvd_refl _))
      rw [ih h1, ih h2, mul_zero, add_zero]

/-- Congruence support of `dyckTildeD`: $\tilde{d}_{i, j} = 0$ unless
$k \mid (i - j)$. -/
theorem dyckTildeD_eq_zero_of_not_dvd {k i j : ℕ} (hk : 2 ≤ k)
    (h : ¬ ((k : ℤ) ∣ ((i : ℤ) - (j : ℤ)))) : dyckTildeD k i j = 0 := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact absurd ⟨0, by ring⟩ h
    | succ j => simp
  | succ i ih =>
    cases j with
    | zero =>
      rw [dyckTildeD_succ_zero]
      refine ih fun hdvd ↦ h ?_
      have heq : ((i + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) = ((i : ℤ) - ((k - 1 : ℕ) : ℤ)) + (k : ℤ) := by
        omega
      rw [heq]; exact dvd_add hdvd (dvd_refl _)
    | succ j =>
      rw [dyckTildeD_succ_succ]
      have h1 : ¬ ((k : ℤ) ∣ ((i : ℤ) - (j : ℤ))) := fun hdvd ↦ h (by
        rwa [show ((i + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) = (i : ℤ) - (j : ℤ) by omega])
      have h2 : ¬ ((k : ℤ) ∣ ((i : ℤ) - ((j + k : ℕ) : ℤ))) := fun hdvd ↦ h (by
        rw [show ((i + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) =
          ((i : ℤ) - ((j + k : ℕ) : ℤ)) + (k : ℤ) by omega]
        exact dvd_add hdvd (dvd_refl _))
      rw [ih h1, ih h2, mul_zero, add_zero]

/-- Strict positivity of `dyckRecurrenceD` throughout the reachable $k$-divisible
cone $j \le i$ with $k \mid (i - j)$ for $2 \le k$. -/
theorem dyckRecurrenceD_pos_of_dvd {k i j : ℕ} (hk : 2 ≤ k) (hj : j ≤ i)
    (hdvd : (k : ℤ) ∣ ((i : ℤ) - (j : ℤ))) : 0 < dyckRecurrenceD k i j := by
  induction i generalizing j with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0; simp
  | succ i ih =>
    cases j with
    | zero =>
      rw [dyckRecurrenceD_succ_zero]
      have hdvd_nat : k ∣ i + 1 := Int.ofNat_dvd.mp (by simpa using hdvd)
      have hle : k ≤ i + 1 := Nat.le_of_dvd (by omega) hdvd_nat
      refine ih (by omega) ?_
      rw [show (i : ℤ) - ((k - 1 : ℕ) : ℤ) = (((i + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) - (k : ℤ) by omega]
      exact dvd_sub hdvd (dvd_refl _)
    | succ j =>
      rw [dyckRecurrenceD_succ_succ]
      have hdvd' : (k : ℤ) ∣ ((i : ℤ) - (j : ℤ)) := by
        rwa [show (i : ℤ) - (j : ℤ) = ((i + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) by omega]
      exact add_pos_of_pos_of_nonneg
        (mul_pos (dyckWeightU_pos hk (by omega) (by omega) (by omega)) (ih (by omega) hdvd'))
        (dyckRecurrenceD_nonneg hk i (j + k))

/-- Return-to-origin positivity $0 < d_{kn, 0}$ for all $n \in \mathbb{N}$ when $2 \le k$. -/
theorem dyckRecurrenceD_mul_zero_pos {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    0 < dyckRecurrenceD k (k * n) 0 :=
  dyckRecurrenceD_pos_of_dvd hk (Nat.zero_le _) ⟨n, by push_cast; ring⟩

/-- Exact scaling relation $d_{i, j} = (k - 1)^{2 \lfloor ((k - 1) i + j) / k \rfloor}
\tilde{d}_{i, j}$ connecting the zero-drift recurrence $d_{i, j}$ with the unrescaled recurrence
$\tilde{d}_{i, j}$ for $2 \le k$. -/
theorem dyckRecurrenceD_eq_pow_mul_dyckTildeD {k : ℕ} (hk : 2 ≤ k) (i j : ℕ) :
    dyckRecurrenceD k i j =
      ((k : ℝ) - 1) ^ (2 * (((k - 1) * i + j) / k)) * dyckTildeD k i j := by
  induction i generalizing j with
  | zero => cases j <;> simp
  | succ i ih =>
    cases j with
    | zero =>
      rw [dyckRecurrenceD_succ_zero, dyckTildeD_succ_zero, ih (k - 1)]
      rw [show (k - 1) * (i + 1) + 0 = (k - 1) * i + (k - 1) by ring]
    | succ j =>
      rw [dyckRecurrenceD_succ_succ, dyckTildeD_succ_succ, ih j, ih (j + k),
        dyckWeightU_eq_mul_tildeU]
      have h1 : (k - 1) * (i + 1) + (j + 1) = ((k - 1) * i + j) + k := by
        zify [show 1 ≤ k by omega]; ring
      have h2 : ((k - 1) * (i + 1) + (j + 1)) / k = ((k - 1) * i + j) / k + 1 := by
        rw [h1, Nat.add_div_right _ (by omega)]
      have h3 : (k - 1) * i + (j + k) = (k - 1) * (i + 1) + (j + 1) := by
        zify [show 1 ≤ k by omega]; ring
      rw [h3, h2]; ring

/-- Return-to-origin scaling $d_{kn, 0} = (k - 1)^{2 (k - 1) n} \tilde{d}_{kn, 0}$ for
$2 \le k$. -/
theorem dyckRecurrenceD_mul_zero_eq_pow_mul_dyckTildeD {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    dyckRecurrenceD k (k * n) 0 =
      ((k : ℝ) - 1) ^ (2 * (k - 1) * n) * dyckTildeD k (k * n) 0 := by
  rw [dyckRecurrenceD_eq_pow_mul_dyckTildeD hk]
  have hdiv : ((k - 1) * (k * n) + 0) / k = (k - 1) * n := by
    rw [show (k - 1) * (k * n) + 0 = k * ((k - 1) * n) by ring, Nat.mul_div_right _ (by omega)]
  rw [hdiv, mul_assoc]

private lemma choose_step_ratio (a b : ℕ) :
    ((a + 1 + b : ℕ) : ℝ) * (Nat.choose (a + b) b : ℝ) =
      ((a + 1 : ℕ) : ℝ) * (Nat.choose (a + 1 + b) b : ℝ) := by
  norm_cast
  have h1 : (a + 1 + b).choose b = (a + 1 + b).choose (a + 1) := by
    simpa [Nat.add_assoc, Nat.add_comm] using Nat.choose_symm_add (a := b) (b := a + 1)
  have h2 : (a + b).choose b = (a + b).choose a := by
    simpa [Nat.add_comm] using Nat.choose_symm_add (a := b) (b := a)
  rw [h1, h2, show a + 1 + b = a + b + 1 by omega]
  linarith [Nat.add_one_mul_choose_eq (a + b) a]

private lemma dyckWeightU_mul_choose_pow_le {k i j a : ℕ} (hk : 2 ≤ k) (hj : j ≤ i)
    (h_ka : k * a = (k - 1) * i + j) :
    dyckWeightU k (i + 1) (j + 1) *
        ((Nat.choose (a + (k - 2)) (k - 2) : ℝ) * ((k : ℝ) - 1) ^ a) ≤
      (Nat.choose (a + 1 + (k - 2)) (k - 2) : ℝ) * ((k : ℝ) - 1) ^ (a + 1) := by
  rw [dyckWeightU_def]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) - 1 := by
    have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hden_eq : ((k : ℝ) - 1) * (((i : ℤ) + 1 : ℤ) : ℝ) + (((j : ℤ) + 1 : ℤ) : ℝ) =
      (k : ℝ) * ((a + 1 : ℕ) : ℝ) := by
    have h_int : ((k : ℤ) - 1) * ((i : ℤ) + 1) + ((j : ℤ) + 1) = (k : ℤ) * ((a : ℤ) + 1) := by
      have hka_z : (k : ℤ) * (a : ℤ) = ((k : ℤ) - 1) * (i : ℤ) + (j : ℤ) := by
        zify [show 1 ≤ k by omega] at h_ka; linarith
      linarith
    have h_real : (((((k : ℤ) - 1) * ((i : ℤ) + 1) + ((j : ℤ) + 1)) : ℤ) : ℝ) =
        (((k : ℤ) * ((a : ℤ) + 1) : ℤ) : ℝ) := by rw [h_int]
    push_cast at h_real ⊢; linarith
  have hnum_le : ((k : ℝ) - 1) * (((i : ℤ) + 1 : ℤ) - ((j : ℤ) + 1 : ℤ) + (k : ℝ)) ≤
      (k : ℝ) * ((a + 1 + (k - 2) : ℕ) : ℝ) := by
    have h_int : ((k : ℤ) - 1) * ((i : ℤ) - (j : ℤ) + (k : ℤ)) ≤
        (k : ℤ) * ((a : ℤ) + 1 + ((k : ℤ) - 2)) := by
      have hka_z : (k : ℤ) * (a : ℤ) = ((k : ℤ) - 1) * (i : ℤ) + (j : ℤ) := by
        zify [show 1 ≤ k by omega] at h_ka; linarith
      have hkj : 0 ≤ (k : ℤ) * (j : ℤ) := by positivity
      linarith
    have h_real : ((((k : ℤ) - 1) * ((i : ℤ) - (j : ℤ) + (k : ℤ)) : ℤ) : ℝ) ≤
        (((k : ℤ) * ((a : ℤ) + 1 + ((k : ℤ) - 2)) : ℤ) : ℝ) := by exact_mod_cast h_int
    push_cast [Nat.cast_sub hk] at h_real ⊢; linarith
  have hden_pos : (0 : ℝ) < (k : ℝ) * ((a + 1 : ℕ) : ℝ) := by positivity
  rw [hden_eq, div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  have hstep := choose_step_ratio a (k - 2)
  have h_nonneg : (0 : ℝ) ≤ ((k : ℝ) - 1) * (Nat.choose (a + (k - 2)) (k - 2) : ℝ) *
      ((k : ℝ) - 1) ^ a := by positivity
  calc ((k : ℝ) - 1) ^ 2 * (((i : ℤ) + 1 : ℤ) - ((j : ℤ) + 1 : ℤ) + (k : ℝ)) *
        ((Nat.choose (a + (k - 2)) (k - 2) : ℝ) * ((k : ℝ) - 1) ^ a)
      = (((k : ℝ) - 1) * (((i : ℤ) + 1 : ℤ) - ((j : ℤ) + 1 : ℤ) + (k : ℝ))) *
          (((k : ℝ) - 1) * (Nat.choose (a + (k - 2)) (k - 2) : ℝ) * ((k : ℝ) - 1) ^ a) := by ring
    _ ≤ ((k : ℝ) * ((a + 1 + (k - 2) : ℕ) : ℝ)) *
          (((k : ℝ) - 1) * (Nat.choose (a + (k - 2)) (k - 2) : ℝ) * ((k : ℝ) - 1) ^ a) :=
          mul_le_mul_of_nonneg_right hnum_le h_nonneg
    _ = (k : ℝ) * (((a + 1 + (k - 2) : ℕ) : ℝ) * (Nat.choose (a + (k - 2)) (k - 2) : ℝ)) *
          ((k : ℝ) - 1) ^ (a + 1) := by ring
    _ = (Nat.choose (a + 1 + (k - 2)) (k - 2) : ℝ) * ((k : ℝ) - 1) ^ (a + 1) *
          ((k : ℝ) * ((a + 1 : ℕ) : ℝ)) := by rw [hstep]; ring

/-- Explicit binomial upper bound on `dyckRecurrenceD` in the $k$-divisible cone
$j \le i$: writing $n = ((k - 1) i + j) / k$ and $m = (i - j) / k$, one has
$d_{i, j} \le \binom{n + k - 2}{k - 2} (k - 1)^n \binom{i}{m}$ for all $2 \le k$. -/
theorem dyckRecurrenceD_le_choose_mul_pow_mul_choose {k : ℕ} (hk : 2 ≤ k) {i j : ℕ} (hj : j ≤ i)
    (hdvd : (k : ℤ) ∣ ((i : ℤ) - (j : ℤ))) :
    dyckRecurrenceD k i j ≤
      (Nat.choose (((k - 1) * i + j) / k + (k - 2)) (k - 2) : ℝ) *
        ((k : ℝ) - 1) ^ (((k - 1) * i + j) / k) *
        (Nat.choose i ((i - j) / k) : ℝ) := by
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  induction i generalizing j with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0; simp
  | succ i ih =>
    cases j with
    | zero =>
      rw [dyckRecurrenceD_succ_zero]
      have hle : k ≤ i + 1 := Nat.le_of_dvd (by omega) (Int.ofNat_dvd.mp (by simpa using hdvd))
      have hdvd' : (k : ℤ) ∣ ((i : ℤ) - ((k - 1 : ℕ) : ℤ)) := by
        rw [show (i : ℤ) - ((k - 1 : ℕ) : ℤ) =
          (((i + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) - (k : ℤ) by omega]
        exact dvd_sub hdvd (dvd_refl _)
      have hn : ((k - 1) * (i + 1) + 0) / k = ((k - 1) * i + (k - 1)) / k := by
        rw [show (k - 1) * (i + 1) + 0 = (k - 1) * i + (k - 1) by ring]
      have hm : (i + 1 - 0) / k = (i - (k - 1)) / k + 1 := by
        rw [show i + 1 - 0 = (i - (k - 1)) + k by omega, Nat.add_div_right _ (by omega)]
      have hch : (Nat.choose i ((i - (k - 1)) / k) : ℝ) ≤
          (Nat.choose (i + 1) ((i - (k - 1)) / k + 1) : ℝ) := by
        norm_cast; rw [Nat.choose_succ_succ]; exact Nat.le_add_right _ _
      rw [hn, hm]
      exact (ih (by omega) hdvd').trans (mul_le_mul_of_nonneg_left hch (by positivity))
    | succ j =>
      rw [dyckRecurrenceD_succ_succ]
      have hj' : j ≤ i := by omega
      have hdvd' : (k : ℤ) ∣ ((i : ℤ) - (j : ℤ)) := by
        rwa [show (i : ℤ) - (j : ℤ) = ((i + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) by omega]
      have hdvd_ij : k ∣ (i - j) := Int.ofNat_dvd.mp (by
        rwa [show ((i - j : ℕ) : ℤ) = (i : ℤ) - (j : ℤ) by omega])
      let a := ((k - 1) * i + j) / k
      let m := (i - j) / k
      have h_ka : k * a = (k - 1) * i + j := by
        have hsum : ((k - 1) * i + j) + (i - j) = k * i := by
          zify [hj', show 1 ≤ k by omega]; ring
        exact Nat.mul_div_cancel'
          ((Nat.dvd_add_iff_left hdvd_ij).mpr (hsum.symm ▸ dvd_mul_right k i))
      have hn1 : ((k - 1) * (i + 1) + (j + 1)) / k = a + 1 := by
        have heq : (k - 1) * (i + 1) + (j + 1) = ((k - 1) * i + j) + k := by
          zify [show 1 ≤ k by omega]; ring
        rw [heq, Nat.add_div_right _ (by omega)]
      have hm1 : (i + 1 - (j + 1)) / k = m := by simp [m]
      rw [hn1, hm1]
      have hU_bound := dyckWeightU_mul_choose_pow_le hk hj' h_ka
      have hterm1 : dyckWeightU k (i + 1) (j + 1) * dyckRecurrenceD k i j ≤
          (Nat.choose (a + 1 + (k - 2)) (k - 2) : ℝ) * ((k : ℝ) - 1) ^ (a + 1) *
            (Nat.choose i m : ℝ) := by
        have hU0 := dyckWeightU_nonneg hk (by omega) (by omega) (by omega : (j : ℤ) + 1 ≤ i + 1 + k)
        calc dyckWeightU k (i + 1) (j + 1) * dyckRecurrenceD k i j
            ≤ dyckWeightU k (i + 1) (j + 1) *
                ((Nat.choose (a + (k - 2)) (k - 2) : ℝ) * ((k : ℝ) - 1) ^ a *
                  (Nat.choose i m : ℝ)) := mul_le_mul_of_nonneg_left (ih hj' hdvd') hU0
          _ = (dyckWeightU k (i + 1) (j + 1) *
                ((Nat.choose (a + (k - 2)) (k - 2) : ℝ) * ((k : ℝ) - 1) ^ a)) *
                (Nat.choose i m : ℝ) := by ring
          _ ≤ (Nat.choose (a + 1 + (k - 2)) (k - 2) : ℝ) * ((k : ℝ) - 1) ^ (a + 1) *
                (Nat.choose i m : ℝ) := mul_le_mul_of_nonneg_right hU_bound (by positivity)
      by_cases hjk : i < j + k
      · rw [dyckRecurrenceD_eq_zero_of_lt hjk, add_zero]
        refine hterm1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        norm_cast; cases m with
        | zero => simp
        | succ m' => rw [Nat.choose_succ_succ]; exact Nat.le_add_left _ _
      · push Not at hjk
        have hm_pos : 1 ≤ m := Nat.div_pos (by omega) (by omega)
        have hdvd2 : (k : ℤ) ∣ ((i : ℤ) - ((j + k : ℕ) : ℤ)) := by
          rw [show (i : ℤ) - ((j + k : ℕ) : ℤ) = ((i : ℤ) - (j : ℤ)) - (k : ℤ) by omega]
          exact dvd_sub hdvd' (dvd_refl _)
        have hn2 : ((k - 1) * i + (j + k)) / k = a + 1 := by
          rw [show (k - 1) * i + (j + k) = ((k - 1) * i + j) + k by omega,
            Nat.add_div_right _ (by omega)]
        have hm2 : (i - (j + k)) / k = m - 1 := by
          have hdiv : m = (i - (j + k)) / k + 1 := by
            dsimp [m]; rw [show i - j = (i - (j + k)) + k by omega, Nat.add_div_right _ (by omega)]
          omega
        have hterm2 : dyckRecurrenceD k i (j + k) ≤
            (Nat.choose (a + 1 + (k - 2)) (k - 2) : ℝ) * ((k : ℝ) - 1) ^ (a + 1) *
              (Nat.choose i (m - 1) : ℝ) := by simpa [hn2, hm2] using ih hjk hdvd2
        have hchoose_sum : (Nat.choose i m : ℝ) + (Nat.choose i (m - 1) : ℝ) =
            (Nat.choose (i + 1) m : ℝ) := by
          obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
          rw [hm']; norm_cast; simpa [Nat.add_comm] using (Nat.choose_succ_succ i m').symm
        calc dyckWeightU k (i + 1) (j + 1) * dyckRecurrenceD k i j + dyckRecurrenceD k i (j + k)
            ≤ (Nat.choose (a + 1 + (k - 2)) (k - 2) : ℝ) * ((k : ℝ) - 1) ^ (a + 1) *
                ((Nat.choose i m : ℝ) + (Nat.choose i (m - 1) : ℝ)) := by linarith
          _ = (Nat.choose (a + 1 + (k - 2)) (k - 2) : ℝ) * ((k : ℝ) - 1) ^ (a + 1) *
                (Nat.choose (i + 1) m : ℝ) := by rw [hchoose_sum]

/-- Checkpoint specialization of the binomial upper bound at $(kx, ky)$ for $2 \le k$ and
$y \le x$:
$d_{kx, ky} \le \binom{(k - 1) x + y + k - 2}{k - 2} (k - 1)^{(k - 1) x + y} \binom{kx}{x - y}$. -/
theorem dyckRecurrenceD_mul_le_choose_mul_pow_mul_choose {k : ℕ} (hk : 2 ≤ k) {x y : ℕ}
    (hy : y ≤ x) :
    dyckRecurrenceD k (k * x) (k * y) ≤
      (Nat.choose ((k - 1) * x + y + (k - 2)) (k - 2) : ℝ) *
        ((k : ℝ) - 1) ^ ((k - 1) * x + y) *
        (Nat.choose (k * x) (x - y) : ℝ) := by
  have hj : k * y ≤ k * x := Nat.mul_le_mul_left k hy
  have hdvd : (k : ℤ) ∣ (((k * x : ℕ) : ℤ) - ((k * y : ℕ) : ℤ)) :=
    ⟨(x : ℤ) - (y : ℤ), by push_cast; ring⟩
  have h1 : ((k - 1) * (k * x) + k * y) / k = (k - 1) * x + y := by
    rw [show (k - 1) * (k * x) + k * y = k * ((k - 1) * x + y) by ring,
      Nat.mul_div_right _ (by omega)]
  have h2 : (k * x - k * y) / k = x - y := by
    rw [← Nat.mul_sub_left_distrib, Nat.mul_div_right _ (by omega)]
  simpa [h1, h2] using dyckRecurrenceD_le_choose_mul_pow_mul_choose hk hj hdvd

/-- Binary ($k = 2$) checkpoint upper bound $d_{2x, 2y} \le \binom{2x}{x - y}$ for $y \le x$. -/
theorem dyckRecurrenceD_two_mul_le_choose {x y : ℕ} (hy : y ≤ x) :
    dyckRecurrenceD 2 (2 * x) (2 * y) ≤ (Nat.choose (2 * x) (x - y) : ℝ) := by
  have h := dyckRecurrenceD_mul_le_choose_mul_pow_mul_choose (by decide : 2 ≤ 2) hy
  norm_num at h
  exact h

/-- Concrete witness at $k = 3, x = 1, y = 1$ showing that $d_{3, 3} = 32 / 3 > 8 =
(3 - 1)^{(3 - 1) \cdot 1 + 1} \binom{3}{0}$. -/
theorem not_dyckRecurrenceD_three_three_le_pow_mul_choose :
    ¬ (dyckRecurrenceD 3 3 3 ≤ ((3 : ℝ) - 1) ^ ((3 - 1) * 1 + 1) * (Nat.choose 3 0 : ℝ)) := by
  have hd1 : dyckRecurrenceD 3 1 1 = 4 := by
    simp [dyckRecurrenceD_succ_succ, dyckWeightU_def, dyckRecurrenceD_eq_zero_of_lt]; norm_num
  have hd2 : dyckRecurrenceD 3 2 2 = 8 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, dyckRecurrenceD_succ_succ, hd1,
      dyckRecurrenceD_eq_zero_of_lt (by omega)]
    norm_num [dyckWeightU_def]
  have hd3 : dyckRecurrenceD 3 3 3 = 32 / 3 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, dyckRecurrenceD_succ_succ, hd2,
      dyckRecurrenceD_eq_zero_of_lt (by omega)]
    norm_num [dyckWeightU_def]
  rw [hd3]; norm_num

/-! ### 2. Backward path weights and reverse-induction monotonicity -/

/-- Backward lattice-path weight $p_{r, s, kn}$ counting weighted Dyck-like walks from $(r, s)$ to
$(kn, 0)$ staying in $y \ge 0$, defined for $r \le kn$ by reverse recursion from $r = kn$ and set
to $0$ for $kn < r$. -/
noncomputable def backwardPathWeightP (k n r s : ℕ) : ℝ :=
  if _ : k * n < r then 0
  else if _ : r = k * n then
    if s = 0 then 1 else 0
  else
    dyckWeightU k (r + 1) (s + 1) * backwardPathWeightP k n (r + 1) (s + 1) +
      (if k - 1 ≤ s then backwardPathWeightP k n (r + 1) (s - (k - 1)) else 0)
termination_by k * n + 1 - r

/-- Definitional unfolding of `backwardPathWeightP`. -/
theorem backwardPathWeightP_def (k n r s : ℕ) :
    backwardPathWeightP k n r s =
      if k * n < r then 0
      else if r = k * n then
        if s = 0 then 1 else 0
      else
        dyckWeightU k (r + 1) (s + 1) * backwardPathWeightP k n (r + 1) (s + 1) +
          (if k - 1 ≤ s then backwardPathWeightP k n (r + 1) (s - (k - 1)) else 0) := by
  rw [backwardPathWeightP]; simp only [dite_eq_ite]

@[simp, grind =]
theorem backwardPathWeightP_of_gt {k n r : ℕ} (h : k * n < r) (s : ℕ) :
    backwardPathWeightP k n r s = 0 := by
  rw [backwardPathWeightP_def, ite_eq_left h]

@[simp, grind =]
theorem backwardPathWeightP_self (k n s : ℕ) :
    backwardPathWeightP k n (k * n) s = if s = 0 then 1 else 0 := by
  rw [backwardPathWeightP_def, ite_eq_right (lt_irrefl _), ite_eq_left rfl]

/-- One-step backward recurrence for `backwardPathWeightP` when $r < kn$. -/
theorem backwardPathWeightP_of_lt {k n r : ℕ} (h : r < k * n) (s : ℕ) :
    backwardPathWeightP k n r s =
      dyckWeightU k (r + 1) (s + 1) * backwardPathWeightP k n (r + 1) (s + 1) +
        (if k - 1 ≤ s then backwardPathWeightP k n (r + 1) (s - (k - 1)) else 0) := by
  rw [backwardPathWeightP_def, ite_eq_right (by omega), ite_eq_right h.ne]

/-- Maximum-drop support bound: $p_{r, s, kn} = 0$ whenever $(k - 1) (kn - r) < s$. -/
theorem backwardPathWeightP_eq_zero_of_gt_maxDrop {k n r s : ℕ}
    (h : (k - 1) * (k * n - r) < s) : backwardPathWeightP k n r s = 0 := by
  by_cases hgt : k * n < r
  · exact backwardPathWeightP_of_gt hgt s
  · obtain ⟨d, hd⟩ : ∃ d, d = k * n - r := ⟨k * n - r, rfl⟩
    induction d generalizing r s with
    | zero =>
      have hr : r = k * n := by omega
      subst hr; simp [show s ≠ 0 by omega]
    | succ d ih =>
      have hr : r < k * n := by omega
      have hd' : d = k * n - (r + 1) := by omega
      have hmul : (k - 1) * (k * n - r) = (k - 1) * d + (k - 1) := by
        rw [show k * n - r = d + 1 by omega, Nat.mul_add, Nat.mul_one]
      rw [backwardPathWeightP_of_lt hr]
      have hlt1 : (k - 1) * (k * n - (r + 1)) < s + 1 := by rw [← hd']; omega
      rw [ih hlt1 (by omega) hd', mul_zero, zero_add]
      split_ifs with hks
      · have hlt2 : (k - 1) * (k * n - (r + 1)) < s - (k - 1) := by rw [← hd']; omega
        exact ih hlt2 (by omega) hd'
      · rfl

/-- Nonnegativity of `backwardPathWeightP` on the cone $s \le r$ when $2 \le k$. -/
theorem backwardPathWeightP_nonneg {k : ℕ} (hk : 2 ≤ k) (n : ℕ) {r s : ℕ} (hs : s ≤ r) :
    0 ≤ backwardPathWeightP k n r s := by
  by_cases hgt : k * n < r
  · simp [hgt]
  · obtain ⟨d, hd⟩ : ∃ d, d = k * n - r := ⟨k * n - r, rfl⟩
    induction d generalizing r s with
    | zero =>
      have hr : r = k * n := by omega
      subst hr; simp only [backwardPathWeightP_self]; split_ifs <;> norm_num
    | succ d ih =>
      rw [backwardPathWeightP_of_lt (by omega)]
      have hU := dyckWeightU_nonneg hk (by omega) (by omega) (by omega : (s : ℤ) + 1 ≤ r + 1 + k)
      have hp1 : 0 ≤ backwardPathWeightP k n (r + 1) (s + 1) := ih (by omega) (by omega) (by omega)
      have hp2 : 0 ≤ (if k - 1 ≤ s then backwardPathWeightP k n (r + 1) (s - (k - 1)) else 0) := by
        split_ifs
        · exact ih (by omega) (by omega) (by omega)
        · exact le_rfl
      exact add_nonneg (mul_nonneg hU hp1) hp2

/-- Universal one-step adjoint identity pairing any sequence $a_s$ supported on $s \le r$ against
the backward recurrence `backwardPathWeightP` for $1 \le k$ and $r < kn$. -/
private lemma sum_mul_backwardPathWeightP_eq_succ {k n r : ℕ} (hk : 1 ≤ k) (hr : r < k * n)
    (a : ℕ → ℝ) (ha : ∀ s, r < s → a s = 0) :
    ∑ s ∈ Finset.range (r + 1), a s * backwardPathWeightP k n r s =
      ∑ t ∈ Finset.range (r + 2),
        ((if t = 0 then 0 else dyckWeightU k (r + 1) t * a (t - 1)) + a (t + k - 1)) *
          backwardPathWeightP k n (r + 1) t := by
  have hlhs : ∑ s ∈ Finset.range (r + 1), a s * backwardPathWeightP k n r s =
      (∑ s ∈ Finset.range (r + 1),
        a s * (dyckWeightU k (r + 1) (s + 1) * backwardPathWeightP k n (r + 1) (s + 1))) +
      (∑ s ∈ Finset.range (r + 1),
        if k - 1 ≤ s then a s * backwardPathWeightP k n (r + 1) (s - (k - 1)) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [backwardPathWeightP_of_lt hr, mul_add]; split_ifs <;> ring
  have hext : (∑ s ∈ Finset.range (r + 1),
        if k - 1 ≤ s then a s * backwardPathWeightP k n (r + 1) (s - (k - 1)) else 0) =
      (∑ s ∈ Finset.range ((k - 1) + (r + 2)),
        if k - 1 ≤ s then a s * backwardPathWeightP k n (r + 1) (s - (k - 1)) else 0) := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun s _ hnot ↦ ?_
    rw [Finset.mem_range] at hnot
    rw [ha s (by omega), zero_mul, ite_self]
  have hshift : (∑ s ∈ Finset.range ((k - 1) + (r + 2)),
        if k - 1 ≤ s then a s * backwardPathWeightP k n (r + 1) (s - (k - 1)) else 0) =
      ∑ t ∈ Finset.range (r + 2), a (t + k - 1) * backwardPathWeightP k n (r + 1) t := by
    rw [Finset.sum_range_add]
    have hfirst : (∑ x ∈ Finset.range (k - 1),
        if k - 1 ≤ x then a x * backwardPathWeightP k n (r + 1) (x - (k - 1)) else 0) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ ite_eq_right (by rw [Finset.mem_range] at hx; omega)
    rw [hfirst, zero_add]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [ite_eq_left (by omega),
      show (k - 1 + t) - (k - 1) = t by omega, show k - 1 + t = t + k - 1 by omega]
  have hup : (∑ s ∈ Finset.range (r + 1),
        a s * (dyckWeightU k (r + 1) (s + 1) * backwardPathWeightP k n (r + 1) (s + 1))) =
      ∑ t ∈ Finset.range (r + 2),
        (if t = 0 then 0 else dyckWeightU k (r + 1) t * a (t - 1)) *
          backwardPathWeightP k n (r + 1) t := by
    rw [Finset.sum_range_succ' _ (r + 1)]
    simp only [↓reduceIte, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; push_cast; ring
  rw [hlhs, hext, hshift, hup, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Forward-backward path-splitting convolution: for every checkpoint time $r \le kn$ and
$2 \le k$, the total weight $d_{kn, 0}$ decomposes as $\sum_{s = 0}^r d_{r, s} p_{r, s, kn}$. -/
theorem dyckRecurrenceD_mul_zero_eq_sum_mul_backwardPathWeightP {k n r : ℕ} (hk : 2 ≤ k)
    (hr : r ≤ k * n) :
    dyckRecurrenceD k (k * n) 0 =
      ∑ s ∈ Finset.range (r + 1), dyckRecurrenceD k r s * backwardPathWeightP k n r s := by
  obtain ⟨d, hd⟩ : ∃ d, d = k * n - r := ⟨k * n - r, rfl⟩
  induction d generalizing r with
  | zero =>
    have hreq : r = k * n := by omega
    subst hreq
    simp only [backwardPathWeightP_self, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' (Finset.range (k * n + 1)) 0,
      ite_eq_left (Finset.mem_range.mpr (Nat.succ_pos _))]
  | succ d ih =>
    rw [ih (r := r + 1) (by omega) (by omega),
      sum_mul_backwardPathWeightP_eq_succ (by omega) (by omega) (dyckRecurrenceD k r)
        (fun s hs ↦ dyckRecurrenceD_eq_zero_of_lt hs)]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [← dyckRecurrenceD_succ]

/-- Evaluation of the backward path weight at the origin: $p_{0, 0, kn} = d_{kn, 0}$ for
$2 \le k$. -/
theorem backwardPathWeightP_zero_zero {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    backwardPathWeightP k n 0 0 = dyckRecurrenceD k (k * n) 0 := by
  simpa using
    (dyckRecurrenceD_mul_zero_eq_sum_mul_backwardPathWeightP hk (Nat.zero_le (k * n))).symm

/-- Single-checkpoint lower bound $d_{kx, 0} p_{kx, 0, kn} \le d_{kn, 0}$ for $2 \le k$ and
$x \le n$. -/
theorem dyckRecurrenceD_mul_backwardPathWeightP_le {k x n : ℕ} (hk : 2 ≤ k) (hx : x ≤ n) :
    dyckRecurrenceD k (k * x) 0 * backwardPathWeightP k n (k * x) 0 ≤
      dyckRecurrenceD k (k * n) 0 := by
  rw [dyckRecurrenceD_mul_zero_eq_sum_mul_backwardPathWeightP hk (Nat.mul_le_mul_left k hx)]
  refine Finset.single_le_sum
    (f := fun s ↦ dyckRecurrenceD k (k * x) s * backwardPathWeightP k n (k * x) s)
    (fun s hs ↦ ?_) (Finset.mem_range.mpr (Nat.succ_pos _))
  rw [Finset.mem_range] at hs
  exact mul_nonneg (dyckRecurrenceD_nonneg hk (k * x) s)
    (backwardPathWeightP_nonneg hk n (by omega))

/-- Key rational-function inequality driving the reverse-induction monotonicity of
$p_{r, s, kn} / (s + 1)$ across a jump of $k$ units in altitude. -/
private lemma alpha_add_beta_ge_shift {k r s : ℕ} (hk : 2 ≤ k) (hsr : s + k ≤ r) :
    (((s : ℝ) + 2) / ((s : ℝ) + 1)) * dyckWeightU k (r + 1) (s + 1) +
        (((s : ℝ) - (k : ℝ) + 2) / ((s : ℝ) + 1)) ≥
      (((s + k : ℝ) + 2) / ((s + k : ℝ) + 1)) * dyckWeightU k (r + 1) (s + k + 1) +
        (((s : ℝ) + 2) / ((s + k : ℝ) + 1)) := by
  rw [dyckWeightU_def, dyckWeightU_def]
  have hK : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hS : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hR : (s : ℝ) + (k : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsr
  let K : ℝ := (k : ℝ)
  let S : ℝ := (s : ℝ)
  let R : ℝ := (r : ℝ)
  let D1 : ℝ := (K - 1) * (R + 1) + (S + 1)
  let D2 : ℝ := (K - 1) * (R + 1) + (S + K + 1)
  have hSp1 : 0 < S + 1 := by dsimp [S]; linarith
  have hSKp1 : 0 < S + K + 1 := by dsimp [S, K]; linarith
  have hD1 : 0 < D1 := by dsimp [D1, K, R, S]; nlinarith
  have hD2 : 0 < D2 := by dsimp [D2, K, R, S]; nlinarith
  have hc1 : (((r : ℤ) + 1 : ℤ) : ℝ) - (((s : ℤ) + 1 : ℤ) : ℝ) + K = R - S + K := by
    dsimp [K, R, S]; push_cast; ring
  have hc2 : (K - 1) * (((r : ℤ) + 1 : ℤ) : ℝ) + (((s : ℤ) + 1 : ℤ) : ℝ) = D1 := by
    dsimp [D1, K, R, S]; push_cast; ring
  have hc3 : (((r : ℤ) + 1 : ℤ) : ℝ) - (((s : ℤ) + (k : ℤ) + 1 : ℤ) : ℝ) + K = R - S := by
    dsimp [K, R, S]; push_cast; ring
  have hc4 : (K - 1) * (((r : ℤ) + 1 : ℤ) : ℝ) + (((s : ℤ) + (k : ℤ) + 1 : ℤ) : ℝ) = D2 := by
    dsimp [D2, K, R, S]; push_cast; ring
  change ((S + 2) / (S + 1)) * _ + ((S - K + 2) / (S + 1)) ≥
    ((S + K + 2) / (S + K + 1)) * _ + ((S + 2) / (S + K + 1))
  rw [hc1, hc2, hc3, hc4]
  suffices hdiff : 0 ≤
      ((S + 2) / (S + 1)) * ((K - 1) ^ 2 * (R - S + K) / D1) + ((S - K + 2) / (S + 1)) -
        (((S + K + 2) / (S + K + 1)) * ((K - 1) ^ 2 * (R - S) / D2) +
          ((S + 2) / (S + K + 1))) by linarith
  have h_eq : ((S + 2) / (S + 1)) * ((K - 1) ^ 2 * (R - S + K) / D1) + ((S - K + 2) / (S + 1)) -
        (((S + K + 2) / (S + K + 1)) * ((K - 1) ^ 2 * (R - S) / D2) +
          ((S + 2) / (S + K + 1))) =
      (K ^ 2 * (K - 1) * (S + 2) *
        ((K - 1) * S ^ 2 + (2 * (K - 2) * (K + 2) + 5) * S +
          ((K - 2) * (K ^ 2 + 3 * K + 5) + 8) +
          (K - 1) * (S + K) * (R - S - K))) /
        ((S + 1) * (S + K + 1) * D1 * D2) := by
    field_simp [hSp1.ne', hSKp1.ne', hD1.ne', hD2.ne']
    dsimp [D1, D2]; ring
  rw [h_eq]
  have hKm2 : 0 ≤ K - 2 := by dsimp [K]; linarith
  have hKm1 : 0 ≤ K - 1 := by dsimp [K]; linarith
  have hv : 0 ≤ R - S - K := by dsimp [K, R, S]; linarith
  exact div_nonneg (by positivity) (by positivity)

/-- One-period case $s_2 = s + k$ of reverse-induction monotonicity for
$p_{r, s, kn} / (s + 1)$. -/
private lemma backwardPathWeightP_div_succ_step {k n r s : ℕ} (hk : 2 ≤ k) (hsr : s + k ≤ r)
    (hr : r ≤ k * n) :
    backwardPathWeightP k n r (s + k) / (((s + k : ℕ) : ℝ) + 1) ≤
      backwardPathWeightP k n r s / ((s : ℝ) + 1) := by
  obtain ⟨d, hd⟩ : ∃ d, d = k * n - r := ⟨k * n - r, rfl⟩
  induction d generalizing r s with
  | zero =>
    have hreq : r = k * n := by omega
    subst hreq
    rw [backwardPathWeightP_self, ite_eq_right (by omega : s + k ≠ 0), zero_div]
    exact div_nonneg (backwardPathWeightP_nonneg hk n (by omega)) (by positivity)
  | succ d ih =>
    have hrlt : r < k * n := by omega
    let q : ℕ → ℝ := fun t ↦ backwardPathWeightP k n (r + 1) t / ((t : ℝ) + 1)
    have hq_eq : ∀ t, backwardPathWeightP k n (r + 1) t = ((t : ℝ) + 1) * q t := fun t ↦ by
      dsimp [q]; field_simp [show ((t : ℝ) + 1) ≠ 0 by positivity]
    have hq_nonneg : 0 ≤ q (s + 1) :=
      div_nonneg (backwardPathWeightP_nonneg hk n (by omega)) (by positivity)
    have hq_step1 : q (s + 1 + k) ≤ q (s + 1) :=
      ih (r := r + 1) (s := s + 1) (by omega) (by omega) (by omega)
    have hp_sk : backwardPathWeightP k n r (s + k) / (((s + k : ℕ) : ℝ) + 1) =
        ((((s + k : ℝ) + 2) / ((s + k : ℝ) + 1)) * dyckWeightU k (r + 1) (s + k + 1)) *
          q (s + 1 + k) +
        (((s : ℝ) + 2) / ((s + k : ℝ) + 1)) * q (s + 1) := by
      rw [backwardPathWeightP_of_lt hrlt (s + k), ite_eq_left (by omega),
        show s + k - (k - 1) = s + 1 by omega, hq_eq (s + k + 1), hq_eq (s + 1),
        show s + k + 1 = s + 1 + k by omega]
      have hden : ((s : ℝ) + (k : ℝ) + 1) ≠ 0 := by positivity
      push_cast; field_simp [hden]; ring
    have hα_sk_nonneg : 0 ≤
        (((s + k : ℝ) + 2) / ((s + k : ℝ) + 1)) * dyckWeightU k (r + 1) (s + k + 1) :=
      mul_nonneg (by positivity) (dyckWeightU_nonneg hk (by omega) (by omega) (by omega))
    have hcoeff := alpha_add_beta_ge_shift hk hsr
    have h1 := mul_le_mul_of_nonneg_left hq_step1 hα_sk_nonneg
    by_cases hks : k - 1 ≤ s
    · have hq_step0 : q (s + 1) ≤ q (s - (k - 1)) := by
        have h := ih (r := r + 1) (s := s - (k - 1)) (by omega) (by omega) (by omega)
        rwa [show s - (k - 1) + k = s + 1 by omega] at h
      have hp_s : backwardPathWeightP k n r s / ((s : ℝ) + 1) =
          ((((s : ℝ) + 2) / ((s : ℝ) + 1)) * dyckWeightU k (r + 1) (s + 1)) * q (s + 1) +
          (((s : ℝ) - (k : ℝ) + 2) / ((s : ℝ) + 1)) * q (s - (k - 1)) := by
        rw [backwardPathWeightP_of_lt hrlt s, ite_eq_left hks, hq_eq (s + 1), hq_eq (s - (k - 1))]
        have hc : ((s - (k - 1) : ℕ) : ℝ) + 1 = (s : ℝ) - (k : ℝ) + 2 := by
          rw [Nat.cast_sub hks, Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring
        rw [hc]
        field_simp [show ((s : ℝ) + 1) ≠ 0 by positivity]
        push_cast; ring
      have hβ_nonneg : 0 ≤ ((s : ℝ) - (k : ℝ) + 2) / ((s : ℝ) + 1) := by
        have hc : ((k - 1 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hks
        rw [Nat.cast_sub (by omega : 1 ≤ k)] at hc; push_cast at hc
        exact div_nonneg (by linarith) (by positivity)
      rw [hp_sk, hp_s]
      linarith [mul_le_mul_of_nonneg_left hq_step0 hβ_nonneg,
        mul_le_mul_of_nonneg_right hcoeff hq_nonneg]
    · have hp_s : backwardPathWeightP k n r s / ((s : ℝ) + 1) =
          ((((s : ℝ) + 2) / ((s : ℝ) + 1)) * dyckWeightU k (r + 1) (s + 1)) * q (s + 1) := by
        rw [backwardPathWeightP_of_lt hrlt s, ite_eq_right hks, add_zero, hq_eq (s + 1)]
        field_simp [show ((s : ℝ) + 1) ≠ 0 by positivity]
        push_cast; ring
      have hβ_nonpos : ((s : ℝ) - (k : ℝ) + 2) / ((s : ℝ) + 1) ≤ 0 := by
        have hlt' : (s : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast (show s + 2 ≤ k by omega)
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      rw [hp_sk, hp_s]
      linarith [mul_le_mul_of_nonneg_right (show (((s + k : ℝ) + 2) / ((s + k : ℝ) + 1)) *
        dyckWeightU k (r + 1) (s + k + 1) + (((s : ℝ) + 2) / ((s + k : ℝ) + 1)) ≤
        (((s : ℝ) + 2) / ((s : ℝ) + 1)) * dyckWeightU k (r + 1) (s + 1) by linarith) hq_nonneg]

private lemma backwardPathWeightP_div_succ_mul_steps {k n r : ℕ} (hk : 2 ≤ k) (hr : r ≤ k * n) :
    ∀ m s : ℕ, s + k * m ≤ r →
      backwardPathWeightP k n r (s + k * m) / (((s + k * m : ℕ) : ℝ) + 1) ≤
        backwardPathWeightP k n r s / ((s : ℝ) + 1)
  | 0, s, _ => by simp
  | m + 1, s, hsr => by
    have heq : s + k * (m + 1) = (s + k * m) + k := by ring
    rw [heq]
    exact (backwardPathWeightP_div_succ_step hk (by omega) hr).trans
      (backwardPathWeightP_div_succ_mul_steps hk hr m s (by omega))

/-- Reverse-induction monotonicity of normalized backward path weights along residue classes modulo
$k$: for $2 \le k$, $s_1 < s_2 \le r \le kn$, and $k \mid (s_2 - s_1)$, one has
$\frac{p_{r, s_2, kn}}{s_2 + 1} \le \frac{p_{r, s_1, kn}}{s_1 + 1}$. -/
theorem backwardPathWeightP_div_succ_anti {k n r s₁ s₂ : ℕ} (hk : 2 ≤ k) (hs : s₁ < s₂)
    (hs₂ : s₂ ≤ r) (hr : r ≤ k * n) (hdvd : k ∣ (s₂ - s₁)) :
    backwardPathWeightP k n r s₂ / ((s₂ : ℝ) + 1) ≤
      backwardPathWeightP k n r s₁ / ((s₁ : ℝ) + 1) := by
  obtain ⟨m, hm⟩ := hdvd
  have hs₂_eq : s₂ = s₁ + k * m := by
    have hle : s₁ ≤ s₂ := hs.le
    omega
  rw [hs₂_eq]
  exact backwardPathWeightP_div_succ_mul_steps hk hr m s₁ (hs₂_eq ▸ hs₂)

/-- Linear altitude comparison $p_{kx, ky, kn} \le (ky + 1) p_{kx, 0, kn}$ at $k$-divisible
checkpoints for $2 \le k$, $x \le n$, and $y \le x$. -/
theorem backwardPathWeightP_mul_le_succ_mul_zero {k n x y : ℕ} (hk : 2 ≤ k) (hx : x ≤ n)
    (hy : y ≤ x) :
    backwardPathWeightP k n (k * x) (k * y) ≤
      ((k * y : ℝ) + 1) * backwardPathWeightP k n (k * x) 0 := by
  cases y with
  | zero => simp
  | succ y =>
    have hanti := backwardPathWeightP_div_succ_anti hk
      (n := n) (r := k * x) (s₁ := 0) (s₂ := k * (y + 1))
      (Nat.mul_pos (by omega) (by omega)) (Nat.mul_le_mul_left k hy) (Nat.mul_le_mul_left k hx)
      ⟨y + 1, by simp⟩
    simp only [Nat.cast_zero, zero_add, div_one] at hanti
    rw [div_le_iff₀ (by positivity)] at hanti
    push_cast at hanti ⊢; linarith

/-! ### 3. Checkpoint-truncated recurrence, union bound, and binomial Chernoff bound -/

/-- Predicate identifying bad checkpoints $(i, j) = (kx, ky)$ with $x > I$ and $y > x^{3/4}$. -/
def isBadCheckpoint (k I i j : ℕ) : Prop :=
  ∃ x y : ℕ, i = k * x ∧ j = k * y ∧ I < x ∧ (x : ℝ) ^ (3 / 4 : ℝ) < (y : ℝ)

/-- Definitional unfolding of `isBadCheckpoint`. -/
theorem isBadCheckpoint_def (k I i j : ℕ) :
    isBadCheckpoint k I i j ↔
      ∃ x y : ℕ, i = k * x ∧ j = k * y ∧ I < x ∧ (x : ℝ) ^ (3 / 4 : ℝ) < (y : ℝ) := Iff.rfl

/-- Characterization of `isBadCheckpoint` at $(kx, ky)$ when $1 \le k$. -/
theorem isBadCheckpoint_mul_iff {k : ℕ} (hk : 1 ≤ k) (I x y : ℕ) :
    isBadCheckpoint k I (k * x) (k * y) ↔ I < x ∧ (x : ℝ) ^ (3 / 4 : ℝ) < (y : ℝ) := by
  rw [isBadCheckpoint_def]
  refine ⟨fun ⟨x', y', hx, hy, hIx, hyx⟩ ↦ ?_, fun ⟨hIx, hyx⟩ ↦ ⟨x, y, rfl, rfl, hIx, hyx⟩⟩
  obtain rfl := Nat.eq_of_mul_eq_mul_left (by omega) hx
  obtain rfl := Nat.eq_of_mul_eq_mul_left (by omega) hy
  exact ⟨hIx, hyx⟩

private lemma not_isBadCheckpoint_of_le {k I i : ℕ} (hk : 1 ≤ k) (hi : i ≤ k * I) (j : ℕ) :
    ¬ isBadCheckpoint k I i j := by
  rintro ⟨x, _, rfl, _, hIx, _⟩
  exact absurd (Nat.le_of_mul_le_mul_left hi (by omega)) (by omega)

private lemma not_isBadCheckpoint_zero_right {k : ℕ} (hk : 1 ≤ k) (I i : ℕ) :
    ¬ isBadCheckpoint k I i 0 := by
  rintro ⟨x, y, _, hy, _, hyx⟩
  have hy0 : y = 0 := by
    rcases Nat.mul_eq_zero.mp hy.symm with hk0 | hy0 <;> omega
  subst hy0
  have h0 : (0 : ℝ) ≤ (x : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg x) _
  simp at hyx; linarith

/-- Pathwise checkpoint-truncated Dyck-like recurrence eliminating walks that visit any bad
checkpoint $(kx, ky)$ with $x > I$ and $y > x^{3/4}$. -/
noncomputable def dyckTruncD (k I : ℕ) : ℕ → ℕ → ℝ
  | 0, j =>
      @ite ℝ (isBadCheckpoint k I 0 j) (Classical.propDecidable _) 0 (if j = 0 then 1 else 0)
  | i + 1, j =>
      @ite ℝ (isBadCheckpoint k I (i + 1) j) (Classical.propDecidable _) 0
        ((if j = 0 then 0 else dyckWeightU k (i + 1) j * dyckTruncD k I i (j - 1)) +
          dyckTruncD k I i (j + k - 1))

/-- Definitional unfolding of `dyckTruncD` at arbitrary $(i, j) \in \mathbb{N}^2$. -/
theorem dyckTruncD_def (k I i j : ℕ) :
    dyckTruncD k I i j =
      @ite ℝ (isBadCheckpoint k I i j) (Classical.propDecidable _) 0
        (if i = 0 then (if j = 0 then 1 else 0)
        else (if j = 0 then 0 else dyckWeightU k i j * dyckTruncD k I (i - 1) (j - 1)) +
          dyckTruncD k I (i - 1) (j + k - 1)) := by
  cases i <;> simp [dyckTruncD]

/-- Vanishing of `dyckTruncD` at every bad checkpoint. -/
@[simp, grind =]
theorem dyckTruncD_of_isBadCheckpoint {k I i j : ℕ} (h : isBadCheckpoint k I i j) :
    dyckTruncD k I i j = 0 := by cases i <;> simp [dyckTruncD, h]

/-- Evaluation of `dyckTruncD` at $i = 0$ outside bad checkpoints. -/
theorem dyckTruncD_zero_of_not_isBadCheckpoint {k I j : ℕ} (h : ¬ isBadCheckpoint k I 0 j) :
    dyckTruncD k I 0 j = if j = 0 then 1 else 0 := by simp [dyckTruncD, h]

/-- Evaluation of `dyckTruncD` at $i = 0$ when $1 \le k$. -/
theorem dyckTruncD_zero {k : ℕ} (hk : 1 ≤ k) (I j : ℕ) :
    dyckTruncD k I 0 j = if j = 0 then 1 else 0 :=
  dyckTruncD_zero_of_not_isBadCheckpoint (not_isBadCheckpoint_of_le hk (Nat.zero_le _) j)

/-- Step recurrence for `dyckTruncD` at $(i + 1, j)$ when $(i + 1, j)$ is not a bad
checkpoint. -/
theorem dyckTruncD_succ_of_not_isBadCheckpoint {k I i j : ℕ}
    (h : ¬ isBadCheckpoint k I (i + 1) j) :
    dyckTruncD k I (i + 1) j =
      (if j = 0 then 0 else dyckWeightU k (i + 1) j * dyckTruncD k I i (j - 1)) +
        dyckTruncD k I i (j + k - 1) := by simp [dyckTruncD, h]

/-- Above-diagonal vanishing of `dyckTruncD`: vanishes whenever $i < j$. -/
theorem dyckTruncD_eq_zero_of_lt {k I i j : ℕ} (h : i < j) : dyckTruncD k I i j = 0 := by
  induction i generalizing j with
  | zero =>
    classical
    by_cases hbad : isBadCheckpoint k I 0 j
    · exact dyckTruncD_of_isBadCheckpoint hbad
    · rw [dyckTruncD_zero_of_not_isBadCheckpoint hbad, ite_eq_right (by omega)]
  | succ i ih =>
    classical
    by_cases hbad : isBadCheckpoint k I (i + 1) j
    · exact dyckTruncD_of_isBadCheckpoint hbad
    · rw [dyckTruncD_succ_of_not_isBadCheckpoint hbad, ite_eq_right (by omega),
        ih (by omega), ih (by omega), mul_zero, add_zero]

/-- Nonnegativity of `dyckTruncD` for all $I, i, j \in \mathbb{N}$ when $2 \le k$. -/
theorem dyckTruncD_nonneg {k : ℕ} (hk : 2 ≤ k) (I i j : ℕ) : 0 ≤ dyckTruncD k I i j := by
  induction i generalizing j with
  | zero => rw [dyckTruncD_zero (by omega)]; split_ifs <;> norm_num
  | succ i ih =>
    by_cases hij : i + 1 < j
    · rw [dyckTruncD_eq_zero_of_lt hij]
    · classical
      by_cases hbad : isBadCheckpoint k I (i + 1) j
      · rw [dyckTruncD_of_isBadCheckpoint hbad]
      · rw [dyckTruncD_succ_of_not_isBadCheckpoint hbad]
        refine add_nonneg ?_ (ih (j + k - 1))
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (dyckWeightU_nonneg hk (by omega) (by omega) (by omega)) (ih (j - 1))

/-- Pointwise domination $\mathrm{dyckTruncD}(k, I, i, j) \le d_{i, j}$ for all $I, i, j \in
\mathbb{N}$ when $2 \le k$. -/
theorem dyckTruncD_le_dyckRecurrenceD {k : ℕ} (hk : 2 ≤ k) (I i j : ℕ) :
    dyckTruncD k I i j ≤ dyckRecurrenceD k i j := by
  induction i generalizing j with
  | zero => rw [dyckTruncD_zero (by omega), dyckRecurrenceD_zero]
  | succ i ih =>
    by_cases hij : i + 1 < j
    · rw [dyckTruncD_eq_zero_of_lt hij, dyckRecurrenceD_eq_zero_of_lt hij]
    · classical
      by_cases hbad : isBadCheckpoint k I (i + 1) j
      · rw [dyckTruncD_of_isBadCheckpoint hbad]; exact dyckRecurrenceD_nonneg hk (i + 1) j
      · rw [dyckTruncD_succ_of_not_isBadCheckpoint hbad, dyckRecurrenceD_succ]
        refine add_le_add ?_ (ih (j + k - 1))
        split_ifs
        · exact le_rfl
        · exact mul_le_mul_of_nonneg_left (ih (j - 1))
            (dyckWeightU_nonneg hk (by omega) (by omega) (by omega))

/-- Congruence support of `dyckTruncD`: vanishes unless $k \mid (i - j)$ when
$2 \le k$. -/
theorem dyckTruncD_eq_zero_of_not_dvd {k I i j : ℕ} (hk : 2 ≤ k)
    (h : ¬ ((k : ℤ) ∣ ((i : ℤ) - (j : ℤ)))) : dyckTruncD k I i j = 0 :=
  le_antisymm
    ((dyckTruncD_le_dyckRecurrenceD hk I i j).trans_eq (dyckRecurrenceD_eq_zero_of_not_dvd hk h))
    (dyckTruncD_nonneg hk I i j)

/-- Up to step $i \le k I$, `dyckTruncD` coincides with
`dyckRecurrenceD`. -/
theorem dyckTruncD_eq_dyckRecurrenceD_of_le {k I i : ℕ} (hk : 1 ≤ k) (hi : i ≤ k * I) (j : ℕ) :
    dyckTruncD k I i j = dyckRecurrenceD k i j := by
  induction i generalizing j with
  | zero => rw [dyckTruncD_zero hk, dyckRecurrenceD_zero]
  | succ i ih =>
    rw [dyckTruncD_succ_of_not_isBadCheckpoint (not_isBadCheckpoint_of_le hk hi j),
      dyckRecurrenceD_succ, ih (by omega) (j + k - 1)]
    split_ifs
    · rfl
    · rw [ih (by omega) (j - 1)]

/-- Agreement of the truncated and untruncated return-to-origin counts for $n \le I$ and
$2 \le k$. -/
theorem dyckTruncD_eq_of_le {k I n : ℕ} (hk : 2 ≤ k) (hn : n ≤ I) :
    dyckTruncD k I (k * n) 0 = dyckRecurrenceD k (k * n) 0 :=
  dyckTruncD_eq_dyckRecurrenceD_of_le (by omega) (Nat.mul_le_mul_left k hn) 0

private lemma exists_dyckTruncD_ne_zero_sub {k I : ℕ} (hk : 1 ≤ k) :
    ∀ m i₀ j : ℕ, dyckTruncD k I (i₀ + m) j ≠ 0 →
      ∃ s : ℕ, j ≤ s + m ∧ dyckTruncD k I i₀ s ≠ 0
  | 0, i₀, j, hne => ⟨j, by omega, hne⟩
  | m + 1, i₀, j, hne => by
    rw [show i₀ + (m + 1) = (i₀ + m) + 1 by omega] at hne
    have hnotbad : ¬ isBadCheckpoint k I ((i₀ + m) + 1) j := fun hbad ↦
      hne (dyckTruncD_of_isBadCheckpoint hbad)
    rw [dyckTruncD_succ_of_not_isBadCheckpoint hnotbad] at hne
    by_cases h2 : dyckTruncD k I (i₀ + m) (j + k - 1) ≠ 0
    · obtain ⟨s, hs, hsne⟩ := exists_dyckTruncD_ne_zero_sub hk m i₀ (j + k - 1) h2
      exact ⟨s, by omega, hsne⟩
    · push Not at h2
      rw [h2, add_zero] at hne
      have hj0 : j ≠ 0 := by rintro rfl; simp at hne
      rw [ite_eq_right hj0] at hne
      obtain ⟨s, hs, hsne⟩ :=
        exists_dyckTruncD_ne_zero_sub hk m i₀ (j - 1) (right_ne_zero_of_mul hne)
      exact ⟨s, by omega, hsne⟩

/-- Altitude support bound for `dyckTruncD`: whenever $2 \le k$, $k (I + 1) \le i$,
and $\mathrm{dyckTruncD}(k, I, i, j) \ne 0$, the altitude satisfies
$j \le k \lfloor i / k \rfloor^{3/4} + k$. -/
theorem dyckTruncD_altitude_le_of_ne_zero {k I i j : ℕ} (hk : 2 ≤ k) (hi : k * (I + 1) ≤ i)
    (hne : dyckTruncD k I i j ≠ 0) :
    (j : ℝ) ≤ (k : ℝ) * (((i / k : ℕ) : ℝ) ^ (3 / 4 : ℝ)) + (k : ℝ) := by
  let x := i / k
  have hdivmod : k * x + i % k = i := Nat.div_add_mod i k
  rw [← hdivmod] at hne
  obtain ⟨s, hjs, hsne⟩ := exists_dyckTruncD_ne_zero_sub (by omega) (i % k) (k * x) j hne
  have hmod_lt : i % k < k := Nat.mod_lt i (by omega)
  have hIx : I < x := by
    have hle : I + 1 ≤ x := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
    omega
  have hdvd_diff : (k : ℤ) ∣ (((k * x : ℕ) : ℤ) - (s : ℤ)) := by
    by_contra hndvd; exact hsne (dyckTruncD_eq_zero_of_not_dvd hk hndvd)
  have hdvd_s : k ∣ s := Int.ofNat_dvd.mp (by
    rw [show (s : ℤ) = ((k * x : ℕ) : ℤ) - (((k * x : ℕ) : ℤ) - (s : ℤ)) by ring]
    exact dvd_sub ⟨x, by push_cast; ring⟩ hdvd_diff)
  obtain ⟨y, rfl⟩ := hdvd_s
  have hnotbad : ¬ isBadCheckpoint k I (k * x) (k * y) := fun hbad ↦
    hsne (dyckTruncD_of_isBadCheckpoint hbad)
  rw [isBadCheckpoint_mul_iff (by omega)] at hnotbad
  have hy_le : (y : ℝ) ≤ (x : ℝ) ^ (3 / 4 : ℝ) := by
    by_contra hlt; push Not at hlt; exact hnotbad ⟨hIx, hlt⟩
  have hjs' : (j : ℝ) ≤ (k : ℝ) * (y : ℝ) + (k : ℝ) := by
    exact_mod_cast (show j ≤ k * y + k by omega)
  linarith [mul_le_mul_of_nonneg_left hy_le (Nat.cast_nonneg k)]

private lemma sum_badCheckpoint_filter_eq {k : ℕ} (hk : 2 ≤ k) (I n : ℕ)
    [DecidableRel (isBadCheckpoint k I)] :
    (∑ r ∈ Finset.range (k * n),
      ∑ t ∈ (Finset.range (r + 2)).filter (fun t ↦ isBadCheckpoint k I (r + 1) t),
        dyckRecurrenceD k (r + 1) t * backwardPathWeightP k n (r + 1) t) =
      ∑ x ∈ Finset.Ico (I + 1) n,
        ∑ y ∈ (Finset.Icc 1 x).filter (fun y : ℕ ↦ (x : ℝ) ^ (3 / 4 : ℝ) < (y : ℝ)),
          dyckRecurrenceD k (k * x) (k * y) * backwardPathWeightP k n (k * x) (k * y) := by
  let B : ℕ → ℝ := fun m ↦
    ∑ t ∈ (Finset.range (m + 1)).filter (fun t ↦ isBadCheckpoint k I m t),
      dyckRecurrenceD k m t * backwardPathWeightP k n m t
  change ∑ r ∈ Finset.range (k * n), B (r + 1) = _
  have hB_kn : B (k * n) = 0 := Finset.sum_eq_zero fun t ht ↦ by
    rw [Finset.mem_filter] at ht
    rcases eq_or_ne t 0 with rfl | ht0
    · exact absurd ht.2 (not_isBadCheckpoint_zero_right (by omega) I (k * n))
    · simp [backwardPathWeightP_self, ht0]
  have hB_not_dvd : ∀ m, ¬ (k ∣ m) → B m = 0 := fun m hndvd ↦ Finset.sum_eq_zero fun t ht ↦ by
    rw [Finset.mem_filter] at ht
    obtain ⟨x, _, hm, _, _, _⟩ := ht.2
    exact absurd ⟨x, hm⟩ hndvd
  have hB_le_I : ∀ x ≤ I, B (k * x) = 0 := fun x hx ↦ Finset.sum_eq_zero fun t ht ↦ by
    rw [Finset.mem_filter] at ht
    exact absurd ht.2 (not_isBadCheckpoint_of_le (by omega) (Nat.mul_le_mul_left k hx) t)
  have h1 : ∑ r ∈ Finset.range (k * n), B (r + 1) = ∑ m ∈ Finset.Icc 1 (k * n), B m := by
    refine Finset.sum_nbij (fun r ↦ r + 1) ?_ (fun r₁ _ r₂ _ h ↦ by dsimp at h; omega) ?_
      (fun _ _ ↦ rfl)
    · intro r hr; rw [Finset.mem_range] at hr; rw [Finset.mem_Icc]; omega
    · intro m hm; rw [Finset.mem_coe, Finset.mem_Icc] at hm
      exact ⟨m - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩
  have h2 : ∑ m ∈ Finset.Icc 1 (k * n), B m =
      ∑ m ∈ (Finset.Icc 1 (k * n)).filter (fun m ↦ k ∣ m), B m := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnot ↦ ?_
    rw [Finset.mem_filter] at hnot
    exact hB_not_dvd m (fun hdvd ↦ hnot ⟨hm, hdvd⟩)
  have h3 : ∑ m ∈ (Finset.Icc 1 (k * n)).filter (fun m ↦ k ∣ m), B m =
      ∑ x ∈ Finset.Icc 1 n, B (k * x) := by
    symm
    refine Finset.sum_nbij (fun x ↦ k * x) ?_
      (fun _ _ _ _ hmul ↦ Nat.eq_of_mul_eq_mul_left (by omega) hmul) ?_ (fun _ _ ↦ rfl)
    · intro x hx; rw [Finset.mem_Icc] at hx
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨Nat.mul_pos (by omega) hx.1, Nat.mul_le_mul_left k hx.2⟩, ⟨x, rfl⟩⟩
    · intro m hm; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm
      obtain ⟨x, rfl⟩ := hm.2
      have hx1 : 1 ≤ x := by
        rcases eq_or_ne x 0 with rfl | hx0
        · exfalso; linarith [hm.1.1]
        · omega
      exact ⟨x, Finset.mem_coe.mpr
        (Finset.mem_Icc.mpr ⟨hx1, Nat.le_of_mul_le_mul_left hm.1.2 (by omega)⟩), rfl⟩
  have h4 : ∑ x ∈ Finset.Icc 1 n, B (k * x) = ∑ x ∈ Finset.Ico (I + 1) n, B (k * x) := by
    symm
    refine Finset.sum_subset (fun x hx ↦ ?_) fun x hx hnot ↦ ?_
    · rw [Finset.mem_Ico] at hx; rw [Finset.mem_Icc]; omega
    · rw [Finset.mem_Icc] at hx; rw [Finset.mem_Ico] at hnot
      rcases eq_or_ne x n with rfl | hxn
      · exact hB_kn
      · exact hB_le_I x (by omega)
  rw [h1, h2, h3, h4]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.mem_Ico] at hx
  symm
  refine Finset.sum_nbij (fun y ↦ k * y) ?_
    (fun _ _ _ _ hmul ↦ Nat.eq_of_mul_eq_mul_left (by omega) hmul) ?_ (fun _ _ ↦ rfl)
  · intro y hy
    rw [Finset.mem_filter, Finset.mem_Icc] at hy
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by nlinarith, (isBadCheckpoint_mul_iff (by omega) I x y).mpr ⟨by omega, hy.2⟩⟩
  · intro t ht
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht
    obtain ⟨x', y, hx', rfl, _, hyx'⟩ := ht.2
    obtain rfl := Nat.eq_of_mul_eq_mul_left (by omega) hx'
    have hy_pos : 1 ≤ y := by
      rcases eq_or_ne y 0 with rfl | hy0
      · exfalso
        have h0 : (0 : ℝ) ≤ (x : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg x) _
        simp at hyx'; linarith
      · omega
    have hy_le : y ≤ x :=
      Nat.le_of_mul_le_mul_left (show k * y ≤ k * x by linarith [ht.1]) (by omega)
    exact ⟨y, Finset.mem_coe.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hy_pos, hy_le⟩, hyx'⟩), rfl⟩

/-- Union bound over bad checkpoints: for $2 \le k$ and all $I, n \in \mathbb{N}$, the weight of
walks reaching $(kn, 0)$ that visit at least one bad checkpoint $(kx, ky)$ ($I < x < n$,
$y > x^{3/4}$) is bounded by the sum of $d_{kx, ky} p_{kx, ky, kn}$ over all such checkpoints. -/
theorem dyckRecurrenceD_sub_dyckTruncD_le_sum {k : ℕ} (hk : 2 ≤ k) (I n : ℕ) :
    dyckRecurrenceD k (k * n) 0 - dyckTruncD k I (k * n) 0 ≤
      ∑ x ∈ Finset.Ico (I + 1) n,
        ∑ y ∈ (Finset.Icc 1 x).filter (fun y : ℕ ↦ (x : ℝ) ^ (3 / 4 : ℝ) < (y : ℝ)),
          dyckRecurrenceD k (k * x) (k * y) * backwardPathWeightP k n (k * x) (k * y) := by
  classical
  let G : ℕ → ℝ := fun r ↦
    ∑ s ∈ Finset.range (r + 1),
      (dyckRecurrenceD k r s - dyckTruncD k I r s) * backwardPathWeightP k n r s
  have hG0 : G 0 = 0 := by simp [G, dyckTruncD_zero (by omega : 1 ≤ k)]
  have hGkn : G (k * n) = dyckRecurrenceD k (k * n) 0 - dyckTruncD k I (k * n) 0 := by
    dsimp [G]
    simp only [backwardPathWeightP_self, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' (Finset.range (k * n + 1)) 0,
      ite_eq_left (Finset.mem_range.mpr (Nat.succ_pos _))]
  have hG_step : ∀ r, r < k * n → G (r + 1) - G r ≤
      ∑ t ∈ (Finset.range (r + 2)).filter (fun t ↦ isBadCheckpoint k I (r + 1) t),
        dyckRecurrenceD k (r + 1) t * backwardPathWeightP k n (r + 1) t := by
    intro r hr
    have hGr := sum_mul_backwardPathWeightP_eq_succ (by omega) hr
      (fun s ↦ dyckRecurrenceD k r s - dyckTruncD k I r s)
      (fun s hs ↦ by rw [dyckRecurrenceD_eq_zero_of_lt hs, dyckTruncD_eq_zero_of_lt hs, sub_self])
    dsimp [G]
    rw [hGr, ← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    rw [Finset.mem_range] at ht
    let stepT : ℝ :=
      (if t = 0 then 0 else dyckWeightU k (r + 1) t * dyckTruncD k I r (t - 1)) +
        dyckTruncD k I r (t + k - 1)
    have hsimpl : ((if t = 0 then 0 else
          dyckWeightU k (r + 1) t * (dyckRecurrenceD k r (t - 1) - dyckTruncD k I r (t - 1))) +
        (dyckRecurrenceD k r (t + k - 1) - dyckTruncD k I r (t + k - 1))) =
        dyckRecurrenceD k (r + 1) t - stepT := by
      rw [dyckRecurrenceD_succ]; dsimp [stepT]; split_ifs <;> ring
    rw [hsimpl, show (dyckRecurrenceD k (r + 1) t - dyckTruncD k I (r + 1) t) *
          backwardPathWeightP k n (r + 1) t -
        (dyckRecurrenceD k (r + 1) t - stepT) * backwardPathWeightP k n (r + 1) t =
        (stepT - dyckTruncD k I (r + 1) t) * backwardPathWeightP k n (r + 1) t by ring]
    by_cases hbad : isBadCheckpoint k I (r + 1) t
    · rw [ite_eq_left hbad, dyckTruncD_of_isBadCheckpoint hbad, sub_zero]
      have hstep_le : stepT ≤ dyckRecurrenceD k (r + 1) t := by
        rw [dyckRecurrenceD_succ]; dsimp [stepT]
        refine add_le_add ?_ (dyckTruncD_le_dyckRecurrenceD hk I r (t + k - 1))
        split_ifs
        · exact le_rfl
        · exact mul_le_mul_of_nonneg_left (dyckTruncD_le_dyckRecurrenceD hk I r (t - 1))
            (dyckWeightU_nonneg hk (by omega) (by omega) (by omega))
      exact mul_le_mul_of_nonneg_right hstep_le (backwardPathWeightP_nonneg hk n (by omega))
    · rw [ite_eq_right hbad, dyckTruncD_succ_of_not_isBadCheckpoint hbad, sub_self, zero_mul]
  calc dyckRecurrenceD k (k * n) 0 - dyckTruncD k I (k * n) 0
      = G (k * n) - G 0 := by rw [hGkn, hG0, sub_zero]
    _ = ∑ r ∈ Finset.range (k * n), (G (r + 1) - G r) := (Finset.sum_range_sub G (k * n)).symm
    _ ≤ ∑ r ∈ Finset.range (k * n),
          ∑ t ∈ (Finset.range (r + 2)).filter (fun t ↦ isBadCheckpoint k I (r + 1) t),
            dyckRecurrenceD k (r + 1) t * backwardPathWeightP k n (r + 1) t :=
        Finset.sum_le_sum fun r hr ↦ hG_step r (Finset.mem_range.mp hr)
    _ = ∑ x ∈ Finset.Ico (I + 1) n,
          ∑ y ∈ (Finset.Icc 1 x).filter (fun y : ℕ ↦ (x : ℝ) ^ (3 / 4 : ℝ) < (y : ℝ)),
            dyckRecurrenceD k (k * x) (k * y) * backwardPathWeightP k n (k * x) (k * y) :=
        sum_badCheckpoint_filter_eq hk I n

/-- Quadratic upper bound $e^{-t} - 1 \le -t + t^2 / 2$ for all $t \ge 0$. -/
private lemma exp_neg_sub_one_le {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) - 1 ≤ -t + t ^ 2 / 2 := by
  have hd : ∀ u : ℝ, HasDerivAt
      (((fun _ : ℝ ↦ (1 : ℝ)) - (fun x : ℝ ↦ x) + (fun x : ℝ ↦ x * x / 2)) -
        (Real.exp ∘ Neg.neg))
      ((0 - 1 + (1 * u + u * 1) / 2) - Real.exp (-u) * (-1)) u := fun u ↦
    (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).add
      (((hasDerivAt_id' u).mul (hasDerivAt_id' u)).div_const 2)).sub
      ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id' u).neg)
  have hmono := monotone_of_hasDerivAt_nonneg hd fun u ↦ by
    change 0 ≤ (0 - 1 + (1 * u + u * 1) / 2) - Real.exp (-u) * (-1)
    linarith [Real.add_one_le_exp (-u)]
  have h0 := hmono ht
  simp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply, neg_zero, Real.exp_zero] at h0
  nlinarith

/-- Binomial Chernoff upper tail bound: for $2 \le k$, $1 \le x$, and $y \le x$,
$\frac{(k - 1)^{(k - 1) x + y}}{k^{kx}} \binom{kx}{x - y} \le \exp(-y^2 / (2x))$. -/
theorem binomial_chernoff_le_exp {k x y : ℕ} (hk : 2 ≤ k) (hx : 1 ≤ x) (hy : y ≤ x) :
    ((k : ℝ) - 1) ^ ((k - 1) * x + y) / (k : ℝ) ^ (k * x) * (Nat.choose (k * x) (x - y) : ℝ) ≤
      Real.exp (- (y : ℝ) ^ 2 / (2 * (x : ℝ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hxk : x ≤ k * x := Nat.le_mul_of_pos_left x (by omega)
  let p : ℝ := 1 / (k : ℝ)
  let t : ℝ := (y : ℝ) / (x : ℝ)
  have ht_nonneg : 0 ≤ t := div_nonneg (Nat.cast_nonneg y) hx_pos.le
  have hp_pos : 0 < p := div_pos zero_lt_one hk_pos
  have h1mp_nonneg : 0 ≤ 1 - p := by
    dsimp [p]; rw [sub_nonneg, div_le_one hk_pos]; linarith
  have hkx : k * x = (k - 1) * x + x := by zify [show 1 ≤ k by omega]; ring
  have hexp_sub : k * x - (x - y) = (k - 1) * x + y := by omega
  have hsingle : (p * Real.exp (-t)) ^ (x - y) * (1 - p) ^ ((k - 1) * x + y) *
        (Nat.choose (k * x) (x - y) : ℝ) ≤
      (p * Real.exp (-t) + (1 - p)) ^ (k * x) := by
    rw [add_pow]
    have hle := Finset.single_le_sum (f := fun m ↦
      (p * Real.exp (-t)) ^ m * (1 - p) ^ (k * x - m) * (Nat.choose (k * x) m : ℝ))
      (fun m _ ↦ by positivity) (Finset.mem_range.mpr (by omega : x - y < k * x + 1))
    simpa [hexp_sub] using hle
  have hmgf : (p * Real.exp (-t) + (1 - p)) ^ (k * x) ≤
      Real.exp ((x : ℝ) * (-t + t ^ 2 / 2)) := by
    have hbase_le : p * Real.exp (-t) + (1 - p) ≤ Real.exp (p * (-t + t ^ 2 / 2)) := by
      calc p * Real.exp (-t) + (1 - p) = p * (Real.exp (-t) - 1) + 1 := by ring
        _ ≤ p * (-t + t ^ 2 / 2) + 1 := by
            linarith [mul_le_mul_of_nonneg_left (exp_neg_sub_one_le ht_nonneg) hp_pos.le]
        _ ≤ Real.exp (p * (-t + t ^ 2 / 2)) := Real.add_one_le_exp _
    calc (p * Real.exp (-t) + (1 - p)) ^ (k * x)
        ≤ (Real.exp (p * (-t + t ^ 2 / 2))) ^ (k * x) :=
          pow_le_pow_left₀ (by positivity) hbase_le (k * x)
      _ = Real.exp (((k * x : ℕ) : ℝ) * (p * (-t + t ^ 2 / 2))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp ((x : ℝ) * (-t + t ^ 2 / 2)) := by
          congr 1; dsimp [p]; push_cast; field_simp [hk_pos.ne']
  have hpow_rewrite : p ^ (x - y) * (1 - p) ^ ((k - 1) * x + y) =
      ((k : ℝ) - 1) ^ ((k - 1) * x + y) / (k : ℝ) ^ (k * x) := by
    have h1mp : 1 - p = ((k : ℝ) - 1) / (k : ℝ) := by dsimp [p]; field_simp [hk_pos.ne']
    rw [h1mp, div_pow, div_pow, one_pow, one_div_mul_eq_div, div_div, ← pow_add,
      show (k - 1) * x + y + (x - y) = k * x by omega]
  have hexp_pow : (p * Real.exp (-t)) ^ (x - y) =
      p ^ (x - y) * Real.exp (-t * ((x - y : ℕ) : ℝ)) := by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  have hlhs_eq : ((k : ℝ) - 1) ^ ((k - 1) * x + y) / (k : ℝ) ^ (k * x) *
        (Nat.choose (k * x) (x - y) : ℝ) =
      ((p * Real.exp (-t)) ^ (x - y) * (1 - p) ^ ((k - 1) * x + y) *
        (Nat.choose (k * x) (x - y) : ℝ)) * Real.exp (t * ((x - y : ℕ) : ℝ)) := by
    rw [hexp_pow, ← hpow_rewrite]
    have hcancel : Real.exp (-t * ((x - y : ℕ) : ℝ)) * Real.exp (t * ((x - y : ℕ) : ℝ)) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc p ^ (x - y) * (1 - p) ^ ((k - 1) * x + y) * (Nat.choose (k * x) (x - y) : ℝ)
        = (p ^ (x - y) * (1 - p) ^ ((k - 1) * x + y) * (Nat.choose (k * x) (x - y) : ℝ)) *
            (Real.exp (-t * ((x - y : ℕ) : ℝ)) * Real.exp (t * ((x - y : ℕ) : ℝ))) := by
            rw [hcancel, mul_one]
      _ = ((p ^ (x - y) * Real.exp (-t * ((x - y : ℕ) : ℝ))) * (1 - p) ^ ((k - 1) * x + y) *
            (Nat.choose (k * x) (x - y) : ℝ)) * Real.exp (t * ((x - y : ℕ) : ℝ)) := by ring
  rw [hlhs_eq]
  calc ((p * Real.exp (-t)) ^ (x - y) * (1 - p) ^ ((k - 1) * x + y) *
        (Nat.choose (k * x) (x - y) : ℝ)) * Real.exp (t * ((x - y : ℕ) : ℝ))
      ≤ Real.exp ((x : ℝ) * (-t + t ^ 2 / 2)) * Real.exp (t * ((x - y : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (hsingle.trans hmgf) (Real.exp_pos _).le
    _ = Real.exp ((x : ℝ) * (-t + t ^ 2 / 2) + t * ((x - y : ℕ) : ℝ)) :=
        (Real.exp_add _ _).symm
    _ = Real.exp (- (y : ℝ) ^ 2 / (2 * (x : ℝ))) := by
        congr 1; rw [Nat.cast_sub hy]; dsimp [t]; field_simp [hx_pos.ne']; ring

end Papers.arxiv_2404_08415
