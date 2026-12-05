module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manosij Ghosh Dastidar and Michael Wallner,
"Asymptotics of relaxed k-ary trees", arXiv:2404.08415 (v1), https://arxiv.org/abs/2404.08415.
Original paper copyright (c) 2024 Manosij Ghosh Dastidar and Michael Wallner, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2404_08415.DecoratedPaths
public import Papers.arxiv_2404_08415.DyckRecurrence

import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Coordinate Bridge and Stirling Reduction to the Dyck-Like Recurrence (`arXiv:2404.08415`)

Lean 4 formalization (in Lean with standard axioms) of the rescaled North-East path recurrence,
the affine coordinate transformation to the generalized Dyck-like recurrence, the drift analysis of
the unrescaled and rescaled step weights, and the Stirling asymptotic reduction on the main
diagonal from Manosij Ghosh Dastidar and Michael Wallner, *Asymptotics of relaxed $k$-ary trees*
(`arXiv:2404.08415v1`).

## Main declarations

- **Rescaled North-East recurrence**:
  - `tildeR`, `tildeR_def`, `tildeR_zero_right`,
    `tildeR_eq_zero`, `tildeR_eq_add`: factorial-rescaled path count
    $\tilde{r}_{n, m} = r_{n, m} / n!$ and its boundary conditions and bivariate recurrence.
  - `tildeRUnrepaired`, `tildeRUnrepaired_ne_rec`: erratum witness for
    the notation collision in the denominator of $\tilde{r}_{n, m}$ off the diagonal for $k \ge 3$.
- **Coordinate transformation and diagonal identity**:
  - `dyckTildeD_eq_tildeR`, `dyckTildeD_mul_zero_eq_tildeR`: exact
    identification $\tilde{d}_{i, j} = \tilde{r}_{((k - 1) i + j) / k,\, (i - j) / k}$ on the
    $k$-divisible cone $j \le i$ and specialization at $(kn, 0)$.
  - `relaxedPathCount_diag_eq_dyckRecurrenceD`: exact diagonal identity
    $r_{(k - 1) n, n} = \frac{((k - 1) n)!}{(k - 1)^{2 (k - 1) n}} d_{kn, 0}$.
- **Step-weight drift analysis**:
  - `tildeStepDrift`, `dyckStepDrift`,
    `dyckStepDrift_eq_div`: piecewise step-weight drifts $\tilde{\delta}(i, j)$ and
    $\delta(i, j)$ and closed rational formula for $\delta(i, j)$ when $j \ge k - 1$.
  - `tildeStepDrift_sub_isBigO`, `dyckStepDrift_sub_isBigO`,
    `tendsto_tildeStepDrift_two_zero`, `tendsto_dyckStepDrift_zero`:
    $O(1 / i)$ and $O(1 / i^2)$ asymptotic expansions and zero-drift limits as $i \to \infty$.
- **Stirling asymptotic reduction**:
  - `isEquivalent_factorial_mul_div_pow`,
    `isEquivalent_relaxedPathCount_diag`: asymptotic equivalence reducing
    $r_{(k - 1) n, n}$ to $\sqrt{k - 1} (2 \pi)^{1 - k / 2} \frac{(n!)^{k - 1}}{(k - 1)^{(k - 1) n}}
    n^{1 - k / 2} d_{kn, 0}$ as $n \to \infty$.

## Source correspondence

Corresponds to `main.tex`:
- `\label{sec:rectrafo}` (`main.tex:514–549`): `tildeR`,
  `tildeR_eq_add`, and `dyckTildeD_eq_tildeR`.
- `\label{sec:rectrafo}` (`main.tex:552–595`),
  `\label{eq:Uijrelaxed}`: `tildeStepDrift`, `dyckStepDrift`,
  `dyckStepDrift_eq_div`, `tildeStepDrift_sub_isBigO`, and
  `dyckStepDrift_sub_isBigO`.
- `\label{eq:rkndijrelaxed}` (`main.tex:597–607`):
  `relaxedPathCount_diag_eq_dyckRecurrenceD`,
  `isEquivalent_factorial_mul_div_pow`, and
  `isEquivalent_relaxedPathCount_diag`.

## Formalization Notes

- In `arXiv:2404.08415v1`, Section 3.1 (`main.tex:520–524`), the rescaling is written
  $\tilde{r}_{n, m} = \frac{r_{n, m}}{((k - 1) n)!}$ by reusing the tree-size parameter $n$ from
  the target diagonal point $((k - 1) n, n)$ (compare `main.tex:601`, where
  $r_{(k - 1) n, n} = ((k - 1) n)! \tilde{r}_{(k - 1) n, n}$). At a general lattice point $(n, m)$,
  rescaling by the first-coordinate factorial $n!$ (`tildeR`) satisfies the stated
  recurrence $\tilde{r}_{n, m} = \frac{m + 1}{n} \tilde{r}_{n - 1, m} + \tilde{r}_{n, m - 1}$ for
  all $k \ge 2$ (`tildeR_eq_add`) and agrees with dividing by $((k - 1) n)!$ on the
  diagonal $((k - 1) n, n)$, whereas dividing by $((k - 1) n)!$ at every $(n, m)$ introduces an
  extra factor $\frac{((k - 1)(n - 1))!}{((k - 1) n)!} n \ne 1$ for $k \ge 3$ (witnessed at
  $k = 3, n = 3, m = 1$ by `tildeRUnrepaired_ne_rec`).
-/

public section

open scoped Asymptotics

namespace Papers.arxiv_2404_08415

/-! ### 1. Rescaled North-East recurrence $\tilde{r}_{n, m}$ -/

/-- Factorial-rescaled horizontally $k$-decorated path count $\tilde{r}_{n, m} = r_{n, m} / n!$. -/
noncomputable def tildeR (k n m : ℕ) : ℝ :=
  (relaxedPathCount k n m : ℝ) / (n.factorial : ℝ)

/-- Definitional unfolding of `tildeR`. -/
theorem tildeR_def (k n m : ℕ) :
    tildeR k n m = (relaxedPathCount k n m : ℝ) / (n.factorial : ℝ) := by rfl

/-- Boundary evaluation $\tilde{r}_{n, 0} = (n!)^{-1}$ along the horizontal axis $m = 0$. -/
@[simp, grind =]
theorem tildeR_zero_right (k n : ℕ) : tildeR k n 0 = (n.factorial : ℝ)⁻¹ := by
  rw [tildeR_def, relaxedPathCount_zero_right, Nat.cast_one, one_div]

/-- Vanishing $\tilde{r}_{n, m} = 0$ strictly above the diagonal $(k - 1) m \le n$. -/
theorem tildeR_eq_zero {k n m : ℕ} (h : n < (k - 1) * m) : tildeR k n m = 0 := by
  rw [tildeR_def, relaxedPathCount_eq_zero h, Nat.cast_zero, zero_div]

/-- Rescaled North-East step recurrence
$\tilde{r}_{n, m} = \frac{m + 1}{n} \tilde{r}_{n - 1, m} + \tilde{r}_{n, m - 1}$ on or below the
diagonal $(k - 1) m \le n$ for $1 \le m$ and $1 \le n$. -/
theorem tildeR_eq_add {k n m : ℕ} (hm : 1 ≤ m) (hdiag : (k - 1) * m ≤ n) (hn : 1 ≤ n) :
    tildeR k n m = ((m : ℝ) + 1) / (n : ℝ) * tildeR k (n - 1) m + tildeR k n (m - 1) := by
  rw [tildeR_def, tildeR_def, tildeR_def, relaxedPathCount_eq_add hm hdiag hn]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hfac_eq : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    cases n with
    | zero => omega
    | succ n => simp [Nat.factorial_succ]
  have hfac_ne : ((n - 1).factorial : ℝ) ≠ 0 := by positivity
  push_cast
  rw [hfac_eq]
  field_simp [hn_pos.ne', hfac_ne]
  ring

/-- Literal denominator formula $r_{n, m} / ((k - 1) n)!$ used to witness the off-diagonal notation
collision for $k \ge 3$. -/
noncomputable def tildeRUnrepaired (k n m : ℕ) : ℝ :=
  (relaxedPathCount k n m : ℝ) / (((k - 1) * n).factorial : ℝ)

/-- Definitional unfolding of `tildeRUnrepaired`. -/
theorem tildeRUnrepaired_def (k n m : ℕ) :
    tildeRUnrepaired k n m =
      (relaxedPathCount k n m : ℝ) / (((k - 1) * n).factorial : ℝ) := by rfl

/-- Concrete witness at $k = 3, n = 3, m = 1$ (with $(k - 1) m = 2 \le 3 = n$) showing that
dividing by $((k - 1) n)!$ at general $(n, m)$ does not satisfy the rescaled recurrence
$\tilde{r}_{n, m} = \frac{m + 1}{n} \tilde{r}_{n - 1, m} + \tilde{r}_{n, m - 1}$. -/
theorem tildeRUnrepaired_ne_rec :
    tildeRUnrepaired 3 3 1 ≠
      ((1 : ℝ) + 1) / (3 : ℝ) * tildeRUnrepaired 3 2 1 + tildeRUnrepaired 3 3 0 := by
  have hr11 : relaxedPathCount 3 1 1 = 0 := relaxedPathCount_eq_zero (by omega)
  have hr21 : relaxedPathCount 3 2 1 = 1 := by
    rw [relaxedPathCount_eq_add (by omega) (by omega) (by omega),
      relaxedPathCount_zero_right, hr11]
  have hr31 : relaxedPathCount 3 3 1 = 3 := by
    rw [relaxedPathCount_eq_add (by omega) (by omega) (by omega),
      relaxedPathCount_zero_right, hr21]
  rw [tildeRUnrepaired_def, tildeRUnrepaired_def, tildeRUnrepaired_def,
    hr31, hr21, relaxedPathCount_zero_right]
  norm_num [Nat.factorial]

/-! ### 2. Coordinate transformation to $\tilde{d}_{i, j}$ and exact diagonal identity -/

/-- Exact coordinate bridge between the unrescaled Dyck-like recurrence $\tilde{d}_{i, j}$ and the
rescaled North-East recurrence $\tilde{r}_{n, m}$: for $2 \le k$, $j \le i$, and $k \mid (i - j)$,
setting $n = ((k - 1) i + j) / k$ and $m = (i - j) / k$ gives
$\tilde{d}_{i, j} = \tilde{r}_{n, m}$. -/
theorem dyckTildeD_eq_tildeR {k i j : ℕ} (hk : 2 ≤ k) (hj : j ≤ i) (hdvd : k ∣ i - j) :
    dyckTildeD k i j = tildeR k (((k - 1) * i + j) / k) ((i - j) / k) := by
  induction i generalizing j with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0
    simp [Nat.factorial]
  | succ i ih =>
    cases j with
    | zero =>
      rw [dyckTildeD_succ_zero]
      have hdvd1 : k ∣ i + 1 := by simpa using hdvd
      obtain ⟨m, hm_eq⟩ := hdvd1
      cases m with
      | zero => omega
      | succ m =>
        have hki : k - 1 ≤ i := by
          have hkm : k ≤ k * (m + 1) := Nat.le_mul_of_pos_right k (Nat.succ_pos m)
          omega
        have hij_sub : i - (k - 1) = k * m := by
          have hkm : k * (m + 1) = k * m + k := by ring
          omega
        have hdvd' : k ∣ i - (k - 1) := ⟨m, hij_sub⟩
        rw [ih hki hdvd']
        have hn_lhs : ((k - 1) * i + (k - 1)) / k = (k - 1) * (m + 1) := by
          have h1 : (k - 1) * i + (k - 1) = (k - 1) * (i + 1) := by ring
          rw [h1, hm_eq, show (k - 1) * (k * (m + 1)) = k * ((k - 1) * (m + 1)) by ring,
            Nat.mul_div_right _ (by omega)]
        have hm_lhs : (i - (k - 1)) / k = m := by
          rw [hij_sub, Nat.mul_div_right _ (by omega)]
        have hn_rhs : ((k - 1) * (i + 1) + 0) / k = (k - 1) * (m + 1) := by
          rw [Nat.add_zero, hm_eq, show (k - 1) * (k * (m + 1)) = k * ((k - 1) * (m + 1)) by ring,
            Nat.mul_div_right _ (by omega)]
        have hm_rhs : (i + 1 - 0) / k = m + 1 := by
          rw [Nat.sub_zero, hm_eq, Nat.mul_div_right _ (by omega)]
        rw [hn_lhs, hm_lhs, hn_rhs, hm_rhs]
        have hn_pos : 1 ≤ (k - 1) * (m + 1) := Nat.mul_pos (by omega) (Nat.succ_pos m)
        rw [tildeR_eq_add (Nat.succ_pos m) le_rfl hn_pos,
          tildeR_eq_zero (n := (k - 1) * (m + 1) - 1) (m := m + 1) (by omega),
          mul_zero, zero_add]
        rfl
    | succ j =>
      rw [dyckTildeD_succ_succ]
      have hj' : j ≤ i := by omega
      have hdvd' : k ∣ i - j := by simpa [Nat.succ_sub_succ_eq_sub] using hdvd
      have ⟨m, hm_eq⟩ := hdvd'
      have hi_eq : i = j + k * m := by omega
      let n₀ := (k - 1) * m + j
      have hn₀_mul : (k - 1) * i + j = k * n₀ := by
        dsimp [n₀]
        rw [hi_eq]
        zify [show 1 ≤ k by omega]
        ring
      have hn₀_div : ((k - 1) * i + j) / k = n₀ := by
        rw [hn₀_mul, Nat.mul_div_right _ (by omega)]
      have hm_div : (i - j) / k = m := by
        rw [hm_eq, Nat.mul_div_right _ (by omega)]
      have hn1_div : ((k - 1) * (i + 1) + (j + 1)) / k = n₀ + 1 := by
        have h1 : (k - 1) * (i + 1) + (j + 1) = ((k - 1) * i + j) + k := by
          zify [show 1 ≤ k by omega]
          ring
        rw [h1, hn₀_mul, show k * n₀ + k = k * (n₀ + 1) by ring, Nat.mul_div_right _ (by omega)]
      have hm1_div : (i + 1 - (j + 1)) / k = m := by
        simpa [Nat.succ_sub_succ_eq_sub] using hm_div
      have hU_eq : tildeU k (i + 1) (j + 1) = ((m : ℝ) + 1) / ((n₀ + 1 : ℕ) : ℝ) := by
        rw [tildeU_def]
        have hk_ne : (k : ℝ) ≠ 0 := by positivity
        have hnum : (((i : ℤ) + 1 : ℤ) : ℝ) - (((j : ℤ) + 1 : ℤ) : ℝ) + (k : ℝ) =
            (k : ℝ) * ((m : ℝ) + 1) := by
          have h_nat : (i - j) + k = k * (m + 1) := by rw [hm_eq]; ring
          have h_real : (((i - j + k : ℕ) : ℝ)) = ((k * (m + 1) : ℕ) : ℝ) := by rw [h_nat]
          push_cast [Nat.cast_sub hj'] at h_real ⊢
          linarith
        have hden : ((k : ℝ) - 1) * (((i : ℤ) + 1 : ℤ) : ℝ) + (((j : ℤ) + 1 : ℤ) : ℝ) =
            (k : ℝ) * ((n₀ + 1 : ℕ) : ℝ) := by
          have h_nat : (k - 1) * (i + 1) + (j + 1) = k * (n₀ + 1) := by
            have h1 : (k - 1) * (i + 1) + (j + 1) = ((k - 1) * i + j) + k := by
              zify [show 1 ≤ k by omega]; ring
            rw [h1, hn₀_mul]; ring
          have h_real : ((((k - 1) * (i + 1) + (j + 1) : ℕ) : ℝ)) =
              ((k * (n₀ + 1) : ℕ) : ℝ) := by rw [h_nat]
          push_cast [Nat.cast_sub (show 1 ≤ k by omega)] at h_real ⊢
          linarith
        rw [hnum, hden, mul_div_mul_left _ _ hk_ne]
      rw [ih hj' hdvd', hn₀_div, hm_div, hn1_div, hm1_div, hU_eq]
      cases m with
      | zero =>
        have hij_eq : i = j := by omega
        rw [dyckTildeD_eq_zero_of_lt (by omega : i < j + k), add_zero,
          tildeR_zero_right, tildeR_zero_right, Nat.factorial_succ]
        push_cast
        have hn1_ne : ((n₀ : ℝ) + 1) ≠ 0 := by positivity
        have hfac_ne : (n₀.factorial : ℝ) ≠ 0 := by positivity
        field_simp [hn1_ne, hfac_ne]
        ring
      | succ m =>
        have hjk : j + k ≤ i := by
          have hkm : k ≤ k * (m + 1) := Nat.le_mul_of_pos_right k (Nat.succ_pos m)
          omega
        have hij_k : i - (j + k) = k * m := by
          rw [hi_eq, show j + k * (m + 1) = (j + k) + k * m by ring, Nat.add_sub_cancel_left]
        have hdvd2 : k ∣ i - (j + k) := ⟨m, hij_k⟩
        have hn2_div : ((k - 1) * i + (j + k)) / k = n₀ + 1 := by
          rw [show (k - 1) * i + (j + k) = ((k - 1) * i + j) + k by ring, hn₀_mul,
            show k * n₀ + k = k * (n₀ + 1) by ring, Nat.mul_div_right _ (by omega)]
        have hm2_div : (i - (j + k)) / k = m := by
          rw [hij_k, Nat.mul_div_right _ (by omega)]
        rw [ih hjk hdvd2, hn2_div, hm2_div]
        have hdiag : (k - 1) * (m + 1) ≤ n₀ + 1 := by
          dsimp [n₀]
          omega
        simpa using (tildeR_eq_add (Nat.succ_pos m) hdiag (Nat.succ_pos n₀)).symm

/-- Return-to-origin specialization $\tilde{d}_{kn, 0} = \tilde{r}_{(k - 1) n, n}$ for $2 \le k$. -/
theorem dyckTildeD_mul_zero_eq_tildeR {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    dyckTildeD k (k * n) 0 = tildeR k ((k - 1) * n) n := by
  rw [dyckTildeD_eq_tildeR hk (Nat.zero_le _) ⟨n, by simp⟩]
  have h1 : ((k - 1) * (k * n) + 0) / k = (k - 1) * n := by
    rw [Nat.add_zero, show (k - 1) * (k * n) = k * ((k - 1) * n) by ring,
      Nat.mul_div_right _ (by omega)]
  have h2 : (k * n - 0) / k = n := by
    rw [Nat.sub_zero, Nat.mul_div_right _ (by omega)]
  rw [h1, h2]

/-- Exact diagonal identity relating horizontally $k$-decorated path counts on the boundary line
$((k - 1) n, n)$ to the zero-drift Dyck-like recurrence at $(kn, 0)$ for $2 \le k$:
$r_{(k - 1) n, n} = \frac{((k - 1) n)!}{(k - 1)^{2 (k - 1) n}} d_{kn, 0}$. -/
theorem relaxedPathCount_diag_eq_dyckRecurrenceD {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (relaxedPathCount k ((k - 1) * n) n : ℝ) =
      (((k - 1) * n).factorial : ℝ) / ((k : ℝ) - 1) ^ (2 * (k - 1) * n) *
        dyckRecurrenceD k (k * n) 0 := by
  have hd := dyckTildeD_mul_zero_eq_tildeR hk n
  rw [tildeR_def] at hd
  have hfac_ne : ((((k - 1) * n).factorial : ℝ)) ≠ 0 := by positivity
  have hr_eq : (relaxedPathCount k ((k - 1) * n) n : ℝ) =
      (((k - 1) * n).factorial : ℝ) * dyckTildeD k (k * n) 0 := by
    field_simp [hfac_ne] at hd ⊢
    linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hpow_ne : ((k : ℝ) - 1) ^ (2 * (k - 1) * n) ≠ 0 := pow_ne_zero _ hk1_pos.ne'
  rw [hr_eq, dyckRecurrenceD_mul_zero_eq_pow_mul_dyckTildeD hk n]
  field_simp [hpow_ne]

/-! ### 3. Step-weight drift analysis -/

/-- Step-weight drift $\tilde{\delta}(i, j)$ in the unrescaled generalized Dyck-like model: equal
to $1$ when $j \le k - 2$ (where the downward jump $-(k - 1)$ is unavailable) and to
$\tilde{U}(i + 1, j + 1) - (k - 1)$ when $j > k - 2$. -/
noncomputable def tildeStepDrift (k i j : ℕ) : ℝ :=
  if j ≤ k - 2 then 1 else tildeU k (i + 1) (j + 1) - ((k : ℝ) - 1)

/-- Definitional unfolding of `tildeStepDrift`. -/
theorem tildeStepDrift_def (k i j : ℕ) :
    tildeStepDrift k i j =
      if j ≤ k - 2 then 1 else tildeU k (i + 1) (j + 1) - ((k : ℝ) - 1) := by rfl

/-- Boundary evaluation $\tilde{\delta}(i, j) = 1$ for $j \le k - 2$. -/
theorem tildeStepDrift_of_le {k i j : ℕ} (hj : j ≤ k - 2) : tildeStepDrift k i j = 1 := by
  rw [tildeStepDrift_def, ite_eq_left hj]

/-- Interior evaluation $\tilde{\delta}(i, j) = \tilde{U}(i + 1, j + 1) - (k - 1)$ for $2 \le k$
and $k - 1 \le j$. -/
theorem tildeStepDrift_of_ge {k i j : ℕ} (hk : 2 ≤ k) (hj : k - 1 ≤ j) :
    tildeStepDrift k i j = tildeU k (i + 1) (j + 1) - ((k : ℝ) - 1) := by
  rw [tildeStepDrift_def, ite_eq_right (by omega)]

/-- Step-weight drift $\delta(i, j)$ in the rescaled Dyck-like model: equal to $1$ when
$j \le k - 2$ and to $U(i + 1, j + 1) - (k - 1)$ when $j > k - 2$. -/
noncomputable def dyckStepDrift (k i j : ℕ) : ℝ :=
  if j ≤ k - 2 then 1 else dyckWeightU k (i + 1) (j + 1) - ((k : ℝ) - 1)

/-- Definitional unfolding of `dyckStepDrift`. -/
theorem dyckStepDrift_def (k i j : ℕ) :
    dyckStepDrift k i j =
      if j ≤ k - 2 then 1 else dyckWeightU k (i + 1) (j + 1) - ((k : ℝ) - 1) := by rfl

/-- Boundary evaluation $\delta(i, j) = 1$ for $j \le k - 2$. -/
theorem dyckStepDrift_of_le {k i j : ℕ} (hj : j ≤ k - 2) : dyckStepDrift k i j = 1 := by
  rw [dyckStepDrift_def, ite_eq_left hj]

/-- Interior evaluation $\delta(i, j) = U(i + 1, j + 1) - (k - 1)$ for $2 \le k$ and
$k - 1 \le j$. -/
theorem dyckStepDrift_of_ge {k i j : ℕ} (hk : 2 ≤ k) (hj : k - 1 ≤ j) :
    dyckStepDrift k i j = dyckWeightU k (i + 1) (j + 1) - ((k : ℝ) - 1) := by
  rw [dyckStepDrift_def, ite_eq_right (by omega)]

private lemma stepDrift_denom_pos {k : ℕ} (hk : 2 ≤ k) (i j : ℕ) :
    0 < (k : ℝ) * ((i : ℝ) + 1) - (i : ℝ) + (j : ℝ) := by
  have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hi' : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hj' : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  nlinarith

/-- Closed rational formula
$\delta(i, j) = -\frac{k (k - 1) (j - k + 2)}{k (i + 1) - i + j}$ for the rescaled step-weight
drift whenever $2 \le k$ and $k - 1 \le j$. -/
theorem dyckStepDrift_eq_div {k i j : ℕ} (hk : 2 ≤ k) (hj : k - 1 ≤ j) :
    dyckStepDrift k i j =
      -((k : ℝ) * ((k : ℝ) - 1) * ((j : ℝ) - (k : ℝ) + 2)) /
        ((k : ℝ) * ((i : ℝ) + 1) - (i : ℝ) + (j : ℝ)) := by
  rw [dyckStepDrift_of_ge hk hj, dyckWeightU_def]
  have hden_pos := stepDrift_denom_pos hk i j
  have hden_eq : ((k : ℝ) - 1) * (((i : ℤ) + 1 : ℤ) : ℝ) + (((j : ℤ) + 1 : ℤ) : ℝ) =
      (k : ℝ) * ((i : ℝ) + 1) - (i : ℝ) + (j : ℝ) := by push_cast; ring
  have hnum_eq : (((i : ℤ) + 1 : ℤ) : ℝ) - (((j : ℤ) + 1 : ℤ) : ℝ) + (k : ℝ) =
      (i : ℝ) - (j : ℝ) + (k : ℝ) := by push_cast; ring
  rw [hden_eq, hnum_eq]
  field_simp [hden_pos.ne']
  ring

/-- Asymptotic expansion $\tilde{\delta}(i, j) = -\frac{k (k - 2)}{k - 1} + O(1 / i)$ as
$i \to \infty$ for fixed $k \ge 2$ and $j \ge k - 1$. -/
theorem tildeStepDrift_sub_isBigO {k j : ℕ} (hk : 2 ≤ k) (hj : k - 1 ≤ j) :
    (fun i : ℕ ↦
      tildeStepDrift k i j - (-((k : ℝ) * ((k : ℝ) - 2)) / ((k : ℝ) - 1))) =O[Filter.atTop]
      (fun i : ℕ ↦ 1 / (i : ℝ)) := by
  have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  refine Asymptotics.IsBigO.of_bound (|(k : ℝ) * ((j : ℝ) - (k : ℝ) + 2)|)
    (Filter.eventually_atTop.mpr ⟨1, fun i hi ↦ ?_⟩)
  have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi
  have hj_nonneg : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hden_pos := stepDrift_denom_pos hk i j
  have h_ident : tildeStepDrift k i j - (-((k : ℝ) * ((k : ℝ) - 2)) / ((k : ℝ) - 1)) =
      -((k : ℝ) * ((j : ℝ) - (k : ℝ) + 2)) /
        (((k : ℝ) - 1) * ((k : ℝ) * ((i : ℝ) + 1) - (i : ℝ) + (j : ℝ))) := by
    rw [tildeStepDrift_of_ge hk hj, tildeU_def]
    have hden_eq : ((k : ℝ) - 1) * (((i : ℤ) + 1 : ℤ) : ℝ) + (((j : ℤ) + 1 : ℤ) : ℝ) =
        (k : ℝ) * ((i : ℝ) + 1) - (i : ℝ) + (j : ℝ) := by push_cast; ring
    have hnum_eq : (((i : ℤ) + 1 : ℤ) : ℝ) - (((j : ℤ) + 1 : ℤ) : ℝ) + (k : ℝ) =
        (i : ℝ) - (j : ℝ) + (k : ℝ) := by push_cast; ring
    rw [hden_eq, hnum_eq]
    field_simp [hden_pos.ne', hk1_pos.ne']
    ring
  rw [h_ident, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_neg,
    abs_of_pos (mul_pos hk1_pos hden_pos), abs_of_pos (div_pos one_pos hi_pos),
    mul_one_div]
  have hden_ge : (i : ℝ) ≤ ((k : ℝ) - 1) * ((k : ℝ) * ((i : ℝ) + 1) - (i : ℝ) + (j : ℝ)) := by
    nlinarith
  exact div_le_div_of_nonneg_left (abs_nonneg _) hi_pos hden_ge

/-- Asymptotic expansion $\delta(i, j) = -\frac{k (j - k + 2)}{i} + O(1 / i^2)$ as $i \to \infty$
for fixed $k \ge 2$ and $j \ge k - 1$. -/
theorem dyckStepDrift_sub_isBigO {k j : ℕ} (hk : 2 ≤ k) (hj : k - 1 ≤ j) :
    (fun i : ℕ ↦
      dyckStepDrift k i j - (-((k : ℝ) * ((j : ℝ) - (k : ℝ) + 2)) / (i : ℝ))) =O[Filter.atTop]
      (fun i : ℕ ↦ 1 / (i : ℝ) ^ 2) := by
  have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  refine Asymptotics.IsBigO.of_bound (|(k : ℝ) * ((j : ℝ) - (k : ℝ) + 2) * ((k : ℝ) + (j : ℝ))|)
    (Filter.eventually_atTop.mpr ⟨1, fun i hi ↦ ?_⟩)
  have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi
  have hj_nonneg : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hden_pos := stepDrift_denom_pos hk i j
  have h_ident : dyckStepDrift k i j - (-((k : ℝ) * ((j : ℝ) - (k : ℝ) + 2)) / (i : ℝ)) =
      ((k : ℝ) * ((j : ℝ) - (k : ℝ) + 2) * ((k : ℝ) + (j : ℝ))) /
        ((i : ℝ) * ((k : ℝ) * ((i : ℝ) + 1) - (i : ℝ) + (j : ℝ))) := by
    rw [dyckStepDrift_eq_div hk hj]
    field_simp [hden_pos.ne', hi_pos.ne']
    ring
  rw [h_ident, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
    abs_of_pos (mul_pos hi_pos hden_pos), abs_of_pos (div_pos one_pos (sq_pos_of_pos hi_pos)),
    mul_one_div]
  have hden_ge : (i : ℝ) ^ 2 ≤ (i : ℝ) * ((k : ℝ) * ((i : ℝ) + 1) - (i : ℝ) + (j : ℝ)) := by
    nlinarith
  exact div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hi_pos) hden_ge

/-- In the binary case $k = 2$, the unrescaled step-weight drift $\tilde{\delta}(i, j)$ converges
to $0$ as $i \to \infty$ for every fixed $j \ge 1$. -/
theorem tendsto_tildeStepDrift_two_zero {j : ℕ} (hj : 1 ≤ j) :
    Filter.Tendsto (fun i : ℕ ↦ tildeStepDrift 2 i j) Filter.atTop (nhds 0) := by
  have hbig := (tildeStepDrift_sub_isBigO (k := 2) (j := j) (by decide) hj).trans_tendsto
    (tendsto_const_div_atTop_nhds_zero_nat 1)
  simpa using hbig

/-- Zero-drift limit: for every $k \ge 2$ and fixed $j \ge k - 1$, the rescaled step-weight drift
$\delta(i, j)$ converges to $0$ as $i \to \infty$. -/
theorem tendsto_dyckStepDrift_zero {k j : ℕ} (hk : 2 ≤ k) (hj : k - 1 ≤ j) :
    Filter.Tendsto (fun i : ℕ ↦ dyckStepDrift k i j) Filter.atTop (nhds 0) := by
  have hbig : (fun i : ℕ ↦ dyckStepDrift k i j) =O[Filter.atTop] (fun i : ℕ ↦ 1 / (i : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound (|(k : ℝ) * ((k : ℝ) - 1) * ((j : ℝ) - (k : ℝ) + 2)|)
      (Filter.eventually_atTop.mpr ⟨1, fun i hi ↦ ?_⟩)
    have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi
    have hj_nonneg : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hden_pos := stepDrift_denom_pos hk i j
    rw [dyckStepDrift_eq_div hk hj, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_neg,
      abs_of_pos hden_pos, abs_of_pos (div_pos one_pos hi_pos), mul_one_div]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hi_pos (by nlinarith)
  exact hbig.trans_tendsto (tendsto_const_div_atTop_nhds_zero_nat 1)

/-! ### 4. Stirling asymptotic reduction on the main diagonal -/

private lemma stirling_ratio_algebraic_eq {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    (Real.sqrt (2 * (((k - 1) * n : ℕ) : ℝ) * Real.pi) *
        ((((k - 1) * n : ℕ) : ℝ) / Real.exp 1) ^ ((k - 1) * n)) /
      ((k : ℝ) - 1) ^ (2 * (k - 1) * n) =
    Real.sqrt ((k : ℝ) - 1) * (2 * Real.pi) ^ ((1 : ℝ) - (k : ℝ) / 2) *
      ((Real.sqrt (2 * (n : ℝ) * Real.pi) * ((n : ℝ) / Real.exp 1) ^ n) ^ (k - 1) /
        ((k : ℝ) - 1) ^ ((k - 1) * n)) *
      (n : ℝ) ^ ((1 : ℝ) - (k : ℝ) / 2) := by
  let m : ℕ := k - 1
  have hm_cast : (m : ℝ) = (k : ℝ) - 1 := by
    dsimp [m]
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    rw [hm_cast]
    have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hexp_sum : ((1 : ℝ) - (k : ℝ) / 2) + (m : ℝ) / 2 = 1 / 2 := by
    rw [hm_cast]; ring
  have hsqrt_lhs : Real.sqrt (2 * (((m * n : ℕ) : ℝ)) * Real.pi) =
      Real.sqrt (m : ℝ) * (2 * Real.pi) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
    push_cast
    rw [show 2 * ((m : ℝ) * (n : ℝ)) * Real.pi = (m : ℝ) * ((2 * Real.pi) * (n : ℝ)) by ring,
      Real.sqrt_mul hm_pos.le, Real.sqrt_mul h2pi_pos.le,
      Real.sqrt_eq_rpow (2 * Real.pi), Real.sqrt_eq_rpow (n : ℝ), mul_assoc]
  have hpow_lhs : ((((m * n : ℕ) : ℝ)) / Real.exp 1) ^ (m * n) =
      (m : ℝ) ^ (m * n) * ((n : ℝ) / Real.exp 1) ^ (m * n) := by
    push_cast
    rw [mul_div_assoc, mul_pow]
  have hdiv_pow : (m : ℝ) ^ (m * n) / (m : ℝ) ^ (2 * m * n) = 1 / (m : ℝ) ^ (m * n) := by
    have h2mn : 2 * m * n = m * n + m * n := by ring
    rw [h2mn, pow_add]
    have hm_pow_ne : (m : ℝ) ^ (m * n) ≠ 0 := pow_ne_zero _ hm_pos.ne'
    field_simp [hm_pow_ne]
  have hsqrt_rhs : (Real.sqrt (2 * (n : ℝ) * Real.pi) * ((n : ℝ) / Real.exp 1) ^ n) ^ m =
      (2 * Real.pi) ^ ((m : ℝ) / 2) * (n : ℝ) ^ ((m : ℝ) / 2) *
        ((n : ℝ) / Real.exp 1) ^ (m * n) := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm n m,
      show 2 * (n : ℝ) * Real.pi = (2 * Real.pi) * (n : ℝ) by ring,
      Real.sqrt_mul h2pi_pos.le, mul_pow,
      Real.sqrt_eq_rpow (2 * Real.pi), Real.sqrt_eq_rpow (n : ℝ),
      ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul h2pi_pos.le, ← Real.rpow_mul hn_pos.le]
    ring_nf
  change (Real.sqrt (2 * (((m * n : ℕ) : ℝ)) * Real.pi) *
        ((((m * n : ℕ) : ℝ)) / Real.exp 1) ^ (m * n)) /
      ((k : ℝ) - 1) ^ (2 * m * n) =
    Real.sqrt ((k : ℝ) - 1) * (2 * Real.pi) ^ ((1 : ℝ) - (k : ℝ) / 2) *
      ((Real.sqrt (2 * (n : ℝ) * Real.pi) * ((n : ℝ) / Real.exp 1) ^ n) ^ m /
        ((k : ℝ) - 1) ^ (m * n)) *
      (n : ℝ) ^ ((1 : ℝ) - (k : ℝ) / 2)
  rw [← hm_cast, hsqrt_lhs, hpow_lhs, hsqrt_rhs]
  have h2pi_comb : (2 * Real.pi) ^ ((1 : ℝ) - (k : ℝ) / 2) * (2 * Real.pi) ^ ((m : ℝ) / 2) =
      (2 * Real.pi) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add h2pi_pos, hexp_sum]
  have hn_comb : (n : ℝ) ^ ((m : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) - (k : ℝ) / 2) =
      (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hn_pos, add_comm, hexp_sum]
  calc (Real.sqrt (m : ℝ) * (2 * Real.pi) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) *
          ((m : ℝ) ^ (m * n) * ((n : ℝ) / Real.exp 1) ^ (m * n))) /
        (m : ℝ) ^ (2 * m * n)
      = Real.sqrt (m : ℝ) * (2 * Real.pi) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) *
          ((n : ℝ) / Real.exp 1) ^ (m * n) * ((m : ℝ) ^ (m * n) / (m : ℝ) ^ (2 * m * n)) := by
          ring
    _ = Real.sqrt (m : ℝ) * (2 * Real.pi) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) *
          ((n : ℝ) / Real.exp 1) ^ (m * n) * (1 / (m : ℝ) ^ (m * n)) := by rw [hdiv_pow]
    _ = Real.sqrt (m : ℝ) * ((2 * Real.pi) ^ ((1 : ℝ) - (k : ℝ) / 2) *
          (2 * Real.pi) ^ ((m : ℝ) / 2)) *
          ((n : ℝ) ^ ((m : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) - (k : ℝ) / 2)) *
          ((n : ℝ) / Real.exp 1) ^ (m * n) * (1 / (m : ℝ) ^ (m * n)) := by
          rw [h2pi_comb, hn_comb]
    _ = Real.sqrt (m : ℝ) * (2 * Real.pi) ^ ((1 : ℝ) - (k : ℝ) / 2) *
          (((2 * Real.pi) ^ ((m : ℝ) / 2) * (n : ℝ) ^ ((m : ℝ) / 2) *
            ((n : ℝ) / Real.exp 1) ^ (m * n)) / (m : ℝ) ^ (m * n)) *
          (n : ℝ) ^ ((1 : ℝ) - (k : ℝ) / 2) := by ring

/-- Stirling asymptotic equivalence for the diagonal prefactor when $2 \le k$:
$\frac{((k - 1) n)!}{(k - 1)^{2 (k - 1) n}} \sim \sqrt{k - 1} (2 \pi)^{1 - k / 2}
\frac{(n!)^{k - 1}}{(k - 1)^{(k - 1) n}} n^{1 - k / 2}$ as $n \to \infty$. -/
theorem isEquivalent_factorial_mul_div_pow {k : ℕ} (hk : 2 ≤ k) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ (((k - 1) * n).factorial : ℝ) / ((k : ℝ) - 1) ^ (2 * (k - 1) * n))
      (fun n : ℕ ↦
        Real.sqrt ((k : ℝ) - 1) * (2 * Real.pi) ^ ((1 : ℝ) - (k : ℝ) / 2) *
          ((n.factorial : ℝ) ^ (k - 1) / ((k : ℝ) - 1) ^ ((k - 1) * n)) *
          (n : ℝ) ^ ((1 : ℝ) - (k : ℝ) / 2)) := by
  have htend : Filter.Tendsto (fun n : ℕ ↦ (k - 1) * n) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.const_mul_atTop' (by omega : 0 < k - 1)
  have h1 : Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ (((k - 1) * n).factorial : ℝ) / ((k : ℝ) - 1) ^ (2 * (k - 1) * n))
      (fun n : ℕ ↦
        (Real.sqrt (2 * (((k - 1) * n : ℕ) : ℝ) * Real.pi) *
          ((((k - 1) * n : ℕ) : ℝ) / Real.exp 1) ^ ((k - 1) * n)) /
          ((k : ℝ) - 1) ^ (2 * (k - 1) * n)) :=
    (Stirling.factorial_isEquivalent_stirling.comp_tendsto htend).div Asymptotics.IsEquivalent.refl
  have h_eq : (fun n : ℕ ↦
        (Real.sqrt (2 * (((k - 1) * n : ℕ) : ℝ) * Real.pi) *
          ((((k - 1) * n : ℕ) : ℝ) / Real.exp 1) ^ ((k - 1) * n)) /
          ((k : ℝ) - 1) ^ (2 * (k - 1) * n)) =ᶠ[Filter.atTop]
      (fun n : ℕ ↦
        Real.sqrt ((k : ℝ) - 1) * (2 * Real.pi) ^ ((1 : ℝ) - (k : ℝ) / 2) *
          ((Real.sqrt (2 * (n : ℝ) * Real.pi) * ((n : ℝ) / Real.exp 1) ^ n) ^ (k - 1) /
            ((k : ℝ) - 1) ^ ((k - 1) * n)) *
          (n : ℝ) ^ ((1 : ℝ) - (k : ℝ) / 2)) :=
    Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ stirling_ratio_algebraic_eq hk hn⟩
  have h2 : Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦
        Real.sqrt ((k : ℝ) - 1) * (2 * Real.pi) ^ ((1 : ℝ) - (k : ℝ) / 2) *
          ((Real.sqrt (2 * (n : ℝ) * Real.pi) * ((n : ℝ) / Real.exp 1) ^ n) ^ (k - 1) /
            ((k : ℝ) - 1) ^ ((k - 1) * n)) *
          (n : ℝ) ^ ((1 : ℝ) - (k : ℝ) / 2))
      (fun n : ℕ ↦
        Real.sqrt ((k : ℝ) - 1) * (2 * Real.pi) ^ ((1 : ℝ) - (k : ℝ) / 2) *
          ((n.factorial : ℝ) ^ (k - 1) / ((k : ℝ) - 1) ^ ((k - 1) * n)) *
          (n : ℝ) ^ ((1 : ℝ) - (k : ℝ) / 2)) :=
    ((Asymptotics.IsEquivalent.refl.mul
      ((Stirling.factorial_isEquivalent_stirling.symm.pow (k - 1)).div
        Asymptotics.IsEquivalent.refl)).mul
      Asymptotics.IsEquivalent.refl)
  exact (h1.trans_eventuallyEq h_eq).trans h2

/-- Stirling asymptotic reduction of relaxed $k$-ary tree counts on the main diagonal ($2 \le k$):
$r_{(k - 1) n, n} \sim \sqrt{k - 1} (2 \pi)^{1 - k / 2}
\frac{(n!)^{k - 1}}{(k - 1)^{(k - 1) n}} n^{1 - k / 2} d_{kn, 0}$ as $n \to \infty$, where
$d_{kn, 0} > 0$ for every $n \in \mathbb{N}$. -/
theorem isEquivalent_relaxedPathCount_diag {k : ℕ} (hk : 2 ≤ k) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ (relaxedPathCount k ((k - 1) * n) n : ℝ))
      (fun n : ℕ ↦
        Real.sqrt ((k : ℝ) - 1) * (2 * Real.pi) ^ ((1 : ℝ) - (k : ℝ) / 2) *
          ((n.factorial : ℝ) ^ (k - 1) / ((k : ℝ) - 1) ^ ((k - 1) * n)) *
          (n : ℝ) ^ ((1 : ℝ) - (k : ℝ) / 2) *
          dyckRecurrenceD k (k * n) 0) := by
  have heq : (fun n : ℕ ↦ (relaxedPathCount k ((k - 1) * n) n : ℝ)) =ᶠ[Filter.atTop]
      (fun n : ℕ ↦
        (((k - 1) * n).factorial : ℝ) / ((k : ℝ) - 1) ^ (2 * (k - 1) * n) *
          dyckRecurrenceD k (k * n) 0) :=
    Filter.Eventually.of_forall (relaxedPathCount_diag_eq_dyckRecurrenceD hk)
  exact ((isEquivalent_factorial_mul_div_pow hk).mul Asymptotics.IsEquivalent.refl).congr_left
    heq.symm

end Papers.arxiv_2404_08415
