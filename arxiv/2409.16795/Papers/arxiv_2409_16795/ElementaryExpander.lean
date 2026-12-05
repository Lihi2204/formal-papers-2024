module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Jörg Brüdern and Simon L. Rydin Myerson, "Expander estimates for cubes",
arXiv:2409.16795v2, https://arxiv.org/abs/2409.16795v2.
Original paper copyright (c) 2024-2025 Jörg Brüdern and Simon L. Rydin Myerson,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See Papers/arxiv-2409.16795/README.md.
-/

public import Papers.arxiv_2409_16795.Density

import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Elementary Power Sumset Expansion and Sums of Two Cubes

This module formalizes the classical elementary second-moment and divisor-function argument for the
$k$-th power sumset $\mathscr{B}_k(\mathscr{A})$ in the sparse regime
$\delta(\mathscr{A}) \le 1/k$, the full solution of the quadratic case $k = 2$, and the exact
evaluation $\delta(\mathscr{C}) = 2/3$ for the set $\mathscr{C} = \{x^3 + y^3 : x, y \ge 1\}$ of
sums of two positive cubes from Section 1 of Jörg Brüdern and Simon L. Rydin Myerson,
*"Expander estimates for cubes"* (`arXiv:2409.16795`).

## Main declarations

- `Papers.«arxiv-2409.16795».powerRepCount`: finite representation count
  $r(n, N) = \#\{(a, x) \in \mathscr{A} \times \mathbb{N} : x^k + a = n,\, 1 \le a \le N,\,
  1 \le x \le N^{1/k}\}$.
- `Papers.«arxiv-2409.16795».sum_Icc_powerRepCount`: exact first moment
  $\sum_{n=1}^{2N} r(n, N) = \lfloor N^{1/k} \rfloor \cdot \#(\mathscr{A} \cap [1, N])$.
- `Papers.«arxiv-2409.16795».sq_sum_Icc_powerRepCount_le`: Cauchy--Schwarz inequality for
  $r(n, N)$ over $1 \le n \le 2N$.
- `Papers.«arxiv-2409.16795».sum_Icc_powerRepCount_sq_le`: second-moment divisor bound
  $\sum_{n=1}^{2N} r(n, N)^2 \ll N^{1/k} A_N + A_N^2 N^\varepsilon$ for $k \ge 2$.
- `Papers.«arxiv-2409.16795».expDensity_powerSumset_eq_of_le_inv`: exact evaluation
  $\delta(\mathscr{B}_k(\mathscr{A})) = \delta(\mathscr{A}) + 1/k$ for $k \ge 2$ and
  $\delta(\mathscr{A}) \le 1/k$.
- `Papers.«arxiv-2409.16795».expDensity_powerSumset_two_eq`: full quadratic formula
  $\delta(\mathscr{B}_2(\mathscr{A})) = \min(\delta(\mathscr{A}) + 1/2, 1)$.
- `Papers.«arxiv-2409.16795».twoCubesSet`, `Papers.«arxiv-2409.16795».expDensity_twoCubesSet`:
  set $\mathscr{C}$ of sums of two positive cubes and exact evaluation $\delta(\mathscr{C}) = 2/3$.

## Source correspondence

- `expander-accepted-arxiv.tex` (`\eqref{14}`, `\eqref{15}`,
  `\eqref{16}`, `\eqref{161}`, `\cite[Theorem 6.2]{hlm}`, lines 238–259): `powerRepCount`,
  `sum_Icc_powerRepCount`, `sq_sum_Icc_powerRepCount_le`, `sum_Icc_powerRepCount_sq_le`,
  `expDensity_powerSumset_eq_of_le_inv`, `expDensity_powerSumset_two_eq`.
- `expander-accepted-arxiv.tex` (line 273): `twoCubesSet`,
  `expDensity_twoCubesSet`.
-/

@[expose] public section

namespace Papers.arxiv_2409_16795

open Finset Filter

/-! ### Finite $k$-th power representation counts and moment bounds -/

/-- Finite representation count $r(n, N)$ of integers $n$ as $x^k + a$ with
$a \in A \cap [1, N]$ and $1 \le x \le N^{1/k}$. -/
noncomputable def powerRepCount (k : ℕ) (A : Set ℕ) (N n : ℕ) : ℕ := by
  classical
  exact (((Finset.Icc 1 N).filter (· ∈ A) ×ˢ Finset.Icc 1 ⌊(N : ℝ) ^ (1 / (k : ℝ))⌋₊).filter
    (fun p ↦ p.2 ^ k + p.1 = n)).card

/-- Finset-filter representation of `powerRepCount` when membership in $A$ is decidable. -/
theorem powerRepCount_eq_card_filter (k : ℕ) (A : Set ℕ) (N n : ℕ) [DecidablePred (· ∈ A)] :
    powerRepCount k A N n =
      (((Finset.Icc 1 N).filter (· ∈ A) ×ˢ Finset.Icc 1 ⌊(N : ℝ) ^ (1 / (k : ℝ))⌋₊).filter
        (fun p ↦ p.2 ^ k + p.1 = n)).card := by
  rw [powerRepCount]
  congr 1
  ext ⟨a, x⟩
  simp

private lemma pow_le_of_le_floor_rpow {k N x : ℕ} (hk : 1 ≤ k)
    (hx : x ≤ ⌊(N : ℝ) ^ (1 / (k : ℝ))⌋₊) : x ^ k ≤ N := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hxR : (x : ℝ) ≤ (N : ℝ) ^ (1 / (k : ℝ)) :=
    (Nat.cast_le.mpr hx).trans (Nat.floor_le (by positivity))
  have hpow : (x : ℝ) ^ k ≤ (N : ℝ) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg x) hxR k).trans_eq
      (by rw [← Real.rpow_natCast _ k, ← Real.rpow_mul (Nat.cast_nonneg N),
        one_div_mul_cancel hk_pos.ne', Real.rpow_one])
  exact_mod_cast hpow

/-- Exact first moment of the finite $k$-th power representation count: for $k \ge 1$,
$\sum_{n=1}^{2N} r(n, N) = \lfloor N^{1/k} \rfloor \cdot \#(A \cap [1, N])$. -/
theorem sum_Icc_powerRepCount {k : ℕ} (hk : 1 ≤ k) (A : Set ℕ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 (2 * N), powerRepCount k A N n =
      ⌊(N : ℝ) ^ (1 / (k : ℝ))⌋₊ * countUpTo A N := by
  classical
  simp_rw [powerRepCount_eq_card_filter]
  rw [countUpTo_eq_card_filter]
  set Y : Finset ℕ := (Finset.Icc 1 N).filter (· ∈ A)
  set X : Finset ℕ := Finset.Icc 1 ⌊(N : ℝ) ^ (1 / (k : ℝ))⌋₊
  have hmaps : ∀ p ∈ Y ×ˢ X, p.2 ^ k + p.1 ∈ Finset.Icc 1 (2 * N) := by
    rintro ⟨a, x⟩ hp
    dsimp only
    rcases Finset.mem_product.mp hp with ⟨ha, hx⟩
    rcases Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1 with ⟨ha1, haN⟩
    rcases Finset.mem_Icc.mp hx with ⟨_, hx_le⟩
    have hxk_le : x ^ k ≤ N := pow_le_of_le_floor_rpow hk hx_le
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := Y ×ˢ X) (t := Finset.Icc 1 (2 * N)) (f := fun p : ℕ × ℕ ↦ p.2 ^ k + p.1)
    (fun p hp ↦ hmaps p (Finset.mem_coe.mp hp))
  rw [← hfib, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, mul_comm]

/-- Cauchy--Schwarz inequality for the finite representation counts $r(n, N)$:
$(\sum_{n=1}^{2N} r(n, N))^2 \le
(\#\{n \in [1, 2N] : r(n, N) \ge 1\}) \cdot \sum_{n=1}^{2N} r(n, N)^2$. -/
theorem sq_sum_Icc_powerRepCount_le (k : ℕ) (A : Set ℕ) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 (2 * N), (powerRepCount k A N n : ℝ)) ^ 2 ≤
      (((Finset.Icc 1 (2 * N)).filter (fun n ↦ 1 ≤ powerRepCount k A N n)).card : ℝ) *
        ∑ n ∈ Finset.Icc 1 (2 * N), (powerRepCount k A N n : ℝ) ^ 2 := by
  set I := Finset.Icc 1 (2 * N)
  set S := I.filter (fun n ↦ 1 ≤ powerRepCount k A N n)
  have hsum_eq :
      ∑ n ∈ I, (powerRepCount k A N n : ℝ) = ∑ n ∈ S, (powerRepCount k A N n : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs with h1
    · rfl
    · have h0 : powerRepCount k A N n = 0 := by omega
      simp [h0]
  rw [hsum_eq]
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ))
    (fun n ↦ (powerRepCount k A N n : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity)
    (Nat.cast_nonneg _))

private lemma card_pos_powerRepCount_le_countUpTo (k : ℕ) (A : Set ℕ) (N : ℕ) :
    ((Finset.Icc 1 (2 * N)).filter (fun n ↦ 1 ≤ powerRepCount k A N n)).card ≤
      countUpTo (powerSumset k A) (2 * N) := by
  classical
  rw [countUpTo_eq_card_filter]
  refine Finset.card_le_card fun n hn ↦ ?_
  rcases Finset.mem_filter.mp hn with ⟨hnI, hpos⟩
  rw [powerRepCount_eq_card_filter] at hpos
  rcases Finset.card_pos.mp hpos with ⟨⟨a, x⟩, hax⟩
  rcases Finset.mem_filter.mp hax with ⟨hax_prod, rfl⟩
  rcases Finset.mem_product.mp hax_prod with ⟨ha, hx⟩
  exact Finset.mem_filter.mpr
    ⟨hnI, ⟨x, (Finset.mem_Icc.mp hx).1, a, (Finset.mem_filter.mp ha).2, rfl⟩⟩

private lemma sub_dvd_pow_sub_pow {x y : ℕ} (hxy : x ≤ y) (k : ℕ) :
    (y - x) ∣ (y ^ k - x ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow_le : x ^ k ≤ y ^ k := Nat.pow_le_pow_left hxy k
    have hid : y ^ (k + 1) = (x * (y ^ k - x ^ k) + (y - x) * y ^ k) + x ^ (k + 1) := by
      calc y ^ (k + 1) = y * y ^ k := pow_succ' y k
        _ = (x + (y - x)) * y ^ k := by rw [Nat.add_sub_cancel' hxy]
        _ = x * ((y ^ k - x ^ k) + x ^ k) + (y - x) * y ^ k := by
            rw [add_mul, Nat.sub_add_cancel hpow_le]
        _ = (x * (y ^ k - x ^ k) + (y - x) * y ^ k) + x ^ (k + 1) := by
            rw [mul_add, pow_succ']; ring
    rw [hid, Nat.add_sub_cancel]
    exact dvd_add (dvd_mul_of_dvd_right ih x) (dvd_mul_right (y - x) (y ^ k))

private lemma pow_add_sub_pow_strictMono {d k : ℕ} (hd : 1 ≤ d) (hk : 2 ≤ k)
    {x₁ x₂ : ℕ} (hx : x₁ < x₂) :
    (x₁ + d) ^ k - x₁ ^ k < (x₂ + d) ^ k - x₂ ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    have hsq : ∀ x : ℕ, (x + d) ^ 2 - x ^ 2 = 2 * d * x + d ^ 2 := fun x ↦ by
      rw [show (x + d) ^ 2 = (2 * d * x + d ^ 2) + x ^ 2 by ring, Nat.add_sub_cancel]
    rw [show 0 + 2 = 2 by rfl, hsq x₁, hsq x₂]
    nlinarith
  | succ m ih =>
    set j : ℕ := m + 2
    have hstep : ∀ x : ℕ,
        (x + d) ^ (j + 1) - x ^ (j + 1) = x * ((x + d) ^ j - x ^ j) + d * (x + d) ^ j :=
      fun x ↦ by
        have hle : x ^ j ≤ (x + d) ^ j := Nat.pow_le_pow_left (Nat.le_add_right x d) j
        have hid : (x + d) ^ (j + 1) =
            (x * ((x + d) ^ j - x ^ j) + d * (x + d) ^ j) + x ^ (j + 1) := by
          calc (x + d) ^ (j + 1) = (x + d) * (x + d) ^ j := pow_succ' (x + d) j
            _ = x * (((x + d) ^ j - x ^ j) + x ^ j) + d * (x + d) ^ j := by
                rw [add_mul, Nat.sub_add_cancel hle]
            _ = (x * ((x + d) ^ j - x ^ j) + d * (x + d) ^ j) + x ^ (j + 1) := by
                rw [mul_add, pow_succ']; ring
        rw [hid, Nat.add_sub_cancel]
    rw [show m + 1 + 2 = j + 1 by omega, hstep x₁, hstep x₂]
    have h1 : x₁ * ((x₁ + d) ^ j - x₁ ^ j) ≤ x₂ * ((x₂ + d) ^ j - x₂ ^ j) :=
      Nat.mul_le_mul hx.le (ih (by omega)).le
    have h2 : d * (x₁ + d) ^ j < d * (x₂ + d) ^ j :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by omega) (by omega)) hd
    exact Nat.add_lt_add_of_le_of_lt h1 h2

private lemma card_offDiag_power_sol_le {k : ℕ} (hk : 2 ≤ k) (X : Finset ℕ)
    {a b : ℕ} (hab : b < a) :
    (((X ×ˢ X).filter (fun xy ↦ xy.1 ^ k + a = xy.2 ^ k + b)).card : ℝ) ≤
      ((a - b).divisors.card : ℝ) := by
  set m : ℕ := a - b
  have hm0 : m ≠ 0 := by omega
  refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn (fun xy ↦ xy.2 - xy.1) ?_ ?_)
  · rintro ⟨x, y⟩ hxy
    have heq : x ^ k + a = y ^ k + b := (Finset.mem_filter.mp (Finset.mem_coe.mp hxy)).2
    have hlt_pow : x ^ k < y ^ k := by omega
    have hlt : x < y := by
      by_contra! hle
      exact absurd (Nat.pow_le_pow_left hle k) hlt_pow.not_ge
    have hdiff : y ^ k - x ^ k = m := by omega
    exact Nat.mem_divisors.mpr ⟨hdiff ▸ sub_dvd_pow_sub_pow hlt.le k, hm0⟩
  · rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ hd_eq
    have heq₁ : x₁ ^ k + a = y₁ ^ k + b := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
    have heq₂ : x₂ ^ k + a = y₂ ^ k + b := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2
    dsimp only at hd_eq
    have hlt₁ : x₁ < y₁ := by
      by_contra! hle
      have := Nat.pow_le_pow_left hle k; omega
    have hlt₂ : x₂ < y₂ := by
      by_contra! hle
      have := Nat.pow_le_pow_left hle k; omega
    set d : ℕ := y₁ - x₁
    have hd1 : 1 ≤ d := by omega
    have hy₁ : y₁ = x₁ + d := (Nat.add_sub_cancel' hlt₁.le).symm
    have hy₂ : y₂ = x₂ + d := by dsimp [d] at hd_eq ⊢; omega
    have hdiff₁ : (x₁ + d) ^ k - x₁ ^ k = m := by rw [← hy₁]; omega
    have hdiff₂ : (x₂ + d) ^ k - x₂ ^ k = m := by rw [← hy₂]; omega
    have hx_eq : x₁ = x₂ := by
      rcases lt_trichotomy x₁ x₂ with hlt | heq | hgt
      · exfalso; have := pow_add_sub_pow_strictMono hd1 hk hlt; omega
      · exact heq
      · exfalso; have := pow_add_sub_pow_strictMono hd1 hk hgt; omega
    subst hx_eq
    have hy_eq : y₁ = y₂ := by rw [hy₁, hy₂]
    subst hy_eq; rfl

private lemma card_diag_power_sol_le {k : ℕ} (hk : 1 ≤ k) (X : Finset ℕ) (a : ℕ) :
    ((X ×ˢ X).filter (fun xy ↦ xy.1 ^ k + a = xy.2 ^ k + a)).card ≤ X.card := by
  refine Finset.card_le_card_of_injOn Prod.fst
    (fun xy hxy ↦ (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hxy)).1).1)
    (fun ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ hx ↦ ?_)
  dsimp only at hx
  subst hx
  have heq₁ : x₁ ^ k + a = y₁ ^ k + a := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
  have heq₂ : x₁ ^ k + a = y₂ ^ k + a := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2
  have hy₁ : y₁ = x₁ := (Nat.pow_left_inj (by omega : k ≠ 0)).mp (Nat.add_right_cancel heq₁.symm)
  have hy₂ : y₂ = x₁ := (Nat.pow_left_inj (by omega : k ≠ 0)).mp (Nat.add_right_cancel heq₂.symm)
  subst hy₁ hy₂; rfl

/-- Second-moment divisor bound for $k$-th power representation counts: for $k \ge 2$ and
$\varepsilon > 0$, there exists $C > 0$ such that for all $N \in \mathbb{N}$ and all subsets
$A \subseteq \mathbb{N}$,
$\sum_{n=1}^{2N} r(n, N)^2 \le N^{1/k} \#(A \cap [1, N])
+ C (\#(A \cap [1, N]))^2 N^\varepsilon$. -/
theorem sum_Icc_powerRepCount_sq_le {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) (A : Set ℕ),
      ∑ n ∈ Finset.Icc 1 (2 * N), (powerRepCount k A N n : ℝ) ^ 2 ≤
        (N : ℝ) ^ (1 / (k : ℝ)) * (countUpTo A N : ℝ) +
          C * (countUpTo A N : ℝ) ^ 2 * (N : ℝ) ^ ε := by
  have hdiv_pos := Nat.divisorRpowBoundConst_pos hε
  set C := Nat.divisorRpowBoundConst ε
  refine ⟨C, hdiv_pos, fun N A ↦ ?_⟩
  classical
  rw [countUpTo_eq_card_filter]
  let Y : Finset ℕ := (Finset.Icc 1 N).filter (· ∈ A)
  let X : Finset ℕ := Finset.Icc 1 ⌊(N : ℝ) ^ (1 / (k : ℝ))⌋₊
  let I : Finset ℕ := Finset.Icc 1 (2 * N)
  have hrep : ∀ n : ℕ, (powerRepCount k A N n : ℝ) =
      ∑ a ∈ Y, ∑ x ∈ X, if x ^ k + a = n then (1 : ℝ) else 0 := fun n ↦ by
    rw [powerRepCount_eq_card_filter, Finset.card_filter, Finset.sum_product]
    push_cast; rfl
  have hsq_eq : ∑ n ∈ I, (powerRepCount k A N n : ℝ) ^ 2 =
      ∑ a ∈ Y, ∑ b ∈ Y,
        (((X ×ˢ X).filter (fun xy ↦ xy.1 ^ k + a = xy.2 ^ k + b)).card : ℝ) := by
    simp_rw [sq, hrep, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.sum_comm]
    have hinner_x : ∀ x ∈ X,
        (∑ n ∈ I, (if x ^ k + a = n then (1 : ℝ) else 0) *
          ∑ b ∈ Y, ∑ y ∈ X, if y ^ k + b = n then (1 : ℝ) else 0) =
        ∑ b ∈ Y, ∑ y ∈ X, if x ^ k + a = y ^ k + b then (1 : ℝ) else 0 := by
      intro x hx
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1 with ⟨ha1, haN⟩
      have hxk := pow_le_of_le_floor_rpow (by omega : 1 ≤ k) (Finset.mem_Icc.mp hx).2
      have hmemI : x ^ k + a ∈ I := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      simp_rw [ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq I (x ^ k + a), ite_eq_left_iff.mpr fun h ↦ absurd hmemI h]
      simp_rw [eq_comm]
    rw [Finset.sum_congr rfl hinner_x, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.card_filter, Finset.sum_product]
    push_cast; rfl
  have hterm_le : ∀ a ∈ Y, ∀ b ∈ Y,
      (((X ×ˢ X).filter (fun xy ↦ xy.1 ^ k + a = xy.2 ^ k + b)).card : ℝ) ≤
        (if a = b then (N : ℝ) ^ (1 / (k : ℝ)) else 0) + C * (N : ℝ) ^ ε := by
    intro a ha b hb
    have hC_nn : 0 ≤ C * (N : ℝ) ^ ε := by positivity
    rcases lt_trichotomy a b with hab | rfl | hba
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab.ne, zero_add]
      have hsymm : ((X ×ˢ X).filter (fun xy ↦ xy.1 ^ k + a = xy.2 ^ k + b)).card =
          ((X ×ˢ X).filter (fun xy ↦ xy.1 ^ k + b = xy.2 ^ k + a)).card :=
        Finset.card_bij (fun xy _ ↦ (xy.2, xy.1))
          (fun ⟨x, y⟩ hxy ↦ by
            rcases Finset.mem_filter.mp hxy with ⟨hp, heq⟩
            rcases Finset.mem_product.mp hp with ⟨hx, hy⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, hx⟩, heq.symm⟩)
          (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
          (fun ⟨x, y⟩ hxy ↦ by
            rcases Finset.mem_filter.mp hxy with ⟨hp, heq⟩
            rcases Finset.mem_product.mp hp with ⟨hx, hy⟩
            exact ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, hx⟩, heq.symm⟩, rfl⟩)
      have hbN : b ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2
      rw [hsymm]
      exact (card_offDiag_power_sol_le hk X hab).trans
        ((Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε (b - a)).trans
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega : b - a ≤ N)) hε.le)
            hdiv_pos.le))
    · simp only [↓reduceIte]
      have hX_le : (X.card : ℝ) ≤ (N : ℝ) ^ (1 / (k : ℝ)) := by
        dsimp [X]; rw [Nat.card_Icc, Nat.add_sub_cancel]; exact Nat.floor_le (by positivity)
      linarith [(Nat.cast_le.mpr (card_diag_power_sol_le (by omega : 1 ≤ k) X a)).trans hX_le]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hba.ne', zero_add]
      have haN : a ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
      exact (card_offDiag_power_sol_le hk X hba).trans
        ((Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε (a - b)).trans
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega : a - b ≤ N)) hε.le)
            hdiv_pos.le))
  rw [hsq_eq]
  refine (Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦ hterm_le a ha b hb).trans_eq ?_
  simp_rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
  ring

/-! ### Exponential density of $k$-th power sumsets and sums of two cubes -/

private lemma countUpTo_powerSumset_two_mul_ge {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > (0 : ℝ), ∀ (N : ℕ), 2 ^ k ≤ N → ∀ (S : Set ℕ),
      (countUpTo S N : ℝ) ≤ (N : ℝ) ^ (1 / (k : ℝ) + ε) →
        c * (countUpTo S N : ℝ) * (N : ℝ) ^ (1 / (k : ℝ) - 2 * ε) ≤
          (countUpTo (powerSumset k S) (2 * N) : ℝ) := by
  obtain ⟨C, hC, hsq⟩ := sum_Icc_powerRepCount_sq_le hk hε
  set c : ℝ := 1 / (4 * (1 + C))
  have hc_pos : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc_pos, fun N hN2k S hS_le ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hN1 : 1 ≤ N := (Nat.one_le_pow k 2 two_pos).trans hN2k
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN1R : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  rcases eq_or_ne (countUpTo S N) 0 with h0 | hne
  · rw [h0, Nat.cast_zero, mul_zero, zero_mul]
    positivity
  · set aR : ℝ := (countUpTo S N : ℝ)
    set bR : ℝ := (countUpTo (powerSumset k S) (2 * N) : ℝ)
    have ha_pos : 0 < aR := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
    have hfloor_ge : (1 / 2 : ℝ) * (N : ℝ) ^ (1 / (k : ℝ)) ≤ ⌊(N : ℝ) ^ (1 / (k : ℝ))⌋₊ := by
      have h2_le : (2 : ℝ) ≤ (N : ℝ) ^ (1 / (k : ℝ)) := by
        have hcast : (2 : ℝ) ^ k ≤ (N : ℝ) := by exact_mod_cast hN2k
        exact (by rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul two_pos.le,
            mul_one_div_cancel hk_pos.ne', Real.rpow_one] :
          (2 : ℝ) = ((2 : ℝ) ^ k) ^ (1 / (k : ℝ))).trans_le
          (Real.rpow_le_rpow (by positivity) hcast (by positivity))
      linarith [Nat.lt_floor_add_one ((N : ℝ) ^ (1 / (k : ℝ)))]
    have hM1_ge : (1 / 2 : ℝ) * (N : ℝ) ^ (1 / (k : ℝ)) * aR ≤
        ∑ n ∈ Finset.Icc 1 (2 * N), (powerRepCount k S N n : ℝ) := by
      have h1 : ∑ n ∈ Finset.Icc 1 (2 * N), (powerRepCount k S N n : ℝ) =
          (⌊(N : ℝ) ^ (1 / (k : ℝ))⌋₊ : ℝ) * aR := by
        dsimp [aR]
        exact_mod_cast sum_Icc_powerRepCount (by omega : 1 ≤ k) S N
      rw [h1]
      exact mul_le_mul_of_nonneg_right hfloor_ge ha_pos.le
    have hM1_sq : (1 / 4 : ℝ) * (N : ℝ) ^ (2 / (k : ℝ)) * aR ^ 2 ≤
        (∑ n ∈ Finset.Icc 1 (2 * N), (powerRepCount k S N n : ℝ)) ^ 2 := by
      refine (pow_le_pow_left₀ (by positivity) hM1_ge 2).trans_eq' ?_
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / (k : ℝ))) 2,
        ← Real.rpow_mul hN_pos.le]
      ring_nf
    have hM2_le : ∑ n ∈ Finset.Icc 1 (2 * N), (powerRepCount k S N n : ℝ) ^ 2 ≤
        (1 + C) * (N : ℝ) ^ (1 / (k : ℝ) + 2 * ε) * aR := by
      have ht1 : (N : ℝ) ^ (1 / (k : ℝ)) * aR ≤ (N : ℝ) ^ (1 / (k : ℝ) + 2 * ε) * aR :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN1R (by linarith)) ha_pos.le
      have ht2 : C * aR ^ 2 * (N : ℝ) ^ ε ≤ C * (N : ℝ) ^ (1 / (k : ℝ) + 2 * ε) * aR := by
        calc C * aR ^ 2 * (N : ℝ) ^ ε = C * (aR * (N : ℝ) ^ ε) * aR := by ring
          _ ≤ C * ((N : ℝ) ^ (1 / (k : ℝ) + ε) * (N : ℝ) ^ ε) * aR :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hS_le (by positivity)) hC.le) ha_pos.le
          _ = C * (N : ℝ) ^ (1 / (k : ℝ) + 2 * ε) * aR := by
              rw [← Real.rpow_add hN_pos]; congr 3; ring
      exact (hsq N S).trans ((add_le_add ht1 ht2).trans_eq (by ring))
    have hCS_all : (1 / 4 : ℝ) * (N : ℝ) ^ (2 / (k : ℝ)) * aR ^ 2 ≤
        bR * ((1 + C) * (N : ℝ) ^ (1 / (k : ℝ) + 2 * ε) * aR) := by
      have hcard_le :
          (((Finset.Icc 1 (2 * N)).filter (fun n ↦ 1 ≤ powerRepCount k S N n)).card : ℝ) ≤ bR :=
        Nat.cast_le.mpr (card_pos_powerRepCount_le_countUpTo k S N)
      exact hM1_sq.trans ((sq_sum_Icc_powerRepCount_le k S N).trans
        (mul_le_mul hcard_le hM2_le (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)))
    have hfactor_pos : 0 < (1 + C) * (N : ℝ) ^ (1 / (k : ℝ) + 2 * ε) * aR := by positivity
    refine le_of_mul_le_mul_right ?_ hfactor_pos
    have hexp_sum : (N : ℝ) ^ (1 / (k : ℝ) - 2 * ε) * (N : ℝ) ^ (1 / (k : ℝ) + 2 * ε) =
        (N : ℝ) ^ (2 / (k : ℝ)) := by
      rw [← Real.rpow_add hN_pos]; congr 1; ring
    have hc_mul : c * (1 + C) = 1 / 4 := by dsimp [c]; field_simp [show 1 + C ≠ 0 by linarith]
    calc (c * aR * (N : ℝ) ^ (1 / (k : ℝ) - 2 * ε)) *
            ((1 + C) * (N : ℝ) ^ (1 / (k : ℝ) + 2 * ε) * aR)
        = (c * (1 + C)) * ((N : ℝ) ^ (1 / (k : ℝ) - 2 * ε) *
            (N : ℝ) ^ (1 / (k : ℝ) + 2 * ε)) * aR ^ 2 := by ring
      _ = (1 / 4 : ℝ) * (N : ℝ) ^ (2 / (k : ℝ)) * aR ^ 2 := by rw [hc_mul, hexp_sum]
      _ ≤ bR * ((1 + C) * (N : ℝ) ^ (1 / (k : ℝ) + 2 * ε) * aR) := hCS_all

private lemma inv_le_expDensity_powerSumset {k : ℕ} (hk : 1 ≤ k) {A : Set ℕ} (hA : A.Nonempty) :
    1 / (k : ℝ) ≤ expDensity (powerSumset k A) := by
  obtain ⟨a₀, ha₀⟩ := hA
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let c : ℝ := (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / (k : ℝ))
  have hc_pos : 0 < c := by dsimp [c]; positivity
  refine le_expDensity_of_frequently (t := 1 / (k : ℝ)) (c := c) (by positivity) hc_pos ?_
  refine (Filter.eventually_ge_atTop (2 * (2 ^ k + a₀))).frequently.mono fun M hM ↦ ?_
  classical
  set X : ℕ := ⌊((M : ℝ) / 2) ^ (1 / (k : ℝ))⌋₊
  have hsub : (Finset.Icc 1 X).image (fun x ↦ x ^ k + a₀) ⊆
      (Finset.Icc 1 M).filter (· ∈ powerSumset k A) := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨x, hx, rfl⟩
    rw [Finset.mem_Icc] at hx
    have hxk_le : (x : ℝ) ^ k ≤ (M : ℝ) / 2 :=
      (pow_le_pow_left₀ (Nat.cast_nonneg x)
        ((Nat.cast_le.mpr hx.2).trans (Nat.floor_le (by positivity))) k).trans_eq
        (by rw [← Real.rpow_natCast _ k, ← Real.rpow_mul (by positivity),
          one_div_mul_cancel hk_pos.ne', Real.rpow_one])
    have hsum_le : x ^ k + a₀ ≤ M := by
      have ha₀_le : (a₀ : ℝ) ≤ (M : ℝ) / 2 := by
        have hM_cast : ((2 * (2 ^ k + a₀) : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM
        push_cast at hM_cast
        linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity]
      exact_mod_cast (by push_cast; linarith : ((x ^ k + a₀ : ℕ) : ℝ) ≤ (M : ℝ))
    have h1_le : 1 ≤ x ^ k + a₀ := by
      have := Nat.one_le_pow k x hx.1; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1_le, hsum_le⟩, ⟨x, hx.1, a₀, ha₀, rfl⟩⟩
  have hcount_ge : (X : ℝ) ≤ (countUpTo (powerSumset k A) M : ℝ) := by
    rw [countUpTo_eq_card_filter]
    have hinj : Function.Injective (fun x : ℕ ↦ x ^ k + a₀) := fun _ _ h ↦
      (Nat.pow_left_inj (by omega : k ≠ 0)).mp (Nat.add_right_cancel h)
    exact (by rw [Finset.card_image_of_injective _ hinj, Nat.card_Icc, Nat.add_sub_cancel] :
      (X : ℝ) = (((Finset.Icc 1 X).image (fun x ↦ x ^ k + a₀)).card : ℝ)).trans_le
      (by exact_mod_cast Finset.card_le_card hsub)
  have h2_le_u : (2 : ℝ) ≤ ((M : ℝ) / 2) ^ (1 / (k : ℝ)) := by
    have h2k_le : (2 : ℝ) ^ k ≤ (M : ℝ) / 2 := by
      have hM_cast : ((2 * (2 ^ k + a₀) : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM
      push_cast at hM_cast
      linarith [Nat.cast_nonneg (α := ℝ) a₀]
    exact (by rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul two_pos.le,
        mul_one_div_cancel hk_pos.ne', Real.rpow_one] :
      (2 : ℝ) = ((2 : ℝ) ^ k) ^ (1 / (k : ℝ))).trans_le
      (Real.rpow_le_rpow (by positivity) h2k_le (by positivity))
  have hX_lb : c * (M : ℝ) ^ (1 / (k : ℝ)) ≤ (X : ℝ) := by
    have hprod : ((M : ℝ) / 2) ^ (1 / (k : ℝ)) =
        (1 / 2 : ℝ) ^ (1 / (k : ℝ)) * (M : ℝ) ^ (1 / (k : ℝ)) := by
      rw [div_eq_mul_inv, ← one_div, Real.mul_rpow (by positivity) (by positivity), mul_comm]
    have hlt := Nat.lt_floor_add_one (((M : ℝ) / 2) ^ (1 / (k : ℝ)))
    dsimp [c]
    linarith
  exact hX_lb.trans hcount_ge

/-- Exact exponential density of the $k$-th power sumset in the sparse regime: for $k \ge 2$ and
every nonempty subset $A \subseteq \mathbb{N}$ satisfying $\delta(A) \le 1/k$,
$\delta(\mathscr{B}_k(A)) = \delta(A) + 1/k$. -/
theorem expDensity_powerSumset_eq_of_le_inv {k : ℕ} (hk : 2 ≤ k) {A : Set ℕ}
    (hA : A.Nonempty) (hδ : expDensity A ≤ 1 / (k : ℝ)) :
    expDensity (powerSumset k A) = expDensity A + 1 / (k : ℝ) := by
  refine le_antisymm (expDensity_powerSumset_le (by omega : 1 ≤ k) A) ?_
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  rcases eq_or_lt_of_le (expDensity_nonneg A) with hδ0 | hδ_pos
  · rw [← hδ0, zero_add]
    exact inv_le_expDensity_powerSumset (by omega : 1 ≤ k) hA
  · refine le_of_forall_pos_le_add fun η hη ↦ ?_
    set ε : ℝ := min (η / 3) (min (expDensity A / 2) (1 / (2 * (k : ℝ))))
    have hε : 0 < ε := lt_min (by positivity) (lt_min (half_pos hδ_pos) (by positivity))
    have hε_eta : 3 * ε ≤ η := by
      linarith [min_le_left (η / 3) (min (expDensity A / 2) (1 / (2 * (k : ℝ))))]
    have hε_δ : ε ≤ expDensity A / 2 :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hε_k : ε ≤ 1 / (2 * (k : ℝ)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    set δ' : ℝ := expDensity A - ε
    have hδ'_pos : 0 < δ' := by dsimp [δ']; linarith
    have hδ'_lt : δ' < expDensity A := by dsimp [δ']; linarith
    set t : ℝ := expDensity A + 1 / (k : ℝ) - 3 * ε
    have ht_pos : 0 < t := by
      have : 0 < 1 / (k : ℝ) - ε := by
        have : 1 / (2 * (k : ℝ)) < 1 / (k : ℝ) := by
          rw [div_lt_div_iff₀ (by positivity) hk_pos]; linarith
        linarith
      dsimp [t]; linarith
    obtain ⟨c, hc, hbound⟩ := countUpTo_powerSumset_two_mul_ge hk hε
    have hfreq := (frequently_countUpTo_ge_rpow_of_lt hδ'_pos hδ'_lt).and_eventually
      ((eventually_countUpTo_le_rpow_of_pos (A := A) hε).and (Filter.eventually_ge_atTop (2 ^ k)))
    have ht_le : t ≤ expDensity (powerSumset k A) := by
      refine le_expDensity_of_frequently (t := t) (c := c * (1 / 2 : ℝ) ^ t)
        ht_pos.le (by positivity) ?_
      rw [Filter.frequently_atTop]
      intro M₀
      obtain ⟨N, hN_ge, hN_lb, hN_ub, hN2k⟩ := (Filter.frequently_atTop.mp hfreq) M₀
      have hN1 : 1 ≤ N := (Nat.one_le_pow k 2 two_pos).trans hN2k
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
      have hA_ub : (countUpTo A N : ℝ) ≤ (N : ℝ) ^ (1 / (k : ℝ) + ε) :=
        hN_ub.trans (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hN1) (by linarith))
      refine ⟨2 * N, by omega, ?_⟩
      have h2N_rpow : (1 / 2 : ℝ) ^ t * ((2 * N : ℕ) : ℝ) ^ t = (N : ℝ) ^ t := by
        push_cast
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        congr 1; ring
      calc c * (1 / 2 : ℝ) ^ t * ((2 * N : ℕ) : ℝ) ^ t
          = c * (N : ℝ) ^ t := by rw [mul_assoc, h2N_rpow]
        _ = c * (N : ℝ) ^ δ' * (N : ℝ) ^ (1 / (k : ℝ) - 2 * ε) := by
            rw [mul_assoc, ← Real.rpow_add hN_pos]; congr 2; dsimp [t, δ']; ring
        _ ≤ c * (countUpTo A N : ℝ) * (N : ℝ) ^ (1 / (k : ℝ) - 2 * ε) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN_lb hc.le) (by positivity)
        _ ≤ (countUpTo (powerSumset k A) (2 * N) : ℝ) := hbound N hN2k A hA_ub
    dsimp [t] at ht_le
    linarith

/-- Full quadratic expander identity: for every nonempty subset $A \subseteq \mathbb{N}$,
$\delta(\mathscr{B}_2(A)) = \min(\delta(A) + 1/2, 1)$. -/
theorem expDensity_powerSumset_two_eq {A : Set ℕ} (hA : A.Nonempty) :
    expDensity (powerSumset 2 A) = min (expDensity A + 1 / 2) 1 := by
  rcases le_or_gt (expDensity A) (1 / 2) with hle | hgt
  · rw [min_eq_left (by linarith),
      show (1 / 2 : ℝ) = 1 / ((2 : ℕ) : ℝ) by norm_num]
    exact expDensity_powerSumset_eq_of_le_inv (by decide : 2 ≤ 2) hA
      (by simpa using hle)
  · rw [min_eq_right (by linarith)]
    refine le_antisymm (expDensity_le_one _) (le_of_forall_pos_le_add fun η hη ↦ ?_)
    set ε : ℝ := min (η / 3) (1 / 8)
    have hε : 0 < ε := lt_min (by positivity) (by norm_num)
    have hε_eta : 3 * ε ≤ η := by linarith [min_le_left (η / 3) (1 / 8 : ℝ)]
    have hε_eight : ε ≤ 1 / 8 := min_le_right _ _
    set δ' : ℝ := 1 / 2 - ε
    have hδ'_pos : 0 < δ' := by dsimp [δ']; linarith
    set t : ℝ := 1 - 3 * ε
    have ht_pos : 0 < t := by dsimp [t]; linarith
    obtain ⟨c, hc, hbound⟩ := countUpTo_powerSumset_two_mul_ge (by decide : 2 ≤ 2) hε
    have hlim_eps : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ ε) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
    have hev_large : ∀ᶠ N : ℕ in Filter.atTop, 4 ≤ N ∧ (2 : ℝ) ≤ (N : ℝ) ^ ε :=
      (Filter.eventually_ge_atTop 4).and (hlim_eps.eventually_ge_atTop 2)
    have hfreq :=
      (frequently_countUpTo_ge_rpow_of_lt (by norm_num : (0 : ℝ) < 1 / 2) hgt).and_eventually
        hev_large
    have ht_le : t ≤ expDensity (powerSumset 2 A) := by
      refine le_expDensity_of_frequently (t := t) (c := c * (1 / 2 : ℝ) ^ t)
        ht_pos.le (by positivity) ?_
      rw [Filter.frequently_atTop]
      intro M₀
      obtain ⟨N, hN_ge, hN_half, hN4, hN_eps2⟩ := (Filter.frequently_atTop.mp hfreq) M₀
      have hN1 : 1 ≤ N := by omega
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
      classical
      let Y : Finset ℕ := (Finset.Icc 1 N).filter (· ∈ A)
      set m : ℕ := ⌈(N : ℝ) ^ δ'⌉₊
      have hm_le_half : (m : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
        have h1_le_Nδ : (1 : ℝ) ≤ (N : ℝ) ^ δ' :=
          Real.one_le_rpow (Nat.one_le_cast.mpr hN1) hδ'_pos.le
        have hm_lt : (m : ℝ) ≤ 2 * (N : ℝ) ^ δ' := by
          have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (N : ℝ) ^ δ')).le
          linarith
        calc (m : ℝ) ≤ (N : ℝ) ^ ε * (N : ℝ) ^ δ' :=
              hm_lt.trans (mul_le_mul_of_nonneg_right hN_eps2 (by positivity))
          _ = (N : ℝ) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_add hN_pos]; congr 1; dsimp [δ']; ring
      have hm_le_Y : m ≤ Y.card := by
        have hY_eq : Y.card = countUpTo A N := (countUpTo_eq_card_filter A N).symm
        rw [hY_eq]
        exact Nat.cast_le.mp (hm_le_half.trans hN_half)
      obtain ⟨Z, hZY, hZ_card⟩ := Finset.exists_subset_card_eq hm_le_Y
      have hcount_Z : countUpTo (Z : Set ℕ) N = m := by
        rw [countUpTo_def]
        have hset : (Z : Set ℕ) ∩ Set.Icc 1 N = (Z : Set ℕ) :=
          Set.inter_eq_left.mpr fun z hz ↦ by
            have hzY : z ∈ Y := hZY hz
            exact Finset.mem_Icc.mp (Finset.mem_filter.mp hzY).1
        rw [hset, Set.ncard_coe_finset, hZ_card]
      have hZ_sub_A : (Z : Set ℕ) ⊆ A := fun z hz ↦ (Finset.mem_filter.mp (hZY hz)).2
      have hZ_ub : (countUpTo (Z : Set ℕ) N : ℝ) ≤ (N : ℝ) ^ (1 / ((2 : ℕ) : ℝ) + ε) := by
        rw [hcount_Z, show 1 / ((2 : ℕ) : ℝ) = (1 / 2 : ℝ) by norm_num]
        exact hm_le_half.trans
          (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hN1) (by linarith))
      have hZ_lb : (N : ℝ) ^ δ' ≤ (countUpTo (Z : Set ℕ) N : ℝ) := by
        rw [hcount_Z]; exact Nat.le_ceil _
      refine ⟨2 * N, by omega, ?_⟩
      have h2N_rpow : (1 / 2 : ℝ) ^ t * ((2 * N : ℕ) : ℝ) ^ t = (N : ℝ) ^ t := by
        push_cast
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        congr 1; ring
      have hmono_B :
          (countUpTo (powerSumset 2 (Z : Set ℕ)) (2 * N) : ℝ) ≤
            (countUpTo (powerSumset 2 A) (2 * N) : ℝ) :=
        Nat.cast_le.mpr (countUpTo_mono_set (powerSumset_mono hZ_sub_A) (2 * N))
      calc c * (1 / 2 : ℝ) ^ t * ((2 * N : ℕ) : ℝ) ^ t
          = c * (N : ℝ) ^ t := by rw [mul_assoc, h2N_rpow]
        _ = c * (N : ℝ) ^ δ' * (N : ℝ) ^ (1 / ((2 : ℕ) : ℝ) - 2 * ε) := by
            rw [mul_assoc, ← Real.rpow_add hN_pos,
              show 1 / ((2 : ℕ) : ℝ) = (1 / 2 : ℝ) by norm_num]
            congr 2; dsimp [t, δ']; ring
        _ ≤ c * (countUpTo (Z : Set ℕ) N : ℝ) * (N : ℝ) ^ (1 / ((2 : ℕ) : ℝ) - 2 * ε) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZ_lb hc.le) (by positivity)
        _ ≤ (countUpTo (powerSumset 2 (Z : Set ℕ)) (2 * N) : ℝ) := hbound N hN4 (Z : Set ℕ) hZ_ub
        _ ≤ (countUpTo (powerSumset 2 A) (2 * N) : ℝ) := hmono_B
    dsimp [t] at ht_le
    linarith

/-- Set $\mathscr{C} = \{x^3 + y^3 : x, y \ge 1\}$ of positive integers representable as the sum
of two positive cubes. -/
def twoCubesSet : Set ℕ :=
  {n : ℕ | ∃ x ≥ 1, ∃ y ≥ 1, x ^ 3 + y ^ 3 = n}

/-- Definitional equality for `twoCubesSet`. -/
theorem twoCubesSet_def :
    twoCubesSet = {n : ℕ | ∃ x ≥ 1, ∃ y ≥ 1, x ^ 3 + y ^ 3 = n} :=
  rfl

/-- Membership characterization for `twoCubesSet`. -/
@[simp, grind =]
theorem mem_twoCubesSet_iff {n : ℕ} :
    n ∈ twoCubesSet ↔ ∃ x ≥ 1, ∃ y ≥ 1, x ^ 3 + y ^ 3 = n :=
  Iff.rfl

private lemma expDensity_singleton_zero : expDensity ({0} : Set ℕ) = 0 := by
  refine le_antisymm ?_ (expDensity_nonneg _)
  rw [expDensity_def]
  have hcount0 : ∀ N : ℕ, countUpTo ({0} : Set ℕ) N = 0 := fun N ↦ by
    rw [countUpTo_def]
    have hemp : ({0} : Set ℕ) ∩ Set.Icc 1 N = ∅ := by
      ext m; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_Icc,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨rfl, h1, _⟩; omega
    rw [hemp, Set.ncard_empty]
  have hemp : {t : ℝ | 0 ≤ t ∧
      0 < Filter.limsup
        (fun N : ℕ ↦ ENNReal.ofReal ((N : ℝ) ^ (-t) * (countUpTo ({0} : Set ℕ) N : ℝ)))
        Filter.atTop} = ∅ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _
    simp [hcount0]
  rw [hemp, Real.sSup_empty]

/-- Exact exponential density $\delta(\mathscr{C}) = 2/3$ of the set of sums of two positive
cubes. -/
theorem expDensity_twoCubesSet : expDensity twoCubesSet = 2 / 3 := by
  have h1 : expDensity (powerSumset 3 ({0} : Set ℕ)) = 1 / 3 := by
    have h := expDensity_powerSumset_eq_of_le_inv (by decide : 2 ≤ 3)
      (Set.singleton_nonempty 0) (by rw [expDensity_singleton_zero]; norm_num)
    rw [expDensity_singleton_zero, zero_add] at h
    simpa using h
  have hne : (powerSumset 3 ({0} : Set ℕ)).Nonempty := ⟨1, 1, le_rfl, 0, rfl, by norm_num⟩
  have heq : twoCubesSet = powerSumset 3 (powerSumset 3 ({0} : Set ℕ)) := by
    ext n
    simp only [mem_twoCubesSet_iff, mem_powerSumset_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨x, hx, y ^ 3, ⟨y, hy, 0, rfl, Nat.add_zero _⟩, rfl⟩
    · rintro ⟨x, hx, a, ⟨y, hy, _, rfl, rfl⟩, rfl⟩
      exact ⟨x, hx, y, hy, by simp⟩
  rw [heq]
  have h2 := expDensity_powerSumset_eq_of_le_inv (by decide : 2 ≤ 3) hne
    (by rw [h1]; norm_num)
  rw [h1] at h2
  norm_num at h2 ⊢
  exact h2

end Papers.arxiv_2409_16795
