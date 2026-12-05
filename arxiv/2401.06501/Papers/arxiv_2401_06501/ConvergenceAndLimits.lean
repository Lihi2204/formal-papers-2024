module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ravi Dwivedi, Vivek Sahai, "On the discrete analogues of Appell function $F_2$",
arXiv:2401.06501 (arXiv:2401.06501v1), https://arxiv.org/abs/2401.06501.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2401_06501.Operators

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Convergence Domains, Divergence Counterexamples, and Humbert Confluence Limits

Absolute convergence on `‖x‖ + ‖y‖ < 1` for the classical Appell series $F_2$ and the admissible
specializations of its discrete analogues $\mathcal{F}_2^{(1)}$ and $\mathcal{F}_2^{(2)}$,
explicit divergence counterexamples when non-terminating complex parameters $t_1, t_2, t$ are
paired with positive integer steps $k_1, k_2, k \ge 1$, and confluence limits as $\varepsilon \to 0$
to the discrete Humbert functions $\psi_1^{(1)}, \psi_2^{(1)}, \psi_1^{(2)}, \psi_2^{(2)}$
(`arXiv:2401.06501v1`), proved under standard Lean axioms.

## Main declarations

- **Classical and discrete Appell convergence**:
  `discreteAppellF2₁Term_eq_mul_appellF2Term`,
  `discreteAppellF2₂Term_eq_mul_appellF2Term`, `summable_norm_discreteAppellF2₁Term_zero_zero`,
  `summable_discreteAppellF2₁Term_zero_zero`, `summable_norm_discreteAppellF2₂Term_zero`,
  `summable_discreteAppellF2₂Term_zero`, `summable_norm_discreteAppellF2₁Term_of_nat`,
  `summable_norm_discreteAppellF2₂Term_of_nat`, `summable_norm_discreteAppellF2₁Term`,
  `summable_discreteAppellF2₁Term`, `tendsto_cofinite_zero_norm_discreteAppellF2₁Term`,
  `tendsto_cofinite_zero_discreteAppellF2₁Term`, `summable_norm_discreteAppellF2₂Term`,
  `summable_discreteAppellF2₂Term`, `tendsto_cofinite_zero_norm_discreteAppellF2₂Term`,
  `tendsto_cofinite_zero_discreteAppellF2₂Term`.
- **Non-discrete divergence counterexamples**:
  `not_summable_discreteAppellF2₁Term_neg_one`, `not_summable_norm_discreteAppellF2₁Term_neg_one`,
  `counterexample_discreteAppellF2₁_convergence`, `not_summable_discreteAppellF2₂Term_neg_one`,
  `not_summable_norm_discreteAppellF2₂Term_neg_one`,
  `counterexample_discreteAppellF2₂_convergence`.
- **Humbert confluence limits**:
  `tendsto_ascPochhammer_inv_mul_pow`,
  `tendsto_discreteAppellF2₁_discreteHumbertPsi1₁`,
  `tendsto_discreteAppellF2₁_discreteHumbertPsi1₁_of_neg_nat_a`,
  `tendsto_discreteAppellF2₁_discreteHumbertPsi2₁`,
  `tendsto_discreteAppellF2₁_discreteHumbertPsi2₁_of_neg_nat_a`,
  `tendsto_discreteAppellF2₂_discreteHumbertPsi1₂`,
  `tendsto_discreteAppellF2₂_discreteHumbertPsi1₂_of_neg_nat_a`,
  `tendsto_discreteAppellF2₂_discreteHumbertPsi2₂`,
  `tendsto_discreteAppellF2₂_discreteHumbertPsi2₂_of_neg_nat_a`.

## Source correspondence

- Section 1, `main.tex` line 46: `Hypergeometric.summable_norm_appellF2Term`.
- Section 2, `main.tex` lines 114–137: `summable_norm_discreteAppellF2₁Term`,
  `tendsto_cofinite_zero_norm_discreteAppellF2₁Term`,
  `counterexample_discreteAppellF2₁_convergence`.
- Section 2, `main.tex` lines 294–304: `tendsto_ascPochhammer_inv_mul_pow`,
  `tendsto_discreteAppellF2₁_discreteHumbertPsi1₁`,
  `tendsto_discreteAppellF2₁_discreteHumbertPsi2₁`.
- Section 6, `main.tex` line 618: `summable_norm_discreteAppellF2₂Term`,
  `tendsto_cofinite_zero_norm_discreteAppellF2₂Term`,
  `counterexample_discreteAppellF2₂_convergence`.
- Section 6, `main.tex` lines 640–646: `tendsto_discreteAppellF2₂_discreteHumbertPsi1₂`,
  `tendsto_discreteAppellF2₂_discreteHumbertPsi2₂`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_06501

open scoped BigOperators
open Filter Polynomial

/-! ### Section 1: Absolute Convergence of Classical and Discrete Appell Series -/

/-- Exact factorization of `discreteAppellF2₁Term` into the discrete Pochhammer factors times
`Hypergeometric.appellF2Term`. -/
theorem discreteAppellF2₁Term_eq_mul_appellF2Term (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (x y : ℂ) (p : ℕ × ℕ) :
    discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y p =
      ((-1 : ℂ) ^ (p.1 * k₁) * (ascPochhammer ℂ (p.1 * k₁)).eval (-t₁)) *
        ((-1 : ℂ) ^ (p.2 * k₂) * (ascPochhammer ℂ (p.2 * k₂)).eval (-t₂)) *
        Hypergeometric.appellF2Term a b₁ b₂ c₁ c₂ x y p := by
  rw [discreteAppellF2₁Term_def, Hypergeometric.appellF2Term_def]
  simp only [div_eq_mul_inv]
  ring

/-- Exact factorization of `discreteAppellF2₂Term` into the discrete Pochhammer factor times
`Hypergeometric.appellF2Term`. -/
theorem discreteAppellF2₂Term_eq_mul_appellF2Term (a b₁ b₂ c₁ c₂ t : ℂ) (k : ℕ)
    (x y : ℂ) (p : ℕ × ℕ) :
    discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k x y p =
      ((-1 : ℂ) ^ ((p.1 + p.2) * k) * (ascPochhammer ℂ ((p.1 + p.2) * k)).eval (-t)) *
        Hypergeometric.appellF2Term a b₁ b₂ c₁ c₂ x y p := by
  rw [discreteAppellF2₂Term_def, Hypergeometric.appellF2Term_def]
  simp only [div_eq_mul_inv]
  ring

/-- Absolute convergence of `ℱ₂⁽¹⁾` when `k₁ = 0`, `k₂ = 0`, and `‖x‖ + ‖y‖ < 1`. -/
theorem summable_norm_discreteAppellF2₁Term_zero_zero (a b₁ b₂ c₁ c₂ t₁ t₂ x y : ℂ)
    (hxy : ‖x‖ + ‖y‖ < 1) :
    Summable (fun p : ℕ × ℕ ↦ ‖discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ 0 0 x y p‖) := by
  have heq : (fun p : ℕ × ℕ ↦ ‖discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ 0 0 x y p‖) =
      fun p : ℕ × ℕ ↦ ‖Hypergeometric.appellF2Term a b₁ b₂ c₁ c₂ x y p‖ := by
    ext p
    simp [discreteAppellF2₁Term_eq_mul_appellF2Term]
  rw [heq]
  exact Hypergeometric.summable_norm_appellF2Term a b₁ b₂ c₁ c₂ hxy

/-- Summability of `discreteAppellF2₁Term` when `k₁ = 0`, `k₂ = 0`, and `‖x‖ + ‖y‖ < 1`. -/
theorem summable_discreteAppellF2₁Term_zero_zero (a b₁ b₂ c₁ c₂ t₁ t₂ x y : ℂ)
    (hxy : ‖x‖ + ‖y‖ < 1) :
    Summable (discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ 0 0 x y) :=
  (summable_norm_discreteAppellF2₁Term_zero_zero a b₁ b₂ c₁ c₂ t₁ t₂ x y hxy).of_norm

/-- Absolute convergence of `ℱ₂⁽²⁾` when `k = 0` and `‖x‖ + ‖y‖ < 1`. -/
theorem summable_norm_discreteAppellF2₂Term_zero (a b₁ b₂ c₁ c₂ t x y : ℂ)
    (hxy : ‖x‖ + ‖y‖ < 1) :
    Summable (fun p : ℕ × ℕ ↦ ‖discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t 0 x y p‖) := by
  have heq : (fun p : ℕ × ℕ ↦ ‖discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t 0 x y p‖) =
      fun p : ℕ × ℕ ↦ ‖Hypergeometric.appellF2Term a b₁ b₂ c₁ c₂ x y p‖ := by
    ext p
    simp [discreteAppellF2₂Term_eq_mul_appellF2Term]
  rw [heq]
  exact Hypergeometric.summable_norm_appellF2Term a b₁ b₂ c₁ c₂ hxy

/-- Summability of `discreteAppellF2₂Term` when `k = 0` and `‖x‖ + ‖y‖ < 1`. -/
theorem summable_discreteAppellF2₂Term_zero (a b₁ b₂ c₁ c₂ t x y : ℂ)
    (hxy : ‖x‖ + ‖y‖ < 1) :
    Summable (discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t 0 x y) :=
  (summable_norm_discreteAppellF2₂Term_zero a b₁ b₂ c₁ c₂ t x y hxy).of_norm

private lemma summable_norm_prod_of_box {f : ℕ × ℕ → ℂ} (M N : ℕ)
    (hsupp : ∀ p : ℕ × ℕ, M < p.1 ∨ N < p.2 → f p = 0) :
    Summable (fun p : ℕ × ℕ ↦ ‖f p‖) := by
  refine summable_of_ne_finset_zero (s := Finset.range (M + 1) ×ˢ Finset.range (N + 1)) ?_
  intro p hp
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, not_and_or, not_lt, not_lt] at hp
  simp [hsupp p (by omega)]

/-- Unconditional absolute convergence of `ℱ₂⁽¹⁾` for non-negative integer discrete parameters
`t₁, t₂ : ℕ` and positive steps `1 ≤ k₁`, `1 ≤ k₂`. -/
theorem summable_norm_discreteAppellF2₁Term_of_nat (a b₁ b₂ c₁ c₂ : ℂ) (t₁ t₂ k₁ k₂ : ℕ)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    Summable (fun p : ℕ × ℕ ↦
      ‖discreteAppellF2₁Term a b₁ b₂ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ x y p‖) := by
  refine summable_norm_prod_of_box t₁ t₂ fun ⟨m, n⟩ h ↦ ?_
  simp only [discreteAppellF2₁Term_def]
  rcases h with hm | hn
  · rw [ascPochhammer_neg_natCast_mul_eq_zero hk₁
      (lt_of_lt_of_le hm (Nat.le_mul_of_pos_right m hk₁))]
    simp
  · rw [ascPochhammer_neg_natCast_mul_eq_zero hk₂
      (lt_of_lt_of_le hn (Nat.le_mul_of_pos_right n hk₂))]
    simp

/-- Unconditional absolute convergence of `ℱ₂⁽²⁾` for a non-negative integer discrete parameter
`t : ℕ` and positive step `1 ≤ k`. -/
theorem summable_norm_discreteAppellF2₂Term_of_nat (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (x y : ℂ) :
    Summable (fun p : ℕ × ℕ ↦ ‖discreteAppellF2₂Term a b₁ b₂ c₁ c₂ (t : ℂ) k x y p‖) := by
  refine summable_norm_prod_of_box t t fun ⟨m, n⟩ h ↦ ?_
  simp only [discreteAppellF2₂Term_def]
  have hlt : t < m + n := by omega
  rw [ascPochhammer_neg_natCast_mul_eq_zero hk
    (lt_of_lt_of_le hlt (Nat.le_mul_of_pos_right (m + n) hk))]
  simp

private lemma exists_norm_discrete_pochhammer_bound {t : ℂ} {k : ℕ}
    (ht : k = 0 ∨ ∃ r : ℕ, t = r) :
    ∃ B ≥ 0, ∀ m : ℕ, ‖(-1 : ℂ) ^ (m * k) * (ascPochhammer ℂ (m * k)).eval (-t)‖ ≤ B := by
  rcases eq_or_ne k 0 with rfl | hk0
  · refine ⟨1, zero_le_one, fun m ↦ ?_⟩
    simp
  · rcases ht with rfl | ⟨r, rfl⟩
    · exact absurd rfl hk0
    · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      let B : ℝ := ∑ j ∈ Finset.range (r + 1), ‖(ascPochhammer ℂ (j * k)).eval (-(r : ℂ))‖
      have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      refine ⟨B, hB, fun m ↦ ?_⟩
      have hsign : ‖(-1 : ℂ) ^ (m * k)‖ = 1 := by
        rw [norm_pow, norm_neg, norm_one, one_pow]
      rw [norm_mul, hsign, one_mul]
      rcases le_or_gt m r with hmr | hmr
      · exact Finset.single_le_sum
          (f := fun j : ℕ ↦ ‖(ascPochhammer ℂ (j * k)).eval (-(r : ℂ))‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hmr))
      · have hzero : (ascPochhammer ℂ (m * k)).eval (-(r : ℂ)) = 0 :=
          ascPochhammer_neg_natCast_mul_eq_zero hk
            (lt_of_lt_of_le hmr (Nat.le_mul_of_pos_right m hk))
        rw [hzero, norm_zero]
        exact hB

/-- Unified absolute convergence of `ℱ₂⁽¹⁾` on `‖x‖ + ‖y‖ < 1` whenever each step-parameter pair
either has step `0` or has a non-negative integer parameter `tᵢ`. -/
theorem summable_norm_discreteAppellF2₁Term (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    Summable (fun p : ℕ × ℕ ↦ ‖discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y p‖) := by
  obtain ⟨B₁, hB₁, hb₁⟩ := exists_norm_discrete_pochhammer_bound ht₁
  obtain ⟨B₂, hB₂, hb₂⟩ := exists_norm_discrete_pochhammer_bound ht₂
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
    ((Hypergeometric.summable_norm_appellF2Term a b₁ b₂ c₁ c₂ hxy).mul_left (B₁ * B₂))
  rw [discreteAppellF2₁Term_eq_mul_appellF2Term, norm_mul, norm_mul]
  have h1 := hb₁ p.1
  have h2 := hb₂ p.2
  gcongr

/-- Unified summability of `discreteAppellF2₁Term` on `‖x‖ + ‖y‖ < 1` under the admissible
zero-step or discrete-parameter conditions. -/
theorem summable_discreteAppellF2₁Term (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    Summable (discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y) :=
  (summable_norm_discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ ht₁ ht₂ hxy).of_norm

/-- The norm of the general term of `ℱ₂⁽¹⁾` tends to zero along `Filter.cofinite` on
`‖x‖ + ‖y‖ < 1` under the admissible zero-step or discrete-parameter conditions. -/
theorem tendsto_cofinite_zero_norm_discreteAppellF2₁Term (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    Tendsto (fun p : ℕ × ℕ ↦ ‖discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y p‖)
      cofinite (nhds 0) :=
  (summable_norm_discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ ht₁ ht₂ hxy).tendsto_cofinite_zero

/-- The general term of `ℱ₂⁽¹⁾` tends to zero along `Filter.cofinite` on `‖x‖ + ‖y‖ < 1` under
the admissible zero-step or discrete-parameter conditions. -/
theorem tendsto_cofinite_zero_discreteAppellF2₁Term (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    Tendsto (discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y) cofinite (nhds 0) :=
  (summable_discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ ht₁ ht₂ hxy).tendsto_cofinite_zero

/-- Unified absolute convergence of `ℱ₂⁽²⁾` on `‖x‖ + ‖y‖ < 1` when either `k = 0` or `t` is a
non-negative integer. -/
theorem summable_norm_discreteAppellF2₂Term (a b₁ b₂ c₁ c₂ t : ℂ) (k : ℕ)
    (ht : k = 0 ∨ ∃ n : ℕ, t = n) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    Summable (fun p : ℕ × ℕ ↦ ‖discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k x y p‖) := by
  obtain ⟨B, _, hb⟩ := exists_norm_discrete_pochhammer_bound ht
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
    ((Hypergeometric.summable_norm_appellF2Term a b₁ b₂ c₁ c₂ hxy).mul_left B)
  rw [discreteAppellF2₂Term_eq_mul_appellF2Term, norm_mul]
  have h1 := hb (p.1 + p.2)
  gcongr

/-- Unified summability of `discreteAppellF2₂Term` on `‖x‖ + ‖y‖ < 1` when either `k = 0` or `t`
is a non-negative integer. -/
theorem summable_discreteAppellF2₂Term (a b₁ b₂ c₁ c₂ t : ℂ) (k : ℕ)
    (ht : k = 0 ∨ ∃ n : ℕ, t = n) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    Summable (discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k x y) :=
  (summable_norm_discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k ht hxy).of_norm

/-- The norm of the general term of `ℱ₂⁽²⁾` tends to zero along `Filter.cofinite` on
`‖x‖ + ‖y‖ < 1` when either `k = 0` or `t` is a non-negative integer. -/
theorem tendsto_cofinite_zero_norm_discreteAppellF2₂Term (a b₁ b₂ c₁ c₂ t : ℂ) (k : ℕ)
    (ht : k = 0 ∨ ∃ n : ℕ, t = n) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    Tendsto (fun p : ℕ × ℕ ↦ ‖discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k x y p‖)
      cofinite (nhds 0) :=
  (summable_norm_discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k ht hxy).tendsto_cofinite_zero

/-- The general term of `ℱ₂⁽²⁾` tends to zero along `Filter.cofinite` on `‖x‖ + ‖y‖ < 1` when
either `k = 0` or `t` is a non-negative integer. -/
theorem tendsto_cofinite_zero_discreteAppellF2₂Term (a b₁ b₂ c₁ c₂ t : ℂ) (k : ℕ)
    (ht : k = 0 ∨ ∃ n : ℕ, t = n) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    Tendsto (discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k x y) cofinite (nhds 0) :=
  (summable_discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k ht hxy).tendsto_cofinite_zero

/-! ### Section 2: Counterexamples for Non-Discrete Complex Parameters -/

private lemma ascPochhammer_eval_one_eq_factorial (m : ℕ) :
    (ascPochhammer ℂ m).eval 1 = (m.factorial : ℂ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

private lemma four_pow_le_factorial {m : ℕ} (hm : 9 ≤ m) : 4 ^ m ≤ m.factorial := by
  refine Nat.le_induction (by decide) (fun n hn ih ↦ ?_) m hm
  rw [pow_succ', Nat.factorial_succ]
  exact Nat.mul_le_mul (by omega) ih

private lemma discreteAppellF2₁Term_slice_neg_one (m : ℕ) :
    discreteAppellF2₁Term 1 1 1 1 1 (-1) 0 1 1 (1 / 4) (1 / 4) (m, 0) =
      (-1 : ℂ) ^ m * (m.factorial : ℂ) * (1 / 4 : ℂ) ^ m := by
  have hfac_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [discreteAppellF2₁Term_def]
  simp only [add_zero, mul_one, pow_zero, ascPochhammer_zero, eval_one, neg_neg,
    neg_zero, Nat.factorial_zero, Nat.cast_one, ascPochhammer_eval_one_eq_factorial]
  field_simp [hfac_ne]

private lemma not_summable_factorial_quarter :
    ¬ Summable (fun m : ℕ ↦ (-1 : ℂ) ^ m * (m.factorial : ℂ) * (1 / 4 : ℂ) ^ m) := by
  intro hslice
  have htend : Tendsto
      (fun m : ℕ ↦ ‖(-1 : ℂ) ^ m * (m.factorial : ℂ) * (1 / 4 : ℂ) ^ m‖) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hslice.tendsto_atTop_zero
  have hev : ∀ᶠ m : ℕ in atTop,
      ‖(-1 : ℂ) ^ m * (m.factorial : ℂ) * (1 / 4 : ℂ) ^ m‖ < 1 :=
    htend.eventually (gt_mem_nhds zero_lt_one)
  rw [eventually_atTop] at hev
  obtain ⟨M, hM⟩ := hev
  let m : ℕ := max M 9
  have hm_lt := hM m (le_max_left M 9)
  have hm_ge : 1 ≤ ‖(-1 : ℂ) ^ m * (m.factorial : ℂ) * (1 / 4 : ℂ) ^ m‖ := by
    have hsign : ‖(-1 : ℂ) ^ m‖ = 1 := by rw [norm_pow, norm_neg, norm_one, one_pow]
    rw [norm_mul, norm_mul, hsign, one_mul, Complex.norm_natCast, norm_pow, norm_div, norm_one,
      show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num, one_div_pow, mul_one_div]
    have h4 : ((4 ^ m : ℕ) : ℝ) ≤ (m.factorial : ℝ) :=
      Nat.cast_le.mpr (four_pow_le_factorial (le_max_right M 9))
    rw [Nat.cast_pow, Nat.cast_ofNat] at h4
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
    exact (one_le_div h4pos).mpr h4
  linarith

/-- When `t₁ = -1` and `k₁ = k₂ = 1`, the double series `discreteAppellF2₁Term` diverges at
`x = y = 1 / 4`, even though `‖x‖ + ‖y‖ = 1 / 2 < 1` and `c₁ = c₂ = 1` satisfy all standing
parameter assumptions. -/
theorem not_summable_discreteAppellF2₁Term_neg_one :
    ¬ Summable (discreteAppellF2₁Term 1 1 1 1 1 (-1) 0 1 1 (1 / 4) (1 / 4)) := by
  intro hf
  have hslice : Summable (fun m : ℕ ↦
      discreteAppellF2₁Term 1 1 1 1 1 (-1) 0 1 1 (1 / 4) (1 / 4) (m, 0)) :=
    hf.comp_injective fun m₁ m₂ h ↦ (Prod.mk.inj h).1
  simp_rw [discreteAppellF2₁Term_slice_neg_one] at hslice
  exact not_summable_factorial_quarter hslice

/-- Non-absolute summability of `discreteAppellF2₁Term` at `t₁ = -1`, `t₂ = 0`, `k₁ = k₂ = 1`,
and `x = y = 1 / 4`. -/
theorem not_summable_norm_discreteAppellF2₁Term_neg_one :
    ¬ Summable (fun p : ℕ × ℕ ↦
      ‖discreteAppellF2₁Term 1 1 1 1 1 (-1) 0 1 1 (1 / 4) (1 / 4) p‖) :=
  fun h ↦ not_summable_discreteAppellF2₁Term_neg_one h.of_norm

/-- Joint verification of the standing hypotheses (`(1 : ℂ).re ≠ -n`, `‖1 / 4‖ + ‖1 / 4‖ < 1`)
and divergence of `discreteAppellF2₁Term` when `t₁ = -1` and `k₁ = k₂ = 1`. -/
theorem counterexample_discreteAppellF2₁_convergence :
    (∀ n : ℕ, (1 : ℂ).re ≠ -(n : ℝ)) ∧
      ‖(1 / 4 : ℂ)‖ + ‖(1 / 4 : ℂ)‖ < 1 ∧
      ¬ Summable (discreteAppellF2₁Term 1 1 1 1 1 (-1) 0 1 1 (1 / 4) (1 / 4)) := by
  refine ⟨fun n ↦ ?_, ?_, not_summable_discreteAppellF2₁Term_neg_one⟩
  · simp only [Complex.one_re]
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  · norm_num

/-- When `t = -1` and `k = 1`, the double series `discreteAppellF2₂Term` diverges at
`x = y = 1 / 4`, even though `‖x‖ + ‖y‖ = 1 / 2 < 1` and `c₁ = c₂ = 1` satisfy all standing
parameter assumptions. -/
theorem not_summable_discreteAppellF2₂Term_neg_one :
    ¬ Summable (discreteAppellF2₂Term 1 1 1 1 1 (-1) 1 (1 / 4) (1 / 4)) := by
  intro hf
  have hslice : Summable (fun m : ℕ ↦
      discreteAppellF2₂Term 1 1 1 1 1 (-1) 1 (1 / 4) (1 / 4) (m, 0)) :=
    hf.comp_injective fun m₁ m₂ h ↦ (Prod.mk.inj h).1
  have heq : (fun m : ℕ ↦ discreteAppellF2₂Term 1 1 1 1 1 (-1) 1 (1 / 4) (1 / 4) (m, 0)) =
      fun m : ℕ ↦ (-1 : ℂ) ^ m * (m.factorial : ℂ) * (1 / 4 : ℂ) ^ m := by
    ext m
    rw [← discreteAppellF2₁Term_slice_neg_one]
    simp [discreteAppellF2₂Term_def, discreteAppellF2₁Term_def]
  rw [heq] at hslice
  exact not_summable_factorial_quarter hslice

/-- Non-absolute summability of `discreteAppellF2₂Term` at `t = -1`, `k = 1`, and
`x = y = 1 / 4`. -/
theorem not_summable_norm_discreteAppellF2₂Term_neg_one :
    ¬ Summable (fun p : ℕ × ℕ ↦
      ‖discreteAppellF2₂Term 1 1 1 1 1 (-1) 1 (1 / 4) (1 / 4) p‖) :=
  fun h ↦ not_summable_discreteAppellF2₂Term_neg_one h.of_norm

/-- Joint verification of the standing hypotheses (`(1 : ℂ).re ≠ -n`, `‖1 / 4‖ + ‖1 / 4‖ < 1`)
and divergence of `discreteAppellF2₂Term` when `t = -1` and `k = 1`. -/
theorem counterexample_discreteAppellF2₂_convergence :
    (∀ n : ℕ, (1 : ℂ).re ≠ -(n : ℝ)) ∧
      ‖(1 / 4 : ℂ)‖ + ‖(1 / 4 : ℂ)‖ < 1 ∧
      ¬ Summable (discreteAppellF2₂Term 1 1 1 1 1 (-1) 1 (1 / 4) (1 / 4)) :=
  ⟨counterexample_discreteAppellF2₁_convergence.1,
    counterexample_discreteAppellF2₁_convergence.2.1,
    not_summable_discreteAppellF2₂Term_neg_one⟩

/-! ### Section 3: Humbert Confluence Limits -/

private lemma tendsto_sum_finset {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℂ} {g : ι → ℂ} (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_prod_finset {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℂ} {g : ι → ℂ} (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (g i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (nhds (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma ascPochhammer_inv_mul_pow_eq_prod {ε : ℂ} (hε : ε ≠ 0) (n : ℕ) :
    (ascPochhammer ℂ n).eval (1 / ε) * ε ^ n =
      ∏ j ∈ Finset.range n, (1 + (j : ℂ) * ε) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, pow_succ, Finset.prod_range_succ]
    calc
      ((ascPochhammer ℂ n).eval (1 / ε) * (1 / ε + (n : ℂ))) * (ε ^ n * ε)
        = ((ascPochhammer ℂ n).eval (1 / ε) * ε ^ n) * ((1 / ε + (n : ℂ)) * ε) := by ring
      _ = (∏ j ∈ Finset.range n, (1 + (j : ℂ) * ε)) * (1 + (n : ℂ) * ε) := by
        rw [ih]
        congr 1
        field_simp [hε]

/-- Pochhammer confluence limit: `(1 / ε)_n * ε^n → 1` as `ε → 0` through nonzero complex
numbers. -/
theorem tendsto_ascPochhammer_inv_mul_pow (n : ℕ) :
    Tendsto (fun ε : ℂ ↦ (ascPochhammer ℂ n).eval (1 / ε) * ε ^ n)
      (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) (nhds 1) := by
  have hlim : Tendsto (fun ε : ℂ ↦ ∏ j ∈ Finset.range n, (1 + (j : ℂ) * ε))
      (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) (nhds (∏ _j ∈ Finset.range n, (1 : ℂ))) :=
    tendsto_prod_finset _ fun j _ ↦ by
      have hid : Tendsto (fun ε : ℂ ↦ ε) (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) (nhds 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hid)
  rw [Finset.prod_const_one] at hlim
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
  exact (ascPochhammer_inv_mul_pow_eq_prod (Set.mem_compl_singleton_iff.mp hε) n).symm

private lemma discreteAppellF2₁Term_confluence_psi1 (a b₁ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (x y ε : ℂ) (p : ℕ × ℕ) :
    discreteAppellF2₁Term a b₁ (1 / ε) c₁ c₂ t₁ t₂ k₁ k₂ x (ε * y) p =
      discreteHumbertPsi1₁Term a b₁ c₁ c₂ t₁ t₂ k₁ k₂ x y p *
        ((ascPochhammer ℂ p.2).eval (1 / ε) * ε ^ p.2) := by
  rw [discreteAppellF2₁Term_def, discreteHumbertPsi1₁Term_def, mul_pow]
  simp only [div_eq_mul_inv]
  ring

private lemma discreteAppellF2₁Term_confluence_psi2 (a c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (x y ε : ℂ) (p : ℕ × ℕ) :
    discreteAppellF2₁Term a (1 / ε) (1 / ε) c₁ c₂ t₁ t₂ k₁ k₂ (ε * x) (ε * y) p =
      discreteHumbertPsi2₁Term a c₁ c₂ t₁ t₂ k₁ k₂ x y p *
        ((ascPochhammer ℂ p.1).eval (1 / ε) * ε ^ p.1) *
        ((ascPochhammer ℂ p.2).eval (1 / ε) * ε ^ p.2) := by
  rw [discreteAppellF2₁Term_def, discreteHumbertPsi2₁Term_def, mul_pow, mul_pow]
  simp only [div_eq_mul_inv]
  ring

private lemma discreteAppellF2₂Term_confluence_psi1 (a b₁ c₁ c₂ t : ℂ) (k : ℕ)
    (x y ε : ℂ) (p : ℕ × ℕ) :
    discreteAppellF2₂Term a b₁ (1 / ε) c₁ c₂ t k x (ε * y) p =
      discreteHumbertPsi1₂Term a b₁ c₁ c₂ t k x y p *
        ((ascPochhammer ℂ p.2).eval (1 / ε) * ε ^ p.2) := by
  rw [discreteAppellF2₂Term_def, discreteHumbertPsi1₂Term_def, mul_pow]
  simp only [div_eq_mul_inv]
  ring

private lemma discreteAppellF2₂Term_confluence_psi2 (a c₁ c₂ t : ℂ) (k : ℕ)
    (x y ε : ℂ) (p : ℕ × ℕ) :
    discreteAppellF2₂Term a (1 / ε) (1 / ε) c₁ c₂ t k (ε * x) (ε * y) p =
      discreteHumbertPsi2₂Term a c₁ c₂ t k x y p *
        ((ascPochhammer ℂ p.1).eval (1 / ε) * ε ^ p.1) *
        ((ascPochhammer ℂ p.2).eval (1 / ε) * ε ^ p.2) := by
  rw [discreteAppellF2₂Term_def, discreteHumbertPsi2₂Term_def, mul_pow, mul_pow]
  simp only [div_eq_mul_inv]
  ring

/-- Confluence limit from the first discrete Appell function `ℱ₂⁽¹⁾` to the first discrete
Humbert function `ψ₁⁽¹⁾` for discrete parameters `t₁, t₂ : ℕ` and positive steps `1 ≤ k₁`,
`1 ≤ k₂`. -/
theorem tendsto_discreteAppellF2₁_discreteHumbertPsi1₁ (a b₁ c₁ c₂ : ℂ) (t₁ t₂ k₁ k₂ : ℕ)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    Tendsto
      (fun ε : ℂ ↦
        discreteAppellF2₁ a b₁ (1 / ε) c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ x (ε * y))
      (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ)
      (nhds (discreteHumbertPsi1₁ a b₁ c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ x y)) := by
  simp_rw [discreteAppellF2₁_eq_sum_range _ _ _ _ _ t₁ t₂ k₁ k₂ hk₁ hk₂,
    discreteHumbertPsi1₁_eq_sum_range _ _ _ _ t₁ t₂ k₁ k₂ hk₁ hk₂,
    discreteAppellF2₁Term_confluence_psi1]
  refine tendsto_sum_finset _ fun m _ ↦ tendsto_sum_finset _ fun n _ ↦ ?_
  simpa using tendsto_const_nhds.mul (tendsto_ascPochhammer_inv_mul_pow n)

/-- Confluence limit from `ℱ₂⁽¹⁾` to the first discrete Humbert function `ψ₂⁽¹⁾` for discrete
parameters `t₁, t₂ : ℕ` and positive steps `1 ≤ k₁`, `1 ≤ k₂`. -/
theorem tendsto_discreteAppellF2₁_discreteHumbertPsi2₁ (a c₁ c₂ : ℂ) (t₁ t₂ k₁ k₂ : ℕ)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    Tendsto
      (fun ε : ℂ ↦
        discreteAppellF2₁ a (1 / ε) (1 / ε) c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ (ε * x) (ε * y))
      (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ)
      (nhds (discreteHumbertPsi2₁ a c₁ c₂ (t₁ : ℂ) (t₂ : ℂ) k₁ k₂ x y)) := by
  simp_rw [discreteAppellF2₁_eq_sum_range _ _ _ _ _ t₁ t₂ k₁ k₂ hk₁ hk₂,
    discreteHumbertPsi2₁_eq_sum_range _ _ _ t₁ t₂ k₁ k₂ hk₁ hk₂,
    discreteAppellF2₁Term_confluence_psi2]
  refine tendsto_sum_finset _ fun m _ ↦ tendsto_sum_finset _ fun n _ ↦ ?_
  simpa using (tendsto_const_nhds.mul (tendsto_ascPochhammer_inv_mul_pow m)).mul
    (tendsto_ascPochhammer_inv_mul_pow n)

/-- Confluence limit from the second discrete Appell function `ℱ₂⁽²⁾` to the second discrete
Humbert function `ψ₁⁽²⁾` for discrete parameter `t : ℕ` and positive step `1 ≤ k`. -/
theorem tendsto_discreteAppellF2₂_discreteHumbertPsi1₂ (a b₁ c₁ c₂ : ℂ) (t k : ℕ)
    (hk : 1 ≤ k) (x y : ℂ) :
    Tendsto
      (fun ε : ℂ ↦ discreteAppellF2₂ a b₁ (1 / ε) c₁ c₂ (t : ℂ) k x (ε * y))
      (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ)
      (nhds (discreteHumbertPsi1₂ a b₁ c₁ c₂ (t : ℂ) k x y)) := by
  simp_rw [discreteAppellF2₂_eq_sum_range _ _ _ _ _ t k hk,
    discreteHumbertPsi1₂_eq_sum_range _ _ _ _ t k hk,
    discreteAppellF2₂Term_confluence_psi1]
  refine tendsto_sum_finset _ fun m _ ↦ tendsto_sum_finset _ fun n _ ↦ ?_
  simpa using tendsto_const_nhds.mul (tendsto_ascPochhammer_inv_mul_pow n)

/-- Confluence limit from `ℱ₂⁽²⁾` to the second discrete Humbert function `ψ₂⁽²⁾` for discrete
parameter `t : ℕ` and positive step `1 ≤ k`. -/
theorem tendsto_discreteAppellF2₂_discreteHumbertPsi2₂ (a c₁ c₂ : ℂ) (t k : ℕ)
    (hk : 1 ≤ k) (x y : ℂ) :
    Tendsto
      (fun ε : ℂ ↦ discreteAppellF2₂ a (1 / ε) (1 / ε) c₁ c₂ (t : ℂ) k (ε * x) (ε * y))
      (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ)
      (nhds (discreteHumbertPsi2₂ a c₁ c₂ (t : ℂ) k x y)) := by
  simp_rw [discreteAppellF2₂_eq_sum_range _ _ _ _ _ t k hk,
    discreteHumbertPsi2₂_eq_sum_range _ _ _ t k hk,
    discreteAppellF2₂Term_confluence_psi2]
  refine tendsto_sum_finset _ fun m _ ↦ tendsto_sum_finset _ fun n _ ↦ ?_
  simpa using (tendsto_const_nhds.mul (tendsto_ascPochhammer_inv_mul_pow m)).mul
    (tendsto_ascPochhammer_inv_mul_pow n)

private lemma tsum_prod_eq_sum_of_neg_nat {f : ℕ × ℕ → ℂ} (N : ℕ)
    (hsupp : ∀ p : ℕ × ℕ, N < p.1 + p.2 → f p = 0) :
    (∑' p : ℕ × ℕ, f p) =
      ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1), f (m, n) := by
  rw [tsum_eq_sum (s := Finset.range (N + 1) ×ˢ Finset.range (N + 1))]
  · exact Finset.sum_product (Finset.range (N + 1)) (Finset.range (N + 1)) f
  · intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, not_and_or, not_lt, not_lt] at hp
    exact hsupp p (by omega)

private lemma ascPochhammer_neg_natCast_eq_zero_of_lt {N k : ℕ} (hlt : N < k) :
    (ascPochhammer ℂ k).eval (-(N : ℂ)) = 0 := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hlt) with ⟨r, hr⟩
  rw [hr]
  exact ascPochhammer_eval_neg_natCast_of_lt (hr ▸ hlt)

/-- Polynomial-termination confluence limit from `ℱ₂⁽¹⁾` to `ψ₁⁽¹⁾` when `a = -(N : ℂ)`, valid
for arbitrary complex `t₁, t₂` and arbitrary steps `k₁, k₂ : ℕ`. -/
theorem tendsto_discreteAppellF2₁_discreteHumbertPsi1₁_of_neg_nat_a (N : ℕ)
    (b₁ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) :
    Tendsto
      (fun ε : ℂ ↦ discreteAppellF2₁ (-(N : ℂ)) b₁ (1 / ε) c₁ c₂ t₁ t₂ k₁ k₂ x (ε * y))
      (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ)
      (nhds (discreteHumbertPsi1₁ (-(N : ℂ)) b₁ c₁ c₂ t₁ t₂ k₁ k₂ x y)) := by
  have hpsi : discreteHumbertPsi1₁ (-(N : ℂ)) b₁ c₁ c₂ t₁ t₂ k₁ k₂ x y =
      ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
        discreteHumbertPsi1₁Term (-(N : ℂ)) b₁ c₁ c₂ t₁ t₂ k₁ k₂ x y (m, n) := by
    rw [discreteHumbertPsi1₁_def]
    refine tsum_prod_eq_sum_of_neg_nat N fun p hp ↦ ?_
    simp [discreteHumbertPsi1₁Term_def, ascPochhammer_neg_natCast_eq_zero_of_lt hp]
  rw [hpsi]
  simp_rw [discreteAppellF2₁_eq_sum_of_neg_nat_a, discreteAppellF2₁Term_confluence_psi1]
  refine tendsto_sum_finset _ fun m _ ↦ tendsto_sum_finset _ fun n _ ↦ ?_
  simpa using tendsto_const_nhds.mul (tendsto_ascPochhammer_inv_mul_pow n)

/-- Polynomial-termination confluence limit from `ℱ₂⁽¹⁾` to `ψ₂⁽¹⁾` when `a = -(N : ℂ)`, valid
for arbitrary complex `t₁, t₂` and arbitrary steps `k₁, k₂ : ℕ`. -/
theorem tendsto_discreteAppellF2₁_discreteHumbertPsi2₁_of_neg_nat_a (N : ℕ)
    (c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) :
    Tendsto
      (fun ε : ℂ ↦
        discreteAppellF2₁ (-(N : ℂ)) (1 / ε) (1 / ε) c₁ c₂ t₁ t₂ k₁ k₂ (ε * x) (ε * y))
      (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ)
      (nhds (discreteHumbertPsi2₁ (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x y)) := by
  have hpsi : discreteHumbertPsi2₁ (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x y =
      ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
        discreteHumbertPsi2₁Term (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x y (m, n) := by
    rw [discreteHumbertPsi2₁_def]
    refine tsum_prod_eq_sum_of_neg_nat N fun p hp ↦ ?_
    simp [discreteHumbertPsi2₁Term_def, ascPochhammer_neg_natCast_eq_zero_of_lt hp]
  rw [hpsi]
  simp_rw [discreteAppellF2₁_eq_sum_of_neg_nat_a, discreteAppellF2₁Term_confluence_psi2]
  refine tendsto_sum_finset _ fun m _ ↦ tendsto_sum_finset _ fun n _ ↦ ?_
  simpa using (tendsto_const_nhds.mul (tendsto_ascPochhammer_inv_mul_pow m)).mul
    (tendsto_ascPochhammer_inv_mul_pow n)

/-- Polynomial-termination confluence limit from `ℱ₂⁽²⁾` to `ψ₁⁽²⁾` when `a = -(N : ℂ)`, valid
for arbitrary complex `t` and arbitrary step `k : ℕ`. -/
theorem tendsto_discreteAppellF2₂_discreteHumbertPsi1₂_of_neg_nat_a (N : ℕ)
    (b₁ c₁ c₂ t : ℂ) (k : ℕ) (x y : ℂ) :
    Tendsto
      (fun ε : ℂ ↦ discreteAppellF2₂ (-(N : ℂ)) b₁ (1 / ε) c₁ c₂ t k x (ε * y))
      (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ)
      (nhds (discreteHumbertPsi1₂ (-(N : ℂ)) b₁ c₁ c₂ t k x y)) := by
  have hpsi : discreteHumbertPsi1₂ (-(N : ℂ)) b₁ c₁ c₂ t k x y =
      ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
        discreteHumbertPsi1₂Term (-(N : ℂ)) b₁ c₁ c₂ t k x y (m, n) := by
    rw [discreteHumbertPsi1₂_def]
    refine tsum_prod_eq_sum_of_neg_nat N fun p hp ↦ ?_
    simp [discreteHumbertPsi1₂Term_def, ascPochhammer_neg_natCast_eq_zero_of_lt hp]
  rw [hpsi]
  simp_rw [discreteAppellF2₂_eq_sum_of_neg_nat_a, discreteAppellF2₂Term_confluence_psi1]
  refine tendsto_sum_finset _ fun m _ ↦ tendsto_sum_finset _ fun n _ ↦ ?_
  simpa using tendsto_const_nhds.mul (tendsto_ascPochhammer_inv_mul_pow n)

/-- Polynomial-termination confluence limit from `ℱ₂⁽²⁾` to `ψ₂⁽²⁾` when `a = -(N : ℂ)`, valid
for arbitrary complex `t` and arbitrary step `k : ℕ`. -/
theorem tendsto_discreteAppellF2₂_discreteHumbertPsi2₂_of_neg_nat_a (N : ℕ)
    (c₁ c₂ t : ℂ) (k : ℕ) (x y : ℂ) :
    Tendsto
      (fun ε : ℂ ↦ discreteAppellF2₂ (-(N : ℂ)) (1 / ε) (1 / ε) c₁ c₂ t k (ε * x) (ε * y))
      (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ)
      (nhds (discreteHumbertPsi2₂ (-(N : ℂ)) c₁ c₂ t k x y)) := by
  have hpsi : discreteHumbertPsi2₂ (-(N : ℂ)) c₁ c₂ t k x y =
      ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
        discreteHumbertPsi2₂Term (-(N : ℂ)) c₁ c₂ t k x y (m, n) := by
    rw [discreteHumbertPsi2₂_def]
    refine tsum_prod_eq_sum_of_neg_nat N fun p hp ↦ ?_
    simp [discreteHumbertPsi2₂Term_def, ascPochhammer_neg_natCast_eq_zero_of_lt hp]
  rw [hpsi]
  simp_rw [discreteAppellF2₂_eq_sum_of_neg_nat_a, discreteAppellF2₂Term_confluence_psi2]
  refine tendsto_sum_finset _ fun m _ ↦ tendsto_sum_finset _ fun n _ ↦ ?_
  simpa using (tendsto_const_nhds.mul (tendsto_ascPochhammer_inv_mul_pow m)).mul
    (tendsto_ascPochhammer_inv_mul_pow n)

end Papers.arxiv_2401_06501

end
