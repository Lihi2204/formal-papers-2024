module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi Dwivedi, Vivek Sahai, "On the discrete
   analogues of Appell function $F_3$", arXiv:2401.07509, https://arxiv.org/abs/2401.07509.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07509.Foundations
public import Papers.arxiv_2401_07509.Operators

import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.MetricSpace.Basic

/-!
# Difference Equations and Humbert Limits for the First Discrete Appell Function `ℱ₃⁽¹⁾`

This module formalizes Section 2.1 (Theorem 2.1, eqs. (2.10)–(2.11))
and the Humbert degeneration limits of Section 2.2 (eqs. (2.25)–(2.26)) of Dwivedi and Sahai
(`arXiv:2401.07509`, 2024-01-15):

1. **Difference equations (Theorem 2.1)**: in the terminating discrete regime `t₁ = N₁ : ℕ`,
   `t₂ = N₂ : ℕ` with `k₁ ≥ 1, k₂ ≥ 1` and `c ∉ -ℕ`, `ℱ₃⁽¹⁾` satisfies the coupled system of
   difference equations
   `[Θ_{t₁} ((1/k₁) Θ_{t₁} + (1/k₂) Θ_{t₂} + c - 1) -`
   `k₁ (-1)^{k₁} (-t₁)_{k₁} x ρ_{t₁}^{k₁} ((1/k₁) Θ_{t₁} + a₁) ((1/k₁) Θ_{t₁} + b₁)] ℱ₃⁽¹⁾ = 0`
   and the symmetric equation in `(t₂, k₂, a₂, b₂, y)`.
2. **Humbert degeneration limits (eqs. (2.25)–(2.26))**:
   - `lim_{ε → 0} ℱ₃⁽¹⁾(a₁, a₂, b₁, 1/ε; c; t₁, t₂, k₁, k₂, x, ε y) =`
     `Ξ₁⁽¹⁾(a₁, a₂, b₁; c; t₁, t₂, k₁, k₂, x, y)`,
   - `lim_{ε → 0} ℱ₃⁽¹⁾(a₁, 1/ε, b₁, 1/ε; c; t₁, t₂, k₁, k₂, x, ε² y) =`
     `Ξ₂⁽¹⁾(a₁, b₁; c; t₁, t₂, k₁, k₂, x, y)`.

## Main declarations (in `namespace Papers.arxiv_2401_07509`)

* `thetaDiffOp_first_discreteF3First`, `thetaDiffOp_second_discreteF3First`: exact action of
  `Θ_{t₁}` and `Θ_{t₂}` on `ℱ₃⁽¹⁾` in the terminating discrete regime.
* `discreteF3First_difference_eq₁`, `discreteF3First_difference_eq₂`: Theorem 2.1 (eqs.
  `\label{1.15}` and `\label{1.16}`).
* `tendsto_discreteF3First_discreteXi1First`, `tendsto_discreteF3First_discreteXi2First`:
  Humbert degeneration limits (eqs. (2.25)–(2.26)).

## Source correspondence

* `main.tex` (`arXiv:2401.07509`, 2024-01-15):
  - Section 2.1, Theorem 2.1:
    `discreteF3First_difference_eq₁`, `discreteF3First_difference_eq₂`.
  - Section 2.2, eqs. (2.25)–(2.26): `tendsto_discreteF3First_discreteXi1First`,
    `tendsto_discreteF3First_discreteXi2First`.

## Formalization Notes

None (the terminating regime `t₁ = N₁ : ℕ, t₂ = N₂ : ℕ` reflects the Section 2 convergence
erratum documented in `Foundations.lean` and `README.md#formalization-notes`).
-/

public section

noncomputable section

open scoped Nat BigOperators Topology
open Filter Finset

namespace Papers.arxiv_2401_07509

/-! ### 1. Action of `Θ_{t₁}` and `Θ_{t₂}` on `ℱ₃⁽¹⁾` -/

/-- Helper: when `t₁ = (N₁ : ℂ)` with `N₁ ≥ 1` and `k₁ ≠ 0`, `t₁ - 1 = ((N₁ - 1 : ℕ) : ℂ)` still
lies in `ℕ`, and for `N₁ = 0` the factor `t₁ = 0` annihilates `Θ_{t₁}` directly. Thus `ℱ₃⁽¹⁾` at
both `t₁` and `t₁ - 1` is supported on `range (N₁ + 1) ×ˢ range (N₂ + 1)`. -/
theorem discreteF3First_eq_sum_sub_one_left
    (a₁ a₂ b₁ b₂ c : ℂ) (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (x y : ℂ)
    (hN₁ : 1 ≤ N₁) :
    discreteF3First a₁ a₂ b₁ b₂ c ((N₁ : ℂ) - 1) (N₂ : ℂ) k₁ k₂ x y =
      ∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1),
        discreteF3FirstTerm a₁ a₂ b₁ b₂ c ((N₁ : ℂ) - 1) (N₂ : ℂ) k₁ k₂ x y p := by
  have hcast : ((N₁ : ℂ) - 1) = ((N₁ - 1 : ℕ) : ℂ) := by
    rw [Nat.cast_sub hN₁, Nat.cast_one]
  rw [hcast, discreteF3First_eq_sum_of_nat _ _ _ _ _ (N₁ - 1) N₂ k₁ k₂ hk₁ hk₂]
  refine Finset.sum_subset (Finset.product_subset_product_left (Finset.range_mono (by omega))) ?_
  intro p _ hp
  exact discreteF3FirstTerm_eq_zero_of_nat_of_not_mem _ _ _ _ _ (N₁ - 1) N₂ k₁ k₂ hk₁ hk₂ x y hp

/-- Symmetric helper for shifting `t₂` by `-1`. -/
theorem discreteF3First_eq_sum_sub_one_right
    (a₁ a₂ b₁ b₂ c : ℂ) (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (x y : ℂ)
    (hN₂ : 1 ≤ N₂) :
    discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) ((N₂ : ℂ) - 1) k₁ k₂ x y =
      ∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1),
        discreteF3FirstTerm a₁ a₂ b₁ b₂ c (N₁ : ℂ) ((N₂ : ℂ) - 1) k₁ k₂ x y p := by
  have hcast : ((N₂ : ℂ) - 1) = ((N₂ - 1 : ℕ) : ℂ) := by
    rw [Nat.cast_sub hN₂, Nat.cast_one]
  rw [hcast, discreteF3First_eq_sum_of_nat _ _ _ _ _ N₁ (N₂ - 1) k₁ k₂ hk₁ hk₂]
  refine Finset.sum_subset (Finset.product_subset_product_right (Finset.range_mono (by omega))) ?_
  intro p _ hp
  exact discreteF3FirstTerm_eq_zero_of_nat_of_not_mem _ _ _ _ _ N₁ (N₂ - 1) k₁ k₂ hk₁ hk₂ x y hp

/-- Termwise action of `Θ_{t₁}` on `ℱ₃⁽¹⁾`: for `N₁, N₂ : ℕ` and `k₁, k₂ ≠ 0`,
`Θ_{t₁} ℱ₃⁽¹⁾ = ∑_{(m,n)} (m * k₁) * discreteF3FirstTerm ... (m, n)`. -/
theorem thetaDiffOp_first_discreteF3First
    (a₁ a₂ b₁ b₂ c : ℂ) (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (x y : ℂ) :
    thetaDiffOp (fun u ↦ discreteF3First a₁ a₂ b₁ b₂ c u (N₂ : ℂ) k₁ k₂ x y) (N₁ : ℂ) =
      ∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1),
        ((p.1 * k₁ : ℕ) : ℂ) *
          discreteF3FirstTerm a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y p := by
  by_cases hN₁ : N₁ = 0
  · subst hN₁; simp [thetaDiffOp_apply]
  · have hge1 : 1 ≤ N₁ := Nat.pos_of_ne_zero hN₁
    rw [thetaDiffOp_apply,
      discreteF3First_eq_sum_of_nat _ _ _ _ _ N₁ N₂ k₁ k₂ hk₁ hk₂,
      discreteF3First_eq_sum_sub_one_left _ _ _ _ _ N₁ N₂ k₁ k₂ hk₁ hk₂ x y hge1,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
    have hact := thetaDiffOp_neg_one_pow_poch (m * k₁) (N₁ : ℂ)
    rw [thetaDiffOp_apply] at hact
    simp only [discreteF3FirstTerm_def]
    calc
      (N₁ : ℂ) *
          (poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n * (-1 : ℂ) ^ (m * k₁) *
              poch (-(N₁ : ℂ)) (m * k₁) * (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
              (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n -
            poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n * (-1 : ℂ) ^ (m * k₁) *
              poch (-((N₁ : ℂ) - 1)) (m * k₁) * (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
              (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n)
          = poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n *
              ((N₁ : ℂ) * ((-1 : ℂ) ^ (m * k₁) * poch (-(N₁ : ℂ)) (m * k₁) -
                (-1 : ℂ) ^ (m * k₁) * poch (-((N₁ : ℂ) - 1)) (m * k₁))) *
              (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
              (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n := by ring
      _ = poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n *
              (((m * k₁ : ℕ) : ℂ) * ((-1 : ℂ) ^ (m * k₁) * poch (-(N₁ : ℂ)) (m * k₁))) *
              (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
              (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n := by rw [hact]
      _ = ((m * k₁ : ℕ) : ℂ) *
            (poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n * (-1 : ℂ) ^ (m * k₁) *
              poch (-(N₁ : ℂ)) (m * k₁) * (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
              (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n) := by ring

/-- Termwise action of `Θ_{t₂}` on `ℱ₃⁽¹⁾`: for `N₁, N₂ : ℕ` and `k₁, k₂ ≠ 0`,
`Θ_{t₂} ℱ₃⁽¹⁾ = ∑_{(m,n)} (n * k₂) * discreteF3FirstTerm ... (m, n)`. -/
theorem thetaDiffOp_second_discreteF3First
    (a₁ a₂ b₁ b₂ c : ℂ) (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (x y : ℂ) :
    thetaDiffOp (fun v ↦ discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) v k₁ k₂ x y) (N₂ : ℂ) =
      ∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1),
        ((p.2 * k₂ : ℕ) : ℂ) *
          discreteF3FirstTerm a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y p := by
  by_cases hN₂ : N₂ = 0
  · subst hN₂; simp [thetaDiffOp_apply]
  · have hge1 : 1 ≤ N₂ := Nat.pos_of_ne_zero hN₂
    rw [thetaDiffOp_apply,
      discreteF3First_eq_sum_of_nat _ _ _ _ _ N₁ N₂ k₁ k₂ hk₁ hk₂,
      discreteF3First_eq_sum_sub_one_right _ _ _ _ _ N₁ N₂ k₁ k₂ hk₁ hk₂ x y hge1,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
    have hact := thetaDiffOp_neg_one_pow_poch (n * k₂) (N₂ : ℂ)
    rw [thetaDiffOp_apply] at hact
    simp only [discreteF3FirstTerm_def]
    calc
      (N₂ : ℂ) *
          (poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n * (-1 : ℂ) ^ (m * k₁) *
              poch (-(N₁ : ℂ)) (m * k₁) * (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
              (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n -
            poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n * (-1 : ℂ) ^ (m * k₁) *
              poch (-(N₁ : ℂ)) (m * k₁) * (-1 : ℂ) ^ (n * k₂) * poch (-((N₂ : ℂ) - 1)) (n * k₂) /
              (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n)
          = poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n * (-1 : ℂ) ^ (m * k₁) *
              poch (-(N₁ : ℂ)) (m * k₁) *
              ((N₂ : ℂ) * ((-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) -
                (-1 : ℂ) ^ (n * k₂) * poch (-((N₂ : ℂ) - 1)) (n * k₂))) /
              (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n := by ring
      _ = poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n * (-1 : ℂ) ^ (m * k₁) *
              poch (-(N₁ : ℂ)) (m * k₁) *
              (((n * k₂ : ℕ) : ℂ) * ((-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂))) /
              (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n := by rw [hact]
      _ = ((n * k₂ : ℕ) : ℂ) *
            (poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n * (-1 : ℂ) ^ (m * k₁) *
              poch (-(N₁ : ℂ)) (m * k₁) * (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
              (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n) := by ring

/-- Helper: action of a polynomial in `((1/k₁) Θ_{t₁}, (1/k₂) Θ_{t₂})` on `ℱ₃⁽¹⁾` at `t₁ = N₁`,
`t₂ = N₂` when `k₁, k₂ ≠ 0`. Here we apply `Θ_{t₁}` twice. -/
theorem thetaDiffOp_first_sq_discreteF3First
    (a₁ a₂ b₁ b₂ c : ℂ) (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (x y : ℂ) :
    thetaDiffOp (fun u ↦ thetaDiffOp (fun w ↦ discreteF3First a₁ a₂ b₁ b₂ c w (N₂ : ℂ) k₁ k₂ x y) u)
        (N₁ : ℂ) =
      ∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1),
        (((p.1 * k₁ : ℕ) : ℂ) ^ 2) *
          discreteF3FirstTerm a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y p := by
  by_cases hN₁ : N₁ = 0
  · subst hN₁; simp [thetaDiffOp_apply]
  · have hge1 : 1 ≤ N₁ := Nat.pos_of_ne_zero hN₁
    have hcast : ((N₁ : ℂ) - 1) = ((N₁ - 1 : ℕ) : ℂ) := by rw [Nat.cast_sub hge1, Nat.cast_one]
    rw [thetaDiffOp_apply,
      thetaDiffOp_first_discreteF3First _ _ _ _ _ N₁ N₂ k₁ k₂ hk₁ hk₂,
      hcast, thetaDiffOp_first_discreteF3First _ _ _ _ _ (N₁ - 1) N₂ k₁ k₂ hk₁ hk₂]
    have hsub :
        (∑ p ∈ Finset.range ((N₁ - 1) + 1) ×ˢ Finset.range (N₂ + 1),
          ((p.1 * k₁ : ℕ) : ℂ) *
            discreteF3FirstTerm a₁ a₂ b₁ b₂ c ((N₁ - 1 : ℕ) : ℂ) (N₂ : ℂ) k₁ k₂ x y p) =
        ∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1),
          ((p.1 * k₁ : ℕ) : ℂ) *
            discreteF3FirstTerm a₁ a₂ b₁ b₂ c ((N₁ - 1 : ℕ) : ℂ) (N₂ : ℂ) k₁ k₂ x y p := by
      refine Finset.sum_subset
        (Finset.product_subset_product_left (Finset.range_mono (by omega))) ?_
      intro p _ hp
      simp [discreteF3FirstTerm_eq_zero_of_nat_of_not_mem _ _ _ _ _ (N₁ - 1) N₂ k₁ k₂
        hk₁ hk₂ x y hp]
    rw [hsub, ← hcast, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
    have hact := thetaDiffOp_neg_one_pow_poch (m * k₁) (N₁ : ℂ)
    rw [thetaDiffOp_apply] at hact
    simp only [discreteF3FirstTerm_def]
    calc
      (N₁ : ℂ) *
          (((m * k₁ : ℕ) : ℂ) *
              (poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n * (-1 : ℂ) ^ (m * k₁) *
                poch (-(N₁ : ℂ)) (m * k₁) * (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
                (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n) -
            ((m * k₁ : ℕ) : ℂ) *
              (poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n * (-1 : ℂ) ^ (m * k₁) *
                poch (-((N₁ : ℂ) - 1)) (m * k₁) * (-1 : ℂ) ^ (n * k₂) *
                poch (-(N₂ : ℂ)) (n * k₂) /
                (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n))
          = ((m * k₁ : ℕ) : ℂ) * poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n *
              ((N₁ : ℂ) * ((-1 : ℂ) ^ (m * k₁) * poch (-(N₁ : ℂ)) (m * k₁) -
                (-1 : ℂ) ^ (m * k₁) * poch (-((N₁ : ℂ) - 1)) (m * k₁))) *
              (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
              (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n := by ring
      _ = ((m * k₁ : ℕ) : ℂ) * poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n *
              (((m * k₁ : ℕ) : ℂ) * ((-1 : ℂ) ^ (m * k₁) * poch (-(N₁ : ℂ)) (m * k₁))) *
              (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
              (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n := by rw [hact]
      _ = (((m * k₁ : ℕ) : ℂ) ^ 2) *
            (poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n * (-1 : ℂ) ^ (m * k₁) *
              poch (-(N₁ : ℂ)) (m * k₁) * (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
              (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n) := by ring

/-- Mixed operator `Θ_{t₁} Θ_{t₂}` on `ℱ₃⁽¹⁾`. -/
theorem thetaDiffOp_first_second_discreteF3First
    (a₁ a₂ b₁ b₂ c : ℂ) (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (x y : ℂ) :
    thetaDiffOp (fun u ↦ thetaDiffOp (fun v ↦ discreteF3First a₁ a₂ b₁ b₂ c u v k₁ k₂ x y) (N₂ : ℂ))
        (N₁ : ℂ) =
      ∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1),
        ((p.1 * k₁ : ℕ) : ℂ) * ((p.2 * k₂ : ℕ) : ℂ) *
          discreteF3FirstTerm a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y p := by
  by_cases hN₁ : N₁ = 0
  · subst hN₁; simp [thetaDiffOp_apply]
  · have hge1 : 1 ≤ N₁ := Nat.pos_of_ne_zero hN₁
    have hcast : ((N₁ : ℂ) - 1) = ((N₁ - 1 : ℕ) : ℂ) := by rw [Nat.cast_sub hge1, Nat.cast_one]
    rw [thetaDiffOp_apply,
      thetaDiffOp_second_discreteF3First _ _ _ _ _ N₁ N₂ k₁ k₂ hk₁ hk₂,
      hcast, thetaDiffOp_second_discreteF3First _ _ _ _ _ (N₁ - 1) N₂ k₁ k₂ hk₁ hk₂]
    have hsub :
        (∑ p ∈ Finset.range ((N₁ - 1) + 1) ×ˢ Finset.range (N₂ + 1),
          ((p.2 * k₂ : ℕ) : ℂ) *
            discreteF3FirstTerm a₁ a₂ b₁ b₂ c ((N₁ - 1 : ℕ) : ℂ) (N₂ : ℂ) k₁ k₂ x y p) =
        ∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1),
          ((p.2 * k₂ : ℕ) : ℂ) *
            discreteF3FirstTerm a₁ a₂ b₁ b₂ c ((N₁ - 1 : ℕ) : ℂ) (N₂ : ℂ) k₁ k₂ x y p := by
      refine Finset.sum_subset
        (Finset.product_subset_product_left (Finset.range_mono (by omega))) ?_
      intro p _ hp
      simp [discreteF3FirstTerm_eq_zero_of_nat_of_not_mem _ _ _ _ _ (N₁ - 1) N₂ k₁ k₂
        hk₁ hk₂ x y hp]
    rw [hsub, ← hcast, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
    have hact := thetaDiffOp_neg_one_pow_poch (m * k₁) (N₁ : ℂ)
    rw [thetaDiffOp_apply] at hact
    simp only [discreteF3FirstTerm_def]
    calc
      (N₁ : ℂ) *
          (((n * k₂ : ℕ) : ℂ) *
              (poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n * (-1 : ℂ) ^ (m * k₁) *
                poch (-(N₁ : ℂ)) (m * k₁) * (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
                (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n) -
            ((n * k₂ : ℕ) : ℂ) *
              (poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n * (-1 : ℂ) ^ (m * k₁) *
                poch (-((N₁ : ℂ) - 1)) (m * k₁) * (-1 : ℂ) ^ (n * k₂) *
                poch (-(N₂ : ℂ)) (n * k₂) /
                (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n))
          = ((n * k₂ : ℕ) : ℂ) * poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n *
              ((N₁ : ℂ) * ((-1 : ℂ) ^ (m * k₁) * poch (-(N₁ : ℂ)) (m * k₁) -
                (-1 : ℂ) ^ (m * k₁) * poch (-((N₁ : ℂ) - 1)) (m * k₁))) *
              (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
              (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n := by ring
      _ = ((n * k₂ : ℕ) : ℂ) * poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n *
              (((m * k₁ : ℕ) : ℂ) * ((-1 : ℂ) ^ (m * k₁) * poch (-(N₁ : ℂ)) (m * k₁))) *
              (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
              (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n := by rw [hact]
      _ = ((m * k₁ : ℕ) : ℂ) * ((n * k₂ : ℕ) : ℂ) *
            (poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n * (-1 : ℂ) ^ (m * k₁) *
              poch (-(N₁ : ℂ)) (m * k₁) * (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
              (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n) := by ring

/-- Symmetry of `ℱ₃⁽¹⁾` under swapping `(a₁, b₁, t₁, k₁, x) ↔ (a₂, b₂, t₂, k₂, y)`. -/
theorem discreteF3First_swap
    (a₁ a₂ b₁ b₂ c t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) :
    discreteF3First a₁ a₂ b₁ b₂ c t₁ t₂ k₁ k₂ x y =
      discreteF3First a₂ a₁ b₂ b₁ c t₂ t₁ k₂ k₁ y x := by
  rw [discreteF3First_def, discreteF3First_def]
  refine (Equiv.prodComm ℕ ℕ).tsum_eq (fun p ↦ discreteF3FirstTerm a₁ a₂ b₁ b₂ c t₁ t₂ k₁ k₂ x y p)
    |>.symm.trans (tsum_congr fun ⟨n, m⟩ ↦ ?_)
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, discreteF3FirstTerm_def, Nat.add_comm]
  ring

/-! ### 2. Difference Equations for `ℱ₃⁽¹⁾` -/

/-- First difference equation for `ℱ₃⁽¹⁾`:
for `c ∉ -ℕ`, `k₁, k₂ ≠ 0`, and terminating discrete parameters `t₁ = N₁ : ℕ`, `t₂ = N₂ : ℕ`,
`ℱ₃⁽¹⁾` satisfies
`[Θ_{t₁} ((1/k₁) Θ_{t₁} + (1/k₂) Θ_{t₂} + c - 1) -`
`k₁ (-1)^{k₁} (-t₁)_{k₁} x ρ_{t₁}^{k₁} ((1/k₁) Θ_{t₁} + a₁) ((1/k₁) Θ_{t₁} + b₁)] ℱ₃⁽¹⁾ = 0`. -/
theorem discreteF3First_difference_eq₁
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c)
    (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    let F : ℂ → ℂ → ℂ := fun u v ↦ discreteF3First a₁ a₂ b₁ b₂ c u v k₁ k₂ x y
    let L₁ : ℂ → ℂ := fun u ↦
      (1 / (k₁ : ℂ)) * thetaDiffOp (fun w ↦ F w (N₂ : ℂ)) u +
      (1 / (k₂ : ℂ)) * thetaDiffOp (fun v ↦ F u v) (N₂ : ℂ) +
      (c - 1) * F u (N₂ : ℂ)
    let R₁ : ℂ → ℂ := fun u ↦
      (1 / (k₁ : ℂ)) * thetaDiffOp (fun w ↦ F w (N₂ : ℂ)) u + b₁ * F u (N₂ : ℂ)
    let R₂ : ℂ → ℂ := fun u ↦
      (1 / (k₁ : ℂ)) * thetaDiffOp R₁ u + a₁ * R₁ u
    thetaDiffOp L₁ (N₁ : ℂ) -
      (k₁ : ℂ) * (-1 : ℂ) ^ k₁ * poch (-(N₁ : ℂ)) k₁ * x * (rhoOp^[k₁] R₂) (N₁ : ℂ) = 0 := by
  intro F L₁ R₁ R₂
  have hk₁C : (k₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk₁
  have hk₂C : (k₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk₂
  -- Expand `thetaDiffOp L₁ N₁` into a finite sum over `range (N₁ + 1) ×ˢ range (N₂ + 1)`
  have hLHS : thetaDiffOp L₁ (N₁ : ℂ) =
      ∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1),
        ((p.1 : ℂ) * (k₁ : ℂ) * (c + (p.1 : ℂ) + (p.2 : ℂ) - 1)) *
          discreteF3FirstTerm a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y p := by
    have hlin : thetaDiffOp L₁ (N₁ : ℂ) =
        (1 / (k₁ : ℂ)) * thetaDiffOp (fun u ↦ thetaDiffOp (fun w ↦ F w (N₂ : ℂ)) u) (N₁ : ℂ) +
        (1 / (k₂ : ℂ)) * thetaDiffOp (fun u ↦ thetaDiffOp (fun v ↦ F u v) (N₂ : ℂ)) (N₁ : ℂ) +
        (c - 1) * thetaDiffOp (fun u ↦ F u (N₂ : ℂ)) (N₁ : ℂ) := by
      simp only [L₁, thetaDiffOp_apply]
      ring
    rw [hlin,
      thetaDiffOp_first_sq_discreteF3First _ _ _ _ _ N₁ N₂ k₁ k₂ hk₁ hk₂,
      thetaDiffOp_first_second_discreteF3First _ _ _ _ _ N₁ N₂ k₁ k₂ hk₁ hk₂,
      thetaDiffOp_first_discreteF3First _ _ _ _ _ N₁ N₂ k₁ k₂ hk₁ hk₂,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
    push_cast
    field_simp [hk₁C, hk₂C]
    ring
  -- Now compare with the RHS: if `N₁ < k₁`, then `poch (-N₁) k₁ = 0` AND every `m ≥ 1` term on LHS
  -- has `N₁ < m * k₁`, hence also vanishes!
  by_cases hNk : N₁ < k₁
  · have hpoch0 : poch (-(N₁ : ℂ)) k₁ = 0 := poch_neg_nat_eq_zero_of_lt hNk
    rw [hpoch0, mul_zero, zero_mul, zero_mul, sub_zero, hLHS]
    refine Finset.sum_eq_zero fun ⟨m, n⟩ _ ↦ ?_
    cases m with
    | zero => simp
    | succ m =>
      have hlt : N₁ < (m + 1) * k₁ := by nlinarith
      simp [discreteF3FirstTerm_def, poch_neg_nat_mul_eq_zero hlt]
  · push Not at hNk
    set M₁ : ℕ := N₁ - k₁
    have hM₁_cast : (N₁ : ℂ) - (k₁ : ℂ) = (M₁ : ℂ) := by
      rw [Nat.cast_sub hNk]
    -- Evaluate `R₂ M₁` via `thetaDiffOp_first_discreteF3First` and
    -- `thetaDiffOp_first_sq_discreteF3First`
    have hR₂ : (rhoOp^[k₁] R₂) (N₁ : ℂ) =
        ∑ p ∈ Finset.range (M₁ + 1) ×ˢ Finset.range (N₂ + 1),
          (a₁ + (p.1 : ℂ)) * (b₁ + (p.1 : ℂ)) *
            discreteF3FirstTerm a₁ a₂ b₁ b₂ c (M₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y p := by
      rw [rhoOp_iter, hM₁_cast]
      have hlinR : R₂ (M₁ : ℂ) =
          (1 / (k₁ : ℂ) ^ 2) * thetaDiffOp (fun u ↦ thetaDiffOp (fun w ↦ F w (N₂ : ℂ)) u) (M₁ : ℂ) +
          ((a₁ + b₁) / (k₁ : ℂ)) * thetaDiffOp (fun u ↦ F u (N₂ : ℂ)) (M₁ : ℂ) +
          (a₁ * b₁) * F (M₁ : ℂ) (N₂ : ℂ) := by
        simp only [R₂, R₁, thetaDiffOp_apply]
        ring
      rw [hlinR]
      dsimp only [F]
      rw [thetaDiffOp_first_sq_discreteF3First _ _ _ _ _ M₁ N₂ k₁ k₂ hk₁ hk₂,
        thetaDiffOp_first_discreteF3First _ _ _ _ _ M₁ N₂ k₁ k₂ hk₁ hk₂,
        discreteF3First_eq_sum_of_nat _ _ _ _ _ M₁ N₂ k₁ k₂ hk₁ hk₂,
        Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
      push_cast
      field_simp [hk₁C]
      ring
    -- Enlarge RHS sum range from `M₁ + 1` to `N₁` (or split LHS sum at `m = 0` and shift `m + 1`)
    rw [hLHS, hR₂, Finset.mul_sum, sub_eq_zero]
    rw [Finset.sum_product, Finset.sum_product]
    -- Split `range (N₁ + 1)` at `0` using `Finset.sum_range_succ'`
    rw [Finset.sum_range_succ']
    have hzero_row : ∑ n ∈ Finset.range (N₂ + 1),
        ((((0, n).1 : ℕ) : ℂ) * (k₁ : ℂ) *
          (c + (((0, n).1 : ℕ) : ℂ) + (((0, n).2 : ℕ) : ℂ) - 1)) *
          discreteF3FirstTerm a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y (0, n) = 0 := by
      simp
    rw [hzero_row, add_zero]
    -- Truncate LHS outer sum from `N₁` to `M₁ + 1`
    have hM₁_le : M₁ + 1 ≤ N₁ := by
      have hk1 : 1 ≤ k₁ := Nat.pos_of_ne_zero hk₁
      omega
    have hLHS_trunc :
        (∑ m ∈ Finset.range N₁, ∑ n ∈ Finset.range (N₂ + 1),
          ((((m + 1, n).1 : ℕ) : ℂ) * (k₁ : ℂ) *
            (c + (((m + 1, n).1 : ℕ) : ℂ) + (((m + 1, n).2 : ℕ) : ℂ) - 1)) *
            discreteF3FirstTerm a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y (m + 1, n)) =
        ∑ m ∈ Finset.range (M₁ + 1), ∑ n ∈ Finset.range (N₂ + 1),
          (((m + 1 : ℕ) : ℂ) * (k₁ : ℂ) * (c + ((m + 1 : ℕ) : ℂ) + (n : ℂ) - 1)) *
            discreteF3FirstTerm a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y (m + 1, n) := by
      symm
      refine Finset.sum_subset (Finset.range_mono hM₁_le) fun m _ hm ↦ ?_
      simp only [Finset.mem_range, not_lt] at hm
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      have hlt : N₁ < (m + 1) * k₁ := by
        have hk1 : 1 ≤ k₁ := Nat.pos_of_ne_zero hk₁
        have hM1 : M₁ + k₁ = N₁ := Nat.sub_add_cancel hNk
        nlinarith
      simp [discreteF3FirstTerm_def, poch_neg_nat_mul_eq_zero hlt]
    rw [hLHS_trunc]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    -- Termwise identity for `(m + 1, n)` vs `(m, n)` at `M₁ = N₁ - k₁`
    simp only [discreteF3FirstTerm_def]
    have hpoch_a₁ : poch a₁ (m + 1) = poch a₁ m * (a₁ + m) := poch_succ_right a₁ m
    have hpoch_b₁ : poch b₁ (m + 1) = poch b₁ m * (b₁ + m) := poch_succ_right b₁ m
    have hpoch_c : poch c (m + 1 + n) = poch c (m + n) * (c + ((m + n : ℕ) : ℂ)) := by
      rw [show m + 1 + n = (m + n) + 1 by omega, poch_succ_right]
    have hpoch_t₁ : poch (-(N₁ : ℂ)) ((m + 1) * k₁) =
        poch (-(N₁ : ℂ)) k₁ * poch (-(M₁ : ℂ)) (m * k₁) := by
      rw [show (m + 1) * k₁ = k₁ + m * k₁ by ring, poch_add]
      congr 2
      rw [← hM₁_cast]
      ring
    have hpow_neg : (-1 : ℂ) ^ ((m + 1) * k₁) = (-1 : ℂ) ^ k₁ * (-1 : ℂ) ^ (m * k₁) := by
      rw [show (m + 1) * k₁ = k₁ + m * k₁ by ring, pow_add]
    have hfac : (((m + 1)! : ℕ) : ℂ) = ((m + 1 : ℕ) : ℂ) * (m ! : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hpow_x : x ^ (m + 1) = x * x ^ m := by rw [pow_succ']
    have hc_ne : c + ((m + n : ℕ) : ℂ) ≠ 0 := hc (m + n)
    have hpc_ne : poch c (m + n) ≠ 0 := hc.poch_ne_zero (m + n)
    have hm1_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hmfac_ne : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hnfac_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hcmn_eq : c + ((m + 1 : ℕ) : ℂ) + (n : ℂ) - 1 = c + ((m + n : ℕ) : ℂ) := by
      push_cast; ring
    rw [hpoch_a₁, hpoch_b₁, hpoch_c, hpoch_t₁, hpow_neg, hfac, hpow_x, hcmn_eq]
    have hdiv_step : ((m + 1 : ℕ) : ℂ) * (k₁ : ℂ) * (c + ((m + n : ℕ) : ℂ)) *
        (poch a₁ m * (a₁ + ↑m) * poch a₂ n * (poch b₁ m * (b₁ + ↑m)) * poch b₂ n *
          ((-1 : ℂ) ^ k₁ * (-1 : ℂ) ^ (m * k₁)) *
          (poch (-(N₁ : ℂ)) k₁ * poch (-(M₁ : ℂ)) (m * k₁)) * (-1 : ℂ) ^ (n * k₂) *
          poch (-(N₂ : ℂ)) (n * k₂) /
          (poch c (m + n) * (c + ((m + n : ℕ) : ℂ)) * (((m + 1 : ℕ) : ℂ) * (m ! : ℂ)) *
            (n ! : ℂ)) * (x * x ^ m) * y ^ n) =
        (k₁ : ℂ) * (-1 : ℂ) ^ k₁ * poch (-(N₁ : ℂ)) k₁ * x * ((a₁ + ↑m) * (b₁ + ↑m) *
          (poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n * (-1 : ℂ) ^ (m * k₁) *
            poch (-(M₁ : ℂ)) (m * k₁) * (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
            (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n)) := by
      set P := poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n * (-1 : ℂ) ^ (m * k₁) *
        poch (-(M₁ : ℂ)) (m * k₁) * (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) *
        x ^ m * y ^ n
      set Q := poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)
      have hQ : Q ≠ 0 := mul_ne_zero (mul_ne_zero hpc_ne hmfac_ne) hnfac_ne
      calc
        ((m + 1 : ℕ) : ℂ) * (k₁ : ℂ) * (c + ((m + n : ℕ) : ℂ)) *
            (poch a₁ m * (a₁ + ↑m) * poch a₂ n * (poch b₁ m * (b₁ + ↑m)) * poch b₂ n *
              ((-1 : ℂ) ^ k₁ * (-1 : ℂ) ^ (m * k₁)) *
              (poch (-(N₁ : ℂ)) k₁ * poch (-(M₁ : ℂ)) (m * k₁)) * (-1 : ℂ) ^ (n * k₂) *
              poch (-(N₂ : ℂ)) (n * k₂) /
              (poch c (m + n) * (c + ((m + n : ℕ) : ℂ)) * (((m + 1 : ℕ) : ℂ) * (m ! : ℂ)) *
                (n ! : ℂ)) * (x * x ^ m) * y ^ n)
            = ((m + 1 : ℕ) : ℂ) * (k₁ : ℂ) * (c + ((m + n : ℕ) : ℂ)) *
                (((a₁ + ↑m) * (b₁ + ↑m) * (-1 : ℂ) ^ k₁ * poch (-(N₁ : ℂ)) k₁ * x * P) /
                  (Q * (c + ((m + n : ℕ) : ℂ)) * ((m + 1 : ℕ) : ℂ))) := by
              simp only [P, Q]; ring
        _ = (k₁ : ℂ) * (-1 : ℂ) ^ k₁ * poch (-(N₁ : ℂ)) k₁ * x *
              ((a₁ + ↑m) * (b₁ + ↑m) * (P / Q)) := by
              field_simp [hc_ne, hm1_ne, hQ]
        _ = _ := by
              simp only [P, Q]; ring
    exact hdiv_step

/-- Symmetric second difference equation for `ℱ₃⁽¹⁾` in `(t₂, k₂, a₂, b₂, y)` when `c ∉ -ℕ`,
`k₁, k₂ ≠ 0`, and `t₁ = N₁ : ℕ`, `t₂ = N₂ : ℕ`. -/
theorem discreteF3First_difference_eq₂
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c)
    (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    let F : ℂ → ℂ → ℂ := fun u v ↦ discreteF3First a₁ a₂ b₁ b₂ c u v k₁ k₂ x y
    let L₂ : ℂ → ℂ := fun v ↦
      (1 / (k₁ : ℂ)) * thetaDiffOp (fun u ↦ F u v) (N₁ : ℂ) +
      (1 / (k₂ : ℂ)) * thetaDiffOp (fun w ↦ F (N₁ : ℂ) w) v +
      (c - 1) * F (N₁ : ℂ) v
    let R₁ : ℂ → ℂ := fun v ↦
      (1 / (k₂ : ℂ)) * thetaDiffOp (fun w ↦ F (N₁ : ℂ) w) v + b₂ * F (N₁ : ℂ) v
    let R₂ : ℂ → ℂ := fun v ↦
      (1 / (k₂ : ℂ)) * thetaDiffOp R₁ v + a₂ * R₁ v
    thetaDiffOp L₂ (N₂ : ℂ) -
      (k₂ : ℂ) * (-1 : ℂ) ^ k₂ * poch (-(N₂ : ℂ)) k₂ * y * (rhoOp^[k₂] R₂) (N₂ : ℂ) = 0 := by
  have h1 := discreteF3First_difference_eq₁ (a₁ := a₂) (a₂ := a₁) (b₁ := b₂) (b₂ := b₁)
    (c := c) (x := y) (y := x) hc N₂ N₁ k₂ k₁ hk₂ hk₁
  have hswap : ∀ u v : ℂ, discreteF3First a₁ a₂ b₁ b₂ c u v k₁ k₂ x y =
      discreteF3First a₂ a₁ b₂ b₁ c v u k₂ k₁ y x :=
    fun u v ↦ discreteF3First_swap a₁ a₂ b₁ b₂ c u v k₁ k₂ x y
  dsimp only at h1 ⊢
  simp_rw [hswap]
  simpa only [add_comm ((1 / (k₁ : ℂ)) * _)] using h1

/-! ### 3. Discrete Humbert Degeneration Limits (eqs. (2.25)–(2.26)) -/

/-- Helper limit: `ε^n * (1/ε)_n → 1` as `ε → 0` in `𝓝[≠] 0`. -/
theorem tendsto_pow_mul_poch_inv (n : ℕ) :
    Tendsto (fun ε : ℂ ↦ ε ^ n * poch ε⁻¹ n) (𝓝[≠] (0 : ℂ)) (𝓝 (1 : ℂ)) := by
  have hfn : ∀ᶠ ε : ℂ in 𝓝[≠] (0 : ℂ),
      ε ^ n * poch ε⁻¹ n = ∏ j ∈ Finset.range n, (1 + (j : ℂ) * ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
    rw [poch_eq_prod_range, show ε ^ n = ∏ _j ∈ Finset.range n, ε by simp,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    field_simp [hε]
  rw [tendsto_congr' hfn]
  have hcont : Continuous fun ε : ℂ ↦ ∏ j ∈ Finset.range n, (1 + (j : ℂ) * ε) := by fun_prop
  simpa using (hcont.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds

/-- Discrete Humbert degeneration limit in the terminating regime `t₁ = N₁ : ℕ`, `t₂ = N₂ : ℕ`,
`k₁, k₂ ≠ 0`:
`lim_{ε → 0} ℱ₃⁽¹⁾(a₁, a₂, b₁, 1/ε; c; N₁, N₂, k₁, k₂, x, ε y) =`
`Ξ₁⁽¹⁾(a₁, a₂, b₁; c; N₁, N₂, k₁, k₂, x, y)`. -/
theorem tendsto_discreteF3First_discreteXi1First
    (a₁ a₂ b₁ c : ℂ) (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (x y : ℂ) :
    Tendsto
      (fun ε : ℂ ↦ discreteF3First a₁ a₂ b₁ ε⁻¹ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x (ε * y))
      (𝓝[≠] (0 : ℂ))
      (𝓝 (discreteXi1First a₁ a₂ b₁ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y)) := by
  simp_rw [discreteF3First_eq_sum_of_nat _ _ _ _ _ N₁ N₂ k₁ k₂ hk₁ hk₂,
    discreteXi1First_eq_sum_of_nat _ _ _ _ N₁ N₂ k₁ k₂ hk₁ hk₂]
  refine tendsto_finsetSum _ fun ⟨m, n⟩ _ ↦ ?_
  have hterm : ∀ ε : ℂ,
      discreteF3FirstTerm a₁ a₂ b₁ ε⁻¹ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x (ε * y) (m, n) =
        (ε ^ n * poch ε⁻¹ n) *
          discreteXi1FirstTerm a₁ a₂ b₁ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y (m, n) := by
    intro ε
    simp only [discreteF3FirstTerm_def, discreteXi1FirstTerm_def, mul_pow]
    ring
  simp_rw [hterm]
  simpa using (tendsto_pow_mul_poch_inv n).mul_const
    (discreteXi1FirstTerm a₁ a₂ b₁ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y (m, n))

/-- Discrete Humbert degeneration limit in the terminating regime `t₁ = N₁ : ℕ`, `t₂ = N₂ : ℕ`,
`k₁, k₂ ≠ 0`:
`lim_{ε → 0} ℱ₃⁽¹⁾(a₁, 1/ε, b₁, 1/ε; c; N₁, N₂, k₁, k₂, x, ε² y) =`
`Ξ₂⁽¹⁾(a₁, b₁; c; N₁, N₂, k₁, k₂, x, y)`. -/
theorem tendsto_discreteF3First_discreteXi2First
    (a₁ b₁ c : ℂ) (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (x y : ℂ) :
    Tendsto
      (fun ε : ℂ ↦ discreteF3First a₁ ε⁻¹ b₁ ε⁻¹ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x (ε ^ 2 * y))
      (𝓝[≠] (0 : ℂ))
      (𝓝 (discreteXi2First a₁ b₁ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y)) := by
  simp_rw [discreteF3First_eq_sum_of_nat _ _ _ _ _ N₁ N₂ k₁ k₂ hk₁ hk₂,
    discreteXi2First_eq_sum_of_nat _ _ _ N₁ N₂ k₁ k₂ hk₁ hk₂]
  refine tendsto_finsetSum _ fun ⟨m, n⟩ _ ↦ ?_
  have hterm : ∀ ε : ℂ,
      discreteF3FirstTerm a₁ ε⁻¹ b₁ ε⁻¹ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x (ε ^ 2 * y) (m, n) =
        ((ε ^ n * poch ε⁻¹ n) * (ε ^ n * poch ε⁻¹ n)) *
          discreteXi2FirstTerm a₁ b₁ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y (m, n) := by
    intro ε
    simp only [discreteF3FirstTerm_def, discreteXi2FirstTerm_def, mul_pow, pow_two]
    ring
  simp_rw [hterm]
  have hsq : Tendsto (fun ε : ℂ ↦ (ε ^ n * poch ε⁻¹ n) * (ε ^ n * poch ε⁻¹ n))
      (𝓝[≠] (0 : ℂ)) (𝓝 (1 * 1)) :=
    (tendsto_pow_mul_poch_inv n).mul (tendsto_pow_mul_poch_inv n)
  simpa using hsq.mul_const
    (discreteXi2FirstTerm a₁ b₁ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y (m, n))

end Papers.arxiv_2401_07509
