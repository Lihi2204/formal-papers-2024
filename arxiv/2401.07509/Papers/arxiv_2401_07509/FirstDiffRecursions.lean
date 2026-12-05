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
public import Papers.arxiv_2401_07509.FirstRecursions

/-!
# Differential Recursion Relations for `ℱ₃⁽¹⁾`

This module formalizes the 10 first-order differential relations and all 45 second-order
differential recursion relations for the first discrete Appell function `ℱ₃⁽¹⁾` in Section 5 of
Dwivedi and Sahai (`arXiv:2401.07509`, 2024-01-15, `main.tex`,
lines 491–554), proved in the terminating discrete regime (`t₁ = N₁ : ℕ`, `t₂ = N₂ : ℕ`,
`k₁, k₂ ≠ 0`) under standard Lean axioms.

## Main declarations (in `namespace Papers.arxiv_2401_07509`)

* `discreteF3First_euler_a1_add_one` through `discreteF3First_euler_c_add_one`: the 10 first-order
  Euler differential relations for `θ = x ∂_x` and `φ = y ∂_y`.
* `discreteF3First_euler_rec01` through `discreteF3First_euler_rec45`: all 45 second-order
  differential recursion relations obtained by pairwise elimination.

## Source correspondence

* `main.tex` (`arXiv:2401.07509`, 2024-01-15):
  - Section 5, lines 492–501 (eqs. (5.10)–(5.19)): `discreteF3First_euler_a1_add_one`,
    `discreteF3First_euler_a1_sub_one`, `discreteF3First_euler_a2_add_one`,
    `discreteF3First_euler_a2_sub_one`, `discreteF3First_euler_b1_add_one`,
    `discreteF3First_euler_b1_sub_one`, `discreteF3First_euler_b2_add_one`,
    `discreteF3First_euler_b2_sub_one`, `discreteF3First_euler_c_sub_one`,
    `discreteF3First_euler_c_add_one`.
  - Section 5, lines 510–554 (eqs. (5.21)–(5.65)): `discreteF3First_euler_rec01` through
    `discreteF3First_euler_rec45` (in exact source line order, one theorem per equation).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Nat BigOperators
open Finset

namespace Papers.arxiv_2401_07509

/-! ### 1. Polynomial Coefficient Helper for `ℱ₃⁽¹⁾` -/

private def f3Coeff (a₁ a₂ b₁ b₂ c : ℂ) (N₁ N₂ k₁ k₂ : ℕ) (p : ℕ × ℕ) : ℂ :=
  poch a₁ p.1 * poch a₂ p.2 * poch b₁ p.1 * poch b₂ p.2 *
      (-1 : ℂ) ^ (p.1 * k₁) * poch (-(N₁ : ℂ)) (p.1 * k₁) *
      (-1 : ℂ) ^ (p.2 * k₂) * poch (-(N₂ : ℂ)) (p.2 * k₂) /
    (poch c (p.1 + p.2) * (p.1 ! : ℂ) * (p.2 ! : ℂ))

private lemma discreteF3First_eq_bivariate_sum
    {a₁ a₂ b₁ b₂ c : ℂ} (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (u v : ℂ) :
    discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v =
      ∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1),
        f3Coeff a₁ a₂ b₁ b₂ c N₁ N₂ k₁ k₂ p * u ^ p.1 * v ^ p.2 := by
  rw [discreteF3First_eq_sum_of_nat _ _ _ _ _ N₁ N₂ k₁ k₂ hk₁ hk₂]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [discreteF3FirstTerm_def, f3Coeff]

private lemma linEulerOp_discreteF3First
    (a₁ a₂ b₁ b₂ c : ℂ) (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (α₀ α₁ α₂ x y : ℂ) :
    linEulerOp α₀ α₁ α₂
        (fun u v ↦ discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y =
      ∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1),
        ((α₀ + α₁ * (p.1 : ℂ) + α₂ * (p.2 : ℂ)) *
          f3Coeff a₁ a₂ b₁ b₂ c N₁ N₂ k₁ k₂ p) * x ^ p.1 * y ^ p.2 := by
  have hfn : (fun u v ↦ discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) =
      fun u v ↦ ∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1),
        f3Coeff a₁ a₂ b₁ b₂ c N₁ N₂ k₁ k₂ p * u ^ p.1 * v ^ p.2 :=
    funext fun u ↦ funext fun v ↦ discreteF3First_eq_bivariate_sum N₁ N₂ k₁ k₂ hk₁ hk₂ u v
  rw [hfn, linEulerOp_bivariate_sum]

private lemma linEulerOp_swap (G : ℂ → ℂ → ℂ) (α₀ α₁ α₂ x y : ℂ) :
    linEulerOp α₀ α₁ α₂ (fun u v ↦ G v u) x y = linEulerOp α₀ α₂ α₁ G y x := by
  simp only [linEulerOp_apply]
  ring

private lemma discreteF3First_symm_a1_b1'
    (a₁ a₂ b₁ b₂ c t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) :
    discreteF3First a₁ a₂ b₁ b₂ c t₁ t₂ k₁ k₂ x y =
      discreteF3First b₁ a₂ a₁ b₂ c t₁ t₂ k₁ k₂ x y := by
  rw [discreteF3First_def, discreteF3First_def]
  refine tsum_congr fun ⟨m, n⟩ ↦ ?_
  simp only [discreteF3FirstTerm_def]
  ring

/-! ### 2. Ten First-Order Differential Relations -/

/-- First-order Euler relation shifting `a₁` to `a₁ + 1` via `a₁ + θ`. -/
theorem discreteF3First_euler_a1_add_one
    {a₁ a₂ b₁ b₂ c : ℂ} (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (x y : ℂ) :
    a₁ * discreteF3First (a₁ + 1) a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      linEulerOp a₁ 1 0
        (fun u v ↦ discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y := by
  rw [discreteF3First_eq_bivariate_sum N₁ N₂ k₁ k₂ hk₁ hk₂,
    linEulerOp_discreteF3First _ _ _ _ _ N₁ N₂ k₁ k₂ hk₁ hk₂, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
  have hp : a₁ * poch (a₁ + 1) m = poch a₁ m * (a₁ + (m : ℂ)) := by
    rw [← poch_succ_left, poch_succ_right]
  simp only [f3Coeff]
  rw [show a₁ * (poch (a₁ + 1) m * poch a₂ n * poch b₁ m * poch b₂ n * (-1 : ℂ) ^ (m * k₁) *
        poch (-(N₁ : ℂ)) (m * k₁) * (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
        (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n) =
      (a₁ * poch (a₁ + 1) m) * poch a₂ n * poch b₁ m * poch b₂ n * (-1 : ℂ) ^ (m * k₁) *
        poch (-(N₁ : ℂ)) (m * k₁) * (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
        (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n by ring, hp]
  ring

/-- First-order Euler relation relating `(a₁ + θ - 1) ℱ₃⁽¹⁾(a₁ - 1)` to `(a₁ - 1) ℱ₃⁽¹⁾`. -/
theorem discreteF3First_euler_a1_sub_one
    {a₁ a₂ b₁ b₂ c : ℂ} (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (x y : ℂ) :
    linEulerOp (a₁ - 1) 1 0
        (fun u v ↦ discreteF3First (a₁ - 1) a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y =
      (a₁ - 1) * discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y := by
  rw [linEulerOp_discreteF3First _ _ _ _ _ N₁ N₂ k₁ k₂ hk₁ hk₂,
    discreteF3First_eq_bivariate_sum N₁ N₂ k₁ k₂ hk₁ hk₂, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
  have hp : (a₁ - 1 + (m : ℂ)) * poch (a₁ - 1) m = (a₁ - 1) * poch a₁ m := by
    rw [mul_comm, ← poch_succ_right, poch_succ_left, sub_add_cancel]
  simp only [f3Coeff]
  rw [show ((a₁ - 1 + 1 * (m : ℂ) + 0 * (n : ℂ)) *
        (poch (a₁ - 1) m * poch a₂ n * poch b₁ m * poch b₂ n * (-1 : ℂ) ^ (m * k₁) *
          poch (-(N₁ : ℂ)) (m * k₁) * (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
          (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)))) * x ^ m * y ^ n =
      ((a₁ - 1 + (m : ℂ)) * poch (a₁ - 1) m) * poch a₂ n * poch b₁ m * poch b₂ n *
        (-1 : ℂ) ^ (m * k₁) * poch (-(N₁ : ℂ)) (m * k₁) * (-1 : ℂ) ^ (n * k₂) *
        poch (-(N₂ : ℂ)) (n * k₂) /
        (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n by ring, hp]
  ring

/-- First-order Euler relation shifting `a₂` to `a₂ + 1` via `a₂ + φ`. -/
theorem discreteF3First_euler_a2_add_one
    {a₁ a₂ b₁ b₂ c : ℂ} (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (x y : ℂ) :
    a₂ * discreteF3First a₁ (a₂ + 1) b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      linEulerOp a₂ 0 1
        (fun u v ↦ discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y := by
  have hswap : ∀ α u v : ℂ, discreteF3First a₁ α b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v =
      discreteF3First α a₁ b₂ b₁ c (N₂ : ℂ) (N₁ : ℂ) k₂ k₁ v u :=
    fun α u v ↦ discreteF3First_swap a₁ α b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v
  simp_rw [hswap]
  rw [linEulerOp_swap]
  exact discreteF3First_euler_a1_add_one N₂ N₁ k₂ k₁ hk₂ hk₁ y x

/-- First-order Euler relation relating `(a₂ + φ - 1) ℱ₃⁽¹⁾(a₂ - 1)` to `(a₂ - 1) ℱ₃⁽¹⁾`. -/
theorem discreteF3First_euler_a2_sub_one
    {a₁ a₂ b₁ b₂ c : ℂ} (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (x y : ℂ) :
    linEulerOp (a₂ - 1) 0 1
        (fun u v ↦ discreteF3First a₁ (a₂ - 1) b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y =
      (a₂ - 1) * discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y := by
  have hswap : ∀ α u v : ℂ, discreteF3First a₁ α b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v =
      discreteF3First α a₁ b₂ b₁ c (N₂ : ℂ) (N₁ : ℂ) k₂ k₁ v u :=
    fun α u v ↦ discreteF3First_swap a₁ α b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v
  simp_rw [hswap]
  rw [linEulerOp_swap]
  exact discreteF3First_euler_a1_sub_one N₂ N₁ k₂ k₁ hk₂ hk₁ y x

/-- First-order Euler relation shifting `b₁` to `b₁ + 1` via `b₁ + θ`. -/
theorem discreteF3First_euler_b1_add_one
    {a₁ a₂ b₁ b₂ c : ℂ} (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (x y : ℂ) :
    b₁ * discreteF3First a₁ a₂ (b₁ + 1) b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      linEulerOp b₁ 1 0
        (fun u v ↦ discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y := by
  have hsymm : ∀ β u v : ℂ, discreteF3First a₁ a₂ β b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v =
      discreteF3First β a₂ a₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v :=
    fun β u v ↦ discreteF3First_symm_a1_b1' a₁ a₂ β b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v
  simp_rw [hsymm]
  exact discreteF3First_euler_a1_add_one N₁ N₂ k₁ k₂ hk₁ hk₂ x y

/-- First-order Euler relation relating `(b₁ + θ - 1) ℱ₃⁽¹⁾(b₁ - 1)` to `(b₁ - 1) ℱ₃⁽¹⁾`. -/
theorem discreteF3First_euler_b1_sub_one
    {a₁ a₂ b₁ b₂ c : ℂ} (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (x y : ℂ) :
    linEulerOp (b₁ - 1) 1 0
        (fun u v ↦ discreteF3First a₁ a₂ (b₁ - 1) b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y =
      (b₁ - 1) * discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y := by
  have hsymm : ∀ β u v : ℂ, discreteF3First a₁ a₂ β b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v =
      discreteF3First β a₂ a₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v :=
    fun β u v ↦ discreteF3First_symm_a1_b1' a₁ a₂ β b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v
  simp_rw [hsymm]
  exact discreteF3First_euler_a1_sub_one N₁ N₂ k₁ k₂ hk₁ hk₂ x y

/-- First-order Euler relation shifting `b₂` to `b₂ + 1` via `b₂ + φ`. -/
theorem discreteF3First_euler_b2_add_one
    {a₁ a₂ b₁ b₂ c : ℂ} (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (x y : ℂ) :
    b₂ * discreteF3First a₁ a₂ b₁ (b₂ + 1) c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      linEulerOp b₂ 0 1
        (fun u v ↦ discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y := by
  have hswap : ∀ β u v : ℂ, discreteF3First a₁ a₂ b₁ β c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v =
      discreteF3First a₂ a₁ β b₁ c (N₂ : ℂ) (N₁ : ℂ) k₂ k₁ v u :=
    fun β u v ↦ discreteF3First_swap a₁ a₂ b₁ β c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v
  simp_rw [hswap]
  rw [linEulerOp_swap]
  exact discreteF3First_euler_b1_add_one N₂ N₁ k₂ k₁ hk₂ hk₁ y x

/-- First-order Euler relation relating `(b₂ + φ - 1) ℱ₃⁽¹⁾(b₂ - 1)` to `(b₂ - 1) ℱ₃⁽¹⁾`. -/
theorem discreteF3First_euler_b2_sub_one
    {a₁ a₂ b₁ b₂ c : ℂ} (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (x y : ℂ) :
    linEulerOp (b₂ - 1) 0 1
        (fun u v ↦ discreteF3First a₁ a₂ b₁ (b₂ - 1) c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y =
      (b₂ - 1) * discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y := by
  have hswap : ∀ β u v : ℂ, discreteF3First a₁ a₂ b₁ β c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v =
      discreteF3First a₂ a₁ β b₁ c (N₂ : ℂ) (N₁ : ℂ) k₂ k₁ v u :=
    fun β u v ↦ discreteF3First_swap a₁ a₂ b₁ β c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v
  simp_rw [hswap]
  rw [linEulerOp_swap]
  exact discreteF3First_euler_b1_sub_one N₂ N₁ k₂ k₁ hk₂ hk₁ y x

/-- First-order Euler relation shifting `c` to `c - 1` via `c + θ + φ - 1`. -/
theorem discreteF3First_euler_c_sub_one
    {a₁ a₂ b₁ b₂ c : ℂ} (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hc1 : NonPosIntFree (c - 1)) (x y : ℂ) :
    (c - 1) * discreteF3First a₁ a₂ b₁ b₂ (c - 1) (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      linEulerOp (c - 1) 1 1
        (fun u v ↦ discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y := by
  rw [discreteF3First_eq_bivariate_sum N₁ N₂ k₁ k₂ hk₁ hk₂,
    linEulerOp_discreteF3First _ _ _ _ _ N₁ N₂ k₁ k₂ hk₁ hk₂, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
  have hc0 : NonPosIntFree c := by simpa using hc1.add_one
  have hp1 : poch (c - 1) (m + n) ≠ 0 := hc1.poch_ne_zero (m + n)
  have hp0 : poch c (m + n) ≠ 0 := hc0.poch_ne_zero (m + n)
  have hmf : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hnf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hrat : (c - 1) / poch (c - 1) (m + n) = (c - 1 + (m : ℂ) + (n : ℂ)) / poch c (m + n) := by
    have hL : (c - 1) * poch c (m + n) = poch (c - 1) (m + n + 1) := by
      rw [poch_succ_left]; congr 2; ring
    rw [div_eq_div_iff hp1 hp0, hL, poch_succ_right]
    push_cast; ring
  simp only [f3Coeff]
  have hLHS : (c - 1) * (poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n * (-1 : ℂ) ^ (m * k₁) *
      poch (-(N₁ : ℂ)) (m * k₁) * (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
      (poch (c - 1) (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n) =
      ((c - 1) / poch (c - 1) (m + n)) * (poch a₁ m * poch a₂ n * poch b₁ m * poch b₂ n *
        (-1 : ℂ) ^ (m * k₁) * poch (-(N₁ : ℂ)) (m * k₁) * (-1 : ℂ) ^ (n * k₂) *
        poch (-(N₂ : ℂ)) (n * k₂) / ((m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n) := by
    field_simp [hp1, hmf, hnf]
  rw [hLHS, hrat]
  field_simp [hp0, hmf, hnf]

/-- First-order Euler relation relating `(c + θ + φ) ℱ₃⁽¹⁾(c + 1)` to `c ℱ₃⁽¹⁾`. -/
theorem discreteF3First_euler_c_add_one
    {a₁ a₂ b₁ b₂ c : ℂ} (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hc : NonPosIntFree c) (x y : ℂ) :
    linEulerOp c 1 1
        (fun u v ↦ discreteF3First a₁ a₂ b₁ b₂ (c + 1) (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y =
      c * discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y := by
  have h := discreteF3First_euler_c_sub_one (a₁ := a₁) (a₂ := a₂) (b₁ := b₁) (b₂ := b₂)
    (c := c + 1) N₁ N₂ k₁ k₂ hk₁ hk₂ (by simpa [add_sub_cancel_right] using hc) x y
  simpa [add_sub_cancel_right] using h.symm

/-! ### 3. Forty-Five Second-Order Differential Recursion Relations -/

/-- Second-order differential recursion relating `ℱ₃⁽¹⁾(a₁ + 1)` and `ℱ₃⁽¹⁾(a₁ - 1)`. -/
theorem discreteF3First_euler_rec01 {a₁ a₂ b₁ b₂ c x y : ℂ} (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    a₁ * (a₁ - 1) * discreteF3First (a₁ + 1) a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y -
      linEulerOp a₁ 1 0 (fun u v ↦ linEulerOp (a₁ - 1) 1 0 (fun s t ↦
        discreteF3First (a₁ - 1) a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ s t) u v) x y = 0 :=
  linEulerOp_pair_PM (discreteF3First_euler_a1_add_one N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_a1_sub_one N₁ N₂ k₁ k₂ hk₁ hk₂) x y

/-- Second-order differential recursion relating `ℱ₃⁽¹⁾(a₁ + 1)` and `ℱ₃⁽¹⁾(b₁ - 1)`. -/
theorem discreteF3First_euler_rec02 {a₁ a₂ b₁ b₂ c x y : ℂ} (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    a₁ * (b₁ - 1) * discreteF3First (a₁ + 1) a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y -
      linEulerOp a₁ 1 0 (fun u v ↦ linEulerOp (b₁ - 1) 1 0 (fun s t ↦
        discreteF3First a₁ a₂ (b₁ - 1) b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ s t) u v) x y = 0 :=
  linEulerOp_pair_PM (discreteF3First_euler_a1_add_one N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_b1_sub_one N₁ N₂ k₁ k₂ hk₁ hk₂) x y

/-- Second-order differential recursion relating `ℱ₃⁽¹⁾(a₁ + 1)` and `ℱ₃⁽¹⁾(b₂ - 1)`. -/
theorem discreteF3First_euler_rec03 {a₁ a₂ b₁ b₂ c x y : ℂ} (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    a₁ * (b₂ - 1) * discreteF3First (a₁ + 1) a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y -
      linEulerOp a₁ 1 0 (fun u v ↦ linEulerOp (b₂ - 1) 0 1 (fun s t ↦
        discreteF3First a₁ a₂ b₁ (b₂ - 1) c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ s t) u v) x y = 0 :=
  linEulerOp_pair_PM (discreteF3First_euler_a1_add_one N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_b2_sub_one N₁ N₂ k₁ k₂ hk₁ hk₂) x y

/-- Second-order differential recursion relating `ℱ₃⁽¹⁾(a₁ + 1)` and `ℱ₃⁽¹⁾(c + 1)`. -/
theorem discreteF3First_euler_rec04 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c)
    (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    a₁ * c * discreteF3First (a₁ + 1) a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y -
      linEulerOp a₁ 1 0 (fun u v ↦ linEulerOp c 1 1 (fun s t ↦
        discreteF3First a₁ a₂ b₁ b₂ (c + 1) (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ s t) u v) x y = 0 :=
  linEulerOp_pair_PM (discreteF3First_euler_a1_add_one N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_c_add_one N₁ N₂ k₁ k₂ hk₁ hk₂ hc) x y

/-- First-order differential recursion relating `ℱ₃⁽¹⁾(a₁ + 1)` and `ℱ₃⁽¹⁾(b₁ + 1)`. -/
theorem discreteF3First_euler_rec05 {a₁ a₂ b₁ b₂ c x y : ℂ} (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    a₁ * linEulerOp b₁ 1 0 (fun u v ↦
        discreteF3First (a₁ + 1) a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y -
      b₁ * linEulerOp a₁ 1 0 (fun u v ↦
        discreteF3First a₁ a₂ (b₁ + 1) b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y = 0 :=
  linEulerOp_pair_PP (discreteF3First_eq_bivariate_sum N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_a1_add_one N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_b1_add_one N₁ N₂ k₁ k₂ hk₁ hk₂) x y

/-- First-order differential recursion relating `ℱ₃⁽¹⁾(a₁ + 1)` and `ℱ₃⁽¹⁾(b₂ + 1)`. -/
theorem discreteF3First_euler_rec06 {a₁ a₂ b₁ b₂ c x y : ℂ} (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    a₁ * linEulerOp b₂ 0 1 (fun u v ↦
        discreteF3First (a₁ + 1) a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y -
      b₂ * linEulerOp a₁ 1 0 (fun u v ↦
        discreteF3First a₁ a₂ b₁ (b₂ + 1) c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y = 0 :=
  linEulerOp_pair_PP (discreteF3First_eq_bivariate_sum N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_a1_add_one N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_b2_add_one N₁ N₂ k₁ k₂ hk₁ hk₂) x y

/-- First-order differential recursion relating `ℱ₃⁽¹⁾(a₁ + 1)` and `ℱ₃⁽¹⁾(c - 1)`. -/
theorem discreteF3First_euler_rec07 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc1 : NonPosIntFree (c - 1))
    (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    a₁ * linEulerOp (c - 1) 1 1 (fun u v ↦
        discreteF3First (a₁ + 1) a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y -
      (c - 1) * linEulerOp a₁ 1 0 (fun u v ↦
        discreteF3First a₁ a₂ b₁ b₂ (c - 1) (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y = 0 :=
  linEulerOp_pair_PP (discreteF3First_eq_bivariate_sum N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_a1_add_one N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_c_sub_one N₁ N₂ k₁ k₂ hk₁ hk₂ hc1) x y

/-- First-order differential recursion relating `ℱ₃⁽¹⁾(a₁ + 1)` and `ℱ₃⁽¹⁾(a₂ + 1)`. -/
theorem discreteF3First_euler_rec08 {a₁ a₂ b₁ b₂ c x y : ℂ} (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    a₁ * linEulerOp a₂ 0 1 (fun u v ↦
        discreteF3First (a₁ + 1) a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y -
      a₂ * linEulerOp a₁ 1 0 (fun u v ↦
        discreteF3First a₁ (a₂ + 1) b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y = 0 :=
  linEulerOp_pair_PP (discreteF3First_eq_bivariate_sum N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_a1_add_one N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_a2_add_one N₁ N₂ k₁ k₂ hk₁ hk₂) x y

/-- Second-order differential recursion relating `ℱ₃⁽¹⁾(a₁ + 1)` and `ℱ₃⁽¹⁾(a₂ - 1)`. -/
theorem discreteF3First_euler_rec09 {a₁ a₂ b₁ b₂ c x y : ℂ} (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    a₁ * (a₂ - 1) * discreteF3First (a₁ + 1) a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y -
      linEulerOp a₁ 1 0 (fun u v ↦ linEulerOp (a₂ - 1) 0 1 (fun s t ↦
        discreteF3First a₁ (a₂ - 1) b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ s t) u v) x y = 0 :=
  linEulerOp_pair_PM (discreteF3First_euler_a1_add_one N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_a2_sub_one N₁ N₂ k₁ k₂ hk₁ hk₂) x y

/-- Second-order differential recursion relating `ℱ₃⁽¹⁾(a₁ - 1)` and `ℱ₃⁽¹⁾(a₂ + 1)`. -/
theorem discreteF3First_euler_rec10 {a₁ a₂ b₁ b₂ c x y : ℂ} (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    linEulerOp (a₁ - 1) 1 0 (fun u v ↦ linEulerOp a₂ 0 1 (fun s t ↦
        discreteF3First (a₁ - 1) a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ s t) u v) x y -
      a₂ * (a₁ - 1) * discreteF3First a₁ (a₂ + 1) b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y = 0 :=
  linEulerOp_pair_MP (discreteF3First_eq_bivariate_sum N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_a1_sub_one N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_a2_add_one N₁ N₂ k₁ k₂ hk₁ hk₂) x y

/-- First-order differential recursion relating `ℱ₃⁽¹⁾(a₁ - 1)` and `ℱ₃⁽¹⁾(a₂ - 1)`. -/
theorem discreteF3First_euler_rec11 {a₁ a₂ b₁ b₂ c x y : ℂ} (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    (a₂ - 1) * linEulerOp (a₁ - 1) 1 0 (fun u v ↦
        discreteF3First (a₁ - 1) a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y -
      (a₁ - 1) * linEulerOp (a₂ - 1) 0 1 (fun u v ↦
        discreteF3First a₁ (a₂ - 1) b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y = 0 :=
  linEulerOp_pair_MM (discreteF3First_euler_a1_sub_one N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_a2_sub_one N₁ N₂ k₁ k₂ hk₁ hk₂) x y

/-- Second-order differential recursion relating `ℱ₃⁽¹⁾(a₂ + 1)` and `ℱ₃⁽¹⁾(a₂ - 1)`. -/
theorem discreteF3First_euler_rec12 {a₁ a₂ b₁ b₂ c x y : ℂ} (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    a₂ * (a₂ - 1) * discreteF3First a₁ (a₂ + 1) b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y -
      linEulerOp a₂ 0 1 (fun u v ↦ linEulerOp (a₂ - 1) 0 1 (fun s t ↦
        discreteF3First a₁ (a₂ - 1) b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ s t) u v) x y = 0 :=
  linEulerOp_pair_PM (discreteF3First_euler_a2_add_one N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_a2_sub_one N₁ N₂ k₁ k₂ hk₁ hk₂) x y

/-- Second-order differential recursion relating `ℱ₃⁽¹⁾(a₂ + 1)` and `ℱ₃⁽¹⁾(b₁ - 1)`. -/
theorem discreteF3First_euler_rec13 {a₁ a₂ b₁ b₂ c x y : ℂ} (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    a₂ * (b₁ - 1) * discreteF3First a₁ (a₂ + 1) b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y -
      linEulerOp a₂ 0 1 (fun u v ↦ linEulerOp (b₁ - 1) 1 0 (fun s t ↦
        discreteF3First a₁ a₂ (b₁ - 1) b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ s t) u v) x y = 0 :=
  linEulerOp_pair_PM (discreteF3First_euler_a2_add_one N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_b1_sub_one N₁ N₂ k₁ k₂ hk₁ hk₂) x y

/-- Second-order differential recursion relating `ℱ₃⁽¹⁾(a₂ + 1)` and `ℱ₃⁽¹⁾(b₂ - 1)`. -/
theorem discreteF3First_euler_rec14 {a₁ a₂ b₁ b₂ c x y : ℂ} (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    a₂ * (b₂ - 1) * discreteF3First a₁ (a₂ + 1) b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y -
      linEulerOp a₂ 0 1 (fun u v ↦ linEulerOp (b₂ - 1) 0 1 (fun s t ↦
        discreteF3First a₁ a₂ b₁ (b₂ - 1) c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ s t) u v) x y = 0 :=
  linEulerOp_pair_PM (discreteF3First_euler_a2_add_one N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_b2_sub_one N₁ N₂ k₁ k₂ hk₁ hk₂) x y

/-- Second-order differential recursion relating `ℱ₃⁽¹⁾(a₂ + 1)` and `ℱ₃⁽¹⁾(c + 1)`. -/
theorem discreteF3First_euler_rec15 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c)
    (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    a₂ * c * discreteF3First a₁ (a₂ + 1) b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y -
      linEulerOp a₂ 0 1 (fun u v ↦ linEulerOp c 1 1 (fun s t ↦
        discreteF3First a₁ a₂ b₁ b₂ (c + 1) (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ s t) u v) x y = 0 :=
  linEulerOp_pair_PM (discreteF3First_euler_a2_add_one N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_c_add_one N₁ N₂ k₁ k₂ hk₁ hk₂ hc) x y

/-- First-order differential recursion relating `ℱ₃⁽¹⁾(a₂ + 1)` and `ℱ₃⁽¹⁾(b₁ + 1)`. -/
theorem discreteF3First_euler_rec16 {a₁ a₂ b₁ b₂ c x y : ℂ} (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    a₂ * linEulerOp b₁ 1 0 (fun u v ↦
        discreteF3First a₁ (a₂ + 1) b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y -
      b₁ * linEulerOp a₂ 0 1 (fun u v ↦
        discreteF3First a₁ a₂ (b₁ + 1) b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y = 0 :=
  linEulerOp_pair_PP (discreteF3First_eq_bivariate_sum N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_a2_add_one N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_b1_add_one N₁ N₂ k₁ k₂ hk₁ hk₂) x y

/-- First-order differential recursion relating `ℱ₃⁽¹⁾(a₂ + 1)` and `ℱ₃⁽¹⁾(b₂ + 1)`. -/
theorem discreteF3First_euler_rec17 {a₁ a₂ b₁ b₂ c x y : ℂ} (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    a₂ * linEulerOp b₂ 0 1 (fun u v ↦
        discreteF3First a₁ (a₂ + 1) b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y -
      b₂ * linEulerOp a₂ 0 1 (fun u v ↦
        discreteF3First a₁ a₂ b₁ (b₂ + 1) c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y = 0 :=
  linEulerOp_pair_PP (discreteF3First_eq_bivariate_sum N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_a2_add_one N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_b2_add_one N₁ N₂ k₁ k₂ hk₁ hk₂) x y

/-- First-order differential recursion relating `ℱ₃⁽¹⁾(a₂ + 1)` and `ℱ₃⁽¹⁾(c - 1)`. -/
theorem discreteF3First_euler_rec18 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc1 : NonPosIntFree (c - 1))
    (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    a₂ * linEulerOp (c - 1) 1 1 (fun u v ↦
        discreteF3First a₁ (a₂ + 1) b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y -
      (c - 1) * linEulerOp a₂ 0 1 (fun u v ↦
        discreteF3First a₁ a₂ b₁ b₂ (c - 1) (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y = 0 :=
  linEulerOp_pair_PP (discreteF3First_eq_bivariate_sum N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_a2_add_one N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_c_sub_one N₁ N₂ k₁ k₂ hk₁ hk₂ hc1) x y

/-- Second-order differential recursion relating `ℱ₃⁽¹⁾(a₁ - 1)` and `ℱ₃⁽¹⁾(b₁ + 1)`. -/
theorem discreteF3First_euler_rec19 {a₁ a₂ b₁ b₂ c x y : ℂ} (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    linEulerOp (a₁ - 1) 1 0 (fun u v ↦ linEulerOp b₁ 1 0 (fun s t ↦
        discreteF3First (a₁ - 1) a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ s t) u v) x y -
      b₁ * (a₁ - 1) * discreteF3First a₁ a₂ (b₁ + 1) b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y = 0 :=
  linEulerOp_pair_MP (discreteF3First_eq_bivariate_sum N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_a1_sub_one N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_b1_add_one N₁ N₂ k₁ k₂ hk₁ hk₂) x y

/-- Second-order differential recursion relating `ℱ₃⁽¹⁾(a₁ - 1)` and `ℱ₃⁽¹⁾(b₂ + 1)`. -/
theorem discreteF3First_euler_rec20 {a₁ a₂ b₁ b₂ c x y : ℂ} (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    linEulerOp (a₁ - 1) 1 0 (fun u v ↦ linEulerOp b₂ 0 1 (fun s t ↦
        discreteF3First (a₁ - 1) a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ s t) u v) x y -
      b₂ * (a₁ - 1) * discreteF3First a₁ a₂ b₁ (b₂ + 1) c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y = 0 :=
  linEulerOp_pair_MP (discreteF3First_eq_bivariate_sum N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_a1_sub_one N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_b2_add_one N₁ N₂ k₁ k₂ hk₁ hk₂) x y

/-- Second-order differential recursion relating `ℱ₃⁽¹⁾(a₁ - 1)` and `ℱ₃⁽¹⁾(c - 1)`. -/
theorem discreteF3First_euler_rec21 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc1 : NonPosIntFree (c - 1))
    (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    linEulerOp (a₁ - 1) 1 0 (fun u v ↦ linEulerOp (c - 1) 1 1 (fun s t ↦
        discreteF3First (a₁ - 1) a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ s t) u v) x y -
      (c - 1) * (a₁ - 1) * discreteF3First a₁ a₂ b₁ b₂ (c - 1) (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      0 :=
  linEulerOp_pair_MP (discreteF3First_eq_bivariate_sum N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_a1_sub_one N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_c_sub_one N₁ N₂ k₁ k₂ hk₁ hk₂ hc1) x y

/-- First-order differential recursion relating `ℱ₃⁽¹⁾(a₁ - 1)` and `ℱ₃⁽¹⁾(b₁ - 1)`. -/
theorem discreteF3First_euler_rec22 {a₁ a₂ b₁ b₂ c x y : ℂ} (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    (b₁ - 1) * linEulerOp (a₁ - 1) 1 0 (fun u v ↦
        discreteF3First (a₁ - 1) a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y -
      (a₁ - 1) * linEulerOp (b₁ - 1) 1 0 (fun u v ↦
        discreteF3First a₁ a₂ (b₁ - 1) b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y = 0 :=
  linEulerOp_pair_MM (discreteF3First_euler_a1_sub_one N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_b1_sub_one N₁ N₂ k₁ k₂ hk₁ hk₂) x y

/-- First-order differential recursion relating `ℱ₃⁽¹⁾(a₁ - 1)` and `ℱ₃⁽¹⁾(b₂ - 1)`. -/
theorem discreteF3First_euler_rec23 {a₁ a₂ b₁ b₂ c x y : ℂ} (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    (b₂ - 1) * linEulerOp (a₁ - 1) 1 0 (fun u v ↦
        discreteF3First (a₁ - 1) a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y -
      (a₁ - 1) * linEulerOp (b₂ - 1) 0 1 (fun u v ↦
        discreteF3First a₁ a₂ b₁ (b₂ - 1) c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y = 0 :=
  linEulerOp_pair_MM (discreteF3First_euler_a1_sub_one N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_b2_sub_one N₁ N₂ k₁ k₂ hk₁ hk₂) x y

/-- First-order differential recursion relating `ℱ₃⁽¹⁾(a₁ - 1)` and `ℱ₃⁽¹⁾(c + 1)`. -/
theorem discreteF3First_euler_rec24 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c)
    (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    c * linEulerOp (a₁ - 1) 1 0 (fun u v ↦
        discreteF3First (a₁ - 1) a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y -
      (a₁ - 1) * linEulerOp c 1 1 (fun u v ↦
        discreteF3First a₁ a₂ b₁ b₂ (c + 1) (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y = 0 :=
  linEulerOp_pair_MM (discreteF3First_euler_a1_sub_one N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_c_add_one N₁ N₂ k₁ k₂ hk₁ hk₂ hc) x y

/-- Second-order differential recursion relating `ℱ₃⁽¹⁾(a₂ - 1)` and `ℱ₃⁽¹⁾(b₁ + 1)`. -/
theorem discreteF3First_euler_rec25 {a₁ a₂ b₁ b₂ c x y : ℂ} (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    linEulerOp (a₂ - 1) 0 1 (fun u v ↦ linEulerOp b₁ 1 0 (fun s t ↦
        discreteF3First a₁ (a₂ - 1) b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ s t) u v) x y -
      b₁ * (a₂ - 1) * discreteF3First a₁ a₂ (b₁ + 1) b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y = 0 :=
  linEulerOp_pair_MP (discreteF3First_eq_bivariate_sum N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_a2_sub_one N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_b1_add_one N₁ N₂ k₁ k₂ hk₁ hk₂) x y

/-- Second-order differential recursion relating `ℱ₃⁽¹⁾(a₂ - 1)` and `ℱ₃⁽¹⁾(b₂ + 1)`. -/
theorem discreteF3First_euler_rec26 {a₁ a₂ b₁ b₂ c x y : ℂ} (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    linEulerOp (a₂ - 1) 0 1 (fun u v ↦ linEulerOp b₂ 0 1 (fun s t ↦
        discreteF3First a₁ (a₂ - 1) b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ s t) u v) x y -
      b₂ * (a₂ - 1) * discreteF3First a₁ a₂ b₁ (b₂ + 1) c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y = 0 :=
  linEulerOp_pair_MP (discreteF3First_eq_bivariate_sum N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_a2_sub_one N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_b2_add_one N₁ N₂ k₁ k₂ hk₁ hk₂) x y

/-- Second-order differential recursion relating `ℱ₃⁽¹⁾(a₂ - 1)` and `ℱ₃⁽¹⁾(c - 1)`. -/
theorem discreteF3First_euler_rec27 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc1 : NonPosIntFree (c - 1))
    (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    linEulerOp (a₂ - 1) 0 1 (fun u v ↦ linEulerOp (c - 1) 1 1 (fun s t ↦
        discreteF3First a₁ (a₂ - 1) b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ s t) u v) x y -
      (c - 1) * (a₂ - 1) * discreteF3First a₁ a₂ b₁ b₂ (c - 1) (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      0 :=
  linEulerOp_pair_MP (discreteF3First_eq_bivariate_sum N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_a2_sub_one N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_c_sub_one N₁ N₂ k₁ k₂ hk₁ hk₂ hc1) x y

/-- First-order differential recursion relating `ℱ₃⁽¹⁾(a₂ - 1)` and `ℱ₃⁽¹⁾(b₁ - 1)`. -/
theorem discreteF3First_euler_rec28 {a₁ a₂ b₁ b₂ c x y : ℂ} (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    (b₁ - 1) * linEulerOp (a₂ - 1) 0 1 (fun u v ↦
        discreteF3First a₁ (a₂ - 1) b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y -
      (a₂ - 1) * linEulerOp (b₁ - 1) 1 0 (fun u v ↦
        discreteF3First a₁ a₂ (b₁ - 1) b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y = 0 :=
  linEulerOp_pair_MM (discreteF3First_euler_a2_sub_one N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_b1_sub_one N₁ N₂ k₁ k₂ hk₁ hk₂) x y

/-- First-order differential recursion relating `ℱ₃⁽¹⁾(a₂ - 1)` and `ℱ₃⁽¹⁾(b₂ - 1)`. -/
theorem discreteF3First_euler_rec29 {a₁ a₂ b₁ b₂ c x y : ℂ} (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    (b₂ - 1) * linEulerOp (a₂ - 1) 0 1 (fun u v ↦
        discreteF3First a₁ (a₂ - 1) b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y -
      (a₂ - 1) * linEulerOp (b₂ - 1) 0 1 (fun u v ↦
        discreteF3First a₁ a₂ b₁ (b₂ - 1) c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y = 0 :=
  linEulerOp_pair_MM (discreteF3First_euler_a2_sub_one N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_b2_sub_one N₁ N₂ k₁ k₂ hk₁ hk₂) x y

/-- First-order differential recursion relating `ℱ₃⁽¹⁾(a₂ - 1)` and `ℱ₃⁽¹⁾(c + 1)`. -/
theorem discreteF3First_euler_rec30 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c)
    (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    c * linEulerOp (a₂ - 1) 0 1 (fun u v ↦
        discreteF3First a₁ (a₂ - 1) b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y -
      (a₂ - 1) * linEulerOp c 1 1 (fun u v ↦
        discreteF3First a₁ a₂ b₁ b₂ (c + 1) (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y = 0 :=
  linEulerOp_pair_MM (discreteF3First_euler_a2_sub_one N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_c_add_one N₁ N₂ k₁ k₂ hk₁ hk₂ hc) x y

/-- Second-order differential recursion relating `ℱ₃⁽¹⁾(b₁ + 1)` and `ℱ₃⁽¹⁾(b₁ - 1)`. -/
theorem discreteF3First_euler_rec31 {a₁ a₂ b₁ b₂ c x y : ℂ} (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    b₁ * (b₁ - 1) * discreteF3First a₁ a₂ (b₁ + 1) b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y -
      linEulerOp b₁ 1 0 (fun u v ↦ linEulerOp (b₁ - 1) 1 0 (fun s t ↦
        discreteF3First a₁ a₂ (b₁ - 1) b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ s t) u v) x y = 0 :=
  linEulerOp_pair_PM (discreteF3First_euler_b1_add_one N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_b1_sub_one N₁ N₂ k₁ k₂ hk₁ hk₂) x y

/-- First-order differential recursion relating `ℱ₃⁽¹⁾(b₁ + 1)` and `ℱ₃⁽¹⁾(b₂ + 1)`. -/
theorem discreteF3First_euler_rec32 {a₁ a₂ b₁ b₂ c x y : ℂ} (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    b₁ * linEulerOp b₂ 0 1 (fun u v ↦
        discreteF3First a₁ a₂ (b₁ + 1) b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y -
      b₂ * linEulerOp b₁ 1 0 (fun u v ↦
        discreteF3First a₁ a₂ b₁ (b₂ + 1) c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y = 0 :=
  linEulerOp_pair_PP (discreteF3First_eq_bivariate_sum N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_b1_add_one N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_b2_add_one N₁ N₂ k₁ k₂ hk₁ hk₂) x y

/-- Second-order differential recursion relating `ℱ₃⁽¹⁾(b₁ + 1)` and `ℱ₃⁽¹⁾(b₂ - 1)`. -/
theorem discreteF3First_euler_rec33 {a₁ a₂ b₁ b₂ c x y : ℂ} (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    b₁ * (b₂ - 1) * discreteF3First a₁ a₂ (b₁ + 1) b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y -
      linEulerOp b₁ 1 0 (fun u v ↦ linEulerOp (b₂ - 1) 0 1 (fun s t ↦
        discreteF3First a₁ a₂ b₁ (b₂ - 1) c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ s t) u v) x y = 0 :=
  linEulerOp_pair_PM (discreteF3First_euler_b1_add_one N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_b2_sub_one N₁ N₂ k₁ k₂ hk₁ hk₂) x y

/-- First-order differential recursion relating `ℱ₃⁽¹⁾(b₁ + 1)` and `ℱ₃⁽¹⁾(c - 1)`. -/
theorem discreteF3First_euler_rec34 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc1 : NonPosIntFree (c - 1))
    (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    b₁ * linEulerOp (c - 1) 1 1 (fun u v ↦
        discreteF3First a₁ a₂ (b₁ + 1) b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y -
      (c - 1) * linEulerOp b₁ 1 0 (fun u v ↦
        discreteF3First a₁ a₂ b₁ b₂ (c - 1) (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y = 0 :=
  linEulerOp_pair_PP (discreteF3First_eq_bivariate_sum N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_b1_add_one N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_c_sub_one N₁ N₂ k₁ k₂ hk₁ hk₂ hc1) x y

/-- Second-order differential recursion relating `ℱ₃⁽¹⁾(b₁ + 1)` and `ℱ₃⁽¹⁾(c + 1)`. -/
theorem discreteF3First_euler_rec35 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c)
    (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    b₁ * c * discreteF3First a₁ a₂ (b₁ + 1) b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y -
      linEulerOp c 1 1 (fun u v ↦ linEulerOp b₁ 1 0 (fun s t ↦
        discreteF3First a₁ a₂ b₁ b₂ (c + 1) (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ s t) u v) x y = 0 :=
  linEulerOp_pair_PM_rev (discreteF3First_eq_bivariate_sum N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_b1_add_one N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_c_add_one N₁ N₂ k₁ k₂ hk₁ hk₂ hc) x y

/-- Second-order differential recursion relating `ℱ₃⁽¹⁾(b₂ + 1)` and `ℱ₃⁽¹⁾(b₁ - 1)`. -/
theorem discreteF3First_euler_rec36 {a₁ a₂ b₁ b₂ c x y : ℂ} (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    b₂ * (b₁ - 1) * discreteF3First a₁ a₂ b₁ (b₂ + 1) c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y -
      linEulerOp b₂ 0 1 (fun u v ↦ linEulerOp (b₁ - 1) 1 0 (fun s t ↦
        discreteF3First a₁ a₂ (b₁ - 1) b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ s t) u v) x y = 0 :=
  linEulerOp_pair_PM (discreteF3First_euler_b2_add_one N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_b1_sub_one N₁ N₂ k₁ k₂ hk₁ hk₂) x y

/-- Second-order differential recursion relating `ℱ₃⁽¹⁾(b₂ + 1)` and `ℱ₃⁽¹⁾(b₂ - 1)`. -/
theorem discreteF3First_euler_rec37 {a₁ a₂ b₁ b₂ c x y : ℂ} (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    b₂ * (b₂ - 1) * discreteF3First a₁ a₂ b₁ (b₂ + 1) c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y -
      linEulerOp b₂ 0 1 (fun u v ↦ linEulerOp (b₂ - 1) 0 1 (fun s t ↦
        discreteF3First a₁ a₂ b₁ (b₂ - 1) c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ s t) u v) x y = 0 :=
  linEulerOp_pair_PM (discreteF3First_euler_b2_add_one N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_b2_sub_one N₁ N₂ k₁ k₂ hk₁ hk₂) x y

/-- First-order differential recursion relating `ℱ₃⁽¹⁾(b₂ + 1)` and `ℱ₃⁽¹⁾(c - 1)`. -/
theorem discreteF3First_euler_rec38 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc1 : NonPosIntFree (c - 1))
    (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    b₂ * linEulerOp (c - 1) 1 1 (fun u v ↦
        discreteF3First a₁ a₂ b₁ (b₂ + 1) c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y -
      (c - 1) * linEulerOp b₂ 0 1 (fun u v ↦
        discreteF3First a₁ a₂ b₁ b₂ (c - 1) (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y = 0 :=
  linEulerOp_pair_PP (discreteF3First_eq_bivariate_sum N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_b2_add_one N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_c_sub_one N₁ N₂ k₁ k₂ hk₁ hk₂ hc1) x y

/-- Second-order differential recursion relating `ℱ₃⁽¹⁾(b₂ + 1)` and `ℱ₃⁽¹⁾(c + 1)`. -/
theorem discreteF3First_euler_rec39 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c)
    (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    b₂ * c * discreteF3First a₁ a₂ b₁ (b₂ + 1) c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y -
      linEulerOp c 1 1 (fun u v ↦ linEulerOp b₂ 0 1 (fun s t ↦
        discreteF3First a₁ a₂ b₁ b₂ (c + 1) (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ s t) u v) x y = 0 :=
  linEulerOp_pair_PM_rev (discreteF3First_eq_bivariate_sum N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_b2_add_one N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_c_add_one N₁ N₂ k₁ k₂ hk₁ hk₂ hc) x y

/-- First-order differential recursion relating `ℱ₃⁽¹⁾(b₁ - 1)` and `ℱ₃⁽¹⁾(b₂ - 1)`. -/
theorem discreteF3First_euler_rec40 {a₁ a₂ b₁ b₂ c x y : ℂ} (N₁ N₂ k₁ k₂ : ℕ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    (b₂ - 1) * linEulerOp (b₁ - 1) 1 0 (fun u v ↦
        discreteF3First a₁ a₂ (b₁ - 1) b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y -
      (b₁ - 1) * linEulerOp (b₂ - 1) 0 1 (fun u v ↦
        discreteF3First a₁ a₂ b₁ (b₂ - 1) c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y = 0 :=
  linEulerOp_pair_MM (discreteF3First_euler_b1_sub_one N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_b2_sub_one N₁ N₂ k₁ k₂ hk₁ hk₂) x y

/-- Second-order differential recursion relating `ℱ₃⁽¹⁾(b₁ - 1)` and `ℱ₃⁽¹⁾(c - 1)`. -/
theorem discreteF3First_euler_rec41 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc1 : NonPosIntFree (c - 1))
    (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    linEulerOp (b₁ - 1) 1 0 (fun u v ↦ linEulerOp (c - 1) 1 1 (fun s t ↦
        discreteF3First a₁ a₂ (b₁ - 1) b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ s t) u v) x y -
      (c - 1) * (b₁ - 1) * discreteF3First a₁ a₂ b₁ b₂ (c - 1) (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      0 :=
  linEulerOp_pair_MP (discreteF3First_eq_bivariate_sum N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_b1_sub_one N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_c_sub_one N₁ N₂ k₁ k₂ hk₁ hk₂ hc1) x y

/-- First-order differential recursion relating `ℱ₃⁽¹⁾(b₁ - 1)` and `ℱ₃⁽¹⁾(c + 1)`. -/
theorem discreteF3First_euler_rec42 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c)
    (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    c * linEulerOp (b₁ - 1) 1 0 (fun u v ↦
        discreteF3First a₁ a₂ (b₁ - 1) b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y -
      (b₁ - 1) * linEulerOp c 1 1 (fun u v ↦
        discreteF3First a₁ a₂ b₁ b₂ (c + 1) (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y = 0 :=
  linEulerOp_pair_MM (discreteF3First_euler_b1_sub_one N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_c_add_one N₁ N₂ k₁ k₂ hk₁ hk₂ hc) x y

/-- Second-order differential recursion relating `ℱ₃⁽¹⁾(b₂ - 1)` and `ℱ₃⁽¹⁾(c - 1)`. -/
theorem discreteF3First_euler_rec43 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc1 : NonPosIntFree (c - 1))
    (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    linEulerOp (b₂ - 1) 0 1 (fun u v ↦ linEulerOp (c - 1) 1 1 (fun s t ↦
        discreteF3First a₁ a₂ b₁ (b₂ - 1) c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ s t) u v) x y -
      (c - 1) * (b₂ - 1) * discreteF3First a₁ a₂ b₁ b₂ (c - 1) (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      0 :=
  linEulerOp_pair_MP (discreteF3First_eq_bivariate_sum N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_b2_sub_one N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_c_sub_one N₁ N₂ k₁ k₂ hk₁ hk₂ hc1) x y

/-- First-order differential recursion relating `ℱ₃⁽¹⁾(b₂ - 1)` and `ℱ₃⁽¹⁾(c + 1)`. -/
theorem discreteF3First_euler_rec44 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c)
    (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    c * linEulerOp (b₂ - 1) 0 1 (fun u v ↦
        discreteF3First a₁ a₂ b₁ (b₂ - 1) c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y -
      (b₂ - 1) * linEulerOp c 1 1 (fun u v ↦
        discreteF3First a₁ a₂ b₁ b₂ (c + 1) (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ u v) x y = 0 :=
  linEulerOp_pair_MM (discreteF3First_euler_b2_sub_one N₁ N₂ k₁ k₂ hk₁ hk₂)
    (discreteF3First_euler_c_add_one N₁ N₂ k₁ k₂ hk₁ hk₂ hc) x y

/-- Second-order differential recursion relating `ℱ₃⁽¹⁾(c - 1)` and `ℱ₃⁽¹⁾(c + 1)`. -/
theorem discreteF3First_euler_rec45 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc1 : NonPosIntFree (c - 1))
    (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    c * (c - 1) * discreteF3First a₁ a₂ b₁ b₂ (c - 1) (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y -
      linEulerOp (c - 1) 1 1 (fun u v ↦ linEulerOp c 1 1 (fun s t ↦
        discreteF3First a₁ a₂ b₁ b₂ (c + 1) (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ s t) u v) x y = 0 := by
  have hc : NonPosIntFree c := by simpa using hc1.add_one
  simpa [mul_comm (c - 1) c] using linEulerOp_pair_PM
    (discreteF3First_euler_c_sub_one N₁ N₂ k₁ k₂ hk₁ hk₂ hc1)
    (discreteF3First_euler_c_add_one N₁ N₂ k₁ k₂ hk₁ hk₂ hc) x y

end Papers.arxiv_2401_07509
