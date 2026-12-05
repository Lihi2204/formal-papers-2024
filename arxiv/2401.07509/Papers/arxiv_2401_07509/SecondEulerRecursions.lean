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
public import Papers.arxiv_2401_07509.SecondBasicsAndIntegrals
public import Papers.arxiv_2401_07509.SecondParamRecursions

/-!
# Second-Order Differential and Difference–Differential Recursions for `ℱ₃⁽²⁾`

This module formalizes all 45 second-order Euler differential recursion relations and all 17
un-commented second-order difference–differential recursion relations for the second discrete
Appell function `ℱ₃⁽²⁾` from Section 6 of Dwivedi and Sahai (`arXiv:2401.07509`, 2024-01-15,
`main.tex` lines 840–887 and 901–948), proved in the terminating discrete regime `t = (N : ℂ)`
with `k ≠ 0` under standard Lean axioms.

## Main declarations (in `namespace Papers.arxiv_2401_07509`)

* `discreteF3Second_euler_rec01` through `discreteF3Second_euler_rec45`: all 45 second-order
  differential recursion relations obtained by pairwise elimination of the 10 first-order Euler
  relations for `θ = x ∂_x` and `φ = y ∂_y`.
* `discreteF3Second_eulerTime_rec01` through `discreteF3Second_eulerTime_rec17`: all 17
  un-commented second-order difference–differential recursion relations combining `θ, φ` with the
  discrete time-difference operator `(1/k) Θ_t`.

## Source correspondence

* `main.tex` (`arXiv:2401.07509`, 2024-01-15, Section 6):
  - Lines 842–886 (eqs. (6.35)–(6.79)): `discreteF3Second_euler_rec01` through
    `discreteF3Second_euler_rec45` (in exact source line order, one theorem per equation).
  - Lines 906–947 (eqs. (6.90)–(6.106)):
    `discreteF3Second_eulerTime_rec01` through `discreteF3Second_eulerTime_rec17`
    (in exact source line order of the un-commented displays).

## Formalization Notes

None (the terminating regime `t = N : ℕ`, `k ≠ 0` reflects the Section 2 convergence erratum
documented in `Foundations.lean`).
-/

public section

noncomputable section

open scoped Nat BigOperators
open Finset

namespace Papers.arxiv_2401_07509

/-! ### 1. Forty-Five Second-Order Differential Recursion Relations for `ℱ₃⁽²⁾` -/

/-- Second-order differential recursion relating `ℱ₃⁽²⁾(a₁ + 1)` and `ℱ₃⁽²⁾(a₁ - 1)`. -/
theorem discreteF3Second_euler_rec01 {a₁ a₂ b₁ b₂ c x y : ℂ} (N k : ℕ) (hk : k ≠ 0) :
    a₁ * (a₁ - 1) * discreteF3Second (a₁ + 1) a₂ b₁ b₂ c (N : ℂ) k x y -
      linEulerOp a₁ 1 0 (fun u v ↦ linEulerOp (a₁ - 1) 1 0 (fun s w ↦
        discreteF3Second (a₁ - 1) a₂ b₁ b₂ c (N : ℂ) k s w) u v) x y = 0 :=
  linEulerOp_pair_PM (discreteF3Second_euler_a1_add_one N k hk)
    (discreteF3Second_euler_a1_sub_one N k hk) x y

/-- Second-order differential recursion relating `ℱ₃⁽²⁾(a₁ + 1)` and `ℱ₃⁽²⁾(b₁ - 1)`. -/
theorem discreteF3Second_euler_rec02 {a₁ a₂ b₁ b₂ c x y : ℂ} (N k : ℕ) (hk : k ≠ 0) :
    a₁ * (b₁ - 1) * discreteF3Second (a₁ + 1) a₂ b₁ b₂ c (N : ℂ) k x y -
      linEulerOp a₁ 1 0 (fun u v ↦ linEulerOp (b₁ - 1) 1 0 (fun s w ↦
        discreteF3Second a₁ a₂ (b₁ - 1) b₂ c (N : ℂ) k s w) u v) x y = 0 :=
  linEulerOp_pair_PM (discreteF3Second_euler_a1_add_one N k hk)
    (discreteF3Second_euler_b1_sub_one N k hk) x y

/-- Second-order differential recursion relating `ℱ₃⁽²⁾(a₁ + 1)` and `ℱ₃⁽²⁾(b₂ - 1)`. -/
theorem discreteF3Second_euler_rec03 {a₁ a₂ b₁ b₂ c x y : ℂ} (N k : ℕ) (hk : k ≠ 0) :
    a₁ * (b₂ - 1) * discreteF3Second (a₁ + 1) a₂ b₁ b₂ c (N : ℂ) k x y -
      linEulerOp a₁ 1 0 (fun u v ↦ linEulerOp (b₂ - 1) 0 1 (fun s w ↦
        discreteF3Second a₁ a₂ b₁ (b₂ - 1) c (N : ℂ) k s w) u v) x y = 0 :=
  linEulerOp_pair_PM (discreteF3Second_euler_a1_add_one N k hk)
    (discreteF3Second_euler_b2_sub_one N k hk) x y

/-- Second-order differential recursion relating `ℱ₃⁽²⁾(a₁ + 1)` and `ℱ₃⁽²⁾(c + 1)`. -/
theorem discreteF3Second_euler_rec04 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c)
    (N k : ℕ) (hk : k ≠ 0) :
    a₁ * c * discreteF3Second (a₁ + 1) a₂ b₁ b₂ c (N : ℂ) k x y -
      linEulerOp a₁ 1 0 (fun u v ↦ linEulerOp c 1 1 (fun s w ↦
        discreteF3Second a₁ a₂ b₁ b₂ (c + 1) (N : ℂ) k s w) u v) x y = 0 :=
  linEulerOp_pair_PM (discreteF3Second_euler_a1_add_one N k hk)
    (discreteF3Second_euler_c_add_one N k hk hc) x y

/-- First-order differential recursion relating `ℱ₃⁽²⁾(a₁ + 1)` and `ℱ₃⁽²⁾(b₁ + 1)`. -/
theorem discreteF3Second_euler_rec05 {a₁ a₂ b₁ b₂ c x y : ℂ} (N k : ℕ) (hk : k ≠ 0) :
    a₁ * linEulerOp b₁ 1 0 (fun u v ↦
        discreteF3Second (a₁ + 1) a₂ b₁ b₂ c (N : ℂ) k u v) x y -
      b₁ * linEulerOp a₁ 1 0 (fun u v ↦
        discreteF3Second a₁ a₂ (b₁ + 1) b₂ c (N : ℂ) k u v) x y = 0 :=
  linEulerOp_pair_PP (discreteF3Second_eq_sum_poly a₁ a₂ b₁ b₂ c N k hk)
    (discreteF3Second_euler_a1_add_one N k hk)
    (discreteF3Second_euler_b1_add_one N k hk) x y

/-- First-order differential recursion relating `ℱ₃⁽²⁾(a₁ + 1)` and `ℱ₃⁽²⁾(b₂ + 1)`. -/
theorem discreteF3Second_euler_rec06 {a₁ a₂ b₁ b₂ c x y : ℂ} (N k : ℕ) (hk : k ≠ 0) :
    a₁ * linEulerOp b₂ 0 1 (fun u v ↦
        discreteF3Second (a₁ + 1) a₂ b₁ b₂ c (N : ℂ) k u v) x y -
      b₂ * linEulerOp a₁ 1 0 (fun u v ↦
        discreteF3Second a₁ a₂ b₁ (b₂ + 1) c (N : ℂ) k u v) x y = 0 :=
  linEulerOp_pair_PP (discreteF3Second_eq_sum_poly a₁ a₂ b₁ b₂ c N k hk)
    (discreteF3Second_euler_a1_add_one N k hk)
    (discreteF3Second_euler_b2_add_one N k hk) x y

/-- First-order differential recursion relating `ℱ₃⁽²⁾(a₁ + 1)` and `ℱ₃⁽²⁾(c - 1)`. -/
theorem discreteF3Second_euler_rec07 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc1 : NonPosIntFree (c - 1))
    (N k : ℕ) (hk : k ≠ 0) :
    a₁ * linEulerOp (c - 1) 1 1 (fun u v ↦
        discreteF3Second (a₁ + 1) a₂ b₁ b₂ c (N : ℂ) k u v) x y -
      (c - 1) * linEulerOp a₁ 1 0 (fun u v ↦
        discreteF3Second a₁ a₂ b₁ b₂ (c - 1) (N : ℂ) k u v) x y = 0 :=
  linEulerOp_pair_PP (discreteF3Second_eq_sum_poly a₁ a₂ b₁ b₂ c N k hk)
    (discreteF3Second_euler_a1_add_one N k hk)
    (discreteF3Second_euler_c_sub_one N k hk hc1) x y

/-- First-order differential recursion relating `ℱ₃⁽²⁾(a₁ + 1)` and `ℱ₃⁽²⁾(a₂ + 1)`. -/
theorem discreteF3Second_euler_rec08 {a₁ a₂ b₁ b₂ c x y : ℂ} (N k : ℕ) (hk : k ≠ 0) :
    a₁ * linEulerOp a₂ 0 1 (fun u v ↦
        discreteF3Second (a₁ + 1) a₂ b₁ b₂ c (N : ℂ) k u v) x y -
      a₂ * linEulerOp a₁ 1 0 (fun u v ↦
        discreteF3Second a₁ (a₂ + 1) b₁ b₂ c (N : ℂ) k u v) x y = 0 :=
  linEulerOp_pair_PP (discreteF3Second_eq_sum_poly a₁ a₂ b₁ b₂ c N k hk)
    (discreteF3Second_euler_a1_add_one N k hk)
    (discreteF3Second_euler_a2_add_one N k hk) x y

/-- Second-order differential recursion relating `ℱ₃⁽²⁾(a₁ + 1)` and `ℱ₃⁽²⁾(a₂ - 1)`. -/
theorem discreteF3Second_euler_rec09 {a₁ a₂ b₁ b₂ c x y : ℂ} (N k : ℕ) (hk : k ≠ 0) :
    a₁ * (a₂ - 1) * discreteF3Second (a₁ + 1) a₂ b₁ b₂ c (N : ℂ) k x y -
      linEulerOp a₁ 1 0 (fun u v ↦ linEulerOp (a₂ - 1) 0 1 (fun s w ↦
        discreteF3Second a₁ (a₂ - 1) b₁ b₂ c (N : ℂ) k s w) u v) x y = 0 :=
  linEulerOp_pair_PM (discreteF3Second_euler_a1_add_one N k hk)
    (discreteF3Second_euler_a2_sub_one N k hk) x y

/-- Second-order differential recursion relating `ℱ₃⁽²⁾(a₁ - 1)` and `ℱ₃⁽²⁾(a₂ + 1)`. -/
theorem discreteF3Second_euler_rec10 {a₁ a₂ b₁ b₂ c x y : ℂ} (N k : ℕ) (hk : k ≠ 0) :
    linEulerOp (a₁ - 1) 1 0 (fun u v ↦ linEulerOp a₂ 0 1 (fun s w ↦
        discreteF3Second (a₁ - 1) a₂ b₁ b₂ c (N : ℂ) k s w) u v) x y -
      a₂ * (a₁ - 1) * discreteF3Second a₁ (a₂ + 1) b₁ b₂ c (N : ℂ) k x y = 0 :=
  linEulerOp_pair_MP (discreteF3Second_eq_sum_poly (a₁ - 1) a₂ b₁ b₂ c N k hk)
    (discreteF3Second_euler_a1_sub_one N k hk)
    (discreteF3Second_euler_a2_add_one N k hk) x y

/-- First-order differential recursion relating `ℱ₃⁽²⁾(a₁ - 1)` and `ℱ₃⁽²⁾(a₂ - 1)`. -/
theorem discreteF3Second_euler_rec11 {a₁ a₂ b₁ b₂ c x y : ℂ} (N k : ℕ) (hk : k ≠ 0) :
    (a₂ - 1) * linEulerOp (a₁ - 1) 1 0 (fun u v ↦
        discreteF3Second (a₁ - 1) a₂ b₁ b₂ c (N : ℂ) k u v) x y -
      (a₁ - 1) * linEulerOp (a₂ - 1) 0 1 (fun u v ↦
        discreteF3Second a₁ (a₂ - 1) b₁ b₂ c (N : ℂ) k u v) x y = 0 :=
  linEulerOp_pair_MM (discreteF3Second_euler_a1_sub_one N k hk)
    (discreteF3Second_euler_a2_sub_one N k hk) x y

/-- Second-order differential recursion relating `ℱ₃⁽²⁾(a₂ + 1)` and `ℱ₃⁽²⁾(a₂ - 1)`. -/
theorem discreteF3Second_euler_rec12 {a₁ a₂ b₁ b₂ c x y : ℂ} (N k : ℕ) (hk : k ≠ 0) :
    a₂ * (a₂ - 1) * discreteF3Second a₁ (a₂ + 1) b₁ b₂ c (N : ℂ) k x y -
      linEulerOp a₂ 0 1 (fun u v ↦ linEulerOp (a₂ - 1) 0 1 (fun s w ↦
        discreteF3Second a₁ (a₂ - 1) b₁ b₂ c (N : ℂ) k s w) u v) x y = 0 :=
  linEulerOp_pair_PM (discreteF3Second_euler_a2_add_one N k hk)
    (discreteF3Second_euler_a2_sub_one N k hk) x y

/-- Second-order differential recursion relating `ℱ₃⁽²⁾(a₂ + 1)` and `ℱ₃⁽²⁾(b₁ - 1)`. -/
theorem discreteF3Second_euler_rec13 {a₁ a₂ b₁ b₂ c x y : ℂ} (N k : ℕ) (hk : k ≠ 0) :
    a₂ * (b₁ - 1) * discreteF3Second a₁ (a₂ + 1) b₁ b₂ c (N : ℂ) k x y -
      linEulerOp a₂ 0 1 (fun u v ↦ linEulerOp (b₁ - 1) 1 0 (fun s w ↦
        discreteF3Second a₁ a₂ (b₁ - 1) b₂ c (N : ℂ) k s w) u v) x y = 0 :=
  linEulerOp_pair_PM (discreteF3Second_euler_a2_add_one N k hk)
    (discreteF3Second_euler_b1_sub_one N k hk) x y

/-- Second-order differential recursion relating `ℱ₃⁽²⁾(a₂ + 1)` and `ℱ₃⁽²⁾(b₂ - 1)`. -/
theorem discreteF3Second_euler_rec14 {a₁ a₂ b₁ b₂ c x y : ℂ} (N k : ℕ) (hk : k ≠ 0) :
    a₂ * (b₂ - 1) * discreteF3Second a₁ (a₂ + 1) b₁ b₂ c (N : ℂ) k x y -
      linEulerOp a₂ 0 1 (fun u v ↦ linEulerOp (b₂ - 1) 0 1 (fun s w ↦
        discreteF3Second a₁ a₂ b₁ (b₂ - 1) c (N : ℂ) k s w) u v) x y = 0 :=
  linEulerOp_pair_PM (discreteF3Second_euler_a2_add_one N k hk)
    (discreteF3Second_euler_b2_sub_one N k hk) x y

/-- Second-order differential recursion relating `ℱ₃⁽²⁾(a₂ + 1)` and `ℱ₃⁽²⁾(c + 1)`. -/
theorem discreteF3Second_euler_rec15 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c)
    (N k : ℕ) (hk : k ≠ 0) :
    a₂ * c * discreteF3Second a₁ (a₂ + 1) b₁ b₂ c (N : ℂ) k x y -
      linEulerOp a₂ 0 1 (fun u v ↦ linEulerOp c 1 1 (fun s w ↦
        discreteF3Second a₁ a₂ b₁ b₂ (c + 1) (N : ℂ) k s w) u v) x y = 0 :=
  linEulerOp_pair_PM (discreteF3Second_euler_a2_add_one N k hk)
    (discreteF3Second_euler_c_add_one N k hk hc) x y

/-- First-order differential recursion relating `ℱ₃⁽²⁾(a₂ + 1)` and `ℱ₃⁽²⁾(b₁ + 1)`. -/
theorem discreteF3Second_euler_rec16 {a₁ a₂ b₁ b₂ c x y : ℂ} (N k : ℕ) (hk : k ≠ 0) :
    a₂ * linEulerOp b₁ 1 0 (fun u v ↦
        discreteF3Second a₁ (a₂ + 1) b₁ b₂ c (N : ℂ) k u v) x y -
      b₁ * linEulerOp a₂ 0 1 (fun u v ↦
        discreteF3Second a₁ a₂ (b₁ + 1) b₂ c (N : ℂ) k u v) x y = 0 :=
  linEulerOp_pair_PP (discreteF3Second_eq_sum_poly a₁ a₂ b₁ b₂ c N k hk)
    (discreteF3Second_euler_a2_add_one N k hk)
    (discreteF3Second_euler_b1_add_one N k hk) x y

/-- First-order differential recursion relating `ℱ₃⁽²⁾(a₂ + 1)` and `ℱ₃⁽²⁾(b₂ + 1)`. -/
theorem discreteF3Second_euler_rec17 {a₁ a₂ b₁ b₂ c x y : ℂ} (N k : ℕ) (hk : k ≠ 0) :
    a₂ * linEulerOp b₂ 0 1 (fun u v ↦
        discreteF3Second a₁ (a₂ + 1) b₁ b₂ c (N : ℂ) k u v) x y -
      b₂ * linEulerOp a₂ 0 1 (fun u v ↦
        discreteF3Second a₁ a₂ b₁ (b₂ + 1) c (N : ℂ) k u v) x y = 0 :=
  linEulerOp_pair_PP (discreteF3Second_eq_sum_poly a₁ a₂ b₁ b₂ c N k hk)
    (discreteF3Second_euler_a2_add_one N k hk)
    (discreteF3Second_euler_b2_add_one N k hk) x y

/-- First-order differential recursion relating `ℱ₃⁽²⁾(a₂ + 1)` and `ℱ₃⁽²⁾(c - 1)`. -/
theorem discreteF3Second_euler_rec18 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc1 : NonPosIntFree (c - 1))
    (N k : ℕ) (hk : k ≠ 0) :
    a₂ * linEulerOp (c - 1) 1 1 (fun u v ↦
        discreteF3Second a₁ (a₂ + 1) b₁ b₂ c (N : ℂ) k u v) x y -
      (c - 1) * linEulerOp a₂ 0 1 (fun u v ↦
        discreteF3Second a₁ a₂ b₁ b₂ (c - 1) (N : ℂ) k u v) x y = 0 :=
  linEulerOp_pair_PP (discreteF3Second_eq_sum_poly a₁ a₂ b₁ b₂ c N k hk)
    (discreteF3Second_euler_a2_add_one N k hk)
    (discreteF3Second_euler_c_sub_one N k hk hc1) x y

/-- Second-order differential recursion relating `ℱ₃⁽²⁾(a₁ - 1)` and `ℱ₃⁽²⁾(b₁ + 1)`. -/
theorem discreteF3Second_euler_rec19 {a₁ a₂ b₁ b₂ c x y : ℂ} (N k : ℕ) (hk : k ≠ 0) :
    linEulerOp (a₁ - 1) 1 0 (fun u v ↦ linEulerOp b₁ 1 0 (fun s w ↦
        discreteF3Second (a₁ - 1) a₂ b₁ b₂ c (N : ℂ) k s w) u v) x y -
      b₁ * (a₁ - 1) * discreteF3Second a₁ a₂ (b₁ + 1) b₂ c (N : ℂ) k x y = 0 :=
  linEulerOp_pair_MP (discreteF3Second_eq_sum_poly (a₁ - 1) a₂ b₁ b₂ c N k hk)
    (discreteF3Second_euler_a1_sub_one N k hk)
    (discreteF3Second_euler_b1_add_one N k hk) x y

/-- Second-order differential recursion relating `ℱ₃⁽²⁾(a₁ - 1)` and `ℱ₃⁽²⁾(b₂ + 1)`. -/
theorem discreteF3Second_euler_rec20 {a₁ a₂ b₁ b₂ c x y : ℂ} (N k : ℕ) (hk : k ≠ 0) :
    linEulerOp (a₁ - 1) 1 0 (fun u v ↦ linEulerOp b₂ 0 1 (fun s w ↦
        discreteF3Second (a₁ - 1) a₂ b₁ b₂ c (N : ℂ) k s w) u v) x y -
      b₂ * (a₁ - 1) * discreteF3Second a₁ a₂ b₁ (b₂ + 1) c (N : ℂ) k x y = 0 :=
  linEulerOp_pair_MP (discreteF3Second_eq_sum_poly (a₁ - 1) a₂ b₁ b₂ c N k hk)
    (discreteF3Second_euler_a1_sub_one N k hk)
    (discreteF3Second_euler_b2_add_one N k hk) x y

/-- Second-order differential recursion relating `ℱ₃⁽²⁾(a₁ - 1)` and `ℱ₃⁽²⁾(c - 1)`. -/
theorem discreteF3Second_euler_rec21 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc1 : NonPosIntFree (c - 1))
    (N k : ℕ) (hk : k ≠ 0) :
    linEulerOp (a₁ - 1) 1 0 (fun u v ↦ linEulerOp (c - 1) 1 1 (fun s w ↦
        discreteF3Second (a₁ - 1) a₂ b₁ b₂ c (N : ℂ) k s w) u v) x y -
      (c - 1) * (a₁ - 1) * discreteF3Second a₁ a₂ b₁ b₂ (c - 1) (N : ℂ) k x y = 0 :=
  linEulerOp_pair_MP (discreteF3Second_eq_sum_poly (a₁ - 1) a₂ b₁ b₂ c N k hk)
    (discreteF3Second_euler_a1_sub_one N k hk)
    (discreteF3Second_euler_c_sub_one N k hk hc1) x y

/-- First-order differential recursion relating `ℱ₃⁽²⁾(a₁ - 1)` and `ℱ₃⁽²⁾(b₁ - 1)`. -/
theorem discreteF3Second_euler_rec22 {a₁ a₂ b₁ b₂ c x y : ℂ} (N k : ℕ) (hk : k ≠ 0) :
    (b₁ - 1) * linEulerOp (a₁ - 1) 1 0 (fun u v ↦
        discreteF3Second (a₁ - 1) a₂ b₁ b₂ c (N : ℂ) k u v) x y -
      (a₁ - 1) * linEulerOp (b₁ - 1) 1 0 (fun u v ↦
        discreteF3Second a₁ a₂ (b₁ - 1) b₂ c (N : ℂ) k u v) x y = 0 :=
  linEulerOp_pair_MM (discreteF3Second_euler_a1_sub_one N k hk)
    (discreteF3Second_euler_b1_sub_one N k hk) x y

/-- First-order differential recursion relating `ℱ₃⁽²⁾(a₁ - 1)` and `ℱ₃⁽²⁾(b₂ - 1)`. -/
theorem discreteF3Second_euler_rec23 {a₁ a₂ b₁ b₂ c x y : ℂ} (N k : ℕ) (hk : k ≠ 0) :
    (b₂ - 1) * linEulerOp (a₁ - 1) 1 0 (fun u v ↦
        discreteF3Second (a₁ - 1) a₂ b₁ b₂ c (N : ℂ) k u v) x y -
      (a₁ - 1) * linEulerOp (b₂ - 1) 0 1 (fun u v ↦
        discreteF3Second a₁ a₂ b₁ (b₂ - 1) c (N : ℂ) k u v) x y = 0 :=
  linEulerOp_pair_MM (discreteF3Second_euler_a1_sub_one N k hk)
    (discreteF3Second_euler_b2_sub_one N k hk) x y

/-- First-order differential recursion relating `ℱ₃⁽²⁾(a₁ - 1)` and `ℱ₃⁽²⁾(c + 1)`. -/
theorem discreteF3Second_euler_rec24 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c)
    (N k : ℕ) (hk : k ≠ 0) :
    c * linEulerOp (a₁ - 1) 1 0 (fun u v ↦
        discreteF3Second (a₁ - 1) a₂ b₁ b₂ c (N : ℂ) k u v) x y -
      (a₁ - 1) * linEulerOp c 1 1 (fun u v ↦
        discreteF3Second a₁ a₂ b₁ b₂ (c + 1) (N : ℂ) k u v) x y = 0 :=
  linEulerOp_pair_MM (discreteF3Second_euler_a1_sub_one N k hk)
    (discreteF3Second_euler_c_add_one N k hk hc) x y

/-- Second-order differential recursion relating `ℱ₃⁽²⁾(a₂ - 1)` and `ℱ₃⁽²⁾(b₁ + 1)`. -/
theorem discreteF3Second_euler_rec25 {a₁ a₂ b₁ b₂ c x y : ℂ} (N k : ℕ) (hk : k ≠ 0) :
    linEulerOp (a₂ - 1) 0 1 (fun u v ↦ linEulerOp b₁ 1 0 (fun s w ↦
        discreteF3Second a₁ (a₂ - 1) b₁ b₂ c (N : ℂ) k s w) u v) x y -
      b₁ * (a₂ - 1) * discreteF3Second a₁ a₂ (b₁ + 1) b₂ c (N : ℂ) k x y = 0 :=
  linEulerOp_pair_MP (discreteF3Second_eq_sum_poly a₁ (a₂ - 1) b₁ b₂ c N k hk)
    (discreteF3Second_euler_a2_sub_one N k hk)
    (discreteF3Second_euler_b1_add_one N k hk) x y

/-- Second-order differential recursion relating `ℱ₃⁽²⁾(a₂ - 1)` and `ℱ₃⁽²⁾(b₂ + 1)`. -/
theorem discreteF3Second_euler_rec26 {a₁ a₂ b₁ b₂ c x y : ℂ} (N k : ℕ) (hk : k ≠ 0) :
    linEulerOp (a₂ - 1) 0 1 (fun u v ↦ linEulerOp b₂ 0 1 (fun s w ↦
        discreteF3Second a₁ (a₂ - 1) b₁ b₂ c (N : ℂ) k s w) u v) x y -
      b₂ * (a₂ - 1) * discreteF3Second a₁ a₂ b₁ (b₂ + 1) c (N : ℂ) k x y = 0 :=
  linEulerOp_pair_MP (discreteF3Second_eq_sum_poly a₁ (a₂ - 1) b₁ b₂ c N k hk)
    (discreteF3Second_euler_a2_sub_one N k hk)
    (discreteF3Second_euler_b2_add_one N k hk) x y

/-- Second-order differential recursion relating `ℱ₃⁽²⁾(a₂ - 1)` and `ℱ₃⁽²⁾(c - 1)`. -/
theorem discreteF3Second_euler_rec27 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc1 : NonPosIntFree (c - 1))
    (N k : ℕ) (hk : k ≠ 0) :
    linEulerOp (a₂ - 1) 0 1 (fun u v ↦ linEulerOp (c - 1) 1 1 (fun s w ↦
        discreteF3Second a₁ (a₂ - 1) b₁ b₂ c (N : ℂ) k s w) u v) x y -
      (c - 1) * (a₂ - 1) * discreteF3Second a₁ a₂ b₁ b₂ (c - 1) (N : ℂ) k x y = 0 :=
  linEulerOp_pair_MP (discreteF3Second_eq_sum_poly a₁ (a₂ - 1) b₁ b₂ c N k hk)
    (discreteF3Second_euler_a2_sub_one N k hk)
    (discreteF3Second_euler_c_sub_one N k hk hc1) x y

/-- First-order differential recursion relating `ℱ₃⁽²⁾(a₂ - 1)` and `ℱ₃⁽²⁾(b₁ - 1)`. -/
theorem discreteF3Second_euler_rec28 {a₁ a₂ b₁ b₂ c x y : ℂ} (N k : ℕ) (hk : k ≠ 0) :
    (b₁ - 1) * linEulerOp (a₂ - 1) 0 1 (fun u v ↦
        discreteF3Second a₁ (a₂ - 1) b₁ b₂ c (N : ℂ) k u v) x y -
      (a₂ - 1) * linEulerOp (b₁ - 1) 1 0 (fun u v ↦
        discreteF3Second a₁ a₂ (b₁ - 1) b₂ c (N : ℂ) k u v) x y = 0 :=
  linEulerOp_pair_MM (discreteF3Second_euler_a2_sub_one N k hk)
    (discreteF3Second_euler_b1_sub_one N k hk) x y

/-- First-order differential recursion relating `ℱ₃⁽²⁾(a₂ - 1)` and `ℱ₃⁽²⁾(b₂ - 1)`. -/
theorem discreteF3Second_euler_rec29 {a₁ a₂ b₁ b₂ c x y : ℂ} (N k : ℕ) (hk : k ≠ 0) :
    (b₂ - 1) * linEulerOp (a₂ - 1) 0 1 (fun u v ↦
        discreteF3Second a₁ (a₂ - 1) b₁ b₂ c (N : ℂ) k u v) x y -
      (a₂ - 1) * linEulerOp (b₂ - 1) 0 1 (fun u v ↦
        discreteF3Second a₁ a₂ b₁ (b₂ - 1) c (N : ℂ) k u v) x y = 0 :=
  linEulerOp_pair_MM (discreteF3Second_euler_a2_sub_one N k hk)
    (discreteF3Second_euler_b2_sub_one N k hk) x y

/-- First-order differential recursion relating `ℱ₃⁽²⁾(a₂ - 1)` and `ℱ₃⁽²⁾(c + 1)`. -/
theorem discreteF3Second_euler_rec30 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c)
    (N k : ℕ) (hk : k ≠ 0) :
    c * linEulerOp (a₂ - 1) 0 1 (fun u v ↦
        discreteF3Second a₁ (a₂ - 1) b₁ b₂ c (N : ℂ) k u v) x y -
      (a₂ - 1) * linEulerOp c 1 1 (fun u v ↦
        discreteF3Second a₁ a₂ b₁ b₂ (c + 1) (N : ℂ) k u v) x y = 0 :=
  linEulerOp_pair_MM (discreteF3Second_euler_a2_sub_one N k hk)
    (discreteF3Second_euler_c_add_one N k hk hc) x y

/-- Second-order differential recursion relating `ℱ₃⁽²⁾(b₁ + 1)` and `ℱ₃⁽²⁾(b₁ - 1)`. -/
theorem discreteF3Second_euler_rec31 {a₁ a₂ b₁ b₂ c x y : ℂ} (N k : ℕ) (hk : k ≠ 0) :
    b₁ * (b₁ - 1) * discreteF3Second a₁ a₂ (b₁ + 1) b₂ c (N : ℂ) k x y -
      linEulerOp b₁ 1 0 (fun u v ↦ linEulerOp (b₁ - 1) 1 0 (fun s w ↦
        discreteF3Second a₁ a₂ (b₁ - 1) b₂ c (N : ℂ) k s w) u v) x y = 0 :=
  linEulerOp_pair_PM (discreteF3Second_euler_b1_add_one N k hk)
    (discreteF3Second_euler_b1_sub_one N k hk) x y

/-- First-order differential recursion relating `ℱ₃⁽²⁾(b₁ + 1)` and `ℱ₃⁽²⁾(b₂ + 1)`. -/
theorem discreteF3Second_euler_rec32 {a₁ a₂ b₁ b₂ c x y : ℂ} (N k : ℕ) (hk : k ≠ 0) :
    b₁ * linEulerOp b₂ 0 1 (fun u v ↦
        discreteF3Second a₁ a₂ (b₁ + 1) b₂ c (N : ℂ) k u v) x y -
      b₂ * linEulerOp b₁ 1 0 (fun u v ↦
        discreteF3Second a₁ a₂ b₁ (b₂ + 1) c (N : ℂ) k u v) x y = 0 :=
  linEulerOp_pair_PP (discreteF3Second_eq_sum_poly a₁ a₂ b₁ b₂ c N k hk)
    (discreteF3Second_euler_b1_add_one N k hk)
    (discreteF3Second_euler_b2_add_one N k hk) x y

/-- Second-order differential recursion relating `ℱ₃⁽²⁾(b₁ + 1)` and `ℱ₃⁽²⁾(b₂ - 1)`. -/
theorem discreteF3Second_euler_rec33 {a₁ a₂ b₁ b₂ c x y : ℂ} (N k : ℕ) (hk : k ≠ 0) :
    b₁ * (b₂ - 1) * discreteF3Second a₁ a₂ (b₁ + 1) b₂ c (N : ℂ) k x y -
      linEulerOp b₁ 1 0 (fun u v ↦ linEulerOp (b₂ - 1) 0 1 (fun s w ↦
        discreteF3Second a₁ a₂ b₁ (b₂ - 1) c (N : ℂ) k s w) u v) x y = 0 :=
  linEulerOp_pair_PM (discreteF3Second_euler_b1_add_one N k hk)
    (discreteF3Second_euler_b2_sub_one N k hk) x y

/-- First-order differential recursion relating `ℱ₃⁽²⁾(b₁ + 1)` and `ℱ₃⁽²⁾(c - 1)`. -/
theorem discreteF3Second_euler_rec34 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc1 : NonPosIntFree (c - 1))
    (N k : ℕ) (hk : k ≠ 0) :
    b₁ * linEulerOp (c - 1) 1 1 (fun u v ↦
        discreteF3Second a₁ a₂ (b₁ + 1) b₂ c (N : ℂ) k u v) x y -
      (c - 1) * linEulerOp b₁ 1 0 (fun u v ↦
        discreteF3Second a₁ a₂ b₁ b₂ (c - 1) (N : ℂ) k u v) x y = 0 :=
  linEulerOp_pair_PP (discreteF3Second_eq_sum_poly a₁ a₂ b₁ b₂ c N k hk)
    (discreteF3Second_euler_b1_add_one N k hk)
    (discreteF3Second_euler_c_sub_one N k hk hc1) x y

/-- Second-order differential recursion relating `ℱ₃⁽²⁾(b₁ + 1)` and `ℱ₃⁽²⁾(c + 1)`. -/
theorem discreteF3Second_euler_rec35 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c)
    (N k : ℕ) (hk : k ≠ 0) :
    b₁ * c * discreteF3Second a₁ a₂ (b₁ + 1) b₂ c (N : ℂ) k x y -
      linEulerOp c 1 1 (fun u v ↦ linEulerOp b₁ 1 0 (fun s w ↦
        discreteF3Second a₁ a₂ b₁ b₂ (c + 1) (N : ℂ) k s w) u v) x y = 0 :=
  linEulerOp_pair_PM_rev (discreteF3Second_eq_sum_poly a₁ a₂ b₁ b₂ (c + 1) N k hk)
    (discreteF3Second_euler_b1_add_one N k hk)
    (discreteF3Second_euler_c_add_one N k hk hc) x y

/-- Second-order differential recursion relating `ℱ₃⁽²⁾(b₂ + 1)` and `ℱ₃⁽²⁾(b₁ - 1)`. -/
theorem discreteF3Second_euler_rec36 {a₁ a₂ b₁ b₂ c x y : ℂ} (N k : ℕ) (hk : k ≠ 0) :
    b₂ * (b₁ - 1) * discreteF3Second a₁ a₂ b₁ (b₂ + 1) c (N : ℂ) k x y -
      linEulerOp b₂ 0 1 (fun u v ↦ linEulerOp (b₁ - 1) 1 0 (fun s w ↦
        discreteF3Second a₁ a₂ (b₁ - 1) b₂ c (N : ℂ) k s w) u v) x y = 0 :=
  linEulerOp_pair_PM (discreteF3Second_euler_b2_add_one N k hk)
    (discreteF3Second_euler_b1_sub_one N k hk) x y

/-- Second-order differential recursion relating `ℱ₃⁽²⁾(b₂ + 1)` and `ℱ₃⁽²⁾(b₂ - 1)`. -/
theorem discreteF3Second_euler_rec37 {a₁ a₂ b₁ b₂ c x y : ℂ} (N k : ℕ) (hk : k ≠ 0) :
    b₂ * (b₂ - 1) * discreteF3Second a₁ a₂ b₁ (b₂ + 1) c (N : ℂ) k x y -
      linEulerOp b₂ 0 1 (fun u v ↦ linEulerOp (b₂ - 1) 0 1 (fun s w ↦
        discreteF3Second a₁ a₂ b₁ (b₂ - 1) c (N : ℂ) k s w) u v) x y = 0 :=
  linEulerOp_pair_PM (discreteF3Second_euler_b2_add_one N k hk)
    (discreteF3Second_euler_b2_sub_one N k hk) x y

/-- First-order differential recursion relating `ℱ₃⁽²⁾(b₂ + 1)` and `ℱ₃⁽²⁾(c - 1)`. -/
theorem discreteF3Second_euler_rec38 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc1 : NonPosIntFree (c - 1))
    (N k : ℕ) (hk : k ≠ 0) :
    b₂ * linEulerOp (c - 1) 1 1 (fun u v ↦
        discreteF3Second a₁ a₂ b₁ (b₂ + 1) c (N : ℂ) k u v) x y -
      (c - 1) * linEulerOp b₂ 0 1 (fun u v ↦
        discreteF3Second a₁ a₂ b₁ b₂ (c - 1) (N : ℂ) k u v) x y = 0 :=
  linEulerOp_pair_PP (discreteF3Second_eq_sum_poly a₁ a₂ b₁ b₂ c N k hk)
    (discreteF3Second_euler_b2_add_one N k hk)
    (discreteF3Second_euler_c_sub_one N k hk hc1) x y

/-- Second-order differential recursion relating `ℱ₃⁽²⁾(b₂ + 1)` and `ℱ₃⁽²⁾(c + 1)`. -/
theorem discreteF3Second_euler_rec39 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c)
    (N k : ℕ) (hk : k ≠ 0) :
    b₂ * c * discreteF3Second a₁ a₂ b₁ (b₂ + 1) c (N : ℂ) k x y -
      linEulerOp c 1 1 (fun u v ↦ linEulerOp b₂ 0 1 (fun s w ↦
        discreteF3Second a₁ a₂ b₁ b₂ (c + 1) (N : ℂ) k s w) u v) x y = 0 :=
  linEulerOp_pair_PM_rev (discreteF3Second_eq_sum_poly a₁ a₂ b₁ b₂ (c + 1) N k hk)
    (discreteF3Second_euler_b2_add_one N k hk)
    (discreteF3Second_euler_c_add_one N k hk hc) x y

/-- First-order differential recursion relating `ℱ₃⁽²⁾(b₁ - 1)` and `ℱ₃⁽²⁾(b₂ - 1)`. -/
theorem discreteF3Second_euler_rec40 {a₁ a₂ b₁ b₂ c x y : ℂ} (N k : ℕ) (hk : k ≠ 0) :
    (b₂ - 1) * linEulerOp (b₁ - 1) 1 0 (fun u v ↦
        discreteF3Second a₁ a₂ (b₁ - 1) b₂ c (N : ℂ) k u v) x y -
      (b₁ - 1) * linEulerOp (b₂ - 1) 0 1 (fun u v ↦
        discreteF3Second a₁ a₂ b₁ (b₂ - 1) c (N : ℂ) k u v) x y = 0 :=
  linEulerOp_pair_MM (discreteF3Second_euler_b1_sub_one N k hk)
    (discreteF3Second_euler_b2_sub_one N k hk) x y

/-- Second-order differential recursion relating `ℱ₃⁽²⁾(b₁ - 1)` and `ℱ₃⁽²⁾(c - 1)`. -/
theorem discreteF3Second_euler_rec41 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc1 : NonPosIntFree (c - 1))
    (N k : ℕ) (hk : k ≠ 0) :
    linEulerOp (b₁ - 1) 1 0 (fun u v ↦ linEulerOp (c - 1) 1 1 (fun s w ↦
        discreteF3Second a₁ a₂ (b₁ - 1) b₂ c (N : ℂ) k s w) u v) x y -
      (c - 1) * (b₁ - 1) * discreteF3Second a₁ a₂ b₁ b₂ (c - 1) (N : ℂ) k x y = 0 :=
  linEulerOp_pair_MP (discreteF3Second_eq_sum_poly a₁ a₂ (b₁ - 1) b₂ c N k hk)
    (discreteF3Second_euler_b1_sub_one N k hk)
    (discreteF3Second_euler_c_sub_one N k hk hc1) x y

/-- First-order differential recursion relating `ℱ₃⁽²⁾(b₁ - 1)` and `ℱ₃⁽²⁾(c + 1)`. -/
theorem discreteF3Second_euler_rec42 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c)
    (N k : ℕ) (hk : k ≠ 0) :
    c * linEulerOp (b₁ - 1) 1 0 (fun u v ↦
        discreteF3Second a₁ a₂ (b₁ - 1) b₂ c (N : ℂ) k u v) x y -
      (b₁ - 1) * linEulerOp c 1 1 (fun u v ↦
        discreteF3Second a₁ a₂ b₁ b₂ (c + 1) (N : ℂ) k u v) x y = 0 :=
  linEulerOp_pair_MM (discreteF3Second_euler_b1_sub_one N k hk)
    (discreteF3Second_euler_c_add_one N k hk hc) x y

/-- Second-order differential recursion relating `ℱ₃⁽²⁾(b₂ - 1)` and `ℱ₃⁽²⁾(c - 1)`. -/
theorem discreteF3Second_euler_rec43 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc1 : NonPosIntFree (c - 1))
    (N k : ℕ) (hk : k ≠ 0) :
    linEulerOp (b₂ - 1) 0 1 (fun u v ↦ linEulerOp (c - 1) 1 1 (fun s w ↦
        discreteF3Second a₁ a₂ b₁ (b₂ - 1) c (N : ℂ) k s w) u v) x y -
      (c - 1) * (b₂ - 1) * discreteF3Second a₁ a₂ b₁ b₂ (c - 1) (N : ℂ) k x y = 0 :=
  linEulerOp_pair_MP (discreteF3Second_eq_sum_poly a₁ a₂ b₁ (b₂ - 1) c N k hk)
    (discreteF3Second_euler_b2_sub_one N k hk)
    (discreteF3Second_euler_c_sub_one N k hk hc1) x y

/-- First-order differential recursion relating `ℱ₃⁽²⁾(b₂ - 1)` and `ℱ₃⁽²⁾(c + 1)`. -/
theorem discreteF3Second_euler_rec44 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c)
    (N k : ℕ) (hk : k ≠ 0) :
    c * linEulerOp (b₂ - 1) 0 1 (fun u v ↦
        discreteF3Second a₁ a₂ b₁ (b₂ - 1) c (N : ℂ) k u v) x y -
      (b₂ - 1) * linEulerOp c 1 1 (fun u v ↦
        discreteF3Second a₁ a₂ b₁ b₂ (c + 1) (N : ℂ) k u v) x y = 0 :=
  linEulerOp_pair_MM (discreteF3Second_euler_b2_sub_one N k hk)
    (discreteF3Second_euler_c_add_one N k hk hc) x y

/-- Second-order differential recursion relating `ℱ₃⁽²⁾(c - 1)` and `ℱ₃⁽²⁾(c + 1)`. -/
theorem discreteF3Second_euler_rec45 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc1 : NonPosIntFree (c - 1))
    (N k : ℕ) (hk : k ≠ 0) :
    c * (c - 1) * discreteF3Second a₁ a₂ b₁ b₂ (c - 1) (N : ℂ) k x y -
      linEulerOp (c - 1) 1 1 (fun u v ↦ linEulerOp c 1 1 (fun s w ↦
        discreteF3Second a₁ a₂ b₁ b₂ (c + 1) (N : ℂ) k s w) u v) x y = 0 := by
  have hc : NonPosIntFree c := by simpa using hc1.add_one
  rw [mul_comm c (c - 1)]
  exact linEulerOp_pair_PM (discreteF3Second_euler_c_sub_one N k hk hc1)
    (discreteF3Second_euler_c_add_one N k hk hc) x y

/-! ### 2. Seventeen Difference–Differential Recursion Relations for `ℱ₃⁽²⁾` -/

private lemma linThetaTimeOp_linEulerOp_discreteF3Second
    (a₁ a₂ b₁ b₂ c : ℂ) (N k : ℕ) (hk : k ≠ 0) (α₀ α₁ β₀ β₁ β₂ x y : ℂ) :
    linThetaTimeOp α₀ α₁ k
        (fun s u v ↦ linEulerOp β₀ β₁ β₂
          (fun u' v' ↦ discreteF3Second a₁ a₂ b₁ b₂ c s k u' v') u v) (N : ℂ) x y =
      linEulerOp α₀ α₁ α₁
        (fun u v ↦ linEulerOp β₀ β₁ β₂
          (fun u' v' ↦ discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k u' v') u v) x y := by
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  let C : ℕ × ℕ → ℂ := fun p ↦
    (β₀ + β₁ * (p.1 : ℂ) + β₂ * (p.2 : ℂ)) * poch a₁ p.1 * poch a₂ p.2 * poch b₁ p.1 *
      poch b₂ p.2 / (poch c (p.1 + p.2) * (p.1 ! : ℂ) * (p.2 ! : ℂ))
  let T : ℕ → ℕ × ℕ → ℂ := fun M p ↦
    (-1 : ℂ) ^ ((p.1 + p.2) * k) * poch (-(M : ℂ)) ((p.1 + p.2) * k)
  have hL_nat : ∀ M : ℕ, ∀ u v : ℂ,
      linEulerOp β₀ β₁ β₂
          (fun u' v' ↦ discreteF3Second a₁ a₂ b₁ b₂ c (M : ℂ) k u' v') u v =
        ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
          (C p * T M p) * u ^ p.1 * v ^ p.2 := by
    intro M u v
    rw [linEulerOp_discreteF3Second _ _ _ _ _ M k hk]
    refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
    simp only [discreteF3SecondTerm_def, C, T]; ring
  have hR_fn : (fun u v ↦ linEulerOp β₀ β₁ β₂
        (fun u' v' ↦ discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k u' v') u v) =
      fun u v ↦ ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        (C p * T N p) * u ^ p.1 * v ^ p.2 :=
    funext fun u ↦ funext fun v ↦ hL_nat N u v
  rw [hR_fn, linEulerOp_bivariate_sum]
  cases N with
  | zero =>
    have h0 := hL_nat 0 x y
    rw [Nat.cast_zero] at h0
    rw [linThetaTimeOp_apply, thetaDiffOp_apply, Nat.cast_zero, zero_mul, mul_zero, mul_zero,
      add_zero, h0]
    simp
  | succ M =>
    have hcast : ((M + 1 : ℕ) : ℂ) - 1 = (M : ℂ) := by push_cast; ring
    have hM_ext : ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
          (C p * T M p) * x ^ p.1 * y ^ p.2 =
        ∑ p ∈ Finset.range (M + 2) ×ˢ Finset.range (M + 2),
          (C p * T M p) * x ^ p.1 * y ^ p.2 := by
      refine Finset.sum_subset (Finset.product_subset_product
        (Finset.range_mono (by omega)) (Finset.range_mono (by omega))) ?_
      rintro ⟨m, n⟩ _ hp
      simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
      have hlt : M < (m + n) * k := by
        have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
        rcases hp with hm | hn <;> nlinarith
      simp [T, poch_neg_nat_mul_eq_zero hlt]
    rw [linThetaTimeOp_apply, thetaDiffOp_apply, hcast, hL_nat (M + 1) x y, hL_nat M x y,
      hM_ext, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
    have hact : ((M + 1 : ℕ) : ℂ) * (T (M + 1) (m, n) - T M (m, n)) =
        (((m + n) * k : ℕ) : ℂ) * T (M + 1) (m, n) := by
      have h := thetaDiffOp_neg_one_pow_poch ((m + n) * k) ((M + 1 : ℕ) : ℂ)
      rw [thetaDiffOp_apply, hcast] at h
      simpa [T] using h
    have hdiff :
        ((M + 1 : ℕ) : ℂ) * ((C (m, n) * T (M + 1) (m, n)) * x ^ m * y ^ n -
            (C (m, n) * T M (m, n)) * x ^ m * y ^ n) =
          C (m, n) * x ^ m * y ^ n *
            (((M + 1 : ℕ) : ℂ) * (T (M + 1) (m, n) - T M (m, n))) := by ring
    rw [hdiff, hact]
    push_cast
    field_simp [hkC]
    ring

/-- Difference–differential recursion relating `ℱ₃⁽²⁾(a₁ + 1)` and `ℱ₃⁽²⁾(c + 1)`. -/
theorem discreteF3Second_eulerTime_rec01 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c)
    (N k : ℕ) (hk : k ≠ 0) :
    a₁ * c * discreteF3Second (a₁ + 1) a₂ b₁ b₂ c (N : ℂ) k x y -
      linEulerOp a₁ 1 0 (fun u v ↦ linThetaTimeOp c 1 k
        (fun s u' v' ↦ discreteF3Second a₁ a₂ b₁ b₂ (c + 1) s k u' v') (N : ℂ) u v) x y = 0 :=
  linEulerTimeOp_pair_PM
    (F₀ := fun s u v ↦ discreteF3Second a₁ a₂ b₁ b₂ c s k u v)
    (F₁ := fun s u v ↦ discreteF3Second (a₁ + 1) a₂ b₁ b₂ c s k u v)
    (F₂ := fun s u v ↦ discreteF3Second a₁ a₂ b₁ b₂ (c + 1) s k u v)
    (fun M ↦ discreteF3Second_euler_a1_add_one M k hk)
    (fun M ↦ discreteF3Second_thetaTime_c_add_one M k hk hc) N x y

/-- Difference–differential recursion relating `ℱ₃⁽²⁾(a₁ + 1)` and `ℱ₃⁽²⁾(c - 1)`. -/
theorem discreteF3Second_eulerTime_rec02 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc1 : NonPosIntFree (c - 1))
    (N k : ℕ) (hk : k ≠ 0) :
    a₁ * linThetaTimeOp (c - 1) 1 k
        (fun s u v ↦ discreteF3Second (a₁ + 1) a₂ b₁ b₂ c s k u v) (N : ℂ) x y -
      (c - 1) * linEulerOp a₁ 1 0 (fun u v ↦
        discreteF3Second a₁ a₂ b₁ b₂ (c - 1) (N : ℂ) k u v) x y = 0 := by
  rw [linThetaTimeOp_eq_linEulerOp_discreteF3Second _ _ _ _ _ _ _ N k hk]
  exact discreteF3Second_euler_rec07 hc1 N k hk

/-- Difference–differential recursion relating `ℱ₃⁽²⁾(a₁ - 1)` and `ℱ₃⁽²⁾(c - 1)`. -/
theorem discreteF3Second_eulerTime_rec03 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc1 : NonPosIntFree (c - 1))
    (N k : ℕ) (hk : k ≠ 0) :
    linEulerOp (a₁ - 1) 1 0 (fun u v ↦ linThetaTimeOp (c - 1) 1 k
        (fun s u' v' ↦ discreteF3Second (a₁ - 1) a₂ b₁ b₂ c s k u' v') (N : ℂ) u v) x y -
      (c - 1) * (a₁ - 1) * discreteF3Second a₁ a₂ b₁ b₂ (c - 1) (N : ℂ) k x y = 0 := by
  simp_rw [linThetaTimeOp_eq_linEulerOp_discreteF3Second _ _ _ _ _ _ _ N k hk]
  exact discreteF3Second_euler_rec21 hc1 N k hk

/-- Difference–differential recursion relating `ℱ₃⁽²⁾(a₁ - 1)` and `ℱ₃⁽²⁾(c + 1)`. -/
theorem discreteF3Second_eulerTime_rec04 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c)
    (N k : ℕ) (hk : k ≠ 0) :
    c * linEulerOp (a₁ - 1) 1 0 (fun u v ↦
        discreteF3Second (a₁ - 1) a₂ b₁ b₂ c (N : ℂ) k u v) x y -
      (a₁ - 1) * linThetaTimeOp c 1 k
        (fun s u v ↦ discreteF3Second a₁ a₂ b₁ b₂ (c + 1) s k u v) (N : ℂ) x y = 0 :=
  linEulerTimeOp_pair_MM
    (F₀ := fun s u v ↦ discreteF3Second a₁ a₂ b₁ b₂ c s k u v)
    (F₁ := fun s u v ↦ discreteF3Second (a₁ - 1) a₂ b₁ b₂ c s k u v)
    (F₂ := fun s u v ↦ discreteF3Second a₁ a₂ b₁ b₂ (c + 1) s k u v)
    (fun M ↦ discreteF3Second_euler_a1_sub_one M k hk)
    (fun M ↦ discreteF3Second_thetaTime_c_add_one M k hk hc) N x y

/-- Difference–differential recursion relating `ℱ₃⁽²⁾(a₂ + 1)` and `ℱ₃⁽²⁾(c + 1)`. -/
theorem discreteF3Second_eulerTime_rec05 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c)
    (N k : ℕ) (hk : k ≠ 0) :
    a₂ * c * discreteF3Second a₁ (a₂ + 1) b₁ b₂ c (N : ℂ) k x y -
      linEulerOp a₂ 0 1 (fun u v ↦ linThetaTimeOp c 1 k
        (fun s u' v' ↦ discreteF3Second a₁ a₂ b₁ b₂ (c + 1) s k u' v') (N : ℂ) u v) x y = 0 :=
  linEulerTimeOp_pair_PM
    (F₀ := fun s u v ↦ discreteF3Second a₁ a₂ b₁ b₂ c s k u v)
    (F₁ := fun s u v ↦ discreteF3Second a₁ (a₂ + 1) b₁ b₂ c s k u v)
    (F₂ := fun s u v ↦ discreteF3Second a₁ a₂ b₁ b₂ (c + 1) s k u v)
    (fun M ↦ discreteF3Second_euler_a2_add_one M k hk)
    (fun M ↦ discreteF3Second_thetaTime_c_add_one M k hk hc) N x y

/-- Difference–differential recursion relating `ℱ₃⁽²⁾(a₂ + 1)` and `ℱ₃⁽²⁾(c - 1)`. -/
theorem discreteF3Second_eulerTime_rec06 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc1 : NonPosIntFree (c - 1))
    (N k : ℕ) (hk : k ≠ 0) :
    a₂ * linThetaTimeOp (c - 1) 1 k
        (fun s u v ↦ discreteF3Second a₁ (a₂ + 1) b₁ b₂ c s k u v) (N : ℂ) x y -
      (c - 1) * linEulerOp a₂ 0 1 (fun u v ↦
        discreteF3Second a₁ a₂ b₁ b₂ (c - 1) (N : ℂ) k u v) x y = 0 := by
  rw [linThetaTimeOp_eq_linEulerOp_discreteF3Second _ _ _ _ _ _ _ N k hk]
  exact discreteF3Second_euler_rec18 hc1 N k hk

/-- Difference–differential recursion relating `ℱ₃⁽²⁾(a₂ - 1)` and `ℱ₃⁽²⁾(c - 1)`. -/
theorem discreteF3Second_eulerTime_rec07 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc1 : NonPosIntFree (c - 1))
    (N k : ℕ) (hk : k ≠ 0) :
    linEulerOp (a₂ - 1) 0 1 (fun u v ↦ linThetaTimeOp (c - 1) 1 k
        (fun s u' v' ↦ discreteF3Second a₁ (a₂ - 1) b₁ b₂ c s k u' v') (N : ℂ) u v) x y -
      (c - 1) * (a₂ - 1) * discreteF3Second a₁ a₂ b₁ b₂ (c - 1) (N : ℂ) k x y = 0 := by
  simp_rw [linThetaTimeOp_eq_linEulerOp_discreteF3Second _ _ _ _ _ _ _ N k hk]
  exact discreteF3Second_euler_rec27 hc1 N k hk

/-- Difference–differential recursion relating `ℱ₃⁽²⁾(a₂ - 1)` and `ℱ₃⁽²⁾(c + 1)`. -/
theorem discreteF3Second_eulerTime_rec08 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c)
    (N k : ℕ) (hk : k ≠ 0) :
    c * linEulerOp (a₂ - 1) 0 1 (fun u v ↦
        discreteF3Second a₁ (a₂ - 1) b₁ b₂ c (N : ℂ) k u v) x y -
      (a₂ - 1) * linThetaTimeOp c 1 k
        (fun s u v ↦ discreteF3Second a₁ a₂ b₁ b₂ (c + 1) s k u v) (N : ℂ) x y = 0 :=
  linEulerTimeOp_pair_MM
    (F₀ := fun s u v ↦ discreteF3Second a₁ a₂ b₁ b₂ c s k u v)
    (F₁ := fun s u v ↦ discreteF3Second a₁ (a₂ - 1) b₁ b₂ c s k u v)
    (F₂ := fun s u v ↦ discreteF3Second a₁ a₂ b₁ b₂ (c + 1) s k u v)
    (fun M ↦ discreteF3Second_euler_a2_sub_one M k hk)
    (fun M ↦ discreteF3Second_thetaTime_c_add_one M k hk hc) N x y

/-- Difference–differential recursion relating `ℱ₃⁽²⁾(b₁ + 1)` and `ℱ₃⁽²⁾(c - 1)`. -/
theorem discreteF3Second_eulerTime_rec09 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc1 : NonPosIntFree (c - 1))
    (N k : ℕ) (hk : k ≠ 0) :
    b₁ * linThetaTimeOp (c - 1) 1 k
        (fun s u v ↦ discreteF3Second a₁ a₂ (b₁ + 1) b₂ c s k u v) (N : ℂ) x y -
      (c - 1) * linEulerOp b₁ 1 0 (fun u v ↦
        discreteF3Second a₁ a₂ b₁ b₂ (c - 1) (N : ℂ) k u v) x y = 0 := by
  rw [linThetaTimeOp_eq_linEulerOp_discreteF3Second _ _ _ _ _ _ _ N k hk]
  exact discreteF3Second_euler_rec34 hc1 N k hk

/-- Difference–differential recursion relating `ℱ₃⁽²⁾(b₁ + 1)` and `ℱ₃⁽²⁾(c + 1)`. -/
theorem discreteF3Second_eulerTime_rec10 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c)
    (N k : ℕ) (hk : k ≠ 0) :
    b₁ * c * discreteF3Second a₁ a₂ (b₁ + 1) b₂ c (N : ℂ) k x y -
      linThetaTimeOp c 1 k (fun s u v ↦ linEulerOp b₁ 1 0
        (fun u' v' ↦ discreteF3Second a₁ a₂ b₁ b₂ (c + 1) s k u' v') u v) (N : ℂ) x y = 0 := by
  rw [linThetaTimeOp_linEulerOp_discreteF3Second _ _ _ _ _ N k hk]
  exact discreteF3Second_euler_rec35 hc N k hk

/-- Difference–differential recursion relating `ℱ₃⁽²⁾(b₂ + 1)` and `ℱ₃⁽²⁾(c - 1)`. -/
theorem discreteF3Second_eulerTime_rec11 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc1 : NonPosIntFree (c - 1))
    (N k : ℕ) (hk : k ≠ 0) :
    b₂ * linThetaTimeOp (c - 1) 1 k
        (fun s u v ↦ discreteF3Second a₁ a₂ b₁ (b₂ + 1) c s k u v) (N : ℂ) x y -
      (c - 1) * linEulerOp b₂ 0 1 (fun u v ↦
        discreteF3Second a₁ a₂ b₁ b₂ (c - 1) (N : ℂ) k u v) x y = 0 := by
  rw [linThetaTimeOp_eq_linEulerOp_discreteF3Second _ _ _ _ _ _ _ N k hk]
  exact discreteF3Second_euler_rec38 hc1 N k hk

/-- Difference–differential recursion relating `ℱ₃⁽²⁾(b₂ + 1)` and `ℱ₃⁽²⁾(c + 1)`. -/
theorem discreteF3Second_eulerTime_rec12 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c)
    (N k : ℕ) (hk : k ≠ 0) :
    b₂ * c * discreteF3Second a₁ a₂ b₁ (b₂ + 1) c (N : ℂ) k x y -
      linThetaTimeOp c 1 k (fun s u v ↦ linEulerOp b₂ 0 1
        (fun u' v' ↦ discreteF3Second a₁ a₂ b₁ b₂ (c + 1) s k u' v') u v) (N : ℂ) x y = 0 := by
  rw [linThetaTimeOp_linEulerOp_discreteF3Second _ _ _ _ _ N k hk]
  exact discreteF3Second_euler_rec39 hc N k hk

/-- Difference–differential recursion relating `ℱ₃⁽²⁾(b₁ - 1)` and `ℱ₃⁽²⁾(c - 1)`. -/
theorem discreteF3Second_eulerTime_rec13 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc1 : NonPosIntFree (c - 1))
    (N k : ℕ) (hk : k ≠ 0) :
    linEulerOp (b₁ - 1) 1 0 (fun u v ↦ linThetaTimeOp (c - 1) 1 k
        (fun s u' v' ↦ discreteF3Second a₁ a₂ (b₁ - 1) b₂ c s k u' v') (N : ℂ) u v) x y -
      (c - 1) * (b₁ - 1) * discreteF3Second a₁ a₂ b₁ b₂ (c - 1) (N : ℂ) k x y = 0 := by
  simp_rw [linThetaTimeOp_eq_linEulerOp_discreteF3Second _ _ _ _ _ _ _ N k hk]
  exact discreteF3Second_euler_rec41 hc1 N k hk

/-- Difference–differential recursion relating `ℱ₃⁽²⁾(b₁ - 1)` and `ℱ₃⁽²⁾(c + 1)`. -/
theorem discreteF3Second_eulerTime_rec14 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c)
    (N k : ℕ) (hk : k ≠ 0) :
    c * linEulerOp (b₁ - 1) 1 0 (fun u v ↦
        discreteF3Second a₁ a₂ (b₁ - 1) b₂ c (N : ℂ) k u v) x y -
      (b₁ - 1) * linThetaTimeOp c 1 k
        (fun s u v ↦ discreteF3Second a₁ a₂ b₁ b₂ (c + 1) s k u v) (N : ℂ) x y = 0 :=
  linEulerTimeOp_pair_MM
    (F₀ := fun s u v ↦ discreteF3Second a₁ a₂ b₁ b₂ c s k u v)
    (F₁ := fun s u v ↦ discreteF3Second a₁ a₂ (b₁ - 1) b₂ c s k u v)
    (F₂ := fun s u v ↦ discreteF3Second a₁ a₂ b₁ b₂ (c + 1) s k u v)
    (fun M ↦ discreteF3Second_euler_b1_sub_one M k hk)
    (fun M ↦ discreteF3Second_thetaTime_c_add_one M k hk hc) N x y

/-- Difference–differential recursion relating `ℱ₃⁽²⁾(b₂ - 1)` and `ℱ₃⁽²⁾(c - 1)`. -/
theorem discreteF3Second_eulerTime_rec15 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc1 : NonPosIntFree (c - 1))
    (N k : ℕ) (hk : k ≠ 0) :
    linEulerOp (b₂ - 1) 0 1 (fun u v ↦ linThetaTimeOp (c - 1) 1 k
        (fun s u' v' ↦ discreteF3Second a₁ a₂ b₁ (b₂ - 1) c s k u' v') (N : ℂ) u v) x y -
      (c - 1) * (b₂ - 1) * discreteF3Second a₁ a₂ b₁ b₂ (c - 1) (N : ℂ) k x y = 0 := by
  simp_rw [linThetaTimeOp_eq_linEulerOp_discreteF3Second _ _ _ _ _ _ _ N k hk]
  exact discreteF3Second_euler_rec43 hc1 N k hk

/-- Difference–differential recursion relating `ℱ₃⁽²⁾(b₂ - 1)` and `ℱ₃⁽²⁾(c + 1)`. -/
theorem discreteF3Second_eulerTime_rec16 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c)
    (N k : ℕ) (hk : k ≠ 0) :
    c * linEulerOp (b₂ - 1) 0 1 (fun u v ↦
        discreteF3Second a₁ a₂ b₁ (b₂ - 1) c (N : ℂ) k u v) x y -
      (b₂ - 1) * linThetaTimeOp c 1 k
        (fun s u v ↦ discreteF3Second a₁ a₂ b₁ b₂ (c + 1) s k u v) (N : ℂ) x y = 0 :=
  linEulerTimeOp_pair_MM
    (F₀ := fun s u v ↦ discreteF3Second a₁ a₂ b₁ b₂ c s k u v)
    (F₁ := fun s u v ↦ discreteF3Second a₁ a₂ b₁ (b₂ - 1) c s k u v)
    (F₂ := fun s u v ↦ discreteF3Second a₁ a₂ b₁ b₂ (c + 1) s k u v)
    (fun M ↦ discreteF3Second_euler_b2_sub_one M k hk)
    (fun M ↦ discreteF3Second_thetaTime_c_add_one M k hk hc) N x y

/-- Difference–differential recursion relating `ℱ₃⁽²⁾(c - 1)` and `ℱ₃⁽²⁾(c + 1)`. -/
theorem discreteF3Second_eulerTime_rec17 {a₁ a₂ b₁ b₂ c x y : ℂ} (hc1 : NonPosIntFree (c - 1))
    (N k : ℕ) (hk : k ≠ 0) :
    c * (c - 1) * discreteF3Second a₁ a₂ b₁ b₂ (c - 1) (N : ℂ) k x y -
      linThetaTimeOp (c - 1) 1 k (fun s u v ↦ linThetaTimeOp c 1 k
        (fun w u' v' ↦ discreteF3Second a₁ a₂ b₁ b₂ (c + 1) w k u' v') s u v)
        (N : ℂ) x y = 0 := by
  have hc : NonPosIntFree c := by simpa using hc1.add_one
  rw [mul_comm c (c - 1)]
  exact linThetaTimeOp_pair_PM
    (F₀ := fun s u v ↦ discreteF3Second a₁ a₂ b₁ b₂ c s k u v)
    (F₁ := fun s u v ↦ discreteF3Second a₁ a₂ b₁ b₂ (c - 1) s k u v)
    (F₂ := fun s u v ↦ discreteF3Second a₁ a₂ b₁ b₂ (c + 1) s k u v)
    (fun M ↦ discreteF3Second_thetaTime_c_sub_one M k hk hc1)
    (fun M ↦ discreteF3Second_thetaTime_c_add_one M k hk hc) N x y

end Papers.arxiv_2401_07509
