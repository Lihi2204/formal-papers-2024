module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron D.C. Angel, John Rafael M. Antalan,
   John Loureynz F. Gamurot, Richard P. Tagle, "Edge-graceful usual fan graphs",
   arXiv:2412.08338, https://arxiv.org/abs/2412.08338. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2412_08338.Defs
public import Mathlib.Data.Finset.Basic

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


/-!
# Quadratic Diophantine Reduction and Divisibility Analysis for Usual Fan Graphs

This module formalizes the quadratic Diophantine transformation from Section 2.3 and the
divisibility and Diophantine classification for usual fan graphs $F_{1,n}$ from Section 3 of
*Edge-graceful usual fan graphs* (`arXiv:2412.08338`).

## Main declarations

* `Papers.arxiv_2412_08338.quadratic_diophantine_identity`,
  `Papers.arxiv_2412_08338.quadratic_diophantine_transform`,
  `Papers.arxiv_2412_08338.quadratic_diophantine_inv`
* `Papers.arxiv_2412_08338.quadratic_diophantine_c_zero_factor`,
  `Papers.arxiv_2412_08338.quadratic_diophantine_factor_pair`
* `Papers.arxiv_2412_08338.lo_condition_usualFanGraph`,
  `Papers.arxiv_2412_08338.usualFanGraph_pell_reduction`
* `Papers.arxiv_2412_08338.fan_diophantine_solutions_iff`,
  `Papers.arxiv_2412_08338.lo_necessary_usualFanGraph`

## Source correspondence

* `Lemma 2.9`: `quadratic_diophantine_identity`, `quadratic_diophantine_transform`,
  `quadratic_diophantine_inv`
* `Remark 2.10`: `quadratic_diophantine_c_zero_factor`, `quadratic_diophantine_factor_pair`
* `Section 3` (reduction of Lo's condition for $F_{1,n}$): `lo_condition_usualFanGraph`,
  `usualFanGraph_pell_reduction`
* `Table 1`: `fan_diophantine_solutions_iff`
* `Theorem 3.1` (necessary direction): `lo_necessary_usualFanGraph`
-/

@[expose] public section

namespace Papers.arxiv_2412_08338

/-! ### Quadratic Diophantine transformation -/

section QuadraticDiophantine

/-- Exact polynomial identity underlying the quadratic Diophantine reduction: for
`D = b ^ 2 - 4 * a * c`, `E = b * d - 2 * a * e`, `F = d ^ 2 - 4 * a * f`, `X = D * y + E`,
`Y = 2 * a * x + b * y + d`, and `N = E ^ 2 - D * F`, we have
`X ^ 2 - D * Y ^ 2 - N = -4 * a * D * (a * x ^ 2 + b * x * y + c * y ^ 2 + d * x + e * y + f)`. -/
theorem quadratic_diophantine_identity (a b c d e f x y : ℤ) :
    let D := b ^ 2 - 4 * a * c
    let E := b * d - 2 * a * e
    let F := d ^ 2 - 4 * a * f
    let X := D * y + E
    let Y := 2 * a * x + b * y + d
    let N := E ^ 2 - D * F
    X ^ 2 - D * Y ^ 2 - N =
      -4 * a * D * (a * x ^ 2 + b * x * y + c * y ^ 2 + d * x + e * y + f) := by
  dsimp only
  ring

/-- Forward direction of the quadratic Diophantine transformation: any integer solution `(x, y)`
of `a * x ^ 2 + b * x * y + c * y ^ 2 + d * x + e * y + f = 0` maps to an integer solution
`(X, Y) = (D * y + E, 2 * a * x + b * y + d)` of `X ^ 2 - D * Y ^ 2 = N`. -/
theorem quadratic_diophantine_transform {a b c d e f x y : ℤ}
    (h : a * x ^ 2 + b * x * y + c * y ^ 2 + d * x + e * y + f = 0) :
    let D := b ^ 2 - 4 * a * c
    let E := b * d - 2 * a * e
    let F := d ^ 2 - 4 * a * f
    let X := D * y + E
    let Y := 2 * a * x + b * y + d
    let N := E ^ 2 - D * F
    X ^ 2 - D * Y ^ 2 = N := by
  dsimp only
  have hid := quadratic_diophantine_identity a b c d e f x y
  dsimp only at hid
  rw [h] at hid
  linarith

/-- Inverse recovery for the quadratic Diophantine transformation: when `a ≠ 0`, `D ≠ 0`,
`X ^ 2 - D * Y ^ 2 = N`, `D ∣ X - E`, and `2 * a ∣ Y - b * ((X - E) / D) - d`, setting
`y = (X - E) / D` and `x = (Y - b * y - d) / (2 * a)` recovers an integer solution of
`a * x ^ 2 + b * x * y + c * y ^ 2 + d * x + e * y + f = 0`. -/
theorem quadratic_diophantine_inv {a b c d e f X Y : ℤ}
    (ha : a ≠ 0)
    (hD : b ^ 2 - 4 * a * c ≠ 0)
    (hPell :
      X ^ 2 - (b ^ 2 - 4 * a * c) * Y ^ 2 =
        (b * d - 2 * a * e) ^ 2 - (b ^ 2 - 4 * a * c) * (d ^ 2 - 4 * a * f))
    (hdivY : (b ^ 2 - 4 * a * c) ∣ X - (b * d - 2 * a * e))
    (hdivX :
      (2 * a) ∣ Y - b * ((X - (b * d - 2 * a * e)) / (b ^ 2 - 4 * a * c)) - d) :
    let D := b ^ 2 - 4 * a * c
    let E := b * d - 2 * a * e
    let y := (X - E) / D
    let x := (Y - b * y - d) / (2 * a)
    D * y + E = X ∧
      2 * a * x + b * y + d = Y ∧
      a * x ^ 2 + b * x * y + c * y ^ 2 + d * x + e * y + f = 0 := by
  dsimp only
  set D := b ^ 2 - 4 * a * c
  set E := b * d - 2 * a * e
  set y := (X - E) / D
  set x := (Y - b * y - d) / (2 * a)
  have hy : D * y + E = X := by
    have hmul : D * y = X - E := Int.mul_ediv_cancel' hdivY
    linarith
  have hx : 2 * a * x + b * y + d = Y := by
    have hmul : 2 * a * x = Y - b * y - d := Int.mul_ediv_cancel' hdivX
    linarith
  refine ⟨hy, hx, ?_⟩
  have hid := quadratic_diophantine_identity a b c d e f x y
  dsimp only at hid
  rw [hy, hx, hPell, sub_self] at hid
  have hprod : (-4 * a * D) * (a * x ^ 2 + b * x * y + c * y ^ 2 + d * x + e * y + f) = 0 :=
    hid.symm
  rcases mul_eq_zero.mp hprod with hzero | hsol
  · exfalso
    have h4 : (-4 : ℤ) ≠ 0 := by decide
    have h4a : -4 * a ≠ 0 := mul_ne_zero h4 ha
    exact mul_ne_zero h4a hD hzero
  · exact hsol

/-- Difference-of-squares factorization when `c = 0`:
`X ^ 2 - b ^ 2 * Y ^ 2 = (X + b * Y) * (X - b * Y)`. -/
theorem quadratic_diophantine_c_zero_factor (b X Y : ℤ) :
    X ^ 2 - b ^ 2 * Y ^ 2 = (X + b * Y) * (X - b * Y) := by
  ring

/-- Linear system recovery from a factor pair `X + b * Y = N₁` and `X - b * Y = N₂`. -/
theorem quadratic_diophantine_factor_pair {b X Y N₁ N₂ : ℤ}
    (h₁ : X + b * Y = N₁) (h₂ : X - b * Y = N₂) :
    2 * X = N₁ + N₂ ∧ 2 * b * Y = N₁ - N₂ := by
  constructor <;> linarith

end QuadraticDiophantine

/-! ### Divisibility and Diophantine classification for usual fan graphs -/

section FanDiophantine

/-- For `1 ≤ n`, Lo's multiplicative divisibility condition for `usualFanGraph n` (which has
`p = n + 1` vertices and `q = 2 * n - 1` edges) is equivalent to the existence of an integer `k`
satisfying `7 * n ^ 2 - 5 * n - 2 * n * k - 2 * k = 0`. -/
theorem lo_condition_usualFanGraph {n : ℕ} (hn : 1 ≤ n) :
    ((2 * Fintype.card (Fin 1 ⊕ Fin n) : ℕ) : ℤ) ∣
      2 * ((Fintype.card (usualFanGraph n).edgeSet : ℤ) ^ 2 +
            (Fintype.card (usualFanGraph n).edgeSet : ℤ)) -
        (Fintype.card (Fin 1 ⊕ Fin n) : ℤ) * ((Fintype.card (Fin 1 ⊕ Fin n) : ℤ) - 1) ↔
    ∃ k : ℤ, 7 * (n : ℤ) ^ 2 - 5 * (n : ℤ) - 2 * (n : ℤ) * k - 2 * k = 0 := by
  rw [card_verts_usualFanGraph, card_edges_usualFanGraph hn]
  have hcast_e : ((2 * n - 1 : ℕ) : ℤ) = 2 * (n : ℤ) - 1 := by
    omega
  rw [hcast_e]
  have hnum :
      2 * ((2 * (n : ℤ) - 1) ^ 2 + (2 * (n : ℤ) - 1)) -
        ((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - 1) =
      7 * (n : ℤ) ^ 2 - 5 * (n : ℤ) := by
    push_cast
    ring
  have hden : ((2 * (n + 1) : ℕ) : ℤ) = 2 * ((n : ℤ) + 1) := by
    push_cast
    ring
  rw [hnum, hden]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    linarith [show 2 * ((n : ℤ) + 1) * k = 2 * (n : ℤ) * k + 2 * k by ring]
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    linarith [show 2 * ((n : ℤ) + 1) * k = 2 * (n : ℤ) * k + 2 * k by ring]

/-- Equivalence between `7 * n ^ 2 - 5 * n - 2 * n * k - 2 * k = 0` and the transformed equation
`X ^ 2 - 4 * Y ^ 2 = 1344` under `X = 4 * k + 38` and `Y = 14 * n - 2 * k - 5`. -/
theorem usualFanGraph_pell_reduction (n k : ℤ) :
    7 * n ^ 2 - 5 * n - 2 * n * k - 2 * k = 0 ↔
      (4 * k + 38) ^ 2 - 4 * (14 * n - 2 * k - 5) ^ 2 = 1344 := by
  have hid :
      (4 * k + 38) ^ 2 - 4 * (14 * n - 2 * k - 5) ^ 2 - 1344 =
        -112 * (7 * n ^ 2 - 5 * n - 2 * n * k - 2 * k) := by
    ring
  constructor
  · intro h
    rw [h] at hid
    linarith
  · intro h
    rw [h, sub_self] at hid
    linarith

/-- Complete classification of integer solutions `(n, k)` to
`7 * n ^ 2 - 5 * n - 2 * n * k - 2 * k = 0`:
the solutions are precisely `(11, 33)`, `(3, 6)`, `(2, 3)`, `(0, 0)`, `(-13, -52)`, `(-5, -25)`,
`(-4, -22)`, and `(-2, -19)`. -/
theorem fan_diophantine_solutions_iff (n k : ℤ) :
    7 * n ^ 2 - 5 * n - 2 * n * k - 2 * k = 0 ↔
      (n, k) ∈ ({(11, 33), (3, 6), (2, 3), (0, 0),
        (-13, -52), (-5, -25), (-4, -22), (-2, -19)} : Finset (ℤ × ℤ)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · intro h
    have hfac : (n + 1) * (2 * k - 7 * n + 12) = 12 := by
      linarith [show (n + 1) * (2 * k - 7 * n + 12) =
        -(7 * n ^ 2 - 5 * n - 2 * n * k - 2 * k) + 12 by ring]
    have hdvd : (n + 1) ∣ (12 : ℤ) := ⟨2 * k - 7 * n + 12, hfac.symm⟩
    have hnat_dvd : (n + 1).natAbs ∣ 12 := Int.natAbs_dvd_natAbs.mpr hdvd
    have hle : (n + 1).natAbs ≤ 12 := Nat.le_of_dvd (by decide) hnat_dvd
    have hn_bounds : -13 ≤ n ∧ n ≤ 11 := by omega
    rcases hn_bounds with ⟨hlo, hhi⟩
    interval_cases n <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- Necessary condition for edge-gracefulness of usual fan graphs: if `1 ≤ n` and `usualFanGraph n`
is edge-graceful, then `n = 2`, `n = 3`, or `n = 11`. -/
theorem lo_necessary_usualFanGraph {n : ℕ} (hn : 1 ≤ n)
    (hG : IsEdgeGraceful (usualFanGraph n)) :
    n = 2 ∨ n = 3 ∨ n = 11 := by
  obtain ⟨k, hk⟩ := (lo_condition_usualFanGraph hn).mp (lo_theorem_mul_two (usualFanGraph n) hG)
  rw [fan_diophantine_solutions_iff] at hk
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hk
  omega

end FanDiophantine

end Papers.arxiv_2412_08338
