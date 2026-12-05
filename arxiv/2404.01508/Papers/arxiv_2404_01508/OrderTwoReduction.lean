module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Angel Lopez, "A Complete Congruence
   System for the Erdos-Straus Conjecture", arXiv:2404.01508, https://arxiv.org/abs/2404.01508.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Diophantine.ErdosStraus.SolutionTypes
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2404_01508.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Order-Two Egyptian Fraction Reduction, Factorial Intervals, and Consecutive Solutions

Formalization of the order-two Egyptian fraction reduction for integers of the form $4 k + 1$,
the factorial covering interval, arbitrarily long runs of consecutive Erdős–Straus representable
natural numbers, and the exact relation between order-two reductions and Type II solutions
from Miguel Ángel López, *A Complete Congruence System for the Erdős–Straus Conjecture*
(`arXiv:2404.01508`). All declarations are proved under standard Lean axioms.

## Main declarations

- `isErdosStrausSol_of_isEgyptianTwoSol`, `isEgyptianTwoSol_of_erdosStrausSol`,
  `hasThreeTermEgyptianRep_four_of_isEgyptianTwo`: explicit bijection between order-two solutions
  $(4 d - 1) / (k + d) = 1 / y + 1 / z$ and Erdős–Straus solutions of the form
  $(k + d, (4 k + 1) y, (4 k + 1) z)$ for $4 k + 1$.
- `isEgyptianTwo_three_add_one_of_odd`, `hasThreeTermEgyptianRep_four_mul_add_one_of_odd`:
  automatic order-two solution for odd $k$ via $d = 1$, $u = 1$, $v = 2$.
- `isEgyptianTwo_factorial_interval`, `hasThreeTermEgyptianRep_four_mul_add_one_factorial`,
  `hasThreeTermEgyptianRep_factorial_band`, `exists_consecutive_hasThreeTermEgyptianRep_four`:
  factorial order-two representation across $1 \le d \le \lfloor N / 2 \rfloor$, full coverage of
  the integer band $[4 (N! - \lfloor N / 2 \rfloor) + 1, 4 (N! - 1) + 3]$, and existence of $n$
  consecutive Erdős–Straus representable natural numbers for every $n \in \mathbb{N}$.
- `exists_isEgyptianTwo_iff_sol`, `exists_isEgyptianTwo_iff_hasTypeII_of_prime`: general
  solution equivalence for all $k \in \mathbb{N}$ and the sharp prime-repaired equivalence with
  `Nat.HasErdosStrausTypeII (4 * k + 1)`.
- `isEgyptianTwo_three_three`, `not_hasErdosStrausTypeII_nine`,
  `isEgyptianTwo_fifteen_ten`, `not_hasErdosStrausTypeII_twenty_five`,
  `corollary_4_counterexamples`: composite counterexamples $9 = 3^2$ and $25 = 5^2$ refuting the
  unprimed Type II equivalence.

## Source correspondence

- `main.tex` (Appendix II, lines 337–362):
  - Reduction $(4 d - 1) / (k + d) = 1 / y + 1 / z \implies 4 / (4 k + 1)$ and odd-$k$ case
    (lines 347–351): `isErdosStrausSol_of_isEgyptianTwoSol`,
    `hasThreeTermEgyptianRep_four_of_isEgyptianTwo`, `isEgyptianTwo_three_add_one_of_odd`,
    `hasThreeTermEgyptianRep_four_mul_add_one_of_odd`.
  - Theorem 10 (`\label{T10}`, lines 341–354): `isEgyptianTwo_factorial_interval`,
    `hasThreeTermEgyptianRep_four_mul_add_one_factorial`,
    `hasThreeTermEgyptianRep_factorial_band`, `exists_consecutive_hasThreeTermEgyptianRep_four`.
  - Corollary 4 (lines 356–361): `exists_isEgyptianTwo_iff_sol`,
    `exists_isEgyptianTwo_iff_hasTypeII_of_prime`, `corollary_4_counterexamples`.

## Formalization Notes

- **Appendix II, Corollary 4 (`main.tex`, lines 356–361,
  `arXiv:2404.01508`)**: The stated equivalence between existence of $d \in \mathbb{N}_{> 0}$
  with $(4 d - 1) / (k + d)$ Egyptian of order two and existence of a Type II solution for
  $4 k + 1$ omits the hypothesis that $4 k + 1$ is prime. Without primality, order-two solvability
  is equivalent only to existence of a solution `(x, (4 * k + 1) * y₁, (4 * k + 1) * z₁)` without
  requiring `gcd (4 * k + 1) x = 1` (`exists_isEgyptianTwo_iff_sol`). For the composite squares
  $9 = 4 \cdot 2 + 1$ ($d = 1$, $3 / 3 = 1 / 2 + 1 / 2$) and $25 = 4 \cdot 6 + 1$ ($d = 4$,
  $15 / 10 = 1 / 1 + 1 / 2$), an order-two reduction exists while `Nat.HasErdosStrausTypeII` fails
  by the Schinzel–Yamamoto obstruction (`corollary_4_counterexamples`). Adding `(4 * k + 1).Prime`
  repairs the Type II equivalence (`exists_isEgyptianTwo_iff_hasTypeII_of_prime`).
-/

public section

namespace Papers.arxiv_2404_01508

open Nat PaperLib

/-! ### 1. Order-Two Reduction for `4 * k + 1` -/

/-- Any order-two Egyptian fraction solution `(y, z)` for `(4 * d - 1, k + d)` with `d > 0`
lifts to an Erdős–Straus solution `(k + d, (4 * k + 1) * y, (4 * k + 1) * z)` for
`4 * k + 1`. -/
theorem isErdosStrausSol_of_isEgyptianTwoSol {k d y z : ℕ} (hd : 0 < d)
    (h : Nat.IsEgyptianTwoSol (4 * d - 1) (k + d) y z) :
    Nat.IsErdosStrausSol (4 * k + 1) (k + d) ((4 * k + 1) * y) ((4 * k + 1) * z) := by
  have h4d : 4 * d - 1 + (4 * k + 1) = 4 * (k + d) := by omega
  refine Nat.isErdosStrausSol_iff.mpr ⟨by omega, by omega,
    Nat.mul_pos (by omega) h.pos_y, Nat.mul_pos (by omega) h.pos_z, ?_⟩
  calc 4 * (k + d) * ((4 * k + 1) * y) * ((4 * k + 1) * z)
      = (4 * k + 1) ^ 2 * (4 * (k + d) * y * z) := by ring
    _ = (4 * k + 1) ^ 2 * ((4 * d - 1 + (4 * k + 1)) * y * z) := by rw [← h4d]
    _ = (4 * k + 1) ^ 2 * ((4 * d - 1) * y * z + (4 * k + 1) * y * z) := by ring
    _ = (4 * k + 1) ^ 2 * ((k + d) * (y + z) + (4 * k + 1) * y * z) := by rw [h.eq]
    _ = (4 * k + 1) * ((k + d) * ((4 * k + 1) * y) + (k + d) * ((4 * k + 1) * z) +
          ((4 * k + 1) * y) * ((4 * k + 1) * z)) := by ring

/-- Conversely, every Erdős–Straus solution `(x, (4 * k + 1) * y₁, (4 * k + 1) * z₁)` for
`4 * k + 1` satisfies `k < x` and descends to an order-two Egyptian fraction solution `(y₁, z₁)`
for `(4 * (x - k) - 1, k + (x - k))`. -/
theorem isEgyptianTwoSol_of_erdosStrausSol {k x y₁ z₁ : ℕ} (hx : 0 < x)
    (hy₁ : 0 < y₁) (hz₁ : 0 < z₁)
    (h : Nat.IsErdosStrausSol (4 * k + 1) x ((4 * k + 1) * y₁) ((4 * k + 1) * z₁)) :
    k < x ∧ Nat.IsEgyptianTwoSol (4 * (x - k) - 1) (k + (x - k)) y₁ z₁ := by
  have hred : 4 * x * y₁ * z₁ = x * (y₁ + z₁) + (4 * k + 1) * y₁ * z₁ :=
    Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (4 * k + 1) ^ 2) (by
      calc (4 * k + 1) ^ 2 * (4 * x * y₁ * z₁)
          = 4 * x * ((4 * k + 1) * y₁) * ((4 * k + 1) * z₁) := by ring
        _ = (4 * k + 1) * (x * ((4 * k + 1) * y₁) + x * ((4 * k + 1) * z₁) +
              ((4 * k + 1) * y₁) * ((4 * k + 1) * z₁)) := h.eq
        _ = (4 * k + 1) ^ 2 * (x * (y₁ + z₁) + (4 * k + 1) * y₁ * z₁) := by ring)
  have hxy_pos : 0 < x * (y₁ + z₁) := Nat.mul_pos hx (Nat.add_pos_left hy₁ z₁)
  have hlt_mul : (4 * k + 1) * (y₁ * z₁) < (4 * x) * (y₁ * z₁) := by linarith
  have h4lt : 4 * k + 1 < 4 * x := Nat.lt_of_mul_lt_mul_right hlt_mul
  have hkx : k < x := by omega
  have hkd : k + (x - k) = x := by omega
  have h4d : 4 * (x - k) - 1 + (4 * k + 1) = 4 * x := by omega
  have heq_add : (4 * (x - k) - 1) * y₁ * z₁ + (4 * k + 1) * y₁ * z₁ =
      x * (y₁ + z₁) + (4 * k + 1) * y₁ * z₁ := by
    calc (4 * (x - k) - 1) * y₁ * z₁ + (4 * k + 1) * y₁ * z₁
        = (4 * (x - k) - 1 + (4 * k + 1)) * y₁ * z₁ := by ring
      _ = 4 * x * y₁ * z₁ := by rw [h4d]
      _ = x * (y₁ + z₁) + (4 * k + 1) * y₁ * z₁ := hred
  refine ⟨hkx, Nat.isEgyptianTwoSol_iff.mpr ⟨by omega, by omega, hy₁, hz₁, ?_⟩⟩
  rw [hkd]
  exact Nat.add_right_cancel heq_add

/-- If `(4 * d - 1) / (k + d)` is Egyptian of order two for some `d > 0`, then `4 * k + 1` admits
a three-term Egyptian fraction representation `4 / (4 * k + 1)`. -/
theorem hasThreeTermEgyptianRep_four_of_isEgyptianTwo {k d : ℕ} (hd : 0 < d)
    (h : Nat.IsEgyptianTwo (4 * d - 1) (k + d)) :
    Nat.HasThreeTermEgyptianRep 4 (4 * k + 1) := by
  obtain ⟨y, z, hyz⟩ := Nat.isEgyptianTwo_iff.mp h
  exact (isErdosStrausSol_of_isEgyptianTwoSol hd hyz).hasThreeTermEgyptianRep

/-- When `k` is odd, `3 / (k + 1)` is Egyptian of order two via the divisors `u = 1` and
`v = 2` of `k + 1`. -/
theorem isEgyptianTwo_three_add_one_of_odd {k : ℕ} (hk : Odd k) :
    Nat.IsEgyptianTwo 3 (k + 1) := by
  rw [Nat.isEgyptianTwo_iff_exists_dvd_add_dvd (by decide : 0 < 3) (Nat.succ_pos k)]
  rcases hk with ⟨m, rfl⟩
  exact ⟨1, 2, one_dvd _, ⟨m + 1, by omega⟩, dvd_refl 3⟩

/-- Every `4 * k + 1` with `k` odd admits a three-term Egyptian fraction representation via the
order-two reduction at `d = 1`. -/
theorem hasThreeTermEgyptianRep_four_mul_add_one_of_odd {k : ℕ} (hk : Odd k) :
    Nat.HasThreeTermEgyptianRep 4 (4 * k + 1) :=
  hasThreeTermEgyptianRep_four_of_isEgyptianTwo Nat.one_pos (isEgyptianTwo_three_add_one_of_odd hk)

/-! ### 2. Factorial Intervals and Consecutive Erdős–Straus Solutions -/

/-- For every `N ≥ 2` and `1 ≤ d ≤ N / 2`, the fraction `(4 * d - 1) / (N)!` is Egyptian of
order two, witnessed by the divisors `2 * d - 1` and `2 * d` of `(N)!`. -/
theorem isEgyptianTwo_factorial_interval {N d : ℕ} (hN : 2 ≤ N) (hd1 : 1 ≤ d)
    (hd2 : d ≤ N / 2) : Nat.IsEgyptianTwo (4 * d - 1) (N)! := by
  have hfact2 : 2 ≤ (N)! := Nat.le_trans hN (Nat.self_le_factorial N)
  rw [Nat.isEgyptianTwo_iff_exists_dvd_add_dvd (by omega) (by omega)]
  have h2d : 2 * d ≤ N := by omega
  have hu : 2 * d - 1 ∣ (N)! := Nat.dvd_factorial (by omega) (by omega)
  have hv : 2 * d ∣ (N)! := Nat.dvd_factorial (by omega) h2d
  exact ⟨2 * d - 1, 2 * d, hu, hv, ⟨1, by omega⟩⟩

/-- For every `N ≥ 2` and `k` in `[(N)! - N / 2, (N)! - 1]`, the integer `4 * k + 1` admits a
three-term Egyptian fraction representation `4 / (4 * k + 1)`. -/
theorem hasThreeTermEgyptianRep_four_mul_add_one_factorial {N k : ℕ} (hN : 2 ≤ N)
    (hk1 : (N)! - N / 2 ≤ k) (hk2 : k ≤ (N)! - 1) :
    Nat.HasThreeTermEgyptianRep 4 (4 * k + 1) := by
  have hfact : N ≤ (N)! := Nat.self_le_factorial N
  have hd1 : 1 ≤ (N)! - k := by omega
  have hd2 : (N)! - k ≤ N / 2 := by omega
  have hkd : k + ((N)! - k) = (N)! := by omega
  have hegy : Nat.IsEgyptianTwo (4 * ((N)! - k) - 1) (k + ((N)! - k)) := by
    rw [hkd]
    exact isEgyptianTwo_factorial_interval hN hd1 hd2
  exact hasThreeTermEgyptianRep_four_of_isEgyptianTwo hd1 hegy

/-- For every `N ≥ 2`, every integer `m` in `[4 * ((N)! - N / 2) + 1, 4 * ((N)! - 1) + 3]`
admits a three-term Egyptian fraction representation `4 / m`. -/
theorem hasThreeTermEgyptianRep_factorial_band {N m : ℕ} (hN : 2 ≤ N)
    (hm1 : 4 * ((N)! - N / 2) + 1 ≤ m) (hm2 : m ≤ 4 * ((N)! - 1) + 3) :
    Nat.HasThreeTermEgyptianRep 4 m := by
  have hfact : N ≤ (N)! := Nat.self_le_factorial N
  have hm2_le : 2 ≤ m := by omega
  rcases (by omega : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3) with h0 | h1 | h2 | h3
  · exact (Nat.isErdosStrausSolution_of_even hm2_le ⟨m / 2, by omega⟩).hasThreeTermEgyptianRep
  · have hmq : 4 * (m / 4) + 1 = m := by omega
    have hk1 : (N)! - N / 2 ≤ m / 4 := by omega
    have hk2 : m / 4 ≤ (N)! - 1 := by omega
    exact hmq ▸ hasThreeTermEgyptianRep_four_mul_add_one_factorial hN hk1 hk2
  · exact (Nat.isErdosStrausSolution_of_even hm2_le ⟨m / 2, by omega⟩).hasThreeTermEgyptianRep
  · exact (Nat.isErdosStrausSolution_mod_four_eq_three_halving h3).hasThreeTermEgyptianRep

/-- For every natural number `n`, there exists a block of `n` consecutive integers starting at
some `a ≥ 2` that all admit three-term Egyptian fraction representations for `4 / m`. -/
theorem exists_consecutive_hasThreeTermEgyptianRep_four (n : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ i < n, Nat.HasThreeTermEgyptianRep 4 (a + i) := by
  set N := n + 2
  have hN : 2 ≤ N := by omega
  have hfact : N ≤ (N)! := Nat.self_le_factorial N
  refine ⟨4 * ((N)! - N / 2) + 1, by omega, fun i hi ↦ ?_⟩
  exact hasThreeTermEgyptianRep_factorial_band hN (by omega) (by omega)

/-! ### 3. Order-Two Equivalence, Prime Repair, and Composite Counterexamples -/

/-- For every `k : ℕ`, existence of `d > 0` such that `(4 * d - 1) / (k + d)` is Egyptian of
order two is equivalent to existence of an Erdős–Straus solution for `4 * k + 1` of the form
`(x, (4 * k + 1) * y₁, (4 * k + 1) * z₁)` with `x, y₁, z₁ > 0`. -/
theorem exists_isEgyptianTwo_iff_sol (k : ℕ) :
    (∃ d : ℕ, 0 < d ∧ Nat.IsEgyptianTwo (4 * d - 1) (k + d)) ↔
      ∃ x y₁ z₁ : ℕ, 0 < x ∧ 0 < y₁ ∧ 0 < z₁ ∧
        Nat.IsErdosStrausSol (4 * k + 1) x ((4 * k + 1) * y₁) ((4 * k + 1) * z₁) := by
  constructor
  · rintro ⟨d, hd, h⟩
    obtain ⟨y₁, z₁, hyz⟩ := Nat.isEgyptianTwo_iff.mp h
    exact ⟨k + d, y₁, z₁, by omega, hyz.pos_y, hyz.pos_z,
      isErdosStrausSol_of_isEgyptianTwoSol hd hyz⟩
  · rintro ⟨x, y₁, z₁, hx, hy₁, hz₁, hsol⟩
    obtain ⟨hkx, hegy⟩ := isEgyptianTwoSol_of_erdosStrausSol hx hy₁ hz₁ hsol
    exact ⟨x - k, by omega, hegy.isEgyptianTwo⟩

/-- When `4 * k + 1` is prime, existence of `d > 0` with `(4 * d - 1) / (k + d)` Egyptian of
order two is equivalent to `Nat.HasErdosStrausTypeII (4 * k + 1)`. -/
theorem exists_isEgyptianTwo_iff_hasTypeII_of_prime {k : ℕ} (hp : (4 * k + 1).Prime) :
    (∃ d : ℕ, 0 < d ∧ Nat.IsEgyptianTwo (4 * d - 1) (k + d)) ↔
      Nat.HasErdosStrausTypeII (4 * k + 1) := by
  rw [exists_isEgyptianTwo_iff_sol k, Nat.hasErdosStrausTypeII_iff]
  set p := 4 * k + 1
  constructor
  · rintro ⟨x, y₁, z₁, -, -, -, hsol⟩
    have hnpx : ¬ p ∣ x :=
      fun hpx ↦ hsol.not_all_dvd ⟨hpx, dvd_mul_right p y₁, dvd_mul_right p z₁⟩
    have hgcd_x : p.gcd x = 1 := hp.coprime_iff_not_dvd.mpr hnpx
    have hgcd_y : p.gcd (p * y₁) = p := Nat.gcd_eq_left (dvd_mul_right p y₁)
    have hgcd_z : p.gcd (p * z₁) = p := Nat.gcd_eq_left (dvd_mul_right p z₁)
    have hII : Nat.IsErdosStrausTypeIISol p x (p * y₁) (p * z₁) :=
      Nat.isErdosStrausTypeIISol_iff.mpr ⟨hsol, hgcd_x, hgcd_y, hgcd_z⟩
    rcases le_total (p * y₁) (p * z₁) with hyz | hzy
    · exact ⟨x, p * y₁, p * z₁, hII.lt_y.le, hyz, hII⟩
    · exact ⟨x, p * z₁, p * y₁, hII.lt_z.le, hzy, hII.swap_yz⟩
  · rintro ⟨x, y, z, -, -, hII⟩
    obtain ⟨y₁, hy⟩ := hII.dvd_y
    obtain ⟨z₁, hz⟩ := hII.dvd_z
    have hx : 0 < x := hII.sol.pos_x
    have hy₁ : 0 < y₁ := Nat.pos_of_mul_pos_left (hy ▸ hII.sol.pos_y)
    have hz₁ : 0 < z₁ := Nat.pos_of_mul_pos_left (hz ▸ hII.sol.pos_z)
    exact ⟨x, y₁, z₁, hx, hy₁, hz₁, hy ▸ hz ▸ hII.sol⟩

/-- Order-two witness `3 / 3 = 1 / 2 + 1 / 2` for `k = 2`, `d = 1` (`4 * k + 1 = 9`). -/
theorem isEgyptianTwo_three_three : Nat.IsEgyptianTwo (4 * 1 - 1) (2 + 1) :=
  Nat.isEgyptianTwo_iff.mpr ⟨2, 2, Nat.isEgyptianTwoSol_iff.mpr (by decide)⟩

/-- `9 = 4 * 2 + 1 = 3 ^ 2` admits no Type II Erdős–Straus solution. -/
theorem not_hasErdosStrausTypeII_nine : ¬ Nat.HasErdosStrausTypeII (4 * 2 + 1) :=
  (by decide : 4 * 2 + 1 = 3 ^ 2) ▸ Nat.not_hasErdosStrausTypeII_sq 3

/-- Order-two witness `15 / 10 = 1 / 1 + 1 / 2` for `k = 6`, `d = 4` (`4 * k + 1 = 25`). -/
theorem isEgyptianTwo_fifteen_ten : Nat.IsEgyptianTwo (4 * 4 - 1) (6 + 4) :=
  Nat.isEgyptianTwo_iff.mpr ⟨1, 2, Nat.isEgyptianTwoSol_iff.mpr (by decide)⟩

/-- `25 = 4 * 6 + 1 = 5 ^ 2` admits no Type II Erdős–Straus solution. -/
theorem not_hasErdosStrausTypeII_twenty_five : ¬ Nat.HasErdosStrausTypeII (4 * 6 + 1) :=
  (by decide : 4 * 6 + 1 = 5 ^ 2) ▸ Nat.not_hasErdosStrausTypeII_sq 5

/-- Refutation of the unprimed Type II equivalence and composite counterexamples at
`4 * 2 + 1 = 9` and `4 * 6 + 1 = 25`: both admit order-two reductions (`d = 1` and `d = 4`,
yielding Erdős–Straus solutions with non-coprime leading denominators), yet neither admits a
Type II Erdős–Straus solution. -/
theorem corollary_4_counterexamples :
    ¬ (∀ k : ℕ, (∃ d : ℕ, 0 < d ∧ Nat.IsEgyptianTwo (4 * d - 1) (k + d)) ↔
        Nat.HasErdosStrausTypeII (4 * k + 1)) ∧
      ((∃ d : ℕ, 0 < d ∧ Nat.IsEgyptianTwo (4 * d - 1) (2 + d)) ∧
        ¬ Nat.HasErdosStrausTypeII (4 * 2 + 1)) ∧
      ((∃ d : ℕ, 0 < d ∧ Nat.IsEgyptianTwo (4 * d - 1) (6 + d)) ∧
        ¬ Nat.HasErdosStrausTypeII (4 * 6 + 1)) := by
  have h9 : ∃ d : ℕ, 0 < d ∧ Nat.IsEgyptianTwo (4 * d - 1) (2 + d) :=
    ⟨1, Nat.one_pos, isEgyptianTwo_three_three⟩
  have h25 : ∃ d : ℕ, 0 < d ∧ Nat.IsEgyptianTwo (4 * d - 1) (6 + d) :=
    ⟨4, by decide, isEgyptianTwo_fifteen_ten⟩
  refine ⟨fun h ↦ not_hasErdosStrausTypeII_nine ((h 2).mp h9),
    ⟨h9, not_hasErdosStrausTypeII_nine⟩,
    ⟨h25, not_hasErdosStrausTypeII_twenty_five⟩⟩

/-! ### 4. Sanity Checks and Explicit Solution Witnesses -/

/-- Explicit non-Type-II solution `(3, 18, 18)` for `9 = 4 * 2 + 1` produced from `d = 1`
and `(y, z) = (2, 2)`. -/
theorem isErdosStrausSol_nine_three_eighteen_eighteen :
    Nat.IsErdosStrausSol 9 3 18 18 :=
  isErdosStrausSol_of_isEgyptianTwoSol Nat.one_pos
    (Nat.isEgyptianTwoSol_iff.mpr (by decide) : Nat.IsEgyptianTwoSol (4 * 1 - 1) (2 + 1) 2 2)

/-- Explicit non-Type-II solution `(10, 25, 50)` for `25 = 4 * 6 + 1` produced from `d = 4`
and `(y, z) = (1, 2)`. -/
theorem isErdosStrausSol_twenty_five_ten_twenty_five_fifty :
    Nat.IsErdosStrausSol 25 10 25 50 :=
  isErdosStrausSol_of_isEgyptianTwoSol (by decide : 0 < 4)
    (Nat.isEgyptianTwoSol_iff.mpr (by decide) : Nat.IsEgyptianTwoSol (4 * 4 - 1) (6 + 4) 1 2)

/-- Witness that `5 = 4 * 1 + 1` admits a three-term Egyptian fraction representation via the
odd-`k` reduction. -/
theorem hasThreeTermEgyptianRep_four_five_via_odd :
    Nat.HasThreeTermEgyptianRep 4 5 :=
  hasThreeTermEgyptianRep_four_mul_add_one_of_odd odd_one

/-- Witness that `21 = 4 * 5 + 1` lies in the factorial interval for `N = 3` (`3! - 1 = 5`). -/
theorem hasThreeTermEgyptianRep_four_twenty_one_via_factorial :
    Nat.HasThreeTermEgyptianRep 4 21 :=
  hasThreeTermEgyptianRep_four_mul_add_one_factorial (N := 3) (k := 5)
    (by decide) (by decide) (by decide)

end Papers.arxiv_2404_01508
