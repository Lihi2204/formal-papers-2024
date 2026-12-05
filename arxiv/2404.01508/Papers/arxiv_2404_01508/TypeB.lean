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
public import Papers.arxiv_2404_01508.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Type B Solutions, Square Obstructions, Jacobi Bounds, and Dual Congruences

Theory of Type B Erdős–Straus solutions $(d u v, d u a, d v a)$, their classification into Type II
solutions for primes, modular-square obstructions, the divisor-sum parametrization of $4k + 1$,
dual congruence symmetry, and shared Type A / Type B solutions from Miguel Ángel López,
*A Complete Congruence System for the Erdős–Straus Conjecture* (`arXiv:2404.01508`). All
declarations in this module are proved under standard Lean axioms.

## Main declarations

- `IsTypeBTriple.isErdosStrausTypeIISol`, `HasTypeB.hasErdosStrausTypeII`,
  `isTypeBTriple_of_dvd_add`, `exists_isTypeBTriple_iff_dvd`, `hasTypeB_iff_exists_dvd`,
  `hasTypeB_iff_exists_intModEq`: Type II classification for prime Type B solutions and
  divisibility/congruence characterizations for arbitrary $a > 0$, together with concrete
  examples at $6$, $15$, $193$, and $2521$.
- `not_hasTypeB_sq`, `jacobiSym_neg_four_mul_sub_one_eq_neg_one`,
  `legendreSym_and_isSquare_of_prime`, `composite_modulus_fifteen_sharpness`: impossibility of
  Type B solutions for perfect squares and Jacobi/Legendre consequences modulo $4 d n - 1$.
- `hasTypeB_four_mul_add_one_iff`, `coprime_of_dvd_add_of_four_mul_add_one_prime`,
  `hasTypeB_four_mul_add_one_iff_of_prime`, `cor2_composite_counterexample`: divisor-sum
  parametrization of `HasTypeB (4 * k + 1)` and coprimality under primality of $4k + 1$.
- `dvd_add_iff_dvd_four_mul_add_one`, `prop5_dual_congruence`,
  `prop5_dual_congruence_intModEq_iff`, `example_2521_dual_and_squares`: dual congruence
  involution for Type B solutions and the composite-modulus / quadratic-residue example at $2521$.
- `hasTypeA_and_hasTypeB_shared_iff_of_prime`,
  `hasTypeA_and_hasTypeB_shared_sorted_iff_of_prime`,
  `hasTypeA_and_hasTypeB_shared_iff_intModEq_of_prime`: characterization of shared Type A and
  Type B solutions for primes $p$ via $4d - 1 \mid p + 1$.

## Source correspondence

- `main.tex`:
  - Lines 108, 127 & Theorem 4 (`\label{T4}`, lines 116–127):
    `IsTypeBTriple.isErdosStrausTypeIISol`, `HasTypeB.hasErdosStrausTypeII`,
    `isTypeBTriple_of_dvd_add`, `exists_isTypeBTriple_iff_dvd`, `hasTypeB_iff_exists_dvd`,
    `hasTypeB_iff_exists_intModEq`, `isTypeBTriple_six`, `not_isErdosStrausTypeIISol_six`,
    `not_hasErdosStrausTypeII_six`, `not_hasTypeB_fifteen`, `isTypeBTriple_193`, `hasTypeB_193`,
    `isTypeBTriple_2521`, `hasTypeB_2521`.
  - Theorem 5 (`\label{T5}`, lines 135–142) & Corollary 1 (lines 146–148): `not_hasTypeB_sq`,
    `jacobiSym_neg_four_mul_sub_one_eq_neg_one`, `legendreSym_and_isSquare_of_prime`,
    `composite_modulus_fifteen_sharpness`.
  - Theorem 6 (`\label{T6}`, lines 152–160) & Corollary 2 (lines 163–165):
    `hasTypeB_four_mul_add_one_iff`, `coprime_of_dvd_add_of_four_mul_add_one_prime`,
    `hasTypeB_four_mul_add_one_iff_of_prime`, `cor2_composite_counterexample`.
  - Lines 186, Proposition 5 (lines 276–284): `dvd_add_iff_dvd_four_mul_add_one`,
    `prop5_dual_congruence`, `prop5_dual_congruence_intModEq_iff`, `example_2521_dual_and_squares`.
  - Proposition 6 (lines 286–294): `hasTypeA_and_hasTypeB_shared_iff_of_prime`,
    `hasTypeA_and_hasTypeB_shared_sorted_iff_of_prime`,
    `hasTypeA_and_hasTypeB_shared_iff_intModEq_of_prime`.

## Formalization Notes

- `main.tex`, Theorem 6 (`\label{T6}`, lines 152–155) and
  Corollary 2 (lines 163–165) in `arXiv:2404.01508`: the statement asks for "two positive
  divisors `a, b` of `k + 1 + t` such that `a + b = 3 + 4t`", whereas the proof establishes and
  requires the stronger product divisibility `a * b ∣ k + 1 + t`. When `4 * k + 1` is prime, the
  two conditions are equivalent because `a` and `b` are forced to be coprime
  (`coprime_of_dvd_add_of_four_mul_add_one_prime`); for composite `4 * k + 1`, individual
  divisibility `a ∣ k + 1 + t ∧ b ∣ k + 1 + t` is strictly weaker, as witnessed by
  `cor2_composite_counterexample` at `k = 6` (`4 * 6 + 1 = 25`, `t = 3`, `a = 5`, `b = 10`).
-/

public section

namespace Papers.arxiv_2404_01508

open Nat PaperLib

private lemma dvd_add_iff_intModEq (M a n : ℕ) :
    M ∣ a + n ↔ (a : ℤ) ≡ -(n : ℤ) [ZMOD (M : ℤ)] := by
  rw [← Int.natCast_dvd_natCast, Int.modEq_iff_dvd]
  have heq : -(n : ℤ) - (a : ℤ) = -((a + n : ℕ) : ℤ) := by push_cast; ring
  rw [heq, dvd_neg]

/-! ### 1. Type B Characterization, Type II Classification, and Examples -/

/-- Every Type B triple `(d, u, v)` for a prime `p` produces a Type II Erdős–Straus solution
`(d * u * v, d * u * p, d * v * p)`. -/
theorem IsTypeBTriple.isErdosStrausTypeIISol {p d u v : ℕ} (hp : p.Prime)
    (h : IsTypeBTriple p d u v) :
    Nat.IsErdosStrausTypeIISol p (d * u * v) (d * u * p) (d * v * p) := by
  have hnot : ¬ p ∣ d * u * v := fun hpx ↦
    h.sol.not_all_dvd ⟨hpx, dvd_mul_left p (d * u), dvd_mul_left p (d * v)⟩
  exact Nat.isErdosStrausTypeIISol_iff.mpr
    ⟨h.sol, hp.coprime_iff_not_dvd.mpr hnot, Nat.gcd_eq_left (dvd_mul_left p (d * u)),
      Nat.gcd_eq_left (dvd_mul_left p (d * v))⟩

/-- Every prime admitting a Type B solution admits a sorted Type II Erdős–Straus solution. -/
theorem HasTypeB.hasErdosStrausTypeII {p : ℕ} (hp : p.Prime) (h : HasTypeB p) :
    Nat.HasErdosStrausTypeII p := by
  obtain ⟨d, u, v, hbt⟩ := hasTypeB_iff.mp h
  rcases le_total u v with huv | hvu
  · have hII := hbt.isErdosStrausTypeIISol hp
    exact Nat.hasErdosStrausTypeII_iff.mpr
      ⟨d * u * v, d * u * p, d * v * p, hII.lt_y.le,
        Nat.mul_le_mul_right p (Nat.mul_le_mul_left d huv), hII⟩
  · have hII := hbt.swap_uv.isErdosStrausTypeIISol hp
    exact Nat.hasErdosStrausTypeII_iff.mpr
      ⟨d * v * u, d * v * p, d * u * p, hII.lt_y.le,
        Nat.mul_le_mul_right p (Nat.mul_le_mul_left d hvu), hII⟩

/-- Constructive Type B witness from a divisibility relation `4 * d * n - 1 ∣ a + n`. -/
theorem isTypeBTriple_of_dvd_add {a d n : ℕ} (ha : 0 < a) (hd : 0 < d) (hn : 0 < n)
    (hdvd : 4 * d * n - 1 ∣ a + n) :
    IsTypeBTriple a d ((a + n) / (4 * d * n - 1)) n := by
  set M := 4 * d * n - 1
  set u := (a + n) / M
  have hM_add : M + 1 = 4 * d * n := by
    have h1 : 1 ≤ 4 * d * n := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  have hu_mul : u * M = a + n := Nat.div_mul_cancel hdvd
  have hu_pos : 0 < u := Nat.pos_of_mul_pos_right (hu_mul.symm ▸ Nat.add_pos_left ha n)
  have heq : 4 * d * u * n = a + u + n := by
    calc 4 * d * u * n = u * (4 * d * n) := by ring
      _ = u * (M + 1) := by rw [hM_add]
      _ = u * M + u := by ring
      _ = a + n + u := by rw [hu_mul]
      _ = a + u + n := by ring
  exact isTypeBTriple_iff_eq.mpr ⟨ha, hd, hu_pos, hn, heq⟩

/-- Fixed-`d` divisibility characterization of Type B solutions for any `a > 0`. -/
theorem exists_isTypeBTriple_iff_dvd {a d : ℕ} (ha : 0 < a) (hd : 0 < d) :
    (∃ u v : ℕ, IsTypeBTriple a d u v) ↔ ∃ n : ℕ, 0 < n ∧ 4 * d * n - 1 ∣ a + n := by
  constructor
  · rintro ⟨u, v, hbt⟩
    obtain ⟨_, _, _, hv, heq⟩ := isTypeBTriple_iff_eq.mp hbt
    have h1 : 1 ≤ 4 * d * v := Nat.one_le_iff_ne_zero.mpr (by positivity)
    refine ⟨v, hv, ⟨u, ?_⟩⟩
    have hadd : (4 * d * v - 1) * u + u = a + v + u := by
      calc (4 * d * v - 1) * u + u = (4 * d * v - 1 + 1) * u := by ring
        _ = 4 * d * v * u := by rw [Nat.sub_add_cancel h1]
        _ = 4 * d * u * v := by ring
        _ = a + u + v := heq
        _ = a + v + u := by ring
    exact (Nat.add_right_cancel hadd).symm
  · rintro ⟨n, hn, hdvd⟩
    exact ⟨(a + n) / (4 * d * n - 1), n, isTypeBTriple_of_dvd_add ha hd hn hdvd⟩

/-- Divisibility characterization of `HasTypeB a` for every `a > 0`. -/
theorem hasTypeB_iff_exists_dvd {a : ℕ} (ha : 0 < a) :
    HasTypeB a ↔ ∃ d n : ℕ, 0 < d ∧ 0 < n ∧ 4 * d * n - 1 ∣ a + n := by
  rw [hasTypeB_iff]
  constructor
  · rintro ⟨d, u, v, hbt⟩
    have hd := hbt.pos_d
    obtain ⟨n, hn, hdvd⟩ := (exists_isTypeBTriple_iff_dvd ha hd).mp ⟨u, v, hbt⟩
    exact ⟨d, n, hd, hn, hdvd⟩
  · rintro ⟨d, n, hd, hn, hdvd⟩
    obtain ⟨u, v, hbt⟩ := (exists_isTypeBTriple_iff_dvd ha hd).mpr ⟨n, hn, hdvd⟩
    exact ⟨d, u, v, hbt⟩

/-- Congruence characterization of `HasTypeB a` modulo `4 * d * n - 1` for every `a > 0`. -/
theorem hasTypeB_iff_exists_intModEq {a : ℕ} (ha : 0 < a) :
    HasTypeB a ↔
      ∃ d n : ℕ, 0 < d ∧ 0 < n ∧ (a : ℤ) ≡ -(n : ℤ) [ZMOD ((4 * d * n - 1 : ℕ) : ℤ)] := by
  rw [hasTypeB_iff_exists_dvd ha]
  refine exists₂_congr fun d n ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact dvd_add_iff_intModEq (4 * d * n - 1) a n

/-- Composite example `6`: `(d, u, v) = (2, 1, 1)` gives a Type B triple `(2, 12, 12)`. -/
theorem isTypeBTriple_six : IsTypeBTriple 6 2 1 1 := by
  rw [isTypeBTriple_iff_eq]; decide

/-- The Type B solution `(2, 12, 12)` for `6` is not a Type II solution. -/
theorem not_isErdosStrausTypeIISol_six : ¬ Nat.IsErdosStrausTypeIISol 6 2 12 12 := by
  intro h
  have hgcd : Nat.gcd 6 2 = 1 := h.gcd_x
  norm_num at hgcd

/-- Composite `6` admits no Type II Erdős–Straus solution at all. -/
theorem not_hasErdosStrausTypeII_six : ¬ Nat.HasErdosStrausTypeII 6 := by
  intro h
  obtain ⟨x, y, z, _, _, hII⟩ := Nat.hasErdosStrausTypeII_iff.mp h
  obtain ⟨y₁, hy⟩ := hII.dvd_y
  obtain ⟨z₁, hz⟩ := hII.dvd_z
  have hx : 0 < x := hII.sol.pos_x
  have hy₁ : 0 < y₁ := Nat.pos_of_mul_pos_left (hy ▸ hII.sol.pos_y)
  have hz₁ : 0 < z₁ := Nat.pos_of_mul_pos_left (hz ▸ hII.sol.pos_z)
  have heq : 4 * x * y₁ * z₁ = x * (y₁ + z₁) + 6 * y₁ * z₁ :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 36) (by
      calc 36 * (4 * x * y₁ * z₁) = 4 * x * (6 * y₁) * (6 * z₁) := by ring
        _ = 4 * x * y * z := by rw [← hy, ← hz]
        _ = 6 * (x * y + x * z + y * z) := hII.sol.eq
        _ = 6 * (x * (6 * y₁) + x * (6 * z₁) + (6 * y₁) * (6 * z₁)) := by rw [hy, hz]
        _ = 36 * (x * (y₁ + z₁) + 6 * y₁ * z₁) := by ring)
  have hyz₁ : y₁ + z₁ ≤ 2 * (y₁ * z₁) := by
    have h1 : y₁ ≤ y₁ * z₁ := Nat.le_mul_of_pos_right y₁ hz₁
    have h2 : z₁ ≤ y₁ * z₁ := Nat.le_mul_of_pos_left z₁ hy₁
    omega
  have hyz_pos : 0 < y₁ * z₁ := Nat.mul_pos hy₁ hz₁
  have hlower : 6 * (y₁ * z₁) < 4 * x * (y₁ * z₁) := by
    nlinarith [Nat.mul_pos hx (by omega : 0 < y₁ + z₁)]
  have hupper : 4 * x * (y₁ * z₁) ≤ (2 * x + 6) * (y₁ * z₁) := by nlinarith
  have hx_lt : 6 < 4 * x := Nat.lt_of_mul_lt_mul_right hlower
  have hx_le : 4 * x ≤ 2 * x + 6 := Nat.le_of_mul_le_mul_right hupper hyz_pos
  have hgcd : Nat.gcd 6 x = 1 := hII.gcd_x
  rcases (by omega : x = 2 ∨ x = 3) with rfl | rfl <;> norm_num at hgcd

/-- Composite `15` admits no Type B solution. -/
theorem not_hasTypeB_fifteen : ¬ HasTypeB 15 := by
  intro h
  obtain ⟨d, n, hd, hn, hdvd⟩ := (hasTypeB_iff_exists_dvd (by decide : 0 < 15)).mp h
  have hle : 4 * d * n - 1 ≤ 15 + n := Nat.le_of_dvd (by omega) hdvd
  have h4n_mul : 4 * n ≤ 4 * d * n := by nlinarith
  have h4d_mul : 4 * d ≤ 4 * d * n := by nlinarith
  have hn_le : n ≤ 5 := by omega
  have hd_le : d ≤ 5 := by omega
  interval_cases d <;> interval_cases n <;> norm_num at hdvd

/-- Prime `193` admits the Type B triple `(5, 2, 5)`, giving `(50, 1930, 4825)`. -/
theorem isTypeBTriple_193 : IsTypeBTriple 193 5 2 5 := by
  rw [isTypeBTriple_iff_eq]; decide

/-- Prime `193` has a Type B solution. -/
theorem hasTypeB_193 : HasTypeB 193 := isTypeBTriple_193.hasTypeB

/-- Prime `2521` admits the Type B triple `(11, 2, 29)`, giving `(638, 55462, 804199)`. -/
theorem isTypeBTriple_2521 : IsTypeBTriple 2521 11 2 29 := by
  rw [isTypeBTriple_iff_eq]; decide

/-- Prime `2521` has a Type B solution. -/
theorem hasTypeB_2521 : HasTypeB 2521 := isTypeBTriple_2521.hasTypeB

/-! ### 2. Square Obstruction and Jacobi / Legendre Bounds -/

/-- No perfect square `m ^ 2` admits a Type B solution. -/
theorem not_hasTypeB_sq (m : ℕ) : ¬ HasTypeB (m ^ 2) := by
  intro h
  obtain ⟨d, n, hd, hn, hdvd⟩ := (hasTypeB_iff_exists_dvd h.pos).mp h
  have hcast : ((m ^ 2 + n : ℕ) : ZMod (4 * d * n - 1)) = 0 :=
    (ZMod.natCast_eq_zero_iff (m ^ 2 + n) (4 * d * n - 1)).mpr hdvd
  push_cast at hcast
  have hsq : IsSquare (-(n : ZMod (4 * d * n - 1))) :=
    ⟨(m : ZMod (4 * d * n - 1)), by rw [← eq_neg_iff_add_eq_zero.mpr hcast, sq]⟩
  exact Nat.not_isSquare_neg_natCast_zmod_four_mul_sub_one hd hn hsq

/-- For all `d, n > 0`, the Jacobi symbol `jacobiSym (-(n : ℤ)) (4 * d * n - 1)` equals `-1`. -/
theorem jacobiSym_neg_four_mul_sub_one_eq_neg_one {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    jacobiSym (-(n : ℤ)) (4 * d * n - 1) = -1 :=
  Nat.jacobiSym_neg_four_mul_sub_one hd hn

/-- When `4 * d * n - 1` is prime (`d, n > 0`), the Legendre symbol of `n` modulo `4 * d * n - 1`
is `1` and `n` is a square in `\mathrm{ZMod} (4 * d * n - 1)`. -/
theorem legendreSym_and_isSquare_of_prime {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hp : (4 * d * n - 1).Prime) :
    @legendreSym (4 * d * n - 1) ⟨hp⟩ (n : ℤ) = 1 ∧ IsSquare (n : ZMod (4 * d * n - 1)) := by
  have : Fact (4 * d * n - 1).Prime := ⟨hp⟩
  exact ⟨Nat.legendreSym_four_mul_sub_one hd hn,
    Nat.isSquare_natCast_zmod_four_mul_sub_one_of_prime hd hn hp⟩

/-- Sharpness at the composite modulus `15 = 4 * 2 * 2 - 1 = 4 * 4 * 1 - 1`: `jacobiSym (2 : ℤ) 15`
and `jacobiSym (1 : ℤ) 15` both equal `1`, yet `2` is not a square in `\mathrm{ZMod} 15` while `1`
is. -/
theorem composite_modulus_fifteen_sharpness :
    4 * 2 * 2 - 1 = 15 ∧ 4 * 4 * 1 - 1 = 15 ∧ ¬ Nat.Prime 15 ∧
      jacobiSym (2 : ℤ) 15 = 1 ∧ ¬ IsSquare (2 : ZMod 15) ∧
      jacobiSym (1 : ℤ) 15 = 1 ∧ IsSquare (1 : ZMod 15) := by
  have hJ2 : jacobiSym (2 : ℤ) 15 = 1 :=
    Nat.jacobiSym_four_mul_sub_one (d := 2) (n := 2) (by decide) (by decide)
  have hJ1 : jacobiSym (1 : ℤ) 15 = 1 := jacobiSym.one_left 15
  exact ⟨rfl, rfl, by decide, hJ2, by decide, hJ1, IsSquare.one⟩

/-! ### 3. Divisor-Sum Parametrization of `4 * k + 1` -/

/-- General divisor-sum characterization of `HasTypeB (4 * k + 1)`: a Type B solution exists if
and only if there exist `t ≥ 0` and positive integers `a, b` with `a * b ∣ k + 1 + t` and
`a + b = 3 + 4 * t`. -/
theorem hasTypeB_four_mul_add_one_iff (k : ℕ) :
    HasTypeB (4 * k + 1) ↔
      ∃ t a b : ℕ, 0 < a ∧ 0 < b ∧ a * b ∣ k + 1 + t ∧ a + b = 3 + 4 * t := by
  rw [hasTypeB_iff]
  constructor
  · rintro ⟨d, u, v, hbt⟩
    obtain ⟨_, hd, hu, hv, heq⟩ := isTypeBTriple_iff_eq.mp hbt
    have hmul4 : 4 * (d * u * v) = 4 * k + 1 + u + v := by linarith
    have hmod : (u + v) % 4 = 3 := by omega
    have h3 : 3 ≤ u + v := by omega
    set t := (u + v - 3) / 4
    have hab : u + v = 3 + 4 * t := by omega
    have hdvd : u * v ∣ k + 1 + t := by
      refine ⟨d, ?_⟩
      have h4 : 4 * (k + 1 + t) = 4 * (u * v * d) := by
        calc 4 * (k + 1 + t) = 4 * k + 1 + (3 + 4 * t) := by ring
          _ = 4 * k + 1 + (u + v) := by rw [← hab]
          _ = 4 * d * u * v := by linarith
          _ = 4 * (u * v * d) := by ring
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) h4
    exact ⟨t, u, v, hu, hv, hdvd, hab⟩
  · rintro ⟨t, a, b, ha, hb, ⟨d, hd_eq⟩, hab⟩
    have hpos_prod : 0 < a * b * d := by omega
    have hd_pos : 0 < d := Nat.pos_of_mul_pos_left hpos_prod
    have heq : 4 * d * a * b = 4 * k + 1 + a + b := by
      calc 4 * d * a * b = 4 * (a * b * d) := by ring
        _ = 4 * (k + 1 + t) := by rw [← hd_eq]
        _ = 4 * k + 1 + (3 + 4 * t) := by ring
        _ = 4 * k + 1 + (a + b) := by rw [hab]
        _ = 4 * k + 1 + a + b := by ring
    exact ⟨d, a, b, isTypeBTriple_iff_eq.mpr ⟨by omega, hd_pos, ha, hb, heq⟩⟩

/-- When `4 * k + 1` is prime, any divisors `a, b ∣ k + 1 + t` satisfying `a + b = 3 + 4 * t` are
necessarily coprime. -/
theorem coprime_of_dvd_add_of_four_mul_add_one_prime {k t a b : ℕ} (hp : (4 * k + 1).Prime)
    (ha : a ∣ k + 1 + t) (hb : b ∣ k + 1 + t) (hab : a + b = 3 + 4 * t) :
    a.Coprime b := by
  have hk_pos : 0 < k + 1 + t := by omega
  have ha_le : a ≤ k + 1 + t := Nat.le_of_dvd hk_pos ha
  have hb_le : b ≤ k + 1 + t := Nat.le_of_dvd hk_pos hb
  have hlt : k + 1 + t < 4 * k + 1 := by omega
  set g := a.gcd b
  have hgk : g ∣ k + 1 + t := (Nat.gcd_dvd_left a b).trans ha
  have hgab : g ∣ 3 + 4 * t := hab ▸ Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
  have hgp : g ∣ 4 * k + 1 := by
    have h4 : g ∣ (4 * k + 1) + (3 + 4 * t) := by
      rw [show (4 * k + 1) + (3 + 4 * t) = 4 * (k + 1 + t) by ring]
      exact dvd_mul_of_dvd_right hgk 4
    exact (Nat.dvd_add_left hgab).mp h4
  rcases (Nat.dvd_prime hp).mp hgp with hg1 | hgp_eq
  · exact hg1
  · have hp_le : 4 * k + 1 ≤ k + 1 + t := Nat.le_of_dvd hk_pos (hgp_eq ▸ hgk)
    omega

/-- When `4 * k + 1` is prime, `HasTypeB (4 * k + 1)` holds if and only if there exist `t ≥ 0` and
positive divisors `a ∣ k + 1 + t`, `b ∣ k + 1 + t` with `a + b = 3 + 4 * t`. -/
theorem hasTypeB_four_mul_add_one_iff_of_prime {k : ℕ} (hp : (4 * k + 1).Prime) :
    HasTypeB (4 * k + 1) ↔
      ∃ t a b : ℕ, 0 < a ∧ 0 < b ∧ a ∣ k + 1 + t ∧ b ∣ k + 1 + t ∧ a + b = 3 + 4 * t := by
  rw [hasTypeB_four_mul_add_one_iff k]
  constructor
  · rintro ⟨t, a, b, ha, hb, hab_dvd, hab⟩
    exact ⟨t, a, b, ha, hb, (dvd_mul_right a b).trans hab_dvd, (dvd_mul_left b a).trans hab_dvd,
      hab⟩
  · rintro ⟨t, a, b, ha, hb, ha_dvd, hb_dvd, hab⟩
    have hcop := coprime_of_dvd_add_of_four_mul_add_one_prime hp ha_dvd hb_dvd hab
    exact ⟨t, a, b, ha, hb, hcop.mul_dvd_of_dvd_of_dvd ha_dvd hb_dvd, hab⟩

/-- Counterexample showing that for composite `4 * k + 1` (`k = 6`, `4 * 6 + 1 = 25`), individual
divisibility `a ∣ k + 1 + t ∧ b ∣ k + 1 + t` with `a + b = 3 + 4 * t` can hold (`t = 3`, `a = 5`,
`b = 10`) even though `25 = 5 ^ 2` admits no Type B solution. -/
theorem cor2_composite_counterexample :
    ¬ HasTypeB (4 * 6 + 1) ∧
      ∃ t a b : ℕ, 0 < a ∧ 0 < b ∧ a ∣ 6 + 1 + t ∧ b ∣ 6 + 1 + t ∧ a + b = 3 + 4 * t := by
  refine ⟨?_, 3, 5, 10, by decide, by decide, ⟨2, rfl⟩, ⟨1, rfl⟩, rfl⟩
  simpa only [show 4 * 6 + 1 = 5 ^ 2 by rfl] using not_hasTypeB_sq 5

/-! ### 4. Dual Congruence Symmetry and the Example `2521` -/

/-- Dual divisibility equivalence `4 * d * n - 1 ∣ a + n ↔ 4 * d * n - 1 ∣ 4 * a * d + 1` for
all `d, n > 0`. -/
theorem dvd_add_iff_dvd_four_mul_add_one {a d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    4 * d * n - 1 ∣ a + n ↔ 4 * d * n - 1 ∣ 4 * a * d + 1 := by
  set M := 4 * d * n - 1
  have h1 : 1 ≤ 4 * d * n := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hsum : 4 * d * (a + n) = (4 * a * d + 1) + M := by
    have hM : M + 1 = 4 * d * n := by omega
    calc 4 * d * (a + n) = 4 * a * d + 4 * d * n := by ring
      _ = 4 * a * d + (M + 1) := by rw [hM]
      _ = (4 * a * d + 1) + M := by ring
  have hcop : M.Coprime (4 * d) := by
    rw [Nat.Coprime]
    have hg1 : M.gcd (4 * d) ∣ M := Nat.gcd_dvd_left M (4 * d)
    have hg2 : M.gcd (4 * d) ∣ 4 * d := Nat.gcd_dvd_right M (4 * d)
    have hgn : M.gcd (4 * d) ∣ 4 * d * n := dvd_mul_of_dvd_left hg2 n
    have hM : M + 1 = 4 * d * n := by omega
    exact Nat.dvd_one.mp ((Nat.dvd_add_right hg1).mp (hM ▸ hgn))
  constructor
  · intro hdvd
    exact (Nat.dvd_add_left (dvd_refl M)).mp (hsum ▸ dvd_mul_of_dvd_right hdvd (4 * d))
  · intro hdvd
    exact hcop.dvd_of_dvd_mul_left (hsum ▸ Nat.dvd_add hdvd (dvd_refl M))

/-- Dual congruence construction: from `4 * d * n - 1 ∣ a + n`, setting
`u := (a + n) / (4 * d * n - 1)` and `M' := (4 * a * d + 1) / (4 * d * n - 1)` yields
`0 < u`, `M' = 4 * d * u - 1`, `M' ∣ a + u`, `(a + u) / M' = n`, the integer congruence
`(a : ℤ) ≡ -(u : ℤ) [ZMOD (M' : ℤ)]`, and the two swapped Type B triples `(a, d, u, n)` and
`(a, d, n, u)`. -/
theorem prop5_dual_congruence {a d n : ℕ} (ha : 0 < a) (hd : 0 < d) (hn : 0 < n)
    (hdvd : 4 * d * n - 1 ∣ a + n) :
    let u := (a + n) / (4 * d * n - 1)
    let M' := (4 * a * d + 1) / (4 * d * n - 1)
    0 < u ∧ M' = 4 * d * u - 1 ∧ M' ∣ a + u ∧ (a + u) / M' = n ∧
      (a : ℤ) ≡ -(u : ℤ) [ZMOD (M' : ℤ)] ∧
      IsTypeBTriple a d u n ∧ IsTypeBTriple a d n u := by
  intro u M'
  set M := 4 * d * n - 1
  have hdn1 : 1 ≤ 4 * d * n := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hdn4 : 4 ≤ 4 * d * n := by nlinarith
  have hM_pos : 0 < M := by dsimp only [M]; omega
  have hu_mul : u * M = a + n := Nat.div_mul_cancel hdvd
  have hu_pos : 0 < u := Nat.pos_of_mul_pos_right (hu_mul.symm ▸ Nat.add_pos_left ha n)
  have hdvd' : M ∣ 4 * a * d + 1 := (dvd_add_iff_dvd_four_mul_add_one hd hn).mp hdvd
  have hM'_mul : M' * M = 4 * a * d + 1 := Nat.div_mul_cancel hdvd'
  have hM_add : M + 1 = 4 * d * n := by dsimp only [M]; omega
  have hu1 : 1 ≤ 4 * d * u := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hdu4 : 4 ≤ 4 * d * u := by nlinarith
  have hM'_eq : M' = 4 * d * u - 1 := by
    have hmul : (4 * d * u - 1) * M + M = M' * M + M := by
      calc (4 * d * u - 1) * M + M = (4 * d * u - 1 + 1) * M := by ring
        _ = 4 * d * u * M := by rw [Nat.sub_add_cancel hu1]
        _ = 4 * d * (u * M) := by ring
        _ = 4 * d * (a + n) := by rw [hu_mul]
        _ = 4 * a * d + 4 * d * n := by ring
        _ = 4 * a * d + (M + 1) := by rw [hM_add]
        _ = (4 * a * d + 1) + M := by ring
        _ = M' * M + M := by rw [hM'_mul]
    exact (Nat.eq_of_mul_eq_mul_right hM_pos (Nat.add_right_cancel hmul)).symm
  have hbt : IsTypeBTriple a d u n := isTypeBTriple_of_dvd_add ha hd hn hdvd
  have heq : 4 * d * u * n = a + u + n := (isTypeBTriple_iff_eq.mp hbt).2.2.2.2
  have hM'n : M' * n = a + u := by
    have hadd : M' * n + n = (a + u) + n := by
      calc M' * n + n = (4 * d * u - 1 + 1) * n := by rw [hM'_eq]; ring
        _ = 4 * d * u * n := by rw [Nat.sub_add_cancel hu1]
        _ = a + u + n := heq
    exact Nat.add_right_cancel hadd
  have hM'_dvd : M' ∣ a + u := ⟨n, hM'n.symm⟩
  have hM'_pos : 0 < M' := by rw [hM'_eq]; omega
  have hdiv : (a + u) / M' = n := by
    rw [← hM'n, Nat.mul_comm M' n, Nat.mul_div_cancel n hM'_pos]
  have hmod : (a : ℤ) ≡ -(u : ℤ) [ZMOD (M' : ℤ)] :=
    (dvd_add_iff_intModEq M' a u).mp hM'_dvd
  exact ⟨hu_pos, hM'_eq, hM'_dvd, hdiv, hmod, hbt, hbt.swap_uv⟩

/-- Full cyclic equivalence between dual congruences for positive parameters `a, d, n, u`. -/
theorem prop5_dual_congruence_intModEq_iff {a d n u : ℕ} (ha : 0 < a) (hd : 0 < d)
    (hn : 0 < n) (hu : 0 < u) :
    ((a : ℤ) ≡ -(n : ℤ) [ZMOD ((4 * d * n - 1 : ℕ) : ℤ)] ∧
      u = (a + n) / (4 * d * n - 1)) ↔
    ((a : ℤ) ≡ -(u : ℤ) [ZMOD ((4 * d * u - 1 : ℕ) : ℤ)] ∧
      n = (a + u) / (4 * d * u - 1)) := by
  have symm_imp : ∀ {x y : ℕ}, 0 < x → 0 < y →
      (a : ℤ) ≡ -(x : ℤ) [ZMOD ((4 * d * x - 1 : ℕ) : ℤ)] →
      y = (a + x) / (4 * d * x - 1) →
      (a : ℤ) ≡ -(y : ℤ) [ZMOD ((4 * d * y - 1 : ℕ) : ℤ)] ∧
        x = (a + y) / (4 * d * y - 1) := by
    intro x y hx _ hmod hy_eq
    have hdvd : 4 * d * x - 1 ∣ a + x :=
      (dvd_add_iff_intModEq (4 * d * x - 1) a x).mpr hmod
    have hprop := prop5_dual_congruence ha hd hx hdvd
    dsimp only at hprop
    obtain ⟨_, hM'_eq, _, hdiv, hmod', _, _⟩ := hprop
    subst hy_eq
    rw [hM'_eq] at hmod' hdiv
    exact ⟨hmod', hdiv.symm⟩
  exact ⟨fun ⟨h1, h2⟩ ↦ symm_imp hn hu h1 h2, fun ⟨h1, h2⟩ ↦ symm_imp hu hn h1 h2⟩

/-- Dual Type B congruences and quadratic-residue verification at `p = 2521`: the two dual moduli
`87` and `1275` are both composite, `2521 % 840 = 1`, and every integer in `1..10` is a square
modulo `2521`. -/
theorem example_2521_dual_and_squares :
    4 * 11 * 2 - 1 = 87 ∧ 4 * 11 * 29 - 1 = 1275 ∧
      ¬ Nat.Prime 87 ∧ ¬ Nat.Prime 1275 ∧
      87 ∣ 2521 + 2 ∧ 1275 ∣ 2521 + 29 ∧
      IsTypeBTriple 2521 11 29 2 ∧ 2521 % 840 = 1 ∧
      ∀ k ∈ Finset.Icc (1 : ℕ) 10, IsSquare (k : ZMod 2521) := by
  refine ⟨rfl, rfl, ?_, ?_, ⟨29, by norm_num⟩, ⟨2, by norm_num⟩,
    isTypeBTriple_2521.swap_uv, rfl, ?_⟩
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) ⟨29, rfl⟩ (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) ⟨425, rfl⟩ (by decide) (by decide)
  · have sq_of_eq : ∀ {k r q : ℕ}, r * r = q * 2521 + k → IsSquare (k : ZMod 2521) := by
      intro k r q hrq
      refine ⟨(r : ZMod 2521), ?_⟩
      have hcast := congr_arg (Nat.cast : ℕ → ZMod 2521) hrq
      simp only [Nat.cast_add, Nat.cast_mul] at hcast
      rw [ZMod.natCast_self, mul_zero, zero_add] at hcast
      exact hcast.symm
    have hs2 : IsSquare ((2 : ℕ) : ZMod 2521) := sq_of_eq (r := 1046) (q := 434) (by norm_num)
    have hs3 : IsSquare ((3 : ℕ) : ZMod 2521) := sq_of_eq (r := 123) (q := 6) (by norm_num)
    have hs5 : IsSquare ((5 : ℕ) : ZMod 2521) := sq_of_eq (r := 643) (q := 164) (by norm_num)
    have hs7 : IsSquare ((7 : ℕ) : ZMod 2521) := sq_of_eq (r := 668) (q := 177) (by norm_num)
    intro k hk
    obtain ⟨hk1, hk10⟩ := Finset.mem_Icc.mp hk
    interval_cases k
    · exact IsSquare.one
    · exact hs2
    · exact hs3
    · exact ⟨2, by norm_num⟩
    · exact hs5
    · rw [show ((6 : ℕ) : ZMod 2521) = ((2 : ℕ) : ZMod 2521) * ((3 : ℕ) : ZMod 2521) by norm_num]
      exact hs2.mul hs3
    · exact hs7
    · rw [show ((8 : ℕ) : ZMod 2521) = ((2 : ℕ) : ZMod 2521) * ((4 : ℕ) : ZMod 2521) by norm_num]
      exact hs2.mul ⟨2, by norm_num⟩
    · exact ⟨3, by norm_num⟩
    · rw [show ((10 : ℕ) : ZMod 2521) = ((2 : ℕ) : ZMod 2521) * ((5 : ℕ) : ZMod 2521) by norm_num]
      exact hs2.mul hs5

/-! ### 5. Shared Type A and Type B Solutions for Primes -/

/-- A prime `p` admits an Erdős–Straus solution simultaneously of Type A and Type B if and only if
there exists `d > 0` with `4 * d - 1 ∣ p + 1`. -/
theorem hasTypeA_and_hasTypeB_shared_iff_of_prime {p : ℕ} (hp : p.Prime) :
    (∃ d u v D U V : ℕ, IsTypeATriple p d u v ∧ IsTypeBTriple p D U V ∧
      d * u = D * U * V ∧ d * v = D * U * p ∧ d * u * v = D * V * p) ↔
      ∃ d : ℕ, 0 < d ∧ 4 * d - 1 ∣ p + 1 := by
  constructor
  · rintro ⟨d, u, v, D, U, V, hA, hB, hx, hy, hz⟩
    obtain ⟨_, hd, hu, hv, _⟩ := isTypeATriple_iff_eq.mp hA
    obtain ⟨_, hD, hU, hV, heqB⟩ := isTypeBTriple_iff_eq.mp hB
    set x := d * u
    set y := d * v
    set z := d * u * v
    have hx_pos : 0 < x := Nat.mul_pos hd hu
    have hxy : x * y = d * z := by dsimp only [x, y, z]; ring
    have hyz : y * z = D * x * p ^ 2 := by
      calc y * z = (D * U * p) * (D * V * p) := by rw [← hy, ← hz]
        _ = D * (D * U * V) * p ^ 2 := by ring
        _ = D * x * p ^ 2 := by rw [← hx]
    have hy2 : y ^ 2 = d * D * p ^ 2 := by
      refine Nat.eq_of_mul_eq_mul_left hx_pos ?_
      calc x * y ^ 2 = y * (x * y) := by ring
        _ = y * (d * z) := by rw [hxy]
        _ = d * (y * z) := by ring
        _ = d * (D * x * p ^ 2) := by rw [hyz]
        _ = x * (d * D * p ^ 2) := by ring
    have hDU : D * U ^ 2 = d := by
      refine Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hD (pow_pos hp.pos 2)) ?_
      calc D * U ^ 2 * (D * p ^ 2) = (D * U * p) ^ 2 := by ring
        _ = y ^ 2 := by rw [← hy]
        _ = d * (D * p ^ 2) := by rw [hy2]; ring
    have hdv : d * v ^ 2 = D * p ^ 2 := by
      refine Nat.eq_of_mul_eq_mul_left hd ?_
      calc d * (d * v ^ 2) = (d * v) ^ 2 := by ring
        _ = y ^ 2 := by rfl
        _ = d * (D * p ^ 2) := by rw [hy2]; ring
    have hII := hB.isErdosStrausTypeIISol hp
    have hnot_x : ¬ p ∣ x := hp.coprime_iff_not_dvd.mp (hx ▸ hII.gcd_x)
    have hnot_d : ¬ p ∣ d := fun hpd ↦ hnot_x (dvd_mul_of_dvd_left hpd u)
    have hp_dvd_v2 : p ∣ v ^ 2 := by
      have hp_dvd_dv2 : p ∣ d * v ^ 2 := hdv ▸ ⟨D * p, by ring⟩
      exact (hp.dvd_mul.mp hp_dvd_dv2).resolve_left hnot_d
    have hp_dvd_v : p ∣ v := hp.dvd_of_dvd_pow hp_dvd_v2
    obtain ⟨m, hm⟩ := hp_dvd_v
    have hdm : d * m ^ 2 = D := by
      refine Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2) ?_
      calc d * m ^ 2 * p ^ 2 = d * (p * m) ^ 2 := by ring
        _ = d * v ^ 2 := by rw [← hm]
        _ = D * p ^ 2 := hdv
    have hmU : m ^ 2 * U ^ 2 = 1 := by
      refine Nat.eq_of_mul_eq_mul_left hd ?_
      calc d * (m ^ 2 * U ^ 2) = (d * m ^ 2) * U ^ 2 := by ring
        _ = D * U ^ 2 := by rw [hdm]
        _ = d := hDU
        _ = d * 1 := by ring
    have hU2 : U ^ 2 = 1 := Nat.eq_one_of_mul_eq_one_left hmU
    have hU1 : U = 1 := by simpa [sq] using hU2
    have heqB' : 4 * D * V = p + 1 + V := by simpa [hU1] using heqB
    refine ⟨D, hD, ⟨V, ?_⟩⟩
    have h1 : 1 ≤ 4 * D := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hadd : (4 * D - 1) * V + V = p + 1 + V := by
      calc (4 * D - 1) * V + V = (4 * D - 1 + 1) * V := by ring
        _ = 4 * D * V := by rw [Nat.sub_add_cancel h1]
        _ = p + 1 + V := heqB'
    exact (Nat.add_right_cancel hadd).symm
  · rintro ⟨d, hd, hdvd⟩
    have hdvd1 : 4 * d * 1 - 1 ∣ p + 1 := by simpa using hdvd
    have hB := isTypeBTriple_of_dvd_add hp.pos hd Nat.one_pos hdvd1
    set u := (p + 1) / (4 * d * 1 - 1)
    obtain ⟨_, _, hu, _, heqB⟩ := isTypeBTriple_iff_eq.mp hB
    have heqA : 4 * d * u * p = p * (1 + u + p) := by
      have heqB1 : 4 * d * u = p + u + 1 := by simpa using heqB
      calc 4 * d * u * p = (4 * d * u) * p := by ring
        _ = (p + u + 1) * p := by rw [heqB1]
        _ = p * (1 + u + p) := by ring
    have hA : IsTypeATriple p d u p := isTypeATriple_iff_eq.mpr ⟨hp.pos, hd, hu, hp.pos, heqA⟩
    exact ⟨d, u, p, d, 1, u, hA, hB.swap_uv, by ring, by ring, by ring⟩

/-- Sorted-triple variant of the shared Type A and Type B characterization for primes `p`. -/
theorem hasTypeA_and_hasTypeB_shared_sorted_iff_of_prime {p : ℕ} (hp : p.Prime) :
    (∃ x y z : ℕ, x ≤ y ∧ y ≤ z ∧
      (∃ d u v : ℕ, IsTypeATriple p d u v ∧ x = d * u ∧ y = d * v ∧ z = d * u * v) ∧
      (∃ D U V : ℕ, IsTypeBTriple p D U V ∧ x = D * U * V ∧ y = D * U * p ∧ z = D * V * p)) ↔
      ∃ d : ℕ, 0 < d ∧ 4 * d - 1 ∣ p + 1 := by
  constructor
  · rintro ⟨x, y, z, _, _, ⟨d, u, v, hA, rfl, rfl, rfl⟩, ⟨D, U, V, hB, hx, hy, hz⟩⟩
    exact (hasTypeA_and_hasTypeB_shared_iff_of_prime hp).mp ⟨d, u, v, D, U, V, hA, hB, hx, hy, hz⟩
  · rintro ⟨d, hd, hdvd⟩
    have hdvd1 : 4 * d * 1 - 1 ∣ p + 1 := by simpa using hdvd
    have hB := isTypeBTriple_of_dvd_add hp.pos hd Nat.one_pos hdvd1
    set u := (p + 1) / (4 * d * 1 - 1)
    obtain ⟨_, _, hu, _, heqB⟩ := isTypeBTriple_iff_eq.mp hB
    have heqA : 4 * d * u * p = p * (1 + u + p) := by
      have heqB1 : 4 * d * u = p + u + 1 := by simpa using heqB
      calc 4 * d * u * p = (4 * d * u) * p := by ring
        _ = (p + u + 1) * p := by rw [heqB1]
        _ = p * (1 + u + p) := by ring
    have hA : IsTypeATriple p d u p := isTypeATriple_iff_eq.mpr ⟨hp.pos, hd, hu, hp.pos, heqA⟩
    have hu_lt_p : u < p := by
      have hmul : (4 * d - 1) * u = p + 1 := by
        have h1 : 1 ≤ 4 * d := by omega
        calc (4 * d - 1) * u = 4 * d * u - u := by
              rw [Nat.mul_sub_right_distrib, Nat.one_mul]
          _ = p + 1 := by omega
      have h3le : 3 ≤ 4 * d - 1 := by omega
      have h3u : 3 * u ≤ p + 1 := hmul ▸ Nat.mul_le_mul_right u h3le
      have hp2 : 2 ≤ p := hp.two_le
      omega
    have hxy : d * u ≤ d * p := Nat.mul_le_mul_left d hu_lt_p.le
    have hyz : d * p ≤ d * u * p := by
      calc d * p = d * 1 * p := by ring
        _ ≤ d * u * p := Nat.mul_le_mul_right p (Nat.mul_le_mul_left d hu)
    refine ⟨d * u, d * p, d * u * p, hxy, hyz, ⟨d, u, p, hA, rfl, rfl, rfl⟩,
      ⟨d, 1, u, hB.swap_uv, by ring, by ring, by ring⟩⟩

/-- Congruence variant of the shared Type A and Type B characterization for primes `p`:
`p` admits a shared Type A and Type B solution if and only if `(p : ℤ) ≡ -1 [ZMOD (4 * d - 1)]`
for some `d > 0`. -/
theorem hasTypeA_and_hasTypeB_shared_iff_intModEq_of_prime {p : ℕ} (hp : p.Prime) :
    (∃ d u v D U V : ℕ, IsTypeATriple p d u v ∧ IsTypeBTriple p D U V ∧
      d * u = D * U * V ∧ d * v = D * U * p ∧ d * u * v = D * V * p) ↔
      ∃ d : ℕ, 0 < d ∧ (p : ℤ) ≡ -1 [ZMOD ((4 * d - 1 : ℕ) : ℤ)] := by
  rw [hasTypeA_and_hasTypeB_shared_iff_of_prime hp]
  refine exists_congr fun d ↦ and_congr_right fun _ ↦ ?_
  simpa using dvd_add_iff_intModEq (4 * d - 1) p 1

end Papers.arxiv_2404_01508
