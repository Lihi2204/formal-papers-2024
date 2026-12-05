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

public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Floor
public import Mathlib.Order.Bounds.Defs
public import Papers.arxiv_2404_01508.Defs

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2404_01508.TypeA
import Papers.arxiv_2404_01508.TypeB

/-!
# Coordinate and Parameter Bounds for Type A and Type B Solutions (`arXiv:2404.01508`)

Upper bounds and optimality results for the scaling parameter $d$ and auxiliary parameter $t$
in Type A and Type B Erdős–Straus solutions from Miguel Ángel López, *A Complete Congruence System
for the Erdős–Straus Conjecture* (`arXiv:2404.01508`). All declarations in this module are proved
under standard Lean axioms.

## Main declarations

- `prop1_typeA_d_bound`, `prop1_typeA_d_bound_floor`, `prop1_typeA_d_bound_of_odd`,
  `prop1_bound_optimal`: upper bound $d \le \lfloor (p + 3) / 8 \rfloor$ for Type A triples of a
  prime $p \equiv 1 \pmod 4$, attainment for all $p \equiv 5 \pmod 8$ ($k$ odd), and explicit
  optimality witness at $p = 13$.
- `prop2_typeA_t_bound`, `prop2_typeA_t_bound_of_prime`, `remark3_typeA_t_bound_optimal`: upper
  bound $t \le \lfloor (k - 1) / 3 \rfloor$ on the auxiliary parameter $t$ for divisors
  $w \mid k + 1 + t$ with $3 + 4 t \mid w + 1$, attainment whenever $k \equiv 1 \pmod 3$, and
  explicit prime witness at $k = 4$ ($p = 17$).
- `prop3_typeB_d_bound`, `prop3_typeB_d_bound_floor`, `prop3_bound_optimal`,
  `prop3_even_prime_sharpness`: upper bound $d \le \lfloor (p + 3) / 8 \rfloor$ for Type B triples
  of odd $p$, optimality at $p \equiv 5 \pmod 8$ ($p = 5, 13$), and sharpness of oddness at
  $p = 2$.
- `max_sum_of_mul_dvd`, `max_sum_of_mul_dvd_isGreatest`, `prop4_typeB_t_bound_of_mul_dvd`,
  `prop4_typeB_t_bound_of_prime`, `prop4_typeB_t_bound_optimal`, `prop4_counterexamples`: maximal
  divisor-pair sum $a + b \le n + 1$ for $a b \mid n$, Type B bound $t \le \lfloor (k - 1) / 3
  \rfloor$ under product divisibility or primality of $4 k + 1$, optimality for
  $k \equiv 1 \pmod 3$, and counterexamples documenting the missing product-divisibility /
  primality and $p = 4 k + 1$ hypotheses.

## Source correspondence

- `main.tex` (lines 234–274):
  - Proposition 1 (lines 236–242): `prop1_typeA_d_bound`, `prop1_typeA_d_bound_floor`,
    `prop1_typeA_d_bound_of_odd`, `prop1_bound_optimal`.
  - Proposition 2 (lines 244–250): `prop2_typeA_t_bound`, `prop2_typeA_t_bound_of_prime`.
  - Remark 3 (lines 252–254): `remark3_typeA_t_bound_optimal`.
  - Proposition 3 (lines 258–266): `prop3_typeB_d_bound`, `prop3_typeB_d_bound_floor`,
    `prop3_bound_optimal`, `prop3_even_prime_sharpness`.
  - Proposition 4 (lines 268–274): `max_sum_of_mul_dvd`, `max_sum_of_mul_dvd_isGreatest`,
    `prop4_typeB_t_bound_of_mul_dvd`, `prop4_typeB_t_bound_of_prime`,
    `prop4_typeB_t_bound_optimal`, `prop4_counterexamples`.

## Formalization Notes

- `main.tex`, Proposition 1 proof (line 241) in `arXiv:2404.01508`:
  writes $t > 0$ when citing Theorem 1, although Theorem 1 has $t \ge 0$ and the
  end of the same proof sets $t = 0$. The statement of Proposition 1 itself is unaffected.
- `main.tex`, Proposition 4 (lines 268–274) in `arXiv:2404.01508`:
  two wording discrepancies mirror Theorem 6:
  1. The statement assumes only "two positive divisors $a, b$ of $k + 1 + t$ such that
     $a + b = 3 + 4 t$", whereas its proof (line 273) invokes $\max\{a + b \mid a b \mid n\} =
     n + 1$, requiring the stronger product divisibility $a b \mid k + 1 + t$. Under primality of
     $4 k + 1$, $a$ and $b$ are forced coprime
     (`coprime_of_dvd_add_of_four_mul_add_one_prime`), so the two forms coincide
     (`prop4_typeB_t_bound_of_prime`). Without primality, individual divisibility allows
     $t > \lfloor (k - 1) / 3 \rfloor$, e.g. $k = 6$ ($4 \cdot 6 + 1 = 25$), $t = 3$, $a = 5$,
     $b = 10$ (`prop4_counterexamples`).
  2. Proposition 4 says "Under the conditions of Proposition 3", which specifies only that $p$ is
     an odd prime and does not introduce $k$; implicitly $p = 4 k + 1$ is prime with $k \ge 1$
     (for $k = 0$, $4 \cdot 0 + 1 = 1$ is not prime and $\lfloor (k - 1) / 3 \rfloor = -1 < 0$,
     while odd primes $p \equiv 3 \pmod 4$ such as $p = 3$ are not of the form $4 k + 1$).
-/

public section

namespace Papers.arxiv_2404_01508

open Nat
open PaperLib

private lemma nat_div_eq_floor_rat (a : ℕ) {b : ℕ} (hb : 0 < b) :
    ((a / b : ℕ) : ℤ) = ⌊(a : ℚ) / (b : ℚ)⌋ := by
  symm
  rw [Int.floor_eq_iff]
  have hb_q : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb
  have h1 : a / b * b ≤ a := Nat.div_mul_le_self a b
  have h2 : a < (a / b + 1) * b := by
    have hdm := Nat.div_add_mod a b
    have hlt := Nat.mod_lt a hb
    linarith
  have h1q : ((a / b : ℕ) : ℚ) * (b : ℚ) ≤ (a : ℚ) := by exact_mod_cast h1
  have h2q : (a : ℚ) < (((a / b : ℕ) : ℚ) + 1) * (b : ℚ) := by exact_mod_cast h2
  refine ⟨?_, ?_⟩
  · simpa only [Int.cast_natCast] using (le_div_iff₀ hb_q).mpr h1q
  · simpa only [Int.cast_natCast] using (div_lt_iff₀ hb_q).mpr h2q

/-! ### 1. Proposition 1: Upper Bound and Optimality for Type A `d` -/

/-- **Proposition 1 (`arXiv:2404.01508`)**: for a prime `p ≡ 1 [MOD 4]`, every Type A triple
`(d, u, v)` for `p` satisfies `d ≤ (p + 3) / 8` (i.e. `d ≤ ⌊(p + 3) / 8⌋`). -/
theorem prop1_typeA_d_bound {p d u v : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (h : IsTypeATriple p d u v) : d ≤ (p + 3) / 8 := by
  have hd_pos : 0 < d := h.pos_d
  obtain ⟨n, hn_pos, hdvd⟩ := h.exists_dvd_add_four_mul_of_prime hp
  obtain ⟨m, hm⟩ := hdvd
  have hdn : 1 ≤ 4 * d * n := by nlinarith
  have hm_eq : p + 4 * d + m = 4 * d * n * m := by
    calc p + 4 * d + m = (4 * d * n - 1) * m + m := by rw [hm]
      _ = (4 * d * n - 1 + 1) * m := by ring
      _ = 4 * d * n * m := by rw [Nat.sub_add_cancel hdn]
  have hm_mod : m % 4 = 3 := by
    have h4 : (p + 4 * d + m) % 4 = (4 * (d * n * m)) % 4 := by
      rw [show 4 * (d * n * m) = 4 * d * n * m by ring, hm_eq]
    omega
  set t := (m - 3) / 4
  have hm_val : m = 3 + 4 * t := by omega
  set k := p / 4
  have hp_eq : p = 4 * k + 1 := by omega
  have h4_eq : 4 * (k + 1 + t + d) = 4 * (d * n * (3 + 4 * t)) := by
    rw [hp_eq, hm_val] at hm_eq
    linarith
  have heq : k + 1 + t + d = d * n * (3 + 4 * t) :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) h4_eq
  have hdn_ge : d * (3 + 4 * t) ≤ d * n * (3 + 4 * t) := by
    have h1 : d ≤ d * n := Nat.le_mul_of_pos_right d hn_pos
    exact Nat.mul_le_mul_right (3 + 4 * t) h1
  have hstep1 : d * (4 * t + 2) ≤ k + 1 + t := by
    have h3 : d * (3 + 4 * t) = d * (4 * t + 2) + d := by ring
    omega
  have hstep2 : 2 * (k + 1 + t) ≤ (k + 1) * (4 * t + 2) := by
    nlinarith [Nat.zero_le k, Nat.zero_le t]
  have hmul : (2 * d) * (4 * t + 2) ≤ (k + 1) * (4 * t + 2) := by
    calc (2 * d) * (4 * t + 2) = 2 * (d * (4 * t + 2)) := by ring
      _ ≤ 2 * (k + 1 + t) := Nat.mul_le_mul_left 2 hstep1
      _ ≤ (k + 1) * (4 * t + 2) := hstep2
  have h2d : 2 * d ≤ k + 1 := Nat.le_of_mul_le_mul_right hmul (by omega : 0 < 4 * t + 2)
  have h8d : 8 * d ≤ p + 3 := by omega
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr (by linarith)

/-- Rational floor formulation of Proposition 1: for prime `p ≡ 1 [MOD 4]` and a Type A triple
`(d, u, v)` for `p`, `(d : ℤ) ≤ ⌊((p : ℚ) + 3) / 8⌋`. -/
theorem prop1_typeA_d_bound_floor {p d u v : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (h : IsTypeATriple p d u v) : (d : ℤ) ≤ ⌊((p : ℚ) + 3) / 8⌋ := by
  have hle : (d : ℤ) ≤ ((p + 3) / 8 : ℕ) := Int.ofNat_le.mpr (prop1_typeA_d_bound hp hp4 h)
  have hfl := nat_div_eq_floor_rat (p + 3) (by decide : 0 < 8)
  have hcast : ((p + 3 : ℕ) : ℚ) / ((8 : ℕ) : ℚ) = ((p : ℚ) + 3) / 8 := by push_cast; ring
  rw [hcast] at hfl
  exact hfl ▸ hle

/-- Attainment of the Type A bound `d = (p + 3) / 8 = (k + 1) / 2` for every odd `k` (`t = 0`,
`w = 2 ∣ k + 1`). -/
theorem prop1_typeA_d_bound_of_odd {k : ℕ} (hk : Odd k) :
    IsTypeATriple (4 * k + 1) ((k + 1) / 2) 2 (4 * k + 1) ∧
      (k + 1) / 2 = ((4 * k + 1) + 3) / 8 := by
  have hdvd2 : 2 ∣ k + 1 + 0 := by rcases hk with ⟨m, rfl⟩; exact ⟨m + 1, by ring⟩
  have htri := isTypeATriple_w_of_dvd_modEq (k := k) (t := 0) (w := 2)
    (by decide) hdvd2 ⟨1, rfl⟩
  have heq_u : ((2 + 1) / (3 + 4 * 0)) * (4 * k + 1) = 4 * k + 1 := by norm_num
  rw [add_zero, heq_u] at htri
  exact ⟨htri, by omega⟩

/-- Optimality of Proposition 1: every `p ≡ 5 [MOD 8]` (in particular every prime `p = 4 * k + 1`
with `k` odd) attains `d = (p + 3) / 8`, witnessed explicitly at the prime `p = 13` with
`d = 2`. -/
theorem prop1_bound_optimal :
    (∀ p : ℕ, p % 8 = 5 → IsTypeATriple p ((p + 3) / 8) 2 p) ∧
      (Nat.Prime 13 ∧ 13 % 4 = 1 ∧ IsTypeATriple 13 2 2 13 ∧ 2 = (13 + 3) / 8) := by
  refine ⟨fun p hp8 ↦ ?_, by norm_num, rfl, ?_, rfl⟩
  · set k := p / 4
    have hp_eq : 4 * k + 1 = p := by omega
    have hk_odd : Odd k := ⟨k / 2, by omega⟩
    obtain ⟨htri, hd_eq⟩ := prop1_typeA_d_bound_of_odd hk_odd
    rw [hp_eq] at htri hd_eq
    rwa [← hd_eq]
  · rw [isTypeATriple_iff_eq]
    decide

/-! ### 2. Proposition 2 and Remark 3: Upper Bound and Optimality for `t` -/

/-- **Proposition 2 (`arXiv:2404.01508`)**: for `k ≥ 1`, if `w` divides `k + 1 + t` and
`3 + 4 * t ∣ w + 1` (which automatically forces `0 < w`), then `t ≤ (k - 1) / 3` (i.e.
`t ≤ ⌊(k - 1) / 3⌋`). -/
theorem prop2_typeA_t_bound {k t w : ℕ} (hk : 1 ≤ k)
    (hdvd : w ∣ k + 1 + t) (hmod : 3 + 4 * t ∣ w + 1) :
    t ≤ (k - 1) / 3 := by
  have h1 : 3 + 4 * t ≤ w + 1 := Nat.le_of_dvd (Nat.succ_pos w) hmod
  have h2 : w ≤ k + 1 + t := Nat.le_of_dvd (by omega) hdvd
  have h3t : 3 * t ≤ k - 1 := by omega
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr (by linarith)

/-- Prime-specialized Type A formulation of Proposition 2: for prime `p = 4 * k + 1`, any
parameters `(t, w)` with `w ∣ k + 1 + t` and `3 + 4 * t ∣ w + 1` satisfy `t ≤ (k - 1) / 3`,
the rational floor inequality `(t : ℤ) ≤ ⌊((k : ℚ) - 1) / 3⌋`, and produce a Type A triple for
`4 * k + 1`. -/
theorem prop2_typeA_t_bound_of_prime {k t w : ℕ} (hp : (4 * k + 1).Prime)
    (hdvd : w ∣ k + 1 + t) (hmod : 3 + 4 * t ∣ w + 1) :
    t ≤ (k - 1) / 3 ∧ (t : ℤ) ≤ ⌊((k : ℚ) - 1) / 3⌋ ∧
      IsTypeATriple (4 * k + 1) ((k + 1 + t) / w) w (((w + 1) / (3 + 4 * t)) * (4 * k + 1)) := by
  have hk : 1 ≤ k := by have := hp.two_le; omega
  have hw : 0 < w := by
    have h1 : 3 + 4 * t ≤ w + 1 := Nat.le_of_dvd (Nat.succ_pos w) hmod
    omega
  have ht_le : t ≤ (k - 1) / 3 := prop2_typeA_t_bound hk hdvd hmod
  have hfl := nat_div_eq_floor_rat (k - 1) (by decide : 0 < 3)
  have hcast : ((k - 1 : ℕ) : ℚ) / ((3 : ℕ) : ℚ) = ((k : ℚ) - 1) / 3 := by
    rw [Nat.cast_sub hk]
    push_cast
    ring
  rw [hcast] at hfl
  have htle_z : (t : ℤ) ≤ ⌊((k : ℚ) - 1) / 3⌋ := hfl ▸ Int.ofNat_le.mpr ht_le
  exact ⟨ht_le, htle_z, isTypeATriple_w_of_dvd_modEq hw hdvd hmod⟩

/-- **Remark 3 (`arXiv:2404.01508`)**: the bound `t ≤ (k - 1) / 3` is attained for every `k ≥ 1`
with `k % 3 = 1` by taking `t = (k - 1) / 3` and `w = k + 1 + t`, witnessed explicitly at the
prime `p = 17` (`k = 4`, `t = 1`, `w = 6`). -/
theorem remark3_typeA_t_bound_optimal :
    (∀ k : ℕ, 1 ≤ k → k % 3 = 1 →
      ∃ t w : ℕ, 0 < w ∧ w ∣ k + 1 + t ∧ 3 + 4 * t ∣ w + 1 ∧ t = (k - 1) / 3 ∧
        IsTypeATriple (4 * k + 1) 1 w (4 * k + 1)) ∧
      (Nat.Prime (4 * 4 + 1) ∧ 4 % 3 = 1 ∧ (1 : ℕ) = (4 - 1) / 3 ∧
        6 ∣ 4 + 1 + 1 ∧ 3 + 4 * 1 ∣ 6 + 1 ∧ IsTypeATriple 17 1 6 17) := by
  refine ⟨fun k hk1 hk3 ↦ ?_, by norm_num, rfl, rfl, ⟨1, rfl⟩, ⟨1, rfl⟩, ?_⟩
  · set t := (k - 1) / 3
    have hk_eq : k = 3 * t + 1 := by omega
    set w := k + 1 + t
    have hw_pos : 0 < w := by omega
    have hw_mod : 3 + 4 * t ∣ w + 1 := by
      refine ⟨1, ?_⟩
      dsimp only [w]
      omega
    have htri := isTypeATriple_w_of_dvd_modEq hw_pos (dvd_refl w) hw_mod
    have hd_eq : (k + 1 + t) / w = 1 := Nat.div_self hw_pos
    have hn_eq : (w + 1) / (3 + 4 * t) = 1 := by
      have hw1 : w + 1 = 3 + 4 * t := by dsimp only [w]; omega
      rw [hw1, Nat.div_self (by omega)]
    rw [hd_eq, hn_eq, one_mul] at htri
    exact ⟨t, w, hw_pos, dvd_refl w, hw_mod, rfl, htri⟩
  · rw [isTypeATriple_iff_eq]
    decide

/-! ### 3. Proposition 3: Upper Bound, Optimality, and Even-Prime Sharpness for Type B `d` -/

/-- **Proposition 3 (`arXiv:2404.01508`)**: for every odd natural number `p` (in particular every
odd prime `p`), every Type B triple `(d, u, v)` for `p` satisfies `d ≤ (p + 3) / 8`
(i.e. `d ≤ ⌊(p + 3) / 8⌋`). -/
theorem prop3_typeB_d_bound {p d u v : ℕ} (hp : Odd p) (h : IsTypeBTriple p d u v) :
    d ≤ (p + 3) / 8 := by
  obtain ⟨_, hd, hu, hv, heq⟩ := isTypeBTriple_iff_eq.mp h
  have huv_ge2 : 2 ≤ u * v := by
    by_contra hlt
    have huv1 : u * v = 1 := by nlinarith
    have hu1 : u = 1 := Nat.eq_one_of_mul_eq_one_right huv1
    have hv1 : v = 1 := Nat.eq_one_of_mul_eq_one_left huv1
    rw [hu1, hv1] at heq
    rcases hp with ⟨m, rfl⟩
    omega
  have heq_z : 4 * (d : ℤ) * u * v = p + u + v := by exact_mod_cast heq
  have hsum_le : (u : ℤ) + v ≤ u * v + 1 := by
    nlinarith [(show ((u : ℤ) - 1) * ((v : ℤ) - 1) ≥ 0 by nlinarith)]
  have hprod_le : 8 * (d : ℤ) + u * v + 1 ≤ 4 * d * u * v + 3 := by
    have hnonneg : (4 * (d : ℤ) - 1) * ((u : ℤ) * v - 2) ≥ 0 := by nlinarith
    linarith
  have h8d_z : 8 * (d : ℤ) ≤ p + 3 := by linarith
  have h8d : 8 * d ≤ p + 3 := by exact_mod_cast h8d_z
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr (by linarith)

/-- Rational floor formulation of Proposition 3: for odd `p` and any Type B triple `(d, u, v)`
for `p`, `(d : ℤ) ≤ ⌊((p : ℚ) + 3) / 8⌋`. -/
theorem prop3_typeB_d_bound_floor {p d u v : ℕ} (hp : Odd p) (h : IsTypeBTriple p d u v) :
    (d : ℤ) ≤ ⌊((p : ℚ) + 3) / 8⌋ := by
  have hle : (d : ℤ) ≤ ((p + 3) / 8 : ℕ) := Int.ofNat_le.mpr (prop3_typeB_d_bound hp h)
  have hfl := nat_div_eq_floor_rat (p + 3) (by decide : 0 < 8)
  have hcast : ((p + 3 : ℕ) : ℚ) / ((8 : ℕ) : ℚ) = ((p : ℚ) + 3) / 8 := by push_cast; ring
  rw [hcast] at hfl
  exact hfl ▸ hle

/-- Optimality of Proposition 3: every `p ≡ 5 [MOD 8]` attains `d = (p + 3) / 8` via
`(u, v) = (1, 2)`, witnessed explicitly at the odd primes `p = 5` (`d = 1`) and `p = 13`
(`d = 2`). -/
theorem prop3_bound_optimal :
    (∀ p : ℕ, p % 8 = 5 → IsTypeBTriple p ((p + 3) / 8) 1 2) ∧
      (Nat.Prime 5 ∧ Odd 5 ∧ IsTypeBTriple 5 1 1 2 ∧ 1 = (5 + 3) / 8) ∧
      (Nat.Prime 13 ∧ Odd 13 ∧ IsTypeBTriple 13 2 1 2 ∧ 2 = (13 + 3) / 8) := by
  refine ⟨fun p hp8 ↦ ?_, ⟨by norm_num, by decide, ?_, rfl⟩,
    ⟨by norm_num, by decide, ?_, rfl⟩⟩
  · refine isTypeBTriple_iff_eq.mpr ⟨by omega, by omega, Nat.one_pos, by decide, ?_⟩
    omega
  · rw [isTypeBTriple_iff_eq]; decide
  · rw [isTypeBTriple_iff_eq]; decide

/-- Sharpness of the oddness hypothesis in Proposition 3: the even prime `p = 2` admits the
Type B triple `(d, u, v) = (1, 1, 1)` (`4 / 2 = 1 / 1 + 1 / 2 + 1 / 2`) with
`d = 1 > (2 + 3) / 8 = 0`. -/
theorem prop3_even_prime_sharpness :
    Nat.Prime 2 ∧ IsTypeBTriple 2 1 1 1 ∧ (2 + 3) / 8 = 0 ∧ (2 + 3) / 8 < 1 := by
  refine ⟨Nat.prime_two, ?_, rfl, by decide⟩
  rw [isTypeBTriple_iff_eq]
  decide

/-! ### 4. Proposition 4: Maximal Divisor-Pair Sum, Type B `t` Bound, and Discrepancies -/

/-- For every `n > 0`, any pair `(a, b)` satisfying `a * b ∣ n` satisfies `a + b ≤ n + 1`. -/
theorem max_sum_of_mul_dvd {a b n : ℕ} (hn : 0 < n) (hdvd : a * b ∣ n) : a + b ≤ n + 1 := by
  have hab_ne : a * b ≠ 0 := fun h0 ↦ by
    rw [h0, zero_dvd_iff] at hdvd
    omega
  have ha : 1 ≤ a := Nat.pos_of_mul_pos_right (Nat.pos_of_ne_zero hab_ne)
  have hb : 1 ≤ b := Nat.pos_of_mul_pos_left (Nat.pos_of_ne_zero hab_ne)
  have hab_le : a * b ≤ n := Nat.le_of_dvd hn hdvd
  nlinarith

/-- Exact maximum characterization: for every `n > 0`, the maximum of `a + b` over positive
integers `a, b` with `a * b ∣ n` is `n + 1`, attained at `a = 1`, `b = n`. -/
theorem max_sum_of_mul_dvd_isGreatest {n : ℕ} (hn : 0 < n) :
    IsGreatest {s : ℕ | ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a * b ∣ n ∧ a + b = s} (n + 1) :=
  ⟨⟨1, n, Nat.one_pos, hn, ⟨1, by ring⟩, by omega⟩,
    by rintro s ⟨a, b, -, -, hdvd, rfl⟩; exact max_sum_of_mul_dvd hn hdvd⟩

/-- **Proposition 4 (product-divisibility form, `arXiv:2404.01508`)**: for `k > 0`, any `(a, b)`
satisfying `a * b ∣ k + 1 + t` (forcing `0 < a, 0 < b`) and `a + b = 3 + 4 * t` satisfies
`t ≤ (k - 1) / 3`. -/
theorem prop4_typeB_t_bound_of_mul_dvd {k t a b : ℕ} (hk : 0 < k)
    (hdvd : a * b ∣ k + 1 + t) (hab : a + b = 3 + 4 * t) : t ≤ (k - 1) / 3 := by
  have hmax := max_sum_of_mul_dvd (by omega : 0 < k + 1 + t) hdvd
  have h3t : 3 * t ≤ k - 1 := by omega
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr (by linarith)

/-- **Proposition 4 (prime form, `arXiv:2404.01508`)**: when `4 * k + 1` is prime, any divisors
`a ∣ k + 1 + t` and `b ∣ k + 1 + t` satisfying `a + b = 3 + 4 * t` are coprime (and positive),
hence `a * b ∣ k + 1 + t` and `t ≤ (k - 1) / 3`. -/
theorem prop4_typeB_t_bound_of_prime {k t a b : ℕ} (hp : (4 * k + 1).Prime)
    (ha : a ∣ k + 1 + t) (hb : b ∣ k + 1 + t) (hab : a + b = 3 + 4 * t) :
    t ≤ (k - 1) / 3 := by
  have hk : 0 < k := by have := hp.two_le; omega
  have hcop : a.Coprime b := coprime_of_dvd_add_of_four_mul_add_one_prime hp ha hb hab
  exact prop4_typeB_t_bound_of_mul_dvd hk (hcop.mul_dvd_of_dvd_of_dvd ha hb) hab

/-- Optimality of Proposition 4: for every `k ≥ 1` with `k % 3 = 1`, taking `t = (k - 1) / 3`,
`a = 1`, `b = k + 1 + t` attains `t = (k - 1) / 3` with `a * b ∣ k + 1 + t`, `a + b = 3 + 4 * t`,
and yields a Type B triple for `4 * k + 1`; witnessed at the prime `p = 17` (`k = 4`, `t = 1`). -/
theorem prop4_typeB_t_bound_optimal :
    (∀ k : ℕ, 1 ≤ k → k % 3 = 1 →
      ∃ t a b : ℕ, 0 < a ∧ 0 < b ∧ a * b ∣ k + 1 + t ∧ a + b = 3 + 4 * t ∧
        t = (k - 1) / 3 ∧ IsTypeBTriple (4 * k + 1) 1 a b) ∧
      (Nat.Prime (4 * 4 + 1) ∧ 4 % 3 = 1 ∧ (1 : ℕ) = (4 - 1) / 3 ∧
        1 * 6 ∣ 4 + 1 + 1 ∧ 1 + 6 = 3 + 4 * 1 ∧ IsTypeBTriple 17 1 1 6) := by
  refine ⟨fun k hk1 hk3 ↦ ?_, by norm_num, rfl, rfl, ⟨1, rfl⟩, rfl, ?_⟩
  · set t := (k - 1) / 3
    have hk_eq : k = 3 * t + 1 := by omega
    refine ⟨t, 1, k + 1 + t, Nat.one_pos, by omega, ⟨1, by ring⟩, by omega, rfl, ?_⟩
    refine isTypeBTriple_iff_eq.mpr ⟨by omega, Nat.one_pos, Nat.one_pos, by omega, ?_⟩
    omega
  · rw [isTypeBTriple_iff_eq]
    decide

/-- Counterexamples documenting the two wording discrepancies in Proposition 4:
1. Dropping primality of `4 * k + 1` while keeping individual divisibility `a ∣ k + 1 + t` and
   `b ∣ k + 1 + t` falsifies `t ≤ (k - 1) / 3`, witnessed by the odd composite `4 * 6 + 1 = 25`
   with `t = 3`, `a = 5`, `b = 10` (`5 ∣ 10`, `10 ∣ 10`, `5 + 10 = 3 + 4 * 3`, `5 * 10 ∤ 10`, yet
   `1 = (6 - 1) / 3 < 3`).
2. Replacing `p = 4 * k + 1` prime by `k = 0` (`4 * 0 + 1 = 1` not prime) makes
   `⌊((0 : ℚ) - 1) / 3⌋ < 0` with no `(t, a, b)` witnesses, while odd primes `p ≡ 3 [MOD 4]` such
   as `p = 3` allowed by Proposition 3 are not of the form `4 * k + 1`. -/
theorem prop4_counterexamples :
    (¬ ∀ k t a b : ℕ, Odd (4 * k + 1) → 0 < k → 0 < a → 0 < b →
        a ∣ k + 1 + t → b ∣ k + 1 + t → a + b = 3 + 4 * t → t ≤ (k - 1) / 3) ∧
      (Odd (4 * 6 + 1) ∧ ¬ Nat.Prime (4 * 6 + 1) ∧
        5 ∣ 6 + 1 + 3 ∧ 10 ∣ 6 + 1 + 3 ∧ 5 + 10 = 3 + 4 * 3 ∧
        ¬ (5 * 10 ∣ 6 + 1 + 3) ∧ (6 - 1) / 3 < 3) ∧
      (¬ Nat.Prime (4 * 0 + 1) ∧ ⌊((0 : ℚ) - 1) / 3⌋ < 0 ∧
        (¬ ∃ t a b : ℕ, 0 < a ∧ 0 < b ∧ a ∣ 0 + 1 + t ∧ b ∣ 0 + 1 + t ∧
          a + b = 3 + 4 * t) ∧
        (Nat.Prime 3 ∧ Odd 3 ∧ 3 % 4 ≠ 1)) := by
  refine ⟨fun h ↦ ?_, ⟨by decide, by norm_num, ⟨2, rfl⟩, ⟨1, rfl⟩, rfl, by decide, by decide⟩,
    ⟨by norm_num, by norm_num, ?_, ⟨by norm_num, by decide, by decide⟩⟩⟩
  · have hle := h 6 3 5 10 (by decide) (by decide) (by decide) (by decide)
      ⟨2, rfl⟩ ⟨1, rfl⟩ rfl
    omega
  · rintro ⟨t, a, b, -, -, ha, hb, hab⟩
    have ha_le : a ≤ 1 + t := Nat.le_of_dvd (by omega) ha
    have hb_le : b ≤ 1 + t := Nat.le_of_dvd (by omega) hb
    omega

end Papers.arxiv_2404_01508
