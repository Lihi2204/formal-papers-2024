module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lara Du, "$2$-superirreducibility of
   univariate polynomials over $\mathbb{Q}$ and $\mathbb{Z}$", arXiv:2409.16206 (v2),
   https://arxiv.org/abs/2409.16206. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.NumberTheory.FLT.Four
import Mathlib.Tactic

/-!
# Diophantine Descents for Quartic Equations $X^4 + d Y^4 = Z^2$

This module formalizes the Fermat infinite-descent Diophantine results used in Section 5 of
Lara Du, *$2$-Superirreducibility of univariate polynomials over $\mathbb{Q}$ and $\mathbb{Z}$*
(`arXiv:2409.16206`, `v7`).

## Main declarations

* `Papers.arxiv_2409_16206.rat_quartic_eq_sq_to_coprime_nat`: denominator clearing and GCD
  reduction from non-zero rational solutions of $x^4 + d y^4 = z^2$ to positive coprime
  natural-number solutions.
* `Papers.arxiv_2409_16206.no_nontrivial_rat_sol_X4_add_Y4_eq_Z2`: non-existence of non-trivial
  rational solutions to $X^4 + Y^4 = Z^2$ (via Fermat's $n = 4$ descent).
* `Papers.arxiv_2409_16206.no_nontrivial_rat_sol_X4_add_2Y4_eq_Z2`: Fermat infinite descent
  showing $X^4 + 2 Y^4 = Z^2$ has no non-trivial rational solutions.
* `Papers.arxiv_2409_16206.no_nontrivial_rat_sol_X4_add_pY4_eq_Z2`: Mordell's descent for
  $X^4 + p Y^4 = Z^2$ with prime $p \equiv 7, 11 \pmod{16}$.
* `Papers.arxiv_2409_16206.no_nontrivial_rat_sol_X4_add_2pY4_eq_Z2`: Mordell's descent for
  $X^4 + 2 p Y^4 = Z^2$ with prime $p \equiv 3, 5 \pmod{8}$.
* `Papers.arxiv_2409_16206.no_nontrivial_rat_sol_X4_add_4pY4_and_sub_pY4_eq_Z2`: Mordell's
  coupled descent for $X^4 + 4 p Y^4 = Z^2$ and $X^4 - p Y^4 = Z^2$ with prime
  $p \equiv 3, 11, 13 \pmod{16}$.

## Source correspondence

Source file: `Superirreducibility_over_Z,_Q_v7.tex`

* Section 5, Lemma 5.3: `no_nontrivial_rat_sol_X4_add_Y4_eq_Z2`.
* Section 5, Lemma 5.4: `no_nontrivial_rat_sol_X4_add_2Y4_eq_Z2`.
* Section 5, Proof of Theorem 1.3(b)(i)–(iii) (citing Mordell, *Diophantine Equations*, p. 23):
  1. `no_nontrivial_rat_sol_X4_add_pY4_eq_Z2` ($d = p$, $p \equiv 7, 11 \pmod{16}$),
  2. `no_nontrivial_rat_sol_X4_add_2pY4_eq_Z2` ($d = 2p$, $p \equiv \pm 3 \pmod{8}$),
  3. `no_nontrivial_rat_sol_X4_add_4pY4_and_sub_pY4_eq_Z2` ($d = 4p$ and $d = -p$,
     $p \equiv \pm 3, -5 \pmod{16}$).

## Formalization Notes

None. All Diophantine descent statements formalized in this module hold as stated under standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2409_16206

/-! ### Rational Denominator Clearing -/

private lemma rat_quartic_eq_sq_to_coprime_nat_core (d : ℤ) {x y z : ℚ}
    (hx : x ≠ 0) (hy : y ≠ 0) (h : x ^ 4 + (d : ℚ) * y ^ 4 = z ^ 2) :
    ∃ X Y Z : ℕ, 0 < X ∧ 0 < Y ∧ (z ≠ 0 → 0 < Z) ∧ Nat.Coprime X Y ∧
      (X : ℤ) ^ 4 + d * (Y : ℤ) ^ 4 = (Z : ℤ) ^ 2 := by
  have hxden : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_ne_zero
  have hyden : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_ne_zero
  have hzden : (z.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z.den_ne_zero
  have hrat : ((x.num : ℚ) / x.den) ^ 4 + (d : ℚ) * ((y.num : ℚ) / y.den) ^ 4 =
      ((z.num : ℚ) / z.den) ^ 2 := by
    simpa only [Rat.num_div_den] using h
  field_simp at hrat
  set x₀ : ℤ := x.num * y.den * z.den
  set y₀ : ℤ := y.num * x.den * z.den
  set z₀ : ℤ := z.num * (x.den : ℤ) ^ 2 * (y.den : ℤ) ^ 2 * z.den
  have hq0 : (x₀ : ℚ) ^ 4 + (d : ℚ) * (y₀ : ℚ) ^ 4 = (z₀ : ℚ) ^ 2 := by
    push_cast [x₀, y₀, z₀]
    linear_combination (z.den : ℚ) ^ 2 * hrat
  have hint : x₀ ^ 4 + d * y₀ ^ 4 = z₀ ^ 2 := by exact_mod_cast hq0
  have hx₀ : x₀ ≠ 0 := mul_ne_zero (mul_ne_zero (Rat.num_ne_zero.mpr hx)
    (Int.natCast_ne_zero.mpr y.den_ne_zero)) (Int.natCast_ne_zero.mpr z.den_ne_zero)
  have hy₀ : y₀ ≠ 0 := mul_ne_zero (mul_ne_zero (Rat.num_ne_zero.mpr hy)
    (Int.natCast_ne_zero.mpr x.den_ne_zero)) (Int.natCast_ne_zero.mpr z.den_ne_zero)
  set X₀ : ℕ := x₀.natAbs
  set Y₀ : ℕ := y₀.natAbs
  set Z₀ : ℕ := z₀.natAbs
  have hX₀ : 0 < X₀ := Int.natAbs_pos.mpr hx₀
  have hY₀ : 0 < Y₀ := Int.natAbs_pos.mpr hy₀
  have hnat_int : (X₀ : ℤ) ^ 4 + d * (Y₀ : ℤ) ^ 4 = (Z₀ : ℤ) ^ 2 := by
    have hx4 : (X₀ : ℤ) ^ 4 = x₀ ^ 4 := by
      calc (X₀ : ℤ) ^ 4 = ((X₀ : ℤ) ^ 2) ^ 2 := by ring
        _ = (x₀ ^ 2) ^ 2 := by rw [Int.natAbs_sq]
        _ = x₀ ^ 4 := by ring
    have hy4 : (Y₀ : ℤ) ^ 4 = y₀ ^ 4 := by
      calc (Y₀ : ℤ) ^ 4 = ((Y₀ : ℤ) ^ 2) ^ 2 := by ring
        _ = (y₀ ^ 2) ^ 2 := by rw [Int.natAbs_sq]
        _ = y₀ ^ 4 := by ring
    have hz2 : (Z₀ : ℤ) ^ 2 = z₀ ^ 2 := Int.natAbs_sq z₀
    rw [hx4, hy4, hz2, hint]
  set g : ℕ := Nat.gcd X₀ Y₀
  have hg : 0 < g := Nat.gcd_pos_of_pos_left Y₀ hX₀
  set X : ℕ := X₀ / g
  set Y : ℕ := Y₀ / g
  have hXeq : g * X = X₀ := Nat.mul_div_cancel' (Nat.gcd_dvd_left X₀ Y₀)
  have hYeq : g * Y = Y₀ := Nat.mul_div_cancel' (Nat.gcd_dvd_right X₀ Y₀)
  have hcop : Nat.Coprime X Y := Nat.coprime_div_gcd_div_gcd hg
  have hg4_int : (g : ℤ) ^ 4 * ((X : ℤ) ^ 4 + d * (Y : ℤ) ^ 4) = (Z₀ : ℤ) ^ 2 := by
    have h1 : (X₀ : ℤ) = (g : ℤ) * (X : ℤ) := by exact_mod_cast hXeq.symm
    have h2 : (Y₀ : ℤ) = (g : ℤ) * (Y : ℤ) := by exact_mod_cast hYeq.symm
    rw [h1, h2] at hnat_int
    linear_combination hnat_int
  have hg2_dvd : g ^ 2 ∣ Z₀ := by
    rw [← Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0), ← Int.ofNat_dvd]
    refine ⟨(X : ℤ) ^ 4 + d * (Y : ℤ) ^ 4, ?_⟩
    push_cast
    linear_combination hg4_int.symm
  set Z : ℕ := Z₀ / g ^ 2
  have hZeq : g ^ 2 * Z = Z₀ := Nat.mul_div_cancel' hg2_dvd
  have hZ_int : (X : ℤ) ^ 4 + d * (Y : ℤ) ^ 4 = (Z : ℤ) ^ 2 := by
    have hg_ne : (g : ℤ) ^ 4 ≠ 0 := pow_ne_zero 4 (Int.natCast_ne_zero.mpr hg.ne')
    apply mul_left_cancel₀ hg_ne
    have h3 : (Z₀ : ℤ) = (g : ℤ) ^ 2 * (Z : ℤ) := by exact_mod_cast hZeq.symm
    rw [hg4_int, h3]
    ring
  have hX_pos : 0 < X := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hXeq
    exact hX₀.ne' hXeq.symm
  have hY_pos : 0 < Y := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hYeq
    exact hY₀.ne' hYeq.symm
  refine ⟨X, Y, Z, hX_pos, hY_pos, ?_, hcop, hZ_int⟩
  intro hz
  have hz₀ : z₀ ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (Rat.num_ne_zero.mpr hz)
    (pow_ne_zero 2 (Int.natCast_ne_zero.mpr x.den_ne_zero)))
    (pow_ne_zero 2 (Int.natCast_ne_zero.mpr y.den_ne_zero)))
    (Int.natCast_ne_zero.mpr z.den_ne_zero)
  have hZ₀ : 0 < Z₀ := Int.natAbs_pos.mpr hz₀
  exact Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hZeq
    exact hZ₀.ne' hZeq.symm

/-- Clears denominators and applies GCD reduction to obtain positive coprime natural numbers
`X, Y` and a positive natural number `Z` satisfying `(X : ℤ) ^ 4 + d * (Y : ℤ) ^ 4 = (Z : ℤ) ^ 2`
from a non-zero rational solution `(x, y, z)` to `x ^ 4 + (d : ℚ) * y ^ 4 = z ^ 2`. -/
theorem rat_quartic_eq_sq_to_coprime_nat (d : ℤ) {x y z : ℚ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : x ^ 4 + (d : ℚ) * y ^ 4 = z ^ 2) :
    ∃ X Y Z : ℕ, 0 < X ∧ 0 < Y ∧ 0 < Z ∧ Nat.Coprime X Y ∧
      (X : ℤ) ^ 4 + d * (Y : ℤ) ^ 4 = (Z : ℤ) ^ 2 := by
  obtain ⟨X, Y, Z, hX, hY, hZ, hcop, heq⟩ := rat_quartic_eq_sq_to_coprime_nat_core d hx hy h
  exact ⟨X, Y, Z, hX, hY, hZ hz, hcop, heq⟩

private lemma rat_quartic_pos_to_coprime_nat {d : ℕ} (hd : 0 < d) {x y z : ℚ}
    (hx : x ≠ 0) (hy : y ≠ 0) (h : x ^ 4 + (d : ℚ) * y ^ 4 = z ^ 2) :
    ∃ X Y Z : ℕ, 0 < X ∧ 0 < Y ∧ 0 < Z ∧ Nat.Coprime X Y ∧
      X ^ 4 + d * Y ^ 4 = Z ^ 2 := by
  have hz : z ≠ 0 := by
    intro hz0
    rw [hz0, zero_pow (by decide : 2 ≠ 0)] at h
    have hx4 : 0 < x ^ 4 := by positivity
    have hy4 : 0 ≤ (d : ℚ) * y ^ 4 := by positivity
    linarith
  have h' : x ^ 4 + ((d : ℤ) : ℚ) * y ^ 4 = z ^ 2 := by simpa using h
  obtain ⟨X, Y, Z, hX, hY, hZ, hcop, heq⟩ :=
    rat_quartic_eq_sq_to_coprime_nat (d : ℤ) hx hy hz h'
  exact ⟨X, Y, Z, hX, hY, hZ, hcop, by exact_mod_cast heq⟩

/-! ### Modular Arithmetic Helpers -/

private lemma even_mul_succ (k : ℕ) : ∃ m : ℕ, k * (k + 1) = 2 * m := by
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact ⟨j * (j + j + 1), by ring⟩
  · exact ⟨(2 * j + 1) * (j + 1), by ring⟩

private lemma odd_sq_mod_eight {a : ℕ} (ha : a % 2 = 1) : a ^ 2 % 8 = 1 := by
  obtain ⟨m, hm⟩ := even_mul_succ (a / 2)
  have ha_eq : a = 2 * (a / 2) + 1 := by omega
  have hsq : a ^ 2 = 8 * m + 1 := by
    calc a ^ 2 = (2 * (a / 2) + 1) ^ 2 := by rw [← ha_eq]
      _ = 4 * (a / 2 * (a / 2 + 1)) + 1 := by ring
      _ = 8 * m + 1 := by rw [hm]; ring
  omega

private lemma odd_pow_four_mod_sixteen {a : ℕ} (ha : a % 2 = 1) : a ^ 4 % 16 = 1 := by
  have h8 := odd_sq_mod_eight ha
  have hsq : a ^ 2 = 8 * (a ^ 2 / 8) + 1 := by omega
  have hp4 : a ^ 4 = 16 * (4 * (a ^ 2 / 8) ^ 2 + a ^ 2 / 8) + 1 := by
    calc a ^ 4 = (a ^ 2) ^ 2 := by ring
      _ = (8 * (a ^ 2 / 8) + 1) ^ 2 := by rw [← hsq]
      _ = 16 * (4 * (a ^ 2 / 8) ^ 2 + a ^ 2 / 8) + 1 := by ring
  omega

private lemma even_pow_four_mod_sixteen {a : ℕ} (ha : a % 2 = 0) : a ^ 4 % 16 = 0 := by
  have ha_eq : a = 2 * (a / 2) := by omega
  have hp4 : a ^ 4 = 16 * (a / 2) ^ 4 := by
    calc a ^ 4 = (2 * (a / 2)) ^ 4 := by rw [← ha_eq]
      _ = 16 * (a / 2) ^ 4 := by ring
  omega

private lemma even_sq_mod_four {a : ℕ} (ha : a % 2 = 0) : a ^ 2 % 4 = 0 := by
  have ha_eq : a = 2 * (a / 2) := by omega
  have hsq : a ^ 2 = 4 * (a / 2) ^ 2 := by
    calc a ^ 2 = (2 * (a / 2)) ^ 2 := by rw [← ha_eq]
      _ = 4 * (a / 2) ^ 2 := by ring
  omega

private lemma odd_sq_mod_four {a : ℕ} (ha : a % 2 = 1) : a ^ 2 % 4 = 1 := by
  have := odd_sq_mod_eight ha
  omega

private lemma odd_pow_four_eq {a : ℕ} (ha : a % 2 = 1) : ∃ k : ℕ, a ^ 4 = 16 * k + 1 :=
  ⟨a ^ 4 / 16, by have := odd_pow_four_mod_sixteen ha; omega⟩

private lemma even_pow_four_eq {a : ℕ} (ha : a % 2 = 0) : ∃ k : ℕ, a ^ 4 = 16 * k :=
  ⟨a ^ 4 / 16, by have := even_pow_four_mod_sixteen ha; omega⟩

private lemma odd_sq_eq {a : ℕ} (ha : a % 2 = 1) : ∃ k : ℕ, a ^ 2 = 8 * k + 1 :=
  ⟨a ^ 2 / 8, by have := odd_sq_mod_eight ha; omega⟩

private lemma even_sq_eq {a : ℕ} (ha : a % 2 = 0) : ∃ k : ℕ, a ^ 2 = 4 * k :=
  ⟨a ^ 2 / 4, by have := even_sq_mod_four ha; omega⟩

private lemma sq_mod_sixteen (a : ℕ) :
    a ^ 2 % 16 = 0 ∨ a ^ 2 % 16 = 1 ∨ a ^ 2 % 16 = 4 ∨ a ^ 2 % 16 = 9 := by
  set k := a / 8
  set r := a % 8
  have ha_eq : a = 8 * k + r := by omega
  have hr : r < 8 := Nat.mod_lt a (by decide)
  have hsq : a ^ 2 = 16 * (4 * k ^ 2 + k * r) + r ^ 2 := by
    calc a ^ 2 = (8 * k + r) ^ 2 := by rw [← ha_eq]
      _ = 16 * (4 * k ^ 2 + k * r) + r ^ 2 := by ring
  have hmod : a ^ 2 % 16 = r ^ 2 % 16 := by omega
  rw [hmod]
  interval_cases r <;> decide

private lemma mul_odd_pow_four_mod_sixteen {p u : ℕ} (hu : u % 2 = 1) :
    (p * u ^ 4) % 16 = p % 16 := by
  have hu16 := odd_pow_four_mod_sixteen hu
  have hu_eq := Nat.div_add_mod (u ^ 4) 16
  have hmul : p * u ^ 4 = 16 * (p * (u ^ 4 / 16)) + p := by
    calc p * u ^ 4 = p * (16 * (u ^ 4 / 16) + u ^ 4 % 16) := by rw [hu_eq]
      _ = p * (16 * (u ^ 4 / 16) + 1) := by rw [hu16]
      _ = 16 * (p * (u ^ 4 / 16)) + p := by ring
  omega

private lemma mul_odd_pow_four_mod_eight {p u : ℕ} (hu : u % 2 = 1) :
    (p * u ^ 4) % 8 = p % 8 := by
  have := mul_odd_pow_four_mod_sixteen (p := p) hu
  omega

private lemma odd_sq_add_odd_pow_four_ne_four_mul {a b k : ℕ}
    (h : a ^ 2 + b ^ 4 = 4 * k) (ha : a % 2 = 1) (hb : b % 2 = 1) : False := by
  have ha8 := odd_sq_mod_eight ha
  have hb16 := odd_pow_four_mod_sixteen hb
  omega

private lemma four_mul_sq_add_odd_pow_four_ne_prime_mul_pow_four {m v p u : ℕ}
    (h : (2 * m) ^ 2 + v ^ 4 = p * u ^ 4)
    (hv : v % 2 = 1) (hu : u % 2 = 1) (hp : p % 16 = 3 ∨ p % 16 = 11 ∨ p % 16 = 13) : False := by
  have hv16 := odd_pow_four_mod_sixteen hv
  have hpu := mul_odd_pow_four_mod_sixteen (p := p) hu
  have h4m : (2 * m) ^ 2 = 4 * m ^ 2 := by ring
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · have hm4 := even_sq_mod_four hm
    omega
  · have hm4 := odd_sq_mod_four hm
    omega

private lemma two_mul_sq_ne_prime_pow_four_add_pow_four {X p u v : ℕ}
    (h : 2 * X ^ 2 = p * u ^ 4 + v ^ 4)
    (hX : X % 2 = 1) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (hp : p % 16 = 3 ∨ p % 16 = 11 ∨ p % 16 = 13) : False := by
  have hX8 := odd_sq_mod_eight hX
  have hv16 := odd_pow_four_mod_sixteen hv
  have hpu := mul_odd_pow_four_mod_sixteen (p := p) hu
  omega

private lemma odd_sq_add_eight_pow_four_ne_prime_mul_pow_four {a b p c : ℕ}
    (h : a ^ 2 + 8 * b ^ 4 = p * c ^ 4)
    (ha : a % 2 = 1) (hc : c % 2 = 1) (hp : p % 8 = 3 ∨ p % 8 = 5) : False := by
  have ha8 := odd_sq_mod_eight ha
  have hpc := mul_odd_pow_four_mod_eight (p := p) hc
  omega

private lemma odd_sq_add_prime_mul_pow_four_ne_eight_pow_four {a b p c : ℕ}
    (h : a ^ 2 + p * c ^ 4 = 8 * b ^ 4)
    (ha : a % 2 = 1) (hc : c % 2 = 1) (hp : p % 8 = 3 ∨ p % 8 = 5) : False := by
  have ha8 := odd_sq_mod_eight ha
  have hpc := mul_odd_pow_four_mod_eight (p := p) hc
  omega

private lemma four_mul_sq_ne_prime_pow_four_add_pow_four {n p u v : ℕ}
    (h : 4 * n ^ 2 = p * u ^ 4 + v ^ 4)
    (hu : u % 2 = 1) (hv : v % 2 = 1) (hp : p % 16 = 7 ∨ p % 16 = 11) : False := by
  have hv16 := odd_pow_four_mod_sixteen hv
  have hpu := mul_odd_pow_four_mod_sixteen (p := p) hu
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · have hn4 := even_sq_mod_four hn
    omega
  · have hn4 := odd_sq_mod_four hn
    omega

private lemma odd_sq_ne_prime_pow_four_add_two_pow_four {n p v u : ℕ}
    (h : n ^ 2 = p * v ^ 4 + 2 * u ^ 4)
    (hn : n % 2 = 1) (hv : v % 2 = 1) (hp : p % 8 = 3 ∨ p % 8 = 5) : False := by
  have hn8 := odd_sq_mod_eight hn
  have hpv := mul_odd_pow_four_mod_eight (p := p) hv
  rcases Nat.mod_two_eq_zero_or_one u with hu | hu
  · have hu8 : u ^ 4 % 8 = 0 := by have := even_pow_four_mod_sixteen hu; omega
    omega
  · have hu8 : u ^ 4 % 8 = 1 := by have := odd_pow_four_mod_sixteen hu; omega
    omega

/-! ### Coprimality and Factorization Helpers -/

private lemma odd_of_coprime_even {A B : ℕ} (hcop : Nat.Coprime A B) (hA : 2 ∣ A) :
    B % 2 = 1 := by
  by_contra hB
  have hB2 : 2 ∣ B := by omega
  have hd : 2 ∣ Nat.gcd A B := Nat.dvd_gcd hA hB2
  rw [hcop] at hd
  omega

private lemma odd_of_pow_four_dvd_odd {u A : ℕ} (hA : A % 2 = 1) (hu : u ^ 4 ∣ A) :
    u % 2 = 1 := by
  by_contra hu0
  have h2u : 2 ∣ u := by omega
  have h2A : 2 ∣ A := dvd_trans (dvd_pow h2u (by decide : 4 ≠ 0)) hu
  omega

private lemma mul_odd_pow_four_eq {p u : ℕ} (hu : u % 2 = 1) :
    ∃ k : ℕ, p * u ^ 4 = 16 * k + p := by
  obtain ⟨ku, hku⟩ := odd_pow_four_eq hu
  exact ⟨p * ku, by rw [hku]; ring⟩

private lemma k_mul_odd_pow_four_eq {K u : ℕ} (hu : u % 2 = 1) :
    ∃ k : ℕ, K * u ^ 4 = 8 * k + K := by
  obtain ⟨ku, hku⟩ := odd_pow_four_eq hu
  exact ⟨2 * K * ku, by rw [hku]; ring⟩

private lemma four_mul_odd_pow_four_eq {p u : ℕ} (hu : u % 2 = 1) :
    ∃ k : ℕ, 4 * p * u ^ 4 = 16 * k + 4 * p := by
  obtain ⟨ku, hku⟩ := odd_pow_four_eq hu
  exact ⟨4 * p * ku, by rw [hku]; ring⟩

private lemma odd_of_pow_four_coprime_even {A n : ℕ}
    (hcop : Nat.Coprime A (n ^ 4)) (hA : 2 ∣ A) : n % 2 = 1 :=
  odd_of_pow_four_dvd_odd (odd_of_coprime_even hcop hA) ⟨1, by ring⟩

private lemma odd_of_odd_pow_four_add_even {X K Z : ℕ}
    (heq : X ^ 4 + K = Z ^ 2) (hX1 : X % 2 = 1) (hK0 : K % 2 = 0) : Z % 2 = 1 := by
  by_contra hZ0
  obtain ⟨kz, hkz⟩ := even_sq_eq (a := Z) (by omega)
  obtain ⟨kx, hkx⟩ := odd_pow_four_eq hX1
  rw [hkx, hkz] at heq
  omega

private lemma odd_of_even_add_odd_sq {X K Z : ℕ}
    (heq : X ^ 4 = K + Z ^ 2) (hX1 : X % 2 = 1) (hK0 : K % 2 = 0) : Z % 2 = 1 := by
  by_contra hZ0
  obtain ⟨kz, hkz⟩ := even_sq_eq (a := Z) (by omega)
  obtain ⟨kx, hkx⟩ := odd_pow_four_eq hX1
  rw [hkx, hkz] at heq
  omega

private lemma even_of_odd_pow_four_add_k_mul_eq_odd_sq {X K Y Z : ℕ}
    (heq : X ^ 4 + K * Y ^ 4 = Z ^ 2) (hX1 : X % 2 = 1) (hK : K % 4 = 2)
    (hZ1 : Z % 2 = 1) : Y % 2 = 0 := by
  by_contra hY1
  obtain ⟨kx, hkx⟩ := odd_pow_four_eq hX1
  obtain ⟨kz, hkz⟩ := odd_sq_eq hZ1
  obtain ⟨kc, hkc⟩ := k_mul_odd_pow_four_eq (K := K) (u := Y) (by omega)
  rw [hkx, hkz, hkc] at heq
  omega

private lemma not_even_pow_four_add_k_mul_odd_eq_sq {X K Y Z : ℕ}
    (heq : X ^ 4 + K * Y ^ 4 = Z ^ 2) (hX0 : X % 2 = 0) (hK : K % 4 = 2)
    (hY1 : Y % 2 = 1) : False := by
  obtain ⟨kx, hkx⟩ := even_pow_four_eq hX0
  obtain ⟨kc, hkc⟩ := k_mul_odd_pow_four_eq (K := K) hY1
  rcases Nat.mod_two_eq_zero_or_one Z with hZ0 | hZ1
  · obtain ⟨kz, hkz⟩ := even_sq_eq hZ0
    rw [hkx, hkc, hkz] at heq
    omega
  · obtain ⟨kz, hkz⟩ := odd_sq_eq hZ1
    rw [hkx, hkc, hkz] at heq
    omega

private lemma not_even_pow_four_eq_odd_pow_four_add_sq {X p Y Z : ℕ}
    (heq : X ^ 4 = p * Y ^ 4 + Z ^ 2) (hX0 : X % 2 = 0)
    (hp8 : p % 8 = 3 ∨ p % 8 = 5) (hY1 : Y % 2 = 1) : False := by
  obtain ⟨kx, hkx⟩ := even_pow_four_eq hX0
  obtain ⟨kp, hkp⟩ := mul_odd_pow_four_eq (p := p) hY1
  rcases Nat.mod_two_eq_zero_or_one Z with hZ0 | hZ1
  · obtain ⟨kz, hkz⟩ := even_sq_eq hZ0
    rw [hkx, hkp, hkz] at heq
    omega
  · obtain ⟨kz, hkz⟩ := odd_sq_eq hZ1
    rw [hkx, hkp, hkz] at heq
    omega

private lemma coprime_of_not_prime_dvd {X p : ℕ} (hp : p.Prime) (h : ¬ p ∣ X) :
    Nat.Coprime X p :=
  (hp.coprime_iff_not_dvd.mpr h).symm

private lemma coprime_two_of_odd {X : ℕ} (hX : X % 2 = 1) : Nat.Coprime X 2 :=
  (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm

private lemma coprime_two_pow_prime_pow_four {X p k Y : ℕ}
    (hX1 : X % 2 = 1) (hp : p.Prime) (hpX : ¬ p ∣ X) (hXY : Nat.Coprime X Y) :
    Nat.Coprime X (2 ^ k * p * Y ^ 4) :=
  ((coprime_two_of_odd hX1).pow_right k).mul_right (coprime_of_not_prime_dvd hp hpX) |>.mul_right
    (hXY.pow_right 4)

private lemma not_prime_dvd_right_of_coprime {p A B m : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime A B) (hpA : p ∣ A) (hmB : m ∣ B) : ¬ p ∣ m :=
  fun hpm => hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpA (dvd_trans hpm hmB))

private lemma even_of_two_dvd_pow_four {u : ℕ} (h : 2 ∣ u ^ 4) : u % 2 = 0 := by
  by_contra hu1
  obtain ⟨k, hk⟩ := odd_pow_four_eq (a := u) (by omega)
  obtain ⟨t, ht⟩ := h
  omega

private lemma coprime_of_sq_add_eq_sq {S T K : ℕ}
    (h : T ^ 2 + K = S ^ 2) (hcop : Nat.Coprime S K) : Nat.Coprime S T := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hg
  obtain ⟨q, hq, hqS, hqT⟩ := Nat.Prime.not_coprime_iff_dvd.mp hg
  have hqK : q ∣ K := by
    have hqS2 : q ∣ S ^ 2 := dvd_pow hqS (by decide : 2 ≠ 0)
    have hqT2 : q ∣ T ^ 2 := dvd_pow hqT (by decide : 2 ≠ 0)
    rw [← h] at hqS2
    exact (Nat.dvd_add_right hqT2).mp hqS2
  exact hq.not_dvd_one (hcop ▸ Nat.dvd_gcd hqS hqK)

private lemma coprime_right_of_sq_add_eq_sq {T K S : ℕ}
    (h : T ^ 2 + K = S ^ 2) (hcop : Nat.Coprime T K) : Nat.Coprime S K := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hg
  obtain ⟨q, hq, hqS, hqK⟩ := Nat.Prime.not_coprime_iff_dvd.mp hg
  have hqT : q ∣ T := by
    have hqS2 : q ∣ S ^ 2 := dvd_pow hqS (by decide : 2 ≠ 0)
    rw [← h] at hqS2
    exact hq.dvd_of_dvd_pow ((Nat.dvd_add_left hqK).mp hqS2)
  exact hq.not_dvd_one (hcop ▸ Nat.dvd_gcd hqT hqK)

private lemma prime_dvd_of_dvd_four_mul_pow_four {q a : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (h : q ∣ 4 * a ^ 4) : q ∣ a := by
  rcases hq.dvd_mul.mp h with hq4 | hqa4
  · have : q ∣ 2 ^ 2 := by simpa using hq4
    exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow this)) hq2
  · exact hq.dvd_of_dvd_pow hqa4

private lemma not_prime_dvd_of_pow_four_add {p k X Y Z : ℕ}
    (hp : p.Prime) (hcop : Nat.Coprime X Y) (h : X ^ 4 + k * p * Y ^ 4 = Z ^ 2)
    (hpk : ¬ p ∣ k) : ¬ p ∣ X := by
  intro hpX
  have hpZ2 : p ∣ Z ^ 2 := by
    rw [← h]
    exact dvd_add (dvd_pow hpX (by decide : 4 ≠ 0)) ⟨k * Y ^ 4, by ring⟩
  have hpZ : p ∣ Z := hp.dvd_of_dvd_pow hpZ2
  have hp2Z2 : p ^ 2 ∣ Z ^ 2 := pow_dvd_pow_of_dvd hpZ 2
  have hp2X4 : p ^ 2 ∣ X ^ 4 := by
    obtain ⟨m, rfl⟩ := hpX
    exact ⟨p ^ 2 * m ^ 4, by ring⟩
  have hp2M : p ^ 2 ∣ k * p * Y ^ 4 := by
    rw [← h] at hp2Z2
    exact (Nat.dvd_add_right hp2X4).mp hp2Z2
  obtain ⟨t, ht⟩ := hp2M
  have hpY4 : p ∣ k * Y ^ 4 := ⟨t, mul_left_cancel₀ hp.ne_zero (by linear_combination ht)⟩
  have hpY4' : p ∣ Y ^ 4 := (hp.dvd_mul.mp hpY4).resolve_left hpk
  exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpX (hp.dvd_of_dvd_pow hpY4'))

private lemma not_prime_dvd_of_pow_four_eq_add {p X Y Z : ℕ}
    (hp : p.Prime) (hcop : Nat.Coprime X Y) (h : X ^ 4 = p * Y ^ 4 + Z ^ 2) : ¬ p ∣ X := by
  intro hpX
  have hpZ2 : p ∣ Z ^ 2 := by
    have hpX4 : p ∣ X ^ 4 := dvd_pow hpX (by decide : 4 ≠ 0)
    rw [h] at hpX4
    exact (Nat.dvd_add_right ⟨Y ^ 4, rfl⟩).mp hpX4
  have hpZ : p ∣ Z := hp.dvd_of_dvd_pow hpZ2
  have hp2Z2 : p ^ 2 ∣ Z ^ 2 := pow_dvd_pow_of_dvd hpZ 2
  have hp2X4 : p ^ 2 ∣ X ^ 4 := by
    obtain ⟨m, rfl⟩ := hpX
    exact ⟨p ^ 2 * m ^ 4, by ring⟩
  have hp2M : p ^ 2 ∣ p * Y ^ 4 := by
    rw [h] at hp2X4
    exact (Nat.dvd_add_left hp2Z2).mp hp2X4
  obtain ⟨t, ht⟩ := hp2M
  have hpY4 : p ∣ Y ^ 4 := ⟨t, mul_left_cancel₀ hp.ne_zero (by linear_combination ht)⟩
  exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpX (hp.dvd_of_dvd_pow hpY4))

private lemma half_sum_diff_of_sq_add_eq_sq {S T K : ℕ}
    (hK : 0 < K) (hS1 : S % 2 = 1) (hT1 : T % 2 = 1)
    (hcop : Nat.Coprime S K) (heq : T ^ 2 + K = S ^ 2) :
    ∃ A B : ℕ, 0 < A ∧ 0 < B ∧ A + B = S ∧ T + B = A ∧ 4 * (A * B) = K ∧
      Nat.Coprime A B := by
  have hTS : T < S := by nlinarith
  have hcopST : Nat.Coprime S T := coprime_of_sq_add_eq_sq heq hcop
  refine ⟨(S + T) / 2, (S - T) / 2, ?_⟩
  set A := (S + T) / 2
  set B := (S - T) / 2
  have hA : 0 < A := by omega
  have hB : 0 < B := by omega
  have hAB : A + B = S := by omega
  have hTBA : T + B = A := by omega
  have hprod : T ^ 2 + 4 * (A * B) = S ^ 2 := by
    calc T ^ 2 + 4 * (A * B) = T ^ 2 + 4 * ((T + B) * B) := by rw [← hTBA]
      _ = (T + B + B) ^ 2 := by ring
      _ = (A + B) ^ 2 := by rw [hTBA]
      _ = S ^ 2 := by rw [hAB]
  have h4AB : 4 * (A * B) = K := by linear_combination hprod - heq
  have hcopAB : Nat.Coprime A B := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_one_of_dvd_one
    rw [← hcopST]
    apply Nat.dvd_gcd
    · rw [← hAB]
      exact dvd_add (Nat.gcd_dvd_left A B) (Nat.gcd_dvd_right A B)
    · have hBA : A - B = T := by omega
      rw [← hBA]
      exact Nat.dvd_sub (Nat.gcd_dvd_left A B) (Nat.gcd_dvd_right A B)
  exact ⟨hA, hB, hAB, hTBA, h4AB, hcopAB⟩

private lemma opp_sum_diff_of_sq_add_eq_sq {S T K : ℕ}
    (hK : 0 < K) (hpar : (S + T) % 2 = 1)
    (hcop : Nat.Coprime S K) (heq : T ^ 2 + K = S ^ 2) :
    ∃ A B : ℕ, A = S + T ∧ 0 < A ∧ 0 < B ∧ A % 2 = 1 ∧ B % 2 = 1 ∧
      A + B = 2 * S ∧ 2 * T + B = A ∧ A * B = K ∧ Nat.Coprime A B := by
  have hTS : T < S := by nlinarith
  have hcopST : Nat.Coprime S T := coprime_of_sq_add_eq_sq heq hcop
  refine ⟨S + T, S - T, rfl, ?_⟩
  set A := S + T
  set B := S - T
  have hA : 0 < A := by omega
  have hB : 0 < B := by omega
  have hA1 : A % 2 = 1 := by omega
  have hB1 : B % 2 = 1 := by omega
  have hAB : A + B = 2 * S := by omega
  have hTBA : 2 * T + B = A := by omega
  have hprod : T ^ 2 + A * B = S ^ 2 := by
    have hSTB : S = T + B := by omega
    calc T ^ 2 + A * B = T ^ 2 + (2 * T + B) * B := by rw [← hTBA]
      _ = (T + B) ^ 2 := by ring
      _ = S ^ 2 := by rw [← hSTB]
  have hABK : A * B = K := by linear_combination hprod - heq
  have hcopAB : Nat.Coprime A B := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_one_of_dvd_one
    rw [← hcopST]
    set g := Nat.gcd A B
    have hgA : g ∣ A := Nat.gcd_dvd_left A B
    have hgB : g ∣ B := Nat.gcd_dvd_right A B
    have hg2 : Nat.Coprime g 2 := by
      rw [Nat.coprime_comm]
      exact Nat.prime_two.coprime_iff_not_dvd.mpr fun h2g =>
        by have := dvd_trans h2g hgA; omega
    have hgS : g ∣ S := by
      have hg2S : g ∣ 2 * S := by rw [← hAB]; exact dvd_add hgA hgB
      exact hg2.dvd_of_dvd_mul_left hg2S
    have hgT : g ∣ T := by
      have hsub : A - B = 2 * T := by omega
      have hg2T : g ∣ 2 * T := by rw [← hsub]; exact Nat.dvd_sub hgA hgB
      exact hg2.dvd_of_dvd_mul_left hg2T
    exact Nat.dvd_gcd hgS hgT
  exact ⟨hA, hB, hA1, hB1, hAB, hTBA, hABK, hcopAB⟩

private lemma exists_pow_four_of_mul_eq_pow_four {A B Y : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hcop : Nat.Coprime A B) (h : A * B = Y ^ 4) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ Nat.Coprime u v ∧ A = u ^ 4 ∧ B = v ^ 4 := by
  obtain ⟨u, rfl⟩ := exists_eq_pow_of_mul_eq_pow (k := 4) (Nat.isUnit_iff.mpr hcop) h
  obtain ⟨v, rfl⟩ := exists_eq_pow_of_mul_eq_pow (k := 4) (Nat.isUnit_iff.mpr hcop.symm)
    (by rw [mul_comm]; exact h)
  have hu : 0 < u := by by_contra hu0; simp_all
  have hv : 0 < v := by by_contra hv0; simp_all
  have huv : Nat.Coprime u v :=
    hcop.of_dvd (dvd_pow_self u (by decide : 4 ≠ 0)) (dvd_pow_self v (by decide : 4 ≠ 0))
  exact ⟨u, v, hu, hv, huv, rfl, rfl⟩

private lemma split_mul_eq_prime_pow_mul {q e A B M : ℕ}
    (hq : q.Prime) (hcop : Nat.Coprime A B) (h : A * B = q ^ e * M) :
    (∃ A', A = q ^ e * A' ∧ Nat.Coprime A' B ∧ A' * B = M) ∨
      (∃ B', B = q ^ e * B' ∧ Nat.Coprime A B' ∧ A * B' = M) := by
  by_cases hqA : q ∣ A
  · have hqB : ¬ q ∣ B := fun hB => hq.not_dvd_one (hcop ▸ Nat.dvd_gcd hqA hB)
    have hcop_qB : Nat.Coprime (q ^ e) B := (hq.coprime_iff_not_dvd.mpr hqB).pow_left e
    obtain ⟨A', rfl⟩ := hcop_qB.dvd_of_dvd_mul_right ⟨M, h⟩
    have hcop' : Nat.Coprime A' B := hcop.of_dvd_left (dvd_mul_left A' (q ^ e))
    have heq : A' * B = M :=
      Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos e) (by linear_combination h)
    exact Or.inl ⟨A', rfl, hcop', heq⟩
  · have hcop_qA : Nat.Coprime (q ^ e) A := (hq.coprime_iff_not_dvd.mpr hqA).pow_left e
    obtain ⟨B', rfl⟩ := hcop_qA.dvd_of_dvd_mul_right ⟨M, mul_comm A B ▸ h⟩
    have hcop' : Nat.Coprime A B' := hcop.of_dvd_right (dvd_mul_left B' (q ^ e))
    have heq : A * B' = M :=
      Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos e) (by linear_combination h)
    exact Or.inr ⟨B', rfl, hcop', heq⟩

private lemma split_mul_eq_prime_mul_pow_four {p A B Y : ℕ}
    (hp : p.Prime) (hA : 0 < A) (hB : 0 < B) (hcop : Nat.Coprime A B)
    (h : A * B = p * Y ^ 4) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ Nat.Coprime u v ∧
      ((A = p * u ^ 4 ∧ B = v ^ 4) ∨ (A = v ^ 4 ∧ B = p * u ^ 4)) := by
  rcases split_mul_eq_prime_pow_mul hp hcop (by simpa using h : A * B = p ^ 1 * Y ^ 4) with
    ⟨A', rfl, hcop', heq⟩ | ⟨B', rfl, hcop', heq⟩
  · have hA' : 0 < A' := Nat.pos_of_mul_pos_left hA
    obtain ⟨u, v, hu, hv, huv, rfl, rfl⟩ :=
      exists_pow_four_of_mul_eq_pow_four hA' hB hcop' heq
    exact ⟨u, v, hu, hv, huv, Or.inl ⟨by ring, rfl⟩⟩
  · have hB' : 0 < B' := Nat.pos_of_mul_pos_left hB
    obtain ⟨v, u, hv, hu, hvu, rfl, rfl⟩ :=
      exists_pow_four_of_mul_eq_pow_four hA hB' hcop' heq
    exact ⟨u, v, hu, hv, hvu.symm, Or.inr ⟨rfl, by ring⟩⟩

private lemma split_mul_eq_two_pow_mul_pow_four (e : ℕ) {A B Y : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hcop : Nat.Coprime A B) (h : A * B = 2 ^ e * Y ^ 4) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ Nat.Coprime u v ∧
      ((A = 2 ^ e * u ^ 4 ∧ B = v ^ 4) ∨ (A = u ^ 4 ∧ B = 2 ^ e * v ^ 4)) := by
  rcases split_mul_eq_prime_pow_mul Nat.prime_two hcop h with
    ⟨A', rfl, hcop', heq⟩ | ⟨B', rfl, hcop', heq⟩
  · have hA' : 0 < A' := Nat.pos_of_mul_pos_left hA
    obtain ⟨u, v, hu, hv, huv, rfl, rfl⟩ :=
      exists_pow_four_of_mul_eq_pow_four hA' hB hcop' heq
    exact ⟨u, v, hu, hv, huv, Or.inl ⟨rfl, rfl⟩⟩
  · have hB' : 0 < B' := Nat.pos_of_mul_pos_left hB
    obtain ⟨u, v, hu, hv, huv, rfl, rfl⟩ :=
      exists_pow_four_of_mul_eq_pow_four hA hB' hcop' heq
    exact ⟨u, v, hu, hv, huv, Or.inr ⟨rfl, rfl⟩⟩

private lemma split_mul_eq_two_pow_prime_pow_four (e : ℕ) {p A B Y : ℕ}
    (hp : p.Prime) (hA : 0 < A) (hB : 0 < B) (hcop : Nat.Coprime A B)
    (h : A * B = 2 ^ e * p * Y ^ 4) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ Nat.Coprime u v ∧
      ((A = 2 ^ e * p * u ^ 4 ∧ B = v ^ 4) ∨
       (A = 2 ^ e * u ^ 4 ∧ B = p * v ^ 4) ∨
       (A = p * u ^ 4 ∧ B = 2 ^ e * v ^ 4) ∨
       (A = u ^ 4 ∧ B = 2 ^ e * p * v ^ 4)) := by
  have h' : A * B = 2 ^ e * (p * Y ^ 4) := by linear_combination h
  rcases split_mul_eq_prime_pow_mul Nat.prime_two hcop h' with
    ⟨A', rfl, hcop', heq⟩ | ⟨B', rfl, hcop', heq⟩
  · have hA' : 0 < A' := Nat.pos_of_mul_pos_left hA
    obtain ⟨u, v, hu, hv, huv, hcase⟩ :=
      split_mul_eq_prime_mul_pow_four hp hA' hB hcop' heq
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨u, v, hu, hv, huv, Or.inl ⟨by ring, rfl⟩⟩
    · exact ⟨v, u, hv, hu, huv.symm, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · have hB' : 0 < B' := Nat.pos_of_mul_pos_left hB
    obtain ⟨u, v, hu, hv, huv, hcase⟩ :=
      split_mul_eq_prime_mul_pow_four hp hA hB' hcop' heq
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨u, v, hu, hv, huv, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · exact ⟨v, u, hv, hu, huv.symm, Or.inr (Or.inr (Or.inr ⟨rfl, by ring⟩))⟩

private lemma split_opp_sq_add_prime_pow_four {p S T b : ℕ}
    (hp : p.Prime) (hb : 0 < b) (hpar : (S + T) % 2 = 1)
    (hcop : Nat.Coprime S (p * b ^ 4)) (heq : T ^ 2 + p * b ^ 4 = S ^ 2) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u % 2 = 1 ∧ v % 2 = 1 ∧ Nat.Coprime u v ∧
      ((2 * T + v ^ 4 = p * u ^ 4 ∧ p * u ^ 4 + v ^ 4 = 2 * S) ∨
       (2 * T + p * u ^ 4 = v ^ 4 ∧ v ^ 4 + p * u ^ 4 = 2 * S ∧ v ^ 4 = S + T)) := by
  have hK : 0 < p * b ^ 4 := mul_pos hp.pos (pow_pos hb 4)
  obtain ⟨A, B, hAdef, hA, hB, hA1, hB1, hAB, hTBA, hprod, hcopAB⟩ :=
    opp_sum_diff_of_sq_add_eq_sq hK hpar hcop heq
  obtain ⟨u, v, hu, hv, huv, hcase⟩ :=
    split_mul_eq_prime_mul_pow_four hp hA hB hcopAB hprod
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hv1 : v % 2 = 1 := odd_of_pow_four_dvd_odd hB1 ⟨1, by ring⟩
    have hu1 : u % 2 = 1 := odd_of_pow_four_dvd_odd hA1 ⟨p, by ring⟩
    exact ⟨u, v, hu, hv, hu1, hv1, huv, Or.inl ⟨hTBA, hAB⟩⟩
  · have hv1 : v % 2 = 1 := odd_of_pow_four_dvd_odd hA1 ⟨1, by ring⟩
    have hu1 : u % 2 = 1 := odd_of_pow_four_dvd_odd hB1 ⟨p, by ring⟩
    exact ⟨u, v, hu, hv, hu1, hv1, huv, Or.inr ⟨hTBA, hAB, hAdef⟩⟩

/-! ### Section 5, Lemma 5.3: $X^4 + Y^4 = Z^2$ -/

/-- Shows that the Fermat equation `x ^ 4 + y ^ 4 = z ^ 2` has no non-trivial rational solutions:
every rational solution satisfies `x = 0 ∨ y = 0`. -/
theorem no_nontrivial_rat_sol_X4_add_Y4_eq_Z2 :
    ∀ x y z : ℚ, x ^ 4 + y ^ 4 = z ^ 2 → x = 0 ∨ y = 0 := by
  intro x y z h
  by_contra hxy
  push Not at hxy
  obtain ⟨hx, hy⟩ := hxy
  have h' : x ^ 4 + ((1 : ℕ) : ℚ) * y ^ 4 = z ^ 2 := by
    push_cast
    linear_combination h
  obtain ⟨X, Y, Z, hX, hY, _, _, heq⟩ :=
    rat_quartic_pos_to_coprime_nat (by decide : 0 < 1) hx hy h'
  have hf : Fermat42 (X : ℤ) (Y : ℤ) (Z : ℤ) :=
    ⟨Int.natCast_ne_zero.mpr hX.ne', Int.natCast_ne_zero.mpr hY.ne',
      by zify at heq; linear_combination heq⟩
  obtain ⟨a, b, c, hmin, ha, hc⟩ := Fermat42.exists_pos_odd_minimal hf
  exact Fermat42.not_minimal hmin ha hc

/-! ### Section 5, Lemma 5.4: $X^4 + 2 Y^4 = Z^2$ -/

private lemma split_quartic_add_even_step {X Y Z M : ℕ}
    (hM : 0 < M) (hY : 0 < Y) (hX1 : X % 2 = 1) (hY0 : Y % 2 = 0) (hZ1 : Z % 2 = 1)
    (hcop : Nat.Coprime X Y) (hcopM : Nat.Coprime X M) (heq : X ^ 4 + M * Y ^ 4 = Z ^ 2) :
    ∃ y₁ A B : ℕ, 0 < y₁ ∧ Y = 2 * y₁ ∧ 0 < A ∧ 0 < B ∧ A + B = Z ∧
      X ^ 2 + B = A ∧ A * B = 2 ^ 2 * M * y₁ ^ 4 ∧ Nat.Coprime A B := by
  set y₁ := Y / 2
  have hy₁ : 0 < y₁ := by omega
  have hYeq : Y = 2 * y₁ := by omega
  have heq₁ : (X ^ 2) ^ 2 + 2 ^ 4 * M * y₁ ^ 4 = Z ^ 2 := by
    rw [hYeq] at heq
    linear_combination heq
  have hK : 0 < 2 ^ 4 * M * y₁ ^ 4 := by positivity
  have hcopZ : Nat.Coprime Z (2 ^ 4 * M * y₁ ^ 4) := by
    have hcopX : Nat.Coprime X (2 ^ 4 * M * y₁ ^ 4) :=
      ((coprime_two_of_odd hX1).pow_right 4).mul_right hcopM |>.mul_right
        ((hcop.of_dvd_right ⟨2, by rw [hYeq, mul_comm]⟩).pow_right 4)
    exact coprime_right_of_sq_add_eq_sq heq₁ (hcopX.pow_left 2)
  have hX2_1 : X ^ 2 % 2 = 1 := by have := odd_sq_mod_eight hX1; omega
  obtain ⟨A, B, hA, hB, hAB, hTBA, h4AB, hcopAB⟩ :=
    half_sum_diff_of_sq_add_eq_sq hK hZ1 hX2_1 hcopZ heq₁
  have hAB_eq : A * B = 2 ^ 2 * M * y₁ ^ 4 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
    linear_combination h4AB
  exact ⟨y₁, A, B, hy₁, hYeq, hA, hB, hAB, hTBA, hAB_eq, hcopAB⟩

private lemma split_sq_add_four_mul_pow_four {X K n m : ℕ}
    (hK : 0 < K) (hn : 0 < n) (hm1 : m % 2 = 1) (hX1 : X % 2 = 1)
    (hmn : Nat.Coprime m n) (hcopK : Nat.Coprime m K)
    (heq : X ^ 2 + 2 ^ 2 * K * n ^ 4 = (m ^ 2) ^ 2) :
    ∃ C D : ℕ, 0 < C ∧ 0 < D ∧ C + D = m ^ 2 ∧ C * D = K * n ^ 4 ∧ Nat.Coprime C D := by
  have hcopm2 : Nat.Coprime (m ^ 2) (2 ^ 2 * K * n ^ 4) :=
    (((coprime_two_of_odd hm1).pow_right 2).mul_right hcopK |>.mul_right
      (hmn.pow_right 4)).pow_left 2
  have hm2_1 : m ^ 2 % 2 = 1 := by have := odd_sq_mod_eight hm1; omega
  obtain ⟨C, D, hC, hD, hCD, _, h4CD, hcopCD⟩ :=
    half_sum_diff_of_sq_add_eq_sq (by positivity) hm2_1 hX1 hcopm2 heq
  have hCD_eq : C * D = K * n ^ 4 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
    linear_combination h4CD
  exact ⟨C, D, hC, hD, hCD, hCD_eq, hcopCD⟩

private lemma no_nat_sol_quartic_of_descent {M : ℕ}
    (hoddX : ∀ X Y Z : ℕ, X % 2 = 0 → Y % 2 = 1 → X ^ 4 + M * Y ^ 4 ≠ Z ^ 2)
    (hstep : ∀ X Y Z : ℕ, 0 < X → 0 < Y → 0 < Z → X % 2 = 1 → Nat.Coprime X Y →
      X ^ 4 + M * Y ^ 4 = Z ^ 2 →
      ∃ X₁ Y₁ Z₁ : ℕ, 0 < X₁ ∧ 0 < Y₁ ∧ 0 < Z₁ ∧ Nat.Coprime X₁ Y₁ ∧
        X₁ ^ 4 + M * Y₁ ^ 4 = Z₁ ^ 2 ∧ Z₁ < Z) :
    ∀ Z X Y : ℕ, 0 < X → 0 < Y → 0 < Z → Nat.Coprime X Y → X ^ 4 + M * Y ^ 4 ≠ Z ^ 2 := by
  intro Z
  induction Z using Nat.strong_induction_on with
  | ind Z ih =>
    intro X Y hX hY hZ hcop heq
    have hX1 : X % 2 = 1 := by
      by_contra hX0
      have hY1 : Y % 2 = 1 := odd_of_coprime_even hcop (by omega)
      exact hoddX X Y Z (by omega) hY1 heq
    obtain ⟨X₁, Y₁, Z₁, hX₁, hY₁, hZ₁, hcop₁, heq₁, hlt⟩ := hstep X Y Z hX hY hZ hX1 hcop heq
    exact ih Z₁ hlt X₁ Y₁ hX₁ hY₁ hZ₁ hcop₁ heq₁

private lemma descent_pow_four_add_two_pow_four (X Y Z : ℕ)
    (_hX : 0 < X) (hY : 0 < Y) (_hZ : 0 < Z) (hX1 : X % 2 = 1) (hcop : Nat.Coprime X Y)
    (heq : X ^ 4 + 2 * Y ^ 4 = Z ^ 2) :
    ∃ X₁ Y₁ Z₁ : ℕ, 0 < X₁ ∧ 0 < Y₁ ∧ 0 < Z₁ ∧ Nat.Coprime X₁ Y₁ ∧
      X₁ ^ 4 + 2 * Y₁ ^ 4 = Z₁ ^ 2 ∧ Z₁ < Z := by
  have hZ1 : Z % 2 = 1 := odd_of_odd_pow_four_add_even heq hX1 (by simp)
  have hY0 : Y % 2 = 0 := even_of_odd_pow_four_add_k_mul_eq_odd_sq heq hX1 (by decide) hZ1
  obtain ⟨y₁, A, B, hy₁, _, hA, hB, hAB, hTBA, hAB_eq, hcopAB⟩ :=
    split_quartic_add_even_step (by decide : 0 < 2) hY hX1 hY0 hZ1 hcop
      (coprime_two_of_odd hX1) heq
  have hAB_eq' : A * B = 2 ^ 3 * y₁ ^ 4 := by linear_combination hAB_eq
  obtain ⟨m, n, hm, hn, hmn, hcase⟩ :=
    split_mul_eq_two_pow_mul_pow_four 3 hA hB hcopAB hAB_eq'
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hn1 : n % 2 = 1 := odd_of_pow_four_coprime_even hcopAB ⟨4 * m ^ 4, by ring⟩
    exact False.elim (odd_sq_add_odd_pow_four_ne_four_mul
      (by linear_combination hTBA : X ^ 2 + n ^ 4 = 4 * (2 * m ^ 4)) hX1 hn1)
  · have hm1 : m % 2 = 1 := odd_of_pow_four_coprime_even hcopAB.symm ⟨4 * n ^ 4, by ring⟩
    obtain ⟨C, D, hC, hD, hCD, hCD_eq, hcopCD⟩ :=
      split_sq_add_four_mul_pow_four (by decide : 0 < 2) hn hm1 hX1 hmn
        (coprime_two_of_odd hm1)
        (by linear_combination hTBA : X ^ 2 + 2 ^ 2 * 2 * n ^ 4 = (m ^ 2) ^ 2)
    obtain ⟨u, v, hu, hv, huv, hcase₂⟩ :=
      split_mul_eq_prime_mul_pow_four Nat.prime_two hC hD hcopCD hCD_eq
    have hmZ : m < Z := by
      have hm4 : m ≤ m ^ 4 := Nat.le_self_pow (by decide : 4 ≠ 0) m
      omega
    rcases hcase₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨v, u, m, hv, hu, hm, huv.symm, by linear_combination hCD, hmZ⟩
    · exact ⟨v, u, m, hv, hu, hm, huv.symm, by linear_combination hCD, hmZ⟩

private lemma no_nat_sol_pow_four_add_two_pow_four :
    ∀ Z X Y : ℕ, 0 < X → 0 < Y → 0 < Z → Nat.Coprime X Y → X ^ 4 + 2 * Y ^ 4 ≠ Z ^ 2 :=
  no_nat_sol_quartic_of_descent
    (fun _ _ _ hX0 hY1 heq => not_even_pow_four_add_k_mul_odd_eq_sq heq hX0 (by decide) hY1)
    descent_pow_four_add_two_pow_four

/-- Shows that the Diophantine equation `x ^ 4 + 2 * y ^ 4 = z ^ 2` has no non-trivial rational
solutions: every rational solution satisfies `x = 0 ∨ y = 0`. -/
theorem no_nontrivial_rat_sol_X4_add_2Y4_eq_Z2 :
    ∀ x y z : ℚ, x ^ 4 + 2 * y ^ 4 = z ^ 2 → x = 0 ∨ y = 0 := by
  intro x y z h
  by_contra hxy
  push Not at hxy
  obtain ⟨hx, hy⟩ := hxy
  obtain ⟨X, Y, Z, hX, hY, hZ, hcop, heq⟩ :=
    rat_quartic_pos_to_coprime_nat (by decide : 0 < 2) hx hy (by exact_mod_cast h)
  exact no_nat_sol_pow_four_add_two_pow_four Z X Y hX hY hZ hcop heq

/-! ### Mordell's Descents for Quartics $X^4 + d Y^4 = Z^2$ -/

private lemma descent_pow_four_add_prime_pow_four {p : ℕ} (hp : p.Prime)
    (hmod : p % 16 = 7 ∨ p % 16 = 11) (X Y Z : ℕ) (_hX : 0 < X) (hY : 0 < Y) (_hZ : 0 < Z)
    (hX1 : X % 2 = 1) (hcop : Nat.Coprime X Y) (heq : X ^ 4 + p * Y ^ 4 = Z ^ 2) :
    ∃ X₁ Y₁ Z₁ : ℕ, 0 < X₁ ∧ 0 < Y₁ ∧ 0 < Z₁ ∧ Nat.Coprime X₁ Y₁ ∧
      X₁ ^ 4 + p * Y₁ ^ 4 = Z₁ ^ 2 ∧ Z₁ < Z := by
  have hp_pos : 0 < p := hp.pos
  have hp2 : p ≠ 2 := by omega
  have hY0 : Y % 2 = 0 := by
    by_contra hY1
    obtain ⟨kx, hkx⟩ := odd_pow_four_eq hX1
    obtain ⟨kp, hkp⟩ := mul_odd_pow_four_eq (p := p) (u := Y) (by omega)
    obtain ⟨kz, hkz⟩ : ∃ kz, Z ^ 2 = 16 * kz + Z ^ 2 % 16 := ⟨Z ^ 2 / 16, by omega⟩
    have hZ16 := sq_mod_sixteen Z
    rw [hkx, hkp, hkz] at heq
    omega
  have hZ1 : Z % 2 = 1 :=
    odd_of_odd_pow_four_add_even heq hX1 (by simp [Nat.mul_mod, Nat.pow_mod, hY0])
  have hpX : ¬ p ∣ X :=
    not_prime_dvd_of_pow_four_add hp hcop
      (by linear_combination heq : X ^ 4 + 1 * p * Y ^ 4 = Z ^ 2) hp.not_dvd_one
  obtain ⟨y₁, A, B, hy₁, _, hA, hB, hAB, hTBA, hAB_eq, hcopAB⟩ :=
    split_quartic_add_even_step hp.pos hY hX1 hY0 hZ1 hcop (coprime_of_not_prime_dvd hp hpX) heq
  obtain ⟨m, n, hm, hn, hmn, hcase⟩ :=
    split_mul_eq_two_pow_prime_pow_four 2 hp hA hB hcopAB hAB_eq
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hn1 : n % 2 = 1 := odd_of_pow_four_coprime_even hcopAB ⟨2 * p * m ^ 4, by ring⟩
    exact False.elim (odd_sq_add_odd_pow_four_ne_four_mul
      (by linear_combination hTBA : X ^ 2 + n ^ 4 = 4 * (p * m ^ 4)) hX1 hn1)
  · have heq₂ : X ^ 2 + p * n ^ 4 = (2 * m ^ 2) ^ 2 := by linear_combination hTBA
    have hpar : (2 * m ^ 2 + X) % 2 = 1 := by omega
    have hcop2m : Nat.Coprime (2 * m ^ 2) (p * n ^ 4) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hg
      obtain ⟨q, hq, hq1, hq2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hg
      have hqA : q ∣ 2 ^ 2 * m ^ 4 := by
        rcases hq.dvd_mul.mp hq1 with hq2' | hqm2
        · exact dvd_mul_of_dvd_left (dvd_pow hq2' (by decide : 2 ≠ 0)) (m ^ 4)
        · exact dvd_mul_of_dvd_right
            (dvd_pow (hq.dvd_of_dvd_pow hqm2) (by decide : 4 ≠ 0)) (2 ^ 2)
      exact hq.not_dvd_one (hcopAB ▸ Nat.dvd_gcd hqA hq2)
    obtain ⟨u, v, hu, hv, hu1, hv1, _, hsub⟩ :=
      split_opp_sq_add_prime_pow_four hp hn hpar hcop2m heq₂
    rcases hsub with ⟨_, hsum⟩ | ⟨_, hsum, _⟩
    · exact False.elim (four_mul_sq_ne_prime_pow_four_add_pow_four
        (by linear_combination hsum.symm : 4 * m ^ 2 = p * u ^ 4 + v ^ 4) hu1 hv1 hmod)
    · exact False.elim (four_mul_sq_ne_prime_pow_four_add_pow_four
        (by linear_combination hsum.symm : 4 * m ^ 2 = p * u ^ 4 + v ^ 4) hu1 hv1 hmod)
  · have hm1 : m % 2 = 1 := odd_of_pow_four_dvd_odd
      (odd_of_coprime_even hcopAB.symm ⟨2 * n ^ 4, by ring⟩) ⟨p, by ring⟩
    have hX2_8 := odd_sq_mod_eight hX1
    have hpm16 := mul_odd_pow_four_mod_sixteen (p := p) hm1
    have h1 : X ^ 2 + 4 * n ^ 4 = p * m ^ 4 := by linear_combination hTBA
    omega
  · have hm1 : m % 2 = 1 := odd_of_pow_four_coprime_even hcopAB.symm ⟨2 * p * n ^ 4, by ring⟩
    have hpm : ¬ p ∣ m :=
      not_prime_dvd_right_of_coprime hp hcopAB.symm ⟨2 ^ 2 * n ^ 4, by ring⟩
        (dvd_pow_self m (by decide : 4 ≠ 0))
    obtain ⟨C, D, hC, hD, hCD, hCD_eq, hcopCD⟩ :=
      split_sq_add_four_mul_pow_four hp.pos hn hm1 hX1 hmn
        (coprime_of_not_prime_dvd hp hpm)
        (by linear_combination hTBA : X ^ 2 + 2 ^ 2 * p * n ^ 4 = (m ^ 2) ^ 2)
    obtain ⟨u, v, hu, hv, huv, hcase₂⟩ :=
      split_mul_eq_prime_mul_pow_four hp hC hD hcopCD hCD_eq
    have hmZ : m < Z := by
      have hm4 : m ≤ m ^ 4 := Nat.le_self_pow (by decide : 4 ≠ 0) m
      omega
    rcases hcase₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨v, u, m, hv, hu, hm, huv.symm, by linear_combination hCD, hmZ⟩
    · exact ⟨v, u, m, hv, hu, hm, huv.symm, by linear_combination hCD, hmZ⟩

private lemma no_nat_sol_pow_four_add_prime_pow_four {p : ℕ} (hp : p.Prime)
    (hmod : p % 16 = 7 ∨ p % 16 = 11) :
    ∀ Z X Y : ℕ, 0 < X → 0 < Y → 0 < Z → Nat.Coprime X Y → X ^ 4 + p * Y ^ 4 ≠ Z ^ 2 := by
  have hp_pos : 0 < p := hp.pos
  have hp2 : p ≠ 2 := by omega
  refine no_nat_sol_quartic_of_descent ?_ (descent_pow_four_add_prime_pow_four hp hmod)
  intro X Y Z hX0 hY1 heq
  obtain ⟨kx, hkx⟩ := even_pow_four_eq hX0
  obtain ⟨kp, hkp⟩ := mul_odd_pow_four_eq (p := p) hY1
  obtain ⟨kz, hkz⟩ : ∃ kz, Z ^ 2 = 16 * kz + Z ^ 2 % 16 := ⟨Z ^ 2 / 16, by omega⟩
  have hZ16 := sq_mod_sixteen Z
  rw [hkx, hkp, hkz] at heq
  omega

/-- Shows that for any prime `p ≡ 7, 11 (mod 16)`, the equation `x ^ 4 + p * y ^ 4 = z ^ 2` has
no non-trivial rational solutions: every rational solution satisfies `x = 0 ∨ y = 0`. -/
theorem no_nontrivial_rat_sol_X4_add_pY4_eq_Z2 {p : ℕ} (hp : p.Prime)
    (hmod : p % 16 = 7 ∨ p % 16 = 11) :
    ∀ x y z : ℚ, x ^ 4 + (p : ℚ) * y ^ 4 = z ^ 2 → x = 0 ∨ y = 0 := by
  intro x y z h
  by_contra hxy
  push Not at hxy
  obtain ⟨hx, hy⟩ := hxy
  obtain ⟨X, Y, Z, hX, hY, hZ, hcop, heq⟩ :=
    rat_quartic_pos_to_coprime_nat hp.pos hx hy h
  exact no_nat_sol_pow_four_add_prime_pow_four hp hmod Z X Y hX hY hZ hcop heq

private lemma descent_pow_four_add_two_prime_pow_four {p : ℕ} (hp : p.Prime)
    (hmod : p % 8 = 3 ∨ p % 8 = 5) (X Y Z : ℕ) (_hX : 0 < X) (hY : 0 < Y) (_hZ : 0 < Z)
    (hX1 : X % 2 = 1) (hcop : Nat.Coprime X Y) (heq : X ^ 4 + 2 * p * Y ^ 4 = Z ^ 2) :
    ∃ X₁ Y₁ Z₁ : ℕ, 0 < X₁ ∧ 0 < Y₁ ∧ 0 < Z₁ ∧ Nat.Coprime X₁ Y₁ ∧
      X₁ ^ 4 + 2 * p * Y₁ ^ 4 = Z₁ ^ 2 ∧ Z₁ < Z := by
  have hp_pos : 0 < p := hp.pos
  have hp2 : p ≠ 2 := by omega
  have hZ1 : Z % 2 = 1 := odd_of_odd_pow_four_add_even heq hX1 (by simp [Nat.mul_mod])
  have hY0 : Y % 2 = 0 := even_of_odd_pow_four_add_k_mul_eq_odd_sq heq hX1 (by omega) hZ1
  have hpX : ¬ p ∣ X := not_prime_dvd_of_pow_four_add hp hcop heq
    (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  obtain ⟨y₁, A, B, hy₁, _, hA, hB, hAB, hTBA, hAB_eq, hcopAB⟩ :=
    split_quartic_add_even_step (by positivity : 0 < 2 * p) hY hX1 hY0 hZ1 hcop
      ((coprime_two_of_odd hX1).mul_right (coprime_of_not_prime_dvd hp hpX)) heq
  have hAB_eq' : A * B = 2 ^ 3 * p * y₁ ^ 4 := by linear_combination hAB_eq
  obtain ⟨m, n, hm, hn, hmn, hcase⟩ :=
    split_mul_eq_two_pow_prime_pow_four 3 hp hA hB hcopAB hAB_eq'
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hn1 : n % 2 = 1 := odd_of_pow_four_coprime_even hcopAB ⟨4 * p * m ^ 4, by ring⟩
    exact False.elim (odd_sq_add_odd_pow_four_ne_four_mul
      (by linear_combination hTBA : X ^ 2 + n ^ 4 = 4 * (2 * p * m ^ 4)) hX1 hn1)
  · have hn1 : n % 2 = 1 := odd_of_pow_four_dvd_odd
      (odd_of_coprime_even hcopAB ⟨4 * m ^ 4, by ring⟩) ⟨p, by ring⟩
    exact False.elim (odd_sq_add_prime_mul_pow_four_ne_eight_pow_four
      (by linear_combination hTBA : X ^ 2 + p * n ^ 4 = 8 * m ^ 4) hX1 hn1 hmod)
  · have hm1 : m % 2 = 1 := odd_of_pow_four_dvd_odd
      (odd_of_coprime_even hcopAB.symm ⟨4 * n ^ 4, by ring⟩) ⟨p, by ring⟩
    exact False.elim (odd_sq_add_eight_pow_four_ne_prime_mul_pow_four
      (by linear_combination hTBA : X ^ 2 + 8 * n ^ 4 = p * m ^ 4) hX1 hm1 hmod)
  · have hm1 : m % 2 = 1 := odd_of_pow_four_coprime_even hcopAB.symm ⟨4 * p * n ^ 4, by ring⟩
    have hpm : ¬ p ∣ m :=
      not_prime_dvd_right_of_coprime hp hcopAB.symm ⟨2 ^ 3 * n ^ 4, by ring⟩
        (dvd_pow_self m (by decide : 4 ≠ 0))
    obtain ⟨C, D, hC, hD, hCD, hCD_eq, hcopCD⟩ :=
      split_sq_add_four_mul_pow_four (by positivity : 0 < 2 * p) hn hm1 hX1 hmn
        ((coprime_two_of_odd hm1).mul_right (coprime_of_not_prime_dvd hp hpm))
        (by linear_combination hTBA : X ^ 2 + 2 ^ 2 * (2 * p) * n ^ 4 = (m ^ 2) ^ 2)
    have hCD_eq' : C * D = 2 ^ 1 * p * n ^ 4 := by linear_combination hCD_eq
    obtain ⟨u, v, hu, hv, huv, hcase₂⟩ :=
      split_mul_eq_two_pow_prime_pow_four 1 hp hC hD hcopCD hCD_eq'
    have hmZ : m < Z := by
      have hm4 : m ≤ m ^ 4 := Nat.le_self_pow (by decide : 4 ≠ 0) m
      omega
    rcases hcase₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨v, u, m, hv, hu, hm, huv.symm, by linear_combination hCD, hmZ⟩
    · have hv1 : v % 2 = 1 := odd_of_pow_four_dvd_odd
        (odd_of_coprime_even hcopCD ⟨u ^ 4, by ring⟩) ⟨p, by ring⟩
      exact False.elim (odd_sq_ne_prime_pow_four_add_two_pow_four
        (by linear_combination hCD.symm : m ^ 2 = p * v ^ 4 + 2 * u ^ 4) hm1 hv1 hmod)
    · have hu1 : u % 2 = 1 := odd_of_pow_four_dvd_odd
        (odd_of_coprime_even hcopCD.symm ⟨v ^ 4, by ring⟩) ⟨p, by ring⟩
      exact False.elim (odd_sq_ne_prime_pow_four_add_two_pow_four
        (by linear_combination hCD.symm : m ^ 2 = p * u ^ 4 + 2 * v ^ 4) hm1 hu1 hmod)
    · exact ⟨u, v, m, hu, hv, hm, huv, by linear_combination hCD, hmZ⟩

private lemma no_nat_sol_pow_four_add_two_prime_pow_four {p : ℕ} (hp : p.Prime)
    (hmod : p % 8 = 3 ∨ p % 8 = 5) :
    ∀ Z X Y : ℕ, 0 < X → 0 < Y → 0 < Z → Nat.Coprime X Y → X ^ 4 + 2 * p * Y ^ 4 ≠ Z ^ 2 := by
  have hp_pos : 0 < p := hp.pos
  have hp2 : p ≠ 2 := by omega
  exact no_nat_sol_quartic_of_descent
    (fun _ _ _ hX0 hY1 heq => not_even_pow_four_add_k_mul_odd_eq_sq heq hX0 (by omega) hY1)
    (descent_pow_four_add_two_prime_pow_four hp hmod)

/-- Shows that for any prime `p ≡ 3, 5 (mod 8)`, the equation `x ^ 4 + 2 * p * y ^ 4 = z ^ 2`
has no non-trivial rational solutions: every rational solution satisfies `x = 0 ∨ y = 0`. -/
theorem no_nontrivial_rat_sol_X4_add_2pY4_eq_Z2 {p : ℕ} (hp : p.Prime)
    (hmod : p % 8 = 3 ∨ p % 8 = 5) :
    ∀ x y z : ℚ, x ^ 4 + 2 * (p : ℚ) * y ^ 4 = z ^ 2 → x = 0 ∨ y = 0 := by
  intro x y z h
  by_contra hxy
  push Not at hxy
  obtain ⟨hx, hy⟩ := hxy
  have h' : x ^ 4 + ((2 * p : ℕ) : ℚ) * y ^ 4 = z ^ 2 := by
    push_cast
    linear_combination h
  obtain ⟨X, Y, Z, hX, hY, hZ, hcop, heq⟩ :=
    rat_quartic_pos_to_coprime_nat (mul_pos (by decide) hp.pos) hx hy h'
  exact no_nat_sol_pow_four_add_two_prime_pow_four hp hmod Z X Y hX hY hZ hcop
    (by linear_combination heq)

private lemma not_prime_dvd_of_sq_eq_four_pow_four_add {p X a b : ℕ}
    (hp : p.Prime) (hcop : Nat.Coprime a b)
    (heq : X ^ 2 = 4 * a ^ 4 + p * b ^ 4) : ¬ p ∣ a := by
  intro hpa
  obtain ⟨t, rfl⟩ := hpa
  have hpX2 : p ∣ X ^ 2 := by
    rw [heq]
    exact dvd_add ⟨4 * p ^ 3 * t ^ 4, by ring⟩ ⟨b ^ 4, rfl⟩
  have hpX : p ∣ X := hp.dvd_of_dvd_pow hpX2
  have hp2X2 : p ^ 2 ∣ X ^ 2 := pow_dvd_pow_of_dvd hpX 2
  have hp2a4 : p ^ 2 ∣ 4 * (p * t) ^ 4 := ⟨4 * p ^ 2 * t ^ 4, by ring⟩
  have hp2pb4 : p ^ 2 ∣ p * b ^ 4 := by
    rw [heq] at hp2X2
    exact (Nat.dvd_add_right hp2a4).mp hp2X2
  obtain ⟨s, hs⟩ := hp2pb4
  have hpb4 : p ∣ b ^ 4 := ⟨s, mul_left_cancel₀ hp.ne_zero (by linear_combination hs)⟩
  exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd ⟨t, rfl⟩ (hp.dvd_of_dvd_pow hpb4))

private lemma coprime_sq_of_sq_eq_four_pow_four_add {p X a b : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hX1 : X % 2 = 1) (hcop : Nat.Coprime a b)
    (heq : X ^ 2 = 4 * a ^ 4 + p * b ^ 4) : Nat.Coprime X (p * b ^ 4) := by
  have hpa := not_prime_dvd_of_sq_eq_four_pow_four_add hp hcop heq
  have hpX : ¬ p ∣ X := by
    intro hpX
    have hp4a4 : p ∣ 4 * a ^ 4 := by
      have hpX2 : p ∣ X ^ 2 := dvd_pow hpX (by decide : 2 ≠ 0)
      rw [heq] at hpX2
      exact (Nat.dvd_add_left ⟨b ^ 4, rfl⟩).mp hpX2
    exact hpa (prime_dvd_of_dvd_four_mul_pow_four hp hp2 hp4a4)
  have hXb : Nat.Coprime X b := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hg
    obtain ⟨q, hq, hqX, hqb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hg
    have hq2 : q ≠ 2 := by rintro rfl; omega
    have hq4a4 : q ∣ 4 * a ^ 4 := by
      have hqX2 : q ∣ X ^ 2 := dvd_pow hqX (by decide : 2 ≠ 0)
      have hqpb4 : q ∣ p * b ^ 4 := dvd_mul_of_dvd_right (dvd_pow hqb (by decide : 4 ≠ 0)) p
      rw [heq] at hqX2
      exact (Nat.dvd_add_left hqpb4).mp hqX2
    exact hq.not_dvd_one (hcop ▸ Nat.dvd_gcd (prime_dvd_of_dvd_four_mul_pow_four hq hq2 hq4a4) hqb)
  exact (coprime_of_not_prime_dvd hp hpX).mul_right (hXb.pow_right 4)

private lemma descent_pow_four_add_four_prime_pow_four {p U V W : ℕ}
    (hp : p.Prime) (hmod : p % 16 = 3 ∨ p % 16 = 11 ∨ p % 16 = 13)
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) (hcop : Nat.Coprime U V)
    (heq : U ^ 4 + 4 * p * V ^ 4 = W ^ 2) :
    ∃ m n Z₁ : ℕ, 0 < m ∧ 0 < n ∧ 0 < Z₁ ∧ Nat.Coprime m n ∧
      m ^ 4 = p * n ^ 4 + Z₁ ^ 2 ∧ m < W := by
  have hp_pos : 0 < p := hp.pos
  have hp2 : p ≠ 2 := by omega
  have hpUV : ¬ p ∣ U :=
    not_prime_dvd_of_pow_four_add hp hcop
      (by linear_combination heq : U ^ 4 + 4 * p * V ^ 4 = W ^ 2)
      (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (by simpa using h : p ∣ 2 ^ 2))))
  rcases Nat.mod_two_eq_zero_or_one U with hU0 | hU1
  · set U₁ := U / 2
    have hU₁ : 0 < U₁ := by omega
    have hUeq : U = 2 * U₁ := by omega
    have hV1 : V % 2 = 1 := odd_of_coprime_even hcop (by omega)
    have hW0 : W % 2 = 0 := by
      by_contra hW1
      obtain ⟨kw, hkw⟩ := odd_sq_eq (a := W) (by omega)
      obtain ⟨ku, hku⟩ := even_pow_four_eq hU0
      have h4p : 4 * p * V ^ 4 = 4 * (p * V ^ 4) := by ring
      rw [hku, hkw, h4p] at heq
      omega
    set W₁ := W / 2
    have hW₁ : 0 < W₁ := by omega
    have hWeq : W = 2 * W₁ := by omega
    have heq₁ : (2 * U₁ ^ 2) ^ 2 + p * V ^ 4 = W₁ ^ 2 := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
      rw [hUeq, hWeq] at heq
      linear_combination heq
    have hW₁1 : W₁ % 2 = 1 := by
      by_contra hW₁0
      obtain ⟨kw, hkw⟩ := even_sq_eq (a := W₁) (by omega)
      obtain ⟨kp, hkp⟩ := mul_odd_pow_four_eq (p := p) hV1
      have h4U : (2 * U₁ ^ 2) ^ 2 = 4 * U₁ ^ 4 := by ring
      rw [h4U, hkw, hkp] at heq₁
      omega
    have hpar : (W₁ + 2 * U₁ ^ 2) % 2 = 1 := by omega
    have hcopW₁ : Nat.Coprime W₁ (p * V ^ 4) :=
      coprime_sq_of_sq_eq_four_pow_four_add hp hp2 hW₁1
        (hcop.of_dvd_left ⟨2, by rw [hUeq, mul_comm]⟩) (by linear_combination heq₁.symm)
    obtain ⟨n, m, hn, hm, hn1, hm1, hnm, hsub⟩ :=
      split_opp_sq_add_prime_pow_four hp hV hpar hcopW₁ heq₁
    rcases hsub with ⟨hrel, _⟩ | ⟨hrel, _, _⟩
    · exact False.elim (four_mul_sq_add_odd_pow_four_ne_prime_mul_pow_four
        (by linear_combination hrel : (2 * U₁) ^ 2 + m ^ 4 = p * n ^ 4) hm1 hn1 hmod)
    · have hmW : m < W := by
        have hm4 : m ≤ m ^ 4 := Nat.le_self_pow (by decide : 4 ≠ 0) m
        have hpV_pos : 0 < p * V ^ 4 := mul_pos hp.pos (pow_pos hV 4)
        have h2U₁W₁ : 2 * U₁ ^ 2 < W₁ := by nlinarith
        omega
      refine ⟨m, n, U, hm, hn, hU, hnm.symm, ?_, hmW⟩
      rw [hUeq]
      linear_combination hrel.symm
  · have hW1 : W % 2 = 1 := odd_of_odd_pow_four_add_even heq hU1 (by simp [Nat.mul_mod])
    have heq₁ : (U ^ 2) ^ 2 + 2 ^ 2 * p * V ^ 4 = W ^ 2 := by linear_combination heq
    have hcopW : Nat.Coprime W (2 ^ 2 * p * V ^ 4) :=
      coprime_right_of_sq_add_eq_sq heq₁
        ((coprime_two_pow_prime_pow_four hU1 hp hpUV hcop).pow_left 2)
    have hU2_1 : U ^ 2 % 2 = 1 := by have := odd_sq_mod_eight hU1; omega
    obtain ⟨A, B, hA, hB, hAB, hTBA, h4AB, hcopAB⟩ :=
      half_sum_diff_of_sq_add_eq_sq (by positivity) hW1 hU2_1 hcopW heq₁
    have hAB_eq : A * B = p * V ^ 4 := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
      linear_combination h4AB
    obtain ⟨n, m, hn, hm, hnm, hcase⟩ :=
      split_mul_eq_prime_mul_pow_four hp hA hB hcopAB hAB_eq
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
      · have hm_even_dvd : 2 ∣ m ^ 4 := by
          set m₁ := m / 2
          have hm_eq : m = 2 * m₁ := by omega
          refine ⟨8 * m₁ ^ 4, ?_⟩
          calc m ^ 4 = (2 * m₁) ^ 4 := by rw [hm_eq]
            _ = 2 * (8 * m₁ ^ 4) := by ring
        have hn1 : n % 2 = 1 :=
          odd_of_pow_four_dvd_odd (odd_of_coprime_even hcopAB.symm hm_even_dvd) ⟨p, by ring⟩
        obtain ⟨ku, hku⟩ := odd_sq_eq hU1
        obtain ⟨km, hkm⟩ := even_pow_four_eq hm0
        obtain ⟨kp, hkp⟩ := mul_odd_pow_four_eq (p := p) hn1
        rw [hku, hkm, hkp] at hTBA
        omega
      · obtain ⟨ku, hku⟩ := odd_sq_eq hU1
        obtain ⟨km, hkm⟩ := odd_pow_four_eq hm1
        rcases Nat.mod_two_eq_zero_or_one n with hn0 | hn1
        · obtain ⟨kn, hkn⟩ := even_pow_four_eq hn0
          have hpn : p * (16 * kn) = 4 * (4 * p * kn) := by ring
          rw [hku, hkm, hkn, hpn] at hTBA
          omega
        · obtain ⟨kp, hkp⟩ := mul_odd_pow_four_eq (p := p) hn1
          rw [hku, hkm, hkp] at hTBA
          omega
    · have hmW : m < W := by
        have hm4 : m ≤ m ^ 4 := Nat.le_self_pow (by decide : 4 ≠ 0) m
        omega
      exact ⟨m, n, U, hm, hn, hU, hnm.symm, by linear_combination hTBA.symm, hmW⟩

private lemma descent_sq_eq_four_pow_four_add_prime_pow_four {p X a b : ℕ}
    (hp : p.Prime) (hmod : p % 16 = 3 ∨ p % 16 = 11 ∨ p % 16 = 13)
    (ha : 0 < a) (hb : 0 < b) (hX1 : X % 2 = 1) (hcop : Nat.Coprime a b)
    (heq : X ^ 2 = 4 * a ^ 4 + p * b ^ 4) :
    ∃ v u Z₁ : ℕ, 0 < v ∧ 0 < u ∧ 0 < Z₁ ∧ Nat.Coprime v u ∧
      v ^ 4 = p * u ^ 4 + Z₁ ^ 2 ∧ v < X := by
  have hp2 : p ≠ 2 := by omega
  have heq₁ : (2 * a ^ 2) ^ 2 + p * b ^ 4 = X ^ 2 := by linear_combination heq.symm
  have hpar : (X + 2 * a ^ 2) % 2 = 1 := by omega
  have hcopX : Nat.Coprime X (p * b ^ 4) :=
    coprime_sq_of_sq_eq_four_pow_four_add hp hp2 hX1 hcop heq
  obtain ⟨u, v, hu, hv, hu1, hv1, huv, hsub⟩ :=
    split_opp_sq_add_prime_pow_four hp hb hpar hcopX heq₁
  rcases hsub with ⟨hrel, _⟩ | ⟨hrel, _, hv4_eq⟩
  · exact False.elim (four_mul_sq_add_odd_pow_four_ne_prime_mul_pow_four
      (by linear_combination hrel : (2 * a) ^ 2 + v ^ 4 = p * u ^ 4) hv1 hu1 hmod)
  · have hvX : v < X := by
      have hpb_pos : 0 < p * b ^ 4 := mul_pos hp.pos (pow_pos hb 4)
      have h2a2X : 2 * a ^ 2 < X := by nlinarith
      by_contra hvX'
      have hXv : X ≤ v := by omega
      have hX3 : 3 ≤ X := by nlinarith
      have hv3 : 3 ≤ v := by omega
      have hv3_ge : 27 ≤ v ^ 3 := Nat.pow_le_pow_left hv3 3
      have hv4_ge : 27 * X ≤ v ^ 4 := by
        calc 27 * X ≤ 27 * v := Nat.mul_le_mul_left 27 hXv
          _ ≤ v ^ 3 * v := Nat.mul_le_mul_right v hv3_ge
          _ = v ^ 4 := by ring
      omega
    refine ⟨v, u, 2 * a, hv, hu, by omega, huv.symm, ?_, hvX⟩
    linear_combination hrel.symm

private lemma descent_pow_four_eq_prime_pow_four_add_sq {p X Y Z : ℕ}
    (hp : p.Prime) (hmod : p % 16 = 3 ∨ p % 16 = 11 ∨ p % 16 = 13)
    (hX : 0 < X) (hY : 0 < Y) (_hZ : 0 < Z) (hcop : Nat.Coprime X Y)
    (heq : X ^ 4 = p * Y ^ 4 + Z ^ 2) :
    ∃ X₁ Y₁ Z₁ : ℕ, 0 < X₁ ∧ 0 < Y₁ ∧ 0 < Z₁ ∧ Nat.Coprime X₁ Y₁ ∧
      X₁ ^ 4 = p * Y₁ ^ 4 + Z₁ ^ 2 ∧ X₁ < X := by
  have hp_pos : 0 < p := hp.pos
  have hp2 : p ≠ 2 := by omega
  have hp8 : p % 8 = 3 ∨ p % 8 = 5 := by omega
  have hpX : ¬ p ∣ X := not_prime_dvd_of_pow_four_eq_add hp hcop heq
  have hX1 : X % 2 = 1 := by
    by_contra hX0
    have hY1 : Y % 2 = 1 := odd_of_coprime_even hcop (by omega)
    exact not_even_pow_four_eq_odd_pow_four_add_sq heq (by omega) hp8 hY1
  rcases Nat.mod_two_eq_zero_or_one Y with hY0 | hY1
  · set y₁ := Y / 2
    have hy₁ : 0 < y₁ := by omega
    have hYeq : Y = 2 * y₁ := by omega
    have hZ1 : Z % 2 = 1 :=
      odd_of_even_add_odd_sq heq hX1 (by simp [Nat.mul_mod, Nat.pow_mod, hY0])
    have heq₁ : Z ^ 2 + 2 ^ 4 * p * y₁ ^ 4 = (X ^ 2) ^ 2 := by
      rw [hYeq] at heq
      linear_combination heq.symm
    have hcopX2 : Nat.Coprime (X ^ 2) (2 ^ 4 * p * y₁ ^ 4) :=
      (coprime_two_pow_prime_pow_four hX1 hp hpX
        (hcop.of_dvd_right ⟨2, by rw [hYeq, mul_comm]⟩)).pow_left 2
    have hX2_1 : X ^ 2 % 2 = 1 := by have := odd_sq_mod_eight hX1; omega
    obtain ⟨A, B, hA, hB, hAB, _, h4AB, hcopAB⟩ :=
      half_sum_diff_of_sq_add_eq_sq (by positivity) hX2_1 hZ1 hcopX2 heq₁
    have hAB_eq : A * B = 2 ^ 2 * p * y₁ ^ 4 := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
      linear_combination h4AB
    obtain ⟨m, n, hm, hn, hmn, hcase⟩ :=
      split_mul_eq_two_pow_prime_pow_four 2 hp hA hB hcopAB hAB_eq
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hn1 : n % 2 = 1 := odd_of_pow_four_coprime_even hcopAB ⟨2 * p * m ^ 4, by ring⟩
      have heq₂ : (n ^ 2) ^ 2 + 2 ^ 2 * p * m ^ 4 = X ^ 2 := by linear_combination hAB
      have hXm : Nat.Coprime X m := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hg
        obtain ⟨q, hq, hqX, hqm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hg
        have hqn4 : q ∣ n ^ 4 := by
          have hqX2 : q ∣ X ^ 2 := dvd_pow hqX (by decide : 2 ≠ 0)
          have hqpm4 : q ∣ 2 ^ 2 * p * m ^ 4 :=
            dvd_mul_of_dvd_right (dvd_pow hqm (by decide : 4 ≠ 0)) (2 ^ 2 * p)
          rw [← hAB] at hqX2
          exact (Nat.dvd_add_right hqpm4).mp hqX2
        exact hq.not_dvd_one (hmn ▸ Nat.dvd_gcd hqm (hq.dvd_of_dvd_pow hqn4))
      have hcopX : Nat.Coprime X (2 ^ 2 * p * m ^ 4) :=
        coprime_two_pow_prime_pow_four hX1 hp hpX hXm
      have hn2_1 : n ^ 2 % 2 = 1 := by have := odd_sq_mod_eight hn1; omega
      obtain ⟨C, D, hC, hD, hCD, hTDC, h4CD, hcopCD⟩ :=
        half_sum_diff_of_sq_add_eq_sq (by positivity) hX1 hn2_1 hcopX heq₂
      have hCD_eq : C * D = p * m ^ 4 := by
        apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
        linear_combination h4CD
      obtain ⟨u, v, hu, hv, huv, hcase₂⟩ :=
        split_mul_eq_prime_mul_pow_four hp hC hD hcopCD hCD_eq
      rcases hcase₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hm0 : m % 2 = 0 := by
          by_contra hm1
          obtain ⟨kx, hkx⟩ := odd_sq_eq hX1
          obtain ⟨kn, hkn⟩ := odd_pow_four_eq hn1
          obtain ⟨kp, hkp⟩ := four_mul_odd_pow_four_eq (p := p) (u := m) (by omega)
          have hn4_eq : (n ^ 2) ^ 2 = n ^ 4 := by ring
          have h22_eq : 2 ^ 2 * p * m ^ 4 = 4 * p * m ^ 4 := by ring
          rw [hn4_eq, h22_eq, hkx, hkn, hkp] at heq₂
          omega
        have h2CD : 2 ∣ (p * u ^ 4) * v ^ 4 := by
          rw [hCD_eq]
          set m₁ := m / 2
          have hm_eq : m = 2 * m₁ := by omega
          refine ⟨8 * p * m₁ ^ 4, ?_⟩
          calc p * m ^ 4 = p * (2 * m₁) ^ 4 := by rw [hm_eq]
            _ = 2 * (8 * p * m₁ ^ 4) := by ring
        rcases Nat.Prime.dvd_mul Nat.prime_two |>.mp h2CD with h2C | h2D
        · have hv1 : v % 2 = 1 := odd_of_pow_four_coprime_even hcopCD h2C
          have hu0 : u % 2 = 0 :=
            even_of_two_dvd_pow_four ((Nat.prime_two.dvd_mul.mp h2C).resolve_left (by omega))
          obtain ⟨kn, hkn⟩ := odd_sq_eq hn1
          obtain ⟨hv, hhv⟩ := odd_pow_four_eq hv1
          obtain ⟨hu, hhu⟩ := even_pow_four_eq hu0
          have hpu : p * (16 * hu) = 8 * (2 * p * hu) := by ring
          rw [hkn, hhv, hhu, hpu] at hTDC
          omega
        · have hv0 : v % 2 = 0 := even_of_two_dvd_pow_four h2D
          have hu1 : u % 2 = 1 := odd_of_pow_four_dvd_odd
            (odd_of_coprime_even hcopCD.symm h2D) ⟨p, by ring⟩
          obtain ⟨kn, hkn⟩ := odd_sq_eq hn1
          obtain ⟨hv, hhv⟩ := even_pow_four_eq hv0
          obtain ⟨kp, hkp⟩ := mul_odd_pow_four_eq (p := p) hu1
          rw [hkn, hhv, hkp] at hTDC
          omega
      · have hvX : v < X := by
          have hv4 : v ≤ v ^ 4 := Nat.le_self_pow (by decide : 4 ≠ 0) v
          omega
        exact ⟨v, u, n, hv, hu, hn, huv.symm, by linear_combination hTDC.symm, hvX⟩
    · have heq₂ : X ^ 2 = 4 * m ^ 4 + p * n ^ 4 := by linear_combination hAB.symm
      exact descent_sq_eq_four_pow_four_add_prime_pow_four hp hmod hm hn hX1 hmn heq₂
    · have heq₂ : X ^ 2 = 4 * n ^ 4 + p * m ^ 4 := by linear_combination hAB.symm
      exact descent_sq_eq_four_pow_four_add_prime_pow_four hp hmod hn hm hX1 hmn.symm heq₂
    · have heq₂ : m ^ 4 + 4 * p * n ^ 4 = X ^ 2 := by linear_combination hAB
      exact descent_pow_four_add_four_prime_pow_four hp hmod hm hn hX hmn heq₂
  · have hZ0 : Z % 2 = 0 := by
      by_contra hZ1
      obtain ⟨kx, hkx⟩ := odd_pow_four_eq hX1
      obtain ⟨kp, hkp⟩ := mul_odd_pow_four_eq (p := p) hY1
      obtain ⟨kz, hkz⟩ := odd_sq_eq (a := Z) (by omega)
      rw [hkx, hkp, hkz] at heq
      omega
    have heq₁ : Z ^ 2 + p * Y ^ 4 = (X ^ 2) ^ 2 := by linear_combination heq.symm
    have hpar : (X ^ 2 + Z) % 2 = 1 := by
      have := odd_sq_mod_eight hX1
      omega
    have hcopX2 : Nat.Coprime (X ^ 2) (p * Y ^ 4) :=
      ((coprime_of_not_prime_dvd hp hpX).mul_right (hcop.pow_right 4)).pow_left 2
    obtain ⟨u, v, hu, hv, hu1, hv1, _, hsub⟩ :=
      split_opp_sq_add_prime_pow_four hp hY hpar hcopX2 heq₁
    rcases hsub with ⟨_, hsum⟩ | ⟨_, hsum, _⟩
    · exact False.elim (two_mul_sq_ne_prime_pow_four_add_pow_four hsum.symm hX1 hu1 hv1 hmod)
    · exact False.elim (two_mul_sq_ne_prime_pow_four_add_pow_four
        (by linear_combination hsum.symm : 2 * X ^ 2 = p * u ^ 4 + v ^ 4) hX1 hu1 hv1 hmod)

private lemma no_nat_sol_pow_four_eq_prime_pow_four_add_sq {p : ℕ} (hp : p.Prime)
    (hmod : p % 16 = 3 ∨ p % 16 = 11 ∨ p % 16 = 13) :
    ∀ X Y Z : ℕ, 0 < X → 0 < Y → 0 < Z → Nat.Coprime X Y → X ^ 4 ≠ p * Y ^ 4 + Z ^ 2 := by
  intro X
  induction X using Nat.strong_induction_on with
  | ind X ih =>
    intro Y Z hX hY hZ hcop heq
    obtain ⟨X₁, Y₁, Z₁, hX₁, hY₁, hZ₁, hcop₁, heq₁, hlt⟩ :=
      descent_pow_four_eq_prime_pow_four_add_sq hp hmod hX hY hZ hcop heq
    exact ih X₁ hlt Y₁ Z₁ hX₁ hY₁ hZ₁ hcop₁ heq₁

private lemma no_nat_sol_pow_four_add_four_prime_pow_four {p : ℕ} (hp : p.Prime)
    (hmod : p % 16 = 3 ∨ p % 16 = 11 ∨ p % 16 = 13) :
    ∀ U V W : ℕ, 0 < U → 0 < V → 0 < W → Nat.Coprime U V →
      U ^ 4 + 4 * p * V ^ 4 ≠ W ^ 2 := by
  intro U V W hU hV hW hcop heq
  obtain ⟨m, n, Z₁, hm, hn, hZ₁, hcop₁, heq₁, _⟩ :=
    descent_pow_four_add_four_prime_pow_four hp hmod hU hV hW hcop heq
  exact no_nat_sol_pow_four_eq_prime_pow_four_add_sq hp hmod m n Z₁ hm hn hZ₁ hcop₁ heq₁

/-- Shows that for any prime `p ≡ 3, 11, 13 (mod 16)`, neither `x ^ 4 + 4 * p * y ^ 4 = z ^ 2`
nor `x ^ 4 - p * y ^ 4 = z ^ 2` has a non-trivial rational solution (`x = 0 ∨ y = 0`). -/
theorem no_nontrivial_rat_sol_X4_add_4pY4_and_sub_pY4_eq_Z2 {p : ℕ} (hp : p.Prime)
    (hmod : p % 16 = 3 ∨ p % 16 = 11 ∨ p % 16 = 13) :
    (∀ x y z : ℚ, x ^ 4 + 4 * (p : ℚ) * y ^ 4 = z ^ 2 → x = 0 ∨ y = 0) ∧
      (∀ x y z : ℚ, x ^ 4 - (p : ℚ) * y ^ 4 = z ^ 2 → x = 0 ∨ y = 0) := by
  refine ⟨?_, ?_⟩
  · intro x y z h
    by_contra hxy
    push Not at hxy
    obtain ⟨hx, hy⟩ := hxy
    have h' : x ^ 4 + ((4 * p : ℕ) : ℚ) * y ^ 4 = z ^ 2 := by
      push_cast
      linear_combination h
    obtain ⟨U, V, W, hU, hV, hW, hcop, heq⟩ :=
      rat_quartic_pos_to_coprime_nat (mul_pos (by decide) hp.pos) hx hy h'
    exact no_nat_sol_pow_four_add_four_prime_pow_four hp hmod U V W hU hV hW hcop
      (by linear_combination heq)
  · intro x y z h
    by_contra hxy
    push Not at hxy
    obtain ⟨hx, hy⟩ := hxy
    have h' : x ^ 4 + (-(p : ℤ) : ℚ) * y ^ 4 = z ^ 2 := by
      push_cast
      linear_combination h
    have hz : z ≠ 0 := by
      intro hz0
      rw [hz0, zero_pow (by decide : 2 ≠ 0)] at h
      set q : ℚ := x / y
      have hq4 : q ^ 4 = (p : ℚ) := by
        dsimp only [q]
        field_simp
        linear_combination h
      have hqden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
      have hqnum : (q.num : ℚ) ^ 4 = (p : ℚ) * (q.den : ℚ) ^ 4 := by
        rw [← q.num_div_den] at hq4
        field_simp at hq4
        linear_combination hq4
      have hnat_q : q.num.natAbs ^ 4 = p * q.den ^ 4 := by
        have hint_q : (q.num.natAbs : ℤ) ^ 4 = (p : ℤ) * (q.den : ℤ) ^ 4 := by
          have h1 : (q.num.natAbs : ℤ) ^ 4 = q.num ^ 4 := by
            calc (q.num.natAbs : ℤ) ^ 4 = ((q.num.natAbs : ℤ) ^ 2) ^ 2 := by ring
              _ = (q.num ^ 2) ^ 2 := by rw [Int.natAbs_sq]
              _ = q.num ^ 4 := by ring
          rw [h1]
          exact_mod_cast hqnum
        exact_mod_cast hint_q
      have hp_num : p ∣ q.num.natAbs := hp.dvd_of_dvd_pow ⟨q.den ^ 4, hnat_q⟩
      obtain ⟨k, hk⟩ := hp_num
      have hp_den4 : p ∣ q.den ^ 4 := ⟨p ^ 2 * k ^ 4, mul_left_cancel₀ hp.ne_zero (by
        rw [hk] at hnat_q
        linear_combination hnat_q.symm)⟩
      exact hp.not_dvd_one (q.reduced ▸ Nat.dvd_gcd ⟨k, hk⟩ (hp.dvd_of_dvd_pow hp_den4))
    obtain ⟨X, Y, Z, hX, hY, hZ_imp, hcop, heq⟩ :=
      rat_quartic_eq_sq_to_coprime_nat_core (-(p : ℤ)) hx hy h'
    have hnat : X ^ 4 = p * Y ^ 4 + Z ^ 2 := by
      zify
      linear_combination heq
    exact no_nat_sol_pow_four_eq_prime_pow_four_add_sq hp hmod X Y Z hX hY (hZ_imp hz) hcop hnat

end Papers.arxiv_2409_16206
