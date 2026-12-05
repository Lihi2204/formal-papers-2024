module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Peralta Castro, "The Evolution of
   Cryptography through Number Theory", arXiv:2411.14451, https://arxiv.org/abs/2411.14451.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.Divisors
import Mathlib.FieldTheory.Finite.Basic

/-!
# Number-Theoretic Foundations for Cryptography

Formalization of the elementary number theory developed in Fernando Peralta Castro, *"The
Evolution of Cryptography through Number Theory"* (`arXiv:2411.14451`, `paper.md:27, 80–108`,
Equations (6)–(8)):

* Primes and composites (`paper.md:27`): characterization of primes via divisors and of
  composite integers `> 1` via nontrivial factorizations.
* Coprimality and GCD (`paper.md:80`): equivalence with trivial common divisors, plus the worked
  example `gcd(18, 35) = 1`.
* Euclidean algorithm (`paper.md:81–97`, Equation (6)): Euclidean division invariant, strict
  remainder vs. non-strict `r ≤ b` stall counterexample, polynomial-time termination via
  `Turing.MultiTapeTM.BinaryGcd` from `CslibFrontier`, and the four-step trace for `(270, 192)`.
* Euler's totient function & theorem (`paper.md:97–104`, Equation (7)):
  `φ(p * q) = φ(p) * φ(q) = (p - 1) * (q - 1)` for distinct primes `p ≠ q`, compiling disproof
  when `p = q` (`φ(2 * 2) = 2 ≠ 1`), compiling disproof of the literal `gcd(e * n, e) = 1`
  misprint (`paper.md:104`), and Euler's totient theorem `x ^ φ(n) ≡ 1 [MOD n]`.
* Extended Euclidean algorithm & modular inverse (`paper.md:80, 104–108`, Equation (8)):
  Bézout's identity, polynomial-time modular inverse via `BinaryGcd.modInv`, and complete
  congruence characterization of all valid modular inverses `d`.

## Main results

* `Papers.arxiv_2411_14451.composite_iff_exists_mul`,
  `Papers.arxiv_2411_14451.coprime_example_18_35`: prime/composite dichotomy and coprimality.
* `Papers.arxiv_2411_14451.euclidean_algorithm_terminates`,
  `Papers.arxiv_2411_14451.euclidean_algorithm_polyTime`,
  `Papers.arxiv_2411_14451.euclidean_example_270_192`,
  `Papers.arxiv_2411_14451.euclidean_example_270_192_trace`: Euclidean algorithm correctness,
  efficiency, and worked trace.
* `Papers.arxiv_2411_14451.totient_mul_primes_eq`,
  `Papers.arxiv_2411_14451.totient_prime_sq_ne`: Equation (7) and its distinctness sharpness.
* `Papers.arxiv_2411_14451.euler_totient_theorem`: Euler's totient theorem.
* `Papers.arxiv_2411_14451.bezout_identity`,
  `Papers.arxiv_2411_14451.extended_euclid_modInv_spec`,
  `Papers.arxiv_2411_14451.extended_euclid_modInv_polyTime`,
  `Papers.arxiv_2411_14451.modInv_solution_iff`: Equation (8) modular inverse characterization.
-/

public section

namespace Papers.arxiv_2411_14451

open Turing.MultiTapeTM

/-! ### Primes, composites, and coprimality -/

/-- Prime characterization (`paper.md:27`): `p` is prime if and only if `p > 1` and its only
divisors in `ℕ` are `1` and `p`. -/
theorem prime_iff_one_lt_and_divisors (p : ℕ) :
    p.Prime ↔ 1 < p ∧ ∀ d : ℕ, d ∣ p → d = 1 ∨ d = p := by
  rw [Nat.prime_def]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩⟩

/-- Composite characterization (`paper.md:27`): an integer `n > 1` is non-prime (composite) if
and only if it factors as `a * b = n` with `1 < a` and `1 < b`. -/
theorem composite_iff_exists_mul {n : ℕ} (hn : 1 < n) :
    ¬ n.Prime ↔ ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ a * b = n := by
  constructor
  · intro hnp
    rw [Nat.prime_def_lt'] at hnp
    push Not at hnp
    obtain ⟨a, ha2, han, ⟨b, rfl⟩⟩ := hnp (by omega)
    have hb1 : 1 < b := by
      rcases Nat.lt_or_ge 1 b with h | h
      · exact h
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with rfl | rfl <;> omega
    exact ⟨a, b, by omega, hb1, rfl⟩
  · rintro ⟨a, b, ha, hb, rfl⟩ hp
    rcases hp.eq_one_or_self_of_dvd a (dvd_mul_right a b) with rfl | h
    · omega
    · have : a * 1 < a * b := Nat.mul_lt_mul_of_pos_left hb (by omega)
      omega

/-- Coprimality characterization (`paper.md:80`): two natural numbers are coprime (`gcd a b = 1`)
if and only if `1` is their only common divisor. -/
theorem coprime_iff_common_divisors_eq_one (a b : ℕ) :
    Nat.Coprime a b ↔ ∀ d : ℕ, d ∣ a → d ∣ b → d = 1 := by
  refine ⟨fun h d hda hdb ↦ Nat.dvd_one.mp (h ▸ Nat.dvd_gcd hda hdb), fun h ↦ ?_⟩
  exact h (Nat.gcd a b) (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)

/-- Worked coprimality example (`paper.md:80`): `18` and `35` have divisors
`{1, 2, 3, 6, 9, 18}` and `{1, 5, 7, 35}` intersecting solely at `{1}`, so `gcd(18, 35) = 1`. -/
theorem coprime_example_18_35 :
    Nat.Coprime 18 35 ∧
      Nat.gcd 18 35 = 1 ∧
      Nat.divisors 18 = {1, 2, 3, 6, 9, 18} ∧
      Nat.divisors 35 = {1, 5, 7, 35} ∧
      Nat.divisors 18 ∩ Nat.divisors 35 = {1} := by
  decide

/-! ### The Euclidean Algorithm (Equation (6)) -/

/-- One step of the Euclidean algorithm (`paper.md:84–85`, Equation (6)): for `0 < b`,
Euclidean division yields `a = b * q + r` with strict remainder `0 ≤ r < b` and preserves
`gcd(a, b) = gcd(b, r)`. -/
theorem euclidean_division_step (a : ℕ) {b : ℕ} (hb : 0 < b) :
    a = b * (a / b) + a % b ∧ a % b < b ∧ Nat.gcd a b = Nat.gcd b (a % b) :=
  ⟨(Nat.div_add_mod a b).symm, Nat.mod_lt a hb, by rw [Nat.gcd_comm a b, Nat.gcd_rec, Nat.gcd_comm]⟩

/-- Sharpness note on Equation (6) (`paper.md:84–85`): relaxing the Euclidean remainder bound
from strict `0 ≤ r < b` to non-strict `0 ≤ r ≤ b` allows the stationary decomposition
`b = b * 0 + b` (for example `6 = 6 * 0 + 6`), where the remainder fails to decrease. -/
theorem euclidean_nonstrict_bound_stall :
    ∃ a b q r : ℕ, 0 < b ∧ a = b * q + r ∧ r ≤ b ∧ ¬ r < b :=
  ⟨6, 6, 0, 6, by decide, by decide, by decide, by decide⟩

/-- Correctness and termination of the iterative Euclidean algorithm (`BinaryGcd.gcdStep`),
directly recalling `CslibFrontier`'s `Turing.MultiTapeTM.BinaryGcd.iterate_gcdStep_eq`. -/
theorem euclidean_algorithm_terminates (p : ℕ × ℕ) :
    BinaryGcd.gcdStep^[BinaryGcd.gcdCount p] p = (Nat.gcd p.1 p.2, 0) :=
  BinaryGcd.iterate_gcdStep_eq p

/-- Polynomial-time computability of the Euclidean GCD algorithm, directly recalling
`CslibFrontier`'s `Turing.MultiTapeTM.ComputableInPolyTime.binary_gcd`. -/
theorem euclidean_algorithm_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ Nat.gcd p.1 p.2)
      (encPair encNat encNat) encNat :=
  ComputableInPolyTime.binary_gcd

/-- Worked Euclidean algorithm example (`paper.md:90–97`): the four division steps computing
`gcd(270, 192) = 6`. -/
theorem euclidean_example_270_192 :
    270 = 1 * 192 + 78 ∧
      192 = 2 * 78 + 36 ∧
      78 = 2 * 36 + 6 ∧
      36 = 6 * 6 + 0 ∧
      Nat.gcd 270 192 = 6 := by
  decide

/-- Exact `BinaryGcd.gcdStep` trace of the paper's `(270, 192)` example (`paper.md:90–97`),
reaching `(6, 0)` in four iterations. -/
theorem euclidean_example_270_192_trace :
    BinaryGcd.gcdStep (270, 192) = (192, 78) ∧
      BinaryGcd.gcdStep (192, 78) = (78, 36) ∧
      BinaryGcd.gcdStep (78, 36) = (36, 6) ∧
      BinaryGcd.gcdStep (36, 6) = (6, 0) ∧
      BinaryGcd.gcdStep^[4] (270, 192) = (6, 0) := by
  decide

/-! ### Euler's Totient Function and Theorem (Equation (7)) -/

/-- Equation (7) (`paper.md:98–102`): for distinct primes `p ≠ q`, Euler's totient satisfies
`φ(p * q) = φ(p) * φ(q) = (p - 1) * (q - 1)`. -/
theorem totient_mul_primes_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Nat.totient (p * q) = Nat.totient p * Nat.totient q ∧
      Nat.totient (p * q) = (p - 1) * (q - 1) := by
  have hmul : Nat.totient (p * q) = Nat.totient p * Nat.totient q :=
    Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hpq)
  exact ⟨hmul, by rw [hmul, Nat.totient_prime hp, Nat.totient_prime hq]⟩

/-- Distinctness sharpness for Equation (7) (`paper.md:98–102`): if `p = q` is any prime, then
`φ(p * p) = p * (p - 1) ≠ (p - 1) * (p - 1)`, refuting the literal statement without `p ≠ q`. -/
theorem totient_prime_sq_ne {p : ℕ} (hp : p.Prime) :
    Nat.totient (p * p) ≠ (p - 1) * (p - 1) := by
  rw [← sq, Nat.totient_prime_pow hp (by decide : 0 < 2)]
  have hp2 : 2 ≤ p := hp.two_le
  have hlt : (p - 1) * (p - 1) < p * (p - 1) :=
    Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  simpa using hlt.ne'

/-- Concrete counterexample to the literal Equation (7) without `p ≠ q` (`paper.md:98–102`):
for `p = q = 2`, both are prime yet `φ(2 * 2) = 2 ≠ 1 = (2 - 1) * (2 - 1)`. -/
theorem totient_eq7_counterexample_two :
    Nat.Prime 2 ∧ Nat.totient (2 * 2) ≠ (2 - 1) * (2 - 1) :=
  ⟨Nat.prime_two, totient_prime_sq_ne Nat.prime_two⟩

/-- Disproof of the literal `gcd(e * n, e) = 1` misprint on `paper.md:104`: for every `e > 1`
and every `n : ℕ`, `gcd(e * n, e) = e ≠ 1` (the intended condition is `gcd(e, φ(n)) = 1`,
as stated in Step 4a on `paper.md:76`). -/
theorem gcd_mul_self_ne_one {e : ℕ} (n : ℕ) (he : 1 < e) :
    Nat.gcd (e * n) e ≠ 1 := by
  rw [Nat.gcd_eq_right (dvd_mul_right e n)]
  omega

/-- Euler's totient theorem (`paper.md:68, 97`): if `gcd(x, n) = 1`, then
`x ^ φ(n) ≡ 1 [MOD n]`. -/
theorem euler_totient_theorem {x n : ℕ} (hcop : Nat.Coprime x n) :
    x ^ Nat.totient n ≡ 1 [MOD n] :=
  Nat.ModEq.pow_totient hcop

/-! ### Extended Euclidean Algorithm and Modular Inverse (Equation (8)) -/

/-- Bézout's identity for the extended Euclidean algorithm (`paper.md:104`). -/
theorem bezout_identity (a b : ℕ) :
    (Nat.gcd a b : ℤ) = a * Nat.gcdA a b + b * Nat.gcdB a b :=
  Nat.gcd_eq_gcd_ab a b

/-- Equation (8) (`paper.md:80, 104–108`): for `0 < m` and `Nat.Coprime e m`, the unsigned
extended Euclidean algorithm `BinaryGcd.modInv e m` produces a modular inverse `d < m` with
`e * d ≡ 1 [MOD m]`. -/
theorem extended_euclid_modInv_spec {e m : ℕ} (hm : 0 < m) (hcop : Nat.Coprime e m) :
    e * BinaryGcd.modInv e m ≡ 1 [MOD m] ∧ BinaryGcd.modInv e m < m :=
  ⟨BinaryGcd.mul_modInv_modEq_one hm hcop, BinaryGcd.modInv_lt hm⟩

/-- Polynomial-time computability of the extended Euclidean modular inverse, directly
recalling `CslibFrontier`'s `Turing.MultiTapeTM.ComputableInPolyTime.binary_modInv`. -/
theorem extended_euclid_modInv_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ BinaryGcd.modInv p.1 p.2)
      (encPair encNat encNat) encNat :=
  ComputableInPolyTime.binary_modInv

/-- Complete congruence characterization of all private exponents solving Equation (8):
when `0 < m` and `Nat.Coprime e m`, `e * d ≡ 1 [MOD m]` holds if and only if
`d ≡ BinaryGcd.modInv e m [MOD m]`. -/
theorem modInv_solution_iff {e d m : ℕ} (hm : 0 < m) (hcop : Nat.Coprime e m) :
    e * d ≡ 1 [MOD m] ↔ d ≡ BinaryGcd.modInv e m [MOD m] := by
  have hinv := BinaryGcd.mul_modInv_modEq_one hm hcop
  constructor
  · intro hd
    have hmul : e * d ≡ e * BinaryGcd.modInv e m [MOD m] := hd.trans hinv.symm
    exact Nat.ModEq.cancel_left_of_coprime hcop.symm hmul
  · intro hd
    exact (hd.mul_left e).trans hinv

end Papers.arxiv_2411_14451
