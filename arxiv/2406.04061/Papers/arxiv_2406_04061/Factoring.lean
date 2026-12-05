module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Víctor Dieulefait, Jorge Urróz,
   "Computing $φ(N)$ for an RSA module with a single quantum query", arXiv:2406.04061,
   https://arxiv.org/abs/2406.04061. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Totient

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2: Explicit Formulas for `φ(N)` and Factoring

Formalization of Section 2 (`sec:factoring`, `main.tex` L136–225) of Dieulefait and Urróz,
*Computing $\varphi(N)$ for an RSA module with a single quantum query* (`arXiv:2406.04061`),
proved unconditionally under standard Lean axioms with multi-tape Turing machine polynomial-time
computability certificates from `CslibFrontier`.

## Main definitions

- `recoverFactorsFromSum`: recovers `(min p q, max p q)` from `N = p * q` and `B = p + q`.
- `recoverFactors`: recovers `(p, q)` from `N = p * q` and `φ(N)`.
- `phiFromLargeDivisor` / `factorFromLargeDivisor`: Theorem 2.1 (`th:squareroot`) and
  Corollary 2.2 (`th:laphi`).
- `sumFromGcd` / `factorFromGcd`: Theorem 2.3 (`th:gcd`).
- `phiFromRSAInverse` / `factorFromRSAInverse`: Theorem 2.5 and Corollary 2.6.

## Main results

- `totient_eq_of_large_divisor`, `factorFromLargeDivisor_eq`,
  `computableInPolyTime_factorFromLargeDivisor`: Corollary 2.2 (`th:laphi`) and
  Theorem 2.1 (`th:squareroot`).
- `sumFromGcd_eq`, `factorFromGcd_eq`, `computableInPolyTime_factorFromGcd`:
  Theorem 2.3 (`th:gcd`) and Remark 2.4 (`factorFromGcd_of_same_bits`).
- `rsa_inverse_formula_counterexample_e_eq_one`: shows that `e = 1, d = 1` satisfies every
  literal hypothesis of Theorem 2.5 / Corollary 2.6 while yielding `0 ≠ φ(N)`.
- `totient_eq_of_rsa_inverse`, `factorFromRSAInverse_eq`,
  `computableInPolyTime_factorFromRSAInverse`: Theorem 2.5 and Corollary 2.6 under the sharp
  hypothesis `1 < e`.
-/

public section

namespace Papers.arxiv_2406_04061

open Turing.MultiTapeTM

/-! ### Quadratic Recovery of `p` and `q` from `N = p * q` and `p + q` or `φ(N)` -/

/-- Recover the ordered factor pair `(min p q, max p q)` from `N = p * q` and `B = p + q`
via the quadratic formula `((B - √(B^2 - 4N)) / 2, (B + √(B^2 - 4N)) / 2)`
(`main.tex` L137–140). -/
@[expose]
def recoverFactorsFromSum (N B : ℕ) : ℕ × ℕ :=
  let s := Nat.sqrt (B * B - 4 * N)
  ((B - s) / 2, (B + s) / 2)

/-- Recover the ordered prime factors `(p, q)` of an RSA modulus `N = p * q` from `N` and `φ(N)`
by forming `B = N + 1 - φ(N) = p + q` and solving `x^2 - Bx + N = 0` (`main.tex` L137–140). -/
@[expose]
def recoverFactors (N phi : ℕ) : ℕ × ℕ :=
  recoverFactorsFromSum N (N + 1 - phi)

/-- Exact recovery of `(min p q, max p q)` from `p * q` and `p + q`. -/
theorem recoverFactorsFromSum_eq (p q : ℕ) :
    recoverFactorsFromSum (p * q) (p + q) = (min p q, max p q) := by
  unfold recoverFactorsFromSum
  have hsq : (p + q) * (p + q) - 4 * (p * q) = (max p q - min p q) * (max p q - min p q) := by
    rcases le_total p q with h | h
    · rw [min_eq_left h, max_eq_right h]
      have h4 : 4 * (p * q) ≤ (p + q) * (p + q) := by nlinarith
      zify [h, h4]
      ring
    · rw [min_eq_right h, max_eq_left h]
      have h4 : 4 * (p * q) ≤ (p + q) * (p + q) := by nlinarith
      zify [h, h4]
      ring
  dsimp only
  rw [hsq, Nat.sqrt_eq]
  rcases le_total p q with h | h
  · rw [min_eq_left h, max_eq_right h]
    ext <;> omega
  · rw [min_eq_right h, max_eq_left h]
    ext <;> omega

/-- Exact recovery of `(p, q)` from `N = p * q` and `φ(N)` when `p < q` are primes. -/
theorem recoverFactors_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    recoverFactors (p * q) (p * q).totient = (p, q) := by
  unfold recoverFactors
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq.ne
  have hphi : (p * q).totient = (p - 1) * (q - 1) := by
    rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq]
  have hp1 : 1 ≤ p := hp.one_le
  have hq1 : 1 ≤ q := hq.one_le
  have hB : p * q + 1 - (p * q).totient = p + q := by
    rw [hphi]
    have hle : (p - 1) * (q - 1) ≤ p * q + 1 := by
      have h1 : p - 1 ≤ p := Nat.sub_le p 1
      have h2 : q - 1 ≤ q := Nat.sub_le q 1
      nlinarith
    zify [hle, hp1, hq1]
    ring
  rw [hB, recoverFactorsFromSum_eq, min_eq_left hpq.le, max_eq_right hpq.le]

/-- Compositional polynomial-time helper for `recoverFactorsFromSum`. -/
theorem computableInPolyTime_recoverFactorsFromSum' {α : Type} {input : α ↪ List Bool}
    {fN fB : α → ℕ} (hN : ComputableInPolyTime fN input encNat)
    (hB : ComputableInPolyTime fB input encNat) :
    ComputableInPolyTime (fun x ↦ recoverFactorsFromSum (fN x) (fB x))
      input (encPair encNat encNat) := by
  have hBsq : ComputableInPolyTime (fun x ↦ fB x * fB x) input encNat :=
    ComputableInPolyTime.binary_mul' hB hB
  have h4N : ComputableInPolyTime (fun x ↦ 4 * fN x) input encNat :=
    ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 4) hN
  have hdisc : ComputableInPolyTime (fun x ↦ fB x * fB x - 4 * fN x) input encNat :=
    ComputableInPolyTime.binary_sub' hBsq h4N
  have hs : ComputableInPolyTime (fun x ↦ Nat.sqrt (fB x * fB x - 4 * fN x)) input encNat :=
    ComputableInPolyTime.binary_sqrt' hdisc
  have hlo : ComputableInPolyTime (fun x ↦ (fB x - Nat.sqrt (fB x * fB x - 4 * fN x)) / 2)
      input encNat :=
    ComputableInPolyTime.binary_div' (ComputableInPolyTime.binary_sub' hB hs)
      (ComputableInPolyTime.const 2)
  have hhi : ComputableInPolyTime (fun x ↦ (fB x + Nat.sqrt (fB x * fB x - 4 * fN x)) / 2)
      input encNat :=
    ComputableInPolyTime.binary_div' (ComputableInPolyTime.binary_add' hB hs)
      (ComputableInPolyTime.const 2)
  exact ComputableInPolyTime.pair hlo hhi

/-- Compositional polynomial-time helper for `recoverFactors`. -/
theorem computableInPolyTime_recoverFactors' {α : Type} {input : α ↪ List Bool}
    {fN fphi : α → ℕ} (hN : ComputableInPolyTime fN input encNat)
    (hphi : ComputableInPolyTime fphi input encNat) :
    ComputableInPolyTime (fun x ↦ recoverFactors (fN x) (fphi x))
      input (encPair encNat encNat) := by
  have hB : ComputableInPolyTime (fun x ↦ fN x + 1 - fphi x) input encNat :=
    ComputableInPolyTime.binary_sub'
      (ComputableInPolyTime.binary_add' hN (ComputableInPolyTime.const 1)) hphi
  exact computableInPolyTime_recoverFactorsFromSum' hN hB

/-- `recoverFactorsFromSum` is computable in polynomial time on binary-encoded inputs. -/
theorem computableInPolyTime_recoverFactorsFromSum :
    ComputableInPolyTime (fun x : ℕ × ℕ ↦ recoverFactorsFromSum x.1 x.2)
      (encPair encNat encNat) (encPair encNat encNat) :=
  computableInPolyTime_recoverFactorsFromSum' (ComputableInPolyTime.fst encNat encNat)
    (ComputableInPolyTime.snd encNat encNat)

/-- `recoverFactors` is computable in polynomial time on binary-encoded `(N, φ(N))`. -/
theorem computableInPolyTime_recoverFactors :
    ComputableInPolyTime (fun x : ℕ × ℕ ↦ recoverFactors x.1 x.2)
      (encPair encNat encNat) (encPair encNat encNat) :=
  computableInPolyTime_recoverFactors' (ComputableInPolyTime.fst encNat encNat)
    (ComputableInPolyTime.snd encNat encNat)

/-! ### Theorem 2.1 (`th:squareroot`) and Corollary 2.2 (`th:laphi`) -/

/-- Explicit totient formula `⌊(N + 1) / D⌋ * D` from a large divisor `D` of `φ(N)`
(Corollary 2.2 / `th:laphi`, `main.tex` L172–177). -/
@[expose]
def phiFromLargeDivisor (N D : ℕ) : ℕ :=
  ((N + 1) / D) * D

/-- Factoring algorithm for Theorem 2.1 (`th:squareroot`, `main.tex` L147–149): compute
`φ(N) = ⌊(N + 1) / D⌋ * D` and solve the quadratic system for `(p, q)`. -/
@[expose]
def factorFromLargeDivisor (N D : ℕ) : ℕ × ℕ :=
  recoverFactors N (phiFromLargeDivisor N D)

/-- Core quotient identity of Theorem 2.1 (`main.tex` L151–165): whenever
`D * X = (p - 1) * (q - 1)` and `p + q < D`, we have `(p * q + 1) / D = X`. -/
theorem div_add_one_eq_of_sum_lt {p q D X : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hDX : D * X = (p - 1) * (q - 1)) (hsum : p + q < D) :
    (p * q + 1) / D = X := by
  have hN1 : p * q + 1 = p + q + D * X := by
    rw [hDX]
    zify [hp, hq]
    ring
  have hDpos : 0 < D := by omega
  rw [hN1, Nat.add_mul_div_left _ _ hDpos, Nat.div_eq_of_lt hsum, zero_add]

/-- **Corollary 2.2 (`th:laphi`, `main.tex` L172–177):**
If `p < q ≤ 2^L` are primes, `N = p * q`, `D * X = (p - 1) * (q - 1)`, and `D ≥ 2^(L + 1)`,
then `φ(N) = ⌊(N + 1) / D⌋ * D`. -/
theorem totient_eq_of_large_divisor {p q L D X : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hqL : q ≤ 2 ^ L) (hDX : D * X = (p - 1) * (q - 1))
    (hD : 2 ^ (L + 1) ≤ D) :
    (p * q).totient = phiFromLargeDivisor (p * q) D := by
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq.ne
  have hphi : (p * q).totient = (p - 1) * (q - 1) := by
    rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq]
  have hsum : p + q < D := by
    have : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by ring
    omega
  unfold phiFromLargeDivisor
  rw [div_add_one_eq_of_sum_lt hp.one_le hq.one_le hDX hsum, mul_comm X D, hDX, hphi]

/-- Real-floor form of **Corollary 2.2 (`th:laphi`)**:
`(φ(N) : ℝ) = (⌊((N + 1 : ℕ) : ℝ) / (D : ℝ)⌋ : ℝ) * (D : ℝ)`. -/
theorem totient_eq_floor_mul_of_large_divisor {p q L D X : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hqL : q ≤ 2 ^ L) (hDX : D * X = (p - 1) * (q - 1))
    (hD : 2 ^ (L + 1) ≤ D) :
    ((p * q).totient : ℝ) = (⌊((p * q + 1 : ℕ) : ℝ) / (D : ℝ)⌋ : ℝ) * (D : ℝ) := by
  have hsum : p + q < D := by
    have : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by ring
    omega
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hN1 : ((p * q + 1 : ℕ) : ℝ) = (X : ℝ) * (D : ℝ) + ((p + q : ℕ) : ℝ) := by
    have hNat : p * q + 1 = X * D + (p + q) := by
      have hNat' : p * q + 1 = p + q + D * X := by
        rw [hDX]
        zify [hp.one_le, hq.one_le]
        ring
      linarith
    exact_mod_cast hNat
  have hdiv : ((p * q + 1 : ℕ) : ℝ) / (D : ℝ) = (X : ℝ) + ((p + q : ℕ) : ℝ) / (D : ℝ) := by
    rw [hN1, add_div, mul_div_cancel_right₀ _ hDpos.ne']
  have hfrac_nonneg : 0 ≤ ((p + q : ℕ) : ℝ) / (D : ℝ) := by positivity
  have hfrac_lt : ((p + q : ℕ) : ℝ) / (D : ℝ) < 1 := by
    rw [div_lt_one hDpos]
    exact_mod_cast hsum
  have hfloor : ⌊((p * q + 1 : ℕ) : ℝ) / (D : ℝ)⌋ = (X : ℤ) := by
    rw [hdiv, Int.floor_eq_iff]
    constructor
    · simp only [Int.cast_natCast]
      linarith
    · simp only [Int.cast_natCast]
      linarith
  have htot := totient_eq_of_large_divisor hp hq hpq hqL hDX hD
  have hqeq := div_add_one_eq_of_sum_lt hp.one_le hq.one_le hDX hsum
  rw [hfloor]
  push_cast
  have htot_eq : (p * q).totient = X * D := by
    simpa [phiFromLargeDivisor, hqeq] using htot
  exact_mod_cast htot_eq

/-- **Theorem 2.1 (`th:squareroot`, `main.tex` L147–149), correctness:**
Given `N = p * q` with primes `p < q ≤ 2^L` and `D ≥ 2^(L + 1)` dividing `(p - 1) * (q - 1)`,
`factorFromLargeDivisor N D` recovers `(p, q)`. -/
theorem factorFromLargeDivisor_eq {p q L D X : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hqL : q ≤ 2 ^ L) (hDX : D * X = (p - 1) * (q - 1))
    (hD : 2 ^ (L + 1) ≤ D) :
    factorFromLargeDivisor (p * q) D = (p, q) := by
  unfold factorFromLargeDivisor
  rw [← totient_eq_of_large_divisor hp hq hpq hqL hDX hD, recoverFactors_eq hp hq hpq]

/-- Compositional polynomial-time helper for `phiFromLargeDivisor`. -/
theorem computableInPolyTime_phiFromLargeDivisor' {α : Type} {input : α ↪ List Bool}
    {fN fD : α → ℕ} (hN : ComputableInPolyTime fN input encNat)
    (hD : ComputableInPolyTime fD input encNat) :
    ComputableInPolyTime (fun x ↦ phiFromLargeDivisor (fN x) (fD x)) input encNat := by
  unfold phiFromLargeDivisor
  exact ComputableInPolyTime.binary_mul'
    (ComputableInPolyTime.binary_div'
      (ComputableInPolyTime.binary_add' hN (ComputableInPolyTime.const 1)) hD) hD

/-- **Theorem 2.1 (`th:squareroot`), polynomial-time complexity:**
`factorFromLargeDivisor` is computable in polynomial time on binary-encoded `(N, D)`. -/
theorem computableInPolyTime_factorFromLargeDivisor :
    ComputableInPolyTime (fun x : ℕ × ℕ ↦ factorFromLargeDivisor x.1 x.2)
      (encPair encNat encNat) (encPair encNat encNat) := by
  have hN : ComputableInPolyTime (fun x : ℕ × ℕ ↦ x.1) (encPair encNat encNat) encNat :=
    ComputableInPolyTime.fst encNat encNat
  have hD : ComputableInPolyTime (fun x : ℕ × ℕ ↦ x.2) (encPair encNat encNat) encNat :=
    ComputableInPolyTime.snd encNat encNat
  exact computableInPolyTime_recoverFactors' hN
    (computableInPolyTime_phiFromLargeDivisor' hN hD)

/-! ### Theorem 2.3 (`th:gcd`) and Remark 2.4 -/

/-- Explicit formula `2 + (((N - 1) / D) % D) * D` recovering `p + q` from `N = p * q` and
`D = gcd (p - 1) (q - 1)` (Theorem 2.3 / `th:gcd`, `main.tex` L179–196). -/
@[expose]
def sumFromGcd (N D : ℕ) : ℕ :=
  2 + (((N - 1) / D) % D) * D

/-- Factoring algorithm for Theorem 2.3 (`th:gcd`, `main.tex` L179–196). -/
@[expose]
def factorFromGcd (N D : ℕ) : ℕ × ℕ :=
  recoverFactorsFromSum N (sumFromGcd N D)

/-- Exact sum recovery in Theorem 2.3 (`main.tex` L181–195): if `p, q` are primes with
`p + q < D^2` where `D = gcd (p - 1) (q - 1)`, then `sumFromGcd (p * q) D = p + q`. -/
theorem sumFromGcd_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hD : p + q < Nat.gcd (p - 1) (q - 1) ^ 2) :
    sumFromGcd (p * q) (Nat.gcd (p - 1) (q - 1)) = p + q := by
  set D := Nat.gcd (p - 1) (q - 1)
  have hDpos : 0 < D := Nat.gcd_pos_of_pos_left (q - 1) (Nat.sub_pos_of_lt hp.one_lt)
  obtain ⟨Rp, hRp⟩ : D ∣ p - 1 := Nat.gcd_dvd_left (p - 1) (q - 1)
  obtain ⟨Rq, hRq⟩ : D ∣ q - 1 := Nat.gcd_dvd_right (p - 1) (q - 1)
  have hp_eq : p = 1 + Rp * D := by
    have h1 := hp.one_le
    rw [mul_comm] at hRp
    omega
  have hq_eq : q = 1 + Rq * D := by
    have h1 := hq.one_le
    rw [mul_comm] at hRq
    omega
  have hRsum_lt : Rp + Rq < D := by
    have hmul : (Rp + Rq) * D < D * D := by
      have hsum : (Rp + Rq) * D = p - 1 + (q - 1) := by
        rw [add_mul, mul_comm Rp D, mul_comm Rq D, ← hRp, ← hRq]
      have : 1 ≤ p := hp.one_le
      have : 1 ≤ q := hq.one_le
      have hsq : D ^ 2 = D * D := sq D
      omega
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hNsub : p * q - 1 = ((Rp + Rq) + Rp * Rq * D) * D := by
    rw [hp_eq, hq_eq]
    have hexp : (1 + Rp * D) * (1 + Rq * D) = 1 + ((Rp + Rq) + Rp * Rq * D) * D := by ring
    omega
  unfold sumFromGcd
  rw [hNsub, Nat.mul_div_cancel _ hDpos, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hRsum_lt]
  rw [hp_eq, hq_eq]
  ring

/-- **Theorem 2.3 (`th:gcd`, `main.tex` L179–196), correctness:**
Given `N = p * q` for primes `p, q` with `p + q < gcd (p - 1) (q - 1)^2`,
`factorFromGcd N (gcd (p - 1) (q - 1))` recovers `(min p q, max p q)`. -/
theorem factorFromGcd_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hD : p + q < Nat.gcd (p - 1) (q - 1) ^ 2) :
    factorFromGcd (p * q) (Nat.gcd (p - 1) (q - 1)) = (min p q, max p q) := by
  unfold factorFromGcd
  rw [sumFromGcd_eq hp hq hD, recoverFactorsFromSum_eq]

/-- **Theorem 2.3 (`th:gcd`), polynomial-time complexity:**
`factorFromGcd` is computable in polynomial time on binary-encoded `(N, D)`. -/
theorem computableInPolyTime_factorFromGcd :
    ComputableInPolyTime (fun x : ℕ × ℕ ↦ factorFromGcd x.1 x.2)
      (encPair encNat encNat) (encPair encNat encNat) := by
  have hN : ComputableInPolyTime (fun x : ℕ × ℕ ↦ x.1) (encPair encNat encNat) encNat :=
    ComputableInPolyTime.fst encNat encNat
  have hD : ComputableInPolyTime (fun x : ℕ × ℕ ↦ x.2) (encPair encNat encNat) encNat :=
    ComputableInPolyTime.snd encNat encNat
  have hB : ComputableInPolyTime (fun x : ℕ × ℕ ↦ sumFromGcd x.1 x.2)
      (encPair encNat encNat) encNat := by
    unfold sumFromGcd
    exact ComputableInPolyTime.binary_add' (ComputableInPolyTime.const 2)
      (ComputableInPolyTime.binary_mul'
        (ComputableInPolyTime.binary_mod'
          (ComputableInPolyTime.binary_div'
            (ComputableInPolyTime.binary_sub' hN (ComputableInPolyTime.const 1)) hD) hD) hD)
  exact computableInPolyTime_recoverFactorsFromSum' hN hB

/-- **Remark 2.4 (`main.tex` L197–198):**
If `2^(L - 1) < p < q < 2^L` and `(gcd (p - 1) (q - 1) : ℝ) > 2 ^ (((L : ℝ) + 1) / 2)`, then
`p + q < gcd (p - 1) (q - 1)^2` and hence `factorFromGcd` recovers `(p, q)`. -/
theorem factorFromGcd_of_same_bits {p q L : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hqL : q < 2 ^ L)
    (hD : (2 : ℝ) ^ (((L : ℝ) + 1) / 2) < (Nat.gcd (p - 1) (q - 1) : ℝ)) :
    factorFromGcd (p * q) (Nat.gcd (p - 1) (q - 1)) = (p, q) := by
  have hDsq_real : (2 : ℝ) ^ (L + 1) < (Nat.gcd (p - 1) (q - 1) : ℝ) ^ 2 := by
    have hpow : ((2 : ℝ) ^ (((L : ℝ) + 1) / 2)) ^ 2 = (2 : ℝ) ^ (L + 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2)]
      norm_num
      rw [← Real.rpow_natCast]
      push_cast
      rfl
    have hpos : 0 ≤ (2 : ℝ) ^ (((L : ℝ) + 1) / 2) := by positivity
    nlinarith
  have hDsq : 2 ^ (L + 1) < Nat.gcd (p - 1) (q - 1) ^ 2 := by
    exact_mod_cast hDsq_real
  have hsum : p + q < Nat.gcd (p - 1) (q - 1) ^ 2 := by
    have : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by ring
    omega
  rw [factorFromGcd_eq hp hq hsum, min_eq_left hpq.le, max_eq_right hpq.le]

/-! ### Theorem 2.5 and Corollary 2.6: Factoring from a Small RSA Exponent Inverse -/

/-- Explicit totient formula `M / (⌊M / N⌋ + 1)` with `M = e * d - 1` (Corollary 2.6,
`main.tex` L207–211). Performs one multiplication and two integer divisions. -/
@[expose]
def phiFromRSAInverse (N e d : ℕ) : ℕ :=
  let M := e * d - 1
  M / (M / N + 1)

/-- Factoring algorithm for Theorem 2.5 (`main.tex` L204–205). -/
@[expose]
def factorFromRSAInverse (N e d : ℕ) : ℕ × ℕ :=
  recoverFactors N (phiFromRSAInverse N e d)

/-- **Counterexample to the literal statement of Corollary 2.6 (`main.tex` L207–211) at `e = 1`:**
When `L = 3, p = 5, q = 7, N = 35, e = 1, d = 1`, all literal hypotheses
`2^(L - 1) < p < q < 2^L`, `gcd e (φ(N)) = 1`, `e < (√2 / 3) * √N`, `1 ≤ d ≤ φ(N)`,
`e * d ≡ 1 [MOD φ(N)]` hold, yet `M = e * d - 1 = 0` so `M / (⌊M / N⌋ + 1) = 0 ≠ 24 = φ(N)`. -/
theorem rsa_inverse_formula_counterexample_e_eq_one :
    let L : ℕ := 3
    let p : ℕ := 5
    let q : ℕ := 7
    let N : ℕ := p * q
    let e : ℕ := 1
    let d : ℕ := 1
    p.Prime ∧ q.Prime ∧ 2 ^ (L - 1) < p ∧ p < q ∧ q < 2 ^ L ∧
      Nat.Coprime e N.totient ∧ (e : ℝ) < Real.sqrt 2 / 3 * Real.sqrt (N : ℕ) ∧
      1 ≤ d ∧ d ≤ N.totient ∧ e * d ≡ 1 [MOD N.totient] ∧
      phiFromRSAInverse N e d ≠ N.totient := by
  dsimp only
  have h5 : Nat.Prime 5 := by decide
  have h7 : Nat.Prime 7 := by decide
  have hphi : (5 * 7).totient = 24 := by
    rw [Nat.totient_mul (by decide), Nat.totient_prime h5, Nat.totient_prime h7]
  refine ⟨h5, h7, by decide, by decide, by decide, ?_, ?_, by decide, ?_, ?_, ?_⟩
  · rw [hphi]; decide
  · have h35 : (9 : ℝ) < 2 * ((5 * 7 : ℕ) : ℝ) := by norm_num
    have hsq : (3 : ℝ) < Real.sqrt 2 * Real.sqrt ((5 * 7 : ℕ) : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have h9 : (3 : ℝ) = Real.sqrt 9 := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h9]
      exact Real.sqrt_lt_sqrt (by norm_num) h35
    have h1 : ((1 : ℕ) : ℝ) = 1 := by norm_num
    rw [h1, div_mul_eq_mul_div, lt_div_iff₀ (by norm_num)]
    linarith
  · rw [hphi]; decide
  · rw [hphi]
  · rw [hphi]
    unfold phiFromRSAInverse
    decide

/-- Key ratio bound used in the proof of Theorem 2.5 and Corollary 2.6 (`main.tex` L220):
if `p < q < 2 * p`, then `(p + q : ℝ) < (3 / √2) * √(p * q)`. -/
private theorem add_lt_three_div_sqrt_two_mul_sqrt_mul {p q : ℕ} (hp : 0 < p)
    (hpq : p < q) (hqp : q < 2 * p) :
    ((p + q : ℕ) : ℝ) < 3 / Real.sqrt 2 * Real.sqrt (p * q : ℕ) := by
  have hlt : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
  have h2p : (q : ℝ) < 2 * (p : ℝ) := by exact_mod_cast hqp
  have hsq : ((p : ℝ) + (q : ℝ)) ^ 2 < (9 / 2) * ((p : ℝ) * (q : ℝ)) := by
    have : 2 * ((p : ℝ) + (q : ℝ)) ^ 2 - 9 * ((p : ℝ) * (q : ℝ)) =
        (2 * (p : ℝ) - (q : ℝ)) * ((p : ℝ) - 2 * (q : ℝ)) := by ring
    have hneg : (2 * (p : ℝ) - (q : ℝ)) * ((p : ℝ) - 2 * (q : ℝ)) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (by linarith)
    linarith
  have hRHS_sq : (3 / Real.sqrt 2 * Real.sqrt (p * q : ℕ)) ^ 2 =
      (9 / 2) * ((p : ℝ) * (q : ℝ)) := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ((p * q : ℕ) : ℝ))]
    push_cast
    ring
  have : 0 ≤ ((p + q : ℕ) : ℝ) := by positivity
  have hRHS_nonneg : 0 ≤ 3 / Real.sqrt 2 * Real.sqrt (p * q : ℕ) := by positivity
  have hsq' : ((p + q : ℕ) : ℝ) ^ 2 < (3 / Real.sqrt 2 * Real.sqrt (p * q : ℕ)) ^ 2 := by
    rw [hRHS_sq]
    push_cast
    exact hsq
  nlinarith

/-- Core exact factorization identity behind Theorem 2.5 and Corollary 2.6 (`main.tex` L214–224):
under the sharp hypothesis `1 < e`, `e * d - 1 = φ(N) * ((e * d - 1) / N + 1)`. -/
private theorem rsa_inverse_mul_quotient_eq {p q L e d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpL : 2 ^ (L - 1) < p) (hpq : p < q) (hqL : q < 2 ^ L)
    (he1 : 1 < e) (he : (e : ℝ) < Real.sqrt 2 / 3 * Real.sqrt (p * q : ℕ))
    (hd1 : 1 ≤ d) (hdle : d ≤ (p * q).totient)
    (hinv : e * d ≡ 1 [MOD (p * q).totient]) :
    e * d - 1 = (p * q).totient * ((e * d - 1) / (p * q) + 1) := by
  set N := p * q
  set phi := N.totient
  have hcop_pq : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq.ne
  have hphi_eq : phi = (p - 1) * (q - 1) := by
    rw [show phi = (p * q).totient from rfl, Nat.totient_mul hcop_pq,
      Nat.totient_prime hp, Nat.totient_prime hq]
  have hphi_gt1 : 1 < phi := by
    have hp2 : 2 ≤ p := hp.two_le
    have hq3 : 3 ≤ q := by omega
    have hp1 : 1 ≤ p - 1 := by omega
    have hq2 : 2 ≤ q - 1 := by omega
    rw [hphi_eq]
    nlinarith
  have hd_lt : d < phi := by
    rcases hdle.eq_or_lt with rfl | hlt
    · have h0 : e * phi ≡ 0 [MOD phi] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left phi e)
      have h10 : 1 ≡ 0 [MOD phi] := hinv.symm.trans h0
      have hdvd : phi ∣ 1 := Nat.modEq_zero_iff_dvd.mp h10
      have := Nat.le_of_dvd (by decide) hdvd
      omega
    · exact hlt
  have hed_ge2 : 2 ≤ e * d := by nlinarith
  have hed_ge1 : 1 ≤ e * d := by omega
  obtain ⟨k, hk⟩ : phi ∣ e * d - 1 := (Nat.modEq_iff_dvd' hed_ge1).mp hinv.symm
  have hk_pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp at hk; omega
    · exact hpos
  have hk_lt_e : k < e := by
    have h1 : e * d < e * phi := Nat.mul_lt_mul_of_pos_left hd_lt (by omega)
    have h2 : phi * k < phi * e := by
      have : phi * k = e * d - 1 := hk.symm
      rw [mul_comm phi e]
      omega
    exact lt_of_mul_lt_mul_left h2 (Nat.zero_le phi)
  have hqp : q < 2 * p := by
    have h2 : 2 ^ L = 2 * 2 ^ (L - 1) := by
      cases L with
      | zero => have := hp.two_le; simp at hqL; omega
      | succ m => simp [pow_succ']
    omega
  have hsum_bound := add_lt_three_div_sqrt_two_mul_sqrt_mul hp.pos hpq hqp
  have hk_bound : (k : ℝ) < Real.sqrt 2 / 3 * Real.sqrt (N : ℕ) :=
    lt_trans (by exact_mod_cast hk_lt_e) he
  have hk_sum_lt_N_real : (k : ℝ) * ((p + q : ℕ) : ℝ) < (N : ℝ) := by
    have h1 : (k : ℝ) * ((p + q : ℕ) : ℝ) <
        (Real.sqrt 2 / 3 * Real.sqrt (N : ℕ)) * (3 / Real.sqrt 2 * Real.sqrt (N : ℕ)) := by
      apply mul_lt_mul'' hk_bound hsum_bound (by positivity) (by positivity)
    have h2 : (Real.sqrt 2 / 3 * Real.sqrt (N : ℕ)) * (3 / Real.sqrt 2 * Real.sqrt (N : ℕ)) =
        (N : ℝ) := by
      have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hsqN : Real.sqrt (N : ℕ) ^ 2 = (N : ℝ) := Real.sq_sqrt (by positivity)
      calc
        (Real.sqrt 2 / 3 * Real.sqrt (N : ℕ)) * (3 / Real.sqrt 2 * Real.sqrt (N : ℕ))
            = (Real.sqrt 2 / 3 * (3 / Real.sqrt 2)) * (Real.sqrt (N : ℕ) ^ 2) := by ring
        _ = 1 * (N : ℝ) := by rw [hsqN]; field_simp [hsq2]
        _ = (N : ℝ) := one_mul _
    linarith
  have hk_sum_lt_N : k * (p + q) < N := by exact_mod_cast hk_sum_lt_N_real
  have hk_sub_lt_N : k * (p + q - 1) < N := by
    have : k * (p + q - 1) ≤ k * (p + q) := Nat.mul_le_mul_left k (Nat.sub_le _ _)
    omega
  have hM_eq : e * d - 1 + k * (p + q - 1) = k * N := by
    rw [hk, hphi_eq]
    dsimp only [N]
    have hp1 : 1 ≤ p := hp.one_le
    have hq1 : 1 ≤ q := hq.one_le
    have h1 : 1 ≤ p + q := by omega
    zify [hp1, hq1, h1]
    ring
  have hM_div : (e * d - 1) / N = k - 1 := by
    have hNpos : 0 < N := Nat.mul_pos hp.pos hq.pos
    have hrem_pos : 0 < k * (p + q - 1) := by
      have : 1 ≤ p + q - 1 := by have := hp.two_le; have := hq.two_le; omega
      exact Nat.mul_pos hk_pos this
    have hkN : k * N = N * (k - 1) + N := by
      cases k with
      | zero => omega
      | succ m =>
        simp only [Nat.add_sub_cancel]
        ring
    have hdecomp : e * d - 1 = (N - k * (p + q - 1)) + N * (k - 1) := by omega
    rw [hdecomp, Nat.add_mul_div_left _ _ hNpos, Nat.div_eq_of_lt (by omega), zero_add]
  rw [hM_div, Nat.sub_add_cancel hk_pos, hk]

/-- **Corollary 2.6 (`main.tex` L207–211), repaired with sharp hypothesis `1 < e`:**
For primes `2^(L - 1) < p < q < 2^L`, `N = p * q`, `1 < e < (√2 / 3) * √N`, and `1 ≤ d ≤ φ(N)`
with `e * d ≡ 1 [MOD φ(N)]` (which automatically implies `Nat.Coprime e (φ(N))`), setting
`M = e * d - 1` gives `φ(N) = M / (⌊M / N⌋ + 1)`. -/
theorem totient_eq_of_rsa_inverse {p q L e d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpL : 2 ^ (L - 1) < p) (hpq : p < q) (hqL : q < 2 ^ L)
    (he1 : 1 < e)
    (he : (e : ℝ) < Real.sqrt 2 / 3 * Real.sqrt (p * q : ℕ))
    (hd1 : 1 ≤ d) (hdle : d ≤ (p * q).totient)
    (hinv : e * d ≡ 1 [MOD (p * q).totient]) :
    (p * q).totient = phiFromRSAInverse (p * q) e d := by
  have hmul := rsa_inverse_mul_quotient_eq hp hq hpL hpq hqL he1 he hd1 hdle hinv
  unfold phiFromRSAInverse
  dsimp only
  rw [← Nat.mul_div_cancel (p * q).totient (Nat.succ_pos ((e * d - 1) / (p * q))), ← hmul]

/-- Real-floor form of **Corollary 2.6** (`main.tex` L207–211): under the same hypotheses with
`1 < e`, `(φ(N) : ℝ) = (M : ℝ) / ((⌊(M : ℝ) / (N : ℝ)⌋ : ℝ) + 1)` where `M = e * d - 1`. -/
theorem totient_eq_div_floor_add_one_of_rsa_inverse {p q L e d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpL : 2 ^ (L - 1) < p) (hpq : p < q) (hqL : q < 2 ^ L)
    (he1 : 1 < e)
    (he : (e : ℝ) < Real.sqrt 2 / 3 * Real.sqrt (p * q : ℕ))
    (hd1 : 1 ≤ d) (hdle : d ≤ (p * q).totient)
    (hinv : e * d ≡ 1 [MOD (p * q).totient]) :
    ((p * q).totient : ℝ) =
      ((e * d - 1 : ℕ) : ℝ) / ((⌊((e * d - 1 : ℕ) : ℝ) / ((p * q : ℕ) : ℝ)⌋ : ℝ) + 1) := by
  have hmul := rsa_inverse_mul_quotient_eq hp hq hpL hpq hqL he1 he hd1 hdle hinv
  have hNpos : 0 < p * q := Nat.mul_pos hp.pos hq.pos
  have hfloor : ⌊((e * d - 1 : ℕ) : ℝ) / ((p * q : ℕ) : ℝ)⌋ =
      (((e * d - 1) / (p * q) : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ (by exact_mod_cast hNpos : (0 : ℝ) < ((p * q : ℕ) : ℝ))]
      push_cast
      exact_mod_cast Nat.div_mul_le_self (e * d - 1) (p * q)
    · rw [div_lt_iff₀ (by exact_mod_cast hNpos : (0 : ℝ) < ((p * q : ℕ) : ℝ))]
      push_cast
      have hlt : e * d - 1 < ((e * d - 1) / (p * q) + 1) * (p * q) := by
        have hdm := Nat.div_add_mod (e * d - 1) (p * q)
        have hmod := Nat.mod_lt (e * d - 1) hNpos
        nlinarith
      exact_mod_cast hlt
  rw [hfloor, Int.cast_natCast]
  have hcast : ((e * d - 1 : ℕ) : ℝ) =
      ((p * q).totient : ℝ) * ((((e * d - 1) / (p * q) : ℕ) : ℝ) + 1) := by
    exact_mod_cast hmul
  have hne : ((((e * d - 1) / (p * q) : ℕ) : ℝ) + 1) ≠ 0 := by positivity
  rw [hcast, mul_div_cancel_right₀ _ hne]

/-- **Theorem 2.5 (`main.tex` L204–205), correctness (repaired with `1 < e`):**
Given `N = p * q` with primes `2^(L - 1) < p < q < 2^L`, `1 < e < (√2 / 3) * √N`, and its
inverse `1 ≤ d ≤ φ(N)` modulo `φ(N)`, `factorFromRSAInverse N e d` recovers `(p, q)`. -/
theorem factorFromRSAInverse_eq {p q L e d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpL : 2 ^ (L - 1) < p) (hpq : p < q) (hqL : q < 2 ^ L)
    (he1 : 1 < e)
    (he : (e : ℝ) < Real.sqrt 2 / 3 * Real.sqrt (p * q : ℕ))
    (hd1 : 1 ≤ d) (hdle : d ≤ (p * q).totient)
    (hinv : e * d ≡ 1 [MOD (p * q).totient]) :
    factorFromRSAInverse (p * q) e d = (p, q) := by
  unfold factorFromRSAInverse
  rw [← totient_eq_of_rsa_inverse hp hq hpL hpq hqL he1 he hd1 hdle hinv,
    recoverFactors_eq hp hq hpq]

/-- **Theorem 2.5 (`main.tex` L204–205), polynomial-time complexity:**
`factorFromRSAInverse` is computable in polynomial time on binary-encoded `(N, (e, d))`. -/
theorem computableInPolyTime_factorFromRSAInverse :
    ComputableInPolyTime (fun x : ℕ × ℕ × ℕ ↦ factorFromRSAInverse x.1 x.2.1 x.2.2)
      (encPair encNat (encPair encNat encNat)) (encPair encNat encNat) := by
  have hN : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ ↦ x.1)
      (encPair encNat (encPair encNat encNat)) encNat :=
    ComputableInPolyTime.fst encNat (encPair encNat encNat)
  have hed : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ ↦ x.2)
      (encPair encNat (encPair encNat encNat)) (encPair encNat encNat) :=
    ComputableInPolyTime.snd encNat (encPair encNat encNat)
  have he : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ ↦ x.2.1)
      (encPair encNat (encPair encNat encNat)) encNat :=
    (ComputableInPolyTime.fst encNat encNat).comp hed
  have hd : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ ↦ x.2.2)
      (encPair encNat (encPair encNat encNat)) encNat :=
    (ComputableInPolyTime.snd encNat encNat).comp hed
  have hM : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ ↦ x.2.1 * x.2.2 - 1)
      (encPair encNat (encPair encNat encNat)) encNat :=
    ComputableInPolyTime.binary_sub'
      (ComputableInPolyTime.binary_mul' he hd) (ComputableInPolyTime.const 1)
  have hphi : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ ↦ phiFromRSAInverse x.1 x.2.1 x.2.2)
      (encPair encNat (encPair encNat encNat)) encNat := by
    unfold phiFromRSAInverse
    exact ComputableInPolyTime.binary_div' hM
      (ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_div' hM hN) (ComputableInPolyTime.const 1))
  exact computableInPolyTime_recoverFactors' hN hphi

/-! ### Non-Degenerate Intended-Domain Witnesses for Section 2 -/

/-- Joint non-vacuity witness for Theorem 2.1 (`th:squareroot`) and Corollary 2.2 (`th:laphi`)
at `L = 4`, `p = 11`, `q = 13`, `D = 40`, `X = 3`. -/
theorem large_divisor_witness :
    ∃ p q L D X : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ 2 ^ L ∧
      D * X = (p - 1) * (q - 1) ∧ 2 ^ (L + 1) ≤ D ∧
      (p * q).totient = phiFromLargeDivisor (p * q) D ∧
      factorFromLargeDivisor (p * q) D = (p, q) := by
  refine ⟨11, 13, 4, 40, 3, by decide, by decide, by decide, by decide, by decide, by decide,
    ?_, ?_⟩
  · exact totient_eq_of_large_divisor (L := 4) (X := 3) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact factorFromLargeDivisor_eq (L := 4) (X := 3) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)

/-- Joint non-vacuity witness for Theorem 2.3 (`th:gcd`) at `p = 13`, `q = 37`,
`D = gcd 12 36 = 12`, `13 + 37 = 50 < 144 = 12^2`. -/
theorem gcd_factoring_witness :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧
      p + q < Nat.gcd (p - 1) (q - 1) ^ 2 ∧
      factorFromGcd (p * q) (Nat.gcd (p - 1) (q - 1)) = (p, q) := by
  refine ⟨13, 37, by decide, by decide, by decide, by decide, ?_⟩
  simpa using factorFromGcd_eq (p := 13) (q := 37) (by decide) (by decide) (by decide)

/-- Joint non-vacuity witness for Theorem 2.5 and Corollary 2.6 at `L = 5`, `p = 17`, `q = 29`,
`N = 493`, `φ(N) = 448`, `e = 3`, `d = 299`. -/
theorem rsa_inverse_witness :
    ∃ p q L e d : ℕ, p.Prime ∧ q.Prime ∧ 2 ^ (L - 1) < p ∧ p < q ∧ q < 2 ^ L ∧
      1 < e ∧ Nat.Coprime e (p * q).totient ∧
      (e : ℝ) < Real.sqrt 2 / 3 * Real.sqrt (p * q : ℕ) ∧
      1 ≤ d ∧ d ≤ (p * q).totient ∧ e * d ≡ 1 [MOD (p * q).totient] ∧
      (p * q).totient = phiFromRSAInverse (p * q) e d ∧
      factorFromRSAInverse (p * q) e d = (p, q) := by
  have h17 : Nat.Prime 17 := by decide
  have h29 : Nat.Prime 29 := by decide
  have hphi : (17 * 29).totient = 448 := by
    rw [Nat.totient_mul (by decide), Nat.totient_prime h17, Nat.totient_prime h29]
  have he : ((3 : ℕ) : ℝ) < Real.sqrt 2 / 3 * Real.sqrt ((17 * 29 : ℕ) : ℝ) := by
    have hsq : (9 : ℝ) < Real.sqrt 2 * Real.sqrt ((17 * 29 : ℕ) : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have h81 : (9 : ℝ) = Real.sqrt 81 := by
        rw [show (81 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h81]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
    rw [h3, div_mul_eq_mul_div, lt_div_iff₀ (by norm_num)]
    linarith
  have hcop : Nat.Coprime 3 (17 * 29).totient := by rw [hphi]; decide
  have hdle : 299 ≤ (17 * 29).totient := by rw [hphi]; decide
  have hinv : 3 * 299 ≡ 1 [MOD (17 * 29).totient] := by rw [hphi]; decide
  refine ⟨17, 29, 5, 3, 299, h17, h29, by decide, by decide, by decide, by decide, hcop, he,
    by decide, hdle, hinv, ?_, ?_⟩
  · exact totient_eq_of_rsa_inverse (L := 5) h17 h29 (by decide) (by decide) (by decide)
      (by decide) he (by decide) hdle hinv
  · exact factorFromRSAInverse_eq (L := 5) h17 h29 (by decide) (by decide) (by decide)
      (by decide) he (by decide) hdle hinv

end Papers.arxiv_2406_04061
