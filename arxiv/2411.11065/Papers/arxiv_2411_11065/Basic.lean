module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karin Halupczok, Marvin Ohst, "Density
   properties of fractions with Euler's totient function", arXiv:2411.11065v1,
   https://arxiv.org/abs/2411.11065v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.SmoothNumbers.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.Radical.NatInt

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Auxiliary Arithmetic Lemmas and Shared Definitions for Euler Totient Fractions

This module formalizes the auxiliary lemmas of Section 2 and the shared definitions used across
Sections 3–5 of Karin Halupczok and Marvin Ohst, *"Density Properties of Fractions with Euler's
Totient Function"* (arXiv:2411.11065), under standard Lean axioms:

* the prime-factor decomposition functions `gammaPart` ($\gamma_n(a)$) and `tauPart` ($\tau_n(a)$),
  backed by `Nat.radicalPart` and `Nat.radicalCoprimePart`, together with their arithmetic
  properties and a counterexample showing that $\gamma_n(a)\tau_n(a) = |a|$ rather than $a$ when
  $a < 0$;
* the Euler totient multiplicativity criteria characterizing $\varphi(nm) = \varphi(n)\varphi(m)$
  and $\varphi(nm) = n\varphi(m)$, and the factorization formula
  $\varphi(nm) = \gamma_n(m)\varphi(\tau_n(m))\varphi(n)$;
* lattice-point counting bounds in positive weighted simplices (Tenenbaum's simplex lemma),
  together with a counterexample showing that the upper bound is non-strict when $k = 1$ (and
  strict for all $k \ge 2$);
* invariance of $\gcd(a, c)$ under congruence modulo $c$;
* the shared paper definitions `linearDensityLimit`, `linearPhiFraction`, `linearAdmissibleSet`,
  `linearPhiFractionSet`, and `phiRatioSet`.

## Source correspondence

Corresponds to `PhiFractions_MO_KH_acceptedversion_for_Arxiv.tex`:
- Definition `\label{def1.1}`: `gammaPart`, `tauPart`, `gammaPart_eq_prod`, `tauPart_eq_prod`
- Lemma `\label{lemma1}`: `gammaPart_mul_tauPart_eq_natAbs`, `gammaPart_mul_tauPart_of_pos`,
  `gammaPart_mul_tauPart_nat`, `lemma1_part1_neg_counterexample`, `radical_gammaPart_dvd`,
  `coprime_tauPart`, `int_gcd_tauPart`, `gammaPart_radical`, `tauPart_radical`,
  `coprime_gammaPart_tauPart`
- Lemma `\label{Thm2.3}`: `totient_mul_eq_mul_iff`, `totient_mul_eq_left_mul_iff`,
  `totient_mul_eq_gamma_tau`
- Lemma `\label{LemTen}`: `simplexLatticeSet`, `simplexLatticeSet_finite`, `simplexLatticeCount`,
  `simplexLatticeCount_gt_lower`, `simplexLatticeCount_le_upper`,
  `simplexLatticeCount_lt_upper_of_two_le`, `lemTen_upper_strict_counterexample`
- Lemma `\label{Lem2.5}`: `int_gcd_eq_of_modEq`
- Theorems `\label{Thm3.1}`, `\label{Thm4.2}` (shared sets/limits): `linearDensityLimit`,
  `linearPhiFraction`, `linearAdmissibleSet`, `linearPhiFractionSet`, `phiRatioSet`
-/

@[expose] public section

namespace Papers.arxiv_2411_11065

open UniqueFactorizationMonoid

/-! ### Prime-Factor Splitting Functions $\gamma_n(a)$ and $\tau_n(a)$ -/

section GammaTau

/-- The prime-factor part $\gamma_n(a)$ of an integer `a` built from all prime divisors of `a`
that also divide `n`. -/
def gammaPart (n a : ℤ) : ℕ :=
  Nat.radicalPart n.natAbs a.natAbs

/-- The prime-factor part $\tau_n(a)$ of an integer `a` built from all prime divisors of `a`
that do not divide `n`. -/
def tauPart (n a : ℤ) : ℕ :=
  Nat.radicalCoprimePart n.natAbs a.natAbs

/-- Unfolding identity for `gammaPart`. -/
theorem gammaPart_def (n a : ℤ) :
    gammaPart n a = Nat.radicalPart n.natAbs a.natAbs :=
  rfl

/-- Unfolding identity for `tauPart`. -/
theorem tauPart_def (n a : ℤ) :
    tauPart n a = Nat.radicalCoprimePart n.natAbs a.natAbs :=
  rfl

/-- The prime-factor part $\gamma_n(0)$ equals `1`. -/
@[simp]
theorem gammaPart_zero_right (n : ℤ) : gammaPart n 0 = 1 := by
  simp [gammaPart]

/-- The prime-factor part $\gamma_n(1)$ equals `1`. -/
@[simp]
theorem gammaPart_one_right (n : ℤ) : gammaPart n 1 = 1 := by
  simp [gammaPart]

/-- The coprime prime-factor part $\tau_n(0)$ equals `1`. -/
@[simp]
theorem tauPart_zero_right (n : ℤ) : tauPart n 0 = 1 := by
  simp [tauPart]

/-- The coprime prime-factor part $\tau_n(1)$ equals `1`. -/
@[simp]
theorem tauPart_one_right (n : ℤ) : tauPart n 1 = 1 := by
  simp [tauPart]

/-- On natural numbers cast to `ℤ`, `gammaPart` agrees with `Nat.radicalPart`. -/
@[simp]
theorem gammaPart_natCast (n a : ℕ) : gammaPart n a = Nat.radicalPart n a :=
  rfl

/-- On natural numbers cast to `ℤ`, `tauPart` agrees with `Nat.radicalCoprimePart`. -/
@[simp]
theorem tauPart_natCast (n a : ℕ) : tauPart n a = Nat.radicalCoprimePart n a :=
  rfl

/-- Explicit prime-power product formula for `gammaPart`. -/
theorem gammaPart_eq_prod (n a : ℤ) :
    gammaPart n a =
      ∏ p ∈ a.natAbs.primeFactors.filter (fun p : ℕ ↦ (p : ℤ) ∣ n),
        p ^ a.natAbs.factorization p := by
  rw [gammaPart, Nat.radicalPart_def]
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext p
  simp [Int.natCast_dvd]

/-- Explicit prime-power product formula for `tauPart`. -/
theorem tauPart_eq_prod (n a : ℤ) :
    tauPart n a =
      ∏ p ∈ a.natAbs.primeFactors.filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ n),
        p ^ a.natAbs.factorization p := by
  rw [tauPart, Nat.radicalCoprimePart_def]
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext p
  simp [Int.natCast_dvd]

/-- The value `gammaPart n a` is always strictly positive. -/
theorem gammaPart_pos (n a : ℤ) : 0 < gammaPart n a :=
  Nat.radicalPart_pos n.natAbs a.natAbs

/-- The value `tauPart n a` is always strictly positive. -/
theorem tauPart_pos (n a : ℤ) : 0 < tauPart n a :=
  Nat.radicalCoprimePart_pos n.natAbs a.natAbs

/-- `gammaPart n a` divides `a.natAbs`. -/
theorem gammaPart_dvd_natAbs (n a : ℤ) : gammaPart n a ∣ a.natAbs :=
  Nat.radicalPart_dvd n.natAbs a.natAbs

/-- `tauPart n a` divides `a.natAbs`. -/
theorem tauPart_dvd_natAbs (n a : ℤ) : tauPart n a ∣ a.natAbs :=
  Nat.radicalCoprimePart_dvd n.natAbs a.natAbs

private lemma dvd_iff_dvd_of_gcd_eq {a n m : ℤ} (h : Int.gcd a n = Int.gcd a m) {p : ℕ}
    (hpa : p ∣ a.natAbs) : p ∣ n.natAbs ↔ p ∣ m.natAbs := by
  constructor <;> intro hpd
  · have hg : p ∣ Int.gcd a n := Nat.dvd_gcd hpa hpd
    rw [h] at hg
    exact dvd_trans hg (Nat.gcd_dvd_right a.natAbs m.natAbs)
  · have hg : p ∣ Int.gcd a m := Nat.dvd_gcd hpa hpd
    rw [← h] at hg
    exact dvd_trans hg (Nat.gcd_dvd_right a.natAbs n.natAbs)

/-- `gammaPart n a` depends on `n` only through `Int.gcd a n`. -/
theorem gammaPart_eq_of_gcd_eq {a n m : ℤ} (h : Int.gcd a n = Int.gcd a m) :
    gammaPart n a = gammaPart m a := by
  rw [gammaPart, gammaPart, Nat.radicalPart_def, Nat.radicalPart_def]
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext p
  simp only [Finset.mem_filter]
  exact and_congr_right fun hp ↦ dvd_iff_dvd_of_gcd_eq h (Nat.dvd_of_mem_primeFactors hp)

/-- `tauPart n a` depends on `n` only through `Int.gcd a n`. -/
theorem tauPart_eq_of_gcd_eq {a n m : ℤ} (h : Int.gcd a n = Int.gcd a m) :
    tauPart n a = tauPart m a := by
  rw [tauPart, tauPart, Nat.radicalCoprimePart_def, Nat.radicalCoprimePart_def]
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext p
  simp only [Finset.mem_filter]
  exact and_congr_right fun hp ↦
    not_congr (dvd_iff_dvd_of_gcd_eq h (Nat.dvd_of_mem_primeFactors hp))

private lemma gammaPart_and_tauPart_mul (n : ℤ) {a₁ a₂ : ℤ} (h₁ : a₁ ≠ 0) (h₂ : a₂ ≠ 0) :
    gammaPart n a₁ * gammaPart n a₂ = gammaPart n (a₁ * a₂) ∧
      tauPart n a₁ * tauPart n a₂ = tauPart n (a₁ * a₂) := by
  have h12 : (a₁ * a₂).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (mul_ne_zero h₁ h₂)
  have ha0 : 0 < gammaPart n a₁ * gammaPart n a₂ :=
    Nat.mul_pos (gammaPart_pos n a₁) (gammaPart_pos n a₂)
  have hsmooth : Nat.IsRadicalSmooth n.natAbs (gammaPart n a₁ * gammaPart n a₂) :=
    (Nat.isRadicalSmooth_radicalPart n.natAbs a₁.natAbs).mul
      (Nat.isRadicalSmooth_radicalPart n.natAbs a₂.natAbs)
  have hcop : (tauPart n a₁ * tauPart n a₂).Coprime n.natAbs :=
    (Nat.coprime_radicalCoprimePart n.natAbs a₁.natAbs).mul_left
      (Nat.coprime_radicalCoprimePart n.natAbs a₂.natAbs)
  have hmul :
      (gammaPart n a₁ * gammaPart n a₂) * (tauPart n a₁ * tauPart n a₂) = (a₁ * a₂).natAbs := by
    calc
      (gammaPart n a₁ * gammaPart n a₂) * (tauPart n a₁ * tauPart n a₂)
          = (gammaPart n a₁ * tauPart n a₁) * (gammaPart n a₂ * tauPart n a₂) := by ring
      _ = a₁.natAbs * a₂.natAbs := by
          simp only [gammaPart, tauPart]
          rw [Nat.radicalPart_mul_radicalCoprimePart _ (Int.natAbs_ne_zero.mpr h₁),
            Nat.radicalPart_mul_radicalCoprimePart _ (Int.natAbs_ne_zero.mpr h₂)]
      _ = (a₁ * a₂).natAbs := (Int.natAbs_mul a₁ a₂).symm
  exact Nat.eq_radicalPart_and_radicalCoprimePart_of_mul_eq h12 ha0 hsmooth hcop hmul

/-- Complete multiplicativity of `gammaPart n` on nonzero integers. -/
theorem gammaPart_mul (n : ℤ) {a₁ a₂ : ℤ} (h₁ : a₁ ≠ 0) (h₂ : a₂ ≠ 0) :
    gammaPart n (a₁ * a₂) = gammaPart n a₁ * gammaPart n a₂ :=
  (gammaPart_and_tauPart_mul n h₁ h₂).1.symm

/-- Complete multiplicativity of `tauPart n` on nonzero integers. -/
theorem tauPart_mul (n : ℤ) {a₁ a₂ : ℤ} (h₁ : a₁ ≠ 0) (h₂ : a₂ ≠ 0) :
    tauPart n (a₁ * a₂) = tauPart n a₁ * tauPart n a₂ :=
  (gammaPart_and_tauPart_mul n h₁ h₂).2.symm

private lemma primeFactors_prod_filter_factorization_pow (m : ℕ) (P : ℕ → Prop)
    [DecidablePred P] :
    (∏ p ∈ m.primeFactors.filter P, p ^ m.factorization p).primeFactors =
      m.primeFactors.filter P := by
  have hprod_pos : 0 < ∏ p ∈ m.primeFactors.filter P, p ^ m.factorization p :=
    Finset.prod_pos fun p hp ↦
      pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_of_mem_filter p hp)) _
  ext q
  simp only [Nat.mem_primeFactors, ne_eq, hprod_pos.ne', not_false_eq_true, and_true]
  constructor
  · rintro ⟨hq, hqdvd⟩
    rcases (Prime.dvd_finsetProd_iff hq.prime _).mp hqdvd with ⟨p, hp, hqp⟩
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter p hp)
    have hq_eq_p : q = p :=
      ((hp_prime.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow hqp)).symm
    exact hq_eq_p ▸ hp
  · intro hq
    have hq_mem : q ∈ m.primeFactors := Finset.mem_of_mem_filter q hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hm0 : m ≠ 0 := by rintro rfl; simp at hq_mem
    have hexp : 0 < m.factorization q :=
      hq_prime.factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hq_mem)
    exact ⟨hq_prime, dvd_trans (dvd_pow_self q hexp.ne')
      (Finset.dvd_prod_of_mem (fun p ↦ p ^ m.factorization p) hq)⟩

/-- The prime factors of `gammaPart n a` are precisely the prime factors of `a.natAbs` dividing
`n`. -/
theorem gammaPart_primeFactors (n a : ℤ) :
    (gammaPart n a).primeFactors =
      a.natAbs.primeFactors.filter (fun p : ℕ ↦ (p : ℤ) ∣ n) := by
  rw [gammaPart_eq_prod]
  exact primeFactors_prod_filter_factorization_pow a.natAbs (fun p : ℕ ↦ (p : ℤ) ∣ n)

/-- The prime factors of `tauPart n a` are precisely the prime factors of `a.natAbs` not dividing
`n`. -/
theorem tauPart_primeFactors (n a : ℤ) :
    (tauPart n a).primeFactors =
      a.natAbs.primeFactors.filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ n) := by
  rw [tauPart_eq_prod]
  exact primeFactors_prod_filter_factorization_pow a.natAbs (fun p : ℕ ↦ ¬ (p : ℤ) ∣ n)

/-- For every nonzero integer `a` and integer `n`, `gammaPart n a * tauPart n a = a.natAbs`. -/
theorem gammaPart_mul_tauPart_eq_natAbs {a : ℤ} (ha : a ≠ 0) (n : ℤ) :
    gammaPart n a * tauPart n a = a.natAbs :=
  Nat.radicalPart_mul_radicalCoprimePart n.natAbs (Int.natAbs_ne_zero.mpr ha)

/-- For every positive integer `a` and integer `n`, `(gammaPart n a * tauPart n a : ℤ) = a`. -/
theorem gammaPart_mul_tauPart_of_pos {a : ℤ} (ha : 0 < a) (n : ℤ) :
    (gammaPart n a * tauPart n a : ℤ) = a := by
  rw [← Nat.cast_mul, gammaPart_mul_tauPart_eq_natAbs ha.ne' n, Int.natAbs_of_nonneg ha.le]

/-- For every positive natural number `a` and integer `n`, `gammaPart n a * tauPart n a = a`. -/
theorem gammaPart_mul_tauPart_nat {a : ℕ} (ha : 0 < a) (n : ℤ) :
    gammaPart n a * tauPart n a = a := by
  simpa using gammaPart_mul_tauPart_eq_natAbs (Int.natCast_ne_zero.mpr ha.ne') n

/-- Counterexample for negative `a`: since `gammaPart n a` and `tauPart n a` are positive products
of prime powers, their product equals `|a|` rather than `a` when `a < 0`. -/
theorem lemma1_part1_neg_counterexample :
    ∃ (a n : ℤ), a ≠ 0 ∧ (gammaPart n a * tauPart n a : ℤ) ≠ a := by
  refine ⟨-6, 2, by norm_num, ?_⟩
  have h : gammaPart 2 (-6) * tauPart 2 (-6) = 6 := by
    simpa using gammaPart_mul_tauPart_eq_natAbs (a := -6) (by norm_num) 2
  rw [← Nat.cast_mul, h]
  norm_num

/-- The radical of `gammaPart n a` divides `n` in `ℤ`. -/
theorem radical_gammaPart_dvd (a n : ℤ) :
    (UniqueFactorizationMonoid.radical (gammaPart n a) : ℤ) ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact dvd_zero _
  · rw [Int.radical_natCast, Int.natCast_dvd]
    exact (Nat.isRadicalSmooth_iff_radical_dvd (Int.natAbs_ne_zero.mpr hn)
      (gammaPart_pos n a).ne').mp (Nat.isRadicalSmooth_radicalPart n.natAbs a.natAbs)

/-- `tauPart n a` is coprime to `n.natAbs`. -/
theorem coprime_tauPart (a n : ℤ) : Nat.Coprime (tauPart n a) n.natAbs :=
  Nat.coprime_radicalCoprimePart n.natAbs a.natAbs

/-- The integer greatest common divisor of `tauPart n a` and `n` is `1`. -/
theorem int_gcd_tauPart (a n : ℤ) : Int.gcd (tauPart n a) n = 1 := by
  simpa [Int.gcd] using (coprime_tauPart a n).gcd_eq_one

private lemma dvd_radical_natAbs_iff {n : ℤ} (hn : n ≠ 0) {p : ℕ} (hp : p.Prime) :
    p ∣ (UniqueFactorizationMonoid.radical n).natAbs ↔ p ∣ n.natAbs := by
  rw [← Int.radical_natAbs_eq_radical, Int.natAbs_natCast]
  exact UniqueFactorizationMonoid.dvd_radical_iff_of_irreducible hp (Int.natAbs_ne_zero.mpr hn)

/-- Replacing a nonzero integer `n` by its radical does not change `gammaPart n a`. -/
theorem gammaPart_radical (a : ℤ) {n : ℤ} (hn : n ≠ 0) :
    gammaPart (UniqueFactorizationMonoid.radical n) a = gammaPart n a := by
  rw [gammaPart, gammaPart, Nat.radicalPart_def, Nat.radicalPart_def]
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext p
  simp only [Finset.mem_filter]
  exact and_congr_right fun hp ↦ dvd_radical_natAbs_iff hn (Nat.prime_of_mem_primeFactors hp)

/-- Replacing a nonzero integer `n` by its radical does not change `tauPart n a`. -/
theorem tauPart_radical (a : ℤ) {n : ℤ} (hn : n ≠ 0) :
    tauPart (UniqueFactorizationMonoid.radical n) a = tauPart n a := by
  rw [tauPart, tauPart, Nat.radicalCoprimePart_def, Nat.radicalCoprimePart_def]
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext p
  simp only [Finset.mem_filter]
  exact and_congr_right fun hp ↦
    not_congr (dvd_radical_natAbs_iff hn (Nat.prime_of_mem_primeFactors hp))

/-- `gammaPart n a` and `tauPart n a` are always coprime. -/
theorem coprime_gammaPart_tauPart (a n : ℤ) :
    Nat.Coprime (gammaPart n a) (tauPart n a) :=
  Nat.coprime_radicalPart_radicalCoprimePart n.natAbs a.natAbs

end GammaTau

/-! ### Multiplicativity Criteria for Euler's Totient Function -/

section TotientCriteria

/-- For positive natural numbers `n, m`, `(n * m).totient = n.totient * m.totient` holds if and
only if `n` and `m` are coprime. -/
theorem totient_mul_eq_mul_iff {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    (n * m).totient = n.totient * m.totient ↔ n.Coprime m := by
  constructor
  · intro h
    have hmul := Nat.totient_gcd_mul_totient_mul n m
    rw [h] at hmul
    have hpos : 0 < n.totient * m.totient :=
      Nat.mul_pos (Nat.totient_pos.mpr hn) (Nat.totient_pos.mpr hm)
    have hgcd_eq : (n.gcd m).totient = n.gcd m :=
      Nat.eq_of_mul_eq_mul_right hpos (by linarith)
    have hgcd_pos : 0 < n.gcd m := Nat.gcd_pos_of_pos_left m hn
    by_contra hncop
    have hgt : 1 < n.gcd m := by
      have hne : n.gcd m ≠ 1 := hncop
      omega
    exact (Nat.totient_lt (n.gcd m) hgt).ne hgcd_eq
  · exact Nat.totient_mul

/-- For positive natural numbers `n, m`, `(n * m).totient = n * m.totient` holds if and only if
the radical of `n` divides `m`. -/
theorem totient_mul_eq_left_mul_iff {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    (n * m).totient = n * m.totient ↔ UniqueFactorizationMonoid.radical n ∣ m := by
  rw [Nat.radical_dvd_iff hm.ne']
  have hfactor : ∀ p : ℕ, p.Prime → (0 : ℚ) < 1 - (p : ℚ)⁻¹ ∧ 1 - (p : ℚ)⁻¹ < 1 := by
    intro p hp
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
    have hpinv_pos : (0 : ℚ) < (p : ℚ)⁻¹ := inv_pos.mpr (by linarith)
    have hpinv_lt : (p : ℚ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    exact ⟨by linarith, by linarith⟩
  have hpm_pos : (0 : ℚ) < ∏ p ∈ m.primeFactors, (1 - (p : ℚ)⁻¹) :=
    Finset.prod_pos fun p hp ↦ (hfactor p (Nat.prime_of_mem_primeFactors hp)).1
  have hprod_split :
      ∏ p ∈ (n * m).primeFactors, (1 - (p : ℚ)⁻¹) =
        (∏ p ∈ n.primeFactors \ m.primeFactors, (1 - (p : ℚ)⁻¹)) *
          ∏ p ∈ m.primeFactors, (1 - (p : ℚ)⁻¹) := by
    rw [Nat.primeFactors_mul hn.ne' hm.ne', ← Finset.sdiff_union_self_eq_union,
      Finset.prod_union Finset.sdiff_disjoint]
  have hcast_iff :
      (n * m).totient = n * m.totient ↔
        ∏ p ∈ n.primeFactors \ m.primeFactors, (1 - (p : ℚ)⁻¹) = 1 := by
    have hq_iff :
        ((n * m).totient : ℚ) = ((n * m.totient : ℕ) : ℚ) ↔
          (n * m).totient = n * m.totient := Nat.cast_inj
    rw [← hq_iff, Nat.cast_mul, Nat.totient_eq_mul_prod_factors,
      Nat.totient_eq_mul_prod_factors, Nat.cast_mul, hprod_split]
    have hnm_pos : (0 : ℚ) < (n : ℚ) * (m : ℚ) := by positivity
    constructor
    · intro h
      have h1 :
          ((n : ℚ) * (m : ℚ)) * (∏ p ∈ m.primeFactors, (1 - (p : ℚ)⁻¹)) *
              (∏ p ∈ n.primeFactors \ m.primeFactors, (1 - (p : ℚ)⁻¹)) =
            ((n : ℚ) * (m : ℚ)) * (∏ p ∈ m.primeFactors, (1 - (p : ℚ)⁻¹)) * 1 := by
        linarith
      exact mul_left_cancel₀ (mul_pos hnm_pos hpm_pos).ne' h1
    · intro h
      rw [h, one_mul]
      ring
  rw [hcast_iff]
  constructor
  · intro hprod
    rw [← Finset.sdiff_eq_empty_iff_subset]
    by_contra hne
    obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
    have herase_le :
        ∏ q ∈ (n.primeFactors \ m.primeFactors).erase p, (1 - (q : ℚ)⁻¹) ≤ 1 := by
      refine Finset.prod_le_one₀ (fun q hq ↦ ?_) (fun q hq ↦ ?_)
      · exact (hfactor q (Nat.prime_of_mem_primeFactors
          (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hq)).1)).1.le
      · exact (hfactor q (Nat.prime_of_mem_primeFactors
          (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hq)).1)).2.le
    have hlt : ∏ q ∈ n.primeFactors \ m.primeFactors, (1 - (q : ℚ)⁻¹) < 1 := by
      rw [← Finset.mul_prod_erase _ _ hp]
      calc
        (1 - (p : ℚ)⁻¹) * ∏ q ∈ (n.primeFactors \ m.primeFactors).erase p, (1 - (q : ℚ)⁻¹)
            ≤ (1 - (p : ℚ)⁻¹) * 1 :=
              mul_le_mul_of_nonneg_left herase_le (hfactor p hpp).1.le
        _ < 1 := by linarith [(hfactor p hpp).2]
    exact hlt.ne hprod
  · intro hsub
    rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub, Finset.prod_empty]

/-- Generalized totient multiplication formula in terms of `gammaPart` and `tauPart`. -/
theorem totient_mul_eq_gamma_tau {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    (n * m).totient = gammaPart n m * (tauPart n m).totient * n.totient := by
  have hm_eq : m = gammaPart n m * tauPart n m := (gammaPart_mul_tauPart_nat hm n).symm
  have hcop_n : n.Coprime (tauPart n m) := by
    simpa [Int.natAbs_natCast] using (coprime_tauPart m n).symm
  have hcop : (n * gammaPart n m).Coprime (tauPart n m) :=
    hcop_n.mul_left (coprime_gammaPart_tauPart m n)
  have hrad : UniqueFactorizationMonoid.radical (gammaPart n m) ∣ n := by
    have h := radical_gammaPart_dvd m n
    rw [Int.radical_natCast, Int.natCast_dvd_natCast] at h
    exact h
  calc
    (n * m).totient
        = (n * gammaPart n m * tauPart n m).totient := by
          conv_lhs => rw [hm_eq, ← mul_assoc]
    _ = (n * gammaPart n m).totient * (tauPart n m).totient := Nat.totient_mul hcop
    _ = (gammaPart n m * n).totient * (tauPart n m).totient := by rw [mul_comm n]
    _ = (gammaPart n m * n.totient) * (tauPart n m).totient := by
        rw [(totient_mul_eq_left_mul_iff (gammaPart_pos n m) hn).mpr hrad]
    _ = gammaPart n m * (tauPart n m).totient * n.totient := by ring

end TotientCriteria

/-! ### Weighted Simplex Lattice-Point Bounds -/

section SimplexLattice

/-- The set of nonnegative integer lattice points `ν : Fin k → ℕ` in the weighted simplex
`∑ i, ν i * a i ≤ z`. -/
def simplexLatticeSet (k : ℕ) (a : Fin k → ℝ) (z : ℝ) : Set (Fin k → ℕ) :=
  {ν | ∑ i, (ν i : ℝ) * a i ≤ z}

/-- Unfolding identity for `simplexLatticeSet`. -/
theorem simplexLatticeSet_def (k : ℕ) (a : Fin k → ℝ) (z : ℝ) :
    simplexLatticeSet k a z = {ν | ∑ i, (ν i : ℝ) * a i ≤ z} :=
  rfl

/-- Membership characterization for `simplexLatticeSet`. -/
@[simp]
theorem mem_simplexLatticeSet_iff {k : ℕ} {a : Fin k → ℝ} {z : ℝ} {ν : Fin k → ℕ} :
    ν ∈ simplexLatticeSet k a z ↔ ∑ i, (ν i : ℝ) * a i ≤ z :=
  Iff.rfl

/-- When all weights `a i` are strictly positive, `simplexLatticeSet k a z` is finite. -/
theorem simplexLatticeSet_finite {k : ℕ} {a : Fin k → ℝ} (ha : ∀ i, 0 < a i) (z : ℝ) :
    (simplexLatticeSet k a z).Finite := by
  have hsub :
      simplexLatticeSet k a z ⊆ Set.univ.pi (fun i ↦ Set.Iic ⌊max 0 (z / a i)⌋₊) := by
    intro ν hν i _
    have hterm_le : (ν i : ℝ) * a i ≤ ∑ j, (ν j : ℝ) * a j :=
      Finset.single_le_sum (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (ha j).le) (Finset.mem_univ i)
    have hle : (ν i : ℝ) ≤ z / a i := (le_div_iff₀ (ha i)).mpr (le_trans hterm_le hν)
    exact Nat.le_floor (le_trans hle (le_max_right 0 _))
  exact (Set.Finite.pi fun i ↦ Set.finite_Iic _).subset hsub

/-- The number of nonnegative integer lattice points in the weighted simplex
`∑ i, ν i * a i ≤ z`. -/
noncomputable def simplexLatticeCount (k : ℕ) (a : Fin k → ℝ) (z : ℝ) : ℕ :=
  (simplexLatticeSet k a z).ncard

/-- Unfolding identity for `simplexLatticeCount`. -/
theorem simplexLatticeCount_def (k : ℕ) (a : Fin k → ℝ) (z : ℝ) :
    simplexLatticeCount k a z = (simplexLatticeSet k a z).ncard :=
  rfl

private lemma sub_mul_nonneg_of_mem_range_floor {z α : ℝ} (hz : 0 ≤ z) (hα : 0 < α) {m : ℕ}
    (hm : m ∈ Finset.range (⌊z / α⌋₊ + 1)) :
    0 ≤ z - (m : ℝ) * α := by
  have hdiv : (m : ℝ) ≤ z / α :=
    (Nat.le_floor_iff (div_nonneg hz hα.le)).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
  linarith [(le_div_iff₀ hα).mp hdiv]

private lemma pow_succ_sub_pow_succ_le {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (k : ℕ) :
    v ^ (k + 1) - u ^ (k + 1) ≤ (v - u) * ((k + 1 : ℕ) : ℝ) * v ^ k := by
  have hgeom :
      (∑ i ∈ Finset.range (k + 1), v ^ i * u ^ (k - i)) * (v - u) =
        v ^ (k + 1) - u ^ (k + 1) := by
    simpa [Nat.succ_sub_succ_eq_sub] using geom_sum₂_mul v u (k + 1)
  have hsum_le :
      ∑ i ∈ Finset.range (k + 1), v ^ i * u ^ (k - i) ≤ ((k + 1 : ℕ) : ℝ) * v ^ k := by
    calc
      ∑ i ∈ Finset.range (k + 1), v ^ i * u ^ (k - i)
          ≤ ∑ _i ∈ Finset.range (k + 1), v ^ k := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            calc
              v ^ i * u ^ (k - i)
                  ≤ v ^ i * v ^ (k - i) :=
                    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu huv _)
                      (pow_nonneg (le_trans hu huv) _)
              _ = v ^ k := by rw [← pow_add, Nat.add_sub_of_le hik]
      _ = ((k + 1 : ℕ) : ℝ) * v ^ k := by simp
  rw [← hgeom]
  calc
    (∑ i ∈ Finset.range (k + 1), v ^ i * u ^ (k - i)) * (v - u)
        ≤ (((k + 1 : ℕ) : ℝ) * v ^ k) * (v - u) :=
          mul_le_mul_of_nonneg_right hsum_le (sub_nonneg.mpr huv)
    _ = (v - u) * ((k + 1 : ℕ) : ℝ) * v ^ k := by ring

private lemma mul_pow_lt_pow_succ_sub_pow_succ {u v : ℝ} (hu : 0 ≤ u) (huv : u < v)
    {k : ℕ} (hk : 1 ≤ k) :
    (v - u) * ((k + 1 : ℕ) : ℝ) * u ^ k < v ^ (k + 1) - u ^ (k + 1) := by
  have hgeom :
      (∑ i ∈ Finset.range (k + 1), v ^ i * u ^ (k - i)) * (v - u) =
        v ^ (k + 1) - u ^ (k + 1) := by
    simpa [Nat.succ_sub_succ_eq_sub] using geom_sum₂_mul v u (k + 1)
  have hsum_lt :
      ((k + 1 : ℕ) : ℝ) * u ^ k < ∑ i ∈ Finset.range (k + 1), v ^ i * u ^ (k - i) := by
    have hconst : ((k + 1 : ℕ) : ℝ) * u ^ k = ∑ _i ∈ Finset.range (k + 1), u ^ k := by simp
    rw [hconst]
    refine Finset.sum_lt_sum (fun i hi ↦ ?_) ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), ?_⟩
    · have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      calc
        u ^ k = u ^ i * u ^ (k - i) := by rw [← pow_add, Nat.add_sub_of_le hik]
        _ ≤ v ^ i * u ^ (k - i) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu huv.le _) (pow_nonneg hu _)
    · simpa [Nat.sub_self] using pow_lt_pow_left₀ huv hu (Nat.pos_iff_ne_zero.mp hk)
  rw [← hgeom]
  calc
    (v - u) * ((k + 1 : ℕ) : ℝ) * u ^ k
        = (((k + 1 : ℕ) : ℝ) * u ^ k) * (v - u) := by ring
    _ < (∑ i ∈ Finset.range (k + 1), v ^ i * u ^ (k - i)) * (v - u) :=
      mul_lt_mul_of_pos_right hsum_lt (sub_pos.mpr huv)

private lemma simplexLatticeCount_one {a : Fin 1 → ℝ} (ha : ∀ i, 0 < a i) {z : ℝ} (hz : 0 ≤ z) :
    simplexLatticeCount 1 a z = ⌊z / a 0⌋₊ + 1 := by
  have hset :
      simplexLatticeSet 1 a z =
        (fun m : ℕ ↦ fun _ : Fin 1 ↦ m) '' (Finset.range (⌊z / a 0⌋₊ + 1) : Set ℕ) := by
    ext ν
    simp only [mem_simplexLatticeSet_iff, Fin.sum_univ_one, Set.mem_image, Finset.mem_coe,
      Finset.mem_range, Nat.lt_succ_iff]
    constructor
    · intro hle
      exact ⟨ν 0, Nat.le_floor ((le_div_iff₀ (ha 0)).mpr hle),
        funext fun i ↦ by rw [Subsingleton.elim i 0]⟩
    · rintro ⟨m, hm, rfl⟩
      exact (le_div_iff₀ (ha 0)).mp ((Nat.le_floor_iff (div_nonneg hz (ha 0).le)).mp hm)
  have hinj : Function.Injective (fun m : ℕ ↦ fun _ : Fin 1 ↦ m) :=
    fun _ _ h ↦ congrFun h 0
  rw [simplexLatticeCount, hset, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset,
    Finset.card_range]

private lemma simplexLatticeCount_succ {k : ℕ} {a : Fin (k + 1) → ℝ} (ha : ∀ i, 0 < a i) (z : ℝ) :
    simplexLatticeCount (k + 1) a z =
      ∑ m ∈ Finset.range (⌊z / a (Fin.last k)⌋₊ + 1),
        simplexLatticeCount k (Fin.init a) (z - (m : ℝ) * a (Fin.last k)) := by
  set α : ℝ := a (Fin.last k)
  have hα : 0 < α := ha (Fin.last k)
  let s : Finset ℕ := Finset.range (⌊z / α⌋₊ + 1)
  let snocNat : (Fin k → ℕ) → ℕ → (Fin (k + 1) → ℕ) := fun ν' m ↦
    Fin.snoc (α := fun _ ↦ ℕ) ν' m
  let F : ℕ → Set (Fin (k + 1) → ℕ) :=
    fun m ↦ (fun ν' ↦ snocNat ν' m) '' simplexLatticeSet k (Fin.init a) (z - (m : ℝ) * α)
  have hunion : simplexLatticeSet (k + 1) a z = ⋃ m ∈ (s : Set ℕ), F m := by
    ext ν
    simp only [mem_simplexLatticeSet_iff, Set.mem_iUnion, Finset.mem_coe, s, Finset.mem_range,
      Nat.lt_succ_iff, F, Set.mem_image]
    constructor
    · intro hle
      rw [Fin.sum_univ_castSucc] at hle
      have hinit_nonneg : 0 ≤ ∑ i : Fin k, (ν i.castSucc : ℝ) * a i.castSucc :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (ha i.castSucc).le
      have hm_le : ν (Fin.last k) ≤ ⌊z / α⌋₊ :=
        Nat.le_floor ((le_div_iff₀ hα).mpr (by linarith))
      refine ⟨ν (Fin.last k), hm_le, Fin.init ν, ?_, Fin.snoc_init_self ν⟩
      have hsum_eq :
          ∑ i : Fin k, ((Fin.init ν i : ℝ) * Fin.init a i) =
            ∑ i : Fin k, (ν i.castSucc : ℝ) * a i.castSucc := rfl
      linarith
    · rintro ⟨m, _, ν', hν', rfl⟩
      rw [Fin.sum_univ_castSucc]
      have hinit :
          ∑ i : Fin k, ((snocNat ν' m i.castSucc : ℕ) : ℝ) * a i.castSucc =
            ∑ i : Fin k, (ν' i : ℝ) * Fin.init a i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [snocNat, Fin.snoc_castSucc, Fin.init]
      have hlast : ((snocNat ν' m (Fin.last k) : ℕ) : ℝ) * α = (m : ℝ) * α := by
        simp [snocNat, Fin.snoc_last]
      linarith
  have hdisj : (s : Set ℕ).PairwiseDisjoint F := by
    intro m₁ _ m₂ _ hne
    change Disjoint (F m₁) (F m₂)
    rw [Set.disjoint_left]
    rintro ν ⟨ν₁, _, rfl⟩ ⟨ν₂, _, hEq⟩
    have hlast := congrFun hEq (Fin.last k)
    simp only [snocNat, Fin.snoc_last] at hlast
    exact hne hlast.symm
  have hfin : ∀ m ∈ (s : Set ℕ), (F m).Finite := fun m _ ↦
    (simplexLatticeSet_finite (fun i ↦ ha i.castSucc) _).image _
  rw [simplexLatticeCount, hunion, s.finite_toSet.ncard_biUnion hfin hdisj,
    finsum_mem_coe_finset]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hinj : Function.Injective (fun ν' : Fin k → ℕ ↦ snocNat ν' m) := fun ν₁ ν₂ hEq ↦ by
    simpa [snocNat, Fin.init_snoc] using congrArg Fin.init hEq
  exact Set.ncard_image_of_injective _ hinj

/-- Strict lower bound for the lattice-point count in a positive weighted simplex. -/
theorem simplexLatticeCount_gt_lower {k : ℕ} (hk : 1 ≤ k) {a : Fin k → ℝ} (ha : ∀ i, 0 < a i)
    {z : ℝ} (hz : 0 ≤ z) :
    z ^ k / (k.factorial : ℝ) * ∏ i, (a i)⁻¹ < (simplexLatticeCount k a z : ℝ) := by
  induction k, hk using Nat.le_induction generalizing z with
  | base =>
    rw [simplexLatticeCount_one ha hz, Fin.prod_univ_one]
    have hlt : z / a 0 < (⌊z / a 0⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (z / a 0)
    have hcast : ((⌊z / a 0⌋₊ + 1 : ℕ) : ℝ) = (⌊z / a 0⌋₊ : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    simpa [div_eq_mul_inv] using hlt
  | succ k hk ih =>
    set α : ℝ := a (Fin.last k)
    have hα : 0 < α := ha (Fin.last k)
    set M : ℕ := ⌊z / α⌋₊
    set P' : ℝ := ∏ i : Fin k, (Fin.init a i)⁻¹
    have hP'_pos : 0 < P' := Finset.prod_pos fun i _ ↦ inv_pos.mpr (ha i.castSucc)
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
    have hstep_sum_lt :
        (∑ m ∈ Finset.range (M + 1), (z - (m : ℝ) * α) ^ k / (k.factorial : ℝ) * P') <
          (simplexLatticeCount (k + 1) a z : ℝ) := by
      rw [simplexLatticeCount_succ ha z, Nat.cast_sum]
      refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩ ?_
      exact fun m hm ↦
        ih (fun i ↦ ha i.castSucc) (sub_mul_nonneg_of_mem_range_floor hz hα hm)
    let x : ℕ → ℝ := fun m ↦ max 0 (z - (m : ℝ) * α)
    have hx0 : x 0 = z := by simp [x, hz]
    have hxM1 : x (M + 1) = 0 := by
      have hmul : z < ((M + 1 : ℕ) : ℝ) * α := by
        have := (div_lt_iff₀ hα).mp (Nat.lt_floor_add_one (z / α))
        push_cast at this ⊢
        linarith
      exact max_eq_left (by linarith)
    have htele :
        z ^ (k + 1) = ∑ m ∈ Finset.range (M + 1), (x m ^ (k + 1) - x (m + 1) ^ (k + 1)) := by
      rw [Finset.sum_range_sub' (fun m ↦ x m ^ (k + 1)) (M + 1), hx0, hxM1,
        zero_pow (Nat.succ_ne_zero k), sub_zero]
    have hbound :
        z ^ (k + 1) ≤
          α * ((k + 1 : ℕ) : ℝ) * ∑ m ∈ Finset.range (M + 1), (z - (m : ℝ) * α) ^ k := by
      rw [htele, Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm ↦ ?_
      have hz_m : 0 ≤ z - (m : ℝ) * α := sub_mul_nonneg_of_mem_range_floor hz hα hm
      have hxm : x m = z - (m : ℝ) * α := max_eq_right hz_m
      have hxm1_le : x (m + 1) ≤ x m := by
        rw [hxm]; refine max_le hz_m ?_; push_cast; linarith
      have hdiff_le : x m - x (m + 1) ≤ α := by
        rw [hxm]; have hge : z - ((m + 1 : ℕ) : ℝ) * α ≤ x (m + 1) := le_max_right 0 _
        push_cast at hge; linarith
      calc
        x m ^ (k + 1) - x (m + 1) ^ (k + 1)
            ≤ (x m - x (m + 1)) * ((k + 1 : ℕ) : ℝ) * x m ^ k :=
              pow_succ_sub_pow_succ_le (le_max_left 0 _) hxm1_le k
        _ ≤ α * ((k + 1 : ℕ) : ℝ) * x m ^ k := by
              have hnonneg : 0 ≤ ((k + 1 : ℕ) : ℝ) * x m ^ k := by rw [hxm]; positivity
              nlinarith
        _ = α * ((k + 1 : ℕ) : ℝ) * (z - (m : ℝ) * α) ^ k := by rw [hxm]
    have hdiv_le :
        z ^ (k + 1) / ((k + 1).factorial : ℝ) * ∏ i, (a i)⁻¹ ≤
          ∑ m ∈ Finset.range (M + 1), (z - (m : ℝ) * α) ^ k / (k.factorial : ℝ) * P' := by
      have hsum_eq :
          ∑ m ∈ Finset.range (M + 1), (z - (m : ℝ) * α) ^ k / (k.factorial : ℝ) * P' =
            (P' / (k.factorial : ℝ)) * ∑ m ∈ Finset.range (M + 1), (z - (m : ℝ) * α) ^ k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hstep :
          z ^ (k + 1) / (α * ((k + 1 : ℕ) : ℝ)) ≤
            ∑ m ∈ Finset.range (M + 1), (z - (m : ℝ) * α) ^ k :=
        (div_le_iff₀ (by positivity)).mpr (by linarith)
      have hmul := mul_le_mul_of_nonneg_left hstep (div_nonneg hP'_pos.le hfac_pos.le)
      rw [Fin.prod_univ_castSucc, Nat.factorial_succ, Nat.cast_mul, hsum_eq]
      change z ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ)) * (P' * α⁻¹) ≤ _
      have hlhs :
          (P' / (k.factorial : ℝ)) * (z ^ (k + 1) / (α * ((k + 1 : ℕ) : ℝ))) =
            z ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ)) * (P' * α⁻¹) := by
        field_simp
      linarith
    exact lt_of_le_of_lt hdiv_le hstep_sum_lt

private lemma simplexLatticeCount_succ_lt_upper {k : ℕ} (hk : 1 ≤ k) {a : Fin (k + 1) → ℝ}
    (ha : ∀ i, 0 < a i) {z : ℝ} (hz : 0 ≤ z)
    (ih : ∀ {z' : ℝ}, 0 ≤ z' →
      (simplexLatticeCount k (Fin.init a) z' : ℝ) ≤
        (z' + ∑ i, Fin.init a i) ^ k / (k.factorial : ℝ) * ∏ i, (Fin.init a i)⁻¹) :
    (simplexLatticeCount (k + 1) a z : ℝ) <
      (z + ∑ i, a i) ^ (k + 1) / ((k + 1).factorial : ℝ) * ∏ i, (a i)⁻¹ := by
  set α : ℝ := a (Fin.last k)
  have hα : 0 < α := ha (Fin.last k)
  set M : ℕ := ⌊z / α⌋₊
  set S' : ℝ := ∑ i : Fin k, Fin.init a i
  have hS'_nonneg : 0 ≤ S' := Finset.sum_nonneg fun i _ ↦ (ha i.castSucc).le
  set P' : ℝ := ∏ i : Fin k, (Fin.init a i)⁻¹
  have hP'_pos : 0 < P' := Finset.prod_pos fun i _ ↦ inv_pos.mpr (ha i.castSucc)
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have hstep_le :
      (simplexLatticeCount (k + 1) a z : ℝ) ≤
        (P' / (k.factorial : ℝ)) *
          ∑ m ∈ Finset.range (M + 1), (z - (m : ℝ) * α + S') ^ k := by
    rw [simplexLatticeCount_succ ha z, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hle := ih (sub_mul_nonneg_of_mem_range_floor hz hα hm)
    linarith [show (z - (m : ℝ) * α + S') ^ k / (k.factorial : ℝ) * P' =
      P' / (k.factorial : ℝ) * (z - (m : ℝ) * α + S') ^ k by ring]
  let w : ℕ → ℝ := fun m ↦ z + S' + α - (m : ℝ) * α
  have hwM1_nonneg : 0 ≤ w (M + 1) := by
    have hmul : (M : ℝ) * α ≤ z := (le_div_iff₀ hα).mp (Nat.floor_le (div_nonneg hz hα.le))
    simp only [w]; push_cast; linarith
  have htele :
      ∑ m ∈ Finset.range (M + 1), (w m ^ (k + 1) - w (m + 1) ^ (k + 1)) =
        (z + S' + α) ^ (k + 1) - w (M + 1) ^ (k + 1) := by
    rw [Finset.sum_range_sub' (fun m ↦ w m ^ (k + 1)) (M + 1)]; simp [w]
  have hsum_lt :
      α * ((k + 1 : ℕ) : ℝ) * ∑ m ∈ Finset.range (M + 1), (z - (m : ℝ) * α + S') ^ k <
        (z + S' + α) ^ (k + 1) := by
    have hstrict :
        α * ((k + 1 : ℕ) : ℝ) * ∑ m ∈ Finset.range (M + 1), (z - (m : ℝ) * α + S') ^ k <
          ∑ m ∈ Finset.range (M + 1), (w m ^ (k + 1) - w (m + 1) ^ (k + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩ ?_
      intro m hm
      have hz_m : 0 ≤ z - (m : ℝ) * α := sub_mul_nonneg_of_mem_range_floor hz hα hm
      have hwm1 : w (m + 1) = z - (m : ℝ) * α + S' := by simp only [w]; push_cast; ring
      have hdiff : w m - w (m + 1) = α := by simp only [w]; push_cast; ring
      have hlt := mul_pow_lt_pow_succ_sub_pow_succ (u := w (m + 1)) (v := w m)
        (by linarith) (by linarith) hk
      rw [hdiff] at hlt; rw [← hwm1]; exact hlt
    linarith [pow_nonneg hwM1_nonneg (k + 1)]
  have hdiv_lt :
      ∑ m ∈ Finset.range (M + 1), (z - (m : ℝ) * α + S') ^ k <
        (z + S' + α) ^ (k + 1) / (α * ((k + 1 : ℕ) : ℝ)) :=
    (lt_div_iff₀ (by positivity)).mpr (by linarith)
  have hmul_lt := mul_lt_mul_of_pos_left hdiv_lt (div_pos hP'_pos hfac_pos)
  have hrhs :
      (P' / (k.factorial : ℝ)) * ((z + S' + α) ^ (k + 1) / (α * ((k + 1 : ℕ) : ℝ))) =
        (z + ∑ i, a i) ^ (k + 1) / ((k + 1).factorial : ℝ) * ∏ i, (a i)⁻¹ := by
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc, Nat.factorial_succ, Nat.cast_mul]
    have hS : z + (S' + α) = z + S' + α := by ring
    change (P' / (k.factorial : ℝ)) * ((z + S' + α) ^ (k + 1) / (α * ((k + 1 : ℕ) : ℝ))) =
      (z + (S' + α)) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ)) * (P' * α⁻¹)
    rw [hS]; field_simp
  linarith

/-- Non-strict upper bound for the lattice-point count in a positive weighted simplex for all
dimensions `k ≥ 1`. -/
theorem simplexLatticeCount_le_upper {k : ℕ} (hk : 1 ≤ k) {a : Fin k → ℝ} (ha : ∀ i, 0 < a i)
    {z : ℝ} (hz : 0 ≤ z) :
    (simplexLatticeCount k a z : ℝ) ≤
      (z + ∑ i, a i) ^ k / (k.factorial : ℝ) * ∏ i, (a i)⁻¹ := by
  induction k, hk using Nat.le_induction generalizing z with
  | base =>
    rw [simplexLatticeCount_one ha hz, Fin.sum_univ_one, Fin.prod_univ_one]
    have hfl : (⌊z / a 0⌋₊ : ℝ) ≤ z / a 0 := Nat.floor_le (div_nonneg hz (ha 0).le)
    have hcast : ((⌊z / a 0⌋₊ + 1 : ℕ) : ℝ) = (⌊z / a 0⌋₊ : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have ha0 : a 0 ≠ 0 := (ha 0).ne'
    have hrhs : (z + a 0) ^ 1 / ((1 : ℕ).factorial : ℝ) * (a 0)⁻¹ = z / a 0 + 1 := by
      simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
      field_simp
    linarith
  | succ k hk ih =>
    exact (simplexLatticeCount_succ_lt_upper hk ha hz
      (fun hz' ↦ ih (fun i ↦ ha i.castSucc) hz')).le

/-- Strict upper bound for the lattice-point count in a positive weighted simplex for all
dimensions `k ≥ 2`. -/
theorem simplexLatticeCount_lt_upper_of_two_le {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℝ}
    (ha : ∀ i, 0 < a i) {z : ℝ} (hz : 0 ≤ z) :
    (simplexLatticeCount k a z : ℝ) <
      (z + ∑ i, a i) ^ k / (k.factorial : ℝ) * ∏ i, (a i)⁻¹ := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hk' : 1 ≤ k' + 1 := Nat.succ_le_succ (Nat.zero_le _)
  exact simplexLatticeCount_succ_lt_upper hk' ha hz
    (fun hz' ↦ simplexLatticeCount_le_upper hk' (fun i ↦ ha i.castSucc) hz')

/-- Counterexample showing that the strict upper bound fails in dimension `k = 1` (at `a = 1`,
`z = 0`, where both sides equal `1`). -/
theorem lemTen_upper_strict_counterexample :
    ∃ (a : Fin 1 → ℝ) (z : ℝ), (∀ i, 0 < a i) ∧ 0 ≤ z ∧
      ¬ ((simplexLatticeCount 1 a z : ℝ) <
        (z + ∑ i, a i) ^ 1 / ((1 : ℕ).factorial : ℝ) * ∏ i, (a i)⁻¹) := by
  refine ⟨fun _ ↦ 1, 0, fun _ ↦ zero_lt_one, le_rfl, ?_⟩
  rw [simplexLatticeCount_one (fun _ ↦ zero_lt_one) le_rfl]
  norm_num

end SimplexLattice

/-! ### Greatest Common Divisor Invariance Under Congruence -/

section GcdModEq

/-- Congruent integers share the same greatest common divisor with the modulus. -/
theorem int_gcd_eq_of_modEq {a b c : ℤ} (h : a ≡ b [ZMOD c]) : Int.gcd a c = Int.gcd b c := by
  have hdvd : c ∣ b - a := Int.modEq_iff_dvd.mp h
  refine Nat.dvd_antisymm ?_ ?_
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    have h1 : (Int.gcd a c : ℤ) ∣ a := Int.gcd_dvd_left a c
    have h2 : (Int.gcd a c : ℤ) ∣ b - a := dvd_trans (Int.gcd_dvd_right a c) hdvd
    exact Int.natCast_dvd.mp (by simpa using dvd_add h1 h2)
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    have h1 : (Int.gcd b c : ℤ) ∣ b := Int.gcd_dvd_left b c
    have h2 : (Int.gcd b c : ℤ) ∣ b - a := dvd_trans (Int.gcd_dvd_right b c) hdvd
    exact Int.natCast_dvd.mp (by simpa using dvd_sub h1 h2)

end GcdModEq

/-! ### Shared Paper Definitions for Totient Fractions -/

section SharedDefs

/-- The upper endpoint $D = \frac{a \varphi(\gcd(a, b))}{c \gcd(a, b)}$ of the density interval
for linear totient fractions $\varphi(an + b) / (cn + d)$. -/
noncomputable def linearDensityLimit (a : ℕ) (b : ℤ) (c : ℝ) : ℝ :=
  ((a : ℝ) * ((Int.gcd a b).totient : ℝ)) / (c * ((Int.gcd a b : ℕ) : ℝ))

/-- Unfolding identity for `linearDensityLimit`. -/
theorem linearDensityLimit_def (a : ℕ) (b : ℤ) (c : ℝ) :
    linearDensityLimit a b c =
      ((a : ℝ) * ((Int.gcd a b).totient : ℝ)) / (c * ((Int.gcd a b : ℕ) : ℝ)) :=
  rfl

/-- The linear totient fraction $\varphi(an + b) / (cn + d)$ evaluated at `n : ℕ`. -/
noncomputable def linearPhiFraction (a : ℕ) (b : ℤ) (c d : ℝ) (n : ℕ) : ℝ :=
  (((a * (n : ℤ) + b).toNat.totient : ℕ) : ℝ) / (c * (n : ℝ) + d)

/-- Unfolding identity for `linearPhiFraction`. -/
theorem linearPhiFraction_def (a : ℕ) (b : ℤ) (c d : ℝ) (n : ℕ) :
    linearPhiFraction a b c d n =
      (((a * (n : ℤ) + b).toNat.totient : ℕ) : ℝ) / (c * (n : ℝ) + d) :=
  rfl

/-- The set $M$ of admissible positive indices `n` satisfying `n > max (-b / a) (-d / c)` and
$\varphi(an + b) / (cn + d) \le D$. -/
noncomputable def linearAdmissibleSet (a : ℕ) (b : ℤ) (c d : ℝ) : Set ℕ :=
  {n : ℕ | 0 < n ∧ max (-(b : ℝ) / (a : ℝ)) (-d / c) < (n : ℝ) ∧
    linearPhiFraction a b c d n ≤ linearDensityLimit a b c}

/-- Unfolding identity for `linearAdmissibleSet`. -/
theorem linearAdmissibleSet_def (a : ℕ) (b : ℤ) (c d : ℝ) :
    linearAdmissibleSet a b c d =
      {n : ℕ | 0 < n ∧ max (-(b : ℝ) / (a : ℝ)) (-d / c) < (n : ℝ) ∧
        linearPhiFraction a b c d n ≤ linearDensityLimit a b c} :=
  rfl

/-- Membership characterization for `linearAdmissibleSet`. -/
@[simp]
theorem mem_linearAdmissibleSet_iff {a : ℕ} {b : ℤ} {c d : ℝ} {n : ℕ} :
    n ∈ linearAdmissibleSet a b c d ↔
      0 < n ∧ max (-(b : ℝ) / (a : ℝ)) (-d / c) < (n : ℝ) ∧
        linearPhiFraction a b c d n ≤ linearDensityLimit a b c :=
  Iff.rfl

/-- The image set $L = \{\varphi(an + b) / (cn + d) : n \in M\}$ of admissible linear totient
fractions. -/
noncomputable def linearPhiFractionSet (a : ℕ) (b : ℤ) (c d : ℝ) : Set ℝ :=
  linearPhiFraction a b c d '' linearAdmissibleSet a b c d

/-- Unfolding identity for `linearPhiFractionSet`. -/
theorem linearPhiFractionSet_def (a : ℕ) (b : ℤ) (c d : ℝ) :
    linearPhiFractionSet a b c d =
      linearPhiFraction a b c d '' linearAdmissibleSet a b c d :=
  rfl

/-- Membership characterization for `linearPhiFractionSet`. -/
@[simp]
theorem mem_linearPhiFractionSet_iff {a : ℕ} {b : ℤ} {c d : ℝ} {x : ℝ} :
    x ∈ linearPhiFractionSet a b c d ↔
      ∃ n ∈ linearAdmissibleSet a b c d, linearPhiFraction a b c d n = x :=
  Iff.rfl

/-- The set of totient ratios $\varphi(an + b) / \varphi(cn + d)$ for positive integers
`n > max (-b / a) (-d / c)`. -/
def phiRatioSet (a c : ℕ) (b d : ℤ) : Set ℝ :=
  {x : ℝ | ∃ n : ℕ, 0 < n ∧ max (-(b : ℝ) / (a : ℝ)) (-(d : ℝ) / (c : ℝ)) < (n : ℝ) ∧
    x = ((a * (n : ℤ) + b).toNat.totient : ℝ) / ((c * (n : ℤ) + d).toNat.totient : ℝ)}

/-- Unfolding identity for `phiRatioSet`. -/
theorem phiRatioSet_def (a c : ℕ) (b d : ℤ) :
    phiRatioSet a c b d =
      {x : ℝ | ∃ n : ℕ, 0 < n ∧ max (-(b : ℝ) / (a : ℝ)) (-(d : ℝ) / (c : ℝ)) < (n : ℝ) ∧
        x = ((a * (n : ℤ) + b).toNat.totient : ℝ) / ((c * (n : ℤ) + d).toNat.totient : ℝ)} :=
  rfl

/-- Membership characterization for `phiRatioSet`. -/
@[simp]
theorem mem_phiRatioSet_iff {a c : ℕ} {b d : ℤ} {x : ℝ} :
    x ∈ phiRatioSet a c b d ↔
      ∃ n : ℕ, 0 < n ∧ max (-(b : ℝ) / (a : ℝ)) (-(d : ℝ) / (c : ℝ)) < (n : ℝ) ∧
        x = ((a * (n : ℤ) + b).toNat.totient : ℝ) / ((c * (n : ℤ) + d).toNat.totient : ℝ) :=
  Iff.rfl

/-- For `0 < a` and `0 < c`, the density limit `linearDensityLimit a b c` is strictly positive. -/
theorem linearDensityLimit_pos {a : ℕ} (ha : 0 < a) (b : ℤ) {c : ℝ} (hc : 0 < c) :
    0 < linearDensityLimit a b c := by
  rw [linearDensityLimit]
  have hgcd_pos : 0 < Int.gcd a b := Nat.gcd_pos_of_pos_left b.natAbs ha
  have htot_pos : 0 < (Int.gcd a b).totient := Nat.totient_pos.mpr hgcd_pos
  positivity

/-- If `0 < a` and `-b / a < n`, then the integer `a * n + b` is strictly positive. -/
theorem int_mul_add_pos_of_gt_neg_div {a : ℕ} (ha : 0 < a) {b : ℤ} {n : ℕ}
    (hn : -(b : ℝ) / (a : ℝ) < (n : ℝ)) :
    0 < (a : ℤ) * (n : ℤ) + b := by
  have ha_real : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hmul : -(b : ℝ) < (n : ℝ) * (a : ℝ) := (div_lt_iff₀ ha_real).mp hn
  have hr : (0 : ℝ) < ((a : ℤ) * (n : ℤ) + b : ℤ) := by
    push_cast
    linarith
  exact_mod_cast hr

/-- For `0 < a`, `0 < c`, and `max (-b / a) (-d / c) < n`, the fraction
`linearPhiFraction a b c d n` is strictly positive. -/
theorem linearPhiFraction_pos {a : ℕ} (ha : 0 < a) {b : ℤ} {c d : ℝ} (hc : 0 < c) {n : ℕ}
    (hn : max (-(b : ℝ) / (a : ℝ)) (-d / c) < (n : ℝ)) :
    0 < linearPhiFraction a b c d n := by
  rw [linearPhiFraction]
  have hnum : 0 < ((a : ℤ) * (n : ℤ) + b).toNat.totient :=
    Nat.totient_pos.mpr
      (Int.lt_toNat.mpr (int_mul_add_pos_of_gt_neg_div ha (lt_of_le_of_lt (le_max_left _ _) hn)))
  have hden : 0 < c * (n : ℝ) + d := by
    have hmul : -d < (n : ℝ) * c := (div_lt_iff₀ hc).mp (lt_of_le_of_lt (le_max_right _ _) hn)
    linarith
  positivity

end SharedDefs

end Papers.arxiv_2411_11065
