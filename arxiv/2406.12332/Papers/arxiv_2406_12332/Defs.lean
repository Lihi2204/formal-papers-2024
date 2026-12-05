module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tewodros Amdeberhan and Roberto Tauraso, "Congruences for sums of MacMahon's $q$-Catalan
polynomials", arXiv:2406.12332 (2024), https://arxiv.org/abs/2406.12332. Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2406_12332/README.md. -/

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# MacMahon's $q$-Catalan Polynomials and Mod-3 Legendre Symbols

This module defines MacMahon's $q$-Catalan elements
$\mathcal{C}_k(q) = \binom{2k}{k}_q - q \binom{2k}{k + 1}_q$ over arbitrary rings and their
universal polynomial specializations $\mathcal{C}_k(X) \in R[X]$, establishes their evaluations at
small indices and at $q = 1$, proves the denominator-cleared defining identities
$[k + 1]_q \mathcal{C}_k(q) = \binom{2k}{k}_q$ and
$(1 - q^{k + 1}) \mathcal{C}_k(q) = (1 - q) \binom{2k}{k}_q$ over commutative rings, and provides
arithmetic evaluation and periodicity helpers for the mod-$3$ Legendre symbol `legendreSym 3`.

## Main declarations

- `Papers.arxiv_2406_12332.qCatalan`, `Papers.arxiv_2406_12332.qCatalan_def`,
  `Papers.arxiv_2406_12332.qCatalan_zero`,
  `Papers.arxiv_2406_12332.qCatalan_one_right`, `Papers.arxiv_2406_12332.qCatalan_two`,
  `Papers.arxiv_2406_12332.qCatalan_three`,
  `Papers.arxiv_2406_12332.qCatalan_one_left`, `Papers.arxiv_2406_12332.map_qCatalan`:
  MacMahon's $q$-Catalan elements over a
  ring, small-index evaluations, specialization $\mathcal{C}_k(1) = C_k$ to the Catalan numbers,
  and ring-homomorphism functoriality.
- `Papers.arxiv_2406_12332.polyQCatalan`, `Papers.arxiv_2406_12332.polyQCatalan_def`,
  `Papers.arxiv_2406_12332.polyQCatalan_zero`,
  `Papers.arxiv_2406_12332.polyQCatalan_one`, `Papers.arxiv_2406_12332.eval_polyQCatalan`,
  `Papers.arxiv_2406_12332.map_polyQCatalan`,
  `Papers.arxiv_2406_12332.aeval_polyQCatalan`, `Papers.arxiv_2406_12332.polyQCatalan_eval_one`:
  universal MacMahon $q$-Catalan
  polynomials in $R[X]$ and their evaluation and mapping APIs.
- `Papers.arxiv_2406_12332.qInt_succ_mul_qCatalan`,
  `Papers.arxiv_2406_12332.one_sub_pow_mul_qCatalan`: denominator-cleared
  defining relations $[k + 1]_q \mathcal{C}_k(q) = \binom{2k}{k}_q$ and
  $(1 - q^{k + 1}) \mathcal{C}_k(q) = (1 - q) \binom{2k}{k}_q$ over commutative rings.
- `Papers.arxiv_2406_12332.legendreSym_three_zero`,
  `Papers.arxiv_2406_12332.legendreSym_three_one`,
  `Papers.arxiv_2406_12332.legendreSym_three_two`,
  `Papers.arxiv_2406_12332.legendreSym_three_mod`,
  `Papers.arxiv_2406_12332.legendreSym_three_eq_of_mod_eq`,
  `Papers.arxiv_2406_12332.legendreSym_three_mul_three`,
  `Papers.arxiv_2406_12332.legendreSym_three_mul_three_add_one`,
  `Papers.arxiv_2406_12332.legendreSym_three_mul_three_add_two`,
  `Papers.arxiv_2406_12332.legendreSym_three_three_mul`,
  `Papers.arxiv_2406_12332.legendreSym_three_three_mul_add_one`,
  `Papers.arxiv_2406_12332.legendreSym_three_three_mul_add_two`,
  `Papers.arxiv_2406_12332.legendreSym_three_neg`,
  `Papers.arxiv_2406_12332.legendreSym_three_sub_of_dvd`,
  `Papers.arxiv_2406_12332.legendreSym_three_add_of_dvd`,
  `Papers.arxiv_2406_12332.legendreSym_three_sub_of_dvd_right`: explicit values, residue-class
  periodicity,
  negation, and divisibility-shift lemmas for $\left(\frac{\cdot}{3}\right)$.

## Source correspondence

- `arXiv:2406.12332` (`main.tex`, Section 1 lines 70--74 and
  Section 2 lines 144--162): definition of MacMahon's $q$-Catalan polynomials $\mathcal{C}_k(q)$,
  values $\mathcal{C}_0(q) = \mathcal{C}_1(q) = 1$, $\mathcal{C}_2(q) = 1 + q^2$,
  $\mathcal{C}_3(q) = 1 + q^2 + q^3 + q^4 + q^6$, specialization $\mathcal{C}_k(1) = C_k$,
  defining relation $(1 - q^{k + 1}) \mathcal{C}_k(q) = (1 - q) \binom{2k}{k}_q$, and mod-$3$
  Legendre symbol conventions.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_12332

open QAnalogue

section QCatalanRing

variable {A B : Type*} [Ring A] [Ring B]

/-- MacMahon's $q$-Catalan element
$\mathcal{C}_k(q) = \binom{2k}{k}_q - q \binom{2k}{k + 1}_q$ in a ring `A`. -/
def qCatalan (q : A) (k : ℕ) : A :=
  qBinom q (2 * k) k - q * qBinom q (2 * k) (k + 1)

/-- Explicit unfolding of `Papers.arxiv_2406_12332.qCatalan` in terms of
`Papers.arxiv_2406_12332.qBinom`. -/
lemma qCatalan_def (q : A) (k : ℕ) :
    qCatalan q k = qBinom q (2 * k) k - q * qBinom q (2 * k) (k + 1) := rfl

/-- Base case $\mathcal{C}_0(q) = 1$ in a ring `A`. -/
@[simp, grind =]
lemma qCatalan_zero (q : A) : qCatalan q 0 = 1 := by
  simp [qCatalan_def]

/-- Evaluation $\mathcal{C}_1(q) = 1$ in a ring `A`. -/
@[simp, grind =]
lemma qCatalan_one_right (q : A) : qCatalan q 1 = 1 := by
  rw [qCatalan_def, show 2 * 1 = 2 from rfl, show 1 + 1 = 2 from rfl, qBinom_one_right,
    qBinom_self, qInt_succ, qInt_one_right, pow_one, mul_one, add_sub_cancel_right]

/-- Specialization $\mathcal{C}_k(1) = C_k$ at $q = 1$ to the $k$-th Catalan number in a
ring `A`. -/
@[simp, grind =]
lemma qCatalan_one_left (k : ℕ) : qCatalan (1 : A) k = (catalan k : A) := by
  have hcat : (k + 1) * catalan k = (2 * k).choose k := by
    rw [succ_mul_catalan_eq_centralBinom, Nat.centralBinom_eq_two_mul_choose]
  have hch : (2 * k).choose (k + 1) * (k + 1) = (2 * k).choose k * k := by
    simpa [Nat.two_mul] using Nat.choose_succ_right_eq (2 * k) k
  have hadd : (2 * k).choose (k + 1) + catalan k = (2 * k).choose k := by
    apply Nat.mul_right_cancel (Nat.succ_pos k)
    linarith
  rw [qCatalan_def, qBinom_one_left, qBinom_one_left, one_mul, ← hadd, Nat.cast_add,
    add_sub_cancel_left]

/-- Every ring homomorphism between rings preserves `Papers.arxiv_2406_12332.qCatalan`. -/
lemma map_qCatalan (f : A →+* B) (q : A) (k : ℕ) :
    f (qCatalan q k) = qCatalan (f q) k := by
  simp [qCatalan_def, map_qBinom]

end QCatalanRing

section PolyQCatalan
open scoped Polynomial

/-- The universal MacMahon $q$-Catalan polynomial $\mathcal{C}_k(X) \in R[X]$ over a ring `R`. -/
noncomputable def polyQCatalan (R : Type*) [Ring R] (k : ℕ) : R[X] :=
  qCatalan (Polynomial.X : R[X]) k

/-- Explicit unfolding of `Papers.arxiv_2406_12332.polyQCatalan` in terms of
`Papers.arxiv_2406_12332.qCatalan`. -/
lemma polyQCatalan_def (R : Type*) [Ring R] (k : ℕ) :
    polyQCatalan R k = qCatalan (Polynomial.X : R[X]) k := rfl

/-- Base case $\mathcal{C}_0(X) = 1$ in $R[X]$ over a ring `R`. -/
@[simp, grind =]
lemma polyQCatalan_zero (R : Type*) [Ring R] : polyQCatalan R 0 = 1 :=
  qCatalan_zero _

/-- Evaluation $\mathcal{C}_1(X) = 1$ in $R[X]$ over a ring `R`. -/
@[simp, grind =]
lemma polyQCatalan_one (R : Type*) [Ring R] : polyQCatalan R 1 = 1 :=
  qCatalan_one_right _

/-- Mapping `Papers.arxiv_2406_12332.polyQCatalan` along a ring homomorphism $f : R \to+* S$ gives
`Papers.arxiv_2406_12332.polyQCatalan` over `S`. -/
@[simp, grind =]
lemma map_polyQCatalan {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (k : ℕ) :
    (polyQCatalan R k).map f = polyQCatalan S k := by
  simpa [polyQCatalan_def] using map_qCatalan (Polynomial.mapRingHom f) (Polynomial.X : R[X]) k

/-- Algebra evaluation of `Papers.arxiv_2406_12332.polyQCatalan` at $q \in A$ recovers
`Papers.arxiv_2406_12332.qCatalan`. -/
@[simp, grind =]
lemma aeval_polyQCatalan {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (q : A) (k : ℕ) :
    Polynomial.aeval q (polyQCatalan R k) = qCatalan q k := by
  simpa [polyQCatalan_def] using map_qCatalan (Polynomial.aeval q).toRingHom (Polynomial.X : R[X]) k

/-- Evaluating `Papers.arxiv_2406_12332.polyQCatalan` at $q \in R$ recovers
`Papers.arxiv_2406_12332.qCatalan` over any
ring `R`. -/
@[simp, grind =]
lemma eval_polyQCatalan {R : Type*} [Ring R] (q : R) (k : ℕ) :
    (polyQCatalan R k).eval q = qCatalan q k := by
  rw [← map_polyQCatalan (algebraMap ℤ R) k, Polynomial.eval_map_algebraMap, aeval_polyQCatalan]

/-- Specialization of `Papers.arxiv_2406_12332.polyQCatalan` at $X = 1$ recovers the $k$-th
Catalan number in any
ring `R`. -/
lemma polyQCatalan_eval_one {R : Type*} [Ring R] (k : ℕ) :
    (polyQCatalan R k).eval 1 = (catalan k : R) := by
  rw [eval_polyQCatalan, qCatalan_one_left]

private lemma polyQCatalan_int_two :
    polyQCatalan ℤ 2 = 1 + Polynomial.X ^ 2 := by
  simp only [polyQCatalan_def, qCatalan_def, show 2 * 2 = 4 from rfl, show 2 + 1 = 3 from rfl,
    qBinom_succ_succ, qBinom_zero_right, qBinom_zero_left_succ]
  ring

private lemma polyQCatalan_int_three :
    polyQCatalan ℤ 3 =
      1 + Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 + Polynomial.X ^ 6 := by
  simp only [polyQCatalan_def, qCatalan_def, show 2 * 3 = 6 from rfl, show 3 + 1 = 4 from rfl,
    qBinom_succ_succ, qBinom_zero_right, qBinom_zero_left_succ]
  ring

/-- Explicit evaluation $\mathcal{C}_2(q) = 1 + q^2$ in any ring `A`. -/
theorem qCatalan_two {A : Type*} [Ring A] (q : A) :
    qCatalan q 2 = 1 + q ^ 2 := by
  have h := aeval_polyQCatalan (R := ℤ) q 2
  rw [polyQCatalan_int_two] at h
  simpa using h.symm

/-- Explicit evaluation $\mathcal{C}_3(q) = 1 + q^2 + q^3 + q^4 + q^6$ in any ring `A`. -/
theorem qCatalan_three {A : Type*} [Ring A] (q : A) :
    qCatalan q 3 = 1 + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 6 := by
  have h := aeval_polyQCatalan (R := ℤ) q 3
  rw [polyQCatalan_int_three] at h
  simpa using h.symm

end PolyQCatalan

section DefiningRelations
open scoped Polynomial

private lemma polyQInt_succ_mul_polyQBinom_central_succ (k : ℕ) :
    polyQInt ℤ (k + 1) * polyQBinom ℤ (2 * k) (k + 1) =
      polyQInt ℤ k * polyQBinom ℤ (2 * k) k := by
  cases k with
  | zero => simp
  | succ m =>
    have hle1 : m + 2 ≤ 2 * (m + 1) := by omega
    have hle2 : m + 1 ≤ 2 * (m + 1) := by omega
    have hsub1 : 2 * (m + 1) - (m + 2) = m := by omega
    have hsub2 : 2 * (m + 1) - (m + 1) = m + 1 := by omega
    have eq1 := qBinom_mul_qFactorial (Polynomial.X : ℤ[X]) hle1
    have eq2 := qBinom_mul_qFactorial (Polynomial.X : ℤ[X]) hle2
    rw [← polyQBinom_def, ← polyQFactorial_def, ← polyQFactorial_def, ← polyQFactorial_def,
      hsub1, polyQFactorial_succ ℤ (m + 1)] at eq1
    rw [← polyQBinom_def, ← polyQFactorial_def, ← polyQFactorial_def, ← polyQFactorial_def,
      hsub2] at eq2
    nth_rw 2 [polyQFactorial_succ ℤ m] at eq2
    have hmul :
        (polyQInt ℤ (m + 2) * polyQBinom ℤ (2 * (m + 1)) (m + 2)) *
          polyQFactorial ℤ (m + 1) * polyQFactorial ℤ m =
        (polyQInt ℤ (m + 1) * polyQBinom ℤ (2 * (m + 1)) (m + 1)) *
          polyQFactorial ℤ (m + 1) * polyQFactorial ℤ m := by
      calc
        (polyQInt ℤ (m + 2) * polyQBinom ℤ (2 * (m + 1)) (m + 2)) *
            polyQFactorial ℤ (m + 1) * polyQFactorial ℤ m
          = polyQBinom ℤ (2 * (m + 1)) (m + 2) *
              ((polyQFactorial ℤ (m + 1) * polyQInt ℤ (m + 2)) * polyQFactorial ℤ m) := by ring
        _ = polyQFactorial ℤ (2 * (m + 1)) := eq1
        _ = polyQBinom ℤ (2 * (m + 1)) (m + 1) *
              (polyQFactorial ℤ (m + 1) * (polyQFactorial ℤ m * polyQInt ℤ (m + 1))) := eq2.symm
        _ = (polyQInt ℤ (m + 1) * polyQBinom ℤ (2 * (m + 1)) (m + 1)) *
              polyQFactorial ℤ (m + 1) * polyQFactorial ℤ m := by ring
    exact (isRegular_polyQFactorial ℤ (m + 1)).right
      ((isRegular_polyQFactorial ℤ m).right hmul)

/-- Denominator-cleared $q$-integer defining relation
$[k + 1]_q \mathcal{C}_k(q) = \binom{2k}{k}_q$ in a commutative ring `A`. -/
theorem qInt_succ_mul_qCatalan {A : Type*} [CommRing A] (q : A) (k : ℕ) :
    qInt q (k + 1) * qCatalan q k = qBinom q (2 * k) k := by
  have habs : qInt q (k + 1) * qBinom q (2 * k) (k + 1) = qInt q k * qBinom q (2 * k) k := by
    have h := congrArg (Polynomial.aeval q) (polyQInt_succ_mul_polyQBinom_central_succ k)
    simpa only [map_mul, aeval_polyQInt, aeval_polyQBinom] using h
  calc
    qInt q (k + 1) * qCatalan q k
      = qInt q (k + 1) * qBinom q (2 * k) k -
          q * (qInt q (k + 1) * qBinom q (2 * k) (k + 1)) := by
        rw [qCatalan_def]
        ring
    _ = (1 + q * qInt q k) * qBinom q (2 * k) k -
          q * (qInt q k * qBinom q (2 * k) k) := by
        rw [habs, qInt_succ']
    _ = qBinom q (2 * k) k := by ring

/-- Denominator-cleared power defining relation
$(1 - q^{k + 1}) \mathcal{C}_k(q) = (1 - q) \binom{2k}{k}_q$ in a commutative ring `A`. -/
theorem one_sub_pow_mul_qCatalan {A : Type*} [CommRing A] (q : A) (k : ℕ) :
    (1 - q ^ (k + 1)) * qCatalan q k = (1 - q) * qBinom q (2 * k) k := by
  rw [← one_sub_mul_qInt q (k + 1), mul_assoc, qInt_succ_mul_qCatalan]

end DefiningRelations

section LegendreSymThree

/-- The mod-$3$ Legendre symbol vanishes at $0$: $\left(\frac{0}{3}\right) = 0$. -/
@[grind =]
lemma legendreSym_three_zero : legendreSym 3 0 = 0 :=
  legendreSym.at_zero 3

/-- Evaluation of the mod-$3$ Legendre symbol at $1$: $\left(\frac{1}{3}\right) = 1$. -/
@[grind =]
lemma legendreSym_three_one : legendreSym 3 1 = 1 :=
  legendreSym.at_one 3

/-- Evaluation of the mod-$3$ Legendre symbol at $2$: $\left(\frac{2}{3}\right) = -1$. -/
@[simp, grind =]
lemma legendreSym_three_two : legendreSym 3 2 = -1 := by decide

/-- Periodic reduction of the mod-$3$ Legendre symbol modulo $3$:
$\left(\frac{a}{3}\right) = \left(\frac{a \bmod 3}{3}\right)$. -/
lemma legendreSym_three_mod (a : ℤ) : legendreSym 3 a = legendreSym 3 (a % 3) := by
  simpa using legendreSym.mod 3 a

/-- Two integers with equal remainders modulo $3$ have the same mod-$3$ Legendre symbol. -/
lemma legendreSym_three_eq_of_mod_eq {a b : ℤ} (h : a % 3 = b % 3) :
    legendreSym 3 a = legendreSym 3 b := by
  rw [legendreSym_three_mod a, legendreSym_three_mod b, h]

/-- Vanishing of the mod-$3$ Legendre symbol on right multiples $k \cdot 3$. -/
@[simp, grind =]
lemma legendreSym_three_mul_three (k : ℤ) : legendreSym 3 (k * 3) = 0 := by
  rw [legendreSym_three_mod, Int.mul_emod_left, legendreSym_three_zero]

/-- Evaluation $\left(\frac{k \cdot 3 + 1}{3}\right) = 1$ for any integer $k$. -/
@[simp, grind =]
lemma legendreSym_three_mul_three_add_one (k : ℤ) : legendreSym 3 (k * 3 + 1) = 1 := by
  rw [legendreSym_three_mod, show (k * 3 + 1) % 3 = 1 by omega, legendreSym_three_one]

/-- Evaluation $\left(\frac{k \cdot 3 + 2}{3}\right) = -1$ for any integer $k$. -/
@[simp, grind =]
lemma legendreSym_three_mul_three_add_two (k : ℤ) : legendreSym 3 (k * 3 + 2) = -1 := by
  rw [legendreSym_three_mod, show (k * 3 + 2) % 3 = 2 by omega, legendreSym_three_two]

/-- Vanishing of the mod-$3$ Legendre symbol on left multiples $3 k$. -/
@[simp, grind =]
lemma legendreSym_three_three_mul (k : ℤ) : legendreSym 3 (3 * k) = 0 := by
  rw [mul_comm, legendreSym_three_mul_three]

/-- Evaluation $\left(\frac{3 k + 1}{3}\right) = 1$ for any integer $k$. -/
@[simp, grind =]
lemma legendreSym_three_three_mul_add_one (k : ℤ) : legendreSym 3 (3 * k + 1) = 1 := by
  rw [mul_comm, legendreSym_three_mul_three_add_one]

/-- Evaluation $\left(\frac{3 k + 2}{3}\right) = -1$ for any integer $k$. -/
@[simp, grind =]
lemma legendreSym_three_three_mul_add_two (k : ℤ) : legendreSym 3 (3 * k + 2) = -1 := by
  rw [mul_comm, legendreSym_three_mul_three_add_two]

/-- Oddness of the mod-$3$ Legendre symbol under negation:
$\left(\frac{-a}{3}\right) = -\left(\frac{a}{3}\right)$. -/
@[simp, grind =]
lemma legendreSym_three_neg (a : ℤ) : legendreSym 3 (-a) = -legendreSym 3 a := by
  have hneg1 : legendreSym 3 (-1) = -1 := by decide
  rw [neg_eq_neg_one_mul, legendreSym.mul 3 (-1) a, hneg1, neg_one_mul]

/-- Subtracting from a multiple of $3$ negates the mod-$3$ Legendre symbol: if $3 \mid n$, then
$\left(\frac{n - a}{3}\right) = -\left(\frac{a}{3}\right)$. -/
lemma legendreSym_three_sub_of_dvd {n a : ℤ} (hn : (3 : ℤ) ∣ n) :
    legendreSym 3 (n - a) = -legendreSym 3 a := by
  rw [← legendreSym_three_neg]
  apply legendreSym_three_eq_of_mod_eq
  obtain ⟨k, rfl⟩ := hn
  omega

/-- Adding a multiple of $3$ preserves the mod-$3$ Legendre symbol: if $3 \mid n$, then
$\left(\frac{n + a}{3}\right) = \left(\frac{a}{3}\right)$. -/
lemma legendreSym_three_add_of_dvd {n a : ℤ} (hn : (3 : ℤ) ∣ n) :
    legendreSym 3 (n + a) = legendreSym 3 a := by
  apply legendreSym_three_eq_of_mod_eq
  obtain ⟨k, rfl⟩ := hn
  omega

/-- Subtracting a multiple of $3$ preserves the mod-$3$ Legendre symbol: if $3 \mid n$, then
$\left(\frac{a - n}{3}\right) = \left(\frac{a}{3}\right)$. -/
lemma legendreSym_three_sub_of_dvd_right {n a : ℤ} (hn : (3 : ℤ) ∣ n) :
    legendreSym 3 (a - n) = legendreSym 3 a := by
  apply legendreSym_three_eq_of_mod_eq
  obtain ⟨k, rfl⟩ := hn
  omega

end LegendreSymThree

end Papers.arxiv_2406_12332
