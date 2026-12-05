module

/-
Source paper attribution (adapted work):
  Title: The combinatorial structure and value distributions of plateaued functions
  Authors: Lukas Kölsch, Alexandr Polujan
  Source: https://arxiv.org/abs/2410.00611 (arXiv:2410.00611; DOI: 10.1007/s00145-026-09578-5)
  Source license: CC-BY-4.0 (https://creativecommons.org/licenses/by/4.0/),
    copyright (c) 2026 the author(s), provided without warranties
    (https://creativecommons.org/licenses/by/4.0/legalcode).
  Formalization license: Apache-2.0
  Modifications: Formalized in Lean 4 for Formal Papers; adapted statements, definitions, and
    proofs;
    no endorsement by the original authors is implied. See Papers/arxiv-2410.00611/README.md.
-/

public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import Papers.arxiv_2410_00611.AlmostBalancedWalsh
public import Papers.arxiv_2410_00611.CyclotomicWalsh

import PaperLib.FieldTheory.Finite.PowerWaring
import Mathlib.FieldTheory.Finite.Trace

/-!
# Relative-Trace Gold Monomials, Plateauedness, Value Distributions, and Counterexamples

Formalization of the relative-trace Gold monomial construction
$F(x) = \mathrm{Tr}_{E/K}(x^{2^r + 1})$ from $\mathbb{F}_{2^n}$ to $\mathbb{F}_{2^{n/2}}$,
quadratic radical autocorrelation of the absolute Gold trace $\mathrm{Tr}_{E/\mathbb{F}_2}(x^{2^r +
1})$, single-amplitude plateauedness, surjectivity, almost balancedness, exact preimage
cardinalities, positive non-vacuity witness on $\mathbb{F}_{2^6} \to \mathbb{F}_{2^3}$, and
explicit counterexamples on $\mathbb{F}_{2^4} \to \mathbb{F}_{2^2}$ and $\mathbb{F}_{2^8} \to
\mathbb{F}_{2^4}$ when $(n / 2) / \gcd(r, n)$ is even, for Lukas Kölsch and Alexandr Polujan, *The
combinatorial structure and value distributions of plateaued functions* (`arXiv:2410.00611`,
`REVISION3_publication.tex`).

## Main declarations

* **Gold relative-trace mapping**: `goldTraceMap`, `goldTraceMap_apply`, `goldTraceMap_def`,
  `goldTraceMap_zero`.
* **Exponent greatest common divisors & Gold scalar plateauedness**:
  `gcd_two_pow_add_one_two_pow_sub_one`, `gcd_two_pow_add_one_two_pow_half_sub_one`,
  `isTPlateauedScalar_trace_pow_two_pow_add_one`.
* **Main Gold relative-trace theorem & positive witness**: `thm_gold`, `thm_gold_frobeniusPow`,
  `gold_trace_n6_r1_witness`.
* **Even-quotient counterexamples**: `erratum_gold_trace_n4_r1_counterexample`,
  `erratum_gold_trace_n8_r1_counterexample`.

## Source correspondence

* Section 5.2 (`\label{sec 4.2}`): Theorem 5.8 (`\label{thm:gold}`), proved under standard Lean
  axioms via quadratic radical dimension counting for $G_1(y) = \mathrm{Tr}_{E/\mathbb{F}_2}(y^{2^r
  + 1})$, $(2^d + 1)$-to-$1$ zero-frequency Walsh congruence, and zero-frequency Fourier inversion.

## Formalization notes

* In Theorem 5.8 (`\label{thm:gold}`), the hypothesis that $n / \gcd(r, n)$ is even does not by
  itself imply $\gcd(2^d + 1, 2^{n/2} - 1) = 1$ (where $d = \gcd(r, n)$): writing $n / d = 2 q$
  with $q = (n / 2) / d$, we have $2^{n/2} - 1 = (2^d)^q - 1 \equiv (-1)^q - 1 \pmod{2^d + 1}$, so
  $\gcd(2^d + 1, 2^{n/2} - 1) = 1$ holds if and only if $(n / 2) / d$ is odd (equivalently
  $n / d \equiv 2 \pmod 4$). When $(n / 2) / d$ is even:
  * For $n = 4, r = 1$ ($d = 1 \ne 2 = n / 2$), `erratum_gold_trace_n4_r1_counterexample` shows on
    $\mathbb{F}_{2^4} \to \mathbb{F}_{2^2}$ that $|F^{-1}(0)| = 4 \ne 10$, $|F^{-1}(1)| = 0 \ne 2$,
    $F$ is not surjective, $F$ is not single-amplitude $t$-plateaued for any $t$, and $F$ is not
    almost balanced of type `(+)` (though it is almost balanced of type `(-)` on its $3$-element
    image with nonempty fiber sizes $4, 6, 6$).
  * For $n = 8, r = 1$ ($d = 1 \ne 4 = n / 2$), `erratum_gold_trace_n8_r1_counterexample` shows on
    $\mathbb{F}_{2^8} \to \mathbb{F}_{2^4}$ that $F$ is surjective with three distinct fiber sizes
    $16, 24, 12$, so $F$ is neither single-amplitude plateaued nor almost balanced.
  `thm_gold` and `thm_gold_frobeniusPow` include the sharp parity hypothesis
  `Odd ((n / 2) / Nat.gcd r n)`.
-/

public section

namespace Papers.arxiv_2410_00611

open Finset

/-! ### Definition of the Gold Relative-Trace Mapping -/

section GoldTraceDef

/-- The Gold relative-trace monomial mapping $x \mapsto \mathrm{Tr}_{E/K}(x^{2^r + 1})$ from an
extension ring $E$ to a base ring $K$. -/
noncomputable def goldTraceMap (K E : Type*) [CommRing K] [CommRing E] [Algebra K E] (r : ℕ)
    (x : E) : K :=
  Algebra.trace K E (x ^ (2 ^ r + 1))

/-- Evaluation of `goldTraceMap` at $x \in E$. -/
@[simp, grind =]
lemma goldTraceMap_apply (K E : Type*) [CommRing K] [CommRing E] [Algebra K E] (r : ℕ) (x : E) :
    goldTraceMap K E r x = Algebra.trace K E (x ^ (2 ^ r + 1)) := by rfl

/-- Unapplied definitional characterization of `goldTraceMap`. -/
lemma goldTraceMap_def (K E : Type*) [CommRing K] [CommRing E] [Algebra K E] (r : ℕ) :
    goldTraceMap K E r = fun x ↦ Algebra.trace K E (x ^ (2 ^ r + 1)) := by rfl

/-- `goldTraceMap` sends $0$ to $0$. -/
@[grind =]
lemma goldTraceMap_zero (K E : Type*) [CommRing K] [CommRing E] [Algebra K E] (r : ℕ) :
    goldTraceMap K E r 0 = 0 := by
  rw [goldTraceMap_apply, zero_pow (Nat.succ_ne_zero _), map_zero]

end GoldTraceDef

/-! ### Exponent Greatest Common Divisors and Quadratic Radical of Gold Trace -/

section ExponentGcdAndRadical

private lemma two_pow_eq_neg_one_zmod (d : ℕ) :
    (2 : ZMod (2 ^ d + 1)) ^ d = -1 := by
  have h0 : ((2 ^ d + 1 : ℕ) : ZMod (2 ^ d + 1)) = 0 := CharP.cast_eq_zero _ _
  push_cast at h0
  exact eq_neg_of_add_eq_zero_left h0

private lemma two_pow_eq_one_zmod {g k : ℕ} (hdvd : g ∣ 2 ^ k - 1) :
    (2 : ZMod g) ^ k = 1 := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have h0 : ((2 ^ k - 1 : ℕ) : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff (2 ^ k - 1) g).mpr hdvd
  rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h0
  exact sub_eq_zero.mp h0

private lemma two_pow_eq_neg_one_of_dvd_add_one {g k : ℕ} (hdvd : g ∣ 2 ^ k + 1) :
    (2 : ZMod g) ^ k = -1 := by
  have h0 : ((2 ^ k + 1 : ℕ) : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff (2 ^ k + 1) g).mpr hdvd
  push_cast at h0
  exact eq_neg_of_add_eq_zero_left h0

private lemma r_pos_of_even_div_gcd {n r : ℕ} (hn : 1 ≤ n) (heven : Even (n / Nat.gcd r n)) :
    1 ≤ r := by
  by_contra hr0
  have hr : r = 0 := by omega
  rw [hr, Nat.gcd_zero_left, Nat.div_self hn] at heven
  rcases heven with ⟨k, hk⟩
  omega

private lemma gcd_two_mul_eq_two_mul_gcd {n r : ℕ} (hn : 1 ≤ n) (heven : Even (n / Nat.gcd r n)) :
    Nat.gcd (2 * r) n = 2 * Nat.gcd r n := by
  set d := Nat.gcd r n
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right r (by omega)
  set q₁ := r / d
  set q₂ := n / d
  have hr_eq : r = d * q₁ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left r n)).symm
  have hn_eq : n = d * q₂ := (Nat.mul_div_cancel' (Nat.gcd_dvd_right r n)).symm
  have hcop : Nat.Coprime q₁ q₂ := Nat.coprime_div_gcd_div_gcd hd_pos
  have ⟨m, hm⟩ := heven
  have hq₂ : q₂ = 2 * m := by omega
  have hcop_m : Nat.Coprime q₁ m := by
    rw [hq₂] at hcop
    exact hcop.coprime_mul_left_right
  calc
    Nat.gcd (2 * r) n = Nat.gcd (2 * d * q₁) (2 * d * m) := by
      rw [hr_eq, hn_eq, hq₂]; ring_nf
    _ = 2 * d * Nat.gcd q₁ m := Nat.gcd_mul_left (2 * d) q₁ m
    _ = 2 * d := by rw [hcop_m.gcd_eq_one, mul_one]

/-- When $1 \le n$ and $n / \gcd(r, n)$ is even, $\gcd(2^r + 1, 2^n - 1) = 2^{\gcd(r, n)} + 1$. -/
theorem gcd_two_pow_add_one_two_pow_sub_one {n r : ℕ} (hn : 1 ≤ n)
    (heven : Even (n / Nat.gcd r n)) :
    Nat.gcd (2 ^ r + 1) (2 ^ n - 1) = 2 ^ Nat.gcd r n + 1 := by
  set d := Nat.gcd r n
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right r (by omega)
  have hr_pos : 1 ≤ r := r_pos_of_even_div_gcd hn heven
  set q₁ := r / d
  set q₂ := n / d
  have hr_eq : r = d * q₁ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left r n)).symm
  have hn_eq : n = d * q₂ := (Nat.mul_div_cancel' (Nat.gcd_dvd_right r n)).symm
  have hcop : Nat.Coprime q₁ q₂ := Nat.coprime_div_gcd_div_gcd hd_pos
  have ⟨m, hm⟩ := heven
  have hq₂ : q₂ = 2 * m := by omega
  have hq₁_odd : Odd q₁ := Nat.not_even_iff_odd.mp fun ⟨k, hk⟩ ↦ by
    have hdvd_gcd : 2 ∣ Nat.gcd q₁ q₂ := Nat.dvd_gcd ⟨k, by omega⟩ ⟨m, hq₂⟩
    rw [hcop.gcd_eq_one] at hdvd_gcd; omega
  have hdvd_r : 2 ^ d + 1 ∣ 2 ^ r + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]; push_cast
    rw [hr_eq, pow_mul, two_pow_eq_neg_one_zmod d, hq₁_odd.neg_one_pow, neg_add_cancel]
  have hdvd_n : 2 ^ d + 1 ∣ 2 ^ n - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow n 2 (by decide))]; push_cast
    rw [hn_eq, hq₂, ← mul_assoc, pow_mul, pow_mul, two_pow_eq_neg_one_zmod d, neg_one_sq,
      one_pow, sub_self]
  refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd hdvd_r hdvd_n)
  set g := Nat.gcd (2 ^ r + 1) (2 ^ n - 1)
  have hg_r : g ∣ 2 ^ r + 1 := Nat.gcd_dvd_left _ _
  have hg_n : g ∣ 2 ^ n - 1 := Nat.gcd_dvd_right _ _
  have h2r_neg1 : (2 : ZMod g) ^ r = -1 := two_pow_eq_neg_one_of_dvd_add_one hg_r
  have h2_2r : (2 : ZMod g) ^ (2 * r) = 1 := by rw [mul_comm, pow_mul, h2r_neg1, neg_one_sq]
  have h2_n : (2 : ZMod g) ^ n = 1 := two_pow_eq_one_zmod hg_n
  have h2_inv : (2 : ZMod g) * (-(2 : ZMod g) ^ (r - 1)) = 1 := by
    rw [show (2 : ZMod g) * (-(2 : ZMod g) ^ (r - 1)) =
      -((2 : ZMod g) ^ 1 * (2 : ZMod g) ^ (r - 1)) by ring, ← pow_add,
      show 1 + (r - 1) = r by omega, h2r_neg1, neg_neg]
  let u : (ZMod g)ˣ := ⟨2, -(2 : ZMod g) ^ (r - 1), h2_inv, by rw [mul_comm]; exact h2_inv⟩
  have hu_2r : u ^ (2 * r) = 1 := Units.ext (by simpa [u] using h2_2r)
  have hu_n : u ^ n = 1 := Units.ext (by simpa [u] using h2_n)
  have hord_dvd : orderOf u ∣ 2 * d := gcd_two_mul_eq_two_mul_gcd hn heven ▸
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hu_2r) (orderOf_dvd_of_pow_eq_one hu_n)
  obtain ⟨t, ht⟩ := hord_dvd
  have h2_2d : (2 : ZMod g) ^ (2 * d) = 1 := by
    have hu_2d : u ^ (2 * d) = 1 := by rw [ht, pow_mul, pow_orderOf_eq_one, one_pow]
    simpa [u] using congrArg Units.val hu_2d
  have hg_dvd_prod : g ∣ (2 ^ d - 1) * (2 ^ d + 1) := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow d 2 (by decide))]
    push_cast
    rw [show ((2 : ZMod g) ^ d - 1) * ((2 : ZMod g) ^ d + 1) = (2 : ZMod g) ^ (2 * d) - 1 by
      rw [two_mul, pow_add]; ring, h2_2d, sub_self]
  have hcop_gm : Nat.Coprime g (2 ^ d - 1) := by
    set c := Nat.gcd g (2 ^ d - 1)
    have hc_m : c ∣ 2 ^ d - 1 := Nat.gcd_dvd_right _ _
    have h2c_r : (2 : ZMod c) ^ r = 1 := by
      rw [hr_eq, pow_mul, two_pow_eq_one_zmod hc_m, one_pow]
    have h2c_neg1 : (2 : ZMod c) ^ r = -1 :=
      two_pow_eq_neg_one_of_dvd_add_one ((Nat.gcd_dvd_left g (2 ^ d - 1)).trans hg_r)
    have h2c_zero : ((2 : ℕ) : ZMod c) = 0 := by
      push_cast; linear_combination h2c_r.symm.trans h2c_neg1
    rcases (Nat.dvd_prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 c).mp h2c_zero) with
      h1 | h2
    · exact h1
    · exfalso
      have hsub := Nat.dvd_sub (dvd_pow_self 2 hd_pos.ne') (h2 ▸ hc_m)
      have h1d : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
      rw [show 2 ^ d - (2 ^ d - 1) = 1 by omega] at hsub; omega
  exact hcop_gm.dvd_of_dvd_mul_left hg_dvd_prod

/-- When $n / \gcd(r, n)$ is even and $(n / 2) / \gcd(r, n)$ is odd, both
$\gcd(2^{\gcd(r, n)} + 1, 2^{n / 2} - 1) = 1$ and $\gcd(2^r + 1, 2^{n / 2} - 1) = 1$. -/
theorem gcd_two_pow_add_one_two_pow_half_sub_one {n r : ℕ}
    (heven : Even (n / Nat.gcd r n)) (hodd : Odd ((n / 2) / Nat.gcd r n)) :
    Nat.gcd (2 ^ Nat.gcd r n + 1) (2 ^ (n / 2) - 1) = 1 ∧
      Nat.gcd (2 ^ r + 1) (2 ^ (n / 2) - 1) = 1 := by
  set d := Nat.gcd r n
  have hn : 1 ≤ n := by
    by_contra hn0; rw [show n = 0 by omega] at hodd; simp at hodd
  have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_right r (by omega)
  have ⟨m, hm⟩ := heven
  have hn_eq : n = 2 * (d * m) := by
    have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right r n); rw [hm] at h1; linarith
  have hnhalf_eq : n / 2 = d * m := by omega
  have hm_odd : Odd m :=
    (show (n / 2) / d = m by rw [hnhalf_eq, Nat.mul_div_cancel_left m hd_pos]) ▸ hodd
  have hcop_d : Nat.gcd (2 ^ d + 1) (2 ^ (n / 2) - 1) = 1 := by
    set c := Nat.gcd (2 ^ d + 1) (2 ^ (n / 2) - 1)
    have hc_d : c ∣ 2 ^ d + 1 := Nat.gcd_dvd_left _ _
    have h2h_neg : (2 : ZMod c) ^ (n / 2) = -1 := by
      rw [hnhalf_eq, pow_mul, two_pow_eq_neg_one_of_dvd_add_one hc_d, hm_odd.neg_one_pow]
    have h2h_one : (2 : ZMod c) ^ (n / 2) = 1 := two_pow_eq_one_zmod (Nat.gcd_dvd_right _ _)
    have h2c_zero : ((2 : ℕ) : ZMod c) = 0 := by
      push_cast; linear_combination h2h_one.symm.trans h2h_neg
    rcases (Nat.dvd_prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 c).mp h2c_zero) with
      h1 | h2
    · exact h1
    · exfalso
      have hsub := Nat.dvd_sub (h2 ▸ hc_d) (dvd_pow_self 2 (by omega : d ≠ 0))
      rw [Nat.add_sub_cancel_left] at hsub; omega
  refine ⟨hcop_d, ?_⟩
  have hdvd_half_full : 2 ^ (n / 2) - 1 ∣ 2 ^ n - 1 := by
    set A := 2 ^ (n / 2)
    rw [show 2 ^ n = A ^ 2 by rw [← pow_mul, show (n / 2) * 2 = n by omega]]
    refine ⟨A + 1, ?_⟩
    have h1 : 1 ≤ A := Nat.one_le_pow (n / 2) 2 (by decide)
    zify [h1, show 1 ≤ A ^ 2 by nlinarith]; ring
  have hdvd_gcd : Nat.gcd (2 ^ r + 1) (2 ^ (n / 2) - 1) ∣
      Nat.gcd (2 ^ d + 1) (2 ^ (n / 2) - 1) := by
    refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    rw [← gcd_two_pow_add_one_two_pow_sub_one hn heven]
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans hdvd_half_full)
  rw [hcop_d] at hdvd_gcd
  exact Nat.eq_one_of_dvd_one hdvd_gcd

private lemma bijective_pow_of_coprime_card_sub_one {F : Type*} [Field F] [Fintype F]
    {k : ℕ} (hk : 1 ≤ k) (hcop : Nat.gcd k (Fintype.card F - 1) = 1) :
    Function.Bijective (fun x : F ↦ x ^ k) := by
  refine Finite.surjective_iff_bijective.mp fun x ↦ ?_
  have hgcd : Nat.gcd k (Nat.card F - 1) = 1 := by rwa [Nat.card_eq_fintype_card]
  exact (FiniteField.exists_pow_eq_iff_exists_pow_gcd_eq hk x).mpr ⟨x, by rw [hgcd, pow_one]⟩

private lemma trace_zmod_two_pow_two_pow {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (z : E) : ∀ k : ℕ, Algebra.trace (ZMod 2) E (z ^ 2 ^ k) = Algebra.trace (ZMod 2) E z
  | 0 => by simp
  | k + 1 => by
    have hstep : ∀ w : E, Algebra.trace (ZMod 2) E (w ^ 2) = Algebra.trace (ZMod 2) E w :=
      fun w ↦ by
        have h0 : Algebra.trace (ZMod 2) E (w ^ Nat.card (ZMod 2) - w) = 0 :=
          (FiniteField.trace_eq_zero_iff_exists_pow_natCard_sub _).mpr ⟨w, rfl⟩
        rw [Nat.card_zmod, map_sub] at h0; exact sub_eq_zero.mp h0
    rw [pow_succ, pow_mul, hstep (z ^ 2 ^ k), trace_zmod_two_pow_two_pow z k]

private lemma fact_prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
attribute [local instance] fact_prime_two

/-- When $|E| = 2^n$ and $n / \gcd(r, n)$ is even, the scalar Gold trace component
$y \mapsto \mathrm{Tr}_{E/\mathbb{F}_2}(y^{2^r + 1})$ is $(2 \gcd(r, n))$-plateaued. -/
theorem isTPlateauedScalar_trace_pow_two_pow_add_one {E : Type*} [Field E] [Fintype E]
    [Algebra (ZMod 2) E] {n r : ℕ} (hE : Fintype.card E = 2 ^ n)
    (heven : Even (n / Nat.gcd r n)) :
    IsTPlateauedScalar (p := 2) (tracePairing 2 E) (2 * Nat.gcd r n)
      (fun y : E ↦ Algebra.trace (ZMod 2) E (y ^ (2 ^ r + 1))) := by
  classical
  have : NeZero (2 : ℕ) := ⟨by decide⟩
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  have hn : 1 ≤ n := by
    have h1 : 1 < Fintype.card E := Fintype.one_lt_card; rw [hE] at h1
    by_contra hn0; rw [show n = 0 by omega] at h1; omega
  set d := Nat.gcd r n
  set g₁ : E → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) E (y ^ (2 ^ r + 1))
  have hg₁_diff : ∀ y u : E,
      (y + u) ^ (2 ^ r + 1) - y ^ (2 ^ r + 1) =
        u ^ (2 ^ r + 1) + (y ^ (2 ^ r) * u + u ^ (2 ^ r) * y) := fun y u ↦ by
    rw [pow_succ, pow_succ, add_pow_char_pow y u 2 r]; ring
  let φ : E → E →ₗ[ZMod 2] ZMod 2 := fun u ↦
    { toFun := fun y ↦ Algebra.trace (ZMod 2) E (y ^ (2 ^ r) * u + u ^ (2 ^ r) * y)
      map_add' := fun y₁ y₂ ↦ by rw [add_pow_char_pow y₁ y₂ 2 r, ← map_add]; congr 1; ring
      map_smul' := fun c y ↦ by
        rcases (by revert c; decide : c = 0 ∨ c = 1) with rfl | rfl
        · simp [zero_pow (pow_ne_zero r (by decide : 2 ≠ 0))]
        · simp }
  let rad : IntermediateField (ZMod 2) E := IntermediateField.frobeniusPow (ZMod 2) E (2 * r)
  have hbij_frob : Function.Bijective (fun y : E ↦ y ^ 2 ^ r) := by
    refine Finite.injective_iff_bijective.mp fun y₁ y₂ hy ↦
      sub_eq_zero.mp ((pow_eq_zero_iff (pow_ne_zero r (by decide : 2 ≠ 0))).mp ?_)
    simpa [sub_eq_add_neg, CharTwo.neg_eq, hy, CharTwo.add_self_eq_zero] using
      add_pow_char_pow y₁ (-y₂) 2 r
  have hφ_zero_iff : ∀ u : E, φ u = 0 ↔ u ∈ rad := fun u ↦ by
    have hφ_eq : ∀ y : E, φ u y = tracePairing 2 E (u + u ^ 2 ^ (2 * r)) (y ^ 2 ^ r) := fun y ↦ by
      change Algebra.trace (ZMod 2) E (y ^ 2 ^ r * u + u ^ 2 ^ r * y) = _
      rw [map_add, (trace_zmod_two_pow_two_pow (u ^ 2 ^ r * y) r).symm,
        show (u ^ 2 ^ r * y) ^ 2 ^ r = u ^ 2 ^ (2 * r) * y ^ 2 ^ r by
          rw [mul_pow, ← pow_mul, ← pow_add, two_mul],
        ← map_add, tracePairing_apply]
      congr 1; ring
    refine ⟨fun h0 ↦ ?_, fun hu ↦ ?_⟩
    · have hall : ∀ z : E, tracePairing 2 E (u + u ^ 2 ^ (2 * r)) z = 0 := fun z ↦ by
        obtain ⟨y, rfl⟩ := hbij_frob.2 z; rw [← hφ_eq y, h0, LinearMap.zero_apply]
      rw [IntermediateField.mem_frobeniusPow, Nat.card_zmod]
      simpa [CharTwo.neg_eq] using
        eq_neg_of_add_eq_zero_right (tracePairing_eq_zero_of_forall 2 E hall)
    · rw [IntermediateField.mem_frobeniusPow, Nat.card_zmod] at hu
      ext y; rw [hφ_eq y, hu, CharTwo.add_self_eq_zero, map_zero, LinearMap.zero_apply,
        LinearMap.zero_apply]
  have hcard_rad : Fintype.card rad = 2 ^ (2 * d) := by
    rw [← Nat.card_eq_fintype_card, IntermediateField.natCard_frobeniusPow, Nat.card_zmod,
      finrank_eq_of_card_eq_pow 2 E hE, gcd_two_mul_eq_two_mul_gcd hn heven]
  rw [isTPlateauedScalar_iff]
  intro a
  let ψ : rad →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun u ↦ g₁ u.1 - tracePairing 2 E a u.1
      map_add' := fun u₁ u₂ ↦ by
        have hcross : φ u₂.1 u₁.1 = 0 := by rw [(hφ_zero_iff u₂.1).mpr u₂.2, LinearMap.zero_apply]
        have hd := congrArg (Algebra.trace (ZMod 2) E) (hg₁_diff u₁.1 u₂.1)
        rw [map_sub, map_add] at hd
        change g₁ (u₁.1 + u₂.1) - g₁ u₁.1 = g₁ u₂.1 + φ u₂.1 u₁.1 at hd
        rw [hcross, add_zero] at hd
        change g₁ (u₁.1 + u₂.1) - tracePairing 2 E a (u₁.1 + u₂.1) = _
        rw [eq_add_of_sub_eq' hd, map_add]; ring
      map_smul' := fun c u ↦ by
        rcases (by revert c; decide : c = 0 ∨ c = 1) with rfl | rfl
        · simp [g₁, zero_pow (Nat.succ_ne_zero _)]
        · simp }
  have hautocorr : ((‖scalarWalshTransform (p := 2) (tracePairing 2 E) g₁ a‖ ^ 2 : ℝ) : ℂ) =
      (Fintype.card E : ℂ) * ∑ u : rad, ZMod.stdAddChar (ψ u) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, scalarWalshTransform_def,
      map_sum]
    simp_rw [starRingEnd_stdAddChar, Finset.sum_mul, Finset.mul_sum]
    have hshift : ∀ y : E,
        (∑ x : E, ZMod.stdAddChar (-(g₁ y - tracePairing 2 E a y)) *
            ZMod.stdAddChar (g₁ x - tracePairing 2 E a x)) =
        ∑ u : E, ZMod.stdAddChar (g₁ u - tracePairing 2 E a u) * ZMod.stdAddChar (φ u y) :=
      fun y ↦ (Fintype.sum_bijective (fun u ↦ y + u) (AddGroup.addLeft_bijective y) _ _ fun u ↦ by
        rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]; congr 1
        have hd := congrArg (Algebra.trace (ZMod 2) E) (hg₁_diff y u)
        rw [map_sub, map_add] at hd
        change g₁ (y + u) - g₁ y = g₁ u + φ u y at hd
        rw [(tracePairing 2 E a).map_add]; linear_combination -hd).symm
    simp_rw [hshift]; rw [Finset.sum_comm]
    have hite_rad : ∀ u : E,
        (∑ y : E, ZMod.stdAddChar (g₁ u - tracePairing 2 E a u) * ZMod.stdAddChar (φ u y)) =
        if u ∈ rad then (Fintype.card E : ℂ) * ZMod.stdAddChar (g₁ u - tracePairing 2 E a u)
        else 0 := fun u ↦ by
      rw [← Finset.mul_sum, sum_stdAddChar_linearMap (p := 2) (φ u)]
      by_cases hu : u ∈ rad
      · simp [hu, (hφ_zero_iff u).mpr hu, mul_comm]
      · simp [hu, show φ u ≠ 0 from fun h ↦ hu ((hφ_zero_iff u).mp h)]
    simp_rw [hite_rad]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    exact Finset.sum_subtype (p := fun u : E ↦ u ∈ rad)
      (Finset.univ.filter fun u : E ↦ u ∈ rad) (fun _ ↦ by simp)
      (fun u ↦ ZMod.stdAddChar (g₁ u - tracePairing 2 E a u))
  have hrad_sum := sum_stdAddChar_linearMap (p := 2) ψ
  by_cases hψ : ψ = 0
  · right
    have hC : ((‖scalarWalshTransform (p := 2) (tracePairing 2 E) g₁ a‖ ^ 2 : ℝ) : ℂ) =
        (((Fintype.card E : ℝ) * (2 : ℝ) ^ (2 * d) : ℝ) : ℂ) := by
      rw [hautocorr, hrad_sum]; simp only [hψ, ↓reduceIte, hcard_rad]; push_cast; rfl
    exact_mod_cast hC
  · left
    have hC : ((‖scalarWalshTransform (p := 2) (tracePairing 2 E) g₁ a‖ ^ 2 : ℝ) : ℂ) =
        ((0 : ℝ) : ℂ) := by
      rw [hautocorr, hrad_sum]; simp only [hψ, ↓reduceIte, mul_zero, Complex.ofReal_zero]
    exact_mod_cast hC

private lemma scalarWalshTransform_zero_trace_pow_two_pow_add_one {E : Type*} [Field E] [Fintype E]
    [Algebra (ZMod 2) E] {n r : ℕ} (hE : Fintype.card E = 2 ^ n)
    (heven : Even (n / Nat.gcd r n)) :
    scalarWalshTransform (p := 2) (tracePairing 2 E)
        (fun y : E ↦ Algebra.trace (ZMod 2) E (y ^ (2 ^ r + 1))) 0 =
      (-1 : ℂ) ^ ((n / 2) / Nat.gcd r n + 1) * ((2 ^ (n / 2 + Nat.gcd r n) : ℕ) : ℂ) := by
  classical
  have : NeZero (2 : ℕ) := ⟨by decide⟩
  have hn : 1 ≤ n := by
    have h1 : 1 < Fintype.card E := Fintype.one_lt_card; rw [hE] at h1
    by_contra hn0; rw [show n = 0 by omega] at h1; omega
  set d := Nat.gcd r n
  have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_right r (by omega)
  have ⟨q, hq⟩ := heven
  have hn_eq : n = 2 * (d * q) := by
    have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right r n); rw [hq] at h1; linarith
  have hnhalf_eq : n / 2 = d * q := by omega
  have hq_eq : (n / 2) / d = q := by rw [hnhalf_eq, Nat.mul_div_cancel_left q hd_pos]
  set g₁ : E → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) E (y ^ (2 ^ r + 1))
  set G : E → E := fun y ↦ y ^ (2 ^ r + 1)
  have hwg_eq : walshTransform (p := 2) (tracePairing 2 E) (tracePairing 2 E) G 1 0 =
      scalarWalshTransform (p := 2) (tracePairing 2 E) g₁ 0 := by
    rw [walshTransform_eq_scalarWalshTransform]; congr 1; ext y; rw [tracePairing_apply, one_mul]
  have hgcd_G : Nat.gcd (2 ^ r + 1) (Fintype.card E - 1) = 2 ^ d + 1 := by
    rw [hE]; exact gcd_two_pow_add_one_two_pow_sub_one hn heven
  have hd_pow_ge : 2 ≤ 2 ^ d := Nat.le_self_pow (by omega) 2
  have hdto1_raw := isDToOne_pow_of_one_lt_gcd (E := E) (d := 2 ^ r + 1)
    (Nat.le_add_left 1 (2 ^ r)) (by omega)
  have hpre0 : preimageCard G 0 = 1 := by
    rw [preimageCard_eq_card_filter,
      show (Finset.univ.filter fun x : E ↦ x ^ (2 ^ r + 1) = 0) = {0} by
        ext x; simp [pow_eq_zero_iff (Nat.succ_ne_zero _)],
      Finset.card_singleton]
  have hdto1 : IsDToOne (2 ^ d + 1) G := hgcd_G ▸ hdto1_raw
  have hG0 : G 0 = 0 := zero_pow (Nat.succ_ne_zero _)
  have hne0 : walshTransform (p := 2) (tracePairing 2 E) (tracePairing 2 E) G 1 0 ≠ 0 :=
    walshTransform_zero_ne_zero_of_isDToOne (tracePairing 2 E) (tracePairing 2 E)
      hdto1 (by omega) hG0 hpre0 1
  obtain ⟨z₀, hz₀⟩ := walshTransform_mem_int_of_two (tracePairing 2 E) (tracePairing 2 E) G 1 0
  have hdvd_z₀ : ((2 ^ d + 1 : ℕ) : ℤ) ∣ z₀ - 1 :=
    dvd_sub_one_of_walshTransform_zero_eq_int_of_isDToOne (tracePairing 2 E) (tracePairing 2 E)
      hdto1 (by omega) hG0 hpre0 hz₀
  have hplat_g₁ := isTPlateauedScalar_trace_pow_two_pow_add_one hE heven
  have hsq_amp : ‖walshTransform (p := 2) (tracePairing 2 E) (tracePairing 2 E) G 1 0‖ ^ 2 =
      (Fintype.card E : ℝ) * (2 : ℝ) ^ (2 * d) := by
    rw [hwg_eq] at hne0 ⊢
    exact ((isTPlateauedScalar_iff (tracePairing 2 E) (2 * d) g₁).mp hplat_g₁ 0).resolve_left
      fun h0 ↦ hne0 (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  set M : ℕ := 2 ^ (n / 2 + d)
  have hz₀_sq : z₀ ^ 2 = (M : ℤ) ^ 2 := by
    have hR : ((z₀ ^ 2 : ℤ) : ℝ) = (((M : ℤ) ^ 2 : ℤ) : ℝ) := by
      have hnorm_z : ‖(z₀ : ℂ)‖ ^ 2 = ((z₀ ^ 2 : ℤ) : ℝ) := by
        rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, sq_abs, Int.cast_pow]
      rw [hz₀, hnorm_z, hE] at hsq_amp; push_cast at hsq_amp ⊢
      rw [hsq_amp, ← pow_add, show n + 2 * d = (n / 2 + d) * 2 by omega, pow_mul]
      dsimp [M]; push_cast; rfl
    exact_mod_cast hR
  have hz₀_pm : z₀ = (M : ℤ) ∨ z₀ = -(M : ℤ) := sq_eq_sq_iff_eq_or_eq_neg.mp hz₀_sq
  have hM_mod : ((M : ℤ) : ZMod (2 ^ d + 1)) = (-1 : ZMod (2 ^ d + 1)) ^ (q + 1) := by
    dsimp [M]; push_cast
    rw [show n / 2 + d = d * (q + 1) by rw [hnhalf_eq]; ring, pow_mul, two_pow_eq_neg_one_zmod d]
  have hz₀_mod : (z₀ : ZMod (2 ^ d + 1)) = 1 := by
    obtain ⟨k, hk⟩ := hdvd_z₀
    have hmod := congrArg (Int.cast : ℤ → ZMod (2 ^ d + 1)) hk
    rw [Int.cast_sub, Int.cast_one, Int.cast_mul, Int.cast_natCast,
      CharP.cast_eq_zero (ZMod (2 ^ d + 1)) (2 ^ d + 1), zero_mul] at hmod
    exact sub_eq_zero.mp hmod
  have hnot_neg1_eq_1 : (-1 : ZMod (2 ^ d + 1)) ≠ 1 := fun heq ↦ by
    have h20 : ((2 : ℕ) : ZMod (2 ^ d + 1)) = 0 := by push_cast; linear_combination -heq
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 _).mp h20); omega
  rw [← hwg_eq, hz₀, hq_eq]
  rcases Nat.even_or_odd (q + 1) with hev_q1 | hodd_q1
  · rw [hev_q1.neg_one_pow] at hM_mod ⊢; rw [one_mul]
    rcases hz₀_pm with hpos | hneg
    · rw [hpos, Int.cast_natCast]
    · exfalso; rw [hneg, Int.cast_neg, hM_mod] at hz₀_mod; exact hnot_neg1_eq_1 hz₀_mod
  · rw [hodd_q1.neg_one_pow] at hM_mod ⊢
    rcases hz₀_pm with hpos | hneg
    · exfalso; rw [hpos, hM_mod] at hz₀_mod; exact hnot_neg1_eq_1 hz₀_mod
    · rw [hneg, Int.cast_neg, Int.cast_natCast, neg_one_mul]

end ExponentGcdAndRadical

/-! ### Main Gold Relative-Trace Theorem and Positive Witness -/

section GoldTraceTheorem

attribute [local instance] fact_prime_two

/-- Relative-trace Gold monomial theorem: for a finite-field extension $E / K$ over $\mathbb{F}_2$
with $|E| = 2^n$, $|K| = 2^{n/2}$, $n / \gcd(r, n)$ even, and $(n / 2) / \gcd(r, n)$ odd, let
$d = \gcd(r, n)$ and $F = \mathrm{goldTraceMap}\,K\,E\,r$. Then $F$ is $(2d)$-plateaued (single
amplitude $2^{n/2 + d}$), and whenever $d \ne n / 2$, $F$ is surjective and almost balanced of type
`(+)` (hence almost balanced) with $|F^{-1}(0)| = 2^{n/2} + (2^{n/2} - 1) 2^d$ and
$|F^{-1}(c)| = 2^{n/2} - 2^d$ for every nonzero $c \in K$. -/
theorem thm_gold {K E : Type*} [Field K] [Field E] [Fintype K] [Fintype E]
    [DecidableEq K] [Algebra (ZMod 2) K] [Algebra (ZMod 2) E]
    [Algebra K E] [IsScalarTower (ZMod 2) K E] {n r : ℕ}
    (hE : Fintype.card E = 2 ^ n) (hK : Fintype.card K = 2 ^ (n / 2))
    (heven : Even (n / Nat.gcd r n)) (hodd : Odd ((n / 2) / Nat.gcd r n)) :
    let d := Nat.gcd r n
    let F := goldTraceMap K E r
    IsTPlateaued (p := 2) (tracePairing 2 E) (tracePairing 2 K) (2 * d) F ∧
      (d ≠ n / 2 →
        Function.Surjective F ∧
          IsAlmostBalancedPos (p := 2) (tracePairing 2 E) (tracePairing 2 K) F ∧
          IsAlmostBalanced (p := 2) (tracePairing 2 E) (tracePairing 2 K) F ∧
          preimageCard F 0 = 2 ^ (n / 2) + (2 ^ (n / 2) - 1) * 2 ^ d ∧
          ∀ c : K, c ≠ 0 → preimageCard F c = 2 ^ (n / 2) - 2 ^ d) := by
  have : NeZero (2 : ℕ) := ⟨by decide⟩
  have : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
  intro d F
  have hn : 1 ≤ n := by by_contra hn0; rw [show n = 0 by omega] at hodd; simp at hodd
  have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_right r (by omega)
  have ⟨q, hq⟩ := heven
  have hn_eq : n = 2 * (d * q) := by
    have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right r n); rw [hq] at h1; linarith
  have hnhalf_eq : n / 2 = d * q := by omega
  have hq_eq : (n / 2) / d = q := by rw [hnhalf_eq, Nat.mul_div_cancel_left q hd_pos]
  have hq_odd : Odd q := hq_eq ▸ hodd
  have hcop_K : Nat.gcd (2 ^ r + 1) (Fintype.card K - 1) = 1 := by
    rw [hK]; exact (gcd_two_pow_add_one_two_pow_half_sub_one heven hodd).2
  have hbij_K : Function.Bijective (fun μ : K ↦ μ ^ (2 ^ r + 1)) :=
    bijective_pow_of_coprime_card_sub_one (Nat.le_add_left 1 (2 ^ r)) hcop_K
  set g₁ : E → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) E (y ^ (2 ^ r + 1))
  have hplat_g₁ := isTPlateauedScalar_trace_pow_two_pow_add_one hE heven
  have hwalsh_scale : ∀ (b : K), b ≠ 0 → ∃ u : E,
      ∀ a : E, walshTransform (p := 2) (tracePairing 2 E) (tracePairing 2 K) F b a =
        scalarWalshTransform (p := 2) (tracePairing 2 E) g₁ (a * u) ∧
        (a = 0 → a * u = 0) := fun b hb ↦ by
    obtain ⟨μ, hμ⟩ := hbij_K.2 b; dsimp only at hμ
    have hμ0 : μ ≠ 0 := fun h0 ↦ hb (by rw [← hμ, h0, zero_pow (Nat.succ_ne_zero _)])
    have hμE0 : algebraMap K E μ ≠ 0 :=
      (map_ne_zero_iff (algebraMap K E) (algebraMap K E).injective).mpr hμ0
    refine ⟨(algebraMap K E μ)⁻¹, fun a ↦ ⟨?_, fun ha ↦ by rw [ha, zero_mul]⟩⟩
    rw [walshTransform_def, scalarWalshTransform_def]
    refine Fintype.sum_bijective (fun x ↦ algebraMap K E μ * x)
      (Equiv.mulLeft₀ (algebraMap K E μ) hμE0).bijective _ _ fun x ↦ ?_
    congr 1
    have hmul_tr : b * Algebra.trace K E (x ^ (2 ^ r + 1)) =
        Algebra.trace K E (algebraMap K E b * x ^ (2 ^ r + 1)) := by
      rw [← smul_eq_mul, ← (Algebra.trace K E).map_smul, Algebra.smul_def]
    have hcomp : tracePairing 2 K b (F x) = g₁ (algebraMap K E μ * x) := by
      rw [tracePairing_apply, show F x = Algebra.trace K E (x ^ (2 ^ r + 1)) from rfl,
        hmul_tr, ← hμ, Algebra.trace_trace (R := ZMod 2) (S := K) (T := E), map_pow, ← mul_pow]
    have hlin : tracePairing 2 E (a * (algebraMap K E μ)⁻¹) (algebraMap K E μ * x) =
        tracePairing 2 E a x := by
      rw [tracePairing_apply, tracePairing_apply]; congr 1
      rw [show a * (algebraMap K E μ)⁻¹ * (algebraMap K E μ * x) =
        a * ((algebraMap K E μ)⁻¹ * algebraMap K E μ) * x by ring, inv_mul_cancel₀ hμE0, mul_one]
    rw [hcomp, hlin]
  have hF_tplat : IsTPlateaued (p := 2) (tracePairing 2 E) (tracePairing 2 K) (2 * d) F := by
    rw [isTPlateaued_iff]; intro b hb a; obtain ⟨u, hu⟩ := hwalsh_scale b hb
    rw [(hu a).1]; exact (isTPlateauedScalar_iff (tracePairing 2 E) (2 * d) g₁).mp hplat_g₁ (a * u)
  refine ⟨hF_tplat, fun hd_ne ↦ ?_⟩
  have hwg₁_0 : scalarWalshTransform (p := 2) (tracePairing 2 E) g₁ 0 =
      ((2 ^ (n / 2 + d) : ℕ) : ℂ) := by
    rw [scalarWalshTransform_zero_trace_pow_two_pow_add_one hE heven]
    obtain ⟨k, hk⟩ := hq_odd
    have hev_q1 : Even ((n / 2) / d + 1) := by rw [hq_eq]; exact ⟨k + 1, by omega⟩
    rw [hev_q1.neg_one_pow, one_mul]
  have hwF_0 : ∀ b : K, b ≠ 0 →
      walshTransform (p := 2) (tracePairing 2 E) (tracePairing 2 K) F b 0 =
        ((2 ^ (n / 2 + d) : ℕ) : ℂ) := fun b hb ↦ by
    obtain ⟨u, hu⟩ := hwalsh_scale b hb; rw [(hu 0).1, zero_mul, hwg₁_0]
  set m := n / 2
  have hn2 : n = m + m := by omega
  have h1K : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  have hpre0 : preimageCard F 0 = 2 ^ m + (2 ^ m - 1) * 2 ^ d := by
    have hsum := sum_walshTransform_zero_eq_card_mul (p := 2) (tracePairing 2 E)
      (tracePairing 2 K) (fun _ h ↦ tracePairing_eq_zero_of_forall_right 2 K h) F
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : K)),
      walshTransform_zero_zero] at hsum
    have hconst : ∑ b ∈ Finset.univ.erase (0 : K),
        walshTransform (p := 2) (tracePairing 2 E) (tracePairing 2 K) F b 0 =
        ((2 ^ m - 1 : ℕ) : ℂ) * ((2 ^ (m + d) : ℕ) : ℂ) := by
      rw [Finset.sum_congr rfl (fun b hb ↦ hwF_0 b (Finset.mem_erase.mp hb).1), Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hK, nsmul_eq_mul]
    rw [hconst, hE, hK] at hsum
    have hnat : 2 ^ n + (2 ^ m - 1) * 2 ^ (m + d) = 2 ^ m * preimageCard F 0 := by
      exact_mod_cast hsum
    have hrhs : 2 ^ n + (2 ^ m - 1) * 2 ^ (m + d) = 2 ^ m * (2 ^ m + (2 ^ m - 1) * 2 ^ d) := by
      rw [hn2, pow_add, pow_add]; ring
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) m) (hnat.symm.trans hrhs)
  have hd_lt : d < m := by
    obtain ⟨k, hk⟩ := hq_odd
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      exact hd_ne (by rw [hnhalf_eq, show q = 1 by omega, mul_one])
    nlinarith
  have hd_pow_lt : 2 ^ d < 2 ^ m := Nat.pow_lt_pow_right (by decide) hd_lt
  have hprec : ∀ c : K, c ≠ 0 → preimageCard F c = 2 ^ m - 2 ^ d := fun c hc ↦ by
    have hsum := sum_walshTransform_zero_shift_eq_card_mul (p := 2) (tracePairing 2 E)
      (tracePairing 2 K) (fun _ h ↦ tracePairing_eq_zero_of_forall_right 2 K h) F c
    rw [show (fun x : E ↦ F x - c) = fun x : E ↦ F x + (-c) by ext x; rw [sub_eq_add_neg],
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : K)),
      walshTransform_zero_zero] at hsum
    have herase : ∑ b ∈ Finset.univ.erase (0 : K),
        walshTransform (p := 2) (tracePairing 2 E) (tracePairing 2 K) (fun x ↦ F x + (-c)) b 0 =
        -((2 ^ (m + d) : ℕ) : ℂ) := by
      have hterm : ∀ b ∈ Finset.univ.erase (0 : K),
          walshTransform (p := 2) (tracePairing 2 E) (tracePairing 2 K) (fun x ↦ F x + (-c)) b 0 =
            ZMod.stdAddChar (tracePairing 2 K c b) * ((2 ^ (m + d) : ℕ) : ℂ) := fun b hb ↦ by
        rw [walshTransform_add_const, hwF_0 b (Finset.mem_erase.mp hb).1, CharTwo.neg_eq,
          tracePairing_comm]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      have horth := sum_stdAddChar_tracePairing (p := 2) K c
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : K)),
        map_zero, AddChar.map_zero_eq_one] at horth
      simp only [hc, ↓reduceIte] at horth
      rw [eq_neg_of_add_eq_zero_right horth, neg_one_mul]
    rw [herase, hE, hK] at hsum
    have hint : (2 : ℤ) ^ n - (2 : ℤ) ^ (m + d) = (2 : ℤ) ^ m * (preimageCard F c : ℤ) := by
      have hC : ((2 : ℂ) ^ n - (2 : ℂ) ^ (m + d)) = (2 : ℂ) ^ m * (preimageCard F c : ℂ) := by
        push_cast at hsum ⊢; linear_combination hsum
      exact_mod_cast hC
    have hrhs : (2 : ℤ) ^ n - (2 : ℤ) ^ (m + d) = (2 : ℤ) ^ m * ((2 ^ m - 2 ^ d : ℕ) : ℤ) := by
      rw [Nat.cast_sub hd_pow_lt.le]; push_cast; rw [hn2, pow_add, pow_add]; ring
    exact Int.ofNat.inj (mul_left_cancel₀ (pow_ne_zero m (by decide : (2 : ℤ) ≠ 0))
      (hint.symm.trans hrhs))
  have hsurj : Function.Surjective F := (surjective_iff_forall_preimageCard_pos F).mpr fun β ↦ by
    by_cases hβ : β = 0 <;> [rw [hβ, hpre0]; rw [hprec β hβ]] <;> omega
  have himb : imbalance (p := 2) (tracePairing 2 E) (tracePairing 2 K) F =
      ((2 : ℝ) ^ m - 1) * (2 : ℝ) ^ m * (2 : ℝ) ^ (2 * d) := by
    rw [imbalance_def]
    have hterm : ∀ b ∈ Finset.univ.erase (0 : K),
        ‖walshTransform (p := 2) (tracePairing 2 E) (tracePairing 2 K) F b 0‖ ^ 2 =
          (2 : ℝ) ^ (2 * (m + d)) := fun b hb ↦ by
      rw [hwF_0 b (Finset.mem_erase.mp hb).1, Complex.norm_natCast, Nat.cast_pow, Nat.cast_ofNat,
        ← pow_mul, mul_comm _ 2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hK, nsmul_eq_mul,
      Nat.cast_sub h1K, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      show 2 * (m + d) = m + m + 2 * d by omega, pow_add, pow_add]
    have hposK : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [hposK]
  have hdef : imbalanceDefect (p := 2) (tracePairing 2 E) (tracePairing 2 K) F =
      ((2 : ℝ) ^ m - 1) * (2 : ℝ) ^ d := by
    rw [imbalanceDefect_of_surjective _ _ hsurj, himb, hK, Nat.cast_pow, Nat.cast_ofNat]
    have hposK : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
    have hrad_sq : (1 - 1 / (2 : ℝ) ^ m) *
        (((2 : ℝ) ^ m - 1) * (2 : ℝ) ^ m * (2 : ℝ) ^ (2 * d)) =
        (((2 : ℝ) ^ m - 1) * (2 : ℝ) ^ d) ^ 2 := by rw [two_mul, pow_add]; field_simp [hposK]
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast h1K
    rw [hrad_sq, Real.sqrt_sq (mul_nonneg (by linarith) (pow_nonneg (by norm_num) d))]
  have hAB_pos : IsAlmostBalancedPos (p := 2) (tracePairing 2 E) (tracePairing 2 K) F := by
    rw [isAlmostBalancedPos_iff, hdef]
    have hgt1K : (1 : ℝ) < (2 : ℝ) ^ m := by
      have : 2 ≤ 2 ^ d := Nat.le_self_pow (by omega) 2
      exact_mod_cast (by omega : 1 < 2 ^ m)
    refine ⟨(mul_pos (by linarith) (pow_pos (by norm_num) d)).ne', 0,
      (mem_imageFinset F 0).mpr ⟨0, goldTraceMap_zero K E r⟩, ?_⟩
    rw [(surjective_iff_imageFinset_eq_univ F).mp hsurj, Finset.card_univ, hK, hpre0, hE,
      Nat.cast_add, Nat.cast_mul, Nat.cast_sub h1K]
    push_cast
    have hposK : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hn2, pow_add]; field_simp [hposK]
  exact ⟨hsurj, hAB_pos, (isAlmostBalanced_def (p := 2) _ _ F).symm ▸ Or.inr hAB_pos, hpre0,
    hprec⟩

/-- Specialization of `thm_gold` to the canonical quadratic Frobenius-power subfield
$K = \mathrm{IntermediateField.frobeniusPow}\,(\mathbb{Z}/2\mathbb{Z})\,E\,(n / 2)$ inside a finite
field $E$ of cardinality $2^n$. -/
theorem thm_gold_frobeniusPow {E : Type*} [Field E] [Fintype E] [Algebra (ZMod 2) E]
    {n r : ℕ} (hE : Fintype.card E = 2 ^ n)
    (heven : Even (n / Nat.gcd r n)) (hodd : Odd ((n / 2) / Nat.gcd r n)) :
    let K := IntermediateField.frobeniusPow (ZMod 2) E (n / 2)
    let _ : Fintype K := Fintype.ofFinite K
    let _ : DecidableEq K := Classical.decEq K
    let d := Nat.gcd r n
    let F := goldTraceMap K E r
    IsTPlateaued (p := 2) (tracePairing 2 E) (tracePairing 2 K) (2 * d) F ∧
      (d ≠ n / 2 →
        Function.Surjective F ∧
          IsAlmostBalancedPos (p := 2) (tracePairing 2 E) (tracePairing 2 K) F ∧
          IsAlmostBalanced (p := 2) (tracePairing 2 E) (tracePairing 2 K) F ∧
          preimageCard F 0 = 2 ^ (n / 2) + (2 ^ (n / 2) - 1) * 2 ^ d ∧
          ∀ c : K, c ≠ 0 → preimageCard F c = 2 ^ (n / 2) - 2 ^ d) := by
  let K := IntermediateField.frobeniusPow (ZMod 2) E (n / 2)
  let _ : Fintype K := Fintype.ofFinite K
  let _ : DecidableEq K := Classical.decEq K
  have ⟨q, hq⟩ := heven
  have hn_even : n / 2 ∣ Module.finrank (ZMod 2) E := by
    rw [finrank_eq_of_card_eq_pow 2 E hE]
    have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right r n); rw [hq] at h1
    have h2 : n = 2 * (Nat.gcd r n * q) := by linarith
    exact ⟨2, by omega⟩
  have hK : Fintype.card K = 2 ^ (n / 2) := by
    rw [← Nat.card_eq_fintype_card, IntermediateField.natCard_frobeniusPow_of_dvd hn_even,
      Nat.card_zmod]
  exact thm_gold hE hK heven hodd

/-- Positive non-vacuity witness on $\mathbb{F}_{2^6} \to \mathbb{F}_{2^3}$ ($n = 6$, $r = 1$,
$d = 1$): the Gold relative-trace mapping
$x \mapsto \mathrm{Tr}_{\mathbb{F}_{64}/\mathbb{F}_8}(x^3)$ is $2$-plateaued, surjective, and almost
balanced with $|F^{-1}(0)| = 22$ and $|F^{-1}(c)| = 6$ for all nonzero $c \in \mathbb{F}_8$. -/
theorem gold_trace_n6_r1_witness :
    let E := GaloisField 2 6
    let K := IntermediateField.frobeniusPow (ZMod 2) E 3
    let _ : Fintype E := Fintype.ofFinite E
    let _ : Fintype K := Fintype.ofFinite K
    let _ : DecidableEq K := Classical.decEq K
    let F := goldTraceMap K E 1
    IsTPlateaued (p := 2) (tracePairing 2 E) (tracePairing 2 K) 2 F ∧
      Function.Surjective F ∧
      IsAlmostBalanced (p := 2) (tracePairing 2 E) (tracePairing 2 K) F ∧
      preimageCard F 0 = 22 ∧
      ∀ c : K, c ≠ 0 → preimageCard F c = 6 := by
  let E := GaloisField 2 6
  let K := IntermediateField.frobeniusPow (ZMod 2) E 3
  let _ : Fintype E := Fintype.ofFinite E
  let _ : Fintype K := Fintype.ofFinite K
  let _ : DecidableEq K := Classical.decEq K
  have hE : Fintype.card E = 2 ^ 6 :=
    (Nat.card_eq_fintype_card (α := E)).symm.trans (GaloisField.card 2 6 (by decide))
  have hmain := thm_gold_frobeniusPow (n := 6) (r := 1) hE ⟨3, rfl⟩ ⟨1, rfl⟩
  have hrest := hmain.2 (by decide)
  exact ⟨hmain.1, hrest.1, hrest.2.2.1, hrest.2.2.2.1, hrest.2.2.2.2⟩

end GoldTraceTheorem

/-! ### Counterexamples When $(n / 2) / \gcd(r, n)$ Is Even -/

section GoldTraceCounterexamples

attribute [local instance] fact_prime_two

private lemma stdAddChar_one_zmod_two : ZMod.stdAddChar (1 : ZMod 2) = -1 := by
  have : NeZero (2 : ℕ) := ⟨by decide⟩
  have h := sum_stdAddChar_linearMap (p := 2) (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2)
  have hne : (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2) ≠ 0 := fun h0 ↦
    zero_ne_one (congrArg (fun f : ZMod 2 →ₗ[ZMod 2] ZMod 2 ↦ f 1) h0).symm
  simp only [hne, ↓reduceIte, LinearMap.id_coe, id_eq] at h
  have h2 : (∑ x : ZMod 2, ZMod.stdAddChar x) = ZMod.stdAddChar 0 + ZMod.stdAddChar 1 :=
    Fintype.sum_eq_add 0 1 (by decide) (fun x hx ↦ False.elim (by revert x hx; decide))
  rw [h2, AddChar.map_zero_eq_one] at h
  exact eq_neg_of_add_eq_zero_right h

private lemma card_and_finrank_quadratic_frobeniusPow {E : Type*} [Field E] [Fintype E]
    [Algebra (ZMod 2) E] {m : ℕ} (hm : 1 ≤ m) (hE : Fintype.card E = 2 ^ (2 * m)) :
    let K := IntermediateField.frobeniusPow (ZMod 2) E m
    let _ : Fintype K := Fintype.ofFinite K
    Fintype.card K = 2 ^ m ∧ Module.finrank K E = 2 := by
  let K := IntermediateField.frobeniusPow (ZMod 2) E m
  let _ : Fintype K := Fintype.ofFinite K
  dsimp only
  have hfinE : Module.finrank (ZMod 2) E = 2 * m := finrank_eq_of_card_eq_pow 2 E hE
  have hdvd : m ∣ Module.finrank (ZMod 2) E := hfinE ▸ ⟨2, mul_comm 2 m⟩
  have hK : Fintype.card K = 2 ^ m := by
    rw [← Nat.card_eq_fintype_card, IntermediateField.natCard_frobeniusPow_of_dvd hdvd,
      Nat.card_zmod]
  have hmul := Module.finrank_mul_finrank (ZMod 2) K E
  rw [IntermediateField.finrank_frobeniusPow_of_dvd hdvd, hfinE, mul_comm 2 m] at hmul
  exact ⟨hK, Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) hmul⟩

private lemma algebraMap_goldTraceMap_one_quadratic {E : Type*} [Field E] [Fintype E]
    [Algebra (ZMod 2) E] {m : ℕ} (hm : 1 ≤ m) (hE : Fintype.card E = 2 ^ (2 * m)) (x : E) :
    algebraMap (IntermediateField.frobeniusPow (ZMod 2) E m) E
        (goldTraceMap (IntermediateField.frobeniusPow (ZMod 2) E m) E 1 x) =
      x ^ 3 + x ^ (3 * 2 ^ m) := by
  let K := IntermediateField.frobeniusPow (ZMod 2) E m
  let _ : Fintype K := Fintype.ofFinite K
  obtain ⟨hK, hfinKE⟩ := card_and_finrank_quadratic_frobeniusPow hm hE
  have hnatK : Nat.card K = 2 ^ m := by rw [Nat.card_eq_fintype_card, hK]
  have htr := FiniteField.algebraMap_trace_eq_sum_pow K E (x ^ 3)
  rw [hfinKE, hnatK, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
    pow_one, ← pow_mul] at htr
  simpa [goldTraceMap_apply] using htr

private lemma goldTraceMap_one_mul_algebraMap {K E : Type*} [CommRing K] [CommRing E]
    [Algebra K E] (a : K) (x : E) :
    goldTraceMap K E 1 (algebraMap K E a * x) = a ^ 3 * goldTraceMap K E 1 x := by
  change Algebra.trace K E ((algebraMap K E a * x) ^ 3) = a ^ 3 * Algebra.trace K E (x ^ 3)
  rw [mul_pow, ← map_pow, ← Algebra.smul_def, (Algebra.trace K E).map_smul, smul_eq_mul]

private lemma goldTraceMap_one_sq_quadratic {E : Type*} [Field E] [Fintype E]
    [Algebra (ZMod 2) E] {m : ℕ} (hm : 1 ≤ m) (hE : Fintype.card E = 2 ^ (2 * m)) (x : E) :
    goldTraceMap (IntermediateField.frobeniusPow (ZMod 2) E m) E 1 (x ^ 2) =
      (goldTraceMap (IntermediateField.frobeniusPow (ZMod 2) E m) E 1 x) ^ 2 := by
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  apply (algebraMap (IntermediateField.frobeniusPow (ZMod 2) E m) E).injective
  rw [map_pow, algebraMap_goldTraceMap_one_quadratic hm hE,
    algebraMap_goldTraceMap_one_quadratic hm hE, add_pow_char, ← pow_mul, ← pow_mul]
  congr 1 <;> ring_nf

private lemma goldTraceMap_one_invariance {K E : Type*} [Field K] [Field E] [Finite K]
    [Fintype E] [DecidableEq K] [Algebra (ZMod 2) K] [Algebra (ZMod 2) E] [Algebra K E]
    (hsq : ∀ x : E, goldTraceMap K E 1 (x ^ 2) = (goldTraceMap K E 1 x) ^ 2) :
    let F := goldTraceMap K E 1
    (∀ a : K, a ≠ 0 → ∀ c : K, preimageCard F (a ^ 3 * c) = preimageCard F c) ∧
      (∀ a : K, a ≠ 0 → ∀ b : K,
        walshTransform (p := 2) (tracePairing 2 E) (tracePairing 2 K) F (a ^ 3 * b) 0 =
          walshTransform (p := 2) (tracePairing 2 E) (tracePairing 2 K) F b 0) ∧
      (∀ c : K, preimageCard F (c ^ 2) = preimageCard F c) ∧
      (∀ b : K,
        walshTransform (p := 2) (tracePairing 2 E) (tracePairing 2 K) F (b ^ 2) 0 =
          walshTransform (p := 2) (tracePairing 2 E) (tracePairing 2 K) F b 0) := by
  dsimp only
  let F := goldTraceMap K E 1
  have : NeZero (2 : ℕ) := ⟨by decide⟩
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  have : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
  have hbij_sq_E : Function.Bijective (fun x : E ↦ x ^ 2) := by
    refine Finite.injective_iff_bijective.mp fun x₁ x₂ hx ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp ?_)
    simpa [sub_eq_add_neg, CharTwo.neg_eq, hx, CharTwo.add_self_eq_zero] using
      add_pow_char x₁ (-x₂) 2
  refine ⟨fun a ha c ↦ ?_, fun a ha b ↦ ?_, fun c ↦ ?_, fun b ↦ ?_⟩
  · have ha3 : a ^ 3 ≠ 0 := pow_ne_zero 3 ha
    have haE : algebraMap K E a ≠ 0 :=
      (map_ne_zero_iff (algebraMap K E) (algebraMap K E).injective).mpr ha
    rw [preimageCard_eq_card_filter, preimageCard_eq_card_filter]
    refine Finset.card_bij (fun x _ ↦ (algebraMap K E a)⁻¹ * x) ?_
      (fun _ _ _ _ h ↦ mul_left_cancel₀ (inv_ne_zero haE) h) ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← map_inv₀, goldTraceMap_one_mul_algebraMap, hx.2, inv_pow, inv_mul_cancel_left₀ ha3]
    · intro y hy
      rw [Finset.mem_filter] at hy
      exact ⟨algebraMap K E a * y,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [goldTraceMap_one_mul_algebraMap, hy.2]⟩,
        inv_mul_cancel_left₀ haE y⟩
  · have haE : algebraMap K E a ≠ 0 :=
      (map_ne_zero_iff (algebraMap K E) (algebraMap K E).injective).mpr ha
    rw [walshTransform_def, walshTransform_def]
    refine Fintype.sum_bijective (fun x ↦ algebraMap K E a * x)
      (Equiv.mulLeft₀ (algebraMap K E a) haE).bijective _ _ fun x ↦ ?_
    simp only [map_zero, LinearMap.zero_apply, sub_zero, tracePairing_apply]
    congr 1
    rw [goldTraceMap_one_mul_algebraMap, mul_comm (a ^ 3) b, mul_assoc]
  · rw [preimageCard_eq_card_filter, preimageCard_eq_card_filter]
    refine (Finset.card_bij (fun x _ ↦ x ^ 2) ?_ (fun _ _ _ _ h ↦ hbij_sq_E.1 h) ?_).symm
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, by rw [hsq, hx.2]⟩
    · intro y hy
      rw [Finset.mem_filter] at hy
      obtain ⟨x, rfl⟩ := hbij_sq_E.2 y
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub_eq_zero.mp (sq_eq_zero_iff.mp ?_)⟩,
        rfl⟩
      have hsq_eq : (F x) ^ 2 = c ^ 2 := by rw [← hsq, hy.2]
      rw [sub_eq_add_neg, CharTwo.neg_eq]
      have hadd := add_pow_char (F x) c 2
      rwa [hsq_eq, CharTwo.add_self_eq_zero] at hadd
  · rw [walshTransform_def, walshTransform_def]
    refine (Fintype.sum_bijective (fun x ↦ x ^ 2) hbij_sq_E _ _ fun x ↦ ?_).symm
    simp only [map_zero, LinearMap.zero_apply, sub_zero, tracePairing_apply]
    congr 1
    rw [hsq, ← mul_pow]
    simpa only [pow_one] using (trace_zmod_two_pow_two_pow (b * F x) 1).symm

private lemma walshTransform_one_zero_quadratic_of_even {E : Type*} [Field E] [Fintype E]
    [Algebra (ZMod 2) E] {m : ℕ} (hmev : Even m) (hE : Fintype.card E = 2 ^ (2 * m)) :
    let K := IntermediateField.frobeniusPow (ZMod 2) E m
    let _ : Fintype K := Fintype.ofFinite K
    walshTransform (p := 2) (tracePairing 2 E) (tracePairing 2 K) (goldTraceMap K E 1) 1 0 =
      -((2 ^ (m + 1) : ℕ) : ℂ) := by
  let K := IntermediateField.frobeniusPow (ZMod 2) E m
  let _ : Fintype K := Fintype.ofFinite K
  dsimp only
  have hev_n : Even ((2 * m) / Nat.gcd 1 (2 * m)) := by
    rw [Nat.gcd_one_left, Nat.div_one]; exact ⟨m, by omega⟩
  have h1 := scalarWalshTransform_zero_trace_pow_two_pow_add_one (n := 2 * m) (r := 1) hE hev_n
  rw [Nat.gcd_one_left, show (2 * m) / 2 = m by omega, Nat.div_one] at h1
  obtain ⟨k, hk⟩ := hmev
  have hodd_m1 : Odd (m + 1) := ⟨k, by omega⟩
  rw [hodd_m1.neg_one_pow, neg_one_mul] at h1
  refine Eq.trans ?_ h1
  rw [walshTransform_eq_scalarWalshTransform]
  congr 1; ext x
  rw [tracePairing_apply, one_mul, goldTraceMap_apply,
    Algebra.trace_trace (R := ZMod 2) (S := K) (T := E)]

private lemma preimageCard_zero_quadratic_of_even {E : Type*} [Field E] [Fintype E]
    [Algebra (ZMod 2) E] {m : ℕ} (hm : 1 ≤ m) (hmev : Even m)
    (hE : Fintype.card E = 2 ^ (2 * m)) :
    let K := IntermediateField.frobeniusPow (ZMod 2) E m
    let _ : Fintype K := Fintype.ofFinite K
    let _ : DecidableEq K := Classical.decEq K
    preimageCard (goldTraceMap K E 1) 0 = 2 ^ m := by
  let K := IntermediateField.frobeniusPow (ZMod 2) E m
  let _ : Fintype K := Fintype.ofFinite K
  let _ : DecidableEq K := Classical.decEq K
  dsimp only
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  obtain ⟨hK, _⟩ := card_and_finrank_quadratic_frobeniusPow hm hE
  have hcop3 : Nat.Coprime 3 (2 ^ m + 1) := by
    refine (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr fun hdvd ↦ ?_
    have h0 : ((2 ^ m + 1 : ℕ) : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff _ 3).mpr hdvd
    obtain ⟨k, hk⟩ := hmev
    push_cast at h0
    rw [hk, ← two_mul, pow_mul, show (2 : ZMod 3) = -1 by decide, neg_one_sq, one_pow] at h0
    revert h0; decide
  have h1m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  have hgcd_exp : Nat.gcd (3 * (2 ^ m - 1)) (2 ^ (2 * m) - 1) = 2 ^ m - 1 := by
    have hfac : 2 ^ (2 * m) - 1 = (2 ^ m - 1) * (2 ^ m + 1) := by
      rw [mul_comm 2 m, pow_mul]
      zify [h1m, show 1 ≤ (2 ^ m) ^ 2 by nlinarith]; ring
    rw [hfac, mul_comm 3 (2 ^ m - 1), Nat.gcd_mul_left, hcop3.gcd_eq_one, mul_one]
  have hmem_iff : ∀ x : E, goldTraceMap K E 1 x = 0 ↔ x ∈ K := by
    intro x
    rw [← (map_eq_zero_iff (algebraMap K E) (algebraMap K E).injective),
      algebraMap_goldTraceMap_one_quadratic hm hE, IntermediateField.mem_frobeniusPow,
      Nat.card_zmod]
    refine ⟨fun hsum ↦ ?_, fun hxK ↦ ?_⟩
    · by_cases hx0 : x = 0
      · rw [hx0, zero_pow (pow_ne_zero m (by decide))]
      · have hx_eq : x ^ (3 * 2 ^ m) = x ^ 3 := by
          simpa [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_right hsum
        let u : Eˣ := Units.mk0 x hx0
        have hu1 : u ^ (3 * (2 ^ m - 1)) = 1 := mul_right_cancel (b := u ^ 3) (by
          rw [← pow_add, show 3 * (2 ^ m - 1) + 3 = 3 * 2 ^ m by omega, one_mul]
          exact Units.ext (by simpa [u] using hx_eq))
        have hu2 : u ^ (2 ^ (2 * m) - 1) = 1 :=
          Units.ext (by simpa [u, hE] using FiniteField.pow_card_sub_one_eq_one x hx0)
        have hord : orderOf u ∣ 2 ^ m - 1 := hgcd_exp ▸
          Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hu1) (orderOf_dvd_of_pow_eq_one hu2)
        obtain ⟨t, ht⟩ := hord
        have hu_m : u ^ (2 ^ m - 1) = 1 := by rw [ht, pow_mul, pow_orderOf_eq_one, one_pow]
        have hx_m1 : x ^ (2 ^ m - 1) = 1 := by simpa [u] using congrArg Units.val hu_m
        rw [← Nat.sub_add_cancel h1m, pow_succ, hx_m1, one_mul]
    · rw [mul_comm 3 (2 ^ m), pow_mul, hxK, CharTwo.add_self_eq_zero]
  change Fintype.card K = 2 ^ m at hK
  rw [preimageCard_eq_card_filter, ← hK, ← Finset.card_univ (α := K)]
  refine (Finset.card_bij (fun (y : K) _ ↦ (y : E))
    (fun y _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem_iff y.1).mpr y.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) fun x hx ↦ ?_).symm
  exact ⟨⟨x, (hmem_iff x).mp (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩

private lemma not_isTPlateaued_of_two_walsh_zero_norms {E K : Type*} [Field E] [Field K]
    [Fintype E] [Algebra (ZMod 2) E] [Algebra (ZMod 2) K]
    {F : E → K} {b₁ b₂ : K} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hn₁ : ‖walshTransform (p := 2) (tracePairing 2 E) (tracePairing 2 K) F b₁ 0‖ ^ 2 ≠ 0)
    (hn₂ : ‖walshTransform (p := 2) (tracePairing 2 E) (tracePairing 2 K) F b₂ 0‖ ^ 2 ≠ 0)
    (hne : ‖walshTransform (p := 2) (tracePairing 2 E) (tracePairing 2 K) F b₁ 0‖ ^ 2 ≠
      ‖walshTransform (p := 2) (tracePairing 2 E) (tracePairing 2 K) F b₂ 0‖ ^ 2)
    (t : ℕ) :
    ¬ IsTPlateaued (p := 2) (tracePairing 2 E) (tracePairing 2 K) t F := fun ht ↦ by
  rw [isTPlateaued_iff] at ht
  exact hne (((ht b₁ hb₁ 0).resolve_left hn₁).trans ((ht b₂ hb₂ 0).resolve_left hn₂).symm)

/-- Explicit counterexample on $\mathbb{F}_{2^4} \to \mathbb{F}_{2^2}$ ($n = 4$, $r = 1$,
$d = \gcd(1, 4) = 1 \ne 2 = n / 2$, where $n / d = 4$ is even while $(n / 2) / d = 2$ is even): for
$F = \mathrm{goldTraceMap}\,K\,E\,1$, all hypotheses of the unamended Gold relative-trace statement
hold, yet $|F^{-1}(0)| = 4 \ne 10$, $|F^{-1}(1)| = 0 \ne 2$, $F$ is not surjective, $F$ is not
$t$-plateaued for any $t \in \mathbb{N}$, and $F$ is not almost balanced of type `(+)` (while it is
almost balanced of type `(-)` on its $3$-element image with nonempty fiber sizes $4, 6, 6$). -/
theorem erratum_gold_trace_n4_r1_counterexample :
    let E := GaloisField 2 4
    let K := IntermediateField.frobeniusPow (ZMod 2) E 2
    let _ : Fintype E := Fintype.ofFinite E
    let _ : Fintype K := Fintype.ofFinite K
    let _ : DecidableEq K := Classical.decEq K
    let F := goldTraceMap K E 1
    (Fintype.card E = 2 ^ 4 ∧ Fintype.card K = 2 ^ 2 ∧
        Even (4 / Nat.gcd 1 4) ∧ Nat.gcd 1 4 ≠ 4 / 2) ∧
      (preimageCard F 0 = 4 ∧ preimageCard F 1 = 0) ∧
      ¬ Function.Surjective F ∧
      (∀ t : ℕ, ¬ IsTPlateaued (p := 2) (tracePairing 2 E) (tracePairing 2 K) t F) ∧
      ¬ IsAlmostBalancedPos (p := 2) (tracePairing 2 E) (tracePairing 2 K) F ∧
      IsAlmostBalancedNeg (p := 2) (tracePairing 2 E) (tracePairing 2 K) F := by
  let E := GaloisField 2 4
  let K := IntermediateField.frobeniusPow (ZMod 2) E 2
  let _ : Fintype E := Fintype.ofFinite E
  let _ : Fintype K := Fintype.ofFinite K
  let _ : DecidableEq K := Classical.decEq K
  dsimp only
  let F := goldTraceMap K E 1
  have : NeZero (2 : ℕ) := ⟨by decide⟩
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  have : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
  have hE : Fintype.card E = 2 ^ (2 * 2) := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 4 (by decide)
  obtain ⟨hK, _⟩ := card_and_finrank_quadratic_frobeniusPow (by decide : 1 ≤ 2) hE
  change Fintype.card K = 2 ^ 2 at hK
  obtain ⟨_, _, hpre_sq, hwalsh_sq⟩ :=
    goldTraceMap_one_invariance (K := K) (goldTraceMap_one_sq_quadratic (by decide : 1 ≤ 2) hE)
  have hpre0 : preimageCard F 0 = 4 :=
    preimageCard_zero_quadratic_of_even (by decide : 1 ≤ 2) ⟨1, rfl⟩ hE
  have hw1 : walshTransform (p := 2) (tracePairing 2 E) (tracePairing 2 K) F 1 0 = -8 := by
    simpa using walshTransform_one_zero_quadratic_of_even ⟨1, rfl⟩ hE
  have hpre1 : preimageCard F 1 = 0 := by
    rw [preimageCard_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    have hxE := congrArg (algebraMap K E) hx
    rw [algebraMap_goldTraceMap_one_quadratic (by decide : 1 ≤ 2) hE, map_one] at hxE
    change x ^ 3 + x ^ 12 = 1 at hxE
    have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0] at hxE; norm_num at hxE
    have hx15 : x ^ 15 = 1 := by
      have hc := FiniteField.pow_card_sub_one_eq_one x hx0; rwa [hE] at hc
    have hmul3 : x ^ 6 + 1 = x ^ 3 := by
      have h1 := congrArg (x ^ 3 * ·) hxE
      rw [show x ^ 3 * (x ^ 3 + x ^ 12) = x ^ 6 + x ^ 15 by ring, hx15, mul_one] at h1
      exact h1
    have hx6 : x ^ 6 = x ^ 3 + 1 := by
      simpa [sub_eq_add_neg, CharTwo.neg_eq] using eq_sub_of_add_eq hmul3
    have hx9 : x ^ 9 = 1 := by
      rw [show x ^ 9 = x ^ 3 * x ^ 6 by ring, hx6, show x ^ 3 * (x ^ 3 + 1) = x ^ 6 + x ^ 3 by ring,
        hx6, show x ^ 3 + 1 + x ^ 3 = (x ^ 3 + x ^ 3) + 1 by ring, CharTwo.add_self_eq_zero,
        zero_add]
    have hx3 : x ^ 3 = 1 := by
      calc
        x ^ 3 = x ^ 15 * x ^ 3 := by rw [hx15, one_mul]
        _ = 1 := by rw [show x ^ 15 * x ^ 3 = (x ^ 9) ^ 2 by ring, hx9, one_pow]
    have hx12 : x ^ 12 = 1 := by rw [show x ^ 12 = (x ^ 3) ^ 4 by ring, hx3, one_pow]
    rw [hx3, hx12, CharTwo.add_self_eq_zero] at hxE
    exact zero_ne_one hxE
  have hnot_surj : ¬ Function.Surjective F := fun hs ↦ by
    have := (surjective_iff_forall_preimageCard_pos F).mp hs 1; omega
  let S : Finset K := (Finset.univ.erase 0).erase 1
  have hS_card : S.card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ 1⟩),
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hK]
    decide
  obtain ⟨ω, hω⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hω_ne1 : ω ≠ 1 := (Finset.mem_erase.mp hω).1
  have hω_ne0 : ω ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hω).2).1
  have hω_tr : ω ^ 2 + ω + 1 = 0 := by
    have h4 : ω ^ 4 = ω := by have hc := FiniteField.pow_card ω; rwa [hK] at hc
    have hfac : ω * (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by
      rw [show ω * (ω - 1) * (ω ^ 2 + ω + 1) = ω ^ 4 - ω by ring, h4, sub_self]
    exact ((mul_eq_zero.mp hfac).resolve_left
      (mul_ne_zero hω_ne0 (sub_ne_zero.mpr hω_ne1)))
  have hω_sq_ne : ω ^ 2 ≠ ω := fun heq ↦ one_ne_zero (by
    rwa [heq, CharTwo.add_self_eq_zero, zero_add] at hω_tr)
  have hω_sq_mem : ω ^ 2 ∈ S := by
    refine Finset.mem_erase.mpr ⟨fun hsq1 ↦ hω_ne0 ?_,
      Finset.mem_erase.mpr ⟨pow_ne_zero 2 hω_ne0, Finset.mem_univ _⟩⟩
    rw [hsq1] at hω_tr
    have h1 : ω + (1 + 1) = 0 := by linear_combination hω_tr
    rwa [CharTwo.add_self_eq_zero, add_zero] at h1
  have hS_eq : S = {ω, ω ^ 2} := (Finset.eq_of_subset_of_card_le
    (fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact hω
      · exact Finset.mem_singleton.mp hx2 ▸ hω_sq_mem)
    (by rw [Finset.card_pair hω_sq_ne.symm, hS_card])).symm
  have huniv_split : ∀ (M : Type) [AddCommMonoid M] (g : K → M),
      ∑ x : K, g x = g 0 + g 1 + (g ω + g (ω ^ 2)) := fun M _ g ↦ by
    rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ 0),
      ← Finset.add_sum_erase (Finset.univ.erase 0) g
        (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ 1⟩)]
    change g 0 + (g 1 + ∑ x ∈ S, g x) = _
    rw [hS_eq, Finset.sum_pair hω_sq_ne.symm, add_assoc]
  have hwω : walshTransform (p := 2) (tracePairing 2 E) (tracePairing 2 K) F ω 0 = 4 := by
    have hsum := sum_walshTransform_zero_eq_card_mul (p := 2) (tracePairing 2 E)
      (tracePairing 2 K) (fun _ h ↦ tracePairing_eq_zero_of_forall_right 2 K h) F
    rw [huniv_split, walshTransform_zero_zero, hw1, hwalsh_sq ω, hE, hK, hpre0] at hsum
    push_cast at hsum
    linear_combination hsum / 2
  have hnot_tplat : ∀ t : ℕ, ¬ IsTPlateaued (p := 2) (tracePairing 2 E) (tracePairing 2 K) t F := by
    have hn1 : ‖walshTransform (p := 2) (tracePairing 2 E) (tracePairing 2 K) F 1 0‖ ^ 2 = 64 := by
      rw [hw1]; norm_num
    have hnω : ‖walshTransform (p := 2) (tracePairing 2 E) (tracePairing 2 K) F ω 0‖ ^ 2 = 16 := by
      rw [hwω]; norm_num
    exact not_isTPlateaued_of_two_walsh_zero_norms one_ne_zero hω_ne0
      (by linarith) (by linarith) (by linarith)
  have hpreω : preimageCard F ω = 6 := by
    have htot := sum_preimageCard F
    have hE16 : Fintype.card E = 16 := hE
    rw [huniv_split, hpre0, hpre1, hpre_sq ω, hE16] at htot
    dsimp only [F] at htot ⊢
    omega
  have him_eq : imageFinset F = {0, ω, ω ^ 2} := by
    ext β
    rw [mem_imageFinset_iff_preimageCard_pos]
    by_cases h0 : β = 0
    · subst h0; simp [hpre0]
    · by_cases h1 : β = 1
      · subst h1
        have h1_ne_ω2 : (1 : K) ≠ ω ^ 2 := fun h ↦ (Finset.mem_erase.mp hω_sq_mem).1 h.symm
        simp [hpre1, one_ne_zero, hω_ne1.symm, h1_ne_ω2]
      · have hβS : β ∈ S := Finset.mem_erase.mpr ⟨h1, Finset.mem_erase.mpr ⟨h0, Finset.mem_univ β⟩⟩
        rw [hS_eq] at hβS
        rcases Finset.mem_insert.mp hβS with rfl | hβ2
        · simp [hpreω]
        · rw [Finset.mem_singleton.mp hβ2]
          exact ⟨fun _ ↦ by simp, fun _ ↦ by rw [hpre_sq ω, hpreω]; decide⟩
  have him_card : (imageFinset F).card = 3 := by
    have h0_notMem : (0 : K) ∉ ({ω, ω ^ 2} : Finset K) := by
      rw [Finset.mem_insert, Finset.mem_singleton]
      exact not_or.mpr ⟨hω_ne0.symm, (pow_ne_zero 2 hω_ne0).symm⟩
    rw [him_eq, Finset.card_insert_of_notMem h0_notMem, Finset.card_pair hω_sq_ne.symm]
  have himb : imbalance (p := 2) (tracePairing 2 E) (tracePairing 2 K) F = 24 := by
    have hsq := sum_sq_preimageCard_eq_add_imbalance (p := 2) (tracePairing 2 E)
      (tracePairing 2 K) (fun _ h ↦ tracePairing_eq_zero_of_forall_right 2 K h) F
    rw [huniv_split, hpre0, hpre1, hpre_sq ω, hpreω, hE, hK] at hsq
    norm_num at hsq; linarith
  have hdef : imbalanceDefect (p := 2) (tracePairing 2 E) (tracePairing 2 K) F = 4 / 3 := by
    rw [imbalanceDefect_def, him_card, himb, hE, hK]
    rw [show (((3 : ℕ) : ℝ) - 1) *
        ((3 : ℕ) * 24 - ((2 ^ (2 * 2) : ℕ) : ℝ) ^ 2 / ((2 ^ 2 : ℕ) : ℝ) *
          (((2 ^ 2 : ℕ) : ℝ) - (3 : ℕ))) / ((3 : ℕ) : ℝ) ^ 2 = (4 / 3 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hnot_AB_pos : ¬ IsAlmostBalancedPos (p := 2) (tracePairing 2 E) (tracePairing 2 K) F := by
    rw [isAlmostBalancedPos_iff, hdef, him_card, hE]
    rintro ⟨_, β, hβ, hβ_eq⟩
    rw [him_eq] at hβ
    rcases Finset.mem_insert.mp hβ with rfl | hβ'
    · rw [hpre0] at hβ_eq; norm_num at hβ_eq
    · rcases Finset.mem_insert.mp hβ' with rfl | hβ''
      · rw [hpreω] at hβ_eq; norm_num at hβ_eq
      · rw [Finset.mem_singleton.mp hβ'', hpre_sq ω, hpreω] at hβ_eq; norm_num at hβ_eq
  have hAB_neg : IsAlmostBalancedNeg (p := 2) (tracePairing 2 E) (tracePairing 2 K) F := by
    rw [isAlmostBalancedNeg_iff, hdef, him_card, hE]
    refine ⟨by norm_num, 0, ?_, by rw [hpre0]; norm_num⟩
    rw [him_eq]; simp
  exact ⟨⟨hE, hK, ⟨2, rfl⟩, by decide⟩, ⟨hpre0, hpre1⟩, hnot_surj, hnot_tplat, hnot_AB_pos,
    hAB_neg⟩

/-- Explicit counterexample on $\mathbb{F}_{2^8} \to \mathbb{F}_{2^4}$ ($n = 8$, $r = 1$,
$d = \gcd(1, 8) = 1 \ne 4 = n / 2$, where $n / d = 8$ is even while $(n / 2) / d = 4$ is even): for
$F = \mathrm{goldTraceMap}\,K\,E\,1$, $F$ is surjective with three distinct nonempty preimage sizes
$|F^{-1}(0)| = 16$, $|F^{-1}(1)| = 24$, and $|F^{-1}(c)| = 12$ on $10$ nonzero elements
$c \in \mathbb{F}_{16}$, so $F$ is neither $t$-plateaued for any $t \in \mathbb{N}$ nor almost
balanced. -/
theorem erratum_gold_trace_n8_r1_counterexample :
    let E := GaloisField 2 8
    let K := IntermediateField.frobeniusPow (ZMod 2) E 4
    let _ : Fintype E := Fintype.ofFinite E
    let _ : Fintype K := Fintype.ofFinite K
    let _ : DecidableEq K := Classical.decEq K
    let F := goldTraceMap K E 1
    (Fintype.card E = 2 ^ 8 ∧ Fintype.card K = 2 ^ 4 ∧
        Even (8 / Nat.gcd 1 8) ∧ Nat.gcd 1 8 ≠ 8 / 2) ∧
      Function.Surjective F ∧
      (preimageCard F 0 = 16 ∧ preimageCard F 1 = 24 ∧
        ∃ c : K, c ≠ 0 ∧ preimageCard F c = 12) ∧
      (∀ t : ℕ, ¬ IsTPlateaued (p := 2) (tracePairing 2 E) (tracePairing 2 K) t F) ∧
      ¬ IsAlmostBalanced (p := 2) (tracePairing 2 E) (tracePairing 2 K) F := by
  let E := GaloisField 2 8
  let K := IntermediateField.frobeniusPow (ZMod 2) E 4
  let _ : Fintype E := Fintype.ofFinite E
  let _ : Fintype K := Fintype.ofFinite K
  let _ : DecidableEq K := Classical.decEq K
  dsimp only
  set F := goldTraceMap K E 1
  have : NeZero (2 : ℕ) := ⟨by decide⟩
  have : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
  have hE : Fintype.card E = 2 ^ (2 * 4) := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 8 (by decide)
  obtain ⟨hK, _⟩ := card_and_finrank_quadratic_frobeniusPow (by decide : 1 ≤ 4) hE
  change Fintype.card K = 2 ^ 4 at hK
  obtain ⟨hpre_mul, hwalsh_mul, hpre_sq, hwalsh_sq⟩ :=
    goldTraceMap_one_invariance (K := K) (goldTraceMap_one_sq_quadratic (by decide : 1 ≤ 4) hE)
  have hpre0 : preimageCard F 0 = 16 :=
    preimageCard_zero_quadratic_of_even (by decide : 1 ≤ 4) ⟨2, rfl⟩ hE
  have hw1 : walshTransform (p := 2) (tracePairing 2 E) (tracePairing 2 K) F 1 0 = -32 := by
    simpa using walshTransform_one_zero_quadratic_of_even ⟨2, rfl⟩ hE
  let H₅ : Finset K := Finset.univ.filter (fun c : K ↦ c ^ 5 = 1)
  let S₂ : Finset K := (Finset.univ.erase 0) \ H₅
  have hH₅_card : H₅.card = 5 := by
    have hdvd5 : 5 ∣ Nat.card K - 1 := by rw [Nat.card_eq_fintype_card, hK]; decide
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact FiniteField.natCard_pow_fiber_of_exists (by decide : 1 ≤ 5) hdvd5 one_ne_zero
      ⟨1, one_pow 5⟩
  have h0_notMem_H₅ : (0 : K) ∉ H₅ := by simp [H₅]
  have h1_mem_H₅ : (1 : K) ∈ H₅ := by simp [H₅]
  have hH₅_sub : H₅ ⊆ Finset.univ.erase 0 := fun u hu ↦
    Finset.mem_erase.mpr ⟨fun h0 ↦ h0_notMem_H₅ (h0 ▸ hu), Finset.mem_univ u⟩
  have hS₂_card : S₂.card = 10 := by
    rw [Finset.card_sdiff_of_subset hH₅_sub, Finset.card_erase_of_mem (Finset.mem_univ 0),
      Finset.card_univ, hK, hH₅_card]
    decide
  obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (by omega : 0 < S₂.card)
  have hc₀_ne0 : c₀ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hc₀).1).1
  have hc₀_notH₅ : c₀ ∉ H₅ := (Finset.mem_sdiff.mp hc₀).2
  have hH₅_act : ∀ u ∈ H₅, ∀ x : K,
      preimageCard F (u * x) = preimageCard F x ∧
        walshTransform (p := 2) (tracePairing 2 E) (tracePairing 2 K) F (u * x) 0 =
          walshTransform (p := 2) (tracePairing 2 E) (tracePairing 2 K) F x 0 := by
    intro u hu x
    have hu5 : u ^ 5 = 1 := (Finset.mem_filter.mp hu).2
    have hu_ne0 : u ≠ 0 := fun h0 ↦ h0_notMem_H₅ (h0 ▸ hu)
    have hu_cube : (u ^ 2) ^ 3 = u := by rw [show (u ^ 2) ^ 3 = u ^ 5 * u by ring, hu5, one_mul]
    rw [← hu_cube]
    exact ⟨hpre_mul (u ^ 2) (pow_ne_zero 2 hu_ne0) x,
      hwalsh_mul (u ^ 2) (pow_ne_zero 2 hu_ne0) x⟩
  have hS₂_const : ∀ c ∈ S₂,
      preimageCard F c = preimageCard F c₀ ∧
        walshTransform (p := 2) (tracePairing 2 E) (tracePairing 2 K) F c 0 =
          walshTransform (p := 2) (tracePairing 2 E) (tracePairing 2 K) F c₀ 0 := by
    intro c hc
    have hc_ne0 : c ≠ 0 := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hc).1).1
    have hc_notH₅ : c ∉ H₅ := (Finset.mem_sdiff.mp hc).2
    set v := c₀ ^ 5
    set w := c ^ 5
    have hv3 : v ^ 3 = 1 := by
      have h15 := FiniteField.pow_card_sub_one_eq_one c₀ hc₀_ne0
      rw [hK] at h15
      rw [show v ^ 3 = c₀ ^ 15 by dsimp [v]; ring]; exact h15
    have hw3 : w ^ 3 = 1 := by
      have h15 := FiniteField.pow_card_sub_one_eq_one c hc_ne0
      rw [hK] at h15
      rw [show w ^ 3 = c ^ 15 by dsimp [w]; ring]; exact h15
    have hv_ne1 : v ≠ 1 := fun h1 ↦ hc₀_notH₅ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    have hw_ne1 : w ≠ 1 := fun h1 ↦ hc_notH₅ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    have hv_tr : v ^ 2 + v + 1 = 0 := by
      have hfac : (v - 1) * (v ^ 2 + v + 1) = 0 := by
        rw [show (v - 1) * (v ^ 2 + v + 1) = v ^ 3 - 1 by ring, hv3, sub_self]
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hv_ne1)
    have hw_roots : (w - 1) * (w - v) * (w - v ^ 2) = 0 := by
      linear_combination (sub_eq_zero.mpr hw3) - (w ^ 2 - w) * hv_tr +
        (w - 1) * (sub_eq_zero.mpr hv3)
    rcases mul_eq_zero.mp hw_roots with hw1v | hwv2
    · have hw_eq_v : w = v := sub_eq_zero.mp
        ((mul_eq_zero.mp hw1v).resolve_left (sub_ne_zero.mpr hw_ne1))
      have hu_mem : c * c₀⁻¹ ∈ H₅ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [mul_pow, inv_pow]; change w * v⁻¹ = 1
        rw [hw_eq_v, mul_inv_cancel₀ (pow_ne_zero 5 hc₀_ne0)]⟩
      rw [(inv_mul_cancel_right₀ hc₀_ne0 c).symm]
      exact hH₅_act (c * c₀⁻¹) hu_mem c₀
    · have hw_eq_v2 : w = v ^ 2 := sub_eq_zero.mp hwv2
      have hu_mem : c * (c₀ ^ 2)⁻¹ ∈ H₅ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [mul_pow, inv_pow, ← pow_mul, mul_comm 2 5, pow_mul]; change w * (v ^ 2)⁻¹ = 1
        rw [hw_eq_v2, mul_inv_cancel₀ (pow_ne_zero 2 (pow_ne_zero 5 hc₀_ne0))]⟩
      obtain ⟨hp, hw⟩ := hH₅_act (c * (c₀ ^ 2)⁻¹) hu_mem (c₀ ^ 2)
      rw [(inv_mul_cancel_right₀ (pow_ne_zero 2 hc₀_ne0) c).symm, hp, hw, hpre_sq c₀, hwalsh_sq c₀]
      exact ⟨rfl, rfl⟩
  have herase_split : ∀ (M : Type) [AddCommMonoid M] (g : K → M),
      ∑ x ∈ Finset.univ.erase 0, g x = (∑ x ∈ H₅, g x) + ∑ x ∈ S₂, g x := fun M _ g ↦ by
    rw [← Finset.sum_sdiff hH₅_sub, add_comm]
  have hwc₀ : walshTransform (p := 2) (tracePairing 2 E) (tracePairing 2 K) F c₀ 0 = 16 := by
    have hsum := sum_walshTransform_zero_eq_card_mul (p := 2) (tracePairing 2 E)
      (tracePairing 2 K) (fun _ h ↦ tracePairing_eq_zero_of_forall_right 2 K h) F
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : K)),
      walshTransform_zero_zero, herase_split] at hsum
    have hsum_H₅ : (∑ u ∈ H₅,
        walshTransform (p := 2) (tracePairing 2 E) (tracePairing 2 K) F u 0) = 5 * (-32) := by
      have hc : ∀ u ∈ H₅,
          walshTransform (p := 2) (tracePairing 2 E) (tracePairing 2 K) F u 0 = -32 := fun u hu ↦ by
        simpa [hw1] using (hH₅_act u hu 1).2
      rw [Finset.sum_congr rfl hc, Finset.sum_const, hH₅_card, nsmul_eq_mul]; norm_num
    have hsum_S₂ : (∑ c ∈ S₂,
        walshTransform (p := 2) (tracePairing 2 E) (tracePairing 2 K) F c 0) =
        10 * walshTransform (p := 2) (tracePairing 2 E) (tracePairing 2 K) F c₀ 0 := by
      rw [Finset.sum_congr rfl (fun c hc ↦ (hS₂_const c hc).2), Finset.sum_const, hS₂_card,
        nsmul_eq_mul]; norm_num
    rw [hsum_H₅, hsum_S₂, hE, hK, hpre0] at hsum
    push_cast at hsum; linear_combination hsum / 10
  have hnot_tplat : ∀ t : ℕ, ¬ IsTPlateaued (p := 2) (tracePairing 2 E) (tracePairing 2 K) t F := by
    have hn1 : ‖walshTransform (p := 2) (tracePairing 2 E) (tracePairing 2 K) F 1 0‖ ^ 2 =
        1024 := by rw [hw1]; norm_num
    have hnc₀ : ‖walshTransform (p := 2) (tracePairing 2 E) (tracePairing 2 K) F c₀ 0‖ ^ 2 =
        256 := by rw [hwc₀]; norm_num
    exact not_isTPlateaued_of_two_walsh_zero_norms one_ne_zero hc₀_ne0
      (by linarith) (by linarith) (by linarith)
  have htr_H₅ : ∀ u ∈ H₅,
      ZMod.stdAddChar (tracePairing 2 K 1 u) = if u = 1 then 1 else -1 := by
    intro u hu
    have hu5 : u ^ 5 = 1 := (Finset.mem_filter.mp hu).2
    have htr := FiniteField.algebraMap_trace_eq_sum_pow (ZMod 2) K u
    rw [finrank_eq_of_card_eq_pow 2 K hK, Nat.card_zmod] at htr
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at htr
    have hu8 : u ^ (2 ^ 3) = u ^ 3 := by rw [show u ^ (2 ^ 3) = u ^ 5 * u ^ 3 by ring, hu5, one_mul]
    change algebraMap (ZMod 2) K (Algebra.trace (ZMod 2) K u) =
      u + u ^ 2 + u ^ 4 + u ^ (2 ^ 3) at htr
    rw [hu8] at htr
    rw [tracePairing_apply, one_mul]
    by_cases hu1 : u = 1
    · subst hu1
      have h0 : Algebra.trace (ZMod 2) K 1 = 0 := (algebraMap (ZMod 2) K).injective (by
        rw [htr, map_zero, one_pow, one_pow, one_pow, CharTwo.add_self_eq_zero, zero_add,
          CharTwo.add_self_eq_zero])
      simp [h0]
    · simp only [hu1, ↓reduceIte]
      have hcyc : u ^ 4 + u ^ 3 + u ^ 2 + u + 1 = 0 := by
        have hfac : (u - 1) * (u ^ 4 + u ^ 3 + u ^ 2 + u + 1) = 0 := by
          rw [show (u - 1) * (u ^ 4 + u ^ 3 + u ^ 2 + u + 1) = u ^ 5 - 1 by ring, hu5, sub_self]
        exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hu1)
      have hsum1 : u + u ^ 2 + u ^ 4 + u ^ 3 = 1 := by
        have h1 : (u + u ^ 2 + u ^ 4 + u ^ 3) + 1 = 0 := by linear_combination hcyc
        simpa [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left h1
      have htr1 : Algebra.trace (ZMod 2) K u = 1 :=
        (algebraMap (ZMod 2) K).injective (by rw [htr, hsum1, map_one])
      rw [htr1, stdAddChar_one_zmod_two]
  have hchar_H₅ : (∑ u ∈ H₅, ZMod.stdAddChar (tracePairing 2 K 1 u)) = -3 := by
    rw [← Finset.add_sum_erase H₅ _ h1_mem_H₅, htr_H₅ 1 h1_mem_H₅]
    simp only [↓reduceIte]
    have her : ∀ u ∈ H₅.erase 1, ZMod.stdAddChar (tracePairing 2 K 1 u) = -1 := fun u hu ↦ by
      rw [htr_H₅ u (Finset.mem_of_mem_erase hu)]; simp [(Finset.mem_erase.mp hu).1]
    rw [Finset.sum_congr rfl her, Finset.sum_const, Finset.card_erase_of_mem h1_mem_H₅,
      hH₅_card, nsmul_eq_mul]; norm_num
  have hchar_S₂ : (∑ c ∈ S₂, ZMod.stdAddChar (tracePairing 2 K 1 c)) = 2 := by
    have horth := sum_stdAddChar_tracePairing (p := 2) K 1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : K)),
      map_zero, AddChar.map_zero_eq_one, herase_split, hchar_H₅] at horth
    simp only [one_ne_zero, ↓reduceIte] at horth; linear_combination horth
  have hpre1 : preimageCard F 1 = 24 := by
    have hsum := sum_walshTransform_zero_shift_eq_card_mul (p := 2) (tracePairing 2 E)
      (tracePairing 2 K) (fun _ h ↦ tracePairing_eq_zero_of_forall_right 2 K h) F 1
    have hsub_add : (fun x : E ↦ F x - 1) = fun x : E ↦ F x + (-1) := by
      ext x; rw [sub_eq_add_neg]
    rw [hsub_add, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : K)),
      walshTransform_zero_zero, herase_split] at hsum
    have hsum_H₅ : (∑ b ∈ H₅,
        walshTransform (p := 2) (tracePairing 2 E) (tracePairing 2 K)
          (fun x ↦ F x + (-1)) b 0) = 96 := by
      have ht : ∀ b ∈ H₅, walshTransform (p := 2) (tracePairing 2 E) (tracePairing 2 K)
          (fun x ↦ F x + (-1)) b 0 = ZMod.stdAddChar (tracePairing 2 K 1 b) * (-32) := fun b hb ↦ by
        have hwb : walshTransform (p := 2) (tracePairing 2 E) (tracePairing 2 K) F b 0 = -32 := by
          simpa [hw1] using (hH₅_act b hb 1).2
        rw [walshTransform_add_const, hwb, CharTwo.neg_eq, tracePairing_comm]
      rw [Finset.sum_congr rfl ht, ← Finset.sum_mul, hchar_H₅]; norm_num
    have hsum_S₂ : (∑ b ∈ S₂,
        walshTransform (p := 2) (tracePairing 2 E) (tracePairing 2 K)
          (fun x ↦ F x + (-1)) b 0) = 32 := by
      have ht : ∀ b ∈ S₂, walshTransform (p := 2) (tracePairing 2 E) (tracePairing 2 K)
          (fun x ↦ F x + (-1)) b 0 = ZMod.stdAddChar (tracePairing 2 K 1 b) * 16 := fun b hb ↦ by
        rw [walshTransform_add_const, (hS₂_const b hb).2, hwc₀, CharTwo.neg_eq, tracePairing_comm]
      rw [Finset.sum_congr rfl ht, ← Finset.sum_mul, hchar_S₂]; norm_num
    rw [hsum_H₅, hsum_S₂, hE, hK] at hsum
    have hnat : 384 = 16 * preimageCard F 1 := by
      have hC : (384 : ℂ) = 16 * (preimageCard F 1 : ℂ) := by
        push_cast at hsum ⊢; linear_combination hsum
      exact_mod_cast hC
    omega
  have hprec₀ : preimageCard F c₀ = 12 := by
    have htot := sum_preimageCard F
    have hE256 : Fintype.card E = 256 := hE
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : K)), herase_split] at htot
    have hpH₅ : (∑ u ∈ H₅, preimageCard F u) = 5 * 24 := by
      have hc : ∀ u ∈ H₅, preimageCard F u = 24 := fun u hu ↦ by
        simpa [hpre1] using (hH₅_act u hu 1).1
      rw [Finset.sum_congr rfl hc, Finset.sum_const, hH₅_card, smul_eq_mul]
    have hpS₂ : (∑ c ∈ S₂, preimageCard F c) = 10 * preimageCard F c₀ := by
      rw [Finset.sum_congr rfl (fun c hc ↦ (hS₂_const c hc).1), Finset.sum_const, hS₂_card,
        smul_eq_mul]
    rw [hpre0, hpH₅, hpS₂, hE256] at htot; omega
  have hsurj : Function.Surjective F := by
    rw [surjective_iff_forall_preimageCard_pos]
    intro β
    by_cases h0 : β = 0
    · rw [h0, hpre0]; decide
    · by_cases hH : β ∈ H₅
      · have := (hH₅_act β hH 1).1; rw [mul_one, hpre1] at this; omega
      · rw [(hS₂_const β (Finset.mem_sdiff.mpr
          ⟨Finset.mem_erase.mpr ⟨h0, Finset.mem_univ β⟩, hH⟩)).1, hprec₀]; decide
  have hnot_AB : ¬ IsAlmostBalanced (p := 2) (tracePairing 2 E) (tracePairing 2 K) F := by
    rw [isAlmostBalanced_iff]
    rintro ⟨_, β, hβ, hβ_eq⟩
    have heq_other := preimageCard_eq_of_eq_imbalanceDefect_bound (p := 2)
      (tracePairing 2 E) (tracePairing 2 K)
      (fun _ h ↦ tracePairing_eq_zero_of_forall_right 2 K h) F hβ hβ_eq
    have him_univ : imageFinset F = Finset.univ :=
      (surjective_iff_imageFinset_eq_univ F).mp hsurj
    have hc₀_ne1 : c₀ ≠ 1 := fun h1 ↦ hc₀_notH₅ (h1 ▸ h1_mem_H₅)
    by_cases hβ0 : β = 0
    · subst hβ0
      have heq := (heq_other 1 (by simp [him_univ, one_ne_zero])).trans
        (heq_other c₀ (by simp [him_univ, hc₀_ne0])).symm
      rw [hpre1, hprec₀] at heq; norm_num at heq
    · by_cases hβ1 : β = 1
      · subst hβ1
        have heq := (heq_other 0 (by simp [him_univ, zero_ne_one])).trans
          (heq_other c₀ (by simp [him_univ, hc₀_ne1])).symm
        rw [hpre0, hprec₀] at heq; norm_num at heq
      · have heq := (heq_other 0 (by simp [him_univ, Ne.symm hβ0])).trans
          (heq_other 1 (by simp [him_univ, Ne.symm hβ1])).symm
        rw [hpre0, hpre1] at heq; norm_num at heq
  exact ⟨⟨hE, hK, ⟨4, rfl⟩, by decide⟩, hsurj, ⟨hpre0, hpre1, c₀, hc₀_ne0, hprec₀⟩,
    hnot_tplat, hnot_AB⟩

end GoldTraceCounterexamples

end Papers.arxiv_2410_00611
