module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Busenhart, "Geometric Aspects to
   Diophantine Equations of the Form $x^2 + zxy + y^2 = M$ and $z$-Rings", arXiv:2411.00649,
   https://arxiv.org/abs/2411.00649. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2411_00649.SpecialPrimes

import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Non-Factoriality Criteria for $z$-Rings

This module formalizes Section 4.8 (*Many $z$-rings are not unique factorization domains*) of
Chris Busenhart, *Geometric Aspects to Diophantine Equations of the Form $x^2 + zxy + y^2 = M$ and
$z$-Rings* (`arXiv:2411.00649v1`), under standard Lean axioms.

We prove that for $|z| \ge 6$ all four signed linear combinations $(-1)^n + (-1)^m i_z$ are
irreducible in $\mathbb{Z}[i_z]$ (`ZRing z`), deduce that `ZRing z` fails to be a unique
factorization domain whenever $|z| \ge 6$ and $2 \pm z$ are not both prime in $\mathbb{Z}$, verify
necessity of $|z| \ge 6$ at $z = 4$ (both the explicit factorizations of $1 + i_4, 2, 3i_4$ and
unique factorization in `ZRing 4`), establish the counterexample $\mathbb{Z}[i_{39}]$ showing that
primality of both $2 \pm z$ does not suffice for factoriality, and record the necessary
cousin-prime condition for infinitely many factorial $z$-rings.

## Main declarations

- `Papers.«arxiv-2411.00649».lemma_irred_elem`,
  `Papers.«arxiv-2411.00649».irreducible_one_add_omega`,
  `Papers.«arxiv-2411.00649».irreducible_one_sub_omega`: irreducibility of
  $(-1)^n + (-1)^m i_z \in \mathbb{Z}[i_z]$ for $|z| \ge 6$ and $n, m \in \{0, 1\}$.
- `Papers.«arxiv-2411.00649».theo_not_uniqe_factor_domain`: for $|z| \ge 6$, if $2 + z$ and
  $2 - z$ are not both prime in $\mathbb{Z}$, then `ZRing z` is not a unique factorization domain.
- `Papers.«arxiv-2411.00649».example_z4_not_irred`,
  `Papers.«arxiv-2411.00649».counterexample_example_z4_two_sub_prime`,
  `Papers.«arxiv-2411.00649».uniqueFactorizationMonoid_zRing_four`: explicit reducible and
  irreducible factorizations in $\mathbb{Z}[i_4]$ and proof that `ZRing 4` is a unique
  factorization domain, demonstrating sharpness of $|z| \ge 6$.
- `Papers.«arxiv-2411.00649».ex_prime_neq_irreducible`,
  `Papers.«arxiv-2411.00649».not_isTypeIIElem_z39_thirteen`: counterexample at $z = 39$ where both
  $2 - 39 = -37$ and $2 + 39 = 41$ are prime in $\mathbb{Z}$, $13 \in \mathbb{Z}[i_{39}]$ is
  regular (hence irreducible) yet not prime, and `ZRing 39` is not a unique factorization domain.
- `Papers.«arxiv-2411.00649».prime_sub_two_and_add_two_of_uniqueFactorizationMonoid`,
  `Papers.«arxiv-2411.00649».infinite_cousin_primes_of_infinite_ufd_zRing`: necessary cousin-prime
  condition $p, p + 4$ prime for factoriality when $|z| \ge 6$ and for infinitely many factorial
  $z$-rings.

## Source correspondence

- Section 4.8, `\label{lemma_irred_elem}` (lines 3077–3114): `lemma_irred_elem`,
  `irreducible_one_add_omega`, `irreducible_one_sub_omega`.
- Section 4.8, `\label{theo_not_uniqe_factor_domain}` (lines 3128–3145):
  `theo_not_uniqe_factor_domain`.
- Section 4.8, example at $z = 4$ (lines 3159–3169): `example_z4_not_irred`,
  `counterexample_example_z4_two_sub_prime`, `uniqueFactorizationMonoid_zRing_four`.
- Section 4.8, `\label{ex_prime__neq_irreducible}` (lines 3173–3180): `ex_prime_neq_irreducible`,
  `not_isTypeIIElem_z39_thirteen`.
- Section 4.8, closing cousin-prime remark (lines 3191–3192):
  `prime_sub_two_and_add_two_of_uniqueFactorizationMonoid`,
  `infinite_cousin_primes_of_infinite_ufd_zRing`.

## Formalization notes

- In the unnumbered example at $z = 4$ (line 3160 of `arXiv:2411.00649v1`), the prose writes
  $2 - z = -4$ and $2 + z = 8$ (carrying over the values from $z = 6$) instead of $2 - 4 = -2$
  (which is prime in $\mathbb{Z}$) and $2 + 4 = 6$ (composite, as used on line 3161 in
  $(1 + i_4)^2 = 6 i_4$). Because $2 + 4 = 6$ is not prime, $2 \pm 4$ are still not both prime, so
  $z = 4$ genuinely witnesses necessity of $|z| \ge 6$ (`counterexample_example_z4_two_sub_prime`,
  `example_z4_not_irred`, `uniqueFactorizationMonoid_zRing_four`).
- In `\label{ex_prime__neq_irreducible}` (line 3179 of `arXiv:2411.00649v1`), the prose writes that
  $-13, 13 \in \mathbb{Z}[i_{39}]$ are "of type II" by `\label{lem_represented_M}` (and writes
  $34 + i_{39}$ for $-34 + i_{39}$), whereas `\label{lem_represented_M}` establishes that
  $-13, 13$ are regular (`IsRegularElem 39 13`, `IsRegularElem 39 (-13)`, hence
  `¬IsTypeIIElem 39 13`, matching line 2428), from which irreducibility of elements of norm
  $\pm 169$ follows (`ex_prime_neq_irreducible`, `not_isTypeIIElem_z39_thirteen`).
- In the closing remark (line 3192 of `arXiv:2411.00649v1`), the infinitude of cousin primes
  ($p, p + 4$ both prime) is stated as established via an unverified 2005 preprint, whereas it
  remains an open special case of Polignac's conjecture; the paper's stated necessary condition
  for infinitely many factorial $z$-rings holds unconditionally
  (`infinite_cousin_primes_of_infinite_ufd_zRing`).
-/

public section

namespace Papers.arxiv_2411_00649

open scoped QuadraticAlgebra

/-! ### Private arithmetic and algebraic helpers -/

private theorem prime_neg_int_iff {p : ℤ} : Prime (-p) ↔ Prime p := by
  rw [Int.prime_iff_natAbs_prime, Int.natAbs_neg, ← Int.prime_iff_natAbs_prime]

private theorem isDomain_of_six_le_abs {z : ℤ} (hz : 6 ≤ |z|) : IsDomain (ZRing z) :=
  isDomain_zRing_iff.mpr ⟨fun h ↦ by subst h; norm_num at hz, fun h ↦ by subst h; norm_num at hz⟩

private theorem irreducible_phi_iff {z : ℤ} {x : ZRing z} :
    Irreducible (phi z x) ↔ Irreducible x :=
  MulEquiv.irreducible_iff (f := (phi z).toMulEquiv)

private theorem exists_prime_dvd_sq_le_of_not_prime {m : ℤ} (hm : 2 ≤ |m|) (hnot : ¬Prime m) :
    ∃ p : ℤ, Prime p ∧ 0 < p ∧ p ∣ m ∧ p ^ 2 ≤ |m| := by
  let n : ℕ := m.natAbs
  have hn2 : 2 ≤ n := by
    rw [Int.abs_eq_natAbs] at hm
    exact_mod_cast hm
  have hn_not : ¬Nat.Prime n := mt Int.prime_iff_natAbs_prime.mpr hnot
  let q : ℕ := n.minFac
  have hq_prime : Nat.Prime q := Nat.minFac_prime (by omega)
  have hq_sq : q ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hn_not
  have hq_dvd : q ∣ n := Nat.minFac_dvd n
  refine ⟨(q : ℤ), Int.prime_iff_natAbs_prime.mpr (by simpa using hq_prime),
    by exact_mod_cast hq_prime.pos, Int.ofNat_dvd_left.mpr hq_dvd, ?_⟩
  rw [Int.abs_eq_natAbs]
  exact_mod_cast hq_sq

/-! ### Section 4.8: Irreducibility of $(-1)^n + (-1)^m i_z$ (`lemma_irred_elem`) -/

private theorem irreducible_sign_omega_of_six_le {z : ℤ} (hz : 6 ≤ z) {n m : ℕ}
    (hn : n ∈ ({0, 1} : Set ℕ)) (hm : m ∈ ({0, 1} : Set ℕ)) :
    Irreducible (((-1 : ℤ) ^ n : ZRing z) + ((-1 : ℤ) ^ m : ZRing z) * (ω : ZRing z)) := by
  let γ : ZRing z := ((-1 : ℤ) ^ n : ZRing z) + ((-1 : ℤ) ^ m : ZRing z) * (ω : ZRing z)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn hm
  have hγ_mk : γ = ⟨(-1 : ℤ) ^ n, (-1 : ℤ) ^ m⟩ := by
    rcases hn with rfl | rfl <;> rcases hm with rfl | rfl <;> { dsimp only [γ]; ext <;> simp }
  have hnorm_cases : γ.norm = 2 + z ∨ γ.norm = 2 - z := by
    rcases hn with rfl | rfl <;> rcases hm with rfl | rfl <;>
      { rw [hγ_mk, zRing_norm_eq]; dsimp only; omega }
  have hre_cases : γ.re = 1 ∨ γ.re = -1 := by
    rcases hn with rfl | rfl <;> simp [hγ_mk]
  have hγ_not_unit : ¬IsUnit γ := by
    rw [isUnit_zRing_iff]
    rcases hnorm_cases with h | h <;> omega
  have hγ_norm_ne : γ.norm ≠ 0 := by
    rcases hnorm_cases with h | h <;> omega
  have hγ_abs_le : |γ.norm| ≤ z + 2 := by
    rcases hnorm_cases with h | h
    · rw [h, abs_of_nonneg (by omega)]; omega
    · rw [h, abs_of_neg (by omega)]; omega
  refine ⟨hγ_not_unit, fun α β hγ_eq ↦ ?_⟩
  change γ = α * β at hγ_eq
  by_contra hnot
  push Not at hnot
  obtain ⟨hαu, hβu⟩ := hnot
  have hmul_norm : γ.norm = α.norm * β.norm := by rw [hγ_eq, Nz_lemma_mul]
  have hmul_abs : |γ.norm| = |α.norm| * |β.norm| := by rw [hmul_norm, abs_mul]
  have hα_ne0 : α.norm ≠ 0 := fun h0 ↦ hγ_norm_ne (by rw [hmul_norm, h0, zero_mul])
  have hβ_ne0 : β.norm ≠ 0 := fun h0 ↦ hγ_norm_ne (by rw [hmul_norm, h0, mul_zero])
  have hα_ge2 : 2 ≤ |α.norm| := by
    have h1 : α.norm ≠ 1 ∧ α.norm ≠ -1 := by
      rw [← not_or, ← isUnit_zRing_iff]; exact hαu
    rcases le_or_gt 0 α.norm with h | h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_neg h]; omega
  have hβ_ge2 : 2 ≤ |β.norm| := by
    have h1 : β.norm ≠ 1 ∧ β.norm ≠ -1 := by
      rw [← not_or, ← isUnit_zRing_iff]; exact hβu
    rcases le_or_gt 0 β.norm with h | h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_neg h]; omega
  rcases eq_or_lt_of_le hz with rfl | hz7
  · have hγ_le8 : |γ.norm| ≤ 8 := by omega
    have hex2 : |α.norm| = 2 ∨ |β.norm| = 2 := by
      by_contra hne2
      push Not at hne2
      have hα3 : 3 ≤ |α.norm| := by omega
      have hβ3 : 3 ≤ |β.norm| := by omega
      nlinarith
    have hreg2 : IsRegularElem 6 2 := lem_represented_M.2.2 Int.prime_two (by decide)
    obtain ⟨hnrep2, hnrepm2⟩ := (lemma_ir_and_reg_primes Int.prime_two).1.mp hreg2
    rcases hex2 with hα2 | hβ2
    · rcases abs_eq (by decide : (0 : ℤ) ≤ 2) |>.mp hα2 with h | h
      · exact hnrep2 (isRepresented_iff.mpr ⟨α, h⟩)
      · exact hnrepm2 (isRepresented_iff.mpr ⟨α, h⟩)
    · rcases abs_eq (by decide : (0 : ℤ) ≤ 2) |>.mp hβ2 with h | h
      · exact hnrep2 (isRepresented_iff.mpr ⟨β, h⟩)
      · exact hnrepm2 (isRepresented_iff.mpr ⟨β, h⟩)
  · have h2α_le : 2 * |α.norm| ≤ z + 2 := by nlinarith [abs_nonneg α.norm]
    have hα_abs_lt : |α.norm| < z - 2 := by omega
    obtain ⟨hα_low, hα_high⟩ := abs_lt.mp hα_abs_lt
    have hrep_α : IsRepresented z α.norm := isRepresented_iff.mpr ⟨α, rfl⟩
    obtain ⟨k, hk⟩ := (lem_represented_M.1
      (by rw [abs_of_nonneg (by omega)]; omega)
      (by rw [abs_of_nonneg (by omega)]; omega)).mp hrep_α
    have hk_ge2 : 2 ≤ k := by
      by_contra hk_lt
      push Not at hk_lt
      interval_cases k <;>
        { rw [← hk] at hα_ge2; norm_num at hα_ge2 }
    have hα_pos : 0 < α.norm := by rw [← hk]; positivity
    obtain ⟨ε, hpos⟩ :=
      ((coro_pos_sol (by omega) hα_pos).2 α (isDiophantineSolution_iff.mpr rfl)).2.1
    obtain ⟨hε_norm, hε_re, hε_im⟩ := isPosSolution_iff.mp hpos
    let ξ : ZRing z := (ε : ZRing z) * α
    have hξ_norm : ξ.norm = (k : ℤ) ^ 2 := hε_norm.trans hk.symm
    have hξ_zero : ξ.re = 0 ∨ ξ.im = 0 := by
      by_contra hboth
      push Not at hboth
      have hre1 : 1 ≤ ξ.re := by dsimp only [ξ] at hboth ⊢; omega
      have him1 : 1 ≤ ξ.im := by dsimp only [ξ] at hboth ⊢; omega
      have hprod1 : 1 ≤ ξ.re * ξ.im := by nlinarith
      have hz_prod : z ≤ z * ξ.re * ξ.im := by nlinarith
      have hnorm_ge : z + 2 ≤ ξ.norm := by rw [zRing_norm_eq]; nlinarith
      have : ξ.norm = α.norm := hε_norm
      omega
    have hk_dvd_ξ : ((k : ℤ) : ZRing z) ∣ ξ := by
      rcases hξ_zero with hre0 | him0
      · have him_eq : ξ.im = (k : ℤ) := by
          rw [zRing_norm_eq, hre0] at hξ_norm
          have h0 : 0 ≤ ξ.im := hε_im
          nlinarith
        refine ⟨(ω : ZRing z), ?_⟩
        rw [intCast_zRing_eq_mk]
        ext
        · rw [hre0, zRing_mul_re]; simp
        · rw [him_eq, zRing_mul_im]; simp
      · have hre_eq : ξ.re = (k : ℤ) := by
          rw [zRing_norm_eq, him0] at hξ_norm
          have h0 : 0 ≤ ξ.re := hε_re
          nlinarith
        refine ⟨1, ?_⟩
        rw [mul_one, intCast_zRing_eq_mk]
        ext
        · exact hre_eq
        · exact him0
    have hξ_dvd_α : ξ ∣ α := by
      refine ⟨((ε⁻¹ : (ZRing z)ˣ) : ZRing z), ?_⟩
      dsimp only [ξ]
      calc α = (((ε⁻¹ * ε : (ZRing z)ˣ) : ZRing z)) * α := by
            rw [inv_mul_cancel, Units.val_one, one_mul]
        _ = ((ε : ZRing z) * α) * ((ε⁻¹ : (ZRing z)ˣ) : ZRing z) := by
            rw [Units.val_mul]; ring
    have hk_dvd_γ : ((k : ℤ) : ZRing z) ∣ γ :=
      (hk_dvd_ξ.trans hξ_dvd_α).trans ⟨β, hγ_eq⟩
    have hk_dvd_re : (k : ℤ) ∣ γ.re := (lem_trinity_divisability.2.2 (k : ℤ) γ).mp hk_dvd_γ |>.1
    have hk_dvd_one : (k : ℤ) ∣ 1 := by
      rcases hre_cases with h1 | hm1
      · rwa [h1] at hk_dvd_re
      · rw [hm1] at hk_dvd_re
        exact dvd_neg.mp hk_dvd_re
    have hk_le1 : (k : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hk_dvd_one
    omega

/-- Irreducibility of signed unit combinations (`\label{lemma_irred_elem}`): for $z \in \mathbb{Z}$
with $|z| \ge 6$ and $n, m \in \{0, 1\}$, the element $(-1)^n + (-1)^m i_z$ is irreducible in
`ZRing z`. -/
theorem lemma_irred_elem {z : ℤ} (hz : 6 ≤ |z|) {n m : ℕ}
    (hn : n ∈ ({0, 1} : Set ℕ)) (hm : m ∈ ({0, 1} : Set ℕ)) :
    Irreducible (((-1 : ℤ) ^ n : ZRing z) + ((-1 : ℤ) ^ m : ZRing z) * (ω : ZRing z)) := by
  rcases le_or_gt 0 z with hz0 | hz0
  · rw [abs_of_nonneg hz0] at hz
    exact irreducible_sign_omega_of_six_le hz hn hm
  · rw [abs_of_neg hz0] at hz
    rw [← irreducible_phi_iff]
    have hm' : 1 - m ∈ ({0, 1} : Set ℕ) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm ⊢
      omega
    have hmap : phi z (((-1 : ℤ) ^ n : ZRing z) + ((-1 : ℤ) ^ m : ZRing z) * (ω : ZRing z)) =
        ((-1 : ℤ) ^ n : ZRing (-z)) + ((-1 : ℤ) ^ (1 - m) : ZRing (-z)) * (ω : ZRing (-z)) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      rcases hm with rfl | rfl <;> simp [phi_omega]
    rw [hmap]
    exact irreducible_sign_omega_of_six_le hz hn hm'

/-- For $|z| \ge 6$, $1 + i_z$ is irreducible in `ZRing z`. -/
theorem irreducible_one_add_omega {z : ℤ} (hz : 6 ≤ |z|) :
    Irreducible (1 + (ω : ZRing z)) := by
  simpa using lemma_irred_elem hz (n := 0) (m := 0) (by simp) (by simp)

/-- For $|z| \ge 6$, $1 - i_z$ is irreducible in `ZRing z`. -/
theorem irreducible_one_sub_omega {z : ℤ} (hz : 6 ≤ |z|) :
    Irreducible (1 - (ω : ZRing z)) := by
  have h := lemma_irred_elem hz (n := 0) (m := 1) (by simp) (by simp)
  simpa [sub_eq_add_neg] using h

/-! ### Section 4.8 (cont.): Non-factoriality criterion (`theo_not_uniqe_factor_domain`) -/

private theorem not_ufd_of_six_le {z : ℤ} (hz : 6 ≤ z)
    (hnot : ¬(Prime (2 + z) ∧ Prime (2 - z))) :
    ¬UniqueFactorizationMonoid (ZRing z) := by
  have : IsDomain (ZRing z) := isDomain_of_six_le_abs (by rw [abs_of_nonneg (by omega)]; exact hz)
  intro hUFD
  have : UniqueFactorizationMonoid (ZRing z) := hUFD
  rcases eq_or_lt_of_le hz with rfl | hz7
  · have hreg2 : IsRegularElem 6 2 := lem_represented_M.2.2 Int.prime_two (by decide)
    have hirr2 : Irreducible (2 : ZRing 6) := (isRegularElem_iff.mp hreg2).2
    have hp2 : Prime (2 : ZRing 6) := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr2
    have hsq : (1 + (ω : ZRing 6)) ^ 2 = (2 : ZRing 6) * ⟨0, 4⟩ := by decide
    have hdvd : (2 : ZRing 6) ∣ 1 + (ω : ZRing 6) := hp2.dvd_of_dvd_pow ⟨⟨0, 4⟩, hsq⟩
    have hdvd_re : (2 : ℤ) ∣ (1 + (ω : ZRing 6)).re :=
      ((lem_trinity_divisability.2.2 2 (1 + (ω : ZRing 6))).mp hdvd).1
    have hre1 : (1 + (ω : ZRing 6)).re = 1 := by simp
    rw [hre1] at hdvd_re
    omega
  · rw [not_and_or] at hnot
    rcases hnot with hnot_add | hnot_sub
    · obtain ⟨p, hp, hp_pos, ⟨k, hk⟩, hp_sq⟩ :=
        exists_prime_dvd_sq_le_of_not_prime (m := 2 + z) (by rw [abs_of_nonneg (by omega)]; omega)
          hnot_add
      rw [abs_of_nonneg (by omega)] at hp_sq
      have hp_lt : p < z - 2 := by
        by_contra hge
        push Not at hge
        have hsq_ge : (z - 2) ^ 2 ≤ p ^ 2 := by nlinarith
        nlinarith
      have hreg_p : IsRegularElem z p :=
        lem_represented_M.2.2 hp (by rw [abs_of_pos hp_pos, abs_of_nonneg (by omega)]; exact hp_lt)
      have hp_zprime : Prime (p : ZRing z) :=
        UniqueFactorizationMonoid.irreducible_iff_prime.mp (isRegularElem_iff.mp hreg_p).2
      have hsq_eq : (1 + (ω : ZRing z)) ^ 2 = ((2 + z : ℤ) : ZRing z) * (ω : ZRing z) := by
        rw [sq, intCast_zRing_eq_mk]; ext <;> simp
      have hdvd_sq : (p : ZRing z) ∣ (1 + (ω : ZRing z)) ^ 2 := by
        refine ⟨(k : ZRing z) * (ω : ZRing z), ?_⟩
        rw [hsq_eq, hk, Int.cast_mul, mul_assoc]
      have hdvd_elem : (p : ZRing z) ∣ 1 + (ω : ZRing z) := hp_zprime.dvd_of_dvd_pow hdvd_sq
      have hdvd_re : p ∣ (1 + (ω : ZRing z)).re :=
        ((lem_trinity_divisability.2.2 p (1 + (ω : ZRing z))).mp hdvd_elem).1
      simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_one, QuadraticAlgebra.re_omega,
        add_zero] at hdvd_re
      exact hp.not_isUnit (isUnit_of_dvd_one hdvd_re)
    · obtain ⟨p, hp, hp_pos, ⟨k, hk⟩, hp_sq⟩ :=
        exists_prime_dvd_sq_le_of_not_prime (m := 2 - z) (by rw [abs_of_neg (by omega)]; omega)
          hnot_sub
      rw [abs_of_neg (by omega), show -(2 - z) = z - 2 by omega] at hp_sq
      have hp_lt : p < z - 2 := by
        by_contra hge
        push Not at hge
        have hsq_ge : (z - 2) ^ 2 ≤ p ^ 2 := by nlinarith
        nlinarith
      have hreg_p : IsRegularElem z p :=
        lem_represented_M.2.2 hp (by rw [abs_of_pos hp_pos, abs_of_nonneg (by omega)]; exact hp_lt)
      have hp_zprime : Prime (p : ZRing z) :=
        UniqueFactorizationMonoid.irreducible_iff_prime.mp (isRegularElem_iff.mp hreg_p).2
      have hsq_eq : (1 - (ω : ZRing z)) ^ 2 = ((z - 2 : ℤ) : ZRing z) * (ω : ZRing z) := by
        rw [sq, intCast_zRing_eq_mk]
        ext
        · simp
        · simp only [zRing_mul_im, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_one,
            QuadraticAlgebra.re_omega, QuadraticAlgebra.im_sub, QuadraticAlgebra.im_one,
            QuadraticAlgebra.im_omega]
          ring
      have hzm2 : z - 2 = p * (-k) := by linear_combination -hk
      have hdvd_sq : (p : ZRing z) ∣ (1 - (ω : ZRing z)) ^ 2 := by
        refine ⟨((-k : ℤ) : ZRing z) * (ω : ZRing z), ?_⟩
        rw [hsq_eq, hzm2, Int.cast_mul, mul_assoc]
      have hdvd_elem : (p : ZRing z) ∣ 1 - (ω : ZRing z) := hp_zprime.dvd_of_dvd_pow hdvd_sq
      have hdvd_re : p ∣ (1 - (ω : ZRing z)).re :=
        ((lem_trinity_divisability.2.2 p (1 - (ω : ZRing z))).mp hdvd_elem).1
      simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_one, QuadraticAlgebra.re_omega,
        sub_zero] at hdvd_re
      exact hp.not_isUnit (isUnit_of_dvd_one hdvd_re)

/-- Non-factoriality theorem (`\label{theo_not_uniqe_factor_domain}`): for $z \in \mathbb{Z}$ with
$|z| \ge 6$, if $2 + z$ and $2 - z$ are not both prime in $\mathbb{Z}$, then `ZRing z` is not a
unique factorization domain. -/
theorem theo_not_uniqe_factor_domain {z : ℤ} (hz : 6 ≤ |z|)
    (hnot : ¬(Prime (2 + z) ∧ Prime (2 - z))) :
    ¬UniqueFactorizationMonoid (ZRing z) := by
  rcases le_or_gt 0 z with hz0 | hz0
  · rw [abs_of_nonneg hz0] at hz
    exact not_ufd_of_six_le hz hnot
  · rw [abs_of_neg hz0] at hz
    intro hUFD
    have hUFD_neg : UniqueFactorizationMonoid (ZRing (-z)) :=
      (phi z).toMulEquiv.uniqueFactorizationMonoid_iff.mp hUFD
    have hnot_neg : ¬(Prime (2 + -z) ∧ Prime (2 - -z)) := by
      rw [show 2 + -z = 2 - z by omega, show 2 - -z = 2 + z by omega, and_comm]
      exact hnot
    exact not_ufd_of_six_le hz hnot_neg hUFD_neg

/-! ### Section 4.8 (cont.): Sharpness at $z = 4$ (`example_z4_not_irred` and UFD proof) -/

/-- Explicit factorizations in $\mathbb{Z}[i_4]$ (Section 4.8 example, lines 3159–3169): $2 + 4 = 6$
is not prime, $(1 + i_4)^2 = 6 i_4 = 2 \cdot (3 i_4)$, none of $1 + i_4, 2, 3 i_4$ is irreducible,
and $1 - i_4, 2 - i_4, 3 - i_4, 1 - 2 i_4$ are irreducible of norms $-2, -3, -2, -3$. -/
theorem example_z4_not_irred :
    ¬Prime (2 + (4 : ℤ)) ∧
    ((1 + (ω : ZRing 4)) ^ 2 = (6 : ZRing 4) * ω ∧
      (6 : ZRing 4) * (ω : ZRing 4) = (2 : ZRing 4) * ((3 : ZRing 4) * ω)) ∧
    (1 + (ω : ZRing 4) = (1 - ω) * (2 - ω) ∧
      1 + (ω : ZRing 4) = (3 - ω) * (1 - 2 * ω)) ∧
    (2 : ZRing 4) = (1 - ω) * (3 - ω) ∧
    (3 : ZRing 4) * ω = (2 - ω) * (1 - 2 * ω) ∧
    (¬Irreducible (1 + (ω : ZRing 4)) ∧ ¬Irreducible (2 : ZRing 4) ∧
      ¬Irreducible ((3 : ZRing 4) * ω)) ∧
    (Irreducible (1 - (ω : ZRing 4)) ∧ Irreducible (2 - (ω : ZRing 4)) ∧
      Irreducible (3 - (ω : ZRing 4)) ∧ Irreducible (1 - 2 * (ω : ZRing 4))) := by
  have hp2 : Prime (2 : ℤ) := Int.prime_two
  have hp3 : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hirr_1m : Irreducible (1 - (ω : ZRing 4)) :=
    irreducible_of_norm_prime_or_neg (Or.inr (by
      have : -(1 - (ω : ZRing 4)).norm = 2 := by decide
      rw [this]; exact hp2))
  have hirr_2m : Irreducible (2 - (ω : ZRing 4)) :=
    irreducible_of_norm_prime_or_neg (Or.inr (by
      have : -(2 - (ω : ZRing 4)).norm = 3 := by decide
      rw [this]; exact hp3))
  have hirr_3m : Irreducible (3 - (ω : ZRing 4)) :=
    irreducible_of_norm_prime_or_neg (Or.inr (by
      have : -(3 - (ω : ZRing 4)).norm = 2 := by decide
      rw [this]; exact hp2))
  have hirr_1m2 : Irreducible (1 - 2 * (ω : ZRing 4)) :=
    irreducible_of_norm_prime_or_neg (Or.inr (by
      have : -(1 - 2 * (ω : ZRing 4)).norm = 3 := by decide
      rw [this]; exact hp3))
  have hf1 : 1 + (ω : ZRing 4) = (1 - ω) * (2 - ω) := by decide
  have hf2 : 1 + (ω : ZRing 4) = (3 - ω) * (1 - 2 * ω) := by decide
  have hf3 : (2 : ZRing 4) = (1 - ω) * (3 - ω) := by decide
  have hf4 : (3 : ZRing 4) * ω = (2 - ω) * (1 - 2 * ω) := by decide
  refine ⟨mt Int.prime_iff_natAbs_prime.mp (by decide),
    ⟨by decide, by decide⟩,
    ⟨hf1, hf2⟩, hf3, hf4,
    ⟨fun h ↦ (h.isUnit_or_isUnit hf1).elim hirr_1m.not_isUnit hirr_2m.not_isUnit,
      fun h ↦ (h.isUnit_or_isUnit hf3).elim hirr_1m.not_isUnit hirr_3m.not_isUnit,
      fun h ↦ (h.isUnit_or_isUnit hf4).elim hirr_2m.not_isUnit hirr_1m2.not_isUnit⟩,
    ⟨hirr_1m, hirr_2m, hirr_3m, hirr_1m2⟩⟩

/-- Arithmetic check for the $z = 4$ example: at $z = 4$ one has $2 - 4 = -2$, which is prime in
$\mathbb{Z}$, while $2 + 4 = 6$ is composite (rather than $2 - z = -4$ and $2 + z = 8$). -/
theorem counterexample_example_z4_two_sub_prime :
    2 - (4 : ℤ) = -2 ∧ Prime (2 - (4 : ℤ)) ∧ 2 + (4 : ℤ) = 6 ∧ ¬Prime (2 + (4 : ℤ)) :=
  ⟨by decide, Int.prime_iff_natAbs_prime.mpr (by decide), by decide,
    mt Int.prime_iff_natAbs_prime.mp (by decide)⟩

private def nearestQuot (x N : ℤ) : ℤ :=
  let M := |N|
  let q := (2 * x + M) / (2 * M)
  if 0 ≤ N then q else -q

private theorem two_mul_sub_nearestQuot_sq_le (x : ℤ) {N : ℤ} (hN : N ≠ 0) :
    (2 * (x - nearestQuot x N * N)) ^ 2 ≤ N ^ 2 := by
  let M : ℤ := |N|
  have hM_pos : 0 < M := abs_pos.mpr hN
  let q : ℤ := (2 * x + M) / (2 * M)
  let r : ℤ := (2 * x + M) % (2 * M)
  have hdiv : r + 2 * M * q = 2 * x + M := Int.emod_add_mul_ediv (2 * x + M) (2 * M)
  have hr0 : 0 ≤ r := Int.emod_nonneg (2 * x + M) (by omega)
  have hr1 : r < 2 * M := Int.emod_lt_of_pos (2 * x + M) (by omega)
  have hqN : nearestQuot x N * N = q * M := by
    dsimp only [nearestQuot, M, q]
    split_ifs with h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_neg (lt_of_not_ge h0)]; ring
  rw [hqN]
  have hdiff : 2 * (x - q * M) = r - M := by linarith
  have hM_sq : M ^ 2 = N ^ 2 := sq_abs N
  rw [hdiff, ← hM_sq]
  nlinarith

private theorem exists_div_norm_lt_zRing_four (α : ZRing 4) {β : ZRing 4} (hβ : β ≠ 0) :
    ∃ γ ρ : ZRing 4, α = β * γ + ρ ∧ ρ.norm.natAbs < β.norm.natAbs := by
  have : IsDomain (ZRing 4) := isDomain_zRing_iff.mpr ⟨by decide, by decide⟩
  let N : ℤ := β.norm
  have hN_ne : N ≠ 0 := fun h0 ↦ by
    rcases (Nz_lemma_zero β).mp h0 with rfl | ⟨h, _⟩ | ⟨h, _⟩
    · exact hβ rfl
    · omega
    · omega
  let δ : ZRing 4 := α * star β
  let U : ℤ := δ.re + 2 * δ.im
  let V : ℤ := δ.im
  let qu : ℤ := nearestQuot U N
  let qv : ℤ := nearestQuot V N
  let γ : ZRing 4 := ⟨qu - 2 * qv, qv⟩
  let ρ : ZRing 4 := α - β * γ
  refine ⟨γ, ρ, by dsimp only [ρ]; ring, ?_⟩
  let η : ZRing 4 := ρ * star β
  have hη_eq : η = δ - (N : ZRing 4) * γ := by
    dsimp only [η, ρ, δ, N]
    rw [sub_mul, mul_right_comm β γ (star β), (Nz_lemma_conj β).1, algebraMap_zRing_eq_intCast]
  let ru : ℤ := U - qu * N
  let rv : ℤ := V - qv * N
  have hη_im : η.im = rv := by
    rw [hη_eq, intCast_zRing_eq_mk]
    simp only [QuadraticAlgebra.im_sub, zRing_mul_im]
    dsimp only [rv, V, γ]
    ring
  have hη_u : η.re + 2 * η.im = ru := by
    rw [hη_eq, intCast_zRing_eq_mk]
    simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, zRing_mul_re, zRing_mul_im]
    dsimp only [ru, U, γ]
    ring
  have h4η_norm : 4 * η.norm = (2 * ru) ^ 2 - 3 * (2 * rv) ^ 2 := by
    calc 4 * η.norm = 4 * ((η.re + 2 * η.im) ^ 2 - 3 * η.im ^ 2) := by
          rw [zRing_norm_eq]; ring
      _ = (2 * ru) ^ 2 - 3 * (2 * rv) ^ 2 := by rw [hη_u, hη_im]; ring
  have hru_sq : (2 * ru) ^ 2 ≤ N ^ 2 := two_mul_sub_nearestQuot_sq_le U hN_ne
  have hrv_sq : (2 * rv) ^ 2 ≤ N ^ 2 := two_mul_sub_nearestQuot_sq_le V hN_ne
  have hN2_pos : 0 < N ^ 2 := sq_pos_of_ne_zero hN_ne
  have h4η_abs : |4 * η.norm| < 4 * N ^ 2 := abs_lt.mpr ⟨by linarith [sq_nonneg (2 * ru)],
    by linarith [sq_nonneg (2 * rv)]⟩
  have hη_prod : η.norm = ρ.norm * N := by
    dsimp only [η, N]
    rw [Nz_lemma_mul, (Nz_lemma_conj β).2]
  have habs_lt : |ρ.norm| < |N| := by
    have h1 : 4 * (|ρ.norm| * |N|) < 4 * (|N| * |N|) := by
      calc 4 * (|ρ.norm| * |N|) = |(4 : ℤ)| * |η.norm| := by
            rw [hη_prod, abs_mul]; norm_num
        _ = |4 * η.norm| := (abs_mul 4 η.norm).symm
        _ < 4 * N ^ 2 := h4η_abs
        _ = 4 * (|N| * |N|) := by rw [← sq_abs, sq]
    have hN_abs_pos : 0 < |N| := abs_pos.mpr hN_ne
    nlinarith
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at habs_lt
  exact_mod_cast habs_lt

/-- Sharpness of $|z| \ge 6$ in `theo_not_uniqe_factor_domain`: the ring $\mathbb{Z}[i_4]$
(`ZRing 4`) is a unique factorization domain even though $2 + 4 = 6$ is not prime. -/
theorem uniqueFactorizationMonoid_zRing_four : UniqueFactorizationMonoid (ZRing 4) := by
  have : IsDomain (ZRing 4) := isDomain_zRing_iff.mpr ⟨by decide, by decide⟩
  have : IsPrincipalIdealRing (ZRing 4) := by
    refine ⟨fun I ↦ ?_⟩
    classical
    by_cases hzero : ∀ x ∈ I, x = 0
    · refine ⟨0, ?_⟩
      ext x
      simp only [Ideal.submodule_span_eq, Ideal.mem_span_singleton, zero_dvd_iff]
      exact ⟨fun hx ↦ hzero x hx, fun hx ↦ hx ▸ I.zero_mem⟩
    · push Not at hzero
      obtain ⟨x₀, hx₀I, hx₀_ne⟩ := hzero
      have hex : ∃ n : ℕ, ∃ β ∈ I, β ≠ 0 ∧ β.norm.natAbs = n :=
        ⟨x₀.norm.natAbs, x₀, hx₀I, hx₀_ne, rfl⟩
      let n₀ : ℕ := Nat.find hex
      obtain ⟨β, hβI, hβ_ne, hβ_norm⟩ := Nat.find_spec hex
      refine ⟨β, ?_⟩
      ext α
      simp only [Ideal.submodule_span_eq, Ideal.mem_span_singleton]
      refine ⟨fun hαI ↦ ?_, fun ⟨γ, hγ⟩ ↦ hγ ▸ I.mul_mem_right γ hβI⟩
      obtain ⟨γ, ρ, hα_eq, hρ_lt⟩ := exists_div_norm_lt_zRing_four α hβ_ne
      have hρI : ρ ∈ I := by
        have : ρ = α - β * γ := by linear_combination -hα_eq
        rw [this]
        exact I.sub_mem hαI (I.mul_mem_right γ hβI)
      by_cases hρ0 : ρ = 0
      · exact ⟨γ, by rw [hα_eq, hρ0, add_zero]⟩
      · exfalso
        rw [hβ_norm] at hρ_lt
        exact Nat.find_min hex hρ_lt ⟨ρ, hρI, hρ0, rfl⟩
  exact PrincipalIdealRing.to_uniqueFactorizationMonoid

/-! ### Section 4.8 (cont.): Counterexample to the converse at $z = 39$
(`ex_prime_neq_irreducible`) and necessary cousin-prime condition -/

private theorem irreducible_of_norm_eq_neg_sq_of_isRegularElem {z p : ℤ} {γ : ZRing z}
    (hreg : IsRegularElem z p) (hnorm : γ.norm = -(p ^ 2)) :
    Irreducible γ := by
  obtain ⟨hp, _⟩ := isRegularElem_iff.mp hreg
  obtain ⟨hnrep_p, hnrep_mp⟩ := (lemma_ir_and_reg_primes hp).1.mp hreg
  have hp_nat : Nat.Prime p.natAbs := Int.prime_iff_natAbs_prime.mp hp
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · rcases isUnit_zRing_iff.mp hu with h1 | hm1
    · nlinarith [sq_nonneg p]
    · exact hp.not_isUnit (Int.isUnit_iff.mpr (sq_eq_one_iff.mp (by omega)))
  · have hmul : -(p ^ 2) = a.norm * b.norm := by rw [← hnorm, hab, Nz_lemma_mul]
    have hnat : p.natAbs ^ 2 = a.norm.natAbs * b.norm.natAbs := by
      have := congrArg Int.natAbs hmul
      rwa [Int.natAbs_neg, Int.natAbs_pow, Int.natAbs_mul] at this
    obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp_nat).mp ⟨b.norm.natAbs, hnat⟩
    interval_cases k
    · simp only [pow_zero] at hk_eq
      exact Or.inl (isUnit_zRing_iff.mpr (Int.natAbs_eq_iff.mp hk_eq))
    · exfalso
      simp only [pow_one] at hk_eq
      rcases Int.natAbs_eq_natAbs_iff.mp hk_eq with hap | hamp
      · exact hnrep_p (isRepresented_iff.mpr ⟨a, hap⟩)
      · exact hnrep_mp (isRepresented_iff.mpr ⟨a, hamp⟩)
    · rw [hk_eq] at hnat
      have hb1 : b.norm.natAbs = 1 :=
        Nat.eq_of_mul_eq_mul_left (pow_pos hp_nat.pos 2) (by linarith)
      exact Or.inr (isUnit_zRing_iff.mpr (Int.natAbs_eq_iff.mp hb1))

/-- Counterexample to the converse of `theo_not_uniqe_factor_domain` at $z = 39$
(`\label{ex_prime__neq_irreducible}`): $|39| \ge 6$ and both $2 - 39 = -37$ and $2 + 39 = 41$ are
prime in $\mathbb{Z}$, yet $(5 - i_{39})(-34 + i_{39}) = -13^2$ is a factorization into
irreducibles in `ZRing 39` where $13$ is regular (hence irreducible) but not prime, so `ZRing 39`
is not a unique factorization domain. -/
theorem ex_prime_neq_irreducible :
    6 ≤ |(39 : ℤ)| ∧ Prime (2 - (39 : ℤ)) ∧ Prime (2 + (39 : ℤ)) ∧
    (⟨5, -1⟩ : ZRing 39) * ⟨-34, 1⟩ = -((13 : ZRing 39) ^ 2) ∧
    star (⟨5, -1⟩ : ZRing 39) = ⟨-34, 1⟩ ∧
    IsRegularElem 39 13 ∧ IsRegularElem 39 (-13) ∧
    Irreducible (⟨5, -1⟩ : ZRing 39) ∧ Irreducible (⟨-34, 1⟩ : ZRing 39) ∧
    Irreducible (13 : ZRing 39) ∧
    ¬Prime (13 : ZRing 39) ∧ ¬UniqueFactorizationMonoid (ZRing 39) := by
  have hp13 : Prime (13 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hreg13 : IsRegularElem 39 13 := lem_represented_M.2.2 hp13 (by decide)
  have hreg_m13 : IsRegularElem 39 (-13) := isRegularElem_neg_iff.mpr hreg13
  have hirr13 : Irreducible (13 : ZRing 39) := (isRegularElem_iff.mp hreg13).2
  have hfac : (⟨5, -1⟩ : ZRing 39) * ⟨-34, 1⟩ = -((13 : ZRing 39) ^ 2) := by decide
  have hnot_prime13 : ¬Prime (13 : ZRing 39) := by
    intro hpz
    have hdvd_prod : (13 : ZRing 39) ∣ (⟨5, -1⟩ : ZRing 39) * ⟨-34, 1⟩ :=
      ⟨-(13 : ZRing 39), by rw [hfac]; ring⟩
    rcases hpz.dvd_or_dvd hdvd_prod with hd1 | hd2
    · have him := ((lem_trinity_divisability.2.2 13 ⟨5, -1⟩).mp hd1).2
      dsimp only at him
      omega
    · have him := ((lem_trinity_divisability.2.2 13 ⟨-34, 1⟩).mp hd2).2
      dsimp only at him
      omega
  have hnot_ufd : ¬UniqueFactorizationMonoid (ZRing 39) := by
    have : IsDomain (ZRing 39) := isDomain_of_six_le_abs (by decide)
    intro hUFD
    have : UniqueFactorizationMonoid (ZRing 39) := hUFD
    exact hnot_prime13 (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr13)
  refine ⟨by decide,
    Int.prime_iff_natAbs_prime.mpr (by decide),
    Int.prime_iff_natAbs_prime.mpr (by decide),
    hfac, by decide, hreg13, hreg_m13,
    irreducible_of_norm_eq_neg_sq_of_isRegularElem hreg13 (by decide),
    irreducible_of_norm_eq_neg_sq_of_isRegularElem hreg13 (by decide),
    hirr13, hnot_prime13, hnot_ufd⟩

/-- Clarification for `\label{ex_prime__neq_irreducible}` (line 3179): $13$ and $-13$ are regular
(hence not of Type II) in `ZRing 39`. -/
theorem not_isTypeIIElem_z39_thirteen :
    ¬IsTypeIIElem 39 13 ∧ ¬IsTypeIIElem 39 (-13) := by
  have ⟨_, _, _, _, _, hreg13, hreg_m13, _⟩ := ex_prime_neq_irreducible
  exact ⟨fun h ↦ (isIrregularElem_iff.mp (isTypeIIElem_iff.mp h).1).2
      (isRegularElem_iff.mp hreg13).2,
    fun h ↦ (isIrregularElem_iff.mp (isTypeIIElem_iff.mp h).1).2
      (isRegularElem_iff.mp hreg_m13).2⟩

/-- Contrapositive cousin-prime condition for factoriality (Section 4.8, line 3191): for
$|z| \ge 6$, if `ZRing z` is a unique factorization domain, then both $z - 2$ and $z + 2$ are
prime in $\mathbb{Z}$. -/
theorem prime_sub_two_and_add_two_of_uniqueFactorizationMonoid {z : ℤ} (hz : 6 ≤ |z|)
    (hUFD : UniqueFactorizationMonoid (ZRing z)) :
    Prime (z - 2) ∧ Prime (z + 2) := by
  have hboth : Prime (2 + z) ∧ Prime (2 - z) := by
    by_contra hnot
    exact theo_not_uniqe_factor_domain hz hnot hUFD
  refine ⟨?_, by rw [add_comm]; exact hboth.1⟩
  rw [show z - 2 = -(2 - z) by omega, prime_neg_int_iff]
  exact hboth.2

/-- Necessary cousin-prime condition for infinitely many factorial $z$-rings (Section 4.8,
lines 3191–3192): if `ZRing z` is a unique factorization domain for infinitely many $z \in
\mathbb{Z}$, then there are infinitely many cousin prime pairs $p, p + 4 \in \mathbb{Z}$. -/
theorem infinite_cousin_primes_of_infinite_ufd_zRing
    (hinf : {z : ℤ | UniqueFactorizationMonoid (ZRing z)}.Infinite) :
    {p : ℤ | Prime p ∧ Prime (p + 4)}.Infinite := by
  let B : Set ℤ := ((Finset.Icc (-5 : ℤ) 5 : Finset ℤ) : Set ℤ)
  have hdiff : ({z : ℤ | UniqueFactorizationMonoid (ZRing z)} \ B).Infinite :=
    hinf.sdiff (Finset.Icc (-5 : ℤ) 5).finite_toSet
  have himg : ((fun z : ℤ ↦ z - 2) ''
      ({z : ℤ | UniqueFactorizationMonoid (ZRing z)} \ B)).Infinite :=
    hdiff.image fun a _ b _ hab ↦ by omega
  refine himg.mono ?_
  rintro p ⟨z, ⟨hUFD, hnot_mem⟩, rfl⟩
  have hz6 : 6 ≤ |z| := by
    simp only [B, Finset.mem_coe, Finset.mem_Icc, not_and_or] at hnot_mem
    rcases le_or_gt 0 z with h | h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_neg h]; omega
  obtain ⟨hp1, hp2⟩ := prime_sub_two_and_add_two_of_uniqueFactorizationMonoid hz6 hUFD
  exact ⟨hp1, by rwa [show z - 2 + 4 = z + 2 by omega]⟩

end Papers.arxiv_2411_00649
