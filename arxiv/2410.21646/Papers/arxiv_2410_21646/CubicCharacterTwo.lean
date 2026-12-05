module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias C. Relyea, "The Quadratic and Cubic
   Characters of 2", arXiv:2410.21646, https://arxiv.org/abs/2410.21646, DOI:
   https://doi.org/10.1080/0025570X.2025.2574223. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_21646.CubicReciprocity
public import Papers.arxiv_2410_21646.PrimeRepresentation

import Mathlib.Tactic.LinearCombination

/-!
# The Cubic Character of 2

Formalization of Euler and Gauss's criterion for the cubic character of `2` modulo rational primes
`p ≡ 1 (mod 3)` (`\label{Theorem: MAIN THEOREM}` in Section 1 and its proof and consequences in
Section 5, "The Cubic Character of 2: The Complex Cases") of Matias C. Relyea, *The Quadratic and
Cubic Characters of 2*, `arXiv:2410.21646` (published in *Mathematics Magazine*, DOI
`10.1080/0025570X.2025.2574223`), verified under standard Lean axioms.

All results are stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Nat.Prime`,
`Int.ModEq`, `ZMod`, `𝓞 K`, and `Ideal.powerResidueSymbolIdeal`), following the paper's proof
through cubic Jacobi sums, uniqueness up to sign of `4p = A² + 27B²`, primary Eisenstein primes
modulo `2`, and Galois conjugation descent from `𝓞 K ⧸ (π)` to `ZMod p`.

## Main declarations

- `Papers.«arxiv-2410.21646».exists_cube_zmod_eq_iff_exists_cube_modEq`,
  `Papers.«arxiv-2410.21646».solvable_mod_split_prime_of_solvable_mod_prime`,
  `Papers.«arxiv-2410.21646».int_cube_congr_two_mod_prime_of_dvd_split_prime`,
  `Papers.«arxiv-2410.21646».solvable_mod_prime_of_solvable_mod_split_prime`,
  `Papers.«arxiv-2410.21646».solvable_mod_prime_iff_solvable_mod_split_prime`:
  reduction and Galois-conjugation lifting of `x ^ 3 ≡ 2` between a rational prime `p` and a split
  Eisenstein prime `π ∈ 𝓞 K` of norm `p`.
- `Papers.«arxiv-2410.21646».cubic_congr_two_solvable_forward`,
  `Papers.«arxiv-2410.21646».cubic_congr_two_solvable_backward`,
  `Papers.«arxiv-2410.21646».cubic_congr_two_solvable_iff_eq_sq_add_twenty_seven_sq`,
  `Papers.«arxiv-2410.21646».exists_cube_zmod_eq_two_iff_eq_sq_add_twenty_seven_sq`,
  `Papers.«arxiv-2410.21646».powerResidueSymbolIdeal_two_split_prime_eq_one_iff`,
  `Papers.«arxiv-2410.21646».prime_eq_sq_add_twenty_seven_sq_unique_up_to_sign`:
  the main theorem that for any rational prime `p ≡ 1 (mod 3)`, `x ^ 3 ≡ 2 (mod p)` is solvable if
  and only if `p = C ^ 2 + 27 * D ^ 2` for integers `C, D` (unique up to sign).
- `Papers.«arxiv-2410.21646».exists_unique_up_to_sign_prime_eq_sq_add_three_sq`,
  `Papers.«arxiv-2410.21646».euler_cubic_character_two_iff_three_dvd`,
  `Papers.«arxiv-2410.21646».gauss_werke_cubic_nonresidue_iff_quad_form`:
  Fermat's unique-up-to-sign representation `p = a ^ 2 + 3 * b ^ 2`, Euler's `3 ∣ b` criterion,
  and Gauss's *Werke VIII* dichotomy `p = x ^ 2 + 27 * y ^ 2` versus `p = 4 * x ^ 2 + 2 * x * y +
  7 * y ^ 2` for primes `p ≡ 1 (mod 3)`.
- `Papers.«arxiv-2410.21646».twenty_eight_le_sq_add_twenty_seven_sq`,
  `Papers.«arxiv-2410.21646».twenty_eight_le_prime_of_eq_sq_add_twenty_seven_sq`,
  `Papers.«arxiv-2410.21646».not_exists_cube_congr_two_of_prime_mod_three_eq_one_lt_twenty_eight`,
  `Papers.«arxiv-2410.21646».cubic_congr_two_solvable_iff_all_primes`,
  `Papers.«arxiv-2410.21646».example_thirty_one_cubic_residue_of_two`:
  the lower bound `p ≥ 28` on prime representations `p = C ^ 2 + 27 * D ^ 2`, unsolvability for
  primes `p ≡ 1 (mod 3)` below `28` (`p ∈ {7, 13, 19}`), complete classification across all
  rational primes, and intended-domain verification at `p = 31`.

## Source correspondence

- `main.tex`, lines 588–592 (Gauss's *Werke VIII* binary quadratic form dichotomy and Fermat/Euler
  `p = a² + 3b²` criterion): `exists_unique_up_to_sign_prime_eq_sq_add_three_sq`,
  `euler_cubic_character_two_iff_three_dvd`, `gauss_werke_cubic_nonresidue_iff_quad_form`.
- `main.tex`, lines 593–595 (`\label{Theorem: MAIN THEOREM}`) and lines 1089–1106 (proof):
  `solvable_mod_split_prime_of_solvable_mod_prime`,
  `int_cube_congr_two_mod_prime_of_dvd_split_prime`,
  `solvable_mod_prime_of_solvable_mod_split_prime`,
  `cubic_congr_two_solvable_forward`, `cubic_congr_two_solvable_backward`,
  `cubic_congr_two_solvable_iff_eq_sq_add_twenty_seven_sq`,
  `exists_cube_zmod_eq_two_iff_eq_sq_add_twenty_seven_sq`,
  `powerResidueSymbolIdeal_two_split_prime_eq_one_iff`,
  `prime_eq_sq_add_twenty_seven_sq_unique_up_to_sign`.
- `main.tex`, line 1108 (`p ≥ 28` bound when `|C|, |D| ≥ 1`):
  `twenty_eight_le_sq_add_twenty_seven_sq`,
  `twenty_eight_le_prime_of_eq_sq_add_twenty_seven_sq`,
  `not_exists_cube_congr_two_of_prime_mod_three_eq_one_lt_twenty_eight`,
  `cubic_congr_two_solvable_iff_all_primes`,
  `example_thirty_one_cubic_residue_of_two`.
- `main.tex`, lines 1109–1114 (Examples 9 and 10 at moduli `29` and `259`): counterexample
  witnesses `example_twenty_nine_solvable_despite_no_representation` and
  `example_two_hundred_fifty_nine_unsolvable_composite` are recorded in `Errata.lean`.
-/

public section

namespace Papers.arxiv_2410_21646

open scoped NumberField
open IsCyclotomicExtension.Rat.Three

/-! ### Section 1: Congruence Bridges Between `ℤ`, `ZMod n`, and Split Primes in `𝓞 K` -/

/-- An integer `a` is a cube in `ZMod n` if and only if the cubic congruence `x ^ 3 ≡ a [ZMOD n]`
admits an integer solution. -/
theorem exists_cube_zmod_eq_iff_exists_cube_modEq (n : ℕ) (a : ℤ) :
    (∃ y : ZMod n, y ^ 3 = (a : ZMod n)) ↔ ∃ x : ℤ, x ^ 3 ≡ a [ZMOD n] := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨ZMod.cast y, (ZMod.intCast_eq_intCast_iff _ a n).mp ?_⟩
    rw [Int.cast_pow, ZMod.intCast_zmod_cast, hy]
  · rintro ⟨x, hx⟩
    exact ⟨(x : ZMod n), by rw [← Int.cast_pow]; exact (ZMod.intCast_eq_intCast_iff _ a n).mpr hx⟩

section SplitPrimeBridge

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

/-- Every element `π ∈ 𝓞 K` divides its `ℤ`-norm `(Algebra.norm ℤ π : 𝓞 K)` via `π * conj K π`. -/
theorem dvd_intCast_of_norm_eq {π : 𝓞 K} {m : ℤ} (hnorm : Algebra.norm ℤ π = m) :
    π ∣ (m : 𝓞 K) :=
  ⟨conj K π, by rw [← hnorm, (mul_conj_eq_norm π).symm]⟩

/-- If `π ∈ 𝓞 K` has norm `p` and `x ^ 3 ≡ 2 [ZMOD p]` is solvable in `ℤ`, then `x ^ 3 ≡ 2 (mod π)`
is solvable in `𝓞 K` because `π` divides `p = π * conj K π`. -/
theorem solvable_mod_split_prime_of_solvable_mod_prime {π : 𝓞 K} {p : ℕ}
    (hnorm : Algebra.norm ℤ π = p) (hsolv : ∃ x : ℤ, x ^ 3 ≡ 2 [ZMOD p]) :
    ∃ x : 𝓞 K, π ∣ x ^ 3 - 2 := by
  obtain ⟨k, hk⟩ := hsolv
  obtain ⟨q, hq⟩ : (p : ℤ) ∣ k ^ 3 - 2 := hk.symm.dvd
  have hp_dvd : π ∣ (p : 𝓞 K) := by simpa using dvd_intCast_of_norm_eq hnorm
  have hcast : (k : 𝓞 K) ^ 3 - 2 = (p : 𝓞 K) * (q : 𝓞 K) := by exact_mod_cast hq
  exact ⟨(k : 𝓞 K), dvd_trans hp_dvd ⟨(q : 𝓞 K), hcast⟩⟩

/-- Galois-conjugation descent from a split prime `π ∈ 𝓞 K` of rational prime norm `p` to `ℤ`: if
`k ∈ ℤ` satisfies `π ∣ (k ^ 3 - 2)` in `𝓞 K`, then `conj K π` also divides `k ^ 3 - 2`, hence
`p = π * conj K π` divides `(k ^ 3 - 2) ^ 2` in `𝓞 K` and in `ℤ`, forcing `k ^ 3 ≡ 2 [ZMOD p]`. -/
theorem int_cube_congr_two_mod_prime_of_dvd_split_prime {π : 𝓞 K} {p : ℕ} (hp : p.Prime)
    (hnorm : Algebra.norm ℤ π = p) {k : ℤ} (hk : π ∣ (k : 𝓞 K) ^ 3 - 2) :
    conj K π ∣ (k : 𝓞 K) ^ 3 - 2 ∧
      (p : 𝓞 K) ∣ ((k : 𝓞 K) ^ 3 - 2) ^ 2 ∧
      (p : ℤ) ∣ (k ^ 3 - 2) ^ 2 ∧
      k ^ 3 ≡ 2 [ZMOD p] := by
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  obtain ⟨q, hq⟩ := hk
  have hfix : conj K ((k : 𝓞 K) ^ 3 - 2) = (k : 𝓞 K) ^ 3 - 2 := by
    rw [map_sub, map_pow, conj_intCast, map_ofNat]
  have hconj_dvd : conj K π ∣ (k : 𝓞 K) ^ 3 - 2 :=
    ⟨conj K q, by rw [← hfix, hq, map_mul]⟩
  have hprod_ok : (p : 𝓞 K) ∣ ((k : 𝓞 K) ^ 3 - 2) ^ 2 := by
    have hmul : π * conj K π ∣ ((k : 𝓞 K) ^ 3 - 2) * ((k : 𝓞 K) ^ 3 - 2) :=
      mul_dvd_mul ⟨q, hq⟩ hconj_dvd
    simpa [mul_conj_eq_norm π, hnorm, sq] using hmul
  have hprod_int : (p : ℤ) ∣ (k ^ 3 - 2) ^ 2 := by
    have hcast : ((k : 𝓞 K) ^ 3 - 2) ^ 2 = (((k ^ 3 - 2) ^ 2 : ℤ) : 𝓞 K) := by push_cast; ring
    rw [hcast, ← Int.cast_natCast p] at hprod_ok
    have ha :=
      ((intCast_dvd_iff_eisensteinIntEquiv hζ (p : ℤ) (((k ^ 3 - 2) ^ 2 : ℤ) : 𝓞 K)).mp
        hprod_ok).1
    rwa [map_intCast, QuadraticAlgebra.re_intCast] at ha
  have hdvd_int : (p : ℤ) ∣ k ^ 3 - 2 :=
    (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hprod_int
  obtain ⟨c, hc⟩ := hdvd_int
  exact ⟨hconj_dvd, hprod_ok, hprod_int, Int.modEq_iff_dvd.mpr ⟨-c, by linarith⟩⟩

/-- If `π ∈ 𝓞 K` has rational prime norm `p` and `x ^ 3 ≡ 2 (mod π)` is solvable in `𝓞 K`, then
because `𝓞 K ⧸ (π)` has cardinality `p`, there exists an integer representative `k ∈ ℤ` solving
`k ^ 3 ≡ 2 (mod π)` and hence `k ^ 3 ≡ 2 [ZMOD p]`. -/
theorem solvable_mod_prime_of_solvable_mod_split_prime {π : 𝓞 K} {p : ℕ} (hp : p.Prime)
    (hnorm : Algebra.norm ℤ π = p) (hsolv : ∃ x : 𝓞 K, π ∣ x ^ 3 - 2) :
    ∃ k : ℤ, k ^ 3 ≡ 2 [ZMOD p] := by
  obtain ⟨x, hx⟩ := hsolv
  have hnat_prime : (Algebra.norm ℤ π).natAbs.Prime := by
    rw [hnorm, Int.natAbs_natCast]; exact hp
  obtain ⟨k, hk_sub⟩ := exists_int_sub_dvd_of_norm_natAbs_prime hnat_prime x
  have hcube_sub : π ∣ (k : 𝓞 K) ^ 3 - x ^ 3 := by
    refine dvd_trans hk_sub ⟨(k : 𝓞 K) ^ 2 + (k : 𝓞 K) * x + x ^ 2, ?_⟩
    ring
  have hk_dvd : π ∣ (k : 𝓞 K) ^ 3 - 2 := by
    have hsum := dvd_add hcube_sub hx
    rwa [show (k : 𝓞 K) ^ 3 - x ^ 3 + (x ^ 3 - 2) = (k : 𝓞 K) ^ 3 - 2 by ring] at hsum
  exact ⟨k, (int_cube_congr_two_mod_prime_of_dvd_split_prime hp hnorm hk_dvd).2.2.2⟩

/-- Equivalence of solvability of `x ^ 3 ≡ 2` modulo a rational prime `p` and modulo any split
Eisenstein prime `π ∈ 𝓞 K` of norm `p`. -/
theorem solvable_mod_prime_iff_solvable_mod_split_prime {π : 𝓞 K} {p : ℕ} (hp : p.Prime)
    (hnorm : Algebra.norm ℤ π = p) :
    (∃ x : ℤ, x ^ 3 ≡ 2 [ZMOD p]) ↔ ∃ x : 𝓞 K, π ∣ x ^ 3 - 2 :=
  ⟨solvable_mod_split_prime_of_solvable_mod_prime hnorm,
    solvable_mod_prime_of_solvable_mod_split_prime hp hnorm⟩

end SplitPrimeBridge

/-! ### Section 2: Proof of the Main Theorem (`p ≡ 1 (mod 3)`) -/

private lemma prime_ge_seven_of_mod_three_eq_one {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    7 ≤ p := by
  by_contra hlt
  have hp2 : 2 ≤ p := hp.two_le
  have hp4 : p = 4 := by omega
  exact absurd (hp4 ▸ hp) (by decide)

private lemma even_A_of_four_mul_eq_even_B {n A D : ℤ} (h : 4 * n = A ^ 2 + 27 * (2 * D) ^ 2) :
    A % 2 = 0 := by
  rcases Int.emod_two_eq_zero_or_one A with h0 | h1
  · exact h0
  · exfalso
    obtain ⟨k, hk⟩ : ∃ k : ℤ, A = 2 * k + 1 := ⟨A / 2, by omega⟩
    have hmod : 4 * n = 4 * (k ^ 2 + k + 27 * D ^ 2) + 1 := by
      rw [hk] at h; linarith
    omega

/-- Forward implication of the cubic character of `2` for rational primes `p ≡ 1 (mod 3)`: if
`x ^ 3 ≡ 2 [ZMOD p]` is solvable, then `p = C ^ 2 + 27 * D ^ 2` for some integers `C, D`. -/
theorem cubic_congr_two_solvable_forward {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1)
    (hsolv : ∃ x : ℤ, x ^ 3 ≡ 2 [ZMOD p]) :
    ∃ C D : ℤ, (p : ℤ) = C ^ 2 + 27 * D ^ 2 := by
  set hζ₀ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  obtain ⟨π, hprime, hsp, hnorm, -, ⟨B, hbB⟩⟩ := exists_strictPrimary_norm_eq_prime hp hp3
  set a : ℤ := ((eisensteinIntEquiv hζ₀).symm π).re
  set b : ℤ := ((eisensteinIntEquiv hζ₀).symm π).im
  have hp_ge7 : 7 ≤ p := prime_ge_seven_of_mod_three_eq_one hp hp3
  have hne4 : Algebra.norm ℤ π ≠ 4 := by rw [hnorm]; omega
  have hsolv_π : ∃ x : 𝓞 (CyclotomicField 3 ℚ), π ∣ x ^ 3 - 2 :=
    solvable_mod_split_prime_of_solvable_mod_prime hnorm hsolv
  obtain ⟨-, hb2⟩ :=
    (cubic_congr_two_solvable_iff_coords_of_isPrimary hζ₀ hprime (Or.inl hsp) hne4).mp hsolv_π
  set A : ℤ := 2 * a - b
  have h4p : 4 * (p : ℤ) = A ^ 2 + 27 * B ^ 2 := by
    have hn : (p : ℤ) = a ^ 2 - a * b + b ^ 2 := by
      rw [← hnorm, ← eisensteinNorm_eisensteinIntEquiv_symm hζ₀ π, EisensteinInt.eisensteinNorm_def]
    rw [hn, (four_mul_eisenstein_norm_identities a b).1]
    dsimp only [A]
    rw [hbB]
    ring
  have hB_even : B % 2 = 0 := by
    rw [Int.ModEq] at hb2
    omega
  set D : ℤ := B / 2
  have hBD : B = 2 * D := by omega
  have hA_even : A % 2 = 0 := even_A_of_four_mul_eq_even_B (hBD ▸ h4p)
  set C : ℤ := A / 2
  have hAC : A = 2 * C := by omega
  refine ⟨C, D, ?_⟩
  rw [hAC, hBD] at h4p
  linarith

/-- Reverse implication of the cubic character of `2` for rational primes `p ≡ 1 (mod 3)`: if
`p = C ^ 2 + 27 * D ^ 2` for integers `C, D`, then `x ^ 3 ≡ 2 [ZMOD p]` is solvable in `ℤ`. -/
theorem cubic_congr_two_solvable_backward {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1)
    (hrep : ∃ C D : ℤ, (p : ℤ) = C ^ 2 + 27 * D ^ 2) :
    ∃ x : ℤ, x ^ 3 ≡ 2 [ZMOD p] := by
  obtain ⟨C, D, hpCD⟩ := hrep
  have h4CD : 4 * (p : ℤ) = (2 * C) ^ 2 + 27 * (2 * D) ^ 2 := by linear_combination 4 * hpCD
  set hζ₀ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  obtain ⟨π, hprime, hsp, hnorm, -, ⟨B, hbB⟩⟩ := exists_strictPrimary_norm_eq_prime hp hp3
  set a : ℤ := ((eisensteinIntEquiv hζ₀).symm π).re
  set b : ℤ := ((eisensteinIntEquiv hζ₀).symm π).im
  set A : ℤ := 2 * a - b
  have hn : (p : ℤ) = a ^ 2 - a * b + b ^ 2 := by
    rw [← hnorm, ← eisensteinNorm_eisensteinIntEquiv_symm hζ₀ π, EisensteinInt.eisensteinNorm_def]
  have h4AB : 4 * (p : ℤ) = A ^ 2 + 27 * B ^ 2 := by
    rw [hn, (four_mul_eisenstein_norm_identities a b).1]
    dsimp only [A]
    rw [hbB]
    ring
  obtain ⟨-, hB_sign⟩ := four_mul_prime_eq_sq_add_twenty_seven_sq_unique_up_to_sign hp h4CD h4AB
  have hb_even : b % 2 = 0 := by
    rcases hB_sign with hB | hB <;> omega
  have hb2 : b ≡ 0 [ZMOD 2] := by
    rw [Int.ModEq]; omega
  have hp_ge7 : 7 ≤ p := prime_ge_seven_of_mod_three_eq_one hp hp3
  have hp_odd : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).mpr (by omega)
  have ha2 : a ≡ 1 [ZMOD 2] := by
    rw [Int.ModEq]
    rcases Int.emod_two_eq_zero_or_one a with ha0 | ha1
    · exfalso
      obtain ⟨ka, hka⟩ : (2 : ℤ) ∣ a := Int.dvd_of_emod_eq_zero ha0
      obtain ⟨kb, hkb⟩ : (2 : ℤ) ∣ b := Int.dvd_of_emod_eq_zero hb_even
      have hp_even : (p : ℤ) = 2 * (2 * ka ^ 2 - 2 * ka * kb + 2 * kb ^ 2) := by
        rw [hn, hka, hkb]; ring
      omega
    · exact ha1
  have hne4 : Algebra.norm ℤ π ≠ 4 := by rw [hnorm]; omega
  have hsolv_π : ∃ x : 𝓞 (CyclotomicField 3 ℚ), π ∣ x ^ 3 - 2 :=
    (cubic_congr_two_solvable_iff_coords_of_isPrimary hζ₀ hprime (Or.inl hsp) hne4).mpr ⟨ha2, hb2⟩
  exact solvable_mod_prime_of_solvable_mod_split_prime hp hnorm hsolv_π

/-- **Main Theorem (The Cubic Character of `2`)**: for any rational prime `p` satisfying
`p ≡ 1 (mod 3)`, the cubic congruence `x ^ 3 ≡ 2 [ZMOD p]` is solvable if and only if there exist
integers `C` and `D` such that `p = C ^ 2 + 27 * D ^ 2`. -/
theorem cubic_congr_two_solvable_iff_eq_sq_add_twenty_seven_sq {p : ℕ} (hp : p.Prime)
    (hp3 : p % 3 = 1) :
    (∃ x : ℤ, x ^ 3 ≡ 2 [ZMOD p]) ↔ ∃ C D : ℤ, (p : ℤ) = C ^ 2 + 27 * D ^ 2 :=
  ⟨cubic_congr_two_solvable_forward hp hp3, cubic_congr_two_solvable_backward hp hp3⟩

/-- `ZMod p` formulation of `cubic_congr_two_solvable_iff_eq_sq_add_twenty_seven_sq`: for any
rational prime `p ≡ 1 (mod 3)`, `2` is a cube in `ZMod p` if and only if
`p = C ^ 2 + 27 * D ^ 2` for some integers `C, D`. -/
theorem exists_cube_zmod_eq_two_iff_eq_sq_add_twenty_seven_sq {p : ℕ} (hp : p.Prime)
    (hp3 : p % 3 = 1) :
    (∃ x : ZMod p, x ^ 3 = 2) ↔ ∃ C D : ℤ, (p : ℤ) = C ^ 2 + 27 * D ^ 2 := by
  simpa using (exists_cube_zmod_eq_iff_exists_cube_modEq p 2).trans
    (cubic_congr_two_solvable_iff_eq_sq_add_twenty_seven_sq hp hp3)

/-- Cubic-residue-symbol formulation of `cubic_congr_two_solvable_iff_eq_sq_add_twenty_seven_sq`:
for any split Eisenstein prime `π ∈ 𝓞 K` whose norm is a rational prime `p` (with `p ≡ 1 (mod 3)`),
`(2 / π)_3 = 1` if and only if `p = C ^ 2 + 27 * D ^ 2` for some integers `C, D`. -/
theorem powerResidueSymbolIdeal_two_split_prime_eq_one_iff {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {3} ℚ K] {π : 𝓞 K} {p : ℕ}
    (hp : p.Prime) (hp3 : p % 3 = 1) (hnorm : Algebra.norm ℤ π = p) :
    Ideal.powerResidueSymbolIdeal (Ideal.span {π}) 3 (Ideal.Quotient.mk _ 2) = 1 ↔
      ∃ C D : ℤ, (p : ℤ) = C ^ 2 + 27 * D ^ 2 := by
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  have hp_ge7 : 7 ≤ p := prime_ge_seven_of_mod_three_eq_one hp hp3
  have hπ : Prime π := prime_of_norm_eq_prime hp hnorm
  have hcop : (Ideal.absNorm (Ideal.span {π})).Coprime 3 :=
    absNorm_span_singleton_coprime_three_of_prime hπ (by rw [hnorm]; omega)
  have hndvd2 : ¬(π ∣ (2 : 𝓞 K)) := fun ⟨q, hq⟩ ↦ by
    have hnorm2 : Algebra.norm ℤ (2 : 𝓞 K) = 4 := by
      rw [show (2 : 𝓞 K) = ((2 : ℤ) : 𝓞 K) + (0 : ℤ) * hζ.toInteger by simp,
        hζ.norm_intCast_add_intCast_mul_toInteger_of_three]
      norm_num
    have hmul : (4 : ℤ) = (p : ℤ) * Algebra.norm ℤ q := by rw [← hnorm2, hq, map_mul, hnorm]
    have hnn : 0 ≤ Algebra.norm ℤ q := norm_nonneg q
    have hp7 : (7 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp_ge7
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · rw [← h0, mul_zero] at hmul; norm_num at hmul
    · nlinarith
  rw [Ideal.powerResidueSymbolIdeal_span_eq_one_iff_exists_pow_sub_mem hπ hcop hndvd2,
    ← solvable_mod_prime_iff_solvable_mod_split_prime hp hnorm,
    cubic_congr_two_solvable_iff_eq_sq_add_twenty_seven_sq hp hp3]

/-- Uniqueness up to sign of `p = C ^ 2 + 27 * D ^ 2` for any rational prime `p`: if
`p = C ^ 2 + 27 * D ^ 2 = C' ^ 2 + 27 * D' ^ 2`, then `C' = ±C` and `D' = ±D`. -/
theorem prime_eq_sq_add_twenty_seven_sq_unique_up_to_sign {p : ℕ} (hp : p.Prime)
    {C D C' D' : ℤ} (hCD : (p : ℤ) = C ^ 2 + 27 * D ^ 2)
    (hC'D' : (p : ℤ) = C' ^ 2 + 27 * D' ^ 2) :
    (C' = C ∨ C' = -C) ∧ (D' = D ∨ D' = -D) := by
  have h4 : 4 * (p : ℤ) = (2 * C) ^ 2 + 27 * (2 * D) ^ 2 := by linear_combination 4 * hCD
  have h4' : 4 * (p : ℤ) = (2 * C') ^ 2 + 27 * (2 * D') ^ 2 := by linear_combination 4 * hC'D'
  obtain ⟨hC, hD⟩ := four_mul_prime_eq_sq_add_twenty_seven_sq_unique_up_to_sign hp h4 h4'
  exact ⟨by omega, by omega⟩

/-! ### Section 3: Euler's `p = a² + 3b²` Criterion and Gauss's *Werke VIII* Dichotomy -/

private lemma odd_pair_of_four_mul_eq_odd_B {n A B : ℤ} (hAB : 4 * n = A ^ 2 + 27 * B ^ 2)
    (hB_odd : B % 2 = 1) : A % 2 = 1 := by
  rcases Int.emod_two_eq_zero_or_one A with h0 | h1
  · exfalso
    obtain ⟨kA, hkA⟩ := Int.dvd_of_emod_eq_zero h0
    obtain ⟨kB, hkB⟩ : ∃ kB : ℤ, B = 2 * kB + 1 := ⟨B / 2, by omega⟩
    have hmod : 4 * n = 4 * (kA ^ 2 + 27 * kB ^ 2 + 27 * kB + 6) + 3 := by
      rw [hkA, hkB] at hAB; linarith
    omega
  · exact h1

private lemma three_dvd_sub_or_add {a b : ℤ} (ha : ¬(3 : ℤ) ∣ a) (hb : ¬(3 : ℤ) ∣ b) :
    (3 : ℤ) ∣ a - b ∨ (3 : ℤ) ∣ a + b := by
  rcases (by omega : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2) with ha3 | ha3 | ha3
  · exact absurd ⟨a / 3, by omega⟩ ha
  · rcases (by omega : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2) with hb3 | hb3 | hb3
    · exact absurd ⟨b / 3, by omega⟩ hb
    · exact Or.inl ⟨(a - b) / 3, by omega⟩
    · exact Or.inr ⟨(a + b) / 3, by omega⟩
  · rcases (by omega : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2) with hb3 | hb3 | hb3
    · exact absurd ⟨b / 3, by omega⟩ hb
    · exact Or.inr ⟨(a + b) / 3, by omega⟩
    · exact Or.inl ⟨(a - b) / 3, by omega⟩

private lemma associated_four_mul_of_sq_add_three_sq {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1)
    {a b : ℤ} (hab : (p : ℤ) = a ^ 2 + 3 * b ^ 2) (hb3 : ¬(3 : ℤ) ∣ b) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∃ B : ℤ, a - ε * b = 3 * B ∧ B % 2 = 1 ∧
        4 * (p : ℤ) = (a + 3 * (ε * b)) ^ 2 + 27 * B ^ 2 := by
  have hp_ge7 : 7 ≤ p := prime_ge_seven_of_mod_three_eq_one hp hp3
  have hp_odd : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).mpr (by omega)
  have ha3 : ¬(3 : ℤ) ∣ a := fun ⟨k, hk⟩ ↦ by
    have hd3 : (3 : ℤ) ∣ (p : ℤ) := ⟨3 * k ^ 2 + b ^ 2, by rw [hab, hk]; ring⟩
    have hnat : 3 ∣ p := Int.ofNat_dvd.mp hd3
    omega
  have hpar : (a - b) % 2 = 1 ∧ (a + b) % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one a with ha2 | ha2 <;>
      rcases Int.emod_two_eq_zero_or_one b with hb2 | hb2
    · exfalso
      obtain ⟨ka, hka⟩ := Int.dvd_of_emod_eq_zero ha2
      obtain ⟨kb, hkb⟩ := Int.dvd_of_emod_eq_zero hb2
      have hev : (p : ℤ) = 4 * (ka ^ 2 + 3 * kb ^ 2) := by rw [hab, hka, hkb]; ring
      omega
    · omega
    · omega
    · exfalso
      obtain ⟨ka, hka⟩ : ∃ ka : ℤ, a = 2 * ka + 1 := ⟨a / 2, by omega⟩
      obtain ⟨kb, hkb⟩ : ∃ kb : ℤ, b = 2 * kb + 1 := ⟨b / 2, by omega⟩
      have hev : (p : ℤ) = 4 * (ka ^ 2 + ka + 3 * kb ^ 2 + 3 * kb + 1) := by
        rw [hab, hka, hkb]; ring
      omega
  rcases three_dvd_sub_or_add ha3 hb3 with ⟨B, hB⟩ | ⟨B, hB⟩
  · have hB_odd : B % 2 = 1 := by omega
    have hsq : (a - b) ^ 2 = 9 * B ^ 2 := by rw [hB]; ring
    refine ⟨1, Or.inl rfl, B, by linarith, hB_odd, ?_⟩
    linear_combination 4 * hab + 3 * hsq
  · have hB_odd : B % 2 = 1 := by omega
    have hsq : (a + b) ^ 2 = 9 * B ^ 2 := by rw [hB]; ring
    refine ⟨-1, Or.inr rfl, B, by linarith, hB_odd, ?_⟩
    linear_combination 4 * hab + 3 * hsq

/-- Fermat's `p = a ^ 2 + 3 * b ^ 2` representation theorem (with uniqueness up to sign): every
rational prime `p ≡ 1 (mod 3)` can be written as `p = a ^ 2 + 3 * b ^ 2` for integers `a, b` that
are uniquely determined up to independent sign changes. -/
theorem exists_unique_up_to_sign_prime_eq_sq_add_three_sq {p : ℕ} (hp : p.Prime)
    (hp3 : p % 3 = 1) :
    ∃ a b : ℤ, (p : ℤ) = a ^ 2 + 3 * b ^ 2 ∧
      ∀ a' b' : ℤ, (p : ℤ) = a' ^ 2 + 3 * b' ^ 2 →
        (a' = a ∨ a' = -a) ∧ (b' = b ∨ b' = -b) := by
  have hexists : ∃ a b : ℤ, (p : ℤ) = a ^ 2 + 3 * b ^ 2 := by
    obtain ⟨A, B, hAB⟩ := exists_four_mul_prime_eq_sq_add_twenty_seven_sq hp hp3
    rcases Int.emod_two_eq_zero_or_one B with hB0 | hB1
    · set D : ℤ := B / 2
      have hBD : B = 2 * D := by omega
      have hA0 : A % 2 = 0 := even_A_of_four_mul_eq_even_B (hBD ▸ hAB)
      set C : ℤ := A / 2
      have hAC : A = 2 * C := by omega
      refine ⟨C, 3 * D, ?_⟩
      rw [hAC, hBD] at hAB
      linarith
    · have hA1 : A % 2 = 1 := odd_pair_of_four_mul_eq_odd_B hAB hB1
      have hmod4 : (A - 9 * B) % 4 = 0 ∨ (A + 9 * B) % 4 = 0 := by omega
      rcases hmod4 with hm | hp4
      · set a : ℤ := (A - 9 * B) / 4
        set b : ℤ := (A + 3 * B) / 4
        have ha4 : 4 * a = A - 9 * B := by omega
        have hb4 : 4 * b = A + 3 * B := by omega
        have h16 : 16 * (a ^ 2 + 3 * b ^ 2) = 4 * (A ^ 2 + 27 * B ^ 2) := calc
          16 * (a ^ 2 + 3 * b ^ 2) = (4 * a) ^ 2 + 3 * (4 * b) ^ 2 := by ring
          _ = (A - 9 * B) ^ 2 + 3 * (A + 3 * B) ^ 2 := by rw [ha4, hb4]
          _ = 4 * (A ^ 2 + 27 * B ^ 2) := by ring
        rw [← hAB] at h16
        exact ⟨a, b, by linarith⟩
      · set a : ℤ := (A + 9 * B) / 4
        set b : ℤ := (A - 3 * B) / 4
        have ha4 : 4 * a = A + 9 * B := by omega
        have hb4 : 4 * b = A - 3 * B := by omega
        have h16 : 16 * (a ^ 2 + 3 * b ^ 2) = 4 * (A ^ 2 + 27 * B ^ 2) := calc
          16 * (a ^ 2 + 3 * b ^ 2) = (4 * a) ^ 2 + 3 * (4 * b) ^ 2 := by ring
          _ = (A + 9 * B) ^ 2 + 3 * (A - 3 * B) ^ 2 := by rw [ha4, hb4]
          _ = 4 * (A ^ 2 + 27 * B ^ 2) := by ring
        rw [← hAB] at h16
        exact ⟨a, b, by linarith⟩
  obtain ⟨a, b, hab⟩ := hexists
  refine ⟨a, b, hab, fun a' b' ha'b' ↦ ?_⟩
  by_cases hb3 : (3 : ℤ) ∣ b
  · obtain ⟨D, rfl⟩ := hb3
    have hCD : (p : ℤ) = a ^ 2 + 27 * D ^ 2 := by linarith
    by_cases hb'3 : (3 : ℤ) ∣ b'
    · obtain ⟨D', rfl⟩ := hb'3
      have hC'D' : (p : ℤ) = a' ^ 2 + 27 * D' ^ 2 := by linarith
      obtain ⟨ha_s, hD_s⟩ := prime_eq_sq_add_twenty_seven_sq_unique_up_to_sign hp hCD hC'D'
      exact ⟨ha_s, by omega⟩
    · exfalso
      obtain ⟨ε', -, B', -, hB'_odd, h4'⟩ :=
        associated_four_mul_of_sq_add_three_sq hp hp3 ha'b' hb'3
      have h4 : 4 * (p : ℤ) = (2 * a) ^ 2 + 27 * (2 * D) ^ 2 := by linear_combination 4 * hCD
      obtain ⟨-, hB_s⟩ := four_mul_prime_eq_sq_add_twenty_seven_sq_unique_up_to_sign hp h4 h4'
      omega
  · by_cases hb'3 : (3 : ℤ) ∣ b'
    · exfalso
      obtain ⟨D', rfl⟩ := hb'3
      have hC'D' : (p : ℤ) = a' ^ 2 + 27 * D' ^ 2 := by linarith
      obtain ⟨ε, -, B, -, hB_odd, h4⟩ :=
        associated_four_mul_of_sq_add_three_sq hp hp3 hab hb3
      have h4' : 4 * (p : ℤ) = (2 * a') ^ 2 + 27 * (2 * D') ^ 2 := by linear_combination 4 * hC'D'
      obtain ⟨-, hB_s⟩ := four_mul_prime_eq_sq_add_twenty_seven_sq_unique_up_to_sign hp h4' h4
      omega
    · obtain ⟨ε, hε, B, hB_eq, hB_odd, h4⟩ :=
        associated_four_mul_of_sq_add_three_sq hp hp3 hab hb3
      obtain ⟨ε', hε', B', hB'_eq, -, h4'⟩ :=
        associated_four_mul_of_sq_add_three_sq hp hp3 ha'b' hb'3
      set A : ℤ := a + 3 * (ε * b)
      set A' : ℤ := a' + 3 * (ε' * b')
      have h4a : 4 * a = A + 9 * B := by dsimp only [A]; linarith
      have h4b : 4 * (ε * b) = A - 3 * B := by dsimp only [A]; linarith
      have h4a' : 4 * a' = A' + 9 * B' := by dsimp only [A']; linarith
      have h4b' : 4 * (ε' * b') = A' - 3 * B' := by dsimp only [A']; linarith
      obtain ⟨hA_s, hB_s⟩ :=
        four_mul_prime_eq_sq_add_twenty_seven_sq_unique_up_to_sign hp h4 h4'
      rcases hA_s with hA_eq | hA_neg <;> rcases hB_s with hB_eq' | hB_neg'
      · have ha_eq : a' = a := by linarith
        have heb_eq : ε' * b' = ε * b := by linarith
        refine ⟨Or.inl ha_eq, ?_⟩
        rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> omega
      · exfalso
        have hdiff : 4 * (a - a') = 18 * B := by linarith
        omega
      · exfalso
        have hsum : 4 * (a + a') = 18 * B := by linarith
        omega
      · have ha_neg : a' = -a := by linarith
        have heb_neg : ε' * b' = -(ε * b) := by linarith
        refine ⟨Or.inr ha_neg, ?_⟩
        rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> omega

/-- **Euler's `p = a ^ 2 + 3 * b ^ 2` criterion for the cubic character of `2`**: for any rational
prime `p ≡ 1 (mod 3)` and any integers `a, b` satisfying `p = a ^ 2 + 3 * b ^ 2`, the congruence
`x ^ 3 ≡ 2 [ZMOD p]` is solvable if and only if `3` divides `b`. -/
theorem euler_cubic_character_two_iff_three_dvd {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1)
    {a b : ℤ} (hab : (p : ℤ) = a ^ 2 + 3 * b ^ 2) :
    (∃ x : ℤ, x ^ 3 ≡ 2 [ZMOD p]) ↔ (3 : ℤ) ∣ b := by
  rw [cubic_congr_two_solvable_iff_eq_sq_add_twenty_seven_sq hp hp3]
  constructor
  · rintro ⟨C, D, hCD⟩
    have hCD3 : (p : ℤ) = C ^ 2 + 3 * (3 * D) ^ 2 := by linarith
    obtain ⟨_, _, -, huniq⟩ := exists_unique_up_to_sign_prime_eq_sq_add_three_sq hp hp3
    obtain ⟨-, hbD⟩ := huniq C (3 * D) hCD3
    obtain ⟨-, hbb⟩ := huniq a b hab
    rcases hbD with h1 | h1 <;> rcases hbb with h2 | h2
    · exact ⟨D, by omega⟩
    · exact ⟨-D, by omega⟩
    · exact ⟨-D, by omega⟩
    · exact ⟨D, by omega⟩
  · rintro ⟨D, rfl⟩
    exact ⟨a, D, by linarith⟩

/-- **Gauss's *Werke VIII* binary quadratic form dichotomy**: for any rational prime
`p ≡ 1 (mod 3)`, `2` is a cubic nonresidue modulo `p` if and only if `p` is representable by the
binary quadratic form `4 * x ^ 2 + 2 * x * y + 7 * y ^ 2` over `ℤ` (mutually exclusive with
`x ^ 2 + 27 * y ^ 2`). -/
theorem gauss_werke_cubic_nonresidue_iff_quad_form {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    ((¬∃ x : ℤ, x ^ 3 ≡ 2 [ZMOD p]) ↔
      ∃ x y : ℤ, (p : ℤ) = 4 * x ^ 2 + 2 * x * y + 7 * y ^ 2) ∧
    ¬((∃ C D : ℤ, (p : ℤ) = C ^ 2 + 27 * D ^ 2) ∧
      (∃ x y : ℤ, (p : ℤ) = 4 * x ^ 2 + 2 * x * y + 7 * y ^ 2)) := by
  have hdisj : ¬((∃ C D : ℤ, (p : ℤ) = C ^ 2 + 27 * D ^ 2) ∧
      (∃ x y : ℤ, (p : ℤ) = 4 * x ^ 2 + 2 * x * y + 7 * y ^ 2)) := by
    rintro ⟨⟨C, D, hCD⟩, ⟨x, y, hxy⟩⟩
    have h4CD : 4 * (p : ℤ) = (2 * C) ^ 2 + 27 * (2 * D) ^ 2 := by linear_combination 4 * hCD
    have h4xy : 4 * (p : ℤ) = (4 * x + y) ^ 2 + 27 * y ^ 2 := by linear_combination 4 * hxy
    obtain ⟨-, hy_s⟩ := four_mul_prime_eq_sq_add_twenty_seven_sq_unique_up_to_sign hp h4CD h4xy
    have hy_even : (2 : ℤ) ∣ y := by
      rcases hy_s with rfl | rfl
      · exact ⟨D, rfl⟩
      · exact ⟨-D, by ring⟩
    obtain ⟨m, rfl⟩ := hy_even
    have hp_ge7 : 7 ≤ p := prime_ge_seven_of_mod_three_eq_one hp hp3
    have hp_odd : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).mpr (by omega)
    have hp_div4 : (p : ℤ) = 4 * (x ^ 2 + x * m + 7 * m ^ 2) := by rw [hxy]; ring
    omega
  refine ⟨⟨fun hnsolv ↦ ?_, fun hqf hsolv ↦
    hdisj ⟨(cubic_congr_two_solvable_iff_eq_sq_add_twenty_seven_sq hp hp3).mp hsolv, hqf⟩⟩, hdisj⟩
  have hnrep : ¬∃ C D : ℤ, (p : ℤ) = C ^ 2 + 27 * D ^ 2 := fun hrep ↦
    hnsolv ((cubic_congr_two_solvable_iff_eq_sq_add_twenty_seven_sq hp hp3).mpr hrep)
  obtain ⟨A, B, hAB⟩ := exists_four_mul_prime_eq_sq_add_twenty_seven_sq hp hp3
  have hB_odd : B % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one B with hB0 | hB1
    · exfalso
      set D : ℤ := B / 2
      have hBD : B = 2 * D := by omega
      have hA0 : A % 2 = 0 := even_A_of_four_mul_eq_even_B (hBD ▸ hAB)
      set C : ℤ := A / 2
      have hAC : A = 2 * C := by omega
      rw [hAC, hBD] at hAB
      exact hnrep ⟨C, D, by linarith⟩
    · exact hB1
  have hA_odd : A % 2 = 1 := odd_pair_of_four_mul_eq_odd_B hAB hB_odd
  have hmod4 : (A - B) % 4 = 0 ∨ (-A - B) % 4 = 0 := by omega
  rcases hmod4 with hm | hp4
  · set x : ℤ := (A - B) / 4
    have hx4 : 4 * x + B = A := by omega
    have h4 : 4 * (4 * x ^ 2 + 2 * x * B + 7 * B ^ 2) = 4 * (p : ℤ) := calc
      4 * (4 * x ^ 2 + 2 * x * B + 7 * B ^ 2) = (4 * x + B) ^ 2 + 27 * B ^ 2 := by ring
      _ = A ^ 2 + 27 * B ^ 2 := by rw [hx4]
      _ = 4 * (p : ℤ) := hAB.symm
    exact ⟨x, B, by linarith⟩
  · set x : ℤ := (-A - B) / 4
    have hx4 : 4 * x + B = -A := by omega
    have h4 : 4 * (4 * x ^ 2 + 2 * x * B + 7 * B ^ 2) = 4 * (p : ℤ) := calc
      4 * (4 * x ^ 2 + 2 * x * B + 7 * B ^ 2) = (4 * x + B) ^ 2 + 27 * B ^ 2 := by ring
      _ = (-A) ^ 2 + 27 * B ^ 2 := by rw [hx4]
      _ = A ^ 2 + 27 * B ^ 2 := by ring
      _ = 4 * (p : ℤ) := hAB.symm
    exact ⟨x, B, by linarith⟩

/-! ### Section 4: Lower Bound `p ≥ 28`, Complete Prime Classification, and Concrete Moduli -/

/-- Whenever `|C| ≥ 1` and `|D| ≥ 1`, `C ^ 2 + 27 * D ^ 2 ≥ 28`. -/
theorem twenty_eight_le_sq_add_twenty_seven_sq {C D : ℤ} (hC : 1 ≤ |C|) (hD : 1 ≤ |D|) :
    28 ≤ C ^ 2 + 27 * D ^ 2 := by
  have hC2 : 1 ≤ C ^ 2 := by nlinarith [sq_abs C]
  have hD2 : 1 ≤ D ^ 2 := by nlinarith [sq_abs D]
  linarith

/-- Any rational prime `p` representable as `p = C ^ 2 + 27 * D ^ 2` satisfies `|C| ≥ 1`,
`|D| ≥ 1`, and `p ≥ 28`. -/
theorem twenty_eight_le_prime_of_eq_sq_add_twenty_seven_sq {p : ℕ} (hp : p.Prime) {C D : ℤ}
    (hCD : (p : ℤ) = C ^ 2 + 27 * D ^ 2) :
    1 ≤ |C| ∧ 1 ≤ |D| ∧ 28 ≤ p := by
  have hp_ge2 : 2 ≤ p := hp.two_le
  have hC0 : C ≠ 0 := by
    rintro rfl
    have h3 : 3 ∣ p := by
      have hz : (3 : ℤ) ∣ (p : ℤ) := ⟨9 * D ^ 2, by linarith⟩
      exact_mod_cast hz
    rcases (Nat.dvd_prime hp).mp h3 with h1 | hp3
    · omega
    · rw [← hp3] at hCD
      rcases eq_or_ne D 0 with rfl | hD
      · norm_num at hCD
      · have h1 : 1 ≤ D ^ 2 := Int.add_one_le_iff.mpr (sq_pos_of_ne_zero hD)
        norm_num at hCD
        linarith
  have hD0 : D ≠ 0 := by
    rintro rfl
    have hp_sq : p = C.natAbs * C.natAbs := by
      have hz : (p : ℤ) = (C.natAbs : ℤ) * (C.natAbs : ℤ) := by
        rw [Int.natAbs_mul_self', ← sq]; linarith
      exact_mod_cast hz
    rcases (Nat.dvd_prime hp).mp ⟨C.natAbs, hp_sq⟩ with h1 | hcp
    · rw [h1] at hp_sq; omega
    · rw [hcp] at hp_sq; nlinarith
  have hC1 : 1 ≤ |C| := Int.add_one_le_iff.mpr (abs_pos.mpr hC0)
  have hD1 : 1 ≤ |D| := Int.add_one_le_iff.mpr (abs_pos.mpr hD0)
  have h28 : 28 ≤ (p : ℤ) := by linarith [twenty_eight_le_sq_add_twenty_seven_sq hC1 hD1]
  exact ⟨hC1, hD1, by omega⟩

/-- For every rational prime `p ≡ 1 (mod 3)` with `p < 28` (`p ∈ {7, 13, 19}`), the cubic
congruence `x ^ 3 ≡ 2 [ZMOD p]` has no integer solution. -/
theorem not_exists_cube_congr_two_of_prime_mod_three_eq_one_lt_twenty_eight {p : ℕ}
    (hp : p.Prime) (hp3 : p % 3 = 1) (hlt : p < 28) :
    ¬∃ x : ℤ, x ^ 3 ≡ 2 [ZMOD p] := by
  rw [cubic_congr_two_solvable_iff_eq_sq_add_twenty_seven_sq hp hp3]
  rintro ⟨C, D, hCD⟩
  have hge := (twenty_eight_le_prime_of_eq_sq_add_twenty_seven_sq hp hCD).2.2
  omega

/-- Complete classification of solvability of `x ^ 3 ≡ 2 [ZMOD p]` across all rational primes `p`:
`x ^ 3 ≡ 2 [ZMOD p]` is solvable if and only if either `p ≢ 1 (mod 3)` (in which case every integer
is a cubic residue modulo `p`) or `p = C ^ 2 + 27 * D ^ 2` for some integers `C, D`. -/
theorem cubic_congr_two_solvable_iff_all_primes {p : ℕ} (hp : p.Prime) :
    (∃ x : ℤ, x ^ 3 ≡ 2 [ZMOD p]) ↔
      p % 3 ≠ 1 ∨ ∃ C D : ℤ, (p : ℤ) = C ^ 2 + 27 * D ^ 2 := by
  rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with h0 | h1 | h2
  · have hp3 : p = 3 := by
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h0) with h1 | h3
      · exact absurd h1 (by decide)
      · exact h3.symm
    subst hp3
    exact ⟨fun _ ↦ Or.inl (by decide), fun _ ↦ ⟨2, by decide⟩⟩
  · simp only [h1, ne_eq, not_true_eq_false, false_or]
    exact cubic_congr_two_solvable_iff_eq_sq_add_twenty_seven_sq hp h1
  · exact ⟨fun _ ↦ Or.inl (by omega),
      fun _ ↦ every_int_is_cubic_residue_of_prime_mod_three_eq_two hp h2 2⟩

/-- Intended-domain positive witness at the smallest split prime `p = 31` where `2` is a cubic
residue: `31` is prime with `31 ≡ 1 (mod 3)`, `31 = 2 ^ 2 + 27 * 1 ^ 2`, and
`4 ^ 3 ≡ 2 [ZMOD 31]`. -/
theorem example_thirty_one_cubic_residue_of_two :
    Nat.Prime 31 ∧ 31 % 3 = 1 ∧ (31 : ℤ) = 2 ^ 2 + 27 * 1 ^ 2 ∧
      (4 : ℤ) ^ 3 ≡ 2 [ZMOD 31] ∧ ∃ x : ℤ, x ^ 3 ≡ 2 [ZMOD 31] := by
  have h4 : (4 : ℤ) ^ 3 ≡ 2 [ZMOD 31] := by decide
  exact ⟨by decide, by decide, by norm_num, h4, ⟨4, h4⟩⟩

end Papers.arxiv_2410_21646

