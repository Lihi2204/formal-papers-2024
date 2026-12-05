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

public import «Papers».arxiv_2411_00649.IrregularPrimes

import Mathlib.RingTheory.Int.Basic

/-!
# Characterization of Special Primes in $z$-Rings

This module formalizes Section 4.7 of Chris Busenhart, *Geometric Aspects to Diophantine Equations
of the Form $x^2 + zxy + y^2 = M$ and $z$-Rings* (`arXiv:2411.00649v1`), under standard Lean axioms.

We establish the divisibility criterion $p \mid 2 - z \lor p \mid 2 + z$ for Type I primes to be
special in $\mathbb{Z}[i_z]$ (`ZRing z`), prove the square-only representability and regularity
criteria on the central interval $(2 - |z|, 2 + |z|)$, deduce non-speciality of proper prime
divisors of $2 \pm z$ for $z \ge 6$, and classify all special primes of `ZRing z` for every
$z \in \mathbb{Z}$ (including the exceptional cases $z \in \{\pm 3, \pm 4\}$).

## Main declarations

- `Papers.«arxiv-2411.00649».star_one_add_omega_mul_omega`,
  `Papers.«arxiv-2411.00649».star_one_sub_omega_mul_neg_omega`: explicit unit-association
  identities for $1 \pm i_z$ and their conjugates.
- `Papers.«arxiv-2411.00649».associated_star_iff_of_mul_star`,
  `Papers.«arxiv-2411.00649».lemma_associate`,
  `Papers.«arxiv-2411.00649».associated_star_of_isSpecialElem_of_mul_star`: divisibility criterion
  $p \mid 2 - z \lor p \mid 2 + z$ for a Type I prime $p$ to be special in `ZRing z`.
- `Papers.«arxiv-2411.00649».lem_represented_M`: square-only representability on
  $(2 - |z|, 2 + |z|)$, absence of Type I primes there, and regularity for $|p| < |z| - 2$.
- `Papers.«arxiv-2411.00649».example_z6_range_not_represented`,
  `Papers.«arxiv-2411.00649».coro_regular_p`: interval non-solvability in $\mathbb{Z}[i_6]$ and
  exclusion of proper prime divisors of $2 \pm z$ for $z \ge 6$.
- `Papers.«arxiv-2411.00649».isSpecialElem_two_add_iff`,
  `Papers.«arxiv-2411.00649».isSpecialElem_two_sub_iff`,
  `Papers.«arxiv-2411.00649».theorem_special_primes`: complete classification of special primes in
  `ZRing z` for all $z \in \mathbb{Z}$ and cardinality bound $\le 2$.
- `Papers.«arxiv-2411.00649».irreducible_of_norm_prime_or_neg`,
  `Papers.«arxiv-2411.00649».prime_of_isIrregularElem_of_mul_star`,
  `Papers.«arxiv-2411.00649».not_isPrimSolution_of_isSpecialElem_sq_dvd`,
  `Papers.«arxiv-2411.00649».not_sq_dvd_two_pm_of_isIrregularElem`: reusable norm-primality and
  primitive-solution obstruction lemmas for Sections 5 and 6.

## Source correspondence

- Section 4.7, display equations (lines 2736–2737): `star_one_add_omega_mul_omega`,
  `star_one_sub_omega_mul_neg_omega`.
- Section 4.7, `\label{lemma_associate}` (line 2753): `associated_star_iff_of_mul_star`,
  `lemma_associate`, `associated_star_of_isSpecialElem_of_mul_star`.
- Section 4.7, `\label{lem_represented_M}` (line 2784), example (line 2950), &
  `\label{coro_regular_p}` (line 2960): `lem_represented_M`, `example_z6_range_not_represented`,
  `coro_regular_p`.
- Section 4.7, `\label{theorem_special_primes}` (line 2741): `isSpecialElem_two_add_iff`,
  `isSpecialElem_two_sub_iff`, `theorem_special_primes`.
-/

public section

namespace Papers.arxiv_2411_00649

open scoped QuadraticAlgebra

/-! ### Reusable norm-irreducibility and irregular-factor primality helpers -/

private theorem prime_neg_int_iff {p : ℤ} : Prime (-p) ↔ Prime p := by
  rw [Int.prime_iff_natAbs_prime, Int.natAbs_neg, ← Int.prime_iff_natAbs_prime]

private theorem abs_le_of_dvd_ne_zero {a b : ℤ} (hd : a ∣ b) (hb : b ≠ 0) : |a| ≤ |b| := by
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
  exact_mod_cast Int.natAbs_le_of_dvd_ne_zero hd hb

/-- Any element $\alpha \in \mathbf{R}_z$ whose norm is prime up to sign is irreducible. -/
theorem irreducible_of_norm_prime_or_neg {z : ℤ} {α : ZRing z}
    (hp : Prime α.norm ∨ Prime (-α.norm)) : Irreducible α := by
  rcases hp with hp1 | hp2
  · exact irreducible_of_prime_norm hp1
  · have hp_nat : Nat.Prime α.norm.natAbs := by
      have := Int.prime_iff_natAbs_prime.mp hp2
      rwa [Int.natAbs_neg] at this
    refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
    · rcases isUnit_zRing_iff.mp hu with h1 | hm1
      · exact hp_nat.ne_one (by simp [h1])
      · exact hp_nat.ne_one (by simp [hm1])
    · have hmul : α.norm.natAbs = a.norm.natAbs * b.norm.natAbs := by
        rw [hab, Nz_lemma_mul, Int.natAbs_mul]
      rcases (Nat.dvd_prime hp_nat).mp ⟨b.norm.natAbs, hmul⟩ with ha1 | hap
      · exact Or.inl (isUnit_zRing_iff.mpr (Int.natAbs_eq_iff.mp ha1))
      · right
        rw [hap] at hmul
        have hb1 : b.norm.natAbs = 1 :=
          Nat.eq_of_mul_eq_mul_left hp_nat.pos (by omega)
        exact isUnit_zRing_iff.mpr (Int.natAbs_eq_iff.mp hb1)

/-- For an irregular prime $p$ and any factorization $(p : \mathbf{R}_z) = \alpha
\overline{\alpha}$, both $\alpha$ and $\overline{\alpha}$ are prime elements of `ZRing z`. -/
theorem prime_of_isIrregularElem_of_mul_star {z p : ℤ} {α : ZRing z}
    (hp : IsIrregularElem z p) (hα : (p : ZRing z) = α * star α) :
    Prime α ∧ Prime (star α) := by
  have hp_prime : Prime p := (isIrregularElem_iff.mp hp).1
  have hnorm : α.norm = p := intCast_eq_mul_star_iff.mp hα
  have hnorm_star : (star α).norm = p := by rw [(Nz_lemma_conj α).2, hnorm]
  exact ⟨theo_prime_type_I hp (irreducible_of_prime_norm (hnorm ▸ hp_prime)) ⟨star α, hα⟩,
    theo_prime_type_I hp (irreducible_of_prime_norm (hnorm_star ▸ hp_prime))
      ⟨α, by rw [hα, mul_comm]⟩⟩

/-! ### Section 4.7: Conjugates of $1 \pm i_z$ and divisibility criterion (`lemma_associate`) -/

/-- Explicit unit-association identity $\overline{1 + i_z} \, i_z = 1 + i_z$ in `ZRing z`. -/
theorem star_one_add_omega_mul_omega (z : ℤ) :
    star (1 + (ω : ZRing z)) * (ω : ZRing z) = 1 + (ω : ZRing z) := by
  ext <;> simp

/-- Explicit unit-association identity $\overline{1 - i_z} \, (-i_z) = 1 - i_z$ in `ZRing z`. -/
theorem star_one_sub_omega_mul_neg_omega (z : ℤ) :
    star (1 - (ω : ZRing z)) * (-(ω : ZRing z)) = 1 - (ω : ZRing z) := by
  ext <;> simp

private theorem not_dvd_re_and_not_dvd_im_of_mul_star {z p : ℤ} {α : ZRing z}
    (hp : Prime p) (hα : (p : ZRing z) = α * star α) :
    ¬(p ∣ α.re) ∧ ¬(p ∣ α.im) := by
  have hnorm : α.norm = p := intCast_eq_mul_star_iff.mp hα
  have hp_nat : Nat.Prime p.natAbs := Int.prime_iff_natAbs_prime.mp hp
  have hnot_dvd_elem : ¬((p : ZRing z) ∣ α) := by
    rintro ⟨γ, rfl⟩
    rw [Nz_lemma_mul, norm_intCast_zRing] at hnorm
    have hnat : p.natAbs = p.natAbs ^ 2 * γ.norm.natAbs := by
      have := congrArg Int.natAbs hnorm.symm
      rwa [Int.natAbs_mul, Int.natAbs_pow] at this
    have hgt : 1 < p.natAbs * γ.norm.natAbs := by
      have hpos : 0 < γ.norm.natAbs := by
        by_contra h0; simp only [not_lt, Nat.le_zero] at h0
        rw [h0, mul_zero] at hnat
        exact hp_nat.ne_zero hnat
      nlinarith [hp_nat.one_lt]
    nlinarith [hp_nat.pos]
  refine ⟨fun hre ↦ hnot_dvd_elem ?_, fun him ↦ hnot_dvd_elem ?_⟩
  · exact lem_trinity_divisability.1 α hp (Or.inr (Or.inl ⟨hre, hnorm ▸ dvd_rfl⟩))
  · exact lem_trinity_divisability.1 α hp (Or.inr (Or.inr ⟨him, hnorm ▸ dvd_rfl⟩))

/-- For an irregular prime $p$ with $(p : \mathbf{R}_z) = \alpha \overline{\alpha}$, $\alpha$ and
$\overline{\alpha}$ are associated in `ZRing z` iff $p \mid 2 - z$ or $p \mid 2 + z$. -/
theorem associated_star_iff_of_mul_star {z p : ℤ} {α : ZRing z}
    (hp : IsIrregularElem z p) (hα : (p : ZRing z) = α * star α) :
    Associated α (star α) ↔ p ∣ 2 - z ∨ p ∣ 2 + z := by
  have : IsDomain (ZRing z) := hp.isDomain
  have hnorm : α.norm = p := intCast_eq_mul_star_iff.mp hα
  have hp_prime : Prime p := (isIrregularElem_iff.mp hp).1
  obtain ⟨hnot_re, hnot_im⟩ := not_dvd_re_and_not_dvd_im_of_mul_star hp_prime hα
  have hsq_re : (α ^ 2).re = α.re ^ 2 - α.im ^ 2 := by
    rw [sq, zRing_mul_re]; ring
  have hsq_im : (α ^ 2).im = 2 * α.re * α.im + z * α.im ^ 2 := by
    rw [sq, zRing_mul_im]; ring
  constructor
  · rintro ⟨u, hu⟩
    let ε : ZRing z := ((u⁻¹ : (ZRing z)ˣ) : ZRing z)
    have hstar_ε : star α * ε = α := by
      dsimp only [ε]
      calc star α * ((u⁻¹ : (ZRing z)ˣ) : ZRing z)
          = (α * (u : ZRing z)) * ((u⁻¹ : (ZRing z)ˣ) : ZRing z) := by rw [hu]
        _ = α * (((u * u⁻¹ : (ZRing z)ˣ) : ZRing z)) := by rw [Units.val_mul, mul_assoc]
        _ = α := by rw [mul_inv_cancel, Units.val_one, mul_one]
    have hp_dvd_sq : (p : ZRing z) ∣ α ^ 2 := by
      refine ⟨ε, ?_⟩
      calc α ^ 2 = α * α := sq α
        _ = α * (star α * ε) := by rw [hstar_ε]
        _ = (α * star α) * ε := (mul_assoc _ _ _).symm
        _ = (p : ZRing z) * ε := by rw [← hα]
    obtain ⟨hdvd_re, hdvd_im⟩ := (lem_trinity_divisability.2.2 p (α ^ 2)).mp hp_dvd_sq
    rw [hsq_re] at hdvd_re
    rw [hsq_im] at hdvd_im
    have hdvd_1 : p ∣ 2 * α.re + z * α.im := by
      have hprod : p ∣ α.im * (2 * α.re + z * α.im) := by
        convert hdvd_im using 1; ring
      exact (hp_prime.dvd_or_dvd hprod).resolve_left hnot_im
    have hdvd_2 : p ∣ z * α.re + 2 * α.im := by
      have hprod : p ∣ α.re * (z * α.re + 2 * α.im) := by
        have heq : α.re * (z * α.re + 2 * α.im) =
            z * (α.re ^ 2 - α.im ^ 2) + (2 * α.re * α.im + z * α.im ^ 2) := by ring
        rw [heq]
        exact dvd_add (dvd_mul_of_dvd_right hdvd_re z) hdvd_im
      exact (hp_prime.dvd_or_dvd hprod).resolve_left hnot_re
    have hdvd_comb : p ∣ α.re * ((2 - z) * (2 + z)) := by
      have heq : α.re * ((2 - z) * (2 + z)) =
          2 * (2 * α.re + z * α.im) - z * (z * α.re + 2 * α.im) := by ring
      rw [heq]
      exact dvd_sub (dvd_mul_of_dvd_right hdvd_1 2) (dvd_mul_of_dvd_right hdvd_2 z)
    have hdvd_diff_sum : p ∣ (2 - z) * (2 + z) :=
      (hp_prime.dvd_or_dvd hdvd_comb).resolve_left hnot_re
    exact hp_prime.dvd_or_dvd hdvd_diff_sum
  · intro hdvd
    have hnorm_eq := zRing_norm_eq α
    rw [hnorm] at hnorm_eq
    have hdvd_sq_coords : p ∣ α.re ^ 2 - α.im ^ 2 ∧ p ∣ 2 * α.re * α.im + z * α.im ^ 2 := by
      rcases hdvd with hd_sub | hd_add
      · have hsum_sq : p ∣ (α.re + α.im) ^ 2 := by
          have heq : (α.re + α.im) ^ 2 = p + (2 - z) * (α.re * α.im) := by
            linear_combination -hnorm_eq
          rw [heq]
          exact dvd_add dvd_rfl (dvd_mul_of_dvd_left hd_sub _)
        have hsum : p ∣ α.re + α.im := hp_prime.dvd_of_dvd_pow hsum_sq
        refine ⟨?_, ?_⟩
        · rw [show α.re ^ 2 - α.im ^ 2 = (α.re + α.im) * (α.re - α.im) by ring]
          exact dvd_mul_of_dvd_left hsum _
        · rw [show 2 * α.re * α.im + z * α.im ^ 2 =
              α.im * (2 * (α.re + α.im) - (2 - z) * α.im) by ring]
          exact dvd_mul_of_dvd_right
            (dvd_sub (dvd_mul_of_dvd_right hsum 2) (dvd_mul_of_dvd_left hd_sub _)) _
      · have hdiff_sq : p ∣ (α.re - α.im) ^ 2 := by
          have heq : (α.re - α.im) ^ 2 = p - (2 + z) * (α.re * α.im) := by
            linear_combination -hnorm_eq
          rw [heq]
          exact dvd_sub dvd_rfl (dvd_mul_of_dvd_left hd_add _)
        have hdiff : p ∣ α.re - α.im := hp_prime.dvd_of_dvd_pow hdiff_sq
        refine ⟨?_, ?_⟩
        · rw [show α.re ^ 2 - α.im ^ 2 = (α.re - α.im) * (α.re + α.im) by ring]
          exact dvd_mul_of_dvd_left hdiff _
        · rw [show 2 * α.re * α.im + z * α.im ^ 2 =
              α.im * (2 * (α.re - α.im) + (2 + z) * α.im) by ring]
          exact dvd_mul_of_dvd_right
            (dvd_add (dvd_mul_of_dvd_right hdiff 2) (dvd_mul_of_dvd_left hd_add _)) _
    have hp_dvd_sq : (p : ZRing z) ∣ α ^ 2 := by
      rw [lem_trinity_divisability.2.2, hsq_re, hsq_im]
      exact hdvd_sq_coords
    obtain ⟨ε, hε⟩ := hp_dvd_sq
    have hε_norm : ε.norm = 1 := by
      have h1 := congrArg QuadraticAlgebra.norm hε
      rw [sq, Nz_lemma_mul, hnorm, Nz_lemma_mul, norm_intCast_zRing] at h1
      have hp2_ne : p ^ 2 ≠ 0 := pow_ne_zero 2 hp_prime.ne_zero
      exact mul_left_cancel₀ hp2_ne (by linarith)
    obtain ⟨u, rfl⟩ := isUnit_zRing_iff.mpr (Or.inl hε_norm)
    have hα_ne : α ≠ 0 :=
      fun h0 ↦ hp_prime.ne_zero (by rw [← hnorm, h0, QuadraticAlgebra.norm_zero])
    have hmul_eq : star α * (u : ZRing z) = α := by
      apply mul_left_cancel₀ hα_ne
      calc α * (star α * (u : ZRing z))
          = (α * star α) * (u : ZRing z) := (mul_assoc _ _ _).symm
        _ = (p : ZRing z) * (u : ZRing z) := by rw [← hα]
        _ = α ^ 2 := hε.symm
        _ = α * α := sq α
    exact Associated.symm ⟨u, hmul_eq⟩

/-- Divisibility characterization of special primes (`\label{lemma_associate}`): a Type I prime $p$
in `ZRing z` is special iff $p \mid 2 - z$ or $p \mid 2 + z$. -/
theorem lemma_associate {z p : ℤ} (hp : IsTypeIElem z p) :
    IsSpecialElem z p ↔ p ∣ 2 - z ∨ p ∣ 2 + z := by
  obtain ⟨hirr, hrep⟩ := isTypeIElem_iff.mp hp
  obtain ⟨α, hα_norm⟩ := isRepresented_iff.mp hrep
  have hα : (p : ZRing z) = α * star α := intCast_eq_mul_star_iff.mpr hα_norm
  refine ⟨fun hspec ↦ ?_, fun hdvd ↦ ?_⟩
  · obtain ⟨_, β, hβ, hassoc⟩ := isSpecialElem_iff.mp hspec
    exact (associated_star_iff_of_mul_star hirr hβ).mp hassoc
  · exact isSpecialElem_iff.mpr ⟨hirr, α, hα, (associated_star_iff_of_mul_star hirr hα).mpr hdvd⟩

/-- For any special prime $p$ and any factorization $(p : \mathbf{R}_z) = \alpha \overline{\alpha}$,
$\alpha$ and $\overline{\alpha}$ are associated in `ZRing z`. -/
theorem associated_star_of_isSpecialElem_of_mul_star {z p : ℤ} {α : ZRing z}
    (hp : IsSpecialElem z p) (hα : (p : ZRing z) = α * star α) :
    Associated α (star α) :=
  (associated_star_iff_of_mul_star (isSpecialElem_iff.mp hp).1 hα).mpr
    ((lemma_associate hp.isTypeIElem).mp hp)

/-! ### Central interval representability and regularity (`lem_represented_M`) -/

private theorem not_isRepresented_neg_interval_of_ge_four {z M : ℤ}
    (hz : 4 ≤ z) (hM_gt : 2 - z < M) (hM_neg : M < 0) :
    ¬IsRepresented z M := by
  have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
  let ε : ℝ := 1 / (2 * (z : ℝ))
  let c : ℝ := 1 - ε
  have hε_pos : 0 < ε := by positivity
  have hc_pos : 0 < c := by
    have : ε ≤ 1 / 8 := by
      dsimp only [ε]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (by exact_mod_cast (by omega : 8 ≤ 2 * z))
    dsimp only [c]; linarith
  have hc_lt_one : c < 1 := by dsimp only [c]; linarith
  have hM_ge : 3 - z ≤ M := by omega
  have hM_real_ge : (3 : ℝ) - (z : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge
  have hM_real_neg : (M : ℝ) < 0 := by exact_mod_cast hM_neg
  let D : ℝ := c ^ 2 * (z : ℝ) ^ 2 - 4 * (c ^ 2 - (M : ℝ))
  have hD_pos : 0 < D := by
    have hc_gt : 1 - 1 / (z : ℝ) < c := by
      have : ε < 1 / (z : ℝ) := by
        dsimp only [ε]; exact div_lt_div_of_pos_left one_pos hz_pos (by linarith)
      dsimp only [c]; linarith
    have hc_sq_gt : (1 - 1 / (z : ℝ)) ^ 2 < c ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos (by
        have : 1 / (z : ℝ) ≤ 1 / 4 :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast hz)
        linarith), abs_of_pos hc_pos]; exact hc_gt)
    have hz2_pos : 0 < (z : ℝ) ^ 2 - 4 := by
      have : (4 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
      nlinarith
    have hstep1 : (1 - 1 / (z : ℝ)) ^ 2 * ((z : ℝ) ^ 2 - 4) + 4 * ((3 : ℝ) - (z : ℝ)) < D := by
      dsimp only [D]; nlinarith
    have hstep2 : ((z : ℝ) - 3) ^ 2 <
        (1 - 1 / (z : ℝ)) ^ 2 * ((z : ℝ) ^ 2 - 4) + 4 * ((3 : ℝ) - (z : ℝ)) := by
      have h1 : (1 - 1 / (z : ℝ)) * (z : ℝ) = (z : ℝ) - 1 := by field_simp
      have h2 : (1 - 1 / (z : ℝ)) ^ 2 * (z : ℝ) ^ 2 = ((z : ℝ) - 1) ^ 2 := by
        rw [← mul_pow, h1]
      have h3 : (1 - 1 / (z : ℝ)) ^ 2 < 1 := by nlinarith
      nlinarith
    nlinarith [sq_nonneg ((z : ℝ) - 3)]
  let d : ℝ := Real.sqrt D
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hD_pos
  have hd_sq : d ^ 2 = D := Real.sq_sqrt hD_pos.le
  have hd_lt_cz : d < c * (z : ℝ) := by
    have hsub : D < (c * (z : ℝ)) ^ 2 := by dsimp only [D]; nlinarith [sq_pos_of_pos hc_pos]
    by_contra hge; push Not at hge
    have : (c * (z : ℝ)) ^ 2 ≤ d ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos (mul_pos hc_pos hz_pos), abs_of_pos hd_pos]; exact hge)
    linarith
  let xp : ℝ := (c * (z : ℝ) + d) / 2
  have hxp_pos : 0 < xp := by dsimp only [xp]; linarith
  have hxp_lt_z : xp < (z : ℝ) := by
    have : c * (z : ℝ) < (z : ℝ) := by nlinarith
    dsimp only [xp]; linarith
  have hxp_eq : xp ^ 2 - (z : ℝ) * c * xp + c ^ 2 = (M : ℝ) := by
    dsimp only [xp]
    calc (((c * (z : ℝ) + d) / 2) ^ 2 - (z : ℝ) * c * ((c * (z : ℝ) + d) / 2) + c ^ 2)
        = (d ^ 2 - (c ^ 2 * (z : ℝ) ^ 2 - 4 * c ^ 2)) / 4 := by ring
      _ = (M : ℝ) := by rw [hd_sq]; dsimp only [D]; ring
  let α₁ : RealZRing z := ⟨c, -xp⟩
  let α₂ : RealZRing z := ⟨xp, -c⟩
  have hα₁L : α₁ ∈ levelSet z M := by
    rw [mem_levelSet_iff, realZRing_norm_eq]; dsimp only [α₁]; linarith
  have hα₂L : α₂ ∈ levelSet z M := by
    rw [mem_levelSet_iff, realZRing_norm_eq]; dsimp only [α₂]; linarith
  have hB := isBranch_branchOf hα₁L
  have hα₁B : α₁ ∈ branchOf z M α₁ := mem_branchOf_self hα₁L
  have hα₂B : α₂ ∈ branchOf z M α₁ := by
    rw [mem_branchOf_iff_re_mul_pos_of_neg (by omega) hM_neg hα₁L hα₂L]
    dsimp only [α₁, α₂]; exact mul_pos hc_pos hxp_pos
  have harea : |(M : ℝ)| ≤ |realOrientedArea α₁ α₂| := by
    rw [realOrientedArea_def]; dsimp only [α₁, α₂]
    have hxp_sq : c ^ 2 - (M : ℝ) ≤ xp ^ 2 := by
      have h1 : (c * (z : ℝ)) ^ 2 - d ^ 2 ≤ (c * (z : ℝ) + d) ^ 2 := by
        nlinarith [mul_pos hc_pos hz_pos]
      have h2 : (c * (z : ℝ)) ^ 2 - d ^ 2 = 4 * (c ^ 2 - (M : ℝ)) := by
        rw [hd_sq]; dsimp only [D]; ring
      dsimp only [xp]; linarith
    have hpos_area : 0 < c * (-c) - (-xp) * xp := by linarith
    rw [abs_of_neg hM_real_neg, abs_of_pos hpos_area]
    linarith
  refine theo_no_solution (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; omega)
    hM_neg.ne hB hα₁B hα₂B ?_ harea
  ext ξ
  simp only [Set.mem_inter_iff, mem_closedBranch_iff, Set.mem_range, Set.mem_empty_iff_false,
    iff_false, not_and]
  rintro ⟨hξB, hprod⟩ ⟨β, rfl⟩
  have hβL : toRealZRing z β ∈ levelSet z M := branchOf_subset_levelSet z M α₁ hξB
  have hre_pos : 0 < (β.re : ℝ) := by
    have := (mem_branchOf_iff_re_mul_pos_of_neg (by omega) hM_neg hα₁L hβL).mp hξB
    dsimp only [α₁] at this
    simp only [re_toRealZRing] at this
    nlinarith
  have him_neg : (β.im : ℝ) < 0 := by
    have := re_mul_im_neg_of_mem_levelSet_neg (by omega) hM_neg hβL
    simp only [re_toRealZRing, im_toRealZRing] at this
    nlinarith
  have ha_ge : 1 ≤ β.re := by
    have : (0 : ℤ) < β.re := by exact_mod_cast hre_pos
    omega
  have hb_ge : 1 ≤ -β.im := by
    have : β.im < (0 : ℤ) := by exact_mod_cast him_neg
    omega
  set u : ℤ := β.re
  set v : ℤ := -β.im
  have huv_int : u ^ 2 - z * u * v + v ^ 2 = M := by
    have hnorm := toRealZRing_mem_levelSet_iff.mp hβL
    rw [zRing_norm_eq] at hnorm
    dsimp only [u, v]; linarith
  have huv_real : (u : ℝ) ^ 2 - (z : ℝ) * (u : ℝ) * (v : ℝ) + (v : ℝ) ^ 2 = (M : ℝ) := by
    exact_mod_cast huv_int
  rw [realOrientedArea_def, realOrientedArea_def] at hprod
  dsimp only [α₁, α₂] at hprod
  simp only [re_toRealZRing, im_toRealZRing] at hprod
  have hprod' : 0 ≤ (xp * (u : ℝ) - c * (v : ℝ)) * (xp * (v : ℝ) - c * (u : ℝ)) := by
    have h1 : c * (β.im : ℝ) - (-xp) * (β.re : ℝ) = xp * (u : ℝ) - c * (v : ℝ) := by
      dsimp only [u, v]; push_cast; ring
    have h2 : xp * (β.im : ℝ) - (-c) * (β.re : ℝ) = -(xp * (v : ℝ) - c * (u : ℝ)) := by
      dsimp only [u, v]; push_cast; ring
    rw [h1, h2] at hprod
    linarith
  have hid : (xp * (u : ℝ) - c * (v : ℝ)) * (xp * (v : ℝ) - c * (u : ℝ)) =
      (M : ℝ) * ((u : ℝ) * (v : ℝ) - c * xp) := by
    have hxp_sum : xp ^ 2 + c ^ 2 = (z : ℝ) * c * xp + (M : ℝ) := by linarith
    have huv_sum : (u : ℝ) ^ 2 + (v : ℝ) ^ 2 = (z : ℝ) * (u : ℝ) * (v : ℝ) + (M : ℝ) := by
      linarith
    calc (xp * (u : ℝ) - c * (v : ℝ)) * (xp * (v : ℝ) - c * (u : ℝ))
        = (xp ^ 2 + c ^ 2) * ((u : ℝ) * (v : ℝ)) - c * xp * ((u : ℝ) ^ 2 + (v : ℝ) ^ 2) := by
          ring
      _ = ((z : ℝ) * c * xp + (M : ℝ)) * ((u : ℝ) * (v : ℝ)) -
            c * xp * ((z : ℝ) * (u : ℝ) * (v : ℝ) + (M : ℝ)) := by rw [hxp_sum, huv_sum]
      _ = (M : ℝ) * ((u : ℝ) * (v : ℝ) - c * xp) := by ring
  rw [hid] at hprod'
  have huv_le_cxp : (u : ℝ) * (v : ℝ) ≤ c * xp := by nlinarith
  have huv_lt_z_real : (u : ℝ) * (v : ℝ) < (z : ℝ) := by nlinarith
  have huv_lt_z : u * v < z := by exact_mod_cast huv_lt_z_real
  have huv_le_zm1 : u * v ≤ z - 1 := by omega
  have hpoly : (2 - z) - (u ^ 2 - z * u * v + v ^ 2) =
      (u ^ 2 - 1) * (v ^ 2 - 1) + (z - 1 - u * v) * (u * v - 1) := by ring
  have hu2 : 0 ≤ u ^ 2 - 1 := by nlinarith
  have hv2 : 0 ≤ v ^ 2 - 1 := by nlinarith
  have hprod_ge : 1 ≤ u * v := by nlinarith
  nlinarith

/-- Central-interval representability and regularity (`\label{lem_represented_M}`):
1. For $2 - |z| < M < 2 + |z|$, $M$ is represented by $x^2 + zxy + y^2$ over $\mathbb{Z}$ iff
   $M = k^2$ for some $k \in \mathbb{N}$.
2. Every prime $p \in \mathbb{Z}$ with $2 - |z| < p < |z| + 2$ is not of Type I in `ZRing z`.
3. Every prime $p \in \mathbb{Z}$ with $|p| < |z| - 2$ is regular in `ZRing z`. -/
theorem lem_represented_M :
    (∀ {z M : ℤ}, 2 - |z| < M → M < 2 + |z| →
      (IsRepresented z M ↔ ∃ k : ℕ, (k : ℤ) ^ 2 = M)) ∧
    (∀ {z p : ℤ}, Prime p → 2 - |z| < p → p < |z| + 2 → ¬IsTypeIElem z p) ∧
    (∀ {z p : ℤ}, Prime p → |p| < |z| - 2 → IsRegularElem z p) := by
  have hpart1_nonneg : ∀ {z M : ℤ}, 0 ≤ z → 2 - z < M → M < 2 + z →
      (IsRepresented z M ↔ ∃ k : ℕ, (k : ℤ) ^ 2 = M) := by
    intro z M hz hlow hhigh
    refine ⟨fun hrep ↦ ?_, fun ⟨k, hk⟩ ↦ isRepresented_iff.mpr ⟨⟨(k : ℤ), 0⟩, ?_⟩⟩
    · rcases lt_trichotomy M 0 with hneg | rfl | hpos
      · exfalso
        exact not_isRepresented_neg_interval_of_ge_four (by omega) hlow hneg hrep
      · exact ⟨0, by simp⟩
      · obtain ⟨β, hβ⟩ := ((coro_pos_sol hz hpos).1).mp hrep
        obtain ⟨hnorm, hre, him⟩ := isPosSolution_iff.mp hβ
        rw [zRing_norm_eq] at hnorm
        rcases eq_or_lt_of_le hre with hre0 | hre_pos
        · refine ⟨β.im.toNat, ?_⟩
          rw [Int.toNat_of_nonneg him, ← hnorm, ← hre0]; ring
        · rcases eq_or_lt_of_le him with him0 | him_pos
          · refine ⟨β.re.toNat, ?_⟩
            rw [Int.toNat_of_nonneg hre, ← hnorm, ← him0]; ring
          · exfalso
            have hprod : 1 ≤ β.re * β.im := by nlinarith
            have hzprod : z ≤ z * β.re * β.im := by nlinarith
            nlinarith
    · rw [zRing_norm_eq]; dsimp only; linarith
  have hpart1 : ∀ {z M : ℤ}, 2 - |z| < M → M < 2 + |z| →
      (IsRepresented z M ↔ ∃ k : ℕ, (k : ℤ) ^ 2 = M) := by
    intro z M hlow hhigh
    rcases le_or_gt 0 z with hz | hz
    · rw [abs_of_nonneg hz] at hlow hhigh
      exact hpart1_nonneg hz hlow hhigh
    · rw [abs_of_neg hz] at hlow hhigh
      rw [← isRepresented_neg_z_iff]
      exact hpart1_nonneg (by omega) hlow hhigh
  have hpart2 : ∀ {z p : ℤ}, Prime p → 2 - |z| < p → p < |z| + 2 → ¬IsTypeIElem z p := by
    intro z p hp hlow hhigh htype1
    obtain ⟨k, hk⟩ := (hpart1 hlow (by linarith)).mp (isTypeIElem_iff.mp htype1).2
    have hp_nat : Nat.Prime p.natAbs := Int.prime_iff_natAbs_prime.mp hp
    have hnat : p.natAbs = k * k := by
      rw [← hk, Int.natAbs_pow, sq, Int.natAbs_natCast]
    rcases (Nat.dvd_prime hp_nat).mp ⟨k, hnat⟩ with rfl | rfl
    · exact hp_nat.ne_one hnat
    · nlinarith [hp_nat.one_lt]
  refine ⟨hpart1, hpart2, fun {z p} hp habs ↦ ?_⟩
  obtain ⟨hlow_abs, hhigh_abs⟩ := abs_lt.mp habs
  by_contra hnot_reg
  have hirr : IsIrregularElem z p :=
    isIrregularElem_iff.mpr ⟨hp, fun hi ↦ hnot_reg (isRegularElem_iff.mpr ⟨hp, hi⟩)⟩
  rcases hirr.isRepresented_or_neg with hrep_p | hrep_mp
  · exact hpart2 (z := z) hp (by linarith) (by linarith) (isTypeIElem_iff.mpr ⟨hirr, hrep_p⟩)
  · exact hpart2 (z := z) (prime_neg_int_iff.mpr hp) (by linarith) (by linarith)
      (isTypeIElem_iff.mpr ⟨isIrregularElem_neg_iff.mpr hirr, hrep_mp⟩)

/-- Interval non-solvability and regularity in $\mathbb{Z}[i_6]$ (Section 4.7 example, line 2950):
every integer $M \notin \{0, 1, 4\}$ with $-4 < M < 8$ is not represented by $x^2 + 6xy + y^2$;
in particular $\pm 3$ are not represented and are regular elements of $\mathbb{Z}[i_6]$. -/
theorem example_z6_range_not_represented :
    (∀ M : ℤ, -4 < M → M < 8 → M ∉ ({0, 1, 4} : Set ℤ) → ¬IsRepresented 6 M) ∧
    ¬IsRepresented 6 3 ∧ ¬IsRepresented 6 (-3) ∧
    IsRegularElem 6 3 ∧ IsRegularElem 6 (-3) := by
  have hrange : ∀ M : ℤ, -4 < M → M < 8 → M ∉ ({0, 1, 4} : Set ℤ) → ¬IsRepresented 6 M := by
    intro M hlow hhigh hnot hrep
    obtain ⟨k, hk⟩ := (lem_represented_M.1 (z := 6) (by simp; omega) (by simp; omega)).mp hrep
    have hk_lt : k < 3 := by nlinarith
    interval_cases k <;> simp_all
  have hp3 : Prime (3 : ℤ) := by rw [Int.prime_iff_natAbs_prime]; decide
  have hpm3 : Prime (-3 : ℤ) := prime_neg_int_iff.mpr hp3
  refine ⟨hrange, hrange 3 (by decide) (by decide) (by decide),
    hrange (-3) (by decide) (by decide) (by decide),
    lem_represented_M.2.2 hp3 (by decide),
    lem_represented_M.2.2 hpm3 (by decide)⟩

/-- Proper prime divisors of $2 \pm z$ are not special for $z \ge 6$ (`\label{coro_regular_p}`). -/
theorem coro_regular_p {z p : ℤ} (hz : 6 ≤ z) (hp : Prime p)
    (hdvd : p ∣ 2 + z ∨ p ∣ 2 - z) (hne : p ∉ ({2 - z, 2 + z} : Set ℤ)) :
    ¬IsSpecialElem z p := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
  obtain ⟨hne_sub, hne_add⟩ := hne
  intro hspec
  have htype1 : IsTypeIElem z p := hspec.isTypeIElem
  by_cases hneg_add : p = -(2 + z)
  · have hpos_prime : Prime (2 + z) := prime_neg_int_iff.mp (hneg_add ▸ hp)
    have hrep_pos : IsRepresented z (2 + z) :=
      isRepresented_iff.mpr ⟨⟨1, 1⟩, by rw [zRing_norm_eq]; dsimp only; ring⟩
    have hirr_pos : IsIrregularElem z (2 + z) :=
      isIrregularElem_iff.mpr ⟨hpos_prime, fun hi ↦
        ((lemma_ir_and_reg_primes hpos_prime).1.mp
          (isRegularElem_iff.mpr ⟨hpos_prime, hi⟩)).1 hrep_pos⟩
    have htype1_neg : IsTypeIElem z (-(2 + z)) := hneg_add ▸ htype1
    have hz3 := (coro_solvability_pm_p hirr_pos).mp
      ⟨isTypeIElem_iff.mpr ⟨hirr_pos, hrep_pos⟩, htype1_neg⟩
    omega
  · by_cases hpos_sub : p = z - 2
    · exact lem_represented_M.2.1 hp
        (by rw [abs_of_nonneg (by omega), hpos_sub]; omega)
        (by rw [abs_of_nonneg (by omega), hpos_sub]; omega) htype1
    · have hp_two_le : 2 * |p| ≤ 2 + z := by
        rcases hdvd with ⟨q, hq⟩ | ⟨q, hq⟩
        · have hq_abs_ge2 : 2 ≤ |q| := by
            have hq_ne0 : q ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hq; omega
            have hq_ne1 : q ≠ 1 := fun h1 ↦ hne_add (by rw [h1, mul_one] at hq; exact hq.symm)
            have hq_nem1 : q ≠ -1 := fun hm1 ↦ hneg_add (by rw [hm1] at hq; omega)
            rcases le_or_gt 0 q with h | h
            · rw [abs_of_nonneg h]; omega
            · rw [abs_of_neg h]; omega
          have hmul_abs : 2 + z = |p| * |q| := by
            have := congrArg abs hq
            rwa [abs_of_nonneg (by omega : 0 ≤ 2 + z), abs_mul] at this
          nlinarith [abs_nonneg p]
        · have hq_abs_ge2 : 2 ≤ |q| := by
            have hq_ne0 : q ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hq; omega
            have hq_ne1 : q ≠ 1 := fun h1 ↦ hne_sub (by rw [h1, mul_one] at hq; exact hq.symm)
            have hq_nem1 : q ≠ -1 := fun hm1 ↦ hpos_sub (by rw [hm1] at hq; omega)
            rcases le_or_gt 0 q with h | h
            · rw [abs_of_nonneg h]; omega
            · rw [abs_of_neg h]; omega
          have hmul_abs : z - 2 = |p| * |q| := by
            have := congrArg abs hq
            rwa [abs_of_neg (by omega : 2 - z < 0), abs_mul, show -(2 - z) = z - 2 by omega] at this
          nlinarith [abs_nonneg p]
      obtain ⟨hp_low, hp_high⟩ := abs_le.mp (show |p| ≤ |p| from le_rfl)
      exact lem_represented_M.2.1 hp
        (by rw [abs_of_nonneg (by omega)]; omega)
        (by rw [abs_of_nonneg (by omega)]; omega) htype1

/-! ### Classification of special primes (`theorem_special_primes`) -/

/-- For every $z \in \mathbb{Z}$, $2 + z$ is a special element of `ZRing z` iff $2 + z$ is prime in
$\mathbb{Z}$. -/
theorem isSpecialElem_two_add_iff (z : ℤ) :
    IsSpecialElem z (2 + z) ↔ Prime (2 + z) := by
  refine ⟨fun h ↦ (isIrregularElem_iff.mp (isSpecialElem_iff.mp h).1).1, fun hp ↦ ?_⟩
  let α : ZRing z := 1 + ω
  have hnorm : α.norm = 2 + z := by
    dsimp only [α]; rw [zRing_norm_eq]; simp; ring
  have hmul : ((2 + z : ℤ) : ZRing z) = α * star α := intCast_eq_mul_star_iff.mpr hnorm
  have hirr : IsIrregularElem z (2 + z) :=
    isIrregularElem_iff.mpr ⟨hp, fun hi ↦
      ((lemma_ir_and_reg_primes hp).1.mp (isRegularElem_iff.mpr ⟨hp, hi⟩)).1
        (isRepresented_iff.mpr ⟨α, hnorm⟩)⟩
  have hassoc : Associated α (star α) :=
    Associated.symm ⟨unitOmega z, by rw [val_unitOmega]; exact star_one_add_omega_mul_omega z⟩
  exact isSpecialElem_iff.mpr ⟨hirr, α, hmul, hassoc⟩

/-- For every $z \in \mathbb{Z}$, $2 - z$ is a special element of `ZRing z` iff $2 - z$ is prime in
$\mathbb{Z}$. -/
theorem isSpecialElem_two_sub_iff (z : ℤ) :
    IsSpecialElem z (2 - z) ↔ Prime (2 - z) := by
  rw [← isSpecialElem_neg_z_iff, show 2 - z = 2 + -z by omega]
  exact isSpecialElem_two_add_iff (-z)

private theorem small_int_prime_of_abs_le_seven {p : ℤ} (hp : Prime p) (hb : |p| ≤ 7) :
    p = -7 ∨ p = -5 ∨ p = -3 ∨ p = -2 ∨ p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
  have hp_nat : Nat.Prime p.natAbs := Int.prime_iff_natAbs_prime.mp hp
  have hnat_le : p.natAbs ≤ 7 := by
    rw [Int.abs_eq_natAbs] at hb; exact_mod_cast hb
  have hcases : p.natAbs = 2 ∨ p.natAbs = 3 ∨ p.natAbs = 5 ∨ p.natAbs = 7 := by
    interval_cases p.natAbs <;> first | (simp; done) | exact absurd hp_nat (by decide)
  rcases hcases with h | h | h | h <;> rcases Int.natAbs_eq_iff.mp h with rfl | rfl <;> simp

private theorem special_primes_nonneg_not_three_four {z p : ℤ}
    (hz0 : 0 ≤ z) (hz34 : z ∉ ({3, 4} : Set ℤ)) :
    IsSpecialElem z p ↔ (p = 2 - z ∨ p = 2 + z) ∧ Prime p := by
  refine ⟨fun hspec ↦ ?_, ?_⟩
  · have hirr : IsIrregularElem z p := (isSpecialElem_iff.mp hspec).1
    have hp : Prime p := (isIrregularElem_iff.mp hirr).1
    have hdvd := (lemma_associate hspec.isTypeIElem).mp hspec
    refine ⟨?_, hp⟩
    by_cases hz6 : 6 ≤ z
    · by_contra hnot
      exact coro_regular_p hz6 hp hdvd.symm (by simpa using hnot) hspec
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz34
      rcases (show z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 5 by omega) with rfl | rfl | rfl | rfl
      · have hb : |p| ≤ 7 := by
          rcases hdvd with hd | hd
          · exact (abs_le_of_dvd_ne_zero hd (by decide)).trans (by decide)
          · exact (abs_le_of_dvd_ne_zero hd (by decide)).trans (by decide)
        rcases small_int_prime_of_abs_le_seven hp hb with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          try { exfalso; rcases hdvd with hd | hd <;> norm_num at hd }
        · exfalso
          exact (ex_non_neg_sol (by decide : |(0 : ℤ)| ≤ 2) (by decide : (-2 : ℤ) < 0)).2
            (isTypeIElem_iff.mp hspec.isTypeIElem).2
        · simp
      · have hb : |p| ≤ 7 := by
          rcases hdvd with hd | hd
          · exact (abs_le_of_dvd_ne_zero hd (by decide)).trans (by decide)
          · exact (abs_le_of_dvd_ne_zero hd (by decide)).trans (by decide)
        rcases small_int_prime_of_abs_le_seven hp hb with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          try { exfalso; rcases hdvd with hd | hd <;> norm_num at hd }
        · exfalso
          exact (ex_non_neg_sol (by decide : |(1 : ℤ)| ≤ 2) (by decide : (-3 : ℤ) < 0)).2
            (isTypeIElem_iff.mp hspec.isTypeIElem).2
        · simp
      · exfalso
        exact example_primes_z123.2.2.2 2 (by simp) p hirr
      · have hb : |p| ≤ 7 := by
          rcases hdvd with hd | hd
          · exact (abs_le_of_dvd_ne_zero hd (by decide)).trans (by decide)
          · exact (abs_le_of_dvd_ne_zero hd (by decide)).trans (by decide)
        rcases small_int_prime_of_abs_le_seven hp hb with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          try { exfalso; rcases hdvd with hd | hd <;> norm_num at hd }
        · exfalso
          have hp7 : Prime (7 : ℤ) := by rw [Int.prime_iff_natAbs_prime]; decide
          have hspec7 : IsSpecialElem 5 7 := (isSpecialElem_two_add_iff 5).mpr hp7
          have hz3 := (coro_solvability_pm_p (isSpecialElem_iff.mp hspec7).1).mp
            ⟨hspec7.isTypeIElem, hspec.isTypeIElem⟩
          omega
        · left; rfl
        · exfalso
          exact lem_represented_M.2.1 hp (by decide) (by decide) hspec.isTypeIElem
        · right; rfl
  · rintro ⟨rfl | rfl, hp⟩
    · exact (isSpecialElem_two_sub_iff z).mpr hp
    · exact (isSpecialElem_two_add_iff z).mpr hp

private theorem special_primes_three {p : ℤ} :
    IsSpecialElem 3 p ↔ p = -5 ∨ p = 5 := by
  have hp5 : Prime (5 : ℤ) := by rw [Int.prime_iff_natAbs_prime]; decide
  have hspec5 : IsSpecialElem 3 5 := (isSpecialElem_two_add_iff 3).mpr hp5
  refine ⟨fun hspec ↦ ?_, ?_⟩
  · have hp : Prime p := (isIrregularElem_iff.mp (isSpecialElem_iff.mp hspec).1).1
    have hdvd := (lemma_associate hspec.isTypeIElem).mp hspec
    have hb : |p| ≤ 7 := by
      rcases hdvd with hd | hd
      · exact (abs_le_of_dvd_ne_zero hd (by decide)).trans (by decide)
      · exact (abs_le_of_dvd_ne_zero hd (by decide)).trans (by decide)
    rcases small_int_prime_of_abs_le_seven hp hb with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      try { exfalso; rcases hdvd with hd | hd <;> norm_num at hd }
    · left; rfl
    · right; rfl
  · rintro (rfl | rfl)
    · have hboth := (coro_solvability_pm_p (isSpecialElem_iff.mp hspec5).1).mpr (Or.inr rfl)
      exact (lemma_associate hboth.2).mpr (Or.inr (by decide))
    · exact hspec5

private theorem special_primes_four {p : ℤ} :
    IsSpecialElem 4 p ↔ p = -2 ∨ p = -3 := by
  have hpm2 : Prime (-2 : ℤ) := by rw [Int.prime_iff_natAbs_prime]; decide
  have hpm3 : Prime (-3 : ℤ) := by rw [Int.prime_iff_natAbs_prime]; decide
  have hspec_m2 : IsSpecialElem 4 (-2) := (isSpecialElem_two_sub_iff 4).mpr hpm2
  have hspec_m3 : IsSpecialElem 4 (-3) := by
    have hrep_m3 : IsRepresented 4 (-3) := isRepresented_iff.mpr ⟨⟨1, -2⟩, by decide⟩
    have hirr_m3 : IsIrregularElem 4 (-3) :=
      isIrregularElem_iff.mpr ⟨hpm3, fun hi ↦
        ((lemma_ir_and_reg_primes hpm3).1.mp (isRegularElem_iff.mpr ⟨hpm3, hi⟩)).1 hrep_m3⟩
    exact (lemma_associate (isTypeIElem_iff.mpr ⟨hirr_m3, hrep_m3⟩)).mpr (Or.inr (by decide))
  refine ⟨fun hspec ↦ ?_, ?_⟩
  · have hirr : IsIrregularElem 4 p := (isSpecialElem_iff.mp hspec).1
    have hp : Prime p := (isIrregularElem_iff.mp hirr).1
    have hdvd := (lemma_associate hspec.isTypeIElem).mp hspec
    have hb : |p| ≤ 7 := by
      rcases hdvd with hd | hd
      · exact (abs_le_of_dvd_ne_zero hd (by decide)).trans (by decide)
      · exact (abs_le_of_dvd_ne_zero hd (by decide)).trans (by decide)
    rcases small_int_prime_of_abs_le_seven hp hb with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      try { exfalso; rcases hdvd with hd | hd <;> norm_num at hd }
    · right; rfl
    · left; rfl
    · exfalso
      have hz3 := (coro_solvability_pm_p hirr).mp ⟨hspec.isTypeIElem, hspec_m2.isTypeIElem⟩
      omega
    · exfalso
      have hz3 := (coro_solvability_pm_p hirr).mp ⟨hspec.isTypeIElem, hspec_m3.isTypeIElem⟩
      omega
  · rintro (rfl | rfl)
    · exact hspec_m2
    · exact hspec_m3

/-- Complete classification of special primes in `ZRing z` (`\label{theorem_special_primes}`):
- For $z \notin \{-4, -3, 3, 4\}$, $p$ is special in `ZRing z` iff $p \in \{2 - z, 2 + z\}$ and
  $p$ is prime in $\mathbb{Z}$.
- For $z \in \{-3, 3\}$, the special elements of `ZRing z` are precisely $-5$ and $5$.
- For $z \in \{-4, 4\}$, the special elements of `ZRing z` are precisely $-2$ and $-3$.
- In every $z$-ring, there are at most two special elements. -/
theorem theorem_special_primes (z : ℤ) :
    (z ∉ ({-4, -3, 3, 4} : Set ℤ) →
      ∀ p : ℤ, IsSpecialElem z p ↔ (p = 2 - z ∨ p = 2 + z) ∧ Prime p) ∧
    (z ∈ ({-3, 3} : Set ℤ) → ∀ p : ℤ, IsSpecialElem z p ↔ p = -5 ∨ p = 5) ∧
    (z ∈ ({-4, 4} : Set ℤ) → ∀ p : ℤ, IsSpecialElem z p ↔ p = -2 ∨ p = -3) ∧
    {p : ℤ | IsSpecialElem z p}.ncard ≤ 2 := by
  have hnot34 : z ∉ ({-4, -3, 3, 4} : Set ℤ) →
      ∀ p : ℤ, IsSpecialElem z p ↔ (p = 2 - z ∨ p = 2 + z) ∧ Prime p := by
    intro hz p
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
    rcases le_or_gt 0 z with hz0 | hz0
    · exact special_primes_nonneg_not_three_four hz0 (by simp; omega)
    · rw [← isSpecialElem_neg_z_iff]
      rw [special_primes_nonneg_not_three_four (by omega) (by simp; omega)]
      have hor : (p = 2 - -z ∨ p = 2 + -z) ↔ (p = 2 - z ∨ p = 2 + z) := by omega
      rw [hor]
  have h3 : z ∈ ({-3, 3} : Set ℤ) → ∀ p : ℤ, IsSpecialElem z p ↔ p = -5 ∨ p = 5 := by
    rintro (rfl | rfl) p
    · rw [← isSpecialElem_neg_z_iff]; exact special_primes_three
    · exact special_primes_three
  have h4 : z ∈ ({-4, 4} : Set ℤ) → ∀ p : ℤ, IsSpecialElem z p ↔ p = -2 ∨ p = -3 := by
    rintro (rfl | rfl) p
    · rw [← isSpecialElem_neg_z_iff]; exact special_primes_four
    · exact special_primes_four
  refine ⟨hnot34, h3, h4, ?_⟩
  have hcard_two : ∀ a b : ℤ, ({a, b} : Set ℤ).ncard ≤ 2 := fun a b ↦ by
    by_cases hab : a = b
    · subst hab; simp
    · rw [Set.ncard_pair hab]
  by_cases hz3 : z ∈ ({-3, 3} : Set ℤ)
  · have hsub : {p : ℤ | IsSpecialElem z p} ⊆ {-5, 5} := fun p hp ↦ (h3 hz3 p).mp hp
    exact (Set.ncard_le_ncard hsub (by simp)).trans (hcard_two (-5) 5)
  · by_cases hz4 : z ∈ ({-4, 4} : Set ℤ)
    · have hsub : {p : ℤ | IsSpecialElem z p} ⊆ {-2, -3} := fun p hp ↦ (h4 hz4 p).mp hp
      exact (Set.ncard_le_ncard hsub (by simp)).trans (hcard_two (-2) (-3))
    · have hz_out : z ∉ ({-4, -3, 3, 4} : Set ℤ) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz3 hz4 ⊢; omega
      have hsub : {p : ℤ | IsSpecialElem z p} ⊆ {2 - z, 2 + z} :=
        fun p hp ↦ ((hnot34 hz_out p).mp hp).1
      exact (Set.ncard_le_ncard hsub (by simp)).trans (hcard_two (2 - z) (2 + z))

/-! ### Reusable special-square and square-divisibility obstructions -/

/-- If a special prime $q$ satisfies $q^2 \mid M$, then $x^2 + zxy + y^2 = M$ admits no primitive
solution in `ZRing z`. -/
theorem not_isPrimSolution_of_isSpecialElem_sq_dvd {z q M : ℤ} {γ : ZRing z}
    (hq : IsSpecialElem z q) (hdvd : q ^ 2 ∣ M) :
    ¬IsPrimSolution z M γ := by
  intro hprim
  obtain ⟨hnorm, hcop⟩ := isPrimSolution_iff.mp hprim
  obtain ⟨hq_irr, β, hβ, u, hu⟩ := isSpecialElem_iff.mp hq
  have : IsDomain (ZRing z) := hq_irr.isDomain
  obtain ⟨hpβ, _⟩ := prime_of_isIrregularElem_of_mul_star hq_irr hβ
  obtain ⟨t, ht⟩ := hdvd
  have hprod_eq : γ * star γ = ((u : ZRing z) ^ 2 * (t : ZRing z)) * β ^ 4 := by
    calc γ * star γ = (M : ZRing z) := (intCast_eq_mul_star_iff.mpr hnorm).symm
      _ = (q : ZRing z) ^ 2 * (t : ZRing z) := by rw [ht]; push_cast; ring
      _ = (β * (β * (u : ZRing z))) ^ 2 * (t : ZRing z) := by rw [hβ, ← hu]
      _ = ((u : ZRing z) ^ 2 * (t : ZRing z)) * β ^ 4 := by ring
  have hβ_ne : β ≠ 0 := hpβ.ne_zero
  have hβ2_dvd : β ^ 2 ∣ γ ∨ β ^ 2 ∣ star γ := by
    by_cases h1 : β ^ 2 ∣ γ
    · exact Or.inl h1
    · right
      by_cases h0 : β ∣ γ
      · obtain ⟨γ₁, rfl⟩ := h0
        have hnot1 : ¬(β ∣ γ₁) := fun ⟨γ₂, hγ₂⟩ ↦ h1 ⟨γ₂, by rw [hγ₂]; ring⟩
        have hc1 : γ₁ * star (β * γ₁) = ((u : ZRing z) ^ 2 * (t : ZRing z)) * β ^ 3 := by
          apply mul_left_cancel₀ hβ_ne
          linear_combination hprod_eq
        have hd3 : β ^ 3 ∣ γ₁ * star (β * γ₁) := ⟨_, hc1.trans (mul_comm _ _)⟩
        obtain ⟨w₁, hw₁⟩ := hd3
        have h_step1 : β ∣ star (β * γ₁) :=
          (hpβ.dvd_or_dvd ⟨β ^ 2 * w₁, by linear_combination hw₁⟩).resolve_left hnot1
        obtain ⟨s₁, hs₁⟩ := h_step1
        have hw₁' : γ₁ * s₁ = β ^ 2 * w₁ := by
          apply mul_left_cancel₀ hβ_ne
          calc β * (γ₁ * s₁) = γ₁ * (β * s₁) := by ring
            _ = γ₁ * star (β * γ₁) := by rw [← hs₁]
            _ = β ^ 3 * w₁ := hw₁
            _ = β * (β ^ 2 * w₁) := by ring
        have h_step2 : β ∣ s₁ :=
          (hpβ.dvd_or_dvd ⟨β * w₁, by linear_combination hw₁'⟩).resolve_left hnot1
        obtain ⟨s₂, hs₂⟩ := h_step2
        exact ⟨s₂, by rw [hs₁, hs₂]; ring⟩
      · obtain ⟨w, hw⟩ := (⟨(u : ZRing z) ^ 2 * (t : ZRing z) * β ^ 2,
          by linear_combination hprod_eq⟩ : β ^ 2 ∣ γ * star γ)
        have h_step1 : β ∣ star γ :=
          (hpβ.dvd_or_dvd ⟨β * w, by linear_combination hw⟩).resolve_left h0
        obtain ⟨s₁, hs₁⟩ := h_step1
        have hw' : γ * s₁ = β * w := by
          apply mul_left_cancel₀ hβ_ne
          calc β * (γ * s₁) = γ * (β * s₁) := by ring
            _ = γ * star γ := by rw [← hs₁]
            _ = β ^ 2 * w := hw
            _ = β * (β * w) := by ring
        have h_step2 : β ∣ s₁ :=
          (hpβ.dvd_or_dvd ⟨w, hw'⟩).resolve_left h0
        obtain ⟨s₂, hs₂⟩ := h_step2
        exact ⟨s₂, by rw [hs₁, hs₂]; ring⟩
  have hq_dvd_γ : (q : ZRing z) ∣ γ := by
    rcases hβ2_dvd with ⟨ξ, hξ⟩ | ⟨ξ, hξ⟩
    · refine ⟨((u⁻¹ : (ZRing z)ˣ) : ZRing z) * ξ, ?_⟩
      rw [hβ, ← hu, hξ]
      calc β ^ 2 * ξ
          = β * (β * (((u * u⁻¹ : (ZRing z)ˣ) : ZRing z))) * ξ := by
            rw [mul_inv_cancel, Units.val_one, mul_one]; ring
        _ = (β * (β * (u : ZRing z))) * (((u⁻¹ : (ZRing z)ˣ) : ZRing z) * ξ) := by
            rw [Units.val_mul]; ring
    · have hγ_eq : γ = (star β) ^ 2 * star ξ := by
        calc γ = star (star γ) := (star_star γ).symm
          _ = star (β ^ 2 * ξ) := by rw [hξ]
          _ = (star β) ^ 2 * star ξ := by rw [star_mul', star_pow]
      refine ⟨(u : ZRing z) * star ξ, ?_⟩
      calc γ = (star β) ^ 2 * star ξ := hγ_eq
        _ = (β * (u : ZRing z)) ^ 2 * star ξ := by rw [← hu]
        _ = (β * star β) * ((u : ZRing z) * star ξ) := by rw [← hu]; ring
        _ = (q : ZRing z) * ((u : ZRing z) * star ξ) := by rw [← hβ]
  obtain ⟨hq_re, hq_im⟩ := (lem_trinity_divisability.2.2 q γ).mp hq_dvd_γ
  exact (isIrregularElem_iff.mp hq_irr).1.not_isUnit (hcop.isUnit_of_dvd' hq_re hq_im)

/-- No irregular prime $p$ in `ZRing z` satisfies $p^2 \mid 2 + z$ or $p^2 \mid 2 - z$. -/
theorem not_sq_dvd_two_pm_of_isIrregularElem {z p : ℤ} (hp : IsIrregularElem z p) :
    ¬(p ^ 2 ∣ 2 + z) ∧ ¬(p ^ 2 ∣ 2 - z) := by
  obtain ⟨hp_prime, hp_not_irr⟩ := isIrregularElem_iff.mp hp
  have hp_nat : Nat.Prime p.natAbs := Int.prime_iff_natAbs_prime.mp hp_prime
  have hp_ge2 : 2 ≤ |p| := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast hp_nat.two_le
  have haux : ∀ {w : ℤ}, |w| = |z| → ¬(p ^ 2 ∣ 2 + w) := by
    intro w hw hdvd
    by_cases hz2 : |z| = 2
    · have hz_pm2 : z = -2 ∨ z = 2 := by
        rcases le_or_gt 0 z with h | h
        · rw [abs_of_nonneg h] at hz2; exact Or.inr hz2
        · rw [abs_of_neg h] at hz2; exact Or.inl (by omega)
      exact example_primes_z123.2.2.2 z (by simpa using hz_pm2) p hp
    · have hw_zero : 2 + w ≠ 0 := by
        rintro h0
        have hw_eq : w = -2 := by omega
        rw [hw_eq] at hw
        exact hz2 hw.symm
      have hle : |p| ^ 2 ≤ |2 + w| := by
        have h1 := abs_le_of_dvd_ne_zero hdvd hw_zero
        rwa [abs_pow] at h1
      have habs_w : |2 + w| ≤ |z| + 2 := by
        calc |2 + w| ≤ |(2 : ℤ)| + |w| := abs_add_le 2 w
          _ = |z| + 2 := by rw [hw, show |(2 : ℤ)| = 2 by decide, add_comm]
      by_cases hz6 : 6 ≤ |z|
      · have hp_lt : |p| < |z| - 2 := by nlinarith
        have hreg := lem_represented_M.2.2 hp_prime hp_lt
        exact hp_not_irr (isRegularElem_iff.mp hreg).2
      · push Not at hz6
        have hw_abs : |w| < 6 := by omega
        have hw_ne2 : |w| ≠ 2 := by omega
        obtain ⟨hw_l, hw_h⟩ := abs_lt.mp hw_abs
        have hp2_ge4 : 4 ≤ p ^ 2 := by
          have : 4 ≤ |p| ^ 2 := by nlinarith
          rwa [sq_abs] at this
        have hp2_ne : p ^ 2 ≠ 5 ∧ p ^ 2 ≠ 6 ∧ p ^ 2 ≠ 7 := by
          by_cases h2 : |p| ≤ 2
          · have hp_abs2 : |p| = 2 := by omega
            have hp2_eq4 : p ^ 2 = 4 := by rw [← sq_abs, hp_abs2]; norm_num
            omega
          · push Not at h2
            have hp2_ge9 : 9 ≤ p ^ 2 := by
              have : 9 ≤ |p| ^ 2 := by nlinarith
              rwa [sq_abs] at this
            omega
        obtain ⟨k, hk⟩ := hdvd
        have hk_ne0 : k ≠ 0 := fun h0 ↦ hw_zero (by rw [hk, h0, mul_zero])
        interval_cases w <;>
          try { exact hw_ne2 (by decide) } <;>
          { rcases lt_or_gt_of_ne hk_ne0 with hk_neg | hk_pos
            · nlinarith
            · rcases eq_or_lt_of_le (show 1 ≤ k by omega) with rfl | hk2
              · rw [mul_one] at hk; omega
              · nlinarith }
  exact ⟨haux rfl, haux (abs_neg z)⟩

end Papers.arxiv_2411_00649
