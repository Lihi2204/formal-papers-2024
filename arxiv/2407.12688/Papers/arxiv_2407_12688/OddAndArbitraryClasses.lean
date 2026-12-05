module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sartaj Ul Hasan, Ramandeep Kaur, "Some new
   classes of permutation polynomials and their compositional inverses", arXiv:2407.12688,
   https://arxiv.org/abs/2407.12688, DOI: https://doi.org/10.1016/j.ffa.2025.102685. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_12688.CubicClasses

/-!
# Odd- and Arbitrary-Characteristic Permutation Polynomial Classes $f_2, \dots, f_6$

This module formalizes Section 3 (Theorems 3.5–3.9) of Sartaj Ul Hasan and Ramandeep Kaur,
*Some new classes of permutation polynomials and their compositional inverses*
(`arXiv:2407.12688`, `main.tex`):

1. **Square roots of $-3$ in $\mathbb{F}_{q^3}$ (`exists_sq_eq_neg_three_of_mod_three_eq_one`,
   `not_isSquare_neg_three_of_mod_three_eq_two`)**: in `GaloisField p (3 * m)` ($q = p^m$, $0 < m$),
   $-3$ is a square when $q \equiv 1 \pmod 3$, and is not a square when $p$ is odd and
   $q \equiv 2 \pmod 3$.
2. **Odd-characteristic classes $f_2, f_3, f_4$**: complete permutation characterizations in all
   three residue classes $q \bmod 3 \in \{0, 1, 2\}$, obtained by factoring both Wu–Yuan
   determinants through the quadratic form
   $Q(x, y) = x^2 y^2 - x y^2 - x y + y^2 - y + 1$ satisfying
   $4 Q(x, y) = (2 x y - y - 1)^2 + 3 (y - 1)^2$.
3. **Counterexample and repair for $f_4$ in characteristic $3$
   (`exists_counterexample_permPolyF4_mod_three_eq_zero`,
   `isPermutation_permPolyF4_iff_of_mod_three_eq_zero`)**: the verbatim statement of Theorem 3.7(1)
   omits the second excluded equation $X^{q+1} + X^q + 1 = 0$; we exhibit an explicit root of
   $X^3 - X^2 - X - 1$ in $\mu_{13} \subseteq \mathbb{F}_{3^3}$ with $s = 3$ where
   $a^4 + a + 1 \neq 0$ and $\gcd(3, 2) = 1$, yet $f_4$ fails to permute $\mathbb{F}_{3^3}$, and
   establish the repaired equivalence including both excluded equations.
4. **Arbitrary-characteristic classes $f_5, f_6$ (`isPermutation_permPolyF5_iff`,
   `isPermutation_permPolyF6_iff`)**: complete permutation characterizations over `GaloisField p
   (3 * m)` for every prime $p$.
5. **Intended-domain non-vacuity witnesses**: explicit existence of valid permutation parameters
   ($s > 1$, $a \in \mu_{q^2 + q + 1} \setminus \{1\}$) for $f_2, f_3, f_4$ in all three residue
   classes $q \bmod 3 \in \{0, 1, 2\}$ and for $f_5, f_6$ in both even and odd characteristic.

## Main declarations

* `Papers.arxiv_2407_12688.exists_sq_eq_neg_three_of_mod_three_eq_one`,
  `Papers.arxiv_2407_12688.not_isSquare_neg_three_of_mod_three_eq_two`.
* `Papers.arxiv_2407_12688.isPermutation_permPolyF2_iff_of_mod_three_eq_zero`,
  `Papers.arxiv_2407_12688.isPermutation_permPolyF2_iff_of_sq_eq_neg_three`,
  `Papers.arxiv_2407_12688.isPermutation_permPolyF2_iff_of_mod_three_eq_one`,
  `Papers.arxiv_2407_12688.isPermutation_permPolyF2_iff_of_mod_three_eq_two`.
* `Papers.arxiv_2407_12688.isPermutation_permPolyF3_iff_of_mod_three_eq_zero`,
  `Papers.arxiv_2407_12688.isPermutation_permPolyF3_iff_of_sq_eq_neg_three`,
  `Papers.arxiv_2407_12688.isPermutation_permPolyF3_iff_of_mod_three_eq_one`,
  `Papers.arxiv_2407_12688.isPermutation_permPolyF3_iff_of_mod_three_eq_two`.
* `Papers.arxiv_2407_12688.isPermutation_permPolyF4_iff_of_mod_three_eq_zero`,
  `Papers.arxiv_2407_12688.exists_counterexample_permPolyF4_mod_three_eq_zero`,
  `Papers.arxiv_2407_12688.isPermutation_permPolyF4_iff_of_sq_eq_neg_three`,
  `Papers.arxiv_2407_12688.isPermutation_permPolyF4_iff_of_mod_three_eq_one`,
  `Papers.arxiv_2407_12688.isPermutation_permPolyF4_iff_of_mod_three_eq_two`.
* `Papers.arxiv_2407_12688.isPermutation_permPolyF5_iff`,
  `Papers.arxiv_2407_12688.isPermutation_permPolyF6_iff`.

## Source correspondence

* `main.tex`:
  * Theorem 3.5: `isPermutation_permPolyF2_iff_of_mod_three_eq_zero`,
    `isPermutation_permPolyF2_iff_of_sq_eq_neg_three`,
    `isPermutation_permPolyF2_iff_of_mod_three_eq_one`,
    `isPermutation_permPolyF2_iff_of_mod_three_eq_two`.
  * Theorem 3.6: `isPermutation_permPolyF3_iff_of_mod_three_eq_zero`,
    `isPermutation_permPolyF3_iff_of_sq_eq_neg_three`,
    `isPermutation_permPolyF3_iff_of_mod_three_eq_one`,
    `isPermutation_permPolyF3_iff_of_mod_three_eq_two`.
  * Theorem 3.7: `exists_counterexample_permPolyF4_mod_three_eq_zero`,
    `isPermutation_permPolyF4_iff_of_mod_three_eq_zero` (repaired part (1)),
    `isPermutation_permPolyF4_iff_of_sq_eq_neg_three`,
    `isPermutation_permPolyF4_iff_of_mod_three_eq_one`,
    `isPermutation_permPolyF4_iff_of_mod_three_eq_two`.
  * Theorem 3.8: `isPermutation_permPolyF5_iff`.
  * Theorem 3.9: `isPermutation_permPolyF6_iff`.

## Formalization Notes

* In `main.tex` (`\label{T34}`, line 511), part (1) of Theorem 3.7
  lists only the excluded equation $X^{q+1} + X + 1 = 0$ and omits $X^{q+1} + X^q + 1 = 0$ (which
  corresponds to $\det D_1 = 0$ for $f_4$ in characteristic $3$). A root of $X^3 - X^2 - X - 1$ in
  $\mu_{13} \subseteq \mathbb{F}_{3^3}$ with $s = 3$ refutes the verbatim sufficiency direction
  (`exists_counterexample_permPolyF4_mod_three_eq_zero`); the repaired equivalence is proved in
  `isPermutation_permPolyF4_iff_of_mod_three_eq_zero`.
-/

public section

namespace Papers.arxiv_2407_12688

open Polynomial

/-! ### 1. Square Roots of $-3$ in $\mathbb{F}_{q^3}$ and the Shared Quadratic Form -/

section NegThreeAndQuadForm

private lemma cast_two_ne_zero_galoisField {p m : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (2 : GaloisField p (3 * m)) ≠ 0 := by
  intro h
  have hcast : ((2 : ℕ) : GaloisField p (3 * m)) = 0 := by simpa using h
  rw [CharP.cast_eq_zero_iff (GaloisField p (3 * m)) p 2] at hcast
  have hp : p.Prime := Fact.out
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hcast)

private lemma cast_three_eq_zero_of_mod_three_eq_zero {p m : ℕ} [Fact p.Prime]
    (hq : (p ^ m) % 3 = 0) :
    (3 : GaloisField p (3 * m)) = 0 := by
  have hdvd : 3 ∣ p ^ m := Nat.dvd_of_mod_eq_zero hq
  have hdvd_p : 3 ∣ p := Nat.prime_three.dvd_of_dvd_pow hdvd
  have hp3 : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three Fact.out).mp hdvd_p).symm
  have hcast : ((3 : ℕ) : GaloisField p (3 * m)) = 0 :=
    (CharP.cast_eq_zero_iff (GaloisField p (3 * m)) p 3).mpr (by rw [hp3])
  simpa using hcast

private lemma cast_three_ne_zero_of_mod_three_eq_two {p m : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hq : (p ^ m) % 3 = 2) :
    (3 : GaloisField p (3 * m)) ≠ 0 := by
  intro h
  have hcast : ((3 : ℕ) : GaloisField p (3 * m)) = 0 := by simpa using h
  rw [CharP.cast_eq_zero_iff (GaloisField p (3 * m)) p 3] at hcast
  have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).mp hcast
  have h3dvd : 3 ∣ p ^ m := by
    rw [hp3]
    exact dvd_pow_self 3 hm.ne'
  omega

/-- For any prime $p$ and $0 < m$ with $p^m \equiv 1 \pmod 3$, $-3$ admits a square root in
`GaloisField p (3 * m)`. -/
theorem exists_sq_eq_neg_three_of_mod_three_eq_one {p m : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hq : (p ^ m) % 3 = 1) :
    ∃ α : GaloisField p (3 * m), α ^ 2 = -3 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (GaloisField p (3 * m))ˣ)
  have hord : orderOf g = (p ^ m) ^ 3 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units,
      GaloisField.card p (3 * m) (by positivity), mul_comm 3 m, pow_mul]
  have hmod : ((p ^ m) ^ 3) % 3 = 1 := by
    rw [Nat.pow_mod, hq]
  have hq2 : 2 ≤ p ^ m := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    exact le_trans (by simpa using hp2) (Nat.pow_le_pow_right (by omega) hm)
  have hq3 : 8 ≤ (p ^ m) ^ 3 :=
    calc (8 : ℕ) = 2 ^ 3 := by decide
      _ ≤ (p ^ m) ^ 3 := Nat.pow_le_pow_left hq2 3
  have hdvd : 3 ∣ (p ^ m) ^ 3 - 1 := by omega
  obtain ⟨k, hk⟩ := hdvd
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    rw [hk_eq, mul_zero] at hk
    omega
  let u : (GaloisField p (3 * m))ˣ := g ^ k
  have hu3 : (u : GaloisField p (3 * m)) ^ 3 = 1 := by
    have hgu : u ^ 3 = 1 := by
      dsimp only [u]
      rw [← pow_mul, mul_comm k 3, ← hk, ← hord, pow_orderOf_eq_one]
    rw [← Units.val_pow_eq_pow_val, hgu, Units.val_one]
  have hu1 : (u : GaloisField p (3 * m)) ≠ 1 := by
    intro h
    have hu_eq : u = 1 := Units.ext h
    have hdvd_k : orderOf g ∣ k := orderOf_dvd_of_pow_eq_one hu_eq
    rw [hord, hk] at hdvd_k
    have hle : 3 * k ≤ k := Nat.le_of_dvd hk_pos hdvd_k
    omega
  have hpoly : ((u : GaloisField p (3 * m)) - 1) *
      ((u : GaloisField p (3 * m)) ^ 2 + (u : GaloisField p (3 * m)) + 1) = 0 := by
    linear_combination hu3
  have hζ : (u : GaloisField p (3 * m)) ^ 2 + (u : GaloisField p (3 * m)) + 1 = 0 :=
    (mul_eq_zero.mp hpoly).resolve_left (sub_ne_zero.mpr hu1)
  refine ⟨2 * (u : GaloisField p (3 * m)) + 1, ?_⟩
  linear_combination 4 * hζ

/-- For an odd prime $p$ and $0 < m$ with $p^m \equiv 2 \pmod 3$, $-3$ is not a square in
`GaloisField p (3 * m)`. -/
theorem not_isSquare_neg_three_of_mod_three_eq_two {p m : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hm : 0 < m) (hq : (p ^ m) % 3 = 2) :
    ¬ IsSquare (-3 : GaloisField p (3 * m)) := by
  rintro ⟨α, hα⟩
  have hα2 : α ^ 2 = -3 := by
    rw [sq]
    exact hα.symm
  have h2 : (2 : GaloisField p (3 * m)) ≠ 0 := cast_two_ne_zero_galoisField hp2
  have h3 : (3 : GaloisField p (3 * m)) ≠ 0 := cast_three_ne_zero_of_mod_three_eq_two hm hq
  let ζ : GaloisField p (3 * m) := (α - 1) / 2
  have hζ_quad : ζ ^ 2 + ζ + 1 = 0 := by
    have hmul : (4 : GaloisField p (3 * m)) * (ζ ^ 2 + ζ + 1) = α ^ 2 + 3 := by
      dsimp only [ζ]
      field_simp [h2]
      ring
    have h4 : (4 : GaloisField p (3 * m)) ≠ 0 := by
      rw [show (4 : GaloisField p (3 * m)) = 2 * 2 by ring]
      exact mul_ne_zero h2 h2
    have hzero : (4 : GaloisField p (3 * m)) * (ζ ^ 2 + ζ + 1) = 0 := by
      rw [hmul, hα2]
      ring
    exact (mul_eq_zero.mp hzero).resolve_left h4
  have hζ3 : ζ ^ 3 = 1 := by
    linear_combination (ζ - 1) * hζ_quad
  have hζ0 : ζ ≠ 0 := by
    intro h0
    rw [h0] at hζ_quad
    norm_num at hζ_quad
  have hζ1 : ζ ≠ 1 := by
    intro h1
    rw [h1] at hζ_quad
    apply h3
    linear_combination hζ_quad
  let u : (GaloisField p (3 * m))ˣ := Units.mk0 ζ hζ0
  have hu3 : u ^ 3 = 1 := Units.ext (by simpa [u] using hζ3)
  have hu1 : u ≠ 1 := fun h ↦ hζ1 (by simpa [u] using congrArg Units.val h)
  have hord_dvd : orderOf u ∣ 3 := orderOf_dvd_of_pow_eq_one hu3
  have hord_ne1 : orderOf u ≠ 1 := fun h ↦ hu1 (orderOf_eq_one_iff.mp h)
  have hord : orderOf u = 3 := (Nat.prime_three.eq_one_or_self_of_dvd _ hord_dvd).resolve_left
    hord_ne1
  have hdvd : 3 ∣ Nat.card (GaloisField p (3 * m))ˣ := by
    have hdvd0 : orderOf u ∣ Nat.card (GaloisField p (3 * m))ˣ := orderOf_dvd_natCard (x := u)
    rw [hord] at hdvd0
    exact hdvd0
  rw [Nat.card_units, GaloisField.card p (3 * m) (by positivity), mul_comm 3 m, pow_mul] at hdvd
  have hmod : ((p ^ m) ^ 3) % 3 = 2 := by
    rw [Nat.pow_mod, hq]
  have hq_pos : 1 ≤ (p ^ m) ^ 3 :=
    Nat.one_le_pow 3 (p ^ m) (Nat.pow_pos (Fact.out : p.Prime).pos)
  omega

/-- Shared quadratic form $Q(x, y) = x^2 y^2 - x y^2 - x y + y^2 - y + 1$ governing the Wu–Yuan
determinants of the odd-characteristic classes $f_2, f_3, f_4$. -/
private def oddQuadForm {R : Type*} [CommRing R] (x y : R) : R :=
  x ^ 2 * y ^ 2 - x * y ^ 2 - x * y + y ^ 2 - y + 1

private lemma four_mul_oddQuadForm {R : Type*} [CommRing R] (x y : R) :
    4 * oddQuadForm x y = (2 * x * y - y - 1) ^ 2 + 3 * (y - 1) ^ 2 := by
  dsimp only [oddQuadForm]
  ring

private lemma oddQuadForm_eq_zero_iff_of_three_eq_zero {K : Type*} [Field K]
    (h3 : (3 : K) = 0) (x y : K) :
    oddQuadForm x y = 0 ↔ x * y + y + 1 = 0 := by
  have hsq : oddQuadForm x y = (x * y + y + 1) ^ 2 := by
    dsimp only [oddQuadForm]
    linear_combination -(x * y ^ 2 + x * y + y) * h3
  rw [hsq, sq_eq_zero_iff]

private lemma one_add_ne_zero_of_sq_eq_neg_three {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) {α : K} (hα : α ^ 2 = -3) :
    1 + α ≠ 0 := by
  intro h
  have h4 : (4 : K) = 0 := by
    linear_combination (1 - α) * h + hα
  exact mul_ne_zero h2 h2 (by linear_combination h4)

private lemma one_sub_ne_zero_of_sq_eq_neg_three {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) {α : K} (hα : α ^ 2 = -3) :
    1 - α ≠ 0 := by
  intro h
  have h4 : (4 : K) = 0 := by
    linear_combination (1 + α) * h + hα
  exact mul_ne_zero h2 h2 (by linear_combination h4)

private lemma oddQuadForm_eq_zero_iff_of_sq_eq_neg_three {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) {α : K} (hα : α ^ 2 = -3) (x y : K) :
    oddQuadForm x y = 0 ↔
      2 * x * y - (1 + α) * y - (1 - α) = 0 ∨ 2 * x * y - (1 - α) * y - (1 + α) = 0 := by
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by ring]
    exact mul_ne_zero h2 h2
  have hfac : 4 * oddQuadForm x y =
      (2 * x * y - (1 + α) * y - (1 - α)) * (2 * x * y - (1 - α) * y - (1 + α)) := by
    rw [four_mul_oddQuadForm]
    linear_combination (y - 1) ^ 2 * hα
  constructor
  · intro h
    have h0 : 4 * oddQuadForm x y = 0 := by rw [h, mul_zero]
    rw [hfac, mul_eq_zero] at h0
    exact h0
  · intro h
    have h0 : 4 * oddQuadForm x y = 0 := by
      rw [hfac, mul_eq_zero]
      exact h
    exact (mul_eq_zero.mp h0).resolve_left h4

private lemma oddQuadForm_eq_zero_iff_of_not_isSquare_neg_three {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (hnsq : ¬ IsSquare (-3 : K)) (x y : K) :
    oddQuadForm x y = 0 ↔ x = 1 ∧ y = 1 := by
  constructor
  · intro h
    have h4 : (2 * x * y - y - 1) ^ 2 + 3 * (y - 1) ^ 2 = 0 := by
      rw [← four_mul_oddQuadForm, h, mul_zero]
    have hy : y = 1 := by
      by_contra hy1
      have hsub : y - 1 ≠ 0 := sub_ne_zero.mpr hy1
      apply hnsq
      refine ⟨(2 * x * y - y - 1) / (y - 1), ?_⟩
      rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 hsub)]
      linear_combination -h4
    subst hy
    have hx : 2 * (x - 1) = 0 := by
      have hsq : (2 * x * 1 - 1 - 1) ^ 2 = 0 := by simpa using h4
      have hlin : 2 * x * 1 - 1 - 1 = 0 := sq_eq_zero_iff.mp hsq
      linear_combination hlin
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left h2), rfl⟩
  · rintro ⟨rfl, rfl⟩
    dsimp only [oddQuadForm]
    ring

private lemma cubic_mul_all {M : Type*} [CommMonoid M] {q : ℕ} {a : M}
    (ha : a ∈ unitCircle M (q ^ 2 + q + 1)) :
    a * a ^ q * a ^ (q ^ 2) = 1 := by
  have h1 := mem_unitCircle.mp ha
  rw [← pow_succ', ← pow_add, show q + 1 + q ^ 2 = q ^ 2 + q + 1 by ring]
  exact h1

private lemma cubic_pow_q_pow_q {M : Type*} [Monoid M] (q : ℕ) (a : M) :
    (a ^ q) ^ q = a ^ (q ^ 2) := by
  rw [← pow_mul, sq]

private lemma cubic_pow_sq_pow_q {M : Type*} [Monoid M] {q : ℕ} {a : M}
    (ha : a ∈ unitCircle M (q ^ 2 + q + 1)) :
    (a ^ (q ^ 2)) ^ q = a := by
  rw [← pow_mul, show q ^ 2 * q = q ^ 3 by ring, pow_cube_eq_self ha]

end NegThreeAndQuadForm

/-! ### 2. Odd-Characteristic Permutation Class $f_2$ -/

section ClassF2

private lemma det_cubicD1_f2_eq_zero_iff {K : Type*} [Field K] {q s : ℕ} {a : K}
    (ha : a ∈ unitCircle K (q ^ 2 + q + 1)) :
    (FiniteField.localMethodD1 q 3 ![a, a ^ q, 1] 1 ![1, 1, s]).det = 0 ↔
      oddQuadForm (a ^ (q ^ 2)) (a ^ q) = 0 := by
  have hall : a * a ^ q * a ^ (q ^ 2) = 1 := cubic_mul_all ha
  have haq0 : a ^ q ≠ 0 := pow_ne_zero q (ne_zero_of_mem_cubicUnitCircle ha)
  have hbq : (a ^ q) ^ q = a ^ (q ^ 2) := cubic_pow_q_pow_q q a
  have hbqq2 : (a ^ q) ^ (q + q ^ 2) = a * a ^ (q ^ 2) := by
    rw [pow_add, hbq, ← pow_mul a q (q ^ 2), show q * q ^ 2 = q ^ 3 by ring,
      pow_cube_eq_self ha, mul_comm]
  have haqq2 : a ^ (q + q ^ 2) = a ^ q * a ^ (q ^ 2) := pow_add a q (q ^ 2)
  have hmul : a ^ q * (FiniteField.localMethodD1 q 3 ![a, a ^ q, 1] 1 ![1, 1, s]).det =
      -oddQuadForm (a ^ (q ^ 2)) (a ^ q) := by
    rw [det_cubicD1, hbq, hbqq2, haqq2]
    dsimp only [oddQuadForm]
    linear_combination (a ^ q - 1) * hall
  constructor
  · intro h
    have h0 : -oddQuadForm (a ^ (q ^ 2)) (a ^ q) = 0 := by rw [← hmul, h, mul_zero]
    exact neg_eq_zero.mp h0
  · intro h
    have h0 : a ^ q * (FiniteField.localMethodD1 q 3 ![a, a ^ q, 1] 1 ![1, 1, s]).det = 0 := by
      rw [hmul, h, neg_zero]
    exact (mul_eq_zero.mp h0).resolve_left haq0

private lemma det_cubicD2_f2_eq_zero_iff {K : Type*} [Field K] {q : ℕ} {a : K}
    (ha : a ∈ unitCircle K (q ^ 2 + q + 1)) :
    (FiniteField.localMethodD2 q 3 ![a, a ^ q, 1]).det = 0 ↔
      oddQuadForm a (a ^ q) = 0 := by
  have hall : a * a ^ q * a ^ (q ^ 2) = 1 := cubic_mul_all ha
  have haq0 : a ^ q ≠ 0 := pow_ne_zero q (ne_zero_of_mem_cubicUnitCircle ha)
  have hb1q2 : (a ^ q) ^ (1 + q ^ 2) = a * a ^ q := by
    rw [pow_add, pow_one, ← pow_mul, show q * q ^ 2 = q ^ 3 by ring, pow_cube_eq_self ha, mul_comm]
  have ha1q2 : a ^ (1 + q ^ 2) = a * a ^ (q ^ 2) := by
    rw [pow_add, pow_one]
  have hmul : a ^ q * (FiniteField.localMethodD2 q 3 ![a, a ^ q, 1]).det =
      oddQuadForm a (a ^ q) := by
    rw [det_cubicD2, hb1q2, ha1q2]
    dsimp only [oddQuadForm]
    linear_combination -(a ^ q - 1) * hall
  constructor
  · intro h
    rw [← hmul, h, mul_zero]
  · intro h
    have h0 : a ^ q * (FiniteField.localMethodD2 q 3 ![a, a ^ q, 1]).det = 0 := by
      rw [hmul, h]
    exact (mul_eq_zero.mp h0).resolve_left haq0

private lemma f2_linear_eq_iff {K : Type*} [Field K] {q : ℕ} {a : K}
    (ha : a ∈ unitCircle K (q ^ 2 + q + 1)) {c₁ c₂ : K} (hc₁ : c₁ ≠ 0) :
    2 * a ^ (q ^ 2) * a ^ q - c₁ * a ^ q - c₂ = 0 ↔
      a ^ (q + 1) + c₂ / c₁ * a - 2 / c₁ = 0 := by
  have hall : a * a ^ q * a ^ (q ^ 2) = 1 := cubic_mul_all ha
  have ha0 : a ≠ 0 := ne_zero_of_mem_cubicUnitCircle ha
  have hrel : -a * (2 * a ^ (q ^ 2) * a ^ q - c₁ * a ^ q - c₂) =
      c₁ * (a ^ (q + 1) + c₂ / c₁ * a - 2 / c₁) := by
    rw [pow_succ']
    field_simp [hc₁]
    linear_combination -2 * hall
  constructor
  · intro h
    have h0 : c₁ * (a ^ (q + 1) + c₂ / c₁ * a - 2 / c₁) = 0 := by rw [← hrel, h, mul_zero]
    exact (mul_eq_zero.mp h0).resolve_left hc₁
  · intro h
    have h0 : -a * (2 * a ^ (q ^ 2) * a ^ q - c₁ * a ^ q - c₂) = 0 := by rw [hrel, h, mul_zero]
    exact (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr ha0)

/-- Permutation characterization of `permPolyF2` over `GaloisField p (3 * m)` ($q = p^m$) when
$q \equiv 0 \pmod 3$: `permPolyF2 p m s a` is a permutation polynomial if and only if
$a^{q + 1} + a + 1 \neq 0$, $a^{q + 1} + a^q + 1 \neq 0$, and $\gcd(s, q - 1) = 1$. -/
theorem isPermutation_permPolyF2_iff_of_mod_three_eq_zero {p m s : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hs : 0 < s) (hq : (p ^ m) % 3 = 0) {a : GaloisField p (3 * m)}
    (ha : a ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1)) :
    (permPolyF2 p m s a).IsPermutation ↔
      a ^ (p ^ m + 1) + a + 1 ≠ 0 ∧
        a ^ (p ^ m + 1) + a ^ (p ^ m) + 1 ≠ 0 ∧
        s.Coprime (p ^ m - 1) := by
  have h3 : (3 : GaloisField p (3 * m)) = 0 := cast_three_eq_zero_of_mod_three_eq_zero hq
  have ha0 : a ≠ 0 := ne_zero_of_mem_cubicUnitCircle ha
  have hall : a * a ^ (p ^ m) * a ^ ((p ^ m) ^ 2) = 1 := cubic_mul_all ha
  rw [permPolyF2_eq_localMethodPoly hm s ha,
    isPermutation_cubicLocalMethod_iff hm hs ha (pow_q_mem_cubicUnitCircle ha),
    ne_eq, ne_eq, det_cubicD1_f2_eq_zero_iff ha, det_cubicD2_f2_eq_zero_iff ha,
    oddQuadForm_eq_zero_iff_of_three_eq_zero h3, oddQuadForm_eq_zero_iff_of_three_eq_zero h3]
  have hd1 : a ^ ((p ^ m) ^ 2) * a ^ (p ^ m) + a ^ (p ^ m) + 1 = 0 ↔
      a ^ (p ^ m + 1) + a + 1 = 0 := by
    have hrel : a * (a ^ ((p ^ m) ^ 2) * a ^ (p ^ m) + a ^ (p ^ m) + 1) =
        a ^ (p ^ m + 1) + a + 1 := by
      rw [pow_succ']
      linear_combination hall
    rw [← hrel, mul_eq_zero, or_iff_right ha0]
  have hd2 : a * a ^ (p ^ m) + a ^ (p ^ m) + 1 = 0 ↔
      a ^ (p ^ m + 1) + a ^ (p ^ m) + 1 = 0 := by
    rw [pow_succ']
  rw [hd1, hd2]
  tauto

/-- Permutation characterization of `permPolyF2` over `GaloisField p (3 * m)` ($p$ odd, $q = p^m$)
given explicit square roots $\alpha, \beta \in \mathbb{F}_{q^3}$ of $-3$: `permPolyF2 p m s a` is a
permutation polynomial if and only if $a$ avoids the four associated degree-$(q + 1)$ equations and
$\gcd(s, q - 1) = 1$. -/
theorem isPermutation_permPolyF2_iff_of_sq_eq_neg_three {p m s : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hm : 0 < m) (hs : 0 < s) {a α β : GaloisField p (3 * m)}
    (ha : a ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1))
    (hα : α ^ 2 = -3) (hβ : β ^ 2 = -3) :
    (permPolyF2 p m s a).IsPermutation ↔
      a ^ (p ^ m + 1) + (1 + α) / (1 - α) * a - 2 / (1 - α) ≠ 0 ∧
        a ^ (p ^ m + 1) + (1 - α) / (1 + α) * a - 2 / (1 + α) ≠ 0 ∧
        2 * a ^ (p ^ m + 1) - (1 - β) * a ^ (p ^ m) - (1 + β) ≠ 0 ∧
        2 * a ^ (p ^ m + 1) - (1 + β) * a ^ (p ^ m) - (1 - β) ≠ 0 ∧
        s.Coprime (p ^ m - 1) := by
  have h2 : (2 : GaloisField p (3 * m)) ≠ 0 := cast_two_ne_zero_galoisField hp2
  have h1p : 1 + α ≠ 0 := one_add_ne_zero_of_sq_eq_neg_three h2 hα
  have h1m : 1 - α ≠ 0 := one_sub_ne_zero_of_sq_eq_neg_three h2 hα
  rw [permPolyF2_eq_localMethodPoly hm s ha,
    isPermutation_cubicLocalMethod_iff hm hs ha (pow_q_mem_cubicUnitCircle ha),
    ne_eq, ne_eq, det_cubicD1_f2_eq_zero_iff ha, det_cubicD2_f2_eq_zero_iff ha,
    oddQuadForm_eq_zero_iff_of_sq_eq_neg_three h2 hα,
    oddQuadForm_eq_zero_iff_of_sq_eq_neg_three h2 hβ,
    f2_linear_eq_iff ha h1p, f2_linear_eq_iff ha h1m]
  have hpow : 2 * a * a ^ (p ^ m) = 2 * a ^ (p ^ m + 1) := by rw [pow_succ']; ring
  rw [hpow]
  tauto

/-- Permutation characterization of `permPolyF2` over `GaloisField p (3 * m)` ($p$ odd, $q = p^m$)
when $q \equiv 1 \pmod 3$: there exist $\alpha, \beta \in \mathbb{F}_{q^3}$ with
$\alpha^2 = \beta^2 = -3$ such that `permPolyF2 p m s a` is a permutation polynomial if and only if
$a$ avoids the four associated equations and $\gcd(s, q - 1) = 1$. -/
theorem isPermutation_permPolyF2_iff_of_mod_three_eq_one {p m s : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hm : 0 < m) (hs : 0 < s) (hq : (p ^ m) % 3 = 1) {a : GaloisField p (3 * m)}
    (ha : a ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1)) :
    ∃ α β : GaloisField p (3 * m), α ^ 2 = -3 ∧ β ^ 2 = -3 ∧
      ((permPolyF2 p m s a).IsPermutation ↔
        a ^ (p ^ m + 1) + (1 + α) / (1 - α) * a - 2 / (1 - α) ≠ 0 ∧
          a ^ (p ^ m + 1) + (1 - α) / (1 + α) * a - 2 / (1 + α) ≠ 0 ∧
          2 * a ^ (p ^ m + 1) - (1 - β) * a ^ (p ^ m) - (1 + β) ≠ 0 ∧
          2 * a ^ (p ^ m + 1) - (1 + β) * a ^ (p ^ m) - (1 - β) ≠ 0 ∧
          s.Coprime (p ^ m - 1)) := by
  obtain ⟨α, hα⟩ := exists_sq_eq_neg_three_of_mod_three_eq_one hm hq
  exact ⟨α, α, hα, hα, isPermutation_permPolyF2_iff_of_sq_eq_neg_three hp2 hm hs ha hα hα⟩

/-- Permutation characterization of `permPolyF2` over `GaloisField p (3 * m)` ($p$ odd, $q = p^m$)
when $q \equiv 2 \pmod 3$: `permPolyF2 p m s a` is a permutation polynomial if and only if
$a \neq 1$ and $\gcd(s, q - 1) = 1$. -/
theorem isPermutation_permPolyF2_iff_of_mod_three_eq_two {p m s : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hm : 0 < m) (hs : 0 < s) (hq : (p ^ m) % 3 = 2) {a : GaloisField p (3 * m)}
    (ha : a ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1)) :
    (permPolyF2 p m s a).IsPermutation ↔ a ≠ 1 ∧ s.Coprime (p ^ m - 1) := by
  have h2 : (2 : GaloisField p (3 * m)) ≠ 0 := cast_two_ne_zero_galoisField hp2
  have hnsq : ¬ IsSquare (-3 : GaloisField p (3 * m)) :=
    not_isSquare_neg_three_of_mod_three_eq_two hp2 hm hq
  rw [permPolyF2_eq_localMethodPoly hm s ha,
    isPermutation_cubicLocalMethod_iff hm hs ha (pow_q_mem_cubicUnitCircle ha),
    ne_eq, ne_eq, det_cubicD1_f2_eq_zero_iff ha, det_cubicD2_f2_eq_zero_iff ha,
    oddQuadForm_eq_zero_iff_of_not_isSquare_neg_three h2 hnsq,
    oddQuadForm_eq_zero_iff_of_not_isSquare_neg_three h2 hnsq,
    pow_sq_eq_one_iff ha, pow_q_eq_one_iff ha]
  tauto

end ClassF2

/-! ### 3. Odd-Characteristic Permutation Classes $f_3$ and $f_4$ -/

section ClassesF3F4

private lemma det_cubicD1_f3_eq_zero_iff {K : Type*} [Field K] {q s : ℕ} {a : K}
    (ha : a ∈ unitCircle K (q ^ 2 + q + 1)) :
    (FiniteField.localMethodD1 q 3 ![a, a ^ (2 + q), 1] 1 ![1, 1, s]).det = 0 ↔
      oddQuadForm (a ^ q) (a ^ (q ^ 2)) = 0 := by
  have hall : a * a ^ q * a ^ (q ^ 2) = 1 := cubic_mul_all ha
  have haq0 : a ^ q ≠ 0 := pow_ne_zero q (ne_zero_of_mem_cubicUnitCircle ha)
  have hbq : (a ^ (2 + q)) ^ q = (a ^ q) ^ 2 * a ^ (q ^ 2) := by
    rw [pow_add, mul_pow, ← pow_mul, mul_comm 2 q, pow_mul, cubic_pow_q_pow_q]
  have hbqq2 : (a ^ (2 + q)) ^ (q + q ^ 2) = a ^ q * (a ^ (q ^ 2)) ^ 2 := by
    have hq4 : a ^ (q * q ^ 2) = a := by
      rw [show q * q ^ 2 = q ^ 3 by ring, pow_cube_eq_self ha]
    calc (a ^ (2 + q)) ^ (q + q ^ 2)
        = (a ^ (2 + q)) ^ q * (a ^ (2 + q)) ^ (q ^ 2) := pow_add _ _ _
      _ = ((a ^ q) ^ 2 * a ^ (q ^ 2)) * (a ^ 2 * a ^ q) ^ (q ^ 2) := by rw [hbq, pow_add a 2 q]
      _ = ((a ^ q) ^ 2 * a ^ (q ^ 2)) * ((a ^ (q ^ 2)) ^ 2 * a ^ (q * q ^ 2)) := by
          rw [mul_pow, ← pow_mul a 2 (q ^ 2), mul_comm 2 (q ^ 2), pow_mul a (q ^ 2) 2,
            ← pow_mul a q (q ^ 2)]
      _ = ((a ^ q) ^ 2 * a ^ (q ^ 2)) * ((a ^ (q ^ 2)) ^ 2 * a) := by rw [hq4]
      _ = a ^ q * (a ^ (q ^ 2)) ^ 2 * (a * a ^ q * a ^ (q ^ 2)) := by ring
      _ = a ^ q * (a ^ (q ^ 2)) ^ 2 := by rw [hall, mul_one]
  have haqq2 : a ^ (q + q ^ 2) = a ^ q * a ^ (q ^ 2) := pow_add a q (q ^ 2)
  have hdet : (FiniteField.localMethodD1 q 3 ![a, a ^ (2 + q), 1] 1 ![1, 1, s]).det =
      -(a ^ q) * oddQuadForm (a ^ q) (a ^ (q ^ 2)) := by
    rw [det_cubicD1]
    rw [hbq, hbqq2, haqq2]
    dsimp only [oddQuadForm]
    ring
  rw [hdet, mul_eq_zero, or_iff_right (neg_ne_zero.mpr haq0)]

private lemma det_cubicD2_f3_eq_zero_iff {K : Type*} [Field K] {q : ℕ} {a : K}
    (ha : a ∈ unitCircle K (q ^ 2 + q + 1)) :
    (FiniteField.localMethodD2 q 3 ![a, a ^ (2 + q), 1]).det = 0 ↔
      oddQuadForm a (a ^ (q ^ 2)) = 0 := by
  have hall : a * a ^ q * a ^ (q ^ 2) = 1 := cubic_mul_all ha
  have ha0 : a ≠ 0 := ne_zero_of_mem_cubicUnitCircle ha
  have haq20 : a ^ (q ^ 2) ≠ 0 := pow_ne_zero (q ^ 2) ha0
  have hb : a ^ (2 + q) = a ^ 2 * a ^ q := pow_add a 2 q
  have hb1q2 : (a ^ (2 + q)) ^ (1 + q ^ 2) = a ^ 2 * a ^ (q ^ 2) := by
    have hq3 : a ^ (q ^ 3) = a := pow_cube_eq_self ha
    have h1 : a ^ (q ^ 2 + q + 1) = 1 := mem_unitCircle.mp ha
    rw [← pow_mul, show (2 + q) * (1 + q ^ 2) = (2 + 2 * q ^ 2 + q) + q ^ 3 by ring, pow_add,
      hq3, ← pow_succ, show 2 + 2 * q ^ 2 + q + 1 = (q ^ 2 + q + 1) + (2 + q ^ 2) by ring,
      pow_add, h1, one_mul, pow_add]
  have ha1q2 : a ^ (1 + q ^ 2) = a * a ^ (q ^ 2) := by rw [pow_add, pow_one]
  have hmul : a ^ (q ^ 2) * (FiniteField.localMethodD2 q 3 ![a, a ^ (2 + q), 1]).det =
      a * oddQuadForm a (a ^ (q ^ 2)) := by
    rw [det_cubicD2, hb1q2, hb, ha1q2]
    dsimp only [oddQuadForm]
    linear_combination -(a * (a * a ^ (q ^ 2) - 1)) * hall
  constructor
  · intro h
    have h0 : a * oddQuadForm a (a ^ (q ^ 2)) = 0 := by rw [← hmul, h, mul_zero]
    exact (mul_eq_zero.mp h0).resolve_left ha0
  · intro h
    have h0 : a ^ (q ^ 2) * (FiniteField.localMethodD2 q 3 ![a, a ^ (2 + q), 1]).det = 0 := by
      rw [hmul, h, mul_zero]
    exact (mul_eq_zero.mp h0).resolve_left haq20

private lemma det_cubicD1_f4_eq_zero_iff {K : Type*} [Field K] {q s : ℕ} {a : K}
    (ha : a ∈ unitCircle K (q ^ 2 + q + 1)) :
    (FiniteField.localMethodD1 q 3 ![a, a ^ (2 + q ^ 2), 1] 1 ![1, 1, s]).det = 0 ↔
      oddQuadForm (a ^ q) (a ^ (q ^ 2)) = 0 := by
  have hall : a * a ^ q * a ^ (q ^ 2) = 1 := cubic_mul_all ha
  have ha0 : a ≠ 0 := ne_zero_of_mem_cubicUnitCircle ha
  have haq0 : a ^ q ≠ 0 := pow_ne_zero q ha0
  have haq20 : a ^ (q ^ 2) ≠ 0 := pow_ne_zero (q ^ 2) ha0
  have hbq : (a ^ (2 + q ^ 2)) ^ q = a * (a ^ q) ^ 2 := by
    rw [pow_add, mul_pow, ← pow_mul, mul_comm 2 q, pow_mul, cubic_pow_sq_pow_q ha, mul_comm]
  have hbqq2 : (a ^ (2 + q ^ 2)) ^ (q + q ^ 2) = (a ^ q) ^ 2 * a ^ (q ^ 2) := by
    have hq4 : a ^ (q ^ 2 * q ^ 2) = a ^ q := by
      rw [show q ^ 2 * q ^ 2 = q ^ 3 * q by ring, pow_mul, pow_cube_eq_self ha]
    calc (a ^ (2 + q ^ 2)) ^ (q + q ^ 2)
        = (a ^ (2 + q ^ 2)) ^ q * (a ^ (2 + q ^ 2)) ^ (q ^ 2) := pow_add _ _ _
      _ = (a * (a ^ q) ^ 2) * (a ^ 2 * a ^ (q ^ 2)) ^ (q ^ 2) := by rw [hbq, pow_add a 2 (q ^ 2)]
      _ = (a * (a ^ q) ^ 2) * ((a ^ (q ^ 2)) ^ 2 * a ^ (q ^ 2 * q ^ 2)) := by
          rw [mul_pow, ← pow_mul a 2 (q ^ 2), mul_comm 2 (q ^ 2), pow_mul a (q ^ 2) 2,
            ← pow_mul a (q ^ 2) (q ^ 2)]
      _ = (a * (a ^ q) ^ 2) * ((a ^ (q ^ 2)) ^ 2 * a ^ q) := by rw [hq4]
      _ = (a ^ q) ^ 2 * a ^ (q ^ 2) * (a * a ^ q * a ^ (q ^ 2)) := by ring
      _ = (a ^ q) ^ 2 * a ^ (q ^ 2) := by rw [hall, mul_one]
  have haqq2 : a ^ (q + q ^ 2) = a ^ q * a ^ (q ^ 2) := pow_add a q (q ^ 2)
  have hmul : a ^ (q ^ 2) *
      (FiniteField.localMethodD1 q 3 ![a, a ^ (2 + q ^ 2), 1] 1 ![1, 1, s]).det =
      a ^ q * oddQuadForm (a ^ q) (a ^ (q ^ 2)) := by
    rw [det_cubicD1]
    rw [hbq, hbqq2, haqq2]
    dsimp only [oddQuadForm]
    linear_combination -(a ^ q * (a ^ q * a ^ (q ^ 2) - 1)) * hall
  constructor
  · intro h
    have h0 : a ^ q * oddQuadForm (a ^ q) (a ^ (q ^ 2)) = 0 := by rw [← hmul, h, mul_zero]
    exact (mul_eq_zero.mp h0).resolve_left haq0
  · intro h
    have h0 : a ^ (q ^ 2) *
        (FiniteField.localMethodD1 q 3 ![a, a ^ (2 + q ^ 2), 1] 1 ![1, 1, s]).det = 0 := by
      rw [hmul, h, mul_zero]
    exact (mul_eq_zero.mp h0).resolve_left haq20

private lemma det_cubicD2_f4_eq_zero_iff {K : Type*} [Field K] {q : ℕ} {a : K}
    (ha : a ∈ unitCircle K (q ^ 2 + q + 1)) :
    (FiniteField.localMethodD2 q 3 ![a, a ^ (2 + q ^ 2), 1]).det = 0 ↔
      oddQuadForm a (a ^ (q ^ 2)) = 0 := by
  have ha0 : a ≠ 0 := ne_zero_of_mem_cubicUnitCircle ha
  have hb : a ^ (2 + q ^ 2) = a ^ 2 * a ^ (q ^ 2) := pow_add a 2 (q ^ 2)
  have hb1q2 : (a ^ (2 + q ^ 2)) ^ (1 + q ^ 2) = a * (a ^ (q ^ 2)) ^ 2 := by
    rw [← pow_mul, show (2 + q ^ 2) * (1 + q ^ 2) = (2 + 3 * q ^ 2) + q ^ 3 * q by ring, pow_add,
      pow_mul, pow_cube_eq_self ha, ← pow_add,
      show 2 + 3 * q ^ 2 + q = (q ^ 2 + q + 1) + (1 + 2 * q ^ 2) by ring, pow_add,
      mem_unitCircle.mp ha, one_mul, pow_add, pow_one, mul_comm 2 (q ^ 2), pow_mul]
  have ha1q2 : a ^ (1 + q ^ 2) = a * a ^ (q ^ 2) := by rw [pow_add, pow_one]
  have hdet : (FiniteField.localMethodD2 q 3 ![a, a ^ (2 + q ^ 2), 1]).det =
      -a * oddQuadForm a (a ^ (q ^ 2)) := by
    rw [det_cubicD2, hb1q2, hb, ha1q2]
    dsimp only [oddQuadForm]
    ring
  rw [hdet, mul_eq_zero, or_iff_right (neg_ne_zero.mpr ha0)]

private lemma f34_d1_linear_eq_iff {K : Type*} [Field K] {q : ℕ} {a : K}
    (ha : a ∈ unitCircle K (q ^ 2 + q + 1)) {c₁ c₂ : K} (hc₂ : c₂ ≠ 0) :
    2 * a ^ q * a ^ (q ^ 2) - c₁ * a ^ (q ^ 2) - c₂ = 0 ↔
      a ^ (q + 1) - 2 / c₂ * a ^ q + c₁ / c₂ = 0 := by
  have hall : a * a ^ q * a ^ (q ^ 2) = 1 := cubic_mul_all ha
  have haq1 : a ^ (q + 1) ≠ 0 := pow_ne_zero (q + 1) (ne_zero_of_mem_cubicUnitCircle ha)
  have hrel : -(a ^ (q + 1)) * (2 * a ^ q * a ^ (q ^ 2) - c₁ * a ^ (q ^ 2) - c₂) =
      c₂ * (a ^ (q + 1) - 2 / c₂ * a ^ q + c₁ / c₂) := by
    rw [pow_succ']
    field_simp [hc₂]
    linear_combination -(2 * a ^ q - c₁) * hall
  constructor
  · intro h
    have h0 : c₂ * (a ^ (q + 1) - 2 / c₂ * a ^ q + c₁ / c₂) = 0 := by rw [← hrel, h, mul_zero]
    exact (mul_eq_zero.mp h0).resolve_left hc₂
  · intro h
    have h0 : -(a ^ (q + 1)) * (2 * a ^ q * a ^ (q ^ 2) - c₁ * a ^ (q ^ 2) - c₂) = 0 := by
      rw [hrel, h, mul_zero]
    exact (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr haq1)

private lemma f34_d2_linear_eq_iff {K : Type*} [Field K] {q : ℕ} {a : K}
    (ha : a ∈ unitCircle K (q ^ 2 + q + 1)) {c₁ c₂ : K} (hc₂ : c₂ ≠ 0) :
    2 * a * a ^ (q ^ 2) - c₁ * a ^ (q ^ 2) - c₂ = 0 ↔
      a ^ (q + 1) - 2 / c₂ * a + c₁ / c₂ = 0 := by
  have hall : a * a ^ q * a ^ (q ^ 2) = 1 := cubic_mul_all ha
  have haq1 : a ^ (q + 1) ≠ 0 := pow_ne_zero (q + 1) (ne_zero_of_mem_cubicUnitCircle ha)
  have hrel : -(a ^ (q + 1)) * (2 * a * a ^ (q ^ 2) - c₁ * a ^ (q ^ 2) - c₂) =
      c₂ * (a ^ (q + 1) - 2 / c₂ * a + c₁ / c₂) := by
    rw [pow_succ']
    field_simp [hc₂]
    linear_combination -(2 * a - c₁) * hall
  constructor
  · intro h
    have h0 : c₂ * (a ^ (q + 1) - 2 / c₂ * a + c₁ / c₂) = 0 := by rw [← hrel, h, mul_zero]
    exact (mul_eq_zero.mp h0).resolve_left hc₂
  · intro h
    have h0 : -(a ^ (q + 1)) * (2 * a * a ^ (q ^ 2) - c₁ * a ^ (q ^ 2) - c₂) = 0 := by
      rw [hrel, h, mul_zero]
    exact (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr haq1)

private lemma f34_char3_d1_iff {K : Type*} [Field K] {q : ℕ} {a : K}
    (ha : a ∈ unitCircle K (q ^ 2 + q + 1)) (h3 : (3 : K) = 0) :
    oddQuadForm (a ^ q) (a ^ (q ^ 2)) = 0 ↔ a ^ (q + 1) + a ^ q + 1 = 0 := by
  rw [oddQuadForm_eq_zero_iff_of_three_eq_zero h3]
  have hall : a * a ^ q * a ^ (q ^ 2) = 1 := cubic_mul_all ha
  have haq1 : a ^ (q + 1) ≠ 0 := pow_ne_zero (q + 1) (ne_zero_of_mem_cubicUnitCircle ha)
  have hrel : a ^ (q + 1) * (a ^ q * a ^ (q ^ 2) + a ^ (q ^ 2) + 1) =
      a ^ (q + 1) + a ^ q + 1 := by
    rw [pow_succ']
    linear_combination (a ^ q + 1) * hall
  rw [← hrel, mul_eq_zero, or_iff_right haq1]

private lemma f34_char3_d2_iff {K : Type*} [Field K] {q : ℕ} {a : K}
    (ha : a ∈ unitCircle K (q ^ 2 + q + 1)) (h3 : (3 : K) = 0) :
    oddQuadForm a (a ^ (q ^ 2)) = 0 ↔ a ^ (q + 1) + a + 1 = 0 := by
  rw [oddQuadForm_eq_zero_iff_of_three_eq_zero h3]
  have hall : a * a ^ q * a ^ (q ^ 2) = 1 := cubic_mul_all ha
  have haq1 : a ^ (q + 1) ≠ 0 := pow_ne_zero (q + 1) (ne_zero_of_mem_cubicUnitCircle ha)
  have hrel : a ^ (q + 1) * (a * a ^ (q ^ 2) + a ^ (q ^ 2) + 1) =
      a ^ (q + 1) + a + 1 := by
    rw [pow_succ']
    linear_combination (a + 1) * hall
  rw [← hrel, mul_eq_zero, or_iff_right haq1]

/-- Permutation characterization of `permPolyF3` over `GaloisField p (3 * m)` ($q = p^m$) when
$q \equiv 0 \pmod 3$: `permPolyF3 p m s a` is a permutation polynomial if and only if
$a^{q + 1} + a^q + 1 \neq 0$, $a^{q + 1} + a + 1 \neq 0$, and $\gcd(s, q - 1) = 1$. -/
theorem isPermutation_permPolyF3_iff_of_mod_three_eq_zero {p m s : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hs : 0 < s) (hq : (p ^ m) % 3 = 0) {a : GaloisField p (3 * m)}
    (ha : a ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1)) :
    (permPolyF3 p m s a).IsPermutation ↔
      a ^ (p ^ m + 1) + a ^ (p ^ m) + 1 ≠ 0 ∧
        a ^ (p ^ m + 1) + a + 1 ≠ 0 ∧
        s.Coprime (p ^ m - 1) := by
  have h3 : (3 : GaloisField p (3 * m)) = 0 := cast_three_eq_zero_of_mod_three_eq_zero hq
  rw [permPolyF3_eq_localMethodPoly hm s ha,
    isPermutation_cubicLocalMethod_iff hm hs ha (pow_mem_unitCircle ha _),
    ne_eq, ne_eq, det_cubicD1_f3_eq_zero_iff ha, det_cubicD2_f3_eq_zero_iff ha,
    f34_char3_d1_iff ha h3, f34_char3_d2_iff ha h3]
  tauto

/-- Permutation characterization of `permPolyF3` over `GaloisField p (3 * m)` ($p$ odd, $q = p^m$)
given explicit square roots $\alpha, \beta \in \mathbb{F}_{q^3}$ of $-3$: `permPolyF3 p m s a` is a
permutation polynomial if and only if $a$ avoids the four associated degree-$(q + 1)$ equations and
$\gcd(s, q - 1) = 1$. -/
theorem isPermutation_permPolyF3_iff_of_sq_eq_neg_three {p m s : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hm : 0 < m) (hs : 0 < s) {a α β : GaloisField p (3 * m)}
    (ha : a ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1))
    (hα : α ^ 2 = -3) (hβ : β ^ 2 = -3) :
    (permPolyF3 p m s a).IsPermutation ↔
      a ^ (p ^ m + 1) - 2 / (1 + α) * a ^ (p ^ m) + (1 - α) / (1 + α) ≠ 0 ∧
        a ^ (p ^ m + 1) - 2 / (1 - α) * a ^ (p ^ m) + (1 + α) / (1 - α) ≠ 0 ∧
        a ^ (p ^ m + 1) - 2 / (1 + β) * a + (1 - β) / (1 + β) ≠ 0 ∧
        a ^ (p ^ m + 1) - 2 / (1 - β) * a + (1 + β) / (1 - β) ≠ 0 ∧
        s.Coprime (p ^ m - 1) := by
  have h2 : (2 : GaloisField p (3 * m)) ≠ 0 := cast_two_ne_zero_galoisField hp2
  rw [permPolyF3_eq_localMethodPoly hm s ha,
    isPermutation_cubicLocalMethod_iff hm hs ha (pow_mem_unitCircle ha _),
    ne_eq, ne_eq, det_cubicD1_f3_eq_zero_iff ha, det_cubicD2_f3_eq_zero_iff ha,
    oddQuadForm_eq_zero_iff_of_sq_eq_neg_three h2 hα,
    oddQuadForm_eq_zero_iff_of_sq_eq_neg_three h2 hβ,
    f34_d1_linear_eq_iff ha (one_sub_ne_zero_of_sq_eq_neg_three h2 hα),
    f34_d1_linear_eq_iff ha (one_add_ne_zero_of_sq_eq_neg_three h2 hα),
    f34_d2_linear_eq_iff ha (one_sub_ne_zero_of_sq_eq_neg_three h2 hβ),
    f34_d2_linear_eq_iff ha (one_add_ne_zero_of_sq_eq_neg_three h2 hβ)]
  tauto

/-- Permutation characterization of `permPolyF3` over `GaloisField p (3 * m)` ($p$ odd, $q = p^m$)
when $q \equiv 1 \pmod 3$: there exist $\alpha, \beta \in \mathbb{F}_{q^3}$ with
$\alpha^2 = \beta^2 = -3$ such that `permPolyF3 p m s a` is a permutation polynomial if and only if
$a$ avoids the four associated equations and $\gcd(s, q - 1) = 1$. -/
theorem isPermutation_permPolyF3_iff_of_mod_three_eq_one {p m s : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hm : 0 < m) (hs : 0 < s) (hq : (p ^ m) % 3 = 1) {a : GaloisField p (3 * m)}
    (ha : a ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1)) :
    ∃ α β : GaloisField p (3 * m), α ^ 2 = -3 ∧ β ^ 2 = -3 ∧
      ((permPolyF3 p m s a).IsPermutation ↔
        a ^ (p ^ m + 1) - 2 / (1 + α) * a ^ (p ^ m) + (1 - α) / (1 + α) ≠ 0 ∧
          a ^ (p ^ m + 1) - 2 / (1 - α) * a ^ (p ^ m) + (1 + α) / (1 - α) ≠ 0 ∧
          a ^ (p ^ m + 1) - 2 / (1 + β) * a + (1 - β) / (1 + β) ≠ 0 ∧
          a ^ (p ^ m + 1) - 2 / (1 - β) * a + (1 + β) / (1 - β) ≠ 0 ∧
          s.Coprime (p ^ m - 1)) := by
  obtain ⟨α, hα⟩ := exists_sq_eq_neg_three_of_mod_three_eq_one hm hq
  exact ⟨α, α, hα, hα, isPermutation_permPolyF3_iff_of_sq_eq_neg_three hp2 hm hs ha hα hα⟩

/-- Permutation characterization of `permPolyF3` over `GaloisField p (3 * m)` ($p$ odd, $q = p^m$)
when $q \equiv 2 \pmod 3$: `permPolyF3 p m s a` is a permutation polynomial if and only if
$a \neq 1$ and $\gcd(s, q - 1) = 1$. -/
theorem isPermutation_permPolyF3_iff_of_mod_three_eq_two {p m s : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hm : 0 < m) (hs : 0 < s) (hq : (p ^ m) % 3 = 2) {a : GaloisField p (3 * m)}
    (ha : a ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1)) :
    (permPolyF3 p m s a).IsPermutation ↔ a ≠ 1 ∧ s.Coprime (p ^ m - 1) := by
  have h2 : (2 : GaloisField p (3 * m)) ≠ 0 := cast_two_ne_zero_galoisField hp2
  have hnsq : ¬ IsSquare (-3 : GaloisField p (3 * m)) :=
    not_isSquare_neg_three_of_mod_three_eq_two hp2 hm hq
  rw [permPolyF3_eq_localMethodPoly hm s ha,
    isPermutation_cubicLocalMethod_iff hm hs ha (pow_mem_unitCircle ha _),
    ne_eq, ne_eq, det_cubicD1_f3_eq_zero_iff ha, det_cubicD2_f3_eq_zero_iff ha,
    oddQuadForm_eq_zero_iff_of_not_isSquare_neg_three h2 hnsq,
    oddQuadForm_eq_zero_iff_of_not_isSquare_neg_three h2 hnsq,
    pow_q_eq_one_iff ha, pow_sq_eq_one_iff ha]
  tauto

/-- Repaired permutation characterization of `permPolyF4` over `GaloisField p (3 * m)` ($q = p^m$)
when $q \equiv 0 \pmod 3$: `permPolyF4 p m s a` is a permutation polynomial if and only if both
$a^{q + 1} + a + 1 \neq 0$ and $a^{q + 1} + a^q + 1 \neq 0$, together with $\gcd(s, q - 1) = 1$. -/
theorem isPermutation_permPolyF4_iff_of_mod_three_eq_zero {p m s : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hs : 0 < s) (hq : (p ^ m) % 3 = 0) {a : GaloisField p (3 * m)}
    (ha : a ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1)) :
    (permPolyF4 p m s a).IsPermutation ↔
      a ^ (p ^ m + 1) + a + 1 ≠ 0 ∧
        a ^ (p ^ m + 1) + a ^ (p ^ m) + 1 ≠ 0 ∧
        s.Coprime (p ^ m - 1) := by
  have h3 : (3 : GaloisField p (3 * m)) = 0 := cast_three_eq_zero_of_mod_three_eq_zero hq
  rw [permPolyF4_eq_localMethodPoly hm s ha,
    isPermutation_cubicLocalMethod_iff hm hs ha (pow_mem_unitCircle ha _),
    ne_eq, ne_eq, det_cubicD1_f4_eq_zero_iff ha, det_cubicD2_f4_eq_zero_iff ha,
    f34_char3_d1_iff ha h3, f34_char3_d2_iff ha h3]
  tauto

/-- Counterexample in `GaloisField 3 3` ($p = 3$, $m = 1$, $q = 3$, $s = 3$) showing that excluding
only $a^{q + 1} + a + 1 = 0$ together with $\gcd(s, q - 1) = 1$ does not guarantee that
`permPolyF4` is a permutation polynomial: any root $a$ of $X^3 - X^2 - X - 1$ lies in $\mu_{13}$,
satisfies $a^4 + a + 1 \neq 0$ and $\gcd(3, 2) = 1$, yet satisfies $a^4 + a^3 + 1 = 0$, so
$\det D_1 = 0$ and `permPolyF4 3 1 3 a` is not a permutation polynomial. -/
theorem exists_counterexample_permPolyF4_mod_three_eq_zero :
    ∃ a ∈ unitCircle (GaloisField 3 (3 * 1)) ((3 ^ 1) ^ 2 + 3 ^ 1 + 1),
      a ^ (3 ^ 1 + 1) + a + 1 ≠ 0 ∧
        Nat.Coprime 3 (3 ^ 1 - 1) ∧
        ¬ (permPolyF4 3 1 3 a).IsPermutation := by
  let K := GaloisField 3 (3 * 1)
  have _ : Fintype K := Fintype.ofFinite _
  have hcard : Fintype.card K = 3 ^ 3 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 3 (by decide)
  have _ : Polynomial.IsSplittingField (ZMod 3) K (X ^ (3 ^ 3) - X) :=
    FiniteField.isSplittingField_of_card_eq 3 3 hcard
  have hsplits27 : ((X ^ 27 - X : K[X])).Splits := by
    have hmap : Polynomial.map (algebraMap (ZMod 3) K) (X ^ (3 ^ 3) - X) =
        (X ^ 27 - X : K[X]) := by
      simp [Polynomial.map_sub, Polynomial.map_pow]
    rw [← hmap]
    exact Polynomial.IsSplittingField.splits K (X ^ (3 ^ 3) - X : (ZMod 3)[X])
  let g : K[X] := X ^ 3 - X ^ 2 - X - 1
  let qpoly : K[X] := X ^ 10 + X ^ 9 - X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 - X ^ 3 - X + 1
  have h3p : (3 : K[X]) = 0 := CharP.cast_eq_zero _ 3
  have h13 : X ^ 13 - 1 = g * qpoly := by
    dsimp only [g, qpoly]
    linear_combination (X ^ 11 + X ^ 7 + X ^ 6 - X ^ 3) * h3p
  have h27 : X ^ 27 - X = g * (qpoly * (X ^ 14 + X)) := by
    calc
      X ^ 27 - X = (X ^ 13 - 1) * (X ^ 14 + X) := by ring
      _ = g * (qpoly * (X ^ 14 + X)) := by rw [h13, mul_assoc]
  have h27_ne : (X ^ 27 - X : K[X]) ≠ 0 := by
    intro h
    have hc := congrArg (fun P : K[X] ↦ P.coeff 27) h
    simp [coeff_X] at hc
  have hgsplits : g.Splits := hsplits27.of_dvd h27_ne ⟨qpoly * (X ^ 14 + X), h27⟩
  have hgdeg : g.degree ≠ 0 := by
    have hc3 : g.coeff 3 = 1 := by
      dsimp only [g]
      simp [coeff_X, coeff_one]
    have hle : (3 : WithBot ℕ) ≤ g.degree :=
      Polynomial.le_degree_of_ne_zero (by rw [hc3]; exact one_ne_zero)
    intro h0
    rw [h0] at hle
    exact absurd hle (by decide)
  obtain ⟨a, ha_root⟩ := hgsplits.exists_eval_eq_zero hgdeg
  have ha3 : a ^ 3 - a ^ 2 - a - 1 = 0 := by
    simpa [g] using ha_root
  have h3k : (3 : K) = 0 := CharP.cast_eq_zero _ 3
  have h2k : (2 : K) ≠ 0 := cast_two_ne_zero_galoisField (by decide)
  have ha_mem : a ∈ unitCircle K ((3 ^ 1) ^ 2 + 3 ^ 1 + 1) := by
    rw [mem_unitCircle, show (3 ^ 1) ^ 2 + 3 ^ 1 + 1 = 13 by norm_num]
    have h13_eval := congrArg (Polynomial.eval a) h13
    simp only [eval_sub, eval_pow, eval_X, eval_one, eval_mul, ha_root, zero_mul] at h13_eval
    exact sub_eq_zero.mp h13_eval
  have ha43 : a ^ 4 + a ^ 3 + 1 = 0 := by
    linear_combination (a - 1) * ha3 + a ^ 3 * h3k
  have ha41 : a ^ 4 + a + 1 ≠ 0 := by
    intro h
    have hcub : a * (a - 1) * (a + 1) = 0 := by linear_combination ha43 - h
    rcases mul_eq_zero.mp hcub with h01 | hm1
    · rcases mul_eq_zero.mp h01 with rfl | h1
      · apply one_ne_zero (α := K)
        linear_combination -ha3
      · have ha1 : a = 1 := sub_eq_zero.mp h1
        subst ha1
        exact h2k (by linear_combination -ha3)
    · have ham1 : a = -1 := eq_neg_of_add_eq_zero_left hm1
      subst ham1
      exact h2k (by linear_combination -ha3)
  refine ⟨a, ha_mem, by simpa using ha41, by decide, ?_⟩
  rw [isPermutation_permPolyF4_iff_of_mod_three_eq_zero (by decide) (by decide) (by decide) ha_mem]
  rintro ⟨_, hbad, _⟩
  exact hbad (by simpa using ha43)

/-- Permutation characterization of `permPolyF4` over `GaloisField p (3 * m)` ($p$ odd, $q = p^m$)
given explicit square roots $\alpha, \beta \in \mathbb{F}_{q^3}$ of $-3$: `permPolyF4 p m s a` is a
permutation polynomial if and only if $a$ avoids the four associated degree-$(q + 1)$ equations and
$\gcd(s, q - 1) = 1$. -/
theorem isPermutation_permPolyF4_iff_of_sq_eq_neg_three {p m s : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hm : 0 < m) (hs : 0 < s) {a α β : GaloisField p (3 * m)}
    (ha : a ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1))
    (hα : α ^ 2 = -3) (hβ : β ^ 2 = -3) :
    (permPolyF4 p m s a).IsPermutation ↔
      a ^ (p ^ m + 1) - 2 / (1 + α) * a ^ (p ^ m) + (1 - α) / (1 + α) ≠ 0 ∧
        a ^ (p ^ m + 1) - 2 / (1 - α) * a ^ (p ^ m) + (1 + α) / (1 - α) ≠ 0 ∧
        a ^ (p ^ m + 1) - 2 / (1 + β) * a + (1 - β) / (1 + β) ≠ 0 ∧
        a ^ (p ^ m + 1) - 2 / (1 - β) * a + (1 + β) / (1 - β) ≠ 0 ∧
        s.Coprime (p ^ m - 1) := by
  have h2 : (2 : GaloisField p (3 * m)) ≠ 0 := cast_two_ne_zero_galoisField hp2
  rw [permPolyF4_eq_localMethodPoly hm s ha,
    isPermutation_cubicLocalMethod_iff hm hs ha (pow_mem_unitCircle ha _),
    ne_eq, ne_eq, det_cubicD1_f4_eq_zero_iff ha, det_cubicD2_f4_eq_zero_iff ha,
    oddQuadForm_eq_zero_iff_of_sq_eq_neg_three h2 hα,
    oddQuadForm_eq_zero_iff_of_sq_eq_neg_three h2 hβ,
    f34_d1_linear_eq_iff ha (one_sub_ne_zero_of_sq_eq_neg_three h2 hα),
    f34_d1_linear_eq_iff ha (one_add_ne_zero_of_sq_eq_neg_three h2 hα),
    f34_d2_linear_eq_iff ha (one_sub_ne_zero_of_sq_eq_neg_three h2 hβ),
    f34_d2_linear_eq_iff ha (one_add_ne_zero_of_sq_eq_neg_three h2 hβ)]
  tauto

/-- Permutation characterization of `permPolyF4` over `GaloisField p (3 * m)` ($p$ odd, $q = p^m$)
when $q \equiv 1 \pmod 3$: there exist $\alpha, \beta \in \mathbb{F}_{q^3}$ with
$\alpha^2 = \beta^2 = -3$ such that `permPolyF4 p m s a` is a permutation polynomial if and only if
$a$ avoids the four associated equations and $\gcd(s, q - 1) = 1$. -/
theorem isPermutation_permPolyF4_iff_of_mod_three_eq_one {p m s : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hm : 0 < m) (hs : 0 < s) (hq : (p ^ m) % 3 = 1) {a : GaloisField p (3 * m)}
    (ha : a ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1)) :
    ∃ α β : GaloisField p (3 * m), α ^ 2 = -3 ∧ β ^ 2 = -3 ∧
      ((permPolyF4 p m s a).IsPermutation ↔
        a ^ (p ^ m + 1) - 2 / (1 + α) * a ^ (p ^ m) + (1 - α) / (1 + α) ≠ 0 ∧
          a ^ (p ^ m + 1) - 2 / (1 - α) * a ^ (p ^ m) + (1 + α) / (1 - α) ≠ 0 ∧
          a ^ (p ^ m + 1) - 2 / (1 + β) * a + (1 - β) / (1 + β) ≠ 0 ∧
          a ^ (p ^ m + 1) - 2 / (1 - β) * a + (1 + β) / (1 - β) ≠ 0 ∧
          s.Coprime (p ^ m - 1)) := by
  obtain ⟨α, hα⟩ := exists_sq_eq_neg_three_of_mod_three_eq_one hm hq
  exact ⟨α, α, hα, hα, isPermutation_permPolyF4_iff_of_sq_eq_neg_three hp2 hm hs ha hα hα⟩

/-- Permutation characterization of `permPolyF4` over `GaloisField p (3 * m)` ($p$ odd, $q = p^m$)
when $q \equiv 2 \pmod 3$: `permPolyF4 p m s a` is a permutation polynomial if and only if
$a \neq 1$ and $\gcd(s, q - 1) = 1$. -/
theorem isPermutation_permPolyF4_iff_of_mod_three_eq_two {p m s : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hm : 0 < m) (hs : 0 < s) (hq : (p ^ m) % 3 = 2) {a : GaloisField p (3 * m)}
    (ha : a ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1)) :
    (permPolyF4 p m s a).IsPermutation ↔ a ≠ 1 ∧ s.Coprime (p ^ m - 1) := by
  have h2 : (2 : GaloisField p (3 * m)) ≠ 0 := cast_two_ne_zero_galoisField hp2
  have hnsq : ¬ IsSquare (-3 : GaloisField p (3 * m)) :=
    not_isSquare_neg_three_of_mod_three_eq_two hp2 hm hq
  rw [permPolyF4_eq_localMethodPoly hm s ha,
    isPermutation_cubicLocalMethod_iff hm hs ha (pow_mem_unitCircle ha _),
    ne_eq, ne_eq, det_cubicD1_f4_eq_zero_iff ha, det_cubicD2_f4_eq_zero_iff ha,
    oddQuadForm_eq_zero_iff_of_not_isSquare_neg_three h2 hnsq,
    oddQuadForm_eq_zero_iff_of_not_isSquare_neg_three h2 hnsq,
    pow_q_eq_one_iff ha, pow_sq_eq_one_iff ha]
  tauto

end ClassesF3F4

/-! ### 4. Arbitrary-Characteristic Permutation Classes $f_5$ and $f_6$ -/

section ClassesF5F6

private lemma det_f5_factor {R : Type*} [CommRing R] (x y : R) :
    (x - 1) * (x ^ 2 * y ^ 2 - 1) - (x ^ 2 - 1) * (x * y - 1) =
      x * (x - 1) * (y - 1) * (x * y - 1) := by
  ring

/-- Permutation characterization of `permPolyF5` over `GaloisField p (3 * m)` ($q = p^m$) for an
arbitrary prime $p$: `permPolyF5 p m s a` is a permutation polynomial if and only if $a \neq 1$ and
$\gcd(s, q - 1) = 1$. -/
theorem isPermutation_permPolyF5_iff {p m s : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hs : 0 < s) {a : GaloisField p (3 * m)}
    (ha : a ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1)) :
    (permPolyF5 p m s a).IsPermutation ↔ a ≠ 1 ∧ s.Coprime (p ^ m - 1) := by
  set q := p ^ m
  have ha0 : a ≠ 0 := ne_zero_of_mem_cubicUnitCircle ha
  have haq0 : a ^ q ≠ 0 := pow_ne_zero q ha0
  have hd1 : (FiniteField.localMethodD1 q 3 ![a, a ^ 2, 1] 1 ![1, 1, s]).det =
      a ^ q * (a ^ q - 1) * (a ^ (q ^ 2) - 1) * (a ^ q * a ^ (q ^ 2) - 1) := by
    rw [det_cubicD1, ← pow_mul a 2 q, mul_comm 2 q, pow_mul, ← pow_mul a 2 (q + q ^ 2),
      mul_comm 2 (q + q ^ 2), pow_mul, pow_add a q (q ^ 2), mul_pow]
    exact det_f5_factor (a ^ q) (a ^ (q ^ 2))
  have hd2 : (FiniteField.localMethodD2 q 3 ![a, a ^ 2, 1]).det =
      a * (a - 1) * (a ^ (q ^ 2) - 1) * (a * a ^ (q ^ 2) - 1) := by
    rw [det_cubicD2, ← pow_mul a 2 (1 + q ^ 2), mul_comm 2 (1 + q ^ 2), pow_mul,
      pow_add a 1 (q ^ 2), pow_one, mul_pow]
    exact det_f5_factor a (a ^ (q ^ 2))
  rw [permPolyF5_eq_localMethodPoly hm s a,
    isPermutation_cubicLocalMethod_iff hm hs ha (pow_mem_unitCircle ha 2),
    hd1, hd2]
  have hne1 : a ^ q - 1 ≠ 0 ↔ a ≠ 1 := by
    rw [ne_eq, sub_eq_zero, pow_q_eq_one_iff ha]
  have hne2 : a ^ (q ^ 2) - 1 ≠ 0 ↔ a ≠ 1 := by
    rw [ne_eq, sub_eq_zero, pow_sq_eq_one_iff ha]
  have hne3 : a ^ q * a ^ (q ^ 2) - 1 ≠ 0 ↔ a ≠ 1 := by
    rw [← pow_add, ne_eq, sub_eq_zero, pow_add_sq_eq_one_iff ha]
  have hne4 : a * a ^ (q ^ 2) - 1 ≠ 0 ↔ a ≠ 1 := by
    rw [← pow_succ', add_comm (q ^ 2) 1, ne_eq, sub_eq_zero, pow_one_add_sq_eq_one_iff ha]
  simp only [mul_ne_zero_iff, hne1, hne2, hne3, hne4]
  exact ⟨fun h ↦ ⟨h.2.1.1.2, h.1⟩, fun ⟨ha1, hcop⟩ ↦
    ⟨hcop, ⟨⟨⟨haq0, ha1⟩, ha1⟩, ha1⟩, ⟨⟨⟨ha0, sub_ne_zero.mpr ha1⟩, ha1⟩, ha1⟩⟩⟩

/-- Permutation characterization of `permPolyF6` over `GaloisField p (3 * m)` ($q = p^m$) for an
arbitrary prime $p$: `permPolyF6 p m s a` is a permutation polynomial if and only if $a \neq 1$ and
$\gcd(s, q - 1) = 1$. -/
theorem isPermutation_permPolyF6_iff {p m s : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hs : 0 < s) {a : GaloisField p (3 * m)}
    (ha : a ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1)) :
    (permPolyF6 p m s a).IsPermutation ↔ a ≠ 1 ∧ s.Coprime (p ^ m - 1) := by
  set q := p ^ m
  have hall : a * a ^ q * a ^ (q ^ 2) = 1 := cubic_mul_all ha
  have hbq : (a ^ (q + q ^ 2)) ^ q = a * a ^ (q ^ 2) := by
    rw [pow_add a q (q ^ 2), mul_pow, cubic_pow_q_pow_q, cubic_pow_sq_pow_q ha, mul_comm a]
  have hbqq2 : (a ^ (q + q ^ 2)) ^ (q + q ^ 2) = a := by
    rw [← inv_eq_pow_add_sq ha, inv_pow, ← inv_eq_pow_add_sq ha, inv_inv]
  have hb1q2 : (a ^ (q + q ^ 2)) ^ (1 + q ^ 2) = a ^ q := by
    rw [← inv_eq_pow_add_sq ha, inv_pow, pow_one_add_sq_eq_inv_pow ha, inv_inv]
  have hd1 : (FiniteField.localMethodD1 q 3 ![a, a ^ (q + q ^ 2), 1] 1 ![1, 1, s]).det =
      (1 - a) * (a ^ q - 1) * (a ^ (q ^ 2) - 1) := by
    rw [det_cubicD1, hbq, hbqq2, pow_add a q (q ^ 2)]
    linear_combination (1 - a ^ (q ^ 2)) * hall
  have hd2 : (FiniteField.localMethodD2 q 3 ![a, a ^ (q + q ^ 2), 1]).det =
      (1 - a) * (a ^ q - 1) * (a ^ (q ^ 2) - 1) := by
    rw [det_cubicD2, hb1q2, pow_add a q (q ^ 2), pow_add a 1 (q ^ 2), pow_one]
    linear_combination (1 - a ^ (q ^ 2)) * hall
  rw [permPolyF6_eq_localMethodPoly hm s ha,
    isPermutation_cubicLocalMethod_iff hm hs ha (pow_mem_unitCircle ha _),
    hd1, hd2]
  have hne1 : 1 - a ≠ 0 ↔ a ≠ 1 := by
    rw [ne_eq, sub_eq_zero, eq_comm]
  have hne2 : a ^ q - 1 ≠ 0 ↔ a ≠ 1 := by
    rw [ne_eq, sub_eq_zero, pow_q_eq_one_iff ha]
  have hne3 : a ^ (q ^ 2) - 1 ≠ 0 ↔ a ≠ 1 := by
    rw [ne_eq, sub_eq_zero, pow_sq_eq_one_iff ha]
  simp only [mul_ne_zero_iff, hne1, hne2, hne3]
  tauto

end ClassesF5F6

/-! ### 5. Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

private lemma exists_mem_cubicUnitCircle_eval_ne_zero {p m : ℕ} [Fact p.Prime] (hm : 0 < m)
    {P : (GaloisField p (3 * m))[X]} (hP0 : P ≠ 0)
    (hdeg : P.natDegree < (p ^ m) ^ 2 + p ^ m + 1) :
    ∃ a ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1), P.eval a ≠ 0 := by
  let S := unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1)
  have _ : Fintype (GaloisField p (3 * m)) := Fintype.ofFinite _
  classical
  let Sf : Finset (GaloisField p (3 * m)) := Finset.univ.filter (· ∈ S)
  have hcardSf : Sf.card = (p ^ m) ^ 2 + p ^ m + 1 := by
    have h1 : Sf.card = Nat.card S := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact h1.trans (natCard_cubicUnitCircle p hm)
  by_contra h
  push Not at h
  have hsub : Sf ⊆ P.roots.toFinset := by
    intro a ha
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0]
    exact h a (Finset.mem_filter.mp ha).2
  have hle : Sf.card ≤ P.natDegree :=
    calc
      Sf.card ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
      _ ≤ P.natDegree := Polynomial.card_roots' P
  omega

private lemma exists_valid_param_galoisField_three_three :
    ∃ a ∈ unitCircle (GaloisField 3 (3 * 1)) ((3 ^ 1) ^ 2 + 3 ^ 1 + 1),
      a ^ (3 ^ 1 + 1) + a + 1 ≠ 0 ∧ a ^ (3 ^ 1 + 1) + a ^ (3 ^ 1) + 1 ≠ 0 := by
  let K := GaloisField 3 (3 * 1)
  let P₁ : K[X] := X ^ 4 + X + 1
  let P₂ : K[X] := X ^ 4 + X ^ 3 + 1
  have hP₁ : P₁.Monic := by
    dsimp only [P₁]
    have hdeg1 : (X + 1 : K[X]).degree < (X ^ 4 : K[X]).degree := by
      compute_degree!
    simpa [add_assoc] using (Polynomial.monic_X_pow 4).add_of_left hdeg1
  have hP₂ : P₂.Monic := by
    dsimp only [P₂]
    have hdeg2 : (X ^ 3 + 1 : K[X]).degree < (X ^ 4 : K[X]).degree := by
      compute_degree!
    simpa [add_assoc] using (Polynomial.monic_X_pow 4).add_of_left hdeg2
  have hP_monic : (P₁ * P₂).Monic := hP₁.mul hP₂
  have hdeg : (P₁ * P₂).natDegree < (3 ^ 1) ^ 2 + 3 ^ 1 + 1 := by
    have h1 : P₁.natDegree ≤ 4 := by dsimp only [P₁]; compute_degree!
    have h2 : P₂.natDegree ≤ 4 := by dsimp only [P₂]; compute_degree!
    have hmul : (P₁ * P₂).natDegree ≤ P₁.natDegree + P₂.natDegree := Polynomial.natDegree_mul_le
    omega
  obtain ⟨a, ha, heval⟩ := exists_mem_cubicUnitCircle_eval_ne_zero (p := 3) (m := 1) (by decide)
    hP_monic.ne_zero hdeg
  rw [eval_mul, mul_ne_zero_iff] at heval
  exact ⟨a, ha, by simpa [P₁] using heval.1, by simpa [P₂] using heval.2⟩

/-- Non-vacuity witness in characteristic $3$ ($q = 3$, $s = 3$): `permPolyF2 3 1 3` permutes
`GaloisField 3 3` for some $a \in \mu_{13}$. -/
theorem exists_isPermutation_permPolyF2_galoisField_three_three :
    ∃ a ∈ unitCircle (GaloisField 3 (3 * 1)) ((3 ^ 1) ^ 2 + 3 ^ 1 + 1),
      (permPolyF2 3 1 3 a).IsPermutation := by
  obtain ⟨a, ha, h1, h2⟩ := exists_valid_param_galoisField_three_three
  exact ⟨a, ha, (isPermutation_permPolyF2_iff_of_mod_three_eq_zero (by decide) (by decide)
    (by decide) ha).mpr ⟨h1, h2, by decide⟩⟩

/-- Non-vacuity witness in characteristic $3$ ($q = 3$, $s = 3$): `permPolyF3 3 1 3` permutes
`GaloisField 3 3` for some $a \in \mu_{13}$. -/
theorem exists_isPermutation_permPolyF3_galoisField_three_three :
    ∃ a ∈ unitCircle (GaloisField 3 (3 * 1)) ((3 ^ 1) ^ 2 + 3 ^ 1 + 1),
      (permPolyF3 3 1 3 a).IsPermutation := by
  obtain ⟨a, ha, h1, h2⟩ := exists_valid_param_galoisField_three_three
  exact ⟨a, ha, (isPermutation_permPolyF3_iff_of_mod_three_eq_zero (by decide) (by decide)
    (by decide) ha).mpr ⟨h2, h1, by decide⟩⟩

/-- Non-vacuity witness in characteristic $3$ ($q = 3$, $s = 3$): `permPolyF4 3 1 3` permutes
`GaloisField 3 3` for some $a \in \mu_{13}$. -/
theorem exists_isPermutation_permPolyF4_galoisField_three_three :
    ∃ a ∈ unitCircle (GaloisField 3 (3 * 1)) ((3 ^ 1) ^ 2 + 3 ^ 1 + 1),
      (permPolyF4 3 1 3 a).IsPermutation := by
  obtain ⟨a, ha, h1, h2⟩ := exists_valid_param_galoisField_three_three
  exact ⟨a, ha, (isPermutation_permPolyF4_iff_of_mod_three_eq_zero (by decide) (by decide)
    (by decide) ha).mpr ⟨h1, h2, by decide⟩⟩

private theorem exists_isPermutation_permPolyF2_galoisField_seven_three_aux
    (hp7 : Fact (Nat.Prime 7)) :
    ∃ a ∈ unitCircle (GaloisField 7 (3 * 1)) ((7 ^ 1) ^ 2 + 7 ^ 1 + 1),
      (permPolyF2 7 1 5 a).IsPermutation := by
  let _ := hp7
  let K := GaloisField 7 (3 * 1)
  obtain ⟨α, hα⟩ := exists_sq_eq_neg_three_of_mod_three_eq_one (p := 7) (m := 1)
    (by decide) (by decide)
  have h2 : (2 : K) ≠ 0 := cast_two_ne_zero_galoisField (by decide)
  let P₁ : K[X] := X ^ 8 + C ((1 + α) / (1 - α)) * X - C (2 / (1 - α))
  let P₂ : K[X] := X ^ 8 + C ((1 - α) / (1 + α)) * X - C (2 / (1 + α))
  let P₃ : K[X] := C 2 * X ^ 8 - C (1 - α) * X ^ 7 - C (1 + α)
  let P₄ : K[X] := C 2 * X ^ 8 - C (1 + α) * X ^ 7 - C (1 - α)
  have hne : ∀ (c₂ c₁ c₀ : K) (k : ℕ), c₂ ≠ 0 → k < 8 →
      (C c₂ * X ^ 8 + C c₁ * X ^ k + C c₀ : K[X]) ≠ 0 := by
    intro c₂ c₁ c₀ k hc₂ hk hzero
    have hc := congrArg (fun P : K[X] ↦ P.coeff 8) hzero
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, ↓reduceIte, mul_one, hk.ne', mul_zero,
      add_zero, coeff_C_succ, coeff_zero] at hc
    exact hc₂ hc
  have hP₁ : P₁ ≠ 0 := by
    have := hne 1 ((1 + α) / (1 - α)) (-(2 / (1 - α))) 1 one_ne_zero (by decide)
    convert this using 1
    dsimp only [P₁]
    simp [sub_eq_add_neg]
  have hP₂ : P₂ ≠ 0 := by
    have := hne 1 ((1 - α) / (1 + α)) (-(2 / (1 + α))) 1 one_ne_zero (by decide)
    convert this using 1
    dsimp only [P₂]
    simp [sub_eq_add_neg]
  have hP₃ : P₃ ≠ 0 := by
    have := hne 2 (-(1 - α)) (-(1 + α)) 7 h2 (by decide)
    convert this using 1
    dsimp only [P₃]
    simp [map_neg, sub_eq_add_neg, add_assoc]; ring
  have hP₄ : P₄ ≠ 0 := by
    have := hne 2 (-(1 + α)) (-(1 - α)) 7 h2 (by decide)
    convert this using 1
    dsimp only [P₄]
    simp [map_neg, sub_eq_add_neg, add_assoc]; ring
  have hP0 : P₁ * P₂ * P₃ * P₄ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hP₁ hP₂) hP₃) hP₄
  have hdeg : (P₁ * P₂ * P₃ * P₄).natDegree < (7 ^ 1) ^ 2 + 7 ^ 1 + 1 := by
    have d1 : P₁.natDegree ≤ 8 := by dsimp only [P₁]; compute_degree!
    have d2 : P₂.natDegree ≤ 8 := by dsimp only [P₂]; compute_degree!
    have d3 : P₃.natDegree ≤ 8 := by dsimp only [P₃]; compute_degree!
    have d4 : P₄.natDegree ≤ 8 := by dsimp only [P₄]; compute_degree!
    have m1 := Polynomial.natDegree_mul_le (p := P₁ * P₂ * P₃) (q := P₄)
    have m2 := Polynomial.natDegree_mul_le (p := P₁ * P₂) (q := P₃)
    have m3 := Polynomial.natDegree_mul_le (p := P₁) (q := P₂)
    omega
  obtain ⟨a, ha, heval⟩ := exists_mem_cubicUnitCircle_eval_ne_zero (p := 7) (m := 1)
    (by decide) hP0 hdeg
  simp only [eval_mul, mul_ne_zero_iff] at heval
  rcases heval with ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩
  refine ⟨a, ha, (isPermutation_permPolyF2_iff_of_sq_eq_neg_three (by decide) (by decide)
    (by decide) ha hα hα).mpr ⟨?_, ?_, ?_, ?_, by decide⟩⟩
  · simpa [P₁] using e1
  · simpa [P₂] using e2
  · simpa [P₃] using e3
  · simpa [P₄] using e4

/-- Non-vacuity witness in the $q \equiv 1 \pmod 3$ regime ($p = 7$, $m = 1$, $s = 5$):
`permPolyF2 7 1 5` permutes `GaloisField 7 3` for some $a \in \mu_{57}$. -/
theorem exists_isPermutation_permPolyF2_galoisField_seven_three :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    ∃ a ∈ unitCircle (GaloisField 7 (3 * 1)) ((7 ^ 1) ^ 2 + 7 ^ 1 + 1),
      (permPolyF2 7 1 5 a).IsPermutation := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact exists_isPermutation_permPolyF2_galoisField_seven_three_aux ⟨by decide⟩

private theorem exists_isPermutation_permPolyF3_and_permPolyF4_galoisField_seven_three_aux
    (hp7 : Fact (Nat.Prime 7)) :
    ∃ a ∈ unitCircle (GaloisField 7 (3 * 1)) ((7 ^ 1) ^ 2 + 7 ^ 1 + 1),
      (permPolyF3 7 1 5 a).IsPermutation ∧ (permPolyF4 7 1 5 a).IsPermutation := by
  let _ := hp7
  let K := GaloisField 7 (3 * 1)
  obtain ⟨α, hα⟩ := exists_sq_eq_neg_three_of_mod_three_eq_one (p := 7) (m := 1)
    (by decide) (by decide)
  let P₁ : K[X] := X ^ 8 - C (2 / (1 + α)) * X ^ 7 + C ((1 - α) / (1 + α))
  let P₂ : K[X] := X ^ 8 - C (2 / (1 - α)) * X ^ 7 + C ((1 + α) / (1 - α))
  let P₃ : K[X] := X ^ 8 - C (2 / (1 + α)) * X + C ((1 - α) / (1 + α))
  let P₄ : K[X] := X ^ 8 - C (2 / (1 - α)) * X + C ((1 + α) / (1 - α))
  have hne : ∀ (c₁ c₀ : K) (k : ℕ), k < 8 →
      (X ^ 8 - C c₁ * X ^ k + C c₀ : K[X]) ≠ 0 := by
    intro c₁ c₀ k hk hzero
    have hc := congrArg (fun P : K[X] ↦ P.coeff 8) hzero
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hk.ne'] at hc
  have hP₁ : P₁ ≠ 0 := hne _ _ 7 (by decide)
  have hP₂ : P₂ ≠ 0 := hne _ _ 7 (by decide)
  have hP₃ : P₃ ≠ 0 := by simpa [P₃] using hne (2 / (1 + α)) ((1 - α) / (1 + α)) 1 (by decide)
  have hP₄ : P₄ ≠ 0 := by simpa [P₄] using hne (2 / (1 - α)) ((1 + α) / (1 - α)) 1 (by decide)
  have hP0 : P₁ * P₂ * P₃ * P₄ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hP₁ hP₂) hP₃) hP₄
  have hdeg : (P₁ * P₂ * P₃ * P₄).natDegree < (7 ^ 1) ^ 2 + 7 ^ 1 + 1 := by
    have d1 : P₁.natDegree ≤ 8 := by dsimp only [P₁]; compute_degree!
    have d2 : P₂.natDegree ≤ 8 := by dsimp only [P₂]; compute_degree!
    have d3 : P₃.natDegree ≤ 8 := by dsimp only [P₃]; compute_degree!
    have d4 : P₄.natDegree ≤ 8 := by dsimp only [P₄]; compute_degree!
    have m1 := Polynomial.natDegree_mul_le (p := P₁ * P₂ * P₃) (q := P₄)
    have m2 := Polynomial.natDegree_mul_le (p := P₁ * P₂) (q := P₃)
    have m3 := Polynomial.natDegree_mul_le (p := P₁) (q := P₂)
    omega
  obtain ⟨a, ha, heval⟩ := exists_mem_cubicUnitCircle_eval_ne_zero (p := 7) (m := 1)
    (by decide) hP0 hdeg
  simp only [eval_mul, mul_ne_zero_iff] at heval
  rcases heval with ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩
  have hcond :
      a ^ (7 ^ 1 + 1) - 2 / (1 + α) * a ^ (7 ^ 1) + (1 - α) / (1 + α) ≠ 0 ∧
        a ^ (7 ^ 1 + 1) - 2 / (1 - α) * a ^ (7 ^ 1) + (1 + α) / (1 - α) ≠ 0 ∧
        a ^ (7 ^ 1 + 1) - 2 / (1 + α) * a + (1 - α) / (1 + α) ≠ 0 ∧
        a ^ (7 ^ 1 + 1) - 2 / (1 - α) * a + (1 + α) / (1 - α) ≠ 0 ∧
        Nat.Coprime 5 (7 ^ 1 - 1) :=
    ⟨by simpa [P₁] using e1, by simpa [P₂] using e2, by simpa [P₃] using e3,
      by simpa [P₄] using e4, by decide⟩
  exact ⟨a, ha,
    (isPermutation_permPolyF3_iff_of_sq_eq_neg_three (by decide) (by decide)
      (by decide) ha hα hα).mpr hcond,
    (isPermutation_permPolyF4_iff_of_sq_eq_neg_three (by decide) (by decide)
      (by decide) ha hα hα).mpr hcond⟩

/-- Non-vacuity witness in the $q \equiv 1 \pmod 3$ regime ($p = 7$, $m = 1$, $s = 5$):
`permPolyF3 7 1 5` and `permPolyF4 7 1 5` both permute `GaloisField 7 3` for some
$a \in \mu_{57}$. -/
theorem exists_isPermutation_permPolyF3_and_permPolyF4_galoisField_seven_three :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    ∃ a ∈ unitCircle (GaloisField 7 (3 * 1)) ((7 ^ 1) ^ 2 + 7 ^ 1 + 1),
      (permPolyF3 7 1 5 a).IsPermutation ∧ (permPolyF4 7 1 5 a).IsPermutation := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact exists_isPermutation_permPolyF3_and_permPolyF4_galoisField_seven_three_aux ⟨by decide⟩

private theorem exists_isPermutation_odd_classes_galoisField_five_three_aux
    (hp5 : Fact (Nat.Prime 5)) :
    ∃ a ∈ unitCircle (GaloisField 5 (3 * 1)) ((5 ^ 1) ^ 2 + 5 ^ 1 + 1), a ≠ 1 ∧
      (permPolyF2 5 1 3 a).IsPermutation ∧
      (permPolyF3 5 1 3 a).IsPermutation ∧
      (permPolyF4 5 1 3 a).IsPermutation ∧
      (permPolyF5 5 1 3 a).IsPermutation ∧
      (permPolyF6 5 1 3 a).IsPermutation := by
  let _ := hp5
  obtain ⟨a, ha, ha1⟩ := exists_mem_cubicUnitCircle_ne_one 5 (m := 1) (by decide)
  exact ⟨a, ha, ha1,
    (isPermutation_permPolyF2_iff_of_mod_three_eq_two (by decide) (by decide)
      (by decide) (by decide) ha).mpr ⟨ha1, by decide⟩,
    (isPermutation_permPolyF3_iff_of_mod_three_eq_two (by decide) (by decide)
      (by decide) (by decide) ha).mpr ⟨ha1, by decide⟩,
    (isPermutation_permPolyF4_iff_of_mod_three_eq_two (by decide) (by decide)
      (by decide) (by decide) ha).mpr ⟨ha1, by decide⟩,
    (isPermutation_permPolyF5_iff (by decide) (by decide) ha).mpr ⟨ha1, by decide⟩,
    (isPermutation_permPolyF6_iff (by decide) (by decide) ha).mpr ⟨ha1, by decide⟩⟩

/-- Non-vacuity witness in the $q \equiv 2 \pmod 3$ regime ($p = 5$, $m = 1$, $s = 3$):
`permPolyF2 5 1 3`, `permPolyF3 5 1 3`, `permPolyF4 5 1 3`, `permPolyF5 5 1 3`, and
`permPolyF6 5 1 3` all permute `GaloisField 5 3` for any $a \in \mu_{31} \setminus \{1\}$. -/
theorem exists_isPermutation_odd_classes_galoisField_five_three :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ a ∈ unitCircle (GaloisField 5 (3 * 1)) ((5 ^ 1) ^ 2 + 5 ^ 1 + 1), a ≠ 1 ∧
      (permPolyF2 5 1 3 a).IsPermutation ∧
      (permPolyF3 5 1 3 a).IsPermutation ∧
      (permPolyF4 5 1 3 a).IsPermutation ∧
      (permPolyF5 5 1 3 a).IsPermutation ∧
      (permPolyF6 5 1 3 a).IsPermutation := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact exists_isPermutation_odd_classes_galoisField_five_three_aux ⟨by decide⟩

/-- Non-vacuity witness in characteristic $2$ ($p = 2$, $m = 1$, $s = 3$): `permPolyF5 2 1 3` and
`permPolyF6 2 1 3` both permute `GaloisField 2 3` for any $a \in \mu_7 \setminus \{1\}$. -/
theorem exists_isPermutation_permPolyF5_and_permPolyF6_galoisField_two_three :
    ∃ a ∈ unitCircle (GaloisField 2 (3 * 1)) ((2 ^ 1) ^ 2 + 2 ^ 1 + 1), a ≠ 1 ∧
      (permPolyF5 2 1 3 a).IsPermutation ∧ (permPolyF6 2 1 3 a).IsPermutation := by
  obtain ⟨a, ha, ha1⟩ := exists_mem_cubicUnitCircle_ne_one 2 (m := 1) (by decide)
  exact ⟨a, ha, ha1,
    (isPermutation_permPolyF5_iff (by decide) (by decide) ha).mpr ⟨ha1, by decide⟩,
    (isPermutation_permPolyF6_iff (by decide) (by decide) ha).mpr ⟨ha1, by decide⟩⟩

end NonVacuity

end Papers.arxiv_2407_12688
