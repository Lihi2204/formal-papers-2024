module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tapas Chatterjee, Karishan Kumar, "On
   characterization of prime divisors of the index of a quadrinomial", arXiv:2408.14524,
   https://arxiv.org/abs/2408.14524. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14524.MainTheorem
import Papers.arxiv_2408_14524.DiscriminantFormula
import TauCeti.NumberTheory.NumberField.Index.Discriminant

/-!
# Worked Examples and Intended-Domain Counterexamples (`arXiv:2408.14524v2`)

This module formalizes all four examples in Section 4 of Chatterjee and Kumar
(`arXiv:2408.14524v2`, lines 500–514) as well as concrete number-field counterexamples on
`AdjoinRoot` extensions satisfying every standing assumption of the paper ($n > 4$, $abc \neq 0$,
$n^2 = a k$, $\gcd(a, k) = 1$) for Errata 2, 3, and 4 (Erratum 1 is verified in
`DiscriminantFormula`):

1. **Section 4 Examples**:
   * `example_4_1`: $f(X) = X^6 + 4 X^5 + X + 3$, with $D(f) = 3^2 \cdot 7561 \cdot 15269$,
     $[\mathcal{O}_K : \mathbb{Z}[\theta]] = 3$, and $\mathcal{O}_K \neq \mathbb{Z}[\theta]$.
   * `example_4_2`: $f(X) = X^5 + X^4 + 3 X + 6$, with $D(f) = 3^3 \cdot 5 \cdot 18691$,
     $[\mathcal{O}_K : \mathbb{Z}[\theta]] = 1$, and $\mathcal{O}_K = \mathbb{Z}[\theta]$.
   * `example_4_3`: $f(X) = X^6 + 9 X^5 + 3 X + 18$, with
     $3 \mid [\mathcal{O}_K : \mathbb{Z}[\theta]]$ and $\mathcal{O}_K \neq \mathbb{Z}[\theta]$.
   * `example_4_4`: $f(X) = X^{30030} + 44100 X^{30029} + 143 X + 7507$, whose
     discriminant is not divisible by any prime $p \in \{2, 3, 5, 7, 11, 13, 7507\}$.
2. **Intended-domain counterexamples**:
   * `erratum_2_lemma_2_5_counterexample`: $(n, a, b, c, k, p) = (5, 25, 3, 84, 1, 3)$ for
     Lemma 2.5 and Theorem 1.2(3).
   * `erratum_3_prop_1_4_counterexample`: $(n, a, b, c, k, p) = (10, 100, 5, 15, 1, 3)$ for
     Proposition 1.4.
   * `erratum_4a_case6_sub1_counterexample`: $(n, a, b, c, k, p) = (10, 4, 2, 26, 25, 3)$ for
     Theorem 1.2(6)(I)(i).
   * `erratum_4b_case6_sub2_counterexample`: $(n, a, b, c, k, p) = (5, 1, 1, 17, 25, 5)$ for
     Theorem 1.2(6)(I)(ii).
   * `erratum_4c_case6_sub3_counterexample`: $(n, a, b, c, k, p) = (7, 1, 2, 11, 49, 5)$ for
     Theorem 1.2(6)(I)(iii).

## Main declarations

* `Papers.arxiv_2408_14524.example_4_1`,
  `Papers.arxiv_2408_14524.example_4_2`,
  `Papers.arxiv_2408_14524.example_4_3`,
  `Papers.arxiv_2408_14524.example_4_4`: Section 4 examples.
* `Papers.arxiv_2408_14524.erratum_2_lemma_2_5_counterexample`,
  `Papers.arxiv_2408_14524.erratum_3_prop_1_4_counterexample`,
  `Papers.arxiv_2408_14524.erratum_4a_case6_sub1_counterexample`,
  `Papers.arxiv_2408_14524.erratum_4b_case6_sub2_counterexample`,
  `Papers.arxiv_2408_14524.erratum_4c_case6_sub3_counterexample`: intended-domain counterexamples.

## Source correspondence

* Section 4 Examples (lines 502–514): `example_4_1`, `example_4_2`, `example_4_3`, `example_4_4`.
* Theorem 1.2(3) (`\label{th1}`, line 169) and Lemma 2.5 (`\label{L6}`, lines 268–282):
  `erratum_2_lemma_2_5_counterexample`.
* Proposition 1.4 (`\label{P1}`, lines 217–225): `erratum_3_prop_1_4_counterexample`.
* Theorem 1.2(6)(I)(i)–(iii) (`\label{th1}`, lines 185–195):
  `erratum_4a_case6_sub1_counterexample`, `erratum_4b_case6_sub2_counterexample`,
  `erratum_4c_case6_sub3_counterexample`.

## Formalization Notes

* Provides compiling number-field witnesses refuting the unedited statements of Lemma 2.5 /
  Theorem 1.2(3), Proposition 1.4, and Theorem 1.2(6)(I)(i)–(iii) on genuine `AdjoinRoot`
  extensions satisfying all standing assumptions of `arXiv:2408.14524v2`.
-/

public section

open scoped NumberField
open Polynomial TauCeti.NumberField

namespace Papers.arxiv_2408_14524

/-! ### 1. Irreducibility certificates for concrete quadrinomials -/

private theorem zmod2_poly_eq_of_sub {A B R : (ZMod 2)[X]}
    (h : A - B = (2 : (ZMod 2)[X]) * R) : A = B := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero ((ZMod 2)[X]) 2
  rw [h2, zero_mul] at h
  exact sub_eq_zero.mp h

private theorem zmod3_poly_eq_of_sub {A B R : (ZMod 3)[X]}
    (h : A - B = (3 : (ZMod 3)[X]) * R) : A = B := by
  have h3 : (3 : (ZMod 3)[X]) = 0 := CharP.cast_eq_zero ((ZMod 3)[X]) 3
  rw [h3, zero_mul] at h
  exact sub_eq_zero.mp h

private theorem zmod5_poly_eq_of_sub {A B R : (ZMod 5)[X]}
    (h : A - B = (5 : (ZMod 5)[X]) * R) : A = B := by
  have h5 : (5 : (ZMod 5)[X]) = 0 := CharP.cast_eq_zero ((ZMod 5)[X]) 5
  rw [h5, zero_mul] at h
  exact sub_eq_zero.mp h

private theorem zmod7_poly_eq_of_sub {A B R : (ZMod 7)[X]}
    (h : A - B = (7 : (ZMod 7)[X]) * R) : A = B := by
  have h7 : (7 : (ZMod 7)[X]) = 0 := CharP.cast_eq_zero ((ZMod 7)[X]) 7
  rw [h7, zero_mul] at h
  exact sub_eq_zero.mp h

private theorem zmod19_poly_eq_of_sub {A B R : (ZMod 19)[X]}
    (h : A - B = (19 : (ZMod 19)[X]) * R) : A = B := by
  have h19 : (19 : (ZMod 19)[X]) = 0 := CharP.cast_eq_zero ((ZMod 19)[X]) 19
  rw [h19, zero_mul] at h
  exact sub_eq_zero.mp h

/-- Irreducibility of `X^6 + 4 X^5 + X + 3` over `ℤ`. -/
theorem irr_quad_6_4_1_3 : Irreducible (quadrinomial 6 4 1 3) := by
  have h4 : ((4 : ℤ) : ZMod 2) = 0 := by decide
  have h1 : ((1 : ℤ) : ZMod 2) = 1 := by decide
  have h3 : ((3 : ℤ) : ZMod 2) = 1 := by decide
  refine irreducible_quadrinomial_of_irreducible_map (by omega) Nat.prime_two ?_
  have hP : (quadrinomial 6 4 1 3).map (Int.castRingHom (ZMod 2)) = X ^ 6 + X + 1 := by
    rw [map_quadrinomial, h4, h1, h3, C_0, C_1, zero_mul, one_mul, add_zero]
  rw [hP]
  have hp2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdeg : (X ^ 6 + X + 1 : (ZMod 2)[X]).natDegree = 6 := by
    compute_degree!
  refine irreducible_of_isCoprime_X_pow_sub_X _ (by omega) fun k hk ↦ ?_
  rw [hdeg] at hk
  fin_cases hk
  · refine ⟨1, 1 + X + X ^ 2 + X ^ 3 + X ^ 4, zmod2_poly_eq_of_sub (R := X ^ 6) ?_⟩
    ring
  · refine ⟨1 + X ^ 2 + X ^ 3, 1 + X + X ^ 4 + X ^ 5,
      zmod2_poly_eq_of_sub (R := X ^ 3 + X ^ 4 + X ^ 8 + X ^ 9) ?_⟩
    ring
  · refine ⟨1 + X + X ^ 3 + X ^ 4 + X ^ 6, X + X ^ 2 + X ^ 4,
      zmod2_poly_eq_of_sub (R := X + X ^ 4 + X ^ 6 + X ^ 7 + X ^ 9 + X ^ 10 + X ^ 12) ?_⟩
    ring

/-- Irreducibility of `X^5 + X^4 + 3 X + 6` over `ℤ`. -/
theorem irr_quad_5_1_3_6 : Irreducible (quadrinomial 5 1 3 6) := by
  have h1 : ((1 : ℤ) : ZMod 7) = 1 := by decide
  have h3 : ((3 : ℤ) : ZMod 7) = 3 := by decide
  have h6 : ((6 : ℤ) : ZMod 7) = 6 := by decide
  refine irreducible_quadrinomial_of_irreducible_map (by omega) (by decide : Nat.Prime 7) ?_
  have hP : (quadrinomial 5 1 3 6).map (Int.castRingHom (ZMod 7)) =
      X ^ 5 + X ^ 4 + 3 * X + 6 := by
    rw [map_quadrinomial, h1, h3, h6, C_1, one_mul]
    simp only [C_ofNat]
  rw [hP]
  set P : (ZMod 7)[X] := X ^ 5 + X ^ 4 + 3 * X + 6
  have hp7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hdeg : P.natDegree = 5 := by
    dsimp [P]
    compute_degree!
  refine irreducible_of_isCoprime_X_pow_sub_X P (by omega) fun k hk ↦ ?_
  rw [hdeg] at hk
  fin_cases hk
  · refine ⟨6 + 6 * X ^ 2 + 4 * X ^ 3 + 2 * X ^ 4 + 5 * X ^ 5, 4 + X + 2 * X ^ 3,
      zmod7_poly_eq_of_sub
        (R := 5 + 2 * X + 5 * X ^ 2 + 6 * X ^ 3 + 4 * X ^ 4 + 6 * X ^ 5 +
          3 * X ^ 6 + 2 * X ^ 7 + X ^ 8 + X ^ 9 + X ^ 10) ?_⟩
    dsimp [P]
    ring
  · have hd1 : P ∣ (X ^ 7 - (1 + 3 * X + 4 * X ^ 2 + 4 * X ^ 3 + 6 * X ^ 4)) := by
      refine ⟨1 + 6 * X + X ^ 2, zmod7_poly_eq_of_sub
        (R := -1 - 6 * X - 4 * X ^ 2 - X ^ 3 - X ^ 4 - X ^ 5 - X ^ 6) ?_⟩
      dsimp [P]; ring
    have hd2 : P ∣ ((1 + 3 * X + 4 * X ^ 2 + 4 * X ^ 3 + 6 * X ^ 4) ^ 2 -
        (3 + 3 * X + 6 * X ^ 2 + 4 * X ^ 3 + 5 * X ^ 4)) := by
      refine ⟨2 + 3 * X + 5 * X ^ 2 + X ^ 3, zmod7_poly_eq_of_sub
        (R := -2 - 3 * X - 4 * X ^ 2 + X ^ 3 + 6 * X ^ 4 + 9 * X ^ 5 +
          8 * X ^ 6 + 6 * X ^ 7 + 5 * X ^ 8) ?_⟩
      dsimp [P]; ring
    have hd3 : P ∣ ((3 + 3 * X + 6 * X ^ 2 + 4 * X ^ 3 + 5 * X ^ 4) ^ 2 -
        (5 + 3 * X ^ 2 + 5 * X ^ 3 + 5 * X ^ 4)) := by
      refine ⟨3 + 5 * X + X ^ 2 + 4 * X ^ 3, zmod7_poly_eq_of_sub
        (R := -2 - 3 * X + 3 * X ^ 2 + 4 * X ^ 3 + 10 * X ^ 4 + 10 * X ^ 5 +
          10 * X ^ 6 + 5 * X ^ 7 + 3 * X ^ 8) ?_⟩
      dsimp [P]; ring
    have hd4 : P ∣ ((5 + 3 * X ^ 2 + 5 * X ^ 3 + 5 * X ^ 4) *
        (3 + 3 * X + 6 * X ^ 2 + 4 * X ^ 3 + 5 * X ^ 4) *
        (1 + 3 * X + 4 * X ^ 2 + 4 * X ^ 3 + 6 * X ^ 4) - X -
        (6 + X + 5 * X ^ 2 + 5 * X ^ 3 + 2 * X ^ 4)) := by
      refine ⟨5 + 6 * X + 5 * X ^ 2 + 5 * X ^ 3 + X ^ 4 + 2 * X ^ 5 + 3 * X ^ 6 + 3 * X ^ 7,
        zmod7_poly_eq_of_sub
          (R := -3 + X + 13 * X ^ 2 + 33 * X ^ 3 + 69 * X ^ 4 + 96 * X ^ 5 + 129 * X ^ 6 +
            141 * X ^ 7 + 153 * X ^ 8 + 122 * X ^ 9 + 95 * X ^ 10 + 52 * X ^ 11 + 21 * X ^ 12) ?_⟩
      dsimp [P]; ring
    have hd49 : P ∣ ((X ^ (7 ^ 2) - X) - (6 + X + 5 * X ^ 2 + 5 * X ^ 3 + 2 * X ^ 4)) := by
      set r1 : (ZMod 7)[X] := 1 + 3 * X + 4 * X ^ 2 + 4 * X ^ 3 + 6 * X ^ 4
      set r2 : (ZMod 7)[X] := 3 + 3 * X + 6 * X ^ 2 + 4 * X ^ 3 + 5 * X ^ 4
      set r3 : (ZMod 7)[X] := 5 + 3 * X ^ 2 + 5 * X ^ 3 + 5 * X ^ 4
      set r4x : (ZMod 7)[X] := 6 + X + 5 * X ^ 2 + 5 * X ^ 3 + 2 * X ^ 4
      have h14 : P ∣ (X ^ 14 - r2) := by
        have h : X ^ 14 - r2 = (X ^ 7 + r1) * (X ^ 7 - r1) + (r1 ^ 2 - r2) := by ring
        rw [h]; exact dvd_add (dvd_mul_of_dvd_right hd1 _) hd2
      have h28 : P ∣ (X ^ 28 - r3) := by
        have h : X ^ 28 - r3 = (X ^ 14 + r2) * (X ^ 14 - r2) + (r2 ^ 2 - r3) := by ring
        rw [h]; exact dvd_add (dvd_mul_of_dvd_right h14 _) hd3
      have h49 : X ^ (7 ^ 2) - X - r4x =
          X ^ 21 * (X ^ 28 - r3) + r3 * X ^ 7 * (X ^ 14 - r2) +
            r3 * r2 * (X ^ 7 - r1) + (r3 * r2 * r1 - X - r4x) := by ring
      rw [h49]
      exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h28 _)
        (dvd_mul_of_dvd_right h14 _)) (dvd_mul_of_dvd_right hd1 _)) hd4
    refine isCoprime_of_dvd_sub hd49 ⟨4 + X + 3 * X ^ 2 + X ^ 3,
      2 + 6 * X + 2 * X ^ 2 + X ^ 3 + 3 * X ^ 4, zmod7_poly_eq_of_sub
        (R := 5 + 8 * X + 7 * X ^ 2 + 9 * X ^ 3 + 10 * X ^ 4 + 5 * X ^ 5 +
          4 * X ^ 6 + 3 * X ^ 7 + X ^ 8) ?_⟩
    dsimp [P]; ring

private theorem zmod19_mod_P_r1 :
    (X ^ 6 + 9 * X ^ 5 + 3 * X + 18 : (ZMod 19)[X]) ∣
      (X ^ 19 - (15 + 17 * X + 12 * X ^ 2 + 8 * X ^ 3 + 13 * X ^ 4 + 15 * X ^ 5)) := by
  have hx8 : (X ^ 6 + 9 * X ^ 5 + 3 * X + 18 : (ZMod 19)[X]) ∣
      (X ^ 8 - (5 + 14 * X + 9 * X ^ 2 + 16 * X ^ 3 + 12 * X ^ 5)) := by
    refine ⟨5 + 10 * X + X ^ 2, zmod19_poly_eq_of_sub
      (R := -5 - 11 * X - 3 * X ^ 2 - X ^ 3 - 3 * X ^ 5 - 5 * X ^ 6 - X ^ 7) ?_⟩
    ring
  have hx16 : (X ^ 6 + 9 * X ^ 5 + 3 * X + 18 : (ZMod 19)[X]) ∣
      ((5 + 14 * X + 9 * X ^ 2 + 16 * X ^ 3 + 12 * X ^ 5) ^ 2 -
        (13 + 13 * X + 17 * X ^ 2 + 3 * X ^ 3 + X ^ 4 + 8 * X ^ 5)) := by
    refine ⟨7 + 8 * X + 2 * X ^ 2 + 15 * X ^ 3 + 11 * X ^ 4, zmod19_poly_eq_of_sub
      (R := -6 - 2 * X + 11 * X ^ 2 + 7 * X ^ 3 + 15 * X ^ 4 + 16 * X ^ 5 +
        27 * X ^ 6 + 10 * X ^ 7 + 13 * X ^ 8 - 6 * X ^ 9 + 7 * X ^ 10) ?_⟩
    ring
  have hd : (X ^ 6 + 9 * X ^ 5 + 3 * X + 18 : (ZMod 19)[X]) ∣
      ((13 + 13 * X + 17 * X ^ 2 + 3 * X ^ 3 + X ^ 4 + 8 * X ^ 5) * X ^ 2 * X -
        (15 + 17 * X + 12 * X ^ 2 + 8 * X ^ 3 + 13 * X ^ 4 + 15 * X ^ 5)) := by
    refine ⟨15 + 5 * X + 8 * X ^ 2, zmod19_poly_eq_of_sub
      (R := -15 - 8 * X - 9 * X ^ 2 - X ^ 3 - 7 * X ^ 5 - 3 * X ^ 6 - 4 * X ^ 7) ?_⟩
    ring
  have hx16' : (X ^ 6 + 9 * X ^ 5 + 3 * X + 18 : (ZMod 19)[X]) ∣
      (X ^ 16 - (13 + 13 * X + 17 * X ^ 2 + 3 * X ^ 3 + X ^ 4 + 8 * X ^ 5)) := by
    have h : (X ^ 16 - (13 + 13 * X + 17 * X ^ 2 + 3 * X ^ 3 + X ^ 4 + 8 * X ^ 5) :
        (ZMod 19)[X]) =
        (X ^ 8 + (5 + 14 * X + 9 * X ^ 2 + 16 * X ^ 3 + 12 * X ^ 5)) *
          (X ^ 8 - (5 + 14 * X + 9 * X ^ 2 + 16 * X ^ 3 + 12 * X ^ 5)) +
          ((5 + 14 * X + 9 * X ^ 2 + 16 * X ^ 3 + 12 * X ^ 5) ^ 2 -
            (13 + 13 * X + 17 * X ^ 2 + 3 * X ^ 3 + X ^ 4 + 8 * X ^ 5)) := by ring
    rw [h]; exact dvd_add (dvd_mul_of_dvd_right hx8 _) hx16
  have h19 : (X ^ 19 - (15 + 17 * X + 12 * X ^ 2 + 8 * X ^ 3 + 13 * X ^ 4 + 15 * X ^ 5) :
      (ZMod 19)[X]) =
      X ^ 3 * (X ^ 16 - (13 + 13 * X + 17 * X ^ 2 + 3 * X ^ 3 + X ^ 4 + 8 * X ^ 5)) +
        ((13 + 13 * X + 17 * X ^ 2 + 3 * X ^ 3 + X ^ 4 + 8 * X ^ 5) * X ^ 2 * X -
          (15 + 17 * X + 12 * X ^ 2 + 8 * X ^ 3 + 13 * X ^ 4 + 15 * X ^ 5)) := by ring
  rw [h19]; exact dvd_add (dvd_mul_of_dvd_right hx16' _) hd

private theorem zmod19_mod_P_r2 :
    (X ^ 6 + 9 * X ^ 5 + 3 * X + 18 : (ZMod 19)[X]) ∣
      ((15 + 17 * X + 12 * X ^ 2 + 8 * X ^ 3 + 13 * X ^ 4 + 15 * X ^ 5) ^ 19 -
        (4 + 16 * X + 10 * X ^ 2 + 12 * X ^ 4 + 12 * X ^ 5)) := by
  have h2 : (X ^ 6 + 9 * X ^ 5 + 3 * X + 18 : (ZMod 19)[X]) ∣
      ((15 + 17 * X + 12 * X ^ 2 + 8 * X ^ 3 + 13 * X ^ 4 + 15 * X ^ 5) ^ 2 -
        (8 + 9 * X ^ 2 + X ^ 3 + 8 * X ^ 4 + 6 * X ^ 5)) := by
    refine ⟨11 + 17 * X + 18 * X ^ 3 + 16 * X ^ 4, zmod19_poly_eq_of_sub
      (R := 1 + 9 * X + 31 * X ^ 2 + 17 * X ^ 3 + 24 * X ^ 4 + 49 * X ^ 5 +
        38 * X ^ 6 + 29 * X ^ 7 + 13 * X ^ 8 + 12 * X ^ 9 + 11 * X ^ 10) ?_⟩
    ring
  have h4 : (X ^ 6 + 9 * X ^ 5 + 3 * X + 18 : (ZMod 19)[X]) ∣
      ((8 + 9 * X ^ 2 + X ^ 3 + 8 * X ^ 4 + 6 * X ^ 5) ^ 2 -
        (5 + 16 * X + 16 * X ^ 3 + 17 * X ^ 4 + 5 * X ^ 5)) := by
    refine ⟨17 + 10 * X + 17 * X ^ 4, zmod19_poly_eq_of_sub
      (R := -13 - 13 * X + 6 * X ^ 2 - 6 * X ^ 4 - 5 * X ^ 5 + 2 * X ^ 6 +
        6 * X ^ 7 + 4 * X ^ 8 - 3 * X ^ 9 + X ^ 10) ?_⟩
    ring
  have h8 : (X ^ 6 + 9 * X ^ 5 + 3 * X + 18 : (ZMod 19)[X]) ∣
      ((5 + 16 * X + 16 * X ^ 3 + 17 * X ^ 4 + 5 * X ^ 5) ^ 2 -
        (18 + 14 * X ^ 2 + 9 * X ^ 3 + 17 * X ^ 4 + 12 * X ^ 5)) := by
    refine ⟨12 + 9 * X + 13 * X ^ 2 + 2 * X ^ 3 + 6 * X ^ 4, zmod19_poly_eq_of_sub
      (R := -11 - 2 * X - X ^ 2 + 4 * X ^ 3 + 29 * X ^ 4 + 24 * X ^ 5 +
        17 * X ^ 6 + 22 * X ^ 7 + 22 * X ^ 8 + 6 * X ^ 9 + X ^ 10) ?_⟩
    ring
  have h16 : (X ^ 6 + 9 * X ^ 5 + 3 * X + 18 : (ZMod 19)[X]) ∣
      ((18 + 14 * X ^ 2 + 9 * X ^ 3 + 17 * X ^ 4 + 12 * X ^ 5) ^ 2 -
        (6 + 2 * X + X ^ 2 + 13 * X ^ 3 + 6 * X ^ 4 + 17 * X ^ 5)) := by
    refine ⟨5 + 17 * X + 4 * X ^ 2 + 5 * X ^ 3 + 11 * X ^ 4, zmod19_poly_eq_of_sub
      (R := 12 - 17 * X + 20 * X ^ 2 + 11 * X ^ 3 + 31 * X ^ 4 + 31 * X ^ 5 +
        21 * X ^ 6 + 31 * X ^ 7 + 24 * X ^ 8 + 16 * X ^ 9 + 7 * X ^ 10) ?_⟩
    ring
  have h19 : (X ^ 6 + 9 * X ^ 5 + 3 * X + 18 : (ZMod 19)[X]) ∣
      ((6 + 2 * X + X ^ 2 + 13 * X ^ 3 + 6 * X ^ 4 + 17 * X ^ 5) *
        (8 + 9 * X ^ 2 + X ^ 3 + 8 * X ^ 4 + 6 * X ^ 5) *
        (15 + 17 * X + 12 * X ^ 2 + 8 * X ^ 3 + 13 * X ^ 4 + 15 * X ^ 5) -
        (4 + 16 * X + 10 * X ^ 2 + 12 * X ^ 4 + 12 * X ^ 5)) := by
    refine ⟨6 + 4 * X + 11 * X ^ 2 + 17 * X ^ 3 + 11 * X ^ 4 + 2 * X ^ 5 +
      10 * X ^ 6 + 18 * X ^ 7 + 16 * X ^ 8 + 10 * X ^ 9, zmod19_poly_eq_of_sub
        (R := 32 + 50 * X + 82 * X ^ 2 + 169 * X ^ 3 + 264 * X ^ 4 + 486 * X ^ 5 +
          507 * X ^ 6 + 641 * X ^ 7 + 685 * X ^ 8 + 746 * X ^ 9 + 736 * X ^ 10 +
          508 * X ^ 11 + 438 * X ^ 12 + 265 * X ^ 13 + 200 * X ^ 14 + 80 * X ^ 15) ?_⟩
    ring
  set r1 := (15 + 17 * X + 12 * X ^ 2 + 8 * X ^ 3 + 13 * X ^ 4 + 15 * X ^ 5 : (ZMod 19)[X])
  set r2_2 := (8 + 9 * X ^ 2 + X ^ 3 + 8 * X ^ 4 + 6 * X ^ 5 : (ZMod 19)[X])
  set r2_4 := (5 + 16 * X + 16 * X ^ 3 + 17 * X ^ 4 + 5 * X ^ 5 : (ZMod 19)[X])
  set r2_8 := (18 + 14 * X ^ 2 + 9 * X ^ 3 + 17 * X ^ 4 + 12 * X ^ 5 : (ZMod 19)[X])
  set r2_16 := (6 + 2 * X + X ^ 2 + 13 * X ^ 3 + 6 * X ^ 4 + 17 * X ^ 5 : (ZMod 19)[X])
  set r2 := (4 + 16 * X + 10 * X ^ 2 + 12 * X ^ 4 + 12 * X ^ 5 : (ZMod 19)[X])
  have h4' : (X ^ 6 + 9 * X ^ 5 + 3 * X + 18 : (ZMod 19)[X]) ∣ (r1 ^ 4 - r2_4) := by
    have h : r1 ^ 4 - r2_4 = (r1 ^ 2 + r2_2) * (r1 ^ 2 - r2_2) + (r2_2 ^ 2 - r2_4) := by ring
    rw [h]; exact dvd_add (dvd_mul_of_dvd_right h2 _) h4
  have h8' : (X ^ 6 + 9 * X ^ 5 + 3 * X + 18 : (ZMod 19)[X]) ∣ (r1 ^ 8 - r2_8) := by
    have h : r1 ^ 8 - r2_8 = (r1 ^ 4 + r2_4) * (r1 ^ 4 - r2_4) + (r2_4 ^ 2 - r2_8) := by ring
    rw [h]; exact dvd_add (dvd_mul_of_dvd_right h4' _) h8
  have h16' : (X ^ 6 + 9 * X ^ 5 + 3 * X + 18 : (ZMod 19)[X]) ∣ (r1 ^ 16 - r2_16) := by
    have h : r1 ^ 16 - r2_16 = (r1 ^ 8 + r2_8) * (r1 ^ 8 - r2_8) + (r2_8 ^ 2 - r2_16) := by ring
    rw [h]; exact dvd_add (dvd_mul_of_dvd_right h8' _) h16
  have hall : r1 ^ 19 - r2 =
      r1 ^ 3 * (r1 ^ 16 - r2_16) + r2_16 * r1 * (r1 ^ 2 - r2_2) +
        (r2_16 * r2_2 * r1 - r2) := by ring
  rw [hall]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right h16' _) (dvd_mul_of_dvd_right h2 _)) h19

private theorem zmod19_mod_P_r3 :
    (X ^ 6 + 9 * X ^ 5 + 3 * X + 18 : (ZMod 19)[X]) ∣
      ((4 + 16 * X + 10 * X ^ 2 + 12 * X ^ 4 + 12 * X ^ 5) ^ 19 -
        (13 + 13 * X + 17 * X ^ 2 + 6 * X ^ 3 + 12 * X ^ 4 + 15 * X ^ 5)) := by
  have h2 : (X ^ 6 + 9 * X ^ 5 + 3 * X + 18 : (ZMod 19)[X]) ∣
      ((4 + 16 * X + 10 * X ^ 2 + 12 * X ^ 4 + 12 * X ^ 5) ^ 2 -
        (5 + 12 * X + 5 * X ^ 2 + 12 * X ^ 3 + X ^ 4 + 14 * X ^ 5)) := by
    refine ⟨8 + 3 * X + X ^ 2 + 18 * X ^ 3 + 11 * X ^ 4, zmod19_poly_eq_of_sub
      (R := -7 + 2 * X + 16 * X ^ 2 - X ^ 3 - 3 * X ^ 4 + 19 * X ^ 5 +
        31 * X ^ 6 + 12 * X ^ 7 - X ^ 8 + 9 * X ^ 9 + 7 * X ^ 10) ?_⟩
    ring
  have h4 : (X ^ 6 + 9 * X ^ 5 + 3 * X + 18 : (ZMod 19)[X]) ∣
      ((5 + 12 * X + 5 * X ^ 2 + 12 * X ^ 3 + X ^ 4 + 14 * X ^ 5) ^ 2 -
        (13 + 7 * X + 15 * X ^ 2 + 2 * X ^ 3 + 8 * X ^ 4 + 13 * X ^ 5)) := by
    refine ⟨7 + 3 * X + X ^ 2 + 12 * X ^ 3 + 6 * X ^ 4, zmod19_poly_eq_of_sub
      (R := -6 + 2 * X + 8 * X ^ 2 + X ^ 3 + 9 * X ^ 4 + 10 * X ^ 5 +
        24 * X ^ 6 + 8 * X ^ 7 + 12 * X ^ 8 - 2 * X ^ 9 + 10 * X ^ 10) ?_⟩
    ring
  have h8 : (X ^ 6 + 9 * X ^ 5 + 3 * X + 18 : (ZMod 19)[X]) ∣
      ((13 + 7 * X + 15 * X ^ 2 + 2 * X ^ 3 + 8 * X ^ 4 + 13 * X ^ 5) ^ 2 -
        (13 + 18 * X + 18 * X ^ 2 + 10 * X ^ 3 + 9 * X ^ 4 + X ^ 5)) := by
    refine ⟨15 + 14 * X + X ^ 2 + 17 * X ^ 3 + 17 * X ^ 4, zmod19_poly_eq_of_sub
      (R := -6 - 7 * X + 19 * X ^ 2 - 3 * X ^ 3 + 5 * X ^ 4 + 17 * X ^ 5 +
        15 * X ^ 6 + 21 * X ^ 7 - 2 * X ^ 8 + 2 * X ^ 9 + 8 * X ^ 10) ?_⟩
    ring
  have h16 : (X ^ 6 + 9 * X ^ 5 + 3 * X + 18 : (ZMod 19)[X]) ∣
      ((13 + 18 * X + 18 * X ^ 2 + 10 * X ^ 3 + 9 * X ^ 4 + X ^ 5) ^ 2 -
        (1 + X + X ^ 2 + 2 * X ^ 3 + 18 * X ^ 4 + 15 * X ^ 5)) := by
    refine ⟨3 + 17 * X + X ^ 2 + 9 * X ^ 3 + X ^ 4, zmod19_poly_eq_of_sub
      (R := 6 + 8 * X + 38 * X ^ 2 + 39 * X ^ 3 + 45 * X ^ 4 + 35 * X ^ 5 +
        16 * X ^ 6 + 10 * X ^ 7 + X ^ 8) ?_⟩
    ring
  have h19 : (X ^ 6 + 9 * X ^ 5 + 3 * X + 18 : (ZMod 19)[X]) ∣
      ((1 + X + X ^ 2 + 2 * X ^ 3 + 18 * X ^ 4 + 15 * X ^ 5) *
        (5 + 12 * X + 5 * X ^ 2 + 12 * X ^ 3 + X ^ 4 + 14 * X ^ 5) *
        (4 + 16 * X + 10 * X ^ 2 + 12 * X ^ 4 + 12 * X ^ 5) -
        (13 + 13 * X + 17 * X ^ 2 + 6 * X ^ 3 + 12 * X ^ 4 + 15 * X ^ 5)) := by
    refine ⟨12 + 15 * X + 13 * X ^ 2 + 13 * X ^ 3 + 6 * X ^ 4 + 15 * X ^ 5 +
      14 * X ^ 6 + 3 * X ^ 7 + 11 * X ^ 8 + 12 * X ^ 9, zmod19_poly_eq_of_sub
        (R := -11 - 9 * X + 6 * X ^ 2 + 21 * X ^ 3 + 67 * X ^ 4 + 193 * X ^ 5 +
          412 * X ^ 6 + 524 * X ^ 7 + 559 * X ^ 8 + 682 * X ^ 9 + 781 * X ^ 10 +
          699 * X ^ 11 + 445 * X ^ 12 + 306 * X ^ 13 + 295 * X ^ 14 + 132 * X ^ 15) ?_⟩
    ring
  set r2 := (4 + 16 * X + 10 * X ^ 2 + 12 * X ^ 4 + 12 * X ^ 5 : (ZMod 19)[X])
  set r3_2 := (5 + 12 * X + 5 * X ^ 2 + 12 * X ^ 3 + X ^ 4 + 14 * X ^ 5 : (ZMod 19)[X])
  set r3_4 := (13 + 7 * X + 15 * X ^ 2 + 2 * X ^ 3 + 8 * X ^ 4 + 13 * X ^ 5 : (ZMod 19)[X])
  set r3_8 := (13 + 18 * X + 18 * X ^ 2 + 10 * X ^ 3 + 9 * X ^ 4 + X ^ 5 : (ZMod 19)[X])
  set r3_16 := (1 + X + X ^ 2 + 2 * X ^ 3 + 18 * X ^ 4 + 15 * X ^ 5 : (ZMod 19)[X])
  set r3 := (13 + 13 * X + 17 * X ^ 2 + 6 * X ^ 3 + 12 * X ^ 4 + 15 * X ^ 5 : (ZMod 19)[X])
  have h4' : (X ^ 6 + 9 * X ^ 5 + 3 * X + 18 : (ZMod 19)[X]) ∣ (r2 ^ 4 - r3_4) := by
    have h : r2 ^ 4 - r3_4 = (r2 ^ 2 + r3_2) * (r2 ^ 2 - r3_2) + (r3_2 ^ 2 - r3_4) := by ring
    rw [h]; exact dvd_add (dvd_mul_of_dvd_right h2 _) h4
  have h8' : (X ^ 6 + 9 * X ^ 5 + 3 * X + 18 : (ZMod 19)[X]) ∣ (r2 ^ 8 - r3_8) := by
    have h : r2 ^ 8 - r3_8 = (r2 ^ 4 + r3_4) * (r2 ^ 4 - r3_4) + (r3_4 ^ 2 - r3_8) := by ring
    rw [h]; exact dvd_add (dvd_mul_of_dvd_right h4' _) h8
  have h16' : (X ^ 6 + 9 * X ^ 5 + 3 * X + 18 : (ZMod 19)[X]) ∣ (r2 ^ 16 - r3_16) := by
    have h : r2 ^ 16 - r3_16 = (r2 ^ 8 + r3_8) * (r2 ^ 8 - r3_8) + (r3_8 ^ 2 - r3_16) := by ring
    rw [h]; exact dvd_add (dvd_mul_of_dvd_right h8' _) h16
  have hall : r2 ^ 19 - r3 =
      r2 ^ 3 * (r2 ^ 16 - r3_16) + r3_16 * r2 * (r2 ^ 2 - r3_2) +
        (r3_16 * r3_2 * r2 - r3) := by ring
  rw [hall]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right h16' _) (dvd_mul_of_dvd_right h2 _)) h19

/-- Irreducibility of `X^6 + 9 X^5 + 3 X + 18` over `ℤ` (via irreducibility modulo `19`). -/
theorem irr_quad_6_9_3_18 : Irreducible (quadrinomial 6 9 3 18) := by
  have h9 : ((9 : ℤ) : ZMod 19) = 9 := by decide
  have h3 : ((3 : ℤ) : ZMod 19) = 3 := by decide
  have h18 : ((18 : ℤ) : ZMod 19) = 18 := by decide
  refine irreducible_quadrinomial_of_irreducible_map (by omega) (by decide : Nat.Prime 19) ?_
  have hP : (quadrinomial 6 9 3 18).map (Int.castRingHom (ZMod 19)) =
      X ^ 6 + 9 * X ^ 5 + 3 * X + 18 := by
    rw [map_quadrinomial, h9, h3, h18]
    simp only [C_ofNat]
  rw [hP]
  set P : (ZMod 19)[X] := X ^ 6 + 9 * X ^ 5 + 3 * X + 18
  have hp19 : Fact (Nat.Prime 19) := ⟨by decide⟩
  have hdeg : P.natDegree = 6 := by
    dsimp [P]
    compute_degree!
  have hr1 : P ∣ (X ^ 19 - (15 + 17 * X + 12 * X ^ 2 + 8 * X ^ 3 + 13 * X ^ 4 + 15 * X ^ 5)) :=
    zmod19_mod_P_r1
  have hr2 : P ∣ (X ^ (19 ^ 2) - (4 + 16 * X + 10 * X ^ 2 + 12 * X ^ 4 + 12 * X ^ 5)) := by
    have hpow : (X ^ (19 ^ 2) - (4 + 16 * X + 10 * X ^ 2 + 12 * X ^ 4 + 12 * X ^ 5) :
        (ZMod 19)[X]) =
        (X ^ 19) ^ 19 - (15 + 17 * X + 12 * X ^ 2 + 8 * X ^ 3 + 13 * X ^ 4 + 15 * X ^ 5) ^ 19 +
          ((15 + 17 * X + 12 * X ^ 2 + 8 * X ^ 3 + 13 * X ^ 4 + 15 * X ^ 5) ^ 19 -
            (4 + 16 * X + 10 * X ^ 2 + 12 * X ^ 4 + 12 * X ^ 5)) := by ring
    rw [hpow]
    exact dvd_add (dvd_pow_sub_pow_of_dvd_sub hr1 19) zmod19_mod_P_r2
  have hr3 : P ∣ (X ^ (19 ^ 3) -
      (13 + 13 * X + 17 * X ^ 2 + 6 * X ^ 3 + 12 * X ^ 4 + 15 * X ^ 5)) := by
    have hpow : (X ^ (19 ^ 3) - (13 + 13 * X + 17 * X ^ 2 + 6 * X ^ 3 + 12 * X ^ 4 + 15 * X ^ 5) :
        (ZMod 19)[X]) =
        (X ^ (19 ^ 2)) ^ 19 - (4 + 16 * X + 10 * X ^ 2 + 12 * X ^ 4 + 12 * X ^ 5) ^ 19 +
          ((4 + 16 * X + 10 * X ^ 2 + 12 * X ^ 4 + 12 * X ^ 5) ^ 19 -
            (13 + 13 * X + 17 * X ^ 2 + 6 * X ^ 3 + 12 * X ^ 4 + 15 * X ^ 5)) := by ring
    rw [hpow]
    exact dvd_add (dvd_pow_sub_pow_of_dvd_sub hr2 19) zmod19_mod_P_r3
  refine irreducible_of_isCoprime_X_pow_sub_X P (by omega) fun k hk ↦ ?_
  rw [hdeg] at hk
  fin_cases hk
  · have hsub : P ∣ ((X ^ (19 ^ 1) - X) -
        ((15 + 17 * X + 12 * X ^ 2 + 8 * X ^ 3 + 13 * X ^ 4 + 15 * X ^ 5) - X)) := by
      have h : (X ^ (19 ^ 1) - X -
          ((15 + 17 * X + 12 * X ^ 2 + 8 * X ^ 3 + 13 * X ^ 4 + 15 * X ^ 5) - X) :
          (ZMod 19)[X]) =
          X ^ 19 - (15 + 17 * X + 12 * X ^ 2 + 8 * X ^ 3 + 13 * X ^ 4 + 15 * X ^ 5) := by ring
      rw [h]; exact hr1
    refine isCoprime_of_dvd_sub hsub ⟨10 + 16 * X + 6 * X ^ 2 + X ^ 3 + 13 * X ^ 4,
      2 + 2 * X + 15 * X ^ 2 + 3 * X ^ 3 + 8 * X ^ 4 + 8 * X ^ 5, zmod19_poly_eq_of_sub
        (R := 11 + 20 * X + 23 * X ^ 2 + 19 * X ^ 3 + 33 * X ^ 4 + 31 * X ^ 5 +
          33 * X ^ 6 + 26 * X ^ 7 + 12 * X ^ 8 + 18 * X ^ 9 + 7 * X ^ 10) ?_⟩
    dsimp [P]; ring
  · have hsub : P ∣ ((X ^ (19 ^ 2) - X) -
        ((4 + 16 * X + 10 * X ^ 2 + 12 * X ^ 4 + 12 * X ^ 5) - X)) := by
      have h : (X ^ (19 ^ 2) - X -
          ((4 + 16 * X + 10 * X ^ 2 + 12 * X ^ 4 + 12 * X ^ 5) - X) :
          (ZMod 19)[X]) =
          X ^ (19 ^ 2) - (4 + 16 * X + 10 * X ^ 2 + 12 * X ^ 4 + 12 * X ^ 5) := by ring
      rw [h]; exact hr2
    refine isCoprime_of_dvd_sub hsub ⟨16 + 11 * X + 8 * X ^ 2 + 17 * X ^ 3 + 12 * X ^ 4,
      9 + 14 * X + 9 * X ^ 2 + 15 * X ^ 3 + 8 * X ^ 4 + 18 * X ^ 5, zmod19_poly_eq_of_sub
        (R := 17 + 23 * X + 27 * X ^ 2 + 35 * X ^ 3 + 38 * X ^ 4 + 42 * X ^ 5 +
          39 * X ^ 6 + 29 * X ^ 7 + 23 * X ^ 8 + 23 * X ^ 9 + 12 * X ^ 10) ?_⟩
    dsimp [P]; ring
  · have hsub : P ∣ ((X ^ (19 ^ 3) - X) -
        ((13 + 13 * X + 17 * X ^ 2 + 6 * X ^ 3 + 12 * X ^ 4 + 15 * X ^ 5) - X)) := by
      have h : (X ^ (19 ^ 3) - X -
          ((13 + 13 * X + 17 * X ^ 2 + 6 * X ^ 3 + 12 * X ^ 4 + 15 * X ^ 5) - X) :
          (ZMod 19)[X]) =
          X ^ (19 ^ 3) - (13 + 13 * X + 17 * X ^ 2 + 6 * X ^ 3 + 12 * X ^ 4 + 15 * X ^ 5) := by
        ring
      rw [h]; exact hr3
    refine isCoprime_of_dvd_sub hsub ⟨12 + 2 * X + 7 * X ^ 2 + 11 * X ^ 3 + 6 * X ^ 4,
      1 + 14 * X + 18 * X ^ 2 + 15 * X ^ 3 + 16 * X ^ 4 + 11 * X ^ 5, zmod19_poly_eq_of_sub
        (R := 12 + 14 * X + 29 * X ^ 2 + 46 * X ^ 3 + 49 * X ^ 4 + 53 * X ^ 5 +
          50 * X ^ 6 + 42 * X ^ 7 + 31 * X ^ 8 + 23 * X ^ 9 + 9 * X ^ 10) ?_⟩
    dsimp [P]; ring

/-- Irreducibility of `X^5 + 25 X^4 + 3 X + 84` over `ℤ`. -/
theorem irr_quad_5_25_3_84 : Irreducible (quadrinomial 5 25 3 84) := by
  refine irreducible_quadrinomial_of_dvd_of_eval_ne_zero (by omega) (by decide : Nat.Prime 3)
    (by decide) (by decide) (by decide) fun r hr hev ↦ ?_
  rw [eval_quadrinomial] at hev
  have hle : r.natAbs ≤ 84 := Int.natAbs_le_of_dvd_ne_zero hr (by decide)
  rcases Int.natAbs_eq r with hpos | hneg
  · rw [hpos] at hev
    generalize h : r.natAbs = m at hle hev
    interval_cases m <;> norm_num at hev
  · rw [hneg] at hev
    generalize h : r.natAbs = m at hle hev
    interval_cases m <;> norm_num at hev

/-- Irreducibility of `X^10 + 100 X^9 + 5 X + 15` over `ℤ`. -/
theorem irr_quad_10_100_5_15 : Irreducible (quadrinomial 10 100 5 15) :=
  irreducible_quadrinomial_of_eisenstein (by omega) (by decide : Nat.Prime 5)
    (by decide) (by decide) (by decide) (by decide)

/-- Irreducibility of `X^10 + 4 X^9 + 2 X + 26` over `ℤ`. -/
theorem irr_quad_10_4_2_26 : Irreducible (quadrinomial 10 4 2 26) :=
  irreducible_quadrinomial_of_eisenstein (by omega) Nat.prime_two
    (by decide) (by decide) (by decide) (by decide)

/-- Irreducibility of `X^5 + X^4 + X + 17` over `ℤ`. -/
theorem irr_quad_5_1_1_17 : Irreducible (quadrinomial 5 1 1 17) := by
  have h1 : ((1 : ℤ) : ZMod 3) = 1 := by decide
  have h17 : ((17 : ℤ) : ZMod 3) = 2 := by decide
  refine irreducible_quadrinomial_of_irreducible_map (by omega) (by decide : Nat.Prime 3) ?_
  have hP : (quadrinomial 5 1 1 17).map (Int.castRingHom (ZMod 3)) =
      X ^ 5 + X ^ 4 + X + 2 := by
    rw [map_quadrinomial, h1, h17, C_1, one_mul, one_mul]
    simp only [C_ofNat]
  rw [hP]
  have hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hdeg : (X ^ 5 + X ^ 4 + X + 2 : (ZMod 3)[X]).natDegree = 5 := by
    compute_degree!
  refine irreducible_of_isCoprime_X_pow_sub_X _ (by omega) fun k hk ↦ ?_
  rw [hdeg] at hk
  fin_cases hk
  · refine ⟨2 + 2 * X + X ^ 2, X + X ^ 2 + 2 * X ^ 4,
      zmod3_poly_eq_of_sub (R := 1 + 2 * X + X ^ 2 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7) ?_⟩
    ring
  · refine ⟨2 + X ^ 3 + X ^ 4 + X ^ 7, 2 + 2 * X ^ 2 + 2 * X ^ 3,
      zmod3_poly_eq_of_sub (R := 1 + X ^ 4 + X ^ 5 + X ^ 7 + X ^ 8 + X ^ 9 + X ^ 11 + X ^ 12) ?_⟩
    ring

/-- Irreducibility of `X^7 + X^6 + 2 X + 11` over `ℤ`. -/
theorem irr_quad_7_1_2_11 : Irreducible (quadrinomial 7 1 2 11) := by
  have h1 : ((1 : ℤ) : ZMod 2) = 1 := by decide
  have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
  have h11 : ((11 : ℤ) : ZMod 2) = 1 := by decide
  refine irreducible_quadrinomial_of_irreducible_map (by omega) Nat.prime_two ?_
  have hP : (quadrinomial 7 1 2 11).map (Int.castRingHom (ZMod 2)) = X ^ 7 + X ^ 6 + 1 := by
    rw [map_quadrinomial, h1, h2, h11, C_0, C_1, zero_mul, one_mul, add_zero]
  rw [hP]
  have hp2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdeg : (X ^ 7 + X ^ 6 + 1 : (ZMod 2)[X]).natDegree = 7 := by
    compute_degree!
  refine irreducible_of_isCoprime_X_pow_sub_X _ (by omega) fun k hk ↦ ?_
  rw [hdeg] at hk
  fin_cases hk
  · refine ⟨1, X ^ 5, zmod2_poly_eq_of_sub (R := X ^ 7) ?_⟩
    ring
  · refine ⟨1 + X ^ 2 + X ^ 3, X + X ^ 2 + X ^ 4 + X ^ 6,
      zmod2_poly_eq_of_sub (R := X ^ 6 + X ^ 8 + X ^ 9 + X ^ 10) ?_⟩
    ring
  · refine ⟨1 + X + X ^ 7, 1 + X ^ 5 + X ^ 6,
      zmod2_poly_eq_of_sub (R := X ^ 7 + X ^ 8 + X ^ 13 + X ^ 14) ?_⟩
    ring

/-! ### 2. Worked Examples (Section 4 of `arXiv:2408.14524v2`) -/

private lemma injective_fin2_of_ne {α : Type*} (f : Fin 2 → α) (h : f 0 ≠ f 1) :
    Function.Injective f := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact False.elim (h hij)
  · exact False.elim (h hij.symm)
  · rfl

private lemma injective_fin3_of_ne {α : Type*} (f : Fin 3 → α)
    (h01 : f 0 ≠ f 1) (h02 : f 0 ≠ f 2) (h12 : f 1 ≠ f 2) :
    Function.Injective f := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact False.elim (h01 hij)
  · exact False.elim (h02 hij)
  · exact False.elim (h01 hij.symm)
  · rfl
  · exact False.elim (h12 hij)
  · exact False.elim (h02 hij.symm)
  · exact False.elim (h12 hij.symm)
  · rfl

private lemma prime_of_forall_lt_not_dvd {p B : ℕ} (hp2 : 2 ≤ p) (hB : p < B ^ 2)
    (hdvd : ∀ m < B, 2 ≤ m → ¬ m ∣ p) : p.Prime := by
  by_contra hnp
  have h1 : p ≠ 1 := by omega
  have hle : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hge2 : 2 ≤ p.minFac := (Nat.minFac_prime h1).two_le
  have hltB : p.minFac < B := by nlinarith
  exact hdvd p.minFac hltB hge2 (Nat.minFac_dvd p)

/-- **Example 4.1 (Section 4, lines 502–504).** For `f(X) = X^6 + 4 X^5 + X + 3` (`n = 6`, `a = 4`,
`b = 1`, `c = 3`, `k = 9`), `discr(f) = 3^2 * 7561 * 15269`, `[𝓞 K : ℤ[θ]] = 3`, and
`ℤ[θ] ≠ 𝓞 K`. -/
theorem example_4_1 :
    let f : ℤ[X] := quadrinomial 6 4 1 3
    have hf_mon : f.Monic := monic_quadrinomial (by omega) 4 1 3
    have hf_irr : Irreducible (f.map (algebraMap ℤ ℚ)) :=
      irreducible_map_rat_of_monic hf_mon irr_quad_6_4_1_3
    let _ : Fact (Irreducible (f.map (algebraMap ℤ ℚ))) := ⟨hf_irr⟩
    let θ := adjoinRootIntegralPrimitiveElement f hf_mon
    f.discr = 3 ^ 2 * 7561 * 15269 ∧ 3 ∣ θ.index ∧ θ.index = 3 ∧ θ.adjoin ≠ ⊤ := by
  dsimp only
  have hf_mon : (quadrinomial 6 4 1 3).Monic := monic_quadrinomial (by omega) 4 1 3
  have hf_irr : Irreducible ((quadrinomial 6 4 1 3).map (algebraMap ℤ ℚ)) :=
    irreducible_map_rat_of_monic hf_mon irr_quad_6_4_1_3
  let _ : Fact (Irreducible ((quadrinomial 6 4 1 3).map (algebraMap ℤ ℚ))) := ⟨hf_irr⟩
  let θ := adjoinRootIntegralPrimitiveElement (quadrinomial 6 4 1 3) hf_mon
  have hmin : minpoly ℤ θ.1 = quadrinomial 6 4 1 3 :=
    minpoly_adjoinRootIntegralPrimitiveElement _ hf_mon
  have hdiscr : (quadrinomial 6 4 1 3).discr = 3 ^ 2 * 7561 * 15269 := by
    apply Int.cast_injective (α := ℚ)
    rw [discr_quadrinomial (by omega : 4 < 6) (by norm_num : (4 : ℤ) * 1 * 3 ≠ 0)]
    norm_num [Finset.sum_range_succ, Nat.choose]
  have hdvd3 : 3 ∣ θ.index := by
    have h4 : ((4 : ℤ) : ZMod 3) = 1 := by decide
    have h1 : ((1 : ℤ) : ZMod 3) = 1 := by decide
    have h3 : ((3 : ℤ) : ZMod 3) = 0 := by decide
    have h02 : (0 : ZMod 3) ≠ 2 := by decide
    have hm2 : (Int.castRingHom (ZMod 3)) (-2) = 1 := by decide
    have hm3 : (Int.castRingHom (ZMod 3)) (-3) = 0 := by decide
    have hm4 : (Int.castRingHom (ZMod 3)) (-4) = 2 := by decide
    have hm1 : (Int.castRingHom (ZMod 3)) (-1) = 2 := by decide
    have hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
    by_contra hndvd
    let φ : Fin 3 → (ZMod 3)[X] := ![X, X + C 2, X ^ 3 + C 2 * X + C 1]
    let Φ : Fin 3 → ℤ[X] := ![X, X + C 2, X ^ 3 + C 2 * X + C 1]
    let e : Fin 3 → ℕ := ![1, 2, 1]
    let M : ℤ[X] := C (-2) * X ^ 4 + C (-3) * X ^ 3 + C (-4) * X ^ 2 + C (-1) * X + C 1
    have hφ : ∀ i : Fin 3, Irreducible (φ i) := by
      intro i
      fin_cases i
      · exact Polynomial.irreducible_X
      · dsimp [φ]
        exact Polynomial.irreducible_of_degree_eq_one (degree_X_add_C (2 : ZMod 3))
      · have hdeg3 : (X ^ 3 + C (2 : ZMod 3) * X + C 1).natDegree = 3 := by compute_degree!
        refine irreducible_of_isCoprime_X_pow_sub_X _ (by dsimp [φ]; omega) fun k hk ↦ ?_
        dsimp [φ] at hk ⊢
        rw [hdeg3] at hk
        fin_cases hk
        refine ⟨1, 2, zmod3_poly_eq_of_sub (R := X ^ 3) ?_⟩
        simp only [C_ofNat, C_1]
        ring
    have hφm : ∀ i : Fin 3, (φ i).Monic := by
      intro i
      fin_cases i
      · exact monic_X
      · exact monic_X_add_C (2 : ZMod 3)
      · dsimp [φ]; monicity!
    have hinj : Function.Injective φ := injective_fin3_of_ne φ
      (fun h ↦ by
        have hc := congrArg (Polynomial.eval (0 : ZMod 3)) h
        dsimp [φ] at hc
        simp only [eval_X, eval_add, eval_C, zero_add] at hc
        exact h02 hc)
      (fun h ↦ by
        have hc := congrArg Polynomial.natDegree h
        dsimp [φ] at hc
        have hd0 : (X : (ZMod 3)[X]).natDegree = 1 := natDegree_X
        have hd2 : (X ^ 3 + C (2 : ZMod 3) * X + C 1).natDegree = 3 := by compute_degree!
        omega)
      (fun h ↦ by
        have hc := congrArg Polynomial.natDegree h
        dsimp [φ] at hc
        have hd1 : (X + C (2 : ZMod 3)).natDegree = 1 := natDegree_X_add_C _
        have hd2 : (X ^ 3 + C (2 : ZMod 3) * X + C 1).natDegree = 3 := by compute_degree!
        omega)
    have hfact : (minpoly ℤ θ.1).map (Int.castRingHom (ZMod 3)) = ∏ i : Fin 3, φ i ^ e i := by
      rw [hmin, map_quadrinomial, Fin.prod_univ_three, h4, h1, h3, C_1, C_0, one_mul, add_zero]
      dsimp [φ, e]
      simp only [C_ofNat, C_1]
      refine zmod3_poly_eq_of_sub
        (R := -X ^ 5 - 2 * X ^ 4 - 3 * X ^ 3 - 4 * X ^ 2 - X) ?_
      ring
    have hΦ : ∀ i : Fin 3, (Φ i).map (Int.castRingHom (ZMod 3)) = φ i := by
      intro i
      fin_cases i <;> dsimp [Φ, φ] <;> simp [C_ofNat]
    have hM : minpoly ℤ θ.1 - ∏ i : Fin 3, Φ i ^ e i = C (3 : ℤ) * M := by
      rw [hmin, quadrinomial_def, Fin.prod_univ_three]
      dsimp [Φ, e, M]
      simp only [C_ofNat, C_1, map_neg]
      ring
    have hded := (dedekind_criterion_iff θ hφ hφm hinj
      (fun i ↦ by fin_cases i <;> decide) hΦ hM.symm).mp hndvd 1
    rcases hded with h1' | h2'
    · dsimp [e] at h1'; omega
    · apply h2'
      refine ⟨X ^ 3 + X ^ 2 + 2, zmod3_poly_eq_of_sub (R := -X ^ 3 - 1) ?_⟩
      dsimp [φ, M]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
        Polynomial.map_X, Polynomial.map_one, hm2, hm3, hm4, hm1, C_0, C_1, C_ofNat]
      ring
  have hidx_eq : θ.index = 3 := by
    obtain ⟨m, hm⟩ := hdvd3
    have hpos : 0 < θ.index := θ.index_pos
    have hm_pos : 0 < m := by omega
    have hdiscr_eq := θ.discr_minpoly_eq_index_sq_mul_discr
    rw [hmin, hdiscr, hm] at hdiscr_eq
    have hm_dvd : (m : ℤ) ^ 2 ∣ 7561 * 15269 := by
      refine ⟨NumberField.discr (AdjoinRoot ((quadrinomial 6 4 1 3).map (algebraMap ℤ ℚ))), ?_⟩
      push_cast at hdiscr_eq
      apply mul_left_cancel₀ (by decide : (9 : ℤ) ≠ 0)
      linear_combination hdiscr_eq
    have hm1 : m = 1 := by
      by_contra hm_ne1
      obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hm_ne1
      have hq2 : (q : ℤ) ^ 2 ∣ 7561 * 15269 :=
        (pow_dvd_pow_of_dvd (Int.ofNat_dvd.mpr hqm) 2).trans hm_dvd
      have hq_nat : q ^ 2 ∣ 7561 * 15269 := Int.ofNat_dvd.mp hq2
      have hq_le : q ^ 2 ≤ 7561 * 15269 := Nat.le_of_dvd (by decide) hq_nat
      have hq_dvd : q ∣ 7561 * 15269 := dvd_trans ⟨q, sq q⟩ hq_nat
      have hp7561 : Nat.Prime 7561 :=
        prime_of_forall_lt_not_dvd (by decide) (by decide : 7561 < 87 ^ 2) (by decide)
      have hp15269 : Nat.Prime 15269 :=
        prime_of_forall_lt_not_dvd (by decide) (by decide : 15269 < 124 ^ 2) (by decide)
      rcases hq.dvd_mul.mp hq_dvd with hq1 | hq2'
      · have hq_eq : q = 7561 := (Nat.prime_dvd_prime_iff_eq hq hp7561).mp hq1
        subst hq_eq; omega
      · have hq_eq : q = 15269 := (Nat.prime_dvd_prime_iff_eq hq hp15269).mp hq2'
        subst hq_eq; omega
    omega
  refine ⟨hdiscr, hdvd3, hidx_eq, ?_⟩
  intro hadj
  have h1 : θ.index = 1 := θ.index_eq_one_iff.mpr hadj
  omega

/-- **Example 4.2 (Section 4, lines 505–507).** For `f(X) = X^5 + X^4 + 3 X + 6` (`n = 5`, `a = 1`,
`b = 3`, `c = 6`, `k = 25`), `discr(f) = 3^3 * 5 * 18691`, `[𝓞 K : ℤ[θ]] = 1`, and
`ℤ[θ] = 𝓞 K` (`K` is monogenic with generator `θ`). -/
theorem example_4_2 :
    let f : ℤ[X] := quadrinomial 5 1 3 6
    have hf_mon : f.Monic := monic_quadrinomial (by omega) 1 3 6
    have hf_irr : Irreducible (f.map (algebraMap ℤ ℚ)) :=
      irreducible_map_rat_of_monic hf_mon irr_quad_5_1_3_6
    let _ : Fact (Irreducible (f.map (algebraMap ℤ ℚ))) := ⟨hf_irr⟩
    let θ := adjoinRootIntegralPrimitiveElement f hf_mon
    f.discr = 3 ^ 3 * 5 * 18691 ∧ ¬ 3 ∣ θ.index ∧ θ.index = 1 ∧ θ.adjoin = ⊤ := by
  dsimp only
  have hf_mon : (quadrinomial 5 1 3 6).Monic := monic_quadrinomial (by omega) 1 3 6
  have hf_irr : Irreducible ((quadrinomial 5 1 3 6).map (algebraMap ℤ ℚ)) :=
    irreducible_map_rat_of_monic hf_mon irr_quad_5_1_3_6
  let _ : Fact (Irreducible ((quadrinomial 5 1 3 6).map (algebraMap ℤ ℚ))) := ⟨hf_irr⟩
  let θ := adjoinRootIntegralPrimitiveElement (quadrinomial 5 1 3 6) hf_mon
  have hmin : minpoly ℤ θ.1 = quadrinomial 5 1 3 6 :=
    minpoly_adjoinRootIntegralPrimitiveElement _ hf_mon
  have hdiscr : (quadrinomial 5 1 3 6).discr = 3 ^ 3 * 5 * 18691 := by
    apply Int.cast_injective (α := ℚ)
    rw [discr_quadrinomial (by omega : 4 < 5) (by norm_num : (1 : ℤ) * 3 * 6 ≠ 0)]
    norm_num [Finset.sum_range_succ, Nat.choose]
  have hndvd3 : ¬ 3 ∣ θ.index := by
    have h3a : ¬ (3 : ℤ) ∣ 1 := by decide
    have h3b : (3 : ℤ) ∣ 3 := by decide
    have h3c : (3 : ℤ) ∣ 6 := by decide
    have h9c : ¬ (3 : ℤ) ^ 2 ∣ 6 := by decide
    have hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
    exact (prime_not_dvd_index_quadrinomial_case3 θ (by omega : 4 < 5) hmin h3a h3b h3c).mpr h9c
  have hidx1 : θ.index = 1 := by
    by_contra hne1
    obtain ⟨q, hq, hqidx⟩ := Nat.exists_prime_and_dvd hne1
    have hdiscr_eq := θ.discr_minpoly_eq_index_sq_mul_discr
    rw [hmin, hdiscr] at hdiscr_eq
    have hq2 : q ^ 2 ∣ 3 ^ 3 * 5 * 18691 := by
      refine Int.ofNat_dvd.mp (dvd_trans (pow_dvd_pow_of_dvd (Int.ofNat_dvd.mpr hqidx) 2) ?_)
      exact ⟨NumberField.discr (AdjoinRoot ((quadrinomial 5 1 3 6).map (algebraMap ℤ ℚ))),
        hdiscr_eq⟩
    have hq_le : q ^ 2 ≤ 3 ^ 3 * 5 * 18691 := Nat.le_of_dvd (by decide) hq2
    have hq_dvd : q ∣ 3 ^ 3 * 5 * 18691 := dvd_trans ⟨q, sq q⟩ hq2
    have hp18691 : Nat.Prime 18691 :=
      prime_of_forall_lt_not_dvd (by decide) (by decide : 18691 < 137 ^ 2) (by decide)
    rcases hq.dvd_mul.mp hq_dvd with hq35 | hq18691
    · rcases hq.dvd_mul.mp hq35 with hq3_pow | hq5
      · have hq_eq : q = 3 :=
          (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hq3_pow)
        subst hq_eq; exact hndvd3 hqidx
      · have hq_eq : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp hq5
        subst hq_eq; revert hq2; decide
    · have hq_eq : q = 18691 := (Nat.prime_dvd_prime_iff_eq hq hp18691).mp hq18691
      subst hq_eq; omega
  exact ⟨hdiscr, hndvd3, hidx1, θ.index_eq_one_iff.mp hidx1⟩

/-- **Example 4.3 (Section 4, lines 508–510).** For `f(X) = X^6 + 9 X^5 + 3 X + 18`
(`n = 6`, `a = 9`, `b = 3`, `c = 18`, `k = 4`), `3 ∣ [𝓞 K : ℤ[θ]]` and `ℤ[θ] ≠ 𝓞 K`. -/
theorem example_4_3 :
    let f : ℤ[X] := quadrinomial 6 9 3 18
    have hf_mon : f.Monic := monic_quadrinomial (by omega) 9 3 18
    have hf_irr : Irreducible (f.map (algebraMap ℤ ℚ)) :=
      irreducible_map_rat_of_monic hf_mon irr_quad_6_9_3_18
    let _ : Fact (Irreducible (f.map (algebraMap ℤ ℚ))) := ⟨hf_irr⟩
    let θ := adjoinRootIntegralPrimitiveElement f hf_mon
    3 ∣ θ.index ∧ θ.adjoin ≠ ⊤ := by
  dsimp only
  have hf_mon : (quadrinomial 6 9 3 18).Monic := monic_quadrinomial (by omega) 9 3 18
  have hf_irr : Irreducible ((quadrinomial 6 9 3 18).map (algebraMap ℤ ℚ)) :=
    irreducible_map_rat_of_monic hf_mon irr_quad_6_9_3_18
  let _ : Fact (Irreducible ((quadrinomial 6 9 3 18).map (algebraMap ℤ ℚ))) := ⟨hf_irr⟩
  let θ := adjoinRootIntegralPrimitiveElement (quadrinomial 6 9 3 18) hf_mon
  have hmin : minpoly ℤ θ.1 = quadrinomial 6 9 3 18 :=
    minpoly_adjoinRootIntegralPrimitiveElement _ hf_mon
  have hdvd3 : 3 ∣ θ.index := by
    have h3a : (3 : ℤ) ∣ 9 := by decide
    have h3b : (3 : ℤ) ∣ 3 := by decide
    have h3c : (3 : ℤ) ∣ 18 := by decide
    have h9c : (3 : ℤ) ^ 2 ∣ 18 := by decide
    have hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hiff := prime_not_dvd_index_quadrinomial_case1 θ (by omega : 4 < 6) hmin h3a h3b h3c
    rw [thm12Case1_def] at hiff
    tauto
  refine ⟨hdvd3, ?_⟩
  intro hadj
  have h1 : θ.index = 1 := θ.index_eq_one_iff.mpr hadj
  rw [h1] at hdvd3
  revert hdvd3; decide

/-- **Example 4.4 (`\label{ex}`, Section 4, lines 512–514).** For
`f(X) = X^30030 + 44100 X^30029 + 143 X + 7507` (`n = 30030`, `a = 44100`, `b = 143`, `c = 7507`,
`k = 20449`), none of the primes `2, 3, 5, 7, 11, 13, 7507` divides `discr(f)`. -/
theorem example_4_4 :
    ∀ p ∈ ({2, 3, 5, 7, 11, 13, 7507} : Finset ℕ),
      ¬ (p : ℤ) ∣ (quadrinomial 30030 44100 143 7507).discr := by
  intro p hp
  have hsq : (30030 : ℤ) ^ 2 = 44100 * (20449 : ℕ) := by decide
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_dvd_discr_quadrinomial_of_dvd_of_not_dvd (by omega) Nat.prime_two hsq
      (by decide) (by decide)
  · exact not_dvd_discr_quadrinomial_of_dvd_of_not_dvd (by omega) (by decide) hsq
      (by decide) (by decide)
  · exact not_dvd_discr_quadrinomial_of_dvd_of_not_dvd (by omega) (by decide) hsq
      (by decide) (by decide)
  · exact not_dvd_discr_quadrinomial_of_dvd_of_not_dvd (by omega) (by decide) hsq
      (by decide) (by decide)
  · exact not_dvd_discr_quadrinomial_of_not_dvd_of_dvd_b_of_dvd_n (by omega) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  · exact not_dvd_discr_quadrinomial_of_not_dvd_of_dvd_b_of_dvd_n (by omega) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  · have hp7507 : Nat.Prime 7507 :=
      prime_of_forall_lt_not_dvd (by decide) (by decide : 7507 < 87 ^ 2) (by decide)
    exact not_dvd_discr_quadrinomial_of_not_dvd_of_dvd_c_of_dvd_sub_two (by omega)
      hp7507 (by decide) (dvd_refl _) ⟨4, by norm_num⟩

/-! ### 3. Intended-Domain Counterexamples for Errata 2, 3, and 4 -/

/-- **Erratum 2 counterexample (Lemma 2.5 `\label{L6}` & Theorem 1.2(3)).** For
`(n, a, b, c, k, p) = (5, 25, 3, 84, 1, 3)` (`n^2 = a k`, `gcd(a, k) = 1`, `X^5 + 25 X^4 + 3 X + 84`
irreducible), `3 ∤ a`, `3 ∣ b`, `3 ∣ c`, and `3 ∤ [𝓞 K : ℤ[θ]]` (`3^2 ∤ c`), even though
`3^2 ∣ (a * b - c)` (`25 * 3 - 84 = -9`). -/
theorem erratum_2_lemma_2_5_counterexample :
    let f : ℤ[X] := quadrinomial 5 25 3 84
    have hf_mon : f.Monic := monic_quadrinomial (by omega) 25 3 84
    have hf_irr : Irreducible (f.map (algebraMap ℤ ℚ)) :=
      irreducible_map_rat_of_monic hf_mon irr_quad_5_25_3_84
    let _ : Fact (Irreducible (f.map (algebraMap ℤ ℚ))) := ⟨hf_irr⟩
    let θ := adjoinRootIntegralPrimitiveElement f hf_mon
    (5 : ℤ) ^ 2 = 25 * (1 : ℕ) ∧ Int.gcd 25 1 = 1 ∧
      ¬ 3 ∣ θ.index ∧ (3 : ℤ) ^ 2 ∣ (25 * 3 - 84) := by
  dsimp only
  have hf_mon : (quadrinomial 5 25 3 84).Monic := monic_quadrinomial (by omega) 25 3 84
  have hf_irr : Irreducible ((quadrinomial 5 25 3 84).map (algebraMap ℤ ℚ)) :=
    irreducible_map_rat_of_monic hf_mon irr_quad_5_25_3_84
  let _ : Fact (Irreducible ((quadrinomial 5 25 3 84).map (algebraMap ℤ ℚ))) := ⟨hf_irr⟩
  let θ := adjoinRootIntegralPrimitiveElement (quadrinomial 5 25 3 84) hf_mon
  have hmin : minpoly ℤ θ.1 = quadrinomial 5 25 3 84 :=
    minpoly_adjoinRootIntegralPrimitiveElement _ hf_mon
  have h3a : ¬ (3 : ℤ) ∣ 25 := by decide
  have h3b : (3 : ℤ) ∣ 3 := by decide
  have h3c : (3 : ℤ) ∣ 84 := by decide
  have h9c : ¬ (3 : ℤ) ^ 2 ∣ 84 := by decide
  have hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨by decide, by decide, ?_, by decide⟩
  exact (prime_not_dvd_index_quadrinomial_case3 θ (by omega : 4 < 5) hmin h3a h3b h3c).mpr h9c

/-- **Erratum 3 counterexample (Proposition 1.4 `\label{P1}`).** For
`(n, a, b, c, k, p) = (10, 100, 5, 15, 1, 3)` (`n^2 = a k`, `gcd(a, k) = 1`, `n` even,
`X^10 + 100 X^9 + 5 X + 15` irreducible), `3 ∤ a`, `3 ∤ b`, `3 ∣ c`, and `3 ∣ (n - 1)`, we have
`3 ∤ NumberField.discr K`, whereas the preprint's binomial sum evaluates to `127 ≡ 1 (mod 3)`. -/
theorem erratum_3_prop_1_4_counterexample :
    let f : ℤ[X] := quadrinomial 10 100 5 15
    have hf_mon : f.Monic := monic_quadrinomial (by omega) 100 5 15
    have hf_irr : Irreducible (f.map (algebraMap ℤ ℚ)) :=
      irreducible_map_rat_of_monic hf_mon irr_quad_10_100_5_15
    let _ : Fact (Irreducible (f.map (algebraMap ℤ ℚ))) := ⟨hf_irr⟩
    let K := AdjoinRoot (f.map (algebraMap ℤ ℚ))
    ¬ (3 : ℤ) ∣ NumberField.discr K ∧
      (∑ i ∈ Finset.range 4, (Nat.choose 7 (2 * i) : ℚ) * (8 : ℚ) / (8 - 2 * i)) = 127 := by
  dsimp only
  have hf_mon : (quadrinomial 10 100 5 15).Monic := monic_quadrinomial (by omega) 100 5 15
  have hf_irr : Irreducible ((quadrinomial 10 100 5 15).map (algebraMap ℤ ℚ)) :=
    irreducible_map_rat_of_monic hf_mon irr_quad_10_100_5_15
  let _ : Fact (Irreducible ((quadrinomial 10 100 5 15).map (algebraMap ℤ ℚ))) := ⟨hf_irr⟩
  let θ := adjoinRootIntegralPrimitiveElement (quadrinomial 10 100 5 15) hf_mon
  have hmin : minpoly ℤ θ.1 = quadrinomial 10 100 5 15 :=
    minpoly_adjoinRootIntegralPrimitiveElement _ hf_mon
  refine ⟨(not_dvd_field_discr_of_not_dvd_of_dvd_c_of_dvd_sub_one θ (by omega : 4 < 10) hmin
    (by decide : Nat.Prime 3) (by decide) (by decide) (by decide) (by decide)).2, ?_⟩
  norm_num [Finset.sum_range_succ, Nat.choose]

/-- **Erratum 4(a) counterexample (Theorem 1.2(6)(I)(i)).** For
`(n, a, b, c, k, p) = (10, 4, 2, 26, 25, 3)` (`n^2 = a k`, `gcd(a, k) = 1`, `3 ∤ abc`,
`3 ∣ (n - 1)`, `ab ≡ c (mod 3)`, `X^10 + 4 X^9 + 2 X + 26` irreducible), `3 ∤ [𝓞 K : ℤ[θ]]`
(because `(-v₀)^9 + b v₁^9 = 674^9 + 2(-170)^9 ≡ 1 ≢ 0 (mod 3)`), whereas both:
1. using `p^r = 3^0 = 1` instead of `p^{r₀} = 3^2 = 9` in `v₀` yields `(26 + 4(-2)^1)/3 = 6`
   instead of `v₀ = -674`, and
2. the preprint's degree-`n` expression `(-v₀)^10 + a v₁ (-v₀)^9 - b v₁^9 v₀ + c v₁^10` is
   divisible by `-v₀ + a v₁ = -6` and hence divisible by `3`. -/
theorem erratum_4a_case6_sub1_counterexample :
    let f : ℤ[X] := quadrinomial 10 4 2 26
    have hf_mon : f.Monic := monic_quadrinomial (by omega) 4 2 26
    have hf_irr : Irreducible (f.map (algebraMap ℤ ℚ)) :=
      irreducible_map_rat_of_monic hf_mon irr_quad_10_4_2_26
    let _ : Fact (Irreducible (f.map (algebraMap ℤ ℚ))) := ⟨hf_irr⟩
    let θ := adjoinRootIntegralPrimitiveElement f hf_mon
    let v₁ : ℤ := (2 + (-2 : ℤ) ^ (3 ^ 2)) / 3
    let v₀ : ℤ := (26 + 4 * (-2 : ℤ) ^ (3 ^ 2)) / 3
    let v₀_wrong : ℤ := (26 + 4 * (-2 : ℤ) ^ (3 ^ 0)) / 3
    ¬ 3 ∣ θ.index ∧ ¬ (3 : ℤ) ∣ v₀ ∧ (3 : ℤ) ∣ v₀_wrong ∧
      (3 : ℤ) ∣ ((-v₀) ^ 10 + 4 * v₁ * (-v₀) ^ 9 - 2 * v₁ ^ 9 * v₀ + 26 * v₁ ^ 10) := by
  dsimp only
  have hf_mon : (quadrinomial 10 4 2 26).Monic := monic_quadrinomial (by omega) 4 2 26
  have hf_irr : Irreducible ((quadrinomial 10 4 2 26).map (algebraMap ℤ ℚ)) :=
    irreducible_map_rat_of_monic hf_mon irr_quad_10_4_2_26
  let _ : Fact (Irreducible ((quadrinomial 10 4 2 26).map (algebraMap ℤ ℚ))) := ⟨hf_irr⟩
  let θ := adjoinRootIntegralPrimitiveElement (quadrinomial 10 4 2 26) hf_mon
  have hmin : minpoly ℤ θ.1 = quadrinomial 10 4 2 26 :=
    minpoly_adjoinRootIntegralPrimitiveElement _ hf_mon
  have hndvd3 : ¬ 3 ∣ θ.index := by
    have hr0 : (10 - 1 : ℕ).factorization 3 = 2 := by
      have h9 : (9 : ℕ) = 3 ^ 2 := by decide
      rw [show 10 - 1 = 9 by omega, h9, Nat.Prime.factorization_pow (by decide : Nat.Prime 3)]
      simp
    have hcond : thm12Case6OddSub1 10 4 2 26 3 := by
      rw [thm12Case6OddSub1_def]
      dsimp only
      rw [hr0]
      right; right
      decide
    have hodd : Odd 3 := by decide
    have habc : ¬ (3 : ℤ) ∣ (4 * 2 * 26) := by decide
    have hpn1 : (3 : ℤ) ∣ ((10 : ℤ) - 1) := by decide
    have hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
    exact (prime_not_dvd_index_quadrinomial_case6_odd_sub1 θ (by omega : 4 < 10) hmin
      hodd habc hpn1).mpr hcond
  exact ⟨hndvd3, by decide, by decide, by decide⟩

/-- **Erratum 4(b) counterexample (Theorem 1.2(6)(I)(ii)).** For
`(n, a, b, c, k, p) = (5, 1, 1, 17, 25, 5)` (`n^2 = a k`, `gcd(a, k) = 1`, `5 ∤ abc`, `5 ∣ n`,
`X^5 + X^4 + X + 17` irreducible), `5 ∤ [𝓞 K : ℤ[θ]]` because the unique repeated root of
`f mod 5` is `ζ = 4` (`-1 - 2 = 2` vs `-1 + 2 = 1`), whereas the preprint's radical condition
`a (-a + [a^2 - c a b⁻¹]^{1/2})^{n-2} ≠ b` fails at the non-repeated quadratic root `1`
(`1 * (-1 + 2)^3 = 1 = b` in `ZMod 5`). -/
theorem erratum_4b_case6_sub2_counterexample :
    let f : ℤ[X] := quadrinomial 5 1 1 17
    have hf_mon : f.Monic := monic_quadrinomial (by omega) 1 1 17
    have hf_irr : Irreducible (f.map (algebraMap ℤ ℚ)) :=
      irreducible_map_rat_of_monic hf_mon irr_quad_5_1_1_17
    let _ : Fact (Irreducible (f.map (algebraMap ℤ ℚ))) := ⟨hf_irr⟩
    let θ := adjoinRootIntegralPrimitiveElement f hf_mon
    ¬ 5 ∣ θ.index ∧
      ((1 : ZMod 5) ^ 2 - (17 : ZMod 5) * 1 * (1 : ZMod 5)⁻¹ = 2 ^ 2 ∧
        (1 : ZMod 5) * (-(1 : ZMod 5) + 2) ^ (5 - 2) = (1 : ZMod 5)) := by
  dsimp only
  have hf_mon : (quadrinomial 5 1 1 17).Monic := monic_quadrinomial (by omega) 1 1 17
  have hf_irr : Irreducible ((quadrinomial 5 1 1 17).map (algebraMap ℤ ℚ)) :=
    irreducible_map_rat_of_monic hf_mon irr_quad_5_1_1_17
  let _ : Fact (Irreducible ((quadrinomial 5 1 1 17).map (algebraMap ℤ ℚ))) := ⟨hf_irr⟩
  let θ := adjoinRootIntegralPrimitiveElement (quadrinomial 5 1 1 17) hf_mon
  have hmin : minpoly ℤ θ.1 = quadrinomial 5 1 1 17 :=
    minpoly_adjoinRootIntegralPrimitiveElement _ hf_mon
  have hndvd5 : ¬ 5 ∣ θ.index := by
    have hm2 : (Int.castRingHom (ZMod 5)) (-2) = 3 := by decide
    have hm8 : (Int.castRingHom (ZMod 5)) (-8) = 2 := by decide
    have hm10 : (Int.castRingHom (ZMod 5)) (-10) = 0 := by decide
    have hm3 : (Int.castRingHom (ZMod 5)) (-3) = 2 := by decide
    have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
    let φ : Fin 2 → (ZMod 5)[X] := ![X + C 4, X ^ 3 + C 3 * X ^ 2 + C 2]
    let Φ : Fin 2 → ℤ[X] := ![X + C 4, X ^ 3 + C 3 * X ^ 2 + C 2]
    let e : Fin 2 → ℕ := ![2, 1]
    let M : ℤ[X] := C (-2) * X ^ 4 + C (-8) * X ^ 3 + C (-10) * X ^ 2 + C (-3) * X + C (-3)
    have hφ : ∀ i : Fin 2, Irreducible (φ i) := by
      intro i
      fin_cases i
      · dsimp [φ]
        exact Polynomial.irreducible_of_degree_eq_one (degree_X_add_C (4 : ZMod 5))
      · have hdeg3 : (X ^ 3 + C (3 : ZMod 5) * X ^ 2 + C 2).natDegree = 3 := by compute_degree!
        refine irreducible_of_isCoprime_X_pow_sub_X _ (by dsimp [φ]; omega) fun k hk ↦ ?_
        dsimp [φ] at hk ⊢
        rw [hdeg3] at hk
        fin_cases hk
        refine ⟨3 * X ^ 4 + 4 * X ^ 3 + 4 * X ^ 2 + 2 * X + 3, 2 * X ^ 2 + 2 * X + 4,
          zmod5_poly_eq_of_sub
            (R := X ^ 7 + 3 * X ^ 6 + 4 * X ^ 5 + 4 * X ^ 4 + 3 * X ^ 3 + 3 * X ^ 2 + 1) ?_⟩
        simp only [C_ofNat]
        ring
    have hφm : ∀ i : Fin 2, (φ i).Monic := by
      intro i
      fin_cases i
      · exact monic_X_add_C (4 : ZMod 5)
      · dsimp [φ]; monicity!
    have hinj : Function.Injective φ := injective_fin2_of_ne φ
      fun h ↦ by
        have hc := congrArg Polynomial.natDegree h
        dsimp [φ] at hc
        have hd0 : (X + C (4 : ZMod 5)).natDegree = 1 := natDegree_X_add_C _
        have hd1 : (X ^ 3 + C (3 : ZMod 5) * X ^ 2 + C 2).natDegree = 3 := by compute_degree!
        omega
    have hΦ : ∀ i : Fin 2, (Φ i).map (Int.castRingHom (ZMod 5)) = φ i := by
      intro i
      fin_cases i <;> dsimp [Φ, φ] <;> simp [C_ofNat]
    have hM : C (5 : ℤ) * M = minpoly ℤ θ.1 - ∏ i : Fin 2, Φ i ^ e i := by
      rw [hmin, quadrinomial_def, Fin.prod_univ_two]
      dsimp [Φ, e, M]
      simp only [C_ofNat, C_1, map_neg]
      ring
    rw [dedekind_criterion_iff θ hφ hφm hinj (fun i ↦ by fin_cases i <;> decide) hΦ hM]
    intro i
    fin_cases i
    · right
      intro hdvd
      have h5 : (5 : ZMod 5) = 0 := CharP.cast_eq_zero (ZMod 5) 5
      have heval0 : (M.map (Int.castRingHom (ZMod 5))).eval (1 : ZMod 5) = 0 := by
        obtain ⟨Q, hQ⟩ := hdvd
        have h := congrArg (Polynomial.eval (1 : ZMod 5)) hQ
        dsimp [φ] at h
        simp only [eval_mul, eval_add, eval_X, eval_C] at h
        have h14 : (1 : ZMod 5) + 4 = 0 := by
          calc
            (1 : ZMod 5) + 4 = 5 := by norm_num
            _ = 0 := h5
        rw [h14, zero_mul] at h
        exact h
      have heval4 : (M.map (Int.castRingHom (ZMod 5))).eval (1 : ZMod 5) = 4 := by
        dsimp [M]
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
          Polynomial.map_X, eval_add, eval_mul, eval_pow, eval_X, eval_C, hm2, hm8, hm10, hm3,
          one_pow, mul_one]
        calc
          (3 : ZMod 5) + 2 + 0 + 2 + 2 = 4 + 5 := by norm_num
          _ = 4 + 0 := by rw [h5]
          _ = 4 := add_zero 4
      rw [heval4] at heval0
      have h40 : (4 : ZMod 5) = 0 := heval0
      have h10 : (1 : ZMod 5) = 0 := by
        calc
          (1 : ZMod 5) = 5 - 4 := by norm_num
          _ = 0 - 0 := by rw [h5, h40]
          _ = 0 := sub_zero 0
      exact one_ne_zero h10
    · left; rfl
  have h17_zmod : (17 : ZMod 5) = 2 := by decide
  have hinv1 : (1 : ZMod 5)⁻¹ = 1 := by simp
  refine ⟨hndvd5, ?_, by decide⟩
  rw [h17_zmod, hinv1]
  decide

/-- **Erratum 4(c) counterexample (Theorem 1.2(6)(I)(iii)).** For
`(n, a, b, c, k, p) = (7, 1, 2, 11, 49, 5)` (`n^2 = a k`, `gcd(a, k) = 1`, `5 ∤ abc`,
`5 ∤ n(n - 1)`, `X^7 + X^6 + 2 X + 11` irreducible), `5 ∤ [𝓞 K : ℤ[θ]]` because the unique
repeated root of `f mod 5` is `ζ = 1` where `M mod 5` evaluates to `3 ≠ 0`, whereas in
Theorem 1.2(6)(I)(iii) the quadratic `X^2 + q₁ X + q₀ = X^2 + X + 3 = (X - 1)(X - 3)` fails the
first disjunct at `ζ = 1` (`l₁ = 2`) and fails coprimality with `M mod 5` at the non-repeated
root `ζ = 3` (`(M mod 5)(3) = 0`). -/
theorem erratum_4c_case6_sub3_counterexample :
    let f : ℤ[X] := quadrinomial 7 1 2 11
    have hf_mon : f.Monic := monic_quadrinomial (by omega) 1 2 11
    have hf_irr : Irreducible (f.map (algebraMap ℤ ℚ)) :=
      irreducible_map_rat_of_monic hf_mon irr_quad_7_1_2_11
    let _ : Fact (Irreducible (f.map (algebraMap ℤ ℚ))) := ⟨hf_irr⟩
    let θ := adjoinRootIntegralPrimitiveElement f hf_mon
    let d : ZMod 5 := (2 : ZMod 5) - (7 : ZMod 5) * 2
    let q₁ : ZMod 5 := d⁻¹ * ((1 : ZMod 5) * 2 - ((7 : ZMod 5) - 1) * 1 * 2 - (11 : ZMod 5) * 7)
    let q₀ : ZMod 5 := -(d⁻¹ * (((7 : ZMod 5) - 1) * 1 * 11))
    ¬ 5 ∣ θ.index ∧
      q₁ = 1 ∧ q₀ = 3 ∧
      ((2 : ZMod 5) ^ (7 - 2) * ((7 : ZMod 5) * 2 + 2 * 1 * ((7 : ZMod 5) - 1)) +
        2 ^ (7 - 1) * 2 = 0) := by
  dsimp only
  have hf_mon : (quadrinomial 7 1 2 11).Monic := monic_quadrinomial (by omega) 1 2 11
  have hf_irr : Irreducible ((quadrinomial 7 1 2 11).map (algebraMap ℤ ℚ)) :=
    irreducible_map_rat_of_monic hf_mon irr_quad_7_1_2_11
  let _ : Fact (Irreducible ((quadrinomial 7 1 2 11).map (algebraMap ℤ ℚ))) := ⟨hf_irr⟩
  let θ := adjoinRootIntegralPrimitiveElement (quadrinomial 7 1 2 11) hf_mon
  have hmin : minpoly ℤ θ.1 = quadrinomial 7 1 2 11 :=
    minpoly_adjoinRootIntegralPrimitiveElement _ hf_mon
  have h7_zmod : (7 : ZMod 5) = 2 := by decide
  have h11_zmod : (11 : ZMod 5) = 1 := by decide
  have hinv_zmod : ((2 : ZMod 5) - 2 * 2)⁻¹ = 2 := by
    have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hne : ((2 : ZMod 5) - 2 * 2) ≠ 0 := by
      have h5 : (5 : ZMod 5) = 0 := CharP.cast_eq_zero (ZMod 5) 5
      intro h0
      have h30 : (3 : ZMod 5) = 0 := by
        calc
          (3 : ZMod 5) = ((2 : ZMod 5) - 2 * 2) + 5 := by norm_num
          _ = 0 + 0 := by rw [h0, h5]
          _ = 0 := add_zero 0
      have h10 : (1 : ZMod 5) = 0 := by
        calc
          (1 : ZMod 5) = 2 * 3 - 5 := by norm_num
          _ = 2 * 0 - 0 := by rw [h30, h5]
          _ = 0 := by ring
      exact one_ne_zero h10
    apply mul_left_cancel₀ hne
    rw [mul_inv_cancel₀ hne]
    have h5 : (5 : ZMod 5) = 0 := CharP.cast_eq_zero (ZMod 5) 5
    calc
      ((2 : ZMod 5) - 2 * 2) * 2 = 1 - 5 := by norm_num
      _ = 1 := by rw [h5, sub_zero]
  have hq1_val : (((2 : ZMod 5) - (7 : ZMod 5) * 2)⁻¹ *
      ((1 : ZMod 5) * 2 - ((7 : ZMod 5) - 1) * 1 * 2 - (11 : ZMod 5) * 7)) = 1 := by
    rw [h7_zmod, h11_zmod, hinv_zmod]
    decide
  have hq0_val : (-(((2 : ZMod 5) - (7 : ZMod 5) * 2)⁻¹ *
      (((7 : ZMod 5) - 1) * 1 * 11))) = 3 := by
    rw [h7_zmod, h11_zmod, hinv_zmod]
    decide
  have hndvd5 : ¬ 5 ∣ θ.index := by
    have hm2 : (Int.castRingHom (ZMod 5)) (-2) = 3 := by decide
    have hm8 : (Int.castRingHom (ZMod 5)) (-8) = 2 := by decide
    have hm10 : (Int.castRingHom (ZMod 5)) (-10) = 0 := by decide
    have hm4 : (Int.castRingHom (ZMod 5)) (-4) = 1 := by decide
    have hm13 : (Int.castRingHom (ZMod 5)) (-13) = 2 := by decide
    have hm14 : (Int.castRingHom (ZMod 5)) (-14) = 1 := by decide
    have hm1 : (Int.castRingHom (ZMod 5)) (-1) = 4 := by decide
    have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
    let φ : Fin 2 → (ZMod 5)[X] :=
      ![X + C 4, X ^ 5 + C 3 * X ^ 4 + C 2 * X ^ 2 + C 4 * X + C 1]
    let Φ : Fin 2 → ℤ[X] :=
      ![X + C 4, X ^ 5 + C 3 * X ^ 4 + C 2 * X ^ 2 + C 4 * X + C 1]
    let e : Fin 2 → ℕ := ![2, 1]
    let M : ℤ[X] :=
      C (-2) * X ^ 6 + C (-8) * X ^ 5 + C (-10) * X ^ 4 + C (-4) * X ^ 3 +
        C (-13) * X ^ 2 + C (-14) * X + C (-1)
    have hφ : ∀ i : Fin 2, Irreducible (φ i) := by
      intro i
      fin_cases i
      · dsimp [φ]
        exact Polynomial.irreducible_of_degree_eq_one (degree_X_add_C (4 : ZMod 5))
      · have hdeg5 :
            (X ^ 5 + C (3 : ZMod 5) * X ^ 4 + C 2 * X ^ 2 + C 4 * X + C 1).natDegree = 5 := by
          compute_degree!
        refine irreducible_of_isCoprime_X_pow_sub_X _ (by dsimp [φ]; omega) fun k hk ↦ ?_
        dsimp [φ] at hk ⊢
        rw [hdeg5] at hk
        fin_cases hk
        · refine ⟨X ^ 4 + 4 * X ^ 2 + 1, 4 * X ^ 4 + 2 * X ^ 3 + X ^ 2 + X + 4,
            zmod5_poly_eq_of_sub
              (R := X ^ 9 + X ^ 8 + X ^ 7 + 3 * X ^ 6 + X ^ 5 + 2 * X ^ 4 + 3 * X ^ 3 + X ^ 2) ?_⟩
          simp only [C_ofNat, C_1]
          ring
        · set P5 : (ZMod 5)[X] := X ^ 5 + 3 * X ^ 4 + 2 * X ^ 2 + 4 * X + 1
          have hP5_eq : X ^ 5 + C (3 : ZMod 5) * X ^ 4 + C 2 * X ^ 2 + C 4 * X + C 1 = P5 := by
            dsimp [P5]; simp only [C_ofNat, C_1]
          rw [hP5_eq]
          have hr5 : P5 ∣ (X ^ 5 - (2 * X ^ 4 + 3 * X ^ 2 + X + 4)) := by
            refine ⟨1, zmod5_poly_eq_of_sub (R := -X ^ 4 - X ^ 2 - X - 1) ?_⟩
            dsimp [P5]; ring
          have hr10 : P5 ∣ (X ^ 10 - (2 * X ^ 4 + 4 * X ^ 3 + X ^ 2 + 2 * X + 4)) := by
            have hstep1 : P5 ∣ ((2 * X ^ 4 + 3 * X ^ 2 + X + 4) ^ 2 -
                (2 * X ^ 4 + 4 * X ^ 3 + X ^ 2 + 2 * X + 4)) := by
              refine ⟨4 * X ^ 3 + 3 * X ^ 2 + 3 * X + 2, zmod5_poly_eq_of_sub
                (R := -3 * X ^ 7 - 3 * X ^ 5 - X ^ 4 - 4 * X ^ 3 + X ^ 2 - X + 2) ?_⟩
              dsimp [P5]; ring
            have h10 : (X ^ 10 - (2 * X ^ 4 + 4 * X ^ 3 + X ^ 2 + 2 * X + 4) : (ZMod 5)[X]) =
                (X ^ 5 + (2 * X ^ 4 + 3 * X ^ 2 + X + 4)) *
                  (X ^ 5 - (2 * X ^ 4 + 3 * X ^ 2 + X + 4)) +
                  ((2 * X ^ 4 + 3 * X ^ 2 + X + 4) ^ 2 -
                    (2 * X ^ 4 + 4 * X ^ 3 + X ^ 2 + 2 * X + 4)) := by ring
            rw [h10]; exact dvd_add (dvd_mul_of_dvd_right hr5 _) hstep1
          have hr20 : P5 ∣ (X ^ 20 - (2 * X ^ 4 + 3 * X ^ 2 + 2 * X + 2)) := by
            have hstep2 : P5 ∣ ((2 * X ^ 4 + 4 * X ^ 3 + X ^ 2 + 2 * X + 4) ^ 2 -
                (2 * X ^ 4 + 3 * X ^ 2 + 2 * X + 2)) := by
              refine ⟨4 * X ^ 3 + 4 * X ^ 2 + 3 * X + 4, zmod5_poly_eq_of_sub
                (R := X ^ 6 - X ^ 5 - X ^ 4 + 2 * X ^ 3 - 3 * X ^ 2 - X + 2) ?_⟩
              dsimp [P5]; ring
            have h20 : (X ^ 20 - (2 * X ^ 4 + 3 * X ^ 2 + 2 * X + 2) : (ZMod 5)[X]) =
                (X ^ 10 + (2 * X ^ 4 + 4 * X ^ 3 + X ^ 2 + 2 * X + 4)) *
                  (X ^ 10 - (2 * X ^ 4 + 4 * X ^ 3 + X ^ 2 + 2 * X + 4)) +
                  ((2 * X ^ 4 + 4 * X ^ 3 + X ^ 2 + 2 * X + 4) ^ 2 -
                    (2 * X ^ 4 + 3 * X ^ 2 + 2 * X + 2)) := by ring
            rw [h20]; exact dvd_add (dvd_mul_of_dvd_right hr10 _) hstep2
          have hsub : P5 ∣ ((X ^ (5 ^ 2) - X) - (2 * X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 + 4)) := by
            have hrem : P5 ∣ (X ^ 5 * (2 * X ^ 4 + 3 * X ^ 2 + 2 * X + 2) - X -
                (2 * X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 + 4)) := by
              refine ⟨2 * X ^ 4 + 4 * X ^ 3 + X ^ 2 + 1, zmod5_poly_eq_of_sub
                (R := -2 * X ^ 8 - 2 * X ^ 7 - X ^ 6 - 3 * X ^ 5 - 5 * X ^ 4 -
                  2 * X ^ 3 - X ^ 2 - X - 1) ?_⟩
              dsimp [P5]; ring
            have h25 : (X ^ (5 ^ 2) - X - (2 * X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 + 4) : (ZMod 5)[X]) =
                X ^ 5 * (X ^ 20 - (2 * X ^ 4 + 3 * X ^ 2 + 2 * X + 2)) +
                  (X ^ 5 * (2 * X ^ 4 + 3 * X ^ 2 + 2 * X + 2) - X -
                    (2 * X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 + 4)) := by ring
            rw [h25]; exact dvd_add (dvd_mul_of_dvd_right hr20 _) hrem
          refine isCoprime_of_dvd_sub hsub ⟨X ^ 3 + 4 * X ^ 2 + 3 * X + 3,
            2 * X ^ 4 + 2 * X ^ 3 + X ^ 2 + 2, zmod5_poly_eq_of_sub
              (R := X ^ 8 + 3 * X ^ 7 + 5 * X ^ 6 + 4 * X ^ 5 + 7 * X ^ 4 + 7 * X ^ 3 +
                6 * X ^ 2 + 3 * X + 2) ?_⟩
          dsimp [P5]; ring
    have hφm : ∀ i : Fin 2, (φ i).Monic := by
      intro i
      fin_cases i
      · exact monic_X_add_C (4 : ZMod 5)
      · dsimp [φ]; monicity!
    have hinj : Function.Injective φ := injective_fin2_of_ne φ
      fun h ↦ by
        have hc := congrArg Polynomial.natDegree h
        dsimp [φ] at hc
        have hd0 : (X + C (4 : ZMod 5)).natDegree = 1 := natDegree_X_add_C _
        have hd1 :
            (X ^ 5 + C (3 : ZMod 5) * X ^ 4 + C 2 * X ^ 2 + C 4 * X + C 1).natDegree = 5 := by
          compute_degree!
        omega
    have hΦ : ∀ i : Fin 2, (Φ i).map (Int.castRingHom (ZMod 5)) = φ i := by
      intro i
      fin_cases i <;> dsimp [Φ, φ] <;> simp [C_ofNat, C_1]
    have hM : C (5 : ℤ) * M = minpoly ℤ θ.1 - ∏ i : Fin 2, Φ i ^ e i := by
      rw [hmin, quadrinomial_def, Fin.prod_univ_two]
      dsimp [Φ, e, M]
      simp only [C_ofNat, C_1, map_neg]
      ring
    rw [dedekind_criterion_iff θ hφ hφm hinj (fun i ↦ by fin_cases i <;> decide) hΦ hM]
    intro i
    fin_cases i
    · right
      intro hdvd
      have h5 : (5 : ZMod 5) = 0 := CharP.cast_eq_zero (ZMod 5) 5
      have heval0 : (M.map (Int.castRingHom (ZMod 5))).eval (1 : ZMod 5) = 0 := by
        obtain ⟨Q, hQ⟩ := hdvd
        have h := congrArg (Polynomial.eval (1 : ZMod 5)) hQ
        dsimp [φ] at h
        simp only [eval_mul, eval_add, eval_X, eval_C] at h
        have h14 : (1 : ZMod 5) + 4 = 0 := by
          calc
            (1 : ZMod 5) + 4 = 5 := by norm_num
            _ = 0 := h5
        rw [h14, zero_mul] at h
        exact h
      have heval3 : (M.map (Int.castRingHom (ZMod 5))).eval (1 : ZMod 5) = 3 := by
        dsimp [M]
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
          Polynomial.map_X, eval_add, eval_mul, eval_pow, eval_X, eval_C, hm2, hm8, hm10, hm4,
          hm13, hm14, hm1, one_pow, mul_one]
        calc
          (3 : ZMod 5) + 2 + 0 + 1 + 2 + 1 + 4 = 3 + 2 * 5 := by norm_num
          _ = 3 + 2 * 0 := by rw [h5]
          _ = 3 := by ring
      rw [heval3] at heval0
      have h30 : (3 : ZMod 5) = 0 := heval0
      have h10 : (1 : ZMod 5) = 0 := by
        calc
          (1 : ZMod 5) = 2 * 3 - 5 := by norm_num
          _ = 2 * 0 - 0 := by rw [h30, h5]
          _ = 0 := by ring
      exact one_ne_zero h10
    · left; rfl
  refine ⟨hndvd5, hq1_val, hq0_val, ?_⟩
  rw [h7_zmod]
  decide

end Papers.arxiv_2408_14524
