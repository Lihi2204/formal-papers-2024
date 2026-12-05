module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James A. Sellers, Roberto Tauraso,
   "Arithmetic properties of MacMahon-type sums of divisors", arXiv:2411.11404,
   https://arxiv.org/abs/2411.11404, DOI: https://doi.org/10.1007/s11139-025-01097-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Overpartition.AlmostRegular
public import PaperLib.NumberTheory.QSeries.CubicTheta

import PaperLib.Combinatorics.Enumerative.ColoredPartitionCongruence
import PaperLib.NumberTheory.QSeries.QuarticTheta
import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Appendix: The Congruence $\overline{B}_3(15n + 7) \equiv 0 \pmod{5}$

Formalization of Section 8 (Appendix) of Sellers and Tauraso (`arXiv:2411.11404`), proving under
standard Lean axioms that $\overline{B}_3(15n + 7) \equiv 0 \pmod{5}$ for every $n \in \mathbb{N}$.

The proof proceeds along the exact steps of the paper:
1. Establish the Hirschhorn--Sellers $3$-dissection identity for $\overline{p}(3n + 1)$ via the
   $3$-dissection and quartic identity for Ramanujan's $\varphi(X)$ together with
   $\overline{P}(X)\varphi(-X) = 1$, and express it as a denominator-free eta-product identity.
2. Substitute $(-q; -q)_\infty = f_2^3 / (f_1 f_4)$ into the Ballantine--Merca bridge
   $\overline{B}_3(q) f_6 = \overline{P}(q) f_3$ to obtain the eta-product identity for
   $\sum_{n \ge 0} \overline{B}_3(3n + 1)(-q)^n$.
3. Reduce modulo $5$ via $E(X)^5 \equiv E(X^5) \pmod 5$ and Lemke Oliver's eta-quotient
   identities, then show by residue exhaustion modulo $5$ that the $(5, 2)$-dissection of
   $\psi(-X) \sum_{j \ge 1} \left(\frac{j}{3}\right) j X^{j^2 - 1}$ vanishes in
   $(\mathbb{Z}/5\mathbb{Z})\llbracket X \rrbracket$.

## Main declarations (in `Papers.arxiv_2411_11404`)

* `dissect_three_one_rescale_neg_one_overpartitionSeries_mul_ramanujanPhi_pow_four`,
  `mk_overpartitionCount_three_mul_add_one_neg_mul_ramanujanPhi_pow_four`,
  `mk_overpartitionCount_three_mul_add_one_neg_mul_eta`:
  Hirschhorn--Sellers $3n + 1$ overpartition generating-series and eta-product identities.
* `rescale_neg_one_pentagonalSeries_mul_pentagonalSeries_mul_expand_four`,
  `rescale_neg_one_almostRegularOverpartitionSeries_three_mul_expand`,
  `mk_almostRegularOverpartitionCount_three_three_mul_add_one_neg_mul_expand`,
  `mk_almostRegularOverpartitionCount_three_three_mul_add_one_neg_mul_eta`,
  `mk_almostRegularOverpartitionCount_three_three_mul_add_one_neg_mul_pow_five`:
  eta-product identities for $\sum_{n \ge 0} \overline{B}_3(3n + 1)(-X)^n$.
* `mk_almostRegularOverpartitionCount_three_three_mul_add_one_neg_zmod_five_eq`,
  `dissect_five_two_rescale_neg_one_ramanujanPsi_mul_loLegendreThreeSeries`,
  `almostRegularOverpartitionCount_three_fifteen_mul_add_seven_mod_five`:
  modulo-$5$ eta-product reduction, $(5, 2)$-dissection vanishing, and
  $\overline{B}_3(15n + 7) \equiv 0 \pmod{5}$.

## Source correspondence

Corresponds to Section 8 (`\section{Appendix: \B3(15n+7)\equiv 0\pmod{5}}`, lines 708–756 of
`main.tex`, `arXiv:2411.11404`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_11404

open PowerSeries Nat.Partition

section Helpers

private lemma expand_expand_eq {R : Type*} [CommRing R] {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0)
    (f : R⟦X⟧) : expand p hp (expand q hq f) = expand (p * q) (mul_ne_zero hp hq) f :=
  (expand_mul p hp q hq f).symm

private lemma rescale_neg_one_rescale_neg_one {R : Type*} [CommRing R] (f : R⟦X⟧) :
    rescale (-1 : R) (rescale (-1 : R) f) = f := by
  ext n
  rw [coeff_rescale, coeff_rescale, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow,
    one_mul]

private lemma neg_one_pow_three_mul_add_one {R : Type*} [CommRing R] (n : ℕ) :
    (-1 : R) ^ (3 * n + 1) = -((-1 : R) ^ n) := by
  rw [pow_add, pow_one, pow_mul, show (-1 : R) ^ 3 = -1 by norm_num, mul_neg_one]

private lemma dissect_three_one_rescale_neg_one {R : Type*} [CommRing R] (f : R⟦X⟧) :
    dissect 3 1 (rescale (-1 : R) f) =
      -mk fun n ↦ (-1 : R) ^ n * coeff (3 * n + 1) f := by
  ext n
  rw [map_neg, coeff_dissect, coeff_rescale, coeff_mk, neg_one_pow_three_mul_add_one, neg_mul]

private lemma dissect_three_one_X (R : Type*) [CommRing R] :
    dissect 3 1 (X : R⟦X⟧) = 1 := by
  ext n
  rw [coeff_dissect, coeff_X, coeff_one]
  split_ifs <;> first | rfl | omega

private lemma dissect_three_one_X_sq (R : Type*) [CommRing R] :
    dissect 3 1 ((X : R⟦X⟧) ^ 2) = 0 := by
  ext n
  rw [coeff_dissect, map_zero, coeff_X_pow]
  exact ite_eq_right_iff.mpr fun h ↦ by omega

private lemma rescale_neg_one_expand_even {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0)
    (he : Even m) (f : R⟦X⟧) : rescale (-1 : R) (expand m hm f) = expand m hm f := by
  rw [rescale_expand, he.neg_one_pow, rescale_one]
  rfl

private lemma rescale_neg_one_expand_three {R : Type*} [CommRing R] (f : R⟦X⟧) :
    rescale (-1 : R) (expand 3 (NeZero.ne 3) f) =
      expand 3 (NeZero.ne 3) (rescale (-1 : R) f) := by
  rw [rescale_expand, show (-1 : R) ^ 3 = -1 by norm_num]

private lemma dissect_nsmul {R : Type*} [Semiring R] (m r n : ℕ) (f : R⟦X⟧) :
    dissect m r (n • f) = n • dissect m r f := by
  ext k; simp

private lemma expand_pentagonalSeries_pow_five_zmod_five {k : ℕ} (hk : k ≠ 0) :
    expand k hk (pentagonalSeries (ZMod 5)) ^ 5 =
      expand (5 * k) (mul_ne_zero (NeZero.ne 5) hk) (pentagonalSeries (ZMod 5)) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [← map_pow, pentagonalSeries_pow_prime_eq_expand 5, expand_expand_eq]
  ext n
  simp only [coeff_expand, Nat.mul_comm k 5]

end Helpers

section HirschhornSellers

/-- **Hirschhorn--Sellers dissection identity (`3n + 1` overpartitions, `dissect` form)**:
`dissect 3 1 (rescale (-1) (overpartitionSeries R)) * ramanujanPhi R ^ 4 =
-((2 : ℕ) • (expand 3 (NeZero.ne 3) (ramanujanPhi R) ^ 2 * xThetaSeries R))`. -/
theorem dissect_three_one_rescale_neg_one_overpartitionSeries_mul_ramanujanPhi_pow_four
    (R : Type*) [CommRing R] :
    dissect 3 1 (rescale (-1) (overpartitionSeries R)) * ramanujanPhi R ^ 4 =
      -((2 : ℕ) • (expand 3 (NeZero.ne 3) (ramanujanPhi R) ^ 2 * xThetaSeries R)) := by
  have hinv : rescale (-1) (overpartitionSeries R) * ramanujanPhi R = 1 := by
    have h := congrArg (rescale (-1 : R)) (overpartitionSeries_mul_rescale_neg_one_ramanujanPhi R)
    rwa [map_mul, map_one, rescale_neg_one_rescale_neg_one] at h
  set A : R⟦X⟧ := expand 9 (NeZero.ne 9) (ramanujanPhi R)
  set B : R⟦X⟧ := (2 : ℕ) • (X * expand 3 (NeZero.ne 3) (xThetaSeries R))
  have hphi : ramanujanPhi R = A + B := ramanujanPhi_eq_expand_nine_add R
  have hA : A = expand 3 (NeZero.ne 3) (expand 3 (NeZero.ne 3) (ramanujanPhi R)) := by
    dsimp only [A]
    rw [expand_expand_eq (NeZero.ne 3) (NeZero.ne 3)]
  have hB3 : B ^ 3 = expand 3 (NeZero.ne 3) ((8 : ℕ) • (X * xThetaSeries R ^ 3)) := by
    dsimp only [B]
    rw [nsmul_eq_mul, mul_pow, ← Nat.cast_pow, show 2 ^ 3 = 8 by norm_num, ← nsmul_eq_mul,
      map_nsmul, map_mul, expand_X, map_pow, mul_pow, ← map_pow]
  have hexp4 : A * (A ^ 3 + B ^ 3) = expand 3 (NeZero.ne 3) (ramanujanPhi R ^ 4) := by
    calc A * (A ^ 3 + B ^ 3)
        = A ^ 4 + A * B ^ 3 := by ring
      _ = expand 3 (NeZero.ne 3) (expand 3 (NeZero.ne 3) (ramanujanPhi R) ^ 4) +
            expand 3 (NeZero.ne 3)
              ((8 : ℕ) • (X * expand 3 (NeZero.ne 3) (ramanujanPhi R) * xThetaSeries R ^ 3)) := by
          rw [hA, ← map_pow, hB3, ← map_mul]
          congr 2
          simp only [nsmul_eq_mul]
          ring
      _ = expand 3 (NeZero.ne 3) (ramanujanPhi R ^ 4) := by
          rw [← map_add, ← ramanujanPhi_pow_four_eq R]
  have hprod : rescale (-1) (overpartitionSeries R) * expand 3 (NeZero.ne 3) (ramanujanPhi R ^ 4) =
      A ^ 3 - A ^ 2 * B + A * B ^ 2 := by
    calc rescale (-1) (overpartitionSeries R) * expand 3 (NeZero.ne 3) (ramanujanPhi R ^ 4)
        = (rescale (-1) (overpartitionSeries R) * (A + B)) *
            (A * (A ^ 2 - A * B + B ^ 2)) := by
          rw [← hexp4]; ring
      _ = A ^ 3 - A ^ 2 * B + A * B ^ 2 := by
          rw [← hphi, hinv, one_mul]; ring
  have hd := congrArg (dissect 3 1) hprod
  have hdA3 : dissect 3 1 (A ^ 3) = 0 := by
    rw [hA, ← map_pow]
    exact dissect_expand_of_pos_of_lt (NeZero.ne 3) one_pos (by decide) _
  have hdAB2 : dissect 3 1 (A * B ^ 2) = 0 := by
    have hAB2 : A * B ^ 2 =
        (4 : ℕ) • (X ^ 2 * expand 3 (NeZero.ne 3)
          (expand 3 (NeZero.ne 3) (ramanujanPhi R) * xThetaSeries R ^ 2)) := by
      rw [hA]
      dsimp only [B]
      simp only [nsmul_eq_mul, map_mul, map_pow, Nat.cast_ofNat]
      ring
    rw [hAB2, dissect_nsmul, dissect_mul_expand (NeZero.ne 3) (by decide), dissect_three_one_X_sq,
      zero_mul, smul_zero]
  have hdA2B : dissect 3 1 (A ^ 2 * B) =
      (2 : ℕ) • (expand 3 (NeZero.ne 3) (ramanujanPhi R) ^ 2 * xThetaSeries R) := by
    have hA2B : A ^ 2 * B =
        (2 : ℕ) • (X * expand 3 (NeZero.ne 3)
          (expand 3 (NeZero.ne 3) (ramanujanPhi R) ^ 2 * xThetaSeries R)) := by
      rw [hA]
      dsimp only [B]
      simp only [nsmul_eq_mul, map_mul, map_pow, Nat.cast_ofNat]
      ring
    rw [hA2B, dissect_nsmul, dissect_mul_expand (NeZero.ne 3) (by decide), dissect_three_one_X,
      one_mul]
  rw [dissect_mul_expand (NeZero.ne 3) (by decide), dissect_add, dissect_sub, hdA3, hdAB2, hdA2B,
    zero_sub, add_zero] at hd
  exact hd

/-- **Hirschhorn--Sellers `3n + 1` overpartition generating-series identity** (`main.tex:732`):
$\left(\sum_{n \ge 0} (-1)^n \overline{p}(3n + 1) X^n\right) \varphi(X)^4
= 2 \varphi(X^3)^2 X(X)$ in `R⟦X⟧`. -/
theorem mk_overpartitionCount_three_mul_add_one_neg_mul_ramanujanPhi_pow_four
    (R : Type*) [CommRing R] :
    mk (fun n ↦ (-1 : R) ^ n * (overpartitionCount (3 * n + 1) : R)) * ramanujanPhi R ^ 4 =
      (2 : ℕ) • (expand 3 (NeZero.ne 3) (ramanujanPhi R) ^ 2 * xThetaSeries R) := by
  have h := dissect_three_one_rescale_neg_one_overpartitionSeries_mul_ramanujanPhi_pow_four R
  rw [dissect_three_one_rescale_neg_one, neg_mul] at h
  simp_rw [coeff_overpartitionSeries] at h
  exact neg_inj.mp h

/-- **Hirschhorn--Sellers eta-product identity for $\overline{p}(3n + 1)$** (`main.tex:733`):
$\left(\sum_{n \ge 0} (-1)^n \overline{p}(3n + 1) X^n\right) E(X^2)^{18} E(X^3)^3 E(X^{12})^3
= 2 E(X)^7 E(X^4)^7 E(X^6)^9$ in `R⟦X⟧`. -/
theorem mk_overpartitionCount_three_mul_add_one_neg_mul_eta (R : Type*) [CommRing R] :
    mk (fun n ↦ (-1 : R) ^ n * (overpartitionCount (3 * n + 1) : R)) *
        expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 18 *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
        expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 3 =
      (2 : ℕ) • (pentagonalSeries R ^ 7 *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 7 *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 9) := by
  set P31 : R⟦X⟧ := mk fun n ↦ (-1 : R) ^ n * (overpartitionCount (3 * n + 1) : R)
  set phi := ramanujanPhi R
  set phi3 := expand 3 (NeZero.ne 3) (ramanujanPhi R)
  set Xθ := xThetaSeries R
  set E1 := pentagonalSeries R
  set E2 := expand 2 (NeZero.ne 2) (pentagonalSeries R)
  set E3 := expand 3 (NeZero.ne 3) (pentagonalSeries R)
  set E4 := expand 4 (NeZero.ne 4) (pentagonalSeries R)
  set E6 := expand 6 (NeZero.ne 6) (pentagonalSeries R)
  set E12 := expand 12 (NeZero.ne 12) (pentagonalSeries R)
  have hunit : IsUnit (phi ^ 4 * E1 * E4 * E6) :=
    ((((isUnit_ramanujanPhi R).pow 4).mul (isUnit_pentagonalSeries R)).mul
      (isUnit_expand_pentagonalSeries R (NeZero.ne 4))).mul
      (isUnit_expand_pentagonalSeries R (NeZero.ne 6))
  have hphi_eta : phi * E1 ^ 2 * E4 ^ 2 = E2 ^ 5 :=
    ramanujanPhi_mul_pentagonalSeries_sq_mul_expand_four_sq (R := R)
  have hphi3_eta : phi3 * E3 ^ 2 * E12 ^ 2 = E6 ^ 5 := by
    have h := congrArg (expand 3 (NeZero.ne 3)) hphi_eta
    rwa [map_mul, map_mul, map_pow, map_pow, map_pow,
      expand_expand_eq (NeZero.ne 3) (NeZero.ne 4),
      expand_expand_eq (NeZero.ne 3) (NeZero.ne 2)] at h
  have hX_eta : Xθ * E1 * E4 * E6 = E2 ^ 2 * E3 * E12 :=
    xThetaSeries_mul_pentagonalSeries_eta R
  have hHS : P31 * phi ^ 4 = (2 : ℕ) • (phi3 ^ 2 * Xθ) :=
    mk_overpartitionCount_three_mul_add_one_neg_mul_ramanujanPhi_pow_four R
  refine hunit.mul_right_cancel ?_
  calc (P31 * E2 ^ 18 * E3 ^ 3 * E12 ^ 3) * (phi ^ 4 * E1 * E4 * E6)
      = (P31 * phi ^ 4) * E2 ^ 18 * E3 ^ 3 * E12 ^ 3 * E1 * E4 * E6 := by ring
    _ = ((2 : ℕ) • (phi3 ^ 2 * Xθ)) * E2 ^ 18 * E3 ^ 3 * E12 ^ 3 * E1 * E4 * E6 := by rw [hHS]
    _ = (2 : ℕ) • (phi3 ^ 2 * (Xθ * E1 * E4 * E6) * E2 ^ 18 * E3 ^ 3 * E12 ^ 3) := by
        simp only [nsmul_eq_mul]; ring
    _ = (2 : ℕ) • (phi3 ^ 2 * (E2 ^ 2 * E3 * E12) * E2 ^ 18 * E3 ^ 3 * E12 ^ 3) := by
        rw [hX_eta]
    _ = (2 : ℕ) • ((phi3 * E3 ^ 2 * E12 ^ 2) ^ 2 * (E2 ^ 5) ^ 4) := by
        congr 1; ring
    _ = (2 : ℕ) • ((E6 ^ 5) ^ 2 * (phi * E1 ^ 2 * E4 ^ 2) ^ 4) := by
        rw [hphi3_eta, hphi_eta]
    _ = ((2 : ℕ) • (E1 ^ 7 * E4 ^ 7 * E6 ^ 9)) * (phi ^ 4 * E1 * E4 * E6) := by
        simp only [nsmul_eq_mul]; ring

end HirschhornSellers

section AlmostRegularModFive

/-- Alternating Euler pentagonal bridge (`main.tex:720`):
$E(-X) E(X) E(X^4) = E(X^2)^3$ in `R⟦X⟧`. -/
theorem rescale_neg_one_pentagonalSeries_mul_pentagonalSeries_mul_expand_four
    (R : Type*) [CommRing R] :
    rescale (-1) (pentagonalSeries R) * pentagonalSeries R *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 := by
  have h1 := pentagonalSeries_mul_expand_four_pentagonalSeries_eq R
  have h2 := congrArg (rescale (-1 : R)) (pentagonalSeries_mul_ramanujanPsi (R := R))
  rw [map_mul, map_pow, rescale_neg_one_expand_even (NeZero.ne 2) ⟨1, rfl⟩] at h2
  calc rescale (-1) (pentagonalSeries R) * pentagonalSeries R *
        expand 4 (NeZero.ne 4) (pentagonalSeries R)
      = rescale (-1) (pentagonalSeries R) *
          (pentagonalSeries R * expand 4 (NeZero.ne 4) (pentagonalSeries R)) := by ring
    _ = (rescale (-1) (pentagonalSeries R) * rescale (-1) (ramanujanPsi R)) *
          expand 2 (NeZero.ne 2) (pentagonalSeries R) := by rw [h1]; ring
    _ = expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 := by rw [h2]; ring

/-- Alternating generating-series relation (`main.tex:723`):
`rescale (-1) (almostRegularOverpartitionSeries 3 R) * E(X^3) * E(X^{12}) =
rescale (-1) (overpartitionSeries R) * E(X^6)^2`. -/
theorem rescale_neg_one_almostRegularOverpartitionSeries_three_mul_expand
    (R : Type*) [CommRing R] :
    rescale (-1) (almostRegularOverpartitionSeries 3 R) *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) *
        expand 12 (NeZero.ne 12) (pentagonalSeries R) =
      rescale (-1) (overpartitionSeries R) *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 := by
  have hrel := congrArg (rescale (-1 : R)) (almostRegularOverpartitionSeries_three_mul_expand_six R)
  rw [map_mul, map_mul, rescale_neg_one_expand_even (NeZero.ne 6) ⟨3, rfl⟩,
    rescale_neg_one_expand_three] at hrel
  have h3 := congrArg (expand 3 (NeZero.ne 3))
    (rescale_neg_one_pentagonalSeries_mul_pentagonalSeries_mul_expand_four R)
  rw [map_mul, map_mul, map_pow, expand_expand_eq (NeZero.ne 3) (NeZero.ne 4),
    expand_expand_eq (NeZero.ne 3) (NeZero.ne 2)] at h3
  refine (isUnit_expand_pentagonalSeries R (NeZero.ne 6)).mul_right_cancel ?_
  calc rescale (-1) (almostRegularOverpartitionSeries 3 R) *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) *
          expand 6 (NeZero.ne 6) (pentagonalSeries R)
      = (rescale (-1) (almostRegularOverpartitionSeries 3 R) *
            expand 6 (NeZero.ne 6) (pentagonalSeries R)) *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) := by ring
    _ = rescale (-1) (overpartitionSeries R) *
          (expand 3 (NeZero.ne 3) (rescale (-1) (pentagonalSeries R)) *
            expand 3 (NeZero.ne 3) (pentagonalSeries R) *
            expand 12 (NeZero.ne 12) (pentagonalSeries R)) := by rw [hrel]; ring
    _ = rescale (-1) (overpartitionSeries R) *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) := by rw [h3]; ring

/-- Dissected alternating relation (`main.tex:726`, first equality):
$\left(\sum_{n \ge 0} (-1)^n \overline{B}_3(3n + 1) X^n\right) E(X) E(X^4)
= \left(\sum_{n \ge 0} (-1)^n \overline{p}(3n + 1) X^n\right) E(X^2)^2$. -/
theorem mk_almostRegularOverpartitionCount_three_three_mul_add_one_neg_mul_expand
    (R : Type*) [CommRing R] :
    mk (fun n ↦ (-1 : R) ^ n * (almostRegularOverpartitionCount 3 (3 * n + 1) : R)) *
        pentagonalSeries R * expand 4 (NeZero.ne 4) (pentagonalSeries R) =
      mk (fun n ↦ (-1 : R) ^ n * (overpartitionCount (3 * n + 1) : R)) *
        expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 := by
  have h := rescale_neg_one_almostRegularOverpartitionSeries_three_mul_expand R
  rw [mul_assoc, ← expand_expand_eq (NeZero.ne 3) (NeZero.ne 4), ← map_mul,
    show expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 =
      expand 3 (NeZero.ne 3) (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2) by
        rw [map_pow, expand_expand_eq (NeZero.ne 3) (NeZero.ne 2)]] at h
  have hd := congrArg (dissect 3 1) h
  rw [dissect_mul_expand (NeZero.ne 3) (by decide),
    dissect_mul_expand (NeZero.ne 3) (by decide),
    dissect_three_one_rescale_neg_one, dissect_three_one_rescale_neg_one, neg_mul, neg_mul] at hd
  simp_rw [coeff_almostRegularOverpartitionSeries, coeff_overpartitionSeries] at hd
  have hd' := neg_inj.mp hd
  simpa only [mul_assoc] using hd'

/-- **Eta-product identity for $\overline{B}_3(3n + 1)$** (`main.tex:727`):
$\left(\sum_{n \ge 0} (-1)^n \overline{B}_3(3n + 1) X^n\right) E(X^2)^{16} E(X^3)^3 E(X^{12})^3
= 2 E(X)^6 E(X^4)^6 E(X^6)^9$ in `R⟦X⟧`. -/
theorem mk_almostRegularOverpartitionCount_three_three_mul_add_one_neg_mul_eta
    (R : Type*) [CommRing R] :
    mk (fun n ↦ (-1 : R) ^ n * (almostRegularOverpartitionCount 3 (3 * n + 1) : R)) *
        expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 16 *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
        expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 3 =
      (2 : ℕ) • (pentagonalSeries R ^ 6 *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 6 *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 9) := by
  have hunit : IsUnit (pentagonalSeries R * expand 4 (NeZero.ne 4) (pentagonalSeries R)) :=
    (isUnit_pentagonalSeries R).mul (isUnit_expand_pentagonalSeries R (NeZero.ne 4))
  have hB := mk_almostRegularOverpartitionCount_three_three_mul_add_one_neg_mul_expand R
  have hP := mk_overpartitionCount_three_mul_add_one_neg_mul_eta R
  refine hunit.mul_right_cancel ?_
  calc (mk (fun n ↦ (-1 : R) ^ n * (almostRegularOverpartitionCount 3 (3 * n + 1) : R)) *
            expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 16 *
            expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 3) *
          (pentagonalSeries R * expand 4 (NeZero.ne 4) (pentagonalSeries R))
      = (mk (fun n ↦ (-1 : R) ^ n * (almostRegularOverpartitionCount 3 (3 * n + 1) : R)) *
            pentagonalSeries R * expand 4 (NeZero.ne 4) (pentagonalSeries R)) *
          expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 16 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 3 := by ring
    _ = mk (fun n ↦ (-1 : R) ^ n * (overpartitionCount (3 * n + 1) : R)) *
          expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 18 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 3 := by rw [hB]; ring
    _ = ((2 : ℕ) • (pentagonalSeries R ^ 6 *
            expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 6 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 9)) *
          (pentagonalSeries R * expand 4 (NeZero.ne 4) (pentagonalSeries R)) := by
        rw [hP]; simp only [nsmul_eq_mul]; ring

/-- Fifth-power and Lemke Oliver factorization (`main.tex:728–729`) over any commutative ring
`R`:
$\left(\sum_{n \ge 0} (-1)^n \overline{B}_3(3n + 1) X^n\right) (E(X^2)^3 E(X^3) E(X^{12}))^5
= 2 (E(X) E(X^4) E(X^6)^2)^5 \, \psi(-X) \sum_{j \ge 1} \left(\frac{j}{3}\right) j X^{j^2 - 1}$. -/
theorem mk_almostRegularOverpartitionCount_three_three_mul_add_one_neg_mul_pow_five
    (R : Type*) [CommRing R] :
    mk (fun n ↦ (-1 : R) ^ n * (almostRegularOverpartitionCount 3 (3 * n + 1) : R)) *
        (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) *
          expand 12 (NeZero.ne 12) (pentagonalSeries R)) ^ 5 =
      (2 : ℕ) • ((pentagonalSeries R *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2) ^ 5 *
        (rescale (-1) (ramanujanPsi R) * loLegendreThreeSeries R)) := by
  have hE2 : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) :=
    isUnit_expand_pentagonalSeries R (NeZero.ne 2)
  have h1 := pentagonalSeries_mul_expand_four_pentagonalSeries_eq R
  have h2 := expand_three_pentagonalSeries_sq_mul_expand_twelve_sq_eq_mul R
  have heta := mk_almostRegularOverpartitionCount_three_three_mul_add_one_neg_mul_eta R
  refine hE2.mul_right_cancel ?_
  calc (mk (fun n ↦ (-1 : R) ^ n * (almostRegularOverpartitionCount 3 (3 * n + 1) : R)) *
            (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
              expand 3 (NeZero.ne 3) (pentagonalSeries R) *
              expand 12 (NeZero.ne 12) (pentagonalSeries R)) ^ 5) *
          expand 2 (NeZero.ne 2) (pentagonalSeries R)
      = (mk (fun n ↦ (-1 : R) ^ n * (almostRegularOverpartitionCount 3 (3 * n + 1) : R)) *
            expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 16 *
            expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 3) *
          (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2) := by ring
    _ = ((2 : ℕ) • (pentagonalSeries R ^ 6 *
            expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 6 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 9)) *
          (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2) := by rw [heta]
    _ = (2 : ℕ) • ((pentagonalSeries R *
            expand 4 (NeZero.ne 4) (pentagonalSeries R)) *
          (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2) *
          (pentagonalSeries R ^ 5 * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 5 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 9)) := by
        simp only [nsmul_eq_mul]; ring
    _ = (2 : ℕ) • ((expand 2 (NeZero.ne 2) (pentagonalSeries R) *
            rescale (-1) (ramanujanPsi R)) *
          (expand 6 (NeZero.ne 6) (pentagonalSeries R) * loLegendreThreeSeries R) *
          (pentagonalSeries R ^ 5 * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 5 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 9)) := by rw [h1, h2]
    _ = ((2 : ℕ) • ((pentagonalSeries R *
            expand 4 (NeZero.ne 4) (pentagonalSeries R) *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2) ^ 5 *
          (rescale (-1) (ramanujanPsi R) * loLegendreThreeSeries R))) *
          expand 2 (NeZero.ne 2) (pentagonalSeries R) := by
        simp only [nsmul_eq_mul]; ring

/-- Modulo-$5$ eta-product reduction (`main.tex:738–741`) over `ZMod 5`:
$\left(\sum_{n \ge 0} (-1)^n \overline{B}_3(3n + 1) X^n\right) E(X^{10})^3 E(X^{15}) E(X^{60})
= 2 E(X^5) E(X^{20}) E(X^{30})^2 \, \psi(-X)
\sum_{j \ge 1} \left(\frac{j}{3}\right) j X^{j^2 - 1}$ in `(ZMod 5)⟦X⟧`. -/
theorem mk_almostRegularOverpartitionCount_three_three_mul_add_one_neg_zmod_five_eq :
    mk (fun n ↦ (-1 : ZMod 5) ^ n *
        (almostRegularOverpartitionCount 3 (3 * n + 1) : ZMod 5)) *
        (expand 10 (NeZero.ne 10) (pentagonalSeries (ZMod 5)) ^ 3 *
          expand 15 (NeZero.ne 15) (pentagonalSeries (ZMod 5)) *
          expand 60 (NeZero.ne 60) (pentagonalSeries (ZMod 5))) =
      (2 : ℕ) • (expand 5 (NeZero.ne 5) (pentagonalSeries (ZMod 5)) *
          expand 20 (NeZero.ne 20) (pentagonalSeries (ZMod 5)) *
          expand 30 (NeZero.ne 30) (pentagonalSeries (ZMod 5)) ^ 2 *
        (rescale (-1) (ramanujanPsi (ZMod 5)) * loLegendreThreeSeries (ZMod 5))) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := mk_almostRegularOverpartitionCount_three_three_mul_add_one_neg_mul_pow_five (ZMod 5)
  have h1 : pentagonalSeries (ZMod 5) ^ 5 = expand 5 (NeZero.ne 5) (pentagonalSeries (ZMod 5)) :=
    pentagonalSeries_pow_prime_eq_expand 5
  have h2 := expand_pentagonalSeries_pow_five_zmod_five (NeZero.ne 2)
  have h3 := expand_pentagonalSeries_pow_five_zmod_five (NeZero.ne 3)
  have h4 := expand_pentagonalSeries_pow_five_zmod_five (NeZero.ne 4)
  have h6 := expand_pentagonalSeries_pow_five_zmod_five (NeZero.ne 6)
  have h12 := expand_pentagonalSeries_pow_five_zmod_five (NeZero.ne 12)
  have hL : (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 5)) ^ 3 *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 5)) *
        expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 5))) ^ 5 =
      expand 10 (NeZero.ne 10) (pentagonalSeries (ZMod 5)) ^ 3 *
        expand 15 (NeZero.ne 15) (pentagonalSeries (ZMod 5)) *
        expand 60 (NeZero.ne 60) (pentagonalSeries (ZMod 5)) := by
    rw [mul_pow, mul_pow, ← pow_mul, mul_comm 3 5, pow_mul, h2, h3, h12]
  have hR : (pentagonalSeries (ZMod 5) *
        expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 5)) *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 5)) ^ 2) ^ 5 =
      expand 5 (NeZero.ne 5) (pentagonalSeries (ZMod 5)) *
        expand 20 (NeZero.ne 20) (pentagonalSeries (ZMod 5)) *
        expand 30 (NeZero.ne 30) (pentagonalSeries (ZMod 5)) ^ 2 := by
    rw [mul_pow, mul_pow, ← pow_mul, mul_comm 2 5, pow_mul, h1, h4, h6]
  rwa [hL, hR] at h

/-- **$(5, 2)$-dissection vanishing (`main.tex:745–753`)**:
`dissect 5 2 (rescale (-1) (ramanujanPsi (ZMod 5)) * loLegendreThreeSeries (ZMod 5)) = 0`. -/
theorem dissect_five_two_rescale_neg_one_ramanujanPsi_mul_loLegendreThreeSeries :
    dissect 5 2 (rescale (-1) (ramanujanPsi (ZMod 5)) * loLegendreThreeSeries (ZMod 5)) = 0 := by
  ext n
  rw [coeff_dissect, coeff_mul, map_zero]
  refine Finset.sum_eq_zero fun ab hab ↦ ?_
  rw [Finset.mem_antidiagonal] at hab
  by_cases ha : coeff ab.1 (rescale (-1) (ramanujanPsi (ZMod 5))) = 0
  · rw [ha, zero_mul]
  · have htri : ∃ k : ℕ, k * (k + 1) / 2 = ab.1 := by
      by_contra hno
      push Not at hno
      apply ha
      rw [coeff_rescale, coeff_ramanujanPsi_eq_zero (ZMod 5) hno, mul_zero]
    obtain ⟨k, hk⟩ := htri
    rw [coeff_loLegendreThreeSeries]
    dsimp only
    split_ifs with hsq
    · set j := Nat.sqrt (ab.2 + 1)
      have hsum : k * (k + 1) / 2 + j ^ 2 = 5 * n + 3 := by omega
      have hev : k * (k + 1) % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one k with hm | hm <;> simp [Nat.add_mod, Nat.mul_mod, hm]
      have hcong : (k * (k + 1) + 2 * j ^ 2) % 5 = 1 := by
        have h2 : k * (k + 1) + 2 * j ^ 2 = 2 * (5 * n + 3) := by omega
        omega
      have hj5 : 5 ∣ j := by
        have hmod : ((k % 5) * (k % 5 + 1) + 2 * (j % 5) ^ 2) % 5 = 1 := by
          simpa [Nat.add_mod, Nat.mul_mod, Nat.pow_mod] using hcong
        have hklt : k % 5 < 5 := Nat.mod_lt k (by decide)
        have hjlt : j % 5 < 5 := Nat.mod_lt j (by decide)
        interval_cases hkr : k % 5 <;> interval_cases hjr : j % 5 <;>
          first | exact Nat.dvd_of_mod_eq_zero hjr | norm_num at hmod
      have hjz : ((j : ℕ) : ZMod 5) = 0 := (ZMod.natCast_eq_zero_iff j 5).mpr hj5
      rw [Int.cast_mul, Int.cast_natCast, hjz, mul_zero, mul_zero]
    · rw [mul_zero]

/-- **Appendix Theorem (`main.tex:712`)**: for every `n : ℕ`,
`\overline{B}_3(15n + 7) ≡ 0 [MOD 5]`. -/
theorem almostRegularOverpartitionCount_three_fifteen_mul_add_seven_mod_five (n : ℕ) :
    almostRegularOverpartitionCount 3 (15 * n + 7) ≡ 0 [MOD 5] := by
  have h5 := mk_almostRegularOverpartitionCount_three_three_mul_add_one_neg_zmod_five_eq
  set S : (ZMod 5)⟦X⟧ :=
    mk fun m ↦ (-1 : ZMod 5) ^ m * (almostRegularOverpartitionCount 3 (3 * m + 1) : ZMod 5)
  set U : (ZMod 5)⟦X⟧ :=
    expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 5)) ^ 3 *
      expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 5)) *
      expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 5))
  set V : (ZMod 5)⟦X⟧ :=
    (2 : ℕ) • (pentagonalSeries (ZMod 5) *
      expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 5)) *
      expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 5)) ^ 2)
  have hU_eq : expand 5 (NeZero.ne 5) U =
      expand 10 (NeZero.ne 10) (pentagonalSeries (ZMod 5)) ^ 3 *
        expand 15 (NeZero.ne 15) (pentagonalSeries (ZMod 5)) *
        expand 60 (NeZero.ne 60) (pentagonalSeries (ZMod 5)) := by
    dsimp only [U]
    rw [map_mul, map_mul, map_pow, expand_expand_eq (NeZero.ne 5) (NeZero.ne 2),
      expand_expand_eq (NeZero.ne 5) (NeZero.ne 3),
      expand_expand_eq (NeZero.ne 5) (NeZero.ne 12)]
  have hV_eq : expand 5 (NeZero.ne 5) V =
      (2 : ℕ) • (expand 5 (NeZero.ne 5) (pentagonalSeries (ZMod 5)) *
        expand 20 (NeZero.ne 20) (pentagonalSeries (ZMod 5)) *
        expand 30 (NeZero.ne 30) (pentagonalSeries (ZMod 5)) ^ 2) := by
    dsimp only [V]
    rw [map_nsmul, map_mul, map_mul, map_pow, expand_expand_eq (NeZero.ne 5) (NeZero.ne 4),
      expand_expand_eq (NeZero.ne 5) (NeZero.ne 6)]
  have h5' : S * expand 5 (NeZero.ne 5) U =
      expand 5 (NeZero.ne 5) V *
        (rescale (-1) (ramanujanPsi (ZMod 5)) * loLegendreThreeSeries (ZMod 5)) := by
    rw [hU_eq, hV_eq, smul_mul_assoc]
    exact h5
  have hd := congrArg (dissect 5 2) h5'
  rw [dissect_mul_expand (NeZero.ne 5) (by decide),
    dissect_expand_mul (NeZero.ne 5) (by decide),
    dissect_five_two_rescale_neg_one_ramanujanPsi_mul_loLegendreThreeSeries, mul_zero] at hd
  have hU_unit : IsUnit U :=
    (((isUnit_expand_pentagonalSeries (ZMod 5) (NeZero.ne 2)).pow 3).mul
      (isUnit_expand_pentagonalSeries (ZMod 5) (NeZero.ne 3))).mul
      (isUnit_expand_pentagonalSeries (ZMod 5) (NeZero.ne 12))
  have hzero : dissect 5 2 S = 0 := hU_unit.mul_right_cancel (by rw [zero_mul]; exact hd)
  have hcoeff := congrArg (coeff n) hzero
  rw [coeff_dissect, coeff_mk, map_zero] at hcoeff
  have hsign : IsUnit ((-1 : ZMod 5) ^ (5 * n + 2)) := isUnit_one.neg.pow (5 * n + 2)
  have hz : (almostRegularOverpartitionCount 3 (15 * n + 7) : ZMod 5) = 0 :=
    hsign.mul_left_cancel (by
      rw [mul_zero, show 15 * n + 7 = 3 * (5 * n + 2) + 1 by omega]
      exact hcoeff)
  rw [← Nat.cast_zero] at hz
  exact (ZMod.natCast_eq_natCast_iff _ 0 5).mp hz

end AlmostRegularModFive

end Papers.arxiv_2411_11404
