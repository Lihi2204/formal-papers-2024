module

/- Source paper attribution (adapted work):
   Adapted from: Helmut Prodinger, "Prefixes of Stanley's Catalan paths with odd returns to the
   x-axis -- standard version and skew Catalan-Stanley paths", arXiv:2402.01429 (v1),
   https://arxiv.org/abs/2402.01429. Copyright (c) 2024 Helmut Prodinger, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original author is implied.
-/

public import Papers.arxiv_2402_01429.StandardSection
public import Papers.arxiv_2402_01429.SkewExpansion

/-!
# Errata Witnesses for `arXiv:2402.01429v1`

Lean 4 disproofs on the paper's canonical objects (`ℚ⟦X⟧`, `ℚ⟦X⟧⟦X⟧`, and `List SkewDyckStep`)
for every mathematical discrepancy in `main.tex`
(`arXiv:2402.01429v1`).

## Main declarations

- `Combinatorics.erratum_stdF_rational_printed`,
  `Combinatorics.erratum_stdF_expansion_printed`,
  `Combinatorics.erratum_stdFSeq_one_printed`,
  `Combinatorics.erratum_stdFSeq_two_printed`: disproofs of the printed expressions for $F(u)$ and
  $f_j$ (missing factor of $z$) on lines 377, 390, and 400--402.
- `Combinatorics.erratum_skewE_expansion_printed`,
  `Combinatorics.erratum_skewF_expansion_printed`,
  `Combinatorics.erratum_skewH_expansion_printed`,
  `Combinatorics.erratum_skewK_expansion_printed`,
  `Combinatorics.erratum_skewE_expansion_denom_printed`: disproofs of the printed expansion-ready
  rational forms of $E(u), F(u), H(u), K(u)$ (missing $r_2^2$ in the numerators and incorrect
  denominator factor $z^2 r_2 / (2 - z^2)^2$ in place of $(r_2 / (2 - z^2))^2$) on lines 760,
  762, 766, and 768.
- `Combinatorics.erratum_skewR2_pow_coeff_printed_one`,
  `Combinatorics.erratum_skewR2_pow_coeff_printed_two`: disproofs of the printed coefficient
  identity for $[Z^n] r_2^\ell$ (which evaluates $[Z^n] (r_2/z)^\ell = [z^{2n+\ell}] r_2^\ell$
  instead) on lines 793--798.
- `Combinatorics.erratum_skewPrefix_not_completable`: witness showing that two length-`7` words
  (`isSkewEState_one_witness₁`, `isSkewEState_one_witness₂`) satisfy `IsSkewStanleyPrefix` and
  are counted by the 5-layer system (`skewStanleyPrefixCount 7 = 38`), yet cannot be extended to
  any `IsSkewStanleyWord` (contrasting lines 188--190 and 427--428).

## Source correspondence

- `main.tex` (`arXiv:2402.01429v1`):
  - Section 1, lines 188--190; Section 3, lines 427--428, 645, 782:
    `erratum_skewPrefix_not_completable`.
  - Section 2, lines 377, 390, 400--402: `erratum_stdF_rational_printed`,
    `erratum_stdF_expansion_printed`, `erratum_stdFSeq_one_printed`,
    `erratum_stdFSeq_two_printed`.
  - Section 3, lines 760, 762, 766, 768: `erratum_skewE_expansion_printed`,
    `erratum_skewF_expansion_printed`, `erratum_skewH_expansion_printed`,
    `erratum_skewK_expansion_printed`, `erratum_skewE_expansion_denom_printed`.
  - Section 3, lines 793--798: `erratum_skewR2_pow_coeff_printed_one`,
    `erratum_skewR2_pow_coeff_printed_two`.
-/

@[expose] public section

namespace Papers.arxiv_2402_01429

namespace Combinatorics

open PowerSeries

section StandardErrata

private lemma stdR2_coeff_zero : coeff 0 stdR2 = 0 := by
  simp [coeff_zero_eq_constantCoeff_apply]

private lemma stdR2_coeff_one : coeff 1 stdR2 = 1 := by
  simpa using coeff_add_stdR2_pow (j := 1) le_rfl 0

private lemma stdR2_sq_coeff_zero : coeff 0 (stdR2 ^ 2) = 0 := by
  simp [coeff_zero_eq_constantCoeff_apply, constantCoeff_stdR2]

private lemma stdR2_sq_coeff_one : coeff 1 (stdR2 ^ 2) = 0 := by
  rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ, stdR2_coeff_zero]

private lemma stdR2_sq_coeff_two : coeff 2 (stdR2 ^ 2) = 1 := by
  rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ, stdR2_coeff_zero, stdR2_coeff_one]

private lemma stdR2_pow4_coeff_four : coeff 4 (stdR2 ^ 4) = 1 := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ, stdR2_sq_coeff_zero, stdR2_sq_coeff_one, stdR2_sq_coeff_two]

/-- Counterexample to the rightmost expression for $F(u)$ on line 377 of `main.tex`:
the printed relation $(1 - r_2^2 u^2) F(u) = r_2^2 (1 + u z r_2^2)$ omits a factor of $z$
(detected at $[u^0 z^2]$: $0 \ne 1$). -/
theorem erratum_stdF_rational_printed :
    (1 - C (stdR2 ^ 2) * X ^ 2) * stdF ≠
      C (stdR2 ^ 2) * (1 + C ((PowerSeries.X : ℚ⟦X⟧) * stdR2 ^ 2) * X) := by
  intro h
  have h0 := congrArg (fun p ↦ coeff 2 (constantCoeff p)) h
  have hF0 : constantCoeff stdF = stdFSeq 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_stdF]
  have hf1_2 : coeff 2 (stdFSeq 1) = 0 := by
    rw [stdFSeq_one_eq_mul_sq, coeff_succ_X_mul, stdR2_sq_coeff_one]
  simp only [map_mul, map_sub, map_add, map_one, map_pow, constantCoeff_C, constantCoeff_X,
    zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero, one_mul, add_zero, hF0] at h0
  rw [mul_one, hf1_2, stdR2_sq_coeff_two] at h0
  norm_num at h0

/-- Counterexample to the expansion for $F(u)$ on line 390 of `main.tex`:
omitting the prefactor $z$ yields a mismatch at $[u^0 z^2]$ ($0 \ne 1$). -/
theorem erratum_stdF_expansion_printed :
    stdF ≠
      C (stdR2 ^ 2) * evenGeomSeriesU (stdR2 ^ 2) +
        C ((PowerSeries.X : ℚ⟦X⟧) * stdR2 ^ 4) * X * evenGeomSeriesU (stdR2 ^ 2) := by
  intro h
  have h0 := congrArg (fun p ↦ coeff 2 (constantCoeff p)) h
  have hF0 : constantCoeff stdF = stdFSeq 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_stdF]
  have hf1_2 : coeff 2 (stdFSeq 1) = 0 := by
    rw [stdFSeq_one_eq_mul_sq, coeff_succ_X_mul, stdR2_sq_coeff_one]
  simp only [map_add, map_mul, constantCoeff_C, constantCoeff_evenGeomSeriesU, constantCoeff_X,
    mul_zero, add_zero, mul_one, hF0] at h0
  rw [hf1_2, stdR2_sq_coeff_two] at h0
  norm_num at h0

/-- Counterexample to the odd-$j$ case ($j = 1$) of $f_j$ on lines 400--402 of `main.tex`:
$f_1 = z r_2^2 \ne r_2^2$ (at $[z^2]$, $0 \ne 1$). -/
theorem erratum_stdFSeq_one_printed : stdFSeq 1 ≠ stdR2 ^ 2 := by
  intro h
  have hc := congrArg (coeff 2) h
  rw [stdFSeq_one_eq_mul_sq, coeff_succ_X_mul, stdR2_sq_coeff_one, stdR2_sq_coeff_two] at hc
  norm_num at hc

/-- Counterexample to the even-$j$ case ($j = 2$) of $f_j$ on lines 400--402 of `main.tex`:
$f_2 = z^2 r_2^4 \ne z r_2^4$ (at $[z^5]$, $0 \ne 1$). -/
theorem erratum_stdFSeq_two_printed : stdFSeq 2 ≠ PowerSeries.X * stdR2 ^ 4 := by
  intro h
  have hc := congrArg (coeff 5) h
  rw [stdFSeq_eq (by omega : 1 ≤ 2), ite_eq_right (by decide : ¬ Odd 2)] at hc
  have hl : coeff 5 ((PowerSeries.X : ℚ⟦X⟧) ^ 2 * stdR2 ^ 4) = 0 := by
    rw [coeff_X_pow_mul', ite_eq_left (by omega : 2 ≤ 5), show 5 - 2 = 3 by rfl,
      show (4 : ℕ) = 2 + 2 from rfl, pow_add, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, stdR2_sq_coeff_zero, stdR2_sq_coeff_one]
  have hr : coeff 5 ((PowerSeries.X : ℚ⟦X⟧) * stdR2 ^ 4) = 1 := by
    rw [coeff_succ_X_mul, stdR2_pow4_coeff_four]
  rw [hl, hr] at hc
  norm_num at hc

end StandardErrata

section SkewExpansionErrata

private lemma skewR2_coeff_zero : coeff 0 skewR2 = 0 := by
  simp [coeff_zero_eq_constantCoeff_apply]

private lemma skewR2_coeff_one : coeff 1 skewR2 = 2 := coeff_skewR2_odd_values.1

private lemma skewR2_coeff_two : coeff 2 skewR2 = 0 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, skewR2_def, coeff_succ_X_mul,
    coeff_expand_of_not_dvd 2 two_ne_zero _ (by decide)]

private lemma skewR2_coeff_three : coeff 3 skewR2 = 1 := coeff_skewR2_odd_values.2.1

private lemma skewR2_coeff_four : coeff 4 skewR2 = 0 := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, skewR2_def, coeff_succ_X_mul,
    coeff_expand_of_not_dvd 2 two_ne_zero _ (by decide)]

private lemma skewR2_coeff_five : coeff 5 skewR2 = 3 := coeff_skewR2_odd_values.2.2.1

private lemma skewR2_sq_coeff_zero : coeff 0 (skewR2 ^ 2) = 0 := by
  simp [coeff_zero_eq_constantCoeff_apply, constantCoeff_skewR2]

private lemma skewR2_sq_coeff_one : coeff 1 (skewR2 ^ 2) = 0 := by
  rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ, skewR2_coeff_zero]

private lemma skewR2_sq_coeff_two : coeff 2 (skewR2 ^ 2) = 4 := by
  rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ, skewR2_coeff_zero]; norm_num

private lemma skewR2_sq_coeff_three : coeff 3 (skewR2 ^ 2) = 0 := by
  rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ, skewR2_coeff_zero, skewR2_coeff_two]

private lemma skewR2_sq_coeff_four : coeff 4 (skewR2 ^ 2) = 4 := by
  rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ, skewR2_coeff_zero, skewR2_coeff_two, skewR2_coeff_three]
  norm_num

private lemma mul_const_sq_eq_one_add_X_sq_mul_sub_two {a : ℚ⟦X⟧} :
    (1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) * (2 - PowerSeries.X ^ 2) ^ 2 * 1 * a =
      ((1 + PowerSeries.X ^ 2) * (PowerSeries.X ^ 2 - 2) ^ 2) * a := by
  ring

/-- Counterexample to the printed expansion-ready form of $E(u)$ on line 760 of `main.tex`:
at $[u^0 z^5]$ the cleared LHS has coefficient $0$ while the printed RHS has coefficient $2$. -/
theorem erratum_skewE_expansion_printed :
    C ((1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) * (2 - PowerSeries.X ^ 2) ^ 2) *
        (1 - C ((PowerSeries.X ^ 2 * skewR2) * ((2 - PowerSeries.X ^ 2) ^ 2)⁻¹) * X ^ 2) *
        skewE ≠
      C ((skewR2 - 2 * PowerSeries.X) * PowerSeries.X) *
        (X + 2 * C (PowerSeries.X : ℚ⟦X⟧)) := by
  intro h
  have h0 := congrArg (fun p ↦ coeff 5 (constantCoeff p)) h
  have hE0 : constantCoeff skewE = skewESeq 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_skewE]
  simp only [map_mul, map_sub, map_add, map_pow, map_one, map_ofNat, constantCoeff_C,
    constantCoeff_X, zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero, zero_add, hE0] at h0
  rw [mul_const_sq_eq_one_add_X_sq_mul_sub_two, skewESeq_one_mul_eq] at h0
  have hl : coeff 5 (-2 * ((PowerSeries.X : ℚ⟦X⟧) ^ 5 - 3 * PowerSeries.X ^ 3 +
      2 * skewR2 * PowerSeries.X ^ 2 + 2 * PowerSeries.X - skewR2)) = 0 := by
    have hr3 : coeff 5 (skewR2 * (PowerSeries.X : ℚ⟦X⟧) ^ 2) = 1 := by
      rw [mul_comm, coeff_X_pow_mul', ite_eq_left (by omega : 2 ≤ 5), show 5 - 2 = 3 by rfl,
        skewR2_coeff_three]
    rw [show -2 * ((PowerSeries.X : ℚ⟦X⟧) ^ 5 - 3 * PowerSeries.X ^ 3 +
          2 * skewR2 * PowerSeries.X ^ 2 + 2 * PowerSeries.X - skewR2) =
        C (-2 : ℚ) * (PowerSeries.X ^ 5 - C (3 : ℚ) * PowerSeries.X ^ 3 +
          C (2 : ℚ) * (skewR2 * PowerSeries.X ^ 2) + C (2 : ℚ) * PowerSeries.X - skewR2) by
      rw [map_neg, map_ofNat (C : ℚ →+* ℚ⟦X⟧) 2, map_ofNat (C : ℚ →+* ℚ⟦X⟧) 3]
      ring]
    rw [coeff_C_mul, map_sub, map_add, map_add, map_sub, coeff_X_pow, ite_eq_left rfl,
      coeff_C_mul, coeff_X_pow, ite_eq_right (by decide : (5 : ℕ) ≠ 3),
      coeff_C_mul, hr3, coeff_C_mul, coeff_X, ite_eq_right (by decide : (5 : ℕ) ≠ 1),
      skewR2_coeff_five]
    norm_num
  have hr : coeff 5 ((skewR2 - 2 * PowerSeries.X) * PowerSeries.X * (2 * PowerSeries.X)) = 2 := by
    rw [show (skewR2 - 2 * PowerSeries.X) * PowerSeries.X * (2 * PowerSeries.X) =
        C (2 : ℚ) * (PowerSeries.X ^ 2 * skewR2) - C (4 : ℚ) * PowerSeries.X ^ 3 by
      simp [map_ofNat]; ring,
      map_sub, coeff_C_mul, coeff_X_pow_mul', ite_eq_left (by omega : 2 ≤ 5),
      show 5 - 2 = 3 by rfl, skewR2_coeff_three, coeff_C_mul, coeff_X_pow]
    norm_num
  rw [hl, hr] at h0
  norm_num at h0

/-- Counterexample to the printed expansion-ready form of $F(u)$ on line 762 of `main.tex`:
at $[u^0 z^3]$ the cleared LHS has coefficient $0$ while the printed RHS has coefficient $1$. -/
theorem erratum_skewF_expansion_printed :
    C ((PowerSeries.X : ℚ⟦X⟧) ^ 2 * (1 + PowerSeries.X ^ 2) * (2 - PowerSeries.X ^ 2) ^ 2) *
        (1 - C ((PowerSeries.X ^ 2 * skewR2) * ((2 - PowerSeries.X ^ 2) ^ 2)⁻¹) * X ^ 2) *
        skewF ≠
      C (skewR2 - 2 * PowerSeries.X) *
        (C (1 - PowerSeries.X * skewR2 - PowerSeries.X ^ 3 * skewR2) +
          C (PowerSeries.X ^ 3) * X) := by
  intro h
  have h0 := congrArg (fun p ↦ coeff 3 (constantCoeff p)) h
  have hF0 : constantCoeff skewF = skewFSeq 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_skewF]
  simp only [map_mul, map_sub, map_add, map_pow, map_one, map_ofNat, constantCoeff_C,
    constantCoeff_X, zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero, add_zero, hF0] at h0
  have hl : coeff 3 ((PowerSeries.X : ℚ⟦X⟧) ^ 2 * (1 + PowerSeries.X ^ 2) *
      (2 - PowerSeries.X ^ 2) ^ 2 * 1 * skewFSeq 1) = 0 := by
    rw [show (PowerSeries.X : ℚ⟦X⟧) ^ 2 * (1 + PowerSeries.X ^ 2) *
        (2 - PowerSeries.X ^ 2) ^ 2 * 1 * skewFSeq 1 =
        PowerSeries.X ^ 2 * (((1 + PowerSeries.X ^ 2) * (PowerSeries.X ^ 2 - 2) ^ 2) *
          skewFSeq 1) by ring,
      skewFSeq_one_mul_eq, coeff_X_pow_mul', ite_eq_left (by omega : 2 ≤ 3), show 3 - 2 = 1 by rfl,
      map_add, map_add, map_add,
      show (-4 : ℚ⟦X⟧) * PowerSeries.X = C (-4 : ℚ) * PowerSeries.X by simp [map_ofNat],
      coeff_C_mul, coeff_X,
      show (2 : ℚ⟦X⟧) * skewR2 = C 2 * skewR2 by simp [map_ofNat], coeff_C_mul, skewR2_coeff_one,
      show skewR2 * PowerSeries.X ^ 4 = PowerSeries.X ^ 4 * skewR2 by ring,
      coeff_X_pow_mul', ite_eq_right (by omega : ¬ 4 ≤ 1),
      show (2 : ℚ⟦X⟧) * PowerSeries.X ^ 3 = C 2 * PowerSeries.X ^ 3 by simp [map_ofNat],
      coeff_C_mul, coeff_X_pow]
    norm_num
  have hr : coeff 3 ((skewR2 - 2 * PowerSeries.X) *
      (1 - PowerSeries.X * skewR2 - PowerSeries.X ^ 3 * skewR2)) = 1 := by
    let P : ℚ⟦X⟧ := skewR2 - 2 * PowerSeries.X
    let Q : ℚ⟦X⟧ := 1 - PowerSeries.X * skewR2 - PowerSeries.X ^ 3 * skewR2
    have hP0 : coeff 0 P = 0 := by dsimp [P]; simp
    have hP1 : coeff 1 P = 0 := by
      dsimp [P]
      rw [map_sub, skewR2_coeff_one,
        show (2 : ℚ⟦X⟧) * PowerSeries.X = C 2 * PowerSeries.X by simp [map_ofNat],
        coeff_C_mul, coeff_X]
      norm_num
    have hP2 : coeff 2 P = 0 := by
      dsimp [P]
      rw [map_sub, skewR2_coeff_two,
        show (2 : ℚ⟦X⟧) * PowerSeries.X = C 2 * PowerSeries.X by simp [map_ofNat],
        coeff_C_mul, coeff_X]
      norm_num
    have hP3 : coeff 3 P = 1 := by
      dsimp [P]
      rw [map_sub, skewR2_coeff_three,
        show (2 : ℚ⟦X⟧) * PowerSeries.X = C 2 * PowerSeries.X by simp [map_ofNat],
        coeff_C_mul, coeff_X]
      norm_num
    have hQ0 : coeff 0 Q = 1 := by dsimp [Q]; simp [constantCoeff_skewR2]
    change coeff 3 (P * Q) = 1
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, hP0, hP1, hP2, hP3, hQ0]
  rw [hl, hr] at h0
  norm_num at h0

/-- Counterexample to the printed expansion-ready form of $H(u)$ on line 766 of `main.tex`:
at $[u^0 z^1]$ the cleared LHS has coefficient $0$ while the printed RHS has coefficient $1$. -/
theorem erratum_skewH_expansion_printed :
    C ((PowerSeries.X : ℚ⟦X⟧) * (1 + PowerSeries.X ^ 2) * (2 - PowerSeries.X ^ 2) ^ 2) *
        (1 - C ((PowerSeries.X ^ 2 * skewR2) * ((2 - PowerSeries.X ^ 2) ^ 2)⁻¹) * X ^ 2) *
        skewH ≠
      C (2 * skewR2 - 3 * PowerSeries.X) *
        (C (1 - PowerSeries.X * skewR2 - PowerSeries.X ^ 3 * skewR2) +
          C (PowerSeries.X ^ 3) * X) := by
  intro h
  have h0 := congrArg (fun p ↦ coeff 1 (constantCoeff p)) h
  have hH0 : constantCoeff skewH = skewHSeq 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_skewH]
  simp only [map_mul, map_sub, map_add, map_pow, map_one, map_ofNat, constantCoeff_C,
    constantCoeff_X, zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero, add_zero, hH0] at h0
  have hl : coeff 1 ((PowerSeries.X : ℚ⟦X⟧) * (1 + PowerSeries.X ^ 2) *
      (2 - PowerSeries.X ^ 2) ^ 2 * 1 * skewHSeq 0) = 0 := by
    rw [show (PowerSeries.X : ℚ⟦X⟧) * (1 + PowerSeries.X ^ 2) *
        (2 - PowerSeries.X ^ 2) ^ 2 * 1 * skewHSeq 0 =
        PowerSeries.X * ((PowerSeries.X ^ 2 - 2) *
          ((PowerSeries.X ^ 2 - 2) * (1 + PowerSeries.X ^ 2) * skewHSeq 0)) by ring,
      skewHSeq_zero_mul_eq, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply]
    simp [constantCoeff_skewR2]
  have hr : coeff 1 ((2 * skewR2 - 3 * PowerSeries.X) *
      (1 - PowerSeries.X * skewR2 - PowerSeries.X ^ 3 * skewR2)) = 1 := by
    let P : ℚ⟦X⟧ := 2 * skewR2 - 3 * PowerSeries.X
    let Q : ℚ⟦X⟧ := 1 - PowerSeries.X * skewR2 - PowerSeries.X ^ 3 * skewR2
    have hP0 : coeff 0 P = 0 := by
      dsimp [P]; simp [coeff_zero_eq_constantCoeff_apply, constantCoeff_skewR2]
    have hP1 : coeff 1 P = 1 := by
      dsimp [P]
      rw [map_sub,
        show (2 : ℚ⟦X⟧) * skewR2 = C 2 * skewR2 by simp [map_ofNat], coeff_C_mul, skewR2_coeff_one,
        show (3 : ℚ⟦X⟧) * PowerSeries.X = C 3 * PowerSeries.X by simp [map_ofNat],
        coeff_C_mul, coeff_X]
      norm_num
    have hQ0 : coeff 0 Q = 1 := by dsimp [Q]; simp [constantCoeff_skewR2]
    change coeff 1 (P * Q) = 1
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, hP0, hP1, hQ0]
  rw [hl, hr] at h0
  norm_num at h0

/-- Counterexample to the printed expansion-ready form of $K(u)$ on line 768 of `main.tex`:
at $[u^0 z^4]$ the cleared LHS has coefficient $0$ while the printed RHS has coefficient $2$. -/
theorem erratum_skewK_expansion_printed :
    C ((1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) * (2 - PowerSeries.X ^ 2) ^ 2) *
        (1 - C ((PowerSeries.X ^ 2 * skewR2) * ((2 - PowerSeries.X ^ 2) ^ 2)⁻¹) * X ^ 2) *
        skewK ≠
      C ((-3 * PowerSeries.X + 2 * skewR2) * PowerSeries.X ^ 2) *
        (X + 2 * C (PowerSeries.X : ℚ⟦X⟧)) := by
  intro h
  have h0 := congrArg (fun p ↦ coeff 4 (constantCoeff p)) h
  have hK0 : constantCoeff skewK = skewKSeq 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_skewK]
  simp only [map_mul, map_sub, map_add, map_pow, map_one, map_ofNat, constantCoeff_C,
    constantCoeff_X, zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero, zero_add, hK0] at h0
  have hl : coeff 4 ((1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) *
      (2 - PowerSeries.X ^ 2) ^ 2 * 1 * skewKSeq 0) = 0 := by
    rw [show (1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) * (2 - PowerSeries.X ^ 2) ^ 2 * 1 * skewKSeq 0 =
        (PowerSeries.X ^ 2 - 2) *
          ((PowerSeries.X ^ 2 - 2) * (1 + PowerSeries.X ^ 2) * skewKSeq 0) by ring,
      skewKSeq_zero_mul_eq]
    let T : ℚ⟦X⟧ := -PowerSeries.X ^ 3 + skewR2 * PowerSeries.X ^ 2 + 2 * PowerSeries.X - skewR2
    have hT0 : coeff 0 T = 0 := by
      dsimp [T]; simp [coeff_zero_eq_constantCoeff_apply, constantCoeff_skewR2]
    have hT1 : coeff 1 T = 0 := by
      dsimp [T]
      rw [map_sub, map_add, map_add, map_neg, coeff_X_pow, ite_eq_right (by decide : (1 : ℕ) ≠ 3),
        neg_zero, zero_add, mul_comm skewR2, coeff_X_pow_mul',
        ite_eq_right (by omega : ¬ 2 ≤ 1), zero_add,
        show (2 : ℚ⟦X⟧) * PowerSeries.X = C 2 * PowerSeries.X by simp [map_ofNat],
        coeff_C_mul, coeff_X, ite_eq_left rfl, skewR2_coeff_one]
      norm_num
    have hT2 : coeff 2 T = 0 := by
      dsimp [T]
      rw [map_sub, map_add, map_add, map_neg, coeff_X_pow, ite_eq_right (by decide : (2 : ℕ) ≠ 3),
        neg_zero, zero_add, mul_comm skewR2, coeff_X_pow_mul', ite_eq_left (by omega : 2 ≤ 2),
        show 2 - 2 = 0 by rfl, skewR2_coeff_zero, zero_add,
        show (2 : ℚ⟦X⟧) * PowerSeries.X = C 2 * PowerSeries.X by simp [map_ofNat],
        coeff_C_mul, coeff_X, ite_eq_right (by decide : (2 : ℕ) ≠ 1), skewR2_coeff_two]
      norm_num
    have hT3 : coeff 3 T = 0 := by
      dsimp [T]
      rw [map_sub, map_add, map_add, map_neg, coeff_X_pow, ite_eq_left rfl,
        mul_comm skewR2, coeff_X_pow_mul', ite_eq_left (by omega : 2 ≤ 3),
        show 3 - 2 = 1 by rfl, skewR2_coeff_one,
        show (2 : ℚ⟦X⟧) * PowerSeries.X = C 2 * PowerSeries.X by simp [map_ofNat],
        coeff_C_mul, coeff_X, ite_eq_right (by decide : (3 : ℕ) ≠ 1), skewR2_coeff_three]
      norm_num
    have hZ0 : coeff 0 (PowerSeries.X * T) = 0 := by simp [coeff_zero_eq_constantCoeff_apply]
    have hZ1 : coeff 1 (PowerSeries.X * T) = 0 := by rw [coeff_succ_X_mul, hT0]
    have hZ2 : coeff 2 (PowerSeries.X * T) = 0 := by rw [coeff_succ_X_mul, hT1]
    have hZ3 : coeff 3 (PowerSeries.X * T) = 0 := by rw [coeff_succ_X_mul, hT2]
    have hZ4 : coeff 4 (PowerSeries.X * T) = 0 := by rw [coeff_succ_X_mul, hT3]
    change coeff 4 ((PowerSeries.X ^ 2 - 2) * (2 * T * PowerSeries.X)) = 0
    rw [show (PowerSeries.X ^ 2 - 2) * (2 * T * PowerSeries.X) =
        C (2 : ℚ) * ((PowerSeries.X ^ 2 - 2) * (PowerSeries.X * T)) by
      simp [map_ofNat]; ring, coeff_C_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, hZ0, hZ1, hZ2, hZ3, hZ4]
  have hr : coeff 4 ((-3 * PowerSeries.X + 2 * skewR2) * PowerSeries.X ^ 2 *
      (2 * PowerSeries.X)) = 2 := by
    rw [show (-3 * PowerSeries.X + 2 * skewR2) * PowerSeries.X ^ 2 * (2 * PowerSeries.X) =
        C (4 : ℚ) * (PowerSeries.X ^ 3 * skewR2) - C (6 : ℚ) * PowerSeries.X ^ 4 by
      simp [map_ofNat]; ring,
      map_sub, coeff_C_mul, coeff_X_pow_mul', ite_eq_left (by omega : 3 ≤ 4),
      show 4 - 3 = 1 by rfl, skewR2_coeff_one, coeff_C_mul, coeff_X_pow]
    norm_num
  rw [hl, hr] at h0
  norm_num at h0

/-- Counterexample showing that even with the repaired numerator from
`skewE_rational_expansion_mul`, retaining the printed denominator factor
$1 - \frac{z^2 r_2}{(2 - z^2)^2} u^2$ from line 760 fails at $[u^2 z^9]$ ($8 \ne 0$). -/
theorem erratum_skewE_expansion_denom_printed :
    C ((1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) * (2 - PowerSeries.X ^ 2) ^ 2) *
        (1 - C ((PowerSeries.X ^ 2 * skewR2) * ((2 - PowerSeries.X ^ 2) ^ 2)⁻¹) * X ^ 2) *
        skewE ≠
      C ((skewR2 - 2 * PowerSeries.X) * PowerSeries.X * skewR2 ^ 2) *
        (X + 2 * C (PowerSeries.X : ℚ⟦X⟧)) := by
  intro h
  have hdiff := congrArg (coeff 2) (sub_eq_zero.mpr (h.trans skewE_rational_expansion_mul.symm))
  have hc2_eq :
      coeff 2
          (C ((1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) * (2 - PowerSeries.X ^ 2) ^ 2) *
              (1 - C ((PowerSeries.X ^ 2 * skewR2) * ((2 - PowerSeries.X ^ 2) ^ 2)⁻¹) * X ^ 2) *
              skewE -
            C ((1 + PowerSeries.X ^ 2) * (2 - PowerSeries.X ^ 2) ^ 2) *
              (1 - C ((skewR2 * (2 - PowerSeries.X ^ 2)⁻¹) ^ 2) * X ^ 2) * skewE) =
        (1 + PowerSeries.X ^ 2) * (skewR2 ^ 2 - PowerSeries.X ^ 2 * skewR2) * skewESeq 1 := by
    have hfac :
        C ((1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) * (2 - PowerSeries.X ^ 2) ^ 2) *
            (1 - C ((PowerSeries.X ^ 2 * skewR2) * ((2 - PowerSeries.X ^ 2) ^ 2)⁻¹) * X ^ 2) *
            skewE -
          C ((1 + PowerSeries.X ^ 2) * (2 - PowerSeries.X ^ 2) ^ 2) *
            (1 - C ((skewR2 * (2 - PowerSeries.X ^ 2)⁻¹) ^ 2) * X ^ 2) * skewE =
          C ((1 + PowerSeries.X ^ 2) * (skewR2 ^ 2 - PowerSeries.X ^ 2 * skewR2)) *
            (X ^ 2 * skewE) := by
      have hinv : (2 - (PowerSeries.X : ℚ⟦X⟧) ^ 2) ^ 2 *
          ((2 - PowerSeries.X ^ 2) ^ 2)⁻¹ = 1 :=
        PowerSeries.mul_inv_cancel _ (by simp [map_ofNat])
      have hinv' : (2 - (PowerSeries.X : ℚ⟦X⟧) ^ 2) * (2 - PowerSeries.X ^ 2)⁻¹ = 1 :=
        PowerSeries.mul_inv_cancel _ (by simp [map_ofNat])
      have hid :
          ((1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) * (2 - PowerSeries.X ^ 2) ^ 2) *
              ((skewR2 * (2 - PowerSeries.X ^ 2)⁻¹) ^ 2 -
                PowerSeries.X ^ 2 * skewR2 * ((2 - PowerSeries.X ^ 2) ^ 2)⁻¹) =
            (1 + PowerSeries.X ^ 2) * (skewR2 ^ 2 - PowerSeries.X ^ 2 * skewR2) := by
        calc
          ((1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) * (2 - PowerSeries.X ^ 2) ^ 2) *
              ((skewR2 * (2 - PowerSeries.X ^ 2)⁻¹) ^ 2 -
                PowerSeries.X ^ 2 * skewR2 * ((2 - PowerSeries.X ^ 2) ^ 2)⁻¹)
              = (1 + PowerSeries.X ^ 2) *
                  (((2 - PowerSeries.X ^ 2) * (2 - PowerSeries.X ^ 2)⁻¹) ^ 2 * skewR2 ^ 2 -
                    ((2 - PowerSeries.X ^ 2) ^ 2 * ((2 - PowerSeries.X ^ 2) ^ 2)⁻¹) *
                      (PowerSeries.X ^ 2 * skewR2)) := by ring
          _ = (1 + PowerSeries.X ^ 2) * (skewR2 ^ 2 - PowerSeries.X ^ 2 * skewR2) := by
            rw [hinv', hinv, one_pow, one_mul, one_mul]
      calc
        C ((1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) * (2 - PowerSeries.X ^ 2) ^ 2) *
            (1 - C ((PowerSeries.X ^ 2 * skewR2) * ((2 - PowerSeries.X ^ 2) ^ 2)⁻¹) * X ^ 2) *
            skewE -
          C ((1 + PowerSeries.X ^ 2) * (2 - PowerSeries.X ^ 2) ^ 2) *
            (1 - C ((skewR2 * (2 - PowerSeries.X ^ 2)⁻¹) ^ 2) * X ^ 2) * skewE
            = C (((1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) * (2 - PowerSeries.X ^ 2) ^ 2) *
                ((skewR2 * (2 - PowerSeries.X ^ 2)⁻¹) ^ 2 -
                  PowerSeries.X ^ 2 * skewR2 * ((2 - PowerSeries.X ^ 2) ^ 2)⁻¹)) *
                (X ^ 2 * skewE) := by
              simp only [map_mul, map_sub]; ring
        _ = C ((1 + PowerSeries.X ^ 2) * (skewR2 ^ 2 - PowerSeries.X ^ 2 * skewR2)) *
              (X ^ 2 * skewE) := by rw [hid]
    rw [hfac, coeff_C_mul, coeff_X_pow_mul', ite_eq_left (by omega : 2 ≤ 2),
      show 2 - 2 = 0 by rfl, coeff_skewE]
  rw [map_zero, hc2_eq] at hdiff
  have hD_ne : (1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) ≠ 0 := by
    intro h0
    have h1 := congrArg constantCoeff h0
    simp at h1
  have h1 : (skewR2 ^ 2 - PowerSeries.X ^ 2 * skewR2) * skewESeq 1 = 0 :=
    mul_left_cancel₀ hD_ne (by rw [mul_zero]; linear_combination hdiff)
  have hr2_ne : (skewR2 ^ 2 - (PowerSeries.X : ℚ⟦X⟧) ^ 2 * skewR2) ≠ 0 := by
    intro h0
    have hc2 := congrArg (coeff 2) h0
    rw [map_sub, skewR2_sq_coeff_two, coeff_X_pow_mul', ite_eq_left (by omega : 2 ≤ 2),
      show 2 - 2 = 0 by rfl, skewR2_coeff_zero, map_zero] at hc2
    norm_num at hc2
  have he1_zero : skewESeq 1 = 0 := (mul_eq_zero.mp h1).resolve_left hr2_ne
  have hc7 := congrArg (coeff 7) he1_zero
  rw [coeff_skewESeq, skewECount_one_seven, map_zero] at hc7
  norm_num at hc7

end SkewExpansionErrata

section SkewCoefficientAndPrefixErrata

private lemma weightedTrinomial_one_zero : weightedTrinomial 1 0 = 1 :=
  weightedTrinomial_zero_right 1

private lemma weightedTrinomial_one_one : weightedTrinomial 1 1 = 3 := by
  refine Nat.cast_injective (R := ℚ) ?_
  rw [← coeff_weightedTrinomial (R := ℚ) 1 1, pow_one, map_add, map_add, coeff_one,
    show (3 : ℚ⟦X⟧) * PowerSeries.X = C 3 * PowerSeries.X by simp [map_ofNat],
    coeff_C_mul, coeff_X, coeff_X_pow]
  norm_num

private lemma weightedTrinomial_one_two : weightedTrinomial 1 2 = 1 := by
  refine Nat.cast_injective (R := ℚ) ?_
  rw [← coeff_weightedTrinomial (R := ℚ) 1 2, pow_one, map_add, map_add, coeff_one,
    show (3 : ℚ⟦X⟧) * PowerSeries.X = C 3 * PowerSeries.X by simp [map_ofNat],
    coeff_C_mul, coeff_X, coeff_X_pow]
  norm_num

/-- Counterexample to the coefficient identity on lines 793--798 of `main.tex` for
$\ell = 1, n = 1$: writing $Z = z^2$, the series $r_2(z)$ is an odd series in $z$ with
$[z^2] r_2 = 0$, whereas the right-hand side formula produces $1$ (evaluating
$[Z^1] (r_2 / z) = [z^3] r_2 = 1$). -/
theorem erratum_skewR2_pow_coeff_printed_one :
    coeff (2 * 1) (skewR2 ^ 1) ≠
      ∑ k ∈ Finset.range (1 + 1),
        (Nat.choose 1 k : ℚ) * 2 ^ (1 - k) *
          ((if k ≤ 1 then (weightedTrinomial (1 - 1) (1 - k) : ℚ) else 0) -
            (if k + 2 ≤ 1 then (weightedTrinomial (1 - 1) (1 - k - 2) : ℚ) else 0)) := by
  rw [pow_one, show 2 * 1 = 2 by rfl, skewR2_coeff_two, Finset.sum_range_succ,
    Finset.sum_range_one]
  norm_num

/-- Counterexample to the coefficient identity on lines 793--798 of `main.tex` for
$\ell = 2, n = 2$: $r_2(z)^2$ lies in $\mathbb{Q}\llbracket z^2 \rrbracket$, and its
$[Z^2] = [z^4]$ coefficient is $4$, whereas the right-hand side formula produces
$13 = [Z^2] s(Z)^2 = [z^6] r_2(z)^2$. -/
theorem erratum_skewR2_pow_coeff_printed_two :
    coeff (2 * 2) (skewR2 ^ 2) ≠
      ∑ k ∈ Finset.range (2 + 1),
        (Nat.choose 2 k : ℚ) * 2 ^ (2 - k) *
          ((if k ≤ 2 then (weightedTrinomial (2 - 1) (2 - k) : ℚ) else 0) -
            (if k + 2 ≤ 2 then (weightedTrinomial (2 - 1) (2 - k - 2) : ℚ) else 0)) := by
  rw [show 2 * 2 = 4 by rfl, skewR2_sq_coeff_four, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_self, Nat.sub_zero,
    weightedTrinomial_one_zero, weightedTrinomial_one_one, weightedTrinomial_one_two]
  norm_num

/-- Non-completability witness for the skew Stanley--Dyck prefix graph (contrasting lines 188--190
and 427--428): `[.U, .U, .U, .U, .D, .D, .R]` and `[.U, .U, .U, .U, .D, .R, .R]` are valid
`IsSkewStanleyPrefix` words counted by `skewStanleyPrefixCount 7 = 38`, yet neither extends to an
`IsSkewStanleyWord`. -/
theorem erratum_skewPrefix_not_completable :
    skewStanleyPrefixCount 7 = 38 ∧
      skewECount 1 7 = 2 ∧
      IsSkewStanleyPrefix [.U, .U, .U, .U, .D, .D, .R] ∧
      IsSkewStanleyPrefix [.U, .U, .U, .U, .D, .R, .R] ∧
      (¬ ∃ s, IsSkewStanleyWord ([.U, .U, .U, .U, .D, .D, .R] ++ s)) ∧
      (¬ ∃ s, IsSkewStanleyWord ([.U, .U, .U, .U, .D, .R, .R] ++ s)) :=
  ⟨skewStanleyPrefixCount_values.2.2.2.2.2.2.2.1, skewECount_one_seven,
    isSkewEState_one_witness₁.2.1, isSkewEState_one_witness₂.2.1,
    not_completable_witness₁, not_completable_witness₂⟩

end SkewCoefficientAndPrefixErrata

end Combinatorics

end Papers.arxiv_2402_01429
