module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yen-Chi Roger Lin, Shu-Yen Pan, "A
   Recursive Relation for Bipartition Numbers", arXiv:2406.14851,
   https://arxiv.org/abs/2406.14851. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14851.GeneratingFunction
public import PaperLib.NumberTheory.QSeries.PentagonalDissectionExt

/-!
# Congruence Relations Modulo 5 for Bipartition Numbers

Formalization of Appendix A of Yen-Chi Roger Lin and Shu-Yen Pan, *A Recursive Relation for
Bipartition Numbers* (`arXiv:2406.14851v1`), proving the congruences
$p_2(5n + 2) \equiv p_2(5n + 3) \equiv p_2(5n + 4) \equiv 0 \pmod{5}$ via Michael Hirschhorn's
$5$-dissection of the partition generating series:

- **Paper's Rogers--Ramanujan notation**: `paperRogersRamanujan R` ($R(q) =
  \frac{(q^2; q^5)_\infty (q^3; q^5)_\infty}{(q; q^5)_\infty (q^4; q^5)_\infty}$, the reciprocal
  of `PowerSeries.rogersRamanujan R`), `paperC R` ($c = R(q^5)$), and `hirschhornFactor R`
  ($f(q)$).
- **Hirschhorn's partition identity and Ramanujan's congruence**:
  `partitionSeries_eq_qPochhammer_hirschhornFactor`, `sum_partition_five_mul_add_four_series`,
  `five_dvd_partitionCount_five_mul_add_four`, and `partitionCount_five_mul_add_four_modEq_zero`.
- **Squared bipartition series and explicit 17-term $f(q)^2$**:
  `bipartitionSeries_eq_qPochhammer_hirschhornFactor_sq` and `hirschhornFactor_sq_eq`.
- **Exact $5$-dissections of $\sum_{n=0}^\infty p_2(n) q^n$ for $5n+2$, $5n+3$, $5n+4$**:
  `dissect_five_two_bipartitionSeries`, `sum_bipartition_five_mul_add_two_series`,
  `dissect_five_three_bipartitionSeries`, `sum_bipartition_five_mul_add_three_series`,
  `dissect_five_four_bipartitionSeries`, and `sum_bipartition_five_mul_add_four_series`.
- **Congruences modulo $5$**:
  `five_dvd_bipartitionCount_five_mul_add_two`, `five_dvd_bipartitionCount_five_mul_add_three`,
  `five_dvd_bipartitionCount_five_mul_add_four`, `bipartitionCount_mod_five_congruences`, and
  `bipartitionCount_modEq_zero_mod_five`, proved under standard Lean axioms.

## Main declarations

- `paperRogersRamanujan`, `paperC`, `hirschhornFactor`,
  `hirschhornFactor_eq_hirschhornDissectionFactor`.
- `partitionSeries_eq_qPochhammer_hirschhornFactor`, `sum_partition_five_mul_add_four_series`,
  `five_dvd_partitionCount_five_mul_add_four`, `partitionCount_five_mul_add_four_modEq_zero`.
- `bipartitionSeries_eq_qPochhammer_hirschhornFactor_sq`, `hirschhornFactor_sq_eq`.
- `dissect_five_two_bipartitionSeries`, `sum_bipartition_five_mul_add_two_series`,
  `dissect_five_three_bipartitionSeries`, `sum_bipartition_five_mul_add_three_series`,
  `dissect_five_four_bipartitionSeries`, `sum_bipartition_five_mul_add_four_series`.
- `five_dvd_bipartitionCount_five_mul_add_two`, `five_dvd_bipartitionCount_five_mul_add_three`,
  `five_dvd_bipartitionCount_five_mul_add_four`, `bipartitionCount_mod_five_congruences`,
  `bipartitionCount_modEq_zero_mod_five`.

## Source correspondence

Source file: `bipartition.tex` (`arXiv:2406.14851v1`), Appendix A:

- Lines 400–410: `paperRogersRamanujan`, `paperC`, `paperC_eq_ringInverse`,
  `coeff_paperC_of_not_five_dvd`.
- Lines 411–426 (`\label{eq:partition-modulo}`): `hirschhornFactor`,
  `partitionSeries_eq_qPochhammer_hirschhornFactor`, `sum_partition_five_mul_add_four_series`,
  `five_dvd_partitionCount_five_mul_add_four`, `partitionCount_five_mul_add_four_modEq_zero`.
- Lines 429–440 (`\label{eq:bipartition-modulo}`):
  `bipartitionSeries_eq_qPochhammer_hirschhornFactor_sq`, `hirschhornFactor_sq_eq`.
- Lines 441–452 (`\label{thm:bi-congruence}`):
  `dissect_five_two_bipartitionSeries`, `sum_bipartition_five_mul_add_two_series`,
  `dissect_five_three_bipartitionSeries`, `sum_bipartition_five_mul_add_three_series`,
  `dissect_five_four_bipartitionSeries`, `sum_bipartition_five_mul_add_four_series`,
  `five_dvd_bipartitionCount_five_mul_add_two`, `five_dvd_bipartitionCount_five_mul_add_three`,
  `five_dvd_bipartitionCount_five_mul_add_four`, `bipartitionCount_mod_five_congruences`.
-/

public section

namespace Papers.arxiv_2406_14851

open PowerSeries
open scoped Finset PowerSeries

/-! ### Paper's Rogers--Ramanujan Reciprocal Notation -/

section PaperNotation

private lemma isUnit_of_constantCoeff_eq_one {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : constantCoeff f = 1) : IsUnit f :=
  isUnit_iff_constantCoeff.mpr (hf.symm ▸ isUnit_one)

private lemma constantCoeff_ringInverse_of_one {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : constantCoeff f = 1) : constantCoeff (Ring.inverse f) = 1 := by
  have h := (isUnit_of_constantCoeff_eq_one hf).map_ringInverse constantCoeff
  rwa [hf, Ring.inverse_one] at h

private lemma isUnit_qPochhammerMod_one_four (R : Type*) [CommRing R] :
    IsUnit (qPochhammerMod R 1 5 * qPochhammerMod R 4 5) :=
  (isUnit_qPochhammerMod R (by decide)).mul (isUnit_qPochhammerMod R (by decide))

private lemma isUnit_qPochhammerMod_two_three (R : Type*) [CommRing R] :
    IsUnit (qPochhammerMod R 2 5 * qPochhammerMod R 3 5) :=
  (isUnit_qPochhammerMod R (by decide)).mul (isUnit_qPochhammerMod R (by decide))

/-- The paper's Rogers--Ramanujan quotient
$R(q) = \frac{(q^2; q^5)_\infty (q^3; q^5)_\infty}{(q; q^5)_\infty (q^4; q^5)_\infty}$, which is
the reciprocal of `PowerSeries.rogersRamanujan R`. -/
noncomputable def paperRogersRamanujan (R : Type*) [CommRing R] : R⟦X⟧ :=
  qPochhammerMod R 2 5 * qPochhammerMod R 3 5 *
    Ring.inverse (qPochhammerMod R 1 5 * qPochhammerMod R 4 5)

/-- Definitional expansion of `paperRogersRamanujan`. -/
theorem paperRogersRamanujan_def (R : Type*) [CommRing R] :
    paperRogersRamanujan R =
      qPochhammerMod R 2 5 * qPochhammerMod R 3 5 *
        Ring.inverse (qPochhammerMod R 1 5 * qPochhammerMod R 4 5) := by
  rfl

@[simp, grind =]
lemma constantCoeff_paperRogersRamanujan (R : Type*) [CommRing R] :
    constantCoeff (paperRogersRamanujan R) = 1 := by
  rw [paperRogersRamanujan_def, map_mul, map_mul, constantCoeff_qPochhammerMod R (by decide),
    constantCoeff_qPochhammerMod R (by decide), constantCoeff_ringInverse_of_one (by simp),
    mul_one, mul_one]

/-- `paperRogersRamanujan R` is a unit in `R⟦X⟧`. -/
theorem isUnit_paperRogersRamanujan (R : Type*) [CommRing R] : IsUnit (paperRogersRamanujan R) :=
  isUnit_of_constantCoeff_eq_one (constantCoeff_paperRogersRamanujan R)

@[simp, grind =]
theorem map_paperRogersRamanujan {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    map f (paperRogersRamanujan R) = paperRogersRamanujan S := by
  rw [paperRogersRamanujan_def, map_mul, map_mul, map_qPochhammerMod, map_qPochhammerMod,
    (isUnit_qPochhammerMod_one_four R).map_ringInverse (map f), map_mul, map_qPochhammerMod,
    map_qPochhammerMod, paperRogersRamanujan_def]

/-- `paperRogersRamanujan R` is the reciprocal `Ring.inverse (rogersRamanujan R)`. -/
theorem paperRogersRamanujan_eq_ringInverse (R : Type*) [CommRing R] :
    paperRogersRamanujan R = Ring.inverse (rogersRamanujan R) := by
  have h1 : (qPochhammerMod R 1 5 * qPochhammerMod R 4 5) *
      Ring.inverse (qPochhammerMod R 1 5 * qPochhammerMod R 4 5) = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_qPochhammerMod_one_four R)
  have h2 : Ring.inverse (qPochhammerMod R 2 5 * qPochhammerMod R 3 5) *
      (qPochhammerMod R 2 5 * qPochhammerMod R 3 5) = 1 :=
    Ring.inverse_mul_cancel _ (isUnit_qPochhammerMod_two_three R)
  have hprod : rogersRamanujan R * paperRogersRamanujan R = 1 := by
    calc rogersRamanujan R * paperRogersRamanujan R
        = ((qPochhammerMod R 1 5 * qPochhammerMod R 4 5) *
            Ring.inverse (qPochhammerMod R 1 5 * qPochhammerMod R 4 5)) *
            (Ring.inverse (qPochhammerMod R 2 5 * qPochhammerMod R 3 5) *
              (qPochhammerMod R 2 5 * qPochhammerMod R 3 5)) := by
          rw [rogersRamanujan_def, paperRogersRamanujan_def]
          ring
      _ = 1 := by rw [h1, h2, mul_one]
  have h := congrArg (Ring.inverse (rogersRamanujan R) * ·) hprod
  rwa [← mul_assoc, ringInverse_mul_rogersRamanujan, one_mul, mul_one] at h

/-- `Ring.inverse (paperRogersRamanujan R)` recovers `PowerSeries.rogersRamanujan R`. -/
theorem ringInverse_paperRogersRamanujan (R : Type*) [CommRing R] :
    Ring.inverse (paperRogersRamanujan R) = rogersRamanujan R := by
  rw [paperRogersRamanujan_eq_ringInverse]
  exact Ring.inverse_inverse (isUnit_rogersRamanujan R)

/-- `paperRogersRamanujan R * rogersRamanujan R = 1`. -/
theorem paperRogersRamanujan_mul_rogersRamanujan (R : Type*) [CommRing R] :
    paperRogersRamanujan R * rogersRamanujan R = 1 := by
  rw [paperRogersRamanujan_eq_ringInverse, ringInverse_mul_rogersRamanujan]

/-- `rogersRamanujan R * paperRogersRamanujan R = 1`. -/
theorem rogersRamanujan_mul_paperRogersRamanujan (R : Type*) [CommRing R] :
    rogersRamanujan R * paperRogersRamanujan R = 1 := by
  rw [paperRogersRamanujan_eq_ringInverse, rogersRamanujan_mul_ringInverse]

/-- The series $c = R(q^5) = (R(X)).\mathrm{expand}\,5$ in `R⟦X⟧`. -/
noncomputable def paperC (R : Type*) [CommRing R] : R⟦X⟧ :=
  (paperRogersRamanujan R).expand 5 (by decide)

/-- Definitional expansion of `paperC`. -/
theorem paperC_def (R : Type*) [CommRing R] :
    paperC R = (paperRogersRamanujan R).expand 5 (by decide) := by
  rfl

/-- `paperC R` equals `Ring.inverse (rogersRamanujanFive R)`. -/
theorem paperC_eq_ringInverse (R : Type*) [CommRing R] :
    paperC R = Ring.inverse (rogersRamanujanFive R) := by
  rw [paperC_def, paperRogersRamanujan_eq_ringInverse, expand_ringInverse_rogersRamanujan]

/-- `Ring.inverse (paperC R)` equals `rogersRamanujanFive R`. -/
theorem ringInverse_paperC_eq_rogersRamanujanFive (R : Type*) [CommRing R] :
    Ring.inverse (paperC R) = rogersRamanujanFive R := by
  rw [paperC_eq_ringInverse]
  exact Ring.inverse_inverse (isUnit_rogersRamanujanFive R)

/-- `Ring.inverse (paperC R)` is the $5$-expansion of `Ring.inverse (paperRogersRamanujan R)`. -/
theorem ringInverse_paperC_eq_expand_ringInverse (R : Type*) [CommRing R] :
    Ring.inverse (paperC R) = (Ring.inverse (paperRogersRamanujan R)).expand 5 (by decide) := by
  rw [ringInverse_paperC_eq_rogersRamanujanFive, ringInverse_paperRogersRamanujan,
    rogersRamanujanFive_def]

@[simp, grind =]
lemma constantCoeff_paperC (R : Type*) [CommRing R] : constantCoeff (paperC R) = 1 := by
  rw [paperC_def, constantCoeff_expand, constantCoeff_paperRogersRamanujan]

/-- `paperC R` is a unit in `R⟦X⟧`. -/
theorem isUnit_paperC (R : Type*) [CommRing R] : IsUnit (paperC R) :=
  isUnit_of_constantCoeff_eq_one (constantCoeff_paperC R)

/-- `paperC R * rogersRamanujanFive R = 1`. -/
theorem paperC_mul_rogersRamanujanFive (R : Type*) [CommRing R] :
    paperC R * rogersRamanujanFive R = 1 := by
  rw [paperC_eq_ringInverse, ringInverse_mul_rogersRamanujanFive]

/-- `rogersRamanujanFive R * paperC R = 1`. -/
theorem rogersRamanujanFive_mul_paperC (R : Type*) [CommRing R] :
    rogersRamanujanFive R * paperC R = 1 := by
  rw [paperC_eq_ringInverse, rogersRamanujanFive_mul_ringInverse]

/-- `paperC R * Ring.inverse (paperC R) = 1`. -/
@[simp]
theorem paperC_mul_ringInverse (R : Type*) [CommRing R] :
    paperC R * Ring.inverse (paperC R) = 1 :=
  Ring.mul_inverse_cancel _ (isUnit_paperC R)

/-- `Ring.inverse (paperC R) * paperC R = 1`. -/
@[simp]
theorem ringInverse_mul_paperC (R : Type*) [CommRing R] :
    Ring.inverse (paperC R) * paperC R = 1 :=
  Ring.inverse_mul_cancel _ (isUnit_paperC R)

@[simp, grind =]
theorem map_paperC {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    map f (paperC R) = paperC S := by
  rw [paperC_def, map_expand, map_paperRogersRamanujan, paperC_def]

/-- Every nonzero term in the power-series expansion of `c = R(q^5)` has exponent divisible
by `5`. -/
theorem coeff_paperC_of_not_five_dvd (R : Type*) [CommRing R] {n : ℕ} (hn : ¬ 5 ∣ n) :
    coeff n (paperC R) = 0 := by
  rw [paperC_def, coeff_expand_of_not_dvd 5 (by decide) _ hn]

/-- Every nonzero term in the power-series expansion of `c⁻¹ = R(q^5)⁻¹` has exponent divisible
by `5`. -/
theorem coeff_ringInverse_paperC_of_not_five_dvd (R : Type*) [CommRing R] {n : ℕ}
    (hn : ¬ 5 ∣ n) : coeff n (Ring.inverse (paperC R)) = 0 := by
  rw [ringInverse_paperC_eq_expand_ringInverse, coeff_expand_of_not_dvd 5 (by decide) _ hn]

end PaperNotation

/-! ### Hirschhorn's Factor and Partition Modulo Equation -/

section PartitionModulo

/-- The degree-$8$ polynomial factor $f(q)$ in `c = R(q^5)` and $c^{-1}$:
$f(q) = c^4 + c^3 q + 2c^2 q^2 + 3c q^3 + 5q^4 - 3c^{-1} q^5 + 2c^{-2} q^6 - c^{-3} q^7
+ c^{-4} q^8$. -/
noncomputable def hirschhornFactor (R : Type*) [CommRing R] : R⟦X⟧ :=
  let c := paperC R
  let ci := Ring.inverse (paperC R)
  c ^ 4 + c ^ 3 * X + 2 * c ^ 2 * X ^ 2 + 3 * c * X ^ 3 + 5 * X ^ 4 -
    3 * ci * X ^ 5 + 2 * ci ^ 2 * X ^ 6 - ci ^ 3 * X ^ 7 + ci ^ 4 * X ^ 8

/-- Definitional expansion of `hirschhornFactor`. -/
theorem hirschhornFactor_def (R : Type*) [CommRing R] :
    hirschhornFactor R =
      paperC R ^ 4 + paperC R ^ 3 * X + 2 * paperC R ^ 2 * X ^ 2 + 3 * paperC R * X ^ 3 +
        5 * X ^ 4 - 3 * Ring.inverse (paperC R) * X ^ 5 +
        2 * Ring.inverse (paperC R) ^ 2 * X ^ 6 - Ring.inverse (paperC R) ^ 3 * X ^ 7 +
        Ring.inverse (paperC R) ^ 4 * X ^ 8 := by
  rfl

@[simp, grind =]
lemma constantCoeff_hirschhornFactor (R : Type*) [CommRing R] :
    constantCoeff (hirschhornFactor R) = 1 := by
  simp [hirschhornFactor_def, constantCoeff_ringInverse_of_one]

@[simp, grind =]
theorem map_hirschhornFactor {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    map f (hirschhornFactor R) = hirschhornFactor S := by
  simp only [hirschhornFactor_def, map_add, map_sub, map_mul, map_pow, map_ofNat, map_X,
    (isUnit_paperC R).map_ringInverse (map f), map_paperC]

/-- `hirschhornFactor R` agrees with `PowerSeries.hirschhornDissectionFactor R`. -/
theorem hirschhornFactor_eq_hirschhornDissectionFactor (R : Type*) [CommRing R] :
    hirschhornFactor R = hirschhornDissectionFactor R := by
  rw [hirschhornFactor_def, hirschhornDissectionFactor_def, paperC_eq_ringInverse,
    Ring.inverse_inverse (isUnit_rogersRamanujanFive R)]
  ring

/-- `expand`-product form of Hirschhorn's partition generating-series identity. -/
theorem partitionSeries_eq_expand_hirschhornFactor (R : Type*) [CommRing R] :
    Nat.Partition.partitionSeries R =
      expand 25 (by decide) (pentagonalSeries R) ^ 5 *
        Ring.inverse (expand 5 (by decide) (pentagonalSeries R)) ^ 6 *
        hirschhornFactor R := by
  rw [partitionSeries_eq_hirschhorn R, hirschhornFactor_eq_hirschhornDissectionFactor]

/-- Hirschhorn's partition generating-series identity:
$\sum_{n=0}^\infty p(n) q^n = \frac{(q^{25}; q^{25})^5}{(q^5; q^5)^6} f(q)$. -/
theorem partitionSeries_eq_qPochhammer_hirschhornFactor (R : Type*) [CommRing R] :
    Nat.Partition.partitionSeries R =
      qPochhammerMod R 25 25 ^ 5 * Ring.inverse (qPochhammerMod R 5 5) ^ 6 *
        hirschhornFactor R := by
  rw [partitionSeries_eq_expand_hirschhornFactor R,
    qPochhammerMod_self_eq_expand R (by decide : 1 ≤ 25),
    qPochhammerMod_self_eq_expand R (by decide : 1 ≤ 5)]

/-- Coefficient formula for `X ^ r * (dissect m r f).expand m hm` for `r < m`: its `k`-th
coefficient is `coeff k f` when `k % m = r`, and `0` otherwise. -/
theorem coeff_X_pow_mul_expand_dissect {R : Type*} [CommRing R] {m r : ℕ} (hm : m ≠ 0)
    (hr : r < m) (f : R⟦X⟧) (k : ℕ) :
    coeff k (X ^ r * (dissect m r f).expand m hm) = if k % m = r then coeff k f else 0 := by
  rw [coeff_X_pow_mul']
  split_ifs with hrk hmod hmod
  · have hdiv : k - r = m * (k / m) := by
      have hdm := Nat.div_add_mod k m
      omega
    rw [hdiv, coeff_expand_mul, coeff_dissect, ← hdiv, Nat.sub_add_cancel hrk]
  · refine coeff_expand_of_not_dvd m hm _ fun ⟨q, hq⟩ ↦ hmod ?_
    have hkq : k = m * q + r := by omega
    rw [hkq, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  · exfalso
    have hlt : k < r := Nat.lt_of_not_le hrk
    rw [Nat.mod_eq_of_lt (hlt.trans hr)] at hmod
    exact hlt.ne hmod
  · rfl

/-- Exact `5n + 4` dissection identity for the partition generating series:
$\sum_{n=0}^\infty p(5n+4) q^{5n+4} = 5 \frac{(q^{25}; q^{25})^5}{(q^5; q^5)^6} q^4$. -/
theorem sum_partition_five_mul_add_four_series (R : Type*) [CommRing R] :
    X ^ 4 * (dissect 5 4 (Nat.Partition.partitionSeries R)).expand 5 (by decide) =
      5 * qPochhammerMod R 25 25 ^ 5 * Ring.inverse (qPochhammerMod R 5 5) ^ 6 * X ^ 4 := by
  rw [dissect_five_four_partitionSeries R]
  simp only [map_mul, map_pow, map_ofNat, ← expand_mul]
  rw [← qPochhammerMod_self_eq_expand R (by decide : 1 ≤ 25),
    ← ringInverse_pentagonalSeries_eq_partitionSeries R,
    (isUnit_pentagonalSeries R).map_ringInverse (expand 5 (by decide)),
    ← qPochhammerMod_self_eq_expand R (by decide : 1 ≤ 5)]
  ring

/-- Ramanujan's divisibility congruence `5 ∣ p(5n + 4)` deduced from Hirschhorn's `5`-dissection
of the partition generating series (Appendix A). -/
theorem five_dvd_partitionCount_five_mul_add_four (n : ℕ) :
    5 ∣ partitionCount (5 * n + 4) := by
  have h := congrArg (coeff n) (dissect_five_four_partitionSeries ℤ)
  rw [coeff_dissect, Nat.Partition.coeff_partitionSeries, ← partitionCount_def] at h
  have hdvd : (5 : ℤ) ∣ (partitionCount (5 * n + 4) : ℤ) := by
    rw [h, show (5 : ℤ⟦X⟧) = C (5 : ℤ) by rfl, mul_assoc, coeff_C_mul]
    exact dvd_mul_right 5 _
  exact Int.natCast_dvd_natCast.mp hdvd

/-- Ramanujan's congruence $p(5n + 4) \equiv 0 \pmod{5}$ in `Nat.ModEq` form (Appendix A). -/
theorem partitionCount_five_mul_add_four_modEq_zero (n : ℕ) :
    partitionCount (5 * n + 4) ≡ 0 [MOD 5] :=
  Nat.modEq_zero_iff_dvd.mpr (five_dvd_partitionCount_five_mul_add_four n)

end PartitionModulo

/-! ### Bipartition Series and Explicit Square of the Hirschhorn Factor -/

section BipartitionSquare

/-- Hirschhorn-factor formula for the bipartition generating series:
$\sum_{n=0}^\infty p_2(n) q^n = \frac{(q^{25}; q^{25})^{10}}{(q^5; q^5)^{12}} f(q)^2$. -/
theorem bipartitionSeries_eq_qPochhammer_hirschhornFactor_sq (R : Type*) [CommRing R] :
    bipartitionSeries R =
      qPochhammerMod R 25 25 ^ 10 * Ring.inverse (qPochhammerMod R 5 5) ^ 12 *
        hirschhornFactor R ^ 2 := by
  rw [bipartitionSeries_eq_partitionSeries_sq R,
    partitionSeries_eq_qPochhammer_hirschhornFactor R]
  ring

private lemma hirschhornPoly_sq {R : Type*} [CommRing R] {c ci : R} (hc : c * ci = 1) (x : R) :
    (c ^ 4 + c ^ 3 * x + 2 * c ^ 2 * x ^ 2 + 3 * c * x ^ 3 + 5 * x ^ 4 -
        3 * ci * x ^ 5 + 2 * ci ^ 2 * x ^ 6 - ci ^ 3 * x ^ 7 + ci ^ 4 * x ^ 8) ^ 2 =
      c ^ 8 + 2 * c ^ 7 * x + 5 * c ^ 6 * x ^ 2 + 10 * c ^ 5 * x ^ 3 + 20 * c ^ 4 * x ^ 4 +
        16 * c ^ 3 * x ^ 5 + 27 * c ^ 2 * x ^ 6 + 20 * c * x ^ 7 + 15 * x ^ 8 -
        20 * ci * x ^ 9 + 27 * ci ^ 2 * x ^ 10 - 16 * ci ^ 3 * x ^ 11 +
        20 * ci ^ 4 * x ^ 12 - 10 * ci ^ 5 * x ^ 13 + 5 * ci ^ 6 * x ^ 14 -
        2 * ci ^ 7 * x ^ 15 + ci ^ 8 * x ^ 16 := by
  set u := x * ci
  have hx : x = c * u := by
    change x = c * (x * ci)
    linear_combination -x * hc
  have hL :
      c ^ 4 + c ^ 3 * x + 2 * c ^ 2 * x ^ 2 + 3 * c * x ^ 3 + 5 * x ^ 4 -
          3 * ci * x ^ 5 + 2 * ci ^ 2 * x ^ 6 - ci ^ 3 * x ^ 7 + ci ^ 4 * x ^ 8 =
        c ^ 4 * (1 + u + 2 * u ^ 2 + 3 * u ^ 3 + 5 * u ^ 4 - 3 * u ^ 5 + 2 * u ^ 6 -
          u ^ 7 + u ^ 8) := by
    have h5 : 3 * ci * x ^ 5 = 3 * u * x ^ 4 := by change _ = 3 * (x * ci) * x ^ 4; ring
    have h6 : 2 * ci ^ 2 * x ^ 6 = 2 * u ^ 2 * x ^ 4 := by
      change _ = 2 * (x * ci) ^ 2 * x ^ 4; ring
    have h7 : ci ^ 3 * x ^ 7 = u ^ 3 * x ^ 4 := by change _ = (x * ci) ^ 3 * x ^ 4; ring
    have h8 : ci ^ 4 * x ^ 8 = u ^ 4 * x ^ 4 := by change _ = (x * ci) ^ 4 * x ^ 4; ring
    rw [h5, h6, h7, h8, hx]
    ring
  have hR :
      c ^ 8 + 2 * c ^ 7 * x + 5 * c ^ 6 * x ^ 2 + 10 * c ^ 5 * x ^ 3 + 20 * c ^ 4 * x ^ 4 +
          16 * c ^ 3 * x ^ 5 + 27 * c ^ 2 * x ^ 6 + 20 * c * x ^ 7 + 15 * x ^ 8 -
          20 * ci * x ^ 9 + 27 * ci ^ 2 * x ^ 10 - 16 * ci ^ 3 * x ^ 11 +
          20 * ci ^ 4 * x ^ 12 - 10 * ci ^ 5 * x ^ 13 + 5 * ci ^ 6 * x ^ 14 -
          2 * ci ^ 7 * x ^ 15 + ci ^ 8 * x ^ 16 =
        c ^ 8 * (1 + 2 * u + 5 * u ^ 2 + 10 * u ^ 3 + 20 * u ^ 4 + 16 * u ^ 5 + 27 * u ^ 6 +
          20 * u ^ 7 + 15 * u ^ 8 - 20 * u ^ 9 + 27 * u ^ 10 - 16 * u ^ 11 + 20 * u ^ 12 -
          10 * u ^ 13 + 5 * u ^ 14 - 2 * u ^ 15 + u ^ 16) := by
    have h9 : 20 * ci * x ^ 9 = 20 * u * x ^ 8 := by change _ = 20 * (x * ci) * x ^ 8; ring
    have h10 : 27 * ci ^ 2 * x ^ 10 = 27 * u ^ 2 * x ^ 8 := by
      change _ = 27 * (x * ci) ^ 2 * x ^ 8; ring
    have h11 : 16 * ci ^ 3 * x ^ 11 = 16 * u ^ 3 * x ^ 8 := by
      change _ = 16 * (x * ci) ^ 3 * x ^ 8; ring
    have h12 : 20 * ci ^ 4 * x ^ 12 = 20 * u ^ 4 * x ^ 8 := by
      change _ = 20 * (x * ci) ^ 4 * x ^ 8; ring
    have h13 : 10 * ci ^ 5 * x ^ 13 = 10 * u ^ 5 * x ^ 8 := by
      change _ = 10 * (x * ci) ^ 5 * x ^ 8; ring
    have h14 : 5 * ci ^ 6 * x ^ 14 = 5 * u ^ 6 * x ^ 8 := by
      change _ = 5 * (x * ci) ^ 6 * x ^ 8; ring
    have h15 : 2 * ci ^ 7 * x ^ 15 = 2 * u ^ 7 * x ^ 8 := by
      change _ = 2 * (x * ci) ^ 7 * x ^ 8; ring
    have h16 : ci ^ 8 * x ^ 16 = u ^ 8 * x ^ 8 := by
      change _ = (x * ci) ^ 8 * x ^ 8; ring
    rw [h9, h10, h11, h12, h13, h14, h15, h16, hx]
    ring
  rw [hL, hR]
  ring

/-- Explicit $17$-term expansion of $f(q)^2$ in `c = paperC R` and
`ci = Ring.inverse (paperC R)`. -/
theorem hirschhornFactor_sq_eq (R : Type*) [CommRing R] :
    hirschhornFactor R ^ 2 =
      paperC R ^ 8 + 2 * paperC R ^ 7 * X + 5 * paperC R ^ 6 * X ^ 2 +
        10 * paperC R ^ 5 * X ^ 3 + 20 * paperC R ^ 4 * X ^ 4 + 16 * paperC R ^ 3 * X ^ 5 +
        27 * paperC R ^ 2 * X ^ 6 + 20 * paperC R * X ^ 7 + 15 * X ^ 8 -
        20 * Ring.inverse (paperC R) * X ^ 9 + 27 * Ring.inverse (paperC R) ^ 2 * X ^ 10 -
        16 * Ring.inverse (paperC R) ^ 3 * X ^ 11 + 20 * Ring.inverse (paperC R) ^ 4 * X ^ 12 -
        10 * Ring.inverse (paperC R) ^ 5 * X ^ 13 + 5 * Ring.inverse (paperC R) ^ 6 * X ^ 14 -
        2 * Ring.inverse (paperC R) ^ 7 * X ^ 15 + Ring.inverse (paperC R) ^ 8 * X ^ 16 := by
  rw [hirschhornFactor_def]
  exact hirschhornPoly_sq (paperC_mul_ringInverse R) X

end BipartitionSquare

/-! ### Five-Dissections of the Bipartition Generating Series -/

section BipartitionFiveDissection

private lemma dissect_five_X_pow_mul_expand {R : Type*} [CommRing R] (r s : ℕ)
    (hr : r < 5) (hs : s < 5) (g : R⟦X⟧) :
    dissect 5 r ((X : R⟦X⟧) ^ s * g.expand 5 (by decide)) = if r = s then g else 0 := by
  rw [dissect_mul_expand (by decide) hr]
  have hx : dissect 5 r (X ^ s : R⟦X⟧) = if r = s then 1 else 0 := by
    ext n
    by_cases hrs : r = s
    · subst hrs
      rw [ite_eq_left rfl, coeff_dissect, coeff_X_pow, coeff_one]
      split_ifs <;> first | rfl | omega
    · rw [ite_eq_right hrs, coeff_dissect, map_zero, coeff_X_pow]
      split_ifs <;> first | rfl | omega
  rw [hx]
  split_ifs <;> simp

private lemma dissect_five_X_mul_expand {R : Type*} [CommRing R] (r : ℕ) (hr : r < 5)
    (g : R⟦X⟧) : dissect 5 r ((X : R⟦X⟧) * g.expand 5 (by decide)) = if r = 1 then g else 0 := by
  rw [← pow_one (X : R⟦X⟧)]
  exact dissect_five_X_pow_mul_expand r 1 hr (by decide) g

private lemma dissect_five_comb {R : Type*} [CommRing R] (r : ℕ) (hr : r < 5)
    (g0 g1 g2 g3 g4 : R⟦X⟧) :
    dissect 5 r (g0.expand 5 (by decide) + X * g1.expand 5 (by decide) +
      X ^ 2 * g2.expand 5 (by decide) + X ^ 3 * g3.expand 5 (by decide) +
      X ^ 4 * g4.expand 5 (by decide)) =
      if r = 0 then g0 else if r = 1 then g1 else if r = 2 then g2 else
        if r = 3 then g3 else g4 := by
  simp only [dissect_add]
  rw [dissect_five_X_mul_expand r hr, dissect_five_X_pow_mul_expand r 2 hr (by decide),
    dissect_five_X_pow_mul_expand r 3 hr (by decide),
    dissect_five_X_pow_mul_expand r 4 hr (by decide)]
  by_cases hr0 : r = 0
  · subst hr0
    rw [dissect_expand_zero (by decide)]
    simp
  · rw [dissect_expand_of_pos_of_lt (by decide) (Nat.pos_of_ne_zero hr0) hr]
    rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with rfl | rfl | rfl | rfl <;> simp

private lemma expand_five_qPochhammer_bipartition_prefactor (R : Type*) [CommRing R] :
    expand 5 (by decide)
        (qPochhammerMod R 5 5 ^ 10 * Ring.inverse (pentagonalSeries R) ^ 12) =
      qPochhammerMod R 25 25 ^ 10 * Ring.inverse (qPochhammerMod R 5 5) ^ 12 := by
  simp only [map_mul, map_pow]
  rw [expand_qPochhammerMod R 5 (by decide) 5 (by decide),
    (isUnit_pentagonalSeries R).map_ringInverse (expand 5 (by decide)),
    ← qPochhammerMod_self_eq_expand R (by decide : 1 ≤ 5)]

private lemma hirschhornFactor_sq_eq_five_dissection (R : Type*) [CommRing R] :
    let r := paperRogersRamanujan R
    let ri := Ring.inverse (paperRogersRamanujan R)
    hirschhornFactor R ^ 2 =
      (r ^ 8 + 16 * X * r ^ 3 + 27 * X ^ 2 * ri ^ 2 - 2 * X ^ 3 * ri ^ 7).expand 5
          (by decide) +
        X * (2 * r ^ 7 + 27 * X * r ^ 2 - 16 * X ^ 2 * ri ^ 3 + X ^ 3 * ri ^ 8).expand 5
          (by decide) +
        X ^ 2 * (5 * (r ^ 6 + 4 * X * r + 4 * X ^ 2 * ri ^ 4)).expand 5 (by decide) +
        X ^ 3 * (5 * (2 * r ^ 5 + 3 * X - 2 * X ^ 2 * ri ^ 5)).expand 5 (by decide) +
        X ^ 4 * (5 * (4 * r ^ 4 - 4 * X * ri + X ^ 2 * ri ^ 6)).expand 5 (by decide) := by
  rw [hirschhornFactor_sq_eq, ringInverse_paperC_eq_expand_ringInverse, paperC_def]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, expand_X]
  ring

private lemma dissect_five_bipartitionSeries_of_lt {R : Type*} [CommRing R] {r : ℕ}
    (hr : r < 5) :
    dissect 5 r (bipartitionSeries R) =
      qPochhammerMod R 5 5 ^ 10 * Ring.inverse (pentagonalSeries R) ^ 12 *
        dissect 5 r (hirschhornFactor R ^ 2) := by
  rw [bipartitionSeries_eq_qPochhammer_hirschhornFactor_sq R,
    ← expand_five_qPochhammer_bipartition_prefactor R,
    dissect_expand_mul (by decide) hr]

/-- $(5, 2)$-dissection of the bipartition generating series:
`dissect 5 2 (bipartitionSeries R) =
5 * (qPochhammerMod R 5 5 ^ 10 * Ring.inverse (pentagonalSeries R) ^ 12 *
(r ^ 6 + 4 * X * r + 4 * X ^ 2 * ri ^ 4))`. -/
theorem dissect_five_two_bipartitionSeries (R : Type*) [CommRing R] :
    dissect 5 2 (bipartitionSeries R) =
      5 * (qPochhammerMod R 5 5 ^ 10 * Ring.inverse (pentagonalSeries R) ^ 12 *
        (paperRogersRamanujan R ^ 6 + 4 * X * paperRogersRamanujan R +
          4 * X ^ 2 * Ring.inverse (paperRogersRamanujan R) ^ 4)) := by
  rw [dissect_five_bipartitionSeries_of_lt (by decide), hirschhornFactor_sq_eq_five_dissection,
    dissect_five_comb 2 (by decide)]
  norm_num
  ring

/-- Exact `5n + 2` dissection identity for the bipartition generating series:
$\sum_{n=0}^\infty p_2(5n+2) q^{5n+2} =
5 \frac{(q^{25}; q^{25})^{10}}{(q^5; q^5)^{12}} (c^6 q^2 + 4 c q^7 + 4 c^{-4} q^{12})$. -/
theorem sum_bipartition_five_mul_add_two_series (R : Type*) [CommRing R] :
    X ^ 2 * (dissect 5 2 (bipartitionSeries R)).expand 5 (by decide) =
      5 * qPochhammerMod R 25 25 ^ 10 * Ring.inverse (qPochhammerMod R 5 5) ^ 12 *
        (paperC R ^ 6 * X ^ 2 + 4 * paperC R * X ^ 7 +
          4 * Ring.inverse (paperC R) ^ 4 * X ^ 12) := by
  rw [dissect_five_two_bipartitionSeries R, map_mul, map_ofNat, map_mul,
    expand_five_qPochhammer_bipartition_prefactor R]
  simp only [map_add, map_mul, map_pow, map_ofNat, expand_X, ← paperC_def,
    ← ringInverse_paperC_eq_expand_ringInverse]
  ring

/-- $(5, 3)$-dissection of the bipartition generating series:
`dissect 5 3 (bipartitionSeries R) =
5 * (qPochhammerMod R 5 5 ^ 10 * Ring.inverse (pentagonalSeries R) ^ 12 *
(2 * r ^ 5 + 3 * X - 2 * X ^ 2 * ri ^ 5))`. -/
theorem dissect_five_three_bipartitionSeries (R : Type*) [CommRing R] :
    dissect 5 3 (bipartitionSeries R) =
      5 * (qPochhammerMod R 5 5 ^ 10 * Ring.inverse (pentagonalSeries R) ^ 12 *
        (2 * paperRogersRamanujan R ^ 5 + 3 * X -
          2 * X ^ 2 * Ring.inverse (paperRogersRamanujan R) ^ 5)) := by
  rw [dissect_five_bipartitionSeries_of_lt (by decide), hirschhornFactor_sq_eq_five_dissection,
    dissect_five_comb 3 (by decide)]
  norm_num
  ring

/-- Exact `5n + 3` dissection identity for the bipartition generating series:
$\sum_{n=0}^\infty p_2(5n+3) q^{5n+3} =
5 \frac{(q^{25}; q^{25})^{10}}{(q^5; q^5)^{12}} (2 c^5 q^3 + 3 q^8 - 2 c^{-5} q^{13})$. -/
theorem sum_bipartition_five_mul_add_three_series (R : Type*) [CommRing R] :
    X ^ 3 * (dissect 5 3 (bipartitionSeries R)).expand 5 (by decide) =
      5 * qPochhammerMod R 25 25 ^ 10 * Ring.inverse (qPochhammerMod R 5 5) ^ 12 *
        (2 * paperC R ^ 5 * X ^ 3 + 3 * X ^ 8 -
          2 * Ring.inverse (paperC R) ^ 5 * X ^ 13) := by
  rw [dissect_five_three_bipartitionSeries R, map_mul, map_ofNat, map_mul,
    expand_five_qPochhammer_bipartition_prefactor R]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, expand_X, ← paperC_def,
    ← ringInverse_paperC_eq_expand_ringInverse]
  ring

/-- $(5, 4)$-dissection of the bipartition generating series:
`dissect 5 4 (bipartitionSeries R) =
5 * (qPochhammerMod R 5 5 ^ 10 * Ring.inverse (pentagonalSeries R) ^ 12 *
(4 * r ^ 4 - 4 * X * ri + X ^ 2 * ri ^ 6))`. -/
theorem dissect_five_four_bipartitionSeries (R : Type*) [CommRing R] :
    dissect 5 4 (bipartitionSeries R) =
      5 * (qPochhammerMod R 5 5 ^ 10 * Ring.inverse (pentagonalSeries R) ^ 12 *
        (4 * paperRogersRamanujan R ^ 4 - 4 * X * Ring.inverse (paperRogersRamanujan R) +
          X ^ 2 * Ring.inverse (paperRogersRamanujan R) ^ 6)) := by
  rw [dissect_five_bipartitionSeries_of_lt (by decide), hirschhornFactor_sq_eq_five_dissection,
    dissect_five_comb 4 (by decide)]
  norm_num
  ring

/-- Exact `5n + 4` dissection identity for the bipartition generating series:
$\sum_{n=0}^\infty p_2(5n+4) q^{5n+4} =
5 \frac{(q^{25}; q^{25})^{10}}{(q^5; q^5)^{12}} (4 c^4 q^4 - 4 c^{-1} q^9 + c^{-6} q^{14})$. -/
theorem sum_bipartition_five_mul_add_four_series (R : Type*) [CommRing R] :
    X ^ 4 * (dissect 5 4 (bipartitionSeries R)).expand 5 (by decide) =
      5 * qPochhammerMod R 25 25 ^ 10 * Ring.inverse (qPochhammerMod R 5 5) ^ 12 *
        (4 * paperC R ^ 4 * X ^ 4 - 4 * Ring.inverse (paperC R) * X ^ 9 +
          Ring.inverse (paperC R) ^ 6 * X ^ 14) := by
  rw [dissect_five_four_bipartitionSeries R, map_mul, map_ofNat, map_mul,
    expand_five_qPochhammer_bipartition_prefactor R]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, expand_X, ← paperC_def,
    ← ringInverse_paperC_eq_expand_ringInverse]
  ring

end BipartitionFiveDissection

/-! ### Congruences Modulo 5 for Bipartition Numbers (Theorem `\ref{thm:bi-congruence}`) -/

section BipartitionCongruence

/-- `5 ∣ bipartitionCount (5 * n + 2)` for every `n : ℕ`. -/
theorem five_dvd_bipartitionCount_five_mul_add_two (n : ℕ) :
    5 ∣ bipartitionCount (5 * n + 2) := by
  have h := congrArg (coeff n) (dissect_five_two_bipartitionSeries ℤ)
  rw [coeff_dissect, coeff_bipartitionSeries] at h
  have hdvd : (5 : ℤ) ∣ (bipartitionCount (5 * n + 2) : ℤ) := by
    rw [h, show (5 : ℤ⟦X⟧) = C (5 : ℤ) by rfl, coeff_C_mul]
    exact dvd_mul_right 5 _
  exact Int.natCast_dvd_natCast.mp hdvd

/-- `5 ∣ bipartitionCount (5 * n + 3)` for every `n : ℕ`. -/
theorem five_dvd_bipartitionCount_five_mul_add_three (n : ℕ) :
    5 ∣ bipartitionCount (5 * n + 3) := by
  have h := congrArg (coeff n) (dissect_five_three_bipartitionSeries ℤ)
  rw [coeff_dissect, coeff_bipartitionSeries] at h
  have hdvd : (5 : ℤ) ∣ (bipartitionCount (5 * n + 3) : ℤ) := by
    rw [h, show (5 : ℤ⟦X⟧) = C (5 : ℤ) by rfl, coeff_C_mul]
    exact dvd_mul_right 5 _
  exact Int.natCast_dvd_natCast.mp hdvd

/-- `5 ∣ bipartitionCount (5 * n + 4)` for every `n : ℕ`. -/
theorem five_dvd_bipartitionCount_five_mul_add_four (n : ℕ) :
    5 ∣ bipartitionCount (5 * n + 4) := by
  have h := congrArg (coeff n) (dissect_five_four_bipartitionSeries ℤ)
  rw [coeff_dissect, coeff_bipartitionSeries] at h
  have hdvd : (5 : ℤ) ∣ (bipartitionCount (5 * n + 4) : ℤ) := by
    rw [h, show (5 : ℤ⟦X⟧) = C (5 : ℤ) by rfl, coeff_C_mul]
    exact dvd_mul_right 5 _
  exact Int.natCast_dvd_natCast.mp hdvd

/-- Divisibility congruences modulo `5` for bipartition numbers: for every nonnegative integer
`n`, `5` divides $p_2(5n + 2)$, $p_2(5n + 3)$, and $p_2(5n + 4)$. -/
theorem bipartitionCount_mod_five_congruences (n : ℕ) :
    5 ∣ bipartitionCount (5 * n + 2) ∧
      5 ∣ bipartitionCount (5 * n + 3) ∧
      5 ∣ bipartitionCount (5 * n + 4) :=
  ⟨five_dvd_bipartitionCount_five_mul_add_two n,
    five_dvd_bipartitionCount_five_mul_add_three n,
    five_dvd_bipartitionCount_five_mul_add_four n⟩

/-- Modular-arithmetic congruences for bipartition numbers modulo `5` using `Nat.ModEq`:
$p_2(5n + 2) \equiv p_2(5n + 3) \equiv p_2(5n + 4) \equiv 0 \pmod{5}$. -/
theorem bipartitionCount_modEq_zero_mod_five (n : ℕ) :
    bipartitionCount (5 * n + 2) ≡ 0 [MOD 5] ∧
      bipartitionCount (5 * n + 3) ≡ 0 [MOD 5] ∧
      bipartitionCount (5 * n + 4) ≡ 0 [MOD 5] := by
  simp only [Nat.modEq_zero_iff_dvd]
  exact bipartitionCount_mod_five_congruences n

/-- Low-coefficient sanity witness: `coeff 1 (paperRogersRamanujan ℤ) = 1`. -/
theorem coeff_one_paperRogersRamanujan : coeff 1 (paperRogersRamanujan ℤ) = 1 := by
  have h := congrArg (coeff 1) (paperRogersRamanujan_mul_rogersRamanujan ℤ)
  rw [coeff_one, ite_eq_right one_ne_zero, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_one] at h
  simp only [Nat.sub_zero, Nat.sub_self, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_paperRogersRamanujan, constantCoeff_rogersRamanujan,
    coeff_one_rogersRamanujan] at h
  omega

/-- Non-triviality witness: `paperRogersRamanujan ℤ ≠ 1`. -/
theorem paperRogersRamanujan_ne_one : paperRogersRamanujan ℤ ≠ 1 := fun h ↦ by
  have hc := congrArg (coeff 1) h
  rw [coeff_one_paperRogersRamanujan, coeff_one, ite_eq_right one_ne_zero] at hc
  omega

/-- Small-case sanity witness (`n = 0`, `5 * 0 + 2 = 2`):
`bipartitionCount (5 * 0 + 2) = 5` and `5 ∣ bipartitionCount (5 * 0 + 2)`. -/
theorem bipartitionCount_two_sanity :
    bipartitionCount (5 * 0 + 2) = 5 ∧ 5 ∣ bipartitionCount (5 * 0 + 2) := by
  have h := congrArg (coeff 0) (dissect_five_two_bipartitionSeries ℤ)
  rw [coeff_dissect, coeff_bipartitionSeries] at h
  have hval : (bipartitionCount (5 * 0 + 2) : ℤ) = 5 := by
    rw [h]
    simp [coeff_zero_eq_constantCoeff_apply, constantCoeff_ringInverse_of_one, map_ofNat]
  exact ⟨Int.ofNat.inj hval, five_dvd_bipartitionCount_five_mul_add_two 0⟩

/-- Small-case sanity witness (`n = 0`, `5 * 0 + 3 = 3`):
`bipartitionCount (5 * 0 + 3) = 10` and `5 ∣ bipartitionCount (5 * 0 + 3)`. -/
theorem bipartitionCount_three_sanity :
    bipartitionCount (5 * 0 + 3) = 10 ∧ 5 ∣ bipartitionCount (5 * 0 + 3) := by
  have h := congrArg (coeff 0) (dissect_five_three_bipartitionSeries ℤ)
  rw [coeff_dissect, coeff_bipartitionSeries] at h
  have hval : (bipartitionCount (5 * 0 + 3) : ℤ) = 10 := by
    rw [h]
    simp [coeff_zero_eq_constantCoeff_apply, constantCoeff_ringInverse_of_one, map_ofNat]
  exact ⟨Int.ofNat.inj hval, five_dvd_bipartitionCount_five_mul_add_three 0⟩

/-- Small-case sanity witness (`n = 0`, `5 * 0 + 4 = 4`):
`bipartitionCount (5 * 0 + 4) = 20` and `5 ∣ bipartitionCount (5 * 0 + 4)`. -/
theorem bipartitionCount_four_sanity :
    bipartitionCount (5 * 0 + 4) = 20 ∧ 5 ∣ bipartitionCount (5 * 0 + 4) := by
  have h := congrArg (coeff 0) (dissect_five_four_bipartitionSeries ℤ)
  rw [coeff_dissect, coeff_bipartitionSeries] at h
  have hval : (bipartitionCount (5 * 0 + 4) : ℤ) = 20 := by
    rw [h]
    simp [coeff_zero_eq_constantCoeff_apply, constantCoeff_ringInverse_of_one, map_ofNat]
  exact ⟨Int.ofNat.inj hval, five_dvd_bipartitionCount_five_mul_add_four 0⟩

end BipartitionCongruence

end Papers.arxiv_2406_14851
