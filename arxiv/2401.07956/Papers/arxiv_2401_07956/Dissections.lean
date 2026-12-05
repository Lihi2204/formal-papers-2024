module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taylor Daniels, "Vanishing coefficients in
   two $q$-series related to Legendre-signed partitions", arXiv:2401.07956,
   https://arxiv.org/abs/2401.07956, DOI: https://doi.org/10.1007/s40993-024-00566-x. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07956.Defs

import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
import PaperLib.NumberTheory.QSeries.RamanujanTheta
import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Jacobi Triple Product Expansions, 10-Dissections, and Fundamental $U_k$-Relations

Formalizes Section 3 (equations (3.4)–(3.6), Lemma 3.1, Remark 3.2, Hirschhorn (41.2.1)–(41.2.2),
and Lemma 3.3) and Section 4 Corollary 4.1 of Taylor Daniels, *Vanishing coefficients in two
$q$-series related to Legendre-signed partitions* (`arXiv:2401.07956`). All results in this
module are proved under standard Lean axioms.

## Main declarations

* Formal Jacobi Triple Product expansions for `qPochSeries`, `uSeries`, `uDagSeries`, and
  `USeries`: `coeff_qPochSeries_jtp_sub`, `coeff_qPochSeries_jtp_add`, `coeff_uSeries`,
  `coeff_uDagSeries`, `coeff_USeries`.
* Lemma 3.1 (`lem:uiDissections`) and Remark 3.2: `u1_mul_u3Dag`, `u1_mul_u3Dag_expanded`,
  `u1Dag_mul_u3`, `u1Dag_mul_u3_expanded`, `u2_mul_u4Dag`, `u2Dag_mul_u4`,
  `type10Comp_u1_mul_u3Dag_odd`.
* Hirschhorn (41.2.1)–(41.2.2), Lemma 3.3 (`lem:Udiff`), and Corollary 4.1 (`cor:Adiff0`):
  `seriesX_mul_phi5_sq`, `seriesY_mul_phi5_sq`, `seriesX_mul_phi10_eq`, `seriesY_mul_phi10_eq`,
  `U1_mul_phiFactor_mul_rogersR10`, `U3_mul_phiFactor_mul_rogersR10Inv`, `U_fundamental_relation`.
-/

public section

namespace Papers.arxiv_2401_07956

open scoped PowerSeries PowerSeries.WithPiTopology

/-! ### Formal Jacobi Triple Product expansions and `finsum` lattice engine -/

private lemma nat_mul_succ_div_two (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

private lemma nat_mul_pred_div_two (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  cases n with
  | zero => rfl
  | succ k =>
    simpa [Nat.add_sub_cancel, Nat.mul_comm] using nat_mul_succ_div_two k

private lemma quad_nonneg {a : ℕ} {b : ℤ} (hb : |b| ≤ a) (m : ℤ) :
    0 ≤ (a : ℤ) * m ^ 2 + b * m := by
  have hbm : -((a : ℤ) * |m|) ≤ b * m := by
    have := neg_le_of_abs_le (abs_mul b m ▸ mul_le_mul_of_nonneg_right hb (abs_nonneg m))
    linarith
  have hsq : |m| ≤ m ^ 2 := by
    rcases le_or_gt 0 m with hm | hm
    · rw [abs_of_nonneg hm]; nlinarith
    · rw [abs_of_neg hm]; nlinarith
  nlinarith

private lemma abs_le_of_quad_eq {a : ℕ} {b : ℤ} (hb : |b| < a) {n : ℕ} {m : ℤ}
    (hm : (a : ℤ) * m ^ 2 + b * m = n) : |m| ≤ n := by
  have hbm : -(((a : ℤ) - 1) * |m|) ≤ b * m := by
    have hab : |b| ≤ (a : ℤ) - 1 := by omega
    have := neg_le_of_abs_le (abs_mul b m ▸ mul_le_mul_of_nonneg_right hab (abs_nonneg m))
    linarith
  have hsq : |m| ≤ m ^ 2 := by
    rcases le_or_gt 0 m with h | h
    · rw [abs_of_nonneg h]; nlinarith
    · rw [abs_of_neg h]; nlinarith
  nlinarith

private lemma abs_le_of_quad_le {a : ℕ} (ha : 0 < a) {b : ℤ} (hb : |b| ≤ a) {n : ℕ} {m : ℤ}
    (hm : (a : ℤ) * m ^ 2 + b * m ≤ n) : |m| ≤ (n : ℤ) + 1 := by
  have hbm : -((a : ℤ) * |m|) ≤ b * m := by
    have := neg_le_of_abs_le (abs_mul b m ▸ mul_le_mul_of_nonneg_right hb (abs_nonneg m))
    linarith
  rcases le_or_gt |m| 1 with h1 | hgt
  · omega
  · have hm2 : m ^ 2 = |m| ^ 2 := (sq_abs m).symm
    have hha : (1 : ℤ) ≤ a := by omega
    have hsq : (a : ℤ) * |m| + |m| ≤ (a : ℤ) * |m| ^ 2 := by
      have h1 : 2 * |m| ≤ |m| ^ 2 := by nlinarith
      nlinarith
    rw [hm2] at hm
    linarith

private lemma neg_one_pow_natAbs_eq_C (m : ℤ) :
    (-1 : ℤ⟦X⟧) ^ m.natAbs = PowerSeries.C (m.negOnePow : ℤ) := by
  have h : (m.negOnePow : ℤ) = (-1 : ℤ) ^ m.natAbs := by
    rw [Int.negOnePow_def]
    cases m with
    | ofNat k => simp
    | negSucc k => simp
  rw [h, map_pow, map_neg, map_one]

private lemma negOnePow_val_mul_self (m : ℤ) : (m.negOnePow : ℤ) * (m.negOnePow : ℤ) = 1 := by
  rw [← Units.val_mul, ← Int.negOnePow_add, ← two_mul, Int.negOnePow_two_mul, Units.val_one]

private lemma jacobiTerm_X_pow_sub {a b : ℕ} (hb : b < a) (m : ℤ) :
    QAnalogue.jacobiTerm (-((PowerSeries.X : ℤ⟦X⟧) ^ (a + b)))
      (-((PowerSeries.X : ℤ⟦X⟧) ^ (a - b))) m =
      PowerSeries.C (m.negOnePow : ℤ) *
        (PowerSeries.X : ℤ⟦X⟧) ^ ((a : ℤ) * m ^ 2 + (b : ℤ) * m).toNat := by
  rw [QAnalogue.jacobiTerm_neg_neg, neg_one_pow_natAbs_eq_C]
  congr 1
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hb.le
  rw [Nat.add_sub_cancel_left]
  cases m with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast, QAnalogue.jacobiTerm_natCast, ← pow_mul, ← pow_add]
    congr 1
    have h1 := nat_mul_succ_div_two k
    have h2 := nat_mul_pred_div_two k
    have hnat : ((b + d : ℕ) : ℤ) * (k : ℤ) ^ 2 + (b : ℤ) * k =
        (((b + d) * (k * k) + b * k : ℕ) : ℤ) := by push_cast; ring
    rw [hnat, Int.toNat_natCast]
    rcases k with _ | k'
    · simp
    · rw [Nat.add_sub_cancel] at h2 ⊢
      have hmul : 2 * ((b + d + b) * ((k' + 1) * (k' + 2) / 2) + d * ((k' + 1) * k' / 2)) =
          2 * ((b + d) * ((k' + 1) * (k' + 1)) + b * (k' + 1)) := by
        rw [Nat.mul_add, mul_left_comm 2 (b + d + b), mul_left_comm 2 d, h1, h2]
        ring
      exact Nat.eq_of_mul_eq_mul_left (by decide) hmul
  | negSucc k =>
    simp only [QAnalogue.jacobiTerm_negSucc, ← pow_mul, ← pow_add]
    congr 1
    have h1 := nat_mul_succ_div_two k
    have h2 := nat_mul_succ_div_two (k + 1)
    have hle : b * (k + 1) ≤ (b + d) * ((k + 1) * (k + 1)) :=
      Nat.mul_le_mul (Nat.le_add_right b d) (Nat.le_mul_self (k + 1))
    have hnat : ((b + d : ℕ) : ℤ) * (Int.negSucc k) ^ 2 + (b : ℤ) * Int.negSucc k =
        (((b + d) * ((k + 1) * (k + 1)) - b * (k + 1) : ℕ) : ℤ) := by
      rw [Nat.cast_sub hle, Int.negSucc_eq]; push_cast; ring
    rw [hnat, Int.toNat_natCast]
    have hmul : 2 * ((b + d + b) * (k * (k + 1) / 2) + d * ((k + 1) * (k + 2) / 2)) +
        2 * (b * (k + 1)) = 2 * ((b + d) * ((k + 1) * (k + 1))) := by
      rw [Nat.mul_add, mul_left_comm 2 (b + d + b), mul_left_comm 2 d, h1, h2]
      ring
    omega

private lemma jacobiTerm_X_pow_add {a b : ℕ} (hb : b < a) (m : ℤ) :
    QAnalogue.jacobiTerm ((PowerSeries.X : ℤ⟦X⟧) ^ (a + b))
      ((PowerSeries.X : ℤ⟦X⟧) ^ (a - b)) m =
      (PowerSeries.X : ℤ⟦X⟧) ^ ((a : ℤ) * m ^ 2 + (b : ℤ) * m).toNat := by
  have h := jacobiTerm_X_pow_sub hb m
  rw [QAnalogue.jacobiTerm_neg_neg, neg_one_pow_natAbs_eq_C] at h
  have hu : IsUnit (PowerSeries.C (m.negOnePow : ℤ) : ℤ⟦X⟧) := by
    refine IsUnit.of_mul_eq_one (PowerSeries.C (m.negOnePow : ℤ)) ?_
    rw [← map_mul, negOnePow_val_mul_self, map_one]
  exact hu.mul_left_cancel h

/-- Formal Jacobi Triple Product (alternating sign): coefficient of `X^n` in
`(X^{a-b}, X^{a+b}, X^{2a}; X^{2a})_∞`. -/
theorem coeff_qPochSeries_jtp_sub {a b : ℕ} (hb : b < a) (n : ℕ) :
    PowerSeries.coeff n
      (qPochSeries 1 (a - b) (2 * a) * qPochSeries 1 (a + b) (2 * a) * phiSeries (2 * a)) =
      ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
        if (a : ℤ) * m ^ 2 + (b : ℤ) * m = n then (m.negOnePow : ℤ) else 0 := by
  have h2a : 2 * a ≠ 0 := by omega
  have haX : PowerSeries.constantCoeff (-((PowerSeries.X : ℤ⟦X⟧) ^ (a + b))) = 0 := by
    rw [map_neg, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), neg_zero]
  have hbX : PowerSeries.constantCoeff (-((PowerSeries.X : ℤ⟦X⟧) ^ (a - b))) = 0 := by
    rw [map_neg, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), neg_zero]
  have hab : (-((PowerSeries.X : ℤ⟦X⟧) ^ (a + b))) * (-((PowerSeries.X : ℤ⟦X⟧) ^ (a - b))) =
      (PowerSeries.X : ℤ⟦X⟧) ^ (2 * a) := by
    rw [neg_mul_neg, ← pow_add]; congr 1; omega
  have hjtp := PowerSeries.jacobi_triple_product (R := ℤ) haX hbX
  rw [hab] at hjtp
  have hP0 : (∏' k : ℕ, ((1 : ℤ⟦X⟧) - ((PowerSeries.X : ℤ⟦X⟧) ^ (2 * a)) ^ (k + 1))) =
      phiSeries (2 * a) := by
    rw [phiSeries_def, qPochSeries_eq_tprod 1 (2 * a) h2a]
    congr 1; funext k; rw [map_one, one_mul, ← pow_mul]; congr 2; ring
  have hP1 : (∏' k : ℕ, ((1 : ℤ⟦X⟧) + (-((PowerSeries.X : ℤ⟦X⟧) ^ (a + b))) *
      ((PowerSeries.X : ℤ⟦X⟧) ^ (2 * a)) ^ k)) = qPochSeries 1 (a + b) (2 * a) := by
    rw [qPochSeries_eq_tprod 1 (a + b) h2a]
    congr 1; funext k
    rw [map_one, one_mul, neg_mul, ← sub_eq_add_neg, ← pow_mul, ← pow_add]
  have hP2 : (∏' k : ℕ, ((1 : ℤ⟦X⟧) + (-((PowerSeries.X : ℤ⟦X⟧) ^ (a - b))) *
      ((PowerSeries.X : ℤ⟦X⟧) ^ (2 * a)) ^ k)) = qPochSeries 1 (a - b) (2 * a) := by
    rw [qPochSeries_eq_tprod 1 (a - b) h2a]
    congr 1; funext k
    rw [map_one, one_mul, neg_mul, ← sub_eq_add_neg, ← pow_mul, ← pow_add]
  rw [hP0, hP1, hP2] at hjtp
  have hprod : qPochSeries 1 (a - b) (2 * a) * qPochSeries 1 (a + b) (2 * a) * phiSeries (2 * a) =
      ∑' k : ℤ, QAnalogue.jacobiTerm (-((PowerSeries.X : ℤ⟦X⟧) ^ (a + b)))
        (-((PowerSeries.X : ℤ⟦X⟧) ^ (a - b))) k := by
    rw [← hjtp]; ring
  rw [hprod, PowerSeries.coeff_tsum_jacobiTerm haX hbX, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [jacobiTerm_X_pow_sub hb m, PowerSeries.coeff_C_mul_X_pow]
  have hnn : 0 ≤ (a : ℤ) * m ^ 2 + (b : ℤ) * m :=
    quad_nonneg (by rw [abs_of_nonneg (Nat.cast_nonneg b)]; exact_mod_cast hb.le) m
  have hiff : n = ((a : ℤ) * m ^ 2 + (b : ℤ) * m).toNat ↔
      (a : ℤ) * m ^ 2 + (b : ℤ) * m = n := by omega
  simp [hiff]

/-- Formal Jacobi Triple Product (positive sign): coefficient of `X^n` in
`(-X^{a-b}, -X^{a+b}, X^{2a}; X^{2a})_∞`. -/
theorem coeff_qPochSeries_jtp_add {a b : ℕ} (hb : b < a) (n : ℕ) :
    PowerSeries.coeff n
      (qPochSeries (-1) (a - b) (2 * a) * qPochSeries (-1) (a + b) (2 * a) * phiSeries (2 * a)) =
      ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
        if (a : ℤ) * m ^ 2 + (b : ℤ) * m = n then (1 : ℤ) else 0 := by
  have h2a : 2 * a ≠ 0 := by omega
  have haX : PowerSeries.constantCoeff ((PowerSeries.X : ℤ⟦X⟧) ^ (a + b)) = 0 := by
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]
  have hbX : PowerSeries.constantCoeff ((PowerSeries.X : ℤ⟦X⟧) ^ (a - b)) = 0 := by
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]
  have hab : ((PowerSeries.X : ℤ⟦X⟧) ^ (a + b)) * ((PowerSeries.X : ℤ⟦X⟧) ^ (a - b)) =
      (PowerSeries.X : ℤ⟦X⟧) ^ (2 * a) := by
    rw [← pow_add]; congr 1; omega
  have hjtp := PowerSeries.jacobi_triple_product (R := ℤ) haX hbX
  rw [hab] at hjtp
  have hP0 : (∏' k : ℕ, ((1 : ℤ⟦X⟧) - ((PowerSeries.X : ℤ⟦X⟧) ^ (2 * a)) ^ (k + 1))) =
      phiSeries (2 * a) := by
    rw [phiSeries_def, qPochSeries_eq_tprod 1 (2 * a) h2a]
    congr 1; funext k; rw [map_one, one_mul, ← pow_mul]; congr 2; ring
  have hP1 : (∏' k : ℕ, ((1 : ℤ⟦X⟧) + ((PowerSeries.X : ℤ⟦X⟧) ^ (a + b)) *
      ((PowerSeries.X : ℤ⟦X⟧) ^ (2 * a)) ^ k)) = qPochSeries (-1) (a + b) (2 * a) := by
    rw [qPochSeries_eq_tprod (-1) (a + b) h2a]
    congr 1; funext k
    rw [map_neg, map_one, neg_mul, one_mul, sub_neg_eq_add, ← pow_mul, ← pow_add]
  have hP2 : (∏' k : ℕ, ((1 : ℤ⟦X⟧) + ((PowerSeries.X : ℤ⟦X⟧) ^ (a - b)) *
      ((PowerSeries.X : ℤ⟦X⟧) ^ (2 * a)) ^ k)) = qPochSeries (-1) (a - b) (2 * a) := by
    rw [qPochSeries_eq_tprod (-1) (a - b) h2a]
    congr 1; funext k
    rw [map_neg, map_one, neg_mul, one_mul, sub_neg_eq_add, ← pow_mul, ← pow_add]
  rw [hP0, hP1, hP2] at hjtp
  have hprod :
      qPochSeries (-1) (a - b) (2 * a) * qPochSeries (-1) (a + b) (2 * a) * phiSeries (2 * a) =
      ∑' k : ℤ, QAnalogue.jacobiTerm ((PowerSeries.X : ℤ⟦X⟧) ^ (a + b))
        ((PowerSeries.X : ℤ⟦X⟧) ^ (a - b)) k := by
    rw [← hjtp]; ring
  rw [hprod, PowerSeries.coeff_tsum_jacobiTerm haX hbX, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [jacobiTerm_X_pow_add hb m, PowerSeries.coeff_X_pow]
  have hnn : 0 ≤ (a : ℤ) * m ^ 2 + (b : ℤ) * m :=
    quad_nonneg (by rw [abs_of_nonneg (Nat.cast_nonneg b)]; exact_mod_cast hb.le) m
  have hiff : n = ((a : ℤ) * m ^ 2 + (b : ℤ) * m).toNat ↔
      (a : ℤ) * m ^ 2 + (b : ℤ) * m = n := by omega
  simp [hiff]

/-- Coefficient formula for `uSeries k` (`k < 5`) from the Jacobi Triple Product. -/
theorem coeff_uSeries {k : ℕ} (hk : k < 5) (n : ℕ) :
    PowerSeries.coeff n (uSeries k) =
      ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
        if 5 * m ^ 2 + (k : ℤ) * m = n then (m.negOnePow : ℤ) else 0 := by
  rw [uSeries_def]
  simpa using coeff_qPochSeries_jtp_sub (a := 5) (b := k) hk n

/-- Coefficient formula for `uDagSeries k` (`k < 5`) from the Jacobi Triple Product. -/
theorem coeff_uDagSeries {k : ℕ} (hk : k < 5) (n : ℕ) :
    PowerSeries.coeff n (uDagSeries k) =
      ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
        if 5 * m ^ 2 + (k : ℤ) * m = n then (1 : ℤ) else 0 := by
  rw [uDagSeries_def]
  simpa using coeff_qPochSeries_jtp_add (a := 5) (b := k) hk n

private lemma USeries_expand_eq {k : ℕ} (hk : k < 5) :
    USeries k =
      qPochSeries 1 (50 - 10 * k) 100 * qPochSeries 1 (50 + 10 * k) 100 * phiSeries 100 := by
  rw [USeries_def, uSeries_def, map_mul, map_mul,
    qPochSeries_expand 1 (5 - k) (d := 10) (m := 10) (by decide) (by decide),
    qPochSeries_expand 1 (5 + k) (d := 10) (m := 10) (by decide) (by decide),
    phiSeries_expand (m := 10) (k := 10) (by decide) (by decide)]
  rw [show 10 * (5 - k) = 50 - 10 * k by omega, show 10 * (5 + k) = 50 + 10 * k by omega]

/-- Coefficient formula for `USeries k` (`k < 5`) from the Jacobi Triple Product. -/
theorem coeff_USeries {k : ℕ} (hk : k < 5) (n : ℕ) :
    PowerSeries.coeff n (USeries k) =
      ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
        if 50 * m ^ 2 + 10 * (k : ℤ) * m = n then (m.negOnePow : ℤ) else 0 := by
  rw [USeries_expand_eq hk]
  have h := coeff_qPochSeries_jtp_sub (a := 50) (b := 10 * k) (by omega) n
  simpa [Nat.cast_mul, mul_assoc] using h

/-! ### `finsum` lattice reindexing engine -/

private lemma finsum_jtp_sub {a b : ℕ} (hb : b < a) (n : ℕ) :
    PowerSeries.coeff n
      (qPochSeries 1 (a - b) (2 * a) * qPochSeries 1 (a + b) (2 * a) * phiSeries (2 * a)) =
      ∑ᶠ m : ℤ, if (a : ℤ) * m ^ 2 + (b : ℤ) * m = n then (m.negOnePow : ℤ) else 0 := by
  rw [coeff_qPochSeries_jtp_sub hb n]
  exact (Int.finsum_eq_sum_Icc_symm fun m hm ↦
    ite_eq_right_iff.mpr fun h ↦
      absurd (abs_le_of_quad_eq (by rw [abs_of_nonneg (Nat.cast_nonneg b)]; exact_mod_cast hb) h)
        (not_le.mpr hm)).symm

private lemma finsum_jtp_add {a b : ℕ} (hb : b < a) (n : ℕ) :
    PowerSeries.coeff n
      (qPochSeries (-1) (a - b) (2 * a) * qPochSeries (-1) (a + b) (2 * a) * phiSeries (2 * a)) =
      ∑ᶠ m : ℤ, if (a : ℤ) * m ^ 2 + (b : ℤ) * m = n then (1 : ℤ) else 0 := by
  rw [coeff_qPochSeries_jtp_add hb n]
  exact (Int.finsum_eq_sum_Icc_symm fun m hm ↦
    ite_eq_right_iff.mpr fun h ↦
      absurd (abs_le_of_quad_eq (by rw [abs_of_nonneg (Nat.cast_nonneg b)]; exact_mod_cast hb) h)
        (not_le.mpr hm)).symm

private lemma finsum_uSeries {k : ℕ} (hk : k < 5) (n : ℕ) :
    PowerSeries.coeff n (uSeries k) =
      ∑ᶠ m : ℤ, if 5 * m ^ 2 + (k : ℤ) * m = n then (m.negOnePow : ℤ) else 0 := by
  rw [uSeries_def]; simpa using finsum_jtp_sub (a := 5) (b := k) hk n

private lemma finsum_uDagSeries {k : ℕ} (hk : k < 5) (n : ℕ) :
    PowerSeries.coeff n (uDagSeries k) =
      ∑ᶠ m : ℤ, if 5 * m ^ 2 + (k : ℤ) * m = n then (1 : ℤ) else 0 := by
  rw [uDagSeries_def]; simpa using finsum_jtp_add (a := 5) (b := k) hk n

private lemma finsum_USeries {k : ℕ} (hk : k < 5) (n : ℕ) :
    PowerSeries.coeff n (USeries k) =
      ∑ᶠ m : ℤ, if 50 * m ^ 2 + 10 * (k : ℤ) * m = n then (m.negOnePow : ℤ) else 0 := by
  rw [coeff_USeries hk n]
  exact (Int.finsum_eq_sum_Icc_symm fun m hm ↦
    ite_eq_right_iff.mpr fun h ↦ by
      have h' : (50 : ℤ) * m ^ 2 + (10 * (k : ℤ)) * m = n := by linarith
      have hab : |10 * (k : ℤ)| < (50 : ℕ) := by
        rw [abs_of_nonneg (by positivity)]; omega
      exact absurd (abs_le_of_quad_eq hab h') (not_le.mpr hm)).symm

private lemma coeff_two_expand_ramanujanPsi {a : ℕ} (ha : 0 < a) (n : ℕ) :
    PowerSeries.coeff n
      (2 * (qPochSeries (-1) (2 * a) (2 * a) * phiSeries (4 * a))) =
      ∑ᶠ m : ℤ, if (a : ℤ) * m ^ 2 + (a : ℤ) * m = n then (1 : ℤ) else 0 := by
  have h2a : 2 * a ≠ 0 := by omega
  have hpsi : qPochSeries (-1) (2 * a) (2 * a) * phiSeries (4 * a) =
      PowerSeries.expand (2 * a) h2a (PowerSeries.ramanujanPsi ℤ) := by
    rw [PowerSeries.ramanujanPsi_eq_tprod_neg_mul_expand_two ℤ, map_mul]
    congr 1
    · have h1 : (∏' k : ℕ, ((1 : ℤ⟦X⟧) + (PowerSeries.X : ℤ⟦X⟧) ^ (k + 1))) =
          qPochSeries (-1) 1 1 := by
        rw [qPochSeries_eq_tprod (-1) 1 one_ne_zero]
        congr 1; funext k
        rw [map_neg, map_one, neg_mul, one_mul, sub_neg_eq_add, one_mul, add_comm k 1]
      rw [h1, qPochSeries_expand (-1) 1 one_ne_zero h2a, mul_one]
    · rw [← PowerSeries.expand_mul (p := 2 * a) (hp := h2a) (q := 2) (hq := NeZero.ne 2),
        show 4 * a = 2 * a * 2 by omega, phiSeries_eq_expand (Nat.mul_ne_zero h2a (NeZero.ne 2))]
  rw [hpsi, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_expand]
  let e : Bool × ℕ ≃ ℤ :=
    { toFun := fun p ↦ if p.1 then Int.negSucc p.2 else (p.2 : ℤ)
      invFun := fun m ↦ match m with
        | Int.ofNat k => (false, k)
        | Int.negSucc k => (true, k)
      left_inv := fun ⟨b, k⟩ ↦ by cases b <;> rfl
      right_inv := fun m ↦ by cases m <;> rfl }
  rw [← finsum_comp_equiv e]
  have hsupp : Function.HasFiniteSupport
      (fun p : Bool × ℕ ↦ if (a : ℤ) * e p ^ 2 + (a : ℤ) * e p = n then (1 : ℤ) else 0) := by
    refine ((Finset.univ ×ˢ Finset.range (n + 2)).finite_toSet).subset fun ⟨b, k⟩ hp ↦ ?_
    rw [Function.mem_support] at hp
    have hq : (a : ℤ) * e (b, k) ^ 2 + (a : ℤ) * e (b, k) = n := by
      by_contra hne; exact hp (ite_eq_right_iff.mpr fun h ↦ absurd h hne)
    have hab := abs_le_of_quad_le ha (by rw [abs_of_nonneg (Nat.cast_nonneg a)]) hq.le
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
    refine ⟨Finset.mem_univ _, ?_⟩
    cases b <;> simp only [e, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte] at hab
    · have : (k : ℤ) ≤ n + 1 := by simpa using hab
      omega
    · rw [Int.negSucc_eq] at hab
      have : (k : ℤ) + 1 ≤ n + 1 := by rw [abs_neg, abs_of_nonneg (by positivity)] at hab; exact hab
      omega
  rw [finsum_curry _ hsupp, finsum_eq_sum_of_fintype, Fintype.sum_bool]
  have hbranch : ∀ (b : Bool),
      (∑ᶠ k : ℕ, if (a : ℤ) * e (b, k) ^ 2 + (a : ℤ) * e (b, k) = n then (1 : ℤ) else 0) =
      ∑ᶠ k : ℕ, if (2 * a) * (k * (k + 1) / 2) = n then (1 : ℤ) else 0 := fun b ↦ by
    refine finsum_congr fun k ↦ ?_
    have htri := nat_mul_succ_div_two k
    have heq : (a : ℤ) * e (b, k) ^ 2 + (a : ℤ) * e (b, k) =
        (((2 * a) * (k * (k + 1) / 2) : ℕ) : ℤ) := by
      have hmul : (2 * a) * (k * (k + 1) / 2) = a * (k * (k + 1)) := by
        calc (2 * a) * (k * (k + 1) / 2) = a * (2 * (k * (k + 1) / 2)) := by ring
          _ = a * (k * (k + 1)) := by rw [htri]
      rw [hmul]
      cases b <;> simp only [e, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte, Int.negSucc_eq]
      · push_cast; ring
      · push_cast; ring
    have hiff : (a : ℤ) * e (b, k) ^ 2 + (a : ℤ) * e (b, k) = n ↔
        (2 * a) * (k * (k + 1) / 2) = n := by
      rw [heq, Nat.cast_inj]
    simp only [hiff]
  rw [hbranch true, hbranch false, ← two_mul]
  congr 1
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    rw [Nat.mul_div_cancel_left q (by omega : 0 < 2 * a)]
    by_cases hex : ∃ k : ℕ, k * (k + 1) / 2 = q
    · obtain ⟨k, hk⟩ := hex
      rw [← hk, PowerSeries.coeff_ramanujanPsi_tri, eq_comm]
      have hs := finsum_eq_single
        (fun j : ℕ ↦ if (2 * a) * (j * (j + 1) / 2) = (2 * a) * (k * (k + 1) / 2)
          then (1 : ℤ) else 0)
        k fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ by
          have hj' : j * (j + 1) / 2 = k * (k + 1) / 2 := Nat.eq_of_mul_eq_mul_left (by omega) h
          have hj2 : j * (j + 1) = k * (k + 1) := by
            have h1 := nat_mul_succ_div_two j; have h2 := nat_mul_succ_div_two k; omega
          exact absurd (by nlinarith : j = k) hj
      simpa using hs
    · push Not at hex
      rw [PowerSeries.coeff_ramanujanPsi_eq_zero ℤ hex, eq_comm]
      exact finsum_eq_zero_of_forall_eq_zero fun j ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (Nat.eq_of_mul_eq_mul_left (by omega) h) (hex j)
  · rw [eq_comm]
    exact finsum_eq_zero_of_forall_eq_zero fun j ↦ ite_eq_right_iff.mpr fun h ↦
      absurd ⟨j * (j + 1) / 2, h.symm⟩ hdvd

private lemma coeff_mul_eq_finsum_prod {A B : ℤ⟦X⟧} {a₁ a₂ : ℕ} {b₁ b₂ : ℤ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : |b₁| ≤ a₁) (hb₂ : |b₂| ≤ a₂)
    {s₁ s₂ : ℤ → ℤ}
    (hA : ∀ n : ℕ, PowerSeries.coeff n A =
      ∑ᶠ m : ℤ, if (a₁ : ℤ) * m ^ 2 + b₁ * m = n then s₁ m else 0)
    (hB : ∀ n : ℕ, PowerSeries.coeff n B =
      ∑ᶠ k : ℤ, if (a₂ : ℤ) * k ^ 2 + b₂ * k = n then s₂ k else 0)
    (n : ℕ) :
    PowerSeries.coeff n (A * B) =
      ∑ᶠ x : ℤ × ℤ,
        if ((a₁ : ℤ) * x.1 ^ 2 + b₁ * x.1) + ((a₂ : ℤ) * x.2 ^ 2 + b₂ * x.2) = n
        then s₁ x.1 * s₂ x.2 else 0 := by
  set I := Finset.Icc (-((n : ℤ) + 1)) ((n : ℤ) + 1)
  have hA' : ∀ j ≤ n, PowerSeries.coeff j A =
      ∑ m ∈ I, if (a₁ : ℤ) * m ^ 2 + b₁ * m = j then s₁ m else 0 := fun j hj ↦ by
    rw [hA j]
    exact Int.finsum_eq_sum_Icc_symm fun m hm ↦ ite_eq_right_iff.mpr fun h ↦
      absurd (abs_le_of_quad_le ha₁ hb₁ (by omega : (a₁ : ℤ) * m ^ 2 + b₁ * m ≤ n)) (not_le.mpr hm)
  have hB' : ∀ j ≤ n, PowerSeries.coeff j B =
      ∑ k ∈ I, if (a₂ : ℤ) * k ^ 2 + b₂ * k = j then s₂ k else 0 := fun j hj ↦ by
    rw [hB j]
    exact Int.finsum_eq_sum_Icc_symm fun k hk ↦ ite_eq_right_iff.mpr fun h ↦
      absurd (abs_le_of_quad_le ha₂ hb₂ (by omega : (a₂ : ℤ) * k ^ 2 + b₂ * k ≤ n)) (not_le.mpr hk)
  have hsupp : Function.support
      (fun x : ℤ × ℤ ↦
        if ((a₁ : ℤ) * x.1 ^ 2 + b₁ * x.1) + ((a₂ : ℤ) * x.2 ^ 2 + b₂ * x.2) = n
        then s₁ x.1 * s₂ x.2 else 0) ⊆ (I ×ˢ I : Finset (ℤ × ℤ)) := by
    intro ⟨m, k⟩ hx
    rw [Function.mem_support] at hx
    have hq : ((a₁ : ℤ) * m ^ 2 + b₁ * m) + ((a₂ : ℤ) * k ^ 2 + b₂ * k) = n := by
      by_contra hne; exact hx (ite_eq_right_iff.mpr fun h ↦ absurd h hne)
    have h1 := quad_nonneg hb₁ m
    have h2 := quad_nonneg hb₂ k
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨abs_le.mp (abs_le_of_quad_le ha₁ hb₁ (by linarith)),
      abs_le.mp (abs_le_of_quad_le ha₂ hb₂ (by linarith))⟩
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_product, PowerSeries.coeff_mul]
  calc ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 B
      = ∑ p ∈ Finset.antidiagonal n,
          (∑ m ∈ I, if (a₁ : ℤ) * m ^ 2 + b₁ * m = p.1 then s₁ m else 0) *
          (∑ k ∈ I, if (a₂ : ℤ) * k ^ 2 + b₂ * k = p.2 then s₂ k else 0) :=
        Finset.sum_congr rfl fun p hp ↦ by
          have hp' := Finset.mem_antidiagonal.mp hp
          rw [hA' p.1 (by omega), hB' p.2 (by omega)]
    _ = ∑ p ∈ Finset.antidiagonal n, ∑ m ∈ I, ∑ k ∈ I,
          (if (a₁ : ℤ) * m ^ 2 + b₁ * m = p.1 then s₁ m else 0) *
          (if (a₂ : ℤ) * k ^ 2 + b₂ * k = p.2 then s₂ k else 0) :=
        Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    _ = ∑ m ∈ I, ∑ k ∈ I, ∑ p ∈ Finset.antidiagonal n,
          (if (a₁ : ℤ) * m ^ 2 + b₁ * m = p.1 then s₁ m else 0) *
          (if (a₂ : ℤ) * k ^ 2 + b₂ * k = p.2 then s₂ k else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ m ∈ I, ∑ k ∈ I,
          if ((a₁ : ℤ) * m ^ 2 + b₁ * m) + ((a₂ : ℤ) * k ^ 2 + b₂ * k) = n
          then s₁ m * s₂ k else 0 := by
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        have h1 := quad_nonneg hb₁ m
        have h2 := quad_nonneg hb₂ k
        split_ifs with heq
        · set q₁ := ((a₁ : ℤ) * m ^ 2 + b₁ * m).toNat
          set q₂ := ((a₂ : ℤ) * k ^ 2 + b₂ * k).toNat
          have hmem : (q₁, q₂) ∈ Finset.antidiagonal n := by
            rw [Finset.mem_antidiagonal]; omega
          rw [Finset.sum_eq_single (q₁, q₂)]
          · simp [show (a₁ : ℤ) * m ^ 2 + b₁ * m = q₁ by omega,
              show (a₂ : ℤ) * k ^ 2 + b₂ * k = q₂ by omega]
          · intro p _ hne
            split_ifs with h1' h2'
            · exact absurd (Prod.ext (by omega) (by omega)) hne
            all_goals simp
          · intro hnot; exact absurd hmem hnot
        · refine Finset.sum_eq_zero fun p hp ↦ ?_
          have hp' := Finset.mem_antidiagonal.mp hp
          split_ifs with h1' h2'
          · exact absurd (by omega) heq
          all_goals simp

private lemma coeff_shift_mul_eq_finsum_prod {A B : ℤ⟦X⟧} {a₁ a₂ : ℕ} {b₁ b₂ : ℤ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : |b₁| ≤ a₁) (hb₂ : |b₂| ≤ a₂)
    {s₁ s₂ : ℤ → ℤ}
    (hA : ∀ n : ℕ, PowerSeries.coeff n A =
      ∑ᶠ m : ℤ, if (a₁ : ℤ) * m ^ 2 + b₁ * m = n then s₁ m else 0)
    (hB : ∀ n : ℕ, PowerSeries.coeff n B =
      ∑ᶠ k : ℤ, if (a₂ : ℤ) * k ^ 2 + b₂ * k = n then s₂ k else 0)
    (ε : ℤ) (c n : ℕ) :
    PowerSeries.coeff n (PowerSeries.C ε * PowerSeries.X ^ c * (A * B)) =
      ∑ᶠ x : ℤ × ℤ,
        if (c : ℤ) + ((a₁ : ℤ) * x.1 ^ 2 + b₁ * x.1) + ((a₂ : ℤ) * x.2 ^ 2 + b₂ * x.2) = n
        then ε * (s₁ x.1 * s₂ x.2) else 0 := by
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  split_ifs with hcn
  · rw [coeff_mul_eq_finsum_prod ha₁ ha₂ hb₁ hb₂ hA hB (n - c), mul_finsum]
    refine finsum_congr fun x ↦ ?_
    have hiff : ((a₁ : ℤ) * x.1 ^ 2 + b₁ * x.1) + ((a₂ : ℤ) * x.2 ^ 2 + b₂ * x.2) = (n - c : ℕ) ↔
        (c : ℤ) + ((a₁ : ℤ) * x.1 ^ 2 + b₁ * x.1) + ((a₂ : ℤ) * x.2 ^ 2 + b₂ * x.2) = n := by
      omega
    simp [hiff]
  · rw [mul_zero, eq_comm]
    refine finsum_eq_zero_of_forall_eq_zero fun x ↦ ite_eq_right_iff.mpr fun h ↦ ?_
    have h1 := quad_nonneg hb₁ x.1
    have h2 := quad_nonneg hb₂ x.2
    omega

private lemma finsum_prod_reindex {d : ℕ} (e : Fin d × (ℤ × ℤ) ≃ ℤ × ℤ)
    {f : ℤ × ℤ → ℤ} (hf : Function.HasFiniteSupport f) :
    (∑ᶠ x : ℤ × ℤ, f x) = ∑ r : Fin d, ∑ᶠ z : ℤ × ℤ, f (e (r, z)) := by
  rw [← finsum_comp_equiv e]
  have hf' : Function.HasFiniteSupport (fun y : Fin d × (ℤ × ℤ) ↦ f (e y)) := by
    have heq : Function.support (fun y : Fin d × (ℤ × ℤ) ↦ f (e y)) =
        e.symm '' Function.support f := by
      ext y; simp [Function.mem_support]
    change (Function.support (fun y ↦ f (e y))).Finite
    rw [heq]; exact hf.image e.symm
  rw [finsum_curry _ hf', finsum_eq_sum_of_fintype]

private lemma hasFiniteSupport_quad_prod {a₁ a₂ : ℕ} {b₁ b₂ : ℤ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : |b₁| ≤ a₁) (hb₂ : |b₂| ≤ a₂)
    (s : ℤ × ℤ → ℤ) (n : ℕ) :
    Function.HasFiniteSupport (fun x : ℤ × ℤ ↦
      if ((a₁ : ℤ) * x.1 ^ 2 + b₁ * x.1) + ((a₂ : ℤ) * x.2 ^ 2 + b₂ * x.2) = n
      then s x else 0) := by
  set I := Finset.Icc (-((n : ℤ) + 1)) ((n : ℤ) + 1)
  refine (I ×ˢ I).finite_toSet.subset fun ⟨m, k⟩ hx ↦ ?_
  rw [Function.mem_support] at hx
  have hq : ((a₁ : ℤ) * m ^ 2 + b₁ * m) + ((a₂ : ℤ) * k ^ 2 + b₂ * k) = n := by
    by_contra hne; exact hx (ite_eq_right_iff.mpr fun h ↦ absurd h hne)
  have h1 := quad_nonneg hb₁ m
  have h2 := quad_nonneg hb₂ k
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  exact ⟨abs_le.mp (abs_le_of_quad_le ha₁ hb₁ (by linarith)),
    abs_le.mp (abs_le_of_quad_le ha₂ hb₂ (by linarith))⟩

private lemma finsum_quad_prod_vanish_left (a₁ a₂ : ℕ) (b₂ : ℤ)
    (s₂ : ℤ → ℤ) (ε : ℤ) (c n : ℕ) :
    (∑ᶠ z : ℤ × ℤ,
      if (c : ℤ) + ((a₁ : ℤ) * z.1 ^ 2 + (a₁ : ℤ) * z.1) + ((a₂ : ℤ) * z.2 ^ 2 + b₂ * z.2) = n
      then ε * ((z.1.negOnePow : ℤ) * s₂ z.2) else 0) = 0 := by
  set f : ℤ × ℤ → ℤ := fun z ↦
    if (c : ℤ) + ((a₁ : ℤ) * z.1 ^ 2 + (a₁ : ℤ) * z.1) + ((a₂ : ℤ) * z.2 ^ 2 + b₂ * z.2) = n
    then ε * ((z.1.negOnePow : ℤ) * s₂ z.2) else 0
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun z ↦ (-1 - z.1, z.2)
      invFun := fun z ↦ (-1 - z.1, z.2)
      left_inv := fun ⟨m, k⟩ ↦ Prod.ext (by dsimp only; omega) rfl
      right_inv := fun ⟨m, k⟩ ↦ Prod.ext (by dsimp only; omega) rfl }
  have hcomp : (∑ᶠ z : ℤ × ℤ, f z) = -(∑ᶠ z : ℤ × ℤ, f z) := by
    conv_lhs => rw [← finsum_comp_equiv e]
    conv_rhs => rw [← neg_one_mul, mul_finsum]
    refine finsum_congr fun ⟨m, k⟩ ↦ ?_
    simp only [e, Equiv.coe_fn_mk, f]
    have hq : (a₁ : ℤ) * (-1 - m) ^ 2 + (a₁ : ℤ) * (-1 - m) = (a₁ : ℤ) * m ^ 2 + (a₁ : ℤ) * m := by
      ring
    have hs : ((-1 - m).negOnePow : ℤ) = -(m.negOnePow : ℤ) := by
      rw [show (-1 : ℤ) - m = -(m + 1) by omega, Int.negOnePow_neg, Int.negOnePow_succ,
        Units.val_neg]
    have hiff : (c : ℤ) + ((a₁ : ℤ) * (-1 - m) ^ 2 + (a₁ : ℤ) * (-1 - m)) +
        ((a₂ : ℤ) * k ^ 2 + b₂ * k) = n ↔
        (c : ℤ) + ((a₁ : ℤ) * m ^ 2 + (a₁ : ℤ) * m) + ((a₂ : ℤ) * k ^ 2 + b₂ * k) = n := by
      rw [hq]
    simp only [hiff, hs]
    split_ifs <;> ring
  linarith

private lemma finsum_quad_prod_vanish_right (a₁ a₂ : ℕ) (b₁ : ℤ)
    (s₁ : ℤ → ℤ) (ε : ℤ) (c n : ℕ) :
    (∑ᶠ z : ℤ × ℤ,
      if (c : ℤ) + ((a₁ : ℤ) * z.1 ^ 2 + b₁ * z.1) + ((a₂ : ℤ) * z.2 ^ 2 + (a₂ : ℤ) * z.2) = n
      then ε * (s₁ z.1 * (z.2.negOnePow : ℤ)) else 0) = 0 := by
  calc (∑ᶠ z : ℤ × ℤ,
        if (c : ℤ) + ((a₁ : ℤ) * z.1 ^ 2 + b₁ * z.1) + ((a₂ : ℤ) * z.2 ^ 2 + (a₂ : ℤ) * z.2) = n
        then ε * (s₁ z.1 * (z.2.negOnePow : ℤ)) else 0)
      = ∑ᶠ z : ℤ × ℤ,
        if (c : ℤ) + ((a₂ : ℤ) * z.1 ^ 2 + (a₂ : ℤ) * z.1) + ((a₁ : ℤ) * z.2 ^ 2 + b₁ * z.2) = n
        then ε * ((z.1.negOnePow : ℤ) * s₁ z.2) else 0 := by
        rw [← finsum_comp_equiv (Equiv.prodComm ℤ ℤ)]
        refine finsum_congr fun ⟨m, k⟩ ↦ ?_
        simp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
        have hiff : (c : ℤ) + ((a₁ : ℤ) * k ^ 2 + b₁ * k) + ((a₂ : ℤ) * m ^ 2 + (a₂ : ℤ) * m) = n ↔
            (c : ℤ) + ((a₂ : ℤ) * m ^ 2 + (a₂ : ℤ) * m) + ((a₁ : ℤ) * k ^ 2 + b₁ * k) = n := by
          constructor <;> intro h <;> linarith
        simp only [hiff]; split_ifs <;> ring
    _ = 0 := finsum_quad_prod_vanish_left a₂ a₁ b₁ s₁ ε c n

/-! ### Lemma 3.1 (`lem:uiDissections`) and Remark 3.2 -/

private def coset5 (r : Fin 5) : ℤ × ℤ :=
  match r.val with
  | 0 => (0, 0) | 1 => (1, 0) | 2 => (0, -1) | 3 => (0, 1) | _ => (-1, 0)

private def coset5Idx (t : ℤ) : Fin 5 :=
  match t with
  | 0 => ⟨0, by decide⟩ | 2 => ⟨1, by decide⟩ | 4 => ⟨2, by decide⟩
  | 1 => ⟨3, by decide⟩ | _ => ⟨4, by decide⟩

private def latticeEquiv5 : Fin 5 × (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun p :=
    let c := coset5 p.1
    (2 * p.2.1 - p.2.2 + c.1, p.2.1 + 2 * p.2.2 + c.2)
  invFun x :=
    let r := coset5Idx ((2 * x.1 + x.2) % 5)
    let c := coset5 r
    (r, ((2 * (x.1 - c.1) + (x.2 - c.2)) / 5, (-(x.1 - c.1) + 2 * (x.2 - c.2)) / 5))
  left_inv p := by
    rcases p with ⟨⟨r, hr⟩, μ, ν⟩
    have hr5 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases hr5 with rfl | rfl | rfl | rfl | rfl
    · simp only [coset5]; rw [show (2 * (2 * μ - ν + 0) + (μ + 2 * ν + 0)) % 5 = 0 by omega]
      simp only [coset5Idx]; ext <;> dsimp only <;> omega
    · simp only [coset5]; rw [show (2 * (2 * μ - ν + 1) + (μ + 2 * ν + 0)) % 5 = 2 by omega]
      simp only [coset5Idx]; ext <;> dsimp only <;> omega
    · simp only [coset5]; rw [show (2 * (2 * μ - ν + 0) + (μ + 2 * ν + -1)) % 5 = 4 by omega]
      simp only [coset5Idx]; ext <;> dsimp only <;> omega
    · simp only [coset5]; rw [show (2 * (2 * μ - ν + 0) + (μ + 2 * ν + 1)) % 5 = 1 by omega]
      simp only [coset5Idx]; ext <;> dsimp only <;> omega
    · simp only [coset5]; rw [show (2 * (2 * μ - ν + -1) + (μ + 2 * ν + 0)) % 5 = 3 by omega]
      simp only [coset5Idx]; ext <;> dsimp only <;> omega
  right_inv x := by
    rcases x with ⟨m, k⟩
    have hrem : (2 * m + k) % 5 = 0 ∨ (2 * m + k) % 5 = 1 ∨ (2 * m + k) % 5 = 2 ∨
        (2 * m + k) % 5 = 3 ∨ (2 * m + k) % 5 = 4 := by omega
    rcases hrem with h | h | h | h | h <;>
      · dsimp only; rw [h]; simp only [coset5Idx, coset5]; ext <;> dsimp only <;> omega

private noncomputable def P50 (k : ℕ) : ℤ⟦X⟧ :=
  qPochSeries (-1) (25 - k) 50 * qPochSeries (-1) (25 + k) 50 * phiSeries 50

private noncomputable def Q50 (k : ℕ) : ℤ⟦X⟧ :=
  qPochSeries 1 (25 - k) 50 * qPochSeries 1 (25 + k) 50 * phiSeries 50

private noncomputable def P50_25 : ℤ⟦X⟧ := 2 * (qPochSeries (-1) 50 50 * phiSeries 100)

private lemma coeff_P50 {k : ℕ} (hk : k < 25) (n : ℕ) :
    PowerSeries.coeff n (P50 k) =
      ∑ᶠ m : ℤ, if ((25 : ℕ) : ℤ) * m ^ 2 + (k : ℤ) * m = n then (1 : ℤ) else 0 := by
  simpa [P50] using finsum_jtp_add (a := 25) (b := k) hk n

private lemma coeff_Q50 {k : ℕ} (hk : k < 25) (n : ℕ) :
    PowerSeries.coeff n (Q50 k) =
      ∑ᶠ m : ℤ, if ((25 : ℕ) : ℤ) * m ^ 2 + (k : ℤ) * m = n then (m.negOnePow : ℤ) else 0 := by
  simpa [Q50] using finsum_jtp_sub (a := 25) (b := k) hk n

private lemma coeff_P50_25 (n : ℕ) :
    PowerSeries.coeff n P50_25 =
      ∑ᶠ m : ℤ, if ((25 : ℕ) : ℤ) * m ^ 2 + (25 : ℤ) * m = n then (1 : ℤ) else 0 := by
  simpa [P50_25] using coeff_two_expand_ramanujanPsi (a := 25) (by decide) n

private lemma P50_mul_Q50_5 : P50 5 * Q50 5 = USeries 1 * phiFactor := by
  have h20 := qPochSeries_mul_neg 1 20 (d := 50) (by decide)
  have h30 := qPochSeries_mul_neg 1 30 (d := 50) (by decide)
  have hU1 := USeries_expand_eq (k := 1) (by decide)
  norm_num at h20 h30 hU1
  apply mul_right_cancel₀ (isUnit_phiSeries (m := 100) (by decide)).ne_zero
  calc P50 5 * Q50 5 * phiSeries 100
      = (qPochSeries 1 20 50 * qPochSeries (-1) 20 50) *
          (qPochSeries 1 30 50 * qPochSeries (-1) 30 50) *
          phiSeries 100 * phiSeries 50 ^ 2 := by rw [P50, Q50]; ring
    _ = USeries 1 * phiSeries 50 ^ 2 := by rw [h20, h30, hU1]
    _ = USeries 1 * phiFactor * phiSeries 100 := by rw [mul_assoc, phiFactor_mul_phi100]

private lemma P50_mul_Q50_15 : P50 15 * Q50 15 = USeries 3 * phiFactor := by
  have h10 := qPochSeries_mul_neg 1 10 (d := 50) (by decide)
  have h40 := qPochSeries_mul_neg 1 40 (d := 50) (by decide)
  have hU3 := USeries_expand_eq (k := 3) (by decide)
  norm_num at h10 h40 hU3
  apply mul_right_cancel₀ (isUnit_phiSeries (m := 100) (by decide)).ne_zero
  calc P50 15 * Q50 15 * phiSeries 100
      = (qPochSeries 1 10 50 * qPochSeries (-1) 10 50) *
          (qPochSeries 1 40 50 * qPochSeries (-1) 40 50) *
          phiSeries 100 * phiSeries 50 ^ 2 := by rw [P50, Q50]; ring
    _ = USeries 3 * phiSeries 50 ^ 2 := by rw [h10, h40, hU3]
    _ = USeries 3 * phiFactor * phiSeries 100 := by rw [mul_assoc, phiFactor_mul_phi100]

private lemma P50_5_mul_Q50_15 : P50 5 * Q50 15 = USeries 1 * rogersR10 * phiFactor := by
  have hd : qPochSeries 1 20 50 * qPochSeries 1 30 50 ≠ 0 :=
    ((isUnit_qPochSeries 1 (by decide) (by decide)).mul
      (isUnit_qPochSeries 1 (by decide) (by decide))).ne_zero
  have hR : rogersR10 * (qPochSeries 1 20 50 * qPochSeries 1 30 50) =
      qPochSeries 1 10 50 * qPochSeries 1 40 50 := by
    have h := congrArg (PowerSeries.expand 10 (by decide)) rogersR_mul_denom
    simpa only [map_mul, ← rogersR10_def,
      qPochSeries_expand 1 1 (d := 5) (m := 10) (by decide) (by decide),
      qPochSeries_expand 1 2 (d := 5) (m := 10) (by decide) (by decide),
      qPochSeries_expand 1 3 (d := 5) (m := 10) (by decide) (by decide),
      qPochSeries_expand 1 4 (d := 5) (m := 10) (by decide) (by decide)] using h
  apply mul_right_cancel₀ hd
  calc P50 5 * Q50 15 * (qPochSeries 1 20 50 * qPochSeries 1 30 50)
      = (P50 5 * Q50 5) * (qPochSeries 1 10 50 * qPochSeries 1 40 50) := by
          rw [P50, Q50, Q50]; ring
    _ = USeries 1 * phiFactor * (rogersR10 * (qPochSeries 1 20 50 * qPochSeries 1 30 50)) := by
          rw [P50_mul_Q50_5, hR]
    _ = USeries 1 * rogersR10 * phiFactor * (qPochSeries 1 20 50 * qPochSeries 1 30 50) := by ring

private lemma P50_15_mul_Q50_5 : P50 15 * Q50 5 = USeries 3 * rogersR10Inv * phiFactor := by
  have hd : qPochSeries 1 10 50 * qPochSeries 1 40 50 ≠ 0 :=
    ((isUnit_qPochSeries 1 (by decide) (by decide)).mul
      (isUnit_qPochSeries 1 (by decide) (by decide))).ne_zero
  have hR : rogersR10Inv * (qPochSeries 1 10 50 * qPochSeries 1 40 50) =
      qPochSeries 1 20 50 * qPochSeries 1 30 50 := by
    have h := congrArg (PowerSeries.expand 10 (by decide)) rogersRInv_mul_denom
    simpa only [map_mul, ← rogersR10Inv_def,
      qPochSeries_expand 1 1 (d := 5) (m := 10) (by decide) (by decide),
      qPochSeries_expand 1 2 (d := 5) (m := 10) (by decide) (by decide),
      qPochSeries_expand 1 3 (d := 5) (m := 10) (by decide) (by decide),
      qPochSeries_expand 1 4 (d := 5) (m := 10) (by decide) (by decide)] using h
  apply mul_right_cancel₀ hd
  calc P50 15 * Q50 5 * (qPochSeries 1 10 50 * qPochSeries 1 40 50)
      = (P50 15 * Q50 15) * (qPochSeries 1 20 50 * qPochSeries 1 30 50) := by
          rw [P50, Q50, Q50]; ring
    _ = USeries 3 * phiFactor * (rogersR10Inv * (qPochSeries 1 10 50 * qPochSeries 1 40 50)) := by
          rw [P50_mul_Q50_15, hR]
    _ = USeries 3 * rogersR10Inv * phiFactor *
          (qPochSeries 1 10 50 * qPochSeries 1 40 50) := by ring

private lemma P50_25_mul_Q50_5 : P50_25 * Q50 5 = 2 * (USeries 2 * USeries 3) := by
  have hs20 := qPochSeries_split_two 1 20 (d := 50) (by decide)
  have hs30 := qPochSeries_split_two 1 30 (d := 50) (by decide)
  have hm50 := qPochSeries_mul_neg 1 50 (d := 50) (by decide)
  have hU2 := USeries_expand_eq (k := 2) (by decide)
  have hU3 := USeries_expand_eq (k := 3) (by decide)
  norm_num at hs20 hs30 hm50 hU2 hU3
  rw [P50_25, Q50, hU2, hU3, hs20, hs30, phiSeries_def 50, phiSeries_def 100]
  calc (2 * (qPochSeries (-1) 50 50 * qPochSeries 1 100 100)) *
        (qPochSeries 1 20 100 * qPochSeries 1 70 100 *
          (qPochSeries 1 30 100 * qPochSeries 1 80 100) * qPochSeries 1 50 50)
      = 2 * ((qPochSeries 1 50 50 * qPochSeries (-1) 50 50) *
          qPochSeries 1 20 100 * qPochSeries 1 30 100 *
          qPochSeries 1 70 100 * qPochSeries 1 80 100 * qPochSeries 1 100 100) := by ring
    _ = 2 * (qPochSeries 1 30 100 * qPochSeries 1 70 100 * qPochSeries 1 100 100 *
          (qPochSeries 1 20 100 * qPochSeries 1 80 100 * qPochSeries 1 100 100)) := by
          rw [hm50]; ring

private lemma P50_25_mul_Q50_15 : P50_25 * Q50 15 = 2 * (USeries 1 * USeries 4) := by
  have hs10 := qPochSeries_split_two 1 10 (d := 50) (by decide)
  have hs40 := qPochSeries_split_two 1 40 (d := 50) (by decide)
  have hm50 := qPochSeries_mul_neg 1 50 (d := 50) (by decide)
  have hU1 := USeries_expand_eq (k := 1) (by decide)
  have hU4 := USeries_expand_eq (k := 4) (by decide)
  norm_num at hs10 hs40 hm50 hU1 hU4
  rw [P50_25, Q50, hU1, hU4, hs10, hs40, phiSeries_def 50, phiSeries_def 100]
  calc (2 * (qPochSeries (-1) 50 50 * qPochSeries 1 100 100)) *
        (qPochSeries 1 10 100 * qPochSeries 1 60 100 *
          (qPochSeries 1 40 100 * qPochSeries 1 90 100) * qPochSeries 1 50 50)
      = 2 * ((qPochSeries 1 50 50 * qPochSeries (-1) 50 50) *
          qPochSeries 1 10 100 * qPochSeries 1 40 100 *
          qPochSeries 1 60 100 * qPochSeries 1 90 100 * qPochSeries 1 100 100) := by ring
    _ = 2 * (qPochSeries 1 40 100 * qPochSeries 1 60 100 * qPochSeries 1 100 100 *
          (qPochSeries 1 10 100 * qPochSeries 1 90 100 * qPochSeries 1 100 100)) := by
          rw [hm50]; ring

private lemma finsum_quad_eq_shift (e : ℤ × ℤ ≃ ℤ × ℤ)
    {P₁ P₂ : ℤ × ℤ → ℤ} {S₁ S₂ : ℤ × ℤ → ℤ} (n : ℕ)
    (hP : ∀ z, P₁ (e z) = P₂ z) (hS : ∀ z, S₁ (e z) = S₂ z) :
    (∑ᶠ z : ℤ × ℤ, if P₁ z = n then S₁ z else 0) =
      ∑ᶠ z : ℤ × ℤ, if P₂ z = n then S₂ z else 0 := by
  rw [← finsum_comp_equiv e]
  refine finsum_congr fun z ↦ ?_
  have hiff : P₁ (e z) = n ↔ P₂ z = n := by rw [hP z]
  simp only [hiff, hS z]

private def signEquiv (σ₁ σ₂ : Bool) : ℤ × ℤ ≃ ℤ × ℤ :=
  Equiv.prodCongr
    (if σ₁ then Equiv.neg ℤ else Equiv.refl ℤ)
    (if σ₂ then Equiv.neg ℤ else Equiv.refl ℤ)

private lemma negOnePow_lin (a b c : ℤ) (μ ν : ℤ) :
    ((a * μ + b * ν + c).negOnePow : ℤ) =
      (c.negOnePow : ℤ) * (((a * μ).negOnePow : ℤ) * ((b * ν).negOnePow : ℤ)) := by
  rw [Int.negOnePow_add, Int.negOnePow_add, mul_comm _ c.negOnePow, Units.val_mul, Units.val_mul]

private lemma negOnePow_even_mul (k m : ℤ) (hk : Even k) : ((k * m).negOnePow : ℤ) = 1 := by
  obtain ⟨t, rfl⟩ := hk
  rw [show (t + t) * m = 2 * (t * m) by ring, Int.negOnePow_two_mul, Units.val_one]

private lemma negOnePow_odd_mul (k m : ℤ) (hk : Odd k) :
    ((k * m).negOnePow : ℤ) = (m.negOnePow : ℤ) := by
  obtain ⟨t, rfl⟩ := hk
  rw [show (2 * t + 1) * m = 2 * (t * m) + m by ring, Int.negOnePow_add,
    Int.negOnePow_two_mul, one_mul]

private lemma coset5_sum_match {A B : ℤ⟦X⟧} {b₁ b₂ : ℤ} {s₁ s₂ : ℤ → ℤ}
    (hb₁ : |b₁| ≤ (25 : ℕ)) (hb₂ : |b₂| ≤ (25 : ℕ))
    (hA : ∀ n : ℕ, PowerSeries.coeff n A =
      ∑ᶠ m : ℤ, if ((25 : ℕ) : ℤ) * m ^ 2 + b₁ * m = n then s₁ m else 0)
    (hB : ∀ n : ℕ, PowerSeries.coeff n B =
      ∑ᶠ k : ℤ, if ((25 : ℕ) : ℤ) * k ^ 2 + b₂ * k = n then s₂ k else 0)
    (r : Fin 5) (σ₁ σ₂ : Bool) (ε : ℤ) (c n : ℕ) {S : ℤ × ℤ → ℤ}
    (hP : ∀ z : ℤ × ℤ,
      ((5 : ℕ) : ℤ) * (latticeEquiv5 (r, signEquiv σ₁ σ₂ z)).1 ^ 2 +
        1 * (latticeEquiv5 (r, signEquiv σ₁ σ₂ z)).1 +
        (((5 : ℕ) : ℤ) * (latticeEquiv5 (r, signEquiv σ₁ σ₂ z)).2 ^ 2 +
          3 * (latticeEquiv5 (r, signEquiv σ₁ σ₂ z)).2) =
      (c : ℤ) + (((25 : ℕ) : ℤ) * z.1 ^ 2 + b₁ * z.1) +
        (((25 : ℕ) : ℤ) * z.2 ^ 2 + b₂ * z.2))
    (hS : ∀ z : ℤ × ℤ, S (latticeEquiv5 (r, signEquiv σ₁ σ₂ z)) = ε * (s₁ z.1 * s₂ z.2)) :
    (∑ᶠ z : ℤ × ℤ,
      if ((5 : ℕ) : ℤ) * (latticeEquiv5 (r, z)).1 ^ 2 + 1 * (latticeEquiv5 (r, z)).1 +
        (((5 : ℕ) : ℤ) * (latticeEquiv5 (r, z)).2 ^ 2 + 3 * (latticeEquiv5 (r, z)).2) = n
      then S (latticeEquiv5 (r, z)) else 0) =
    PowerSeries.coeff n (PowerSeries.C ε * PowerSeries.X ^ c * (A * B)) := by
  rw [coeff_shift_mul_eq_finsum_prod (by decide) (by decide) hb₁ hb₂ hA hB ε c n]
  exact finsum_quad_eq_shift (signEquiv σ₁ σ₂) n hP hS

private lemma coset5_sign1 (r : Fin 5) (σ₁ σ₂ : Bool) (μ ν : ℤ) :
    ((latticeEquiv5 (r, signEquiv σ₁ σ₂ (μ, ν))).1.negOnePow : ℤ) =
      ((coset5 r).1.negOnePow : ℤ) * (ν.negOnePow : ℤ) := by
  have h1 : (latticeEquiv5 (r, signEquiv σ₁ σ₂ (μ, ν))).1 =
      2 * (if σ₁ then -μ else μ) + (-1) * (if σ₂ then -ν else ν) + (coset5 r).1 := by
    cases σ₁ <;> cases σ₂ <;> simp [latticeEquiv5, signEquiv] <;> ring
  rw [h1, negOnePow_lin, negOnePow_even_mul 2 _ ⟨1, rfl⟩, negOnePow_odd_mul (-1) _ ⟨-1, rfl⟩,
    one_mul]
  cases σ₂ <;> simp

private lemma coset5_sign2 (r : Fin 5) (σ₁ σ₂ : Bool) (μ ν : ℤ) :
    ((latticeEquiv5 (r, signEquiv σ₁ σ₂ (μ, ν))).2.negOnePow : ℤ) =
      ((coset5 r).2.negOnePow : ℤ) * (μ.negOnePow : ℤ) := by
  have h2 : (latticeEquiv5 (r, signEquiv σ₁ σ₂ (μ, ν))).2 =
      1 * (if σ₁ then -μ else μ) + 2 * (if σ₂ then -ν else ν) + (coset5 r).2 := by
    cases σ₁ <;> cases σ₂ <;> simp [latticeEquiv5, signEquiv]
  rw [h2, negOnePow_lin, negOnePow_odd_mul 1 _ ⟨0, rfl⟩, negOnePow_even_mul 2 _ ⟨1, rfl⟩,
    mul_one]
  cases σ₁ <;> simp

/-- Expanded 10-dissection of `u_1 u_3^\dagger`. -/
theorem u1_mul_u3Dag_expanded :
    uSeries 1 * uDagSeries 3 =
      USeries 1 * phiFactor + PowerSeries.X ^ 2 * USeries 1 * rogersR10 * phiFactor -
        PowerSeries.X ^ 4 * USeries 3 * phiFactor -
        2 * PowerSeries.X ^ 6 * USeries 2 * USeries 3 := by
  have hrhs :
      USeries 1 * phiFactor + PowerSeries.X ^ 2 * USeries 1 * rogersR10 * phiFactor -
        PowerSeries.X ^ 4 * USeries 3 * phiFactor - 2 * PowerSeries.X ^ 6 * USeries 2 * USeries 3 =
      PowerSeries.C 1 * PowerSeries.X ^ 0 * (P50 5 * Q50 5) +
        PowerSeries.C (-1) * PowerSeries.X ^ 6 * (P50_25 * Q50 5) +
        PowerSeries.C 1 * PowerSeries.X ^ 2 * (P50 5 * Q50 15) +
        PowerSeries.C (-1) * PowerSeries.X ^ 4 * (P50 15 * Q50 15) := by
    rw [P50_mul_Q50_5, P50_25_mul_Q50_5, P50_5_mul_Q50_15, P50_mul_Q50_15]
    simp only [map_one, map_neg, pow_zero]; ring
  rw [hrhs]; ext n
  rw [coeff_mul_eq_finsum_prod (a₁ := 5) (a₂ := 5) (b₁ := 1) (b₂ := 3)
      (by decide) (by decide) (by decide) (by decide)
      (finsum_uSeries (by decide)) (finsum_uDagSeries (by decide)) n,
    finsum_prod_reindex latticeEquiv5
      (hasFiniteSupport_quad_prod (a₁ := 5) (a₂ := 5) (b₁ := 1) (b₂ := 3)
        (by decide) (by decide) (by decide) (by decide) _ n),
    Fin.sum_univ_five]
  simp only [map_add]
  have hP5 := coeff_P50 (k := 5) (by decide)
  have hQ5 := coeff_Q50 (k := 5) (by decide)
  have hP15 := coeff_P50 (k := 15) (by decide)
  have hQ15 := coeff_Q50 (k := 15) (by decide)
  have hr0 := coset5_sum_match (by decide) (by decide) hP5 hQ5 0 false false 1 0 n
    (S := fun x ↦ (x.1.negOnePow : ℤ) * 1)
    (fun ⟨μ, ν⟩ ↦ by simp [latticeEquiv5, coset5, signEquiv]; ring)
    (fun ⟨μ, ν⟩ ↦ by simp [coset5_sign1, coset5])
  have hr1 := coset5_sum_match (by decide) (by decide) coeff_P50_25 hQ5 1 false true (-1) 6 n
    (S := fun x ↦ (x.1.negOnePow : ℤ) * 1)
    (fun ⟨μ, ν⟩ ↦ by simp [latticeEquiv5, coset5, signEquiv]; ring)
    (fun ⟨μ, ν⟩ ↦ by simp [coset5_sign1, coset5])
  have hr2 := coset5_sum_match (by decide) (by decide) hP5 hQ15 2 true true 1 2 n
    (S := fun x ↦ (x.1.negOnePow : ℤ) * 1)
    (fun ⟨μ, ν⟩ ↦ by simp [latticeEquiv5, coset5, signEquiv]; ring)
    (fun ⟨μ, ν⟩ ↦ by simp [coset5_sign1, coset5])
  have hr3 : (∑ᶠ z : ℤ × ℤ,
      if ((5 : ℕ) : ℤ) * (latticeEquiv5 (3, z)).1 ^ 2 + 1 * (latticeEquiv5 (3, z)).1 +
        (((5 : ℕ) : ℤ) * (latticeEquiv5 (3, z)).2 ^ 2 + 3 * (latticeEquiv5 (3, z)).2) = n
      then ((latticeEquiv5 (3, z)).1.negOnePow : ℤ) * 1 else 0) = 0 :=
    (finsum_quad_eq_shift (signEquiv false false) n
      (P₂ := fun z ↦ ((8 : ℕ) : ℤ) + (((25 : ℕ) : ℤ) * z.1 ^ 2 + 15 * z.1) +
        (((25 : ℕ) : ℤ) * z.2 ^ 2 + ((25 : ℕ) : ℤ) * z.2))
      (S₂ := fun z ↦ 1 * (1 * (z.2.negOnePow : ℤ)))
      (fun ⟨μ, ν⟩ ↦ by simp [latticeEquiv5, coset5, signEquiv]; ring)
      (fun ⟨μ, ν⟩ ↦ by simp [coset5_sign1, coset5])).trans
      (finsum_quad_prod_vanish_right 25 25 15 (fun _ ↦ 1) 1 8 n)
  have hr4 := coset5_sum_match (by decide) (by decide) hP15 hQ15 4 true false (-1) 4 n
    (S := fun x ↦ (x.1.negOnePow : ℤ) * 1)
    (fun ⟨μ, ν⟩ ↦ by simp [latticeEquiv5, coset5, signEquiv]; ring)
    (fun ⟨μ, ν⟩ ↦ by simp [coset5_sign1, coset5])
  rw [hr0, hr1, hr2, hr3, hr4]; ring

/-- Factored 10-dissection of `u_1 u_3^\dagger`. -/
theorem u1_mul_u3Dag :
    uSeries 1 * uDagSeries 3 =
      (USeries 1 + PowerSeries.X ^ 2 * USeries 1 * rogersR10 - PowerSeries.X ^ 4 * USeries 3 -
        2 * PowerSeries.X ^ 6 * USeries 2 * USeries 3 * phiFactorInv) * phiFactor := by
  rw [u1_mul_u3Dag_expanded]
  have hinv := phiFactorInv_mul_phiFactor
  calc USeries 1 * phiFactor + PowerSeries.X ^ 2 * USeries 1 * rogersR10 * phiFactor -
        PowerSeries.X ^ 4 * USeries 3 * phiFactor - 2 * PowerSeries.X ^ 6 * USeries 2 * USeries 3
      = USeries 1 * phiFactor + PowerSeries.X ^ 2 * USeries 1 * rogersR10 * phiFactor -
        PowerSeries.X ^ 4 * USeries 3 * phiFactor -
        2 * PowerSeries.X ^ 6 * USeries 2 * USeries 3 * (phiFactorInv * phiFactor) := by
          rw [hinv, mul_one]
    _ = (USeries 1 + PowerSeries.X ^ 2 * USeries 1 * rogersR10 - PowerSeries.X ^ 4 * USeries 3 -
        2 * PowerSeries.X ^ 6 * USeries 2 * USeries 3 * phiFactorInv) * phiFactor := by ring

/-- Expanded 10-dissection of `u_1^\dagger u_3`. -/
theorem u1Dag_mul_u3_expanded :
    uDagSeries 1 * uSeries 3 =
      USeries 1 * phiFactor - PowerSeries.X ^ 2 * USeries 3 * rogersR10Inv * phiFactor +
        PowerSeries.X ^ 4 * USeries 3 * phiFactor -
        2 * PowerSeries.X ^ 8 * USeries 1 * USeries 4 := by
  have hrhs :
      USeries 1 * phiFactor - PowerSeries.X ^ 2 * USeries 3 * rogersR10Inv * phiFactor +
        PowerSeries.X ^ 4 * USeries 3 * phiFactor - 2 * PowerSeries.X ^ 8 * USeries 1 * USeries 4 =
      PowerSeries.C 1 * PowerSeries.X ^ 0 * (Q50 5 * P50 5) +
        PowerSeries.C (-1) * PowerSeries.X ^ 2 * (Q50 5 * P50 15) +
        PowerSeries.C (-1) * PowerSeries.X ^ 8 * (Q50 15 * P50_25) +
        PowerSeries.C 1 * PowerSeries.X ^ 4 * (Q50 15 * P50 15) := by
    rw [mul_comm (Q50 5) (P50 5), mul_comm (Q50 5) (P50 15), mul_comm (Q50 15) P50_25,
      mul_comm (Q50 15) (P50 15), P50_mul_Q50_5, P50_15_mul_Q50_5, P50_25_mul_Q50_15,
      P50_mul_Q50_15]
    simp only [map_one, map_neg, pow_zero]; ring
  rw [hrhs]; ext n
  rw [coeff_mul_eq_finsum_prod (a₁ := 5) (a₂ := 5) (b₁ := 1) (b₂ := 3)
      (by decide) (by decide) (by decide) (by decide)
      (finsum_uDagSeries (by decide)) (finsum_uSeries (by decide)) n,
    finsum_prod_reindex latticeEquiv5
      (hasFiniteSupport_quad_prod (a₁ := 5) (a₂ := 5) (b₁ := 1) (b₂ := 3)
        (by decide) (by decide) (by decide) (by decide) _ n),
    Fin.sum_univ_five]
  simp only [map_add]
  have hP5 := coeff_P50 (k := 5) (by decide)
  have hQ5 := coeff_Q50 (k := 5) (by decide)
  have hP15 := coeff_P50 (k := 15) (by decide)
  have hQ15 := coeff_Q50 (k := 15) (by decide)
  have hr0 := coset5_sum_match (by decide) (by decide) hQ5 hP5 0 false false 1 0 n
    (S := fun x ↦ (1 : ℤ) * (x.2.negOnePow : ℤ))
    (fun ⟨μ, ν⟩ ↦ by simp [latticeEquiv5, coset5, signEquiv]; ring)
    (fun ⟨μ, ν⟩ ↦ by simp [coset5_sign2, coset5])
  have hr1 : (∑ᶠ z : ℤ × ℤ,
      if ((5 : ℕ) : ℤ) * (latticeEquiv5 (1, z)).1 ^ 2 + 1 * (latticeEquiv5 (1, z)).1 +
        (((5 : ℕ) : ℤ) * (latticeEquiv5 (1, z)).2 ^ 2 + 3 * (latticeEquiv5 (1, z)).2) = n
      then (1 : ℤ) * ((latticeEquiv5 (1, z)).2.negOnePow : ℤ) else 0) = 0 :=
    (finsum_quad_eq_shift (signEquiv false true) n
      (P₂ := fun z ↦ ((6 : ℕ) : ℤ) + (((25 : ℕ) : ℤ) * z.1 ^ 2 + ((25 : ℕ) : ℤ) * z.1) +
        (((25 : ℕ) : ℤ) * z.2 ^ 2 + 5 * z.2))
      (S₂ := fun z ↦ 1 * ((z.1.negOnePow : ℤ) * 1))
      (fun ⟨μ, ν⟩ ↦ by simp [latticeEquiv5, coset5, signEquiv]; ring)
      (fun ⟨μ, ν⟩ ↦ by simp [coset5_sign2, coset5])).trans
      (finsum_quad_prod_vanish_left 25 25 5 (fun _ ↦ 1) 1 6 n)
  have hr2 := coset5_sum_match (by decide) (by decide) hQ5 hP15 2 true true (-1) 2 n
    (S := fun x ↦ (1 : ℤ) * (x.2.negOnePow : ℤ))
    (fun ⟨μ, ν⟩ ↦ by simp [latticeEquiv5, coset5, signEquiv]; ring)
    (fun ⟨μ, ν⟩ ↦ by simp [coset5_sign2, coset5])
  have hr3 := coset5_sum_match (by decide) (by decide) hQ15 coeff_P50_25 3 false false (-1) 8 n
    (S := fun x ↦ (1 : ℤ) * (x.2.negOnePow : ℤ))
    (fun ⟨μ, ν⟩ ↦ by simp [latticeEquiv5, coset5, signEquiv]; ring)
    (fun ⟨μ, ν⟩ ↦ by simp [coset5_sign2, coset5])
  have hr4 := coset5_sum_match (by decide) (by decide) hQ15 hP15 4 true false 1 4 n
    (S := fun x ↦ (1 : ℤ) * (x.2.negOnePow : ℤ))
    (fun ⟨μ, ν⟩ ↦ by simp [latticeEquiv5, coset5, signEquiv]; ring)
    (fun ⟨μ, ν⟩ ↦ by simp [coset5_sign2, coset5])
  rw [hr0, hr1, hr2, hr3, hr4]; ring

/-- Factored 10-dissection of `u_1^\dagger u_3`. -/
theorem u1Dag_mul_u3 :
    uDagSeries 1 * uSeries 3 =
      (USeries 1 - PowerSeries.X ^ 2 * USeries 3 * rogersR10Inv + PowerSeries.X ^ 4 * USeries 3 -
        2 * PowerSeries.X ^ 8 * USeries 1 * USeries 4 * phiFactorInv) * phiFactor := by
  rw [u1Dag_mul_u3_expanded]
  have hinv := phiFactorInv_mul_phiFactor
  calc USeries 1 * phiFactor - PowerSeries.X ^ 2 * USeries 3 * rogersR10Inv * phiFactor +
        PowerSeries.X ^ 4 * USeries 3 * phiFactor - 2 * PowerSeries.X ^ 8 * USeries 1 * USeries 4
      = USeries 1 * phiFactor - PowerSeries.X ^ 2 * USeries 3 * rogersR10Inv * phiFactor +
        PowerSeries.X ^ 4 * USeries 3 * phiFactor -
        2 * PowerSeries.X ^ 8 * USeries 1 * USeries 4 * (phiFactorInv * phiFactor) := by
          rw [hinv, mul_one]
    _ = (USeries 1 - PowerSeries.X ^ 2 * USeries 3 * rogersR10Inv + PowerSeries.X ^ 4 * USeries 3 -
        2 * PowerSeries.X ^ 8 * USeries 1 * USeries 4 * phiFactorInv) * phiFactor := by ring

private def coset10 (r : Fin 10) : ℤ × ℤ :=
  match r.val with
  | 0 => (0, 0) | 1 => (0, -1) | 2 => (-1, 1) | 3 => (-1, 0) | 4 => (-1, -1)
  | 5 => (-1, -2) | 6 => (1, 1) | 7 => (1, 0) | 8 => (1, -1) | _ => (0, 1)

private def coset10Idx (t : ℤ) : Fin 10 :=
  match t with
  | 0 => ⟨0, by decide⟩ | 9 => ⟨1, by decide⟩ | 8 => ⟨2, by decide⟩ | 7 => ⟨3, by decide⟩
  | 6 => ⟨4, by decide⟩ | 5 => ⟨5, by decide⟩ | 4 => ⟨6, by decide⟩ | 3 => ⟨7, by decide⟩
  | 2 => ⟨8, by decide⟩ | _ => ⟨9, by decide⟩

private def latticeEquiv10 : Fin 10 × (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun p :=
    let c := coset10 p.1
    (3 * p.2.1 - p.2.2 + c.1, p.2.1 + 3 * p.2.2 + c.2)
  invFun x :=
    let r := coset10Idx ((3 * x.1 + x.2) % 10)
    let c := coset10 r
    (r, ((3 * (x.1 - c.1) + (x.2 - c.2)) / 10, (-(x.1 - c.1) + 3 * (x.2 - c.2)) / 10))
  left_inv p := by
    rcases p with ⟨⟨r, hr⟩, μ, ν⟩
    have hr10 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨
        r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 := by omega
    rcases hr10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [coset10]; rw [show (3 * (3 * μ - ν + 0) + (μ + 3 * ν + 0)) % 10 = 0 by omega]
      simp only [coset10Idx]; ext <;> dsimp only <;> omega
    · simp only [coset10]; rw [show (3 * (3 * μ - ν + 0) + (μ + 3 * ν + -1)) % 10 = 9 by omega]
      simp only [coset10Idx]; ext <;> dsimp only <;> omega
    · simp only [coset10]; rw [show (3 * (3 * μ - ν + -1) + (μ + 3 * ν + 1)) % 10 = 8 by omega]
      simp only [coset10Idx]; ext <;> dsimp only <;> omega
    · simp only [coset10]; rw [show (3 * (3 * μ - ν + -1) + (μ + 3 * ν + 0)) % 10 = 7 by omega]
      simp only [coset10Idx]; ext <;> dsimp only <;> omega
    · simp only [coset10]; rw [show (3 * (3 * μ - ν + -1) + (μ + 3 * ν + -1)) % 10 = 6 by omega]
      simp only [coset10Idx]; ext <;> dsimp only <;> omega
    · simp only [coset10]; rw [show (3 * (3 * μ - ν + -1) + (μ + 3 * ν + -2)) % 10 = 5 by omega]
      simp only [coset10Idx]; ext <;> dsimp only <;> omega
    · simp only [coset10]; rw [show (3 * (3 * μ - ν + 1) + (μ + 3 * ν + 1)) % 10 = 4 by omega]
      simp only [coset10Idx]; ext <;> dsimp only <;> omega
    · simp only [coset10]; rw [show (3 * (3 * μ - ν + 1) + (μ + 3 * ν + 0)) % 10 = 3 by omega]
      simp only [coset10Idx]; ext <;> dsimp only <;> omega
    · simp only [coset10]; rw [show (3 * (3 * μ - ν + 1) + (μ + 3 * ν + -1)) % 10 = 2 by omega]
      simp only [coset10Idx]; ext <;> dsimp only <;> omega
    · simp only [coset10]; rw [show (3 * (3 * μ - ν + 0) + (μ + 3 * ν + 1)) % 10 = 1 by omega]
      simp only [coset10Idx]; ext <;> dsimp only <;> omega
  right_inv x := by
    rcases x with ⟨m, k⟩
    have hrem : (3 * m + k) % 10 = 0 ∨ (3 * m + k) % 10 = 1 ∨ (3 * m + k) % 10 = 2 ∨
        (3 * m + k) % 10 = 3 ∨ (3 * m + k) % 10 = 4 ∨ (3 * m + k) % 10 = 5 ∨
        (3 * m + k) % 10 = 6 ∨ (3 * m + k) % 10 = 7 ∨ (3 * m + k) % 10 = 8 ∨
        (3 * m + k) % 10 = 9 := by omega
    rcases hrem with h | h | h | h | h | h | h | h | h | h <;>
      · dsimp only; rw [h]; simp only [coset10Idx, coset10]; ext <;> dsimp only <;> omega

private lemma coset10_sign1 (r : Fin 10) (σ₁ σ₂ : Bool) (μ ν : ℤ) :
    ((latticeEquiv10 (r, signEquiv σ₁ σ₂ (μ, ν))).1.negOnePow : ℤ) =
      ((coset10 r).1.negOnePow : ℤ) * ((μ.negOnePow : ℤ) * (ν.negOnePow : ℤ)) := by
  have h1 : (latticeEquiv10 (r, signEquiv σ₁ σ₂ (μ, ν))).1 =
      3 * (if σ₁ then -μ else μ) + (-1) * (if σ₂ then -ν else ν) + (coset10 r).1 := by
    cases σ₁ <;> cases σ₂ <;> simp [latticeEquiv10, signEquiv] <;> ring
  rw [h1, negOnePow_lin, negOnePow_odd_mul 3 _ ⟨1, rfl⟩, negOnePow_odd_mul (-1) _ ⟨-1, rfl⟩]
  cases σ₁ <;> cases σ₂ <;> simp

private lemma coset10_sum_match {k₁ k₂ : ℕ} (hk₁ : k₁ < 5) (hk₂ : k₂ < 5)
    (r : Fin 10) (σ₁ σ₂ : Bool) (ε : ℤ) (c n : ℕ)
    (hP : ∀ z : ℤ × ℤ,
      ((5 : ℕ) : ℤ) * (latticeEquiv10 (r, signEquiv σ₁ σ₂ z)).1 ^ 2 +
        2 * (latticeEquiv10 (r, signEquiv σ₁ σ₂ z)).1 +
        (((5 : ℕ) : ℤ) * (latticeEquiv10 (r, signEquiv σ₁ σ₂ z)).2 ^ 2 +
          4 * (latticeEquiv10 (r, signEquiv σ₁ σ₂ z)).2) =
      (c : ℤ) + (((50 : ℕ) : ℤ) * z.1 ^ 2 + (10 * (k₁ : ℤ)) * z.1) +
        (((50 : ℕ) : ℤ) * z.2 ^ 2 + (10 * (k₂ : ℤ)) * z.2))
    (hε : ((coset10 r).1.negOnePow : ℤ) = ε) :
    (∑ᶠ z : ℤ × ℤ,
      if ((5 : ℕ) : ℤ) * (latticeEquiv10 (r, z)).1 ^ 2 + 2 * (latticeEquiv10 (r, z)).1 +
        (((5 : ℕ) : ℤ) * (latticeEquiv10 (r, z)).2 ^ 2 + 4 * (latticeEquiv10 (r, z)).2) = n
      then ((latticeEquiv10 (r, z)).1.negOnePow : ℤ) * 1 else 0) =
    PowerSeries.coeff n (PowerSeries.C ε * PowerSeries.X ^ c * (USeries k₁ * USeries k₂)) := by
  have hb₁ : |10 * (k₁ : ℤ)| ≤ (50 : ℕ) := by rw [abs_of_nonneg (by positivity)]; omega
  have hb₂ : |10 * (k₂ : ℤ)| ≤ (50 : ℕ) := by rw [abs_of_nonneg (by positivity)]; omega
  have hU₁ : ∀ m : ℕ, PowerSeries.coeff m (USeries k₁) =
      ∑ᶠ j : ℤ, if ((50 : ℕ) : ℤ) * j ^ 2 + (10 * (k₁ : ℤ)) * j = m
      then (j.negOnePow : ℤ) else 0 := fun m ↦ by simpa [mul_assoc] using finsum_USeries hk₁ m
  have hU₂ : ∀ m : ℕ, PowerSeries.coeff m (USeries k₂) =
      ∑ᶠ j : ℤ, if ((50 : ℕ) : ℤ) * j ^ 2 + (10 * (k₂ : ℤ)) * j = m
      then (j.negOnePow : ℤ) else 0 := fun m ↦ by simpa [mul_assoc] using finsum_USeries hk₂ m
  rw [coeff_shift_mul_eq_finsum_prod (by decide) (by decide) hb₁ hb₂ hU₁ hU₂ ε c n]
  exact finsum_quad_eq_shift (signEquiv σ₁ σ₂) n hP fun ⟨μ, ν⟩ ↦ by
    rw [mul_one, coset10_sign1, hε]

private lemma sum_fin_ten (f : Fin 10 → ℤ) :
    ∑ r : Fin 10, f r = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.isValue]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + f 9)))))))) = _
  ring

/-- The 10-dissection of `u_2 u_4^\dagger`. -/
theorem u2_mul_u4Dag :
    uSeries 2 * uDagSeries 4 =
      USeries 1 ^ 2 + PowerSeries.X * USeries 2 * phiFactor -
        PowerSeries.X ^ 3 * USeries 2 ^ 2 - PowerSeries.X ^ 4 * USeries 1 * USeries 3 -
        PowerSeries.X ^ 15 * USeries 4 ^ 2 - PowerSeries.X ^ 7 * USeries 4 * phiFactor -
        PowerSeries.X ^ 8 * USeries 3 ^ 2 + PowerSeries.X ^ 9 * USeries 2 * USeries 4 := by
  have hrhs :
      USeries 1 ^ 2 + PowerSeries.X * USeries 2 * phiFactor -
        PowerSeries.X ^ 3 * USeries 2 ^ 2 - PowerSeries.X ^ 4 * USeries 1 * USeries 3 -
        PowerSeries.X ^ 15 * USeries 4 ^ 2 - PowerSeries.X ^ 7 * USeries 4 * phiFactor -
        PowerSeries.X ^ 8 * USeries 3 ^ 2 + PowerSeries.X ^ 9 * USeries 2 * USeries 4 =
      PowerSeries.C 1 * PowerSeries.X ^ 0 * (USeries 1 * USeries 1) +
        PowerSeries.C 1 * PowerSeries.X ^ 1 * (USeries 0 * USeries 2) +
        PowerSeries.C (-1) * PowerSeries.X ^ 3 * (USeries 2 * USeries 2) +
        PowerSeries.C (-1) * PowerSeries.X ^ 4 * (USeries 3 * USeries 1) +
        PowerSeries.C (-1) * PowerSeries.X ^ 15 * (USeries 4 * USeries 4) +
        PowerSeries.C (-1) * PowerSeries.X ^ 7 * (USeries 4 * USeries 0) +
        PowerSeries.C (-1) * PowerSeries.X ^ 8 * (USeries 3 * USeries 3) +
        PowerSeries.C 1 * PowerSeries.X ^ 9 * (USeries 2 * USeries 4) := by
    rw [USeries_zero_eq_phiFactor]
    simp only [map_one, map_neg, pow_zero, pow_one]; ring
  rw [hrhs]; ext n
  rw [coeff_mul_eq_finsum_prod (a₁ := 5) (a₂ := 5) (b₁ := 2) (b₂ := 4)
      (by decide) (by decide) (by decide) (by decide)
      (finsum_uSeries (by decide)) (finsum_uDagSeries (by decide)) n,
    finsum_prod_reindex latticeEquiv10
      (hasFiniteSupport_quad_prod (a₁ := 5) (a₂ := 5) (b₁ := 2) (b₂ := 4)
        (by decide) (by decide) (by decide) (by decide) _ n),
    sum_fin_ten]
  simp only [map_add]
  have hr0 := coset10_sum_match (k₁ := 1) (k₂ := 1) (by decide) (by decide) 0 false false 1 0 n
    (fun ⟨μ, ν⟩ ↦ by simp [latticeEquiv10, coset10, signEquiv]; ring) (by decide)
  have hr1 := coset10_sum_match (k₁ := 0) (k₂ := 2) (by decide) (by decide) 1 false true 1 1 n
    (fun ⟨μ, ν⟩ ↦ by simp [latticeEquiv10, coset10, signEquiv]; ring) (by decide)
  have hr2 : (∑ᶠ z : ℤ × ℤ,
      if ((5 : ℕ) : ℤ) * (latticeEquiv10 (2, z)).1 ^ 2 + 2 * (latticeEquiv10 (2, z)).1 +
        (((5 : ℕ) : ℤ) * (latticeEquiv10 (2, z)).2 ^ 2 + 4 * (latticeEquiv10 (2, z)).2) = n
      then ((latticeEquiv10 (2, z)).1.negOnePow : ℤ) * 1 else 0) = 0 :=
    (finsum_quad_eq_shift (signEquiv true false) n
      (P₂ := fun z ↦ ((12 : ℕ) : ℤ) + (((50 : ℕ) : ℤ) * z.1 ^ 2 + 10 * z.1) +
        (((50 : ℕ) : ℤ) * z.2 ^ 2 + ((50 : ℕ) : ℤ) * z.2))
      (S₂ := fun z ↦ (-1 : ℤ) * ((z.1.negOnePow : ℤ) * (z.2.negOnePow : ℤ)))
      (fun ⟨μ, ν⟩ ↦ by simp [latticeEquiv10, coset10, signEquiv]; ring)
      (fun ⟨μ, ν⟩ ↦ by simp [coset10_sign1, coset10])).trans
      (finsum_quad_prod_vanish_right 50 50 10 (fun m ↦ (m.negOnePow : ℤ)) (-1) 12 n)
  have hr3 := coset10_sum_match (k₁ := 2) (k₂ := 2) (by decide) (by decide) 3 true false (-1) 3 n
    (fun ⟨μ, ν⟩ ↦ by simp [latticeEquiv10, coset10, signEquiv]; ring) (by decide)
  have hr4 := coset10_sum_match (k₁ := 3) (k₂ := 1) (by decide) (by decide) 4 true true (-1) 4 n
    (fun ⟨μ, ν⟩ ↦ by simp [latticeEquiv10, coset10, signEquiv]; ring) (by decide)
  have hr5 := coset10_sum_match (k₁ := 4) (k₂ := 4) (by decide) (by decide) 5 true true (-1) 15 n
    (fun ⟨μ, ν⟩ ↦ by simp [latticeEquiv10, coset10, signEquiv]; ring) (by decide)
  have hr6 : (∑ᶠ z : ℤ × ℤ,
      if ((5 : ℕ) : ℤ) * (latticeEquiv10 (6, z)).1 ^ 2 + 2 * (latticeEquiv10 (6, z)).1 +
        (((5 : ℕ) : ℤ) * (latticeEquiv10 (6, z)).2 ^ 2 + 4 * (latticeEquiv10 (6, z)).2) = n
      then ((latticeEquiv10 (6, z)).1.negOnePow : ℤ) * 1 else 0) = 0 :=
    (finsum_quad_eq_shift (signEquiv false false) n
      (P₂ := fun z ↦ ((16 : ℕ) : ℤ) + (((50 : ℕ) : ℤ) * z.1 ^ 2 + ((50 : ℕ) : ℤ) * z.1) +
        (((50 : ℕ) : ℤ) * z.2 ^ 2 + 30 * z.2))
      (S₂ := fun z ↦ (-1 : ℤ) * ((z.1.negOnePow : ℤ) * (z.2.negOnePow : ℤ)))
      (fun ⟨μ, ν⟩ ↦ by simp [latticeEquiv10, coset10, signEquiv]; ring)
      (fun ⟨μ, ν⟩ ↦ by simp [coset10_sign1, coset10])).trans
      (finsum_quad_prod_vanish_left 50 50 30 (fun m ↦ (m.negOnePow : ℤ)) (-1) 16 n)
  have hr7 := coset10_sum_match (k₁ := 4) (k₂ := 0) (by decide) (by decide) 7 false false (-1) 7 n
    (fun ⟨μ, ν⟩ ↦ by simp [latticeEquiv10, coset10, signEquiv]; ring) (by decide)
  have hr8 := coset10_sum_match (k₁ := 3) (k₂ := 3) (by decide) (by decide) 8 false true (-1) 8 n
    (fun ⟨μ, ν⟩ ↦ by simp [latticeEquiv10, coset10, signEquiv]; ring) (by decide)
  have hr9 := coset10_sum_match (k₁ := 2) (k₂ := 4) (by decide) (by decide) 9 false false 1 9 n
    (fun ⟨μ, ν⟩ ↦ by simp [latticeEquiv10, coset10, signEquiv]; ring) (by decide)
  rw [hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9]; ring

private lemma rescale_neg_X :
    PowerSeries.rescale (-1 : ℤ) (PowerSeries.X : ℤ⟦X⟧) = -PowerSeries.X := by
  ext n; rw [PowerSeries.coeff_rescale, map_neg, PowerSeries.coeff_X]; split_ifs with h
  · subst h; simp
  · simp

private lemma rescale_neg_expand_even {m : ℕ} (hm : m ≠ 0) (he : Even m) (f : ℤ⟦X⟧) :
    PowerSeries.rescale (-1 : ℤ) (PowerSeries.expand m hm f) = PowerSeries.expand m hm f := by
  ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_expand]
  split_ifs with hdvd
  · obtain ⟨k, rfl⟩ := hdvd
    obtain ⟨t, rfl⟩ := he
    rw [show (t + t) * k = 2 * (t * k) by ring, pow_mul, neg_one_sq, one_pow, one_mul]
  · simp

private lemma rescale_neg_phiSeries_even {m : ℕ} (hm : m ≠ 0) (he : Even m) :
    PowerSeries.rescale (-1 : ℤ) (phiSeries m) = phiSeries m := by
  rw [phiSeries_eq_expand hm, rescale_neg_expand_even hm he]

private lemma rescale_neg_phiFactor : PowerSeries.rescale (-1 : ℤ) phiFactor = phiFactor := by
  apply mul_right_cancel₀ (isUnit_phiSeries (m := 100) (by decide)).ne_zero
  have h := congrArg (PowerSeries.rescale (-1 : ℤ)) phiFactor_mul_phi100
  rw [map_mul, map_pow, rescale_neg_phiSeries_even (by decide) (by decide),
    rescale_neg_phiSeries_even (by decide) (by decide)] at h
  exact h.trans phiFactor_mul_phi100.symm

/-- The 10-dissection of `u_2^\dagger u_4`, obtained from `u2_mul_u4Dag` via `q ↦ -q`. -/
theorem u2Dag_mul_u4 :
    uDagSeries 2 * uSeries 4 =
      USeries 1 ^ 2 - PowerSeries.X * USeries 2 * phiFactor +
        PowerSeries.X ^ 3 * USeries 2 ^ 2 - PowerSeries.X ^ 4 * USeries 1 * USeries 3 +
        PowerSeries.X ^ 15 * USeries 4 ^ 2 + PowerSeries.X ^ 7 * USeries 4 * phiFactor -
        PowerSeries.X ^ 8 * USeries 3 ^ 2 - PowerSeries.X ^ 9 * USeries 2 * USeries 4 := by
  have h := congrArg (PowerSeries.rescale (-1 : ℤ)) u2_mul_u4Dag
  have hu2 : PowerSeries.rescale (-1 : ℤ) (uSeries 2) = uDagSeries 2 := by
    rw [uSeries_def, uDagSeries_def, map_mul, map_mul,
      qPochSeries_rescale_neg 1 3 (d := 10) (by decide) (by decide),
      qPochSeries_rescale_neg 1 7 (d := 10) (by decide) (by decide),
      rescale_neg_phiSeries_even (by decide) (by decide)]
    norm_num
  have hu4 : PowerSeries.rescale (-1 : ℤ) (uDagSeries 4) = uSeries 4 := by
    rw [uDagSeries_def, uSeries_def, map_mul, map_mul,
      qPochSeries_rescale_neg (-1) 1 (d := 10) (by decide) (by decide),
      qPochSeries_rescale_neg (-1) 9 (d := 10) (by decide) (by decide),
      rescale_neg_phiSeries_even (by decide) (by decide)]
    norm_num
  have hU : ∀ k : ℕ, PowerSeries.rescale (-1 : ℤ) (USeries k) = USeries k := fun k ↦ by
    rw [USeries_def, rescale_neg_expand_even (by decide) (by decide)]
  simp only [map_add, map_sub, map_mul, map_pow, hu2, hu4, hU, rescale_neg_phiFactor,
    rescale_neg_X] at h
  calc uDagSeries 2 * uSeries 4 = _ := h
    _ = USeries 1 ^ 2 - PowerSeries.X * USeries 2 * phiFactor +
          PowerSeries.X ^ 3 * USeries 2 ^ 2 - PowerSeries.X ^ 4 * USeries 1 * USeries 3 +
          PowerSeries.X ^ 15 * USeries 4 ^ 2 + PowerSeries.X ^ 7 * USeries 4 * phiFactor -
          PowerSeries.X ^ 8 * USeries 3 ^ 2 - PowerSeries.X ^ 9 * USeries 2 * USeries 4 := by ring

/-- Every odd type-10 component of `u_1 u_3^\dagger` vanishes, since `u_1 u_3^\dagger` is a
series in `q^2`. -/
theorem type10Comp_u1_mul_u3Dag_odd {r : ℕ} (hr : r < 10) (hodd : Odd r) :
    type10Comp r (uSeries 1 * uDagSeries 3) = 0 := by
  have heven : ∀ k : ℕ, (uSeries 1 * uDagSeries 3).coeff (2 * k + 1) = 0 := by
    have hprod : uSeries 1 * uDagSeries 3 =
        PowerSeries.expand 2 (by decide)
          (qPochSeries (-1) 1 5 * qPochSeries 1 2 5 * qPochSeries 1 3 5 *
            qPochSeries (-1) 4 5 * phiSeries 5 ^ 2) := by
      rw [uSeries_def, uDagSeries_def]
      simp only [map_mul, map_pow,
        qPochSeries_expand (-1) 1 (d := 5) (m := 2) (by decide) (by decide),
        qPochSeries_expand 1 2 (d := 5) (m := 2) (by decide) (by decide),
        qPochSeries_expand 1 3 (d := 5) (m := 2) (by decide) (by decide),
        qPochSeries_expand (-1) 4 (d := 5) (m := 2) (by decide) (by decide),
        phiSeries_expand (m := 5) (k := 2) (by decide) (by decide)]
      ring
    intro k; rw [hprod]
    exact PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ (by omega)
  rw [type10Comp_eq_zero_iff]
  intro j
  obtain ⟨t, rfl⟩ := hodd
  have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · simpa [show 10 * j + 1 = 2 * (5 * j) + 1 by omega] using heven (5 * j)
  · simpa [show 10 * j + 3 = 2 * (5 * j + 1) + 1 by omega] using heven (5 * j + 1)
  · simpa [show 10 * j + 5 = 2 * (5 * j + 2) + 1 by omega] using heven (5 * j + 2)
  · simpa [show 10 * j + 7 = 2 * (5 * j + 3) + 1 by omega] using heven (5 * j + 3)
  · simpa [show 10 * j + 9 = 2 * (5 * j + 4) + 1 by omega] using heven (5 * j + 4)

/-! ### Hirschhorn (41.2.1)–(41.2.2), Lemma 3.3 (`lem:Udiff`), and Corollary 4.1 (`cor:Adiff0`) -/

private def latticeEquiv2 : Fin 2 × (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun p :=
    if p.1.val = 0 then (p.2.1 + p.2.2, p.2.1 - p.2.2)
    else (p.2.1 + p.2.2 - 1, p.2.1 - p.2.2)
  invFun x :=
    if (x.1 + x.2) % 2 = 0 then (⟨0, by decide⟩, ((x.1 + x.2) / 2, (x.1 - x.2) / 2))
    else (⟨1, by decide⟩, ((x.1 + x.2 + 1) / 2, (x.1 - x.2 + 1) / 2))
  left_inv p := by
    rcases p with ⟨⟨r, hr⟩, a, b⟩
    have hr2 : r = 0 ∨ r = 1 := by omega
    rcases hr2 with rfl | rfl
    · dsimp only; simp only [↓reduceIte]
      have h : (a + b + (a - b)) % 2 = 0 := by omega
      simp only [h, ↓reduceIte]; ext <;> dsimp only <;> omega
    · dsimp only; simp only [one_ne_zero, ↓reduceIte]
      have h : ¬ (a + b - 1 + (a - b)) % 2 = 0 := by omega
      simp only [h, ↓reduceIte]; ext <;> dsimp only <;> omega
  right_inv x := by
    rcases x with ⟨m, k⟩
    dsimp only
    by_cases h : (m + k) % 2 = 0
    · simp only [h, ↓reduceIte]; ext <;> dsimp only <;> omega
    · simp only [h, ↓reduceIte, one_ne_zero]; ext <;> dsimp only <;> omega

private lemma expand2_injective {f g : ℤ⟦X⟧}
    (h : PowerSeries.expand 2 (by decide) f = PowerSeries.expand 2 (by decide) g) : f = g := by
  ext n
  simpa only [PowerSeries.coeff_expand_mul] using congrArg (PowerSeries.coeff (2 * n)) h

private lemma finsum_expand2_uSeries {k : ℕ} (hk : k < 5) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.expand 2 (by decide) (uSeries k)) =
      ∑ᶠ m : ℤ, if ((10 : ℕ) : ℤ) * m ^ 2 + (2 * (k : ℤ)) * m = n
      then (m.negOnePow : ℤ) else 0 := by
  have heq : PowerSeries.expand 2 (by decide) (uSeries k) =
      qPochSeries 1 (10 - 2 * k) 20 * qPochSeries 1 (10 + 2 * k) 20 * phiSeries 20 := by
    rw [uSeries_def, map_mul, map_mul,
      qPochSeries_expand 1 (5 - k) (d := 10) (m := 2) (by decide) (by decide),
      qPochSeries_expand 1 (5 + k) (d := 10) (m := 2) (by decide) (by decide),
      phiSeries_expand (m := 10) (k := 2) (by decide) (by decide),
      show 2 * (5 - k) = 10 - 2 * k by omega, show 2 * (5 + k) = 10 + 2 * k by omega]
  rw [heq]
  simpa [Nat.cast_mul, mul_assoc] using finsum_jtp_sub (a := 10) (b := 2 * k) (by omega) n

/-- Product identity `X \varphi_5^2 = u_1 u_2 - q u_3 u_4`. -/
theorem seriesX_mul_phi5_sq :
    seriesX * phiSeries 5 ^ 2 = uSeries 1 * uSeries 2 - PowerSeries.X * uSeries 3 * uSeries 4 := by
  apply expand2_injective
  have hlhs : PowerSeries.expand 2 (by decide) (seriesX * phiSeries 5 ^ 2) =
      uSeries 3 * uDagSeries 1 := by
    rw [seriesX_def, uSeries_def, uDagSeries_def]
    simp only [map_mul, map_pow,
      qPochSeries_expand 1 1 (d := 5) (m := 2) (by decide) (by decide),
      qPochSeries_expand (-1) 2 (d := 5) (m := 2) (by decide) (by decide),
      qPochSeries_expand (-1) 3 (d := 5) (m := 2) (by decide) (by decide),
      qPochSeries_expand 1 4 (d := 5) (m := 2) (by decide) (by decide),
      phiSeries_expand (m := 5) (k := 2) (by decide) (by decide)]
    ring
  have hrhs : PowerSeries.expand 2 (by decide)
        (uSeries 1 * uSeries 2 - PowerSeries.X * uSeries 3 * uSeries 4) =
      PowerSeries.C 1 * PowerSeries.X ^ 0 *
          (PowerSeries.expand 2 (by decide) (uSeries 2) *
            PowerSeries.expand 2 (by decide) (uSeries 1)) +
        PowerSeries.C (-1) * PowerSeries.X ^ 2 *
          (PowerSeries.expand 2 (by decide) (uSeries 3) *
            PowerSeries.expand 2 (by decide) (uSeries 4)) := by
    simp only [map_sub, map_mul, PowerSeries.expand_X, map_one, map_neg, pow_zero]; ring
  rw [hlhs, hrhs]; ext n
  rw [coeff_mul_eq_finsum_prod (a₁ := 5) (a₂ := 5) (b₁ := 3) (b₂ := 1)
      (by decide) (by decide) (by decide) (by decide)
      (finsum_uSeries (by decide)) (finsum_uDagSeries (by decide)) n,
    finsum_prod_reindex latticeEquiv2
      (hasFiniteSupport_quad_prod (a₁ := 5) (a₂ := 5) (b₁ := 3) (b₂ := 1)
        (by decide) (by decide) (by decide) (by decide) _ n),
    Fin.sum_univ_two, map_add,
    coeff_shift_mul_eq_finsum_prod (a₁ := 10) (a₂ := 10) (b₁ := 4) (b₂ := 2)
      (by decide) (by decide) (by decide) (by decide)
      (fun m ↦ by simpa using finsum_expand2_uSeries (k := 2) (by decide) m)
      (fun m ↦ by simpa using finsum_expand2_uSeries (k := 1) (by decide) m) 1 0 n,
    coeff_shift_mul_eq_finsum_prod (a₁ := 10) (a₂ := 10) (b₁ := 6) (b₂ := 8)
      (by decide) (by decide) (by decide) (by decide)
      (fun m ↦ by simpa using finsum_expand2_uSeries (k := 3) (by decide) m)
      (fun m ↦ by simpa using finsum_expand2_uSeries (k := 4) (by decide) m) (-1) 2 n]
  have hr0 := finsum_quad_eq_shift (Equiv.refl (ℤ × ℤ)) n
    (P₁ := fun z ↦ ((5 : ℕ) : ℤ) * (latticeEquiv2 (0, z)).1 ^ 2 + 3 * (latticeEquiv2 (0, z)).1 +
      (((5 : ℕ) : ℤ) * (latticeEquiv2 (0, z)).2 ^ 2 + 1 * (latticeEquiv2 (0, z)).2))
    (P₂ := fun z ↦ ((0 : ℕ) : ℤ) + (((10 : ℕ) : ℤ) * z.1 ^ 2 + 4 * z.1) +
      (((10 : ℕ) : ℤ) * z.2 ^ 2 + 2 * z.2))
    (S₁ := fun z ↦ ((latticeEquiv2 (0, z)).1.negOnePow : ℤ) * 1)
    (S₂ := fun z ↦ 1 * ((z.1.negOnePow : ℤ) * (z.2.negOnePow : ℤ)))
    (fun ⟨a, b⟩ ↦ by simp [latticeEquiv2]; ring)
    (fun ⟨a, b⟩ ↦ by simp [latticeEquiv2, Int.negOnePow_add, Units.val_mul])
  have hr1 := finsum_quad_eq_shift (signEquiv true true) n
    (P₁ := fun z ↦ ((5 : ℕ) : ℤ) * (latticeEquiv2 (1, z)).1 ^ 2 + 3 * (latticeEquiv2 (1, z)).1 +
      (((5 : ℕ) : ℤ) * (latticeEquiv2 (1, z)).2 ^ 2 + 1 * (latticeEquiv2 (1, z)).2))
    (P₂ := fun z ↦ ((2 : ℕ) : ℤ) + (((10 : ℕ) : ℤ) * z.1 ^ 2 + 6 * z.1) +
      (((10 : ℕ) : ℤ) * z.2 ^ 2 + 8 * z.2))
    (S₁ := fun z ↦ ((latticeEquiv2 (1, z)).1.negOnePow : ℤ) * 1)
    (S₂ := fun z ↦ (-1 : ℤ) * ((z.1.negOnePow : ℤ) * (z.2.negOnePow : ℤ)))
    (fun ⟨a, b⟩ ↦ by simp [latticeEquiv2, signEquiv]; ring)
    (fun ⟨a, b⟩ ↦ by
      simp only [latticeEquiv2, signEquiv, Equiv.coe_fn_mk, Fin.val_one, one_ne_zero, ↓reduceIte,
        Equiv.prodCongr_apply, Equiv.neg_apply, Prod.map_apply, mul_one]
      rw [show -a + -b - 1 = -(a + b + 1) by ring, Int.negOnePow_neg, Int.negOnePow_succ,
        Int.negOnePow_add, Units.val_neg, Units.val_mul]; ring)
  rw [hr0, hr1]

/-- Product identity `Y \varphi_5^2 = u_1 u_2 + q u_3 u_4`. -/
theorem seriesY_mul_phi5_sq :
    seriesY * phiSeries 5 ^ 2 = uSeries 1 * uSeries 2 + PowerSeries.X * uSeries 3 * uSeries 4 := by
  apply expand2_injective
  have hlhs : PowerSeries.expand 2 (by decide) (seriesY * phiSeries 5 ^ 2) =
      uDagSeries 3 * uSeries 1 := by
    rw [seriesY_def, uDagSeries_def, uSeries_def]
    simp only [map_mul, map_pow,
      qPochSeries_expand (-1) 1 (d := 5) (m := 2) (by decide) (by decide),
      qPochSeries_expand 1 2 (d := 5) (m := 2) (by decide) (by decide),
      qPochSeries_expand 1 3 (d := 5) (m := 2) (by decide) (by decide),
      qPochSeries_expand (-1) 4 (d := 5) (m := 2) (by decide) (by decide),
      phiSeries_expand (m := 5) (k := 2) (by decide) (by decide)]
    ring
  have hrhs : PowerSeries.expand 2 (by decide)
        (uSeries 1 * uSeries 2 + PowerSeries.X * uSeries 3 * uSeries 4) =
      PowerSeries.C 1 * PowerSeries.X ^ 0 *
          (PowerSeries.expand 2 (by decide) (uSeries 2) *
            PowerSeries.expand 2 (by decide) (uSeries 1)) +
        PowerSeries.C 1 * PowerSeries.X ^ 2 *
          (PowerSeries.expand 2 (by decide) (uSeries 3) *
            PowerSeries.expand 2 (by decide) (uSeries 4)) := by
    simp only [map_add, map_mul, PowerSeries.expand_X, map_one, pow_zero]; ring
  rw [hlhs, hrhs]; ext n
  rw [coeff_mul_eq_finsum_prod (a₁ := 5) (a₂ := 5) (b₁ := 3) (b₂ := 1)
      (by decide) (by decide) (by decide) (by decide)
      (finsum_uDagSeries (by decide)) (finsum_uSeries (by decide)) n,
    finsum_prod_reindex latticeEquiv2
      (hasFiniteSupport_quad_prod (a₁ := 5) (a₂ := 5) (b₁ := 3) (b₂ := 1)
        (by decide) (by decide) (by decide) (by decide) _ n),
    Fin.sum_univ_two, map_add,
    coeff_shift_mul_eq_finsum_prod (a₁ := 10) (a₂ := 10) (b₁ := 4) (b₂ := 2)
      (by decide) (by decide) (by decide) (by decide)
      (fun m ↦ by simpa using finsum_expand2_uSeries (k := 2) (by decide) m)
      (fun m ↦ by simpa using finsum_expand2_uSeries (k := 1) (by decide) m) 1 0 n,
    coeff_shift_mul_eq_finsum_prod (a₁ := 10) (a₂ := 10) (b₁ := 6) (b₂ := 8)
      (by decide) (by decide) (by decide) (by decide)
      (fun m ↦ by simpa using finsum_expand2_uSeries (k := 3) (by decide) m)
      (fun m ↦ by simpa using finsum_expand2_uSeries (k := 4) (by decide) m) 1 2 n]
  have hr0 := finsum_quad_eq_shift (Equiv.refl (ℤ × ℤ)) n
    (P₁ := fun z ↦ ((5 : ℕ) : ℤ) * (latticeEquiv2 (0, z)).1 ^ 2 + 3 * (latticeEquiv2 (0, z)).1 +
      (((5 : ℕ) : ℤ) * (latticeEquiv2 (0, z)).2 ^ 2 + 1 * (latticeEquiv2 (0, z)).2))
    (P₂ := fun z ↦ ((0 : ℕ) : ℤ) + (((10 : ℕ) : ℤ) * z.1 ^ 2 + 4 * z.1) +
      (((10 : ℕ) : ℤ) * z.2 ^ 2 + 2 * z.2))
    (S₁ := fun z ↦ (1 : ℤ) * ((latticeEquiv2 (0, z)).2.negOnePow : ℤ))
    (S₂ := fun z ↦ 1 * ((z.1.negOnePow : ℤ) * (z.2.negOnePow : ℤ)))
    (fun ⟨a, b⟩ ↦ by simp [latticeEquiv2]; ring)
    (fun ⟨a, b⟩ ↦ by
      simp only [latticeEquiv2, Equiv.refl_apply, Equiv.coe_fn_mk, Fin.val_zero, ↓reduceIte,
        one_mul]
      rw [sub_eq_add_neg, Int.negOnePow_add, Int.negOnePow_neg, Units.val_mul])
  have hr1 := finsum_quad_eq_shift (signEquiv true true) n
    (P₁ := fun z ↦ ((5 : ℕ) : ℤ) * (latticeEquiv2 (1, z)).1 ^ 2 + 3 * (latticeEquiv2 (1, z)).1 +
      (((5 : ℕ) : ℤ) * (latticeEquiv2 (1, z)).2 ^ 2 + 1 * (latticeEquiv2 (1, z)).2))
    (P₂ := fun z ↦ ((2 : ℕ) : ℤ) + (((10 : ℕ) : ℤ) * z.1 ^ 2 + 6 * z.1) +
      (((10 : ℕ) : ℤ) * z.2 ^ 2 + 8 * z.2))
    (S₁ := fun z ↦ (1 : ℤ) * ((latticeEquiv2 (1, z)).2.negOnePow : ℤ))
    (S₂ := fun z ↦ 1 * ((z.1.negOnePow : ℤ) * (z.2.negOnePow : ℤ)))
    (fun ⟨a, b⟩ ↦ by simp [latticeEquiv2, signEquiv]; ring)
    (fun ⟨a, b⟩ ↦ by
      simp only [latticeEquiv2, signEquiv, Equiv.coe_fn_mk, Fin.val_one, one_ne_zero, ↓reduceIte,
        Equiv.prodCongr_apply, Equiv.neg_apply, Prod.map_apply, one_mul]
      rw [show -a - -b = -a + b by ring, Int.negOnePow_add, Int.negOnePow_neg, Units.val_mul])
  rw [hr0, hr1]

/-- Identity `X \varphi_{10} = u_1 R`. -/
theorem seriesX_mul_phi10_eq : seriesX * phiSeries 10 = uSeries 1 * rogersR := by
  rw [seriesX_eq_rogersR, uSeries_def]; ring

/-- Identity `Y \varphi_{10} = u_3 R^{-1}`. -/
theorem seriesY_mul_phi10_eq : seriesY * phiSeries 10 = uSeries 3 * rogersRInv := by
  rw [seriesY_eq_rogersRInv, uSeries_def]; ring

/-- Scaled product identity `U_1 \Phi \mathcal{R} = U_1 U_2 - q^{10} U_3 U_4`. -/
theorem U1_mul_phiFactor_mul_rogersR10 :
    USeries 1 * phiFactor * rogersR10 =
      USeries 1 * USeries 2 - PowerSeries.X ^ 10 * USeries 3 * USeries 4 := by
  apply mul_right_cancel₀ (isUnit_phiSeries (m := 100) (by decide)).ne_zero
  have h1 : uSeries 1 * rogersR * phiSeries 5 ^ 2 =
      (uSeries 1 * uSeries 2 - PowerSeries.X * uSeries 3 * uSeries 4) * phiSeries 10 := by
    calc uSeries 1 * rogersR * phiSeries 5 ^ 2
        = (seriesX * phiSeries 10) * phiSeries 5 ^ 2 := by rw [← seriesX_mul_phi10_eq]
      _ = (seriesX * phiSeries 5 ^ 2) * phiSeries 10 := by ring
      _ = (uSeries 1 * uSeries 2 - PowerSeries.X * uSeries 3 * uSeries 4) * phiSeries 10 := by
            rw [seriesX_mul_phi5_sq]
  have h2 := congrArg (PowerSeries.expand 10 (by decide)) h1
  simp only [map_mul, map_sub, map_pow, PowerSeries.expand_X, ← USeries_def, ← rogersR10_def,
    phiSeries_expand (m := 5) (k := 10) (by decide) (by decide),
    phiSeries_expand (m := 10) (k := 10) (by decide) (by decide)] at h2
  calc USeries 1 * phiFactor * rogersR10 * phiSeries 100
      = USeries 1 * rogersR10 * (phiFactor * phiSeries 100) := by ring
    _ = USeries 1 * rogersR10 * phiSeries 50 ^ 2 := by rw [phiFactor_mul_phi100]
    _ = (USeries 1 * USeries 2 - PowerSeries.X ^ 10 * USeries 3 * USeries 4) * phiSeries 100 := h2

/-- Scaled product identity `U_3 \Phi \mathcal{R}^{-1} = U_1 U_2 + q^{10} U_3 U_4`. -/
theorem U3_mul_phiFactor_mul_rogersR10Inv :
    USeries 3 * phiFactor * rogersR10Inv =
      USeries 1 * USeries 2 + PowerSeries.X ^ 10 * USeries 3 * USeries 4 := by
  apply mul_right_cancel₀ (isUnit_phiSeries (m := 100) (by decide)).ne_zero
  have h1 : uSeries 3 * rogersRInv * phiSeries 5 ^ 2 =
      (uSeries 1 * uSeries 2 + PowerSeries.X * uSeries 3 * uSeries 4) * phiSeries 10 := by
    calc uSeries 3 * rogersRInv * phiSeries 5 ^ 2
        = (seriesY * phiSeries 10) * phiSeries 5 ^ 2 := by rw [← seriesY_mul_phi10_eq]
      _ = (seriesY * phiSeries 5 ^ 2) * phiSeries 10 := by ring
      _ = (uSeries 1 * uSeries 2 + PowerSeries.X * uSeries 3 * uSeries 4) * phiSeries 10 := by
            rw [seriesY_mul_phi5_sq]
  have h2 := congrArg (PowerSeries.expand 10 (by decide)) h1
  simp only [map_mul, map_add, map_pow, PowerSeries.expand_X, ← USeries_def, ← rogersR10Inv_def,
    phiSeries_expand (m := 5) (k := 10) (by decide) (by decide),
    phiSeries_expand (m := 10) (k := 10) (by decide) (by decide)] at h2
  calc USeries 3 * phiFactor * rogersR10Inv * phiSeries 100
      = USeries 3 * rogersR10Inv * (phiFactor * phiSeries 100) := by ring
    _ = USeries 3 * rogersR10Inv * phiSeries 50 ^ 2 := by rw [phiFactor_mul_phi100]
    _ = (USeries 1 * USeries 2 + PowerSeries.X ^ 10 * USeries 3 * USeries 4) * phiSeries 100 := h2

/-- Fundamental algebraic relation among `U_1, U_2, U_3, U_4` eliminating `\Phi, \mathcal{R}`. -/
theorem U_fundamental_relation :
    USeries 1 ^ 3 * USeries 4 ^ 2 *
        (USeries 1 * USeries 2 + PowerSeries.X ^ 10 * USeries 3 * USeries 4) -
      USeries 2 ^ 2 * USeries 3 ^ 3 *
        (USeries 1 * USeries 2 - PowerSeries.X ^ 10 * USeries 3 * USeries 4) = 0 := by
  rw [← U3_mul_phiFactor_mul_rogersR10Inv, ← U1_mul_phiFactor_mul_rogersR10]
  have hR := rogersR10_mul_U2_U3
  have hRinv : rogersR10Inv * (USeries 1 * USeries 4) = USeries 2 * USeries 3 := by
    calc rogersR10Inv * (USeries 1 * USeries 4)
        = rogersR10Inv * (rogersR10 * (USeries 2 * USeries 3)) := by rw [hR]
      _ = (rogersR10Inv * rogersR10) * (USeries 2 * USeries 3) := by ring
      _ = USeries 2 * USeries 3 := by rw [rogersR10Inv_mul_rogersR10, one_mul]
  calc USeries 1 ^ 3 * USeries 4 ^ 2 * (USeries 3 * phiFactor * rogersR10Inv) -
        USeries 2 ^ 2 * USeries 3 ^ 3 * (USeries 1 * phiFactor * rogersR10)
      = USeries 1 ^ 2 * USeries 4 * USeries 3 * phiFactor *
          (rogersR10Inv * (USeries 1 * USeries 4)) -
        USeries 2 * USeries 3 ^ 2 * USeries 1 * phiFactor *
          (rogersR10 * (USeries 2 * USeries 3)) := by ring
    _ = USeries 1 ^ 2 * USeries 4 * USeries 3 * phiFactor * (USeries 2 * USeries 3) -
        USeries 2 * USeries 3 ^ 2 * USeries 1 * phiFactor * (USeries 1 * USeries 4) := by
          rw [hRinv, hR]
    _ = 0 := by ring

end Papers.arxiv_2401_07956
