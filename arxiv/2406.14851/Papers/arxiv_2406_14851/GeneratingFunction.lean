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

public import Papers.arxiv_2406_14851.Basic
public import PaperLib.NumberTheory.QSeries.Lebesgue

import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# Generating Functions and First Proof of the Bipartition Recurrence

Formalization of Section 2.2 (and the generating-series proof of Theorem 1.1) of Yen-Chi Roger Lin
and Shu-Yen Pan, *A Recursive Relation for Bipartition Numbers* (`arXiv:2406.14851v1`):

- **Bipartition generating power series**: `bipartitionSeries R` ($\sum_{n=0}^{\infty} p_2(n) X^n$)
  and `bipartitionSeries_eq_partitionSeries_sq` ($= (\sum_{n=0}^{\infty} p(n) X^n)^2$).
- **Euler's distinct/odd partition generating-series bridge**:
  `powerSeriesMk_card_distincts_eq_mk_odds`, `tprod_one_add_X_pow_succ_eq_powerSeriesMk_distincts`,
  `tprod_one_add_X_pow_succ_eq_powerSeriesMk_odds`,
  `powerSeriesMk_card_odds_mul_tprod_one_sub_odd`, and
  `powerSeriesMk_card_odds_eq_tprod_ringInverse`.
- **Theta-product identity (Lemma 2.1, `\label{0204}`)**:
  $\sum_{n \in \mathbb{Z}} (-1)^n X^{n^2} = \prod_{k=1}^{\infty} \frac{(1 - X^k)^2}{1 - X^{2k}}$
  proved via Jacobi's triple product identity and Euler's distinct/odd partition identity in
  denominator-free, `Ring.inverse`, and termwise infinite-product forms.
- **First proof of the quadratic recurrence (Theorem 1.1)**:
  `bipartitionSeries_mul_rescale_neg_one_ramanujanPhi`, the bilateral identity
  `finsum_negOnePow_smul_bipartitionCountInt_sub_sq`, `bipartitionCount_recurrence_firstProof`, and
  the bounded `Finset.Icc` recurrence `bipartitionCount_eq_halfPartitionCount_add_sum_Icc`.

## Main declarations

- `bipartitionSeries`, `bipartitionSeries_eq_partitionSeries_sq`.
- `powerSeriesMk_card_distincts_eq_mk_odds`,
  `tprod_one_add_X_pow_succ_eq_powerSeriesMk_distincts`,
  `tprod_one_add_X_pow_succ_eq_powerSeriesMk_odds`,
  `powerSeriesMk_card_odds_mul_tprod_one_sub_odd`,
  `powerSeriesMk_card_odds_eq_tprod_ringInverse`.
- `rescale_neg_one_ramanujanPhi_mul_expand_two_pentagonalSeries`,
  `rescale_neg_one_ramanujanPhi_eq_pentagonalSeries_sq_mul_inverse`,
  `tsum_negOnePow_smul_X_pow_sq_eq_tprod_mul_inverse`,
  `tsum_negOnePow_smul_X_pow_sq_eq_tprod_div_one_add`,
  `tsum_negOnePow_smul_X_pow_sq_eq_tprod_termwise`.
- `bipartitionSeries_mul_rescale_neg_one_ramanujanPhi`,
  `finsum_negOnePow_smul_bipartitionCountInt_sub_sq`,
  `sum_Icc_negOnePow_bipartitionCountInt_sub_sq`,
  `bipartitionCount_recurrence_firstProof`,
  `bipartitionCount_eq_halfPartitionCount_add_sum_Icc`.

## Source correspondence

Source file: `bipartition.tex` (`arXiv:2406.14851v1`), Section 1 and
Section 2.2:

- Section 1 (`\label{0101}`, lines 47–52) & Section 2.2 (lines 140–160):
  `bipartitionSeries`, `bipartitionSeries_eq_partitionSeries_sq`,
  `bipartitionSeries_mul_rescale_neg_one_ramanujanPhi`,
  `finsum_negOnePow_smul_bipartitionCountInt_sub_sq`,
  `bipartitionCount_recurrence_firstProof`,
  `bipartitionCount_eq_halfPartitionCount_add_sum_Icc`.
- Section 2.2 (`\label{0204}`, lines 94–138):
  `tprod_one_add_X_pow_succ_eq_powerSeriesMk_distincts`,
  `powerSeriesMk_card_distincts_eq_mk_odds`,
  `tprod_one_add_X_pow_succ_eq_powerSeriesMk_odds`,
  `powerSeriesMk_card_odds_mul_tprod_one_sub_odd`,
  `powerSeriesMk_card_odds_eq_tprod_ringInverse`,
  `rescale_neg_one_ramanujanPhi_mul_expand_two_pentagonalSeries`,
  `rescale_neg_one_ramanujanPhi_eq_pentagonalSeries_sq_mul_inverse`,
  `tsum_negOnePow_smul_X_pow_sq_eq_tprod_mul_inverse`,
  `tsum_negOnePow_smul_X_pow_sq_eq_tprod_div_one_add`,
  `tsum_negOnePow_smul_X_pow_sq_eq_tprod_termwise`.
-/

public section

namespace Papers.arxiv_2406_14851

open PowerSeries
open scoped Finset PowerSeries PowerSeries.WithPiTopology

/-! ### Bipartition Generating Series -/

section BipartitionSeries

/-- Formal generating power series $\sum_{n=0}^{\infty} p_2(n) X^n$ of the bipartition numbers
over a semiring `R`. -/
noncomputable def bipartitionSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (bipartitionCount n : R)

/-- Definitional expansion of `bipartitionSeries`. -/
theorem bipartitionSeries_def (R : Type*) [Semiring R] :
    bipartitionSeries R = PowerSeries.mk fun n ↦ (bipartitionCount n : R) := by
  rfl

@[simp, grind =]
theorem coeff_bipartitionSeries (R : Type*) [Semiring R] (n : ℕ) :
    coeff n (bipartitionSeries R) = (bipartitionCount n : R) :=
  coeff_mk n _

@[simp, grind =]
theorem constantCoeff_bipartitionSeries (R : Type*) [Semiring R] :
    constantCoeff (bipartitionSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_bipartitionSeries, bipartitionCount_zero,
    Nat.cast_one]

@[simp]
theorem map_bipartitionSeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    map φ (bipartitionSeries R) = bipartitionSeries S := by
  ext n
  simp

/-- The bipartition generating series equals the square of the ordinary partition generating
series: $\sum_{n=0}^{\infty} p_2(n) X^n = (\sum_{n=0}^{\infty} p(n) X^n)^2$. -/
theorem bipartitionSeries_eq_partitionSeries_sq (R : Type*) [Semiring R] :
    bipartitionSeries R = Nat.Partition.partitionSeries R ^ 2 := by
  ext n
  rw [sq, coeff_mul, coeff_bipartitionSeries, bipartitionCount_eq_sum_antidiagonal,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Nat.Partition.coeff_partitionSeries, Nat.Partition.coeff_partitionSeries,
    ← partitionCount_def, ← partitionCount_def, Nat.cast_mul]

end BipartitionSeries

/-! ### Euler's Distinct/Odd Partition Generating-Series Bridge -/

section EulerPartitionBridge

/-- Equality of formal generating series for partitions into distinct parts and partitions into
odd parts, from Euler's partition theorem (`Nat.Partition.card_odds_eq_card_distincts`). -/
theorem powerSeriesMk_card_distincts_eq_mk_odds (R : Type*) [Semiring R] :
    (PowerSeries.mk fun n ↦ (#(Nat.Partition.distincts n) : R)) =
      PowerSeries.mk fun n ↦ (#(Nat.Partition.odds n) : R) := by
  ext n
  simp [Nat.Partition.card_odds_eq_card_distincts]

/-- Infinite product expansion $\prod_{k=0}^\infty (1 + X^{k+1}) = \sum_{n=0}^\infty p_d(n) X^n$
in `R⟦X⟧`. -/
theorem tprod_one_add_X_pow_succ_eq_powerSeriesMk_distincts
    (R : Type*) [CommSemiring R] [TopologicalSpace R] [T2Space R] :
    (∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (k + 1))) =
      PowerSeries.mk fun n ↦ (#(Nat.Partition.distincts n) : R) := by
  have hcr := Nat.Partition.powerSeriesMk_card_countRestricted_eq_tprod R (m := 2) (by decide)
  have hmk : (PowerSeries.mk fun n ↦ (#(Nat.Partition.countRestricted n 2) : R)) =
      PowerSeries.mk fun n ↦ (#(Nat.Partition.distincts n) : R) := by
    ext n
    simp [Nat.Partition.countRestricted_two]
  rw [← hmk, hcr]
  congr 1
  funext k
  rw [Finset.sum_range_succ, Finset.sum_range_one, mul_zero, pow_zero, mul_one]

/-- Infinite product expansion $\prod_{k=0}^\infty (1 + X^{k+1}) = \sum_{n=0}^\infty p_o(n) X^n$
in `R⟦X⟧`. -/
theorem tprod_one_add_X_pow_succ_eq_powerSeriesMk_odds
    (R : Type*) [CommSemiring R] [TopologicalSpace R] [T2Space R] :
    (∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (k + 1))) =
      PowerSeries.mk fun n ↦ (#(Nat.Partition.odds n) : R) :=
  (tprod_one_add_X_pow_succ_eq_powerSeriesMk_distincts R).trans
    (powerSeriesMk_card_distincts_eq_mk_odds R)

/-- Reciprocity between the generating series of odd-part partitions and $(X; X^2)_\infty$. -/
theorem powerSeriesMk_card_odds_mul_tprod_one_sub_odd
    (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    (PowerSeries.mk fun n ↦ (#(Nat.Partition.odds n) : R)) *
        (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (2 * k + 1))) = 1 := by
  rw [← tprod_one_add_X_pow_succ_eq_powerSeriesMk_odds R]
  exact tprod_one_add_succ_mul_tprod_one_sub_odd

end EulerPartitionBridge

/-! ### Theta-Product Identity (Lemma 2.1, `\label{0204}`) -/

section ThetaProductLemma

private lemma X_pow_dvd_one_sub_X_pow_sub_one {R : Type*} [CommRing R] {f d : ℕ}
    (hf : d + 1 ≤ f) : X ^ (d + 1) ∣ (1 - (X : R⟦X⟧) ^ f) - 1 := by
  rw [sub_sub_cancel_left]
  exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) hf)

private lemma isUnit_one_sub_X_pow {R : Type*} [CommRing R] {f : ℕ} (hf : 1 ≤ f) :
    IsUnit (1 - (X : R⟦X⟧) ^ f) := by
  rw [isUnit_iff_constantCoeff, map_sub, map_one, map_pow, constantCoeff_X,
    zero_pow (by omega), sub_zero]
  exact isUnit_one

private lemma X_pow_dvd_ringInverse_one_sub_X_pow_sub_one {R : Type*} [CommRing R] {f d : ℕ}
    (hf : d + 1 ≤ f) :
    X ^ (d + 1) ∣ Ring.inverse (1 - (X : R⟦X⟧) ^ f) - 1 := by
  have hu : IsUnit (1 - (X : R⟦X⟧) ^ f) := isUnit_one_sub_X_pow (by omega)
  have hfac : Ring.inverse (1 - (X : R⟦X⟧) ^ f) - 1 =
      -(Ring.inverse (1 - (X : R⟦X⟧) ^ f) * ((1 - (X : R⟦X⟧) ^ f) - 1)) := by
    rw [mul_sub, mul_one, Ring.inverse_mul_cancel _ hu]
    ring
  rw [hfac]
  exact dvd_neg.mpr (dvd_mul_of_dvd_right (X_pow_dvd_one_sub_X_pow_sub_one hf) _)

private lemma tprod_ringInverse_one_sub_X_pow_linear
    (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    {c b : ℕ} (hc : 1 ≤ c) (hb : 1 ≤ b)
    (hu : IsUnit (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (c * k + b)))) :
    (∏' k : ℕ, Ring.inverse (1 - (X : R⟦X⟧) ^ (c * k + b))) =
      Ring.inverse (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (c * k + b))) := by
  have hmul : (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (c * k + b))) *
      (∏' k : ℕ, Ring.inverse (1 - (X : R⟦X⟧) ^ (c * k + b))) = 1 := by
    rw [tprod_mul_tprod]
    · have h1 : (fun k : ℕ ↦ (1 - (X : R⟦X⟧) ^ (c * k + b)) *
          Ring.inverse (1 - (X : R⟦X⟧) ^ (c * k + b))) = fun _ ↦ (1 : R⟦X⟧) := by
        funext k
        exact Ring.mul_inverse_cancel _ (isUnit_one_sub_X_pow (by omega))
      rw [h1, tprod_one]
    · exact fun d ↦ ⟨d + 1, fun k hk ↦ by
        have hle := Nat.le_mul_of_pos_left k hc
        exact X_pow_dvd_one_sub_X_pow_sub_one (by omega)⟩
    · exact fun d ↦ ⟨d + 1, fun k hk ↦ by
        have hle := Nat.le_mul_of_pos_left k hc
        exact X_pow_dvd_ringInverse_one_sub_X_pow_sub_one (by omega)⟩
  have h := congrArg (Ring.inverse (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (c * k + b))) * ·) hmul
  rwa [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul, mul_one] at h

/-- Inverse-product identity for the generating series of odd-part partitions:
$\sum_{n=0}^\infty p_{\mathrm{o}}(n) X^n = \prod_{k=0}^\infty (1 - X^{2k+1})^{-1}$. -/
theorem powerSeriesMk_card_odds_eq_tprod_ringInverse
    (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    (PowerSeries.mk fun n ↦ (#(Nat.Partition.odds n) : R)) =
      ∏' k : ℕ, Ring.inverse (1 - (X : R⟦X⟧) ^ (2 * k + 1)) := by
  have hmul := powerSeriesMk_card_odds_mul_tprod_one_sub_odd R
  have hu : IsUnit (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (2 * k + 1))) :=
    IsUnit.of_mul_eq_one_right _ hmul
  have hinv : (PowerSeries.mk fun n ↦ (#(Nat.Partition.odds n) : R)) =
      Ring.inverse (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (2 * k + 1))) := by
    have h := congrArg (· * Ring.inverse (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (2 * k + 1)))) hmul
    rwa [mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one, one_mul] at h
  exact hinv.trans (tprod_ringInverse_one_sub_X_pow_linear R (by decide) (by decide) hu).symm

/-- Denominator-free theta-product identity:
$\varphi(-X) (X^2; X^2)_\infty = (X; X)_\infty^2$ in `R⟦X⟧`. -/
theorem rescale_neg_one_ramanujanPhi_mul_expand_two_pentagonalSeries
    (R : Type*) [CommRing R] :
    rescale (-1) (ramanujanPhi R) * expand 2 (NeZero.ne 2) (pentagonalSeries R) =
      pentagonalSeries R ^ 2 := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  rw [rescale_neg_one_ramanujanPhi_eq_tprod]
  conv_rhs => rw [← tprod_one_sub_odd_mul_expand_two (R := R)]
  ring

/-- Inverse-product form of the theta-product identity:
$\varphi(-X) = (X; X)_\infty^2 \cdot (X^2; X^2)_\infty^{-1}$ in `R⟦X⟧`. -/
theorem rescale_neg_one_ramanujanPhi_eq_pentagonalSeries_sq_mul_inverse
    (R : Type*) [CommRing R] :
    rescale (-1) (ramanujanPhi R) =
      pentagonalSeries R ^ 2 * Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R)) := by
  have hu : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) :=
    isUnit_expand_pentagonalSeries R (NeZero.ne 2)
  exact (Ring.eq_mul_inverse_iff_mul_eq _ _ _ hu).mpr
    (rescale_neg_one_ramanujanPhi_mul_expand_two_pentagonalSeries R)

/-- Infinite-product quotient form of the theta-product identity in `R⟦X⟧`. -/
theorem tsum_negOnePow_smul_X_pow_sq_eq_tprod_mul_inverse
    (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    ∑' n : ℤ, n.negOnePow • (X : R⟦X⟧) ^ n.natAbs ^ 2 =
      (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (k + 1))) ^ 2 *
        Ring.inverse (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (2 * (k + 1)))) := by
  rw [(hasSum_rescale_neg_one_ramanujanPhi (R := R)).tsum_eq,
    WithPiTopology.tprod_one_sub_X_pow R,
    ← expand_pentagonalSeries_eq_tprod (R := R) (NeZero.ne 2)]
  exact rescale_neg_one_ramanujanPhi_eq_pentagonalSeries_sq_mul_inverse R

private lemma tprod_one_sub_odd_eq_tprod_ringInverse_one_add
    (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (2 * k + 1))) =
      ∏' k : ℕ, Ring.inverse (1 + (X : R⟦X⟧) ^ (k + 1)) := by
  have hmul : (∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (k + 1))) *
      (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (2 * k + 1))) = 1 := by
    rw [tprod_one_add_X_pow_succ_eq_powerSeriesMk_odds R]
    exact powerSeriesMk_card_odds_mul_tprod_one_sub_odd R
  have isUnit_one_add : ∀ k : ℕ, IsUnit (1 + (X : R⟦X⟧) ^ (k + 1)) := fun k ↦ by
    rw [isUnit_iff_constantCoeff, map_add, map_one, map_pow, constantCoeff_X,
      zero_pow (by omega), add_zero]
    exact isUnit_one
  have hdiv : ∀ {d k : ℕ}, d + 1 ≤ k + 1 →
      X ^ (d + 1) ∣ Ring.inverse (1 + (X : R⟦X⟧) ^ (k + 1)) - 1 := by
    intro d k hk
    have hu := isUnit_one_add k
    have hfac : Ring.inverse (1 + (X : R⟦X⟧) ^ (k + 1)) - 1 =
        -(Ring.inverse (1 + (X : R⟦X⟧) ^ (k + 1)) * ((1 + (X : R⟦X⟧) ^ (k + 1)) - 1)) := by
      rw [mul_sub, mul_one, Ring.inverse_mul_cancel _ hu]
      ring
    rw [hfac, add_sub_cancel_left]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow (X : R⟦X⟧) hk) _)
  have hinv_prod : (∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (k + 1))) *
      (∏' k : ℕ, Ring.inverse (1 + (X : R⟦X⟧) ^ (k + 1))) = 1 := by
    rw [tprod_mul_tprod]
    · have h1 : (fun k : ℕ ↦ (1 + (X : R⟦X⟧) ^ (k + 1)) *
          Ring.inverse (1 + (X : R⟦X⟧) ^ (k + 1))) = fun _ ↦ (1 : R⟦X⟧) := funext fun k ↦
        Ring.mul_inverse_cancel _ (isUnit_one_add k)
      rw [h1, tprod_one]
    · exact fun d ↦ ⟨d, fun k hk ↦ by
        rw [add_sub_cancel_left]
        exact pow_dvd_pow (X : R⟦X⟧) (by omega)⟩
    · exact fun d ↦ ⟨d, fun k hk ↦ hdiv (by omega)⟩
  have hu : IsUnit (∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (k + 1))) :=
    isUnit_iff_exists_inv.mpr ⟨_, hmul⟩
  exact hu.mul_left_cancel (hmul.trans hinv_prod.symm)

/-- Alternating quotient-product identity via Euler's distinct/odd partition theorem:
$\sum_{n \in \mathbb{Z}} (-1)^n X^{n^2} = \prod_{k=0}^\infty \frac{1 - X^{k+1}}{1 + X^{k+1}}$. -/
theorem tsum_negOnePow_smul_X_pow_sq_eq_tprod_div_one_add
    (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    ∑' n : ℤ, n.negOnePow • (X : R⟦X⟧) ^ n.natAbs ^ 2 =
      ∏' k : ℕ, ((1 - (X : R⟦X⟧) ^ (k + 1)) * Ring.inverse (1 + (X : R⟦X⟧) ^ (k + 1))) := by
  have hisUnit : ∀ k : ℕ, IsUnit (1 + (X : R⟦X⟧) ^ (k + 1)) := fun k ↦ by
    rw [isUnit_iff_constantCoeff, map_add, map_one, map_pow, constantCoeff_X,
      zero_pow (by omega), add_zero]
    exact isUnit_one
  have hstep : rescale (-1) (ramanujanPhi R) =
      pentagonalSeries R * (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (2 * k + 1))) := by
    rw [rescale_neg_one_ramanujanPhi_eq_tprod, sq, mul_assoc,
      tprod_one_sub_odd_mul_expand_two (R := R), mul_comm]
  rw [(hasSum_rescale_neg_one_ramanujanPhi (R := R)).tsum_eq, hstep,
    ← WithPiTopology.tprod_one_sub_X_pow R, tprod_one_sub_odd_eq_tprod_ringInverse_one_add R,
    tprod_mul_tprod]
  · exact fun d ↦ ⟨d + 1, fun k hk ↦ X_pow_dvd_one_sub_X_pow_sub_one (by omega)⟩
  · refine fun d ↦ ⟨d, fun k hk ↦ ?_⟩
    have hu := hisUnit k
    have hfac : Ring.inverse (1 + (X : R⟦X⟧) ^ (k + 1)) - 1 =
        -(Ring.inverse (1 + (X : R⟦X⟧) ^ (k + 1)) * ((1 + (X : R⟦X⟧) ^ (k + 1)) - 1)) := by
      rw [mul_sub, mul_one, Ring.inverse_mul_cancel _ hu]
      ring
    rw [hfac, add_sub_cancel_left]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow (X : R⟦X⟧) (by omega)) _)

/-- Termwise infinite-product form of the theta-product identity:
$\sum_{n \in \mathbb{Z}} (-1)^n X^{n^2} =
\prod_{k=0}^\infty \frac{(1 - X^{k+1})^2}{1 - X^{2(k+1)}}$. -/
theorem tsum_negOnePow_smul_X_pow_sq_eq_tprod_termwise
    (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    ∑' n : ℤ, n.negOnePow • (X : R⟦X⟧) ^ n.natAbs ^ 2 =
      ∏' k : ℕ,
        ((1 - (X : R⟦X⟧) ^ (k + 1)) ^ 2 * Ring.inverse (1 - (X : R⟦X⟧) ^ (2 * (k + 1)))) := by
  rw [tsum_negOnePow_smul_X_pow_sq_eq_tprod_div_one_add]
  congr 1
  funext k
  have hu2 : IsUnit (1 + (X : R⟦X⟧) ^ (k + 1)) := by
    rw [isUnit_iff_constantCoeff, map_add, map_one, map_pow, constantCoeff_X,
      zero_pow (by omega), add_zero]
    exact isUnit_one
  have hprod : (1 - (X : R⟦X⟧) ^ (k + 1)) * (1 + (X : R⟦X⟧) ^ (k + 1)) =
      1 - (X : R⟦X⟧) ^ (2 * (k + 1)) := by
    rw [two_mul, pow_add]
    ring
  have hu12 : IsUnit (1 - (X : R⟦X⟧) ^ (2 * (k + 1))) := isUnit_one_sub_X_pow (by omega)
  have hinv_eq : (1 - (X : R⟦X⟧) ^ (k + 1)) * Ring.inverse (1 - (X : R⟦X⟧) ^ (2 * (k + 1))) =
      Ring.inverse (1 + (X : R⟦X⟧) ^ (k + 1)) := by
    apply hu2.mul_left_cancel
    calc
      (1 + (X : R⟦X⟧) ^ (k + 1)) *
          ((1 - (X : R⟦X⟧) ^ (k + 1)) * Ring.inverse (1 - (X : R⟦X⟧) ^ (2 * (k + 1))))
          = ((1 - (X : R⟦X⟧) ^ (k + 1)) * (1 + (X : R⟦X⟧) ^ (k + 1))) *
              Ring.inverse (1 - (X : R⟦X⟧) ^ (2 * (k + 1))) := by ring
      _ = 1 := by rw [hprod, Ring.mul_inverse_cancel _ hu12]
      _ = (1 + (X : R⟦X⟧) ^ (k + 1)) * Ring.inverse (1 + (X : R⟦X⟧) ^ (k + 1)) :=
          (Ring.mul_inverse_cancel _ hu2).symm
  rw [sq, mul_assoc, hinv_eq]

end ThetaProductLemma

/-! ### First Proof of the Quadratic Bipartition Recurrence -/

section BipartitionRecurrence

/-- Generating-series product identity:
$\bigl(\sum_{n=0}^{\infty} p_2(n) X^n\bigr) \varphi(-X) = \sum_{n=0}^{\infty} p(n) X^{2n}$. -/
theorem bipartitionSeries_mul_rescale_neg_one_ramanujanPhi (R : Type*) [CommRing R] :
    bipartitionSeries R * rescale (-1) (ramanujanPhi R) =
      expand 2 (NeZero.ne 2) (Nat.Partition.partitionSeries R) := by
  have hu : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) :=
    isUnit_expand_pentagonalSeries R (NeZero.ne 2)
  refine hu.mul_right_cancel ?_
  have hL :
      (bipartitionSeries R * rescale (-1) (ramanujanPhi R)) *
          expand 2 (NeZero.ne 2) (pentagonalSeries R) = 1 := by
    rw [bipartitionSeries_eq_partitionSeries_sq, mul_assoc,
      rescale_neg_one_ramanujanPhi_mul_expand_two_pentagonalSeries, ← mul_pow,
      Nat.Partition.partitionSeries_mul_pentagonalSeries, one_pow]
  have hR :
      expand 2 (NeZero.ne 2) (Nat.Partition.partitionSeries R) *
          expand 2 (NeZero.ne 2) (pentagonalSeries R) = 1 := by
    rw [← map_mul, Nat.Partition.partitionSeries_mul_pentagonalSeries, map_one]
  exact hL.trans hR.symm

/-- Bilateral signed convolution identity for bipartition numbers:
$\sum_{k \in \mathbb{Z}} (-1)^k p_2(n - k^2) = p(n / 2)$. -/
theorem finsum_negOnePow_smul_bipartitionCountInt_sub_sq (n : ℕ) :
    ∑ᶠ k : ℤ, k.negOnePow • (bipartitionCountInt ((n : ℤ) - k ^ 2) : ℤ) =
      (halfPartitionCount n : ℤ) := by
  have hcoeff := congrArg (coeff n) (bipartitionSeries_mul_rescale_neg_one_ramanujanPhi ℤ)
  rw [coeff_mul_rescale_neg_one_ramanujanPhi] at hcoeff
  have hL :
      (∑ᶠ k : ℤ,
          k.negOnePow • Int.extendZero (fun m ↦ coeff m (bipartitionSeries ℤ)) ((n : ℤ) - k ^ 2)) =
        ∑ᶠ k : ℤ, k.negOnePow • (bipartitionCountInt ((n : ℤ) - k ^ 2) : ℤ) := by
    congr 1
    funext k
    simp_rw [coeff_bipartitionSeries]
    rw [← Int.natCast_extendZero, ← bipartitionCountInt_def]
  have hR : coeff n (expand 2 (NeZero.ne 2) (Nat.Partition.partitionSeries ℤ)) =
      (halfPartitionCount n : ℤ) := by
    rw [coeff_expand]
    by_cases h2 : 2 ∣ n
    · have hev : Even n := even_iff_two_dvd.mpr h2
      rw [ite_eq_left h2, Nat.Partition.coeff_partitionSeries,
        halfPartitionCount_eq_of_even hev, partitionCount_def]
    · have hodd : Odd n := Nat.not_even_iff_odd.mp (even_iff_two_dvd.not.mpr h2)
      rw [ite_eq_right h2, halfPartitionCount_eq_zero_of_odd hodd, Nat.cast_zero]
  exact hL.symm.trans (hcoeff.trans hR)

/-- Bounded `Finset.Icc (-n) n` form of the bilateral signed convolution identity for bipartition
numbers. -/
theorem sum_Icc_negOnePow_bipartitionCountInt_sub_sq (n : ℕ) :
    ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        k.negOnePow • (bipartitionCountInt ((n : ℤ) - k ^ 2) : ℤ) =
      (halfPartitionCount n : ℤ) := by
  rw [← finsum_negOnePow_smul_bipartitionCountInt_sub_sq n]
  symm
  refine Int.finsum_eq_sum_Icc_symm fun k hk ↦ ?_
  have hsq : (n : ℤ) < k ^ 2 := by
    have habs : (n : ℤ) < |k| := hk
    nlinarith [abs_nonneg k, sq_abs k]
  rw [bipartitionCountInt_of_neg (by omega), Nat.cast_zero, smul_zero]

private lemma finsum_bipartitionCountInt_sub_sq_eq_sum_Icc (n : ℕ) :
    (∑ᶠ k : ℤ,
        if k = 0 then (0 : ℤ)
        else Int.negOnePow (k - 1) * (bipartitionCountInt ((n : ℤ) - k ^ 2) : ℤ)) =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        if k = 0 then (0 : ℤ)
        else Int.negOnePow (k - 1) * (bipartitionCountInt ((n : ℤ) - k ^ 2) : ℤ) := by
  refine Int.finsum_eq_sum_Icc_symm fun k hk ↦ ?_
  have hsq : (n : ℤ) < k ^ 2 := by nlinarith [abs_nonneg k, sq_abs k]
  rw [bipartitionCountInt_of_neg (by omega), Nat.cast_zero, mul_zero, ite_self]

/-- **Quadratic recurrence for bipartition numbers (first proof, generating-series method)**:
for every $n \ge 0$,
$p_2(n) = p(n / 2) + \sum_{k \in \mathbb{Z} \setminus \{0\}} (-1)^{k - 1} p_2(n - k^2)$. -/
theorem bipartitionCount_recurrence_firstProof (n : ℕ) :
    (bipartitionCount n : ℤ) =
      (halfPartitionCount n : ℤ) +
        ∑ᶠ k : ℤ,
          if k = 0 then 0
          else Int.negOnePow (k - 1) * (bipartitionCountInt ((n : ℤ) - k ^ 2) : ℤ) := by
  have hsum := sum_Icc_negOnePow_bipartitionCountInt_sub_sq n
  have h0mem : (0 : ℤ) ∈ Finset.Icc (-(n : ℤ)) n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← Finset.add_sum_erase _ _ h0mem] at hsum
  have h0term : (0 : ℤ).negOnePow • (bipartitionCountInt ((n : ℤ) - (0 : ℤ) ^ 2) : ℤ) =
      (bipartitionCount n : ℤ) := by
    simp
  rw [h0term] at hsum
  have herase :
      ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).erase 0,
          k.negOnePow • (bipartitionCountInt ((n : ℤ) - k ^ 2) : ℤ) =
        -∑ᶠ k : ℤ,
          if k = 0 then (0 : ℤ)
          else Int.negOnePow (k - 1) * (bipartitionCountInt ((n : ℤ) - k ^ 2) : ℤ) := by
    rw [finsum_bipartitionCountInt_sub_sq_eq_sum_Icc n, ← Finset.add_sum_erase _ _ h0mem,
      ite_eq_left rfl, zero_add, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
    have hpow : (Int.negOnePow (k - 1) : ℤ) = -(k.negOnePow : ℤ) := by
      rw [Int.negOnePow_sub, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one]
      ring
    rw [ite_eq_right hk0, hpow, neg_mul, neg_neg, Units.smul_def, smul_eq_mul]
  rw [herase] at hsum
  omega

/-- Finite `Finset.Icc (-n) n` form of the quadratic recurrence for bipartition numbers:
for every $n \ge 0$,
$p_2(n) = p(n / 2) + \sum_{k \in [-n, n] \setminus \{0\}, k^2 \le n} (-1)^{k - 1} p_2(n - k^2)$. -/
theorem bipartitionCount_eq_halfPartitionCount_add_sum_Icc (n : ℕ) :
    (bipartitionCount n : ℤ) =
      (halfPartitionCount n : ℤ) +
        ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun k : ℤ ↦ k ≠ 0 ∧ k ^ 2 ≤ (n : ℤ)),
          Int.negOnePow (k - 1) * (bipartitionCount (n - k.natAbs ^ 2) : ℤ) := by
  rw [bipartitionCount_recurrence_firstProof n]
  congr 1
  rw [finsum_bipartitionCountInt_sub_sq_eq_sum_Icc n, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hkn : k ≠ 0 ∧ k ^ 2 ≤ (n : ℤ)
  · have hnat : k.natAbs ^ 2 ≤ n := by
      rw [← Int.ofNat_le, Nat.cast_pow, Int.natAbs_sq]
      exact hkn.2
    rw [ite_eq_right hkn.1, ite_eq_left hkn, ← Int.natAbs_sq k,
      show (n : ℤ) - (k.natAbs : ℤ) ^ 2 = ((n - k.natAbs ^ 2 : ℕ) : ℤ) by
        push_cast [hnat]; ring,
      bipartitionCountInt_natCast]
  · rw [ite_eq_right hkn]
    by_cases hk0 : k = 0
    · rw [ite_eq_left hk0]
    · have hgt : (n : ℤ) < k ^ 2 := by omega
      rw [ite_eq_right hk0, bipartitionCountInt_of_neg (by omega), Nat.cast_zero, mul_zero]

end BipartitionRecurrence

end Papers.arxiv_2406_14851
