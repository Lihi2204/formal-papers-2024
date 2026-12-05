module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Danchev, Arash Javan, Omid
   Hasanzadeh, Ahmad Moussavi, "Rings Whose Non-Invertible Elements are Weakly Nil-Clean",
   arXiv:2407.10232 (v1), https://arxiv.org/abs/2407.10232v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10232.Defs
public import PaperLib.LinearAlgebra.Matrix.NilClean.FieldMatrix
public import PaperLib.RingTheory.Idempotents.CleanExchange
public import PaperLib.RingTheory.PowerSeries.Jacobson
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Localization.AtPrime.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separation Counterexamples for the Ring-Class Hierarchy Diagram

This module establishes all 12 separation counterexamples showing that none of the 12 implications
in the Section 1 classification diagram of `arXiv:2407.10232v1` (relating strongly nil-clean, GSNC,
strongly clean, nil-clean, GNC, clean, weakly nil-clean, GWNC, and weakly clean rings) is
reversible in general, together with reusable instances on the witnessing concrete rings.

## Main declarations

* `ZLocTwo`, `ZLocFive`, `ZLocFiveGaussian`: canonical carriers for the localizations
  $\mathbb{Z}_{(2)}$, $\mathbb{Z}_{(5)}$, and the Gaussian extension $\mathbb{Z}_{(5)}[i]$.
* `isCleanRing_matrix_fin_two_of_isLocalRing`: every $2 \times 2$ matrix ring over a commutative
  local ring is clean.
* Reusable ring-class instances for `ZMod 3`, `ZMod 5`, `ZMod 6`, `Matrix (Fin 2) (Fin 2) (ZMod 2)`,
  `Matrix (Fin 2) (Fin 2) (ZMod 3)`, `Matrix (Fin 2) (Fin 2) (ZMod 6)`, `PowerSeries (ZMod 2)`,
  `Matrix (Fin 2) (Fin 2) ZLocTwo`, and `ZLocFiveGaussian`.
* Non-membership witnesses and combined separation theorems:
  `example_gsnc_not_stronglyNilClean`, `example_stronglyClean_not_gsnc`, `example_gnc_not_nilClean`,
  `example_clean_not_gnc`, `example_gwnc_not_weaklyNilClean`, `example_weaklyClean_not_gwnc`,
  `example_nilClean_not_stronglyNilClean`, `example_weaklyNilClean_not_nilClean`,
  `example_gnc_not_gsnc`, `example_gwnc_not_gnc`, `example_clean_not_stronglyClean`, and
  `example_weaklyClean_not_clean`.

## Source correspondence

* `main.tex`, Section 1 TikZ diagram (lines 281–341) and
  Section 2 `\label{example 2.1}` (lines 351–378):
  * `\label{example 2.1}` (i): `instIsGSNCRingMatrixFinTwoZModTwo`,
    `example_gsnc_not_stronglyNilClean`.
  * `\label{example 2.1}` (ii): `instIsStronglyCleanRingPowerSeriesZModTwo`,
    `not_isGSNCRing_powerSeries_zmod_two`, `example_stronglyClean_not_gsnc`.
  * `\label{example 2.1}` (iii): `instIsGNCRingZModThree`, `example_gnc_not_nilClean`.
  * `\label{example 2.1}` (iv): `instIsCleanRingZModSix`, `instIsWeaklyNilCleanRingZModSix`,
    `not_isGNCRing_zmod_six`, `example_clean_not_gnc`.
  * `\label{example 2.1}` (v): `instIsGWNCRingZModFive`, `not_isWeaklyNilCleanRing_zmod_five`,
    `example_gwnc_not_weaklyNilClean`.
  * `\label{example 2.1}` (vi): `instIsCleanRingMatrixFinTwoZModThree`,
    `instIsCleanRingMatrixFinTwoZModSix`, `instIsWeaklyCleanRingMatrixFinTwoZModSix`,
    `not_isGWNCRing_matrix_fin_two_zmod_six`, `example_weaklyClean_not_gwnc`.
  * `\label{example 2.1}` (vii): `example_nilClean_not_stronglyNilClean`.
  * `\label{example 2.1}` (viii): `instIsWeaklyNilCleanRingZModThree`,
    `example_weaklyNilClean_not_nilClean`.
  * `\label{example 2.1}` (ix): `not_isGSNCRing_prod_matrix_fin_two_zmod_two`,
    `example_gnc_not_gsnc`.
  * `\label{example 2.1}` (x): `instIsGWNCRingMatrixFinTwoZModThree`,
    `not_isWeaklyNilCleanRing_matrix_fin_two_zmod_three`,
    `not_isGNCRing_matrix_fin_two_zmod_three`, `example_gwnc_not_gnc`.
  * `\label{example 2.1}` (xi): `isCleanRing_matrix_fin_two_zLocTwo`,
    `instIsCleanRingMatrixFinTwoZLocTwo`, `zLocTwoCleanNotStronglyCleanWitness`,
    `not_isStronglyCleanRing_matrix_fin_two_zLocTwo`, `example_clean_not_stronglyClean`.
  * `\label{example 2.1}` (xii): `ZLocFiveGaussian`, `isWeaklyCleanRing_zLocFiveGaussian`,
    `instIsWeaklyCleanRingZLocFiveGaussian`, `zLocFiveGaussianWeaklyCleanNotCleanWitness`,
    `not_isCleanRing_zLocFiveGaussian`, `example_weaklyClean_not_clean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_10232

open PaperLib

/-! ### Localization Carriers and Reusable Matrix Helpers -/

section CarriersAndHelpers

/-- The principal ideal generated by `2` in `ℤ` is prime. -/
scoped instance instIsPrimeSpanTwoInt : (Ideal.span ({(2 : ℤ)} : Set ℤ)).IsPrime :=
  Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp Nat.prime_two)

/-- The principal ideal generated by `5` in `ℤ` is prime. -/
scoped instance instIsPrimeSpanFiveInt : (Ideal.span ({(5 : ℤ)} : Set ℤ)).IsPrime :=
  Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5))

/-- The localization of `ℤ` at the prime ideal `(2)`. -/
abbrev ZLocTwo : Type := Localization.AtPrime (Ideal.span ({(2 : ℤ)} : Set ℤ))

/-- The localization of `ℤ` at the prime ideal `(5)`. -/
abbrev ZLocFive : Type := Localization.AtPrime (Ideal.span ({(5 : ℤ)} : Set ℤ))

/-- The Gaussian extension `ℤ_{(5)}[i]`, modeled canonically as `AdjoinRoot (X ^ 2 + 1)`. -/
abbrev ZLocFiveGaussian : Type :=
  AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ZLocFive)

/-- `ZLocTwo` is nontrivial. -/
theorem nontrivial_zLocTwo : Nontrivial ZLocTwo :=
  IsLocalization.AtPrime.nontrivial ZLocTwo (Ideal.span ({(2 : ℤ)} : Set ℤ))

/-- `ZLocFive` is nontrivial. -/
theorem nontrivial_zLocFive : Nontrivial ZLocFive :=
  IsLocalization.AtPrime.nontrivial ZLocFive (Ideal.span ({(5 : ℤ)} : Set ℤ))

private lemma matrix_fin_two_sq {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    A * A = A.trace • A - A.det • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

private lemma det_sub_one_fin_two {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    (A - 1).det = A.det - A.trace + 1 := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two]
  ring

private lemma matrix_fin_two_pow_succ_eq_trace_pow_smul {R : Type*} [CommRing R]
    {N : Matrix (Fin 2) (Fin 2) R} (hdet : N.det = 0) :
    ∀ m : ℕ, N ^ (m + 1) = (N.trace ^ m) • N
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, matrix_fin_two_pow_succ_eq_trace_pow_smul hdet m, smul_mul_assoc,
      matrix_fin_two_sq N, hdet, zero_smul, sub_zero, smul_smul, pow_succ]

private lemma nilpotent_matrix_fin_two_props {R : Type*} [CommRing R] [IsDomain R]
    {N : Matrix (Fin 2) (Fin 2) R} (hN : IsNilpotent N) :
    N.det = 0 ∧ N.trace = 0 ∧ N ^ 2 = 0 := by
  obtain ⟨k, hk⟩ := hN
  have hdet_pow : N.det ^ k = 0 := by
    rw [← Matrix.det_pow, hk, Matrix.det_zero]
  have hdet : N.det = 0 := eq_zero_of_pow_eq_zero hdet_pow
  have hk_ne : k ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hk
    exact zero_ne_one hk.symm
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
  have hm : (N.trace ^ m) • N = 0 := by
    rw [← matrix_fin_two_pow_succ_eq_trace_pow_smul hdet m]
    exact hk
  have htrace : N.trace = 0 := by
    by_cases hN0 : N = 0
    · simp [hN0]
    · have hex : ∃ i j : Fin 2, N i j ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hN0 (Matrix.ext hall)
      obtain ⟨i, j, hij⟩ := hex
      have hij0 : N.trace ^ m * N i j = 0 := by
        have h := congrFun (congrFun hm i) j
        simpa [Matrix.smul_apply, smul_eq_mul] using h
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hij0).resolve_right hij)
  refine ⟨hdet, htrace, ?_⟩
  simp only [sq, matrix_fin_two_sq N, hdet, htrace, zero_smul, sub_zero]

private def matrixProdRingEquiv (ι A B : Type*) [Fintype ι] [Semiring A] [Semiring B] :
    Matrix ι ι (A × B) ≃+* Matrix ι ι A × Matrix ι ι B where
  toFun M := (M.map Prod.fst, M.map Prod.snd)
  invFun P := Matrix.of fun i j ↦ (P.1 i j, P.2 i j)
  left_inv M := by ext i j <;> rfl
  right_inv P := Prod.ext (by ext i j; rfl) (by ext i j; rfl)
  map_mul' M N := Prod.ext
    (by ext i j; simp [Matrix.mul_apply, Prod.fst_sum])
    (by ext i j; simp [Matrix.mul_apply, Prod.snd_sum])
  map_add' M N := Prod.ext (by ext i j; rfl) (by ext i j; rfl)

private lemma isCleanElem_matrix_fin_two_of_diag_unit {R : Type*} [CommRing R] [IsLocalRing R]
    {A : Matrix (Fin 2) (Fin 2) R} (hdetM : A.det ∈ IsLocalRing.maximalIdeal R)
    (k : Fin 2) (hk : IsUnit (A k k)) : Ring.IsCleanElem A := by
  let E : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦ if i ≠ k ∧ j ≠ k then 1 else 0
  have hE : IsIdempotentElem E := by
    ext i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [E, Matrix.mul_apply]
  have hdetE : (A - E).det = A.det - A k k := by
    fin_cases k <;> simp [E, Matrix.det_fin_two] <;> ring
  have hAE_det : IsUnit (A - E).det := by
    rw [hdetE, ← IsLocalRing.notMem_maximalIdeal]
    intro hmem
    have hkM : A k k ∈ IsLocalRing.maximalIdeal R := by
      have heq : A k k = A.det - (A.det - A k k) := by ring
      rw [heq]
      exact (IsLocalRing.maximalIdeal R).sub_mem hdetM hmem
    exact (IsLocalRing.notMem_maximalIdeal.mpr hk) hkM
  exact ⟨E, A - E, hE, (Matrix.isUnit_iff_isUnit_det (A - E)).mpr hAE_det,
    (add_sub_cancel E A).symm⟩

/-- Every `2 × 2` matrix ring over a commutative local ring is clean. -/
theorem isCleanRing_matrix_fin_two_of_isLocalRing (R : Type*) [CommRing R] [IsLocalRing R] :
    Ring.IsCleanRing (Matrix (Fin 2) (Fin 2) R) where
  isCleanElem A := by
    by_cases hA : IsUnit A.det
    · exact IsUnit.isCleanElem ((Matrix.isUnit_iff_isUnit_det A).mpr hA)
    · by_cases hA1 : IsUnit (A - 1).det
      · refine ⟨1, A - 1, IsIdempotentElem.one, ?_, (add_sub_cancel 1 A).symm⟩
        exact (Matrix.isUnit_iff_isUnit_det (A - 1)).mpr hA1
      · have hdetM : A.det ∈ IsLocalRing.maximalIdeal R :=
          (IsLocalRing.mem_maximalIdeal A.det).mpr hA
        have hdet1M : (A - 1).det ∈ IsLocalRing.maximalIdeal R :=
          (IsLocalRing.mem_maximalIdeal (A - 1).det).mpr hA1
        have h1sub_tr : 1 - A.trace ∈ IsLocalRing.maximalIdeal R := by
          have heq : 1 - A.trace = (A - 1).det - A.det := by
            rw [det_sub_one_fin_two]
            ring
          rw [heq]
          exact (IsLocalRing.maximalIdeal R).sub_mem hdet1M hdetM
        have htr_unit : IsUnit A.trace := by
          rcases IsLocalRing.isUnit_or_isUnit_of_add_one (sub_add_cancel 1 A.trace) with h | h
          · exact absurd h ((IsLocalRing.mem_maximalIdeal (1 - A.trace)).mp h1sub_tr)
          · exact h
        by_cases h00 : IsUnit (A 0 0)
        · exact isCleanElem_matrix_fin_two_of_diag_unit hdetM 0 h00
        · by_cases h11 : IsUnit (A 1 1)
          · exact isCleanElem_matrix_fin_two_of_diag_unit hdetM 1 h11
          · exfalso
            have htrM : A.trace ∈ IsLocalRing.maximalIdeal R := by
              rw [Matrix.trace_fin_two]
              exact (IsLocalRing.maximalIdeal R).add_mem
                ((IsLocalRing.mem_maximalIdeal _).mpr h00)
                ((IsLocalRing.mem_maximalIdeal _).mpr h11)
            exact (IsLocalRing.notMem_maximalIdeal.mpr htr_unit) htrM

private noncomputable def atPrimeIntToRat (P : Ideal ℤ) [P.IsPrime] :
    Localization.AtPrime P →+* ℚ :=
  IsLocalization.lift (M := P.primeCompl) (g := algebraMap ℤ ℚ) fun x ↦ by
    have hx0 : (x : ℤ) ≠ 0 := fun h0 ↦ x.2 (h0 ▸ P.zero_mem)
    exact isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hx0)

private lemma atPrimeIntToRat_algebraMap (P : Ideal ℤ) [P.IsPrime] (k : ℤ) :
    atPrimeIntToRat P (algebraMap ℤ (Localization.AtPrime P) k) = (k : ℚ) :=
  IsLocalization.lift_eq _ k

private lemma atPrimeIntToRat_injective (P : Ideal ℤ) [P.IsPrime] :
    Function.Injective (atPrimeIntToRat P) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl z
  have hspec := IsLocalization.mk'_spec' (Localization.AtPrime P) a s
  have hmul : (s.1 : ℚ) * atPrimeIntToRat P (IsLocalization.mk' (Localization.AtPrime P) a s) =
      (a : ℚ) := by
    simpa [atPrimeIntToRat_algebraMap] using congrArg (atPrimeIntToRat P) hspec
  rw [hz, mul_zero] at hmul
  have ha0 : a = 0 := Int.cast_eq_zero.mp hmul.symm
  rw [ha0, IsLocalization.mk'_zero]

private lemma not_isUnit_algebraMap_two_zLocTwo :
    ¬ IsUnit (algebraMap ℤ ZLocTwo 2) := by
  rw [IsLocalization.AtPrime.isUnit_to_map_iff ZLocTwo (Ideal.span ({(2 : ℤ)} : Set ℤ))]
  intro hmem
  exact hmem (Ideal.subset_span (Set.mem_singleton (2 : ℤ)))

private noncomputable def zLocFiveToZModFive : ZLocFive →+* ZMod 5 :=
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  IsLocalization.lift (M := (Ideal.span ({(5 : ℤ)} : Set ℤ)).primeCompl)
    (g := Int.castRingHom (ZMod 5)) fun x ↦ by
      have hndvd : ¬ ((5 : ℤ) ∣ x.1) := fun hdvd ↦ x.2 (Ideal.mem_span_singleton.mpr hdvd)
      have hx0 : (x.1 : ZMod 5) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact isUnit_iff_ne_zero.mpr hx0

private lemma zLocFiveToZModFive_algebraMap (k : ℤ) :
    zLocFiveToZModFive (algebraMap ℤ ZLocFive k) = (k : ZMod 5) :=
  IsLocalization.lift_eq _ k

private lemma isUnit_zLocFive_iff (x : ZLocFive) :
    IsUnit x ↔ zLocFiveToZModFive x ≠ 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨fun hx h0 ↦ (hx.map zLocFiveToZModFive).ne_zero h0, fun hx0 ↦ ?_⟩
  obtain ⟨a, s, rfl⟩ :=
    IsLocalization.exists_mk'_eq (Ideal.span ({(5 : ℤ)} : Set ℤ)).primeCompl x
  have hspec := IsLocalization.mk'_spec' ZLocFive a s
  have hmul : (s.1 : ZMod 5) * zLocFiveToZModFive (IsLocalization.mk' ZLocFive a s) =
      (a : ZMod 5) := by
    simpa [zLocFiveToZModFive_algebraMap] using congrArg zLocFiveToZModFive hspec
  have hs0 : (s.1 : ZMod 5) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun hdvd ↦ s.2 (Ideal.mem_span_singleton.mpr hdvd)
  have ha0 : (a : ZMod 5) ≠ 0 := by
    rw [← hmul]
    exact mul_ne_zero hs0 hx0
  have handvd : ¬ ((5 : ℤ) ∣ a) := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd a 5).not.mp ha0
  have ha_unit : IsUnit (algebraMap ℤ ZLocFive a) := by
    rw [IsLocalization.AtPrime.isUnit_to_map_iff ZLocFive (Ideal.span ({(5 : ℤ)} : Set ℤ))]
    intro hmem
    exact handvd (Ideal.mem_span_singleton.mp hmem)
  rw [← hspec] at ha_unit
  exact isUnit_of_mul_isUnit_right ha_unit

private noncomputable abbrev gaussianPoly : Polynomial ZLocFive := Polynomial.X ^ 2 + 1

private lemma gaussianPoly_monic : gaussianPoly.Monic := by
  simpa [gaussianPoly] using
    (Polynomial.monic_X_pow_add_C (1 : ZLocFive) (by decide : (2 : ℕ) ≠ 0))

private lemma gaussianPoly_natDegree : gaussianPoly.natDegree = 2 := by
  have h1 :
      (1 : Polynomial ZLocFive).natDegree < (Polynomial.X ^ 2 : Polynomial ZLocFive).natDegree := by
    simp
  rw [gaussianPoly, Polynomial.natDegree_add_eq_left_of_natDegree_lt h1]
  simp

private lemma gaussianPoly_degree : gaussianPoly.degree = (2 : ℕ) := by
  rw [Polynomial.degree_eq_natDegree gaussianPoly_monic.ne_zero, gaussianPoly_natDegree]

private lemma zLocFiveGaussian_root_sq : (AdjoinRoot.root gaussianPoly) ^ 2 = -1 := by
  have h0 : AdjoinRoot.root gaussianPoly ^ 2 + 1 = 0 := by
    simpa [gaussianPoly, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_one] using AdjoinRoot.eval₂_root gaussianPoly
  exact eq_neg_of_add_eq_zero_left h0

private lemma exists_pair_zLocFiveGaussian (z : ZLocFiveGaussian) :
    ∃ a b : ZLocFive,
      z = AdjoinRoot.of gaussianPoly a +
        AdjoinRoot.of gaussianPoly b * AdjoinRoot.root gaussianPoly := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
  let r : Polynomial ZLocFive := p %ₘ gaussianPoly
  have hmk : AdjoinRoot.mk gaussianPoly p = AdjoinRoot.mk gaussianPoly r := by
    rw [AdjoinRoot.mk_eq_mk]
    refine ⟨p /ₘ gaussianPoly, ?_⟩
    exact (eq_sub_of_add_eq' (Polynomial.modByMonic_add_div p gaussianPoly)).symm
  have hdeg : r.degree < gaussianPoly.degree :=
    Polynomial.degree_modByMonic_lt p gaussianPoly_monic
  have hnat : r.natDegree < 2 := by
    by_cases hr0 : r = 0
    · simp [hr0]
    · rw [Polynomial.degree_eq_natDegree hr0, gaussianPoly_degree] at hdeg
      exact WithBot.coe_lt_coe.mp hdeg
  have hr_eq : r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X := by
    have hsum := Polynomial.as_sum_range_C_mul_X_pow' r hnat
    simpa [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, mul_one,
      zero_add] using hsum
  refine ⟨r.coeff 0, r.coeff 1, ?_⟩
  change AdjoinRoot.mk gaussianPoly p = _
  rw [hmk]
  conv_lhs => rw [hr_eq, map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X]

private lemma eq_zero_of_pair_eq_zero {a b : ZLocFive}
    (h : AdjoinRoot.of gaussianPoly a +
      AdjoinRoot.of gaussianPoly b * AdjoinRoot.root gaussianPoly = 0) :
    a = 0 ∧ b = 0 := by
  let g : Polynomial ZLocFive := Polynomial.C a + Polynomial.C b * Polynomial.X
  have hmk0 : AdjoinRoot.mk gaussianPoly g = 0 := by
    simpa [g, map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X] using h
  rw [AdjoinRoot.mk_eq_zero] at hmk0
  have hg0 : g = 0 := by
    by_contra hne
    have hle : gaussianPoly.natDegree ≤ g.natDegree := Polynomial.natDegree_le_of_dvd hmk0 hne
    have hdeg_le : g.natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_mul_le).trans (by simp)))
    rw [gaussianPoly_natDegree] at hle
    omega
  refine ⟨?_, ?_⟩
  · simpa [g] using congrArg (fun p : Polynomial ZLocFive ↦ p.coeff 0) hg0
  · simpa [g] using congrArg (fun p : Polynomial ZLocFive ↦ p.coeff 1) hg0

private lemma pair_eq_pair_iff {a₁ b₁ a₂ b₂ : ZLocFive} :
    AdjoinRoot.of gaussianPoly a₁ +
        AdjoinRoot.of gaussianPoly b₁ * AdjoinRoot.root gaussianPoly =
      AdjoinRoot.of gaussianPoly a₂ +
        AdjoinRoot.of gaussianPoly b₂ * AdjoinRoot.root gaussianPoly ↔
      a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by rw [ha, hb]⟩
  have hsub : AdjoinRoot.of gaussianPoly (a₁ - a₂) +
      AdjoinRoot.of gaussianPoly (b₁ - b₂) * AdjoinRoot.root gaussianPoly = 0 := by
    rw [map_sub, map_sub]
    have heq : (AdjoinRoot.of gaussianPoly a₁ - AdjoinRoot.of gaussianPoly a₂) +
        (AdjoinRoot.of gaussianPoly b₁ - AdjoinRoot.of gaussianPoly b₂) *
          AdjoinRoot.root gaussianPoly =
        (AdjoinRoot.of gaussianPoly a₁ +
          AdjoinRoot.of gaussianPoly b₁ * AdjoinRoot.root gaussianPoly) -
        (AdjoinRoot.of gaussianPoly a₂ +
          AdjoinRoot.of gaussianPoly b₂ * AdjoinRoot.root gaussianPoly) := by
      ring
    rw [heq, h, sub_self]
  obtain ⟨ha, hb⟩ := eq_zero_of_pair_eq_zero hsub
  exact ⟨sub_eq_zero.mp ha, sub_eq_zero.mp hb⟩

private lemma eval₂_gaussianPoly_two :
    gaussianPoly.eval₂ zLocFiveToZModFive (2 : ZMod 5) = 0 := by
  rw [gaussianPoly, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_one]
  decide

private lemma eval₂_gaussianPoly_three :
    gaussianPoly.eval₂ zLocFiveToZModFive (3 : ZMod 5) = 0 := by
  rw [gaussianPoly, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_one]
  decide

private noncomputable def zLocFiveGaussianProj₁ : ZLocFiveGaussian →+* ZMod 5 :=
  AdjoinRoot.lift zLocFiveToZModFive (2 : ZMod 5) eval₂_gaussianPoly_two

private noncomputable def zLocFiveGaussianProj₂ : ZLocFiveGaussian →+* ZMod 5 :=
  AdjoinRoot.lift zLocFiveToZModFive (3 : ZMod 5) eval₂_gaussianPoly_three

private noncomputable def zLocFiveGaussianPi : ZLocFiveGaussian →+* ZMod 5 × ZMod 5 :=
  RingHom.prod zLocFiveGaussianProj₁ zLocFiveGaussianProj₂

private lemma zLocFiveGaussianPi_of (a : ZLocFive) :
    zLocFiveGaussianPi (AdjoinRoot.of gaussianPoly a) =
      (zLocFiveToZModFive a, zLocFiveToZModFive a) := by
  simp [zLocFiveGaussianPi, zLocFiveGaussianProj₁, zLocFiveGaussianProj₂]

private lemma zLocFiveGaussianPi_root :
    zLocFiveGaussianPi (AdjoinRoot.root gaussianPoly) = (2, 3) := by
  simp [zLocFiveGaussianPi, zLocFiveGaussianProj₁, zLocFiveGaussianProj₂]

private lemma isUnit_zLocFiveGaussian_iff (x : ZLocFiveGaussian) :
    IsUnit x ↔ IsUnit (zLocFiveGaussianPi x) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨fun hx ↦ hx.map zLocFiveGaussianPi, fun hpi ↦ ?_⟩
  obtain ⟨a, b, rfl⟩ := exists_pair_zLocFiveGaussian x
  let i := AdjoinRoot.root gaussianPoly
  let xbar := AdjoinRoot.of gaussianPoly a - AdjoinRoot.of gaussianPoly b * i
  have hprod : (AdjoinRoot.of gaussianPoly a + AdjoinRoot.of gaussianPoly b * i) * xbar =
      AdjoinRoot.of gaussianPoly (a ^ 2 + b ^ 2) := by
    dsimp [xbar]
    calc (AdjoinRoot.of gaussianPoly a + AdjoinRoot.of gaussianPoly b * i) *
          (AdjoinRoot.of gaussianPoly a - AdjoinRoot.of gaussianPoly b * i)
        = (AdjoinRoot.of gaussianPoly a) ^ 2 - (AdjoinRoot.of gaussianPoly b) ^ 2 * i ^ 2 := by
          ring
      _ = (AdjoinRoot.of gaussianPoly a) ^ 2 -
            (AdjoinRoot.of gaussianPoly b) ^ 2 * (-1) := by
          rw [show i ^ 2 = -1 from zLocFiveGaussian_root_sq]
      _ = AdjoinRoot.of gaussianPoly (a ^ 2 + b ^ 2) := by
          rw [map_add, map_pow, map_pow]; ring
  have hpi₁ : zLocFiveGaussianProj₁
      (AdjoinRoot.of gaussianPoly a + AdjoinRoot.of gaussianPoly b * i) =
      zLocFiveToZModFive a + 2 * zLocFiveToZModFive b := by
    rw [map_add, map_mul]
    simp [i, zLocFiveGaussianProj₁, mul_comm]
  have hpi₂ : zLocFiveGaussianProj₂
      (AdjoinRoot.of gaussianPoly a + AdjoinRoot.of gaussianPoly b * i) =
      zLocFiveToZModFive a + 3 * zLocFiveToZModFive b := by
    rw [map_add, map_mul]
    simp [i, zLocFiveGaussianProj₂, mul_comm]
  have hpi_prod : zLocFiveGaussianProj₁
        (AdjoinRoot.of gaussianPoly a + AdjoinRoot.of gaussianPoly b * i) *
      zLocFiveGaussianProj₂
        (AdjoinRoot.of gaussianPoly a + AdjoinRoot.of gaussianPoly b * i) =
      zLocFiveToZModFive (a ^ 2 + b ^ 2) := by
    rw [hpi₁, hpi₂, map_add, map_pow, map_pow]
    have h5 : (5 : ZMod 5) = 0 := rfl
    have h6 : (6 : ZMod 5) = 1 := rfl
    calc (zLocFiveToZModFive a + 2 * zLocFiveToZModFive b) *
          (zLocFiveToZModFive a + 3 * zLocFiveToZModFive b)
        = (zLocFiveToZModFive a) ^ 2 + (5 : ZMod 5) * zLocFiveToZModFive a * zLocFiveToZModFive b +
            (6 : ZMod 5) * (zLocFiveToZModFive b) ^ 2 := by ring
      _ = (zLocFiveToZModFive a) ^ 2 + (zLocFiveToZModFive b) ^ 2 := by
          rw [h5, h6]; ring
  rw [Prod.isUnit_iff] at hpi
  have hnorm_ne : zLocFiveToZModFive (a ^ 2 + b ^ 2) ≠ 0 := by
    rw [← hpi_prod]
    exact mul_ne_zero hpi.1.ne_zero hpi.2.ne_zero
  have hnorm_unit : IsUnit (a ^ 2 + b ^ 2) := (isUnit_zLocFive_iff (a ^ 2 + b ^ 2)).mpr hnorm_ne
  have hprod_unit :
      IsUnit ((AdjoinRoot.of gaussianPoly a + AdjoinRoot.of gaussianPoly b * i) * xbar) := by
    rw [hprod]
    exact hnorm_unit.map (AdjoinRoot.of gaussianPoly)
  exact isUnit_of_mul_isUnit_left hprod_unit

/-- `ZLocFiveGaussian` is nontrivial. -/
theorem nontrivial_zLocFiveGaussian : Nontrivial ZLocFiveGaussian :=
  nontrivial_of_ne (0 : ZLocFiveGaussian) 1 fun h01 ↦ by
    have h := congrArg zLocFiveGaussianPi h01
    rw [map_zero, map_one] at h
    exact (by decide : (0 : ZMod 5) ≠ 1) (congrArg Prod.fst h)

private lemma zLocFiveGaussian_idempotent_eq_zero_or_one {e : ZLocFiveGaussian}
    (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  obtain ⟨a, b, rfl⟩ := exists_pair_zLocFiveGaussian e
  let i := AdjoinRoot.root gaussianPoly
  have heq : (AdjoinRoot.of gaussianPoly a + AdjoinRoot.of gaussianPoly b * i) *
      (AdjoinRoot.of gaussianPoly a + AdjoinRoot.of gaussianPoly b * i) =
      AdjoinRoot.of gaussianPoly (a ^ 2 - b ^ 2) + AdjoinRoot.of gaussianPoly (2 * a * b) * i := by
    calc (AdjoinRoot.of gaussianPoly a + AdjoinRoot.of gaussianPoly b * i) *
          (AdjoinRoot.of gaussianPoly a + AdjoinRoot.of gaussianPoly b * i)
        = (AdjoinRoot.of gaussianPoly a) ^ 2 +
            2 * AdjoinRoot.of gaussianPoly a * AdjoinRoot.of gaussianPoly b * i +
            (AdjoinRoot.of gaussianPoly b) ^ 2 * i ^ 2 := by ring
      _ = (AdjoinRoot.of gaussianPoly a) ^ 2 +
            2 * AdjoinRoot.of gaussianPoly a * AdjoinRoot.of gaussianPoly b * i +
            (AdjoinRoot.of gaussianPoly b) ^ 2 * (-1) := by
          rw [show i ^ 2 = -1 from zLocFiveGaussian_root_sq]
      _ = AdjoinRoot.of gaussianPoly (a ^ 2 - b ^ 2) +
            AdjoinRoot.of gaussianPoly (2 * a * b) * i := by
          simp only [map_sub, map_mul, map_pow, map_ofNat]
          ring
  rw [isIdempotentElem_iff, heq] at he
  obtain ⟨ha, hb⟩ := pair_eq_pair_iff.mp he
  let q₁ : ℚ := atPrimeIntToRat (Ideal.span ({(5 : ℤ)} : Set ℤ)) a
  let q₂ : ℚ := atPrimeIntToRat (Ideal.span ({(5 : ℤ)} : Set ℤ)) b
  have hq₁ : q₁ ^ 2 - q₂ ^ 2 = q₁ := by
    simpa [q₁, q₂, map_sub, map_pow] using
      congrArg (atPrimeIntToRat (Ideal.span ({(5 : ℤ)} : Set ℤ))) ha
  have hq₂ : 2 * q₁ * q₂ = q₂ := by
    simpa [q₁, q₂, map_mul, map_ofNat] using
      congrArg (atPrimeIntToRat (Ideal.span ({(5 : ℤ)} : Set ℤ))) hb
  by_cases hq₂0 : q₂ = 0
  · have hb0 : b = 0 :=
      atPrimeIntToRat_injective (Ideal.span ({(5 : ℤ)} : Set ℤ)) (by simpa [q₂] using hq₂0)
    have hq₁_idem : q₁ ^ 2 = q₁ := by
      rw [hq₂0, sq 0, mul_zero, sub_zero] at hq₁
      exact hq₁
    have hq₁01 : q₁ = 0 ∨ q₁ = 1 := by
      have hfac : q₁ * (q₁ - 1) = 0 := by linarith [hq₁_idem]
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    rcases hq₁01 with h0 | h1
    · have ha0 : a = 0 :=
        atPrimeIntToRat_injective (Ideal.span ({(5 : ℤ)} : Set ℤ)) (by simpa [q₁] using h0)
      exact Or.inl (by simp [ha0, hb0])
    · have ha1 : a = 1 :=
        atPrimeIntToRat_injective (Ideal.span ({(5 : ℤ)} : Set ℤ))
          (by simpa [q₁, map_one] using h1)
      exact Or.inr (by simp [ha1, hb0])
  · exfalso
    have hfac : (2 * q₁ - 1) * q₂ = 0 := by linarith [hq₂]
    have h2q₁ : 2 * q₁ = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hq₂0)
    have hsq_neg : 4 * q₂ ^ 2 = -1 := by nlinarith [hq₁, h2q₁]
    nlinarith [sq_nonneg q₂]

end CarriersAndHelpers

/-! ### Reusable Positive Ring-Class Instances -/

section PositiveInstances

/-- `Matrix (Fin 2) (Fin 2) (ZMod 2)` is a GSNC ring. -/
instance instIsGSNCRingMatrixFinTwoZModTwo : IsGSNCRing (Matrix (Fin 2) (Fin 2) (ZMod 2)) where
  isStronglyNilCleanElement_of_not_isUnit A hA := by
    have hdet : A.det = 0 := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      by_contra h0
      exact hA ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr h0))
    have hsq : A * A = A.trace • A := by
      rw [matrix_fin_two_sq A, hdet, zero_smul, sub_zero]
    have ht01 : A.trace = 0 ∨ A.trace = 1 := by
      have hv : A.trace.val < 2 := ZMod.val_lt A.trace
      match h : A.trace.val with
      | 0 => left; rw [← ZMod.natCast_zmod_val A.trace, h]; rfl
      | 1 => right; rw [← ZMod.natCast_zmod_val A.trace, h]; rfl
      | m + 2 => omega
    rcases ht01 with htr | htr
    · have hnil : IsNilpotent A := ⟨2, by rw [sq, hsq, htr, zero_smul]⟩
      exact hnil.isStronglyNilCleanElement
    · have hidem : IsIdempotentElem A := by rw [IsIdempotentElem, hsq, htr, one_smul]
      exact hidem.isStronglyNilCleanElement

/-- `PowerSeries (ZMod 2)` is a strongly clean ring. -/
scoped instance instIsStronglyCleanRingPowerSeriesZModTwo :
    Ring.IsStronglyCleanRing (PowerSeries (ZMod 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsLocalRing (PowerSeries (ZMod 2)) :=
    PowerSeries.isLocalRing_iff.mpr inferInstance
  exact IsLocalRing.isStronglyCleanRing

/-- `ZMod 3` is a GNC ring. -/
instance instIsGNCRingZModThree : IsGNCRing (ZMod 3) where
  isNilCleanElement_of_not_isUnit a ha := by
    fin_cases a
    · exact Ring.isStronglyNilCleanElement_zero.isNilCleanElement
    · exact absurd isUnit_one ha
    · exact absurd (isUnit_iff_exists_inv.mpr ⟨2, by decide⟩) ha

/-- `ZMod 3` is a weakly nil-clean ring. -/
instance instIsWeaklyNilCleanRingZModThree : IsWeaklyNilCleanRing (ZMod 3) where
  isWeaklyNilCleanElem a := by
    fin_cases a
    · exact IsWeaklyNilCleanElem.zero
    · exact IsWeaklyNilCleanElem.one
    · exact ⟨1, IsIdempotentElem.one, Or.inr ⟨1, by decide⟩⟩

/-- `ZMod 6` is a clean ring. -/
theorem isCleanRing_zmod_six : Ring.IsCleanRing (ZMod 6) :=
  inferInstance

/-- `ZMod 6` is a weakly nil-clean ring. -/
instance instIsWeaklyNilCleanRingZModSix : IsWeaklyNilCleanRing (ZMod 6) where
  isWeaklyNilCleanElem a := by
    fin_cases a
    · exact IsWeaklyNilCleanElem.zero
    · exact IsWeaklyNilCleanElem.one
    · exact ⟨4, isIdempotentElem_iff.mpr (by decide), Or.inr ⟨1, by decide⟩⟩
    · exact ⟨3, isIdempotentElem_iff.mpr (by decide), Or.inl ⟨1, by decide⟩⟩
    · exact ⟨4, isIdempotentElem_iff.mpr (by decide), Or.inl ⟨1, by decide⟩⟩
    · exact ⟨1, IsIdempotentElem.one, Or.inr ⟨1, by decide⟩⟩

/-- `ZMod 5` is a GWNC ring. -/
instance instIsGWNCRingZModFive : IsGWNCRing (ZMod 5) where
  isWeaklyNilCleanElem_of_not_isUnit a ha := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have ha0 : a = 0 := by
      by_contra h0
      exact ha (isUnit_iff_ne_zero.mpr h0)
    rw [ha0]
    exact IsWeaklyNilCleanElem.zero

/-- `Matrix (Fin 2) (Fin 2) (ZMod 3)` is a GWNC ring. -/
instance instIsGWNCRingMatrixFinTwoZModThree : IsGWNCRing (Matrix (Fin 2) (Fin 2) (ZMod 3)) where
  isWeaklyNilCleanElem_of_not_isUnit A hA := by
    have hdet : A.det = 0 := by
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      by_contra h0
      exact hA ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr h0))
    have hsq : A * A = A.trace • A := by
      rw [matrix_fin_two_sq A, hdet, zero_smul, sub_zero]
    have ht012 : A.trace = 0 ∨ A.trace = 1 ∨ A.trace = 2 := by
      have hv : A.trace.val < 3 := ZMod.val_lt A.trace
      match h : A.trace.val with
      | 0 => left; rw [← ZMod.natCast_zmod_val A.trace, h]; rfl
      | 1 => right; left; rw [← ZMod.natCast_zmod_val A.trace, h]; rfl
      | 2 => right; right; rw [← ZMod.natCast_zmod_val A.trace, h]; rfl
      | m + 3 => omega
    rcases ht012 with htr | htr | htr
    · have hnil : IsNilpotent A := ⟨2, by rw [sq, hsq, htr, zero_smul]⟩
      exact ⟨0, IsIdempotentElem.zero, Or.inl (by simpa using hnil)⟩
    · have hidem : IsIdempotentElem A := by rw [IsIdempotentElem, hsq, htr, one_smul]
      exact ⟨A, hidem, Or.inl (by simp [IsNilpotent.zero])⟩
    · have hidem : IsIdempotentElem (-A) := by
        rw [IsIdempotentElem, neg_mul_neg, hsq, htr, show (2 : ZMod 3) = -1 from rfl,
          neg_smul, one_smul]
      exact ⟨-A, hidem, Or.inr (by simp [IsNilpotent.zero])⟩

/-- `Matrix (Fin 2) (Fin 2) (ZMod 3)` is a clean ring. -/
scoped instance instIsCleanRingMatrixFinTwoZModThree :
    Ring.IsCleanRing (Matrix (Fin 2) (Fin 2) (ZMod 3)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact isCleanRing_matrix_fin_two_of_isLocalRing (ZMod 3)

private def matrixFinTwoZModSixEquiv :
    Matrix (Fin 2) (Fin 2) (ZMod 6) ≃+*
      Matrix (Fin 2) (Fin 2) (ZMod 2) × Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  let eqv6 : ZMod 6 ≃+* ZMod 2 × ZMod 3 := ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)
  eqv6.mapMatrix.trans (matrixProdRingEquiv (Fin 2) (ZMod 2) (ZMod 3))

/-- `Matrix (Fin 2) (Fin 2) (ZMod 6)` is a clean ring. -/
scoped instance instIsCleanRingMatrixFinTwoZModSix :
    Ring.IsCleanRing (Matrix (Fin 2) (Fin 2) (ZMod 6)) := by
  have : Ring.IsCleanRing (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
    ⟨fun A ↦ Ring.IsNilCleanRing.exists_isIdempotentElem_isUnit_add A⟩
  have : Ring.IsCleanRing
      (Matrix (Fin 2) (Fin 2) (ZMod 2) × Matrix (Fin 2) (Fin 2) (ZMod 3)) :=
    Ring.instIsCleanRingProd
  exact (RingEquiv.isCleanRing_iff matrixFinTwoZModSixEquiv).mpr inferInstance

/-- `Matrix (Fin 2) (Fin 2) (ZMod 6)` is a weakly clean ring. -/
instance instIsWeaklyCleanRingMatrixFinTwoZModSix :
    IsWeaklyCleanRing (Matrix (Fin 2) (Fin 2) (ZMod 6)) :=
  inferInstance

/-- `Matrix (Fin 2) (Fin 2) ZLocTwo` is a clean ring. -/
theorem isCleanRing_matrix_fin_two_zLocTwo :
    Ring.IsCleanRing (Matrix (Fin 2) (Fin 2) ZLocTwo) :=
  isCleanRing_matrix_fin_two_of_isLocalRing ZLocTwo

/-- `Matrix (Fin 2) (Fin 2) ZLocTwo` is a clean ring (reusable typeclass instance). -/
scoped instance instIsCleanRingMatrixFinTwoZLocTwo :
    Ring.IsCleanRing (Matrix (Fin 2) (Fin 2) ZLocTwo) :=
  isCleanRing_matrix_fin_two_zLocTwo

private lemma zmod_five_unit_triple (u v : ZMod 5) :
    (u ≠ 0 ∧ v ≠ 0) ∨ (u - 1 ≠ 0 ∧ v - 1 ≠ 0) ∨ (u + 1 ≠ 0 ∧ v + 1 ≠ 0) := by
  have h10 : (1 : ZMod 5) ≠ 0 := by decide
  have h20 : (2 : ZMod 5) ≠ 0 := by decide
  have h01 : (0 : ZMod 5) - 1 ≠ 0 := by decide
  have h0p1 : (0 : ZMod 5) + 1 ≠ 0 := by decide
  by_cases hu0 : u = 0
  · subst hu0
    by_cases hv1 : v - 1 = 0
    · have hv : v = 1 := sub_eq_zero.mp hv1
      subst hv
      exact Or.inr (Or.inr ⟨h0p1, h20⟩)
    · exact Or.inr (Or.inl ⟨h01, hv1⟩)
  · by_cases hv0 : v = 0
    · subst hv0
      by_cases hu1 : u - 1 = 0
      · have hu : u = 1 := sub_eq_zero.mp hu1
        subst hu
        exact Or.inr (Or.inr ⟨h20, h0p1⟩)
      · exact Or.inr (Or.inl ⟨hu1, h01⟩)
    · exact Or.inl ⟨hu0, hv0⟩

/-- `ZLocFiveGaussian` is a weakly clean ring. -/
theorem isWeaklyCleanRing_zLocFiveGaussian : IsWeaklyCleanRing ZLocFiveGaussian where
  isWeaklyCleanElem x := by
    let u := (zLocFiveGaussianPi x).1
    let v := (zLocFiveGaussianPi x).2
    have hcases := zmod_five_unit_triple u v
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    rcases hcases with ⟨hu0, hv0⟩ | ⟨hu1, hv1⟩ | ⟨hu2, hv2⟩
    · have hpi : IsUnit (zLocFiveGaussianPi x) :=
        Prod.isUnit_iff.mpr ⟨isUnit_iff_ne_zero.mpr hu0, isUnit_iff_ne_zero.mpr hv0⟩
      exact IsWeaklyCleanElem.of_isUnit ((isUnit_zLocFiveGaussian_iff x).mpr hpi)
    · have hpi : IsUnit (zLocFiveGaussianPi (x - 1)) := by
        rw [map_sub, map_one]
        exact Prod.isUnit_iff.mpr ⟨isUnit_iff_ne_zero.mpr hu1, isUnit_iff_ne_zero.mpr hv1⟩
      exact ⟨1, IsIdempotentElem.one, Or.inl ((isUnit_zLocFiveGaussian_iff (x - 1)).mpr hpi)⟩
    · have hpi : IsUnit (zLocFiveGaussianPi (x + 1)) := by
        rw [map_add, map_one]
        exact Prod.isUnit_iff.mpr ⟨isUnit_iff_ne_zero.mpr hu2, isUnit_iff_ne_zero.mpr hv2⟩
      exact ⟨1, IsIdempotentElem.one, Or.inr ((isUnit_zLocFiveGaussian_iff (x + 1)).mpr hpi)⟩

/-- `ZLocFiveGaussian` is a weakly clean ring (reusable typeclass instance). -/
instance instIsWeaklyCleanRingZLocFiveGaussian : IsWeaklyCleanRing ZLocFiveGaussian :=
  isWeaklyCleanRing_zLocFiveGaussian

end PositiveInstances

/-! ### Negative Separation Witnesses -/

section NegativeWitnesses

/-- `PowerSeries (ZMod 2)` is not a GSNC ring. -/
theorem not_isGSNCRing_powerSeries_zmod_two : ¬ IsGSNCRing (PowerSeries (ZMod 2)) := by
  intro _
  exact not_isGWNCRing_powerSeries (R := ZMod 2) inferInstance

/-- `ZMod 6` is not a GNC ring (`2` is a non-unit and is not `e + n`). -/
theorem not_isGNCRing_zmod_six : ¬ IsGNCRing (ZMod 6) := by
  intro hgnc
  have h2_nu : ¬ IsUnit (2 : ZMod 6) := fun hu ↦
    (by decide : (3 : ZMod 6) ≠ 0) (hu.mul_right_eq_zero.mp (by decide))
  have h22 : (2 : ZMod 6) * 2 ≠ 2 := by decide
  obtain ⟨e, n, he, ⟨k, hk⟩, hsum⟩ := IsGNCRing.isNilCleanElement_of_not_isUnit h2_nu
  let φ₂ : ZMod 6 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)
  let φ₃ : ZMod 6 →+* ZMod 3 := ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3)
  have h2_ne : ∀ {m : ZMod 6}, φ₂ m ≠ 0 → m ^ k = 0 → False := fun hne hpow ↦ by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact hne (eq_zero_of_pow_eq_zero (by rw [← map_pow, hpow, map_zero]))
  have h3_ne : ∀ {m : ZMod 6}, φ₃ m ≠ 0 → m ^ k = 0 → False := fun hne hpow ↦ by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact hne (eq_zero_of_pow_eq_zero (by rw [← map_pow, hpow, map_zero]))
  have hval : n.val < 6 := ZMod.val_lt n
  have hn0 : n = 0 := by
    match hv : n.val with
    | 0 => rw [← ZMod.natCast_zmod_val n, hv]; rfl
    | 1 =>
      exfalso
      have hn1 : n = 1 := by rw [← ZMod.natCast_zmod_val n, hv]; rfl
      exact h2_ne (by rw [hn1]; decide) hk
    | 2 =>
      exfalso
      have hn2 : n = 2 := by rw [← ZMod.natCast_zmod_val n, hv]; rfl
      exact h3_ne (by rw [hn2]; decide) hk
    | 3 =>
      exfalso
      have hn3 : n = 3 := by rw [← ZMod.natCast_zmod_val n, hv]; rfl
      exact h2_ne (by rw [hn3]; decide) hk
    | 4 =>
      exfalso
      have hn4 : n = 4 := by rw [← ZMod.natCast_zmod_val n, hv]; rfl
      exact h3_ne (by rw [hn4]; decide) hk
    | 5 =>
      exfalso
      have hn5 : n = 5 := by rw [← ZMod.natCast_zmod_val n, hv]; rfl
      exact h2_ne (by rw [hn5]; decide) hk
    | m + 6 => omega
  rw [hn0, add_zero] at hsum
  have he2 : e = 2 := hsum.symm
  rw [he2] at he
  exact h22 he.eq

/-- `ZMod 5` is not a weakly nil-clean ring (`2` is not `q ± e`). -/
theorem not_isWeaklyNilCleanRing_zmod_five : ¬ IsWeaklyNilCleanRing (ZMod 5) := by
  intro hwnc
  have h22 : (2 : ZMod 5) * 2 ≠ 2 := by decide
  have h33 : (3 : ZMod 5) * 3 ≠ 3 := by decide
  have hm2 : -(2 : ZMod 5) = 3 := rfl
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨e, he, hsub | hadd⟩ := IsWeaklyNilCleanRing.isWeaklyNilCleanElem (2 : ZMod 5)
  · have he2 : e = 2 := (sub_eq_zero.mp (IsReduced.eq_zero _ hsub)).symm
    rw [he2] at he
    exact h22 he.eq
  · have he3 : e = 3 := by
      have h0 : (2 : ZMod 5) + e = 0 := IsReduced.eq_zero _ hadd
      exact (eq_neg_of_add_eq_zero_right h0).trans hm2
    rw [he3] at he
    exact h33 he.eq

private lemma eq_zero_of_isIdempotentElem_trace_zero_zmod_three
    {E : Matrix (Fin 2) (Fin 2) (ZMod 3)} (hE : IsIdempotentElem E) (htr : E.trace = 0) :
    E = 0 := by
  have h1_tr : (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)).trace ≠ 0 := by decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  by_cases hdet : E.det = 0
  · have hsq : E * E = E.trace • E := by
      rw [matrix_fin_two_sq E, hdet, zero_smul, sub_zero]
    rw [hE.eq, htr, zero_smul] at hsq
    exact hsq
  · have hunit : IsUnit E := (Matrix.isUnit_iff_isUnit_det E).mpr (isUnit_iff_ne_zero.mpr hdet)
    have hE1 : E = 1 := (IsIdempotentElem.iff_eq_one_of_isUnit hunit).mp hE
    rw [hE1] at htr
    exact absurd htr h1_tr

private lemma not_isWeaklyNilCleanElem_diag_one_two_zmod_three :
    ¬ IsWeaklyNilCleanElem
      (Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then (1 : ZMod 3) else 2) else 0) := by
  have hB_tr : (Matrix.of fun i j : Fin 2 ↦
      if i = j then (if i = 0 then (1 : ZMod 3) else 2) else 0).trace = 0 := by decide
  have hB_det : (Matrix.of fun i j : Fin 2 ↦
      if i = j then (if i = 0 then (1 : ZMod 3) else 2) else 0).det ≠ 0 := by decide
  let B : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
    Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else 2) else 0
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro hwnc
  obtain ⟨E, hE, hsub | hadd⟩ := hwnc
  · obtain ⟨_, htr_sub, _⟩ := nilpotent_matrix_fin_two_props hsub
    have hE_tr : E.trace = 0 := by
      have h : B.trace - E.trace = 0 := by simpa [Matrix.trace_sub] using htr_sub
      rw [show B.trace = 0 from hB_tr, zero_sub, neg_eq_zero] at h
      exact h
    have hE0 : E = 0 := eq_zero_of_isIdempotentElem_trace_zero_zmod_three hE hE_tr
    rw [hE0, sub_zero] at hsub
    exact hB_det (nilpotent_matrix_fin_two_props hsub).1
  · obtain ⟨_, htr_add, _⟩ := nilpotent_matrix_fin_two_props hadd
    have hE_tr : E.trace = 0 := by
      have h : B.trace + E.trace = 0 := by simpa [Matrix.trace_add] using htr_add
      rw [show B.trace = 0 from hB_tr, zero_add] at h
      exact h
    have hE0 : E = 0 := eq_zero_of_isIdempotentElem_trace_zero_zmod_three hE hE_tr
    rw [hE0, add_zero] at hadd
    exact hB_det (nilpotent_matrix_fin_two_props hadd).1

/-- `Matrix (Fin 2) (Fin 2) (ZMod 3)` is not a weakly nil-clean ring. -/
theorem not_isWeaklyNilCleanRing_matrix_fin_two_zmod_three :
    ¬ IsWeaklyNilCleanRing (Matrix (Fin 2) (Fin 2) (ZMod 3)) := fun h ↦
  not_isWeaklyNilCleanElem_diag_one_two_zmod_three
    (@IsWeaklyNilCleanRing.isWeaklyNilCleanElem _ _ h _)

/-- `Matrix (Fin 2) (Fin 2) (ZMod 3)` is not a GNC ring. -/
theorem not_isGNCRing_matrix_fin_two_zmod_three :
    ¬ IsGNCRing (Matrix (Fin 2) (Fin 2) (ZMod 3)) := by
  have hA_det : (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (2 : ZMod 3) else 0).det = 0 :=
    by decide
  have hA_tr :
      (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (2 : ZMod 3) else 0).trace = 2 := by
    decide
  have hA1_det :
      ((Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (2 : ZMod 3) else 0) - 1).det ≠ 0 := by
    decide
  have h0_tr : (0 : Matrix (Fin 2) (Fin 2) (ZMod 3)).trace ≠ 2 := by decide
  let A : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else 0
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro hgnc
  have hA_nu : ¬ IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, show A.det = 0 from hA_det]
    exact not_isUnit_zero
  obtain ⟨E, N, hE, hN, hsum⟩ := IsGNCRing.isNilCleanElement_of_not_isUnit hA_nu
  obtain ⟨_, hN_tr, _⟩ := nilpotent_matrix_fin_two_props hN
  have hE_tr : E.trace = 2 := by
    have h := congrArg Matrix.trace hsum
    rw [Matrix.trace_add, hN_tr, add_zero] at h
    exact hA_tr ▸ h.symm
  by_cases hdet : E.det = 0
  · have hsq : E * E = E.trace • E := by
      rw [matrix_fin_two_sq E, hdet, zero_smul, sub_zero]
    rw [hE.eq, hE_tr] at hsq
    have h2eq : E + E = E := by
      calc E + E = (2 : ZMod 3) • E := (two_smul (ZMod 3) E).symm
        _ = E := hsq.symm
    have hE0 : E = 0 := by
      calc E = E + E - E := (add_sub_cancel_right E E).symm
        _ = E - E := by rw [h2eq]
        _ = 0 := sub_self E
    rw [hE0] at hE_tr
    exact h0_tr hE_tr
  · have hE_unit : IsUnit E := (Matrix.isUnit_iff_isUnit_det E).mpr (isUnit_iff_ne_zero.mpr hdet)
    have hE1 : E = 1 := (IsIdempotentElem.iff_eq_one_of_isUnit hE_unit).mp hE
    have hN_eq : N = A - 1 := by
      rw [hE1] at hsum
      exact eq_sub_of_add_eq' hsum.symm
    have hN_det : N.det = 0 := (nilpotent_matrix_fin_two_props hN).1
    rw [hN_eq] at hN_det
    exact hA1_det hN_det

/-- `Matrix (Fin 2) (Fin 2) (ZMod 6)` is not a GWNC ring. -/
theorem not_isGWNCRing_matrix_fin_two_zmod_six :
    ¬ IsGWNCRing (Matrix (Fin 2) (Fin 2) (ZMod 6)) := by
  intro hgwnc
  have hprod : IsGWNCRing
      (Matrix (Fin 2) (Fin 2) (ZMod 2) × Matrix (Fin 2) (Fin 2) (ZMod 3)) :=
    (isGWNCRing_iff_of_ringEquiv matrixFinTwoZModSixEquiv).mp hgwnc
  let B : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
    Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else 2) else 0
  have hnu : ¬ IsUnit ((0 : Matrix (Fin 2) (Fin 2) (ZMod 2)), B) := by
    rw [Prod.isUnit_iff]
    exact fun h ↦ not_isUnit_zero h.1
  have hwnc_prod : IsWeaklyNilCleanElem ((0 : Matrix (Fin 2) (Fin 2) (ZMod 2)), B) :=
    @IsGWNCRing.isWeaklyNilCleanElem_of_not_isUnit _ _ hprod _ hnu
  exact not_isWeaklyNilCleanElem_diag_one_two_zmod_three
    (hwnc_prod.map (RingHom.snd (Matrix (Fin 2) (Fin 2) (ZMod 2))
      (Matrix (Fin 2) (Fin 2) (ZMod 3))))

/-- `Matrix (Fin 2) (Fin 2) (ZMod 2) × Matrix (Fin 2) (Fin 2) (ZMod 2)` is not a GSNC ring. -/
theorem not_isGSNCRing_prod_matrix_fin_two_zmod_two :
    ¬ IsGSNCRing (Matrix (Fin 2) (Fin 2) (ZMod 2) × Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
  intro hgsnc
  let U : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 0 else 1
  let V : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 0 else 1
  have hUV : U * V = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hVU : V * U = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hU_unit : IsUnit U := ⟨⟨U, V, hUV, hVU⟩, rfl⟩
  have hV_unit : IsUnit V := ⟨⟨V, U, hVU, hUV⟩, rfl⟩
  have hnu : ¬ IsUnit (U, (0 : Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
    rw [Prod.isUnit_iff]
    exact fun h ↦ not_isUnit_zero h.2
  have hsnc_U : Ring.IsStronglyNilCleanElement U :=
    (IsGSNCRing.isStronglyNilCleanElement_of_not_isUnit hnu).map
      (RingHom.fst (Matrix (Fin 2) (Fin 2) (ZMod 2)) (Matrix (Fin 2) (Fin 2) (ZMod 2)))
  obtain ⟨N, ⟨k, hk⟩, hUN⟩ :=
    (Ring.isStronglyNilCleanElement_iff_isUnipotentElement_of_isUnit hU_unit).mp hsnc_U
  have hNV : N = V := by
    have h1 : N = U - 1 := eq_sub_of_add_eq' hUN.symm
    rw [h1]
    ext i j; fin_cases i <;> fin_cases j <;> decide
  rw [hNV] at hk
  exact (hV_unit.pow k).ne_zero hk

/-- Explicit witness matrix `[[0, -2], [1, 1]]` in `Matrix (Fin 2) (Fin 2) ZLocTwo` that is clean
without being strongly clean. -/
def zLocTwoCleanNotStronglyCleanWitness : Matrix (Fin 2) (Fin 2) ZLocTwo :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => -2
    | 1, 0 => 1
    | 1, 1 => 1

/-- Definitional unfolding of `zLocTwoCleanNotStronglyCleanWitness`. -/
theorem zLocTwoCleanNotStronglyCleanWitness_def :
    zLocTwoCleanNotStronglyCleanWitness =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => (0 : ZLocTwo)
        | 0, 1 => -2
        | 1, 0 => 1
        | 1, 1 => 1 := rfl

/-- The `(0, 0)`-entry of `zLocTwoCleanNotStronglyCleanWitness` equals `0`. -/
@[simp, grind =]
theorem zLocTwoCleanNotStronglyCleanWitness_apply_zero_zero :
    zLocTwoCleanNotStronglyCleanWitness 0 0 = 0 := rfl

/-- The `(0, 1)`-entry of `zLocTwoCleanNotStronglyCleanWitness` equals `-2`. -/
@[simp, grind =]
theorem zLocTwoCleanNotStronglyCleanWitness_apply_zero_one :
    zLocTwoCleanNotStronglyCleanWitness 0 1 = -2 := rfl

/-- The `(1, 0)`-entry of `zLocTwoCleanNotStronglyCleanWitness` equals `1`. -/
@[simp, grind =]
theorem zLocTwoCleanNotStronglyCleanWitness_apply_one_zero :
    zLocTwoCleanNotStronglyCleanWitness 1 0 = 1 := rfl

/-- The `(1, 1)`-entry of `zLocTwoCleanNotStronglyCleanWitness` equals `1`. -/
@[simp, grind =]
theorem zLocTwoCleanNotStronglyCleanWitness_apply_one_one :
    zLocTwoCleanNotStronglyCleanWitness 1 1 = 1 := rfl

/-- `zLocTwoCleanNotStronglyCleanWitness` is not strongly clean in `Matrix (Fin 2) (Fin 2) ZLocTwo`.
-/
theorem not_isStronglyCleanElem_zLocTwoCleanNotStronglyCleanWitness :
    ¬ Ring.IsStronglyCleanElem zLocTwoCleanNotStronglyCleanWitness := by
  let A := zLocTwoCleanNotStronglyCleanWitness
  let toRat : ZLocTwo →+* ℚ := atPrimeIntToRat (Ideal.span ({(2 : ℤ)} : Set ℤ))
  have hdetA : A.det = algebraMap ℤ ZLocTwo 2 := by
    simp [A, Matrix.det_fin_two]
  have hdetA1 : (A - 1).det = algebraMap ℤ ZLocTwo 2 := by
    simp [A, Matrix.det_fin_two]
  have hA_nu : ¬ IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, hdetA]
    exact not_isUnit_algebraMap_two_zLocTwo
  have hA1_nu : ¬ IsUnit (A - 1) := by
    rw [Matrix.isUnit_iff_isUnit_det, hdetA1]
    exact not_isUnit_algebraMap_two_zLocTwo
  rintro ⟨E, U, hE, hU, hcomm, hsum⟩
  have hU_eq : U = A - E := eq_sub_of_add_eq' hsum.symm
  have hcomm_EA : E * A = A * E := by
    rw [show A = E + U from hsum, mul_add, add_mul, hE.eq, hcomm.eq]
  have hE_det_sq : E.det * E.det = E.det := by
    rw [← Matrix.det_mul, hE.eq]
  have hE_det01 : E.det = 0 ∨ E.det = 1 := by
    have hfac : E.det * (E.det - 1) = 0 := by linear_combination hE_det_sq
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases hE_det01 with hdet0 | hdet1
  · by_cases hE0 : E = 0
    · rw [hE0, sub_zero] at hU_eq
      exact hA_nu (hU_eq ▸ hU)
    · let Eℚ : Matrix (Fin 2) (Fin 2) ℚ := E.map toRat
      let Aℚ : Matrix (Fin 2) (Fin 2) ℚ := A.map toRat
      have hEℚ_ne : Eℚ ≠ 0 := fun h0 ↦ hE0 (Matrix.ext fun i j ↦
        atPrimeIntToRat_injective (Ideal.span ({(2 : ℤ)} : Set ℤ))
          (by simpa [Eℚ] using congrFun (congrFun h0 i) j))
      have hEℚ_idem : Eℚ * Eℚ = Eℚ := by
        ext i j
        have h := congrFun (congrFun hE.eq i) j
        simpa [Eℚ, Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul] using
          congrArg toRat h
      have hEℚ_det : Eℚ.det = 0 := by
        simpa [Eℚ, Matrix.det_fin_two, map_sub, map_mul] using congrArg toRat hdet0
      have hEℚ_sq : Eℚ = Eℚ.trace • Eℚ := by
        have h := matrix_fin_two_sq Eℚ
        rw [hEℚ_idem, hEℚ_det, zero_smul, sub_zero] at h
        exact h
      have hEℚ_tr : Eℚ.trace = 1 := by
        have hex : ∃ i j : Fin 2, Eℚ i j ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hEℚ_ne (Matrix.ext hall)
        obtain ⟨i, j, hij⟩ := hex
        have hmul : Eℚ.trace * Eℚ i j = 1 * Eℚ i j := by
          have h := congrFun (congrFun hEℚ_sq i) j
          simpa [Matrix.smul_apply, smul_eq_mul] using h.symm
        exact mul_right_cancel₀ hij hmul
      have hcommℚ : Eℚ * Aℚ = Aℚ * Eℚ := by
        ext i j
        have h := congrFun (congrFun hcomm_EA i) j
        simpa [Eℚ, Aℚ, Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul] using
          congrArg toRat h
      have h00 : toRat (E 0 1) = -2 * toRat (E 1 0) := by
        have h := congrFun (congrFun hcommℚ 0) 0
        simp only [Eℚ, Aℚ, A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply,
          zLocTwoCleanNotStronglyCleanWitness_apply_zero_zero,
          zLocTwoCleanNotStronglyCleanWitness_apply_zero_one,
          zLocTwoCleanNotStronglyCleanWitness_apply_one_zero,
          map_zero, map_neg, map_ofNat, map_one] at h
        linarith
      have h10 : toRat (E 1 1) = toRat (E 0 0) + toRat (E 1 0) := by
        have h := congrFun (congrFun hcommℚ 1) 0
        simp only [Eℚ, Aℚ, A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply,
          zLocTwoCleanNotStronglyCleanWitness_apply_zero_zero,
          zLocTwoCleanNotStronglyCleanWitness_apply_one_zero,
          zLocTwoCleanNotStronglyCleanWitness_apply_one_one,
          map_zero, map_one] at h
        linarith
      have htr_val : toRat (E 0 0) + toRat (E 1 1) = 1 := by
        simpa [Eℚ, Matrix.trace_fin_two] using hEℚ_tr
      have hdet_val : toRat (E 0 0) * toRat (E 1 1) - toRat (E 0 1) * toRat (E 1 0) = 0 := by
        simpa [Eℚ, Matrix.det_fin_two] using hEℚ_det
      have h11 : toRat (E 1 1) = 1 - toRat (E 0 0) := by linarith
      have h10' : toRat (E 1 0) = 1 - 2 * toRat (E 0 0) := by linarith
      have h01' : toRat (E 0 1) = -2 * (1 - 2 * toRat (E 0 0)) := by linarith
      have hquad : 7 * (toRat (E 0 0)) ^ 2 - 7 * toRat (E 0 0) + 2 = 0 := by
        rw [h11, h01', h10'] at hdet_val
        linarith
      have hsq : (14 * toRat (E 0 0) - 7) ^ 2 = -7 := by linear_combination 28 * hquad
      linarith [sq_nonneg (14 * toRat (E 0 0) - 7)]
  · have hE_unit : IsUnit E := (Matrix.isUnit_iff_isUnit_det E).mpr (hdet1 ▸ isUnit_one)
    have hE1 : E = 1 := (IsIdempotentElem.iff_eq_one_of_isUnit hE_unit).mp hE
    rw [hE1] at hU_eq
    exact hA1_nu (hU_eq ▸ hU)

/-- `Matrix (Fin 2) (Fin 2) ZLocTwo` is not a strongly clean ring. -/
theorem not_isStronglyCleanRing_matrix_fin_two_zLocTwo :
    ¬ Ring.IsStronglyCleanRing (Matrix (Fin 2) (Fin 2) ZLocTwo) := fun h ↦
  not_isStronglyCleanElem_zLocTwoCleanNotStronglyCleanWitness (h.isStronglyCleanElem _)

/-- Explicit witness `-2 - i` in `ZLocFiveGaussian` that is weakly clean without being clean. -/
noncomputable def zLocFiveGaussianWeaklyCleanNotCleanWitness : ZLocFiveGaussian :=
  -AdjoinRoot.of (Polynomial.X ^ 2 + 1 : Polynomial ZLocFive) 2 -
    AdjoinRoot.root (Polynomial.X ^ 2 + 1 : Polynomial ZLocFive)

/-- Definitional unfolding of `zLocFiveGaussianWeaklyCleanNotCleanWitness`. -/
theorem zLocFiveGaussianWeaklyCleanNotCleanWitness_def :
    zLocFiveGaussianWeaklyCleanNotCleanWitness =
      -AdjoinRoot.of (Polynomial.X ^ 2 + 1 : Polynomial ZLocFive) 2 -
        AdjoinRoot.root (Polynomial.X ^ 2 + 1 : Polynomial ZLocFive) := rfl

/-- `zLocFiveGaussianWeaklyCleanNotCleanWitness` is not clean in `ZLocFiveGaussian`. -/
theorem not_isCleanElem_zLocFiveGaussianWeaklyCleanNotCleanWitness :
    ¬ Ring.IsCleanElem zLocFiveGaussianWeaklyCleanNotCleanWitness := by
  let x := zLocFiveGaussianWeaklyCleanNotCleanWitness
  have hpi_x : zLocFiveGaussianPi x = (1, 0) := by
    have h2 : zLocFiveToZModFive (2 : ZLocFive) = 2 := by
      simpa using zLocFiveToZModFive_algebraMap 2
    change zLocFiveGaussianPi
        (-AdjoinRoot.of gaussianPoly 2 - AdjoinRoot.root gaussianPoly) = (1, 0)
    rw [map_sub, map_neg, zLocFiveGaussianPi_of, zLocFiveGaussianPi_root, h2]
    exact Prod.ext (by decide) (by decide)
  have hpi_x1 : zLocFiveGaussianPi (x - 1) = (0, 4) := by
    rw [map_sub, map_one, hpi_x]
    exact Prod.ext (by decide) (by decide)
  have : Nontrivial (ZMod 5) := ⟨⟨0, 1, by decide⟩⟩
  rintro ⟨e, u, he, hu, hsum⟩
  rcases zLocFiveGaussian_idempotent_eq_zero_or_one he with rfl | rfl
  · have hux : u = x := by rw [zero_add] at hsum; exact hsum.symm
    have hpi_unit : IsUnit (zLocFiveGaussianPi x) :=
      (isUnit_zLocFiveGaussian_iff x).mp (hux ▸ hu)
    rw [hpi_x, Prod.isUnit_iff] at hpi_unit
    exact not_isUnit_zero hpi_unit.2
  · have hux1 : u = x - 1 := eq_sub_of_add_eq' hsum.symm
    have hpi_unit : IsUnit (zLocFiveGaussianPi (x - 1)) :=
      (isUnit_zLocFiveGaussian_iff (x - 1)).mp (hux1 ▸ hu)
    rw [hpi_x1, Prod.isUnit_iff] at hpi_unit
    exact not_isUnit_zero hpi_unit.1

/-- `ZLocFiveGaussian` is not a clean ring. -/
theorem not_isCleanRing_zLocFiveGaussian : ¬ Ring.IsCleanRing ZLocFiveGaussian := fun h ↦
  not_isCleanElem_zLocFiveGaussianWeaklyCleanNotCleanWitness (h.isCleanElem _)

end NegativeWitnesses

/-! ### Combined Separation Theorems -/

section SeparationTheorems

/-- Separation witness for GSNC vs strongly nil-clean: `Matrix (Fin 2) (Fin 2) (ZMod 2)` is GSNC
but not strongly nil-clean. -/
theorem example_gsnc_not_stronglyNilClean :
    IsGSNCRing (Matrix (Fin 2) (Fin 2) (ZMod 2)) ∧
      ¬ Ring.IsStronglyNilCleanRing (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
  ⟨inferInstance, Matrix.not_isStronglyNilCleanRing_fin_two_zmod_two⟩

/-- Separation witness for strongly clean vs GSNC: `PowerSeries (ZMod 2)` is strongly clean but
not GSNC. -/
theorem example_stronglyClean_not_gsnc :
    Ring.IsStronglyCleanRing (PowerSeries (ZMod 2)) ∧ ¬ IsGSNCRing (PowerSeries (ZMod 2)) :=
  ⟨inferInstance, not_isGSNCRing_powerSeries_zmod_two⟩

/-- Separation witness for GNC vs nil-clean: `ZMod 3` is GNC but not nil-clean. -/
theorem example_gnc_not_nilClean :
    IsGNCRing (ZMod 3) ∧ ¬ Ring.IsNilCleanRing (ZMod 3) :=
  ⟨inferInstance, Ring.not_isNilCleanRing_zmod_three⟩

/-- Separation witness for clean vs GNC: `ZMod 6` is clean but not GNC. -/
theorem example_clean_not_gnc :
    Ring.IsCleanRing (ZMod 6) ∧ ¬ IsGNCRing (ZMod 6) :=
  ⟨inferInstance, not_isGNCRing_zmod_six⟩

/-- Separation witness for GWNC vs weakly nil-clean: `ZMod 5` is GWNC but not weakly nil-clean. -/
theorem example_gwnc_not_weaklyNilClean :
    IsGWNCRing (ZMod 5) ∧ ¬ IsWeaklyNilCleanRing (ZMod 5) :=
  ⟨inferInstance, not_isWeaklyNilCleanRing_zmod_five⟩

/-- Separation witness for weakly clean vs GWNC: `Matrix (Fin 2) (Fin 2) (ZMod 6)` is weakly clean
but not GWNC. -/
theorem example_weaklyClean_not_gwnc :
    IsWeaklyCleanRing (Matrix (Fin 2) (Fin 2) (ZMod 6)) ∧
      ¬ IsGWNCRing (Matrix (Fin 2) (Fin 2) (ZMod 6)) :=
  ⟨inferInstance, not_isGWNCRing_matrix_fin_two_zmod_six⟩

/-- Separation witness for nil-clean vs strongly nil-clean: `Matrix (Fin 2) (Fin 2) (ZMod 2)` is
nil-clean but not strongly nil-clean. -/
theorem example_nilClean_not_stronglyNilClean :
    Ring.IsNilCleanRing (Matrix (Fin 2) (Fin 2) (ZMod 2)) ∧
      ¬ Ring.IsStronglyNilCleanRing (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
  ⟨inferInstance, Matrix.not_isStronglyNilCleanRing_fin_two_zmod_two⟩

/-- Separation witness for weakly nil-clean vs nil-clean: `ZMod 3` is weakly nil-clean but not
nil-clean. -/
theorem example_weaklyNilClean_not_nilClean :
    IsWeaklyNilCleanRing (ZMod 3) ∧ ¬ Ring.IsNilCleanRing (ZMod 3) :=
  ⟨inferInstance, Ring.not_isNilCleanRing_zmod_three⟩

/-- Separation witness for GNC vs GSNC:
`Matrix (Fin 2) (Fin 2) (ZMod 2) × Matrix (Fin 2) (Fin 2) (ZMod 2)` is GNC but not GSNC. -/
theorem example_gnc_not_gsnc :
    IsGNCRing (Matrix (Fin 2) (Fin 2) (ZMod 2) × Matrix (Fin 2) (Fin 2) (ZMod 2)) ∧
      ¬ IsGSNCRing (Matrix (Fin 2) (Fin 2) (ZMod 2) × Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
  ⟨inferInstance, not_isGSNCRing_prod_matrix_fin_two_zmod_two⟩

/-- Separation witness for GWNC vs GNC: `Matrix (Fin 2) (Fin 2) (ZMod 3)` is GWNC but not GNC. -/
theorem example_gwnc_not_gnc :
    IsGWNCRing (Matrix (Fin 2) (Fin 2) (ZMod 3)) ∧
      ¬ IsGNCRing (Matrix (Fin 2) (Fin 2) (ZMod 3)) :=
  ⟨inferInstance, not_isGNCRing_matrix_fin_two_zmod_three⟩

/-- Separation witness for clean vs strongly clean: `Matrix (Fin 2) (Fin 2) ZLocTwo` is clean
but not strongly clean. -/
theorem example_clean_not_stronglyClean :
    Ring.IsCleanRing (Matrix (Fin 2) (Fin 2) ZLocTwo) ∧
      ¬ Ring.IsStronglyCleanRing (Matrix (Fin 2) (Fin 2) ZLocTwo) :=
  ⟨isCleanRing_matrix_fin_two_zLocTwo, not_isStronglyCleanRing_matrix_fin_two_zLocTwo⟩

/-- Separation witness for weakly clean vs clean: `ZLocFiveGaussian` is weakly clean but not
clean. -/
theorem example_weaklyClean_not_clean :
    IsWeaklyCleanRing ZLocFiveGaussian ∧ ¬ Ring.IsCleanRing ZLocFiveGaussian :=
  ⟨isWeaklyCleanRing_zLocFiveGaussian, not_isCleanRing_zLocFiveGaussian⟩

end SeparationTheorems

end Papers.arxiv_2407_10232

end
