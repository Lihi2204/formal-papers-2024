module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Gaál, "On the monogenity of totally
   complex pure octic fields", arXiv:2402.09293 (v1), https://arxiv.org/abs/2402.09293. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.NumberField.IndexForm.PureOctic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.NumberTheory.NumberField.Monogenic

import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.NumberField.Index.Discriminant
import TauCeti.RingTheory.Polynomial.Eisenstein.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Radical Monogenicity, Integral Bases, and Parameter Census of Pure Octic Fields

This module proves the necessary and sufficient arithmetic criterion for `α = m^(1/8)` to generate
a power integral basis in a pure octic number field `K = ℚ(α)` (`minpoly ℤ α = X^8 - m`),
establishes existence of genuine pure octic number fields `ℚ[X] / (X^8 - m)` for every square-free
`m ≠ 0, 1`, counts the `2024` totally complex pure octic fields in `-5000 < m < 0` satisfying the
monogenicity criterion, constructs the power integral basis `(1, α, ..., α^7)` and split quadratic
coordinates `γ = W + X α + Y α^2 + Z α^3`, and proves that for `m = -1` the four canonical powers
`α, α^5, α^3, α^7` are pairwise inequivalent generators of power integral bases.

## Main declarations

* `Papers.arxiv_2402_09293.irreducible_X_pow_eight_sub_C_int`,
  `Papers.arxiv_2402_09293.irreducible_X_pow_eight_sub_C_rat`: irreducibility of `X^8 - m` over
  `ℤ` and `ℚ` for every square-free integer `m ≠ 0, 1`.
* `Papers.arxiv_2402_09293.PureOcticField`,
  `Papers.arxiv_2402_09293.pureOcticRoot`,
  `Papers.arxiv_2402_09293.minpoly_pureOcticRoot`,
  `Papers.arxiv_2402_09293.adjoin_rat_pureOcticRoot`: concrete pure octic number field
  `AdjoinRoot (X^8 - C (m : ℚ))` with canonical generator `α : 𝓞 K`.
* `Papers.arxiv_2402_09293.isRingMonogenizer_iff_isPureOcticMonogenicParam`: `α` generates a
  power integral basis of `K = ℚ(α)` (`minpoly ℤ α = X^8 - m`, `m ≠ 0`) if and only if
  `m ≠ 1`, `Squarefree m`, and `m % 4 ≠ 1`.
* `Papers.arxiv_2402_09293.pureOcticMonogenicParamsNeg5000`,
  `Papers.arxiv_2402_09293.card_pureOcticMonogenicParamsNeg5000`: exact census showing there are
  `2024` integers `m` with `-5000 < m < 0` satisfying `IsPureOcticMonogenicParam m`.
* `Papers.arxiv_2402_09293.pureOcticIntBasis`,
  `Papers.arxiv_2402_09293.pureOcticSplitEval`,
  `Papers.arxiv_2402_09293.HasPureOcticCoordBound`: integral power basis `(1, α, ..., α^7)`,
  coordinate representation `(1, α, α^2, α^3, √m, α√m, α^2√m, α^3√m)`, and the `< 10^200`
  coordinate bound.
* `Papers.arxiv_2402_09293.isRingMonogenizer_canonical_neg_one`,
  `Papers.arxiv_2402_09293.pairwise_inequiv_canonical_neg_one`: for `m = -1`, all four elements
  `α, i α = α^5, α^3, i α^3 = α^7` generate power integral bases of `K` and are pairwise
  inequivalent up to sign and `ℤ`-translation.

## Source correspondence

Corresponds to Section 1 and Section 2 of `main.tex`
(`arXiv:2402.09293v1`):
* Proposition (`main.tex:137-142`): `isRingMonogenizer_iff_isPureOcticMonogenicParam`.
* Field count (`main.tex:71-72, 145-146`): `card_pureOcticMonogenicParamsNeg5000`.
* Integral basis and Equation (1) (`\label{gg}`, `main.tex:148-166`): `pureOcticIntBasis`,
  `pureOcticSplitEval`, `exists_unique_pureOcticSplitCoords`.
* Coordinate bound Equation (2) (`\label{100}`, `main.tex:170-171`): `HasPureOcticCoordBound`.
* Exceptional `m = -1` generators and Conjecture (`main.tex:180-193`):
  `isRingMonogenizer_canonical_neg_one`, `pairwise_inequiv_canonical_neg_one`,
  `conjecture_implies_canonical_on_neg5000`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2402_09293/Counterexample.lean` for the
Section 4 non-principal ideal class discrepancy (`m = -5`). All Section 2 propositions, bases, and
parameter counts in this module hold unconditionally as stated.
-/

public section

namespace TauCeti.NumberField

/-- Compatibility alias for `PaperLib.NumberField.IsRingMonogenizer`. -/
abbrev IsRingMonogenizer {O : Type*} [CommRing O] (α : O) : Prop :=
  PaperLib.NumberField.IsRingMonogenizer α

/-- Compatibility alias for `PaperLib.NumberField.isRingMonogenizer_def`. -/
theorem isRingMonogenizer_def {O : Type*} [CommRing O] {α : O} :
    IsRingMonogenizer α ↔ Algebra.adjoin ℤ ({α} : Set O) = ⊤ :=
  PaperLib.NumberField.isRingMonogenizer_def

end TauCeti.NumberField

open scoped NumberField
open Polynomial PaperLib

namespace Papers.arxiv_2402_09293

/-! ### Shifted Eisenstein dyadic polynomial and irreducibility of `X^8 - m` -/

private theorem shifted_X_pow_eight_sub_C_eq (m : ℤ) :
    ((X + 1 : ℤ[X]) ^ 8 - C m) =
      X ^ 8 + 8 * X ^ 7 + 28 * X ^ 6 + 56 * X ^ 5 + 70 * X ^ 4 +
        56 * X ^ 3 + 28 * X ^ 2 + 8 * X + C (1 - m) := by
  rw [C_sub, map_one]
  ring

private theorem isEisensteinAt_two_shifted_eight {m : ℤ} (hm4 : m % 4 = 3) :
    ((X + 1 : ℤ[X]) ^ 8 - C m).IsEisensteinAt (Ideal.span {(2 : ℤ)}) := by
  have hmonic : ((X + 1 : ℤ[X]) ^ 8 - C m).Monic := by
    rw [shifted_X_pow_eight_sub_C_eq]
    monicity!
  have hdeg : ((X + 1 : ℤ[X]) ^ 8 - C m).natDegree = 8 := by
    rw [shifted_X_pow_eight_sub_C_eq]
    compute_degree!
  have hne_top : (Ideal.span {(2 : ℤ)} : Ideal ℤ) ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    decide
  refine hmonic.isEisensteinAt_of_mem_of_notMem hne_top (fun {i} hi ↦ ?_) ?_
  · rw [hdeg] at hi
    rw [Ideal.mem_span_singleton, shifted_X_pow_eight_sub_C_eq]
    interval_cases i <;>
      simp only [coeff_add, coeff_X_pow, coeff_ofNat_mul, coeff_X, coeff_C] <;>
      omega
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, shifted_X_pow_eight_sub_C_eq]
    simp only [coeff_add, coeff_X_pow, coeff_ofNat_mul, coeff_X, coeff_C]
    intro hdvd
    have h4 : (4 : ℤ) ∣ 1 - m := by simpa using hdvd
    omega

private theorem isEisensteinAt_prime_X_pow_eight_sub_C {m : ℤ} (hsf : Squarefree m)
    {p : ℕ} (hp : p.Prime) (hpm : (p : ℤ) ∣ m) :
    (X ^ 8 - C m : ℤ[X]).IsEisensteinAt (Ideal.span {(p : ℤ)}) := by
  refine TauCeti.isEisensteinAt_X_pow_sub_C ?_ ?_ (by decide)
  · exact Ideal.mem_span_singleton.mpr hpm
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    intro hp2
    have hpu : ¬ IsUnit (p : ℤ) := by
      rw [Int.isUnit_iff]
      have hp2' := hp.two_le
      omega
    exact hpu (hsf (p : ℤ) (by simpa [sq] using hp2))

/-- For every square-free integer `m ≠ 0, 1`, the polynomial `X^8 - m` is irreducible in `ℤ[X]`. -/
theorem irreducible_X_pow_eight_sub_C_int {m : ℤ} (hm0 : m ≠ 0) (hm1 : m ≠ 1)
    (hsf : Squarefree m) : Irreducible (X ^ 8 - C m : ℤ[X]) := by
  have hmonic : (X ^ 8 - C m : ℤ[X]).Monic := monic_X_pow_sub_C m (by decide)
  by_cases hm_neg1 : m = -1
  · subst hm_neg1
    have heis : ((X + 1 : ℤ[X]) ^ 8 - C (-1 : ℤ)).IsEisensteinAt (Ideal.span {(2 : ℤ)}) :=
      isEisensteinAt_two_shifted_eight (by decide)
    have hmonic' : ((X + 1 : ℤ[X]) ^ 8 - C (-1 : ℤ)).Monic := by
      rw [shifted_X_pow_eight_sub_C_eq]
      monicity!
    have hdeg8 : ((X + 1 : ℤ[X]) ^ 8 - C (-1 : ℤ)).natDegree = 8 := by
      rw [shifted_X_pow_eight_sub_C_eq]
      compute_degree!
    have hdeg' : 0 < ((X + 1 : ℤ[X]) ^ 8 - C (-1 : ℤ)).natDegree := by omega
    have hp2 : (Ideal.span {(2 : ℤ)} : Ideal ℤ).IsPrime :=
      (Ideal.span_singleton_prime (by decide)).mpr Int.prime_two
    have hirr_shift : Irreducible ((X + 1 : ℤ[X]) ^ 8 - C (-1 : ℤ)) :=
      heis.irreducible hp2 hmonic'.isPrimitive hdeg'
    let e : ℤ[X] ≃+* ℤ[X] :=
      { toFun := fun f ↦ f.comp (X + 1)
        invFun := fun f ↦ f.comp (X - 1)
        left_inv := fun f ↦ by simp [comp_assoc]
        right_inv := fun f ↦ by simp [comp_assoc]
        map_mul' := fun f g ↦ by simp [mul_comp]
        map_add' := fun f g ↦ by simp [add_comp] }
    have he : e (X ^ 8 - C (-1 : ℤ)) = (X + 1 : ℤ[X]) ^ 8 - C (-1 : ℤ) := by
      simp [e]
    exact (MulEquiv.irreducible_iff e.toMulEquiv).mp (he ▸ hirr_shift)
  · have habs : m.natAbs ≠ 1 := by
      intro h1
      rcases Int.natAbs_eq_iff.mp h1 with rfl | rfl
      · exact hm1 rfl
      · exact hm_neg1 rfl
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd habs
    have hpm : (p : ℤ) ∣ m := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hpdvd)
    have heis := isEisensteinAt_prime_X_pow_eight_sub_C hsf hp hpm
    have hp_prime : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsPrime :=
      (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr
        (Nat.prime_iff_prime_int.mp hp)
    have hdeg : 0 < (X ^ 8 - C m : ℤ[X]).natDegree := by
      rw [natDegree_X_pow_sub_C]
      decide
    exact heis.irreducible hp_prime hmonic.isPrimitive hdeg

/-- For every square-free integer `m ≠ 0, 1`, the polynomial `X^8 - m` is irreducible in `ℚ[X]`. -/
theorem irreducible_X_pow_eight_sub_C_rat {m : ℤ} (hm0 : m ≠ 0) (hm1 : m ≠ 1)
    (hsf : Squarefree m) : Irreducible (X ^ 8 - C (m : ℚ) : ℚ[X]) := by
  have hmonic : (X ^ 8 - C m : ℤ[X]).Monic := monic_X_pow_sub_C m (by decide)
  have hirr := (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ) hmonic).mp
    (irreducible_X_pow_eight_sub_C_int hm0 hm1 hsf)
  simpa using hirr

private theorem coe_aeval_int_eq {K : Type*} [Field K] (θ : 𝓞 K) (P : ℤ[X]) :
    ((aeval θ P : 𝓞 K) : K) = aeval (θ : K) P := by
  rw [NumberField.RingOfIntegers.coe_eq_algebraMap, ← aeval_algebraMap_apply]

private theorem minpoly_int_coe_eq {K : Type*} [Field K] [NumberField K] (θ : 𝓞 K) :
    minpoly ℤ (θ : K) = minpoly ℤ θ := by
  have hintK : IsIntegral ℤ (θ : K) := θ.isIntegral_coe
  have hint : IsIntegral ℤ θ := θ.isIntegral
  have hdvd1 : minpoly ℤ (θ : K) ∣ minpoly ℤ θ := by
    refine minpoly.isIntegrallyClosed_dvd hintK ?_
    rw [← coe_aeval_int_eq, minpoly.aeval]
    rfl
  have hdvd2 : minpoly ℤ θ ∣ minpoly ℤ (θ : K) := by
    refine minpoly.isIntegrallyClosed_dvd hint ?_
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    rw [map_zero, ← aeval_algebraMap_apply, ← NumberField.RingOfIntegers.coe_eq_algebraMap,
      minpoly.aeval]
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
    (minpoly.monic hintK) hdvd2 (Polynomial.natDegree_le_of_dvd hdvd1 (minpoly.ne_zero hint))

/-! ### Concrete pure octic number field carrier `ℚ[X] / (X^8 - m)` -/

/-- Concrete pure octic number field `ℚ[X] / (X^8 - m)` associated to an integer `m`. -/
abbrev PureOcticField (m : ℤ) : Type :=
  AdjoinRoot (X ^ 8 - C (m : ℚ) : ℚ[X])

/-- Fact bundle witnessing irreducibility of `X^8 - m` over `ℚ` for square-free `m ≠ 0, 1`. -/
theorem fact_irreducible_X_pow_eight_sub_C_rat {m : ℤ} (hm0 : m ≠ 0) (hm1 : m ≠ 1)
    (hsf : Squarefree m) : Fact (Irreducible (X ^ 8 - C (m : ℚ) : ℚ[X])) :=
  ⟨irreducible_X_pow_eight_sub_C_rat hm0 hm1 hsf⟩

section ConcreteModel

variable {m : ℤ} [Fact (Irreducible (X ^ 8 - C (m : ℚ) : ℚ[X]))]

/-- `PureOcticField m` is a `NumberField` whenever `X^8 - m` is irreducible over `ℚ`. -/
instance instNumberFieldPureOcticField : NumberField (PureOcticField m) where
  to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ (PureOcticField m)).injective
  to_finiteDimensional := by
    have hne : (X ^ 8 - C (m : ℚ) : ℚ[X]) ≠ 0 :=
      (Fact.out : Irreducible (X ^ 8 - C (m : ℚ) : ℚ[X])).ne_zero
    exact (AdjoinRoot.powerBasis hne).finite

private theorem pureOcticField_root_pow_eight :
    (AdjoinRoot.root (X ^ 8 - C (m : ℚ) : ℚ[X])) ^ 8 = (m : PureOcticField m) := by
  have h := AdjoinRoot.eval₂_root (X ^ 8 - C (m : ℚ) : ℚ[X])
  rw [eval₂_sub, eval₂_X_pow, eval₂_C, ← AdjoinRoot.algebraMap_eq, sub_eq_zero] at h
  exact h.trans (map_intCast (algebraMap ℚ (PureOcticField m)) m)

/-- The canonical radical generator `α = m^(1/8)` in the ring of integers of `PureOcticField m`. -/
noncomputable def pureOcticRoot (m : ℤ)
    [Fact (Irreducible (X ^ 8 - C (m : ℚ) : ℚ[X]))] : 𝓞 (PureOcticField m) :=
  ⟨AdjoinRoot.root (X ^ 8 - C (m : ℚ) : ℚ[X]), by
    refine ⟨X ^ 8 - C m, monic_X_pow_sub_C m (by decide), ?_⟩
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, eq_intCast, pureOcticField_root_pow_eight, sub_self]⟩

/-- Coercion of `pureOcticRoot m` into `PureOcticField m`. -/
@[simp]
theorem coe_pureOcticRoot :
    ((pureOcticRoot m : 𝓞 (PureOcticField m)) : PureOcticField m) =
      AdjoinRoot.root (X ^ 8 - C (m : ℚ) : ℚ[X]) := by
  unfold pureOcticRoot
  rfl

/-- `pureOcticRoot m` generates `PureOcticField m` over `ℚ`. -/
theorem adjoin_rat_pureOcticRoot :
    Algebra.adjoin ℚ ({((pureOcticRoot m : 𝓞 (PureOcticField m)) : PureOcticField m)} :
      Set (PureOcticField m)) = ⊤ := by
  rw [coe_pureOcticRoot]
  have hne : (X ^ 8 - C (m : ℚ) : ℚ[X]) ≠ 0 :=
    (Fact.out : Irreducible (X ^ 8 - C (m : ℚ) : ℚ[X])).ne_zero
  exact (AdjoinRoot.powerBasis hne).adjoin_gen_eq_top

/-- The minimal polynomial of `pureOcticRoot m` over `ℤ` is `X^8 - C m`. -/
theorem minpoly_pureOcticRoot :
    minpoly ℤ (pureOcticRoot m) = X ^ 8 - C m := by
  have hint := (pureOcticRoot m).isIntegral
  have hmonic : (X ^ 8 - C m : ℤ[X]).Monic := monic_X_pow_sub_C m (by decide)
  have haeval : aeval (pureOcticRoot m) (X ^ 8 - C m : ℤ[X]) = 0 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 (PureOcticField m)) (PureOcticField m)
    rw [map_zero, ← aeval_algebraMap_apply, ← NumberField.RingOfIntegers.coe_eq_algebraMap,
      map_sub, map_pow, aeval_X, aeval_C, eq_intCast (algebraMap ℤ (PureOcticField m)) m,
      coe_pureOcticRoot, pureOcticField_root_pow_eight, sub_self]
  have hdvd : minpoly ℤ (pureOcticRoot m) ∣ X ^ 8 - C m :=
    minpoly.isIntegrallyClosed_dvd hint haeval
  have hrat : (minpoly ℤ (pureOcticRoot m)).map (algebraMap ℤ ℚ) =
      minpoly ℚ ((pureOcticRoot m : 𝓞 (PureOcticField m)) : PureOcticField m) := by
    rw [← minpoly_int_coe_eq]
    exact (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (pureOcticRoot m).isIntegral_coe).symm
  have hminQ : minpoly ℚ ((pureOcticRoot m : 𝓞 (PureOcticField m)) : PureOcticField m) =
      X ^ 8 - C (m : ℚ) := by
    rw [coe_pureOcticRoot]
    have hne : (X ^ 8 - C (m : ℚ) : ℚ[X]) ≠ 0 :=
      (Fact.out : Irreducible (X ^ 8 - C (m : ℚ) : ℚ[X])).ne_zero
    have hmonQ : (X ^ 8 - C (m : ℚ) : ℚ[X]).Monic := monic_X_pow_sub_C (m : ℚ) (by decide)
    have hm0 := AdjoinRoot.minpoly_root hne
    rw [hmonQ.leadingCoeff, inv_one, C_1, mul_one] at hm0
    exact hm0
  have hdeg : (minpoly ℤ (pureOcticRoot m)).natDegree = 8 := by
    have := congrArg Polynomial.natDegree hrat
    rw [(minpoly.monic hint).natDegree_map, hminQ, natDegree_X_pow_sub_C] at this
    exact this
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hmonic hdvd
    (by rw [natDegree_X_pow_sub_C, hdeg])).symm

end ConcreteModel

/-! ### Radical monogenicity criterion for pure octic fields -/

section MonogenicityCriterion

variable {K : Type*} [Field K] [NumberField K]

/-- Degree of a pure octic field generated by `α : 𝓞 K` with `minpoly ℤ α = X^8 - C m`. -/
theorem finrank_eq_eight_of_minpoly {m : ℤ} {α : 𝓞 K}
    (hmin : minpoly ℤ α = X ^ 8 - C m)
    (hgen : Algebra.adjoin ℚ ({(α : K)} : Set K) = ⊤) :
    Module.finrank ℚ K = 8 := by
  let t : TauCeti.NumberField.IntegralPrimitiveElement K := ⟨α, hgen⟩
  rw [← NumberField.RingOfIntegers.rank K, ← t.finrank_adjoin,
    TauCeti.NumberField.IntegralPrimitiveElement.adjoin_def,
    (Algebra.adjoin.powerBasis' α.isIntegral).finrank,
    Algebra.adjoin.powerBasis'_dim, hmin, natDegree_X_pow_sub_C]

omit [NumberField K] in
/-- Coerced radical relation `(α : K)^8 = m` from `minpoly ℤ α = X^8 - C m`. -/
theorem coe_pow_eight_eq {m : ℤ} {α : 𝓞 K}
    (hmin : minpoly ℤ α = X ^ 8 - C m) : (α : K) ^ 8 = (m : K) := by
  have h0 : aeval (α : K) (minpoly ℤ α) = 0 := by
    rw [← coe_aeval_int_eq, minpoly.aeval]
    rfl
  rw [hmin, map_sub, map_pow, aeval_X, aeval_C, algebraMap_int_eq, eq_intCast, sub_eq_zero] at h0
  exact h0

omit [NumberField K] in
/-- Ring-of-integers radical relation `α^8 = m` from `minpoly ℤ α = X^8 - C m`. -/
theorem pow_eight_eq_intCast {m : ℤ} {α : 𝓞 K}
    (hmin : minpoly ℤ α = X ^ 8 - C m) : α ^ 8 = (m : 𝓞 K) := by
  apply FaithfulSMul.algebraMap_injective (𝓞 K) K
  rw [map_pow, map_intCast, ← NumberField.RingOfIntegers.coe_eq_algebraMap]
  exact coe_pow_eight_eq hmin

private theorem minpoly_sub_one_eq {m : ℤ} {α : 𝓞 K}
    (hmin : minpoly ℤ α = X ^ 8 - C m) :
    minpoly ℤ (α - 1 : 𝓞 K) = (X + 1) ^ 8 - C m := by
  have hint : IsIntegral ℤ (α - 1 : 𝓞 K) := (α - 1).isIntegral
  have hmonic : ((X + 1 : ℤ[X]) ^ 8 - C m).Monic := by
    rw [shifted_X_pow_eight_sub_C_eq]
    monicity!
  have hdeg : ((X + 1 : ℤ[X]) ^ 8 - C m).natDegree = 8 := by
    rw [shifted_X_pow_eight_sub_C_eq]
    compute_degree!
  have haeval : aeval (α - 1 : 𝓞 K) ((X + 1 : ℤ[X]) ^ 8 - C m) = 0 := by
    have h8 := pow_eight_eq_intCast hmin
    rw [map_sub, map_pow, map_add, map_one, aeval_X, aeval_C, algebraMap_int_eq, eq_intCast,
      sub_add_cancel, h8, sub_self]
  have hdvd : minpoly ℤ (α - 1 : 𝓞 K) ∣ (X + 1 : ℤ[X]) ^ 8 - C m :=
    minpoly.isIntegrallyClosed_dvd hint haeval
  have haeval_inv : aeval α ((minpoly ℤ (α - 1 : 𝓞 K)).comp (X - 1)) = 0 := by
    rw [aeval_comp]
    simp
  have hdvd_inv : (X ^ 8 - C m : ℤ[X]) ∣ (minpoly ℤ (α - 1 : 𝓞 K)).comp (X - 1) := by
    rw [← hmin]
    exact minpoly.isIntegrallyClosed_dvd α.isIntegral haeval_inv
  have hne : (minpoly ℤ (α - 1 : 𝓞 K)).comp (X - 1) ≠ 0 := by
    have hm' : ((minpoly ℤ (α - 1 : 𝓞 K)).comp (X - 1)).Monic :=
      (minpoly.monic hint).comp
        (by rw [show (X - 1 : ℤ[X]) = X - C 1 by simp]; exact monic_X_sub_C 1)
        (by rw [show (X - 1 : ℤ[X]) = X - C 1 by simp, natDegree_X_sub_C]; decide)
    exact hm'.ne_zero
  have hdeg_ge : 8 ≤ (minpoly ℤ (α - 1 : 𝓞 K)).natDegree := by
    have hle := Polynomial.natDegree_le_of_dvd hdvd_inv hne
    rw [natDegree_X_pow_sub_C, natDegree_comp,
      show (X - 1 : ℤ[X]) = X - C 1 by simp, natDegree_X_sub_C, mul_one] at hle
    exact hle
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hmonic hdvd
    (by omega)).symm

omit [NumberField K] in
private theorem ne_one_of_minpoly_X_pow_eight_sub_C {m : ℤ} {α : 𝓞 K}
    (hmin : minpoly ℤ α = X ^ 8 - C m) : m ≠ 1 := by
  rintro rfl
  have hirr : Irreducible (X ^ 8 - C (1 : ℤ) : ℤ[X]) := by
    rw [← hmin]
    exact minpoly.irreducible α.isIntegral
  have hfac : (X ^ 8 - C (1 : ℤ) : ℤ[X]) =
      (X - 1) * (X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1) := by
    rw [map_one]
    ring
  rcases hirr.isUnit_or_isUnit hfac with hu | hu
  · have hd := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hd1 : (X - 1 : ℤ[X]).natDegree = 1 := by
      rw [show (X - 1 : ℤ[X]) = X - C 1 by simp]
      exact natDegree_X_sub_C 1
    omega
  · have hd := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hd7 : (X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : ℤ[X]).natDegree = 7 := by
      compute_degree!
    omega

private theorem squarefree_of_isRingMonogenizer {m : ℤ} {α : 𝓞 K}
    (hmin : minpoly ℤ α = X ^ 8 - C m)
    (hmono : TauCeti.NumberField.IsRingMonogenizer α) : Squarefree m := by
  rw [← Int.squarefree_natAbs, Nat.squarefree_iff_prime_squarefree]
  intro p hp hdvd_abs
  have hp_ne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hdvd : ((p : ℤ) ^ 2) ∣ m := by
    rw [sq]
    exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hdvd_abs)
  obtain ⟨k, hmk⟩ := hdvd
  let βK : K := (α : K) ^ 4 / (p : K)
  have hβ_sq : βK ^ 2 = (k : K) := by
    have hα8 := coe_pow_eight_eq hmin
    have hmkK : (m : K) = (p : K) ^ 2 * (k : K) := by
      have hc := congrArg (Int.cast (R := K)) hmk
      simpa using hc
    dsimp [βK]
    rw [div_pow, ← pow_mul, hα8, hmkK, mul_div_cancel_left₀ _ (pow_ne_zero 2 hp_ne)]
  have hβ_int : IsIntegral ℤ βK := by
    refine ⟨X ^ 2 - C k, monic_X_pow_sub_C k (by decide), ?_⟩
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, eq_intCast, hβ_sq, sub_self]
  let β : 𝓞 K := ⟨βK, hβ_int⟩
  have hβ_mem : β ∈ Algebra.adjoin ℤ ({α} : Set (𝓞 K)) := by
    rw [TauCeti.NumberField.isRingMonogenizer_def.mp hmono]
    trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hβ_mem
  obtain ⟨Q, hQ⟩ := hβ_mem
  have hmonic : (X ^ 8 - C m : ℤ[X]).Monic := monic_X_pow_sub_C m (by decide)
  let R : ℤ[X] := Q %ₘ (X ^ 8 - C m)
  have hR_deg : R.degree < (X ^ 8 - C m : ℤ[X]).degree :=
    Polynomial.degree_modByMonic_lt Q hmonic
  have hR_aeval : aeval α R = β := by
    have hdiv := Polynomial.modByMonic_add_div Q (X ^ 8 - C m)
    have haeval0 : aeval α (X ^ 8 - C m : ℤ[X]) = 0 := by
      simpa [hmin] using minpoly.aeval ℤ α
    have hQR : aeval α R + aeval α (X ^ 8 - C m) * aeval α (Q /ₘ (X ^ 8 - C m)) = aeval α Q := by
      simpa [R, map_add, map_mul] using congrArg (aeval α) hdiv
    rw [haeval0, zero_mul, add_zero] at hQR
    exact hQR.trans hQ
  let P : ℤ[X] := C (p : ℤ) * R - X ^ 4
  have hP_aeval : aeval α P = 0 := by
    have hR_K : aeval (α : K) R = βK := by
      rw [← coe_aeval_int_eq, hR_aeval]
      rfl
    have hpβ : (p : K) * βK = (α : K) ^ 4 := mul_div_cancel₀ _ hp_ne
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    rw [map_zero, ← aeval_algebraMap_apply, ← NumberField.RingOfIntegers.coe_eq_algebraMap]
    simp only [P, map_sub, map_mul, map_pow, map_natCast, aeval_X, hR_K, hpβ, sub_self]
  have hdvdP : (X ^ 8 - C m : ℤ[X]) ∣ P := by
    rw [← hmin]
    exact minpoly.isIntegrallyClosed_dvd α.isIntegral hP_aeval
  have hdeg8 : (X ^ 8 - C m : ℤ[X]).degree = 8 := degree_X_pow_sub_C (by decide) m
  have hP_lt : P.degree < (X ^ 8 - C m : ℤ[X]).degree := by
    rw [hdeg8]
    refine (Polynomial.degree_sub_le (C (p : ℤ) * R) (X ^ 4)).trans_lt (max_lt ?_ ?_)
    · refine (Polynomial.degree_mul_le (C (p : ℤ)) R).trans_lt ?_
      refine (add_le_add_left Polynomial.degree_C_le _).trans_lt ?_
      rw [zero_add]
      rwa [hdeg8] at hR_deg
    · rw [degree_X_pow]
      decide
  have hP0 : P = 0 := by
    by_contra hP_ne
    exact not_le_of_gt hP_lt (Polynomial.degree_le_of_dvd hdvdP hP_ne)
  have hc4 : P.coeff 4 = 0 := by simp [hP0]
  simp only [P, coeff_sub, coeff_C_mul, coeff_X_pow, ite_true] at hc4
  have hp2 := hp.two_le
  rcases le_or_gt (R.coeff 4) 0 with hr | hr <;> nlinarith

private theorem mod_four_ne_one_of_isRingMonogenizer {m : ℤ} {α : 𝓞 K}
    (hmin : minpoly ℤ α = X ^ 8 - C m)
    (hmono : TauCeti.NumberField.IsRingMonogenizer α) : m % 4 ≠ 1 := by
  intro hm4
  let k : ℤ := (m - 1) / 4
  have hmk : m = 1 + 4 * k := by omega
  let βK : K := (1 + (α : K) ^ 4) / 2
  have hβ_quad : βK ^ 2 - βK - (k : K) = 0 := by
    have hα8 := coe_pow_eight_eq hmin
    have hmkK : (m : K) = 1 + 4 * (k : K) := by
      have hc := congrArg (Int.cast (R := K)) hmk
      simpa using hc
    have hident : βK ^ 2 - βK - (k : K) = ((α : K) ^ 8 - (1 + 4 * (k : K))) / 4 := by
      dsimp [βK]
      ring
    rw [hident, hα8, hmkK, sub_self, zero_div]
  have hβ_int : IsIntegral ℤ βK := by
    refine ⟨X ^ 2 - X + C (-k), ?_, ?_⟩
    · simpa using (isMonicOfDegree_sub_add_two (R := ℤ) 1 (-k)).monic
    · rw [eval₂_add, eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C, map_neg, eq_intCast,
        ← sub_eq_add_neg]
      exact hβ_quad
  let β : 𝓞 K := ⟨βK, hβ_int⟩
  have hβ_mem : β ∈ Algebra.adjoin ℤ ({α} : Set (𝓞 K)) := by
    rw [TauCeti.NumberField.isRingMonogenizer_def.mp hmono]
    trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hβ_mem
  obtain ⟨Q, hQ⟩ := hβ_mem
  have hmonic : (X ^ 8 - C m : ℤ[X]).Monic := monic_X_pow_sub_C m (by decide)
  let R : ℤ[X] := Q %ₘ (X ^ 8 - C m)
  have hR_deg : R.degree < (X ^ 8 - C m : ℤ[X]).degree :=
    Polynomial.degree_modByMonic_lt Q hmonic
  have hR_aeval : aeval α R = β := by
    have hdiv := Polynomial.modByMonic_add_div Q (X ^ 8 - C m)
    have haeval0 : aeval α (X ^ 8 - C m : ℤ[X]) = 0 := by
      simpa [hmin] using minpoly.aeval ℤ α
    have hQR : aeval α R + aeval α (X ^ 8 - C m) * aeval α (Q /ₘ (X ^ 8 - C m)) = aeval α Q := by
      simpa [R, map_add, map_mul] using congrArg (aeval α) hdiv
    rw [haeval0, zero_mul, add_zero] at hQR
    exact hQR.trans hQ
  let P : ℤ[X] := C 2 * R - (1 + X ^ 4)
  have hP_aeval : aeval α P = 0 := by
    have hR_K : aeval (α : K) R = βK := by
      rw [← coe_aeval_int_eq, hR_aeval]
      rfl
    have h2β : (2 : K) * βK = 1 + (α : K) ^ 4 := by
      dsimp [βK]
      ring
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    rw [map_zero, ← aeval_algebraMap_apply, ← NumberField.RingOfIntegers.coe_eq_algebraMap]
    simp only [P, map_sub, map_mul, map_add, map_one, map_pow, map_ofNat, aeval_X,
      hR_K, h2β, sub_self]
  have hdvdP : (X ^ 8 - C m : ℤ[X]) ∣ P := by
    rw [← hmin]
    exact minpoly.isIntegrallyClosed_dvd α.isIntegral hP_aeval
  have hdeg8 : (X ^ 8 - C m : ℤ[X]).degree = 8 := degree_X_pow_sub_C (by decide) m
  have hP_lt : P.degree < (X ^ 8 - C m : ℤ[X]).degree := by
    rw [hdeg8]
    refine (Polynomial.degree_sub_le (C 2 * R) (1 + X ^ 4)).trans_lt (max_lt ?_ ?_)
    · refine (Polynomial.degree_mul_le (C (2 : ℤ)) R).trans_lt ?_
      refine (add_le_add_left Polynomial.degree_C_le _).trans_lt ?_
      rw [zero_add]
      rwa [hdeg8] at hR_deg
    · refine (Polynomial.degree_add_le 1 (X ^ 4)).trans_lt (max_lt ?_ ?_)
      · rw [degree_one]; decide
      · rw [degree_X_pow]; decide
  have hP0 : P = 0 := by
    by_contra hP_ne
    exact not_le_of_gt hP_lt (Polynomial.degree_le_of_dvd hdvdP hP_ne)
  have hc4 : P.coeff 4 = 0 := by simp [hP0]
  simp only [P, coeff_sub, coeff_C_mul, coeff_add, coeff_one, coeff_X_pow, ite_true] at hc4
  omega

omit [NumberField K] in
private theorem mem_adjoin_coe_iff (θ β : 𝓞 K) :
    (β : K) ∈ Algebra.adjoin ℤ ({(θ : K)} : Set K) ↔
      β ∈ Algebra.adjoin ℤ ({θ} : Set (𝓞 K)) := by
  rw [Algebra.adjoin_singleton_eq_range_aeval, Algebra.adjoin_singleton_eq_range_aeval]
  constructor
  · rintro ⟨P, hP⟩
    change aeval (θ : K) P = (β : K) at hP
    refine ⟨P, FaithfulSMul.algebraMap_injective (𝓞 K) K ?_⟩
    change ((aeval θ P : 𝓞 K) : K) = (β : K)
    rw [coe_aeval_int_eq]
    exact hP
  · rintro ⟨P, hP⟩
    change aeval θ P = β at hP
    refine ⟨P, ?_⟩
    change aeval (θ : K) P = (β : K)
    rw [← coe_aeval_int_eq, hP]

private theorem isRingMonogenizer_of_isPureOcticMonogenicParam {m : ℤ} {α : 𝓞 K}
    (hm : NumberField.IsPureOcticMonogenicParam m)
    (hmin : minpoly ℤ α = X ^ 8 - C m)
    (hgen : Algebra.adjoin ℚ ({(α : K)} : Set K) = ⊤) :
    TauCeti.NumberField.IsRingMonogenizer α := by
  rw [NumberField.isPureOcticMonogenicParam_iff] at hm
  rcases hm with ⟨hm0, hm1, hsf, hm4⟩
  rw [TauCeti.NumberField.isRingMonogenizer_def]
  let θ : TauCeti.NumberField.IntegralPrimitiveElement K := ⟨α, hgen⟩
  rw [← θ.adjoin_def, ← θ.index_eq_one_iff]
  by_contra hidx
  obtain ⟨p, hp_eq⟩ : ∃ p : ℕ, θ.index.minFac = p := ⟨_, rfl⟩
  have hp : p.Prime := hp_eq ▸ Nat.minFac_prime hidx
  have hp_fact : Fact p.Prime := ⟨hp⟩
  have hp_dvd : p ∣ θ.index := hp_eq ▸ Nat.minFac_dvd θ.index
  have hp_discr : (p : ℤ) ∣ (8 : ℤ) ^ 8 * (-m) ^ 7 := by
    have hd := θ.discr_minpoly_eq_index_sq_mul_discr
    have hd8 : (minpoly ℤ θ.1).discr = (8 : ℤ) ^ 8 * (-m) ^ 7 := by
      change (minpoly ℤ α).discr = _
      rw [hmin, Polynomial.discr_X_pow_sub_C]
      norm_num
    rw [hd8] at hd
    have hpz : (p : ℤ) ∣ (θ.index : ℤ) := Int.natCast_dvd_natCast.mpr hp_dvd
    refine dvd_trans hpz ⟨θ.index * NumberField.discr K, ?_⟩
    linear_combination hd
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_or : p = 2 ∨ (p : ℤ) ∣ m := by
    rcases hp_int.dvd_mul.mp hp_discr with h8 | hm7
    · left
      have h8' : (p : ℤ) ∣ (2 : ℤ) ^ 24 := by
        convert h8 using 1
        norm_num
      have hp2z : (p : ℤ) ∣ 2 := hp_int.dvd_of_dvd_pow h8'
      have hp2n : p ∣ 2 := Int.natCast_dvd_natCast.mp hp2z
      exact (Nat.dvd_prime Nat.prime_two).mp hp2n |>.resolve_left hp.ne_one
    · right
      exact dvd_neg.mp (hp_int.dvd_of_dvd_pow hm7)
  let _ : Fintype θ.Quotient := Fintype.ofFinite θ.Quotient
  have hp_card : p ∣ Fintype.card θ.Quotient := by
    rwa [← Nat.card_eq_fintype_card, ← θ.index_def]
  obtain ⟨q, hq_ord⟩ := exists_prime_addOrderOf_dvd_card p hp_card
  obtain ⟨β, hβ_mk⟩ := Submodule.Quotient.mk_surjective θ.adjoin.toSubmodule q
  have hβ_not_mem : β ∉ Algebra.adjoin ℤ ({α} : Set (𝓞 K)) := by
    rw [← θ.adjoin_def, ← θ.mkQ_eq_zero_iff]
    intro hmk0
    rw [Submodule.mkQ_apply, hβ_mk] at hmk0
    rw [hmk0, addOrderOf_zero] at hq_ord
    exact absurd hq_ord.symm hp.ne_one
  have hpβ_mem : (p : 𝓞 K) * β ∈ Algebra.adjoin ℤ ({α} : Set (𝓞 K)) := by
    rw [← θ.adjoin_def, ← θ.nsmul_mkQ_eq_zero_iff]
    rw [Submodule.mkQ_apply, hβ_mk, ← hq_ord]
    exact addOrderOf_nsmul_eq_zero q
  have hpβ_K : (p : ℤ) • (β : K) ∈ Algebra.adjoin ℤ ({(α : K)} : Set K) := by
    have h1 : (((p : 𝓞 K) * β : 𝓞 K) : K) ∈ Algebra.adjoin ℤ ({(α : K)} : Set K) :=
      (mem_adjoin_coe_iff α ((p : 𝓞 K) * β)).mpr hpβ_mem
    simpa [zsmul_eq_mul] using h1
  by_cases hpm : (p : ℤ) ∣ m
  · let B : PowerBasis ℚ K := PowerBasis.ofAdjoinEqTop' α.isIntegral_coe.tower_top hgen
    have hBgen : B.gen = (α : K) := PowerBasis.ofAdjoinEqTop'_gen α.isIntegral_coe.tower_top hgen
    have hBint : IsIntegral ℤ B.gen := hBgen ▸ α.isIntegral_coe
    have heis : (minpoly ℤ B.gen).IsEisensteinAt (Ideal.span {(p : ℤ)}) := by
      rw [hBgen, minpoly_int_coe_eq, hmin]
      exact isEisensteinAt_prime_X_pow_eight_sub_C hsf hp hpm
    have hmemK : (β : K) ∈ Algebra.adjoin ℤ ({B.gen} : Set K) :=
      mem_adjoin_of_smul_prime_smul_of_minpoly_isEisensteinAt hp_int hBint
        β.isIntegral_coe (by simpa [hBgen] using hpβ_K) heis
    exact hβ_not_mem ((mem_adjoin_coe_iff α β).mp (by simpa [hBgen] using hmemK))
  · have hp2 : p = 2 := hp_or.resolve_right hpm
    have hm4_3 : m % 4 = 3 := by
      have hnot2 : ¬ (2 : ℤ) ∣ m := by rwa [hp2] at hpm
      omega
    let θ' : TauCeti.NumberField.IntegralPrimitiveElement K := θ.addIntCast (-1)
    have hθ'1 : θ'.1 = α - 1 := by
      change (θ.addIntCast (-1) : 𝓞 K) = α - 1
      rw [TauCeti.NumberField.IntegralPrimitiveElement.coe_addIntCast, map_neg, map_one,
        sub_eq_add_neg]
    have hgen' : Algebra.adjoin ℚ ({((α - 1 : 𝓞 K) : K)} : Set K) = ⊤ := by
      rw [← hθ'1]
      exact θ'.2
    let B' : PowerBasis ℚ K := PowerBasis.ofAdjoinEqTop' (α - 1).isIntegral_coe.tower_top hgen'
    have hB'gen : B'.gen = ((α - 1 : 𝓞 K) : K) :=
      PowerBasis.ofAdjoinEqTop'_gen (α - 1).isIntegral_coe.tower_top hgen'
    have hB'int : IsIntegral ℤ B'.gen := hB'gen ▸ (α - 1).isIntegral_coe
    have hadj_eq : Algebra.adjoin ℤ ({B'.gen} : Set K) =
        Algebra.adjoin ℤ ({(α : K)} : Set K) := by
      rw [hB'gen]
      apply le_antisymm
      · rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
        change (α : K) - 1 ∈ _
        exact sub_mem (Algebra.self_mem_adjoin_singleton ℤ (α : K)) (one_mem _)
      · rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
        have hα_eq : (α : K) = ((α - 1 : 𝓞 K) : K) + 1 := by simp
        rw [hα_eq]
        exact add_mem (Algebra.self_mem_adjoin_singleton ℤ _) (one_mem _)
    have heis2 : (minpoly ℤ B'.gen).IsEisensteinAt (Ideal.span {(2 : ℤ)}) := by
      rw [hB'gen, minpoly_int_coe_eq, minpoly_sub_one_eq hmin]
      exact isEisensteinAt_two_shifted_eight hm4_3
    have hpβ_K2 : (2 : ℤ) • (β : K) ∈ Algebra.adjoin ℤ ({B'.gen} : Set K) := by
      have hp2z : (p : ℤ) = 2 := by exact_mod_cast hp2
      rw [hadj_eq, ← hp2z]
      exact hpβ_K
    have hmemK : (β : K) ∈ Algebra.adjoin ℤ ({B'.gen} : Set K) :=
      mem_adjoin_of_smul_prime_smul_of_minpoly_isEisensteinAt Int.prime_two
        hB'int β.isIntegral_coe hpβ_K2 heis2
    rw [hadj_eq] at hmemK
    exact hβ_not_mem ((mem_adjoin_coe_iff α β).mp hmemK)

/-- **Radical Monogenicity Criterion for Pure Octic Fields**:
For any nonzero integer `m` and pure octic field `K = ℚ(α)` generated by an algebraic integer
`α : 𝓞 K` with `minpoly ℤ α = X^8 - C m`, `α` generates a power integral basis of `K`
(`IsRingMonogenizer α`, i.e., `ℤ[α] = 𝓞 K`) if and only if `m ≠ 1`, `m` is square-free, and
`m ≢ 1 (mod 4)`. -/
theorem isRingMonogenizer_iff_isPureOcticMonogenicParam {m : ℤ} (hm0 : m ≠ 0) {α : 𝓞 K}
    (hmin : minpoly ℤ α = X ^ 8 - C m)
    (hgen : Algebra.adjoin ℚ ({(α : K)} : Set K) = ⊤) :
    TauCeti.NumberField.IsRingMonogenizer α ↔
      NumberField.IsPureOcticMonogenicParam m := by
  constructor
  · intro hmono
    rw [NumberField.isPureOcticMonogenicParam_iff]
    exact ⟨hm0, ne_one_of_minpoly_X_pow_eight_sub_C hmin,
      squarefree_of_isRingMonogenizer hmin hmono,
      mod_four_ne_one_of_isRingMonogenizer hmin hmono⟩
  · intro hm
    exact isRingMonogenizer_of_isPureOcticMonogenicParam hm hmin hgen

end MonogenicityCriterion

/-! ### Exact census of the `2024` totally complex pure octic monogenic parameters -/

section ParameterCensus

private def primesUnder71 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67]

private theorem mem_primesUnder71_of_prime_lt {p : ℕ} (hp : p.Prime) (hlt : p < 71) :
    p ∈ primesUnder71 := by
  have hall : (List.range 71).all (fun q ↦ !decide (Nat.Prime q) || decide (q ∈ primesUnder71)) =
      true := by decide
  have hmem : p ∈ List.range 71 := List.mem_range.mpr hlt
  have hq := List.all_eq_true.mp hall p hmem
  simpa [hp] using hq

private theorem gt_one_of_mem_primesUnder71 {p : ℕ} (hp : p ∈ primesUnder71) : 1 < p := by
  have hall : primesUnder71.all (fun q ↦ decide (1 < q)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hall p hp)

/-- Executable boolean test for `IsPureOcticMonogenicParam m` on `-5000 < m < 0`. -/
def isPureOcticParamBool (m : ℤ) : Bool :=
  (m != 0) && (m != 1) && (m % 4 != 1) &&
    primesUnder71.all (fun p ↦ !decide (p * p ∣ m.natAbs))

/-- Agreement of `isPureOcticParamBool` with `NumberField.IsPureOcticMonogenicParam` for
`-5000 < m < 0`. -/
theorem isPureOcticParamBool_eq_true_iff {m : ℤ} (hlo : -5000 < m) (hhi : m < 0) :
    isPureOcticParamBool m = true ↔ NumberField.IsPureOcticMonogenicParam m := by
  rw [isPureOcticParamBool, NumberField.isPureOcticMonogenicParam_iff]
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨⟨hm0, hm1⟩, hm4⟩, hndvd⟩
    refine ⟨hm0, hm1, ?_, hm4⟩
    rw [← Int.squarefree_natAbs, Nat.squarefree_iff_prime_squarefree]
    intro p hp hp2
    have habs_lt : m.natAbs < 5000 := by omega
    have habs_pos : 0 < m.natAbs := Int.natAbs_pos.mpr hm0
    have hple : p * p ≤ m.natAbs := Nat.le_of_dvd habs_pos hp2
    have hplt : p < 71 := by nlinarith
    exact hndvd p (mem_primesUnder71_of_prime_lt hp hplt) hp2
  · rintro ⟨hm0, hm1, hsf, hm4⟩
    refine ⟨⟨⟨hm0, hm1⟩, hm4⟩, fun p hp hp2 ↦ ?_⟩
    have hsf_nat : Squarefree m.natAbs := Int.squarefree_natAbs.mpr hsf
    have hp_gt : 1 < p := gt_one_of_mem_primesUnder71 hp
    have hnu : ¬ IsUnit p := by
      rw [Nat.isUnit_iff]
      omega
    exact hnu (hsf_nat p hp2)

/-- The finite set of integers `m` in `-5000 < m < 0` satisfying `IsPureOcticMonogenicParam m`. -/
def pureOcticMonogenicParamsNeg5000 : Finset ℤ :=
  (Finset.Ioo (-5000 : ℤ) 0).filter (fun m ↦ isPureOcticParamBool m = true)

/-- Membership in `pureOcticMonogenicParamsNeg5000` is equivalent to `-5000 < m < 0` and
`NumberField.IsPureOcticMonogenicParam m`. -/
@[simp]
theorem mem_pureOcticMonogenicParamsNeg5000_iff (m : ℤ) :
    m ∈ pureOcticMonogenicParamsNeg5000 ↔
      (-5000 < m ∧ m < 0) ∧ NumberField.IsPureOcticMonogenicParam m := by
  rw [pureOcticMonogenicParamsNeg5000, Finset.mem_filter, Finset.mem_Ioo]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hb⟩
    exact ⟨⟨hlo, hhi⟩, (isPureOcticParamBool_eq_true_iff hlo hhi).mp hb⟩
  · rintro ⟨⟨hlo, hhi⟩, hm⟩
    exact ⟨⟨hlo, hhi⟩, (isPureOcticParamBool_eq_true_iff hlo hhi).mpr hm⟩

private def paramChunk (k : ℕ) : Finset ℤ :=
  (Finset.Ico (-(200 * ((k : ℤ) + 1))) (-(200 * (k : ℤ)))).filter
    (fun m ↦ isPureOcticParamBool m = true)

/-- There are exactly `2024` integers `m` in `-5000 < m < 0` satisfying the radical monogenicity
condition `IsPureOcticMonogenicParam m`. -/
theorem card_pureOcticMonogenicParamsNeg5000 :
    pureOcticMonogenicParamsNeg5000.card = 2024 := by
  have hunion : pureOcticMonogenicParamsNeg5000 =
      (Finset.range 25).biUnion paramChunk := by
    ext m
    simp only [pureOcticMonogenicParamsNeg5000, paramChunk, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hb⟩
      refine ⟨((-m - 1).toNat) / 200, ?_, ?_, hb⟩
      · omega
      · omega
    · rintro ⟨k, hk, ⟨h1, h2⟩, hb⟩
      refine ⟨⟨?_, ?_⟩, hb⟩
      · by_cases hm5000 : m = -5000
        · subst hm5000
          have : isPureOcticParamBool (-5000) = false := by decide
          rw [this] at hb
          cases hb
        · omega
      · omega
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range 25) : Set ℕ) paramChunk := by
    intro i _hi j _hj hij
    change Disjoint (paramChunk i) (paramChunk j)
    rw [Finset.disjoint_left]
    intro m hmi hmj
    simp only [paramChunk, Finset.mem_filter, Finset.mem_Ico] at hmi hmj
    omega
  rw [hunion, Finset.card_biUnion hdisj]
  have c0 : (paramChunk 0).card = 80 := by decide
  have c1 : (paramChunk 1).card = 81 := by decide
  have c2 : (paramChunk 2).card = 82 := by decide
  have c3 : (paramChunk 3).card = 81 := by decide
  have c4 : (paramChunk 4).card = 80 := by decide
  have c5 : (paramChunk 5).card = 82 := by decide
  have c6 : (paramChunk 6).card = 83 := by decide
  have c7 : (paramChunk 7).card = 81 := by decide
  have c8 : (paramChunk 8).card = 78 := by decide
  have c9 : (paramChunk 9).card = 79 := by decide
  have c10 : (paramChunk 10).card = 82 := by decide
  have c11 : (paramChunk 11).card = 82 := by decide
  have c12 : (paramChunk 12).card = 83 := by decide
  have c13 : (paramChunk 13).card = 80 := by decide
  have c14 : (paramChunk 14).card = 81 := by decide
  have c15 : (paramChunk 15).card = 82 := by decide
  have c16 : (paramChunk 16).card = 82 := by decide
  have c17 : (paramChunk 17).card = 80 := by decide
  have c18 : (paramChunk 18).card = 76 := by decide
  have c19 : (paramChunk 19).card = 85 := by decide
  have c20 : (paramChunk 20).card = 81 := by decide
  have c21 : (paramChunk 21).card = 82 := by decide
  have c22 : (paramChunk 22).card = 79 := by decide
  have c23 : (paramChunk 23).card = 83 := by decide
  have c24 : (paramChunk 24).card = 79 := by decide
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  omega

end ParameterCensus

/-! ### Power integral basis, split coordinates, and canonical `m = -1` generators -/

section IntegralBasisAndCanonical

variable {K : Type*} [Field K] [NumberField K]

/-- Under `IsRingMonogenizer α` and `minpoly ℤ α = X^8 - C m`, the powers `(1, α, ..., α^7)` form
a `ℤ`-integral basis of `𝓞 K`. -/
noncomputable def pureOcticIntBasis {m : ℤ} {α : 𝓞 K}
    (hmin : minpoly ℤ α = X ^ 8 - C m)
    (hmono : TauCeti.NumberField.IsRingMonogenizer α) :
    Module.Basis (Fin 8) ℤ (𝓞 K) := by
  let pb := Algebra.adjoin.powerBasis' α.isIntegral
  have hdim : pb.dim = 8 := by
    rw [Algebra.adjoin.powerBasis'_dim, hmin, natDegree_X_pow_sub_C]
  have htop : Algebra.adjoin ℤ ({α} : Set (𝓞 K)) = ⊤ :=
    TauCeti.NumberField.isRingMonogenizer_def.mp hmono
  exact (pb.basis.reindex (finCongr hdim)).map
    ((Subalgebra.equivOfEq _ _ htop).trans Subalgebra.topEquiv).toLinearEquiv

/-- Evaluation of `pureOcticIntBasis` on basis index `i` gives `α^i`. -/
@[simp]
theorem pureOcticIntBasis_apply {m : ℤ} {α : 𝓞 K}
    (hmin : minpoly ℤ α = X ^ 8 - C m)
    (hmono : TauCeti.NumberField.IsRingMonogenizer α) (i : Fin 8) :
    pureOcticIntBasis hmin hmono i = α ^ (i : ℕ) := by
  unfold pureOcticIntBasis
  simp only [Module.Basis.map_apply, Module.Basis.reindex_apply, finCongr_symm, finCongr_apply,
    AlgEquiv.toLinearEquiv_apply, AlgEquiv.trans_apply, Subalgebra.topEquiv_apply,
    Subalgebra.equivOfEq_apply, PowerBasis.basis_eq_pow, Algebra.adjoin.powerBasis'_gen]
  exact SubmonoidClass.coe_pow _ _

/-- Evaluation of an element `γ ∈ 𝓞 K` in the split basis
`(1, α, α^2, α^3, √m, α√m, α^2√m, α^3√m)` where `√m = α^4`. -/
def pureOcticSplitEval {O : Type*} [CommRing O] (α : O)
    (x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : ℤ) : O :=
  (x₀ : O) + (x₁ : O) * α + (x₂ : O) * α ^ 2 + (x₃ : O) * α ^ 3 +
    (y₀ : O) * α ^ 4 + (y₁ : O) * α ^ 5 + (y₂ : O) * α ^ 6 + (y₃ : O) * α ^ 7

/-- Decomposition `γ = W + X α + Y α^2 + Z α^3` with `W = x₀ + y₀ α^4`, `X = x₁ + y₁ α^4`,
`Y = x₂ + y₂ α^4`, and `Z = x₃ + y₃ α^4`. -/
theorem pureOcticSplitEval_eq_quartic {O : Type*} [CommRing O] (α : O)
    (x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : ℤ) :
    pureOcticSplitEval α x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ =
      ((x₀ : O) + (y₀ : O) * α ^ 4) +
        ((x₁ : O) + (y₁ : O) * α ^ 4) * α +
        ((x₂ : O) + (y₂ : O) * α ^ 4) * α ^ 2 +
        ((x₃ : O) + (y₃ : O) * α ^ 4) * α ^ 3 := by
  simp only [pureOcticSplitEval]
  ring

/-- Every algebraic integer `γ : 𝓞 K` admits a unique representation in the split basis
`(1, α, α^2, α^3, α^4, α^5, α^6, α^7)`. -/
theorem exists_unique_pureOcticSplitCoords {m : ℤ} {α : 𝓞 K}
    (hmin : minpoly ℤ α = X ^ 8 - C m)
    (hmono : TauCeti.NumberField.IsRingMonogenizer α) (γ : 𝓞 K) :
    ∃ x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : ℤ,
      γ = pureOcticSplitEval α x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ ∧
      ∀ x₀' x₁' x₂' x₃' y₀' y₁' y₂' y₃' : ℤ,
        γ = pureOcticSplitEval α x₀' x₁' x₂' x₃' y₀' y₁' y₂' y₃' →
          x₀' = x₀ ∧ x₁' = x₁ ∧ x₂' = x₂ ∧ x₃' = x₃ ∧
          y₀' = y₀ ∧ y₁' = y₁ ∧ y₂' = y₂ ∧ y₃' = y₃ := by
  let b := pureOcticIntBasis hmin hmono
  have hlin : ∀ x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : ℤ,
      pureOcticSplitEval α x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ =
        ∑ i : Fin 8, (![x₀, x₁, x₂, x₃, y₀, y₁, y₂, y₃] i) • b i := by
    intro x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃
    rw [Fin.sum_univ_eight]
    simp only [b, pureOcticIntBasis_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, zsmul_eq_mul, pureOcticSplitEval]
    norm_num
  let c := b.repr γ
  refine ⟨c 0, c 1, c 2, c 3, c 4, c 5, c 6, c 7, ?_, ?_⟩
  · rw [hlin]
    conv_lhs => rw [← b.sum_repr γ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    fin_cases i <;> rfl
  · intro x₀' x₁' x₂' x₃' y₀' y₁' y₂' y₃' hγ'
    have heq : ∑ i : Fin 8, (![x₀', x₁', x₂', x₃', y₀', y₁', y₂', y₃'] i) • b i =
        ∑ i : Fin 8, c i • b i := by
      rw [← hlin, ← hγ', b.sum_repr γ]
    have hzero : ∀ i : Fin 8,
        (![x₀', x₁', x₂', x₃', y₀', y₁', y₂', y₃'] i - c i) = 0 :=
      Fintype.linearIndependent_iff.mp b.linearIndependent
        (fun i ↦ ![x₀', x₁', x₂', x₃', y₀', y₁', y₂', y₃'] i - c i)
        (by
          simp only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
          exact heq)
    have hfun : (fun i : Fin 8 ↦ ![x₀', x₁', x₂', x₃', y₀', y₁', y₂', y₃'] i) =
        fun i : Fin 8 ↦ c i :=
      _root_.funext fun i ↦ sub_eq_zero.mp (hzero i)
    exact ⟨congrFun hfun 0, congrFun hfun 1, congrFun hfun 2, congrFun hfun 3,
      congrFun hfun 4, congrFun hfun 5, congrFun hfun 6, congrFun hfun 7⟩

/-- The coordinate height bound `max(|y₀|, |x₁|, |y₁|, |x₂|, |y₂|, |x₃|, |y₃|) < 10^200`
in the integral basis `(1, α, α^2, α^3, √m, α√m, α^2√m, α^3√m)`. -/
def HasPureOcticCoordBound {O : Type*} [CommRing O] (α γ : O) : Prop :=
  ∃ x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : ℤ,
    γ = pureOcticSplitEval α x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ ∧
    |y₀| < 10 ^ 200 ∧ |x₁| < 10 ^ 200 ∧ |y₁| < 10 ^ 200 ∧
    |x₂| < 10 ^ 200 ∧ |y₂| < 10 ^ 200 ∧ |x₃| < 10 ^ 200 ∧ |y₃| < 10 ^ 200

/-- Simp characterization of `HasPureOcticCoordBound`. -/
@[simp]
theorem hasPureOcticCoordBound_iff {O : Type*} [CommRing O] (α γ : O) :
    HasPureOcticCoordBound α γ ↔
      ∃ x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : ℤ,
        γ = pureOcticSplitEval α x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ ∧
        |y₀| < 10 ^ 200 ∧ |x₁| < 10 ^ 200 ∧ |y₁| < 10 ^ 200 ∧
        |x₂| < 10 ^ 200 ∧ |y₂| < 10 ^ 200 ∧ |x₃| < 10 ^ 200 ∧ |y₃| < 10 ^ 200 :=
  Iff.rfl

/-- For `m = -1`, all four canonical elements `α`, `i α = α^5`, `α^3`, and `i α^3 = α^7`
generate power integral bases of `K = ℚ((-1)^(1/8))`. -/
theorem isRingMonogenizer_canonical_neg_one {α : 𝓞 K}
    (hmin : minpoly ℤ α = X ^ 8 - C (-1))
    (hgen : Algebra.adjoin ℚ ({(α : K)} : Set K) = ⊤) :
    TauCeti.NumberField.IsRingMonogenizer α ∧
      TauCeti.NumberField.IsRingMonogenizer (α ^ 5) ∧
      TauCeti.NumberField.IsRingMonogenizer (α ^ 3) ∧
      TauCeti.NumberField.IsRingMonogenizer (α ^ 7) := by
  have hα : TauCeti.NumberField.IsRingMonogenizer α :=
    (isRingMonogenizer_iff_isPureOcticMonogenicParam (by decide) hmin hgen).mpr
      NumberField.isPureOcticMonogenicParam_neg_one
  have h8 : α ^ 8 = -1 := by
    simpa using pow_eight_eq_intCast hmin
  have htop := TauCeti.NumberField.isRingMonogenizer_def.mp hα
  have mk_mono : ∀ (β : 𝓞 K) (n : ℕ), β ^ n = α →
      TauCeti.NumberField.IsRingMonogenizer β := by
    intro β n hβn
    rw [TauCeti.NumberField.isRingMonogenizer_def, eq_top_iff, ← htop, Algebra.adjoin_le_iff,
      Set.singleton_subset_iff, Algebra.adjoin_singleton_eq_range_aeval]
    refine ⟨X ^ n, ?_⟩
    change aeval β (X ^ n : ℤ[X]) = α
    rw [map_pow, aeval_X, hβn]
  refine ⟨hα, mk_mono (α ^ 5) 13 ?_, mk_mono (α ^ 3) 11 ?_, mk_mono (α ^ 7) 7 ?_⟩
  · calc
      (α ^ 5) ^ 13 = (α ^ 8) ^ 8 * α := by ring
      _ = α := by rw [h8]; ring
  · calc
      (α ^ 3) ^ 11 = (α ^ 8) ^ 4 * α := by ring
      _ = α := by rw [h8]; ring
  · calc
      (α ^ 7) ^ 7 = (α ^ 8) ^ 6 * α := by ring
      _ = α := by rw [h8]; ring

/-- For `m = -1`, the four canonical power-basis generators `α, α^5, α^3, α^7` are pairwise
inequivalent under `NumberField.PureOcticGeneratorEquiv`. -/
theorem pairwise_inequiv_canonical_neg_one {α : 𝓞 K}
    (hmin : minpoly ℤ α = X ^ 8 - C (-1))
    (hgen : Algebra.adjoin ℚ ({(α : K)} : Set K) = ⊤) :
    [α, α ^ 5, α ^ 3, α ^ 7].Pairwise
      (fun β γ ↦ ¬ NumberField.PureOcticGeneratorEquiv β γ) := by
  have hmono : TauCeti.NumberField.IsRingMonogenizer α :=
    (isRingMonogenizer_canonical_neg_one hmin hgen).1
  let b := pureOcticIntBasis hmin hmono
  have hne : ∀ (i j : Fin 8), i ≠ 0 → i ≠ j →
      ¬ NumberField.PureOcticGeneratorEquiv (b i) (b j) := by
    intro i j hi0 hij heq
    rw [NumberField.pureOcticGeneratorEquiv_iff] at heq
    rcases heq with ⟨a, h | h⟩
    · have hb0 : (a : 𝓞 K) = a • b 0 := by simp [b, zsmul_eq_mul]
      rw [hb0] at h
      have hrepr := congrArg (fun x ↦ b.equivFun x i) h
      simp only [map_add, map_zsmul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Module.Basis.equivFun_self] at hrepr
      split_ifs at hrepr <;> omega
    · have hb0 : (a : 𝓞 K) = a • b 0 := by simp [b, zsmul_eq_mul]
      rw [hb0] at h
      have hrepr := congrArg (fun x ↦ b.equivFun x i) h
      simp only [map_sub, map_zsmul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Module.Basis.equivFun_self] at hrepr
      split_ifs at hrepr <;> omega
  have hb1 : b 1 = α := by simp [b]
  have hb3 : b 3 = α ^ 3 := by simp [b]
  have hb5 : b 5 = α ^ 5 := by simp [b]
  have hb7 : b 7 = α ^ 7 := by simp [b]
  rw [← hb7, ← hb5, ← hb3, ← hb1]
  refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_,
    List.pairwise_singleton _ _⟩⟩⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hne 1 5 (by decide) (by decide)
    · exact hne 1 3 (by decide) (by decide)
    · exact hne 1 7 (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hne 5 3 (by decide) (by decide)
    · exact hne 5 7 (by decide) (by decide)
  · intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact hne 3 7 (by decide) (by decide)

end IntegralBasisAndCanonical

universe u in
/-- Assuming `NumberField.PureOcticMonogenityConjecture`, for every `m ∈ (-5000, 0)` satisfying
`IsPureOcticMonogenicParam m`, every power-integral-basis generator `γ` of `K = ℚ(m^(1/8))` is
equivalent to a canonical generator. -/
theorem conjecture_implies_canonical_on_neg5000
    (hConj : NumberField.PureOcticMonogenityConjecture.{u})
    {K : Type u} [Field K] [NumberField K] {m : ℤ} {α : 𝓞 K}
    (hm : m ∈ pureOcticMonogenicParamsNeg5000)
    (hmin : minpoly ℤ α = X ^ 8 - C m)
    (hgen : Algebra.adjoin ℚ ({(α : K)} : Set K) = ⊤)
    {γ : 𝓞 K} (hγ : TauCeti.NumberField.IsRingMonogenizer γ) :
    NumberField.IsPureOcticCanonicalGenerator m α γ := by
  obtain ⟨⟨_, hm_neg⟩, hm_param⟩ := (mem_pureOcticMonogenicParamsNeg5000_iff m).mp hm
  exact (NumberField.pureOcticMonogenityConjecture_iff.mp hConj) m α hm_neg hm_param hmin hgen γ hγ

end Papers.arxiv_2402_09293
