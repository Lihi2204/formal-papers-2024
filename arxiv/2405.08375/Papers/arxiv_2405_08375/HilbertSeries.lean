module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Corbo Esposito, Rosa Fera,
   Francesco Romeo, "OliVier: an Oil and Vinegar based cryptosystem", arXiv:2405.08375v1,
   https://arxiv.org/abs/2405.08375v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_08375/README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.KrullDimension.Regular
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2405_08375.Defs

import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.Quotient.Noetherian

/-!
# Hilbert Series, Regular Sequences, and Cryptographic Semiregularity

This module formalizes Subsection 2.1 of Corbo Esposito, Fera, and Romeo (`arXiv:2405.08375v1`):
Hilbert functions, Hilbert-Poincaré series, degree of regularity, characterizations of homogeneous
quadratic regular sequences, and cryptographic semiregularity over `𝔽₂`.

## Main declarations

* `Papers.arxiv_2405_08375.polyHilbertFunction`, `polyHilbertSeries`, `gradedHilbertFunction`,
  `gradedHilbertSeries`, `degreeOfRegularity`: Hilbert functions, Hilbert-Poincaré series, and
  degrees of regularity for polynomial rings and `S_q`.
* `Papers.arxiv_2405_08375.no_nonneg_powerSeries_mul_one_add_X_sq_pow`,
  `prop_regSeq_literal_disproof`, `prop_regSeq_standing_nonvacuous`: proof that the untruncated
  power series `(1 + t)^n / (1 + t^2)^m` always has strictly negative coefficients for `m ≥ 1`,
  providing a standard-Lean-axioms counterexample to the literal untruncated formula in
  Proposition 2.2.
* `Papers.arxiv_2405_08375.krullDim_quotient_of_isRegular_homog_pos`,
  `isRegular_iff_polyHilbertSeries_quad`, `prop_regSeq_repaired`: sharp polynomial-ring
  characterization of homogeneous quadratic regular sequences via Krull dimension `n - m` and
  Hilbert series `(1 - t^2)^m / (1 - t)^n`.
* `Papers.arxiv_2405_08375.booleanSemiregularSeries`, `truncatedSemiregularSeries`,
  `IsCryptographicSemiregular`: Definition 2.3 over `S₂` with positive truncation
  `[(1 + t)^n / (1 + t^2)^m]_+`.

## Source correspondence

* Hilbert function, Hilbert-Poincaré series, degree of regularity (`main.tex:380-396`).
* Proposition on regular sequences (`main.tex:409-419`).
* Cryptographic semiregularity (`main.tex:421-426`).

## Formalization Notes

* In `main.tex:409-419` and `main.tex:421-426`, the displayed rational
  series `(1 + t)^n / (1 + t^2)^m` omits the truncation brackets `[ · ]_+` when working in
  `S₂ = 𝔽₂[x₁, ..., xₙ]/(x₁², ..., xₙ²)` (which the authors apply in Examples 3.1 and 3.2 at
  `main.tex:514, 552`), whereas in `R = 𝔽₂[x₁, ..., xₙ]` without field equations a homogeneous
  quadratic regular sequence has Krull dimension `n - m` and Hilbert series
  `(1 - t^2)^m / (1 - t)^n`. Both the literal disproof (`prop_regSeq_literal_disproof`) and both
  sharp statements (`prop_regSeq_repaired`, `IsCryptographicSemiregular`) are proved here.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_08375

open MvPolynomial RingTheory.Sequence
open scoped Pointwise nonZeroDivisors

/-! ### Hilbert function, Hilbert-Poincaré series, and degree of regularity -/

section HilbertInvariants

/-- The Hilbert function `H_{R/I}(d) = dim_K (R/I)_d` of an ideal `I ⊆ K[x₁, ..., xₙ]`. -/
def polyHilbertFunction {K : Type*} [CommRing K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (d : ℕ) : ℕ :=
  Module.finrank K ((homogeneousSubmodule (Fin n) K d).map (Ideal.Quotient.mkₐ K I).toLinearMap)

/-- The degree-`d` homogeneous slice `I_d = I ∩ R_d` of an ideal `I ⊆ K[x₁, ..., xₙ]`. -/
def polyIdealComponent {K : Type*} [CommRing K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (d : ℕ) :
    Submodule K (MvPolynomial (Fin n) K) :=
  I.restrictScalars K ⊓ homogeneousSubmodule (Fin n) K d

/-- Rank-nullity identity `H_{R/I}(d) + dim_K I_d = dim_K R_d` (`main.tex:393`). -/
theorem polyHilbertFunction_add_finrank_ideal {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (d : ℕ) :
    polyHilbertFunction I d + Module.finrank K (polyIdealComponent I d) =
      Module.finrank K (homogeneousSubmodule (Fin n) K d) := by
  have : Module.Finite K (homogeneousSubmodule (Fin n) K d) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin n) K d)
  let q := ((Ideal.Quotient.mkₐ K I).toLinearMap).domRestrict (homogeneousSubmodule (Fin n) K d)
  have hrange : LinearMap.range q =
      (homogeneousSubmodule (Fin n) K d).map (Ideal.Quotient.mkₐ K I).toLinearMap := by
    ext x
    simp [q]
  have hker_map : (LinearMap.ker q).map (homogeneousSubmodule (Fin n) K d).subtype =
      polyIdealComponent I d := by
    ext p
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Subtype.exists,
      exists_and_right, exists_eq_right, q, LinearMap.domRestrict_apply, Ideal.Quotient.mkₐ_eq_mk,
      AlgHom.toLinearMap_apply, Ideal.Quotient.eq_zero_iff_mem, polyIdealComponent,
      Submodule.mem_inf]
    exact ⟨fun ⟨hp, hI⟩ ↦ ⟨hI, hp⟩, fun ⟨hI, hp⟩ ↦ ⟨hp, hI⟩⟩
  have hker_finrank : Module.finrank K (LinearMap.ker q) =
      Module.finrank K (polyIdealComponent I d) := by
    rw [← hker_map]
    exact (Submodule.equivMapOfInjective _ Subtype.val_injective _).finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker q
  rwa [hrange, hker_finrank] at hrn

/-- Subtracted form `H_{R/I}(d) = dim_K R_d - dim_K I_d` (`main.tex:393`). -/
theorem polyHilbertFunction_eq_sub {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (d : ℕ) :
    polyHilbertFunction I d =
      Module.finrank K (homogeneousSubmodule (Fin n) K d) -
        Module.finrank K (polyIdealComponent I d) := by
  have h := polyHilbertFunction_add_finrank_ideal I d
  omega

/-- The Hilbert-Poincaré formal power series `HS_{R/I}(t) = ∑_{d ∈ ℕ} H_{R/I}(d) t^d`
(`main.tex:385-386`). -/
def polyHilbertSeries {K : Type*} [CommRing K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) : PowerSeries ℤ :=
  PowerSeries.mk fun d ↦ (polyHilbertFunction I d : ℤ)

@[simp]
lemma coeff_polyHilbertSeries {K : Type*} [CommRing K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (d : ℕ) :
    PowerSeries.coeff d (polyHilbertSeries I) = (polyHilbertFunction I d : ℤ) := by
  simp [polyHilbertSeries]

/-- The Hilbert function `H_{S_q / J}(d)` of an ideal `J ⊆ S_q`. -/
def gradedHilbertFunction {K : Type*} [CommRing K] {q n : ℕ}
    (J : Ideal (GradedFieldQuotient K q n)) (d : ℕ) : ℕ :=
  Module.finrank K ((gradedComponent K q n d).map (Ideal.Quotient.mkₐ K J).toLinearMap)

/-- The Hilbert-Poincaré series `HS_{S_q / J}(t)` of an ideal `J ⊆ S_q`. -/
def gradedHilbertSeries {K : Type*} [CommRing K] {q n : ℕ}
    (J : Ideal (GradedFieldQuotient K q n)) : PowerSeries ℤ :=
  PowerSeries.mk fun d ↦ (gradedHilbertFunction J d : ℤ)

@[simp]
lemma coeff_gradedHilbertSeries {K : Type*} [CommRing K] {q n : ℕ}
    (J : Ideal (GradedFieldQuotient K q n)) (d : ℕ) :
    PowerSeries.coeff d (gradedHilbertSeries J) = (gradedHilbertFunction J d : ℤ) := by
  simp [gradedHilbertSeries]

/-- The degree of regularity of an ideal `J ⊆ S_q`, defined as the smallest degree `d` at which
`J_d = (S_q)_d`, i.e., `H_{S_q / J}(d) = 0` (`main.tex:393-395`). -/
def degreeOfRegularity {K : Type*} [CommRing K] {q n : ℕ}
    (J : Ideal (GradedFieldQuotient K q n)) : ℕ :=
  sInf { d : ℕ | gradedHilbertFunction J d = 0 }

/-- In `S₂`, `gradedHilbertFunction J (n + 1) = 0`, ensuring `degreeOfRegularity J` is always
attained on a nonempty set and bounded above by `n + 1`. -/
theorem degreeOfRegularity_two_le_succ {K : Type*} [Field K] {n : ℕ}
    (J : Ideal (GradedFieldQuotient K 2 n)) :
    degreeOfRegularity J ≤ n + 1 ∧ { d : ℕ | gradedHilbertFunction J d = 0 }.Nonempty := by
  have hbot : gradedComponent K 2 n (n + 1) = ⊥ := by
    have : Module.Finite K (gradedComponent K 2 n (n + 1)) :=
      Module.Finite.of_surjective (gradedComponentEquiv K n (n + 1)).symm.toLinearMap
        (gradedComponentEquiv K n (n + 1)).symm.surjective
    rw [← Submodule.finrank_eq_zero, finrank_gradedComponent_two,
      Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
  have hvanish : gradedHilbertFunction J (n + 1) = 0 := by
    unfold gradedHilbertFunction; rw [hbot, Submodule.map_bot, finrank_bot]
  exact ⟨Nat.sInf_le hvanish, ⟨n + 1, hvanish⟩⟩

end HilbertInvariants
section PowerSeriesNegativity

private lemma coeff_mul_one_add_X_sq (G : PowerSeries ℤ) (d : ℕ) :
    PowerSeries.coeff d (G * (1 + PowerSeries.X ^ 2)) =
      PowerSeries.coeff d G + (if 2 ≤ d then PowerSeries.coeff (d - 2) G else 0) := by
  rw [mul_add, mul_one, map_add, mul_comm G, PowerSeries.coeff_X_pow_mul']

lemma coeff_one_add_X_pow (n d : ℕ) :
    PowerSeries.coeff d ((1 + PowerSeries.X : PowerSeries ℤ) ^ n) = (n.choose d : ℤ) := by
  induction n generalizing d with
  | zero => cases d <;> simp
  | succ n ih =>
    rw [pow_succ, mul_add, mul_one, map_add, ih]
    cases d with
    | zero => simp
    | succ d =>
      have hx : PowerSeries.coeff (d + 1) ((1 + PowerSeries.X : PowerSeries ℤ) ^ n * PowerSeries.X)
          = PowerSeries.coeff d ((1 + PowerSeries.X : PowerSeries ℤ) ^ n) := by
        rw [← pow_one PowerSeries.X, PowerSeries.coeff_mul_X_pow]
      rw [hx, ih, Nat.choose_succ_succ]; push_cast; ring

private lemma nonneg_mul_one_add_X_sq_pow {H : PowerSeries ℤ}
    (hH : ∀ d, 0 ≤ PowerSeries.coeff d H) (k d : ℕ) :
    0 ≤ PowerSeries.coeff d (H * (1 + PowerSeries.X ^ 2) ^ k) := by
  induction k generalizing d with
  | zero => simpa using hH d
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, coeff_mul_one_add_X_sq]
    have h1 := ih d; split_ifs with hd
    · have h2 := ih (d - 2); omega
    · omega

/-- Real and imaginary parts `(aₙ, bₙ)` of `(1 + i)^n`, satisfying `aₙ² + bₙ² = 2^n`. -/
def gaussianOneAddIPow : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => let p := gaussianOneAddIPow n; (p.1 - p.2, p.1 + p.2)

lemma gaussianOneAddIPow_norm (n : ℕ) :
    (gaussianOneAddIPow n).1 ^ 2 + (gaussianOneAddIPow n).2 ^ 2 = (2 : ℤ) ^ n := by
  induction n with
  | zero => simp [gaussianOneAddIPow]
  | succ n ih =>
    have h1 : (gaussianOneAddIPow (n + 1)).1 =
        (gaussianOneAddIPow n).1 - (gaussianOneAddIPow n).2 := rfl
    have h2 : (gaussianOneAddIPow (n + 1)).2 =
        (gaussianOneAddIPow n).1 + (gaussianOneAddIPow n).2 := rfl
    rw [h1, h2, pow_succ (2 : ℤ) n]
    calc ((gaussianOneAddIPow n).1 - (gaussianOneAddIPow n).2) ^ 2 +
          ((gaussianOneAddIPow n).1 + (gaussianOneAddIPow n).2) ^ 2
      _ = ((gaussianOneAddIPow n).1 ^ 2 + (gaussianOneAddIPow n).2 ^ 2) * 2 := by ring
      _ = (2 : ℤ) ^ n * 2 := by rw [ih]

lemma alt_even_odd_sum_binom (n : ℕ) :
    (∑ k ∈ Finset.range (n + 2), (-1 : ℤ) ^ k * (n.choose (2 * k) : ℤ)) =
        (gaussianOneAddIPow n).1 ∧
      (∑ k ∈ Finset.range (n + 2), (-1 : ℤ) ^ k * (n.choose (2 * k + 1) : ℤ)) =
        (gaussianOneAddIPow n).2 := by
  induction n with
  | zero =>
    simp [Finset.sum_range_succ, gaussianOneAddIPow]
  | succ n ih =>
    rcases ih with ⟨ihe, iho⟩
    have heven : ∑ k ∈ Finset.range (n + 3), (-1 : ℤ) ^ k * ((n + 1).choose (2 * k) : ℤ) =
        (gaussianOneAddIPow n).1 - (gaussianOneAddIPow n).2 := by
      rw [Finset.sum_range_succ' _ (n + 2)]
      simp only [mul_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
      have hstep : ∀ k, (-1 : ℤ) ^ (k + 1) * ((n + 1).choose (2 * (k + 1)) : ℤ) =
          (-1 : ℤ) ^ (k + 1) * (n.choose (2 * (k + 1)) : ℤ) -
            (-1 : ℤ) ^ k * (n.choose (2 * k + 1) : ℤ) := by
        intro k
        have hch : (n + 1).choose (2 * (k + 1)) =
            n.choose (2 * k + 1) + n.choose (2 * (k + 1)) := by
          simpa [Nat.mul_add] using Nat.choose_succ_succ n (2 * k + 1)
        rw [hch, Nat.cast_add, pow_succ]
        ring
      simp_rw [hstep, Finset.sum_sub_distrib]
      have h1 : (∑ k ∈ Finset.range (n + 2),
            (-1 : ℤ) ^ (k + 1) * (n.choose (2 * (k + 1)) : ℤ)) + 1 =
          ∑ k ∈ Finset.range (n + 3), (-1 : ℤ) ^ k * (n.choose (2 * k) : ℤ) := by
        rw [Finset.sum_range_succ' _ (n + 2)]
        simp
      have hlast : (-1 : ℤ) ^ (n + 2) * (n.choose (2 * (n + 2)) : ℤ) = 0 := by
        rw [Nat.choose_eq_zero_of_lt (by omega)]
        simp
      have h1' : ∑ k ∈ Finset.range (n + 3), (-1 : ℤ) ^ k * (n.choose (2 * k) : ℤ) =
          (gaussianOneAddIPow n).1 := by
        rw [show n + 3 = (n + 2) + 1 from rfl, Finset.sum_range_succ, hlast, add_zero, ihe]
      rw [h1'] at h1
      linarith
    have hodd : ∑ k ∈ Finset.range (n + 3), (-1 : ℤ) ^ k * ((n + 1).choose (2 * k + 1) : ℤ) =
        (gaussianOneAddIPow n).1 + (gaussianOneAddIPow n).2 := by
      have hstep : ∀ k, (-1 : ℤ) ^ k * ((n + 1).choose (2 * k + 1) : ℤ) =
          (-1 : ℤ) ^ k * (n.choose (2 * k) : ℤ) +
            (-1 : ℤ) ^ k * (n.choose (2 * k + 1) : ℤ) := by
        intro k
        rw [Nat.choose_succ_succ n (2 * k), Nat.cast_add]
        ring
      simp_rw [hstep, Finset.sum_add_distrib]
      rw [show n + 3 = (n + 2) + 1 from rfl, Finset.sum_range_succ _ (n + 2),
        Finset.sum_range_succ _ (n + 2)]
      have hlast1 : (-1 : ℤ) ^ (n + 2) * (n.choose (2 * (n + 2)) : ℤ) = 0 := by
        rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
      have hlast2 : (-1 : ℤ) ^ (n + 2) * (n.choose (2 * (n + 2) + 1) : ℤ) = 0 := by
        rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
      rw [hlast1, hlast2, add_zero, add_zero, ihe, iho]
    exact ⟨heven, hodd⟩

/-- For every `n ∈ ℕ` and `m ≥ 1`, no formal power series `H ∈ ℤ⟦X⟧` with all non-negative
coefficients satisfies `H * (1 + X^2)^m = (1 + X)^n`. -/
theorem no_nonneg_powerSeries_mul_one_add_X_sq_pow {n m : ℕ} (hm : 1 ≤ m)
    {H : PowerSeries ℤ} (hH : ∀ d, 0 ≤ PowerSeries.coeff d H) :
    H * (1 + PowerSeries.X ^ 2) ^ m ≠ (1 + PowerSeries.X) ^ n := by
  intro heq
  set G := H * (1 + PowerSeries.X ^ 2) ^ (m - 1)
  have hG_nonneg : ∀ d, 0 ≤ PowerSeries.coeff d G :=
    nonneg_mul_one_add_X_sq_pow hH (m - 1)
  have hG_eq : G * (1 + PowerSeries.X ^ 2) = (1 + PowerSeries.X) ^ n := by
    calc G * (1 + PowerSeries.X ^ 2)
      _ = H * ((1 + PowerSeries.X ^ 2) ^ (m - 1) * (1 + PowerSeries.X ^ 2)) := by
          simp [G, mul_assoc]
      _ = H * (1 + PowerSeries.X ^ 2) ^ m := by
          rw [← pow_succ, Nat.sub_add_cancel hm]
      _ = (1 + PowerSeries.X) ^ n := heq
  have hG_zero : ∀ d, n < d → PowerSeries.coeff d G = 0 := by
    intro d hd
    have hc := congrArg (PowerSeries.coeff (d + 2)) hG_eq
    rw [coeff_mul_one_add_X_sq, coeff_one_add_X_pow,
      Nat.choose_eq_zero_of_lt (by omega)] at hc
    have h2 : 2 ≤ d + 2 := by omega
    simp only [h2, ↓reduceIte, add_tsub_cancel_right, Nat.cast_zero] at hc
    have hpos1 := hG_nonneg (d + 2)
    have hpos2 := hG_nonneg d
    omega
  have htele : ∀ r ≤ 1, ∀ N, ∑ k ∈ Finset.range (N + 1),
      (-1 : ℤ) ^ k * PowerSeries.coeff (2 * k + r) (G * (1 + PowerSeries.X ^ 2)) =
        (-1 : ℤ) ^ N * PowerSeries.coeff (2 * N + r) G := by
    intro r hr N
    induction N with
    | zero =>
      have hnot : ¬ 2 ≤ r := by omega
      simp [coeff_mul_one_add_X_sq, hnot]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, coeff_mul_one_add_X_sq]
      have hle : 2 ≤ 2 * (N + 1) + r := by omega
      have hsub : 2 * (N + 1) + r - 2 = 2 * N + r := by omega
      simp only [hle, ↓reduceIte, hsub, pow_succ]; ring
  have heven0 : (gaussianOneAddIPow n).1 = 0 := by
    rw [← (alt_even_odd_sum_binom n).1]
    have hsum : (∑ k ∈ Finset.range (n + 2), (-1 : ℤ) ^ k * (n.choose (2 * k) : ℤ)) =
        ∑ k ∈ Finset.range (n + 2),
          (-1 : ℤ) ^ k * PowerSeries.coeff (2 * k + 0) (G * (1 + PowerSeries.X ^ 2)) :=
      Finset.sum_congr rfl fun k _ ↦ by simp [hG_eq, coeff_one_add_X_pow]
    rw [hsum, htele 0 (by decide) (n + 1), hG_zero (2 * (n + 1) + 0) (by omega), mul_zero]
  have hodd0 : (gaussianOneAddIPow n).2 = 0 := by
    rw [← (alt_even_odd_sum_binom n).2]
    have hsum : (∑ k ∈ Finset.range (n + 2), (-1 : ℤ) ^ k * (n.choose (2 * k + 1) : ℤ)) =
        ∑ k ∈ Finset.range (n + 2),
          (-1 : ℤ) ^ k * PowerSeries.coeff (2 * k + 1) (G * (1 + PowerSeries.X ^ 2)) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hG_eq, coeff_one_add_X_pow]
    rw [hsum, htele 1 le_rfl (n + 1), hG_zero (2 * (n + 1) + 1) (by omega), mul_zero]
  have hnorm := gaussianOneAddIPow_norm n
  rw [heven0, hodd0] at hnorm
  have hpos : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
  linarith

end PowerSeriesNegativity

/-! ### Regular sequences of homogeneous quadrics: Krull dimension and Hilbert series -/

section RegularSequenceHilbert

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type*} [Field K]

private lemma ofList_eq_span_mem {R : Type*} [CommRing R] (L : List R) :
    Ideal.ofList L = Ideal.span { p | p ∈ L } := by
  induction L with
  | nil => simp [Ideal.ofList_nil]
  | cons a l ihl =>
    rw [Ideal.ofList_cons, ihl, ← Ideal.span_union]
    congr 1
    ext x
    simp

private lemma polyHilbertFunction_step_of_isHomogeneous {n k : ℕ}
    {I : Ideal (MvPolynomial (Fin n) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) K))
    {p : MvPolynomial (Fin n) K} (hp : p.IsHomogeneous k) :
    (∀ d < k, polyHilbertFunction (I ⊔ Ideal.span {p}) d = polyHilbertFunction I d) ∧
      ∀ d, polyHilbertFunction (I ⊔ Ideal.span {p}) (d + k) +
          polyHilbertFunction I d =
        polyHilbertFunction I (d + k) +
          Module.finrank K (LinearMap.ker
            ((LinearMap.mulLeft K (Ideal.Quotient.mk I p)).domRestrict
              ((homogeneousSubmodule (Fin n) K d).map (Ideal.Quotient.mkₐ K I).toLinearMap))) := by
  let Qd := fun m ↦ (homogeneousSubmodule (Fin n) K m).map (Ideal.Quotient.mkₐ K I).toLinearMap
  have hfin : ∀ m, Module.Finite K (Qd m) := fun m ↦ by
    have : Module.Finite K (homogeneousSubmodule (Fin n) K m) :=
      Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin n) K m)
    exact Module.Finite.map _ _
  constructor
  · intro d hd
    have heq : polyIdealComponent (I ⊔ Ideal.span {p}) d = polyIdealComponent I d := by
      apply le_antisymm
      · rintro x ⟨hxIJ, hxd⟩
        refine ⟨?_, hxd⟩
        rcases Submodule.mem_sup.mp hxIJ with ⟨y, hyI, z, hzp, rfl⟩
        rcases Ideal.mem_span_singleton.mp hzp with ⟨q, rfl⟩
        have hcomp_sum : homogeneousComponent d (y + p * q) = y + p * q :=
          homogeneousComponent_eq_self hxd
        have hy_mem : homogeneousComponent d y ∈ I :=
          homogeneousComponent_mem_of_mem hI hyI d
        have hpq_zero : homogeneousComponent d (p * q) = 0 := by
          rw [q.as_sum, Finset.mul_sum, map_sum]
          apply Finset.sum_eq_zero
          intro m _
          have hm_hom : (p * monomial m (q.coeff m)).IsHomogeneous (k + m.degree) :=
            hp.mul (isHomogeneous_monomial _ rfl)
          rw [homogeneousComponent_of_mem hm_hom]
          have hne : d ≠ k + m.degree := by omega
          simp [hne]
        rw [← hcomp_sum, map_add, hpq_zero, add_zero]
        exact hy_mem
      · rintro x ⟨hxI, hxd⟩
        exact ⟨Ideal.mem_sup_left hxI, hxd⟩
    rw [polyHilbertFunction_eq_sub, polyHilbertFunction_eq_sub, heq]
  · intro d
    have := hfin d
    have := hfin (d + k)
    let μ : Qd d →ₗ[K] Qd (d + k) :=
      { toFun := fun x ↦ ⟨Ideal.Quotient.mk I p * x.1, by
          rcases x.2 with ⟨g, hg, hxg⟩
          rw [← hxg]
          exact ⟨p * g, by simpa [add_comm] using hp.mul hg,
            by simp [Ideal.Quotient.mkₐ_eq_mk]⟩⟩
        map_add' := fun x y ↦ by ext1; simp [mul_add]
        map_smul' := fun c x ↦ by
          ext1
          change Ideal.Quotient.mk I p * (c • x.1) = c • (Ideal.Quotient.mk I p * x.1)
          rw [mul_smul_comm] }
    let π : Qd (d + k) →ₗ[K]
        (homogeneousSubmodule (Fin n) K (d + k)).map
          (Ideal.Quotient.mkₐ K (I ⊔ Ideal.span {p})).toLinearMap :=
      { toFun := fun x ↦ ⟨Ideal.Quotient.factor le_sup_left x.1, by
          rcases x.2 with ⟨g, hg, hxg⟩
          rw [← hxg]
          exact ⟨g, hg, rfl⟩⟩
        map_add' := fun x y ↦ by ext1; simp
        map_smul' := fun c x ↦ by
          ext1
          rcases x with ⟨_, g, _, rfl⟩
          change Ideal.Quotient.factor le_sup_left (c • Ideal.Quotient.mkₐ K I g) =
            c • Ideal.Quotient.factor le_sup_left (Ideal.Quotient.mkₐ K I g)
          rw [← map_smul, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.factor_mk,
            Ideal.Quotient.factor_mk, ← Ideal.Quotient.mkₐ_eq_mk K, map_smul] }
    have hπ_surj : Function.Surjective π := by
      rintro ⟨z, g, hg, rfl⟩
      exact ⟨⟨(Ideal.Quotient.mkₐ K I) g, g, hg, rfl⟩, rfl⟩
    have hker_π : LinearMap.ker π = LinearMap.range μ := by
      ext x
      rcases x with ⟨w, g, hg, rfl⟩
      simp only [LinearMap.mem_ker, Subtype.ext_iff, LinearMap.mem_range, Subtype.exists, π, μ,
        LinearMap.coe_mk, AddHom.coe_mk, ZeroMemClass.coe_zero, Ideal.Quotient.mkₐ_eq_mk,
        AlgHom.toLinearMap_apply, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
      constructor
      · intro hgIJ
        rcases Submodule.mem_sup.mp hgIJ with ⟨y, hyI, z, hzp, hsum⟩
        rcases Ideal.mem_span_singleton.mp hzp with ⟨q, rfl⟩
        have hcomp_g : homogeneousComponent (d + k) g = g := homogeneousComponent_eq_self hg
        have hy_mem : homogeneousComponent (d + k) y ∈ I :=
          homogeneousComponent_mem_of_mem hI hyI (d + k)
        set qd := homogeneousComponent d q
        have hqd_mem : qd ∈ homogeneousSubmodule (Fin n) K d := homogeneousComponent_mem d q
        have hpq : homogeneousComponent (d + k) (p * q) = p * qd := by
          conv_lhs => rw [q.as_sum, Finset.mul_sum, map_sum]
          rw [show qd = ∑ m ∈ q.support with m.degree = d, monomial m (q.coeff m) from
            homogeneousComponent_apply d q, Finset.mul_sum]
          have hterm : ∀ m : Fin n →₀ ℕ,
              homogeneousComponent (d + k) (p * monomial m (q.coeff m)) =
                if m.degree = d then p * monomial m (q.coeff m) else 0 := by
            intro m
            rw [homogeneousComponent_of_mem (hp.mul (isHomogeneous_monomial _ rfl))]
            by_cases hmd : m.degree = d
            · have hkmd : d + k = k + m.degree := by omega
              simp [hmd, hkmd]
            · have hkmd : d + k ≠ k + m.degree := by omega
              simp [hmd, hkmd]
          simp_rw [hterm]
          rw [Finset.sum_filter]
        have hg_sub : g - p * qd ∈ I := by
          rw [← hcomp_g, ← hsum, map_add, ← hpq]
          simpa using hy_mem
        refine ⟨Ideal.Quotient.mk I qd, ⟨qd, hqd_mem, rfl⟩, ?_⟩
        exact Ideal.Quotient.eq.mpr (by simpa [sub_eq_neg_add, add_comm] using I.neg_mem hg_sub)
      · rintro ⟨_, ⟨qd, _, hqd_mk⟩, hmul⟩
        rw [← hqd_mk] at hmul
        have hsub : p * qd - g ∈ I := Ideal.Quotient.eq.mp hmul
        have hg_eq : g = (g - p * qd) + p * qd := by ring
        rw [hg_eq]
        exact Submodule.add_mem_sup (by simpa using I.neg_mem hsub)
          (Ideal.mem_span_singleton.mpr ⟨qd, rfl⟩)
    have hrn_π := LinearMap.finrank_range_add_finrank_ker π
    rw [LinearMap.range_eq_top.mpr hπ_surj, finrank_top, hker_π] at hrn_π
    have hrn_μ := LinearMap.finrank_range_add_finrank_ker μ
    have hset : LinearMap.ker μ =
        LinearMap.ker ((LinearMap.mulLeft K (Ideal.Quotient.mk I p)).domRestrict (Qd d)) := by
      ext x
      simp [μ, Subtype.ext_iff]
    rw [hset] at hrn_μ
    unfold polyHilbertFunction
    change Module.finrank K
        ((homogeneousSubmodule (Fin n) K (d + k)).map
          (Ideal.Quotient.mkₐ K (I ⊔ Ideal.span {p})).toLinearMap) +
        Module.finrank K (Qd d) =
      Module.finrank K (Qd (d + k)) +
        Module.finrank K (LinearMap.ker
          ((LinearMap.mulLeft K (Ideal.Quotient.mk I p)).domRestrict (Qd d)))
    omega

private lemma polyHilbertSeries_step_of_isHomogeneous {n k : ℕ}
    {I : Ideal (MvPolynomial (Fin n) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) K))
    {p : MvPolynomial (Fin n) K} (hp : p.IsHomogeneous k) :
    ∃ Δ : PowerSeries ℤ,
      (∀ d, 0 ≤ PowerSeries.coeff d Δ) ∧
      (Δ = 0 ↔ IsSMulRegular (MvPolynomial (Fin n) K ⧸ I) p) ∧
      polyHilbertSeries (I ⊔ Ideal.span {p}) =
        (1 - PowerSeries.X ^ k) * polyHilbertSeries I + Δ := by
  let Qd := fun m ↦ (homogeneousSubmodule (Fin n) K m).map (Ideal.Quotient.mkₐ K I).toLinearMap
  let kerDim : ℕ → ℕ := fun m ↦
    if k ≤ m then
      Module.finrank K (LinearMap.ker
        ((LinearMap.mulLeft K (Ideal.Quotient.mk I p)).domRestrict (Qd (m - k))))
    else 0
  refine ⟨PowerSeries.mk fun m ↦ (kerDim m : ℤ), fun m ↦ Nat.cast_nonneg _, ?_, ?_⟩
  · constructor
    · intro hΔ0 x y hxy
      change p • x = p • y at hxy
      have hzero : Ideal.Quotient.mk I p * (x - y) = 0 := by
        have : p • (x - y) = 0 := by rw [smul_sub, hxy, sub_self]
        exact this
      obtain ⟨g, hg_eq⟩ := Ideal.Quotient.mk_surjective (x - y)
      suffices Ideal.Quotient.mk I g = 0 by
        rw [hg_eq] at this
        exact sub_eq_zero.mp this
      rw [← hg_eq] at hzero
      rw [g.as_sum, ← Finset.sum_fiberwise_of_maps_to
        (g := Finsupp.degree) (t := g.support.image Finsupp.degree)
        (fun m hm ↦ Finset.mem_image_of_mem _ hm), map_sum]
      apply Finset.sum_eq_zero
      intro d _
      set gd := ∑ m ∈ g.support with m.degree = d, monomial m (g.coeff m)
      have hgd_hom : gd.IsHomogeneous d :=
        IsHomogeneous.sum _ _ _ fun m hm ↦ isHomogeneous_monomial _ (Finset.mem_filter.mp hm).2
      have hpg_mem : p * g ∈ I := by
        rwa [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
      have hpgd_mem : p * gd ∈ I := by
        have hcomp : homogeneousComponent (d + k) (p * g) = p * gd := by
          rw [g.as_sum, Finset.mul_sum, map_sum, Finset.mul_sum]
          have hterm : ∀ m : Fin n →₀ ℕ,
              homogeneousComponent (d + k) (p * monomial m (g.coeff m)) =
                if m.degree = d then p * monomial m (g.coeff m) else 0 := by
            intro m
            rw [homogeneousComponent_of_mem (hp.mul (isHomogeneous_monomial _ rfl))]
            by_cases hmd : m.degree = d
            · have hkmd : d + k = k + m.degree := by omega
              simp [hmd, hkmd]
            · have hkmd : d + k ≠ k + m.degree := by omega
              simp [hmd, hkmd]
          simp_rw [hterm]
          rw [Finset.sum_filter]
        rw [← hcomp]
        exact homogeneousComponent_mem_of_mem hI hpg_mem (d + k)
      have hker_zero : kerDim (d + k) = 0 := by
        have hc := congrArg (PowerSeries.coeff (d + k)) hΔ0
        simp only [PowerSeries.coeff_mk, map_zero, Nat.cast_eq_zero] at hc
        exact hc
      have hkd : kerDim (d + k) = Module.finrank K (LinearMap.ker
          ((LinearMap.mulLeft K (Ideal.Quotient.mk I p)).domRestrict (Qd d))) := by
        dsimp only [kerDim]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_add_left k d) h, Nat.add_sub_cancel]
      rw [hkd] at hker_zero
      have : Module.Finite K (Qd d) := by
        have : Module.Finite K (homogeneousSubmodule (Fin n) K d) :=
          Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin n) K d)
        exact Module.Finite.map _ _
      have hbot : LinearMap.ker
          ((LinearMap.mulLeft K (Ideal.Quotient.mk I p)).domRestrict (Qd d)) = ⊥ :=
        Submodule.finrank_eq_zero.mp hker_zero
      let v : Qd d := ⟨Ideal.Quotient.mk I gd, gd, hgd_hom, rfl⟩
      have hv_ker : v ∈ LinearMap.ker
          ((LinearMap.mulLeft K (Ideal.Quotient.mk I p)).domRestrict (Qd d)) := by
        rw [LinearMap.mem_ker]
        change Ideal.Quotient.mk I p * Ideal.Quotient.mk I gd = 0
        rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]; exact hpgd_mem
      rw [hbot, Submodule.mem_bot] at hv_ker
      exact congrArg Subtype.val hv_ker
    · intro hreg; ext m
      simp only [PowerSeries.coeff_mk, map_zero, Nat.cast_eq_zero, kerDim]
      split_ifs with hkm
      · have hbot : LinearMap.ker
            ((LinearMap.mulLeft K (Ideal.Quotient.mk I p)).domRestrict (Qd (m - k))) = ⊥ := by
          rw [LinearMap.ker_eq_bot]; intro x y hxy; ext1; exact hreg hxy
        rw [hbot, finrank_bot]
      · rfl
  · rcases polyHilbertFunction_step_of_isHomogeneous hI hp with ⟨hlt, hge⟩
    ext m
    rw [coeff_polyHilbertSeries, map_add, PowerSeries.coeff_mk, sub_mul, one_mul, map_sub,
      coeff_polyHilbertSeries]
    by_cases hkm : k ≤ m
    · obtain ⟨d, rfl⟩ : ∃ d, m = d + k := ⟨m - k, by omega⟩
      have hxk : PowerSeries.coeff (d + k) (PowerSeries.X ^ k * polyHilbertSeries I) =
          (polyHilbertFunction I d : ℤ) := by
        rw [mul_comm, PowerSeries.coeff_mul_X_pow, coeff_polyHilbertSeries]
      rw [hxk]
      have hkd : kerDim (d + k) = Module.finrank K (LinearMap.ker
          ((LinearMap.mulLeft K (Ideal.Quotient.mk I p)).domRestrict (Qd d))) := by
        dsimp only [kerDim]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_add_left k d) h, Nat.add_sub_cancel]
      rw [hkd]
      have hstep : polyHilbertFunction (I ⊔ Ideal.span {p}) (d + k) +
          polyHilbertFunction I d = polyHilbertFunction I (d + k) +
          Module.finrank K (LinearMap.ker
            ((LinearMap.mulLeft K (Ideal.Quotient.mk I p)).domRestrict (Qd d))) := hge d
      omega
    · have hlt_m : m < k := Nat.lt_of_not_ge hkm
      have hxk : PowerSeries.coeff m (PowerSeries.X ^ k * polyHilbertSeries I) = 0 := by
        rw [PowerSeries.coeff_X_pow_mul']
        simp [hkm]
      rw [hxk, sub_zero, hlt m hlt_m]
      simp [kerDim, hkm]

end RegularSequenceHilbert

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- The Hilbert series of `K[x₁, ..., xₙ]` satisfies `(1 - X)^n * HS_R(X) = 1`. -/
theorem polyHilbertSeries_bot_mul_one_sub_X_pow (K : Type*) [Field K] (n : ℕ) :
    polyHilbertSeries (⊥ : Ideal (MvPolynomial (Fin n) K)) * (1 - PowerSeries.X) ^ n = 1 := by
  have hind : ∀ j : ℕ, j ≤ n →
      polyHilbertSeries
          (Ideal.span { X i | (i : Fin n) (_ : i.1 < j) } : Ideal (MvPolynomial (Fin n) K)) *
        (1 - PowerSeries.X) ^ (n - j) =
      polyHilbertSeries (⊥ : Ideal (MvPolynomial (Fin n) K)) * (1 - PowerSeries.X) ^ n := by
    intro j hj
    induction j with
    | zero =>
      have hemp : ({ X i | (i : Fin n) (_ : i.1 < 0) } : Set (MvPolynomial (Fin n) K)) = ∅ := by
        ext p; simp
      rw [hemp, Ideal.span_empty, Nat.sub_zero]
    | succ j ih =>
      have hjn : j < n := Nat.lt_of_succ_le hj; let ij : Fin n := ⟨j, hjn⟩
      set Ij : Ideal (MvPolynomial (Fin n) K) :=
        Ideal.span { X i | (i : Fin n) (_ : i.1 < j) }
      have hIj_hom : Ij.IsHomogeneous (homogeneousSubmodule (Fin n) K) := by
        apply Ideal.homogeneous_span
        rintro _ ⟨i, _, rfl⟩
        exact ⟨1, isHomogeneous_X K i⟩
      have hsup : Ideal.span { X i | (i : Fin n) (_ : i.1 < j + 1) } =
          Ij ⊔ Ideal.span { (X ij : MvPolynomial (Fin n) K) } := by
        rw [← Ideal.span_union]; congr 1; ext p
        simp only [Set.mem_union, Set.mem_singleton_iff]
        exact ⟨fun ⟨i, hi, hp⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).elim
          (fun hlt ↦ Or.inl ⟨i, hlt, hp⟩)
          (fun heq ↦ Or.inr (hp ▸ congrArg (X : Fin n → MvPolynomial (Fin n) K) (Fin.ext heq))),
          fun h ↦ h.elim (fun ⟨i, hi, hp⟩ ↦ ⟨i, Nat.lt_succ_of_lt hi, hp⟩)
            (fun hp ↦ ⟨ij, Nat.lt_succ_self j, hp.symm⟩)⟩
      have hreg_X : IsSMulRegular (MvPolynomial (Fin n) K ⧸ Ij)
          (X ij : MvPolynomial (Fin n) K) := by
        let killLow : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
          aeval fun i : Fin n ↦ if i.1 < j then 0 else X i
        have hker_le : Ij ≤ RingHom.ker killLow.toRingHom := by
          rw [Ideal.span_le]
          rintro _ ⟨i, hi, rfl⟩
          simp [killLow, hi]
        have hid_mod : ∀ f : MvPolynomial (Fin n) K, killLow f - f ∈ Ij := by
          intro f
          induction f using MvPolynomial.induction_on with
          | C a => simp [killLow]
          | add p q hp hq =>
            have : killLow (p + q) - (p + q) = (killLow p - p) + (killLow q - q) := by
              rw [map_add]; ring
            rw [this]
            exact Ij.add_mem hp hq
          | mul_X p i hp =>
            rw [map_mul]
            by_cases hij_lt : i.1 < j
            · have hki : killLow (X i) = 0 := by simp [killLow, hij_lt]
              rw [hki, mul_zero, zero_sub]
              exact Ij.neg_mem (Ij.mul_mem_left p (Ideal.subset_span ⟨i, hij_lt, rfl⟩))
            · have hki : killLow (X i) = X i := by simp [killLow, hij_lt]
              rw [hki, ← sub_mul]
              exact Ij.mul_mem_right (X i) hp
        intro a b hab
        obtain ⟨pa, rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨pb, rfl⟩ := Ideal.Quotient.mk_surjective b
        change Ideal.Quotient.mk Ij (X ij * pa) = Ideal.Quotient.mk Ij (X ij * pb) at hab
        have hmem : X ij * (pa - pb) ∈ Ij := by
          rw [mul_sub]
          exact Ideal.Quotient.eq.mp hab
        have hkill_zero : killLow (X ij * (pa - pb)) = 0 := hker_le hmem
        rw [map_mul] at hkill_zero
        have hxij : killLow (X ij) = X ij := by simp [killLow, ij]
        rw [hxij] at hkill_zero
        have hx_ne : (X ij : MvPolynomial (Fin n) K) ≠ 0 := X_ne_zero ij
        have hdiff_kill : killLow (pa - pb) = 0 := (mul_eq_zero.mp hkill_zero).resolve_left hx_ne
        apply Ideal.Quotient.eq.mpr
        have hmod := hid_mod (pa - pb)
        rw [hdiff_kill, zero_sub] at hmod
        simpa using Ij.neg_mem hmod
      rcases polyHilbertSeries_step_of_isHomogeneous hIj_hom (isHomogeneous_X K ij) with
        ⟨Δ, _, hΔ_iff, hstep⟩
      have hΔ0 : Δ = 0 := hΔ_iff.mpr hreg_X
      rw [hsup, hstep, hΔ0, add_zero, mul_right_comm, mul_comm (1 - PowerSeries.X ^ 1), pow_one]
      have hexp : (1 - PowerSeries.X) ^ (n - (j + 1)) * (1 - PowerSeries.X) =
          (1 - PowerSeries.X : PowerSeries ℤ) ^ (n - j) := by
        rw [← pow_succ]; congr 1; omega
      rw [hexp, mul_comm, ih (Nat.le_of_succ_le hj)]
  have htop := hind n le_rfl
  rw [Nat.sub_self, pow_zero, mul_one] at htop
  rw [← htop]
  set In : Ideal (MvPolynomial (Fin n) K) :=
    Ideal.span { X i | (i : Fin n) (_ : i.1 < n) }
  have hIn_eq : In = Ideal.span (Set.range (X : Fin n → MvPolynomial (Fin n) K)) := by
    dsimp only [In]; congr 1; ext p
    exact ⟨fun ⟨i, _, hp⟩ ↦ ⟨i, hp⟩, fun ⟨i, hp⟩ ↦ ⟨i, i.2, hp⟩⟩
  ext d
  rw [coeff_polyHilbertSeries]
  cases d with
  | zero =>
    simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_one]
    have h0 : polyHilbertFunction In 0 = 1 := by
      unfold polyHilbertFunction
      have hinj : Function.Injective
          (((Ideal.Quotient.mkₐ K In).toLinearMap).domRestrict
            (homogeneousSubmodule (Fin n) K 0)) := by
        rw [← LinearMap.ker_eq_bot]; ext ⟨p, hp0⟩
        simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, Ideal.Quotient.mkₐ_eq_mk,
          AlgHom.toLinearMap_apply, Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_bot,
          Subtype.ext_iff, ZeroMemClass.coe_zero]
        refine ⟨fun hpI ↦ ?_, fun hp ↦ by simp [hp]⟩
        have hp0' : p.IsHomogeneous 0 := hp0
        have hpC := totalDegree_eq_zero_iff_eq_C.mp
          ((totalDegree_zero_iff_isHomogeneous (Fin n)).mpr hp0')
        have hc0 : p.coeff 0 = 0 := by
          have hle : In ≤ RingHom.ker (constantCoeff : MvPolynomial (Fin n) K →+* K) := by
            rw [hIn_eq, Ideal.span_le]; rintro _ ⟨i, rfl⟩; simp
          exact hle hpI
        rw [hpC, hc0, map_zero]
      have hdim0 : Module.finrank K (homogeneousSubmodule (Fin n) K 0) = 1 := by
        rw [homogeneousSubmodule_zero]
        let e : K ≃ₗ[K] (1 : Submodule K (MvPolynomial (Fin n) K)) :=
          LinearEquiv.ofBijective
            ((Algebra.linearMap K (MvPolynomial (Fin n) K)).codRestrict 1 fun c ↦
              Submodule.algebraMap_mem c)
            ⟨fun a b hab ↦ C_injective (Fin n) K (congrArg Subtype.val hab),
             fun ⟨p, hp⟩ ↦ by rcases Submodule.mem_one.mp hp with ⟨c, rfl⟩; exact ⟨c, rfl⟩⟩
        rw [← e.finrank_eq, Module.finrank_self]
      have hmap_eq : ((homogeneousSubmodule (Fin n) K 0).map
          (Ideal.Quotient.mkₐ K In).toLinearMap) =
          LinearMap.range (((Ideal.Quotient.mkₐ K In).toLinearMap).domRestrict
            (homogeneousSubmodule (Fin n) K 0)) := by ext x; simp
      rw [hmap_eq, LinearMap.finrank_range_of_inj hinj, hdim0]
    rw [h0]; rfl
  | succ d =>
    have hsub : (homogeneousSubmodule (Fin n) K (d + 1) : Set (MvPolynomial (Fin n) K)) ⊆ In := by
      intro p hp
      rw [← homogeneousSubmodule_one_pow, pow_succ] at hp
      rw [homogeneousSubmodule_one_eq_span_X] at hp
      rw [hIn_eq]
      refine Submodule.mul_induction_on hp (fun a _ b hb ↦ ?_)
        (fun _ _ hx hy ↦ Ideal.add_mem _ hx hy)
      have hbI : b ∈ Ideal.span (Set.range (X : Fin n → MvPolynomial (Fin n) K)) :=
        Submodule.span_induction (fun _ hx ↦ Ideal.subset_span hx) (Ideal.zero_mem _)
          (fun _ _ _ _ ↦ Ideal.add_mem _)
          (fun c _ _ hx ↦ by simpa [Algebra.smul_def] using Ideal.mul_mem_left _ (C c) hx) hb
      exact Ideal.mul_mem_left _ a hbI
    have hzero : polyHilbertFunction In (d + 1) = 0 := by
      unfold polyHilbertFunction
      have hbot : (homogeneousSubmodule (Fin n) K (d + 1)).map
          (Ideal.Quotient.mkₐ K In).toLinearMap = ⊥ := by
        rw [eq_bot_iff]; rintro _ ⟨p, hp, rfl⟩
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (hsub hp)
      rw [hbot, finrank_bot]
    simp [hzero]

section RegularSequenceHilbert
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K]

private lemma nonneg_mul_geom_even {Δ : PowerSeries ℤ}
    (hΔ : ∀ d, 0 ≤ PowerSeries.coeff d Δ) :
    ∃ G : PowerSeries ℤ,
      G * (1 - PowerSeries.X ^ 2) = Δ ∧
      (∀ d, 0 ≤ PowerSeries.coeff d G) ∧
      (G = 0 ↔ Δ = 0) := by
  let g : ℕ → ℤ := fun d ↦
    ∑ k ∈ Finset.range (d / 2 + 1), PowerSeries.coeff (d - 2 * k) Δ
  refine ⟨PowerSeries.mk g, ?_, ?_, ?_⟩
  · ext d
    rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mk]
    by_cases hd : 2 ≤ d
    · obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
      rw [PowerSeries.coeff_mul_X_pow, PowerSeries.coeff_mk]
      have hdiv : (m + 2) / 2 = m / 2 + 1 := by omega
      have hsum : g (m + 2) = g m + PowerSeries.coeff (m + 2) Δ := by
        simp only [g, hdiv]
        rw [Finset.sum_range_succ' _ (m / 2 + 1)]
        simp only [mul_zero, tsub_zero]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hsub : m + 2 - 2 * (k + 1) = m - 2 * k := by omega
        rw [hsub]
      linarith
    · have hxk : PowerSeries.coeff d (PowerSeries.mk g * PowerSeries.X ^ 2) = 0 := by
        rw [mul_comm, PowerSeries.coeff_X_pow_mul']
        simp [hd]
      have hdiv : d / 2 = 0 := by omega
      simp [hxk, g, hdiv]
  · intro d
    rw [PowerSeries.coeff_mk]
    exact Finset.sum_nonneg fun k _ ↦ hΔ _
  · constructor
    · intro hG0
      ext d
      have hg0 : ∑ k ∈ Finset.range (d / 2 + 1), PowerSeries.coeff (d - 2 * k) Δ = 0 := by
        simpa [g] using congrArg (PowerSeries.coeff d) hG0
      have hall := (Finset.sum_eq_zero_iff_of_nonneg (N := ℤ) fun k _ ↦ hΔ (d - 2 * k)).mp hg0
      simpa using hall 0 (Finset.mem_range.mpr (by omega))
    · intro hΔ0; ext d; simp [g, hΔ0]

/-- A list of homogeneous quadratic polynomials in `K[x₁, ..., xₙ]` is a regular sequence if and
only if the Hilbert series of `K[x₁, ..., xₙ] / (f₁, ..., fₘ)` equals `(1 - t^2)^m / (1 - t)^n`. -/
theorem isRegular_iff_polyHilbertSeries_quad {n : ℕ}
    (rs : List (MvPolynomial (Fin n) K)) (hrs : ∀ p ∈ rs, p.IsHomogeneous 2) :
    IsRegular (MvPolynomial (Fin n) K) rs ↔
      polyHilbertSeries (Ideal.ofList rs) * (1 - PowerSeries.X) ^ n =
        (1 - PowerSeries.X ^ 2) ^ rs.length := by
  have hmem_max : ∀ p ∈ rs, p ∈ RingHom.ker (constantCoeff : MvPolynomial (Fin n) K →+* K) := by
    intro p hp; change p.coeff 0 = 0; exact (hrs p hp).coeff_eq_zero (by simp)
  have hind : ∀ (m : ℕ) (L : List (MvPolynomial (Fin n) K)),
      L.length = m → (∀ p ∈ L, p.IsHomogeneous 2) →
      ∀ (I : Ideal (MvPolynomial (Fin n) K)),
        I.IsHomogeneous (homogeneousSubmodule (Fin n) K) →
        ∃ E : PowerSeries ℤ,
          (∀ d, 0 ≤ PowerSeries.coeff d E) ∧
          (E = 0 ↔ IsWeaklyRegular (MvPolynomial (Fin n) K ⧸ I) L) ∧
          polyHilbertSeries (I ⊔ Ideal.ofList L) =
            (1 - PowerSeries.X ^ 2) ^ m * polyHilbertSeries I +
              E * (1 - PowerSeries.X ^ 2) ^ m := by
    intro m
    induction m with
    | zero =>
      intro L hlen _ I _
      have hnil : L = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil
      refine ⟨0, fun _ ↦ le_rfl, ?_, by simp [Ideal.ofList_nil]⟩
      simp
    | succ m ih =>
      intro L hlen hL I hI
      rcases L with _ | ⟨p, L'⟩
      · simp at hlen
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hp : p.IsHomogeneous 2 := hL p List.mem_cons_self
      have hL' : ∀ q ∈ L', q.IsHomogeneous 2 := fun q hq ↦ hL q (List.mem_cons_of_mem p hq)
      rcases polyHilbertSeries_step_of_isHomogeneous hI hp with ⟨Δ₁, hΔ₁_nn, hΔ₁_iff, hstep₁⟩
      rcases nonneg_mul_geom_even hΔ₁_nn with ⟨G₁, hG₁_mul, hG₁_nn, hG₁_zero⟩
      have hIp_hom : (I ⊔ Ideal.span {p}).IsHomogeneous (homogeneousSubmodule (Fin n) K) :=
        hI.sup (Ideal.homogeneous_span _ _ fun x hx ↦ by
          rw [Set.mem_singleton_iff.mp hx]
          exact ⟨2, hp⟩)
      rcases ih L' hlen hL' (I ⊔ Ideal.span {p}) hIp_hom with ⟨E', hE'_nn, hE'_iff, hstep'⟩
      rcases nonneg_mul_geom_even hE'_nn with ⟨G₂, hG₂_mul, hG₂_nn, hG₂_zero⟩
      let fQ : (MvPolynomial (Fin n) K ⧸ I) →ₗ[MvPolynomial (Fin n) K]
          MvPolynomial (Fin n) K ⧸ (I ⊔ Ideal.span {p}) :=
        Submodule.factor (le_sup_left : (I : Submodule (MvPolynomial (Fin n) K) _) ≤
          (I ⊔ Ideal.span {p} : Submodule (MvPolynomial (Fin n) K) _))
      have hfQ_surj : Function.Surjective fQ := fun z ↦ by
        obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective z
        exact ⟨Ideal.Quotient.mk I g, rfl⟩
      have hfQ_ker : p • (⊤ : Submodule (MvPolynomial (Fin n) K)
          (MvPolynomial (Fin n) K ⧸ I)) = LinearMap.ker fQ := by
        ext x; obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
        rw [Submodule.mem_smul_pointwise_iff_exists, LinearMap.mem_ker]
        change (∃ w ∈ (⊤ : Submodule _ _), p • w = Ideal.Quotient.mk I g) ↔
          Ideal.Quotient.mk (I ⊔ Ideal.span {p}) g = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        constructor
        · rintro ⟨w, _, hw⟩
          obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective w
          have hsub : p * q - g ∈ I := Ideal.Quotient.eq.mp hw
          have hg_eq : g = -(p * q - g) + p * q := by ring
          rw [hg_eq]
          exact Submodule.add_mem_sup (I.neg_mem hsub) (Ideal.mem_span_singleton.mpr ⟨q, rfl⟩)
        · intro hgIJ
          rcases Submodule.mem_sup.mp hgIJ with ⟨y, hyI, z, hzp, rfl⟩
          rcases Ideal.mem_span_singleton.mp hzp with ⟨q, rfl⟩
          refine ⟨Ideal.Quotient.mk I q, Submodule.mem_top, Ideal.Quotient.eq.mpr ?_⟩
          dsimp only
          have : p * q - (y + p * q) = -y := by ring
          rw [smul_eq_mul, this]; exact I.neg_mem hyI
      let eQ : QuotSMulTop p (MvPolynomial (Fin n) K ⧸ I) ≃ₗ[MvPolynomial (Fin n) K]
          MvPolynomial (Fin n) K ⧸ (I ⊔ Ideal.span {p}) :=
        (Submodule.quotEquivOfEq _ _ hfQ_ker).trans (fQ.quotKerEquivOfSurjective hfQ_surj)
      refine ⟨G₁ + G₂, fun d ↦ by rw [map_add]; exact add_nonneg (hG₁_nn d) (hG₂_nn d), ?_, ?_⟩
      · constructor
        · intro hsum0
          have hG₁0 : G₁ = 0 := by
            ext d
            have hc : PowerSeries.coeff d G₁ + PowerSeries.coeff d G₂ = 0 := by
              simpa only [map_add, map_zero] using congrArg (PowerSeries.coeff d) hsum0
            have h1 := hG₁_nn d; have h2 := hG₂_nn d
            simpa only [map_zero] using (by linarith : PowerSeries.coeff d G₁ = 0)
          have hG₂0 : G₂ = 0 := by rw [hG₁0, zero_add] at hsum0; exact hsum0
          have hreg1 : IsSMulRegular (MvPolynomial (Fin n) K ⧸ I) p :=
            hΔ₁_iff.mp (hG₁_zero.mp hG₁0)
          have hreg2_quot : IsWeaklyRegular (MvPolynomial (Fin n) K ⧸ (I ⊔ Ideal.span {p})) L' :=
            hE'_iff.mp (hG₂_zero.mp hG₂0)
          exact (isWeaklyRegular_cons_iff _ p L').mpr
            ⟨hreg1, (LinearEquiv.isWeaklyRegular_congr eQ L').mpr hreg2_quot⟩
        · intro hwr
          rcases (isWeaklyRegular_cons_iff _ p L').mp hwr with ⟨hreg1, hreg2⟩
          have hG₁0 : G₁ = 0 := hG₁_zero.mpr (hΔ₁_iff.mpr hreg1)
          have hG₂0 : G₂ = 0 :=
            hG₂_zero.mpr (hE'_iff.mpr ((LinearEquiv.isWeaklyRegular_congr eQ L').mp hreg2))
          rw [hG₁0, hG₂0, add_zero]
      · have hsup_assoc : (I ⊔ Ideal.span {p}) ⊔ Ideal.ofList L' =
            I ⊔ Ideal.ofList (p :: L') := by
          rw [Ideal.ofList_cons, sup_assoc]
        rw [← hsup_assoc, hstep', hstep₁, ← hG₁_mul, ← hG₂_mul, pow_succ]
        ring
  have hbot_hom : (⊥ : Ideal (MvPolynomial (Fin n) K)).IsHomogeneous
      (homogeneousSubmodule (Fin n) K) := by
    rw [← Ideal.span_empty]
    exact Ideal.homogeneous_span _ _ (by simp)
  rcases hind rs.length rs rfl hrs ⊥ hbot_hom with ⟨E, _, hE_iff, hform⟩
  rw [bot_sup_eq] at hform
  have hwr_eq_reg : IsWeaklyRegular (MvPolynomial (Fin n) K) rs ↔
      IsRegular (MvPolynomial (Fin n) K) rs := by
    refine ⟨fun hwr ↦ ⟨hwr, ?_⟩, fun hreg ↦ hreg.1⟩
    intro htop
    have hsmul : Ideal.ofList rs • (⊤ : Submodule (MvPolynomial (Fin n) K)
        (MvPolynomial (Fin n) K)) = Ideal.ofList rs := by simp
    rw [hsmul] at htop
    have hle : Ideal.ofList rs ≤ RingHom.ker (constantCoeff : MvPolynomial (Fin n) K →+* K) := by
      rw [ofList_eq_span_mem, Ideal.span_le]
      intro p hp
      exact hmem_max p hp
    have h1mem : (1 : MvPolynomial (Fin n) K) ∈
        RingHom.ker (constantCoeff : MvPolynomial (Fin n) K →+* K) :=
      hle (htop.symm ▸ Submodule.mem_top)
    rw [RingHom.mem_ker, map_one] at h1mem
    exact one_ne_zero h1mem
  have hwr_quot :
      IsWeaklyRegular (MvPolynomial (Fin n) K ⧸ (⊥ : Ideal (MvPolynomial (Fin n) K))) rs ↔
      IsWeaklyRegular (MvPolynomial (Fin n) K) rs :=
    LinearEquiv.isWeaklyRegular_congr (Submodule.quotEquivOfEqBot ⊥ rfl) rs
  rw [← hwr_eq_reg, ← hwr_quot, ← hE_iff]
  constructor
  · intro hE0
    rw [hform, hE0, zero_mul, add_zero, mul_assoc, polyHilbertSeries_bot_mul_one_sub_X_pow, mul_one]
  · intro heq
    have h1 : (1 - PowerSeries.X ^ 2) ^ rs.length +
          E * ((1 - PowerSeries.X ^ 2) ^ rs.length * (1 - PowerSeries.X) ^ n) =
        (1 - PowerSeries.X ^ 2) ^ rs.length := by
      calc (1 - PowerSeries.X ^ 2) ^ rs.length +
            E * ((1 - PowerSeries.X ^ 2) ^ rs.length * (1 - PowerSeries.X) ^ n)
        _ = (1 - PowerSeries.X ^ 2) ^ rs.length *
              (polyHilbertSeries (⊥ : Ideal (MvPolynomial (Fin n) K)) * (1 - PowerSeries.X) ^ n) +
            E * ((1 - PowerSeries.X ^ 2) ^ rs.length * (1 - PowerSeries.X) ^ n) := by
            rw [polyHilbertSeries_bot_mul_one_sub_X_pow, mul_one]
        _ = polyHilbertSeries (Ideal.ofList rs) * (1 - PowerSeries.X) ^ n := by
            rw [hform]; ring
        _ = (1 - PowerSeries.X ^ 2) ^ rs.length := heq
    have hprod0 : E * ((1 - PowerSeries.X ^ 2) ^ rs.length * (1 - PowerSeries.X) ^ n) = 0 :=
      add_left_cancel (h1.trans (add_zero _).symm)
    set U : PowerSeries ℤ := (1 - PowerSeries.X ^ 2) ^ rs.length * (1 - PowerSeries.X) ^ n
    have hU0 : PowerSeries.constantCoeff U = 1 := by simp [U]
    ext d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      have hc := congrArg (PowerSeries.coeff d) hprod0
      rw [PowerSeries.coeff_mul, map_zero, Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j ↦
        PowerSeries.coeff i E * PowerSeries.coeff j U, Finset.sum_range_succ, Nat.sub_self,
        PowerSeries.coeff_zero_eq_constantCoeff, hU0, mul_one] at hc
      have hrest : ∑ i ∈ Finset.range d,
          PowerSeries.coeff i E * PowerSeries.coeff (d - i) U = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hi0 : PowerSeries.coeff i E = 0 := by simpa using ih i (Finset.mem_range.mp hi)
          rw [hi0, zero_mul]
      rw [hrest, zero_add] at hc
      simpa using hc

private lemma height_ker_constantCoeff (n : ℕ) :
    (RingHom.ker (constantCoeff : MvPolynomial (Fin n) K →+* K)).height = n := by
  induction n with
  | zero =>
    have hbot : RingHom.ker (constantCoeff : MvPolynomial (Fin 0) K →+* K) = ⊥ := by
      ext p; simp only [RingHom.mem_ker, Ideal.mem_bot]
      refine ⟨fun hp ↦ ?_, fun hp ↦ by simp [hp]⟩
      rw [eq_C_of_isEmpty p] at hp ⊢; simp only [constantCoeff_C] at hp; simp [hp]
    rw [hbot, Ideal.height_bot, Nat.cast_zero]
  | succ n ih =>
    let e : MvPolynomial (Fin (n + 1)) K ≃+* Polynomial (MvPolynomial (Fin n) K) :=
      (MvPolynomial.finSuccEquiv K n).toRingEquiv
    set M₁ := RingHom.ker (constantCoeff : MvPolynomial (Fin (n + 1)) K →+* K)
    set M₀ := RingHom.ker (constantCoeff : MvPolynomial (Fin n) K →+* K)
    have hM₁_max : M₁.IsMaximal := RingHom.ker_isMaximal_of_surjective _ fun c ↦ ⟨C c, by simp⟩
    have hM₀_max : M₀.IsMaximal := RingHom.ker_isMaximal_of_surjective _ fun c ↦ ⟨C c, by simp⟩
    let P := M₁.map e; have : P.IsMaximal := Ideal.map_isMaximal_of_equiv e
    have hover : P.LiesOver M₀ := by
      refine ⟨hM₀_max.eq_of_le Ideal.IsPrime.ne_top' fun q hq ↦ ?_⟩
      rw [Ideal.under_def, Ideal.mem_comap, Polynomial.algebraMap_eq,
        Ideal.mem_map_iff_of_surjective _ e.surjective]
      have heC : (MvPolynomial.finSuccEquiv K n).toAlgHom.comp (MvPolynomial.rename Fin.succ) =
          Polynomial.CAlgHom := by
        apply MvPolynomial.algHom_ext; intro i; simp [MvPolynomial.finSuccEquiv_X_succ]
      refine ⟨MvPolynomial.rename Fin.succ q, ?_, ?_⟩
      · change constantCoeff (MvPolynomial.rename Fin.succ q) = 0
        rw [constantCoeff_rename]; exact hq
      · exact AlgHom.congr_fun heC q
    have hh := Polynomial.height_eq_height_add_one M₀ P
    rw [RingEquiv.height_map e M₁, ih] at hh
    exact hh

private lemma krullDim_quotient_of_isRegular_in_prime_len :
    ∀ (m : ℕ) {R : Type*} [CommRing R] [IsNoetherianRing R] {d : ℕ}
      (_hdim : ringKrullDim R = (d : WithBot ℕ∞))
      {P : Ideal R} [P.IsPrime] (_hP : (P.height : WithBot ℕ∞) = (d : WithBot ℕ∞))
      (rs : List R), rs.length = m → IsRegular R rs → (∀ r ∈ rs, r ∈ P) →
      rs.length ≤ d ∧
        ringKrullDim (R ⧸ Ideal.ofList rs) = ((d - rs.length : ℕ) : WithBot ℕ∞) := by
  intro m
  induction m with
  | zero =>
    intro R _ _ d hdim P _ _ rs hlen _ _
    have hnil : rs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    refine ⟨Nat.zero_le d, ?_⟩
    simp only [List.length_nil, Nat.sub_zero]
    rw [Ideal.ofList_nil, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot R), hdim]
  | succ m ih =>
    intro R _ _ d hdim P _ hP rs hlen hreg hmem
    rcases rs with _ | ⟨r, rs'⟩
    · simp at hlen
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have hr_reg : IsSMulRegular R r ∧ IsRegular (QuotSMulTop r R)
        (rs'.map (Ideal.Quotient.mk (Ideal.span {r}))) :=
      (isRegular_cons_iff' R r rs').mp hreg
    have hr_nzd : r ∈ R⁰ := mem_nonZeroDivisors_iff.mpr
      ⟨fun x hx ↦ hr_reg.1 (by simpa using hx),
       fun x hx ↦ hr_reg.1 (by simpa [mul_comm] using hx)⟩
    have hrP : r ∈ P := hmem r List.mem_cons_self
    have : IsNoetherianRing (R ⧸ Ideal.span {r}) := Ideal.Quotient.isNoetherianRing _
    have hstep_dim : ringKrullDim (R ⧸ Ideal.span {r}) + 1 = (d : WithBot ℕ∞) := by
      rw [← hdim]
      exact Module.ringKrullDim_quotient_add_one_of_mem_nonZeroDivisors
        hr_nzd (hP.trans hdim.symm) hrP
    have hd_pos : 1 ≤ d := by
      by_contra hd0
      have hd_eq0 : d = 0 := by omega
      subst hd_eq0
      have hnt : Nontrivial (R ⧸ Ideal.span {r}) := by
        rw [Ideal.Quotient.nontrivial_iff]; intro htop
        have h1P : (1 : R) ∈ P :=
          (htop ▸ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hrP)) Submodule.mem_top
        exact Ideal.IsPrime.ne_top' (Ideal.eq_top_of_isUnit_mem P h1P isUnit_one)
      have hnn : (0 : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ Ideal.span {r}) :=
        ringKrullDim_nonneg_of_nontrivial
      have : (1 : WithBot ℕ∞) ≤ ((0 : ℕ) : WithBot ℕ∞) := by
        calc (1 : WithBot ℕ∞) = 0 + 1 := by simp
          _ ≤ ringKrullDim (R ⧸ Ideal.span {r}) + 1 := by gcongr
          _ = ((0 : ℕ) : WithBot ℕ∞) := hstep_dim
      norm_cast at this
    have hdim' : ringKrullDim (R ⧸ Ideal.span {r}) = ((d - 1 : ℕ) : WithBot ℕ∞) := by
      generalize hkd : ringKrullDim (R ⧸ Ideal.span {r}) = x at hstep_dim
      induction x using WithBot.recBotCoe with
      | bot => simp at hstep_dim
      | coe k =>
        induction k using ENat.recTopCoe with
        | top =>
          change ((⊤ : ℕ∞) : WithBot ℕ∞) + 1 = (d : WithBot ℕ∞) at hstep_dim
          rw [← WithBot.coe_one, ← WithBot.coe_add, top_add] at hstep_dim
          exact absurd (WithBot.coe_inj.mp hstep_dim) (ENat.top_ne_natCast d)
        | coe u =>
          change ((u : ℕ) : WithBot ℕ∞) + ((1 : ℕ) : WithBot ℕ∞) = (d : WithBot ℕ∞) at hstep_dim
          norm_cast at hstep_dim; congr 2; omega
    let P' : Ideal (R ⧸ Ideal.span {r}) := P.map (Ideal.Quotient.mk (Ideal.span {r}))
    have : P'.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by simpa [Ideal.mk_ker, Ideal.span_singleton_le_iff_mem] using hrP)
    have hP'_le : (P'.height : WithBot ℕ∞) ≤ ((d - 1 : ℕ) : WithBot ℕ∞) := by
      rw [← hdim']; exact Ideal.height_le_ringKrullDim_of_ne_top Ideal.IsPrime.ne_top'
    have hP'_ge : (d : ℕ∞) ≤ P'.height + 1 := by
      rw [← WithBot.coe_inj.mp hP]; exact Ideal.height_le_height_add_one_of_mem hrP
    have hP' : (P'.height : WithBot ℕ∞) = ((d - 1 : ℕ) : WithBot ℕ∞) := by
      apply le_antisymm hP'_le
      generalize hph : P'.height = k at hP'_ge
      induction k using ENat.recTopCoe with
      | top => exact le_top
      | coe u =>
        change ((d : ℕ) : ℕ∞) ≤ ((u + 1 : ℕ) : ℕ∞) at hP'_ge
        have hdu : d ≤ u + 1 := Nat.cast_le.mp hP'_ge
        exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr (by omega))
    have hspan_eq : Ideal.span {r} = r • (⊤ : Ideal R) := by
      simp [← Submodule.ideal_span_singleton_smul]
    let eR : QuotSMulTop r R ≃ₗ[R ⧸ Ideal.span {r}] (R ⧸ Ideal.span {r}) :=
      { (Ideal.quotientEquivAlgOfEq R hspan_eq).symm.toRingEquiv with
        map_smul' := fun c x ↦ by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
          obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ x
          rfl }
    have hreg' : IsRegular (R ⧸ Ideal.span {r}) (rs'.map (Ideal.Quotient.mk (Ideal.span {r}))) :=
      (LinearEquiv.isRegular_congr eR _).mp hr_reg.2
    have hmem' : ∀ q ∈ rs'.map (Ideal.Quotient.mk (Ideal.span {r})), q ∈ P' := by
      intro q hq; rcases List.mem_map.mp hq with ⟨s, hs, rfl⟩
      exact Ideal.mem_map_of_mem _ (hmem s (List.mem_cons_of_mem r hs))
    rcases ih hdim' hP' (rs'.map (Ideal.Quotient.mk (Ideal.span {r})))
        (by simp [hlen]) hreg' hmem' with ⟨hlen', hkrull'⟩
    simp only [List.length_map, List.length_cons] at hlen' hkrull' ⊢
    refine ⟨by omega, ?_⟩
    have hmap_ofList : Ideal.ofList (rs'.map (Ideal.Quotient.mk (Ideal.span {r}))) =
        (Ideal.ofList rs').map (Ideal.Quotient.mk (Ideal.span {r})) := by
      rw [← Ideal.Quotient.algebraMap_eq, ← Ideal.map_ofList]
    let eqv1 := Ideal.quotientEquivAlgOfEq (R ⧸ Ideal.span {r}) hmap_ofList
    let eqv2 := DoubleQuot.quotQuotEquivQuotSup (Ideal.span {r}) (Ideal.ofList rs')
    have hcons : Ideal.span {r} ⊔ Ideal.ofList rs' = Ideal.ofList (r :: rs') :=
      (Ideal.ofList_cons r rs').symm
    let eqv3 := Ideal.quotientEquivAlgOfEq R hcons
    rw [← ringKrullDim_eq_of_ringEquiv eqv3.toRingEquiv,
        ← ringKrullDim_eq_of_ringEquiv eqv2,
        ← ringKrullDim_eq_of_ringEquiv eqv1.toRingEquiv, hkrull']
    have hsub_eq : d - 1 - rs'.length = d - (rs'.length + 1) := by omega
    rw [hsub_eq]

/-- Every homogeneous regular sequence `rs` of positive-degree polynomials in `K[x₁, ..., xₙ]` has
`rs.length ≤ n` and quotient Krull dimension `n - rs.length`. -/
theorem krullDim_quotient_of_isRegular_homog_pos {n : ℕ}
    (rs : List (MvPolynomial (Fin n) K))
    (hrs : ∀ p ∈ rs, ∃ k ≥ 1, p.IsHomogeneous k)
    (hreg : IsRegular (MvPolynomial (Fin n) K) rs) :
    rs.length ≤ n ∧
      ringKrullDim (MvPolynomial (Fin n) K ⧸ Ideal.ofList rs) =
        ((n - rs.length : ℕ) : WithBot ℕ∞) := by
  set M := RingHom.ker (constantCoeff : MvPolynomial (Fin n) K →+* K)
  have : M.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun c ↦ ⟨C c, by simp⟩
  have hdim : ringKrullDim (MvPolynomial (Fin n) K) = (n : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hM : (M.height : WithBot ℕ∞) = (n : WithBot ℕ∞) := by
    rw [height_ker_constantCoeff]
    rfl
  have hmem : ∀ p ∈ rs, p ∈ M := by
    intro p hp
    rcases hrs p hp with ⟨k, hk, hpk⟩
    change p.coeff 0 = 0
    exact hpk.coeff_eq_zero (by simp; omega)
  exact krullDim_quotient_of_isRegular_in_prime_len rs.length hdim hM rs rfl hreg hmem

/-- Sharp repaired form of Proposition 2.2 (`\label{prop:regSeq}`, `main.tex:409-419`): for any
homogeneous regular sequence `rs` of quadratic polynomials over `𝔽₂` in `n` variables, both the
Krull-dimension formula `dim(R / (rs)) = n - m` and the Hilbert-series identity
`HS_{R/(rs)}(t) = (1 - t^2)^m / (1 - t)^n` hold (and are hence equivalent). -/
theorem prop_regSeq_repaired {n : ℕ}
    (rs : List (MvPolynomial (Fin n) (ZMod 2)))
    (hrs : ∀ p ∈ rs, p.IsHomogeneous 2)
    (hreg : IsRegular (MvPolynomial (Fin n) (ZMod 2)) rs) :
    rs.length ≤ n ∧
      ringKrullDim (MvPolynomial (Fin n) (ZMod 2) ⧸ Ideal.ofList rs) =
        ((n - rs.length : ℕ) : WithBot ℕ∞) ∧
      polyHilbertSeries (Ideal.ofList rs) * (1 - PowerSeries.X) ^ n =
        (1 - PowerSeries.X ^ 2) ^ rs.length := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases krullDim_quotient_of_isRegular_homog_pos rs
      (fun p hp ↦ ⟨2, by decide, hrs p hp⟩) hreg with ⟨hlen, hkrull⟩
  exact ⟨hlen, hkrull, (isRegular_iff_polyHilbertSeries_quad rs hrs).mp hreg⟩

/-- Public standing-hypothesis non-vacuity witness for Proposition 2.2: for every `m ≤ n`,
`[X 0 ^ 2, ..., X (m - 1) ^ 2]` is a homogeneous regular sequence of `m` quadratic polynomials over
`𝔽₂`. -/
theorem prop_regSeq_standing_nonvacuous {n m : ℕ} (hm : m ≤ n) :
    ∃ rs : List (MvPolynomial (Fin n) (ZMod 2)),
      rs.length = m ∧
      (∀ p ∈ rs, p.IsHomogeneous 2) ∧
      IsRegular (MvPolynomial (Fin n) (ZMod 2)) rs := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hrs_hom : ∀ p ∈ (List.finRange m).map
      (fun i ↦ (X (Fin.castLE hm i) : MvPolynomial (Fin n) (ZMod 2)) ^ 2),
      p.IsHomogeneous 2 := by
    intro p hp; rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
    exact isHomogeneous_X_pow (R := ZMod 2) (Fin.castLE hm i) 2
  refine ⟨(List.finRange m).map fun i ↦
      (X (Fin.castLE hm i) : MvPolynomial (Fin n) (ZMod 2)) ^ 2,
    by simp, hrs_hom, ?_⟩
  rw [isRegular_iff_polyHilbertSeries_quad _ hrs_hom]
  simp only [List.length_map, List.length_finRange]
  clear hrs_hom
  induction m with
  | zero =>
    simpa [Ideal.ofList_nil] using polyHilbertSeries_bot_mul_one_sub_X_pow (ZMod 2) n
  | succ m ih =>
    have hm_lt : m < n := Nat.lt_of_succ_le hm
    have hm_le : m ≤ n := Nat.le_of_lt hm_lt
    let im : Fin n := ⟨m, hm_lt⟩
    set Lm : List (MvPolynomial (Fin n) (ZMod 2)) :=
      (List.finRange m).map fun i ↦ (X (Fin.castLE hm_le i) : MvPolynomial (Fin n) (ZMod 2)) ^ 2
    set Lm1 : List (MvPolynomial (Fin n) (ZMod 2)) :=
      (List.finRange (m + 1)).map fun i ↦
        (X (Fin.castLE hm i) : MvPolynomial (Fin n) (ZMod 2)) ^ 2
    have hspan_eq : Ideal.ofList Lm1 = Ideal.ofList Lm ⊔ Ideal.span { (X im) ^ 2 } := by
      have hlist : Lm1 = Lm ++ [(X im) ^ 2] := by
        dsimp only [Lm1, Lm]
        rw [List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton]; rfl
      rw [hlist]
      have hsnoc : ∀ (L : List (MvPolynomial (Fin n) (ZMod 2)))
          (a : MvPolynomial (Fin n) (ZMod 2)),
          Ideal.ofList (L ++ [a]) = Ideal.ofList L ⊔ Ideal.span {a} := by
        intro L a
        induction L with
        | nil => simp [Ideal.ofList_cons, Ideal.ofList_nil]
        | cons b L' ihl => simp only [List.cons_append, Ideal.ofList_cons, ihl, sup_assoc]
      exact hsnoc Lm (X im ^ 2)
    have hILm_hom : (Ideal.ofList Lm).IsHomogeneous (homogeneousSubmodule (Fin n) (ZMod 2)) := by
      rw [ofList_eq_span_mem]; apply Ideal.homogeneous_span
      rintro p hp; rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
      exact ⟨2, isHomogeneous_X_pow (R := ZMod 2) _ 2⟩
    have hreg_sq : IsSMulRegular (MvPolynomial (Fin n) (ZMod 2) ⧸ Ideal.ofList Lm)
        (X im ^ 2 : MvPolynomial (Fin n) (ZMod 2)) := by
      have hvan : ∀ f ∈ Ideal.ofList Lm, ∀ s : Fin n →₀ ℕ,
          (∀ i : Fin n, i.1 < m → s i < 2) → f.coeff s = 0 := by
        intro f hf; rw [ofList_eq_span_mem] at hf
        induction hf using Submodule.span_induction with
        | mem x hx =>
          rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
          intro s hs; rw [X_pow_eq_monomial, coeff_monomial]
          split_ifs with heq
          · subst heq; exact absurd (hs (Fin.castLE hm_le i) i.2) (by simp)
          · rfl
        | zero => intro _ _; simp
        | add _ _ _ _ ihx ihy => intro s hs; simp [ihx s hs, ihy s hs]
        | smul a x _ ihx =>
          intro s hs; change (a * x).coeff s = 0; rw [coeff_mul]
          refine Finset.sum_eq_zero fun uv huv ↦ ?_
          have huv2 : ∀ i : Fin n, i.1 < m → uv.2 i < 2 := fun i hi ↦ by
            have hsum := congrArg (· i) (Finset.mem_antidiagonal.mp huv)
            simp only [Finsupp.add_apply] at hsum; exact lt_of_le_of_lt (by omega) (hs i hi)
          rw [ihx uv.2 huv2, mul_zero]
      intro a b hab
      obtain ⟨pa, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨pb, rfl⟩ := Ideal.Quotient.mk_surjective b
      change Ideal.Quotient.mk (Ideal.ofList Lm) (X im ^ 2 * pa) =
        Ideal.Quotient.mk (Ideal.ofList Lm) (X im ^ 2 * pb) at hab
      have hmem_ab : X im ^ 2 * (pa - pb) ∈ Ideal.ofList Lm := by
        rw [mul_sub]; exact Ideal.Quotient.eq.mp hab
      apply Ideal.Quotient.eq.mpr; rw [(pa - pb).as_sum]
      refine Ideal.sum_mem _ fun s hs ↦ ?_
      have hnot : ¬ ∀ i : Fin n, i.1 < m → s i < 2 := fun hcond ↦ by
        have hcond' : ∀ i : Fin n, i.1 < m →
            (s + Finsupp.single im 2 : Fin n →₀ ℕ) i < 2 := fun i hi ↦ by
          have hne : i ≠ im := fun h ↦ Nat.ne_of_lt hi (congrArg Fin.val h)
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne, add_zero]; exact hcond i hi
        have hc := hvan _ hmem_ab (s + Finsupp.single im 2) hcond'
        rw [mul_comm, X_pow_eq_monomial, coeff_mul_monomial, mul_one] at hc
        exact (mem_support_iff.mp hs) hc
      push Not at hnot; rcases hnot with ⟨i, him, hsi⟩
      let ii : Fin m := ⟨i.1, him⟩
      have hcast : Fin.castLE hm_le ii = i := Fin.ext rfl
      have hsplit : s = (s - Finsupp.single i 2) + Finsupp.single i 2 := by
        ext k; simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
        by_cases hki : i = k
        · subst k; simp; omega
        · simp [hki]
      have hmul : monomial s ((pa - pb).coeff s) =
          monomial (s - Finsupp.single i 2) ((pa - pb).coeff s) * (X i) ^ 2 := by
        rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, ← hsplit]
      rw [hmul, ← hcast, ofList_eq_span_mem]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp [Lm]))
    rcases polyHilbertSeries_step_of_isHomogeneous hILm_hom
        (isHomogeneous_X_pow (R := ZMod 2) im 2) with ⟨Δ, _, hΔ_iff, hstep⟩
    have hΔ0 : Δ = 0 := hΔ_iff.mpr hreg_sq
    rw [hspan_eq, hstep, hΔ0, add_zero, mul_assoc, ih hm_le,
      ← pow_succ' (1 - PowerSeries.X ^ 2) m]

/-- Standard-Lean-axioms disproof of the literal untruncated formula in Proposition 2.2
(`main.tex:409-419`): for every `n ≥ 1` and `1 ≤ rs.length`, every homogeneous regular sequence
`rs` of quadratic polynomials over `𝔽₂` satisfies `dim(R / (rs)) = n - m`, yet its Hilbert series
never satisfies `HS_{R/(rs)}(t) * (1 + t^2)^m = (1 + t)^n`. -/
theorem prop_regSeq_literal_disproof {n : ℕ}
    (rs : List (MvPolynomial (Fin n) (ZMod 2)))
    (hm : 1 ≤ rs.length)
    (hrs : ∀ p ∈ rs, p.IsHomogeneous 2)
    (hreg : IsRegular (MvPolynomial (Fin n) (ZMod 2)) rs) :
    ringKrullDim (MvPolynomial (Fin n) (ZMod 2) ⧸ Ideal.ofList rs) =
        ((n - rs.length : ℕ) : WithBot ℕ∞) ∧
      polyHilbertSeries (Ideal.ofList rs) * (1 + PowerSeries.X ^ 2) ^ rs.length ≠
        (1 + PowerSeries.X) ^ n := by
  refine ⟨(prop_regSeq_repaired rs hrs hreg).2.1, ?_⟩
  exact no_nonneg_powerSeries_mul_one_add_X_sq_pow hm fun d ↦ by
    rw [coeff_polyHilbertSeries]
    exact Nat.cast_nonneg _

end RegularSequenceHilbert

/-! ### Cryptographic semiregularity over `S₂` (`Definition 2.3`, `main.tex:421-426`) -/

section CryptographicSemiregularity

/-- Symmetric-power binomial `binom(m + k - 1, k)` with `symBinom 0 0 = 1` and
`symBinom 0 (k + 1) = 0`. -/
def symBinom (m k : ℕ) : ℕ :=
  match k with
  | 0 => 1
  | k + 1 => (m + k).choose (k + 1)

lemma symBinom_eq_ite (m k : ℕ) :
    symBinom m k = if k = 0 then 1 else (m + (k - 1)).choose k := by
  cases k <;> rfl

@[simp]
lemma symBinom_zero_right (m : ℕ) : symBinom m 0 = 1 := by rfl

@[simp]
lemma symBinom_zero_left (k : ℕ) : symBinom 0 (k + 1) = 0 := by simp [symBinom]

lemma symBinom_succ_left (m k : ℕ) : symBinom (m + 1) k = (m + k).choose k := by
  cases k with
  | zero => simp [symBinom]
  | succ k => simp [symBinom, Nat.add_right_comm m 1 k, Nat.add_assoc]

/-- The `d`-th power-series coefficient of `(1 + t)^n / (1 + t^2)^m`. -/
def booleanSemiregularCoeff (n m d : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (d / 2 + 1),
    (-1 : ℤ) ^ k * (symBinom m k : ℤ) * (n.choose (d - 2 * k) : ℤ)

lemma booleanSemiregularCoeff_def (n m d : ℕ) :
    booleanSemiregularCoeff n m d =
      ∑ k ∈ Finset.range (d / 2 + 1),
        (-1 : ℤ) ^ k * (symBinom m k : ℤ) * (n.choose (d - 2 * k) : ℤ) := by rfl

/-- The formal power series `(1 + t)^n / (1 + t^2)^m` in `ℤ⟦X⟧`. -/
def booleanSemiregularSeries (n m : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk (booleanSemiregularCoeff n m)

/-- Algebraic verification `booleanSemiregularSeries n m * (1 + X^2)^m = (1 + X)^n`. -/
theorem booleanSemiregularSeries_mul_denom (n m : ℕ) :
    booleanSemiregularSeries n m * (1 + PowerSeries.X ^ 2) ^ m =
      (1 + PowerSeries.X) ^ n := by
  induction m with
  | zero =>
    ext d
    simp only [pow_zero, mul_one, booleanSemiregularSeries, PowerSeries.coeff_mk,
      booleanSemiregularCoeff, coeff_one_add_X_pow]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := Nat.exists_eq_succ_of_ne_zero hk0
      simp
    · intro habs; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) habs
  | succ m ih =>
    have hstep : booleanSemiregularSeries n (m + 1) * (1 + PowerSeries.X ^ 2) =
        booleanSemiregularSeries n m := by
      ext d
      rw [coeff_mul_one_add_X_sq]
      simp only [booleanSemiregularSeries, PowerSeries.coeff_mk, booleanSemiregularCoeff]
      by_cases hd : 2 ≤ d
      · simp only [hd, ↓reduceIte]
        obtain ⟨r, rfl⟩ : ∃ r, d = r + 2 := ⟨d - 2, by omega⟩
        have hdiv : (r + 2) / 2 = r / 2 + 1 := by omega
        rw [hdiv, add_tsub_cancel_right, Finset.sum_range_succ']
        simp only [pow_zero, symBinom_zero_right, Nat.cast_one, one_mul, mul_zero, tsub_zero]
        have hcomb : ∀ k ∈ Finset.range (r / 2 + 1),
            (-1 : ℤ) ^ (k + 1) * (symBinom (m + 1) (k + 1) : ℤ) *
                (n.choose (r + 2 - 2 * (k + 1)) : ℤ) +
              (-1 : ℤ) ^ k * (symBinom (m + 1) k : ℤ) * (n.choose (r - 2 * k) : ℤ) =
            (-1 : ℤ) ^ (k + 1) * (symBinom m (k + 1) : ℤ) * (n.choose (r - 2 * k) : ℤ) := by
          intro k _
          have hsub : r + 2 - 2 * (k + 1) = r - 2 * k := by omega
          rw [hsub]
          have hsym : symBinom (m + 1) (k + 1) = symBinom m (k + 1) + symBinom (m + 1) k := by
            rw [symBinom_succ_left, symBinom_succ_left]
            change (m + (k + 1)).choose (k + 1) = (m + k).choose (k + 1) + (m + k).choose k
            have hch : (m + k + 1).choose (k + 1) = (m + k).choose k + (m + k).choose (k + 1) :=
              Nat.choose_succ_succ (m + k) k
            rw [show m + (k + 1) = m + k + 1 by omega, hch, add_comm]
          rw [hsym, Nat.cast_add, pow_succ]
          ring
        rw [add_right_comm, ← Finset.sum_add_distrib, Finset.sum_congr rfl hcomb]
        rw [Finset.sum_range_succ' _ (r / 2 + 1)]
        simp only [pow_zero, symBinom_zero_right, Nat.cast_one, one_mul, mul_zero, tsub_zero]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hsub : r + 2 - 2 * (k + 1) = r - 2 * k := by omega
        rw [hsub]
      · simp only [hd, ↓reduceIte, add_zero]
        have hdiv : d / 2 = 0 := by omega
        simp [hdiv]
    rw [pow_succ', ← mul_assoc, hstep, ih]

/-- Theoretical degree of regularity `d_reg` predicted by `(1 + t)^n / (1 + t^2)^m`: the least
degree `d` at which `booleanSemiregularCoeff n m d ≤ 0`. -/
def semiregularRegDegree (n m : ℕ) : ℕ :=
  sInf { d : ℕ | booleanSemiregularCoeff n m d ≤ 0 }

lemma semiregularRegDegree_def (n m : ℕ) :
    semiregularRegDegree n m = sInf { d : ℕ | booleanSemiregularCoeff n m d ≤ 0 } := by rfl

/-- For every `n, m ∈ ℕ`, `{ d | booleanSemiregularCoeff n m d ≤ 0 }` is nonempty. -/
theorem semiregularRegDegree_nonempty (n m : ℕ) :
    { d : ℕ | booleanSemiregularCoeff n m d ≤ 0 }.Nonempty := by
  by_cases hm : m = 0
  · subst hm
    refine ⟨n + 1, show booleanSemiregularCoeff n 0 (n + 1) ≤ 0 from le_of_eq ?_⟩
    have hc := congrArg (PowerSeries.coeff (n + 1)) (booleanSemiregularSeries_mul_denom n 0)
    simpa only [pow_zero, mul_one, booleanSemiregularSeries, PowerSeries.coeff_mk,
      coeff_one_add_X_pow, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero] using hc
  · by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hnn : ∀ d, 0 ≤ PowerSeries.coeff d (booleanSemiregularSeries n m) := fun d ↦ by
      simp only [booleanSemiregularSeries, PowerSeries.coeff_mk]
      by_contra hlt
      have hmem : d ∈ { k : ℕ | booleanSemiregularCoeff n m k ≤ 0 } := by simp; omega
      rw [hemp] at hmem; exact hmem
    exact no_nonneg_powerSeries_mul_one_add_X_sq_pow (Nat.pos_of_ne_zero hm) hnn
      (booleanSemiregularSeries_mul_denom n m)

/-- The truncated Hilbert series `[(1 + t)^n / (1 + t^2)^m]_+` retaining coefficients strictly
below `semiregularRegDegree n m`. -/
def truncatedSemiregularSeries (n m : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun d ↦
    if d < semiregularRegDegree n m then booleanSemiregularCoeff n m d else 0

@[simp]
lemma coeff_truncatedSemiregularSeries (n m d : ℕ) :
    PowerSeries.coeff d (truncatedSemiregularSeries n m) =
      if d < semiregularRegDegree n m then booleanSemiregularCoeff n m d else 0 :=
  PowerSeries.coeff_mk d _

/-- A sequence of homogeneous quadratic polynomials `f₁, ..., fₘ ∈ (S₂)₂` is cryptographic
semiregular if `HS_{S₂/(f₁, ..., fₘ)}(t) = [(1 + t)^n / (1 + t^2)^m]_+` (`main.tex:421-426`). -/
def IsCryptographicSemiregular {n m : ℕ}
    (f : Fin m → GradedFieldQuotient (ZMod 2) 2 n) : Prop :=
  (∀ i, f i ∈ gradedComponent (ZMod 2) 2 n 2) ∧
    gradedHilbertSeries (Ideal.span (Set.range f)) = truncatedSemiregularSeries n m

/-- If `f` is cryptographic semiregular, its `degreeOfRegularity` equals
`semiregularRegDegree n m`. -/
theorem degreeOfRegularity_eq_of_isCryptographicSemiregular {n m : ℕ}
    {f : Fin m → GradedFieldQuotient (ZMod 2) 2 n} (hf : IsCryptographicSemiregular f) :
    degreeOfRegularity (Ideal.span (Set.range f)) = semiregularRegDegree n m := by
  unfold degreeOfRegularity
  have hD_vanish : gradedHilbertFunction (Ideal.span (Set.range f)) (semiregularRegDegree n m) =
      0 := by
    have hc := congrArg (PowerSeries.coeff (semiregularRegDegree n m)) hf.2
    simp only [coeff_gradedHilbertSeries, truncatedSemiregularSeries, PowerSeries.coeff_mk,
      lt_irrefl, ↓reduceIte, Nat.cast_eq_zero] at hc
    exact hc
  apply le_antisymm (Nat.sInf_le hD_vanish)
  apply le_csInf ⟨semiregularRegDegree n m, hD_vanish⟩
  intro d hd0
  by_contra hlt
  have hd_lt : d < semiregularRegDegree n m := Nat.lt_of_not_ge hlt
  have hd0' : gradedHilbertFunction (Ideal.span (Set.range f)) d = 0 := hd0
  have hc := congrArg (PowerSeries.coeff d) hf.2
  simp only [coeff_gradedHilbertSeries, truncatedSemiregularSeries, PowerSeries.coeff_mk,
    hd0', Nat.cast_zero, hd_lt, ↓reduceIte] at hc
  have hmem : d ∈ { k : ℕ | booleanSemiregularCoeff n m k ≤ 0 } := le_of_eq hc.symm
  exact not_le_of_gt hd_lt (Nat.sInf_le hmem)

end CryptographicSemiregularity

end Papers.arxiv_2405_08375

end
