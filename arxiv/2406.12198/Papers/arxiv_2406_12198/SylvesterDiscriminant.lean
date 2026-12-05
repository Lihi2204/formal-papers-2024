module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Maurice Rojas, "On the BCSS Proof of the
   Fundamental Theorem of Algebra", arXiv:2406.12198, https://arxiv.org/abs/2406.12198. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Sylvester Matrix, Resultant, and Discriminant Preliminaries

This module formalizes the algebraic preliminaries from Section 1 and the Appendix of
J. Maurice Rojas, "On the BCSS Proof of the Fundamental Theorem of Algebra" (`arXiv:2406.12198`),
without importing `Mathlib.Analysis.Complex.Polynomial.Basic` so that the subsequent proof of the
Fundamental Theorem of Algebra remains non-circular.

## Main declarations

* `Papers.«arxiv-2406.12198».IsRootOfMult`, `IsNonDegenerateRoot`, `IsDegenerateRoot`:
  multiplicity predicates for complex polynomials, together with derivative characterizations.
* `Papers.«arxiv-2406.12198».polyOfCoeffs`, `coeffsOfPoly`:
  the linear correspondence between `Fin (d + 1) → R` and polynomials of degree at most `d`.
* `Papers.«arxiv-2406.12198».sylMatrix`, `sylResultant`:
  row-based Sylvester matrix and resultant of format `(d, e)`, bridged to `Polynomial.sylvester`
  and `Polynomial.resultant`.
* `Papers.«arxiv-2406.12198».vecMul_sylMatrix_iff_poly_eq`:
  Bézout matrix-vector product equivalence for `sylMatrix`.
* `Papers.«arxiv-2406.12198».discrMvPoly`, `sigmaMvPoly`, `sigmaSet`:
  the integer discriminant polynomial `Δ_d`, cyclotomic resultant evaluation
  `Res_{d, d - 1}(x^d - 1, d x^(d - 1)) = (-1)^(d - 1) * d^d`, and discriminant locus `Σ_d`.
* `Papers.«arxiv-2406.12198».sylResultant_ne_zero_no_common_root`,
  `discrMvPoly_ne_zero_all_roots_nonDegenerate`:
  absence of common roots when the resultant is nonzero and non-degeneracy of roots off `Δ_d = 0`.
* `Papers.«arxiv-2406.12198».finite_roots_card_le_natDegree`:
  the Weak Fundamental Theorem of Algebra over `ℂ` and arbitrary fields.

## Source correspondence

* Multiplicity characterization, non-degenerate and degenerate roots: Section 1.
* Row-based Sylvester matrix, resultant, and discriminant `Δ_d`: Section 1.
* Cyclotomic resultant formula: Section 1.
* Discriminant hypersurface `Σ_d` and non-common-root criterion: Section 1 and Appendix.
* Weak Fundamental Theorem of Algebra: Section 1.
* Matrix-polynomial product equivalence: Appendix.
-/

public section

assert_not_exists Complex.isAlgClosed

namespace Papers.arxiv_2406_12198

open Polynomial
open scoped Matrix

section Multiplicity

/-- `IsRootOfMult f m ζ` holds when `ζ` is a root of `f` of multiplicity `m`. -/
def IsRootOfMult (f : ℂ[X]) (m : ℕ) (ζ : ℂ) : Prop :=
  f.IsRoot ζ ∧ f.rootMultiplicity ζ = m

/-- `IsNonDegenerateRoot f ζ` holds when `ζ` is a root of `f` of multiplicity `1`. -/
def IsNonDegenerateRoot (f : ℂ[X]) (ζ : ℂ) : Prop :=
  f.IsRoot ζ ∧ f.rootMultiplicity ζ = 1

/-- `IsDegenerateRoot f ζ` holds when `ζ` is a root of `f` of multiplicity at least `2`. -/
def IsDegenerateRoot (f : ℂ[X]) (ζ : ℂ) : Prop :=
  f.IsRoot ζ ∧ 2 ≤ f.rootMultiplicity ζ

lemma isRootOfMult_def (f : ℂ[X]) (m : ℕ) (ζ : ℂ) :
    IsRootOfMult f m ζ ↔ f.IsRoot ζ ∧ f.rootMultiplicity ζ = m :=
  Iff.rfl

lemma isNonDegenerateRoot_def (f : ℂ[X]) (ζ : ℂ) :
    IsNonDegenerateRoot f ζ ↔ f.IsRoot ζ ∧ f.rootMultiplicity ζ = 1 :=
  Iff.rfl

lemma isDegenerateRoot_def (f : ℂ[X]) (ζ : ℂ) :
    IsDegenerateRoot f ζ ↔ f.IsRoot ζ ∧ 2 ≤ f.rootMultiplicity ζ :=
  Iff.rfl

lemma isNonDegenerateRoot_iff_isRootOfMult (f : ℂ[X]) (ζ : ℂ) :
    IsNonDegenerateRoot f ζ ↔ IsRootOfMult f 1 ζ :=
  Iff.rfl

private lemma eval_iterate_derivative_eq_zero_iff (f : ℂ[X]) (ζ : ℂ) (k : ℕ) :
    (derivative^[k] f).eval ζ = 0 ↔ (f.taylor ζ).coeff k = 0 := by
  have hfac : ((Nat.factorial k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h1 : (derivative^[k] f).eval ζ = (Nat.factorial k : ℂ) * (hasseDeriv k f).eval ζ := by
    have hfun := congrArg (fun p : ℂ[X] ↦ p.eval ζ)
      (congrFun (factorial_smul_hasseDeriv (R := ℂ) (k := k)) f)
    simpa [LinearMap.smul_apply, nsmul_eq_mul] using hfun.symm
  rw [h1, ← taylor_coeff, mul_eq_zero, or_iff_right hfac]

/-- General multiplicity characterization in terms of formal iterated derivatives for any nonzero
complex polynomial `f` and any multiplicity `m : ℕ`. -/
theorem rootMultiplicity_eq_iff_iterate_derivative {f : ℂ[X]} (hf : f ≠ 0) (m : ℕ) (ζ : ℂ) :
    f.rootMultiplicity ζ = m ↔
      (∀ k < m, (derivative^[k] f).eval ζ = 0) ∧ (derivative^[m] f).eval ζ ≠ 0 := by
  have htz : f.taylor ζ ≠ 0 := (taylor_eq_zero ζ f).not.mpr hf
  have hm : f.rootMultiplicity ζ = (f.taylor ζ).natTrailingDegree :=
    rootMultiplicity_eq_natTrailingDegree
  constructor
  · rintro rfl
    rw [hm]
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · rw [eval_iterate_derivative_eq_zero_iff]
      exact coeff_eq_zero_of_lt_natTrailingDegree hk
    · rw [ne_eq, eval_iterate_derivative_eq_zero_iff]
      exact trailingCoeff_ne_zero.mpr htz
  · rintro ⟨hzero, hne⟩
    rw [hm]
    have hm_le : (f.taylor ζ).natTrailingDegree ≤ m :=
      natTrailingDegree_le_of_ne_zero ((eval_iterate_derivative_eq_zero_iff f ζ m).not.mp hne)
    refine le_antisymm hm_le ?_
    by_contra hlt
    rw [not_le] at hlt
    exact (coeff_natTrailingDegree_ne_zero.mpr htz)
      ((eval_iterate_derivative_eq_zero_iff f ζ _).mp (hzero _ hlt))

/-- Multiplicity characterization in terms of analytic iterated derivatives for any nonzero
complex polynomial `f` and any `m : ℕ`. -/
theorem rootMultiplicity_eq_iff_iteratedDeriv {f : ℂ[X]} (hf : f ≠ 0) (m : ℕ) (ζ : ℂ) :
    f.rootMultiplicity ζ = m ↔
      (∀ k < m, iteratedDeriv k (fun z ↦ f.eval z) ζ = 0) ∧
        iteratedDeriv m (fun z ↦ f.eval z) ζ ≠ 0 := by
  simpa only [Polynomial.iteratedDeriv] using
    rootMultiplicity_eq_iff_iterate_derivative hf m ζ

/-- Divisibility characterization of `f.rootMultiplicity ζ = m` for any nonzero `f : ℂ[X]`. -/
theorem rootMultiplicity_eq_iff_exists_mul_not_dvd {f : ℂ[X]} (hf : f ≠ 0) (m : ℕ) (ζ : ℂ) :
    f.rootMultiplicity ζ = m ↔ ∃ g : ℂ[X], f = (X - C ζ) ^ m * g ∧ ¬ (X - C ζ) ∣ g := by
  constructor
  · rintro rfl
    exact exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf ζ
  · rintro ⟨g, rfl, hndvd⟩
    have hg : g ≠ 0 := fun hg0 ↦ hndvd (hg0 ▸ dvd_zero _)
    have hmul : (X - C ζ) ^ m * g ≠ 0 :=
      mul_ne_zero (pow_ne_zero m (X_sub_C_ne_zero ζ)) hg
    rw [rootMultiplicity_mul hmul, rootMultiplicity_X_sub_C_pow,
      rootMultiplicity_eq_zero (mt dvd_iff_isRoot.mpr hndvd), add_zero]

/-- Characterization of root multiplicity for a polynomial `f : ℂ[X]` of degree `d ≥ 1`, any
`m : ℕ`, and any `ζ : ℂ`: equality `f.rootMultiplicity ζ = m`, the exact divisibility
factorization `f = (X - C ζ)^m * g` with `(X - C ζ) ∤ g`, and vanishing of formal or analytic
derivatives of order `< m` with nonvanishing `m`-th derivative are pairwise equivalent. -/
theorem rootMultiplicity_tfae_of_natDegree_pos {f : ℂ[X]} {d : ℕ} (hd : 1 ≤ d)
    (hdeg : f.natDegree = d) (m : ℕ) (ζ : ℂ) :
    List.TFAE
      [f.rootMultiplicity ζ = m,
       ∃ g : ℂ[X], f = (X - C ζ) ^ m * g ∧ ¬ (X - C ζ) ∣ g,
       (∀ k < m, (derivative^[k] f).eval ζ = 0) ∧ (derivative^[m] f).eval ζ ≠ 0,
       (∀ k < m, iteratedDeriv k (fun z ↦ f.eval z) ζ = 0) ∧
         iteratedDeriv m (fun z ↦ f.eval z) ζ ≠ 0] := by
  have hf : f ≠ 0 := fun hf0 ↦ by
    rw [hf0, natDegree_zero] at hdeg
    omega
  tfae_have 1 ↔ 2 := rootMultiplicity_eq_iff_exists_mul_not_dvd hf m ζ
  tfae_have 1 ↔ 3 := rootMultiplicity_eq_iff_iterate_derivative hf m ζ
  tfae_have 1 ↔ 4 := rootMultiplicity_eq_iff_iteratedDeriv hf m ζ
  tfae_finish

@[simp, grind =]
theorem isNonDegenerateRoot_iff {f : ℂ[X]} {ζ : ℂ} :
    IsNonDegenerateRoot f ζ ↔ f.eval ζ = 0 ∧ (derivative f).eval ζ ≠ 0 := by
  constructor
  · rintro ⟨hroot, hmult⟩
    have hf : f ≠ 0 := fun hf0 ↦ by
      rw [hf0, rootMultiplicity_zero] at hmult
      omega
    have hderiv := (rootMultiplicity_eq_iff_iterate_derivative hf 1 ζ).mp hmult
    exact ⟨hroot, by simpa using hderiv.2⟩
  · rintro ⟨hroot, hderiv⟩
    have hf : f ≠ 0 := fun hf0 ↦ by
      rw [hf0, derivative_zero, eval_zero] at hderiv
      exact hderiv rfl
    refine ⟨hroot, (rootMultiplicity_eq_iff_iterate_derivative hf 1 ζ).mpr ⟨fun k hk ↦ ?_, ?_⟩⟩
    · obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
      exact hroot
    · simpa using hderiv

@[simp, grind =]
theorem isDegenerateRoot_iff {f : ℂ[X]} (hf : f ≠ 0) {ζ : ℂ} :
    IsDegenerateRoot f ζ ↔ f.eval ζ = 0 ∧ (derivative f).eval ζ = 0 := by
  rw [isDegenerateRoot_def, IsRoot.def]
  constructor
  · rintro ⟨hroot, hmult⟩
    refine ⟨hroot, ?_⟩
    by_contra hne
    have hnd : IsNonDegenerateRoot f ζ := isNonDegenerateRoot_iff.mpr ⟨hroot, hne⟩
    rw [isNonDegenerateRoot_def] at hnd
    omega
  · rintro ⟨hroot, hderiv⟩
    refine ⟨hroot, ?_⟩
    have hpos : 0 < f.rootMultiplicity ζ := (rootMultiplicity_pos hf).mpr hroot
    by_contra hlt
    have h1 : f.rootMultiplicity ζ = 1 := by omega
    have hne := (isNonDegenerateRoot_iff.mp ⟨hroot, h1⟩).2
    exact hne hderiv

theorem isDegenerateRoot_iff_not_isNonDegenerateRoot {f : ℂ[X]} (hf : f ≠ 0) {ζ : ℂ} :
    IsDegenerateRoot f ζ ↔ f.IsRoot ζ ∧ ¬ IsNonDegenerateRoot f ζ := by
  rw [isDegenerateRoot_iff hf, isNonDegenerateRoot_iff, IsRoot.def]
  tauto

end Multiplicity

section CoefficientCorrespondence

variable {R : Type*} [Semiring R]

/-- The polynomial of degree at most `d` determined by a coefficient tuple `γ : Fin (d + 1) → R`. -/
noncomputable def polyOfCoeffs (d : ℕ) (γ : Fin (d + 1) → R) : R[X] :=
  ∑ i : Fin (d + 1), C (γ i) * X ^ (i : ℕ)

/-- The length-`(d + 1)` coefficient tuple extracted from a polynomial `f : R[X]`. -/
def coeffsOfPoly (d : ℕ) (f : R[X]) : Fin (d + 1) → R :=
  fun i ↦ f.coeff (i : ℕ)

lemma polyOfCoeffs_def (d : ℕ) (γ : Fin (d + 1) → R) :
    polyOfCoeffs d γ = ∑ i : Fin (d + 1), C (γ i) * X ^ (i : ℕ) := by
  rw [polyOfCoeffs]

lemma coeffsOfPoly_def (d : ℕ) (f : R[X]) :
    coeffsOfPoly d f = fun i : Fin (d + 1) ↦ f.coeff (i : ℕ) := by
  funext i
  rw [coeffsOfPoly]

@[simp, grind =]
lemma coeffsOfPoly_apply (d : ℕ) (f : R[X]) (i : Fin (d + 1)) :
    coeffsOfPoly d f i = f.coeff (i : ℕ) := by
  rw [coeffsOfPoly]

@[simp, grind =]
lemma coeff_polyOfCoeffs (d : ℕ) (γ : Fin (d + 1) → R) (k : ℕ) :
    (polyOfCoeffs d γ).coeff k = if h : k ≤ d then γ ⟨k, Nat.lt_succ_of_le h⟩ else 0 := by
  rw [polyOfCoeffs_def, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k, Nat.lt_succ_of_le h⟩]
    · simp
    · intro i _ hi
      have hne : k ≠ (i : ℕ) := fun eq ↦ hi (Fin.ext eq.symm)
      simp [hne]
    · simp
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : k ≠ (i : ℕ) := fun eq ↦ h (eq ▸ Nat.le_of_lt_succ i.isLt)
    simp [hne]

@[simp, grind =]
lemma coeffsOfPoly_polyOfCoeffs (d : ℕ) (γ : Fin (d + 1) → R) :
    coeffsOfPoly d (polyOfCoeffs d γ) = γ := by
  ext i
  simp [Nat.le_of_lt_succ i.isLt]

lemma polyOfCoeffs_coeffsOfPoly {d : ℕ} {f : R[X]} (hdeg : f.natDegree ≤ d) :
    polyOfCoeffs d (coeffsOfPoly d f) = f := by
  ext k
  rw [coeff_polyOfCoeffs]
  split_ifs with h
  · rfl
  · exact (coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (not_le.mp h))).symm

@[simp, grind =]
lemma eval_polyOfCoeffs (d : ℕ) (γ : Fin (d + 1) → R) (x : R) :
    (polyOfCoeffs d γ).eval x = ∑ i : Fin (d + 1), γ i * x ^ (i : ℕ) := by
  simp [polyOfCoeffs_def, eval_finsetSum]

@[simp]
lemma map_polyOfCoeffs {S : Type*} [Semiring S] (φ : R →+* S) (d : ℕ) (γ : Fin (d + 1) → R) :
    (polyOfCoeffs d γ).map φ = polyOfCoeffs d (fun i ↦ φ (γ i)) := by
  simp [polyOfCoeffs_def, Polynomial.map_sum]

lemma natDegree_polyOfCoeffs_le (d : ℕ) (γ : Fin (d + 1) → R) :
    (polyOfCoeffs d γ).natDegree ≤ d := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
  simp [not_le.mpr hn]

lemma natDegree_polyOfCoeffs_eq {d : ℕ} {γ : Fin (d + 1) → R} (hlast : γ (Fin.last d) ≠ 0) :
    (polyOfCoeffs d γ).natDegree = d := by
  refine le_antisymm (natDegree_polyOfCoeffs_le d γ) (le_natDegree_of_ne_zero ?_)
  rw [coeff_polyOfCoeffs, dite_eq_left le_rfl]
  exact hlast

lemma natDegree_polyOfCoeffs_eq_iff {d : ℕ} (hd : 1 ≤ d) (γ : Fin (d + 1) → R) :
    (polyOfCoeffs d γ).natDegree = d ↔ γ (Fin.last d) ≠ 0 := by
  refine ⟨fun hdeg hzero ↦ ?_, natDegree_polyOfCoeffs_eq⟩
  have hne : polyOfCoeffs d γ ≠ 0 := fun h0 ↦ by
    rw [h0, natDegree_zero] at hdeg
    omega
  have hlead := leadingCoeff_ne_zero.mpr hne
  rw [leadingCoeff, hdeg, coeff_polyOfCoeffs, dite_eq_left le_rfl] at hlead
  exact hlead hzero

lemma derivative_polyOfCoeffs (d : ℕ) (γ : Fin (d + 1) → R) :
    (polyOfCoeffs d γ).derivative =
      ∑ i : Fin (d + 1), C (γ i * (i : R)) * X ^ ((i : ℕ) - 1) := by
  rw [polyOfCoeffs_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [derivative_C_mul_X_pow]

@[simp, grind =]
lemma eval_derivative_polyOfCoeffs (d : ℕ) (γ : Fin (d + 1) → R) (x : R) :
    (polyOfCoeffs d γ).derivative.eval x =
      ∑ i : Fin (d + 1), γ i * (i : R) * x ^ ((i : ℕ) - 1) := by
  rw [derivative_polyOfCoeffs, eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

lemma polyOfCoeffs_injective (d : ℕ) : Function.Injective (polyOfCoeffs d : _ → R[X]) := by
  intro γ₁ γ₂ h
  have := congrArg (coeffsOfPoly d) h
  simpa using this

end CoefficientCorrespondence

section Sylvester

variable {R : Type*}

/-- The row-based Sylvester matrix `Syl_{d, e}(f, g)` of format `(d, e)` over a semiring `R`.
The first `e` rows hold shifted coefficients of `f` (treated up to degree `d`), and the remaining
`d` rows hold shifted coefficients of `g` (treated up to degree `e`). -/
def sylMatrix [Semiring R] (d e : ℕ) (f g : R[X]) :
    Matrix (Fin (d + e)) (Fin (d + e)) R :=
  Matrix.of fun r c ↦
    if (r : ℕ) < e then
      if (r : ℕ) ≤ (c : ℕ) ∧ (c : ℕ) ≤ (r : ℕ) + d then f.coeff ((c : ℕ) - (r : ℕ)) else 0
    else
      let r' : ℕ := (r : ℕ) - e
      if r' ≤ (c : ℕ) ∧ (c : ℕ) ≤ r' + e then g.coeff ((c : ℕ) - r') else 0

/-- The row-based resultant `Res_{d, e}(f, g)` of format `(d, e)` over a commutative ring `R`,
defined as the determinant of `sylMatrix d e f g`. -/
def sylResultant [CommRing R] (d e : ℕ) (f g : R[X]) : R :=
  (sylMatrix d e f g).det

lemma sylMatrix_def [Semiring R] (d e : ℕ) (f g : R[X]) :
    sylMatrix d e f g = Matrix.of fun (r c : Fin (d + e)) ↦
      if (r : ℕ) < e then
        if (r : ℕ) ≤ (c : ℕ) ∧ (c : ℕ) ≤ (r : ℕ) + d then f.coeff ((c : ℕ) - (r : ℕ)) else 0
      else
        let r' : ℕ := (r : ℕ) - e
        if r' ≤ (c : ℕ) ∧ (c : ℕ) ≤ r' + e then g.coeff ((c : ℕ) - r') else 0 := by
  rw [sylMatrix]

lemma sylResultant_def [CommRing R] (d e : ℕ) (f g : R[X]) :
    sylResultant d e f g = (sylMatrix d e f g).det := by
  rw [sylResultant]

@[simp, grind =]
lemma sylMatrix_apply_lt [Semiring R] {d e : ℕ} (f g : R[X])
    {r c : Fin (d + e)} (hr : (r : ℕ) < e) :
    sylMatrix d e f g r c =
      if (r : ℕ) ≤ (c : ℕ) ∧ (c : ℕ) ≤ (r : ℕ) + d then f.coeff ((c : ℕ) - (r : ℕ)) else 0 := by
  simp [sylMatrix, hr]

@[simp, grind =]
lemma sylMatrix_apply_ge [Semiring R] {d e : ℕ} (f g : R[X])
    {r c : Fin (d + e)} (hr : e ≤ (r : ℕ)) :
    sylMatrix d e f g r c =
      if (r : ℕ) - e ≤ (c : ℕ) ∧ (c : ℕ) ≤ (r : ℕ) - e + e then
        g.coeff ((c : ℕ) - ((r : ℕ) - e))
      else 0 := by
  simp [sylMatrix, not_lt.mpr hr]

@[simp]
lemma sylMatrix_map [Semiring R] {S : Type*} [Semiring S] (φ : R →+* S)
    (d e : ℕ) (f g : R[X]) :
    sylMatrix d e (f.map φ) (g.map φ) = φ.mapMatrix (sylMatrix d e f g) := by
  ext r c
  by_cases hr : (r : ℕ) < e
  · simp [sylMatrix_apply_lt, hr, apply_ite φ]
  · simp [sylMatrix_apply_ge, not_lt.mp hr, apply_ite φ]

@[simp]
lemma sylResultant_map [CommRing R] {S : Type*} [CommRing S] (φ : R →+* S)
    (d e : ℕ) (f g : R[X]) :
    sylResultant d e (f.map φ) (g.map φ) = φ (sylResultant d e f g) := by
  simp [sylResultant_def, sylMatrix_map, RingHom.map_det]

/-- The transpose of `sylMatrix d e f g` agrees with `Polynomial.sylvester g f e d` up to
reindexing `Fin (d + e) ≃ Fin (e + d)`. -/
theorem sylMatrix_transpose_eq_sylvester [Semiring R] (d e : ℕ) (f g : R[X]) :
    (sylMatrix d e f g)ᵀ =
      (Polynomial.sylvester g f e d).reindex (finCongr (add_comm e d))
        (finCongr (add_comm e d)) := by
  ext r c
  simp only [Matrix.transpose_apply, Matrix.reindex_apply, finCongr_symm, Matrix.submatrix_apply,
    finCongr_apply, Polynomial.sylvester, Matrix.of_apply]
  by_cases hc : (c : ℕ) < e
  · have hcast : (c.cast (add_comm d e) : Fin (e + d)) =
        Fin.castAdd d ⟨(c : ℕ), hc⟩ := by
      ext
      simp
    rw [hcast, Fin.addCases_left, sylMatrix_apply_lt f g hc]
    simp [Set.mem_Icc]
  · have hge : e ≤ (c : ℕ) := not_lt.mp hc
    have hlt : (c : ℕ) - e < d := by omega
    have hcast : (c.cast (add_comm d e) : Fin (e + d)) =
        Fin.natAdd e ⟨(c : ℕ) - e, hlt⟩ := by
      ext
      simp
      omega
    rw [hcast, Fin.addCases_right, sylMatrix_apply_ge f g hge]
    simp [Set.mem_Icc]

/-- `sylResultant d e f g` coincides with Mathlib's `Polynomial.resultant g f e d`. -/
theorem sylResultant_eq_resultant_swap [CommRing R] (d e : ℕ) (f g : R[X]) :
    sylResultant d e f g = Polynomial.resultant g f e d := by
  rw [sylResultant_def, ← Matrix.det_transpose, sylMatrix_transpose_eq_sylvester,
    Matrix.det_reindex_self]
  rfl

/-- Sign-adjusted bridge between `sylResultant d e f g` and `Polynomial.resultant f g d e`. -/
theorem sylResultant_eq_mul_resultant [CommRing R] (d e : ℕ) (f g : R[X]) :
    sylResultant d e f g = (-1) ^ (d * e) * Polynomial.resultant f g d e := by
  rw [sylResultant_eq_resultant_swap, Polynomial.resultant_comm, mul_comm d e]

/-- Row vector formed by concatenating `α : Fin e → R` and `β : Fin d → R` in `Fin (d + e) → R`. -/
def sylRowVec (d e : ℕ) (α : Fin e → R) (β : Fin d → R) : Fin (d + e) → R :=
  fun r ↦ if h : (r : ℕ) < e then α ⟨(r : ℕ), h⟩ else β ⟨(r : ℕ) - e, by omega⟩

lemma sylRowVec_def (d e : ℕ) (α : Fin e → R) (β : Fin d → R) :
    sylRowVec d e α β =
      fun r : Fin (d + e) ↦
        if h : (r : ℕ) < e then α ⟨(r : ℕ), h⟩ else β ⟨(r : ℕ) - e, by omega⟩ := by
  funext r
  rw [sylRowVec]

@[simp, grind =]
lemma sylRowVec_apply_lt {d e : ℕ} (α : Fin e → R) (β : Fin d → R)
    {r : Fin (d + e)} (hr : (r : ℕ) < e) :
    sylRowVec d e α β r = α ⟨(r : ℕ), hr⟩ := by
  rw [sylRowVec_def]
  exact dite_eq_left hr

@[simp, grind =]
lemma sylRowVec_apply_ge {d e : ℕ} (α : Fin e → R) (β : Fin d → R)
    {r : Fin (d + e)} (hr : e ≤ (r : ℕ)) :
    sylRowVec d e α β r = β ⟨(r : ℕ) - e, by omega⟩ := by
  rw [sylRowVec_def]
  exact dite_eq_right (not_lt.mpr hr)

private lemma vecMul_sylMatrix_coeff [CommSemiring R] {d e : ℕ} {f g : R[X]}
    (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ e)
    (α : Fin e → R) (β : Fin d → R) (c : Fin (d + e)) :
    Matrix.vecMul (sylRowVec d e α β) (sylMatrix d e f g) c =
      ((∑ i : Fin e, C (α i) * X ^ (i : ℕ)) * f +
        (∑ j : Fin d, C (β j) * X ^ (j : ℕ)) * g).coeff (c : ℕ) := by
  rw [Matrix.vecMul_eq_sum, Finset.sum_apply]
  let p : Fin (d + e) → Prop := fun r ↦ (r : ℕ) < e
  have hsplit : (∑ r : Fin (d + e), (sylRowVec d e α β r • sylMatrix d e f g r) c) =
      (∑ r ∈ Finset.univ.filter p, sylRowVec d e α β r * sylMatrix d e f g r c) +
        (∑ r ∈ Finset.univ.filter (fun r ↦ ¬ p r),
          sylRowVec d e α β r * sylMatrix d e f g r c) := by
    simpa [Pi.smul_apply, smul_eq_mul] using
      (Finset.sum_filter_add_sum_filter_not Finset.univ p
        (fun r ↦ sylRowVec d e α β r * sylMatrix d e f g r c)).symm
  have h1 : (∑ r ∈ Finset.univ.filter p, sylRowVec d e α β r * sylMatrix d e f g r c) =
      ((∑ i : Fin e, C (α i) * X ^ (i : ℕ)) * f).coeff (c : ℕ) := by
    have heq : (∑ r ∈ Finset.univ.filter p, sylRowVec d e α β r * sylMatrix d e f g r c) =
        ∑ i : Fin e, α i * (C (1 : R) * X ^ (i : ℕ) * f).coeff (c : ℕ) := by
      refine Finset.sum_bij
        (fun r hr ↦ ⟨(r : ℕ), (Finset.mem_filter.mp hr).2⟩) ?_ ?_ ?_ ?_
      · intro r _; exact Finset.mem_univ _
      · intro r₁ _ r₂ _ h
        exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro i _
        refine ⟨⟨(i : ℕ), by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, ?_⟩
        ext; rfl
      · intro r hr
        have hrlt : (r : ℕ) < e := (Finset.mem_filter.mp hr).2
        rw [sylRowVec_apply_lt α β hrlt, sylMatrix_apply_lt f g hrlt]
        simp only [C_1, one_mul, coeff_X_pow_mul']
        by_cases hrc : (r : ℕ) ≤ (c : ℕ)
        · by_cases hcd : (c : ℕ) ≤ (r : ℕ) + d
          · rw [ite_eq_left ⟨hrc, hcd⟩, ite_eq_left hrc]
          · rw [ite_eq_right (by omega), ite_eq_left hrc]
            congr 1
            exact (coeff_eq_zero_of_natDegree_lt
              (lt_of_le_of_lt hf (show d < (c : ℕ) - (r : ℕ) by omega))).symm
        · rw [ite_eq_right (by omega), ite_eq_right hrc]
    rw [heq, Finset.sum_mul, finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_assoc]
  have h2 : (∑ r ∈ Finset.univ.filter (fun r ↦ ¬ p r),
        sylRowVec d e α β r * sylMatrix d e f g r c) =
      ((∑ j : Fin d, C (β j) * X ^ (j : ℕ)) * g).coeff (c : ℕ) := by
    have heq : (∑ r ∈ Finset.univ.filter (fun r ↦ ¬ p r),
          sylRowVec d e α β r * sylMatrix d e f g r c) =
        ∑ j : Fin d, β j * (C (1 : R) * X ^ (j : ℕ) * g).coeff (c : ℕ) := by
      refine Finset.sum_bij
        (fun r hr ↦ ⟨(r : ℕ) - e, by have := (Finset.mem_filter.mp hr).2; dsimp [p] at this; omega⟩)
        ?_ ?_ ?_ ?_
      · intro r _; exact Finset.mem_univ _
      · intro r₁ hr₁ r₂ hr₂ h
        have h₁ : e ≤ (r₁ : ℕ) := not_lt.mp (Finset.mem_filter.mp hr₁).2
        have h₂ : e ≤ (r₂ : ℕ) := not_lt.mp (Finset.mem_filter.mp hr₂).2
        have hv := congrArg Fin.val h
        dsimp at hv
        exact Fin.ext (by omega)
      · intro j _
        refine ⟨⟨(j : ℕ) + e, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [p]; omega⟩, ?_⟩
        ext; simp
      · intro r hr
        have hrge : e ≤ (r : ℕ) := not_lt.mp (Finset.mem_filter.mp hr).2
        rw [sylRowVec_apply_ge α β hrge, sylMatrix_apply_ge f g hrge]
        simp only [C_1, one_mul, coeff_X_pow_mul']
        by_cases hrc : (r : ℕ) - e ≤ (c : ℕ)
        · by_cases hce : (c : ℕ) ≤ (r : ℕ) - e + e
          · rw [ite_eq_left ⟨hrc, hce⟩, ite_eq_left hrc]
          · rw [ite_eq_right (by omega), ite_eq_left hrc]
            congr 1
            exact (coeff_eq_zero_of_natDegree_lt
              (lt_of_le_of_lt hg (show e < (c : ℕ) - ((r : ℕ) - e) by omega))).symm
        · rw [ite_eq_right (by omega), ite_eq_right hrc]
    rw [heq, Finset.sum_mul, finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_assoc]
  rw [hsplit, h1, h2, coeff_add]

private lemma coeff_bezout_ge_zero [CommSemiring R] {d e : ℕ} {f g : R[X]}
    (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ e)
    (α : Fin e → R) (β : Fin d → R) {k : ℕ} (hk : d + e ≤ k) :
    ((∑ i : Fin e, C (α i) * X ^ (i : ℕ)) * f +
      (∑ j : Fin d, C (β j) * X ^ (j : ℕ)) * g).coeff k = 0 := by
  have h1 : (∑ i : Fin e, C (α i) * X ^ (i : ℕ)).natDegree < e ∨ e = 0 := by
    rcases eq_or_ne e 0 with rfl | he
    · exact Or.inr rfl
    · left
      refine (natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨Nat.pos_of_ne_zero he, fun i _ ↦ ?_⟩
      exact (natDegree_C_mul_X_pow_le (α i) i).trans_lt i.isLt
  have h2 : (∑ j : Fin d, C (β j) * X ^ (j : ℕ)).natDegree < d ∨ d = 0 := by
    rcases eq_or_ne d 0 with rfl | hd
    · exact Or.inr rfl
    · left
      refine (natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨Nat.pos_of_ne_zero hd, fun j _ ↦ ?_⟩
      exact (natDegree_C_mul_X_pow_le (β j) j).trans_lt j.isLt
  have hf' : ((∑ i : Fin e, C (α i) * X ^ (i : ℕ)) * f).coeff k = 0 := by
    rcases h1 with hlt | rfl
    · refine coeff_eq_zero_of_natDegree_lt ?_
      exact (natDegree_mul_le).trans_lt (by omega)
    · simp
  have hg' : ((∑ j : Fin d, C (β j) * X ^ (j : ℕ)) * g).coeff k = 0 := by
    rcases h2 with hlt | rfl
    · refine coeff_eq_zero_of_natDegree_lt ?_
      exact (natDegree_mul_le).trans_lt (by omega)
    · simp
  rw [coeff_add, hf', hg', add_zero]

/-- **Matrix-polynomial product equivalence**: for polynomials `f, g` with `f.natDegree ≤ d` and
`g.natDegree ≤ e`, a row-vector multiplication `[α, β] * Syl_{d, e}(f, g) = u` holds if and only
if the corresponding polynomial combination `(∑ α_i X^i) * f + (∑ β_j X^j) * g = ∑ u_k X^k`
holds. -/
theorem vecMul_sylMatrix_iff_poly_eq [CommSemiring R] {d e : ℕ} {f g : R[X]}
    (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ e)
    (α : Fin e → R) (β : Fin d → R) (u : Fin (d + e) → R) :
    Matrix.vecMul (sylRowVec d e α β) (sylMatrix d e f g) = u ↔
      (∑ i : Fin e, C (α i) * X ^ (i : ℕ)) * f +
        (∑ j : Fin d, C (β j) * X ^ (j : ℕ)) * g =
        ∑ k : Fin (d + e), C (u k) * X ^ (k : ℕ) := by
  have hrhs_coeff : ∀ m : ℕ, (∑ k : Fin (d + e), C (u k) * X ^ (k : ℕ)).coeff m =
      if h : m < d + e then u ⟨m, h⟩ else 0 := by
    intro m
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨m, h⟩]
      · simp
      · intro k _ hk
        have hne : m ≠ (k : ℕ) := fun eq ↦ hk (Fin.ext eq.symm)
        simp [hne]
      · simp
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : m ≠ (k : ℕ) := fun eq ↦ h (eq ▸ k.isLt)
      simp [hne]
  constructor
  · intro hvec
    ext m
    rw [hrhs_coeff]
    split_ifs with hm
    · rw [← congrFun hvec ⟨m, hm⟩, vecMul_sylMatrix_coeff hf hg α β ⟨m, hm⟩]
    · exact coeff_bezout_ge_zero hf hg α β (not_lt.mp hm)
  · intro hpoly
    ext c
    rw [vecMul_sylMatrix_coeff hf hg α β c, hpoly, hrhs_coeff, dite_eq_left c.isLt]

end Sylvester

section Discriminant

/-- The generic degree-`d` univariate polynomial `∑_{i=0}^d a_i X^i` over `ℤ[a_0, ..., a_d]`. -/
noncomputable def genPoly (d : ℕ) : (MvPolynomial (Fin (d + 1)) ℤ)[X] :=
  polyOfCoeffs d (fun i ↦ MvPolynomial.X i)

private noncomputable def discrSylMatrixPos (d : ℕ) (hd : 1 ≤ d) :
    Matrix (Fin (d + (d - 1))) (Fin (d + (d - 1))) (MvPolynomial (Fin (d + 1)) ℤ) :=
  let f := genPoly d
  (sylMatrix d (d - 1) f f.derivative).updateCol ⟨2 * d - 2, by omega⟩
    (fun r ↦
      if (r : ℕ) + 2 = d then 1
      else if (r : ℕ) + 2 = 2 * d then (d : MvPolynomial (Fin (d + 1)) ℤ)
      else 0)

/-- The degree-`d` univariate discriminant polynomial `Δ_d ∈ ℤ[a_0, ..., a_d]`, obtained by
factoring `a_d` out of the last column of `Syl_{d, d - 1}(f, f')`. -/
noncomputable def discrMvPoly (d : ℕ) : MvPolynomial (Fin (d + 1)) ℤ :=
  if hd : 1 ≤ d then (discrSylMatrixPos d hd).det else 1

lemma discrMvPoly_zero : discrMvPoly 0 = 1 := by
  rw [discrMvPoly, dite_eq_right (by omega)]

private lemma sylMatrix_deriv_eq_updateCol_smul (d : ℕ) (hd : 1 ≤ d) :
    (discrSylMatrixPos d hd).updateCol ⟨2 * d - 2, by omega⟩
        ((MvPolynomial.X (Fin.last d) : MvPolynomial (Fin (d + 1)) ℤ) •
          fun r ↦ discrSylMatrixPos d hd r ⟨2 * d - 2, by omega⟩) =
      sylMatrix d (d - 1) (genPoly d) (genPoly d).derivative := by
  apply Matrix.ext
  intro r c
  have hcol : ∀ r' : Fin (d + (d - 1)),
      (MvPolynomial.X (Fin.last d) : MvPolynomial (Fin (d + 1)) ℤ) *
          discrSylMatrixPos d hd r' ⟨2 * d - 2, by omega⟩ =
        sylMatrix d (d - 1) (genPoly d) (genPoly d).derivative r' ⟨2 * d - 2, by omega⟩ := by
    intro r'
    simp only [discrSylMatrixPos, Matrix.updateCol_self]
    by_cases hr : (r' : ℕ) < d - 1
    · rw [sylMatrix_apply_lt _ _ hr]
      have hcond : (r' : ℕ) ≤ 2 * d - 2 ∧ 2 * d - 2 ≤ (r' : ℕ) + d ↔ (r' : ℕ) + 2 = d := by
        omega
      by_cases h1 : (r' : ℕ) + 2 = d
      · rw [ite_eq_left h1, mul_one, ite_eq_left (hcond.mpr h1)]
        have hidx : 2 * d - 2 - (r' : ℕ) = d := by omega
        rw [hidx, genPoly, coeff_polyOfCoeffs, dite_eq_left le_rfl]
        rfl
      · have h2 : (r' : ℕ) + 2 ≠ 2 * d := by omega
        rw [ite_eq_right h1, ite_eq_right h2, mul_zero, ite_eq_right (mt hcond.mp h1)]
    · have hrge : d - 1 ≤ (r' : ℕ) := not_lt.mp hr
      rw [sylMatrix_apply_ge _ _ hrge]
      have hcond : (r' : ℕ) - (d - 1) ≤ 2 * d - 2 ∧
          2 * d - 2 ≤ (r' : ℕ) - (d - 1) + (d - 1) ↔ (r' : ℕ) + 2 = 2 * d := by
        omega
      have h1 : (r' : ℕ) + 2 ≠ d := by omega
      rw [ite_eq_right h1]
      by_cases h2 : (r' : ℕ) + 2 = 2 * d
      · rw [ite_eq_left h2, ite_eq_left (hcond.mpr h2)]
        have hidx : 2 * d - 2 - ((r' : ℕ) - (d - 1)) = d - 1 := by omega
        rw [hidx, coeff_derivative, genPoly, coeff_polyOfCoeffs,
          dite_eq_left (by omega : d - 1 + 1 ≤ d)]
        have hfin : (⟨d - 1 + 1, Nat.lt_succ_of_le (by omega)⟩ : Fin (d + 1)) = Fin.last d :=
          Fin.ext (by simp; omega)
        rw [hfin]
        have hcast : ((d - 1 : ℕ) : MvPolynomial (Fin (d + 1)) ℤ) + 1 =
            (d : MvPolynomial (Fin (d + 1)) ℤ) := by
          have := congrArg (Nat.cast (R := MvPolynomial (Fin (d + 1)) ℤ))
            (show d - 1 + 1 = d by omega)
          simpa using this
        rw [hcast, mul_comm]
      · rw [ite_eq_right h2, mul_zero, ite_eq_right (mt hcond.mp h2)]
  by_cases hc : c = ⟨2 * d - 2, by omega⟩
  · subst hc
    simpa [Matrix.updateCol_self] using hcol r
  · rw [Matrix.updateCol_ne hc, discrSylMatrixPos, Matrix.updateCol_ne hc]

/-- Universal polynomial identity `Res_{d, d - 1}(F, F') = a_d * Δ_d(a_0, ..., a_d)` in
`ℤ[a_0, ..., a_d]` for all `d ≥ 1`. -/
theorem sylResultant_genPoly_deriv {d : ℕ} (hd : 1 ≤ d) :
    sylResultant d (d - 1) (genPoly d) (genPoly d).derivative =
      MvPolynomial.X (Fin.last d) * discrMvPoly d := by
  rw [sylResultant_def, discrMvPoly, dite_eq_left hd, ← sylMatrix_deriv_eq_updateCol_smul d hd,
    Matrix.det_updateCol_smul, Matrix.updateCol_eq_self]

/-- Over `ℂ`, `Res_{d, d - 1}(f, f') = γ_d * Δ_d(γ_0, ..., γ_d)` for `f = ∑ γ_i X^i` and
`d ≥ 1`. -/
theorem sylResultant_deriv_eq_mul_discrMvPoly {d : ℕ} (hd : 1 ≤ d) (γ : Fin (d + 1) → ℂ) :
    sylResultant d (d - 1) (polyOfCoeffs d γ) (polyOfCoeffs d γ).derivative =
      γ (Fin.last d) * MvPolynomial.aeval γ (discrMvPoly d) := by
  let φ : MvPolynomial (Fin (d + 1)) ℤ →+* ℂ :=
    MvPolynomial.eval₂Hom (Int.castRingHom ℂ) γ
  have hgen : (genPoly d).map φ = polyOfCoeffs d γ := by
    rw [genPoly, map_polyOfCoeffs]
    refine congrArg (polyOfCoeffs d) ?_
    ext i
    simp [φ]
  have hderiv : ((genPoly d).derivative).map φ = (polyOfCoeffs d γ).derivative := by
    rw [← derivative_map, hgen]
  have h := congrArg φ (sylResultant_genPoly_deriv hd)
  rw [← sylResultant_map φ, hgen, hderiv, map_mul] at h
  simpa [φ, MvPolynomial.aeval_def, eq_intCast] using h

/-- Relation between `discrMvPoly d` and Mathlib's `Polynomial.discr` when the degree-`d`
coefficient is nonzero. -/
theorem aeval_discrMvPoly_eq_discr {d : ℕ} (hd : 1 ≤ d) {γ : Fin (d + 1) → ℂ}
    (hlast : γ (Fin.last d) ≠ 0) :
    MvPolynomial.aeval γ (discrMvPoly d) =
      (-1 : ℂ) ^ (d * (d - 1) / 2) * (polyOfCoeffs d γ).discr := by
  set f := polyOfCoeffs d γ
  have hdeg : f.natDegree = d := natDegree_polyOfCoeffs_eq hlast
  have hpos : 0 < f.degree := natDegree_pos_iff_degree_pos.mp (by omega)
  have hlead : f.leadingCoeff = γ (Fin.last d) := by
    rw [leadingCoeff, hdeg, coeff_polyOfCoeffs, dite_eq_left le_rfl]
    rfl
  have hres := Polynomial.resultant_deriv hpos
  rw [hdeg, hlead] at hres
  have h1 : sylResultant d (d - 1) f f.derivative =
      γ (Fin.last d) * MvPolynomial.aeval γ (discrMvPoly d) :=
    sylResultant_deriv_eq_mul_discrMvPoly hd γ
  have h2 : sylResultant d (d - 1) f f.derivative =
      (-1 : ℂ) ^ (d * (d - 1)) * Polynomial.resultant f f.derivative d (d - 1) :=
    sylResultant_eq_mul_resultant d (d - 1) f f.derivative
  have heven : Even (d * (d - 1)) := by
    rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · refine ⟨(2 * k + 1) * k, ?_⟩
      have hsub : 2 * k + 1 - 1 = 2 * k := by omega
      rw [hsub]
      ring
  rw [heven.neg_one_pow, one_mul, hres] at h2
  have hmul : γ (Fin.last d) * MvPolynomial.aeval γ (discrMvPoly d) =
      γ (Fin.last d) * ((-1 : ℂ) ^ (d * (d - 1) / 2) * f.discr) := by
    rw [← h1, h2]
    ring
  exact mul_left_cancel₀ hlast hmul

/-- The matrix `Syl_{d, d - 1}(X^d - 1, d X^{d - 1})` is upper triangular. -/
theorem sylMatrix_X_pow_sub_one_isUpperTriangular (d : ℕ) :
    (sylMatrix d (d - 1) (X ^ d - 1 : ℂ[X]) ((d : ℂ[X]) * X ^ (d - 1))).IsUpperTriangular := by
  intro r c hcr
  change (c : ℕ) < (r : ℕ) at hcr
  by_cases hr : (r : ℕ) < d - 1
  · rw [sylMatrix_apply_lt _ _ hr]
    split_ifs with h
    · omega
    · rfl
  · have hrge : d - 1 ≤ (r : ℕ) := not_lt.mp hr
    rw [sylMatrix_apply_ge _ _ hrge]
    split_ifs with h
    · have hlt : (c : ℕ) - ((r : ℕ) - (d - 1)) < d - 1 := by omega
      rw [← C_eq_natCast, coeff_C_mul_X_pow, ite_eq_right hlt.ne]
    · rfl

/-- **Cyclotomic resultant formula**:
`Res_{d, d - 1}(x^d - 1, d x^(d - 1)) = (-1)^(d - 1) * d^d` for all `d ≥ 1`. -/
theorem sylResultant_X_pow_sub_one_deriv {d : ℕ} (hd : 1 ≤ d) :
    sylResultant d (d - 1) (X ^ d - 1 : ℂ[X]) ((d : ℂ[X]) * X ^ (d - 1)) =
      (-1 : ℂ) ^ (d - 1) * (d : ℂ) ^ d := by
  rw [sylResultant_def,
    Matrix.det_of_isUpperTriangular (sylMatrix_X_pow_sub_one_isUpperTriangular d)]
  have hprod : (∏ r : Fin (d + (d - 1)),
      sylMatrix d (d - 1) (X ^ d - 1 : ℂ[X]) ((d : ℂ[X]) * X ^ (d - 1)) r r) =
      ∏ r : Fin (d + (d - 1)), if (r : ℕ) < d - 1 then (-1 : ℂ) else (d : ℂ) := by
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    by_cases hr : (r : ℕ) < d - 1
    · rw [ite_eq_left hr, sylMatrix_apply_lt _ _ hr, ite_eq_left ⟨le_rfl, by omega⟩,
        Nat.sub_self, coeff_sub, coeff_X_pow, ite_eq_right (by omega), ← C_1, coeff_C,
        ite_eq_left rfl, zero_sub]
    · have hrge : d - 1 ≤ (r : ℕ) := not_lt.mp hr
      rw [ite_eq_right hr, sylMatrix_apply_ge _ _ hrge, ite_eq_left ⟨by omega, by omega⟩]
      have hidx : (r : ℕ) - ((r : ℕ) - (d - 1)) = d - 1 := by omega
      rw [hidx, ← C_eq_natCast, coeff_C_mul_X_pow, ite_eq_left rfl]
  rw [hprod]
  let p : Fin (d + (d - 1)) → Prop := fun r ↦ (r : ℕ) < d - 1
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ p]
  have hcard1 : (Finset.univ.filter p).card = d - 1 := by
    have heq : Finset.univ.filter p =
        (Finset.range (d - 1)).attach.map
          ⟨fun x ↦ ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩,
           fun x y h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, Subtype.exists, Finset.mem_range, p]
      constructor
      · intro hr; exact ⟨r.1, hr, Fin.ext rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ha
    rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]
  have hcard2 : (Finset.univ.filter (fun r ↦ ¬ p r)).card = d := by
    have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := p)
    rw [Finset.card_fin, hcard1] at hsum
    omega
  have hp1 : (∏ r ∈ Finset.univ.filter p,
      if (r : ℕ) < d - 1 then (-1 : ℂ) else (d : ℂ)) = (-1 : ℂ) ^ (d - 1) := by
    trans ∏ _ ∈ Finset.univ.filter p, (-1 : ℂ)
    · refine Finset.prod_congr rfl fun r hr ↦ ite_eq_left (Finset.mem_filter.mp hr).2
    · rw [Finset.prod_const, hcard1]
  have hp2 : (∏ r ∈ Finset.univ.filter (fun r ↦ ¬ p r),
      if (r : ℕ) < d - 1 then (-1 : ℂ) else (d : ℂ)) = (d : ℂ) ^ d := by
    trans ∏ _ ∈ Finset.univ.filter (fun r ↦ ¬ p r), (d : ℂ)
    · refine Finset.prod_congr rfl fun r hr ↦ ite_eq_right (Finset.mem_filter.mp hr).2
    · rw [Finset.prod_const, hcard2]
  rw [hp1, hp2]

private lemma derivative_X_pow_sub_one (d : ℕ) :
    (X ^ d - 1 : ℂ[X]).derivative = (d : ℂ[X]) * X ^ (d - 1) := by
  rw [derivative_sub, derivative_one, sub_zero, derivative_X_pow, C_eq_natCast]

/-- Evaluation of `Δ_d` on the coefficients of `x^d - 1` equals `(-1)^(d - 1) * d^d ≠ 0`. -/
theorem aeval_discrMvPoly_X_pow_sub_one {d : ℕ} (hd : 1 ≤ d) :
    MvPolynomial.aeval (coeffsOfPoly d (X ^ d - 1 : ℂ[X])) (discrMvPoly d) =
      (-1 : ℂ) ^ (d - 1) * (d : ℂ) ^ d := by
  have hdeg : (X ^ d - 1 : ℂ[X]).natDegree ≤ d :=
    (natDegree_sub_le _ _).trans (by simp)
  have hf : polyOfCoeffs d (coeffsOfPoly d (X ^ d - 1 : ℂ[X])) = (X ^ d - 1 : ℂ[X]) :=
    polyOfCoeffs_coeffsOfPoly hdeg
  have hres := sylResultant_deriv_eq_mul_discrMvPoly hd (coeffsOfPoly d (X ^ d - 1 : ℂ[X]))
  rw [hf, derivative_X_pow_sub_one, sylResultant_X_pow_sub_one_deriv hd] at hres
  have hlast : coeffsOfPoly d (X ^ d - 1 : ℂ[X]) (Fin.last d) = 1 := by
    rw [coeffsOfPoly_apply, Fin.val_last, coeff_sub, coeff_X_pow_self]
    have h1 : (1 : ℂ[X]).coeff d = 0 := by
      rw [← C_1, coeff_C]
      split_ifs with h
      · omega
      · rfl
    rw [h1, sub_zero]
  rw [hlast, one_mul] at hres
  exact hres.symm

/-- The degree-`d` universal discriminant polynomial `Δ_d` is nonzero. -/
theorem discrMvPoly_ne_zero (d : ℕ) : discrMvPoly d ≠ 0 := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp [discrMvPoly_zero]
  · have hd : 1 ≤ d := Nat.pos_of_ne_zero hd0
    intro hzero
    have heval := congrArg (MvPolynomial.aeval (coeffsOfPoly d (X ^ d - 1 : ℂ[X]))) hzero
    rw [map_zero, aeval_discrMvPoly_X_pow_sub_one hd] at heval
    have hpow : (-1 : ℂ) ^ (d - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hdC : (d : ℂ) ^ d ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hd0)
    exact (mul_ne_zero hpow hdC) heval

/-- The integer polynomial defining the discriminant locus `Σ_d`: `a_d * Δ_d(a_0, ..., a_d)`. -/
noncomputable def sigmaMvPoly (d : ℕ) : MvPolynomial (Fin (d + 1)) ℤ :=
  MvPolynomial.X (Fin.last d) * discrMvPoly d

/-- The discriminant hypersurface `Σ_d ⊂ ℂ^{d + 1}` of coefficient tuples `(γ_0, ..., γ_d)`
where `γ_d * Δ_d(γ_0, ..., γ_d) = 0`. -/
def sigmaSet (d : ℕ) : Set (Fin (d + 1) → ℂ) :=
  {γ | γ (Fin.last d) * MvPolynomial.aeval γ (discrMvPoly d) = 0}

lemma sigmaMvPoly_def (d : ℕ) :
    sigmaMvPoly d = MvPolynomial.X (Fin.last d) * discrMvPoly d := by
  rw [sigmaMvPoly]

lemma sigmaSet_def (d : ℕ) :
    sigmaSet d = {γ | γ (Fin.last d) * MvPolynomial.aeval γ (discrMvPoly d) = 0} := by
  rw [sigmaSet]

@[simp, grind =]
theorem mem_sigmaSet_iff (d : ℕ) (γ : Fin (d + 1) → ℂ) :
    γ ∈ sigmaSet d ↔ γ (Fin.last d) * MvPolynomial.aeval γ (discrMvPoly d) = 0 := by
  rw [sigmaSet_def, Set.mem_ofPred_eq]

theorem mem_sigmaSet_iff_aeval (d : ℕ) (γ : Fin (d + 1) → ℂ) :
    γ ∈ sigmaSet d ↔ MvPolynomial.aeval γ (sigmaMvPoly d) = 0 := by
  simp [sigmaMvPoly_def]

/-- The defining polynomial `a_d * Δ_d` of the discriminant locus `Σ_d` is nonzero. -/
theorem sigmaMvPoly_ne_zero (d : ℕ) : sigmaMvPoly d ≠ 0 :=
  mul_ne_zero (MvPolynomial.X_ne_zero (Fin.last d)) (discrMvPoly_ne_zero d)

/-- For every `d ≥ 1`, the cyclotomic polynomial `X ^ d - 1` lies outside the discriminant locus
`Σ_d`. -/
theorem coeffsOfPoly_X_pow_sub_one_notMem_sigmaSet {d : ℕ} (hd : 1 ≤ d) :
    coeffsOfPoly d (X ^ d - 1 : ℂ[X]) ∉ sigmaSet d := by
  rw [mem_sigmaSet_iff, aeval_discrMvPoly_X_pow_sub_one hd]
  have hlast : coeffsOfPoly d (X ^ d - 1 : ℂ[X]) (Fin.last d) = 1 := by
    rw [coeffsOfPoly_apply, Fin.val_last, coeff_sub, coeff_X_pow_self]
    have h1 : (1 : ℂ[X]).coeff d = 0 := by
      rw [← C_1, coeff_C]
      split_ifs with h <;> simp_all
    rw [h1, sub_zero]
  rw [hlast, one_mul]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num))
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))

end Discriminant

section DiscriminantLemma

/-- **Nonvanishing resultant implies no common complex root**: if `0 < d + e` (in particular
whenever `d, e ≥ 1`), `f.natDegree ≤ d`, `g.natDegree ≤ e`, and `Res_{d, e}(f, g) ≠ 0`, then `f`
and `g` have no common complex root. -/
theorem sylResultant_ne_zero_no_common_root {d e : ℕ} (hde : 0 < d + e)
    {f g : ℂ[X]} (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ e)
    (hres : sylResultant d e f g ≠ 0) :
    ¬ ∃ ζ : ℂ, f.eval ζ = 0 ∧ g.eval ζ = 0 := by
  rw [sylResultant_def] at hres
  let u : Fin (d + e) → ℂ := fun k ↦ if (k : ℕ) = 0 then 1 else 0
  let v : Fin (d + e) → ℂ := Matrix.vecMul u (sylMatrix d e f g)⁻¹
  have hv : Matrix.vecMul v (sylMatrix d e f g) = u := by
    have hu : IsUnit (sylMatrix d e f g).det := isUnit_iff_ne_zero.mpr hres
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hu, Matrix.vecMul_one]
  let α : Fin e → ℂ := fun i ↦ v ⟨(i : ℕ), by omega⟩
  let β : Fin d → ℂ := fun j ↦ v ⟨(j : ℕ) + e, by omega⟩
  have hrow : sylRowVec d e α β = v := by
    ext r
    by_cases hr : (r : ℕ) < e
    · simp [sylRowVec_apply_lt _ _ hr, α]
    · have hrge : e ≤ (r : ℕ) := not_lt.mp hr
      rw [sylRowVec_apply_ge _ _ hrge]
      dsimp [β]
      congr 1
      ext; simp; omega
  rw [← hrow, vecMul_sylMatrix_iff_poly_eq hf hg] at hv
  have hu_poly : (∑ k : Fin (d + e), C (u k) * X ^ (k : ℕ)) = 1 := by
    rw [Finset.sum_eq_single ⟨0, hde⟩]
    · simp [u]
    · intro k _ hk
      have hne : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
      simp [u, hne]
    · simp
  rw [hu_poly] at hv
  rintro ⟨ζ, hfζ, hgζ⟩
  have heval := congrArg (fun p : ℂ[X] ↦ p.eval ζ) hv
  simp only [eval_add, eval_mul, hfζ, hgζ, mul_zero, add_zero, eval_one] at heval
  exact zero_ne_one heval

private lemma discrSylMatrixPos_eval_last_zero {d : ℕ} (hd : 2 ≤ d) {γ : Fin (d + 1) → ℂ}
    (hlast : γ (Fin.last d) = 0) :
    MvPolynomial.aeval γ (discrMvPoly d) =
      (-1 : ℂ) ^ (d - 1) * γ ⟨d - 1, by omega⟩ *
        sylResultant (d - 1) (d - 2) (polyOfCoeffs d γ) (polyOfCoeffs d γ).derivative := by
  have hd1 : 1 ≤ d := by omega
  let φ : MvPolynomial (Fin (d + 1)) ℤ →+* ℂ :=
    MvPolynomial.eval₂Hom (Int.castRingHom ℂ) γ
  have hgen : (genPoly d).map φ = polyOfCoeffs d γ := by
    rw [genPoly, map_polyOfCoeffs]
    refine congrArg (polyOfCoeffs d) ?_
    ext i; simp [φ]
  have hderiv : ((genPoly d).derivative).map φ = (polyOfCoeffs d γ).derivative := by
    rw [← derivative_map, hgen]
  have hdet : MvPolynomial.aeval γ (discrMvPoly d) =
      (φ.mapMatrix (discrSylMatrixPos d hd1)).det := by
    rw [discrMvPoly, dite_eq_left hd1]
    simpa [φ, MvPolynomial.aeval_def, eq_intCast] using
      RingHom.map_det φ (discrSylMatrixPos d hd1)
  rw [hdet]
  let n := d + (d - 1)
  let c₁ : Fin n := ⟨2 * d - 3, by omega⟩
  let c₂ : Fin n := ⟨2 * d - 2, by omega⟩
  let M : Matrix (Fin n) (Fin n) ℂ := φ.mapMatrix (discrSylMatrixPos d hd1)
  have hc12 : c₁ ≠ c₂ := by
    intro h; have := congrArg Fin.val h; dsimp [c₁, c₂] at this; omega
  let γd1 : ℂ := γ ⟨d - 1, by omega⟩
  let M' : Matrix (Fin n) (Fin n) ℂ :=
    M.updateCol c₁ ((fun r ↦ M r c₁) + (-γd1) • (fun r ↦ M r c₂))
  have hM'det : M'.det = M.det := Matrix.det_updateCol_add_smul_self M hc12 (-γd1)
  rw [← hM'det]
  have hM_other : ∀ r' c' : Fin n, c' ≠ c₂ →
      M r' c' = sylMatrix d (d - 1) (polyOfCoeffs d γ) (polyOfCoeffs d γ).derivative r' c' := by
    intro r' c' hc'
    simp only [M, RingHom.mapMatrix_apply, Matrix.map_apply, discrSylMatrixPos]
    have hne : c' ≠ ⟨2 * d - 2, by omega⟩ := hc'
    rw [Matrix.updateCol_ne hne]
    have hsyl := congrArg (fun X ↦ X r' c')
      (sylMatrix_map φ d (d - 1) (genPoly d) (genPoly d).derivative)
    rw [hgen, hderiv] at hsyl
    exact hsyl.symm
  have hM_last : ∀ r : Fin n,
      M r c₂ = if (r : ℕ) + 2 = d then 1 else if (r : ℕ) + 2 = 2 * d then (d : ℂ) else 0 := by
    intro r
    simp only [M, RingHom.mapMatrix_apply, Matrix.map_apply, discrSylMatrixPos,
      Matrix.updateCol_self, c₂]
    split_ifs <;> simp
  have hM_penult : ∀ r : Fin n,
      M r c₁ = if (r : ℕ) + 2 = d then γd1
        else if (r : ℕ) + 2 = 2 * d then ((d - 1 : ℕ) : ℂ) * γd1 else 0 := by
    intro r
    rw [hM_other r c₁ hc12]
    have hc1v : (c₁ : ℕ) = 2 * d - 3 := rfl
    by_cases hr : (r : ℕ) < d - 1
    · rw [sylMatrix_apply_lt _ _ hr]
      by_cases h1 : (r : ℕ) + 2 = d
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
        have hidx : (c₁ : ℕ) - (r : ℕ) = d - 1 := by omega
        rw [hidx, coeff_polyOfCoeffs, dite_eq_left (by omega)]
      · have h2 : (r : ℕ) + 2 ≠ 2 * d := by omega
        rw [ite_eq_right h1, ite_eq_right h2]
        by_cases hcond : (r : ℕ) ≤ (c₁ : ℕ) ∧ (c₁ : ℕ) ≤ (r : ℕ) + d
        · rw [ite_eq_left hcond]
          have hidx : (c₁ : ℕ) - (r : ℕ) = d := by omega
          rw [hidx, coeff_polyOfCoeffs, dite_eq_left le_rfl]
          exact hlast
        · rw [ite_eq_right hcond]
    · have hrge : d - 1 ≤ (r : ℕ) := not_lt.mp hr
      rw [sylMatrix_apply_ge _ _ hrge]
      have h1 : (r : ℕ) + 2 ≠ d := by omega
      rw [ite_eq_right h1]
      by_cases h2 : (r : ℕ) + 2 = 2 * d
      · rw [ite_eq_left h2, ite_eq_left (by omega)]
        have hidx : (c₁ : ℕ) - ((r : ℕ) - (d - 1)) = d - 2 := by omega
        rw [hidx, coeff_derivative, coeff_polyOfCoeffs, dite_eq_left (by omega : d - 2 + 1 ≤ d)]
        have hsub : d - 2 + 1 = d - 1 := by omega
        simp only [hsub]
        rw [mul_comm]
        have hcast : ((d - 2 : ℕ) : ℂ) + 1 = ((d - 1 : ℕ) : ℂ) := by
          have := congrArg (Nat.cast (R := ℂ)) hsub
          simpa using this
        rw [hcast]
      · rw [ite_eq_right h2]
        by_cases hcond : (r : ℕ) - (d - 1) ≤ (c₁ : ℕ) ∧
            (c₁ : ℕ) ≤ (r : ℕ) - (d - 1) + (d - 1)
        · rw [ite_eq_left hcond]
          have hidx : (c₁ : ℕ) - ((r : ℕ) - (d - 1)) = d - 1 := by omega
          rw [hidx, coeff_derivative, coeff_polyOfCoeffs, dite_eq_left (by omega : d - 1 + 1 ≤ d)]
          have hsub : d - 1 + 1 = d := by omega
          have hfin : (⟨d - 1 + 1, Nat.lt_succ_of_le (by omega)⟩ : Fin (d + 1)) = Fin.last d :=
            Fin.ext hsub
          rw [hfin, hlast, zero_mul]
        · rw [ite_eq_right hcond]
  let rLast : Fin n := ⟨2 * d - 2, by omega⟩
  have hM'_penult : ∀ r : Fin n,
      M' r c₁ = if r = rLast then -γd1 else 0 := by
    intro r
    have hupd : M' r c₁ = M r c₁ + (-γd1) * M r c₂ := by
      simp [M', Matrix.updateCol_self]
    rw [hupd, hM_penult r, hM_last r]
    by_cases hr1 : (r : ℕ) + 2 = d
    · have hne : r ≠ rLast := fun h ↦ by
        have := congrArg Fin.val h; dsimp [rLast] at this; omega
      rw [ite_eq_left hr1, ite_eq_left hr1, ite_eq_right hne]
      ring
    · by_cases hr2 : (r : ℕ) + 2 = 2 * d
      · have heq : r = rLast := Fin.ext (by dsimp [rLast]; omega)
        rw [ite_eq_right hr1, ite_eq_left hr2, ite_eq_right hr1, ite_eq_left hr2, ite_eq_left heq]
        have hcast : ((d - 1 : ℕ) : ℂ) = (d : ℂ) - 1 := by
          rw [Nat.cast_sub hd1, Nat.cast_one]
        rw [hcast]
        ring
      · have hne : r ≠ rLast := fun h ↦ by
          have := congrArg Fin.val h; dsimp [rLast] at this; omega
        rw [ite_eq_right hr1, ite_eq_right hr2, ite_eq_right hr1, ite_eq_right hr2,
          ite_eq_right hne]
        ring
  have hn_eq : n = (2 * d - 2) + 1 := by omega
  let e₀ : Fin n ≃ Fin ((2 * d - 2) + 1) := finCongr hn_eq
  rw [← Matrix.det_reindex_self e₀]
  let A := M'.reindex e₀ e₀
  have hc₁_e₀ : e₀ c₁ = ⟨2 * d - 3, by omega⟩ := by ext; rfl
  have hc₂_e₀ : e₀ c₂ = Fin.last (2 * d - 2) := by ext; simp [e₀, c₂]
  have hrLast_e₀ : e₀ rLast = Fin.last (2 * d - 2) := by ext; simp [e₀, rLast]
  rw [Matrix.det_succ_column A (e₀ c₁)]
  rw [Finset.sum_eq_single (Fin.last (2 * d - 2))]
  · have hA_entry : A (Fin.last (2 * d - 2)) (e₀ c₁) = -γd1 := by
      have hsymm : e₀.symm (Fin.last (2 * d - 2)) = rLast := by
        rw [← hrLast_e₀, Equiv.symm_apply_apply]
      simp only [A, Matrix.reindex_apply, Matrix.submatrix_apply, hsymm, Equiv.symm_apply_apply]
      rw [hM'_penult rLast, ite_eq_left rfl]
    have hsign1 : (-1 : ℂ) ^ ((Fin.last (2 * d - 2) : ℕ) + (e₀ c₁ : ℕ)) = -1 := by
      rw [Fin.val_last, hc₁_e₀]
      have hodd : Odd (2 * d - 2 + (2 * d - 3)) := ⟨2 * d - 3, by omega⟩
      exact hodd.neg_one_pow
    rw [hA_entry, hsign1]
    have h2d_eq : 2 * d - 2 = (2 * d - 3) + 1 := by omega
    let e₁ : Fin (2 * d - 2) ≃ Fin ((2 * d - 3) + 1) := finCongr h2d_eq
    let B : Matrix (Fin ((2 * d - 3) + 1)) (Fin ((2 * d - 3) + 1)) ℂ :=
      (A.submatrix (Fin.last (2 * d - 2)).succAbove (e₀ c₁).succAbove).reindex e₁ e₁
    rw [← Matrix.det_reindex_self e₁]
    change (-1) * (-γd1) * B.det = _
    have hB_last : ∀ i : Fin ((2 * d - 3) + 1),
        B i (Fin.last (2 * d - 3)) = if (i : ℕ) + 2 = d then 1 else 0 := by
      intro i
      have hrow_val : ((Fin.last (2 * d - 2)).succAbove (e₁.symm i) : ℕ) = (i : ℕ) := by
        rw [Fin.succAbove_last]
        rfl
      have hcol_le : e₀ c₁ ≤ (e₁.symm (Fin.last (2 * d - 3))).castSucc := by
        change (e₀ c₁ : ℕ) ≤ ((e₁.symm (Fin.last (2 * d - 3))).castSucc : ℕ)
        rw [hc₁_e₀, Fin.val_castSucc]
        simp [e₁]
      have hcol_eq :
          (e₀ c₁).succAbove (e₁.symm (Fin.last (2 * d - 3))) = Fin.last (2 * d - 2) := by
        rw [Fin.succAbove_of_le_castSucc _ _ hcol_le]
        ext
        simp [e₁]
        omega
      have hcol_val : (e₀ c₁).succAbove (e₁.symm (Fin.last (2 * d - 3))) = e₀ c₂ := by
        rw [hcol_eq, hc₂_e₀]
      simp only [B, Matrix.reindex_apply, Matrix.submatrix_apply, hcol_val, A, M',
        Matrix.updateCol_ne hc12.symm, Equiv.symm_apply_apply]
      have hval : (e₀.symm ((Fin.last (2 * d - 2)).succAbove (e₁.symm i)) : ℕ) = (i : ℕ) := by
        simpa [e₀] using hrow_val
      rw [hM_last, hval]
      have hne : (i : ℕ) + 2 ≠ 2 * d := by
        have := i.isLt
        omega
      rw [ite_eq_right hne]
    rw [Matrix.det_succ_column B (Fin.last (2 * d - 3))]
    let i₀ : Fin ((2 * d - 3) + 1) := ⟨d - 2, by omega⟩
    rw [Finset.sum_eq_single i₀]
    · have hBi0 : B i₀ (Fin.last (2 * d - 3)) = 1 := by
        rw [hB_last, ite_eq_left (by dsimp [i₀]; omega)]
      have hsign2 : (-1 : ℂ) ^ ((i₀ : ℕ) + (Fin.last (2 * d - 3) : ℕ)) = (-1) ^ (d - 1) := by
        rw [Fin.val_last]
        have heq : (i₀ : ℕ) + (2 * d - 3) = (d - 1) + 2 * (d - 2) := by
          dsimp [i₀]; omega
        rw [heq, pow_add, pow_mul]
        norm_num
      rw [hBi0, hsign2, mul_one]
      have hsub_eq :
          B.submatrix i₀.succAbove (Fin.last (2 * d - 3)).succAbove =
            (sylMatrix (d - 1) (d - 2) (polyOfCoeffs d γ)
              (polyOfCoeffs d γ).derivative).reindex
              (finCongr (by omega : (d - 1) + (d - 2) = 2 * d - 3))
              (finCongr (by omega : (d - 1) + (d - 2) = 2 * d - 3)) := by
        ext r c
        have hr1 : ((e₁.symm (i₀.succAbove r)) : ℕ) =
            if (r : ℕ) < d - 2 then (r : ℕ) else (r : ℕ) + 1 := by
          by_cases hrlt : (r : ℕ) < d - 2
          · rw [ite_eq_left hrlt]
            have hlt : r.castSucc < i₀ := by
              change (r : ℕ) < d - 2
              exact hrlt
            rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
            simp [e₁]
          · rw [ite_eq_right hrlt]
            have hle : i₀ ≤ r.castSucc := by
              change d - 2 ≤ (r : ℕ)
              exact not_lt.mp hrlt
            rw [Fin.succAbove_of_le_castSucc _ _ hle]
            simp [e₁]
        have hr_orig :
            (e₀.symm ((Fin.last (2 * d - 2)).succAbove (e₁.symm (i₀.succAbove r))) : ℕ) =
            if (r : ℕ) < d - 2 then (r : ℕ) else (r : ℕ) + 1 := by
          rw [Fin.succAbove_last]
          simpa [e₀] using hr1
        have hc_orig :
            (e₀.symm ((e₀ c₁).succAbove (e₁.symm ((Fin.last (2 * d - 3)).succAbove c))) : ℕ) =
            (c : ℕ) := by
          rw [Fin.succAbove_last]
          have hclt : (e₁.symm c.castSucc).castSucc < e₀ c₁ := by
            change ((e₁.symm c.castSucc).castSucc : ℕ) < (e₀ c₁ : ℕ)
            rw [hc₁_e₀, Fin.val_castSucc]
            simp [e₁]
          rw [Fin.succAbove_of_castSucc_lt _ _ hclt]
          simp [e₀, e₁]
        have hc_ne1 :
            e₀.symm ((e₀ c₁).succAbove (e₁.symm ((Fin.last (2 * d - 3)).succAbove c))) ≠ c₁ := by
          intro h
          have hv := congrArg Fin.val h
          rw [hc_orig] at hv
          have := c.isLt
          dsimp [c₁] at hv
          omega
        have hc_ne2 :
            e₀.symm ((e₀ c₁).succAbove (e₁.symm ((Fin.last (2 * d - 3)).succAbove c))) ≠ c₂ := by
          intro h
          have hv := congrArg Fin.val h
          rw [hc_orig] at hv
          have := c.isLt
          dsimp [c₂] at hv
          omega
        simp only [B, Matrix.submatrix_apply, Matrix.reindex_apply, A, M',
          Matrix.updateCol_ne hc_ne1]
        rw [hM_other _ _ hc_ne2]
        have hr_lt : (r : ℕ) < d - 2 ↔
            (e₀.symm ((Fin.last (2 * d - 2)).succAbove (e₁.symm (i₀.succAbove r))) : ℕ) <
              d - 1 := by
          rw [hr_orig]
          split_ifs <;> omega
        by_cases hrc : (r : ℕ) < d - 2
        · have hr' :
              (e₀.symm ((Fin.last (2 * d - 2)).succAbove (e₁.symm (i₀.succAbove r))) : ℕ) <
                d - 1 := hr_lt.mp hrc
          have hrc' : ((finCongr (by omega : (d - 1) + (d - 2) = 2 * d - 3)).symm r : ℕ) < d - 2 :=
            by simpa using hrc
          rw [sylMatrix_apply_lt _ _ hr', sylMatrix_apply_lt _ _ hrc']
          simp only [finCongr_symm, finCongr_apply, Fin.val_cast]
          rw [hr_orig, hc_orig, ite_eq_left hrc]
          by_cases h1 : (r : ℕ) ≤ (c : ℕ) ∧ (c : ℕ) ≤ (r : ℕ) + d
          · by_cases h2 : (r : ℕ) ≤ (c : ℕ) ∧ (c : ℕ) ≤ (r : ℕ) + (d - 1)
            · rw [ite_eq_left h1, ite_eq_left h2]
            · rw [ite_eq_left h1, ite_eq_right h2]
              have hidx : (c : ℕ) - (r : ℕ) = d := by omega
              rw [hidx, coeff_polyOfCoeffs, dite_eq_left le_rfl]
              exact hlast
          · have h2 : ¬ ((r : ℕ) ≤ (c : ℕ) ∧ (c : ℕ) ≤ (r : ℕ) + (d - 1)) := by omega
            rw [ite_eq_right h1, ite_eq_right h2]
        · have hr_ge : d - 2 ≤ (r : ℕ) := not_lt.mp hrc
          have hr' : d - 1 ≤
              (e₀.symm ((Fin.last (2 * d - 2)).succAbove (e₁.symm (i₀.succAbove r))) : ℕ) := by
            rw [hr_orig, ite_eq_right hrc]; omega
          have hr_ge' :
              d - 2 ≤ ((finCongr (by omega : (d - 1) + (d - 2) = 2 * d - 3)).symm r : ℕ) := by
            simpa using hr_ge
          rw [sylMatrix_apply_ge _ _ hr', sylMatrix_apply_ge _ _ hr_ge']
          simp only [finCongr_symm, finCongr_apply, Fin.val_cast]
          rw [hr_orig, hc_orig, ite_eq_right hrc]
          have hsub_idx : (r : ℕ) + 1 - (d - 1) = (r : ℕ) - (d - 2) := by omega
          rw [hsub_idx]
          by_cases h1 : (r : ℕ) - (d - 2) ≤ (c : ℕ) ∧
              (c : ℕ) ≤ (r : ℕ) - (d - 2) + (d - 1)
          · by_cases h2 : (r : ℕ) - (d - 2) ≤ (c : ℕ) ∧
                (c : ℕ) ≤ (r : ℕ) - (d - 2) + (d - 2)
            · rw [ite_eq_left h1, ite_eq_left h2]
            · rw [ite_eq_left h1, ite_eq_right h2]
              have hidx : (c : ℕ) - ((r : ℕ) - (d - 2)) = d - 1 := by omega
              rw [hidx, coeff_derivative, coeff_polyOfCoeffs,
                dite_eq_left (by omega : d - 1 + 1 ≤ d)]
              have hfin : (⟨d - 1 + 1, Nat.lt_succ_of_le (by omega)⟩ : Fin (d + 1)) =
                  Fin.last d := Fin.ext (by simp; omega)
              rw [hfin, hlast, zero_mul]
          · have h2 : ¬ ((r : ℕ) - (d - 2) ≤ (c : ℕ) ∧
                (c : ℕ) ≤ (r : ℕ) - (d - 2) + (d - 2)) := by omega
            rw [ite_eq_right h1, ite_eq_right h2]
      rw [hsub_eq, Matrix.det_reindex_self, sylResultant_def]
      ring
    · intro i _ hi
      have hne : (i : ℕ) + 2 ≠ d := by
        intro h
        apply hi
        ext; dsimp [i₀]; omega
      simp [hB_last i, hne]
    · simp
  · intro j _ hj
    have hj' : e₀.symm j ≠ rLast := by
      intro h
      apply hj
      have := congrArg e₀ h
      rwa [Equiv.apply_symm_apply, hrLast_e₀] at this
    have hzero : A j (e₀ c₁) = 0 := by
      simp only [A, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
      rw [hM'_penult (e₀.symm j), ite_eq_right hj']
    simp [hzero]
  · simp

/-- **Nonvanishing discriminant implies simple roots (`d ≥ 2`)**: for `d ≥ 2` and any
`γ : Fin (d + 1) → ℂ`, if `Δ_d(γ_0, ..., γ_d) ≠ 0`, then `polyOfCoeffs d γ ≠ 0` and every
complex root of `polyOfCoeffs d γ` is non-degenerate (has multiplicity `1`). -/
theorem discrMvPoly_ne_zero_all_roots_nonDegenerate {d : ℕ} (hd : 2 ≤ d)
    {γ : Fin (d + 1) → ℂ} (hΔ : MvPolynomial.aeval γ (discrMvPoly d) ≠ 0) :
    polyOfCoeffs d γ ≠ 0 ∧
      ∀ ζ : ℂ, (polyOfCoeffs d γ).IsRoot ζ → IsNonDegenerateRoot (polyOfCoeffs d γ) ζ := by
  set f := polyOfCoeffs d γ
  by_cases hlast : γ (Fin.last d) = 0
  · have hfac := discrSylMatrixPos_eval_last_zero hd hlast
    rw [hfac] at hΔ
    have hγd1 : γ ⟨d - 1, by omega⟩ ≠ 0 := by
      intro h0
      apply hΔ
      rw [h0, mul_zero, zero_mul]
    have hres : sylResultant (d - 1) (d - 2) f f.derivative ≠ 0 := by
      intro h0
      apply hΔ
      rw [h0, mul_zero]
    have hdegf : f.natDegree ≤ d - 1 := by
      refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
      rw [coeff_polyOfCoeffs]
      split_ifs with hk'
      · have hkeq : k = d := by omega
        subst hkeq
        exact hlast
      · rfl
    have hfne : f ≠ 0 := by
      intro hf0
      have hc := congrArg (fun p : ℂ[X] ↦ p.coeff (d - 1)) hf0
      simp only [f, coeff_polyOfCoeffs, coeff_zero] at hc
      rw [dite_eq_left (by omega : d - 1 ≤ d)] at hc
      exact hγd1 hc
    refine ⟨hfne, fun ζ hζ ↦ isNonDegenerateRoot_iff.mpr ⟨hζ, ?_⟩⟩
    rcases eq_or_ne d 2 with rfl | hd3
    · have hderiv : f.derivative = C (γ ⟨1, by omega⟩) := by
        have h1 : f = C (γ ⟨0, by omega⟩) + C (γ ⟨1, by omega⟩) * X := by
          ext k
          rcases k with _ | _ | k
          · simp [f]
          · simp [f]
          · by_cases hk0 : k = 0
            · subst hk0
              have hval : (polyOfCoeffs 2 γ).coeff 2 = γ (Fin.last 2) := by
                rw [coeff_polyOfCoeffs, dite_eq_left le_rfl]
                rfl
              have hrhs : (C (γ ⟨0, by omega⟩) + C (γ ⟨1, by omega⟩) * X).coeff 2 = 0 := by
                simp
              change (polyOfCoeffs 2 γ).coeff 2 =
                (C (γ ⟨0, by omega⟩) + C (γ ⟨1, by omega⟩) * X).coeff 2
              rw [hval, hlast, hrhs]
            · have hgt : ¬ k + 2 ≤ 2 := by omega
              simp [f, hgt]
        rw [h1, derivative_add, derivative_C, zero_add, derivative_C_mul_X]
      rw [hderiv, eval_C]
      exact hγd1
    · have hdegg : f.derivative.natDegree ≤ d - 2 :=
        (natDegree_derivative_le f).trans (Nat.sub_le_sub_right hdegf 1)
      have hno := sylResultant_ne_zero_no_common_root (by omega : 0 < (d - 1) + (d - 2))
        hdegf hdegg hres
      intro hderiv0
      exact hno ⟨ζ, hζ, hderiv0⟩
  · have hdegf : f.natDegree = d := natDegree_polyOfCoeffs_eq hlast
    have hfne : f ≠ 0 := fun hf0 ↦ by
      rw [hf0, natDegree_zero] at hdegf
      omega
    have hres : sylResultant d (d - 1) f f.derivative ≠ 0 := by
      rw [sylResultant_deriv_eq_mul_discrMvPoly (by omega) γ]
      exact mul_ne_zero hlast hΔ
    have hdegg : f.derivative.natDegree ≤ d - 1 :=
      (natDegree_derivative_le f).trans (by rw [hdegf])
    have hno := sylResultant_ne_zero_no_common_root (by omega : 0 < d + (d - 1))
      (le_of_eq hdegf) hdegg hres
    refine ⟨hfne, fun ζ hζ ↦ isNonDegenerateRoot_iff.mpr ⟨hζ, ?_⟩⟩
    intro hderiv0
    exact hno ⟨ζ, hζ, hderiv0⟩

/-- If `d ≥ 1` and `γ ∉ Σ_d`, then `polyOfCoeffs d γ` has degree `d` and every complex root of
`polyOfCoeffs d γ` is non-degenerate (has multiplicity `1`). -/
theorem notMem_sigmaSet_all_roots_nonDegenerate {d : ℕ} (hd : 1 ≤ d) {γ : Fin (d + 1) → ℂ}
    (hγ : γ ∉ sigmaSet d) :
    (polyOfCoeffs d γ).natDegree = d ∧
      ∀ ζ : ℂ, (polyOfCoeffs d γ).IsRoot ζ → IsNonDegenerateRoot (polyOfCoeffs d γ) ζ := by
  rw [mem_sigmaSet_iff, mul_eq_zero, not_or] at hγ
  refine ⟨natDegree_polyOfCoeffs_eq hγ.1, fun ζ hζ ↦ ?_⟩
  rcases eq_or_ne d 1 with rfl | hd2
  · have h1 : polyOfCoeffs 1 γ = C (γ 0) + C (γ 1) * X := by
      ext k
      rcases k with _ | _ | k <;> simp
    refine isNonDegenerateRoot_iff.mpr ⟨hζ, ?_⟩
    rw [h1, derivative_add, derivative_C, zero_add, derivative_C_mul_X, eval_C]
    exact hγ.1
  · exact (discrMvPoly_ne_zero_all_roots_nonDegenerate (by omega) hγ.2).2 ζ hζ

end DiscriminantLemma

section WeakFTA

/-- **Weak Fundamental Theorem of Algebra over an arbitrary field**: a nonzero polynomial `f`
over a field `F` has finitely many distinct roots in `F`, at most `f.natDegree` in number. -/
theorem finite_roots_card_le_natDegree_field {F : Type*} [Field F] {f : F[X]} (hf : f ≠ 0) :
    {ζ : F | f.IsRoot ζ}.Finite ∧ Nat.card {ζ : F | f.IsRoot ζ} ≤ f.natDegree := by
  classical
  have hfin : {ζ : F | f.IsRoot ζ}.Finite := f.finite_setOfPred_isRoot hf
  refine ⟨hfin, ?_⟩
  have hcoe : {ζ : F | f.IsRoot ζ} = (f.roots.toFinset : Set F) := by
    ext ζ
    simp [mem_roots hf]
  rw [hcoe, Nat.card_eq_fintype_card]
  simpa using (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' f)

/-- **Weak Fundamental Theorem of Algebra**: a complex polynomial `f` of degree `d ≥ 1` has
finitely many distinct complex roots, at most `d` in number. -/
theorem finite_roots_card_le_natDegree {f : ℂ[X]} {d : ℕ} (hd : 1 ≤ d) (hdeg : f.natDegree = d) :
    {ζ : ℂ | f.IsRoot ζ}.Finite ∧ Nat.card {ζ : ℂ | f.IsRoot ζ} ≤ d := by
  have hf : f ≠ 0 := fun hf0 ↦ by
    rw [hf0, natDegree_zero] at hdeg
    omega
  simpa [hdeg] using finite_roots_card_le_natDegree_field hf

/-- A complex polynomial `f` of degree `d` has at most `d` distinct elements in
`f.roots.toFinset`. -/
theorem roots_toFinset_card_le_natDegree {f : ℂ[X]} {d : ℕ} (hdeg : f.natDegree = d) :
    f.roots.toFinset.card ≤ d := by
  classical
  rw [← hdeg]
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' f)

end WeakFTA

end Papers.arxiv_2406_12198
