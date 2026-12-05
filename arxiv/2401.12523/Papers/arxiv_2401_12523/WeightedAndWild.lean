module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge A. C. Huarcaya, Joe Palacios, "On
   polynomial automorphisms of Nagata type", arXiv:2401.12523, https://arxiv.org/abs/2401.12523.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12523.NagataMap
public import PaperLib.AlgebraicGeometry.Surface.AffineSurfaceFibration.WildAutomorphism
public import PaperLib.Analysis.Analytic.GlobalLojasiewicz.Exponent

import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.RingTheory.MvPolynomial.Dominant

/-!
# Weighted Initial Forms and Wild Nagata Automorphisms

This module formalizes weighted degrees and initial forms for Nagata polynomial maps and
automorphisms over characteristic-zero fields, including the exact degree formula `2 * deg φ + 1`
for `nagataInvMap φ`, the wildness criterion for Nagata automorphisms whose top homogeneous form
depends on the first two variables, the weighted-to-homogeneous correspondence for
`p(x z + y^2, z)`, the counterexample comparing ordinary and `(2, 1)`-weighted initial forms, and
wildness of the classical Nagata automorphism and higher-power Nagata families.

Definition 2, the inverse degree formula `2 * φ.totalDegree + 1`, Lemma 2, and Example 1 are proved
under standard Lean axioms. The wildness theorems (Proposition 3, Corollary 1, classical Nagata
wildness, and Examples 2–3) additionally use the `PaperLib` megatheorem
`MvPolynomial.not_mem_tameSubgroup_of_weightInitialForm` (Shestakov–Umirbaev wildness criterion).

## Main declarations

- `Papers.arxiv_2401_12523.weightInitialForm_one_eq_homogeneousComponent`,
  `Papers.arxiv_2401_12523.weightInitialForm_eq_self_iff_isWeightedHomogeneous`,
  `Papers.arxiv_2401_12523.weightInitialForm_one_eq_self_iff_isHomogeneous`: bridge lemmas
  linking `MvPolynomial.weightInitialForm`, `MvPolynomial.weightedTotalDegree`, and
  `MvPolynomial.IsWeightedHomogeneous`.
- `Papers.arxiv_2401_12523.totalDegree_nagataMap_zero`,
  `Papers.arxiv_2401_12523.polyMapDeg_nagataMap`,
  `Papers.arxiv_2401_12523.totalDegree_nagataInvMap_zero`,
  `Papers.arxiv_2401_12523.polyMapDeg_nagataInvMap`: exact degree `2 * φ.totalDegree + 1` for
  `nagataMap φ` and `nagataInvMap φ` over any integral domain.
- `Papers.arxiv_2401_12523.not_mem_tameSubgroup_of_pderiv_weightInitialForm`: wildness of any
  Nagata automorphism whose top homogeneous form has a nonzero partial derivative in `X 0` or
  `X 1`.
- `Papers.arxiv_2401_12523.algebraicIndependent_nagataCoords`,
  `Papers.arxiv_2401_12523.totalDegree_aeval_nagataCoords`,
  `Papers.arxiv_2401_12523.weightInitialForm_aeval_nagataCoords`,
  `Papers.arxiv_2401_12523.isHomogeneous_aeval_nagataCoords`: algebraic independence and
  `(2, 1)`-weighted degree and initial-form correspondence for substitutions along
  `(X 0 * X 2 + X 1 ^ 2, X 2)`.
- `Papers.arxiv_2401_12523.exwwPoly`,
  `Papers.arxiv_2401_12523.weightedTotalDegree_exwwPoly`,
  `Papers.arxiv_2401_12523.weightInitialForm_weighted_exwwPoly`,
  `Papers.arxiv_2401_12523.weightInitialForm_one_aeval_exwwPoly_ne`: explicit polynomial
  showing ordinary initial forms do not commute with substitution along
  `(X 0 * X 2 + X 1 ^ 2, X 2)`.
- `Papers.arxiv_2401_12523.not_mem_tameSubgroup_nagataAlgEquiv_of_pderiv_ne_zero`,
  `Papers.arxiv_2401_12523.not_mem_tameSubgroup_nagataAlgEquiv_X_zero_pow`,
  `Papers.arxiv_2401_12523.classicalNagataAlgEquiv`,
  `Papers.arxiv_2401_12523.classicalNagataAlgEquiv_not_mem_tameSubgroup`,
  `Papers.arxiv_2401_12523.not_mem_tameSubgroup_nagataAlgEquiv_exwwPoly`: wildness criterion for
  `nagataAlgEquiv p`, wildness of the power family `(X 0 * X 2 + X 1 ^ 2)^n` (`n ≥ 1`), wildness of
  the classical Nagata automorphism, and wildness for `exwwPoly`.

## Source correspondence

- `article.tex` (Section 1 `\eqref{nagaut}`, Section 2 Definition 2
  through Example 3, and inverse degree `2 \deg \varphi + 1` in the Łojasiewicz exponent proof):
  - Definition 2: `weightInitialForm_one_eq_homogeneousComponent`,
    `weightInitialForm_eq_self_iff_isWeightedHomogeneous`,
    `weightInitialForm_eq_self_iff_exists_isWeightedHomogeneous`,
    `weightInitialForm_one_eq_self_iff_isHomogeneous`, `totalDegree_weightInitialForm_one`.
  - Inverse degree `2 \deg \varphi + 1`: `totalDegree_nagataMap_zero`, `polyMapDeg_nagataMap`,
    `totalDegree_nagataInvMap_zero`, `polyMapDeg_nagataInvMap`.
  - Proposition 3: `not_mem_tameSubgroup_of_pderiv_weightInitialForm`.
  - Lemma 2: `algebraicIndependent_nagataCoords`,
    `totalDegree_aeval_nagataCoords`, `weightInitialForm_aeval_nagataCoords`,
    `isHomogeneous_aeval_nagataCoords`.
  - Example 1: `exwwPoly`, `weightedTotalDegree_exwwPoly`,
    `weightInitialForm_weighted_exwwPoly`, `weightInitialForm_one_exwwPoly`,
    `weightInitialForm_one_aeval_exwwPoly_ne`.
  - Corollary 1: `not_mem_tameSubgroup_nagataAlgEquiv_of_pderiv_ne_zero`.
  - Example 2 and `\eqref{nagaut}`: `not_mem_tameSubgroup_nagataAlgEquiv_X_zero_pow`,
    `classicalNagataAlgEquiv`, `classicalNagataAlgEquiv_not_mem_tameSubgroup`.
  - Example 3: `not_mem_tameSubgroup_nagataAlgEquiv_exwwPoly`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_12523

open MvPolynomial PaperLib

section WeightedDegreeAndInvDegree

/-- For unit weights `1`, `MvPolynomial.weightInitialForm 1 h` equals the top homogeneous
component `MvPolynomial.homogeneousComponent h.totalDegree h`. -/
theorem weightInitialForm_one_eq_homogeneousComponent {R σ : Type*} [CommSemiring R]
    (h : MvPolynomial σ R) :
    MvPolynomial.weightInitialForm (1 : σ → ℕ) h =
      MvPolynomial.homogeneousComponent h.totalDegree h := by
  rw [MvPolynomial.weightInitialForm_def, MvPolynomial.weightedTotalDegree_one]
  rfl

/-- A multivariate polynomial equals its `w`-initial form if and only if it is `w`-weighted
homogeneous of degree `h.weightedTotalDegree w`. -/
theorem weightInitialForm_eq_self_iff_isWeightedHomogeneous {R σ : Type*} [CommSemiring R]
    (w : σ → ℕ) (h : MvPolynomial σ R) :
    MvPolynomial.weightInitialForm w h = h ↔
      h.IsWeightedHomogeneous w (h.weightedTotalDegree w) := by
  refine ⟨fun heq ↦ ?_, fun hhom ↦ hhom.weightInitialForm w⟩
  have hw := MvPolynomial.isWeightedHomogeneous_weightInitialForm w h
  rwa [heq] at hw

/-- A multivariate polynomial equals its `w`-initial form if and only if it is `w`-weighted
homogeneous of some degree `d : ℕ`. -/
theorem weightInitialForm_eq_self_iff_exists_isWeightedHomogeneous {R σ : Type*} [CommSemiring R]
    (w : σ → ℕ) (h : MvPolynomial σ R) :
    MvPolynomial.weightInitialForm w h = h ↔ ∃ d : ℕ, h.IsWeightedHomogeneous w d :=
  ⟨fun heq ↦ ⟨h.weightedTotalDegree w,
      (weightInitialForm_eq_self_iff_isWeightedHomogeneous w h).mp heq⟩,
    fun ⟨_, hhom⟩ ↦ hhom.weightInitialForm w⟩

/-- A multivariate polynomial equals its unit-weight initial form `weightInitialForm 1 h` if and
only if it is homogeneous of degree `h.totalDegree`. -/
theorem weightInitialForm_one_eq_self_iff_isHomogeneous {R σ : Type*} [CommSemiring R]
    (h : MvPolynomial σ R) :
    MvPolynomial.weightInitialForm (1 : σ → ℕ) h = h ↔ h.IsHomogeneous h.totalDegree := by
  rw [weightInitialForm_eq_self_iff_isWeightedHomogeneous, MvPolynomial.weightedTotalDegree_one]
  rfl

/-- Taking the unit-weight initial form preserves `totalDegree`. -/
@[simp]
theorem totalDegree_weightInitialForm_one {R σ : Type*} [CommSemiring R]
    (h : MvPolynomial σ R) :
    (MvPolynomial.weightInitialForm (1 : σ → ℕ) h).totalDegree = h.totalDegree := by
  rw [← MvPolynomial.weightedTotalDegree_one, ← MvPolynomial.weightedTotalDegree_one]
  exact MvPolynomial.weightedTotalDegree_weightInitialForm (1 : σ → ℕ) h

private lemma totalDegree_neg_eq {R σ : Type*} [CommRing R] (p : MvPolynomial σ R) :
    (-p).totalDegree = p.totalDegree := by
  simp only [MvPolynomial.totalDegree, MvPolynomial.support_neg]

private lemma totalDegree_add_of_lt {R σ : Type*} [CommSemiring R] {p q : MvPolynomial σ R}
    (hlt : p.totalDegree < q.totalDegree) :
    (p + q).totalDegree = q.totalDegree := by
  refine le_antisymm ((MvPolynomial.totalDegree_add p q).trans (max_le hlt.le le_rfl)) ?_
  have hlt' : p.weightedTotalDegree (1 : σ → ℕ) < q.weightedTotalDegree (1 : σ → ℕ) := by
    simpa [MvPolynomial.weightedTotalDegree_one] using hlt
  have hwi := MvPolynomial.weightInitialForm_add_of_lt (1 : σ → ℕ) hlt'
  have hdeg := congrArg (fun r : MvPolynomial σ R ↦ r.totalDegree) hwi
  simpa [totalDegree_weightInitialForm_one] using hdeg.symm.le

private lemma totalDegree_C_mul_X_le {R σ : Type*} [CommSemiring R] (r : R) (i : σ) :
    (MvPolynomial.C r * X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  rcases subsingleton_or_nontrivial R with _ | _
  · simp [Subsingleton.elim (X i : MvPolynomial σ R) 0]
  · simp

/-- When `1 ≤ φ.totalDegree` over an integral domain `R`, the unit-weight initial form of
`nagataMap φ 0` is `-X 2 * (weightInitialForm 1 φ) ^ 2`. -/
theorem weightInitialForm_one_nagataMap_zero {R : Type*} [CommRing R] [IsDomain R]
    {φ : MvPolynomial (Fin 3) R} (hφ : 1 ≤ φ.totalDegree) :
    MvPolynomial.weightInitialForm (1 : Fin 3 → ℕ) (nagataMap φ 0) =
      -X 2 * MvPolynomial.weightInitialForm (1 : Fin 3 → ℕ) φ ^ 2 := by
  have hφ0 : φ ≠ 0 := by
    intro h0
    simp [h0] at hφ
  have hx2 : (X 2 : MvPolynomial (Fin 3) R) ≠ 0 := MvPolynomial.X_ne_zero 2
  have hφ2 : φ ^ 2 ≠ 0 := pow_ne_zero 2 hφ0
  have hlow : (X 0 - 2 * X 1 * φ : MvPolynomial (Fin 3) R).totalDegree ≤ φ.totalDegree + 1 := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_X (0 : Fin 3)).le.trans (by omega)
    · have h2x1 : (2 * X 1 : MvPolynomial (Fin 3) R) = MvPolynomial.C (2 : R) * X 1 := by
        rw [map_ofNat]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [h2x1]
      exact (Nat.add_le_add_right (totalDegree_C_mul_X_le (2 : R) 1) _).trans (by omega)
  have hhi : (- (X 2 * φ ^ 2) : MvPolynomial (Fin 3) R).totalDegree = 2 * φ.totalDegree + 1 := by
    rw [totalDegree_neg_eq, MvPolynomial.totalDegree_mul_of_isDomain hx2 hφ2,
      MvPolynomial.totalDegree_X, sq, MvPolynomial.totalDegree_mul_of_isDomain hφ0 hφ0]
    omega
  have hlt : (X 0 - 2 * X 1 * φ : MvPolynomial (Fin 3) R).weightedTotalDegree (1 : Fin 3 → ℕ) <
      (- (X 2 * φ ^ 2) : MvPolynomial (Fin 3) R).weightedTotalDegree (1 : Fin 3 → ℕ) := by
    rw [MvPolynomial.weightedTotalDegree_one, MvPolynomial.weightedTotalDegree_one, hhi]
    omega
  rw [nagataMap_apply_zero, sub_eq_add_neg]
  rw [MvPolynomial.weightInitialForm_add_of_lt (1 : Fin 3 → ℕ) hlt]
  rw [MvPolynomial.weightInitialForm_neg, MvPolynomial.weightInitialForm_mul]
  rw [MvPolynomial.weightInitialForm_X, sq, MvPolynomial.weightInitialForm_mul]
  ring

/-- When `1 ≤ φ.totalDegree` over an integral domain `R`, the unit-weight initial form of
`nagataMap φ 1` is `X 2 * weightInitialForm 1 φ`. -/
theorem weightInitialForm_one_nagataMap_one {R : Type*} [CommRing R] [IsDomain R]
    {φ : MvPolynomial (Fin 3) R} (hφ : 1 ≤ φ.totalDegree) :
    MvPolynomial.weightInitialForm (1 : Fin 3 → ℕ) (nagataMap φ 1) =
      X 2 * MvPolynomial.weightInitialForm (1 : Fin 3 → ℕ) φ := by
  have hφ0 : φ ≠ 0 := by
    intro h0
    simp [h0] at hφ
  have hx2 : (X 2 : MvPolynomial (Fin 3) R) ≠ 0 := MvPolynomial.X_ne_zero 2
  have hlt : (X 1 : MvPolynomial (Fin 3) R).weightedTotalDegree (1 : Fin 3 → ℕ) <
      (X 2 * φ : MvPolynomial (Fin 3) R).weightedTotalDegree (1 : Fin 3 → ℕ) := by
    rw [MvPolynomial.weightedTotalDegree_one, MvPolynomial.weightedTotalDegree_one,
      MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_mul_of_isDomain hx2 hφ0,
      MvPolynomial.totalDegree_X]
    omega
  rw [nagataMap_apply_one, MvPolynomial.weightInitialForm_add_of_lt (1 : Fin 3 → ℕ) hlt,
    MvPolynomial.weightInitialForm_mul, MvPolynomial.weightInitialForm_X]

/-- For every `φ : MvPolynomial (Fin 3) R`, the unit-weight initial form of `nagataMap φ 2` is
`X 2`. -/
theorem weightInitialForm_one_nagataMap_two {R : Type*} [CommRing R]
    (φ : MvPolynomial (Fin 3) R) :
    MvPolynomial.weightInitialForm (1 : Fin 3 → ℕ) (nagataMap φ 2) = X 2 := by
  rw [nagataMap_apply_two, MvPolynomial.weightInitialForm_X]

/-- Over an integral domain `R`, `(nagataMap φ 0).totalDegree = 2 * φ.totalDegree + 1` for every
`φ : MvPolynomial (Fin 3) R`. -/
theorem totalDegree_nagataMap_zero {R : Type*} [CommRing R] [IsDomain R]
    (φ : MvPolynomial (Fin 3) R) :
    (nagataMap φ 0).totalDegree = 2 * φ.totalDegree + 1 := by
  rcases Nat.eq_zero_or_pos φ.totalDegree with h0 | hpos
  · have hC : φ = MvPolynomial.C (φ.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
    set c : R := φ.coeff 0
    have hupper : (nagataMap φ 0).totalDegree ≤ 1 := by
      rw [nagataMap_apply_zero, hC]
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le
        ((MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)) ?_)
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, add_zero, show (2 * X 1 : MvPolynomial (Fin 3) R) =
          MvPolynomial.C (2 : R) * X 1 from by rw [map_ofNat]]
        exact totalDegree_C_mul_X_le 2 1
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [← map_pow, MvPolynomial.totalDegree_C, add_zero]
        exact (MvPolynomial.totalDegree_X 2).le
    have hlower : 1 ≤ (nagataMap φ 0).totalDegree := by
      have hne1 : (Finsupp.single (1 : Fin 3) 1) ≠ Finsupp.single (0 : Fin 3) 1 := by
        intro h
        have hc := DFunLike.congr_fun h 1
        simp at hc
      have hne2 : (Finsupp.single (2 : Fin 3) 1) ≠ Finsupp.single (0 : Fin 3) 1 := by
        intro h
        have hc := DFunLike.congr_fun h 2
        simp at hc
      have hcoeff : (nagataMap φ 0).coeff (Finsupp.single (0 : Fin 3) 1) = 1 := by
        rw [nagataMap_apply_zero, hC]
        have heq1 : (2 * X 1 * MvPolynomial.C c : MvPolynomial (Fin 3) R) =
            MvPolynomial.C (2 * c) * X 1 := by
          rw [show (2 : MvPolynomial (Fin 3) R) = MvPolynomial.C (2 : R) from rfl, map_mul]
          ring
        have heq2 : (X 2 * MvPolynomial.C c ^ 2 : MvPolynomial (Fin 3) R) =
            MvPolynomial.C (c ^ 2) * X 2 := by
          rw [← map_pow]
          ring
        rw [heq1, heq2, MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, MvPolynomial.coeff_X,
          ite_eq_left rfl, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, ite_eq_right hne1,
          mul_zero, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, ite_eq_right hne2, mul_zero,
          sub_zero, sub_zero]
      have hmem : Finsupp.single (0 : Fin 3) 1 ∈ (nagataMap φ 0).support :=
        MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero)
      simpa using MvPolynomial.le_totalDegree hmem
    omega
  · have hwi := congrArg (fun r : MvPolynomial (Fin 3) R ↦ r.totalDegree)
      (weightInitialForm_one_nagataMap_zero hpos)
    rw [totalDegree_weightInitialForm_one] at hwi
    have hφ0 : φ ≠ 0 := by
      intro h0
      simp [h0] at hpos
    have hx2 : (X 2 : MvPolynomial (Fin 3) R) ≠ 0 := MvPolynomial.X_ne_zero 2
    have hφbar0 : MvPolynomial.weightInitialForm (1 : Fin 3 → ℕ) φ ≠ 0 :=
      (MvPolynomial.weightInitialForm_eq_zero_iff (1 : Fin 3 → ℕ) φ).not.mpr hφ0
    have hφbar2 : MvPolynomial.weightInitialForm (1 : Fin 3 → ℕ) φ ^ 2 ≠ 0 :=
      pow_ne_zero 2 hφbar0
    rw [hwi, neg_mul, totalDegree_neg_eq, MvPolynomial.totalDegree_mul_of_isDomain hx2 hφbar2,
      MvPolynomial.totalDegree_X, sq, MvPolynomial.totalDegree_mul_of_isDomain hφbar0 hφbar0,
      totalDegree_weightInitialForm_one]
    omega

/-- Upper bound `(nagataMap φ 1).totalDegree ≤ φ.totalDegree + 1`. -/
theorem totalDegree_nagataMap_one_le {R : Type*} [CommRing R] (φ : MvPolynomial (Fin 3) R) :
    (nagataMap φ 1).totalDegree ≤ φ.totalDegree + 1 := by
  rw [nagataMap_apply_one]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · have hx1 : (X 1 : MvPolynomial (Fin 3) R).totalDegree ≤ 1 := by
      simpa using totalDegree_C_mul_X_le (1 : R) (1 : Fin 3)
    exact hx1.trans (by omega)
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hx2 : (X 2 : MvPolynomial (Fin 3) R).totalDegree ≤ 1 := by
      simpa using totalDegree_C_mul_X_le (1 : R) (2 : Fin 3)
    exact (Nat.add_le_add_right hx2 _).trans (by omega)

/-- When `1 ≤ φ.totalDegree` over an integral domain `R`,
`(nagataMap φ 1).totalDegree = φ.totalDegree + 1`. -/
theorem totalDegree_nagataMap_one {R : Type*} [CommRing R] [IsDomain R]
    {φ : MvPolynomial (Fin 3) R} (hφ : 1 ≤ φ.totalDegree) :
    (nagataMap φ 1).totalDegree = φ.totalDegree + 1 := by
  have hφ0 : φ ≠ 0 := by
    intro h0
    simp [h0] at hφ
  have hx2 : (X 2 : MvPolynomial (Fin 3) R) ≠ 0 := MvPolynomial.X_ne_zero 2
  have hlt : (X 1 : MvPolynomial (Fin 3) R).totalDegree < (X 2 * φ).totalDegree := by
    rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_mul_of_isDomain hx2 hφ0,
      MvPolynomial.totalDegree_X]
    omega
  rw [nagataMap_apply_one, totalDegree_add_of_lt hlt,
    MvPolynomial.totalDegree_mul_of_isDomain hx2 hφ0, MvPolynomial.totalDegree_X]
  omega

/-- Over any nontrivial commutative ring `R`, `(nagataMap φ 2).totalDegree = 1`. -/
theorem totalDegree_nagataMap_two {R : Type*} [CommRing R] [Nontrivial R]
    (φ : MvPolynomial (Fin 3) R) :
    (nagataMap φ 2).totalDegree = 1 := by
  rw [nagataMap_apply_two, MvPolynomial.totalDegree_X]

/-- Over an integral domain `R`, `polyMapDeg (nagataMap φ) = 2 * φ.totalDegree + 1`. -/
theorem polyMapDeg_nagataMap {R : Type*} [CommRing R] [IsDomain R]
    (φ : MvPolynomial (Fin 3) R) :
    MvPolynomial.polyMapDeg (nagataMap φ) = 2 * φ.totalDegree + 1 := by
  refine le_antisymm ?_ ?_
  · refine (MvPolynomial.polyMapDeg_le_iff _ _).mpr fun i ↦ ?_
    fin_cases i
    · exact (totalDegree_nagataMap_zero φ).le
    · exact (totalDegree_nagataMap_one_le φ).trans (by omega)
    · simp
  · rw [← totalDegree_nagataMap_zero φ]
    exact MvPolynomial.le_polyMapDeg (nagataMap φ) 0

/-- Over an integral domain `R`, `(nagataInvMap φ 0).totalDegree = 2 * φ.totalDegree + 1` for
every `φ : MvPolynomial (Fin 3) R`. -/
theorem totalDegree_nagataInvMap_zero {R : Type*} [CommRing R] [IsDomain R]
    (φ : MvPolynomial (Fin 3) R) :
    (nagataInvMap φ 0).totalDegree = 2 * φ.totalDegree + 1 := by
  rw [nagataInvMap_eq_nagataMap_neg, totalDegree_nagataMap_zero, totalDegree_neg_eq]

/-- Over an integral domain `R`, `polyMapDeg (nagataInvMap φ) = 2 * φ.totalDegree + 1`. -/
theorem polyMapDeg_nagataInvMap {R : Type*} [CommRing R] [IsDomain R]
    (φ : MvPolynomial (Fin 3) R) :
    MvPolynomial.polyMapDeg (nagataInvMap φ) = 2 * φ.totalDegree + 1 := by
  rw [nagataInvMap_eq_nagataMap_neg, polyMapDeg_nagataMap, totalDegree_neg_eq]

end WeightedDegreeAndInvDegree

section PropositionThree

private lemma mulVec_surjective_fin2_fin3 {F : Type*} [Field F] {M : Matrix (Fin 2) (Fin 3) F}
    {i₀ : Fin 3} (hi₀ : i₀ ≠ 2) (hdet : M 0 i₀ * M 1 2 - M 0 2 * M 1 i₀ ≠ 0) :
    M.mulVec.Surjective := by
  intro y
  refine ⟨fun k ↦ if k = i₀ then (M 1 2 * y 0 - M 0 2 * y 1) / (M 0 i₀ * M 1 2 - M 0 2 * M 1 i₀)
      else if k = 2 then (-M 1 i₀ * y 0 + M 0 i₀ * y 1) / (M 0 i₀ * M 1 2 - M 0 2 * M 1 i₀)
      else 0, funext fun r ↦ ?_⟩
  fin_cases r <;> fin_cases i₀
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    dsimp at hdet
    field_simp
    ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    dsimp at hdet
    field_simp
    ring
  · exact absurd rfl hi₀
  · suffices h : M 1 0 * ((M 1 2 * y 0 - M 0 2 * y 1) / (M 0 0 * M 1 2 - M 0 2 * M 1 0)) +
        M 1 2 * ((-(M 1 0 * y 0) + M 0 0 * y 1) / (M 0 0 * M 1 2 - M 0 2 * M 1 0)) = y 1 by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h
    dsimp at hdet
    calc M 1 0 * ((M 1 2 * y 0 - M 0 2 * y 1) / (M 0 0 * M 1 2 - M 0 2 * M 1 0)) +
          M 1 2 * ((-(M 1 0 * y 0) + M 0 0 * y 1) / (M 0 0 * M 1 2 - M 0 2 * M 1 0))
        = (M 0 0 * M 1 2 - M 0 2 * M 1 0) * y 1 / (M 0 0 * M 1 2 - M 0 2 * M 1 0) := by ring
      _ = y 1 := mul_div_cancel_left₀ (y 1) hdet
  · suffices h : M 1 1 * ((M 1 2 * y 0 - M 0 2 * y 1) / (M 0 1 * M 1 2 - M 0 2 * M 1 1)) +
        M 1 2 * ((-(M 1 1 * y 0) + M 0 1 * y 1) / (M 0 1 * M 1 2 - M 0 2 * M 1 1)) = y 1 by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h
    dsimp at hdet
    calc M 1 1 * ((M 1 2 * y 0 - M 0 2 * y 1) / (M 0 1 * M 1 2 - M 0 2 * M 1 1)) +
          M 1 2 * ((-(M 1 1 * y 0) + M 0 1 * y 1) / (M 0 1 * M 1 2 - M 0 2 * M 1 1))
        = (M 0 1 * M 1 2 - M 0 2 * M 1 1) * y 1 / (M 0 1 * M 1 2 - M 0 2 * M 1 1) := by ring
      _ = y 1 := mul_div_cancel_left₀ (y 1) hdet
  · exact absurd rfl hi₀

private noncomputable def evC {R : Type*} [CommRing R] (c : R) :
    MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 2) R :=
  MvPolynomial.aeval (![X 0, X 1, MvPolynomial.C c] : Fin 3 → MvPolynomial (Fin 2) R)

private lemma evC_X_two {R : Type*} [CommRing R] (c : R) :
    evC c (X 2) = MvPolynomial.C c := by
  simp [evC]

private lemma pderiv_evC {R : Type*} [CommRing R] (c : R) (j : Fin 2)
    (q : MvPolynomial (Fin 3) R) :
    MvPolynomial.pderiv j (evC c q) = evC c (MvPolynomial.pderiv j.castSucc q) := by
  rw [evC, MvPolynomial.pderiv_aeval, Fin.sum_univ_three]
  fin_cases j <;> simp

private lemma exists_poly_eval_eq_zero_of_evC_eq_zero {F : Type*} [Field F]
    {q : MvPolynomial (Fin 3) F} (hq : q ≠ 0) :
    ∃ R : Polynomial F, R ≠ 0 ∧ ∀ c : F, evC c q = 0 → R.eval c = 0 := by
  let toPoly2 : MvPolynomial (Fin 3) F →ₐ[F] MvPolynomial (Fin 2) (Polynomial F) :=
    MvPolynomial.aeval ![X 0, X 1, MvPolynomial.C Polynomial.X]
  let fromPoly2 : MvPolynomial (Fin 2) (Polynomial F) →+* MvPolynomial (Fin 3) F :=
    MvPolynomial.eval₂Hom (Polynomial.aeval (X 2 : MvPolynomial (Fin 3) F)).toRingHom ![X 0, X 1]
  have hleft : ∀ p : MvPolynomial (Fin 3) F, fromPoly2 (toPoly2 p) = p := by
    intro p
    have hcomp : fromPoly2.comp toPoly2.toRingHom = RingHom.id (MvPolynomial (Fin 3) F) := by
      refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun i ↦ ?_)
      · change fromPoly2 (toPoly2 (algebraMap F _ r)) = _
        rw [AlgHom.commutes]
        simp [fromPoly2, MvPolynomial.algebraMap_eq]
      · fin_cases i <;> simp [toPoly2, fromPoly2]
    exact RingHom.congr_fun hcomp p
  have htoPoly2 : toPoly2 q ≠ 0 := by
    intro h0
    apply hq
    rw [← hleft q, h0, map_zero]
  obtain ⟨d, hd⟩ := MvPolynomial.exists_coeff_ne_zero htoPoly2
  refine ⟨(toPoly2 q).coeff d, hd, fun c hc ↦ ?_⟩
  have heval_map : ∀ p : MvPolynomial (Fin 3) F,
      MvPolynomial.map (Polynomial.evalRingHom c) (toPoly2 p) = evC c p := by
    intro p
    have hcomp : (MvPolynomial.map (Polynomial.evalRingHom c)).comp toPoly2.toRingHom =
        (evC c).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun i ↦ ?_)
      · change MvPolynomial.map (Polynomial.evalRingHom c) (toPoly2 (algebraMap F _ r)) =
          evC c (algebraMap F _ r)
        rw [AlgHom.commutes, AlgHom.commutes]
        simp [MvPolynomial.algebraMap_eq]
      · fin_cases i <;> simp [toPoly2, evC]
    exact RingHom.congr_fun hcomp p
  have hcoeff := congrArg (fun p : MvPolynomial (Fin 2) F ↦ p.coeff d) (heval_map q)
  rw [hc, MvPolynomial.coeff_map, Polynomial.coe_evalRingHom, AddMonoidAlgebra.coeff_zero] at hcoeff
  exact hcoeff

private lemma totalDegree_finset_sum_le {R σ ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) {n : ℕ} (hf : ∀ i ∈ s, (f i).totalDegree ≤ n) :
    (∑ i ∈ s, f i).totalDegree ≤ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le
      (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma totalDegree_pow_eq_of_isDomain {R σ : Type*} [CommRing R] [IsDomain R]
    {u : MvPolynomial σ R} (hu : u ≠ 0) (k : ℕ) :
    (u ^ k).totalDegree = k * u.totalDegree := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, MvPolynomial.totalDegree_mul_of_isDomain (pow_ne_zero k hu) hu, ih]
    ring

private lemma aeval_injective_of_one_le_totalDegree {F : Type*} [Field F]
    {u : MvPolynomial (Fin 2) F} (hu : 1 ≤ u.totalDegree) :
    Function.Injective (Polynomial.aeval u : Polynomial F →ₐ[F] MvPolynomial (Fin 2) F) := by
  rw [injective_iff_map_eq_zero]
  intro Q hQ
  by_contra hQ0
  have hu0 : u ≠ 0 := by
    intro h0
    simp [h0] at hu
  rcases Nat.eq_zero_or_pos Q.natDegree with hdeg0 | hdeg_pos
  · have hQC : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hcoeff0 : Q.coeff 0 ≠ 0 := by
      intro hc0
      apply hQ0
      rw [hQC, hc0, map_zero]
    rw [hQC, Polynomial.aeval_C, MvPolynomial.algebraMap_eq] at hQ
    exact hcoeff0 (MvPolynomial.C_injective _ _ (hQ.trans (map_zero _).symm))
  · have hsplit : Q = (∑ k ∈ Finset.range Q.natDegree, Polynomial.C (Q.coeff k) *
        Polynomial.X ^ k) + Polynomial.C Q.leadingCoeff * Polynomial.X ^ Q.natDegree := by
      nth_rw 1 [Polynomial.as_sum_range Q]
      rw [Finset.sum_range_succ, Polynomial.coeff_natDegree]
      simp only [← Polynomial.C_mul_X_pow_eq_monomial]
    have hlow : (Polynomial.aeval u (∑ k ∈ Finset.range Q.natDegree,
        Polynomial.C (Q.coeff k) * Polynomial.X ^ k)).totalDegree <
        Q.natDegree * u.totalDegree := by
      rw [map_sum]
      refine lt_of_le_of_lt (b := (Q.natDegree - 1) * u.totalDegree)
        (totalDegree_finset_sum_le _ _ fun k hk ↦ ?_) ?_
      · rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, MvPolynomial.algebraMap_eq]
        have hklt : k < Q.natDegree := Finset.mem_range.mp hk
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        exact (MvPolynomial.totalDegree_pow u k).trans
          (Nat.mul_le_mul_right u.totalDegree (Nat.le_pred_of_lt hklt))
      · exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt hdeg_pos zero_lt_one) hu
    have htop_deg : (Polynomial.aeval u
        (Polynomial.C Q.leadingCoeff * Polynomial.X ^ Q.natDegree)).totalDegree =
        Q.natDegree * u.totalDegree := by
      rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, MvPolynomial.algebraMap_eq]
      rw [MvPolynomial.totalDegree_mul_of_isDomain
        (by simp [Polynomial.leadingCoeff_ne_zero.mpr hQ0]) (pow_ne_zero _ hu0),
        MvPolynomial.totalDegree_C, zero_add, totalDegree_pow_eq_of_isDomain hu0]
    have hsum_deg : (Polynomial.aeval u Q).totalDegree = Q.natDegree * u.totalDegree := by
      conv_lhs => rw [hsplit, map_add]
      rw [← htop_deg] at hlow
      rw [totalDegree_add_of_lt hlow, htop_deg]
    rw [hQ, MvPolynomial.totalDegree_zero] at hsum_deg
    have hpos_prod : 0 < Q.natDegree * u.totalDegree := Nat.mul_pos hdeg_pos hu
    omega

private lemma mem_range_aeval_of_mem_adjoin_pair {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {a b x : A} (hx : x ∈ Algebra.adjoin R ({a, b} : Set A)) :
    ∃ P : MvPolynomial (Fin 2) R, MvPolynomial.aeval ![a, b] P = x := by
  have hle : Algebra.adjoin R ({a, b} : Set A) ≤ (MvPolynomial.aeval ![a, b]).range := by
    refine Algebra.adjoin_le ?_
    rintro y (rfl | rfl)
    · exact ⟨X 0, by simp⟩
    · exact ⟨X 1, by simp⟩
  obtain ⟨P, hP⟩ := hle hx
  exact ⟨P, hP⟩

private lemma coeff_one_aeval_even_poly {F : Type*} [Field F] (c : F)
    (P : MvPolynomial (Fin 2) F) :
    (MvPolynomial.aeval
      (![Polynomial.C (-c) * Polynomial.X ^ 2, Polynomial.C c] : Fin 2 → Polynomial F) P).coeff
      1 = 0 := by
  induction P using MvPolynomial.induction_on' with
  | monomial d a =>
    rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, ← pow_mul, ← map_pow]
    have heq : Polynomial.C a * (Polynomial.C ((-c) ^ d 0) * Polynomial.X ^ (2 * d 0) *
        Polynomial.C (c ^ d 1)) =
        Polynomial.C (a * (-c) ^ d 0 * c ^ d 1) * Polynomial.X ^ (2 * d 0) := by
      rw [map_mul, map_mul]
      ring
    rw [heq, Polynomial.coeff_C_mul_X_pow]
    have hne : 2 * d 0 ≠ 1 := by omega
    rw [ite_eq_right hne.symm]
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add, hp, hq, add_zero]

/-- Over a characteristic-zero field `F`, if `φ` defines an automorphism `e` via `nagataMap φ` and
at least one partial derivative `pderiv 0 (weightInitialForm 1 φ)` or
`pderiv 1 (weightInitialForm 1 φ)` is nonzero, then `e` is wild
(`e ∉ MvPolynomial.tameSubgroup (Fin 3) F`). -/
theorem not_mem_tameSubgroup_of_pderiv_weightInitialForm {F : Type*} [Field F] [CharZero F]
    (φ : MvPolynomial (Fin 3) F) (e : MvPolynomial (Fin 3) F ≃ₐ[F] MvPolynomial (Fin 3) F)
    (he : ∀ i, e (X i) = nagataMap φ i)
    (hder : MvPolynomial.pderiv 0 (MvPolynomial.weightInitialForm 1 φ) ≠ 0 ∨
      MvPolynomial.pderiv 1 (MvPolynomial.weightInitialForm 1 φ) ≠ 0) :
    e ∉ MvPolynomial.tameSubgroup (Fin 3) F := by
  classical
  have : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
  set φbar : MvPolynomial (Fin 3) F := MvPolynomial.weightInitialForm (1 : Fin 3 → ℕ) φ
  obtain ⟨i₀, hi₀_ne⟩ : ∃ i₀ : Fin 2, MvPolynomial.pderiv i₀.castSucc φbar ≠ 0 := by
    rcases hder with h0 | h1
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
  have hφbar_deg : 1 ≤ φbar.totalDegree := by
    by_contra hlt
    have h0 : φbar.totalDegree = 0 := by omega
    have hC : φbar = MvPolynomial.C (φbar.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
    rw [hC, MvPolynomial.pderiv_C] at hi₀_ne
    exact hi₀_ne rfl
  have hφ_deg : 1 ≤ φ.totalDegree := by
    simpa [φbar, totalDegree_weightInitialForm_one] using hφbar_deg
  have hφbar_ne : φbar ≠ 0 := by
    intro h0
    simp [h0] at hi₀_ne
  have hwi0 : MvPolynomial.weightInitialForm (1 : Fin 3 → ℕ) (e (X 0)) = -X 2 * φbar ^ 2 := by
    rw [he 0, weightInitialForm_one_nagataMap_zero hφ_deg]
  have hwi1 : MvPolynomial.weightInitialForm (1 : Fin 3 → ℕ) (e (X 1)) = X 2 * φbar := by
    rw [he 1, weightInitialForm_one_nagataMap_one hφ_deg]
  have hwi2 : MvPolynomial.weightInitialForm (1 : Fin 3 → ℕ) (e (X 2)) = X 2 := by
    rw [he 2, weightInitialForm_one_nagataMap_two]
  have hdeg : 3 < ∑ i : Fin 3, (e (X i)).totalDegree := by
    rw [Fin.sum_univ_three, he 0, he 1, he 2, totalDegree_nagataMap_zero,
      totalDegree_nagataMap_one hφ_deg, totalDegree_nagataMap_two]
    omega
  have hpoly_ne : X 2 * φbar * MvPolynomial.pderiv i₀.castSucc φbar ≠ 0 :=
    mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero 2) hφbar_ne) hi₀_ne
  obtain ⟨v, hv⟩ : ∃ v : Fin 3 → F,
      MvPolynomial.eval v (X 2 * φbar * MvPolynomial.pderiv i₀.castSucc φbar) ≠ 0 := by
    by_contra! hall
    exact hpoly_ne (MvPolynomial.funext fun x ↦ by simp [hall x])
  simp only [map_mul, MvPolynomial.eval_X, mul_ne_zero_iff] at hv
  obtain ⟨⟨hv2, hvφ⟩, hvd⟩ := hv
  have hi₀_lt2 : i₀.castSucc ≠ (2 : Fin 3) := (Fin.castSucc_lt_last i₀).ne
  have hi₀_pderiv_X2 : MvPolynomial.pderiv i₀.castSucc (X 2 : MvPolynomial (Fin 3) F) = 0 := by
    fin_cases i₀ <;> simp
  have hpf_i₀ : MvPolynomial.pderiv i₀.castSucc (-X 2 * φbar ^ 2) =
      -(2 * X 2 * φbar * MvPolynomial.pderiv i₀.castSucc φbar) := by
    rw [neg_mul, map_neg, Derivation.leibniz, hi₀_pderiv_X2]
    simp_rw [smul_eq_mul]
    rw [mul_zero, add_zero, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    have hpow : (2 : ℕ) - 1 = 1 := rfl
    rw [hpow, pow_one]
    ring
  have hpf_2 : MvPolynomial.pderiv 2 (-X 2 * φbar ^ 2) =
      -(φbar ^ 2 + 2 * X 2 * φbar * MvPolynomial.pderiv 2 φbar) := by
    rw [neg_mul, map_neg, Derivation.leibniz, MvPolynomial.pderiv_X_self]
    simp_rw [smul_eq_mul]
    rw [mul_one, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    have hpow : (2 : ℕ) - 1 = 1 := rfl
    rw [hpow, pow_one]
    ring
  have hpg_i₀ : MvPolynomial.pderiv i₀.castSucc (X 2 * φbar) =
      X 2 * MvPolynomial.pderiv i₀.castSucc φbar := by
    rw [Derivation.leibniz, hi₀_pderiv_X2]
    simp_rw [smul_eq_mul]
    rw [mul_zero, add_zero]
  have hpg_2 : MvPolynomial.pderiv 2 (X 2 * φbar) =
      φbar + X 2 * MvPolynomial.pderiv 2 φbar := by
    rw [Derivation.leibniz, MvPolynomial.pderiv_X_self]
    simp_rw [smul_eq_mul]
    rw [mul_one, add_comm]
  have h01 : AlgebraicIndependent F
      ![MvPolynomial.weightInitialForm 1 (e (X 0)),
        MvPolynomial.weightInitialForm 1 (e (X 1))] := by
    rw [hwi0, hwi1]
    refine TauCeti.algebraicIndependent_of_mulVec_surjective_jacobiMatrixAt (v := v) ?_
    refine mulVec_surjective_fin2_fin3 hi₀_lt2 ?_
    simp only [TauCeti.jacobiMatrixAt_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      hpf_i₀, hpf_2, hpg_i₀, hpg_2, map_neg, map_add, map_mul, map_pow, map_ofNat,
      MvPolynomial.eval_X]
    have hdet : -(2 * v 2 * eval v φbar * eval v (MvPolynomial.pderiv i₀.castSucc φbar)) *
          (eval v φbar + v 2 * eval v (MvPolynomial.pderiv 2 φbar)) -
        -(eval v φbar ^ 2 + 2 * v 2 * eval v φbar * eval v (MvPolynomial.pderiv 2 φbar)) *
          (v 2 * eval v (MvPolynomial.pderiv i₀.castSucc φbar)) =
        -(v 2 * eval v φbar ^ 2 * eval v (MvPolynomial.pderiv i₀.castSucc φbar)) := by
      ring
    rw [hdet]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hv2 (pow_ne_zero 2 hvφ)) hvd)
  have h12 : AlgebraicIndependent F
      ![MvPolynomial.weightInitialForm 1 (e (X 1)),
        MvPolynomial.weightInitialForm 1 (e (X 2))] := by
    rw [hwi1, hwi2]
    refine TauCeti.algebraicIndependent_of_mulVec_surjective_jacobiMatrixAt (v := v) ?_
    refine mulVec_surjective_fin2_fin3 hi₀_lt2 ?_
    simp only [TauCeti.jacobiMatrixAt_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      hpg_i₀, hi₀_pderiv_X2, MvPolynomial.pderiv_X_self, map_mul, map_zero, map_one,
      MvPolynomial.eval_X, mul_one, mul_zero, sub_zero]
    exact mul_ne_zero hv2 hvd
  have h02 : AlgebraicIndependent F
      ![MvPolynomial.weightInitialForm 1 (e (X 0)),
        MvPolynomial.weightInitialForm 1 (e (X 2))] := by
    rw [hwi0, hwi2]
    refine TauCeti.algebraicIndependent_of_mulVec_surjective_jacobiMatrixAt (v := v) ?_
    refine mulVec_surjective_fin2_fin3 hi₀_lt2 ?_
    simp only [TauCeti.jacobiMatrixAt_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      hpf_i₀, hi₀_pderiv_X2, MvPolynomial.pderiv_X_self, map_neg, map_mul, map_ofNat, map_zero,
      map_one, MvPolynomial.eval_X, mul_one, mul_zero, sub_zero]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hv2) hvφ) hvd)
  have h0 : MvPolynomial.weightInitialForm 1 (e (X 0)) ∉
      Algebra.adjoin F
        {MvPolynomial.weightInitialForm 1 (e (X 1)),
          MvPolynomial.weightInitialForm 1 (e (X 2))} := by
    rw [hwi0, hwi1, hwi2]
    intro hmem
    obtain ⟨P, hP⟩ := mem_range_aeval_of_mem_adjoin_pair hmem
    obtain ⟨R, hR0, hR⟩ := exists_poly_eval_eq_zero_of_evC_eq_zero hi₀_ne
    let Q₂ : Polynomial F := ∑ d ∈ P.support,
      if d 0 = 2 then Polynomial.C (P.coeff d) * Polynomial.X ^ d 1 else 0
    have hQ₂_root : ∀ c : F, evC c (MvPolynomial.pderiv i₀.castSucc φbar) ≠ 0 →
        (Polynomial.X ^ 2 * Q₂ + Polynomial.X).eval c = 0 := by
      intro c _
      have hder_c : MvPolynomial.pderiv i₀ (evC c φbar) ≠ 0 := by
        rwa [pderiv_evC]
      have hdeg_c : 1 ≤ (evC c φbar).totalDegree := by
        by_contra hlt
        have h0' : (evC c φbar).totalDegree = 0 := by omega
        have hC' := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0'
        rw [hC', MvPolynomial.pderiv_C] at hder_c
        exact hder_c rfl
      have hinj := aeval_injective_of_one_le_totalDegree hdeg_c
      have hev := congrArg (evC c) hP
      have hLHS : evC c (MvPolynomial.aeval ![X 2 * φbar, X 2] P) =
          Polynomial.aeval (evC c φbar) (MvPolynomial.aeval
            (![Polynomial.C c * Polynomial.X, Polynomial.C c] : Fin 2 → Polynomial F) P) := by
        have hcomp : (evC c).comp (MvPolynomial.aeval ![X 2 * φbar, X 2]) =
            (Polynomial.aeval (evC c φbar)).comp
              (MvPolynomial.aeval
                (![Polynomial.C c * Polynomial.X, Polynomial.C c] : Fin 2 → Polynomial F)) := by
          refine MvPolynomial.algHom_ext fun k ↦ ?_
          fin_cases k <;> simp [evC_X_two]
        exact AlgHom.congr_fun hcomp P
      have hRHS : evC c (-X 2 * φbar ^ 2) =
          Polynomial.aeval (evC c φbar) (Polynomial.C (-c) * Polynomial.X ^ 2) := by
        rw [neg_mul, map_neg, map_mul, map_pow, evC_X_two, map_mul, map_pow, Polynomial.aeval_C,
          Polynomial.aeval_X, MvPolynomial.algebraMap_eq, map_neg]
        ring
      rw [hLHS, hRHS] at hev
      have hpoly := hinj hev
      have hcoeff2 := congrArg (fun S : Polynomial F ↦ S.coeff 2) hpoly
      have hRHS2 : (Polynomial.C (-c) * Polynomial.X ^ 2).coeff 2 = -c := by simp
      have hLHS2 : (MvPolynomial.aeval
          (![Polynomial.C c * Polynomial.X, Polynomial.C c] : Fin 2 → Polynomial F) P).coeff 2 =
          c ^ 2 * Q₂.eval c := by
        conv_lhs => rw [P.as_sum, map_sum, ← Polynomial.lcoeff_apply, map_sum]
        simp only [Polynomial.lcoeff_apply, MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, ← map_pow]
        have hterm : ∀ d ∈ P.support,
            (Polynomial.C (P.coeff d) * (Polynomial.C (c ^ d 0) * Polynomial.X ^ d 0 *
              Polynomial.C (c ^ d 1))).coeff 2 =
            c ^ 2 * (if d 0 = 2 then Polynomial.C (P.coeff d) * Polynomial.X ^ d 1 else 0).eval
              c := by
          intro d _
          have heq : Polynomial.C (P.coeff d) * (Polynomial.C (c ^ d 0) * Polynomial.X ^ d 0 *
              Polynomial.C (c ^ d 1)) =
              Polynomial.C (P.coeff d * c ^ d 0 * c ^ d 1) * Polynomial.X ^ d 0 := by
            rw [map_mul, map_mul]
            ring
          rw [heq, Polynomial.coeff_C_mul_X_pow]
          by_cases hd0 : d 0 = 2
          · simp only [hd0, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_pow, Polynomial.eval_X]
            ring
          · simp [Ne.symm hd0, hd0]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        congr 1
        exact (map_sum (Polynomial.evalRingHom c) _ _).symm
      rw [hLHS2, hRHS2] at hcoeff2
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
      calc c ^ 2 * Q₂.eval c + c = -c + c := by rw [hcoeff2]
        _ = 0 := neg_add_cancel c
    have hRmul_zero : R * (Polynomial.X ^ 2 * Q₂ + Polynomial.X) = 0 := by
      by_contra hnz
      obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset
        (R * (Polynomial.X ^ 2 * Q₂ + Polynomial.X)).roots.toFinset
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hnz, Polynomial.IsRoot,
        Polynomial.eval_mul] at hc
      by_cases hcev : evC c (MvPolynomial.pderiv i₀.castSucc φbar) = 0
      · exact hc (by rw [hR c hcev, zero_mul])
      · exact hc (by rw [hQ₂_root c hcev, mul_zero])
    have hQ_zero : Polynomial.X ^ 2 * Q₂ + Polynomial.X = 0 :=
      (mul_eq_zero.mp hRmul_zero).resolve_left hR0
    have hx2q : (Polynomial.X ^ 2 * Q₂).coeff 1 = 0 := by
      rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      have hy1 : y.1 < 2 := by
        have := Finset.mem_antidiagonal.mp hy
        omega
      rw [Polynomial.coeff_X_pow, ite_eq_right (by omega), zero_mul]
    have hcoeff1 := congrArg (fun S : Polynomial F ↦ S.coeff 1) hQ_zero
    rw [Polynomial.coeff_add, hx2q, zero_add, Polynomial.coeff_X_one, Polynomial.coeff_zero]
      at hcoeff1
    exact one_ne_zero hcoeff1
  have h1 : MvPolynomial.weightInitialForm 1 (e (X 1)) ∉
      Algebra.adjoin F
        {MvPolynomial.weightInitialForm 1 (e (X 0)),
          MvPolynomial.weightInitialForm 1 (e (X 2))} := by
    rw [hwi0, hwi1, hwi2]
    intro hmem
    obtain ⟨P, hP⟩ := mem_range_aeval_of_mem_adjoin_pair hmem
    obtain ⟨R, hR0, hR⟩ := exists_poly_eval_eq_zero_of_evC_eq_zero hi₀_ne
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (insert (0 : F) R.roots.toFinset)
    simp only [Finset.mem_insert, Multiset.mem_toFinset, Polynomial.mem_roots hR0,
      Polynomial.IsRoot, not_or] at hc
    obtain ⟨hc0, hcR⟩ := hc
    have hcev : evC c (MvPolynomial.pderiv i₀.castSucc φbar) ≠ 0 :=
      fun h0 ↦ hcR (hR c h0)
    have hder_c : MvPolynomial.pderiv i₀ (evC c φbar) ≠ 0 := by
      rwa [pderiv_evC]
    have hdeg_c : 1 ≤ (evC c φbar).totalDegree := by
      by_contra hlt
      have h0' : (evC c φbar).totalDegree = 0 := by omega
      have hC' := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0'
      rw [hC', MvPolynomial.pderiv_C] at hder_c
      exact hder_c rfl
    have hinj := aeval_injective_of_one_le_totalDegree hdeg_c
    have hev := congrArg (evC c) hP
    have hLHS : evC c (MvPolynomial.aeval ![-X 2 * φbar ^ 2, X 2] P) =
        Polynomial.aeval (evC c φbar) (MvPolynomial.aeval
          (![Polynomial.C (-c) * Polynomial.X ^ 2, Polynomial.C c] : Fin 2 → Polynomial F) P) := by
      have hcomp : (evC c).comp (MvPolynomial.aeval ![-X 2 * φbar ^ 2, X 2]) =
          (Polynomial.aeval (evC c φbar)).comp (MvPolynomial.aeval
            (![Polynomial.C (-c) * Polynomial.X ^ 2, Polynomial.C c] :
              Fin 2 → Polynomial F)) := by
        refine MvPolynomial.algHom_ext fun k ↦ ?_
        fin_cases k <;> simp [evC_X_two]
      exact AlgHom.congr_fun hcomp P
    have hRHS : evC c (X 2 * φbar) =
        Polynomial.aeval (evC c φbar) (Polynomial.C c * Polynomial.X) := by
      simp [evC_X_two]
    rw [hLHS, hRHS] at hev
    have hpoly := hinj hev
    have hcoeff1 := congrArg (fun S : Polynomial F ↦ S.coeff 1) hpoly
    rw [coeff_one_aeval_even_poly] at hcoeff1
    simp only [Polynomial.coeff_C_mul_X] at hcoeff1
    exact hc0 hcoeff1.symm
  have h2 : MvPolynomial.weightInitialForm 1 (e (X 2)) ∉
      Algebra.adjoin F
        {MvPolynomial.weightInitialForm 1 (e (X 0)),
          MvPolynomial.weightInitialForm 1 (e (X 1))} := by
    rw [hwi0, hwi1, hwi2]
    intro hmem
    obtain ⟨P, hP⟩ := mem_range_aeval_of_mem_adjoin_pair hmem
    have hP0 : P.coeff 0 = 0 := by
      have hev0 := congrArg (MvPolynomial.aeval (0 : Fin 3 → F)) hP
      have hcomp0 : (MvPolynomial.aeval (0 : Fin 3 → F)).comp
          (MvPolynomial.aeval (![-X 2 * φbar ^ 2, X 2 * φbar] : Fin 2 → MvPolynomial (Fin 3) F)) =
          MvPolynomial.aeval (0 : Fin 2 → F) := by
        refine MvPolynomial.algHom_ext fun k ↦ ?_
        fin_cases k <;> simp
      have hleft0 := AlgHom.congr_fun hcomp0 P
      simp only [AlgHom.comp_apply] at hleft0
      rw [hleft0, MvPolynomial.aeval_X, Pi.zero_apply] at hev0
      change MvPolynomial.eval (0 : Fin 2 → F) P = 0 at hev0
      simpa [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq] using hev0
    have hdvd : X 2 * φbar ∣ MvPolynomial.aeval (![-X 2 * φbar ^ 2, X 2 * φbar]) P := by
      rw [P.as_sum, map_sum]
      refine Finset.dvd_sum fun d hd ↦ ?_
      have hd_ne : d ≠ 0 := by
        intro hdz
        subst hdz
        exact (MvPolynomial.mem_support_iff.mp hd) hP0
      have hd_pos : 0 < d 0 ∨ 0 < d 1 := by
        by_contra! hle
        apply hd_ne
        ext k
        fin_cases k <;> simp <;> omega
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hdiv1 : X 2 * φbar ∣ -X 2 * φbar ^ 2 := ⟨-φbar, by ring⟩
      rcases hd_pos with h0p | h1p
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0p.ne'
        rw [hk, pow_succ]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdiv1 _) _) _
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h1p.ne'
        rw [hk, pow_succ]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _
    rw [hP] at hdvd
    rcases hdvd with ⟨q, hq⟩
    have hq' : X 2 * 1 = X 2 * (φbar * q) := by
      calc X 2 * 1 = X 2 := mul_one _
        _ = X 2 * φbar * q := hq
        _ = X 2 * (φbar * q) := mul_assoc _ _ _
    have h1eq : (1 : MvPolynomial (Fin 3) F) = φbar * q :=
      mul_left_cancel₀ (MvPolynomial.X_ne_zero 2) hq'
    have hq_ne : q ≠ 0 := by
      intro hq0
      simp [hq0] at h1eq
    have hdeg1 := congrArg (fun r : MvPolynomial (Fin 3) F ↦ r.totalDegree) h1eq
    rw [MvPolynomial.totalDegree_one,
      MvPolynomial.totalDegree_mul_of_isDomain hφbar_ne hq_ne] at hdeg1
    omega
  exact MvPolynomial.not_mem_tameSubgroup_of_weightInitialForm_distinct e
    ⟨2, (he 2).trans (nagataMap_apply_two φ)⟩ hdeg h01 h12 h02 h0 h1 h2

end PropositionThree

section LemmaTwo

/-- Over any commutative ring `R`, the polynomials `X 0 * X 2 + X 1 ^ 2` and `X 2` are
algebraically independent over `R`. -/
theorem algebraicIndependent_nagataCoords {R : Type*} [CommRing R] :
    AlgebraicIndependent R
      (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) R) := by
  refine TauCeti.algebraicIndependent_of_mulVec_surjective_jacobiMatrixAt (v := ![1, 0, 1]) ?_
  intro y
  refine ⟨![y 0 - y 1, 0, y 1], funext fun r ↦ ?_⟩
  fin_cases r
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma isWeightedHomogeneous_nagataCoords {R : Type*} [CommSemiring R] :
    ∀ i : Fin 2,
      MvPolynomial.IsWeightedHomogeneous (1 : Fin 3 → ℕ)
        ((![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) R) i)
        ((![2, 1] : Fin 2 → ℕ) i) := by
  intro i
  fin_cases i
  · exact ((MvPolynomial.isHomogeneous_X R 0).mul (MvPolynomial.isHomogeneous_X R 2)).add
      ((MvPolynomial.isHomogeneous_X R 1).pow 2)
  · exact MvPolynomial.isHomogeneous_X R 2

/-- For every `p : MvPolynomial (Fin 2) R`, the total degree of `p(X 0 * X 2 + X 1 ^ 2, X 2)`
equals `p.weightedTotalDegree ![2, 1]`. -/
theorem totalDegree_aeval_nagataCoords {R : Type*} [CommRing R] (p : MvPolynomial (Fin 2) R) :
    (MvPolynomial.aeval (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) R)
      p).totalDegree = p.weightedTotalDegree ![2, 1] := by
  by_cases hp : p = 0
  · simp [hp, MvPolynomial.weightedTotalDegree_zero]
  set g : Fin 2 → MvPolynomial (Fin 3) R := ![X 0 * X 2 + X 1 ^ 2, X 2]
  set d : ℕ := p.weightedTotalDegree ![2, 1]
  have hg := isWeightedHomogeneous_nagataCoords (R := R)
  refine le_antisymm ?_ ?_
  · rw [p.as_sum, map_sum]
    refine totalDegree_finset_sum_le _ _ fun s hs ↦ ?_
    have hmon : (MvPolynomial.aeval g (monomial s (p.coeff s))).IsHomogeneous
        (Finsupp.weight ![2, 1] s) :=
      (MvPolynomial.isWeightedHomogeneous_monomial ![2, 1] s (p.coeff s) rfl).aeval hg
    exact hmon.totalDegree_le.trans (MvPolynomial.le_weightedTotalDegree ![2, 1] hs)
  · have hcomp_ne : MvPolynomial.weightInitialForm ![2, 1] p ≠ 0 :=
      (MvPolynomial.weightInitialForm_eq_zero_iff ![2, 1] p).not.mpr hp
    rw [MvPolynomial.weightInitialForm_def] at hcomp_ne
    have haeval_ne : MvPolynomial.aeval g
        (MvPolynomial.weightedHomogeneousComponent ![2, 1] d p) ≠ 0 := by
      intro h0
      exact hcomp_ne (algebraicIndependent_nagataCoords.eq_zero_of_aeval_eq_zero _ h0)
    rw [← MvPolynomial.weightedHomogeneousComponent_aeval hg p d] at haeval_ne
    by_contra! hlt
    rw [← MvPolynomial.weightedTotalDegree_one] at hlt
    exact haeval_ne (MvPolynomial.weightedHomogeneousComponent_eq_zero d _ hlt)

/-- Taking the top homogeneous component commutes with substituting `(X 0 * X 2 + X 1 ^ 2, X 2)`
provided the `Fin 2` polynomial uses weights `![2, 1]`. -/
theorem weightInitialForm_aeval_nagataCoords {R : Type*} [CommRing R]
    (p : MvPolynomial (Fin 2) R) :
    MvPolynomial.weightInitialForm 1
        (MvPolynomial.aeval (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) R) p) =
      MvPolynomial.aeval (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) R)
        (MvPolynomial.weightInitialForm ![2, 1] p) := by
  rw [MvPolynomial.weightInitialForm_def, MvPolynomial.weightedTotalDegree_one,
    totalDegree_aeval_nagataCoords, MvPolynomial.weightInitialForm_def]
  exact MvPolynomial.weightedHomogeneousComponent_aeval
    (isWeightedHomogeneous_nagataCoords (R := R)) p (p.weightedTotalDegree ![2, 1])

/-- If `p : MvPolynomial (Fin 2) R` is `(2, 1)`-weighted homogeneous of degree `d`, then
`p(X 0 * X 2 + X 1 ^ 2, X 2)` is homogeneous of degree `d`. -/
theorem isHomogeneous_aeval_nagataCoords {R : Type*} [CommRing R] {p : MvPolynomial (Fin 2) R}
    {d : ℕ} (hp : p.IsWeightedHomogeneous ![2, 1] d) :
    (MvPolynomial.aeval (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) R)
      p).IsHomogeneous d :=
  hp.aeval (isWeightedHomogeneous_nagataCoords (R := R))

end LemmaTwo

section ExampleOne

/-- The test polynomial `X 0 ^ 2 - X 1 ^ 3 + X 0 * X 1 ^ 2` in `MvPolynomial (Fin 2) R`. -/
@[expose]
noncomputable def exwwPoly {R : Type*} [CommRing R] : MvPolynomial (Fin 2) R :=
  X 0 ^ 2 - X 1 ^ 3 + X 0 * X 1 ^ 2

/-- Definitional expansion of `exwwPoly`. -/
theorem exwwPoly_def {R : Type*} [CommRing R] :
    (exwwPoly : MvPolynomial (Fin 2) R) = X 0 ^ 2 - X 1 ^ 3 + X 0 * X 1 ^ 2 := rfl

private lemma exww_deg01_ne :
    (Finsupp.single (0 : Fin 2) 2) ≠ Finsupp.single (1 : Fin 2) 3 := by
  intro h
  have hc := DFunLike.congr_fun h 0
  simp at hc

private lemma exww_deg02_ne :
    (Finsupp.single (0 : Fin 2) 2) ≠
      Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 2 := by
  intro h
  have hc := DFunLike.congr_fun h 0
  simp at hc

private lemma exww_deg12_ne :
    (Finsupp.single (1 : Fin 2) 3) ≠
      Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 2 := by
  intro h
  have hc := DFunLike.congr_fun h 0
  simp at hc

/-- Over any nontrivial commutative ring `R`, the `(2, 1)`-weighted initial form of `exwwPoly` is
`X 0 ^ 2 + X 0 * X 1 ^ 2`. -/
theorem weightInitialForm_weighted_exwwPoly {R : Type*} [CommRing R] [Nontrivial R] :
    MvPolynomial.weightInitialForm ![2, 1] (exwwPoly : MvPolynomial (Fin 2) R) =
      X 0 ^ 2 + X 0 * X 1 ^ 2 := by
  have h1 : (X 0 ^ 2 : MvPolynomial (Fin 2) R).IsWeightedHomogeneous ![2, 1] 4 := by
    convert (MvPolynomial.isWeightedHomogeneous_X R ![2, 1] 0).pow 2
    decide
  have h2 : (-X 1 ^ 3 : MvPolynomial (Fin 2) R).IsWeightedHomogeneous ![2, 1] 3 := by
    convert ((MvPolynomial.isWeightedHomogeneous_X R ![2, 1] 1).pow 3).neg
    decide
  have h3 : (X 0 * X 1 ^ 2 : MvPolynomial (Fin 2) R).IsWeightedHomogeneous ![2, 1] 4 := by
    convert (MvPolynomial.isWeightedHomogeneous_X R ![2, 1] 0).mul
      ((MvPolynomial.isWeightedHomogeneous_X R ![2, 1] 1).pow 2)
    decide
  have hd1 : (X 0 ^ 2 : MvPolynomial (Fin 2) R).weightedTotalDegree ![2, 1] = 4 := by
    have hne : (X 0 ^ 2 : MvPolynomial (Fin 2) R) ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : MvPolynomial (Fin 2) R ↦ p.coeff (Finsupp.single 0 2)) h0
      simp [MvPolynomial.X_pow_eq_monomial] at hc
    exact WithBot.coe_injective ((MvPolynomial.weightedTotalDegree_coe _ _ hne).symm.trans
      (h1.weighted_total_degree hne))
  have hd2 : (-X 1 ^ 3 : MvPolynomial (Fin 2) R).weightedTotalDegree ![2, 1] = 3 := by
    have hne : (-X 1 ^ 3 : MvPolynomial (Fin 2) R) ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : MvPolynomial (Fin 2) R ↦ p.coeff (Finsupp.single 1 3)) h0
      simp [MvPolynomial.X_pow_eq_monomial] at hc
    exact WithBot.coe_injective ((MvPolynomial.weightedTotalDegree_coe _ _ hne).symm.trans
      (h2.weighted_total_degree hne))
  have hd3 : (X 0 * X 1 ^ 2 : MvPolynomial (Fin 2) R).weightedTotalDegree ![2, 1] = 4 := by
    have hne : (X 0 * X 1 ^ 2 : MvPolynomial (Fin 2) R) ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : MvPolynomial (Fin 2) R ↦
        p.coeff (Finsupp.single 0 1 + Finsupp.single 1 2)) h0
      have hmon : (X 0 * X 1 ^ 2 : MvPolynomial (Fin 2) R) =
          monomial (Finsupp.single 0 1 + Finsupp.single 1 2) 1 := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
          one_mul]
      simp [hmon] at hc
    exact WithBot.coe_injective ((MvPolynomial.weightedTotalDegree_coe _ _ hne).symm.trans
      (h3.weighted_total_degree hne))
  have hlt : (-X 1 ^ 3 : MvPolynomial (Fin 2) R).weightedTotalDegree ![2, 1] <
      (X 0 ^ 2 : MvPolynomial (Fin 2) R).weightedTotalDegree ![2, 1] := by
    rw [hd1, hd2]
    omega
  have h12_wi : MvPolynomial.weightInitialForm ![2, 1]
      (X 0 ^ 2 - X 1 ^ 3 : MvPolynomial (Fin 2) R) = X 0 ^ 2 := by
    rw [sub_eq_add_neg, MvPolynomial.weightInitialForm_add_of_gt ![2, 1] hlt, h1.weightInitialForm]
  have h12_deg : (X 0 ^ 2 - X 1 ^ 3 : MvPolynomial (Fin 2) R).weightedTotalDegree ![2, 1] = 4 := by
    rw [← MvPolynomial.weightedTotalDegree_weightInitialForm ![2, 1], h12_wi, hd1]
  have hne_top : MvPolynomial.weightInitialForm ![2, 1]
        (X 0 ^ 2 - X 1 ^ 3 : MvPolynomial (Fin 2) R) +
      MvPolynomial.weightInitialForm ![2, 1] (X 0 * X 1 ^ 2 : MvPolynomial (Fin 2) R) ≠ 0 := by
    rw [h12_wi, h3.weightInitialForm]
    intro h0
    have hc := congrArg (fun p : MvPolynomial (Fin 2) R ↦ p.coeff (Finsupp.single 0 2)) h0
    have hmon : (X 0 * X 1 ^ 2 : MvPolynomial (Fin 2) R) =
        monomial (Finsupp.single 0 1 + Finsupp.single 1 2) 1 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
        one_mul]
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.X_pow_eq_monomial, hmon,
      MvPolynomial.coeff_monomial, ite_eq_left rfl, MvPolynomial.coeff_monomial,
      ite_eq_right exww_deg02_ne.symm, add_zero, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] at hc
    exact one_ne_zero hc
  rw [exwwPoly_def, MvPolynomial.weightInitialForm_add_of_eq ![2, 1] (h12_deg.trans hd3.symm)
    hne_top, h12_wi, h3.weightInitialForm]

/-- Over any nontrivial commutative ring `R`, the `(2, 1)`-weighted total degree of `exwwPoly`
is `4`. -/
theorem weightedTotalDegree_exwwPoly {R : Type*} [CommRing R] [Nontrivial R] :
    (exwwPoly : MvPolynomial (Fin 2) R).weightedTotalDegree ![2, 1] = 4 := by
  rw [← MvPolynomial.weightedTotalDegree_weightInitialForm ![2, 1],
    weightInitialForm_weighted_exwwPoly]
  have h1 : (X 0 ^ 2 : MvPolynomial (Fin 2) R).IsWeightedHomogeneous ![2, 1] 4 := by
    convert (MvPolynomial.isWeightedHomogeneous_X R ![2, 1] 0).pow 2
    decide
  have h3 : (X 0 * X 1 ^ 2 : MvPolynomial (Fin 2) R).IsWeightedHomogeneous ![2, 1] 4 := by
    convert (MvPolynomial.isWeightedHomogeneous_X R ![2, 1] 0).mul
      ((MvPolynomial.isWeightedHomogeneous_X R ![2, 1] 1).pow 2)
    decide
  have hsum : (X 0 ^ 2 + X 0 * X 1 ^ 2 : MvPolynomial (Fin 2) R).IsWeightedHomogeneous ![2, 1] 4 :=
    h1.add h3
  have hne : (X 0 ^ 2 + X 0 * X 1 ^ 2 : MvPolynomial (Fin 2) R) ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : MvPolynomial (Fin 2) R ↦ p.coeff (Finsupp.single 0 2)) h0
    have hmon : (X 0 * X 1 ^ 2 : MvPolynomial (Fin 2) R) =
        monomial (Finsupp.single 0 1 + Finsupp.single 1 2) 1 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
        one_mul]
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.X_pow_eq_monomial, hmon,
      MvPolynomial.coeff_monomial, ite_eq_left rfl, MvPolynomial.coeff_monomial,
      ite_eq_right exww_deg02_ne.symm, add_zero, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] at hc
    exact one_ne_zero hc
  exact WithBot.coe_injective ((MvPolynomial.weightedTotalDegree_coe _ _ hne).symm.trans
    (hsum.weighted_total_degree hne))

/-- Over any nontrivial commutative ring `R`, the ordinary (unit-weight) initial form of `exwwPoly`
is `-X 1 ^ 3 + X 0 * X 1 ^ 2`. -/
theorem weightInitialForm_one_exwwPoly {R : Type*} [CommRing R] [Nontrivial R] :
    MvPolynomial.weightInitialForm 1 (exwwPoly : MvPolynomial (Fin 2) R) =
      -X 1 ^ 3 + X 0 * X 1 ^ 2 := by
  have h1 : (X 0 ^ 2 : MvPolynomial (Fin 2) R).IsWeightedHomogeneous (1 : Fin 2 → ℕ) 2 :=
    (MvPolynomial.isHomogeneous_X R 0).pow 2
  have h2 : (-X 1 ^ 3 : MvPolynomial (Fin 2) R).IsWeightedHomogeneous (1 : Fin 2 → ℕ) 3 :=
    ((MvPolynomial.isHomogeneous_X R 1).pow 3).neg
  have h3 : (X 0 * X 1 ^ 2 : MvPolynomial (Fin 2) R).IsWeightedHomogeneous (1 : Fin 2 → ℕ) 3 :=
    (MvPolynomial.isHomogeneous_X R 0).mul ((MvPolynomial.isHomogeneous_X R 1).pow 2)
  have hd1 : (X 0 ^ 2 : MvPolynomial (Fin 2) R).weightedTotalDegree (1 : Fin 2 → ℕ) = 2 := by
    have hne : (X 0 ^ 2 : MvPolynomial (Fin 2) R) ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : MvPolynomial (Fin 2) R ↦ p.coeff (Finsupp.single 0 2)) h0
      simp [MvPolynomial.X_pow_eq_monomial] at hc
    exact WithBot.coe_injective ((MvPolynomial.weightedTotalDegree_coe _ _ hne).symm.trans
      (h1.weighted_total_degree hne))
  have hd2 : (-X 1 ^ 3 : MvPolynomial (Fin 2) R).weightedTotalDegree (1 : Fin 2 → ℕ) = 3 := by
    have hne : (-X 1 ^ 3 : MvPolynomial (Fin 2) R) ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : MvPolynomial (Fin 2) R ↦ p.coeff (Finsupp.single 1 3)) h0
      simp [MvPolynomial.X_pow_eq_monomial] at hc
    exact WithBot.coe_injective ((MvPolynomial.weightedTotalDegree_coe _ _ hne).symm.trans
      (h2.weighted_total_degree hne))
  have hd3 : (X 0 * X 1 ^ 2 : MvPolynomial (Fin 2) R).weightedTotalDegree (1 : Fin 2 → ℕ) = 3 := by
    have hne : (X 0 * X 1 ^ 2 : MvPolynomial (Fin 2) R) ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : MvPolynomial (Fin 2) R ↦
        p.coeff (Finsupp.single 0 1 + Finsupp.single 1 2)) h0
      have hmon : (X 0 * X 1 ^ 2 : MvPolynomial (Fin 2) R) =
          monomial (Finsupp.single 0 1 + Finsupp.single 1 2) 1 := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
          one_mul]
      simp [hmon] at hc
    exact WithBot.coe_injective ((MvPolynomial.weightedTotalDegree_coe _ _ hne).symm.trans
      (h3.weighted_total_degree hne))
  have hlt : (X 0 ^ 2 : MvPolynomial (Fin 2) R).weightedTotalDegree (1 : Fin 2 → ℕ) <
      (-X 1 ^ 3 : MvPolynomial (Fin 2) R).weightedTotalDegree (1 : Fin 2 → ℕ) := by
    rw [hd1, hd2]
    omega
  have h12_wi : MvPolynomial.weightInitialForm (1 : Fin 2 → ℕ)
      (X 0 ^ 2 - X 1 ^ 3 : MvPolynomial (Fin 2) R) = -X 1 ^ 3 := by
    rw [sub_eq_add_neg, MvPolynomial.weightInitialForm_add_of_lt (1 : Fin 2 → ℕ) hlt,
      h2.weightInitialForm]
  have h12_deg : (X 0 ^ 2 - X 1 ^ 3 : MvPolynomial (Fin 2) R).weightedTotalDegree
      (1 : Fin 2 → ℕ) = 3 := by
    rw [← MvPolynomial.weightedTotalDegree_weightInitialForm (1 : Fin 2 → ℕ), h12_wi, hd2]
  have hne_top : MvPolynomial.weightInitialForm (1 : Fin 2 → ℕ)
        (X 0 ^ 2 - X 1 ^ 3 : MvPolynomial (Fin 2) R) +
      MvPolynomial.weightInitialForm (1 : Fin 2 → ℕ)
        (X 0 * X 1 ^ 2 : MvPolynomial (Fin 2) R) ≠ 0 := by
    rw [h12_wi, h3.weightInitialForm]
    intro h0
    have hc := congrArg (fun p : MvPolynomial (Fin 2) R ↦ p.coeff (Finsupp.single 1 3)) h0
    have hmon : (X 0 * X 1 ^ 2 : MvPolynomial (Fin 2) R) =
        monomial (Finsupp.single 0 1 + Finsupp.single 1 2) 1 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
        one_mul]
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_neg,
      MvPolynomial.X_pow_eq_monomial, hmon, MvPolynomial.coeff_monomial, ite_eq_left rfl,
      MvPolynomial.coeff_monomial, ite_eq_right exww_deg12_ne.symm, add_zero,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    exact neg_ne_zero.mpr one_ne_zero hc
  rw [exwwPoly_def, MvPolynomial.weightInitialForm_add_of_eq (1 : Fin 2 → ℕ)
    (h12_deg.trans hd3.symm) hne_top, h12_wi, h3.weightInitialForm]

/-- Over any nontrivial commutative ring `R`, `weightInitialForm 1` does not commute with
substitution along `(X 0 * X 2 + X 1 ^ 2, X 2)` on `exwwPoly`. -/
theorem weightInitialForm_one_aeval_exwwPoly_ne {R : Type*} [CommRing R] [Nontrivial R] :
    MvPolynomial.weightInitialForm 1
        (MvPolynomial.aeval (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) R)
          (exwwPoly : MvPolynomial (Fin 2) R)) ≠
      MvPolynomial.aeval (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) R)
        (MvPolynomial.weightInitialForm 1 (exwwPoly : MvPolynomial (Fin 2) R)) := by
  rw [weightInitialForm_aeval_nagataCoords, weightInitialForm_weighted_exwwPoly,
    weightInitialForm_one_exwwPoly]
  intro heq
  have hsub : MvPolynomial.aeval
      (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) R)
        ((X 0 ^ 2 + X 0 * X 1 ^ 2 : MvPolynomial (Fin 2) R) -
          (-X 1 ^ 3 + X 0 * X 1 ^ 2)) = 0 := by
    rw [map_sub, heq, sub_self]
  have hinj' : (X 0 ^ 2 : MvPolynomial (Fin 2) R) = -X 1 ^ 3 :=
    add_right_cancel (sub_eq_zero.mp
      ((algebraicIndependent_nagataCoords (R := R)).eq_zero_of_aeval_eq_zero _ hsub))
  have hc := congrArg (fun p : MvPolynomial (Fin 2) R ↦ p.coeff (Finsupp.single 0 2)) hinj'
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_neg, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.coeff_monomial, ite_eq_left rfl, MvPolynomial.coeff_monomial,
    ite_eq_right exww_deg01_ne.symm, neg_zero] at hc
  exact one_ne_zero hc

end ExampleOne

section CorollaryOneAndExamples

/-- Chain rule for `pderiv 0` of `p(X 0 * X 2 + X 1 ^ 2, X 2)`. -/
theorem pderiv_zero_aeval_nagataCoords {R : Type*} [CommRing R] (q : MvPolynomial (Fin 2) R) :
    MvPolynomial.pderiv 0
        (MvPolynomial.aeval (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) R) q) =
      X 2 * MvPolynomial.aeval (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) R)
        (MvPolynomial.pderiv 0 q) := by
  rw [MvPolynomial.pderiv_aeval, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_add, MvPolynomial.pderiv_X,
    Pi.single_apply, Derivation.leibniz_pow, nsmul_eq_mul, Nat.cast_ofNat]
  simp [mul_comm]

/-- Chain rule for `pderiv 1` of `p(X 0 * X 2 + X 1 ^ 2, X 2)`. -/
theorem pderiv_one_aeval_nagataCoords {R : Type*} [CommRing R] (q : MvPolynomial (Fin 2) R) :
    MvPolynomial.pderiv 1
        (MvPolynomial.aeval (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) R) q) =
      2 * X 1 * MvPolynomial.aeval (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) R)
        (MvPolynomial.pderiv 0 q) := by
  rw [MvPolynomial.pderiv_aeval, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_add, MvPolynomial.pderiv_X,
    Pi.single_apply, Derivation.leibniz_pow, nsmul_eq_mul, Nat.cast_ofNat]
  simp [mul_comm]

/-- Over a characteristic-zero field `F`, if `p : MvPolynomial (Fin 2) F` satisfies
`pderiv 0 (weightInitialForm ![2, 1] p) ≠ 0`, then `nagataAlgEquiv p` is a wild automorphism
(`nagataAlgEquiv p ∉ MvPolynomial.tameSubgroup (Fin 3) F`). -/
theorem not_mem_tameSubgroup_nagataAlgEquiv_of_pderiv_ne_zero {F : Type*} [Field F] [CharZero F]
    {p : MvPolynomial (Fin 2) F}
    (hp : MvPolynomial.pderiv 0 (MvPolynomial.weightInitialForm ![2, 1] p) ≠ 0) :
    nagataAlgEquiv p ∉ MvPolynomial.tameSubgroup (Fin 3) F := by
  set φ : MvPolynomial (Fin 3) F :=
    MvPolynomial.aeval (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) F) p
  refine not_mem_tameSubgroup_of_pderiv_weightInitialForm φ (nagataAlgEquiv p)
    (nagataAlgEquiv_X p) (Or.inl ?_)
  rw [show MvPolynomial.weightInitialForm 1 φ =
      MvPolynomial.aeval (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) F)
        (MvPolynomial.weightInitialForm ![2, 1] p) from weightInitialForm_aeval_nagataCoords p]
  rw [pderiv_zero_aeval_nagataCoords]
  have haeval_ne : MvPolynomial.aeval
      (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) F)
        (MvPolynomial.pderiv 0 (MvPolynomial.weightInitialForm ![2, 1] p)) ≠ 0 := by
    intro h0
    exact hp (algebraicIndependent_nagataCoords.eq_zero_of_aeval_eq_zero _ h0)
  exact mul_ne_zero (MvPolynomial.X_ne_zero 2) haeval_ne

/-- Over a characteristic-zero field `F`, for every `n ≥ 1`, the generalized Nagata automorphism
`nagataAlgEquiv ((X 0 : MvPolynomial (Fin 2) F) ^ n)` associated to
`φ = (X 0 * X 2 + X 1 ^ 2) ^ n` is wild. -/
theorem not_mem_tameSubgroup_nagataAlgEquiv_X_zero_pow {F : Type*} [Field F] [CharZero F]
    {n : ℕ} (hn : 1 ≤ n) :
    nagataAlgEquiv ((X 0 : MvPolynomial (Fin 2) F) ^ n) ∉ MvPolynomial.tameSubgroup (Fin 3) F := by
  refine not_mem_tameSubgroup_nagataAlgEquiv_of_pderiv_ne_zero ?_
  have hhom : ((X 0 : MvPolynomial (Fin 2) F) ^ n).IsWeightedHomogeneous ![2, 1] (2 * n) := by
    convert (MvPolynomial.isWeightedHomogeneous_X F ![2, 1] 0).pow n using 1
    simp [smul_eq_mul, mul_comm]
  rw [hhom.weightInitialForm ![2, 1]]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hder : MvPolynomial.pderiv 0 ((X 0 : MvPolynomial (Fin 2) F) ^ (m + 1)) =
      MvPolynomial.C ((m + 1 : ℕ) : F) * X 0 ^ m := by
    rw [Derivation.leibniz_pow, MvPolynomial.pderiv_X_self, smul_eq_mul, mul_one, nsmul_eq_mul,
      Nat.add_sub_cancel, MvPolynomial.C_eq_natCast]
  rw [hder]
  have hcast : ((m + 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  exact mul_ne_zero (MvPolynomial.C_ne_zero.mpr hcast)
    (pow_ne_zero m (MvPolynomial.X_ne_zero 0))

/-- The classical Nagata automorphism of `MvPolynomial (Fin 3) R`. -/
@[expose]
noncomputable def classicalNagataAlgEquiv {R : Type*} [CommRing R] :
    MvPolynomial (Fin 3) R ≃ₐ[R] MvPolynomial (Fin 3) R :=
  isPolyInverse_classicalNagataMap.algEquiv

/-- Definitional expansion of `classicalNagataAlgEquiv`. -/
theorem classicalNagataAlgEquiv_def {R : Type*} [CommRing R] :
    (classicalNagataAlgEquiv : MvPolynomial (Fin 3) R ≃ₐ[R] MvPolynomial (Fin 3) R) =
      isPolyInverse_classicalNagataMap.algEquiv := rfl

/-- Action of `classicalNagataAlgEquiv` on coordinate variables `X i`. -/
@[simp]
theorem classicalNagataAlgEquiv_X {R : Type*} [CommRing R] (i : Fin 3) :
    (classicalNagataAlgEquiv : MvPolynomial (Fin 3) R ≃ₐ[R] MvPolynomial (Fin 3) R) (X i) =
      classicalNagataMap i :=
  isPolyInverse_classicalNagataMap.algEquiv_X i

/-- `classicalNagataAlgEquiv` coincides with `nagataAlgEquiv (X 0)`. -/
theorem classicalNagataAlgEquiv_eq_nagataAlgEquiv {R : Type*} [CommRing R] :
    (classicalNagataAlgEquiv : MvPolynomial (Fin 3) R ≃ₐ[R] MvPolynomial (Fin 3) R) =
      nagataAlgEquiv (X 0) := by
  refine AlgEquiv.ext fun p ↦ ?_
  change (classicalNagataAlgEquiv.toAlgHom :
      MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 3) R) p =
    (nagataAlgEquiv (X 0)).toAlgHom p
  refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦ ?_) p
  change classicalNagataAlgEquiv (X i) = nagataAlgEquiv (X 0) (X i)
  rw [classicalNagataAlgEquiv_X, nagataAlgEquiv_X, classicalNagataMap_def,
    classicalNagataPhi_eq_aeval]

/-- Over any characteristic-zero field `F`, the classical Nagata automorphism
`classicalNagataAlgEquiv` is wild. -/
theorem classicalNagataAlgEquiv_not_mem_tameSubgroup {F : Type*} [Field F] [CharZero F] :
    (classicalNagataAlgEquiv : MvPolynomial (Fin 3) F ≃ₐ[F] MvPolynomial (Fin 3) F) ∉
      MvPolynomial.tameSubgroup (Fin 3) F := by
  rw [classicalNagataAlgEquiv_eq_nagataAlgEquiv]
  simpa using not_mem_tameSubgroup_nagataAlgEquiv_X_zero_pow (F := F) (n := 1) le_rfl

/-- Over any characteristic-zero field `F`, the Nagata automorphism `nagataAlgEquiv exwwPoly`
associated to `exwwPoly = X 0 ^ 2 - X 1 ^ 3 + X 0 * X 1 ^ 2` is wild. -/
theorem not_mem_tameSubgroup_nagataAlgEquiv_exwwPoly {F : Type*} [Field F] [CharZero F] :
    nagataAlgEquiv (exwwPoly : MvPolynomial (Fin 2) F) ∉ MvPolynomial.tameSubgroup (Fin 3) F := by
  refine not_mem_tameSubgroup_nagataAlgEquiv_of_pderiv_ne_zero ?_
  rw [weightInitialForm_weighted_exwwPoly]
  have hder : MvPolynomial.pderiv 0 (X 0 ^ 2 + X 0 * X 1 ^ 2 : MvPolynomial (Fin 2) F) =
      2 * X 0 + X 1 ^ 2 := by
    simp only [map_add, Derivation.leibniz_pow, Derivation.leibniz, MvPolynomial.pderiv_X,
      Pi.single_apply, smul_eq_mul]
    simp [mul_comm]
  rw [hder]
  intro h0
  have hc := congrArg (fun p : MvPolynomial (Fin 2) F ↦ p.coeff (Finsupp.single 1 2)) h0
  have hne01 : (Finsupp.single (0 : Fin 2) 1) ≠ Finsupp.single (1 : Fin 2) 2 := by
    intro h
    have hx := DFunLike.congr_fun h 0
    simp at hx
  have h2x0 : (2 * X 0 : MvPolynomial (Fin 2) F) = MvPolynomial.C (2 : F) * X 0 := by
    rw [map_ofNat]
  rw [h2x0, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_X, ite_eq_right hne01, mul_zero, zero_add, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.coeff_monomial, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply] at hc
  exact one_ne_zero hc

end CorollaryOneAndExamples

end Papers.arxiv_2401_12523
