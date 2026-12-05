module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Mu, Volkmar Welker, "Total positivity
   and two inequalities by Athanasiadis and Tzanaki", arXiv:2404.03500 (arXiv:2404.03500v1),
   https://arxiv.org/abs/2404.03500. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.Basic
public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.DehnSommerville
public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.HVector
public import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion
public import Papers.arxiv_2404_03500.TotalPositivity
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic

import PaperLib.AlgebraicTopology.SimplicialComplex.SimplexTriangulation.Constructions
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Realization

/-!
# Face-Uniform Triangulations, `h`-Vector Transformations, and Athanasiadis–Tzanaki Inequalities

Formalization under standard Lean axioms of simplicial `f`- and `h`-vectors, the two
Athanasiadis–Tzanaki ratio inequalities, Dehn–Sommerville equality for Eulerian sphere complexes,
genuine geometric face-uniform triangulations, and the `h`-vector transformation matrix `H_F`
satisfying `h^{K'} = H_F h^K` from Section 1 and Section 2 of Lili Mu and Volkmar Welker, *Total
positivity and two inequalities by Athanasiadis and Tzanaki* (`arXiv:2404.03500v1`).

## Main declarations

* `Papers.«arxiv-2404.03500».paperFPolynomial`, `Papers.«arxiv-2404.03500».paperHPolynomial`,
  `Papers.«arxiv-2404.03500».hVec`, `Papers.«arxiv-2404.03500».SatisfiesAthTzaOne`,
  `Papers.«arxiv-2404.03500».ComplexSatisfiesAthTzaOne`,
  `Papers.«arxiv-2404.03500».SatisfiesAthTzaTwo`,
  `Papers.«arxiv-2404.03500».ComplexSatisfiesAthTzaTwo`
* `Papers.«arxiv-2404.03500».hVec_rev_eq_of_isEulerianSphere`,
  `Papers.«arxiv-2404.03500».complexSatisfiesAthTzaOne_of_isEulerianSphere`,
  `Papers.«arxiv-2404.03500».complexSatisfiesAthTzaOne_simplexBoundary`,
  `Papers.«arxiv-2404.03500».complexSatisfiesAthTzaTwo_cone_simplexBoundary`
* `Papers.«arxiv-2404.03500».IsGeometricSubdivisionIn`,
  `Papers.«arxiv-2404.03500».FaceUniformTriangulation`,
  `Papers.«arxiv-2404.03500».IsFaceUniformSubdivisionOf`,
  `Papers.«arxiv-2404.03500».idFaceUniformTriangulation`,
  `Papers.«arxiv-2404.03500».isFaceUniformSubdivisionOf_of_bijectivePlacement`,
  `Papers.«arxiv-2404.03500».faceUniformTriangulationOfBijectivePlacement`
* `Papers.«arxiv-2404.03500».interiorFaceCount`, `Papers.«arxiv-2404.03500».fToHMatrix`,
  `Papers.«arxiv-2404.03500».hToFMatrix`, `Papers.«arxiv-2404.03500».fcMatrix`,
  `Papers.«arxiv-2404.03500».intHMatrix`, `Papers.«arxiv-2404.03500».hMatrix`,
  `Papers.«arxiv-2404.03500».hVec_eq_hMatrix_mulVec`

## Source correspondence

* `main.tex` (`arXiv:2404.03500v1`): lines 158–183
  (`\eqref{eq:athtza}` and `\eqref{eq:athtza2}`) and lines 229–268 (face-uniform triangulations
  and first half of Proposition 2.1 `[Atha22]`).

## Formalization notes

None.
-/

public section

open scoped Matrix BigOperators

universe u

namespace Papers.arxiv_2404_03500

/-! ### 1. Reversed `f`- and `h`-polynomials, Equations `(1)` and `(2)`, and Eulerian spheres -/

section AthTzaInequalities

private lemma val_rev_eq {d : ℕ} (i : Fin (d + 1)) : i.rev.val = d - i.val := by
  cases i; simp [Fin.rev]

private lemma coeff_revSum (g : ℕ → ℤ) (d m : ℕ) :
    (∑ i ∈ Finset.range (d + 1), Polynomial.C (g i) * Polynomial.X ^ (d - i)).coeff m =
      if m ≤ d then g (d - m) else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hm : m ≤ d
  · rw [ite_eq_left hm, Finset.sum_eq_single (d - m)
      (fun i hi hne ↦ by have := Finset.mem_range.mp hi; exact ite_eq_right (by omega))
      (fun hmem ↦ absurd (Finset.mem_range.mpr (by omega)) hmem), ite_eq_left (by omega)]
  · rw [ite_eq_right hm]; exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right (by omega)

/-- Reversed-degree `f`-polynomial `f^Δ(X) = ∑_{i = 0}^d \tilde{f}_i(K) X^{d - i}` in `ℤ[X]`. -/
noncomputable def paperFPolynomial {ι : Type*} (K : PreAbstractSimplicialComplex ι) (d : ℕ) :
    Polynomial ℤ :=
  ∑ i ∈ Finset.range (d + 1), Polynomial.C (K.augFaceCount i : ℤ) * Polynomial.X ^ (d - i)

theorem paperFPolynomial_def {ι : Type*} (K : PreAbstractSimplicialComplex ι) (d : ℕ) :
    paperFPolynomial K d =
      ∑ i ∈ Finset.range (d + 1),
        Polynomial.C (K.augFaceCount i : ℤ) * Polynomial.X ^ (d - i) := by rfl

@[simp, grind =]
theorem coeff_paperFPolynomial {ι : Type*} (K : PreAbstractSimplicialComplex ι) (d m : ℕ) :
    (paperFPolynomial K d).coeff m = if m ≤ d then (K.augFaceCount (d - m) : ℤ) else 0 :=
  coeff_revSum (fun i ↦ (K.augFaceCount i : ℤ)) d m

/-- Reversed-degree `h`-polynomial `h^Δ(X) = f^Δ(X - 1)` in `ℤ[X]`. -/
noncomputable def paperHPolynomial {ι : Type*} (K : PreAbstractSimplicialComplex ι) (d : ℕ) :
    Polynomial ℤ :=
  (paperFPolynomial K d).comp (Polynomial.X - 1)

theorem paperHPolynomial_def {ι : Type*} (K : PreAbstractSimplicialComplex ι) (d : ℕ) :
    paperHPolynomial K d = (paperFPolynomial K d).comp (Polynomial.X - 1) := by rfl

/-- Expanding `f^Δ(X - 1)` yields `∑_{i = 0}^d h_i(K, d) X^{d - i}`. -/
theorem paperHPolynomial_eq_sum_hNumber {ι : Type*} (K : PreAbstractSimplicialComplex ι) (d : ℕ) :
    paperHPolynomial K d =
      ∑ i ∈ Finset.range (d + 1), Polynomial.C (K.hNumber d i) * Polynomial.X ^ (d - i) := by
  have hcomp : paperHPolynomial K d =
      ∑ j ∈ Finset.range (d + 1),
        Polynomial.C (K.augFaceCount j : ℤ) * (Polynomial.X - 1) ^ (d - j) := by
    rw [paperHPolynomial_def, paperFPolynomial_def, Polynomial.sum_comp]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp]
  rw [hcomp]; ext m; rw [coeff_revSum]
  by_cases hm : m ≤ d
  · rw [K.coeff_sum_augFaceCount_X_sub_one_pow hm, ite_eq_left hm]
  · rw [ite_eq_right hm, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt, mul_zero]
    have hdeg := Polynomial.natDegree_pow_le (p := (Polynomial.X - 1 : Polynomial ℤ)) (n := d - j)
    have hX1 : (Polynomial.X - 1 : Polynomial ℤ).natDegree ≤ 1 := by compute_degree!
    have := Nat.mul_le_mul_left (d - j) hX1; omega

@[simp, grind =]
theorem coeff_paperHPolynomial {ι : Type*} (K : PreAbstractSimplicialComplex ι) (d m : ℕ) :
    (paperHPolynomial K d).coeff m = if m ≤ d then K.hNumber d (d - m) else 0 := by
  rw [paperHPolynomial_eq_sum_hNumber]; exact coeff_revSum (K.hNumber d) d m

/-- The real `h`-vector `(h_0(K, d), …, h_d(K, d)) : Fin (d + 1) → ℝ` of `K` at rank `d`. -/
noncomputable def hVec {ι : Type*} (K : PreAbstractSimplicialComplex ι) (d : ℕ) :
    Fin (d + 1) → ℝ := fun i ↦ (K.hNumber d i.val : ℝ)

theorem hVec_def {ι : Type*} (K : PreAbstractSimplicialComplex ι) (d : ℕ) :
    hVec K d = fun i ↦ (K.hNumber d i.val : ℝ) := by rfl

@[simp, grind =]
theorem hVec_apply {ι : Type*} (K : PreAbstractSimplicialComplex ι) (d : ℕ) (i : Fin (d + 1)) :
    hVec K d i = (K.hNumber d i.val : ℝ) := by rfl

@[grind =]
theorem hVec_zero {ι : Type*} (K : PreAbstractSimplicialComplex ι) (d : ℕ) :
    hVec K d 0 = 1 := by simp [hVec_apply]

/-- First Athanasiadis–Tzanaki ratio condition on `h : Fin (d + 1) → ℝ`. -/
def SatisfiesAthTzaOne {d : ℕ} (h : Fin (d + 1) → ℝ) : Prop :=
  (∀ i : Fin (d + 1), 0 < h i) ∧
    ∀ ⦃i j : Fin (d + 1)⦄, i ≤ j → h i / h i.rev ≤ h j / h j.rev

theorem satisfiesAthTzaOne_def {d : ℕ} (h : Fin (d + 1) → ℝ) :
    SatisfiesAthTzaOne h ↔
      (∀ i : Fin (d + 1), 0 < h i) ∧
        ∀ ⦃i j : Fin (d + 1)⦄, i ≤ j → h i / h i.rev ≤ h j / h j.rev := Iff.rfl

/-- First Athanasiadis–Tzanaki ratio condition on `K` at rank `d`. -/
def ComplexSatisfiesAthTzaOne {ι : Type*} (K : PreAbstractSimplicialComplex ι) (d : ℕ) : Prop :=
  SatisfiesAthTzaOne (hVec K d)

theorem complexSatisfiesAthTzaOne_def {ι : Type*} (K : PreAbstractSimplicialComplex ι) (d : ℕ) :
    ComplexSatisfiesAthTzaOne K d ↔ SatisfiesAthTzaOne (hVec K d) := Iff.rfl

@[simp, grind =]
theorem complexSatisfiesAthTzaOne_iff {ι : Type*} {K : PreAbstractSimplicialComplex ι} {d : ℕ} :
    ComplexSatisfiesAthTzaOne K d ↔
      (∀ i : Fin (d + 1), 0 < hVec K d i) ∧
        ∀ ⦃i j : Fin (d + 1)⦄, i ≤ j → hVec K d i / hVec K d i.rev ≤ hVec K d j / hVec K d j.rev :=
  Iff.rfl

/-- Equivalence of `SatisfiesAthTzaOne` with consecutive cross-multiplied inequalities. -/
theorem satisfiesAthTzaOne_iff_consecutive_mul {d : ℕ} (h : Fin (d + 1) → ℝ) :
    SatisfiesAthTzaOne h ↔
      (∀ i : Fin (d + 1), 0 < h i) ∧
        ∀ i : Fin d, h i.castSucc * h i.succ.rev ≤ h i.succ * h i.castSucc.rev := by
  refine ⟨fun ⟨hpos, hmono⟩ ↦ ⟨hpos, fun i ↦ ?_⟩, fun ⟨hpos, hstep⟩ ↦ ⟨hpos, ?_⟩⟩
  · exact (div_le_div_iff₀ (hpos i.castSucc.rev) (hpos i.succ.rev)).mp
      (hmono (Fin.castSucc_le_succ i))
  · exact (Fin.monotone_iff_le_succ (f := fun i : Fin (d + 1) ↦ h i / h i.rev)).mpr fun i ↦
      (div_le_div_iff₀ (hpos i.castSucc.rev) (hpos i.succ.rev)).mpr (hstep i)

/-- Second Athanasiadis–Tzanaki ratio condition on `h : Fin (d + 1) → ℝ`. -/
def SatisfiesAthTzaTwo {d : ℕ} (h : Fin (d + 1) → ℝ) : Prop :=
  0 < h 0 ∧ (∀ i : Fin (d + 1), 0 < i.val → i.val < d → 0 < h i) ∧ h (Fin.last d) = 0 ∧
    ∀ ⦃i j : Fin (d + 1)⦄, 0 < i.val → i ≤ j → j.val < d → h j / h j.rev ≤ h i / h i.rev

theorem satisfiesAthTzaTwo_def {d : ℕ} (h : Fin (d + 1) → ℝ) :
    SatisfiesAthTzaTwo h ↔
      0 < h 0 ∧ (∀ i : Fin (d + 1), 0 < i.val → i.val < d → 0 < h i) ∧ h (Fin.last d) = 0 ∧
        ∀ ⦃i j : Fin (d + 1)⦄, 0 < i.val → i ≤ j → j.val < d →
          h j / h j.rev ≤ h i / h i.rev := Iff.rfl

/-- Second Athanasiadis–Tzanaki ratio condition on `K` at rank `d`. -/
def ComplexSatisfiesAthTzaTwo {ι : Type*} (K : PreAbstractSimplicialComplex ι) (d : ℕ) : Prop :=
  (∀ i : Fin (d + 1), 0 < i.val → i.val < d → 0 < hVec K d i) ∧ hVec K d (Fin.last d) = 0 ∧
    ∀ ⦃i j : Fin (d + 1)⦄, 0 < i.val → i ≤ j → j.val < d →
      hVec K d j / hVec K d j.rev ≤ hVec K d i / hVec K d i.rev

theorem complexSatisfiesAthTzaTwo_def {ι : Type*} (K : PreAbstractSimplicialComplex ι) (d : ℕ) :
    ComplexSatisfiesAthTzaTwo K d ↔
      (∀ i : Fin (d + 1), 0 < i.val → i.val < d → 0 < hVec K d i) ∧ hVec K d (Fin.last d) = 0 ∧
        ∀ ⦃i j : Fin (d + 1)⦄, 0 < i.val → i ≤ j → j.val < d →
          hVec K d j / hVec K d j.rev ≤ hVec K d i / hVec K d i.rev := Iff.rfl

@[simp, grind =]
theorem complexSatisfiesAthTzaTwo_iff_satisfiesAthTzaTwo {ι : Type*}
    (K : PreAbstractSimplicialComplex ι) (d : ℕ) :
    ComplexSatisfiesAthTzaTwo K d ↔ SatisfiesAthTzaTwo (hVec K d) := by
  rw [complexSatisfiesAthTzaTwo_def, satisfiesAthTzaTwo_def, hVec_zero]
  exact ⟨fun h ↦ ⟨zero_lt_one, h⟩, fun h ↦ h.2⟩

/-- Equivalence of `SatisfiesAthTzaTwo` with consecutive interior cross-multiplied inequalities. -/
theorem satisfiesAthTzaTwo_iff_consecutive_mul {d : ℕ} (h : Fin (d + 1) → ℝ) :
    SatisfiesAthTzaTwo h ↔
      0 < h 0 ∧ (∀ i : Fin (d + 1), 0 < i.val → i.val < d → 0 < h i) ∧ h (Fin.last d) = 0 ∧
        ∀ i : Fin d, 0 < i.val → i.val + 1 < d →
          h i.succ * h i.castSucc.rev ≤ h i.castSucc * h i.succ.rev := by
  refine ⟨fun ⟨h0, hint, hlast, hanti⟩ ↦ ⟨h0, hint, hlast, fun i hi0 hid ↦ ?_⟩,
    fun ⟨h0, hint, hlast, hstep⟩ ↦ ⟨h0, hint, hlast, fun i j hi0 hij hjd ↦ ?_⟩⟩
  · exact (div_le_div_iff₀
      (hint i.succ.rev (by rw [val_rev_eq, Fin.val_succ]; omega)
        (by rw [val_rev_eq, Fin.val_succ]; omega))
      (hint i.castSucc.rev (by rw [val_rev_eq, Fin.val_castSucc]; omega)
        (by rw [val_rev_eq, Fin.val_castSucc]; omega))).mp
      (hanti (by rw [Fin.val_castSucc]; omega) (Fin.castSucc_le_succ i)
        (by rw [Fin.val_succ]; omega))
  · have hchain : ∀ (k : ℕ) {a b : Fin (d + 1)}, 0 < a.val → b.val < d → a.val + k = b.val →
        h b / h b.rev ≤ h a / h a.rev := by
      intro k; induction k with
      | zero => intro a b _ _ hab; rw [show a = b from Fin.ext (by omega)]
      | succ k ih =>
        intro a b ha0 hbd hab
        let a_idx : Fin d := ⟨a.val, by omega⟩
        have ha_val : a_idx.val = a.val := rfl
        refine (ih (a := a_idx.succ) (by rw [Fin.val_succ, ha_val]; omega) hbd
          (by rw [Fin.val_succ, ha_val]; omega)).trans ?_
        rw [show a = a_idx.castSucc from Fin.ext rfl]
        exact (div_le_div_iff₀
          (hint a_idx.succ.rev (by rw [val_rev_eq, Fin.val_succ, ha_val]; omega)
            (by rw [val_rev_eq, Fin.val_succ, ha_val]; omega))
          (hint a_idx.castSucc.rev (by rw [val_rev_eq, Fin.val_castSucc, ha_val]; omega)
            (by rw [val_rev_eq, Fin.val_castSucc, ha_val]; omega))).mpr
          (hstep a_idx ha0 (by rw [ha_val]; omega))
    have : i.val ≤ j.val := hij
    exact hchain (j.val - i.val) hi0 hjd (by omega)

/-- Dehn–Sommerville symmetry `hVec K d i.rev = hVec K d i` on Eulerian sphere complexes. -/
theorem hVec_rev_eq_of_isEulerianSphere {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (hK : K.IsEulerianSphere d)
    (i : Fin (d + 1)) : hVec K d i.rev = hVec K d i := by
  rw [hVec_apply, hVec_apply, val_rev_eq, hK.hNumber_sub_eq (Nat.lt_succ_iff.mp i.isLt)]

/-- Every Eulerian sphere complex of rank `d` with positive `h`-numbers satisfies the first
Athanasiadis–Tzanaki condition with ratio `1` and `h_d = 1`. -/
theorem complexSatisfiesAthTzaOne_of_isEulerianSphere {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (hK : K.IsEulerianSphere d)
    (hpos : ∀ i : Fin (d + 1), 0 < K.hNumber d i.val) :
    ComplexSatisfiesAthTzaOne K d ∧
      (∀ i : Fin (d + 1), hVec K d i / hVec K d i.rev = 1) ∧ hVec K d (Fin.last d) = 1 := by
  have hposR : ∀ i : Fin (d + 1), 0 < hVec K d i := fun i ↦ Int.cast_pos.mpr (hpos i)
  have hrat : ∀ i : Fin (d + 1), hVec K d i / hVec K d i.rev = 1 := fun i ↦ by
    rw [hVec_rev_eq_of_isEulerianSphere hK i, div_self (hposR i).ne']
  refine ⟨⟨hposR, fun i j _ ↦ by rw [hrat i, hrat j]⟩, hrat, ?_⟩
  rw [← hVec_rev_eq_of_isEulerianSphere hK (Fin.last d),
    show (Fin.last d).rev = 0 by ext; simp, hVec_zero]

/-- `∂Δ^d` unconditionally satisfies the first Athanasiadis–Tzanaki condition at rank `d`. -/
theorem complexSatisfiesAthTzaOne_simplexBoundary {ι : Type*}
    {V : Finset ι} {d : ℕ} (hV : V.card = d + 1) :
    ComplexSatisfiesAthTzaOne (PreAbstractSimplicialComplex.simplexBoundary V) d := by
  classical
  refine (complexSatisfiesAthTzaOne_of_isEulerianSphere
    (PreAbstractSimplicialComplex.isEulerianSphere_simplexBoundary hV) fun i ↦ ?_).1
  rw [PreAbstractSimplicialComplex.hNumber_simplexBoundary hV (Nat.lt_succ_iff.mp i.isLt)]
  exact zero_lt_one

/-- `cone (simplexBoundary V)` (`#V = d ≥ 1`) unconditionally satisfies the second
Athanasiadis–Tzanaki condition at rank `d`. -/
theorem complexSatisfiesAthTzaTwo_cone_simplexBoundary {ι : Type*}
    {V : Finset ι} {d : ℕ} (hd : 1 ≤ d) (hV : V.card = d) :
    ComplexSatisfiesAthTzaTwo
      (PreAbstractSimplicialComplex.cone (PreAbstractSimplicialComplex.simplexBoundary V)) d := by
  have hh : ∀ k : ℕ, (PreAbstractSimplicialComplex.cone
      (PreAbstractSimplicialComplex.simplexBoundary V)).hNumber d k =
      if k < d then 1 else 0 := fun k ↦ by
    have hcone := PreAbstractSimplicialComplex.hNumber_cone (d := d - 1)
      (PreAbstractSimplicialComplex.finite_faces_simplexBoundary V)
      (fun σ hσ ↦ by
        have := Finset.card_lt_card (PreAbstractSimplicialComplex.mem_simplexBoundary.mp hσ).2
        omega) k
    rw [show d - 1 + 1 = d by omega] at hcone; rw [hcone]
    split_ifs with hkd
    · exact PreAbstractSimplicialComplex.hNumber_simplexBoundary (by omega) (by omega)
    · exact PreAbstractSimplicialComplex.hNumber_eq_zero_of_lt (by omega)
  refine ⟨fun i _ hid ↦ by rw [hVec_apply, hh i.val, ite_eq_left hid]; norm_num,
    by rw [hVec_apply, Fin.val_last, hh d, ite_eq_right (lt_irrefl d)]; norm_num,
    fun i j hi0 hij hjd ↦ ?_⟩
  have hij_val : i.val ≤ j.val := hij
  rw [hVec_apply, hVec_apply, hVec_apply, hVec_apply,
    hh j.val, hh j.rev.val, hh i.val, hh i.rev.val,
    ite_eq_left hjd, ite_eq_left (by rw [val_rev_eq]; omega),
    ite_eq_left (lt_of_le_of_lt hij_val hjd), ite_eq_left (by rw [val_rev_eq]; omega)]

end AthTzaInequalities

/-! ### 2. Genuine geometric face-uniform subdivisions and triangulations -/

section GeometricSubdivisions

/-- `K'` is a genuine geometric subdivision of `K` realized by geometric simplicial complexes
`G, G' : Geometry.SimplicialComplex ℝ E` via vertex embeddings `v : ι ↪ E` and `v' : ι' ↪ E`. -/
def IsGeometricSubdivisionIn {ι ι' : Type*} (E : Type*) [AddCommGroup E] [Module ℝ E]
    (K : PreAbstractSimplicialComplex ι) (K' : PreAbstractSimplicialComplex ι')
    (G G' : Geometry.SimplicialComplex ℝ E) (v : ι ↪ E) (v' : ι' ↪ E) : Prop :=
  (∀ τ : Finset E, τ ∈ G.faces ↔ ∃ σ ∈ K, σ.map v = τ) ∧
    (∀ τ : Finset E, τ ∈ G'.faces ↔ ∃ ρ ∈ K', ρ.map v' = τ) ∧
    G.space = G'.space ∧
    ∀ σ ∈ G.faces, convexHull ℝ (σ : Set E) =
      ⋃ (τ ∈ G'.faces) (_ : convexHull ℝ (τ : Set E) ⊆ convexHull ℝ (σ : Set E)),
        convexHull ℝ (τ : Set E)

theorem isGeometricSubdivisionIn_def {ι ι' : Type*} (E : Type*) [AddCommGroup E] [Module ℝ E]
    (K : PreAbstractSimplicialComplex ι) (K' : PreAbstractSimplicialComplex ι')
    (G G' : Geometry.SimplicialComplex ℝ E) (v : ι ↪ E) (v' : ι' ↪ E) :
    IsGeometricSubdivisionIn E K K' G G' v v' ↔
      (∀ τ : Finset E, τ ∈ G.faces ↔ ∃ σ ∈ K, σ.map v = τ) ∧
        (∀ τ : Finset E, τ ∈ G'.faces ↔ ∃ ρ ∈ K', ρ.map v' = τ) ∧
        G.space = G'.space ∧
        ∀ σ ∈ G.faces, convexHull ℝ (σ : Set E) =
          ⋃ (τ ∈ G'.faces) (_ : convexHull ℝ (τ : Set E) ⊆ convexHull ℝ (σ : Set E)),
            convexHull ℝ (τ : Set E) := Iff.rfl

/-- Standard coordinate vertex `e_c` of `Fin d →₀ ℝ`. -/
noncomputable def stdFinsuppVertex (d : ℕ) (c : Fin d) : Fin d →₀ ℝ := Finsupp.single c 1

@[simp, grind =]
theorem stdFinsuppVertex_apply (d : ℕ) (c i : Fin d) :
    stdFinsuppVertex d c i = if c = i then 1 else 0 := by
  simp [stdFinsuppVertex, Finsupp.single_apply]

theorem stdFinsuppVertex_injective (d : ℕ) : Function.Injective (stdFinsuppVertex d) :=
  Finsupp.single_left_injective one_ne_zero

/-- Membership in the convex hull of a coordinate face `s.image (stdFinsuppVertex d)`. -/
theorem mem_convexHull_stdFinsuppVertex_iff {d : ℕ} {s : Finset (Fin d)}
    {y : Fin d →₀ ℝ} :
    y ∈ convexHull ℝ ((s.image (stdFinsuppVertex d) : Finset (Fin d →₀ ℝ)) : Set (Fin d →₀ ℝ)) ↔
      (∀ c, 0 ≤ y c) ∧ y.sum (fun _ r ↦ r) = 1 ∧ y.support ⊆ s := by
  rw [Finset.coe_image]
  exact AbstractSimplicialComplex.mem_standardSimplex_iff

/-- A face-uniform triangulation `F` in dimension `d - 1`, witnessed by a genuine finite geometric
subdivision `model` of the standard `(d - 1)`-simplex in `Fin d →₀ ℝ`. -/
structure FaceUniformTriangulation (d : ℕ) where
  /-- Closed face-count array `f i j` (`0 ≤ i ≤ j < d`). -/
  f : ℕ → ℕ → ℕ
  /-- Genuine geometric simplicial complex in `Fin d →₀ ℝ` subdividing `Δ^{d - 1}`. -/
  model : Geometry.SimplicialComplex ℝ (Fin d →₀ ℝ)
  /-- Finiteness of the model subdivision. -/
  finite_model : model.faces.Finite
  /-- The underlying polyhedron of `model` equals that of the standard `(d - 1)`-simplex. -/
  space_model : model.space =
    (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ)
      (PreAbstractSimplicialComplex.simplex (Finset.univ : Finset (Fin d)))).space
  /-- Every coordinate face `Δ(s)` (`s ⊆ Fin d` nonempty) is covered by faces of `model`. -/
  face_union : ∀ ⦃s : Finset (Fin d)⦄, s.Nonempty →
    convexHull ℝ ((s.image (stdFinsuppVertex d) : Finset (Fin d →₀ ℝ)) : Set (Fin d →₀ ℝ)) =
      ⋃ (τ ∈ model.faces) (_ : convexHull ℝ (τ : Set (Fin d →₀ ℝ)) ⊆
        convexHull ℝ ((s.image (stdFinsuppVertex d) : Finset (Fin d →₀ ℝ)) : Set (Fin d →₀ ℝ))),
        convexHull ℝ (τ : Set (Fin d →₀ ℝ))
  /-- Face-uniformity on all nonempty coordinate faces `s ⊆ Fin d`. -/
  face_uniform : ∀ ⦃s : Finset (Fin d)⦄, s.Nonempty → ∀ i : ℕ,
    Set.ncard {τ : Finset (Fin d →₀ ℝ) | τ ∈ model.faces ∧
      convexHull ℝ (τ : Set (Fin d →₀ ℝ)) ⊆
        convexHull ℝ ((s.image (stdFinsuppVertex d) : Finset (Fin d →₀ ℝ)) : Set (Fin d →₀ ℝ)) ∧
      τ.card = i + 1} = f i (s.card - 1)

/-- `K'` is a face-uniform geometric subdivision of `K` governed by `F`. -/
def IsFaceUniformSubdivisionOf {d : ℕ} {ι ι' : Type u} (F : FaceUniformTriangulation d)
    (K : PreAbstractSimplicialComplex ι) (K' : PreAbstractSimplicialComplex ι') : Prop :=
  K.faces.Finite ∧ K'.faces.Finite ∧ (∀ σ ∈ K, σ.card ≤ d) ∧
    ∃ (E : Type u) (instG : AddCommGroup E) (instM : Module ℝ E)
      (G G' : @Geometry.SimplicialComplex ℝ E _ _ instG instM) (v : ι ↪ E) (v' : ι' ↪ E),
      @IsGeometricSubdivisionIn ι ι' E instG instM K K' G G' v v' ∧
      ∀ σ ∈ G.faces, ∀ i : ℕ,
        Set.ncard {τ : Finset E | τ ∈ G'.faces ∧
          @convexHull ℝ E _ _ instG.toAddCommMonoid instM (τ : Set E) ⊆
            @convexHull ℝ E _ _ instG.toAddCommMonoid instM (σ : Set E) ∧
          τ.card = i + 1} = F.f i (σ.card - 1)

private theorem support_linearCombination_eq_biUnion {ι κ : Type*} [DecidableEq ι]
    {p : κ → (ι →₀ ℝ)} (hp_nn : ∀ w c, 0 ≤ p w c) {x : κ →₀ ℝ} (hx_nn : ∀ w, 0 ≤ x w) :
    (Finsupp.linearCombination ℝ p x).support = x.support.biUnion fun w ↦ (p w).support := by
  classical
  ext c; rw [Finsupp.mem_support_iff, Finsupp.linearCombination_apply, Finsupp.sum,
    Finset.sum_apply', Finset.mem_biUnion]
  simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.mem_support_iff]
  refine ⟨fun hne ↦ ?_, fun ⟨w, hw, hpw⟩ ↦
    (Finset.sum_pos' (fun u _ ↦ mul_nonneg (hx_nn u) (hp_nn u c))
      ⟨w, Finsupp.mem_support_iff.mpr hw,
        mul_pos ((hx_nn w).lt_of_ne' hw) ((hp_nn w c).lt_of_ne' hpw)⟩).ne'⟩
  by_contra! hall
  exact hne (Finset.sum_eq_zero fun w hw ↦ by rw [hall w (Finsupp.mem_support_iff.mp hw), mul_zero])

/-- Given an abstract simplicial complex `L` on `κ` and a vertex placement `p : κ → (ι →₀ ℝ)` whose
affine extension `Realization L → (ι →₀ ℝ)` is injective, the mapped complex forms a genuine
`Geometry.SimplicialComplex ℝ (ι →₀ ℝ)`. -/
noncomputable def simplicialComplexOfInjectiveBarycentric {ι κ : Type*} [DecidableEq ι]
    (L : AbstractSimplicialComplex κ) (p : κ → (ι →₀ ℝ))
    (hinj : Function.Injective
      (fun x : AbstractSimplicialComplex.Realization L ↦ Finsupp.linearCombination ℝ p x.1)) :
    {G' : Geometry.SimplicialComplex ℝ (ι →₀ ℝ) //
      Function.Injective p ∧
        (∀ τ : Finset (ι →₀ ℝ), τ ∈ G'.faces ↔ ∃ ρ ∈ L, ρ.image p = τ) ∧
        G'.space = Set.range
          (fun x : AbstractSimplicialComplex.Realization L ↦
            Finsupp.linearCombination ℝ p x.1)} := by
  classical
  have hp_inj : Function.Injective p := fun w₁ w₂ hw ↦
    AbstractSimplicialComplex.vertex_injective L <| hinj <| by simp [hw]
  let P' := L.toPreAbstractSimplicialComplex.map p
  have hconv_eq : ∀ ρ ∈ L,
      convexHull ℝ ((ρ.image p : Finset (ι →₀ ℝ)) : Set (ι →₀ ℝ)) =
        (fun x : AbstractSimplicialComplex.Realization L ↦ Finsupp.linearCombination ℝ p x.1) ''
          {x : AbstractSimplicialComplex.Realization L | x.1.support ⊆ ρ} := by
    intro ρ hρ; ext y; simp only [Set.mem_image, Set.mem_ofPred_eq]; constructor
    · intro hy
      rw [Finset.coe_image, Set.image_eq_range,
        ← Finset.range_linearCombination_standardSimplex] at hy
      obtain ⟨z, rfl⟩ := hy
      have hsupp : z.1 ∈ Finsupp.supported ℝ ℝ (ρ : Set κ) :=
        (Finsupp.mem_supported ℝ z.1).mpr
          (AbstractSimplicialComplex.StandardSimplex.support_subset z)
      refine ⟨AbstractSimplicialComplex.faceInclusion L ⟨ρ, hρ⟩ z,
        by simpa using AbstractSimplicialComplex.StandardSimplex.support_subset z, ?_⟩
      simp only [AbstractSimplicialComplex.faceInclusion_val,
        Finsupp.linearCombination_apply_of_mem_supported ℝ hsupp, Fintype.linearCombination_apply,
        Finset.univ_eq_attach]
      exact (Finset.sum_attach ρ fun w ↦ z.1 w • p w).symm
    · rintro ⟨x, hxsupp, rfl⟩
      rw [Finsupp.linearCombination_apply_of_mem_supported ℝ
        ((Finsupp.mem_supported ℝ x.1).mpr hxsupp)]
      exact (convex_convexHull ℝ _).sum_mem
        (fun w _ ↦ AbstractSimplicialComplex.Realization.nonneg L x w)
        (by rw [← Finsupp.sum_of_support_subset x.1 hxsupp (fun _ r ↦ r) (by simp)]
            exact AbstractSimplicialComplex.Realization.sum_eq_one L x)
        (fun w hw ↦ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem p hw)))
  have hindep : ∀ {s : Finset (ι →₀ ℝ)}, s ∈ P'.faces →
      AffineIndependent ℝ ((↑) : s → (ι →₀ ℝ)) := by
    rintro s ⟨ρ, hρ, rfl⟩
    let e_img : ρ ≃ ↥(ρ.image p) :=
      ⟨fun a ↦ ⟨p a.1, Finset.mem_image_of_mem p a.2⟩,
        fun b ↦ ⟨(Finset.mem_image.mp b.2).choose, (Finset.mem_image.mp b.2).choose_spec.1⟩,
        fun a ↦ Subtype.ext (hp_inj (Finset.mem_image.mp
          (Finset.mem_image_of_mem p a.2)).choose_spec.2),
        fun b ↦ Subtype.ext (Finset.mem_image.mp b.2).choose_spec.2⟩
    suffices hind_ρ : AffineIndependent ℝ (fun a : ρ ↦ p a.1) by
      have hfn : ((fun a : ρ ↦ p a.1) ∘ e_img.symm) = (Subtype.val : ↥(ρ.image p) → (ι →₀ ℝ)) := by
        funext b; exact (Finset.mem_image.mp b.2).choose_spec.2
      exact hfn ▸ hind_ρ.comp_embedding e_img.symm.toEmbedding
    rw [affineIndependent_iff]; intro t c hsum hcomb a ha
    let d : κ → ℝ := fun w ↦ if hw : w ∈ ρ then if (⟨w, hw⟩ : ρ) ∈ t then c ⟨w, hw⟩ else 0 else 0
    have hd_sub : ∀ x : ρ, (if x ∈ t then c x else 0) = d x.1 := fun x ↦ by simp [d, x.2]
    have hd_sum : ∑ w ∈ ρ, d w = 0 := by
      rw [← Finset.sum_attach ρ d, ← Finset.sum_congr rfl fun x _ ↦ hd_sub x,
        ← Finset.univ_eq_attach, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact hsum
    have hd_comb : ∑ w ∈ ρ, d w • p w = 0 := by
      have h1 : ∀ x : ρ, (if x ∈ t then c x • p x.1 else 0) = d x.1 • p x.1 := fun x ↦ by
        rw [← hd_sub x]; split_ifs <;> simp
      rw [← Finset.sum_attach ρ (fun w ↦ d w • p w), ← Finset.sum_congr rfl fun x _ ↦ h1 x,
        ← Finset.univ_eq_attach, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact hcomb
    let dp : κ → ℝ := fun w ↦ max (d w) 0
    let dm : κ → ℝ := fun w ↦ max (-d w) 0
    have hdiff : ∀ w, dp w - dm w = d w := fun w ↦ by
      dsimp only [dp, dm]; rcases le_total 0 (d w) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
    have hS_eq : ∑ w ∈ ρ, dp w = ∑ w ∈ ρ, dm w := by
      have := Finset.sum_congr rfl fun w (_ : w ∈ ρ) ↦ hdiff w
      rw [Finset.sum_sub_distrib, hd_sum] at this; linarith
    let S := ∑ w ∈ ρ, dp w
    rcases (Finset.sum_nonneg fun _ _ ↦ le_max_right (d _) 0 : 0 ≤ S).eq_or_lt with hS0 | hS_pos
    · have hdp0 : dp a.1 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ le_max_right _ _).mp hS0.symm a.1 a.2
      have hdm0 : dm a.1 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ le_max_right _ _).mp
          (hS_eq.symm.trans hS0.symm) a.1 a.2
      have hda : d a.1 = 0 := by rw [← hdiff a.1, hdp0, hdm0, sub_zero]
      simpa [d, a.2, ha] using hda
    · let mkPt (f : κ → ℝ) (hf0 : ∀ w ∈ ρ, 0 ≤ f w) (hf1 : ∑ w ∈ ρ, f w = S) :
          AbstractSimplicialComplex.Realization L :=
        AbstractSimplicialComplex.faceInclusion L ⟨ρ, hρ⟩
          ⟨Finsupp.onFinset ρ (fun w ↦ if w ∈ ρ then S⁻¹ * f w else 0)
            (fun w hw ↦ by by_contra h; exact hw (ite_eq_right h)), by
            rw [Finset.coe_image, AbstractSimplicialComplex.mem_standardSimplex_iff]
            refine ⟨fun v ↦ ?_, ?_, Finsupp.support_onFinset_subset⟩
            · rw [Finsupp.onFinset_apply]; split_ifs with hv
              · exact mul_nonneg (inv_nonneg.mpr hS_pos.le) (hf0 v hv)
              · exact le_rfl
            · rw [Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset _ (by simp),
                Finset.sum_congr rfl fun w hw ↦ by rw [Finsupp.onFinset_apply, ite_eq_left hw],
                ← Finset.mul_sum, hf1, inv_mul_cancel₀ hS_pos.ne']⟩
      have hcomb_pm : ∑ w ∈ ρ, dp w • p w = ∑ w ∈ ρ, dm w • p w := by
        have hc := Finset.sum_congr rfl fun w (_ : w ∈ ρ) ↦ congrArg (· • p w) (hdiff w)
        simp only [sub_smul, Finset.sum_sub_distrib, hd_comb] at hc; exact sub_eq_zero.mp hc
      have hlin : ∀ (f : κ → ℝ) (hf0 : ∀ w ∈ ρ, 0 ≤ f w) (hf1 : ∑ w ∈ ρ, f w = S),
          Finsupp.linearCombination ℝ p (mkPt f hf0 hf1).1 = S⁻¹ • ∑ w ∈ ρ, f w • p w := by
        intro f hf0 hf1
        have hsupp : (mkPt f hf0 hf1).1 ∈ Finsupp.supported ℝ ℝ (ρ : Set κ) :=
          (Finsupp.mem_supported ℝ _).mpr (by simp [mkPt])
        rw [Finsupp.linearCombination_apply_of_mem_supported ℝ hsupp, Finset.smul_sum]
        exact Finset.sum_congr rfl fun w hw ↦ by
          simp only [mkPt, AbstractSimplicialComplex.faceInclusion_val, Finsupp.onFinset_apply,
            ite_eq_left hw, mul_smul]
      have hval_eq := congrArg (fun z : AbstractSimplicialComplex.Realization L ↦ z.1 a.1)
        (hinj ((hlin dp (fun _ _ ↦ le_max_right _ _) rfl).trans
          (hcomb_pm ▸ (hlin dm (fun _ _ ↦ le_max_right _ _) hS_eq.symm).symm)))
      simp only [mkPt, AbstractSimplicialComplex.faceInclusion_val, Finsupp.onFinset_apply,
        ite_eq_left a.2] at hval_eq
      have hda : d a.1 = 0 := by
        rw [← hdiff a.1, mul_left_cancel₀ (inv_ne_zero hS_pos.ne') hval_eq, sub_self]
      simpa [d, a.2, ha] using hda
  have hinter : ∀ {s₁ s₂ : Finset (ι →₀ ℝ)}, s₁ ∈ P'.faces → s₂ ∈ P'.faces →
      convexHull ℝ (s₁ : Set (ι →₀ ℝ)) ∩ convexHull ℝ (s₂ : Set (ι →₀ ℝ)) ⊆
        convexHull ℝ (s₁ ∩ s₂ : Set (ι →₀ ℝ)) := by
    rintro s₁ s₂ ⟨ρ₁, hρ₁, rfl⟩ ⟨ρ₂, hρ₂, rfl⟩ y ⟨hy₁, hy₂⟩
    change y ∈ convexHull ℝ ((ρ₁.image p : Finset (ι →₀ ℝ)) : Set (ι →₀ ℝ)) at hy₁
    change y ∈ convexHull ℝ ((ρ₂.image p : Finset (ι →₀ ℝ)) : Set (ι →₀ ℝ)) at hy₂
    rw [hconv_eq ρ₁ hρ₁] at hy₁; rw [hconv_eq ρ₂ hρ₂] at hy₂
    obtain ⟨x₁, hx₁, rfl⟩ := hy₁; obtain ⟨x₂, hx₂, hx_eq⟩ := hy₂
    obtain rfl : x₁ = x₂ := hinj hx_eq.symm
    have hρ_sub : x₁.1.support ⊆ ρ₁ ∩ ρ₂ := Finset.subset_inter hx₁ hx₂
    have hρ_mem : ρ₁ ∩ ρ₂ ∈ L := L.isRelLowerSet_faces.mem_of_le hρ₁ Finset.inter_subset_left
      ((L.isRelLowerSet_faces.prop_of_mem (AbstractSimplicialComplex.support_mem L x₁)).mono hρ_sub)
    have himg_inter : (ρ₁ ∩ ρ₂).image p = ρ₁.image p ∩ ρ₂.image p := by
      ext z; simp only [Finset.mem_image, Finset.mem_inter]
      exact ⟨fun ⟨a, ⟨h1, h2⟩, hz⟩ ↦ ⟨⟨a, h1, hz⟩, ⟨a, h2, hz⟩⟩,
        fun ⟨⟨a, h1, ha⟩, ⟨b, h2, hb⟩⟩ ↦ ⟨a, ⟨h1, hp_inj (ha.trans hb.symm) ▸ h2⟩, ha⟩⟩
    change _ ∈ convexHull ℝ ((ρ₁.image p : Set (ι →₀ ℝ)) ∩ (ρ₂.image p : Set (ι →₀ ℝ)))
    rw [← Finset.coe_inter, ← himg_inter, hconv_eq (ρ₁ ∩ ρ₂) hρ_mem]
    exact ⟨x₁, hρ_sub, rfl⟩
  refine ⟨⟨P', hindep, hinter⟩, hp_inj, fun _ ↦ Iff.rfl, ?_⟩
  ext y; rw [Geometry.SimplicialComplex.mem_space_iff, Set.mem_range]; constructor
  · rintro ⟨_, ⟨ρ, hρ, rfl⟩, hy⟩
    change y ∈ convexHull ℝ ((ρ.image p : Finset (ι →₀ ℝ)) : Set (ι →₀ ℝ)) at hy
    rw [hconv_eq ρ hρ] at hy; obtain ⟨x, -, rfl⟩ := hy; exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    have hρ := AbstractSimplicialComplex.support_mem L x
    refine ⟨x.1.support.image p, ⟨x.1.support, hρ, rfl⟩, ?_⟩
    rw [hconv_eq x.1.support hρ]; exact ⟨x, Finset.Subset.rfl, rfl⟩

private theorem barycentricPlacementCore {ι κ : Type*} [DecidableEq ι]
    (K : PreAbstractSimplicialComplex ι) (L : AbstractSimplicialComplex κ) (p : κ → (ι →₀ ℝ))
    (hp_nn : ∀ w c, 0 ≤ p w c)
    (hinj : Function.Injective
      (fun x : AbstractSimplicialComplex.Realization L ↦ Finsupp.linearCombination ℝ p x.1))
    (hrange : Set.range
        (fun x : AbstractSimplicialComplex.Realization L ↦ Finsupp.linearCombination ℝ p x.1) =
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space) :
    let G' := (simplicialComplexOfInjectiveBarycentric L p hinj).1
    (∀ σ ∈ K, convexHull ℝ ((σ.image fun c ↦ Finsupp.single c (1 : ℝ)) : Set (ι →₀ ℝ)) =
      ⋃ (τ ∈ G'.faces) (_ : convexHull ℝ (τ : Set (ι →₀ ℝ)) ⊆
        convexHull ℝ ((σ.image fun c ↦ Finsupp.single c (1 : ℝ)) : Set (ι →₀ ℝ))),
        convexHull ℝ (τ : Set (ι →₀ ℝ))) ∧
    (∀ σ ∈ K, ∀ i : ℕ,
      Set.ncard {τ : Finset (ι →₀ ℝ) | τ ∈ G'.faces ∧
        convexHull ℝ (τ : Set (ι →₀ ℝ)) ⊆
          convexHull ℝ ((σ.image fun c ↦ Finsupp.single c (1 : ℝ)) : Set (ι →₀ ℝ)) ∧
        τ.card = i + 1} =
      Set.ncard {ρ : Finset κ | ρ ∈ L ∧ (∀ w ∈ ρ, (p w).support ⊆ σ) ∧ ρ.card = i + 1}) := by
  classical
  let sc := simplicialComplexOfInjectiveBarycentric L p hinj
  let G' := sc.1
  have hp_inj : Function.Injective p := sc.2.1
  have hmapL : ∀ τ : Finset (ι →₀ ℝ), τ ∈ G'.faces ↔ ∃ ρ ∈ L, ρ.image p = τ := sc.2.2.1
  have hp_sum1 : ∀ w : κ, (p w).sum (fun _ r ↦ r) = 1 := fun w ↦ by
    have hmem : p w ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space := by
      rw [← hrange]; exact ⟨AbstractSimplicialComplex.vertex L w, by simp⟩
    exact (Geometry.SimplicialComplex.mem_space_onFinsupp_iff.mp hmem).2.1
  have hsub_iff : ∀ (ρ : Finset κ) (σ : Finset ι),
      (convexHull ℝ ((ρ.image p : Finset (ι →₀ ℝ)) : Set (ι →₀ ℝ)) ⊆
        convexHull ℝ ((σ.image fun c ↦ Finsupp.single c (1 : ℝ)) : Set (ι →₀ ℝ)) ↔
        ∀ w ∈ ρ, (p w).support ⊆ σ) := fun ρ σ ↦
    ⟨fun hsub w hw ↦ by
      have hm := hsub (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem p hw)))
      rw [Finset.coe_image] at hm
      exact (AbstractSimplicialComplex.mem_standardSimplex_iff.mp hm).2.2,
     fun hsupp ↦ convexHull_min (fun y hy ↦ by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      rw [Finset.coe_image, AbstractSimplicialComplex.mem_standardSimplex_iff]
      exact ⟨hp_nn w, hp_sum1 w, hsupp w hw⟩) (convex_convexHull ℝ _)⟩
  refine ⟨fun σ hσ ↦ Set.Subset.antisymm (fun y hy ↦ ?_)
    (Set.iUnion₂_subset fun _ _ ↦ Set.iUnion_subset fun hsub ↦ hsub), fun σ _ i ↦ ?_⟩
  · have hy_std := hy
    rw [Finset.coe_image, AbstractSimplicialComplex.mem_standardSimplex_iff] at hy_std
    have hy_ne : y.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]; rintro rfl; simpa using hy_std.2.1
    have hy_space : y ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space :=
      Geometry.SimplicialComplex.mem_space_onFinsupp_iff.mpr
        ⟨hy_std.1, hy_std.2.1, K.isRelLowerSet_faces.mem_of_le hσ hy_std.2.2 hy_ne⟩
    rw [← hrange] at hy_space; obtain ⟨x, rfl⟩ := hy_space
    have hρ := AbstractSimplicialComplex.support_mem L x
    have hy_supp := hy_std.2.2
    rw [support_linearCombination_eq_biUnion hp_nn
      (AbstractSimplicialComplex.Realization.nonneg L x)] at hy_supp
    have hsub_ρ := (hsub_iff x.1.support σ).mpr fun w hw ↦
      (Finset.subset_biUnion_of_mem (fun u ↦ (p u).support) hw).trans hy_supp
    have hx_mem : Finsupp.linearCombination ℝ p x.1 ∈
        convexHull ℝ ((x.1.support.image p : Finset (ι →₀ ℝ)) : Set (ι →₀ ℝ)) := by
      rw [Finsupp.linearCombination_apply_of_mem_supported ℝ
        ((Finsupp.mem_supported ℝ x.1).mpr Finset.Subset.rfl)]
      exact (convex_convexHull ℝ _).sum_mem
        (fun w _ ↦ AbstractSimplicialComplex.Realization.nonneg L x w)
        (by rw [← Finsupp.sum_of_support_subset x.1 Finset.Subset.rfl (fun _ r ↦ r) (by simp)]
            exact AbstractSimplicialComplex.Realization.sum_eq_one L x)
        (fun w hw ↦ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem p hw)))
    exact Set.mem_iUnion₂.mpr ⟨x.1.support.image p, (hmapL _).mpr ⟨x.1.support, hρ, rfl⟩,
      Set.mem_iUnion.mpr ⟨hsub_ρ, hx_mem⟩⟩
  · have heq : {τ : Finset (ι →₀ ℝ) | τ ∈ G'.faces ∧
        convexHull ℝ (τ : Set (ι →₀ ℝ)) ⊆
          convexHull ℝ ((σ.image fun c ↦ Finsupp.single c (1 : ℝ)) : Set (ι →₀ ℝ)) ∧
        τ.card = i + 1} =
        (fun ρ : Finset κ ↦ ρ.image p) ''
          {ρ : Finset κ | ρ ∈ L ∧ (∀ w ∈ ρ, (p w).support ⊆ σ) ∧ ρ.card = i + 1} := by
      ext τ; simp only [Set.mem_ofPred_eq, Set.mem_image]
      refine ⟨fun ⟨hτ, hsub, hcard⟩ ↦ ?_, fun ⟨ρ, ⟨hρ, hsupp, hcard⟩, hτ⟩ ↦ ?_⟩
      · obtain ⟨ρ, hρ, rfl⟩ := (hmapL τ).mp hτ
        exact ⟨ρ, ⟨hρ, (hsub_iff ρ σ).mp hsub,
          by rwa [Finset.card_image_of_injective _ hp_inj] at hcard⟩, rfl⟩
      · subst hτ
        exact ⟨(hmapL _).mpr ⟨ρ, hρ, rfl⟩, (hsub_iff ρ σ).mpr hsupp,
          by rw [Finset.card_image_of_injective _ hp_inj, hcard]⟩
    rw [heq, Set.ncard_image_of_injective _ (Finset.image_injective hp_inj)]

/-- General bridge from a bijective barycentric vertex placement of `L` onto `(onFinsupp K).space`
to `IsFaceUniformSubdivisionOf`. -/
theorem isFaceUniformSubdivisionOf_of_bijectivePlacement {d : ℕ} {ι κ : Type u} [DecidableEq ι]
    (F : FaceUniformTriangulation d) (K : PreAbstractSimplicialComplex ι)
    (L : AbstractSimplicialComplex κ) (p : κ → (ι →₀ ℝ))
    (hK_fin : K.faces.Finite) (hL_fin : L.faces.Finite) (hd : ∀ σ ∈ K, σ.card ≤ d)
    (hp_nn : ∀ w c, 0 ≤ p w c)
    (hinj : Function.Injective
      (fun x : AbstractSimplicialComplex.Realization L ↦ Finsupp.linearCombination ℝ p x.1))
    (hrange : Set.range
        (fun x : AbstractSimplicialComplex.Realization L ↦ Finsupp.linearCombination ℝ p x.1) =
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space)
    (hcount : ∀ σ ∈ K, ∀ i : ℕ,
      Set.ncard {ρ : Finset κ | ρ ∈ L ∧ (∀ w ∈ ρ, (p w).support ⊆ σ) ∧ ρ.card = i + 1} =
        F.f i (σ.card - 1)) :
    IsFaceUniformSubdivisionOf F K L.toPreAbstractSimplicialComplex := by
  classical
  let sc := simplicialComplexOfInjectiveBarycentric L p hinj
  obtain ⟨hunion, hncard⟩ := barycentricPlacementCore K L p hp_nn hinj hrange
  let G := Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K
  let v : ι ↪ (ι →₀ ℝ) := ⟨fun c ↦ Finsupp.single c 1, Finsupp.single_left_injective one_ne_zero⟩
  let v' : κ ↪ (ι →₀ ℝ) := ⟨p, sc.2.1⟩
  have hG_faces : ∀ τ : Finset (ι →₀ ℝ), τ ∈ G.faces ↔ ∃ σ ∈ K, σ.map v = τ := fun τ ↦ by
    change τ ∈ K.map (fun c ↦ Finsupp.single c (1 : ℝ)) ↔ _
    simp only [PreAbstractSimplicialComplex.map, Finset.map_eq_image]; rfl
  have hG'_faces : ∀ τ : Finset (ι →₀ ℝ), τ ∈ sc.1.faces ↔ ∃ ρ ∈ L, ρ.map v' = τ := fun τ ↦ by
    rw [sc.2.2.1]; simp only [Finset.map_eq_image]; rfl
  refine ⟨hK_fin, hL_fin, hd, (ι →₀ ℝ), inferInstance, inferInstance, G, sc.1, v, v',
    ⟨hG_faces, hG'_faces, hrange.symm.trans sc.2.2.2.symm, fun σ_g hσ_g ↦ ?_⟩, fun σ_g hσ_g i ↦ ?_⟩
  · obtain ⟨σ, hσ, rfl⟩ := (hG_faces σ_g).mp hσ_g
    simpa [Finset.map_eq_image, v] using hunion σ hσ
  · obtain ⟨σ, hσ, rfl⟩ := (hG_faces σ_g).mp hσ_g
    rw [Finset.card_map, ← hcount σ hσ i]
    simpa [Finset.map_eq_image, v] using hncard σ hσ i

/-- Constructs a `FaceUniformTriangulation d` directly from a bijective barycentric placement of a
finite `AbstractSimplicialComplex` `L` onto the standard `(d - 1)`-simplex on `Fin d`. -/
noncomputable def faceUniformTriangulationOfBijectivePlacement (d : ℕ) {κ : Type*}
    (f : ℕ → ℕ → ℕ) (L : AbstractSimplicialComplex κ) (p : κ → (Fin d →₀ ℝ))
    (hL_fin : L.faces.Finite) (hp_nn : ∀ w c, 0 ≤ p w c)
    (hinj : Function.Injective
      (fun x : AbstractSimplicialComplex.Realization L ↦ Finsupp.linearCombination ℝ p x.1))
    (hrange : Set.range
        (fun x : AbstractSimplicialComplex.Realization L ↦ Finsupp.linearCombination ℝ p x.1) =
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ)
        (PreAbstractSimplicialComplex.simplex (Finset.univ : Finset (Fin d)))).space)
    (hcount : ∀ ⦃s : Finset (Fin d)⦄, s.Nonempty → ∀ i : ℕ,
      Set.ncard {ρ : Finset κ | ρ ∈ L ∧ (∀ w ∈ ρ, (p w).support ⊆ s) ∧ ρ.card = i + 1} =
        f i (s.card - 1)) :
    FaceUniformTriangulation d where
  f := f
  model := (simplicialComplexOfInjectiveBarycentric L p hinj).1
  finite_model := by
    have heq : (simplicialComplexOfInjectiveBarycentric L p hinj).1.faces =
        (fun ρ : Finset κ ↦ ρ.image p) '' L.faces := by
      ext τ; exact (simplicialComplexOfInjectiveBarycentric L p hinj).2.2.1 τ
    rw [heq]; exact hL_fin.image _
  space_model := (simplicialComplexOfInjectiveBarycentric L p hinj).2.2.2.trans hrange
  face_union s hs :=
    (barycentricPlacementCore
      (PreAbstractSimplicialComplex.simplex (Finset.univ : Finset (Fin d))) L p hp_nn hinj
      hrange).1 s (PreAbstractSimplicialComplex.mem_simplex.mpr ⟨hs, Finset.subset_univ s⟩)
  face_uniform s hs i :=
    ((barycentricPlacementCore
      (PreAbstractSimplicialComplex.simplex (Finset.univ : Finset (Fin d))) L p hp_nn hinj
      hrange).2 s (PreAbstractSimplicialComplex.mem_simplex.mpr ⟨hs, Finset.subset_univ s⟩)
      i).trans (hcount hs i)

@[simp, grind =]
theorem f_faceUniformTriangulationOfBijectivePlacement (d : ℕ) {κ : Type*}
    (f : ℕ → ℕ → ℕ) (L : AbstractSimplicialComplex κ) (p : κ → (Fin d →₀ ℝ))
    (hL_fin : L.faces.Finite) (hp_nn : ∀ w c, 0 ≤ p w c)
    (hinj : Function.Injective
      (fun x : AbstractSimplicialComplex.Realization L ↦ Finsupp.linearCombination ℝ p x.1))
    (hrange : Set.range
        (fun x : AbstractSimplicialComplex.Realization L ↦ Finsupp.linearCombination ℝ p x.1) =
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ)
        (PreAbstractSimplicialComplex.simplex (Finset.univ : Finset (Fin d)))).space)
    (hcount : ∀ ⦃s : Finset (Fin d)⦄, s.Nonempty → ∀ i : ℕ,
      Set.ncard {ρ : Finset κ | ρ ∈ L ∧ (∀ w ∈ ρ, (p w).support ⊆ s) ∧ ρ.card = i + 1} =
        f i (s.card - 1)) :
    (faceUniformTriangulationOfBijectivePlacement d f L p hL_fin hp_nn hinj hrange hcount).f = f :=
  by rfl

/-- The trivial (identity) face-uniform triangulation in dimension `d - 1`, leaving every simplex
unsubdivided with closed face counts `f i j = (j + 1).choose (i + 1)`. -/
noncomputable def idFaceUniformTriangulation (d : ℕ) : FaceUniformTriangulation d :=
  faceUniformTriangulationOfBijectivePlacement d (fun i j ↦ (j + 1).choose (i + 1))
    (⊤ : AbstractSimplicialComplex (Fin d)) (stdFinsuppVertex d) (Set.toFinite _)
    (fun w c ↦ by simp [stdFinsuppVertex_apply]; split_ifs <;> norm_num)
    (fun x₁ x₂ h ↦ Subtype.ext <| by
      have hid : ∀ z : Fin d →₀ ℝ, Finsupp.linearCombination ℝ (stdFinsuppVertex d) z = z :=
        fun z ↦ by
          ext c; simp [Finsupp.linearCombination_apply, stdFinsuppVertex, Finsupp.sum_fintype]
      dsimp only at h; rwa [hid, hid] at h)
    (by
      have hid : ∀ z : Fin d →₀ ℝ, Finsupp.linearCombination ℝ (stdFinsuppVertex d) z = z :=
        fun z ↦ by
          ext c; simp [Finsupp.linearCombination_apply, stdFinsuppVertex, Finsupp.sum_fintype]
      simp_rw [hid, Subtype.range_coe]
      ext y; simp only [TauCeti.mem_standardGeometricComplex_space_iff,
        Geometry.SimplicialComplex.mem_space_onFinsupp_iff,
        TauCeti.AbstractSimplicialComplex.mem_top_iff, PreAbstractSimplicialComplex.mem_simplex,
        Finset.subset_univ, and_true])
    (fun s hs i ↦ by
      have hsupp : ∀ w : Fin d, (stdFinsuppVertex d w).support = {w} := fun w ↦ by
        ext c; simp [stdFinsuppVertex, eq_comm]
      have heq : {ρ : Finset (Fin d) | ρ ∈ (⊤ : AbstractSimplicialComplex (Fin d)) ∧
          (∀ w ∈ ρ, (stdFinsuppVertex d w).support ⊆ s) ∧ ρ.card = i + 1} =
          (s.powersetCard (i + 1) : Set (Finset (Fin d))) := by
        ext ρ; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_powersetCard,
          TauCeti.AbstractSimplicialComplex.mem_top_iff, hsupp, Finset.singleton_subset_iff]
        exact ⟨fun ⟨_, hsub, hc⟩ ↦ ⟨hsub, hc⟩,
          fun ⟨hsub, hc⟩ ↦ ⟨Finset.card_pos.mp (by omega), hsub, hc⟩⟩
      have hsc : s.card - 1 + 1 = s.card := by have := Finset.card_pos.mpr hs; omega
      rw [heq, Set.ncard_coe_finset, Finset.card_powersetCard, hsc])

noncomputable instance instInhabitedFaceUniformTriangulation (d : ℕ) :
    Inhabited (FaceUniformTriangulation d) := ⟨idFaceUniformTriangulation d⟩

end GeometricSubdivisions

/-! ### 3. Carrier-interior counts, `H_F`, and Athanasiadis's proposition -/

section TransformationMatrix

/-- Signed binomial orthogonality `∑_{k = b}^a (-1)^{a - k} \binom{a}{k} \binom{k}{b} = δ_{a,b}`. -/
theorem sum_signed_choose_mul_choose {a b : ℕ} (hab : b ≤ a) :
    ∑ k ∈ Finset.Icc b a, (-1 : ℤ) ^ (a - k) * (a.choose k : ℤ) * (k.choose b : ℤ) =
      if a = b then 1 else 0 := by
  have hrew : ∑ k ∈ Finset.Icc b a, (-1 : ℤ) ^ (a - k) * (a.choose k : ℤ) * (k.choose b : ℤ) =
      (a.choose b : ℤ) * (-1 : ℤ) ^ (a - b) *
        ∑ m ∈ Finset.range (a - b + 1), (-1 : ℤ) ^ m * ((a - b).choose m : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ k - b)
      (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
      (fun k₁ hk₁ k₂ hk₂ _ ↦ by
        have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega)
      (fun m hm ↦ ⟨b + m, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hm; omega), by omega⟩)
      fun k hk ↦ ?_
    obtain ⟨hbk, hka⟩ := Finset.mem_Icc.mp hk
    have hcm : (a.choose k : ℤ) * (k.choose b : ℤ) =
        (a.choose b : ℤ) * ((a - b).choose (k - b) : ℤ) := by exact_mod_cast Nat.choose_mul hbk
    have hsign : (-1 : ℤ) ^ (a - k) = (-1 : ℤ) ^ (a - b) * (-1 : ℤ) ^ (k - b) := by
      rw [← pow_add, show (a - b) + (k - b) = (a - k) + 2 * (k - b) by omega, pow_add, pow_mul]
      simp
    calc (-1 : ℤ) ^ (a - k) * (a.choose k : ℤ) * (k.choose b : ℤ)
        = (-1 : ℤ) ^ (a - k) * ((a.choose k : ℤ) * (k.choose b : ℤ)) := mul_assoc _ _ _
      _ = (a.choose b : ℤ) * (-1 : ℤ) ^ (a - b) *
            ((-1 : ℤ) ^ (k - b) * ((a - b).choose (k - b) : ℤ)) := by rw [hsign, hcm]; ring
  rw [hrew, Int.alternating_sum_range_choose]
  by_cases heq : a = b
  · subst heq; simp
  · rw [ite_eq_right (by omega), ite_eq_right heq, mul_zero]

/-- Upper-triangularity of closed face counts: `F.f i j = 0` for `j < d` and `j < i`. -/
theorem FaceUniformTriangulation.f_eq_zero_of_lt {d : ℕ} (F : FaceUniformTriangulation d)
    {i j : ℕ} (hjd : j < d) (hji : j < i) : F.f i j = 0 := by
  classical
  obtain ⟨s, -, hs_card⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin d))) (n := j + 1) (by simp; omega)
  have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
  rw [show j = s.card - 1 by omega, ← F.face_uniform hs_ne i]
  suffices hemp : {τ : Finset (Fin d →₀ ℝ) | τ ∈ F.model.faces ∧
      convexHull ℝ (τ : Set (Fin d →₀ ℝ)) ⊆
        convexHull ℝ ((s.image (stdFinsuppVertex d) : Finset (Fin d →₀ ℝ)) : Set (Fin d →₀ ℝ)) ∧
      τ.card = i + 1} = ∅ by rw [hemp]; simp
  ext τ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hτ, hsub, hcard⟩
  have hy_mem : ∀ y : τ, (∀ c, 0 ≤ y.1 c) ∧ y.1.sum (fun _ r ↦ r) = 1 ∧ y.1.support ⊆ s :=
    fun y ↦ mem_convexHull_stdFinsuppVertex_iff.mp (hsub (subset_convexHull ℝ _ y.2))
  have hy_sum_s : ∀ y : τ, ∑ a : s, y.1 a.1 = 1 := fun y ↦ by
    have hs1 := (hy_mem y).2.1
    rw [Finsupp.sum_of_support_subset y.1 (hy_mem y).2.2 (fun _ r ↦ r) (by simp),
      ← Finset.sum_attach s (fun c ↦ y.1 c)] at hs1
    simpa [Finset.univ_eq_attach] using hs1
  have hli : LinearIndependent ℝ (fun (y : τ) (a : s) ↦ y.1 a.1) := by
    rw [Fintype.linearIndependent_iff]; intro c hc y₀
    have hc_coord : ∀ a : s, ∑ y : τ, c y * y.1 a.1 = 0 := fun a ↦ by simpa using congrFun hc a
    have hc_sum : ∑ y : τ, c y = 0 := by
      have h0 : ∑ a : s, ∑ y : τ, c y * y.1 a.1 = 0 := Finset.sum_eq_zero fun a _ ↦ hc_coord a
      rw [Finset.sum_comm] at h0; simp_rw [← Finset.mul_sum, hy_sum_s, mul_one] at h0; exact h0
    have hc_vec : ∑ y : τ, c y • (y : Fin d →₀ ℝ) = 0 := by
      ext k; rw [Finset.sum_apply']; simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply]
      by_cases hks : k ∈ s
      · exact hc_coord ⟨k, hks⟩
      · refine Finset.sum_eq_zero fun y _ ↦ ?_
        rw [Finsupp.notMem_support_iff.mp fun hm ↦ hks ((hy_mem y).2.2 hm), mul_zero]
    exact affineIndependent_iff.mp (F.model.indep hτ) Finset.univ c hc_sum hc_vec y₀
      (Finset.mem_univ y₀)
  have hle := hli.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card] at hle
  simp only [Fintype.card_coe, hcard, hs_card] at hle; omega

/-- Carrier-interior face count `f^\circ(s, u)` for augmented cardinalities `s, u`. -/
def interiorFaceCount {d : ℕ} (F : FaceUniformTriangulation d) : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | s + 1, u + 1 =>
      ∑ r ∈ Finset.Icc 1 (u + 1),
        (-1 : ℤ) ^ (u + 1 - r) * ((u + 1).choose r : ℤ) * (F.f s (r - 1) : ℤ)

@[simp, grind =] theorem interiorFaceCount_zero_zero {d : ℕ} (F : FaceUniformTriangulation d) :
    interiorFaceCount F 0 0 = 1 := by rfl
@[simp, grind =] theorem interiorFaceCount_zero_succ {d : ℕ} (F : FaceUniformTriangulation d)
    (u : ℕ) : interiorFaceCount F 0 (u + 1) = 0 := by rfl
@[simp, grind =] theorem interiorFaceCount_succ_zero {d : ℕ} (F : FaceUniformTriangulation d)
    (s : ℕ) : interiorFaceCount F (s + 1) 0 = 0 := by rfl

@[simp, grind =] theorem interiorFaceCount_succ_succ {d : ℕ} (F : FaceUniformTriangulation d)
    (s u : ℕ) : interiorFaceCount F (s + 1) (u + 1) =
      ∑ r ∈ Finset.Icc 1 (u + 1),
        (-1 : ℤ) ^ (u + 1 - r) * ((u + 1).choose r : ℤ) * (F.f s (r - 1) : ℤ) := by rfl

/-- Binomial inversion `∑_{r = 1}^u \binom{u}{r} f^\circ(s, r) = f(s - 1, u - 1)`. -/
theorem sum_choose_mul_interiorFaceCount {d : ℕ} (F : FaceUniformTriangulation d)
    {s u : ℕ} (hs : 1 ≤ s) (hu : 1 ≤ u) :
    ∑ r ∈ Finset.Icc 1 u, (u.choose r : ℤ) * interiorFaceCount F s r =
      (F.f (s - 1) (u - 1) : ℤ) := by
  obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le' hs
  have hexp : ∑ r ∈ Finset.Icc 1 u, (u.choose r : ℤ) * interiorFaceCount F (s' + 1) r =
      ∑ r ∈ Finset.Icc 1 u, ∑ k ∈ Finset.Icc 1 u,
        if k ≤ r then (u.choose r : ℤ) *
          ((-1 : ℤ) ^ (r - k) * (r.choose k : ℤ) * (F.f s' (k - 1) : ℤ)) else 0 := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hr).1
    simp only [interiorFaceCount, Finset.mul_sum, ← Finset.sum_filter]
    congr 1; ext k; simp only [Finset.mem_Icc, Finset.mem_filter]
    have := (Finset.mem_Icc.mp hr).2; omega
  rw [hexp, Finset.sum_comm]
  have heval : ∀ k ∈ Finset.Icc 1 u,
      (∑ r ∈ Finset.Icc 1 u, if k ≤ r then (u.choose r : ℤ) *
        ((-1 : ℤ) ^ (r - k) * (r.choose k : ℤ) * (F.f s' (k - 1) : ℤ)) else 0) =
      if u = k then (F.f s' (k - 1) : ℤ) else 0 := fun k hk ↦ by
    obtain ⟨_, hku⟩ := Finset.mem_Icc.mp hk
    rw [← Finset.sum_filter, show (Finset.Icc 1 u).filter (fun r ↦ k ≤ r) = Finset.Icc k u by
      ext r; simp only [Finset.mem_filter, Finset.mem_Icc]; omega]
    have hs1 : (∑ r ∈ Finset.Icc k u, (u.choose r : ℤ) *
        ((-1 : ℤ) ^ (r - k) * (r.choose k : ℤ) * (F.f s' (k - 1) : ℤ))) =
        (F.f s' (k - 1) : ℤ) * (-1 : ℤ) ^ (u - k) *
          ∑ r ∈ Finset.Icc k u, (-1 : ℤ) ^ (u - r) * (u.choose r : ℤ) * (r.choose k : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      obtain ⟨_, _⟩ := Finset.mem_Icc.mp hr
      have hpow : (-1 : ℤ) ^ (u - k) * (-1 : ℤ) ^ (u - r) = (-1 : ℤ) ^ (r - k) := by
        rw [← pow_add, show (u - k) + (u - r) = (r - k) + 2 * (u - r) by omega, pow_add, pow_mul]
        simp
      calc (u.choose r : ℤ) * ((-1 : ℤ) ^ (r - k) * (r.choose k : ℤ) * (F.f s' (k - 1) : ℤ))
          = (F.f s' (k - 1) : ℤ) * ((-1 : ℤ) ^ (u - k) * (-1 : ℤ) ^ (u - r)) *
              ((u.choose r : ℤ) * (r.choose k : ℤ)) := by rw [hpow]; ring
        _ = (F.f s' (k - 1) : ℤ) * (-1 : ℤ) ^ (u - k) *
              ((-1 : ℤ) ^ (u - r) * (u.choose r : ℤ) * (r.choose k : ℤ)) := by ring
    rw [hs1, sum_signed_choose_mul_choose hku]; by_cases huk : u = k <;> simp [huk]
  rw [Finset.sum_congr rfl heval,
    Finset.sum_eq_single u (fun k _ hku ↦ ite_eq_right (Ne.symm hku))
      (fun hmem ↦ absurd (Finset.mem_Icc.mpr ⟨hu, le_rfl⟩) hmem), ite_eq_left rfl]; simp

theorem interiorFaceCount_eq_zero_of_lt {d : ℕ} (F : FaceUniformTriangulation d)
    {s u : ℕ} (hud : u ≤ d) (hus : u < s) : interiorFaceCount F s u = 0 := by
  cases s with
  | zero => omega
  | succ s' =>
    cases u with
    | zero => rfl
    | succ u' =>
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      obtain ⟨_, _⟩ := Finset.mem_Icc.mp hr
      rw [F.f_eq_zero_of_lt (by omega) (by omega)]; simp

private theorem existsUnique_minimal_carrier {ι ι' E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : PreAbstractSimplicialComplex ι} {K' : PreAbstractSimplicialComplex ι'}
    {G G' : Geometry.SimplicialComplex ℝ E} {v : ι ↪ E} {v' : ι' ↪ E}
    (hsub : IsGeometricSubdivisionIn E K K' G G' v v') {τ : Finset E} (hτ : τ ∈ G'.faces) :
    ∃! ω : Finset E, ω ∈ G.faces ∧
      ∀ σ ∈ G.faces, (convexHull ℝ (τ : Set E) ⊆ convexHull ℝ (σ : Set E) ↔ ω ⊆ σ) := by
  classical
  have hτ_ne : τ.Nonempty := G'.nonempty_of_mem_faces hτ
  have hn_pos : (0 : ℝ) < τ.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hτ_ne)
  let b : E := ∑ x ∈ τ, (τ.card : ℝ)⁻¹ • x
  have hb_τ : b ∈ convexHull ℝ (τ : Set E) :=
    (convex_convexHull ℝ (τ : Set E)).sum_mem (fun _ _ ↦ by positivity)
      (by simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne'])
      fun x hx ↦ subset_convexHull ℝ _ (Finset.mem_coe.mpr hx)
  obtain ⟨σ₀, hσ₀, hb_σ₀⟩ := Geometry.SimplicialComplex.mem_space_iff.mp
    (hsub.2.2.1.symm ▸ G'.convexHull_subset_space hτ hb_τ)
  rw [hsub.2.2.2 σ₀ hσ₀] at hb_σ₀
  obtain ⟨τ', hτ', hsub_mem⟩ := Set.mem_iUnion₂.mp hb_σ₀
  obtain ⟨hτ'_sub, hb_τ'⟩ := Set.mem_iUnion.mp hsub_mem
  have hb_inter : b ∈ convexHull ℝ (τ ∩ τ' : Set E) :=
    G'.inter_subset_convexHull hτ hτ' ⟨hb_τ, hb_τ'⟩
  have hτ_sub_τ' : τ ⊆ τ' := by
    rw [← Finset.coe_inter, Finset.convexHull_eq] at hb_inter
    obtain ⟨w, _, hw_sum, hw_cm⟩ := hb_inter
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum] at hw_cm; simp only [id_eq] at hw_cm
    let w₁ : τ → ℝ := fun x ↦ if x.1 ∈ τ ∩ τ' then w x.1 else 0
    let w₂ : τ → ℝ := fun _ ↦ (τ.card : ℝ)⁻¹
    have hsum₁ : ∑ x : τ, w₁ x = 1 := by
      change ∑ x ∈ τ.attach, (if x.1 ∈ τ ∩ τ' then w x.1 else 0) = 1
      rw [Finset.sum_attach τ (fun x ↦ if x ∈ τ ∩ τ' then w x else 0),
        ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr Finset.inter_subset_left]; exact hw_sum
    have hsum₂ : ∑ x : τ, w₂ x = 1 := by
      simp [w₂, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne']
    have hcomb_eq : ∑ x : τ, w₁ x • x.1 = ∑ x : τ, w₂ x • x.1 := by
      have hl : ∑ x : τ, w₁ x • x.1 = ∑ x ∈ τ ∩ τ', w x • x := by
        have hite : ∀ x : E, (if x ∈ τ ∩ τ' then w x else 0) • x =
            if x ∈ τ ∩ τ' then w x • x else 0 := fun x ↦ by split_ifs <;> simp
        change ∑ x ∈ τ.attach, (if x.1 ∈ τ ∩ τ' then w x.1 else 0) • x.1 = _
        rw [Finset.sum_attach τ (fun x ↦ (if x ∈ τ ∩ τ' then w x else 0) • x)]
        simp_rw [hite, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr Finset.inter_subset_left]
      have hr : ∑ x : τ, w₂ x • x.1 = b := by
        change ∑ x ∈ τ.attach, (τ.card : ℝ)⁻¹ • x.1 = b
        exact Finset.sum_attach τ fun x ↦ (τ.card : ℝ)⁻¹ • x
      rw [hl, hr, ← hw_cm]
    have heq_w := (G'.indep hτ).eq_of_sum_eq_sum (hsum₁.trans hsum₂.symm) hcomb_eq
    intro x hx; have hpos : 0 < w₁ ⟨x, hx⟩ := by rw [heq_w ⟨x, hx⟩ (Finset.mem_univ _)]; positivity
    by_contra hx_not; have : w₁ ⟨x, hx⟩ = 0 := by simp [w₁, Finset.mem_inter, hx_not]
    linarith
  let S := σ₀.powerset.filter fun σ ↦
    σ ∈ G.faces ∧ convexHull ℝ (τ : Set E) ⊆ convexHull ℝ (σ : Set E)
  obtain ⟨ω, hωS, hω_min⟩ := S.exists_min_image Finset.card
    ⟨σ₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hσ₀,
      (convexHull_mono (Finset.coe_subset.mpr hτ_sub_τ')).trans hτ'_sub⟩⟩
  obtain ⟨hω_sub₀, hωG, hτ_ω⟩ := Finset.mem_filter.mp hωS
  have hω_iff : ∀ σ ∈ G.faces, convexHull ℝ (τ : Set E) ⊆ convexHull ℝ (σ : Set E) ↔ ω ⊆ σ := by
    intro σ hσ
    refine ⟨fun hτ_σ ↦ ?_, fun hωσ ↦ hτ_ω.trans (convexHull_mono (Finset.coe_subset.mpr hωσ))⟩
    have hinter : convexHull ℝ (τ : Set E) ⊆ convexHull ℝ ((ω ∩ σ : Finset E) : Set E) := by
      rw [Finset.coe_inter]
      exact (Set.subset_inter hτ_ω hτ_σ).trans (G.inter_subset_convexHull hωG hσ)
    have hinter_ne : (ω ∩ σ).Nonempty := Finset.coe_nonempty.mp <|
      convexHull_nonempty_iff.mp ((convexHull_nonempty_iff.mpr (by simpa using hτ_ne)).mono hinter)
    exact Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      (hω_min (ω ∩ σ) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.inter_subset_left.trans (Finset.mem_powerset.mp hω_sub₀)),
        G.down_closed hωG Finset.inter_subset_left hinter_ne, hinter⟩)) ▸ Finset.inter_subset_right
  exact ⟨ω, ⟨hωG, hω_iff⟩, fun ω' ⟨hω'G, hω'_iff⟩ ↦
    Finset.Subset.antisymm ((hω'_iff ω hωG).mp hτ_ω)
      ((hω_iff ω' hω'G).mp ((hω'_iff ω' hω'G).mpr Finset.Subset.rfl))⟩

/-- Augmented face-count transformation
`\tilde{f}_s(K') = ∑_{u = 0}^d f^\circ(s, u) \tilde{f}_u(K)`. -/
theorem augFaceCount_eq_sum_interiorFaceCount {d : ℕ} {ι ι' : Type u}
    (F : FaceUniformTriangulation d) {K : PreAbstractSimplicialComplex ι}
    {K' : PreAbstractSimplicialComplex ι'} (hsub : IsFaceUniformSubdivisionOf F K K')
    {s : ℕ} (hs : s ≤ d) :
    (K'.augFaceCount s : ℤ) =
      ∑ u ∈ Finset.range (d + 1), interiorFaceCount F s u * (K.augFaceCount u : ℤ) := by
  classical
  cases s with
  | zero =>
    rw [PreAbstractSimplicialComplex.augFaceCount_zero, Nat.cast_one,
      Finset.sum_eq_single 0 (fun u _ hu0 ↦ ?_) (by simp)]
    · simp
    · obtain ⟨u', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero hu0); simp
  | succ i =>
    obtain ⟨hK_fin, hK'_fin, hK_dim, E, instG, instM, G, G', v, v', hgeom, hcount⟩ := hsub
    let _ : AddCommGroup E := instG; let _ : Module ℝ E := instM
    have hG_fin : G.faces.Finite := by
      rw [show G.faces = (fun σ : Finset ι ↦ σ.map v) '' K.faces by ext; exact hgeom.1 _]
      exact hK_fin.image _
    have hG'_fin : G'.faces.Finite := by
      rw [show G'.faces = (fun ρ : Finset ι' ↦ ρ.map v') '' K'.faces by ext; exact hgeom.2.1 _]
      exact hK'_fin.image _
    let FG := hG_fin.toFinset; let FG' := hG'_fin.toFinset
    let carrier (τ : Finset E) : Finset E :=
      if hτ : τ ∈ G'.faces then (existsUnique_minimal_carrier hgeom hτ).choose else ∅
    have hcar_spec : ∀ {τ : Finset E} (hτ : τ ∈ G'.faces),
        carrier τ ∈ G.faces ∧ ∀ σ ∈ G.faces,
          (convexHull ℝ (τ : Set E) ⊆ convexHull ℝ (σ : Set E) ↔ carrier τ ⊆ σ) := fun hτ ↦ by
      dsimp only [carrier]; rw [dite_eq_left hτ]
      exact (existsUnique_minimal_carrier hgeom hτ).choose_spec.1
    let N (ω : Finset E) : ℕ := (FG'.filter fun τ ↦ carrier τ = ω ∧ τ.card = i + 1).card
    have hclosed_sum : ∀ σ ∈ G.faces,
        ∑ ω ∈ σ.powerset.filter (fun t : Finset E ↦ t.Nonempty), (N ω : ℤ) =
          (F.f i (σ.card - 1) : ℤ) := fun σ hσ ↦ by
      rw [← hcount σ hσ i]
      have hset_eq : {τ : Finset E | τ ∈ G'.faces ∧
          convexHull ℝ (τ : Set E) ⊆ convexHull ℝ (σ : Set E) ∧ τ.card = i + 1} =
          ((FG'.filter fun τ ↦ carrier τ ⊆ σ ∧ τ.card = i + 1) : Set (Finset E)) := by
        ext τ; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, FG',
          Set.Finite.mem_toFinset]
        exact ⟨fun ⟨hτ, hsub_τ, hc⟩ ↦ ⟨hτ, ((hcar_spec hτ).2 σ hσ).mp hsub_τ, hc⟩,
          fun ⟨hτ, hsub_car, hc⟩ ↦ ⟨hτ, ((hcar_spec hτ).2 σ hσ).mpr hsub_car, hc⟩⟩
      rw [hset_eq, Set.ncard_coe_finset]; norm_cast; symm
      rw [← Finset.card_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
        hne (h1.1.symm.trans h2.1))]
      congr 1; ext τ; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_powerset]
      exact ⟨fun ⟨hτ, hsub_car, hc⟩ ↦
        ⟨carrier τ, ⟨hsub_car, G.nonempty_of_mem_faces
          (hcar_spec (hG'_fin.mem_toFinset.mp hτ)).1⟩, hτ, rfl, hc⟩,
        fun ⟨_, ⟨hωσ, _⟩, hτ, rfl, hc⟩ ↦ ⟨hτ, hωσ, hc⟩⟩
    have hN_eq : ∀ n : ℕ, ∀ ω ∈ G.faces, ω.card = n →
        (N ω : ℤ) = interiorFaceCount F (i + 1) n := by
      intro n; induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro ω hω hcard_ω
        have hn_pos : 1 ≤ n := hcard_ω ▸ Finset.card_pos.mpr (G.nonempty_of_mem_faces hω)
        have htot := hclosed_sum ω hω
        rw [show (ω.powerset.filter fun t : Finset E ↦ t.Nonempty) =
            insert ω (ω.powerset.filter fun t : Finset E ↦ t.Nonempty ∧ t ⊂ ω) by
          ext t; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert,
            Finset.ssubset_iff_subset_ne]
          have := G.nonempty_of_mem_faces hω; grind, Finset.sum_insert (by simp)] at htot
        have hproper : ∑ η ∈ ω.powerset.filter (fun t : Finset E ↦ t.Nonempty ∧ t ⊂ ω), (N η : ℤ) =
            ∑ r ∈ Finset.Icc 1 (n - 1), (n.choose r : ℤ) * interiorFaceCount F (i + 1) r := by
          rw [Finset.sum_congr rfl fun η hη ↦ by
              obtain ⟨_, hη_ne, hη_ss⟩ := Finset.mem_filter.mp hη
              exact ih η.card (hcard_ω ▸ Finset.card_lt_card hη_ss) η
                (G.down_closed hω hη_ss.subset hη_ne) rfl,
            show (ω.powerset.filter fun t : Finset E ↦ t.Nonempty ∧ t ⊂ ω) =
                (Finset.Icc 1 (n - 1)).biUnion (fun r ↦ ω.powersetCard r) by
              ext η; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
                Finset.mem_Icc, Finset.mem_powersetCard, Finset.ssubset_def]
              refine ⟨fun ⟨hηω, hη_ne, _, hnot⟩ ↦ ?_, fun ⟨r, ⟨hr1, hrn⟩, hηω, hrc⟩ ↦ ?_⟩
              · have := hcard_ω ▸ Finset.card_lt_card ⟨hηω, hnot⟩
                exact ⟨η.card, ⟨Finset.card_pos.mpr hη_ne, by omega⟩, hηω, rfl⟩
              · refine ⟨hηω, Finset.card_pos.mp (by omega), hηω, fun hωη ↦ ?_⟩
                have := Finset.card_le_card hωη; omega,
            Finset.sum_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr
              fun _ h1 h2 ↦ hne ((Finset.mem_powersetCard.mp h1).2.symm.trans
                (Finset.mem_powersetCard.mp h2).2))]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_congr rfl (fun η hη ↦
              congrArg (interiorFaceCount F (i + 1)) (Finset.mem_powersetCard.mp hη).2),
            Finset.sum_const, Finset.card_powersetCard, hcard_ω, nsmul_eq_mul]
        have hfull := sum_choose_mul_interiorFaceCount F (Nat.succ_pos i) hn_pos
        rw [show Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) by
            ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp; omega), Nat.choose_self, Nat.cast_one, one_mul,
          Nat.succ_eq_add_one, Nat.add_sub_cancel] at hfull
        rw [hcard_ω, hproper] at htot; linarith
    have hcard_emb : ∀ {α : Type u} (P : PreAbstractSimplicialComplex α) (emb : α ↪ E)
        (FP : Finset (Finset E)) (hFP : ∀ τ, τ ∈ FP ↔ ∃ σ ∈ P, σ.map emb = τ) (k : ℕ),
        P.faceCount k = (FP.filter fun τ ↦ τ.card = k + 1).card := fun P emb FP hFP k ↦ by
      rw [PreAbstractSimplicialComplex.faceCount_def, ← Set.ncard_coe_finset,
        show ((FP.filter fun τ ↦ τ.card = k + 1) : Set (Finset E)) =
            (fun σ : Finset _ ↦ σ.map emb) '' {σ | σ ∈ P ∧ σ.card = k + 1} by
          ext τ; simp only [Finset.mem_coe, Finset.mem_filter, Set.mem_image, Set.mem_ofPred_eq,
            hFP τ]
          exact ⟨fun ⟨⟨σ, hσ, hστ⟩, hc⟩ ↦ ⟨σ, ⟨hσ, by subst hστ; simpa using hc⟩, hστ⟩,
            fun ⟨σ, ⟨hσ, hc⟩, hστ⟩ ↦ ⟨⟨σ, hσ, hστ⟩, by subst hστ; simpa using hc⟩⟩,
        Set.ncard_image_of_injective _ (Finset.map_injective emb)]
    have hpart : (FG'.filter fun τ ↦ τ.card = i + 1).card = ∑ ω ∈ FG, N ω := by
      rw [← Finset.card_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
        hne (h1.1.symm.trans h2.1))]
      congr 1; ext τ; simp only [Finset.mem_filter, Finset.mem_biUnion, FG, Set.Finite.mem_toFinset]
      exact ⟨fun ⟨hτ, hc⟩ ↦ ⟨carrier τ, (hcar_spec (hG'_fin.mem_toFinset.mp hτ)).1, hτ, rfl, hc⟩,
        fun ⟨_, _, hτ, _, hc⟩ ↦ ⟨hτ, hc⟩⟩
    rw [PreAbstractSimplicialComplex.augFaceCount_succ,
      hcard_emb K' v' FG' (fun τ ↦ hG'_fin.mem_toFinset.trans (hgeom.2.1 τ)) i, hpart, Nat.cast_sum]
    have hsum_FG : ∑ ω ∈ FG, (N ω : ℤ) =
        ∑ u ∈ Finset.Icc 1 d, interiorFaceCount F (i + 1) u * (K.augFaceCount u : ℤ) := by
      conv_lhs => rw [show FG = (Finset.Icc 1 d).biUnion (fun u ↦ FG.filter fun ω ↦ ω.card = u) by
        ext ω; simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
        refine ⟨fun hω ↦ ?_, fun ⟨_, _, hω, _⟩ ↦ hω⟩
        obtain ⟨σ, hσ, rfl⟩ := (hgeom.1 ω).mp (hG_fin.mem_toFinset.mp hω)
        exact ⟨(σ.map v).card, ⟨Finset.card_pos.mpr
          (G.nonempty_of_mem_faces (hG_fin.mem_toFinset.mp hω)), by simpa using hK_dim σ hσ⟩,
          hω, rfl⟩]
      rw [Finset.sum_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
        hne (h1.symm.trans h2))]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hu).1
      have hc : ∑ ω ∈ FG.filter (fun ω ↦ ω.card = j + 1), (N ω : ℤ) =
          ∑ _ω ∈ FG.filter (fun ω ↦ ω.card = j + 1), interiorFaceCount F (i + 1) (j + 1) :=
        Finset.sum_congr rfl fun ω hω ↦
          hN_eq (j + 1) ω (hG_fin.mem_toFinset.mp (Finset.mem_filter.mp hω).1)
            (Finset.mem_filter.mp hω).2
      rw [hc, Finset.sum_const, nsmul_eq_mul, PreAbstractSimplicialComplex.augFaceCount_succ,
        hcard_emb K v FG (fun ω ↦ hG_fin.mem_toFinset.trans (hgeom.1 ω)) j, mul_comm]
    rw [hsum_FG, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos d),
      show Finset.Ico 1 (d + 1) = Finset.Icc 1 d by
        ext u; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega,
      interiorFaceCount_succ_zero, zero_mul, zero_add]

/-- Integer change-of-basis matrix `f ↦ h` of size `(d + 1) × (d + 1)`. -/
def fToHMatrix (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ :=
  Matrix.of fun i s ↦
    if s.val ≤ i.val then (-1 : ℤ) ^ (i.val - s.val) * ((d - s.val).choose (i.val - s.val) : ℤ)
    else 0

theorem fToHMatrix_def (d : ℕ) : fToHMatrix d = Matrix.of fun i s ↦
    if s.val ≤ i.val then (-1 : ℤ) ^ (i.val - s.val) * ((d - s.val).choose (i.val - s.val) : ℤ)
    else 0 := by rfl

@[simp, grind =]
theorem fToHMatrix_apply (d : ℕ) (i s : Fin (d + 1)) : fToHMatrix d i s =
    if s.val ≤ i.val then (-1 : ℤ) ^ (i.val - s.val) * ((d - s.val).choose (i.val - s.val) : ℤ)
    else 0 := by rfl

/-- Integer change-of-basis matrix `h ↦ f` of size `(d + 1) × (d + 1)`. -/
def hToFMatrix (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ :=
  Matrix.of fun u j ↦ if j.val ≤ u.val then ((d - j.val).choose (u.val - j.val) : ℤ) else 0

theorem hToFMatrix_def (d : ℕ) : hToFMatrix d =
    Matrix.of fun u j ↦ if j.val ≤ u.val then ((d - j.val).choose (u.val - j.val) : ℤ) else 0 := by
  rfl

@[simp, grind =]
theorem hToFMatrix_apply (d : ℕ) (u j : Fin (d + 1)) : hToFMatrix d u j =
    if j.val ≤ u.val then ((d - j.val).choose (u.val - j.val) : ℤ) else 0 := by rfl

theorem fToHMatrix_mul_hToFMatrix (d : ℕ) : fToHMatrix d * hToFMatrix d = 1 := by
  ext i j
  simp only [Matrix.mul_apply, fToHMatrix, hToFMatrix, Matrix.of_apply, Matrix.one_apply]
  by_cases hij : j.val ≤ i.val
  · have hsum_eq : ∑ k : Fin (d + 1),
        (if k.val ≤ i.val then (-1 : ℤ) ^ (i.val - k.val) *
          ((d - k.val).choose (i.val - k.val) : ℤ) else 0) *
        (if j.val ≤ k.val then ((d - j.val).choose (k.val - j.val) : ℤ) else 0) =
        (((d - j.val).choose (i.val - j.val) : ℤ)) *
          ∑ m ∈ Finset.range (i.val - j.val + 1),
            (-1 : ℤ) ^ m * ((i.val - j.val).choose m : ℤ) := by
      have hite : ∀ k : Fin (d + 1),
          (if k.val ≤ i.val then (-1 : ℤ) ^ (i.val - k.val) *
            ((d - k.val).choose (i.val - k.val) : ℤ) else 0) *
          (if j.val ≤ k.val then ((d - j.val).choose (k.val - j.val) : ℤ) else 0) =
          if j.val ≤ k.val ∧ k.val ≤ i.val then
            (-1 : ℤ) ^ (i.val - k.val) * (((d - j.val).choose (k.val - j.val) : ℤ) *
              ((d - k.val).choose (i.val - k.val) : ℤ)) else 0 := fun k ↦ by
        by_cases h1 : k.val ≤ i.val <;> by_cases h2 : j.val ≤ k.val <;> simp [h1, h2]; ring
      simp_rw [hite, ← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_bij (fun k _ ↦ i.val - k.val)
        (fun k hk ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hk).2; omega))
        (fun k₁ hk₁ k₂ hk₂ _ ↦ Fin.ext (by
          have := (Finset.mem_filter.mp hk₁).2; have := (Finset.mem_filter.mp hk₂).2; omega))
        (fun m hm ↦ ⟨⟨i.val - m, by have := Finset.mem_range.mp hm; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            dsimp only; have := Finset.mem_range.mp hm; omega⟩,
          by dsimp only; have := Finset.mem_range.mp hm; omega⟩)
        fun k hk ↦ ?_
      obtain ⟨_, hjk, hki⟩ := Finset.mem_filter.mp hk
      have h := Nat.choose_mul (n := d - j.val) (k := i.val - j.val) (s := k.val - j.val) (by omega)
      rw [show d - j.val - (k.val - j.val) = d - k.val by omega,
        show i.val - j.val - (k.val - j.val) = i.val - k.val by omega] at h
      have hcm : ((d - j.val).choose (k.val - j.val) : ℤ) *
          ((d - k.val).choose (i.val - k.val) : ℤ) =
          ((d - j.val).choose (i.val - j.val) : ℤ) *
            ((i.val - j.val).choose (i.val - k.val) : ℤ) := by
        rw [← Nat.choose_symm (by omega : i.val - k.val ≤ i.val - j.val),
          show i.val - j.val - (i.val - k.val) = k.val - j.val by omega]
        exact_mod_cast h.symm
      rw [hcm]; ring
    rw [hsum_eq, Int.alternating_sum_range_choose]
    by_cases heq : i = j
    · subst heq; simp
    · rw [ite_eq_right (fun h0 ↦ heq (Fin.ext (by omega))), ite_eq_right heq, mul_zero]
  · rw [ite_eq_right (fun h : i = j ↦ hij (h ▸ le_rfl))]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : k.val ≤ i.val
    · rw [ite_eq_right (show ¬ j.val ≤ k.val by omega), mul_zero]
    · rw [ite_eq_right hki, zero_mul]

theorem hToFMatrix_mul_fToHMatrix (d : ℕ) : hToFMatrix d * fToHMatrix d = 1 :=
  mul_eq_one_comm.mp (fToHMatrix_mul_hToFMatrix d)

/-- Integer `(d + 1) × (d + 1)` matrix of carrier-interior face counts `f^\circ(s, u)`. -/
def fcMatrix {d : ℕ} (F : FaceUniformTriangulation d) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ :=
  Matrix.of fun s u ↦ interiorFaceCount F s.val u.val

theorem fcMatrix_def {d : ℕ} (F : FaceUniformTriangulation d) :
    fcMatrix F = Matrix.of fun s u ↦ interiorFaceCount F s.val u.val := by rfl

@[simp, grind =]
theorem fcMatrix_apply {d : ℕ} (F : FaceUniformTriangulation d) (s u : Fin (d + 1)) :
    fcMatrix F s u = interiorFaceCount F s.val u.val := by rfl

/-- Integer `h`-vector transformation matrix `fToHMatrix d * fcMatrix F * hToFMatrix d`. -/
def intHMatrix {d : ℕ} (F : FaceUniformTriangulation d) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ :=
  fToHMatrix d * fcMatrix F * hToFMatrix d

theorem intHMatrix_def {d : ℕ} (F : FaceUniformTriangulation d) :
    intHMatrix F = fToHMatrix d * fcMatrix F * hToFMatrix d := by rfl

/-- Real `h`-vector transformation matrix `H_F : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ`. -/
def hMatrix {d : ℕ} (F : FaceUniformTriangulation d) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  (intHMatrix F).map Int.cast

theorem hMatrix_def {d : ℕ} (F : FaceUniformTriangulation d) :
    hMatrix F = (intHMatrix F).map Int.cast := by rfl

@[simp, grind =]
theorem hMatrix_apply {d : ℕ} (F : FaceUniformTriangulation d) (i j : Fin (d + 1)) :
    hMatrix F i j = (intHMatrix F i j : ℝ) := by rfl

/-- First part of Athanasiadis's transformation proposition: `h^{K'} = H_F h^K`. -/
theorem hVec_eq_hMatrix_mulVec {d : ℕ} {ι ι' : Type u} (F : FaceUniformTriangulation d)
    {K : PreAbstractSimplicialComplex ι} {K' : PreAbstractSimplicialComplex ι'}
    (hsub : IsFaceUniformSubdivisionOf F K K') :
    hVec K' d = hMatrix F *ᵥ hVec K d := by
  suffices hint : ∀ i : Fin (d + 1),
      K'.hNumber d i.val = (intHMatrix F *ᵥ fun j : Fin (d + 1) ↦ K.hNumber d j.val) i by
    ext i; simp only [hVec_apply, Matrix.mulVec, dotProduct, hMatrix_apply]
    rw [hint i]; simp [Matrix.mulVec, dotProduct]
  intro i
  have hfK' : ∀ s : Fin (d + 1), (K'.augFaceCount s.val : ℤ) =
      (fcMatrix F *ᵥ (hToFMatrix d *ᵥ fun j : Fin (d + 1) ↦ K.hNumber d j.val)) s := fun s ↦ by
    have haugK : ∀ u : Fin (d + 1), (K.augFaceCount u.val : ℤ) =
        (hToFMatrix d *ᵥ fun j : Fin (d + 1) ↦ K.hNumber d j.val) u := fun u ↦ by
      rw [K.augFaceCount_eq_sum_hNumber (Nat.lt_succ_iff.mp u.isLt)]
      simp only [Matrix.mulVec, dotProduct, hToFMatrix, Matrix.of_apply, ite_mul, zero_mul,
        ← Finset.sum_filter]
      exact Finset.sum_bij (fun j hj ↦ ⟨j, by have := Finset.mem_range.mp hj; omega⟩)
        (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := Finset.mem_range.mp hj; dsimp; omega⟩)
        (fun _ _ _ _ h ↦ congrArg Fin.val h)
        (fun j hj ↦ ⟨j.val, Finset.mem_range.mpr (by
          have := (Finset.mem_filter.mp hj).2; omega), Fin.ext rfl⟩) fun _ _ ↦ rfl
    rw [augFaceCount_eq_sum_interiorFaceCount F hsub (Nat.lt_succ_iff.mp s.isLt),
      ← Fin.sum_univ_eq_sum_range]
    simp_rw [haugK]; simp only [Matrix.mulVec, dotProduct, fcMatrix, Matrix.of_apply]
  have hmul_assoc : (intHMatrix F *ᵥ fun j ↦ K.hNumber d j.val) i =
      ∑ s : Fin (d + 1), fToHMatrix d i s *
        (fcMatrix F *ᵥ (hToFMatrix d *ᵥ fun j ↦ K.hNumber d j.val)) s := by
    rw [intHMatrix, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; rfl
  rw [K'.hNumber_eq_sum (Nat.lt_succ_iff.mp i.isLt), hmul_assoc]
  simp_rw [← hfK']
  simp only [fToHMatrix, Matrix.of_apply, ite_mul, zero_mul, ← Finset.sum_filter]
  exact Finset.sum_bij (fun s hs ↦ ⟨s, by have := Finset.mem_range.mp hs; omega⟩)
    (fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have := Finset.mem_range.mp hs; dsimp; omega⟩)
    (fun _ _ _ _ h ↦ congrArg Fin.val h)
    (fun s hs ↦ ⟨s.val, Finset.mem_range.mpr (by
      have := (Finset.mem_filter.mp hs).2; omega), Fin.ext rfl⟩) fun _ _ ↦ rfl


end TransformationMatrix

end Papers.arxiv_2404_03500
