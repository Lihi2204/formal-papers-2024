module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningxin Zhang, "Characteristic Polynomials
   of Deformations of Coxeter Arrangements Via Levels of Regions", arXiv:2411.03756,
   https://arxiv.org/abs/2411.03756, DOI: https://doi.org/10.1007/s00454-026-00826-w. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03756.Background

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Characteristic Polynomials of Non-Degenerate Type A Deformations via Region Levels

Formalization of the type $A_{n-1}$ Coxeter arrangement, its non-degenerate affine deformations,
the coordinate-omission restriction lemma, the level-count expansion of the characteristic
polynomial, Zaslavsky consistency at $t = -1$, and the three-dimensional five-hyperplane example
from `arXiv:2411.03756` (Ningxin Zhang, *Characteristic Polynomials of Deformations of Coxeter
Arrangements Via Levels of Regions*).

## Main declarations

- **Type $A_{n-1}$ Coxeter arrangement and non-degenerate deformations**:
  `typeAHyperplane`, `typeAHyperplane_swap`, `typeAHyperplane_parallel`, `coxeterTypeA`,
  `IsTypeADeformation`, `IsNondegTypeADeformation`,
  `isNondegTypeADeformation_coxeterTypeA`, `isRationalArrangement_coxeterTypeA`.
- **Restriction stability**: `omitCoordEquiv`, `isNondegTypeADeformation_restrictAlong_typeA`.
- **Coxeter type $A_{n-1}$ base case**: `charPolySet_coxeterTypeA`, `charPolyRat_coxeterTypeA`,
  `regionCount_coxeterTypeA`, `regionLevelCount_coxeterTypeA`.
- **Main level expansion**: `typeALevelExpansion`,
  `typeALevelExpansion_insert_of_parallel`, `charPolyRat_eq_of_isNondegTypeADeformation`.
- **Zaslavsky consistency and three-dimensional witness**:
  `zaslavsky_consistency_typeA`, `exampleTypeAThreeArr`,
  `isNondegTypeADeformation_exampleTypeAThreeArr`, `charPolySet_exampleTypeAThreeArr`,
  `regionCount_exampleTypeAThreeArr`, `regionLevelCount_exampleTypeAThreeArr`,
  `charPolyRat_exampleTypeAThreeArr`.

## Source correspondence

- `main.tex` Section 1 (`\label{typeA}`,
  Remark 1.2, Example 1.3) and Section 3.1 (`\label{lemma:nonde}`, proof of `\label{thm:typeA}`).
-/

public section

namespace Papers.arxiv_2411_03756

open scoped Finset Polynomial
open HyperplaneArrangement
open Module (finrank)

/-! ### 1. Type $A_{n-1}$ Coxeter arrangement and non-degenerate deformations -/

private noncomputable def typeADiffForm (n : ℕ) (i j : Fin n) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ where
  toFun x := x i - x j
  map_add' x y := by simp; ring
  map_smul' r x := by simp; ring

private lemma typeADiffForm_apply (n : ℕ) (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    typeADiffForm n i j x = x i - x j := by rfl

private lemma typeADiffForm_ne_zero (n : ℕ) (i j : Fin n) (hij : i ≠ j) :
    typeADiffForm n i j ≠ 0 := by
  intro h0
  let eᵢ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun m : Fin n ↦ if m = i then (1 : ℝ) else 0
  have hev := LinearMap.congr_fun h0 eᵢ
  rw [typeADiffForm_apply, LinearMap.zero_apply] at hev
  change (if i = i then (1 : ℝ) else 0) - (if j = i then (1 : ℝ) else 0) = 0 at hev
  simp [hij.symm] at hev

/-- The affine hyperplane `{x ∈ ℝⁿ | x i - x j = a}` (`i ≠ j`) in the type `A_{n-1}` family. -/
noncomputable def typeAHyperplane (n : ℕ) (i j : Fin n) (hij : i ≠ j) (a : ℝ) :
    AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)) :=
  AffineHyperplane.mkOfDual (typeADiffForm_ne_zero n i j hij) a

@[simp, grind =]
theorem mem_typeAHyperplane_iff {n : ℕ} {i j : Fin n} (hij : i ≠ j) (a : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ typeAHyperplane n i j hij a ↔ x i - x j = a :=
  AffineHyperplane.mem_mkOfDual_iff (typeADiffForm_ne_zero n i j hij) a

private lemma direction_typeAHyperplane (n : ℕ) (i j : Fin n) (hij : i ≠ j) (a : ℝ) :
    (typeAHyperplane n i j hij a).direction = LinearMap.ker (typeADiffForm n i j) :=
  AffineHyperplane.direction_mkOfDual (typeADiffForm_ne_zero n i j hij) a

/-- Swapping indices `i` and `j` negates the offset `a` in `typeAHyperplane`. -/
theorem typeAHyperplane_swap {n : ℕ} {i j : Fin n} (hij : i ≠ j) (a : ℝ) :
    typeAHyperplane n j i hij.symm (-a) = typeAHyperplane n i j hij a := by
  ext x
  simp only [mem_typeAHyperplane_iff]
  constructor <;> intro h <;> linarith

/-- Any two hyperplanes `typeAHyperplane n i j hij a` and `typeAHyperplane n i j hij b` with the
same coordinate pair `(i, j)` are parallel. -/
theorem typeAHyperplane_parallel {n : ℕ} {i j : Fin n} (hij : i ≠ j) (a b : ℝ) :
    (typeAHyperplane n i j hij a).Parallel (typeAHyperplane n i j hij b) := by
  rw [AffineHyperplane.parallel_def, direction_typeAHyperplane, direction_typeAHyperplane]

/-- Two type `A` hyperplanes with opposite index order `(i, j)` and `(j, i)` are parallel. -/
theorem typeAHyperplane_parallel_swap {n : ℕ} {i j : Fin n} (hij : i ≠ j) (a b : ℝ) :
    (typeAHyperplane n i j hij a).Parallel (typeAHyperplane n j i hij.symm b) := by
  rw [AffineHyperplane.parallel_def, direction_typeAHyperplane, direction_typeAHyperplane]
  ext x
  simp only [LinearMap.mem_ker, typeADiffForm_apply, sub_eq_zero]
  exact eq_comm

/-- The Coxeter arrangement `\mathrm{Cox}_A(n) = \{x_i - x_j = 0 \mid i \ne j\}` of type
`A_{n-1}` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def coxeterTypeA (n : ℕ) :
    Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))) := by
  classical
  exact ((Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2) :
    Finset (Fin n × Fin n)).attach).image
    fun p ↦ typeAHyperplane n p.1.1 p.1.2
      ((Finset.mem_filter (p := fun q : Fin n × Fin n ↦ q.1 ≠ q.2)).mp p.2).2 0

@[simp, grind =]
theorem mem_coxeterTypeA_iff {n : ℕ}
    {H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))} :
    H ∈ coxeterTypeA n ↔ ∃ (i j : Fin n) (hij : i ≠ j), H = typeAHyperplane n i j hij 0 := by
  classical
  rw [coxeterTypeA, Finset.mem_image]
  refine ⟨fun ⟨p, _, hEq⟩ ↦
      ⟨p.1.1, p.1.2, ((Finset.mem_filter (p := fun q : Fin n × Fin n ↦ q.1 ≠ q.2)).mp p.2).2,
        hEq.symm⟩,
    fun ⟨i, j, hij, hEq⟩ ↦ ?_⟩
  have hmem : (i, j) ∈ (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2) :
      Finset (Fin n × Fin n)) :=
    (Finset.mem_filter (p := fun q : Fin n × Fin n ↦ q.1 ≠ q.2)).mpr ⟨Finset.mem_univ _, hij⟩
  exact ⟨⟨(i, j), hmem⟩, Finset.mem_attach _ _, hEq.symm⟩

/-- Predicate that every hyperplane of `A` in `EuclideanSpace ℝ (Fin n)` has the form
`x_i - x_j = a` (`i ≠ j`). -/
def IsTypeADeformation {n : ℕ}
    (A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))) : Prop :=
  ∀ H ∈ A, ∃ (i j : Fin n) (hij : i ≠ j) (a : ℝ), H = typeAHyperplane n i j hij a

lemma isTypeADeformation_def {n : ℕ}
    (A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))) :
    IsTypeADeformation A ↔
      ∀ H ∈ A, ∃ (i j : Fin n) (hij : i ≠ j) (a : ℝ), H = typeAHyperplane n i j hij a := by rfl

@[simp, grind =]
theorem isTypeADeformation_iff {n : ℕ}
    {A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))} :
    IsTypeADeformation A ↔
      ∀ H ∈ A, ∃ (i j : Fin n) (hij : i ≠ j) (a : ℝ), H = typeAHyperplane n i j hij a := by rfl

/-- Predicate that `A` is a non-degenerate deformation of `\mathrm{Cox}_A(n)`: every
hyperplane in `A` has the form `x_i - x_j = a` (`i ≠ j`), and for every `i ≠ j` at least one
hyperplane `x_i - x_j = a` belongs to `A`. -/
def IsNondegTypeADeformation {n : ℕ}
    (A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))) : Prop :=
  IsTypeADeformation A ∧ ∀ (i j : Fin n) (hij : i ≠ j), ∃ a : ℝ, typeAHyperplane n i j hij a ∈ A

lemma isNondegTypeADeformation_def {n : ℕ}
    (A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))) :
    IsNondegTypeADeformation A ↔
      IsTypeADeformation A ∧
        ∀ (i j : Fin n) (hij : i ≠ j), ∃ a : ℝ, typeAHyperplane n i j hij a ∈ A := by rfl

@[simp, grind =]
theorem isNondegTypeADeformation_iff {n : ℕ}
    {A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))} :
    IsNondegTypeADeformation A ↔
      IsTypeADeformation A ∧
        ∀ (i j : Fin n) (hij : i ≠ j), ∃ a : ℝ, typeAHyperplane n i j hij a ∈ A := by rfl

/-- The Coxeter arrangement `coxeterTypeA n` is a non-degenerate type `A_{n-1}` deformation. -/
theorem isNondegTypeADeformation_coxeterTypeA (n : ℕ) :
    IsNondegTypeADeformation (coxeterTypeA n) := by
  refine ⟨fun H hH ↦ ?_, fun i j hij ↦ ⟨0, mem_coxeterTypeA_iff.mpr ⟨i, j, hij, rfl⟩⟩⟩
  obtain ⟨i, j, hij, rfl⟩ := mem_coxeterTypeA_iff.mp hH
  exact ⟨i, j, hij, 0, rfl⟩

private def typeAIntVec (n : ℕ) (i j : Fin n) : Fin n → ℤ :=
  fun m ↦ (if m = i then 1 else 0) - (if m = j then 1 else 0)

private lemma typeAIntVec_ne_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    typeAIntVec n i j ≠ 0 := by
  intro h0
  have hi := congrFun h0 i
  simp [typeAIntVec, hij] at hi

private lemma intEqGcd_typeAIntVec {n : ℕ} {i j : Fin n} (hij : i ≠ j) (b : ℤ) :
    intEqGcd (typeAIntVec n i j) b = 1 := by
  rw [intEqGcd_def]
  refine Nat.dvd_one.mp ?_
  have hdvd1 : Finset.univ.gcd (fun m : Fin n ↦ (typeAIntVec n i j m).natAbs) ∣ 1 := by
    have hdvd := Finset.gcd_dvd (f := fun m : Fin n ↦ (typeAIntVec n i j m).natAbs)
      (Finset.mem_univ i)
    simpa [typeAIntVec, hij] using hdvd
  exact Nat.dvd_trans (Nat.gcd_dvd_right _ _) hdvd1

private lemma sum_typeAIntVec_mul {R : Type*} [Ring R] {n : ℕ} (i j : Fin n) (x : Fin n → R) :
    ∑ m : Fin n, (typeAIntVec n i j m : R) * x m = x i - x j := by
  simp only [typeAIntVec, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
  have hi : ∑ m : Fin n, ((if m = i then (1 : ℤ) else 0 : ℤ) : R) * x m = x i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro m _ hmi; simp [hmi]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hj : ∑ m : Fin n, ((if m = j then (1 : ℤ) else 0 : ℤ) : R) * x m = x j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro m _ hmj; simp [hmj]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  rw [hi, hj]

private lemma typeAHyperplane_int_eq_mkOfIntEq {n : ℕ} {i j : Fin n} (hij : i ≠ j) (b : ℤ) :
    typeAHyperplane n i j hij (b : ℝ) = mkOfIntEq (typeAIntVec_ne_zero hij) b := by
  ext x
  rw [mem_typeAHyperplane_iff, mem_mkOfIntEq_iff, sum_typeAIntVec_mul]

private lemma typeAHyperplane_zero_eq_mkOfIntEq {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    typeAHyperplane n i j hij 0 = mkOfIntEq (typeAIntVec_ne_zero hij) 0 := by
  simpa using typeAHyperplane_int_eq_mkOfIntEq hij 0

/-- Every hyperplane of `coxeterTypeA n` is rational, so `coxeterTypeA n` is a rational
arrangement. -/
theorem isRationalArrangement_coxeterTypeA (n : ℕ) :
    IsRationalArrangement (coxeterTypeA n) := by
  rw [isRationalArrangement_iff]
  intro H hH
  obtain ⟨i, j, hij, rfl⟩ := mem_coxeterTypeA_iff.mp hH
  rw [typeAHyperplane_zero_eq_mkOfIntEq hij]
  exact isRationalHyperplane_mkOfIntEq (typeAIntVec_ne_zero hij) 0

/-! ### 2. Restriction stability for non-degenerate type $A$ deformations -/

private def omitIdx {n : ℕ} (l k : Fin (n + 1)) (hkl : k ≠ l) : Fin n :=
  if hlt : k < l then ⟨k.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ l.isLt)⟩
  else ⟨k.val - 1, by
    have hgt : l < k := lt_of_le_of_ne (not_lt.mp hlt) hkl.symm
    have hk := k.isLt
    omega⟩

private lemma succAbove_omitIdx {n : ℕ} (l k : Fin (n + 1)) (hkl : k ≠ l) :
    l.succAbove (omitIdx l k hkl) = k := by
  apply Fin.ext
  have hne : l.val ≠ k.val := Fin.val_ne_of_ne hkl.symm
  dsimp only [omitIdx, Fin.succAbove]
  split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega

private lemma omitIdx_succAbove {n : ℕ} (l : Fin (n + 1)) (m : Fin n) :
    omitIdx l (l.succAbove m) (Fin.succAbove_ne l m) = m :=
  l.succAbove_right_injective (succAbove_omitIdx l (l.succAbove m) (Fin.succAbove_ne l m))

private def insCoord {n : ℕ} (l : Fin (n + 1)) (x : ℝ) (y : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.insertNth (α := fun _ ↦ ℝ) l x y

private lemma insCoord_apply_same {n : ℕ} (l : Fin (n + 1)) (x : ℝ) (y : Fin n → ℝ) :
    insCoord l x y l = x :=
  Fin.insertNth_apply_same (α := fun _ ↦ ℝ) l x y

private lemma insCoord_apply_succAbove {n : ℕ} (l : Fin (n + 1)) (x : ℝ) (y : Fin n → ℝ)
    (m : Fin n) :
    insCoord l x y (l.succAbove m) = y m :=
  Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) l x y m

/-- Coordinate-omission affine isomorphism `↥(typeAHyperplane (n + 1) k l hkl a) ≃ᵃ[ℝ] ℝⁿ`
dropping the `l`-th coordinate and recovering `x l = x k - a`. -/
noncomputable def omitCoordEquiv {n : ℕ} (k l : Fin (n + 1)) (hkl : k ≠ l) (a : ℝ) :
    ↥(typeAHyperplane (n + 1) k l hkl a) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 fun m : Fin n ↦ x.1 (l.succAbove m)
  invFun y :=
    ⟨WithLp.toLp 2 (insCoord l (y (omitIdx l k hkl) - a) y.ofLp), by
      rw [mem_typeAHyperplane_iff]
      change insCoord l (y (omitIdx l k hkl) - a) y.ofLp k -
        insCoord l (y (omitIdx l k hkl) - a) y.ofLp l = a
      have hk : insCoord l (y (omitIdx l k hkl) - a) y.ofLp
          (l.succAbove (omitIdx l k hkl)) = y (omitIdx l k hkl) :=
        insCoord_apply_succAbove _ _ _ _
      rw [succAbove_omitIdx] at hk
      rw [hk, insCoord_apply_same]
      ring⟩
  left_inv x := by
    ext i
    refine Fin.succAboveCases l ?_ ?_ i
    · change insCoord l (x.1 (l.succAbove (omitIdx l k hkl)) - a) _ l = x.1 l
      rw [insCoord_apply_same, succAbove_omitIdx]
      have hx : x.1 k - x.1 l = a := (mem_typeAHyperplane_iff hkl a).mp x.2
      linarith
    · intro m
      change insCoord l _ (fun j : Fin n ↦ x.1 (l.succAbove j)) (l.succAbove m) =
        x.1 (l.succAbove m)
      exact insCoord_apply_succAbove _ _ _ _
  right_inv y := by
    ext m
    change insCoord l (y (omitIdx l k hkl) - a) y.ofLp (l.succAbove m) = y m
    exact insCoord_apply_succAbove _ _ _ _
  linear :=
    { toFun := fun v ↦ WithLp.toLp 2 fun m : Fin n ↦ v.1 (l.succAbove m)
      invFun := fun w ↦
        ⟨WithLp.toLp 2 (insCoord l (w (omitIdx l k hkl)) w.ofLp), by
          rw [direction_typeAHyperplane, LinearMap.mem_ker, typeADiffForm_apply]
          change insCoord l (w (omitIdx l k hkl)) w.ofLp k -
            insCoord l (w (omitIdx l k hkl)) w.ofLp l = 0
          have hk : insCoord l (w (omitIdx l k hkl)) w.ofLp
              (l.succAbove (omitIdx l k hkl)) = w (omitIdx l k hkl) :=
            insCoord_apply_succAbove _ _ _ _
          rw [succAbove_omitIdx] at hk
          rw [hk, insCoord_apply_same, sub_self]⟩
      map_add' := fun _ _ ↦ by ext m; rfl
      map_smul' := fun _ _ ↦ by ext m; rfl
      left_inv := fun v ↦ by
        ext i
        refine Fin.succAboveCases l ?_ ?_ i
        · change insCoord l (v.1 (l.succAbove (omitIdx l k hkl))) _ l = v.1 l
          rw [insCoord_apply_same, succAbove_omitIdx]
          have hv : v.1 k - v.1 l = 0 := by
            let u : EuclideanSpace ℝ (Fin (n + 1)) := v.1
            have hv0 : u ∈ (typeAHyperplane (n + 1) k l hkl a).direction := v.2
            rw [direction_typeAHyperplane, LinearMap.mem_ker, typeADiffForm_apply] at hv0
            exact hv0
          linarith
        · intro m
          change insCoord l _ (fun j : Fin n ↦ v.1 (l.succAbove j)) (l.succAbove m) =
            v.1 (l.succAbove m)
          exact insCoord_apply_succAbove _ _ _ _
      right_inv := fun w ↦ by
        ext m
        change insCoord l (w (omitIdx l k hkl)) w.ofLp (l.succAbove m) = w m
        exact insCoord_apply_succAbove _ _ _ _ }
  map_vadd' p v := by
    ext m
    rfl

@[simp, grind =]
theorem omitCoordEquiv_apply {n : ℕ} (k l : Fin (n + 1)) (hkl : k ≠ l) (a : ℝ)
    (x : ↥(typeAHyperplane (n + 1) k l hkl a)) (m : Fin n) :
    omitCoordEquiv k l hkl a x m = x.1 (l.succAbove m) := by rfl

private lemma omitCoordEquiv_symm_apply_same {n : ℕ} (k l : Fin (n + 1)) (hkl : k ≠ l) (a : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ((omitCoordEquiv k l hkl a).symm y).1 l = y (omitIdx l k hkl) - a := by
  change insCoord l (y (omitIdx l k hkl) - a) y.ofLp l = y (omitIdx l k hkl) - a
  exact insCoord_apply_same _ _ _

private lemma omitCoordEquiv_symm_apply_succAbove {n : ℕ} (k l : Fin (n + 1)) (hkl : k ≠ l) (a : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (m : Fin n) :
    ((omitCoordEquiv k l hkl a).symm y).1 (l.succAbove m) = y m := by
  change insCoord l (y (omitIdx l k hkl) - a) y.ofLp (l.succAbove m) = y m
  exact insCoord_apply_succAbove _ _ _ _

private lemma map_restrictHyperplane_omitCoordEquiv {n : ℕ}
    {k l : Fin (n + 1)} (hkl : k ≠ l) (a : ℝ)
    {H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin (n + 1)))}
    (hne : H ≠ typeAHyperplane (n + 1) k l hkl a)
    (hinter : ((typeAHyperplane (n + 1) k l hkl a : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩
      (H : Set (EuclideanSpace ℝ (Fin (n + 1))))).Nonempty)
    {i j : Fin (n + 1)} (hij : i ≠ j) (b : ℝ)
    (hH : H = typeAHyperplane (n + 1) i j hij b) :
    ∃ (i' j' : Fin n) (hij' : i' ≠ j') (c : ℝ),
      (restrictHyperplane hne hinter).map (omitCoordEquiv k l hkl a) =
        typeAHyperplane n i' j' hij' c ∧
      (∀ (hi : i ≠ l) (hj : j ≠ l),
        i' = omitIdx l i hi ∧ j' = omitIdx l j hj ∧ c = b) := by
  let e := omitCoordEquiv k l hkl a
  let m₀ : Fin n := omitIdx l k hkl
  by_cases hil : i = l
  · subst i
    have hjl : j ≠ l := hij.symm
    let j' : Fin n := omitIdx l j hjl
    have hmj : m₀ ≠ j' := by
      intro hEq
      have hkj : k = j := by
        calc k = l.succAbove m₀ := (succAbove_omitIdx l k hkl).symm
          _ = l.succAbove j' := congrArg l.succAbove hEq
          _ = j := succAbove_omitIdx l j hjl
      subst j
      obtain ⟨x, hx₀, hxH⟩ := hinter
      rw [SetLike.mem_coe, mem_typeAHyperplane_iff] at hx₀
      rw [SetLike.mem_coe, hH, mem_typeAHyperplane_iff] at hxH
      apply hne
      rw [hH, ← typeAHyperplane_swap hkl a]
      congr 1
      linarith
    refine ⟨m₀, j', hmj, a + b, ?_, fun hi _ ↦ (hi rfl).elim⟩
    ext y
    rw [AffineHyperplane.mem_map_iff, mem_restrictHyperplane_iff, hH, mem_typeAHyperplane_iff,
      mem_typeAHyperplane_iff, omitCoordEquiv_symm_apply_same]
    have hyj : ((e.symm y).1) j = y j' := by
      conv_lhs => rw [← succAbove_omitIdx l j hjl]
      exact omitCoordEquiv_symm_apply_succAbove k l hkl a y j'
    rw [hyj]
    constructor <;> intro h <;> linarith
  · by_cases hjl : j = l
    · subst j
      let i' : Fin n := omitIdx l i hil
      have hmi : m₀ ≠ i' := by
        intro hEq
        have hki : k = i := by
          calc k = l.succAbove m₀ := (succAbove_omitIdx l k hkl).symm
            _ = l.succAbove i' := congrArg l.succAbove hEq
            _ = i := succAbove_omitIdx l i hil
        subst i
        obtain ⟨x, hx₀, hxH⟩ := hinter
        rw [SetLike.mem_coe, mem_typeAHyperplane_iff] at hx₀
        rw [SetLike.mem_coe, hH, mem_typeAHyperplane_iff] at hxH
        apply hne
        rw [hH]
        congr 1
        linarith
      refine ⟨m₀, i', hmi, a - b, ?_, fun _ hj ↦ (hj rfl).elim⟩
      ext y
      rw [AffineHyperplane.mem_map_iff, mem_restrictHyperplane_iff, hH, mem_typeAHyperplane_iff,
        mem_typeAHyperplane_iff, omitCoordEquiv_symm_apply_same]
      have hyi : ((e.symm y).1) i = y i' := by
        conv_lhs => rw [← succAbove_omitIdx l i hil]
        exact omitCoordEquiv_symm_apply_succAbove k l hkl a y i'
      rw [hyi]
      constructor <;> intro h <;> linarith
    · let i' : Fin n := omitIdx l i hil
      let j' : Fin n := omitIdx l j hjl
      have hij' : i' ≠ j' := fun hEq ↦ hij <| by
        calc i = l.succAbove i' := (succAbove_omitIdx l i hil).symm
          _ = l.succAbove j' := congrArg l.succAbove hEq
          _ = j := succAbove_omitIdx l j hjl
      refine ⟨i', j', hij', b, ?_, fun _ _ ↦ ⟨rfl, rfl, rfl⟩⟩
      ext y
      rw [AffineHyperplane.mem_map_iff, mem_restrictHyperplane_iff, hH, mem_typeAHyperplane_iff,
        mem_typeAHyperplane_iff]
      have hyi : ((e.symm y).1) i = y i' := by
        conv_lhs => rw [← succAbove_omitIdx l i hil]
        exact omitCoordEquiv_symm_apply_succAbove k l hkl a y i'
      have hyj : ((e.symm y).1) j = y j' := by
        conv_lhs => rw [← succAbove_omitIdx l j hjl]
        exact omitCoordEquiv_symm_apply_succAbove k l hkl a y j'
      rw [hyi, hyj]

/-- Restricting a non-degenerate type `A_n` deformation `A` in `ℝ^{n+1}` along any hyperplane
`H₀ = {x_k - x_l = a} ∈ A` via `omitCoordEquiv k l hkl a` yields a non-degenerate type
`A_{n-1}` deformation in `ℝⁿ`. -/
theorem isNondegTypeADeformation_restrictAlong_typeA {n : ℕ}
    {A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin (n + 1))))}
    (hA : IsNondegTypeADeformation A) {k l : Fin (n + 1)} (hkl : k ≠ l) (a : ℝ) :
    IsNondegTypeADeformation
      (restrictAlong A (typeAHyperplane (n + 1) k l hkl a) (omitCoordEquiv k l hkl a)) := by
  let H₀ := typeAHyperplane (n + 1) k l hkl a
  let e := omitCoordEquiv k l hkl a
  refine ⟨fun K' hK' ↦ ?_, fun i' j' hij' ↦ ?_⟩
  · rw [mem_restrictAlong_iff, mem_restrictAffine_iff] at hK'
    obtain ⟨H, hHA, hne, hinter, hEq⟩ := hK'
    obtain ⟨i, j, hij, b, hH⟩ := hA.1 H hHA
    obtain ⟨p', q', hpq', c, hmap, _⟩ :=
      map_restrictHyperplane_omitCoordEquiv hkl a hne hinter hij b hH
    have hK'_eq : K' = (restrictHyperplane hne hinter).map e := by
      rw [hEq, ← AffineHyperplane.map_symm, Equiv.apply_symm_apply]
    exact ⟨p', q', hpq', c, hK'_eq.trans hmap⟩
  · let i := l.succAbove i'
    let j := l.succAbove j'
    have hij : i ≠ j := l.succAbove_right_injective.ne hij'
    have hil : i ≠ l := Fin.succAbove_ne l i'
    have hjl : j ≠ l := Fin.succAbove_ne l j'
    obtain ⟨b, hHA⟩ := hA.2 i j hij
    let H := typeAHyperplane (n + 1) i j hij b
    have hne : H ≠ H₀ := by
      intro hEq
      have hdir := congrArg AffineHyperplane.direction hEq
      rw [direction_typeAHyperplane, direction_typeAHyperplane] at hdir
      let v : EuclideanSpace ℝ (Fin (n + 1)) :=
        WithLp.toLp 2 fun m : Fin (n + 1) ↦ if m = l then (1 : ℝ) else 0
      have hvH : v ∈ LinearMap.ker (typeADiffForm (n + 1) i j) := by
        rw [LinearMap.mem_ker, typeADiffForm_apply]
        change (if i = l then (1 : ℝ) else 0) - (if j = l then (1 : ℝ) else 0) = 0
        simp [hil, hjl]
      rw [hdir, LinearMap.mem_ker, typeADiffForm_apply] at hvH
      change (if k = l then (1 : ℝ) else 0) - (if l = l then (1 : ℝ) else 0) = 0 at hvH
      simp [hkl] at hvH
    let y₀ : Fin n → ℝ := fun m : Fin n ↦ if m = i' then b else 0
    let x₀ : EuclideanSpace ℝ (Fin (n + 1)) :=
      WithLp.toLp 2 (insCoord l (y₀ (omitIdx l k hkl) - a) y₀)
    have hx₀_H₀ : x₀ ∈ (H₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
      rw [SetLike.mem_coe, mem_typeAHyperplane_iff]
      change insCoord l (y₀ (omitIdx l k hkl) - a) y₀ k -
        insCoord l (y₀ (omitIdx l k hkl) - a) y₀ l = a
      have hk : insCoord l (y₀ (omitIdx l k hkl) - a) y₀
          (l.succAbove (omitIdx l k hkl)) = y₀ (omitIdx l k hkl) :=
        insCoord_apply_succAbove _ _ _ _
      rw [succAbove_omitIdx] at hk
      rw [hk, insCoord_apply_same]
      ring
    have hx₀_H : x₀ ∈ (H : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
      rw [SetLike.mem_coe, mem_typeAHyperplane_iff]
      change insCoord l (y₀ (omitIdx l k hkl) - a) y₀ (l.succAbove i') -
        insCoord l (y₀ (omitIdx l k hkl) - a) y₀ (l.succAbove j') = b
      rw [insCoord_apply_succAbove, insCoord_apply_succAbove]
      simp [y₀, hij'.symm]
    have hinter : ((H₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩
        (H : Set (EuclideanSpace ℝ (Fin (n + 1))))).Nonempty := ⟨x₀, hx₀_H₀, hx₀_H⟩
    obtain ⟨p', q', hpq', c, hmap, hcoords⟩ :=
      map_restrictHyperplane_omitCoordEquiv hkl a hne hinter hij b rfl
    obtain ⟨hp', hq', hc⟩ := hcoords hil hjl
    have hp'_eq : p' = i' := hp'.trans (omitIdx_succAbove l i')
    have hq'_eq : q' = j' := hq'.trans (omitIdx_succAbove l j')
    simp only [hp'_eq, hq'_eq, hc] at hmap
    have hback : ((restrictHyperplane hne hinter).map e).map e.symm =
        restrictHyperplane hne hinter := by
      ext x
      simp [AffineHyperplane.mem_map_iff]
    refine ⟨b, ?_⟩
    rw [← hmap, mem_restrictAlong_iff, hback, mem_restrictAffine_iff]
    exact ⟨H, hHA, hne, hinter, rfl⟩

/-! ### 3. Coxeter type $A_{n-1}$ base case -/

private lemma modComplement_coxeterTypeA_iff (n : ℕ)
    (F : Type*) [CommRing F] (x : Fin n → F) :
    x ∈ modComplement F (coxeterTypeA n) ↔ Function.Injective x := by
  rw [mem_modComplement_iff]
  refine ⟨fun h i j hxy ↦ ?_, fun hinj H hH hmem ↦ ?_⟩
  · by_contra hij
    have hH : typeAHyperplane n i j hij 0 ∈ coxeterTypeA n :=
      mem_coxeterTypeA_iff.mpr ⟨i, j, hij, rfl⟩
    have hg : IsUnit ((intEqGcd (typeAIntVec n i j) 0 : ℕ) : F) := by
      rw [intEqGcd_typeAIntVec hij 0]; simp
    have hmem : x ∈ modHyperplane F (typeAHyperplane n i j hij 0) := by
      rw [typeAHyperplane_zero_eq_mkOfIntEq hij,
        mem_modHyperplane_of_isIntDefiningEq_of_isUnit F (isIntDefiningEq_mkOfIntEq _ 0) hg,
        sum_typeAIntVec_mul, Int.cast_zero, sub_eq_zero]
      exact hxy
    exact h _ hH hmem
  · obtain ⟨i, j, hij, rfl⟩ := mem_coxeterTypeA_iff.mp hH
    have hg : IsUnit ((intEqGcd (typeAIntVec n i j) 0 : ℕ) : F) := by
      rw [intEqGcd_typeAIntVec hij 0]; simp
    rw [typeAHyperplane_zero_eq_mkOfIntEq hij,
      mem_modHyperplane_of_isIntDefiningEq_of_isUnit F (isIntDefiningEq_mkOfIntEq _ 0) hg,
      sum_typeAIntVec_mul, Int.cast_zero, sub_eq_zero] at hmem
    exact hij (hinj hmem)

/-- Characteristic polynomial `\chi_{\mathrm{Cox}_A(n)}(t) = \prod_{k=0}^{n-1} (t - k)`
of the type `A_{n-1}` Coxeter arrangement. -/
theorem charPolySet_coxeterTypeA (n : ℕ) :
    charPolySet (coxeterTypeA n) =
      ∏ k ∈ Finset.range n, (Polynomial.X - Polynomial.C (k : ℤ)) := by
  refine charPolySet_eq_of_forall_prime_ge (isRationalArrangement_coxeterTypeA n)
    (N₀ := n) fun p _ hnp ↦ ?_
  have heqv : modComplement (ZMod p) (coxeterTypeA n) ≃ (Fin n ↪ ZMod p) :=
    (Equiv.subtypeEquivRight (modComplement_coxeterTypeA_iff n (ZMod p))).trans
      (Equiv.subtypeInjectiveEquivEmbedding (Fin n) (ZMod p))
  rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_embedding_eq, ZMod.card,
    Fintype.card_fin, Nat.descFactorial_eq_prod_range, Nat.cast_prod, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hkp : k ≤ p := (Finset.mem_range.mp hk).le.trans hnp
  simp [Nat.cast_sub hkp]

/-- Rational characteristic polynomial of `coxeterTypeA n` expressed in the binomial basis. -/
theorem charPolyRat_coxeterTypeA (n : ℕ) :
    charPolyRat (coxeterTypeA n) = (n.factorial : ℚ) • choosePoly n := by
  refine poly_eq_of_forall_prime_ge _ _ n fun p _ _ ↦ ?_
  have heval₂ : (∏ k ∈ Finset.range n, (Polynomial.X - Polynomial.C (k : ℤ))).eval₂
      (algebraMap ℤ ℚ) (p : ℚ) = ∏ k ∈ Finset.range n, ((p : ℚ) - (k : ℚ)) := by
    induction Finset.range n using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Polynomial.eval₂_mul, Finset.prod_insert ha, ih]
      simp
  rw [charPolyRat_eval, charPolySet_coxeterTypeA, heval₂,
    Polynomial.eval_smul, smul_eq_mul, choosePoly_eval]
  have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [← mul_assoc, mul_inv_cancel₀ hfac, one_mul]

/-- The Coxeter arrangement `coxeterTypeA n` has `n!` regions. -/
theorem regionCount_coxeterTypeA (n : ℕ) :
    regionCount (coxeterTypeA n) = n.factorial := by
  have h := zaslavsky_region_count (coxeterTypeA n)
  rw [charPolySet_coxeterTypeA, Polynomial.eval_prod] at h
  have hprod : ∀ m : ℕ, ∏ k ∈ Finset.range m, ((-1 : ℤ) - (k : ℤ)) =
      (-1 : ℤ) ^ m * (m.factorial : ℤ) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul, pow_succ]
      push_cast
      ring
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h
  rw [hprod n, ← mul_assoc, ← pow_add, ← two_mul] at h
  have heven : (-1 : ℤ) ^ (2 * n) = 1 := by simp [pow_mul]
  rw [heven, one_mul] at h
  exact_mod_cast h

/-- Every region of the central arrangement `coxeterTypeA n` has level `n`. -/
theorem regionLevelCount_coxeterTypeA (n k : ℕ) :
    regionLevelCount (coxeterTypeA n) k = if k = n then n.factorial else 0 := by
  have h0 : ∀ H ∈ coxeterTypeA n, (0 : EuclideanSpace ℝ (Fin n)) ∈ H := by
    intro H hH
    obtain ⟨i, j, hij, rfl⟩ := mem_coxeterTypeA_iff.mp hH
    simp
  rw [regionLevelCount_of_zero_mem h0 k, finrank_euclideanSpace_fin, regionCount_coxeterTypeA]

/-! ### 4. Level-count expansion of the characteristic polynomial -/

/-- The level-expansion polynomial `\sum_{k=0}^n (-1)^{n-k} r_k(\mathcal{A}) \binom{t}{k}` in
`ℚ[X]` for an arrangement `A` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def typeALevelExpansion {n : ℕ}
    (A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (n + 1),
    ((-1 : ℚ) ^ (n - k) * (regionLevelCount A k : ℚ)) • choosePoly k

lemma typeALevelExpansion_def {n : ℕ}
    (A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))) :
    typeALevelExpansion A =
      ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℚ) ^ (n - k) * (regionLevelCount A k : ℚ)) • choosePoly k := by rfl

private theorem typeALevelExpansion_coxeterTypeA (n : ℕ) :
    typeALevelExpansion (coxeterTypeA n) = (n.factorial : ℚ) • choosePoly n := by
  rw [typeALevelExpansion_def, Finset.sum_eq_single n]
  · simp [regionLevelCount_coxeterTypeA]
  · intro k hk hkn
    simp [regionLevelCount_coxeterTypeA, hkn]
  · intro hn
    exact (hn (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim

/-- Parallel-addition recurrence for `typeALevelExpansion` in `EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem typeALevelExpansion_insert_of_parallel {n : ℕ}
    [DecidableEq (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin (n + 1))))]
    {A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin (n + 1))))}
    {H₀ H₁ : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin (n + 1)))}
    (hH₀ : H₀ ∉ A) (hH₁ : H₁ ∈ A) (hpar : H₀.Parallel H₁)
    (e : ↥H₀ ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n)) :
    typeALevelExpansion (insert H₀ A) =
      typeALevelExpansion A - typeALevelExpansion (restrictAlong (insert H₀ A) H₀ e) := by
  rw [typeALevelExpansion_def, typeALevelExpansion_def, typeALevelExpansion_def]
  conv_lhs => rw [Finset.sum_range_succ]
  conv_rhs => rw [Finset.sum_range_succ]
  have htop := regionLevelCount_insert_top_of_parallel hH₀ ⟨H₁, hH₁, hpar⟩
  rw [finrank_euclideanSpace_fin] at htop
  rw [htop, add_sub_right_comm, add_left_inj, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [parallel_insert_regionLevelCount hH₀ hH₁ hpar e k, Nat.cast_add,
    Nat.succ_sub hkn, pow_succ, ← add_smul]
  congr 1
  ring

/-- For every non-degenerate type `A_{n-1}` deformation `A` in `EuclideanSpace ℝ (Fin n)`, the
characteristic polynomial equals `\sum_{k=0}^n (-1)^{n-k} r_k(\mathcal{A}) \binom{t}{k}`. -/
theorem charPolyRat_eq_of_isNondegTypeADeformation {n : ℕ}
    {A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))}
    (hA : IsNondegTypeADeformation A) :
    charPolyRat A =
      ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℚ) ^ (n - k) * (regionLevelCount A k : ℚ)) • choosePoly k := by
  change charPolyRat A = typeALevelExpansion A
  induction n with
  | zero =>
    have hA0 : A = ∅ := by
      ext H
      simp only [Finset.notMem_empty, iff_false]
      intro hH
      obtain ⟨i, _⟩ := hA.1 H hH
      exact Fin.elim0 i
    subst hA0
    rw [charPolyRat_empty, pow_zero, typeALevelExpansion_def, Finset.sum_range_one,
      regionLevelCount_empty, finrank_euclideanSpace_fin]
    simp
  | succ m ih =>
    classical
    let C₀ := coxeterTypeA (m + 1)
    have hup : ∀ {B : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin (m + 1))))}
        {H₀ H₁ : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin (m + 1)))}
        {k l : Fin (m + 1)} (hkl : k ≠ l) (a : ℝ),
        IsNondegTypeADeformation (insert H₀ B) →
        H₀ = typeAHyperplane (m + 1) k l hkl a →
        H₀ ∉ B → H₁ ∈ B → H₀.Parallel H₁ →
        charPolyRat B = typeALevelExpansion B →
        charPolyRat (insert H₀ B) = typeALevelExpansion (insert H₀ B) := by
      intro B H₀ H₁ k l hkl a hnondeg hH₀_eq hH₀ hH₁ hpar hB
      subst hH₀_eq
      let e := omitCoordEquiv k l hkl a
      have hres := ih (isNondegTypeADeformation_restrictAlong_typeA hnondeg hkl a)
      have hdel := charPolyRat_eq_sub_restrictAlong (Finset.mem_insert_self _ B) e
      rw [Finset.erase_insert hH₀] at hdel
      rw [hdel, typeALevelExpansion_insert_of_parallel hH₀ hH₁ hpar e, hB, hres]
    have hdown : ∀ {B : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin (m + 1))))}
        {H₀ H₁ : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin (m + 1)))}
        {k l : Fin (m + 1)} (hkl : k ≠ l) (a : ℝ),
        IsNondegTypeADeformation (insert H₀ B) →
        H₀ = typeAHyperplane (m + 1) k l hkl a →
        H₀ ∉ B → H₁ ∈ B → H₀.Parallel H₁ →
        charPolyRat (insert H₀ B) = typeALevelExpansion (insert H₀ B) →
        charPolyRat B = typeALevelExpansion B := by
      intro B H₀ H₁ k l hkl a hnondeg hH₀_eq hH₀ hH₁ hpar hins
      subst hH₀_eq
      let e := omitCoordEquiv k l hkl a
      have hres := ih (isNondegTypeADeformation_restrictAlong_typeA hnondeg hkl a)
      have hdel := charPolyRat_eq_sub_restrictAlong (Finset.mem_insert_self _ B) e
      rw [Finset.erase_insert hH₀] at hdel
      have hexp := typeALevelExpansion_insert_of_parallel hH₀ hH₁ hpar e
      rw [hdel, hexp, hres] at hins
      exact sub_left_inj.mp hins
    have hC₀_nondeg : IsNondegTypeADeformation C₀ := isNondegTypeADeformation_coxeterTypeA (m + 1)
    have hunion : ∀ S : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin (m + 1)))),
        IsTypeADeformation S → charPolyRat (C₀ ∪ S) = typeALevelExpansion (C₀ ∪ S) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _
        rw [Finset.union_empty]
        exact (charPolyRat_coxeterTypeA (m + 1)).trans
          (typeALevelExpansion_coxeterTypeA (m + 1)).symm
      | @insert H₀ S' hH₀ ihS =>
        intro hS
        have hS' : IsTypeADeformation S' := fun H hH ↦ hS H (Finset.mem_insert_of_mem hH)
        have hprev := ihS hS'
        by_cases hmem : H₀ ∈ C₀ ∪ S'
        · have hun : C₀ ∪ insert H₀ S' = C₀ ∪ S' := by
            ext H
            simp only [Finset.mem_union, Finset.mem_insert]
            constructor
            · rintro (h | rfl | h)
              · exact Or.inl h
              · exact Finset.mem_union.mp hmem
              · exact Or.inr h
            · rintro (h | h)
              · exact Or.inl h
              · exact Or.inr (Or.inr h)
          rwa [hun]
        · obtain ⟨k, l, hkl, a, hH₀_eq⟩ := hS H₀ (Finset.mem_insert_self H₀ S')
          have hun : C₀ ∪ insert H₀ S' = insert H₀ (C₀ ∪ S') := by
            ext H; simp only [Finset.mem_union, Finset.mem_insert]; tauto
          rw [hun]
          have hH₁ : typeAHyperplane (m + 1) k l hkl 0 ∈ C₀ ∪ S' :=
            Finset.mem_union_left _ (mem_coxeterTypeA_iff.mpr ⟨k, l, hkl, rfl⟩)
          have hpar : H₀.Parallel (typeAHyperplane (m + 1) k l hkl 0) := by
            rw [hH₀_eq]
            exact typeAHyperplane_parallel hkl a 0
          have hnondeg : IsNondegTypeADeformation (insert H₀ (C₀ ∪ S')) := by
            refine ⟨fun H hH ↦ ?_, fun i j hij ↦ ?_⟩
            · rcases Finset.mem_insert.mp hH with rfl | hH'
              · exact ⟨k, l, hkl, a, hH₀_eq⟩
              · rcases Finset.mem_union.mp hH' with hC | hS''
                · exact hC₀_nondeg.1 H hC
                · exact hS' H hS''
            · obtain ⟨b, hb⟩ := hC₀_nondeg.2 i j hij
              exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_union_left _ hb)⟩
          exact hup hkl a hnondeg hH₀_eq hmem hH₁ hpar hprev
    have hstep_down : ∀ (d : ℕ)
        (E : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin (m + 1))))),
        (C₀ \ A).card - E.card = d → E ⊆ C₀ \ A →
        charPolyRat (A ∪ E) = typeALevelExpansion (A ∪ E) := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ihDiff =>
        intro E hd hE
        rcases ((C₀ \ A) \ E).eq_empty_or_nonempty with hemp | ⟨H₀, hH₀_diff⟩
        · have hEqE : E = C₀ \ A :=
            Finset.Subset.antisymm hE (Finset.sdiff_eq_empty_iff_subset.mp hemp)
          have hun0 : A ∪ E = C₀ ∪ A := by
            rw [hEqE]
            ext H
            simp only [Finset.mem_union, Finset.mem_sdiff]
            tauto
          rw [hun0]
          exact hunion A hA.1
        · rw [Finset.mem_sdiff] at hH₀_diff
          obtain ⟨hH₀_sdiff, hH₀_notE⟩ := hH₀_diff
          have hH₀_mem := Finset.mem_sdiff.mp hH₀_sdiff
          obtain ⟨k, l, hkl, hH₀_eq⟩ := mem_coxeterTypeA_iff.mp hH₀_mem.1
          let E' := insert H₀ E
          have hE'sub : E' ⊆ C₀ \ A := Finset.insert_subset hH₀_sdiff hE
          have hE'Card : E'.card = E.card + 1 := Finset.card_insert_of_notMem hH₀_notE
          have hE'le : E'.card ≤ (C₀ \ A).card := Finset.card_le_card hE'sub
          have hlt : (C₀ \ A).card - E'.card < d := by omega
          have hprev := ihDiff ((C₀ \ A).card - E'.card) hlt E' rfl hE'sub
          have hun : A ∪ E' = insert H₀ (A ∪ E) := Finset.union_insert H₀ A E
          have hH₀_notMem : H₀ ∉ A ∪ E := by
            rw [Finset.mem_union]
            push Not
            exact ⟨hH₀_mem.2, hH₀_notE⟩
          obtain ⟨a, ha⟩ := hA.2 k l hkl
          have hH₁ : typeAHyperplane (m + 1) k l hkl a ∈ A ∪ E := Finset.mem_union_left _ ha
          have hpar : H₀.Parallel (typeAHyperplane (m + 1) k l hkl a) := by
            rw [hH₀_eq]
            exact typeAHyperplane_parallel hkl 0 a
          have hnondeg : IsNondegTypeADeformation (insert H₀ (A ∪ E)) := by
            refine ⟨fun H hH ↦ ?_, fun i j hij ↦ ?_⟩
            · rcases Finset.mem_insert.mp hH with rfl | hH'
              · exact ⟨k, l, hkl, 0, hH₀_eq⟩
              · rcases Finset.mem_union.mp hH' with hHA | hHE
                · exact hA.1 H hHA
                · exact hC₀_nondeg.1 H (Finset.mem_sdiff.mp (hE hHE)).1
            · obtain ⟨b, hb⟩ := hA.2 i j hij
              exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_union_left _ hb)⟩
          rw [hun] at hprev
          exact hdown hkl 0 hnondeg hH₀_eq hH₀_notMem hH₁ hpar hprev
    have h0 := hstep_down (C₀ \ A).card ∅ (by rw [Finset.card_empty, Nat.sub_zero])
      (Finset.empty_subset _)
    rwa [Finset.union_empty] at h0

/-! ### 5. Zaslavsky consistency and three-dimensional witness -/

/-- Evaluating the level-expansion polynomial at `-1` recovers `(-1)^n r(\mathcal{A})` in
accordance with Zaslavsky's theorem. -/
theorem zaslavsky_consistency_typeA {n : ℕ}
    (A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))) :
    (typeALevelExpansion A).eval (-1 : ℚ) = (-1 : ℚ) ^ n * (regionCount A : ℚ) := by
  rw [typeALevelExpansion_def]
  have heval_sum :
      (∑ k ∈ Finset.range (n + 1),
        ((-1 : ℚ) ^ (n - k) * (regionLevelCount A k : ℚ)) • choosePoly k).eval (-1 : ℚ) =
      ∑ k ∈ Finset.range (n + 1),
        (((-1 : ℚ) ^ (n - k) * (regionLevelCount A k : ℚ)) • choosePoly k).eval (-1 : ℚ) := by
    induction Finset.range (n + 1) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [heval_sum]
  simp only [Polynomial.eval_smul, smul_eq_mul, choosePoly_eval_neg_one]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (-1 : ℚ) ^ (n - k) * (regionLevelCount A k : ℚ) * (-1 : ℚ) ^ k =
        (-1 : ℚ) ^ n * (regionLevelCount A k : ℚ) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    calc (-1 : ℚ) ^ (n - k) * (regionLevelCount A k : ℚ) * (-1 : ℚ) ^ k
        = ((-1 : ℚ) ^ (n - k) * (-1 : ℚ) ^ k) * (regionLevelCount A k : ℚ) := by ring
      _ = (-1 : ℚ) ^ (n - k + k) * (regionLevelCount A k : ℚ) := by rw [← pow_add]
      _ = (-1 : ℚ) ^ n * (regionLevelCount A k : ℚ) := by rw [Nat.sub_add_cancel hkn]
  have hsum := sum_regionLevelCount A
  rw [finrank_euclideanSpace_fin] at hsum
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Nat.cast_sum, hsum]

/-- The five hyperplanes `x₀ - x₁ = 0`, `x₀ - x₁ = 1`, `x₁ - x₂ = 0`, `x₀ - x₂ = 1`, and
`x₀ - x₂ = 0` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def exampleTypeAThreeLine (k : Fin 5) :
    AffineHyperplane ℝ (EuclideanSpace ℝ (Fin 3)) :=
  match k with
  | 0 => typeAHyperplane 3 0 1 (by decide) 0
  | 1 => typeAHyperplane 3 0 1 (by decide) 1
  | 2 => typeAHyperplane 3 1 2 (by decide) 0
  | 3 => typeAHyperplane 3 0 2 (by decide) 1
  | 4 => typeAHyperplane 3 0 2 (by decide) 0

/-- The five-hyperplane non-degenerate type `A₂` deformation in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def exampleTypeAThreeArr :
    Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin 3))) := by
  classical
  exact Finset.univ.image exampleTypeAThreeLine

/-- `exampleTypeAThreeArr` is a non-degenerate type `A₂` deformation in `ℝ³`. -/
theorem isNondegTypeADeformation_exampleTypeAThreeArr :
    IsNondegTypeADeformation exampleTypeAThreeArr := by
  classical
  refine ⟨fun H hH ↦ ?_, fun i j hij ↦ ?_⟩
  · rcases Finset.mem_image.mp hH with ⟨k, -, rfl⟩
    fin_cases k
    · exact ⟨0, 1, by decide, 0, rfl⟩
    · exact ⟨0, 1, by decide, 1, rfl⟩
    · exact ⟨1, 2, by decide, 0, rfl⟩
    · exact ⟨0, 2, by decide, 1, rfl⟩
    · exact ⟨0, 2, by decide, 0, rfl⟩
  · have hmem : ∀ k : Fin 5, exampleTypeAThreeLine k ∈ exampleTypeAThreeArr := fun k ↦
      Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
    fin_cases i <;> fin_cases j <;> dsimp only
    · exact (hij rfl).elim
    · exact ⟨0, hmem 0⟩
    · exact ⟨0, hmem 4⟩
    · refine ⟨0, ?_⟩
      have hsw := typeAHyperplane_swap (by decide : (0 : Fin 3) ≠ 1) 0
      rw [neg_zero] at hsw
      exact hsw ▸ hmem 0
    · exact (hij rfl).elim
    · exact ⟨0, hmem 2⟩
    · refine ⟨0, ?_⟩
      have hsw := typeAHyperplane_swap (by decide : (0 : Fin 3) ≠ 2) 0
      rw [neg_zero] at hsw
      exact hsw ▸ hmem 4
    · refine ⟨0, ?_⟩
      have hsw := typeAHyperplane_swap (by decide : (1 : Fin 3) ≠ 2) 0
      rw [neg_zero] at hsw
      exact hsw ▸ hmem 2
    · exact (hij rfl).elim

private lemma exampleTypeAThreeLine_eq_mkOfIntEq (k : Fin 5) :
    ∃ (a : Fin 3 → ℤ) (ha : a ≠ 0) (b : ℤ),
      exampleTypeAThreeLine k = mkOfIntEq ha b := by
  fin_cases k <;> dsimp only [exampleTypeAThreeLine]
  · exact ⟨typeAIntVec 3 0 1, typeAIntVec_ne_zero (by decide), 0,
      by simpa using typeAHyperplane_int_eq_mkOfIntEq (by decide : (0 : Fin 3) ≠ 1) 0⟩
  · exact ⟨typeAIntVec 3 0 1, typeAIntVec_ne_zero (by decide), 1,
      by simpa using typeAHyperplane_int_eq_mkOfIntEq (by decide : (0 : Fin 3) ≠ 1) 1⟩
  · exact ⟨typeAIntVec 3 1 2, typeAIntVec_ne_zero (by decide), 0,
      by simpa using typeAHyperplane_int_eq_mkOfIntEq (by decide : (1 : Fin 3) ≠ 2) 0⟩
  · exact ⟨typeAIntVec 3 0 2, typeAIntVec_ne_zero (by decide), 1,
      by simpa using typeAHyperplane_int_eq_mkOfIntEq (by decide : (0 : Fin 3) ≠ 2) 1⟩
  · exact ⟨typeAIntVec 3 0 2, typeAIntVec_ne_zero (by decide), 0,
      by simpa using typeAHyperplane_int_eq_mkOfIntEq (by decide : (0 : Fin 3) ≠ 2) 0⟩

private lemma isRationalArrangement_exampleTypeAThreeArr :
    IsRationalArrangement exampleTypeAThreeArr := by
  classical
  rw [isRationalArrangement_iff]
  intro H hH
  rcases Finset.mem_image.mp hH with ⟨k, -, rfl⟩
  obtain ⟨a, ha, b, hEq⟩ := exampleTypeAThreeLine_eq_mkOfIntEq k
  rw [hEq]
  exact isRationalHyperplane_mkOfIntEq ha b

private lemma modHyperplane_typeAHyperplane_int (F : Type*) [Field F] {n : ℕ}
    {i j : Fin n} (hij : i ≠ j) (b : ℤ) (y : Fin n → F) :
    y ∈ modHyperplane F (typeAHyperplane n i j hij (b : ℝ)) ↔ y i - y j = (b : F) := by
  have hg : IsUnit ((intEqGcd (typeAIntVec n i j) b : ℕ) : F) := by
    rw [intEqGcd_typeAIntVec hij b]; simp
  rw [typeAHyperplane_int_eq_mkOfIntEq hij b,
    mem_modHyperplane_of_isIntDefiningEq_of_isUnit F (isIntDefiningEq_mkOfIntEq _ b) hg,
    sum_typeAIntVec_mul]

private lemma modHyperplane_exampleTypeAThreeLine (F : Type*) [Field F] (k : Fin 5)
    (y : Fin 3 → F) :
    y ∈ modHyperplane F (exampleTypeAThreeLine k) ↔
      match k with
      | 0 => y 0 - y 1 = 0
      | 1 => y 0 - y 1 = 1
      | 2 => y 1 - y 2 = 0
      | 3 => y 0 - y 2 = 1
      | 4 => y 0 - y 2 = 0 := by
  fin_cases k <;> dsimp only [exampleTypeAThreeLine]
  · simpa using modHyperplane_typeAHyperplane_int F (by decide : (0 : Fin 3) ≠ 1) 0 y
  · simpa using modHyperplane_typeAHyperplane_int F (by decide : (0 : Fin 3) ≠ 1) 1 y
  · simpa using modHyperplane_typeAHyperplane_int F (by decide : (1 : Fin 3) ≠ 2) 0 y
  · simpa using modHyperplane_typeAHyperplane_int F (by decide : (0 : Fin 3) ≠ 2) 1 y
  · simpa using modHyperplane_typeAHyperplane_int F (by decide : (0 : Fin 3) ≠ 2) 0 y

private lemma modComplement_exampleTypeAThreeArr_iff
    (F : Type*) [Field F] (x : Fin 3 → F) :
    x ∈ modComplement F exampleTypeAThreeArr ↔
      x 0 ≠ x 1 ∧ x 0 ≠ x 1 + 1 ∧ x 2 ≠ x 1 ∧ x 2 ≠ x 0 - 1 ∧ x 2 ≠ x 0 := by
  classical
  rw [mem_modComplement_iff]
  simp only [exampleTypeAThreeArr, Finset.mem_image, Finset.mem_univ, true_and,
    forall_exists_index]
  constructor
  · intro h
    have hm0 := (modHyperplane_exampleTypeAThreeLine F 0 x).not.mp (h _ 0 rfl)
    have hm1 := (modHyperplane_exampleTypeAThreeLine F 1 x).not.mp (h _ 1 rfl)
    have hm2 := (modHyperplane_exampleTypeAThreeLine F 2 x).not.mp (h _ 2 rfl)
    have hm3 := (modHyperplane_exampleTypeAThreeLine F 3 x).not.mp (h _ 3 rfl)
    have hm4 := (modHyperplane_exampleTypeAThreeLine F 4 x).not.mp (h _ 4 rfl)
    dsimp only at hm0 hm1 hm2 hm3 hm4
    refine ⟨fun heq ↦ hm0 (by linear_combination heq),
      fun heq ↦ hm1 (by linear_combination heq),
      fun heq ↦ hm2 (by linear_combination -heq),
      fun heq ↦ hm3 (by linear_combination -heq),
      fun heq ↦ hm4 (by linear_combination -heq)⟩
  · rintro ⟨hx01, hx01p, hx21, hx20m, hx20⟩ H k rfl
    rw [modHyperplane_exampleTypeAThreeLine]
    fin_cases k <;> dsimp only
    · exact fun h ↦ hx01 (by linear_combination h)
    · exact fun h ↦ hx01p (by linear_combination h)
    · exact fun h ↦ hx21 (by linear_combination -h)
    · exact fun h ↦ hx20m (by linear_combination -h)
    · exact fun h ↦ hx20 (by linear_combination -h)

private lemma card_modComplement_exampleTypeAThreeArr
    (F : Type) [Field F] [Fintype F] (hcard : 3 ≤ Fintype.card F) :
    Nat.card (modComplement F exampleTypeAThreeArr) =
      Fintype.card F * (Fintype.card F - 2) * (Fintype.card F - 3) := by
  classical
  have h10 : (1 : F) ≠ 0 := one_ne_zero
  rw [natCard_modComplement_eq_card_filter]
  let S : Finset (Fin 3 → F) :=
    Finset.univ.biUnion fun y₁ : F ↦
      ((Finset.univ.erase y₁).erase (y₁ + 1)).biUnion fun y₀ : F ↦
        (((Finset.univ.erase y₁).erase y₀).erase (y₀ - 1)).image fun y₂ : F ↦ ![y₀, y₁, y₂]
  have hfilter :
      (Finset.univ.filter fun x : Fin 3 → F ↦ x ∈ modComplement F exampleTypeAThreeArr) = S := by
    ext x
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
      modComplement_exampleTypeAThreeArr_iff, Finset.mem_biUnion, Finset.mem_erase,
      Finset.mem_image]
    refine ⟨fun ⟨hx01, hx01p, hx21, hx20m, hx20⟩ ↦
      ⟨x 1, x 0, ⟨hx01p, hx01⟩, x 2, ⟨hx20m, hx20, hx21⟩, ?_⟩, ?_⟩
    · ext i; fin_cases i <;> rfl
    · rintro ⟨y₁, y₀, ⟨hy01p, hy01⟩, y₂, ⟨hy20m, hy20, hy21⟩, rfl⟩
      exact ⟨hy01, hy01p, hy21, hy20m, hy20⟩
  rw [hfilter, Finset.card_biUnion]
  · have hmid : ∀ y₁ ∈ (Finset.univ : Finset F),
        (((Finset.univ.erase y₁).erase (y₁ + 1)).biUnion fun y₀ : F ↦
          (((Finset.univ.erase y₁).erase y₀).erase (y₀ - 1)).image
            fun y₂ : F ↦ ![y₀, y₁, y₂]).card =
          (Fintype.card F - 2) * (Fintype.card F - 3) := by
      intro y₁ _
      rw [Finset.card_biUnion]
      · have hinner : ∀ y₀ ∈ (Finset.univ.erase y₁).erase (y₁ + 1),
            ((((Finset.univ.erase y₁).erase y₀).erase (y₀ - 1)).image
              fun y₂ : F ↦ ![y₀, y₁, y₂]).card = Fintype.card F - 3 := by
          intro y₀ hy₀
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hy₀
          rw [Finset.card_image_of_injective _ (fun a b h ↦ congrFun h 2),
            Finset.card_erase_of_mem, Finset.card_erase_of_mem,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
          · omega
          · exact Finset.mem_erase.mpr ⟨hy₀.2, Finset.mem_univ _⟩
          · refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
            · intro h; exact h10 (by linear_combination -h)
            · intro h; exact hy₀.1 (by linear_combination h)
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul,
          Finset.card_erase_of_mem, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        · have hsub : Fintype.card F - 1 - 1 = Fintype.card F - 2 := by omega
          rw [hsub]
        · exact Finset.mem_erase.mpr ⟨by intro h; exact h10 (by linear_combination h),
            Finset.mem_univ _⟩
      · intro a _ b _ hab
        refine Finset.disjoint_left.mpr fun z hza hzb ↦ ?_
        rcases Finset.mem_image.mp hza with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hzb with ⟨_, _, hEq⟩
        exact hab (congrFun hEq 0).symm
    rw [Finset.sum_congr rfl hmid, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_assoc]
  · intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun z hza hzb ↦ ?_
    rcases Finset.mem_biUnion.mp hza with ⟨_, _, hza'⟩
    rcases Finset.mem_biUnion.mp hzb with ⟨_, _, hzb'⟩
    rcases Finset.mem_image.mp hza' with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hzb' with ⟨_, _, hEq⟩
    exact hab (congrFun hEq 1).symm

/-- Characteristic polynomial `\chi_{\mathcal{A}}(t) = t^3 - 5t^2 + 6t` of the three-dimensional
five-hyperplane arrangement `exampleTypeAThreeArr`. -/
theorem charPolySet_exampleTypeAThreeArr :
    charPolySet exampleTypeAThreeArr =
      Polynomial.X ^ 3 - 5 * Polynomial.X ^ 2 + 6 * Polynomial.X := by
  refine charPolySet_eq_of_forall_prime_ge isRationalArrangement_exampleTypeAThreeArr
    (N₀ := 3) fun p [Fact p.Prime] h3 ↦ ?_
  have hcard : 3 ≤ Fintype.card (ZMod p) := by simpa [ZMod.card] using h3
  rw [card_modComplement_exampleTypeAThreeArr (ZMod p) hcard, ZMod.card]
  have h2 : 2 ≤ p := by omega
  zify [h2, h3]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_ofNat]
  ring

/-- The three-dimensional arrangement `exampleTypeAThreeArr` divides `ℝ³` into `12` regions. -/
theorem regionCount_exampleTypeAThreeArr :
    regionCount exampleTypeAThreeArr = 12 := by
  have h := zaslavsky_region_count exampleTypeAThreeArr
  rw [charPolySet_exampleTypeAThreeArr] at h
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_ofNat] at h
  omega

/-- Region level counts of Example 1.3: `r_3 = 6`, `r_2 = 4`, `r_1 = 2`, `r_0 = 0`, and
`r_k = 0` for `k ≥ 4`. -/
theorem regionLevelCount_exampleTypeAThreeArr (k : ℕ) :
    regionLevelCount exampleTypeAThreeArr k =
      if k = 3 then 6 else if k = 2 then 4 else if k = 1 then 2 else 0 := by
  have hexp := charPolyRat_eq_of_isNondegTypeADeformation
    isNondegTypeADeformation_exampleTypeAThreeArr
  have hchar : charPolyRat exampleTypeAThreeArr =
      Polynomial.X ^ 3 - 5 * Polynomial.X ^ 2 + 6 * Polynomial.X := by
    rw [charPolyRat_def, charPolySet_exampleTypeAThreeArr]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_ofNat]
  have heq : (Polynomial.X ^ 3 - 5 * Polynomial.X ^ 2 + 6 * Polynomial.X : Polynomial ℚ) =
      ∑ j ∈ Finset.range 4,
        ((-1 : ℚ) ^ (3 - j) * (regionLevelCount exampleTypeAThreeArr j : ℚ)) • choosePoly j :=
    hchar.symm.trans hexp
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at heq
  have hev : ∀ n : ℕ, ((n : ℚ) ^ 3 - 5 * (n : ℚ) ^ 2 + 6 * (n : ℚ)) =
      -(regionLevelCount exampleTypeAThreeArr 0 : ℚ) +
        (regionLevelCount exampleTypeAThreeArr 1 : ℚ) * (n : ℚ) -
        (regionLevelCount exampleTypeAThreeArr 2 : ℚ) * (Nat.choose n 2 : ℚ) +
        (regionLevelCount exampleTypeAThreeArr 3 : ℚ) * (Nat.choose n 3 : ℚ) := by
    intro n
    have ev := congrArg (Polynomial.eval (n : ℚ)) heq
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_smul, smul_eq_mul,
      choosePoly_eval_nat] at ev
    norm_num at ev
    linarith
  have ev0 := hev 0
  have ev1 := hev 1
  have ev2 := hev 2
  have ev3 := hev 3
  norm_num [Nat.choose] at ev0 ev1 ev2 ev3
  have hr0 : regionLevelCount exampleTypeAThreeArr 0 = 0 := ev0
  rw [hr0, Nat.cast_zero] at ev1 ev2 ev3
  have hr1q : (regionLevelCount exampleTypeAThreeArr 1 : ℚ) = 2 := by linarith
  have hr2q : (regionLevelCount exampleTypeAThreeArr 2 : ℚ) = 4 := by linarith
  have hr3q : (regionLevelCount exampleTypeAThreeArr 3 : ℚ) = 6 := by linarith
  have hr1 : regionLevelCount exampleTypeAThreeArr 1 = 2 := by exact_mod_cast hr1q
  have hr2 : regionLevelCount exampleTypeAThreeArr 2 = 4 := by exact_mod_cast hr2q
  have hr3 : regionLevelCount exampleTypeAThreeArr 3 = 6 := by exact_mod_cast hr3q
  rcases eq_or_ne k 3 with rfl | hk3
  · simpa using hr3
  · rcases eq_or_ne k 2 with rfl | hk2
    · simpa [hk3] using hr2
    · rcases eq_or_ne k 1 with rfl | hk1
      · simpa [hk3, hk2] using hr1
      · rcases eq_or_ne k 0 with rfl | hk0
        · simpa [hk3, hk2, hk1] using hr0
        · have hgt : 3 < k := by omega
          have hzero : regionLevelCount exampleTypeAThreeArr k = 0 :=
            regionLevelCount_eq_zero_of_gt exampleTypeAThreeArr
              (by rw [finrank_euclideanSpace_fin]; exact hgt)
          simp [hk3, hk2, hk1, hzero]

/-- Binomial characteristic polynomial `\chi_{\mathcal{A}}(t) = 6\binom{t}{3} - 4\binom{t}{2} +
2\binom{t}{1}` of Example 1.3. -/
theorem charPolyRat_exampleTypeAThreeArr :
    charPolyRat exampleTypeAThreeArr =
      (6 : ℚ) • choosePoly 3 - (4 : ℚ) • choosePoly 2 + (2 : ℚ) • choosePoly 1 := by
  rw [charPolyRat_eq_of_isNondegTypeADeformation isNondegTypeADeformation_exampleTypeAThreeArr]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    regionLevelCount_exampleTypeAThreeArr]
  norm_num [smul_sub, sub_smul]
  abel

end Papers.arxiv_2411_03756
