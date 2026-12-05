module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Chapovskyi, O. Kozachok, A. Petravchuk,
   "Decomposition of matrices from $SL_ 2(K[x, y])$", arXiv:2412.03688 (v1),
   https://arxiv.org/abs/2412.03688. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (CC BY 4.0 Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.UnimodularRow.TransvectionOrbit
public import Mathlib.Algebra.MvPolynomial.CommRing

import PaperLib.RingTheory.UnimodularRow.RowCompletion
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Elementary `SL(2, R)` Generators, Length-Two Unimodular Rows, and Affine Automorphisms

This module formalizes the foundational `SL(2, R)` elementary matrix subgroup, length-two
unimodular row bridges, Bézout row completions, Lemma 1, and bivariate affine automorphisms from
Sections 1 and 2 of Chapovskyi, Kozachok, and Petravchuk, *Decomposition of matrices from
`SL_2(K[x, y])`* (`arXiv:2412.03688v1`).

## Main declarations

* `Papers.«arxiv-2412.03688».IsSl2Elementary`,
  `Papers.«arxiv-2412.03688».sl2ElementarySubgroup`,
  `Papers.«arxiv-2412.03688».mem_sl2ElementarySubgroup_iff_exists_list`,
  `Papers.«arxiv-2412.03688».toGL_mem_elementarySubgroup_iff`: elementary generators and subgroup
  of `SL(2, R)` and compatibility with `TauCeti.elementarySubgroup (Fin 2) R`.
* `Papers.«arxiv-2412.03688».sl2Weyl`, `Papers.«arxiv-2412.03688».sl2DiagUnit`,
  `Papers.«arxiv-2412.03688».ofBezoutRow`,
  `Papers.«arxiv-2412.03688».exists_eq_transvection_mul_of_row_zero_eq`: Weyl and unit-diagonal
  elements in `sl2ElementarySubgroup R`, Bézout completions, and same-top-row factorizations.
* `Papers.«arxiv-2412.03688».isUnimodular_pair_iff`,
  `Papers.«arxiv-2412.03688».isUnimodular_bezout_rows`,
  `Papers.«arxiv-2412.03688».isUnimodular_map_ringHom_pair`: length-two unimodular row Bézout
  characterizations and ring-homomorphism invariance.
* `Papers.«arxiv-2412.03688».elementaryRowEquiv_fin_two_iff_exists_sl2`,
  `Papers.«arxiv-2412.03688».elementaryRowEquiv_fin_two_iff_exists_list`: elementary
  row-equivalence characterizations on `Fin 2 → R`.
* `Papers.«arxiv-2412.03688».IsBivariateAffineAut`,
  `Papers.«arxiv-2412.03688».bivariateAffineAut`: bivariate affine `K`-algebra automorphisms of
  `MvPolynomial (Fin 2) K`.

## Source correspondence

* Section 1 (`main.tex`, lines 91–94):
  `IsSl2Elementary`, `sl2ElementarySubgroup`, `mem_sl2ElementarySubgroup_iff_exists_list`,
  `toGL_mem_elementarySubgroup_iff`, `sl2Weyl`, `sl2DiagUnit`, `ofBezoutRow`,
  `exists_eq_transvection_mul_of_row_zero_eq`, `isUnimodular_pair_iff`,
  `elementaryRowEquiv_fin_two_iff_exists_sl2`, `elementaryRowEquiv_fin_two_iff_exists_list`.
* Lemma 1 (`\label{lem1}`, lines 104–111):
  `isUnimodular_bezout_rows`, `isUnimodular_map_ringHom_pair`.
* Section 2 affine automorphisms (`\label{lem4}`, lines 148–150):
  `IsBivariateAffineAut`, `bivariateAffineAut`.
-/

public section

namespace Papers.arxiv_2412_03688

open Matrix Matrix.SpecialLinearGroup MvPolynomial

/-! ## Section 1: Elementary matrices in `SL(2, R)` -/

section Sl2Elementary

variable {R S : Type*} [CommRing R] [CommRing S]

/-- A matrix `B ∈ SL(2, R)` is **elementary** if it is an upper transvection `[[1, h], [0, 1]]` or
a lower transvection `[[1, 0], [h, 1]]` for some `h : R`. -/
def IsSl2Elementary (B : SpecialLinearGroup (Fin 2) R) : Prop :=
  (∃ h : R, B = transvection (zero_ne_one : (0 : Fin 2) ≠ 1) h) ∨
    ∃ h : R, B = transvection (one_ne_zero : (1 : Fin 2) ≠ 0) h

/-- Definitional unfolding of `IsSl2Elementary`. -/
theorem isSl2Elementary_def (B : SpecialLinearGroup (Fin 2) R) :
    IsSl2Elementary B =
      ((∃ h : R, B = transvection (zero_ne_one : (0 : Fin 2) ≠ 1) h) ∨
        ∃ h : R, B = transvection (one_ne_zero : (1 : Fin 2) ≠ 0) h) := by rfl

@[simp, grind =]
theorem isSl2Elementary_iff {B : SpecialLinearGroup (Fin 2) R} :
    IsSl2Elementary B ↔
      (∃ h : R, B = transvection (zero_ne_one : (0 : Fin 2) ≠ 1) h) ∨
        ∃ h : R, B = transvection (one_ne_zero : (1 : Fin 2) ≠ 0) h := by rfl

/-- Every upper transvection `1 + h E_{0, 1}` in `SL(2, R)` is elementary. -/
theorem isSl2Elementary_transvection_zero_one (h : R) :
    IsSl2Elementary (transvection (zero_ne_one : (0 : Fin 2) ≠ 1) h) := by
  rw [isSl2Elementary_iff]; exact Or.inl ⟨h, rfl⟩

/-- Every lower transvection `1 + h E_{1, 0}` in `SL(2, R)` is elementary. -/
theorem isSl2Elementary_transvection_one_zero (h : R) :
    IsSl2Elementary (transvection (one_ne_zero : (1 : Fin 2) ≠ 0) h) := by
  rw [isSl2Elementary_iff]; exact Or.inr ⟨h, rfl⟩

/-- Every off-diagonal transvection `transvection hij h` in `SL(2, R)` is elementary. -/
theorem isSl2Elementary_transvection {i j : Fin 2} (hij : i ≠ j) (h : R) :
    IsSl2Elementary (transvection hij h) := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact isSl2Elementary_transvection_zero_one h
  · exact isSl2Elementary_transvection_one_zero h
  · exact absurd rfl hij

/-- The identity matrix `1 ∈ SL(2, R)` is elementary (with parameter `h = 0`). -/
theorem isSl2Elementary_one : IsSl2Elementary (1 : SpecialLinearGroup (Fin 2) R) := by
  rw [← transvection_coeff_zero (zero_ne_one : (0 : Fin 2) ≠ 1)]
  exact isSl2Elementary_transvection_zero_one 0

/-- The inverse of an elementary matrix in `SL(2, R)` is elementary. -/
theorem IsSl2Elementary.inv {B : SpecialLinearGroup (Fin 2) R} (hB : IsSl2Elementary B) :
    IsSl2Elementary B⁻¹ := by
  rw [isSl2Elementary_iff] at hB
  rcases hB with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rw [transvection_inv]
  · exact isSl2Elementary_transvection_zero_one (-h)
  · exact isSl2Elementary_transvection_one_zero (-h)

/-- Entrywise application of `f : R →+* S` maps elementary matrices to elementary matrices. -/
theorem IsSl2Elementary.map (f : R →+* S) {B : SpecialLinearGroup (Fin 2) R}
    (hB : IsSl2Elementary B) : IsSl2Elementary (SpecialLinearGroup.map f B) := by
  rw [isSl2Elementary_iff] at hB
  rcases hB with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rw [map_transvection]
  · exact isSl2Elementary_transvection_zero_one (f h)
  · exact isSl2Elementary_transvection_one_zero (f h)

variable (R) in
/-- The **elementary subgroup** of `SL(2, R)`, generated by all upper and lower transvections. -/
def sl2ElementarySubgroup : Subgroup (SpecialLinearGroup (Fin 2) R) :=
  Subgroup.closure {B | IsSl2Elementary B}

variable (R) in
/-- Definitional unfolding of `sl2ElementarySubgroup`. -/
theorem sl2ElementarySubgroup_def :
    sl2ElementarySubgroup R = Subgroup.closure {B | IsSl2Elementary B} := by rfl

/-- Every elementary matrix in `SL(2, R)` belongs to `sl2ElementarySubgroup R`. -/
theorem IsSl2Elementary.mem_sl2ElementarySubgroup {B : SpecialLinearGroup (Fin 2) R}
    (hB : IsSl2Elementary B) : B ∈ sl2ElementarySubgroup R :=
  Subgroup.subset_closure hB

/-- Every transvection `transvection hij h` in `SL(2, R)` belongs to `sl2ElementarySubgroup R`. -/
theorem transvection_mem_sl2ElementarySubgroup {i j : Fin 2} (hij : i ≠ j) (h : R) :
    transvection hij h ∈ sl2ElementarySubgroup R :=
  (isSl2Elementary_transvection hij h).mem_sl2ElementarySubgroup

/-- `sl2ElementarySubgroup R` is contained in `H` iff `H` contains every elementary matrix. -/
theorem sl2ElementarySubgroup_le_iff {H : Subgroup (SpecialLinearGroup (Fin 2) R)} :
    sl2ElementarySubgroup R ≤ H ↔ ∀ B, IsSl2Elementary B → B ∈ H := by
  rw [sl2ElementarySubgroup_def, Subgroup.closure_le]; rfl

/-- Base change along `f : R →+* S` maps `sl2ElementarySubgroup R` into
`sl2ElementarySubgroup S`. -/
theorem map_sl2ElementarySubgroup_le (f : R →+* S) :
    (sl2ElementarySubgroup R).map (SpecialLinearGroup.map f) ≤ sl2ElementarySubgroup S :=
  Subgroup.map_le_iff_le_comap.mpr <|
    sl2ElementarySubgroup_le_iff.mpr fun _ hB ↦ (hB.map f).mem_sl2ElementarySubgroup

/-- Entrywise application of `f : R →+* S` preserves membership in `sl2ElementarySubgroup`. -/
theorem mem_sl2ElementarySubgroup_map (f : R →+* S) {A : SpecialLinearGroup (Fin 2) R}
    (hA : A ∈ sl2ElementarySubgroup R) :
    SpecialLinearGroup.map f A ∈ sl2ElementarySubgroup S :=
  map_sl2ElementarySubgroup_le f ⟨A, hA, rfl⟩

/-- Base change along `e : R ≃+* S` maps `sl2ElementarySubgroup R` onto
`sl2ElementarySubgroup S`. -/
theorem map_sl2ElementarySubgroup_eq (e : R ≃+* S) :
    (sl2ElementarySubgroup R).map (SpecialLinearGroup.map (e : R →+* S)) =
      sl2ElementarySubgroup S := by
  refine le_antisymm (map_sl2ElementarySubgroup_le (e : R →+* S)) fun B hB ↦ ?_
  refine ⟨SpecialLinearGroup.map (e.symm : S →+* R) B,
    map_sl2ElementarySubgroup_le (e.symm : S →+* R) ⟨B, hB, rfl⟩, ?_⟩
  ext i j; simp

/-- `A ∈ sl2ElementarySubgroup R` iff `A` is the product of a list of elementary matrices. -/
theorem mem_sl2ElementarySubgroup_iff_exists_list' {A : SpecialLinearGroup (Fin 2) R} :
    A ∈ sl2ElementarySubgroup R ↔
      ∃ Bs : List (SpecialLinearGroup (Fin 2) R),
        (∀ B ∈ Bs, IsSl2Elementary B) ∧ A = Bs.prod := by
  constructor
  · intro hA
    rw [sl2ElementarySubgroup_def] at hA
    induction hA using Subgroup.closure_induction with
    | mem x hx => exact ⟨[x], fun B hB ↦ List.mem_singleton.mp hB ▸ hx, by simp⟩
    | one => exact ⟨[], by simp, by simp⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨Lx, hLx, rfl⟩ := ihx
      obtain ⟨Ly, hLy, rfl⟩ := ihy
      exact ⟨Lx ++ Ly, fun B hB ↦ (List.mem_append.mp hB).elim (hLx B) (hLy B),
        (List.prod_append).symm⟩
    | inv x _ ih =>
      obtain ⟨Lx, hLx, rfl⟩ := ih
      refine ⟨Lx.reverse.map Inv.inv, fun B hB ↦ ?_, ?_⟩
      · obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hB
        exact (hLx C (List.mem_reverse.mp hC)).inv
      · rw [List.prod_inv_reverse, List.map_reverse]
  · rintro ⟨Bs, hBs, rfl⟩
    exact Subgroup.list_prod_mem _ fun B hB ↦ (hBs B hB).mem_sl2ElementarySubgroup

/-- `A ∈ sl2ElementarySubgroup R` iff `A` is a nonempty product of elementary matrices. -/
theorem mem_sl2ElementarySubgroup_iff_exists_list {A : SpecialLinearGroup (Fin 2) R} :
    A ∈ sl2ElementarySubgroup R ↔
      ∃ Bs : List (SpecialLinearGroup (Fin 2) R),
        Bs ≠ [] ∧ (∀ B ∈ Bs, IsSl2Elementary B) ∧ A = Bs.prod := by
  rw [mem_sl2ElementarySubgroup_iff_exists_list']
  refine ⟨?_, fun ⟨Bs, _, hBs, hprod⟩ ↦ ⟨Bs, hBs, hprod⟩⟩
  rintro ⟨Bs, hBs, rfl⟩
  rcases Bs with _ | ⟨B₀, Bs⟩
  · exact ⟨[1], List.cons_ne_nil 1 [], fun B hB ↦ List.mem_singleton.mp hB ▸ isSl2Elementary_one,
      by simp⟩
  · exact ⟨B₀ :: Bs, List.cons_ne_nil B₀ Bs, hBs, rfl⟩

/-- `toGL` maps `sl2ElementarySubgroup R` onto `TauCeti.elementarySubgroup (Fin 2) R`. -/
theorem map_toGL_sl2ElementarySubgroup :
    (sl2ElementarySubgroup R).map SpecialLinearGroup.toGL =
      TauCeti.elementarySubgroup (Fin 2) R := by
  refine le_antisymm ?_ ?_
  · refine Subgroup.map_le_iff_le_comap.mpr (sl2ElementarySubgroup_le_iff.mpr fun B hB ↦ ?_)
    rw [Subgroup.mem_comap, isSl2Elementary_iff] at *
    rcases hB with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
      rw [TauCeti.toGL_transvection_eq_transvectionUnit] <;>
      exact TauCeti.transvectionUnit_mem_elementarySubgroup _ h
  · refine TauCeti.elementarySubgroup_le_iff.mpr fun i j hij a ↦ ?_
    exact ⟨transvection hij a, transvection_mem_sl2ElementarySubgroup hij a,
      TauCeti.toGL_transvection_eq_transvectionUnit hij a⟩

/-- `toGL A ∈ TauCeti.elementarySubgroup (Fin 2) R` iff `A ∈ sl2ElementarySubgroup R`. -/
theorem toGL_mem_elementarySubgroup_iff {A : SpecialLinearGroup (Fin 2) R} :
    SpecialLinearGroup.toGL A ∈ TauCeti.elementarySubgroup (Fin 2) R ↔
      A ∈ sl2ElementarySubgroup R := by
  rw [← map_toGL_sl2ElementarySubgroup, Subgroup.mem_map]
  exact ⟨fun ⟨B, hB, hEq⟩ ↦ toGL_injective hEq ▸ hB, fun hA ↦ ⟨A, hA, rfl⟩⟩

variable (R) in
/-- The standard Weyl element `[[0, 1], [-1, 0]]` in `SL(2, R)`. -/
def sl2Weyl : SpecialLinearGroup (Fin 2) R :=
  ⟨Matrix.of ![![0, 1], ![-1, 0]], by simp [Matrix.det_fin_two_of]⟩

variable (R) in
/-- Definitional unfolding of `sl2Weyl`. -/
theorem sl2Weyl_def :
    sl2Weyl R = ⟨Matrix.of ![![0, 1], ![-1, 0]], by simp [Matrix.det_fin_two_of]⟩ := by rfl

@[simp, grind =] theorem sl2Weyl_apply_zero_zero :
    (sl2Weyl R : Matrix (Fin 2) (Fin 2) R) 0 0 = 0 := by rfl
@[simp, grind =] theorem sl2Weyl_apply_zero_one :
    (sl2Weyl R : Matrix (Fin 2) (Fin 2) R) 0 1 = 1 := by rfl
@[simp, grind =] theorem sl2Weyl_apply_one_zero :
    (sl2Weyl R : Matrix (Fin 2) (Fin 2) R) 1 0 = -1 := by rfl
@[simp, grind =] theorem sl2Weyl_apply_one_one :
    (sl2Weyl R : Matrix (Fin 2) (Fin 2) R) 1 1 = 0 := by rfl

variable (R) in
/-- Three-transvection decomposition of `sl2Weyl R = [[0, 1], [-1, 0]]`. -/
theorem sl2Weyl_eq_transvection_mul :
    sl2Weyl R =
      transvection (zero_ne_one : (0 : Fin 2) ≠ 1) 1 *
        transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (-1) *
        transvection (zero_ne_one : (0 : Fin 2) ≠ 1) 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, transvection_coe, Matrix.one_apply]

/-- The Weyl matrix `[[0, 1], [-1, 0]]` belongs to `sl2ElementarySubgroup R`. -/
theorem sl2Weyl_mem_sl2ElementarySubgroup : sl2Weyl R ∈ sl2ElementarySubgroup R := by
  rw [sl2Weyl_eq_transvection_mul]
  exact mul_mem
    (mul_mem (transvection_mem_sl2ElementarySubgroup _ 1)
      (transvection_mem_sl2ElementarySubgroup _ (-1)))
    (transvection_mem_sl2ElementarySubgroup _ 1)

/-- Entrywise application of `f : R →+* S` sends `sl2Weyl R` to `sl2Weyl S`. -/
@[simp]
theorem map_sl2Weyl (f : R →+* S) :
    SpecialLinearGroup.map f (sl2Weyl R) = sl2Weyl S := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The diagonal matrix `[[u, 0], [0, u⁻¹]]` in `SL(2, R)` associated with a unit `u : Rˣ`. -/
def sl2DiagUnit (u : Rˣ) : SpecialLinearGroup (Fin 2) R :=
  ⟨Matrix.of ![![(u : R), 0], ![0, ((u⁻¹ : Rˣ) : R)]], by simp [Matrix.det_fin_two_of]⟩

/-- Definitional unfolding of `sl2DiagUnit`. -/
theorem sl2DiagUnit_def (u : Rˣ) :
    sl2DiagUnit u =
      ⟨Matrix.of ![![(u : R), 0], ![0, ((u⁻¹ : Rˣ) : R)]], by simp [Matrix.det_fin_two_of]⟩ := by
  rfl

@[simp, grind =] theorem sl2DiagUnit_apply_zero_zero (u : Rˣ) :
    (sl2DiagUnit u : Matrix (Fin 2) (Fin 2) R) 0 0 = u := by rfl
@[simp, grind =] theorem sl2DiagUnit_apply_zero_one (u : Rˣ) :
    (sl2DiagUnit u : Matrix (Fin 2) (Fin 2) R) 0 1 = 0 := by rfl
@[simp, grind =] theorem sl2DiagUnit_apply_one_zero (u : Rˣ) :
    (sl2DiagUnit u : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := by rfl
@[simp, grind =] theorem sl2DiagUnit_apply_one_one (u : Rˣ) :
    (sl2DiagUnit u : Matrix (Fin 2) (Fin 2) R) 1 1 = ((u⁻¹ : Rˣ) : R) := by rfl

@[simp]
theorem sl2DiagUnit_one : sl2DiagUnit (1 : Rˣ) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem sl2DiagUnit_mul (u v : Rˣ) :
    sl2DiagUnit u * sl2DiagUnit v = sl2DiagUnit (u * v) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, _root_.mul_inv_rev, mul_comm]

@[simp]
theorem sl2DiagUnit_inv (u : Rˣ) :
    (sl2DiagUnit u)⁻¹ = sl2DiagUnit u⁻¹ := by
  refine mul_left_cancel (a := sl2DiagUnit u) ?_
  rw [mul_inv_cancel, sl2DiagUnit_mul, mul_inv_cancel, sl2DiagUnit_one]

/-- Every unit diagonal matrix `[[u, 0], [0, u⁻¹]]` belongs to `sl2ElementarySubgroup R`. -/
theorem sl2DiagUnit_mem_sl2ElementarySubgroup (u : Rˣ) :
    sl2DiagUnit u ∈ sl2ElementarySubgroup R := by
  have hdecomp :
      sl2DiagUnit u =
        transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (u : R) *
          transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (-((u⁻¹ : Rˣ) : R)) *
          transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (u : R) *
          transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (-1) *
          transvection (one_ne_zero : (1 : Fin 2) ≠ 0) 1 *
          transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (-1) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, transvection_coe, Matrix.one_apply, mul_add,
        add_mul]
  rw [hdecomp]
  refine mul_mem (mul_mem (mul_mem (mul_mem (mul_mem ?_ ?_) ?_) ?_) ?_) ?_ <;>
    exact transvection_mem_sl2ElementarySubgroup _ _

private lemma det_ofBezoutRow_aux {f g P Q : R} (h : P * f + Q * g = 1) :
    (Matrix.of ![![f, g], ![-Q, P]]).det = 1 := by
  rw [Matrix.det_fin_two_of]; linear_combination h

/-- The `SL(2, R)` matrix `[[f, g], [-Q, P]]` attached to a Bézout relation `P * f + Q * g = 1`. -/
def ofBezoutRow (f g P Q : R) (h : P * f + Q * g = 1) : SpecialLinearGroup (Fin 2) R :=
  ⟨Matrix.of ![![f, g], ![-Q, P]], det_ofBezoutRow_aux h⟩

/-- Definitional unfolding of `ofBezoutRow`. -/
theorem ofBezoutRow_def (f g P Q : R) (h : P * f + Q * g = 1) :
    (ofBezoutRow f g P Q h : Matrix (Fin 2) (Fin 2) R) = Matrix.of ![![f, g], ![-Q, P]] := by rfl

@[simp, grind =] theorem ofBezoutRow_apply_zero_zero (f g P Q : R) (h : P * f + Q * g = 1) :
    (ofBezoutRow f g P Q h : Matrix (Fin 2) (Fin 2) R) 0 0 = f := by rfl
@[simp, grind =] theorem ofBezoutRow_apply_zero_one (f g P Q : R) (h : P * f + Q * g = 1) :
    (ofBezoutRow f g P Q h : Matrix (Fin 2) (Fin 2) R) 0 1 = g := by rfl
@[simp, grind =] theorem ofBezoutRow_apply_one_zero (f g P Q : R) (h : P * f + Q * g = 1) :
    (ofBezoutRow f g P Q h : Matrix (Fin 2) (Fin 2) R) 1 0 = -Q := by rfl
@[simp, grind =] theorem ofBezoutRow_apply_one_one (f g P Q : R) (h : P * f + Q * g = 1) :
    (ofBezoutRow f g P Q h : Matrix (Fin 2) (Fin 2) R) 1 1 = P := by rfl

/-- Top row of `ofBezoutRow f g P Q h`. -/
theorem ofBezoutRow_row_zero (f g P Q : R) (h : P * f + Q * g = 1) :
    (ofBezoutRow f g P Q h : Matrix (Fin 2) (Fin 2) R) 0 = ![f, g] := by
  ext j; fin_cases j <;> rfl

/-- Bottom (associated) row of `ofBezoutRow f g P Q h`. -/
theorem ofBezoutRow_row_one (f g P Q : R) (h : P * f + Q * g = 1) :
    (ofBezoutRow f g P Q h : Matrix (Fin 2) (Fin 2) R) 1 = ![-Q, P] := by
  ext j; fin_cases j <;> rfl

/-- Two matrices `M, C ∈ SL(2, R)` with the same top row differ on the left by a lower
transvection `[[1, 0], [b, 1]]`. -/
theorem exists_eq_transvection_mul_of_row_zero_eq {M C : SpecialLinearGroup (Fin 2) R}
    (h : (M : Matrix (Fin 2) (Fin 2) R) 0 = (C : Matrix (Fin 2) (Fin 2) R) 0) :
    ∃ b : R, M = transvection (one_ne_zero : (1 : Fin 2) ≠ 0) b * C := by
  have h0 : (M : Matrix (Fin 2) (Fin 2) R) 0 0 = (C : Matrix (Fin 2) (Fin 2) R) 0 0 :=
    congrFun h 0
  have h1 : (M : Matrix (Fin 2) (Fin 2) R) 0 1 = (C : Matrix (Fin 2) (Fin 2) R) 0 1 :=
    congrFun h 1
  have hM := M.det_coe; have hC := C.det_coe
  rw [Matrix.det_fin_two, h0, h1] at hM; rw [Matrix.det_fin_two] at hC
  refine ⟨(M : Matrix (Fin 2) (Fin 2) R) 1 0 * C 1 1 - M 1 1 * C 1 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, transvection_coe, Matrix.one_apply, h0, h1]
  · linear_combination (C 1 0) * hM - (M : Matrix (Fin 2) (Fin 2) R) 1 0 * hC
  · linear_combination (C 1 1) * hM - (M : Matrix (Fin 2) (Fin 2) R) 1 1 * hC

/-- Any `M ∈ SL(2, R)` with top row `(1, 0)` equals `[[1, 0], [M 1 0, 1]]`. -/
theorem eq_transvection_of_row_zero_eq_one_zero {M : SpecialLinearGroup (Fin 2) R}
    (h : (M : Matrix (Fin 2) (Fin 2) R) 0 = ![1, 0]) :
    M = transvection (one_ne_zero : (1 : Fin 2) ≠ 0) ((M : Matrix (Fin 2) (Fin 2) R) 1 0) := by
  have h0 : (M : Matrix (Fin 2) (Fin 2) R) 0 0 = 1 := congrFun h 0
  have h1 : (M : Matrix (Fin 2) (Fin 2) R) 0 1 = 0 := congrFun h 1
  have hdet := M.det_coe
  rw [Matrix.det_fin_two, h0, h1, one_mul, zero_mul, sub_zero] at hdet
  ext i j; fin_cases i <;> fin_cases j <;> simp [transvection_coe, h0, h1, hdet]

/-- Any `M ∈ SL(2, R)` whose top row is `(1, 0)` belongs to `sl2ElementarySubgroup R`. -/
theorem mem_sl2ElementarySubgroup_of_row_zero_eq_one_zero {M : SpecialLinearGroup (Fin 2) R}
    (h : (M : Matrix (Fin 2) (Fin 2) R) 0 = ![1, 0]) :
    M ∈ sl2ElementarySubgroup R := by
  rw [eq_transvection_of_row_zero_eq_one_zero h]
  exact transvection_mem_sl2ElementarySubgroup _ _

/-! ## Unimodular length-two rows and elementary row equivalence -/

/-- Over a commutative ring `R`, `![f, g]` is unimodular iff `∃ P Q : R, P * f + Q * g = 1`. -/
theorem isUnimodular_pair_iff {f g : R} :
    Module.IsUnimodular R ![f, g] ↔ ∃ P Q : R, P * f + Q * g = 1 := by
  rw [Matrix.isUnimodular_iff_exists_dotProduct_eq_one]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨w 0, w 1, by simpa [dotProduct, Fin.sum_univ_two, mul_comm] using hw⟩,
    fun ⟨P, Q, hPQ⟩ ↦ ⟨![P, Q], by simpa [dotProduct, Fin.sum_univ_two, mul_comm] using hPQ⟩⟩

/-- Over a commutative ring `R`, `![f, g]` is unimodular iff `IsCoprime f g` holds. -/
theorem isUnimodular_pair_iff_isCoprime {f g : R} :
    Module.IsUnimodular R ![f, g] ↔ IsCoprime f g :=
  isUnimodular_pair_iff

/-- Given `P * f + Q * g = 1`, the rows `![P, Q]`, `![P, g]`, and `![f, Q]` are unimodular. -/
theorem isUnimodular_bezout_rows {f g P Q : R} (h : P * f + Q * g = 1) :
    Module.IsUnimodular R ![P, Q] ∧
      Module.IsUnimodular R ![P, g] ∧
      Module.IsUnimodular R ![f, Q] :=
  ⟨isUnimodular_pair_iff.mpr ⟨f, g, by linear_combination h⟩,
    isUnimodular_pair_iff.mpr ⟨f, Q, by linear_combination h⟩,
    isUnimodular_pair_iff.mpr ⟨P, g, by linear_combination h⟩⟩

/-- Every ring homomorphism `θ : R →+* S` maps a unimodular pair `![f, g]` to `![θ f, θ g]`. -/
theorem isUnimodular_map_ringHom_pair {f g : R} (hfg : Module.IsUnimodular R ![f, g])
    (θ : R →+* S) : Module.IsUnimodular S ![θ f, θ g] := by
  obtain ⟨P, Q, hPQ⟩ := isUnimodular_pair_iff.mp hfg
  refine isUnimodular_pair_iff.mpr ⟨θ P, θ Q, ?_⟩
  simpa only [map_add, map_mul, map_one] using congrArg θ hPQ

/-- On `Fin 2 → R`, `ElementaryRowEquiv R u v` holds iff `u ᵥ* E = v` for some
`E ∈ sl2ElementarySubgroup R`. -/
theorem elementaryRowEquiv_fin_two_iff_exists_sl2 {u v : Fin 2 → R} :
    ElementaryRowEquiv R u v ↔
      ∃ E ∈ sl2ElementarySubgroup R,
        u ᵥ* (E : Matrix (Fin 2) (Fin 2) R) = v := by
  rw [elementaryRowEquiv_iff, ← map_toGL_sl2ElementarySubgroup]
  exact ⟨fun ⟨_, ⟨E, hE, rfl⟩, hgv⟩ ↦ ⟨E, hE, hgv⟩,
    fun ⟨E, hE, hEv⟩ ↦ ⟨SpecialLinearGroup.toGL E, ⟨E, hE, rfl⟩, hEv⟩⟩

/-- On `Fin 2 → R`, `ElementaryRowEquiv R u v` holds iff there is a nonempty list of elementary
`SL(2, R)` matrices whose product sends `u` to `v` from the right. -/
theorem elementaryRowEquiv_fin_two_iff_exists_list {u v : Fin 2 → R} :
    ElementaryRowEquiv R u v ↔
      ∃ Bs : List (SpecialLinearGroup (Fin 2) R),
        Bs ≠ [] ∧ (∀ B ∈ Bs, IsSl2Elementary B) ∧
          u ᵥ* ((Bs.prod : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = v := by
  rw [elementaryRowEquiv_fin_two_iff_exists_sl2]
  exact ⟨fun ⟨E, hE, hEv⟩ ↦
      let ⟨Bs, hne, hBs, hprod⟩ := mem_sl2ElementarySubgroup_iff_exists_list.mp hE
      ⟨Bs, hne, hBs, hprod ▸ hEv⟩,
    fun ⟨Bs, hne, hBs, hEv⟩ ↦
      ⟨Bs.prod, mem_sl2ElementarySubgroup_iff_exists_list.mpr ⟨Bs, hne, hBs, rfl⟩, hEv⟩⟩

/-- Right-multiplying `![f, g]` by `[[1, h], [0, 1]]` yields `![f, g + h * f]`. -/
theorem elementaryRowEquiv_pair_add_right (f g h : R) :
    ElementaryRowEquiv R ![f, g] ![f, g + h * f] := by
  rw [elementaryRowEquiv_fin_two_iff_exists_sl2]
  refine ⟨transvection (zero_ne_one : (0 : Fin 2) ≠ 1) h,
    transvection_mem_sl2ElementarySubgroup _ h, ?_⟩
  ext j
  fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_two, transvection_coe,
    Matrix.one_apply, add_comm, mul_comm]

/-- Right-multiplying `![f, g]` by `[[1, 0], [h, 1]]` yields `![f + h * g, g]`. -/
theorem elementaryRowEquiv_pair_add_left (f g h : R) :
    ElementaryRowEquiv R ![f, g] ![f + h * g, g] := by
  rw [elementaryRowEquiv_fin_two_iff_exists_sl2]
  refine ⟨transvection (one_ne_zero : (1 : Fin 2) ≠ 0) h,
    transvection_mem_sl2ElementarySubgroup _ h, ?_⟩
  ext j
  fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_two, transvection_coe,
    Matrix.one_apply, add_comm, mul_comm]

/-- Right-multiplying `![f, g]` by `sl2Weyl R = [[0, 1], [-1, 0]]` yields `![-g, f]`. -/
theorem elementaryRowEquiv_pair_swap_neg (f g : R) :
    ElementaryRowEquiv R ![f, g] ![-g, f] := by
  rw [elementaryRowEquiv_fin_two_iff_exists_sl2]
  refine ⟨sl2Weyl R, sl2Weyl_mem_sl2ElementarySubgroup, ?_⟩
  ext j; fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_two]

private lemma pi_single_zero_one_eq_pair :
    (Pi.single (0 : Fin 2) (1 : R)) = ![1, 0] := by
  ext j; fin_cases j <;> rfl

/-- If `f` is a unit in `R`, then `![f, g]` is elementarily row-equivalent to `![1, 0]`. -/
theorem elementaryRowEquiv_pair_one_zero_of_isUnit_left {f g : R} (hf : IsUnit f) :
    ElementaryRowEquiv R ![f, g] ![1, 0] := by
  rw [← pi_single_zero_one_eq_pair]
  exact elementaryRowEquiv_single_of_isUnit (0 : Fin 2) (j₀ := 0) hf

/-- If `g` is a unit in `R`, then `![f, g]` is elementarily row-equivalent to `![1, 0]`. -/
theorem elementaryRowEquiv_pair_one_zero_of_isUnit_right {f g : R} (hg : IsUnit g) :
    ElementaryRowEquiv R ![f, g] ![1, 0] := by
  rw [← pi_single_zero_one_eq_pair]
  exact elementaryRowEquiv_single_of_isUnit (0 : Fin 2) (j₀ := 1) hg

end Sl2Elementary

/-! ## Bivariate affine automorphisms of `K[x, y]` -/

section BivariateAffineAut

variable {K : Type*} [CommRing K]

private lemma algEquiv_C {σ : Type*} (θ : MvPolynomial σ K ≃ₐ[K] MvPolynomial σ K) (c : K) :
    θ (C c) = C c := by
  rw [← algebraMap_eq, θ.commutes]

/-- A `K`-algebra automorphism `θ` of `MvPolynomial (Fin 2) K` is a **bivariate affine
automorphism** if both `θ (X 0)` and `θ (X 1)` are affine-linear polynomials
`αᵢ X 0 + βᵢ X 1 + γᵢ`. -/
def IsBivariateAffineAut (θ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K) : Prop :=
  ∃ α₁ β₁ γ₁ α₂ β₂ γ₂ : K,
    θ (X 0) = C α₁ * X 0 + C β₁ * X 1 + C γ₁ ∧
      θ (X 1) = C α₂ * X 0 + C β₂ * X 1 + C γ₂

/-- Definitional unfolding of `IsBivariateAffineAut`. -/
theorem isBivariateAffineAut_def
    (θ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K) :
    IsBivariateAffineAut θ =
      ∃ α₁ β₁ γ₁ α₂ β₂ γ₂ : K,
        θ (X 0) = C α₁ * X 0 + C β₁ * X 1 + C γ₁ ∧
          θ (X 1) = C α₂ * X 0 + C β₂ * X 1 + C γ₂ := by rfl

@[simp, grind =]
theorem isBivariateAffineAut_iff
    {θ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K} :
    IsBivariateAffineAut θ ↔
      ∃ α₁ β₁ γ₁ α₂ β₂ γ₂ : K,
        θ (X 0) = C α₁ * X 0 + C β₁ * X 1 + C γ₁ ∧
          θ (X 1) = C α₂ * X 0 + C β₂ * X 1 + C γ₂ := by rfl

/-- The identity `K`-algebra automorphism of `K[x, y]` is a bivariate affine automorphism. -/
theorem IsBivariateAffineAut.refl :
    IsBivariateAffineAut (AlgEquiv.refl : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K) :=
  ⟨1, 0, 0, 0, 1, 0, by simp, by simp⟩

/-- Composition of bivariate affine automorphisms is a bivariate affine automorphism. -/
theorem IsBivariateAffineAut.trans
    {θ₁ θ₂ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K}
    (h₁ : IsBivariateAffineAut θ₁) (h₂ : IsBivariateAffineAut θ₂) :
    IsBivariateAffineAut (θ₁.trans θ₂) := by
  rw [isBivariateAffineAut_iff] at h₁ h₂ ⊢
  obtain ⟨α₁, β₁, γ₁, α₂, β₂, γ₂, h₁0, h₁1⟩ := h₁
  obtain ⟨α₁', β₁', γ₁', α₂', β₂', γ₂', h₂0, h₂1⟩ := h₂
  refine ⟨α₁ * α₁' + β₁ * α₂', α₁ * β₁' + β₁ * β₂', α₁ * γ₁' + β₁ * γ₂' + γ₁,
    α₂ * α₁' + β₂ * α₂', α₂ * β₁' + β₂ * β₂', α₂ * γ₁' + β₂ * γ₂' + γ₂, ?_, ?_⟩
  · simp only [AlgEquiv.trans_apply, h₁0, map_add, map_mul, algEquiv_C, h₂0, h₂1]; ring
  · simp only [AlgEquiv.trans_apply, h₁1, map_add, map_mul, algEquiv_C, h₂0, h₂1]; ring

private lemma aeval_pair_comp_eq_id {a₁ b₁ c₁ a₂ b₂ c₂ u₁ v₁ w₁ u₂ v₂ w₂ : K}
    (h00 : a₁ * u₁ + b₁ * u₂ = 1) (h01 : a₁ * v₁ + b₁ * v₂ = 0)
    (h0c : a₁ * w₁ + b₁ * w₂ + c₁ = 0)
    (h10 : a₂ * u₁ + b₂ * u₂ = 0) (h11 : a₂ * v₁ + b₂ * v₂ = 1)
    (h1c : a₂ * w₁ + b₂ * w₂ + c₂ = 0) :
    (aeval ![C u₁ * X 0 + C v₁ * X 1 + C w₁, C u₂ * X 0 + C v₂ * X 1 + C w₂] :
        MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K).comp
      (aeval ![C a₁ * X 0 + C b₁ * X 1 + C c₁, C a₂ * X 0 + C b₂ * X 1 + C c₂]) =
      AlgHom.id K (MvPolynomial (Fin 2) K) := by
  refine algHom_ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_add, map_mul, aeval_C, algebraMap_eq]
    have hlin : (C (a₁ * u₁ + b₁ * u₂) * X 0 + C (a₁ * v₁ + b₁ * v₂) * X 1 +
        C (a₁ * w₁ + b₁ * w₂ + c₁) : MvPolynomial (Fin 2) K) = X 0 := by
      rw [h00, h01, h0c]; simp
    refine Eq.trans ?_ hlin
    simp only [map_add, map_mul]; ring
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_add, map_mul, aeval_C, algebraMap_eq]
    have hlin : (C (a₂ * u₁ + b₂ * u₂) * X 0 + C (a₂ * v₁ + b₂ * v₂) * X 1 +
        C (a₂ * w₁ + b₂ * w₂ + c₂) : MvPolynomial (Fin 2) K) = X 1 := by
      rw [h10, h11, h1c]; simp
    refine Eq.trans ?_ hlin
    simp only [map_add, map_mul]; ring

/-- The bivariate affine `K`-algebra automorphism sending `X 0 ↦ α₁ X 0 + β₁ X 1 + γ₁` and
`X 1 ↦ α₂ X 0 + β₂ X 1 + γ₂` whenever the Jacobian determinant `α₁ * β₂ - β₁ * α₂` is a unit. -/
noncomputable def bivariateAffineAut (α₁ β₁ γ₁ α₂ β₂ γ₂ : K)
    (hdet : IsUnit (α₁ * β₂ - β₁ * α₂)) :
    MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  let d : K := ((hdet.unit⁻¹ : Kˣ) : K)
  have hd : (α₁ * β₂ - β₁ * α₂) * d = 1 := hdet.mul_val_inv
  AlgEquiv.ofAlgHom
    (aeval ![C α₁ * X 0 + C β₁ * X 1 + C γ₁, C α₂ * X 0 + C β₂ * X 1 + C γ₂])
    (aeval ![C (d * β₂) * X 0 + C (-d * β₁) * X 1 + C (d * (β₁ * γ₂ - β₂ * γ₁)),
      C (-d * α₂) * X 0 + C (d * α₁) * X 1 + C (d * (α₂ * γ₁ - α₁ * γ₂))])
    (aeval_pair_comp_eq_id (by linear_combination hd) (by ring) (by ring)
      (by ring) (by linear_combination hd) (by ring))
    (aeval_pair_comp_eq_id (by linear_combination hd) (by ring) (by linear_combination -γ₁ * hd)
      (by ring) (by linear_combination hd) (by linear_combination -γ₂ * hd))

/-- Action of `bivariateAffineAut` as `aeval` on the affine coordinate vector. -/
theorem bivariateAffineAut_def (α₁ β₁ γ₁ α₂ β₂ γ₂ : K)
    (hdet : IsUnit (α₁ * β₂ - β₁ * α₂)) (p : MvPolynomial (Fin 2) K) :
    bivariateAffineAut α₁ β₁ γ₁ α₂ β₂ γ₂ hdet p =
      aeval ![C α₁ * X 0 + C β₁ * X 1 + C γ₁, C α₂ * X 0 + C β₂ * X 1 + C γ₂] p := by rfl

@[simp, grind =]
theorem bivariateAffineAut_X_zero (α₁ β₁ γ₁ α₂ β₂ γ₂ : K)
    (hdet : IsUnit (α₁ * β₂ - β₁ * α₂)) :
    bivariateAffineAut α₁ β₁ γ₁ α₂ β₂ γ₂ hdet (X 0) = C α₁ * X 0 + C β₁ * X 1 + C γ₁ := by
  simp [bivariateAffineAut_def]

@[simp, grind =]
theorem bivariateAffineAut_X_one (α₁ β₁ γ₁ α₂ β₂ γ₂ : K)
    (hdet : IsUnit (α₁ * β₂ - β₁ * α₂)) :
    bivariateAffineAut α₁ β₁ γ₁ α₂ β₂ γ₂ hdet (X 1) = C α₂ * X 0 + C β₂ * X 1 + C γ₂ := by
  simp [bivariateAffineAut_def]

@[simp, grind =]
theorem bivariateAffineAut_C (α₁ β₁ γ₁ α₂ β₂ γ₂ : K)
    (hdet : IsUnit (α₁ * β₂ - β₁ * α₂)) (c : K) :
    bivariateAffineAut α₁ β₁ γ₁ α₂ β₂ γ₂ hdet (C c) = C c :=
  algEquiv_C _ c

/-- Every `bivariateAffineAut` satisfies `IsBivariateAffineAut`. -/
theorem isBivariateAffineAut_bivariateAffineAut (α₁ β₁ γ₁ α₂ β₂ γ₂ : K)
    (hdet : IsUnit (α₁ * β₂ - β₁ * α₂)) :
    IsBivariateAffineAut (bivariateAffineAut α₁ β₁ γ₁ α₂ β₂ γ₂ hdet) :=
  ⟨α₁, β₁, γ₁, α₂, β₂, γ₂, bivariateAffineAut_X_zero .., bivariateAffineAut_X_one ..⟩

end BivariateAffineAut

end Papers.arxiv_2412_03688
