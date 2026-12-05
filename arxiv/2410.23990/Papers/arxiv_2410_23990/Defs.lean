module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stefan Kuhlmann, Timm Oertel, and Robert Weismantel, "Sparse Approximation in Lattices and
Semigroups", arXiv:2410.23990, https://arxiv.org/abs/2410.23990v3 (Mathematical Programming,
DOI: 10.1007/s10107-026-02340-6). Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Core Definitions for Sparse Approximation in Lattices and Semigroups

Core mathematical objects and approximation parameters for Kuhlmann, Oertel, and Weismantel,
*Sparse Approximation in Lattices and Semigroups* (`arXiv:2410.23990`).

## Main declarations

* Integer-to-real casts (`intMatCast`, `intVecCast`, `natVecCast`, `realCol`), generated lattices
  (`intLattice`), and generated semigroups (`intSemigroup`, `realSemigroup1D`).
* `HasFullRowRank` and `minInvertibleSubdet` ($\delta(\mathbf{A})$).
* `supportCard`, `appAt`, `app`, `submatrixAppAt`, `submatrixApp`, and `linfNorm`.
* `parallelepiped` ($P(\mathbf{B}) = \mathbf{B}[-1, 1]^m$) and `parallelepipedNorm`
  ($\|\cdot\|_{P(\mathbf{B})}$), with `parallelepipedNorm_eq_norm_inv_mulVec`.
* One-dimensional (`app1DAt`, `app1D`, `app1DBasisAt`, `app1DBasis`) and multi-dimensional
  (`leadingSubmatrix`, `colMaxNorm`, `appSemigroupAt`, `appSemigroup`, `appBasisAt`, `appBasis`)
  semigroup approximation parameters and their core inequalities.

## Source correspondence

Corresponds to Section 1 (including `\label{def_small_delta}`), Section 3, and Section 4 of
`arXiv:2410.23990`.

## Formalization Notes

None.
-/

public section

open Matrix Set
open scoped Pointwise

namespace Papers.arxiv_2410_23990

/-! ### 1. Matrix and vector casts, lattices, semigroups, and full row rank -/

section MatrixHelpers

/-- Cast an integer matrix `A : Matrix (Fin m) (Fin n) ℤ` entrywise to a real matrix. -/
@[expose] def intMatCast {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℝ :=
  A.map Int.cast
/-- Cast an integer vector `x : Fin n → ℤ` coordinatewise to a real vector. -/
@[expose] def intVecCast {n : ℕ} (x : Fin n → ℤ) : Fin n → ℝ := fun i ↦ (x i : ℝ)
/-- Cast a natural-number vector `x : Fin n → ℕ` coordinatewise to a real vector. -/
@[expose] def natVecCast {n : ℕ} (x : Fin n → ℕ) : Fin n → ℝ := fun i ↦ (x i : ℝ)
/-- The `j`-th column of an integer matrix `A` viewed as a real vector in `Fin m → ℝ`. -/
@[expose] def realCol {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (j : Fin n) : Fin m → ℝ :=
  fun i ↦ (A i j : ℝ)

lemma intMatCast_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    intMatCast A = A.map Int.cast := rfl
@[simp] lemma intMatCast_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (i : Fin m) (j : Fin n) :
    intMatCast A i j = (A i j : ℝ) := rfl
lemma intVecCast_def {n : ℕ} (x : Fin n → ℤ) : intVecCast x = fun i ↦ (x i : ℝ) := rfl
@[simp] lemma intVecCast_apply {n : ℕ} (x : Fin n → ℤ) (i : Fin n) :
    intVecCast x i = (x i : ℝ) := rfl
lemma natVecCast_def {n : ℕ} (x : Fin n → ℕ) : natVecCast x = fun i ↦ (x i : ℝ) := rfl
@[simp] lemma natVecCast_apply {n : ℕ} (x : Fin n → ℕ) (i : Fin n) :
    natVecCast x i = (x i : ℝ) := rfl
lemma realCol_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (j : Fin n) :
    realCol A j = fun i ↦ (A i j : ℝ) := rfl
@[simp] lemma realCol_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (j : Fin n) (i : Fin m) :
    realCol A j i = (A i j : ℝ) := rfl
lemma realCol_eq_col {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (j : Fin n) :
    realCol A j = (intMatCast A).col j := rfl
@[simp] lemma intVecCast_zero {n : ℕ} : intVecCast (0 : Fin n → ℤ) = 0 := by ext i; simp
@[simp] lemma natVecCast_zero {n : ℕ} : natVecCast (0 : Fin n → ℕ) = 0 := by ext i; simp

@[simp] lemma intMatCast_mulVec_intVecCast {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (x : Fin n → ℤ) : intMatCast A *ᵥ intVecCast x = intVecCast (A *ᵥ x) := by
  ext i; simp [Matrix.mulVec, dotProduct]
@[simp] lemma intMatCast_mulVec_natVecCast {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (x : Fin n → ℕ) : intMatCast A *ᵥ natVecCast x = intVecCast (A *ᵥ fun j ↦ (x j : ℤ)) := by
  ext i; simp [Matrix.mulVec, dotProduct]
@[simp] lemma intMatCast_submatrix {m n k l : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (r : Fin k → Fin m) (c : Fin l → Fin n) :
    intMatCast (A.submatrix r c) = (intMatCast A).submatrix r c := rfl
@[simp] lemma intMatCast_det {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) :
    (intMatCast B).det = (B.det : ℝ) := (RingHom.map_det (Int.castRingHom ℝ) B).symm

lemma intMatCast_mulVec_eq_sum_realCol {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (x : Fin n → ℝ) :
    intMatCast A *ᵥ x = ∑ j : Fin n, x j • realCol A j := by
  ext i; simp [Matrix.mulVec, dotProduct, mul_comm]

lemma intVecCast_injective {n : ℕ} : Function.Injective (intVecCast (n := n)) :=
  fun _ _ h ↦ funext fun i ↦ Int.cast_injective (α := ℝ) (congr_fun h i)
lemma natVecCast_injective {n : ℕ} : Function.Injective (natVecCast (n := n)) :=
  fun _ _ h ↦ funext fun i ↦ Nat.cast_injective (R := ℝ) (congr_fun h i)

/-- The lattice `A · ℤⁿ ⊆ ℝᵐ` generated by the integer columns of `A`. -/
@[expose] def intLattice {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Set (Fin m → ℝ) :=
  {b | ∃ x : Fin n → ℤ, intMatCast A *ᵥ intVecCast x = b}
/-- The semigroup `A · ℤ≥0ⁿ ⊆ ℝᵐ` generated by the integer columns of `A`. -/
@[expose] def intSemigroup {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Set (Fin m → ℝ) :=
  {b | ∃ x : Fin n → ℕ, intMatCast A *ᵥ natVecCast x = b}
/-- The 1D semigroup `aᵀ · ℤ≥0ⁿ ⊆ ℝ` generated by a real vector `a : Fin n → ℝ`. -/
@[expose] def realSemigroup1D {n : ℕ} (a : Fin n → ℝ) : Set ℝ :=
  {b | ∃ x : Fin n → ℕ, ∑ i, (x i : ℝ) * a i = b}

lemma intLattice_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    intLattice A = {b | ∃ x : Fin n → ℤ, intMatCast A *ᵥ intVecCast x = b} := Eq.refl _
lemma intSemigroup_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    intSemigroup A = {b | ∃ x : Fin n → ℕ, intMatCast A *ᵥ natVecCast x = b} := Eq.refl _
lemma realSemigroup1D_def {n : ℕ} (a : Fin n → ℝ) :
    realSemigroup1D a = {b | ∃ x : Fin n → ℕ, ∑ i, (x i : ℝ) * a i = b} := Eq.refl _
@[simp] lemma mem_intLattice {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℝ} :
    b ∈ intLattice A ↔ ∃ x : Fin n → ℤ, intMatCast A *ᵥ intVecCast x = b := Iff.rfl
@[simp] lemma mem_intSemigroup {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℝ} :
    b ∈ intSemigroup A ↔ ∃ x : Fin n → ℕ, intMatCast A *ᵥ natVecCast x = b := Iff.rfl
@[simp] lemma mem_realSemigroup1D {n : ℕ} {a : Fin n → ℝ} {b : ℝ} :
    b ∈ realSemigroup1D a ↔ ∃ x : Fin n → ℕ, ∑ i, (x i : ℝ) * a i = b := Iff.rfl
lemma zero_mem_intLattice {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    (0 : Fin m → ℝ) ∈ intLattice A := ⟨0, by simp⟩
lemma zero_mem_intSemigroup {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    (0 : Fin m → ℝ) ∈ intSemigroup A := ⟨0, by simp⟩
lemma zero_mem_realSemigroup1D {n : ℕ} (a : Fin n → ℝ) :
    (0 : ℝ) ∈ realSemigroup1D a := ⟨0, by simp⟩
lemma intLattice_eq_image {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    intLattice A = (fun x ↦ intMatCast A *ᵥ x) '' Set.range intVecCast := by ext b; simp
lemma intSemigroup_eq_image {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    intSemigroup A = (fun x ↦ intMatCast A *ᵥ x) '' Set.range natVecCast := by ext b; simp

/-- An integer matrix `A ∈ ℤ^{m × n}` has full row rank if its real rank equals `m`. -/
@[expose] def HasFullRowRank {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  (intMatCast A).rank = m

lemma hasFullRowRank_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    HasFullRowRank A ↔ (intMatCast A).rank = m := Iff.rfl

/-- A matrix of full row rank has at least as many columns as rows (`m ≤ n`). -/
theorem HasFullRowRank.le_cols {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : HasFullRowRank A) : m ≤ n := hA ▸ (intMatCast A).rank_le_width

/-- Full row rank is equivalent to surjectivity of the real column-space map. -/
theorem HasFullRowRank.range_mulVecLin {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : HasFullRowRank A) : LinearMap.range (intMatCast A).mulVecLin = ⊤ := by
  rw [LinearMap.range_eq_top, Matrix.coe_mulVecLin, Matrix.mulVec_surjective_iff_rank_eq_card,
    Fintype.card_fin]
  exact hA

/-- Full row rank is equivalent to the existence of an invertible `m × m` column submatrix. -/
theorem hasFullRowRank_iff_exists_det_ne_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    HasFullRowRank A ↔ ∃ s : Fin m ↪ Fin n, (A.submatrix id s).det ≠ 0 := by
  constructor
  · intro hA
    have hspan : Submodule.span ℝ (Set.range (intMatCast A).col) = ⊤ := by
      rw [← Matrix.range_mulVecLin]; exact hA.range_mulVecLin
    obtain ⟨κ, f, hf_inj, hsp, hli⟩ := exists_linearIndependent' ℝ (intMatCast A).col
    have hsp_top : Submodule.span ℝ (Set.range ((intMatCast A).col ∘ f)) = ⊤ := by rwa [hsp]
    have hfin_κ : Fintype κ := Fintype.ofInjective f hf_inj
    have hcard : Fintype.card κ = m := by
      let b : Module.Basis κ ℝ (Fin m → ℝ) := Module.Basis.mk hli hsp_top.ge
      have hfin := Module.finrank_eq_card_basis b
      rw [Module.finrank_fin_fun] at hfin; exact hfin.symm
    let e : Fin m ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
    let s : Fin m ↪ Fin n := ⟨f ∘ e, hf_inj.comp e.injective⟩
    refine ⟨s, ?_⟩
    have hu : IsUnit (intMatCast (A.submatrix id s)) :=
      Matrix.linearIndependent_col_iff_isUnit.mp (hli.comp e e.injective)
    have hdet_real := ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
    exact fun hzero ↦ hdet_real (by rw [intMatCast_det, hzero, Int.cast_zero])
  · rintro ⟨s, hs⟩
    have hdet_real : (intMatCast (A.submatrix id s)).det ≠ 0 := by
      rw [intMatCast_det]; exact_mod_cast hs
    have hrank_sub : ((intMatCast A).submatrix id s).rank = m := by
      rw [← intMatCast_submatrix]; simpa using Matrix.rank_of_det_ne_zero hdet_real
    exact le_antisymm (intMatCast A).rank_le_height
      (hrank_sub.symm.trans_le (Matrix.rank_submatrix_le _ _ _))

/-- Full row rank over `ℝ` implies full row rank over `ℤ` (`A.rank = m`). -/
theorem HasFullRowRank.rank_int {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : HasFullRowRank A) : A.rank = m := by
  obtain ⟨s, hs⟩ := (hasFullRowRank_iff_exists_det_ne_zero A).mp hA
  have hsub : (A.submatrix id s).rank = m := by simpa using Matrix.rank_of_det_ne_zero hs
  exact le_antisymm A.rank_le_height (hsub.symm.trans_le (Matrix.rank_submatrix_le A id s))

end MatrixHelpers

/-! ### 2. Smallest invertible subdeterminant $\delta(\mathbf{A})$ -/

section MinInvertibleSubdet

/-- The smallest positive absolute value of a determinant among invertible `m × m` column
submatrices of `A ∈ ℤ^{m × n}`, denoted `δ(A)` in the source paper. -/
noncomputable def minInvertibleSubdet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : ℕ :=
  sInf {d : ℕ | ∃ s : Fin m ↪ Fin n, (A.submatrix id s).det ≠ 0 ∧ (A.submatrix id s).det.natAbs = d}

lemma minInvertibleSubdet_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    minInvertibleSubdet A =
      sInf {d : ℕ | ∃ s : Fin m ↪ Fin n,
        (A.submatrix id s).det ≠ 0 ∧ (A.submatrix id s).det.natAbs = d} := Eq.refl _

/-- When `A` has full row rank, `minInvertibleSubdet A` is attained by some invertible `m × m`
submatrix of `A`. -/
theorem exists_submatrix_natAbs_det_eq_minInvertibleSubdet {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} (hA : HasFullRowRank A) :
    ∃ s : Fin m ↪ Fin n,
      (A.submatrix id s).det ≠ 0 ∧ (A.submatrix id s).det.natAbs = minInvertibleSubdet A := by
  obtain ⟨s₀, hs₀⟩ := (hasFullRowRank_iff_exists_det_ne_zero A).mp hA
  have hne : {d : ℕ | ∃ s : Fin m ↪ Fin n,
      (A.submatrix id s).det ≠ 0 ∧ (A.submatrix id s).det.natAbs = d}.Nonempty :=
    ⟨(A.submatrix id s₀).det.natAbs, s₀, hs₀, rfl⟩
  exact Nat.sInf_mem hne

/-- When `A` has full row rank, `minInvertibleSubdet A` is strictly positive. -/
theorem minInvertibleSubdet_pos {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : HasFullRowRank A) : 0 < minInvertibleSubdet A := by
  obtain ⟨s, hs, hdet⟩ := exists_submatrix_natAbs_det_eq_minInvertibleSubdet hA
  exact hdet ▸ Int.natAbs_pos.mpr hs

/-- `minInvertibleSubdet A` is at most `|(A.submatrix id s).det|` for any invertible `m × m`
column submatrix of `A`. -/
theorem minInvertibleSubdet_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (s : Fin m ↪ Fin n) (hs : (A.submatrix id s).det ≠ 0) :
    minInvertibleSubdet A ≤ (A.submatrix id s).det.natAbs := Nat.sInf_le ⟨s, hs, rfl⟩

end MinInvertibleSubdet

/-! ### 3. Support cardinality, $\ell_\infty$ norm, and general $\mathrm{app}$ parameters -/

section GeneralApp

/-- The number of non-zero coordinates of a vector `x : Fin n → α`. -/
noncomputable def supportCard {α : Type*} [Zero α] {n : ℕ} (x : Fin n → α) : ℕ := by
  classical exact (Finset.univ.filter fun i ↦ x i ≠ 0).card

lemma supportCard_def {α : Type*} [Zero α] {n : ℕ} (x : Fin n → α)
    [DecidablePred fun i ↦ x i ≠ 0] :
    supportCard x = (Finset.univ.filter fun i ↦ x i ≠ 0).card := by
  unfold supportCard; congr 1; ext i; simp
@[simp] lemma supportCard_zero {α : Type*} [Zero α] {n : ℕ} :
    supportCard (0 : Fin n → α) = 0 := by classical simp [supportCard]
lemma supportCard_le {α : Type*} [Zero α] {n : ℕ} (x : Fin n → α) : supportCard x ≤ n := by
  classical
  exact (supportCard_def x).trans_le ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n))
@[simp] lemma supportCard_intVecCast {n : ℕ} (x : Fin n → ℤ) :
    supportCard (intVecCast x) = supportCard x := by classical simp [supportCard, intVecCast]
@[simp] lemma supportCard_natVecCast {n : ℕ} (x : Fin n → ℕ) :
    supportCard (natVecCast x) = supportCard x := by classical simp [supportCard, natVecCast]

/-- Extending a vector along an injection `s : Fin k ↪ Fin n` by zeros outside `range s` yields a
vector of support cardinality at most `k`. -/
lemma supportCard_extend_le {α : Type*} [Zero α] {k n : ℕ}
    (s : Fin k ↪ Fin n) (x : Fin k → α) :
    supportCard (Function.extend s x (0 : Fin n → α)) ≤ k := by
  classical
  have hsub : Finset.univ.filter (fun i ↦ Function.extend s x (0 : Fin n → α) i ≠ 0) ⊆
      Finset.univ.image s := fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_cases him : ∃ j : Fin k, s j = i
    · obtain ⟨j, rfl⟩ := him; exact Finset.mem_image_of_mem s (Finset.mem_univ j)
    · exact absurd (Function.extend_apply' x (0 : Fin n → α) i him) hi
  exact (supportCard_def _).trans_le
    ((Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (Fintype.card_fin k)))

/-- The pointwise sparse approximation error `inf { N (A *ᵥ x - b) | x ∈ X, |supp x| ≤ k }`. -/
noncomputable def appAt {m n : ℕ} (X : Set (Fin n → ℝ)) (k : ℕ)
    (N : (Fin m → ℝ) → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ x ∈ X, supportCard x ≤ k ∧ r = N (A *ᵥ x - b)}
/-- The worst-case sparse approximation error `app_{X, k, N}(A)`. -/
noncomputable def app {m n : ℕ} (X : Set (Fin n → ℝ)) (k : ℕ)
    (N : (Fin m → ℝ) → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ b ∈ (fun x ↦ A *ᵥ x) '' X, r = appAt X k N A b}
/-- The pointwise approximation error using a fixed `m × k` matrix `D`. -/
noncomputable def submatrixAppAt {m k : ℕ} (X : Set (Fin k → ℝ))
    (N : (Fin m → ℝ) → ℝ) (D : Matrix (Fin m) (Fin k) ℝ) (b : Fin m → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ x ∈ X, r = N (D *ᵥ x - b)}
/-- The worst-case approximation error over `b ∈ T` using a fixed `m × k` matrix `D`. -/
noncomputable def submatrixApp {m k : ℕ} (T : Set (Fin m → ℝ)) (X : Set (Fin k → ℝ))
    (N : (Fin m → ℝ) → ℝ) (D : Matrix (Fin m) (Fin k) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ b ∈ T, r = submatrixAppAt X N D b}

lemma appAt_def {m n : ℕ} (X : Set (Fin n → ℝ)) (k : ℕ)
    (N : (Fin m → ℝ) → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    appAt X k N A b = sInf {r : ℝ | ∃ x ∈ X, supportCard x ≤ k ∧ r = N (A *ᵥ x - b)} := Eq.refl _
lemma app_def {m n : ℕ} (X : Set (Fin n → ℝ)) (k : ℕ)
    (N : (Fin m → ℝ) → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    app X k N A = sSup {r : ℝ | ∃ b ∈ (fun x ↦ A *ᵥ x) '' X, r = appAt X k N A b} := Eq.refl _
lemma submatrixAppAt_def {m k : ℕ} (X : Set (Fin k → ℝ))
    (N : (Fin m → ℝ) → ℝ) (D : Matrix (Fin m) (Fin k) ℝ) (b : Fin m → ℝ) :
    submatrixAppAt X N D b = sInf {r : ℝ | ∃ x ∈ X, r = N (D *ᵥ x - b)} := Eq.refl _
lemma submatrixApp_def {m k : ℕ} (T : Set (Fin m → ℝ)) (X : Set (Fin k → ℝ))
    (N : (Fin m → ℝ) → ℝ) (D : Matrix (Fin m) (Fin k) ℝ) :
    submatrixApp T X N D = sSup {r : ℝ | ∃ b ∈ T, r = submatrixAppAt X N D b} := Eq.refl _

/-- The `ℓ_∞` norm on `Fin m → ℝ`, matching Mathlib's product norm `‖v‖`. -/
@[expose] def linfNorm {m : ℕ} (v : Fin m → ℝ) : ℝ := ‖v‖

lemma linfNorm_def {m : ℕ} (v : Fin m → ℝ) : linfNorm v = ‖v‖ := Eq.refl _
lemma linfNorm_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ linfNorm v := norm_nonneg v
lemma linfNorm_le_iff {m : ℕ} {v : Fin m → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    linfNorm v ≤ r ↔ ∀ i, |v i| ≤ r := by
  rw [linfNorm_def, pi_norm_le_iff_of_nonneg hr]; simp only [Real.norm_eq_abs]
lemma abs_apply_le_linfNorm {m : ℕ} (v : Fin m → ℝ) (i : Fin m) : |v i| ≤ linfNorm v := by
  simpa [linfNorm, Real.norm_eq_abs] using norm_le_pi_norm v i
@[simp] lemma linfNorm_zero {m : ℕ} : linfNorm (0 : Fin m → ℝ) = 0 := norm_zero
@[simp] lemma linfNorm_neg {m : ℕ} (v : Fin m → ℝ) : linfNorm (-v) = linfNorm v := norm_neg v
lemma linfNorm_add_le {m : ℕ} (u v : Fin m → ℝ) :
    linfNorm (u + v) ≤ linfNorm u + linfNorm v := norm_add_le u v
lemma linfNorm_smul {m : ℕ} (c : ℝ) (v : Fin m → ℝ) :
    linfNorm (c • v) = |c| * linfNorm v := by simp [linfNorm, norm_smul, Real.norm_eq_abs]
@[simp] lemma linfNorm_eq_zero_iff {m : ℕ} {v : Fin m → ℝ} : linfNorm v = 0 ↔ v = 0 := norm_eq_zero

private lemma mulVec_extend {m k n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (s : Fin k ↪ Fin n) (x : Fin k → ℝ) :
    A *ᵥ Function.extend s x (0 : Fin n → ℝ) = A.submatrix id s *ᵥ x := by
  classical
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
  rw [← Finset.sum_subset (s₁ := Finset.univ.image s) (Finset.subset_univ _)]
  · rw [Finset.sum_image (fun a _ b _ h ↦ s.injective h)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [s.injective.extend_apply]
  · intro j _ hj
    have hnot : ¬ ∃ l : Fin k, s l = j := fun ⟨l, hl⟩ ↦
      hj (hl ▸ Finset.mem_image_of_mem s (Finset.mem_univ l))
    rw [Function.extend_apply' x (0 : Fin n → ℝ) j hnot, Pi.zero_apply, mul_zero]

private lemma extend_intVecCast {k n : ℕ} (s : Fin k ↪ Fin n) (x : Fin k → ℤ) :
    Function.extend s (intVecCast x) (0 : Fin n → ℝ) =
      intVecCast (Function.extend s x (0 : Fin n → ℤ)) := by
  classical
  ext i; by_cases hi : ∃ j : Fin k, s j = i
  · obtain ⟨j, rfl⟩ := hi; simp only [intVecCast_apply, s.injective.extend_apply]
  · simp only [intVecCast_apply, Function.extend_apply' _ _ i hi, Pi.zero_apply, Int.cast_zero]

private lemma extend_natVecCast {k n : ℕ} (s : Fin k ↪ Fin n) (x : Fin k → ℕ) :
    Function.extend s (natVecCast x) (0 : Fin n → ℝ) =
      natVecCast (Function.extend s x (0 : Fin n → ℕ)) := by
  classical
  ext i; by_cases hi : ∃ j : Fin k, s j = i
  · obtain ⟨j, rfl⟩ := hi; simp only [natVecCast_apply, s.injective.extend_apply]
  · simp only [natVecCast_apply, Function.extend_apply' _ _ i hi, Pi.zero_apply, Nat.cast_zero]

/-- Pointwise comparison between `k`-sparse lattice approximation and fixed-submatrix
approximation. -/
lemma appAt_le_submatrixAppAt_int {m k n : ℕ} (N : (Fin m → ℝ) → ℝ)
    (hN : ∀ v, 0 ≤ N v) (A : Matrix (Fin m) (Fin n) ℝ) (s : Fin k ↪ Fin n) (b : Fin m → ℝ) :
    appAt (Set.range intVecCast) k N A b ≤
      submatrixAppAt (Set.range intVecCast) N (A.submatrix id s) b := by
  refine csInf_le_csInf ⟨0, fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ hN _⟩
    ⟨N (A.submatrix id s *ᵥ 0 - b), ⟨0, ⟨0, intVecCast_zero⟩, rfl⟩⟩ ?_
  rintro r ⟨x, ⟨z, rfl⟩, rfl⟩
  exact ⟨Function.extend s (intVecCast z) (0 : Fin n → ℝ),
    ⟨Function.extend s z (0 : Fin n → ℤ), (extend_intVecCast s z).symm⟩,
    supportCard_extend_le s _, by rw [mulVec_extend]⟩

/-- Pointwise comparison between `k`-sparse semigroup approximation and fixed-submatrix
approximation. -/
lemma appAt_le_submatrixAppAt_nat {m k n : ℕ} (N : (Fin m → ℝ) → ℝ)
    (hN : ∀ v, 0 ≤ N v) (A : Matrix (Fin m) (Fin n) ℝ) (s : Fin k ↪ Fin n) (b : Fin m → ℝ) :
    appAt (Set.range natVecCast) k N A b ≤
      submatrixAppAt (Set.range natVecCast) N (A.submatrix id s) b := by
  refine csInf_le_csInf ⟨0, fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ hN _⟩
    ⟨N (A.submatrix id s *ᵥ 0 - b), ⟨0, ⟨0, natVecCast_zero⟩, rfl⟩⟩ ?_
  rintro r ⟨x, ⟨z, rfl⟩, rfl⟩
  exact ⟨Function.extend s (natVecCast z) (0 : Fin n → ℝ),
    ⟨Function.extend s z (0 : Fin n → ℕ), (extend_natVecCast s z).symm⟩,
    supportCard_extend_le s _, by rw [mulVec_extend]⟩

/-- Worst-case comparison between `app` over `ℤⁿ` and `submatrixApp` for a fixed `m × k` column
submatrix, assuming a uniform upper bound on the submatrix approximation errors. -/
theorem app_le_submatrixApp_int {m k n : ℕ} (N : (Fin m → ℝ) → ℝ)
    (hN : ∀ v, 0 ≤ N v) (A : Matrix (Fin m) (Fin n) ℝ) (s : Fin k ↪ Fin n)
    (hBdd : BddAbove {r : ℝ | ∃ b ∈ (fun x ↦ A *ᵥ x) '' Set.range intVecCast,
      r = submatrixAppAt (Set.range intVecCast) N (A.submatrix id s) b}) :
    app (Set.range intVecCast) k N A ≤
      submatrixApp ((fun x ↦ A *ᵥ x) '' Set.range intVecCast)
        (Set.range intVecCast) N (A.submatrix id s) :=
  csSup_le ⟨appAt (Set.range intVecCast) k N A 0,
    ⟨0, ⟨0, ⟨0, intVecCast_zero⟩, mulVec_zero _⟩, rfl⟩⟩ fun _ ⟨b, hb, hr⟩ ↦
      hr ▸ (appAt_le_submatrixAppAt_int N hN A s b).trans (le_csSup hBdd ⟨b, hb, rfl⟩)

/-- Worst-case comparison between `app` over `ℕⁿ` and `submatrixApp` for a fixed `m × k` column
submatrix, assuming a uniform upper bound on the submatrix approximation errors. -/
theorem app_le_submatrixApp_nat {m k n : ℕ} (N : (Fin m → ℝ) → ℝ)
    (hN : ∀ v, 0 ≤ N v) (A : Matrix (Fin m) (Fin n) ℝ) (s : Fin k ↪ Fin n)
    (hBdd : BddAbove {r : ℝ | ∃ b ∈ (fun x ↦ A *ᵥ x) '' Set.range natVecCast,
      r = submatrixAppAt (Set.range natVecCast) N (A.submatrix id s) b}) :
    app (Set.range natVecCast) k N A ≤
      submatrixApp ((fun x ↦ A *ᵥ x) '' Set.range natVecCast)
        (Set.range natVecCast) N (A.submatrix id s) :=
  csSup_le ⟨appAt (Set.range natVecCast) k N A 0,
    ⟨0, ⟨0, ⟨0, natVecCast_zero⟩, mulVec_zero _⟩, rfl⟩⟩ fun _ ⟨b, hb, hr⟩ ↦
      hr ▸ (appAt_le_submatrixAppAt_nat N hN A s b).trans (le_csSup hBdd ⟨b, hb, rfl⟩)

end GeneralApp

/-! ### 4. Symmetric parallelepiped $P(\mathbf{B})$ and gauge norm $\|\cdot\|_{P(\mathbf{B})}$ -/

section Parallelepiped

private lemma inv_mulVec_mulVec {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : IsUnit B.det) (v : Fin m → ℝ) : B⁻¹ *ᵥ (B *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hB, Matrix.one_mulVec]
private lemma mulVec_inv_mulVec {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : IsUnit B.det) (v : Fin m → ℝ) : B *ᵥ (B⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB, Matrix.one_mulVec]

/-- The symmetric parallelepiped `P(B) = B · [-1, 1]^m ⊆ ℝ^m` spanned by the columns of `B`. -/
def parallelepiped {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) : Set (Fin m → ℝ) :=
  (fun y ↦ B *ᵥ y) '' Set.pi Set.univ (fun _ ↦ Set.Icc (-1 : ℝ) 1)
/-- The norm `‖v‖_{P(B)}` induced as the Minkowski gauge of the symmetric parallelepiped `P(B)`. -/
noncomputable def parallelepipedNorm {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
    (v : Fin m → ℝ) : ℝ := gauge (parallelepiped B) v

lemma parallelepiped_def {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    parallelepiped B = (fun y ↦ B *ᵥ y) '' Set.pi Set.univ (fun _ ↦ Set.Icc (-1 : ℝ) 1) :=
  Eq.refl _
lemma parallelepipedNorm_def {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) :
    parallelepipedNorm B v = gauge (parallelepiped B) v := Eq.refl _

lemma mem_parallelepiped_iff {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : B.det ≠ 0) (v : Fin m → ℝ) : v ∈ parallelepiped B ↔ ‖B⁻¹ *ᵥ v‖ ≤ 1 := by
  have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [inv_mulVec_mulVec hunit, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; rw [Real.norm_eq_abs, abs_le]; exact hy i (Set.mem_univ i)
  · intro hv
    refine ⟨B⁻¹ *ᵥ v, fun i _ ↦ ?_, mulVec_inv_mulVec hunit v⟩
    have hi := (norm_le_pi_norm (B⁻¹ *ᵥ v) i).trans hv
    rwa [Real.norm_eq_abs, abs_le] at hi

/-- For an invertible matrix `B`, the gauge norm `‖v‖_{P(B)}` equals `‖B⁻¹ *ᵥ v‖_∞`. -/
theorem parallelepipedNorm_eq_norm_inv_mulVec {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : B.det ≠ 0) (v : Fin m → ℝ) : parallelepipedNorm B v = ‖B⁻¹ *ᵥ v‖ := by
  rw [parallelepipedNorm_def, gauge_def']
  have hset : {r ∈ Set.Ioi (0 : ℝ) | r⁻¹ • v ∈ parallelepiped B} =
      {r : ℝ | 0 < r ∧ ‖B⁻¹ *ᵥ v‖ ≤ r} := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, mem_parallelepiped_iff hB]
    refine and_congr_right fun hr ↦ ?_
    rw [Matrix.mulVec_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr,
      inv_mul_le_iff₀ hr, mul_one]
  rw [hset]
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
    (le_csInf ⟨‖B⁻¹ *ᵥ v‖ + 1, by linarith [norm_nonneg (B⁻¹ *ᵥ v)], by linarith⟩ fun _ hr ↦ hr.2)
  have hle : sInf {r : ℝ | 0 < r ∧ ‖B⁻¹ *ᵥ v‖ ≤ r} ≤ ‖B⁻¹ *ᵥ v‖ + ε / 2 :=
    csInf_le ⟨0, fun r hr ↦ hr.1.le⟩ ⟨by linarith [norm_nonneg (B⁻¹ *ᵥ v)], by linarith⟩
  linarith

lemma parallelepipedNorm_nonneg {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) :
    0 ≤ parallelepipedNorm B v := gauge_nonneg v
@[simp] lemma parallelepipedNorm_zero {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    parallelepipedNorm B 0 = 0 := gauge_zero
lemma parallelepipedNorm_neg {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : B.det ≠ 0) (v : Fin m → ℝ) : parallelepipedNorm B (-v) = parallelepipedNorm B v := by
  rw [parallelepipedNorm_eq_norm_inv_mulVec hB, parallelepipedNorm_eq_norm_inv_mulVec hB,
    Matrix.mulVec_neg, norm_neg]
lemma parallelepipedNorm_add_le {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : B.det ≠ 0) (u v : Fin m → ℝ) :
    parallelepipedNorm B (u + v) ≤ parallelepipedNorm B u + parallelepipedNorm B v := by
  rw [parallelepipedNorm_eq_norm_inv_mulVec hB, parallelepipedNorm_eq_norm_inv_mulVec hB,
    parallelepipedNorm_eq_norm_inv_mulVec hB, Matrix.mulVec_add]
  exact norm_add_le _ _
lemma parallelepipedNorm_sub_le {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : B.det ≠ 0) (u v : Fin m → ℝ) :
    parallelepipedNorm B (u - v) ≤ parallelepipedNorm B u + parallelepipedNorm B v := by
  rw [sub_eq_add_neg]
  exact (parallelepipedNorm_add_le hB u (-v)).trans_eq (by rw [parallelepipedNorm_neg hB])
lemma parallelepipedNorm_smul {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : B.det ≠ 0) (c : ℝ) (v : Fin m → ℝ) :
    parallelepipedNorm B (c • v) = |c| * parallelepipedNorm B v := by
  rw [parallelepipedNorm_eq_norm_inv_mulVec hB, parallelepipedNorm_eq_norm_inv_mulVec hB,
    Matrix.mulVec_smul, norm_smul, Real.norm_eq_abs]
lemma parallelepipedNorm_eq_zero_iff {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : B.det ≠ 0) {v : Fin m → ℝ} : parallelepipedNorm B v = 0 ↔ v = 0 := by
  rw [parallelepipedNorm_eq_norm_inv_mulVec hB, norm_eq_zero]
  have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  exact ⟨fun h ↦ by simpa [mulVec_inv_mulVec hunit] using congrArg (B *ᵥ ·) h,
    fun h ↦ by simp [h]⟩

/-- Every column of an invertible matrix `B` has `P(B)`-norm equal to `1`. -/
lemma parallelepipedNorm_col_eq_one {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : B.det ≠ 0) (j : Fin m) : parallelepipedNorm B (B.col j) = 1 := by
  have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  rw [parallelepipedNorm_eq_norm_inv_mulVec hB]
  have hcol : B⁻¹ *ᵥ B.col j = Pi.single j (1 : ℝ) := by
    ext i
    have hmul := congr_fun (congr_fun (Matrix.nonsing_inv_mul B hunit) i) j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply, Matrix.one_apply,
      Pi.single_apply, eq_comm] using hmul
  rw [hcol, Pi.norm_single, norm_one]

@[simp] lemma parallelepipedNorm_one {m : ℕ} (v : Fin m → ℝ) :
    parallelepipedNorm (1 : Matrix (Fin m) (Fin m) ℝ) v = ‖v‖ := by
  have hdet : (1 : Matrix (Fin m) (Fin m) ℝ).det ≠ 0 := by simp
  have hinv : (1 : Matrix (Fin m) (Fin m) ℝ)⁻¹ = 1 := by simp
  rw [parallelepipedNorm_eq_norm_inv_mulVec hdet, hinv, Matrix.one_mulVec]

lemma parallelepipedNorm_fin_one {B : Matrix (Fin 1) (Fin 1) ℝ} (hB : 0 < B 0 0)
    (v : Fin 1 → ℝ) : parallelepipedNorm B v = |v 0| / B 0 0 := by
  have hdet : B.det ≠ 0 := by rw [Matrix.det_fin_one]; exact hB.ne'
  rw [parallelepipedNorm_eq_norm_inv_mulVec hdet]
  have hinv : (B⁻¹ *ᵥ v) 0 = v 0 / B 0 0 := by
    have hmul := congr_fun (mulVec_inv_mulVec (isUnit_iff_ne_zero.mpr hdet) v) 0
    have hmul' : B 0 0 * (B⁻¹ *ᵥ v) 0 = v 0 := by
      simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_one] using hmul
    rwa [eq_div_iff hB.ne', mul_comm]
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (div_nonneg (abs_nonneg _) hB.le)]
    intro i; obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [Real.norm_eq_abs, hinv, abs_div, abs_of_pos hB]
  · have h0 := norm_le_pi_norm (B⁻¹ *ᵥ v) 0
    rwa [Real.norm_eq_abs, hinv, abs_div, abs_of_pos hB] at h0

/-- A vector `v` lies in the topological interior of `P(B)` if and only if `‖B⁻¹ *ᵥ v‖ < 1`. -/
theorem mem_interior_parallelepiped_iff {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : B.det ≠ 0) (v : Fin m → ℝ) : v ∈ interior (parallelepiped B) ↔ ‖B⁻¹ *ᵥ v‖ < 1 := by
  have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  let e : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) :=
    LinearEquiv.ofLinearMap B.mulVecLin B⁻¹.mulVecLin
      (LinearMap.ext fun w ↦ mulVec_inv_mulVec hunit w)
      (LinearMap.ext fun w ↦ inv_mulVec_mulVec hunit w)
  let h : (Fin m → ℝ) ≃ₜ (Fin m → ℝ) := e.toContinuousLinearEquiv.toHomeomorph
  have himg : parallelepiped B = h '' Set.pi Set.univ (fun _ ↦ Set.Icc (-1 : ℝ) 1) := rfl
  rw [himg, ← h.image_interior]
  have hint : interior (Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (-1 : ℝ) 1)) =
      Set.pi Set.univ (fun _ : Fin m ↦ Set.Ioo (-1 : ℝ) 1) := by
    rw [interior_pi_set Set.finite_univ]; ext y; simp [interior_Icc]
  rw [hint]
  have hmem : (v ∈ h '' Set.pi Set.univ (fun _ : Fin m ↦ Set.Ioo (-1 : ℝ) 1)) ↔
      B⁻¹ *ᵥ v ∈ Set.pi Set.univ (fun _ : Fin m ↦ Set.Ioo (-1 : ℝ) 1) := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hhy : h y = B *ᵥ y := rfl
      rw [hhy, inv_mulVec_mulVec hunit]; exact hy
    · exact fun hv ↦ ⟨B⁻¹ *ᵥ v, hv, mulVec_inv_mulVec hunit v⟩
  rw [hmem]
  constructor
  · intro hv
    by_cases hm : m = 0
    · subst hm; rw [Subsingleton.elim (B⁻¹ *ᵥ v) 0, norm_zero]; exact zero_lt_one
    · have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
      rw [pi_norm_lt_iff zero_lt_one]
      intro i; rw [Real.norm_eq_abs, abs_lt]; exact hv i (Set.mem_univ i)
  · intro hv i _
    have hi := (norm_le_pi_norm (B⁻¹ *ᵥ v) i).trans_lt hv
    rwa [Real.norm_eq_abs, abs_lt] at hi

end Parallelepiped

/-! ### 5. One-dimensional and multi-dimensional semigroup approximation parameters -/

section Semigroup1D

/-- Pointwise 1D semigroup approximation error of `b` by `a` with support cardinality `≤ k`. -/
noncomputable def app1DAt {n : ℕ} (k : ℕ) (a : Fin n → ℝ) (b : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ x : Fin n → ℕ, supportCard x ≤ k ∧ r = |∑ i, (x i : ℝ) * a i - b|}
/-- Worst-case 1D semigroup approximation error `app_k(a)` over `b ∈ aᵀ · ℤ≥0ⁿ`. -/
noncomputable def app1D {n : ℕ} (k : ℕ) (a : Fin n → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ b ∈ realSemigroup1D a, r = app1DAt k a b}
/-- Pointwise refined 1D semigroup approximation error `app_{a_1, k}(a, b)`, restricting the
non-first support `|supp(x) \ {0}| ≤ k - 1`. -/
noncomputable def app1DBasisAt {n : ℕ} (k : ℕ) (a : Fin n → ℝ) (b : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ x : Fin n → ℕ,
    (Finset.univ.filter fun i : Fin n ↦ i.val ≠ 0 ∧ x i ≠ 0).card ≤ k - 1 ∧
      r = |∑ i, (x i : ℝ) * a i - b|}
/-- Worst-case refined 1D semigroup approximation error `app_{a_1, k}(a)`. -/
noncomputable def app1DBasis {n : ℕ} (k : ℕ) (a : Fin n → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ b ∈ realSemigroup1D a, r = app1DBasisAt k a b}

lemma app1DAt_def {n : ℕ} (k : ℕ) (a : Fin n → ℝ) (b : ℝ) :
    app1DAt k a b =
      sInf {r : ℝ | ∃ x : Fin n → ℕ, supportCard x ≤ k ∧ r = |∑ i, (x i : ℝ) * a i - b|} :=
  Eq.refl _
lemma app1D_def {n : ℕ} (k : ℕ) (a : Fin n → ℝ) :
    app1D k a = sSup {r : ℝ | ∃ b ∈ realSemigroup1D a, r = app1DAt k a b} := Eq.refl _
lemma app1DBasisAt_def {n : ℕ} (k : ℕ) (a : Fin n → ℝ) (b : ℝ) :
    app1DBasisAt k a b =
      sInf {r : ℝ | ∃ x : Fin n → ℕ,
        (Finset.univ.filter fun i : Fin n ↦ i.val ≠ 0 ∧ x i ≠ 0).card ≤ k - 1 ∧
          r = |∑ i, (x i : ℝ) * a i - b|} := Eq.refl _
lemma app1DBasis_def {n : ℕ} (k : ℕ) (a : Fin n → ℝ) :
    app1DBasis k a = sSup {r : ℝ | ∃ b ∈ realSemigroup1D a, r = app1DBasisAt k a b} := Eq.refl _

lemma app1DAt_nonneg {n : ℕ} (k : ℕ) (a : Fin n → ℝ) (b : ℝ) : 0 ≤ app1DAt k a b :=
  Real.sInf_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _
lemma app1DBasisAt_nonneg {n : ℕ} (k : ℕ) (a : Fin n → ℝ) (b : ℝ) : 0 ≤ app1DBasisAt k a b :=
  Real.sInf_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _

lemma app1DAt_le_of_exists {n : ℕ} {k : ℕ} {a : Fin n → ℝ} {b M : ℝ}
    (h : ∃ x : Fin n → ℕ, supportCard x ≤ k ∧ |∑ i, (x i : ℝ) * a i - b| ≤ M) :
    app1DAt k a b ≤ M := by
  obtain ⟨x, hx, hM⟩ := h
  have hbdd : BddBelow {r : ℝ | ∃ x : Fin n → ℕ,
      supportCard x ≤ k ∧ r = |∑ i, (x i : ℝ) * a i - b|} :=
    ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _⟩
  exact (csInf_le hbdd ⟨x, hx, rfl⟩).trans hM

lemma app1DBasisAt_le_of_exists {n : ℕ} {k : ℕ} {a : Fin n → ℝ} {b M : ℝ}
    (h : ∃ x : Fin n → ℕ,
      (Finset.univ.filter fun i : Fin n ↦ i.val ≠ 0 ∧ x i ≠ 0).card ≤ k - 1 ∧
        |∑ i, (x i : ℝ) * a i - b| ≤ M) : app1DBasisAt k a b ≤ M := by
  obtain ⟨x, hx, hM⟩ := h
  have hbdd : BddBelow {r : ℝ | ∃ x : Fin n → ℕ,
      (Finset.univ.filter fun i : Fin n ↦ i.val ≠ 0 ∧ x i ≠ 0).card ≤ k - 1 ∧
        r = |∑ i, (x i : ℝ) * a i - b|} :=
    ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _⟩
  exact (csInf_le hbdd ⟨x, hx, rfl⟩).trans hM

/-- For `1 ≤ k`, `app1DAt k a b ≤ app1DBasisAt k a b`. -/
lemma app1DAt_le_app1DBasisAt {n : ℕ} {k : ℕ} (hk : 1 ≤ k) (a : Fin n → ℝ) (b : ℝ) :
    app1DAt k a b ≤ app1DBasisAt k a b := by
  refine csInf_le_csInf ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _⟩
    ⟨|∑ i : Fin n, ((0 : Fin n → ℕ) i : ℝ) * a i - b|, ⟨0, by simp, rfl⟩⟩ ?_
  rintro r ⟨x, hx, rfl⟩
  refine ⟨x, ?_, rfl⟩
  classical
  have hsub : Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0) ⊆
      Finset.univ.filter (fun i : Fin n ↦ i.val = 0) ∪
        Finset.univ.filter (fun i : Fin n ↦ i.val ≠ 0 ∧ x i ≠ 0) := fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_cases h0 : i.val = 0
    · exact Finset.mem_union_left _ (by simp [h0])
    · exact Finset.mem_union_right _ (by simp [h0, hi])
  have hzero : (Finset.univ.filter fun i : Fin n ↦ i.val = 0).card ≤ 1 :=
    Finset.card_le_one.mpr fun i hi j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact Fin.ext (hi.trans hj.symm)
  calc supportCard x
      = (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).card := supportCard_def x
    _ ≤ (Finset.univ.filter fun i : Fin n ↦ i.val = 0).card +
          (Finset.univ.filter fun i : Fin n ↦ i.val ≠ 0 ∧ x i ≠ 0).card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    _ ≤ 1 + (k - 1) := Nat.add_le_add hzero hx
    _ = k := by omega

private lemma round_nonneg_of_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ round t := by
  rw [round_eq]; exact Int.floor_nonneg.mpr (by linarith)

/-- Every target `b ∈ realSemigroup1D a` can be approximated within `a 0 / 2` using only `a 0`. -/
theorem app1DBasisAt_le_half {n : ℕ} (hn : 0 < n) {k : ℕ} {a : Fin n → ℝ}
    (ha0 : 0 < a ⟨0, hn⟩) (ha : ∀ i, 0 ≤ a i) {b : ℝ} (hb : b ∈ realSemigroup1D a) :
    app1DBasisAt k a b ≤ a ⟨0, hn⟩ / 2 := by
  obtain ⟨y, rfl⟩ := hb
  have hb_nonneg : 0 ≤ ∑ i : Fin n, (y i : ℝ) * a i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (ha i)
  set t : ℝ := (∑ i : Fin n, (y i : ℝ) * a i) / a ⟨0, hn⟩
  set q : ℕ := (round t).toNat
  have hq : (q : ℝ) = (round t : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (round_nonneg_of_nonneg (div_nonneg hb_nonneg ha0.le))
  let x : Fin n → ℕ := Function.update 0 ⟨0, hn⟩ q
  refine app1DBasisAt_le_of_exists ⟨x, ?_, ?_⟩
  · have hfilt : (Finset.univ.filter fun i : Fin n ↦ i.val ≠ 0 ∧ x i ≠ 0) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_and]
      intro hi
      have hne : i ≠ ⟨0, hn⟩ := fun h ↦ hi (by simp [h])
      simp [x, hne]
    simp [hfilt]
  · have hsum : ∑ i : Fin n, (x i : ℝ) * a i = (q : ℝ) * a ⟨0, hn⟩ := by
      rw [Finset.sum_eq_single ⟨0, hn⟩]
      · simp [x]
      · intro i _ hi; simp [x, Function.update_of_ne hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, hq]
    have hrew : (round t : ℝ) * a ⟨0, hn⟩ - ∑ i : Fin n, (y i : ℝ) * a i =
        a ⟨0, hn⟩ * ((round t : ℝ) - t) := by
      have hmul : a ⟨0, hn⟩ * t = ∑ i : Fin n, (y i : ℝ) * a i := mul_div_cancel₀ _ ha0.ne'
      linarith
    rw [hrew, abs_mul, abs_of_pos ha0, abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left (abs_sub_round t) ha0.le).trans_eq (by ring)

/-- When `1 ≤ k`, `0 < a 0`, and all entries of `a` are non-negative,
`app1D k a ≤ app1DBasis k a`. -/
theorem app1D_le_app1DBasis {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : 1 ≤ k)
    {a : Fin n → ℝ} (ha0 : 0 < a ⟨0, hn⟩) (ha : ∀ i, 0 ≤ a i) :
    app1D k a ≤ app1DBasis k a := by
  have hBdd : BddAbove {r : ℝ | ∃ b ∈ realSemigroup1D a, r = app1DBasisAt k a b} :=
    ⟨a ⟨0, hn⟩ / 2, fun _ ⟨_, hb, hr⟩ ↦ hr ▸ app1DBasisAt_le_half hn ha0 ha hb⟩
  exact csSup_le ⟨app1DAt k a 0, ⟨0, zero_mem_realSemigroup1D a, rfl⟩⟩ fun _ ⟨b, hb, hr⟩ ↦
    hr ▸ (app1DAt_le_app1DBasisAt hk a b).trans (le_csSup hBdd ⟨b, hb, rfl⟩)

lemma app1DBasis_le_of_forall {n : ℕ} {k : ℕ} {a : Fin n → ℝ} {M : ℝ}
    (h : ∀ b ∈ realSemigroup1D a, app1DBasisAt k a b ≤ M) : app1DBasis k a ≤ M :=
  csSup_le ⟨app1DBasisAt k a 0, ⟨0, zero_mem_realSemigroup1D a, rfl⟩⟩
    fun _ ⟨b, hb, hr⟩ ↦ hr ▸ h b hb

lemma app1D_le_of_forall {n : ℕ} {k : ℕ} {a : Fin n → ℝ} {M : ℝ}
    (h : ∀ b ∈ realSemigroup1D a, app1DAt k a b ≤ M) : app1D k a ≤ M :=
  csSup_le ⟨app1DAt k a 0, ⟨0, zero_mem_realSemigroup1D a, rfl⟩⟩
    fun _ ⟨b, hb, hr⟩ ↦ hr ▸ h b hb

lemma le_app1D_of_exists {n : ℕ} {k : ℕ} {a : Fin n → ℝ} {M : ℝ}
    (hBdd : BddAbove {r : ℝ | ∃ b ∈ realSemigroup1D a, r = app1DAt k a b})
    (h : ∃ b ∈ realSemigroup1D a, M ≤ app1DAt k a b) : M ≤ app1D k a := by
  obtain ⟨b, hb, hM⟩ := h; exact hM.trans (le_csSup hBdd ⟨b, hb, rfl⟩)

lemma app1D_nonneg {n : ℕ} (k : ℕ) (a : Fin n → ℝ)
    (hBdd : BddAbove {r : ℝ | ∃ b ∈ realSemigroup1D a, r = app1DAt k a b}) : 0 ≤ app1D k a :=
  le_app1D_of_exists hBdd ⟨0, zero_mem_realSemigroup1D a, app1DAt_nonneg k a 0⟩

lemma app1DBasis_nonneg {n : ℕ} (k : ℕ) (a : Fin n → ℝ)
    (hBdd : BddAbove {r : ℝ | ∃ b ∈ realSemigroup1D a, r = app1DBasisAt k a b}) :
    0 ≤ app1DBasis k a :=
  (app1DBasisAt_nonneg k a 0).trans (le_csSup hBdd ⟨0, zero_mem_realSemigroup1D a, rfl⟩)

/-- Scaling the generator vector `a` by a positive scalar `κ > 0` scales `app1D k a` by `κ`. -/
theorem app1D_smul_pos {n : ℕ} (k : ℕ) (a : Fin n → ℝ) {κ : ℝ} (hκ : 0 < κ) :
    app1D k (fun i ↦ κ * a i) = κ * app1D k a := by
  have hat : ∀ b : ℝ, app1DAt k (fun i ↦ κ * a i) (κ * b) = κ * app1DAt k a b := fun b ↦ by
    have hset : {r : ℝ | ∃ x : Fin n → ℕ, supportCard x ≤ k ∧
        r = |∑ i, (x i : ℝ) * (κ * a i) - κ * b|} =
        κ • {r : ℝ | ∃ x : Fin n → ℕ, supportCard x ≤ k ∧
          r = |∑ i, (x i : ℝ) * a i - b|} := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul]
      have hscale : ∀ x : Fin n → ℕ,
          |∑ i, (x i : ℝ) * (κ * a i) - κ * b| = κ * |∑ i, (x i : ℝ) * a i - b| := fun x ↦ by
        have hsum : ∑ i, (x i : ℝ) * (κ * a i) - κ * b = κ * (∑ i, (x i : ℝ) * a i - b) := by
          rw [mul_sub, Finset.mul_sum]; congr 1
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hsum, abs_mul, abs_of_pos hκ]
      exact ⟨fun ⟨x, hx, hr⟩ ↦ ⟨|∑ i, (x i : ℝ) * a i - b|, ⟨x, hx, rfl⟩, (hr ▸ hscale x).symm⟩,
        fun ⟨_, ⟨x, hx, rfl⟩, hr⟩ ↦ ⟨x, hx, hr ▸ (hscale x).symm⟩⟩
    rw [app1DAt_def, app1DAt_def, hset, Real.sInf_smul_of_nonneg hκ.le, smul_eq_mul]
  have hsem : realSemigroup1D (fun i ↦ κ * a i) = (fun t ↦ κ * t) '' realSemigroup1D a := by
    ext b; simp only [mem_realSemigroup1D, Set.mem_image]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨∑ i, (x i : ℝ) * a i, ⟨x, rfl⟩,
      hx ▸ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring⟩,
      fun ⟨_, ⟨x, rfl⟩, hb⟩ ↦ ⟨x,
        hb ▸ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring⟩⟩
  have hset_sup : {r : ℝ | ∃ b ∈ realSemigroup1D (fun i ↦ κ * a i),
      r = app1DAt k (fun i ↦ κ * a i) b} =
      κ • {r : ℝ | ∃ b ∈ realSemigroup1D a, r = app1DAt k a b} := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul, hsem, Set.mem_image]
    exact ⟨fun ⟨_, ⟨b, hb, rfl⟩, hr⟩ ↦ ⟨app1DAt k a b, ⟨b, hb, rfl⟩, (hr ▸ hat b).symm⟩,
      fun ⟨_, ⟨b, hb, rfl⟩, hr⟩ ↦ ⟨κ * b, ⟨b, hb, rfl⟩, hr ▸ (hat b).symm⟩⟩
  rw [app1D_def, app1D_def, hset_sup, Real.sSup_smul_of_nonneg hκ.le, smul_eq_mul]

end Semigroup1D

section SemigroupMD

/-- The leading `m × m` submatrix `B = (a_1, ..., a_m)` of an `m × n` integer matrix `A`. -/
@[expose] def leadingSubmatrix {m n : ℕ} (hmn : m ≤ n) (A : Matrix (Fin m) (Fin n) ℤ) :
    Matrix (Fin m) (Fin m) ℤ := A.submatrix id (Fin.castLE hmn)

lemma leadingSubmatrix_def {m n : ℕ} (hmn : m ≤ n) (A : Matrix (Fin m) (Fin n) ℤ) :
    leadingSubmatrix hmn A = A.submatrix id (Fin.castLE hmn) := Eq.refl _
@[simp] lemma leadingSubmatrix_apply {m n : ℕ} (hmn : m ≤ n) (A : Matrix (Fin m) (Fin n) ℤ)
    (i j : Fin m) : leadingSubmatrix hmn A i j = A i (Fin.castLE hmn j) := Eq.refl _

/-- The column-norm parameter `μ = max_{i ∈ [n]} ‖a_i‖_{P(B)}` for the leading `m × m`
submatrix `B` of `A`. -/
noncomputable def colMaxNorm {m n : ℕ} (hmn : m ≤ n) (A : Matrix (Fin m) (Fin n) ℤ) : ℝ :=
  sSup (Set.range fun i : Fin n ↦
    parallelepipedNorm (intMatCast (leadingSubmatrix hmn A)) (realCol A i))

lemma colMaxNorm_def {m n : ℕ} (hmn : m ≤ n) (A : Matrix (Fin m) (Fin n) ℤ) :
    colMaxNorm hmn A = sSup (Set.range fun i : Fin n ↦
      parallelepipedNorm (intMatCast (leadingSubmatrix hmn A)) (realCol A i)) := Eq.refl _
lemma colMaxNorm_nonneg {m n : ℕ} (hmn : m ≤ n) (A : Matrix (Fin m) (Fin n) ℤ) :
    0 ≤ colMaxNorm hmn A :=
  Real.sSup_nonneg fun _ ⟨_, hr⟩ ↦ hr ▸ parallelepipedNorm_nonneg _ _
lemma parallelepipedNorm_col_le_colMaxNorm {m n : ℕ} (hmn : m ≤ n)
    (A : Matrix (Fin m) (Fin n) ℤ) (i : Fin n) :
    parallelepipedNorm (intMatCast (leadingSubmatrix hmn A)) (realCol A i) ≤ colMaxNorm hmn A :=
  le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩

lemma one_le_colMaxNorm {m n : ℕ} (hmn : m ≤ n) (hm : 0 < m)
    {A : Matrix (Fin m) (Fin n) ℤ} (hB : (leadingSubmatrix hmn A).det ≠ 0) :
    1 ≤ colMaxNorm hmn A := by
  have hB_real : (intMatCast (leadingSubmatrix hmn A)).det ≠ 0 := by
    rw [intMatCast_det]; exact_mod_cast hB
  let j₀ : Fin m := ⟨0, hm⟩
  have h1 : parallelepipedNorm (intMatCast (leadingSubmatrix hmn A))
      (realCol A (Fin.castLE hmn j₀)) = 1 := parallelepipedNorm_col_eq_one hB_real j₀
  exact h1 ▸ parallelepipedNorm_col_le_colMaxNorm hmn A (Fin.castLE hmn j₀)

lemma colMaxNorm_le_of_forall {m n : ℕ} (hmn : m ≤ n) (A : Matrix (Fin m) (Fin n) ℤ)
    {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i : Fin n, parallelepipedNorm (intMatCast (leadingSubmatrix hmn A)) (realCol A i) ≤ M) :
    colMaxNorm hmn A ≤ M := by
  by_cases hn : n = 0
  · subst hn
    have hempty : Set.range (fun i : Fin 0 ↦
        parallelepipedNorm (intMatCast (leadingSubmatrix hmn A)) (realCol A i)) = ∅ :=
      Set.range_eq_empty _
    rw [colMaxNorm_def, hempty, Real.sSup_empty]; exact hM
  · exact csSup_le ⟨_, ⟨⟨0, Nat.pos_of_ne_zero hn⟩, rfl⟩⟩ fun _ ⟨i, hr⟩ ↦ hr ▸ h i

/-- Pointwise multi-dimensional semigroup approximation error `app_k(A, b)` in `‖·‖_{P(B)}`. -/
noncomputable def appSemigroupAt {m n : ℕ} (hmn : m ≤ n) (k : ℕ)
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ x : Fin n → ℕ, supportCard x ≤ k ∧
    r = parallelepipedNorm (intMatCast (leadingSubmatrix hmn A))
      (intMatCast A *ᵥ natVecCast x - b)}
/-- Worst-case multi-dimensional semigroup approximation error `app_k(A)` over `b ∈ A · ℤ≥0ⁿ`. -/
noncomputable def appSemigroup {m n : ℕ} (hmn : m ≤ n) (k : ℕ)
    (A : Matrix (Fin m) (Fin n) ℤ) : ℝ :=
  sSup {r : ℝ | ∃ b ∈ intSemigroup A, r = appSemigroupAt hmn k A b}
/-- Pointwise refined multi-dimensional semigroup approximation error `app_{B, k}(A, b)`,
restricting the non-basis support `|supp(x) \ [m]| ≤ k - m`. -/
noncomputable def appBasisAt {m n : ℕ} (hmn : m ≤ n) (k : ℕ)
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ x : Fin n → ℕ,
    (Finset.univ.filter fun i : Fin n ↦ m ≤ i.val ∧ x i ≠ 0).card ≤ k - m ∧
      r = parallelepipedNorm (intMatCast (leadingSubmatrix hmn A))
        (intMatCast A *ᵥ natVecCast x - b)}
/-- Worst-case refined multi-dimensional semigroup approximation error `app_{B, k}(A)`. -/
noncomputable def appBasis {m n : ℕ} (hmn : m ≤ n) (k : ℕ)
    (A : Matrix (Fin m) (Fin n) ℤ) : ℝ :=
  sSup {r : ℝ | ∃ b ∈ intSemigroup A, r = appBasisAt hmn k A b}

lemma appSemigroupAt_def {m n : ℕ} (hmn : m ≤ n) (k : ℕ)
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℝ) :
    appSemigroupAt hmn k A b =
      sInf {r : ℝ | ∃ x : Fin n → ℕ, supportCard x ≤ k ∧
        r = parallelepipedNorm (intMatCast (leadingSubmatrix hmn A))
          (intMatCast A *ᵥ natVecCast x - b)} := Eq.refl _
lemma appSemigroup_def {m n : ℕ} (hmn : m ≤ n) (k : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) :
    appSemigroup hmn k A =
      sSup {r : ℝ | ∃ b ∈ intSemigroup A, r = appSemigroupAt hmn k A b} := Eq.refl _
lemma appBasisAt_def {m n : ℕ} (hmn : m ≤ n) (k : ℕ)
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℝ) :
    appBasisAt hmn k A b =
      sInf {r : ℝ | ∃ x : Fin n → ℕ,
        (Finset.univ.filter fun i : Fin n ↦ m ≤ i.val ∧ x i ≠ 0).card ≤ k - m ∧
          r = parallelepipedNorm (intMatCast (leadingSubmatrix hmn A))
            (intMatCast A *ᵥ natVecCast x - b)} := Eq.refl _
lemma appBasis_def {m n : ℕ} (hmn : m ≤ n) (k : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) :
    appBasis hmn k A = sSup {r : ℝ | ∃ b ∈ intSemigroup A, r = appBasisAt hmn k A b} := Eq.refl _

lemma appSemigroupAt_nonneg {m n : ℕ} (hmn : m ≤ n) (k : ℕ)
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℝ) : 0 ≤ appSemigroupAt hmn k A b :=
  Real.sInf_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ parallelepipedNorm_nonneg _ _
lemma appBasisAt_nonneg {m n : ℕ} (hmn : m ≤ n) (k : ℕ)
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℝ) : 0 ≤ appBasisAt hmn k A b :=
  Real.sInf_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ parallelepipedNorm_nonneg _ _

lemma appSemigroupAt_le_of_exists {m n : ℕ} {hmn : m ≤ n} {k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℝ} {M : ℝ}
    (h : ∃ x : Fin n → ℕ, supportCard x ≤ k ∧
      parallelepipedNorm (intMatCast (leadingSubmatrix hmn A))
        (intMatCast A *ᵥ natVecCast x - b) ≤ M) : appSemigroupAt hmn k A b ≤ M := by
  obtain ⟨x, hx, hM⟩ := h
  have hbdd : BddBelow {r : ℝ | ∃ x : Fin n → ℕ, supportCard x ≤ k ∧
      r = parallelepipedNorm (intMatCast (leadingSubmatrix hmn A))
        (intMatCast A *ᵥ natVecCast x - b)} :=
    ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ parallelepipedNorm_nonneg _ _⟩
  exact (csInf_le hbdd ⟨x, hx, rfl⟩).trans hM

lemma appBasisAt_le_of_exists {m n : ℕ} {hmn : m ≤ n} {k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℝ} {M : ℝ}
    (h : ∃ x : Fin n → ℕ,
      (Finset.univ.filter fun i : Fin n ↦ m ≤ i.val ∧ x i ≠ 0).card ≤ k - m ∧
        parallelepipedNorm (intMatCast (leadingSubmatrix hmn A))
          (intMatCast A *ᵥ natVecCast x - b) ≤ M) : appBasisAt hmn k A b ≤ M := by
  obtain ⟨x, hx, hM⟩ := h
  have hbdd : BddBelow {r : ℝ | ∃ x : Fin n → ℕ,
      (Finset.univ.filter fun i : Fin n ↦ m ≤ i.val ∧ x i ≠ 0).card ≤ k - m ∧
        r = parallelepipedNorm (intMatCast (leadingSubmatrix hmn A))
          (intMatCast A *ᵥ natVecCast x - b)} :=
    ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ parallelepipedNorm_nonneg _ _⟩
  exact (csInf_le hbdd ⟨x, hx, rfl⟩).trans hM

/-- For `m ≤ k`, `appSemigroupAt hmn k A b ≤ appBasisAt hmn k A b`. -/
lemma appSemigroupAt_le_appBasisAt {m n : ℕ} (hmn : m ≤ n) {k : ℕ} (hk : m ≤ k)
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℝ) :
    appSemigroupAt hmn k A b ≤ appBasisAt hmn k A b := by
  refine csInf_le_csInf ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ parallelepipedNorm_nonneg _ _⟩
    ⟨parallelepipedNorm (intMatCast (leadingSubmatrix hmn A))
      (intMatCast A *ᵥ natVecCast (0 : Fin n → ℕ) - b), ⟨0, by simp, rfl⟩⟩ ?_
  rintro r ⟨x, hx, rfl⟩
  refine ⟨x, ?_, rfl⟩
  classical
  have hsub : Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0) ⊆
      Finset.univ.filter (fun i : Fin n ↦ i.val < m) ∪
        Finset.univ.filter (fun i : Fin n ↦ m ≤ i.val ∧ x i ≠ 0) := fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_cases hlt : i.val < m
    · exact Finset.mem_union_left _ (by simp [hlt])
    · exact Finset.mem_union_right _ (by simp [Nat.le_of_not_lt hlt, hi])
  have hlt_card : (Finset.univ.filter fun i : Fin n ↦ i.val < m).card ≤ m := by
    have himg : Finset.univ.filter (fun i : Fin n ↦ i.val < m) ⊆
        Finset.univ.image (Fin.castLE hmn) := fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_image.mpr ⟨⟨i.val, hi⟩, Finset.mem_univ _, rfl⟩
    exact (Finset.card_le_card himg).trans (Finset.card_image_le.trans_eq (Fintype.card_fin m))
  calc supportCard x
      = (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).card := supportCard_def x
    _ ≤ (Finset.univ.filter fun i : Fin n ↦ i.val < m).card +
          (Finset.univ.filter fun i : Fin n ↦ m ≤ i.val ∧ x i ≠ 0).card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    _ ≤ m + (k - m) := Nat.add_le_add hlt_card hx
    _ = k := by omega

private lemma inv_mulVec_nonneg_of_mem_cone {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : B.det ≠ 0) {v : Fin m → ℝ}
    (hv : v ∈ PointedCone.hull ℝ (Set.range B.col)) : ∀ i : Fin m, 0 ≤ (B⁻¹ *ᵥ v) i := by
  have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  rw [PointedCone.mem_hull_set] at hv
  obtain ⟨c, hc_supp, hc_nonneg, hsum⟩ := hv
  rw [← hsum, Finsupp.sum, Matrix.mulVec_sum]
  intro i; rw [Finset.sum_apply]
  refine Finset.sum_nonneg fun w hw ↦ ?_
  obtain ⟨j, rfl⟩ := hc_supp (Finset.mem_coe.mpr hw)
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  have hcol : (B⁻¹ *ᵥ B.col j) i = (if i = j then (1 : ℝ) else 0) := by
    have hmul := congr_fun (congr_fun (Matrix.nonsing_inv_mul B hunit) i) j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply, Matrix.one_apply]
      using hmul
  rw [hcol]; split_ifs
  · linarith [hc_nonneg (B.col j)]
  · simp

/-- Under the simplicial cone assumption `a_j ∈ pos{a_1, ..., a_m}`, every target `b ∈ A · ℤ≥0ⁿ`
can be approximated within `1 / 2` in `‖·‖_{P(B)}` using only the basis columns `a_1, ..., a_m`. -/
theorem appBasisAt_le_half {m n : ℕ} (hmn : m ≤ n) {k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} (hB : (leadingSubmatrix hmn A).det ≠ 0)
    (hcone : ∀ j : Fin n,
      realCol A j ∈ PointedCone.hull ℝ (Set.range (intMatCast (leadingSubmatrix hmn A)).col))
    {b : Fin m → ℝ} (hb : b ∈ intSemigroup A) : appBasisAt hmn k A b ≤ 1 / 2 := by
  set B : Matrix (Fin m) (Fin m) ℝ := intMatCast (leadingSubmatrix hmn A)
  have hB_real : B.det ≠ 0 := by rw [intMatCast_det]; exact_mod_cast hB
  have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB_real
  obtain ⟨y, rfl⟩ := hb
  have hb_cone : intMatCast A *ᵥ natVecCast y ∈ PointedCone.hull ℝ (Set.range B.col) := by
    rw [intMatCast_mulVec_eq_sum_realCol]
    exact Submodule.sum_mem _ fun j _ ↦ PointedCone.smul_mem _ (Nat.cast_nonneg (y j)) (hcone j)
  set u : Fin m → ℝ := B⁻¹ *ᵥ (intMatCast A *ᵥ natVecCast y)
  have hu : ∀ i : Fin m, 0 ≤ u i := inv_mulVec_nonneg_of_mem_cone hB_real hb_cone
  let q : Fin m → ℕ := fun i ↦ (round (u i)).toNat
  have hq : ∀ i : Fin m, (q i : ℝ) = (round (u i) : ℝ) := fun i ↦ by
    exact_mod_cast Int.toNat_of_nonneg (round_nonneg_of_nonneg (hu i))
  let x : Fin n → ℕ := fun j ↦ if h : j.val < m then q ⟨j.val, h⟩ else 0
  refine appBasisAt_le_of_exists ⟨x, ?_, ?_⟩
  · have hfilt : (Finset.univ.filter fun j : Fin n ↦ m ≤ j.val ∧ x j ≠ 0) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_and]
      intro hj; simp [x, Nat.not_lt.mpr hj]
    simp [hfilt]
  · have hAx : intMatCast A *ᵥ natVecCast x = B *ᵥ natVecCast q := by
      ext i
      simp only [Matrix.mulVec, dotProduct, intMatCast_apply, natVecCast_apply, B,
        leadingSubmatrix_apply]
      rw [← Finset.sum_subset (s₁ := Finset.univ.image (Fin.castLE hmn)) (Finset.subset_univ _)]
      · rw [Finset.sum_image (fun a _ b _ h ↦ Fin.castLE_injective hmn h)]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [x]
      · intro j _ hj
        have hnot : ¬ j.val < m := fun hlt ↦
          hj (Finset.mem_image.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, rfl⟩)
        simp [x, hnot]
    rw [hAx, parallelepipedNorm_eq_norm_inv_mulVec hB_real, Matrix.mulVec_sub,
      inv_mulVec_mulVec hunit, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i; rw [Pi.sub_apply, Real.norm_eq_abs, natVecCast_apply, hq i, abs_sub_comm]
    exact abs_sub_round (u i)

/-- Under the simplicial cone assumption and `m ≤ k`,
`appSemigroup hmn k A ≤ appBasis hmn k A`. -/
theorem appSemigroup_le_appBasis {m n : ℕ} (hmn : m ≤ n) {k : ℕ} (hk : m ≤ k)
    {A : Matrix (Fin m) (Fin n) ℤ} (hB : (leadingSubmatrix hmn A).det ≠ 0)
    (hcone : ∀ j : Fin n,
      realCol A j ∈ PointedCone.hull ℝ (Set.range (intMatCast (leadingSubmatrix hmn A)).col)) :
    appSemigroup hmn k A ≤ appBasis hmn k A := by
  have hBdd : BddAbove {r : ℝ | ∃ b ∈ intSemigroup A, r = appBasisAt hmn k A b} :=
    ⟨1 / 2, fun _ ⟨_, hb, hr⟩ ↦ hr ▸ appBasisAt_le_half hmn hB hcone hb⟩
  exact csSup_le ⟨appSemigroupAt hmn k A 0, ⟨0, zero_mem_intSemigroup A, rfl⟩⟩ fun _ ⟨b, hb, hr⟩ ↦
    hr ▸ (appSemigroupAt_le_appBasisAt hmn hk A b).trans (le_csSup hBdd ⟨b, hb, rfl⟩)

lemma appBasis_le_of_forall {m n : ℕ} {hmn : m ≤ n} {k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} {M : ℝ}
    (h : ∀ b ∈ intSemigroup A, appBasisAt hmn k A b ≤ M) : appBasis hmn k A ≤ M :=
  csSup_le ⟨appBasisAt hmn k A 0, ⟨0, zero_mem_intSemigroup A, rfl⟩⟩
    fun _ ⟨b, hb, hr⟩ ↦ hr ▸ h b hb

lemma le_appSemigroup_of_exists {m n : ℕ} {hmn : m ≤ n} {k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} {M : ℝ}
    (hBdd : BddAbove {r : ℝ | ∃ b ∈ intSemigroup A, r = appSemigroupAt hmn k A b})
    (h : ∃ b ∈ intSemigroup A, M ≤ appSemigroupAt hmn k A b) : M ≤ appSemigroup hmn k A := by
  obtain ⟨b, hb, hM⟩ := h; exact hM.trans (le_csSup hBdd ⟨b, hb, rfl⟩)

lemma appSemigroup_nonneg {m n : ℕ} (hmn : m ≤ n) (k : ℕ)
    (A : Matrix (Fin m) (Fin n) ℤ) : 0 ≤ appSemigroup hmn k A :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ appSemigroupAt_nonneg hmn k A _

lemma appBasis_nonneg {m n : ℕ} (hmn : m ≤ n) (k : ℕ)
    (A : Matrix (Fin m) (Fin n) ℤ) : 0 ≤ appBasis hmn k A :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ appBasisAt_nonneg hmn k A _

/-- Every one-dimensional semigroup with `0 < a 0` and `0 ≤ a i` satisfies
`app1DBasis k a ≤ a 0 / 2`. -/
theorem app1DBasis_le_half {n : ℕ} (hn : 0 < n) {k : ℕ} {a : Fin n → ℝ}
    (ha0 : 0 < a ⟨0, hn⟩) (ha : ∀ i, 0 ≤ a i) :
    app1DBasis k a ≤ a ⟨0, hn⟩ / 2 :=
  app1DBasis_le_of_forall fun _ hb ↦ app1DBasisAt_le_half hn ha0 ha hb

/-- Under the simplicial cone assumption, `appBasis hmn k A ≤ 1 / 2` for all `k`. -/
theorem appBasis_le_half {m n : ℕ} (hmn : m ≤ n) {k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} (hB : (leadingSubmatrix hmn A).det ≠ 0)
    (hcone : ∀ j : Fin n,
      realCol A j ∈ PointedCone.hull ℝ (Set.range (intMatCast (leadingSubmatrix hmn A)).col)) :
    appBasis hmn k A ≤ 1 / 2 :=
  appBasis_le_of_forall fun _ hb ↦ appBasisAt_le_half hmn hB hcone hb

private lemma linfNorm_fin_one (v : Fin 1 → ℝ) : linfNorm v = |v 0| := by
  refine le_antisymm ?_ (abs_apply_le_linfNorm v 0)
  exact (linfNorm_le_iff (abs_nonneg _)).mpr fun i ↦ by rw [Subsingleton.elim i 0]

/-- Pointwise equivalence between `app1DAt` and the general `appAt` parameter on `Fin 1 → ℝ`. -/
theorem app1DAt_eq_appAt {n : ℕ} (k : ℕ) (a : Fin n → ℝ) (b : ℝ) :
    app1DAt k a b =
      appAt (Set.range natVecCast) k linfNorm (Matrix.of fun (_ : Fin 1) j ↦ a j) (fun _ ↦ b) := by
  rw [app1DAt_def, appAt_def]
  have hmul : ∀ x : Fin n → ℕ,
      linfNorm ((Matrix.of fun (_ : Fin 1) j ↦ a j) *ᵥ natVecCast x - fun _ ↦ b) =
        |∑ i, (x i : ℝ) * a i - b| := fun x ↦ by
    rw [linfNorm_fin_one, Pi.sub_apply]
    congr 2
    simp [Matrix.mulVec, dotProduct, mul_comm]
  congr 1; ext r; constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨natVecCast x, ⟨x, rfl⟩, by rwa [supportCard_natVecCast], (hmul x).symm⟩
  · rintro ⟨_, ⟨x, rfl⟩, hx, rfl⟩
    exact ⟨x, by rwa [supportCard_natVecCast] at hx, hmul x⟩

/-- `app1D k a` coincides with the general `app` parameter specialized to the `1 × n` row matrix
of `a`, the semigroup `ℤ≥0ⁿ`, and `linfNorm`. -/
theorem app1D_eq_app {n : ℕ} (k : ℕ) (a : Fin n → ℝ) :
    app1D k a =
      app (Set.range natVecCast) k linfNorm (Matrix.of fun (_ : Fin 1) j ↦ a j) := by
  rw [app1D_def, app_def]
  congr 1; ext r; constructor
  · rintro ⟨b, ⟨x, rfl⟩, rfl⟩
    refine ⟨(Matrix.of fun (_ : Fin 1) j ↦ a j) *ᵥ natVecCast x,
      ⟨natVecCast x, ⟨x, rfl⟩, rfl⟩, ?_⟩
    rw [app1DAt_eq_appAt]
    congr 1; ext i; rw [Subsingleton.elim i 0]
    simp [Matrix.mulVec, dotProduct, mul_comm]
  · rintro ⟨_, ⟨_, ⟨x, rfl⟩, rfl⟩, rfl⟩
    refine ⟨∑ j, (x j : ℝ) * a j, ⟨x, rfl⟩, ?_⟩
    rw [app1DAt_eq_appAt]
    congr 1; ext i; rw [Subsingleton.elim i 0]
    simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Pointwise equivalence between `appSemigroupAt` and the general `appAt` parameter. -/
theorem appSemigroupAt_eq_appAt {m n : ℕ} (hmn : m ≤ n) (k : ℕ)
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℝ) :
    appSemigroupAt hmn k A b =
      appAt (Set.range natVecCast) k
        (parallelepipedNorm (intMatCast (leadingSubmatrix hmn A))) (intMatCast A) b := by
  rw [appSemigroupAt_def, appAt_def]
  congr 1; ext r; constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨natVecCast x, ⟨x, rfl⟩, by rwa [supportCard_natVecCast], rfl⟩
  · rintro ⟨_, ⟨x, rfl⟩, hx, rfl⟩
    exact ⟨x, by rwa [supportCard_natVecCast] at hx, rfl⟩

/-- `appSemigroup hmn k A` coincides with the general `app` parameter specialized to `ℤ≥0ⁿ` and
`parallelepipedNorm`. -/
theorem appSemigroup_eq_app {m n : ℕ} (hmn : m ≤ n) (k : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) :
    appSemigroup hmn k A =
      app (Set.range natVecCast) k
        (parallelepipedNorm (intMatCast (leadingSubmatrix hmn A))) (intMatCast A) := by
  rw [appSemigroup_def, app_def, ← intSemigroup_eq_image]
  simp_rw [appSemigroupAt_eq_appAt]

end SemigroupMD

end Papers.arxiv_2410_23990

end
